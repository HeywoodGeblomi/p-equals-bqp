import CliffordSimulation
import LogHadamardCompiler

/-!
# Heisenberg-picture classical circuit compiler for Toffoli-free `{X, CNOT, H}` circuits

Every Toffoli-free quantum circuit `c : QuantumCircuit n` on `m = n + c.ancillas` qubits is
decided by conjugating the single output observable `Z_{c.output}` backwards through `c.gates`:
`P = backConj c.gates (pauliZ c.output)`.

* If `P.x` has any `true` entry, `Z_{c.output}` anticommutes with a stabilizer of the output
  state, so the acceptance probability is `1/2` (hence `¬ accepts`).
* If `P.x` is identically `false`, then `(-1)^b Z_{c.output}` stabilizes the output state with
  `b = P.sign ⊕ (P.z · (x.padZeros c.ancillas))`, so `accepts` holds iff `b = true`.

We compile this directly to an oblivious NAND-XOR classical circuit `compileClifford c` with
`Ac c = 3 * m + 4` ancillas and at most `8 * |c.gates| + 4 * m + 2 * n + 4` gates.
-/

namespace PvsBQP
namespace CliffordUniform

open LHC

/-! ## 1. Heisenberg-picture backward conjugation -/

/-- Forward conjugation of a Pauli operator through a gate list. -/
def fwdConj {m : Nat} (gs : List (QGate m)) (p : Pauli m) : Pauli m :=
  gs.foldl (fun acc g => conjGate g acc) p

/-- Backward conjugation of a Pauli operator through a gate list. -/
def backConj {m : Nat} (gs : List (QGate m)) (p : Pauli m) : Pauli m :=
  gs.reverse.foldl (fun acc g => conjGate g acc) p

/-- `conjGate g` is an exact involution on `Pauli m` (including the sign bit). -/
theorem conjGate_invol {m : Nat} (g : QGate m) (p : Pauli m) :
    conjGate g (conjGate g p) = p := by
  cases p with
  | mk px pz ps =>
    have hx : (conjGate g (conjGate g ⟨px, pz, ps⟩)).x = px :=
      funext (conjGate_invol_x g ⟨px, pz, ps⟩)
    have hz : (conjGate g (conjGate g ⟨px, pz, ps⟩)).z = pz :=
      funext (conjGate_invol_z g ⟨px, pz, ps⟩)
    have hs : (conjGate g (conjGate g ⟨px, pz, ps⟩)).sign = ps := by
      cases g with
      | toffoli _ _ _ _ _ => rfl
      | x t =>
        simp only [conjGate]
        cases ps <;> cases pz t <;> rfl
      | cnot c t _ => rfl
      | h t =>
        simp only [conjGate, ↓reduceIte]
        cases ps <;> cases px t <;> cases pz t <;> rfl
    cases h : conjGate g (conjGate g ⟨px, pz, ps⟩) with
    | mk x' z' s' =>
      rw [h] at hx hz hs
      simp only at hx hz hs
      subst hx; subst hz; subst hs; rfl

/-- `conjGate g` commutes with flipping the sign bit by a boolean `b`. -/
theorem conjGate_xorSign {m : Nat} (g : QGate m) (p : Pauli m) (b : Bool) :
    conjGate g { p with sign := xor p.sign b } =
    { conjGate g p with sign := xor (conjGate g p).sign b } := by
  cases g with
  | toffoli _ _ _ _ _ => rfl
  | x t =>
    simp only [conjGate]
    congr 1
    cases p.sign <;> cases b <;> cases p.z t <;> rfl
  | cnot c t _ => rfl
  | h t =>
    simp only [conjGate]
    congr 1
    cases p.sign <;> cases b <;> cases p.x t <;> cases p.z t <;> rfl

theorem fwdConj_xorSign {m : Nat} (gs : List (QGate m)) (p : Pauli m) (b : Bool) :
    fwdConj gs { p with sign := xor p.sign b } =
    { fwdConj gs p with sign := xor (fwdConj gs p).sign b } := by
  induction gs generalizing p with
  | nil => rfl
  | cons g gs ih =>
    simp only [fwdConj, List.foldl_cons] at ih ⊢
    rw [conjGate_xorSign, ih]

theorem fwdConj_backConj {m : Nat} (gs : List (QGate m)) (p : Pauli m) :
    fwdConj gs (backConj gs p) = p := by
  induction gs generalizing p with
  | nil => rfl
  | cons g gs ih =>
    simp only [fwdConj, backConj, List.reverse_cons, List.foldl_append,
      List.foldl_cons, List.foldl_nil] at ih ⊢
    rw [conjGate_invol]
    exact ih p

theorem symp_fwdConj {m : Nat} (gs : List (QGate m)) (p q : Pauli m) :
    symp (fwdConj gs p) (fwdConj gs q) = symp p q := by
  induction gs generalizing p q with
  | nil => rfl
  | cons g gs ih =>
    simp only [fwdConj, List.foldl_cons] at ih ⊢
    rw [ih, symp_conjGate]

theorem stabilizes_evalQGates {m : Nat} (gs : List (QGate m)) (ht : toffoliCount gs = 0)
    (p : Pauli m) (st : QState m) (hp : Stabilizes p st) :
    Stabilizes (fwdConj gs p) (evalQGates gs st) := by
  induction gs generalizing p st with
  | nil => exact hp
  | cons g gs ih =>
    have hgt : toffoliCount [g] = 0 ∧ toffoliCount gs = 0 := by
      cases g <;> simp [toffoliCount] at ht ⊢
      all_goals exact ht
    simp only [fwdConj, evalQGates, List.foldl_cons]
    exact ih hgt.2 (conjGate g p) (applyQGate g st)
      (stabilizes_applyQGate g hgt.1 p st hp)

/-- Heisenberg-picture acceptance predicate for a Toffoli-free quantum circuit. -/
def heisenbergAccept {n : Nat} (c : QuantumCircuit n) (x : Bits n) : Bool :=
  let m := n + c.ancillas
  let P := backConj c.gates (pauliZ c.output)
  !(List.finRange m).any (fun j => P.x j) && xor P.sign (bitDot P.z (x.padZeros c.ancillas).get)

/-- **Heisenberg-picture Gottesman–Knill correctness**: for every Toffoli-free circuit `c`,
    `heisenbergAccept c x = true` iff `c` accepts `x`. -/
theorem heisenbergAccept_iff {n : Nat} (c : QuantumCircuit n) (x : Bits n)
    (ht : toffoliCount c.gates = 0) :
    heisenbergAccept c x = true ↔ accepts (runQuantum c x) c.output := by
  let m := n + c.ancillas
  let s := x.padZeros c.ancillas
  let st := runQuantum c x
  let P := backConj c.gates (pauliZ c.output)
  have hNorm : stateNormSq st = 2 ^ st.hadamards := stateNormSq_runQuantum c x
  have hPowPos : 0 < 2 ^ st.hadamards := Nat.two_pow_pos _
  change (!(List.finRange m).any (fun j => P.x j) && xor P.sign (bitDot P.z s.get)) = true ↔
         accepts st c.output
  cases hany : (List.finRange m).any (fun j => P.x j) with
  | true =>
    simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, false_iff]
    rw [List.any_eq_true] at hany
    obtain ⟨j, _, hjx⟩ := hany
    let Q0 : Pauli m := { x := fun _ => false, z := fun i => decide (i = j), sign := s.get j }
    have hQ0Stab : Stabilizes Q0 (basisState s) := by
      unfold Stabilizes applyPauli basisState
      funext bs
      simp only [Q0, xorBits_false, bitDot_single_left]
      by_cases hbs : bs = s
      · rw [hbs]
        have hx : xor (s.get j) (s.get j) = false := by cases s.get j <;> rfl
        rw [hx]; simp [sgn]
      · simp [hbs]
    let Q : Pauli m := fwdConj c.gates Q0
    have hQStab : Stabilizes Q st :=
      stabilizes_evalQGates c.gates ht Q0 (basisState s) hQ0Stab
    have hQx : Q.x c.output = true := by
      have h1 : symp (pauliZ c.output) Q = Q.x c.output := by
        unfold symp pauliZ
        rw [bitDot_false_left, Bool.false_xor, bitDot_single_left]
      have h2 : symp (pauliZ c.output) Q = symp P Q0 := by
        have hf : fwdConj c.gates P = pauliZ c.output := fwdConj_backConj c.gates (pauliZ c.output)
        rw [← hf]
        exact symp_fwdConj c.gates P Q0
      have h3 : symp P Q0 = P.x j := by
        unfold symp
        dsimp only [Q0]
        rw [bitDot_false_right, Bool.xor_false, bitDot_single_right]
      rw [← h1, h2, h3, hjx]
    have hsq : ∀ bs : Bits m, (st.amp (xorBits bs Q.x)).natAbs ^ 2 = (st.amp bs).natAbs ^ 2 := by
      intro bs
      have h1 : applyPauli Q st.amp bs = st.amp bs := congrFun hQStab bs
      simp only [applyPauli] at h1
      rw [← h1]
      cases xor Q.sign (bitDot Q.z bs.get) <;> simp [sgn]
    have hflip : acceptWeight st c.output =
        sumOver m (fun bs => if !(bs.get c.output) then (st.amp bs).natAbs ^ 2 else 0) := by
      unfold acceptWeight
      rw [← sumOver_xorBits Q.x (fun bs => if bs.get c.output then (st.amp bs).natAbs ^ 2 else 0)]
      apply sumOver_congr
      intro bs
      rw [xorBits_get, hQx, Bool.xor_true, hsq bs]
    have htwo : 2 * acceptWeight st c.output = stateNormSq st := by
      have hsum : acceptWeight st c.output + acceptWeight st c.output = stateNormSq st := by
        calc acceptWeight st c.output + acceptWeight st c.output
            = acceptWeight st c.output +
              sumOver m (fun bs => if !(bs.get c.output) then (st.amp bs).natAbs ^ 2 else 0) :=
                congrArg (acceptWeight st c.output + ·) hflip
          _ = sumOver m (fun bs =>
                (if bs.get c.output then (st.amp bs).natAbs ^ 2 else 0) +
                (if !(bs.get c.output) then (st.amp bs).natAbs ^ 2 else 0)) := (sumOver_add _ _).symm
          _ = stateNormSq st := by
                unfold stateNormSq
                apply sumOver_congr
                intro bs
                cases bs.get c.output <;> simp
      omega
    unfold accepts
    rw [hNorm] at htwo
    omega
  | false =>
    simp only [Bool.not_false, Bool.true_and]
    have hPx : P.x = fun _ => false := by
      funext j
      cases hx : P.x j with
      | false => rfl
      | true =>
        have htrue : (List.finRange m).any (fun k => P.x k) = true := by
          rw [List.any_eq_true]
          exact ⟨j, List.mem_finRange j, hx⟩
        rw [htrue] at hany
        exact Bool.noConfusion hany
    let b : Bool := xor P.sign (bitDot P.z s.get)
    let P' : Pauli m := { P with sign := xor P.sign b }
    have hP'sign : P'.sign = bitDot P.z s.get := by
      simp only [P', b]
      cases P.sign <;> cases bitDot P.z s.get <;> rfl
    have hP'Stab : Stabilizes P' (basisState s) := by
      unfold Stabilizes applyPauli basisState
      funext bs
      have hP'x : P'.x = fun _ => false := hPx
      have hP'z : P'.z = P.z := rfl
      rw [hP'x, hP'z, hP'sign, xorBits_false]
      by_cases hbs : bs = s
      · rw [hbs]
        have hx : xor (bitDot P.z s.get) (bitDot P.z s.get) = false := by
          cases bitDot P.z s.get <;> rfl
        rw [hx]; simp [sgn]
      · simp [hbs]
    have hZStab : Stabilizes { pauliZ c.output with sign := b } st := by
      have h1 := stabilizes_evalQGates c.gates ht P' (basisState s) hP'Stab
      have h2 : fwdConj c.gates P' = { pauliZ c.output with sign := b } := by
        simp only [P']
        rw [fwdConj_xorSign, fwdConj_backConj]
        simp [pauliZ]
      rwa [h2] at h1
    have hamp : ∀ bs : Bits m, st.amp bs = sgn (xor b (bs.get c.output)) * st.amp bs := by
      intro bs
      have h1 : applyPauli { pauliZ c.output with sign := b } st.amp bs = st.amp bs :=
        congrFun hZStab bs
      simp only [applyPauli, pauliZ, xorBits_false, bitDot_single_left] at h1
      exact h1.symm
    change b = true ↔ accepts st c.output
    cases hb : b with
    | true =>
      simp only [true_iff]
      have hzero : ∀ bs : Bits m, bs.get c.output = false → st.amp bs = 0 := by
        intro bs hbf
        have h1 := hamp bs
        rw [hb, hbf] at h1
        simp [sgn] at h1
        omega
      have hw : acceptWeight st c.output = stateNormSq st := by
        unfold acceptWeight stateNormSq
        apply sumOver_congr
        intro bs
        cases hbo : bs.get c.output with
        | true => simp
        | false => simp [hzero bs hbo]
      unfold accepts
      rw [hw, hNorm]
      omega
    | false =>
      simp only [Bool.false_eq_true, false_iff]
      have hzero : ∀ bs : Bits m, bs.get c.output = true → st.amp bs = 0 := by
        intro bs hbt
        have h1 := hamp bs
        rw [hb, hbt] at h1
        simp [sgn] at h1
        omega
      have hw : acceptWeight st c.output = 0 := by
        unfold acceptWeight
        have hfun : (fun bs : Bits m => if bs.get c.output then (st.amp bs).natAbs ^ 2 else 0) =
            (fun _ => 0) := by
          funext bs
          cases hbo : bs.get c.output with
          | false => simp
          | true => simp [hzero bs hbo]
        rw [hfun, sumOver_zero]
      unfold accepts
      rw [hw]
      omega

/-! ## 2. Oblivious classical NAND-XOR circuit compiler -/

/-- Number of ancillas in `compileClifford c`: `3 * (n + c.ancillas) + 4`.
    Wire layout:
    * `0` : constant zero wire
    * `1` : Pauli sign wire
    * `2` : circuit output wire
    * `3 + j` (`0 ≤ j < m`) : `P.x j`
    * `3 + m + j` (`0 ≤ j < m`) : `P.z j`
    * `3 + 2 * m + j` (`0 ≤ j ≤ m`) : prefix AND `∀ k < j, P.x k = false`
    * `3 * m + 4 + i` (`0 ≤ i < n`) : input wire `x_i` (from `Bits.padZeros`). -/
def Ac {n : Nat} (c : QuantumCircuit n) : Nat := 3 * (n + c.ancillas) + 4

def Wc {n : Nat} (c : QuantumCircuit n) : Nat := n + Ac c

/-- Classical NAND-XOR gates for one backward Clifford conjugation step `conjGate g`. -/
def stepNG (m : Nat) : QGate m → List NG
  | .x t => copyG (3 + m + t.val) 1
  | .cnot ctrl tgt _ =>
      copyG (3 + ctrl.val) (3 + tgt.val) ++
      copyG (3 + m + tgt.val) (3 + m + ctrl.val)
  | .h t =>
      andG (3 + t.val) (3 + m + t.val) 1 ++
      copyG (3 + t.val) (3 + m + t.val) ++
      copyG (3 + m + t.val) (3 + t.val) ++
      copyG (3 + t.val) (3 + m + t.val)
  | .toffoli _ _ _ _ _ => []

def initNG {n : Nat} (c : QuantumCircuit n) : List NG :=
  notG (3 + (n + c.ancillas) + c.output.val)

def backNG {n : Nat} (c : QuantumCircuit n) : List NG :=
  c.gates.reverse.flatMap (stepNG (n + c.ancillas))

def dotNG {n : Nat} (c : QuantumCircuit n) : List NG :=
  (List.range n).flatMap (fun i => andG (3 + (n + c.ancillas) + c.ancillas + i) (Ac c + i) 1)

def noxInitNG {n : Nat} (c : QuantumCircuit n) : List NG :=
  notG (3 + 2 * (n + c.ancillas))

def noxLoopNG {n : Nat} (c : QuantumCircuit n) : List NG :=
  let m := n + c.ancillas
  (List.range m).flatMap (fun j =>
    copyG (3 + 2 * m + j) (3 + 2 * m + j + 1) ++
    andG (3 + 2 * m + j) (3 + j) (3 + 2 * m + j + 1))

def outNG {n : Nat} (c : QuantumCircuit n) : List NG :=
  andG (3 + 3 * (n + c.ancillas)) 1 2

def compileCliffordNG {n : Nat} (c : QuantumCircuit n) : List NG :=
  initNG c ++ backNG c ++ dotNG c ++ noxInitNG c ++ noxLoopNG c ++ outNG c

/-- Compiled classical circuit for a Toffoli-free quantum circuit. -/
def compileClifford {n : Nat} (c : QuantumCircuit n) : ClassicalCircuit n where
  ancillas := Ac c
  gates := (compileCliffordNG c).filterMap (NG.toCG (Wc c))
  output := ⟨2, by unfold Ac; omega⟩

/-! ## 3. Circuit correctness -/

/-- State invariant during the backward-conjugation phase:
    wire `0` is `false`, wire `2` and `wNoX[0..m]` are `false`, input wires hold `x`,
    and wires `1`, `3..3+m-1`, `3+m..3+2m-1` hold `p : Pauli m`. -/
def PauliEnv {n : Nat} (c : QuantumCircuit n) (x : Bits n) (p : Pauli (n + c.ancillas))
    (e : Env) : Prop :=
  e 0 = false ∧
  e 1 = p.sign ∧
  e 2 = false ∧
  (∀ j : Fin (n + c.ancillas), e (3 + j.val) = p.x j) ∧
  (∀ j : Fin (n + c.ancillas), e (3 + (n + c.ancillas) + j.val) = p.z j) ∧
  (∀ j : Nat, j ≤ n + c.ancillas → e (3 + 2 * (n + c.ancillas) + j) = false) ∧
  (∀ i : Fin n, e (Ac c + i.val) = x.get i)

theorem envOf_init_pauli {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    PauliEnv c x (pauliZ c.output) (runN (Wc c) (initNG c) (envOf (x.padZeros (Ac c)))) := by
  let e0 := envOf (x.padZeros (Ac c))
  have he0_lt : ∀ k, k < Ac c → e0 k = false := by
    intro k hk
    have hkW : k < n + Ac c := by omega
    show (if h : k < n + Ac c then (x.padZeros (Ac c)).get ⟨k, h⟩ else false) = false
    rw [dite_eq_left hkW, LHC.Bits.get_padZeros x (Ac c) k hkW, dite_eq_left hk]
  have he0_in : ∀ i : Fin n, e0 (Ac c + i.val) = x.get i := by
    intro i
    have hiW : Ac c + i.val < n + Ac c := by omega
    show (if h : Ac c + i.val < n + Ac c then (x.padZeros (Ac c)).get ⟨Ac c + i.val, h⟩ else false) = x.get i
    rw [dite_eq_left hiW, LHC.Bits.get_padZeros x (Ac c) (Ac c + i.val) hiW]
    have hnot : ¬ (Ac c + i.val < Ac c) := by omega
    rw [dite_eq_right hnot]
    congr 1; apply Fin.ext; simp
  have h0 : e0 0 = false := he0_lt 0 (by unfold Ac; omega)
  have hout : 3 + (n + c.ancillas) + c.output.val < Wc c := by unfold Wc Ac; omega
  have hrun : ∀ k, runN (Wc c) (initNG c) e0 k =
      if k = 3 + (n + c.ancillas) + c.output.val then !(e0 (3 + (n + c.ancillas) + c.output.val)) else e0 k :=
    fun k => notG_run e0 h0 hout (by omega) k
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hrun, ite_eq_right (by omega)]; exact h0
  · rw [hrun, ite_eq_right (by omega)]; exact he0_lt 1 (by unfold Ac; omega)
  · rw [hrun, ite_eq_right (by omega)]; exact he0_lt 2 (by unfold Ac; omega)
  · intro j
    rw [hrun, ite_eq_right (by omega)]
    exact he0_lt (3 + j.val) (by unfold Ac; omega)
  · intro j
    rw [hrun]
    by_cases hj : j = c.output
    · rw [hj, ite_eq_left rfl]
      simp only [pauliZ, decide_true]
      rw [he0_lt (3 + (n + c.ancillas) + c.output.val) (by unfold Ac; omega)]
      rfl
    · have hne : 3 + (n + c.ancillas) + j.val ≠ 3 + (n + c.ancillas) + c.output.val :=
        fun h => hj (Fin.ext (by omega))
      rw [ite_eq_right hne]
      simp only [pauliZ, hj, decide_false]
      exact he0_lt (3 + (n + c.ancillas) + j.val) (by unfold Ac; omega)
  · intro j hj
    rw [hrun, ite_eq_right (by omega)]
    exact he0_lt (3 + 2 * (n + c.ancillas) + j) (by unfold Ac; omega)
  · intro i
    rw [hrun, ite_eq_right (by unfold Ac; omega)]
    exact he0_in i

theorem stepNG_preserves {n : Nat} (c : QuantumCircuit n) (x : Bits n)
    (g : QGate (n + c.ancillas)) (p : Pauli (n + c.ancillas)) (e : Env)
    (h : PauliEnv c x p e) :
    PauliEnv c x (conjGate g p) (runN (Wc c) (stepNG (n + c.ancillas) g) e) := by
  obtain ⟨h0, h1, h2, hx, hz, hnox, hin⟩ := h
  cases g with
  | toffoli _ _ _ _ _ =>
    exact ⟨h0, h1, h2, hx, hz, hnox, hin⟩
  | x t =>
    have hrun : ∀ k, runN (Wc c) (stepNG (n + c.ancillas) (.x t)) e k =
        if k = 1 then (e 1 ^^ e (3 + (n + c.ancillas) + t.val)) else e k := fun k =>
      copyG_run e h0 (by unfold Wc Ac; omega) (by unfold Wc Ac; omega) (by omega) (by omega) k
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hrun]; exact h0
    · rw [hrun, ite_eq_left rfl, h1, hz t]; rfl
    · rw [hrun]; exact h2
    · intro j; rw [hrun, ite_eq_right (by omega)]; exact hx j
    · intro j; rw [hrun, ite_eq_right (by omega)]; exact hz j
    · intro j hj; rw [hrun, ite_eq_right (by omega)]; exact hnox j hj
    · intro i; rw [hrun, ite_eq_right (by unfold Ac; omega)]; exact hin i
  | cnot ctrl tgt hct =>
    have hctv : ctrl.val ≠ tgt.val := fun heq => hct (Fin.ext heq)
    let e1 := runN (Wc c) (copyG (3 + ctrl.val) (3 + tgt.val)) e
    have he1 : ∀ k, e1 k = if k = 3 + tgt.val then (e (3 + tgt.val) ^^ e (3 + ctrl.val)) else e k := fun k =>
      copyG_run e h0 (by unfold Wc Ac; omega) (by unfold Wc Ac; omega) (by omega) (by omega) k
    have he1_0 : e1 0 = false := by rw [he1, ite_eq_right (by omega)]; exact h0
    have hrun : ∀ k, runN (Wc c) (stepNG (n + c.ancillas) (.cnot ctrl tgt hct)) e k =
        if k = 3 + (n + c.ancillas) + ctrl.val then
          (e1 (3 + (n + c.ancillas) + ctrl.val) ^^ e1 (3 + (n + c.ancillas) + tgt.val))
        else e1 k := by
      intro k
      simp only [stepNG, runN_append]
      exact copyG_run e1 he1_0 (by unfold Wc Ac; omega) (by unfold Wc Ac; omega) (by omega) (by omega) k
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hrun, ite_eq_right (by omega)]; exact he1_0
    · rw [hrun, ite_eq_right (by omega), he1, ite_eq_right (by omega)]; exact h1
    · rw [hrun, ite_eq_right (by omega), he1, ite_eq_right (by omega)]; exact h2
    · intro j
      rw [hrun, ite_eq_right (by omega), he1]
      by_cases hj : j = tgt
      · rw [hj, ite_eq_left rfl]
        simp only [conjGate, ↓reduceIte, hx tgt, hx ctrl]
      · have hne : 3 + j.val ≠ 3 + tgt.val := fun heq => hj (Fin.ext (by omega))
        rw [ite_eq_right hne]
        simp only [conjGate, hj, ↓reduceIte]
        exact hx j
    · intro j
      rw [hrun]
      by_cases hj : j = ctrl
      · rw [hj, ite_eq_left rfl]
        simp only [conjGate, ↓reduceIte]
        rw [he1 (3 + (n + c.ancillas) + ctrl.val), ite_eq_right (by omega),
            he1 (3 + (n + c.ancillas) + tgt.val), ite_eq_right (by omega), hz ctrl, hz tgt]
      · have hne : 3 + (n + c.ancillas) + j.val ≠ 3 + (n + c.ancillas) + ctrl.val :=
          fun heq => hj (Fin.ext (by omega))
        rw [ite_eq_right hne, he1, ite_eq_right (by omega)]
        simp only [conjGate, hj, ↓reduceIte]
        exact hz j
    · intro j hj
      rw [hrun, ite_eq_right (by omega), he1, ite_eq_right (by omega)]; exact hnox j hj
    · intro i
      rw [hrun, ite_eq_right (by unfold Ac; omega), he1, ite_eq_right (by unfold Ac; omega)]; exact hin i
  | h t =>
    let xt := 3 + t.val
    let zt := 3 + (n + c.ancillas) + t.val
    have hxtW : xt < Wc c := by unfold Wc Ac xt; omega
    have hztW : zt < Wc c := by unfold Wc Ac zt; omega
    have hxzne : xt ≠ zt := by unfold xt zt; omega
    let e1 := runN (Wc c) (andG xt zt 1) e
    have he1 : ∀ k, e1 k = if k = 1 then (e 1 ^^ (e xt && e zt)) else e k := fun k =>
      andG_run e h0 hxtW hztW (by unfold Wc Ac; omega) (by unfold xt; omega) (by unfold zt; omega) (by omega) k
    have he1_0 : e1 0 = false := by rw [he1]; exact h0
    let e2 := runN (Wc c) (copyG xt zt) e1
    have he2 : ∀ k, e2 k = if k = zt then (e1 zt ^^ e1 xt) else e1 k := fun k =>
      copyG_run e1 he1_0 hxtW hztW hxzne (by unfold zt; omega) k
    have he2_0 : e2 0 = false := by rw [he2, ite_eq_right (by unfold zt; omega)]; exact he1_0
    let e3 := runN (Wc c) (copyG zt xt) e2
    have he3 : ∀ k, e3 k = if k = xt then (e2 xt ^^ e2 zt) else e2 k := fun k =>
      copyG_run e2 he2_0 hztW hxtW hxzne.symm (by unfold xt; omega) k
    have he3_0 : e3 0 = false := by rw [he3, ite_eq_right (by unfold xt; omega)]; exact he2_0
    have hrun : ∀ k, runN (Wc c) (stepNG (n + c.ancillas) (.h t)) e k =
        if k = zt then (e3 zt ^^ e3 xt) else e3 k := by
      intro k
      simp only [stepNG, runN_append]
      exact copyG_run e3 he3_0 hxtW hztW hxzne (by unfold zt; omega) k
    have hother : ∀ k, k ≠ 1 → k ≠ xt → k ≠ zt → runN (Wc c) (stepNG (n + c.ancillas) (.h t)) e k = e k := by
      intro k hk1 hkx hkz
      rw [hrun, ite_eq_right hkz, he3, ite_eq_right hkx, he2, ite_eq_right hkz, he1, ite_eq_right hk1]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (hother 0 (by omega) (by unfold xt; omega) (by unfold zt; omega)).trans h0
    · rw [hrun, ite_eq_right (by unfold zt; omega), he3, ite_eq_right (by unfold xt; omega),
          he2, ite_eq_right (by unfold zt; omega), he1, ite_eq_left rfl]
      simp only [conjGate, h1, xt, zt, hx t, hz t]
    · exact (hother 2 (by omega) (by unfold xt; omega) (by unfold zt; omega)).trans h2
    · intro j
      by_cases hj : j = t
      · rw [hj]
        change runN (Wc c) (stepNG (n + c.ancillas) (.h t)) e xt = _
        rw [hrun, ite_eq_right hxzne, he3, ite_eq_left rfl, he2, ite_eq_right hxzne, he2, ite_eq_left rfl,
            he1, ite_eq_right (by unfold xt; omega), he1, ite_eq_right (by unfold zt; omega)]
        simp only [conjGate, ↓reduceIte, xt, zt, hx t, hz t]
        cases p.x t <;> cases p.z t <;> rfl
      · have hne1 : 3 + j.val ≠ xt := fun heq => hj (Fin.ext (by unfold xt at heq; omega))
        simp only [conjGate, hj, ↓reduceIte]
        exact (hother (3 + j.val) (by omega) hne1 (by unfold zt; omega)).trans (hx j)
    · intro j
      by_cases hj : j = t
      · rw [hj]
        change runN (Wc c) (stepNG (n + c.ancillas) (.h t)) e zt = _
        rw [hrun, ite_eq_left rfl, he3, ite_eq_right hxzne.symm, he3, ite_eq_left rfl,
            he2, ite_eq_left rfl, he2, ite_eq_right hxzne,
            he1, ite_eq_right (by unfold zt; omega), he1, ite_eq_right (by unfold xt; omega)]
        simp only [conjGate, ↓reduceIte, xt, zt, hx t, hz t]
        cases p.x t <;> cases p.z t <;> rfl
      · have hne2 : 3 + (n + c.ancillas) + j.val ≠ zt := fun heq => hj (Fin.ext (by unfold zt at heq; omega))
        simp only [conjGate, hj, ↓reduceIte]
        exact (hother (3 + (n + c.ancillas) + j.val) (by omega) (by unfold xt; omega) hne2).trans (hz j)
    · intro j hj
      exact (hother (3 + 2 * (n + c.ancillas) + j) (by omega) (by unfold xt; omega) (by unfold zt; omega)).trans (hnox j hj)
    · intro i
      exact (hother (Ac c + i.val) (by unfold Ac; omega) (by unfold Ac xt; omega) (by unfold Ac zt; omega)).trans (hin i)

theorem backNG_run {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    ∀ (gs : List (QGate (n + c.ancillas))) (p : Pauli (n + c.ancillas)) (e : Env),
      PauliEnv c x p e →
      PauliEnv c x (gs.foldl (fun acc g => conjGate g acc) p)
        (runN (Wc c) (gs.flatMap (stepNG (n + c.ancillas))) e) := by
  intro gs
  induction gs with
  | nil => intro p e h; exact h
  | cons g gs ih =>
    intro p e h
    simp only [List.flatMap_cons, List.foldl_cons, runN_append]
    exact ih (conjGate g p) _ (stepNG_preserves c x g p e h)

/-- Prefix XOR of `u (anc + i) && x i` for `i < k`. -/
def prefixDot {n anc : Nat} (u : Fin (n + anc) → Bool) (x : Bits n) : Nat → Bool
  | 0 => false
  | k + 1 =>
    if h : k < n then
      xor (prefixDot u x k) (u ⟨anc + k, by omega⟩ && x.get ⟨k, h⟩)
    else
      prefixDot u x k

theorem xorFin_padZeros_aux {n : Nat} (x : Bits n) :
    ∀ (anc : Nat) (u : Fin (n + anc) → Bool),
      bitDot u (x.padZeros anc).get = prefixDot u x n := by
  intro anc
  induction anc with
  | zero =>
    intro u
    have hsub : ∀ (k : Nat) (hk : k ≤ n),
        xorFin k (fun i : Fin k => u ⟨i.val, by omega⟩ && x.get ⟨i.val, by omega⟩) =
        prefixDot u x k := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        have hstep : ∀ (m : Nat) (f : Fin (m + 1) → Bool),
            xorFin (m + 1) f = xor (xorFin m (fun i => f ⟨i.val, by omega⟩)) (f ⟨m, by omega⟩) := by
          intro m
          induction m with
          | zero => intro f; simp [xorFin]
          | succ k ihk =>
            intro f
            show xor (f 0) (xorFin (k + 1) (fun i => f i.succ)) = xor (xor (f 0) (xorFin k (fun i => f ⟨i.val + 1, by omega⟩))) (f ⟨k + 1, by omega⟩)
            rw [ihk (fun i => f i.succ), Bool.xor_assoc]
            rfl
        rw [hstep k, ih (by omega)]
        simp only [prefixDot, show k < n by omega, ↓reduceDIte, Nat.zero_add]
    unfold bitDot
    have h0 : x.padZeros 0 = x := rfl
    rw [h0]
    exact hsub n (Nat.le_refl n)
  | succ anc ih =>
    intro u
    unfold bitDot
    simp only [xorFin, Bits.padZeros]
    have hget0 : (Bits.cons false (x.padZeros anc)).get 0 = false := rfl
    have hgets : ∀ i : Fin (n + anc), (Bits.cons false (x.padZeros anc)).get i.succ = (x.padZeros anc).get i := fun _ => rfl
    rw [hget0, Bool.and_false, Bool.false_xor]
    let u' : Fin (n + anc) → Bool := fun i => u ⟨i.val + 1, by omega⟩
    have h1 : xorFin (n + anc) (fun i => u i.succ && (Bits.cons false (x.padZeros anc)).get i.succ) =
        bitDot u' (x.padZeros anc).get := by
      unfold bitDot
      apply xorFin_congr
      intro i; rw [hgets i]; rfl
    change xorFin (n + anc) (fun i => u i.succ && (Bits.cons false (x.padZeros anc)).get i.succ) = _
    rw [h1, ih u']
    have hpre : ∀ k, prefixDot u' x k = prefixDot u x k := by
      intro k
      induction k with
      | zero => rfl
      | succ k ihk =>
        simp only [prefixDot, ihk]
        by_cases hk : k < n
        · simp only [hk, ↓reduceDIte, u']
          congr 2; exact congrArg u (Fin.ext (show anc + k + 1 = anc + 1 + k by omega))
        · simp [hk]
    exact hpre n

theorem compileClifford_correct {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    evalClassical (compileClifford c) x = heisenbergAccept c x := by
  let P := backConj c.gates (pauliZ c.output)
  -- Bridge from evalClassical to runN
  have hbridge : evalClassical (compileClifford c) x =
      runN (Wc c) (compileCliffordNG c) (envOf (x.padZeros (Ac c))) 2 := by
    unfold evalClassical compileClifford
    have h2W : 2 < n + Ac c := by unfold Ac; omega
    have h := congrFun (envOf_bridge (W := Wc c) (compileCliffordNG c) (x.padZeros (Ac c))) 2
    change (if h : 2 < n + Ac c then _ else false) = _ at h
    rw [dite_eq_left h2W] at h
    exact h
  rw [hbridge]
  simp only [compileCliffordNG, runN_append]
  -- Stage 1 & 2: initNG ++ backNG
  have hback : PauliEnv c x P
      (runN (Wc c) (backNG c) (runN (Wc c) (initNG c) (envOf (x.padZeros (Ac c))))) :=
    backNG_run c x c.gates.reverse (pauliZ c.output) _ (envOf_init_pauli c x)
  generalize he2 : runN (Wc c) (backNG c) (runN (Wc c) (initNG c) (envOf (x.padZeros (Ac c)))) = e2 at hback ⊢
  -- Stage 3: dotNG
  let IDot (k : Nat) (e : Env) : Prop :=
    e 0 = false ∧
    e 1 = xor P.sign (prefixDot P.z x k) ∧
    e 2 = false ∧
    (∀ j : Fin (n + c.ancillas), e (3 + j.val) = P.x j) ∧
    (∀ j : Fin (n + c.ancillas), e (3 + (n + c.ancillas) + j.val) = P.z j) ∧
    (∀ j : Nat, j ≤ n + c.ancillas → e (3 + 2 * (n + c.ancillas) + j) = false) ∧
    (∀ i : Fin n, e (Ac c + i.val) = x.get i)
  have hdot : IDot n (runN (Wc c) (dotNG c) e2) := by
    apply loop_inv (W := Wc c)
      (fun i => andG (3 + (n + c.ancillas) + c.ancillas + i) (Ac c + i) 1) IDot n e2
    · obtain ⟨h0, h1, h2, hx, hz, hnox, hin⟩ := hback
      refine ⟨h0, ?_, h2, hx, hz, hnox, hin⟩
      simp [prefixDot, h1]
    · intro k e hk ⟨h0, h1, h2, hx, hz, hnox, hin⟩
      have hrun : ∀ q, runN (Wc c) (andG (3 + (n + c.ancillas) + c.ancillas + k) (Ac c + k) 1) e q =
          if q = 1 then (e 1 ^^ (e (3 + (n + c.ancillas) + c.ancillas + k) && e (Ac c + k))) else e q := fun q =>
        andG_run e h0 (by unfold Wc Ac; omega) (by unfold Wc Ac; omega)
          (by unfold Wc Ac; omega) (by omega) (by unfold Ac; omega) (by omega) q
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hrun]; exact h0
      · rw [hrun, ite_eq_left rfl]
        simp only [prefixDot, hk, ↓reduceDIte, h1]
        have hzk : e (3 + (n + c.ancillas) + c.ancillas + k) = P.z ⟨c.ancillas + k, by omega⟩ := by
          have := hz ⟨c.ancillas + k, by omega⟩
          simpa [Nat.add_assoc] using this
        have hxk : e (Ac c + k) = x.get ⟨k, hk⟩ := hin ⟨k, hk⟩
        rw [hzk, hxk]
        cases P.sign <;> cases prefixDot P.z x k <;> cases P.z ⟨c.ancillas + k, by omega⟩ <;>
          cases x.get ⟨k, hk⟩ <;> rfl
      · rw [hrun]; exact h2
      · intro j; rw [hrun, ite_eq_right (by omega)]; exact hx j
      · intro j; rw [hrun, ite_eq_right (by omega)]; exact hz j
      · intro j hj; rw [hrun, ite_eq_right (by omega)]; exact hnox j hj
      · intro i; rw [hrun, ite_eq_right (by unfold Ac; omega)]; exact hin i
  generalize he3 : runN (Wc c) (dotNG c) e2 = e3 at hdot ⊢
  -- Stage 4: noxInitNG
  let e4 := runN (Wc c) (noxInitNG c) e3
  obtain ⟨h3_0, h3_1, h3_2, h3_x, _, h3_nox, _⟩ := hdot
  have he4 : ∀ q, e4 q = if q = 3 + 2 * (n + c.ancillas) then !(e3 (3 + 2 * (n + c.ancillas))) else e3 q := fun q =>
    notG_run e3 h3_0 (by unfold Wc Ac; omega) (by omega) q
  -- Stage 5: noxLoopNG
  let INox (k : Nat) (e : Env) : Prop :=
    e 0 = false ∧
    e 1 = xor P.sign (prefixDot P.z x n) ∧
    e 2 = false ∧
    (∀ j : Fin (n + c.ancillas), e (3 + j.val) = P.x j) ∧
    e (3 + 2 * (n + c.ancillas) + k) = decide (∀ j : Fin (n + c.ancillas), j.val < k → P.x j = false) ∧
    (∀ j : Nat, k < j → j ≤ n + c.ancillas → e (3 + 2 * (n + c.ancillas) + j) = false)
  have hnox_final : INox (n + c.ancillas) (runN (Wc c) (noxLoopNG c) e4) := by
    apply loop_inv (W := Wc c)
      (fun j => copyG (3 + 2 * (n + c.ancillas) + j) (3 + 2 * (n + c.ancillas) + j + 1) ++
                andG (3 + 2 * (n + c.ancillas) + j) (3 + j) (3 + 2 * (n + c.ancillas) + j + 1))
      INox (n + c.ancillas) e4
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [he4, ite_eq_right (by omega)]; exact h3_0
      · rw [he4, ite_eq_right (by omega)]; exact h3_1
      · rw [he4, ite_eq_right (by omega)]; exact h3_2
      · intro j; rw [he4, ite_eq_right (by omega)]; exact h3_x j
      · rw [he4]; simp only [Nat.add_zero, ↓reduceIte]
        have h00 : e3 (3 + 2 * (n + c.ancillas)) = false := h3_nox 0 (Nat.zero_le _)
        rw [h00]; simp
      · intro j hj hjm
        rw [he4, ite_eq_right (by omega)]; exact h3_nox j hjm
    · intro k e hk ⟨h0, h1, h2, hx, hcur, hrest⟩
      let wA := 3 + 2 * (n + c.ancillas) + k
      let wB := 3 + 2 * (n + c.ancillas) + k + 1
      let ea := runN (Wc c) (copyG wA wB) e
      have hea : ∀ q, ea q = if q = wB then (e wB ^^ e wA) else e q := fun q =>
        copyG_run e h0 (by unfold Wc Ac wA; omega) (by unfold Wc Ac wB; omega)
          (by unfold wA wB; omega) (by unfold wB; omega) q
      have hea_0 : ea 0 = false := by
        rw [hea, ite_eq_right (by unfold wB; omega)]; exact h0
      have hrun : ∀ q, runN (Wc c) (copyG wA wB ++ andG wA (3 + k) wB) e q =
          if q = wB then (ea wB ^^ (ea wA && ea (3 + k))) else ea q := by
        intro q
        rw [runN_append]
        exact andG_run ea hea_0 (by unfold Wc Ac wA; omega) (by unfold Wc Ac; omega)
          (by unfold Wc Ac wB; omega) (by unfold wA wB; omega) (by unfold wB; omega)
          (by unfold wB; omega) q
      have hother : ∀ q, q ≠ wB → runN (Wc c) (copyG wA wB ++ andG wA (3 + k) wB) e q = e q := by
        intro q hq
        rw [hrun, ite_eq_right hq, hea, ite_eq_right hq]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact (hother 0 (by unfold wB; omega)).trans h0
      · exact (hother 1 (by unfold wB; omega)).trans h1
      · exact (hother 2 (by unfold wB; omega)).trans h2
      · intro j; exact (hother (3 + j.val) (by unfold wB; omega)).trans (hx j)
      · change runN (Wc c) (copyG wA wB ++ andG wA (3 + k) wB) e wB = _
        rw [hrun, ite_eq_left rfl, hea, ite_eq_left rfl, hea, ite_eq_right (by unfold wA wB; omega),
            hea, ite_eq_right (by unfold wB; omega)]
        have hwB0 : e wB = false := hrest (k + 1) (by omega) (by omega)
        have hxk : e (3 + k) = P.x ⟨k, hk⟩ := hx ⟨k, hk⟩
        rw [hwB0, hcur, hxk]
        have hiff : (∀ j : Fin (n + c.ancillas), j.val < k + 1 → P.x j = false) ↔
            ((∀ j : Fin (n + c.ancillas), j.val < k → P.x j = false) ∧ P.x ⟨k, hk⟩ = false) := by
          constructor
          · intro hall
            exact ⟨fun j hj => hall j (by omega), hall ⟨k, hk⟩ (Nat.lt_succ_self k)⟩
          · intro ⟨hprev, hlast⟩ j hj
            by_cases hjk : j.val < k
            · exact hprev j hjk
            · have heq : j = ⟨k, hk⟩ := Fin.ext (show j.val = k by omega)
              rw [heq]; exact hlast
        cases hP : P.x ⟨k, hk⟩ with
        | false =>
          by_cases hprev : ∀ j : Fin (n + c.ancillas), j.val < k → P.x j = false
          · have hnext : ∀ j : Fin (n + c.ancillas), j.val < k + 1 → P.x j = false := hiff.mpr ⟨hprev, hP⟩
            rw [decide_eq_true hprev, decide_eq_true hnext]; rfl
          · have hnext : ¬ (∀ j : Fin (n + c.ancillas), j.val < k + 1 → P.x j = false) :=
              fun h => hprev (hiff.mp h).1
            rw [decide_eq_false hprev, decide_eq_false hnext]; rfl
        | true =>
          have hnext : ¬ (∀ j : Fin (n + c.ancillas), j.val < k + 1 → P.x j = false) := by
            intro h; have := (hiff.mp h).2; rw [hP] at this; exact Bool.noConfusion this
          rw [decide_eq_false hnext]
          cases decide (∀ j : Fin (n + c.ancillas), j.val < k → P.x j = false) <;> rfl
      · intro j hj hjm
        exact (hother (3 + 2 * (n + c.ancillas) + j) (by unfold wB; omega)).trans (hrest j (by omega) hjm)
  -- Stage 6: outNG
  generalize he5 : runN (Wc c) (noxLoopNG c) e4 = e5 at hnox_final ⊢
  obtain ⟨h5_0, h5_1, h5_2, _, h5_nox, _⟩ := hnox_final
  have hout : runN (Wc c) (outNG c) e5 2 = (e5 2 ^^ (e5 (3 + 3 * (n + c.ancillas)) && e5 1)) := by
    have h := andG_run (W := Wc c) (a := 3 + 3 * (n + c.ancillas)) (b := 1) (t := 2) e5 h5_0
      (by unfold Wc Ac; omega) (by unfold Wc Ac; omega)
      (by unfold Wc Ac; omega) (by omega) (by omega) (by omega) 2
    simpa [outNG] using h
  rw [hout, h5_2, Bool.false_xor,
      show 3 + 3 * (n + c.ancillas) = 3 + 2 * (n + c.ancillas) + (n + c.ancillas) by omega,
      h5_nox, h5_1]
  rw [← xorFin_padZeros_aux x c.ancillas P.z]
  unfold heisenbergAccept
  dsimp only [P]
  congr 1
  cases hany : (List.finRange (n + c.ancillas)).any (fun j => P.x j) with
  | true =>
    rw [List.any_eq_true] at hany
    obtain ⟨j, _, hj⟩ := hany
    have hnot : ¬ (∀ k : Fin (n + c.ancillas), k.val < n + c.ancillas → P.x k = false) := by
      intro hall; have := hall j j.isLt; rw [hj] at this; exact Bool.noConfusion this
    rw [decide_eq_false hnot]; rfl
  | false =>
    have hall : ∀ k : Fin (n + c.ancillas), k.val < n + c.ancillas → P.x k = false := by
      intro k _
      cases hk : P.x k with
      | false => rfl
      | true =>
        have htrue : (List.finRange (n + c.ancillas)).any (fun j => P.x j) = true := by
          rw [List.any_eq_true]; exact ⟨k, List.mem_finRange k, hk⟩
        rw [htrue] at hany; exact Bool.noConfusion hany
    rw [decide_eq_true hall]; rfl

/-! ## 4. Linear size bounds and polynomiality -/

theorem stepNG_length_le (m : Nat) (g : QGate m) : (stepNG m g).length ≤ 8 := by
  cases g <;> simp [stepNG, copyG, andG]

theorem compileClifford_ancillas {n : Nat} (c : QuantumCircuit n) :
    (compileClifford c).ancillas = 3 * (n + c.ancillas) + 4 := rfl

theorem compileClifford_gates_le {n : Nat} (c : QuantumCircuit n) :
    (compileClifford c).gates.length ≤ 8 * c.gates.length + 4 * (n + c.ancillas) + 2 * n + 4 := by
  refine Nat.le_trans (length_filterMap_le _ _) ?_
  unfold compileCliffordNG
  simp only [List.length_append]
  have h1 : (initNG c).length = 1 := rfl
  have h2 : (backNG c).length ≤ c.gates.length * 8 := by
    have := length_flatMap_le (stepNG (n + c.ancillas)) c.gates.reverse 8 (stepNG_length_le _)
    simpa [backNG] using this
  have h3 : (dotNG c).length ≤ n * 2 := by
    have := length_flatMap_le (fun i => andG (3 + (n + c.ancillas) + c.ancillas + i) (Ac c + i) 1)
      (List.range n) 2 (fun _ => by simp [andG])
    simpa [dotNG] using this
  have h4 : (noxInitNG c).length = 1 := rfl
  have h5 : (noxLoopNG c).length ≤ (n + c.ancillas) * 4 := by
    let m := n + c.ancillas
    have := length_flatMap_le (fun j => copyG (3 + 2 * m + j) (3 + 2 * m + j + 1) ++
      andG (3 + 2 * m + j) (3 + j) (3 + 2 * m + j + 1)) (List.range m) 4
      (fun _ => by simp [copyG, andG])
    simpa [noxLoopNG, m] using this
  have h6 : (outNG c).length = 2 := rfl
  omega

theorem compileClifford_size_poly (f : QuantumFamily)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length)) :
    PolyBounded (fun n => (compileClifford (f n)).ancillas) ∧
    PolyBounded (fun n => (compileClifford (f n)).gates.length) := by
  have hn : PolyBounded (fun n => n) :=
    PolyBounded.mono (fun n => by rw [Nat.pow_one]; omega) (PolyBounded.succ_pow 1)
  have hm : PolyBounded (fun n => n + (f n).ancillas) := PolyBounded.add hn hAnc
  constructor
  · exact PolyBounded.add (PolyBounded.scale 3 hm) (PolyBounded.const 4)
  · apply PolyBounded.mono (fun n => compileClifford_gates_le (f n))
    exact PolyBounded.add
      (PolyBounded.add
        (PolyBounded.add (PolyBounded.scale 8 hGates) (PolyBounded.scale 4 hm))
        (PolyBounded.scale 2 hn))
      (PolyBounded.const 4)

end CliffordUniform
end PvsBQP
