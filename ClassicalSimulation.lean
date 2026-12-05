import DeferredMeasurement

/-!
# Classical simulation of `{X, CNOT, Toffoli, H}` circuits by path sums

What is proved here (core Lean only, no `sorry`):

* `paths gs s` enumerates the `2^hCount gs` Hadamard branches of the circuit `gs` run on the
  basis state `s`; each branch ends in one basis state with sign `±1`
  (X / CNOT / Toffoli permute basis states). `evalQGates_basis_amp`: every amplitude of
  `evalQGates gs (basisState s)` is exactly the signed count of branches ending there.
* `acceptWeight_eq_pairWeight`: the acceptance weight is an exact sum over *pairs* of
  branches (`4^hCount` terms), so it can be computed without summing over all `2^m` basis
  states.
* `simAccept` is a classical decision procedure; `bqp_decided_by_simAccept`: for every
  `BQP U` language and deciding family, `L x ↔ simAccept … = true`.
* Cost: `paths_length`, `pathSteps_le`, `simCost_le`: work `≤ (m+1)·(|gs|+2)·4^hCount`.
* `logHadamard_simCost_poly`: if `hCount ≤ c·log₂ n + d`, the cost is polynomial in `n`.
* `hfree_*`: Hadamard-free circuits are deterministic reversible classical computations and
  compile to the repo's classical circuits (one extra zero ancilla), so H-free BQP families
  give `P/poly` families (`hfree_bqp_in_P_nonUniform`); the P-uniform version is
  `LogHUniform.hfree_puniform_bqp_in_uniformP`.
* Failure point (`doubleHWall_*`, `not_all_bqp_families_logHadamard`): a family with
  `hCount = 2(n+1)` that decides a language with bounded error, on which the simulator's
  path count is `4^(n+1)`. No lemma "every deciding family has `O(log n)` Hadamards" holds.
  This is a limit of THIS method, not a proof that `BQP ⊄ P`.

A `MultiTapeDTM`-level (`UniformP`) statement is proved in `LogHUniform.lean` (`simAcceptTMGap`,
`hfree_puniform_bqp_in_uniformP`; those files import this one). Not proved here or anywhere in
the repo: any bound on the Hadamard count of an arbitrary `UniformBQP` language.
-/

namespace PvsBQP

/-! ## 1. Basis-state facts -/

def cnotBit {m : Nat} (c t : Fin m) (s : Bits m) : Bits m :=
  if s.get c then s.flip t else s

theorem cnotBit_involutive {m : Nat} (c t : Fin m) (h : c ≠ t) (s : Bits m) :
    cnotBit c t (cnotBit c t s) = s := by
  unfold cnotBit
  cases hc : s.get c with
  | false => simp [hc]
  | true =>
    have hg : (s.flip t).get c = s.get c := Bits.get_set_ne s h.symm _
    simp [hg, hc, Bits.flip_flip]

theorem applyQGate_cnot_basisState {m : Nat} (c t : Fin m) (h : c ≠ t) (s : Bits m) :
    applyQGate (.cnot c t h) (basisState s) = basisState (cnotBit c t s) := by
  simp only [applyQGate, basisState]
  congr 1
  funext bs
  have hiff : cnotBit c t bs = s ↔ bs = cnotBit c t s := by
    constructor
    · intro e; rw [← e, cnotBit_involutive c t h]
    · intro e; rw [e, cnotBit_involutive c t h]
  have hsplit : (if bs.get c then (if bs.flip t = s then (1 : Int) else 0)
      else (if bs = s then 1 else 0)) = (if cnotBit c t bs = s then 1 else 0) := by
    unfold cnotBit
    cases bs.get c <;> rfl
  rw [hsplit]
  simp [hiff]

theorem Bits.set_eq_iff {m : Nat} (bs s : Bits m) (t : Fin m) (v : Bool) :
    bs.set t v = s ↔ (bs.set t false = s.set t false ∧ s.get t = v) := by
  constructor
  · intro e
    subst e
    exact ⟨(Bits.set_set_same _ _ _ _).symm, Bits.get_set_same _ _ _⟩
  · rintro ⟨e1, e2⟩
    rw [← Bits.set_set_same bs t false v, e1, Bits.set_set_same, ← e2, Bits.set_get]

theorem Bits.eq_set_iff {m : Nat} (bs s : Bits m) (t : Fin m) (v : Bool) :
    bs = s.set t v ↔ (bs.set t false = s.set t false ∧ bs.get t = v) := by
  constructor
  · intro e
    subst e
    exact ⟨Bits.set_set_same _ _ _ _, Bits.get_set_same _ _ _⟩
  · rintro ⟨e1, e2⟩
    rw [← Bits.set_get bs t, ← Bits.set_set_same bs t false (bs.get t), e1, Bits.set_set_same, e2]

/-- Amplitudes of `H_t |s⟩`: `|s[t:=0]⟩ + σ |s[t:=1]⟩` with `σ = (-1)^{s_t}`. -/
theorem applyQGate_h_basisState_amp {m : Nat} (t : Fin m) (s : Bits m) (bs : Bits m) :
    (applyQGate (.h t) (basisState s)).amp bs =
      (basisState (s.set t false)).amp bs +
        (if s.get t then -1 else 1) * (basisState (s.set t true)).amp bs := by
  simp only [applyQGate, basisState]
  simp only [Bits.set_eq_iff bs s t, Bits.eq_set_iff bs s t]
  cases hbt : bs.get t <;> cases hst : s.get t <;>
    by_cases hB : bs.set t false = s.set t false <;> simp [hB]

/-! ## 2. Amplitudes depend only on amplitudes -/

theorem applyQGate_amp_congr {m : Nat} (g : QGate m) {s₁ s₂ : QState m} (h : s₁.amp = s₂.amp) :
    (applyQGate g s₁).amp = (applyQGate g s₂).amp := by
  cases g <;> simp [applyQGate, h]

theorem evalQGates_amp_congr {m : Nat} (gs : List (QGate m)) :
    ∀ (s₁ s₂ : QState m), s₁.amp = s₂.amp → (evalQGates gs s₁).amp = (evalQGates gs s₂).amp := by
  induction gs with
  | nil => intro s₁ s₂ h; exact h
  | cons g gs ih =>
    intro s₁ s₂ h
    simp only [evalQGates, List.foldl_cons] at ih ⊢
    exact ih _ _ (applyQGate_amp_congr g h)

theorem evalQGates_cons {m : Nat} (g : QGate m) (gs : List (QGate m)) (s : QState m) :
    evalQGates (g :: gs) s = evalQGates gs (applyQGate g s) := rfl

/-! ## 3. Path sums -/

/-- All Hadamard branches of `gs` from basis state `s`: final basis state and sign. -/
def paths {m : Nat} : List (QGate m) → Bits m → List (Bits m × Int)
  | [], s => [(s, 1)]
  | .x t :: gs, s => paths gs (s.flip t)
  | .cnot c t _ :: gs, s => paths gs (cnotBit c t s)
  | .toffoli c1 c2 t _ _ :: gs, s => paths gs (toffoliBit c1 c2 t s)
  | .h t :: gs, s =>
    paths gs (s.set t false) ++
      (paths gs (s.set t true)).map fun p => (p.1, (if s.get t then -1 else 1) * p.2)

/-- Signed number of branches ending in `bs`. -/
def ampOf {m : Nat} (ps : List (Bits m × Int)) (bs : Bits m) : Int :=
  (ps.map fun p => if p.1 = bs then p.2 else 0).sum

theorem ampOf_append {m : Nat} (ps qs : List (Bits m × Int)) (bs : Bits m) :
    ampOf (ps ++ qs) bs = ampOf ps bs + ampOf qs bs := by
  simp [ampOf, List.map_append, List.sum_append]

theorem ampOf_scale {m : Nat} (k : Int) (ps : List (Bits m × Int)) (bs : Bits m) :
    ampOf (ps.map fun p => (p.1, k * p.2)) bs = k * ampOf ps bs := by
  induction ps with
  | nil => simp [ampOf]
  | cons p ps ih =>
    simp only [ampOf, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, Int.mul_add]
    by_cases hp : p.1 = bs <;> simp [hp]

/-- **Path-sum theorem.** Exact integer amplitudes of a circuit run on a basis state. -/
theorem evalQGates_basis_amp {m : Nat} (gs : List (QGate m)) :
    ∀ (s bs : Bits m), (evalQGates gs (basisState s)).amp bs = ampOf (paths gs s) bs := by
  induction gs with
  | nil =>
    intro s bs
    show (if bs = s then (1 : Int) else 0) = ((if s = bs then (1 : Int) else 0) + 0)
    by_cases h : bs = s
    · subst h; simp
    · have h' : ¬ s = bs := fun e => h e.symm
      simp [h, h']
  | cons g gs ih =>
    intro s bs
    cases g with
    | x t =>
      rw [evalQGates_cons, applyQGate_x_basisState, ih]; rfl
    | cnot c t hct =>
      rw [evalQGates_cons, applyQGate_cnot_basisState, ih]; rfl
    | toffoli c1 c2 t h1 h2 =>
      rw [evalQGates_cons, applyQGate_toffoli_basisState, ih]; rfl
    | h t =>
      rw [evalQGates_cons]
      have hamp : (applyQGate (.h t) (basisState s)).amp =
          ((basisState (s.set t false)).add
            ((basisState (s.set t true)).smul (if s.get t then -1 else 1))).amp := by
        funext b
        rw [applyQGate_h_basisState_amp]
        rfl
      rw [evalQGates_amp_congr gs _ _ hamp, evalQGates_add, evalQGates_smul]
      show (evalQGates gs (basisState (s.set t false))).amp bs +
          (if s.get t then -1 else 1) * (evalQGates gs (basisState (s.set t true))).amp bs = _
      rw [ih, ih]
      simp only [paths]
      rw [ampOf_append, ampOf_scale]

theorem runQuantum_amp_pathSum {n : Nat} (c : QuantumCircuit n) (x : Bits n) (bs : Bits (n + c.ancillas)) :
    (runQuantum c x).amp bs = ampOf (paths c.gates (x.padZeros c.ancillas)) bs :=
  evalQGates_basis_amp _ _ _

/-! ## 4. Acceptance weight as a sum over pairs of branches -/

/-- Integer-valued `sumOver`. -/
def sumOverZ : (m : Nat) → (Bits m → Int) → Int
  | 0, f => f .nil
  | m + 1, f => sumOverZ m (fun bs => f (.cons false bs)) + sumOverZ m (fun bs => f (.cons true bs))

theorem sumOver_cast {m : Nat} (f : Bits m → Nat) :
    ((sumOver m f : Nat) : Int) = sumOverZ m (fun bs => (f bs : Int)) := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [sumOver, sumOverZ, Int.natCast_add, ih]

theorem sumOverZ_congr {m : Nat} {f g : Bits m → Int} (h : ∀ bs, f bs = g bs) :
    sumOverZ m f = sumOverZ m g := by
  have : f = g := funext h
  rw [this]

theorem sumOverZ_zero {m : Nat} : sumOverZ m (fun _ => 0) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [sumOverZ, ih]

theorem sumOverZ_add {m : Nat} (f g : Bits m → Int) :
    sumOverZ m (fun bs => f bs + g bs) = sumOverZ m f + sumOverZ m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumOverZ]
    rw [ih (fun bs => f (.cons false bs)) (fun bs => g (.cons false bs)),
      ih (fun bs => f (.cons true bs)) (fun bs => g (.cons true bs))]
    omega

theorem sumOverZ_ite_eq {m : Nat} (target : Bits m) (v : Int) :
    sumOverZ m (fun bs => if target = bs then v else 0) = v := by
  induction target with
  | nil => rfl
  | cons b rest ih =>
    cases b with
    | false =>
      simp only [sumOverZ, Bits.cons.injEq, true_and]
      rw [ih]; simp [sumOverZ_zero]
    | true =>
      simp only [sumOverZ, Bits.cons.injEq, true_and]
      rw [ih]; simp [sumOverZ_zero]

theorem sumOverZ_listSum {m : Nat} {α : Type} (l : List α) (F : α → Bits m → Int) :
    sumOverZ m (fun bs => (l.map fun a => F a bs).sum) = (l.map fun a => sumOverZ m (F a)).sum := by
  induction l with
  | nil => simp [sumOverZ_zero]
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [sumOverZ_add, ih]

theorem sum_mul_sum {α β : Type} (l : List α) (l' : List β) (f : α → Int) (g : β → Int) :
    (l.map f).sum * (l'.map g).sum = (l.map fun a => (l'.map fun b => f a * g b).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [Int.add_mul, ih]
    congr 1
    clear ih
    induction l' with
    | nil => simp
    | cons b l' ih' => simp only [List.map_cons, List.sum_cons]; rw [Int.mul_add, ih']

theorem sum_map_zero {α : Type} (l : List α) : (l.map fun _ => (0 : Int)).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; rfl

theorem ite_sum {α : Type} (b : Bool) (l : List α) (f : α → Int) :
    (if b then (l.map f).sum else 0) = (l.map fun a => if b then f a else 0).sum := by
  cases b
  · simp only [Bool.false_eq_true, ite_false]; exact (sum_map_zero l).symm
  · simp

/-- Sum over ordered pairs of branches with the same final state, accepting output. -/
def pairWeight {m : Nat} (ps : List (Bits m × Int)) (out : Fin m) : Int :=
  (ps.map fun p => (ps.map fun q =>
    if p.1 = q.1 ∧ p.1.get out = true then p.2 * q.2 else 0).sum).sum

theorem acceptWeight_eq_pairWeight_of_amp {m : Nat} (st : QState m) (ps : List (Bits m × Int))
    (out : Fin m) (h : ∀ bs, st.amp bs = ampOf ps bs) :
    ((acceptWeight st out : Nat) : Int) = pairWeight ps out := by
  unfold acceptWeight pairWeight
  rw [sumOver_cast]
  have hpt : ∀ bs : Bits m,
      (((if bs.get out then (st.amp bs).natAbs ^ 2 else 0 : Nat)) : Int) =
        (ps.map fun p => (ps.map fun q =>
          if p.1 = bs then (if p.1 = q.1 ∧ p.1.get out = true then p.2 * q.2 else 0) else 0).sum).sum := by
    intro bs
    have e1 : (((if bs.get out then (st.amp bs).natAbs ^ 2 else 0 : Nat)) : Int) =
        if bs.get out then st.amp bs * st.amp bs else 0 := by
      cases bs.get out
      · rfl
      · simp only [ite_true, Nat.pow_two]; exact Int.natAbs_mul_self
    rw [e1, h, ampOf, sum_mul_sum, ite_sum]
    congr 1
    apply List.map_congr_left
    intro p _
    rw [ite_sum]
    congr 1
    apply List.map_congr_left
    intro q _
    by_cases hp : p.1 = bs <;> by_cases hq : q.1 = bs <;> cases ho : bs.get out <;>
      simp [hp, hq, ho]
    intro e; exact absurd e.symm hq
  rw [sumOverZ_congr hpt, sumOverZ_listSum]
  congr 1
  apply List.map_congr_left
  intro p _
  rw [sumOverZ_listSum]
  congr 1
  apply List.map_congr_left
  intro q _
  exact sumOverZ_ite_eq p.1 _

/-- **Acceptance weight from branch pairs** (exact). -/
theorem acceptWeight_eq_pairWeight {m : Nat} (gs : List (QGate m)) (s : Bits m) (out : Fin m) :
    ((acceptWeight (evalQGates gs (basisState s)) out : Nat) : Int) = pairWeight (paths gs s) out :=
  acceptWeight_eq_pairWeight_of_amp _ _ out (evalQGates_basis_amp gs s)

/-! ## 5. The classical decision procedure -/

theorem runQuantum_hadamards {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    (runQuantum c x).hadamards = hCount c.gates := by
  unfold runQuantum
  rw [evalQGates_hadamards]
  simp [basisState]

/-- Classical path-sum simulator: accept iff `3 W ≥ 2 · 2^h`. -/
def simAccept {n : Nat} (c : QuantumCircuit n) (x : Bits n) : Bool :=
  decide (3 * pairWeight (paths c.gates (x.padZeros c.ancillas)) c.output ≥
    ((2 * 2 ^ hCount c.gates : Nat) : Int))

theorem simAccept_iff {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    simAccept c x = true ↔ accepts (runQuantum c x) c.output := by
  unfold simAccept accepts
  rw [runQuantum_hadamards]
  have hW := acceptWeight_eq_pairWeight c.gates (x.padZeros c.ancillas) c.output
  change ((acceptWeight (runQuantum c x) c.output : Nat) : Int) = _ at hW
  rw [← hW]
  generalize acceptWeight (runQuantum c x) c.output = W
  generalize 2 ^ hCount c.gates = P
  simp only [decide_eq_true_eq]
  omega

/-- **Every `BQP U` language is decided by the classical path-sum simulator** (for any
    uniformity `U`; the cost is exponential in the Hadamard count, see `simCost_le`). -/
theorem bqp_decided_by_simAccept {U : Uniformity} {L : Language} (hL : BQP U L) :
    ∃ f : QuantumFamily, U.quantum f ∧
      ∀ x : List Bool, L x ↔ simAccept (f x.length) (Bits.ofList x) = true := by
  obtain ⟨f, hU, _, _, hDec⟩ := hL
  refine ⟨f, hU, fun x => ?_⟩
  rw [simAccept_iff]
  constructor
  · exact (hDec x).1
  · intro ha
    apply Classical.byContradiction
    intro hn
    exact accepts_not_rejects _ _ ha ((hDec x).2 hn)

/-! ## 6. Cost -/

theorem hCount_append {m : Nat} (a b : List (QGate m)) : hCount (a ++ b) = hCount a + hCount b := by
  induction a with
  | nil => simp [hCount]
  | cons g a ih => cases g <;> simp only [List.cons_append, hCount, ih] <;> omega

theorem paths_length {m : Nat} (gs : List (QGate m)) :
    ∀ s, (paths gs s).length = 2 ^ hCount gs := by
  induction gs with
  | nil => intro s; rfl
  | cons g gs ih =>
    intro s
    cases g <;> simp only [paths, hCount, ih, List.length_append, List.length_map, Nat.pow_succ] <;>
      omega

/-- Number of recursive calls made by `paths` (one per gate visit or leaf). -/
def pathSteps {m : Nat} : List (QGate m) → Nat
  | [] => 1
  | .h _ :: gs => 1 + 2 * pathSteps gs
  | _ :: gs => 1 + pathSteps gs

theorem pathSteps_le {m : Nat} (gs : List (QGate m)) :
    pathSteps gs ≤ (gs.length + 1) * 2 ^ hCount gs := by
  induction gs with
  | nil => simp [pathSteps, hCount]
  | cons g gs ih =>
    have hP : 1 ≤ 2 ^ hCount gs := Nat.two_pow_pos _
    have hA : 1 + pathSteps gs ≤ (gs.length + 1 + 1) * 2 ^ hCount gs := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hB : 1 + 2 * pathSteps gs ≤ (gs.length + 1 + 1) * (2 ^ hCount gs * 2) := by
      have e : (gs.length + 1 + 1) * (2 ^ hCount gs * 2) =
          2 * ((gs.length + 1) * 2 ^ hCount gs) + 2 * 2 ^ hCount gs := by grind
      omega
    cases g <;> simp only [pathSteps, hCount, List.length_cons, Nat.pow_succ] <;> assumption

/-- Cost model: each recursive step of `paths` and each branch-pair comparison of
    `pairWeight` touches `O(m)` bits; `simCost` charges `m + 1` per step. -/
def simCost {n : Nat} (c : QuantumCircuit n) : Nat :=
  (n + c.ancillas + 1) * (pathSteps c.gates + (2 ^ hCount c.gates) * (2 ^ hCount c.gates))

theorem simCost_le {n : Nat} (c : QuantumCircuit n) :
    simCost c ≤ (n + c.ancillas + 1) * ((c.gates.length + 2) * 4 ^ hCount c.gates) := by
  unfold simCost
  apply Nat.mul_le_mul_left
  have h1 := pathSteps_le c.gates
  have h4 : (2 ^ hCount c.gates) * (2 ^ hCount c.gates) = 4 ^ hCount c.gates := by
    rw [← Nat.mul_pow]
  have h24 : 2 ^ hCount c.gates ≤ 4 ^ hCount c.gates := Nat.pow_le_pow_left (by omega) _
  have h3 : (c.gates.length + 1) * 2 ^ hCount c.gates ≤ (c.gates.length + 1) * 4 ^ hCount c.gates :=
    Nat.mul_le_mul_left _ h24
  rw [h4, show c.gates.length + 2 = (c.gates.length + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
  omega

/-! ## 7. Logarithmic Hadamard count ⇒ polynomial cost -/

theorem PolyBounded.mono {f g : Nat → Nat} (h : ∀ n, f n ≤ g n) (hg : PolyBounded g) :
    PolyBounded f := by
  obtain ⟨c, k, hk⟩ := hg
  exact ⟨c, k, fun n => Nat.le_trans (h n) (hk n)⟩

theorem PolyBounded.mul {f g : Nat → Nat} (hf : PolyBounded f) (hg : PolyBounded g) :
    PolyBounded (fun n => f n * g n) := by
  obtain ⟨c1, k1, h1⟩ := hf
  obtain ⟨c2, k2, h2⟩ := hg
  refine ⟨c1 * c2, k1 + k2, fun n => ?_⟩
  calc f n * g n ≤ (c1 * (n + 1) ^ k1) * (c2 * (n + 1) ^ k2) := Nat.mul_le_mul (h1 n) (h2 n)
    _ = c1 * c2 * (n + 1) ^ (k1 + k2) := by rw [Nat.pow_add]; grind

theorem PolyBounded.add {f g : Nat → Nat} (hf : PolyBounded f) (hg : PolyBounded g) :
    PolyBounded (fun n => f n + g n) := by
  obtain ⟨c1, k1, h1⟩ := hf
  obtain ⟨c2, k2, h2⟩ := hg
  refine ⟨c1 + c2, k1 + k2, fun n => ?_⟩
  show f n + g n ≤ _
  have e1 : (n + 1) ^ k1 ≤ (n + 1) ^ (k1 + k2) := Nat.pow_le_pow_right (by omega) (by omega)
  have e2 : (n + 1) ^ k2 ≤ (n + 1) ^ (k1 + k2) := Nat.pow_le_pow_right (by omega) (by omega)
  have := h1 n
  have := h2 n
  have := Nat.mul_le_mul_left c1 e1
  have := Nat.mul_le_mul_left c2 e2
  rw [Nat.add_mul]
  omega

theorem PolyBounded.const (a : Nat) : PolyBounded (fun _ => a) :=
  ⟨a, 0, fun n => by simp⟩

theorem PolyBounded.succ_pow (k : Nat) : PolyBounded (fun n => (n + 1) ^ k) :=
  ⟨1, k, fun n => by simp⟩

theorem two_pow_log2_le (n : Nat) : 2 ^ Nat.log2 n ≤ n + 1 := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; decide
  · have := Nat.log2_self_le (n := n) (by omega)
    omega

/-- Families whose `n`-th circuit has at most `c · log₂ n + d` Hadamard gates. -/
def LogHadamard (f : QuantumFamily) : Prop :=
  ∃ c d : Nat, ∀ n, hCount (f n).gates ≤ c * Nat.log2 n + d

theorem four_pow_logHadamard_le {h c d n : Nat} (hh : h ≤ c * Nat.log2 n + d) :
    4 ^ h ≤ 4 ^ d * (n + 1) ^ (2 * c) := by
  calc 4 ^ h ≤ 4 ^ (c * Nat.log2 n + d) := Nat.pow_le_pow_right (by omega) hh
    _ = 4 ^ d * (2 ^ Nat.log2 n) ^ (2 * c) := by
        have e1 : (2 ^ Nat.log2 n) ^ (2 * c) = 4 ^ (c * Nat.log2 n) := by
          rw [← Nat.pow_mul, show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_mul]
          congr 1
          rw [Nat.mul_comm (Nat.log2 n), Nat.mul_assoc, Nat.mul_comm c]
        rw [e1, Nat.pow_add, Nat.mul_comm]
    _ ≤ 4 ^ d * (n + 1) ^ (2 * c) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (two_pow_log2_le n) _)

/-- **Log-Hadamard fragment is classically polynomial** (in the `simCost` model): if the
    family has polynomially many ancillas and gates and `O(log n)` Hadamards, the path-sum
    simulator's cost is polynomial in `n`. -/
theorem logHadamard_simCost_poly {f : QuantumFamily}
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hLog : LogHadamard f) :
    PolyBounded (fun n => simCost (f n)) := by
  obtain ⟨c, d, hcd⟩ := hLog
  apply PolyBounded.mono (fun n => Nat.le_trans (simCost_le (f n))
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (four_pow_logHadamard_le (hcd n)))))
  apply PolyBounded.mul
  · exact PolyBounded.add (PolyBounded.add (PolyBounded.mono (fun n => by rw [Nat.pow_one]; omega) (PolyBounded.succ_pow 1)) hAnc)
      (PolyBounded.const 1)
  · apply PolyBounded.mul (PolyBounded.add hGates (PolyBounded.const 2))
    exact PolyBounded.mul (PolyBounded.const _) (PolyBounded.succ_pow _)

/-- Combined statement for the fragment: a `BQP U` language decided by a log-Hadamard
    family is decided by the classical simulator `simAccept` with polynomial `simCost`. -/
theorem logHadamard_bqp_classical {U : Uniformity} {L : Language} {f : QuantumFamily}
    (_hU : U.quantum f) (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length)) (hDec : DecidesQuantum f L)
    (hLog : LogHadamard f) :
    (∀ x : List Bool, L x ↔ simAccept (f x.length) (Bits.ofList x) = true) ∧
      PolyBounded (fun n => simCost (f n)) := by
  refine ⟨fun x => ?_, logHadamard_simCost_poly hAnc hGates hLog⟩
  rw [simAccept_iff]
  constructor
  · exact (hDec x).1
  · intro ha
    apply Classical.byContradiction
    intro hn
    exact accepts_not_rejects _ _ ha ((hDec x).2 hn)

/-! ## 8. Hadamard-free circuits are classical -/

/-- Deterministic basis-state evaluation (H gates ignored; only meaningful when H-free). -/
def classRun {m : Nat} : List (QGate m) → Bits m → Bits m
  | [], s => s
  | .x t :: gs, s => classRun gs (s.flip t)
  | .cnot c t _ :: gs, s => classRun gs (cnotBit c t s)
  | .toffoli c1 c2 t _ _ :: gs, s => classRun gs (toffoliBit c1 c2 t s)
  | .h _ :: gs, s => classRun gs s

theorem hfree_paths {m : Nat} (gs : List (QGate m)) :
    ∀ s, hCount gs = 0 → paths gs s = [(classRun gs s, 1)] := by
  induction gs with
  | nil => intro s _; rfl
  | cons g gs ih =>
    intro s hh
    cases g with
    | x t => exact ih _ hh
    | cnot c t _ => exact ih _ hh
    | toffoli c1 c2 t _ _ => exact ih _ hh
    | h t => simp [hCount] at hh

/-- H-free circuits are deterministic: acceptance weight is `0` or `1`. -/
theorem hfree_acceptWeight {m : Nat} (gs : List (QGate m)) (s : Bits m) (out : Fin m)
    (hh : hCount gs = 0) :
    acceptWeight (evalQGates gs (basisState s)) out = if (classRun gs s).get out then 1 else 0 := by
  have e := acceptWeight_eq_pairWeight gs s out
  rw [hfree_paths gs s hh] at e
  simp only [pairWeight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, true_and] at e
  cases ho : (classRun gs s).get out <;> simp [ho] at e ⊢ <;> omega

theorem Bits.get_cons_succ {m : Nat} (b : Bool) (s : Bits m) (i : Fin m) :
    (Bits.cons b s).get i.succ = s.get i := rfl

theorem Bits.set_cons_succ {m : Nat} (b : Bool) (s : Bits m) (i : Fin m) (v : Bool) :
    (Bits.cons b s).set i.succ v = Bits.cons b (s.set i v) := rfl

theorem Bits.flip_cons_succ {m : Nat} (b : Bool) (s : Bits m) (i : Fin m) :
    (Bits.cons b s).flip i.succ = Bits.cons b (s.flip i) := rfl

theorem toffoliBit_cons_succ {m : Nat} (v : Bool) (a b t : Fin m) (s : Bits m) :
    toffoliBit a.succ b.succ t.succ (Bits.cons v s) = Bits.cons v (toffoliBit a b t s) := by
  unfold toffoliBit
  rw [Bits.get_cons_succ, Bits.get_cons_succ]
  split <;> rfl

theorem toffoliBit_zero_cons {m : Nat} (t : Fin m) (s : Bits m) :
    toffoliBit 0 0 t.succ (Bits.cons false s) = Bits.cons false s := rfl

/-- Classical (NAND-XOR) gates implementing one H-free quantum gate, using wire `0` as a
    constant-zero ancilla and shifting every original wire by one. -/
def compileHFreeGate {m : Nat} : QGate m → List (ClassicalGate (m + 1))
  | .x t => [⟨0, 0, t.succ, (Fin.succ_ne_zero t).symm, (Fin.succ_ne_zero t).symm⟩]
  | .cnot c t h =>
    [⟨c.succ, c.succ, t.succ, fun e => h (Fin.succ_inj.mp e), fun e => h (Fin.succ_inj.mp e)⟩,
     ⟨0, 0, t.succ, (Fin.succ_ne_zero t).symm, (Fin.succ_ne_zero t).symm⟩]
  | .toffoli c1 c2 t h1 h2 =>
    [⟨c1.succ, c2.succ, t.succ, fun e => h1 (Fin.succ_inj.mp e), fun e => h2 (Fin.succ_inj.mp e)⟩,
     ⟨0, 0, t.succ, (Fin.succ_ne_zero t).symm, (Fin.succ_ne_zero t).symm⟩]
  | .h _ => []

def compileHFree {m : Nat} (gs : List (QGate m)) : List (ClassicalGate (m + 1)) :=
  gs.flatMap compileHFreeGate

theorem compileHFree_length {m : Nat} (gs : List (QGate m)) :
    (compileHFree gs).length ≤ 2 * gs.length := by
  induction gs with
  | nil => simp [compileHFree]
  | cons g gs ih =>
    simp only [compileHFree, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    cases g <;> simp only [compileHFreeGate, List.length_cons, List.length_nil] <;> omega

theorem evalClassicalGates_append {m : Nat} (a b : List (ClassicalGate m)) (s : Bits m) :
    evalClassicalGates (a ++ b) s = evalClassicalGates b (evalClassicalGates a s) := by
  simp [evalClassicalGates, List.foldl_append]

theorem compileHFree_correct {m : Nat} (gs : List (QGate m)) :
    ∀ s, hCount gs = 0 →
      evalClassicalGates (compileHFree gs) (Bits.cons false s) = Bits.cons false (classRun gs s) := by
  induction gs with
  | nil => intro s _; rfl
  | cons g gs ih =>
    intro s hh
    simp only [compileHFree, List.flatMap_cons] at ih ⊢
    rw [evalClassicalGates_append]
    cases g with
    | x t =>
      have : evalClassicalGates (compileHFreeGate (.x t)) (Bits.cons false s) =
          Bits.cons false (s.flip t) := rfl
      rw [this]; exact ih _ hh
    | cnot c t hct =>
      have : evalClassicalGates (compileHFreeGate (.cnot c t hct)) (Bits.cons false s) =
          Bits.cons false (cnotBit c t s) := by
        simp only [compileHFreeGate, evalClassicalGates, List.foldl_cons, List.foldl_nil,
          evalClassicalGate]
        rw [toffoliBit_cons_succ, Bits.flip_cons_succ, toffoliBit_zero_cons, Bits.flip_cons_succ,
          Bits.flip_flip]
        unfold toffoliBit cnotBit
        simp
      rw [this]; exact ih _ hh
    | toffoli c1 c2 t h1 h2 =>
      have : evalClassicalGates (compileHFreeGate (.toffoli c1 c2 t h1 h2)) (Bits.cons false s) =
          Bits.cons false (toffoliBit c1 c2 t s) := by
        simp only [compileHFreeGate, evalClassicalGates, List.foldl_cons, List.foldl_nil,
          evalClassicalGate]
        rw [toffoliBit_cons_succ, Bits.flip_cons_succ, toffoliBit_zero_cons, Bits.flip_cons_succ,
          Bits.flip_flip]
      rw [this]; exact ih _ hh
    | h t => simp [hCount] at hh

/-- The classical circuit obtained from an H-free quantum circuit (one extra zero ancilla). -/
def compileHFreeCircuit {n : Nat} (c : QuantumCircuit n) : ClassicalCircuit n where
  ancillas := c.ancillas + 1
  gates := compileHFree c.gates
  output := c.output.succ

theorem compileHFreeCircuit_eval {n : Nat} (c : QuantumCircuit n) (x : Bits n)
    (hh : hCount c.gates = 0) :
    evalClassical (compileHFreeCircuit c) x = true ↔ accepts (runQuantum c x) c.output := by
  have hc : evalClassical (compileHFreeCircuit c) x = (classRun c.gates (x.padZeros c.ancillas)).get c.output := by
    show (evalClassicalGates (compileHFree c.gates) (Bits.cons false (x.padZeros c.ancillas))).get
      c.output.succ = _
    rw [compileHFree_correct c.gates _ hh]
    rfl
  unfold accepts
  rw [runQuantum_hadamards, hh, hc]
  unfold runQuantum
  rw [hfree_acceptWeight _ _ _ hh]
  cases (classRun c.gates (x.padZeros c.ancillas)).get c.output <;> simp

/-- **H-free BQP families give `P/poly`**: a bounded-error family with no Hadamard gates is a
    deterministic reversible classical computation, and compiles to a classical family with
    `ancillas + 1` wires and at most twice as many gates. (For `UniformP` one would also need
    the compiled family to be P-uniform, i.e. a TM for the compiler; not done in this file.
    The uniform statement is `LogHUniform.hfree_puniform_bqp_in_uniformP`, obtained by viewing an
    H-free family as a log-Hadamard family with `c = d = 0`; it uses the general log-Hadamard
    compiler, not a dedicated gate-by-gate machine for `compileHFree`.) -/
theorem hfree_bqp_in_P_nonUniform {L : Language} {f : QuantumFamily}
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length)) (hDec : DecidesQuantum f L)
    (hH : ∀ n, hCount (f n).gates = 0) :
    P Uniformity.nonUniform L := by
  refine ⟨fun n => compileHFreeCircuit (f n), trivial, ?_, ?_, ?_⟩
  · exact PolyBounded.add hAnc (PolyBounded.const 1)
  · exact PolyBounded.mono (fun n => compileHFree_length (f n).gates) (PolyBounded.scale 2 hGates)
  · intro x
    rw [compileHFreeCircuit_eval _ _ (hH _)]
    constructor
    · exact (hDec x).1
    · intro ha
      apply Classical.byContradiction
      intro hn
      exact accepts_not_rejects _ _ ha ((hDec x).2 hn)

/-! ## 9. Where the method fails for general BQP -/

/-- `H_i H_i` on every wire `i`: `2(n+1)` Hadamards, acts as `2^(n+1) · id`. -/
def doubleHWall : QuantumFamily := fun n =>
  { ancillas := 1
    gates := (List.finRange (n + 1)).flatMap fun i => [QGate.h i, QGate.h i]
    output := 0 }

theorem hCount_doubleH {m : Nat} (l : List (Fin m)) :
    hCount (l.flatMap fun i => [QGate.h i, QGate.h i]) = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, hCount, List.length_cons] at ih ⊢
    omega

theorem applyQGate_hh_amp {m : Nat} (t : Fin m) (st : QState m) (bs : Bits m) :
    (applyQGate (.h t) (applyQGate (.h t) st)).amp bs = 2 * st.amp bs := by
  simp only [applyQGate, Bits.get_set_same, Bits.set_set_same, ite_true, Bool.false_eq_true,
    ite_false]
  have hsg := Bits.set_get bs t
  cases hb : bs.get t
  · rw [hb] at hsg
    simp only [Bool.false_eq_true, ite_false, hsg]
    omega
  · rw [hb] at hsg
    simp only [ite_true, hsg]
    omega

theorem doubleH_amp {m : Nat} (l : List (Fin m)) :
    ∀ (st : QState m) (bs : Bits m),
      (evalQGates (l.flatMap fun i => [QGate.h i, QGate.h i]) st).amp bs = 2 ^ l.length * st.amp bs := by
  induction l with
  | nil => intro st bs; simp [evalQGates]
  | cons i l ih =>
    intro st bs
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, evalQGates_cons,
      List.length_cons]
    have hamp : (applyQGate (.h i) (applyQGate (.h i) st)).amp = (st.smul 2).amp :=
      funext (applyQGate_hh_amp i st)
    rw [evalQGates_amp_congr _ _ _ hamp, evalQGates_smul]
    show 2 * (evalQGates _ st).amp bs = _
    rw [ih, Int.pow_succ]
    grind

theorem doubleHWall_hCount (n : Nat) : hCount (doubleHWall n).gates = 2 * (n + 1) := by
  show hCount ((List.finRange (n + 1)).flatMap fun i => [QGate.h i, QGate.h i]) = _
  rw [hCount_doubleH, List.length_finRange]

/-- The family decides the empty language with bounded error (it always rejects). -/
theorem doubleHWall_decides : DecidesQuantum doubleHWall (fun _ => False) := by
  intro x
  refine ⟨fun h => h.elim, fun _ => ?_⟩
  have h0 : acceptWeight (evalQGates ((List.finRange (x.length + 1)).flatMap
      fun i => [QGate.h i, QGate.h i]) (basisState ((Bits.ofList x).padZeros 1)))
      (0 : Fin (x.length + 1)) = 0 := by
    unfold acceptWeight
    refine Eq.trans (sumOver_congr (g := fun _ => 0) ?_) sumOver_zero
    intro bs
    rw [doubleH_amp]
    cases hb : bs.get 0
    · rfl
    · have hne : bs ≠ (Bits.ofList x).padZeros 1 := by
        intro e; rw [e] at hb; exact Bool.false_ne_true hb
      simp [basisState, hne]
  show 3 * acceptWeight (evalQGates ((List.finRange (x.length + 1)).flatMap
      fun i => [QGate.h i, QGate.h i]) (basisState ((Bits.ofList x).padZeros 1)))
      (0 : Fin (x.length + 1)) ≤ 2 ^ _
  rw [h0, Nat.mul_zero]
  exact Nat.zero_le _

theorem doubleHWall_paths_length (n : Nat) (s : Bits (n + (doubleHWall n).ancillas)) :
    (paths (doubleHWall n).gates s).length = 4 ^ (n + 1) := by
  rw [paths_length, doubleHWall_hCount, Nat.pow_mul]

/-- The double-H family is a bounded-error, polynomial-size family whose Hadamard count is
    not `O(log n)`. -/
theorem doubleHWall_not_logHadamard : ¬ LogHadamard doubleHWall := by
  rintro ⟨c, d, hcd⟩
  let j := 2 * c + d + 1
  have hj := hcd (2 ^ (2 * j))
  rw [doubleHWall_hCount, Nat.log2_two_pow] at hj
  have hj1 : j + 1 ≤ 2 ^ j := Nat.lt_two_pow_self
  have hsq : (j + 1) * (j + 1) ≤ 2 ^ (2 * j) := by
    rw [Nat.two_mul, Nat.pow_add]; exact Nat.mul_le_mul hj1 hj1
  have hd : d ≤ d * j := Nat.le_mul_of_pos_right d (by omega)
  have hjj : j * j = 2 * c * j + d * j + j := by
    show (2 * c + d + 1) * j = _
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
  have hexp : (j + 1) * (j + 1) = j * j + 2 * j + 1 := by grind
  have hc2 : c * (2 * j) = 2 * c * j := by grind
  omega

/-- **Failure lemma.** "Every polynomial-size bounded-error family has `O(log n)` Hadamards"
    is false, so the path-sum simulator is not polynomial on all BQP families. This refutes
    a property of circuit families, NOT `BQP ⊆ P`: the language here (empty) is trivially in
    `P`; a different family deciding a hard language with few Hadamards might exist. -/
theorem not_all_bqp_families_logHadamard :
    ¬ ∀ (f : QuantumFamily) (L : Language),
        PolyBounded (fun n => (f n).ancillas) → PolyBounded (fun n => (f n).gates.length) →
        DecidesQuantum f L → LogHadamard f := by
  intro h
  apply doubleHWall_not_logHadamard
  apply h doubleHWall (fun _ => False) (PolyBounded.const 1) _ doubleHWall_decides
  refine ⟨2, 1, fun n => ?_⟩
  show ((List.finRange (n + 1)).flatMap fun i => [QGate.h i, QGate.h i]).length ≤ _
  have : ∀ (l : List (Fin (n + 1))), (l.flatMap fun i => [QGate.h i, QGate.h i]).length = 2 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih => simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]; omega
  rw [this, List.length_finRange]
  simp

/-- The missing lemma for `UniformBQP ⊆ UniformP` by this method: every `UniformBQP` language
    has a P-uniform polynomial family with `O(log n)` Hadamards. Not proved (and not expected:
    it would make factoring classically tractable at the circuit level). -/
def LogHadamardLemma : Prop :=
  ∀ L, UniformBQP L → ∃ f : QuantumFamily, Uniformity.pUniform.quantum f ∧
    PolyBounded (fun n => (f n).ancillas) ∧ PolyBounded (fun n => (f n).gates.length) ∧
    DecidesQuantum f L ∧ LogHadamard f

/-- If the missing lemma held, every `UniformBQP` language would be decided by `simAccept`
    with polynomial `simCost` (still short of `UniformP`: a TM implementation is missing). -/
theorem logHadamardLemma_suffices (h : LogHadamardLemma) (L : Language) (hL : UniformBQP L) :
    ∃ f : QuantumFamily, Uniformity.pUniform.quantum f ∧
      (∀ x : List Bool, L x ↔ simAccept (f x.length) (Bits.ofList x) = true) ∧
      PolyBounded (fun n => simCost (f n)) := by
  obtain ⟨f, hU, hA, hG, hD, hLog⟩ := h L hL
  exact ⟨f, hU, logHadamard_bqp_classical hU hA hG hD hLog⟩

end PvsBQP
