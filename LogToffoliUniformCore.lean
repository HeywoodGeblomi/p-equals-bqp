import LogToffoliSimulation
import CliffordUniformCore

/-!
# Oblivious Classical Circuit Compiler for `O(log n)`-Toffoli Quantum Circuits

Given any quantum circuit `c : QuantumCircuit n` on `M = n + c.ancillas` qubits with
`T = toffoliCount c.gates` Toffoli gates (and **arbitrary** Hadamard count), we compile
`LogToffoliSimulation.logToffoliSimAccept c` into an explicit oblivious NAND-XOR classical
circuit `compileLogToffoli c : ClassicalCircuit n`.

## Key mathematical trick
Every `Toffoli(a, b, t)` gate conjugates any real Pauli `P` into at most 4 terms at scale `2`,
whose weights are all `±1` (or a single weight-`2` term, split into two `+1` slots and two
inactive `0` slots). Thus `conjObsGates c.gates [(1, pauliZ c.output)]` decomposes into
**exactly `4 ^ T`** fixed-slot branches `k ∈ {0, …, 4 ^ T - 1}`, each contributing
`contrib_k(x) ∈ {-1, 0, +1}` to `logToffoliSimExp c x`.

Each branch `k` runs on its own fresh wire block of size `R = 3 * M + T + 14` (backward Pauli
conjugation + input dot product + no-X check + shift controls) and shifts a one-hot unary
accumulator of width `N = 2 * 4 ^ T + 1` (reusing `LHC.cellGates` and `LHC.outGates`),
testing `3 * i + 2 ^ T ≤ 3 * 4 ^ T` at the end.

## Main theorems
* `compileLogToffoli_correct`:
  `evalClassical (compileLogToffoli c) x = true ↔ accepts (runQuantum c x) c.output` (unconditional).
* `compileLogToffoli_size_poly`:
  polynomial ancillas and gate count for every polynomial-size `LogToffoli` family.
-/

namespace PvsBQP
namespace LogToffoliUniform

open LHC

private theorem ite_pos {α : Type} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by simp [h]

private theorem ite_neg {α : Type} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by simp [h]

private theorem dite_pos {α : Type} {p : Prop} [Decidable p] {a : p → α} {b : ¬ p → α}
    (h : p) : (if hp : p then a hp else b hp) = a h := by simp [h]

/-! ## 1. Fixed-4-slot Heisenberg Pauli-branching semantics -/

/-- State of a single fixed-slot Pauli branch. -/
structure BState (m : Nat) where
  active : Bool
  p : Pauli m

/-- Decidable check that `p.x` is identically `false`. -/
def noX {m : Nat} (p : Pauli m) : Bool :=
  (List.range m).all fun i => if h : i < m then !p.x ⟨i, h⟩ else true

theorem noX_eq_true {m : Nat} (p : Pauli m) :
    noX p = true ↔ ∀ i : Fin m, p.x i = false := by
  unfold noX
  rw [List.all_eq_true]
  constructor
  · intro h i
    have hi := h i.val (List.mem_range.mpr i.isLt)
    simp only [i.isLt, ↓reduceDIte, Bool.not_eq_true'] at hi
    exact hi
  · intro h i hi
    have hlt := List.mem_range.mp hi
    simp only [hlt, ↓reduceDIte, h ⟨i, hlt⟩, Bool.not_false]

theorem any_eq_not_noX {m : Nat} (p : Pauli m) :
    ((List.finRange m).any fun j => p.x j) = !noX p := by
  cases h : noX p with
  | true =>
    have hall := (noX_eq_true p).mp h
    simp only [Bool.not_true, List.any_eq_false]
    intro j _; simp [hall j]
  | false =>
    simp only [Bool.not_false, List.any_eq_true]
    have hnot : ¬ ∀ i : Fin m, p.x i = false := fun hall => by
      have := (noX_eq_true p).mpr hall; rw [h] at this; cases this
    have hex : ∃ i : Fin m, p.x i = true := by
      -- constructive search via List.finRange
      by_cases h1 : (List.finRange m).any (fun j => p.x j) = true
      · obtain ⟨i, _, hi⟩ := List.any_eq_true.mp h1
        exact ⟨i, hi⟩
      · exfalso; apply hnot; intro i
        have hf := List.any_eq_false.mp (Bool.eq_false_iff.mpr h1) i (List.mem_finRange i)
        exact Bool.eq_false_iff.mpr hf
    obtain ⟨i, hi⟩ := hex
    exact ⟨i, List.mem_finRange i, hi⟩

/-- Signed contribution `∈ {-1, 0, +1}` of a branch state on computational basis state `s`. -/
def evalBState {m : Nat} (st : BState m) (s : Bits m) : Int :=
  if st.active then evalPauliBasis st.p s else 0

/-- Expectation value of a branch state against an arbitrary amplitude function `f`. -/
def bstateExp {m : Nat} (st : BState m) (f : Bits m → Int) : Int :=
  if st.active then pauliExp st.p f else 0

theorem bstateExp_basisState {m : Nat} (st : BState m) (s : Bits m) :
    bstateExp st (basisState s).amp = evalBState st s := by
  unfold bstateExp evalBState
  split
  · exact pauliExp_basisState st.p s
  · rfl

/-- Exact 4-slot decomposition `(active, flipSign, dxt, dza, dzb)` of `toffoliDelta xa xb zt`
    for `s ∈ {0, 1, 2, 3}`, with every active slot having unit weight `±1`. -/
def toffoliSlot (xa xb zt : Bool) (s : Nat) : Bool × Bool × Bool × Bool × Bool :=
  match s % 4 with
  | 0 => (true, false, false, false, false)
  | 1 => (true, xa && xb, false, xor xb ((!xa && !xb) && zt), xa)
  | 2 =>
    let q := !xa && !xb && !zt
    (!q, false, !(!xa && !xb), xa && zt, !xa && zt)
  | _ =>
    let q := !xa && !xb && !zt
    (!q, xor (!(xa && xb)) q, !(!xa && !xb),
      xor (xor xb zt) (!xa && (xb && zt)), xor xa (!xa && zt))

theorem toffoliSlot_sum (xa xb zt : Bool) (g : Bool → Bool → Bool → Int) :
    ((List.range 4).map fun s =>
      let r := toffoliSlot xa xb zt s
      if r.1 then (if r.2.1 then (-1 : Int) else 1) * g r.2.2.1 r.2.2.2.1 r.2.2.2.2 else 0).sum =
    ((toffoliDelta xa xb zt).map fun d => d.1 * g d.2.1 d.2.2.1 d.2.2.2).sum := by
  cases xa <;> cases xb <;> cases zt <;>
    simp [toffoliSlot, toffoliDelta, List.range_succ] <;> omega

/-- Single backward-conjugation step on a `BState m` for gate `g` and slot `s`. -/
def stepBranch {m : Nat} (g : QGate m) (s : Nat) (st : BState m) : BState m :=
  match g with
  | .x t => { active := st.active, p := conjGate (.x t) st.p }
  | .cnot c t h => { active := st.active, p := conjGate (.cnot c t h) st.p }
  | .h t => { active := st.active, p := conjGate (.h t) st.p }
  | .toffoli a b t ha _ =>
    if a = b then
      if s % 4 < 2 then
        { active := st.active, p := conjGate (.cnot a t ha) st.p }
      else
        { active := false, p := st.p }
    else
      let r := toffoliSlot (st.p.x a) (st.p.x b) (st.p.z t) s
      { active := st.active && r.1
        p := {
          x := fun i => if i = t then xor (st.p.x t) r.2.2.1 else st.p.x i
          z := fun i => if i = a then xor (st.p.z a) r.2.2.2.1
                        else if i = b then xor (st.p.z b) r.2.2.2.2
                        else st.p.z i
          sign := xor st.p.sign r.2.1
        } }

/-- Execute a reversed gate list `gsRev` on a branch state, consuming base-4 digits of `k`. -/
def evalBranchRev {m : Nat} : List (QGate m) → Nat → BState m → BState m
  | [], _, st => st
  | g :: rest, k, st =>
    match g with
    | .toffoli _ _ _ _ _ => evalBranchRev rest (k / 4) (stepBranch g (k % 4) st)
    | _ => evalBranchRev rest k (stepBranch g 0 st)

theorem toffoliCount_append {m : Nat} (a b : List (QGate m)) :
    toffoliCount (a ++ b) = toffoliCount a + toffoliCount b := by
  induction a with
  | nil => simp [toffoliCount]
  | cons g rest ih =>
    cases g <;> simp [toffoliCount, ih] <;> omega

theorem toffoliCount_reverse {m : Nat} (gs : List (QGate m)) :
    toffoliCount gs.reverse = toffoliCount gs := by
  induction gs with
  | nil => rfl
  | cons g rest ih =>
    rw [List.reverse_cons, toffoliCount_append, ih]
    cases g <;> simp [toffoliCount] <;> omega

theorem evalBranchRev_append {m : Nat} (a b : List (QGate m)) (k : Nat) (st : BState m) :
    evalBranchRev (a ++ b) k st =
    evalBranchRev b (k / 4 ^ toffoliCount a) (evalBranchRev a k st) := by
  induction a generalizing k st with
  | nil => simp [evalBranchRev, toffoliCount]
  | cons g rest ih =>
    cases g with
    | x _ =>
      simp only [List.cons_append, evalBranchRev, toffoliCount]
      exact ih k (stepBranch _ 0 st)
    | cnot _ _ _ =>
      simp only [List.cons_append, evalBranchRev, toffoliCount]
      exact ih k (stepBranch _ 0 st)
    | h _ =>
      simp only [List.cons_append, evalBranchRev, toffoliCount]
      exact ih k (stepBranch _ 0 st)
    | toffoli a' b' t' ha hb =>
      simp only [List.cons_append, evalBranchRev, toffoliCount]
      rw [ih (k / 4) (stepBranch (.toffoli a' b' t' ha hb) (k % 4) st)]
      have hdiv : k / 4 / 4 ^ toffoliCount rest = k / 4 ^ (toffoliCount rest + 1) := by
        rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
      rw [hdiv]

private theorem mod_mul_div_four (k P : Nat) :
    k % (4 * P) % 4 = k % 4 ∧ k % (4 * P) / 4 = k / 4 % P := by
  have hmod4 : k % (4 * P) % 4 = k % 4 := Nat.mod_mod_of_dvd k (Nat.dvd_mul_right 4 P)
  by_cases hP : P = 0
  · subst hP; simp
  · have h1 : 4 * (P * (k / (4 * P))) + k % (4 * P) = k := by
      rw [← Nat.mul_assoc]; exact Nat.div_add_mod k (4 * P)
    have h2 : 4 * (k % (4 * P) / 4) + k % (4 * P) % 4 = k % (4 * P) := Nat.div_add_mod _ 4
    have h4 : 4 * (k / 4) + k % 4 = k := Nat.div_add_mod k 4
    have hdiv : k / 4 = P * (k / (4 * P)) + k % (4 * P) / 4 := by omega
    have hlt : k % (4 * P) / 4 < P := by
      have : k % (4 * P) < 4 * P := Nat.mod_lt k (by omega)
      omega
    have hdiv4 : k % (4 * P) / 4 = k / 4 % P := by
      rw [hdiv, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    exact ⟨hmod4, hdiv4⟩

theorem evalBranchRev_mod {m : Nat} (gs : List (QGate m)) (k : Nat) (st : BState m) :
    evalBranchRev gs k st = evalBranchRev gs (k % 4 ^ toffoliCount gs) st := by
  induction gs generalizing k st with
  | nil => rfl
  | cons g rest ih =>
    cases g with
    | x _ =>
      simp only [evalBranchRev, toffoliCount]
      exact ih k (stepBranch _ 0 st)
    | cnot _ _ _ =>
      simp only [evalBranchRev, toffoliCount]
      exact ih k (stepBranch _ 0 st)
    | h _ =>
      simp only [evalBranchRev, toffoliCount]
      exact ih k (stepBranch _ 0 st)
    | toffoli a' b' t' ha hb =>
      simp only [evalBranchRev, toffoliCount]
      have hpow : 4 ^ (toffoliCount rest + 1) = 4 * 4 ^ toffoliCount rest := by
        rw [Nat.pow_succ, Nat.mul_comm]
      have ⟨hmod4, hdiv4⟩ := mod_mul_div_four k (4 ^ toffoliCount rest)
      rw [hpow, hmod4, hdiv4]
      exact ih (k / 4) (stepBranch (.toffoli a' b' t' ha hb) (k % 4) st)

theorem pauliExp_xorSign {m : Nat} (p : Pauli m) (b : Bool) (f : Bits m → Int) :
    pauliExp { p with sign := xor p.sign b } f =
    (if b then (-1 : Int) else 1) * pauliExp p f := by
  cases p with
  | mk px pz ps =>
    unfold pauliExp
    have hmul : ∀ (k : Nat) (g : Bits k → Int) (a : Int),
        sumOverInt k (fun bs => a * g bs) = a * sumOverInt k g := by
      intro k g a
      induction k with
      | zero => rfl
      | succ k ih =>
        simp only [sumOverInt, ih, Int.mul_add]
    rw [← hmul]
    apply sumOverInt_congr
    intro bs
    cases b <;> cases ps <;> cases hbd : bitDot pz bs.get <;>
      simp [applyPauli, sgn, hbd, Int.mul_neg]

theorem obsExp_conjObsGate_branch {m : Nat} (g : QGate m) (st : BState m) (f : Bits m → Int) :
    obsExp (conjObsGate g [(if st.active then (1 : Int) else 0, st.p)]) f =
    ((List.range (if toffoliCount [g] = 0 then 1 else 4)).map fun slot =>
      bstateExp (stepBranch g slot st) f).sum := by
  cases g with
  | x t =>
    cases hact : st.active <;>
      simp [toffoliCount, conjObsGate, conjGateBranch, obsExp, stepBranch, bstateExp, List.range_succ, hact]
  | cnot c t h =>
    cases hact : st.active <;>
      simp [toffoliCount, conjObsGate, conjGateBranch, obsExp, stepBranch, bstateExp, List.range_succ, hact]
  | h t =>
    cases hact : st.active <;>
      simp [toffoliCount, conjObsGate, conjGateBranch, obsExp, stepBranch, bstateExp, List.range_succ, hact]
  | toffoli a b t ha hb =>
    have h10 : ¬ (toffoliCount [QGate.toffoli a b t ha hb] = 0) := by simp [toffoliCount]
    rw [ite_neg h10]
    cases hact : st.active with
    | false =>
      have h0 : ∀ l : PauliObs m, obsExp (l.map fun r => ((0 : Int) * r.1, r.2)) f = 0 := by
        intro l; induction l with
        | nil => rfl
        | cons x xs ih => rw [List.map_cons, obsExp, ih]; simp
      simp only [Bool.false_eq_true, ↓reduceIte, conjObsGate, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      rw [h0]
      by_cases hab : a = b <;> simp [hab, stepBranch, bstateExp, hact, List.range_succ]
    | true =>
      have h1 : ∀ l : PauliObs m, obsExp (l.map fun r => ((1 : Int) * r.1, r.2)) f = obsExp l f := by
        intro l; induction l with
        | nil => rfl
        | cons x xs ih => rw [List.map_cons, obsExp, ih]; simp [obsExp]
      simp only [↓reduceIte, conjObsGate, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [h1]
      simp only [conjGateBranch]
      by_cases hab : a = b
      · simp [hab, obsExp, List.range_succ, stepBranch, bstateExp, hact]
        omega
      · simp only [hab, ↓reduceIte]
        have hsum_delta : ∀ (ds : List (Int × Bool × Bool × Bool)),
            obsExp (ds.map (applyToffoliDelta a b t st.p)) f =
            (ds.map fun d => d.1 * pauliExp (applyToffoliDelta a b t st.p (1, d.2.1, d.2.2.1, d.2.2.2)).2 f).sum := by
          intro ds
          induction ds with
          | nil => rfl
          | cons d rest ih =>
            simp only [List.map_cons, obsExp, List.sum_cons, ih, applyToffoliDelta]
        rw [hsum_delta]
        have hmatch := toffoliSlot_sum (st.p.x a) (st.p.x b) (st.p.z t)
          (fun dxt dza dzb => pauliExp (applyToffoliDelta a b t st.p (1, dxt, dza, dzb)).2 f)
        rw [← hmatch]
        congr 1
        apply List.map_congr_left
        intro slot _
        simp only [stepBranch, hab, ↓reduceIte, hact, Bool.true_and, bstateExp, applyToffoliDelta]
        split
        · exact (pauliExp_xorSign _ _ f).symm
        · rfl

theorem list_sum_range_mul (a b : Nat) (f : Nat → Int) :
    ((List.range (a * b)).map f).sum =
    ((List.range a).map fun q => ((List.range b).map fun r => f (q * b + r)).sum).sum := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, List.range_add, List.map_append, List.sum_append, ih,
      List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Int.add_zero]
    congr 1
    rw [List.map_map]
    rfl

theorem obsExp_of_list {m : Nat} (l : List (BState m)) (f : Bits m → Int) :
    obsExp (l.map fun r => (if r.active then (1 : Int) else 0, r.p)) f =
    (l.map fun r => bstateExp r f).sum := by
  induction l with
  | nil => rfl
  | cons r rest ih =>
    simp only [List.map_cons, obsExp, List.sum_cons, ih, bstateExp]
    cases r.active <;> simp

theorem obsExp_conjObsGate_of_list {m : Nat} (g : QGate m) (sts : List (BState m))
    (f : Bits m → Int) :
    obsExp (conjObsGate g (sts.map fun st => (if st.active then (1 : Int) else 0, st.p))) f =
    (sts.map fun st =>
      ((List.range (if toffoliCount [g] = 0 then 1 else 4)).map fun slot =>
        bstateExp (stepBranch g slot st) f).sum).sum := by
  induction sts with
  | nil => simp [conjObsGate, obsExp]
  | cons st rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have hsplit : (if st.active then (1 : Int) else 0, st.p) ::
        rest.map (fun st => (if st.active then (1 : Int) else 0, st.p)) =
        [(if st.active then (1 : Int) else 0, st.p)] ++
        rest.map (fun st => (if st.active then (1 : Int) else 0, st.p)) := rfl
    rw [hsplit, conjObsGate, List.flatMap_append, obsExp_append]
    rw [show obsExp (List.flatMap (fun term => (conjGateBranch g term.2).map (fun r => (term.1 * r.1, r.2)))
          [(if st.active then (1 : Int) else 0, st.p)]) f =
        obsExp (conjObsGate g [(if st.active then (1 : Int) else 0, st.p)]) f from rfl]
    rw [show obsExp (List.flatMap (fun term => (conjGateBranch g term.2).map (fun r => (term.1 * r.1, r.2)))
          (rest.map fun st => (if st.active then (1 : Int) else 0, st.p))) f =
        obsExp (conjObsGate g (rest.map fun st => (if st.active then (1 : Int) else 0, st.p))) f from rfl]
    rw [obsExp_conjObsGate_branch g st f, ih]

theorem obsExp_conjObsGates_eq_branches {m : Nat} (gs : List (QGate m)) (st : BState m) :
    ∀ f : Bits m → Int,
      obsExp (conjObsGates gs [(if st.active then (1 : Int) else 0, st.p)]) f =
      ((List.range (4 ^ toffoliCount gs)).map fun k =>
        bstateExp (evalBranchRev gs.reverse k st) f).sum := by
  induction gs with
  | nil =>
    intro f
    simp [conjObsGates, toffoliCount, evalBranchRev, List.range_succ, obsExp, bstateExp]
    cases st.active <;> simp
  | cons g rest ih =>
    intro f
    let o1 := conjObsGates rest [(if st.active then (1 : Int) else 0, st.p)]
    let sts := (List.range (4 ^ toffoliCount rest)).map fun k => evalBranchRev rest.reverse k st
    let o2 := sts.map fun r => (if r.active then (1 : Int) else 0, r.p)
    have ho12 : ∀ f', obsExp o1 f' = obsExp o2 f' := by
      intro f'
      rw [ih f', obsExp_of_list]
      simp only [sts, List.map_map]
      rfl
    have hgate_eq : obsExp (conjObsGate g o1) f = obsExp (conjObsGate g o2) f := by
      have h1 := obsExp_conjObsGate g o1 f
      have h2 := obsExp_conjObsGate g o2 f
      have hH : gateScaleH g ≠ 0 := by cases g <;> simp [gateScaleH]
      have hmul : gateScaleH g * obsExp (conjObsGate g o1) f =
          gateScaleH g * obsExp (conjObsGate g o2) f := by
        rw [← h1, ← h2, ho12]
      exact Int.eq_of_mul_eq_mul_left hH hmul
    simp only [conjObsGates]
    rw [hgate_eq, obsExp_conjObsGate_of_list]
    simp only [sts, List.map_map]
    cases g with
    | x t =>
      simp only [toffoliCount, ↓reduceIte, List.range_succ, List.range_zero, List.nil_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero]
      congr 1; apply List.map_congr_left; intro k _
      simp only [Function.comp, List.reverse_cons, evalBranchRev_append, evalBranchRev]
    | cnot c t h =>
      simp only [toffoliCount, ↓reduceIte, List.range_succ, List.range_zero, List.nil_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero]
      congr 1; apply List.map_congr_left; intro k _
      simp only [Function.comp, List.reverse_cons, evalBranchRev_append, evalBranchRev]
    | h t =>
      simp only [toffoliCount, ↓reduceIte, List.range_succ, List.range_zero, List.nil_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero]
      congr 1; apply List.map_congr_left; intro k _
      simp only [Function.comp, List.reverse_cons, evalBranchRev_append, evalBranchRev]
    | toffoli a b t ha hb =>
      have h10 : ¬ (toffoliCount [QGate.toffoli a b t ha hb] = 0) := by simp [toffoliCount]
      rw [ite_neg h10]
      simp only [toffoliCount]
      have hpow : 4 ^ (toffoliCount rest + 1) = 4 * 4 ^ toffoliCount rest := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow, list_sum_range_mul]
      have hswap : ∀ (A B : Nat) (F : Nat → Nat → Int),
          ((List.range B).map fun r => ((List.range A).map fun q => F q r).sum).sum =
          ((List.range A).map fun q => ((List.range B).map fun r => F q r).sum).sum := by
        intro A B F
        induction B with
        | zero =>
          simp only [List.range_zero, List.map_nil, List.sum_nil]
          induction A with
          | zero => rfl
          | succ a iha =>
            rw [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
              List.sum_cons, List.sum_nil, ← iha]; rfl
        | succ b ihb =>
          rw [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, Int.add_zero, ihb]
          clear ihb
          have hadd : ∀ (k : Nat) (g1 g2 : Nat → Int),
              ((List.range k).map g1).sum + ((List.range k).map g2).sum =
              ((List.range k).map fun q => g1 q + g2 q).sum := by
            intro k g1 g2
            induction k with
            | zero => simp
            | succ k ihk =>
              simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons,
                List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero]
              omega
          rw [hadd]
          congr 1; apply List.map_congr_left; intro q _
          simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, Int.add_zero]
      have hswap' := hswap 4 (4 ^ toffoliCount rest)
        (fun q r => bstateExp (stepBranch (.toffoli a b t ha hb) q (evalBranchRev rest.reverse r st)) f)
      change ((List.range (4 ^ toffoliCount rest)).map fun r =>
        ((List.range 4).map fun q =>
          bstateExp (stepBranch (.toffoli a b t ha hb) q (evalBranchRev rest.reverse r st)) f).sum).sum = _
      rw [hswap']
      congr 1
      apply List.map_congr_left
      intro q hq
      have hq4 : q < 4 := List.mem_range.mp hq
      congr 1
      apply List.map_congr_left
      intro r hr
      have hr4 : r < 4 ^ toffoliCount rest := List.mem_range.mp hr
      simp only [List.reverse_cons, evalBranchRev_append, toffoliCount_reverse, evalBranchRev]
      have hdiv : (q * 4 ^ toffoliCount rest + r) / 4 ^ toffoliCount rest = q := by
        rw [Nat.mul_comm q, Nat.mul_add_div (Nat.pow_pos (by decide : 0 < 4)),
          Nat.div_eq_of_lt hr4, Nat.add_zero]
      have hmod : (q * 4 ^ toffoliCount rest + r) % 4 ^ toffoliCount rest = r := by
        rw [Nat.mul_comm q, Nat.mul_add_mod, Nat.mod_eq_of_lt hr4]
      rw [hdiv, Nat.mod_eq_of_lt hq4]
      have hrev := evalBranchRev_mod rest.reverse (q * 4 ^ toffoliCount rest + r) st
      rw [toffoliCount_reverse, hmod] at hrev
      rw [hrev]

theorem logToffoliSimExp_eq_branches {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    logToffoliSimExp c x =
    ((List.range (4 ^ toffoliCount c.gates)).map fun k =>
      evalBState (evalBranchRev c.gates.reverse k { active := true, p := pauliZ c.output })
        (x.padZeros c.ancillas)).sum := by
  unfold logToffoliSimExp
  rw [evalObsBasis_eq_obsExp]
  have h := obsExp_conjObsGates_eq_branches c.gates { active := true, p := pauliZ c.output }
    (basisState (x.padZeros c.ancillas)).amp
  simp only [↓reduceIte] at h
  rw [h]
  congr 1
  apply List.map_congr_left
  intro k _
  exact bstateExp_basisState _ _

/-! ## 2. Circuit layout parameters -/

section Layout
variable {n : Nat} (c : QuantumCircuit n)

def Mc : Nat := n + c.ancillas
def Tc : Nat := toffoliCount c.gates
def Kc : Nat := 2 ^ Tc c
def Vc : Nat := Kc c * Kc c
def Nc : Nat := 2 * Vc c + 1
def Rc : Nat := 3 * Mc c + Tc c + 14
def Qc : Nat := Nc c + Rc c
def XEc : Nat := 1 + Vc c * Qc c
def OUTc : Nat := XEc c + Nc c
def Ac : Nat := OUTc c + 1
def Wc : Nat := n + Ac c

theorem Vc_eq : Vc c = 4 ^ Tc c := by
  unfold Vc Kc
  rw [← Nat.pow_add, ← Nat.two_mul, Nat.pow_mul]

theorem Kc_le_Vc : Kc c ≤ Vc c := by
  unfold Vc
  exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))

theorem Tc_le_Kc : Tc c ≤ Kc c := by
  unfold Kc
  exact Nat.le_of_lt Nat.lt_two_pow_self

end Layout

/-- Good one-hot accumulator position `i ∈ [0, 2*V]` representing sum `(i : Int) - V`:
    `3 * ((i : Int) - V) ≤ -(2 ^ T)` iff `3 * i + 2 ^ T ≤ 3 * V`. -/
def goodPosT (V T i : Nat) : Bool :=
  decide (3 * i + 2 ^ T ≤ 3 * V)

theorem goodPosT_iff (V T i : Nat) :
    goodPosT V T i = decide (3 * ((i : Int) - V) ≤ -(2 ^ T : Int)) := by
  unfold goodPosT
  have hcast : ((2 ^ T : Nat) : Int) = (2 : Int) ^ T := by simp
  by_cases h : 3 * i + 2 ^ T ≤ 3 * V
  · rw [decide_eq_true h, decide_eq_true (by omega)]
  · rw [decide_eq_false h, decide_eq_false (by omega)]

/-! ## 3. Per-branch classical NAND-XOR circuit -/

/-- Compute `u = !xa, v = !xb, w = !xa && !xb` in scratch wires `S, S+1, S+2`. -/
def prepUVW (Y S a b : Nat) : List NG :=
  notG S ++ copyG (Y + 1 + a) S ++
  notG (S + 1) ++ copyG (Y + 1 + b) (S + 1) ++
  andG S (S + 1) (S + 2)

/-- Uncompute `w, v, u` back to `false`. -/
def unprepUVW (Y S a b : Nat) : List NG :=
  andG S (S + 1) (S + 2) ++
  copyG (Y + 1 + b) (S + 1) ++ notG (S + 1) ++
  copyG (Y + 1 + a) S ++ notG S

/-- Compute `z = !zt, q = w && z` in scratch wires `S+3, S+4`. -/
def prepZQ (M Y S t : Nat) : List NG :=
  notG (S + 3) ++ copyG (Y + 1 + M + t) (S + 3) ++
  andG (S + 2) (S + 3) (S + 4)

/-- Uncompute `q, z` back to `false`. -/
def unprepZQ (M Y S t : Nat) : List NG :=
  andG (S + 2) (S + 3) (S + 4) ++
  copyG (Y + 1 + M + t) (S + 3) ++ notG (S + 3)

/-- Single backward-conjugation gate gadget for gate `g` at Toffoli index `j` and slot `s`. -/
def stepBNG (M Y S : Nat) (g : QGate M) (j s : Nat) : List NG :=
  match g with
  | .x t => copyG (Y + 1 + M + t.val) Y
  | .cnot c t _ =>
    copyG (Y + 1 + c.val) (Y + 1 + t.val) ++
    copyG (Y + 1 + M + t.val) (Y + 1 + M + c.val)
  | .h t =>
    andG (Y + 1 + t.val) (Y + 1 + M + t.val) Y ++
    copyG (Y + 1 + t.val) (Y + 1 + M + t.val) ++
    copyG (Y + 1 + M + t.val) (Y + 1 + t.val) ++
    copyG (Y + 1 + t.val) (Y + 1 + M + t.val)
  | .toffoli a b t _ _ =>
    if a = b then
      if s % 4 < 2 then
        copyG (Y + 2 + 3 * M + j) (Y + 2 + 3 * M + j + 1) ++
        copyG (Y + 1 + a.val) (Y + 1 + t.val) ++
        copyG (Y + 1 + M + t.val) (Y + 1 + M + a.val)
      else []
    else
      match s % 4 with
      | 0 => copyG (Y + 2 + 3 * M + j) (Y + 2 + 3 * M + j + 1)
      | 1 =>
        copyG (Y + 2 + 3 * M + j) (Y + 2 + 3 * M + j + 1) ++
        prepUVW Y S a.val b.val ++
        andG (Y + 1 + a.val) (Y + 1 + b.val) Y ++
        copyG (Y + 1 + b.val) (Y + 1 + M + a.val) ++
        andG (S + 2) (Y + 1 + M + t.val) (Y + 1 + M + a.val) ++
        copyG (Y + 1 + a.val) (Y + 1 + M + b.val) ++
        unprepUVW Y S a.val b.val
      | 2 =>
        prepUVW Y S a.val b.val ++
        prepZQ M Y S t.val ++
        copyG (Y + 2 + 3 * M + j) (Y + 2 + 3 * M + j + 1) ++
        andG (Y + 2 + 3 * M + j) (S + 4) (Y + 2 + 3 * M + j + 1) ++
        notG (Y + 1 + t.val) ++ copyG (S + 2) (Y + 1 + t.val) ++
        andG (Y + 1 + a.val) (Y + 1 + M + t.val) (Y + 1 + M + a.val) ++
        andG S (Y + 1 + M + t.val) (Y + 1 + M + b.val) ++
        unprepZQ M Y S t.val ++
        unprepUVW Y S a.val b.val
      | _ =>
        prepUVW Y S a.val b.val ++
        prepZQ M Y S t.val ++
        copyG (Y + 2 + 3 * M + j) (Y + 2 + 3 * M + j + 1) ++
        andG (Y + 2 + 3 * M + j) (S + 4) (Y + 2 + 3 * M + j + 1) ++
        notG Y ++ andG (Y + 1 + a.val) (Y + 1 + b.val) Y ++ copyG (S + 4) Y ++
        notG (Y + 1 + t.val) ++ copyG (S + 2) (Y + 1 + t.val) ++
        copyG (Y + 1 + b.val) (Y + 1 + M + a.val) ++
        copyG (Y + 1 + M + t.val) (Y + 1 + M + a.val) ++
        andG (Y + 1 + b.val) (Y + 1 + M + t.val) (S + 5) ++
        andG S (S + 5) (Y + 1 + M + a.val) ++
        andG (Y + 1 + b.val) (Y + 1 + M + t.val) (S + 5) ++
        copyG (Y + 1 + a.val) (Y + 1 + M + b.val) ++
        andG S (Y + 1 + M + t.val) (Y + 1 + M + b.val) ++
        unprepZQ M Y S t.val ++
        unprepUVW Y S a.val b.val

/-- Reverse-pass backward conjugation for one branch, consuming base-4 digits of `k`. -/
def backBNG (M Y S : Nat) : List (QGate M) → Nat → Nat → List NG
  | [], _, _ => []
  | g :: rest, j, k =>
    match g with
    | .toffoli _ _ _ _ _ =>
      stepBNG M Y S g j (k % 4) ++ backBNG M Y S rest (j + 1) (k / 4)
    | _ =>
      stepBNG M Y S g j 0 ++ backBNG M Y S rest j k

/-- Complete per-branch circuit: init + backward conjugation + dot + noX + controls + shift. -/
def branchStepNG {n : Nat} (c : QuantumCircuit n) (k : Nat) : List NG :=
  let M := Mc c
  let T := Tc c
  let N := Nc c
  let Q := Qc c
  let X := 1 + k * Q
  let Y := X + N
  let S := Y + 3 + 3 * M + T
  notG (Y + 1 + M + c.output.val) ++
  notG (Y + 2 + 3 * M) ++
  backBNG M Y S c.gates.reverse 0 k ++
  (List.range n).flatMap (fun i => andG (Y + 1 + M + c.ancillas + i) (Ac c + i) Y) ++
  notG (Y + 1 + 2 * M) ++
  (List.range M).flatMap (fun i =>
    notG (Y + 1 + i) ++
    andG (Y + 1 + 2 * M + i) (Y + 1 + i) (Y + 1 + 2 * M + i + 1) ++
    notG (Y + 1 + i)) ++
  andG (Y + 2 + 3 * M + T) (Y + 1 + 3 * M) (S + 6) ++
  copyG Y (S + 7) ++ notG (S + 7) ++
  andG (S + 6) (S + 7) (S + 8) ++
  copyG (S + 6) (S + 9) ++ copyG (S + 8) (S + 9) ++
  copyG (S + 6) (S + 10) ++ notG (S + 10) ++
  (List.range N).flatMap (cellGates N X Q (S + 7))

/-- Full classical gate list for `compileLogToffoli c`. -/
def compileLogToffoliNG {n : Nat} (c : QuantumCircuit n) : List NG :=
  notG (1 + Vc c) ++
  (List.range (Vc c)).flatMap (branchStepNG c) ++
  outGates (XEc c) (Nc c) (OUTc c) (goodPosT (Vc c) (Tc c))

/-- Compiled oblivious classical circuit for any `QuantumCircuit n`. -/
def compileLogToffoli {n : Nat} (c : QuantumCircuit n) : ClassicalCircuit n where
  ancillas := Ac c
  gates := (compileLogToffoliNG c).filterMap (NG.toCG (Wc c))
  output := ⟨OUTc c, by unfold Ac; omega⟩

/-! ## 4. Correctness proof -/



/-- Work-block invariant during `backBNG` at Toffoli index `j`. -/
def BlockInv {M : Nat} (T Y S : Nat) (j : Nat) (st : BState M) (e0 e : Env) : Prop :=
  e 0 = false ∧
  e Y = st.p.sign ∧
  (∀ i : Fin M, e (Y + 1 + i.val) = st.p.x i) ∧
  (∀ i : Fin M, e (Y + 1 + M + i.val) = st.p.z i) ∧
  (∀ i : Nat, i ≤ M → e (Y + 1 + 2 * M + i) = false) ∧
  e (Y + 2 + 3 * M + j) = st.active ∧
  (∀ i : Nat, j < i → i ≤ T → e (Y + 2 + 3 * M + i) = false) ∧
  (∀ i : Nat, i < 11 → e (S + i) = false) ∧
  (∀ q : Nat, (q < Y ∨ S + 11 ≤ q) → e q = e0 q)

private theorem prepUVW_run {W Y S a b : Nat} (e : Env) (hz : e 0 = false)
    (ha : Y + 1 + a < S) (hb : Y + 1 + b < S) (hW : S + 3 ≤ W)
    (h0 : e S = false) (h1 : e (S + 1) = false) (h2 : e (S + 2) = false) :
    ∀ q, runN W (prepUVW Y S a b) e q =
      if q = S then !(e (Y + 1 + a))
      else if q = S + 1 then !(e (Y + 1 + b))
      else if q = S + 2 then (!(e (Y + 1 + a)) && !(e (Y + 1 + b)))
      else e q := by
  intro q
  unfold prepUVW
  simp only [runN_append]
  have r1 := notG_run (W := W) (t := S) e hz (by omega) (by omega)
  generalize he1 : runN W (notG S) e = e1 at r1 ⊢
  have hz1 : e1 0 = false := by rw [r1 0, ite_neg (by omega)]; exact hz
  have r2 := copyG_run (W := W) (a := Y + 1 + a) (t := S) e1 hz1 (by omega) (by omega) (by omega) (by omega)
  generalize he2 : runN W (copyG (Y + 1 + a) S) e1 = e2 at r2 ⊢
  have hz2 : e2 0 = false := by rw [r2 0, ite_neg (by omega)]; exact hz1
  have r3 := notG_run (W := W) (t := S + 1) e2 hz2 (by omega) (by omega)
  generalize he3 : runN W (notG (S + 1)) e2 = e3 at r3 ⊢
  have hz3 : e3 0 = false := by rw [r3 0, ite_neg (by omega)]; exact hz2
  have r4 := copyG_run (W := W) (a := Y + 1 + b) (t := S + 1) e3 hz3 (by omega) (by omega) (by omega) (by omega)
  generalize he4 : runN W (copyG (Y + 1 + b) (S + 1)) e3 = e4 at r4 ⊢
  have hz4 : e4 0 = false := by rw [r4 0, ite_neg (by omega)]; exact hz3
  have r5 := andG_run (W := W) (a := S) (b := S + 1) (t := S + 2) e4 hz4
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [r5 q]
  by_cases hq2 : q = S + 2
  · subst hq2
    rw [ite_pos rfl, ite_neg (by omega), ite_neg (by omega), ite_pos rfl]
    rw [r4 (S + 2), ite_neg (by omega), r3 (S + 2), ite_neg (by omega),
        r2 (S + 2), ite_neg (by omega), r1 (S + 2), ite_neg (by omega), h2, Bool.false_xor]
    rw [r4 S, ite_neg (by omega), r3 S, ite_neg (by omega),
        r2 S, ite_pos rfl, r1 S, ite_pos rfl, r1 (Y + 1 + a), ite_neg (by omega), h0]
    rw [r4 (S + 1), ite_pos rfl, r3 (S + 1), ite_pos rfl,
        r3 (Y + 1 + b), ite_neg (by omega), r2 (Y + 1 + b), ite_neg (by omega),
        r1 (Y + 1 + b), ite_neg (by omega),
        r2 (S + 1), ite_neg (by omega), r1 (S + 1), ite_neg (by omega), h1]
    cases e (Y + 1 + a) <;> cases e (Y + 1 + b) <;> rfl
  · rw [ite_neg hq2, r4 q]
    by_cases hq1 : q = S + 1
    · subst hq1
      rw [ite_pos rfl, ite_neg (by omega), ite_pos rfl]
      rw [r3 (S + 1), ite_pos rfl, r3 (Y + 1 + b), ite_neg (by omega),
          r2 (Y + 1 + b), ite_neg (by omega), r1 (Y + 1 + b), ite_neg (by omega),
          r2 (S + 1), ite_neg (by omega), r1 (S + 1), ite_neg (by omega), h1]
      cases e (Y + 1 + b) <;> rfl
    · rw [ite_neg hq1, r3 q, ite_neg hq1, r2 q]
      by_cases hq0 : q = S
      · rw [hq0, ite_pos rfl, ite_pos rfl, r1 S, ite_pos rfl,
            r1 (Y + 1 + a), ite_neg (by omega), h0]
        cases e (Y + 1 + a) <;> rfl
      · rw [ite_neg hq0, r1 q, ite_neg hq0, ite_neg hq0, ite_neg hq1, ite_neg hq2]

private theorem unprepUVW_run {W Y S a b : Nat} (e : Env) (hz : e 0 = false)
    (ha : Y + 1 + a < S) (hb : Y + 1 + b < S) (hW : S + 3 ≤ W)
    (h0 : e S = !(e (Y + 1 + a))) (h1 : e (S + 1) = !(e (Y + 1 + b)))
    (h2 : e (S + 2) = (!(e (Y + 1 + a)) && !(e (Y + 1 + b)))) :
    ∀ q, runN W (unprepUVW Y S a b) e q =
      if q = S ∨ q = S + 1 ∨ q = S + 2 then false else e q := by
  intro q
  unfold unprepUVW
  simp only [runN_append]
  have r1 := andG_run (W := W) (a := S) (b := S + 1) (t := S + 2) e hz
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  generalize he1 : runN W (andG S (S + 1) (S + 2)) e = e1 at r1 ⊢
  have hz1 : e1 0 = false := by rw [r1 0, ite_neg (by omega)]; exact hz
  have r2 := copyG_run (W := W) (a := Y + 1 + b) (t := S + 1) e1 hz1 (by omega) (by omega) (by omega) (by omega)
  generalize he2 : runN W (copyG (Y + 1 + b) (S + 1)) e1 = e2 at r2 ⊢
  have hz2 : e2 0 = false := by rw [r2 0, ite_neg (by omega)]; exact hz1
  have r3 := notG_run (W := W) (t := S + 1) e2 hz2 (by omega) (by omega)
  generalize he3 : runN W (notG (S + 1)) e2 = e3 at r3 ⊢
  have hz3 : e3 0 = false := by rw [r3 0, ite_neg (by omega)]; exact hz2
  have r4 := copyG_run (W := W) (a := Y + 1 + a) (t := S) e3 hz3 (by omega) (by omega) (by omega) (by omega)
  generalize he4 : runN W (copyG (Y + 1 + a) S) e3 = e4 at r4 ⊢
  have hz4 : e4 0 = false := by rw [r4 0, ite_neg (by omega)]; exact hz3
  have r5 := notG_run (W := W) (t := S) e4 hz4 (by omega) (by omega)
  rw [r5 q]
  by_cases hq0 : q = S
  · rw [hq0, ite_pos rfl, ite_pos (Or.inl rfl), r4 S, ite_pos rfl,
        r3 S, ite_neg (by omega), r2 S, ite_neg (by omega), r1 S, ite_neg (by omega),
        r3 (Y + 1 + a), ite_neg (by omega), r2 (Y + 1 + a), ite_neg (by omega),
        r1 (Y + 1 + a), ite_neg (by omega), h0]
    cases e (Y + 1 + a) <;> rfl
  · rw [ite_neg hq0, r4 q, ite_neg hq0, r3 q]
    by_cases hq1 : q = S + 1
    · subst hq1
      rw [ite_pos rfl, ite_pos (Or.inr (Or.inl rfl)), r2 (S + 1), ite_pos rfl,
          r1 (S + 1), ite_neg (by omega), r1 (Y + 1 + b), ite_neg (by omega), h1]
      cases e (Y + 1 + b) <;> rfl
    · rw [ite_neg hq1, r2 q, ite_neg hq1, r1 q]
      by_cases hq2 : q = S + 2
      · subst hq2
        rw [ite_pos rfl, ite_pos (Or.inr (Or.inr rfl)), h0, h1, h2]
        cases e (Y + 1 + a) <;> cases e (Y + 1 + b) <;> rfl
      · have hne : ¬ (q = S ∨ q = S + 1 ∨ q = S + 2) := by omega
        rw [ite_neg hq2, ite_neg hne]

private theorem prepZQ_run {W M Y S t : Nat} (e : Env) (hz : e 0 = false)
    (ht : Y + 1 + M + t < S) (hW : S + 5 ≤ W)
    (h3 : e (S + 3) = false) (h4 : e (S + 4) = false) :
    ∀ q, runN W (prepZQ M Y S t) e q =
      if q = S + 3 then !(e (Y + 1 + M + t))
      else if q = S + 4 then (e (S + 2) && !(e (Y + 1 + M + t)))
      else e q := by
  intro q
  unfold prepZQ
  simp only [runN_append]
  have r1 := notG_run (W := W) (t := S + 3) e hz (by omega) (by omega)
  generalize he1 : runN W (notG (S + 3)) e = e1 at r1 ⊢
  have hz1 : e1 0 = false := by rw [r1 0, ite_neg (by omega)]; exact hz
  have r2 := copyG_run (W := W) (a := Y + 1 + M + t) (t := S + 3) e1 hz1 (by omega) (by omega) (by omega) (by omega)
  generalize he2 : runN W (copyG (Y + 1 + M + t) (S + 3)) e1 = e2 at r2 ⊢
  have hz2 : e2 0 = false := by rw [r2 0, ite_neg (by omega)]; exact hz1
  have r3 := andG_run (W := W) (a := S + 2) (b := S + 3) (t := S + 4) e2 hz2
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [r3 q]
  by_cases hq4 : q = S + 4
  · subst hq4
    rw [ite_pos rfl, ite_neg (by omega), ite_pos rfl]
    rw [r2 (S + 4), ite_neg (by omega), r1 (S + 4), ite_neg (by omega), h4, Bool.false_xor]
    rw [r2 (S + 2), ite_neg (by omega), r1 (S + 2), ite_neg (by omega)]
    rw [r2 (S + 3), ite_pos rfl, r1 (S + 3), ite_pos rfl,
        r1 (Y + 1 + M + t), ite_neg (by omega), h3]
    cases e (Y + 1 + M + t) <;> rfl
  · rw [ite_neg hq4, r2 q]
    by_cases hq3 : q = S + 3
    · subst hq3
      rw [ite_pos rfl, ite_pos rfl, r1 (S + 3), ite_pos rfl,
          r1 (Y + 1 + M + t), ite_neg (by omega), h3]
      cases e (Y + 1 + M + t) <;> rfl
    · rw [ite_neg hq3, r1 q, ite_neg hq3, ite_neg hq3, ite_neg hq4]

private theorem unprepZQ_run {W M Y S t : Nat} (e : Env) (hz : e 0 = false)
    (ht : Y + 1 + M + t < S) (hW : S + 5 ≤ W)
    (h3 : e (S + 3) = !(e (Y + 1 + M + t)))
    (h4 : e (S + 4) = (e (S + 2) && !(e (Y + 1 + M + t)))) :
    ∀ q, runN W (unprepZQ M Y S t) e q =
      if q = S + 3 ∨ q = S + 4 then false else e q := by
  intro q
  unfold unprepZQ
  simp only [runN_append]
  have r1 := andG_run (W := W) (a := S + 2) (b := S + 3) (t := S + 4) e hz
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  generalize he1 : runN W (andG (S + 2) (S + 3) (S + 4)) e = e1 at r1 ⊢
  have hz1 : e1 0 = false := by rw [r1 0, ite_neg (by omega)]; exact hz
  have r2 := copyG_run (W := W) (a := Y + 1 + M + t) (t := S + 3) e1 hz1 (by omega) (by omega) (by omega) (by omega)
  generalize he2 : runN W (copyG (Y + 1 + M + t) (S + 3)) e1 = e2 at r2 ⊢
  have hz2 : e2 0 = false := by rw [r2 0, ite_neg (by omega)]; exact hz1
  have r3 := notG_run (W := W) (t := S + 3) e2 hz2 (by omega) (by omega)
  rw [r3 q]
  by_cases hq3 : q = S + 3
  · subst hq3
    rw [ite_pos rfl, ite_pos (Or.inl rfl), r2 (S + 3), ite_pos rfl,
        r1 (S + 3), ite_neg (by omega), r1 (Y + 1 + M + t), ite_neg (by omega), h3]
    cases e (Y + 1 + M + t) <;> rfl
  · rw [ite_neg hq3, r2 q, ite_neg hq3, r1 q]
    by_cases hq4 : q = S + 4
    · subst hq4
      rw [ite_pos rfl, ite_pos (Or.inr rfl), h3, h4]
      cases e (S + 2) <;> cases e (Y + 1 + M + t) <;> rfl
    · have hne : ¬ (q = S + 3 ∨ q = S + 4) := by omega
      rw [ite_neg hq4, ite_neg hne]

/-- Helper: running a single `stepBNG` preserves `BlockInv` and advances `BState`. -/
theorem stepBNG_run {W M T Y S : Nat} (hY : 0 < Y) (hS : S = Y + 3 + 3 * M + T)
    (hW : S + 11 ≤ W) (g : QGate M) (j s : Nat) (hj : j + toffoliCount [g] ≤ T)
    (st : BState M) (e0 e : Env) (hinv : BlockInv T Y S j st e0 e) :
    BlockInv T Y S (j + toffoliCount [g]) (stepBranch g s st) e0 (runN W (stepBNG M Y S g j s) e) := by
  obtain ⟨h0, hsg, hpx, hpz, hnox, hact, hact_hi, hscr, hout⟩ := hinv
  cases g with
  | x t =>
    simp only [toffoliCount, Nat.add_zero, stepBNG, stepBranch, conjGate]
    have hrun := copyG_run (W := W) (a := Y + 1 + M + t.val) (t := Y) e h0
      (by omega) (by omega) (by omega) (by omega)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hrun 0, ite_neg (by omega)]; exact h0
    · rw [hrun Y, ite_pos rfl, hsg, hpz t]
    · intro i; rw [hrun _, ite_neg (by omega)]; exact hpx i
    · intro i; rw [hrun _, ite_neg (by omega)]; exact hpz i
    · intro i hi; rw [hrun _, ite_neg (by omega)]; exact hnox i hi
    · rw [hrun _, ite_neg (by omega)]; exact hact
    · intro i hi1 hi2; rw [hrun _, ite_neg (by omega)]; exact hact_hi i hi1 hi2
    · intro i hi; rw [hrun _, ite_neg (by omega)]; exact hscr i hi
    · intro q hq; rw [hrun q, ite_neg (by omega)]; exact hout q hq
  | cnot c t hct =>
    simp only [toffoliCount, Nat.add_zero, stepBNG, stepBranch, conjGate, runN_append]
    have hctv : c.val ≠ t.val := fun h => hct (Fin.ext h)
    have r1 := copyG_run (W := W) (a := Y + 1 + c.val) (t := Y + 1 + t.val) e h0
      (by omega) (by omega) (by omega) (by omega)
    generalize he1 : runN W (copyG (Y + 1 + c.val) (Y + 1 + t.val)) e = e1 at r1 ⊢
    have hz1 : e1 0 = false := by rw [r1 0, ite_neg (by omega)]; exact h0
    have r2 := copyG_run (W := W) (a := Y + 1 + M + t.val) (t := Y + 1 + M + c.val) e1 hz1
      (by omega) (by omega) (by omega) (by omega)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [r2 0, ite_neg (by omega)]; exact hz1
    · rw [r2 Y, ite_neg (by omega), r1 Y, ite_neg (by omega)]; exact hsg
    · intro i
      rw [r2 _, ite_neg (by omega), r1 _]
      dsimp only
      by_cases hi : i = t
      · subst i; rw [ite_pos rfl, ite_pos rfl, hpx t, hpx c]
      · have hiv : i.val ≠ t.val := fun h => hi (Fin.ext h)
        rw [ite_neg (by omega), ite_neg hi]; exact hpx i
    · intro i
      rw [r2 _]
      dsimp only
      by_cases hi : i = c
      · subst i
        rw [ite_pos rfl, ite_pos rfl, r1 (Y + 1 + M + c.val), ite_neg (by omega),
            r1 (Y + 1 + M + t.val), ite_neg (by omega), hpz c, hpz t]
      · have hiv : i.val ≠ c.val := fun h => hi (Fin.ext h)
        rw [ite_neg (by omega), ite_neg hi, r1 _, ite_neg (by omega)]; exact hpz i
    · intro i hi; rw [r2 _, ite_neg (by omega), r1 _, ite_neg (by omega)]; exact hnox i hi
    · rw [r2 _, ite_neg (by omega), r1 _, ite_neg (by omega)]; exact hact
    · intro i hi1 hi2; rw [r2 _, ite_neg (by omega), r1 _, ite_neg (by omega)]; exact hact_hi i hi1 hi2
    · intro i hi; rw [r2 _, ite_neg (by omega), r1 _, ite_neg (by omega)]; exact hscr i hi
    · intro q hq; rw [r2 q, ite_neg (by omega), r1 q, ite_neg (by omega)]; exact hout q hq
  | h t =>
    simp only [toffoliCount, Nat.add_zero, stepBNG, stepBranch, conjGate, runN_append]
    have r1 := andG_run (W := W) (a := Y + 1 + t.val) (b := Y + 1 + M + t.val) (t := Y) e h0
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    generalize he1 : runN W (andG (Y + 1 + t.val) (Y + 1 + M + t.val) Y) e = e1 at r1 ⊢
    have hz1 : e1 0 = false := by rw [r1 0, ite_neg (by omega)]; exact h0
    have r2 := copyG_run (W := W) (a := Y + 1 + t.val) (t := Y + 1 + M + t.val) e1 hz1
      (by omega) (by omega) (by omega) (by omega)
    generalize he2 : runN W (copyG (Y + 1 + t.val) (Y + 1 + M + t.val)) e1 = e2 at r2 ⊢
    have hz2 : e2 0 = false := by rw [r2 0, ite_neg (by omega)]; exact hz1
    have r3 := copyG_run (W := W) (a := Y + 1 + M + t.val) (t := Y + 1 + t.val) e2 hz2
      (by omega) (by omega) (by omega) (by omega)
    generalize he3 : runN W (copyG (Y + 1 + M + t.val) (Y + 1 + t.val)) e2 = e3 at r3 ⊢
    have hz3 : e3 0 = false := by rw [r3 0, ite_neg (by omega)]; exact hz2
    have r4 := copyG_run (W := W) (a := Y + 1 + t.val) (t := Y + 1 + M + t.val) e3 hz3
      (by omega) (by omega) (by omega) (by omega)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [r4 0, ite_neg (by omega)]; exact hz3
    · rw [r4 Y, ite_neg (by omega), r3 Y, ite_neg (by omega),
          r2 Y, ite_neg (by omega), r1 Y, ite_pos rfl, hsg, hpx t, hpz t]
    · intro i
      rw [r4 _, ite_neg (by omega), r3 _]
      dsimp only
      by_cases hi : i = t
      · subst i
        rw [ite_pos rfl, ite_pos rfl, r2 (Y + 1 + t.val), ite_neg (by omega),
            r2 (Y + 1 + M + t.val), ite_pos rfl, r1 (Y + 1 + t.val), ite_neg (by omega),
            r1 (Y + 1 + M + t.val), ite_neg (by omega), hpx t, hpz t]
        cases st.p.x t <;> cases st.p.z t <;> rfl
      · have hiv : i.val ≠ t.val := fun h => hi (Fin.ext h)
        rw [ite_neg (by omega), ite_neg hi, r2 _, ite_neg (by omega),
            r1 _, ite_neg (by omega)]
        exact hpx i
    · intro i
      rw [r4 _]
      dsimp only
      by_cases hi : i = t
      · subst i
        rw [ite_pos rfl, ite_pos rfl, r3 (Y + 1 + M + t.val), ite_neg (by omega),
            r3 (Y + 1 + t.val), ite_pos rfl, r2 (Y + 1 + M + t.val), ite_pos rfl,
            r2 (Y + 1 + t.val), ite_neg (by omega), r1 (Y + 1 + M + t.val), ite_neg (by omega),
            r1 (Y + 1 + t.val), ite_neg (by omega), hpx t, hpz t]
        cases st.p.x t <;> cases st.p.z t <;> rfl
      · have hiv : i.val ≠ t.val := fun h => hi (Fin.ext h)
        rw [ite_neg (by omega), ite_neg hi, r3 _, ite_neg (by omega),
            r2 _, ite_neg (by omega), r1 _, ite_neg (by omega)]
        exact hpz i
    · intro i hi
      rw [r4 _, ite_neg (by omega), r3 _, ite_neg (by omega),
          r2 _, ite_neg (by omega), r1 _, ite_neg (by omega)]
      exact hnox i hi
    · rw [r4 _, ite_neg (by omega), r3 _, ite_neg (by omega),
          r2 _, ite_neg (by omega), r1 _, ite_neg (by omega)]
      exact hact
    · intro i hi1 hi2
      rw [r4 _, ite_neg (by omega), r3 _, ite_neg (by omega),
          r2 _, ite_neg (by omega), r1 _, ite_neg (by omega)]
      exact hact_hi i hi1 hi2
    · intro i hi
      rw [r4 _, ite_neg (by omega), r3 _, ite_neg (by omega),
          r2 _, ite_neg (by omega), r1 _, ite_neg (by omega)]
      exact hscr i hi
    · intro q hq
      rw [r4 q, ite_neg (by omega), r3 q, ite_neg (by omega),
          r2 q, ite_neg (by omega), r1 q, ite_neg (by omega)]
      exact hout q hq
  | toffoli a b t ha hb =>
    simp only [toffoliCount, Nat.zero_add] at hj ⊢
    have hav : a.val ≠ t.val := fun h => ha (Fin.ext h)
    have hbv : b.val ≠ t.val := fun h => hb (Fin.ext h)
    have hact_next : e (Y + 2 + 3 * M + (j + 1)) = false := hact_hi (j + 1) (by omega) (by omega)
    by_cases hab : a = b
    · subst hab
      simp only [stepBNG, stepBranch, ↓reduceIte]
      by_cases hs : s % 4 < 2
      · simp only [hs, ↓reduceIte, conjGate, runN_append]
        have r0 := copyG_run (W := W) (a := Y + 2 + 3 * M + j) (t := Y + 2 + 3 * M + j + 1) e h0
          (by omega) (by omega) (by omega) (by omega)
        generalize he0 : runN W (copyG (Y + 2 + 3 * M + j) (Y + 2 + 3 * M + j + 1)) e = e1 at r0 ⊢
        have hz1 : e1 0 = false := by rw [r0 0, ite_neg (by omega)]; exact h0
        have r1 := copyG_run (W := W) (a := Y + 1 + a.val) (t := Y + 1 + t.val) e1 hz1
          (by omega) (by omega) (by omega) (by omega)
        generalize he1 : runN W (copyG (Y + 1 + a.val) (Y + 1 + t.val)) e1 = e2 at r1 ⊢
        have hz2 : e2 0 = false := by rw [r1 0, ite_neg (by omega)]; exact hz1
        have r2 := copyG_run (W := W) (a := Y + 1 + M + t.val) (t := Y + 1 + M + a.val) e2 hz2
          (by omega) (by omega) (by omega) (by omega)
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [r2 0, ite_neg (by omega)]; exact hz2
        · rw [r2 Y, ite_neg (by omega), r1 Y, ite_neg (by omega),
              r0 Y, ite_neg (by omega)]; exact hsg
        · intro i
          rw [r2 _, ite_neg (by omega), r1 _]
          dsimp only
          by_cases hi : i = t
          · subst i
            rw [ite_pos rfl, ite_pos rfl, r0 (Y + 1 + t.val), ite_neg (by omega),
                r0 (Y + 1 + a.val), ite_neg (by omega), hpx t, hpx a]
          · have hiv : i.val ≠ t.val := fun h => hi (Fin.ext h)
            rw [ite_neg (by omega), ite_neg hi, r0 _, ite_neg (by omega)]; exact hpx i
        · intro i
          rw [r2 _]
          dsimp only
          by_cases hi : i = a
          · subst i
            rw [ite_pos rfl, ite_pos rfl, r1 (Y + 1 + M + a.val), ite_neg (by omega),
                r1 (Y + 1 + M + t.val), ite_neg (by omega), r0 (Y + 1 + M + a.val), ite_neg (by omega),
                r0 (Y + 1 + M + t.val), ite_neg (by omega), hpz a, hpz t]
          · have hiv : i.val ≠ a.val := fun h => hi (Fin.ext h)
            rw [ite_neg (by omega), ite_neg hi, r1 _, ite_neg (by omega),
                r0 _, ite_neg (by omega)]; exact hpz i
        · intro i hi
          rw [r2 _, ite_neg (by omega), r1 _, ite_neg (by omega),
              r0 _, ite_neg (by omega)]; exact hnox i hi
        · rw [show Y + 2 + 3 * M + (j + 1) = Y + 2 + 3 * M + j + 1 by omega]
          rw [r2 _, ite_neg (by omega), r1 _, ite_neg (by omega),
              r0 _, ite_pos rfl, show Y + 2 + 3 * M + j + 1 = Y + 2 + 3 * M + (j + 1) by omega,
              hact_next, hact, Bool.false_xor]
        · intro i hi1 hi2
          rw [r2 _, ite_neg (by omega), r1 _, ite_neg (by omega),
              r0 _, ite_neg (by omega)]; exact hact_hi i (by omega) hi2
        · intro i hi
          rw [r2 _, ite_neg (by omega), r1 _, ite_neg (by omega),
              r0 _, ite_neg (by omega)]; exact hscr i hi
        · intro q hq
          rw [r2 q, ite_neg (by omega), r1 q, ite_neg (by omega),
              r0 q, ite_neg (by omega)]; exact hout q hq
      · simp only [hs, ↓reduceIte, runN_nil]
        exact ⟨h0, hsg, hpx, hpz, hnox, hact_next, fun i hi1 hi2 => hact_hi i (by omega) hi2, hscr, hout⟩
    · have habv : a.val ≠ b.val := fun h => hab (Fin.ext h)
      simp only [stepBNG, stepBranch, hab, ↓reduceIte]
      have hs4 : s % 4 = 0 ∨ s % 4 = 1 ∨ s % 4 = 2 ∨ s % 4 = 3 := by omega
      rcases hs4 with hs0 | hs1 | hs2 | hs3
      · -- s % 4 = 0
        simp only [hs0, toffoliSlot, Bool.and_true, Bool.xor_false]
        have r0 := copyG_run (W := W) (a := Y + 2 + 3 * M + j) (t := Y + 2 + 3 * M + j + 1) e h0
          (by omega) (by omega) (by omega) (by omega)
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [r0 0, ite_neg (by omega)]; exact h0
        · rw [r0 Y, ite_neg (by omega)]; exact hsg
        · intro i; dsimp only; rw [r0 _, ite_neg (by omega), hpx i]; by_cases h : i = t <;> simp [h]
        · intro i; dsimp only; rw [r0 _, ite_neg (by omega), hpz i]
          by_cases h1 : i = a
          · subst i; simp
          · by_cases h2 : i = b
            · subst i; simp [h1]
            · simp [h1, h2]
        · intro i hi; rw [r0 _, ite_neg (by omega)]; exact hnox i hi
        · rw [show Y + 2 + 3 * M + (j + 1) = Y + 2 + 3 * M + j + 1 by omega,
              r0 _, ite_pos rfl, show Y + 2 + 3 * M + j + 1 = Y + 2 + 3 * M + (j + 1) by omega,
              hact_next, hact, Bool.false_xor]
        · intro i hi1 hi2; rw [r0 _, ite_neg (by omega)]; exact hact_hi i (by omega) hi2
        · intro i hi; rw [r0 _, ite_neg (by omega)]; exact hscr i hi
        · intro q hq; rw [r0 q, ite_neg (by omega)]; exact hout q hq
      · -- s % 4 = 1
        simp only [hs1, toffoliSlot, Bool.and_true, Bool.xor_false, runN_append]
        have r0 := copyG_run (W := W) (a := Y + 2 + 3 * M + j) (t := Y + 2 + 3 * M + j + 1) e h0
          (by omega) (by omega) (by omega) (by omega)
        generalize he0 : runN W (copyG (Y + 2 + 3 * M + j) (Y + 2 + 3 * M + j + 1)) e = e1 at r0 ⊢
        have hz1 : e1 0 = false := by rw [r0 0, ite_neg (by omega)]; exact h0
        have r1 := prepUVW_run (W := W) (Y := Y) (S := S) (a := a.val) (b := b.val) e1 hz1
          (by omega) (by omega) (by omega)
          (by rw [r0 S, ite_neg (by omega)]; exact hscr 0 (by omega))
          (by rw [r0 (S + 1), ite_neg (by omega)]; exact hscr 1 (by omega))
          (by rw [r0 (S + 2), ite_neg (by omega)]; exact hscr 2 (by omega))
        generalize he1 : runN W (prepUVW Y S a.val b.val) e1 = e2 at r1 ⊢
        have hz2 : e2 0 = false := by rw [r1 0, ite_neg (by omega), ite_neg (by omega), ite_neg (by omega)]; exact hz1
        have r2 := andG_run (W := W) (a := Y + 1 + a.val) (b := Y + 1 + b.val) (t := Y) e2 hz2
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        generalize he2 : runN W (andG (Y + 1 + a.val) (Y + 1 + b.val) Y) e2 = e3 at r2 ⊢
        have hz3 : e3 0 = false := by rw [r2 0, ite_neg (by omega)]; exact hz2
        have r3 := copyG_run (W := W) (a := Y + 1 + b.val) (t := Y + 1 + M + a.val) e3 hz3
          (by omega) (by omega) (by omega) (by omega)
        generalize he3 : runN W (copyG (Y + 1 + b.val) (Y + 1 + M + a.val)) e3 = e4 at r3 ⊢
        have hz4 : e4 0 = false := by rw [r3 0, ite_neg (by omega)]; exact hz3
        have r4 := andG_run (W := W) (a := S + 2) (b := Y + 1 + M + t.val) (t := Y + 1 + M + a.val) e4 hz4
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        generalize he4 : runN W (andG (S + 2) (Y + 1 + M + t.val) (Y + 1 + M + a.val)) e4 = e5 at r4 ⊢
        have hz5 : e5 0 = false := by rw [r4 0, ite_neg (by omega)]; exact hz4
        have r5 := copyG_run (W := W) (a := Y + 1 + a.val) (t := Y + 1 + M + b.val) e5 hz5
          (by omega) (by omega) (by omega) (by omega)
        generalize he5 : runN W (copyG (Y + 1 + a.val) (Y + 1 + M + b.val)) e5 = e6 at r5 ⊢
        have hz6 : e6 0 = false := by rw [r5 0, ite_neg (by omega)]; exact hz5
        have he1a : e1 (Y + 1 + a.val) = st.p.x a := by rw [r0 _, ite_neg (by omega)]; exact hpx a
        have he1b : e1 (Y + 1 + b.val) = st.p.x b := by rw [r0 _, ite_neg (by omega)]; exact hpx b
        have hkeep6 : ∀ q, q ≠ Y → q ≠ Y + 1 + M + a.val → q ≠ Y + 1 + M + b.val → e6 q = e2 q := by
          intro q h1 h2 h3
          rw [r5 q, ite_neg h3, r4 q, ite_neg h2, r3 q, ite_neg h2, r2 q, ite_neg h1]
        have he2_base : ∀ q, q < S → e2 q = e1 q := by
          intro q hq
          rw [r1 q, ite_neg (by omega), ite_neg (by omega), ite_neg (by omega)]
        have he6a : e6 (Y + 1 + a.val) = st.p.x a := by
          rw [hkeep6 _ (by omega) (by omega) (by omega), he2_base _ (by omega), he1a]
        have he6b : e6 (Y + 1 + b.val) = st.p.x b := by
          rw [hkeep6 _ (by omega) (by omega) (by omega), he2_base _ (by omega), he1b]
        have r6 := unprepUVW_run (W := W) (Y := Y) (S := S) (a := a.val) (b := b.val) e6 hz6
          (by omega) (by omega) (by omega)
          (by rw [he6a, hkeep6 S (by omega) (by omega) (by omega), r1 S, ite_pos rfl, he1a])
          (by rw [he6b, hkeep6 (S + 1) (by omega) (by omega) (by omega), r1 (S + 1), ite_neg (by omega), ite_pos rfl, he1b])
          (by rw [he6a, he6b, hkeep6 (S + 2) (by omega) (by omega) (by omega), r1 (S + 2),
                  ite_neg (by omega), ite_neg (by omega), ite_pos rfl, he1a, he1b])
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [r6 0, ite_neg (by omega)]; exact hz6
        · rw [r6 Y, ite_neg (by omega), r5 Y, ite_neg (by omega),
              r4 Y, ite_neg (by omega), r3 Y, ite_neg (by omega), r2 Y, ite_pos rfl,
              he2_base Y (by omega), he2_base (Y + 1 + a.val) (by omega),
              he2_base (Y + 1 + b.val) (by omega), r0 Y, ite_neg (by omega), hsg, he1a, he1b]
        · intro i
          dsimp only
          rw [r6 _, ite_neg (by omega), hkeep6 _ (by omega) (by omega) (by omega),
              he2_base _ (by omega), r0 _, ite_neg (by omega), hpx i]
          by_cases h : i = t <;> simp [h]
        · intro i
          rw [r6 _, ite_neg (by omega), r5 _]
          dsimp only
          by_cases hia : i = a
          · subst i
            rw [ite_neg (by omega), ite_pos rfl, r4 (Y + 1 + M + a.val), ite_pos rfl,
                r3 (Y + 1 + M + a.val), ite_pos rfl, r3 (S + 2), ite_neg (by omega),
                r3 (Y + 1 + M + t.val), ite_neg (by omega),
                r2 (Y + 1 + M + a.val), ite_neg (by omega), r2 (Y + 1 + b.val), ite_neg (by omega),
                r2 (S + 2), ite_neg (by omega), r2 (Y + 1 + M + t.val), ite_neg (by omega),
                he2_base (Y + 1 + M + a.val) (by omega), he2_base (Y + 1 + b.val) (by omega),
                he2_base (Y + 1 + M + t.val) (by omega),
                r1 (S + 2), ite_neg (by omega), ite_neg (by omega), ite_pos rfl,
                r0 (Y + 1 + M + a.val), ite_neg (by omega), r0 (Y + 1 + M + t.val), ite_neg (by omega),
                he1a, he1b, hpz a, hpz t]
            cases st.p.z a <;> cases st.p.x a <;> cases st.p.x b <;> cases st.p.z t <;> rfl
          · have hiav : i.val ≠ a.val := fun h => hia (Fin.ext h)
            by_cases hib : i = b
            · subst i
              rw [ite_pos rfl, ite_neg hia, ite_pos rfl,
                  r4 (Y + 1 + M + b.val), ite_neg (by omega), r4 (Y + 1 + a.val), ite_neg (by omega),
                  r3 (Y + 1 + M + b.val), ite_neg (by omega), r3 (Y + 1 + a.val), ite_neg (by omega),
                  r2 (Y + 1 + M + b.val), ite_neg (by omega), r2 (Y + 1 + a.val), ite_neg (by omega),
                  he2_base (Y + 1 + M + b.val) (by omega), he2_base (Y + 1 + a.val) (by omega),
                  r0 (Y + 1 + M + b.val), ite_neg (by omega), he1a, hpz b]
            · have hibv : i.val ≠ b.val := fun h => hib (Fin.ext h)
              rw [ite_neg (by omega), ite_neg hia, ite_neg hib,
                  r4 _, ite_neg (by omega), r3 _, ite_neg (by omega), r2 _, ite_neg (by omega),
                  he2_base _ (by omega), r0 _, ite_neg (by omega)]
              exact hpz i
        · intro i hi
          rw [r6 _, ite_neg (by omega), hkeep6 _ (by omega) (by omega) (by omega),
              he2_base _ (by omega), r0 _, ite_neg (by omega)]
          exact hnox i hi
        · rw [show Y + 2 + 3 * M + (j + 1) = Y + 2 + 3 * M + j + 1 by omega,
              r6 _, ite_neg (by omega), hkeep6 _ (by omega) (by omega) (by omega),
              he2_base _ (by omega), r0 _, ite_pos rfl,
              show Y + 2 + 3 * M + j + 1 = Y + 2 + 3 * M + (j + 1) by omega,
              hact_next, hact, Bool.false_xor]
        · intro i hi1 hi2
          rw [r6 _, ite_neg (by omega), hkeep6 _ (by omega) (by omega) (by omega),
              he2_base _ (by omega), r0 _, ite_neg (by omega)]
          exact hact_hi i (by omega) hi2
        · intro i hi
          rw [r6 _]
          by_cases hi3 : i < 3
          · rw [ite_pos (by omega)]
          · rw [ite_neg (by omega), hkeep6 _ (by omega) (by omega) (by omega),
                r1 _, ite_neg (by omega), ite_neg (by omega), ite_neg (by omega),
                r0 _, ite_neg (by omega)]
            exact hscr i hi
        · intro q hq
          rw [r6 q, ite_neg (by omega), hkeep6 q (by omega) (by omega) (by omega),
              r1 q, ite_neg (by omega), ite_neg (by omega), ite_neg (by omega),
              r0 q, ite_neg (by omega)]
          exact hout q hq
      · -- s % 4 = 2
        simp only [hs2, toffoliSlot, Bool.xor_false, runN_append]
        have r1 := prepUVW_run (W := W) (Y := Y) (S := S) (a := a.val) (b := b.val) e h0
          (by omega) (by omega) (by omega) (hscr 0 (by omega)) (hscr 1 (by omega)) (hscr 2 (by omega))
        generalize he1 : runN W (prepUVW Y S a.val b.val) e = e1 at r1 ⊢
        have hz1 : e1 0 = false := by rw [r1 0, ite_neg (by omega), ite_neg (by omega), ite_neg (by omega)]; exact h0
        have r2 := prepZQ_run (W := W) (M := M) (Y := Y) (S := S) (t := t.val) e1 hz1
          (by omega) (by omega)
          (by rw [r1 _, ite_neg (by omega), ite_neg (by omega), ite_neg (by omega)]; exact hscr 3 (by omega))
          (by rw [r1 _, ite_neg (by omega), ite_neg (by omega), ite_neg (by omega)]; exact hscr 4 (by omega))
        generalize he2 : runN W (prepZQ M Y S t.val) e1 = e2 at r2 ⊢
        have hz2 : e2 0 = false := by rw [r2 0, ite_neg (by omega), ite_neg (by omega)]; exact hz1
        have r3 := copyG_run (W := W) (a := Y + 2 + 3 * M + j) (t := Y + 2 + 3 * M + j + 1) e2 hz2
          (by omega) (by omega) (by omega) (by omega)
        generalize he3 : runN W (copyG (Y + 2 + 3 * M + j) (Y + 2 + 3 * M + j + 1)) e2 = e3 at r3 ⊢
        have hz3 : e3 0 = false := by rw [r3 0, ite_neg (by omega)]; exact hz2
        have r4 := andG_run (W := W) (a := Y + 2 + 3 * M + j) (b := S + 4) (t := Y + 2 + 3 * M + j + 1) e3 hz3
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        generalize he4 : runN W (andG (Y + 2 + 3 * M + j) (S + 4) (Y + 2 + 3 * M + j + 1)) e3 = e4 at r4 ⊢
        have hz4 : e4 0 = false := by rw [r4 0, ite_neg (by omega)]; exact hz3
        have r5 := notG_run (W := W) (t := Y + 1 + t.val) e4 hz4 (by omega) (by omega)
        generalize he5 : runN W (notG (Y + 1 + t.val)) e4 = e5 at r5 ⊢
        have hz5 : e5 0 = false := by rw [r5 0, ite_neg (by omega)]; exact hz4
        have r6 := copyG_run (W := W) (a := S + 2) (t := Y + 1 + t.val) e5 hz5
          (by omega) (by omega) (by omega) (by omega)
        generalize he6 : runN W (copyG (S + 2) (Y + 1 + t.val)) e5 = e6 at r6 ⊢
        have hz6 : e6 0 = false := by rw [r6 0, ite_neg (by omega)]; exact hz5
        have r7 := andG_run (W := W) (a := Y + 1 + a.val) (b := Y + 1 + M + t.val) (t := Y + 1 + M + a.val) e6 hz6
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        generalize he7 : runN W (andG (Y + 1 + a.val) (Y + 1 + M + t.val) (Y + 1 + M + a.val)) e6 = e7 at r7 ⊢
        have hz7 : e7 0 = false := by rw [r7 0, ite_neg (by omega)]; exact hz6
        have r8 := andG_run (W := W) (a := S) (b := Y + 1 + M + t.val) (t := Y + 1 + M + b.val) e7 hz7
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        generalize he8 : runN W (andG S (Y + 1 + M + t.val) (Y + 1 + M + b.val)) e7 = e8 at r8 ⊢
        have hz8 : e8 0 = false := by rw [r8 0, ite_neg (by omega)]; exact hz7
        have hkeep : ∀ q, q ≠ Y + 2 + 3 * M + j + 1 → q ≠ Y + 1 + t.val →
            q ≠ Y + 1 + M + a.val → q ≠ Y + 1 + M + b.val → e8 q = e2 q := by
          intro q h1 h2 h3 h4
          rw [r8 q, ite_neg h4, r7 q, ite_neg h3, r6 q, ite_neg h2,
              r5 q, ite_neg h2, r4 q, ite_neg h1, r3 q, ite_neg h1]
        have he2_base : ∀ q, q < S → e2 q = e q := by
          intro q hq
          rw [r2 q, ite_neg (by omega), ite_neg (by omega),
              r1 q, ite_neg (by omega), ite_neg (by omega), ite_neg (by omega)]
        have he2_u : e2 S = !(st.p.x a) := by
          rw [r2 S, ite_neg (by omega), ite_neg (by omega), r1 S, ite_pos rfl, hpx a]
        have he2_v : e2 (S + 1) = !(st.p.x b) := by
          rw [r2 (S + 1), ite_neg (by omega), ite_neg (by omega), r1 (S + 1), ite_neg (by omega), ite_pos rfl, hpx b]
        have he2_w : e2 (S + 2) = (!(st.p.x a) && !(st.p.x b)) := by
          rw [r2 (S + 2), ite_neg (by omega), ite_neg (by omega), r1 (S + 2),
              ite_neg (by omega), ite_neg (by omega), ite_pos rfl, hpx a, hpx b]
        have he2_z : e2 (S + 3) = !(st.p.z t) := by
          rw [r2 (S + 3), ite_pos rfl, r1 (Y + 1 + M + t.val),
              ite_neg (by omega), ite_neg (by omega), ite_neg (by omega), hpz t]
        have he2_q : e2 (S + 4) = ((!(st.p.x a) && !(st.p.x b)) && !(st.p.z t)) := by
          rw [r2 (S + 4), ite_neg (by omega), ite_pos rfl,
              r1 (S + 2), ite_neg (by omega), ite_neg (by omega), ite_pos rfl,
              r1 (Y + 1 + M + t.val), ite_neg (by omega), ite_neg (by omega), ite_neg (by omega),
              hpx a, hpx b, hpz t]
        have r9 := unprepZQ_run (W := W) (M := M) (Y := Y) (S := S) (t := t.val) e8 hz8
          (by omega) (by omega)
          (by rw [hkeep (S + 3) (by omega) (by omega) (by omega) (by omega),
                  hkeep (Y + 1 + M + t.val) (by omega) (by omega) (by omega) (by omega),
                  he2_base (Y + 1 + M + t.val) (by omega), hpz t, he2_z])
          (by rw [hkeep (S + 4) (by omega) (by omega) (by omega) (by omega),
                  hkeep (S + 2) (by omega) (by omega) (by omega) (by omega),
                  hkeep (Y + 1 + M + t.val) (by omega) (by omega) (by omega) (by omega),
                  he2_base (Y + 1 + M + t.val) (by omega), hpz t, he2_w, he2_q])
        generalize he9 : runN W (unprepZQ M Y S t.val) e8 = e9 at r9 ⊢
        have hz9 : e9 0 = false := by rw [r9 0, ite_neg (by omega)]; exact hz8
        have r10 := unprepUVW_run (W := W) (Y := Y) (S := S) (a := a.val) (b := b.val) e9 hz9
          (by omega) (by omega) (by omega)
          (by rw [r9 S, ite_neg (by omega), r9 (Y + 1 + a.val), ite_neg (by omega),
                  hkeep S (by omega) (by omega) (by omega) (by omega),
                  hkeep (Y + 1 + a.val) (by omega) (by omega) (by omega) (by omega),
                  he2_base (Y + 1 + a.val) (by omega), hpx a, he2_u])
          (by rw [r9 (S + 1), ite_neg (by omega), r9 (Y + 1 + b.val), ite_neg (by omega),
                  hkeep (S + 1) (by omega) (by omega) (by omega) (by omega),
                  hkeep (Y + 1 + b.val) (by omega) (by omega) (by omega) (by omega),
                  he2_base (Y + 1 + b.val) (by omega), hpx b, he2_v])
          (by rw [r9 (S + 2), ite_neg (by omega), r9 (Y + 1 + a.val), ite_neg (by omega),
                  r9 (Y + 1 + b.val), ite_neg (by omega),
                  hkeep (S + 2) (by omega) (by omega) (by omega) (by omega),
                  hkeep (Y + 1 + a.val) (by omega) (by omega) (by omega) (by omega),
                  hkeep (Y + 1 + b.val) (by omega) (by omega) (by omega) (by omega),
                  he2_base (Y + 1 + a.val) (by omega), he2_base (Y + 1 + b.val) (by omega),
                  hpx a, hpx b, he2_w])
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [r10 0, ite_neg (by omega)]; exact hz9
        · rw [r10 Y, ite_neg (by omega), r9 Y, ite_neg (by omega),
              hkeep Y (by omega) (by omega) (by omega) (by omega), he2_base Y (by omega)]; exact hsg
        · intro i
          rw [r10 _, ite_neg (by omega), r9 _, ite_neg (by omega)]
          dsimp only
          by_cases hi : i = t
          · subst i
            rw [ite_pos rfl, r8 (Y + 1 + t.val), ite_neg (by omega), r7 (Y + 1 + t.val), ite_neg (by omega),
                r6 (Y + 1 + t.val), ite_pos rfl, r5 (Y + 1 + t.val), ite_pos rfl,
                r5 (S + 2), ite_neg (by omega),
                r4 (Y + 1 + t.val), ite_neg (by omega), r4 (S + 2), ite_neg (by omega),
                r3 (Y + 1 + t.val), ite_neg (by omega), r3 (S + 2), ite_neg (by omega),
                he2_base (Y + 1 + t.val) (by omega), hpx t, he2_w]
            cases st.p.x t <;> cases st.p.x a <;> cases st.p.x b <;> rfl
          · have hiv : i.val ≠ t.val := fun h => hi (Fin.ext h)
            rw [ite_neg hi, hkeep _ (by omega) (by omega) (by omega) (by omega),
                he2_base _ (by omega)]; exact hpx i
        · intro i
          rw [r10 _, ite_neg (by omega), r9 _, ite_neg (by omega)]
          dsimp only
          by_cases hia : i = a
          · subst i
            rw [ite_pos rfl, r8 (Y + 1 + M + a.val), ite_neg (by omega), r7 (Y + 1 + M + a.val), ite_pos rfl,
                r6 (Y + 1 + M + a.val), ite_neg (by omega), r6 (Y + 1 + a.val), ite_neg (by omega),
                r6 (Y + 1 + M + t.val), ite_neg (by omega),
                r5 (Y + 1 + M + a.val), ite_neg (by omega), r5 (Y + 1 + a.val), ite_neg (by omega),
                r5 (Y + 1 + M + t.val), ite_neg (by omega),
                r4 (Y + 1 + M + a.val), ite_neg (by omega), r4 (Y + 1 + a.val), ite_neg (by omega),
                r4 (Y + 1 + M + t.val), ite_neg (by omega),
                r3 (Y + 1 + M + a.val), ite_neg (by omega), r3 (Y + 1 + a.val), ite_neg (by omega),
                r3 (Y + 1 + M + t.val), ite_neg (by omega),
                he2_base (Y + 1 + M + a.val) (by omega), he2_base (Y + 1 + a.val) (by omega),
                he2_base (Y + 1 + M + t.val) (by omega), hpz a, hpx a, hpz t]
          · have hiav : i.val ≠ a.val := fun h => hia (Fin.ext h)
            by_cases hib : i = b
            · subst i
              rw [ite_neg hia, ite_pos rfl, r8 (Y + 1 + M + b.val), ite_pos rfl,
                  r7 (Y + 1 + M + b.val), ite_neg (by omega), r7 S, ite_neg (by omega),
                  r7 (Y + 1 + M + t.val), ite_neg (by omega),
                  r6 (Y + 1 + M + b.val), ite_neg (by omega), r6 S, ite_neg (by omega),
                  r6 (Y + 1 + M + t.val), ite_neg (by omega),
                  r5 (Y + 1 + M + b.val), ite_neg (by omega), r5 S, ite_neg (by omega),
                  r5 (Y + 1 + M + t.val), ite_neg (by omega),
                  r4 (Y + 1 + M + b.val), ite_neg (by omega), r4 S, ite_neg (by omega),
                  r4 (Y + 1 + M + t.val), ite_neg (by omega),
                  r3 (Y + 1 + M + b.val), ite_neg (by omega), r3 S, ite_neg (by omega),
                  r3 (Y + 1 + M + t.val), ite_neg (by omega),
                  he2_base (Y + 1 + M + b.val) (by omega), he2_base (Y + 1 + M + t.val) (by omega),
                  hpz b, hpz t, he2_u]
            · have hibv : i.val ≠ b.val := fun h => hib (Fin.ext h)
              rw [ite_neg hia, ite_neg hib,
                  hkeep _ (by omega) (by omega) (by omega) (by omega), he2_base _ (by omega)]
              exact hpz i
        · intro i hi
          rw [r10 _, ite_neg (by omega), r9 _, ite_neg (by omega),
              hkeep _ (by omega) (by omega) (by omega) (by omega), he2_base _ (by omega)]
          exact hnox i hi
        · rw [show Y + 2 + 3 * M + (j + 1) = Y + 2 + 3 * M + j + 1 by omega]
          rw [r10 _, ite_neg (by omega), r9 _, ite_neg (by omega),
              r8 _, ite_neg (by omega), r7 _, ite_neg (by omega),
              r6 _, ite_neg (by omega), r5 _, ite_neg (by omega),
              r4 _, ite_pos rfl, r3 (Y + 2 + 3 * M + j + 1), ite_pos rfl,
              r3 (Y + 2 + 3 * M + j), ite_neg (by omega), r3 (S + 4), ite_neg (by omega),
              he2_base (Y + 2 + 3 * M + j + 1) (by omega), he2_base (Y + 2 + 3 * M + j) (by omega),
              show Y + 2 + 3 * M + j + 1 = Y + 2 + 3 * M + (j + 1) by omega,
              hact_next, hact, he2_q]
          cases st.active <;> cases st.p.x a <;> cases st.p.x b <;> cases st.p.z t <;> rfl
        · intro i hi1 hi2
          rw [r10 _, ite_neg (by omega), r9 _, ite_neg (by omega),
              hkeep _ (by omega) (by omega) (by omega) (by omega), he2_base _ (by omega)]
          exact hact_hi i (by omega) hi2
        · intro i hi
          rw [r10 _]
          by_cases hi3 : i < 3
          · rw [ite_pos (by omega)]
          · rw [ite_neg (by omega), r9 _]
            by_cases hi5 : i < 5
            · rw [ite_pos (by omega)]
            · rw [ite_neg (by omega), hkeep _ (by omega) (by omega) (by omega) (by omega),
                  r2 _, ite_neg (by omega), ite_neg (by omega),
                  r1 _, ite_neg (by omega), ite_neg (by omega), ite_neg (by omega)]
              exact hscr i hi
        · intro q hq
          rw [r10 q, ite_neg (by omega), r9 q, ite_neg (by omega),
              hkeep q (by omega) (by omega) (by omega) (by omega),
              r2 q, ite_neg (by omega), ite_neg (by omega),
              r1 q, ite_neg (by omega), ite_neg (by omega), ite_neg (by omega)]
          exact hout q hq
      · -- s % 4 = 3
        simp only [hs3, toffoliSlot, runN_append]
        have r1 := prepUVW_run (W := W) (Y := Y) (S := S) (a := a.val) (b := b.val) e h0
          (by omega) (by omega) (by omega) (hscr 0 (by omega)) (hscr 1 (by omega)) (hscr 2 (by omega))
        generalize he1 : runN W (prepUVW Y S a.val b.val) e = e1 at r1 ⊢
        have hz1 : e1 0 = false := by rw [r1 0, ite_neg (by omega), ite_neg (by omega), ite_neg (by omega)]; exact h0
        have r2 := prepZQ_run (W := W) (M := M) (Y := Y) (S := S) (t := t.val) e1 hz1
          (by omega) (by omega)
          (by rw [r1 _, ite_neg (by omega), ite_neg (by omega), ite_neg (by omega)]; exact hscr 3 (by omega))
          (by rw [r1 _, ite_neg (by omega), ite_neg (by omega), ite_neg (by omega)]; exact hscr 4 (by omega))
        generalize he2 : runN W (prepZQ M Y S t.val) e1 = e2 at r2 ⊢
        have hz2 : e2 0 = false := by rw [r2 0, ite_neg (by omega), ite_neg (by omega)]; exact hz1
        have r3 := copyG_run (W := W) (a := Y + 2 + 3 * M + j) (t := Y + 2 + 3 * M + j + 1) e2 hz2
          (by omega) (by omega) (by omega) (by omega)
        generalize he3 : runN W (copyG (Y + 2 + 3 * M + j) (Y + 2 + 3 * M + j + 1)) e2 = e3 at r3 ⊢
        have hz3 : e3 0 = false := by rw [r3 0, ite_neg (by omega)]; exact hz2
        have r4 := andG_run (W := W) (a := Y + 2 + 3 * M + j) (b := S + 4) (t := Y + 2 + 3 * M + j + 1) e3 hz3
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        generalize he4 : runN W (andG (Y + 2 + 3 * M + j) (S + 4) (Y + 2 + 3 * M + j + 1)) e3 = e4 at r4 ⊢
        have hz4 : e4 0 = false := by rw [r4 0, ite_neg (by omega)]; exact hz3
        have r5 := notG_run (W := W) (t := Y) e4 hz4 (by omega) (by omega)
        generalize he5 : runN W (notG Y) e4 = e5 at r5 ⊢
        have hz5 : e5 0 = false := by rw [r5 0, ite_neg (by omega)]; exact hz4
        have r6 := andG_run (W := W) (a := Y + 1 + a.val) (b := Y + 1 + b.val) (t := Y) e5 hz5
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        generalize he6 : runN W (andG (Y + 1 + a.val) (Y + 1 + b.val) Y) e5 = e6 at r6 ⊢
        have hz6 : e6 0 = false := by rw [r6 0, ite_neg (by omega)]; exact hz5
        have r7 := copyG_run (W := W) (a := S + 4) (t := Y) e6 hz6 (by omega) (by omega) (by omega) (by omega)
        generalize he7 : runN W (copyG (S + 4) Y) e6 = e7 at r7 ⊢
        have hz7 : e7 0 = false := by rw [r7 0, ite_neg (by omega)]; exact hz6
        have r8 := notG_run (W := W) (t := Y + 1 + t.val) e7 hz7 (by omega) (by omega)
        generalize he8 : runN W (notG (Y + 1 + t.val)) e7 = e8 at r8 ⊢
        have hz8 : e8 0 = false := by rw [r8 0, ite_neg (by omega)]; exact hz7
        have r9 := copyG_run (W := W) (a := S + 2) (t := Y + 1 + t.val) e8 hz8 (by omega) (by omega) (by omega) (by omega)
        generalize he9 : runN W (copyG (S + 2) (Y + 1 + t.val)) e8 = e9 at r9 ⊢
        have hz9 : e9 0 = false := by rw [r9 0, ite_neg (by omega)]; exact hz8
        have r10 := copyG_run (W := W) (a := Y + 1 + b.val) (t := Y + 1 + M + a.val) e9 hz9 (by omega) (by omega) (by omega) (by omega)
        generalize he10 : runN W (copyG (Y + 1 + b.val) (Y + 1 + M + a.val)) e9 = e10 at r10 ⊢
        have hz10 : e10 0 = false := by rw [r10 0, ite_neg (by omega)]; exact hz9
        have r11 := copyG_run (W := W) (a := Y + 1 + M + t.val) (t := Y + 1 + M + a.val) e10 hz10 (by omega) (by omega) (by omega) (by omega)
        generalize he11 : runN W (copyG (Y + 1 + M + t.val) (Y + 1 + M + a.val)) e10 = e11 at r11 ⊢
        have hz11 : e11 0 = false := by rw [r11 0, ite_neg (by omega)]; exact hz10
        have r12 := andG_run (W := W) (a := Y + 1 + b.val) (b := Y + 1 + M + t.val) (t := S + 5) e11 hz11
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        generalize he12 : runN W (andG (Y + 1 + b.val) (Y + 1 + M + t.val) (S + 5)) e11 = e12 at r12 ⊢
        have hz12 : e12 0 = false := by rw [r12 0, ite_neg (by omega)]; exact hz11
        have r13 := andG_run (W := W) (a := S) (b := S + 5) (t := Y + 1 + M + a.val) e12 hz12
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        generalize he13 : runN W (andG S (S + 5) (Y + 1 + M + a.val)) e12 = e13 at r13 ⊢
        have hz13 : e13 0 = false := by rw [r13 0, ite_neg (by omega)]; exact hz12
        have r14 := andG_run (W := W) (a := Y + 1 + b.val) (b := Y + 1 + M + t.val) (t := S + 5) e13 hz13
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        generalize he14 : runN W (andG (Y + 1 + b.val) (Y + 1 + M + t.val) (S + 5)) e13 = e14 at r14 ⊢
        have hz14 : e14 0 = false := by rw [r14 0, ite_neg (by omega)]; exact hz13
        have r15 := copyG_run (W := W) (a := Y + 1 + a.val) (t := Y + 1 + M + b.val) e14 hz14 (by omega) (by omega) (by omega) (by omega)
        generalize he15 : runN W (copyG (Y + 1 + a.val) (Y + 1 + M + b.val)) e14 = e15 at r15 ⊢
        have hz15 : e15 0 = false := by rw [r15 0, ite_neg (by omega)]; exact hz14
        have r16 := andG_run (W := W) (a := S) (b := Y + 1 + M + t.val) (t := Y + 1 + M + b.val) e15 hz15
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        generalize he16 : runN W (andG S (Y + 1 + M + t.val) (Y + 1 + M + b.val)) e15 = e16 at r16 ⊢
        have hz16 : e16 0 = false := by rw [r16 0, ite_neg (by omega)]; exact hz15
        have hkeep : ∀ q, q ≠ Y + 2 + 3 * M + j + 1 → q ≠ Y → q ≠ Y + 1 + t.val →
            q ≠ Y + 1 + M + a.val → q ≠ S + 5 → q ≠ Y + 1 + M + b.val → e16 q = e2 q := by
          intro q h1 h2 h3 h4 h5 h6
          rw [r16 q, ite_neg h6, r15 q, ite_neg h6, r14 q, ite_neg h5,
              r13 q, ite_neg h4, r12 q, ite_neg h5, r11 q, ite_neg h4,
              r10 q, ite_neg h4, r9 q, ite_neg h3, r8 q, ite_neg h3,
              r7 q, ite_neg h2, r6 q, ite_neg h2, r5 q, ite_neg h2,
              r4 q, ite_neg h1, r3 q, ite_neg h1]
        have he2_base : ∀ q, q < S → e2 q = e q := by
          intro q hq
          rw [r2 q, ite_neg (by omega), ite_neg (by omega),
              r1 q, ite_neg (by omega), ite_neg (by omega), ite_neg (by omega)]
        have he2_u : e2 S = !(st.p.x a) := by
          rw [r2 S, ite_neg (by omega), ite_neg (by omega), r1 S, ite_pos rfl, hpx a]
        have he2_v : e2 (S + 1) = !(st.p.x b) := by
          rw [r2 (S + 1), ite_neg (by omega), ite_neg (by omega), r1 (S + 1), ite_neg (by omega), ite_pos rfl, hpx b]
        have he2_w : e2 (S + 2) = (!(st.p.x a) && !(st.p.x b)) := by
          rw [r2 (S + 2), ite_neg (by omega), ite_neg (by omega), r1 (S + 2),
              ite_neg (by omega), ite_neg (by omega), ite_pos rfl, hpx a, hpx b]
        have he2_z : e2 (S + 3) = !(st.p.z t) := by
          rw [r2 (S + 3), ite_pos rfl, r1 (Y + 1 + M + t.val),
              ite_neg (by omega), ite_neg (by omega), ite_neg (by omega), hpz t]
        have he2_q : e2 (S + 4) = ((!(st.p.x a) && !(st.p.x b)) && !(st.p.z t)) := by
          rw [r2 (S + 4), ite_neg (by omega), ite_pos rfl,
              r1 (S + 2), ite_neg (by omega), ite_neg (by omega), ite_pos rfl,
              r1 (Y + 1 + M + t.val), ite_neg (by omega), ite_neg (by omega), ite_neg (by omega),
              hpx a, hpx b, hpz t]
        have he2_r : e2 (S + 5) = false := by
          rw [r2 (S + 5), ite_neg (by omega), ite_neg (by omega),
              r1 (S + 5), ite_neg (by omega), ite_neg (by omega), ite_neg (by omega)]
          exact hscr 5 (by omega)
        have hkeep9 : ∀ q, q ≠ Y + 2 + 3 * M + j + 1 → q ≠ Y → q ≠ Y + 1 + t.val → e9 q = e2 q := by
          intro q h1 h2 h3
          rw [r9 q, ite_neg h3, r8 q, ite_neg h3, r7 q, ite_neg h2,
              r6 q, ite_neg h2, r5 q, ite_neg h2, r4 q, ite_neg h1, r3 q, ite_neg h1]
        have hkeep11 : ∀ q, q ≠ Y + 2 + 3 * M + j + 1 → q ≠ Y → q ≠ Y + 1 + t.val →
            q ≠ Y + 1 + M + a.val → e11 q = e2 q := by
          intro q h1 h2 h3 h4
          rw [r11 q, ite_neg h4, r10 q, ite_neg h4, hkeep9 q h1 h2 h3]
        have hkeep13 : ∀ q, q ≠ Y + 2 + 3 * M + j + 1 → q ≠ Y → q ≠ Y + 1 + t.val →
            q ≠ Y + 1 + M + a.val → q ≠ S + 5 → e13 q = e2 q := by
          intro q h1 h2 h3 h4 h5
          rw [r13 q, ite_neg h4, r12 q, ite_neg h5, hkeep11 q h1 h2 h3 h4]
        have he14_r : e14 (S + 5) = false := by
          rw [r14 (S + 5), ite_pos rfl, r13 (S + 5), ite_neg (by omega), r12 (S + 5), ite_pos rfl,
              hkeep13 (Y + 1 + b.val) (by omega) (by omega) (by omega) (by omega) (by omega),
              hkeep13 (Y + 1 + M + t.val) (by omega) (by omega) (by omega) (by omega) (by omega),
              hkeep11 (S + 5) (by omega) (by omega) (by omega) (by omega),
              hkeep11 (Y + 1 + b.val) (by omega) (by omega) (by omega) (by omega),
              hkeep11 (Y + 1 + M + t.val) (by omega) (by omega) (by omega) (by omega), he2_r]
          cases e2 (Y + 1 + b.val) <;> cases e2 (Y + 1 + M + t.val) <;> rfl
        have r17 := unprepZQ_run (W := W) (M := M) (Y := Y) (S := S) (t := t.val) e16 hz16
          (by omega) (by omega)
          (by rw [hkeep (S + 3) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
                  hkeep (Y + 1 + M + t.val) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
                  he2_base (Y + 1 + M + t.val) (by omega), hpz t, he2_z])
          (by rw [hkeep (S + 4) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
                  hkeep (S + 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
                  hkeep (Y + 1 + M + t.val) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
                  he2_base (Y + 1 + M + t.val) (by omega), hpz t, he2_w, he2_q])
        generalize he17 : runN W (unprepZQ M Y S t.val) e16 = e17 at r17 ⊢
        have hz17 : e17 0 = false := by rw [r17 0, ite_neg (by omega)]; exact hz16
        have r18 := unprepUVW_run (W := W) (Y := Y) (S := S) (a := a.val) (b := b.val) e17 hz17
          (by omega) (by omega) (by omega)
          (by rw [r17 S, ite_neg (by omega), r17 (Y + 1 + a.val), ite_neg (by omega),
                  hkeep S (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
                  hkeep (Y + 1 + a.val) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
                  he2_base (Y + 1 + a.val) (by omega), hpx a, he2_u])
          (by rw [r17 (S + 1), ite_neg (by omega), r17 (Y + 1 + b.val), ite_neg (by omega),
                  hkeep (S + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
                  hkeep (Y + 1 + b.val) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
                  he2_base (Y + 1 + b.val) (by omega), hpx b, he2_v])
          (by rw [r17 (S + 2), ite_neg (by omega), r17 (Y + 1 + a.val), ite_neg (by omega),
                  r17 (Y + 1 + b.val), ite_neg (by omega),
                  hkeep (S + 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
                  hkeep (Y + 1 + a.val) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
                  hkeep (Y + 1 + b.val) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
                  he2_base (Y + 1 + a.val) (by omega), he2_base (Y + 1 + b.val) (by omega),
                  hpx a, hpx b, he2_w])
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [r18 0, ite_neg (by omega)]; exact hz17
        · rw [r18 Y, ite_neg (by omega), r17 Y, ite_neg (by omega),
              r16 Y, ite_neg (by omega), r15 Y, ite_neg (by omega),
              r14 Y, ite_neg (by omega), r13 Y, ite_neg (by omega),
              r12 Y, ite_neg (by omega), r11 Y, ite_neg (by omega),
              r10 Y, ite_neg (by omega), r9 Y, ite_neg (by omega),
              r8 Y, ite_neg (by omega), r7 Y, ite_pos rfl,
              r6 Y, ite_pos rfl, r6 (S + 4), ite_neg (by omega),
              r5 Y, ite_pos rfl, r5 (Y + 1 + a.val), ite_neg (by omega),
              r5 (Y + 1 + b.val), ite_neg (by omega), r5 (S + 4), ite_neg (by omega),
              r4 Y, ite_neg (by omega), r4 (Y + 1 + a.val), ite_neg (by omega),
              r4 (Y + 1 + b.val), ite_neg (by omega), r4 (S + 4), ite_neg (by omega),
              r3 Y, ite_neg (by omega), r3 (Y + 1 + a.val), ite_neg (by omega),
              r3 (Y + 1 + b.val), ite_neg (by omega), r3 (S + 4), ite_neg (by omega),
              he2_base Y (by omega), he2_base (Y + 1 + a.val) (by omega),
              he2_base (Y + 1 + b.val) (by omega), hsg, hpx a, hpx b, he2_q]
          cases st.p.sign <;> cases st.p.x a <;> cases st.p.x b <;> cases st.p.z t <;> rfl
        · intro i
          rw [r18 _, ite_neg (by omega), r17 _, ite_neg (by omega)]
          dsimp only
          by_cases hi : i = t
          · subst i
            rw [ite_pos rfl, r16 (Y + 1 + t.val), ite_neg (by omega), r15 (Y + 1 + t.val), ite_neg (by omega),
                r14 (Y + 1 + t.val), ite_neg (by omega), r13 (Y + 1 + t.val), ite_neg (by omega),
                r12 (Y + 1 + t.val), ite_neg (by omega), r11 (Y + 1 + t.val), ite_neg (by omega),
                r10 (Y + 1 + t.val), ite_neg (by omega), r9 (Y + 1 + t.val), ite_pos rfl,
                r8 (Y + 1 + t.val), ite_pos rfl, r8 (S + 2), ite_neg (by omega),
                r7 (Y + 1 + t.val), ite_neg (by omega), r7 (S + 2), ite_neg (by omega),
                r6 (Y + 1 + t.val), ite_neg (by omega), r6 (S + 2), ite_neg (by omega),
                r5 (Y + 1 + t.val), ite_neg (by omega), r5 (S + 2), ite_neg (by omega),
                r4 (Y + 1 + t.val), ite_neg (by omega), r4 (S + 2), ite_neg (by omega),
                r3 (Y + 1 + t.val), ite_neg (by omega), r3 (S + 2), ite_neg (by omega),
                he2_base (Y + 1 + t.val) (by omega), hpx t, he2_w]
            cases st.p.x t <;> cases st.p.x a <;> cases st.p.x b <;> rfl
          · have hiv : i.val ≠ t.val := fun h => hi (Fin.ext h)
            rw [ite_neg hi, hkeep _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
                he2_base _ (by omega)]; exact hpx i
        · intro i
          rw [r18 _, ite_neg (by omega), r17 _, ite_neg (by omega)]
          dsimp only
          by_cases hia : i = a
          · subst i
            rw [ite_pos rfl, r16 (Y + 1 + M + a.val), ite_neg (by omega), r15 (Y + 1 + M + a.val), ite_neg (by omega),
                r14 (Y + 1 + M + a.val), ite_neg (by omega), r13 (Y + 1 + M + a.val), ite_pos rfl,
                r12 (Y + 1 + M + a.val), ite_neg (by omega), r12 S, ite_neg (by omega),
                r12 (S + 5), ite_pos rfl, r11 (Y + 1 + M + a.val), ite_pos rfl,
                hkeep11 S (by omega) (by omega) (by omega) (by omega),
                hkeep11 (S + 5) (by omega) (by omega) (by omega) (by omega),
                hkeep11 (Y + 1 + b.val) (by omega) (by omega) (by omega) (by omega),
                hkeep11 (Y + 1 + M + t.val) (by omega) (by omega) (by omega) (by omega),
                r10 (Y + 1 + M + a.val), ite_pos rfl, r10 (Y + 1 + M + t.val), ite_neg (by omega),
                hkeep9 (Y + 1 + M + a.val) (by omega) (by omega) (by omega),
                hkeep9 (Y + 1 + b.val) (by omega) (by omega) (by omega),
                hkeep9 (Y + 1 + M + t.val) (by omega) (by omega) (by omega),
                he2_base (Y + 1 + M + a.val) (by omega), he2_base (Y + 1 + b.val) (by omega),
                he2_base (Y + 1 + M + t.val) (by omega), hpz a, hpx b, hpz t, he2_u, he2_r]
            cases st.p.z a <;> cases st.p.x a <;> cases st.p.x b <;> cases st.p.z t <;> rfl
          · have hiav : i.val ≠ a.val := fun h => hia (Fin.ext h)
            by_cases hib : i = b
            · subst i
              rw [ite_neg hia, ite_pos rfl, r16 (Y + 1 + M + b.val), ite_pos rfl,
                  r15 (Y + 1 + M + b.val), ite_pos rfl, r15 S, ite_neg (by omega),
                  r15 (Y + 1 + M + t.val), ite_neg (by omega),
                  r14 (Y + 1 + M + b.val), ite_neg (by omega), r14 (Y + 1 + a.val), ite_neg (by omega),
                  r14 S, ite_neg (by omega), r14 (Y + 1 + M + t.val), ite_neg (by omega),
                  hkeep13 (Y + 1 + M + b.val) (by omega) (by omega) (by omega) (by omega) (by omega),
                  hkeep13 (Y + 1 + a.val) (by omega) (by omega) (by omega) (by omega) (by omega),
                  hkeep13 S (by omega) (by omega) (by omega) (by omega) (by omega),
                  hkeep13 (Y + 1 + M + t.val) (by omega) (by omega) (by omega) (by omega) (by omega),
                  he2_base (Y + 1 + M + b.val) (by omega), he2_base (Y + 1 + a.val) (by omega),
                  he2_base (Y + 1 + M + t.val) (by omega), hpz b, hpx a, hpz t, he2_u]
              cases st.p.z b <;> cases st.p.x a <;> cases st.p.z t <;> rfl
            · have hibv : i.val ≠ b.val := fun h => hib (Fin.ext h)
              rw [ite_neg hia, ite_neg hib,
                  hkeep _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
                  he2_base _ (by omega)]
              exact hpz i
        · intro i hi
          rw [r18 _, ite_neg (by omega), r17 _, ite_neg (by omega),
              hkeep _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
              he2_base _ (by omega)]
          exact hnox i hi
        · rw [show Y + 2 + 3 * M + (j + 1) = Y + 2 + 3 * M + j + 1 by omega]
          rw [r18 _, ite_neg (by omega), r17 _, ite_neg (by omega),
              r16 _, ite_neg (by omega), r15 _, ite_neg (by omega),
              r14 _, ite_neg (by omega), r13 _, ite_neg (by omega),
              r12 _, ite_neg (by omega), r11 _, ite_neg (by omega),
              r10 _, ite_neg (by omega), r9 _, ite_neg (by omega),
              r8 _, ite_neg (by omega), r7 _, ite_neg (by omega),
              r6 _, ite_neg (by omega), r5 _, ite_neg (by omega),
              r4 _, ite_pos rfl, r3 (Y + 2 + 3 * M + j + 1), ite_pos rfl,
              r3 (Y + 2 + 3 * M + j), ite_neg (by omega), r3 (S + 4), ite_neg (by omega),
              he2_base (Y + 2 + 3 * M + j + 1) (by omega), he2_base (Y + 2 + 3 * M + j) (by omega),
              show Y + 2 + 3 * M + j + 1 = Y + 2 + 3 * M + (j + 1) by omega,
              hact_next, hact, he2_q]
          cases st.active <;> cases st.p.x a <;> cases st.p.x b <;> cases st.p.z t <;> rfl
        · intro i hi1 hi2
          rw [r18 _, ite_neg (by omega), r17 _, ite_neg (by omega),
              hkeep _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
              he2_base _ (by omega)]
          exact hact_hi i (by omega) hi2
        · intro i hi
          rw [r18 _]
          by_cases hi3 : i < 3
          · rw [ite_pos (by omega)]
          · rw [ite_neg (by omega), r17 _]
            by_cases hi5 : i < 5
            · rw [ite_pos (by omega)]
            · rw [ite_neg (by omega)]
              by_cases hi5e : i = 5
              · subst hi5e
                rw [r16 (S + 5), ite_neg (by omega), r15 (S + 5), ite_neg (by omega), he14_r]
              · rw [hkeep _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
                    r2 _, ite_neg (by omega), ite_neg (by omega),
                    r1 _, ite_neg (by omega), ite_neg (by omega), ite_neg (by omega)]
                exact hscr i hi
        · intro q hq
          rw [r18 q, ite_neg (by omega), r17 q, ite_neg (by omega),
              hkeep q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
              r2 q, ite_neg (by omega), ite_neg (by omega),
              r1 q, ite_neg (by omega), ite_neg (by omega), ite_neg (by omega)]
          exact hout q hq

theorem backBNG_run {W M T Y S : Nat} (hY : 0 < Y) (hS : S = Y + 3 + 3 * M + T)
    (hW : S + 11 ≤ W) (gs : List (QGate M)) :
    ∀ (j k : Nat) (st : BState M) (e0 e : Env),
      j + toffoliCount gs ≤ T →
      BlockInv T Y S j st e0 e →
      BlockInv T Y S (j + toffoliCount gs) (evalBranchRev gs k st) e0
        (runN W (backBNG M Y S gs j k) e) := by
  induction gs with
  | nil =>
    intro j k st e0 e _ hinv
    simpa [toffoliCount, backBNG, evalBranchRev] using hinv
  | cons g rest ih =>
    intro j k st e0 e hj hinv
    cases g with
    | x t =>
      simp only [toffoliCount, backBNG, evalBranchRev, runN_append] at hj ⊢
      have h1 := stepBNG_run hY hS hW (.x t) j 0 (by simp [toffoliCount]; omega) st e0 e hinv
      simp only [toffoliCount, Nat.add_zero] at h1
      exact ih j k _ e0 _ hj h1
    | cnot c t h =>
      simp only [toffoliCount, backBNG, evalBranchRev, runN_append] at hj ⊢
      have h1 := stepBNG_run hY hS hW (.cnot c t h) j 0 (by simp [toffoliCount]; omega) st e0 e hinv
      simp only [toffoliCount, Nat.add_zero] at h1
      exact ih j k _ e0 _ hj h1
    | h t =>
      simp only [toffoliCount, backBNG, evalBranchRev, runN_append] at hj ⊢
      have h1 := stepBNG_run hY hS hW (.h t) j 0 (by simp [toffoliCount]; omega) st e0 e hinv
      simp only [toffoliCount, Nat.add_zero] at h1
      exact ih j k _ e0 _ hj h1
    | toffoli a b t ha hb =>
      simp only [toffoliCount, backBNG, evalBranchRev, runN_append] at hj ⊢
      have h1 := stepBNG_run hY hS hW (.toffoli a b t ha hb) j (k % 4)
        (by simp [toffoliCount]; omega) st e0 e hinv
      simp only [toffoliCount, Nat.zero_add] at h1
      have h2 := ih (j + 1) (k / 4) _ e0 _ (by omega) h1
      rwa [show j + 1 + toffoliCount rest = j + (toffoliCount rest + 1) by omega] at h2

/-- Helper relating `evalBState` to `shiftPos`. -/
theorem shiftPos_evalBState {m : Nat} (st : BState m) (s : Bits m) (v : Nat)
    (hpos : st.active = true → noX st.p = true →
      !(xor st.p.sign (bitDot st.p.z s.get)) = false → 1 ≤ v) :
    ((shiftPos (st.active && noX st.p)
      (!(xor st.p.sign (bitDot st.p.z s.get))) v : Nat) : Int) =
    (v : Int) + evalBState st s := by
  unfold evalBState evalPauliBasis shiftPos
  rw [any_eq_not_noX]
  cases hact : st.active with
  | false => simp
  | true =>
    cases hnx : noX st.p with
    | false => simp
    | true =>
      simp only [Bool.true_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases hbit : xor st.p.sign (bitDot st.p.z s.get) with
      | false => simp [sgn]
      | true =>
        have h1 : 1 ≤ v := hpos hact hnx (by rw [hbit]; rfl)
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, sgn]
        omega

/-- Full per-branch specification: shifts the one-hot accumulator from `X` to `X + Q`
    by `evalBState (evalBranchRev c.gates.reverse k st0) (x.padZeros c.ancillas) ∈ {-1, 0, +1}`. -/
theorem branchStepNG_spec {n : Nat} (c : QuantumCircuit n) (x : Bits n) (k v : Nat)
    (hk : k < Vc c) (hv : v < Nc c)
    (hv' : shiftPos
      ((evalBranchRev c.gates.reverse k { active := true, p := pauliZ c.output }).active &&
        noX (evalBranchRev c.gates.reverse k { active := true, p := pauliZ c.output }).p)
      (!(xor (evalBranchRev c.gates.reverse k { active := true, p := pauliZ c.output }).p.sign
        (bitDot (evalBranchRev c.gates.reverse k { active := true, p := pauliZ c.output }).p.z
          (x.padZeros c.ancillas).get))) v < Nc c)
    (hpos : (evalBranchRev c.gates.reverse k { active := true, p := pauliZ c.output }).active = true →
      noX (evalBranchRev c.gates.reverse k { active := true, p := pauliZ c.output }).p = true →
      !(xor (evalBranchRev c.gates.reverse k { active := true, p := pauliZ c.output }).p.sign
        (bitDot (evalBranchRev c.gates.reverse k { active := true, p := pauliZ c.output }).p.z
          (x.padZeros c.ancillas).get)) = false → 1 ≤ v)
    (e : Env) (hz : e 0 = false)
    (hin : ∀ i : Fin n, e (Ac c + i.val) = x.get i)
    (hreg : ∀ i, i < Nc c → e (1 + k * Qc c + i) = decide (i = v))
    (hfresh : ∀ i, 1 + k * Qc c + Nc c ≤ i → i < 1 + (k + 1) * Qc c + Nc c → e i = false) :
    let stf := evalBranchRev c.gates.reverse k { active := true, p := pauliZ c.output }
    let mt := stf.active && noX stf.p
    let same := !(xor stf.p.sign (bitDot stf.p.z (x.padZeros c.ancillas).get))
    (∀ i, i < Nc c → runN (Wc c) (branchStepNG c k) e (1 + (k + 1) * Qc c + i) =
      decide (i = shiftPos mt same v)) ∧
    (∀ q, (q < 1 + k * Qc c + Nc c ∨ 1 + (k + 1) * Qc c + Nc c ≤ q) →
      runN (Wc c) (branchStepNG c k) e q = e q) := by
  intro stf mt same
  let M := Mc c
  let T := Tc c
  let N := Nc c
  let Q := Qc c
  let X := 1 + k * Q
  let Y := X + N
  let S := Y + 3 + 3 * M + T
  have hMeq : M = n + c.ancillas := rfl
  have hNeq : N = Nc c := rfl
  have hQdef : Q = Qc c := rfl
  have hXdef : X = 1 + k * Qc c := rfl
  have hQeq : 1 + (k + 1) * Qc c = X + Q := by
    simp only [X, Q, Nat.succ_mul]; omega
  have hYS : S + 11 = X + Q := by
    simp only [S, Y, Q, Qc, Rc, M, T, N]; omega
  have hXW : X + Q + N ≤ Wc c := by
    have h1 : (k + 1) * Qc c ≤ Vc c * Qc c := Nat.mul_le_mul_right (Qc c) hk
    have h2 : X + Q = 1 + (k + 1) * Qc c := hQeq.symm
    unfold Wc Ac OUTc XEc; omega
  have hXAc : X + Q + N ≤ Ac c := by
    have h1 : (k + 1) * Qc c ≤ Vc c * Qc c := Nat.mul_le_mul_right (Qc c) hk
    have h2 : X + Q = 1 + (k + 1) * Qc c := hQeq.symm
    unfold Ac OUTc XEc; omega
  unfold branchStepNG
  simp only [runN_append]
  -- Stage 1: init pz[output] and act[0]
  have rInit1 := notG_run (W := Wc c) (t := Y + 1 + M + c.output.val) e hz (by omega) (by omega)
  generalize he1 : runN (Wc c) (notG (Y + 1 + M + c.output.val)) e = e1 at rInit1 ⊢
  have hz1 : e1 0 = false := by rw [rInit1 0, ite_neg (by omega)]; exact hz
  have rInit2 := notG_run (W := Wc c) (t := Y + 2 + 3 * M) e1 hz1 (by omega) (by omega)
  generalize he2 : runN (Wc c) (notG (Y + 2 + 3 * M)) e1 = e2 at rInit2 ⊢
  have hinv0 : BlockInv T Y S 0 { active := true, p := pauliZ c.output } e e2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [rInit2 0, ite_neg (by omega)]; exact hz1
    · rw [rInit2 Y, ite_neg (by omega), rInit1 Y, ite_neg (by omega)]
      exact hfresh Y (by omega) (by omega)
    · intro i
      rw [rInit2 _, ite_neg (by omega), rInit1 _, ite_neg (by omega)]
      exact hfresh _ (by omega) (by omega)
    · intro i
      rw [rInit2 _, ite_neg (by omega), rInit1 _]
      by_cases hi : i = c.output
      · subst i
        rw [ite_pos (by omega), hfresh _ (by omega) (by omega)]; simp [pauliZ]
      · have hiv : i.val ≠ c.output.val := fun h => hi (Fin.ext h)
        rw [ite_neg (by omega), hfresh _ (by omega) (by omega)]; simp [pauliZ, hi]
    · intro i hi
      rw [rInit2 _, ite_neg (by omega), rInit1 _, ite_neg (by omega)]
      exact hfresh _ (by omega) (by omega)
    · rw [Nat.add_zero, rInit2 _, ite_pos (by omega), rInit1 _, ite_neg (by omega),
          hfresh _ (by omega) (by omega)]; rfl
    · intro i hi1 hi2
      rw [rInit2 _, ite_neg (by omega), rInit1 _, ite_neg (by omega)]
      exact hfresh _ (by omega) (by omega)
    · intro i hi
      rw [rInit2 _, ite_neg (by omega), rInit1 _, ite_neg (by omega)]
      exact hfresh _ (by omega) (by omega)
    · intro q hq
      rw [rInit2 q, ite_neg (by omega), rInit1 q, ite_neg (by omega)]
  -- Stage 2: backBNG
  have htrev : toffoliCount (m := M) c.gates.reverse = T := toffoliCount_reverse c.gates
  have hback := backBNG_run (W := Wc c) (M := M) (T := T) (Y := Y) (S := S)
    (by omega) (by omega) (by omega) c.gates.reverse 0 k { active := true, p := pauliZ c.output } e e2
    (by rw [Nat.zero_add, htrev]; exact Nat.le_refl _) hinv0
  rw [Nat.zero_add, htrev] at hback
  generalize he3 : runN (Wc c) (backBNG M Y S c.gates.reverse 0 k) e2 = e3 at hback ⊢
  obtain ⟨h3_0, h3_sg, h3_px, h3_pz, h3_nox, h3_act, _, h3_scr, h3_out⟩ := hback
  -- Stage 3: dot product
  have hdot := loop_inv (W := Wc c)
    (fun i => andG (Y + 1 + M + c.ancillas + i) (Ac c + i) Y)
    (fun j e' =>
      e' 0 = false ∧
      e' Y = xor stf.p.sign (CliffordUniform.prefixDot stf.p.z x j) ∧
      (∀ i : Fin M, e' (Y + 1 + i.val) = stf.p.x i) ∧
      (∀ i : Fin M, e' (Y + 1 + M + i.val) = stf.p.z i) ∧
      (∀ i : Nat, i ≤ M → e' (Y + 1 + 2 * M + i) = false) ∧
      e' (Y + 2 + 3 * M + T) = stf.active ∧
      (∀ i : Nat, i < 11 → e' (S + i) = false) ∧
      (∀ q : Nat, (q < Y ∨ S + 11 ≤ q) → e' q = e q)) n e3
    ⟨h3_0, by rw [CliffordUniform.prefixDot, Bool.xor_false]; exact h3_sg, h3_px, h3_pz, h3_nox, h3_act, h3_scr, h3_out⟩
    (fun j e' hj ⟨I0, Isg, Ipx, Ipz, Inox, Iact, Iscr, Iout⟩ => by
      have hr := andG_run (W := Wc c) (a := Y + 1 + M + c.ancillas + j) (b := Ac c + j) (t := Y) e' I0
        (by unfold Wc; omega) (by unfold Wc; omega) (by omega) (by omega) (by omega) (by omega)
      refine ⟨by rw [hr 0, ite_neg (by omega)]; exact I0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hr Y, ite_pos rfl, Isg]
        simp only [CliffordUniform.prefixDot, hj, ↓reduceDIte]
        have hzj : e' (Y + 1 + M + c.ancillas + j) = stf.p.z ⟨c.ancillas + j, by omega⟩ := by
          have := Ipz ⟨c.ancillas + j, by omega⟩
          rw [show Y + 1 + M + c.ancillas + j = Y + 1 + M + (c.ancillas + j) by omega]
          exact this
        have hxj : e' (Ac c + j) = x.get ⟨j, hj⟩ := by
          rw [Iout (Ac c + j) (Or.inr (by omega))]; exact hin ⟨j, hj⟩
        rw [hzj, hxj]
        cases stf.p.sign <;> cases CliffordUniform.prefixDot stf.p.z x j <;>
          cases stf.p.z ⟨c.ancillas + j, by omega⟩ <;> cases x.get ⟨j, hj⟩ <;> rfl
      · intro i; rw [hr _, ite_neg (by omega)]; exact Ipx i
      · intro i; rw [hr _, ite_neg (by omega)]; exact Ipz i
      · intro i hi; rw [hr _, ite_neg (by omega)]; exact Inox i hi
      · rw [hr _, ite_neg (by omega)]; exact Iact
      · intro i hi; rw [hr _, ite_neg (by omega)]; exact Iscr i hi
      · intro q hq; rw [hr q, ite_neg (by omega)]; exact Iout q hq)
  generalize he4 : runN (Wc c) ((List.range n).flatMap fun i =>
    andG (Y + 1 + M + c.ancillas + i) (Ac c + i) Y) e3 = e4 at hdot ⊢
  obtain ⟨h4_0, h4_sg, h4_px, _, h4_nox, h4_act, h4_scr, h4_out⟩ := hdot
  rw [← CliffordUniform.xorFin_padZeros_aux x c.ancillas stf.p.z] at h4_sg
  -- Stage 4: noX
  have rNox0 := notG_run (W := Wc c) (t := Y + 1 + 2 * M) e4 h4_0 (by omega) (by omega)
  generalize he5 : runN (Wc c) (notG (Y + 1 + 2 * M)) e4 = e5 at rNox0 ⊢
  have hnoxLoop := loop_inv (W := Wc c)
    (fun i => notG (Y + 1 + i) ++
      andG (Y + 1 + 2 * M + i) (Y + 1 + i) (Y + 1 + 2 * M + i + 1) ++
      notG (Y + 1 + i))
    (fun j e' =>
      e' 0 = false ∧
      e' Y = xor stf.p.sign (bitDot stf.p.z (x.padZeros c.ancillas).get) ∧
      (∀ i : Fin M, e' (Y + 1 + i.val) = stf.p.x i) ∧
      e' (Y + 1 + 2 * M + j) = (List.range j).all (fun i => if h : i < M then !stf.p.x ⟨i, h⟩ else true) ∧
      (∀ i : Nat, j < i → i ≤ M → e' (Y + 1 + 2 * M + i) = false) ∧
      e' (Y + 2 + 3 * M + T) = stf.active ∧
      (∀ i : Nat, i < 11 → e' (S + i) = false) ∧
      (∀ q : Nat, (q < Y ∨ S + 11 ≤ q) → e' q = e q)) M e5
    ⟨by rw [rNox0 0, ite_neg (by omega)]; exact h4_0,
     by rw [rNox0 Y, ite_neg (by omega)]; exact h4_sg,
     fun i => by rw [rNox0 _, ite_neg (by omega)]; exact h4_px i,
     by have h0 := h4_nox 0 (Nat.zero_le _); rw [Nat.add_zero] at h0; rw [Nat.add_zero, rNox0 _, ite_pos rfl, h0]; rfl,
     fun i hi1 hi2 => by rw [rNox0 _, ite_neg (by omega)]; exact h4_nox i hi2,
     by rw [rNox0 _, ite_neg (by omega)]; exact h4_act,
     fun i hi => by rw [rNox0 _, ite_neg (by omega)]; exact h4_scr i hi,
     fun q hq => by rw [rNox0 q, ite_neg (by omega)]; exact h4_out q hq⟩
    (fun j e' hj ⟨I0, Isg, Ipx, Inox, Inox_hi, Iact, Iscr, Iout⟩ => by
      simp only [runN_append]
      have s1 := notG_run (W := Wc c) (t := Y + 1 + j) e' I0 (by omega) (by omega)
      generalize h1 : runN (Wc c) (notG (Y + 1 + j)) e' = ea at s1 ⊢
      have hza : ea 0 = false := by rw [s1 0, ite_neg (by omega)]; exact I0
      have s2 := andG_run (W := Wc c) (a := Y + 1 + 2 * M + j) (b := Y + 1 + j)
        (t := Y + 1 + 2 * M + j + 1) ea hza (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      generalize h2 : runN (Wc c) (andG (Y + 1 + 2 * M + j) (Y + 1 + j) (Y + 1 + 2 * M + j + 1)) ea = eb at s2 ⊢
      have hzb : eb 0 = false := by rw [s2 0, ite_neg (by omega)]; exact hza
      have s3 := notG_run (W := Wc c) (t := Y + 1 + j) eb hzb (by omega) (by omega)
      refine ⟨by rw [s3 0, ite_neg (by omega)]; exact hzb,
              by rw [s3 Y, ite_neg (by omega), s2 Y, ite_neg (by omega), s1 Y, ite_neg (by omega)]; exact Isg,
              fun i => ?_, ?_, ?_,
              by rw [s3 _, ite_neg (by omega), s2 _, ite_neg (by omega), s1 _, ite_neg (by omega)]; exact Iact,
              fun i hi => by rw [s3 _, ite_neg (by omega), s2 _, ite_neg (by omega), s1 _, ite_neg (by omega)]; exact Iscr i hi,
              fun q hq => by rw [s3 q, ite_neg (by omega), s2 q, ite_neg (by omega), s1 q, ite_neg (by omega)]; exact Iout q hq⟩
      · rw [s3 _]
        by_cases hij : i.val = j
        · rw [hij, ite_pos rfl, s2 _, ite_neg (by omega), s1 _, ite_pos rfl, ← hij, Ipx i]
          cases stf.p.x i <;> rfl
        · rw [ite_neg (by omega), s2 _, ite_neg (by omega), s1 _, ite_neg (by omega)]
          exact Ipx i
      · rw [show Y + 1 + 2 * M + (j + 1) = Y + 1 + 2 * M + j + 1 by omega,
            s3 (Y + 1 + 2 * M + j + 1), ite_neg (by omega), s2 (Y + 1 + 2 * M + j + 1), ite_pos rfl,
            s1 (Y + 1 + 2 * M + j + 1), ite_neg (by omega), s1 (Y + 1 + 2 * M + j), ite_neg (by omega),
            s1 (Y + 1 + j), ite_pos rfl,
            show Y + 1 + 2 * M + j + 1 = Y + 1 + 2 * M + (j + 1) by omega,
            Inox_hi (j + 1) (by omega) (by omega), Bool.false_xor, Inox, Ipx ⟨j, hj⟩,
            List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true]
        congr 1; rw [dite_eq_left_of_eq_true (eq_true hj)]; rfl
      · intro i hi1 hi2
        rw [s3 _, ite_neg (by omega), s2 _, ite_neg (by omega), s1 _, ite_neg (by omega)]
        exact Inox_hi i (by omega) hi2)
  generalize he6 : runN (Wc c) ((List.range M).flatMap fun i =>
    notG (Y + 1 + i) ++ andG (Y + 1 + 2 * M + i) (Y + 1 + i) (Y + 1 + 2 * M + i + 1) ++
    notG (Y + 1 + i)) e5 = e6 at hnoxLoop ⊢
  obtain ⟨h6_0, h6_sg, _, h6_noxM, _, h6_act, h6_scr, h6_out⟩ := hnoxLoop
  have hnoxM_eq : e6 (Y + 1 + 3 * M) = noX stf.p := by
    rw [show Y + 1 + 3 * M = Y + 1 + 2 * M + M by omega, h6_noxM]; rfl
  -- Stage 5: control wires mt (S+6), same (S+7), plus (S+8), minus (S+9), stay (S+10)
  have rMt := andG_run (W := Wc c) (a := Y + 2 + 3 * M + T) (b := Y + 1 + 3 * M) (t := S + 6) e6 h6_0
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  generalize he7 : runN (Wc c) (andG (Y + 2 + 3 * M + T) (Y + 1 + 3 * M) (S + 6)) e6 = e7 at rMt ⊢
  have hz7 : e7 0 = false := by rw [rMt 0, ite_neg (by omega)]; exact h6_0
  have rSm := copyNot_run (W := Wc c) (a := Y) (t := S + 7) e7 hz7 (by omega) (by omega) (by omega) (by omega)
  rw [runN_append] at rSm
  generalize he8 : runN (Wc c) (notG (S + 7)) (runN (Wc c) (copyG Y (S + 7)) e7) = e8 at rSm ⊢
  have hz8 : e8 0 = false := by rw [rSm 0, ite_neg (by omega)]; exact hz7
  have rPl := andG_run (W := Wc c) (a := S + 6) (b := S + 7) (t := S + 8) e8 hz8
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  generalize he9 : runN (Wc c) (andG (S + 6) (S + 7) (S + 8)) e8 = e9 at rPl ⊢
  have hz9 : e9 0 = false := by rw [rPl 0, ite_neg (by omega)]; exact hz8
  have rMi := copy2_run (W := Wc c) (a := S + 6) (b := S + 8) (t := S + 9) e9 hz9
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [runN_append] at rMi
  generalize he10 : runN (Wc c) (copyG (S + 8) (S + 9)) (runN (Wc c) (copyG (S + 6) (S + 9)) e9) = e10 at rMi ⊢
  have hz10 : e10 0 = false := by rw [rMi 0, ite_neg (by omega)]; exact hz9
  have rSt := copyNot_run (W := Wc c) (a := S + 6) (t := S + 10) e10 hz10 (by omega) (by omega) (by omega) (by omega)
  rw [runN_append] at rSt
  generalize he11 : runN (Wc c) (notG (S + 10)) (runN (Wc c) (copyG (S + 6) (S + 10)) e10) = e11 at rSt ⊢
  have hz11 : e11 0 = false := by rw [rSt 0, ite_neg (by omega)]; exact hz10
  have hmt_val : e7 (S + 6) = mt := by
    rw [rMt (S + 6), ite_pos rfl, h6_scr 6 (by omega), Bool.false_xor, h6_act, hnoxM_eq]
  have hsm_val : e8 (S + 7) = same := by
    rw [rSm (S + 7), ite_pos rfl, rMt (S + 7), ite_neg (by omega), rMt Y, ite_neg (by omega),
        h6_scr 7 (by omega), h6_sg]; simp [same]
  have hpl_val : e9 (S + 8) = (mt && same) := by
    rw [rPl (S + 8), ite_pos rfl, rSm (S + 8), ite_neg (by omega), rMt (S + 8), ite_neg (by omega),
        h6_scr 8 (by omega), Bool.false_xor, rSm (S + 6), ite_neg (by omega), hmt_val, hsm_val]
  have hmi_val : e10 (S + 9) = (mt && !same) := by
    rw [rMi (S + 9), ite_pos rfl, rPl (S + 9), ite_neg (by omega), rSm (S + 9), ite_neg (by omega),
        rMt (S + 9), ite_neg (by omega), h6_scr 9 (by omega),
        rPl (S + 6), ite_neg (by omega), rSm (S + 6), ite_neg (by omega), hmt_val, hpl_val]
    cases mt <;> cases same <;> rfl
  have hst_val : e11 (S + 10) = !mt := by
    rw [rSt (S + 10), ite_pos rfl, rMi (S + 10), ite_neg (by omega), rPl (S + 10), ite_neg (by omega),
        rSm (S + 10), ite_neg (by omega), rMt (S + 10), ite_neg (by omega), h6_scr 10 (by omega),
        rMi (S + 6), ite_neg (by omega), rPl (S + 6), ite_neg (by omega), rSm (S + 6), ite_neg (by omega),
        hmt_val]
    cases mt <;> rfl
  have hpl11 : e11 (S + 7 + 1) = (mt && same) := by
    rw [show S + 7 + 1 = S + 8 by omega, rSt (S + 8), ite_neg (by omega), rMi (S + 8), ite_neg (by omega), hpl_val]
  have hmi11 : e11 (S + 7 + 2) = (mt && !same) := by
    rw [show S + 7 + 2 = S + 9 by omega, rSt (S + 9), ite_neg (by omega), hmi_val]
  have hst11 : e11 (S + 7 + 3) = !mt := by
    rw [show S + 7 + 3 = S + 10 by omega, hst_val]
  have hfar11 : ∀ q, (q < Y ∨ S + 11 ≤ q) → e11 q = e q := by
    intro q hq
    rw [rSt q, ite_neg (by omega), rMi q, ite_neg (by omega),
        rPl q, ite_neg (by omega), rSm q, ite_neg (by omega),
        rMt q, ite_neg (by omega)]
    exact h6_out q hq
  -- Stage 6: cellGates N X Q (S + 7)
  have hcells := loop_inv (W := Wc c) (cellGates N X Q (S + 7))
    (fun j e' =>
      (∀ i, i < j → e' (X + Q + i) = decide (i = shiftPos mt same v)) ∧
      (∀ q, (q < X + Q ∨ X + Q + j ≤ q) → e' q = e11 q)) N e11
    ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩
    (fun j e' hj ⟨I1, I2⟩ => by
      have hz' : e' 0 = false := by rw [I2 0 (by omega)]; exact hz11
      unfold cellGates
      simp only [runN_append]
      have c1 := andCond_run (W := Wc c) (0 < j) (a := S + 7 + 1) (b := X + j - 1) (t := X + Q + j) e' hz'
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      generalize h1 : runN (Wc c) (if 0 < j then andG (S + 7 + 1) (X + j - 1) (X + Q + j) else []) e' = ea at c1 ⊢
      have hza : ea 0 = false := by rw [c1 0, ite_neg (by omega)]; exact hz'
      have c2 := andCond_run (W := Wc c) (j + 1 < N) (a := S + 7 + 2) (b := X + j + 1) (t := X + Q + j) ea hza
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      generalize h2 : runN (Wc c) (if j + 1 < N then andG (S + 7 + 2) (X + j + 1) (X + Q + j) else []) ea = eb at c2 ⊢
      have hzb : eb 0 = false := by rw [c2 0, ite_neg (by omega)]; exact hza
      have c3 := andG_run (W := Wc c) (a := S + 7 + 3) (b := X + j) (t := X + Q + j) eb hzb
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      refine ⟨fun i hi => ?_, fun q hq => ?_⟩
      · rw [c3 _]
        by_cases hij : i = j
        · subst hij
          rw [ite_pos rfl, c2 (X + Q + i), ite_pos rfl, c1 (X + Q + i), ite_pos rfl,
              c2 (S + 7 + 3), ite_neg (by omega), c2 (X + i), ite_neg (by omega),
              c1 (S + 7 + 2), ite_neg (by omega), c1 (X + i + 1), ite_neg (by omega),
              c1 (S + 7 + 3), ite_neg (by omega), c1 (X + i), ite_neg (by omega)]
          rw [I2 (X + Q + i) (by omega), hfar11 (X + Q + i) (by omega), hfresh (X + Q + i) (by omega) (by omega)]
          rw [I2 (S + 7 + 1) (by omega), hpl11, I2 (S + 7 + 2) (by omega), hmi11,
              I2 (S + 7 + 3) (by omega), hst11]
          rw [I2 (X + i) (by omega), hfar11 (X + i) (by omega), hreg i hj]
          have hxm1 : (decide (0 < i) && (mt && same) && e' (X + i - 1)) =
              (decide (0 < i) && (mt && same) && decide (i - 1 = v)) := by
            by_cases h0i : 0 < i
            · rw [I2 (X + i - 1) (by omega), hfar11 (X + i - 1) (by omega),
                  show X + i - 1 = X + (i - 1) by omega, hreg (i - 1) (by omega)]
            · simp [h0i]
          have hxp1 : (decide (i + 1 < N) && (mt && !same) && e' (X + i + 1)) =
              (decide (i + 1 < N) && (mt && !same) && decide (i + 1 = v)) := by
            by_cases hni : i + 1 < N
            · rw [I2 (X + i + 1) (by omega), hfar11 (X + i + 1) (by omega),
                  show X + i + 1 = X + (i + 1) by omega, hreg (i + 1) hni]
            · simp [hni]
          rw [hxm1, hxp1]
          exact cell_value mt same v N i hv hv' (fun h1 h2 => by
            simp only [mt, same, Bool.and_eq_true] at h1 h2
            exact hpos h1.1 h1.2 (by
              revert h2
              cases (stf.p.sign ^^ bitDot stf.p.z (x.padZeros c.ancillas).get) <;> decide))
        · rw [ite_neg (by omega), c2 _, ite_neg (by omega), c1 _, ite_neg (by omega)]
          exact I1 i (by omega)
      · rw [c3 q, ite_neg (by omega), c2 q, ite_neg (by omega), c1 q, ite_neg (by omega)]
        exact I2 q (by omega))
  obtain ⟨hC1, hC2⟩ := hcells
  refine ⟨fun i hi => ?_, fun q hq => ?_⟩
  · rw [hQeq]; exact hC1 i hi
  · have hq' : q < X + Q ∨ X + Q + N ≤ q := by omega
    rw [hC2 q hq', hfar11 q (by omega)]

/-- Partial sum of branch contributions for `0 ≤ j ≤ Vc c`. -/
def partialSum {n : Nat} (c : QuantumCircuit n) (x : Bits n) (j : Nat) : Int :=
  ((List.range j).map fun k =>
    evalBState (evalBranchRev c.gates.reverse k { active := true, p := pauliZ c.output })
      (x.padZeros c.ancillas)).sum

theorem evalBState_bound {m : Nat} (st : BState m) (s : Bits m) :
    -1 ≤ evalBState st s ∧ evalBState st s ≤ 1 := by
  unfold evalBState evalPauliBasis
  rw [any_eq_not_noX]
  cases st.active
  · simp
  · cases noX st.p
    · simp
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases xor st.p.sign (bitDot st.p.z s.get) <;> simp [sgn]

theorem partialSum_bound {n : Nat} (c : QuantumCircuit n) (x : Bits n) (j : Nat) :
    -(j : Int) ≤ partialSum c x j ∧ partialSum c x j ≤ (j : Int) := by
  induction j with
  | zero => simp [partialSum]
  | succ j ih =>
    simp only [partialSum, List.range_succ, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero] at ih ⊢
    have hb := evalBState_bound
      (evalBranchRev c.gates.reverse j { active := true, p := pauliZ c.output })
      (x.padZeros c.ancillas)
    omega

theorem compileLogToffoli_eval {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    evalClassical (compileLogToffoli c) x = logToffoliSimAccept c x := by
  have hbridge : evalClassical (compileLogToffoli c) x =
      runN (Wc c) (compileLogToffoliNG c) (envOf (x.padZeros (Ac c))) (OUTc c) := by
    unfold evalClassical compileLogToffoli
    have hOW : OUTc c < Wc c := by unfold Wc Ac; omega
    have h := congrFun (envOf_bridge (W := Wc c) (compileLogToffoliNG c) (x.padZeros (Ac c))) (OUTc c)
    change (if h : OUTc c < Wc c then _ else false) = _ at h
    rw [dite_pos hOW] at h
    exact h
  rw [hbridge]
  unfold compileLogToffoliNG
  simp only [runN_append]
  let e0 := envOf (x.padZeros (Ac c))
  have he0_anc : ∀ i, i < Ac c → e0 i = false := by
    intro i hi
    have hlt : i < n + Ac c := by omega
    simp only [e0, envOf, hlt, ↓reduceDIte]
    rw [Bits.get_padZeros]; simp [hi]
  have he0_in : ∀ i : Fin n, e0 (Ac c + i.val) = x.get i := by
    intro i
    have hlt : Ac c + i.val < n + Ac c := by omega
    simp only [e0, envOf, hlt, ↓reduceDIte]
    rw [Bits.get_padZeros]
    have hnot : ¬ (Ac c + i.val < Ac c) := by omega
    simp only [hnot, ↓reduceDIte]
    congr 1; exact Fin.ext (by dsimp; omega)
  -- Stage 1: init one-hot at 1 + Vc c
  have hinit := notG_run (W := Wc c) (t := 1 + Vc c) e0 (he0_anc 0 (by unfold Ac OUTc XEc Nc; omega))
    (by unfold Wc Ac OUTc XEc Nc; omega) (by omega)
  generalize he1 : runN (Wc c) (notG (1 + Vc c)) e0 = e1 at hinit ⊢
  -- Stage 2: loop over all Vc c branches
  let pos (j : Nat) : Nat := (Vc c + partialSum c x j).toNat
  have hpos_eq : ∀ j, j ≤ Vc c → ((pos j : Nat) : Int) = (Vc c : Int) + partialSum c x j := by
    intro j hj
    have hb := partialSum_bound c x j
    dsimp only [pos]
    omega
  have hloop := loop_inv (W := Wc c) (branchStepNG c)
    (fun j e' =>
      e' 0 = false ∧
      (∀ i : Fin n, e' (Ac c + i.val) = x.get i) ∧
      (∀ i, i < Nc c → e' (1 + j * Qc c + i) = decide (i = pos j)) ∧
      (∀ i, 1 + j * Qc c + Nc c ≤ i → i < Ac c → e' i = false)) (Vc c) e1
    ⟨by rw [hinit 0, ite_neg (by omega)]; exact he0_anc 0 (by unfold Ac OUTc XEc Nc; omega),
     fun i => by rw [hinit _, ite_neg (by unfold Ac OUTc XEc Nc; omega)]; exact he0_in i,
     fun i hi => by
       rw [Nat.zero_mul, Nat.add_zero, hinit (1 + i)]
       have hp0 : pos 0 = Vc c := by simp [pos, partialSum]
       rw [hp0]
       have h1A : 1 + i < Ac c := by
         have : 1 ≤ Vc c * Qc c := Nat.mul_pos (by rw [Vc_eq]; exact Nat.pow_pos (by decide)) (by unfold Qc Nc; omega)
         unfold Nc at hi; unfold Ac OUTc XEc Nc; omega
       by_cases h : i = Vc c
       · subst h; rw [ite_pos rfl, he0_anc _ h1A]; simp
       · rw [ite_neg (by omega), he0_anc _ h1A]; simp [h],
     fun i hi1 hi2 => by
       rw [Nat.zero_mul, Nat.add_zero] at hi1
       rw [hinit i, ite_neg (by unfold Nc at hi1; omega)]
       exact he0_anc i hi2⟩
    (fun j e' hj ⟨I0, Iin, Ireg, Ifresh⟩ => by
      let stf := evalBranchRev c.gates.reverse j { active := true, p := pauliZ c.output }
      let mt := stf.active && noX stf.p
      let same := !(xor stf.p.sign (bitDot stf.p.z (x.padZeros c.ancillas).get))
      have hb_j := partialSum_bound c x j
      have hp_j := hpos_eq j (by omega)
      have hv_lt : pos j < Nc c := by unfold Nc; omega
      have hpos1 : stf.active = true → noX stf.p = true →
          !(xor stf.p.sign (bitDot stf.p.z (x.padZeros c.ancillas).get)) = false → 1 ≤ pos j := by
        intro h1 h2 h3
        have hstep_neg : evalBState stf (x.padZeros c.ancillas) = -1 := by
          unfold evalBState evalPauliBasis
          rw [any_eq_not_noX, h1, h2]
          simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
          have hbit : xor stf.p.sign (bitDot stf.p.z (x.padZeros c.ancillas).get) = true := by
            revert h3; cases (stf.p.sign ^^ bitDot stf.p.z (x.padZeros c.ancillas).get) <;> decide
          rw [hbit]; rfl
        have hb_next := partialSum_bound c x (j + 1)
        have hsum_next : partialSum c x (j + 1) = partialSum c x j + evalBState stf (x.padZeros c.ancillas) := by
          unfold partialSum; rw [List.range_succ, List.map_append, List.sum_append]; simp [stf]
        omega
      have hshift_eq : shiftPos mt same (pos j) = pos (j + 1) := by
        have h0 := hpos_eq j (by omega)
        have h1 := shiftPos_evalBState stf (x.padZeros c.ancillas) (pos j) hpos1
        have h2 := hpos_eq (j + 1) (by omega)
        have hsum_next : partialSum c x (j + 1) = partialSum c x j + evalBState stf (x.padZeros c.ancillas) := by
          unfold partialSum; rw [List.range_succ, List.map_append, List.sum_append]; simp [stf]
        dsimp only [mt, same] at h1 ⊢
        omega
      have hv'_lt : shiftPos mt same (pos j) < Nc c := by
        rw [hshift_eq]
        have hb_next := partialSum_bound c x (j + 1)
        have hp_next := hpos_eq (j + 1) (by omega)
        unfold Nc; omega
      have hbound_next : 1 + (j + 1) * Qc c + Nc c ≤ Ac c := by
        have h1 : (j + 1) * Qc c ≤ Vc c * Qc c := Nat.mul_le_mul_right (Qc c) hj
        unfold Ac OUTc XEc; omega
      have hbr := branchStepNG_spec c x j (pos j) hj hv_lt hv'_lt hpos1 e' I0 Iin Ireg
        (fun i hi1 hi2 => Ifresh i hi1 (by omega))
      obtain ⟨hB1, hB2⟩ := hbr
      refine ⟨by rw [hB2 0 (Or.inl (by omega))]; exact I0,
              fun i => by rw [hB2 (Ac c + i.val) (Or.inr (by omega))]; exact Iin i,
              fun i hi => by rw [hB1 i hi, hshift_eq],
              fun i hi1 hi2 => ?_⟩
      rw [hB2 i (Or.inr hi1)]
      exact Ifresh i (by
        have : j * Qc c ≤ (j + 1) * Qc c := Nat.mul_le_mul_right (Qc c) (by omega)
        omega) hi2)
  generalize he2 : runN (Wc c) ((List.range (Vc c)).flatMap (branchStepNG c)) e1 = e2 at hloop ⊢
  obtain ⟨h2_0, _, h2_reg, h2_fresh⟩ := hloop
  -- Stage 3: outGates
  have hvf : pos (Vc c) < Nc c := by
    have hb := partialSum_bound c x (Vc c)
    have hp := hpos_eq (Vc c) (Nat.le_refl _)
    unfold Nc; omega
  have hout := outGates_spec (W := Wc c) (XEc c) (Nc c) (OUTc c) (pos (Vc c))
    (goodPosT (Vc c) (Tc c)) e2 h2_0
    (by unfold OUTc; omega) (by unfold Wc Ac; omega)
    hvf (fun i hi => h2_reg i hi)
    (h2_fresh (OUTc c) (by unfold OUTc XEc; omega) (by unfold Ac; omega))
  rw [hout, goodPosT_iff, hpos_eq (Vc c) (Nat.le_refl _)]
  have hsum_full : partialSum c x (Vc c) = logToffoliSimExp c x := by
    rw [logToffoliSimExp_eq_branches, Vc_eq]; rfl
  rw [show ((Vc c : Int) + partialSum c x (Vc c)) - (Vc c : Int) = logToffoliSimExp c x by
    rw [hsum_full]; omega]
  rfl

/-- **Unconditional correctness** of `compileLogToffoli`. -/
theorem compileLogToffoli_correct {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    evalClassical (compileLogToffoli c) x = true ↔ accepts (runQuantum c x) c.output := by
  rw [compileLogToffoli_eval, logToffoliSimAccept_iff]

/-! ## 5. Polynomial size bounds -/

theorem stepBNG_length_le (M Y S : Nat) (g : QGate M) (j s : Nat) :
    (stepBNG M Y S g j s).length ≤ 60 := by
  cases g with
  | x _ => simp [stepBNG, copyG]
  | cnot _ _ _ => simp [stepBNG, copyG]
  | h _ => simp [stepBNG, copyG, andG]
  | toffoli a b t _ _ =>
    unfold stepBNG
    by_cases hab : a = b
    · simp only [hab, ↓reduceIte]
      split <;> simp [copyG]
    · simp only [hab, ↓reduceIte]
      have hs : s % 4 = 0 ∨ s % 4 = 1 ∨ s % 4 = 2 ∨ s % 4 = 3 := by omega
      rcases hs with h | h | h | h <;>
        simp [h, prepUVW, unprepUVW, prepZQ, unprepZQ, notG, copyG, andG]

theorem backBNG_length_le (M Y S : Nat) (gs : List (QGate M)) :
    ∀ j k, (backBNG M Y S gs j k).length ≤ 60 * gs.length := by
  induction gs with
  | nil => intro _ _; simp [backBNG]
  | cons g rest ih =>
    intro j k
    cases g with
    | x t =>
      simp only [backBNG, List.length_append, List.length_cons]
      have h1 := stepBNG_length_le M Y S (.x t) j 0
      have h2 := ih j k
      omega
    | cnot a b h =>
      simp only [backBNG, List.length_append, List.length_cons]
      have h1 := stepBNG_length_le M Y S (.cnot a b h) j 0
      have h2 := ih j k
      omega
    | h t =>
      simp only [backBNG, List.length_append, List.length_cons]
      have h1 := stepBNG_length_le M Y S (.h t) j 0
      have h2 := ih j k
      omega
    | toffoli a b t ha hb =>
      simp only [backBNG, List.length_append, List.length_cons]
      have h1 := stepBNG_length_le M Y S (.toffoli a b t ha hb) j (k % 4)
      have h2 := ih (j + 1) (k / 4)
      omega

theorem branchStepNG_length_le {n : Nat} (c : QuantumCircuit n) (k : Nat) :
    (branchStepNG c k).length ≤ 60 * c.gates.length + 2 * n + 4 * Mc c + 6 * Nc c + 17 := by
  unfold branchStepNG
  simp only [List.length_append]
  have h1 := backBNG_length_le (n + c.ancillas) (1 + k * Qc c + Nc c)
    (1 + k * Qc c + Nc c + 3 + 3 * Mc c + Tc c) c.gates.reverse 0 k
  rw [List.length_reverse] at h1
  have h1' : (backBNG (Mc c) (1 + k * Qc c + Nc c)
      (1 + k * Qc c + Nc c + 3 + 3 * Mc c + Tc c) c.gates.reverse 0 k).length ≤
      60 * c.gates.length := h1
  have h2 := length_flatMap_le (fun i => andG (1 + k * Qc c + Nc c + 1 + Mc c + c.ancillas + i)
    (Ac c + i) (1 + k * Qc c + Nc c)) (List.range n) 2 (fun _ => by simp [andG])
  have h3 := length_flatMap_le (fun i =>
    notG (1 + k * Qc c + Nc c + 1 + i) ++
    andG (1 + k * Qc c + Nc c + 1 + 2 * Mc c + i) (1 + k * Qc c + Nc c + 1 + i)
      (1 + k * Qc c + Nc c + 1 + 2 * Mc c + i + 1) ++
    notG (1 + k * Qc c + Nc c + 1 + i)) (List.range (Mc c)) 4 (fun _ => by simp [notG, andG])
  have h4 := length_flatMap_le (cellGates (Nc c) (1 + k * Qc c) (Qc c)
    (1 + k * Qc c + Nc c + 3 + 3 * Mc c + Tc c + 7)) (List.range (Nc c)) 6 (fun i => by
      unfold cellGates; simp only [List.length_append]
      split <;> split <;> simp [andG])
  simp only [List.length_range, notG, copyG, andG, List.length_cons, List.length_nil] at h2 h3 h4 ⊢
  omega

theorem compileLogToffoli_gates_le {n : Nat} (c : QuantumCircuit n) :
    (compileLogToffoli c).gates.length ≤
      1 + Vc c * (60 * c.gates.length + 2 * n + 4 * Mc c + 6 * Nc c + 17) + 2 * Nc c := by
  unfold compileLogToffoli
  refine Nat.le_trans (length_filterMap_le _ _) ?_
  unfold compileLogToffoliNG
  simp only [List.length_append]
  have h1 := length_flatMap_le (branchStepNG c) (List.range (Vc c))
    (60 * c.gates.length + 2 * n + 4 * Mc c + 6 * Nc c + 17) (fun k => branchStepNG_length_le c k)
  have h2 : (outGates (XEc c) (Nc c) (OUTc c) (goodPosT (Vc c) (Tc c))).length ≤ 2 * Nc c := by
    unfold outGates
    have := length_flatMap_le (fun i => if goodPosT (Vc c) (Tc c) i then copyG (XEc c + i) (OUTc c) else [])
      (List.range (Nc c)) 2 (fun i => by split <;> simp [copyG])
    simp only [List.length_range] at this; omega
  simp only [List.length_range, notG, List.length_cons, List.length_nil] at h1 ⊢
  omega

theorem toffoliCount_le_length {m : Nat} (gs : List (QGate m)) : toffoliCount gs ≤ gs.length := by
  induction gs with
  | nil => exact Nat.le_refl 0
  | cons g rest ih =>
    cases g <;> simp [toffoliCount] <;> omega

theorem polyBounded_Vc {f : QuantumFamily} (hLog : LogToffoli f) :
    PolyBounded (fun n => Vc (f n)) := by
  obtain ⟨c0, d0, hT⟩ := hLog
  have hpow := PolyBounded.scale (4 ^ d0)
    (SparseHadamardAttack.constPow_log2_poly (4 ^ c0) (f := fun n => n) ⟨1, 1, fun n => by simp⟩)
  refine PolyBounded.mono (fun n => ?_) hpow
  rw [Vc_eq]
  calc 4 ^ Tc (f n)
      ≤ 4 ^ (c0 * Nat.log2 n + d0) := Nat.pow_le_pow_right (by decide) (hT n)
    _ = 4 ^ (c0 * Nat.log2 n) * 4 ^ d0 := Nat.pow_add 4 _ _
    _ = 4 ^ d0 * (4 ^ c0) ^ Nat.log2 n := by rw [Nat.mul_comm, Nat.pow_mul]
    _ ≤ 4 ^ d0 * (4 ^ c0) ^ (Nat.log2 n + 1) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) (Nat.le_succ _))

theorem compileLogToffoli_size_poly (f : QuantumFamily)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hLog : LogToffoli f) :
    PolyBounded (fun n => (compileLogToffoli (f n)).ancillas) ∧
    PolyBounded (fun n => (compileLogToffoli (f n)).gates.length) := by
  have hn : PolyBounded (fun n => n) := ⟨1, 1, fun n => by simp⟩
  have hM : PolyBounded (fun n => Mc (f n)) := PolyBounded.add hn hAnc
  have hT : PolyBounded (fun n => Tc (f n)) :=
    PolyBounded.mono (fun n => toffoliCount_le_length (f n).gates) hGates
  have hV : PolyBounded (fun n => Vc (f n)) := polyBounded_Vc hLog
  have hN : PolyBounded (fun n => Nc (f n)) :=
    PolyBounded.add (PolyBounded.scale 2 hV) (PolyBounded.const 1)
  have hR : PolyBounded (fun n => Rc (f n)) :=
    PolyBounded.add (PolyBounded.add (PolyBounded.scale 3 hM) hT) (PolyBounded.const 14)
  have hQ : PolyBounded (fun n => Qc (f n)) := PolyBounded.add hN hR
  have hA : PolyBounded (fun n => Ac (f n)) :=
    PolyBounded.add (PolyBounded.add (PolyBounded.add (PolyBounded.const 1)
      (PolyBounded.mul hV hQ)) hN) (PolyBounded.const 1)
  refine ⟨hA, ?_⟩
  have hInner : PolyBounded (fun n => 60 * (f n).gates.length + 2 * n + 4 * Mc (f n) + 6 * Nc (f n) + 17) :=
    PolyBounded.add (PolyBounded.add (PolyBounded.add (PolyBounded.add
      (PolyBounded.scale 60 hGates) (PolyBounded.scale 2 hn)) (PolyBounded.scale 4 hM))
      (PolyBounded.scale 6 hN)) (PolyBounded.const 17)
  have hBound : PolyBounded (fun n =>
      1 + Vc (f n) * (60 * (f n).gates.length + 2 * n + 4 * Mc (f n) + 6 * Nc (f n) + 17) + 2 * Nc (f n)) :=
    PolyBounded.add (PolyBounded.add (PolyBounded.const 1) (PolyBounded.mul hV hInner))
      (PolyBounded.scale 2 hN)
  exact PolyBounded.mono (fun n => compileLogToffoli_gates_le (f n)) hBound

end LogToffoliUniform
end PvsBQP
