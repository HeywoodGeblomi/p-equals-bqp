import MaxCDPS

/-!
# StrongRejectWitness: a nontrivial `UniformP` family rejected by `maxCDPS`

`MaxCDPS.lean` proved `not_maxCDPS_rejectImpliesNotUniformP` using `maxRejectWitness`,
whose output wire is an untouched ancilla and whose induced language is empty.
This file replaces that weak witness with `strongRejectWitness`: a `GenFam` that
computes **exact `n`-bit parity** (`x₀ ⊕ x₁ ⊕ ⋯ ⊕ x_{n-1}`) onto output wire `0`
while interleaving cancelling `H²` and `Toffoli²` pairs directly on wire `0` inside
a linear `rawLoop`.

## Why `strongRejectWitness` escapes all 8 components of `maxCDPS`
Every component decider rejects `strongRejectWitness` individually by `rfl`:
1. **Cutwidth** (`cutwidthCDPS`): uses a `rawLoop`, not a `windowedLoop`.
2. **SymSubspace** (`symSubspaceCDPS`): uses a `rawLoop`, not a `symSeq`.
3. **Matchgate** (`matchgateCDPS`): uses a `rawLoop`, not a `matchgateLoop`.
4. **StabRank** (`stabRankCDPS`): uses a `rawLoop`, not a `stabSplitLoop`.
5. **classical-then-Clifford** (`classicalThenCliffordCDPS`): the loop body places
   `H 0` *before* `Toffoli 1 2 0`, so a non-Clifford Toffoli appears after a Hadamard.
6. **const-Hadamard** (`constHadamardCDPS`): the linear loop emits `2(n + 1)`
   Hadamards, which grows with `n`.
7. **const-Toffoli** (`constToffoliCDPS`): the linear loop emits `2(n + 1)`
   Toffolis, which grows with `n`.
8. **H-free** (`hFreeCDPS`): the loop body syntactically contains `H 0`.

## Why `strongRejectWitness.inducedLang` is still in `UniformP` (and nontrivial)
At every iteration, the adjacent pair `H 0; H 0` cancels up to exact dyadic scaling
(`amp ↦ 2 · amp`, `hadamards ↦ hadamards + 2`, preserving `accepts`), and the adjacent
pair `Toffoli 1 2 0; Toffoli 1 2 0` cancels identically (`Toffoli² = I`).
Consequently `strongRejectWitness` has the exact same induced language as the
syntactically H-free parity family `parityCleanFam`, which is certified in `UniformP`
by `hFree_inducedLang_in_uniformP`.

Furthermore, `strongRejectWitness_inducedLang_iff_parity` proves that
`strongRejectWitness.inducedLang x ↔ x.foldl xor false = true`, yielding concrete
members and non-members as well as nontriviality at every input length `n ≥ 1`.
-/

namespace PvsBQP
namespace FalsifierDSL

/-! ## 1. The witness family and its clean H-free counterpart -/

/-- Nontrivial parity-computing `GenFam` with interleaved cancelling `H²` and `Toffoli²`
    pairs directly on the output wire `0`. -/
def strongRejectWitness : GenFam := {
  ancSpec := { coeff := 0, degree := 0, minConst := 3 }
  outputExpr := .const 0
  globalWires := []
  blocks := [
    .rawLoop { coeff := 1, degree := 1, minConst := 0 } [
      .cnot (.loopPlus 3) (.const 0),
      .h (.const 0),
      .h (.const 0),
      .toffoli (.const 1) (.const 2) (.const 0),
      .toffoli (.const 1) (.const 2) (.const 0)
    ]
  ]
}

/-- Clean H-free counterpart: the exact same `n`-bit parity circuit with the cancelling
    `H²` and `Toffoli²` pairs removed. -/
def parityCleanFam : GenFam := {
  ancSpec := { coeff := 0, degree := 0, minConst := 3 }
  outputExpr := .const 0
  globalWires := []
  blocks := [
    .rawLoop { coeff := 1, degree := 1, minConst := 0 } [
      .cnot (.loopPlus 3) (.const 0)
    ]
  ]
}

/-! ## 2. Escape from every component of `maxCDPS` (all by `rfl`) -/

theorem cutwidthCDPS_rejects_strongRejectWitness :
    cutwidthCDPS.decide strongRejectWitness = false := rfl

theorem symSubspaceCDPS_rejects_strongRejectWitness :
    symSubspaceCDPS.decide strongRejectWitness = false := rfl

theorem matchgateCDPS_rejects_strongRejectWitness :
    matchgateCDPS.decide strongRejectWitness = false := rfl

theorem stabRankCDPS_rejects_strongRejectWitness :
    stabRankCDPS.decide strongRejectWitness = false := rfl

theorem classicalThenCliffordCDPS_rejects_strongRejectWitness :
    classicalThenCliffordCDPS.decide strongRejectWitness = false := rfl

theorem constHadamardCDPS_rejects_strongRejectWitness :
    constHadamardCDPS.decide strongRejectWitness = false := rfl

theorem constToffoliCDPS_rejects_strongRejectWitness :
    constToffoliCDPS.decide strongRejectWitness = false := rfl

theorem hFreeCDPS_rejects_strongRejectWitness :
    hFreeCDPS.decide strongRejectWitness = false := rfl

/-- The grand union `maxCDPS` rejects `strongRejectWitness`. -/
theorem maxCDPS_rejects_strongRejectWitness :
    maxCDPS.decide strongRejectWitness = false := rfl

/-- The clean parity family is syntactically H-free. -/
theorem hFreeCDPS_accepts_parityCleanFam :
    hFreeCDPS.decide parityCleanFam = true := rfl

/-! ## 3. Exact dyadic scaling and `H²` / `Toffoli²` cancellation -/

private theorem evalQGates_append' {m : Nat} (a b : List (QGate m)) (st : QState m) :
    evalQGates (a ++ b) st = evalQGates b (evalQGates a st) := by
  simp [evalQGates, List.foldl_append]

/-- Exact dyadic rescaling of a `QState`: multiply amplitudes by `2^k` and add `2*k`
    to `hadamards`. The physical state `amp / (√2)^hadamards` is unchanged. -/
def scalePow2 {m : Nat} (k : Nat) (st : QState m) : QState m where
  amp := fun bs => (2 : Int) ^ k * st.amp bs
  hadamards := st.hadamards + 2 * k

theorem scalePow2_zero {m : Nat} (st : QState m) : scalePow2 0 st = st := by
  cases st
  simp [scalePow2]

theorem scalePow2_add {m : Nat} (k1 k2 : Nat) (st : QState m) :
    scalePow2 k1 (scalePow2 k2 st) = scalePow2 (k1 + k2) st := by
  cases st with
  | mk amp h =>
    simp only [scalePow2, QState.mk.injEq]
    constructor
    · funext bs
      rw [Int.pow_add, Int.mul_assoc]
    · omega

theorem applyQGate_scalePow2 {m : Nat} (g : QGate m) (k : Nat) (st : QState m) :
    applyQGate g (scalePow2 k st) = scalePow2 k (applyQGate g st) := by
  cases g with
  | x t =>
    simp [applyQGate, scalePow2]
  | cnot c t h =>
    simp only [applyQGate, scalePow2, QState.mk.injEq, and_true]
    funext bs
    split <;> rfl
  | toffoli c1 c2 t h1 h2 =>
    simp only [applyQGate, scalePow2, QState.mk.injEq, and_true]
    funext bs
    split <;> rfl
  | h t =>
    simp only [applyQGate, scalePow2, QState.mk.injEq]
    constructor
    · funext bs
      split
      · rw [Int.mul_sub]
      · rw [Int.mul_add]
    · omega

theorem evalQGates_scalePow2 {m : Nat} (gs : List (QGate m)) (k : Nat) (st : QState m) :
    evalQGates gs (scalePow2 k st) = scalePow2 k (evalQGates gs st) := by
  induction gs generalizing st with
  | nil => rfl
  | cons g rest ih =>
    simp only [evalQGates, List.foldl_cons]
    rw [applyQGate_scalePow2]
    exact ih (applyQGate g st)

/-- `H · H` rescales amplitudes by `2` and adds `2` to `hadamards`. -/
theorem applyQGate_h_h {m : Nat} (t : Fin m) (st : QState m) :
    applyQGate (.h t) (applyQGate (.h t) st) = scalePow2 1 st := by
  cases st with
  | mk amp h =>
    simp only [applyQGate, scalePow2, QState.mk.injEq]
    constructor
    · funext bs
      cases hb : bs.get t with
      | true =>
        simp only [Bits.get_set_same, Bits.set_set_same, Bool.false_eq_true, ↓reduceIte,
          Int.pow_one]
        have hset : bs.set t true = bs := by rw [← hb, Bits.set_get]
        rw [hset]
        omega
      | false =>
        simp only [Bits.get_set_same, Bits.set_set_same, Bool.false_eq_true, ↓reduceIte,
          Int.pow_one]
        have hset : bs.set t false = bs := by rw [← hb, Bits.set_get]
        rw [hset]
        omega
    · trivial

theorem bits_flip_flip {m : Nat} (bs : Bits m) (t : Fin m) :
    (bs.flip t).flip t = bs := by
  unfold Bits.flip
  rw [Bits.get_set_same, Bool.not_not, Bits.set_set_same, Bits.set_get]

/-- `Toffoli · Toffoli = I`. -/
theorem applyQGate_toffoli_toffoli {m : Nat} (c1 c2 t : Fin m) (h1 : c1 ≠ t) (h2 : c2 ≠ t)
    (st : QState m) :
    applyQGate (.toffoli c1 c2 t h1 h2) (applyQGate (.toffoli c1 c2 t h1 h2) st) = st := by
  cases st with
  | mk amp h =>
    simp only [applyQGate, QState.mk.injEq, and_true]
    funext bs
    by_cases hc : (bs.get c1 && bs.get c2) = true
    · simp only [hc, ↓reduceIte]
      have hc1 : (bs.flip t).get c1 = bs.get c1 := Bits.get_set_ne bs (Ne.symm h1) _
      have hc2 : (bs.flip t).get c2 = bs.get c2 := Bits.get_set_ne bs (Ne.symm h2) _
      rw [hc1, hc2, hc]
      simp only [↓reduceIte, bits_flip_flip]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]

theorem sumOver_mul_const {m : Nat} (c : Nat) (f : Bits m → Nat) :
    sumOver m (fun bs => c * f bs) = c * sumOver m f := by
  induction m with
  | zero => simp [sumOver]
  | succ m ih =>
    simp only [sumOver]
    rw [ih (fun bs => f (.cons false bs)), ih (fun bs => f (.cons true bs)), ← Nat.mul_add]

theorem natAbs_two_pow_mul_sq (k : Nat) (a : Int) :
    ((2 : Int) ^ k * a).natAbs ^ 2 = 4 ^ k * a.natAbs ^ 2 := by
  rw [Int.natAbs_mul, Int.natAbs_pow]
  have h2 : (2 : Int).natAbs = 2 := rfl
  rw [h2, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm k 2, Nat.pow_mul]

theorem acceptWeight_scalePow2 {m : Nat} (k : Nat) (st : QState m) (out : Fin m) :
    acceptWeight (scalePow2 k st) out = 4 ^ k * acceptWeight st out := by
  unfold acceptWeight scalePow2
  dsimp only
  have hfun : (fun bs : Bits m => if bs.get out then ((2 : Int) ^ k * st.amp bs).natAbs ^ 2 else 0) =
      (fun bs : Bits m => 4 ^ k * (if bs.get out then (st.amp bs).natAbs ^ 2 else 0)) := by
    funext bs
    split
    · exact natAbs_two_pow_mul_sq k (st.amp bs)
    · simp
  rw [hfun, sumOver_mul_const]

theorem pow_two_add_two_mul (h k : Nat) : 2 ^ (h + 2 * k) = 4 ^ k * 2 ^ h := by
  rw [Nat.pow_add, Nat.pow_mul]
  have h4 : (2 : Nat) ^ 2 = 4 := rfl
  rw [h4, Nat.mul_comm]

/-- `scalePow2` preserves `accepts` identically. -/
theorem accepts_scalePow2 {m : Nat} (k : Nat) (st : QState m) (out : Fin m) :
    accepts (scalePow2 k st) out ↔ accepts st out := by
  unfold accepts
  rw [acceptWeight_scalePow2]
  change 3 * (4 ^ k * acceptWeight st out) ≥ 2 * 2 ^ (st.hadamards + 2 * k) ↔
    3 * acceptWeight st out ≥ 2 * 2 ^ st.hadamards
  rw [pow_two_add_two_mul]
  have hpos : 0 < 4 ^ k := Nat.pow_pos (by decide : 0 < 4)
  have h1 : 3 * (4 ^ k * acceptWeight st out) = 4 ^ k * (3 * acceptWeight st out) := by
    rw [← Nat.mul_assoc, Nat.mul_comm 3 (4 ^ k), Nat.mul_assoc]
  have h2 : 2 * (4 ^ k * 2 ^ st.hadamards) = 4 ^ k * (2 * 2 ^ st.hadamards) := by
    rw [← Nat.mul_assoc, Nat.mul_comm 2 (4 ^ k), Nat.mul_assoc]
  rw [h1, h2]
  exact ⟨fun h => Nat.le_of_mul_le_mul_left h hpos,
         fun h => Nat.mul_le_mul_left (4 ^ k) h⟩

/-! ## 4. Semantic equivalence between `strongRejectWitness` and `parityCleanFam` -/

private def strongBody : List RawGateGen := [
  .cnot (.loopPlus 3) (.const 0),
  .h (.const 0),
  .h (.const 0),
  .toffoli (.const 1) (.const 2) (.const 0),
  .toffoli (.const 1) (.const 2) (.const 0)
]

private def cleanBody : List RawGateGen := [
  .cnot (.loopPlus 3) (.const 0)
]

private theorem strongBody_emit_eval {m : Nat} (hm : 3 ≤ m) (i : Nat) (st : QState m) :
    evalQGates (strongBody.flatMap (RawGateGen.emit (m := m) i)) st =
      scalePow2 1 (evalQGates (cleanBody.flatMap (RawGateGen.emit (m := m) i)) st) := by
  have h0 : 0 < m := by omega
  have h1 : 1 < m := by omega
  have h2 : 2 < m := by omega
  have hfw0 : finWire m 0 = some ⟨0, h0⟩ := by simp [finWire, h0]
  have hfw1 : finWire m 1 = some ⟨1, h1⟩ := by simp [finWire, h1]
  have hfw2 : finWire m 2 = some ⟨2, h2⟩ := by simp [finWire, h2]
  have hne10 : (⟨1, h1⟩ : Fin m) ≠ ⟨0, h0⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hne20 : (⟨2, h2⟩ : Fin m) ≠ ⟨0, h0⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  simp only [strongBody, cleanBody, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [evalQGates_append']
  simp [RawGateGen.emit, WireExpr.eval, hfw0, hfw1, hfw2, hne10, hne20, evalQGates,
    applyQGate_h_h, applyQGate_toffoli_toffoli]

private theorem strongLoop_eval {m : Nat} (hm : 3 ≤ m) (is : List Nat) (st : QState m) :
    evalQGates (is.flatMap fun i => strongBody.flatMap (RawGateGen.emit (m := m) i)) st =
      scalePow2 is.length
        (evalQGates (is.flatMap fun i => cleanBody.flatMap (RawGateGen.emit (m := m) i)) st) := by
  induction is generalizing st with
  | nil => simp [evalQGates, scalePow2_zero]
  | cons i rest ih =>
    simp only [List.flatMap_cons, List.length_cons]
    rw [evalQGates_append', evalQGates_append', strongBody_emit_eval hm, ih,
      evalQGates_scalePow2, scalePow2_add]

theorem strongRejectWitness_anc (n : Nat) : strongRejectWitness.actualAncillas n = 3 := by
  simp [GenFam.actualAncillas, strongRejectWitness, PolySpec.eval]

theorem parityCleanFam_anc (n : Nat) : parityCleanFam.actualAncillas n = 3 := by
  simp [GenFam.actualAncillas, parityCleanFam, PolySpec.eval]

theorem strongRejectWitness_output (n : Nat) :
    (strongRejectWitness.eval n).output.val = 0 := by
  show (if h : strongRejectWitness.outputExpr.eval (n + strongRejectWitness.actualAncillas n) 0 <
      n + strongRejectWitness.actualAncillas n then
      strongRejectWitness.outputExpr.eval (n + strongRejectWitness.actualAncillas n) 0 else 0) = 0
  split <;> rfl

theorem parityCleanFam_output (n : Nat) :
    (parityCleanFam.eval n).output.val = 0 := by
  show (if h : parityCleanFam.outputExpr.eval (n + parityCleanFam.actualAncillas n) 0 <
      n + parityCleanFam.actualAncillas n then
      parityCleanFam.outputExpr.eval (n + parityCleanFam.actualAncillas n) 0 else 0) = 0
  split <;> rfl

theorem strongRejectWitness_runQuantum (n : Nat) (x : Bits n) :
    runQuantum (strongRejectWitness.eval n) x =
      scalePow2 (n + 1) (runQuantum (parityCleanFam.eval n) x) := by
  have hm : 3 ≤ n + strongRejectWitness.actualAncillas n := by
    rw [strongRejectWitness_anc]; omega
  have hgs : (strongRejectWitness.eval n).gates =
      ((List.range (n + 1)).flatMap fun i =>
        strongBody.flatMap (RawGateGen.emit (m := n + strongRejectWitness.actualAncillas n) i)) := by
    simp [GenFam.eval, strongRejectWitness, GenBlock.emit, PolySpec.eval, strongBody]
  have hgc : (parityCleanFam.eval n).gates =
      ((List.range (n + 1)).flatMap fun i =>
        cleanBody.flatMap (RawGateGen.emit (m := n + parityCleanFam.actualAncillas n) i)) := by
    simp [GenFam.eval, parityCleanFam, GenBlock.emit, PolySpec.eval, cleanBody]
  show evalQGates (strongRejectWitness.eval n).gates
      (basisState (x.padZeros (strongRejectWitness.actualAncillas n))) =
    scalePow2 (n + 1) (evalQGates (parityCleanFam.eval n).gates
      (basisState (x.padZeros (parityCleanFam.actualAncillas n))))
  rw [hgs, hgc]
  have h := strongLoop_eval hm (List.range (n + 1))
    (basisState (x.padZeros (strongRejectWitness.actualAncillas n)))
  rw [List.length_range] at h
  exact h

/-- `strongRejectWitness` and `parityCleanFam` induce the exact same language. -/
theorem strongRejectWitness_inducedLang_iff_clean (x : List Bool) :
    strongRejectWitness.inducedLang x ↔ parityCleanFam.inducedLang x := by
  change accepts (runQuantum (strongRejectWitness.eval x.length) (Bits.ofList x))
      (strongRejectWitness.eval x.length).output ↔
    accepts (runQuantum (parityCleanFam.eval x.length) (Bits.ofList x))
      (parityCleanFam.eval x.length).output
  have hout : (strongRejectWitness.eval x.length).output =
      (parityCleanFam.eval x.length).output := by
    apply Fin.ext
    rw [strongRejectWitness_output, parityCleanFam_output]
  rw [hout, strongRejectWitness_runQuantum]
  exact accepts_scalePow2 (x.length + 1)
    (runQuantum (parityCleanFam.eval x.length) (Bits.ofList x))
    (parityCleanFam.eval x.length).output

/-- **PROVED:** `strongRejectWitness.inducedLang` is in `UniformP`, resting on
    `hFree_inducedLang_in_uniformP` applied to `parityCleanFam`. -/
theorem strongRejectWitness_in_uniformP : UniformP strongRejectWitness.inducedLang := by
  apply uniformP_of_iff
    (hFree_inducedLang_in_uniformP parityCleanFam hFreeCDPS_accepts_parityCleanFam)
  intro x
  exact (strongRejectWitness_inducedLang_iff_clean x).symm

/-! ## 5. Exact parity characterization and nontriviality -/

private theorem applyQGate_cnot_basis {m : Nat} (c t : Fin m) (h : c ≠ t) (bs : Bits m) :
    applyQGate (.cnot c t h) (basisState bs) =
      basisState (if bs.get c then bs.flip t else bs) := by
  simp only [applyQGate, basisState, QState.mk.injEq, and_true]
  funext s
  by_cases hsc : s.get c = true
  · simp only [hsc, ↓reduceIte]
    by_cases hfl : s.flip t = bs
    · subst hfl
      have hbc : (s.flip t).get c = true := by
        unfold Bits.flip
        rw [Bits.get_set_ne s (Ne.symm h), hsc]
      simp [hbc, bits_flip_flip]
    · by_cases hbc : bs.get c = true
      · simp only [hbc, ↓reduceIte]
        have hne : s ≠ bs.flip t := by
          intro heq; apply hfl; rw [heq, bits_flip_flip]
        simp [hfl, hne]
      · simp only [hbc, Bool.false_eq_true, ↓reduceIte]
        have hne : s ≠ bs := by
          intro heq; subst heq; exact hbc hsc
        simp [hfl, hne]
  · simp only [hsc, Bool.false_eq_true, ↓reduceIte]
    by_cases heq : s = bs
    · subst heq
      simp [hsc]
    · by_cases hbc : bs.get c = true
      · simp only [hbc, ↓reduceIte]
        have hne : s ≠ bs.flip t := by
          intro hsf
          have : s.get c = (bs.flip t).get c := congrArg (fun b => b.get c) hsf
          unfold Bits.flip at this
          rw [Bits.get_set_ne bs (Ne.symm h), hbc] at this
          exact hsc this
        simp [heq, hne]
      · simp [hbc, heq]

private theorem sumOver_ite_eq {m : Nat} (s : Bits m) (v : Nat) :
    sumOver m (fun bs => if bs = s then v else 0) = v := by
  induction m with
  | zero =>
    cases s
    simp [sumOver]
  | succ m ih =>
    cases s with
    | cons b rest =>
      cases b
      · simp only [sumOver]
        have hfalse : (fun bs : Bits m => if Bits.cons false bs = Bits.cons false rest then v else 0) =
            (fun bs : Bits m => if bs = rest then v else 0) := by
          funext bs; simp
        have htrue : (fun bs : Bits m => if Bits.cons true bs = Bits.cons false rest then v else 0) =
            (fun _ => 0) := by
          funext bs; simp
        rw [hfalse, htrue, ih rest, sumOver_zero, Nat.add_zero]
      · simp only [sumOver]
        have hfalse : (fun bs : Bits m => if Bits.cons false bs = Bits.cons true rest then v else 0) =
            (fun _ => 0) := by
          funext bs; simp
        have htrue : (fun bs : Bits m => if Bits.cons true bs = Bits.cons true rest then v else 0) =
            (fun bs : Bits m => if bs = rest then v else 0) := by
          funext bs; simp
        rw [hfalse, htrue, sumOver_zero, ih rest, Nat.zero_add]

private theorem accepts_basisState_iff {m : Nat} (bs : Bits m) (out : Fin m) :
    accepts (basisState bs) out ↔ bs.get out = true := by
  unfold accepts acceptWeight basisState
  dsimp only
  have hfun : (fun s : Bits m => if s.get out then ((if s = bs then (1 : Int) else 0)).natAbs ^ 2 else 0) =
      (fun s : Bits m => if s = bs then (if bs.get out then 1 else 0) else 0) := by
    funext s
    by_cases heq : s = bs
    · subst heq; cases s.get out <;> simp
    · simp [heq]
  rw [hfun, sumOver_ite_eq]
  cases bs.get out <;> simp

private theorem bits_get_padZeros_shift {n k : Nat} (x : Bits n) (i : Nat) (hi : i < n) :
    (x.padZeros k).get ⟨k + i, by omega⟩ = x.get ⟨i, hi⟩ := by
  induction k with
  | zero =>
    simp only [Bits.padZeros, Nat.zero_add]
  | succ k ih =>
    simp only [Bits.padZeros, Nat.succ_add]
    exact ih

private theorem bits_ofList_get (x : List Bool) (i : Nat) (hi : i < x.length) :
    (Bits.ofList x).get ⟨i, hi⟩ = x[i] := by
  induction x generalizing i with
  | nil => simp at hi
  | cons b rest ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [Bits.ofList, Bits.get, List.getElem_cons_succ]
      exact ih i (Nat.lt_of_succ_lt_succ hi)

private theorem parityClean_step {m : Nat} (hm : 3 ≤ m) (i : Nat) (bs : Bits m) :
    evalQGates (cleanBody.flatMap (RawGateGen.emit (m := m) i)) (basisState bs) =
      if hi : i + 3 < m then
        basisState (if bs.get ⟨i + 3, hi⟩ then bs.flip ⟨0, by omega⟩ else bs)
      else
        basisState bs := by
  have h0 : 0 < m := by omega
  have hfw0 : finWire m 0 = some ⟨0, h0⟩ := by simp [finWire, h0]
  simp only [cleanBody, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    RawGateGen.emit, WireExpr.eval]
  by_cases hi : i + 3 < m
  · have hfwi : finWire m (i + 3) = some ⟨i + 3, hi⟩ := by simp [finWire, hi]
    have hne : (⟨i + 3, hi⟩ : Fin m) ≠ ⟨0, h0⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    simp only [hfwi, hfw0, hi, ↓reduceDIte, evalQGates]
    exact applyQGate_cnot_basis ⟨i + 3, hi⟩ ⟨0, h0⟩ hne bs
  · have hfwi : finWire m (i + 3) = none := by simp [finWire, hi]
    simp [hfwi, hi, evalQGates]

private theorem parityClean_prefix {m : Nat} (hm : 3 ≤ m) (k : Nat) (hk : k + 3 ≤ m)
    (bs : Bits m) :
    ∃ bs' : Bits m,
      evalQGates ((List.range k).flatMap fun i =>
        cleanBody.flatMap (RawGateGen.emit (m := m) i)) (basisState bs) = basisState bs' ∧
      (∀ j : Fin m, j.val ≠ 0 → bs'.get j = bs.get j) ∧
      bs'.get ⟨0, by omega⟩ =
        (List.range k).foldl (fun acc i =>
          if hi : i + 3 < m then xor acc (bs.get ⟨i + 3, hi⟩) else acc)
          (bs.get ⟨0, by omega⟩) := by
  induction k with
  | zero =>
    exact ⟨bs, rfl, fun _ _ => rfl, rfl⟩
  | succ k ih =>
    obtain ⟨bs1, heval1, hother1, hzero1⟩ := ih (by omega)
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
      evalQGates_append', heval1, parityClean_step hm]
    have hklt : k + 3 < m := by omega
    simp only [hklt, ↓reduceDIte]
    set bs2 := if bs1.get ⟨k + 3, hklt⟩ then bs1.flip ⟨0, by omega⟩ else bs1
    refine ⟨bs2, rfl, ?_, ?_⟩
    · intro j hj
      show (if bs1.get ⟨k + 3, hklt⟩ then bs1.flip ⟨0, by omega⟩ else bs1).get j = bs.get j
      split
      · have hne : (⟨0, by omega⟩ : Fin m) ≠ j := by
          intro h; apply hj; rw [← h]
        unfold Bits.flip
        rw [Bits.get_set_ne bs1 hne, hother1 j hj]
      · exact hother1 j hj
    · rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp only [hklt, ↓reduceDIte]
      have hk3 : bs1.get ⟨k + 3, hklt⟩ = bs.get ⟨k + 3, hklt⟩ :=
        hother1 ⟨k + 3, hklt⟩ (by dsimp; omega)
      rw [← hzero1]
      show (if bs1.get ⟨k + 3, hklt⟩ then bs1.flip ⟨0, by omega⟩ else bs1).get ⟨0, by omega⟩ =
        xor (bs1.get ⟨0, by omega⟩) (bs.get ⟨k + 3, hklt⟩)
      rw [hk3]
      cases bs.get ⟨k + 3, hklt⟩
      · simp
      · simp [Bits.flip, Bits.get_set_same]

private theorem foldl_range_eq_foldl_list (x : List Bool) (init : Bool) :
    (List.range x.length).foldl
      (fun acc i => if hi : i < x.length then xor acc x[i] else acc) init =
      x.foldl xor init := by
  induction x generalizing init with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.length_cons, List.foldl_cons]
    rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
    simp only [Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero]
    have hstep : (fun acc i => if hi : i + 1 < rest.length + 1 then xor acc (b :: rest)[i + 1] else acc) =
        (fun acc i => if hi : i < rest.length then xor acc rest[i] else acc) := by
      funext acc i
      by_cases hi : i < rest.length
      · have h1 : i + 1 < rest.length + 1 := by omega
        simp [hi, h1]
      · have h1 : ¬ (i + 1 < rest.length + 1) := by omega
        simp [hi, h1]
    rw [hstep]
    exact ih (xor init b)

private theorem parityClean_eval_aux (x : List Bool) (a : Nat) (ha : a = 3)
    (out : Fin (x.length + a)) (hout : out.val = 0) :
    accepts
      (evalQGates
        ((List.range (x.length + 1)).flatMap fun i =>
          cleanBody.flatMap (RawGateGen.emit (m := x.length + a) i))
        (basisState ((Bits.ofList x).padZeros a)))
      out ↔ x.foldl xor false = true := by
  subst ha
  have hm : 3 ≤ x.length + 3 := by omega
  rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, evalQGates_append']
  obtain ⟨bs', heval, _, hzero⟩ :=
    parityClean_prefix hm x.length (Nat.le_refl _) ((Bits.ofList x).padZeros 3)
  rw [heval, parityClean_step hm]
  have hnotlt : ¬ (x.length + 3 < x.length + 3) := Nat.lt_irrefl _
  simp only [hnotlt, ↓reduceDIte]
  rw [accepts_basisState_iff]
  have hout0 : out = ⟨0, by omega⟩ := Fin.ext hout
  rw [hout0, hzero]
  have hinit : ((Bits.ofList x).padZeros 3).get ⟨0, by omega⟩ = false := rfl
  rw [hinit]
  have hfn : (fun acc i => if hi : i + 3 < x.length + 3 then
        xor acc (((Bits.ofList x).padZeros 3).get ⟨i + 3, hi⟩) else acc) =
      (fun acc i => if hi : i < x.length then xor acc x[i] else acc) := by
    funext acc i
    by_cases hi : i < x.length
    · have hi3 : i + 3 < x.length + 3 := by omega
      simp only [hi, hi3, ↓reduceDIte]
      have hidx : (⟨i + 3, hi3⟩ : Fin (x.length + 3)) = ⟨3 + i, by omega⟩ := by
        apply Fin.ext; dsimp; omega
      rw [hidx, bits_get_padZeros_shift (Bits.ofList x) i hi, bits_ofList_get x i hi]
    · have hi3 : ¬ (i + 3 < x.length + 3) := by omega
      simp [hi, hi3]
  rw [hfn, foldl_range_eq_foldl_list]

/-- **PROVED:** `parityCleanFam` computes exact `n`-bit parity. -/
theorem parityCleanFam_inducedLang_iff_parity (x : List Bool) :
    parityCleanFam.inducedLang x ↔ x.foldl xor false = true := by
  have h := parityClean_eval_aux x (parityCleanFam.actualAncillas x.length)
    (parityCleanFam_anc x.length) (parityCleanFam.eval x.length).output
    (parityCleanFam_output x.length)
  have heq : (parityCleanFam.eval x.length).gates =
      ((List.range (x.length + 1)).flatMap fun i =>
        cleanBody.flatMap
          (RawGateGen.emit (m := x.length + parityCleanFam.actualAncillas x.length) i)) := by
    simp [GenFam.eval, parityCleanFam, GenBlock.emit, PolySpec.eval, cleanBody]
  show accepts (evalQGates (parityCleanFam.eval x.length).gates
      (basisState ((Bits.ofList x).padZeros (parityCleanFam.actualAncillas x.length))))
      (parityCleanFam.eval x.length).output ↔ x.foldl xor false = true
  rw [heq]
  exact h

/-- **PROVED:** `strongRejectWitness` computes exact `n`-bit parity. -/
theorem strongRejectWitness_inducedLang_iff_parity (x : List Bool) :
    strongRejectWitness.inducedLang x ↔ x.foldl xor false = true :=
  (strongRejectWitness_inducedLang_iff_clean x).trans
    (parityCleanFam_inducedLang_iff_parity x)

/-! ### Concrete nontriviality witnesses -/

theorem strongRejectWitness_accepts_true :
    strongRejectWitness.inducedLang [true] :=
  (strongRejectWitness_inducedLang_iff_parity [true]).mpr rfl

theorem strongRejectWitness_accepts_100 :
    strongRejectWitness.inducedLang [true, false, false] :=
  (strongRejectWitness_inducedLang_iff_parity [true, false, false]).mpr rfl

theorem strongRejectWitness_rejects_nil :
    ¬ strongRejectWitness.inducedLang [] := by
  rw [strongRejectWitness_inducedLang_iff_parity]
  decide

theorem strongRejectWitness_rejects_false :
    ¬ strongRejectWitness.inducedLang [false] := by
  rw [strongRejectWitness_inducedLang_iff_parity]
  decide

theorem strongRejectWitness_rejects_11 :
    ¬ strongRejectWitness.inducedLang [true, true] := by
  rw [strongRejectWitness_inducedLang_iff_parity]
  decide

private theorem foldl_xor_replicate_false (k : Nat) (init : Bool) :
    (List.replicate k false).foldl xor init = init := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.foldl_cons, Bool.xor_false]
    exact ih

/-- At every positive input length `n`, `strongRejectWitness.inducedLang` contains at least
    one string of length `n` and omits at least one string of length `n`. -/
theorem strongRejectWitness_nontrivial_at_length (n : Nat) (hn : 0 < n) :
    ∃ x y : List Bool, x.length = n ∧ y.length = n ∧
      strongRejectWitness.inducedLang x ∧ ¬ strongRejectWitness.inducedLang y := by
  refine ⟨true :: List.replicate (n - 1) false, List.replicate n false, ?_, ?_, ?_, ?_⟩
  · simp; omega
  · simp
  · rw [strongRejectWitness_inducedLang_iff_parity]
    simp only [List.foldl_cons, Bool.false_xor]
    exact foldl_xor_replicate_false (n - 1) true
  · rw [strongRejectWitness_inducedLang_iff_parity, foldl_xor_replicate_false]
    decide

/-- The induced language of `strongRejectWitness` is neither empty nor total. -/
theorem strongRejectWitness_nontrivial :
    (∃ x, strongRejectWitness.inducedLang x) ∧ (∃ y, ¬ strongRejectWitness.inducedLang y) :=
  ⟨⟨[true], strongRejectWitness_accepts_true⟩, ⟨[false], strongRejectWitness_rejects_false⟩⟩

/-! ## 6. Strong refutation of `RejectImpliesNotUniformP maxCDPS` -/

/-- **PROVED:** for the grand union `maxCDPS`, the forbidden inference
    "reject ⇒ not in `UniformP`" is false — witnessed by a *nontrivial* `UniformP`
    family computing exact `n`-bit parity that escapes all 8 components. -/
theorem not_maxCDPS_rejectImpliesNotUniformP_strong :
    ¬ RejectImpliesNotUniformP maxCDPS := by
  intro h
  exact h strongRejectWitness maxCDPS_rejects_strongRejectWitness
    strongRejectWitness_in_uniformP

#print axioms maxCDPS_rejects_strongRejectWitness
#print axioms strongRejectWitness_in_uniformP
#print axioms strongRejectWitness_inducedLang_iff_parity
#print axioms strongRejectWitness_nontrivial_at_length
#print axioms strongRejectWitness_nontrivial
#print axioms not_maxCDPS_rejectImpliesNotUniformP_strong

end FalsifierDSL
end PvsBQP
