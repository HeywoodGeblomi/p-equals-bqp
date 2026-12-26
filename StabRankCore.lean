import TableauToffoliCore
import LogToffoliSimulation

/-!
# Exact Stabilizer-Rank / Sum-of-Cliffords Decomposition of `k` Toffolis (`StabRankCore`)

This module formalizes an **exact, integer-amplitude stabilizer-rank decomposition** of
arbitrary quantum circuits over `{X, CNOT, Toffoli, H}`:

1. **Exact 2-term Toffoli-projector identity (zero scaling blowup):**
   `applyQGate (.toffoli a b t ha hb) st = addQState (projZ a false st) (applyQGate (.cnot b t hb) (projZ a true st))`.
2. **Exact Pauli-observable conjugation through Z-projectors & pairwise overlap formula:**
   - `2 * pauliExp p (projZ a val st).amp = if p.x a then 0 else pauliExp p st.amp + sgn val * pauliExp (mulPauliZ a p) st.amp`.
   - Exact general acceptance weight of any sum of quantum states via pairwise inner products
     `acceptWeight_sumQStates`, and exact zero-cross-term direct sum
     `acceptWeight_sumQStates_of_disjoint` for Z-orthogonal branches.
3. **Adaptive stabilizer-rank decomposition (`stabRankDecomp`):**
   Tracks live Z-eigenvalue knowledge `zKnown : Fin m → Option Bool` across Clifford gates
   and Z-projections:
   - Exact state-sum preservation (`stabRankDecomp_eval_sum`) for every circuit and input `x`.
   - Every branch is Toffoli-free (`stabRankDecomp_toffoliFree`).
   - Exact `≤ 2^k` stabilizer-rank bound (`stabRankDecomp_length_le`), strictly beating the
     `4^k` Pauli-branching bound for every `k ≥ 1` (`two_pow_lt_four_pow`).
   - Adaptive zero-split collapse (`stabRankDecomp_zeroSplit_of_zKnown`): once a control wire
     is constrained in a branch, subsequent Toffolis on that wire split with factor 1.
4. **Exact Z-orthogonal control-wire splitting (`condBranch`, `condBranches`, `splitWires`):**
   Splits a circuit on safe Z-orthogonal control wires into `2^s` pure Clifford circuits
   whose acceptance weights add with zero cross-terms and whose exact BQP decision is computed
   by summing `2^s` Gottesman–Knill Heisenberg Pauli expectations (`stabSplitSimExp`).
-/

namespace PvsBQP
namespace StabRankCore

open PvsBQP.CliffordUniform
open PvsBQP.SparseHadamardAttack
open PvsBQP.TableauToffoliCore

/-! ## 1. Exact State Sums, Z-Basis Projectors & 2-Term Toffoli Identity -/

/-- The zero `QState` with a given Hadamard exponent. -/
def zeroQState {m : Nat} (h : Nat) : QState m where
  amp := fun _ => 0
  hadamards := h

/-- Pointwise sum of two `QState`s (sharing the left state's Hadamard exponent). -/
def addQState {m : Nat} (s1 s2 : QState m) : QState m where
  amp := fun bs => s1.amp bs + s2.amp bs
  hadamards := s1.hadamards

/-- Sum of a list of `QState`s with common Hadamard exponent `h`. -/
def sumQStates {m : Nat} (h : Nat) (sts : List (QState m)) : QState m :=
  sts.foldr addQState (zeroQState h)

/-- Exact Z-basis projector `P_{a = val}` on wire `a`, preserving `hadamards`. -/
def projZ {m : Nat} (a : Fin m) (val : Bool) (st : QState m) : QState m where
  amp := fun bs => if bs.get a = val then st.amp bs else 0
  hadamards := st.hadamards

/-- Hadamard increment of a single gate (1 for `H`, 0 otherwise). -/
def gateHInc {m : Nat} : QGate m → Nat
  | .h _ => 1
  | _ => 0

theorem QState.ext {m : Nat} {s1 s2 : QState m}
    (hamp : ∀ bs, s1.amp bs = s2.amp bs) (hh : s1.hadamards = s2.hadamards) : s1 = s2 := by
  cases s1; cases s2
  simp only at hamp hh
  subst hh
  congr 1
  funext bs
  exact hamp bs

theorem addQState_amp {m : Nat} (s1 s2 : QState m) (bs : Bits m) :
    (addQState s1 s2).amp bs = s1.amp bs + s2.amp bs := rfl

theorem addQState_hadamards {m : Nat} (s1 s2 : QState m) :
    (addQState s1 s2).hadamards = s1.hadamards := rfl

theorem addQState_zero_right {m : Nat} (s : QState m) (h : Nat) :
    addQState s (zeroQState h) = s := by
  apply QState.ext
  · intro bs; simp [addQState, zeroQState]
  · rfl

theorem addQState_zero_left {m : Nat} (s : QState m) :
    addQState (zeroQState s.hadamards) s = s := by
  apply QState.ext
  · intro bs; simp [addQState, zeroQState]
  · rfl

theorem sumQStates_nil {m : Nat} (h : Nat) :
    sumQStates (m := m) h [] = zeroQState h := rfl

theorem sumQStates_cons {m : Nat} (h : Nat) (s : QState m) (sts : List (QState m)) :
    sumQStates h (s :: sts) = addQState s (sumQStates h sts) := rfl

theorem sumQStates_amp {m : Nat} (h : Nat) (sts : List (QState m)) (bs : Bits m) :
    (sumQStates h sts).amp bs = (sts.map (fun s => s.amp bs)).sum := by
  induction sts with
  | nil => rfl
  | cons s rest ih =>
    simp only [sumQStates_cons, addQState_amp, List.map_cons, List.sum_cons, ih]

theorem sumQStates_hadamards {m : Nat} (h : Nat) (sts : List (QState m))
    (hh : ∀ s ∈ sts, s.hadamards = h) :
    (sumQStates h sts).hadamards = h := by
  cases sts with
  | nil => rfl
  | cons s rest =>
    simp only [sumQStates_cons, addQState_hadamards]
    exact hh s (List.Mem.head _)

theorem sumQStates_append {m : Nat} (h : Nat) (l1 l2 : List (QState m))
    (h2 : ∀ s ∈ l2, s.hadamards = h) :
    sumQStates h (l1 ++ l2) = addQState (sumQStates h l1) (sumQStates h l2) := by
  apply QState.ext
  · intro bs
    rw [sumQStates_amp, addQState_amp, sumQStates_amp, sumQStates_amp, List.map_append, List.sum_append]
  · cases l1 with
    | nil =>
      simp only [List.nil_append, sumQStates_nil, addQState_hadamards]
      exact sumQStates_hadamards h l2 h2
    | cons s rest =>
      simp only [List.cons_append, sumQStates_cons, addQState_hadamards]

theorem applyQGate_hadamards {m : Nat} (g : QGate m) (st : QState m) :
    (applyQGate g st).hadamards = st.hadamards + gateHInc g := by
  cases g <;> rfl

theorem evalQGates_hadamards {m : Nat} (gs : List (QGate m)) (st : QState m) :
    (evalQGates gs st).hadamards = st.hadamards + hCount gs := by
  induction gs generalizing st with
  | nil => simp [evalQGates, hCount]
  | cons g rest ih =>
    simp only [evalQGates, List.foldl_cons] at ih ⊢
    rw [ih (applyQGate g st), applyQGate_hadamards]
    cases g <;> simp [hCount, gateHInc] <;> omega

theorem applyQGate_zero {m : Nat} (g : QGate m) (h : Nat) :
    applyQGate g (zeroQState h) = zeroQState (h + gateHInc g) := by
  apply QState.ext
  · intro bs
    cases g <;> simp [applyQGate, zeroQState]
  · exact applyQGate_hadamards g (zeroQState h)

theorem applyQGate_add {m : Nat} (g : QGate m) (s1 s2 : QState m) :
    applyQGate g (addQState s1 s2) = addQState (applyQGate g s1) (applyQGate g s2) := by
  apply QState.ext
  · intro bs
    cases g with
    | x t => rfl
    | cnot c t h =>
      simp only [applyQGate, addQState]
      split <;> rfl
    | toffoli c1 c2 t h1 h2 =>
      simp only [applyQGate, addQState]
      split <;> rfl
    | h t =>
      simp only [applyQGate, addQState]
      split <;> omega
  · cases g <;> rfl

theorem evalQGates_zero {m : Nat} (gs : List (QGate m)) (h : Nat) :
    evalQGates gs (zeroQState h) = zeroQState (h + hCount gs) := by
  induction gs generalizing h with
  | nil => simp [evalQGates, hCount]
  | cons g rest ih =>
    show evalQGates rest (applyQGate g (zeroQState h)) = zeroQState (h + hCount (g :: rest))
    rw [applyQGate_zero, ih]
    congr 1
    cases g <;> simp [hCount, gateHInc] <;> omega

theorem evalQGates_add {m : Nat} (gs : List (QGate m)) (s1 s2 : QState m) :
    evalQGates gs (addQState s1 s2) = addQState (evalQGates gs s1) (evalQGates gs s2) := by
  induction gs generalizing s1 s2 with
  | nil => rfl
  | cons g rest ih =>
    show evalQGates rest (applyQGate g (addQState s1 s2)) =
      addQState (evalQGates rest (applyQGate g s1)) (evalQGates rest (applyQGate g s2))
    rw [applyQGate_add, ih]

theorem evalQGates_sumQStates {m : Nat} (gs : List (QGate m)) (h : Nat) (sts : List (QState m)) :
    evalQGates gs (sumQStates h sts) =
      sumQStates (h + hCount gs) (sts.map (evalQGates gs)) := by
  induction sts with
  | nil => exact evalQGates_zero gs h
  | cons s rest ih =>
    simp only [sumQStates_cons, List.map_cons]
    rw [evalQGates_add, ih]

/-- **EXACT 2-TERM STABILIZER-PROJECTOR DECOMPOSITION OF TOFFOLI (ZERO SCALING BLOWUP).**
    `Toffoli(a, b, t) |ψ⟩ = P_{a=0} |ψ⟩ + CNOT(b, t) · P_{a=1} |ψ⟩`. -/
theorem applyQGate_toffoli_eq_add_projZ {m : Nat} (a b t : Fin m)
    (ha : a ≠ t) (hb : b ≠ t) (st : QState m) :
    applyQGate (.toffoli a b t ha hb) st =
      addQState (projZ a false st) (applyQGate (.cnot b t hb) (projZ a true st)) := by
  apply QState.ext
  · intro bs
    simp only [applyQGate, addQState, projZ]
    have hflip : (bs.flip t).get a = bs.get a := Bits.get_flip_ne bs ha.symm
    cases haVal : bs.get a with
    | false =>
      cases hbVal : bs.get b <;> simp [hflip, haVal]
    | true =>
      cases hbVal : bs.get b <;> simp [hflip, haVal]
  · rfl

theorem projZ_idempotent {m : Nat} (a : Fin m) (val : Bool) (st : QState m) :
    projZ a val (projZ a val st) = projZ a val st := by
  apply QState.ext
  · intro bs
    simp only [projZ]
    split <;> simp_all
  · rfl

theorem projZ_disjoint {m : Nat} (a : Fin m) {v1 v2 : Bool} (hne : v1 ≠ v2) (st : QState m) :
    projZ a v1 (projZ a v2 st) = zeroQState st.hadamards := by
  apply QState.ext
  · intro bs
    simp only [projZ, zeroQState]
    cases h : bs.get a <;> cases v1 <;> cases v2 <;> simp_all
  · rfl

theorem projZ_comm {m : Nat} (a b : Fin m) (v1 v2 : Bool) (st : QState m) :
    projZ a v1 (projZ b v2 st) = projZ b v2 (projZ a v1 st) := by
  apply QState.ext
  · intro bs
    simp only [projZ]
    by_cases h1 : bs.get a = v1 <;> by_cases h2 : bs.get b = v2 <;> simp [h1, h2]
  · rfl

theorem projZ_add_compl {m : Nat} (a : Fin m) (st : QState m) :
    addQState (projZ a false st) (projZ a true st) = st := by
  apply QState.ext
  · intro bs
    simp only [addQState, projZ]
    cases bs.get a <;> simp
  · rfl

theorem projZ_of_stabilizes_pos {m : Nat} (a : Fin m) (st : QState m)
    (hstab : Stabilizes (pauliZ a) st) :
    projZ a false st = st ∧ projZ a true st = zeroQState st.hadamards := by
  have hzero : ∀ bs : Bits m, bs.get a = true → st.amp bs = 0 := by
    intro bs hget
    have h := congrFun hstab bs
    simp only [applyPauli, pauliZ, xorBits_false, Bool.false_xor, bitDot_single_left, hget,
      sgn_true] at h
    omega
  constructor
  · apply QState.ext
    · intro bs; simp only [projZ]; cases h : bs.get a with
      | false => simp
      | true => simp [hzero bs h]
    · rfl
  · apply QState.ext
    · intro bs; simp only [projZ, zeroQState]; cases h : bs.get a with
      | false => simp
      | true => simp [hzero bs h]
    · rfl

theorem projZ_of_stabilizes_neg {m : Nat} (a : Fin m) (st : QState m)
    (hstab : Stabilizes { pauliZ a with sign := true } st) :
    projZ a false st = zeroQState st.hadamards ∧ projZ a true st = st := by
  have hzero : ∀ bs : Bits m, bs.get a = false → st.amp bs = 0 := by
    intro bs hget
    have h := congrFun hstab bs
    simp only [applyPauli, pauliZ, xorBits_false, Bool.true_xor, bitDot_single_left, hget,
      Bool.not_false, sgn_true] at h
    omega
  constructor
  · apply QState.ext
    · intro bs; simp only [projZ, zeroQState]; cases h : bs.get a with
      | false => simp [hzero bs h]
      | true => simp
    · rfl
  · apply QState.ext
    · intro bs; simp only [projZ]; cases h : bs.get a with
      | false => simp [hzero bs h]
      | true => simp
    · rfl

/-! ## 2. Exact Pauli-Observable Conjugation through `projZ` & Pairwise Overlap Formula -/

/-- Multiply a Pauli `p` on the right/left by `Z_a` (flips `z a`, keeps `x` and `sign`). -/
def mulPauliZ {m : Nat} (a : Fin m) (p : Pauli m) : Pauli m where
  x := p.x
  z := fun i => if i = a then !p.z i else p.z i
  sign := p.sign

theorem bitDot_mulPauliZ {m : Nat} (a : Fin m) (z : Fin m → Bool) (bs : Bits m) :
    bitDot (fun i => if i = a then !z i else z i) bs.get =
      xor (bitDot z bs.get) (bs.get a) := by
  have h : (fun i : Fin m => (if i = a then !z i else z i) && bs.get i) =
      (fun i : Fin m => xor (z i && bs.get i) (decide (i = a) && bs.get i)) := by
    funext i
    by_cases hi : i = a
    · subst hi; simp; cases z i <;> cases bs.get i <;> rfl
    · simp [hi]
  unfold bitDot
  rw [h, xorFin_xor]; exact congrArg (xor _) (bitDot_single_left a bs.get)

/-- **EXACT PAULI-OBSERVABLE CONJUGATION THROUGH A Z-PROJECTOR.**
    For any Pauli `p`, wire `a`, and projection value `val`:
    `2 * ⟨P_{a=val} st | p | P_{a=val} st⟩ = 0` if `p.x a = true`, and
    `⟨st | p | st⟩ + (-1)^val · ⟨st | p · Z_a | st⟩` if `p.x a = false`. -/
theorem pauliExp_projZ {m : Nat} (a : Fin m) (val : Bool) (p : Pauli m) (st : QState m) :
    2 * pauliExp p (projZ a val st).amp =
      if p.x a then 0
      else pauliExp p st.amp + sgn val * pauliExp (mulPauliZ a p) st.amp := by
  cases hxa : p.x a with
  | true =>
    simp only [↓reduceIte, pauliExp]
    have hzero : (fun bs : Bits m =>
        (projZ a val st).amp bs * applyPauli p (projZ a val st).amp bs) = fun _ => 0 := by
      funext bs
      simp only [projZ, applyPauli]
      have hxget : (xorBits bs p.x).get a = !bs.get a := by
        rw [xorBits_get, hxa, Bool.xor_true]
      rw [hxget]
      cases hget : bs.get a <;> cases val <;> simp
    rw [hzero, sumOverInt_zero]
    rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, pauliExp]
    rw [← sumOverInt_mul_left, ← sumOverInt_mul_left, ← sumOverInt_add]
    apply sumOverInt_congr
    intro bs
    simp only [projZ, applyPauli, mulPauliZ]
    have hxget : (xorBits bs p.x).get a = bs.get a := by
      rw [xorBits_get, hxa, Bool.xor_false]
    rw [hxget, bitDot_mulPauliZ]
    cases hget : bs.get a <;> cases val <;> cases p.sign <;> cases bitDot p.z bs.get <;>
      simp [sgn] <;> grind

/-- Exact acceptance-subspace inner product `⟨s1 | Π_{out=1} | s2⟩`. -/
def accInner {m : Nat} (s1 s2 : QState m) (out : Fin m) : Int :=
  sumOverInt m (fun bs => if bs.get out then s1.amp bs * s2.amp bs else 0)

theorem acceptWeight_eq_accInner {m : Nat} (st : QState m) (out : Fin m) :
    (acceptWeight st out : Int) = accInner st st out := by
  unfold acceptWeight accInner
  rw [← sumOverInt_nat_cast]
  apply sumOverInt_congr
  intro bs
  cases bs.get out with
  | false => simp
  | true => simp [int_mul_self_eq_natAbs_sq]

theorem accInner_zero_left {m : Nat} (h : Nat) (s : QState m) (out : Fin m) :
    accInner (zeroQState h) s out = 0 := by
  unfold accInner zeroQState
  have h0 : (fun bs : Bits m => if bs.get out then (0 : Int) * s.amp bs else 0) = fun _ => 0 := by
    funext bs; split <;> simp
  rw [h0, sumOverInt_zero]

theorem accInner_zero_right {m : Nat} (s : QState m) (h : Nat) (out : Fin m) :
    accInner s (zeroQState h) out = 0 := by
  unfold accInner zeroQState
  have h0 : (fun bs : Bits m => if bs.get out then s.amp bs * (0 : Int) else 0) = fun _ => 0 := by
    funext bs; split <;> simp
  rw [h0, sumOverInt_zero]

theorem accInner_add_left {m : Nat} (s1 s2 t : QState m) (out : Fin m) :
    accInner (addQState s1 s2) t out = accInner s1 t out + accInner s2 t out := by
  unfold accInner addQState
  rw [← sumOverInt_add]
  apply sumOverInt_congr
  intro bs
  cases bs.get out <;> simp [Int.add_mul]

theorem accInner_add_right {m : Nat} (s t1 t2 : QState m) (out : Fin m) :
    accInner s (addQState t1 t2) out = accInner s t1 out + accInner s t2 out := by
  unfold accInner addQState
  rw [← sumOverInt_add]
  apply sumOverInt_congr
  intro bs
  cases bs.get out <;> simp [Int.mul_add]

theorem accInner_sumQStates_left {m : Nat} (h : Nat) (sts : List (QState m))
    (t : QState m) (out : Fin m) :
    accInner (sumQStates h sts) t out = (sts.map (fun s => accInner s t out)).sum := by
  induction sts with
  | nil => exact accInner_zero_left h t out
  | cons s rest ih =>
    simp only [sumQStates_cons, List.map_cons, List.sum_cons]
    rw [accInner_add_left, ih]

theorem accInner_sumQStates_right {m : Nat} (s : QState m) (h : Nat)
    (sts : List (QState m)) (out : Fin m) :
    accInner s (sumQStates h sts) out = (sts.map (fun t => accInner s t out)).sum := by
  induction sts with
  | nil => exact accInner_zero_right s h out
  | cons t rest ih =>
    simp only [sumQStates_cons, List.map_cons, List.sum_cons]
    rw [accInner_add_right, ih]

/-- **EXACT GENERAL PAIRWISE-OVERLAP ACCEPTANCE WEIGHT OF A SUM OF STATES.** -/
theorem acceptWeight_sumQStates {m : Nat} (h : Nat) (sts : List (QState m)) (out : Fin m) :
    (acceptWeight (sumQStates h sts) out : Int) =
      (sts.map (fun s1 => (sts.map (fun s2 => accInner s1 s2 out)).sum)).sum := by
  rw [acceptWeight_eq_accInner, accInner_sumQStates_left]
  congr 1
  apply List.map_congr_left
  intro s1 _
  exact accInner_sumQStates_right s1 h sts out

/-- Two quantum states have disjoint computational-basis support. -/
def DisjointSupport {m : Nat} (s1 s2 : QState m) : Prop :=
  ∀ bs : Bits m, s1.amp bs = 0 ∨ s2.amp bs = 0

theorem accInner_of_disjoint {m : Nat} {s1 s2 : QState m} (hd : DisjointSupport s1 s2)
    (out : Fin m) : accInner s1 s2 out = 0 := by
  unfold accInner
  have h0 : (fun bs : Bits m => if bs.get out then s1.amp bs * s2.amp bs else 0) = fun _ => 0 := by
    funext bs
    rcases hd bs with h1 | h2
    · simp [h1]
    · simp [h2]
  rw [h0, sumOverInt_zero]

theorem acceptWeight_add_of_disjoint {m : Nat} {s1 s2 : QState m} (hd : DisjointSupport s1 s2)
    (out : Fin m) :
    acceptWeight (addQState s1 s2) out = acceptWeight s1 out + acceptWeight s2 out := by
  have hint : ((acceptWeight (addQState s1 s2) out : Nat) : Int) =
      ((acceptWeight s1 out + acceptWeight s2 out : Nat) : Int) := by
    rw [acceptWeight_eq_accInner, accInner_add_left, accInner_add_right, accInner_add_right]
    have h12 : accInner s1 s2 out = 0 := accInner_of_disjoint hd out
    have h21 : accInner s2 s1 out = 0 :=
      accInner_of_disjoint (fun bs => (hd bs).symm) out
    rw [h12, h21, ← acceptWeight_eq_accInner, ← acceptWeight_eq_accInner]
    push_cast
    omega
  exact Int.ofNat.inj hint

/-- **EXACT ZERO-CROSS-TERM ACCEPTANCE WEIGHT FOR PAIRWISE DISJOINT-SUPPORT BRANCHES.** -/
theorem acceptWeight_sumQStates_of_disjoint {m : Nat} (h : Nat) (sts : List (QState m))
    (out : Fin m) (hpair : sts.Pairwise DisjointSupport) :
    acceptWeight (sumQStates h sts) out = (sts.map (fun s => acceptWeight s out)).sum := by
  induction sts with
  | nil =>
    unfold sumQStates zeroQState acceptWeight
    simp only [List.foldr_nil, List.map_nil, List.sum_nil]
    have h0 : (fun bs : Bits m => if bs.get out then ((0 : Int).natAbs ^ 2) else 0) = fun _ => 0 := by
      funext bs; split <;> simp
    rw [h0]
    exact sumOver_zero
  | cons s rest ih =>
    cases hpair with
    | cons hhd htl =>
      simp only [sumQStates_cons, List.map_cons, List.sum_cons]
      have hdisj : DisjointSupport s (sumQStates h rest) := by
        intro bs
        by_cases hs : s.amp bs = 0
        · exact Or.inl hs
        · right
          rw [sumQStates_amp]
          have hall : ∀ t ∈ rest, t.amp bs = 0 := by
            intro t ht
            rcases hhd t ht bs with hs0 | ht0
            · exact absurd hs0 hs
            · exact ht0
          have hmap : rest.map (fun t => t.amp bs) = rest.map (fun _ => (0 : Int)) :=
            List.map_congr_left hall
          rw [hmap]
          clear hall hmap hhd htl ih hs
          induction rest with
          | nil => rfl
          | cons _ tl ihtl => simp [ihtl]
      rw [acceptWeight_add_of_disjoint hdisj out, ih htl]

/-! ## 3. Adaptive Stabilizer-Rank Decomposition (`stabRankDecomp`) -/

/-- A single step inside a stabilizer branch: either a Clifford gate or a Z-basis projection. -/
inductive StabStep (m : Nat) where
  | gate (g : QGate m)
  | proj (a : Fin m) (val : Bool)

/-- Evaluate one `StabStep` on a `QState m`. -/
def evalStabStep {m : Nat} (step : StabStep m) (st : QState m) : QState m :=
  match step with
  | .gate g => applyQGate g st
  | .proj a val => projZ a val st

/-- Evaluate a list of `StabStep`s left-to-right. -/
def evalStabSteps {m : Nat} (steps : List (StabStep m)) (st : QState m) : QState m :=
  steps.foldl (fun acc step => evalStabStep step acc) st

/-- Count of Toffoli gates inside a `StabStep` list. -/
def stabStepsToffoliCount {m : Nat} : List (StabStep m) → Nat
  | [] => 0
  | .gate (.toffoli _ _ _ _ _) :: rest => 1 + stabStepsToffoliCount rest
  | _ :: rest => stabStepsToffoliCount rest

/-- Count of Hadamard gates inside a `StabStep` list. -/
def stabStepsHCount {m : Nat} : List (StabStep m) → Nat
  | [] => 0
  | .gate (.h _) :: rest => 1 + stabStepsHCount rest
  | _ :: rest => stabStepsHCount rest

theorem evalStabSteps_append {m : Nat} (s1 s2 : List (StabStep m)) (st : QState m) :
    evalStabSteps (s1 ++ s2) st = evalStabSteps s2 (evalStabSteps s1 st) :=
  List.foldl_append

theorem evalStabSteps_hadamards {m : Nat} (steps : List (StabStep m)) (st : QState m) :
    (evalStabSteps steps st).hadamards = st.hadamards + stabStepsHCount steps := by
  induction steps generalizing st with
  | nil => simp [evalStabSteps, stabStepsHCount]
  | cons step rest ih =>
    simp only [evalStabSteps, List.foldl_cons] at ih ⊢
    rw [ih (evalStabStep step st)]
    cases step with
    | proj a val => simp [evalStabStep, projZ, stabStepsHCount]
    | gate g =>
      cases g <;> simp [evalStabStep, applyQGate, stabStepsHCount] <;> omega

theorem stabStepsToffoliCount_append {m : Nat} (s1 s2 : List (StabStep m)) :
    stabStepsToffoliCount (s1 ++ s2) = stabStepsToffoliCount s1 + stabStepsToffoliCount s2 := by
  induction s1 with
  | nil => simp [stabStepsToffoliCount]
  | cons step rest ih =>
    cases step with
    | proj a val => simp [stabStepsToffoliCount, ih]
    | gate g =>
      cases g <;> simp [stabStepsToffoliCount, ih] <;> omega

theorem stabStepsHCount_append {m : Nat} (s1 s2 : List (StabStep m)) :
    stabStepsHCount (s1 ++ s2) = stabStepsHCount s1 + stabStepsHCount s2 := by
  induction s1 with
  | nil => simp [stabStepsHCount]
  | cons step rest ih =>
    cases step with
    | proj a val => simp [stabStepsHCount, ih]
    | gate g =>
      cases g <;> simp [stabStepsHCount, ih] <;> omega

/-- A live stabilizer branch tracking its Clifford+projection steps and known Z-basis values. -/
structure StabBranch (m : Nat) where
  steps : List (StabStep m)
  zKnown : Fin m → Option Bool

/-- Soundness invariant: if `zKnown w = some v`, every basis state with `bs.get w ≠ v` has amplitude 0. -/
def ZKnownSound {m : Nat} (zKnown : Fin m → Option Bool) (st : QState m) : Prop :=
  ∀ (w : Fin m) (v : Bool), zKnown w = some v → ∀ bs : Bits m, bs.get w ≠ v → st.amp bs = 0

/-- Initial Z-knowledge on `|x, 0^anc⟩`: all ancilla wires `i < anc` are known to be `false`. -/
def initZKnown {m : Nat} (anc : Nat) : Fin m → Option Bool :=
  fun i => if i.val < anc then some false else none

/-- Update Z-knowledge after projecting wire `a` to `val`. -/
def setZKnown {m : Nat} (a : Fin m) (val : Bool) (z : Fin m → Option Bool) : Fin m → Option Bool :=
  fun w => if w = a then some val else z w

/-- Update Z-knowledge after a Clifford gate. -/
def updateZKnown {m : Nat} (g : QGate m) (z : Fin m → Option Bool) : Fin m → Option Bool :=
  match g with
  | .x t => fun w => if w = t then (z t).map (!·) else z w
  | .cnot c t _ => fun w =>
      if w = t then
        match z c, z t with
        | some false, vt => vt
        | some true, some vt => some (!vt)
        | _, _ => none
      else z w
  | .h t => fun w => if w = t then none else z w
  | .toffoli _ _ t _ _ => fun w => if w = t then none else z w

theorem initZKnown_sound {n anc : Nat} (x : Bits n) :
    ZKnownSound (initZKnown (m := n + anc) anc) (basisState (x.padZeros anc)) := by
  intro w v hw bs hne
  unfold initZKnown at hw
  split at hw
  · rename_i hlt
    injection hw with hv
    subst hv
    simp only [basisState]
    split
    · rename_i heq
      subst heq
      have := padZeros_get_lt x anc w hlt
      exact absurd this hne
    · rfl
  · cases hw

theorem setZKnown_sound {m : Nat} {z : Fin m → Option Bool} {st : QState m}
    (hs : ZKnownSound z st) (a : Fin m) (val : Bool) :
    ZKnownSound (setZKnown a val z) (projZ a val st) := by
  intro w v hw bs hne
  unfold setZKnown at hw
  simp only [projZ]
  by_cases hwa : w = a
  · subst hwa
    simp only [↓reduceIte, Option.some.injEq] at hw
    subst hw
    simp [hne]
  · simp only [hwa, ↓reduceIte] at hw
    split
    · exact hs w v hw bs hne
    · rfl

theorem updateZKnown_sound {m : Nat} {z : Fin m → Option Bool} {st : QState m}
    (hs : ZKnownSound z st) (g : QGate m) :
    ZKnownSound (updateZKnown g z) (applyQGate g st) := by
  intro w v hw bs hne
  cases g with
  | x t =>
    simp only [updateZKnown, applyQGate] at hw ⊢
    by_cases hwt : w = t
    · subst hwt
      simp only [↓reduceIte] at hw
      cases hzt : z w with
      | none => simp [hzt] at hw
      | some v0 =>
        simp only [hzt, Option.map_some, Option.some.injEq] at hw
        subst hw
        apply hs w v0 hzt (bs.flip w)
        rw [Bits.get_flip]; simp only [↓reduceIte]
        cases hbw : bs.get w <;> cases v0 <;> simp_all
    · simp only [hwt, ↓reduceIte] at hw
      apply hs w v hw (bs.flip t)
      rw [Bits.get_flip_ne bs (Ne.symm hwt)]
      exact hne
  | cnot c t hct =>
    simp only [updateZKnown, applyQGate] at hw ⊢
    by_cases hwt : w = t
    · subst hwt
      simp only [↓reduceIte] at hw
      cases hzc : z c with
      | none => simp [hzc] at hw
      | some vc =>
        cases vc with
        | false =>
          simp only [hzc] at hw
          by_cases hbc : bs.get c = true
          · simp only [hbc, ↓reduceIte]
            apply hs c false hzc (bs.flip w)
            rw [Bits.get_flip_ne bs hct.symm, hbc]
            decide
          · simp only [hbc, Bool.false_eq_true, ↓reduceIte]
            exact hs w v hw bs hne
        | true =>
          cases hzt : z w with
          | none => simp [hzc, hzt] at hw
          | some vt =>
            simp only [hzc, hzt, Option.some.injEq] at hw
            subst hw
            by_cases hbc : bs.get c = true
            · simp only [hbc, ↓reduceIte]
              apply hs w vt hzt (bs.flip w)
              rw [Bits.get_flip]; simp only [↓reduceIte]
              cases hbw : bs.get w <;> cases vt <;> simp_all
            · simp only [hbc, Bool.false_eq_true, ↓reduceIte]
              apply hs c true hzc bs
              exact hbc
    · simp only [hwt, ↓reduceIte] at hw
      split
      · apply hs w v hw (bs.flip t)
        rw [Bits.get_flip_ne bs (Ne.symm hwt)]
        exact hne
      · exact hs w v hw bs hne
  | h t =>
    simp only [updateZKnown, applyQGate] at hw ⊢
    by_cases hwt : w = t
    · subst hwt; simp at hw
    · simp only [hwt, ↓reduceIte] at hw
      have h0 : st.amp (bs.set t false) = 0 := by
        apply hs w v hw (bs.set t false)
        rw [Bits.get_set_ne bs (Ne.symm hwt)]; exact hne
      have h1 : st.amp (bs.set t true) = 0 := by
        apply hs w v hw (bs.set t true)
        rw [Bits.get_set_ne bs (Ne.symm hwt)]; exact hne
      split <;> simp [h0, h1]
  | toffoli c1 c2 t h1 h2 =>
    simp only [updateZKnown, applyQGate] at hw ⊢
    by_cases hwt : w = t
    · subst hwt; simp at hw
    · simp only [hwt, ↓reduceIte] at hw
      split
      · apply hs w v hw (bs.flip t)
        rw [Bits.get_flip_ne bs (Ne.symm hwt)]
        exact hne
      · exact hs w v hw bs hne

/-- Apply one gate `g` to a single live stabilizer branch, producing 1 or 2 branches. -/
def stepBranch {m : Nat} (g : QGate m) (br : StabBranch m) : List (StabBranch m) :=
  match g with
  | .toffoli a b t ha hb =>
    match br.zKnown a, br.zKnown b with
    | some false, _ => [br]
    | _, some false => [br]
    | some true, _ =>
      [{ steps := br.steps ++ [.gate (.cnot b t hb)]
         zKnown := updateZKnown (.cnot b t hb) br.zKnown }]
    | _, some true =>
      [{ steps := br.steps ++ [.gate (.cnot a t ha)]
         zKnown := updateZKnown (.cnot a t ha) br.zKnown }]
    | none, none =>
      [ { steps := br.steps ++ [.proj a false]
          zKnown := setZKnown a false br.zKnown },
        { steps := br.steps ++ [.proj a true, .gate (.cnot b t hb)]
          zKnown := updateZKnown (.cnot b t hb) (setZKnown a true br.zKnown) } ]
  | g =>
    [{ steps := br.steps ++ [.gate g]
       zKnown := updateZKnown g br.zKnown }]

/-- Adaptive stabilizer-rank decomposition loop over a list of gates. -/
def stabRankLoop {m : Nat} : List (QGate m) → List (StabBranch m) → List (StabBranch m)
  | [], brs => brs
  | g :: rest, brs => stabRankLoop rest (brs.flatMap (stepBranch g))

/-- Adaptive stabilizer-rank decomposition of a `QuantumCircuit n`. -/
def stabRankDecomp {n : Nat} (c : QuantumCircuit n) : List (StabBranch (n + c.ancillas)) :=
  stabRankLoop c.gates [{ steps := [], zKnown := initZKnown c.ancillas }]

theorem stepBranch_length_le {m : Nat} (g : QGate m) (br : StabBranch m) :
    (stepBranch g br).length ≤ match g with | .toffoli _ _ _ _ _ => 2 | _ => 1 := by
  cases g with
  | x t => simp [stepBranch]
  | cnot c t h => simp [stepBranch]
  | h t => simp [stepBranch]
  | toffoli a b t ha hb =>
    simp only [stepBranch]
    cases hza : br.zKnown a with
    | none => cases hzb : br.zKnown b with | none => simp | some vb => cases vb <;> simp
    | some va => cases va with | false => simp | true => cases hzb : br.zKnown b with | none => simp | some vb => cases vb <;> simp

theorem flatMap_length_le {α β : Type} (l : List α) (f : α → List β) (k : Nat)
    (hk : ∀ x ∈ l, (f x).length ≤ k) :
    (l.flatMap f).length ≤ k * l.length := by
  induction l with
  | nil => simp
  | cons x rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have hx := hk x (List.Mem.head _)
    have hrest := ih (fun y hy => hk y (List.Mem.tail _ hy))
    rw [Nat.mul_succ]
    omega

theorem stabRankLoop_length_le {m : Nat} (gs : List (QGate m)) (brs : List (StabBranch m)) :
    (stabRankLoop gs brs).length ≤ 2 ^ (toffoliCount gs) * brs.length := by
  induction gs generalizing brs with
  | nil => simp [stabRankLoop, toffoliCount]
  | cons g rest ih =>
    simp only [stabRankLoop]
    have hstep : (brs.flatMap (stepBranch g)).length ≤
        (match g with | .toffoli _ _ _ _ _ => 2 | _ => 1) * brs.length :=
      flatMap_length_le brs (stepBranch g) _ (fun br _ => stepBranch_length_le g br)
    have hih := ih (brs.flatMap (stepBranch g))
    cases g with
    | x t =>
      simp only [toffoliCount]
      simp only [Nat.one_mul] at hstep
      exact Nat.le_trans hih (Nat.mul_le_mul_left _ hstep)
    | cnot c t h =>
      simp only [toffoliCount]
      simp only [Nat.one_mul] at hstep
      exact Nat.le_trans hih (Nat.mul_le_mul_left _ hstep)
    | h t =>
      simp only [toffoliCount]
      simp only [Nat.one_mul] at hstep
      exact Nat.le_trans hih (Nat.mul_le_mul_left _ hstep)
    | toffoli a b t ha hb =>
      simp only [toffoliCount, Nat.pow_add, Nat.pow_one]
      have hstep' : (brs.flatMap (stepBranch (.toffoli a b t ha hb))).length ≤ 2 * brs.length := hstep
      calc (stabRankLoop rest (brs.flatMap (stepBranch (.toffoli a b t ha hb)))).length
          ≤ 2 ^ toffoliCount rest * (brs.flatMap (stepBranch (.toffoli a b t ha hb))).length := hih
        _ ≤ 2 ^ toffoliCount rest * (2 * brs.length) := Nat.mul_le_mul_left _ hstep'
        _ = 2 ^ toffoliCount rest * 2 * brs.length := by rw [Nat.mul_assoc]


/-- **EXACT `≤ 2^k` STABILIZER-RANK UPPER BOUND.** -/
theorem stabRankDecomp_length_le {n : Nat} (c : QuantumCircuit n) :
    (stabRankDecomp c).length ≤ 2 ^ (toffoliCount c.gates) := by
  have h := stabRankLoop_length_le c.gates [{ steps := [], zKnown := initZKnown c.ancillas }]
  simpa [stabRankDecomp] using h

/-- **STRICT EXPONENTIAL IMPROVEMENT OVER `4^k` PAULI BRANCHING FOR ALL `k ≥ 1`.** -/
theorem two_pow_lt_four_pow {k : Nat} (hk : 1 ≤ k) : 2 ^ k < 4 ^ k := by
  induction k with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero => decide
    | succ j' =>
      have hlt := ih (Nat.succ_le_succ (Nat.zero_le j'))
      have hpos : 0 < 2 ^ (j' + 1) := Nat.pow_pos (by decide)
      simp only [Nat.pow_succ]
      omega

/-- **ADAPTIVE ZERO-SPLIT THEOREM.**
    Whenever either control `a` or `b` of `Toffoli(a, b, t)` is already known in `br.zKnown`,
    `stepBranch` produces exactly 1 branch (branching factor 1 instead of 2). -/
theorem stepBranch_toffoli_zeroSplit {m : Nat} (a b t : Fin m) (ha : a ≠ t) (hb : b ≠ t)
    (br : StabBranch m) (hknown : br.zKnown a ≠ none ∨ br.zKnown b ≠ none) :
    (stepBranch (.toffoli a b t ha hb) br).length = 1 := by
  simp only [stepBranch]
  rcases hknown with haK | hbK
  · cases hza : br.zKnown a with
    | none => exact absurd hza haK
    | some va =>
      cases va with
      | false => rfl
      | true =>
        cases hzb : br.zKnown b with
        | none => rfl
        | some vb => cases vb <;> rfl
  · cases hzb : br.zKnown b with
    | none => exact absurd hzb hbK
    | some vb =>
      cases hza : br.zKnown a with
      | none => cases vb <;> rfl
      | some va => cases va <;> cases vb <;> rfl

theorem stepBranch_toffoliFree {m : Nat} (g : QGate m) (br : StabBranch m)
    (h0 : stabStepsToffoliCount br.steps = 0) :
    ∀ br' ∈ stepBranch g br, stabStepsToffoliCount br'.steps = 0 := by
  intro br' hmem
  cases g with
  | x t =>
    simp only [stepBranch, List.mem_singleton] at hmem
    subst hmem
    simp [stabStepsToffoliCount_append, h0, stabStepsToffoliCount]
  | cnot c t h =>
    simp only [stepBranch, List.mem_singleton] at hmem
    subst hmem
    simp [stabStepsToffoliCount_append, h0, stabStepsToffoliCount]
  | h t =>
    simp only [stepBranch, List.mem_singleton] at hmem
    subst hmem
    simp [stabStepsToffoliCount_append, h0, stabStepsToffoliCount]
  | toffoli a b t ha hb =>
    simp only [stepBranch] at hmem
    cases hza : br.zKnown a with
    | none =>
      cases hzb : br.zKnown b with
      | none =>
        simp only [hza, hzb, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl <;> simp [stabStepsToffoliCount_append, h0, stabStepsToffoliCount]
      | some vb =>
        cases vb <;> simp only [hza, hzb, List.mem_singleton] at hmem <;> subst hmem
        · exact h0
        · simp [stabStepsToffoliCount_append, h0, stabStepsToffoliCount]
    | some va =>
      cases va with
      | false =>
        simp only [hza, List.mem_singleton] at hmem; subst hmem; exact h0
      | true =>
        cases hzb : br.zKnown b with
        | none =>
          simp only [hza, hzb, List.mem_singleton] at hmem; subst hmem
          simp [stabStepsToffoliCount_append, h0, stabStepsToffoliCount]
        | some vb =>
          cases vb <;> simp only [hza, hzb, List.mem_singleton] at hmem <;> subst hmem
          · exact h0
          · simp [stabStepsToffoliCount_append, h0, stabStepsToffoliCount]

theorem stabRankLoop_toffoliFree {m : Nat} (gs : List (QGate m)) (brs : List (StabBranch m))
    (h0 : ∀ br ∈ brs, stabStepsToffoliCount br.steps = 0) :
    ∀ br ∈ stabRankLoop gs brs, stabStepsToffoliCount br.steps = 0 := by
  induction gs generalizing brs with
  | nil => exact h0
  | cons g rest ih =>
    apply ih
    intro br' hmem
    rw [List.mem_flatMap] at hmem
    rcases hmem with ⟨br, hbr, hbr'⟩
    exact stepBranch_toffoliFree g br (h0 br hbr) br' hbr'

/-- **EVERY BRANCH IN `stabRankDecomp c` IS 100% TOFFOLI-FREE (CLIFFORD + Z-PROJECTIONS).** -/
theorem stabRankDecomp_toffoliFree {n : Nat} (c : QuantumCircuit n) :
    ∀ br ∈ stabRankDecomp c, stabStepsToffoliCount br.steps = 0 := by
  apply stabRankLoop_toffoliFree
  intro br hmem
  simp only [List.mem_singleton] at hmem
  subst hmem
  rfl

theorem stepBranch_hCount {m : Nat} (g : QGate m) (br : StabBranch m) :
    ∀ br' ∈ stepBranch g br, stabStepsHCount br'.steps = stabStepsHCount br.steps + gateHInc g := by
  intro br' hmem
  cases g with
  | x t =>
    simp only [stepBranch, List.mem_singleton] at hmem; subst hmem
    simp [stabStepsHCount_append, stabStepsHCount, gateHInc]
  | cnot c t h =>
    simp only [stepBranch, List.mem_singleton] at hmem; subst hmem
    simp [stabStepsHCount_append, stabStepsHCount, gateHInc]
  | h t =>
    simp only [stepBranch, List.mem_singleton] at hmem; subst hmem
    simp [stabStepsHCount_append, stabStepsHCount, gateHInc]
  | toffoli a b t ha hb =>
    simp only [stepBranch] at hmem
    cases hza : br.zKnown a with
    | none =>
      cases hzb : br.zKnown b with
      | none =>
        simp only [hza, hzb, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl <;> simp [stabStepsHCount_append, stabStepsHCount, gateHInc]
      | some vb =>
        cases vb <;> simp only [hza, hzb, List.mem_singleton] at hmem <;> subst hmem
        · simp [gateHInc]
        · simp [stabStepsHCount_append, stabStepsHCount, gateHInc]
    | some va =>
      cases va with
      | false =>
        simp only [hza, List.mem_singleton] at hmem; subst hmem; simp [gateHInc]
      | true =>
        cases hzb : br.zKnown b with
        | none =>
          simp only [hza, hzb, List.mem_singleton] at hmem; subst hmem
          simp [stabStepsHCount_append, stabStepsHCount, gateHInc]
        | some vb =>
          cases vb <;> simp only [hza, hzb, List.mem_singleton] at hmem <;> subst hmem
          · simp [gateHInc]
          · simp [stabStepsHCount_append, stabStepsHCount, gateHInc]

theorem stepBranch_sound {m : Nat} (g : QGate m) (br : StabBranch m) (st0 : QState m)
    (hs : ZKnownSound br.zKnown (evalStabSteps br.steps st0)) :
    (∀ br' ∈ stepBranch g br, ZKnownSound br'.zKnown (evalStabSteps br'.steps st0)) ∧
    sumQStates ((evalStabSteps br.steps st0).hadamards + gateHInc g)
      ((stepBranch g br).map (fun br' => evalStabSteps br'.steps st0)) =
      applyQGate g (evalStabSteps br.steps st0) := by
  let st := evalStabSteps br.steps st0
  cases g with
  | x t =>
    refine ⟨?_, ?_⟩
    · intro br' hmem; simp only [stepBranch, List.mem_singleton] at hmem; subst hmem
      rw [evalStabSteps_append]; exact updateZKnown_sound hs (.x t)
    · simp only [stepBranch, List.map_singleton, sumQStates_cons, sumQStates_nil]
      rw [evalStabSteps_append]; simp only [evalStabSteps, List.foldl_cons, List.foldl_nil, evalStabStep]
      exact addQState_zero_right (applyQGate (.x t) st) _
  | cnot c t h =>
    refine ⟨?_, ?_⟩
    · intro br' hmem; simp only [stepBranch, List.mem_singleton] at hmem; subst hmem
      rw [evalStabSteps_append]; exact updateZKnown_sound hs (.cnot c t h)
    · simp only [stepBranch, List.map_singleton, sumQStates_cons, sumQStates_nil]
      rw [evalStabSteps_append]; simp only [evalStabSteps, List.foldl_cons, List.foldl_nil, evalStabStep]
      exact addQState_zero_right (applyQGate (.cnot c t h) st) _
  | h t =>
    refine ⟨?_, ?_⟩
    · intro br' hmem; simp only [stepBranch, List.mem_singleton] at hmem; subst hmem
      rw [evalStabSteps_append]; exact updateZKnown_sound hs (.h t)
    · simp only [stepBranch, List.map_singleton, sumQStates_cons, sumQStates_nil]
      rw [evalStabSteps_append]; simp only [evalStabSteps, List.foldl_cons, List.foldl_nil, evalStabStep]
      exact addQState_zero_right (applyQGate (.h t) st) _
  | toffoli a b t ha hb =>
    have hdropA : br.zKnown a = some false → applyQGate (.toffoli a b t ha hb) st = st := by
      intro hza
      apply QState.ext
      · intro bs
        simp only [applyQGate]
        cases hba : bs.get a with
        | false => simp
        | true =>
          have h0 : st.amp bs = 0 := hs a false hza bs (by simp [hba])
          have h1 : st.amp (bs.flip t) = 0 := hs a false hza (bs.flip t) (by
            rw [Bits.get_flip_ne bs ha.symm, hba]; decide)
          cases bs.get b <;> simp [h0, h1]
      · rfl
    have hdropB : br.zKnown b = some false → applyQGate (.toffoli a b t ha hb) st = st := by
      intro hzb
      apply QState.ext
      · intro bs
        simp only [applyQGate]
        cases hbb : bs.get b with
        | false => simp
        | true =>
          have h0 : st.amp bs = 0 := hs b false hzb bs (by simp [hbb])
          have h1 : st.amp (bs.flip t) = 0 := hs b false hzb (bs.flip t) (by
            rw [Bits.get_flip_ne bs hb.symm, hbb]; decide)
          cases bs.get a <;> simp [h0, h1]
      · rfl
    have hcnotB : br.zKnown a = some true →
        applyQGate (.toffoli a b t ha hb) st = applyQGate (.cnot b t hb) st := by
      intro hza
      apply QState.ext
      · intro bs
        simp only [applyQGate]
        cases hba : bs.get a with
        | true => simp
        | false =>
          have h0 : st.amp bs = 0 := hs a true hza bs (by simp [hba])
          have h1 : st.amp (bs.flip t) = 0 := hs a true hza (bs.flip t) (by
            rw [Bits.get_flip_ne bs ha.symm, hba]; decide)
          cases bs.get b <;> simp [h0, h1]
      · rfl
    have hcnotA : br.zKnown b = some true →
        applyQGate (.toffoli a b t ha hb) st = applyQGate (.cnot a t ha) st := by
      intro hzb
      apply QState.ext
      · intro bs
        simp only [applyQGate]
        cases hbb : bs.get b with
        | true => simp
        | false =>
          have h0 : st.amp bs = 0 := hs b true hzb bs (by simp [hbb])
          have h1 : st.amp (bs.flip t) = 0 := hs b true hzb (bs.flip t) (by
            rw [Bits.get_flip_ne bs hb.symm, hbb]; decide)
          cases bs.get a <;> simp [h0, h1]
      · rfl
    cases hza : br.zKnown a with
    | some va =>
      cases va with
      | false =>
        simp only [stepBranch, hza]
        refine ⟨fun br' hmem => by simp at hmem; subst hmem; exact hs, ?_⟩
        simp only [List.map_singleton, sumQStates_cons, sumQStates_nil]
        rw [addQState_zero_right, hdropA hza]
      | true =>
        cases hzb : br.zKnown b with
        | some vb =>
          cases vb with
          | false =>
            simp only [stepBranch, hza, hzb]
            refine ⟨fun br' hmem => by simp at hmem; subst hmem; exact hs, ?_⟩
            simp only [List.map_singleton, sumQStates_cons, sumQStates_nil]
            rw [addQState_zero_right, hdropB hzb]
          | true =>
            simp only [stepBranch, hza, hzb]
            refine ⟨fun br' hmem => by
              simp at hmem; subst hmem; rw [evalStabSteps_append]; exact updateZKnown_sound hs (.cnot b t hb), ?_⟩
            simp only [List.map_singleton, sumQStates_cons, sumQStates_nil]
            rw [evalStabSteps_append]; simp only [evalStabSteps, List.foldl_cons, List.foldl_nil, evalStabStep]
            rw [addQState_zero_right]; exact (hcnotB hza).symm
        | none =>
          simp only [stepBranch, hza, hzb]
          refine ⟨fun br' hmem => by
            simp at hmem; subst hmem; rw [evalStabSteps_append]; exact updateZKnown_sound hs (.cnot b t hb), ?_⟩
          simp only [List.map_singleton, sumQStates_cons, sumQStates_nil]
          rw [evalStabSteps_append]; simp only [evalStabSteps, List.foldl_cons, List.foldl_nil, evalStabStep]
          rw [addQState_zero_right]; exact (hcnotB hza).symm
    | none =>
      cases hzb : br.zKnown b with
      | some vb =>
        cases vb with
        | false =>
          simp only [stepBranch, hza, hzb]
          refine ⟨fun br' hmem => by simp at hmem; subst hmem; exact hs, ?_⟩
          simp only [List.map_singleton, sumQStates_cons, sumQStates_nil]
          rw [addQState_zero_right, hdropB hzb]
        | true =>
          simp only [stepBranch, hza, hzb]
          refine ⟨fun br' hmem => by
            simp at hmem; subst hmem; rw [evalStabSteps_append]; exact updateZKnown_sound hs (.cnot a t ha), ?_⟩
          simp only [List.map_singleton, sumQStates_cons, sumQStates_nil]
          rw [evalStabSteps_append]; simp only [evalStabSteps, List.foldl_cons, List.foldl_nil, evalStabStep]
          rw [addQState_zero_right]; exact (hcnotA hzb).symm
      | none =>
        simp only [stepBranch, hza, hzb]
        refine ⟨?_, ?_⟩
        · intro br' hmem
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl
          · rw [evalStabSteps_append]; exact setZKnown_sound hs a false
          · rw [evalStabSteps_append]
            exact updateZKnown_sound (setZKnown_sound hs a true) (.cnot b t hb)
        · simp only [List.map_cons, List.map_nil, sumQStates_cons, sumQStates_nil]
          rw [evalStabSteps_append, evalStabSteps_append]; simp only [evalStabSteps, List.foldl_cons, List.foldl_nil, evalStabStep]
          rw [addQState_zero_right]; exact (applyQGate_toffoli_eq_add_projZ a b t ha hb st).symm

theorem stabRankLoop_sound {m : Nat} (gs : List (QGate m)) (brs : List (StabBranch m))
    (st0 : QState m) (h : Nat)
    (hh : ∀ br ∈ brs, (evalStabSteps br.steps st0).hadamards = h)
    (hs : ∀ br ∈ brs, ZKnownSound br.zKnown (evalStabSteps br.steps st0)) :
    (∀ br ∈ stabRankLoop gs brs, (evalStabSteps br.steps st0).hadamards = h + hCount gs) ∧
    (∀ br ∈ stabRankLoop gs brs, ZKnownSound br.zKnown (evalStabSteps br.steps st0)) ∧
    sumQStates (h + hCount gs) ((stabRankLoop gs brs).map (fun br => evalStabSteps br.steps st0)) =
      evalQGates gs (sumQStates h (brs.map (fun br => evalStabSteps br.steps st0))) := by
  induction gs generalizing brs h with
  | nil =>
    refine ⟨?_, ?_, ?_⟩
    · simpa [stabRankLoop, hCount] using hh
    · simpa [stabRankLoop] using hs
    · simp [stabRankLoop, hCount, evalQGates]
  | cons g rest ih =>
    simp only [stabRankLoop]
    have hh' : ∀ br' ∈ brs.flatMap (stepBranch g),
        (evalStabSteps br'.steps st0).hadamards = h + gateHInc g := by
      intro br' hmem
      rw [List.mem_flatMap] at hmem
      rcases hmem with ⟨br, hbr, hbr'⟩
      rw [evalStabSteps_hadamards, stepBranch_hCount g br br' hbr', ← Nat.add_assoc,
        ← evalStabSteps_hadamards, hh br hbr]
    have hs' : ∀ br' ∈ brs.flatMap (stepBranch g),
        ZKnownSound br'.zKnown (evalStabSteps br'.steps st0) := by
      intro br' hmem
      rw [List.mem_flatMap] at hmem
      rcases hmem with ⟨br, hbr, hbr'⟩
      exact (stepBranch_sound g br st0 (hs br hbr)).1 br' hbr'
    have hsumStep : sumQStates (h + gateHInc g)
        ((brs.flatMap (stepBranch g)).map (fun br' => evalStabSteps br'.steps st0)) =
        applyQGate g (sumQStates h (brs.map (fun br => evalStabSteps br.steps st0))) := by
      clear ih hh' hs'
      induction brs with
      | nil =>
        simp only [List.flatMap_nil, List.map_nil, sumQStates_nil]
        exact (applyQGate_zero g h).symm
      | cons br tl ihtl =>
        simp only [List.flatMap_cons, List.map_append, List.map_cons, sumQStates_cons]
        rw [applyQGate_add]
        have hbr := stepBranch_sound g br st0 (hs br (List.Mem.head _))
        have htl := ihtl (fun b hb => hh b (List.Mem.tail _ hb))
          (fun b hb => hs b (List.Mem.tail _ hb))
        have h2 : ∀ s ∈ (tl.flatMap (stepBranch g)).map (fun br' => evalStabSteps br'.steps st0),
            s.hadamards = h + gateHInc g := by
          intro s hmem
          rw [List.mem_map] at hmem
          rcases hmem with ⟨br', hbr', rfl⟩
          rw [List.mem_flatMap] at hbr'
          rcases hbr' with ⟨b, hb, hb'⟩
          rw [evalStabSteps_hadamards, stepBranch_hCount g b br' hb', ← Nat.add_assoc,
            ← evalStabSteps_hadamards, hh b (List.Mem.tail _ hb)]
        rw [sumQStates_append (h + gateHInc g) _ _ h2, htl]
        have hbrh : (evalStabSteps br.steps st0).hadamards = h := hh br (List.Mem.head _)
        rw [← hbrh, hbr.2]
    have hrec := ih (brs.flatMap (stepBranch g)) (h + gateHInc g) hh' hs'
    have hhc : h + gateHInc g + hCount rest = h + hCount (g :: rest) := by
      cases g <;> simp [hCount, gateHInc] <;> omega
    rw [hhc] at hrec
    refine ⟨hrec.1, hrec.2.1, ?_⟩
    rw [hrec.2.2, hsumStep]
    rfl

/-- **EXACT STATE-VECTOR SUM PRESERVATION OF `stabRankDecomp`.**
    Summing all Toffoli-free stabilizer branches in `stabRankDecomp c` reproduces
    `runQuantum c x` identically (exact integer amplitudes and exact Hadamard exponent). -/
theorem stabRankDecomp_eval_sum {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    sumQStates (hCount c.gates)
      ((stabRankDecomp c).map (fun br => evalStabSteps br.steps (basisState (x.padZeros c.ancillas)))) =
      runQuantum c x := by
  have h := stabRankLoop_sound c.gates [{ steps := [], zKnown := initZKnown c.ancillas }]
    (basisState (x.padZeros c.ancillas)) 0
    (fun br hmem => by simp at hmem; subst hmem; rfl)
    (fun br hmem => by simp at hmem; subst hmem; exact initZKnown_sound x)
  simp only [Nat.zero_add] at h
  have hrhs : sumQStates 0 (([{ steps := [], zKnown := initZKnown c.ancillas }] :
      List (StabBranch (n + c.ancillas))).map
      (fun br => evalStabSteps br.steps (basisState (x.padZeros c.ancillas)))) =
      basisState (x.padZeros c.ancillas) := by
    simp only [List.map_singleton, sumQStates_cons, sumQStates_nil, evalStabSteps, List.foldl_nil]
    exact addQState_zero_right (basisState (x.padZeros c.ancillas)) 0
  rw [hrhs] at h
  exact h.2.2

/-! ## 4. Safe Z-Orthogonal Control-Wire Splitting (`condBranch`, `condBranches`, `stabSplitSimExp`) -/

/-- Whether a gate writes to (targets) wire `w` in the computational basis (`X`, `CNOT`, `Toffoli`). -/
def gateTargetsZ {m : Nat} (w : Fin m) : QGate m → Bool
  | .x t => decide (t = w)
  | .cnot _ t _ => decide (t = w)
  | .toffoli _ _ t _ _ => decide (t = w)
  | .h _ => false

/-- Number of `H w` gates on wire `w` in `gs`. -/
def hCountOn {m : Nat} (w : Fin m) : List (QGate m) → Nat
  | [] => 0
  | .h t :: rest => (if t = w then 1 else 0) + hCountOn w rest
  | _ :: rest => hCountOn w rest

/-- A wire `w` is a **safe Z-orthogonal split wire** for circuit `c` if:
    - `w` is an ancilla wire (`w.val < c.ancillas`) distinct from `c.output`,
    - `w` is hit by `H w` at most once (specifically `= 1` for a `|+⟩` split wire),
    - `w` is never targeted by `X`, `CNOT`, or `Toffoli` anywhere in `c.gates`. -/
def isSafeSplitWire {n : Nat} (c : QuantumCircuit n) (w : Fin (n + c.ancillas)) : Bool :=
  decide (w.val < c.ancillas) &&
  decide (w ≠ c.output) &&
  decide (hCountOn w c.gates = 1) &&
  c.gates.all (fun g => !gateTargetsZ w g)

/-- Condition a gate list on a safe split wire `w` taking branch `val : Bool`.
    `seenH` tracks whether the unique `.h w` has been passed yet:
    - Before `.h w`: `w` is `|0⟩`, so gates controlled on `w` are dropped.
    - At `.h w`: dropped for `val = false`, replaced by `.x w` for `val = true`.
    - After `.h w`: `w` is `|val⟩`, so every gate controlled on `w` simplifies to `[]`,
      `.x t`, or `.cnot _ t`! -/
def condGatesOn {m : Nat} (w : Fin m) (val : Bool) : Bool → List (QGate m) → List (QGate m)
  | _, [] => []
  | seenH, g :: rest =>
    match g with
    | .h t =>
      if t = w then
        (if val then [.x w] else []) ++ condGatesOn w val true rest
      else
        .h t :: condGatesOn w val seenH rest
    | .x t => .x t :: condGatesOn w val seenH rest
    | .cnot c t hct =>
      if c = w then
        (if seenH && val then [.x t] else []) ++ condGatesOn w val seenH rest
      else
        .cnot c t hct :: condGatesOn w val seenH rest
    | .toffoli a b t ha hb =>
      if a = w then
        (if seenH && val then (if b = w then [.x t] else [.cnot b t hb]) else []) ++ condGatesOn w val seenH rest
      else if b = w then
        (if seenH && val then [.cnot a t ha] else []) ++ condGatesOn w val seenH rest
      else
        .toffoli a b t ha hb :: condGatesOn w val seenH rest

/-- Condition a `QuantumCircuit n` on a single safe split wire `w` taking value `val`. -/
def condCircuitOn {n : Nat} (c : QuantumCircuit n) (w : Fin (n + c.ancillas)) (val : Bool) :
    QuantumCircuit n where
  ancillas := c.ancillas
  gates := condGatesOn w val false c.gates
  output := c.output

/-- Condition a gate list on a list of `(wire, val)` assignments. -/
def condGatesList {m : Nat} (gs : List (QGate m)) : List (Fin m × Bool) → List (QGate m)
  | [] => gs
  | (w, val) :: rest => condGatesList (condGatesOn w val false gs) rest

/-- All `2^{ws.length}` conditioned gate lists for split wires `ws`. -/
def condGatesBranches {m : Nat} (gs : List (QGate m)) : List (Fin m) → List (List (QGate m))
  | [] => [gs]
  | w :: rest =>
    condGatesBranches (condGatesOn w false false gs) rest ++
    condGatesBranches (condGatesOn w true false gs) rest

/-- All `2^{ws.length}` conditioned circuits for split wires `ws`. -/
def condBranches {n : Nat} (c : QuantumCircuit n) (ws : List (Fin (n + c.ancillas))) :
    List (QuantumCircuit n) :=
  (condGatesBranches c.gates ws).map (fun gs => ⟨c.ancillas, gs, c.output⟩)

theorem condGatesBranches_length {m : Nat} (gs : List (QGate m)) (ws : List (Fin m)) :
    (condGatesBranches gs ws).length = 2 ^ ws.length := by
  induction ws generalizing gs with
  | nil => rfl
  | cons w rest ih =>
    simp only [condGatesBranches, List.length_append, List.length_cons, ih, Nat.pow_succ]
    omega

theorem condBranches_length {n : Nat} (c : QuantumCircuit n) (ws : List (Fin (n + c.ancillas))) :
    (condBranches c ws).length = 2 ^ ws.length := by
  simp [condBranches, condGatesBranches_length]

theorem condGatesOn_hCount {m : Nat} (w : Fin m) (val seenH : Bool) (gs : List (QGate m)) :
    hCount (condGatesOn w val seenH gs) + hCountOn w gs = hCount gs := by
  induction gs generalizing seenH with
  | nil => rfl
  | cons g rest ih =>
    cases g with
    | h t =>
      simp only [condGatesOn, hCountOn, hCount]
      by_cases htw : t = w
      · subst htw
        simp only [↓reduceIte]
        have h := ih true; cases val <;> simp [hCount] <;> omega
      · simp only [htw, ↓reduceIte, hCount]
        have := ih seenH
        omega
    | x t =>
      simp only [condGatesOn, hCountOn, hCount]
      exact ih seenH
    | cnot c t hct =>
      simp only [condGatesOn, hCountOn, hCount]
      by_cases hcw : c = w
      · simp only [hcw, ↓reduceIte]
        cases seenH <;> cases val <;> simp [hCount, ih]
      · simp only [hcw, ↓reduceIte, hCount]
        exact ih seenH
    | toffoli a b t ha hb =>
      simp only [condGatesOn, hCountOn, hCount]
      by_cases haw : a = w
      · simp only [haw, ↓reduceIte]
        by_cases hbw : b = w <;> cases seenH <;> cases val <;> simp [hbw, hCount, ih]
      · simp only [haw, ↓reduceIte]
        by_cases hbw : b = w
        · simp only [hbw, ↓reduceIte]
          cases seenH <;> cases val <;> simp [hCount, ih]
        · simp only [hbw, ↓reduceIte, hCount]
          exact ih seenH

theorem evalQGates_condGatesOn_afterH {m : Nat} (w : Fin m) (val : Bool) (gs : List (QGate m))
    (hnoH : hCountOn w gs = 0)
    (hnoT : ∀ g ∈ gs, gateTargetsZ w g = false)
    (st : QState m)
    (hsupp : ∀ bs : Bits m, bs.get w ≠ val → st.amp bs = 0) :
    (∀ bs : Bits m, bs.get w ≠ val → (evalQGates gs st).amp bs = 0) ∧
    evalQGates (condGatesOn w val true gs) st = evalQGates gs st := by
  induction gs generalizing st with
  | nil => exact ⟨hsupp, rfl⟩
  | cons g rest ih =>
    have hnoT_g : gateTargetsZ w g = false := hnoT g (List.Mem.head _)
    have hnoT_r : ∀ g' ∈ rest, gateTargetsZ w g' = false := fun g' hg' => hnoT g' (List.Mem.tail _ hg')
    cases g with
    | h t =>
      have htw : t ≠ w := by
        intro heq; subst heq; simp [hCountOn] at hnoH
      have hnoH_r : hCountOn w rest = 0 := by
        simpa [hCountOn, htw] using hnoH
      have hsupp' : ∀ bs : Bits m, bs.get w ≠ val → (applyQGate (.h t) st).amp bs = 0 := by
        intro bs hne
        simp only [applyQGate]
        have h0 := hsupp (bs.set t false) (by rw [Bits.get_set_ne bs htw]; exact hne)
        have h1 := hsupp (bs.set t true) (by rw [Bits.get_set_ne bs htw]; exact hne)
        split <;> simp [h0, h1]
      simp only [condGatesOn, htw, ↓reduceIte]
      exact ih hnoH_r hnoT_r (applyQGate (.h t) st) hsupp'
    | x t =>
      have htw : t ≠ w := by
        simpa [gateTargetsZ] using hnoT_g
      have hnoH_r : hCountOn w rest = 0 := hnoH
      have hsupp' : ∀ bs : Bits m, bs.get w ≠ val → (applyQGate (.x t) st).amp bs = 0 := by
        intro bs hne
        simp only [applyQGate]
        exact hsupp (bs.flip t) (by rw [Bits.get_flip_ne bs htw]; exact hne)
      simp only [condGatesOn]
      exact ih hnoH_r hnoT_r (applyQGate (.x t) st) hsupp'
    | cnot c t hct =>
      have htw : t ≠ w := by
        simpa [gateTargetsZ] using hnoT_g
      have hnoH_r : hCountOn w rest = 0 := hnoH
      have hsupp' : ∀ bs : Bits m, bs.get w ≠ val → (applyQGate (.cnot c t hct) st).amp bs = 0 := by
        intro bs hne
        simp only [applyQGate]
        split
        · exact hsupp (bs.flip t) (by rw [Bits.get_flip_ne bs htw]; exact hne)
        · exact hsupp bs hne
      by_cases hcw : c = w
      · subst hcw
        have hstep : evalQGates (if val then [.x t] else []) st = applyQGate (.cnot c t hct) st := by
          apply QState.ext
          · intro bs
            cases val with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, evalQGates, List.foldl_nil, applyQGate]
              cases hc : bs.get c with
              | false => simp
              | true =>
                have h0 := hsupp bs (by simp [hc])
                have h1 := hsupp (bs.flip t) (by rw [Bits.get_flip_ne bs htw, hc]; decide)
                simp [h0, h1]
            | true =>
              simp only [↓reduceIte, evalQGates, List.foldl_cons, List.foldl_nil, applyQGate]
              cases hc : bs.get c with
              | true => simp
              | false =>
                have h0 := hsupp bs (by simp [hc])
                have h1 := hsupp (bs.flip t) (by rw [Bits.get_flip_ne bs htw, hc]; decide)
                simp [h0, h1]
          · cases val <;> rfl
        have hrec := ih hnoH_r hnoT_r (applyQGate (.cnot c t hct) st) hsupp'
        refine ⟨hrec.1, ?_⟩
        simp only [condGatesOn, ↓reduceIte, Bool.true_and]
        rw [TableauToffoliCore.evalQGates_append, hstep]
        exact hrec.2
      · simp only [condGatesOn, hcw, ↓reduceIte]
        exact ih hnoH_r hnoT_r (applyQGate (.cnot c t hct) st) hsupp'
    | toffoli a b t ha hb =>
      have htw : t ≠ w := by
        simpa [gateTargetsZ] using hnoT_g
      have hnoH_r : hCountOn w rest = 0 := hnoH
      have hsupp' : ∀ bs : Bits m, bs.get w ≠ val →
          (applyQGate (.toffoli a b t ha hb) st).amp bs = 0 := by
        intro bs hne
        simp only [applyQGate]
        split
        · exact hsupp (bs.flip t) (by rw [Bits.get_flip_ne bs htw]; exact hne)
        · exact hsupp bs hne
      by_cases haw : a = w
      · subst haw
        have hstep : evalQGates (if val then (if b = a then [.x t] else [.cnot b t hb]) else []) st =
            applyQGate (.toffoli a b t ha hb) st := by
          apply QState.ext
          · intro bs
            cases val with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, evalQGates, List.foldl_nil, applyQGate]
              cases ha' : bs.get a with
              | false => simp
              | true =>
                have h0 := hsupp bs (by simp [ha'])
                have h1 := hsupp (bs.flip t) (by rw [Bits.get_flip_ne bs htw, ha']; decide)
                cases bs.get b <;> simp [h0, h1]
            | true =>
              by_cases hba : b = a
              · subst hba
                simp only [↓reduceIte, evalQGates, List.foldl_cons, List.foldl_nil, applyQGate]
                cases ha' : bs.get b with
                | true => simp
                | false =>
                  have h0 := hsupp bs (by simp [ha'])
                  have h1 := hsupp (bs.flip t) (by rw [Bits.get_flip_ne bs htw, ha']; decide)
                  simp [h0, h1]
              · simp only [hba, ↓reduceIte, evalQGates, List.foldl_cons, List.foldl_nil, applyQGate]
                cases ha' : bs.get a with
                | true => simp
                | false =>
                  have h0 := hsupp bs (by simp [ha'])
                  have h1 := hsupp (bs.flip t) (by rw [Bits.get_flip_ne bs htw, ha']; decide)
                  cases bs.get b <;> simp [h0, h1]
          · by_cases hba : b = a <;> cases val <;> simp [hba] <;> rfl
        have hrec := ih hnoH_r hnoT_r (applyQGate (.toffoli a b t ha hb) st) hsupp'
        refine ⟨hrec.1, ?_⟩
        simp only [condGatesOn, ↓reduceIte, Bool.true_and]
        rw [TableauToffoliCore.evalQGates_append, hstep]
        exact hrec.2
      · by_cases hbw : b = w
        · subst hbw
          have hstep : evalQGates (if val then [.cnot a t ha] else []) st =
              applyQGate (.toffoli a b t ha hb) st := by
            apply QState.ext
            · intro bs
              cases val with
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, evalQGates, List.foldl_nil, applyQGate]
                cases hb' : bs.get b with
                | false => simp
                | true =>
                  have h0 := hsupp bs (by simp [hb'])
                  have h1 := hsupp (bs.flip t) (by rw [Bits.get_flip_ne bs htw, hb']; decide)
                  cases bs.get a <;> simp [h0, h1]
              | true =>
                simp only [↓reduceIte, evalQGates, List.foldl_cons, List.foldl_nil, applyQGate]
                cases hb' : bs.get b with
                | true => simp
                | false =>
                  have h0 := hsupp bs (by simp [hb'])
                  have h1 := hsupp (bs.flip t) (by rw [Bits.get_flip_ne bs htw, hb']; decide)
                  cases bs.get a <;> simp [h0, h1]
            · cases val <;> rfl
          have hrec := ih hnoH_r hnoT_r (applyQGate (.toffoli a b t ha hb) st) hsupp'
          refine ⟨hrec.1, ?_⟩
          simp only [condGatesOn, haw, ↓reduceIte, Bool.true_and]
          rw [TableauToffoliCore.evalQGates_append, hstep]
          exact hrec.2
        · simp only [condGatesOn, haw, hbw, ↓reduceIte]
          exact ih hnoH_r hnoT_r (applyQGate (.toffoli a b t ha hb) st) hsupp'

/-- Exact H-splitting lemma on a `|0⟩` wire: `H w |ψ⟩ = |ψ⟩ + X w |ψ⟩` (with `+1` hadamard). -/
theorem applyQGate_h_of_zero {m : Nat} (w : Fin m) (st : QState m)
    (h0 : ∀ bs : Bits m, bs.get w = true → st.amp bs = 0) :
    ∀ bs : Bits m,
      (applyQGate (.h w) st).amp bs = st.amp bs + (applyQGate (.x w) st).amp bs := by
  intro bs
  simp only [applyQGate]
  cases hbw : bs.get w with
  | false =>
    have hset0 : bs.set w false = bs := by
      apply Bits.ext; intro i
      by_cases hi : i = w
      · subst hi; rw [Bits.get_set_same, hbw]
      · rw [Bits.get_set_ne bs (Ne.symm hi)]
    have hset1 : bs.set w true = bs.flip w := by
      apply Bits.ext; intro i
      by_cases hi : i = w
      · subst hi; rw [Bits.get_set_same, Bits.get_flip]; simp [hbw]
      · rw [Bits.get_set_ne bs (Ne.symm hi), Bits.get_flip_ne bs (Ne.symm hi)]
    rw [hset0, hset1]
    have hz : st.amp (bs.flip w) = 0 := h0 (bs.flip w) (by rw [Bits.get_flip]; simp [hbw])
    omega
  | true =>
    have hset0 : bs.set w false = bs.flip w := by
      apply Bits.ext; intro i
      by_cases hi : i = w
      · subst hi; rw [Bits.get_set_same, Bits.get_flip]; simp [hbw]
      · rw [Bits.get_set_ne bs (Ne.symm hi), Bits.get_flip_ne bs (Ne.symm hi)]
    have hset1 : bs.set w true = bs := by
      apply Bits.ext; intro i
      by_cases hi : i = w
      · subst hi; rw [Bits.get_set_same, hbw]
      · rw [Bits.get_set_ne bs (Ne.symm hi)]
    rw [hset0, hset1]
    have hz : st.amp bs = 0 := h0 bs hbw
    omega

theorem evalQGates_condGatesOn_split {m : Nat} (w : Fin m) (gs : List (QGate m))
    (h1 : hCountOn w gs = 1)
    (hnoT : ∀ g ∈ gs, gateTargetsZ w g = false)
    (st : QState m)
    (h0 : ∀ bs : Bits m, bs.get w = true → st.amp bs = 0) :
    (∀ bs : Bits m, (evalQGates gs st).amp bs =
      (evalQGates (condGatesOn w false false gs) st).amp bs +
      (evalQGates (condGatesOn w true false gs) st).amp bs) ∧
    DisjointSupport (evalQGates (condGatesOn w false false gs) st)
      (evalQGates (condGatesOn w true false gs) st) := by
  induction gs generalizing st with
  | nil => simp [hCountOn] at h1
  | cons g rest ih =>
    have hnoT_g : gateTargetsZ w g = false := hnoT g (List.Mem.head _)
    have hnoT_r : ∀ g' ∈ rest, gateTargetsZ w g' = false := fun g' hg' => hnoT g' (List.Mem.tail _ hg')
    cases g with
    | h t =>
      by_cases htw : t = w
      · subst htw
        have hnoH_r : hCountOn t rest = 0 := by
          simp only [hCountOn, ↓reduceIte] at h1; omega
        have hsupp0 : ∀ bs : Bits m, bs.get t ≠ false → st.amp bs = 0 := by
          intro bs hne; exact h0 bs (by cases h : bs.get t <;> simp_all)
        have hsupp1 : ∀ bs : Bits m, bs.get t ≠ true → (applyQGate (.x t) st).amp bs = 0 := by
          intro bs hne
          simp only [applyQGate]
          exact h0 (bs.flip t) (by rw [Bits.get_flip]; simp; cases h : bs.get t <;> simp_all)
        have hF := evalQGates_condGatesOn_afterH t false rest hnoH_r hnoT_r st hsupp0
        have hT := evalQGates_condGatesOn_afterH t true rest hnoH_r hnoT_r (applyQGate (.x t) st) hsupp1
        have hsplit : ∀ bs : Bits m, (evalQGates rest (applyQGate (.h t) st)).amp bs =
            (evalQGates rest st).amp bs + (evalQGates rest (applyQGate (.x t) st)).amp bs := by
          have hst : (applyQGate (.h t) st).amp = (addQState st (applyQGate (.x t) st)).amp := by
            funext bs; exact applyQGate_h_of_zero t st h0 bs
          have hlin : ∀ (gs' : List (QGate m)) (s1 s2 : QState m), s1.amp = s2.amp →
              ∀ bs, (evalQGates gs' s1).amp bs = (evalQGates gs' s2).amp bs := by
            intro gs'
            induction gs' with
            | nil => intro s1 s2 hamp bs; exact congrFun hamp bs
            | cons g' tl ihtl =>
              intro s1 s2 hamp bs
              apply ihtl
              funext u
              cases g' <;> simp [applyQGate, hamp]
          intro bs
          rw [hlin rest (applyQGate (.h t) st) (addQState st (applyQGate (.x t) st)) hst bs,
            evalQGates_add, addQState_amp]
        refine ⟨?_, ?_⟩
        · intro bs
          simp only [condGatesOn, ↓reduceIte, Bool.false_eq_true, List.nil_append, List.cons_append]
          change (evalQGates rest (applyQGate (.h t) st)).amp bs =
            (evalQGates (condGatesOn t false true rest) st).amp bs +
            (evalQGates (condGatesOn t true true rest) (applyQGate (.x t) st)).amp bs
          rw [hF.2, hT.2, hsplit bs]
        · intro bs
          simp only [condGatesOn, ↓reduceIte, Bool.false_eq_true, List.nil_append, List.cons_append]
          change (evalQGates (condGatesOn t false true rest) st).amp bs = 0 ∨
            (evalQGates (condGatesOn t true true rest) (applyQGate (.x t) st)).amp bs = 0
          rw [hF.2, hT.2]
          cases hbt : bs.get t with
          | false => exact Or.inr (hT.1 bs (by simp [hbt]))
          | true => exact Or.inl (hF.1 bs (by simp [hbt]))
      · have h1_r : hCountOn w rest = 1 := by simpa [hCountOn, htw] using h1
        have h0' : ∀ bs : Bits m, bs.get w = true → (applyQGate (.h t) st).amp bs = 0 := by
          intro bs hbw
          simp only [applyQGate]
          have ha := h0 (bs.set t false) (by rw [Bits.get_set_ne bs htw]; exact hbw)
          have hb := h0 (bs.set t true) (by rw [Bits.get_set_ne bs htw]; exact hbw)
          split <;> simp [ha, hb]
        simp only [condGatesOn, htw, ↓reduceIte]
        exact ih h1_r hnoT_r (applyQGate (.h t) st) h0'
    | x t =>
      have htw : t ≠ w := by simpa [gateTargetsZ] using hnoT_g
      have h0' : ∀ bs : Bits m, bs.get w = true → (applyQGate (.x t) st).amp bs = 0 := by
        intro bs hbw; simp only [applyQGate]
        exact h0 (bs.flip t) (by rw [Bits.get_flip_ne bs htw]; exact hbw)
      simp only [condGatesOn]
      exact ih h1 hnoT_r (applyQGate (.x t) st) h0'
    | cnot c t hct =>
      have htw : t ≠ w := by simpa [gateTargetsZ] using hnoT_g
      have h0' : ∀ bs : Bits m, bs.get w = true → (applyQGate (.cnot c t hct) st).amp bs = 0 := by
        intro bs hbw; simp only [applyQGate]
        split
        · exact h0 (bs.flip t) (by rw [Bits.get_flip_ne bs htw]; exact hbw)
        · exact h0 bs hbw
      by_cases hcw : c = w
      · subst hcw
        have hid : applyQGate (.cnot c t hct) st = st := by
          apply QState.ext
          · intro bs; simp only [applyQGate]
            cases hc : bs.get c with
            | false => simp
            | true =>
              have ha := h0 bs hc
              have hb := h0 (bs.flip t) (by rw [Bits.get_flip_ne bs htw]; exact hc)
              simp [ha, hb]
          · rfl
        simp only [condGatesOn, ↓reduceIte, Bool.false_and, Bool.false_eq_true, List.nil_append]
        change (∀ bs, (evalQGates rest (applyQGate (.cnot c t hct) st)).amp bs =
            (evalQGates (condGatesOn c false false rest) st).amp bs +
            (evalQGates (condGatesOn c true false rest) st).amp bs) ∧ _
        rw [hid]
        exact ih h1 hnoT_r st h0
      · simp only [condGatesOn, hcw, ↓reduceIte]
        exact ih h1 hnoT_r (applyQGate (.cnot c t hct) st) h0'
    | toffoli a b t ha hb =>
      have htw : t ≠ w := by simpa [gateTargetsZ] using hnoT_g
      have h0' : ∀ bs : Bits m, bs.get w = true →
          (applyQGate (.toffoli a b t ha hb) st).amp bs = 0 := by
        intro bs hbw; simp only [applyQGate]
        split
        · exact h0 (bs.flip t) (by rw [Bits.get_flip_ne bs htw]; exact hbw)
        · exact h0 bs hbw
      by_cases haw : a = w
      · subst haw
        have hid : applyQGate (.toffoli a b t ha hb) st = st := by
          apply QState.ext
          · intro bs; simp only [applyQGate]
            cases ha' : bs.get a with
            | false => simp
            | true =>
              have h1' := h0 bs ha'
              have h2' := h0 (bs.flip t) (by rw [Bits.get_flip_ne bs htw]; exact ha')
              cases bs.get b <;> simp [h1', h2']
          · rfl
        simp only [condGatesOn, ↓reduceIte, Bool.false_and, Bool.false_eq_true, List.nil_append]
        change (∀ bs, (evalQGates rest (applyQGate (.toffoli a b t ha hb) st)).amp bs =
            (evalQGates (condGatesOn a false false rest) st).amp bs +
            (evalQGates (condGatesOn a true false rest) st).amp bs) ∧ _
        rw [hid]
        exact ih h1 hnoT_r st h0
      · by_cases hbw : b = w
        · subst hbw
          have hid : applyQGate (.toffoli a b t ha hb) st = st := by
            apply QState.ext
            · intro bs; simp only [applyQGate]
              cases hb' : bs.get b with
              | false => simp
              | true =>
                have h1' := h0 bs hb'
                have h2' := h0 (bs.flip t) (by rw [Bits.get_flip_ne bs htw]; exact hb')
                cases bs.get a <;> simp [h1', h2']
            · rfl
          simp only [condGatesOn, haw, ↓reduceIte, Bool.false_and, Bool.false_eq_true, List.nil_append]
          change (∀ bs, (evalQGates rest (applyQGate (.toffoli a b t ha hb) st)).amp bs =
              (evalQGates (condGatesOn b false false rest) st).amp bs +
              (evalQGates (condGatesOn b true false rest) st).amp bs) ∧ _
          rw [hid]
          exact ih h1 hnoT_r st h0
        · simp only [condGatesOn, haw, hbw, ↓reduceIte]
          exact ih h1 hnoT_r (applyQGate (.toffoli a b t ha hb) st) h0'

/-- **EXACT ZERO-CROSS-TERM ACCEPTANCE WEIGHT FOR SINGLE SAFE Z-SPLIT WIRE.** -/
theorem condCircuitOn_acceptWeight {n : Nat} (c : QuantumCircuit n)
    (w : Fin (n + c.ancillas)) (hw : isSafeSplitWire c w = true) (x : Bits n) :
    acceptWeight (runQuantum c x) c.output =
      acceptWeight (runQuantum (condCircuitOn c w false) x) c.output +
      acceptWeight (runQuantum (condCircuitOn c w true) x) c.output := by
  simp only [isSafeSplitWire, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.not_eq_true'] at hw
  rcases hw with ⟨⟨⟨hlt, _hne⟩, hh1⟩, hnoT⟩
  have h0 : ∀ bs : Bits (n + c.ancillas), bs.get w = true →
      (basisState (x.padZeros c.ancillas)).amp bs = 0 := by
    intro bs hbw
    simp only [basisState]
    split
    · rename_i heq; subst heq
      have := padZeros_get_lt x c.ancillas w hlt
      simp [this] at hbw
    · rfl
  have hsp := evalQGates_condGatesOn_split w c.gates hh1 hnoT (basisState (x.padZeros c.ancillas)) h0
  have hsum : acceptWeight (runQuantum c x) c.output =
      acceptWeight (addQState (evalQGates (condGatesOn w false false c.gates) (basisState (x.padZeros c.ancillas)))
        (evalQGates (condGatesOn w true false c.gates) (basisState (x.padZeros c.ancillas)))) c.output := by
    unfold acceptWeight
    congr 1
    funext bs
    rw [addQState_amp]
    change (if bs.get c.output = true then ((evalQGates c.gates (basisState (x.padZeros c.ancillas))).amp bs).natAbs ^ 2 else 0) = _
    rw [hsp.1 bs]
  rw [hsum]
  exact acceptWeight_add_of_disjoint hsp.2 c.output

theorem condCircuitOn_hadamards {n : Nat} (c : QuantumCircuit n)
    (w : Fin (n + c.ancillas)) (val : Bool) (hw : isSafeSplitWire c w = true) (x : Bits n) :
    (runQuantum (condCircuitOn c w val) x).hadamards + 1 = (runQuantum c x).hadamards := by
  simp only [isSafeSplitWire, Bool.and_eq_true, decide_eq_true_eq] at hw
  have hh1 : hCountOn w c.gates = 1 := hw.1.2
  rw [runQuantum_hadamards_eq_hCount, runQuantum_hadamards_eq_hCount]
  have h := condGatesOn_hCount w val false c.gates
  simpa [condCircuitOn, hh1] using h

/-- Exact integer expectation sum over a list of Clifford branches:
    `∑_{b ∈ brs} -evalPauliBasis (backConj b.gates (pauliZ b.output)) (x.padZeros b.ancillas)`. -/
def stabSplitSimExp {n : Nat} (brs : List (QuantumCircuit n)) (x : Bits n) : Int :=
  (brs.map (fun b => -evalPauliBasis (backConj b.gates (pauliZ b.output)) (x.padZeros b.ancillas))).sum

/-- Exact single-Clifford-branch acceptance-weight relation:
    `2 * acceptWeight(b, x) = 2^h * (1 - evalPauliBasis (backConj b.gates (pauliZ b.output)) (x.padZeros b.ancillas))`. -/
theorem pauliExp_evalQGates_toffoliFree {m : Nat} (gs : List (QGate m))
    (ht : toffoliCount gs = 0) (p : Pauli m) (st : QState m) :
    pauliExp p (evalQGates gs st).amp =
      ((2 ^ hCount gs : Nat) : Int) * pauliExp (backConj gs p) st.amp := by
  induction gs generalizing p st with
  | nil =>
    simp [evalQGates, hCount, backConj]
  | cons g rest ih =>
    have ht_rest : toffoliCount rest = 0 := by
      cases g <;> simp [toffoliCount] at ht ⊢ <;> omega
    have hstep := pauliExp_conjGateBranch g (backConj rest p) st.amp
    have hg : toffoliCount [g] = 0 := by
      cases g <;> simp [toffoliCount] at ht ⊢
    change pauliExp p (evalQGates rest (applyQGate g st)).amp = _
    rw [ih ht_rest p (applyQGate g st)]
    have hamp : (applyQGate g st).amp = gateAmp g st.amp := by
      cases g <;> rfl
    rw [hamp]
    have hbc : backConj (g :: rest) p = conjGate g (backConj rest p) := by
      simp [backConj, List.reverse_cons, List.foldl_append]
    cases g with
    | x t =>
      simp only [gateScaleT, gateScaleH, conjGateBranch, obsExp, Int.one_mul, Int.add_zero] at hstep
      simp only [hCount]
      rw [hbc, hstep]
    | cnot c t hct =>
      simp only [gateScaleT, gateScaleH, conjGateBranch, obsExp, Int.one_mul, Int.add_zero] at hstep
      simp only [hCount]
      rw [hbc, hstep]
    | h t =>
      simp only [gateScaleT, gateScaleH, conjGateBranch, obsExp, Int.one_mul, Int.add_zero] at hstep
      simp only [hCount, Nat.pow_add, Nat.pow_one, Int.natCast_mul]
      rw [hbc, hstep]
      grind
    | toffoli _ _ _ _ _ =>
      simp [toffoliCount] at ht

theorem clifford_two_acceptWeight_eq {n : Nat} (b : QuantumCircuit n)
    (ht : toffoliCount b.gates = 0) (x : Bits n) :
    2 * (acceptWeight (runQuantum b x) b.output : Int) =
      ((2 ^ hCount b.gates : Nat) : Int) *
        (1 - evalPauliBasis (backConj b.gates (pauliZ b.output)) (x.padZeros b.ancillas)) := by
  have hnorm : stateNormSq (runQuantum b x) = 2 ^ hCount b.gates := by
    rw [← runQuantum_hadamards_eq_hCount b x]
    exact stateNormSq_runQuantum b x
  have hpauli := pauliExp_pauliZ (runQuantum b x) b.output
  have hconj : pauliExp (pauliZ b.output) (runQuantum b x).amp =
      ((2 ^ hCount b.gates : Nat) : Int) *
        evalPauliBasis (backConj b.gates (pauliZ b.output)) (x.padZeros b.ancillas) := by
    have h1 := pauliExp_evalQGates_toffoliFree b.gates ht (pauliZ b.output) (basisState (x.padZeros b.ancillas))
    rw [pauliExp_basisState] at h1
    exact h1
  rw [hnorm] at hpauli
  rw [hconj] at hpauli
  grind

/-- Whether a list of split wires `ws` is a valid pairwise-distinct list of safe Z-split wires. -/
def isSafeSplitList {n : Nat} (c : QuantumCircuit n) (ws : List (Fin (n + c.ancillas))) : Bool :=
  ws.Nodup && ws.all (isSafeSplitWire c)

theorem hCountOn_condGatesOn_ne {m : Nat} {w u : Fin m} (hne : u ≠ w) (val seenH : Bool)
    (gs : List (QGate m)) :
    hCountOn u (condGatesOn w val seenH gs) = hCountOn u gs := by
  induction gs generalizing seenH with
  | nil => rfl
  | cons g rest ih =>
    cases g with
    | h t =>
      simp only [condGatesOn]
      by_cases htw : t = w
      · subst htw
        simp only [↓reduceIte, hCountOn, hne.symm]
        cases val <;> simp [hCountOn, ih true]
      · simp only [htw, ↓reduceIte, hCountOn, ih seenH]
    | x t => simp [condGatesOn, hCountOn, ih seenH]
    | cnot c t hct =>
      simp only [condGatesOn]
      by_cases hcw : c = w
      · simp only [hcw, ↓reduceIte]
        cases seenH <;> cases val <;> simp [hCountOn, ih]
      · simp only [hcw, ↓reduceIte, hCountOn, ih seenH]
    | toffoli a b t ha hb =>
      simp only [condGatesOn]
      by_cases haw : a = w
      · simp only [haw, ↓reduceIte]
        by_cases hbw : b = w <;> cases seenH <;> cases val <;> simp [hbw, hCountOn, ih]
      · simp only [haw, ↓reduceIte]
        by_cases hbw : b = w
        · simp only [hbw, ↓reduceIte]
          cases seenH <;> cases val <;> simp [hCountOn, ih]
        · simp only [hbw, ↓reduceIte, hCountOn, ih seenH]

theorem gateTargetsZ_condGatesOn_ne {m : Nat} {w u : Fin m} (hne : u ≠ w) (val seenH : Bool)
    (gs : List (QGate m)) (hnoT : ∀ g ∈ gs, gateTargetsZ u g = false) :
    ∀ g ∈ condGatesOn w val seenH gs, gateTargetsZ u g = false := by
  induction gs generalizing seenH with
  | nil => intro g hg; cases hg
  | cons g rest ih =>
    have hnoT_g : gateTargetsZ u g = false := hnoT g (List.Mem.head _)
    have hnoT_r : ∀ g' ∈ rest, gateTargetsZ u g' = false := fun g' hg' => hnoT g' (List.Mem.tail _ hg')
    cases g with
    | h t =>
      simp only [condGatesOn]
      by_cases htw : t = w
      · subst htw
        simp only [↓reduceIte]
        intro g' hg'
        rw [List.mem_append] at hg'
        rcases hg' with hg1 | hg2
        · cases val with
          | false => cases hg1
          | true =>
            simp only [↓reduceIte, List.mem_singleton] at hg1; subst hg1
            simp [gateTargetsZ, hne.symm]
        · exact ih true hnoT_r g' hg2
      · simp only [htw, ↓reduceIte, List.mem_cons]
        intro g' hg'
        rcases hg' with rfl | hg'
        · rfl
        · exact ih seenH hnoT_r g' hg'
    | x t =>
      simp only [condGatesOn, List.mem_cons]
      intro g' hg'
      rcases hg' with rfl | hg'
      · exact hnoT_g
      · exact ih seenH hnoT_r g' hg'
    | cnot c t hct =>
      simp only [condGatesOn]
      by_cases hcw : c = w
      · simp only [hcw, ↓reduceIte]
        intro g' hg'
        rw [List.mem_append] at hg'
        rcases hg' with hg1 | hg2
        · cases seenH <;> cases val
          · cases hg1
          · cases hg1
          · cases hg1
          · simp only [Bool.and_true, ↓reduceIte, List.mem_singleton] at hg1
            subst hg1; simpa [gateTargetsZ] using hnoT_g
        · exact ih seenH hnoT_r g' hg2
      · simp only [hcw, ↓reduceIte, List.mem_cons]
        intro g' hg'
        rcases hg' with rfl | hg'
        · exact hnoT_g
        · exact ih seenH hnoT_r g' hg'
    | toffoli a b t ha hb =>
      simp only [condGatesOn]
      by_cases haw : a = w
      · simp only [haw, ↓reduceIte]
        intro g' hg'
        rw [List.mem_append] at hg'
        rcases hg' with hg1 | hg2
        · cases seenH <;> cases val
          · cases hg1
          · cases hg1
          · cases hg1
          · by_cases hbw : b = w
            · simp only [hbw, Bool.and_true, ↓reduceIte, List.mem_singleton] at hg1
              subst hg1; simpa [gateTargetsZ] using hnoT_g
            · simp only [hbw, Bool.and_true, ↓reduceIte, List.mem_singleton] at hg1
              subst hg1; simpa [gateTargetsZ] using hnoT_g
        · exact ih seenH hnoT_r g' hg2
      · simp only [haw, ↓reduceIte]
        by_cases hbw : b = w
        · simp only [hbw, ↓reduceIte]
          intro g' hg'
          rw [List.mem_append] at hg'
          rcases hg' with hg1 | hg2
          · cases seenH <;> cases val
            · cases hg1
            · cases hg1
            · cases hg1
            · simp only [Bool.and_true, ↓reduceIte, List.mem_singleton] at hg1
              subst hg1; simpa [gateTargetsZ] using hnoT_g
          · exact ih seenH hnoT_r g' hg2
        · simp only [hbw, ↓reduceIte, List.mem_cons]
          intro g' hg'
          rcases hg' with rfl | hg'
          · exact hnoT_g
          · exact ih seenH hnoT_r g' hg'

theorem isSafeSplitWire_condCircuitOn_ne {n : Nat} (c : QuantumCircuit n)
    {w u : Fin (n + c.ancillas)} (hne : u ≠ w) (val : Bool)
    (hu : isSafeSplitWire c u = true) :
    isSafeSplitWire (condCircuitOn c w val) u = true := by
  simp only [isSafeSplitWire, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.not_eq_true'] at hu ⊢
  rcases hu with ⟨⟨⟨hlt, hneOut⟩, hh1⟩, hnoT⟩
  refine ⟨⟨⟨hlt, hneOut⟩, ?_⟩, ?_⟩
  · simpa [condCircuitOn, hCountOn_condGatesOn_ne hne val false c.gates] using hh1
  · exact gateTargetsZ_condGatesOn_ne hne val false c.gates hnoT

/-- **EXACT MULTI-WIRE ZERO-CROSS-TERM ACCEPTANCE WEIGHT & HADAMARD INVARIANT.** -/
theorem condBranches_acceptWeight_and_hCount {n : Nat} (c : QuantumCircuit n)
    (ws : List (Fin (n + c.ancillas))) (hws : ws.Nodup)
    (hsafe : ∀ w ∈ ws, isSafeSplitWire c w = true) (x : Bits n) :
    acceptWeight (runQuantum c x) c.output =
      ((condBranches c ws).map (fun b => acceptWeight (runQuantum b x) b.output)).sum ∧
    (∀ b ∈ condBranches c ws, hCount b.gates + ws.length = hCount c.gates) := by
  have haux : ∀ (ws : List (Fin (n + c.ancillas))) (gs : List (QGate (n + c.ancillas))),
      ws.Nodup →
      (∀ w ∈ ws, isSafeSplitWire ⟨c.ancillas, gs, c.output⟩ w = true) →
      acceptWeight (runQuantum ⟨c.ancillas, gs, c.output⟩ x) c.output =
        ((condGatesBranches gs ws).map (fun gs' =>
          acceptWeight (runQuantum ⟨c.ancillas, gs', c.output⟩ x) c.output)).sum ∧
      (∀ gs' ∈ condGatesBranches gs ws, hCount gs' + ws.length = hCount gs) := by
    intro ws
    induction ws with
    | nil =>
      intro gs _ _
      simp [condGatesBranches]
    | cons w rest ih =>
      intro gs hnd hsf
      cases hnd with
      | cons hwNotIn hndRest =>
        have hwSafe : isSafeSplitWire ⟨c.ancillas, gs, c.output⟩ w = true :=
          hsf w (List.Mem.head _)
        have hrestSafeF : ∀ u ∈ rest,
            isSafeSplitWire ⟨c.ancillas, condGatesOn w false false gs, c.output⟩ u = true := by
          intro u hu
          have hne : u ≠ w := (hwNotIn u hu).symm
          exact isSafeSplitWire_condCircuitOn_ne ⟨c.ancillas, gs, c.output⟩ hne false
            (hsf u (List.Mem.tail _ hu))
        have hrestSafeT : ∀ u ∈ rest,
            isSafeSplitWire ⟨c.ancillas, condGatesOn w true false gs, c.output⟩ u = true := by
          intro u hu
          have hne : u ≠ w := (hwNotIn u hu).symm
          exact isSafeSplitWire_condCircuitOn_ne ⟨c.ancillas, gs, c.output⟩ hne true
            (hsf u (List.Mem.tail _ hu))
        have hF := ih (condGatesOn w false false gs) hndRest hrestSafeF
        have hT := ih (condGatesOn w true false gs) hndRest hrestSafeT
        have hsp := condCircuitOn_acceptWeight ⟨c.ancillas, gs, c.output⟩ w hwSafe x
        have hh1 : hCountOn w gs = 1 := by
          simp only [isSafeSplitWire, Bool.and_eq_true, decide_eq_true_eq] at hwSafe
          exact hwSafe.1.2
        have hhF : hCount (condGatesOn w false false gs) + 1 = hCount gs := by
          simpa [hh1] using condGatesOn_hCount w false false gs
        have hhT : hCount (condGatesOn w true false gs) + 1 = hCount gs := by
          simpa [hh1] using condGatesOn_hCount w true false gs
        constructor
        · simp only [condGatesBranches, List.map_append, List.sum_append]
          rw [← hF.1, ← hT.1]
          exact hsp
        · intro gs' hmem
          simp only [condGatesBranches, List.mem_append, List.length_cons] at hmem ⊢
          rcases hmem with hmemF | hmemT
          · have := hF.2 gs' hmemF; omega
          · have := hT.2 gs' hmemT; omega
  have h := haux ws c.gates hws hsafe
  refine ⟨?_, ?_⟩
  · unfold condBranches; rw [List.map_map]; exact h.1
  · intro b hb
    simp only [condBranches, List.mem_map] at hb
    rcases hb with ⟨gs', hgs', rfl⟩
    exact h.2 gs' hgs'

/-- **EXACT BQP DECISION VIA SUM OF `2^s` GOTTESMAN–KNILL CLIFFORD BRANCHES.**
    When every branch in `condBranches c ws` is Toffoli-free (Clifford):
    - `accepts (runQuantum c x) c.output → stabSplitSimExp (condBranches c ws) x > 0`,
    - `rejects (runQuantum c x) c.output → stabSplitSimExp (condBranches c ws) x < 0`. -/
theorem stabSplitSimExp_accept_reject {n : Nat} (c : QuantumCircuit n)
    (ws : List (Fin (n + c.ancillas))) (hws : ws.Nodup)
    (hsafe : ∀ w ∈ ws, isSafeSplitWire c w = true)
    (hcliff : ∀ b ∈ condBranches c ws, toffoliCount b.gates = 0)
    (x : Bits n) :
    (accepts (runQuantum c x) c.output → stabSplitSimExp (condBranches c ws) x > 0) ∧
    (rejects (runQuantum c x) c.output → stabSplitSimExp (condBranches c ws) x < 0) := by
  have hAW := condBranches_acceptWeight_and_hCount c ws hws hsafe x
  have hsumEq :
      2 * (acceptWeight (runQuantum c x) c.output : Int) =
        ((2 ^ (hCount c.gates - ws.length) : Nat) : Int) *
          (((condBranches c ws).length : Int) + stabSplitSimExp (condBranches c ws) x) := by
    have hbrs : ∀ (l : List (QuantumCircuit n)),
        (∀ b ∈ l, toffoliCount b.gates = 0) →
        (∀ b ∈ l, hCount b.gates = hCount c.gates - ws.length) →
        2 * ((l.map (fun b => acceptWeight (runQuantum b x) b.output)).sum : Int) =
          ((2 ^ (hCount c.gates - ws.length) : Nat) : Int) *
            ((l.length : Int) + stabSplitSimExp l x) := by
      intro l
      induction l with
      | nil => intro _ _; simp [stabSplitSimExp]
      | cons b rest ih =>
        intro hcl hh
        have hbcl := hcl b (List.Mem.head _)
        have hbh := hh b (List.Mem.head _)
        have hrec := ih (fun b' hb' => hcl b' (List.Mem.tail _ hb'))
          (fun b' hb' => hh b' (List.Mem.tail _ hb'))
        have h1 := clifford_two_acceptWeight_eq b hbcl x
        rw [hbh] at h1
        simp only [List.map_cons, List.sum_cons, Int.natCast_add, List.length_cons,
          stabSplitSimExp] at hrec ⊢
        grind
    rw [hAW.1]
    apply hbrs (condBranches c ws) hcliff
    intro b hb
    have := hAW.2 b hb
    omega
  have hlen : (condBranches c ws).length = 2 ^ ws.length := condBranches_length c ws
  have hh_ge : ws.length ≤ hCount c.gates := by
    cases hbrs : condBranches c ws with
    | nil =>
      have h0 := congrArg List.length hbrs
      rw [hlen, List.length_nil] at h0
      have : 0 < 2 ^ ws.length := Nat.pow_pos (by decide)
      omega
    | cons b _ =>
      have := hAW.2 b (hbrs ▸ List.Mem.head _)
      omega
  have hpow : (2 ^ (hCount c.gates - ws.length) : Nat) * (2 ^ ws.length : Nat) =
      2 ^ (runQuantum c x).hadamards := by
    rw [runQuantum_hadamards_eq_hCount, ← Nat.pow_add, Nat.sub_add_cancel hh_ge]
  have hposA : (0 : Int) < ((2 ^ (hCount c.gates - ws.length) : Nat) : Int) := by
    exact_mod_cast Nat.pow_pos (a := 2) (n := hCount c.gates - ws.length) (by decide)
  have hposB : (0 : Int) < ((2 ^ ws.length : Nat) : Int) := by
    exact_mod_cast Nat.pow_pos (a := 2) (n := ws.length) (by decide)
  rw [hlen] at hsumEq
  constructor
  · intro hacc
    unfold accepts at hacc
    have haccI : 3 * (acceptWeight (runQuantum c x) c.output : Int) ≥
        2 * ((2 ^ (runQuantum c x).hadamards : Nat) : Int) := by exact_mod_cast hacc
    rw [← hpow, Int.natCast_mul] at haccI
    have hmul : ((2 ^ (hCount c.gates - ws.length) : Nat) : Int) *
        (3 * stabSplitSimExp (condBranches c ws) x - ((2 ^ ws.length : Nat) : Int)) ≥ 0 := by
      grind
    have hdiff : 3 * stabSplitSimExp (condBranches c ws) x - ((2 ^ ws.length : Nat) : Int) ≥ 0 :=
      if h : 3 * stabSplitSimExp (condBranches c ws) x - ((2 ^ ws.length : Nat) : Int) ≥ 0 then h
      else False.elim (by
        have hneg : ((2 ^ (hCount c.gates - ws.length) : Nat) : Int) *
            (3 * stabSplitSimExp (condBranches c ws) x - ((2 ^ ws.length : Nat) : Int)) < 0 :=
          Int.mul_neg_of_pos_of_neg hposA (by omega)
        omega)
    omega
  · intro hrej
    unfold rejects at hrej
    have hrejI : 3 * (acceptWeight (runQuantum c x) c.output : Int) ≤
        ((2 ^ (runQuantum c x).hadamards : Nat) : Int) := by exact_mod_cast hrej
    rw [← hpow, Int.natCast_mul] at hrejI
    have hmul : ((2 ^ (hCount c.gates - ws.length) : Nat) : Int) *
        (3 * stabSplitSimExp (condBranches c ws) x + ((2 ^ ws.length : Nat) : Int)) ≤ 0 := by
      grind
    have hsum : 3 * stabSplitSimExp (condBranches c ws) x + ((2 ^ ws.length : Nat) : Int) ≤ 0 :=
      if h : 3 * stabSplitSimExp (condBranches c ws) x + ((2 ^ ws.length : Nat) : Int) ≤ 0 then h
      else False.elim (by
        have hpos : ((2 ^ (hCount c.gates - ws.length) : Nat) : Int) *
            (3 * stabSplitSimExp (condBranches c ws) x + ((2 ^ ws.length : Nat) : Int)) > 0 :=
          Int.mul_pos hposA (by omega)
        omega)
    omega

end StabRankCore
end PvsBQP
