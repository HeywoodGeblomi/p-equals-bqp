import CDPS
import WidenedCDP
import MatchgateCore

/-!
# MaxCDPS: the grand union of Complete Decision Procedure Systems

"Max CDPs instantiating": this file plugs every complete fragment proved so far on this
branch into the χ-bit interface `CDPS` from `CDPS.lean`, and joins them into one grand
union `maxCDPS`.

**New instances** (each cites existing theorems; nothing is reproved):
* `classicalThenCliffordCDPS`: no Toffoli at or after the first Hadamard (`WidenedCDP.lean`).
* `constHadamardCDPS`: Hadamard count bounded by a constant (`WidenedCDP.lean`).
* `constToffoliCDPS`: Toffoli count bounded by a constant (`WidenedCDP.lean`).
* `hFreeCDPS`: syntactically H-free families (`HFreeTwoSided.lean`).
* `widenedCDPS`: the widened union of the first three.

Together with the four pillars and their union already in `CDPS.lean`, that makes ten
instances. All of them record the threshold `2/3` and none takes a bounded-error promise.

**Grand union.** `maxCDPS` is `CDPS.union` of `fullPillarCDPS`, `widenedCDPS` and
`hFreeCDPS`. `maxCDPS_sound` and `maxCDPS_decides_uniformP_both_ways` give its verdict
commitment and its exactness on its fragment.

**Strict coverage.** Seven components are strictly necessary: each has a concrete family
that it accepts and that every other component rejects (`maxCDPS_strict_*`, checked by
`rfl`): Cutwidth, SymSubspace, Matchgate, StabRank, classical-then-Clifford,
constant-Hadamard, constant-Toffoli. The H-free fragment is **subsumed**: every H-free
family is classical-then-Clifford (`isClassicalThenClifford_of_isHFree`), so it adds no
coverage (`hFreeCDPS_subsumed`). It is kept as an instance because it is a legitimate CDPS.

**Forbidden inference.** `cwCounterexample` is H-free, so the grand union now *accepts* it
and it can no longer witness the forbidden reading. Instead `maxRejectWitness` (a
polynomially repeated Toffoli-then-H loop, whose output wire is an untouched ancilla, so
it always rejects) is rejected by `maxCDPS` yet has induced language in `UniformP`.
Hence `not_maxCDPS_rejectImpliesNotUniformP`.

Honest caveat: completeness is per fragment. A `false` verdict from `maxCDPS` means the
family is outside the union of these fragments, **not** that its language is outside `P`.
`P` vs `BQP` stays open.
-/

namespace PvsBQP
namespace FalsifierDSL

open MatchgateCore

/-! ## 1. New instances -/

/-- Classical-then-Clifford fragment as a CDPS. -/
def classicalThenCliffordCDPS : CDPS :=
  CDPS.ofChecker isClassicalThenClifford classicalThenClifford_in_uniformP
    classicalThenClifford_decides_uniformP_both_ways

/-- Constant-Hadamard fragment as a CDPS. -/
def constHadamardCDPS : CDPS :=
  CDPS.ofChecker isConstHadamard constHadamard_in_uniformP
    constHadamard_decides_uniformP_both_ways

/-- Constant-Toffoli fragment as a CDPS. -/
def constToffoliCDPS : CDPS :=
  CDPS.ofChecker isConstToffoli constToffoli_in_uniformP
    constToffoli_decides_uniformP_both_ways

/-- Widened union (classical-then-Clifford ∪ constant-Hadamard ∪ constant-Toffoli) as a CDPS. -/
def widenedCDPS : CDPS :=
  CDPS.ofChecker decideWidenedCDP decideWidenedCDP_in_uniformP
    widenedCDP_decides_uniformP_both_ways

/-- The widened union instance decides exactly as the nested union of its three fragments. -/
theorem widenedCDPS_decide_eq_components (d : GenFam) :
    widenedCDPS.decide d =
      ((classicalThenCliffordCDPS.union constHadamardCDPS).union constToffoliCDPS).decide d :=
  rfl

/-- Bridging lemma: the H-free both-ways theorem, restated with the checker as hypothesis
    in the shape `CDPS.ofChecker` expects (`decideHFreeUniformP` is `isHFree`). -/
theorem hFree_decides_uniformP_both_ways_bridge (d : GenFam) (hd : isHFree d = true) :
    isHFree d = true ↔ UniformP d.inducedLang :=
  hFree_fragment_decides_uniformP_both_ways d hd

/-- H-free fragment as a CDPS. -/
def hFreeCDPS : CDPS :=
  CDPS.ofChecker isHFree hFree_inducedLang_in_uniformP
    hFree_decides_uniformP_both_ways_bridge

/-! ## 2. Grand union -/

/-- The grand union: 4 pillars ∪ widened fragments ∪ H-free fragment. -/
def maxCDPS : CDPS :=
  (fullPillarCDPS.union widenedCDPS).union hFreeCDPS

/-- The grand union's verdict, unfolded. -/
theorem maxCDPS_decide_eq (d : GenFam) :
    maxCDPS.decide d = ((decideFullPillarCDP d || decideWidenedCDP d) || isHFree d) := rfl

/-- The grand union decides exactly as the nested union of all eight components. -/
theorem maxCDPS_decide_eq_components (d : GenFam) :
    maxCDPS.decide d =
      (((((((cutwidthCDPS.union symSubspaceCDPS).union matchgateCDPS).union stabRankCDPS).union
        classicalThenCliffordCDPS).union constHadamardCDPS).union constToffoliCDPS).union
        hFreeCDPS).decide d := by
  simp only [maxCDPS, CDPS.union, fullPillarCDPS, CDPS.ofChecker, widenedCDPS, hFreeCDPS,
    cutwidthCDPS, symSubspaceCDPS, matchgateCDPS, stabRankCDPS, classicalThenCliffordCDPS,
    constHadamardCDPS, constToffoliCDPS, decideFullPillarCDP, decideWidenedCDP,
    Bool.or_assoc]

/-- χ (1) commitment: a `true` verdict of the grand union certifies `UniformP`. -/
theorem maxCDPS_sound (d : GenFam) (h : maxCDPS.decide d = true) :
    UniformP d.inducedLang :=
  maxCDPS.sound d h

/-- Both ways on the grand-union fragment. -/
theorem maxCDPS_decides_uniformP_both_ways (d : GenFam) (hd : maxCDPS.fragment d) :
    maxCDPS.decide d = true ↔ UniformP d.inducedLang :=
  maxCDPS.bothWays d hd

/-- The grand union records the `2/3` threshold. -/
theorem maxCDPS_threshold : maxCDPS.threshold = (2, 3) :=
  maxCDPS.threshold_eq

/-! ## 3. The H-free fragment is subsumed by classical-then-Clifford -/

theorem absH_flatMap_raw_zero (body : List RawGateGen)
    (h : body.all RawGateGen.isHFree = true) : absH (bodyAbsRaw body) = 0 := by
  induction body with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    have hg : absH g.abs = 0 := by
      cases g with
      | h t => simp [RawGateGen.isHFree] at h
      | x t => rfl
      | cnot c t => rfl
      | toffoli a b c => rfl
    have hi := ih h.2
    simp only [bodyAbsRaw, List.flatMap_cons, absH_append] at hi ⊢
    rw [hg]
    simpa using hi

theorem absH_flatMap_mg_zero (ops : List MatchgateGen)
    (h : ops.all MatchgateGen.isHFree = true) : absH (bodyAbsMG ops) = 0 := by
  induction ops with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    have hg : absH g.abs = 0 := by
      cases g with
      | mgX j => rfl
      | _ => simp [MatchgateGen.isHFree] at h
    have hi := ih h.2
    simp only [bodyAbsMG, List.flatMap_cons, absH_append] at hi ⊢
    rw [hg]
    simpa using hi

theorem absPostHT_eq_zero_of_absH_zero (a : List GAbs) (h : absH a = 0) :
    absPostHT a = 0 := by
  induction a with
  | nil => rfl
  | cons g gs ih =>
    cases g with
    | h => simp [absH] at h
    | toff =>
      have hi := ih h
      simpa [absPostHT, absSplit, absT] using hi
    | oth =>
      have hi := ih h
      simpa [absPostHT, absSplit, absT] using hi

theorem loopPostOK_of_absH_zero (iters : PolySpec) (b : List GAbs) (h : absH b = 0) :
    loopPostOK iters b = true := by
  simp [loopPostOK, absPostHT_eq_zero_of_absH_zero b h, h]

/-- An H-free block never contains a Hadamard, in the widened summary's sense. -/
theorem summ_noH_of_isHFree (b : GenBlock) (h : b.isHFree = true) : b.summ.noH = true := by
  cases b with
  | matchgateLoop iters ops =>
    simp only [GenBlock.summ, decide_eq_true_eq]
    exact absH_flatMap_mg_zero ops h
  | windowedLoop iters s w body =>
    simp only [GenBlock.summ, decide_eq_true_eq]
    exact absH_flatMap_raw_zero body h
  | rawLoop iters body =>
    simp only [GenBlock.summ, decide_eq_true_eq]
    exact absH_flatMap_raw_zero body h
  | stabSplitLoop iters sw body =>
    simp only [GenBlock.isHFree, Bool.and_eq_true] at h
    simp only [GenBlock.summ, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h.1, absH_flatMap_raw_zero body h.2⟩
  | symSeq ops => simp [GenBlock.isHFree] at h
  | excSeq ops => simp [GenBlock.isHFree] at h

/-- An H-free block has no Toffoli after a Hadamard. -/
theorem summ_postOK_of_isHFree (b : GenBlock) (h : b.isHFree = true) : b.summ.postOK = true := by
  cases b with
  | matchgateLoop iters ops =>
    simp only [GenBlock.summ]
    exact loopPostOK_of_absH_zero iters _ (absH_flatMap_mg_zero ops h)
  | windowedLoop iters s w body =>
    simp only [GenBlock.summ]
    exact loopPostOK_of_absH_zero iters _ (absH_flatMap_raw_zero body h)
  | rawLoop iters body =>
    simp only [GenBlock.summ]
    exact loopPostOK_of_absH_zero iters _ (absH_flatMap_raw_zero body h)
  | stabSplitLoop iters sw body =>
    simp only [GenBlock.isHFree, Bool.and_eq_true] at h
    have hsw : sw.isEmpty = true := h.1
    simp only [GenBlock.summ, hsw, ↓reduceIte]
    exact loopPostOK_of_absH_zero iters _ (absH_flatMap_raw_zero body h.2)
  | symSeq ops => simp [GenBlock.isHFree] at h
  | excSeq ops => simp [GenBlock.isHFree] at h

theorem scanPost_of_all_isHFree (bs : List GenBlock)
    (h : bs.all GenBlock.isHFree = true) : scanPost false bs = true := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    have hp := summ_postOK_of_isHFree b h.1
    have hn := summ_noH_of_isHFree b h.1
    have hrec := ih h.2
    simp [scanPost, hp, hn, hrec]

/-- **PROVED:** every syntactically H-free family is classical-then-Clifford. -/
theorem isClassicalThenClifford_of_isHFree (d : GenFam) (h : isHFree d = true) :
    isClassicalThenClifford d = true :=
  scanPost_of_all_isHFree d.blocks h

/-- **PROVED:** the H-free CDPS is subsumed by the classical-then-Clifford CDPS,
    hence by the grand union of the other components. -/
theorem hFreeCDPS_subsumed (d : GenFam) (h : hFreeCDPS.decide d = true) :
    classicalThenCliffordCDPS.decide d = true :=
  isClassicalThenClifford_of_isHFree d h

/-- Dropping the H-free component does not change the grand union's verdict. -/
theorem maxCDPS_decide_eq_without_hFree (d : GenFam) :
    maxCDPS.decide d = (fullPillarCDPS.union widenedCDPS).decide d := by
  rw [maxCDPS_decide_eq]
  show ((decideFullPillarCDP d || decideWidenedCDP d) || isHFree d) =
    (decideFullPillarCDP d || decideWidenedCDP d)
  cases hh : isHFree d with
  | false => simp
  | true =>
    have hc := isClassicalThenClifford_of_isHFree d hh
    simp [decideWidenedCDP, hc]

/-! ## 4. Strict-coverage witnesses -/

/-- Matchgate demo with a linear number of house4 iterations: too many Hadamards and
    Toffolis for the constant-count fragments. -/
def mgHouse4LinearDemo : GenFam := {
  ancSpec := { coeff := 0, degree := 0, minConst := 5 }
  outputExpr := .const 1
  globalWires := [1, 2, 3, 4]
  blocks := [ .matchgateLoop { coeff := 1, degree := 1, minConst := 0 }
      [ .mgHouse4 (.const 1), .mgGHH (.const 1) ] ]
}

/-- One Hadamard followed by linearly many Toffolis: constant Hadamard count, but
    growing Toffoli count after the Hadamard. -/
def constHLinearTDemo : GenFam := {
  ancSpec := { coeff := 0, degree := 0, minConst := 3 }
  outputExpr := .const 0
  globalWires := []
  blocks := [
    .rawLoop { coeff := 0, degree := 0, minConst := 1 } [.h (.const 0)],
    .rawLoop { coeff := 1, degree := 1, minConst := 0 }
      [.toffoli (.const 0) (.const 1) (.const 2)]
  ]
}

/-- **Strict:** Cutwidth. `cwWindowDemo` is accepted by Cutwidth only. -/
theorem maxCDPS_strict_cutwidth :
    cutwidthCDPS.decide cwWindowDemo = true ∧
    ((((((symSubspaceCDPS.union matchgateCDPS).union stabRankCDPS).union
      classicalThenCliffordCDPS).union constHadamardCDPS).union constToffoliCDPS).union
      hFreeCDPS).decide cwWindowDemo = false := ⟨rfl, rfl⟩

/-- **Strict:** SymSubspace. `symSubspaceDemo` is accepted by SymSubspace only. -/
theorem maxCDPS_strict_symSubspace :
    symSubspaceCDPS.decide symSubspaceDemo = true ∧
    ((((((cutwidthCDPS.union matchgateCDPS).union stabRankCDPS).union
      classicalThenCliffordCDPS).union constHadamardCDPS).union constToffoliCDPS).union
      hFreeCDPS).decide symSubspaceDemo = false := ⟨rfl, rfl⟩

/-- **Strict:** Matchgate. `mgHouse4LinearDemo` is accepted by Matchgate only. -/
theorem maxCDPS_strict_matchgate :
    matchgateCDPS.decide mgHouse4LinearDemo = true ∧
    ((((((cutwidthCDPS.union symSubspaceCDPS).union stabRankCDPS).union
      classicalThenCliffordCDPS).union constHadamardCDPS).union constToffoliCDPS).union
      hFreeCDPS).decide mgHouse4LinearDemo = false := ⟨rfl, rfl⟩

/-- **Strict:** StabRank. `stabRankDemo` is accepted by StabRank only. -/
theorem maxCDPS_strict_stabRank :
    stabRankCDPS.decide stabRankDemo = true ∧
    ((((((cutwidthCDPS.union symSubspaceCDPS).union matchgateCDPS).union
      classicalThenCliffordCDPS).union constHadamardCDPS).union constToffoliCDPS).union
      hFreeCDPS).decide stabRankDemo = false := ⟨rfl, rfl⟩

/-- **Strict:** classical-then-Clifford. `prefixThenCliffordDemo` is accepted by it only. -/
theorem maxCDPS_strict_classicalThenClifford :
    classicalThenCliffordCDPS.decide prefixThenCliffordDemo = true ∧
    ((((((cutwidthCDPS.union symSubspaceCDPS).union matchgateCDPS).union stabRankCDPS).union
      constHadamardCDPS).union constToffoliCDPS).union hFreeCDPS).decide
      prefixThenCliffordDemo = false := ⟨rfl, rfl⟩

/-- **Strict:** constant-Hadamard. `constHLinearTDemo` is accepted by it only. -/
theorem maxCDPS_strict_constHadamard :
    constHadamardCDPS.decide constHLinearTDemo = true ∧
    ((((((cutwidthCDPS.union symSubspaceCDPS).union matchgateCDPS).union stabRankCDPS).union
      classicalThenCliffordCDPS).union constToffoliCDPS).union hFreeCDPS).decide
      constHLinearTDemo = false := ⟨rfl, rfl⟩

/-- **Strict:** constant-Toffoli. `constToffoliInterleavedDemo` is accepted by it only. -/
theorem maxCDPS_strict_constToffoli :
    constToffoliCDPS.decide constToffoliInterleavedDemo = true ∧
    ((((((cutwidthCDPS.union symSubspaceCDPS).union matchgateCDPS).union stabRankCDPS).union
      classicalThenCliffordCDPS).union constHadamardCDPS).union hFreeCDPS).decide
      constToffoliInterleavedDemo = false := ⟨rfl, rfl⟩

/-- **Summary.** Strictly necessary components: Cutwidth, SymSubspace, Matchgate, StabRank,
    classical-then-Clifford, constant-Hadamard, constant-Toffoli (witnesses above).
    Subsumed component: H-free, contained in classical-then-Clifford (`hFreeCDPS_subsumed`).
    This conjunction collects the strict witnesses and the subsumption. -/
theorem maxCDPS_coverage_summary :
    (cutwidthCDPS.decide cwWindowDemo = true ∧
      ((((((symSubspaceCDPS.union matchgateCDPS).union stabRankCDPS).union
        classicalThenCliffordCDPS).union constHadamardCDPS).union constToffoliCDPS).union
        hFreeCDPS).decide cwWindowDemo = false) ∧
    (symSubspaceCDPS.decide symSubspaceDemo = true ∧
      ((((((cutwidthCDPS.union matchgateCDPS).union stabRankCDPS).union
        classicalThenCliffordCDPS).union constHadamardCDPS).union constToffoliCDPS).union
        hFreeCDPS).decide symSubspaceDemo = false) ∧
    (matchgateCDPS.decide mgHouse4LinearDemo = true ∧
      ((((((cutwidthCDPS.union symSubspaceCDPS).union stabRankCDPS).union
        classicalThenCliffordCDPS).union constHadamardCDPS).union constToffoliCDPS).union
        hFreeCDPS).decide mgHouse4LinearDemo = false) ∧
    (stabRankCDPS.decide stabRankDemo = true ∧
      ((((((cutwidthCDPS.union symSubspaceCDPS).union matchgateCDPS).union
        classicalThenCliffordCDPS).union constHadamardCDPS).union constToffoliCDPS).union
        hFreeCDPS).decide stabRankDemo = false) ∧
    (classicalThenCliffordCDPS.decide prefixThenCliffordDemo = true ∧
      ((((((cutwidthCDPS.union symSubspaceCDPS).union matchgateCDPS).union stabRankCDPS).union
        constHadamardCDPS).union constToffoliCDPS).union hFreeCDPS).decide
        prefixThenCliffordDemo = false) ∧
    (constHadamardCDPS.decide constHLinearTDemo = true ∧
      ((((((cutwidthCDPS.union symSubspaceCDPS).union matchgateCDPS).union stabRankCDPS).union
        classicalThenCliffordCDPS).union constToffoliCDPS).union hFreeCDPS).decide
        constHLinearTDemo = false) ∧
    (constToffoliCDPS.decide constToffoliInterleavedDemo = true ∧
      ((((((cutwidthCDPS.union symSubspaceCDPS).union matchgateCDPS).union stabRankCDPS).union
        classicalThenCliffordCDPS).union constHadamardCDPS).union hFreeCDPS).decide
        constToffoliInterleavedDemo = false) ∧
    (∀ d : GenFam, hFreeCDPS.decide d = true → classicalThenCliffordCDPS.decide d = true) :=
  ⟨maxCDPS_strict_cutwidth, maxCDPS_strict_symSubspace, maxCDPS_strict_matchgate,
    maxCDPS_strict_stabRank, maxCDPS_strict_classicalThenClifford,
    maxCDPS_strict_constHadamard, maxCDPS_strict_constToffoli, hFreeCDPS_subsumed⟩

/-! ## 5. χ (2b): the forbidden inference is false for the grand union -/

/-- `cwCounterexample` is now accepted by the grand union (it is H-free). -/
theorem maxCDPS_accepts_cwCounterexample : maxCDPS.decide cwCounterexample = true := rfl

/-- Polynomially many Toffoli-then-H iterations (`outsideUnionDemo` from `WidenedCDP.lean`).
    Its output wire `0` is an ancilla that no gate targets. -/
def maxRejectWitness : GenFam := outsideUnionDemo

theorem maxCDPS_rejects_maxRejectWitness : maxCDPS.decide maxRejectWitness = false := rfl

/-- The empty-bodied family with the same header as `maxRejectWitness`. -/
def emptyAncillaOutput : GenFam := {
  ancSpec := { coeff := 0, degree := 0, minConst := 3 }
  outputExpr := .const 0
  globalWires := []
  blocks := []
}

theorem isHFree_emptyAncillaOutput : isHFree emptyAncillaOutput = true := rfl

/-- A state whose amplitude is supported only on basis strings with bit `b` at `out`. -/
def OutFixed {m : Nat} (st : QState m) (out : Fin m) (b : Bool) : Prop :=
  ∀ bs : Bits m, st.amp bs ≠ 0 → bs.get out = b

theorem outFixed_basisState {m : Nat} (s : Bits m) (out : Fin m) :
    OutFixed (basisState s) out (s.get out) := by
  intro bs h
  by_cases hb : bs = s
  · rw [hb]
  · simp [basisState, hb] at h

theorem flip_get_ne {m : Nat} (bs : Bits m) {t out : Fin m} (h : t ≠ out) :
    (bs.flip t).get out = bs.get out :=
  Bits.get_set_ne bs h _

theorem set_get_ne' {m : Nat} (bs : Bits m) {t out : Fin m} (h : t ≠ out) (v : Bool) :
    (bs.set t v).get out = bs.get out :=
  Bits.get_set_ne bs h v

/-- A gate that does not target `out` preserves `OutFixed`. -/
theorem outFixed_applyQGate {m : Nat} (g : QGate m) (st : QState m) (out : Fin m) (b : Bool)
    (hg : (match g with
      | .x t => t ≠ out
      | .cnot _ t _ => t ≠ out
      | .toffoli _ _ t _ _ => t ≠ out
      | .h t => t ≠ out))
    (hst : OutFixed st out b) : OutFixed (applyQGate g st) out b := by
  intro bs hbs
  cases g with
  | x t =>
    simp only [applyQGate] at hbs
    have := hst _ hbs
    rw [← flip_get_ne bs hg]
    exact this
  | cnot c t h =>
    simp only [applyQGate] at hbs
    by_cases hc : bs.get c
    · simp only [hc, ↓reduceIte] at hbs
      have := hst _ hbs
      rw [← flip_get_ne bs hg]
      exact this
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbs
      exact hst _ hbs
  | toffoli c1 c2 t h1 h2 =>
    simp only [applyQGate] at hbs
    by_cases hc : bs.get c1 && bs.get c2
    · simp only [hc, ↓reduceIte] at hbs
      have := hst _ hbs
      rw [← flip_get_ne bs hg]
      exact this
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbs
      exact hst _ hbs
  | h t =>
    simp only [applyQGate] at hbs
    by_cases ht : bs.get t
    · simp only [ht, ↓reduceIte] at hbs
      by_cases h0 : st.amp (bs.set t false) ≠ 0
      · have := hst _ h0
        rw [← set_get_ne' bs hg false]
        exact this
      · have h1 : st.amp (bs.set t true) ≠ 0 := by
          intro hz; apply hbs; rw [Classical.not_not.mp h0, hz]; rfl
        have := hst _ h1
        rw [← set_get_ne' bs hg true]
        exact this
    · simp only [ht, Bool.false_eq_true, ↓reduceIte] at hbs
      by_cases h0 : st.amp (bs.set t false) ≠ 0
      · have := hst _ h0
        rw [← set_get_ne' bs hg false]
        exact this
      · have h1 : st.amp (bs.set t true) ≠ 0 := by
          intro hz; apply hbs; rw [Classical.not_not.mp h0, hz]; rfl
        have := hst _ h1
        rw [← set_get_ne' bs hg true]
        exact this

/-- `out` is not the target of any gate in the list. -/
def AvoidsTarget {m : Nat} (out : Fin m) (gs : List (QGate m)) : Prop :=
  ∀ g ∈ gs, (match g with
      | .x t => t ≠ out
      | .cnot _ t _ => t ≠ out
      | .toffoli _ _ t _ _ => t ≠ out
      | .h t => t ≠ out)

theorem outFixed_evalQGates {m : Nat} (gs : List (QGate m)) (st : QState m) (out : Fin m)
    (b : Bool) (hg : AvoidsTarget out gs) (hst : OutFixed st out b) :
    OutFixed (evalQGates gs st) out b := by
  induction gs generalizing st with
  | nil => exact hst
  | cons g rest ih =>
    simp only [evalQGates, List.foldl_cons]
    apply ih
    · intro g' hg'; exact hg g' (List.mem_cons_of_mem _ hg')
    · exact outFixed_applyQGate g st out b (hg g (List.mem_cons_self)) hst

theorem acceptWeight_eq_zero_of_outFixed_false {m : Nat} (st : QState m) (out : Fin m)
    (h : OutFixed st out false) : acceptWeight st out = 0 := by
  unfold acceptWeight
  have : (fun bs : Bits m => if bs.get out then (st.amp bs).natAbs ^ 2 else 0) =
      fun _ => 0 := by
    funext bs
    by_cases hb : bs.get out
    · have hz : st.amp bs = 0 := by
        by_contra hne
        have := h bs hne
        rw [hb] at this
        exact Bool.noConfusion this
      simp [hb, hz]
    · simp [hb]
  rw [this, sumOver_zero]

theorem acceptWeight_eq_totalWeight_of_outFixed_true {m : Nat} (st : QState m) (out : Fin m)
    (h : OutFixed st out true) : acceptWeight st out = totalWeight st := by
  unfold acceptWeight totalWeight
  apply congrArg
  funext bs
  by_cases hb : bs.get out
  · simp [hb]
  · have hz : st.amp bs = 0 := by
      by_contra hne
      have := h bs hne
      rw [Bool.eq_false_iff.mpr hb] at this
      exact Bool.noConfusion this
    simp [hb, hz]

/-- If no gate targets the output wire, acceptance is exactly the initial output bit. -/
theorem accepts_iff_of_avoidsTarget {n : Nat} (c : QuantumCircuit n) (x : Bits n)
    (hg : AvoidsTarget c.output c.gates) :
    accepts (runQuantum c x) c.output ↔ (x.padZeros c.ancillas).get c.output = true := by
  have hfix : OutFixed (runQuantum c x) c.output ((x.padZeros c.ancillas).get c.output) :=
    outFixed_evalQGates c.gates _ _ _ hg (outFixed_basisState _ _)
  have htot := totalWeight_runQuantum c x
  cases hb : (x.padZeros c.ancillas).get c.output with
  | true =>
    rw [hb] at hfix
    have hw := acceptWeight_eq_totalWeight_of_outFixed_true _ _ hfix
    constructor
    · intro _; rfl
    · intro _
      unfold accepts
      rw [hw, htot]
      omega
  | false =>
    rw [hb] at hfix
    have hw := acceptWeight_eq_zero_of_outFixed_false _ _ hfix
    constructor
    · intro ha
      unfold accepts at ha
      rw [hw] at ha
      exfalso
      have : 0 < 2 ^ (runQuantum c x).hadamards := Nat.two_pow_pos _
      omega
    · intro hf
      exact Bool.noConfusion hf

/-! ### The witness always rejects, and so does the empty family -/

theorem maxRejectWitness_anc (n : Nat) : maxRejectWitness.actualAncillas n = 3 := by
  simp [GenFam.actualAncillas, maxRejectWitness, outsideUnionDemo, PolySpec.eval]

theorem emptyAncillaOutput_anc (n : Nat) : emptyAncillaOutput.actualAncillas n = 3 := by
  simp [GenFam.actualAncillas, emptyAncillaOutput, PolySpec.eval]

theorem padZeros_get_zero {n k : Nat} (x : Bits n) (hk : 0 < k) (h0 : 0 < n + k) :
    (x.padZeros k).get ⟨0, h0⟩ = false := by
  cases k with
  | zero => omega
  | succ k => rfl

theorem fin_eq_zero_of_val {m : Nat} (o : Fin m) (h : o.val = 0) (h0 : 0 < m) :
    o = ⟨0, h0⟩ := Fin.ext h

theorem maxRejectWitness_output (n : Nat) :
    (maxRejectWitness.eval n).output = ⟨0, (maxRejectWitness.eval n).output.pos⟩ := by
  apply Fin.ext
  show (if h : maxRejectWitness.outputExpr.eval (n + maxRejectWitness.actualAncillas n) 0 <
      n + maxRejectWitness.actualAncillas n then
      maxRejectWitness.outputExpr.eval (n + maxRejectWitness.actualAncillas n) 0 else 0) = 0
  split <;> rfl

theorem emptyAncillaOutput_output (n : Nat) :
    (emptyAncillaOutput.eval n).output = ⟨0, (emptyAncillaOutput.eval n).output.pos⟩ := by
  apply Fin.ext
  show (if h : emptyAncillaOutput.outputExpr.eval (n + emptyAncillaOutput.actualAncillas n) 0 <
      n + emptyAncillaOutput.actualAncillas n then
      emptyAncillaOutput.outputExpr.eval (n + emptyAncillaOutput.actualAncillas n) 0 else 0) = 0
  split <;> rfl

theorem finWire_val {m k : Nat} {w : Fin m} (h : finWire m k = some w) : w.val = k := by
  unfold finWire at h
  split at h
  · cases h; rfl
  · cases h

theorem emit_toffoli_avoids {m i : Nat} (c1 c2 t : WireExpr) (out : Fin m) (hout : out.val = 0)
    (ht : t.eval m i = 2) : AvoidsTarget out (RawGateGen.emit (m := m) i (.toffoli c1 c2 t)) := by
  intro g hg
  simp only [RawGateGen.emit] at hg
  revert hg
  cases h1 : finWire m (c1.eval m i) with
  | none => intro hg; simp at hg
  | some w1 =>
    cases h2 : finWire m (c2.eval m i) with
    | none => intro hg; simp at hg
    | some w2 =>
      cases h3 : finWire m (t.eval m i) with
      | none => intro hg; simp at hg
      | some w3 =>
        intro hg
        dsimp only at hg
        split at hg
        · simp only [List.mem_singleton] at hg
          subst hg
          have := finWire_val h3
          show w3 ≠ out
          intro he; rw [he, hout] at this; omega
        · simp at hg

theorem emit_h_avoids {m i : Nat} (t : WireExpr) (out : Fin m) (hout : out.val = 0)
    (ht : t.eval m i = 2) : AvoidsTarget out (RawGateGen.emit (m := m) i (.h t)) := by
  intro g hg
  simp only [RawGateGen.emit] at hg
  revert hg
  cases h3 : finWire m (t.eval m i) with
  | none => intro hg; simp at hg
  | some w =>
    intro hg
    simp only [List.mem_singleton] at hg
    subst hg
    have := finWire_val h3
    show w ≠ out
    intro he; rw [he, hout] at this; omega

theorem avoidsTarget_append {m : Nat} {out : Fin m} {a b : List (QGate m)}
    (ha : AvoidsTarget out a) (hb : AvoidsTarget out b) : AvoidsTarget out (a ++ b) := by
  intro g hg
  rcases List.mem_append.mp hg with h | h
  · exact ha g h
  · exact hb g h

theorem avoidsTarget_flatMap {m : Nat} {α : Type} {out : Fin m} (l : List α)
    (f : α → List (QGate m)) (h : ∀ a ∈ l, AvoidsTarget out (f a)) :
    AvoidsTarget out (l.flatMap f) := by
  induction l with
  | nil => intro g hg; simp at hg
  | cons a l ih =>
    simp only [List.flatMap_cons]
    apply avoidsTarget_append (h a (List.mem_cons_self))
    exact ih (fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))

theorem maxRejectWitness_avoids (n : Nat) :
    AvoidsTarget (maxRejectWitness.eval n).output (maxRejectWitness.eval n).gates := by
  have hout : (maxRejectWitness.eval n).output.val = 0 := by
    rw [maxRejectWitness_output]
  show AvoidsTarget _ ((maxRejectWitness.blocks).flatMap
    (GenBlock.emit (m := n + maxRejectWitness.actualAncillas n) n))
  apply avoidsTarget_flatMap
  intro b hb
  simp only [maxRejectWitness, outsideUnionDemo, List.mem_singleton] at hb
  subst hb
  simp only [GenBlock.emit]
  apply avoidsTarget_flatMap
  intro i _
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  apply avoidsTarget_append
  · exact emit_toffoli_avoids _ _ _ _ hout rfl
  · exact emit_h_avoids _ _ hout rfl

theorem emptyAncillaOutput_avoids (n : Nat) :
    AvoidsTarget (emptyAncillaOutput.eval n).output (emptyAncillaOutput.eval n).gates := by
  intro g hg
  have : (emptyAncillaOutput.eval n).gates = [] := rfl
  rw [this] at hg
  simp at hg

theorem padZeros_get_val_zero {n k : Nat} (x : Bits n) (hk : 0 < k) (o : Fin (n + k))
    (ho : o.val = 0) : (x.padZeros k).get o = false := by
  have h0 : 0 < n + k := by omega
  have : o = ⟨0, h0⟩ := Fin.ext ho
  rw [this]
  exact padZeros_get_zero x hk h0

theorem pad_false_of_anc {n a : Nat} (x : Bits n) (ha : a = 3) (h0 : 0 < n + a) :
    (x.padZeros a).get ⟨0, h0⟩ = false := by
  subst ha
  exact padZeros_get_zero x (by decide) h0

theorem maxRejectWitness_not_induced (x : List Bool) : ¬ maxRejectWitness.inducedLang x := by
  show ¬ accepts (runQuantum (maxRejectWitness.eval x.length) (Bits.ofList x))
    (maxRejectWitness.eval x.length).output
  rw [accepts_iff_of_avoidsTarget _ _ (maxRejectWitness_avoids x.length)]
  have hout : (maxRejectWitness.eval x.length).output.val = 0 := by
    rw [maxRejectWitness_output]
  have hanc : (maxRejectWitness.eval x.length).ancillas = 3 := maxRejectWitness_anc x.length
  rw [padZeros_get_val_zero _ (by omega) _ hout]
  exact Bool.noConfusion

theorem emptyAncillaOutput_not_induced (x : List Bool) : ¬ emptyAncillaOutput.inducedLang x := by
  show ¬ accepts (runQuantum (emptyAncillaOutput.eval x.length) (Bits.ofList x))
    (emptyAncillaOutput.eval x.length).output
  rw [accepts_iff_of_avoidsTarget _ _ (emptyAncillaOutput_avoids x.length)]
  have hout : (emptyAncillaOutput.eval x.length).output.val = 0 := by
    rw [emptyAncillaOutput_output]
  have hanc : (emptyAncillaOutput.eval x.length).ancillas = 3 := emptyAncillaOutput_anc x.length
  rw [padZeros_get_val_zero _ (by omega) _ hout]
  exact Bool.noConfusion

theorem uniformP_of_iff {L L' : Language} (h : UniformP L) (hiff : ∀ x, L x ↔ L' x) :
    UniformP L' := by
  obtain ⟨f, hU, hA, hG, hD⟩ := h
  exact ⟨f, hU, hA, hG, fun x => (hiff x).symm.trans (hD x)⟩

/-- **PROVED:** the rejected witness has induced language in `UniformP` (it is the empty
    language, the same as the H-free empty-bodied family). -/
theorem maxRejectWitness_in_uniformP : UniformP maxRejectWitness.inducedLang := by
  apply uniformP_of_iff (hFree_inducedLang_in_uniformP emptyAncillaOutput
    isHFree_emptyAncillaOutput)
  intro x
  constructor
  · intro h; exact absurd h (emptyAncillaOutput_not_induced x)
  · intro h; exact absurd h (maxRejectWitness_not_induced x)

/-- **PROVED:** for the grand union `maxCDPS`, the forbidden reading
    "reject ⇒ not in `UniformP`" is false. -/
theorem not_maxCDPS_rejectImpliesNotUniformP : ¬ RejectImpliesNotUniformP maxCDPS := by
  intro h
  exact h maxRejectWitness maxCDPS_rejects_maxRejectWitness maxRejectWitness_in_uniformP

#print axioms classicalThenCliffordCDPS
#print axioms constHadamardCDPS
#print axioms constToffoliCDPS
#print axioms widenedCDPS
#print axioms hFreeCDPS
#print axioms maxCDPS
#print axioms maxCDPS_sound
#print axioms maxCDPS_decides_uniformP_both_ways
#print axioms maxCDPS_decide_eq_components
#print axioms isClassicalThenClifford_of_isHFree
#print axioms hFreeCDPS_subsumed
#print axioms maxCDPS_decide_eq_without_hFree
#print axioms maxCDPS_coverage_summary
#print axioms maxRejectWitness_in_uniformP
#print axioms not_maxCDPS_rejectImpliesNotUniformP

end FalsifierDSL
end PvsBQP
