import ThresholdCDP
import HFreeTwoSided

/-!
# CDPS: the χ-bit interface for Complete Decision Procedure Systems

Heywood's **χ bit** is a single bit that cannot be broken down further, yet carries three
jobs: (1) future decisions, (2) forbidden memory, (3) horizon decisionatory control.
This file maps those three jobs onto one Lean interface, `CDPS`, for a Complete
Decision Procedure System over generated families `GenFam`:

1. **Future decisions → verdict.** `decide : GenFam → Bool`, together with the
   commitment `sound`: once the verdict is `true`, the family's induced language is
   certified in `UniformP`, and nothing downstream can undo that. `bothWays` records
   that on the fragment the verdict is exact in both directions.
2. **Forbidden memory → what the decider may not use or conclude.**
   (a) *Zero promise:* no field takes an `IsBoundedError` or `DecidesQuantum`
   hypothesis; the field types simply do not mention them.
   (b) *Forbidden inference:* a `false` verdict may never be read as "not in
   `UniformP`". `RejectImpliesNotUniformP S` states that forbidden reading for a
   system `S`, and `not_fullPillarCDPS_rejectImpliesNotUniformP` proves it false for
   the 4-pillar union, via `cwCounterexample`.
3. **Horizon → how far a decision reaches.** `fragment` is the set of families the
   decider is complete on (`decide_iff_fragment`), and `threshold` records the
   acceptance threshold, `2/3`.

Five instances: `cutwidthCDPS`, `symSubspaceCDPS`, `matchgateCDPS`, `stabRankCDPS`
and `fullPillarCDPS`, each proved by citing the existing theorems in `PillarCDP.lean`
and `ThresholdCDP.lean`. `CDPS.union` combines two systems, and
`fullPillarCDPS_eq_components` shows the union instance is the nested union of the four
components.

Honest caveat: this is an **interface repackaging existing results**; it adds no new
mathematics. Each system is complete only on its own fragment, so a `false` verdict
means "outside the fragment", not "outside `P`", and none of this resolves `P` vs `BQP`.
-/

namespace PvsBQP
namespace FalsifierDSL

/-- A Complete Decision Procedure System, with the three jobs of the χ bit as fields. -/
structure CDPS where
  /-- χ (1) Future decisions: the verdict. -/
  decide : GenFam → Bool
  /-- χ (3) Horizon: the fragment the verdict is complete on. -/
  fragment : GenFam → Prop
  /-- χ (3) Horizon: the acceptance threshold, as (numerator, denominator). -/
  threshold : Nat × Nat
  /-- Horizon law: the verdict is exactly membership in the fragment. -/
  decide_iff_fragment : ∀ d : GenFam, decide d = true ↔ fragment d
  /-- χ (1) Commitment: a `true` verdict certifies `UniformP`. No `IsBoundedError`
      or `DecidesQuantum` hypothesis (χ (2a), zero promise). -/
  sound : ∀ d : GenFam, decide d = true → UniformP d.inducedLang
  /-- Both ways on the fragment: on families in the fragment,
      `decide d = true ↔ UniformP d.inducedLang`. -/
  bothWays : ∀ d : GenFam, fragment d → (decide d = true ↔ UniformP d.inducedLang)
  /-- The recorded threshold is the BQP acceptance threshold `2/3`. -/
  threshold_eq : threshold = (2, 3)

/-- Build a CDPS whose fragment is exactly the set of families its checker accepts,
    from a soundness theorem and a both-ways theorem of the existing shape. -/
def CDPS.ofChecker (chk : GenFam → Bool)
    (hsound : ∀ d : GenFam, chk d = true → UniformP d.inducedLang)
    (hboth : ∀ d : GenFam, chk d = true → (chk d = true ↔ UniformP d.inducedLang)) :
    CDPS where
  decide := chk
  fragment := fun d => chk d = true
  threshold := (2, 3)
  decide_iff_fragment := fun _ => Iff.rfl
  sound := hsound
  bothWays := hboth
  threshold_eq := rfl

/-! ## The four pillar instances -/

/-- Cutwidth pillar CDPS (from `PillarCDP.lean`). -/
def cutwidthCDPS : CDPS :=
  CDPS.ofChecker decideCutwidth cutwidth_inducedLang_in_uniformP
    cutwidth_decides_uniformP_both_ways

/-- SymSubspace (Dicke) pillar CDPS (from `PillarCDP.lean`). -/
def symSubspaceCDPS : CDPS :=
  CDPS.ofChecker decideSymSubspace symSubspace_inducedLang_in_uniformP
    symSubspace_decides_uniformP_both_ways

/-- Full Matchgate pillar CDPS, house4 included (from `ThresholdCDP.lean`). -/
def matchgateCDPS : CDPS :=
  CDPS.ofChecker decideMatchgate matchgate_inducedLang_in_uniformP
    matchgate_decides_uniformP_both_ways

/-- Full StabRank pillar CDPS (from `ThresholdCDP.lean`). -/
def stabRankCDPS : CDPS :=
  CDPS.ofChecker decideStabRank stabRank_inducedLang_in_uniformP
    stabRank_decides_uniformP_both_ways

/-! ## Union combinator -/

/-- Union of two CDPSs: accept if either accepts; the fragment is the union of fragments. -/
def CDPS.union (A B : CDPS) : CDPS where
  decide := fun d => A.decide d || B.decide d
  fragment := fun d => A.fragment d ∨ B.fragment d
  threshold := (2, 3)
  decide_iff_fragment := fun d => by
    rw [Bool.or_eq_true, A.decide_iff_fragment d, B.decide_iff_fragment d]
  sound := fun d h => by
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · exact A.sound d h
    · exact B.sound d h
  bothWays := fun d h => by
    have hdec : (A.decide d || B.decide d) = true := by
      rw [Bool.or_eq_true, A.decide_iff_fragment d, B.decide_iff_fragment d]
      exact h
    refine ⟨fun _ => ?_, fun _ => hdec⟩
    rw [Bool.or_eq_true] at hdec
    rcases hdec with h' | h'
    · exact A.sound d h'
    · exact B.sound d h'
  threshold_eq := rfl

/-- Full 4-pillar union CDPS, citing `fullPillarCDP_*` from `ThresholdCDP.lean`. -/
def fullPillarCDPS : CDPS :=
  CDPS.ofChecker decideFullPillarCDP fullPillarCDP_inducedLang_in_uniformP
    fullPillarCDP_decides_uniformP_both_ways

/-- The union instance decides exactly as the nested union of the four components. -/
theorem fullPillarCDPS_decide_eq_components (d : GenFam) :
    fullPillarCDPS.decide d =
      (((cutwidthCDPS.union symSubspaceCDPS).union matchgateCDPS).union stabRankCDPS).decide d :=
  rfl

/-- The union instance's fragment is exactly the union of the four component fragments. -/
theorem fullPillarCDPS_fragment_iff_components (d : GenFam) :
    fullPillarCDPS.fragment d ↔
      (((cutwidthCDPS.union symSubspaceCDPS).union matchgateCDPS).union stabRankCDPS).fragment d := by
  simp only [fullPillarCDPS, CDPS.ofChecker, CDPS.union, cutwidthCDPS, symSubspaceCDPS,
    matchgateCDPS, stabRankCDPS, decideFullPillarCDP, Bool.or_eq_true]

/-! ## χ (2b): the forbidden inference "reject ⇒ not in UniformP" is false -/

/-- The forbidden reading of a `false` verdict: rejection would imply non-membership
    in `UniformP`. -/
def RejectImpliesNotUniformP (S : CDPS) : Prop :=
  ∀ d : GenFam, S.decide d = false → ¬ UniformP d.inducedLang

/-- The 4-pillar union rejects `cwCounterexample`. -/
theorem fullPillarCDPS_rejects_cwCounterexample :
    fullPillarCDPS.decide cwCounterexample = false := rfl

/-- **PROVED:** for the full 4-pillar CDPS, "reject ⇒ ¬ UniformP" is false:
    `cwCounterexample` is rejected yet its induced language is in `UniformP`. -/
theorem not_fullPillarCDPS_rejectImpliesNotUniformP :
    ¬ RejectImpliesNotUniformP fullPillarCDPS := by
  intro h
  exact h cwCounterexample fullPillarCDPS_rejects_cwCounterexample
    cwCounterexample_in_uniformP

/-- The same forbidden reading for the original three-checker pillar recognizer is
    false, by the existing `not_pillarRejectImpliesNotUniformP`. -/
theorem not_pillar_rejectImpliesNotUniformP_recalled : ¬ PillarRejectImpliesNotUniformP :=
  not_pillarRejectImpliesNotUniformP

/-! ## Kernel-checked demos -/

theorem demo_cdps_mgHouse4 : fullPillarCDPS.decide mgHouse4Demo = true := rfl
theorem demo_cdps_stabRank : stabRankCDPS.decide stabRankDemo = true := rfl
theorem demo_cdps_cutwidth_in_union :
    (((cutwidthCDPS.union symSubspaceCDPS).union matchgateCDPS).union stabRankCDPS).decide
      cwWindowDemo = true := rfl

#print axioms cutwidthCDPS
#print axioms symSubspaceCDPS
#print axioms matchgateCDPS
#print axioms stabRankCDPS
#print axioms fullPillarCDPS
#print axioms CDPS.union
#print axioms fullPillarCDPS_decide_eq_components
#print axioms fullPillarCDPS_fragment_iff_components
#print axioms not_fullPillarCDPS_rejectImpliesNotUniformP
#print axioms not_pillar_rejectImpliesNotUniformP_recalled

end FalsifierDSL
end PvsBQP
