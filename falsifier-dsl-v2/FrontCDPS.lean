import LadderCDPS
import SemanticCostCDPS
import AmbidextrousCDPS

/-!
# FrontCDPS: Front-Line Computable CDPS Union (Lurch-Launch)

Stacks every computable CDPS on `falsifier-dsl-v2` into a single parametric front-line
checker `frontCDPS k w := (ladderUnion k w).union ambidextrousCDPS`.

## Subsumption audit (honest accounting)
Every computable CDPS on this branch is accounted for:
* **Base 4 pillars** (`cutwidthCDPS`, `symSubspaceCDPS`, `matchgateCDPS`, `stabRankCDPS`)
  → `fullPillarCDPS` ⊆ `maxCDPS`.
* **Widened 3 fragments** (`classicalThenCliffordCDPS`, `constHadamardCDPS`, `constToffoliCDPS`)
  → `widenedCDPS` ⊆ `maxCDPS`.
* **H-free fragment** (`hFreeCDPS`) → already proved subsumed by `classicalThenCliffordCDPS`
  (`hFreeCDPS_subsumed` in `MaxCDPS.lean`).
* **Normalizer stack** (`normMaxCDPS`, `commNormCDPS`, `ladderCDPS k w`)
  → `ladderUnion k w`.
* **Fixed peephole rung** (`peepholeCDPS`, `peepUnionCDPS`)
  → exact `(k, w) = (7, 3)` specialization of `ladderCDPS k w` / `ladderUnion k w`
  (`peepUnionCDPS_decide_eq_ladderUnion_7_3`).
* **Ambidextrous register** (`ambidextrousCDPS`)
  → **provably subsumed** by `widenedCDPS` (and hence by `maxCDPS` and `ladderUnion k w`):
  `decideAmbidextrous d = isAmbidextrousRegister d && decideWidenedCDP d`, so every family
  accepted by `ambidextrousCDPS` is already accepted by `widenedCDPS`
  (`ambidextrousCDPS_subsumed_by_widenedCDPS`, `frontCDPS_decide_eq_ladderUnion`).
  Consequently `frontCDPS k w` does **not** strictly extend `ladderUnion k w`; it strictly
  extends `ambidextrousCDPS`, `fullPillarCDPS`, `maxCDPS`, `normUnionCDPS`, and (at
  `(7, 3)`) `commUnionCDPS`.

## Honest boundary
Because `ambidextrousCDPS` is subsumed by `ladderUnion k w`, `frontCDPS k w` inherits
the full `∀ k w` padding escape (`frontCDPS_escape`, `not_frontCDPS_rejectImpliesNotUniformP`).
The noncomputable `semanticMaxCDPS` accepts everything `frontCDPS k w` accepts and closes
its escape (`semanticMaxCDPS_closes_frontCDPS_escape`). P vs BQP remains open.
-/

namespace PvsBQP
namespace FalsifierDSL

/-! ## 1. Front-line union definition and soundness -/

/-- Front-line computable CDPS at peephole parameters `(k, w)`:
    `ladderUnion k w ∪ ambidextrousCDPS`. -/
def frontCDPS (k w : Nat) : CDPS :=
  CDPS.union (ladderUnion k w) ambidextrousCDPS

/-- Soundness: every `true` verdict of `frontCDPS k w` certifies `UniformP`. -/
theorem frontCDPS_sound (k w : Nat) (d : GenFam)
    (h : (frontCDPS k w).decide d = true) :
    UniformP d.inducedLang :=
  (frontCDPS k w).sound d h

/-- Both-ways completeness on the `frontCDPS k w` fragment. -/
theorem frontCDPS_decides_uniformP_both_ways (k w : Nat) (d : GenFam)
    (hd : (frontCDPS k w).fragment d) :
    (frontCDPS k w).decide d = true ↔ UniformP d.inducedLang :=
  (frontCDPS k w).bothWays d hd

theorem frontCDPS_threshold (k w : Nat) : (frontCDPS k w).threshold = (2, 3) := rfl

/-! ## 2. Subsumption theorems -/

/-- `peepUnionCDPS` is the exact `(7, 3)` specialization of `ladderUnion k w`. -/
theorem peepUnionCDPS_decide_eq_ladderUnion_7_3 (d : GenFam) :
    peepUnionCDPS.decide d = (ladderUnion 7 3).decide d := rfl

/-- `ambidextrousCDPS` is subsumed by `widenedCDPS`, because `decideAmbidextrous`
    requires `decideWidenedCDP`. -/
theorem ambidextrousCDPS_subsumed_by_widenedCDPS (d : GenFam)
    (h : ambidextrousCDPS.decide d = true) :
    widenedCDPS.decide d = true := by
  simp only [ambidextrousCDPS, CDPS.ofChecker, decideAmbidextrous, Bool.and_eq_true] at h
  exact h.2

/-- `ambidextrousCDPS` is subsumed by `maxCDPS`. -/
theorem ambidextrousCDPS_subsumed_by_maxCDPS (d : GenFam)
    (h : ambidextrousCDPS.decide d = true) :
    maxCDPS.decide d = true := by
  have hw := ambidextrousCDPS_subsumed_by_widenedCDPS d h
  simp only [maxCDPS, CDPS.union, hw, Bool.or_true, Bool.true_or]

/-- `ambidextrousCDPS` is subsumed by `ladderUnion k w` for every `k, w`. -/
theorem ambidextrousCDPS_subsumed_by_ladderUnion (k w : Nat) (d : GenFam)
    (h : ambidextrousCDPS.decide d = true) :
    (ladderUnion k w).decide d = true := by
  have hm := ambidextrousCDPS_subsumed_by_maxCDPS d h
  simp only [ladderUnion, commUnionCDPS, normUnionCDPS, CDPS.union, hm, Bool.true_or]

/-- Therefore `frontCDPS k w` decides identically to `ladderUnion k w` on every family. -/
theorem frontCDPS_decide_eq_ladderUnion (k w : Nat) (d : GenFam) :
    (frontCDPS k w).decide d = (ladderUnion k w).decide d := by
  simp only [frontCDPS, CDPS.union]
  cases ha : ambidextrousCDPS.decide d with
  | false => simp
  | true =>
    have hl := ambidextrousCDPS_subsumed_by_ladderUnion k w d ha
    simp [hl]

/-! ## 3. Extension and strict-extension theorems -/

theorem frontCDPS_extends_ladderUnion (k w : Nat) (d : GenFam)
    (h : (ladderUnion k w).decide d = true) :
    (frontCDPS k w).decide d = true := by
  rw [frontCDPS_decide_eq_ladderUnion]
  exact h

theorem frontCDPS_extends_ambidextrousCDPS (k w : Nat) (d : GenFam)
    (h : ambidextrousCDPS.decide d = true) :
    (frontCDPS k w).decide d = true := by
  simp only [frontCDPS, CDPS.union, h, Bool.or_true]

/-- `frontCDPS k w` strictly extends `ambidextrousCDPS` for every `k, w`,
    witnessed by `mgHouse4LinearDemo`. -/
theorem frontCDPS_strictly_extends_ambidextrousCDPS (k w : Nat) :
    (∀ d, ambidextrousCDPS.decide d = true → (frontCDPS k w).decide d = true) ∧
    (ambidextrousCDPS.decide mgHouse4LinearDemo = false ∧
      (frontCDPS k w).decide mgHouse4LinearDemo = true) := by
  refine ⟨frontCDPS_extends_ambidextrousCDPS k w, ambidextrousCDPS_rejects_mgHouse4LinearDemo, ?_⟩
  rw [frontCDPS_decide_eq_ladderUnion]
  have hfp := fullPillarCDPS_accepts_mgHouse4LinearDemo
  simp only [ladderUnion, commUnionCDPS, normUnionCDPS, maxCDPS, CDPS.union, hfp, Bool.true_or]

/-- `frontCDPS k w` strictly extends `fullPillarCDPS` for every `k, w`,
    witnessed by `ambidextrousWitness`. -/
theorem frontCDPS_strictly_extends_fullPillarCDPS (k w : Nat) :
    (∀ d, fullPillarCDPS.decide d = true → (frontCDPS k w).decide d = true) ∧
    (fullPillarCDPS.decide ambidextrousWitness = false ∧
      (frontCDPS k w).decide ambidextrousWitness = true) := by
  refine ⟨fun d hd => ?_, fullPillarCDPS_rejects_ambidextrousWitness,
    frontCDPS_extends_ambidextrousCDPS k w ambidextrousWitness ambidextrousCDPS_accepts_witness⟩
  rw [frontCDPS_decide_eq_ladderUnion]
  simp only [ladderUnion, commUnionCDPS, normUnionCDPS, maxCDPS, CDPS.union, hd, Bool.true_or]

/-- `frontCDPS 7 3` strictly extends `commUnionCDPS`, witnessed by `conjRejectWitness`. -/
theorem frontCDPS_7_3_strictly_extends_commUnionCDPS :
    (∀ d, commUnionCDPS.decide d = true → (frontCDPS 7 3).decide d = true) ∧
    (commUnionCDPS.decide conjRejectWitness = false ∧
      (frontCDPS 7 3).decide conjRejectWitness = true) := by
  refine ⟨fun d hd => ?_, commUnionCDPS_rejects_conjRejectWitness, ?_⟩
  · rw [frontCDPS_decide_eq_ladderUnion]
    exact ladderUnion_extends_commUnion 7 3 d hd
  · rw [frontCDPS_decide_eq_ladderUnion, ← peepUnionCDPS_decide_eq_ladderUnion_7_3]
    exact peepUnionCDPS_accepts_conjRejectWitness

/-! ## 4. Escape theorem for `frontCDPS k w` and semantic closure -/

/-- `ambidextrousCDPS` rejects `escapeFam d` for every `d`. -/
theorem ambidextrousCDPS_rejects_escapeFam (d : Nat) :
    ambidextrousCDPS.decide (escapeFam d) = false := by
  cases ha : ambidextrousCDPS.decide (escapeFam d) with
  | false => rfl
  | true =>
    have hm := ambidextrousCDPS_subsumed_by_maxCDPS (escapeFam d) ha
    rw [maxCDPS_rejects_escapeFam d] at hm
    cases hm

/-- `frontCDPS k w` rejects `escapeFam d` whenever `1 ≤ d` and `k ≤ d`. -/
theorem frontCDPS_rejects_escapeFam (k w d : Nat) (hd : 1 ≤ d) (hkd : k ≤ d) :
    (frontCDPS k w).decide (escapeFam d) = false := by
  rw [frontCDPS_decide_eq_ladderUnion]
  exact ladderUnion_rejects_escapeFam k w d hd hkd

/-- **PROVED (full `∀ k w`):** `frontCDPS k w` still has a nontrivial `UniformP`
    exact-parity escape `escapeFam (k + 1)`. -/
theorem frontCDPS_escape :
    ∀ k w : Nat, ∃ W : GenFam,
      (frontCDPS k w).decide W = false ∧
      UniformP W.inducedLang ∧
      (∃ x, W.inducedLang x) ∧ (∃ y, ¬ W.inducedLang y) := by
  intro k w
  refine ⟨escapeFam (k + 1),
    frontCDPS_rejects_escapeFam k w (k + 1) (by omega) (by omega),
    escapeFam_in_uniformP (k + 1),
    escapeFam_nontrivial (k + 1)⟩

/-- At every rung `(k, w)`, rejection by `frontCDPS k w` does not imply `¬ UniformP`. -/
theorem not_frontCDPS_rejectImpliesNotUniformP :
    ∀ k w : Nat, ¬ RejectImpliesNotUniformP (frontCDPS k w) := by
  intro k w h
  obtain ⟨W, hrej, hunif, _, _⟩ := frontCDPS_escape k w
  exact h W hrej hunif

/-- The noncomputable `semanticMaxCDPS` accepts everything `frontCDPS k w` accepts. -/
theorem semanticMaxCDPS_extends_frontCDPS (k w : Nat) (d : GenFam)
    (h : (frontCDPS k w).decide d = true) :
    semanticMaxCDPS.decide d = true := by
  rw [frontCDPS_decide_eq_ladderUnion] at h
  exact semanticMaxCDPS_extends_ladderUnion k w d h

/-- `semanticMaxCDPS` strictly extends `frontCDPS k w` and closes its escape `escapeFam (k + 1)`. -/
theorem semanticMaxCDPS_closes_frontCDPS_escape (k w : Nat) :
    (∀ d, (frontCDPS k w).decide d = true → semanticMaxCDPS.decide d = true) ∧
    (frontCDPS k w).decide (escapeFam (k + 1)) = false ∧
    semanticMaxCDPS.decide (escapeFam (k + 1)) = true :=
  ⟨semanticMaxCDPS_extends_frontCDPS k w,
   frontCDPS_rejects_escapeFam k w (k + 1) (by omega) (by omega),
   semanticMaxCDPS_accepts_escapeFam (k + 1)⟩

/-! ## 5. Demo verdict table for `frontCDPS 7 3` (proved by `rfl`) -/

theorem demo_front_mgHouse4 : (frontCDPS 7 3).decide mgHouse4LinearDemo = true := rfl
theorem demo_front_stabRank : (frontCDPS 7 3).decide stabRankDemo = true := rfl
theorem demo_front_cwCounterexample : (frontCDPS 7 3).decide cwCounterexample = true := rfl
theorem demo_front_ambidextrousWitness : (frontCDPS 7 3).decide ambidextrousWitness = true := rfl
theorem demo_front_strongRejectWitness : (frontCDPS 7 3).decide strongRejectWitness = true := rfl
theorem demo_front_commutingRejectWitness : (frontCDPS 7 3).decide commutingRejectWitness = true := rfl
theorem demo_front_conjRejectWitness : (frontCDPS 7 3).decide conjRejectWitness = true := rfl
theorem demo_front_wideWindowRejectWitness : (frontCDPS 7 3).decide wideWindowRejectWitness = false := rfl
theorem demo_front_escapeFam8 : (frontCDPS 7 3).decide (escapeFam 8) = false :=
  frontCDPS_rejects_escapeFam 7 3 8 (by omega) (by omega)

#print axioms frontCDPS_sound
#print axioms frontCDPS_decides_uniformP_both_ways
#print axioms peepUnionCDPS_decide_eq_ladderUnion_7_3
#print axioms ambidextrousCDPS_subsumed_by_widenedCDPS
#print axioms ambidextrousCDPS_subsumed_by_ladderUnion
#print axioms frontCDPS_decide_eq_ladderUnion
#print axioms frontCDPS_strictly_extends_ambidextrousCDPS
#print axioms frontCDPS_strictly_extends_fullPillarCDPS
#print axioms frontCDPS_7_3_strictly_extends_commUnionCDPS
#print axioms frontCDPS_escape
#print axioms not_frontCDPS_rejectImpliesNotUniformP
#print axioms semanticMaxCDPS_extends_frontCDPS
#print axioms semanticMaxCDPS_closes_frontCDPS_escape
#print axioms demo_front_mgHouse4
#print axioms demo_front_ambidextrousWitness
#print axioms demo_front_conjRejectWitness
#print axioms demo_front_wideWindowRejectWitness
#print axioms demo_front_escapeFam8

end FalsifierDSL
end PvsBQP
