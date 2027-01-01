# CDPS Frontier Map (`falsifier-dsl-v2`)

One-page ledger of the Complete Decision Procedure System (CDPS) ladder on `HeywoodGeblomi/p-equals-bqp` (branch `falsifier-dsl-v2`). Every Lean file below builds green with `0` warnings, no `sorry`, no `native_decide`, and only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Rung-by-Rung Ladder

| Rung | File | What it accepts | Escape witness (`UniformP`, nontrivial) | Headline theorems | Commit SHA(s) |
| :--- | :--- | :--- | :--- | :--- | :--- |
| 0. Base CDPs | `WidenedCDP.lean`, `SymSubspaceCDP.lean`, `PillarCDP.lean`, `ThresholdCDP.lean` | Zero-promise complete-on-fragment simulators for Cutwidth, SymSubspace, full Matchgate (incl. house4), StabRank (2/3-threshold), and 3 widened fragments | `cwCounterexample` (escapes Cutwidth/pillars) | `decideFullPillarCDP_in_uniformP`, `decideWidenedCDP_in_uniformP` | `0b6cca1`, `7e8bcac`, `1869cf3` |
| 1. Pillar CDPS | `CDPS.lean` | `fullPillarCDPS`: union of Cutwidth, SymSubspace, Matchgate, StabRank under the χ-bit `CDPS` interface | `cwCounterexample` | `fullPillarCDPS_decide_eq_components`, `not_fullPillarCDPS_rejectImpliesNotUniformP` | `7666c70` |
| 2. Grand Union | `MaxCDPS.lean` | `maxCDPS`: `fullPillarCDPS ∪ widenedCDPS ∪ hFreeCDPS` (8 checkers; `hFreeCDPS` proved subsumed by `classicalThenCliffordCDPS`) | `strongRejectWitness` | `maxCDPS_sound`, `hFreeCDPS_subsumed`, `maxCDPS_coverage_summary` | `24bffff` |
| 2b. Escape witness | `StrongRejectWitness.lean` | (Escape analysis for `maxCDPS`) | `strongRejectWitness` (exact parity padded with `H·H` and `Tof·Tof`) | `strongRejectWitness_in_uniformP`, `not_maxCDPS_rejectImpliesNotUniformP_strong` | `01086c7` |
| 3. Pair-cancel | `NormMaxCDPS.lean` | `normUnionCDPS`: `maxCDPS` + adjacent self-inverse cancellation (`cancelPairs`); accepts `strongRejectWitness` | `commutingRejectWitness` (non-adjacent cancelling pairs separated by commuting `X`) | `normUnionCDPS_strictly_extends_maxCDPS`, `not_normUnionCDPS_rejectImpliesNotUniformP` | `d014ec0` |
| 4. Commute-cancel | `CommNormCDPS.lean` | `commUnionCDPS`: `normUnionCDPS` + commutation-aware cancellation; accepts `commutingRejectWitness` | `conjRejectWitness` (5-gate conjugated identity gadgets) | `commUnionCDPS_strictly_extends_normUnionCDPS`, `not_commUnionCDPS_rejectImpliesNotUniformP` | `2a6776d` |
| 5. Fixed peephole | `PeepholeCDPS.lean` | `peepUnionCDPS`: `commUnionCDPS` + bounded `(k=7, w=3)` exact identity-window peephole; accepts `conjRejectWitness` | `wideWindowRejectWitness` (10- and 9-gate identity gadgets) | `peepUnionCDPS_strictly_extends_commUnionCDPS`, `not_peepUnionCDPS_rejectImpliesNotUniformP` | `20544d1` |
| 6. Parametric ladder | `LadderCDPS.lean` | `ladderUnion k w`: `commUnionCDPS` + parametric `(k, w)`-peephole (`peepUnionCDPS = ladderUnion 7 3`) | `escapeFam (k + 1)` (exact parity + two `3d+4`-gate identity chains, `d = k+1`) | `ladder_escape`, `not_ladderUnion_rejectImpliesNotUniformP` | `e47b3b8`, `321bae3` |
| 7. Semantic closure (noncomputable) | `SemanticCostCDPS.lean` | `semanticMaxCDPS`: language-equivalence-invariant closure of `maxCDPS` (plus GF(2) repetition-code recovery bound `M+T ≥ ⌊(d-1)/2⌋`) | **Closes `escapeFam d` for all `d`** (noncomputable) | `semanticMaxCDPS_closes_ladder_escape`, `semanticMagicCost_escapeFam`, `repCode_adaptive_recovery_cost_ge` | `cf72451`, `eec2a1c`, `d57daf9` |
| 8. Ambidextrous lane specialization | `AmbidextrousCDPS.lean` | `ambidextrousCDPS`: arithmetic lane `A` / Boolean lane `B` with Toffoli+H bridges backed by `decideWidenedCDP` (plus 5 constants & prime peat open question) | Subsumed by `widenedCDPS`; rejects `mgHouse4LinearDemo` and `escapeFam d` | `ambidextrousCDPS_sound`, `ambidextrousCDPS_accepts_witness`, `all_five_nonInteger_of_bracket` | `b38bf3e` |
| 9. Front-line computable union | `FrontCDPS.lean` | `frontCDPS k w := (ladderUnion k w).union ambidextrousCDPS` (exact subsumption proved: `decide` equals `ladderUnion k w`; `rfl` demo table) | `escapeFam (k + 1)` for every `(k, w)` | `ambidextrousCDPS_subsumed_by_widenedCDPS`, `frontCDPS_decide_eq_ladderUnion`, `frontCDPS_escape`, `semanticMaxCDPS_closes_frontCDPS_escape` | `c55cf79` |

## Adjacent Inference-Rule Audit

* **`PathTubeIndependence.lean` (`757f308`):** Exact `n²`-scaled integer covariance decomposition (`covScaled_estimates_decomp`) for PathTube (arXiv:2612.44801, Eqs. 9–12) plus a 4-point zero-mean counterexample (`ce_indep_overstates_and_flips_ranking`) showing correlated errors make the independence SNR rule output a plausible `< 1` value (`121/126`) that overstates `est1` (true `9/14`) and falsely ranks it above `est2` (true `9/13`). Corrects an inference rule; certifies neither experiment.

## Wired to `main` Pillars (`MainPillarCDPS.lean`)

`MainPillarCDPS.lean` bridges all 8 root `BenchmarkSuite.*CDP` checkers on `main` (namespace `PvsBQP.PillarDSL`) into the `falsifier-dsl-v2` `CDPS` interface over `GenFam` via computable option-valued envelope constructors `to<Pillar>Envelope : GenFam → Option <MainEnvelope>` with `E.f = d.eval` definitionally (so induced languages agree by `rfl`):

* **8 wired pillar instances:** `mainCliffordCDPS`, `mainCutwidthCDPS`, `mainExcitationCDPS`, `mainHeisenbergCDPS`, `mainMatchgateCDPS`, `mainStabRankCDPS`, `mainSymSubspaceCDPS`, `mainTreewidthCDPS`, and their union `mainPillarCDPS`. Each calls `PillarDSL.<pillar>CDP` directly, wires external `DecidesQuantum` soundness into `PillarDSL.<pillar>CDP_accept_in_uniformP` (`cliffordEnvelope_in_uniformP` for Clifford), and discharges zero-promise `CDPS.sound` / `CDPS.bothWays` via the exact classical compilers.
* **Subsumption findings:**
  - The 4 old duplicate pillar deciders (`cutwidthCDPS`, `symSubspaceCDPS`, `matchgateCDPS`, `stabRankCDPS`) are pointwise identical to their `main`-wired counterparts; `mainPillarCDPS` **strictly extends** `fullPillarCDPS` (witnessed by `cliffordAllHDemo` and `excitationDemo`).
  - On `GenFam`, all 4 newly bridged main pillars are subsumed by `widenedCDPS ∪ fullPillarCDPS`: `mainCliffordCDPS ⊆ constToffoliCDPS`, `mainHeisenbergCDPS = constToffoliCDPS` (`LogHeisenbergSplit` is broader on general `QuantumFamily`), `mainTreewidthCDPS = cutwidthCDPS` (`LogTreewidth` is broader on general `QuantumFamily`), and `mainExcitationCDPS ⊆ constHadamardCDPS` (finite unlooped `.excSeq`).
  - Consequently `wiredMaxCDPS` decides identically to `maxCDPS`, and `wiredFrontCDPS k w` decides identically to `frontCDPS k w`.
* **Escape & closure transfer:** `wiredFrontCDPS_escape` proves `escapeFam (k + 1)` still escapes `wiredFrontCDPS k w` for every `(k, w)`, `not_wiredFrontCDPS_rejectImpliesNotUniformP` rules out the forbidden reject inference, and `semanticMaxCDPS_closes_wiredFrontCDPS_escape` closes the escape noncomputably.
* **Deprecated duplicates (not deleted):** `PillarCDP.lean`, `CutwidthDecider.lean`, `MatchgateDecider.lean`, `StabRankDecider.lean`, `SymSubspaceDecider.lean`, and `SymSubspaceCDP.lean` are marked deprecated in their docstrings and retained for backward compatibility.

## Honest Boundary

1. **Syntactic normalizers always escape:** `frontCDPS_escape` / `ladder_escape` prove that for every fixed syntactic peephole budget `(k, w)`, padding exact parity with longer constant-wire identity gadgets escapes the computable stack.
2. **Semantic closure is noncomputable:** `semanticMaxCDPS` closes the entire syntactic ladder (`semanticMaxCDPS_closes_frontCDPS_escape`), but relies on `Classical.choice` over `LangEquiv` and is not an executable decision procedure.
3. **Subsumptions are explicit:** `hFreeCDPS` is subsumed by `classicalThenCliffordCDPS`, `peepUnionCDPS` is the `(7, 3)` specialization of `ladderUnion k w`, and `ambidextrousCDPS` is subsumed by `widenedCDPS ⊆ maxCDPS ⊆ ladderUnion k w`.
4. **P vs BQP remains open:** Every CDPS here is sound and complete on its own fragment; a `false` verdict means "outside this fragment", never "outside `P`".
