import BenchmarkSuite.DecidablePillars

/-!
# Treewidth Complete Decision Procedure (CT-ECF, Pillar 7)

This standalone module packages Pillar 7, the quantitative treewidth-bounded
family predicate

```
TreewidthUniform.LogTreewidth f :=
  ∃ a b : Nat, ∀ n, treewidth (f n) ≤ a * Nat.log2 n + b
```

as a first-class sound and complete decision procedure (CDP) in the Cone-Tableau
Envelope-Certified Family (CT-ECF) style, mirroring the public API of
`BenchmarkSuite.CliffordCDP`, `BenchmarkSuite.MatchgateCDP`,
`BenchmarkSuite.ExcitationCDP`, `BenchmarkSuite.SymSubspaceCDP`,
`BenchmarkSuite.StabRankCDP`, `BenchmarkSuite.CutwidthCDP` and
`BenchmarkSuite.HeisenbergCDP`.

The envelope (`TreewidthEnvelope` as `QuantEnvelopeFamily (fun c => treewidth c)`),
the decision procedure `decideLogTreewidth`, the metric-profile machinery
(`.logUpper` / `.linearLower`), the automatic inclusion
`LogCutwidth → LogTreewidth`, and the worked envelopes
`treewidthSepWitness_twEnv` and `heisenberg_vs_treewidth_env` already live in
`BenchmarkSuite.DecidablePillars`. This module does not duplicate that machinery; it
adds a Boolean CDP wrapper with explicit soundness/completeness iff theorems, and wires
positive decisions directly to `TreewidthUniform.treewidth_in_uniformP`.

## Scope and Honesty

- **Target class:** Pillar 7, `LogTreewidth` families, decided on the CT-ECF quantitative
  envelope. Acceptance is certified by a `.logUpper a b …` profile; rejection is certified
  by a `.linearLower …` growth certificate. Like Pillars 2 and 5 this is a pure metric
  predicate (no structural branch check).
- **Strict generalization of Cutwidth:** every `LogCutwidth` family is `LogTreewidth`
  (`logTreewidth_of_logCutwidth` / `cutwidthEnvelope_implies_logTreewidth` in
  `DecidablePillars`). The converse fails — the accept demo below is a Treewidth family
  that is cutwidth-linear (already rejected by `BenchmarkSuite.CutwidthCDP`).
- **Direct UniformP wire:** `treewidthCDP_in_uniformP` applies
  `TreewidthUniform.treewidth_in_uniformP` directly, and
  `treewidthCDP_norm_in_uniformP` applies
  `TreewidthUniform.normalizeConeTableau_treewidth_in_uniformP` directly. Neither
  goes through `sevenPillar_in_uniformP` (contrast `treewidthEnvelope_in_uniformP` in
  `DecidablePillars`, which still routes through the seven-pillar disjunction).
- **Rejection is not hardness:** a `false` verdict means exactly
  `¬ TreewidthUniform.LogTreewidth E.f`. It does NOT mean `¬ UniformP`: rejection by this
  pillar (or by all DSL pillars) does not establish non-membership in `UniformP`, since a
  family may be classically simulable by another route. The soundness that matters
  comes from the positive CT-ECF verdict wired to `treewidth_in_uniformP`.
- **External `DecidesQuantum`:** `DecidesQuantum E.f L` remains an external caller
  obligation; this module stays completely off the `DecidesQuantum` seam.
- **Open status:** `P_eq_BQP_uniform` remains honestly open.
- **Verification hygiene:** Zero `sorry`, zero `admit`, zero `native_decide`, default
  200,000 heartbeats, axioms restricted to `{propext, Classical.choice, Quot.sound}`.
-/

namespace PvsBQP
namespace PillarDSL

open PvsBQP.TableauToffoliCore
open PvsBQP.TreewidthUniform
open PvsBQP.FullSeparationMatrix

/-! ## 1. Boolean CDP Wrapper and Soundness/Completeness -/

/-- Boolean CDP wrapper returning `true` iff `decideLogTreewidth E` accepts. -/
def treewidthCDP (E : TreewidthEnvelope) : Bool :=
  @decide _ (decideLogTreewidth E)

/-- Soundness and completeness of `treewidthCDP`: `true` iff `LogTreewidth E.f`. -/
theorem treewidthCDP_iff (E : TreewidthEnvelope) :
    treewidthCDP E = true ↔ TreewidthUniform.LogTreewidth E.f := by
  unfold treewidthCDP
  exact @decide_eq_true_iff _ (decideLogTreewidth E)

/-- Negative soundness and completeness of `treewidthCDP`: `false` iff
    `¬ LogTreewidth E.f`. This is a statement about Pillar 7 membership only,
    not about `UniformP` membership. -/
theorem treewidthCDP_reject_iff (E : TreewidthEnvelope) :
    treewidthCDP E = false ↔ ¬ TreewidthUniform.LogTreewidth E.f := by
  unfold treewidthCDP
  exact @decide_eq_false_iff_not _ (decideLogTreewidth E)

/-! ## 2. Direct Soundness to `UniformP` (External `DecidesQuantum`) -/

/-- Direct soundness of an accepted Treewidth envelope against
    `TreewidthUniform.treewidth_in_uniformP` (leaving `DecidesQuantum` as an external
    caller obligation). -/
theorem treewidthCDP_in_uniformP {L : Language} (E : TreewidthEnvelope)
    (hU : PUniformQuantum E.f)
    (hAnc : PolyBounded (fun n => (E.f n).ancillas))
    (hGates : PolyBounded (fun n => (E.f n).gates.length))
    (hDec : DecidesQuantum E.f L)
    (h : TreewidthUniform.LogTreewidth E.f) :
    UniformP L :=
  TreewidthUniform.treewidth_in_uniformP hU hAnc hGates hDec h

/-- Boolean form of `treewidthCDP_in_uniformP`: if `treewidthCDP E = true`, then any
    language decided by `E.f` (with the uniformity, size and `DecidesQuantum`
    obligations supplied) belongs to `UniformP`. -/
theorem treewidthCDP_accept_in_uniformP {L : Language} (E : TreewidthEnvelope)
    (hU : PUniformQuantum E.f)
    (hAnc : PolyBounded (fun n => (E.f n).ancillas))
    (hGates : PolyBounded (fun n => (E.f n).gates.length))
    (hDec : DecidesQuantum E.f L)
    (h : treewidthCDP E = true) :
    UniformP L :=
  TreewidthUniform.treewidth_in_uniformP hU hAnc hGates hDec ((treewidthCDP_iff E).mp h)

/-- Post-`normalizeConeTableau` soundness to `UniformP`, directly via
    `TreewidthUniform.normalizeConeTableau_treewidth_in_uniformP`: if
    `normalizeConeTableau ∘ f` satisfies `LogTreewidth`, then any language decided by
    `f` belongs to `UniformP`. -/
theorem treewidthCDP_norm_in_uniformP {L : Language} (f : QuantumFamily)
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hDec : DecidesQuantum f L)
    (h : TreewidthUniform.LogTreewidth (fun n => normalizeConeTableau (f n))) :
    UniformP L :=
  TreewidthUniform.normalizeConeTableau_treewidth_in_uniformP hU hAnc hGates hDec h

/-! ## 3. Worked Accept and Reject Demos (Kernel-Checked) -/

/-- **ACCEPT demo:** `treewidthCDP` accepts `treewidthSepWitness`, using the existing
    `treewidthSepWitness_twEnv` envelope (`N0 = 0`, `.logUpper 0 4 …`), by kernel
    reduction. -/
theorem treewidthSepWitness_cdp_accept :
    treewidthCDP treewidthSepWitness_twEnv = true := by
  decide

/-- `treewidthSepWitness` satisfies `LogTreewidth`, recovered through `treewidthCDP_iff`. -/
theorem treewidthSepWitness_cdp_decided_logTreewidth :
    TreewidthUniform.LogTreewidth treewidthSepWitness :=
  (treewidthCDP_iff treewidthSepWitness_twEnv).mp treewidthSepWitness_cdp_accept

/-- **REJECT demo:** `treewidthCDP` rejects `heisenbergSepWitness`, using the existing
    `heisenberg_vs_treewidth_env` envelope (`.linearLower 1 1 …`), by kernel reduction. -/
theorem heisenbergSepWitness_treewidth_cdp_reject :
    treewidthCDP heisenberg_vs_treewidth_env = false := by
  decide

/-- `heisenbergSepWitness` does not satisfy `LogTreewidth`, recovered through
    `treewidthCDP_reject_iff`. Note `heisenbergSepWitness` is nevertheless in
    `UniformP` (via `LogHeisenbergSplit`), illustrating that pillar rejection is not
    non-membership in `UniformP`. -/
theorem heisenbergSepWitness_cdp_decided_not_logTreewidth :
    ¬ TreewidthUniform.LogTreewidth heisenbergSepWitness :=
  (treewidthCDP_reject_iff heisenberg_vs_treewidth_env).mp heisenbergSepWitness_treewidth_cdp_reject

end PillarDSL
end PvsBQP
