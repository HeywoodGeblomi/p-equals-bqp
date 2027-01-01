import BenchmarkSuite.DecidablePillars

/-!
# Cutwidth Complete Decision Procedure (CT-ECF, Pillar 2)

This standalone module packages Pillar 2, the quantitative cutwidth-bounded
family predicate

```
CutwidthUniform.LogCutwidth f :=
  ∃ a b : Nat, ∀ n, cutwidth (f n) ≤ a * Nat.log2 n + b
```

as a first-class sound and complete decision procedure (CDP) in the Cone-Tableau
Envelope-Certified Family (CT-ECF) style, mirroring the public API of
`BenchmarkSuite.CliffordCDP`, `BenchmarkSuite.MatchgateCDP`,
`BenchmarkSuite.ExcitationCDP`, `BenchmarkSuite.SymSubspaceCDP` and
`BenchmarkSuite.StabRankCDP`.

The envelope (`CutwidthEnvelope` as `QuantEnvelopeFamily (fun c => cutwidth c)`),
the decision procedure `decideLogCutwidth`, the metric-profile machinery
(`.logUpper` / `.linearLower`), and the worked envelopes
`cutwidthSepWitness_cwEnv` and `treewidthSepWitness_cwEnv` already live in
`BenchmarkSuite.DecidablePillars`. This module does not duplicate that machinery; it
adds a Boolean CDP wrapper with explicit soundness/completeness iff theorems, and wires
positive decisions directly to `CutwidthUniform.logCutwidth_in_uniformP`.

## Scope and Honesty

- **Target class:** Pillar 2, `LogCutwidth` families, decided on the CT-ECF quantitative
  envelope. Acceptance is certified by a `.logUpper a b …` profile; rejection is certified
  by a `.linearLower …` growth certificate. This is a pure metric predicate (no structural
  branch check), unlike Pillar 1 `LogStabSplit`.
- **Not Treewidth:** this decides Pillar 2 (`LogCutwidth`) only. Automatic inclusion
  `LogCutwidth → LogTreewidth` is already recorded in `DecidablePillars` as
  `cutwidthEnvelope_implies_logTreewidth`; the converse fails, and the reject demo below
  uses a Treewidth-accepting witness that is cutwidth-linear.
- **Direct UniformP wire:** `cutwidthCDP_in_uniformP` applies
  `CutwidthUniform.logCutwidth_in_uniformP` directly, and
  `cutwidthCDP_norm_in_uniformP` applies
  `CutwidthUniform.normalizeConeTableau_logCutwidth_in_uniformP` directly. Neither
  goes through `sevenPillar_in_uniformP` (contrast `cutwidthEnvelope_in_uniformP` in
  `DecidablePillars`, which still routes through the seven-pillar disjunction).
- **Rejection is not hardness:** a `false` verdict means exactly
  `¬ CutwidthUniform.LogCutwidth E.f`. It does NOT mean `¬ UniformP`: rejection by this
  pillar (or by all DSL pillars) does not establish non-membership in `UniformP`, since a
  family may be classically simulable by another route. The soundness that matters
  comes from the positive CT-ECF verdict wired to `logCutwidth_in_uniformP`.
- **External `DecidesQuantum`:** `DecidesQuantum E.f L` remains an external caller
  obligation; this module stays completely off the `DecidesQuantum` seam.
- **Open status:** `P_eq_BQP_uniform` remains honestly open.
- **Verification hygiene:** Zero `sorry`, zero `admit`, zero `native_decide`, default
  200,000 heartbeats, axioms restricted to `{propext, Classical.choice, Quot.sound}`.
-/

namespace PvsBQP
namespace PillarDSL

open PvsBQP.TableauToffoliCore
open PvsBQP.CutwidthUniform
open PvsBQP.FullSeparationMatrix

/-! ## 1. Boolean CDP Wrapper and Soundness/Completeness -/

/-- Boolean CDP wrapper returning `true` iff `decideLogCutwidth E` accepts. -/
def cutwidthCDP (E : CutwidthEnvelope) : Bool :=
  @decide _ (decideLogCutwidth E)

/-- Soundness and completeness of `cutwidthCDP`: `true` iff `LogCutwidth E.f`. -/
theorem cutwidthCDP_iff (E : CutwidthEnvelope) :
    cutwidthCDP E = true ↔ CutwidthUniform.LogCutwidth E.f := by
  unfold cutwidthCDP
  exact @decide_eq_true_iff _ (decideLogCutwidth E)

/-- Negative soundness and completeness of `cutwidthCDP`: `false` iff
    `¬ LogCutwidth E.f`. This is a statement about Pillar 2 membership only,
    not about `UniformP` membership. -/
theorem cutwidthCDP_reject_iff (E : CutwidthEnvelope) :
    cutwidthCDP E = false ↔ ¬ CutwidthUniform.LogCutwidth E.f := by
  unfold cutwidthCDP
  exact @decide_eq_false_iff_not _ (decideLogCutwidth E)

/-! ## 2. Direct Soundness to `UniformP` (External `DecidesQuantum`) -/

/-- Direct soundness of an accepted Cutwidth envelope against
    `CutwidthUniform.logCutwidth_in_uniformP` (leaving `DecidesQuantum` as an external
    caller obligation). -/
theorem cutwidthCDP_in_uniformP {L : Language} (E : CutwidthEnvelope)
    (hU : PUniformQuantum E.f)
    (hAnc : PolyBounded (fun n => (E.f n).ancillas))
    (hGates : PolyBounded (fun n => (E.f n).gates.length))
    (hDec : DecidesQuantum E.f L)
    (h : CutwidthUniform.LogCutwidth E.f) :
    UniformP L :=
  CutwidthUniform.logCutwidth_in_uniformP hU hAnc hGates hDec h

/-- Boolean form of `cutwidthCDP_in_uniformP`: if `cutwidthCDP E = true`, then any
    language decided by `E.f` (with the uniformity, size and `DecidesQuantum`
    obligations supplied) belongs to `UniformP`. -/
theorem cutwidthCDP_accept_in_uniformP {L : Language} (E : CutwidthEnvelope)
    (hU : PUniformQuantum E.f)
    (hAnc : PolyBounded (fun n => (E.f n).ancillas))
    (hGates : PolyBounded (fun n => (E.f n).gates.length))
    (hDec : DecidesQuantum E.f L)
    (h : cutwidthCDP E = true) :
    UniformP L :=
  CutwidthUniform.logCutwidth_in_uniformP hU hAnc hGates hDec ((cutwidthCDP_iff E).mp h)

/-- Post-`normalizeConeTableau` soundness to `UniformP`, directly via
    `CutwidthUniform.normalizeConeTableau_logCutwidth_in_uniformP`: if
    `normalizeConeTableau ∘ f` satisfies `LogCutwidth`, then any language decided by
    `f` belongs to `UniformP`. -/
theorem cutwidthCDP_norm_in_uniformP {L : Language} (f : QuantumFamily)
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hDec : DecidesQuantum f L)
    (h : CutwidthUniform.LogCutwidth (fun n => normalizeConeTableau (f n))) :
    UniformP L :=
  CutwidthUniform.normalizeConeTableau_logCutwidth_in_uniformP hU hAnc hGates hDec h

/-! ## 3. Worked Accept and Reject Demos (Kernel-Checked) -/

/-- **ACCEPT demo:** `cutwidthCDP` accepts `cutwidthSepWitness`, using the existing
    `cutwidthSepWitness_cwEnv` envelope (`N0 = 0`, `.logUpper 0 3 …`),
    by kernel reduction. -/
theorem cutwidthSepWitness_cdp_accept :
    cutwidthCDP cutwidthSepWitness_cwEnv = true := by
  decide

/-- `cutwidthSepWitness` satisfies `LogCutwidth`, recovered through `cutwidthCDP_iff`. -/
theorem cutwidthSepWitness_cdp_decided_logCutwidth :
    CutwidthUniform.LogCutwidth cutwidthSepWitness :=
  (cutwidthCDP_iff cutwidthSepWitness_cwEnv).mp cutwidthSepWitness_cdp_accept

/-- **REJECT demo:** `cutwidthCDP` rejects `treewidthSepWitness`, using the existing
    `treewidthSepWitness_cwEnv` envelope (`.linearLower 1 0 …`), by kernel
    reduction. -/
theorem treewidthSepWitness_cutwidth_cdp_reject :
    cutwidthCDP treewidthSepWitness_cwEnv = false := by
  decide

/-- `treewidthSepWitness` does not satisfy `LogCutwidth`, recovered through
    `cutwidthCDP_reject_iff`. Note `treewidthSepWitness` is nevertheless in
    `UniformP` (via `LogTreewidth`), illustrating that pillar rejection is not
    non-membership in `UniformP`. -/
theorem treewidthSepWitness_cdp_decided_not_logCutwidth :
    ¬ CutwidthUniform.LogCutwidth treewidthSepWitness :=
  (cutwidthCDP_reject_iff treewidthSepWitness_cwEnv).mp treewidthSepWitness_cutwidth_cdp_reject

end PillarDSL
end PvsBQP
