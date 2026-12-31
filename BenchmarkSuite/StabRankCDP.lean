import BenchmarkSuite.DecidablePillars

/-!
# StabRank Complete Decision Procedure (CT-ECF, Pillar 1)

This standalone module packages Pillar 1, the quantitative stabilizer-splitting
family predicate

```
StabRankUniform.LogStabSplit f :=
  (∃ a b : Nat, ∀ n, (StabRankUniform.safeSplitWires (f n)).length ≤ a * Nat.log2 n + b) ∧
  (∀ n, ∀ br ∈ StabRankCore.condBranches (f n) (StabRankUniform.safeSplitWires (f n)),
    toffoliCount br.gates = 0)
```

as a first-class sound and complete decision procedure (CDP) in the Cone-Tableau
Envelope-Certified Family (CT-ECF) style, mirroring the public API of
`BenchmarkSuite.CliffordCDP`, `BenchmarkSuite.MatchgateCDP`,
`BenchmarkSuite.ExcitationCDP` and `BenchmarkSuite.SymSubspaceCDP`.

The envelope (`StabSplitEnvelopeFamily`, `StabSplitProfile`, `StabBranchProfile`),
the executable branch and prefix verifiers (`checkStabBranches`, `checkStabBranchesPrefix`,
with `checkStabBranches_eq_true_iff`), the decision procedure `decideLogStabSplit`,
the transport `StabSplitEnvelopeFamily.toConeTableau`, and the worked envelopes
`stabRankSepWitness_stabEnv` and `cutwidthSepWitness_stabEnv` already live in
`BenchmarkSuite.DecidablePillars`. This module does not duplicate that machinery; it
adds a Boolean CDP wrapper with explicit soundness/completeness iff theorems, and wires
positive decisions directly to `StabRankUniform.logStabSplit_in_uniformP`.

## Scope and Honesty

- **Target class:** Pillar 1, `LogStabSplit` families, decided on the CT-ECF envelope.
  Unlike the canonical-parser pillars, `LogStabSplit` is a conjunction: the number of
  safe split wires must be `O(log n)` (certified by `.logUpper`, or refuted by
  `.linearLower`), and every conditioned branch must be Toffoli-free (finite prefix
  checked executably, uniform tail certified by `.allZeroTail`, or refuted by a single
  finite branch counterexample).
- **Not full Clifford:** this decides Pillar 1 (`LogStabSplit`) only, and only for
  families presented with a CT-ECF envelope. It is not the full Clifford class
  `IsCliffordFamily` (covered by `BenchmarkSuite.CliffordCDP`), and it makes no claim
  about any other pillar.
- **Direct UniformP wire:** `stabRankCDP_in_uniformP` applies
  `StabRankUniform.logStabSplit_in_uniformP` directly, and
  `stabRankCDP_norm_in_uniformP` applies
  `StabRankUniform.normalizeConeTableau_logStabSplit_in_uniformP` directly. Neither
  goes through `sevenPillar_in_uniformP`.
- **Rejection is not hardness:** a `false` verdict means exactly
  `¬ StabRankUniform.LogStabSplit E.f`. It does NOT mean `¬ UniformP`: rejection by this
  pillar (or by all DSL pillars) does not establish non-membership in `UniformP`, since a
  family may be classically simulable by another route. The soundness that matters
  comes from the positive CT-ECF verdict wired to `logStabSplit_in_uniformP`.
- **External `DecidesQuantum`:** `DecidesQuantum E.f L` remains an external caller
  obligation; this module stays completely off the `DecidesQuantum` seam.
- **Cone-tableau transport:** `StabSplitEnvelopeFamily.toConeTableau` (defined in
  `BenchmarkSuite.DecidablePillars`) provides fixed-point transport for families that
  stabilize under `normalizeConeTableau` beyond a finite threshold `N1`, given a metric
  profile and a certified Toffoli-free branch tail.
- **Open status:** `P_eq_BQP_uniform` remains honestly open, as does
  `StabRankUniform.StabRankCoreCompressionOpen`.
- **Verification hygiene:** Zero `sorry`, zero `admit`, zero `native_decide`, default
  200,000 heartbeats, axioms restricted to `{propext, Classical.choice, Quot.sound}`.
-/

namespace PvsBQP
namespace PillarDSL

open PvsBQP.TableauToffoliCore
open PvsBQP.StabRankUniform
open PvsBQP.FullSeparationMatrix

/-! ## 1. Boolean CDP Wrapper and Soundness/Completeness -/

/-- Boolean CDP wrapper returning `true` iff `decideLogStabSplit E` accepts. -/
def stabRankCDP (E : StabSplitEnvelopeFamily) : Bool :=
  @decide _ (decideLogStabSplit E)

/-- Soundness and completeness of `stabRankCDP`: `true` iff `LogStabSplit E.f`. -/
theorem stabRankCDP_iff (E : StabSplitEnvelopeFamily) :
    stabRankCDP E = true ↔ StabRankUniform.LogStabSplit E.f := by
  unfold stabRankCDP
  exact @decide_eq_true_iff _ (decideLogStabSplit E)

/-- Negative soundness and completeness of `stabRankCDP`: `false` iff
    `¬ LogStabSplit E.f`. This is a statement about Pillar 1 membership only,
    not about `UniformP` membership. -/
theorem stabRankCDP_reject_iff (E : StabSplitEnvelopeFamily) :
    stabRankCDP E = false ↔ ¬ StabRankUniform.LogStabSplit E.f := by
  unfold stabRankCDP
  exact @decide_eq_false_iff_not _ (decideLogStabSplit E)

/-! ## 2. Direct Soundness to `UniformP` (External `DecidesQuantum`) -/

/-- Direct soundness of an accepted StabRank envelope against
    `StabRankUniform.logStabSplit_in_uniformP` (leaving `DecidesQuantum` as an external
    caller obligation). -/
theorem stabRankCDP_in_uniformP {L : Language} (E : StabSplitEnvelopeFamily)
    (hU : PUniformQuantum E.f)
    (hAnc : PolyBounded (fun n => (E.f n).ancillas))
    (hGates : PolyBounded (fun n => (E.f n).gates.length))
    (hDec : DecidesQuantum E.f L)
    (h : StabRankUniform.LogStabSplit E.f) :
    UniformP L :=
  StabRankUniform.logStabSplit_in_uniformP hU hAnc hGates hDec h

/-- Boolean form of `stabRankCDP_in_uniformP`: if `stabRankCDP E = true`, then any
    language decided by `E.f` (with the uniformity, size and `DecidesQuantum`
    obligations supplied) belongs to `UniformP`. -/
theorem stabRankCDP_accept_in_uniformP {L : Language} (E : StabSplitEnvelopeFamily)
    (hU : PUniformQuantum E.f)
    (hAnc : PolyBounded (fun n => (E.f n).ancillas))
    (hGates : PolyBounded (fun n => (E.f n).gates.length))
    (hDec : DecidesQuantum E.f L)
    (h : stabRankCDP E = true) :
    UniformP L :=
  StabRankUniform.logStabSplit_in_uniformP hU hAnc hGates hDec ((stabRankCDP_iff E).mp h)

/-- Post-`normalizeConeTableau` soundness to `UniformP`, directly via
    `StabRankUniform.normalizeConeTableau_logStabSplit_in_uniformP`: if
    `normalizeConeTableau ∘ f` satisfies `LogStabSplit`, then any language decided by
    `f` belongs to `UniformP`. -/
theorem stabRankCDP_norm_in_uniformP {L : Language} (f : QuantumFamily)
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hDec : DecidesQuantum f L)
    (h : StabRankUniform.LogStabSplit (fun n => normalizeConeTableau (f n))) :
    UniformP L :=
  StabRankUniform.normalizeConeTableau_logStabSplit_in_uniformP hU hAnc hGates hDec h

/-! ## 3. Worked Accept and Reject Demos (Kernel-Checked) -/

/-- **ACCEPT demo:** `stabRankCDP` accepts `stabRankSepWitness`, using the existing
    `stabRankSepWitness_stabEnv` envelope (`N0 = 0`, `.full (.logUpper 0 4 ...) (.allZeroTail ...)`),
    by kernel reduction. -/
theorem stabRankSepWitness_cdp_accept :
    stabRankCDP stabRankSepWitness_stabEnv = true := by
  decide

/-- `stabRankSepWitness` satisfies `LogStabSplit`, recovered through `stabRankCDP_iff`. -/
theorem stabRankSepWitness_cdp_decided_logStabSplit :
    StabRankUniform.LogStabSplit stabRankSepWitness :=
  (stabRankCDP_iff stabRankSepWitness_stabEnv).mp stabRankSepWitness_cdp_accept

/-- **REJECT demo:** `stabRankCDP` rejects `cutwidthSepWitness`, using the existing
    `cutwidthSepWitness_stabEnv` envelope (`.branchCounterexample 0`), by kernel
    reduction. -/
theorem cutwidthSepWitness_stabrank_cdp_reject :
    stabRankCDP cutwidthSepWitness_stabEnv = false := by
  decide

/-- `cutwidthSepWitness` does not satisfy `LogStabSplit`, recovered through
    `stabRankCDP_reject_iff`. Note `cutwidthSepWitness` is nevertheless in
    `UniformP` (via `LogCutwidth`), illustrating that pillar rejection is not
    non-membership in `UniformP`. -/
theorem cutwidthSepWitness_cdp_decided_not_logStabSplit :
    ¬ StabRankUniform.LogStabSplit cutwidthSepWitness :=
  (stabRankCDP_reject_iff cutwidthSepWitness_stabEnv).mp cutwidthSepWitness_stabrank_cdp_reject

end PillarDSL
end PvsBQP
