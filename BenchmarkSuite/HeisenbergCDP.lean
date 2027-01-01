import BenchmarkSuite.DecidablePillars

/-!
# Heisenberg Complete Decision Procedure (CT-ECF, Pillar 5)

This standalone module packages Pillar 5, the quantitative Heisenberg
active-split family predicate

```
HeisenbergUniform.LogHeisenbergSplit f :=
  ∃ a b : Nat, ∀ n, heisenbergActiveSplits (f n) ≤ a * Nat.log2 n + b
```

as a first-class sound and complete decision procedure (CDP) in the Cone-Tableau
Envelope-Certified Family (CT-ECF) style, mirroring the public API of
`BenchmarkSuite.CliffordCDP`, `BenchmarkSuite.MatchgateCDP`,
`BenchmarkSuite.ExcitationCDP`, `BenchmarkSuite.SymSubspaceCDP`,
`BenchmarkSuite.StabRankCDP` and `BenchmarkSuite.CutwidthCDP`.

The envelope (`HeisenbergEnvelope` as
`QuantEnvelopeFamily (fun c => heisenbergActiveSplits c)`), the decision procedure
`decideLogHeisenbergSplit`, the metric-profile machinery (`.logUpper` / `.linearLower`),
the cone-tableau transport `QuantEnvelopeFamily.toConeTableau`, and the worked envelopes
`heisenbergSepWitness_heisEnv`, `heisenbergSepWitness_normHeisEnv` and
`cutwidth_vs_heisenberg_env` already live in `BenchmarkSuite.DecidablePillars`. This
module does not duplicate that machinery; it adds a Boolean CDP wrapper with explicit
soundness/completeness iff theorems, and wires positive decisions directly to
`HeisenbergUniform.heisenberg_in_uniformP`.

## Scope and Honesty

- **Target class:** Pillar 5, `LogHeisenbergSplit` families, decided on the CT-ECF
  quantitative envelope. Acceptance is certified by a `.logUpper a b …` profile;
  rejection is certified by a `.linearLower …` growth certificate. Like Pillar 2
  (`LogCutwidth`) this is a pure metric predicate, with no structural branch check.
- **Not full Clifford, not Treewidth:** this decides Pillar 5 only, and makes no claim
  about any other pillar.
- **Direct UniformP wire:** `heisenbergCDP_in_uniformP` applies
  `HeisenbergUniform.heisenberg_in_uniformP` directly, and
  `heisenbergCDP_norm_in_uniformP` applies
  `HeisenbergUniform.normalizeConeTableau_heisenberg_in_uniformP` directly. Neither
  goes through `sevenPillar_in_uniformP` (contrast `heisenbergEnvelope_in_uniformP`
  in `BenchmarkSuite.DecidablePillars`, which still routes through the seven-pillar
  disjunction).
- **Rejection is not hardness:** a `false` verdict means exactly
  `¬ HeisenbergUniform.LogHeisenbergSplit E.f`. It does NOT mean `¬ UniformP`:
  rejection by this pillar (or by all DSL pillars) does not establish non-membership
  in `UniformP`, since a family may be classically simulable by another route. The
  soundness that matters comes from the positive CT-ECF verdict wired to
  `heisenberg_in_uniformP`.
- **External `DecidesQuantum`:** `DecidesQuantum E.f L` remains an external caller
  obligation; this module stays completely off the `DecidesQuantum` seam.
- **Open status:** `P_eq_BQP_uniform` remains honestly open.
- **Verification hygiene:** Zero `sorry`, zero `admit`, zero `native_decide`, default
  200,000 heartbeats, axioms restricted to `{propext, Classical.choice, Quot.sound}`.
-/

namespace PvsBQP
namespace PillarDSL

open PvsBQP.TableauToffoliCore
open PvsBQP.HeisenbergUniform
open PvsBQP.FullSeparationMatrix

/-! ## 1. Boolean CDP Wrapper and Soundness/Completeness -/

/-- Boolean CDP wrapper returning `true` iff `decideLogHeisenbergSplit E` accepts. -/
def heisenbergCDP (E : HeisenbergEnvelope) : Bool :=
  @decide _ (decideLogHeisenbergSplit E)

/-- Soundness and completeness of `heisenbergCDP`: `true` iff `LogHeisenbergSplit E.f`. -/
theorem heisenbergCDP_iff (E : HeisenbergEnvelope) :
    heisenbergCDP E = true ↔ HeisenbergUniform.LogHeisenbergSplit E.f := by
  unfold heisenbergCDP
  exact @decide_eq_true_iff _ (decideLogHeisenbergSplit E)

/-- Negative soundness and completeness of `heisenbergCDP`: `false` iff
    `¬ LogHeisenbergSplit E.f`. This is a statement about Pillar 5 membership only,
    not about `UniformP` membership. -/
theorem heisenbergCDP_reject_iff (E : HeisenbergEnvelope) :
    heisenbergCDP E = false ↔ ¬ HeisenbergUniform.LogHeisenbergSplit E.f := by
  unfold heisenbergCDP
  exact @decide_eq_false_iff_not _ (decideLogHeisenbergSplit E)

/-! ## 2. Direct Soundness to `UniformP` (External `DecidesQuantum`) -/

/-- Direct soundness of an accepted Heisenberg envelope against
    `HeisenbergUniform.heisenberg_in_uniformP` (leaving `DecidesQuantum` as an external
    caller obligation). -/
theorem heisenbergCDP_in_uniformP {L : Language} (E : HeisenbergEnvelope)
    (hU : PUniformQuantum E.f)
    (hAnc : PolyBounded (fun n => (E.f n).ancillas))
    (hGates : PolyBounded (fun n => (E.f n).gates.length))
    (hDec : DecidesQuantum E.f L)
    (h : HeisenbergUniform.LogHeisenbergSplit E.f) :
    UniformP L :=
  HeisenbergUniform.heisenberg_in_uniformP hU hAnc hGates hDec h

/-- Boolean form of `heisenbergCDP_in_uniformP`: if `heisenbergCDP E = true`, then any
    language decided by `E.f` (with the uniformity, size and `DecidesQuantum`
    obligations supplied) belongs to `UniformP`. -/
theorem heisenbergCDP_accept_in_uniformP {L : Language} (E : HeisenbergEnvelope)
    (hU : PUniformQuantum E.f)
    (hAnc : PolyBounded (fun n => (E.f n).ancillas))
    (hGates : PolyBounded (fun n => (E.f n).gates.length))
    (hDec : DecidesQuantum E.f L)
    (h : heisenbergCDP E = true) :
    UniformP L :=
  HeisenbergUniform.heisenberg_in_uniformP hU hAnc hGates hDec ((heisenbergCDP_iff E).mp h)

/-- Post-`normalizeConeTableau` soundness to `UniformP`, directly via
    `HeisenbergUniform.normalizeConeTableau_heisenberg_in_uniformP`: if
    `normalizeConeTableau ∘ f` satisfies `LogHeisenbergSplit`, then any language decided
    by `f` belongs to `UniformP`. -/
theorem heisenbergCDP_norm_in_uniformP {L : Language} (f : QuantumFamily)
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hDec : DecidesQuantum f L)
    (h : HeisenbergUniform.LogHeisenbergSplit (fun n => normalizeConeTableau (f n))) :
    UniformP L :=
  HeisenbergUniform.normalizeConeTableau_heisenberg_in_uniformP hU hAnc hGates hDec h

/-! ## 3. Worked Accept and Reject Demos (Kernel-Checked) -/

/-- **ACCEPT demo:** `heisenbergCDP` accepts `heisenbergSepWitness`, using the existing
    `heisenbergSepWitness_heisEnv` envelope (`N0 = 0`, `.logUpper 0 0 …`), by kernel
    reduction. -/
theorem heisenbergSepWitness_cdp_accept :
    heisenbergCDP heisenbergSepWitness_heisEnv = true := by
  decide

/-- `heisenbergSepWitness` satisfies `LogHeisenbergSplit`, recovered through
    `heisenbergCDP_iff`. -/
theorem heisenbergSepWitness_cdp_decided_logHeisenberg :
    HeisenbergUniform.LogHeisenbergSplit heisenbergSepWitness :=
  (heisenbergCDP_iff heisenbergSepWitness_heisEnv).mp heisenbergSepWitness_cdp_accept

/-- **ACCEPT demo (cone-tableau transported):** `heisenbergCDP` also accepts the
    `normalizeConeTableau` view of `heisenbergSepWitness` via
    `heisenbergSepWitness_normHeisEnv` (`N1 = 1` fixed-point transport). -/
theorem heisenbergSepWitness_norm_cdp_accept :
    heisenbergCDP heisenbergSepWitness_normHeisEnv = true := by
  decide

/-- **REJECT demo:** `heisenbergCDP` rejects `cutwidthSepWitness`, using the existing
    `cutwidth_vs_heisenberg_env` envelope (`.linearLower 4 0 …`), by kernel reduction. -/
theorem cutwidthSepWitness_heisenberg_cdp_reject :
    heisenbergCDP cutwidth_vs_heisenberg_env = false := by
  decide

/-- `cutwidthSepWitness` does not satisfy `LogHeisenbergSplit`, recovered through
    `heisenbergCDP_reject_iff`. Note `cutwidthSepWitness` is nevertheless in
    `UniformP` (via `LogCutwidth`), illustrating that pillar rejection is not
    non-membership in `UniformP`. -/
theorem cutwidthSepWitness_cdp_decided_not_logHeisenberg :
    ¬ HeisenbergUniform.LogHeisenbergSplit cutwidthSepWitness :=
  (heisenbergCDP_reject_iff cutwidth_vs_heisenberg_env).mp cutwidthSepWitness_heisenberg_cdp_reject

end PillarDSL
end PvsBQP
