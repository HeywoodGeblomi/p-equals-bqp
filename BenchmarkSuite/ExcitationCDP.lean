import BenchmarkSuite.DecidablePillars

/-!
# Excitation Complete Decision Procedure (CT-ECF, Pillar 6)

This standalone module packages Pillar 6, the canonical bounded-excitation (`≤ 2`)
family predicate

```
ExcitationUniform.IsExcitationFamily f := ∀ n, ExcitationCore.IsExcitationCircuit (f n)
```

as a first-class sound and complete decision procedure (CDP) in the Cone-Tableau
Envelope-Certified Family (CT-ECF) style, mirroring the public API of
`BenchmarkSuite.CliffordCDP` and `BenchmarkSuite.MatchgateCDP`.

The envelope (`ExcitationEnvelopeFamily`, `ExcitationTailProfile`), the executable
circuit and prefix verifiers (`checkExcitationCircuit`, `checkExcitationPrefix`,
with `checkExcitationCircuit_eq_true_iff`), the decision procedure
`decideIsExcitationFamily`, the transport `ExcitationEnvelopeFamily.toConeTableau`,
and the worked envelopes `excitationSepWitness_excEnv` and
`cutwidthSepWitness_excEnv` already live in `BenchmarkSuite.DecidablePillars`.
This module does not duplicate that machinery; it adds a Boolean CDP wrapper with
explicit soundness/completeness iff theorems, and wires positive decisions directly
to `ExcitationUniform.excitation_in_uniformP`.

## Scope and Honesty

- **Target class:** Pillar 6, canonical bounded-excitation circuit families, decided
  on the CT-ECF envelope (finite prefix checked executably, uniform tail certified by
  `.canonicalTail`, or refuted by a single `.finiteCounterexample`).
- **Not SymSubspace:** this decides Pillar 6 (`IsExcitationFamily`) only. It is not a
  Pillar 4 (`IsSymSubspaceFamily`) decider, and it makes no claim about SymSubspace.
- **Direct UniformP wire:** `excitationCDP_in_uniformP` applies
  `ExcitationUniform.excitation_in_uniformP` directly, and
  `excitationCDP_norm_in_uniformP` applies
  `ExcitationUniform.normalizeConeTableau_excitation_in_uniformP` directly. Neither
  goes through `sevenPillar_in_uniformP`.
- **Rejection is not hardness:** a `false` verdict means exactly
  `¬ IsExcitationFamily E.f`. It does NOT mean `¬ UniformP`: rejection by this pillar
  (or by all DSL pillars) does not establish non-membership in `UniformP`, since a
  family may be classically simulable by another route. The soundness that matters
  comes from the positive CT-ECF verdict wired to `excitation_in_uniformP`.
- **External `DecidesQuantum`:** `DecidesQuantum E.f L` remains an external caller
  obligation; this module stays completely off the `DecidesQuantum` seam.
- **Cone-tableau transport:** `ExcitationEnvelopeFamily.toConeTableau` (defined in
  `BenchmarkSuite.DecidablePillars`) provides fixed-point transport for families that
  stabilize under `normalizeConeTableau` beyond a finite threshold `N1`.
- **Open status:** `P_eq_BQP_uniform` remains honestly open.
- **Verification hygiene:** Zero `sorry`, zero `admit`, zero `native_decide`, default
  200,000 heartbeats, axioms restricted to `{propext, Classical.choice, Quot.sound}`.
-/

namespace PvsBQP
namespace PillarDSL

open PvsBQP.TableauToffoliCore
open PvsBQP.ExcitationUniform
open PvsBQP.FullSeparationMatrix

/-! ## 1. Boolean CDP Wrapper and Soundness/Completeness -/

/-- Boolean CDP wrapper returning `true` iff `decideIsExcitationFamily E` accepts. -/
def excitationCDP (E : ExcitationEnvelopeFamily) : Bool :=
  @decide _ (decideIsExcitationFamily E)

/-- Soundness and completeness of `excitationCDP`: `true` iff `IsExcitationFamily E.f`. -/
theorem excitationCDP_iff (E : ExcitationEnvelopeFamily) :
    excitationCDP E = true ↔ IsExcitationFamily E.f := by
  unfold excitationCDP
  exact @decide_eq_true_iff _ (decideIsExcitationFamily E)

/-- Negative soundness and completeness of `excitationCDP`: `false` iff
    `¬ IsExcitationFamily E.f`. This is a statement about Pillar 6 membership only,
    not about `UniformP` membership. -/
theorem excitationCDP_reject_iff (E : ExcitationEnvelopeFamily) :
    excitationCDP E = false ↔ ¬ IsExcitationFamily E.f := by
  unfold excitationCDP
  exact @decide_eq_false_iff_not _ (decideIsExcitationFamily E)

/-! ## 2. Direct Soundness to `UniformP` (External `DecidesQuantum`) -/

/-- Direct soundness of an accepted Excitation envelope against
    `ExcitationUniform.excitation_in_uniformP` (leaving `DecidesQuantum` as an external
    caller obligation). -/
theorem excitationCDP_in_uniformP {L : Language} (E : ExcitationEnvelopeFamily)
    (hU : PUniformQuantum E.f)
    (hAnc : PolyBounded (fun n => (E.f n).ancillas))
    (hGates : PolyBounded (fun n => (E.f n).gates.length))
    (hDec : DecidesQuantum E.f L)
    (h : IsExcitationFamily E.f) :
    UniformP L :=
  excitation_in_uniformP hU hAnc hGates hDec h

/-- Boolean form of `excitationCDP_in_uniformP`: if `excitationCDP E = true`, then any
    language decided by `E.f` (with the uniformity, size and `DecidesQuantum`
    obligations supplied) belongs to `UniformP`. -/
theorem excitationCDP_accept_in_uniformP {L : Language} (E : ExcitationEnvelopeFamily)
    (hU : PUniformQuantum E.f)
    (hAnc : PolyBounded (fun n => (E.f n).ancillas))
    (hGates : PolyBounded (fun n => (E.f n).gates.length))
    (hDec : DecidesQuantum E.f L)
    (h : excitationCDP E = true) :
    UniformP L :=
  excitation_in_uniformP hU hAnc hGates hDec ((excitationCDP_iff E).mp h)

/-- Post-`normalizeConeTableau` soundness to `UniformP`, directly via
    `ExcitationUniform.normalizeConeTableau_excitation_in_uniformP`: if
    `normalizeConeTableau ∘ f` is an excitation family, then any language decided by
    `f` belongs to `UniformP`. -/
theorem excitationCDP_norm_in_uniformP {L : Language} (f : QuantumFamily)
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hDec : DecidesQuantum f L)
    (h : IsExcitationFamily (fun n => normalizeConeTableau (f n))) :
    UniformP L :=
  normalizeConeTableau_excitation_in_uniformP hU hAnc hGates hDec h

/-! ## 3. Worked Accept and Reject Demos (Kernel-Checked) -/

/-- **ACCEPT demo:** `excitationCDP` accepts `excitationSepWitness`, using the existing
    `excitationSepWitness_excEnv` envelope (`N0 = 2`, `.canonicalTail`), by kernel
    reduction. -/
theorem excitationSepWitness_cdp_accept :
    excitationCDP excitationSepWitness_excEnv = true := by
  decide

/-- `excitationSepWitness` is an excitation family, recovered through `excitationCDP_iff`. -/
theorem excitationSepWitness_cdp_decided_isExcitation :
    IsExcitationFamily excitationSepWitness :=
  (excitationCDP_iff excitationSepWitness_excEnv).mp excitationSepWitness_cdp_accept

/-- **REJECT demo:** `excitationCDP` rejects `cutwidthSepWitness`, using the existing
    `cutwidthSepWitness_excEnv` envelope (`.finiteCounterexample 0`), by kernel
    reduction. -/
theorem cutwidthSepWitness_excitation_cdp_reject :
    excitationCDP cutwidthSepWitness_excEnv = false := by
  decide

/-- `cutwidthSepWitness` is not an excitation family, recovered through
    `excitationCDP_reject_iff`. Note `cutwidthSepWitness` is nevertheless in
    `UniformP` (via `LogCutwidth`), illustrating that pillar rejection is not
    non-membership in `UniformP`. -/
theorem cutwidthSepWitness_cdp_decided_not_isExcitation :
    ¬ IsExcitationFamily cutwidthSepWitness :=
  (excitationCDP_reject_iff cutwidthSepWitness_excEnv).mp cutwidthSepWitness_excitation_cdp_reject

end PillarDSL
end PvsBQP
