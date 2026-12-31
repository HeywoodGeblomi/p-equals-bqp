import BenchmarkSuite.DecidablePillars

/-!
# Matchgate Complete Decision Procedure (CT-ECF, Pillar 3)

This standalone module packages Pillar 3, the canonical matchgate family predicate

```
MatchgateUniform.IsMatchgateFamily f := ∀ n, MatchgateCore.IsMatchgateCircuit (f n)
```

as a first-class sound and complete decision procedure (CDP) in the Cone-Tableau
Envelope-Certified Family (CT-ECF) style, mirroring the public API of
`BenchmarkSuite.CliffordCDP`.

The envelope (`MatchgateEnvelopeFamily`, `MatchgateTailProfile`), the executable
circuit and prefix verifiers (`checkMatchgateCircuit`, `checkMatchgatePrefix`,
with `checkMatchgateCircuit_eq_true_iff`), the decision procedure
`decideIsMatchgateFamily`, and the worked envelopes `matchgateSepWitness_mgEnv`
and `cutwidthSepWitness_mgEnv` already live in `BenchmarkSuite.DecidablePillars`.
This module does not duplicate that machinery; it adds a Boolean CDP wrapper with
explicit soundness/completeness iff theorems, and wires positive decisions directly
to `MatchgateUniform.matchgate_in_uniformP`.

## Scope and Honesty

- **Target class:** Pillar 3, canonical matchgate / free-fermion circuit families,
  decided on the CT-ECF envelope (finite prefix checked executably, uniform tail
  certified by `.canonicalTail`, or refuted by a single `.finiteCounterexample`).
- **Direct UniformP wire:** `matchgateCDP_in_uniformP` applies
  `MatchgateUniform.matchgate_in_uniformP` directly, and
  `matchgateCDP_norm_in_uniformP` applies
  `MatchgateUniform.normalizeConeTableau_matchgate_in_uniformP` directly. Neither
  goes through `sevenPillar_in_uniformP`.
- **External `DecidesQuantum`:** `DecidesQuantum E.f L` remains an external caller
  obligation; this module stays completely off the `DecidesQuantum` seam.
- **Cone-tableau transport:** `MatchgateEnvelopeFamily.toConeTableau` (defined in
  `BenchmarkSuite.DecidablePillars`) provides fixed-point transport for families that
  stabilize under `normalizeConeTableau` beyond a finite threshold `N1`.
- **Normalized separation witness:** `matchgateSepWitness` itself is accepted
  (`matchgateSepWitness_cdp_accept`), but its `normalizeConeTableau` image is NOT a
  matchgate family. This is the already-proved
  `matchgateSepWitness_norm_not_isMatchgateFamily` from
  `BenchmarkSuite.DecidablePillars`, surfaced here as the alias
  `matchgateCDP_norm_matchgateSepWitness_not_isMatchgateFamily` (not re-proved).
  No Matchgate accept on any normalized non-toy benchmark family is claimed.
- **Open status:** `P_eq_BQP_uniform` remains honestly open.
- **Verification hygiene:** Zero `sorry`, zero `admit`, zero `native_decide`, default
  200,000 heartbeats, axioms restricted to `{propext, Classical.choice, Quot.sound}`.
-/

namespace PvsBQP
namespace PillarDSL

open PvsBQP.TableauToffoliCore
open PvsBQP.FullSeparationMatrix

/-! ## 1. Boolean CDP Wrapper and Soundness/Completeness -/

/-- Boolean CDP wrapper returning `true` iff `decideIsMatchgateFamily E` accepts. -/
def matchgateCDP (E : MatchgateEnvelopeFamily) : Bool :=
  @decide _ (decideIsMatchgateFamily E)

/-- Soundness and completeness of `matchgateCDP`: `true` iff `IsMatchgateFamily E.f`. -/
theorem matchgateCDP_iff (E : MatchgateEnvelopeFamily) :
    matchgateCDP E = true ↔ MatchgateUniform.IsMatchgateFamily E.f := by
  unfold matchgateCDP
  exact @decide_eq_true_iff _ (decideIsMatchgateFamily E)

/-- Negative soundness and completeness of `matchgateCDP`: `false` iff
    `¬ IsMatchgateFamily E.f`. -/
theorem matchgateCDP_reject_iff (E : MatchgateEnvelopeFamily) :
    matchgateCDP E = false ↔ ¬ MatchgateUniform.IsMatchgateFamily E.f := by
  unfold matchgateCDP
  exact @decide_eq_false_iff_not _ (decideIsMatchgateFamily E)

/-! ## 2. Direct Soundness to `UniformP` (External `DecidesQuantum`) -/

/-- Direct soundness of an accepted Matchgate envelope against
    `MatchgateUniform.matchgate_in_uniformP` (leaving `DecidesQuantum` as an external
    caller obligation). -/
theorem matchgateCDP_in_uniformP {L : Language} (E : MatchgateEnvelopeFamily)
    (hU : PUniformQuantum E.f)
    (hAnc : PolyBounded (fun n => (E.f n).ancillas))
    (hGates : PolyBounded (fun n => (E.f n).gates.length))
    (hDec : DecidesQuantum E.f L)
    (h : MatchgateUniform.IsMatchgateFamily E.f) :
    UniformP L :=
  MatchgateUniform.matchgate_in_uniformP hU hAnc hGates hDec h

/-- Boolean form of `matchgateCDP_in_uniformP`: if `matchgateCDP E = true`, then any
    language decided by `E.f` (with the uniformity, size and `DecidesQuantum`
    obligations supplied) belongs to `UniformP`. -/
theorem matchgateCDP_accept_in_uniformP {L : Language} (E : MatchgateEnvelopeFamily)
    (hU : PUniformQuantum E.f)
    (hAnc : PolyBounded (fun n => (E.f n).ancillas))
    (hGates : PolyBounded (fun n => (E.f n).gates.length))
    (hDec : DecidesQuantum E.f L)
    (h : matchgateCDP E = true) :
    UniformP L :=
  MatchgateUniform.matchgate_in_uniformP hU hAnc hGates hDec ((matchgateCDP_iff E).mp h)

/-- Post-`normalizeConeTableau` soundness to `UniformP`, directly via
    `MatchgateUniform.normalizeConeTableau_matchgate_in_uniformP`: if
    `normalizeConeTableau ∘ f` is a matchgate family, then any language decided by
    `f` belongs to `UniformP`. -/
theorem matchgateCDP_norm_in_uniformP {L : Language} (f : QuantumFamily)
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hDec : DecidesQuantum f L)
    (h : MatchgateUniform.IsMatchgateFamily (fun n => normalizeConeTableau (f n))) :
    UniformP L :=
  MatchgateUniform.normalizeConeTableau_matchgate_in_uniformP hU hAnc hGates hDec h

/-! ## 3. Worked Accept and Reject Demos (Kernel-Checked) -/

/-- **ACCEPT demo:** `matchgateCDP` accepts `matchgateSepWitness`, using the existing
    `matchgateSepWitness_mgEnv` envelope (`N0 = 6`, `.canonicalTail`), by kernel
    reduction. -/
theorem matchgateSepWitness_cdp_accept :
    matchgateCDP matchgateSepWitness_mgEnv = true := by
  decide

/-- `matchgateSepWitness` is a matchgate family, recovered through `matchgateCDP_iff`. -/
theorem matchgateSepWitness_cdp_decided_isMatchgate :
    MatchgateUniform.IsMatchgateFamily matchgateSepWitness :=
  (matchgateCDP_iff matchgateSepWitness_mgEnv).mp matchgateSepWitness_cdp_accept

/-- **REJECT demo:** `matchgateCDP` rejects `cutwidthSepWitness`, using the existing
    `cutwidthSepWitness_mgEnv` envelope (`.finiteCounterexample 0`), by kernel
    reduction. -/
theorem cutwidthSepWitness_cdp_reject :
    matchgateCDP cutwidthSepWitness_mgEnv = false := by
  decide

/-- `cutwidthSepWitness` is not a matchgate family, recovered through
    `matchgateCDP_reject_iff`. -/
theorem cutwidthSepWitness_cdp_decided_not_isMatchgate :
    ¬ MatchgateUniform.IsMatchgateFamily cutwidthSepWitness :=
  (matchgateCDP_reject_iff cutwidthSepWitness_mgEnv).mp cutwidthSepWitness_cdp_reject

/-- Alias of the already-proved `matchgateSepWitness_norm_not_isMatchgateFamily`:
    the `normalizeConeTableau` image of `matchgateSepWitness` is not a matchgate
    family. Not re-proved here. -/
theorem matchgateCDP_norm_matchgateSepWitness_not_isMatchgateFamily :
    ¬ MatchgateUniform.IsMatchgateFamily
      (fun n => normalizeConeTableau (matchgateSepWitness n)) :=
  matchgateSepWitness_norm_not_isMatchgateFamily

end PillarDSL
end PvsBQP
