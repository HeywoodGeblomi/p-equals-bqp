import BenchmarkSuite.DecidablePillars

/-!
# SymSubspace Complete Decision Procedure (CT-ECF, Pillar 4)

This standalone module packages Pillar 4, the canonical symmetric-subspace
family predicate

```
SymSubspaceUniform.IsSymSubspaceFamily f := ∀ n, SymSubspaceCore.IsSymSubspaceCircuit (f n)
```

as a first-class sound and complete decision procedure (CDP) in the Cone-Tableau
Envelope-Certified Family (CT-ECF) style, mirroring the public API of
`BenchmarkSuite.CliffordCDP` and `BenchmarkSuite.MatchgateCDP`.

The envelope (`SymSubspaceEnvelopeFamily`, `SymSubspaceTailProfile`), the executable
circuit and prefix verifiers (`checkSymSubspaceCircuit`, `checkSymSubspacePrefix`,
with `checkSymSubspaceCircuit_eq_true_iff`), the decision procedure
`decideIsSymSubspaceFamily`, the transport `SymSubspaceEnvelopeFamily.toConeTableau`,
and the worked envelopes `symSubspaceSepWitness_symEnv` and
`cutwidthSepWitness_symEnv` already live in `BenchmarkSuite.DecidablePillars`.
This module does not duplicate that machinery; it adds a Boolean CDP wrapper with
explicit soundness/completeness iff theorems, and wires positive decisions directly
to `SymSubspaceUniform.symSubspace_in_uniformP`.

## Scope and Honesty

- **Target class:** Pillar 4, canonical symmetric-subspace circuit families, decided
  on the CT-ECF envelope (finite prefix checked executably, uniform tail certified by
  `.canonicalTail`, or refuted by a single `.finiteCounterexample`).
- **No claim about other pillars:** this decides Pillar 4 (`IsSymSubspaceFamily`) only,
  and only for families presented with a CT-ECF envelope. It makes no claim about any
  other pillar.
- **Direct UniformP wire:** `symSubspaceCDP_in_uniformP` applies
  `SymSubspaceUniform.symSubspace_in_uniformP` directly, and
  `symSubspaceCDP_norm_in_uniformP` applies
  `SymSubspaceUniform.normalizeConeTableau_symSubspace_in_uniformP` directly. Neither
  goes through `sevenPillar_in_uniformP`.
- **Rejection is not hardness:** a `false` verdict means exactly
  `¬ IsSymSubspaceFamily E.f`. It does NOT mean `¬ UniformP`: rejection by this pillar
  (or by all DSL pillars) does not establish non-membership in `UniformP`, since a
  family may be classically simulable by another route. The soundness that matters
  comes from the positive CT-ECF verdict wired to `symSubspace_in_uniformP`.
- **External `DecidesQuantum`:** `DecidesQuantum E.f L` remains an external caller
  obligation; this module stays completely off the `DecidesQuantum` seam.
- **Cone-tableau transport:** `SymSubspaceEnvelopeFamily.toConeTableau` (defined in
  `BenchmarkSuite.DecidablePillars`) provides fixed-point transport for families that
  stabilize under `normalizeConeTableau` beyond a finite threshold `N1`.
- **Open status:** `P_eq_BQP_uniform` remains honestly open, as does
  `SymSubspaceUniform.SymSubspaceCoreCompressionOpen`.
- **Verification hygiene:** Zero `sorry`, zero `admit`, zero `native_decide`, default
  200,000 heartbeats, axioms restricted to `{propext, Classical.choice, Quot.sound}`.
-/

namespace PvsBQP
namespace PillarDSL

open PvsBQP.TableauToffoliCore
open PvsBQP.SymSubspaceUniform
open PvsBQP.FullSeparationMatrix

/-! ## 1. Boolean CDP Wrapper and Soundness/Completeness -/

/-- Boolean CDP wrapper returning `true` iff `decideIsSymSubspaceFamily E` accepts. -/
def symSubspaceCDP (E : SymSubspaceEnvelopeFamily) : Bool :=
  @decide _ (decideIsSymSubspaceFamily E)

/-- Soundness and completeness of `symSubspaceCDP`: `true` iff `IsSymSubspaceFamily E.f`. -/
theorem symSubspaceCDP_iff (E : SymSubspaceEnvelopeFamily) :
    symSubspaceCDP E = true ↔ IsSymSubspaceFamily E.f := by
  unfold symSubspaceCDP
  exact @decide_eq_true_iff _ (decideIsSymSubspaceFamily E)

/-- Negative soundness and completeness of `symSubspaceCDP`: `false` iff
    `¬ IsSymSubspaceFamily E.f`. This is a statement about Pillar 4 membership only,
    not about `UniformP` membership. -/
theorem symSubspaceCDP_reject_iff (E : SymSubspaceEnvelopeFamily) :
    symSubspaceCDP E = false ↔ ¬ IsSymSubspaceFamily E.f := by
  unfold symSubspaceCDP
  exact @decide_eq_false_iff_not _ (decideIsSymSubspaceFamily E)

/-! ## 2. Direct Soundness to `UniformP` (External `DecidesQuantum`) -/

/-- Direct soundness of an accepted SymSubspace envelope against
    `SymSubspaceUniform.symSubspace_in_uniformP` (leaving `DecidesQuantum` as an external
    caller obligation). -/
theorem symSubspaceCDP_in_uniformP {L : Language} (E : SymSubspaceEnvelopeFamily)
    (hU : PUniformQuantum E.f)
    (hAnc : PolyBounded (fun n => (E.f n).ancillas))
    (hGates : PolyBounded (fun n => (E.f n).gates.length))
    (hDec : DecidesQuantum E.f L)
    (h : IsSymSubspaceFamily E.f) :
    UniformP L :=
  SymSubspaceUniform.symSubspace_in_uniformP hU hAnc hGates hDec h

/-- Boolean form of `symSubspaceCDP_in_uniformP`: if `symSubspaceCDP E = true`, then any
    language decided by `E.f` (with the uniformity, size and `DecidesQuantum`
    obligations supplied) belongs to `UniformP`. -/
theorem symSubspaceCDP_accept_in_uniformP {L : Language} (E : SymSubspaceEnvelopeFamily)
    (hU : PUniformQuantum E.f)
    (hAnc : PolyBounded (fun n => (E.f n).ancillas))
    (hGates : PolyBounded (fun n => (E.f n).gates.length))
    (hDec : DecidesQuantum E.f L)
    (h : symSubspaceCDP E = true) :
    UniformP L :=
  SymSubspaceUniform.symSubspace_in_uniformP hU hAnc hGates hDec ((symSubspaceCDP_iff E).mp h)

/-- Post-`normalizeConeTableau` soundness to `UniformP`, directly via
    `SymSubspaceUniform.normalizeConeTableau_symSubspace_in_uniformP`: if
    `normalizeConeTableau ∘ f` is a symmetric-subspace family, then any language decided by
    `f` belongs to `UniformP`. -/
theorem symSubspaceCDP_norm_in_uniformP {L : Language} (f : QuantumFamily)
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hDec : DecidesQuantum f L)
    (h : IsSymSubspaceFamily (fun n => normalizeConeTableau (f n))) :
    UniformP L :=
  SymSubspaceUniform.normalizeConeTableau_symSubspace_in_uniformP hU hAnc hGates hDec h

/-! ## 3. Worked Accept and Reject Demos (Kernel-Checked) -/

/-- **ACCEPT demo:** `symSubspaceCDP` accepts `symSubspaceSepWitness`, using the existing
    `symSubspaceSepWitness_symEnv` envelope (`N0 = 4`, `.canonicalTail`), by kernel
    reduction. -/
theorem symSubspaceSepWitness_cdp_accept :
    symSubspaceCDP symSubspaceSepWitness_symEnv = true := by
  decide

/-- `symSubspaceSepWitness` is a symmetric-subspace family, recovered through `symSubspaceCDP_iff`. -/
theorem symSubspaceSepWitness_cdp_decided_isSymSubspace :
    IsSymSubspaceFamily symSubspaceSepWitness :=
  (symSubspaceCDP_iff symSubspaceSepWitness_symEnv).mp symSubspaceSepWitness_cdp_accept

/-- **REJECT demo:** `symSubspaceCDP` rejects `cutwidthSepWitness`, using the existing
    `cutwidthSepWitness_symEnv` envelope (`.finiteCounterexample 0`), by kernel
    reduction. -/
theorem cutwidthSepWitness_symsubspace_cdp_reject :
    symSubspaceCDP cutwidthSepWitness_symEnv = false := by
  decide

/-- `cutwidthSepWitness` is not a symmetric-subspace family, recovered through
    `symSubspaceCDP_reject_iff`. Note `cutwidthSepWitness` is nevertheless in
    `UniformP` (via `LogCutwidth`), illustrating that pillar rejection is not
    non-membership in `UniformP`. -/
theorem cutwidthSepWitness_cdp_decided_not_isSymSubspace :
    ¬ IsSymSubspaceFamily cutwidthSepWitness :=
  (symSubspaceCDP_reject_iff cutwidthSepWitness_symEnv).mp cutwidthSepWitness_symsubspace_cdp_reject

end PillarDSL
end PvsBQP
