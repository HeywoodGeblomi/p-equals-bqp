import FullSeparationMatrix

/-!
# Pure Clifford (Toffoli-Free) Complete Decision Procedure (CT-ECF)

This standalone module implements a sound and complete decision procedure (CDP) in the
Cone-Tableau Envelope-Certified Family (CT-ECF) style for the pure Clifford (Toffoli-free)
predicate:

```
IsCliffordFamily f := ∀ n, toffoliCount (f n).gates = 0
```

Every positive decision chains directly into `CliffordUniform.toffoliFree_in_uniformP`
(and, for `normalizeConeTableau`-normalized families, into `cliffordEnvelope_norm_in_uniformP`).

## Scope and Honesty

- **Target class:** Pure Toffoli-free `{X, CNOT, H}` quantum circuit families (the
  Toffoli-free special case of Pillar 1 / Clifford / Stabilizer simulation).
- **Not `LogStabSplit`:** This module does NOT decide the full `LogStabSplit` envelope
  (which allows `O(log n)` split-wire Toffolis and is already decided in
  `BenchmarkSuite.DecidablePillars`).
- **External `DecidesQuantum`:** Following the `stabSplitEnvelope_in_uniformP` pattern,
  `DecidesQuantum E.f L` remains an external caller obligation; this module stays
  completely off the `DecidesQuantum` seam.
- **Cone-tableau transport:** `CliffordEnvelopeFamily.toConeTableau` provides fixed-point
  transport for families that stabilize under `normalizeConeTableau` beyond a finite
  threshold `N1`, and `cliffordEnvelope_norm_in_uniformP` lifts `IsCliffordFamily` on
  `fun n => normalizeConeTableau (f n)` to `UniformP L`. General preservation of
  `toffoliCount = 0` under `normalizeConeTableau` without a fixed-point hypothesis is
  not proved here.
- **Open status:** `P_eq_BQP_uniform` remains honestly open.
- **Verification hygiene:** Zero `sorry`, zero `admit`, zero `native_decide`, default
  200,000 heartbeats, axioms restricted to `{propext, Classical.choice, Quot.sound}`.
-/

namespace PvsBQP
namespace PillarDSL

open PvsBQP.TableauToffoliCore
open PvsBQP.TableauToffoliUniform
open PvsBQP.FullSeparationMatrix

/-! ## 1. Pure Clifford Predicate and Executable Circuit/Prefix Verifiers -/

/-- Pure Clifford (Toffoli-free) circuit-family predicate: every circuit in the family
    contains zero Toffoli gates. -/
def IsCliffordFamily (f : QuantumFamily) : Prop :=
  ∀ n, toffoliCount (f n).gates = 0

/-- Executable per-circuit verifier for the pure Clifford (Toffoli-free) property. -/
def checkCliffordCircuit {n : Nat} (c : QuantumCircuit n) : Bool :=
  decide (toffoliCount c.gates = 0)

/-- Soundness and completeness of `checkCliffordCircuit`. -/
theorem checkCliffordCircuit_eq_true_iff {n : Nat} (c : QuantumCircuit n) :
    checkCliffordCircuit c = true ↔ toffoliCount c.gates = 0 := by
  unfold checkCliffordCircuit
  exact decide_eq_true_iff

instance instDecidableIsCliffordCircuit {n : Nat} (c : QuantumCircuit n) :
    Decidable (toffoliCount c.gates = 0) :=
  if h : checkCliffordCircuit c = true then
    isTrue ((checkCliffordCircuit_eq_true_iff c).mp h)
  else
    isFalse (fun hc => h ((checkCliffordCircuit_eq_true_iff c).mpr hc))

/-- Executable finite-prefix verifier for `IsCliffordFamily` over `n < N0`. -/
def checkCliffordPrefix (f : QuantumFamily) (N0 : Nat) : Bool :=
  (List.range N0).all (fun n => checkCliffordCircuit (f n))

/-- Soundness and completeness of `checkCliffordPrefix`. -/
theorem checkCliffordPrefix_eq_true_iff {f : QuantumFamily} {N0 : Nat} :
    checkCliffordPrefix f N0 = true ↔ ∀ n, n < N0 → toffoliCount (f n).gates = 0 := by
  unfold checkCliffordPrefix
  rw [List.all_eq_true]
  constructor
  · intro h n hn
    exact (checkCliffordCircuit_eq_true_iff (f n)).mp (h n (List.mem_range.mpr hn))
  · intro h n hn
    exact (checkCliffordCircuit_eq_true_iff (f n)).mpr (h n (List.mem_range.mp hn))

/-! ## 2. CT-ECF Envelope and Complete Decision Procedure (`Π⁰₁ → Δ⁰₀`) -/

/-- Finite tail profile for `IsCliffordFamily`: either a proof that every circuit for
    `n ≥ N0` is Toffoli-free, or a single finite counterexample index `k` verified
    executably by `checkCliffordCircuit`. -/
inductive CliffordTailProfile (f : QuantumFamily) (N0 : Nat) : Type where
  | allZeroTail (hTail : ∀ n, N0 ≤ n → toffoliCount (f n).gates = 0)
  | finiteCounterexample (k : Nat) (hFail : checkCliffordCircuit (f k) = false)

/-- **CT-ECF Pure Clifford family:** arbitrary `QuantumFamily` + finite threshold `N0`
    + tail profile. -/
structure CliffordEnvelopeFamily : Type where
  f : QuantumFamily
  N0 : Nat
  profile : CliffordTailProfile f N0

/-- **Total decision procedure (`Π⁰₁ → Δ⁰₀`):** decides `IsCliffordFamily E.f` by running
    the executable finite-prefix verifier `checkCliffordPrefix E.f E.N0`. -/
def decideIsCliffordFamily (E : CliffordEnvelopeFamily) :
    Decidable (IsCliffordFamily E.f) :=
  match E.profile with
  | .allZeroTail hTail =>
    if hpre : checkCliffordPrefix E.f E.N0 = true then
      isTrue (fun n => by
        by_cases hn : n < E.N0
        · exact checkCliffordPrefix_eq_true_iff.mp hpre n hn
        · exact hTail n (Nat.le_of_not_lt hn))
    else
      isFalse (fun hall =>
        hpre (checkCliffordPrefix_eq_true_iff.mpr (fun n _ => hall n)))
  | .finiteCounterexample k hFail =>
    isFalse (fun hall => by
      have htrue := (checkCliffordCircuit_eq_true_iff (E.f k)).mpr (hall k)
      rw [hFail] at htrue
      cases htrue)

/-- Boolean CDP wrapper returning `true` iff `decideIsCliffordFamily E` accepts. -/
def cliffordCDP (E : CliffordEnvelopeFamily) : Bool :=
  @decide (IsCliffordFamily E.f) (decideIsCliffordFamily E)

/-- Soundness and completeness of `cliffordCDP`: `true` iff `IsCliffordFamily E.f`. -/
theorem cliffordCDP_iff (E : CliffordEnvelopeFamily) :
    cliffordCDP E = true ↔ IsCliffordFamily E.f := by
  unfold cliffordCDP
  exact @decide_eq_true_iff (IsCliffordFamily E.f) (decideIsCliffordFamily E)

/-- Negative soundness and completeness of `cliffordCDP`: `false` iff `¬ IsCliffordFamily E.f`. -/
theorem cliffordCDP_reject_iff (E : CliffordEnvelopeFamily) :
    cliffordCDP E = false ↔ ¬ IsCliffordFamily E.f := by
  unfold cliffordCDP
  exact @decide_eq_false_iff_not (IsCliffordFamily E.f) (decideIsCliffordFamily E)

/-! ## 3. Cone-Tableau Fixed-Point Transport -/

/-- **Cone-Tableau Fixed-Point Transport** for `IsCliffordFamily`: any family that
    stabilizes under `normalizeConeTableau` for `n ≥ N1` transports its Toffoli-free
    tail to the normalized view, while `n < max E.N0 N1` is verified executably. -/
def CliffordEnvelopeFamily.toConeTableau (E : CliffordEnvelopeFamily) (N1 : Nat)
    (hFix : ∀ n, N1 ≤ n → normalizeConeTableau (E.f n) = E.f n)
    (hTail : ∀ n, max E.N0 N1 ≤ n → toffoliCount (E.f n).gates = 0) :
    CliffordEnvelopeFamily where
  f := fun n => normalizeConeTableau (E.f n)
  N0 := max E.N0 N1
  profile :=
    .allZeroTail (fun n hn => by
      rw [hFix n (Nat.le_trans (Nat.le_max_right E.N0 N1) hn)]
      exact hTail n hn)

/-! ## 4. Soundness to `UniformP` (External `DecidesQuantum`) -/

/-- Soundness of `CliffordEnvelopeFamily` against `CliffordUniform.toffoliFree_in_uniformP`
    (leaving `DecidesQuantum` as an external caller obligation). -/
theorem cliffordEnvelope_in_uniformP {L : Language} (E : CliffordEnvelopeFamily)
    (hU : PUniformQuantum E.f)
    (hAnc : PolyBounded (fun n => (E.f n).ancillas))
    (hGates : PolyBounded (fun n => (E.f n).gates.length))
    (hDec : DecidesQuantum E.f L)
    (h : IsCliffordFamily E.f) :
    UniformP L :=
  CliffordUniform.toffoliFree_in_uniformP hU hAnc hGates hDec h

/-- Post-`normalizeConeTableau` soundness to `UniformP`: if `normalizeConeTableau ∘ f`
    is Toffoli-free, then any language decided by `f` belongs to `UniformP`. -/
theorem cliffordEnvelope_norm_in_uniformP {L : Language} (f : QuantumFamily)
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hDec : DecidesQuantum f L)
    (h : IsCliffordFamily (fun n => normalizeConeTableau (f n))) :
    UniformP L :=
  CliffordUniform.toffoliFree_in_uniformP
    (normalizeConeTableau_pUniform f hU hAnc hGates)
    hAnc
    (PolyBounded.mono (fun n => normalizeConeTableau_gates_le (f n)) hGates)
    (normalizeConeTableau_decides hDec)
    h

/-- Direct Boolean soundness of an accepted Clifford envelope against
    `CliffordUniform.toffoliFree_in_uniformP`, matching the `*CDP_in_uniformP`
    shape of the other BenchmarkSuite CDP modules. Equivalent to
    `cliffordEnvelope_in_uniformP` after `cliffordCDP_iff`. -/
theorem cliffordCDP_in_uniformP {L : Language} (E : CliffordEnvelopeFamily)
    (hU : PUniformQuantum E.f)
    (hAnc : PolyBounded (fun n => (E.f n).ancillas))
    (hGates : PolyBounded (fun n => (E.f n).gates.length))
    (hDec : DecidesQuantum E.f L)
    (h : IsCliffordFamily E.f) :
    UniformP L :=
  CliffordUniform.toffoliFree_in_uniformP hU hAnc hGates hDec h

/-- Boolean form of `cliffordCDP_in_uniformP`: if `cliffordCDP E = true`, then any
    language decided by `E.f` (with the uniformity, size and `DecidesQuantum`
    obligations supplied) belongs to `UniformP`. -/
theorem cliffordCDP_accept_in_uniformP {L : Language} (E : CliffordEnvelopeFamily)
    (hU : PUniformQuantum E.f)
    (hAnc : PolyBounded (fun n => (E.f n).ancillas))
    (hGates : PolyBounded (fun n => (E.f n).gates.length))
    (hDec : DecidesQuantum E.f L)
    (h : cliffordCDP E = true) :
    UniformP L :=
  CliffordUniform.toffoliFree_in_uniformP hU hAnc hGates hDec ((cliffordCDP_iff E).mp h)

/-- Alias of `cliffordEnvelope_norm_in_uniformP` under the uniform `*CDP_norm_in_uniformP`
    naming used by the other BenchmarkSuite CDP modules. -/
theorem cliffordCDP_norm_in_uniformP {L : Language} (f : QuantumFamily)
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hDec : DecidesQuantum f L)
    (h : IsCliffordFamily (fun n => normalizeConeTableau (f n))) :
    UniformP L :=
  cliffordEnvelope_norm_in_uniformP f hU hAnc hGates hDec h

/-! ## 5. Worked Accept and Reject Demos (Kernel-Checked) -/

/-- Pure Hadamard Clifford demo family: applies `H` to every input wire `0, ..., n - 1`. -/
def allHCliffordDemo : QuantumFamily := fun n =>
  { ancillas := 1
    gates := (List.finRange n).map (fun i => QGate.h ⟨i.val, by omega⟩)
    output := ⟨n, by omega⟩ }

private theorem toffoliCount_map_h {m : Nat} {α : Type} (l : List α) (g : α → Fin m) :
    toffoliCount (l.map (fun a => QGate.h (g a))) = 0 := by
  induction l with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- CT-ECF envelope for `allHCliffordDemo` (`N0 = 4` prefix verified executably). -/
def allHCliffordDemo_envelope : CliffordEnvelopeFamily where
  f := allHCliffordDemo
  N0 := 4
  profile := .allZeroTail (fun n _ => toffoliCount_map_h (List.finRange n) (fun i => ⟨i.val, by omega⟩))

/-- **ACCEPT demo 1:** `cliffordCDP` accepts `allHCliffordDemo` by kernel reduction. -/
theorem allHCliffordDemo_decided_isClifford :
    IsCliffordFamily allHCliffordDemo :=
  (cliffordCDP_iff allHCliffordDemo_envelope).mp (by decide)

/-- CT-ECF envelope for `normalizeConeTableau ∘ coneTableauWitnessFamily` (`N0 = 0`,
    uniformly certified via `normalizeConeTableau_coneTableauWitnessFamily`). -/
def coneTableauWitness_norm_envelope : CliffordEnvelopeFamily where
  f := fun n => normalizeConeTableau (coneTableauWitnessFamily n)
  N0 := 0
  profile := .allZeroTail (fun n _ => by
    rw [normalizeConeTableau_coneTableauWitnessFamily n]
    rfl)

/-- **ACCEPT demo 2 (post-normalization):** `cliffordCDP` accepts
    `normalizeConeTableau ∘ coneTableauWitnessFamily` by kernel reduction. -/
theorem coneTableauWitness_norm_decided_isClifford :
    IsCliffordFamily (fun n => normalizeConeTableau (coneTableauWitnessFamily n)) :=
  (cliffordCDP_iff coneTableauWitness_norm_envelope).mp (by decide)

/-- CT-ECF envelope for `cutwidthSepWitness` witnessing a Toffoli gate at `k = 0`. -/
def cutwidthSepWitness_cliffordEnvelope : CliffordEnvelopeFamily where
  f := cutwidthSepWitness
  N0 := 0
  profile := .finiteCounterexample 0 (by decide)

/-- **REJECT demo 1:** `cliffordCDP` rejects `cutwidthSepWitness` (which contains Toffoli gates). -/
theorem cutwidthSepWitness_decided_not_isClifford :
    ¬ IsCliffordFamily cutwidthSepWitness :=
  (cliffordCDP_reject_iff cutwidthSepWitness_cliffordEnvelope).mp (by decide)

/-- CT-ECF envelope for un-normalized `coneTableauWitnessFamily` witnessing a Toffoli gate at `k = 0`. -/
def coneTableauWitness_cliffordEnvelope : CliffordEnvelopeFamily where
  f := coneTableauWitnessFamily
  N0 := 0
  profile := .finiteCounterexample 0 (by decide)

/-- **REJECT demo 2 (pre-normalization):** `cliffordCDP` rejects un-normalized
    `coneTableauWitnessFamily`, contrasting with `coneTableauWitness_norm_decided_isClifford`. -/
theorem coneTableauWitness_decided_not_isClifford :
    ¬ IsCliffordFamily coneTableauWitnessFamily :=
  (cliffordCDP_reject_iff coneTableauWitness_cliffordEnvelope).mp (by decide)

end PillarDSL
end PvsBQP
