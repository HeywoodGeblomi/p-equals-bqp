import FullSeparationMatrix

/-!
# Cone-Tableau Envelope-Certified Families (CT-ECF): Decidable Pillar DSL Proof of Concept

This standalone module implements a proof-of-concept decision procedure over a restricted
canonical form — **Cone-Tableau Envelope-Certified Families (CT-ECF)** — for all seven
classical-simulation pillars in `HeywoodGeblomi/p-equals-bqp` v2.3.0 (`74e7b5f`):

- **Pillar 1 (`LogStabSplit`)** — quantitative `Σ⁰₂` split-wire envelope + `Π⁰₁` Toffoli-free branch check
- **Pillar 2 (`LogCutwidth`)** — quantitative `Σ⁰₂` predicate
- **Pillar 3 (`IsMatchgateFamily`)** — structural `Π⁰₁` canonical-parser predicate
- **Pillar 4 (`IsSymSubspaceFamily`)** — structural `Π⁰₁` canonical-parser predicate
- **Pillar 5 (`LogHeisenbergSplit`)** — quantitative `Σ⁰₂` predicate
- **Pillar 6 (`IsExcitationFamily`)** — structural `Π⁰₁` canonical-parser predicate
- **Pillar 7 (`LogTreewidth`)** — quantitative `Σ⁰₂` predicate (plus automatic inclusion
  from `LogCutwidth` via `logTreewidth_of_logCutwidth`)

## How Quantifier Complexity Collapses (Not a Naive Syntactic Grammar)

Rather than restricting circuits to a rigid syntactic AST, CT-ECF operates directly over
arbitrary `f : QuantumFamily` and their `normalizeConeTableau` images by decomposing
`∀ n : Nat` at a finite threshold `N0`:

1. **Finite prefix (`n < N0`):** checked by an executable Boolean verifier directly on
   the circuit metric or canonical parser.
2. **Uniform tail (`n ≥ N0`):** summarized by a finite envelope certificate
   (`.logUpper a b` or `.linearLower c d` for quantitative metrics; `.canonicalTail` or
   `.finiteCounterexample k` for canonical-parser pillars).
3. **Cone-Tableau transport:** any family that stabilizes under `normalizeConeTableau`
   beyond a finite threshold `N1` transports its tail envelope for free to the normalized
   view `fun n => normalizeConeTableau (f n)`, while `n < max N0 N1` is checked executably.

## Scope & Honesty

- Zero `sorry`, zero `admit`, zero `native_decide`, default 200,000 heartbeats, axioms
  strictly within `{propext, Classical.choice, Quot.sound}`.
- Every positive decision chains directly into existing repo theorems
  (`logCutwidth_in_uniformP`, `treewidth_in_uniformP`, `heisenberg_in_uniformP`,
  `excitation_in_uniformP`, `sevenPillar_in_uniformP`,
  `normalizeConeTableau_sevenPillar_in_uniformP`).
- `P_eq_BQP_uniform` remains honestly open.
-/

namespace PvsBQP
namespace PillarDSL

open PvsBQP.CutwidthCore PvsBQP.CutwidthUniform
open PvsBQP.TreewidthCore PvsBQP.TreewidthUniform
open PvsBQP.HeisenbergCore PvsBQP.HeisenbergUniform
open PvsBQP.ExcitationCore PvsBQP.ExcitationUniform
open PvsBQP.TableauToffoliCore
open PvsBQP.UnifiedFrontier
open PvsBQP.FullSeparationMatrix
open PvsBQP.NonTrivialWitnesses

/-! ## 1. Generic Quantitative Envelope DSL (`Σ⁰₂ → Δ⁰₀`) -/

/-- Generic logarithmic-growth predicate for any computable per-circuit metric. -/
def LogMetricPred (metric : {n : Nat} → QuantumCircuit n → Nat) (f : QuantumFamily) : Prop :=
  ∃ a b : Nat, ∀ n, metric (f n) ≤ a * Nat.log2 n + b

/-- Executable finite-prefix check: verifies `metric (f n) ≤ a * Nat.log2 n + b` for all `n < N0`. -/
def checkMetricPrefix (metric : {n : Nat} → QuantumCircuit n → Nat)
    (f : QuantumFamily) (N0 a b : Nat) : Bool :=
  (List.range N0).all (fun n => decide (metric (f n) ≤ a * Nat.log2 n + b))

theorem checkMetricPrefix_sound {metric : {n : Nat} → QuantumCircuit n → Nat}
    {f : QuantumFamily} {N0 a b : Nat}
    (h : checkMetricPrefix metric f N0 a b = true) :
    ∀ n, n < N0 → metric (f n) ≤ a * Nat.log2 n + b := by
  intro n hn
  unfold checkMetricPrefix at h
  rw [List.all_eq_true] at h
  have hmem : n ∈ List.range N0 := List.mem_range.mpr hn
  exact of_decide_eq_true (h n hmem)

/-- Executable maximum of `metric (f n)` over the finite prefix `n < N0`. -/
def maxMetricPrefix (metric : {n : Nat} → QuantumCircuit n → Nat)
    (f : QuantumFamily) (N0 : Nat) : Nat :=
  (List.range N0).foldl (fun acc n => max acc (metric (f n))) 0

private theorem foldl_max_ge_init (l : List Nat) (g : Nat → Nat) (init : Nat) :
    init ≤ l.foldl (fun acc x => max acc (g x)) init := by
  induction l generalizing init with
  | nil => exact Nat.le_refl _
  | cons hd tl ih =>
    exact Nat.le_trans (Nat.le_max_left init (g hd)) (ih (max init (g hd)))

private theorem foldl_max_ge_mem (l : List Nat) (g : Nat → Nat) (init : Nat)
    {x : Nat} (hx : x ∈ l) :
    g x ≤ l.foldl (fun acc y => max acc (g y)) init := by
  induction l generalizing init with
  | nil => cases hx
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | htl
    · exact Nat.le_trans (Nat.le_max_right init (g x)) (foldl_max_ge_init tl g _)
    · exact ih (max init (g hd)) htl

theorem le_maxMetricPrefix {metric : {n : Nat} → QuantumCircuit n → Nat}
    {f : QuantumFamily} {N0 n : Nat} (hn : n < N0) :
    metric (f n) ≤ maxMetricPrefix metric f N0 :=
  foldl_max_ge_mem (List.range N0) (fun k => metric (f k)) 0 (List.mem_range.mpr hn)

/-- Elementary arithmetic lemma: `2^k ≥ k + 1` for all `k`. -/
private theorem two_pow_ge_succ (k : Nat) : k + 1 ≤ 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

/-- Elementary arithmetic lemma: `2^(k + 1) ≥ 2 * k + 2`, and for `k ≥ 4`, `k * k ≤ 2 ^ k`.
    Even simpler: `a * k + C < 2 ^ k` for `k = a + C + 4`. -/
private theorem linear_lt_two_pow (a C : Nat) :
    ∃ k : Nat, a * k + C < 2 ^ k := by
  -- Use `2 ^ (m + 1) ≥ 2 * (m + 1)`, and specifically `2 ^ (k + 2) > ...`
  -- By induction on `k`, prove `∀ m, m + 1 ≤ 2 ^ m`; for `a * k + C < 2 ^ k`,
  -- choose `k` via `2 ^ k` growing faster than `(a + C + 1) * k`.
  -- Claim: for all `k`, `(k + 1) * (k + 1) ≤ 2 ^ (k + 4)`? Even simpler:
  -- For any `M`, `M * k < 2 ^ k` once `k ≥ 2 * M + 4`:
  -- prove `∀ j, (j + 1) ≤ 2 ^ j` and `∀ M, ∃ k, M * (k + 1) < 2 ^ k`.
  have hpow : ∀ M : Nat, ∃ k : Nat, M * (k + 1) < 2 ^ k := by
    intro M
    induction M with
    | zero => exact ⟨0, by decide⟩
    | succ M ih =>
      obtain ⟨k, hk⟩ := ih
      refine ⟨k + 2, ?_⟩
      have h1 : 2 ^ (k + 2) = 4 * 2 ^ k := by
        rw [Nat.pow_succ, Nat.pow_succ]; omega
      have h2 : k + 1 ≤ 2 ^ k := two_pow_ge_succ k
      have hM : M ≤ M * (k + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos k)
      have h4 : (M + 1) * (k + 2 + 1) = M * (k + 1) + 2 * M + (k + 3) := by
        have hstep : (M + 1) * (k + 2 + 1) = M * (k + 1) + M * 2 + (k + 2 + 1) := by
          have hadd : k + 2 + 1 = (k + 1) + 2 := by omega
          rw [hadd, Nat.add_mul, Nat.mul_add, Nat.one_mul]
        have hcomm : M * 2 = 2 * M := Nat.mul_comm M 2
        omega
      omega
  obtain ⟨k, hk⟩ := hpow (a + C + 1)
  refine ⟨k, ?_⟩
  have h1 : a * k + C ≤ (a + C + 1) * (k + 1) := by
    have : (a + C + 1) * (k + 1) = a * k + a + C * k + C + k + 1 := by
      rw [Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
    omega
  omega

/-- **Universal refutation lemma:** any linear lower bound `c * n ≤ metric (f n) + d` with `c ≥ 1`
    for `n ≥ N0` refutes `LogMetricPred metric f`. -/
theorem linear_escapes_log (N0 c d a b : Nat) (hc : 1 ≤ c) :
    ∃ n : Nat, N0 ≤ n ∧ a * Nat.log2 n + b + d < c * n := by
  obtain ⟨k, hk⟩ := linear_lt_two_pow a (b + d + a * N0 + N0)
  let m := k + N0
  refine ⟨2 ^ m, ?_, ?_⟩
  · have h1 : m + 1 ≤ 2 ^ m := two_pow_ge_succ m
    omega
  · have hlog : Nat.log2 (2 ^ m) = m := Nat.log2_two_pow
    rw [hlog]
    have hpow : 2 ^ k ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (Nat.le_add_right k N0)
    have hcm : 2 ^ m ≤ c * 2 ^ m := Nat.le_mul_of_pos_left (2 ^ m) hc
    have hmul : a * m = a * k + a * N0 := Nat.mul_add a k N0
    omega

/-- Finite tail certificate for a computable per-circuit metric beyond threshold `N0`. -/
inductive QuantTailProfile (metric : {n : Nat} → QuantumCircuit n → Nat)
    (f : QuantumFamily) (N0 : Nat) : Type where
  | logUpper (a b : Nat)
      (hTail : ∀ n, N0 ≤ n → metric (f n) ≤ a * Nat.log2 n + b)
  | linearLower (c d : Nat) (hc : 1 ≤ c)
      (hTail : ∀ n, N0 ≤ n → c * n ≤ metric (f n) + d)

/-- **CT-ECF quantitative family:** an arbitrary `QuantumFamily` equipped with a finite
    threshold `N0` and a finite tail envelope profile. -/
structure QuantEnvelopeFamily (metric : {n : Nat} → QuantumCircuit n → Nat) : Type where
  f : QuantumFamily
  N0 : Nat
  profile : QuantTailProfile metric f N0

/-- **Total decision procedure (`Σ⁰₂ → Δ⁰₀`):** decides `LogMetricPred metric E.f`
    for every envelope-certified family `E`, returning a machine-checked proof or refutation. -/
def decideLogMetric {metric : {n : Nat} → QuantumCircuit n → Nat}
    (E : QuantEnvelopeFamily metric) : Decidable (LogMetricPred metric E.f) :=
  match E.profile with
  | .logUpper a b hTail =>
    isTrue ⟨a, max b (maxMetricPrefix metric E.f E.N0), fun n => by
      by_cases hn : n < E.N0
      · exact Nat.le_trans (le_maxMetricPrefix hn)
          (Nat.le_trans (Nat.le_max_right b _) (Nat.le_add_left _ _))
      · have hge : E.N0 ≤ n := Nat.le_of_not_lt hn
        exact Nat.le_trans (hTail n hge)
          (Nat.add_le_add_left (Nat.le_max_left b _) _)⟩
  | .linearLower c d hc hTail =>
    isFalse (fun ⟨a, b, hb⟩ => by
      obtain ⟨n, hn, hlt⟩ := linear_escapes_log E.N0 c d a b hc
      have h1 := hTail n hn
      have h2 : metric (E.f n) ≤ a * Nat.log2 n + b := hb n
      omega)

/-- **Finite-check budgeted verifier:** checks whether `E` satisfies a *specific*
    logarithmic budget `metric (E.f n) ≤ a * Nat.log2 n + b` for all `n`. -/
def decideLogMetricBudget {metric : {n : Nat} → QuantumCircuit n → Nat}
    (E : QuantEnvelopeFamily metric) (a b : Nat) : Bool :=
  match E.profile with
  | .logUpper aTail bTail _ =>
    decide (aTail ≤ a ∧ bTail ≤ b) && checkMetricPrefix metric E.f E.N0 a b
  | .linearLower _ _ _ _ => false

theorem decideLogMetricBudget_sound {metric : {n : Nat} → QuantumCircuit n → Nat}
    (E : QuantEnvelopeFamily metric) {a b : Nat}
    (h : decideLogMetricBudget E a b = true) :
    ∀ n, metric (E.f n) ≤ a * Nat.log2 n + b := by
  unfold decideLogMetricBudget at h
  cases hp : E.profile with
  | linearLower c d hc hTail =>
    rw [hp] at h; cases h
  | logUpper aTail bTail hTail =>
    rw [hp] at h
    have ⟨hab, hpre⟩ := Bool.and_eq_true _ _ |>.mp h
    have ⟨ha, hb⟩ := of_decide_eq_true hab
    intro n
    by_cases hn : n < E.N0
    · exact checkMetricPrefix_sound hpre n hn
    · have hge : E.N0 ≤ n := Nat.le_of_not_lt hn
      have h1 := hTail n hge
      have h2 : aTail * Nat.log2 n ≤ a * Nat.log2 n := Nat.mul_le_mul_right _ ha
      omega

/-- **Cone-Tableau Fixed-Point Transport:** if `normalizeConeTableau (E.f n) = E.f n` for all
    `n ≥ N1`, then `E`'s tail envelope transports directly to the normalized family at threshold
    `max E.N0 N1`, while all `n < max E.N0 N1` are verified executably. -/
def QuantEnvelopeFamily.toConeTableau {metric : {n : Nat} → QuantumCircuit n → Nat}
    (E : QuantEnvelopeFamily metric) (N1 : Nat)
    (hFix : ∀ n, N1 ≤ n → normalizeConeTableau (E.f n) = E.f n) :
    QuantEnvelopeFamily metric where
  f := fun n => normalizeConeTableau (E.f n)
  N0 := max E.N0 N1
  profile :=
    match E.profile with
    | .logUpper a b hTail =>
      .logUpper a b (fun n hn => by
        rw [hFix n (Nat.le_trans (Nat.le_max_right E.N0 N1) hn)]
        exact hTail n (Nat.le_trans (Nat.le_max_left E.N0 N1) hn))
    | .linearLower c d hc hTail =>
      .linearLower c d hc (fun n hn => by
        rw [hFix n (Nat.le_trans (Nat.le_max_right E.N0 N1) hn)]
        exact hTail n (Nat.le_trans (Nat.le_max_left E.N0 N1) hn))

/-! ## 2. Quantitative Pillars: Cutwidth (Pillar 2), Treewidth (Pillar 7), Heisenberg (Pillar 5) -/

abbrev CutwidthEnvelope := QuantEnvelopeFamily (fun c => cutwidth c)
abbrev TreewidthEnvelope := QuantEnvelopeFamily (fun c => treewidth c)
abbrev HeisenbergEnvelope := QuantEnvelopeFamily (fun c => heisenbergActiveSplits c)

def decideLogCutwidth (E : CutwidthEnvelope) : Decidable (LogCutwidth E.f) :=
  decideLogMetric E

def decideLogTreewidth (E : TreewidthEnvelope) : Decidable (LogTreewidth E.f) :=
  decideLogMetric E

def decideLogHeisenbergSplit (E : HeisenbergEnvelope) : Decidable (LogHeisenbergSplit E.f) :=
  decideLogMetric E

/-- Soundness of `CutwidthEnvelope` against `logCutwidth_in_uniformP` and `sevenPillar_in_uniformP`. -/
theorem cutwidthEnvelope_in_uniformP {L : Language} (E : CutwidthEnvelope)
    (hU : PUniformQuantum E.f)
    (hAnc : PolyBounded (fun n => (E.f n).ancillas))
    (hGates : PolyBounded (fun n => (E.f n).gates.length))
    (hDec : DecidesQuantum E.f L)
    (h : LogCutwidth E.f) :
    UniformP L :=
  sevenPillar_in_uniformP hU hAnc hGates hDec (Or.inr (Or.inl h))

/-- Automatic inclusion `LogCutwidth → LogTreewidth` for any accepted `CutwidthEnvelope`. -/
theorem cutwidthEnvelope_implies_logTreewidth (E : CutwidthEnvelope)
    (h : LogCutwidth E.f) : LogTreewidth E.f :=
  logTreewidth_of_logCutwidth h

/-- Soundness of `TreewidthEnvelope` against `treewidth_in_uniformP` and `sevenPillar_in_uniformP`. -/
theorem treewidthEnvelope_in_uniformP {L : Language} (E : TreewidthEnvelope)
    (hU : PUniformQuantum E.f)
    (hAnc : PolyBounded (fun n => (E.f n).ancillas))
    (hGates : PolyBounded (fun n => (E.f n).gates.length))
    (hDec : DecidesQuantum E.f L)
    (h : LogTreewidth E.f) :
    UniformP L :=
  sevenPillar_in_uniformP hU hAnc hGates hDec
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))

/-- Soundness of `HeisenbergEnvelope` against `heisenberg_in_uniformP` and
    `normalizeConeTableau_sevenPillar_in_uniformP`. -/
theorem heisenbergEnvelope_in_uniformP {L : Language} (E : HeisenbergEnvelope)
    (hU : PUniformQuantum E.f)
    (hAnc : PolyBounded (fun n => (E.f n).ancillas))
    (hGates : PolyBounded (fun n => (E.f n).gates.length))
    (hDec : DecidesQuantum E.f L)
    (h : LogHeisenbergSplit E.f) :
    UniformP L :=
  sevenPillar_in_uniformP hU hAnc hGates hDec
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))

theorem heisenbergEnvelope_norm_in_uniformP {L : Language} (f : QuantumFamily)
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hDec : DecidesQuantum f L)
    (h : LogHeisenbergSplit (fun n => normalizeConeTableau (f n))) :
    UniformP L :=
  normalizeConeTableau_sevenPillar_in_uniformP hU hAnc hGates hDec
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))

/-! ## 3. Structural Canonical-Parser Pillar: Excitation (Pillar 6, `Π⁰₁ → Δ⁰₀`) -/

/-- Executable Boolean decider for `ExcitationCore.IsExcitationCircuit`. -/
def checkExcitationCircuit {n : Nat} (c : QuantumCircuit n) : Bool :=
  match ExcitationCore.parseExcOpsOpt c.gates with
  | none => false
  | some ops => (ExcitationCore.excTrackRun c.ancillas .empty ops).isSome

/-- **Soundness and completeness** of the per-circuit executable Excitation decider. -/
theorem checkExcitationCircuit_eq_true_iff {n : Nat} (c : QuantumCircuit n) :
    checkExcitationCircuit c = true ↔ ExcitationCore.IsExcitationCircuit c := by
  unfold checkExcitationCircuit ExcitationCore.IsExcitationCircuit ExcitationCore.ValidExcOps
  constructor
  · intro h
    cases hp : ExcitationCore.parseExcOpsOpt c.gates with
    | none => rw [hp] at h; cases h
    | some ops =>
      rw [hp] at h
      have hgates : ExcitationCore.opsGates ops = c.gates :=
        ExcitationCore.parseExcOpsFuel_sound c.gates.length c.gates ops hp
      exact ⟨ops, hgates.symm, h⟩
  · rintro ⟨ops, hgates, hvalid⟩
    rw [hgates, ExcitationCore.parseExcOpsOpt_opsGates]
    exact hvalid

instance instDecidableIsExcitationCircuit {n : Nat} (c : QuantumCircuit n) :
    Decidable (ExcitationCore.IsExcitationCircuit c) :=
  if h : checkExcitationCircuit c = true then
    isTrue ((checkExcitationCircuit_eq_true_iff c).mp h)
  else
    isFalse (fun hc => h ((checkExcitationCircuit_eq_true_iff c).mpr hc))

/-- Executable finite-prefix verifier for `IsExcitationCircuit` over `n < N0`. -/
def checkExcitationPrefix (f : QuantumFamily) (N0 : Nat) : Bool :=
  (List.range N0).all (fun n => checkExcitationCircuit (f n))

theorem checkExcitationPrefix_eq_true_iff {f : QuantumFamily} {N0 : Nat} :
    checkExcitationPrefix f N0 = true ↔
      ∀ n, n < N0 → ExcitationCore.IsExcitationCircuit (f n) := by
  unfold checkExcitationPrefix
  rw [List.all_eq_true]
  constructor
  · intro h n hn
    exact (checkExcitationCircuit_eq_true_iff (f n)).mp (h n (List.mem_range.mpr hn))
  · intro h n hn
    exact (checkExcitationCircuit_eq_true_iff (f n)).mpr (h n (List.mem_range.mp hn))

/-- Finite tail profile for Pillar 6 (`IsExcitationFamily`): either a canonical `ExcOp`
    generator for `n ≥ N0`, or a single finite counterexample index `k` verified executably. -/
inductive ExcitationTailProfile (f : QuantumFamily) (N0 : Nat) : Type where
  | canonicalTail
      (ops : (n : Nat) → N0 ≤ n → List (ExcitationCore.ExcOp (n + (f n).ancillas)))
      (hGates : ∀ n (hn : N0 ≤ n), (f n).gates = ExcitationCore.opsGates (ops n hn))
      (hValid : ∀ n (hn : N0 ≤ n), ExcitationCore.ValidExcOps (f n).ancillas (ops n hn))
  | finiteCounterexample (k : Nat) (hFail : checkExcitationCircuit (f k) = false)

/-- **CT-ECF Excitation family:** arbitrary `QuantumFamily` + finite threshold `N0` + tail profile. -/
structure ExcitationEnvelopeFamily : Type where
  f : QuantumFamily
  N0 : Nat
  profile : ExcitationTailProfile f N0

/-- **Total decision procedure (`Π⁰₁ → Δ⁰₀`):** decides `IsExcitationFamily E.f` by running
    the executable finite-prefix verifier `checkExcitationPrefix E.f E.N0`. -/
def decideIsExcitationFamily (E : ExcitationEnvelopeFamily) :
    Decidable (IsExcitationFamily E.f) :=
  match E.profile with
  | .canonicalTail ops hGates hValid =>
    if hpre : checkExcitationPrefix E.f E.N0 = true then
      isTrue (fun n => by
        by_cases hn : n < E.N0
        · exact checkExcitationPrefix_eq_true_iff.mp hpre n hn
        · have hge : E.N0 ≤ n := Nat.le_of_not_lt hn
          exact ⟨ops n hge, hGates n hge, hValid n hge⟩)
    else
      isFalse (fun hall =>
        hpre (checkExcitationPrefix_eq_true_iff.mpr (fun n _ => hall n)))
  | .finiteCounterexample k hFail =>
    isFalse (fun hall => by
      have htrue := (checkExcitationCircuit_eq_true_iff (E.f k)).mpr (hall k)
      rw [hFail] at htrue
      cases htrue)

/-- **Cone-Tableau Fixed-Point Transport** for Pillar 6 (`IsExcitationFamily`). -/
def ExcitationEnvelopeFamily.toConeTableau (E : ExcitationEnvelopeFamily) (N1 : Nat)
    (hFix : ∀ n, N1 ≤ n → normalizeConeTableau (E.f n) = E.f n)
    (hTail : ∀ n, max E.N0 N1 ≤ n → ExcitationCore.IsExcitationCircuit (E.f n)) :
    ExcitationEnvelopeFamily where
  f := fun n => normalizeConeTableau (E.f n)
  N0 := max E.N0 N1
  profile :=
    .canonicalTail
      (fun n hn => ExcitationCore.parseExcOps (normalizeConeTableau (E.f n)).gates)
      (fun n hn => by
        have h1 : ExcitationCore.IsExcitationCircuit (E.f n) := hTail n hn
        rw [hFix n (Nat.le_trans (Nat.le_max_right E.N0 N1) hn)]
        rcases h1 with ⟨ops, hgates, _⟩
        rw [hgates, ExcitationCore.parseExcOps_opsGates])
      (fun n hn => by
        have h1 : ExcitationCore.IsExcitationCircuit (E.f n) := hTail n hn
        rw [hFix n (Nat.le_trans (Nat.le_max_right E.N0 N1) hn)]
        rcases h1 with ⟨ops, hgates, hval⟩
        rw [hgates, ExcitationCore.parseExcOps_opsGates]
        exact hval)

/-- Soundness of `ExcitationEnvelopeFamily` against `excitation_in_uniformP` and
    `sevenPillar_in_uniformP`. -/
theorem excitationEnvelope_in_uniformP {L : Language} (E : ExcitationEnvelopeFamily)
    (hU : PUniformQuantum E.f)
    (hAnc : PolyBounded (fun n => (E.f n).ancillas))
    (hGates : PolyBounded (fun n => (E.f n).gates.length))
    (hDec : DecidesQuantum E.f L)
    (h : IsExcitationFamily E.f) :
    UniformP L :=
  sevenPillar_in_uniformP hU hAnc hGates hDec
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))

theorem excitationEnvelope_norm_in_uniformP {L : Language} (f : QuantumFamily)
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hDec : DecidesQuantum f L)
    (h : IsExcitationFamily (fun n => normalizeConeTableau (f n))) :
    UniformP L :=
  normalizeConeTableau_sevenPillar_in_uniformP hU hAnc hGates hDec
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))

/-! ## 4. Worked Examples on Real v2.3.0 Seed Families -/

/-- Example 1A: `cutwidthSepWitness` packaged as a `CutwidthEnvelope` (`N0 = 0`, `b = 3`). -/
def cutwidthSepWitness_cwEnv : CutwidthEnvelope where
  f := cutwidthSepWitness
  N0 := 0
  profile := .logUpper 0 3 (fun n _ => by simpa using cutwidthSepWitness_cutwidth_le n)

/-- The DSL decision procedure certifies `LogCutwidth cutwidthSepWitness`. -/
theorem cutwidthSepWitness_decided_logCutwidth : LogCutwidth cutwidthSepWitness :=
  @of_decide_eq_true (LogCutwidth cutwidthSepWitness) (decideLogCutwidth cutwidthSepWitness_cwEnv) rfl

/-- Budgeted finite check: `cutwidthSepWitness` meets the Tier T1 budget `(a = 0, b = 3)`. -/
theorem cutwidthSepWitness_meets_T1_budget :
    decideLogMetricBudget cutwidthSepWitness_cwEnv 0 3 = true := by
  decide

/-- Soundness end-to-end: DSL verdict certifies `UniformP ParityLang` via `sevenPillar_in_uniformP`. -/
theorem cutwidthSepWitness_dsl_uniformP : UniformP ParityLang :=
  sevenPillar_in_uniformP
    cutwidthSepWitness_pUniform
    cutwidthSepWitness_polySize.1
    cutwidthSepWitness_polySize.2
    cutwidthSepWitness_decides
    (Or.inr (Or.inl cutwidthSepWitness_decided_logCutwidth))

/-- Example 1B: `cutwidthSepWitness` refuted for Pillar 6 (`IsExcitationFamily`) by a
    single executable finite check at `k = 0` (zero manual proof required). -/
def cutwidthSepWitness_excEnv : ExcitationEnvelopeFamily where
  f := cutwidthSepWitness
  N0 := 0
  profile := .finiteCounterexample 0 (by decide)

theorem cutwidthSepWitness_decided_not_excitation : ¬ IsExcitationFamily cutwidthSepWitness :=
  @of_decide_eq_false (IsExcitationFamily cutwidthSepWitness) (decideIsExcitationFamily cutwidthSepWitness_excEnv) rfl

/-- Example 2A: `treewidthSepWitness` decided `.isTrue` for `LogTreewidth` and `.isFalse`
    for `LogCutwidth` by the same envelope framework. -/
def treewidthSepWitness_twEnv : TreewidthEnvelope where
  f := treewidthSepWitness
  N0 := 0
  profile := .logUpper 0 4 (fun n _ => by simpa using treewidthSepWitness_treewidth_le n)

def treewidthSepWitness_cwEnv : CutwidthEnvelope where
  f := treewidthSepWitness
  N0 := 0
  profile := .linearLower 1 0 (by decide) (fun n _ => by
    have h := treewidthSepWitness_cutwidth_ge n
    omega)

theorem treewidthSepWitness_decided_logTreewidth : LogTreewidth treewidthSepWitness :=
  @of_decide_eq_true (LogTreewidth treewidthSepWitness) (decideLogTreewidth treewidthSepWitness_twEnv) rfl

theorem treewidthSepWitness_decided_not_logCutwidth : ¬ LogCutwidth treewidthSepWitness :=
  @of_decide_eq_false (LogCutwidth treewidthSepWitness) (decideLogCutwidth treewidthSepWitness_cwEnv) rfl

theorem treewidthSepWitness_dsl_uniformP : UniformP ZeroParityLang :=
  treewidthEnvelope_in_uniformP treewidthSepWitness_twEnv
    treewidthSepWitness_pUniform
    treewidthSepWitness_polySize.1
    treewidthSepWitness_polySize.2
    treewidthSepWitness_decides
    treewidthSepWitness_decided_logTreewidth

/-- Example 3: `heisenbergSepWitness` transported to its Cone-Tableau normalized view
    with `N1 = 1`: `n ≥ 1` uses the fixed-point theorem `heisenbergSepWitness_norm_eq`,
    while `n = 0` is closed automatically by the executable finite-prefix verifier! -/
def heisenbergSepWitness_heisEnv : HeisenbergEnvelope where
  f := heisenbergSepWitness
  N0 := 0
  profile := .logUpper 0 0 (fun n _ => by rw [heisenbergSepWitness_activeSplits]; omega)

def heisenbergSepWitness_normHeisEnv : HeisenbergEnvelope :=
  heisenbergSepWitness_heisEnv.toConeTableau 1 (fun n hn => heisenbergSepWitness_norm_eq n hn)

theorem heisenbergSepWitness_norm_decided_logHeisenberg :
    LogHeisenbergSplit (fun n => normalizeConeTableau (heisenbergSepWitness n)) :=
  @of_decide_eq_true
    (LogHeisenbergSplit (fun n => normalizeConeTableau (heisenbergSepWitness n)))
    (decideLogHeisenbergSplit heisenbergSepWitness_normHeisEnv) rfl

/-- Example 4: `excitationSepWitness` packaged at `N0 = 2`: the finite prefix `n ∈ {0, 1}`
    is closed automatically by `checkExcitationPrefix` (no manual case split for `n < 2`),
    and the tail `n ≥ 2` is supplied by the canonical `ExcOp` stream. -/
def excitationSepWitness_excEnv : ExcitationEnvelopeFamily where
  f := excitationSepWitness
  N0 := 2
  profile :=
    .canonicalTail
      (fun n hn => ExcitationCore.parseExcOps (excitationSepWitness n).gates)
      (fun n _ => by
        rcases excitationSepWitness_isExcitationFamily n with ⟨ops, hgates, _⟩
        rw [hgates, ExcitationCore.parseExcOps_opsGates])
      (fun n _ => by
        rcases excitationSepWitness_isExcitationFamily n with ⟨ops, hgates, hval⟩
        rw [hgates, ExcitationCore.parseExcOps_opsGates]
        exact hval)

/-- Executable check that `excitationSepWitness` passes the finite prefix `n < 2`. -/
theorem excitationSepWitness_prefix_ok :
    checkExcitationPrefix excitationSepWitness 2 = true := by
  decide

theorem excitationSepWitness_decided_isExcitation :
    IsExcitationFamily excitationSepWitness :=
  @of_decide_eq_true (IsExcitationFamily excitationSepWitness) (decideIsExcitationFamily excitationSepWitness_excEnv) (by decide)

theorem excitationSepWitness_dsl_uniformP : UniformP ExcLang :=
  excitationEnvelope_in_uniformP excitationSepWitness_excEnv
    excitationSepWitness_pUniform
    excitationSepWitness_ancillas_poly
    excitationSepWitness_gates_poly
    excitationSepWitness_decides
    excitationSepWitness_decided_isExcitation


/-! ## 5. Pillar 1 (`LogStabSplit`): `Σ⁰₂` Split-Wire Envelope + `Π⁰₁` Branch Check -/

/-- Executable per-circuit check: every conditioned branch after splitting on
    `safeSplitWires c` has zero Toffoli gates. -/
def checkStabBranches {n : Nat} (c : QuantumCircuit n) : Bool :=
  (StabRankCore.condBranches c (StabRankUniform.safeSplitWires c)).all
    (fun br => decide (toffoliCount br.gates = 0))

/-- Soundness and completeness of `checkStabBranches`. -/
theorem checkStabBranches_eq_true_iff {n : Nat} (c : QuantumCircuit n) :
    checkStabBranches c = true ↔
      ∀ br ∈ StabRankCore.condBranches c (StabRankUniform.safeSplitWires c),
        toffoliCount br.gates = 0 := by
  unfold checkStabBranches
  rw [List.all_eq_true]
  constructor
  · intro h br hbr
    exact of_decide_eq_true (h br hbr)
  · intro h br hbr
    exact decide_eq_true (h br hbr)

/-- Executable finite-prefix check for Toffoli-free conditioned branches over `n < N0`. -/
def checkStabBranchesPrefix (f : QuantumFamily) (N0 : Nat) : Bool :=
  (List.range N0).all (fun n => checkStabBranches (f n))

theorem checkStabBranchesPrefix_eq_true_iff {f : QuantumFamily} {N0 : Nat} :
    checkStabBranchesPrefix f N0 = true ↔
      ∀ n, n < N0 →
        ∀ br ∈ StabRankCore.condBranches (f n) (StabRankUniform.safeSplitWires (f n)),
          toffoliCount br.gates = 0 := by
  unfold checkStabBranchesPrefix
  rw [List.all_eq_true]
  constructor
  · intro h n hn
    exact (checkStabBranches_eq_true_iff (f n)).mp (h n (List.mem_range.mpr hn))
  · intro h n hn
    exact (checkStabBranches_eq_true_iff (f n)).mpr (h n (List.mem_range.mp hn))

/-- Finite tail profile for the `Π⁰₁` Toffoli-elimination half of `LogStabSplit`. -/
inductive StabBranchProfile (f : QuantumFamily) (N0 : Nat) : Type where
  | allZeroTail
      (hTail : ∀ n, N0 ≤ n →
        ∀ br ∈ StabRankCore.condBranches (f n) (StabRankUniform.safeSplitWires (f n)),
          toffoliCount br.gates = 0)
  | finiteCounterexample (k : Nat) (hFail : checkStabBranches (f k) = false)

/-- **CT-ECF StabRank family:** combines a quantitative envelope on `(safeSplitWires c).length`
    with a finite-prefix / tail profile for Toffoli-free conditioned branches,
    or a standalone finite branch counterexample `k`. -/
inductive StabSplitProfile (f : QuantumFamily) (N0 : Nat) : Type where
  | full
      (metricProfile : QuantTailProfile (fun c => (StabRankUniform.safeSplitWires c).length) f N0)
      (branchProfile : StabBranchProfile f N0)
  | branchCounterexample (k : Nat) (hFail : checkStabBranches (f k) = false)

structure StabSplitEnvelopeFamily : Type where
  f : QuantumFamily
  N0 : Nat
  profile : StabSplitProfile f N0

/-- Total decision procedure for the `Π⁰₁` Toffoli-elimination half of `LogStabSplit`. -/
def decideStabBranches (f : QuantumFamily) (N0 : Nat) (bp : StabBranchProfile f N0) :
    Decidable (∀ n, ∀ br ∈ StabRankCore.condBranches (f n) (StabRankUniform.safeSplitWires (f n)),
      toffoliCount br.gates = 0) :=
  match bp with
  | .allZeroTail hTail =>
    if hpre : checkStabBranchesPrefix f N0 = true then
      isTrue (fun n => by
        by_cases hn : n < N0
        · exact checkStabBranchesPrefix_eq_true_iff.mp hpre n hn
        · exact hTail n (Nat.le_of_not_lt hn))
    else
      isFalse (fun hall =>
        hpre (checkStabBranchesPrefix_eq_true_iff.mpr (fun n _ => hall n)))
  | .finiteCounterexample k hFail =>
    isFalse (fun hall => by
      have htrue := (checkStabBranches_eq_true_iff (f k)).mpr (hall k)
      rw [hFail] at htrue
      cases htrue)

/-- **Total decision procedure (`Σ⁰₂ ∧ Π⁰₁ → Δ⁰₀`):** decides `LogStabSplit E.f`
    for every CT-ECF StabRank family `E`, handling both metric failure and branch failure. -/
def decideLogStabSplit (E : StabSplitEnvelopeFamily) :
    Decidable (StabRankUniform.LogStabSplit E.f) :=
  match E.profile with
  | .full metricProfile branchProfile =>
    letI : Decidable (∃ a b : Nat, ∀ n, (StabRankUniform.safeSplitWires (E.f n)).length ≤ a * Nat.log2 n + b) :=
      decideLogMetric ⟨E.f, E.N0, metricProfile⟩
    letI : Decidable (∀ n, ∀ br ∈ StabRankCore.condBranches (E.f n)
        (StabRankUniform.safeSplitWires (E.f n)), toffoliCount br.gates = 0) :=
      decideStabBranches E.f E.N0 branchProfile
    instDecidableAnd
  | .branchCounterexample k hFail =>
    isFalse (fun ⟨_, hbr⟩ => by
      have htrue := (checkStabBranches_eq_true_iff (E.f k)).mpr (hbr k)
      rw [hFail] at htrue
      cases htrue)

/-- **Cone-Tableau Fixed-Point Transport** for Pillar 1 (`LogStabSplit`). -/
def StabSplitEnvelopeFamily.toConeTableau (E : StabSplitEnvelopeFamily) (N1 : Nat)
    (hFix : ∀ n, N1 ≤ n → normalizeConeTableau (E.f n) = E.f n)
    (hMetric : QuantTailProfile (fun c => (StabRankUniform.safeSplitWires c).length) E.f E.N0)
    (hBrTail : ∀ n, max E.N0 N1 ≤ n →
      ∀ br ∈ StabRankCore.condBranches (E.f n) (StabRankUniform.safeSplitWires (E.f n)),
        toffoliCount br.gates = 0) :
    StabSplitEnvelopeFamily where
  f := fun n => normalizeConeTableau (E.f n)
  N0 := max E.N0 N1
  profile :=
    .full
      (QuantEnvelopeFamily.toConeTableau ⟨E.f, E.N0, hMetric⟩ N1 hFix).profile
      (.allZeroTail (fun n hn => by
        rw [hFix n (Nat.le_trans (Nat.le_max_right E.N0 N1) hn)]
        exact hBrTail n hn))

/-- Soundness of `StabSplitEnvelopeFamily` against `logStabSplit_in_uniformP` and
    `sevenPillar_in_uniformP` (leaving `DecidesQuantum` as an external caller obligation). -/
theorem stabSplitEnvelope_in_uniformP {L : Language} (E : StabSplitEnvelopeFamily)
    (hU : PUniformQuantum E.f)
    (hAnc : PolyBounded (fun n => (E.f n).ancillas))
    (hGates : PolyBounded (fun n => (E.f n).gates.length))
    (hDec : DecidesQuantum E.f L)
    (h : StabRankUniform.LogStabSplit E.f) :
    UniformP L :=
  sevenPillar_in_uniformP hU hAnc hGates hDec (Or.inl h)

theorem stabSplitEnvelope_norm_in_uniformP {L : Language} (f : QuantumFamily)
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hDec : DecidesQuantum f L)
    (h : StabRankUniform.LogStabSplit (fun n => normalizeConeTableau (f n))) :
    UniformP L :=
  normalizeConeTableau_sevenPillar_in_uniformP hU hAnc hGates hDec (Or.inl h)

/-! ## 6. Shared Executable Gate-List Equality for Parser-Completeness Pillars -/

/-- Decidable Boolean equality on `QGate m`. -/
def qgateBEq {m : Nat} : QGate m → QGate m → Bool
  | .x t1, .x t2 => decide (t1 = t2)
  | .cnot c1 t1 _, .cnot c2 t2 _ => decide (c1 = c2 ∧ t1 = t2)
  | .toffoli a1 b1 t1 _ _, .toffoli a2 b2 t2 _ _ => decide (a1 = a2 ∧ b1 = b2 ∧ t1 = t2)
  | .h t1, .h t2 => decide (t1 = t2)
  | _, _ => false

theorem qgateBEq_eq_true_iff {m : Nat} (g1 g2 : QGate m) :
    qgateBEq g1 g2 = true ↔ g1 = g2 := by
  cases g1 <;> cases g2 <;> simp [qgateBEq]

/-- Decidable Boolean equality on `List (QGate m)`. -/
def qgateListBEq {m : Nat} : List (QGate m) → List (QGate m) → Bool
  | [], [] => true
  | a :: r1, b :: r2 => qgateBEq a b && qgateListBEq r1 r2
  | _, _ => false

theorem qgateListBEq_eq_true_iff {m : Nat} (l1 l2 : List (QGate m)) :
    qgateListBEq l1 l2 = true ↔ l1 = l2 := by
  induction l1 generalizing l2 with
  | nil => cases l2 <;> simp [qgateListBEq]
  | cons a r1 ih =>
    cases l2 with
    | nil => simp [qgateListBEq]
    | cons b r2 => simp [qgateListBEq, qgateBEq_eq_true_iff, ih]

/-! ## 7. Pillar 3 (`IsMatchgateFamily`): Parser-Completeness Decider (`Π⁰₁ → Δ⁰₀`) -/

/-- Executable Boolean decider for `MatchgateCore.IsMatchgateCircuit`. -/
def checkMatchgateCircuit {n : Nat} (c : QuantumCircuit n) : Bool :=
  let ops := MatchgateCore.parseMatchgate c.gates
  qgateListBEq c.gates (MatchgateCore.opsGates ops) &&
    (decide (MatchgateCore.opsHouse4Count ops = 0) ||
      (decide (0 < c.ancillas) && MatchgateCore.opsPreservesFirst ops))

/-- **Soundness and completeness** of `checkMatchgateCircuit` via `MatchgateCore.parseMatchgate_opsGates`. -/
theorem checkMatchgateCircuit_eq_true_iff {n : Nat} (c : QuantumCircuit n) :
    checkMatchgateCircuit c = true ↔ MatchgateCore.IsMatchgateCircuit c := by
  unfold checkMatchgateCircuit MatchgateCore.IsMatchgateCircuit
  constructor
  · intro h
    have ⟨hg, hcond⟩ := Bool.and_eq_true _ _ |>.mp h
    refine ⟨MatchgateCore.parseMatchgate c.gates, (qgateListBEq_eq_true_iff _ _).mp hg, ?_⟩
    intro hpos
    rcases Bool.or_eq_true _ _ |>.mp hcond with hzero | hok
    · have hz := of_decide_eq_true hzero
      omega
    · have ⟨hanc, hpres⟩ := Bool.and_eq_true _ _ |>.mp hok
      exact ⟨of_decide_eq_true hanc, hpres⟩
  · rintro ⟨ops, hgates, hcond⟩
    have hparse : MatchgateCore.parseMatchgate c.gates = ops := by
      rw [hgates, MatchgateCore.parseMatchgate_opsGates]
    dsimp only
    rw [hparse]
    apply Bool.and_eq_true _ _ |>.mpr
    refine ⟨(qgateListBEq_eq_true_iff _ _).mpr hgates, ?_⟩
    by_cases hz : MatchgateCore.opsHouse4Count ops = 0
    · apply Bool.or_eq_true _ _ |>.mpr
      exact Or.inl (decide_eq_true hz)
    · apply Bool.or_eq_true _ _ |>.mpr
      have hpos : 0 < MatchgateCore.opsHouse4Count ops := Nat.pos_of_ne_zero hz
      have ⟨hanc, hpres⟩ := hcond hpos
      exact Or.inr (Bool.and_eq_true _ _ |>.mpr ⟨decide_eq_true hanc, hpres⟩)

/-- Executable finite-prefix verifier for `IsMatchgateCircuit` over `n < N0`. -/
def checkMatchgatePrefix (f : QuantumFamily) (N0 : Nat) : Bool :=
  (List.range N0).all (fun n => checkMatchgateCircuit (f n))

theorem checkMatchgatePrefix_eq_true_iff {f : QuantumFamily} {N0 : Nat} :
    checkMatchgatePrefix f N0 = true ↔
      ∀ n, n < N0 → MatchgateCore.IsMatchgateCircuit (f n) := by
  unfold checkMatchgatePrefix
  rw [List.all_eq_true]
  constructor
  · intro h n hn
    exact (checkMatchgateCircuit_eq_true_iff (f n)).mp (h n (List.mem_range.mpr hn))
  · intro h n hn
    exact (checkMatchgateCircuit_eq_true_iff (f n)).mpr (h n (List.mem_range.mp hn))

/-- Finite tail profile for Pillar 3 (`IsMatchgateFamily`). -/
inductive MatchgateTailProfile (f : QuantumFamily) (N0 : Nat) : Type where
  | canonicalTail
      (ops : (n : Nat) → N0 ≤ n → List (MatchgateCore.MatchgateOp (n + (f n).ancillas)))
      (hGates : ∀ n (hn : N0 ≤ n), (f n).gates = MatchgateCore.opsGates (ops n hn))
      (hHouse : ∀ n (hn : N0 ≤ n),
        0 < MatchgateCore.opsHouse4Count (ops n hn) →
          0 < (f n).ancillas ∧ MatchgateCore.opsPreservesFirst (ops n hn) = true)
  | finiteCounterexample (k : Nat) (hFail : checkMatchgateCircuit (f k) = false)

/-- **CT-ECF Matchgate family:** arbitrary `QuantumFamily` + finite threshold `N0` + tail profile. -/
structure MatchgateEnvelopeFamily : Type where
  f : QuantumFamily
  N0 : Nat
  profile : MatchgateTailProfile f N0

/-- **Total decision procedure (`Π⁰₁ → Δ⁰₀`):** decides `IsMatchgateFamily E.f`. -/
def decideIsMatchgateFamily (E : MatchgateEnvelopeFamily) :
    Decidable (MatchgateUniform.IsMatchgateFamily E.f) :=
  match E.profile with
  | .canonicalTail ops hGates hHouse =>
    if hpre : checkMatchgatePrefix E.f E.N0 = true then
      isTrue (fun n => by
        by_cases hn : n < E.N0
        · exact checkMatchgatePrefix_eq_true_iff.mp hpre n hn
        · have hge : E.N0 ≤ n := Nat.le_of_not_lt hn
          exact ⟨ops n hge, hGates n hge, hHouse n hge⟩)
    else
      isFalse (fun hall =>
        hpre (checkMatchgatePrefix_eq_true_iff.mpr (fun n _ => hall n)))
  | .finiteCounterexample k hFail =>
    isFalse (fun hall => by
      have htrue := (checkMatchgateCircuit_eq_true_iff (E.f k)).mpr (hall k)
      rw [hFail] at htrue
      cases htrue)

/-- **Cone-Tableau Fixed-Point Transport** for Pillar 3 (`IsMatchgateFamily`). -/
def MatchgateEnvelopeFamily.toConeTableau (E : MatchgateEnvelopeFamily) (N1 : Nat)
    (hFix : ∀ n, N1 ≤ n → normalizeConeTableau (E.f n) = E.f n)
    (hTail : ∀ n, max E.N0 N1 ≤ n → MatchgateCore.IsMatchgateCircuit (E.f n)) :
    MatchgateEnvelopeFamily where
  f := fun n => normalizeConeTableau (E.f n)
  N0 := max E.N0 N1
  profile :=
    .canonicalTail
      (fun n _ => MatchgateCore.parseMatchgate (normalizeConeTableau (E.f n)).gates)
      (fun n hn => by
        have h1 := hTail n hn
        rw [hFix n (Nat.le_trans (Nat.le_max_right E.N0 N1) hn)]
        rcases h1 with ⟨ops, hgates, _⟩
        rw [hgates, MatchgateCore.parseMatchgate_opsGates])
      (fun n hn => by
        have h1 := hTail n hn
        rw [hFix n (Nat.le_trans (Nat.le_max_right E.N0 N1) hn)]
        rcases h1 with ⟨ops, hgates, hhouse⟩
        rw [hgates, MatchgateCore.parseMatchgate_opsGates]
        exact hhouse)

/-- Soundness of `MatchgateEnvelopeFamily` against `matchgate_in_uniformP` and
    `sevenPillar_in_uniformP`. -/
theorem matchgateEnvelope_in_uniformP {L : Language} (E : MatchgateEnvelopeFamily)
    (hU : PUniformQuantum E.f)
    (hAnc : PolyBounded (fun n => (E.f n).ancillas))
    (hGates : PolyBounded (fun n => (E.f n).gates.length))
    (hDec : DecidesQuantum E.f L)
    (h : MatchgateUniform.IsMatchgateFamily E.f) :
    UniformP L :=
  sevenPillar_in_uniformP hU hAnc hGates hDec (Or.inr (Or.inr (Or.inl h)))

theorem matchgateEnvelope_norm_in_uniformP {L : Language} (f : QuantumFamily)
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hDec : DecidesQuantum f L)
    (h : MatchgateUniform.IsMatchgateFamily (fun n => normalizeConeTableau (f n))) :
    UniformP L :=
  normalizeConeTableau_sevenPillar_in_uniformP hU hAnc hGates hDec (Or.inr (Or.inr (Or.inl h)))

/-! ## 8. Pillar 4 (`IsSymSubspaceFamily`): Parser-Completeness Decider (`Π⁰₁ → Δ⁰₀`) -/

/-- Executable Boolean check for `SymSubspaceCore.ValidSymOp`. -/
def checkValidSymOp (m : Nat) : SymSubspaceCore.SymOp m → Bool
  | .symAllX => decide (2 ≤ m)
  | .symAllZ => decide (2 ≤ m)
  | .symAllH => decide (2 ≤ m)
  | .symAllCZ => decide (2 ≤ m)
  | .symAllCCZ => decide (3 ≤ m)

theorem checkValidSymOp_eq_true_iff (m : Nat) (op : SymSubspaceCore.SymOp m) :
    checkValidSymOp m op = true ↔ SymSubspaceCore.ValidSymOp m op := by
  cases op <;> simp [checkValidSymOp, SymSubspaceCore.ValidSymOp]

/-- Executable Boolean check for `SymSubspaceCore.ValidSymOps`. -/
def checkValidSymOps (m : Nat) (ops : List (SymSubspaceCore.SymOp m)) : Bool :=
  ops.all (checkValidSymOp m)

theorem checkValidSymOps_eq_true_iff (m : Nat) (ops : List (SymSubspaceCore.SymOp m)) :
    checkValidSymOps m ops = true ↔ SymSubspaceCore.ValidSymOps m ops := by
  unfold checkValidSymOps SymSubspaceCore.ValidSymOps
  rw [List.all_eq_true]
  constructor
  · intro h op hop
    exact (checkValidSymOp_eq_true_iff m op).mp (h op hop)
  · intro h op hop
    exact (checkValidSymOp_eq_true_iff m op).mpr (h op hop)

/-- Executable Boolean decider for `SymSubspaceCore.IsSymSubspaceCircuit`. -/
def checkSymSubspaceCircuit {n : Nat} (c : QuantumCircuit n) : Bool :=
  let ops := SymSubspaceCore.parseSymOps c.gates
  qgateListBEq c.gates (SymSubspaceCore.opsGates ops) &&
    checkValidSymOps (n + c.ancillas) ops

/-- **Soundness and completeness** of `checkSymSubspaceCircuit` via
    `SymSubspaceCore.parseSymOpsFuel_opsGates`. -/
theorem checkSymSubspaceCircuit_eq_true_iff {n : Nat} (c : QuantumCircuit n) :
    checkSymSubspaceCircuit c = true ↔ SymSubspaceCore.IsSymSubspaceCircuit c := by
  unfold checkSymSubspaceCircuit SymSubspaceCore.IsSymSubspaceCircuit
  constructor
  · intro h
    have ⟨hg, hv⟩ := Bool.and_eq_true _ _ |>.mp h
    exact ⟨SymSubspaceCore.parseSymOps c.gates,
      (qgateListBEq_eq_true_iff _ _).mp hg,
      (checkValidSymOps_eq_true_iff _ _).mp hv⟩
  · rintro ⟨ops, hgates, hvalid⟩
    have hparse : SymSubspaceCore.parseSymOps c.gates = ops := by
      rw [hgates]
      exact SymSubspaceCore.parseSymOpsFuel_opsGates ops hvalid
        (SymSubspaceCore.opsGates ops).length (SymSubspaceCore.opsGates_length_ge ops hvalid)
    dsimp only
    rw [hparse]
    exact Bool.and_eq_true _ _ |>.mpr
      ⟨(qgateListBEq_eq_true_iff _ _).mpr hgates,
       (checkValidSymOps_eq_true_iff _ _).mpr hvalid⟩

/-- Executable finite-prefix verifier for `IsSymSubspaceCircuit` over `n < N0`. -/
def checkSymSubspacePrefix (f : QuantumFamily) (N0 : Nat) : Bool :=
  (List.range N0).all (fun n => checkSymSubspaceCircuit (f n))

theorem checkSymSubspacePrefix_eq_true_iff {f : QuantumFamily} {N0 : Nat} :
    checkSymSubspacePrefix f N0 = true ↔
      ∀ n, n < N0 → SymSubspaceCore.IsSymSubspaceCircuit (f n) := by
  unfold checkSymSubspacePrefix
  rw [List.all_eq_true]
  constructor
  · intro h n hn
    exact (checkSymSubspaceCircuit_eq_true_iff (f n)).mp (h n (List.mem_range.mpr hn))
  · intro h n hn
    exact (checkSymSubspaceCircuit_eq_true_iff (f n)).mpr (h n (List.mem_range.mp hn))

/-- Finite tail profile for Pillar 4 (`IsSymSubspaceFamily`). -/
inductive SymSubspaceTailProfile (f : QuantumFamily) (N0 : Nat) : Type where
  | canonicalTail
      (ops : (n : Nat) → N0 ≤ n → List (SymSubspaceCore.SymOp (n + (f n).ancillas)))
      (hGates : ∀ n (hn : N0 ≤ n), (f n).gates = SymSubspaceCore.opsGates (ops n hn))
      (hValid : ∀ n (hn : N0 ≤ n), SymSubspaceCore.ValidSymOps (n + (f n).ancillas) (ops n hn))
  | finiteCounterexample (k : Nat) (hFail : checkSymSubspaceCircuit (f k) = false)

/-- **CT-ECF SymSubspace family:** arbitrary `QuantumFamily` + finite threshold `N0` + tail profile. -/
structure SymSubspaceEnvelopeFamily : Type where
  f : QuantumFamily
  N0 : Nat
  profile : SymSubspaceTailProfile f N0

/-- **Total decision procedure (`Π⁰₁ → Δ⁰₀`):** decides `IsSymSubspaceFamily E.f`. -/
def decideIsSymSubspaceFamily (E : SymSubspaceEnvelopeFamily) :
    Decidable (SymSubspaceUniform.IsSymSubspaceFamily E.f) :=
  match E.profile with
  | .canonicalTail ops hGates hValid =>
    if hpre : checkSymSubspacePrefix E.f E.N0 = true then
      isTrue (fun n => by
        by_cases hn : n < E.N0
        · exact checkSymSubspacePrefix_eq_true_iff.mp hpre n hn
        · have hge : E.N0 ≤ n := Nat.le_of_not_lt hn
          exact ⟨ops n hge, hGates n hge, hValid n hge⟩)
    else
      isFalse (fun hall =>
        hpre (checkSymSubspacePrefix_eq_true_iff.mpr (fun n _ => hall n)))
  | .finiteCounterexample k hFail =>
    isFalse (fun hall => by
      have htrue := (checkSymSubspaceCircuit_eq_true_iff (E.f k)).mpr (hall k)
      rw [hFail] at htrue
      cases htrue)

/-- **Cone-Tableau Fixed-Point Transport** for Pillar 4 (`IsSymSubspaceFamily`). -/
def SymSubspaceEnvelopeFamily.toConeTableau (E : SymSubspaceEnvelopeFamily) (N1 : Nat)
    (hFix : ∀ n, N1 ≤ n → normalizeConeTableau (E.f n) = E.f n)
    (hTail : ∀ n, max E.N0 N1 ≤ n → SymSubspaceCore.IsSymSubspaceCircuit (E.f n)) :
    SymSubspaceEnvelopeFamily where
  f := fun n => normalizeConeTableau (E.f n)
  N0 := max E.N0 N1
  profile :=
    .canonicalTail
      (fun n _ => SymSubspaceCore.parseSymOps (normalizeConeTableau (E.f n)).gates)
      (fun n hn => by
        have h1 := hTail n hn
        rw [hFix n (Nat.le_trans (Nat.le_max_right E.N0 N1) hn)]
        rcases h1 with ⟨ops, hgates, hvalid⟩
        have hparse : SymSubspaceCore.parseSymOps (E.f n).gates = ops := by
          rw [hgates]
          exact SymSubspaceCore.parseSymOpsFuel_opsGates ops hvalid
            (SymSubspaceCore.opsGates ops).length (SymSubspaceCore.opsGates_length_ge ops hvalid)
        rw [hparse]; exact hgates)
      (fun n hn => by
        have h1 := hTail n hn
        rw [hFix n (Nat.le_trans (Nat.le_max_right E.N0 N1) hn)]
        rcases h1 with ⟨ops, hgates, hvalid⟩
        have hparse : SymSubspaceCore.parseSymOps (E.f n).gates = ops := by
          rw [hgates]
          exact SymSubspaceCore.parseSymOpsFuel_opsGates ops hvalid
            (SymSubspaceCore.opsGates ops).length (SymSubspaceCore.opsGates_length_ge ops hvalid)
        rw [hparse]; exact hvalid)

/-- Soundness of `SymSubspaceEnvelopeFamily` against `symSubspace_in_uniformP` and
    `sevenPillar_in_uniformP`. -/
theorem symSubspaceEnvelope_in_uniformP {L : Language} (E : SymSubspaceEnvelopeFamily)
    (hU : PUniformQuantum E.f)
    (hAnc : PolyBounded (fun n => (E.f n).ancillas))
    (hGates : PolyBounded (fun n => (E.f n).gates.length))
    (hDec : DecidesQuantum E.f L)
    (h : SymSubspaceUniform.IsSymSubspaceFamily E.f) :
    UniformP L :=
  sevenPillar_in_uniformP hU hAnc hGates hDec (Or.inr (Or.inr (Or.inr (Or.inl h))))

theorem symSubspaceEnvelope_norm_in_uniformP {L : Language} (f : QuantumFamily)
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hDec : DecidesQuantum f L)
    (h : SymSubspaceUniform.IsSymSubspaceFamily (fun n => normalizeConeTableau (f n))) :
    UniformP L :=
  normalizeConeTableau_sevenPillar_in_uniformP hU hAnc hGates hDec
    (Or.inr (Or.inr (Or.inr (Or.inl h))))

/-! ## 9. Worked Examples for Pillars 1, 3, and 4 (Accept & Reject Both Ways) -/

/-- Example 5A (Pillar 1 Accept): `stabRankSepWitness` accepted by `decideLogStabSplit`
    both raw and post-`normalizeConeTableau`, certifying `UniformP ParityLang`. -/
def stabRankSepWitness_stabMetric :
    QuantTailProfile (fun c => (StabRankUniform.safeSplitWires c).length) stabRankSepWitness 0 :=
  .logUpper 0 4 (fun n _ => by
    have hsub : StabRankUniform.safeSplitWires (stabRankSepWitness n) ⊆
        [⟨0, by show 0 < n + 4; omega⟩, ⟨1, by show 1 < n + 4; omega⟩,
         ⟨2, by show 2 < n + 4; omega⟩, ⟨3, by show 3 < n + 4; omega⟩] := by
      intro w hw
      have hs := StabRankUniform.safeSplitWires_safe (stabRankSepWitness n) w hw
      simp only [StabRankCore.isSafeSplitWire, Bool.and_eq_true, decide_eq_true_eq] at hs
      have hw4 : w.val < 4 := hs.1.1.1
      match w, hw4 with
      | ⟨0, _⟩, _ => simp
      | ⟨1, _⟩, _ => simp
      | ⟨2, _⟩, _ => simp
      | ⟨3, _⟩, _ => simp
    have hle := List.Nodup.length_le_of_subset
      (StabRankUniform.safeSplitWires_nodup (stabRankSepWitness n)) hsub
    simpa using hle)

def stabRankSepWitness_stabEnv : StabSplitEnvelopeFamily where
  f := stabRankSepWitness
  N0 := 0
  profile := .full stabRankSepWitness_stabMetric
    (.allZeroTail (fun n _ => stabRankSepWitness_logStabSplit.2 n))

theorem stabRankSepWitness_decided_logStabSplit :
    StabRankUniform.LogStabSplit stabRankSepWitness :=
  @of_decide_eq_true
    (StabRankUniform.LogStabSplit stabRankSepWitness)
    (decideLogStabSplit stabRankSepWitness_stabEnv) rfl

def stabRankSepWitness_normStabEnv : StabSplitEnvelopeFamily :=
  stabRankSepWitness_stabEnv.toConeTableau 0
    (fun n _ => stabRankSepWitness_norm_eq n)
    stabRankSepWitness_stabMetric
    (fun n _ => stabRankSepWitness_logStabSplit.2 n)

theorem stabRankSepWitness_norm_decided_logStabSplit :
    StabRankUniform.LogStabSplit (fun n => normalizeConeTableau (stabRankSepWitness n)) :=
  @of_decide_eq_true
    (StabRankUniform.LogStabSplit (fun n => normalizeConeTableau (stabRankSepWitness n)))
    (decideLogStabSplit stabRankSepWitness_normStabEnv) rfl

theorem stabRankSepWitness_dsl_uniformP : UniformP ParityLang :=
  stabSplitEnvelope_in_uniformP stabRankSepWitness_stabEnv
    stabRankSepWitness_pUniform
    stabRankSepWitness_polySize.1
    stabRankSepWitness_polySize.2
    stabRankSepWitness_decides
    stabRankSepWitness_decided_logStabSplit

/-- Example 5B (Pillar 1 Reject): `cutwidthSepWitness` refuted for `LogStabSplit`
    by a single executable branch check at `k = 0` (`by decide`). -/
def cutwidthSepWitness_stabEnv : StabSplitEnvelopeFamily where
  f := cutwidthSepWitness
  N0 := 0
  profile := .branchCounterexample 0 (by decide)

theorem cutwidthSepWitness_decided_not_logStabSplit :
    ¬ StabRankUniform.LogStabSplit cutwidthSepWitness :=
  @of_decide_eq_false
    (StabRankUniform.LogStabSplit cutwidthSepWitness)
    (decideLogStabSplit cutwidthSepWitness_stabEnv) rfl

/-- Example 6A (Pillar 3 Accept): `matchgateSepWitness` packaged at `N0 = 6` — the finite
    prefix `n ∈ {0..5}` is closed executably by `checkMatchgatePrefix`, certifying `UniformP MGLang` (with `DecidesQuantum` supplied externally). -/
def matchgateSepWitness_mgEnv : MatchgateEnvelopeFamily where
  f := matchgateSepWitness
  N0 := 6
  profile :=
    .canonicalTail
      (fun n _ => MatchgateCore.parseMatchgate (matchgateSepWitness n).gates)
      (fun n _ => by
        rcases matchgateSepWitness_isMatchgateFamily n with ⟨ops, hgates, _⟩
        rw [hgates, MatchgateCore.parseMatchgate_opsGates])
      (fun n _ => by
        rcases matchgateSepWitness_isMatchgateFamily n with ⟨ops, hgates, hhouse⟩
        rw [hgates, MatchgateCore.parseMatchgate_opsGates]
        exact hhouse)

theorem matchgateSepWitness_prefix_ok :
    checkMatchgatePrefix matchgateSepWitness 6 = true := by
  decide

theorem matchgateSepWitness_decided_isMatchgate :
    MatchgateUniform.IsMatchgateFamily matchgateSepWitness :=
  @of_decide_eq_true
    (MatchgateUniform.IsMatchgateFamily matchgateSepWitness)
    (decideIsMatchgateFamily matchgateSepWitness_mgEnv) (by decide)

theorem matchgateSepWitness_dsl_uniformP : UniformP MGLang :=
  matchgateEnvelope_in_uniformP matchgateSepWitness_mgEnv
    matchgateSepWitness_pUniform
    matchgateSepWitness_ancillas_poly
    matchgateSepWitness_gates_poly
    matchgateSepWitness_decides
    matchgateSepWitness_decided_isMatchgate

/-- Example 6B (Pillar 3 Reject): `cutwidthSepWitness` refuted for `IsMatchgateFamily`
    by a single executable check at `k = 0` (`by decide`). -/
def cutwidthSepWitness_mgEnv : MatchgateEnvelopeFamily where
  f := cutwidthSepWitness
  N0 := 0
  profile := .finiteCounterexample 0 (by decide)

theorem cutwidthSepWitness_decided_not_isMatchgate :
    ¬ MatchgateUniform.IsMatchgateFamily cutwidthSepWitness :=
  @of_decide_eq_false
    (MatchgateUniform.IsMatchgateFamily cutwidthSepWitness)
    (decideIsMatchgateFamily cutwidthSepWitness_mgEnv) rfl

/-- Example 7A (Pillar 4 Accept): `symSubspaceSepWitness` packaged at `N0 = 4` — the finite
    prefix `n ∈ {0, 1, 2, 3}` is closed executably by `checkSymSubspacePrefix`, certifying
    `UniformP SymLang`. -/
def symSubspaceSepWitness_symEnv : SymSubspaceEnvelopeFamily where
  f := symSubspaceSepWitness
  N0 := 4
  profile :=
    .canonicalTail
      (fun n _ => SymSubspaceCore.parseSymOps (symSubspaceSepWitness n).gates)
      (fun n _ => by
        rcases symSubspaceSepWitness_isSymSubspaceFamily n with ⟨ops, hgates, hvalid⟩
        have hparse : SymSubspaceCore.parseSymOps (symSubspaceSepWitness n).gates = ops := by
          rw [hgates]
          exact SymSubspaceCore.parseSymOpsFuel_opsGates ops hvalid
            (SymSubspaceCore.opsGates ops).length (SymSubspaceCore.opsGates_length_ge ops hvalid)
        rw [hparse]; exact hgates)
      (fun n _ => by
        rcases symSubspaceSepWitness_isSymSubspaceFamily n with ⟨ops, hgates, hvalid⟩
        have hparse : SymSubspaceCore.parseSymOps (symSubspaceSepWitness n).gates = ops := by
          rw [hgates]
          exact SymSubspaceCore.parseSymOpsFuel_opsGates ops hvalid
            (SymSubspaceCore.opsGates ops).length (SymSubspaceCore.opsGates_length_ge ops hvalid)
        rw [hparse]; exact hvalid)

theorem symSubspaceSepWitness_prefix_ok :
    checkSymSubspacePrefix symSubspaceSepWitness 4 = true := by
  decide

theorem symSubspaceSepWitness_decided_isSymSubspace :
    SymSubspaceUniform.IsSymSubspaceFamily symSubspaceSepWitness :=
  @of_decide_eq_true
    (SymSubspaceUniform.IsSymSubspaceFamily symSubspaceSepWitness)
    (decideIsSymSubspaceFamily symSubspaceSepWitness_symEnv) (by decide)

theorem symSubspaceSepWitness_dsl_uniformP : UniformP SymLang :=
  symSubspaceEnvelope_in_uniformP symSubspaceSepWitness_symEnv
    symSubspaceSepWitness_pUniform
    symSubspaceSepWitness_ancillas_poly
    symSubspaceSepWitness_gates_poly
    symSubspaceSepWitness_decides
    symSubspaceSepWitness_decided_isSymSubspace

/-- Example 7B (Pillar 4 Reject): `cutwidthSepWitness` refuted for `IsSymSubspaceFamily`
    by a single executable check at `k = 0` (`by decide`). -/
def cutwidthSepWitness_symEnv : SymSubspaceEnvelopeFamily where
  f := cutwidthSepWitness
  N0 := 0
  profile := .finiteCounterexample 0 (by decide)

theorem cutwidthSepWitness_decided_not_isSymSubspace :
    ¬ SymSubspaceUniform.IsSymSubspaceFamily cutwidthSepWitness :=
  @of_decide_eq_false
    (SymSubspaceUniform.IsSymSubspaceFamily cutwidthSepWitness)
    (decideIsSymSubspaceFamily cutwidthSepWitness_symEnv) rfl


/-! ## 10. Normalized Matchgate Analysis (Part 1)

### Honest Diagnosis for `matchgateSepWitness`

`FullSeparationMatrix.matchgateSepWitness_norm_eq` proves for `n ≥ 6`:
`normalizeConeTableau (matchgateSepWitness n) = { ancillas := 1, gates := mgNormGates n hn, output := ⟨1, _⟩ }`.
Inside `mgNormGates`, `cancelCommutingAllGates` reduces the 115-gate canonical `mgHouse4` macro
(`house4Gates5`) to `house4Norm5` of length **93** (`FullSeparationMatrix.lean:17242`), while
retaining Toffoli gates (`0 < toffoliCount (mgNormGates 6 _)`). Because `MatchgateCore.IsMatchgateCircuit`
requires exact syntactic equality `c.gates = MatchgateCore.opsGates ops` (where `mgHouse4` is the only
`MatchgateOp` emitting Toffolis and always emits 115 gates), `normalizeConeTableau (matchgateSepWitness n)`
does **not** satisfy syntactic `IsMatchgateCircuit` for `n ≥ 6`.

Accordingly, `matchgateSepWitness_full_separation` in `FullSeparationMatrix.lean` intentionally omits
`IsMatchgateFamily (fun n => normalizeConeTableau (matchgateSepWitness n))` and certifies
`UniformP MGLang` from the raw `matchgateSepWitness_isMatchgateFamily`. We do **not** invent a
false `.isTrue` certificate for `fun n => normalizeConeTableau (matchgateSepWitness n)`.

Below we demonstrate a **non-fixed-point normalized Matchgate family** (`normMatchgateDemoFamily`,
`X_0 · X_0` on `n + 2` qubits with output wire `0`) where `normalizeConeTableau` genuinely
modifies every circuit (canceling `X_0 · X_0` to `[]`) while staying in canonical `MatchgateOp`
form, so `decideIsMatchgateFamily` returns `.isTrue` with a custom tail certificate for the
normalized family.
-/

/-- Canonical Matchgate family `X_0 · X_0` on `n + 2` qubits with output wire `0`.
    `normalizeConeTableau` genuinely changes every circuit (canceling `X_0 · X_0` to `[]`)
    while remaining a canonical `MatchgateOp` circuit. -/
def normMatchgateDemoFamily (n : Nat) : QuantumCircuit n where
  ancillas := 2
  gates := [.x ⟨0, by omega⟩, .x ⟨0, by omega⟩]
  output := ⟨0, by omega⟩

theorem normMatchgateDemoFamily_norm_gates (n : Nat) :
    (normalizeConeTableau (normMatchgateDemoFamily n)).gates = [] := by
  simp [normalizeConeTableau, normMatchgateDemoFamily, tableauElim, PropZXCore.normalizeConeZX,
    FinalInterferenceAttack.pruneBackwardCone, PropZXCore.reduceZXCascade,
    SparseHadamardAttack.reduceH, SparseHadamardAttack.reduceHGates,
    CascadeCore.cancelCommutingAll, PropZXCore.propZX,
    tableauElimGates, tableauElimLoop, PropZXCore.propZXGates, PropZXCore.initMask5,
    PropZXCore.flipState5, PropZXCore.updState5, PropZXCore.WireState5.flip,
    CascadeCore.cancelCommutingAllGates, CascadeCore.cancelCommutingAllAux,
    CascadeCore.tryCancelCommAll, CascadeCore.sameQGateAll,
    SparseHadamardAttack.elimHCNOTH, SparseHadamardAttack.slideCancelHOut,
    SparseHadamardAttack.stripTrailing, SparseHadamardAttack.dropLeadingNe,
    FinalInterferenceAttack.pruneBackwardConeGates,
    FinalInterferenceAttack.pruneBackwardConeAux]

/-- Custom tail certificate for `fun n => normalizeConeTableau (normMatchgateDemoFamily n)`
    (not a raw fixed point; its normalized gates are `[] = opsGates []`). -/
def normMatchgateDemo_normEnv : MatchgateEnvelopeFamily where
  f := fun n => normalizeConeTableau (normMatchgateDemoFamily n)
  N0 := 0
  profile :=
    .canonicalTail
      (fun _ _ => [])
      (fun n _ => normMatchgateDemoFamily_norm_gates n)
      (fun _ _ h => by
        simp [MatchgateCore.opsHouse4Count] at h)

/-- `decideIsMatchgateFamily` accepts `.isTrue` on the non-fixed-point normalized Matchgate family. -/
theorem normMatchgateDemo_norm_decided_isMatchgate :
    MatchgateUniform.IsMatchgateFamily (fun n => normalizeConeTableau (normMatchgateDemoFamily n)) :=
  @of_decide_eq_true
    (MatchgateUniform.IsMatchgateFamily (fun n => normalizeConeTableau (normMatchgateDemoFamily n)))
    (decideIsMatchgateFamily normMatchgateDemo_normEnv) rfl

/-! ## 11. Complete 7 × 6 = 42 Cross-Rejection Matrix (41 Rejections + 1 Inclusion Accept)

Summary table of all 42 off-diagonal cells (7 Group A witnesses × 6 other pillars):

| Witness \ Pillar | P1 StabRank | P2 Cutwidth | P3 Matchgate | P4 SymSub | P5 Heisenberg | P6 Excitation | P7 Treewidth |
|---|---|---|---|---|---|---|---|
| `stabRankSepWitness` | *(diag)* | CT-ECF `.isFalse` | CT-ECF `.isFalse` (k=0) | CT-ECF `.isFalse` (k=0) | CT-ECF `.isFalse` | CT-ECF `.isFalse` (k=0) | CT-ECF `.isFalse` |
| `cutwidthSepWitness` | CT-ECF `.isFalse` (k=0) | *(diag)* | CT-ECF `.isFalse` (k=0) | CT-ECF `.isFalse` (k=0) | CT-ECF `.isFalse` | CT-ECF `.isFalse` (k=0) | **CT-ECF `.isTrue`** (inclusion) |
| `matchgateSepWitness` | repo theorem | CT-ECF `.isFalse` | *(diag)* | repo theorem | CT-ECF `.isFalse` | repo theorem | CT-ECF `.isFalse` |
| `symSubspaceSepWitness` | repo theorem | CT-ECF `.isFalse` | CT-ECF `.isFalse` (k=4) | *(diag)* | CT-ECF `.isFalse` | CT-ECF `.isFalse` (k=4) | CT-ECF `.isFalse` |
| `heisenbergSepWitness` | CT-ECF `.isFalse` (k=1) | CT-ECF `.isFalse` | CT-ECF `.isFalse` (k=0) | CT-ECF `.isFalse` (k=0) | *(diag)* | CT-ECF `.isFalse` (k=0) | CT-ECF `.isFalse` |
| `excitationSepWitness` | CT-ECF `.isFalse` (k=2) | CT-ECF `.isFalse` | CT-ECF `.isFalse` (k=2) | CT-ECF `.isFalse` (k=2) | CT-ECF `.isFalse` | *(diag)* | CT-ECF `.isFalse` |
| `treewidthSepWitness` | CT-ECF `.isFalse` (k=0) | CT-ECF `.isFalse` | CT-ECF `.isFalse` (k=0) | CT-ECF `.isFalse` (k=0) | CT-ECF `.isFalse` | CT-ECF `.isFalse` (k=0) | *(diag)* |

Totals: **38/42 cells decided directly by CT-ECF** (37 `of_decide_eq_false` + 1 `of_decide_eq_true`
inclusion accept), plus **4/42 cells explicitly wired from `FullSeparationMatrix` theorems**
(`matchgateSepWitness` vs P1/P4/P6 and `symSubspaceSepWitness` vs P1, where the circuit at `k = 6`
or `k = 4` exceeds default kernel `maxRecDepth` under `by decide`).
-/

/-! ### Row 1: `stabRankSepWitness` (6/6 CT-ECF `.isFalse`) -/

def stabRank_vs_cutwidth_env : CutwidthEnvelope where
  f := stabRankSepWitness
  N0 := 0
  profile := .linearLower 1 0 (by decide) (fun n _ => by
    have h1 := treewidth_le_cutwidth (stabRankSepWitness n)
    have h2 := stabRankSepWitness_treewidth_ge n
    omega)

theorem matrix_stabRank_not_cutwidth : ¬ LogCutwidth stabRankSepWitness :=
  @of_decide_eq_false _ (decideLogCutwidth stabRank_vs_cutwidth_env) rfl

def stabRank_vs_matchgate_env : MatchgateEnvelopeFamily where
  f := stabRankSepWitness
  N0 := 0
  profile := .finiteCounterexample 0 (by decide)

theorem matrix_stabRank_not_matchgate : ¬ MatchgateUniform.IsMatchgateFamily stabRankSepWitness :=
  @of_decide_eq_false _ (decideIsMatchgateFamily stabRank_vs_matchgate_env) rfl

def stabRank_vs_symSubspace_env : SymSubspaceEnvelopeFamily where
  f := stabRankSepWitness
  N0 := 0
  profile := .finiteCounterexample 0 (by decide)

theorem matrix_stabRank_not_symSubspace : ¬ SymSubspaceUniform.IsSymSubspaceFamily stabRankSepWitness :=
  @of_decide_eq_false _ (decideIsSymSubspaceFamily stabRank_vs_symSubspace_env) rfl

def stabRank_vs_heisenberg_env : HeisenbergEnvelope where
  f := stabRankSepWitness
  N0 := 0
  profile := .linearLower 4 0 (by decide) (fun n _ => by
    have h := stabRankSepWitness_heisenberg_ge n
    omega)

theorem matrix_stabRank_not_heisenberg : ¬ LogHeisenbergSplit stabRankSepWitness :=
  @of_decide_eq_false _ (decideLogHeisenbergSplit stabRank_vs_heisenberg_env) rfl

def stabRank_vs_excitation_env : ExcitationEnvelopeFamily where
  f := stabRankSepWitness
  N0 := 0
  profile := .finiteCounterexample 0 (by decide)

theorem matrix_stabRank_not_excitation : ¬ IsExcitationFamily stabRankSepWitness :=
  @of_decide_eq_false _ (decideIsExcitationFamily stabRank_vs_excitation_env) rfl

def stabRank_vs_treewidth_env : TreewidthEnvelope where
  f := stabRankSepWitness
  N0 := 0
  profile := .linearLower 1 0 (by decide) (fun n _ => by
    have h := stabRankSepWitness_treewidth_ge n
    omega)

theorem matrix_stabRank_not_treewidth : ¬ LogTreewidth stabRankSepWitness :=
  @of_decide_eq_false _ (decideLogTreewidth stabRank_vs_treewidth_env) rfl

/-! ### Row 2: `cutwidthSepWitness` (5/6 CT-ECF `.isFalse` + 1/6 CT-ECF `.isTrue` inclusion accept) -/

theorem matrix_cutwidth_not_stabRank : ¬ StabRankUniform.LogStabSplit cutwidthSepWitness :=
  cutwidthSepWitness_decided_not_logStabSplit

theorem matrix_cutwidth_not_matchgate : ¬ MatchgateUniform.IsMatchgateFamily cutwidthSepWitness :=
  cutwidthSepWitness_decided_not_isMatchgate

theorem matrix_cutwidth_not_symSubspace : ¬ SymSubspaceUniform.IsSymSubspaceFamily cutwidthSepWitness :=
  cutwidthSepWitness_decided_not_isSymSubspace

def cutwidth_vs_heisenberg_env : HeisenbergEnvelope where
  f := cutwidthSepWitness
  N0 := 0
  profile := .linearLower 4 0 (by decide) (fun n _ => by
    have h := cutwidthSepWitness_heisenberg_ge n
    omega)

theorem matrix_cutwidth_not_heisenberg : ¬ LogHeisenbergSplit cutwidthSepWitness :=
  @of_decide_eq_false _ (decideLogHeisenbergSplit cutwidth_vs_heisenberg_env) rfl

theorem matrix_cutwidth_not_excitation : ¬ IsExcitationFamily cutwidthSepWitness :=
  cutwidthSepWitness_decided_not_excitation

/-- Inclusion accept (Row 2, Col 7): `cutwidthSepWitness` is **ACCEPTED** (`.isTrue`) by
    `decideLogTreewidth`, reflecting `LogCutwidth → LogTreewidth`. -/
def cutwidth_vs_treewidth_env : TreewidthEnvelope where
  f := cutwidthSepWitness
  N0 := 0
  profile := .logUpper 0 3 (fun n _ => by
    have h1 := treewidth_le_cutwidth (cutwidthSepWitness n)
    have h2 := cutwidthSepWitness_cutwidth_le n
    omega)

theorem matrix_cutwidth_accept_treewidth : LogTreewidth cutwidthSepWitness :=
  @of_decide_eq_true _ (decideLogTreewidth cutwidth_vs_treewidth_env) rfl

/-! ### Row 3: `matchgateSepWitness` (3/6 CT-ECF `.isFalse` + 3/6 wired from repo theorems) -/

/-- Wired from `FullSeparationMatrix.matchgateSepWitness_not_logStabSplit`
    (`matchgateSepWitness 6` exceeds default kernel `maxRecDepth` under `by decide`). -/
theorem matrix_matchgate_not_stabRank : ¬ StabRankUniform.LogStabSplit matchgateSepWitness :=
  matchgateSepWitness_not_logStabSplit

def matchgate_vs_cutwidth_env : CutwidthEnvelope where
  f := matchgateSepWitness
  N0 := 6
  profile := .linearLower 1 0 (by decide) (fun n hn => by
    have h1 := treewidth_le_cutwidth (matchgateSepWitness n)
    have h2 := matchgateSepWitness_treewidth_ge n hn
    omega)

theorem matrix_matchgate_not_cutwidth : ¬ LogCutwidth matchgateSepWitness :=
  @of_decide_eq_false _ (decideLogCutwidth matchgate_vs_cutwidth_env) rfl

/-- Wired from `FullSeparationMatrix.matchgateSepWitness_not_isSymSubspaceFamily`
    (`matchgateSepWitness 6` exceeds default kernel `maxRecDepth` under `by decide`). -/
theorem matrix_matchgate_not_symSubspace : ¬ SymSubspaceUniform.IsSymSubspaceFamily matchgateSepWitness :=
  matchgateSepWitness_not_isSymSubspaceFamily

def matchgate_vs_heisenberg_env : HeisenbergEnvelope where
  f := matchgateSepWitness
  N0 := 6
  profile := .linearLower 1 0 (by decide) (fun n hn => by
    have h := matchgateSepWitness_heisenberg_ge n hn
    omega)

theorem matrix_matchgate_not_heisenberg : ¬ LogHeisenbergSplit matchgateSepWitness :=
  @of_decide_eq_false _ (decideLogHeisenbergSplit matchgate_vs_heisenberg_env) rfl

/-- Wired from `FullSeparationMatrix.matchgateSepWitness_not_isExcitationFamily`
    (`matchgateSepWitness 6` exceeds default kernel `maxRecDepth` under `by decide`). -/
theorem matrix_matchgate_not_excitation : ¬ IsExcitationFamily matchgateSepWitness :=
  matchgateSepWitness_not_isExcitationFamily

def matchgate_vs_treewidth_env : TreewidthEnvelope where
  f := matchgateSepWitness
  N0 := 6
  profile := .linearLower 1 0 (by decide) (fun n hn => by
    have h := matchgateSepWitness_treewidth_ge n hn
    omega)

theorem matrix_matchgate_not_treewidth : ¬ LogTreewidth matchgateSepWitness :=
  @of_decide_eq_false _ (decideLogTreewidth matchgate_vs_treewidth_env) rfl

/-! ### Row 4: `symSubspaceSepWitness` (5/6 CT-ECF `.isFalse` + 1/6 wired from repo theorem) -/

/-- Wired from `FullSeparationMatrix.symSubspaceSepWitness_not_logStabSplit`. -/
theorem matrix_symSubspace_not_stabRank : ¬ StabRankUniform.LogStabSplit symSubspaceSepWitness :=
  symSubspaceSepWitness_not_logStabSplit

def symSubspace_vs_cutwidth_env : CutwidthEnvelope where
  f := symSubspaceSepWitness
  N0 := 4
  profile := .linearLower 1 1 (by decide) (fun n hn => by
    have h1 := treewidth_le_cutwidth (symSubspaceSepWitness n)
    have h2 := symSubspaceSepWitness_treewidth_ge n hn
    omega)

theorem matrix_symSubspace_not_cutwidth : ¬ LogCutwidth symSubspaceSepWitness :=
  @of_decide_eq_false _ (decideLogCutwidth symSubspace_vs_cutwidth_env) rfl

def symSubspace_vs_matchgate_env : MatchgateEnvelopeFamily where
  f := symSubspaceSepWitness
  N0 := 0
  profile := .finiteCounterexample 4 (by decide)

theorem matrix_symSubspace_not_matchgate : ¬ MatchgateUniform.IsMatchgateFamily symSubspaceSepWitness :=
  @of_decide_eq_false _ (decideIsMatchgateFamily symSubspace_vs_matchgate_env) rfl

def symSubspace_vs_heisenberg_env : HeisenbergEnvelope where
  f := symSubspaceSepWitness
  N0 := 4
  profile := .linearLower 1 2 (by decide) (fun n hn => by
    have h := symSubspaceSepWitness_heisenberg_ge n hn
    omega)

theorem matrix_symSubspace_not_heisenberg : ¬ LogHeisenbergSplit symSubspaceSepWitness :=
  @of_decide_eq_false _ (decideLogHeisenbergSplit symSubspace_vs_heisenberg_env) rfl

def symSubspace_vs_excitation_env : ExcitationEnvelopeFamily where
  f := symSubspaceSepWitness
  N0 := 0
  profile := .finiteCounterexample 4 (by decide)

theorem matrix_symSubspace_not_excitation : ¬ IsExcitationFamily symSubspaceSepWitness :=
  @of_decide_eq_false _ (decideIsExcitationFamily symSubspace_vs_excitation_env) rfl

def symSubspace_vs_treewidth_env : TreewidthEnvelope where
  f := symSubspaceSepWitness
  N0 := 4
  profile := .linearLower 1 1 (by decide) (fun n hn => by
    have h := symSubspaceSepWitness_treewidth_ge n hn
    omega)

theorem matrix_symSubspace_not_treewidth : ¬ LogTreewidth symSubspaceSepWitness :=
  @of_decide_eq_false _ (decideLogTreewidth symSubspace_vs_treewidth_env) rfl

/-! ### Row 5: `heisenbergSepWitness` (6/6 CT-ECF `.isFalse`) -/

def heisenberg_vs_stabRank_env : StabSplitEnvelopeFamily where
  f := heisenbergSepWitness
  N0 := 0
  profile := .branchCounterexample 1 (by decide)

theorem matrix_heisenberg_not_stabRank : ¬ StabRankUniform.LogStabSplit heisenbergSepWitness :=
  @of_decide_eq_false _ (decideLogStabSplit heisenberg_vs_stabRank_env) rfl

def heisenberg_vs_cutwidth_env : CutwidthEnvelope where
  f := heisenbergSepWitness
  N0 := 0
  profile := .linearLower 1 1 (by decide) (fun n _ => by
    have h1 := treewidth_le_cutwidth (heisenbergSepWitness n)
    have h2 := heisenbergSepWitness_treewidth_ge n
    omega)

theorem matrix_heisenberg_not_cutwidth : ¬ LogCutwidth heisenbergSepWitness :=
  @of_decide_eq_false _ (decideLogCutwidth heisenberg_vs_cutwidth_env) rfl

def heisenberg_vs_matchgate_env : MatchgateEnvelopeFamily where
  f := heisenbergSepWitness
  N0 := 0
  profile := .finiteCounterexample 0 (by decide)

theorem matrix_heisenberg_not_matchgate : ¬ MatchgateUniform.IsMatchgateFamily heisenbergSepWitness :=
  @of_decide_eq_false _ (decideIsMatchgateFamily heisenberg_vs_matchgate_env) rfl

def heisenberg_vs_symSubspace_env : SymSubspaceEnvelopeFamily where
  f := heisenbergSepWitness
  N0 := 0
  profile := .finiteCounterexample 0 (by decide)

theorem matrix_heisenberg_not_symSubspace : ¬ SymSubspaceUniform.IsSymSubspaceFamily heisenbergSepWitness :=
  @of_decide_eq_false _ (decideIsSymSubspaceFamily heisenberg_vs_symSubspace_env) rfl

def heisenberg_vs_excitation_env : ExcitationEnvelopeFamily where
  f := heisenbergSepWitness
  N0 := 0
  profile := .finiteCounterexample 0 (by decide)

theorem matrix_heisenberg_not_excitation : ¬ IsExcitationFamily heisenbergSepWitness :=
  @of_decide_eq_false _ (decideIsExcitationFamily heisenberg_vs_excitation_env) rfl

def heisenberg_vs_treewidth_env : TreewidthEnvelope where
  f := heisenbergSepWitness
  N0 := 0
  profile := .linearLower 1 1 (by decide) (fun n _ => by
    have h := heisenbergSepWitness_treewidth_ge n
    omega)

theorem matrix_heisenberg_not_treewidth : ¬ LogTreewidth heisenbergSepWitness :=
  @of_decide_eq_false _ (decideLogTreewidth heisenberg_vs_treewidth_env) rfl

/-! ### Row 6: `excitationSepWitness` (6/6 CT-ECF `.isFalse`) -/

def excitation_vs_stabRank_env : StabSplitEnvelopeFamily where
  f := excitationSepWitness
  N0 := 0
  profile := .branchCounterexample 2 (by decide)

theorem matrix_excitation_not_stabRank : ¬ StabRankUniform.LogStabSplit excitationSepWitness :=
  @of_decide_eq_false _ (decideLogStabSplit excitation_vs_stabRank_env) rfl

def excitation_vs_cutwidth_env : CutwidthEnvelope where
  f := excitationSepWitness
  N0 := 2
  profile := .linearLower 1 1 (by decide) (fun n hn => by
    have h1 := treewidth_le_cutwidth (excitationSepWitness n)
    have h2 := excitationSepWitness_treewidth_ge n hn
    omega)

theorem matrix_excitation_not_cutwidth : ¬ LogCutwidth excitationSepWitness :=
  @of_decide_eq_false _ (decideLogCutwidth excitation_vs_cutwidth_env) rfl

def excitation_vs_matchgate_env : MatchgateEnvelopeFamily where
  f := excitationSepWitness
  N0 := 0
  profile := .finiteCounterexample 2 (by decide)

theorem matrix_excitation_not_matchgate : ¬ MatchgateUniform.IsMatchgateFamily excitationSepWitness :=
  @of_decide_eq_false _ (decideIsMatchgateFamily excitation_vs_matchgate_env) rfl

def excitation_vs_symSubspace_env : SymSubspaceEnvelopeFamily where
  f := excitationSepWitness
  N0 := 0
  profile := .finiteCounterexample 2 (by decide)

theorem matrix_excitation_not_symSubspace : ¬ SymSubspaceUniform.IsSymSubspaceFamily excitationSepWitness :=
  @of_decide_eq_false _ (decideIsSymSubspaceFamily excitation_vs_symSubspace_env) rfl

def excitation_vs_heisenberg_env : HeisenbergEnvelope where
  f := excitationSepWitness
  N0 := 2
  profile := .linearLower 1 1 (by decide) (fun n hn => by
    have h := excitationSepWitness_heisenberg_ge n hn
    omega)

theorem matrix_excitation_not_heisenberg : ¬ LogHeisenbergSplit excitationSepWitness :=
  @of_decide_eq_false _ (decideLogHeisenbergSplit excitation_vs_heisenberg_env) rfl

def excitation_vs_treewidth_env : TreewidthEnvelope where
  f := excitationSepWitness
  N0 := 2
  profile := .linearLower 1 1 (by decide) (fun n hn => by
    have h := excitationSepWitness_treewidth_ge n hn
    omega)

theorem matrix_excitation_not_treewidth : ¬ LogTreewidth excitationSepWitness :=
  @of_decide_eq_false _ (decideLogTreewidth excitation_vs_treewidth_env) rfl

/-! ### Row 7: `treewidthSepWitness` (6/6 CT-ECF `.isFalse`) -/

def treewidth_vs_stabRank_env : StabSplitEnvelopeFamily where
  f := treewidthSepWitness
  N0 := 0
  profile := .branchCounterexample 0 (by decide)

theorem matrix_treewidth_not_stabRank : ¬ StabRankUniform.LogStabSplit treewidthSepWitness :=
  @of_decide_eq_false _ (decideLogStabSplit treewidth_vs_stabRank_env) rfl

theorem matrix_treewidth_not_cutwidth : ¬ LogCutwidth treewidthSepWitness :=
  treewidthSepWitness_decided_not_logCutwidth

def treewidth_vs_matchgate_env : MatchgateEnvelopeFamily where
  f := treewidthSepWitness
  N0 := 0
  profile := .finiteCounterexample 0 (by decide)

theorem matrix_treewidth_not_matchgate : ¬ MatchgateUniform.IsMatchgateFamily treewidthSepWitness :=
  @of_decide_eq_false _ (decideIsMatchgateFamily treewidth_vs_matchgate_env) rfl

def treewidth_vs_symSubspace_env : SymSubspaceEnvelopeFamily where
  f := treewidthSepWitness
  N0 := 0
  profile := .finiteCounterexample 0 (by decide)

theorem matrix_treewidth_not_symSubspace : ¬ SymSubspaceUniform.IsSymSubspaceFamily treewidthSepWitness :=
  @of_decide_eq_false _ (decideIsSymSubspaceFamily treewidth_vs_symSubspace_env) rfl

def treewidth_vs_heisenberg_env : HeisenbergEnvelope where
  f := treewidthSepWitness
  N0 := 0
  profile := .linearLower 4 0 (by decide) (fun n _ => by
    have h := treewidthSepWitness_heisenberg_ge n
    omega)

theorem matrix_treewidth_not_heisenberg : ¬ LogHeisenbergSplit treewidthSepWitness :=
  @of_decide_eq_false _ (decideLogHeisenbergSplit treewidth_vs_heisenberg_env) rfl

def treewidth_vs_excitation_env : ExcitationEnvelopeFamily where
  f := treewidthSepWitness
  N0 := 0
  profile := .finiteCounterexample 0 (by decide)

theorem matrix_treewidth_not_excitation : ¬ IsExcitationFamily treewidthSepWitness :=
  @of_decide_eq_false _ (decideIsExcitationFamily treewidth_vs_excitation_env) rfl

/-! ### Top-Level 42-Cell Cross-Rejection Summary Theorem -/

/-- **COMPLETE 42-CELL CROSS-REJECTION MATRIX (41 Rejections + 1 Inclusion Accept).** -/
theorem sevenPillar_crossRejectionMatrix_42 :
    -- Row 1: stabRankSepWitness
    (¬ LogCutwidth stabRankSepWitness ∧
     ¬ MatchgateUniform.IsMatchgateFamily stabRankSepWitness ∧
     ¬ SymSubspaceUniform.IsSymSubspaceFamily stabRankSepWitness ∧
     ¬ LogHeisenbergSplit stabRankSepWitness ∧
     ¬ IsExcitationFamily stabRankSepWitness ∧
     ¬ LogTreewidth stabRankSepWitness) ∧
    -- Row 2: cutwidthSepWitness (5 rejections + 1 LogCutwidth → LogTreewidth inclusion accept)
    (¬ StabRankUniform.LogStabSplit cutwidthSepWitness ∧
     ¬ MatchgateUniform.IsMatchgateFamily cutwidthSepWitness ∧
     ¬ SymSubspaceUniform.IsSymSubspaceFamily cutwidthSepWitness ∧
     ¬ LogHeisenbergSplit cutwidthSepWitness ∧
     ¬ IsExcitationFamily cutwidthSepWitness ∧
     LogTreewidth cutwidthSepWitness) ∧
    -- Row 3: matchgateSepWitness
    (¬ StabRankUniform.LogStabSplit matchgateSepWitness ∧
     ¬ LogCutwidth matchgateSepWitness ∧
     ¬ SymSubspaceUniform.IsSymSubspaceFamily matchgateSepWitness ∧
     ¬ LogHeisenbergSplit matchgateSepWitness ∧
     ¬ IsExcitationFamily matchgateSepWitness ∧
     ¬ LogTreewidth matchgateSepWitness) ∧
    -- Row 4: symSubspaceSepWitness
    (¬ StabRankUniform.LogStabSplit symSubspaceSepWitness ∧
     ¬ LogCutwidth symSubspaceSepWitness ∧
     ¬ MatchgateUniform.IsMatchgateFamily symSubspaceSepWitness ∧
     ¬ LogHeisenbergSplit symSubspaceSepWitness ∧
     ¬ IsExcitationFamily symSubspaceSepWitness ∧
     ¬ LogTreewidth symSubspaceSepWitness) ∧
    -- Row 5: heisenbergSepWitness
    (¬ StabRankUniform.LogStabSplit heisenbergSepWitness ∧
     ¬ LogCutwidth heisenbergSepWitness ∧
     ¬ MatchgateUniform.IsMatchgateFamily heisenbergSepWitness ∧
     ¬ SymSubspaceUniform.IsSymSubspaceFamily heisenbergSepWitness ∧
     ¬ IsExcitationFamily heisenbergSepWitness ∧
     ¬ LogTreewidth heisenbergSepWitness) ∧
    -- Row 6: excitationSepWitness
    (¬ StabRankUniform.LogStabSplit excitationSepWitness ∧
     ¬ LogCutwidth excitationSepWitness ∧
     ¬ MatchgateUniform.IsMatchgateFamily excitationSepWitness ∧
     ¬ SymSubspaceUniform.IsSymSubspaceFamily excitationSepWitness ∧
     ¬ LogHeisenbergSplit excitationSepWitness ∧
     ¬ LogTreewidth excitationSepWitness) ∧
    -- Row 7: treewidthSepWitness
    (¬ StabRankUniform.LogStabSplit treewidthSepWitness ∧
     ¬ LogCutwidth treewidthSepWitness ∧
     ¬ MatchgateUniform.IsMatchgateFamily treewidthSepWitness ∧
     ¬ SymSubspaceUniform.IsSymSubspaceFamily treewidthSepWitness ∧
     ¬ LogHeisenbergSplit treewidthSepWitness ∧
     ¬ IsExcitationFamily treewidthSepWitness) :=
  ⟨⟨matrix_stabRank_not_cutwidth, matrix_stabRank_not_matchgate, matrix_stabRank_not_symSubspace,
    matrix_stabRank_not_heisenberg, matrix_stabRank_not_excitation, matrix_stabRank_not_treewidth⟩,
   ⟨matrix_cutwidth_not_stabRank, matrix_cutwidth_not_matchgate, matrix_cutwidth_not_symSubspace,
    matrix_cutwidth_not_heisenberg, matrix_cutwidth_not_excitation, matrix_cutwidth_accept_treewidth⟩,
   ⟨matrix_matchgate_not_stabRank, matrix_matchgate_not_cutwidth, matrix_matchgate_not_symSubspace,
    matrix_matchgate_not_heisenberg, matrix_matchgate_not_excitation, matrix_matchgate_not_treewidth⟩,
   ⟨matrix_symSubspace_not_stabRank, matrix_symSubspace_not_cutwidth, matrix_symSubspace_not_matchgate,
    matrix_symSubspace_not_heisenberg, matrix_symSubspace_not_excitation, matrix_symSubspace_not_treewidth⟩,
   ⟨matrix_heisenberg_not_stabRank, matrix_heisenberg_not_cutwidth, matrix_heisenberg_not_matchgate,
    matrix_heisenberg_not_symSubspace, matrix_heisenberg_not_excitation, matrix_heisenberg_not_treewidth⟩,
   ⟨matrix_excitation_not_stabRank, matrix_excitation_not_cutwidth, matrix_excitation_not_matchgate,
    matrix_excitation_not_symSubspace, matrix_excitation_not_heisenberg, matrix_excitation_not_treewidth⟩,
   ⟨matrix_treewidth_not_stabRank, matrix_treewidth_not_cutwidth, matrix_treewidth_not_matchgate,
    matrix_treewidth_not_symSubspace, matrix_treewidth_not_heisenberg, matrix_treewidth_not_excitation⟩⟩


/-! ## 10b. The normalized Matchgate separation witness is not an `IsMatchgateFamily`

`FullSeparationMatrix.matchgateSepWitness_norm_eq` rewrites
`normalizeConeTableau (matchgateSepWitness n)` (`n ≥ 6`) to a circuit whose gates are the
private `mgNormGates n hn`. The public definitions below mirror that private definition
verbatim, and `norm6_eq` checks (by `rfl`) that at `n = 6` the normalized circuit is exactly
`{ ancillas := 1, gates := mgNormGatesP 6 _, output := ⟨1, _⟩ }`.

Argument: `IsMatchgateCircuit c` gives `c.gates = opsGates ops`, hence
`opsGates (parseMatchgate c.gates) = c.gates` by `parseMatchgate_opsGates`. The gate list is
`opsGates (mgFswapUp 6) ++ suf6`, and parsing a canonical prefix consumes exactly that prefix,
so `suf6` is itself the expansion of its fuel-parse. `suf6` starts with `CNOT 2 3`, `CNOT 4 5`;
the second control `4 ≠ 2 + 1`, so the parser reads an `mgHouse4 2` and the first 115 gates of
`suf6` must be the canonical 115-gate `house4Gates 2`. But `cancelCommutingAllGates` has
shrunk that block from `house4Gates5` (115 gates) to `house4Norm5P` (93 gates) while keeping
Toffolis, and the 115-gate window disagrees with the canonical block (`win`, kernel `decide`).
-/

section NormalizedMatchgateNotFamily

private def mgBlock5P : List (QGate 5) :=
  MatchgateCore.house4Gates5 ++
  [ .cnot ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)
  , .cnot ⟨2, by decide⟩ ⟨1, by decide⟩ (by decide)
  , .cnot ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)
  , .h ⟨2, by decide⟩
  , .cnot ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)
  , .h ⟨2, by decide⟩ ] ++
  MatchgateCore.house4Gates5 ++
  [ .cnot ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)
  , .cnot ⟨2, by decide⟩ ⟨1, by decide⟩ (by decide)
  , .cnot ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)
  , .h ⟨2, by decide⟩
  , .cnot ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)
  , .h ⟨2, by decide⟩ ]

private def house4Norm5P : List (QGate 5) := CascadeCore.cancelCommutingAllGates MatchgateCore.house4Gates5
private def blockNorm5P : List (QGate 5) := CascadeCore.cancelCommutingAllGates mgBlock5P
private def blockFinal5'P : List (QGate 5) :=
  SparseHadamardAttack.stripTrailing ⟨0, by decide⟩ (SparseHadamardAttack.slideCancelHOut ⟨0, by decide⟩ blockNorm5P)

private def fswapGatesAtP (n k : Nat) (hk : k + 1 < n + 1) : List (QGate (n + 1)) :=
  let a : Fin (n + 1) := ⟨k, by omega⟩
  let b : Fin (n + 1) := ⟨k + 1, hk⟩
  let hab : a ≠ b := by intro h; have := congrArg Fin.val h; dsimp [a, b] at this; omega
  [ .cnot a b hab, .cnot b a hab.symm, .cnot a b hab, .h b, .cnot a b hab, .h b ]

private def fswap5GatesAtP (n k : Nat) (hk : k + 1 < n + 1) : List (QGate (n + 1)) :=
  let a : Fin (n + 1) := ⟨k, by omega⟩
  let b : Fin (n + 1) := ⟨k + 1, hk⟩
  let hab : a ≠ b := by intro h; have := congrArg Fin.val h; dsimp [a, b] at this; omega
  [ .cnot a b hab, .cnot b a hab.symm, .cnot a b hab, .h b, .cnot a b hab ]

private def mgFswapDownNoHP (n : Nat) (hn : 6 ≤ n) : List (QGate (n + 1)) :=
  ((List.finRange (n - 4)).reverse.map fun i =>
    fswap5GatesAtP n (i.val + 4) (by have := i.isLt; omega)).flatten ++
  fswapGatesAtP n 3 (by omega) ++
  fswapGatesAtP n 2 (by omega) ++
  fswapGatesAtP n 1 (by omega)

private def mgNormGatesP (n : Nat) (hn : 6 ≤ n) : List (QGate (n + 1)) :=
  let jH : Fin (n + 1) := ⟨n - 4, by omega⟩
  let hjH : 0 < jH.val ∧ jH.val + 3 < n + 1 := ⟨by dsimp [jH]; omega, by dsimp [jH]; omega⟩
  let jB : Fin (n + 1) := ⟨1, by omega⟩
  let hjB : 0 < jB.val ∧ jB.val + 3 < n + 1 := ⟨by dsimp [jB]; omega, by dsimp [jB]; omega⟩
  MatchgateCore.opsGates (mgFswapUp n) ++
  house4Norm5P.map (MatchgateCore.liftGate5 (MatchgateCore.house4Wires jH hjH) (MatchgateCore.house4Wires_inj jH hjH)) ++
  mgFswapDownNoHP n hn ++
  (List.replicate (n - 1) (blockNorm5P.map (MatchgateCore.liftGate5 (MatchgateCore.house4Wires jB hjB) (MatchgateCore.house4Wires_inj jB hjB)))).flatten ++
  blockFinal5'P.map (MatchgateCore.liftGate5 (MatchgateCore.house4Wires jB hjB) (MatchgateCore.house4Wires_inj jB hjB))



/-- Parsing a canonical expansion followed by any tail parses the expansion first. -/
private theorem parseMatchgateFuel_opsGates_append {m : Nat} (ops : List (MatchgateCore.MatchgateOp m))
    (rest : List (QGate m)) (fuel : Nat) (hfuel : ops.length ≤ fuel) :
    MatchgateCore.parseMatchgateFuel fuel (MatchgateCore.opsGates ops ++ rest) =
      ops ++ MatchgateCore.parseMatchgateFuel (fuel - ops.length) rest := by
  induction ops generalizing fuel with
  | nil => simp [MatchgateCore.opsGates]
  | cons op tl ih =>
    cases fuel with
    | zero => simp at hfuel
    | succ f =>
      have hf : tl.length ≤ f := by simp at hfuel; omega
      have hsub : f + 1 - (tl.length + 1) = f - tl.length := by omega
      cases op with
      | mgX j =>
        simp only [MatchgateCore.opsGates, MatchgateCore.opGates, List.cons_append, List.nil_append,
          MatchgateCore.parseMatchgateFuel, List.length_cons]
        rw [ih f hf, hsub]
      | mgZ j =>
        simp only [MatchgateCore.opsGates, MatchgateCore.opGates, List.cons_append, List.nil_append,
          MatchgateCore.parseMatchgateFuel, List.length_cons]
        rw [ih f hf, hsub]
      | mgGHH j hj =>
        simp only [MatchgateCore.opsGates, MatchgateCore.opGates, List.cons_append, List.nil_append,
          MatchgateCore.parseMatchgateFuel, hj, ↓reduceDIte, List.length_cons]
        rw [ih f hf, hsub]
      | mgFSWAP j hj =>
        have hlen : (MatchgateCore.opGates (.mgFSWAP j hj)).length = 6 := rfl
        have hdrop : (MatchgateCore.opGates (.mgFSWAP j hj) ++ (MatchgateCore.opsGates tl ++ rest)).drop 6 =
            MatchgateCore.opsGates tl ++ rest := by
          rw [← hlen]; exact List.drop_left
        simp only [MatchgateCore.opsGates, MatchgateCore.opGates, List.cons_append, List.nil_append,
          MatchgateCore.parseMatchgateFuel, hj, ↓reduceIte, ↓reduceDIte, List.length_cons]
        change MatchgateCore.MatchgateOp.mgFSWAP j hj ::
            MatchgateCore.parseMatchgateFuel f
              ((MatchgateCore.opGates (.mgFSWAP j hj) ++ (MatchgateCore.opsGates tl ++ rest)).drop 6) =
          MatchgateCore.MatchgateOp.mgFSWAP j hj :: (tl ++ MatchgateCore.parseMatchgateFuel (f + 1 - (tl.length + 1)) rest)
        rw [hdrop, ih f hf, hsub]
      | mgHouse4 j hj =>
        have hlen := MatchgateCore.house4Gates_length j hj
        have hdrop : (MatchgateCore.house4Gates j hj ++ (MatchgateCore.opsGates tl ++ rest)).drop 115 =
            MatchgateCore.opsGates tl ++ rest := by
          rw [← hlen]; exact List.drop_left
        have hfirst : ∃ r, MatchgateCore.house4Gates j hj =
            .cnot j ⟨j.val + 1, by omega⟩ (MatchgateCore.house4Wires_inj j hj ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) ::
            .cnot ⟨j.val + 2, by omega⟩ ⟨j.val + 3, by omega⟩ (MatchgateCore.house4Wires_inj j hj ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide)) :: r := by
          refine ⟨(MatchgateCore.pAllGates5.drop 2 ++ MatchgateCore.ch02Gates5 ++ MatchgateCore.sGates5 ++
            MatchgateCore.ch02Gates5 ++ MatchgateCore.pAllGates5.reverse).map
            (MatchgateCore.liftGate5 (MatchgateCore.house4Wires j hj) (MatchgateCore.house4Wires_inj j hj)), ?_⟩
          rfl
        rcases hfirst with ⟨r, hr⟩
        have hne : ¬ ((⟨j.val + 2, by omega⟩ : Fin m).val = j.val + 1) := by dsimp; omega
        have hstep : MatchgateCore.parseMatchgateFuel (f + 1)
              (MatchgateCore.house4Gates j hj ++ (MatchgateCore.opsGates tl ++ rest)) =
            .mgHouse4 j hj :: MatchgateCore.parseMatchgateFuel f
              ((MatchgateCore.house4Gates j hj ++ (MatchgateCore.opsGates tl ++ rest)).drop 115) := by
          conv => lhs; rw [hr]
          simp only [List.cons_append, MatchgateCore.parseMatchgateFuel, hne, hj, and_self, ↓reduceIte, ↓reduceDIte]
          rw [← List.cons_append, ← List.cons_append, ← hr]
        simp only [MatchgateCore.opsGates, MatchgateCore.opGates, List.length_cons]
        simp only [List.append_assoc] at *
        rw [hstep, hdrop, ih f hf, hsub]
        simp



private theorem opsGates_append' {m : Nat} (l1 l2 : List (MatchgateCore.MatchgateOp m)) :
    MatchgateCore.opsGates (l1 ++ l2) = MatchgateCore.opsGates l1 ++ MatchgateCore.opsGates l2 := by
  induction l1 with
  | nil => rfl
  | cons op r ih => simp [MatchgateCore.opsGates, ih, List.append_assoc]

/-- If a canonical prefix is followed by a tail and the whole list is a parser fixed point,
    then the tail is the expansion of parsing the tail with the remaining fuel. -/
private theorem suffix_eq_of_roundtrip {m : Nat} (ops : List (MatchgateCore.MatchgateOp m))
    (rest : List (QGate m))
    (h : MatchgateCore.opsGates
          (MatchgateCore.parseMatchgate (MatchgateCore.opsGates ops ++ rest)) =
        MatchgateCore.opsGates ops ++ rest) :
    ∃ fuel, rest = MatchgateCore.opsGates (MatchgateCore.parseMatchgateFuel fuel rest) := by
  unfold MatchgateCore.parseMatchgate at h
  have hlen : ops.length ≤ (MatchgateCore.opsGates ops ++ rest).length := by
    have := MatchgateCore.opsGates_length_ge ops
    simp only [List.length_append]
    omega
  rw [parseMatchgateFuel_opsGates_append ops rest _ hlen, opsGates_append'] at h
  exact ⟨_, (List.append_cancel_left h).symm⟩


/-- A list whose head is `cnot a b`, `cnot c d` with `c ≠ a + 1`, and which is the expansion of
    its own fuel-parse, begins with the 115-gate `mgHouse4 a` block. -/
private theorem take_house4_of_fuel_roundtrip {m : Nat} (fuel : Nat) (gs : List (QGate m))
    (a b c d : Fin m) (hab : a ≠ b) (hcd : c ≠ d) (rest : List (QGate m))
    (hhead : gs = .cnot a b hab :: .cnot c d hcd :: rest)
    (hne : c.val ≠ a.val + 1)
    (hfix : gs = MatchgateCore.opsGates (MatchgateCore.parseMatchgateFuel fuel gs)) :
    ∃ hj : 0 < a.val ∧ a.val + 3 < m, gs.take 115 = MatchgateCore.house4Gates a hj := by
  cases fuel with
  | zero =>
    exfalso
    simp only [MatchgateCore.parseMatchgateFuel, MatchgateCore.opsGates] at hfix
    rw [hhead] at hfix
    cases hfix
  | succ f =>
    subst hhead
    simp only [MatchgateCore.parseMatchgateFuel, hne, ↓reduceIte] at hfix
    split at hfix
    · rename_i hj
      refine ⟨hj, ?_⟩
      simp only [MatchgateCore.opsGates, MatchgateCore.opGates] at hfix
      rw [hfix, List.take_left' (MatchgateCore.house4Gates_length a hj)]
    · simp [MatchgateCore.opsGates] at hfix


private def pre6 : List (QGate 7) := MatchgateCore.opsGates (mgFswapUp 6)
private def suf6 : List (QGate 7) := (mgNormGatesP 6 (by omega)).drop pre6.length
private def jH6 : Fin 7 := ⟨2, by omega⟩
private theorem hjH6 : 0 < jH6.val ∧ jH6.val + 3 < 7 := ⟨by decide, by decide⟩

private theorem split6 : mgNormGatesP 6 (by omega) = pre6 ++ suf6 := by
  unfold suf6 pre6
  simp only [mgNormGatesP, List.append_assoc]
  rw [List.drop_left]

private theorem win : qgateListBEq (suf6.take 115) (MatchgateCore.house4Gates jH6 hjH6) = false := by decide

private theorem suf6_head : ∃ rest, suf6 =
    .cnot ⟨2, by omega⟩ ⟨3, by omega⟩ (by decide) :: .cnot ⟨4, by omega⟩ ⟨5, by omega⟩ (by decide) :: rest := by
  have h2 : qgateListBEq (suf6.take 2)
      [.cnot ⟨2, by omega⟩ ⟨3, by omega⟩ (by decide), .cnot ⟨4, by omega⟩ ⟨5, by omega⟩ (by decide)] = true := by
    decide
  have h2' := (qgateListBEq_eq_true_iff _ _).mp h2
  refine ⟨suf6.drop 2, ?_⟩
  calc suf6 = suf6.take 2 ++ suf6.drop 2 := (List.take_append_drop 2 suf6).symm
    _ = _ := by rw [h2']; rfl


private theorem norm6_eq : normalizeConeTableau (matchgateSepWitness 6) =
    { ancillas := 1, gates := mgNormGatesP 6 (by omega), output := ⟨1, by omega⟩ } := by
  rw [matchgateSepWitness_norm_eq 6 (by omega)]
  rfl

/-- **Normalized Matchgate separation witness is not a syntactic Matchgate family.**
    Normalization shrinks the canonical 115-gate `mgHouse4` block to 93 gates while keeping
    Toffolis, so the normalized gate list at `n = 6` is not the expansion of any `MatchgateOp`
    sequence: the parser, after the canonical `mgFswapUp` prefix, must read an `mgHouse4 2`,
    whose 115-gate block disagrees with the normalized 115-gate window. -/
theorem matchgateSepWitness_norm_not_isMatchgateFamily :
    ¬ MatchgateUniform.IsMatchgateFamily
      (fun n => normalizeConeTableau (matchgateSepWitness n)) := by
  intro h
  have h6 : MatchgateCore.IsMatchgateCircuit (normalizeConeTableau (matchgateSepWitness 6)) := h 6
  rw [norm6_eq] at h6
  obtain ⟨ops, hgates, _⟩ := h6
  have hg : mgNormGatesP 6 (by omega) = MatchgateCore.opsGates ops := hgates
  have hrt : MatchgateCore.opsGates (MatchgateCore.parseMatchgate (mgNormGatesP 6 (by omega))) =
      mgNormGatesP 6 (by omega) := by
    rw [hg, MatchgateCore.parseMatchgate_opsGates, ← hg]
  rw [split6] at hrt
  obtain ⟨fuel, hfuel⟩ := suffix_eq_of_roundtrip (mgFswapUp 6) suf6 hrt
  obtain ⟨rest, hhead⟩ := suf6_head
  obtain ⟨hj, htake⟩ := take_house4_of_fuel_roundtrip fuel suf6 ⟨2, by omega⟩ ⟨3, by omega⟩
    ⟨4, by omega⟩ ⟨5, by omega⟩ (by decide) (by decide) rest hhead (by decide) hfuel
  have hjEq : MatchgateCore.house4Gates (⟨2, by omega⟩ : Fin 7) hj = MatchgateCore.house4Gates jH6 hjH6 := rfl
  rw [hjEq] at htake
  have hwin := win
  rw [htake, (qgateListBEq_eq_true_iff _ _).mpr rfl] at hwin
  exact Bool.noConfusion hwin

end NormalizedMatchgateNotFamily

end PillarDSL
end PvsBQP
