import FullSeparationMatrix

/-!
# Seven-Pillar Benchmark Suite: Machine-Checked Seed Tags (3 Group A Witnesses)

This standalone module formalizes proof-carrying benchmark tags and verdict records
for three Group A (non-trivial-language) seed families from `FullSeparationMatrix`:

1. `cutwidthSepWitness`   (Pillar 2: `LogCutwidth`, Tier T1, decides `ParityLang`)
2. `treewidthSepWitness`  (Pillar 7: `LogTreewidth`, Tier T1, decides `ZeroParityLang`)
3. `excitationSepWitness` (Pillar 6: `IsExcitationFamily`, Tier T3, decides `ExcLang`)

## Scope and Honesty

- Every `.holds` and `.fails` tag carries a machine-checked Lean 4 proof term wired directly
  to existing theorems in `FullSeparationMatrix` (zero `sorry`, zero `admit`, zero `native_decide`,
  default 200,000 heartbeats, axioms restricted to `{propext, Classical.choice, Quot.sound}`).
- Tags without an existing repo theorem (specifically semantic-layer negations for Pillars 3, 4, 6
  on these three families) are explicitly left `.undetermined`, never stubbed with `sorry`.
- `P_eq_BQP_uniform` remains honestly open.
-/

namespace PvsBQP
namespace BenchmarkSuite

open PvsBQP.StabRankCore PvsBQP.StabRankUniform
open PvsBQP.CutwidthCore PvsBQP.CutwidthUniform
open PvsBQP.MatchgateUniform PvsBQP.SymSubspaceUniform
open PvsBQP.HeisenbergCore PvsBQP.HeisenbergUniform
open PvsBQP.ExcitationUniform
open PvsBQP.TreewidthCore PvsBQP.TreewidthUniform
open PvsBQP.TableauToffoliCore
open PvsBQP.UnifiedFrontier
open PvsBQP.FullSeparationMatrix
open PvsBQP.NonTrivialWitnesses

/-! ## 1. Proof-Carrying Tagging Schema & Verdict Records -/

/-- Proof-carrying tag for a pillar predicate `P`, with an optional semantic relaxation `SemP`.
    Constructing `.holds` or `.fails` requires a machine-checked proof term; `.undetermined`
    carries no claim and is never upgraded by finite-size measurements. -/
inductive PillarTag (P : Prop) (SemP : Prop := False) : Type where
  | holds (cert : P)
  | fails (cert : ¬ P)
  | semanticOnly (semCert : SemP)
  | undetermined

/-- Proof-carrying optional certificate for a proposition `P : Prop`. -/
inductive CertOption (P : Prop) : Type where
  | certified (cert : P)
  | uncertified

/-- Complete seven-pillar syntactic tag profile for a single view of a `QuantumFamily`. -/
structure SevenPillarTags (f : QuantumFamily) : Type where
  stabRank    : PillarTag (LogStabSplit f)
  cutwidth    : PillarTag (LogCutwidth f)
  matchgate   : PillarTag (IsMatchgateFamily f)
  symSubspace : PillarTag (IsSymSubspaceFamily f)
  heisenberg  : PillarTag (LogHeisenbergSplit f)
  excitation  : PillarTag (IsExcitationFamily f)
  treewidth   : PillarTag (LogTreewidth f)

/-- Extract `InAnySevenPillar f` whenever at least one pillar tag is `.holds`. -/
def SevenPillarTags.inAnySevenPillar? {f : QuantumFamily} (t : SevenPillarTags f) :
    CertOption (InAnySevenPillar f) :=
  match t.stabRank with
  | .holds h => .certified (Or.inl h)
  | _ =>
  match t.cutwidth with
  | .holds h => .certified (Or.inr (Or.inl h))
  | _ =>
  match t.matchgate with
  | .holds h => .certified (Or.inr (Or.inr (Or.inl h)))
  | _ =>
  match t.symSubspace with
  | .holds h => .certified (Or.inr (Or.inr (Or.inr (Or.inl h))))
  | _ =>
  match t.heisenberg with
  | .holds h => .certified (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  | _ =>
  match t.excitation with
  | .holds h => .certified (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  | _ =>
  match t.treewidth with
  | .holds h => .certified (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
  | _ => .uncertified

/-- Transport a `SevenPillarTags` record across a pointwise fixed-point equation
    `∀ n, normalizeConeTableau (f n) = f n`. -/
def SevenPillarTags.ofFixedPoint {f : QuantumFamily}
    (hfix : ∀ n, normalizeConeTableau (f n) = f n)
    (t : SevenPillarTags f) :
    SevenPillarTags (fun n => normalizeConeTableau (f n)) := by
  have heq : (fun n => normalizeConeTableau (f n)) = f := funext hfix
  rw [heq]
  exact t

/-- Exhibited logarithmic threshold constants `(a, b)` for a quantitative pillar metric. -/
structure QuantBound (metric : {n : Nat} → QuantumCircuit n → Nat) (f : QuantumFamily) : Type where
  a : Nat
  b : Nat
  bound : ∀ n, metric (f n) ≤ a * Nat.log2 n + b

/-- Certified complexity-theoretic hypotheses required for a `UniformP L` conclusion. -/
structure UniformPHypotheses (f : QuantumFamily) (L : Language) : Type where
  nonTrivial : NonTrivialLang L
  pUniform   : PUniformQuantum f
  ancPoly    : PolyBounded (fun n => (f n).ancillas)
  gatesPoly  : PolyBounded (fun n => (f n).gates.length)
  decides    : DecidesQuantum f L

/-- Machine-checked benchmark verdict for a family `f` deciding language `L`. -/
structure BenchmarkVerdict (f : QuantumFamily) (L : Language) : Type where
  entryName     : String
  rawTags       : SevenPillarTags f
  normTags      : SevenPillarTags (fun n => normalizeConeTableau (f n))
  hypotheses    : UniformPHypotheses f L
  uniformP_raw  : CertOption (UniformP L)
  uniformP_norm : CertOption (UniformP L)

/-! ## 2. Seed 1: `cutwidthSepWitness` (Pillar 2: Cutwidth, Tier T1, `ParityLang`)

Chosen because:
- All 14 syntactic tags (7 raw + 7 normalized) are proved in `FullSeparationMatrix`.
- It is an exact fixed point of `normalizeConeTableau` (`cutwidthSepWitness_norm_eq`).
- It exercises the unique proved pillar inclusion (`LogCutwidth → LogTreewidth`), so both
  `cutwidth` and `treewidth` hold while the remaining five pillars fail.
- Semantic-layer negations (`¬ SemMatchgateFamily`, `¬ SemSymSubspaceFamily`,
  `¬ SemExcitationFamily`) are not proved in `SemanticPredicates` for this family and
  therefore remain `undetermined` in the semantic layer.
-/

def cutwidthSepWitness_cutwidthBound :
    QuantBound (fun c => cutwidth c) cutwidthSepWitness where
  a := 0
  b := 3
  bound := fun n => by
    simpa using cutwidthSepWitness_cutwidth_le n

def cutwidthSepWitness_treewidthBound :
    QuantBound (fun c => treewidth c) cutwidthSepWitness where
  a := 0
  b := 3
  bound := fun n => by
    have h1 := treewidth_le_cutwidth (cutwidthSepWitness n)
    have h2 := cutwidthSepWitness_cutwidth_le n
    simpa using Nat.le_trans h1 h2

def cutwidthSepWitness_rawTags : SevenPillarTags cutwidthSepWitness where
  stabRank    := .fails cutwidthSepWitness_not_logStabSplit
  cutwidth    := .holds cutwidthSepWitness_logCutwidth
  matchgate   := .fails cutwidthSepWitness_not_isMatchgateFamily
  symSubspace := .fails cutwidthSepWitness_not_isSymSubspaceFamily
  heisenberg  := .fails cutwidthSepWitness_not_logHeisenbergSplit
  excitation  := .fails cutwidthSepWitness_not_isExcitationFamily
  treewidth   := .holds cutwidthSepWitness_logTreewidth

def cutwidthSepWitness_normTags :
    SevenPillarTags (fun n => normalizeConeTableau (cutwidthSepWitness n)) :=
  SevenPillarTags.ofFixedPoint cutwidthSepWitness_norm_eq cutwidthSepWitness_rawTags

def cutwidthSepWitness_hypotheses : UniformPHypotheses cutwidthSepWitness ParityLang where
  nonTrivial := parityLang_nonTrivial
  pUniform   := cutwidthSepWitness_pUniform
  ancPoly    := cutwidthSepWitness_polySize.1
  gatesPoly  := cutwidthSepWitness_polySize.2
  decides    := cutwidthSepWitness_decides

def cutwidthSepWitness_verdict : BenchmarkVerdict cutwidthSepWitness ParityLang where
  entryName     := "cutwidth-sep-witness"
  rawTags       := cutwidthSepWitness_rawTags
  normTags      := cutwidthSepWitness_normTags
  hypotheses    := cutwidthSepWitness_hypotheses
  uniformP_raw  := .certified (sevenPillar_in_uniformP
    cutwidthSepWitness_pUniform
    cutwidthSepWitness_polySize.1
    cutwidthSepWitness_polySize.2
    cutwidthSepWitness_decides
    (Or.inr (Or.inl cutwidthSepWitness_logCutwidth)))
  uniformP_norm := .certified (normalizeConeTableau_sevenPillar_in_uniformP
    cutwidthSepWitness_pUniform
    cutwidthSepWitness_polySize.1
    cutwidthSepWitness_polySize.2
    cutwidthSepWitness_decides
    (by
      have heq : (fun n => normalizeConeTableau (cutwidthSepWitness n)) = cutwidthSepWitness :=
        funext cutwidthSepWitness_norm_eq
      rw [heq]
      exact Or.inr (Or.inl cutwidthSepWitness_logCutwidth)))

/-! ## 3. Seed 2: `treewidthSepWitness` (Pillar 7: Treewidth, Tier T1, `ZeroParityLang`)

Chosen because:
- All 14 syntactic tags (7 raw + 7 normalized) are proved in `FullSeparationMatrix`.
- It is an exact fixed point of `normalizeConeTableau` (`treewidthSepWitness_norm_eq`).
- It strictly separates `LogTreewidth` (`treewidth ≤ 4`) from `LogCutwidth` (`cutwidth ≥ n`)
  on the non-trivial language `ZeroParityLang`, complementing Seed 1.
- Semantic-layer negations (`¬ SemMatchgateFamily`, `¬ SemSymSubspaceFamily`,
  `¬ SemExcitationFamily`) are not proved in `SemanticPredicates` for this family
  (unlike `NonTrivialWitnesses.parityTreewidthSextupleWitness`) and remain `undetermined`.
-/

def treewidthSepWitness_treewidthBound :
    QuantBound (fun c => treewidth c) treewidthSepWitness where
  a := 0
  b := 4
  bound := fun n => by
    simpa using treewidthSepWitness_treewidth_le n

def treewidthSepWitness_rawTags : SevenPillarTags treewidthSepWitness where
  stabRank    := .fails treewidthSepWitness_not_logStabSplit
  cutwidth    := .fails treewidthSepWitness_not_logCutwidth
  matchgate   := .fails treewidthSepWitness_not_isMatchgateFamily
  symSubspace := .fails treewidthSepWitness_not_isSymSubspaceFamily
  heisenberg  := .fails treewidthSepWitness_not_logHeisenbergSplit
  excitation  := .fails treewidthSepWitness_not_isExcitationFamily
  treewidth   := .holds treewidthSepWitness_logTreewidth

def treewidthSepWitness_normTags :
    SevenPillarTags (fun n => normalizeConeTableau (treewidthSepWitness n)) :=
  SevenPillarTags.ofFixedPoint treewidthSepWitness_norm_eq treewidthSepWitness_rawTags

def treewidthSepWitness_hypotheses : UniformPHypotheses treewidthSepWitness ZeroParityLang where
  nonTrivial := zeroParityLang_nonTrivial
  pUniform   := treewidthSepWitness_pUniform
  ancPoly    := treewidthSepWitness_polySize.1
  gatesPoly  := treewidthSepWitness_polySize.2
  decides    := treewidthSepWitness_decides

def treewidthSepWitness_verdict : BenchmarkVerdict treewidthSepWitness ZeroParityLang where
  entryName     := "treewidth-sep-witness"
  rawTags       := treewidthSepWitness_rawTags
  normTags      := treewidthSepWitness_normTags
  hypotheses    := treewidthSepWitness_hypotheses
  uniformP_raw  := .certified (sevenPillar_in_uniformP
    treewidthSepWitness_pUniform
    treewidthSepWitness_polySize.1
    treewidthSepWitness_polySize.2
    treewidthSepWitness_decides
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr treewidthSepWitness_logTreewidth)))))))
  uniformP_norm := .certified (normalizeConeTableau_sevenPillar_in_uniformP
    treewidthSepWitness_pUniform
    treewidthSepWitness_polySize.1
    treewidthSepWitness_polySize.2
    treewidthSepWitness_decides
    (by
      have heq : (fun n => normalizeConeTableau (treewidthSepWitness n)) = treewidthSepWitness :=
        funext treewidthSepWitness_norm_eq
      rw [heq]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr treewidthSepWitness_logTreewidth)))))))

/-! ## 4. Seed 3: `excitationSepWitness` (Pillar 6: Excitation, Tier T3, `ExcLang`)

Chosen because:
- All 14 syntactic tags (7 raw + 7 normalized) are proved in `FullSeparationMatrix`.
- It is an exact fixed point of `normalizeConeTableau` for all `n`
  (`excitationSepWitness_norm_eq_all`).
- It represents the canonical-parser structural regime (Tier T3), complementing the two
  quantitative T1 seeds above, and decides a third distinct non-trivial language (`ExcLang`).
- Semantic-layer status: `SemExcitationFamily excitationSepWitness` follows from
  `SemanticPredicates.semExcitationFamily_of_isExcitationFamily`; semantic-layer negations
  `¬ SemMatchgateFamily` and `¬ SemSymSubspaceFamily` are not proved in `SemanticPredicates`
  and remain `undetermined`.
-/

def excitationSepWitness_rawTags : SevenPillarTags excitationSepWitness where
  stabRank    := .fails excitationSepWitness_not_logStabSplit
  cutwidth    := .fails excitationSepWitness_not_logCutwidth
  matchgate   := .fails excitationSepWitness_not_isMatchgateFamily
  symSubspace := .fails excitationSepWitness_not_isSymSubspaceFamily
  heisenberg  := .fails excitationSepWitness_not_logHeisenbergSplit
  excitation  := .holds excitationSepWitness_isExcitationFamily
  treewidth   := .fails excitationSepWitness_not_logTreewidth

def excitationSepWitness_normTags :
    SevenPillarTags (fun n => normalizeConeTableau (excitationSepWitness n)) :=
  SevenPillarTags.ofFixedPoint excitationSepWitness_norm_eq_all excitationSepWitness_rawTags

def excitationSepWitness_hypotheses : UniformPHypotheses excitationSepWitness ExcLang where
  nonTrivial := excLang_nonTrivial
  pUniform   := excitationSepWitness_pUniform
  ancPoly    := excitationSepWitness_ancillas_poly
  gatesPoly  := excitationSepWitness_gates_poly
  decides    := excitationSepWitness_decides

def excitationSepWitness_verdict : BenchmarkVerdict excitationSepWitness ExcLang where
  entryName     := "excitation-sep-witness"
  rawTags       := excitationSepWitness_rawTags
  normTags      := excitationSepWitness_normTags
  hypotheses    := excitationSepWitness_hypotheses
  uniformP_raw  := .certified (sevenPillar_in_uniformP
    excitationSepWitness_pUniform
    excitationSepWitness_ancillas_poly
    excitationSepWitness_gates_poly
    excitationSepWitness_decides
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl excitationSepWitness_isExcitationFamily)))))))
  uniformP_norm := .certified (normalizeConeTableau_sevenPillar_in_uniformP
    excitationSepWitness_pUniform
    excitationSepWitness_ancillas_poly
    excitationSepWitness_gates_poly
    excitationSepWitness_decides
    (by
      have heq : (fun n => normalizeConeTableau (excitationSepWitness n)) = excitationSepWitness :=
        funext excitationSepWitness_norm_eq_all
      rw [heq]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl excitationSepWitness_isExcitationFamily)))))))

/-! ## 5. Combined Capstone Theorem for the Three Seed Verdicts -/

/-- All three Group A seed verdicts carry certified `UniformP` conclusions on their respective
    non-trivial languages (`ParityLang`, `ZeroParityLang`, `ExcLang`). -/
theorem three_seed_verdicts_uniformP :
    UniformP ParityLang ∧ UniformP ZeroParityLang ∧ UniformP ExcLang :=
  ⟨sevenPillar_in_uniformP
      cutwidthSepWitness_pUniform
      cutwidthSepWitness_polySize.1
      cutwidthSepWitness_polySize.2
      cutwidthSepWitness_decides
      (Or.inr (Or.inl cutwidthSepWitness_logCutwidth)),
   sevenPillar_in_uniformP
      treewidthSepWitness_pUniform
      treewidthSepWitness_polySize.1
      treewidthSepWitness_polySize.2
      treewidthSepWitness_decides
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr treewidthSepWitness_logTreewidth)))))),
   sevenPillar_in_uniformP
      excitationSepWitness_pUniform
      excitationSepWitness_ancillas_poly
      excitationSepWitness_gates_poly
      excitationSepWitness_decides
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl excitationSepWitness_isExcitationFamily))))))⟩

end BenchmarkSuite
end PvsBQP
