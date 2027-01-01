import BenchmarkSuite.CliffordCDP
import BenchmarkSuite.CutwidthCDP
import BenchmarkSuite.ExcitationCDP
import BenchmarkSuite.HeisenbergCDP
import BenchmarkSuite.MatchgateCDP
import BenchmarkSuite.StabRankCDP
import BenchmarkSuite.SymSubspaceCDP
import BenchmarkSuite.TreewidthCDP
import FrontCDPS

/-!
# MainPillarCDPS: Wiring the Falsifier CDPS Layer to `main`'s 8 `PillarDSL` Checkers

This file bridges all 8 root `BenchmarkSuite.*CDP` checkers on `main` (namespace
`PvsBQP.PillarDSL`) into the `falsifier-dsl-v2` χ-bit `CDPS` interface over `GenFam`,
forms the 8-pillar union `mainPillarCDPS`, and builds `wiredFrontCDPS k w` (the full
front-line / ladder stack with `maxCDPS`'s pillar layer replaced by `mainPillarCDPS`).

## Bridge Architecture (Honest, Computable, Zero-Promise)

`main`'s `BenchmarkSuite.*CDP` checkers operate on proof-carrying envelope types
(`CliffordEnvelopeFamily`, `CutwidthEnvelope`, `ExcitationEnvelopeFamily`,
`HeisenbergEnvelope`, `MatchgateEnvelopeFamily`, `StabSplitEnvelopeFamily`,
`SymSubspaceEnvelopeFamily`, `TreewidthEnvelope`) over `QuantumFamily`.
`falsifier-dsl-v2`'s `CDPS` operates over the finite typed AST `GenFam`.

For each of the 8 pillars we construct a computable option-valued envelope bridge
`to<Pillar>Envelope : GenFam → Option <MainEnvelope>` with `E.f = d.eval` definitionally
(so the induced languages agree by `rfl`). Each `decideMain<Pillar> d` calls `main`'s actual
`PillarDSL.<pillar>CDP E` checker when `to<Pillar>Envelope d = some E`, and `false` when
`none`. On acceptance, `PillarDSL.<pillar>CDP_iff` extracts the exact root predicate, which
feeds:
1. `main`'s `PillarDSL.<pillar>CDP_accept_in_uniformP` (or `cliffordEnvelope_in_uniformP`
   for Clifford) whenever an external `DecidesQuantum d.eval L` is supplied; and
2. the exact zero-promise classical compiler for `d.inducedLang` (`compileClifford`,
   `compileCutwidth`, `compileExcitation`, `compileHeisenberg`, `compileMatchgate23`,
   `compileStabSplit23`, `compileSymSubspace`, `compileTreewidth`), discharging `CDPS.sound`
   and `CDPS.bothWays` with **no** `IsBoundedError` or `DecidesQuantum` promise.

## Exact Subsumption Accounting (Proved)

* The 4 duplicate pillar deciders (`cutwidthCDPS`, `symSubspaceCDPS`, `matchgateCDPS`,
  `stabRankCDPS`) are pointwise identical to their `main`-wired counterparts
  (`mainCutwidthCDPS`, `mainSymSubspaceCDPS`, `mainMatchgateCDPS`, `mainStabRankCDPS`).
* `mainPillarCDPS` **strictly extends** `fullPillarCDPS`, witnessed by both
  `cliffordAllHDemo` (pure Clifford) and `excitationDemo` (bounded-excitation `.excSeq`).
* Honest catch on `wiredMaxCDPS` and `wiredFrontCDPS k w`: on `GenFam`, all 4 newly
  bridged main pillars are subsumed by `widenedCDPS ∪ fullPillarCDPS`:
  - `mainCliffordCDPS` ⊆ `constToffoliCDPS` (zero Toffolis is a constant bound of 0),
  - `mainHeisenbergCDPS` = `constToffoliCDPS` (via `heisenbergActiveSplits_le_toffoliCount`;
    on general `QuantumFamily`, `LogHeisenbergSplit` is strictly broader via commuting
    Toffolis outside the output lightcone),
  - `mainTreewidthCDPS` = `cutwidthCDPS` (via `treewidth_le_cutwidth`; on general
    `QuantumFamily`, `LogTreewidth` is strictly broader than 1D `LogCutwidth`),
  - `mainExcitationCDPS` ⊆ `constHadamardCDPS` (because `.excSeq` in `GenFam` is a finite
    unlooped sequence, so its Hadamard count is constant).
  Hence `wiredMaxCDPS` decides identically to `maxCDPS`, and `wiredFrontCDPS k w` decides
  identically to `frontCDPS k w`.

## Honest Boundary

A `false` verdict from any pillar checker or from `wiredFrontCDPS k w` means only
`¬ <fragment predicate>`, never `¬ UniformP`. `wiredFrontCDPS_escape` proves that for
every `(k, w)`, `escapeFam (k + 1)` escapes `wiredFrontCDPS k w` while its induced
language is in `UniformP`, and `semanticMaxCDPS_closes_wiredFrontCDPS_escape` closes that
escape noncomputably. `P` vs `BQP` remains open.
-/

namespace PvsBQP
namespace FalsifierDSL

open PvsBQP
open PvsBQP.PillarDSL

/-! ## 1. Zero-Promise Exact-Compiler Bridges for the 4 Newly Wired Pillars -/

/-- Zero-promise soundness for `IsCliffordFamily` on `GenFam.inducedLang`, using
    `CliffordUniform.compileClifford` and `CliffordUniformCore.heisenbergAccept_iff`. -/
theorem clifford_inducedLang_in_uniformP_of_pred (d : GenFam)
    (h : PillarDSL.IsCliffordFamily d.eval) :
    UniformP d.inducedLang := by
  have hU := GenFam.eval_pUniform d
  have hAnc := GenFam.eval_ancillas_poly d
  have hGates := GenFam.eval_gates_poly d
  have hSize := CliffordUniform.compileClifford_size_poly d.eval hAnc hGates
  refine ⟨fun n => CliffordUniform.compileClifford (d.eval n),
    CliffordUniform.compileClifford_pUniform d.eval hU hAnc,
    hSize.1, hSize.2, ?_⟩
  intro x
  change d.inducedLang x ↔
    evalClassical (CliffordUniform.compileClifford (d.eval x.length)) (Bits.ofList x) = true
  rw [CliffordUniform.compileClifford_correct (d.eval x.length) (Bits.ofList x)]
  exact (CliffordUniform.heisenbergAccept_iff (d.eval x.length) (Bits.ofList x) (h x.length)).symm

/-- Zero-promise soundness for `IsExcitationFamily` on `GenFam.inducedLang`, using
    `ExcitationUniform.compileExcitation` and `ExcitationCore.excitationSimAccept_iff_accepts`. -/
theorem excitation_inducedLang_in_uniformP_of_pred (d : GenFam)
    (h : ExcitationUniform.IsExcitationFamily d.eval) :
    UniformP d.inducedLang := by
  have hU := GenFam.eval_pUniform d
  have hAnc := GenFam.eval_ancillas_poly d
  have hGates := GenFam.eval_gates_poly d
  have hSize := ExcitationUniform.compileExcitation_size_poly d.eval hAnc hGates
  refine ⟨fun n => ExcitationUniform.compileExcitation (d.eval n),
    ExcitationUniform.compileExcitation_pUniform d.eval hU hAnc hGates,
    hSize.1, hSize.2, ?_⟩
  intro x
  change d.inducedLang x ↔
    evalClassical (ExcitationUniform.compileExcitation (d.eval x.length)) (Bits.ofList x) = true
  rw [ExcitationUniform.compileExcitation_correct (d.eval x.length) (Bits.ofList x)]
  exact (ExcitationCore.excitationSimAccept_iff_accepts (d.eval x.length) (Bits.ofList x)
    (h x.length)).symm

/-- Zero-promise soundness for `LogHeisenbergSplit` on `GenFam.inducedLang`, using
    `HeisenbergUniform.compileHeisenberg` and `HeisenbergUniform.compileHeisenberg_correct`. -/
theorem heisenberg_inducedLang_in_uniformP_of_pred (d : GenFam)
    (h : HeisenbergUniform.LogHeisenbergSplit d.eval) :
    UniformP d.inducedLang := by
  have hU := GenFam.eval_pUniform d
  have hAnc := GenFam.eval_ancillas_poly d
  have hGates := GenFam.eval_gates_poly d
  have hSize := HeisenbergUniform.compileHeisenberg_size_poly d.eval hAnc hGates h
  refine ⟨fun n => HeisenbergUniform.compileHeisenberg (d.eval n),
    HeisenbergUniform.compileHeisenberg_pUniform d.eval hU hAnc hGates h,
    hSize.1, hSize.2, ?_⟩
  intro x
  change d.inducedLang x ↔
    evalClassical (HeisenbergUniform.compileHeisenberg (d.eval x.length)) (Bits.ofList x) = true
  exact (HeisenbergUniform.compileHeisenberg_correct (d.eval x.length) (Bits.ofList x)).symm

/-- Zero-promise soundness for `LogTreewidth` on `GenFam.inducedLang`, using
    `TreewidthUniform.compileTreewidth` and `TreewidthCore.treewidthSimAccept_iff_accepts`. -/
theorem treewidth_inducedLang_in_uniformP_of_pred (d : GenFam)
    (h : TreewidthUniform.LogTreewidth d.eval) :
    UniformP d.inducedLang := by
  have hU := GenFam.eval_pUniform d
  have hAnc := GenFam.eval_ancillas_poly d
  have hGates := GenFam.eval_gates_poly d
  have hSize := TreewidthUniform.compileTreewidth_size_poly d.eval hAnc hGates h
  refine ⟨fun n => TreewidthUniform.compileTreewidth (d.eval n),
    TreewidthUniform.compileTreewidth_pUniform d.eval hU hAnc hGates h,
    hSize.1, hSize.2, ?_⟩
  intro x
  change d.inducedLang x ↔
    evalClassical (TreewidthUniform.compileTreewidth (d.eval x.length)) (Bits.ofList x) = true
  rw [TreewidthUniform.compileTreewidth_correct (d.eval x.length) (Bits.ofList x)]
  exact (TreewidthCore.treewidthSimAccept_iff_accepts (d.eval x.length) (Bits.ofList x)).symm

/-! ## 2. Pillar 1: Clifford (`BenchmarkSuite.CliffordCDP`) -/

/-- Syntactic pure-Clifford (Toffoli-free) checker on `GenFam`, reusing `WidenedCDP`'s
    block summary `b.summ.noT`. -/
def isCliffordGenFam (d : GenFam) : Bool :=
  d.blocks.all (fun b => b.summ.noT)

private theorem toffoliCount_flatMap_blocks_zero {m : Nat} (n : Nat) (bs : List GenBlock)
    (h : bs.all (fun b => b.summ.noT) = true) :
    toffoliCount (bs.flatMap (GenBlock.emit (m := m) n)) = 0 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [List.flatMap_cons, toffoliCount_append_local, block_noT (m := m) n b h.1, ih h.2]

theorem isCliffordGenFam_sound (d : GenFam) (h : isCliffordGenFam d = true) :
    PillarDSL.IsCliffordFamily d.eval :=
  fun n => toffoliCount_flatMap_blocks_zero (m := n + d.actualAncillas n) n d.blocks h

/-- Computable bridge from `GenFam` to `main`'s `CliffordEnvelopeFamily`. -/
def toCliffordEnvelope (d : GenFam) : Option PillarDSL.CliffordEnvelopeFamily :=
  if h : isCliffordGenFam d = true then
    some
      { f := d.eval
        N0 := 0
        profile := .allZeroTail (fun n _ => isCliffordGenFam_sound d h n) }
  else none

theorem toCliffordEnvelope_f {d : GenFam} {E : PillarDSL.CliffordEnvelopeFamily}
    (h : toCliffordEnvelope d = some E) : E.f = d.eval := by
  unfold toCliffordEnvelope at h
  split at h
  · cases h; rfl
  · cases h

/-- Decision procedure wired directly to `PillarDSL.cliffordCDP`. -/
def decideMainClifford (d : GenFam) : Bool :=
  match toCliffordEnvelope d with
  | some E => PillarDSL.cliffordCDP E
  | none => false

theorem decideMainClifford_eq (d : GenFam) :
    decideMainClifford d = isCliffordGenFam d := by
  unfold decideMainClifford toCliffordEnvelope
  by_cases h : isCliffordGenFam d = true
  · simp only [h, ↓reduceDIte]
    exact (PillarDSL.cliffordCDP_iff _).mpr (isCliffordGenFam_sound d h)
  · have hf : isCliffordGenFam d = false := Bool.eq_false_iff.mpr h
    simp [hf]

theorem decideMainClifford_sound_pred (d : GenFam) (h : decideMainClifford d = true) :
    PillarDSL.IsCliffordFamily d.eval := by
  unfold decideMainClifford at h
  cases hE : toCliffordEnvelope d with
  | none => simp [hE] at h
  | some E =>
    simp only [hE] at h
    have hf := toCliffordEnvelope_f hE
    rw [← hf]
    exact (PillarDSL.cliffordCDP_iff E).mp h

/-- Direct soundness into `PillarDSL.cliffordEnvelope_in_uniformP` for any external `L`. -/
theorem mainClifford_decides_in_uniformP {L : Language} (d : GenFam)
    (hDec : DecidesQuantum d.eval L) (h : decideMainClifford d = true) :
    UniformP L := by
  unfold decideMainClifford at h
  cases hE : toCliffordEnvelope d with
  | none => simp [hE] at h
  | some E =>
    simp only [hE] at h
    have hf := toCliffordEnvelope_f hE
    have hPred := (PillarDSL.cliffordCDP_iff E).mp h
    exact PillarDSL.cliffordEnvelope_in_uniformP E
      (hf ▸ GenFam.eval_pUniform d)
      (hf ▸ GenFam.eval_ancillas_poly d)
      (hf ▸ GenFam.eval_gates_poly d)
      (hf ▸ hDec)
      hPred

theorem mainClifford_inducedLang_in_uniformP (d : GenFam) (h : decideMainClifford d = true) :
    UniformP d.inducedLang :=
  clifford_inducedLang_in_uniformP_of_pred d (decideMainClifford_sound_pred d h)

theorem mainClifford_decides_uniformP_both_ways (d : GenFam) (h : decideMainClifford d = true) :
    decideMainClifford d = true ↔ UniformP d.inducedLang :=
  ⟨fun _ => mainClifford_inducedLang_in_uniformP d h, fun _ => h⟩

/-- `CDPS` instance wired to `BenchmarkSuite.CliffordCDP.cliffordCDP`. -/
def mainCliffordCDPS : CDPS :=
  CDPS.ofChecker decideMainClifford mainClifford_inducedLang_in_uniformP
    mainClifford_decides_uniformP_both_ways

/-! ## 3. Pillar 2: Cutwidth (`BenchmarkSuite.CutwidthCDP`) -/

/-- Computable bridge from `GenFam` to `main`'s `CutwidthEnvelope`. -/
def toCutwidthEnvelope (d : GenFam) : Option PillarDSL.CutwidthEnvelope :=
  if h : decideCutwidth d = true then
    let lb := extractCutwidthBound d
    some
      { f := d.eval
        N0 := 0
        profile := .logUpper lb.a lb.b (fun n _ =>
          CutwidthCore.cutwidth_le_of_forall (d.eval n) (lb.a * Nat.log2 n + lb.b)
            (workFrontier_le_of_decideCutwidth d h n)) }
  else none

theorem toCutwidthEnvelope_f {d : GenFam} {E : PillarDSL.CutwidthEnvelope}
    (h : toCutwidthEnvelope d = some E) : E.f = d.eval := by
  unfold toCutwidthEnvelope at h
  split at h
  · cases h; rfl
  · cases h

/-- Decision procedure wired directly to `PillarDSL.cutwidthCDP`. -/
def decideMainCutwidth (d : GenFam) : Bool :=
  match toCutwidthEnvelope d with
  | some E => PillarDSL.cutwidthCDP E
  | none => false

theorem decideMainCutwidth_eq (d : GenFam) :
    decideMainCutwidth d = decideCutwidth d := by
  unfold decideMainCutwidth toCutwidthEnvelope
  by_cases h : decideCutwidth d = true
  · simp only [h, ↓reduceDIte]
    exact (PillarDSL.cutwidthCDP_iff _).mpr (decideCutwidth_sound d h)
  · have hf : decideCutwidth d = false := Bool.eq_false_iff.mpr h
    simp [hf]

theorem decideMainCutwidth_sound_pred (d : GenFam) (h : decideMainCutwidth d = true) :
    CutwidthUniform.LogCutwidth d.eval := by
  unfold decideMainCutwidth at h
  cases hE : toCutwidthEnvelope d with
  | none => simp [hE] at h
  | some E =>
    simp only [hE] at h
    rw [← toCutwidthEnvelope_f hE]
    exact (PillarDSL.cutwidthCDP_iff E).mp h

/-- Direct soundness into `PillarDSL.cutwidthCDP_accept_in_uniformP` for any external `L`. -/
theorem mainCutwidth_decides_in_uniformP {L : Language} (d : GenFam)
    (hDec : DecidesQuantum d.eval L) (h : decideMainCutwidth d = true) :
    UniformP L := by
  unfold decideMainCutwidth at h
  cases hE : toCutwidthEnvelope d with
  | none => simp [hE] at h
  | some E =>
    simp only [hE] at h
    have hf := toCutwidthEnvelope_f hE
    exact PillarDSL.cutwidthCDP_accept_in_uniformP E
      (hf ▸ GenFam.eval_pUniform d)
      (hf ▸ GenFam.eval_ancillas_poly d)
      (hf ▸ GenFam.eval_gates_poly d)
      (hf ▸ hDec)
      h

theorem mainCutwidth_inducedLang_in_uniformP (d : GenFam) (h : decideMainCutwidth d = true) :
    UniformP d.inducedLang := by
  rw [decideMainCutwidth_eq] at h
  exact cutwidth_inducedLang_in_uniformP d h

theorem mainCutwidth_decides_uniformP_both_ways (d : GenFam) (h : decideMainCutwidth d = true) :
    decideMainCutwidth d = true ↔ UniformP d.inducedLang :=
  ⟨fun _ => mainCutwidth_inducedLang_in_uniformP d h, fun _ => h⟩

/-- `CDPS` instance wired to `BenchmarkSuite.CutwidthCDP.cutwidthCDP`. -/
def mainCutwidthCDPS : CDPS :=
  CDPS.ofChecker decideMainCutwidth mainCutwidth_inducedLang_in_uniformP
    mainCutwidth_decides_uniformP_both_ways

/-! ## 4. Pillar 3: Matchgate (`BenchmarkSuite.MatchgateCDP`) -/

/-- Computable bridge from `GenFam` to `main`'s `MatchgateEnvelopeFamily`,
    using `MatchgateCore.parseMatchgate` and `parseMatchgate_opsGates`. -/
def toMatchgateEnvelope (d : GenFam) : Option PillarDSL.MatchgateEnvelopeFamily :=
  if h : decideMatchgate d = true then
    some
      { f := d.eval
        N0 := 0
        profile := .canonicalTail
          (fun n _ => MatchgateCore.parseMatchgate (d.eval n).gates)
          (fun n _ => by
            obtain ⟨os, hG, _⟩ := decideMatchgate_sound d h n
            rw [hG, MatchgateCore.parseMatchgate_opsGates os])
          (fun n _ => by
            obtain ⟨os, hG, hH⟩ := decideMatchgate_sound d h n
            rw [hG, MatchgateCore.parseMatchgate_opsGates os]
            exact hH) }
  else none

theorem toMatchgateEnvelope_f {d : GenFam} {E : PillarDSL.MatchgateEnvelopeFamily}
    (h : toMatchgateEnvelope d = some E) : E.f = d.eval := by
  unfold toMatchgateEnvelope at h
  split at h
  · cases h; rfl
  · cases h

/-- Decision procedure wired directly to `PillarDSL.matchgateCDP`. -/
def decideMainMatchgate (d : GenFam) : Bool :=
  match toMatchgateEnvelope d with
  | some E => PillarDSL.matchgateCDP E
  | none => false

theorem decideMainMatchgate_eq (d : GenFam) :
    decideMainMatchgate d = decideMatchgate d := by
  unfold decideMainMatchgate toMatchgateEnvelope
  by_cases h : decideMatchgate d = true
  · simp only [h, ↓reduceDIte]
    exact (PillarDSL.matchgateCDP_iff _).mpr (decideMatchgate_sound d h)
  · have hf : decideMatchgate d = false := Bool.eq_false_iff.mpr h
    simp [hf]

theorem decideMainMatchgate_sound_pred (d : GenFam) (h : decideMainMatchgate d = true) :
    MatchgateUniform.IsMatchgateFamily d.eval := by
  unfold decideMainMatchgate at h
  cases hE : toMatchgateEnvelope d with
  | none => simp [hE] at h
  | some E =>
    simp only [hE] at h
    rw [← toMatchgateEnvelope_f hE]
    exact (PillarDSL.matchgateCDP_iff E).mp h

/-- Direct soundness into `PillarDSL.matchgateCDP_accept_in_uniformP` for any external `L`. -/
theorem mainMatchgate_decides_in_uniformP {L : Language} (d : GenFam)
    (hDec : DecidesQuantum d.eval L) (h : decideMainMatchgate d = true) :
    UniformP L := by
  unfold decideMainMatchgate at h
  cases hE : toMatchgateEnvelope d with
  | none => simp [hE] at h
  | some E =>
    simp only [hE] at h
    have hf := toMatchgateEnvelope_f hE
    exact PillarDSL.matchgateCDP_accept_in_uniformP E
      (hf ▸ GenFam.eval_pUniform d)
      (hf ▸ GenFam.eval_ancillas_poly d)
      (hf ▸ GenFam.eval_gates_poly d)
      (hf ▸ hDec)
      h

theorem mainMatchgate_inducedLang_in_uniformP (d : GenFam) (h : decideMainMatchgate d = true) :
    UniformP d.inducedLang := by
  rw [decideMainMatchgate_eq] at h
  exact matchgate_inducedLang_in_uniformP d h

theorem mainMatchgate_decides_uniformP_both_ways (d : GenFam) (h : decideMainMatchgate d = true) :
    decideMainMatchgate d = true ↔ UniformP d.inducedLang :=
  ⟨fun _ => mainMatchgate_inducedLang_in_uniformP d h, fun _ => h⟩

/-- `CDPS` instance wired to `BenchmarkSuite.MatchgateCDP.matchgateCDP`. -/
def mainMatchgateCDPS : CDPS :=
  CDPS.ofChecker decideMainMatchgate mainMatchgate_inducedLang_in_uniformP
    mainMatchgate_decides_uniformP_both_ways

/-! ## 5. Pillar 4: SymSubspace (`BenchmarkSuite.SymSubspaceCDP`) -/

/-- Computable bridge from `GenFam` to `main`'s `SymSubspaceEnvelopeFamily`,
    using `SymSubspaceCore.parseSymOps` and `parseSymOps_opsGates`. -/
def toSymSubspaceEnvelope (d : GenFam) : Option PillarDSL.SymSubspaceEnvelopeFamily :=
  if h : decideSymSubspace d = true then
    some
      { f := d.eval
        N0 := 0
        profile := .canonicalTail
          (fun n _ => SymSubspaceCore.parseSymOps (d.eval n).gates)
          (fun n _ => by
            obtain ⟨os, hG, hV⟩ := decideSymSubspace_sound d h n
            rw [hG, SymSubspaceCore.parseSymOps_opsGates os hV])
          (fun n _ => by
            obtain ⟨os, hG, hV⟩ := decideSymSubspace_sound d h n
            rw [hG, SymSubspaceCore.parseSymOps_opsGates os hV]
            exact hV) }
  else none

theorem toSymSubspaceEnvelope_f {d : GenFam} {E : PillarDSL.SymSubspaceEnvelopeFamily}
    (h : toSymSubspaceEnvelope d = some E) : E.f = d.eval := by
  unfold toSymSubspaceEnvelope at h
  split at h
  · cases h; rfl
  · cases h

/-- Decision procedure wired directly to `PillarDSL.symSubspaceCDP`. -/
def decideMainSymSubspace (d : GenFam) : Bool :=
  match toSymSubspaceEnvelope d with
  | some E => PillarDSL.symSubspaceCDP E
  | none => false

theorem decideMainSymSubspace_eq (d : GenFam) :
    decideMainSymSubspace d = decideSymSubspace d := by
  unfold decideMainSymSubspace toSymSubspaceEnvelope
  by_cases h : decideSymSubspace d = true
  · simp only [h, ↓reduceDIte]
    exact (PillarDSL.symSubspaceCDP_iff _).mpr (decideSymSubspace_sound d h)
  · have hf : decideSymSubspace d = false := Bool.eq_false_iff.mpr h
    simp [hf]

theorem decideMainSymSubspace_sound_pred (d : GenFam) (h : decideMainSymSubspace d = true) :
    SymSubspaceUniform.IsSymSubspaceFamily d.eval := by
  unfold decideMainSymSubspace at h
  cases hE : toSymSubspaceEnvelope d with
  | none => simp [hE] at h
  | some E =>
    simp only [hE] at h
    rw [← toSymSubspaceEnvelope_f hE]
    exact (PillarDSL.symSubspaceCDP_iff E).mp h

/-- Direct soundness into `PillarDSL.symSubspaceCDP_accept_in_uniformP` for any external `L`. -/
theorem mainSymSubspace_decides_in_uniformP {L : Language} (d : GenFam)
    (hDec : DecidesQuantum d.eval L) (h : decideMainSymSubspace d = true) :
    UniformP L := by
  unfold decideMainSymSubspace at h
  cases hE : toSymSubspaceEnvelope d with
  | none => simp [hE] at h
  | some E =>
    simp only [hE] at h
    have hf := toSymSubspaceEnvelope_f hE
    exact PillarDSL.symSubspaceCDP_accept_in_uniformP E
      (hf ▸ GenFam.eval_pUniform d)
      (hf ▸ GenFam.eval_ancillas_poly d)
      (hf ▸ GenFam.eval_gates_poly d)
      (hf ▸ hDec)
      h

theorem mainSymSubspace_inducedLang_in_uniformP (d : GenFam) (h : decideMainSymSubspace d = true) :
    UniformP d.inducedLang := by
  rw [decideMainSymSubspace_eq] at h
  exact symSubspace_inducedLang_in_uniformP d h

theorem mainSymSubspace_decides_uniformP_both_ways (d : GenFam) (h : decideMainSymSubspace d = true) :
    decideMainSymSubspace d = true ↔ UniformP d.inducedLang :=
  ⟨fun _ => mainSymSubspace_inducedLang_in_uniformP d h, fun _ => h⟩

/-- `CDPS` instance wired to `BenchmarkSuite.SymSubspaceCDP.symSubspaceCDP`. -/
def mainSymSubspaceCDPS : CDPS :=
  CDPS.ofChecker decideMainSymSubspace mainSymSubspace_inducedLang_in_uniformP
    mainSymSubspace_decides_uniformP_both_ways

/-! ## 6. Pillar 5: StabRank (`BenchmarkSuite.StabRankCDP`) -/

/-- Computable bridge from `GenFam` to `main`'s `StabSplitEnvelopeFamily`. -/
def toStabSplitEnvelope (d : GenFam) : Option PillarDSL.StabSplitEnvelopeFamily :=
  if h : decideStabRank d = true then
    let lb := extractStabSplitBound d
    some
      { f := d.eval
        N0 := 0
        profile := .full
          (.logUpper lb.a lb.b (fun n _ => safeSplitWires_len_of_decideStabRank d h n))
          (.allZeroTail (fun n _ => condBranches_toffoliFree_of_decideStabRank d h n)) }
  else none

theorem toStabSplitEnvelope_f {d : GenFam} {E : PillarDSL.StabSplitEnvelopeFamily}
    (h : toStabSplitEnvelope d = some E) : E.f = d.eval := by
  unfold toStabSplitEnvelope at h
  split at h
  · cases h; rfl
  · cases h

/-- Decision procedure wired directly to `PillarDSL.stabRankCDP`. -/
def decideMainStabRank (d : GenFam) : Bool :=
  match toStabSplitEnvelope d with
  | some E => PillarDSL.stabRankCDP E
  | none => false

theorem decideMainStabRank_eq (d : GenFam) :
    decideMainStabRank d = decideStabRank d := by
  unfold decideMainStabRank toStabSplitEnvelope
  by_cases h : decideStabRank d = true
  · simp only [h, ↓reduceDIte]
    exact (PillarDSL.stabRankCDP_iff _).mpr (decideStabRank_sound d h)
  · have hf : decideStabRank d = false := Bool.eq_false_iff.mpr h
    simp [hf]

theorem decideMainStabRank_sound_pred (d : GenFam) (h : decideMainStabRank d = true) :
    StabRankUniform.LogStabSplit d.eval := by
  unfold decideMainStabRank at h
  cases hE : toStabSplitEnvelope d with
  | none => simp [hE] at h
  | some E =>
    simp only [hE] at h
    rw [← toStabSplitEnvelope_f hE]
    exact (PillarDSL.stabRankCDP_iff E).mp h

/-- Direct soundness into `PillarDSL.stabRankCDP_accept_in_uniformP` for any external `L`. -/
theorem mainStabRank_decides_in_uniformP {L : Language} (d : GenFam)
    (hDec : DecidesQuantum d.eval L) (h : decideMainStabRank d = true) :
    UniformP L := by
  unfold decideMainStabRank at h
  cases hE : toStabSplitEnvelope d with
  | none => simp [hE] at h
  | some E =>
    simp only [hE] at h
    have hf := toStabSplitEnvelope_f hE
    exact PillarDSL.stabRankCDP_accept_in_uniformP E
      (hf ▸ GenFam.eval_pUniform d)
      (hf ▸ GenFam.eval_ancillas_poly d)
      (hf ▸ GenFam.eval_gates_poly d)
      (hf ▸ hDec)
      h

theorem mainStabRank_inducedLang_in_uniformP (d : GenFam) (h : decideMainStabRank d = true) :
    UniformP d.inducedLang := by
  rw [decideMainStabRank_eq] at h
  exact stabRank_inducedLang_in_uniformP d h

theorem mainStabRank_decides_uniformP_both_ways (d : GenFam) (h : decideMainStabRank d = true) :
    decideMainStabRank d = true ↔ UniformP d.inducedLang :=
  ⟨fun _ => mainStabRank_inducedLang_in_uniformP d h, fun _ => h⟩

/-- `CDPS` instance wired to `BenchmarkSuite.StabRankCDP.stabRankCDP`. -/
def mainStabRankCDPS : CDPS :=
  CDPS.ofChecker decideMainStabRank mainStabRank_inducedLang_in_uniformP
    mainStabRank_decides_uniformP_both_ways

/-! ## 7. Pillar 6: Excitation (`BenchmarkSuite.ExcitationCDP`) -/

/-- `Nat`-level mirror of `ExcitationCore.ExcTrack`, tracking active excitation modes
    statically on constant ancilla wire indices `< d.ancSpec.minConst`. -/
inductive ExcGenTrack where
  | empty
  | one (p : Nat)
  | two (p q : Nat)
  deriving DecidableEq, Repr

private def swapNat (a b x : Nat) : Nat :=
  if x = a then b else if x = b then a else x

private def excGenTrackStep (minAnc : Nat) (tr : ExcGenTrack) (op : ExcGen) :
    Option ExcGenTrack :=
  match op with
  | .z _ | .cz _ _ | .ccz _ _ _ => some tr
  | .swap (.const a) (.const b) =>
    if a < minAnc ∧ b < minAnc then
      match tr with
      | .empty => some .empty
      | .one p => some (.one (swapNat a b p))
      | .two p q => some (.two (swapNat a b p) (swapNat a b q))
    else none
  | .swap _ _ => none
  | .h (.const q) =>
    if q < minAnc then
      match tr with
      | .empty => some (.one q)
      | .one p => if p = q then some (.one p) else some (.two p q)
      | .two p r => if q = p ∨ q = r then some (.two p r) else none
    else none
  | .h _ => none

private def excGenTrackRun (minAnc : Nat) : ExcGenTrack → List ExcGen → Option ExcGenTrack
  | tr, [] => some tr
  | tr, op :: rest =>
    match excGenTrackStep minAnc tr op with
    | some tr' => excGenTrackRun minAnc tr' rest
    | none => none

private def GenBlock.isExcSeq : GenBlock → Bool
  | .excSeq _ => true
  | _ => false

private def GenBlock.excGenOps : GenBlock → List ExcGen
  | .excSeq ops => ops
  | _ => []

/-- Computable syntactic bounded-excitation (`≤ 2` modes) checker on `GenFam`. -/
def decideExcitationGenFam (d : GenFam) : Bool :=
  d.blocks.all GenBlock.isExcSeq &&
  (excGenTrackRun d.ancSpec.minConst .empty (d.blocks.flatMap GenBlock.excGenOps)).isSome

/-- Expand a single `ExcGen` template into its canonical `List (ExcOp m)`. -/
def ExcGen.toOps {m : Nat} (i : Nat) : ExcGen → List (ExcitationCore.ExcOp m)
  | .z q =>
    match finWire m (q.eval m i) with
    | some q => [.z q]
    | none => []
  | .h q =>
    match finWire m (q.eval m i) with
    | some q => [.h q]
    | none => []
  | .cz a b =>
    match finWire m (a.eval m i), finWire m (b.eval m i) with
    | some a, some b => if h : a ≠ b then [.cz a b h] else []
    | _, _ => []
  | .ccz a b c =>
    match finWire m (a.eval m i), finWire m (b.eval m i), finWire m (c.eval m i) with
    | some a, some b, some c =>
      if h : a ≠ c ∧ b ≠ c then [.ccz a b c h.1 h.2] else []
    | _, _, _ => []
  | .swap a b =>
    match finWire m (a.eval m i), finWire m (b.eval m i) with
    | some a, some b => if h : a ≠ b then [.swap a b h] else []
    | _, _ => []

private theorem excGen_emit_eq_opsGates {m : Nat} (i : Nat) (g : ExcGen) :
    g.emit (m := m) i = ExcitationCore.opsGates (g.toOps (m := m) i) := by
  cases g with
  | z q =>
    simp only [ExcGen.emit, ExcGen.toOps]
    cases finWire m (q.eval m i) <;> simp [ExcitationCore.opsGates]
  | h q =>
    simp only [ExcGen.emit, ExcGen.toOps]
    cases finWire m (q.eval m i) <;> simp [ExcitationCore.opsGates]
  | cz a b =>
    simp only [ExcGen.emit, ExcGen.toOps]
    cases finWire m (a.eval m i) <;> cases finWire m (b.eval m i) <;>
      try simp [ExcitationCore.opsGates]
    split <;> simp [ExcitationCore.opsGates]
  | ccz a b c =>
    simp only [ExcGen.emit, ExcGen.toOps]
    cases finWire m (a.eval m i) <;> cases finWire m (b.eval m i) <;>
      cases finWire m (c.eval m i) <;> try simp [ExcitationCore.opsGates]
    split <;> simp [ExcitationCore.opsGates]
  | swap a b =>
    simp only [ExcGen.emit, ExcGen.toOps]
    cases finWire m (a.eval m i) <;> cases finWire m (b.eval m i) <;>
      try simp [ExcitationCore.opsGates]
    split <;> simp [ExcitationCore.opsGates]

private theorem excOpsGates_append {m : Nat} (a b : List (ExcitationCore.ExcOp m)) :
    ExcitationCore.opsGates (a ++ b) =
      ExcitationCore.opsGates a ++ ExcitationCore.opsGates b := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, ExcitationCore.opsGates, ih, List.append_assoc]

private theorem excOpsGates_flatMap {α : Type} {m : Nat} (xs : List α)
    (f : α → List (ExcitationCore.ExcOp m)) :
    ExcitationCore.opsGates (xs.flatMap f) =
      xs.flatMap (fun x => ExcitationCore.opsGates (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, excOpsGates_append, ih]

private theorem excBlocks_emit_eq {m : Nat} (n : Nat) (bs : List GenBlock)
    (h : bs.all GenBlock.isExcSeq = true) :
    bs.flatMap (GenBlock.emit (m := m) n) =
      ExcitationCore.opsGates ((bs.flatMap GenBlock.excGenOps).flatMap (ExcGen.toOps (m := m) 0)) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    cases b with
    | excSeq ops =>
      simp only [List.flatMap_cons, GenBlock.emit, GenBlock.excGenOps, List.flatMap_append,
        excOpsGates_append, ih h.2]
      congr 1
      rw [excOpsGates_flatMap]
      clear h
      induction ops with
      | nil => rfl
      | cons g gs ihg =>
        simp only [List.flatMap_cons, excGen_emit_eq_opsGates]
        rw [ihg]
    | matchgateLoop _ _ | windowedLoop _ _ _ _ | stabSplitLoop _ _ _ | symSeq _ | rawLoop _ _ =>
      simp [GenBlock.isExcSeq] at h

private def ExcTrackMatch {m : Nat} (minAnc : Nat) : ExcGenTrack → ExcitationCore.ExcTrack m → Prop
  | .empty, .empty => True
  | .one p, .one p' => p < minAnc ∧ p'.val = p
  | .two p q, .two p' q' => p < minAnc ∧ q < minAnc ∧ p'.val = p ∧ q'.val = q
  | _, _ => False

private theorem excTrackRun_append (anc : Nat) {m : Nat}
    (tr : ExcitationCore.ExcTrack m) (a b : List (ExcitationCore.ExcOp m)) :
    ExcitationCore.excTrackRun anc tr (a ++ b) =
      match ExcitationCore.excTrackRun anc tr a with
      | some tr' => ExcitationCore.excTrackRun anc tr' b
      | none => none := by
  induction a generalizing tr with
  | nil => rfl
  | cons op rest ih =>
    simp only [List.cons_append, ExcitationCore.excTrackRun]
    cases ExcitationCore.excTrackStep anc tr op with
    | none => rfl
    | some tr' => exact ih tr'

private theorem swapFin_val {m : Nat} (a b x : Fin m) :
    (ExcitationCore.swapFin a b x).val = swapNat a.val b.val x.val := by
  unfold ExcitationCore.swapFin swapNat
  by_cases h1 : x = a
  · subst h1; simp
  · have h1' : x.val ≠ a.val := fun hv => h1 (Fin.ext hv)
    by_cases h2 : x = b
    · subst h2; simp [h1, h1']
    · have h2' : x.val ≠ b.val := fun hv => h2 (Fin.ext hv)
      simp [h1, h2, h1', h2']

private theorem swapNat_lt {minAnc a b x : Nat}
    (ha : a < minAnc) (hb : b < minAnc) (hx : x < minAnc) :
    swapNat a b x < minAnc := by
  unfold swapNat
  split
  · exact hb
  · split
    · exact ha
    · exact hx

private theorem excGenTrackStep_sound {m anc minAnc : Nat}
    (hAnc : minAnc ≤ anc) (hM : anc ≤ m)
    {trG trG' : ExcGenTrack} {trC : ExcitationCore.ExcTrack m}
    (hm : ExcTrackMatch minAnc trG trC)
    (g : ExcGen) (hstep : excGenTrackStep minAnc trG g = some trG') :
    ∃ trC', ExcitationCore.excTrackRun anc trC (g.toOps (m := m) 0) = some trC' ∧
      ExcTrackMatch minAnc trG' trC' := by
  cases g with
  | z q =>
    simp only [excGenTrackStep, Option.some.injEq] at hstep; subst hstep
    simp only [ExcGen.toOps]
    cases finWire m (q.eval m 0) with
    | none => exact ⟨trC, rfl, hm⟩
    | some q' => exact ⟨trC, by simp [ExcitationCore.excTrackRun, ExcitationCore.excTrackStep], hm⟩
  | cz a b =>
    simp only [excGenTrackStep, Option.some.injEq] at hstep; subst hstep
    simp only [ExcGen.toOps]
    cases finWire m (a.eval m 0) with
    | none => exact ⟨trC, rfl, hm⟩
    | some a' =>
      cases finWire m (b.eval m 0) with
      | none => exact ⟨trC, rfl, hm⟩
      | some b' =>
        by_cases hne : a' ≠ b'
        · exact ⟨trC, by simp [hne, ExcitationCore.excTrackRun, ExcitationCore.excTrackStep], hm⟩
        · exact ⟨trC, by simp [hne, ExcitationCore.excTrackRun], hm⟩
  | ccz a b c =>
    simp only [excGenTrackStep, Option.some.injEq] at hstep; subst hstep
    simp only [ExcGen.toOps]
    cases finWire m (a.eval m 0) with
    | none => exact ⟨trC, rfl, hm⟩
    | some a' =>
      cases finWire m (b.eval m 0) with
      | none => exact ⟨trC, rfl, hm⟩
      | some b' =>
        cases finWire m (c.eval m 0) with
        | none => exact ⟨trC, rfl, hm⟩
        | some c' =>
          by_cases hne : a' ≠ c' ∧ b' ≠ c'
          · exact ⟨trC, by simp [hne, ExcitationCore.excTrackRun, ExcitationCore.excTrackStep], hm⟩
          · exact ⟨trC, by simp [hne, ExcitationCore.excTrackRun], hm⟩
  | swap a b =>
    cases a with
    | const ka =>
      cases b with
      | const kb =>
        simp only [excGenTrackStep] at hstep
        split at hstep
        · rename_i hlt
          have hka : ka < m := by omega
          have hkb : kb < m := by omega
          have hkaA : ka < anc := by omega
          have hkbA : kb < anc := by omega
          have hfwa : finWire m ka = some ⟨ka, hka⟩ := by unfold finWire; simp [hka]
          have hfwb : finWire m kb = some ⟨kb, hkb⟩ := by unfold finWire; simp [hkb]
          simp only [ExcGen.toOps, WireExpr.eval, hfwa, hfwb]
          by_cases hne : (⟨ka, hka⟩ : Fin m) ≠ ⟨kb, hkb⟩
          · rw [dite_eq_left hne]
            simp only [ExcitationCore.excTrackRun, ExcitationCore.excTrackStep,
              hkaA, hkbA, and_self, ↓reduceIte]
            cases trG <;> cases trC <;> simp only [ExcTrackMatch] at hm <;> try exact False.elim hm
            · simp only [Option.some.injEq] at hstep; subst hstep
              exact ⟨.empty, rfl, trivial⟩
            · simp only [Option.some.injEq] at hstep; subst hstep
              refine ⟨.one _, rfl, swapNat_lt hlt.1 hlt.2 hm.1, ?_⟩
              rw [swapFin_val, hm.2]
            · simp only [Option.some.injEq] at hstep; subst hstep
              refine ⟨.two _ _, rfl, swapNat_lt hlt.1 hlt.2 hm.1, swapNat_lt hlt.1 hlt.2 hm.2.1, ?_, ?_⟩
              · rw [swapFin_val, hm.2.2.1]
              · rw [swapFin_val, hm.2.2.2]
          · have heq : ka = kb := congrArg Fin.val (Classical.not_not.mp hne)
            subst heq
            simp only [hne, ↓reduceDIte, ExcitationCore.excTrackRun]
            cases trG <;> cases trC <;> simp only [ExcTrackMatch] at hm <;> try exact False.elim hm
            · simp only [Option.some.injEq] at hstep; subst hstep
              exact ⟨.empty, rfl, trivial⟩
            · simp only [Option.some.injEq] at hstep; subst hstep
              have hs1 : ∀ x, swapNat ka ka x = x := fun x => by
                unfold swapNat; by_cases h : x = ka <;> simp [h]
              refine ⟨.one _, rfl, by rw [hs1]; exact hm.1, ?_⟩
              rw [hs1, hm.2]
            · simp only [Option.some.injEq] at hstep; subst hstep
              have hs1 : ∀ x, swapNat ka ka x = x := fun x => by
                unfold swapNat; by_cases h : x = ka <;> simp [h]
              refine ⟨.two _ _, rfl, by rw [hs1]; exact hm.1, by rw [hs1]; exact hm.2.1, ?_, ?_⟩
              · rw [hs1, hm.2.2.1]
              · rw [hs1, hm.2.2.2]
        · cases hstep
      | loopPlus _ | stridePlus _ _ | lastAncilla => cases hstep
    | loopPlus _ | stridePlus _ _ | lastAncilla => cases hstep
  | h q =>
    cases q with
    | const kq =>
      simp only [excGenTrackStep] at hstep
      split at hstep
      · rename_i hlt
        have hkq : kq < m := by omega
        have hfwq : finWire m kq = some ⟨kq, hkq⟩ := by unfold finWire; simp [hkq]
        simp only [ExcGen.toOps, WireExpr.eval, hfwq, ExcitationCore.excTrackRun,
          ExcitationCore.excTrackStep]
        cases trG <;> cases trC <;> simp only [ExcTrackMatch] at hm <;> try exact False.elim hm
        · simp only [Option.some.injEq] at hstep; subst hstep
          exact ⟨.one ⟨kq, hkq⟩, rfl, hlt, rfl⟩
        · rename_i p p'
          by_cases hpq : p = kq
          · have hpq' : p' = ⟨kq, hkq⟩ := Fin.ext (hm.2.trans hpq)
            simp only [hpq, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
            simp only [hpq', ↓reduceIte]
            exact ⟨.one ⟨kq, hkq⟩, rfl, hlt, rfl⟩
          · have hpq' : p' ≠ ⟨kq, hkq⟩ := fun he => hpq (hm.2.symm.trans (congrArg Fin.val he))
            simp only [hpq, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
            simp only [hpq', ↓reduceIte]
            exact ⟨.two p' ⟨kq, hkq⟩, rfl, hm.1, hlt, hm.2, rfl⟩
        · rename_i p r p' r'
          by_cases hmem : kq = p ∨ kq = r
          · have hmem' : (⟨kq, hkq⟩ : Fin m) = p' ∨ (⟨kq, hkq⟩ : Fin m) = r' := by
              rcases hmem with h1 | h2
              · exact Or.inl (Fin.ext (h1.trans hm.2.2.1.symm))
              · exact Or.inr (Fin.ext (h2.trans hm.2.2.2.symm))
            simp only [hmem, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
            simp only [hmem', ↓reduceIte]
            exact ⟨.two p' r', rfl, hm⟩
          · simp only [hmem, ↓reduceIte] at hstep; cases hstep
      · cases hstep
    | loopPlus _ | stridePlus _ _ | lastAncilla => cases hstep

private theorem excGenTrackRun_sound {m anc minAnc : Nat}
    (hAnc : minAnc ≤ anc) (hM : anc ≤ m) :
    ∀ (gs : List ExcGen) (trG trG' : ExcGenTrack) (trC : ExcitationCore.ExcTrack m),
      ExcTrackMatch minAnc trG trC →
      excGenTrackRun minAnc trG gs = some trG' →
      ∃ trC', ExcitationCore.excTrackRun anc trC (gs.flatMap (ExcGen.toOps (m := m) 0)) = some trC' ∧
        ExcTrackMatch minAnc trG' trC'
  | [], trG, trG', trC, hm, hrun => by
    simp only [excGenTrackRun, Option.some.injEq] at hrun; subst hrun
    exact ⟨trC, rfl, hm⟩
  | g :: gs, trG, trG', trC, hm, hrun => by
    simp only [excGenTrackRun] at hrun
    cases hs : excGenTrackStep minAnc trG g with
    | none => simp [hs] at hrun
    | some trG1 =>
      simp only [hs] at hrun
      obtain ⟨trC1, h1, hm1⟩ := excGenTrackStep_sound hAnc hM hm g hs
      obtain ⟨trC2, h2, hm2⟩ := excGenTrackRun_sound hAnc hM gs trG1 trG' trC1 hm1 hrun
      refine ⟨trC2, ?_, hm2⟩
      simp only [List.flatMap_cons, excTrackRun_append, h1]
      exact h2

theorem decideExcitationGenFam_sound (d : GenFam) (h : decideExcitationGenFam d = true) :
    ExcitationUniform.IsExcitationFamily d.eval := by
  simp only [decideExcitationGenFam, Bool.and_eq_true] at h
  obtain ⟨hAll, hRun⟩ := h
  cases hR : excGenTrackRun d.ancSpec.minConst .empty (d.blocks.flatMap GenBlock.excGenOps) with
  | none => simp [hR] at hRun
  | some trG' =>
    intro n
    let m := n + d.actualAncillas n
    have hAnc : d.ancSpec.minConst ≤ d.actualAncillas n := by
      unfold GenFam.actualAncillas PolySpec.eval
      split <;> omega
    have hM : d.actualAncillas n ≤ m := Nat.le_add_left _ _
    obtain ⟨trC', htr, _⟩ :=
      excGenTrackRun_sound (m := m) hAnc hM (d.blocks.flatMap GenBlock.excGenOps)
        .empty trG' .empty trivial hR
    refine ⟨(d.blocks.flatMap GenBlock.excGenOps).flatMap (ExcGen.toOps (m := m) 0),
      excBlocks_emit_eq (m := m) n d.blocks hAll, ?_⟩
    change (ExcitationCore.excTrackRun (d.actualAncillas n) .empty
      ((d.blocks.flatMap GenBlock.excGenOps).flatMap (ExcGen.toOps (m := m) 0))).isSome = true
    rw [htr]; rfl

/-- Computable bridge from `GenFam` to `main`'s `ExcitationEnvelopeFamily`. -/
def toExcitationEnvelope (d : GenFam) : Option PillarDSL.ExcitationEnvelopeFamily :=
  if h : decideExcitationGenFam d = true then
    some
      { f := d.eval
        N0 := 0
        profile := .canonicalTail
          (fun n _ => ExcitationCore.parseExcOps (d.eval n).gates)
          (fun n _ => by
            obtain ⟨os, hG, _⟩ := decideExcitationGenFam_sound d h n
            rw [hG, ExcitationCore.parseExcOps_opsGates os])
          (fun n _ => by
            obtain ⟨os, hG, hV⟩ := decideExcitationGenFam_sound d h n
            rw [hG, ExcitationCore.parseExcOps_opsGates os]
            exact hV) }
  else none

theorem toExcitationEnvelope_f {d : GenFam} {E : PillarDSL.ExcitationEnvelopeFamily}
    (h : toExcitationEnvelope d = some E) : E.f = d.eval := by
  unfold toExcitationEnvelope at h
  split at h
  · cases h; rfl
  · cases h

/-- Decision procedure wired directly to `PillarDSL.excitationCDP`. -/
def decideMainExcitation (d : GenFam) : Bool :=
  match toExcitationEnvelope d with
  | some E => PillarDSL.excitationCDP E
  | none => false

theorem decideMainExcitation_eq (d : GenFam) :
    decideMainExcitation d = decideExcitationGenFam d := by
  unfold decideMainExcitation toExcitationEnvelope
  by_cases h : decideExcitationGenFam d = true
  · simp only [h, ↓reduceDIte]
    exact (PillarDSL.excitationCDP_iff _).mpr (decideExcitationGenFam_sound d h)
  · have hf : decideExcitationGenFam d = false := Bool.eq_false_iff.mpr h
    simp [hf]

theorem decideMainExcitation_sound_pred (d : GenFam) (h : decideMainExcitation d = true) :
    ExcitationUniform.IsExcitationFamily d.eval := by
  unfold decideMainExcitation at h
  cases hE : toExcitationEnvelope d with
  | none => simp [hE] at h
  | some E =>
    simp only [hE] at h
    rw [← toExcitationEnvelope_f hE]
    exact (PillarDSL.excitationCDP_iff E).mp h

/-- Direct soundness into `PillarDSL.excitationCDP_accept_in_uniformP` for any external `L`. -/
theorem mainExcitation_decides_in_uniformP {L : Language} (d : GenFam)
    (hDec : DecidesQuantum d.eval L) (h : decideMainExcitation d = true) :
    UniformP L := by
  unfold decideMainExcitation at h
  cases hE : toExcitationEnvelope d with
  | none => simp [hE] at h
  | some E =>
    simp only [hE] at h
    have hf := toExcitationEnvelope_f hE
    exact PillarDSL.excitationCDP_accept_in_uniformP E
      (hf ▸ GenFam.eval_pUniform d)
      (hf ▸ GenFam.eval_ancillas_poly d)
      (hf ▸ GenFam.eval_gates_poly d)
      (hf ▸ hDec)
      h

theorem mainExcitation_inducedLang_in_uniformP (d : GenFam) (h : decideMainExcitation d = true) :
    UniformP d.inducedLang :=
  excitation_inducedLang_in_uniformP_of_pred d (decideMainExcitation_sound_pred d h)

theorem mainExcitation_decides_uniformP_both_ways (d : GenFam) (h : decideMainExcitation d = true) :
    decideMainExcitation d = true ↔ UniformP d.inducedLang :=
  ⟨fun _ => mainExcitation_inducedLang_in_uniformP d h, fun _ => h⟩

/-- `CDPS` instance wired to `BenchmarkSuite.ExcitationCDP.excitationCDP`. -/
def mainExcitationCDPS : CDPS :=
  CDPS.ofChecker decideMainExcitation mainExcitation_inducedLang_in_uniformP
    mainExcitation_decides_uniformP_both_ways

/-! ## 8. Pillar 7: Heisenberg (`BenchmarkSuite.HeisenbergCDP`) -/

/-- Computable bridge from `GenFam` to `main`'s `HeisenbergEnvelope`,
    covering the constant-Toffoli subfragment via `heisenbergActiveSplits_le_toffoliCount`. -/
def toHeisenbergEnvelope (d : GenFam) : Option PillarDSL.HeisenbergEnvelope :=
  match hs : sumBounds (d.blocks.map fun b => b.summ.tBound) with
  | some K =>
    some
      { f := d.eval
        N0 := 0
        profile := .logUpper 0 K (fun n _ => by
          have h1 := HeisenbergCore.heisenbergActiveSplits_le_toffoliCount (d.eval n)
          have h2 : toffoliCount (d.eval n).gates ≤ K :=
            sumBounds_bound (m := n + d.actualAncillas n) n
              toffoliCount toffoliCount_append_local toffoliCount_nil
              (fun b => b.summ.tBound) (fun b K' hb => block_tBound n b K' hb) d.blocks K hs
          omega) }
  | none => none

theorem toHeisenbergEnvelope_f {d : GenFam} {E : PillarDSL.HeisenbergEnvelope}
    (h : toHeisenbergEnvelope d = some E) : E.f = d.eval := by
  unfold toHeisenbergEnvelope at h
  split at h
  · cases h; rfl
  · cases h

/-- Decision procedure wired directly to `PillarDSL.heisenbergCDP`. -/
def decideMainHeisenberg (d : GenFam) : Bool :=
  match toHeisenbergEnvelope d with
  | some E => PillarDSL.heisenbergCDP E
  | none => false

theorem decideMainHeisenberg_eq (d : GenFam) :
    decideMainHeisenberg d = isConstToffoli d := by
  unfold decideMainHeisenberg isConstToffoli
  cases hE : toHeisenbergEnvelope d with
  | none =>
    unfold toHeisenbergEnvelope at hE
    split at hE
    · cases hE
    · rename_i hs; rw [hs]; rfl
  | some E =>
    unfold toHeisenbergEnvelope at hE
    split at hE
    · rename_i K hs
      cases hE
      have hRHS : (sumBounds (d.blocks.map fun b => b.summ.tBound)).isSome = true := by rw [hs]; rfl
      rw [hRHS]
      exact (PillarDSL.heisenbergCDP_iff _).mpr ⟨0, K, fun n => by
        have h1 := HeisenbergCore.heisenbergActiveSplits_le_toffoliCount (d.eval n)
        have h2 : toffoliCount (d.eval n).gates ≤ K :=
          sumBounds_bound (m := n + d.actualAncillas n) n
            toffoliCount toffoliCount_append_local toffoliCount_nil
            (fun b => b.summ.tBound) (fun b K' hb => block_tBound n b K' hb) d.blocks K hs
        simpa using Nat.le_trans h1 h2⟩
    · cases hE

theorem decideMainHeisenberg_sound_pred (d : GenFam) (h : decideMainHeisenberg d = true) :
    HeisenbergUniform.LogHeisenbergSplit d.eval := by
  unfold decideMainHeisenberg at h
  cases hE : toHeisenbergEnvelope d with
  | none => simp [hE] at h
  | some E =>
    simp only [hE] at h
    rw [← toHeisenbergEnvelope_f hE]
    exact (PillarDSL.heisenbergCDP_iff E).mp h

/-- Direct soundness into `PillarDSL.heisenbergCDP_accept_in_uniformP` for any external `L`. -/
theorem mainHeisenberg_decides_in_uniformP {L : Language} (d : GenFam)
    (hDec : DecidesQuantum d.eval L) (h : decideMainHeisenberg d = true) :
    UniformP L := by
  unfold decideMainHeisenberg at h
  cases hE : toHeisenbergEnvelope d with
  | none => simp [hE] at h
  | some E =>
    simp only [hE] at h
    have hf := toHeisenbergEnvelope_f hE
    exact PillarDSL.heisenbergCDP_accept_in_uniformP E
      (hf ▸ GenFam.eval_pUniform d)
      (hf ▸ GenFam.eval_ancillas_poly d)
      (hf ▸ GenFam.eval_gates_poly d)
      (hf ▸ hDec)
      h

theorem mainHeisenberg_inducedLang_in_uniformP (d : GenFam) (h : decideMainHeisenberg d = true) :
    UniformP d.inducedLang :=
  heisenberg_inducedLang_in_uniformP_of_pred d (decideMainHeisenberg_sound_pred d h)

theorem mainHeisenberg_decides_uniformP_both_ways (d : GenFam) (h : decideMainHeisenberg d = true) :
    decideMainHeisenberg d = true ↔ UniformP d.inducedLang :=
  ⟨fun _ => mainHeisenberg_inducedLang_in_uniformP d h, fun _ => h⟩

/-- `CDPS` instance wired to `BenchmarkSuite.HeisenbergCDP.heisenbergCDP`. -/
def mainHeisenbergCDPS : CDPS :=
  CDPS.ofChecker decideMainHeisenberg mainHeisenberg_inducedLang_in_uniformP
    mainHeisenberg_decides_uniformP_both_ways

/-! ## 9. Pillar 8: Treewidth (`BenchmarkSuite.TreewidthCDP`) -/

/-- Computable bridge from `GenFam` to `main`'s `TreewidthEnvelope`,
    covering the 1D cutwidth subfragment via `TreewidthCore.treewidth_le_cutwidth`. -/
def toTreewidthEnvelope (d : GenFam) : Option PillarDSL.TreewidthEnvelope :=
  if h : decideCutwidth d = true then
    let lb := extractCutwidthBound d
    some
      { f := d.eval
        N0 := 0
        profile := .logUpper lb.a lb.b (fun n _ =>
          Nat.le_trans (TreewidthCore.treewidth_le_cutwidth (d.eval n))
            (CutwidthCore.cutwidth_le_of_forall (d.eval n) (lb.a * Nat.log2 n + lb.b)
              (workFrontier_le_of_decideCutwidth d h n))) }
  else none

theorem toTreewidthEnvelope_f {d : GenFam} {E : PillarDSL.TreewidthEnvelope}
    (h : toTreewidthEnvelope d = some E) : E.f = d.eval := by
  unfold toTreewidthEnvelope at h
  split at h
  · cases h; rfl
  · cases h

/-- Decision procedure wired directly to `PillarDSL.treewidthCDP`. -/
def decideMainTreewidth (d : GenFam) : Bool :=
  match toTreewidthEnvelope d with
  | some E => PillarDSL.treewidthCDP E
  | none => false

theorem decideMainTreewidth_eq (d : GenFam) :
    decideMainTreewidth d = decideCutwidth d := by
  unfold decideMainTreewidth toTreewidthEnvelope
  by_cases h : decideCutwidth d = true
  · simp only [h, ↓reduceDIte]
    have ⟨a, b, hab⟩ := decideCutwidth_sound d h
    exact (PillarDSL.treewidthCDP_iff _).mpr
      ⟨a, b, fun n => Nat.le_trans (TreewidthCore.treewidth_le_cutwidth (d.eval n)) (hab n)⟩
  · have hf : decideCutwidth d = false := Bool.eq_false_iff.mpr h
    simp [hf]

theorem decideMainTreewidth_sound_pred (d : GenFam) (h : decideMainTreewidth d = true) :
    TreewidthUniform.LogTreewidth d.eval := by
  unfold decideMainTreewidth at h
  cases hE : toTreewidthEnvelope d with
  | none => simp [hE] at h
  | some E =>
    simp only [hE] at h
    rw [← toTreewidthEnvelope_f hE]
    exact (PillarDSL.treewidthCDP_iff E).mp h

/-- Direct soundness into `PillarDSL.treewidthCDP_accept_in_uniformP` for any external `L`. -/
theorem mainTreewidth_decides_in_uniformP {L : Language} (d : GenFam)
    (hDec : DecidesQuantum d.eval L) (h : decideMainTreewidth d = true) :
    UniformP L := by
  unfold decideMainTreewidth at h
  cases hE : toTreewidthEnvelope d with
  | none => simp [hE] at h
  | some E =>
    simp only [hE] at h
    have hf := toTreewidthEnvelope_f hE
    exact PillarDSL.treewidthCDP_accept_in_uniformP E
      (hf ▸ GenFam.eval_pUniform d)
      (hf ▸ GenFam.eval_ancillas_poly d)
      (hf ▸ GenFam.eval_gates_poly d)
      (hf ▸ hDec)
      h

theorem mainTreewidth_inducedLang_in_uniformP (d : GenFam) (h : decideMainTreewidth d = true) :
    UniformP d.inducedLang :=
  treewidth_inducedLang_in_uniformP_of_pred d (decideMainTreewidth_sound_pred d h)

theorem mainTreewidth_decides_uniformP_both_ways (d : GenFam) (h : decideMainTreewidth d = true) :
    decideMainTreewidth d = true ↔ UniformP d.inducedLang :=
  ⟨fun _ => mainTreewidth_inducedLang_in_uniformP d h, fun _ => h⟩

/-- `CDPS` instance wired to `BenchmarkSuite.TreewidthCDP.treewidthCDP`. -/
def mainTreewidthCDPS : CDPS :=
  CDPS.ofChecker decideMainTreewidth mainTreewidth_inducedLang_in_uniformP
    mainTreewidth_decides_uniformP_both_ways

/-! ## 10. 8-Pillar Main Union (`mainPillarCDPS`) & Subsumption Theorems -/

/-- Union of all 8 `main` pillar CDPS instances. -/
def mainPillarCDPS : CDPS :=
  ((((((mainCutwidthCDPS.union mainSymSubspaceCDPS).union mainMatchgateCDPS).union
    mainStabRankCDPS).union mainCliffordCDPS).union mainExcitationCDPS).union
    mainHeisenbergCDPS).union mainTreewidthCDPS

theorem mainPillarCDPS_sound (d : GenFam) (h : mainPillarCDPS.decide d = true) :
    UniformP d.inducedLang :=
  mainPillarCDPS.sound d h

theorem mainPillarCDPS_decides_uniformP_both_ways (d : GenFam)
    (hd : mainPillarCDPS.fragment d) :
    mainPillarCDPS.decide d = true ↔ UniformP d.inducedLang :=
  mainPillarCDPS.bothWays d hd

/-- Each of the 4 old duplicate pillar CDPSs is pointwise equal to its `main`-wired counterpart. -/
theorem mainCutwidthCDPS_decide_eq (d : GenFam) :
    mainCutwidthCDPS.decide d = cutwidthCDPS.decide d :=
  decideMainCutwidth_eq d

theorem mainSymSubspaceCDPS_decide_eq (d : GenFam) :
    mainSymSubspaceCDPS.decide d = symSubspaceCDPS.decide d :=
  decideMainSymSubspace_eq d

theorem mainMatchgateCDPS_decide_eq (d : GenFam) :
    mainMatchgateCDPS.decide d = matchgateCDPS.decide d :=
  decideMainMatchgate_eq d

theorem mainStabRankCDPS_decide_eq (d : GenFam) :
    mainStabRankCDPS.decide d = stabRankCDPS.decide d :=
  decideMainStabRank_eq d

/-- `mainHeisenbergCDPS` is pointwise equal to `constToffoliCDPS` on `GenFam`. -/
theorem mainHeisenbergCDPS_decide_eq_constToffoli (d : GenFam) :
    mainHeisenbergCDPS.decide d = constToffoliCDPS.decide d :=
  decideMainHeisenberg_eq d

/-- `mainTreewidthCDPS` is pointwise equal to `cutwidthCDPS` on `GenFam`. -/
theorem mainTreewidthCDPS_decide_eq_cutwidth (d : GenFam) :
    mainTreewidthCDPS.decide d = cutwidthCDPS.decide d :=
  decideMainTreewidth_eq d

private theorem noT_implies_tBound_isSome (b : GenBlock) (h : b.summ.noT = true) :
    (b.summ.tBound).isSome = true := by
  cases b <;> simp only [GenBlock.summ, loopTBound, decide_eq_true_eq] at h ⊢ <;> simp [h]

private theorem sumBounds_isSome_of_all {bs : List GenBlock} {f : GenBlock → Option Nat}
    (h : bs.all (fun b => (f b).isSome) = true) :
    (sumBounds (bs.map f)).isSome = true := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [List.map_cons, sumBounds]
    cases hb : f b with
    | none => simp [hb] at h
    | some a =>
      have hrest := ih h.2
      cases hs : sumBounds (bs.map f) with
      | none => simp [hs] at hrest
      | some c => rfl

/-- `mainCliffordCDPS` is subsumed by `constToffoliCDPS` (zero Toffolis is a constant bound). -/
theorem mainCliffordCDPS_subsumed_by_constToffoliCDPS (d : GenFam)
    (h : mainCliffordCDPS.decide d = true) :
    constToffoliCDPS.decide d = true := by
  change decideMainClifford d = true at h
  rw [decideMainClifford_eq] at h
  change isConstToffoli d = true
  unfold isConstToffoli
  apply sumBounds_isSome_of_all
  rw [List.all_eq_true]
  intro b hb
  exact noT_implies_tBound_isSome b (List.all_eq_true.mp h b hb)

/-- `mainExcitationCDPS` is subsumed by `constHadamardCDPS` on `GenFam`, because
    `.excSeq` blocks are finite unlooped sequences with constant Hadamard count. -/
theorem mainExcitationCDPS_subsumed_by_constHadamardCDPS (d : GenFam)
    (h : mainExcitationCDPS.decide d = true) :
    constHadamardCDPS.decide d = true := by
  change decideMainExcitation d = true at h
  rw [decideMainExcitation_eq] at h
  simp only [decideExcitationGenFam, Bool.and_eq_true] at h
  change isConstHadamard d = true
  unfold isConstHadamard
  apply sumBounds_isSome_of_all
  rw [List.all_eq_true]
  intro b hb
  have hex := List.all_eq_true.mp h.1 b hb
  cases b with
  | excSeq ops => simp [GenBlock.summ]
  | matchgateLoop _ _ | windowedLoop _ _ _ _ | stabSplitLoop _ _ _ | symSeq _ | rawLoop _ _ =>
    simp [GenBlock.isExcSeq] at hex

/-- Every family accepted by the old 4-pillar `fullPillarCDPS` is accepted by `mainPillarCDPS`. -/
theorem fullPillarCDPS_subsumed_by_mainPillarCDPS (d : GenFam)
    (h : fullPillarCDPS.decide d = true) :
    mainPillarCDPS.decide d = true := by
  rw [fullPillarCDPS_decide_eq_components] at h
  simp only [CDPS.union, Bool.or_eq_true] at h
  simp only [mainPillarCDPS, CDPS.union, Bool.or_eq_true,
    mainCutwidthCDPS_decide_eq, mainSymSubspaceCDPS_decide_eq,
    mainMatchgateCDPS_decide_eq, mainStabRankCDPS_decide_eq]
  rcases h with (((hc | hs) | hm) | hr)
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hc))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hs))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hr))))

/-- Concrete pure-Clifford witness: arbitrary-length Hadamard + CNOT loop on wire 0 and
    `lastAncilla`, accepted by `mainCliffordCDPS` and rejected by `fullPillarCDPS`. -/
def cliffordAllHDemo : GenFam where
  ancSpec := { coeff := 0, degree := 0, minConst := 2 }
  outputExpr := .const 0
  globalWires := []
  blocks :=
    [ .rawLoop { coeff := 1, degree := 1, minConst := 1 }
        [ .h (.loopPlus 0), .cnot (.loopPlus 0) .lastAncilla ] ]

/-- Concrete bounded-excitation (`≤ 2` modes) witness: two ancilla Hadamards, a `.ccz`
    coupling ancillas to `lastAncilla`, and an ancilla `.swap`. Accepted by
    `mainExcitationCDPS` and rejected by `fullPillarCDPS`. -/
def excitationDemo : GenFam where
  ancSpec := { coeff := 0, degree := 0, minConst := 3 }
  outputExpr := .const 0
  globalWires := []
  blocks :=
    [ .excSeq
        [ .h (.const 0)
        , .h (.const 1)
        , .ccz (.const 0) (.const 1) .lastAncilla
        , .swap (.const 0) (.const 1)
        ] ]

/-- `mainPillarCDPS` strictly extends `fullPillarCDPS`, witnessed by `cliffordAllHDemo`. -/
theorem mainPillarCDPS_strictly_extends_fullPillarCDPS :
    (∀ d, fullPillarCDPS.decide d = true → mainPillarCDPS.decide d = true) ∧
    (fullPillarCDPS.decide cliffordAllHDemo = false ∧
      mainPillarCDPS.decide cliffordAllHDemo = true) :=
  ⟨fullPillarCDPS_subsumed_by_mainPillarCDPS, rfl, by
    have hcl : decideMainClifford cliffordAllHDemo = true := by
      rw [decideMainClifford_eq]; rfl
    change (((((((decideMainCutwidth cliffordAllHDemo || decideMainSymSubspace cliffordAllHDemo) ||
      decideMainMatchgate cliffordAllHDemo) || decideMainStabRank cliffordAllHDemo) ||
      decideMainClifford cliffordAllHDemo) || decideMainExcitation cliffordAllHDemo) ||
      decideMainHeisenberg cliffordAllHDemo) || decideMainTreewidth cliffordAllHDemo) = true
    simp [hcl]⟩

/-- `mainPillarCDPS` also accepts `excitationDemo`, which `fullPillarCDPS` rejects. -/
theorem mainPillarCDPS_accepts_excitationDemo :
    fullPillarCDPS.decide excitationDemo = false ∧
    mainPillarCDPS.decide excitationDemo = true :=
  ⟨rfl, by
    have hex : decideMainExcitation excitationDemo = true := by
      rw [decideMainExcitation_eq]; rfl
    change (((((((decideMainCutwidth excitationDemo || decideMainSymSubspace excitationDemo) ||
      decideMainMatchgate excitationDemo) || decideMainStabRank excitationDemo) ||
      decideMainClifford excitationDemo) || decideMainExcitation excitationDemo) ||
      decideMainHeisenberg excitationDemo) || decideMainTreewidth excitationDemo) = true
    simp [hex]⟩

/-! ## 11. Wired Grand Union (`wiredMaxCDPS`) & Wired Front-Line Stack (`wiredFrontCDPS k w`) -/

/-- Grand union with `fullPillarCDPS` replaced by `mainPillarCDPS`. -/
def wiredMaxCDPS : CDPS :=
  (mainPillarCDPS.union widenedCDPS).union hFreeCDPS

/-- Exact subsumption: on `GenFam`, `wiredMaxCDPS` decides identically to `maxCDPS`. -/
theorem wiredMaxCDPS_decide_eq_maxCDPS (d : GenFam) :
    wiredMaxCDPS.decide d = maxCDPS.decide d := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    simp only [wiredMaxCDPS, CDPS.union, Bool.or_eq_true] at h
    simp only [maxCDPS, CDPS.union, Bool.or_eq_true]
    rcases h with (hm | hw) | hh
    · simp only [mainPillarCDPS, CDPS.union, Bool.or_eq_true,
        mainCutwidthCDPS_decide_eq, mainSymSubspaceCDPS_decide_eq,
        mainMatchgateCDPS_decide_eq, mainStabRankCDPS_decide_eq,
        mainHeisenbergCDPS_decide_eq_constToffoli,
        mainTreewidthCDPS_decide_eq_cutwidth] at hm
      rcases hm with (((((((hc | hs) | hmg) | hsr) | hcl) | hex) | hhe) | htw)
      · left; left; rw [fullPillarCDPS_decide_eq_components]; simp [CDPS.union, hc]
      · left; left; rw [fullPillarCDPS_decide_eq_components]; simp [CDPS.union, hs]
      · left; left; rw [fullPillarCDPS_decide_eq_components]; simp [CDPS.union, hmg]
      · left; left; rw [fullPillarCDPS_decide_eq_components]; simp [CDPS.union, hsr]
      · left; right
        have hct := mainCliffordCDPS_subsumed_by_constToffoliCDPS d hcl
        change decideWidenedCDP d = true
        simp [decideWidenedCDP, show isConstToffoli d = true from hct]
      · left; right
        have hch := mainExcitationCDPS_subsumed_by_constHadamardCDPS d hex
        change decideWidenedCDP d = true
        simp [decideWidenedCDP, show isConstHadamard d = true from hch]
      · left; right
        change decideWidenedCDP d = true
        simp [decideWidenedCDP, show isConstToffoli d = true from hhe]
      · left; left; rw [fullPillarCDPS_decide_eq_components]; simp [CDPS.union, htw]
    · exact Or.inl (Or.inr hw)
    · exact Or.inr hh
  · intro h
    simp only [maxCDPS, CDPS.union, Bool.or_eq_true] at h
    simp only [wiredMaxCDPS, CDPS.union, Bool.or_eq_true]
    rcases h with (hf | hw) | hh
    · exact Or.inl (Or.inl (fullPillarCDPS_subsumed_by_mainPillarCDPS d hf))
    · exact Or.inl (Or.inr hw)
    · exact Or.inr hh

/-- Helper: lift any `CDPS` across a semantically preserving `GenFam → GenFam` normalizer. -/
private def liftNormCDPS (norm : GenFam → GenFam)
    (hiff : ∀ d x, (norm d).inducedLang x ↔ d.inducedLang x) (S : CDPS) : CDPS where
  decide := fun d => S.decide (norm d)
  fragment := fun d => S.fragment (norm d)
  threshold := (2, 3)
  decide_iff_fragment := fun d => S.decide_iff_fragment (norm d)
  sound := fun d h => uniformP_of_iff (S.sound (norm d) h) (hiff d)
  bothWays := fun d hd => by
    have hdec : S.decide (norm d) = true := (S.decide_iff_fragment (norm d)).2 hd
    exact ⟨fun h => uniformP_of_iff (S.sound (norm d) h) (hiff d), fun _ => hdec⟩
  threshold_eq := rfl

/-- Wired front-line computable CDPS at peephole parameters `(k, w)`:
    replaces `maxCDPS` with `wiredMaxCDPS` at every rung of the normalized stack
    (base, pair-cancel, commute-cancel, `(k, w)`-peephole) unioned with `ambidextrousCDPS`. -/
def wiredFrontCDPS (k w : Nat) : CDPS :=
  let wNorm := liftNormCDPS normalizeGenFam normalizeGenFam_inducedLang_iff wiredMaxCDPS
  let wComm := liftNormCDPS commNormalizeGenFam commNormalizeGenFam_inducedLang_iff wiredMaxCDPS
  let wLad  := liftNormCDPS (peepholeNormGenFamK k w) (peepholeNormGenFamK_inducedLang_iff k w) wiredMaxCDPS
  ((((wiredMaxCDPS.union wNorm).union wComm).union wLad).union ambidextrousCDPS)

theorem wiredFrontCDPS_sound (k w : Nat) (d : GenFam)
    (h : (wiredFrontCDPS k w).decide d = true) :
    UniformP d.inducedLang :=
  (wiredFrontCDPS k w).sound d h

theorem wiredFrontCDPS_decides_uniformP_both_ways (k w : Nat) (d : GenFam)
    (hd : (wiredFrontCDPS k w).fragment d) :
    (wiredFrontCDPS k w).decide d = true ↔ UniformP d.inducedLang :=
  (wiredFrontCDPS k w).bothWays d hd

theorem wiredFrontCDPS_threshold (k w : Nat) : (wiredFrontCDPS k w).threshold = (2, 3) := rfl

/-- Pointwise equivalence: `wiredFrontCDPS k w` decides identically to `frontCDPS k w`. -/
theorem wiredFrontCDPS_decide_eq_frontCDPS (k w : Nat) (d : GenFam) :
    (wiredFrontCDPS k w).decide d = (frontCDPS k w).decide d := by
  simp only [wiredFrontCDPS, liftNormCDPS, frontCDPS, ladderUnion, ladderCDPS,
    commUnionCDPS, commNormCDPS, normUnionCDPS, normMaxCDPS, CDPS.union,
    wiredMaxCDPS_decide_eq_maxCDPS]

/-- **Universal escape transfers to `wiredFrontCDPS k w`:** for every `k, w`,
    `escapeFam (k + 1)` has exact parity language in `UniformP`, yet `wiredFrontCDPS k w`
    rejects it. -/
theorem wiredFrontCDPS_escape :
    ∀ k w : Nat, ∃ W : GenFam,
      (wiredFrontCDPS k w).decide W = false ∧
      UniformP W.inducedLang ∧
      (∃ x, W.inducedLang x) ∧ (∃ y, ¬ W.inducedLang y) := by
  intro k w
  obtain ⟨W, hrej, hup, hnt⟩ := frontCDPS_escape k w
  exact ⟨W, by rw [wiredFrontCDPS_decide_eq_frontCDPS]; exact hrej, hup, hnt⟩

/-- The forbidden inference "reject ⇒ ¬ UniformP" fails for `wiredFrontCDPS k w` at every `(k, w)`. -/
theorem not_wiredFrontCDPS_rejectImpliesNotUniformP :
    ∀ k w : Nat, ¬ RejectImpliesNotUniformP (wiredFrontCDPS k w) := by
  intro k w h
  obtain ⟨W, hrej, hup, _, _⟩ := wiredFrontCDPS_escape k w
  exact h W hrej hup

/-- `semanticMaxCDPS` accepts every family accepted by `wiredFrontCDPS k w`. -/
theorem semanticMaxCDPS_extends_wiredFrontCDPS (k w : Nat) (d : GenFam)
    (h : (wiredFrontCDPS k w).decide d = true) :
    semanticMaxCDPS.decide d = true := by
  rw [wiredFrontCDPS_decide_eq_frontCDPS] at h
  exact semanticMaxCDPS_extends_frontCDPS k w d h

/-- `semanticMaxCDPS` closes the `wiredFrontCDPS k w` escape for every `(k, w)`. -/
theorem semanticMaxCDPS_closes_wiredFrontCDPS_escape (k w : Nat) :
    (∀ d, (wiredFrontCDPS k w).decide d = true → semanticMaxCDPS.decide d = true) ∧
    ((wiredFrontCDPS k w).decide (escapeFam (k + 1)) = false ∧
      semanticMaxCDPS.decide (escapeFam (k + 1)) = true) := by
  obtain ⟨_, hrej, hacc⟩ := semanticMaxCDPS_closes_frontCDPS_escape k w
  exact ⟨semanticMaxCDPS_extends_wiredFrontCDPS k w,
    by rw [wiredFrontCDPS_decide_eq_frontCDPS]; exact hrej, hacc⟩

/-! ## 12. Kernel-Checked Demos for All 8 Wired Main Pillars -/

theorem demo_main_clifford : mainCliffordCDPS.decide cliffordAllHDemo = true := by
  change decideMainClifford cliffordAllHDemo = true
  rw [decideMainClifford_eq]; rfl

theorem demo_main_cutwidth : mainCutwidthCDPS.decide cwWindowDemo = true := by
  change decideMainCutwidth cwWindowDemo = true
  rw [decideMainCutwidth_eq]; rfl

theorem demo_main_excitation : mainExcitationCDPS.decide excitationDemo = true := by
  change decideMainExcitation excitationDemo = true
  rw [decideMainExcitation_eq]; rfl

theorem demo_main_heisenberg : mainHeisenbergCDPS.decide constToffoliInterleavedDemo = true := by
  change decideMainHeisenberg constToffoliInterleavedDemo = true
  rw [decideMainHeisenberg_eq]; rfl

theorem demo_main_matchgate : mainMatchgateCDPS.decide mgHouse4Demo = true := by
  change decideMainMatchgate mgHouse4Demo = true
  rw [decideMainMatchgate_eq]; rfl

theorem demo_main_stabRank : mainStabRankCDPS.decide stabRankDemo = true := by
  change decideMainStabRank stabRankDemo = true
  rw [decideMainStabRank_eq]; rfl

theorem demo_main_symSubspace : mainSymSubspaceCDPS.decide symSubspaceDemo = true := by
  change decideMainSymSubspace symSubspaceDemo = true
  rw [decideMainSymSubspace_eq]; rfl

theorem demo_main_treewidth : mainTreewidthCDPS.decide cwWindowDemo = true := by
  change decideMainTreewidth cwWindowDemo = true
  rw [decideMainTreewidth_eq]; rfl

theorem demo_wiredFront_escapeFam8 : (wiredFrontCDPS 7 3).decide (escapeFam 8) = false := by
  rw [wiredFrontCDPS_decide_eq_frontCDPS]
  exact demo_front_escapeFam8

#print axioms mainCliffordCDPS
#print axioms mainCutwidthCDPS
#print axioms mainExcitationCDPS
#print axioms mainHeisenbergCDPS
#print axioms mainMatchgateCDPS
#print axioms mainStabRankCDPS
#print axioms mainSymSubspaceCDPS
#print axioms mainTreewidthCDPS
#print axioms mainPillarCDPS
#print axioms mainPillarCDPS_sound
#print axioms mainPillarCDPS_decides_uniformP_both_ways
#print axioms mainPillarCDPS_strictly_extends_fullPillarCDPS
#print axioms mainPillarCDPS_accepts_excitationDemo
#print axioms wiredMaxCDPS_decide_eq_maxCDPS
#print axioms wiredFrontCDPS_sound
#print axioms wiredFrontCDPS_decides_uniformP_both_ways
#print axioms wiredFrontCDPS_decide_eq_frontCDPS
#print axioms wiredFrontCDPS_escape
#print axioms not_wiredFrontCDPS_rejectImpliesNotUniformP
#print axioms semanticMaxCDPS_closes_wiredFrontCDPS_escape

end FalsifierDSL
end PvsBQP
