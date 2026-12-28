import StabRankUniform
import CutwidthUniform
import MatchgateUniform
import SymSubspaceUniform
import HeisenbergUniform
import ExcitationUniform
import TreewidthUniform
import UniformPvsBQP

/-!
# Unified Seven-Pillar Classical-Simulation Frontier (`UnifiedFrontier`)

This module combines the seven P-uniform classical-simulation pillars (StabRank, Cutwidth,
Matchgate, SymSubspace, Heisenberg, Excitation, Treewidth) into a single `UniformP` capstone
and a cumulative residual that excludes all seven criteria simultaneously. The residual is
equivalent to `P_eq_BQP_uniform`, which remains open.

The existing `treewidthWitnessFamily` escapes Excitation but lies in `LogHeisenbergSplit`,
because its output wire is disjoint from the rest of the circuit. A refined witness connects
the output to a bounded component and separates `LogTreewidth` from all six other criteria.
As with the earlier witnesses, this is a separation between the formalized simulation criteria
on a family deciding the all-accept language.
-/

namespace PvsBQP
namespace UnifiedFrontier

open PvsBQP.StabRankCore PvsBQP.StabRankUniform
open PvsBQP.CutwidthCore PvsBQP.CutwidthUniform
open PvsBQP.MatchgateUniform PvsBQP.SymSubspaceUniform
open PvsBQP.HeisenbergCore PvsBQP.HeisenbergUniform
open PvsBQP.ExcitationUniform
open PvsBQP.TreewidthCore PvsBQP.TreewidthUniform
open PvsBQP.TableauToffoliCore PvsBQP.InterferenceAttack

/-! ## 1. Unified Seven-Pillar `UniformP` Capstone -/

/-- The family satisfies at least one of the seven classical-simulation criteria. -/
def InAnySevenPillar (f : QuantumFamily) : Prop :=
  LogStabSplit f ∨ LogCutwidth f ∨ IsMatchgateFamily f ∨ IsSymSubspaceFamily f ∨
    LogHeisenbergSplit f ∨ IsExcitationFamily f ∨ LogTreewidth f

/-- Every P-uniform polynomial-size deciding family in any of the seven pillars decides a
    language in `UniformP`. -/
theorem sevenPillar_in_uniformP {L : Language} {f : QuantumFamily}
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hDec : DecidesQuantum f L)
    (hAny : InAnySevenPillar f) :
    UniformP L := by
  rcases hAny with h | h | h | h | h | h | h
  · exact logStabSplit_in_uniformP hU hAnc hGates hDec h
  · exact logCutwidth_in_uniformP hU hAnc hGates hDec h
  · exact matchgate_in_uniformP hU hAnc hGates hDec h
  · exact symSubspace_in_uniformP hU hAnc hGates hDec h
  · exact heisenberg_in_uniformP hU hAnc hGates hDec h
  · exact excitation_in_uniformP hU hAnc hGates hDec h
  · exact treewidth_in_uniformP hU hAnc hGates hDec h

/-- The same capstone after `normalizeConeTableau`. -/
theorem normalizeConeTableau_sevenPillar_in_uniformP {L : Language} {f : QuantumFamily}
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hDec : DecidesQuantum f L)
    (hAny : InAnySevenPillar (fun n => normalizeConeTableau (f n))) :
    UniformP L := by
  rcases hAny with h | h | h | h | h | h | h
  · exact normalizeConeTableau_logStabSplit_in_uniformP hU hAnc hGates hDec h
  · exact normalizeConeTableau_logCutwidth_in_uniformP hU hAnc hGates hDec h
  · exact normalizeConeTableau_matchgate_in_uniformP hU hAnc hGates hDec h
  · exact normalizeConeTableau_symSubspace_in_uniformP hU hAnc hGates hDec h
  · exact normalizeConeTableau_heisenberg_in_uniformP hU hAnc hGates hDec h
  · exact normalizeConeTableau_excitation_in_uniformP hU hAnc hGates hDec h
  · exact normalizeConeTableau_treewidth_in_uniformP hU hAnc hGates hDec h

/-! ## 2. Cumulative Seven-Pillar Open Residual -/

/-- **Open residual:** every P-uniform polynomial-size deciding family whose normalization
    escapes all seven classical-simulation pillars (and the earlier `SplitLogToffoli` and
    `LogHadamard` criteria) admits an equivalent `SplitLogToffoli` family.
    This statement is not proved here. -/
def AllSevenCoreCompressionOpen : Prop :=
  ∀ (L : Language) (f : QuantumFamily),
    PUniformQuantum f →
    PolyBounded (fun n => (f n).ancillas) →
    PolyBounded (fun n => (f n).gates.length) →
    DecidesQuantum f L →
    ¬ SplitLogToffoli (fun n => normalizeConeTableau (f n)) →
    ¬ LogHadamard (fun n => normalizeConeTableau (f n)) →
    ¬ LogStabSplit (fun n => normalizeConeTableau (f n)) →
    ¬ LogCutwidth (fun n => normalizeConeTableau (f n)) →
    ¬ IsMatchgateFamily (fun n => normalizeConeTableau (f n)) →
    ¬ IsSymSubspaceFamily (fun n => normalizeConeTableau (f n)) →
    ¬ LogHeisenbergSplit (fun n => normalizeConeTableau (f n)) →
    ¬ IsExcitationFamily (fun n => normalizeConeTableau (f n)) →
    ¬ LogTreewidth (fun n => normalizeConeTableau (f n)) →
    ∃ f' : QuantumFamily,
      PUniformQuantum f' ∧
      PolyBounded (fun n => (f' n).ancillas) ∧
      PolyBounded (fun n => (f' n).gates.length) ∧
      DecidesQuantum f' L ∧
      SplitLogToffoli f'

private theorem compress_of_uniformP {L : Language} (h : UniformP L) :
    ∃ f' : QuantumFamily,
      PUniformQuantum f' ∧
      PolyBounded (fun n => (f' n).ancillas) ∧
      PolyBounded (fun n => (f' n).gates.length) ∧
      DecidesQuantum f' L ∧
      SplitLogToffoli f' := by
  obtain ⟨g, hU, hA, hG, hD, hH⟩ := uniformP_hfree_family h
  exact ⟨g, hU, hA, hG, hD, splitLogToffoli_of_hFree hH⟩

/-- The cumulative residual is equivalent to the symmetric-subspace residual. -/
theorem allSevenCoreCompression_iff_symSubspaceCoreCompression :
    AllSevenCoreCompressionOpen ↔ SymSubspaceCoreCompressionOpen := by
  classical
  constructor
  · intro hCore L f hunif hanc hsz hdec hSplit hLogH hLogS hCut hMG hSym
    by_cases hAny : InAnySevenPillar (fun n => normalizeConeTableau (f n))
    · exact compress_of_uniformP
        (normalizeConeTableau_sevenPillar_in_uniformP hunif hanc hsz hdec hAny)
    · exact hCore L f hunif hanc hsz hdec hSplit hLogH hLogS hCut hMG hSym
        (fun h => hAny (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
        (fun h => hAny (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
        (fun h => hAny (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))
  · intro hSym L f hunif hanc hsz hdec hSplit hLogH hLogS hCut hMG hNotSym _ _ _
    exact hSym L f hunif hanc hsz hdec hSplit hLogH hLogS hCut hMG hNotSym

/-- The cumulative residual is equivalent to the treewidth residual. -/
theorem allSevenCoreCompression_iff_treewidthCoreCompression :
    AllSevenCoreCompressionOpen ↔ TreewidthCoreCompressionOpen :=
  allSevenCoreCompression_iff_symSubspaceCoreCompression.trans
    treewidthCoreCompression_iff_symSubspaceCoreCompression.symm

/-- The cumulative residual is equivalent to the excitation residual. -/
theorem allSevenCoreCompression_iff_excitationCoreCompression :
    AllSevenCoreCompressionOpen ↔ ExcitationCoreCompressionOpen :=
  allSevenCoreCompression_iff_symSubspaceCoreCompression.trans
    excitationCoreCompression_iff_symSubspaceCoreCompression.symm

/-- The cumulative residual is equivalent to the Heisenberg residual. -/
theorem allSevenCoreCompression_iff_heisenbergCoreCompression :
    AllSevenCoreCompressionOpen ↔ HeisenbergCoreCompressionOpen :=
  allSevenCoreCompression_iff_symSubspaceCoreCompression.trans
    heisenbergCoreCompression_iff_symSubspaceCoreCompression.symm

/-- The cumulative residual is equivalent to uniform `P = BQP`; both remain open. -/
theorem allSevenCoreCompression_iff_P_eq_BQP :
    AllSevenCoreCompressionOpen ↔ P_eq_BQP_uniform :=
  allSevenCoreCompression_iff_symSubspaceCoreCompression.trans
    symSubspaceCoreCompression_iff_P_eq_BQP

/-! ## 3. The Existing Treewidth Witness: Excitation and Heisenberg -/

private theorem hp_cons {m : Nat} (g : QGate m) (rest : List (QGate m)) (obs : PauliObs m) :
    heisenbergProp (g :: rest) obs =
      ((heisenbergStep g (heisenbergProp rest obs).1).1,
       (heisenbergProp rest obs).2 + (heisenbergStep g (heisenbergProp rest obs).1).2) := by
  simp only [heisenbergProp]

private theorem hp_append {m : Nat} (g1 g2 : List (QGate m)) (obs : PauliObs m) :
    heisenbergProp (g1 ++ g2) obs =
      ((heisenbergProp g1 (heisenbergProp g2 obs).1).1,
       (heisenbergProp g2 obs).2 + (heisenbergProp g1 (heisenbergProp g2 obs).1).2) := by
  induction g1 with
  | nil => simp [heisenbergProp]
  | cons g rest ih =>
    simp only [List.cons_append, hp_cons, ih]
    congr 1
    omega

private theorem hp_mono_append {m : Nat} (g1 g2 : List (QGate m)) (obs : PauliObs m) :
    (heisenbergProp g2 obs).2 ≤ (heisenbergProp (g1 ++ g2) obs).2 := by
  rw [hp_append]
  exact Nat.le_add_right _ _

/-- A Pauli term supported only on wire `o`, with no `X` component. -/
private def ZOnly {m : Nat} (o : Fin m) (p : Pauli m) : Prop :=
  (∀ i, p.x i = false) ∧ (∀ i, i ≠ o → p.z i = false)

private theorem zonly_step {m : Nat} (o : Fin m) (g : QGate m)
    (hg : ∀ w, CutwidthCore.gateTouches w g = true →
      w ≠ o ∨ ∃ t, g = QGate.x t)
    (obs : PauliObs m) (hobs : ∀ term ∈ obs, ZOnly o term.2) :
    (∀ term ∈ (heisenbergStep g obs).1, ZOnly o term.2) ∧
      (heisenbergStep g obs).2 = 0 := by
  have hcomm : isActiveToffoli g obs = false := by
    cases g with
    | x t => rfl
    | cnot c t h => rfl
    | h t => rfl
    | toffoli a b t ha hb =>
      have hao : a ≠ o := by
        rcases hg a (by simp [CutwidthCore.gateTouches]) with h | ⟨_, h⟩
        · exact h
        · cases h
      have hbo : b ≠ o := by
        rcases hg b (by simp [CutwidthCore.gateTouches]) with h | ⟨_, h⟩
        · exact h
        · cases h
      have hto : t ≠ o := by
        rcases hg t (by simp [CutwidthCore.gateTouches]) with h | ⟨_, h⟩
        · exact h
        · cases h
      simp only [isActiveToffoli]
      have hany : obs.any (fun term => !toffoliCommutesPauli a b t term.2) = false := by
        apply List.any_eq_false.mpr
        intro term ht
        obtain ⟨hx, hz⟩ := hobs term ht
        simp [toffoliCommutesPauli, hx, hz t hto]
      simp [hany]
  unfold heisenbergStep
  simp only [hcomm, Bool.false_eq_true, ↓reduceIte]
  refine ⟨?_, trivial⟩
  intro term ht
  obtain ⟨old, hold, rfl⟩ := List.mem_map.mp ht
  obtain ⟨hx, hz⟩ := hobs old hold
  cases g with
  | x t =>
    exact ⟨hx, hz⟩
  | h t =>
    have hto : t ≠ o := by
      rcases hg t (by simp [CutwidthCore.gateTouches]) with h | ⟨_, h⟩
      · exact h
      · cases h
    constructor
    · intro i
      simp only [heisenbergCliffordStep, conjGate]
      split
      · exact hz t hto
      · exact hx i
    · intro i hi
      simp only [heisenbergCliffordStep, conjGate]
      split
      · exact hx t
      · exact hz i hi
  | cnot c t h =>
    have hto : t ≠ o := by
      rcases hg t (by simp [CutwidthCore.gateTouches]) with h' | ⟨_, h'⟩
      · exact h'
      · cases h'
    constructor
    · intro i
      simp only [heisenbergCliffordStep, conjGate]
      split <;> simp [hx]
    · intro i hi
      simp only [heisenbergCliffordStep, conjGate]
      split
      · rename_i hic
        subst hic
        simp [hz i hi, hz t hto]
      · exact hz i hi
  | toffoli a b t ha hb =>
    have hto : t ≠ o := by
      rcases hg t (by simp [CutwidthCore.gateTouches]) with h' | ⟨_, h'⟩
      · exact h'
      · cases h'
    simp only [heisenbergCliffordStep]
    split
    · constructor
      · intro i
        simp only [conjGate]
        split <;> simp [hx]
      · intro i hi
        simp only [conjGate]
        split
        · rename_i hia
          subst hia
          simp [hz i hi, hz t hto]
        · exact hz i hi
    · exact ⟨hx, hz⟩

private theorem zonly_prop {m : Nat} (o : Fin m) (gs : List (QGate m))
    (hg : ∀ g ∈ gs, ∀ w, CutwidthCore.gateTouches w g = true →
      w ≠ o ∨ ∃ t, g = QGate.x t) :
    ∀ obs : PauliObs m, (∀ term ∈ obs, ZOnly o term.2) →
      (∀ term ∈ (heisenbergProp gs obs).1, ZOnly o term.2) ∧
      (heisenbergProp gs obs).2 = 0 := by
  induction gs with
  | nil => intro obs h; exact ⟨h, rfl⟩
  | cons g rest ih =>
    intro obs h
    obtain ⟨h1, h2⟩ := ih (fun g' hg' => hg g' (List.mem_cons_of_mem _ hg')) obs h
    obtain ⟨h3, h4⟩ := zonly_step o g (hg g (by simp)) _ h1
    rw [hp_cons]
    exact ⟨h3, by simp [h2, h4]⟩

private theorem mid_touches (n : Nat) :
    ∀ k (g : QGate (n + (n + 6))),
      g ∈ cutwidthWitnessBlock (m := n + (n + 6)) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
        (by intro h; cases h) (by intro h; cases h) k →
      ∀ w, CutwidthCore.gateTouches w g = true → w.val < 3 := by
  intro k
  induction k with
  | zero => intro g h; cases h
  | succ k ih =>
    intro g hg w hw
    simp only [cutwidthWitnessBlock, List.mem_cons] at hg
    rcases hg with rfl | rfl | rfl | hg
    · simp only [CutwidthCore.gateTouches, decide_eq_true_eq] at hw
      subst hw; simp
    · simp only [CutwidthCore.gateTouches, decide_eq_true_eq] at hw
      subst hw; simp
    · simp only [CutwidthCore.gateTouches, Bool.or_eq_true, decide_eq_true_eq] at hw
      rcases hw with (rfl | rfl) | rfl <;> simp
    · exact ih g hg w hw

/-- The original treewidth witness has zero active Heisenberg splits: its output wire `3`
    is only touched by the final `X` gate. -/
theorem treewidthWitnessFamily_heisenbergActiveSplits (n : Nat) :
    heisenbergActiveSplits (treewidthWitnessFamily n) = 0 := by
  unfold heisenbergActiveSplits
  apply (zonly_prop (treewidthWitnessFamily n).output (treewidthWitnessFamily n).gates ?_ _ ?_).2
  · intro g hg w hw
    have hg' : g ∈ twPhaseGates n ++
        cutwidthWitnessBlock (m := n + (n + 6)) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
          (by intro h; cases h) (by intro h; cases h) (n + 2) ++
        twPhaseGates n ++ [QGate.x ⟨3, by omega⟩] := hg
    rcases List.mem_append.mp hg' with hg' | hx
    rotate_right
    · exact Or.inr ⟨_, List.mem_singleton.mp hx⟩
    rcases List.mem_append.mp hg' with hg' | h3
    rotate_right
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h3
      simp only [CutwidthCore.gateTouches, decide_eq_true_eq] at hw
      subst hw
      left; intro he
      have hv := congrArg Fin.val he
      change 4 + i.val = 3 at hv
      omega
    rcases List.mem_append.mp hg' with h | h
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
      simp only [CutwidthCore.gateTouches, decide_eq_true_eq] at hw
      subst hw
      left; intro he
      have hv := congrArg Fin.val he
      change 4 + i.val = 3 at hv
      omega
    · left; intro he
      have hlt := mid_touches n (n + 2) g h w hw
      have hv := congrArg Fin.val he
      change _ = 3 at hv
      omega
  · intro term ht
    have he := List.mem_singleton.mp ht
    subst he
    constructor
    · intro i; rfl
    · intro i hi
      simp [pauliZ, hi]

/-- The original treewidth witness is covered by the Heisenberg pillar. -/
theorem treewidthWitnessFamily_logHeisenbergSplit :
    LogHeisenbergSplit treewidthWitnessFamily :=
  ⟨0, 0, fun n => by rw [treewidthWitnessFamily_heisenbergActiveSplits]; omega⟩

private theorem exc_reverse_head {m : Nat} :
    ∀ ops : List (ExcitationCore.ExcOp m),
      (ExcitationCore.opsGates ops).reverse = [] ∨
      ∃ g rest, (ExcitationCore.opsGates ops).reverse = g :: rest ∧
        ((∃ q, g = QGate.h q) ∨ (∃ a b h, g = QGate.cnot a b h)) := by
  intro ops
  induction ops with
  | nil => exact Or.inl rfl
  | cons op rest ih =>
    simp only [ExcitationCore.opsGates, List.reverse_append]
    rcases ih with h | ⟨g, r, h, hg⟩
    · rw [h, List.nil_append]
      cases op with
      | z q => exact Or.inr ⟨_, _, rfl, Or.inl ⟨q, rfl⟩⟩
      | cz a b hab => exact Or.inr ⟨_, _, rfl, Or.inl ⟨b, rfl⟩⟩
      | ccz a b c h1 h2 => exact Or.inr ⟨_, _, rfl, Or.inl ⟨c, rfl⟩⟩
      | swap a b hab => exact Or.inr ⟨_, _, rfl, Or.inr ⟨a, b, hab, rfl⟩⟩
      | h q => exact Or.inr ⟨_, _, rfl, Or.inl ⟨q, rfl⟩⟩
    · rw [h]
      exact Or.inr ⟨g, _, rfl, hg⟩

private theorem exc_last {m : Nat}
    (ops : List (ExcitationCore.ExcOp m)) (pre : List (QGate m)) (g : QGate m)
    (h : ExcitationCore.opsGates ops = pre ++ [g]) :
    (∃ q, g = QGate.h q) ∨ (∃ a b h, g = QGate.cnot a b h) := by
  have hr := exc_reverse_head ops
  rw [h] at hr
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append] at hr
  rcases hr with hr | ⟨g', rest, hr, hg⟩
  · cases hr
  · cases hr
    exact hg

private theorem not_excitation_of_last {n : Nat} (c : QuantumCircuit n)
    (pre : List (QGate (n + c.ancillas))) (g : QGate (n + c.ancillas))
    (hc : c.gates = pre ++ [g])
    (hg : (∃ q, g = QGate.x q) ∨ (∃ a b t h1 h2, g = QGate.toffoli a b t h1 h2)) :
    ¬ ExcitationCore.IsExcitationCircuit c := by
  rintro ⟨ops, hgates, _⟩
  have hl := exc_last ops pre g (hgates.symm.trans hc)
  rcases hg with ⟨q, rfl⟩ | ⟨a, b, t, h1, h2, rfl⟩ <;>
    rcases hl with ⟨_, h⟩ | ⟨_, _, _, h⟩ <;> cases h

/-- The original treewidth witness is not an excitation circuit, because it ends with a bare
    `X` gate, whereas every canonical excitation operation ends with a Hadamard or a CNOT. -/
theorem treewidthWitnessFamily_not_excitation (n : Nat) :
    ¬ ExcitationCore.IsExcitationCircuit (treewidthWitnessFamily n) := by
  exact not_excitation_of_last (treewidthWitnessFamily n) _ _ rfl (Or.inl ⟨_, rfl⟩)

/-- The original treewidth witness escapes the excitation pillar. -/
theorem treewidthWitnessFamily_not_isExcitationFamily :
    ¬ IsExcitationFamily treewidthWitnessFamily :=
  fun h => treewidthWitnessFamily_not_excitation 0 (h 0)

/-! ## 4. Refined Witness Connecting the Output to the Core -/

/-- The Toffoli gate with controls `0, 1` and target equal to the output wire `3`. -/
def sextupleToffoli (n : Nat) : QGate (n + (n + 6)) :=
  .toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨3, by omega⟩
    (by intro h; cases h) (by intro h; cases h)

/-- `k` pairs of cancelling Toffoli gates targeting the output wire. -/
def sextuplePairs (n : Nat) : Nat → List (QGate (n + (n + 6)))
  | 0 => []
  | k + 1 => sextupleToffoli n :: sextupleToffoli n :: sextuplePairs n k

/-- Gate list of the original witness, with its wire count made explicit. -/
def originalTreewidthGates (n : Nat) : List (QGate (n + (n + 6))) :=
  (treewidthWitnessFamily n).gates

/-- **Sextuple-separation witness family.** Append `n + 2` cancelling pairs of
    `Toffoli(0, 1, 3)` to `treewidthWitnessFamily n`. The appended gates preserve the entire
    quantum state, while connecting output wire `3` to the core wires `0, 1, 2`. -/
def treewidthSextupleWitnessFamily (n : Nat) : QuantumCircuit n where
  ancillas := n + 6
  gates := originalTreewidthGates n ++ sextuplePairs n (n + 2)
  output := ⟨3, by omega⟩

/-- Language decided by `treewidthSextupleWitnessFamily` (all-accept). -/
def treewidthSextupleWitnessLang : Language := fun _ => True

private theorem sextuplePairs_length (n k : Nat) : (sextuplePairs n k).length = 2 * k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [sextuplePairs, List.length_cons, ih]; omega

/-- Gate count of the refined witness. -/
theorem treewidthSextupleWitnessFamily_gates_length (n : Nat) :
    (treewidthSextupleWitnessFamily n).gates.length = 7 * n + 15 := by
  change (originalTreewidthGates n ++ sextuplePairs n (n + 2)).length = _
  rw [List.length_append, sextuplePairs_length]
  have h : (originalTreewidthGates n).length = 5 * n + 11 :=
    treewidthWitnessFamily_gates_length n
  omega

/-- The refined witness has polynomially many ancillas and gates. -/
theorem treewidthSextupleWitnessFamily_poly :
    PolyBounded (fun n => (treewidthSextupleWitnessFamily n).ancillas) ∧
    PolyBounded (fun n => (treewidthSextupleWitnessFamily n).gates.length) := by
  constructor
  · exact ⟨6, 1, fun n => by
      change n + 6 ≤ 6 * (n + 1) ^ 1
      rw [Nat.pow_one]; omega⟩
  · exact ⟨15, 1, fun n => by
      dsimp only; rw [treewidthSextupleWitnessFamily_gates_length, Nat.pow_one]; omega⟩

/-! ### 4.1 Constant Treewidth `≤ 4` -/

private def sxComp (n : Nat) (w : Fin (n + (n + 6))) : Nat :=
  if w.val < 4 then 0 else w.val

private def sxGateComp {n : Nat} (g : QGate (n + (n + 6))) : Nat :=
  match g with
  | .x t => sxComp n t
  | .cnot _ t _ => sxComp n t
  | .toffoli _ _ t _ _ => sxComp n t
  | .h t => sxComp n t

private theorem sextuplePairs_mem (n k : Nat) (g : QGate (n + (n + 6)))
    (hg : g ∈ sextuplePairs n k) : g = sextupleToffoli n := by
  induction k with
  | zero => cases hg
  | succ k ih =>
    simp only [sextuplePairs, List.mem_cons] at hg
    rcases hg with h | h | h
    · exact h
    · exact h
    · exact ih h

private theorem sx_gate_local (n : Nat) :
    ∀ g ∈ (treewidthSextupleWitnessFamily n).gates,
      ∀ w : Fin (n + (n + 6)), CutwidthCore.gateTouches w g = true →
        sxComp n w = sxGateComp g := by
  intro g hg w hw
  change g ∈ originalTreewidthGates n ++ sextuplePairs n (n + 2) at hg
  rcases List.mem_append.mp hg with hg | hg
  · change g ∈ twPhaseGates n ++
        cutwidthWitnessBlock (m := n + (n + 6)) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
          (by intro h; cases h) (by intro h; cases h) (n + 2) ++
        twPhaseGates n ++ [QGate.x ⟨3, by omega⟩] at hg
    have hphase : g ∈ twPhaseGates n → sxComp n w = sxGateComp g := by
      intro h
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
      simp only [CutwidthCore.gateTouches, decide_eq_true_eq] at hw
      subst hw; rfl
    rcases List.mem_append.mp hg with hg | hg
    · rcases List.mem_append.mp hg with hg | hg
      · rcases List.mem_append.mp hg with hg | hg
        · exact hphase hg
        · have hw3 := mid_touches n (n + 2) g hg w hw
          have htarget : ∀ k (g' : QGate (n + (n + 6))),
              g' ∈ cutwidthWitnessBlock (m := n + (n + 6)) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
                (by intro h; cases h) (by intro h; cases h) k →
              sxGateComp g' = 0 := by
            intro k
            induction k with
            | zero => intro g' h; cases h
            | succ k ih =>
              intro g' h
              simp only [cutwidthWitnessBlock, List.mem_cons] at h
              rcases h with rfl | rfl | rfl | h
              · rfl
              · rfl
              · rfl
              · exact ih g' h
          rw [htarget _ g hg]
          unfold sxComp
          have : w.val < 4 := by omega
          simp [this]
      · exact hphase hg
    · have he := List.mem_singleton.mp hg
      subst he
      simp only [CutwidthCore.gateTouches, decide_eq_true_eq] at hw
      subst hw; rfl
  · have he := sextuplePairs_mem n (n + 2) g hg
    subst he
    simp only [sextupleToffoli, CutwidthCore.gateTouches, Bool.or_eq_true, decide_eq_true_eq] at hw
    rcases hw with (rfl | rfl) | rfl <;> rfl

private theorem sx_owner_comp (n : Nat) :
    ∀ t (w1 w2 : Fin (n + (n + 6))) (s : Nat),
      ownerAt (treewidthSextupleWitnessFamily n) t w1 = some s →
      ownerAt (treewidthSextupleWitnessFamily n) t w2 = some s →
      sxComp n w1 = sxComp n w2 := by
  intro t
  induction t with
  | zero => intro _ _ _ h1; simp [ownerAt] at h1
  | succ t ih =>
    intro w1 w2 s h1 h2
    simp only [ownerAt] at h1 h2
    cases hg : (treewidthSextupleWitnessFamily n).gates[t]? with
    | none => simp [hg] at h1 h2; exact ih w1 w2 s h1 h2
    | some g =>
      simp only [hg] at h1 h2
      have hgMem : g ∈ (treewidthSextupleWitnessFamily n).gates := List.mem_of_getElem? hg
      have hloc := sx_gate_local n g hgMem
      have hstep : ∀ w, stepOwner (treewidthSextupleWitnessFamily n) t
          (ownerAt (treewidthSextupleWitnessFamily n) t) g w = some s →
          (s = t ∧ sxComp n w = sxGateComp g) ∨
          (s ≠ t ∧ ownerAt (treewidthSextupleWitnessFamily n) t w = some s) := by
        intro w hw
        unfold stepOwner at hw
        by_cases hwp : stepWorkPred (ownerAt (treewidthSextupleWitnessFamily n) t) g w = true
        · simp only [hwp, ↓reduceIte] at hw
          split at hw
          · cases hw
            left; refine ⟨rfl, ?_⟩
            unfold stepWorkPred at hwp
            rcases Bool.or_eq_true _ _ |>.mp hwp with htouch | hpar
            · exact hloc w htouch
            · cases ho : ownerAt (treewidthSextupleWitnessFamily n) t w with
              | none => simp [ho] at hpar
              | some p =>
                simp only [ho] at hpar
                obtain ⟨u, htu, hou⟩ := (mem_stepParents_iff _ g p).mp (List.elem_iff.mp hpar)
                exact (ih w u p ho hou).trans (hloc u htu)
          · cases hw
        · simp only [Bool.not_eq_true] at hwp
          simp only [hwp, Bool.false_eq_true, ↓reduceIte] at hw
          have hlt := ownerAt_lt (treewidthSextupleWitnessFamily n) t w s hw
          exact Or.inr ⟨by omega, hw⟩
      rcases hstep w1 h1 with ⟨rfl, hc1⟩ | ⟨hne1, ho1⟩
      · rcases hstep w2 h2 with ⟨_, hc2⟩ | ⟨hne2, _⟩
        · exact hc1.trans hc2.symm
        · exact False.elim (hne2 rfl)
      · rcases hstep w2 h2 with ⟨rfl, _⟩ | ⟨_, ho2⟩
        · exact False.elim (hne1 rfl)
        · exact ih w1 w2 s ho1 ho2

/-- **Constant treewidth bound:** the refined witness has treewidth at most `4`. -/
theorem treewidthSextupleWitnessFamily_treewidth_le (n : Nat) :
    treewidth (treewidthSextupleWitnessFamily n) ≤ 4 := by
  apply treewidth_le_of_forall
  intro t _
  unfold workBagAt
  cases hg : (treewidthSextupleWitnessFamily n).gates[t]? with
  | none => simp
  | some g =>
    have hgMem : g ∈ (treewidthSextupleWitnessFamily n).gates := List.mem_of_getElem? hg
    have hloc := sx_gate_local n g hgMem
    have hcomp : ∀ w ∈ stepWorkBag (ownerAt (treewidthSextupleWitnessFamily n) t) g,
        sxComp n w = sxGateComp g := by
      intro w hw
      simp only [stepWorkBag, List.mem_filter] at hw
      have hwp := hw.2
      unfold stepWorkPred at hwp
      rcases Bool.or_eq_true _ _ |>.mp hwp with htouch | hpar
      · exact hloc w htouch
      · cases ho : ownerAt (treewidthSextupleWitnessFamily n) t w with
        | none => simp [ho] at hpar
        | some p =>
          simp only [ho] at hpar
          obtain ⟨u, htu, hou⟩ := (mem_stepParents_iff _ g p).mp (List.elem_iff.mp hpar)
          exact (sx_owner_comp n t w u p ho hou).trans (hloc u htu)
    have hnd : (stepWorkBag (ownerAt (treewidthSextupleWitnessFamily n) t) g).Nodup :=
      (List.nodup_finRange _).filter _
    by_cases h0 : sxGateComp g = 0
    · let S : List (Fin (n + (treewidthSextupleWitnessFamily n).ancillas)) :=
        [⟨0, by dsimp [treewidthSextupleWitnessFamily]; omega⟩,
         ⟨1, by dsimp [treewidthSextupleWitnessFamily]; omega⟩,
         ⟨2, by dsimp [treewidthSextupleWitnessFamily]; omega⟩,
         ⟨3, by dsimp [treewidthSextupleWitnessFamily]; omega⟩]
      have hsub : ∀ w ∈ stepWorkBag (ownerAt (treewidthSextupleWitnessFamily n) t) g, w ∈ S := by
        intro w hw
        have hc := (hcomp w hw).trans h0
        unfold sxComp at hc
        by_cases hlt : w.val < 4
        · have : w.val = 0 ∨ w.val = 1 ∨ w.val = 2 ∨ w.val = 3 := by omega
          simp only [S, List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff]
          exact this
        · simp [hlt] at hc; omega
      exact List.Nodup.length_le_of_subset hnd hsub
    · have hge : sxGateComp g < n + (treewidthSextupleWitnessFamily n).ancillas := by
        have hlt_u : ∀ u : Fin (n + (n + 6)), sxComp n u < n + (n + 6) := fun u => by
          unfold sxComp; split <;> have := u.isLt <;> omega
        cases g with
        | x u | cnot _ u _ | toffoli _ _ u _ _ | h u => exact hlt_u u
      let S : List (Fin (n + (treewidthSextupleWitnessFamily n).ancillas)) := [⟨sxGateComp g, hge⟩]
      have hsub : ∀ w ∈ stepWorkBag (ownerAt (treewidthSextupleWitnessFamily n) t) g, w ∈ S := by
        intro w hw
        have hc := (hcomp w hw)
        unfold sxComp at hc
        by_cases hlt : w.val < 4
        · simp [hlt] at hc; exact False.elim (h0 hc.symm)
        · simp only [hlt, ↓reduceIte] at hc
          simp only [S, List.mem_singleton, Fin.ext_iff]
          exact hc
      exact Nat.le_trans (List.Nodup.length_le_of_subset hnd hsub) (by simp [S])

/-- The refined witness lies in `LogTreewidth`. -/
theorem treewidthSextupleWitnessFamily_logTreewidth :
    LogTreewidth treewidthSextupleWitnessFamily :=
  ⟨0, 4, fun n => by simpa using treewidthSextupleWitnessFamily_treewidth_le n⟩

/-! ### 4.2 Correctness -/

private theorem toffoli_double {m : Nat} (a b t : Fin m) (ha : a ≠ t) (hb : b ≠ t)
    (st : QState m) :
    applyQGate (.toffoli a b t ha hb) (applyQGate (.toffoli a b t ha hb) st) = st := by
  cases st with
  | mk amp had =>
    simp only [applyQGate, QState.mk.injEq, and_true]
    funext bs
    have fa : (bs.flip t).get a = bs.get a := Bits.get_set_ne bs (Ne.symm ha) _
    have fb : (bs.flip t).get b = bs.get b := Bits.get_set_ne bs (Ne.symm hb) _
    by_cases hc : (bs.get a && bs.get b) = true
    · simp only [hc, fa, fb, ↓reduceIte, Bits.flip_flip]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]

private theorem sextupleToffoli_double (n : Nat) (st : QState (n + (n + 6))) :
    applyQGate (sextupleToffoli n) (applyQGate (sextupleToffoli n) st) = st :=
  toffoli_double _ _ _ _ _ st

private theorem sextuplePairs_eval (n k : Nat) (st : QState (n + (n + 6))) :
    evalQGates (sextuplePairs n k) st = st := by
  induction k generalizing st with
  | zero => rfl
  | succ k ih =>
    change evalQGates (sextuplePairs n k)
      (applyQGate (sextupleToffoli n) (applyQGate (sextupleToffoli n) st)) = st
    rw [sextupleToffoli_double, ih]

/-- The refined witness produces exactly the same state as the original witness. -/
theorem treewidthSextupleWitnessFamily_run (x : List Bool) :
    runQuantum (treewidthSextupleWitnessFamily x.length) (Bits.ofList x) =
      runQuantum (treewidthWitnessFamily x.length) (Bits.ofList x) := by
  change evalQGates (originalTreewidthGates x.length ++ sextuplePairs x.length (x.length + 2))
      (basisState ((Bits.ofList x).padZeros (x.length + 6))) = _
  rw [show ∀ (g1 g2 : List (QGate (x.length + (x.length + 6)))) (st : QState _),
      evalQGates (g1 ++ g2) st = evalQGates g2 (evalQGates g1 st) from
      fun g1 g2 st => List.foldl_append ..]
  exact sextuplePairs_eval _ _ _

/-- The refined witness decides the all-accept language. -/
theorem treewidthSextupleWitnessFamily_decides :
    DecidesQuantum treewidthSextupleWitnessFamily treewidthSextupleWitnessLang := by
  intro x
  rw [treewidthSextupleWitnessFamily_run x]
  exact treewidthWitnessFamily_decides x

/-! ### 4.3 Escapes Stabilizer Rank and Cutwidth -/

private theorem sx_toffoliCount_append {m : Nat} (g1 g2 : List (QGate m)) :
    toffoliCount (g1 ++ g2) = toffoliCount g1 + toffoliCount g2 := by
  induction g1 with
  | nil => simp [toffoliCount]
  | cons g r ih => cases g <;> simp [toffoliCount, ih] <;> omega

private theorem sx_hCountOn_append {m : Nat} (w : Fin m) (g1 g2 : List (QGate m)) :
    hCountOn w (g1 ++ g2) = hCountOn w g1 + hCountOn w g2 := by
  induction g1 with
  | nil => simp [hCountOn]
  | cons g r ih => cases g <;> simp [hCountOn, ih] <;> omega

private theorem sx_pairs_counts (n k : Nat) :
    toffoliCount (sextuplePairs n k) = 2 * k ∧
    (∀ w, hCountOn w (sextuplePairs n k) = 0) ∧
    (∀ w, isToffoliControl w (sextuplePairs n k) = true →
      w = ⟨0, by omega⟩ ∨ w = ⟨1, by omega⟩) := by
  induction k with
  | zero => simp [sextuplePairs, toffoliCount, hCountOn, isToffoliControl]
  | succ k ih =>
    refine ⟨?_, ?_, ?_⟩
    · simp only [sextuplePairs, sextupleToffoli, toffoliCount, ih.1]; omega
    · intro w
      simpa [sextuplePairs, sextupleToffoli, hCountOn] using ih.2.1 w
    · intro w hw
      simp only [sextuplePairs, sextupleToffoli, isToffoliControl, List.any_cons,
        Bool.or_eq_true, decide_eq_true_eq] at hw
      rcases hw with (h | h) | (h | h) | h
      · exact Or.inl h.symm
      · exact Or.inr h.symm
      · exact Or.inl h.symm
      · exact Or.inr h.symm
      · exact ih.2.2 w h

private theorem sx_mid_counts (n : Nat) :
    ∀ k,
      toffoliCount (cutwidthWitnessBlock (m := n + (n + 6)) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
        (by intro h; cases h) (by intro h; cases h) k) = k ∧
      hCountOn ⟨0, by omega⟩ (cutwidthWitnessBlock (m := n + (n + 6)) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
        (by intro h; cases h) (by intro h; cases h) k) ≥ k ∧
      hCountOn ⟨1, by omega⟩ (cutwidthWitnessBlock (m := n + (n + 6)) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
        (by intro h; cases h) (by intro h; cases h) k) ≥ k ∧
      (∀ w : Fin (n + (n + 6)),
        isToffoliControl w (cutwidthWitnessBlock (m := n + (n + 6)) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
          (by intro h; cases h) (by intro h; cases h) k) = true →
        w = ⟨0, by omega⟩ ∨ w = ⟨1, by omega⟩) := by
  intro k
  induction k with
  | zero => simp [cutwidthWitnessBlock, toffoliCount, hCountOn, isToffoliControl]
  | succ k ih =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [cutwidthWitnessBlock, toffoliCount, ih.1]
    · simp only [cutwidthWitnessBlock, hCountOn, ↓reduceIte]; have := ih.2.1; omega
    · simp only [cutwidthWitnessBlock, hCountOn, ↓reduceIte]; split <;> have := ih.2.2.1 <;> omega
    · intro w hw
      simp only [cutwidthWitnessBlock, isToffoliControl, List.any_cons, Bool.false_or,
        Bool.or_eq_true, decide_eq_true_eq] at hw
      rcases hw with (h | h) | h
      · exact Or.inl h.symm
      · exact Or.inr h.symm
      · exact ih.2.2.2 w h

private def sxMid (n : Nat) : List (QGate (n + (n + 6))) :=
  cutwidthWitnessBlock (m := n + (n + 6)) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
    (by intro h; cases h) (by intro h; cases h) (n + 2)

private theorem sx_gates (n : Nat) :
    (treewidthSextupleWitnessFamily n).gates =
      twPhaseGates n ++ sxMid n ++ twPhaseGates n ++
        [QGate.x ⟨3, by omega⟩] ++ sextuplePairs n (n + 2) := rfl

private theorem sx_ctrl_append {m : Nat} (w : Fin m) (g1 g2 : List (QGate m)) :
    isToffoliControl w (g1 ++ g2) = (isToffoliControl w g1 || isToffoliControl w g2) := by
  simp [isToffoliControl, List.any_append]

/-- The refined witness has no safe stabilizer-rank split wires. -/
theorem treewidthSextupleWitnessFamily_safeSplitWires (n : Nat) :
    safeSplitWires (treewidthSextupleWitnessFamily n) = [] := by
  have hgeneric : ∀ w : Fin (n + (n + 6)),
      isToffoliControl w
        (twPhaseGates n ++ sxMid n ++ twPhaseGates n ++
          [QGate.x ⟨3, by omega⟩] ++ sextuplePairs n (n + 2)) = true →
      hCountOn w
        (twPhaseGates n ++ sxMid n ++ twPhaseGates n ++
          [QGate.x ⟨3, by omega⟩] ++ sextuplePairs n (n + 2)) = 1 → False := by
    intro w ht h1
    have hp : isToffoliControl w (twPhaseGates n) = false := by
      simp [twPhaseGates, isToffoliControl]
    have hx : isToffoliControl w [QGate.x ⟨3, by omega⟩] = false := rfl
    simp only [sx_ctrl_append, hp, hx, Bool.false_or, Bool.or_false, Bool.or_eq_true] at ht
    have hm := sx_mid_counts n (n + 2)
    have hw : w = ⟨0, by omega⟩ ∨ w = ⟨1, by omega⟩ := by
      rcases ht with ht | ht
      · exact hm.2.2.2 w ht
      · exact (sx_pairs_counts n (n + 2)).2.2 w ht
    simp only [sx_hCountOn_append] at h1
    rcases hw with hw | hw
    · rw [hw] at h1
      have : hCountOn ⟨0, by omega⟩ (sxMid n) ≥ n + 2 := hm.2.1
      omega
    · rw [hw] at h1
      have : hCountOn ⟨1, by omega⟩ (sxMid n) ≥ n + 2 := hm.2.2.1
      omega
  unfold safeSplitWires
  apply List.filter_eq_nil_iff.mpr
  intro w _ hboth
  obtain ⟨hs, ht⟩ := (Bool.and_eq_true _ _).mp hboth
  unfold isSafeSplitWire at hs
  have h1 : hCountOn w (treewidthSextupleWitnessFamily n).gates = 1 :=
    of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hs).1).2
  rw [sx_gates] at ht h1
  exact hgeneric w ht h1

/-- The refined witness escapes the stabilizer-rank pillar. -/
theorem treewidthSextupleWitnessFamily_not_logStabSplit :
    ¬ LogStabSplit treewidthSextupleWitnessFamily := by
  intro h
  have hb := h.2 0 (treewidthSextupleWitnessFamily 0) (by
    rw [treewidthSextupleWitnessFamily_safeSplitWires]
    simp [condBranches, condGatesBranches])
  have hb' : toffoliCount
      (twPhaseGates 0 ++ sxMid 0 ++ twPhaseGates 0 ++
        [QGate.x ⟨3, by omega⟩] ++ sextuplePairs 0 (0 + 2)) = 0 := hb
  rw [sx_toffoliCount_append, sx_toffoliCount_append, sx_toffoliCount_append,
    sx_toffoliCount_append] at hb'
  have hmc : toffoliCount (sxMid 0) = 2 := (sx_mid_counts 0 (0 + 2)).1
  omega

private theorem sx_phase_touch (n : Nat) (i : Fin (n + 2)) :
    CutwidthCore.gatesTouch (⟨4 + i.val, by omega⟩ : Fin (n + (n + 6))) (twPhaseGates n) = true := by
  simp only [twPhaseGates, CutwidthCore.gatesTouch, List.any_eq_true]
  exact ⟨QGate.h ⟨4 + i.val, by omega⟩, List.mem_map_of_mem (List.mem_finRange i),
    by simp [CutwidthCore.gateTouches]⟩

private theorem sxNodup_map {α β : Type} (f : α → β) (hf : ∀ a b, f a = f b → a = b)
    (l : List α) (hl : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a r ih =>
    obtain ⟨ha, hr⟩ := List.nodup_cons.mp hl
    refine List.nodup_cons.mpr ⟨?_, ih hr⟩
    intro hm
    obtain ⟨b, hb, hab⟩ := List.mem_map.mp hm
    exact ha ((hf b a hab) ▸ hb)


private theorem sx_assoc5 {α : Type} (a b c d e : List α) :
    a ++ b ++ c ++ d ++ e = a ++ (b ++ c ++ d ++ e) := by
  simp only [List.append_assoc]

private theorem sx_assoc5_cons {α : Type} (x y : α) (a b c d e : List α) :
    (x :: y :: a) ++ b ++ c ++ d ++ e = x :: y :: (a ++ (b ++ c ++ d ++ e)) := by
  simp only [List.cons_append, List.append_assoc]

/-- Linear cutwidth lower bound for the refined witness. -/
theorem treewidthSextupleWitnessFamily_cutwidth_ge (n : Nat) :
    n + 2 ≤ cutwidth (treewidthSextupleWitnessFamily n) := by
  let g1 := twPhaseGates n
  let g2 := sxMid n ++ twPhaseGates n ++ [QGate.x ⟨3, by omega⟩] ++ sextuplePairs n (n + 2)
  have hgates : (treewidthSextupleWitnessFamily n).gates = g1 ++ g2 := by
    change twPhaseGates n ++ sxMid n ++ twPhaseGates n ++
      [QGate.x ⟨3, by omega⟩] ++ sextuplePairs n (n + 2) =
      twPhaseGates n ++ (sxMid n ++ twPhaseGates n ++
      [QGate.x ⟨3, by omega⟩] ++ sextuplePairs n (n + 2))
    exact sx_assoc5 _ _ _ _ _
  have hlen1 : g1.length = n + 2 := by simp [g1, twPhaseGates]
  have hlt : n + 2 < (treewidthSextupleWitnessFamily n).gates.length := by
    rw [treewidthSextupleWitnessFamily_gates_length]; omega
  have htake : (treewidthSextupleWitnessFamily n).gates.take (n + 2) = g1 := by
    rw [hgates]; exact List.take_left' hlen1
  have hdrop : (treewidthSextupleWitnessFamily n).gates.drop (n + 2) = g2 := by
    rw [hgates]; exact List.drop_left' hlen1
  let W : List (Fin (n + (treewidthSextupleWitnessFamily n).ancillas)) :=
    (List.finRange (n + 2)).map fun i => ⟨4 + i.val, by dsimp [treewidthSextupleWitnessFamily]; omega⟩
  have hWnd : W.Nodup :=
    sxNodup_map _ (fun a b hab => by simp only [Fin.ext_iff] at hab; exact Fin.ext (by omega))
      (List.finRange (n + 2)) (List.nodup_finRange _)
  have hWsub : ∀ w ∈ W, w ∈ workFrontier (treewidthSextupleWitnessFamily n) (n + 2) := by
    intro w hw
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
    rw [mem_workFrontier]
    unfold workPred activePred
    simp only [Bool.or_eq_true, Bool.and_eq_true]
    left
    refine ⟨?_, Or.inl ?_⟩
    · rw [htake]; exact sx_phase_touch n i
    · rw [hdrop]
      change CutwidthCore.gatesTouch (⟨4 + i.val, by omega⟩ : Fin (n + (n + 6)))
        (sxMid n ++ twPhaseGates n ++ [QGate.x ⟨3, by omega⟩] ++ sextuplePairs n (n + 2)) = true
      simp only [CutwidthCore.gatesTouch_append, sx_phase_touch n i, Bool.or_true, Bool.true_or]
  have hle := List.Nodup.length_le_of_subset hWnd hWsub
  have hWlen : W.length = n + 2 := by simp [W]
  rw [hWlen] at hle
  exact Nat.le_trans hle (workFrontier_le_cutwidth (treewidthSextupleWitnessFamily n) hlt)

private theorem not_log_of_linear {F : Nat → Nat} (hF : ∀ n, n + 2 ≤ F n) :
    ¬ ∃ a b : Nat, ∀ n, F n ≤ a * Nat.log2 n + b := by
  rintro ⟨a, b, hb⟩
  have hquad : ∀ k : Nat, (k + 4) * (k + 4) ≤ 2 ^ (k + 4) := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      have hp : 2 ^ (k + 1 + 4) = 2 * 2 ^ (k + 4) := by
        rw [show k + 1 + 4 = (k + 4) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      have he : (k + 1 + 4) * (k + 1 + 4) = (k + 4) * (k + 4) + (2 * (k + 4) + 1) := by
        rw [show k + 1 + 4 = (k + 4) + 1 by omega, Nat.succ_mul, Nat.mul_succ]; omega
      have hlin : 2 * (k + 4) + 1 ≤ (k + 4) * (k + 4) := by
        have := Nat.mul_le_mul_right (k + 4) (show 4 ≤ k + 4 by omega); omega
      rw [hp, he]; omega
  let k := a + b + 4
  have h1 := hb (2 ^ k)
  have h2 := hF (2 ^ k)
  rw [Nat.log2_two_pow] at h1
  have hq : k * k ≤ 2 ^ k := hquad (a + b)
  have hd : b ≤ b * k := Nat.le_mul_of_pos_right b (by dsimp [k]; omega)
  have hsum : a * k + b * k = (a + b) * k := (Nat.add_mul a b k).symm
  have hlt : (a + b) * k + k = (a + b + 1) * k := by rw [Nat.succ_mul]
  have hle : (a + b + 1) * k ≤ k * k := Nat.mul_le_mul_right k (by dsimp [k]; omega)
  have hk : 0 < k := by dsimp [k]; omega
  omega

/-- The refined witness escapes the cutwidth pillar. -/
theorem treewidthSextupleWitnessFamily_not_logCutwidth :
    ¬ LogCutwidth treewidthSextupleWitnessFamily :=
  not_log_of_linear treewidthSextupleWitnessFamily_cutwidth_ge

/-! ### 4.4 Escapes Matchgate, Symmetric Subspace, and Excitation -/

open PvsBQP.MatchgateCore PvsBQP.SymSubspaceCore

private theorem twFinRange_first_two (n : Nat) :
    ∃ r : List (Fin (n + 2)),
      List.finRange (n + 2) = ⟨0, by omega⟩ :: ⟨1, by omega⟩ :: r := by
  have hlen : (List.finRange (n + 2)).length = n + 2 := List.length_finRange
  cases h : List.finRange (n + 2) with
  | nil => simp [h] at hlen
  | cons a t =>
    cases t with
    | nil => simp [h] at hlen
    | cons b r =>
      have ha : a = ⟨0, by omega⟩ := by
        have h0 := List.getElem_finRange (n := n + 2) (i := 0) (by omega)
        simp only [h, List.getElem_cons_zero] at h0; exact h0
      have hb : b = ⟨1, by omega⟩ := by
        have h1 := List.getElem_finRange (n := n + 2) (i := 1) (by omega)
        simp only [h, List.getElem_cons_succ, List.getElem_cons_zero] at h1; exact h1
      exact ⟨r, by rw [ha, hb]⟩

private theorem sx_prefix (n : Nat) :
    ∃ rest : List (QGate (n + (n + 6))),
      (treewidthSextupleWitnessFamily n).gates =
        QGate.h ⟨4, by omega⟩ :: QGate.h ⟨5, by omega⟩ :: rest := by
  obtain ⟨r, hr⟩ := twFinRange_first_two n
  refine ⟨r.map (fun i => QGate.h ⟨4 + i.val, by omega⟩) ++
    (sxMid n ++ twPhaseGates n ++ [QGate.x ⟨3, by omega⟩] ++ sextuplePairs n (n + 2)), ?_⟩
  have hph : twPhaseGates n =
      QGate.h ⟨4, by omega⟩ :: QGate.h ⟨5, by omega⟩ ::
        r.map (fun i => QGate.h ⟨4 + i.val, by omega⟩) := by
    simp [twPhaseGates, hr]
  change twPhaseGates n ++ sxMid n ++ twPhaseGates n ++
      [QGate.x ⟨3, by omega⟩] ++ sextuplePairs n (n + 2) = _
  rw [hph]
  exact sx_assoc5_cons _ _ _ _ _ _ _

private theorem twMatchgate_no_hh_prefix {m : Nat} (a b : Fin m) (rest : List (QGate m))
    (ops : List (MatchgateOp m)) :
    MatchgateCore.opsGates ops ≠ QGate.h a :: QGate.h b :: rest := by
  intro h
  cases ops with
  | nil => simp [MatchgateCore.opsGates] at h
  | cons op restOps =>
    cases op with
    | mgX j => simp [MatchgateCore.opsGates, MatchgateCore.opGates] at h
    | mgZ j => simp [MatchgateCore.opsGates, MatchgateCore.opGates] at h
    | mgGHH j hj => simp [MatchgateCore.opsGates, MatchgateCore.opGates] at h
    | mgFSWAP j hj => simp [MatchgateCore.opsGates, MatchgateCore.opGates] at h
    | mgHouse4 j hj =>
      simp [MatchgateCore.opsGates, MatchgateCore.opGates, MatchgateCore.house4Gates,
        MatchgateCore.house4Gates5, MatchgateCore.pAllGates5, MatchgateCore.liftGate5] at h

private theorem twSym_no_h4_head {m : Nat} (hm : 6 ≤ m) (rest : List (QGate m))
    (ops : List (SymOp m)) :
    SymSubspaceCore.opsGates ops ≠ QGate.h ⟨4, by omega⟩ :: rest := by
  intro h
  cases ops with
  | nil => simp [SymSubspaceCore.opsGates] at h
  | cons op restOps =>
    have hfr : ∃ a b c r', List.finRange m = a :: b :: c :: r' ∧
        a = ⟨0, by omega⟩ ∧ b = ⟨1, by omega⟩ ∧ c = ⟨2, by omega⟩ := by
      have hlen : (List.finRange m).length = m := List.length_finRange
      cases h0 : List.finRange m with
      | nil => simp [h0] at hlen; omega
      | cons a t1 =>
        cases t1 with
        | nil => simp [h0] at hlen; omega
        | cons b t2 =>
          cases t2 with
          | nil => simp [h0] at hlen; omega
          | cons c r' =>
            have ha : a = ⟨0, by omega⟩ := by
              have hg := List.getElem_finRange (n := m) (i := 0) (by omega)
              simp only [h0, List.getElem_cons_zero] at hg; exact hg
            have hb : b = ⟨1, by omega⟩ := by
              have hg := List.getElem_finRange (n := m) (i := 1) (by omega)
              simp only [h0, List.getElem_cons_succ, List.getElem_cons_zero] at hg; exact hg
            have hc : c = ⟨2, by omega⟩ := by
              have hg := List.getElem_finRange (n := m) (i := 2) (by omega)
              simp only [h0, List.getElem_cons_succ, List.getElem_cons_zero] at hg; exact hg
            exact ⟨a, b, c, r', rfl, ha, hb, hc⟩
    obtain ⟨a, b, c, r', hfr_eq, rfl, rfl, rfl⟩ := hfr
    have hhead : (SymOp.gates op ++ SymSubspaceCore.opsGates restOps).head? = some (QGate.h ⟨4, by omega⟩) := by
      rw [← show SymSubspaceCore.opsGates (op :: restOps) = SymOp.gates op ++ SymSubspaceCore.opsGates restOps from rfl, h]
      rfl
    cases op with
    | symAllX =>
      simp [SymOp.gates, hfr_eq] at hhead
    | symAllZ =>
      simp [SymOp.gates, hfr_eq] at hhead
    | symAllH =>
      simp [SymOp.gates, hfr_eq] at hhead
    | symAllCZ =>
      have hp : ∃ restP, orderedPairs (List.finRange m) = (⟨0, by omega⟩, ⟨1, by omega⟩) :: restP := by
        rw [hfr_eq]; exact ⟨_, rfl⟩
      obtain ⟨restP, hp⟩ := hp
      have hcz : ∀ (ps : List (Fin m × Fin m)) (hps : ∀ p ∈ ps, p.1 ≠ p.2),
          ps = (⟨0, by omega⟩, ⟨1, by omega⟩) :: restP →
          ((ps.attach.flatMap fun ⟨p, hp'⟩ => [QGate.h p.2, QGate.cnot p.1 p.2 (hps p hp'), QGate.h p.2]) ++
            SymSubspaceCore.opsGates restOps).head? = some (QGate.h ⟨1, by omega⟩) := by
        rintro _ _ rfl; rfl
      have h1 := hcz _ (fun p hp' => orderedPairs_mem_ne (List.nodup_finRange m) hp') hp
      change ((orderedPairs (List.finRange m)).attach.flatMap _ ++ _).head? = _ at hhead
      rw [h1] at hhead
      simp [Fin.ext_iff] at hhead
    | symAllCCZ =>
      have ht : ∃ restT, orderedTriples (List.finRange m) = (⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩) :: restT := by
        rw [hfr_eq]; exact ⟨_, rfl⟩
      obtain ⟨restT, ht⟩ := ht
      have hccz : ∀ (ts : List (Fin m × Fin m × Fin m)) (hts : ∀ t ∈ ts, t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2),
          ts = (⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩) :: restT →
          ((ts.attach.flatMap fun ⟨t, ht'⟩ =>
            [QGate.h t.2.2, QGate.toffoli t.1 t.2.1 t.2.2 (hts t ht').1 (hts t ht').2, QGate.h t.2.2]) ++
            SymSubspaceCore.opsGates restOps).head? = some (QGate.h ⟨2, by omega⟩) := by
        rintro _ _ rfl; rfl
      have h2 := hccz _ (fun t ht' => orderedTriples_mem_ne (List.nodup_finRange m) ht') ht
      change ((orderedTriples (List.finRange m)).attach.flatMap _ ++ _).head? = _ at hhead
      rw [h2] at hhead
      simp [Fin.ext_iff] at hhead

/-- The refined witness escapes the matchgate pillar. -/
theorem treewidthSextupleWitnessFamily_not_isMatchgateFamily :
    ¬ IsMatchgateFamily treewidthSextupleWitnessFamily := by
  intro h
  obtain ⟨ops, hgates, _⟩ := h 0
  obtain ⟨rest, hr⟩ := sx_prefix 0
  exact twMatchgate_no_hh_prefix _ _ _ ops (hgates.symm.trans hr)

/-- The refined witness escapes the symmetric-subspace pillar. -/
theorem treewidthSextupleWitnessFamily_not_isSymSubspaceFamily :
    ¬ IsSymSubspaceFamily treewidthSextupleWitnessFamily := by
  intro h
  obtain ⟨ops, hgates, _⟩ := h 0
  obtain ⟨rest, hr⟩ := sx_prefix 0
  exact twSym_no_h4_head (m := 0 + (0 + 6)) (by omega) _ ops (hgates.symm.trans hr)

private theorem sx_last (n k : Nat) :
    ∃ pre : List (QGate (n + (n + 6))),
      sextuplePairs n (k + 1) = pre ++ [sextupleToffoli n] := by
  induction k with
  | zero => exact ⟨[sextupleToffoli n], rfl⟩
  | succ k ih =>
    obtain ⟨pre, hp⟩ := ih
    refine ⟨sextupleToffoli n :: sextupleToffoli n :: pre, ?_⟩
    change sextupleToffoli n :: sextupleToffoli n :: sextuplePairs n (k + 1) = _
    rw [hp]
    rfl

/-- The refined witness escapes the excitation pillar. -/
theorem treewidthSextupleWitnessFamily_not_isExcitationFamily :
    ¬ IsExcitationFamily treewidthSextupleWitnessFamily := by
  intro h
  obtain ⟨pre, hp⟩ := sx_last 0 1
  have heq : originalTreewidthGates 0 ++ sextuplePairs 0 (1 + 1) =
      (originalTreewidthGates 0 ++ pre) ++ [sextupleToffoli 0] := by
    rw [hp]
    exact (List.append_assoc _ _ _).symm
  exact not_excitation_of_last (treewidthSextupleWitnessFamily 0)
    (originalTreewidthGates 0 ++ pre) (sextupleToffoli 0) heq
    (Or.inr ⟨_, _, _, _, _, rfl⟩) (h 0)

/-! ### 4.5 Escapes Heisenberg Propagation -/

private theorem sx_toffoli_step (n : Nat) (obs : PauliObs (n + (n + 6)))
    (hobs : ∃ term ∈ obs, term.2.z ⟨3, by omega⟩ = true) :
    (∃ term ∈ (heisenbergStep (sextupleToffoli n) obs).1, term.2.z ⟨3, by omega⟩ = true) ∧
      (heisenbergStep (sextupleToffoli n) obs).2 = 1 := by
  obtain ⟨term, ht, hz⟩ := hobs
  have h01 : (⟨0, by omega⟩ : Fin (n + (n + 6))) ≠ ⟨1, by omega⟩ := by intro h; cases h
  have h30 : (⟨3, by omega⟩ : Fin (n + (n + 6))) ≠ ⟨0, by omega⟩ := by intro h; cases h
  have h31 : (⟨3, by omega⟩ : Fin (n + (n + 6))) ≠ ⟨1, by omega⟩ := by intro h; cases h
  have hactive : isActiveToffoli (sextupleToffoli n) obs = true := by
    simp only [sextupleToffoli, isActiveToffoli, h01, decide_false, Bool.not_false, Bool.true_and]
    apply List.any_eq_true.mpr
    exact ⟨term, ht, by simp [toffoliCommutesPauli, hz]⟩
  unfold heisenbergStep
  simp only [hactive, ↓reduceIte]
  refine ⟨?_, trivial⟩
  have hdelta : ∀ xa xb zt : Bool, toffoliDelta xa xb zt ≠ [] := by
    intro xa xb zt
    cases xa <;> cases xb <;> cases zt <;> simp [toffoliDelta]
  let a : Fin (n + (n + 6)) := ⟨0, by omega⟩
  let b : Fin (n + (n + 6)) := ⟨1, by omega⟩
  let t : Fin (n + (n + 6)) := ⟨3, by omega⟩
  cases hd : toffoliDelta (term.2.x a) (term.2.x b) (term.2.z t) with
  | nil => exact False.elim (hdelta _ _ _ hd)
  | cons delta rest =>
    let r := applyToffoliDelta a b t term.2 delta
    refine ⟨(term.1 * r.1, r.2), ?_, ?_⟩
    · unfold conjObsGate
      apply List.mem_flatMap.mpr
      refine ⟨term, ht, ?_⟩
      apply List.mem_map.mpr
      refine ⟨r, ?_, rfl⟩
      change r ∈ conjGateBranch (.toffoli a b t _ _) term.2
      simp only [conjGateBranch]
      have hab : ¬ a = b := h01
      simp only [hab, ↓reduceIte, hd, List.map_cons]
      exact List.mem_cons_self
    · simp only [r, applyToffoliDelta]
      change (if t = a then _ else if t = b then _ else term.2.z t) = true
      have hta : ¬ t = a := h30
      have htb : ¬ t = b := h31
      simp only [hta, htb, ↓reduceIte]
      exact hz

private theorem sx_pairs_heisenberg (n k : Nat) :
    ∀ obs : PauliObs (n + (n + 6)),
      (∃ term ∈ obs, term.2.z ⟨3, by omega⟩ = true) →
      (heisenbergProp (sextuplePairs n k) obs).2 = 2 * k := by
  induction k with
  | zero => intro obs _; rfl
  | succ k ih =>
    intro obs hobs
    have hpres : ∀ j (o : PauliObs (n + (n + 6))),
        (∃ term ∈ o, term.2.z ⟨3, by omega⟩ = true) →
        ∃ term ∈ (heisenbergProp (sextuplePairs n j) o).1, term.2.z ⟨3, by omega⟩ = true := by
      intro j
      induction j with
      | zero => intro o ho; exact ho
      | succ j ihj =>
        intro o ho
        simp only [sextuplePairs, hp_cons]
        exact (sx_toffoli_step n _ (sx_toffoli_step n _ (ihj o ho)).1).1
    simp only [sextuplePairs, hp_cons]
    have h1 := sx_toffoli_step n _ (hpres k obs hobs)
    have h2 := sx_toffoli_step n _ h1.1
    rw [ih obs hobs, h1.2, h2.2]
    omega

/-- The refined witness has at least `2 * (n + 2)` active Heisenberg splits. -/
theorem treewidthSextupleWitnessFamily_heisenbergActiveSplits_ge (n : Nat) :
    2 * (n + 2) ≤ heisenbergActiveSplits (treewidthSextupleWitnessFamily n) := by
  change 2 * (n + 2) ≤
    (heisenbergProp (originalTreewidthGates n ++ sextuplePairs n (n + 2))
      [(1, pauliZ ⟨3, by omega⟩)]).2
  have h := hp_mono_append (originalTreewidthGates n) (sextuplePairs n (n + 2))
    [(1, pauliZ ⟨3, by omega⟩)]
  rw [sx_pairs_heisenberg n (n + 2) _ ⟨(1, pauliZ ⟨3, by omega⟩), by simp, by simp [pauliZ]⟩] at h
  exact h

/-- The refined witness escapes the Heisenberg pillar. -/
theorem treewidthSextupleWitnessFamily_not_logHeisenbergSplit :
    ¬ LogHeisenbergSplit treewidthSextupleWitnessFamily := by
  apply not_log_of_linear
  intro n
  have := treewidthSextupleWitnessFamily_heisenbergActiveSplits_ge n
  omega

/-! ## 5. P-Uniformity of the Refined Witness -/

section UniformEmitter

open RM

private abbrev UR := RM.Regs 7
private abbrev US := RM.Stmt 7

private def ur (n c i : Nat) : UR := fun r =>
  if r.val = 0 then n else if r.val = 1 then c else if r.val = 2 then i else 0

private theorem ur_set1 (n c i v : Nat) : setR (ur n c i) 1 v = ur n v i := by
  funext r
  match r with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ => rfl

private theorem ur_set2 (n c i v : Nat) : setR (ur n c i) 2 v = ur n c v := by
  funext r
  match r with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ => rfl

private theorem ur_set4 (n c i : Nat) : setR (ur n c i) 4 0 = ur n c i := by
  funext r
  match r with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ => rfl

private def uAdd (r : Fin 8) : Nat → US
  | 0 => .skip
  | v + 1 => .seq (.inc r) (uAdd r v)

private theorem uAdd1_spec (n c i v p : Nat) :
    Runs [] (uAdd 1 v) (ur n c i) p (ur n (c + v) i) p v [] := by
  induction v generalizing c with
  | zero => simpa [uAdd] using Runs.skip (w := []) (ur n c i) p
  | succ v ih =>
    have h1 := Runs.inc (w := []) (1 : Fin 8) (ur n c i) p
    have hc : ur n c i 1 = c := rfl
    rw [hc, ur_set1] at h1
    have h2 := ih (c + 1)
    have he : c + 1 + v = c + (v + 1) := by omega
    rw [he] at h2
    exact ((h1.seq h2).mono (by omega)).out (by simp)

private theorem uAdd2_spec (n c i v p : Nat) :
    Runs [] (uAdd 2 v) (ur n c i) p (ur n c (i + v)) p v [] := by
  induction v generalizing i with
  | zero => simpa [uAdd] using Runs.skip (w := []) (ur n c i) p
  | succ v ih =>
    have h1 := Runs.inc (w := []) (2 : Fin 8) (ur n c i) p
    have hc : ur n c i 2 = i := rfl
    rw [hc, ur_set2] at h1
    have h2 := ih (i + 1)
    have he : i + 1 + v = i + (v + 1) := by omega
    rw [he] at h2
    exact ((h1.seq h2).mono (by omega)).out (by simp)

private def uEmitReg (r : Fin 8) : US :=
  .seq (emitNat r 4 5 6 7) (.emit .sep)

private theorem uEmitReg_spec (r : Fin 8) (h4 : r ≠ 4) (h7 : r ≠ 7) (n c i p : Nat) :
    Runs [] (uEmitReg r) (ur n c i) p (ur n c i) p
      (96 * ur n c i r + 9) (encodeNat (ur n c i r) ++ [.sep]) := by
  have h := emitNat_spec (w := []) r 4 5 6 7 h4 h7
    (by decide) (by decide) (by decide) (by decide) (ur n c i) p rfl rfl rfl
  rw [ur_set4] at h
  have hy : ur n c i 4 = 0 := rfl
  rw [hy] at h
  exact (h.seq (Runs.emit .sep _ p)).mono (by omega)

private def uConst (v : Nat) : US :=
  .seq (uAdd 2 v) (.seq (uEmitReg 2) (clear 2))

private theorem uConst_spec (n c v p : Nat) :
    Runs [] (uConst v) (ur n c 0) p (ur n c 0) p (103 * v + 11)
      (encodeNat v ++ [.sep]) := by
  have h1 := uAdd2_spec n c 0 v p
  simp only [Nat.zero_add] at h1
  have h2 := uEmitReg_spec 2 (by decide) (by decide) n c v p
  have h3 := clear_spec (w := []) (2 : Fin 8) (ur n c v) p
  rw [ur_set2] at h3
  have hv : ur n c v 2 = v := rfl
  rw [hv] at h2 h3
  exact ((h1.seq (h2.seq h3)).mono (by omega)).out (by simp)

/-- Fixed-wire instructions emitted by the witness generator. -/
private inductive UE where
  | x (a : Nat)
  | h (a : Nat)
  | t (a b c : Nat)

private def UE.enc : UE → List OutSym
  | .x a => .gX :: (encodeNat a ++ [.sep])
  | .h a => .gH :: (encodeNat a ++ [.sep])
  | .t a b c => .gToffoli :: ((encodeNat a ++ [.sep]) ++
      ((encodeNat b ++ [.sep]) ++ (encodeNat c ++ [.sep])))

private def UE.prog : UE → US
  | .x a => .seq (.emit .gX) (uConst a)
  | .h a => .seq (.emit .gH) (uConst a)
  | .t a b c => .seq (.emit .gToffoli) (.seq (uConst a) (.seq (uConst b) (uConst c)))

private def UE.cost : UE → Nat
  | .x a => 1 + (103 * a + 11)
  | .h a => 1 + (103 * a + 11)
  | .t a b c => 1 + ((103 * a + 11) + ((103 * b + 11) + (103 * c + 11)))

private def uListProg : List UE → US
  | [] => .skip
  | e :: es => .seq e.prog (uListProg es)

private def uListEnc : List UE → List OutSym
  | [] => []
  | e :: es => e.enc ++ uListEnc es

private def uListCost : List UE → Nat
  | [] => 0
  | e :: es => e.cost + uListCost es

private theorem uList_spec (es : List UE) (n c p : Nat) :
    Runs [] (uListProg es) (ur n c 0) p (ur n c 0) p (uListCost es) (uListEnc es) := by
  induction es with
  | nil => exact Runs.skip _ _
  | cons e es ih =>
    have he : Runs [] e.prog (ur n c 0) p (ur n c 0) p e.cost e.enc := by
      cases e with
      | x a =>
        exact ((Runs.emit (w := []) .gX _ p).seq (uConst_spec n c a p)).out (by simp [UE.enc])
      | h a =>
        exact ((Runs.emit (w := []) .gH _ p).seq (uConst_spec n c a p)).out (by simp [UE.enc])
      | t a b c' =>
        exact ((Runs.emit (w := []) .gToffoli _ p).seq
          ((uConst_spec n c a p).seq ((uConst_spec n c b p).seq (uConst_spec n c c' p)))).out
          (by simp [UE.enc])
    exact he.seq ih

private def uLoad (v : Nat) : US :=
  .seq (copy 0 1 3) (uAdd 1 v)

private theorem uLoad_spec (n v p : Nat) :
    Runs [] (uLoad v) (ur n 0 0) p (ur n (n + v) 0) p (15 * n + 4 + v) [] := by
  have h1 := copy_spec (w := []) (0 : Fin 8) 1 3 (by decide) (by decide) (by decide)
    (ur n 0 0) p rfl
  have h0 : ur n 0 0 0 = n := rfl
  have h1' : ur n 0 0 1 = 0 := rfl
  rw [h0, h1', Nat.zero_add, ur_set1] at h1
  exact ((h1.seq (uAdd1_spec n n 0 v p)).mono (by omega)).out (by simp)

private def uRepeat (es : List UE) : US :=
  .seq (uLoad 2) (.whileNZ 1 (.seq (.dec 1) (uListProg es)))

private def uRepeatEnc (es : List UE) : Nat → List OutSym
  | 0 => []
  | k + 1 => uListEnc es ++ uRepeatEnc es k

private theorem uRepeatLoop_spec (es : List UE) (n p : Nat) :
    ∀ k, Runs [] (.whileNZ 1 (.seq (.dec 1) (uListProg es)))
      (ur n k 0) p (ur n 0 0) p (k * (uListCost es + 6) + 2) (uRepeatEnc es k) := by
  intro k
  induction k with
  | zero => exact ⟨2, by simp, Exec.whileZ rfl⟩
  | succ k ih =>
    have hd := Runs.dec (w := []) (1 : Fin 8) (ur n (k + 1) 0) p
    have hc : ur n (k + 1) 0 1 = k + 1 := rfl
    rw [hc, Nat.add_sub_cancel, ur_set1] at hd
    have hb := hd.seq (uList_spec es n k p)
    obtain ⟨c1, hc1, e1⟩ := hb
    obtain ⟨c2, hc2, e2⟩ := ih
    refine ⟨c1 + c2 + 4, ?_, ?_⟩
    · rw [Nat.succ_mul]; omega
    · have hnz : ur n (k + 1) 0 1 ≠ 0 := by rw [hc]; omega
      simpa [uRepeatEnc] using Exec.whileS hnz e1 e2

private theorem uRepeat_spec (es : List UE) (n p : Nat) :
    Runs [] (uRepeat es) (ur n 0 0) p (ur n 0 0) p
      (15 * n + 6 + ((n + 2) * (uListCost es + 6) + 2)) (uRepeatEnc es (n + 2)) := by
  exact ((uLoad_spec n 2 p).seq (uRepeatLoop_spec es n p (n + 2))).out (by simp)

private def uHBody : US :=
  .seq (.emit .gH) (.seq (uEmitReg 2) (.seq (.inc 2) (.dec 1)))

private def uHLayer : US :=
  .seq (uLoad 2) (.seq (uAdd 2 4)
    (.seq (.whileNZ 1 uHBody) (clear 2)))

private def uHEnc (i : Nat) : Nat → List OutSym
  | 0 => []
  | k + 1 => (.gH :: (encodeNat i ++ [.sep])) ++ uHEnc (i + 1) k

private theorem uHLoop_spec (n p B : Nat) :
    ∀ k i, i + k ≤ B →
      Runs [] (.whileNZ 1 uHBody) (ur n k i) p (ur n 0 (i + k)) p
        (k * (96 * B + 17) + 2) (uHEnc i k) := by
  intro k
  induction k with
  | zero =>
    intro i _
    exact ⟨2, by simp, Exec.whileZ rfl⟩
  | succ k ih =>
    intro i hi
    have he := uEmitReg_spec 2 (by decide) (by decide) n (k + 1) i p
    have hinc := Runs.inc (w := []) (2 : Fin 8) (ur n (k + 1) i) p
    have hi2 : ur n (k + 1) i 2 = i := rfl
    rw [hi2, ur_set2] at hinc
    rw [hi2] at he
    have hd := Runs.dec (w := []) (1 : Fin 8) (ur n (k + 1) (i + 1)) p
    have hc : ur n (k + 1) (i + 1) 1 = k + 1 := rfl
    rw [hc, Nat.add_sub_cancel, ur_set1] at hd
    have hb := (Runs.emit (w := []) .gH (ur n (k + 1) i) p).seq (he.seq (hinc.seq hd))
    obtain ⟨c1, hc1, e1⟩ := hb
    obtain ⟨c2, hc2, e2⟩ := ih (i + 1) (by omega)
    have hidx : i + 1 + k = i + (k + 1) := by omega
    rw [hidx] at e2
    refine ⟨c1 + c2 + 4, ?_, ?_⟩
    · rw [Nat.succ_mul]; omega
    · have hnz : ur n (k + 1) i 1 ≠ 0 := by
        change k + 1 ≠ 0
        omega
      simpa [uHBody, uHEnc] using Exec.whileS hnz e1 e2

private theorem uHLayer_spec (n p : Nat) :
    Runs [] uHLayer (ur n 0 0) p (ur n 0 0) p
      (15 * n + 6 + (4 + (((n + 2) * (96 * (n + 6) + 17) + 2) + (6 * (n + 6) + 2))))
      (uHEnc 4 (n + 2)) := by
  have h1 := uLoad_spec n 2 p
  have h2 := uAdd2_spec n (n + 2) 0 4 p
  simp only [Nat.zero_add] at h2
  have h3 := uHLoop_spec n p (n + 6) (n + 2) 4 (by omega)
  have he : 4 + (n + 2) = n + 6 := by omega
  rw [he] at h3
  have h4 := clear_spec (w := []) (2 : Fin 8) (ur n 0 (n + 6)) p
  rw [ur_set2] at h4
  have hv : ur n 0 (n + 6) 2 = n + 6 := rfl
  rw [hv] at h4
  exact ((h1.seq (h2.seq (h3.seq h4))).mono (by omega)).out (by simp)

private def uMid : List UE := [.h 0, .h 1, .t 0 1 2]
private def uPair : List UE := [.t 0 1 3, .t 0 1 3]

private def uHeader : US :=
  .seq (uLoad 6) (.seq (uEmitReg 1) (.seq (clear 1) (uConst 3)))

private theorem uHeader_spec (n p : Nat) :
    Runs [] uHeader (ur n 0 0) p (ur n 0 0) p
      (15 * n + 4 + 6 + ((96 * (n + 6) + 9) + ((6 * (n + 6) + 2) + (103 * 3 + 11))))
      (encodeHeader (n + 6) 3) := by
  have h1 := uLoad_spec n 6 p
  have h2 := uEmitReg_spec 1 (by decide) (by decide) n (n + 6) 0 p
  have h3 := clear_spec (w := []) (1 : Fin 8) (ur n (n + 6) 0) p
  rw [ur_set1] at h3
  have h4 := uConst_spec n 0 3 p
  have hv : ur n (n + 6) 0 1 = n + 6 := rfl
  rw [hv] at h2 h3
  exact (h1.seq (h2.seq (h3.seq h4))).out (by simp [encodeHeader, List.append_assoc])

private def uProgram : US :=
  .seq uHeader (.seq uHLayer (.seq (uRepeat uMid) (.seq uHLayer
    (.seq (uListProg [.x 3]) (uRepeat uPair)))))

private theorem enc_append {m : Nat} (g1 g2 : List (QGate m)) :
    encodeQuantumGates (g1 ++ g2) = encodeQuantumGates g1 ++ encodeQuantumGates g2 := by
  induction g1 with
  | nil => rfl
  | cons g rest ih => simp [encodeQuantumGates, ih, List.append_assoc]

private theorem uHEnc_eq (m : Nat) :
    ∀ k i (h : i + k ≤ m),
      uHEnc i k = encodeQuantumGates
        ((List.finRange k).map fun j : Fin k => (QGate.h ⟨i + j.val, by omega⟩ : QGate m)) := by
  intro k
  induction k with
  | zero => intro i h; simp [uHEnc, encodeQuantumGates]
  | succ k ih =>
    intro i h
    rw [List.finRange_succ]
    simp only [List.map_cons, List.map_map, uHEnc, encodeQuantumGates]
    rw [ih (i + 1) (by omega)]
    congr 1
    congr 1
    apply List.map_congr_left
    intro j _
    simp only [Function.comp_apply, Fin.val_succ]
    congr 1
    apply Fin.ext
    dsimp
    omega

private theorem uMid_eq (n k : Nat) :
    uRepeatEnc uMid k = encodeQuantumGates
      (cutwidthWitnessBlock (m := n + (n + 6)) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
        (by intro h; cases h) (by intro h; cases h) k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [uRepeatEnc, ih]
    simp [uMid, uListEnc, UE.enc, cutwidthWitnessBlock,
      encodeQuantumGates, encodeQuantumGate, List.append_assoc]

private theorem uPair_eq (n k : Nat) :
    uRepeatEnc uPair k = encodeQuantumGates (sextuplePairs n k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [uRepeatEnc, ih]
    simp [uPair, uListEnc, UE.enc, sextuplePairs, sextupleToffoli,
      encodeQuantumGates, encodeQuantumGate, List.append_assoc]

private def uCost (n : Nat) : Nat := 20000 * (n + 1) ^ 2

private theorem uCost_bound (n : Nat) :
    (15 * n + 4 + 6 + ((96 * (n + 6) + 9) + ((6 * (n + 6) + 2) + (103 * 3 + 11)))) +
    ((15 * n + 6 + (4 + (((n + 2) * (96 * (n + 6) + 17) + 2) + (6 * (n + 6) + 2)))) +
    ((15 * n + 6 + ((n + 2) * (uListCost uMid + 6) + 2)) +
    ((15 * n + 6 + (4 + (((n + 2) * (96 * (n + 6) + 17) + 2) + (6 * (n + 6) + 2)))) +
    (uListCost [.x 3] + (15 * n + 6 + ((n + 2) * (uListCost uPair + 6) + 2))))))
    ≤ uCost n := by
  have hm : uListCost uMid = 470 := by decide
  have hp : uListCost uPair = 892 := by decide
  have hx : uListCost [.x 3] = 321 := by decide
  rw [hm, hp, hx]
  have h1 : (n + 2) * (96 * (n + 6) + 17) ≤ (2 * (n + 1)) * (593 * (n + 1)) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h2 : (n + 2) * (470 + 6) ≤ (2 * (n + 1)) * 476 := Nat.mul_le_mul_right _ (by omega)
  have h3 : (n + 2) * (892 + 6) ≤ (2 * (n + 1)) * 898 := Nat.mul_le_mul_right _ (by omega)
  have hs : n + 1 ≤ (n + 1) ^ 2 := by
    rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
  have he : (2 * (n + 1)) * (593 * (n + 1)) = 1186 * (n + 1) ^ 2 := by
    rw [Nat.pow_two]
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  unfold uCost
  omega

/-- The refined sextuple-separation witness is generated by a polynomial-time register machine. -/
theorem treewidthSextupleWitnessFamily_pUniform :
    PUniformQuantum treewidthSextupleWitnessFamily := by
  unfold PUniformQuantum
  refine Stage4.PolySize.polyTime_of_rm uProgram
    (fun n => encodeQuantumCircuit (treewidthSextupleWitnessFamily n))
    uCost ⟨20000, 2, fun _ => Nat.le_refl _⟩ ?_
  intro n
  have hall := (uHeader_spec n 0).seq ((uHLayer_spec n 0).seq
    ((uRepeat_spec uMid n 0).seq ((uHLayer_spec n 0).seq
      ((uList_spec [.x 3] n 0 0).seq (uRepeat_spec uPair n 0)))))
  obtain ⟨c, hc, he⟩ := hall.mono (uCost_bound n)
  have hinit : RM.regs0 7 n = ur n 0 0 := by
    funext r
    match r with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ => rfl
  refine ⟨ur n 0 0, 0, c, hc, ?_⟩
  rw [hinit]
  have hphase : uHEnc 4 (n + 2) = encodeQuantumGates (twPhaseGates n) :=
    uHEnc_eq (n + (n + 6)) (n + 2) 4 (by omega)
  have henc : encodeQuantumCircuit (treewidthSextupleWitnessFamily n) =
      encodeHeader (n + 6) 3 ++
      (encodeQuantumGates (twPhaseGates n) ++
      (encodeQuantumGates (sxMid n) ++
      (encodeQuantumGates (twPhaseGates n) ++
      (encodeQuantumGates [QGate.x (⟨3, by omega⟩ : Fin (n + (n + 6)))] ++
      encodeQuantumGates (sextuplePairs n (n + 2)))))) := by
    have gen : ∀ (a b c d e : List (QGate (n + (n + 6)))),
        encodeQuantumGates (a ++ b ++ c ++ d ++ e) =
        encodeQuantumGates a ++ (encodeQuantumGates b ++ (encodeQuantumGates c ++
          (encodeQuantumGates d ++ encodeQuantumGates e))) := by
      intro a b c d e
      simp only [enc_append, List.append_assoc]
    change encodeHeader (n + 6) 3 ++
      encodeQuantumGates (twPhaseGates n ++ sxMid n ++ twPhaseGates n ++
        [QGate.x ⟨3, by omega⟩] ++ sextuplePairs n (n + 2)) = _
    exact congrArg (fun z => encodeHeader (n + 6) 3 ++ z) (gen _ _ _ _ _)
  rw [henc]
  have hmid : uRepeatEnc uMid (n + 2) = encodeQuantumGates (sxMid n) := uMid_eq n (n + 2)
  rw [hphase, hmid, uPair_eq] at he
  simpa [uProgram, uListEnc, UE.enc, encodeQuantumGates, encodeQuantumGate] using he

end UniformEmitter

/-! ## 6. Combined Sextuple Separation -/

/-- **Sextuple separation:** a P-uniform polynomial-size family of treewidth at most 4,
    deciding the all-accept language, that escapes the other six classical-simulation
    criteria simultaneously. -/
theorem treewidthSextupleWitnessFamily_sextuple_separation :
    PUniformQuantum treewidthSextupleWitnessFamily ∧
    PolyBounded (fun n => (treewidthSextupleWitnessFamily n).ancillas) ∧
    PolyBounded (fun n => (treewidthSextupleWitnessFamily n).gates.length) ∧
    DecidesQuantum treewidthSextupleWitnessFamily treewidthSextupleWitnessLang ∧
    LogTreewidth treewidthSextupleWitnessFamily ∧
    (∀ n, treewidth (treewidthSextupleWitnessFamily n) ≤ 4) ∧
    ¬ LogStabSplit treewidthSextupleWitnessFamily ∧
    ¬ LogCutwidth treewidthSextupleWitnessFamily ∧
    ¬ IsMatchgateFamily treewidthSextupleWitnessFamily ∧
    ¬ IsSymSubspaceFamily treewidthSextupleWitnessFamily ∧
    ¬ LogHeisenbergSplit treewidthSextupleWitnessFamily ∧
    ¬ IsExcitationFamily treewidthSextupleWitnessFamily :=
  ⟨treewidthSextupleWitnessFamily_pUniform,
   treewidthSextupleWitnessFamily_poly.1,
   treewidthSextupleWitnessFamily_poly.2,
   treewidthSextupleWitnessFamily_decides,
   treewidthSextupleWitnessFamily_logTreewidth,
   treewidthSextupleWitnessFamily_treewidth_le,
   treewidthSextupleWitnessFamily_not_logStabSplit,
   treewidthSextupleWitnessFamily_not_logCutwidth,
   treewidthSextupleWitnessFamily_not_isMatchgateFamily,
   treewidthSextupleWitnessFamily_not_isSymSubspaceFamily,
   treewidthSextupleWitnessFamily_not_logHeisenbergSplit,
   treewidthSextupleWitnessFamily_not_isExcitationFamily⟩

/-- The language decided by the refined witness is in `UniformP`. -/
theorem treewidthSextupleWitnessLang_in_uniformP :
    UniformP treewidthSextupleWitnessLang :=
  sevenPillar_in_uniformP treewidthSextupleWitnessFamily_pUniform
    treewidthSextupleWitnessFamily_poly.1 treewidthSextupleWitnessFamily_poly.2
    treewidthSextupleWitnessFamily_decides
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      treewidthSextupleWitnessFamily_logTreewidth))))))

end UnifiedFrontier
end PvsBQP
