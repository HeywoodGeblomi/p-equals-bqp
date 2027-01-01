import FalsifierDSL
import CutwidthDecider
import SymSubspaceDecider
import MatchgateDecider

/-!
**Deprecated (wired to `main`):** Standalone duplicate pillar decider; bridged and
subsumed by `MainPillarCDPS.lean` (which wires `CDPS` directly onto `main`'s 8
`BenchmarkSuite.*CDP` checkers in `PvsBQP.PillarDSL`). Retained without deletion for
backward compatibility of the `GenFam` syntactic helpers and zero-promise compilers.

# Pillar CDPs: Discharging the `IsBoundedError` Seam via Exact Classical Compilers

This file upgrades the pillar recognizers whose repository classical compilers are **exact
on every circuit** (with no BQP bounded-error promise gap) to complete-on-fragment decision
procedures for the intrinsic induced language `d.inducedLang`:

1. **Cutwidth (full pillar):** `CutwidthUniform.compileCutwidth_correct` +
   `CutwidthCore.cutwidthSimAccept_iff_accepts` are exact (`iff`) on every circuit.
2. **SymSubspace (full pillar):** `SymSubspaceUniform.compileSymSubspace_correct` +
   `SymSubspaceCore.symSubspaceSimAccept_iff_accepts` are exact (`iff`) on every
   symmetric-subspace circuit.
3. **Matchgate (house4-free subfragment):** General `MatchgateUniform.compileMatchgate`
   tests `matchgateDiag < 0` (i.e. `Pr[accept] > 1/2`), which only matches `accepts`
   (`Pr[accept] ≥ 2/3`) under `IsBoundedError` when `opsHouse4Count ops ≥ 1`. When
   `usesHouse4 d = false` (`opsHouse4Count ops = 0`, so `4^0 = 1`), `matchgateAcceptWeight_eq`
   makes `matchgateDiag < 0 ↔ accepts` exact without any promise. General house4-containing
   Matchgate remains one-sided.
4. **StabRank (kept one-sided):** `StabRankUniform.compileStabSplit_eval` tests
   `0 < stabSplitSimExp` (`Pr[accept] > 1/2`), not `3 * stabSplitSimExp ≥ 2^s`
   (`Pr[accept] ≥ 2/3`), so `StabRank` remains one-sided under `IsBoundedError`.

Honest caveat: as in `WidenedCDP.lean`, completeness holds **restricted to each accepted
fragment** (every family in the fragment has `d.inducedLang ∈ UniformP`). A `false`
verdict only means "outside the fragment", never computational hardness, and none of this
resolves `P` vs `BQP`.
-/

namespace PvsBQP
namespace FalsifierDSL

open PvsBQP.CutwidthCore
open PvsBQP.CutwidthUniform
open PvsBQP.SymSubspaceCore
open PvsBQP.SymSubspaceUniform
open PvsBQP.MatchgateCore
open PvsBQP.MatchgateUniform

/-! ## 1. Cutwidth Pillar — Full Complete-on-Fragment CDP -/

/-- **PROVED (zero-promise):** Every `GenFam` accepted by `decideCutwidth` has its
    intrinsic `inducedLang` in `UniformP`, with **no** `IsBoundedError` or
    `DecidesQuantum` hypothesis. -/
theorem cutwidth_inducedLang_in_uniformP (d : GenFam)
    (hYes : decideCutwidth d = true) :
    UniformP d.inducedLang := by
  have hLog := decideCutwidth_sound d hYes
  have hU := GenFam.eval_pUniform d
  have hAnc := GenFam.eval_ancillas_poly d
  have hGates := GenFam.eval_gates_poly d
  have hSize := compileCutwidth_size_poly d.eval hAnc hGates hLog
  refine ⟨fun n => compileCutwidth (d.eval n),
    compileCutwidth_pUniform d.eval hU hAnc hGates hLog,
    hSize.1, hSize.2, ?_⟩
  intro x
  change d.inducedLang x ↔
    evalClassical (compileCutwidth (d.eval x.length)) (Bits.ofList x) = true
  rw [compileCutwidth_correct (d.eval x.length) (Bits.ofList x)]
  exact (cutwidthSimAccept_iff_accepts (d.eval x.length) (Bits.ofList x)).symm

/-- **PROVED, two-sided on the Cutwidth fragment:**
    On families accepted by `decideCutwidth`, `decideCutwidth d = true ↔ UniformP d.inducedLang`. -/
theorem cutwidth_decides_uniformP_both_ways (d : GenFam)
    (hd : decideCutwidth d = true) :
    decideCutwidth d = true ↔ UniformP d.inducedLang :=
  ⟨fun _ => cutwidth_inducedLang_in_uniformP d hd, fun _ => hd⟩

/-! ## 2. SymSubspace (Dicke) Pillar — Full Complete-on-Fragment CDP -/

/-- **PROVED (zero-promise):** Every `GenFam` accepted by `decideSymSubspace` has its
    intrinsic `inducedLang` in `UniformP`, with **no** `IsBoundedError` or
    `DecidesQuantum` hypothesis. -/
theorem symSubspace_inducedLang_in_uniformP (d : GenFam)
    (hYes : decideSymSubspace d = true) :
    UniformP d.inducedLang := by
  have hSym := decideSymSubspace_sound d hYes
  have hU := GenFam.eval_pUniform d
  have hAnc := GenFam.eval_ancillas_poly d
  have hGates := GenFam.eval_gates_poly d
  have hSize := compileSymSubspace_size_poly d.eval hAnc hGates
  refine ⟨fun n => compileSymSubspace (d.eval n),
    compileSymSubspace_pUniform d.eval hU hAnc hGates,
    hSize.1, hSize.2, ?_⟩
  intro x
  obtain ⟨ops, hgates, hvalid⟩ := hSym x.length
  have hparse : parseSymOps (d.eval x.length).gates = ops := by
    rw [hgates, parseSymOps_opsGates ops hvalid]
  change d.inducedLang x ↔
    evalClassical (compileSymSubspace (d.eval x.length)) (Bits.ofList x) = true
  rw [compileSymSubspace_correct (d.eval x.length) (Bits.ofList x), hparse]
  exact (symSubspaceSimAccept_iff_accepts (d.eval x.length) ops hgates (Bits.ofList x)).symm

/-- **PROVED, two-sided on the SymSubspace fragment:**
    On families accepted by `decideSymSubspace`,
    `decideSymSubspace d = true ↔ UniformP d.inducedLang`. -/
theorem symSubspace_decides_uniformP_both_ways (d : GenFam)
    (hd : decideSymSubspace d = true) :
    decideSymSubspace d = true ↔ UniformP d.inducedLang :=
  ⟨fun _ => symSubspace_inducedLang_in_uniformP d hd, fun _ => hd⟩

/-! ## 3. Matchgate Pillar — House4-Free Subfragment Complete-on-Fragment CDP -/

/-- Decidable syntactic checker for the house4-free Matchgate subfragment. -/
def decideMatchgateNoHouse4 (d : GenFam) : Bool :=
  decideMatchgate d && !usesHouse4 d

/-- **EXACT EQUIVALENCE WHEN `opsHouse4Count ops = 0` (no promise needed):**
    When there are no `house4` gates (`4^0 = 1`), `matchgateAcceptWeight_eq` forces
    `2 * acceptWeight = 2^H * (1 - matchgateDiag)`. Since `matchgateDiag : Int`,
    `matchgateDiag < 0` forces `1 - matchgateDiag ≥ 2`, hence `acceptWeight ≥ 2^H`,
    which implies `accepts` (`3 * acceptWeight ≥ 2 * 2^H`) with zero promise gap. -/
theorem matchgateSimAccept_iff_accepts_of_house4_zero {n : Nat} (c : QuantumCircuit n)
    (ops : List (MatchgateOp (n + c.ancillas)))
    (hgates : c.gates = opsGates ops)
    (hz : opsHouse4Count ops = 0)
    (x : Bits n) :
    matchgateSimAccept c ops x = true ↔ accepts (runQuantum c x) c.output := by
  have hanc : 0 < opsHouse4Count ops → 0 < c.ancillas ∧ opsPreservesFirst ops = true := by
    intro hp; omega
  constructor
  · intro hsim
    unfold matchgateSimAccept at hsim
    rw [decide_eq_true_iff] at hsim
    have heq := matchgateAcceptWeight_eq c ops hgates hanc x
    rw [hz] at heq
    have hpow4 : ((4 ^ 0 : Nat) : Int) = 1 := rfl
    rw [hpow4] at heq
    have h2pos : (0 : Int) ≤ ((2 ^ hCount c.gates : Nat) : Int) := Int.natCast_nonneg _
    have hmul : ((2 ^ hCount c.gates : Nat) : Int) * 2 ≤
        ((2 ^ hCount c.gates : Nat) : Int) * (1 - matchgateDiag c ops x) :=
      Int.mul_le_mul_of_nonneg_left (by omega) h2pos
    have haw : ((2 ^ hCount c.gates : Nat) : Int) ≤
        (acceptWeight (runQuantum c x) c.output : Int) := by
      omega
    unfold accepts
    rw [hadamards_runQuantum]
    omega
  · exact matchgateSimAccept_of_accepts c ops hgates hanc x

private theorem mg_ops_append' {m : Nat} (a b : List (MatchgateOp m)) :
    opsGates (a ++ b) = opsGates a ++ opsGates b := by
  induction a with
  | nil => rfl
  | cons o os ih => simp [MatchgateCore.opsGates, ih, List.append_assoc]

private theorem mg_house_append' {m : Nat} (a b : List (MatchgateOp m)) :
    opsHouse4Count (a ++ b) = opsHouse4Count a + opsHouse4Count b := by
  induction a with
  | nil => simp [opsHouse4Count]
  | cons o os ih => cases o <;> simp [opsHouse4Count, ih] <;> omega

private theorem mg_flat_expand' {α : Type} {m : Nat} (xs : List α) (f : α → List (MatchgateOp m)) :
    opsGates (xs.flatMap f) = xs.flatMap (fun x => opsGates (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, mg_ops_append', ih]

private theorem mg_house_flat_zero' {α : Type} {m : Nat} (xs : List α)
    (f : α → List (MatchgateOp m))
    (h : ∀ x ∈ xs, opsHouse4Count (f x) = 0) :
    opsHouse4Count (xs.flatMap f) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, mg_house_append']
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

private theorem mg_gen_nohouse' {m : Nat} (i : Nat) (g : MatchgateGen)
    (h : g.isHouse4 = false) :
    opsHouse4Count (g.toOps (m := m) i) = 0 := by
  cases g with
  | mgHouse4 _ => simp [MatchgateGen.isHouse4] at h
  | mgX _ | mgZ _ | mgGHH _ | mgFSWAP _ =>
    simp only [MatchgateGen.toOps]
    split <;> rfl

/-- Soundness of `decideMatchgateNoHouse4`: every accepted family expands to canonical
    matchgate ops with `opsHouse4Count ops = 0`. -/
theorem decideMatchgateNoHouse4_sound (d : GenFam) (h : decideMatchgateNoHouse4 d = true)
    (n : Nat) :
    ∃ ops : List (MatchgateOp (n + (d.eval n).ancillas)),
      (d.eval n).gates = opsGates ops ∧ opsHouse4Count ops = 0 := by
  have hh : decideMatchgate d = true ∧ usesHouse4 d = false := by
    simpa only [decideMatchgateNoHouse4, Bool.and_eq_true, Bool.not_eq_true'] using h
  have hblocks : d.blocks.all (isMatchgateBlock d.ancSpec.minConst) = true := by
    exact (Bool.and_eq_true _ _ |>.mp hh.1).1
  let m := n + d.actualAncillas n
  let os : List (MatchgateOp m) := d.blocks.flatMap (GenBlock.matchgateOps m n)
  refine ⟨os, ?_, ?_⟩
  · change d.blocks.flatMap (GenBlock.emit (m := m) n) =
      opsGates (d.blocks.flatMap (GenBlock.matchgateOps m n))
    rw [mg_flat_expand']
    have aux : ∀ (bs : List GenBlock),
        (∀ b ∈ bs, isMatchgateBlock d.ancSpec.minConst b = true) →
        bs.flatMap (GenBlock.emit (m := m) n) =
          bs.flatMap (fun b => opsGates (GenBlock.matchgateOps (m := m) n b)) := by
      intro bs
      induction bs with
      | nil => intro _; rfl
      | cons b bs ih =>
        intro hs
        simp only [List.flatMap_cons]
        rw [ih (fun x hx => hs x (by simp [hx]))]
        congr 1
        have hbx := hs b (by simp)
        cases b <;> try contradiction
        case matchgateLoop iters ops =>
          simp only [GenBlock.emit, GenBlock.matchgateOps]
          rw [mg_flat_expand']
          apply congrArg (fun f => (List.range (iters.eval n)).flatMap f)
          funext i
          exact (mg_flat_expand' ops _).symm
    exact aux d.blocks (fun b hb => List.all_eq_true.mp hblocks b hb)
  · apply mg_house_flat_zero'
    intro b hb
    have hn := List.any_eq_false.mp hh.2 b hb
    cases b <;> try rfl
    case matchgateLoop iters ops =>
      apply mg_house_flat_zero'
      intro i _
      apply mg_house_flat_zero'
      intro op hop
      apply mg_gen_nohouse'
      have hn' : ops.any MatchgateGen.isHouse4 = false := by
        change ¬ (ops.any MatchgateGen.isHouse4 = true) at hn
        simpa using hn
      have := List.any_eq_false.mp hn' op hop
      simpa using this

/-- **PROVED (zero-promise):** Every `GenFam` accepted by `decideMatchgateNoHouse4` has its
    intrinsic `inducedLang` in `UniformP`, with **no** `IsBoundedError` or
    `DecidesQuantum` hypothesis. -/
theorem matchgateNoHouse4_inducedLang_in_uniformP (d : GenFam)
    (hYes : decideMatchgateNoHouse4 d = true) :
    UniformP d.inducedLang := by
  have hU := GenFam.eval_pUniform d
  have hAnc := GenFam.eval_ancillas_poly d
  have hGates := GenFam.eval_gates_poly d
  have hSize := compileMatchgate_size_poly d.eval hAnc hGates
  refine ⟨fun n => compileMatchgate (d.eval n),
    compileMatchgate_pUniform d.eval hU hAnc hGates,
    hSize.1, hSize.2, ?_⟩
  intro x
  obtain ⟨ops, hgates, hz⟩ := decideMatchgateNoHouse4_sound d hYes x.length
  have hparse : parseMatchgate (d.eval x.length).gates = ops := by
    rw [hgates, parseMatchgate_opsGates]
  change d.inducedLang x ↔
    evalClassical (compileMatchgate (d.eval x.length)) (Bits.ofList x) = true
  rw [compileMatchgate_correct (d.eval x.length) (Bits.ofList x), hparse]
  exact (matchgateSimAccept_iff_accepts_of_house4_zero (d.eval x.length) ops hgates hz (Bits.ofList x)).symm

/-- **PROVED, two-sided on the house4-free Matchgate fragment:**
    On families accepted by `decideMatchgateNoHouse4`,
    `decideMatchgateNoHouse4 d = true ↔ UniformP d.inducedLang`. -/
theorem matchgateNoHouse4_decides_uniformP_both_ways (d : GenFam)
    (hd : decideMatchgateNoHouse4 d = true) :
    decideMatchgateNoHouse4 d = true ↔ UniformP d.inducedLang :=
  ⟨fun _ => matchgateNoHouse4_inducedLang_in_uniformP d hd, fun _ => hd⟩

/-! ## 4. Union of Upgraded Pillar CDPs -/

/-- Union checker covering all pillar fragments upgraded to zero-promise CDPs:
    Cutwidth, SymSubspace, and house4-free Matchgate. -/
def decidePillarCDP (d : GenFam) : Bool :=
  decideCutwidth d || decideSymSubspace d || decideMatchgateNoHouse4 d

/-- **PROVED (zero-promise):** Every family in the upgraded pillar CDP union has
    `d.inducedLang ∈ UniformP`. -/
theorem pillarCDP_inducedLang_in_uniformP (d : GenFam)
    (hYes : decidePillarCDP d = true) :
    UniformP d.inducedLang := by
  unfold decidePillarCDP at hYes
  simp only [Bool.or_eq_true] at hYes
  rcases hYes with (h | h) | h
  · exact cutwidth_inducedLang_in_uniformP d h
  · exact symSubspace_inducedLang_in_uniformP d h
  · exact matchgateNoHouse4_inducedLang_in_uniformP d h

/-- **PROVED, two-sided on the upgraded pillar CDP union:**
    `decidePillarCDP d = true ↔ UniformP d.inducedLang` on accepted families. -/
theorem pillarCDP_decides_uniformP_both_ways (d : GenFam)
    (hd : decidePillarCDP d = true) :
    decidePillarCDP d = true ↔ UniformP d.inducedLang :=
  ⟨fun _ => pillarCDP_inducedLang_in_uniformP d hd, fun _ => hd⟩

/-! ## 5. Kernel-Checked `rfl` Demos (Including Hadamard-Containing Families) -/

-- Cutwidth demo (contains Hadamards: `isHFree cwWindowDemo = false`).
theorem demo_pillarCDP_cwWindow : decideCutwidth cwWindowDemo = true := rfl
theorem demo_pillarCDP_cwWindow_union : decidePillarCDP cwWindowDemo = true := rfl
theorem demo_pillarCDP_cwWindow_hasH : isHFree cwWindowDemo = false := rfl

/-- Zero-promise `UniformP` certificate for the Hadamard-containing `cwWindowDemo`. -/
theorem cwWindowDemo_inducedLang_in_uniformP : UniformP cwWindowDemo.inducedLang :=
  cutwidth_inducedLang_in_uniformP cwWindowDemo demo_pillarCDP_cwWindow

-- SymSubspace demo (contains Hadamards and escapes Matchgate/Cutwidth/StabRank).
theorem demo_pillarCDP_symSubspace : decideSymSubspace symSubspaceDemo = true := rfl
theorem demo_pillarCDP_symSubspace_union : decidePillarCDP symSubspaceDemo = true := rfl

/-- Zero-promise `UniformP` certificate for `symSubspaceDemo` (no `IsBoundedError` needed). -/
theorem symSubspaceDemo_inducedLang_in_uniformP_zeroPromise :
    UniformP symSubspaceDemo.inducedLang :=
  symSubspace_inducedLang_in_uniformP symSubspaceDemo demo_pillarCDP_symSubspace

-- House4-free Matchgate demo (contains Hadamards via `mgGHH`).
theorem demo_pillarCDP_mgPath : decideMatchgateNoHouse4 mgPathDemo = true := rfl
theorem demo_pillarCDP_mgPath_union : decidePillarCDP mgPathDemo = true := rfl

/-- Zero-promise `UniformP` certificate for `mgPathDemo`. -/
theorem mgPathDemo_inducedLang_in_uniformP : UniformP mgPathDemo.inducedLang :=
  matchgateNoHouse4_inducedLang_in_uniformP mgPathDemo demo_pillarCDP_mgPath

#print axioms cutwidth_inducedLang_in_uniformP
#print axioms cutwidth_decides_uniformP_both_ways
#print axioms symSubspace_inducedLang_in_uniformP
#print axioms symSubspace_decides_uniformP_both_ways
#print axioms matchgateSimAccept_iff_accepts_of_house4_zero
#print axioms matchgateNoHouse4_inducedLang_in_uniformP
#print axioms matchgateNoHouse4_decides_uniformP_both_ways
#print axioms pillarCDP_inducedLang_in_uniformP
#print axioms pillarCDP_decides_uniformP_both_ways
#print axioms cwWindowDemo_inducedLang_in_uniformP
#print axioms symSubspaceDemo_inducedLang_in_uniformP_zeroPromise
#print axioms mgPathDemo_inducedLang_in_uniformP

end FalsifierDSL
end PvsBQP
