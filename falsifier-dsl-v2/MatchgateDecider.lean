import MatchgateCore
import MatchgateUniform
import FalsifierDSL

/-!
**Deprecated (wired to `main`):** Standalone duplicate pillar decider; bridged and
subsumed by `MainPillarCDPS.lean` (which wires `CDPS` directly onto `main`'s 8
`BenchmarkSuite.*CDP` checkers in `PvsBQP.PillarDSL`). Retained without deletion for
backward compatibility of the `GenFam` syntactic helpers and zero-promise compilers.

# Decidable Matchgate Pillar Checker on `GenFam` (`MatchgateDecider`)

Compiled and wired to `PvsBQP.MatchgateCore.IsMatchgateCircuit` and
`PvsBQP.MatchgateUniform.matchgate_in_uniformP` (v2.3.0, commit `74e7b5f`).
-/

namespace PvsBQP
namespace FalsifierDSL

open PvsBQP.MatchgateCore
open PvsBQP.MatchgateUniform

/-! ## 1. Finite Syntactic Checkers on `MatchgateGen` and `GenFam` -/

/-- Whether a `WireExpr` is statically guaranteed to evaluate to `> 0` for all `n` and `i`.
    Matches the `0 < j.val` condition in `MatchgateCore.opPreservesFirst`. -/
def wireExprPos (minM : Nat) : WireExpr → Bool
  | .const k => decide (0 < k)
  | .loopPlus off => decide (0 < off)
  | .stridePlus _ off => decide (0 < off)
  | .lastAncilla => decide (1 < minM)

/-- Whether a `MatchgateGen` is `.mgHouse4`. -/
def MatchgateGen.isHouse4 : MatchgateGen → Bool
  | .mgHouse4 _ => true
  | _ => false

/-- Static analogue of `MatchgateCore.opPreservesFirst`: every non-`mgHouse4` generator
    must stay off wire `0` (`0 < j.val`), while `mgHouse4` preserves wire `0` by construction. -/
def MatchgateGen.preservesFirst (minM : Nat) : MatchgateGen → Bool
  | .mgX j => wireExprPos minM j
  | .mgZ j => wireExprPos minM j
  | .mgGHH j => wireExprPos minM j
  | .mgFSWAP j => wireExprPos minM j
  | .mgHouse4 _ => true

/-- Static wire-range sanity for a single `MatchgateGen` given minimum total wires `minM`. -/
def MatchgateGen.wellTyped (minM : Nat) : MatchgateGen → Bool
  | .mgX (.const k) => decide (k < minM)
  | .mgZ (.const k) => decide (k < minM)
  | .mgGHH (.const k) => decide (k + 1 < minM)
  | .mgFSWAP (.const k) => decide (k + 1 < minM)
  | .mgHouse4 (.const k) => decide (0 < k ∧ k + 3 < minM)
  | .mgX _ => decide (0 < minM)
  | .mgZ _ => decide (0 < minM)
  | .mgGHH _ => decide (1 < minM)
  | .mgFSWAP _ => decide (1 < minM)
  | .mgHouse4 j => wireExprPos minM j && decide (4 < minM)

/-- Check that a `GenBlock` is a valid matchgate-only block. -/
def isMatchgateBlock (minM : Nat) : GenBlock → Bool
  | .matchgateLoop _ ops => ops.all (MatchgateGen.wellTyped minM)
  | _ => false

/-- Whether any block in `d.blocks` uses `.mgHouse4`. -/
def usesHouse4 (d : GenFam) : Bool :=
  d.blocks.any fun
    | .matchgateLoop _ ops => ops.any MatchgateGen.isHouse4
    | _ => false

/-- Whether every generator in `d.blocks` statically satisfies `MatchgateGen.preservesFirst`. -/
def allPreserveFirst (d : GenFam) : Bool :=
  let minM := d.ancSpec.minConst
  d.blocks.all fun
    | .matchgateLoop _ ops => ops.all (MatchgateGen.preservesFirst minM)
    | _ => false

/-- **Total, terminating decision procedure for the Matchgate pillar on `GenFam`.**
    Runs in `O(|d.blocks| + ∑ |ops|)` with no search over `n`. -/
def decideMatchgate (d : GenFam) : Bool :=
  let minM := d.ancSpec.minConst
  d.blocks.all (isMatchgateBlock minM) &&
  (!usesHouse4 d || (decide (0 < d.ancSpec.minConst) && allPreserveFirst d))

/-- Prop wrapper with an automatic `Decidable` instance. -/
def IsDSLMatchgate (d : GenFam) : Prop :=
  decideMatchgate d = true

instance (d : GenFam) : Decidable (IsDSLMatchgate d) :=
  inferInstanceAs (Decidable (decideMatchgate d = true))

/-! ## 2. Soundness Against `MatchgateUniform.matchgate_in_uniformP` -/

private theorem mg_ops_append {m : Nat} (a b : List (MatchgateOp m)) :
    opsGates (a ++ b) = opsGates a ++ opsGates b := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [opsGates, ih, List.append_assoc]

private theorem mg_preserve_append {m : Nat} (a b : List (MatchgateOp m)) :
    opsPreservesFirst (a ++ b) = (opsPreservesFirst a && opsPreservesFirst b) := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [opsPreservesFirst, ih, Bool.and_assoc]

private theorem mg_house_append {m : Nat} (a b : List (MatchgateOp m)) :
    opsHouse4Count (a ++ b) = opsHouse4Count a + opsHouse4Count b := by
  induction a with
  | nil => simp [opsHouse4Count]
  | cons x xs ih => simp [opsHouse4Count, ih, Nat.add_assoc]

private theorem mg_flat_expand {α : Type} {m : Nat} (xs : List α) (f : α → List (MatchgateOp m)) :
    opsGates (xs.flatMap f) = xs.flatMap (fun x => opsGates (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [mg_ops_append, ih]

private theorem mg_flat_preserve {α : Type} {m : Nat} (xs : List α) (f : α → List (MatchgateOp m))
    (h : ∀ x ∈ xs, opsPreservesFirst (f x) = true) :
    opsPreservesFirst (xs.flatMap f) = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, mg_preserve_append, Bool.and_eq_true]
    exact ⟨h x (by simp), ih (fun y hy => h y (by simp [hy]))⟩

private def mgStart {m : Nat} : MatchgateOp m → Nat
  | .mgX j => j.val
  | .mgZ j => j.val
  | .mgGHH j _ => j.val
  | .mgFSWAP j _ => j.val
  | .mgHouse4 j _ => j.val

private theorem mg_op_facts {m : Nat} (i : Nat) (g : MatchgateGen) (o : MatchgateOp m)
    (ho : o ∈ g.toOps (m := m) i) :
    mgStart o = (match g with
      | .mgX j | .mgZ j | .mgGHH j | .mgFSWAP j | .mgHouse4 j => j.eval m i) ∧
    (opIsHouse4 o = 0 ∨ g.isHouse4 = true) := by
  cases g <;> simp only [MatchgateGen.toOps] at ho <;> split at ho <;>
    simp_all [mgStart, opIsHouse4, MatchgateGen.isHouse4]

private theorem mg_preserve_start {m : Nat} (o : MatchgateOp m) (h : 0 < mgStart o) :
    opPreservesFirst o = true := by
  cases o <;> simp_all [mgStart, opPreservesFirst]

private theorem wireExprPos_sound (minM m i : Nat) (w : WireExpr)
    (hm : minM ≤ m) (h : wireExprPos minM w = true) :
    0 < w.eval m i := by
  cases w <;> simp only [wireExprPos, decide_eq_true_eq] at h <;>
    simp only [WireExpr.eval] <;> omega

private theorem mg_gen_preserve {m : Nat} (minM i : Nat) (g : MatchgateGen)
    (hm : minM ≤ m) (h : g.preservesFirst minM = true) :
    opsPreservesFirst (g.toOps (m := m) i) = true := by
  have hall : ∀ o ∈ g.toOps (m := m) i, opPreservesFirst o = true := by
    intro o ho
    obtain ⟨hs, _⟩ := mg_op_facts i g o ho
    cases g with
    | mgHouse4 j =>
      simp only [MatchgateGen.toOps] at ho
      split at ho
      · simp only [List.mem_singleton] at ho
        subst o
        rfl
      · simp at ho
    | mgX j => exact mg_preserve_start o (hs ▸ wireExprPos_sound minM m i j hm h)
    | mgZ j => exact mg_preserve_start o (hs ▸ wireExprPos_sound minM m i j hm h)
    | mgGHH j => exact mg_preserve_start o (hs ▸ wireExprPos_sound minM m i j hm h)
    | mgFSWAP j => exact mg_preserve_start o (hs ▸ wireExprPos_sound minM m i j hm h)
  generalize g.toOps (m := m) i = os at *
  induction os with
  | nil => rfl
  | cons o os ih =>
    simp only [opsPreservesFirst, Bool.and_eq_true]
    exact ⟨hall o (by simp), ih (fun x hx => hall x (by simp [hx]))⟩

private theorem mg_house_flat_zero {α : Type} {m : Nat} (xs : List α)
    (f : α → List (MatchgateOp m)) (h : ∀ x ∈ xs, opsHouse4Count (f x) = 0) :
    opsHouse4Count (xs.flatMap f) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, mg_house_append]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

private theorem mg_gen_nohouse {m : Nat} (i : Nat) (g : MatchgateGen)
    (h : g.isHouse4 = false) : opsHouse4Count (g.toOps (m := m) i) = 0 := by
  cases g <;> simp only [MatchgateGen.isHouse4] at h <;> try contradiction
  all_goals
    simp only [MatchgateGen.toOps]
    split <;> rfl

/-- **PROVED:** Every accepted Matchgate DSL family expands into the repository's canonical
    matchgate circuits for every input length. -/
theorem decideMatchgate_sound (d : GenFam) (h : decideMatchgate d = true) :
    IsMatchgateFamily d.eval := by
  intro n
  let m := n + d.actualAncillas n
  let os : List (MatchgateOp m) := d.blocks.flatMap (GenBlock.matchgateOps m n)
  have hh : (d.blocks.all (isMatchgateBlock d.ancSpec.minConst) = true) ∧
      ((!usesHouse4 d || (decide (0 < d.ancSpec.minConst) && allPreserveFirst d)) = true) := by
    simpa only [decideMatchgate, Bool.and_eq_true] using h
  refine ⟨os, ?_, ?_⟩
  · change d.blocks.flatMap (GenBlock.emit (m := m) n) =
      opsGates (d.blocks.flatMap (GenBlock.matchgateOps m n))
    rw [mg_flat_expand]
    have hb := hh.1
    -- Expansion agrees on every accepted block.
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
          rw [mg_flat_expand]
          apply congrArg (fun f => (List.range (iters.eval n)).flatMap f)
          funext i
          exact (mg_flat_expand ops _).symm
    exact aux d.blocks (fun b hb' => List.all_eq_true.mp hb b hb')
  · intro hp
    have hcond : usesHouse4 d = true →
        0 < d.ancSpec.minConst ∧ allPreserveFirst d = true := by
      intro hu
      have := hh.2
      simpa [hu] using this
    have hmin : d.ancSpec.minConst ≤ m := by
      dsimp [m]
      unfold GenFam.actualAncillas PolySpec.eval
      split <;> omega
    have hanc : 0 < d.ancSpec.minConst → 0 < (d.eval n).ancillas := by
      intro ha
      change 0 < d.actualAncillas n
      unfold GenFam.actualAncillas PolySpec.eval
      split <;> omega
    cases hu : usesHouse4 d with
    | true =>
      obtain ⟨ha, hpres⟩ := hcond hu
      refine ⟨hanc ha, ?_⟩
      apply mg_flat_preserve
      intro b hb
      have hbpres := List.all_eq_true.mp hpres b hb
      cases b <;> try contradiction
      case matchgateLoop iters ops =>
        simp only [GenBlock.matchgateOps]
        apply mg_flat_preserve
        intro i _
        apply mg_flat_preserve
        intro op hop
        exact mg_gen_preserve _ _ _ hmin (List.all_eq_true.mp hbpres op hop)
    | false =>
      have hz : opsHouse4Count os = 0 := by
        apply mg_house_flat_zero
        intro b hb
        have hn := List.any_eq_false.mp hu b hb
        cases b <;> try rfl
        case matchgateLoop iters ops =>
          apply mg_house_flat_zero
          intro i _
          apply mg_house_flat_zero
          intro op hop
          apply mg_gen_nohouse
          have hn' : ops.any MatchgateGen.isHouse4 = false := by
            change ¬ (ops.any MatchgateGen.isHouse4 = true) at hn
            simpa using hn
          have := List.any_eq_false.mp hn' op hop
          simpa using this
      have hp' : 0 < opsHouse4Count os := hp
      exact False.elim (by omega)

/-- **End-to-end soundness (general external language):** A `true` verdict from `decideMatchgate d`
    plus `DecidesQuantum d.eval L` fires the repo's real `matchgate_in_uniformP`. -/
theorem dsl_matchgate_in_uniformP {L : Language} (d : GenFam)
    (hDec : DecidesQuantum d.eval L)
    (hYes : decideMatchgate d = true) :
    UniformP L :=
  matchgate_in_uniformP
    (GenFam.eval_pUniform d)
    (GenFam.eval_ancillas_poly d)
    (GenFam.eval_gates_poly d)
    hDec
    (decideMatchgate_sound d hYes)

/-- **Tightened-seam soundness (canonical induced language):** Requires only the intrinsic
    BQP gap `IsBoundedError d.eval` — no external language alignment promise. -/
theorem dsl_matchgate_inducedLang_in_uniformP (d : GenFam)
    (hGap : IsBoundedError d.eval)
    (hYes : decideMatchgate d = true) :
    UniformP d.inducedLang :=
  dsl_matchgate_in_uniformP d (d.decides_inducedLang hGap) hYes

/-- **Zero-promise soundness (H-free fragment):** Completely discharges `DecidesQuantum`
    inside the DSL whenever `isHFree d = true`. -/
theorem dsl_matchgate_hFree_in_uniformP (d : GenFam)
    (hHFree : isHFree d = true)
    (hYes : decideMatchgate d = true) :
    UniformP d.inducedLang :=
  dsl_matchgate_in_uniformP d (d.decides_inducedLang_of_isHFree hHFree) hYes

/-! ## 3. Worked Example: Nearest-Neighbor Path Matchgate Family -/

/-- Toy DSL family: 2 ancillas (so `minConst = 2`), one linear sweep of `mgGHH` and `mgFSWAP`
    on adjacent wires, plus an `mgX` on wire `1`. -/
def mgPathDemo : GenFam where
  ancSpec := { coeff := 0, degree := 0, minConst := 2 }
  outputExpr := .const 1
  globalWires := [1]
  blocks :=
    [ .matchgateLoop { coeff := 1, degree := 1, minConst := 0 }
        [ .mgGHH (.loopPlus 0), .mgFSWAP (.loopPlus 0) ]
    , .matchgateLoop { coeff := 0, degree := 0, minConst := 1 }
        [ .mgX (.const 1) ]
    ]

/-- Kernel-checked finite decision on `mgPathDemo`. -/
theorem decideMatchgate_mgPathDemo : decideMatchgate mgPathDemo = true := rfl

end FalsifierDSL
end PvsBQP
