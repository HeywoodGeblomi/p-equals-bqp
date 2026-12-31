import StrongRejectWitness

/-!
# NormMaxCDPS: a gate-cancellation normalizer in front of `maxCDPS`

`StrongRejectWitness.lean` showed that `maxCDPS` reads syntax only: `strongRejectWitness`
computes exact `n`-bit parity onto wire `0`, yet padding its loop body with cancelling
`H 0; H 0` and `Toffoli 1 2 0; Toffoli 1 2 0` pairs makes all 8 components of `maxCDPS`
reject it.

This file puts a **stack-based adjacent self-inverse gate-cancellation normalizer**
(`cancelPairs` / `normalizeGenFam`) in front of `maxCDPS`:

1. **Normalizer (`cancelPairs`, `normalizeGenBlock`, `normalizeGenFam`):**
   Runs a single-pass stack reducer over every `List RawGateGen` loop body
   (`rawLoop`, `windowedLoop`, `stabSplitLoop`), cancelling adjacent identical
   self-inverse gates — `X·X`, `H·H`, `CNOT·CNOT`, and `Toffoli·Toffoli` with matching
   wire expressions — including nested cancellations (e.g. `H 0; T; T; H 0 → []`).
2. **Semantic preservation (`normalizeGenFam_inducedLang_iff`):**
   Proves `(normalizeGenFam d).inducedLang x ↔ d.inducedLang x` for every `d : GenFam`
   and `x : List Bool`, handling `H²` via exact dyadic rescaling (`scalePow2`).
3. **Normalized CDPS (`normMaxCDPS`, `normUnionCDPS`):**
   - `normMaxCDPS` runs `maxCDPS` on `normalizeGenFam d`, inheriting soundness and
     both-ways completeness on the preimage fragment with no bounded-error promise.
   - `normUnionCDPS := CDPS.union maxCDPS normMaxCDPS` conservatively extends `maxCDPS`
     (`normUnion_extends_maxCDPS`) and **strictly** widens it
     (`normUnionCDPS_strictly_extends_maxCDPS`): `strongRejectWitness` is now accepted
     by `rfl` (`normMaxCDPS_accepts_strongRejectWitness`).
4. **Honest next horizon (`commutingRejectWitness`):**
   Adjacent cancellation still cannot look across commuting gates. Separating the
   cancelling pairs by commuting gates (`H 0; X 1; H 0; X 1` and
   `Toffoli 1 2 0; X 0; Toffoli 1 2 0; X 0`) leaves the loop body unchanged under
   `cancelPairs`, so `normUnionCDPS` still rejects `commutingRejectWitness`, even though
   it computes exact `n`-bit parity and lies in `UniformP`. This proves
   `¬ RejectImpliesNotUniformP normUnionCDPS` with a nontrivial language.

## Honest caveat
Completeness is **per fragment** (here, the preimage of `maxCDPS.fragment` under
adjacent-pair cancellation, unioned with `maxCDPS.fragment`). A `false` verdict means
only that the family lies outside this normalized union, **not** that its language lies
outside `P`. None of this resolves `P` vs `BQP`.
-/

namespace PvsBQP
namespace FalsifierDSL

/-! ## 1. Stack-based adjacent self-inverse gate cancellation -/

/-- Single-pass stack reducer cancelling adjacent identical `RawGateGen`s
    (`x`, `h`, `cnot`, `toffoli`), including nested pairs. -/
def cancelPairsStep (acc : List RawGateGen) : List RawGateGen → List RawGateGen
  | [] => acc.reverse
  | g :: gs =>
    match acc with
    | a :: rest =>
      if g == a then cancelPairsStep rest gs
      else cancelPairsStep (g :: a :: rest) gs
    | [] => cancelPairsStep [g] gs

/-- Cancel adjacent (and nested) identical self-inverse `RawGateGen` pairs in a gate list. -/
def cancelPairs (body : List RawGateGen) : List RawGateGen :=
  cancelPairsStep [] body

/-- Apply `cancelPairs` to every `RawGateGen` loop body inside a `GenBlock`. -/
def normalizeGenBlock : GenBlock → GenBlock
  | .windowedLoop iters stride window body => .windowedLoop iters stride window (cancelPairs body)
  | .stabSplitLoop iters splitWires body => .stabSplitLoop iters splitWires (cancelPairs body)
  | .rawLoop iters body => .rawLoop iters (cancelPairs body)
  | b => b

/-- Normalize a `GenFam` by cancelling adjacent self-inverse gate pairs in every raw-gate block. -/
def normalizeGenFam (d : GenFam) : GenFam :=
  { d with blocks := d.blocks.map normalizeGenBlock }

/-! ## 2. Self-inverse gate lemmas and semantic preservation -/

private theorem evalQGates_append_local {m : Nat} (a b : List (QGate m)) (st : QState m) :
    evalQGates (a ++ b) st = evalQGates b (evalQGates a st) := by
  simp [evalQGates, List.foldl_append]

/-- `X · X = I`. -/
theorem applyQGate_x_x {m : Nat} (t : Fin m) (st : QState m) :
    applyQGate (.x t) (applyQGate (.x t) st) = st := by
  cases st with
  | mk amp h =>
    simp only [applyQGate, QState.mk.injEq, and_true]
    funext bs
    rw [bits_flip_flip]

/-- `CNOT · CNOT = I`. -/
theorem applyQGate_cnot_cnot {m : Nat} (c t : Fin m) (h : c ≠ t) (st : QState m) :
    applyQGate (.cnot c t h) (applyQGate (.cnot c t h) st) = st := by
  cases st with
  | mk amp had =>
    simp only [applyQGate, QState.mk.injEq, and_true]
    funext bs
    by_cases hc : bs.get c = true
    · simp only [hc, ↓reduceIte]
      have hcf : (bs.flip t).get c = bs.get c := Bits.get_set_ne bs (Ne.symm h) _
      rw [hcf, hc]
      simp only [↓reduceIte, bits_flip_flip]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]

/-- Every emitted `RawGateGen` cancels itself up to an exact dyadic scale `scalePow2 k`. -/
theorem emit_self_cancel {m : Nat} (i : Nat) (g : RawGateGen) :
    ∃ k : Nat, ∀ st : QState m,
      evalQGates (g.emit (m := m) i ++ g.emit (m := m) i) st = scalePow2 k st := by
  cases g with
  | x t =>
    simp only [RawGateGen.emit]
    cases finWire m (t.eval m i) with
    | none => exact ⟨0, fun st => (scalePow2_zero st).symm⟩
    | some w =>
      refine ⟨0, fun st => ?_⟩
      simp only [List.cons_append, List.nil_append, evalQGates, List.foldl_cons, List.foldl_nil]
      rw [applyQGate_x_x, scalePow2_zero]
  | h t =>
    simp only [RawGateGen.emit]
    cases finWire m (t.eval m i) with
    | none => exact ⟨0, fun st => (scalePow2_zero st).symm⟩
    | some w =>
      refine ⟨1, fun st => ?_⟩
      simp only [List.cons_append, List.nil_append, evalQGates, List.foldl_cons, List.foldl_nil]
      exact applyQGate_h_h w st
  | cnot c t =>
    simp only [RawGateGen.emit]
    cases finWire m (c.eval m i) with
    | none => exact ⟨0, fun st => (scalePow2_zero st).symm⟩
    | some cw =>
      cases finWire m (t.eval m i) with
      | none => exact ⟨0, fun st => (scalePow2_zero st).symm⟩
      | some tw =>
        by_cases hne : cw ≠ tw
        · refine ⟨0, fun st => ?_⟩
          simp [hne, evalQGates, applyQGate_cnot_cnot, scalePow2_zero]
        · refine ⟨0, fun st => ?_⟩
          simp [hne, evalQGates, scalePow2_zero]
  | toffoli c1 c2 t =>
    simp only [RawGateGen.emit]
    cases finWire m (c1.eval m i) with
    | none => exact ⟨0, fun st => (scalePow2_zero st).symm⟩
    | some c1w =>
      cases finWire m (c2.eval m i) with
      | none => exact ⟨0, fun st => (scalePow2_zero st).symm⟩
      | some c2w =>
        cases finWire m (t.eval m i) with
        | none => exact ⟨0, fun st => (scalePow2_zero st).symm⟩
        | some tw =>
          by_cases hne : c1w ≠ tw ∧ c2w ≠ tw
          · refine ⟨0, fun st => ?_⟩
            simp [hne, evalQGates, applyQGate_toffoli_toffoli, scalePow2_zero]
          · refine ⟨0, fun st => ?_⟩
            simp [hne, evalQGates, scalePow2_zero]

/-- Stack invariant for `cancelPairsStep`: running `acc.reverse ++ gs` equals running
    `cancelPairsStep acc gs` up to an exact dyadic scale `scalePow2 k`. -/
theorem cancelPairsStep_eval {m : Nat} (i : Nat) (gs acc : List RawGateGen) :
    ∃ k : Nat, ∀ st : QState m,
      evalQGates ((acc.reverse ++ gs).flatMap (RawGateGen.emit (m := m) i)) st =
        scalePow2 k (evalQGates ((cancelPairsStep acc gs).flatMap (RawGateGen.emit (m := m) i)) st) := by
  induction gs generalizing acc with
  | nil =>
    refine ⟨0, fun st => ?_⟩
    simp only [List.append_nil, cancelPairsStep, scalePow2_zero]
  | cons g gs ih =>
    cases acc with
    | nil =>
      simp only [cancelPairsStep]
      simpa [List.reverse_nil, List.nil_append, List.reverse_singleton] using ih [g]
    | cons a rest =>
      simp only [cancelPairsStep]
      by_cases hga : g == a
      · simp only [hga, ↓reduceIte]
        have heq : g = a := eq_of_beq hga
        subst heq
        obtain ⟨k0, hk0⟩ := emit_self_cancel (m := m) i g
        obtain ⟨k1, hk1⟩ := ih rest
        refine ⟨k0 + k1, fun st => ?_⟩
        have hlist : (g :: rest).reverse ++ g :: gs =
            rest.reverse ++ [g, g] ++ gs := by
          simp [List.reverse_cons, List.append_assoc]
        rw [hlist, List.flatMap_append, List.flatMap_append,
          evalQGates_append_local, evalQGates_append_local]
        have hgg : ([g, g] : List RawGateGen).flatMap (RawGateGen.emit (m := m) i) =
            g.emit (m := m) i ++ g.emit (m := m) i := by
          simp
        rw [hgg, hk0, evalQGates_scalePow2, ← evalQGates_append_local,
          ← List.flatMap_append, hk1, scalePow2_add]
      · simp only [hga, Bool.false_eq_true, ↓reduceIte]
        have hlist : (a :: rest).reverse ++ g :: gs = (g :: a :: rest).reverse ++ gs := by
          simp [List.reverse_cons, List.append_assoc]
        rw [hlist]
        exact ih (g :: a :: rest)

/-- `cancelPairs` preserves gate-list semantics up to exact dyadic scaling `scalePow2 k`. -/
theorem cancelPairs_eval {m : Nat} (i : Nat) (body : List RawGateGen) :
    ∃ k : Nat, ∀ st : QState m,
      evalQGates (body.flatMap (RawGateGen.emit (m := m) i)) st =
        scalePow2 k (evalQGates ((cancelPairs body).flatMap (RawGateGen.emit (m := m) i)) st) := by
  simpa [cancelPairs] using cancelPairsStep_eval (m := m) i body []

private theorem evalQGates_flatMap_scalePow2 {α : Type} {m : Nat}
    (f g : α → List (QGate m))
    (hfg : ∀ a, ∃ k : Nat, ∀ st : QState m, evalQGates (f a) st = scalePow2 k (evalQGates (g a) st))
    (xs : List α) :
    ∃ k : Nat, ∀ st : QState m,
      evalQGates (xs.flatMap f) st = scalePow2 k (evalQGates (xs.flatMap g) st) := by
  induction xs with
  | nil =>
    exact ⟨0, fun st => (scalePow2_zero st).symm⟩
  | cons x xs ih =>
    obtain ⟨k1, hk1⟩ := hfg x
    obtain ⟨k2, hk2⟩ := ih
    refine ⟨k1 + k2, fun st => ?_⟩
    simp only [List.flatMap_cons, evalQGates_append_local]
    rw [hk1, evalQGates_scalePow2, hk2, scalePow2_add]

/-- `normalizeGenBlock` preserves block semantics up to exact dyadic scaling `scalePow2 k`. -/
theorem normalizeGenBlock_eval {m : Nat} (n : Nat) (b : GenBlock) :
    ∃ k : Nat, ∀ st : QState m,
      evalQGates (b.emit (m := m) n) st =
        scalePow2 k (evalQGates ((normalizeGenBlock b).emit (m := m) n) st) := by
  cases b with
  | matchgateLoop iters ops =>
    exact ⟨0, fun st => (scalePow2_zero _).symm⟩
  | symSeq ops =>
    exact ⟨0, fun st => (scalePow2_zero _).symm⟩
  | excSeq ops =>
    exact ⟨0, fun st => (scalePow2_zero _).symm⟩
  | windowedLoop iters stride window body =>
    simp only [normalizeGenBlock, GenBlock.emit]
    exact evalQGates_flatMap_scalePow2
      (fun i => body.flatMap (RawGateGen.emit (m := m) i))
      (fun i => (cancelPairs body).flatMap (RawGateGen.emit (m := m) i))
      (fun i => cancelPairs_eval i body)
      (List.range (iters.eval n))
  | rawLoop iters body =>
    simp only [normalizeGenBlock, GenBlock.emit]
    exact evalQGates_flatMap_scalePow2
      (fun i => body.flatMap (RawGateGen.emit (m := m) i))
      (fun i => (cancelPairs body).flatMap (RawGateGen.emit (m := m) i))
      (fun i => cancelPairs_eval i body)
      (List.range (iters.eval n))
  | stabSplitLoop iters splitWires body =>
    simp only [normalizeGenBlock, GenBlock.emit]
    obtain ⟨k, hk⟩ := evalQGates_flatMap_scalePow2
      (fun i => body.flatMap (RawGateGen.emit (m := m) i))
      (fun i => (cancelPairs body).flatMap (RawGateGen.emit (m := m) i))
      (fun i => cancelPairs_eval i body)
      (List.range (iters.eval n))
    refine ⟨k, fun st => ?_⟩
    rw [evalQGates_append_local, evalQGates_append_local]
    exact hk _

/-- `normalizeGenFam` preserves `runQuantum` up to exact dyadic scaling `scalePow2 k`. -/
theorem normalizeGenFam_runQuantum (d : GenFam) (n : Nat) :
    ∃ k : Nat, ∀ x : Bits n,
      runQuantum (d.eval n) x = scalePow2 k (runQuantum ((normalizeGenFam d).eval n) x) := by
  obtain ⟨k, hk⟩ := evalQGates_flatMap_scalePow2
    (fun b => GenBlock.emit (m := n + d.actualAncillas n) n b)
    (fun b => GenBlock.emit (m := n + d.actualAncillas n) n (normalizeGenBlock b))
    (fun b => normalizeGenBlock_eval n b)
    d.blocks
  refine ⟨k, fun x => ?_⟩
  show evalQGates (d.blocks.flatMap (GenBlock.emit (m := n + d.actualAncillas n) n))
      (basisState (x.padZeros (d.actualAncillas n))) =
    scalePow2 k (evalQGates ((d.blocks.map normalizeGenBlock).flatMap
      (GenBlock.emit (m := n + d.actualAncillas n) n))
      (basisState (x.padZeros (d.actualAncillas n))))
  rw [List.flatMap_map]
  exact hk _

/-- **PROVED:** `normalizeGenFam` preserves the induced language of every `GenFam`
    on every input `x`. -/
theorem normalizeGenFam_inducedLang_iff (d : GenFam) (x : List Bool) :
    (normalizeGenFam d).inducedLang x ↔ d.inducedLang x := by
  change accepts (runQuantum ((normalizeGenFam d).eval x.length) (Bits.ofList x))
      ((normalizeGenFam d).eval x.length).output ↔
    accepts (runQuantum (d.eval x.length) (Bits.ofList x))
      (d.eval x.length).output
  obtain ⟨k, hk⟩ := normalizeGenFam_runQuantum d x.length
  have hrun := hk (Bits.ofList x)
  have hout : ((normalizeGenFam d).eval x.length).output = (d.eval x.length).output := rfl
  rw [hout, hrun]
  exact (accepts_scalePow2 k
    (runQuantum ((normalizeGenFam d).eval x.length) (Bits.ofList x))
    (d.eval x.length).output).symm

/-! ## 3. `normMaxCDPS` and `normUnionCDPS` -/

/-- `maxCDPS` preceded by the adjacent self-inverse gate-cancellation normalizer. -/
def normMaxCDPS : CDPS where
  decide := fun d => maxCDPS.decide (normalizeGenFam d)
  fragment := fun d => maxCDPS.fragment (normalizeGenFam d)
  threshold := (2, 3)
  decide_iff_fragment := fun d => maxCDPS.decide_iff_fragment (normalizeGenFam d)
  sound := fun d h =>
    uniformP_of_iff (maxCDPS.sound (normalizeGenFam d) h) (normalizeGenFam_inducedLang_iff d)
  bothWays := fun d hd => by
    have hdec : maxCDPS.decide (normalizeGenFam d) = true :=
      (maxCDPS.decide_iff_fragment (normalizeGenFam d)).2 hd
    exact ⟨fun h => uniformP_of_iff (maxCDPS.sound (normalizeGenFam d) h)
      (normalizeGenFam_inducedLang_iff d), fun _ => hdec⟩
  threshold_eq := rfl

theorem normMaxCDPS_sound (d : GenFam) (h : normMaxCDPS.decide d = true) :
    UniformP d.inducedLang :=
  normMaxCDPS.sound d h

theorem normMaxCDPS_decides_uniformP_both_ways (d : GenFam) (hd : normMaxCDPS.fragment d) :
    normMaxCDPS.decide d = true ↔ UniformP d.inducedLang :=
  normMaxCDPS.bothWays d hd

/-- Conservative union of `maxCDPS` and `normMaxCDPS`: accepts every family that
    either `maxCDPS` or `normMaxCDPS` accepts. -/
def normUnionCDPS : CDPS :=
  CDPS.union maxCDPS normMaxCDPS

theorem normUnionCDPS_sound (d : GenFam) (h : normUnionCDPS.decide d = true) :
    UniformP d.inducedLang :=
  normUnionCDPS.sound d h

theorem normUnionCDPS_decides_uniformP_both_ways (d : GenFam) (hd : normUnionCDPS.fragment d) :
    normUnionCDPS.decide d = true ↔ UniformP d.inducedLang :=
  normUnionCDPS.bothWays d hd

/-- `normUnionCDPS` conservatively extends `maxCDPS`. -/
theorem normUnion_extends_maxCDPS (d : GenFam) (h : maxCDPS.decide d = true) :
    normUnionCDPS.decide d = true := by
  simp [normUnionCDPS, CDPS.union, h]

/-! ## 4. Payoff: `strongRejectWitness` is now accepted, proving strictness -/

/-- Normalizing `strongRejectWitness` strips its cancelling pairs and yields `parityCleanFam`. -/
theorem normalizeGenFam_strongRejectWitness :
    normalizeGenFam strongRejectWitness = parityCleanFam := rfl

/-- `normMaxCDPS` accepts `strongRejectWitness` by `rfl`. -/
theorem normMaxCDPS_accepts_strongRejectWitness :
    normMaxCDPS.decide strongRejectWitness = true := rfl

/-- `normUnionCDPS` accepts `strongRejectWitness` by `rfl`. -/
theorem normUnionCDPS_accepts_strongRejectWitness :
    normUnionCDPS.decide strongRejectWitness = true := rfl

/-- **PROVED:** `normUnionCDPS` strictly extends `maxCDPS`, witnessed by
    `strongRejectWitness`. -/
theorem normUnionCDPS_strictly_extends_maxCDPS :
    (∀ d : GenFam, maxCDPS.decide d = true → normUnionCDPS.decide d = true) ∧
      (∃ d : GenFam, maxCDPS.decide d = false ∧ normUnionCDPS.decide d = true) :=
  ⟨normUnion_extends_maxCDPS,
    ⟨strongRejectWitness, maxCDPS_rejects_strongRejectWitness,
      normUnionCDPS_accepts_strongRejectWitness⟩⟩

/-! ## 5. Honest next horizon: commuting-separated cancellation escapes `normUnionCDPS` -/

private def commutingBody : List RawGateGen := [
  .cnot (.loopPlus 3) (.const 0),
  .h (.const 0),
  .x (.const 1),
  .h (.const 0),
  .x (.const 1),
  .toffoli (.const 1) (.const 2) (.const 0),
  .x (.const 0),
  .toffoli (.const 1) (.const 2) (.const 0),
  .x (.const 0)
]

/-- Nontrivial `UniformP` witness (exact `n`-bit parity) that escapes `normUnionCDPS`:
    the cancelling `H 0` pair is separated by the commuting gate `X 1`, and the
    cancelling `Toffoli 1 2 0` pair is separated by the commuting gate `X 0`,
    so adjacent-pair cancellation leaves the body syntactically untouched. -/
def commutingRejectWitness : GenFam := {
  ancSpec := { coeff := 0, degree := 0, minConst := 3 }
  outputExpr := .const 0
  globalWires := []
  blocks := [
    .rawLoop { coeff := 1, degree := 1, minConst := 0 } commutingBody
  ]
}

/-- `normalizeGenFam` leaves `commutingRejectWitness` completely unchanged. -/
theorem normalizeGenFam_commutingRejectWitness :
    normalizeGenFam commutingRejectWitness = commutingRejectWitness := rfl

/-- `maxCDPS` rejects `commutingRejectWitness`. -/
theorem maxCDPS_rejects_commutingRejectWitness :
    maxCDPS.decide commutingRejectWitness = false := rfl

/-- `normMaxCDPS` rejects `commutingRejectWitness`. -/
theorem normMaxCDPS_rejects_commutingRejectWitness :
    normMaxCDPS.decide commutingRejectWitness = false := rfl

/-- `normUnionCDPS` rejects `commutingRejectWitness`. -/
theorem normUnionCDPS_rejects_commutingRejectWitness :
    normUnionCDPS.decide commutingRejectWitness = false := rfl

private theorem bits_set_set_ne {m : Nat} (bs : Bits m) {a b : Fin m} (hab : a ≠ b)
    (va vb : Bool) : (bs.set a va).set b vb = (bs.set b vb).set a va := by
  induction m with
  | zero => exact Fin.elim0 a
  | succ m ih =>
    cases bs with
    | cons hd tl =>
      cases a using Fin.cases with
      | zero =>
        cases b using Fin.cases with
        | zero => exact absurd rfl hab
        | succ b' => rfl
      | succ a' =>
        cases b using Fin.cases with
        | zero => rfl
        | succ b' =>
          have hab' : a' ≠ b' := fun h => hab (congrArg Fin.succ h)
          show Bits.cons hd ((tl.set a' va).set b' vb) = Bits.cons hd ((tl.set b' vb).set a' va)
          rw [ih tl hab']

private theorem bits_flip_set_ne {m : Nat} (bs : Bits m) {a b : Fin m} (hab : a ≠ b) (vb : Bool) :
    (bs.flip a).set b vb = (bs.set b vb).flip a := by
  unfold Bits.flip
  rw [bits_set_set_ne bs hab, Bits.get_set_ne bs (Ne.symm hab)]

/-- `X a` and `H b` commute when `a ≠ b`. -/
theorem applyQGate_x_h_comm {m : Nat} (a b : Fin m) (hab : a ≠ b) (st : QState m) :
    applyQGate (.x a) (applyQGate (.h b) st) = applyQGate (.h b) (applyQGate (.x a) st) := by
  cases st with
  | mk amp h =>
    simp only [applyQGate, QState.mk.injEq, and_true]
    funext bs
    have hgb : (bs.flip a).get b = bs.get b := Bits.get_set_ne bs hab _
    rw [hgb, bits_flip_set_ne bs hab false, bits_flip_set_ne bs hab true]

/-- `X t` and `Toffoli c1 c2 t` commute (both flip target `t` without affecting controls). -/
theorem applyQGate_x_toffoli_same_target_comm {m : Nat} (c1 c2 t : Fin m)
    (h1 : c1 ≠ t) (h2 : c2 ≠ t) (st : QState m) :
    applyQGate (.x t) (applyQGate (.toffoli c1 c2 t h1 h2) st) =
      applyQGate (.toffoli c1 c2 t h1 h2) (applyQGate (.x t) st) := by
  cases st with
  | mk amp h =>
    simp only [applyQGate, QState.mk.injEq, and_true]
    funext bs
    have hc1 : (bs.flip t).get c1 = bs.get c1 := Bits.get_set_ne bs (Ne.symm h1) _
    have hc2 : (bs.flip t).get c2 = bs.get c2 := Bits.get_set_ne bs (Ne.symm h2) _
    rw [hc1, hc2]

private def cleanParityBody : List RawGateGen := [.cnot (.loopPlus 3) (.const 0)]

private theorem commutingBody_eval {m : Nat} (hm : 3 ≤ m) (i : Nat) (st : QState m) :
    evalQGates (commutingBody.flatMap (RawGateGen.emit (m := m) i)) st =
      scalePow2 1 (evalQGates (cleanParityBody.flatMap (RawGateGen.emit (m := m) i)) st) := by
  have h0 : 0 < m := by omega
  have h1 : 1 < m := by omega
  have h2 : 2 < m := by omega
  have hfw0 : finWire m 0 = some ⟨0, h0⟩ := by simp [finWire, h0]
  have hfw1 : finWire m 1 = some ⟨1, h1⟩ := by simp [finWire, h1]
  have hfw2 : finWire m 2 = some ⟨2, h2⟩ := by simp [finWire, h2]
  have h10 : (⟨1, h1⟩ : Fin m) ≠ ⟨0, h0⟩ := by intro h; cases h
  have h20 : (⟨2, h2⟩ : Fin m) ≠ ⟨0, h0⟩ := by intro h; cases h
  have hne : (⟨1, h1⟩ : Fin m) ≠ ⟨0, h0⟩ ∧ (⟨2, h2⟩ : Fin m) ≠ ⟨0, h0⟩ := ⟨h10, h20⟩
  simp only [commutingBody, cleanParityBody, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]
  rw [evalQGates_append_local]
  set st1 := evalQGates (RawGateGen.emit (m := m) i (.cnot (.loopPlus 3) (.const 0))) st
  simp only [RawGateGen.emit, WireExpr.eval, hfw0, hfw1, hfw2]
  simp only [dite_eq_left_of_eq_true (eq_true hne), List.cons_append, List.nil_append, evalQGates,
    List.foldl_cons, List.foldl_nil]
  -- Simplify: X 0 (Toffoli 1 2 0 (X 0 (Toffoli 1 2 0 (X 1 (H 0 (X 1 (H 0 st1)))))))
  rw [applyQGate_x_h_comm ⟨1, h1⟩ ⟨0, h0⟩ h10 st1]
  rw [applyQGate_h_h ⟨0, h0⟩ (applyQGate (.x ⟨1, h1⟩) st1)]
  rw [applyQGate_scalePow2, applyQGate_x_x ⟨1, h1⟩ st1]
  rw [applyQGate_scalePow2, applyQGate_scalePow2, applyQGate_scalePow2, applyQGate_scalePow2]
  rw [applyQGate_x_toffoli_same_target_comm ⟨1, h1⟩ ⟨2, h2⟩ ⟨0, h0⟩ h10 h20 st1]
  rw [applyQGate_toffoli_toffoli ⟨1, h1⟩ ⟨2, h2⟩ ⟨0, h0⟩ h10 h20 (applyQGate (.x ⟨0, h0⟩) st1)]
  rw [applyQGate_x_x ⟨0, h0⟩ st1]

private theorem commutingLoop_eval {m : Nat} (hm : 3 ≤ m) (is : List Nat) (st : QState m) :
    evalQGates (is.flatMap fun i => commutingBody.flatMap (RawGateGen.emit (m := m) i)) st =
      scalePow2 is.length
        (evalQGates (is.flatMap fun i => cleanParityBody.flatMap (RawGateGen.emit (m := m) i)) st) := by
  induction is generalizing st with
  | nil =>
    simp [evalQGates, scalePow2_zero]
  | cons i rest ih =>
    simp only [List.flatMap_cons, List.length_cons]
    rw [evalQGates_append_local, evalQGates_append_local, commutingBody_eval hm i st,
      evalQGates_scalePow2, ih, scalePow2_add, Nat.add_comm 1 rest.length]

private theorem commutingRejectWitness_anc (n : Nat) :
    commutingRejectWitness.actualAncillas n = 3 := by
  simp [GenFam.actualAncillas, commutingRejectWitness, PolySpec.eval]

private theorem parityCleanFam_anc' (n : Nat) :
    parityCleanFam.actualAncillas n = 3 := by
  simp [GenFam.actualAncillas, parityCleanFam, PolySpec.eval]

theorem commutingRejectWitness_runQuantum (n : Nat) (x : Bits n) :
    runQuantum (commutingRejectWitness.eval n) x =
      scalePow2 (n + 1) (runQuantum (parityCleanFam.eval n) x) := by
  have hm : 3 ≤ n + commutingRejectWitness.actualAncillas n := by
    rw [commutingRejectWitness_anc]; omega
  have hgs : (commutingRejectWitness.eval n).gates =
      ((List.range (n + 1)).flatMap fun i =>
        commutingBody.flatMap (RawGateGen.emit (m := n + commutingRejectWitness.actualAncillas n) i)) := by
    simp [GenFam.eval, commutingRejectWitness, GenBlock.emit, PolySpec.eval, commutingBody]
  have hgc : (parityCleanFam.eval n).gates =
      ((List.range (n + 1)).flatMap fun i =>
        cleanParityBody.flatMap (RawGateGen.emit (m := n + parityCleanFam.actualAncillas n) i)) := by
    simp [GenFam.eval, parityCleanFam, GenBlock.emit, PolySpec.eval, cleanParityBody]
  show evalQGates (commutingRejectWitness.eval n).gates
      (basisState (x.padZeros (commutingRejectWitness.actualAncillas n))) =
    scalePow2 (n + 1) (evalQGates (parityCleanFam.eval n).gates
      (basisState (x.padZeros (parityCleanFam.actualAncillas n))))
  rw [hgs, hgc]
  have h := commutingLoop_eval hm (List.range (n + 1))
    (basisState (x.padZeros (commutingRejectWitness.actualAncillas n)))
  rw [List.length_range] at h
  exact h

/-- `commutingRejectWitness` and `parityCleanFam` induce the exact same language. -/
theorem commutingRejectWitness_inducedLang_iff_clean (x : List Bool) :
    commutingRejectWitness.inducedLang x ↔ parityCleanFam.inducedLang x := by
  change accepts (runQuantum (commutingRejectWitness.eval x.length) (Bits.ofList x))
      (commutingRejectWitness.eval x.length).output ↔
    accepts (runQuantum (parityCleanFam.eval x.length) (Bits.ofList x))
      (parityCleanFam.eval x.length).output
  have hout : (commutingRejectWitness.eval x.length).output =
      (parityCleanFam.eval x.length).output := rfl
  rw [hout, commutingRejectWitness_runQuantum]
  exact accepts_scalePow2 (x.length + 1)
    (runQuantum (parityCleanFam.eval x.length) (Bits.ofList x))
    (parityCleanFam.eval x.length).output

/-- **PROVED:** `commutingRejectWitness` computes exact `n`-bit parity. -/
theorem commutingRejectWitness_inducedLang_iff_parity (x : List Bool) :
    commutingRejectWitness.inducedLang x ↔ x.foldl xor false = true :=
  (commutingRejectWitness_inducedLang_iff_clean x).trans
    (parityCleanFam_inducedLang_iff_parity x)

/-- **PROVED:** `commutingRejectWitness.inducedLang` is in `UniformP`. -/
theorem commutingRejectWitness_in_uniformP : UniformP commutingRejectWitness.inducedLang := by
  apply uniformP_of_iff
    (hFree_inducedLang_in_uniformP parityCleanFam hFreeCDPS_accepts_parityCleanFam)
  intro x
  exact (commutingRejectWitness_inducedLang_iff_clean x).symm

/-- At every positive input length `n`, `commutingRejectWitness.inducedLang` accepts at least
    one string and rejects at least one string. -/
theorem commutingRejectWitness_nontrivial_at_length (n : Nat) (hn : 0 < n) :
    ∃ x y : List Bool, x.length = n ∧ y.length = n ∧
      commutingRejectWitness.inducedLang x ∧ ¬ commutingRejectWitness.inducedLang y := by
  obtain ⟨x, y, hx, hy, hax, hny⟩ := strongRejectWitness_nontrivial_at_length n hn
  refine ⟨x, y, hx, hy, ?_, ?_⟩
  · rw [commutingRejectWitness_inducedLang_iff_clean, ← strongRejectWitness_inducedLang_iff_clean]
    exact hax
  · rw [commutingRejectWitness_inducedLang_iff_clean, ← strongRejectWitness_inducedLang_iff_clean]
    exact hny

/-- `commutingRejectWitness.inducedLang` is neither empty nor total. -/
theorem commutingRejectWitness_nontrivial :
    (∃ x, commutingRejectWitness.inducedLang x) ∧ (∃ y, ¬ commutingRejectWitness.inducedLang y) := by
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := strongRejectWitness_nontrivial
  refine ⟨⟨x, ?_⟩, ⟨y, ?_⟩⟩
  · rw [commutingRejectWitness_inducedLang_iff_clean, ← strongRejectWitness_inducedLang_iff_clean]
    exact hx
  · rw [commutingRejectWitness_inducedLang_iff_clean, ← strongRejectWitness_inducedLang_iff_clean]
    exact hy

/-- **PROVED:** even after adding the adjacent-pair cancellation normalizer, the forbidden
    inference "reject ⇒ not in `UniformP`" remains false for `normUnionCDPS`, witnessed by
    the nontrivial exact-parity family `commutingRejectWitness`. -/
theorem not_normUnionCDPS_rejectImpliesNotUniformP :
    ¬ RejectImpliesNotUniformP normUnionCDPS := by
  intro h
  exact h commutingRejectWitness normUnionCDPS_rejects_commutingRejectWitness
    commutingRejectWitness_in_uniformP

#print axioms normalizeGenFam_inducedLang_iff
#print axioms normMaxCDPS_sound
#print axioms normMaxCDPS_decides_uniformP_both_ways
#print axioms normUnionCDPS_sound
#print axioms normUnionCDPS_decides_uniformP_both_ways
#print axioms normUnion_extends_maxCDPS
#print axioms normMaxCDPS_accepts_strongRejectWitness
#print axioms normUnionCDPS_strictly_extends_maxCDPS
#print axioms commutingRejectWitness_in_uniformP
#print axioms commutingRejectWitness_inducedLang_iff_parity
#print axioms commutingRejectWitness_nontrivial_at_length
#print axioms not_normUnionCDPS_rejectImpliesNotUniformP

end FalsifierDSL
end PvsBQP
