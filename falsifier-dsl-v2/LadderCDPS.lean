import PeepholeCDPS

/-!
# LadderCDPS: parametric peephole CDPS ladder and universal escape theorem

This file parameterizes the bounded-window peephole normalizer of `PeepholeCDPS.lean`
by arbitrary window length `k` and wire budget `w` (`peepholeGenFamK k w`, `ladderCDPS k w`,
`ladderUnion k w`), and proves that for **every** `(k, w)`, there exists a nontrivial
exact-parity family in `UniformP` that escapes `ladderUnion k w`.

**Caveat:** this is a theorem about this family of syntactic normalizers (`cancelPairs`,
`commCancel`, and `peephole k w` in front of `maxCDPS`). It is **not** an impossibility
theorem for deciding `UniformP`, and P vs BQP remains open.
-/

namespace PvsBQP
namespace FalsifierDSL

/-! ## 1. Parametric peephole normalizer `peepholeGenFamK k w` and `ladderUnion k w` -/

def peepholeGenBlockK (k w : Nat) : GenBlock → GenBlock
  | .matchgateLoop iters ops => .matchgateLoop iters ops
  | .windowedLoop iters stride window body => .windowedLoop iters stride window (peephole k w body)
  | .stabSplitLoop iters splitWires body => .stabSplitLoop iters splitWires (peephole k w body)
  | .symSeq ops => .symSeq ops
  | .excSeq ops => .excSeq ops
  | .rawLoop iters body => .rawLoop iters (peephole k w body)

def peepholeGenFamK (k w : Nat) (d : GenFam) : GenFam :=
  { d with blocks := d.blocks.map (peepholeGenBlockK k w) }

private theorem evalQGates_append_lad {m : Nat} (a b : List (QGate m)) (st : QState m) :
    evalQGates (a ++ b) st = evalQGates b (evalQGates a st) := by
  simp [evalQGates, List.foldl_append]

private theorem evalQGates_flatMap_scalePow2_lad {α : Type} {m : Nat}
    (f g : α → List (QGate m))
    (hfg : ∀ a, ∃ s : Nat, ∀ st : QState m, evalQGates (f a) st = scalePow2 s (evalQGates (g a) st))
    (xs : List α) :
    ∃ s : Nat, ∀ st : QState m,
      evalQGates (xs.flatMap f) st = scalePow2 s (evalQGates (xs.flatMap g) st) := by
  induction xs with
  | nil => exact ⟨0, fun st => (scalePow2_zero st).symm⟩
  | cons x xs ih =>
    obtain ⟨s1, hs1⟩ := hfg x
    obtain ⟨s2, hs2⟩ := ih
    refine ⟨s1 + s2, fun st => ?_⟩
    simp only [List.flatMap_cons, evalQGates_append_lad]
    rw [hs1, evalQGates_scalePow2, hs2, scalePow2_add]

theorem peepholeGenBlockK_eval (k w : Nat) {m : Nat} (n : Nat) (b : GenBlock) :
    ∃ s : Nat, ∀ st : QState m,
      evalQGates (b.emit (m := m) n) st =
        scalePow2 s (evalQGates ((peepholeGenBlockK k w b).emit (m := m) n) st) := by
  cases b with
  | matchgateLoop iters ops => exact ⟨0, fun st => (scalePow2_zero _).symm⟩
  | symSeq ops => exact ⟨0, fun st => (scalePow2_zero _).symm⟩
  | excSeq ops => exact ⟨0, fun st => (scalePow2_zero _).symm⟩
  | windowedLoop iters stride window body =>
    simp only [peepholeGenBlockK, GenBlock.emit]
    exact evalQGates_flatMap_scalePow2_lad
      (fun i => body.flatMap (RawGateGen.emit (m := m) i))
      (fun i => (peephole k w body).flatMap (RawGateGen.emit (m := m) i))
      (fun i => peephole_eval i k w body)
      (List.range (iters.eval n))
  | rawLoop iters body =>
    simp only [peepholeGenBlockK, GenBlock.emit]
    exact evalQGates_flatMap_scalePow2_lad
      (fun i => body.flatMap (RawGateGen.emit (m := m) i))
      (fun i => (peephole k w body).flatMap (RawGateGen.emit (m := m) i))
      (fun i => peephole_eval i k w body)
      (List.range (iters.eval n))
  | stabSplitLoop iters splitWires body =>
    simp only [peepholeGenBlockK, GenBlock.emit]
    obtain ⟨s, hs⟩ := evalQGates_flatMap_scalePow2_lad
      (fun i => body.flatMap (RawGateGen.emit (m := m) i))
      (fun i => (peephole k w body).flatMap (RawGateGen.emit (m := m) i))
      (fun i => peephole_eval i k w body)
      (List.range (iters.eval n))
    refine ⟨s, fun st => ?_⟩
    simp only [evalQGates_append_lad]
    exact hs _

theorem peepholeGenFamK_runQuantum (k w : Nat) (d : GenFam) (n : Nat) :
    ∃ s : Nat, ∀ x : Bits n,
      runQuantum (d.eval n) x = scalePow2 s (runQuantum ((peepholeGenFamK k w d).eval n) x) := by
  obtain ⟨s, hs⟩ := evalQGates_flatMap_scalePow2_lad
    (m := n + d.actualAncillas n)
    (fun b => b.emit (m := n + d.actualAncillas n) n)
    (fun b => (peepholeGenBlockK k w b).emit (m := n + d.actualAncillas n) n)
    (fun b => peepholeGenBlockK_eval k w n b)
    d.blocks
  refine ⟨s, fun x => ?_⟩
  show evalQGates (d.blocks.flatMap (fun b => b.emit (m := n + d.actualAncillas n) n))
      (basisState (x.padZeros (d.actualAncillas n))) =
    scalePow2 s (evalQGates ((d.blocks.map (peepholeGenBlockK k w)).flatMap
      (fun b => b.emit (m := n + d.actualAncillas n) n))
      (basisState (x.padZeros (d.actualAncillas n))))
  rw [List.flatMap_map]
  exact hs _

/-- Semantic preservation of `peepholeGenFamK k w` for all `k w : Nat`. -/
theorem peepholeGenFamK_inducedLang_iff (k w : Nat) (d : GenFam) (x : List Bool) :
    (peepholeGenFamK k w d).inducedLang x ↔ d.inducedLang x := by
  change accepts (runQuantum ((peepholeGenFamK k w d).eval x.length) (Bits.ofList x))
      ((peepholeGenFamK k w d).eval x.length).output ↔
    accepts (runQuantum (d.eval x.length) (Bits.ofList x))
      (d.eval x.length).output
  obtain ⟨s, hs⟩ := peepholeGenFamK_runQuantum k w d x.length
  have hrun := hs (Bits.ofList x)
  have hout : ((peepholeGenFamK k w d).eval x.length).output = (d.eval x.length).output := rfl
  rw [hout, hrun]
  exact (accepts_scalePow2 s
    (runQuantum ((peepholeGenFamK k w d).eval x.length) (Bits.ofList x))
    (d.eval x.length).output).symm

/-- Combined parametric normalizer: `(k, w)`-peephole followed by `commNormalizeGenFam`. -/
def peepholeNormGenFamK (k w : Nat) (d : GenFam) : GenFam :=
  commNormalizeGenFam (peepholeGenFamK k w d)

theorem peepholeNormGenFamK_inducedLang_iff (k w : Nat) (d : GenFam) (x : List Bool) :
    (peepholeNormGenFamK k w d).inducedLang x ↔ d.inducedLang x :=
  (commNormalizeGenFam_inducedLang_iff (peepholeGenFamK k w d) x).trans
    (peepholeGenFamK_inducedLang_iff k w d x)

/-- Parametric peephole CDPS: `maxCDPS` preceded by `commNormalizeGenFam ∘ peepholeGenFamK k w`. -/
def ladderCDPS (k w : Nat) : CDPS where
  decide := fun d => maxCDPS.decide (peepholeNormGenFamK k w d)
  fragment := fun d => maxCDPS.fragment (peepholeNormGenFamK k w d)
  threshold := (2, 3)
  decide_iff_fragment := fun d => maxCDPS.decide_iff_fragment (peepholeNormGenFamK k w d)
  sound := fun d h =>
    uniformP_of_iff (maxCDPS.sound (peepholeNormGenFamK k w d) h)
      (peepholeNormGenFamK_inducedLang_iff k w d)
  bothWays := fun d hd => by
    have hdec : maxCDPS.decide (peepholeNormGenFamK k w d) = true :=
      (maxCDPS.decide_iff_fragment (peepholeNormGenFamK k w d)).2 hd
    exact ⟨fun h => uniformP_of_iff (maxCDPS.sound (peepholeNormGenFamK k w d) h)
      (peepholeNormGenFamK_inducedLang_iff k w d), fun _ => hdec⟩
  threshold_eq := rfl

theorem ladderCDPS_sound (k w : Nat) (d : GenFam) (h : (ladderCDPS k w).decide d = true) :
    UniformP d.inducedLang :=
  (ladderCDPS k w).sound d h

theorem ladderCDPS_decides_uniformP_both_ways (k w : Nat) (d : GenFam)
    (hd : (ladderCDPS k w).fragment d) :
    (ladderCDPS k w).decide d = true ↔ UniformP d.inducedLang :=
  (ladderCDPS k w).bothWays d hd

/-- Conservative union of `commUnionCDPS` and `ladderCDPS k w`. -/
def ladderUnion (k w : Nat) : CDPS :=
  CDPS.union commUnionCDPS (ladderCDPS k w)

theorem ladderUnion_sound (k w : Nat) (d : GenFam) (h : (ladderUnion k w).decide d = true) :
    UniformP d.inducedLang :=
  (ladderUnion k w).sound d h

theorem ladderUnion_decides_uniformP_both_ways (k w : Nat) (d : GenFam)
    (hd : (ladderUnion k w).fragment d) :
    (ladderUnion k w).decide d = true ↔ UniformP d.inducedLang :=
  (ladderUnion k w).bothWays d hd

theorem ladderUnion_extends_commUnion (k w : Nat) (d : GenFam)
    (h : commUnionCDPS.decide d = true) :
    (ladderUnion k w).decide d = true := by
  simp only [ladderUnion, CDPS.union, h, Bool.true_or]


/-! ## 2. Growing constant-wire escape family `escapeFam d` and its exact-parity semantics -/

/-- Forward CNOT chain `CNOT(base+d-1, base+d); ...; CNOT(base, base+1)` of length `d`. -/
def fwdCNOT (base : Nat) : Nat → List RawGateGen
  | 0 => []
  | j + 1 => .cnot (.const (base + j)) (.const (base + j + 1)) :: fwdCNOT base j

/-- Reverse CNOT chain `CNOT(base, base+1); ...; CNOT(base+d-1, base+d)` of length `d`. -/
def revCNOT (base : Nat) : Nat → List RawGateGen
  | 0 => []
  | j + 1 => revCNOT base j ++ [.cnot (.const (base + j)) (.const (base + j + 1))]

/-- Sweep of single-qubit `X` gates on `base, base+1, ..., base+d` of length `d + 1`. -/
def xSweep (base : Nat) : Nat → List RawGateGen
  | 0 => [.x (.const base)]
  | j + 1 => xSweep base j ++ [.x (.const (base + j + 1))]

/-- Classical identity conjugation chain on wires `base .. base + d` of length `3*d + 2`. -/
def coreChain (base d : Nat) : List RawGateGen :=
  fwdCNOT base d ++ [.x (.const base)] ++ revCNOT base d ++ xSweep base d

/-- Hadamard-wrapped identity gadget on wires `0 .. d` of length `3*d + 4`. -/
def hGadget (d : Nat) : List RawGateGen :=
  [.h (.const 0)] ++ coreChain 0 d ++ [.h (.const 0)]

/-- Toffoli-wrapped identity gadget on wires `d+1 .. 2*d+3` of length `3*d + 4`. -/
def toffoliGadget (d : Nat) : List RawGateGen :=
  [.toffoli (.const (d + 1)) (.const (2 * d + 2)) (.const (2 * d + 3))] ++
  coreChain (d + 1) d ++
  [.toffoli (.const (d + 1)) (.const (2 * d + 2)) (.const (2 * d + 3))]

/-- Loop body of `escapeFam d`: parity CNOT followed by `hGadget d` and `toffoliGadget d`. -/
def escapeBody (d : Nat) : List RawGateGen :=
  [.cnot (.loopPlus (2 * d + 4)) (.const 0)] ++ hGadget d ++ toffoliGadget d

/-- Parametric exact-parity family padded with two constant-wire identity chains of depth `d`. -/
def escapeFam (d : Nat) : GenFam := {
  ancSpec := { coeff := 0, degree := 0, minConst := 2 * d + 4 }
  outputExpr := .const 0
  globalWires := []
  blocks := [
    .rawLoop { coeff := 1, degree := 1, minConst := 0 } (escapeBody d)
  ]
}

/-- Clean H-free exact-parity family with `M` ancillas. -/
def cleanParityFam (M : Nat) : GenFam := {
  ancSpec := { coeff := 0, degree := 0, minConst := M }
  outputExpr := .const 0
  globalWires := []
  blocks := [
    .rawLoop { coeff := 1, degree := 1, minConst := 0 } [
      .cnot (.loopPlus M) (.const 0)
    ]
  ]
}

theorem hFreeCDPS_accepts_cleanParityFam (M : Nat) :
    hFreeCDPS.decide (cleanParityFam M) = true := rfl

/-! ### 2a. Exact identity proofs for `coreChain`, `hGadget`, and `toffoliGadget` -/

private theorem applyQGate_x_x_id {m : Nat} (a : Fin m) (st : QState m) :
    applyQGate (.x a) (applyQGate (.x a) st) = st := by
  cases st with
  | mk amp h =>
    simp only [applyQGate, QState.mk.injEq, and_true]
    funext bs
    rw [bits_flip_flip]

private theorem applyQGate_cnot_x_cnot {m : Nat} (a b : Fin m) (hab : a ≠ b) (st : QState m) :
    applyQGate (.cnot a b hab) (applyQGate (.x a) (applyQGate (.cnot a b hab) st)) =
      applyQGate (.x b) (applyQGate (.x a) st) := by
  cases st with
  | mk amp h =>
    simp only [applyQGate, QState.mk.injEq, and_true]
    funext bs
    have hget_a_flip_a : (bs.flip a).get a = !bs.get a := by
      unfold Bits.flip; rw [Bits.get_set_same]
    have hget_a_flip_ba : ((bs.flip b).flip a).get a = !bs.get a := by
      unfold Bits.flip; rw [Bits.get_set_same, Bits.get_set_ne bs hab.symm]
    have hflip_comm : (bs.flip b).flip a = (bs.flip a).flip b := by
      apply Bits.ext
      intro j
      unfold Bits.flip
      by_cases hja : j = a
      · subst hja
        rw [Bits.get_set_same, Bits.get_set_ne _ hab.symm, Bits.get_set_ne _ hab.symm, Bits.get_set_same]
      · by_cases hjb : j = b
        · subst hjb
          rw [Bits.get_set_ne _ hab, Bits.get_set_same, Bits.get_set_same, Bits.get_set_ne _ hab]
        · rw [Bits.get_set_ne _ (Ne.symm hja), Bits.get_set_ne _ (Ne.symm hjb),
            Bits.get_set_ne _ (Ne.symm hjb), Bits.get_set_ne _ (Ne.symm hja)]
    cases hba : bs.get a
    · simp only [Bool.false_eq_true, ↓reduceIte, hget_a_flip_a, hba, Bool.not_false]
      rw [hflip_comm]
    · simp only [↓reduceIte, hget_a_flip_ba, hba, Bool.not_true, Bool.false_eq_true]

private theorem applyQGate_xSweep_comm_cnot {m : Nat} (i base : Nat) :
    ∀ (d : Nat) (a b : Fin m) (hab : a ≠ b),
      (∀ j ≤ d, base + j ≠ a.val) →
      ∀ st : QState m,
        applyQGate (.cnot a b hab)
          (evalQGates ((xSweep base d).flatMap (RawGateGen.emit (m := m) i)) st) =
        evalQGates ((xSweep base d).flatMap (RawGateGen.emit (m := m) i))
          (applyQGate (.cnot a b hab) st)
  | 0, a, b, hab, hne, st => by
    have h0 : base ≠ a.val := by simpa using hne 0 (Nat.le_refl 0)
    simp only [xSweep, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      RawGateGen.emit, WireExpr.eval]
    by_cases hlt : base < m
    · have hfw : finWire m base = some ⟨base, hlt⟩ := by simp [finWire, hlt]
      have hne' : (⟨base, hlt⟩ : Fin m) ≠ a := fun h => h0 (congrArg Fin.val h)
      simp only [hfw, evalQGates, List.foldl_cons, List.foldl_nil]
      exact (applyQGate_x_cnot_comm ⟨base, hlt⟩ a b hab hne' st).symm
    · have hfw : finWire m base = none := by simp [finWire, hlt]
      simp [hfw, evalQGates]
  | d + 1, a, b, hab, hne, st => by
    simp only [xSweep, List.flatMap_append, evalQGates_append_lad]
    have hlast : base + (d + 1) ≠ a.val := hne (d + 1) (Nat.le_refl _)
    have hstep : ∀ st' : QState m,
        applyQGate (.cnot a b hab)
          (evalQGates (([RawGateGen.x (.const (base + d + 1))]).flatMap (RawGateGen.emit (m := m) i)) st') =
        evalQGates (([RawGateGen.x (.const (base + d + 1))]).flatMap (RawGateGen.emit (m := m) i))
          (applyQGate (.cnot a b hab) st') := by
      intro st'
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, RawGateGen.emit, WireExpr.eval]
      by_cases hlt : base + d + 1 < m
      · have hfw : finWire m (base + d + 1) = some ⟨base + d + 1, hlt⟩ := by simp [finWire, hlt]
        have hne' : (⟨base + d + 1, hlt⟩ : Fin m) ≠ a := fun h => hlast (by simpa [Nat.add_assoc] using congrArg Fin.val h)
        simp only [hfw, evalQGates, List.foldl_cons, List.foldl_nil]
        exact (applyQGate_x_cnot_comm ⟨base + d + 1, hlt⟩ a b hab hne' st').symm
      · have hfw : finWire m (base + d + 1) = none := by simp [finWire, hlt]
        simp [hfw, evalQGates]
    rw [hstep]
    congr 1
    exact applyQGate_xSweep_comm_cnot i base d a b hab (fun j hj => hne j (Nat.le_succ_of_le hj)) st

private theorem fwd_x_rev_eval {m : Nat} (i base : Nat) :
    ∀ (d : Nat), base + d < m → ∀ st : QState m,
      evalQGates ((fwdCNOT base d ++ [RawGateGen.x (.const base)] ++ revCNOT base d).flatMap
          (RawGateGen.emit (m := m) i)) st =
      evalQGates ((xSweep base d).flatMap (RawGateGen.emit (m := m) i)) st
  | 0, _, st => by
    simp [fwdCNOT, revCNOT, xSweep]
  | d + 1, hlt, st => by
    have ha : base + d < m := by omega
    have hb : base + d + 1 < m := by omega
    have hab : (⟨base + d, ha⟩ : Fin m) ≠ ⟨base + d + 1, hb⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hfwa : finWire m (base + d) = some ⟨base + d, ha⟩ := by simp [finWire, ha]
    have hfwb : finWire m (base + d + 1) = some ⟨base + d + 1, hb⟩ := by simp [finWire, hb]
    have hsplit :
        fwdCNOT base (d + 1) ++ [RawGateGen.x (.const base)] ++ revCNOT base (d + 1) =
        [RawGateGen.cnot (.const (base + d)) (.const (base + d + 1))] ++
        (fwdCNOT base d ++ [RawGateGen.x (.const base)] ++ revCNOT base d) ++
        [RawGateGen.cnot (.const (base + d)) (.const (base + d + 1))] := by
      simp [fwdCNOT, revCNOT, List.append_assoc]
    rw [hsplit, List.flatMap_append, List.flatMap_append,
      evalQGates_append_lad, evalQGates_append_lad,
      fwd_x_rev_eval i base d ha]
    have hcnot_emit :
        ([RawGateGen.cnot (.const (base + d)) (.const (base + d + 1))]).flatMap
          (RawGateGen.emit (m := m) i) =
        [.cnot ⟨base + d, ha⟩ ⟨base + d + 1, hb⟩ hab] := by
      simp [RawGateGen.emit, WireExpr.eval, hfwa, hfwb, hab]
    rw [hcnot_emit]
    have hsing : ∀ (g : QGate m) (s : QState m), evalQGates [g] s = applyQGate g s := fun _ _ => rfl
    rw [hsing, hsing]
    cases d with
    | zero =>
      simp only [xSweep, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        RawGateGen.emit, WireExpr.eval, Nat.add_zero] at *
      rw [hfwa, hfwb, evalQGates_append_lad, hsing, hsing]
      exact applyQGate_cnot_x_cnot ⟨base, ha⟩ ⟨base + 1, hb⟩ hab st
    | succ d' =>
      have hxsplit : xSweep base (d' + 1) = xSweep base d' ++ [.x (.const (base + d' + 1))] := rfl
      rw [hxsplit, List.flatMap_append, evalQGates_append_lad]
      have hx_last :
          ([RawGateGen.x (.const (base + d' + 1))]).flatMap (RawGateGen.emit (m := m) i) =
          [.x ⟨base + (d' + 1), ha⟩] := by
        have hfw' : finWire m (base + d' + 1) = some ⟨base + (d' + 1), ha⟩ := by
          simp only [finWire, show base + d' + 1 < m by omega, ↓reduceDIte, Option.some.injEq]
          exact Fin.ext (by dsimp; omega)
        simp [RawGateGen.emit, WireExpr.eval, hfw']
      rw [hx_last, hsing]
      have hcomm := applyQGate_xSweep_comm_cnot i base d' ⟨base + (d' + 1), ha⟩ ⟨base + (d' + 1) + 1, hb⟩
        hab (fun j hj => by dsimp; omega) st
      have h_inner :
          applyQGate (.cnot ⟨base + (d' + 1), ha⟩ ⟨base + (d' + 1) + 1, hb⟩ hab)
            (applyQGate (.x ⟨base + (d' + 1), ha⟩)
              (evalQGates ((xSweep base d').flatMap (RawGateGen.emit (m := m) i))
                (applyQGate (.cnot ⟨base + (d' + 1), ha⟩ ⟨base + (d' + 1) + 1, hb⟩ hab) st))) =
          applyQGate (.x ⟨base + (d' + 1) + 1, hb⟩)
            (applyQGate (.x ⟨base + (d' + 1), ha⟩)
              (evalQGates ((xSweep base d').flatMap (RawGateGen.emit (m := m) i)) st)) := by
        rw [← hcomm]
        exact applyQGate_cnot_x_cnot ⟨base + (d' + 1), ha⟩ ⟨base + (d' + 1) + 1, hb⟩ hab _
      rw [h_inner]
      have hxs : xSweep base (d' + 2) = xSweep base d' ++ [.x (.const (base + d' + 1))] ++ [.x (.const (base + d' + 2))] := by
        simp [xSweep, List.append_assoc, Nat.add_assoc]
      rw [show d' + 1 + 1 = d' + 2 from rfl, hxs, List.flatMap_append, List.flatMap_append, evalQGates_append_lad, evalQGates_append_lad, hx_last, hsing]
      have hx_last2 :
          ([RawGateGen.x (.const (base + d' + 2))]).flatMap (RawGateGen.emit (m := m) i) =
          [.x ⟨base + (d' + 1) + 1, hb⟩] := by
        have hfw' : finWire m (base + d' + 2) = some ⟨base + (d' + 1) + 1, hb⟩ := by
          simp only [finWire, show base + d' + 2 < m by omega, ↓reduceDIte, Option.some.injEq]
          exact Fin.ext (by dsimp; omega)
        simp [RawGateGen.emit, WireExpr.eval, hfw']
      rw [hx_last2, hsing]

private theorem applyQGate_xSweep_comm_x {m : Nat} (i base : Nat) :
    ∀ (d : Nat) (a : Fin m) (st : QState m),
      applyQGate (.x a) (evalQGates ((xSweep base d).flatMap (RawGateGen.emit (m := m) i)) st) =
      evalQGates ((xSweep base d).flatMap (RawGateGen.emit (m := m) i)) (applyQGate (.x a) st)
  | 0, a, st => by
    simp only [xSweep, List.flatMap_cons, List.flatMap_nil, List.append_nil, RawGateGen.emit, WireExpr.eval]
    cases hfw : finWire m base with
    | none => simp [evalQGates]
    | some b =>
      simp only [evalQGates, List.foldl_cons, List.foldl_nil]
      exact (applyQGate_x_x_comm b a st).symm
  | d + 1, a, st => by
    simp only [xSweep, List.flatMap_append, evalQGates_append_lad]
    have hstep : ∀ st' : QState m,
        applyQGate (.x a)
          (evalQGates (([RawGateGen.x (.const (base + d + 1))]).flatMap (RawGateGen.emit (m := m) i)) st') =
        evalQGates (([RawGateGen.x (.const (base + d + 1))]).flatMap (RawGateGen.emit (m := m) i))
          (applyQGate (.x a) st') := by
      intro st'
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, RawGateGen.emit, WireExpr.eval]
      cases hfw : finWire m (base + d + 1) with
      | none => simp [evalQGates]
      | some b =>
        simp only [evalQGates, List.foldl_cons, List.foldl_nil]
        exact (applyQGate_x_x_comm b a st').symm
    rw [hstep, applyQGate_xSweep_comm_x i base d a st]

private theorem xSweep_twice_eval {m : Nat} (i base : Nat) :
    ∀ (d : Nat) (st : QState m),
      evalQGates ((xSweep base d).flatMap (RawGateGen.emit (m := m) i))
        (evalQGates ((xSweep base d).flatMap (RawGateGen.emit (m := m) i)) st) = st
  | 0, st => by
    simp only [xSweep, List.flatMap_cons, List.flatMap_nil, List.append_nil, RawGateGen.emit, WireExpr.eval]
    cases hfw : finWire m base with
    | none => simp [evalQGates]
    | some b =>
      simp only [evalQGates, List.foldl_cons, List.foldl_nil]
      exact applyQGate_x_x_id b st
  | d + 1, st => by
    simp only [xSweep, List.flatMap_append, evalQGates_append_lad]
    have hlast_comm : ∀ st' : QState m,
        evalQGates ((xSweep base d).flatMap (RawGateGen.emit (m := m) i))
          (evalQGates (([RawGateGen.x (.const (base + d + 1))]).flatMap (RawGateGen.emit (m := m) i)) st') =
        evalQGates (([RawGateGen.x (.const (base + d + 1))]).flatMap (RawGateGen.emit (m := m) i))
          (evalQGates ((xSweep base d).flatMap (RawGateGen.emit (m := m) i)) st') := by
      intro st'
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, RawGateGen.emit, WireExpr.eval]
      cases hfw : finWire m (base + d + 1) with
      | none => simp [evalQGates]
      | some b =>
        simp only [evalQGates, List.foldl_cons, List.foldl_nil]
        exact (applyQGate_xSweep_comm_x i base d b st').symm
    rw [hlast_comm, xSweep_twice_eval i base d]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, RawGateGen.emit, WireExpr.eval]
    cases hfw : finWire m (base + d + 1) with
    | none => simp [evalQGates]
    | some b =>
      simp only [evalQGates, List.foldl_cons, List.foldl_nil]
      exact applyQGate_x_x_id b st

theorem coreChain_eval {m : Nat} (i base d : Nat) (hlt : base + d < m) (st : QState m) :
    evalQGates ((coreChain base d).flatMap (RawGateGen.emit (m := m) i)) st = st := by
  unfold coreChain
  rw [List.flatMap_append, evalQGates_append_lad, fwd_x_rev_eval i base d hlt]
  exact xSweep_twice_eval i base d st

theorem hGadget_eval {m : Nat} (i d : Nat) (hm : d < m) (st : QState m) :
    evalQGates ((hGadget d).flatMap (RawGateGen.emit (m := m) i)) st = scalePow2 1 st := by
  have h0 : 0 < m := by omega
  have hfw0 : finWire m 0 = some ⟨0, h0⟩ := by simp [finWire, h0]
  simp only [hGadget, List.flatMap_append, evalQGates_append_lad]
  rw [coreChain_eval i 0 d (by omega)]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, RawGateGen.emit, WireExpr.eval,
    hfw0, evalQGates, List.foldl_cons, List.foldl_nil]
  exact applyQGate_h_h ⟨0, h0⟩ st

theorem toffoliGadget_eval {m : Nat} (i d : Nat) (hm : 2 * d + 3 < m) (st : QState m) :
    evalQGates ((toffoliGadget d).flatMap (RawGateGen.emit (m := m) i)) st = st := by
  have h1 : d + 1 < m := by omega
  have h2 : 2 * d + 2 < m := by omega
  have h3 : 2 * d + 3 < m := by omega
  have hfw1 : finWire m (d + 1) = some ⟨d + 1, h1⟩ := by simp [finWire, h1]
  have hfw2 : finWire m (2 * d + 2) = some ⟨2 * d + 2, h2⟩ := by simp [finWire, h2]
  have hfw3 : finWire m (2 * d + 3) = some ⟨2 * d + 3, h3⟩ := by simp [finWire, h3]
  have hne13 : (⟨d + 1, h1⟩ : Fin m) ≠ ⟨2 * d + 3, h3⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hne23 : (⟨2 * d + 2, h2⟩ : Fin m) ≠ ⟨2 * d + 3, h3⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hcond : (⟨d + 1, h1⟩ : Fin m) ≠ ⟨2 * d + 3, h3⟩ ∧ (⟨2 * d + 2, h2⟩ : Fin m) ≠ ⟨2 * d + 3, h3⟩ :=
    ⟨hne13, hne23⟩
  simp only [toffoliGadget, List.flatMap_append, evalQGates_append_lad]
  rw [coreChain_eval i (d + 1) d (by omega)]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, RawGateGen.emit, WireExpr.eval,
    hfw1, hfw2, hfw3]
  rw [dite_eq_left hcond]
  exact applyQGate_toffoli_toffoli ⟨d + 1, h1⟩ ⟨2 * d + 2, h2⟩ ⟨2 * d + 3, h3⟩ hne13 hne23 st

private theorem escapeBody_eval {m : Nat} (d : Nat) (hm : 2 * d + 4 ≤ m) (i : Nat) (st : QState m) :
    evalQGates ((escapeBody d).flatMap (RawGateGen.emit (m := m) i)) st =
      scalePow2 1
        (evalQGates (([RawGateGen.cnot (.loopPlus (2 * d + 4)) (.const 0)]).flatMap
          (RawGateGen.emit (m := m) i)) st) := by
  simp only [escapeBody, List.flatMap_append, evalQGates_append_lad]
  rw [hGadget_eval i d (by omega), toffoliGadget_eval i d (by omega)]

private theorem escapeLoop_eval {m : Nat} (d : Nat) (hm : 2 * d + 4 ≤ m) (is : List Nat) (st : QState m) :
    evalQGates (is.flatMap fun i => (escapeBody d).flatMap (RawGateGen.emit (m := m) i)) st =
      scalePow2 is.length
        (evalQGates (is.flatMap fun i =>
          ([RawGateGen.cnot (.loopPlus (2 * d + 4)) (.const 0)]).flatMap
            (RawGateGen.emit (m := m) i)) st) := by
  induction is generalizing st with
  | nil => simp [evalQGates, scalePow2_zero]
  | cons i rest ih =>
    simp only [List.flatMap_cons, List.length_cons, evalQGates_append_lad]
    rw [escapeBody_eval d hm i st, evalQGates_scalePow2, ih, scalePow2_add]
    congr 1
    · omega
    · simp [evalQGates]

theorem escapeFam_anc (d n : Nat) : (escapeFam d).actualAncillas n = 2 * d + 4 := by
  simp [GenFam.actualAncillas, escapeFam, PolySpec.eval]

theorem cleanParityFam_anc (M : Nat) (hM : 1 ≤ M) (n : Nat) : (cleanParityFam M).actualAncillas n = M := by
  simp only [GenFam.actualAncillas, cleanParityFam, PolySpec.eval, Nat.zero_mul, Nat.zero_add]
  have hne : M ≠ 0 := by omega
  simp [hne]

theorem escapeFam_runQuantum (d n : Nat) (x : Bits n) :
    runQuantum ((escapeFam d).eval n) x =
      scalePow2 (n + 1) (runQuantum ((cleanParityFam (2 * d + 4)).eval n) x) := by
  have hm : 2 * d + 4 ≤ n + (escapeFam d).actualAncillas n := by
    rw [escapeFam_anc]; omega
  have hgs : ((escapeFam d).eval n).gates =
      ((List.range (n + 1)).flatMap fun i =>
        (escapeBody d).flatMap (RawGateGen.emit (m := n + (escapeFam d).actualAncillas n) i)) := by
    simp [GenFam.eval, escapeFam, GenBlock.emit, PolySpec.eval]
  have hgc : ((cleanParityFam (2 * d + 4)).eval n).gates =
      ((List.range (n + 1)).flatMap fun i =>
        ([RawGateGen.cnot (.loopPlus (2 * d + 4)) (.const 0)]).flatMap
          (RawGateGen.emit (m := n + (cleanParityFam (2 * d + 4)).actualAncillas n) i)) := by
    simp [GenFam.eval, cleanParityFam, GenBlock.emit, PolySpec.eval]
  show evalQGates ((escapeFam d).eval n).gates
      (basisState (x.padZeros ((escapeFam d).actualAncillas n))) =
    scalePow2 (n + 1) (evalQGates ((cleanParityFam (2 * d + 4)).eval n).gates
      (basisState (x.padZeros ((cleanParityFam (2 * d + 4)).actualAncillas n))))
  rw [hgs, hgc]
  have h := escapeLoop_eval d hm (List.range (n + 1))
    (basisState (x.padZeros ((escapeFam d).actualAncillas n)))
  rw [List.length_range] at h
  exact h

theorem escapeFam_inducedLang_iff_clean (d : Nat) (x : List Bool) :
    (escapeFam d).inducedLang x ↔ (cleanParityFam (2 * d + 4)).inducedLang x := by
  change accepts (runQuantum ((escapeFam d).eval x.length) (Bits.ofList x))
      ((escapeFam d).eval x.length).output ↔
    accepts (runQuantum ((cleanParityFam (2 * d + 4)).eval x.length) (Bits.ofList x))
      ((cleanParityFam (2 * d + 4)).eval x.length).output
  have hout : ((escapeFam d).eval x.length).output =
      ((cleanParityFam (2 * d + 4)).eval x.length).output := rfl
  rw [hout, escapeFam_runQuantum]
  exact accepts_scalePow2 (x.length + 1)
    (runQuantum ((cleanParityFam (2 * d + 4)).eval x.length) (Bits.ofList x))
    ((cleanParityFam (2 * d + 4)).eval x.length).output

theorem escapeFam_in_uniformP (d : Nat) : UniformP (escapeFam d).inducedLang := by
  apply uniformP_of_iff
    (hFree_inducedLang_in_uniformP (cleanParityFam (2 * d + 4))
      (hFreeCDPS_accepts_cleanParityFam (2 * d + 4)))
  intro x
  exact (escapeFam_inducedLang_iff_clean d x).symm

/-! ### 2b. Exact parity characterization and nontriviality of `escapeFam d` -/

private theorem applyQGate_cnot_basis_lad {m : Nat} (c t : Fin m) (h : c ≠ t) (bs : Bits m) :
    applyQGate (.cnot c t h) (basisState bs) =
      basisState (if bs.get c then bs.flip t else bs) := by
  simp only [applyQGate, basisState, QState.mk.injEq, and_true]
  funext s
  by_cases hsc : s.get c = true
  · simp only [hsc, ↓reduceIte]
    by_cases hfl : s.flip t = bs
    · subst hfl
      have hbc : (s.flip t).get c = true := by
        unfold Bits.flip
        rw [Bits.get_set_ne s (Ne.symm h), hsc]
      simp [hbc, bits_flip_flip]
    · by_cases hbc : bs.get c = true
      · simp only [hbc, ↓reduceIte]
        have hne : s ≠ bs.flip t := by
          intro heq; apply hfl; rw [heq, bits_flip_flip]
        simp [hfl, hne]
      · simp only [hbc, Bool.false_eq_true, ↓reduceIte]
        have hne : s ≠ bs := by
          intro heq; subst heq; exact hbc hsc
        simp [hfl, hne]
  · simp only [hsc, Bool.false_eq_true, ↓reduceIte]
    by_cases heq : s = bs
    · subst heq; simp [hsc]
    · by_cases hbc : bs.get c = true
      · simp only [hbc, ↓reduceIte]
        have hne : s ≠ bs.flip t := by
          intro hsf
          have : s.get c = (bs.flip t).get c := congrArg (fun b => b.get c) hsf
          unfold Bits.flip at this
          rw [Bits.get_set_ne bs (Ne.symm h), hbc] at this
          exact hsc this
        simp [heq, hne]
      · simp [hbc, heq]

private theorem sumOver_ite_eq_lad {m : Nat} (s : Bits m) (v : Nat) :
    sumOver m (fun bs => if bs = s then v else 0) = v := by
  induction m with
  | zero => cases s; simp [sumOver]
  | succ m ih =>
    cases s with
    | cons b rest =>
      cases b
      · simp only [sumOver]
        have hfalse : (fun bs : Bits m => if Bits.cons false bs = Bits.cons false rest then v else 0) =
            (fun bs : Bits m => if bs = rest then v else 0) := by funext bs; simp
        have htrue : (fun bs : Bits m => if Bits.cons true bs = Bits.cons false rest then v else 0) =
            (fun _ => 0) := by funext bs; simp
        rw [hfalse, htrue, ih rest, sumOver_zero, Nat.add_zero]
      · simp only [sumOver]
        have hfalse : (fun bs : Bits m => if Bits.cons false bs = Bits.cons true rest then v else 0) =
            (fun _ => 0) := by funext bs; simp
        have htrue : (fun bs : Bits m => if Bits.cons true bs = Bits.cons true rest then v else 0) =
            (fun bs : Bits m => if bs = rest then v else 0) := by funext bs; simp
        rw [hfalse, htrue, sumOver_zero, ih rest, Nat.zero_add]

private theorem accepts_basisState_iff_lad {m : Nat} (bs : Bits m) (out : Fin m) :
    accepts (basisState bs) out ↔ bs.get out = true := by
  unfold accepts acceptWeight basisState
  dsimp only
  have hfun : (fun s : Bits m => if s.get out then ((if s = bs then (1 : Int) else 0)).natAbs ^ 2 else 0) =
      (fun s : Bits m => if s = bs then (if bs.get out then 1 else 0) else 0) := by
    funext s
    by_cases heq : s = bs
    · subst heq; cases s.get out <;> simp
    · simp [heq]
  rw [hfun, sumOver_ite_eq_lad]
  cases bs.get out <;> simp

private theorem bits_get_padZeros_shift_lad {n k : Nat} (x : Bits n) (i : Nat) (hi : i < n) :
    (x.padZeros k).get ⟨k + i, by omega⟩ = x.get ⟨i, hi⟩ := by
  induction k with
  | zero => simp only [Bits.padZeros, Nat.zero_add]
  | succ k ih => simp only [Bits.padZeros, Nat.succ_add]; exact ih

private theorem bits_get_padZeros_zero_lad {n k : Nat} (hk : 1 ≤ k) (x : Bits n) :
    (x.padZeros k).get ⟨0, by omega⟩ = false := by
  cases k with
  | zero => omega
  | succ k => rfl

private theorem bits_ofList_get_lad (x : List Bool) (i : Nat) (hi : i < x.length) :
    (Bits.ofList x).get ⟨i, hi⟩ = x[i] := by
  induction x generalizing i with
  | nil => simp at hi
  | cons b rest ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [Bits.ofList, Bits.get, List.getElem_cons_succ]
      exact ih i (Nat.lt_of_succ_lt_succ hi)

private theorem cleanParityM_step {m : Nat} (M : Nat) (hM : 1 ≤ M) (hm : M ≤ m) (i : Nat) (bs : Bits m) :
    evalQGates (([RawGateGen.cnot (.loopPlus M) (.const 0)]).flatMap (RawGateGen.emit (m := m) i)) (basisState bs) =
      if hi : i + M < m then
        basisState (if bs.get ⟨i + M, hi⟩ then bs.flip ⟨0, by omega⟩ else bs)
      else
        basisState bs := by
  have h0 : 0 < m := by omega
  have hfw0 : finWire m 0 = some ⟨0, h0⟩ := by simp [finWire, h0]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, RawGateGen.emit, WireExpr.eval]
  by_cases hi : i + M < m
  · have hfwi : finWire m (i + M) = some ⟨i + M, hi⟩ := by simp [finWire, hi]
    have hne : (⟨i + M, hi⟩ : Fin m) ≠ ⟨0, h0⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    simp only [hfwi, hfw0, hi, ↓reduceDIte]
    rw [dite_eq_left hne]
    exact applyQGate_cnot_basis_lad ⟨i + M, hi⟩ ⟨0, h0⟩ hne bs
  · have hfwi : finWire m (i + M) = none := by simp [finWire, hi]
    simp [hfwi, hi, evalQGates]

private theorem cleanParityM_prefix {m : Nat} (M : Nat) (hM : 1 ≤ M) (hm : M ≤ m)
    (k : Nat) (hk : k + M ≤ m) (bs : Bits m) :
    ∃ bs' : Bits m,
      evalQGates ((List.range k).flatMap fun i =>
        ([RawGateGen.cnot (.loopPlus M) (.const 0)]).flatMap (RawGateGen.emit (m := m) i)) (basisState bs) =
        basisState bs' ∧
      (∀ j : Fin m, j.val ≠ 0 → bs'.get j = bs.get j) ∧
      bs'.get ⟨0, by omega⟩ =
        (List.range k).foldl (fun acc i =>
          if hi : i + M < m then xor acc (bs.get ⟨i + M, hi⟩) else acc)
          (bs.get ⟨0, by omega⟩) := by
  induction k with
  | zero => exact ⟨bs, rfl, fun _ _ => rfl, rfl⟩
  | succ k ih =>
    obtain ⟨bs1, heval1, hother1, hzero1⟩ := ih (by omega)
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
      evalQGates_append_lad, heval1, cleanParityM_step M hM hm]
    have hklt : k + M < m := by omega
    simp only [hklt, ↓reduceDIte]
    set bs2 := if bs1.get ⟨k + M, hklt⟩ then bs1.flip ⟨0, by omega⟩ else bs1
    refine ⟨bs2, rfl, ?_, ?_⟩
    · intro j hj
      show (if bs1.get ⟨k + M, hklt⟩ then bs1.flip ⟨0, by omega⟩ else bs1).get j = bs.get j
      split
      · have hne : (⟨0, by omega⟩ : Fin m) ≠ j := by intro h; apply hj; rw [← h]
        unfold Bits.flip
        rw [Bits.get_set_ne bs1 hne, hother1 j hj]
      · exact hother1 j hj
    · rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp only [hklt, ↓reduceDIte]
      have hkM : bs1.get ⟨k + M, hklt⟩ = bs.get ⟨k + M, hklt⟩ :=
        hother1 ⟨k + M, hklt⟩ (by dsimp; omega)
      rw [← hzero1]
      show (if bs1.get ⟨k + M, hklt⟩ then bs1.flip ⟨0, by omega⟩ else bs1).get ⟨0, by omega⟩ =
        xor (bs1.get ⟨0, by omega⟩) (bs.get ⟨k + M, hklt⟩)
      rw [hkM]
      cases bs.get ⟨k + M, hklt⟩
      · simp
      · simp [Bits.flip, Bits.get_set_same]

private theorem foldl_range_eq_foldl_list_lad (x : List Bool) (init : Bool) :
    (List.range x.length).foldl
      (fun acc i => if hi : i < x.length then xor acc x[i] else acc) init =
      x.foldl xor init := by
  induction x generalizing init with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.length_cons, List.foldl_cons]
    rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
    simp only [Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero]
    have hstep : (fun acc i => if hi : i + 1 < rest.length + 1 then xor acc (b :: rest)[i + 1] else acc) =
        (fun acc i => if hi : i < rest.length then xor acc rest[i] else acc) := by
      funext acc i
      by_cases hi : i < rest.length
      · have h1 : i + 1 < rest.length + 1 := by omega
        simp [hi, h1]
      · have h1 : ¬ (i + 1 < rest.length + 1) := by omega
        simp [hi, h1]
    rw [hstep]
    exact ih (xor init b)

private theorem cleanParityM_eval_aux (M : Nat) (hM : 1 ≤ M) (x : List Bool) (a : Nat) (ha : a = M)
    (out : Fin (x.length + a)) (hout : out.val = 0) :
    accepts
      (evalQGates
        ((List.range (x.length + 1)).flatMap fun i =>
          ([RawGateGen.cnot (.loopPlus M) (.const 0)]).flatMap (RawGateGen.emit (m := x.length + a) i))
        (basisState ((Bits.ofList x).padZeros a)))
      out ↔ x.foldl xor false = true := by
  subst a
  have hm : M ≤ x.length + M := by omega
  rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, evalQGates_append_lad]
  obtain ⟨bs', heval, _, hzero⟩ :=
    cleanParityM_prefix M hM hm x.length (Nat.le_refl _) ((Bits.ofList x).padZeros M)
  rw [heval, cleanParityM_step M hM hm]
  have hnot : ¬ (x.length + M < x.length + M) := Nat.lt_irrefl _
  simp only [hnot, ↓reduceDIte]
  have hout' : out = ⟨0, by omega⟩ := Fin.ext hout
  rw [hout', accepts_basisState_iff_lad, hzero, bits_get_padZeros_zero_lad hM]
  have hfn : (fun (acc : Bool) (i : Nat) =>
      if hi : i + M < x.length + M then xor acc (((Bits.ofList x).padZeros M).get ⟨i + M, hi⟩) else acc) =
      (fun (acc : Bool) (i : Nat) => if hi : i < x.length then xor acc x[i] else acc) := by
    funext acc i
    by_cases hi : i < x.length
    · have hi' : i + M < x.length + M := by omega
      simp only [hi, hi', ↓reduceDIte]
      have hidx : (⟨i + M, hi'⟩ : Fin (x.length + M)) = ⟨M + i, by omega⟩ := Fin.ext (Nat.add_comm i M)
      rw [hidx, bits_get_padZeros_shift_lad (Bits.ofList x) i hi, bits_ofList_get_lad x i hi]
    · have hi' : ¬ (i + M < x.length + M) := by omega
      simp [hi, hi']
  rw [hfn, foldl_range_eq_foldl_list_lad]

theorem cleanParityFam_inducedLang_iff_parity (M : Nat) (hM : 1 ≤ M) (x : List Bool) :
    (cleanParityFam M).inducedLang x ↔ x.foldl xor false = true := by
  change accepts (runQuantum ((cleanParityFam M).eval x.length) (Bits.ofList x))
      ((cleanParityFam M).eval x.length).output ↔ x.foldl xor false = true
  have hgs : ((cleanParityFam M).eval x.length).gates =
      (List.range (x.length + 1)).flatMap fun i =>
        ([RawGateGen.cnot (.loopPlus M) (.const 0)]).flatMap
          (RawGateGen.emit (m := x.length + (cleanParityFam M).actualAncillas x.length) i) := by
    simp [GenFam.eval, cleanParityFam, GenBlock.emit, PolySpec.eval]
  have hout : ((cleanParityFam M).eval x.length).output.val = 0 := by
    have hpos : 0 < x.length + (cleanParityFam M).actualAncillas x.length := by
      rw [cleanParityFam_anc M hM]; omega
    change (if h : 0 < x.length + (cleanParityFam M).actualAncillas x.length then
      (⟨0, h⟩ : Fin (x.length + (cleanParityFam M).actualAncillas x.length)) else ⟨0, by omega⟩).val = 0
    simp [hpos]
  unfold runQuantum
  rw [hgs]
  exact cleanParityM_eval_aux M hM x ((cleanParityFam M).actualAncillas x.length)
    (cleanParityFam_anc M hM x.length) ((cleanParityFam M).eval x.length).output hout

theorem escapeFam_inducedLang_iff_parity (d : Nat) (x : List Bool) :
    (escapeFam d).inducedLang x ↔ x.foldl xor false = true :=
  (escapeFam_inducedLang_iff_clean d x).trans (cleanParityFam_inducedLang_iff_parity (2 * d + 4) (by omega) x)

theorem escapeFam_nontrivial_at_length (d n : Nat) (hn : 1 ≤ n) :
    (∃ x : List Bool, x.length = n ∧ (escapeFam d).inducedLang x) ∧
    (∃ y : List Bool, y.length = n ∧ ¬ (escapeFam d).inducedLang y) := by
  refine ⟨⟨true :: List.replicate (n - 1) false, ?_, ?_⟩, ⟨List.replicate n false, ?_, ?_⟩⟩
  · simp [Nat.sub_add_cancel hn]
  · rw [escapeFam_inducedLang_iff_parity]
    have hrep : ∀ k : Nat, (List.replicate k false).foldl xor true = true := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => simpa [List.replicate_succ] using ih
    simpa [List.foldl_cons] using hrep (n - 1)
  · simp
  · rw [escapeFam_inducedLang_iff_parity]
    have hrep : ∀ k : Nat, (List.replicate k false).foldl xor false = false := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => simpa [List.replicate_succ] using ih
    simp [hrep n]

theorem escapeFam_nontrivial (d : Nat) :
    (∃ x, (escapeFam d).inducedLang x) ∧ (∃ y, ¬ (escapeFam d).inducedLang y) := by
  obtain ⟨⟨x, _, hx⟩, ⟨y, _, hy⟩⟩ := escapeFam_nontrivial_at_length d 1 (Nat.le_refl 1)
  exact ⟨⟨x, hx⟩, ⟨y, hy⟩⟩

end FalsifierDSL
end PvsBQP
