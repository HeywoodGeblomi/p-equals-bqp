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


/-! ## 3a. Rejection by `maxCDPS` and invariance under `cancelPairs` and `commCancel` -/

private theorem absH_pos_of_mem_h {l : List GAbs} (h : GAbs.h ∈ l) : 0 < absH l := by
  induction l with
  | nil => simp at h
  | cons a rest ih =>
    simp only [List.mem_cons] at h
    cases a with
    | h => simp [absH]
    | toff =>
      rcases h with h | h
      · cases h
      · simp [absH]; exact ih h
    | oth =>
      rcases h with h | h
      · cases h
      · simp [absH]; exact ih h

private theorem absT_pos_of_mem_toff {l : List GAbs} (h : GAbs.toff ∈ l) : 0 < absT l := by
  induction l with
  | nil => simp at h
  | cons a rest ih =>
    simp only [List.mem_cons] at h
    cases a with
    | toff => simp [absT]
    | h =>
      rcases h with h | h
      · cases h
      · simp [absT]; exact ih h
    | oth =>
      rcases h with h | h
      · cases h
      · simp [absT]; exact ih h

private theorem bodyAbsRaw_escapeBody_has_h (d : Nat) :
    0 < absH (bodyAbsRaw (escapeBody d)) := by
  apply absH_pos_of_mem_h
  simp [escapeBody, hGadget, bodyAbsRaw, RawGateGen.abs]

private theorem bodyAbsRaw_escapeBody_has_toff (d : Nat) :
    0 < absT (bodyAbsRaw (escapeBody d)) := by
  apply absT_pos_of_mem_toff
  simp [escapeBody, toffoliGadget, bodyAbsRaw, RawGateGen.abs]

private theorem bodyAbsRaw_escapeBody_has_postHT (d : Nat) :
    0 < absPostHT (bodyAbsRaw (escapeBody d)) := by
  have hmem : GAbs.toff ∈ bodyAbsRaw (coreChain 0 d ++ [.h (.const 0)] ++ toffoliGadget d) := by
    simp [toffoliGadget, bodyAbsRaw, RawGateGen.abs]
  have hpos := absT_pos_of_mem_toff hmem
  have hform : bodyAbsRaw (escapeBody d) =
      GAbs.oth :: GAbs.h :: bodyAbsRaw (coreChain 0 d ++ [.h (.const 0)] ++ toffoliGadget d) := by
    simp [escapeBody, hGadget, bodyAbsRaw, RawGateGen.abs, List.append_assoc]
  rw [hform]
  simp only [absPostHT, absSplit, absT]
  exact hpos

/-- All 8 checkers in `maxCDPS` reject `escapeFam d` for every `d : Nat`. -/
theorem maxCDPS_rejects_escapeFam (d : Nat) :
    maxCDPS.decide (escapeFam d) = false := by
  rw [maxCDPS_decide_eq]
  have hp : decideFullPillarCDP (escapeFam d) = false := rfl
  have hf : isHFree (escapeFam d) = false := by
    simp [isHFree, GenBlock.isHFree, escapeFam, escapeBody, hGadget, RawGateGen.isHFree]
  have hH : absH (bodyAbsRaw (escapeBody d)) ≠ 0 := Nat.ne_of_gt (bodyAbsRaw_escapeBody_has_h d)
  have hT : absT (bodyAbsRaw (escapeBody d)) ≠ 0 := Nat.ne_of_gt (bodyAbsRaw_escapeBody_has_toff d)
  have hP : absPostHT (bodyAbsRaw (escapeBody d)) ≠ 0 := Nat.ne_of_gt (bodyAbsRaw_escapeBody_has_postHT d)
  have hw : decideWidenedCDP (escapeFam d) = false := by
    simp [decideWidenedCDP, isClassicalThenClifford, isConstHadamard, isConstToffoli,
      scanPost, sumBounds, escapeFam, GenBlock.summ, loopPostOK, loopHBound, loopTBound,
      PolySpec.constBound, hH, hT, hP]
  simp [hp, hw, hf]

/-! ### Invariance under `commCancel` and `cancelPairs` -/

private theorem cancelFromStack_eq_none_of_not_mem (g : RawGateGen) :
    ∀ acc : List RawGateGen, g ∉ acc → cancelFromStack g acc = none
  | [], _ => rfl
  | a :: rest, h => by
    have hne : g ≠ a := fun heq => h (by simp [heq])
    have hrest : g ∉ rest := fun hmem => h (by simp [hmem])
    simp only [cancelFromStack, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
    split
    · rw [cancelFromStack_eq_none_of_not_mem g rest hrest]
    · rfl

private theorem cancelFromStack_eq_none_of_blocked (g b : RawGateGen)
    (hb : g ≠ b) (hnc : gatesCommute g b = false) :
    ∀ (mid rest : List RawGateGen), g ∉ mid → cancelFromStack g (mid ++ b :: rest) = none
  | [], rest, _ => by
    simp [cancelFromStack, beq_false_of_ne hb, hnc]
  | a :: mid, rest, hmid => by
    have hne : g ≠ a := fun heq => hmid (by simp [heq])
    have hmid' : g ∉ mid := fun hmem => hmid (by simp [hmem])
    simp only [List.cons_append, cancelFromStack, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
    split
    · rw [cancelFromStack_eq_none_of_blocked g b hb hnc mid rest hmid']
    · rfl

private theorem commCancelStep_eq_of_forall_none :
    ∀ (gs acc : List RawGateGen),
      (∀ pre g post, gs = pre ++ g :: post → cancelFromStack g (pre.reverse ++ acc) = none) →
      commCancelStep acc gs = acc.reverse ++ gs
  | [], acc, _ => by simp [commCancelStep]
  | g :: gs, acc, h => by
    have hg : cancelFromStack g acc = none := by
      simpa using h [] g gs rfl
    simp only [commCancelStep, hg]
    have ih := commCancelStep_eq_of_forall_none gs (g :: acc) (fun pre' g' post' hgs => by
      have := h (g :: pre') g' post' (by simp [hgs])
      simpa [List.reverse_cons, List.append_assoc] using this)
    rw [ih]
    simp [List.reverse_cons, List.append_assoc]

private theorem cancelPairsStep_eq_of_forall_none :
    ∀ (gs acc : List RawGateGen),
      (∀ pre g post, gs = pre ++ g :: post → cancelFromStack g (pre.reverse ++ acc) = none) →
      cancelPairsStep acc gs = acc.reverse ++ gs
  | [], acc, _ => by simp [cancelPairsStep]
  | g :: gs, acc, h => by
    have hg : cancelFromStack g acc = none := by
      simpa using h [] g gs rfl
    have hstep : cancelPairsStep acc (g :: gs) = cancelPairsStep (g :: acc) gs := by
      cases acc with
      | nil => rfl
      | cons a rest =>
        have hne : g ≠ a := by
          intro heq
          subst heq
          simp [cancelFromStack] at hg
        simp [cancelPairsStep, beq_false_of_ne hne]
    rw [hstep]
    have ih := cancelPairsStep_eq_of_forall_none gs (g :: acc) (fun pre' g' post' hgs => by
      have := h (g :: pre') g' post' (by simp [hgs])
      simpa [List.reverse_cons, List.append_assoc] using this)
    rw [ih]
    simp [List.reverse_cons, List.append_assoc]

private theorem mem_fwdCNOT_iff (base : Nat) :
    ∀ (d : Nat) (g : RawGateGen),
      g ∈ fwdCNOT base d ↔ ∃ j < d, g = .cnot (.const (base + j)) (.const (base + j + 1))
  | 0, g => by simp [fwdCNOT]
  | d + 1, g => by
    simp only [fwdCNOT, List.mem_cons, mem_fwdCNOT_iff base d]
    constructor
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨d, Nat.lt_succ_self d, rfl⟩
      · exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      by_cases hjd : j = d
      · subst hjd; exact Or.inl rfl
      · exact Or.inr ⟨j, by omega, rfl⟩

private theorem mem_revCNOT_iff (base : Nat) :
    ∀ (d : Nat) (g : RawGateGen),
      g ∈ revCNOT base d ↔ ∃ j < d, g = .cnot (.const (base + j)) (.const (base + j + 1))
  | 0, g => by simp [revCNOT]
  | d + 1, g => by
    simp only [revCNOT, List.mem_append, List.mem_singleton, mem_revCNOT_iff base d]
    constructor
    · rintro (⟨j, hj, rfl⟩ | rfl)
      · exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
      · exact ⟨d, Nat.lt_succ_self d, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      by_cases hjd : j = d
      · subst hjd; exact Or.inr rfl
      · exact Or.inl ⟨j, by omega, rfl⟩

private theorem mem_xSweep_iff (base : Nat) :
    ∀ (d : Nat) (g : RawGateGen),
      g ∈ xSweep base d ↔ ∃ j ≤ d, g = .x (.const (base + j))
  | 0, g => by
    simp only [xSweep, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨0, Nat.le_refl 0, by simp⟩
    · rintro ⟨j, hj, rfl⟩; simp [show j = 0 by omega]
  | d + 1, g => by
    simp only [xSweep, List.mem_append, List.mem_singleton, mem_xSweep_iff base d]
    constructor
    · rintro (⟨j, hj, rfl⟩ | rfl)
      · exact ⟨j, Nat.le_succ_of_le hj, rfl⟩
      · exact ⟨d + 1, Nat.le_refl _, by simp [Nat.add_assoc]⟩
    · rintro ⟨j, hj, rfl⟩
      by_cases hjd : j = d + 1
      · subst hjd; exact Or.inr (by simp [Nat.add_assoc])
      · exact Or.inl ⟨j, by omega, rfl⟩

private theorem split_append_cases {α : Type} {a b pre post : List α} {g : α}
    (h : a ++ b = pre ++ g :: post) :
    (∃ post1, a = pre ++ g :: post1) ∨ (∃ pre2, pre = a ++ pre2 ∧ b = pre2 ++ g :: post) := by
  induction a generalizing pre with
  | nil =>
    exact Or.inr ⟨pre, rfl, h⟩
  | cons x xs ih =>
    cases pre with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Or.inl ⟨xs, rfl⟩
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, hrest⟩ := h
      rcases ih hrest with ⟨post1, ha⟩ | ⟨pre2, hpre, hb⟩
      · exact Or.inl ⟨post1, by simp [ha]⟩
      · exact Or.inr ⟨pre2, by simp [hpre], hb⟩

private theorem fwdCNOT_split (base : Nat) :
    ∀ (d : Nat) (pre post : List RawGateGen) (g : RawGateGen),
      fwdCNOT base d = pre ++ g :: post →
      ∃ j < d, g = .cnot (.const (base + j)) (.const (base + j + 1)) ∧ g ∉ pre
  | 0, pre, _, _, h => by cases pre <;> simp [fwdCNOT] at h
  | d + 1, pre, post, g, h => by
    cases pre with
    | nil =>
      simp only [fwdCNOT, List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, _⟩ := h
      exact ⟨d, Nat.lt_succ_self d, rfl, by simp⟩
    | cons a pre' =>
      simp only [fwdCNOT, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, hrest⟩ := h
      obtain ⟨j, hj, rfl, hnot⟩ := fwdCNOT_split base d pre' post g hrest
      refine ⟨j, Nat.lt_succ_of_lt hj, rfl, ?_⟩
      simp only [List.mem_cons, not_or]
      refine ⟨?_, hnot⟩
      intro heq
      have := RawGateGen.cnot.inj heq
      have := WireExpr.const.inj this.1
      omega

private theorem revCNOT_split (base : Nat) :
    ∀ (d : Nat) (pre post : List RawGateGen) (g : RawGateGen),
      revCNOT base d = pre ++ g :: post →
      (pre = [] ∧ g = .cnot (.const base) (.const (base + 1))) ∨
      (∃ j, j + 1 < d ∧ g = .cnot (.const (base + j + 1)) (.const (base + j + 2)) ∧
        ∃ pre', pre = pre' ++ [.cnot (.const (base + j)) (.const (base + j + 1))])
  | 0, pre, _, _, h => by cases pre <;> simp [revCNOT] at h
  | d + 1, pre, post, g, h => by
    simp only [revCNOT] at h
    rcases split_append_cases h with ⟨post1, ha⟩ | ⟨pre2, hpre, hb⟩
    · rcases revCNOT_split base d pre post1 g ha with ⟨hnil, hg⟩ | ⟨j, hj, hg, pre', hpre'⟩
      · exact Or.inl ⟨hnil, hg⟩
      · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, hg, pre', hpre'⟩
    · cases pre2 with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hb
        obtain ⟨rfl, _⟩ := hb
        simp only [List.append_nil] at hpre
        cases d with
        | zero =>
          exact Or.inl ⟨by simpa [revCNOT] using hpre, by simp⟩
        | succ d' =>
          exact Or.inr ⟨d', Nat.lt_succ_self _, by simp [Nat.add_assoc], revCNOT base d',
            by simpa [revCNOT, Nat.add_assoc] using hpre⟩
      | cons a rest =>
        simp at hb

private theorem xSweep_split (base : Nat) :
    ∀ (d : Nat) (pre post : List RawGateGen) (g : RawGateGen),
      xSweep base d = pre ++ g :: post →
      (pre = [] ∧ g = .x (.const base)) ∨
      (∃ j, 1 ≤ j ∧ j ≤ d ∧ g = .x (.const (base + j)) ∧ g ∉ pre)
  | 0, pre, _, g, h => by
    cases pre with
    | nil =>
      simp only [xSweep, List.nil_append, List.cons.injEq] at h
      exact Or.inl ⟨rfl, h.1.symm⟩
    | cons _ _ => simp [xSweep] at h
  | d + 1, pre, post, g, h => by
    simp only [xSweep] at h
    rcases split_append_cases h with ⟨post1, ha⟩ | ⟨pre2, hpre, hb⟩
    · rcases xSweep_split base d pre post1 g ha with ⟨hnil, hg⟩ | ⟨j, hj1, hjd, hg, hnot⟩
      · exact Or.inl ⟨hnil, hg⟩
      · exact Or.inr ⟨j, hj1, Nat.le_succ_of_le hjd, hg, hnot⟩
    · cases pre2 with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hb
        obtain ⟨rfl, _⟩ := hb
        simp only [List.append_nil] at hpre
        refine Or.inr ⟨d + 1, by omega, Nat.le_refl _, by simp [Nat.add_assoc], ?_⟩
        rw [hpre, mem_xSweep_iff]
        rintro ⟨j, hj, heq⟩
        have := WireExpr.const.inj (RawGateGen.x.inj heq)
        omega
      | cons _ _ => simp at hb

private theorem revCNOT_cons_of_pos (base d : Nat) (hd : 1 ≤ d) :
    ∃ tail : List RawGateGen,
      revCNOT base d = .cnot (.const base) (.const (base + 1)) :: tail ∧
      RawGateGen.x (.const base) ∉ tail := by
  cases d with
  | zero => omega
  | succ d' =>
    induction d' with
    | zero => exact ⟨[], by simp [revCNOT], by simp⟩
    | succ d'' ih =>
      obtain ⟨tail, htail, hnot⟩ := ih (by omega)
      refine ⟨tail ++ [.cnot (.const (base + (d'' + 1))) (.const (base + (d'' + 1) + 1))], ?_, ?_⟩
      · change revCNOT base (d'' + 1) ++ _ = _
        rw [htail]; rfl
      · simp [hnot]

private theorem xSweep_cons (base : Nat) :
    ∀ d : Nat, ∃ tail : List RawGateGen,
      xSweep base d = .x (.const base) :: tail ∧
      (∀ g ∈ tail, ∃ j, 1 ≤ j ∧ j ≤ d ∧ g = .x (.const (base + j)))
  | 0 => ⟨[], rfl, by simp⟩
  | d + 1 => by
    obtain ⟨tail, htail, hall⟩ := xSweep_cons base d
    refine ⟨tail ++ [.x (.const (base + d + 1))], by simp [xSweep, htail], ?_⟩
    intro g hg
    simp only [List.mem_append, List.mem_singleton] at hg
    rcases hg with hg | rfl
    · obtain ⟨j, hj1, hjd, rfl⟩ := hall g hg
      exact ⟨j, hj1, Nat.le_succ_of_le hjd, rfl⟩
    · exact ⟨d + 1, by omega, Nat.le_refl _, by simp [Nat.add_assoc]⟩

private theorem coreChain_noCancel (base d : Nat) (hd : 1 ≤ d) (acc : List RawGateGen)
    (hacc_cnot : ∀ j < d, RawGateGen.cnot (.const (base + j)) (.const (base + j + 1)) ∉ acc)
    (hacc_x : ∀ j ≤ d, RawGateGen.x (.const (base + j)) ∉ acc) :
    ∀ pre g post, coreChain base d = pre ++ g :: post →
      cancelFromStack g (pre.reverse ++ acc) = none := by
  intro pre g post hsplit
  unfold coreChain at hsplit
  rcases split_append_cases hsplit with ⟨post1, h1⟩ | ⟨pre2, rfl, h2⟩
  · rcases split_append_cases h1 with ⟨post2, h1a⟩ | ⟨pre3, rfl, h1b⟩
    · rcases split_append_cases h1a with ⟨post3, h1a1⟩ | ⟨pre4, rfl, h1a2⟩
      · obtain ⟨j, hj, rfl, hnot⟩ := fwdCNOT_split base d pre post3 g h1a1
        apply cancelFromStack_eq_none_of_not_mem
        simp [hnot, hacc_cnot j hj]
      · cases pre4 with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at h1a2
          obtain ⟨rfl, _⟩ := h1a2
          apply cancelFromStack_eq_none_of_not_mem
          simp only [List.append_nil, List.mem_append, List.mem_reverse, not_or]
          refine ⟨?_, by simpa using hacc_x 0 (Nat.zero_le d)⟩
          rw [mem_fwdCNOT_iff]
          rintro ⟨_, _, h⟩; cases h
        | cons _ _ => simp at h1a2
    · rcases revCNOT_split base d pre3 post1 g h1b with ⟨rfl, rfl⟩ | ⟨j, hj, rfl, pre', rfl⟩
      · have hnc : gatesCommute (.cnot (.const base) (.const (base + 1))) (.x (.const base)) = false := by
          simp [gatesCommute, wireExprNeq]
        have hb : RawGateGen.cnot (.const base) (.const (base + 1)) ≠ .x (.const base) := by intro h; cases h
        simpa [List.reverse_append, List.append_assoc] using
          cancelFromStack_eq_none_of_blocked _ (.x (.const base)) hb hnc []
            ((fwdCNOT base d).reverse ++ acc) (by simp)
      · have hnc : gatesCommute (.cnot (.const (base + j + 1)) (.const (base + j + 2)))
            (.cnot (.const (base + j)) (.const (base + j + 1))) = false := by
          simp [gatesCommute, wireExprNeq]
        have hb : RawGateGen.cnot (.const (base + j + 1)) (.const (base + j + 2)) ≠
            .cnot (.const (base + j)) (.const (base + j + 1)) := by
          intro h; have := WireExpr.const.inj (RawGateGen.cnot.inj h).1; omega
        simpa [List.reverse_append, List.append_assoc] using
          cancelFromStack_eq_none_of_blocked _ (.cnot (.const (base + j)) (.const (base + j + 1)))
            hb hnc [] (pre'.reverse ++ (RawGateGen.x (.const base) :: (fwdCNOT base d).reverse ++ acc)) (by simp)
  · rcases xSweep_split base d pre2 post g h2 with ⟨rfl, rfl⟩ | ⟨j, hj1, hjd, rfl, hnot⟩
    · obtain ⟨tail, htail, hnot_tail⟩ := revCNOT_cons_of_pos base d hd
      have hnc : gatesCommute (.x (.const base)) (.cnot (.const base) (.const (base + 1))) = false := by
        simp [gatesCommute, wireExprNeq]
      have hb : RawGateGen.x (.const base) ≠ .cnot (.const base) (.const (base + 1)) := by intro h; cases h
      have hrev : ((fwdCNOT base d ++ [RawGateGen.x (.const base)] ++ revCNOT base d) ++ []).reverse ++ acc =
          tail.reverse ++ RawGateGen.cnot (.const base) (.const (base + 1)) ::
            (RawGateGen.x (.const base) :: (fwdCNOT base d).reverse ++ acc) := by
        simp [htail, List.reverse_append, List.append_assoc]
      rw [hrev]
      exact cancelFromStack_eq_none_of_blocked _ _ hb hnc tail.reverse _ (by simpa using hnot_tail)
    · apply cancelFromStack_eq_none_of_not_mem
      intro hmem
      simp only [List.reverse_append, List.mem_append, List.mem_reverse, List.mem_singleton,
        mem_revCNOT_iff, mem_fwdCNOT_iff] at hmem
      rcases hmem with (h | (⟨_, _, heq⟩ | h | ⟨_, _, heq⟩)) | h
      · exact hnot h
      · cases heq
      · have := WireExpr.const.inj (RawGateGen.x.inj h); omega
      · cases heq
      · exact hacc_x j hjd h

private theorem mem_coreChain_wires (base d : Nat) (g : RawGateGen) (hg : g ∈ coreChain base d) :
    (∃ j < d, g = .cnot (.const (base + j)) (.const (base + j + 1))) ∨
    (∃ j ≤ d, g = .x (.const (base + j))) := by
  simp only [coreChain, List.mem_append, List.mem_singleton] at hg
  rcases hg with ((h | rfl) | h) | h
  · exact Or.inl ((mem_fwdCNOT_iff base d g).1 h)
  · exact Or.inr ⟨0, Nat.zero_le d, by simp⟩
  · exact Or.inl ((mem_revCNOT_iff base d g).1 h)
  · exact Or.inr ((mem_xSweep_iff base d g).1 h)

theorem escapeBody_noCancel (d : Nat) (hd : 1 ≤ d) :
    ∀ pre g post, escapeBody d = pre ++ g :: post →
      cancelFromStack g pre.reverse = none := by
  intro pre g post hsplit
  have hrew : escapeBody d =
      [.cnot (.loopPlus (2 * d + 4)) (.const 0)] ++ hGadget d ++ toffoliGadget d := rfl
  rw [hrew] at hsplit
  rcases split_append_cases hsplit with ⟨post1, h1⟩ | ⟨pre2, rfl, h2⟩
  · rcases split_append_cases h1 with ⟨post2, h1a⟩ | ⟨pre3, rfl, h1b⟩
    · cases pre with
      | nil => rfl
      | cons _ _ => simp at h1a
    · unfold hGadget at h1b
      rcases split_append_cases h1b with ⟨post2, h1b1⟩ | ⟨pre4, rfl, h1b2⟩
      · rcases split_append_cases h1b1 with ⟨post3, h1b1a⟩ | ⟨pre5, rfl, h1b1b⟩
        · cases pre3 with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at h1b1a
            obtain ⟨rfl, _⟩ := h1b1a
            apply cancelFromStack_eq_none_of_not_mem
            simp
          | cons _ _ => simp at h1b1a
        · have h := coreChain_noCancel 0 d hd [.h (.const 0), .cnot (.loopPlus (2 * d + 4)) (.const 0)]
            (fun _ _ => by simp) (fun _ _ => by simp) pre5 g post2 h1b1b
          simpa [List.reverse_append, List.append_assoc] using h
      · cases pre4 with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at h1b2
          obtain ⟨rfl, _⟩ := h1b2
          obtain ⟨tail, htail, hall⟩ := xSweep_cons 0 d
          have hnc : gatesCommute (.h (.const 0)) (.x (.const 0)) = false := by
            simp [gatesCommute, wireNotIn, RawGateGen.wires, wireExprNeq]
          have hb : RawGateGen.h (.const 0) ≠ .x (.const 0) := by intro h; cases h
          have hnot : RawGateGen.h (.const 0) ∉ tail.reverse := by
            simp only [List.mem_reverse]
            intro hmem
            obtain ⟨_, _, _, heq⟩ := hall _ hmem
            cases heq
          have hrev :
              ([RawGateGen.cnot (.loopPlus (2 * d + 4)) (.const 0)] ++
                ([RawGateGen.h (.const 0)] ++ coreChain 0 d ++ [])).reverse =
              tail.reverse ++ RawGateGen.x (.const 0) ::
                ((revCNOT 0 d).reverse ++ [RawGateGen.x (.const 0)] ++ (fwdCNOT 0 d).reverse ++
                  [RawGateGen.h (.const 0), RawGateGen.cnot (.loopPlus (2 * d + 4)) (.const 0)]) := by
            simp [coreChain, htail, List.reverse_append, List.append_assoc]
          rw [hrev]
          exact cancelFromStack_eq_none_of_blocked _ _ hb hnc tail.reverse _ hnot
        | cons _ _ => simp at h1b2
  · let T : RawGateGen := .toffoli (.const (d + 1)) (.const (2 * d + 2)) (.const (2 * d + 3))
    unfold toffoliGadget at h2
    rcases split_append_cases h2 with ⟨post1, h2a⟩ | ⟨pre3, rfl, h2b⟩
    · rcases split_append_cases h2a with ⟨post2, h2a1⟩ | ⟨pre4, rfl, h2a2⟩
      · cases pre2 with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at h2a1
          obtain ⟨rfl, _⟩ := h2a1
          apply cancelFromStack_eq_none_of_not_mem
          intro hmem
          simp only [List.append_nil, List.mem_reverse, List.mem_append, List.mem_singleton, hGadget] at hmem
          rcases hmem with h | ((h | h) | h)
          · cases h
          · cases h
          · rcases mem_coreChain_wires 0 d _ h with ⟨_, _, heq⟩ | ⟨_, _, heq⟩ <;> cases heq
          · cases h
        | cons _ _ => simp at h2a1
      · have hacc_cnot : ∀ j < d,
            RawGateGen.cnot (.const (d + 1 + j)) (.const (d + 1 + j + 1)) ∉
              (T :: ([RawGateGen.cnot (.loopPlus (2 * d + 4)) (.const 0)] ++ hGadget d).reverse) := by
          intro j _ hmem
          simp only [List.mem_cons, List.mem_reverse, List.mem_append, List.mem_nil_iff, or_false, hGadget] at hmem
          rcases hmem with h | (h | ((h | h) | h))
          · dsimp [T] at h; cases h
          · cases h
          · cases h
          · rcases mem_coreChain_wires 0 d _ h with ⟨j', hj', heq⟩ | ⟨_, _, heq⟩
            · have := WireExpr.const.inj (RawGateGen.cnot.inj heq).1; omega
            · cases heq
          · cases h
        have hacc_x : ∀ j ≤ d,
            RawGateGen.x (.const (d + 1 + j)) ∉
              (T :: ([RawGateGen.cnot (.loopPlus (2 * d + 4)) (.const 0)] ++ hGadget d).reverse) := by
          intro j _ hmem
          simp only [List.mem_cons, List.mem_reverse, List.mem_append, List.mem_nil_iff, or_false, hGadget] at hmem
          rcases hmem with h | (h | ((h | h) | h))
          · dsimp [T] at h; cases h
          · cases h
          · cases h
          · rcases mem_coreChain_wires 0 d _ h with ⟨_, _, heq⟩ | ⟨j', hj', heq⟩
            · cases heq
            · have := WireExpr.const.inj (RawGateGen.x.inj heq); omega
          · cases h
        have h := coreChain_noCancel (d + 1) d hd
          (T :: ([RawGateGen.cnot (.loopPlus (2 * d + 4)) (.const 0)] ++ hGadget d).reverse)
          hacc_cnot hacc_x pre4 g post1 h2a2
        simpa [List.reverse_append, List.append_assoc] using h
    · cases pre3 with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at h2b
        obtain ⟨rfl, _⟩ := h2b
        obtain ⟨tail, htail, hall⟩ := xSweep_cons (d + 1) d
        have hnc : gatesCommute T (.x (.const (d + 1))) = false := by
          simp [T, gatesCommute, wireExprNeq]
          omega
        have hb : T ≠ .x (.const (d + 1)) := by intro h; dsimp [T] at h; cases h
        have hnot : T ∉ tail.reverse := by
          simp only [List.mem_reverse]
          intro hmem
          obtain ⟨_, _, _, heq⟩ := hall _ hmem
          dsimp [T] at heq; cases heq
        have hrev :
            ([RawGateGen.cnot (.loopPlus (2 * d + 4)) (.const 0)] ++ hGadget d ++
              ([T] ++ coreChain (d + 1) d ++ [])).reverse =
            tail.reverse ++ RawGateGen.x (.const (d + 1)) ::
              ((revCNOT (d + 1) d).reverse ++ [RawGateGen.x (.const (d + 1))] ++ (fwdCNOT (d + 1) d).reverse ++
                [T] ++ ([RawGateGen.cnot (.loopPlus (2 * d + 4)) (.const 0)] ++ hGadget d).reverse) := by
          simp [coreChain, htail, List.reverse_append, List.append_assoc]
        rw [hrev]
        exact cancelFromStack_eq_none_of_blocked _ _ hb hnc tail.reverse _ hnot
      | cons _ _ => simp at h2b

theorem commCancel_escapeBody (d : Nat) (hd : 1 ≤ d) :
    commCancel (escapeBody d) = escapeBody d := by
  unfold commCancel
  have h := commCancelStep_eq_of_forall_none (escapeBody d) [] (fun pre g post hs => by
    simpa using escapeBody_noCancel d hd pre g post hs)
  simpa using h

theorem cancelPairs_escapeBody (d : Nat) (hd : 1 ≤ d) :
    cancelPairs (escapeBody d) = escapeBody d := by
  unfold cancelPairs
  have h := cancelPairsStep_eq_of_forall_none (escapeBody d) [] (fun pre g post hs => by
    simpa using escapeBody_noCancel d hd pre g post hs)
  simpa using h

theorem commNormalizeGenFam_escapeFam (d : Nat) (hd : 1 ≤ d) :
    commNormalizeGenFam (escapeFam d) = escapeFam d := by
  simp [commNormalizeGenFam, commNormalizeGenBlock, escapeFam, commCancel_escapeBody d hd]

theorem normalizeGenFam_escapeFam (d : Nat) (hd : 1 ≤ d) :
    normalizeGenFam (escapeFam d) = escapeFam d := by
  simp [normalizeGenFam, normalizeGenBlock, escapeFam, cancelPairs_escapeBody d hd]

theorem commUnionCDPS_rejects_escapeFam (d : Nat) (hd : 1 ≤ d) :
    commUnionCDPS.decide (escapeFam d) = false := by
  simp [commUnionCDPS, normUnionCDPS, CDPS.union, commNormCDPS, normMaxCDPS,
    commNormalizeGenFam_escapeFam d hd, normalizeGenFam_escapeFam d hd,
    maxCDPS_rejects_escapeFam d]


/-! ## 3b. Invariance of `escapeFam d` under `peephole k w` for all `k w` (`d ≥ max 1 k`) -/

private theorem findIdentityPrefix_eq_none_of_forall_false {w : Nat} {gs : List RawGateGen} :
    ∀ n : Nat, (∀ L, 1 ≤ L → L ≤ n → isIdentityWindow w (gs.take L) = false) →
      findIdentityPrefix w gs n = none
  | 0, _ => rfl
  | n + 1, h => by
    simp only [findIdentityPrefix]
    have htop := h (n + 1) (Nat.succ_pos n) (Nat.le_refl _)
    simp only [htop, Bool.false_eq_true, ↓reduceIte]
    exact findIdentityPrefix_eq_none_of_forall_false n (fun L h1 h2 => h L h1 (Nat.le_succ_of_le h2))

private theorem peepholeAux_eq_of_no_id_subwindow (k w : Nat) :
    ∀ (fuel : Nat) (gs : List RawGateGen),
      (∀ pre win post, gs = pre ++ win ++ post → 1 ≤ win.length → win.length ≤ k →
        isIdentityWindow w win = false) →
      peepholeAux k w fuel gs = gs
  | 0, _, _ => rfl
  | _ + 1, [], _ => rfl
  | fuel + 1, g :: gs, h => by
    have hnone : findIdentityPrefix w (g :: gs) (min k (g :: gs).length) = none := by
      apply findIdentityPrefix_eq_none_of_forall_false
      intro L h1 h2
      have hlen : ((g :: gs).take L).length = L := List.length_take_of_le (Nat.le_trans h2 (Nat.min_le_right _ _))
      have hLk : L ≤ k := Nat.le_trans h2 (Nat.min_le_left _ _)
      exact h [] ((g :: gs).take L) ((g :: gs).drop L)
        (by simp [List.take_append_drop]) (by omega) (by omega)
    show (match findIdentityPrefix w (g :: gs) (min k (g :: gs).length) with
      | some L => peepholeAux k w fuel ((g :: gs).drop L)
      | none => g :: peepholeAux k w fuel gs) = g :: gs
    rw [hnone]
    dsimp only
    congr 1
    exact peepholeAux_eq_of_no_id_subwindow k w fuel gs (fun pre win post hsplit h1 h2 =>
      h (g :: pre) win post (by simp [hsplit]) h1 h2)

private theorem peephole_eq_of_no_id_subwindow (k w : Nat) (gs : List RawGateGen)
    (h : ∀ pre win post, gs = pre ++ win ++ post → 1 ≤ win.length → win.length ≤ k →
      isIdentityWindow w win = false) :
    peephole k w gs = gs :=
  peepholeAux_eq_of_no_id_subwindow k w gs.length gs h

/-! ### Three contrapositive criteria for `isIdentityWindow w win = false` -/

private theorem windowConstWires?_eq_none_of_mem {win : List RawGateGen} {g : RawGateGen}
    (hg : g ∈ win) (hnone : gateConstWires? g = none) :
    windowConstWires? win = none := by
  induction win with
  | nil => simp at hg
  | cons a rest ih =>
    simp only [List.mem_cons] at hg
    simp only [windowConstWires?]
    rcases hg with rfl | hg
    · simp [hnone]
    · cases gateConstWires? a with
      | none => rfl
      | some _ => simp [ih hg]

private theorem isIdentityWindow_false_of_nonconst (w : Nat) {win : List RawGateGen} {g : RawGateGen}
    (hg : g ∈ win) (hnone : gateConstWires? g = none) :
    isIdentityWindow w win = false := by
  simp [isIdentityWindow, windowConstWires?_eq_none_of_mem hg hnone]

private def rawHCount : List RawGateGen → Nat
  | [] => 0
  | .h _ :: gs => rawHCount gs + 1
  | _ :: gs => rawHCount gs

private theorem rawHCount_append (a b : List RawGateGen) :
    rawHCount (a ++ b) = rawHCount a + rawHCount b := by
  induction a with
  | nil => simp [rawHCount]
  | cons g rest ih => cases g <;> simp [rawHCount, ih] <;> omega

private theorem rawHCount_eq_zero_of_forall {gs : List RawGateGen}
    (h : ∀ g ∈ gs, ∀ e, g ≠ .h e) : rawHCount gs = 0 := by
  induction gs with
  | nil => rfl
  | cons g rest ih =>
    cases g with
    | h e => exact False.elim (h _ (by simp) e rfl)
    | x _ => exact ih (fun g' hg' => h g' (by simp [hg']))
    | cnot _ _ => exact ih (fun g' hg' => h g' (by simp [hg']))
    | toffoli _ _ _ => exact ih (fun g' hg' => h g' (by simp [hg']))

private theorem hCount_append_lad {m : Nat} (a b : List (QGate m)) :
    hCount (a ++ b) = hCount a + hCount b := by
  induction a with
  | nil => simp [hCount]
  | cons g rest ih => cases g <;> simp [hCount, ih] <;> omega

private theorem evalQGates_cons_lad {m : Nat} (g : QGate m) (rest : List (QGate m)) (st : QState m) :
    evalQGates (g :: rest) st = evalQGates rest (applyQGate g st) := rfl

private theorem applyQGate_hadamards {m : Nat} (g : QGate m) (st : QState m) :
    (applyQGate g st).hadamards = st.hadamards + (match g with | .h _ => 1 | _ => 0) := by
  cases g <;> simp [applyQGate]

private theorem evalQGates_hadamards_eq {m : Nat} (gs : List (QGate m)) (st : QState m) :
    (evalQGates gs st).hadamards = st.hadamards + hCount gs := by
  induction gs generalizing st with
  | nil => simp [evalQGates, hCount]
  | cons g rest ih =>
    rw [evalQGates_cons_lad, ih (applyQGate g st), applyQGate_hadamards]
    cases g <;> simp [hCount] <;> omega

private theorem emit_hCount_eq {m : Nat} (i : Nat) (g : RawGateGen)
    (hH : ∀ a, g = .h (.const a) → a < m)
    (hHconst : ∀ e, g = .h e → ∃ a, e = .const a) :
    hCount (g.emit (m := m) i) = rawHCount [g] := by
  cases g with
  | x e => simp only [RawGateGen.emit, rawHCount]; split <;> rfl
  | cnot c t =>
    simp only [RawGateGen.emit, rawHCount]
    cases finWire m (c.eval m i) <;> cases finWire m (t.eval m i) <;> try rfl
    dsimp only; split <;> rfl
  | toffoli c1 c2 t =>
    simp only [RawGateGen.emit, rawHCount]
    cases finWire m (c1.eval m i) <;> cases finWire m (c2.eval m i) <;> cases finWire m (t.eval m i) <;> try rfl
    dsimp only; split <;> rfl
  | h e =>
    obtain ⟨a, rfl⟩ := hHconst e rfl
    have ha : a < m := hH a rfl
    simp [RawGateGen.emit, WireExpr.eval, finWire, ha, hCount, rawHCount]

private theorem flatMap_emit_hCount_eq {m : Nat} (i : Nat) (win : List RawGateGen)
    (hH : ∀ g ∈ win, ∀ e, g = .h e → ∃ a < m, e = .const a) :
    hCount (win.flatMap (RawGateGen.emit (m := m) i)) = rawHCount win := by
  induction win with
  | nil => rfl
  | cons g rest ih =>
    simp only [List.flatMap_cons, hCount_append_lad]
    have hg : hCount (g.emit (m := m) i) = rawHCount [g] := by
      apply emit_hCount_eq i g
      · intro a heq
        obtain ⟨a', ha', hc⟩ := hH g (by simp) (.const a) heq
        have := WireExpr.const.inj hc; omega
      · intro e heq
        obtain ⟨a', _, hc⟩ := hH g (by simp) e heq
        exact ⟨a', hc⟩
    rw [hg, ih (fun g' hg' => hH g' (by simp [hg']))]
    cases g <;> simp [rawHCount] <;> omega

private def allZerosBits : (m : Nat) → Bits m
  | 0 => .nil
  | m + 1 => .cons false (allZerosBits m)

private theorem allZerosBits_get {m : Nat} (j : Fin m) : (allZerosBits m).get j = false := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    cases j using Fin.cases with
    | zero => rfl
    | succ j => exact ih j

private theorem isIdentityWindow_false_of_rawHCount_one (w m : Nat)
    {win : List RawGateGen}
    (h1 : rawHCount win = 1)
    (hH : ∀ g ∈ win, ∀ e, g = .h e → ∃ a < m, e = .const a) :
    isIdentityWindow w win = false := by
  cases hid : isIdentityWindow w win with
  | false => rfl
  | true =>
    obtain ⟨s, hs⟩ := isIdentityWindow_sound hid m 0
    have hst := congrArg QState.hadamards (hs (basisState (allZerosBits m)))
    rw [evalQGates_hadamards_eq, flatMap_emit_hCount_eq 0 win hH, h1] at hst
    simp only [scalePow2, basisState] at hst
    omega

private theorem isIdentityWindow_false_of_basis_flip (w m : Nat) {win : List RawGateGen}
    {bs bs' : Bits m} {j : Fin m}
    (heval : evalQGates (win.flatMap (RawGateGen.emit (m := m) 0)) (basisState bs) = basisState bs')
    (hdiff : bs'.get j ≠ bs.get j) :
    isIdentityWindow w win = false := by
  cases hid : isIdentityWindow w win with
  | false => rfl
  | true =>
    obtain ⟨s, hs⟩ := isIdentityWindow_sound hid m 0
    have hst := hs (basisState bs)
    rw [heval] at hst
    have hne : bs' ≠ bs := fun h => hdiff (congrArg (fun b => b.get j) h)
    have hamp := congrFun (congrArg QState.amp hst) bs'
    simp [basisState, scalePow2, hne] at hamp

/-! ### Classical basis-state action helpers -/

private theorem applyQGate_x_basis_lad {m : Nat} (t : Fin m) (bs : Bits m) :
    applyQGate (.x t) (basisState bs) = basisState (bs.flip t) := by
  simp only [applyQGate, basisState, QState.mk.injEq, and_true]
  funext s
  by_cases h : s.flip t = bs
  · subst h; simp [bits_flip_flip]
  · have h2 : s ≠ bs.flip t := fun heq => h (by rw [heq, bits_flip_flip])
    simp [h, h2]

private theorem applyQGate_toffoli_basis_lad {m : Nat} (c1 c2 t : Fin m) (h1 : c1 ≠ t) (h2 : c2 ≠ t)
    (bs : Bits m) :
    applyQGate (.toffoli c1 c2 t h1 h2) (basisState bs) =
      basisState (if bs.get c1 && bs.get c2 then bs.flip t else bs) := by
  simp only [applyQGate, basisState, QState.mk.injEq, and_true]
  funext s
  by_cases hsc : (s.get c1 && s.get c2) = true
  · simp only [hsc, ↓reduceIte]
    by_cases hfl : s.flip t = bs
    · subst hfl
      have hbc1 : (s.flip t).get c1 = s.get c1 := by unfold Bits.flip; rw [Bits.get_set_ne s h1.symm]
      have hbc2 : (s.flip t).get c2 = s.get c2 := by unfold Bits.flip; rw [Bits.get_set_ne s h2.symm]
      rw [hbc1, hbc2, hsc]
      simp [bits_flip_flip]
    · by_cases hbc : (bs.get c1 && bs.get c2) = true
      · simp only [hbc, ↓reduceIte]
        have hne : s ≠ bs.flip t := fun heq => hfl (by rw [heq, bits_flip_flip])
        simp [hfl, hne]
      · simp only [hbc, Bool.false_eq_true, ↓reduceIte]
        have hne : s ≠ bs := fun heq => by subst heq; exact hbc hsc
        simp [hfl, hne]
  · simp only [hsc, Bool.false_eq_true, ↓reduceIte]
    by_cases heq : s = bs
    · subst heq; simp [hsc]
    · by_cases hbc : (bs.get c1 && bs.get c2) = true
      · simp only [hbc, ↓reduceIte]
        have hne : s ≠ bs.flip t := by
          intro hsf
          have h1' : s.get c1 = (bs.flip t).get c1 := congrArg (fun b => b.get c1) hsf
          have h2' : s.get c2 = (bs.flip t).get c2 := congrArg (fun b => b.get c2) hsf
          unfold Bits.flip at h1' h2'
          rw [Bits.get_set_ne bs h1.symm] at h1'
          rw [Bits.get_set_ne bs h2.symm] at h2'
          rw [h1', h2'] at hsc
          exact hsc hbc
        simp [heq, hne]
      · simp [hbc, heq]

private def classicalGateStep {m : Nat} (g : RawGateGen) (bs : Bits m) : Bits m :=
  match g with
  | .x (.const t) => if h : t < m then bs.flip ⟨t, h⟩ else bs
  | .cnot (.const c) (.const t) =>
    if h : c < m ∧ t < m ∧ c ≠ t then
      if bs.get ⟨c, h.1⟩ then bs.flip ⟨t, h.2.1⟩ else bs
    else bs
  | .toffoli (.const c1) (.const c2) (.const t) =>
    if h : c1 < m ∧ c2 < m ∧ t < m ∧ c1 ≠ t ∧ c2 ≠ t then
      if bs.get ⟨c1, h.1⟩ && bs.get ⟨c2, h.2.1⟩ then bs.flip ⟨t, h.2.2.1⟩ else bs
    else bs
  | _ => bs

private def classicalRun {m : Nat} (gs : List RawGateGen) (bs : Bits m) : Bits m :=
  gs.foldl (fun acc g => classicalGateStep g acc) bs

private theorem classicalRun_cons {m : Nat} (g : RawGateGen) (rest : List RawGateGen) (bs : Bits m) :
    classicalRun (g :: rest) bs = classicalRun rest (classicalGateStep g bs) := rfl

private theorem classicalRun_append {m : Nat} (a b : List RawGateGen) (bs : Bits m) :
    classicalRun (a ++ b) bs = classicalRun b (classicalRun a bs) := by
  simp [classicalRun, List.foldl_append]

private def isConstClassical : RawGateGen → Prop
  | .x (.const _) => True
  | .cnot (.const _) (.const _) => True
  | .toffoli (.const _) (.const _) (.const _) => True
  | _ => False

private theorem emit_classicalGateStep {m : Nat} (g : RawGateGen) (hg : isConstClassical g) (bs : Bits m) :
    evalQGates (g.emit (m := m) 0) (basisState bs) = basisState (classicalGateStep g bs) := by
  cases g with
  | h _ => exact False.elim hg
  | x e =>
    cases e with
    | const t =>
      simp only [RawGateGen.emit, WireExpr.eval, classicalGateStep]
      by_cases ht : t < m
      · simp only [finWire, ht, ↓reduceDIte, evalQGates, List.foldl_cons, List.foldl_nil]
        exact applyQGate_x_basis_lad ⟨t, ht⟩ bs
      · simp [finWire, ht, evalQGates]
    | _ => exact False.elim hg
  | cnot ec et =>
    cases ec with
    | const c =>
      cases et with
      | const t =>
        simp only [RawGateGen.emit, WireExpr.eval, classicalGateStep]
        by_cases hc : c < m
        · by_cases ht : t < m
          · by_cases hne : c ≠ t
            · have hcond : c < m ∧ t < m ∧ c ≠ t := ⟨hc, ht, hne⟩
              have hne' : (⟨c, hc⟩ : Fin m) ≠ ⟨t, ht⟩ := fun h => hne (congrArg Fin.val h)
              rw [dite_eq_left hcond]
              simp only [finWire, hc, ht, ↓reduceDIte]
              rw [dite_eq_left hne']
              exact applyQGate_cnot_basis_lad ⟨c, hc⟩ ⟨t, ht⟩ hne' bs
            · have hct : c = t := Classical.byContradiction hne
              subst hct
              have hcond : ¬ (c < m ∧ c < m ∧ c ≠ c) := fun h => h.2.2 rfl
              rw [dite_eq_right (fun h => absurd h hcond)]
              simp [finWire, hc, evalQGates]
          · have hcond : ¬ (c < m ∧ t < m ∧ c ≠ t) := fun h => ht h.2.1
            rw [dite_eq_right (fun h => absurd h hcond)]
            simp [finWire, hc, ht, evalQGates]
        · have hcond : ¬ (c < m ∧ t < m ∧ c ≠ t) := fun h => hc h.1
          rw [dite_eq_right (fun h => absurd h hcond)]
          simp [finWire, hc, evalQGates]
      | _ => exact False.elim hg
    | _ => exact False.elim hg
  | toffoli ec1 ec2 et =>
    cases ec1 with
    | const c1 =>
      cases ec2 with
      | const c2 =>
        cases et with
        | const t =>
          simp only [RawGateGen.emit, WireExpr.eval, classicalGateStep]
          by_cases h1 : c1 < m
          · by_cases h2 : c2 < m
            · by_cases ht : t < m
              · by_cases hne : c1 ≠ t ∧ c2 ≠ t
                · have hcond : c1 < m ∧ c2 < m ∧ t < m ∧ c1 ≠ t ∧ c2 ≠ t := ⟨h1, h2, ht, hne.1, hne.2⟩
                  have hne1 : (⟨c1, h1⟩ : Fin m) ≠ ⟨t, ht⟩ := fun h => hne.1 (congrArg Fin.val h)
                  have hne2 : (⟨c2, h2⟩ : Fin m) ≠ ⟨t, ht⟩ := fun h => hne.2 (congrArg Fin.val h)
                  have hne' : (⟨c1, h1⟩ : Fin m) ≠ ⟨t, ht⟩ ∧ (⟨c2, h2⟩ : Fin m) ≠ ⟨t, ht⟩ := ⟨hne1, hne2⟩
                  rw [dite_eq_left hcond]
                  simp only [finWire, h1, h2, ht, ↓reduceDIte]
                  rw [dite_eq_left hne']
                  exact applyQGate_toffoli_basis_lad ⟨c1, h1⟩ ⟨c2, h2⟩ ⟨t, ht⟩ hne1 hne2 bs
                · have hcond : ¬ (c1 < m ∧ c2 < m ∧ t < m ∧ c1 ≠ t ∧ c2 ≠ t) := fun h => hne ⟨h.2.2.2.1, h.2.2.2.2⟩
                  have hne' : ¬ ((⟨c1, h1⟩ : Fin m) ≠ ⟨t, ht⟩ ∧ (⟨c2, h2⟩ : Fin m) ≠ ⟨t, ht⟩) :=
                    fun ⟨a, b⟩ => hne ⟨fun h => a (Fin.ext h), fun h => b (Fin.ext h)⟩
                  rw [dite_eq_right (fun h => absurd h hcond)]
                  simp only [finWire, h1, h2, ht, ↓reduceDIte]
                  rw [dite_eq_right (fun h => absurd h hne')]
                  rfl
              · have hcond : ¬ (c1 < m ∧ c2 < m ∧ t < m ∧ c1 ≠ t ∧ c2 ≠ t) := fun h => ht h.2.2.1
                rw [dite_eq_right (fun h => absurd h hcond)]
                simp [finWire, h1, h2, ht, evalQGates]
            · have hcond : ¬ (c1 < m ∧ c2 < m ∧ t < m ∧ c1 ≠ t ∧ c2 ≠ t) := fun h => h2 h.2.1
              rw [dite_eq_right (fun h => absurd h hcond)]
              simp [finWire, h1, h2, evalQGates]
          · have hcond : ¬ (c1 < m ∧ c2 < m ∧ t < m ∧ c1 ≠ t ∧ c2 ≠ t) := fun h => h1 h.1
            rw [dite_eq_right (fun h => absurd h hcond)]
            simp [finWire, h1, evalQGates]
        | _ => exact False.elim hg
      | _ => exact False.elim hg
    | _ => exact False.elim hg

private theorem evalQGates_classicalRun {m : Nat} (win : List RawGateGen)
    (hwin : ∀ g ∈ win, isConstClassical g) (bs : Bits m) :
    evalQGates (win.flatMap (RawGateGen.emit (m := m) 0)) (basisState bs) =
      basisState (classicalRun win bs) := by
  induction win generalizing bs with
  | nil => rfl
  | cons g rest ih =>
    simp only [List.flatMap_cons, evalQGates_append_lad, classicalRun_cons]
    rw [emit_classicalGateStep g (hwin g (by simp)) bs]
    exact ih (fun g' hg' => hwin g' (by simp [hg'])) (classicalGateStep g bs)

private def gateTarget : RawGateGen → Option Nat
  | .x (.const t) => some t
  | .cnot _ (.const t) => some t
  | .toffoli _ _ (.const t) => some t
  | _ => none

private theorem classicalGateStep_get_ne {m : Nat} (g : RawGateGen) (bs : Bits m) (j : Fin m)
    (hne : gateTarget g ≠ some j.val) :
    (classicalGateStep g bs).get j = bs.get j := by
  cases g with
  | h _ => rfl
  | x e =>
    cases e with
    | const t =>
      simp only [classicalGateStep]
      by_cases ht : t < m
      · rw [dite_eq_left ht]
        have hjt : (⟨t, ht⟩ : Fin m) ≠ j := fun h => hne (by simp [gateTarget, ← h])
        unfold Bits.flip; rw [Bits.get_set_ne bs hjt]
      · simp [ht]
    | _ => rfl
  | cnot ec et =>
    cases ec <;> cases et <;> try rfl
    rename_i c t
    simp only [classicalGateStep]
    by_cases hcond : c < m ∧ t < m ∧ c ≠ t
    · rw [dite_eq_left hcond]
      by_cases hget : bs.get ⟨c, hcond.1⟩ = true
      · simp only [hget, ↓reduceIte]
        have hjt : (⟨t, hcond.2.1⟩ : Fin m) ≠ j := fun h => hne (by simp [gateTarget, ← h])
        unfold Bits.flip; rw [Bits.get_set_ne bs hjt]
      · simp [hget]
    · simp [hcond]
  | toffoli ec1 ec2 et =>
    cases ec1 <;> cases ec2 <;> cases et <;> try rfl
    rename_i c1 c2 t
    simp only [classicalGateStep]
    by_cases hcond : c1 < m ∧ c2 < m ∧ t < m ∧ c1 ≠ t ∧ c2 ≠ t
    · rw [dite_eq_left hcond]
      by_cases hget : (bs.get ⟨c1, hcond.1⟩ && bs.get ⟨c2, hcond.2.1⟩) = true
      · simp only [hget, ↓reduceIte]
        have hjt : (⟨t, hcond.2.2.1⟩ : Fin m) ≠ j := fun h => hne (by simp [gateTarget, ← h])
        unfold Bits.flip; rw [Bits.get_set_ne bs hjt]
      · simp [hget]
    · simp [hcond]

private theorem classicalRun_get_ne {m : Nat} (gs : List RawGateGen) (bs : Bits m) (j : Fin m)
    (hne : ∀ g ∈ gs, gateTarget g ≠ some j.val) :
    (classicalRun gs bs).get j = bs.get j := by
  induction gs generalizing bs with
  | nil => rfl
  | cons g rest ih =>
    rw [classicalRun_cons, ih (classicalGateStep g bs) (fun g' hg' => hne g' (by simp [hg']))]
    exact classicalGateStep_get_ne g bs j (hne g (by simp))

private theorem classicalRun_cnot_allZeros {m : Nat} (gs : List RawGateGen)
    (hcnot : ∀ g ∈ gs, ∃ c t, g = .cnot (.const c) (.const t)) :
    classicalRun gs (allZerosBits m) = allZerosBits m := by
  induction gs with
  | nil => rfl
  | cons g rest ih =>
    obtain ⟨c, t, rfl⟩ := hcnot g (by simp)
    rw [classicalRun_cons]
    have hstep : classicalGateStep (.cnot (.const c) (.const t)) (allZerosBits m) = allZerosBits m := by
      simp only [classicalGateStep]
      split
      · simp [allZerosBits_get]
      · rfl
    rw [hstep]
    exact ih (fun g' hg' => hcnot g' (by simp [hg']))

/-! ### Subwindow decomposition and non-identity of subwindows of `coreChain`, `toffoliGadget`, `escapeBody` -/

private theorem length_fwdCNOT (base : Nat) : ∀ d, (fwdCNOT base d).length = d
  | 0 => rfl
  | d + 1 => by simp [fwdCNOT, length_fwdCNOT base d]

private theorem length_revCNOT (base : Nat) : ∀ d, (revCNOT base d).length = d
  | 0 => rfl
  | d + 1 => by simp [revCNOT, length_revCNOT base d]

private theorem length_xSweep (base : Nat) : ∀ d, (xSweep base d).length = d + 1
  | 0 => rfl
  | d + 1 => by simp [xSweep, length_xSweep base d]

private theorem length_coreChain (base d : Nat) : (coreChain base d).length = 3 * d + 2 := by
  simp only [coreChain, List.length_append, List.length_singleton,
    length_fwdCNOT, length_revCNOT, length_xSweep]
  omega

private theorem subwindow_singleton {α : Type} {x : α} {pre win post : List α}
    (h : [x] = pre ++ win ++ post) (hne : win ≠ []) : win = [x] := by
  have hlen : 1 = pre.length + (win.length + post.length) := by
    have := congrArg List.length h
    simpa [List.length_append, Nat.add_assoc] using this
  have hwpos : 1 ≤ win.length := List.length_pos_iff.2 hne
  have hp0 : pre = [] := List.eq_nil_of_length_eq_zero (by omega)
  have hq0 : post = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst hp0; subst hq0
  simpa using h.symm

private theorem suffix_singleton {α : Type} {x : α} {pre s : List α}
    (h : [x] = pre ++ s) (hne : s ≠ []) : s = [x] :=
  subwindow_singleton (post := []) (by simpa using h) hne

private theorem prefix_singleton {α : Type} {x : α} {p post : List α}
    (h : [x] = p ++ post) (hne : p ≠ []) : p = [x] :=
  subwindow_singleton (pre := []) (by simpa using h) hne

private theorem subwindow_append_cases {α : Type} {a b pre win post : List α}
    (h : a ++ b = pre ++ win ++ post) (_hne : win ≠ []) :
    (∃ pre1 post1, a = pre1 ++ win ++ post1) ∨
    (∃ pre2 post2, b = pre2 ++ win ++ post2) ∨
    (∃ s1 p2, s1 ≠ [] ∧ p2 ≠ [] ∧ win = s1 ++ p2 ∧
      (∃ pre1, a = pre1 ++ s1) ∧ (∃ post2, b = p2 ++ post2)) := by
  rw [List.append_assoc] at h
  rcases List.append_eq_append_iff.1 h with ⟨pre2, hpre, hb⟩ | ⟨s, ha, hsb⟩
  · exact Or.inr (Or.inl ⟨pre2, post, by simpa [List.append_assoc] using hb⟩)
  · rcases List.append_eq_append_iff.1 hsb with ⟨post1, hs, _⟩ | ⟨p2, hwin, hb⟩
    · exact Or.inl ⟨pre, post1, by rw [ha, hs, List.append_assoc]⟩
    · by_cases hs0 : s = []
      · subst hs0
        simp only [List.nil_append] at hwin
        subst hwin
        exact Or.inr (Or.inl ⟨[], post, by simpa using hb⟩)
      · by_cases hp0 : p2 = []
        · subst hp0
          simp only [List.append_nil] at hwin
          subst hwin
          exact Or.inl ⟨pre, [], by simpa using ha⟩
        · exact Or.inr (Or.inr ⟨s, p2, hs0, hp0, hwin, ⟨pre, ha⟩, ⟨post, hb⟩⟩)

private theorem fwdCNOT_subwindow_head (base : Nat) :
    ∀ (d : Nat) (pre post : List RawGateGen) (g : RawGateGen) (rest : List RawGateGen),
      fwdCNOT base d = pre ++ (g :: rest) ++ post →
      ∃ j < d, g = .cnot (.const (base + j)) (.const (base + j + 1)) ∧
        ∀ g' ∈ rest, ∃ j' < j, g' = .cnot (.const (base + j')) (.const (base + j' + 1))
  | 0, pre, _, _, _, h => by cases pre <;> simp [fwdCNOT] at h
  | d + 1, pre, post, g, rest, h => by
    cases pre with
    | nil =>
      simp only [fwdCNOT, List.nil_append, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, htail⟩ := h
      refine ⟨d, Nat.lt_succ_self d, rfl, ?_⟩
      intro g' hg'
      have hmem : g' ∈ fwdCNOT base d := by rw [htail]; simp [hg']
      exact (mem_fwdCNOT_iff base d g').1 hmem
    | cons a pre' =>
      simp only [fwdCNOT, List.cons_append, List.cons.injEq] at h
      obtain ⟨_, htail⟩ := h
      obtain ⟨j, hj, hg, hall⟩ := fwdCNOT_subwindow_head base d pre' post g rest htail
      exact ⟨j, Nat.lt_succ_of_lt hj, hg, hall⟩

private theorem revCNOT_subwindow_head (base : Nat) :
    ∀ (d : Nat) (pre post : List RawGateGen) (g : RawGateGen) (rest : List RawGateGen),
      revCNOT base d = pre ++ (g :: rest) ++ post →
      ∃ j < d, g = .cnot (.const (base + j)) (.const (base + j + 1)) ∧
        ∀ g' ∈ rest, ∃ j', j < j' ∧ j' < d ∧ g' = .cnot (.const (base + j')) (.const (base + j' + 1))
  | 0, pre, _, _, _, h => by cases pre <;> simp [revCNOT] at h
  | d + 1, pre, post, g, rest, h => by
    simp only [revCNOT] at h
    rcases subwindow_append_cases h (by simp) with
      ⟨pre1, post1, ha⟩ | ⟨pre2, post2, hb⟩ | ⟨s1, p2, hs1, hp2, hwin, ⟨pre1, ha⟩, ⟨post2, hb⟩⟩
    · obtain ⟨j, hj, hg, hall⟩ := revCNOT_subwindow_head base d pre1 post1 g rest ha
      exact ⟨j, Nat.lt_succ_of_lt hj, hg, fun g' hg' => by
        obtain ⟨j', hjj', hj'd, heq⟩ := hall g' hg'
        exact ⟨j', hjj', Nat.lt_succ_of_lt hj'd, heq⟩⟩
    · have hsing := subwindow_singleton hb (by simp)
      simp only [List.cons.injEq] at hsing
      obtain ⟨rfl, rfl⟩ := hsing
      exact ⟨d, Nat.lt_succ_self d, rfl, by simp⟩
    · cases s1 with
      | nil => exact False.elim (hs1 rfl)
      | cons s0 ss =>
        simp only [List.cons_append, List.cons.injEq] at hwin
        obtain ⟨rfl, rfl⟩ := hwin
        have hp2_eq := prefix_singleton hb hp2
        obtain ⟨j, hj, hg, hall⟩ := revCNOT_subwindow_head base d pre1 [] g ss (by simpa using ha)
        refine ⟨j, Nat.lt_succ_of_lt hj, hg, ?_⟩
        intro g' hg'
        rw [hp2_eq] at hg'
        simp only [List.mem_append, List.mem_singleton] at hg'
        rcases hg' with hg' | rfl
        · obtain ⟨j', hjj', hj'd, heq⟩ := hall g' hg'
          exact ⟨j', hjj', Nat.lt_succ_of_lt hj'd, heq⟩
        · exact ⟨d, hj, Nat.lt_succ_self d, rfl⟩

private theorem xSweep_subwindow_head (base : Nat) :
    ∀ (d : Nat) (pre post : List RawGateGen) (g : RawGateGen) (rest : List RawGateGen),
      xSweep base d = pre ++ (g :: rest) ++ post →
      ∃ j ≤ d, g = .x (.const (base + j)) ∧
        ∀ g' ∈ rest, ∃ j', j < j' ∧ j' ≤ d ∧ g' = .x (.const (base + j'))
  | 0, pre, _, g, rest, h => by
    have hsing := subwindow_singleton (x := RawGateGen.x (.const base)) h (by simp)
    simp only [List.cons.injEq] at hsing
    obtain ⟨rfl, rfl⟩ := hsing
    exact ⟨0, Nat.le_refl 0, by simp, by simp⟩
  | d + 1, pre, post, g, rest, h => by
    simp only [xSweep] at h
    rcases subwindow_append_cases h (by simp) with
      ⟨pre1, post1, ha⟩ | ⟨pre2, post2, hb⟩ | ⟨s1, p2, hs1, hp2, hwin, ⟨pre1, ha⟩, ⟨post2, hb⟩⟩
    · obtain ⟨j, hj, hg, hall⟩ := xSweep_subwindow_head base d pre1 post1 g rest ha
      exact ⟨j, Nat.le_succ_of_le hj, hg, fun g' hg' => by
        obtain ⟨j', hjj', hj'd, heq⟩ := hall g' hg'
        exact ⟨j', hjj', Nat.le_succ_of_le hj'd, heq⟩⟩
    · have hsing := subwindow_singleton hb (by simp)
      simp only [List.cons.injEq] at hsing
      obtain ⟨rfl, rfl⟩ := hsing
      exact ⟨d + 1, Nat.le_refl _, by simp [Nat.add_assoc], by simp⟩
    · cases s1 with
      | nil => exact False.elim (hs1 rfl)
      | cons s0 ss =>
        simp only [List.cons_append, List.cons.injEq] at hwin
        obtain ⟨rfl, rfl⟩ := hwin
        have hp2_eq := prefix_singleton hb hp2
        obtain ⟨j, hj, hg, hall⟩ := xSweep_subwindow_head base d pre1 [] g ss (by simpa using ha)
        refine ⟨j, Nat.le_succ_of_le hj, hg, ?_⟩
        intro g' hg'
        rw [hp2_eq] at hg'
        simp only [List.mem_append, List.mem_singleton] at hg'
        rcases hg' with hg' | rfl
        · obtain ⟨j', hjj', hj'd, heq⟩ := hall g' hg'
          exact ⟨j', hjj', Nat.le_succ_of_le hj'd, heq⟩
        · exact ⟨d + 1, by omega, Nat.le_refl _, by simp [Nat.add_assoc]⟩

private theorem coreChain_all_constClassical (base d : Nat) :
    ∀ g ∈ coreChain base d, isConstClassical g := by
  intro g hg
  rcases mem_coreChain_wires base d g hg with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial

private theorem cnot_head_subwindow_nonid (w m base d : Nat) (hm : base + d < m)
    {win : List RawGateGen} {g : RawGateGen} {rest : List RawGateGen}
    (hwin : win = g :: rest)
    (hclass : ∀ g' ∈ win, isConstClassical g')
    {j : Nat} (hj : j < d)
    (hg : g = .cnot (.const (base + j)) (.const (base + j + 1)))
    (hrest : ∀ g' ∈ rest, gateTarget g' ≠ some (base + j + 1)) :
    isIdentityWindow w win = false := by
  have ha : base + j < m := by omega
  have hb : base + j + 1 < m := by omega
  let bs : Bits m := (allZerosBits m).flip ⟨base + j, ha⟩
  apply isIdentityWindow_false_of_basis_flip w m (bs := bs) (bs' := classicalRun win bs) (j := ⟨base + j + 1, hb⟩)
  · exact evalQGates_classicalRun win hclass bs
  · rw [hwin, classicalRun_cons, classicalRun_get_ne rest _ ⟨base + j + 1, hb⟩ hrest]
    have hcond : base + j < m ∧ base + j + 1 < m ∧ base + j ≠ base + j + 1 := ⟨ha, hb, by omega⟩
    have hbs_a : bs.get ⟨base + j, ha⟩ = true := by
      simp [bs, Bits.flip, Bits.get_set_same, allZerosBits_get]
    have hne_ab : (⟨base + j, ha⟩ : Fin m) ≠ ⟨base + j + 1, hb⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hbs_b : bs.get ⟨base + j + 1, hb⟩ = false := by
      simp [bs, Bits.flip, Bits.get_set_ne _ hne_ab, allZerosBits_get]
    rw [hg]
    simp only [classicalGateStep, hcond, hbs_a, ↓reduceIte]
    simp [Bits.flip, Bits.get_set_same, hbs_b]

private theorem coreChain_subwindow_nonid (w m base d : Nat) (hm : base + d < m)
    {pre win post : List RawGateGen}
    (hsplit : coreChain base d = pre ++ win ++ post)
    (h1 : 1 ≤ win.length) (h2 : win.length ≤ d) :
    isIdentityWindow w win = false := by
  have hne : win ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hclass : ∀ g ∈ win, isConstClassical g := fun g hg =>
    coreChain_all_constClassical base d g (by rw [hsplit]; simp [hg])
  have hcore : coreChain base d = (fwdCNOT base d ++ [.x (.const base)] ++ revCNOT base d) ++ xSweep base d := rfl
  rw [hcore] at hsplit
  rcases subwindow_append_cases hsplit hne with
    ⟨pre1, post1, hleft⟩ | ⟨pre2, post2, hright⟩ | ⟨s1, p2, hs1, hp2, hwin_eq, ⟨pre1, hleft⟩, ⟨post2, hright⟩⟩
  · rcases subwindow_append_cases hleft hne with
      ⟨pre1a, post1a, hfx⟩ | ⟨pre1b, post1b, hrev⟩ | ⟨sa, pb, hsa, hpb, hwin_eq, ⟨pre1a, hfx⟩, ⟨post1b, hrev⟩⟩
    · rcases subwindow_append_cases hfx hne with
        ⟨pre_f, post_f, hfwd⟩ | ⟨pre_x, post_x, hx⟩ | ⟨sf, px, hsf, hpx, hwin_eq, ⟨pre_f, hfwd⟩, ⟨post_x, hx⟩⟩
      · cases win with
        | nil => exact False.elim (hne rfl)
        | cons g rest =>
          obtain ⟨j, hj, hg, hall⟩ := fwdCNOT_subwindow_head base d pre_f post_f g rest hfwd
          exact cnot_head_subwindow_nonid w m base d hm rfl hclass hj hg (fun g' hg' => by
            obtain ⟨j', hj', rfl⟩ := hall g' hg'
            simp only [gateTarget, ne_eq, Option.some.injEq]; omega)
      · have hwin_x := subwindow_singleton hx hne
        have hbase : base < m := by omega
        apply isIdentityWindow_false_of_basis_flip w m (bs := allZerosBits m)
          (bs' := classicalRun win (allZerosBits m)) (j := ⟨base, hbase⟩)
        · exact evalQGates_classicalRun win hclass (allZerosBits m)
        · rw [hwin_x]
          simp [classicalRun, classicalGateStep, hbase, Bits.flip, Bits.get_set_same, allZerosBits_get]
      · have hpx_eq := prefix_singleton hx hpx
        have hsf_cnot : ∀ g ∈ sf, ∃ c t, g = .cnot (.const c) (.const t) := fun g hg => by
          have hm' : g ∈ fwdCNOT base d := by rw [hfwd]; simp [hg]
          obtain ⟨j, _, rfl⟩ := (mem_fwdCNOT_iff base d g).1 hm'
          exact ⟨_, _, rfl⟩
        have hbase : base < m := by omega
        apply isIdentityWindow_false_of_basis_flip w m (bs := allZerosBits m)
          (bs' := classicalRun win (allZerosBits m)) (j := ⟨base, hbase⟩)
        · exact evalQGates_classicalRun win hclass (allZerosBits m)
        · rw [hwin_eq, hpx_eq, classicalRun_append, classicalRun_cnot_allZeros sf hsf_cnot]
          simp [classicalRun, classicalGateStep, hbase, Bits.flip, Bits.get_set_same, allZerosBits_get]
    · cases win with
      | nil => exact False.elim (hne rfl)
      | cons g rest =>
        obtain ⟨j, hj, hg, hall⟩ := revCNOT_subwindow_head base d pre1b post1b g rest hrev
        exact cnot_head_subwindow_nonid w m base d hm rfl hclass hj hg (fun g' hg' => by
          obtain ⟨j', hjj', _, rfl⟩ := hall g' hg'
          simp only [gateTarget, ne_eq, Option.some.injEq]; omega)
    · have hsa_end : ∃ sf, sa = sf ++ [.x (.const base)] ∧
          (∀ g ∈ sf, ∃ c t, g = .cnot (.const c) (.const t)) := by
        rcases List.append_eq_append_iff.1 hfx with ⟨t, _, ht⟩ | ⟨t, hf, ht⟩
        · exact ⟨[], by simpa using suffix_singleton ht hsa, by simp⟩
        · refine ⟨t, ht, fun g hg => ?_⟩
          have hm' : g ∈ fwdCNOT base d := by rw [hf]; simp [hg]
          obtain ⟨j, _, rfl⟩ := (mem_fwdCNOT_iff base d g).1 hm'
          exact ⟨_, _, rfl⟩
      obtain ⟨sf, hsa_eq, hsf_cnot⟩ := hsa_end
      have hpb_ne : ∀ g ∈ pb, gateTarget g ≠ some base := fun g hg => by
        have hm' : g ∈ revCNOT base d := by rw [hrev]; simp [hg]
        obtain ⟨j, _, rfl⟩ := (mem_revCNOT_iff base d g).1 hm'
        simp only [gateTarget, ne_eq, Option.some.injEq]; omega
      have hbase : base < m := by omega
      apply isIdentityWindow_false_of_basis_flip w m (bs := allZerosBits m)
        (bs' := classicalRun win (allZerosBits m)) (j := ⟨base, hbase⟩)
      · exact evalQGates_classicalRun win hclass (allZerosBits m)
      · rw [hwin_eq, hsa_eq, List.append_assoc, classicalRun_append, classicalRun_cnot_allZeros sf hsf_cnot,
          classicalRun_append, classicalRun_get_ne pb _ ⟨base, hbase⟩ hpb_ne]
        simp [classicalRun, classicalGateStep, hbase, Bits.flip, Bits.get_set_same, allZerosBits_get]
  · cases win with
    | nil => exact False.elim (hne rfl)
    | cons g rest =>
      obtain ⟨j, hj, rfl, hall⟩ := xSweep_subwindow_head base d pre2 post2 g rest hright
      have hbj : base + j < m := by omega
      apply isIdentityWindow_false_of_basis_flip w m (bs := allZerosBits m)
        (bs' := classicalRun (.x (.const (base + j)) :: rest) (allZerosBits m)) (j := ⟨base + j, hbj⟩)
      · exact evalQGates_classicalRun _ hclass (allZerosBits m)
      · rw [classicalRun_cons, classicalRun_get_ne rest _ ⟨base + j, hbj⟩ (fun g' hg' => by
          obtain ⟨j', hjj', _, rfl⟩ := hall g' hg'
          simp only [gateTarget, ne_eq, Option.some.injEq]; omega)]
        simp [classicalGateStep, hbj, Bits.flip, Bits.get_set_same, allZerosBits_get]
  · have hs1_len : s1.length < (revCNOT base d).length := by
      have hlen_win : win.length = s1.length + p2.length := by rw [hwin_eq, List.length_append]
      have hp2_pos : 1 ≤ p2.length := List.length_pos_iff.2 hp2
      rw [length_revCNOT]
      omega
    have hs1_cnot : ∀ g ∈ s1, ∃ c t, g = .cnot (.const c) (.const t) := by
      rcases List.append_eq_append_iff.1 hleft with ⟨t, _, ht⟩ | ⟨t, _, ht⟩
      · intro g hg
        have hm' : g ∈ revCNOT base d := by rw [ht]; simp [hg]
        obtain ⟨j, _, rfl⟩ := (mem_revCNOT_iff base d g).1 hm'
        exact ⟨_, _, rfl⟩
      · have := congrArg List.length ht
        simp only [List.length_append] at this
        omega
    cases p2 with
    | nil => exact False.elim (hp2 rfl)
    | cons g rest =>
      obtain ⟨j, hj, rfl, hall⟩ := xSweep_subwindow_head base d [] post2 g rest (by simpa using hright)
      have hbj : base + j < m := by omega
      apply isIdentityWindow_false_of_basis_flip w m (bs := allZerosBits m)
        (bs' := classicalRun win (allZerosBits m)) (j := ⟨base + j, hbj⟩)
      · exact evalQGates_classicalRun win hclass (allZerosBits m)
      · rw [hwin_eq, classicalRun_append, classicalRun_cnot_allZeros s1 hs1_cnot,
          classicalRun_cons, classicalRun_get_ne rest _ ⟨base + j, hbj⟩ (fun g' hg' => by
            obtain ⟨j', hjj', _, rfl⟩ := hall g' hg'
            simp only [gateTarget, ne_eq, Option.some.injEq]; omega)]
        simp [classicalGateStep, hbj, Bits.flip, Bits.get_set_same, allZerosBits_get]

private theorem toffoliGadget_subwindow_nonid (w d : Nat)
    {pre win post : List RawGateGen}
    (hsplit : toffoliGadget d = pre ++ win ++ post)
    (h1 : 1 ≤ win.length) (h2 : win.length ≤ d) :
    isIdentityWindow w win = false := by
  let m : Nat := 2 * d + 4
  let T : RawGateGen := .toffoli (.const (d + 1)) (.const (2 * d + 2)) (.const (2 * d + 3))
  have hne : win ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hclass : ∀ g ∈ win, isConstClassical g := fun g hg => by
    have hm' : g ∈ toffoliGadget d := by rw [hsplit]; simp [hg]
    simp only [toffoliGadget, List.mem_append, List.mem_singleton] at hm'
    rcases hm' with (rfl | hc) | rfl
    · trivial
    · exact coreChain_all_constClassical (d + 1) d g hc
    · trivial
  have htof : toffoliGadget d = ([T] ++ coreChain (d + 1) d) ++ [T] := rfl
  rw [htof] at hsplit
  have h1m : d + 1 < m := by omega
  have h2m : 2 * d + 2 < m := by omega
  have h3m : 2 * d + 3 < m := by omega
  let bsT : Bits m := ((allZerosBits m).flip ⟨d + 1, h1m⟩).flip ⟨2 * d + 2, h2m⟩
  have hne12 : (⟨d + 1, h1m⟩ : Fin m) ≠ ⟨2 * d + 2, h2m⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hne13 : (⟨d + 1, h1m⟩ : Fin m) ≠ ⟨2 * d + 3, h3m⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hne23 : (⟨2 * d + 2, h2m⟩ : Fin m) ≠ ⟨2 * d + 3, h3m⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hbsT1 : bsT.get ⟨d + 1, h1m⟩ = true := by
    dsimp only [bsT]; unfold Bits.flip
    rw [Bits.get_set_ne _ hne12.symm, Bits.get_set_same, allZerosBits_get]; rfl
  have hbsT2 : bsT.get ⟨2 * d + 2, h2m⟩ = true := by
    dsimp only [bsT]; unfold Bits.flip
    rw [Bits.get_set_same, Bits.get_set_ne _ hne12, allZerosBits_get]; rfl
  have hbsT3 : bsT.get ⟨2 * d + 3, h3m⟩ = false := by
    dsimp only [bsT]; unfold Bits.flip
    rw [Bits.get_set_ne _ hne23, Bits.get_set_ne _ hne13, allZerosBits_get]
  have hcondT : d + 1 < m ∧ 2 * d + 2 < m ∧ 2 * d + 3 < m ∧ d + 1 ≠ 2 * d + 3 ∧ 2 * d + 2 ≠ 2 * d + 3 :=
    ⟨h1m, h2m, h3m, by omega, by omega⟩
  have hTstep : (classicalGateStep T bsT).get ⟨2 * d + 3, h3m⟩ = true := by
    dsimp only [T, classicalGateStep]
    rw [dite_eq_left hcondT]
    simp only [hbsT1, hbsT2, Bool.and_self, ↓reduceIte]
    unfold Bits.flip; rw [Bits.get_set_same, hbsT3]; rfl
  rcases subwindow_append_cases hsplit hne with
    ⟨pre1, post1, hleft⟩ | ⟨pre2, post2, hright⟩ | ⟨s1, p2, hs1, hp2, hwin_eq, ⟨pre1, hleft⟩, ⟨post2, hright⟩⟩
  · rcases subwindow_append_cases hleft hne with
      ⟨pre1a, post1a, ht⟩ | ⟨pre1b, post1b, hc⟩ | ⟨sa, pb, hsa, hpb, hwin_eq, ⟨pre1a, ht⟩, ⟨post1b, hc⟩⟩
    · have hwin_T := subwindow_singleton ht hne
      apply isIdentityWindow_false_of_basis_flip w m (bs := bsT)
        (bs' := classicalRun win bsT) (j := ⟨2 * d + 3, h3m⟩)
      · exact evalQGates_classicalRun win hclass bsT
      · rw [hwin_T]; simp [classicalRun, hTstep, hbsT3]
    · exact coreChain_subwindow_nonid w m (d + 1) d (by omega) hc h1 h2
    · have hsa_eq := suffix_singleton ht hsa
      have hpb_ne : ∀ g ∈ pb, gateTarget g ≠ some (2 * d + 3) := fun g hg => by
        have hm' : g ∈ coreChain (d + 1) d := by rw [hc]; simp [hg]
        rcases mem_coreChain_wires (d + 1) d g hm' with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
        · simp only [gateTarget, ne_eq, Option.some.injEq]; omega
        · simp only [gateTarget, ne_eq, Option.some.injEq]; omega
      apply isIdentityWindow_false_of_basis_flip w m (bs := bsT)
        (bs' := classicalRun win bsT) (j := ⟨2 * d + 3, h3m⟩)
      · exact evalQGates_classicalRun win hclass bsT
      · rw [hwin_eq, hsa_eq, classicalRun_append, classicalRun_get_ne pb _ ⟨2 * d + 3, h3m⟩ hpb_ne]
        simp [classicalRun, hTstep, hbsT3]
  · have hwin_T := subwindow_singleton hright hne
    apply isIdentityWindow_false_of_basis_flip w m (bs := bsT)
      (bs' := classicalRun win bsT) (j := ⟨2 * d + 3, h3m⟩)
    · exact evalQGates_classicalRun win hclass bsT
    · rw [hwin_T]; simp [classicalRun, hTstep, hbsT3]
  · have hp2_eq := prefix_singleton hright hp2
    have hs1_len : s1.length < d := by
      have hlen_win : win.length = s1.length + p2.length := by rw [hwin_eq, List.length_append]
      rw [hp2_eq, List.length_singleton] at hlen_win
      omega
    obtain ⟨xtail, hxtail, hxtail_all⟩ := xSweep_cons (d + 1) d
    have hxtail_len : xtail.length = d := by
      have h := length_xSweep (d + 1) d
      rw [hxtail, List.length_cons] at h
      omega
    have hleft_rew :
        ([T] ++ (fwdCNOT (d + 1) d ++ [.x (.const (d + 1))] ++ revCNOT (d + 1) d ++ [.x (.const (d + 1))])) ++ xtail =
        pre1 ++ s1 := by
      simpa [coreChain, hxtail, List.append_assoc] using hleft
    have hs1_in_xtail : ∀ g ∈ s1, g ∈ xtail := by
      rcases List.append_eq_append_iff.1 hleft_rew with ⟨t, _, ht⟩ | ⟨t, _, ht⟩
      · intro g hg; rw [ht]; simp [hg]
      · have := congrArg List.length ht
        simp only [List.length_append, hxtail_len] at this
        omega
    have hs1_ne1 : ∀ g ∈ s1, gateTarget g ≠ some (d + 1) := fun g hg => by
      obtain ⟨j, hj1, _, rfl⟩ := hxtail_all g (hs1_in_xtail g hg)
      simp only [gateTarget, ne_eq, Option.some.injEq]; omega
    have hs1_ne2 : ∀ g ∈ s1, gateTarget g ≠ some (2 * d + 2) := fun g hg => by
      obtain ⟨j, _, hjd, rfl⟩ := hxtail_all g (hs1_in_xtail g hg)
      simp only [gateTarget, ne_eq, Option.some.injEq]; omega
    have hs1_ne3 : ∀ g ∈ s1, gateTarget g ≠ some (2 * d + 3) := fun g hg => by
      obtain ⟨j, _, hjd, rfl⟩ := hxtail_all g (hs1_in_xtail g hg)
      simp only [gateTarget, ne_eq, Option.some.injEq]; omega
    apply isIdentityWindow_false_of_basis_flip w m (bs := bsT)
      (bs' := classicalRun win bsT) (j := ⟨2 * d + 3, h3m⟩)
    · exact evalQGates_classicalRun win hclass bsT
    · rw [hwin_eq, hp2_eq, classicalRun_append]
      have hg1 : (classicalRun s1 bsT).get ⟨d + 1, h1m⟩ = true := by
        rw [classicalRun_get_ne s1 bsT ⟨d + 1, h1m⟩ hs1_ne1, hbsT1]
      have hg2 : (classicalRun s1 bsT).get ⟨2 * d + 2, h2m⟩ = true := by
        rw [classicalRun_get_ne s1 bsT ⟨2 * d + 2, h2m⟩ hs1_ne2, hbsT2]
      have hg3 : (classicalRun s1 bsT).get ⟨2 * d + 3, h3m⟩ = false := by
        rw [classicalRun_get_ne s1 bsT ⟨2 * d + 3, h3m⟩ hs1_ne3, hbsT3]
      have hTstep' : (classicalGateStep T (classicalRun s1 bsT)).get ⟨2 * d + 3, h3m⟩ = true := by
        dsimp only [T, classicalGateStep]
        rw [dite_eq_left hcondT]
        simp only [hg1, hg2, Bool.and_self, ↓reduceIte]
        unfold Bits.flip; rw [Bits.get_set_same, hg3]; rfl
      rw [classicalRun_cons]
      show (classicalGateStep T (classicalRun s1 bsT)).get ⟨2 * d + 3, h3m⟩ ≠ bsT.get ⟨2 * d + 3, h3m⟩
      rw [hTstep', hbsT3]
      decide

private theorem escapeBody_all_H_const0 (d : Nat) :
    ∀ g ∈ escapeBody d, ∀ e, g = .h e → ∃ a < 2 * d + 4, e = .const a := by
  intro g hg e heq
  subst heq
  simp only [escapeBody, hGadget, toffoliGadget, List.mem_append, List.mem_singleton] at hg
  rcases hg with (h | ((h | h) | h)) | ((h | h) | h)
  · cases h
  · exact ⟨0, by omega, RawGateGen.h.inj h⟩
  · rcases mem_coreChain_wires 0 d _ h with ⟨_, _, he⟩ | ⟨_, _, he⟩ <;> cases he
  · exact ⟨0, by omega, RawGateGen.h.inj h⟩
  · cases h
  · rcases mem_coreChain_wires (d + 1) d _ h with ⟨_, _, he⟩ | ⟨_, _, he⟩ <;> cases he
  · cases h

private theorem coreChain_rawHCount_zero (base d : Nat) :
    rawHCount (coreChain base d) = 0 := by
  apply rawHCount_eq_zero_of_forall
  intro g hg e heq
  rcases mem_coreChain_wires base d g hg with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> rw [heq] at h <;> cases h

private theorem toffoliGadget_rawHCount_zero (d : Nat) :
    rawHCount (toffoliGadget d) = 0 := by
  simp [toffoliGadget, rawHCount_append, rawHCount, coreChain_rawHCount_zero]

private theorem subwindow_rawHCount_le {a pre win post : List RawGateGen}
    (h : a = pre ++ win ++ post) : rawHCount win ≤ rawHCount a := by
  rw [h, rawHCount_append, rawHCount_append]; omega

/-- **Key subwindow lemma:** for every `k w d` with `k ≤ d`, no non-empty contiguous
    subwindow of `escapeBody d` of length `≤ k` is an identity window (for any wire budget `w`). -/
theorem escapeBody_subwindow_nonid (k w d : Nat) (hkd : k ≤ d)
    {pre win post : List RawGateGen}
    (hsplit : escapeBody d = pre ++ win ++ post)
    (h1 : 1 ≤ win.length) (h2 : win.length ≤ k) :
    isIdentityWindow w win = false := by
  have h2d : win.length ≤ d := Nat.le_trans h2 hkd
  have hne : win ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hHwin : ∀ g ∈ win, ∀ e, g = .h e → ∃ a < 2 * d + 4, e = .const a := fun g hg =>
    escapeBody_all_H_const0 d g (by rw [hsplit]; simp [hg])
  have hbody1 : escapeBody d = [.cnot (.loopPlus (2 * d + 4)) (.const 0)] ++ (hGadget d ++ toffoliGadget d) := by
    simp [escapeBody]
  rw [hbody1] at hsplit
  rcases subwindow_append_cases hsplit hne with
    ⟨pre1, post1, hp⟩ | ⟨pre2, post2, hrest⟩ | ⟨s1, p2, hs1, _, hwin_eq, ⟨pre1, hp⟩, _⟩
  · have hwin_p := subwindow_singleton hp hne
    exact isIdentityWindow_false_of_nonconst w
      (g := .cnot (.loopPlus (2 * d + 4)) (.const 0)) (by rw [hwin_p]; simp) rfl
  · have hht : hGadget d ++ toffoliGadget d = ([.h (.const 0)] ++ coreChain 0 d) ++ ([.h (.const 0)] ++ toffoliGadget d) := by
      simp [hGadget, List.append_assoc]
    rw [hht] at hrest
    rcases subwindow_append_cases hrest hne with
      ⟨preL, postL, hL⟩ | ⟨preR, postR, hR⟩ | ⟨sL, pR, hsL, hpR, hwin_eq, ⟨preL, hL⟩, ⟨postR, hR⟩⟩
    · rcases subwindow_append_cases hL hne with
        ⟨preH, postH, hH⟩ | ⟨preC, postC, hC⟩ | ⟨sH, pC, hsH, _, hwin_eq, ⟨preH, hH⟩, ⟨postC, hC⟩⟩
      · have hwinH := subwindow_singleton hH hne
        exact isIdentityWindow_false_of_rawHCount_one w (2 * d + 4) (by rw [hwinH]; rfl) hHwin
      · exact coreChain_subwindow_nonid w (2 * d + 4) 0 d (by omega) hC h1 h2d
      · have hsH_eq := suffix_singleton hH hsH
        have hpC_h0 : rawHCount pC = 0 := by
          have := subwindow_rawHCount_le (a := coreChain 0 d) (pre := []) (win := pC) (post := postC) (by simpa using hC)
          rw [coreChain_rawHCount_zero] at this; omega
        exact isIdentityWindow_false_of_rawHCount_one w (2 * d + 4)
          (by rw [hwin_eq, hsH_eq, rawHCount_append, hpC_h0]; rfl) hHwin
    · rcases subwindow_append_cases hR hne with
        ⟨preH, postH, hH⟩ | ⟨preT, postT, hT⟩ | ⟨sH, pT, hsH, _, hwin_eq, ⟨preH, hH⟩, ⟨postT, hT⟩⟩
      · have hwinH := subwindow_singleton hH hne
        exact isIdentityWindow_false_of_rawHCount_one w (2 * d + 4) (by rw [hwinH]; rfl) hHwin
      · exact toffoliGadget_subwindow_nonid w d hT h1 h2d
      · have hsH_eq := suffix_singleton hH hsH
        have hpT_h0 : rawHCount pT = 0 := by
          have := subwindow_rawHCount_le (a := toffoliGadget d) (pre := []) (win := pT) (post := postT) (by simpa using hT)
          rw [toffoliGadget_rawHCount_zero] at this; omega
        exact isIdentityWindow_false_of_rawHCount_one w (2 * d + 4)
          (by rw [hwin_eq, hsH_eq, rawHCount_append, hpT_h0]; rfl) hHwin
    · have hsL_len : sL.length < (coreChain 0 d).length := by
        have hlen_win : win.length = sL.length + pR.length := by rw [hwin_eq, List.length_append]
        have hpR_pos : 1 ≤ pR.length := List.length_pos_iff.2 hpR
        rw [length_coreChain]; omega
      have hsL_h0 : rawHCount sL = 0 := by
        rcases List.append_eq_append_iff.1 hL with ⟨t, _, ht⟩ | ⟨t, _, ht⟩
        · have := subwindow_rawHCount_le (a := coreChain 0 d) (pre := t) (win := sL) (post := []) (by simpa using ht)
          rw [coreChain_rawHCount_zero] at this; omega
        · have := congrArg List.length ht; simp only [List.length_append] at this; omega
      have hpR_h1 : rawHCount pR = 1 := by
        cases pR with
        | nil => exact False.elim (hpR rfl)
        | cons g rest =>
          simp only [List.cons_append, List.cons.injEq] at hR
          obtain ⟨rfl, hrestT⟩ := hR
          have hrest_h0 : rawHCount rest = 0 := by
            have := subwindow_rawHCount_le (a := toffoliGadget d) (pre := []) (win := rest) (post := postR) (by simpa using hrestT)
            rw [toffoliGadget_rawHCount_zero] at this; omega
          simp [rawHCount, hrest_h0]
      exact isIdentityWindow_false_of_rawHCount_one w (2 * d + 4)
        (by rw [hwin_eq, rawHCount_append, hsL_h0, hpR_h1]) hHwin
  · have hs1_eq := suffix_singleton hp hs1
    have hmem : RawGateGen.cnot (.loopPlus (2 * d + 4)) (.const 0) ∈ win := by
      rw [hwin_eq, hs1_eq]; simp
    exact isIdentityWindow_false_of_nonconst w hmem rfl

theorem peephole_escapeBody (k w d : Nat) (hkd : k ≤ d) :
    peephole k w (escapeBody d) = escapeBody d :=
  peephole_eq_of_no_id_subwindow k w (escapeBody d) (fun _ _ _ hsplit h1 h2 =>
    escapeBody_subwindow_nonid k w d hkd hsplit h1 h2)

theorem peepholeGenFamK_escapeFam (k w d : Nat) (hkd : k ≤ d) :
    peepholeGenFamK k w (escapeFam d) = escapeFam d := by
  simp [peepholeGenFamK, peepholeGenBlockK, escapeFam, peephole_escapeBody k w d hkd]

theorem peepholeNormGenFamK_escapeFam (k w d : Nat) (hd : 1 ≤ d) (hkd : k ≤ d) :
    peepholeNormGenFamK k w (escapeFam d) = escapeFam d := by
  simp [peepholeNormGenFamK, peepholeGenFamK_escapeFam k w d hkd, commNormalizeGenFam_escapeFam d hd]

theorem ladderCDPS_rejects_escapeFam (k w d : Nat) (hd : 1 ≤ d) (hkd : k ≤ d) :
    (ladderCDPS k w).decide (escapeFam d) = false := by
  simp [ladderCDPS, peepholeNormGenFamK_escapeFam k w d hd hkd, maxCDPS_rejects_escapeFam d]

theorem ladderUnion_rejects_escapeFam (k w d : Nat) (hd : 1 ≤ d) (hkd : k ≤ d) :
    (ladderUnion k w).decide (escapeFam d) = false := by
  simp [ladderUnion, CDPS.union, commUnionCDPS_rejects_escapeFam d hd,
    ladderCDPS_rejects_escapeFam k w d hd hkd]

/-! ## 3c. Universal ladder escape theorem and corollary -/

/-- **PROVED (full `∀ k w`):** For every peephole window length `k` and wire budget `w`,
    there exists a nontrivial exact-parity family `W := escapeFam (k + 1)` in `UniformP`
    that escapes `ladderUnion k w`.

    **Caveat:** this is a theorem about this family of syntactic normalizers (`cancelPairs`,
    `commCancel`, `peephole k w` in front of `maxCDPS`), not an impossibility theorem
    for deciding `UniformP`. P vs BQP remains open. -/
theorem ladder_escape :
    ∀ k w : Nat, ∃ W : GenFam,
      (ladderUnion k w).decide W = false ∧
      UniformP W.inducedLang ∧
      (∃ x, W.inducedLang x) ∧ (∃ y, ¬ W.inducedLang y) := by
  intro k w
  refine ⟨escapeFam (k + 1),
    ladderUnion_rejects_escapeFam k w (k + 1) (by omega) (by omega),
    escapeFam_in_uniformP (k + 1),
    escapeFam_nontrivial (k + 1)⟩

/-- **PROVED (full `∀ k w`):** At every rung `(k, w)` of the peephole normalizer ladder,
    the forbidden inference "reject ⇒ not in `UniformP`" is false. -/
theorem not_ladderUnion_rejectImpliesNotUniformP :
    ∀ k w : Nat, ¬ RejectImpliesNotUniformP (ladderUnion k w) := by
  intro k w h
  obtain ⟨W, hrej, hunif, _, _⟩ := ladder_escape k w
  exact h W hrej hunif

#print axioms peepholeGenFamK_inducedLang_iff
#print axioms peepholeNormGenFamK_inducedLang_iff
#print axioms ladderCDPS_sound
#print axioms ladderCDPS_decides_uniformP_both_ways
#print axioms ladderUnion_sound
#print axioms ladderUnion_decides_uniformP_both_ways
#print axioms escapeFam_in_uniformP
#print axioms escapeFam_inducedLang_iff_parity
#print axioms escapeFam_nontrivial_at_length
#print axioms maxCDPS_rejects_escapeFam
#print axioms commNormalizeGenFam_escapeFam
#print axioms normalizeGenFam_escapeFam
#print axioms peephole_escapeBody
#print axioms ladderUnion_rejects_escapeFam
#print axioms ladder_escape
#print axioms not_ladderUnion_rejectImpliesNotUniformP

end FalsifierDSL
end PvsBQP
