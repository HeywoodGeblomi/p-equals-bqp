import MatchgateCore
import SymSubspaceCore
import ExcitationCore
import ClassicalSimulation
import PvsBQP
import UniformPvsBQP
import GenFamRM

/-!
# Typed Generator-Set / Bounded-Grammar DSL (`FalsifierDSL`)

Compiled against `HeywoodGeblomi/p-equals-bqp` v2.3.0 (commit `74e7b5f`).
Version 2: concrete continuation of the version 1 falsifier DSL. All previously open connective lemmas are now proved without `sorry`.

## Why a Restricted DSL?
For an arbitrary `f : QuantumFamily` (`Nat → QuantumCircuit n`), the family-level `Log*`
predicates (`LogStabSplit`, `LogCutwidth`, `LogHeisenbergSplit`, `LogTreewidth`) are `Σ⁰₂`
(`∃ a b, ∀ n, …`) and the `Is*Family` predicates (`IsMatchgateFamily`, `IsSymSubspaceFamily`,
`IsExcitationFamily`) are `Π⁰₁` (`∀ n, …`). Neither is decidable in general.

`GenFam` restricts input families to a **finite typed generator AST** carrying:
1. An explicit polynomial ancilla specification `ancSpec : PolySpec` (guaranteeing `PolyBounded`),
2. Explicit polynomial loop/size bounds on every generator block (guaranteeing `PolyBounded` gates
   and `PUniformQuantum` via a universal polynomial-time evaluator),
3. Explicit logarithmic budget annotations `LogBound` where needed, eliminating the unbounded
   `∃ a b` quantifier and reducing every pillar check to a finite structural inspection of the AST.

## Tightened `DecidesQuantum` Semantic Seam
Previously, `DecidesQuantum d.eval L` was an unconstrained external promise supplied by the caller.
Here we tighten it in two layers:
1. **Canonical induced language (`GenFam.inducedLang`):** Defined directly from `d.eval` as
   `fun x => accepts (runQuantum (d.eval x.length) (Bits.ofList x)) (d.eval x.length).output`.
   This eliminates the target-language alignment promise completely; the sole residual obligation
   for `DecidesQuantum d.eval d.inducedLang` is the intrinsic BQP promise-gap property
   `IsBoundedError d.eval` (no input falls in the `(1/3, 2/3)` forbidden band).
2. **Automatic zero-promise discharge on the H-free fragment (`isHFree d = true`):**
   We prove (sorry-free) that every Hadamard-free quantum circuit maps computational basis states
   to computational basis states and therefore has acceptance weight `∈ {0, 1}`, satisfying
   `IsBoundedError` automatically. On `isHFree d = true`, `DecidesQuantum d.eval d.inducedLang`
   is discharged inside the DSL with **no external semantic promise**.
3. **Honest irreducible residual:** For general families with Hadamards, `IsBoundedError d.eval`
   is an intrinsic `Π⁰₁` semantic promise (`∀ x, accepts ∨ rejects`) that cannot be decided by
   pure syntactic inspection of unbounded loops; it is isolated as the minimal explicit residual.
-/

namespace PvsBQP
namespace FalsifierDSL

/-! ## 1. Explicit Polynomial and Logarithmic Bounds -/

/-- Explicit polynomial specification `c * (n + 1) ^ k + minConst`.
    Carries `minConst` explicitly so minimum-width checks (e.g. `0 < c.ancillas` for `mgHouse4`
    or `w < c.ancillas` for `isSafeSplitWire`) are decidable by inspecting a single `Nat`. -/
structure PolySpec where
  coeff : Nat
  degree : Nat
  minConst : Nat
  deriving DecidableEq, Repr

/-- Closed-form polynomial evaluation at input length `n`. -/
def PolySpec.eval (p : PolySpec) (n : Nat) : Nat :=
  p.coeff * (n + 1) ^ p.degree + p.minConst

/-- Explicit logarithmic upper-bound certificate `a * Nat.log2 n + b`. -/
structure LogBound where
  a : Nat
  b : Nat
  deriving DecidableEq, Repr

def LogBound.eval (lb : LogBound) (n : Nat) : Nat :=
  lb.a * Nat.log2 n + lb.b

/-- Finite wire-index expression inside a generator block (with optional loop variable `i`). -/
inductive WireExpr where
  | const (k : Nat)
  | loopPlus (offset : Nat)
  | stridePlus (stride offset : Nat)
  | lastAncilla
  deriving DecidableEq, Repr

def WireExpr.eval (m i : Nat) : WireExpr → Nat
  | .const k => k
  | .loopPlus off => i + off
  | .stridePlus s off => s * i + off
  | .lastAncilla => m - 1

/-! ## 2. Typed Generator Blocks -/

/-- Canonical matchgate generator templates matching `MatchgateCore.MatchgateOp`. -/
inductive MatchgateGen where
  | mgX (j : WireExpr)
  | mgZ (j : WireExpr)
  | mgGHH (j : WireExpr)
  | mgFSWAP (j : WireExpr)
  | mgHouse4 (j : WireExpr)
  deriving DecidableEq, Repr

/-- Raw gate templates matching `PvsBQP.QGate`. -/
inductive RawGateGen where
  | x (t : WireExpr)
  | h (t : WireExpr)
  | cnot (c t : WireExpr)
  | toffoli (c1 c2 t : WireExpr)
  deriving DecidableEq, Repr

/-- Symmetric-subspace generator templates matching `SymSubspaceCore.SymOp`. -/
inductive SymGen where
  | symAllX | symAllZ | symAllH | symAllCZ | symAllCCZ
  deriving DecidableEq, Repr

/-- Bounded-excitation generator templates matching `ExcitationCore.ExcOp`. -/
inductive ExcGen where
  | z (q : WireExpr)
  | cz (a b : WireExpr)
  | ccz (a b c : WireExpr)
  | swap (a b : WireExpr)
  | h (q : WireExpr)
  deriving DecidableEq, Repr

/-- A single finite generator block inside a `GenFam` program. -/
inductive GenBlock where
  /-- Loop a finite list of canonical matchgate templates over `i ∈ [0, iters.eval n)`. -/
  | matchgateLoop (iters : PolySpec) (ops : List MatchgateGen)
  /-- Windowed raw-gate loop with declared logarithmic working-window width `window`.
      At iteration `i`, every gate in `body` only touches wires in `[stride * i, stride * i + window.eval n)`
      (plus the family's declared constant-size global wire set). -/
  | windowedLoop (iters : PolySpec) (stride : Nat) (window : LogBound) (body : List RawGateGen)
  /-- Z-orthogonal safe-split Clifford+Toffoli block (StabRank pillar):
      prepares each ancilla wire `w ∈ splitWires` with a single `.h w` preamble gate, then
      loops `body` for `iters.eval n` iterations without ever Z-targeting or re-Hadamarding
      any `w ∈ splitWires`, while covering at least one control of every Toffoli in `body`. -/
  | stabSplitLoop (iters : PolySpec) (splitWires : List Nat) (body : List RawGateGen)
  /-- Finite list of canonical permutation-invariant operations. -/
  | symSeq (ops : List SymGen)
  /-- Finite list of bounded-excitation operations. -/
  | excSeq (ops : List ExcGen)
  /-- Unconstrained raw-gate loop (still poly-bounded & P-uniform). -/
  | rawLoop (iters : PolySpec) (body : List RawGateGen)
  deriving DecidableEq, Repr

/-- A restricted-DSL circuit family: finite header + finite generator block list. -/
structure GenFam where
  ancSpec : PolySpec
  outputExpr : WireExpr
  globalWires : List Nat
  blocks : List GenBlock
  deriving DecidableEq, Repr

/-! ## 3. Semantics: Evaluating a `GenFam` to a `PvsBQP.QuantumFamily` -/

/-- Convert a natural-number index to a bounded wire, if it exists. -/
def finWire (m k : Nat) : Option (Fin m) :=
  if h : k < m then some ⟨k, h⟩ else none

/-- Expand a raw gate template. Invalid wires or identical control and target wires emit no gate. -/
def RawGateGen.emit {m : Nat} (i : Nat) : RawGateGen → List (QGate m)
  | .x t =>
    match finWire m (t.eval m i) with
    | some t => [.x t]
    | none => []
  | .h t =>
    match finWire m (t.eval m i) with
    | some t => [.h t]
    | none => []
  | .cnot c t =>
    match finWire m (c.eval m i), finWire m (t.eval m i) with
    | some c, some t => if h : c ≠ t then [.cnot c t h] else []
    | _, _ => []
  | .toffoli c1 c2 t =>
    match finWire m (c1.eval m i), finWire m (c2.eval m i), finWire m (t.eval m i) with
    | some c1, some c2, some t =>
      if h : c1 ≠ t ∧ c2 ≠ t then [.toffoli c1 c2 t h.1 h.2] else []
    | _, _, _ => []

/-- Translate a matchgate template into the repository's canonical operation. -/
def MatchgateGen.toOps {m : Nat} (i : Nat) : MatchgateGen → List (MatchgateCore.MatchgateOp m)
  | .mgX j =>
    if h : j.eval m i < m then [.mgX ⟨j.eval m i, h⟩] else []
  | .mgZ j =>
    if h : j.eval m i < m then [.mgZ ⟨j.eval m i, h⟩] else []
  | .mgGHH j =>
    if h : j.eval m i + 1 < m then [.mgGHH ⟨j.eval m i, by omega⟩ h] else []
  | .mgFSWAP j =>
    if h : j.eval m i + 1 < m then [.mgFSWAP ⟨j.eval m i, by omega⟩ h] else []
  | .mgHouse4 j =>
    if h : 0 < j.eval m i ∧ j.eval m i + 3 < m then
      [.mgHouse4 ⟨j.eval m i, by omega⟩ h]
    else []

/-- Expand a symmetric operation using the repository's canonical implementation. -/
def SymGen.emit {m : Nat} : SymGen → List (QGate m)
  | .symAllX => (SymSubspaceCore.SymOp.symAllX (m := m)).gates
  | .symAllZ => (SymSubspaceCore.SymOp.symAllZ (m := m)).gates
  | .symAllH => (SymSubspaceCore.SymOp.symAllH (m := m)).gates
  | .symAllCZ => (SymSubspaceCore.SymOp.symAllCZ (m := m)).gates
  | .symAllCCZ => (SymSubspaceCore.SymOp.symAllCCZ (m := m)).gates

/-- Expand a bounded-excitation template using the repository's canonical implementation. -/
def ExcGen.emit {m : Nat} (i : Nat) : ExcGen → List (QGate m)
  | .z q =>
    match finWire m (q.eval m i) with
    | some q => (ExcitationCore.ExcOp.z q).gates
    | none => []
  | .h q =>
    match finWire m (q.eval m i) with
    | some q => (ExcitationCore.ExcOp.h q).gates
    | none => []
  | .cz a b =>
    match finWire m (a.eval m i), finWire m (b.eval m i) with
    | some a, some b => if h : a ≠ b then (ExcitationCore.ExcOp.cz a b h).gates else []
    | _, _ => []
  | .ccz a b c =>
    match finWire m (a.eval m i), finWire m (b.eval m i), finWire m (c.eval m i) with
    | some a, some b, some c =>
      if h : a ≠ c ∧ b ≠ c then (ExcitationCore.ExcOp.ccz a b c h.1 h.2).gates else []
    | _, _, _ => []
  | .swap a b =>
    match finWire m (a.eval m i), finWire m (b.eval m i) with
    | some a, some b => if h : a ≠ b then (ExcitationCore.ExcOp.swap a b h).gates else []
    | _, _ => []

/-- Matchgate operations generated by one block, or the empty list for other blocks. -/
def GenBlock.matchgateOps (m n : Nat) : GenBlock → List (MatchgateCore.MatchgateOp m)
  | .matchgateLoop iters ops =>
    (List.range (iters.eval n)).flatMap fun i => ops.flatMap (MatchgateGen.toOps i)
  | _ => []

/-- Recursive expansion into concrete gates. Invalid individual operations are omitted. -/
def GenBlock.emit {m : Nat} (n : Nat) : GenBlock → List (QGate m)
  | .matchgateLoop iters ops =>
    (List.range (iters.eval n)).flatMap fun i =>
      ops.flatMap fun op => MatchgateCore.opsGates (MatchgateGen.toOps i op)
  | .windowedLoop iters _ _ body =>
    (List.range (iters.eval n)).flatMap fun i => body.flatMap (RawGateGen.emit i)
  | .stabSplitLoop iters splitWires body =>
    splitWires.flatMap (fun w => RawGateGen.emit (m := m) 0 (.h (.const w))) ++
    (List.range (iters.eval n)).flatMap fun i => body.flatMap (RawGateGen.emit i)
  | .symSeq ops => ops.flatMap SymGen.emit
  | .excSeq ops => ops.flatMap (ExcGen.emit 0)
  | .rawLoop iters body =>
    (List.range (iters.eval n)).flatMap fun i => body.flatMap (RawGateGen.emit i)

/-- Every concrete circuit needs an output wire. Add one ancilla only for the otherwise empty circuit. -/
def GenFam.actualAncillas (d : GenFam) (n : Nat) : Nat :=
  if n + d.ancSpec.eval n = 0 then 1 else d.ancSpec.eval n

theorem GenFam.actualAncillas_pos (d : GenFam) (n : Nat) :
    0 < n + d.actualAncillas n := by
  unfold GenFam.actualAncillas
  split <;> omega

/-- Concrete evaluator mapping a `GenFam` AST to a `QuantumFamily`.
    Out-of-range individual gates are omitted, and an out-of-range output wire defaults to wire 0. -/
def GenFam.eval (d : GenFam) : QuantumFamily :=
  fun n =>
    let m := n + d.actualAncillas n
    { ancillas := d.actualAncillas n
      gates := d.blocks.flatMap (GenBlock.emit (m := m) n)
      output :=
        if h : d.outputExpr.eval m 0 < m then ⟨d.outputExpr.eval m 0, h⟩
        else ⟨0, d.actualAncillas_pos n⟩ }

/-! ## 4. Shared Structural Meta-Theorems -/

/-- **PROVED:** Every `PolySpec.eval` is `PolyBounded`. -/
theorem PolySpec.eval_polyBounded (p : PolySpec) : PolyBounded p.eval := by
  refine ⟨p.coeff + p.minConst, p.degree, fun n => ?_⟩
  unfold PolySpec.eval
  have h1 : 1 ≤ (n + 1) ^ p.degree := Nat.one_le_pow p.degree (n + 1) (Nat.succ_pos n)
  calc p.coeff * (n + 1) ^ p.degree + p.minConst
      ≤ p.coeff * (n + 1) ^ p.degree + p.minConst * (n + 1) ^ p.degree :=
        Nat.add_le_add_left (Nat.le_mul_of_pos_right p.minConst h1) _
    _ = (p.coeff + p.minConst) * (n + 1) ^ p.degree := (Nat.add_mul _ _ _).symm

/-! ### Concrete RM Emitter for `GenFam.eval_pUniform` -/

section GenFamEmitter
open PvsBQP.RM (Stmt Regs Runs setR setR_same setR_other setR_setR setR_self copy copy_spec clear clear_spec incs incs_spec forN forN_spec regs0)
open PvsBQP.Stage4.RMEmit
open PvsBQP.FalsifierDSL.GenFamRM

private theorem eval_wire_poly (e : WireExpr) {mF iF : Nat → Nat}
    (hm : PolyBounded mF) (hi : PolyBounded iF) :
    PolyBounded (fun n => e.eval (mF n) (iF n)) := by
  cases e with
  | const k => exact poly_const k
  | loopPlus off => exact poly_add hi (poly_const off)
  | stridePlus s off => exact poly_add (poly_mul (poly_const s) hi) (poly_const off)
  | lastAncilla => exact poly_le (fun n => Nat.sub_le (mF n) 1) hm

private theorem eval_wire_mono (e : WireExpr) {m i i' : Nat} (h : i ≤ i') :
    e.eval m i ≤ e.eval m i' := by
  cases e with
  | const _ => exact Nat.le_refl _
  | loopPlus _ => simp only [WireExpr.eval]; omega
  | stridePlus s _ =>
    simp only [WireExpr.eval]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left s h) _
  | lastAncilla => exact Nat.le_refl _

private def evalWireRM (e : WireExpr) (dst : Rg) : Stmt K :=
  match e with
  | .const k => incs dst k
  | .loopPlus off => .seq (copy rI dst rP1) (incs dst off)
  | .stridePlus s off =>
      .seq (copy rI dst rP1)
      (.seq (incs rP2 s)
      (.seq (mulBy dst rP2 rP1 rP3)
      (.seq (clear rP2) (incs dst off))))
  | .lastAncilla => .seq (copy rM dst rP1) (.dec dst)

private theorem evalWireRM_spec (e : WireExpr) (dst : Rg)
    (hdI : dst ≠ rI) (hdM : dst ≠ rM) (hd1 : dst ≠ rP1) (hd2 : dst ≠ rP2) (hd3 : dst ≠ rP3)
    {mF iF : Nat → Nat} (hm : PolyBounded mF) (hi : PolyBounded iF) :
    ∃ cost : Nat → Nat, PolyBounded cost ∧
      ∀ (n : Nat) (ρ : Regs K), ρ rM = mF n → ρ rI ≤ iF n →
        ρ dst = 0 → ρ rP1 = 0 → ρ rP2 = 0 → ρ rP3 = 0 →
        Runs [] (evalWireRM e dst) ρ 0 (setR ρ dst (e.eval (mF n) (ρ rI))) 0 (cost n) [] := by
  cases e with
  | const k =>
    refine ⟨fun _ => k, poly_const k, fun n ρ _ _ hd _ _ _ => ?_⟩
    have h := incs_spec (w := []) dst k ρ 0
    rw [hd, Nat.zero_add] at h; exact h
  | loopPlus off =>
    refine ⟨fun n => 15 * iF n + 4 + off,
      poly_add (poly_add (poly_mul (poly_const 15) hi) (poly_const 4)) (poly_const off),
      fun n ρ _ hI hd hp1 _ _ => ?_⟩
    have s1 := copy_spec (w := []) rI dst rP1 hdI.symm (by decide) hd1 ρ 0 hp1
    rw [hd, Nat.zero_add] at s1
    have s2 := incs_spec (w := []) dst off (setR ρ dst (ρ rI)) 0
    simp only [setR_same, setR_setR] at s2
    exact ((s1.seq s2).mono (by dsimp only; omega)).out (by simp)
  | stridePlus s off =>
    let cost := fun n => (15 * iF n + 4) + s + (7 * iF n + 2 + (iF n * (15 * s + 10) + 2)) + (6 * s + 2) + off
    have hP : PolyBounded cost :=
      poly_add (poly_add (poly_add (poly_add
        (poly_add (poly_mul (poly_const 15) hi) (poly_const 4)) (poly_const s))
        (poly_add (poly_add (poly_mul (poly_const 7) hi) (poly_const 2))
          (poly_add (poly_mul hi (poly_const (15 * s + 10))) (poly_const 2))))
        (poly_const (6 * s + 2))) (poly_const off)
    refine ⟨cost, hP, fun n ρ _ hI hd hp1 hp2 hp3 => ?_⟩
    have s1 := copy_spec (w := []) rI dst rP1 hdI.symm (by decide) hd1 ρ 0 hp1
    rw [hd, Nat.zero_add] at s1
    set ρ1 := setR ρ dst (ρ rI)
    have s2 := incs_spec (w := []) rP2 s ρ1 0
    have hρ1p2 : ρ1 rP2 = 0 := by dsimp only [ρ1]; rw [setR_other _ _ hd2.symm, hp2]
    rw [hρ1p2, Nat.zero_add] at s2
    set ρ2 := setR ρ1 rP2 s
    have s3 := mulBy_spec dst rP2 rP1 rP3 hd2 hd1 hd3 (by decide) (by decide) (by decide) ρ2
      (by dsimp only [ρ2, ρ1]; rw [setR_other _ _ (by decide), setR_other _ _ hd1.symm, hp1])
      (by dsimp only [ρ2, ρ1]; rw [setR_other _ _ (by decide), setR_other _ _ hd3.symm, hp3])
    have hρ2d : ρ2 dst = ρ rI := by dsimp only [ρ2, ρ1]; rw [setR_other _ _ hd2, setR_same]
    have hρ2p2 : ρ2 rP2 = s := setR_same _ _ _
    rw [hρ2d, hρ2p2] at s3
    set ρ3 := setR ρ2 dst (ρ rI * s)
    have s4 := clear_spec (w := []) rP2 ρ3 0
    have hρ3p2 : ρ3 rP2 = s := by dsimp only [ρ3, ρ2]; rw [setR_other _ _ hd2.symm, setR_same]
    rw [hρ3p2] at s4
    have hρ4 : setR ρ3 rP2 0 = setR ρ dst (s * ρ rI) := by
      funext r
      by_cases h1 : r = rP2
      · subst h1; simp [ρ3, ρ2, ρ1, setR_same, setR_other _ _ hd2.symm, hp2]
      · by_cases h2 : r = dst
        · subst h2; simp [ρ3, ρ2, ρ1, setR_other _ _ h1, setR_same, Nat.mul_comm]
        · simp [ρ3, ρ2, ρ1, setR_other _ _ h1, setR_other _ _ h2]
    rw [hρ4] at s4
    have s5 := incs_spec (w := []) dst off (setR ρ dst (s * ρ rI)) 0
    simp only [setR_same, setR_setR] at s5
    have hmul : ρ rI * (15 * s + 10) ≤ iF n * (15 * s + 10) := Nat.mul_le_mul_right _ hI
    exact ((s1.seq (s2.seq (s3.seq (s4.seq s5)))).mono (by simp only [cost]; omega)).out (by simp)
  | lastAncilla =>
    refine ⟨fun n => 15 * mF n + 6,
      poly_add (poly_mul (poly_const 15) hm) (poly_const 6),
      fun n ρ hM _ hd hp1 _ _ => ?_⟩
    have s1 := copy_spec (w := []) rM dst rP1 hdM.symm (by decide) hd1 ρ 0 hp1
    rw [hM, hd, Nat.zero_add] at s1
    have s2 := Runs.dec (w := []) dst (setR ρ dst (mF n)) 0
    simp only [setR_same, setR_setR] at s2
    exact ((s1.seq s2).mono (by dsimp only; omega)).out (by simp)

private def emitRawGateRM (g : RawGateGen) : Stmt K :=
  match g with
  | .x t => .seq (evalWireRM t rA) (.seq emitXChecked (clear rA))
  | .h t => .seq (evalWireRM t rA) (.seq emitHChecked (clear rA))
  | .cnot c t =>
      .seq (evalWireRM c rA) (.seq (evalWireRM t rB) (.seq emitCNOTChecked (.seq (clear rB) (clear rA))))
  | .toffoli c1 c2 t =>
      .seq (evalWireRM c1 rA) (.seq (evalWireRM c2 rB) (.seq (evalWireRM t rC)
        (.seq emitToffoliChecked (.seq (clear rC) (.seq (clear rB) (clear rA))))))

private theorem emitRawGateRM_spec (g : RawGateGen) {mF iF : Nat → Nat}
    (hm : PolyBounded mF) (hi : PolyBounded iF) :
    ∃ cost : Nat → Nat, PolyBounded cost ∧
      ∀ (n : Nat) (ρ : Regs K), ρ rM = mF n → ρ rI ≤ iF n → CleanScratch ρ →
        Runs [] (emitRawGateRM g) ρ 0 ρ 0 (cost n)
          (encodeQuantumGates (g.emit (m := mF n) (ρ rI))) := by
  cases g with
  | x t =>
    rcases evalWireRM_spec t rA (by decide) (by decide) (by decide) (by decide) (by decide) hm hi with ⟨Cw, hCwP, hCw⟩
    let wB := fun n => t.eval (mF n) (iF n)
    have hwBP : PolyBounded wB := eval_wire_poly t hm hi
    let cost := fun n => Cw n + (21 * mF n + 119 * wB n + 26) + (6 * wB n + 2)
    have hCostP : PolyBounded cost :=
      poly_add (poly_add hCwP (poly_add (poly_add (poly_mul (poly_const 21) hm) (poly_mul (poly_const 119) hwBP)) (poly_const 26)))
        (poly_add (poly_mul (poly_const 6) hwBP) (poly_const 2))
    refine ⟨cost, hCostP, fun n ρ hM hI hcs => ?_⟩
    rcases hcs with ⟨_, _, _, _, ha, _, _, hf1, hf2, hy, hq, hbt, ht, hp1, hp2, hp3, _, _⟩
    have s1 := hCw n ρ hM hI ha hp1 hp2 hp3
    set ρ1 := setR ρ rA (t.eval (mF n) (ρ rI))
    have s2 := emitXChecked_spec ρ1 (by dsimp only [ρ1]; rw [setR_other _ _ (by decide), hf1])
      (by dsimp only [ρ1]; rw [setR_other _ _ (by decide), hf2])
      (by dsimp only [ρ1]; rw [setR_other _ _ (by decide), hp1])
      (by dsimp only [ρ1]; rw [setR_other _ _ (by decide), hy])
      (by dsimp only [ρ1]; rw [setR_other _ _ (by decide), hq])
      (by dsimp only [ρ1]; rw [setR_other _ _ (by decide), hbt])
      (by dsimp only [ρ1]; rw [setR_other _ _ (by decide), ht])
    have hM1 : ρ1 rM = mF n := by dsimp only [ρ1]; rw [setR_other _ _ (by decide), hM]
    have hA1 : ρ1 rA = t.eval (mF n) (ρ rI) := setR_same _ _ _
    have hAle : ρ1 rA ≤ wB n := by rw [hA1]; exact eval_wire_mono t hI
    have s3 := clear_spec (w := []) rA ρ1 0
    rw [setR_clear_restore ρ rA _ ha] at s3
    refine ((s1.seq (s2.seq s3)).mono (by simp only [cost]; omega)).out ?_
    simp only [List.nil_append, List.append_nil, hM1, hA1, RawGateGen.emit, finWire]
    split <;> simp [encodeQuantumGates, encodeQuantumGate]
  | h t =>
    rcases evalWireRM_spec t rA (by decide) (by decide) (by decide) (by decide) (by decide) hm hi with ⟨Cw, hCwP, hCw⟩
    let wB := fun n => t.eval (mF n) (iF n)
    have hwBP : PolyBounded wB := eval_wire_poly t hm hi
    let cost := fun n => Cw n + (21 * mF n + 119 * wB n + 26) + (6 * wB n + 2)
    have hCostP : PolyBounded cost :=
      poly_add (poly_add hCwP (poly_add (poly_add (poly_mul (poly_const 21) hm) (poly_mul (poly_const 119) hwBP)) (poly_const 26)))
        (poly_add (poly_mul (poly_const 6) hwBP) (poly_const 2))
    refine ⟨cost, hCostP, fun n ρ hM hI hcs => ?_⟩
    rcases hcs with ⟨_, _, _, _, ha, _, _, hf1, hf2, hy, hq, hbt, ht, hp1, hp2, hp3, _, _⟩
    have s1 := hCw n ρ hM hI ha hp1 hp2 hp3
    set ρ1 := setR ρ rA (t.eval (mF n) (ρ rI))
    have s2 := emitHChecked_spec ρ1 (by dsimp only [ρ1]; rw [setR_other _ _ (by decide), hf1])
      (by dsimp only [ρ1]; rw [setR_other _ _ (by decide), hf2])
      (by dsimp only [ρ1]; rw [setR_other _ _ (by decide), hp1])
      (by dsimp only [ρ1]; rw [setR_other _ _ (by decide), hy])
      (by dsimp only [ρ1]; rw [setR_other _ _ (by decide), hq])
      (by dsimp only [ρ1]; rw [setR_other _ _ (by decide), hbt])
      (by dsimp only [ρ1]; rw [setR_other _ _ (by decide), ht])
    have hM1 : ρ1 rM = mF n := by dsimp only [ρ1]; rw [setR_other _ _ (by decide), hM]
    have hA1 : ρ1 rA = t.eval (mF n) (ρ rI) := setR_same _ _ _
    have hAle : ρ1 rA ≤ wB n := by rw [hA1]; exact eval_wire_mono t hI
    have s3 := clear_spec (w := []) rA ρ1 0
    rw [setR_clear_restore ρ rA _ ha] at s3
    refine ((s1.seq (s2.seq s3)).mono (by simp only [cost]; omega)).out ?_
    simp only [List.nil_append, List.append_nil, hM1, hA1, RawGateGen.emit, finWire]
    split <;> simp [encodeQuantumGates, encodeQuantumGate]
  | cnot c t =>
    rcases evalWireRM_spec c rA (by decide) (by decide) (by decide) (by decide) (by decide) hm hi with ⟨C1, hC1P, hC1⟩
    rcases evalWireRM_spec t rB (by decide) (by decide) (by decide) (by decide) (by decide) hm hi with ⟨C2, hC2P, hC2⟩
    let wA := fun n => c.eval (mF n) (iF n)
    let wB := fun n => t.eval (mF n) (iF n)
    have hwAP : PolyBounded wA := eval_wire_poly c hm hi
    have hwBP : PolyBounded wB := eval_wire_poly t hm hi
    let cost := fun n => C1 n + C2 n + (42 * mF n + 163 * wA n + 163 * wB n + 83) + (6 * wB n + 2) + (6 * wA n + 2)
    have hCostP : PolyBounded cost :=
      poly_add (poly_add (poly_add (poly_add hC1P hC2P)
        (poly_add (poly_add (poly_add (poly_mul (poly_const 42) hm) (poly_mul (poly_const 163) hwAP))
          (poly_mul (poly_const 163) hwBP)) (poly_const 83)))
        (poly_add (poly_mul (poly_const 6) hwBP) (poly_const 2)))
        (poly_add (poly_mul (poly_const 6) hwAP) (poly_const 2))
    refine ⟨cost, hCostP, fun n ρ hM hI hcs => ?_⟩
    rcases hcs with ⟨_, _, _, _, ha, hb, _, hf1, hf2, hy, hq, hbt, ht, hp1, hp2, hp3, _, _⟩
    have s1 := hC1 n ρ hM hI ha hp1 hp2 hp3
    set ρ1 := setR ρ rA (c.eval (mF n) (ρ rI))
    have hI1 : ρ1 rI = ρ rI := by dsimp only [ρ1]; rw [setR_other _ _ (by decide)]
    have s2 := hC2 n ρ1 (by dsimp only [ρ1]; rw [setR_other _ _ (by decide), hM]) (by rw [hI1]; exact hI)
      (by dsimp only [ρ1]; rw [setR_other _ _ (by decide), hb])
      (by dsimp only [ρ1]; rw [setR_other _ _ (by decide), hp1])
      (by dsimp only [ρ1]; rw [setR_other _ _ (by decide), hp2])
      (by dsimp only [ρ1]; rw [setR_other _ _ (by decide), hp3])
    rw [hI1] at s2
    set ρ2 := setR ρ1 rB (t.eval (mF n) (ρ rI))
    have s3 := emitCNOTChecked_spec ρ2
      (by dsimp only [ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact hf1)
      (by dsimp only [ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact hf2)
      (by dsimp only [ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact hp1)
      (by dsimp only [ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact hy)
      (by dsimp only [ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact hq)
      (by dsimp only [ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact hbt)
      (by dsimp only [ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact ht)
    have hM2 : ρ2 rM = mF n := by dsimp only [ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact hM
    have hA2 : ρ2 rA = c.eval (mF n) (ρ rI) := by dsimp only [ρ2, ρ1]; rw [setR_other _ _ (by decide), setR_same]
    have hB2 : ρ2 rB = t.eval (mF n) (ρ rI) := setR_same _ _ _
    have hA1 : ρ1 rA = c.eval (mF n) (ρ rI) := setR_same _ _ _
    have hAle : c.eval (mF n) (ρ rI) ≤ wA n := eval_wire_mono c hI
    have hBle : t.eval (mF n) (ρ rI) ≤ wB n := eval_wire_mono t hI
    have s4 := clear_spec (w := []) rB ρ2 0
    rw [setR_clear_restore ρ1 rB _ (by dsimp only [ρ1]; rw [setR_other _ _ (by decide), hb])] at s4
    have s5 := clear_spec (w := []) rA ρ1 0
    rw [setR_clear_restore ρ rA _ ha] at s5
    refine ((s1.seq (s2.seq (s3.seq (s4.seq s5)))).mono (by simp only [cost]; omega)).out ?_
    simp only [List.nil_append, List.append_nil, hM2, hA2, hB2, RawGateGen.emit, finWire]
    split
    · split
      · dsimp only
        by_cases hne : c.eval (mF n) (ρ rI) = t.eval (mF n) (ρ rI)
        · simp [hne, Fin.ext_iff, encodeQuantumGates]
        · simp [hne, Fin.ext_iff, encodeQuantumGates, encodeQuantumGate]
      · simp [encodeQuantumGates]
    · simp [encodeQuantumGates]
  | toffoli c1 c2 t =>
    rcases evalWireRM_spec c1 rA (by decide) (by decide) (by decide) (by decide) (by decide) hm hi with ⟨C1, hC1P, hC1⟩
    rcases evalWireRM_spec c2 rB (by decide) (by decide) (by decide) (by decide) (by decide) hm hi with ⟨C2, hC2P, hC2⟩
    rcases evalWireRM_spec t rC (by decide) (by decide) (by decide) (by decide) (by decide) hm hi with ⟨C3, hC3P, hC3⟩
    let wA := fun n => c1.eval (mF n) (iF n)
    let wB := fun n => c2.eval (mF n) (iF n)
    let wC := fun n => t.eval (mF n) (iF n)
    have hwAP : PolyBounded wA := eval_wire_poly c1 hm hi
    have hwBP : PolyBounded wB := eval_wire_poly c2 hm hi
    have hwCP : PolyBounded wC := eval_wire_poly t hm hi
    let cost := fun n => C1 n + C2 n + C3 n + (63 * mF n + 163 * wA n + 163 * wB n + 207 * wC n + 140) +
      (6 * wC n + 2) + (6 * wB n + 2) + (6 * wA n + 2)
    have hCostP : PolyBounded cost :=
      poly_add (poly_add (poly_add (poly_add (poly_add (poly_add hC1P hC2P) hC3P)
        (poly_add (poly_add (poly_add (poly_add (poly_mul (poly_const 63) hm) (poly_mul (poly_const 163) hwAP))
          (poly_mul (poly_const 163) hwBP)) (poly_mul (poly_const 207) hwCP)) (poly_const 140)))
        (poly_add (poly_mul (poly_const 6) hwCP) (poly_const 2)))
        (poly_add (poly_mul (poly_const 6) hwBP) (poly_const 2)))
        (poly_add (poly_mul (poly_const 6) hwAP) (poly_const 2))
    refine ⟨cost, hCostP, fun n ρ hM hI hcs => ?_⟩
    rcases hcs with ⟨_, _, _, _, ha, hb, hc, hf1, hf2, hy, hq, hbt, ht, hp1, hp2, hp3, _, _⟩
    have s1 := hC1 n ρ hM hI ha hp1 hp2 hp3
    set ρ1 := setR ρ rA (c1.eval (mF n) (ρ rI))
    have hI1 : ρ1 rI = ρ rI := by dsimp only [ρ1]; rw [setR_other _ _ (by decide)]
    have s2 := hC2 n ρ1 (by dsimp only [ρ1]; rw [setR_other _ _ (by decide), hM]) (by rw [hI1]; exact hI)
      (by dsimp only [ρ1]; rw [setR_other _ _ (by decide), hb])
      (by dsimp only [ρ1]; rw [setR_other _ _ (by decide), hp1])
      (by dsimp only [ρ1]; rw [setR_other _ _ (by decide), hp2])
      (by dsimp only [ρ1]; rw [setR_other _ _ (by decide), hp3])
    rw [hI1] at s2
    set ρ2 := setR ρ1 rB (c2.eval (mF n) (ρ rI))
    have hI2 : ρ2 rI = ρ rI := by dsimp only [ρ2]; rw [setR_other _ _ (by decide), hI1]
    have s3 := hC3 n ρ2 (by dsimp only [ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact hM) (by rw [hI2]; exact hI)
      (by dsimp only [ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact hc)
      (by dsimp only [ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact hp1)
      (by dsimp only [ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact hp2)
      (by dsimp only [ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact hp3)
    rw [hI2] at s3
    set ρ3 := setR ρ2 rC (t.eval (mF n) (ρ rI))
    have s4 := emitToffoliChecked_spec ρ3
      (by dsimp only [ρ3, ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact hf1)
      (by dsimp only [ρ3, ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact hf2)
      (by dsimp only [ρ3, ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact hp1)
      (by dsimp only [ρ3, ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact hy)
      (by dsimp only [ρ3, ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact hq)
      (by dsimp only [ρ3, ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact hbt)
      (by dsimp only [ρ3, ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact ht)
    have hM3 : ρ3 rM = mF n := by dsimp only [ρ3, ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact hM
    have hA3 : ρ3 rA = c1.eval (mF n) (ρ rI) := by dsimp only [ρ3, ρ2, ρ1]; rw [setR_other _ _ (by decide), setR_other _ _ (by decide), setR_same]
    have hB3 : ρ3 rB = c2.eval (mF n) (ρ rI) := by dsimp only [ρ3, ρ2]; rw [setR_other _ _ (by decide), setR_same]
    have hC3v : ρ3 rC = t.eval (mF n) (ρ rI) := setR_same _ _ _
    have hA1 : ρ1 rA = c1.eval (mF n) (ρ rI) := setR_same _ _ _
    have hB2 : ρ2 rB = c2.eval (mF n) (ρ rI) := setR_same _ _ _
    have hAle : c1.eval (mF n) (ρ rI) ≤ wA n := eval_wire_mono c1 hI
    have hBle : c2.eval (mF n) (ρ rI) ≤ wB n := eval_wire_mono c2 hI
    have hCle : t.eval (mF n) (ρ rI) ≤ wC n := eval_wire_mono t hI
    have s5 := clear_spec (w := []) rC ρ3 0
    rw [setR_clear_restore ρ2 rC _ (by dsimp only [ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact hc)] at s5
    have s6 := clear_spec (w := []) rB ρ2 0
    rw [setR_clear_restore ρ1 rB _ (by dsimp only [ρ1]; rw [setR_other _ _ (by decide), hb])] at s6
    have s7 := clear_spec (w := []) rA ρ1 0
    rw [setR_clear_restore ρ rA _ ha] at s7
    refine ((s1.seq (s2.seq (s3.seq (s4.seq (s5.seq (s6.seq s7)))))).mono (by simp only [cost]; omega)).out ?_
    simp only [List.nil_append, List.append_nil, hM3, hA3, hB3, hC3v, RawGateGen.emit, finWire]
    split
    · split
      · split
        · dsimp only
          by_cases h1 : c1.eval (mF n) (ρ rI) = t.eval (mF n) (ρ rI)
          · simp [h1, Fin.ext_iff, encodeQuantumGates]
          · by_cases h2 : c2.eval (mF n) (ρ rI) = t.eval (mF n) (ρ rI)
            · simp [h1, h2, Fin.ext_iff, encodeQuantumGates]
            · simp [h1, h2, Fin.ext_iff, encodeQuantumGates, encodeQuantumGate]
        · simp [encodeQuantumGates]
      · simp [encodeQuantumGates]
    · simp [encodeQuantumGates]

private def emitRawListRM : List RawGateGen → Stmt K
  | [] => .skip
  | g :: gs => .seq (emitRawGateRM g) (emitRawListRM gs)

private theorem emitRawListRM_spec (gs : List RawGateGen) {mF iF : Nat → Nat}
    (hm : PolyBounded mF) (hi : PolyBounded iF) :
    ∃ cost : Nat → Nat, PolyBounded cost ∧
      ∀ (n : Nat) (ρ : Regs K), ρ rM = mF n → ρ rI ≤ iF n → CleanScratch ρ →
        Runs [] (emitRawListRM gs) ρ 0 ρ 0 (cost n)
          (encodeQuantumGates (gs.flatMap (RawGateGen.emit (m := mF n) (ρ rI)))) := by
  induction gs with
  | nil => exact ⟨fun _ => 0, poly_const 0, fun _ ρ _ _ _ => Runs.skip ρ 0⟩
  | cons g gs ih =>
    rcases emitRawGateRM_spec g hm hi with ⟨C1, hC1P, hC1⟩
    rcases ih with ⟨C2, hC2P, hC2⟩
    refine ⟨fun n => C1 n + C2 n, poly_add hC1P hC2P, fun n ρ hM hI hcs => ?_⟩
    exact ((hC1 n ρ hM hI hcs).seq (hC2 n ρ hM hI hcs)).out
      (by simp [List.flatMap_cons, encodeQuantumGates_append])

private def emitMatchgateRM (op : MatchgateGen) : Stmt K :=
  match op with
  | .mgX j => emitRawGateRM (.x j)
  | .mgZ j => emitRawListRM [.h j, .x j, .h j]
  | .mgGHH j =>
      .seq (evalWireRM j rA)
      (.seq (copy rA rB rP1)
      (.seq (.inc rB)
      (.seq (ifLt rB rM rF1 rF2 rP1
        (.seq (emitQCNOT rA rB rY rQ rBt rT) (.seq (emitQH rA rY rQ rBt rT) (emitQCNOT rA rB rY rQ rBt rT)))
        .skip)
      (.seq (clear rB) (clear rA)))))
  | .mgFSWAP j =>
      .seq (evalWireRM j rA)
      (.seq (copy rA rB rP1)
      (.seq (.inc rB)
      (.seq (ifLt rB rM rF1 rF2 rP1
        (.seq (emitQCNOT rA rB rY rQ rBt rT)
        (.seq (emitQCNOT rB rA rY rQ rBt rT)
        (.seq (emitQCNOT rA rB rY rQ rBt rT)
        (.seq (emitQH rB rY rQ rBt rT)
        (.seq (emitQCNOT rA rB rY rQ rBt rT)
              (emitQH rB rY rQ rBt rT))))))
        .skip)
      (.seq (clear rB) (clear rA)))))
  | .mgHouse4 j =>
      .seq (evalWireRM j rP4)
      (.seq (copy rP4 rP5 rP1)
      (.seq (incs rP5 3)
      (.seq (.ifZ rP4 .skip (ifLt rP5 rM rF1 rF2 rP1 (emitHouse4List MatchgateCore.house4Gates5) .skip))
      (.seq (clear rP5) (clear rP4)))))

private theorem emitMatchgateRM_spec (op : MatchgateGen) {mF iF : Nat → Nat}
    (hm : PolyBounded mF) (hi : PolyBounded iF) :
    ∃ cost : Nat → Nat, PolyBounded cost ∧
      ∀ (n : Nat) (ρ : Regs K), ρ rM = mF n → ρ rI ≤ iF n → CleanScratch ρ →
        Runs [] (emitMatchgateRM op) ρ 0 ρ 0 (cost n)
          (encodeQuantumGates (MatchgateCore.opsGates (op.toOps (m := mF n) (ρ rI)))) := by
  cases op with
  | mgX j =>
    rcases emitRawGateRM_spec (.x j) hm hi with ⟨C, hCP, hC⟩
    refine ⟨C, hCP, fun n ρ hM hI hcs => (hC n ρ hM hI hcs).out ?_⟩
    congr 1
    by_cases hlt : j.eval (mF n) (ρ rI) < mF n
    · simp only [RawGateGen.emit, finWire, MatchgateGen.toOps, hlt, ↓reduceDIte, MatchgateCore.opsGates, MatchgateCore.opGates]; rfl
    · simp only [RawGateGen.emit, finWire, MatchgateGen.toOps, hlt, ↓reduceDIte, MatchgateCore.opsGates]
  | mgZ j =>
    rcases emitRawListRM_spec [.h j, .x j, .h j] hm hi with ⟨C, hCP, hC⟩
    refine ⟨C, hCP, fun n ρ hM hI hcs => (hC n ρ hM hI hcs).out ?_⟩
    congr 1
    by_cases hlt : j.eval (mF n) (ρ rI) < mF n
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, RawGateGen.emit, finWire,
        MatchgateGen.toOps, MatchgateCore.opsGates, MatchgateCore.opGates, hlt, ↓reduceDIte]; rfl
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, RawGateGen.emit, finWire,
        MatchgateGen.toOps, MatchgateCore.opsGates, hlt, ↓reduceDIte]
  | mgGHH j =>
    rcases evalWireRM_spec j rA (by decide) (by decide) (by decide) (by decide) (by decide) hm hi with ⟨Cw, hCwP, hCw⟩
    let wA := fun n => j.eval (mF n) (iF n)
    have hwAP : PolyBounded wA := eval_wire_poly j hm hi
    let cost := fun n => Cw n + (15 * wA n + 4) + 1 +
      (21 * mF n + 23 * (wA n + 1) + 16 + (480 * (wA n + 1) + 50)) + (6 * (wA n + 1) + 2) + (6 * wA n + 2)
    have hCostP : PolyBounded cost :=
      poly_add (poly_add (poly_add (poly_add (poly_add hCwP
        (poly_add (poly_mul (poly_const 15) hwAP) (poly_const 4))) (poly_const 1))
        (poly_add (poly_add (poly_add (poly_mul (poly_const 21) hm)
          (poly_mul (poly_const 23) (poly_add hwAP (poly_const 1)))) (poly_const 16))
          (poly_add (poly_mul (poly_const 480) (poly_add hwAP (poly_const 1))) (poly_const 50))))
        (poly_add (poly_mul (poly_const 6) (poly_add hwAP (poly_const 1))) (poly_const 2)))
        (poly_add (poly_mul (poly_const 6) hwAP) (poly_const 2))
    refine ⟨cost, hCostP, fun n ρ hM hI hcs => ?_⟩
    rcases hcs with ⟨_, _, _, _, ha, hb, _, hf1, hf2, hy, hq, hbt, ht, hp1, hp2, hp3, _, _⟩
    have s1 := hCw n ρ hM hI ha hp1 hp2 hp3
    set jv := j.eval (mF n) (ρ rI)
    set ρ1 := setR ρ rA jv
    have s2 := copy_spec (w := []) rA rB rP1 (by decide) (by decide) (by decide) ρ1 0
      (by dsimp only [ρ1]; rw [setR_other _ _ (by decide), hp1])
    have hρ1A : ρ1 rA = jv := setR_same _ _ _
    have hρ1B : ρ1 rB = 0 := by dsimp only [ρ1]; rw [setR_other _ _ (by decide), hb]
    rw [hρ1A, hρ1B, Nat.zero_add] at s2
    have s3 := Runs.inc (w := []) rB (setR ρ1 rB jv) 0
    simp only [setR_same, setR_setR] at s3
    set ρ2 := setR ρ1 rB (jv + 1)
    have hM2 : ρ2 rM = mF n := by dsimp only [ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact hM
    have hA2 : ρ2 rA = jv := by dsimp only [ρ2, ρ1]; rw [setR_other _ _ (by decide), setR_same]
    have hB2 : ρ2 rB = jv + 1 := setR_same _ _ _
    have hY2 : ρ2 rY = 0 := by dsimp only [ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact hy
    have hQ2 : ρ2 rQ = 0 := by dsimp only [ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact hq
    have hBt2 : ρ2 rBt = 0 := by dsimp only [ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact hbt
    have hT2 : ρ2 rT = 0 := by dsimp only [ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact ht
    have s4 := ifLt_spec rB rM rF1 rF2 rP1
      (.seq (emitQCNOT rA rB rY rQ rBt rT) (.seq (emitQH rA rY rQ rBt rT) (emitQCNOT rA rB rY rQ rBt rT))) .skip
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      ρ2 ρ2 ρ2 (480 * (jv + 1) + 50) 0
      (encodeQuantumGates (MatchgateCore.opsGates (MatchgateGen.mgGHH j |>.toOps (m := mF n) (ρ rI)))) []
      (by dsimp only [ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact hf1)
      (by dsimp only [ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact hf2)
      (by dsimp only [ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact hp1)
      (fun hlt => by
        rw [hB2, hM2] at hlt
        have hne : (⟨jv, by omega⟩ : Fin (mF n)) ≠ ⟨jv + 1, hlt⟩ := by intro e; injection e; omega
        have g1 := emitQCNOT_spec (w := []) (m := mF n) rA rB rY rQ rBt rT (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ρ2 0 hY2 hQ2 hBt2 hT2 ⟨jv, by omega⟩ ⟨jv + 1, hlt⟩ hne hA2 hB2
        have g2 := emitQH_spec (w := []) (m := mF n) rA rY rQ rBt rT (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ρ2 0 hY2 hQ2 hBt2 hT2 ⟨jv, by omega⟩ hA2
        refine ((g1.seq (g2.seq g1)).mono (by dsimp only; omega)).out ?_
        simp only [MatchgateGen.toOps, jv, hlt, ↓reduceDIte, MatchgateCore.opsGates, MatchgateCore.opGates,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, encodeQuantumGates, encodeQuantumGate, List.append_assoc])
      (fun _ => Runs.skip ρ2 0)
    have s5 := clear_spec (w := []) rB ρ2 0
    rw [setR_clear_restore ρ1 rB _ hρ1B] at s5
    have s6 := clear_spec (w := []) rA ρ1 0
    rw [setR_clear_restore ρ rA _ ha] at s6
    have hjle : jv ≤ wA n := eval_wire_mono j hI
    simp only [ite_self] at s4
    refine ((s1.seq (s2.seq (s3.seq (s4.seq (s5.seq s6))))).mono (by simp only [cost]; omega)).out ?_
    simp only [List.nil_append, List.append_nil, hB2, hM2]
    by_cases hlt : jv + 1 < mF n
    · simp only [hlt, ↓reduceIte]
    · simp only [hlt, ↓reduceIte, MatchgateGen.toOps, jv, ↓reduceDIte, MatchgateCore.opsGates, List.flatMap_nil, encodeQuantumGates]
  | mgFSWAP j =>
    rcases evalWireRM_spec j rA (by decide) (by decide) (by decide) (by decide) (by decide) hm hi with ⟨Cw, hCwP, hCw⟩
    let wA := fun n => j.eval (mF n) (iF n)
    have hwAP : PolyBounded wA := eval_wire_poly j hm hi
    let cost := fun n => Cw n + (15 * wA n + 4) + 1 +
      (21 * mF n + 23 * (wA n + 1) + 16 + (960 * (wA n + 1) + 100)) + (6 * (wA n + 1) + 2) + (6 * wA n + 2)
    have hCostP : PolyBounded cost :=
      poly_add (poly_add (poly_add (poly_add (poly_add hCwP
        (poly_add (poly_mul (poly_const 15) hwAP) (poly_const 4))) (poly_const 1))
        (poly_add (poly_add (poly_add (poly_mul (poly_const 21) hm)
          (poly_mul (poly_const 23) (poly_add hwAP (poly_const 1)))) (poly_const 16))
          (poly_add (poly_mul (poly_const 960) (poly_add hwAP (poly_const 1))) (poly_const 100))))
        (poly_add (poly_mul (poly_const 6) (poly_add hwAP (poly_const 1))) (poly_const 2)))
        (poly_add (poly_mul (poly_const 6) hwAP) (poly_const 2))
    refine ⟨cost, hCostP, fun n ρ hM hI hcs => ?_⟩
    rcases hcs with ⟨_, _, _, _, ha, hb, _, hf1, hf2, hy, hq, hbt, ht, hp1, hp2, hp3, _, _⟩
    have s1 := hCw n ρ hM hI ha hp1 hp2 hp3
    set jv := j.eval (mF n) (ρ rI)
    set ρ1 := setR ρ rA jv
    have s2 := copy_spec (w := []) rA rB rP1 (by decide) (by decide) (by decide) ρ1 0
      (by dsimp only [ρ1]; rw [setR_other _ _ (by decide), hp1])
    have hρ1A : ρ1 rA = jv := setR_same _ _ _
    have hρ1B : ρ1 rB = 0 := by dsimp only [ρ1]; rw [setR_other _ _ (by decide), hb]
    rw [hρ1A, hρ1B, Nat.zero_add] at s2
    have s3 := Runs.inc (w := []) rB (setR ρ1 rB jv) 0
    simp only [setR_same, setR_setR] at s3
    set ρ2 := setR ρ1 rB (jv + 1)
    have hM2 : ρ2 rM = mF n := by dsimp only [ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact hM
    have hA2 : ρ2 rA = jv := by dsimp only [ρ2, ρ1]; rw [setR_other _ _ (by decide), setR_same]
    have hB2 : ρ2 rB = jv + 1 := setR_same _ _ _
    have hY2 : ρ2 rY = 0 := by dsimp only [ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact hy
    have hQ2 : ρ2 rQ = 0 := by dsimp only [ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact hq
    have hBt2 : ρ2 rBt = 0 := by dsimp only [ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact hbt
    have hT2 : ρ2 rT = 0 := by dsimp only [ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact ht
    have s4 := ifLt_spec rB rM rF1 rF2 rP1 _ .skip
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      ρ2 ρ2 ρ2 (960 * (jv + 1) + 100) 0
      (encodeQuantumGates (MatchgateCore.opsGates (MatchgateGen.mgFSWAP j |>.toOps (m := mF n) (ρ rI)))) []
      (by dsimp only [ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact hf1)
      (by dsimp only [ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact hf2)
      (by dsimp only [ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact hp1)
      (fun hlt => by
        rw [hB2, hM2] at hlt
        have hne : (⟨jv, by omega⟩ : Fin (mF n)) ≠ ⟨jv + 1, hlt⟩ := by intro e; injection e; omega
        have g1 := emitQCNOT_spec (w := []) (m := mF n) rA rB rY rQ rBt rT (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ρ2 0 hY2 hQ2 hBt2 hT2 ⟨jv, by omega⟩ ⟨jv + 1, hlt⟩ hne hA2 hB2
        have g2 := emitQCNOT_spec (w := []) (m := mF n) rB rA rY rQ rBt rT (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ρ2 0 hY2 hQ2 hBt2 hT2 ⟨jv + 1, hlt⟩ ⟨jv, by omega⟩ hne.symm hB2 hA2
        have g3 := emitQH_spec (w := []) (m := mF n) rB rY rQ rBt rT (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ρ2 0 hY2 hQ2 hBt2 hT2 ⟨jv + 1, hlt⟩ hB2
        refine ((g1.seq (g2.seq (g1.seq (g3.seq (g1.seq g3))))).mono (by dsimp only; omega)).out ?_
        simp only [MatchgateGen.toOps, jv, hlt, ↓reduceDIte, MatchgateCore.opsGates, MatchgateCore.opGates,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, encodeQuantumGates, encodeQuantumGate, List.append_assoc])
      (fun _ => Runs.skip ρ2 0)
    have s5 := clear_spec (w := []) rB ρ2 0
    rw [setR_clear_restore ρ1 rB _ hρ1B] at s5
    have s6 := clear_spec (w := []) rA ρ1 0
    rw [setR_clear_restore ρ rA _ ha] at s6
    have hjle : jv ≤ wA n := eval_wire_mono j hI
    simp only [ite_self] at s4
    refine ((s1.seq (s2.seq (s3.seq (s4.seq (s5.seq s6))))).mono (by simp only [cost]; omega)).out ?_
    simp only [List.nil_append, List.append_nil, hB2, hM2]
    by_cases hlt : jv + 1 < mF n
    · simp only [hlt, ↓reduceIte]
    · simp only [hlt, ↓reduceIte, MatchgateGen.toOps, jv, ↓reduceDIte, MatchgateCore.opsGates, List.flatMap_nil, encodeQuantumGates]
  | mgHouse4 j =>
    rcases evalWireRM_spec j rP4 (by decide) (by decide) (by decide) (by decide) (by decide) hm hi with ⟨Cw, hCwP, hCw⟩
    let wA := fun n => j.eval (mF n) (iF n)
    have hwAP : PolyBounded wA := eval_wire_poly j hm hi
    let hCost := fun n => MatchgateCore.house4Gates5.length * (700 * mF n + 300)
    have hCostH : PolyBounded hCost :=
      poly_mul (poly_const MatchgateCore.house4Gates5.length) (poly_add (poly_mul (poly_const 700) hm) (poly_const 300))
    let cost := fun n => Cw n + (15 * wA n + 4) + 3 +
      (21 * mF n + 23 * (wA n + 3) + 20 + hCost n) + (6 * (wA n + 3) + 2) + (6 * wA n + 2)
    have hCostP : PolyBounded cost :=
      poly_add (poly_add (poly_add (poly_add (poly_add hCwP
        (poly_add (poly_mul (poly_const 15) hwAP) (poly_const 4))) (poly_const 3))
        (poly_add (poly_add (poly_add (poly_mul (poly_const 21) hm)
          (poly_mul (poly_const 23) (poly_add hwAP (poly_const 3)))) (poly_const 20)) hCostH))
        (poly_add (poly_mul (poly_const 6) (poly_add hwAP (poly_const 3))) (poly_const 2)))
        (poly_add (poly_mul (poly_const 6) hwAP) (poly_const 2))
    refine ⟨cost, hCostP, fun n ρ hM hI hcs => ?_⟩
    rcases hcs with ⟨_, _, _, _, ha, hb, hc, hf1, hf2, hy, hq, hbt, ht, hp1, hp2, hp3, hp4, hp5⟩
    have s1 := hCw n ρ hM hI hp4 hp1 hp2 hp3
    set jv := j.eval (mF n) (ρ rI)
    set ρ1 := setR ρ rP4 jv
    have s2 := copy_spec (w := []) rP4 rP5 rP1 (by decide) (by decide) (by decide) ρ1 0
      (by dsimp only [ρ1]; rw [setR_other _ _ (by decide), hp1])
    have hρ1P4 : ρ1 rP4 = jv := setR_same _ _ _
    have hρ1P5 : ρ1 rP5 = 0 := by dsimp only [ρ1]; rw [setR_other _ _ (by decide), hp5]
    rw [hρ1P4, hρ1P5, Nat.zero_add] at s2
    have s3 := incs_spec (w := []) rP5 3 (setR ρ1 rP5 jv) 0
    simp only [setR_same, setR_setR] at s3
    set ρ2 := setR ρ1 rP5 (jv + 3)
    have hM2 : ρ2 rM = mF n := by dsimp only [ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact hM
    have hP4_2 : ρ2 rP4 = jv := by dsimp only [ρ2, ρ1]; rw [setR_other _ _ (by decide), setR_same]
    have hP5_2 : ρ2 rP5 = jv + 3 := setR_same _ _ _
    have s4 : Runs [] (.ifZ rP4 .skip (ifLt rP5 rM rF1 rF2 rP1 (emitHouse4List MatchgateCore.house4Gates5) .skip))
        ρ2 0 ρ2 0 (21 * mF n + 23 * (jv + 3) + 20 + hCost n)
        (encodeQuantumGates (MatchgateCore.opsGates (MatchgateGen.mgHouse4 j |>.toOps (m := mF n) (ρ rI)))) := by
      by_cases hj0 : jv = 0
      · have hz : ρ2 rP4 = 0 := by rw [hP4_2, hj0]
        have hr := Runs.ifZT (w := []) (b := ifLt rP5 rM rF1 rF2 rP1 (emitHouse4List MatchgateCore.house4Gates5) .skip) hz (Runs.skip ρ2 0)
        refine (hr.mono (by omega)).out ?_
        have hcond : ¬ (0 < jv ∧ jv + 3 < mF n) := by omega
        simp [MatchgateGen.toOps, jv, hcond, MatchgateCore.opsGates, encodeQuantumGates]
      · have hnz : ρ2 rP4 ≠ 0 := by rw [hP4_2]; exact hj0
        have hltSpec := ifLt_spec rP5 rM rF1 rF2 rP1 (emitHouse4List MatchgateCore.house4Gates5) .skip
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          ρ2 ρ2 ρ2 (hCost n) 0
          (encodeQuantumGates (MatchgateCore.opsGates (MatchgateGen.mgHouse4 j |>.toOps (m := mF n) (ρ rI)))) []
          (by dsimp only [ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact hf1)
          (by dsimp only [ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact hf2)
          (by dsimp only [ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact hp1)
          (fun hlt => by
            rw [hP5_2, hM2] at hlt
            have hjcond : 0 < jv ∧ jv + 3 < mF n := ⟨by omega, hlt⟩
            have he := emitHouse4List_spec MatchgateCore.house4Gates5 ρ2 hM2
              (by dsimp only [ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact ha)
              (by dsimp only [ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact hb)
              (by dsimp only [ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact hc)
              (by dsimp only [ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact hf1)
              (by dsimp only [ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact hf2)
              (by dsimp only [ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact hp1)
              (by dsimp only [ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact hy)
              (by dsimp only [ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact hq)
              (by dsimp only [ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact hbt)
              (by dsimp only [ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact ht)
              ⟨jv, by omega⟩ hjcond hP4_2
            exact he.out (by simp [MatchgateGen.toOps, jv, hjcond, MatchgateCore.opsGates, MatchgateCore.opGates, MatchgateCore.house4Gates]))
          (fun _ => Runs.skip ρ2 0)
        simp only [hP5_2, hM2, ite_self] at hltSpec
        have hr := Runs.ifZF (w := []) (a := .skip) hnz hltSpec
        rw [Nat.max_eq_left (Nat.zero_le _)] at hr
        refine (hr.mono (by simp only [hCost]; omega)).out ?_
        by_cases hlt : jv + 3 < mF n
        · simp only [hlt, ↓reduceIte]
        · have hcond : ¬ (0 < jv ∧ jv + 3 < mF n) := by omega
          simp [hlt, MatchgateGen.toOps, jv, hcond, MatchgateCore.opsGates, encodeQuantumGates]
    have s5 := clear_spec (w := []) rP5 ρ2 0
    rw [setR_clear_restore ρ1 rP5 _ hρ1P5] at s5
    have s6 := clear_spec (w := []) rP4 ρ1 0
    rw [setR_clear_restore ρ rP4 _ hp4] at s6
    have hjle : jv ≤ wA n := eval_wire_mono j hI
    exact ((s1.seq (s2.seq (s3.seq (s4.seq (s5.seq s6))))).mono (by simp only [cost]; omega)).out (by simp)

private def emitMatchgateListRM : List MatchgateGen → Stmt K
  | [] => .skip
  | op :: ops => .seq (emitMatchgateRM op) (emitMatchgateListRM ops)

private theorem emitMatchgateListRM_spec (ops : List MatchgateGen) {mF iF : Nat → Nat}
    (hm : PolyBounded mF) (hi : PolyBounded iF) :
    ∃ cost : Nat → Nat, PolyBounded cost ∧
      ∀ (n : Nat) (ρ : Regs K), ρ rM = mF n → ρ rI ≤ iF n → CleanScratch ρ →
        Runs [] (emitMatchgateListRM ops) ρ 0 ρ 0 (cost n)
          (encodeQuantumGates (ops.flatMap fun op => MatchgateCore.opsGates (op.toOps (m := mF n) (ρ rI)))) := by
  induction ops with
  | nil => exact ⟨fun _ => 0, poly_const 0, fun _ ρ _ _ _ => Runs.skip ρ 0⟩
  | cons op ops ih =>
    rcases emitMatchgateRM_spec op hm hi with ⟨C1, hC1P, hC1⟩
    rcases ih with ⟨C2, hC2P, hC2⟩
    refine ⟨fun n => C1 n + C2 n, poly_add hC1P hC2P, fun n ρ hM hI hcs => ?_⟩
    exact ((hC1 n ρ hM hI hcs).seq (hC2 n ρ hM hI hcs)).out
      (by simp [List.flatMap_cons, encodeQuantumGates_append])

private def emitExcRM (op : ExcGen) : Stmt K :=
  match op with
  | .z q => emitRawListRM [.h q, .x q, .h q]
  | .h q => emitRawGateRM (.h q)
  | .cz a b =>
      .seq (evalWireRM a rA)
      (.seq (evalWireRM b rB)
      (.seq (ifLt rA rM rF1 rF2 rP1
        (ifLt rB rM rF1 rF2 rP1
          (ifNe rA rB rF1 rF2 rP1
            (.seq (emitQH rB rY rQ rBt rT) (.seq (emitQCNOT rA rB rY rQ rBt rT) (emitQH rB rY rQ rBt rT)))
            .skip)
          .skip)
        .skip)
      (.seq (clear rB) (clear rA))))
  | .ccz a b c =>
      .seq (evalWireRM a rA)
      (.seq (evalWireRM b rB)
      (.seq (evalWireRM c rC)
      (.seq (ifLt rA rM rF1 rF2 rP1
        (ifLt rB rM rF1 rF2 rP1
          (ifLt rC rM rF1 rF2 rP1
            (ifNe rA rC rF1 rF2 rP1
              (ifNe rB rC rF1 rF2 rP1
                (.seq (emitQH rC rY rQ rBt rT) (.seq (emitQToffoli rA rB rC rY rQ rBt rT) (emitQH rC rY rQ rBt rT)))
                .skip)
              .skip)
            .skip)
          .skip)
        .skip)
      (.seq (clear rC) (.seq (clear rB) (clear rA))))))
  | .swap a b =>
      .seq (evalWireRM a rA)
      (.seq (evalWireRM b rB)
      (.seq (ifLt rA rM rF1 rF2 rP1
        (ifLt rB rM rF1 rF2 rP1
          (ifNe rA rB rF1 rF2 rP1
            (.seq (emitQCNOT rA rB rY rQ rBt rT) (.seq (emitQCNOT rB rA rY rQ rBt rT) (emitQCNOT rA rB rY rQ rBt rT)))
            .skip)
          .skip)
        .skip)
      (.seq (clear rB) (clear rA))))

private theorem emitExcRM_spec (op : ExcGen) {mF : Nat → Nat} (hm : PolyBounded mF) :
    ∃ cost : Nat → Nat, PolyBounded cost ∧
      ∀ (n : Nat) (ρ : Regs K), ρ rM = mF n → ρ rI = 0 → CleanScratch ρ →
        Runs [] (emitExcRM op) ρ 0 ρ 0 (cost n)
          (encodeQuantumGates (op.emit (m := mF n) 0)) := by
  have h0 : PolyBounded (fun _ => 0) := poly_const 0
  cases op with
  | z q =>
    rcases emitRawListRM_spec [.h q, .x q, .h q] hm h0 with ⟨C, hCP, hC⟩
    refine ⟨C, hCP, fun n ρ hM hI hcs => ?_⟩
    have hr := hC n ρ hM (by omega) hcs
    rw [hI] at hr
    refine hr.out ?_
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, RawGateGen.emit, ExcGen.emit, finWire]
    split <;> simp [ExcitationCore.ExcOp.gates]
  | h q =>
    rcases emitRawGateRM_spec (.h q) hm h0 with ⟨C, hCP, hC⟩
    refine ⟨C, hCP, fun n ρ hM hI hcs => ?_⟩
    have hr := hC n ρ hM (by omega) hcs
    rw [hI] at hr
    refine hr.out ?_
    simp only [RawGateGen.emit, ExcGen.emit, finWire]
    split <;> simp [ExcitationCore.ExcOp.gates]
  | cz a b =>
    rcases evalWireRM_spec a rA (by decide) (by decide) (by decide) (by decide) (by decide) hm h0 with ⟨C1, hC1P, hC1⟩
    rcases evalWireRM_spec b rB (by decide) (by decide) (by decide) (by decide) (by decide) hm h0 with ⟨C2, hC2P, hC2⟩
    let wA := fun n => a.eval (mF n) 0
    let wB := fun n => b.eval (mF n) 0
    have hwAP : PolyBounded wA := eval_wire_poly a hm h0
    have hwBP : PolyBounded wB := eval_wire_poly b hm h0
    let cost := fun n => C1 n + C2 n + (42 * mF n + 200 * wA n + 400 * wB n + 150) + (6 * wB n + 2) + (6 * wA n + 2)
    have hCostP : PolyBounded cost :=
      poly_add (poly_add (poly_add (poly_add hC1P hC2P)
        (poly_add (poly_add (poly_add (poly_mul (poly_const 42) hm) (poly_mul (poly_const 200) hwAP))
          (poly_mul (poly_const 400) hwBP)) (poly_const 150)))
        (poly_add (poly_mul (poly_const 6) hwBP) (poly_const 2)))
        (poly_add (poly_mul (poly_const 6) hwAP) (poly_const 2))
    refine ⟨cost, hCostP, fun n ρ hM hI hcs => ?_⟩
    rcases hcs with ⟨_, _, _, _, ha, hb, _, hf1, hf2, hy, hq, hbt, ht, hp1, hp2, hp3, _, _⟩
    have s1 := hC1 n ρ hM (by omega) ha hp1 hp2 hp3
    rw [hI] at s1
    set ρ1 := setR ρ rA (wA n)
    have hI1 : ρ1 rI = 0 := by dsimp only [ρ1]; rw [setR_other _ _ (by decide), hI]
    have s2 := hC2 n ρ1 (by dsimp only [ρ1]; rw [setR_other _ _ (by decide), hM]) (by omega)
      (by dsimp only [ρ1]; rw [setR_other _ _ (by decide), hb])
      (by dsimp only [ρ1]; rw [setR_other _ _ (by decide), hp1])
      (by dsimp only [ρ1]; rw [setR_other _ _ (by decide), hp2])
      (by dsimp only [ρ1]; rw [setR_other _ _ (by decide), hp3])
    rw [hI1] at s2
    set ρ2 := setR ρ1 rB (wB n)
    have hM2 : ρ2 rM = mF n := by dsimp only [ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact hM
    have hA2 : ρ2 rA = wA n := by dsimp only [ρ2, ρ1]; rw [setR_other _ _ (by decide), setR_same]
    have hB2 : ρ2 rB = wB n := setR_same _ _ _
    have hF1 : ρ2 rF1 = 0 := by dsimp only [ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact hf1
    have hF2 : ρ2 rF2 = 0 := by dsimp only [ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact hf2
    have hP1 : ρ2 rP1 = 0 := by dsimp only [ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact hp1
    have hY2 : ρ2 rY = 0 := by dsimp only [ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact hy
    have hQ2 : ρ2 rQ = 0 := by dsimp only [ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact hq
    have hBt2 : ρ2 rBt = 0 := by dsimp only [ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact hbt
    have hT2 : ρ2 rT = 0 := by dsimp only [ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact ht
    have s3 : Runs [] (ifLt rA rM rF1 rF2 rP1 (ifLt rB rM rF1 rF2 rP1 (ifNe rA rB rF1 rF2 rP1
        (.seq (emitQH rB rY rQ rBt rT) (.seq (emitQCNOT rA rB rY rQ rBt rT) (emitQH rB rY rQ rBt rT))) .skip) .skip) .skip)
        ρ2 0 ρ2 0 (42 * mF n + 200 * wA n + 400 * wB n + 150)
        (encodeQuantumGates ((ExcGen.cz a b).emit (m := mF n) 0)) := by
      have h1 := ifLt_spec rA rM rF1 rF2 rP1 _ .skip (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        ρ2 ρ2 ρ2 (21 * mF n + 177 * wA n + 377 * wB n + 134) 0 (encodeQuantumGates ((ExcGen.cz a b).emit (m := mF n) 0)) [] hF1 hF2 hP1
        (fun haLt => by
          rw [hA2, hM2] at haLt
          have h2 := ifLt_spec rB rM rF1 rF2 rP1 _ .skip (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            ρ2 ρ2 ρ2 (154 * wA n + 354 * wB n + 118) 0 (encodeQuantumGates ((ExcGen.cz a b).emit (m := mF n) 0)) [] hF1 hF2 hP1
            (fun hbLt => by
              rw [hB2, hM2] at hbLt
              have h3 := ifNe_spec rA rB rF1 rF2 rP1 _ .skip (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                ρ2 ρ2 ρ2 (110 * wA n + 310 * wB n + 86) 0 (encodeQuantumGates ((ExcGen.cz a b).emit (m := mF n) 0)) [] hF1 hF2 hP1
                (fun hne => by
                  rw [hA2, hB2] at hne
                  have hfin : (⟨wA n, haLt⟩ : Fin (mF n)) ≠ ⟨wB n, hbLt⟩ := fun e => hne (by injection e)
                  have g1 := emitQH_spec (w := []) (m := mF n) rB rY rQ rBt rT (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ρ2 0 hY2 hQ2 hBt2 hT2 ⟨wB n, hbLt⟩ hB2
                  have g2 := emitQCNOT_spec (w := []) (m := mF n) rA rB rY rQ rBt rT (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ρ2 0 hY2 hQ2 hBt2 hT2 ⟨wA n, haLt⟩ ⟨wB n, hbLt⟩ hfin hA2 hB2
                  refine ((g1.seq (g2.seq g1)).mono (by dsimp only; omega)).out ?_
                  simp only [ExcGen.emit, finWire, wA, wB, haLt, hbLt, ↓reduceDIte]
                  rw [dif_pos hfin]; simp [ExcitationCore.ExcOp.gates, encodeQuantumGates, encodeQuantumGate, List.append_assoc])
                (fun _ => Runs.skip ρ2 0)
              simp only [ite_self, hA2, hB2] at h3
              refine (h3.mono (by omega)).out ?_
              by_cases hne : wA n = wB n
              · have hne' : ¬ (wA n ≠ wB n) := fun h => h hne
                have hf : ¬ ((⟨wA n, haLt⟩ : Fin (mF n)) ≠ ⟨wB n, hbLt⟩) := fun h => h (Fin.ext hne)
                simp only [hne', ↓reduceIte, ExcGen.emit, finWire, wA, wB, haLt, hbLt, ↓reduceDIte]
                rw [dif_neg hf]; rfl
              · rw [if_pos hne])
            (fun _ => Runs.skip ρ2 0)
          simp only [ite_self, hB2, hM2] at h2
          refine (h2.mono (by omega)).out ?_
          by_cases hbLt : wB n < mF n
          · simp only [hbLt, ↓reduceIte]
          · simp only [hbLt, ↓reduceIte, ExcGen.emit, finWire, wA, wB, haLt, ↓reduceDIte, encodeQuantumGates])
        (fun _ => Runs.skip ρ2 0)
      simp only [ite_self, hA2, hM2] at h1
      refine (h1.mono (by omega)).out ?_
      by_cases haLt : wA n < mF n
      · simp only [haLt, ↓reduceIte]
      · simp only [haLt, ↓reduceIte, ExcGen.emit, finWire, wA, ↓reduceDIte, encodeQuantumGates]
    have s4 := clear_spec (w := []) rB ρ2 0
    rw [setR_clear_restore ρ1 rB _ (by dsimp only [ρ1]; rw [setR_other _ _ (by decide), hb])] at s4
    have s5 := clear_spec (w := []) rA ρ1 0
    rw [setR_clear_restore ρ rA _ ha] at s5
    have hA1 : ρ1 rA = wA n := setR_same _ _ _
    exact ((s1.seq (s2.seq (s3.seq (s4.seq s5)))).mono (by simp only [cost]; omega)).out (by simp)
  | ccz a b c =>
    rcases evalWireRM_spec a rA (by decide) (by decide) (by decide) (by decide) (by decide) hm h0 with ⟨C1, hC1P, hC1⟩
    rcases evalWireRM_spec b rB (by decide) (by decide) (by decide) (by decide) (by decide) hm h0 with ⟨C2, hC2P, hC2⟩
    rcases evalWireRM_spec c rC (by decide) (by decide) (by decide) (by decide) (by decide) hm h0 with ⟨C3, hC3P, hC3⟩
    let wA := fun n => a.eval (mF n) 0
    let wB := fun n => b.eval (mF n) 0
    let wC := fun n => c.eval (mF n) 0
    have hwAP : PolyBounded wA := eval_wire_poly a hm h0
    have hwBP : PolyBounded wB := eval_wire_poly b hm h0
    have hwCP : PolyBounded wC := eval_wire_poly c hm h0
    let cost := fun n => C1 n + C2 n + C3 n + (63 * mF n + 200 * wA n + 200 * wB n + 450 * wC n + 200) +
      (6 * wC n + 2) + (6 * wB n + 2) + (6 * wA n + 2)
    have hCostP : PolyBounded cost :=
      poly_add (poly_add (poly_add (poly_add (poly_add (poly_add hC1P hC2P) hC3P)
        (poly_add (poly_add (poly_add (poly_add (poly_mul (poly_const 63) hm) (poly_mul (poly_const 200) hwAP))
          (poly_mul (poly_const 200) hwBP)) (poly_mul (poly_const 450) hwCP)) (poly_const 200)))
        (poly_add (poly_mul (poly_const 6) hwCP) (poly_const 2)))
        (poly_add (poly_mul (poly_const 6) hwBP) (poly_const 2)))
        (poly_add (poly_mul (poly_const 6) hwAP) (poly_const 2))
    refine ⟨cost, hCostP, fun n ρ hM hI hcs => ?_⟩
    rcases hcs with ⟨_, _, _, _, ha, hb, hc, hf1, hf2, hy, hq, hbt, ht, hp1, hp2, hp3, _, _⟩
    have s1 := hC1 n ρ hM (by omega) ha hp1 hp2 hp3
    rw [hI] at s1
    set ρ1 := setR ρ rA (wA n)
    have hI1 : ρ1 rI = 0 := by dsimp only [ρ1]; rw [setR_other _ _ (by decide), hI]
    have s2 := hC2 n ρ1 (by dsimp only [ρ1]; rw [setR_other _ _ (by decide), hM]) (by omega)
      (by dsimp only [ρ1]; rw [setR_other _ _ (by decide), hb])
      (by dsimp only [ρ1]; rw [setR_other _ _ (by decide), hp1])
      (by dsimp only [ρ1]; rw [setR_other _ _ (by decide), hp2])
      (by dsimp only [ρ1]; rw [setR_other _ _ (by decide), hp3])
    rw [hI1] at s2
    set ρ2 := setR ρ1 rB (wB n)
    have hI2 : ρ2 rI = 0 := by dsimp only [ρ2]; rw [setR_other _ _ (by decide), hI1]
    have s3 := hC3 n ρ2 (by dsimp only [ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact hM) (by omega)
      (by dsimp only [ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact hc)
      (by dsimp only [ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact hp1)
      (by dsimp only [ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact hp2)
      (by dsimp only [ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact hp3)
    rw [hI2] at s3
    set ρ3 := setR ρ2 rC (wC n)
    have hM3 : ρ3 rM = mF n := by dsimp only [ρ3, ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact hM
    have hA3 : ρ3 rA = wA n := by dsimp only [ρ3, ρ2, ρ1]; rw [setR_other _ _ (by decide), setR_other _ _ (by decide), setR_same]
    have hB3 : ρ3 rB = wB n := by dsimp only [ρ3, ρ2]; rw [setR_other _ _ (by decide), setR_same]
    have hC3v : ρ3 rC = wC n := setR_same _ _ _
    have hF1 : ρ3 rF1 = 0 := by dsimp only [ρ3, ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact hf1
    have hF2 : ρ3 rF2 = 0 := by dsimp only [ρ3, ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact hf2
    have hP1 : ρ3 rP1 = 0 := by dsimp only [ρ3, ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact hp1
    have hY3 : ρ3 rY = 0 := by dsimp only [ρ3, ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact hy
    have hQ3 : ρ3 rQ = 0 := by dsimp only [ρ3, ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact hq
    have hBt3 : ρ3 rBt = 0 := by dsimp only [ρ3, ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact hbt
    have hT3 : ρ3 rT = 0 := by dsimp only [ρ3, ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact ht
    have s4 : Runs [] (ifLt rA rM rF1 rF2 rP1 (ifLt rB rM rF1 rF2 rP1 (ifLt rC rM rF1 rF2 rP1
        (ifNe rA rC rF1 rF2 rP1 (ifNe rB rC rF1 rF2 rP1
          (.seq (emitQH rC rY rQ rBt rT) (.seq (emitQToffoli rA rB rC rY rQ rBt rT) (emitQH rC rY rQ rBt rT)))
          .skip) .skip) .skip) .skip) .skip)
        ρ3 0 ρ3 0 (63 * mF n + 200 * wA n + 200 * wB n + 450 * wC n + 200)
        (encodeQuantumGates ((ExcGen.ccz a b c).emit (m := mF n) 0)) := by
      have h1 := ifLt_spec rA rM rF1 rF2 rP1 _ .skip (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        ρ3 ρ3 ρ3 (42 * mF n + 177 * wA n + 200 * wB n + 450 * wC n + 184) 0 (encodeQuantumGates ((ExcGen.ccz a b c).emit (m := mF n) 0)) [] hF1 hF2 hP1
        (fun haLt => by
          rw [hA3, hM3] at haLt
          have h2 := ifLt_spec rB rM rF1 rF2 rP1 _ .skip (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            ρ3 ρ3 ρ3 (21 * mF n + 177 * wA n + 177 * wB n + 450 * wC n + 168) 0 (encodeQuantumGates ((ExcGen.ccz a b c).emit (m := mF n) 0)) [] hF1 hF2 hP1
            (fun hbLt => by
              rw [hB3, hM3] at hbLt
              have h3 := ifLt_spec rC rM rF1 rF2 rP1 _ .skip (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                ρ3 ρ3 ρ3 (177 * wA n + 177 * wB n + 427 * wC n + 152) 0 (encodeQuantumGates ((ExcGen.ccz a b c).emit (m := mF n) 0)) [] hF1 hF2 hP1
                (fun hcLt => by
                  rw [hC3v, hM3] at hcLt
                  have h4 := ifNe_spec rA rC rF1 rF2 rP1 _ .skip (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                    ρ3 ρ3 ρ3 (133 * wA n + 177 * wB n + 383 * wC n + 120) 0 (encodeQuantumGates ((ExcGen.ccz a b c).emit (m := mF n) 0)) [] hF1 hF2 hP1
                    (fun hne1 => by
                      rw [hA3, hC3v] at hne1
                      have hf1' : (⟨wA n, haLt⟩ : Fin (mF n)) ≠ ⟨wC n, hcLt⟩ := fun e => hne1 (by injection e)
                      have h5 := ifNe_spec rB rC rF1 rF2 rP1 _ .skip (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                        ρ3 ρ3 ρ3 (133 * wA n + 133 * wB n + 339 * wC n + 88) 0 (encodeQuantumGates ((ExcGen.ccz a b c).emit (m := mF n) 0)) [] hF1 hF2 hP1
                        (fun hne2 => by
                          rw [hB3, hC3v] at hne2
                          have hf2' : (⟨wB n, hbLt⟩ : Fin (mF n)) ≠ ⟨wC n, hcLt⟩ := fun e => hne2 (by injection e)
                          have g1 := emitQH_spec (w := []) (m := mF n) rC rY rQ rBt rT (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ρ3 0 hY3 hQ3 hBt3 hT3 ⟨wC n, hcLt⟩ hC3v
                          have g2 := emitQToffoli_spec (w := []) (m := mF n) rA rB rC rY rQ rBt rT (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ρ3 0 hY3 hQ3 hBt3 hT3 ⟨wA n, haLt⟩ ⟨wB n, hbLt⟩ ⟨wC n, hcLt⟩ hf1' hf2' hA3 hB3 hC3v
                          refine ((g1.seq (g2.seq g1)).mono (by dsimp only; omega)).out ?_
                          simp only [ExcGen.emit, finWire, wA, wB, wC, haLt, hbLt, hcLt, ↓reduceDIte]
                          rw [dif_pos ⟨hf1', hf2'⟩]; simp [ExcitationCore.ExcOp.gates, encodeQuantumGates, encodeQuantumGate, List.append_assoc])
                        (fun _ => Runs.skip ρ3 0)
                      simp only [ite_self, hB3, hC3v] at h5
                      refine (h5.mono (by omega)).out ?_
                      by_cases hne2 : wB n = wC n
                      · have hne2' : ¬ (wB n ≠ wC n) := fun h => h hne2
                        have hcond : ¬ ((⟨wA n, haLt⟩ : Fin (mF n)) ≠ ⟨wC n, hcLt⟩ ∧ (⟨wB n, hbLt⟩ : Fin (mF n)) ≠ ⟨wC n, hcLt⟩) := fun h => h.2 (Fin.ext hne2)
                        simp only [hne2', ↓reduceIte, ExcGen.emit, finWire, wA, wB, wC, haLt, hbLt, hcLt, ↓reduceDIte]
                        rw [dif_neg hcond]; rfl
                      · rw [if_pos hne2])
                    (fun _ => Runs.skip ρ3 0)
                  simp only [ite_self, hA3, hC3v] at h4
                  refine (h4.mono (by omega)).out ?_
                  by_cases hne1 : wA n = wC n
                  · have hne1' : ¬ (wA n ≠ wC n) := fun h => h hne1
                    have hcond : ¬ ((⟨wA n, haLt⟩ : Fin (mF n)) ≠ ⟨wC n, hcLt⟩ ∧ (⟨wB n, hbLt⟩ : Fin (mF n)) ≠ ⟨wC n, hcLt⟩) := fun h => h.1 (Fin.ext hne1)
                    simp only [hne1', ↓reduceIte, ExcGen.emit, finWire, wA, wB, wC, haLt, hbLt, hcLt, ↓reduceDIte]
                    rw [dif_neg hcond]; rfl
                  · rw [if_pos hne1])
                (fun _ => Runs.skip ρ3 0)
              simp only [ite_self, hC3v, hM3] at h3
              refine (h3.mono (by omega)).out ?_
              by_cases hcLt : wC n < mF n
              · simp only [hcLt, ↓reduceIte]
              · simp only [hcLt, ↓reduceIte, ExcGen.emit, finWire, wA, wB, wC, haLt, hbLt, ↓reduceDIte, encodeQuantumGates])
            (fun _ => Runs.skip ρ3 0)
          simp only [ite_self, hB3, hM3] at h2
          refine (h2.mono (by omega)).out ?_
          by_cases hbLt : wB n < mF n
          · simp only [hbLt, ↓reduceIte]
          · simp only [hbLt, ↓reduceIte, ExcGen.emit, finWire, wA, wB, haLt, ↓reduceDIte, encodeQuantumGates])
        (fun _ => Runs.skip ρ3 0)
      simp only [ite_self, hA3, hM3] at h1
      refine (h1.mono (by omega)).out ?_
      by_cases haLt : wA n < mF n
      · simp only [haLt, ↓reduceIte]
      · simp only [haLt, ↓reduceIte, ExcGen.emit, finWire, wA, ↓reduceDIte, encodeQuantumGates]
    have s5 := clear_spec (w := []) rC ρ3 0
    rw [setR_clear_restore ρ2 rC _ (by dsimp only [ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact hc)] at s5
    have s6 := clear_spec (w := []) rB ρ2 0
    rw [setR_clear_restore ρ1 rB _ (by dsimp only [ρ1]; rw [setR_other _ _ (by decide), hb])] at s6
    have s7 := clear_spec (w := []) rA ρ1 0
    rw [setR_clear_restore ρ rA _ ha] at s7
    have hA1 : ρ1 rA = wA n := setR_same _ _ _
    have hB2 : ρ2 rB = wB n := setR_same _ _ _
    exact ((s1.seq (s2.seq (s3.seq (s4.seq (s5.seq (s6.seq s7)))))).mono (by simp only [cost]; omega)).out (by simp)
  | swap a b =>
    rcases evalWireRM_spec a rA (by decide) (by decide) (by decide) (by decide) (by decide) hm h0 with ⟨C1, hC1P, hC1⟩
    rcases evalWireRM_spec b rB (by decide) (by decide) (by decide) (by decide) (by decide) hm h0 with ⟨C2, hC2P, hC2⟩
    let wA := fun n => a.eval (mF n) 0
    let wB := fun n => b.eval (mF n) 0
    have hwAP : PolyBounded wA := eval_wire_poly a hm h0
    have hwBP : PolyBounded wB := eval_wire_poly b hm h0
    let cost := fun n => C1 n + C2 n + (42 * mF n + 400 * wA n + 400 * wB n + 150) + (6 * wB n + 2) + (6 * wA n + 2)
    have hCostP : PolyBounded cost :=
      poly_add (poly_add (poly_add (poly_add hC1P hC2P)
        (poly_add (poly_add (poly_add (poly_mul (poly_const 42) hm) (poly_mul (poly_const 400) hwAP))
          (poly_mul (poly_const 400) hwBP)) (poly_const 150)))
        (poly_add (poly_mul (poly_const 6) hwBP) (poly_const 2)))
        (poly_add (poly_mul (poly_const 6) hwAP) (poly_const 2))
    refine ⟨cost, hCostP, fun n ρ hM hI hcs => ?_⟩
    rcases hcs with ⟨_, _, _, _, ha, hb, _, hf1, hf2, hy, hq, hbt, ht, hp1, hp2, hp3, _, _⟩
    have s1 := hC1 n ρ hM (by omega) ha hp1 hp2 hp3
    rw [hI] at s1
    set ρ1 := setR ρ rA (wA n)
    have hI1 : ρ1 rI = 0 := by dsimp only [ρ1]; rw [setR_other _ _ (by decide), hI]
    have s2 := hC2 n ρ1 (by dsimp only [ρ1]; rw [setR_other _ _ (by decide), hM]) (by omega)
      (by dsimp only [ρ1]; rw [setR_other _ _ (by decide), hb])
      (by dsimp only [ρ1]; rw [setR_other _ _ (by decide), hp1])
      (by dsimp only [ρ1]; rw [setR_other _ _ (by decide), hp2])
      (by dsimp only [ρ1]; rw [setR_other _ _ (by decide), hp3])
    rw [hI1] at s2
    set ρ2 := setR ρ1 rB (wB n)
    have hM2 : ρ2 rM = mF n := by dsimp only [ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact hM
    have hA2 : ρ2 rA = wA n := by dsimp only [ρ2, ρ1]; rw [setR_other _ _ (by decide), setR_same]
    have hB2 : ρ2 rB = wB n := setR_same _ _ _
    have hF1 : ρ2 rF1 = 0 := by dsimp only [ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact hf1
    have hF2 : ρ2 rF2 = 0 := by dsimp only [ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact hf2
    have hP1 : ρ2 rP1 = 0 := by dsimp only [ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact hp1
    have hY2 : ρ2 rY = 0 := by dsimp only [ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact hy
    have hQ2 : ρ2 rQ = 0 := by dsimp only [ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact hq
    have hBt2 : ρ2 rBt = 0 := by dsimp only [ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact hbt
    have hT2 : ρ2 rT = 0 := by dsimp only [ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact ht
    have s3 : Runs [] (ifLt rA rM rF1 rF2 rP1 (ifLt rB rM rF1 rF2 rP1 (ifNe rA rB rF1 rF2 rP1
        (.seq (emitQCNOT rA rB rY rQ rBt rT) (.seq (emitQCNOT rB rA rY rQ rBt rT) (emitQCNOT rA rB rY rQ rBt rT))) .skip) .skip) .skip)
        ρ2 0 ρ2 0 (42 * mF n + 400 * wA n + 400 * wB n + 150)
        (encodeQuantumGates ((ExcGen.swap a b).emit (m := mF n) 0)) := by
      have h1 := ifLt_spec rA rM rF1 rF2 rP1 _ .skip (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        ρ2 ρ2 ρ2 (21 * mF n + 377 * wA n + 377 * wB n + 134) 0 (encodeQuantumGates ((ExcGen.swap a b).emit (m := mF n) 0)) [] hF1 hF2 hP1
        (fun haLt => by
          rw [hA2, hM2] at haLt
          have h2 := ifLt_spec rB rM rF1 rF2 rP1 _ .skip (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            ρ2 ρ2 ρ2 (354 * wA n + 354 * wB n + 118) 0 (encodeQuantumGates ((ExcGen.swap a b).emit (m := mF n) 0)) [] hF1 hF2 hP1
            (fun hbLt => by
              rw [hB2, hM2] at hbLt
              have h3 := ifNe_spec rA rB rF1 rF2 rP1 _ .skip (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                ρ2 ρ2 ρ2 (310 * wA n + 310 * wB n + 86) 0 (encodeQuantumGates ((ExcGen.swap a b).emit (m := mF n) 0)) [] hF1 hF2 hP1
                (fun hne => by
                  rw [hA2, hB2] at hne
                  have hfin : (⟨wA n, haLt⟩ : Fin (mF n)) ≠ ⟨wB n, hbLt⟩ := fun e => hne (by injection e)
                  have g1 := emitQCNOT_spec (w := []) (m := mF n) rA rB rY rQ rBt rT (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ρ2 0 hY2 hQ2 hBt2 hT2 ⟨wA n, haLt⟩ ⟨wB n, hbLt⟩ hfin hA2 hB2
                  have g2 := emitQCNOT_spec (w := []) (m := mF n) rB rA rY rQ rBt rT (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ρ2 0 hY2 hQ2 hBt2 hT2 ⟨wB n, hbLt⟩ ⟨wA n, haLt⟩ hfin.symm hB2 hA2
                  refine ((g1.seq (g2.seq g1)).mono (by dsimp only; omega)).out ?_
                  simp only [ExcGen.emit, finWire, wA, wB, haLt, hbLt, ↓reduceDIte]
                  rw [dif_pos hfin]; simp [ExcitationCore.ExcOp.gates, encodeQuantumGates, encodeQuantumGate, List.append_assoc])
                (fun _ => Runs.skip ρ2 0)
              simp only [ite_self, hA2, hB2] at h3
              refine (h3.mono (by omega)).out ?_
              by_cases hne : wA n = wB n
              · have hne' : ¬ (wA n ≠ wB n) := fun h => h hne
                have hf : ¬ ((⟨wA n, haLt⟩ : Fin (mF n)) ≠ ⟨wB n, hbLt⟩) := fun h => h (Fin.ext hne)
                simp only [hne', ↓reduceIte, ExcGen.emit, finWire, wA, wB, haLt, hbLt, ↓reduceDIte]
                rw [dif_neg hf]; rfl
              · rw [if_pos hne])
            (fun _ => Runs.skip ρ2 0)
          simp only [ite_self, hB2, hM2] at h2
          refine (h2.mono (by omega)).out ?_
          by_cases hbLt : wB n < mF n
          · simp only [hbLt, ↓reduceIte]
          · simp only [hbLt, ↓reduceIte, ExcGen.emit, finWire, wA, wB, haLt, ↓reduceDIte, encodeQuantumGates])
        (fun _ => Runs.skip ρ2 0)
      simp only [ite_self, hA2, hM2] at h1
      refine (h1.mono (by omega)).out ?_
      by_cases haLt : wA n < mF n
      · simp only [haLt, ↓reduceIte]
      · simp only [haLt, ↓reduceIte, ExcGen.emit, finWire, wA, ↓reduceDIte, encodeQuantumGates]
    have s4 := clear_spec (w := []) rB ρ2 0
    rw [setR_clear_restore ρ1 rB _ (by dsimp only [ρ1]; rw [setR_other _ _ (by decide), hb])] at s4
    have s5 := clear_spec (w := []) rA ρ1 0
    rw [setR_clear_restore ρ rA _ ha] at s5
    have hA1 : ρ1 rA = wA n := setR_same _ _ _
    exact ((s1.seq (s2.seq (s3.seq (s4.seq s5)))).mono (by simp only [cost]; omega)).out (by simp)

private def emitExcListRM : List ExcGen → Stmt K
  | [] => .skip
  | op :: ops => .seq (emitExcRM op) (emitExcListRM ops)

private theorem emitExcListRM_spec (ops : List ExcGen) {mF : Nat → Nat} (hm : PolyBounded mF) :
    ∃ cost : Nat → Nat, PolyBounded cost ∧
      ∀ (n : Nat) (ρ : Regs K), ρ rM = mF n → ρ rI = 0 → CleanScratch ρ →
        Runs [] (emitExcListRM ops) ρ 0 ρ 0 (cost n)
          (encodeQuantumGates (ops.flatMap (ExcGen.emit (m := mF n) 0))) := by
  induction ops with
  | nil => exact ⟨fun _ => 0, poly_const 0, fun _ ρ _ _ _ => Runs.skip ρ 0⟩
  | cons op ops ih =>
    rcases emitExcRM_spec op hm with ⟨C1, hC1P, hC1⟩
    rcases ih with ⟨C2, hC2P, hC2⟩
    refine ⟨fun n => C1 n + C2 n, poly_add hC1P hC2P, fun n ρ hM hI hcs => ?_⟩
    exact ((hC1 n ρ hM hI hcs).seq (hC2 n ρ hM hI hcs)).out
      (by simp [List.flatMap_cons, encodeQuantumGates_append])

private def emitSymRM : SymGen → Stmt K
  | .symAllX => emitSymAllX
  | .symAllZ => emitSymAllZ
  | .symAllH => emitSymAllH
  | .symAllCZ => emitSymAllCZ
  | .symAllCCZ => emitSymAllCCZ

private theorem emitSymRM_spec (op : SymGen) {mF : Nat → Nat} (hm : PolyBounded mF) :
    ∃ cost : Nat → Nat, PolyBounded cost ∧
      ∀ (n : Nat) (ρ : Regs K), ρ rM = mF n → LoopReady ρ →
        Runs [] (emitSymRM op) ρ 0 ρ 0 (cost n)
          (encodeQuantumGates (op.emit (m := mF n))) := by
  cases op with
  | symAllX =>
    refine ⟨fun n => mF n * (96 * mF n + 17) + 21 * mF n + 8, ?_, fun n ρ hM hlr => emitSymAllX_spec ρ hM hlr⟩
    exact poly_add (poly_add (poly_mul hm (poly_add (poly_mul (poly_const 96) hm) (poly_const 17))) (poly_mul (poly_const 21) hm)) (poly_const 8)
  | symAllH =>
    refine ⟨fun n => mF n * (96 * mF n + 17) + 21 * mF n + 8, ?_, fun n ρ hM hlr => emitSymAllH_spec ρ hM hlr⟩
    exact poly_add (poly_add (poly_mul hm (poly_add (poly_mul (poly_const 96) hm) (poly_const 17))) (poly_mul (poly_const 21) hm)) (poly_const 8)
  | symAllZ =>
    refine ⟨fun n => mF n * (288 * mF n + 37) + 21 * mF n + 8, ?_, fun n ρ hM hlr => emitSymAllZ_spec ρ hM hlr⟩
    exact poly_add (poly_add (poly_mul hm (poly_add (poly_mul (poly_const 288) hm) (poly_const 37))) (poly_mul (poly_const 21) hm)) (poly_const 8)
  | symAllCZ =>
    refine ⟨fun n => mF n * (mF n * (384 * mF n + 46) + 80 * mF n + 50) + 21 * mF n + 10, ?_, fun n ρ hM hlr => emitSymAllCZ_spec ρ hM hlr⟩
    exact poly_add (poly_add (poly_mul hm (poly_add (poly_add (poly_mul hm (poly_add (poly_mul (poly_const 384) hm) (poly_const 46))) (poly_mul (poly_const 80) hm)) (poly_const 50))) (poly_mul (poly_const 21) hm)) (poly_const 10)
  | symAllCCZ =>
    refine ⟨fun n => mF n * (mF n * (mF n * (480 * mF n + 55) + 80 * mF n + 50) + 80 * mF n + 50) + 21 * mF n + 10, ?_, fun n ρ hM hlr => emitSymAllCCZ_spec ρ hM hlr⟩
    exact poly_add (poly_add (poly_mul hm (poly_add (poly_add (poly_mul hm (poly_add (poly_add (poly_mul hm (poly_add (poly_mul (poly_const 480) hm) (poly_const 55))) (poly_mul (poly_const 80) hm)) (poly_const 50))) (poly_mul (poly_const 80) hm)) (poly_const 50))) (poly_mul (poly_const 21) hm)) (poly_const 10)

private def emitSymListRM : List SymGen → Stmt K
  | [] => .skip
  | op :: ops => .seq (emitSymRM op) (emitSymListRM ops)

private theorem emitSymListRM_spec (ops : List SymGen) {mF : Nat → Nat} (hm : PolyBounded mF) :
    ∃ cost : Nat → Nat, PolyBounded cost ∧
      ∀ (n : Nat) (ρ : Regs K), ρ rM = mF n → LoopReady ρ →
        Runs [] (emitSymListRM ops) ρ 0 ρ 0 (cost n)
          (encodeQuantumGates (ops.flatMap (SymGen.emit (m := mF n)))) := by
  induction ops with
  | nil => exact ⟨fun _ => 0, poly_const 0, fun _ ρ _ _ => Runs.skip ρ 0⟩
  | cons op ops ih =>
    rcases emitSymRM_spec op hm with ⟨C1, hC1P, hC1⟩
    rcases ih with ⟨C2, hC2P, hC2⟩
    refine ⟨fun n => C1 n + C2 n, poly_add hC1P hC2P, fun n ρ hM hlr => ?_⟩
    exact ((hC1 n ρ hM hlr).seq (hC2 n ρ hM hlr)).out
      (by simp [List.flatMap_cons, encodeQuantumGates_append])

private def emitLoopRM (iters : PolySpec) (bodyRM : Stmt K) : Stmt K :=
  .seq (evalPolyRaw iters.coeff iters.degree iters.minConst rN rCn rP1 rP2 rP3)
  (.seq (forN rI rCn bodyRM) (clear rI))

private theorem emitLoopRM_spec (iters : PolySpec) (bodyRM : Stmt K) {mF : Nat → Nat}
    (O : (n i : Nat) → List OutSym) (Cbody : Nat → Nat) (hCB : PolyBounded Cbody)
    (hbody : ∀ (n : Nat) (ρ : Regs K), ρ rM = mF n → ρ rI ≤ iters.eval n → CleanScratch ρ →
      Runs [] bodyRM ρ 0 ρ 0 (Cbody n) (O n (ρ rI))) :
    ∃ cost : Nat → Nat, PolyBounded cost ∧
      ∀ (n : Nat) (ρ : Regs K), ρ rN = n → ρ rM = mF n → LoopReady ρ →
        Runs [] (emitLoopRM iters bodyRM) ρ 0 ρ 0 (cost n)
          ((List.range (iters.eval n)).flatMap (O n)) := by
  rcases evalPolyRaw_spec iters.coeff iters.degree iters.minConst rN rCn rP1 rP2 rP3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    with ⟨Cpoly, hCpolyP, hPoly⟩
  have hItP : PolyBounded iters.eval := iters.eval_polyBounded
  let cost := fun n => Cpoly n + (iters.eval n * (Cbody n + 7) + 2) + (6 * iters.eval n + 2)
  have hCostP : PolyBounded cost :=
    poly_add (poly_add hCpolyP (poly_add (poly_mul hItP (poly_add hCB (poly_const 7))) (poly_const 2)))
      (poly_add (poly_mul (poly_const 6) hItP) (poly_const 2))
  refine ⟨cost, hCostP, fun n ρ hN hM hlr => ?_⟩
  rcases hlr with ⟨hI, hCn, hcs⟩
  have hcs' := hcs
  rcases hcs' with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hp1, hp2, hp3, _, _⟩
  have s1 := hPoly ρ hCn hp1 hp2 hp3
  rw [hN] at s1
  change Runs [] _ ρ 0 (setR ρ rCn (iters.eval n)) 0 (Cpoly n) [] at s1
  have hinit : setR ρ rCn (iters.eval n) = setR (setR ρ rI 0) rCn (iters.eval n) := by
    rw [← hI, setR_self]
  rw [hinit] at s1
  have s2 := forN_spec (w := []) rI rCn (by decide) bodyRM (Cbody n) (iters.eval n) ρ 0 (O n)
    (fun i hi => by
      set σ := setR (setR ρ rI i) rCn (iters.eval n - i)
      have hσM : σ rM = mF n := by dsimp only [σ]; repeat rw [setR_other _ _ (by decide)]; exact hM
      have hσI : σ rI = i := by dsimp only [σ]; rw [setR_other _ _ (by decide), setR_same]
      have hσcs : CleanScratch σ := by
        rcases hcs with ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18⟩
        refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> (dsimp only [σ]; repeat rw [setR_other _ _ (by decide)]; assumption)
      have hb := hbody n σ hσM (by rw [hσI]; omega) hσcs
      rw [hσI] at hb; exact hb)
  have s3 := clear_spec (w := []) rI (setR (setR ρ rI (iters.eval n)) rCn 0) 0
  have hI3 : (setR (setR ρ rI (iters.eval n)) rCn 0) rI = iters.eval n := by
    rw [setR_other _ _ (by decide), setR_same]
  rw [hI3] at s3
  rw [setR_loop_restore ρ rI rCn (iters.eval n) hI hCn] at s3
  exact ((s1.seq (s2.seq s3)).mono (by dsimp only [cost]; omega)).out (by simp)

private def emitBlockRM : GenBlock → Stmt K
  | .matchgateLoop iters ops => emitLoopRM iters (emitMatchgateListRM ops)
  | .windowedLoop iters _ _ body => emitLoopRM iters (emitRawListRM body)
  | .stabSplitLoop iters ws body =>
      .seq (emitRawListRM (ws.map (fun w => RawGateGen.h (.const w)))) (emitLoopRM iters (emitRawListRM body))
  | .symSeq ops => emitSymListRM ops
  | .excSeq ops => emitExcListRM ops
  | .rawLoop iters body => emitLoopRM iters (emitRawListRM body)

private theorem emitBlockRM_spec (blk : GenBlock) {mF : Nat → Nat} (hm : PolyBounded mF) :
    ∃ cost : Nat → Nat, PolyBounded cost ∧
      ∀ (n : Nat) (ρ : Regs K), ρ rN = n → ρ rM = mF n → LoopReady ρ →
        Runs [] (emitBlockRM blk) ρ 0 ρ 0 (cost n)
          (encodeQuantumGates (blk.emit (m := mF n) n)) := by
  cases blk with
  | matchgateLoop iters ops =>
    rcases emitMatchgateListRM_spec ops hm iters.eval_polyBounded with ⟨Cb, hCbP, hCb⟩
    rcases emitLoopRM_spec iters (emitMatchgateListRM ops) (mF := mF)
      (fun n i => encodeQuantumGates (ops.flatMap fun op => MatchgateCore.opsGates (op.toOps (m := mF n) i)))
      Cb hCbP hCb with ⟨C, hCP, hC⟩
    exact ⟨C, hCP, fun n ρ hN hM hlr => (hC n ρ hN hM hlr).out (by simp [GenBlock.emit, encodeQuantumGates_flatMap])⟩
  | windowedLoop iters _ _ body =>
    rcases emitRawListRM_spec body hm iters.eval_polyBounded with ⟨Cb, hCbP, hCb⟩
    rcases emitLoopRM_spec iters (emitRawListRM body) (mF := mF)
      (fun n i => encodeQuantumGates (body.flatMap (RawGateGen.emit (m := mF n) i)))
      Cb hCbP hCb with ⟨C, hCP, hC⟩
    exact ⟨C, hCP, fun n ρ hN hM hlr => (hC n ρ hN hM hlr).out (by simp [GenBlock.emit, encodeQuantumGates_flatMap])⟩
  | stabSplitLoop iters ws body =>
    rcases emitRawListRM_spec (ws.map (fun w => RawGateGen.h (.const w))) hm (poly_const 0) with ⟨Cpre, hCpreP, hCpre⟩
    rcases emitRawListRM_spec body hm iters.eval_polyBounded with ⟨Cb, hCbP, hCb⟩
    rcases emitLoopRM_spec iters (emitRawListRM body) (mF := mF)
      (fun n i => encodeQuantumGates (body.flatMap (RawGateGen.emit (m := mF n) i)))
      Cb hCbP hCb with ⟨Clp, hClpP, hClp⟩
    refine ⟨fun n => Cpre n + Clp n, poly_add hCpreP hClpP, fun n ρ hN hM hlr => ?_⟩
    have s1 := hCpre n ρ hM (Nat.le_of_eq hlr.1) hlr.2.2
    rw [hlr.1] at s1
    have s2 := hClp n ρ hN hM hlr
    refine (s1.seq s2).out ?_
    simp [GenBlock.emit, encodeQuantumGates_append, encodeQuantumGates_flatMap, List.flatMap_map]
  | symSeq ops =>
    rcases emitSymListRM_spec ops hm with ⟨C, hCP, hC⟩
    exact ⟨C, hCP, fun n ρ _ hM hlr => (hC n ρ hM hlr).out (by simp [GenBlock.emit])⟩
  | excSeq ops =>
    rcases emitExcListRM_spec ops hm with ⟨C, hCP, hC⟩
    exact ⟨C, hCP, fun n ρ _ hM hlr => (hC n ρ hM hlr.1 hlr.2.2).out (by simp [GenBlock.emit])⟩
  | rawLoop iters body =>
    rcases emitRawListRM_spec body hm iters.eval_polyBounded with ⟨Cb, hCbP, hCb⟩
    rcases emitLoopRM_spec iters (emitRawListRM body) (mF := mF)
      (fun n i => encodeQuantumGates (body.flatMap (RawGateGen.emit (m := mF n) i)))
      Cb hCbP hCb with ⟨C, hCP, hC⟩
    exact ⟨C, hCP, fun n ρ hN hM hlr => (hC n ρ hN hM hlr).out (by simp [GenBlock.emit, encodeQuantumGates_flatMap])⟩

private def emitBlocksRM : List GenBlock → Stmt K
  | [] => .skip
  | b :: bs => .seq (emitBlockRM b) (emitBlocksRM bs)

private theorem emitBlocksRM_spec (blks : List GenBlock) {mF : Nat → Nat} (hm : PolyBounded mF) :
    ∃ cost : Nat → Nat, PolyBounded cost ∧
      ∀ (n : Nat) (ρ : Regs K), ρ rN = n → ρ rM = mF n → LoopReady ρ →
        Runs [] (emitBlocksRM blks) ρ 0 ρ 0 (cost n)
          (encodeQuantumGates (blks.flatMap (GenBlock.emit (m := mF n) n))) := by
  induction blks with
  | nil => exact ⟨fun _ => 0, poly_const 0, fun _ ρ _ _ _ => Runs.skip ρ 0⟩
  | cons b bs ih =>
    rcases emitBlockRM_spec b hm with ⟨C1, hC1P, hC1⟩
    rcases ih with ⟨C2, hC2P, hC2⟩
    refine ⟨fun n => C1 n + C2 n, poly_add hC1P hC2P, fun n ρ hN hM hlr => ?_⟩
    exact ((hC1 n ρ hN hM hlr).seq (hC2 n ρ hN hM hlr)).out
      (by simp [List.flatMap_cons, encodeQuantumGates_append])

private def emitGenFamRM (d : GenFam) : Stmt K :=
  .seq (evalPolyRaw d.ancSpec.coeff d.ancSpec.degree d.ancSpec.minConst rN rAnc rP1 rP2 rP3)
  (.seq (copy rN rM rP1)
  (.seq (copy rAnc rM rP1)
  (.seq (.ifZ rM (.seq (.inc rAnc) (.inc rM)) .skip)
  (.seq (evalWireRM d.outputExpr rOut)
  (.seq (ifLt rOut rM rF1 rF2 rP1 .skip (clear rOut))
  (.seq (emitQHeader rAnc rOut rY rQ rBt rT)
        (emitBlocksRM d.blocks)))))))

end GenFamEmitter

/-- **PROVED (sorry-free):** Every `GenFam` evaluates to a `PUniformQuantum` family via
    the concrete 24-register counter-machine emitter `emitGenFamRM` and `PvsBQP.Stage4.PolySize.polyTime_of_rm`. -/
theorem GenFam.eval_pUniform (d : GenFam) : PUniformQuantum d.eval := by
  open PvsBQP.RM (Stmt Regs Runs setR setR_same setR_other setR_setR setR_self copy copy_spec clear clear_spec incs incs_spec forN forN_spec regs0) in
  open PvsBQP.Stage4.RMEmit PvsBQP.FalsifierDSL.GenFamRM in
  unfold PUniformQuantum
  let mF : Nat → Nat := fun n => n + d.actualAncillas n
  have hAncP : PolyBounded d.actualAncillas :=
    poly_le (fun n => by unfold GenFam.actualAncillas; split <;> omega)
      (poly_add d.ancSpec.eval_polyBounded (poly_const 1))
  have hmP : PolyBounded mF := poly_add poly_id hAncP
  rcases evalPolyRaw_spec d.ancSpec.coeff d.ancSpec.degree d.ancSpec.minConst rN rAnc rP1 rP2 rP3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    with ⟨CpAnc, hCpAncP, hPolyAnc⟩
  rcases evalWireRM_spec d.outputExpr rOut (by decide) (by decide) (by decide) (by decide) (by decide)
    hmP (poly_const 0) with ⟨CwOut, hCwOutP, hWireOut⟩
  rcases emitBlocksRM_spec d.blocks hmP with ⟨Cblks, hCblksP, hBlks⟩
  let rawOut := fun n => d.outputExpr.eval (mF n) 0
  have hRawOutP : PolyBounded rawOut := eval_wire_poly d.outputExpr hmP (poly_const 0)
  let totalCost := fun n =>
    CpAnc n + (15 * n + 4) + (15 * d.ancSpec.eval n + 4) + 6 + CwOut n +
    (21 * mF n + 23 * rawOut n + 16 + (6 * rawOut n + 2)) +
    (96 * d.actualAncillas n + 96 * (d.eval n).output.val + 18) + Cblks n
  have hTotalP : PolyBounded totalCost := by
    have hOutValP : PolyBounded (fun n => (d.eval n).output.val) :=
      poly_le (fun n => Nat.le_of_lt (d.eval n).output.isLt) hmP
    exact poly_add (poly_add (poly_add (poly_add (poly_add (poly_add (poly_add hCpAncP
      (poly_add (poly_mul (poly_const 15) poly_id) (poly_const 4)))
      (poly_add (poly_mul (poly_const 15) d.ancSpec.eval_polyBounded) (poly_const 4)))
      (poly_const 6)) hCwOutP)
      (poly_add (poly_add (poly_add (poly_mul (poly_const 21) hmP) (poly_mul (poly_const 23) hRawOutP)) (poly_const 16))
        (poly_add (poly_mul (poly_const 6) hRawOutP) (poly_const 2))))
      (poly_add (poly_add (poly_mul (poly_const 96) hAncP) (poly_mul (poly_const 96) hOutValP)) (poly_const 18))) hCblksP
  refine PvsBQP.Stage4.PolySize.polyTime_of_rm (emitGenFamRM d)
    (fun n => encodeQuantumCircuit (d.eval n)) totalCost hTotalP (fun n => ?_)
  set ρ0 := regs0 K n
  have h0N : ρ0 rN = n := rfl
  have h0z : ∀ r : Rg, r ≠ rN → ρ0 r = 0 := fun r hr => by
    simp only [ρ0, regs0]; split
    · exfalso; exact hr (Fin.ext ‹_›)
    · rfl
  have s1 := hPolyAnc ρ0 (h0z rAnc (by decide)) (h0z rP1 (by decide)) (h0z rP2 (by decide)) (h0z rP3 (by decide))
  rw [h0N] at s1
  change Runs [] _ ρ0 0 (setR ρ0 rAnc (d.ancSpec.eval n)) 0 (CpAnc n) [] at s1
  set ρ1 := setR ρ0 rAnc (d.ancSpec.eval n)
  have s2 := copy_spec (w := []) rN rM rP1 (by decide) (by decide) (by decide) ρ1 0
    (by dsimp only [ρ1]; rw [setR_other _ _ (by decide), h0z rP1 (by decide)])
  have hρ1N : ρ1 rN = n := by dsimp only [ρ1]; rw [setR_other _ _ (by decide), h0N]
  have hρ1M : ρ1 rM = 0 := by dsimp only [ρ1]; rw [setR_other _ _ (by decide), h0z rM (by decide)]
  rw [hρ1N, hρ1M, Nat.zero_add] at s2
  set ρ2 := setR ρ1 rM n
  have s3 := copy_spec (w := []) rAnc rM rP1 (by decide) (by decide) (by decide) ρ2 0
    (by dsimp only [ρ2, ρ1]; repeat rw [setR_other _ _ (by decide)]; exact h0z rP1 (by decide))
  have hρ2Anc : ρ2 rAnc = d.ancSpec.eval n := by dsimp only [ρ2, ρ1]; rw [setR_other _ _ (by decide), setR_same]
  have hρ2M : ρ2 rM = n := setR_same _ _ _
  rw [hρ2Anc, hρ2M] at s3
  set ρ3 := setR ρ2 rM (n + d.ancSpec.eval n)
  set ρ4 := setR (setR ρ0 rAnc (d.actualAncillas n)) rM (mF n)
  have s4 : Runs [] (.ifZ rM (.seq (.inc rAnc) (.inc rM)) .skip) ρ3 0 ρ4 0 6 [] := by
    by_cases hz : n + d.ancSpec.eval n = 0
    · have hn0 : n = 0 := by omega
      have ha0 : d.ancSpec.eval n = 0 := by omega
      have ha0' : d.ancSpec.eval 0 = 0 := hn0 ▸ ha0
      have h3M : ρ3 rM = 0 := by dsimp only [ρ3]; rw [setR_same, hz]
      have hi1 := Runs.inc (w := []) rAnc ρ3 0
      have hi2 := Runs.inc (w := []) rM (setR ρ3 rAnc (ρ3 rAnc + 1)) 0
      have heq : setR (setR ρ3 rAnc (ρ3 rAnc + 1)) rM (setR ρ3 rAnc (ρ3 rAnc + 1) rM + 1) = ρ4 := by
        funext r
        by_cases h1 : r = rM
        · subst h1
          have h4m : ρ4 rM = 1 := by simp [ρ4, mF, GenFam.actualAncillas, hn0, ha0', setR_same]
          simp [setR_same, setR_other _ _ (by decide : rM ≠ rAnc), h3M, h4m]
        · by_cases h2 : r = rAnc
          · subst h2
            have h3a : ρ3 rAnc = 0 := by simp [ρ3, ρ2, ρ1, setR_other _ _ h1, setR_same, ha0]
            have h4a : ρ4 rAnc = 1 := by simp [ρ4, GenFam.actualAncillas, hn0, ha0', setR_other _ _ h1, setR_same]
            simp [setR_other _ _ h1, setR_same, h3a, h4a]
          · simp [ρ4, ρ3, ρ2, ρ1, setR_other _ _ h1, setR_other _ _ h2]
      rw [heq] at hi2
      exact ((Runs.ifZT (w := []) (b := .skip) h3M (hi1.seq hi2)).mono (by decide)).out (by simp)
    · have hnboth : ¬ (n = 0 ∧ d.ancSpec.eval n = 0) := by omega
      have h3M : ρ3 rM ≠ 0 := by dsimp only [ρ3]; rw [setR_same]; exact hz
      have heq : ρ3 = ρ4 := by
        funext r
        by_cases h1 : r = rM
        · subst h1; simp [ρ4, ρ3, mF, GenFam.actualAncillas, hnboth, setR_same]
        · by_cases h2 : r = rAnc
          · subst h2; simp [ρ4, ρ3, ρ2, ρ1, GenFam.actualAncillas, hnboth, setR_other _ _ h1, setR_same]
          · simp [ρ4, ρ3, ρ2, ρ1, setR_other _ _ h1, setR_other _ _ h2]
      rw [← heq]
      exact (Runs.ifZF (w := []) (a := .seq (.inc rAnc) (.inc rM)) h3M (Runs.skip ρ3 0)).mono (by omega)
  have h4z : ∀ r : Rg, r ≠ rN → r ≠ rAnc → r ≠ rM → ρ4 r = 0 := fun r h1 h2 h3 => by
    dsimp only [ρ4]; rw [setR_other _ _ h3, setR_other _ _ h2]; exact h0z r h1
  have h4M : ρ4 rM = mF n := setR_same _ _ _
  have h4I : ρ4 rI = 0 := h4z rI (by decide) (by decide) (by decide)
  have s5 := hWireOut n ρ4 h4M (by omega) (h4z rOut (by decide) (by decide) (by decide))
    (h4z rP1 (by decide) (by decide) (by decide)) (h4z rP2 (by decide) (by decide) (by decide)) (h4z rP3 (by decide) (by decide) (by decide))
  rw [h4I] at s5
  set ρ5 := setR ρ4 rOut (rawOut n)
  set ρ6 := setR ρ4 rOut (d.eval n).output.val
  have s6 : Runs [] (ifLt rOut rM rF1 rF2 rP1 .skip (clear rOut)) ρ5 0 ρ6 0
      (21 * mF n + 23 * rawOut n + 16 + (6 * rawOut n + 2)) [] := by
    have h5M : ρ5 rM = mF n := by dsimp only [ρ5]; rw [setR_other _ _ (by decide), h4M]
    have h5Out : ρ5 rOut = rawOut n := setR_same _ _ _
    have hlt := ifLt_spec rOut rM rF1 rF2 rP1 .skip (clear rOut)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      ρ5 ρ5 (setR ρ5 rOut 0) 0 (6 * rawOut n + 2) [] []
      (by dsimp only [ρ5]; rw [setR_other _ _ (by decide)]; exact h4z rF1 (by decide) (by decide) (by decide))
      (by dsimp only [ρ5]; rw [setR_other _ _ (by decide)]; exact h4z rF2 (by decide) (by decide) (by decide))
      (by dsimp only [ρ5]; rw [setR_other _ _ (by decide)]; exact h4z rP1 (by decide) (by decide) (by decide))
      (fun _ => Runs.skip ρ5 0)
      (fun _ => by have hc := clear_spec (w := []) rOut ρ5 0; rw [h5Out] at hc; exact hc)
    rw [h5Out, h5M] at hlt
    simp only [ite_self] at hlt
    rw [Nat.max_eq_right (Nat.zero_le _)] at hlt
    by_cases h : rawOut n < mF n
    · have hOutVal : (d.eval n).output.val = rawOut n := by
        dsimp only [GenFam.eval, rawOut, mF] at h ⊢
        simp [h]
      have hρeq : ρ5 = ρ6 := by dsimp only [ρ5, ρ6]; rw [hOutVal]
      rw [if_pos h] at hlt
      rw [← hρeq]
      exact hlt
    · have hOutVal : (d.eval n).output.val = 0 := by
        dsimp only [GenFam.eval, rawOut, mF] at h ⊢
        simp [h]
      have hρeq : setR ρ5 rOut 0 = ρ6 := by dsimp only [ρ5, ρ6]; rw [setR_setR, hOutVal]
      rw [if_neg h, hρeq] at hlt
      exact hlt.mono (by omega)
  have h6z : ∀ r : Rg, r ≠ rN → r ≠ rAnc → r ≠ rM → r ≠ rOut → ρ6 r = 0 := fun r h1 h2 h3 h4 => by
    dsimp only [ρ6]; rw [setR_other _ _ h4]; exact h4z r h1 h2 h3
  have s7 := emitQHeader_spec (w := []) rAnc rOut rY rQ rBt rT
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ6 0 (h6z rY (by decide) (by decide) (by decide) (by decide))
    (h6z rQ (by decide) (by decide) (by decide) (by decide))
    (h6z rBt (by decide) (by decide) (by decide) (by decide))
    (h6z rT (by decide) (by decide) (by decide) (by decide))
  have h6Anc : ρ6 rAnc = d.actualAncillas n := by
    dsimp only [ρ6, ρ4]; rw [setR_other _ _ (by decide), setR_other _ _ (by decide), setR_same]
  have h6Out : ρ6 rOut = (d.eval n).output.val := setR_same _ _ _
  rw [h6Anc, h6Out] at s7
  have h6N : ρ6 rN = n := by dsimp only [ρ6, ρ4]; repeat rw [setR_other _ _ (by decide)]; exact h0N
  have h6M : ρ6 rM = mF n := by dsimp only [ρ6]; rw [setR_other _ _ (by decide), h4M]
  have h6lr : LoopReady ρ6 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      exact h6z _ (by decide) (by decide) (by decide) (by decide)
  have s8 := hBlks n ρ6 h6N h6M h6lr
  obtain ⟨c, hc, he⟩ := s1.seq (s2.seq (s3.seq (s4.seq (s5.seq (s6.seq (s7.seq s8))))))
  refine ⟨ρ6, 0, c, ?_, ?_⟩
  · dsimp only [totalCost]; omega
  · simpa [emitGenFamRM, encodeQuantumCircuit, GenFam.eval, mF, List.append_assoc] using he

private theorem flatMap_length_le {α β : Type} (xs : List α) (f : α → List β) (k : Nat)
    (h : ∀ x ∈ xs, (f x).length ≤ k) :
    (xs.flatMap f).length ≤ xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    omega

private theorem flatMap_length_le_sum {α β : Type} (xs : List α) (f : α → List β) (g : α → Nat)
    (h : ∀ x ∈ xs, (f x).length ≤ g x) :
    (xs.flatMap f).length ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

private def elemBound (m : Nat) : Nat := 115 + 3 * (m + 1) ^ 3

private theorem raw_emit_length {m : Nat} (i : Nat) (g : RawGateGen) :
    (g.emit (m := m) i).length ≤ elemBound m := by
  cases g <;> simp only [RawGateGen.emit]
  all_goals (repeat' split) <;> simp_all [elemBound] <;> try omega

private theorem mg_emit_length {m : Nat} (i : Nat) (g : MatchgateGen) :
    (MatchgateCore.opsGates (g.toOps (m := m) i)).length ≤ elemBound m := by
  cases g <;> simp only [MatchgateGen.toOps] <;> (repeat' split) <;>
    simp_all [MatchgateCore.opsGates, MatchgateCore.opGates, MatchgateCore.house4Gates_length, elemBound] <;>
    try omega

private theorem choose_bounds (m : Nat) :
    SymSubspaceCore.choose2 m ≤ m * m ∧ SymSubspaceCore.choose3 m ≤ m * m * m := by
  induction m with
  | zero => simp [SymSubspaceCore.choose2, SymSubspaceCore.choose3]
  | succ m ih =>
    simp only [SymSubspaceCore.choose2, SymSubspaceCore.choose3]
    constructor <;> grind

private theorem sym_emit_length {m : Nat} (g : SymGen) :
    (g.emit (m := m)).length ≤ elemBound m := by
  have hc := choose_bounds m
  have h1 : m ≤ (m + 1) ^ 3 := by
    have := Nat.le_mul_of_pos_right (m + 1) (show 0 < (m + 1) * (m + 1) from Nat.mul_pos (by omega) (by omega))
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    grind
  have h2 : m * m ≤ (m + 1) ^ 3 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    grind
  have h3 : m * m * m ≤ (m + 1) ^ 3 := by
    have a : m * m ≤ (m + 1) * (m + 1) := Nat.mul_le_mul (by omega) (by omega)
    have b : m * m * m ≤ ((m + 1) * (m + 1)) * (m + 1) := Nat.mul_le_mul a (by omega)
    simpa [Nat.pow_succ] using b
  cases g <;>
    simp only [SymGen.emit, SymSubspaceCore.SymOp.gates_length, SymSubspaceCore.SymOp.gateCount, elemBound] <;>
    omega

private theorem exc_emit_length {m : Nat} (i : Nat) (g : ExcGen) :
    (g.emit (m := m) i).length ≤ elemBound m := by
  cases g <;> simp only [ExcGen.emit] <;> (repeat' split) <;>
    simp_all [ExcitationCore.ExcOp.gates, elemBound] <;> try omega

private def GenBlock.costBound (b : GenBlock) (m n : Nat) : Nat :=
  match b with
  | .matchgateLoop iters ops => iters.eval n * (ops.length * elemBound m)
  | .windowedLoop iters _ _ body => iters.eval n * (body.length * elemBound m)
  | .stabSplitLoop iters ws body =>
      ws.length * elemBound m + iters.eval n * (body.length * elemBound m)
  | .symSeq ops => ops.length * elemBound m
  | .excSeq ops => ops.length * elemBound m
  | .rawLoop iters body => iters.eval n * (body.length * elemBound m)

private theorem block_emit_length {m : Nat} (n : Nat) (b : GenBlock) :
    (b.emit (m := m) n).length ≤ b.costBound m n := by
  cases b with
  | matchgateLoop iters ops =>
    simpa [GenBlock.emit, GenBlock.costBound] using
      flatMap_length_le (List.range (iters.eval n))
        (fun i => ops.flatMap fun op => MatchgateCore.opsGates (MatchgateGen.toOps (m := m) i op))
        (ops.length * elemBound m)
        (fun i _ => flatMap_length_le ops _ _ (fun op _ => mg_emit_length i op))
  | windowedLoop iters stride win body =>
    simpa [GenBlock.emit, GenBlock.costBound] using
      flatMap_length_le (List.range (iters.eval n))
        (fun i => body.flatMap (RawGateGen.emit (m := m) i))
        (body.length * elemBound m)
        (fun i _ => flatMap_length_le body _ _ (fun op _ => raw_emit_length i op))
  | stabSplitLoop iters ws body =>
    simp only [GenBlock.emit, GenBlock.costBound, List.length_append]
    apply Nat.add_le_add
    · exact flatMap_length_le ws _ _ (fun w _ => raw_emit_length 0 _)
    · simpa using flatMap_length_le (List.range (iters.eval n))
        (fun i => body.flatMap (RawGateGen.emit (m := m) i))
        (body.length * elemBound m)
        (fun i _ => flatMap_length_le body _ _ (fun op _ => raw_emit_length i op))
  | symSeq ops =>
    exact flatMap_length_le ops _ _ (fun op _ => sym_emit_length op)
  | excSeq ops =>
    exact flatMap_length_le ops _ _ (fun op _ => exc_emit_length 0 op)
  | rawLoop iters body =>
    simpa [GenBlock.emit, GenBlock.costBound] using
      flatMap_length_le (List.range (iters.eval n))
        (fun i => body.flatMap (RawGateGen.emit (m := m) i))
        (body.length * elemBound m)
        (fun i _ => flatMap_length_le body _ _ (fun op _ => raw_emit_length i op))

/-- Ancilla count of `d.eval` is `PolyBounded` directly from `d.ancSpec`. -/
theorem GenFam.eval_ancillas_poly (d : GenFam) :
    PolyBounded (fun n => (d.eval n).ancillas) := by
  apply PolyBounded.mono (g := fun n => d.ancSpec.eval n + 1)
  · intro n
    change d.actualAncillas n ≤ d.ancSpec.eval n + 1
    unfold GenFam.actualAncillas
    split <;> omega
  · exact PolyBounded.add (PolySpec.eval_polyBounded d.ancSpec) (PolyBounded.const 1)

private theorem elemBound_poly (d : GenFam) :
    PolyBounded (fun n => elemBound (n + d.actualAncillas n)) := by
  have hn : PolyBounded (fun n => n) := ⟨1, 1, fun n => by simp⟩
  have hw : PolyBounded (fun n => n + d.actualAncillas n + 1) :=
    PolyBounded.add (PolyBounded.add hn (d.eval_ancillas_poly)) (PolyBounded.const 1)
  have h3 := PolyBounded.mul (PolyBounded.mul hw hw) hw
  have hc : PolyBounded (fun n => (n + d.actualAncillas n + 1) ^ 3) := by
    apply PolyBounded.mono (g := fun n => (n + d.actualAncillas n + 1) *
      (n + d.actualAncillas n + 1) * (n + d.actualAncillas n + 1))
    · intro n; simp [Nat.pow_succ]
    · exact h3
  exact PolyBounded.add (PolyBounded.const 115) (PolyBounded.scale 3 hc)

private theorem block_cost_poly (d : GenFam) (b : GenBlock) :
    PolyBounded (fun n => b.costBound (n + d.actualAncillas n) n) := by
  have he := elemBound_poly d
  cases b <;> simp only [GenBlock.costBound]
  all_goals first
    | exact PolyBounded.mul (PolySpec.eval_polyBounded _) (PolyBounded.scale _ he)
    | exact PolyBounded.scale _ he
    | exact PolyBounded.add (PolyBounded.scale _ he)
        (PolyBounded.mul (PolySpec.eval_polyBounded _) (PolyBounded.scale _ he))

/-- Gate count of `d.eval` is `PolyBounded` because a finite list of polynomially bounded
    generators expands to polynomially many concrete gates. -/
theorem GenFam.eval_gates_poly (d : GenFam) :
    PolyBounded (fun n => (d.eval n).gates.length) := by
  apply PolyBounded.mono
    (g := fun n => (d.blocks.map fun b => b.costBound (n + d.actualAncillas n) n).sum)
  · intro n
    exact flatMap_length_le_sum d.blocks _ _ (fun b _ => block_emit_length n b)
  · induction d.blocks with
    | nil => exact PolyBounded.const 0
    | cons b bs ih =>
      simpa only [List.map_cons, List.sum_cons] using PolyBounded.add (block_cost_poly d b) ih

/-! ## 5. Tightened `DecidesQuantum` Semantic Seam -/

/-- Intrinsic BQP promise-gap property of a quantum circuit family: every input `x` either
    accepts with probability `≥ 2/3` or rejects with probability `≤ 1/3`.
    Independent of any external target language `L`. -/
def IsBoundedError (f : QuantumFamily) : Prop :=
  ∀ x : List Bool,
    accepts (runQuantum (f x.length) (Bits.ofList x)) (f x.length).output ∨
    rejects (runQuantum (f x.length) (Bits.ofList x)) (f x.length).output

/-- Canonical language induced directly by a `GenFam`'s own evaluation. -/
def GenFam.inducedLang (d : GenFam) : Language :=
  fun x => accepts (runQuantum (d.eval x.length) (Bits.ofList x)) (d.eval x.length).output

/-- **PROVED:** Every bounded-error `GenFam` decides its own canonical `inducedLang`,
    eliminating the external target-language alignment promise. -/
theorem GenFam.decides_inducedLang (d : GenFam) (hGap : IsBoundedError d.eval) :
    DecidesQuantum d.eval d.inducedLang := by
  intro x
  constructor
  · intro h; exact h
  · intro hna
    rcases hGap x with ha | hr
    · exact False.elim (hna ha)
    · exact hr

/-- **PROVED:** Factoring an external language `L` into the intrinsic gap `IsBoundedError` plus
    extensional equivalence `∀ x, L x ↔ d.inducedLang x`. -/
theorem GenFam.decides_of_inducedLang_iff (d : GenFam) {L : Language}
    (hGap : IsBoundedError d.eval) (hIff : ∀ x, L x ↔ d.inducedLang x) :
    DecidesQuantum d.eval L := by
  intro x
  have hd := d.decides_inducedLang hGap x
  exact ⟨fun hL => hd.1 ((hIff x).mp hL), fun hnL => hd.2 (fun hi => hnL ((hIff x).mpr hi))⟩

/-! ### 5a. Automatic Zero-Promise Discharge for Hadamard-Free Circuits (Sorry-Free) -/

/-- Decidable check that a concrete gate list contains no Hadamard gates. -/
def isHFreeGates {m : Nat} (gs : List (QGate m)) : Bool :=
  gs.all fun
    | .h _ => false
    | _ => true

private def applyBasisGate {m : Nat} (g : QGate m) (s : Bits m) : Bits m :=
  match g with
  | .x t => s.flip t
  | .cnot c t _ => if s.get c then s.flip t else s
  | .toffoli c1 c2 t _ _ => toffoliBit c1 c2 t s
  | .h _ => s

private theorem basisState_eq_of_amp {m : Nat} (s1 s2 : QState m)
    (hamp : ∀ bs, s1.amp bs = s2.amp bs) (hh : s1.hadamards = s2.hadamards) : s1 = s2 := by
  cases s1; cases s2
  simp only at hamp hh
  have hf : _ = _ := funext hamp
  subst hf; subst hh; rfl

private theorem applyQGate_basisState_noH {m : Nat} (g : QGate m) (s : Bits m)
    (hnoH : (match g with | .h _ => false | _ => true) = true) :
    applyQGate g (basisState s) = basisState (applyBasisGate g s) := by
  cases g with
  | h _ => cases hnoH
  | x t =>
    refine basisState_eq_of_amp _ _ (fun bs => ?_) rfl
    simp only [applyQGate, basisState, applyBasisGate]
    by_cases h : bs = s.flip t
    · subst h; rw [Bits.flip_flip]; simp
    · have h' : bs.flip t ≠ s := fun heq => h (by rw [← heq, Bits.flip_flip])
      simp [h, h']
  | cnot c t hct =>
    refine basisState_eq_of_amp _ _ (fun bs => ?_) rfl
    simp only [applyQGate, basisState, applyBasisGate]
    by_cases hsc : s.get c = true
    · simp only [hsc, ↓reduceIte]
      by_cases hbc : bs.get c = true
      · simp only [hbc, ↓reduceIte]
        by_cases h : bs = s.flip t
        · subst h; rw [Bits.flip_flip]; simp
        · have h' : bs.flip t ≠ s := fun heq => h (by rw [← heq, Bits.flip_flip])
          simp [h, h']
      · simp only [Bool.not_eq_true] at hbc; simp only [hbc, Bool.false_eq_true, ↓reduceIte]
        have hne1 : bs ≠ s := by intro heq; rw [heq] at hbc; rw [hsc] at hbc; cases hbc
        have hne2 : bs ≠ s.flip t := by
          intro heq
          have h1 : bs.get c = (s.flip t).get c := by rw [heq]
          rw [Bits.flip, Bits.get_set_ne s hct.symm] at h1
          rw [h1, hsc] at hbc; cases hbc
        simp [hne1, hne2]
    · simp only [Bool.not_eq_true] at hsc; simp only [hsc, Bool.false_eq_true, ↓reduceIte]
      by_cases hbc : bs.get c = true
      · simp only [hbc, ↓reduceIte]
        have hne1 : bs.flip t ≠ s := by
          intro heq
          have h1 : (bs.flip t).get c = s.get c := by rw [heq]
          rw [Bits.flip, Bits.get_set_ne bs hct.symm] at h1
          rw [← h1, hbc] at hsc; cases hsc
        have hne2 : bs ≠ s := by intro heq; rw [heq] at hbc; rw [hbc] at hsc; cases hsc
        simp [hne1, hne2]
      · simp [hbc]
  | toffoli c1 c2 t h1 h2 =>
    refine basisState_eq_of_amp _ _ (fun bs => ?_) rfl
    simp only [applyQGate, basisState, applyBasisGate]
    have hinv := toffoliBit_involutive c1 c2 t h1 h2
    have hstep : ∀ u : Bits m,
        (if u.get c1 && u.get c2 then
          (if u.flip t = s then (1 : Int) else 0)
        else
          (if u = s then (1 : Int) else 0)) =
        (if toffoliBit c1 c2 t u = s then (1 : Int) else 0) := by
      intro u; unfold toffoliBit; cases (u.get c1 && u.get c2) <;> rfl
    rw [hstep bs]
    by_cases h : bs = toffoliBit c1 c2 t s
    · subst h; rw [hinv s]; simp
    · have h' : toffoliBit c1 c2 t bs ≠ s := fun heq => h (by rw [← heq, hinv bs])
      simp [h, h']

private theorem evalQGates_basisState_noH {m : Nat} (gs : List (QGate m)) (s : Bits m)
    (h : isHFreeGates gs = true) :
    ∃ s' : Bits m, evalQGates gs (basisState s) = basisState s' := by
  induction gs generalizing s with
  | nil => exact ⟨s, rfl⟩
  | cons g rest ih =>
    simp only [isHFreeGates, List.all_cons, Bool.and_eq_true] at h
    simp only [evalQGates, List.foldl_cons]
    rw [applyQGate_basisState_noH g s h.1]
    exact ih (applyBasisGate g s) h.2

private theorem acceptWeight_basisState {m : Nat} (s : Bits m) (out : Fin m) :
    acceptWeight (basisState s) out = if s.get out then 1 else 0 := by
  unfold acceptWeight basisState
  have hfun : (fun bs : Bits m => if bs.get out then (if bs = s then (1 : Int) else 0).natAbs ^ 2 else 0) =
      (fun bs : Bits m => if bs = s then (if s.get out then 1 else 0) else 0) := by
    funext bs
    by_cases h : bs = s
    · subst h; cases bs.get out <;> simp
    · simp [h]
  rw [hfun, sumOver_ite_eq]

/-- **PROVED (sorry-free):** Any Hadamard-free quantum circuit satisfies the BQP promise gap
    `accepts ∨ rejects` on every input `x`, with exact acceptance probability `0` or `1`. -/
theorem boundedError_of_hFree {n : Nat} (c : QuantumCircuit n) (h : isHFreeGates c.gates = true)
    (x : Bits n) :
    accepts (runQuantum c x) c.output ∨ rejects (runQuantum c x) c.output := by
  obtain ⟨s', hs'⟩ := evalQGates_basisState_noH c.gates (x.padZeros c.ancillas) h
  unfold runQuantum
  rw [hs']
  have hw := acceptWeight_basisState s' c.output
  cases hget : s'.get c.output with
  | true =>
    left
    unfold accepts; rw [hw, hget]; simp [basisState]
  | false =>
    right
    unfold rejects; rw [hw, hget]; simp [basisState]

/-! ### 5b. Syntactic H-Free Check on `GenFam` -/

def RawGateGen.isHFree : RawGateGen → Bool
  | .h _ => false
  | _ => true

def MatchgateGen.isHFree : MatchgateGen → Bool
  | .mgX _ => true
  | _ => false

def GenBlock.isHFree : GenBlock → Bool
  | .matchgateLoop _ ops => ops.all MatchgateGen.isHFree
  | .windowedLoop _ _ _ body => body.all RawGateGen.isHFree
  | .rawLoop _ body => body.all RawGateGen.isHFree
  | .stabSplitLoop _ splitWires body => splitWires.isEmpty && body.all RawGateGen.isHFree
  | _ => false

/-- Finite syntactic check that a `GenFam` emits zero Hadamard gates for every `n`. -/
def isHFree (d : GenFam) : Bool :=
  d.blocks.all GenBlock.isHFree

/-- **PROVED:** Syntactic `isHFree d = true` implies every evaluated circuit `d.eval n`
    satisfies `isHFreeGates (d.eval n).gates = true`. -/
private def noH {m : Nat} (g : QGate m) : Bool :=
  match g with | .h _ => false | _ => true

private theorem noH_flatMap {α : Type} {m : Nat} (xs : List α) (f : α → List (QGate m))
    (h : ∀ x ∈ xs, isHFreeGates (f x) = true) :
    isHFreeGates (xs.flatMap f) = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, isHFreeGates, List.all_append, Bool.and_eq_true]
    exact ⟨h x (by simp), ih (fun y hy => h y (by simp [hy]))⟩

private theorem raw_hfree {m : Nat} (i : Nat) (g : RawGateGen) (h : g.isHFree = true) :
    isHFreeGates (g.emit (m := m) i) = true := by
  cases g with
  | h t => cases h
  | x t => simp only [RawGateGen.emit]; split <;> rfl
  | cnot c t =>
    simp only [RawGateGen.emit]
    split <;> (try split) <;> rfl
  | toffoli c1 c2 t =>
    simp only [RawGateGen.emit]
    split <;> (try split) <;> rfl

private theorem mg_hfree {m : Nat} (i : Nat) (g : MatchgateGen) (h : g.isHFree = true) :
    isHFreeGates (MatchgateCore.opsGates (g.toOps (m := m) i)) = true := by
  cases g with
  | mgX t =>
    simp only [MatchgateGen.toOps]
    split <;> rfl
  | mgZ t => cases h
  | mgGHH t => cases h
  | mgFSWAP t => cases h
  | mgHouse4 t => cases h

theorem eval_isHFreeGates_of_isHFree (d : GenFam) (h : isHFree d = true) (n : Nat) :
    isHFreeGates (d.eval n).gates = true := by
  change isHFreeGates (d.blocks.flatMap (GenBlock.emit (m := n + d.actualAncillas n) n)) = true
  apply noH_flatMap
  intro b hb
  have hbh : b.isHFree = true := List.all_eq_true.mp h b hb
  cases b with
  | matchgateLoop iters ops =>
    apply noH_flatMap
    intro i _
    apply noH_flatMap
    intro op hop
    exact mg_hfree i op (List.all_eq_true.mp hbh op hop)
  | windowedLoop iters stride win body =>
    apply noH_flatMap
    intro i _
    apply noH_flatMap
    intro op hop
    exact raw_hfree i op (List.all_eq_true.mp hbh op hop)
  | rawLoop iters body =>
    apply noH_flatMap
    intro i _
    apply noH_flatMap
    intro op hop
    exact raw_hfree i op (List.all_eq_true.mp hbh op hop)
  | stabSplitLoop iters ws body =>
    simp only [GenBlock.isHFree, Bool.and_eq_true, List.isEmpty_iff] at hbh
    obtain ⟨rfl, hbody⟩ := hbh
    simp only [GenBlock.emit, List.flatMap_nil, List.nil_append]
    apply noH_flatMap
    intro i _
    apply noH_flatMap
    intro op hop
    exact raw_hfree i op (List.all_eq_true.mp hbody op hop)
  | symSeq ops => cases hbh
  | excSeq ops => cases hbh

/-- **PROVED:** Every syntactically H-free `GenFam` satisfies `IsBoundedError d.eval`
    automatically — zero external semantic promise needed. -/
theorem GenFam.boundedError_of_isHFree (d : GenFam) (h : isHFree d = true) :
    IsBoundedError d.eval :=
  fun x => boundedError_of_hFree (d.eval x.length) (eval_isHFreeGates_of_isHFree d h x.length) (Bits.ofList x)

/-- **PROVED:** Every syntactically H-free `GenFam` decides its canonical `inducedLang`
    with ZERO external `DecidesQuantum` assumption. -/
theorem GenFam.decides_inducedLang_of_isHFree (d : GenFam) (h : isHFree d = true) :
    DecidesQuantum d.eval d.inducedLang :=
  d.decides_inducedLang (d.boundedError_of_isHFree h)

end PvsBQP.FalsifierDSL
