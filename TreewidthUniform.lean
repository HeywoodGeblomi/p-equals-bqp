import TreewidthCore
import CutwidthUniform
import SymSubspaceUniform
import BitArrayRM

/-!
# P-Uniform Markov–Shi Bounded-Treewidth Contraction (`TreewidthUniform`)

This module lifts the exact Markov–Shi bounded-treewidth tensor-network contraction from
`TreewidthCore` to full **P-uniform (`UniformP`)** classical simulation via a `BitArrayRM`
(`ArrStmt NR`) emitter, proves a strict quadruple-separation witness escaping `StabRank`,
`Cutwidth`, `Matchgate`, and `SymSubspace`, and establishes the honest open frontier
biconditionals (`TreewidthCoreCompressionOpen ↔ SymSubspaceCoreCompressionOpen ↔ P_eq_BQP_uniform`).
-/

namespace PvsBQP
namespace TreewidthUniform

open PvsBQP
open PvsBQP.TreewidthCore
open PvsBQP.CutwidthCore
open PvsBQP.CutwidthUniform
open PvsBQP.SymSubspaceCore
open PvsBQP.SymSubspaceUniform
open PvsBQP.MatchgateCore
open PvsBQP.MatchgateUniform
open PvsBQP.StabRankCore
open PvsBQP.StabRankUniform
open PvsBQP.TableauToffoliCore
open PvsBQP.TableauToffoliUniform
open PvsBQP.LogToffoliUniform
open PvsBQP.CliffordUniform
open PvsBQP.SparseHadamardAttack
open PvsBQP.InterferenceAttack
open PvsBQP.FinalInterferenceAttack
open PvsBQP.PropZXCore
open PvsBQP.BitArrayRM
open LHC

/-! ## 1. `LogTreewidth` & Oblivious Wire Layout -/

/-- A quantum circuit family has logarithmic contraction treewidth if `treewidth (f n) = O(log n)`. -/
def LogTreewidth (f : QuantumFamily) : Prop :=
  ∃ a b : Nat, ∀ n, treewidth (f n) ≤ a * Nat.log2 n + b

/-- **Strict generalization of `LogCutwidth`:** every `LogCutwidth` family is `LogTreewidth`. -/
theorem logTreewidth_of_logCutwidth {f : QuantumFamily} (h : LogCutwidth f) :
    LogTreewidth f := by
  obtain ⟨a, b, hb⟩ := h
  exact ⟨a, b, fun n => Nat.le_trans (treewidth_le_cutwidth (f n)) (hb n)⟩

section TreewidthLayout

variable {n : Nat} (c : QuantumCircuit n)

/-- Total number of qubits `m = n + c.ancillas`. -/
def Mtw : Nat := n + c.ancillas

/-- Number of gates `L = c.gates.length`. -/
def Ltw : Nat := c.gates.length

/-- Total number of Hadamard gates `H = hCount c.gates`. -/
def Htw : Nat := hCount c.gates

/-- Two's-complement bit-width `B = H + 4` (holds `±2^H` and `3 * 2^H` without overflow). -/
def Btw : Nat := Htw c + 4

/-- Carry-scratch width for one `addSubG (Btw c)` call. -/
def Ctw : Nat := 4 * Btw c + 1

/-- Multiplier scratch width for one `mulRegG (Btw c)` call. -/
def MULStw : Nat := MULSTRIDE (Btw c)

/-- Contraction treewidth `K = treewidth c`. -/
def Ktw : Nat := treewidth c

/-- Per-axis table dimension `D = 2 ^ K`. -/
def Dtw : Nat := 2 ^ Ktw c

/-- Cells per reduced density matrix table `D * D = 4 ^ K`. -/
def CELLStw : Nat := Dtw c * Dtw c

/-- Bit-wires per reduced density matrix table. -/
def TBYTEStw : Nat := CELLStw c * Btw c

/-- Per-cell scratch for `mergeCellNG`: condition chain + up to 2 `mulRegG` blocks. -/
def MSCRtw : Nat := 2 * (Ktw c + 1) + 2 * MULStw c

/-- Per-cell scratch for `twGateCellNG` (Hadamard uses 2 temp regs + 3 carry blocks). -/
def GSCRtw : Nat := 2 * Btw c + 3 * Ctw c

/-- Per-cell scratch for `twTraceCellNG`. -/
def TSCRtw : Nat := (Dtw c + 1) * Btw c + Dtw c * Ctw c

/-- Total wire stride of one contraction step `t`. -/
def STEPtw : Nat :=
  CELLStw c * MSCRtw c + TBYTEStw c +
  CELLStw c * GSCRtw c + TBYTEStw c +
  CELLStw c * TSCRtw c + TBYTEStw c

/-- Wire offset of cell `(a, b)` inside a `D × D` table. -/
def twCellOff (a b : Nat) : Nat := (a * Dtw c + b) * Btw c

/-- Base wire of step `t` (wires `0` = zero, `1` = constant one). -/
def twStepBase (t : Nat) : Nat := 2 + t * STEPtw c

/-- Merge-stage scratch base for step `t`. -/
def twMergeScr (t : Nat) : Nat := twStepBase c t

/-- Merge-stage output table `M_t` base for step `t`. -/
def twMergeBase (t : Nat) : Nat := twMergeScr c t + CELLStw c * MSCRtw c

/-- Gate-stage scratch base for step `t`. -/
def twGateScr (t : Nat) : Nat := twMergeBase c t + TBYTEStw c

/-- Gate-stage output table `G_t` base for step `t`. -/
def twGateBase (t : Nat) : Nat := twGateScr c t + CELLStw c * GSCRtw c

/-- Trace-stage scratch base for step `t`. -/
def twTraceScr (t : Nat) : Nat := twGateBase c t + TBYTEStw c

/-- Surviving output table `T_t` base for step `t`. -/
def twTabBase (t : Nat) : Nat := twTraceScr c t + CELLStw c * TSCRtw c

/-- Base of the final acceptance-threshold block. -/
def twFinalBase : Nat := twStepBase c (Ltw c)

def twT2Base : Nat := twFinalBase c
def twT2Carry : Nat := twT2Base c + Btw c
def twT3Base : Nat := twT2Carry c + Ctw c
def twT3Carry : Nat := twT3Base c + Btw c
def twThrBase : Nat := twT3Carry c + Ctw c
def twDiffBase : Nat := twThrBase c + Btw c
def twDiffCarry : Nat := twDiffBase c + Btw c

/-- Output wire of `compileTreewidth c`. -/
def OUTtw : Nat := twDiffCarry c + Ctw c

/-- Total ancilla count of `compileTreewidth c`. -/
def Atw : Nat := OUTtw c + 1

/-- Total wire count `W = n + Atw c` of `compileTreewidth c`. -/
def Wtw : Nat := n + Atw c

/-- Merge-stage gates for cell `(a, b)` at step `t`. -/
def twMergeCellNG (t a b : Nat) : List NG :=
  let W := workBagAt c t
  let own := ownerAt c t
  let ps := parentsAt c t
  let cb := twMergeScr c t + (a * Dtw c + b) * MSCRtw c
  let condLoop := (List.range W.length).flatMap fun j =>
    match W[j]? with
    | none => []
    | some w =>
      let cIn := cb + 2 * j
      let nx := cb + 2 * j + 1
      let cOut := cb + 2 * (j + 1)
      if (own w).isSome then copyG cIn cOut
      else if w.val < c.ancillas then
        if !(a.testBit j) && !(b.testBit j) then copyG cIn cOut else []
      else
        if a.testBit j != b.testBit j then []
        else if a.testBit j then
          andG cIn (Atw c + (w.val - c.ancillas)) cOut
        else
          notG nx ++ copyG (Atw c + (w.val - c.ancillas)) nx ++ andG cIn nx cOut
  let condW := cb + 2 * W.length
  let m1 := cb + 2 * (Ktw c + 1)
  let m2 := m1 + MULStw c
  let dst := twMergeBase c t + twCellOff c a b
  let prodNG :=
    match ps with
    | [] => copyG condW dst
    | [s1] =>
      let r1 := twTabBase c s1 + twCellOff c (projBits (outBagAt c s1) W a) (projBits (outBagAt c s1) W b)
      andRegG (Btw c) condW r1 dst
    | [s1, s2] =>
      let r1 := twTabBase c s1 + twCellOff c (projBits (outBagAt c s1) W a) (projBits (outBagAt c s1) W b)
      let r2 := twTabBase c s2 + twCellOff c (projBits (outBagAt c s2) W a) (projBits (outBagAt c s2) W b)
      mulRegG (Btw c) r1 r2 m1 ++
      andRegG (Btw c) condW (mulOut (Btw c) m1) dst
    | s1 :: s2 :: s3 :: _ =>
      let r1 := twTabBase c s1 + twCellOff c (projBits (outBagAt c s1) W a) (projBits (outBagAt c s1) W b)
      let r2 := twTabBase c s2 + twCellOff c (projBits (outBagAt c s2) W a) (projBits (outBagAt c s2) W b)
      let r3 := twTabBase c s3 + twCellOff c (projBits (outBagAt c s3) W a) (projBits (outBagAt c s3) W b)
      mulRegG (Btw c) r1 r2 m1 ++
      mulRegG (Btw c) (mulOut (Btw c) m1) r3 m2 ++
      andRegG (Btw c) condW (mulOut (Btw c) m2) dst
  notG cb ++ condLoop ++ prodNG

/-- Merge-stage gates for step `t`. -/
def twMergeStageNG (t : Nat) : List NG :=
  let dW := 2 ^ (workBagAt c t).length
  (List.range dW).flatMap fun a =>
    (List.range dW).flatMap fun b =>
      twMergeCellNG c t a b

/-- Gate-stage gates for cell `(a, b)` at step `t`. -/
def twGateCellNG (t a b : Nat) : List NG :=
  match c.gates[t]? with
  | none => []
  | some g =>
    let W := workBagAt c t
    let dst := twGateBase c t + twCellOff c a b
    match g with
    | .x tgt =>
      let it := idxOf W tgt
      CutwidthUniform.copyRegG (Btw c) (twMergeBase c t + twCellOff c (flipBit a it) (flipBit b it)) dst
    | .cnot ctrl tgt _ =>
      let ic := idxOf W ctrl
      let it := idxOf W tgt
      let fa := if a.testBit ic then flipBit a it else a
      let fb := if b.testBit ic then flipBit b it else b
      CutwidthUniform.copyRegG (Btw c) (twMergeBase c t + twCellOff c fa fb) dst
    | .toffoli c1 c2 tgt _ _ =>
      let ic1 := idxOf W c1
      let ic2 := idxOf W c2
      let it := idxOf W tgt
      let fa := if a.testBit ic1 && a.testBit ic2 then flipBit a it else a
      let fb := if b.testBit ic1 && b.testBit ic2 then flipBit b it else b
      CutwidthUniform.copyRegG (Btw c) (twMergeBase c t + twCellOff c fa fb) dst
    | .h tgt =>
      let it := idxOf W tgt
      let a0 := setBitVal a it false
      let a1 := setBitVal a it true
      let b0 := setBitVal b it false
      let b1 := setBitVal b it true
      let sa := a.testBit it
      let sb := b.testBit it
      let scr := twGateScr c t + (a * Dtw c + b) * GSCRtw c
      let tmp1 := scr
      let c1 := tmp1 + Btw c
      let tmp2 := c1 + Ctw c
      let c2 := tmp2 + Btw c
      let c3 := c2 + Ctw c
      addSubG (Btw c) sb (twMergeBase c t + twCellOff c a0 b0) (twMergeBase c t + twCellOff c a0 b1) tmp1 c1 ++
      addSubG (Btw c) sa tmp1 (twMergeBase c t + twCellOff c a1 b0) tmp2 c2 ++
      addSubG (Btw c) (sa != sb) tmp2 (twMergeBase c t + twCellOff c a1 b1) dst c3

/-- Gate-stage gates for step `t`. -/
def twGateStageNG (t : Nat) : List NG :=
  let dW := 2 ^ (workBagAt c t).length
  (List.range dW).flatMap fun a =>
    (List.range dW).flatMap fun b =>
      twGateCellNG c t a b

/-- Trace-stage gates for cell `(a', b')` at step `t`. -/
def twTraceCellNG (t a' b' : Nat) : List NG :=
  let W := workBagAt c t
  let S' := outBagAt c t
  let dW := 2 ^ W.length
  let scr := twTraceScr c t + (a' * Dtw c + b') * TSCRtw c
  let accBase (k : Nat) : Nat := scr + k * Btw c
  let carBase (k : Nat) : Nat := scr + (Dtw c + 1) * Btw c + k * Ctw c
  let loop := (List.range dW).flatMap fun a =>
    if projBits S' W a == a' then
      addSubG (Btw c) false (accBase a) (twGateBase c t + twCellOff c a (replaceBits S' W a b'))
        (accBase (a + 1)) (carBase a)
    else
      CutwidthUniform.copyRegG (Btw c) (accBase a) (accBase (a + 1))
  loop ++ CutwidthUniform.copyRegG (Btw c) (accBase dW) (twTabBase c t + twCellOff c a' b')

/-- Trace-stage gates for step `t`. -/
def twTraceStageNG (t : Nat) : List NG :=
  let dS' := 2 ^ (outBagAt c t).length
  (List.range dS').flatMap fun a' =>
    (List.range dS').flatMap fun b' =>
      twTraceCellNG c t a' b'

/-- Full contraction step `t`. -/
def twStepNG (t : Nat) : List NG :=
  twMergeStageNG c t ++ twGateStageNG c t ++ twTraceStageNG c t

/-- Final acceptance-threshold readout stage. -/
def twFinalStageNG : List NG :=
  match ownerAt c (Ltw c) c.output with
  | some t_out =>
    let r := twTabBase c t_out + twCellOff c 1 1
    addSubG (Btw c) false r r (twT2Base c) (twT2Carry c) ++
    addSubG (Btw c) false (twT2Base c) r (twT3Base c) (twT3Carry c) ++
    notG (twThrBase c + (compHAt c t_out + 1)) ++
    addSubG (Btw c) true (twT3Base c) (twThrBase c) (twDiffBase c) (twDiffCarry c) ++
    notG (OUTtw c) ++
    copyG (twDiffBase c + (Btw c - 1)) (OUTtw c)
  | none =>
    if c.output.val < c.ancillas then
      []
    else
      copyG (Atw c + (c.output.val - c.ancillas)) (OUTtw c)

/-- Complete `NG` gate list for `compileTreewidth c`. -/
def compileTreewidthNG : List NG :=
  notG 1 ++ (List.range (Ltw c)).flatMap (twStepNG c) ++ twFinalStageNG c

/-- Oblivious classical circuit simulating `c` via exact Markov–Shi treewidth contraction. -/
def compileTreewidth : ClassicalCircuit n where
  ancillas := Atw c
  gates := (compileTreewidthNG c).filterMap (NG.toCG (Wtw c))
  output := ⟨OUTtw c, by unfold Atw; omega⟩

end TreewidthLayout

/-! ## 2. Exact Correctness & Polynomial Size Bounds of `compileTreewidth` -/

private theorem twCellOff_add_le {n : Nat} (c : QuantumCircuit n) {a b : Nat}
    (ha : a < Dtw c) (hb : b < Dtw c) :
    twCellOff c a b + Btw c ≤ TBYTEStw c := by
  unfold twCellOff TBYTEStw CELLStw
  have h1 : a * Dtw c + b + 1 ≤ Dtw c * Dtw c := by
    have : a * Dtw c + b < Dtw c * Dtw c := by
      calc a * Dtw c + b < a * Dtw c + Dtw c := Nat.add_lt_add_left hb _
        _ = (a + 1) * Dtw c := by simp only [Nat.add_mul, Nat.one_mul]
        _ ≤ Dtw c * Dtw c := Nat.mul_le_mul_right _ ha
    omega
  calc (a * Dtw c + b) * Btw c + Btw c
      = (a * Dtw c + b + 1) * Btw c := by simp only [Nat.add_mul, Nat.one_mul]
    _ ≤ (Dtw c * Dtw c) * Btw c := Nat.mul_le_mul_right _ h1

private theorem twStepBase_succ {n : Nat} (c : QuantumCircuit n) (t : Nat) :
    twStepBase c (t + 1) = twTabBase c t + TBYTEStw c := by
  simp only [twTabBase, twTraceScr, twGateBase, twGateScr, twMergeBase, twMergeScr, twStepBase, STEPtw,
    Nat.add_mul, Nat.one_mul]
  omega

private theorem twTabBase_le_stepBase {n : Nat} (c : QuantumCircuit n) {s t : Nat} (hs : s < t) :
    twTabBase c s + TBYTEStw c ≤ twStepBase c t := by
  rw [← twStepBase_succ c s]
  unfold twStepBase
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hs) 2

private theorem twStepBase_le_finalBase {n : Nat} (c : QuantumCircuit n) {t : Nat} (ht : t ≤ Ltw c) :
    twStepBase c t ≤ twFinalBase c := by
  unfold twStepBase twFinalBase
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ ht) 2

private theorem twFinalBase_lt_Wtw {n : Nat} (c : QuantumCircuit n) :
    twDiffCarry c + Ctw c < Atw c ∧ Atw c ≤ Wtw c := by
  unfold Wtw Atw OUTtw; omega

private theorem twMergeCell_range {n : Nat} (c : QuantumCircuit n) {t a b : Nat}
    (ha : a < Dtw c) (hb : b < Dtw c) :
    twMergeScr c t + (a * Dtw c + b) * MSCRtw c + MSCRtw c ≤ twMergeBase c t := by
  unfold twMergeBase CELLStw
  have h1 : a * Dtw c + b + 1 ≤ Dtw c * Dtw c := by
    have : a * Dtw c + b < Dtw c * Dtw c := by
      calc a * Dtw c + b < a * Dtw c + Dtw c := Nat.add_lt_add_left hb _
        _ = (a + 1) * Dtw c := by simp only [Nat.add_mul, Nat.one_mul]
        _ ≤ Dtw c * Dtw c := Nat.mul_le_mul_right _ ha
    omega
  calc twMergeScr c t + (a * Dtw c + b) * MSCRtw c + MSCRtw c
      = twMergeScr c t + (a * Dtw c + b + 1) * MSCRtw c := by simp only [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    _ ≤ twMergeScr c t + (Dtw c * Dtw c) * MSCRtw c := Nat.add_le_add_left (Nat.mul_le_mul_right _ h1) _

private theorem twGateCell_range {n : Nat} (c : QuantumCircuit n) {t a b : Nat}
    (ha : a < Dtw c) (hb : b < Dtw c) :
    twGateScr c t + (a * Dtw c + b) * GSCRtw c + GSCRtw c ≤ twGateBase c t := by
  unfold twGateBase CELLStw
  have h1 : a * Dtw c + b + 1 ≤ Dtw c * Dtw c := by
    have : a * Dtw c + b < Dtw c * Dtw c := by
      calc a * Dtw c + b < a * Dtw c + Dtw c := Nat.add_lt_add_left hb _
        _ = (a + 1) * Dtw c := by simp only [Nat.add_mul, Nat.one_mul]
        _ ≤ Dtw c * Dtw c := Nat.mul_le_mul_right _ ha
    omega
  calc twGateScr c t + (a * Dtw c + b) * GSCRtw c + GSCRtw c
      = twGateScr c t + (a * Dtw c + b + 1) * GSCRtw c := by simp only [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    _ ≤ twGateScr c t + (Dtw c * Dtw c) * GSCRtw c := Nat.add_le_add_left (Nat.mul_le_mul_right _ h1) _

private theorem twTraceCell_range {n : Nat} (c : QuantumCircuit n) {t a b : Nat}
    (ha : a < Dtw c) (hb : b < Dtw c) :
    twTraceScr c t + (a * Dtw c + b) * TSCRtw c + TSCRtw c ≤ twTabBase c t := by
  unfold twTabBase CELLStw
  have h1 : a * Dtw c + b + 1 ≤ Dtw c * Dtw c := by
    have : a * Dtw c + b < Dtw c * Dtw c := by
      calc a * Dtw c + b < a * Dtw c + Dtw c := Nat.add_lt_add_left hb _
        _ = (a + 1) * Dtw c := by simp only [Nat.add_mul, Nat.one_mul]
        _ ≤ Dtw c * Dtw c := Nat.mul_le_mul_right _ ha
    omega
  calc twTraceScr c t + (a * Dtw c + b) * TSCRtw c + TSCRtw c
      = twTraceScr c t + (a * Dtw c + b + 1) * TSCRtw c := by simp only [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    _ ≤ twTraceScr c t + (Dtw c * Dtw c) * TSCRtw c := Nat.add_le_add_left (Nat.mul_le_mul_right _ h1) _

private theorem twBaseEnv_padZeros {n : Nat} (c : QuantumCircuit n) (x : Bits n)
    (w : Fin (n + c.ancillas)) :
    (x.padZeros c.ancillas).get w =
      if h : w.val < c.ancillas then false
      else (x.padZeros (Atw c)).get ⟨Atw c + (w.val - c.ancillas), by omega⟩ := by
  have hget : ∀ (k : Nat) (i : Fin (n + k)),
      (x.padZeros k).get i =
        if h : i.val < k then false else x.get ⟨i.val - k, by omega⟩ := by
    intro k
    induction k with
    | zero => intro i; simp [Bits.padZeros]
    | succ k ih =>
      intro i
      cases i with
      | mk idx hidx =>
        cases idx with
        | zero => rfl
        | succ j =>
          have := ih ⟨j, by omega⟩
          simp only [Bits.padZeros, Bits.get] at this ⊢
          by_cases hj : j < k
          · have h1 : j + 1 < k + 1 := by omega
            simp [hj, h1] at this ⊢; exact this
          · have h1 : ¬(j + 1 < k + 1) := by omega
            simp [hj, h1] at this ⊢
            have hsub : j + 1 - (k + 1) = j - k := by omega
            simpa [hsub] using this
  rw [hget c.ancillas w]
  by_cases hw : w.val < c.ancillas
  · simp [hw]
  · rw [dite_eq_right hw, dite_eq_right hw, hget (Atw c) ⟨Atw c + (w.val - c.ancillas), by omega⟩]
    have hge : ¬(Atw c + (w.val - c.ancillas) < Atw c) := by omega
    have hsub : Atw c + (w.val - c.ancillas) - Atw c = w.val - c.ancillas := by omega
    simp [hge, hsub]

/-- Environment encoding of a reduced density matrix `ρ` on bag `S` at table base `base`. -/
def TwTableEnc {n : Nat} (c : QuantumCircuit n) (base : Nat) (S : List (Fin (n + c.ancillas)))
    (ρ : RedDM) (e : Env) : Prop :=
  ∀ a b, a < 2 ^ S.length → b < 2 ^ S.length →
    ∀ j < Btw c, e (base + twCellOff c a b + j) = (toTC (Btw c) (ρ a b)).testBit j

/-- Base environment invariant preserved across all contraction steps:
    wire 0 is false, wire 1 is true, inputs at `[Atw, Wtw)` hold `x`, and all wires `≥ lim`
    below `Atw` are fresh false. -/
def TwEnvInv {n : Nat} (c : QuantumCircuit n) (x : Bits n) (lim : Nat) (e : Env) : Prop :=
  e 0 = false ∧ e 1 = true ∧
  (∀ i (hi : i < n), e (Atw c + i) = x.get ⟨i, hi⟩) ∧
  (∀ i, lim ≤ i → i < Atw c → e i = false)

/-- Condition-chain correctness for `twMergeCellNG`. -/
private theorem twMergeCond_spec {n : Nat} (c : QuantumCircuit n) (x : Bits n)
    {t a b : Nat} (ht : t < Ltw c) (ha : a < Dtw c) (hb : b < Dtw c)
    (e : Env)
    (hz : e 0 = false) (_h1 : e 1 = true)
    (hx : ∀ i (hi : i < n), e (Atw c + i) = x.get ⟨i, hi⟩)
    (hscr0 : ∀ j < 2 * (Ktw c + 1), e (twMergeScr c t + (a * Dtw c + b) * MSCRtw c + j) = false) :
    let W := workBagAt c t
    let own := ownerAt c t
    let cb := twMergeScr c t + (a * Dtw c + b) * MSCRtw c
    let condLoop := (List.range W.length).flatMap fun j =>
      match W[j]? with
      | none => []
      | some w =>
        let cIn := cb + 2 * j
        let nx := cb + 2 * j + 1
        let cOut := cb + 2 * (j + 1)
        if (own w).isSome then copyG cIn cOut
        else if w.val < c.ancillas then
          if !(a.testBit j) && !(b.testBit j) then copyG cIn cOut else []
        else
          if a.testBit j != b.testBit j then []
          else if a.testBit j then
            andG cIn (Atw c + (w.val - c.ancillas)) cOut
          else
            notG nx ++ copyG (Atw c + (w.val - c.ancillas)) nx ++ andG cIn nx cOut
    let e' := runN (Wtw c) (notG cb ++ condLoop) e
    e' (cb + 2 * W.length) =
      freshMatch (x.padZeros c.ancillas) W ((parentsAt c t).map (outBagAt c)) a b ∧
    (∀ i, ¬(cb ≤ i ∧ i < cb + 2 * (Ktw c + 1)) → e' i = e i) := by
  let W := workBagAt c t
  let own := ownerAt c t
  let cb := twMergeScr c t + (a * Dtw c + b) * MSCRtw c
  have hWle : W.length ≤ Ktw c := workBagAt_le_treewidth c ht
  have hcb_pos : 0 < cb := by unfold cb twMergeScr twStepBase; omega
  have hcb_hi : cb + 2 * (Ktw c + 1) ≤ Atw c := by
    have h1' := twMergeCell_range c (t := t) ha hb
    have h2' : twMergeBase c t ≤ twStepBase c (t + 1) := by
      rw [twStepBase_succ]; unfold twTabBase twTraceScr twGateBase twGateScr; omega
    have h3' := twStepBase_le_finalBase c (show t + 1 ≤ Ltw c by omega)
    have h4' : twFinalBase c ≤ Atw c := by unfold Atw OUTtw twDiffCarry twDiffBase twThrBase twT3Carry twT3Base twT2Carry twT2Base; omega
    have h5' : 2 * (Ktw c + 1) ≤ MSCRtw c := by unfold MSCRtw; omega
    unfold cb; omega
  have hcb_W : cb + 2 * (Ktw c + 1) ≤ Wtw c := by unfold Wtw; omega
  -- Equivalence of (own w).isSome with membership in parent outBags for w ∈ W
  have hown_iff : ∀ w ∈ W, (own w).isSome = ((parentsAt c t).map (outBagAt c)).any (fun B => decide (w ∈ B)) := by
    intro w hw
    apply Bool.eq_iff_iff.mpr
    rw [List.any_eq_true]
    have hgt : c.gates[t]? = some c.gates[t] := List.getElem?_eq_getElem ht
    constructor
    · intro hsome
      cases ho : own w with
      | none => rw [ho] at hsome; cases hsome
      | some s =>
        have hs_mem : s ∈ parentsAt c t := by
          unfold W workBagAt at hw; rw [hgt] at hw
          simp only [stepWorkBag, List.mem_filter, stepWorkPred, Bool.or_eq_true] at hw
          cases hw.2 with
          | inl hgw =>
            unfold parentsAt; rw [hgt]
            exact (mem_stepParents_iff (ownerAt c t) c.gates[t] s).mpr ⟨w, hgw, ho⟩
          | inr hm =>
            have hmo : (match ownerAt c t w with | none => false | some s => decide (s ∈ stepParents (ownerAt c t) c.gates[t])) = true := hm
            rw [show ownerAt c t w = some s from ho] at hmo
            unfold parentsAt; rw [hgt]; exact of_decide_eq_true hmo
        have hw_out : w ∈ outBagAt c s := (ownerAt_eq_outBag c t s ⟨w, ho⟩ w).mp ho
        exact ⟨outBagAt c s, List.mem_map.mpr ⟨s, hs_mem, rfl⟩, decide_eq_true_eq.mpr hw_out⟩
    · rintro ⟨B, hB, hmem⟩
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hB
      have hs_act : isActive c t s := by
        unfold parentsAt at hs; rw [hgt] at hs
        obtain ⟨u, _, hu⟩ := (mem_stepParents_iff (ownerAt c t) c.gates[t] s).mp hs
        exact ⟨u, hu⟩
      have ho := (ownerAt_eq_outBag c t s hs_act w).mpr (of_decide_eq_true hmem)
      show (ownerAt c t w).isSome = true
      rw [ho]; rfl
  -- Step 1: notG cb sets e1 cb = true
  let e1 := runN (Wtw c) (notG cb) e
  have he1_val : e1 cb = true := by
    have hrun := notG_run (W := Wtw c) (t := cb) e hz (by omega) hcb_pos cb
    simp only [↓reduceIte] at hrun
    have h0 : e cb = false := by simpa [cb] using hscr0 0 (by omega)
    rw [h0] at hrun; exact hrun
  have he1_fr : ∀ i, i ≠ cb → e1 i = e i := fun i hi => by
    have hrun := notG_run (W := Wtw c) (t := cb) e hz (by omega) hcb_pos i
    simp only [ite_eq_right hi] at hrun
    exact hrun
  -- Step 2: induction over j ∈ [0, W.length]
  let pBool (k : Nat) : Bool :=
    (W.take k).all fun w =>
      if ((parentsAt c t).map (outBagAt c)).any (fun B => decide (w ∈ B)) then true
      else
        let i := idxOf W w
        (a.testBit i == (x.padZeros c.ancillas).get w) && (b.testBit i == (x.padZeros c.ancillas).get w)
  let Inv (k : Nat) (ek : Env) : Prop :=
    ek 0 = false ∧
    ek (cb + 2 * k) = pBool k ∧
    (∀ j, 2 * k < j → j < 2 * (Ktw c + 1) → ek (cb + j) = false) ∧
    (∀ i, ¬(cb ≤ i ∧ i < cb + 2 * (Ktw c + 1)) → ek i = e i)
  have hInv0 : Inv 0 e1 := by
    refine ⟨by rw [he1_fr 0 (by omega)]; exact hz, by simpa [pBool] using he1_val,
      fun j hj1 hj2 => by rw [he1_fr (cb + j) (by omega)]; exact hscr0 j hj2,
      fun i hi => he1_fr i (by omega)⟩
  let stepF (j : Nat) : List NG :=
    match W[j]? with
    | none => []
    | some w =>
      let cIn := cb + 2 * j
      let nx := cb + 2 * j + 1
      let cOut := cb + 2 * (j + 1)
      if (own w).isSome then copyG cIn cOut
      else if w.val < c.ancillas then
        if !(a.testBit j) && !(b.testBit j) then copyG cIn cOut else []
      else
        if a.testBit j != b.testBit j then []
        else if a.testBit j then
          andG cIn (Atw c + (w.val - c.ancillas)) cOut
        else
          notG nx ++ copyG (Atw c + (w.val - c.ancillas)) nx ++ andG cIn nx cOut
  have hloop := loop_inv (W := Wtw c) stepF Inv W.length e1 hInv0 (fun k ek hk ⟨hzk, hval, hzero, hfr⟩ => by
    have hgt_w : W[k]? = some W[k] := List.getElem?_eq_getElem hk
    let w := W[k]
    have hw_mem : w ∈ W := List.getElem_mem hk
    have hidx : idxOf W w = k := idxOf_getElem (workBagAt_nodup c t) hk
    have hp_step : pBool (k + 1) =
        (pBool k &&
          if ((parentsAt c t).map (outBagAt c)).any (fun B => decide (w ∈ B)) then true
          else (a.testBit k == (x.padZeros c.ancillas).get w) && (b.testBit k == (x.padZeros c.ancillas).get w)) := by
      unfold pBool
      rw [List.take_succ_eq_append_getElem hk, List.all_append, List.all_cons, List.all_nil, Bool.and_true, hidx]
    have hpad : (x.padZeros c.ancillas).get w =
        if h : w.val < c.ancillas then false else x.get ⟨w.val - c.ancillas, by have := w.isLt; omega⟩ := by
      have haux : ∀ (m0 : Nat) (i : Fin (n + m0)),
          (x.padZeros m0).get i = if h : i.val < m0 then false else x.get ⟨i.val - m0, by have := i.isLt; omega⟩ := by
        intro m0; induction m0 with
        | zero => intro i; simp [Bits.padZeros]
        | succ m0 ihm =>
          intro i
          cases i with | mk idx hidx' =>
            cases idx with
            | zero => rfl
            | succ j =>
              have := ihm ⟨j, by omega⟩
              simp only [Bits.padZeros, Bits.get] at this ⊢
              by_cases hj : j < m0
              · have h1 : j + 1 < m0 + 1 := by omega
                simp [hj, h1] at this ⊢; exact this
              · have h1 : ¬(j + 1 < m0 + 1) := by omega
                simp [hj, h1] at this ⊢
                have hsub : j + 1 - (m0 + 1) = j - m0 := by omega
                simpa [hsub] using this
      exact haux c.ancillas w
    dsimp only [stepF]
    rw [hgt_w]
    dsimp only
    change Inv (k + 1) (runN (Wtw c) (if (own w).isSome = true then copyG (cb + 2 * k) (cb + 2 * (k + 1)) else
      if w.val < c.ancillas then if (!a.testBit k && !b.testBit k) = true then copyG (cb + 2 * k) (cb + 2 * (k + 1)) else []
      else if (a.testBit k != b.testBit k) = true then []
      else if a.testBit k = true then andG (cb + 2 * k) (Atw c + (w.val - c.ancillas)) (cb + 2 * (k + 1))
      else notG (cb + 2 * k + 1) ++ copyG (Atw c + (w.val - c.ancillas)) (cb + 2 * k + 1) ++ andG (cb + 2 * k) (cb + 2 * k + 1) (cb + 2 * (k + 1))) ek)
    by_cases hsome : (own w).isSome = true
    · simp only [hsome, ↓reduceIte]
      have hany : ((parentsAt c t).map (outBagAt c)).any (fun B => decide (w ∈ B)) = true := by
        rw [← hown_iff w hw_mem]; exact hsome
      have hc := copyG_run (W := Wtw c) (a := cb + 2 * k) (t := cb + 2 * (k + 1)) ek hzk (by omega) (by omega) (by omega) (by omega)
      refine ⟨by rw [hc 0, ite_eq_right (by omega)]; exact hzk, ?_, ?_, ?_⟩
      · rw [hc (cb + 2 * (k + 1))]
        simp only [↓reduceIte, hzero (2 * (k + 1)) (by omega) (by omega), hval, hp_step]
        simp [hany]
      · intro j hj1 hj2; rw [hc (cb + j), ite_eq_right (by omega)]; exact hzero j (by omega) hj2
      · intro i hi; rw [hc i, ite_eq_right (by omega)]; exact hfr i hi
    · have hsomeF : (own w).isSome = false := by cases h' : (own w).isSome <;> simp_all
      have hanyF : ((parentsAt c t).map (outBagAt c)).any (fun B => decide (w ∈ B)) = false := by
        rw [← hown_iff w hw_mem]; exact hsomeF
      simp only [hsomeF, Bool.false_eq_true, ↓reduceIte]
      by_cases hanc : w.val < c.ancillas
      · simp only [hanc, ↓reduceIte]
        have hgetF : (x.padZeros c.ancillas).get w = false := by rw [hpad]; simp [hanc]
        by_cases hab : (!(a.testBit k) && !(b.testBit k)) = true
        · simp only [hab, ↓reduceIte]
          have haF : a.testBit k = false := by cases ha' : a.testBit k <;> simp [ha'] at hab ⊢
          have hbF : b.testBit k = false := by cases hb' : b.testBit k <;> simp [hb'] at hab ⊢
          have hc := copyG_run (W := Wtw c) (a := cb + 2 * k) (t := cb + 2 * (k + 1)) ek hzk (by omega) (by omega) (by omega) (by omega)
          refine ⟨by rw [hc 0, ite_eq_right (by omega)]; exact hzk, ?_, ?_, ?_⟩
          · rw [hc (cb + 2 * (k + 1))]
            simp only [↓reduceIte, hzero (2 * (k + 1)) (by omega) (by omega), hval, hp_step]
            simp [hanyF, hgetF, haF, hbF]
          · intro j hj1 hj2; rw [hc (cb + j), ite_eq_right (by omega)]; exact hzero j (by omega) hj2
          · intro i hi; rw [hc i, ite_eq_right (by omega)]; exact hfr i hi
        · simp only [hab, Bool.false_eq_true, ↓reduceIte, runN_nil]
          have hfalse : ((a.testBit k == false) && (b.testBit k == false)) = false := by
            cases ha' : a.testBit k <;> cases hb' : b.testBit k <;> simp [ha', hb'] at hab ⊢
          refine ⟨hzk, ?_, fun j hj1 hj2 => hzero j (by omega) hj2, hfr⟩
          rw [hzero (2 * (k + 1)) (by omega) (by omega), hp_step, hanyF, ite_eq_right (by decide),
              hgetF, hfalse, Bool.and_false]
      · simp only [hanc, ↓reduceIte]
        have hwlt : w.val - c.ancillas < n := by have := w.isLt; omega
        have hwx_W : Atw c + (w.val - c.ancillas) < Wtw c := by unfold Wtw; omega
        have hwx_pos : 0 < Atw c + (w.val - c.ancillas) := by omega
        have hgetX : (x.padZeros c.ancillas).get w = x.get ⟨w.val - c.ancillas, hwlt⟩ := by
          rw [hpad]; simp [hanc]
        have hex : ek (Atw c + (w.val - c.ancillas)) = x.get ⟨w.val - c.ancillas, hwlt⟩ := by
          rw [hfr _ (by omega)]; exact hx (w.val - c.ancillas) hwlt
        by_cases hne : (a.testBit k != b.testBit k) = true
        · simp only [hne, ↓reduceIte, runN_nil]
          have hfalse : ((a.testBit k == x.get ⟨w.val - c.ancillas, hwlt⟩) &&
              (b.testBit k == x.get ⟨w.val - c.ancillas, hwlt⟩)) = false := by
            cases ha' : a.testBit k <;> cases hb' : b.testBit k <;>
              cases hx' : x.get ⟨w.val - c.ancillas, hwlt⟩ <;> simp [ha', hb'] at hne ⊢
          refine ⟨hzk, ?_, fun j hj1 hj2 => hzero j (by omega) hj2, hfr⟩
          rw [hzero (2 * (k + 1)) (by omega) (by omega), hp_step, hanyF, ite_eq_right (by decide),
              hgetX, hfalse, Bool.and_false]
        · have heq_ab : a.testBit k = b.testBit k := by
            cases ha' : a.testBit k <;> cases hb' : b.testBit k <;> simp [ha', hb'] at hne ⊢
          have hneF : (a.testBit k != b.testBit k) = false := by cases h' : (a.testBit k != b.testBit k) <;> simp_all
          simp only [hneF, Bool.false_eq_true, ↓reduceIte]
          cases ha' : a.testBit k
          · -- a[k] = false, b[k] = false: need !x
            simp only [Bool.false_eq_true, ↓reduceIte, runN_append]
            have h1n := notG_run (W := Wtw c) (t := cb + 2 * k + 1) ek hzk (by omega) (by omega)
            let ek1 := runN (Wtw c) (notG (cb + 2 * k + 1)) ek
            have hzk1 : ek1 0 = false := by dsimp only [ek1]; rw [h1n 0, ite_eq_right (by omega)]; exact hzk
            have h2c := copyG_run (W := Wtw c) (a := Atw c + (w.val - c.ancillas)) (t := cb + 2 * k + 1)
              ek1 hzk1 hwx_W (by omega) (by omega) (by omega)
            let ek2 := runN (Wtw c) (copyG (Atw c + (w.val - c.ancillas)) (cb + 2 * k + 1)) ek1
            have hzk2 : ek2 0 = false := by dsimp only [ek2]; rw [h2c 0, ite_eq_right (by omega)]; exact hzk1
            have h3a := andG_run (W := Wtw c) (a := cb + 2 * k) (b := cb + 2 * k + 1) (t := cb + 2 * (k + 1))
              ek2 hzk2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            refine ⟨by rw [h3a 0, ite_eq_right (by omega)]; exact hzk2, ?_, ?_, ?_⟩
            · rw [h3a (cb + 2 * (k + 1))]
              simp only [↓reduceIte]
              have hcIn : ek2 (cb + 2 * k) = pBool k := by
                dsimp only [ek2]; rw [h2c (cb + 2 * k), ite_eq_right (by omega)]
                dsimp only [ek1]; rw [h1n (cb + 2 * k), ite_eq_right (by omega)]; exact hval
              have hnx : ek2 (cb + 2 * k + 1) = !(x.get ⟨w.val - c.ancillas, hwlt⟩) := by
                dsimp only [ek2]; rw [h2c (cb + 2 * k + 1)]; simp only [↓reduceIte]
                dsimp only [ek1]; rw [h1n (cb + 2 * k + 1)]; simp only [↓reduceIte]
                have h0' : ek (cb + 2 * k + 1) = false := by
                  simpa [Nat.add_assoc] using hzero (2 * k + 1) (by omega) (by omega)
                rw [h0', h1n (Atw c + (w.val - c.ancillas)), ite_eq_right (by omega), hex]
                cases x.get ⟨w.val - c.ancillas, hwlt⟩ <;> rfl
              have hcOut0 : ek2 (cb + 2 * (k + 1)) = false := by
                dsimp only [ek2]; rw [h2c (cb + 2 * (k + 1)), ite_eq_right (by omega)]
                dsimp only [ek1]; rw [h1n (cb + 2 * (k + 1)), ite_eq_right (by omega)]
                exact hzero (2 * (k + 1)) (by omega) (by omega)
              rw [hcIn, hnx, hcOut0, Bool.false_xor, hp_step, hanyF, hgetX, ← heq_ab, ha']
              cases x.get ⟨w.val - c.ancillas, hwlt⟩ <;> simp
            · intro j hj1 hj2
              rw [h3a (cb + j), ite_eq_right (by omega)]
              dsimp only [ek2]; rw [h2c (cb + j), ite_eq_right (by omega)]
              dsimp only [ek1]; rw [h1n (cb + j), ite_eq_right (by omega)]
              exact hzero j (by omega) hj2
            · intro i hi
              rw [h3a i, ite_eq_right (by omega)]
              dsimp only [ek2]; rw [h2c i, ite_eq_right (by omega)]
              dsimp only [ek1]; rw [h1n i, ite_eq_right (by omega)]
              exact hfr i hi
          · -- a[k] = true, b[k] = true: need x
            simp only [↓reduceIte]
            have h3a := andG_run (W := Wtw c) (a := cb + 2 * k) (b := Atw c + (w.val - c.ancillas)) (t := cb + 2 * (k + 1)) ek hzk (by omega) hwx_W (by omega) (by omega) (by omega) (by omega)
            refine ⟨by rw [h3a 0, ite_eq_right (by omega)]; exact hzk, ?_, ?_, ?_⟩
            · rw [h3a (cb + 2 * (k + 1))]
              simp only [↓reduceIte, hval, hex, hzero (2 * (k + 1)) (by omega) (by omega),
                  hp_step, hanyF, hgetX, ← heq_ab]
              cases x.get ⟨w.val - c.ancillas, hwlt⟩ <;> simp [ha']
            · intro j hj1 hj2; rw [h3a (cb + j), ite_eq_right (by omega)]; exact hzero j (by omega) hj2
            · intro i hi; rw [h3a i, ite_eq_right (by omega)]; exact hfr i hi)
  dsimp only
  rw [runN_append]
  refine ⟨?_, hloop.2.2.2⟩
  rw [hloop.2.1]
  unfold pBool freshMatch
  simp only [List.take_length]; rfl

/-- Correctness of `twMergeCellNG`. -/
private theorem twMergeCell_spec {n : Nat} (c : QuantumCircuit n) (x : Bits n)
    {t a b : Nat} (ht : t < Ltw c) (ha : a < 2 ^ (workBagAt c t).length)
    (hb : b < 2 ^ (workBagAt c t).length) (e : Env)
    (hz : e 0 = false) (h1 : e 1 = true)
    (hx : ∀ i (hi : i < n), e (Atw c + i) = x.get ⟨i, hi⟩)
    (htabs : ∀ s < t, TwTableEnc c (twTabBase c s) (outBagAt c s) (twTableAt c x s) e)
    (hscr0 : ∀ j < MSCRtw c, e (twMergeScr c t + (a * Dtw c + b) * MSCRtw c + j) = false)
    (hdst0 : ∀ j < Btw c, e (twMergeBase c t + twCellOff c a b + j) = false) :
    let e' := runN (Wtw c) (twMergeCellNG c t a b) e
    let M := dmMerge (x.padZeros c.ancillas) (workBagAt c t)
      ((parentsAt c t).map fun s => (outBagAt c s, twTableAt c x s))
    (∀ j < Btw c, e' (twMergeBase c t + twCellOff c a b + j) = (toTC (Btw c) (M a b)).testBit j) ∧
    (∀ i, ¬(twMergeScr c t + (a * Dtw c + b) * MSCRtw c ≤ i ∧
            i < twMergeScr c t + (a * Dtw c + b) * MSCRtw c + MSCRtw c) →
          ¬(twMergeBase c t + twCellOff c a b ≤ i ∧
            i < twMergeBase c t + twCellOff c a b + Btw c) → e' i = e i) := by
  have hWle : (workBagAt c t).length ≤ Ktw c := workBagAt_le_treewidth c ht
  have haD : a < Dtw c := Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hWle)
  have hbD : b < Dtw c := Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) hWle)
  let W := workBagAt c t
  let cb := twMergeScr c t + (a * Dtw c + b) * MSCRtw c
  let condW := cb + 2 * W.length
  let m1 := cb + 2 * (Ktw c + 1)
  let m2 := m1 + MULStw c
  let dst := twMergeBase c t + twCellOff c a b
  have hcb_hi := twMergeCell_range c (t := t) haD hbD
  have hdst_hi := twCellOff_add_le c haD hbD
  have hdst_W : dst + Btw c ≤ Wtw c := by
    have h1' : twMergeBase c t + TBYTEStw c ≤ twStepBase c (t + 1) := by
      rw [twStepBase_succ]; unfold twTabBase twTraceScr twGateBase twGateScr; omega
    have h2' := twStepBase_le_finalBase c (show t + 1 ≤ Ltw c by omega)
    have h3' : twFinalBase c ≤ Wtw c := by
      unfold Wtw Atw OUTtw twDiffCarry twDiffBase twThrBase twT3Carry twT3Base twT2Carry twT2Base; omega
    unfold dst; omega
  have hcb_pos : 0 < cb := by unfold cb twMergeScr twStepBase; omega
  have hdst_pos : 0 < dst := by unfold dst twMergeBase twMergeScr twStepBase; omega
  have hB1 : 1 ≤ Btw c := by unfold Btw; omega
  have hcond := twMergeCond_spec c x ht haD hbD e hz h1 hx (fun j hj => hscr0 j (by unfold MSCRtw; omega))
  let e1 := runN (Wtw c) (notG cb ++ (List.range W.length).flatMap fun j =>
    match W[j]? with
    | none => []
    | some w =>
      let cIn := cb + 2 * j
      let nx := cb + 2 * j + 1
      let cOut := cb + 2 * (j + 1)
      if (ownerAt c t w).isSome then copyG cIn cOut
      else if w.val < c.ancillas then
        if !(a.testBit j) && !(b.testBit j) then copyG cIn cOut else []
      else
        if a.testBit j != b.testBit j then []
        else if a.testBit j then
          andG cIn (Atw c + (w.val - c.ancillas)) cOut
        else
          notG nx ++ copyG (Atw c + (w.val - c.ancillas)) nx ++ andG cIn nx cOut) e
  have hMSCR : 2 * (Ktw c + 1) + 2 * MULStw c = MSCRtw c := rfl
  have hMULS : MULSTRIDE (Btw c) = MULStw c := rfl
  have hcb_lt_dst : cb + MSCRtw c ≤ dst := by dsimp only [cb, dst]; omega
  have hWle' : W.length ≤ Ktw c := hWle
  have hcondW_lt_dst : condW < dst := by dsimp only [condW]; omega
  have hcondW_pos : 0 < condW := by dsimp only [condW]; omega
  have hcondW_lt_m1 : condW < m1 := by dsimp only [condW, m1]; omega
  have hm1_hi : m1 + MULSTRIDE (Btw c) ≤ dst := by dsimp only [m1]; omega
  have hm2_hi : m2 + MULSTRIDE (Btw c) ≤ dst := by dsimp only [m2, m1]; omega
  have he1_z : e1 0 = false := by dsimp only [e1]; rw [hcond.2 0 (by dsimp only [cb] at hcb_pos; omega)]; exact hz
  have he1_c : e1 condW = freshMatch (x.padZeros c.ancillas) W ((parentsAt c t).map (outBagAt c)) a b := hcond.1
  have he1_m1 : ∀ j < MULStw c, e1 (m1 + j) = false := fun j hj => by
    dsimp only [e1, m1]; rw [hcond.2 _ (by dsimp only [cb]; omega)]
    simpa [cb, Nat.add_assoc] using hscr0 (2 * (Ktw c + 1) + j) (by omega)
  have he1_m2 : ∀ j < MULStw c, e1 (m2 + j) = false := fun j hj => by
    dsimp only [e1, m2, m1]; rw [hcond.2 _ (by dsimp only [cb]; omega)]
    simpa [cb, Nat.add_assoc] using hscr0 (2 * (Ktw c + 1) + MULStw c + j) (by omega)
  have he1_dst : ∀ j < Btw c, e1 (dst + j) = false := fun j hj => by
    dsimp only [e1]; rw [hcond.2 (dst + j) (by dsimp only [cb] at hcb_lt_dst; omega)]; exact hdst0 j hj
  have htab_e1 : ∀ s < t, TwTableEnc c (twTabBase c s) (outBagAt c s) (twTableAt c x s) e1 := by
    intro s hs a0 b0 ha0 hb0 j hj
    have hs_le := twTabBase_le_stepBase c hs
    have hOle := outBagAt_le_treewidth c (Nat.lt_trans hs ht)
    have ha0D : a0 < Dtw c := Nat.lt_of_lt_of_le ha0 (Nat.pow_le_pow_right (by decide) hOle)
    have hb0D : b0 < Dtw c := Nat.lt_of_lt_of_le hb0 (Nat.pow_le_pow_right (by decide) hOle)
    have hco := twCellOff_add_le c ha0D hb0D
    have hlt_cb : twTabBase c s + twCellOff c a0 b0 + j < cb := by dsimp only [cb, twMergeScr]; omega
    dsimp only [e1]; rw [hcond.2 _ (by dsimp only [cb] at hlt_cb; omega)]
    exact htabs s hs a0 b0 ha0 hb0 j hj
  have hps_le := parentsAt_length_le c t
  have hps_lt : ∀ s ∈ parentsAt c t, s < t := fun s hs => parentsAt_lt c t s hs
  unfold twMergeCellNG
  dsimp only
  rw [runN_append]
  -- Case split on parentsAt c t (length ≤ 3)
  cases hps : parentsAt c t with
  | nil =>
    have hc := copyG_run (W := Wtw c) (a := condW) (t := dst) e1 he1_z
      (by omega) (by omega) (by omega) (by omega)
    refine ⟨fun j hj => ?_, fun i hi1 hi2 => ?_⟩
    · simp only [dmMerge]
      rw [hps, List.map_nil] at he1_c
      by_cases hj0 : j = 0
      · subst hj0
        have hd0 : e1 dst = false := by simpa using he1_dst 0 hj
        rw [Nat.add_zero, hc dst]
        simp only [↓reduceIte, hd0, Bool.false_xor, he1_c]
        change freshMatch (x.padZeros c.ancillas) W [] a b = (toTC (Btw c) (if freshMatch (x.padZeros c.ancillas) W [] a b = true then 1 else 0)).testBit 0
        cases freshMatch (x.padZeros c.ancillas) W [] a b
        · simp [toTC_zero]
        · simp only [↓reduceIte, toTC_one hB1]; decide
      · rw [hc (dst + j), ite_eq_right (by omega), he1_dst j hj]
        change false = (toTC (Btw c) (if freshMatch (x.padZeros c.ancillas) W [] a b = true then 1 else 0)).testBit j
        cases freshMatch (x.padZeros c.ancillas) W [] a b
        · simp [toTC_zero]
        · simp only [↓reduceIte, toTC_one hB1]
          have h0 : 1 >>> j = 0 := by
            rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt (Nat.one_lt_two_pow hj0)
          simp [Nat.testBit, h0]
    · rw [hc i, ite_eq_right (by dsimp only [dst]; omega)]
      exact hcond.2 i (by omega)
  | cons s1 r1 =>
    have hs1 : s1 < t := hps_lt s1 (by rw [hps]; exact List.mem_cons_self ..)
    let r1w := twTabBase c s1 + twCellOff c (projBits (outBagAt c s1) W a) (projBits (outBagAt c s1) W b)
    have hr1_hi : r1w + Btw c ≤ cb := by
      have h1' := twTabBase_le_stepBase c hs1
      have hOle := outBagAt_le_treewidth c (Nat.lt_trans hs1 ht)
      have ha1 : projBits (outBagAt c s1) W a < Dtw c :=
        Nat.lt_of_lt_of_le (projBits_lt (outBagAt c s1) W a) (Nat.pow_le_pow_right (by decide) hOle)
      have hb1 : projBits (outBagAt c s1) W b < Dtw c :=
        Nat.lt_of_lt_of_le (projBits_lt (outBagAt c s1) W b) (Nat.pow_le_pow_right (by decide) hOle)
      have hco := twCellOff_add_le c ha1 hb1
      dsimp only [r1w, cb, twMergeScr]; omega
    have hr1_pos : 0 < r1w := by unfold r1w twTabBase twTraceScr twGateBase twGateScr twMergeBase twMergeScr twStepBase; omega
    have hr1_e1 : ∀ j < Btw c, e1 (r1w + j) =
        (toTC (Btw c) (twTableAt c x s1 (projBits (outBagAt c s1) W a) (projBits (outBagAt c s1) W b))).testBit j :=
      htab_e1 s1 hs1 _ _ (projBits_lt _ _ _) (projBits_lt _ _ _)
    cases r1 with
    | nil =>
      have hand := andRegG_spec (W := Wtw c) (B := Btw c) (cond := condW) (src := r1w) (dst := dst) e1
        he1_z (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)) he1_dst
      refine ⟨fun j hj => ?_, fun i hi1 hi2 => ?_⟩
      · rw [hand.1 j hj, he1_c, hr1_e1 j hj]
        simp only [dmMerge, hps, List.map_cons, List.map_nil, dmMergeAux, Int.mul_one]
        change (freshMatch (x.padZeros c.ancillas) W [outBagAt c s1] a b && _) = _
        cases hfm : freshMatch (x.padZeros c.ancillas) W [outBagAt c s1] a b
        · simp [W, toTC_zero]
        · simp [W]
      · rw [hand.2 i hi2]; exact hcond.2 i (by omega)
    | cons s2 r2 =>
      have hs2 : s2 < t := hps_lt s2 (by rw [hps]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
      let r2w := twTabBase c s2 + twCellOff c (projBits (outBagAt c s2) W a) (projBits (outBagAt c s2) W b)
      have hr2_hi : r2w + Btw c ≤ cb := by
        have h1' := twTabBase_le_stepBase c hs2
        have hOle := outBagAt_le_treewidth c (Nat.lt_trans hs2 ht)
        have ha2 : projBits (outBagAt c s2) W a < Dtw c :=
          Nat.lt_of_lt_of_le (projBits_lt (outBagAt c s2) W a) (Nat.pow_le_pow_right (by decide) hOle)
        have hb2 : projBits (outBagAt c s2) W b < Dtw c :=
          Nat.lt_of_lt_of_le (projBits_lt (outBagAt c s2) W b) (Nat.pow_le_pow_right (by decide) hOle)
        have hco := twCellOff_add_le c ha2 hb2
        dsimp only [r2w, cb, twMergeScr]; omega
      have hr2_pos : 0 < r2w := by unfold r2w twTabBase twTraceScr twGateBase twGateScr twMergeBase twMergeScr twStepBase; omega
      have hr2_e1 : ∀ j < Btw c, e1 (r2w + j) =
          (toTC (Btw c) (twTableAt c x s2 (projBits (outBagAt c s2) W a) (projBits (outBagAt c s2) W b))).testBit j :=
        htab_e1 s2 hs2 _ _ (projBits_lt _ _ _) (projBits_lt _ _ _)
      have hmul1 := mulRegG_spec (W := Wtw c) (B := Btw c) (xBase := r1w) (yBase := r2w) (scrBase := m1)
        (twTableAt c x s1 (projBits (outBagAt c s1) W a) (projBits (outBagAt c s1) W b))
        (twTableAt c x s2 (projBits (outBagAt c s2) W a) (projBits (outBagAt c s2) W b))
        e1 he1_z (by omega) (by omega) (by omega) (by dsimp only [m1]; omega)
        (Or.inl (by dsimp only [m1]; omega)) (Or.inl (by dsimp only [m1]; omega)) hr1_e1 hr2_e1 he1_m1
      let e2 := runN (Wtw c) (mulRegG (Btw c) r1w r2w m1) e1
      have he2_z : e2 0 = false := by dsimp only [e2]; rw [hmul1.2 0 (by dsimp only [m1]; omega)]; exact he1_z
      have he2_c : e2 condW = freshMatch (x.padZeros c.ancillas) W ((parentsAt c t).map (outBagAt c)) a b := by
        dsimp only [e2]; rw [hmul1.2 condW (by omega)]; exact he1_c
      have he2_dst : ∀ j < Btw c, e2 (dst + j) = false := fun j hj => by
        dsimp only [e2]; rw [hmul1.2 (dst + j) (by omega)]; exact he1_dst j hj
      have hmulOut1_hi : mulOut (Btw c) m1 + Btw c ≤ m2 := by
        have hstep : 2 * Btw c * Btw c + Btw c ≤ (2 * Btw c + 1) * Btw c := by
          simp only [Nat.add_mul, Nat.one_mul]; omega
        dsimp only [mulOut, m2, MULStw, MULSTRIDE]; omega
      cases r2 with
      | nil =>
        rw [runN_append]
        have hm2_dst : m2 ≤ dst := by omega
        have hand := andRegG_spec (W := Wtw c) (B := Btw c) (cond := condW) (src := mulOut (Btw c) m1) (dst := dst) e2
          he2_z (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)) he2_dst
        refine ⟨fun j hj => ?_, fun i hi1 hi2 => ?_⟩
        · change runN (Wtw c) (andRegG (Btw c) condW (mulOut (Btw c) m1) dst) e2 (dst + j) = _
          rw [hand.1 j hj, he2_c]
          dsimp only [e2]
          rw [hmul1.1 j hj]
          simp only [dmMerge, hps, List.map_cons, List.map_nil, dmMergeAux, Int.mul_one]
          change (freshMatch (x.padZeros c.ancillas) W [outBagAt c s1, outBagAt c s2] a b && _) = _
          cases hfm : freshMatch (x.padZeros c.ancillas) W [outBagAt c s1, outBagAt c s2] a b
          · simp [W, toTC_zero]
          · simp [W]
        · change runN (Wtw c) (andRegG (Btw c) condW (mulOut (Btw c) m1) dst) e2 i = _
          rw [hand.2 i hi2]
          dsimp only [e2]
          rw [hmul1.2 i (by dsimp only [m1, cb]; omega)]
          exact hcond.2 i (by omega)
      | cons s3 r3 =>
        cases r3 with
        | cons _ _ =>
          rw [hps] at hps_le; simp at hps_le
        | nil =>
          have hs3 : s3 < t := hps_lt s3 (by rw [hps]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
          let r3w := twTabBase c s3 + twCellOff c (projBits (outBagAt c s3) W a) (projBits (outBagAt c s3) W b)
          have hr3_hi : r3w + Btw c ≤ cb := by
            have h1' := twTabBase_le_stepBase c hs3
            have hOle := outBagAt_le_treewidth c (Nat.lt_trans hs3 ht)
            have ha3 : projBits (outBagAt c s3) W a < Dtw c :=
              Nat.lt_of_lt_of_le (projBits_lt (outBagAt c s3) W a) (Nat.pow_le_pow_right (by decide) hOle)
            have hb3 : projBits (outBagAt c s3) W b < Dtw c :=
              Nat.lt_of_lt_of_le (projBits_lt (outBagAt c s3) W b) (Nat.pow_le_pow_right (by decide) hOle)
            have hco := twCellOff_add_le c ha3 hb3
            dsimp only [r3w, cb, twMergeScr]; omega
          have hr3_pos : 0 < r3w := by unfold r3w twTabBase twTraceScr twGateBase twGateScr twMergeBase twMergeScr twStepBase; omega
          have hr3_e2 : ∀ j < Btw c, e2 (r3w + j) =
              (toTC (Btw c) (twTableAt c x s3 (projBits (outBagAt c s3) W a) (projBits (outBagAt c s3) W b))).testBit j := fun j hj => by
            dsimp only [e2]; rw [hmul1.2 (r3w + j) (by dsimp only [m1]; omega)]
            exact htab_e1 s3 hs3 _ _ (projBits_lt _ _ _) (projBits_lt _ _ _) j hj
          have he2_m2 : ∀ j < MULStw c, e2 (m2 + j) = false := fun j hj => by
            dsimp only [e2]; rw [hmul1.2 (m2 + j) (by dsimp only [m2]; omega)]; exact he1_m2 j hj
          have hmul2 := mulRegG_spec (W := Wtw c) (B := Btw c) (xBase := mulOut (Btw c) m1) (yBase := r3w) (scrBase := m2)
            (twTableAt c x s1 (projBits (outBagAt c s1) W a) (projBits (outBagAt c s1) W b) *
             twTableAt c x s2 (projBits (outBagAt c s2) W a) (projBits (outBagAt c s2) W b))
            (twTableAt c x s3 (projBits (outBagAt c s3) W a) (projBits (outBagAt c s3) W b))
            e2 he2_z (by omega) (by omega) (by omega) (by dsimp only [m2, m1]; omega)
            (Or.inl hmulOut1_hi) (Or.inl (by dsimp only [m2, m1]; omega)) hmul1.1 hr3_e2 he2_m2
          let e3 := runN (Wtw c) (mulRegG (Btw c) (mulOut (Btw c) m1) r3w m2) e2
          have he3_z : e3 0 = false := by dsimp only [e3]; rw [hmul2.2 0 (by dsimp only [m2, m1]; omega)]; exact he2_z
          have he3_c : e3 condW = freshMatch (x.padZeros c.ancillas) W ((parentsAt c t).map (outBagAt c)) a b := by
            dsimp only [e3]; rw [hmul2.2 condW (by dsimp only [m2]; omega)]; exact he2_c
          have he3_dst : ∀ j < Btw c, e3 (dst + j) = false := fun j hj => by
            dsimp only [e3]; rw [hmul2.2 (dst + j) (by omega)]; exact he2_dst j hj
          have hmulOut2_hi : mulOut (Btw c) m2 + Btw c ≤ dst := by
            have hstep : 2 * Btw c * Btw c + Btw c ≤ MULSTRIDE (Btw c) := by
              unfold MULSTRIDE; simp only [Nat.add_mul, Nat.one_mul]; omega
            dsimp only [mulOut]; unfold MULStw at hm2_hi; omega
          rw [runN_append, runN_append]
          have hand := andRegG_spec (W := Wtw c) (B := Btw c) (cond := condW) (src := mulOut (Btw c) m2) (dst := dst) e3
            he3_z (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl hmulOut2_hi) he3_dst
          refine ⟨fun j hj => ?_, fun i hi1 hi2 => ?_⟩
          · change runN (Wtw c) (andRegG (Btw c) condW (mulOut (Btw c) m2) dst) e3 (dst + j) = _
            rw [hand.1 j hj, he3_c]
            dsimp only [e3]
            rw [hmul2.1 j hj]
            simp only [dmMerge, hps, List.map_cons, List.map_nil, dmMergeAux, Int.mul_one, Int.mul_assoc]
            change (freshMatch (x.padZeros c.ancillas) W [outBagAt c s1, outBagAt c s2, outBagAt c s3] a b && _) = _
            cases hfm : freshMatch (x.padZeros c.ancillas) W [outBagAt c s1, outBagAt c s2, outBagAt c s3] a b
            · simp [W, toTC_zero]
            · simp [W]
          · change runN (Wtw c) (andRegG (Btw c) condW (mulOut (Btw c) m2) dst) e3 i = _
            rw [hand.2 i hi2]
            dsimp only [e3]; rw [hmul2.2 i (by dsimp only [m2, m1, cb]; omega)]
            dsimp only [e2]; rw [hmul1.2 i (by dsimp only [m1, cb]; omega)]
            exact hcond.2 i (by omega)

/-- Correctness of twMergeStageNG. -/
private theorem twMergeStage_spec {n : Nat} (c : QuantumCircuit n) (x : Bits n)
    {t : Nat} (ht : t < Ltw c) (e : Env)
    (hz : e 0 = false) (h1 : e 1 = true)
    (hx : ∀ i (hi : i < n), e (Atw c + i) = x.get ⟨i, hi⟩)
    (htabs : ∀ s < t, TwTableEnc c (twTabBase c s) (outBagAt c s) (twTableAt c x s) e)
    (hzero : ∀ i, twMergeScr c t ≤ i → i < twMergeBase c t + TBYTEStw c → e i = false) :
    let e' := runN (Wtw c) (twMergeStageNG c t) e
    let M := dmMerge (x.padZeros c.ancillas) (workBagAt c t)
      ((parentsAt c t).map fun s => (outBagAt c s, twTableAt c x s))
    TwTableEnc c (twMergeBase c t) (workBagAt c t) M e' ∧
    (∀ i, i < twMergeScr c t ∨ twMergeBase c t + TBYTEStw c ≤ i → e' i = e i) := by
  let W := workBagAt c t
  let dW := 2 ^ W.length
  let M := dmMerge (x.padZeros c.ancillas) W
    ((parentsAt c t).map fun s => (outBagAt c s, twTableAt c x s))
  have hWle : W.length ≤ Ktw c := workBagAt_le_treewidth c ht
  have hdW : dW ≤ Dtw c := Nat.pow_le_pow_right (by decide) hWle
  have hms_lt : twMergeScr c t + CELLStw c * MSCRtw c = twMergeBase c t := rfl
  have hms_pos : 0 < twMergeScr c t := by unfold twMergeScr twStepBase; omega
  have hmb_le_A : twMergeBase c t + TBYTEStw c ≤ Atw c := by
    have h1' : twMergeBase c t + TBYTEStw c ≤ twStepBase c (t + 1) := by
      rw [twStepBase_succ]; unfold twTabBase twTraceScr twGateBase twGateScr; omega
    have h2' := twStepBase_le_finalBase c (show t + 1 ≤ Ltw c by omega)
    have h3' : twFinalBase c ≤ Atw c := by
      unfold Atw OUTtw twDiffCarry twDiffBase twThrBase twT3Carry twT3Base twT2Carry twT2Base; omega
    omega
  unfold twMergeStageNG
  have hInv : ∀ k ≤ dW,
      let ek := runN (Wtw c) ((List.range k).flatMap fun a =>
        (List.range dW).flatMap fun b => twMergeCellNG c t a b) e
      (∀ a b, a < k → b < dW → ∀ j < Btw c,
        ek (twMergeBase c t + twCellOff c a b + j) = (toTC (Btw c) (M a b)).testBit j) ∧
      (∀ a b, k ≤ a → a < dW → b < dW → ∀ j < Btw c,
        ek (twMergeBase c t + twCellOff c a b + j) = false) ∧
      (∀ a b, k ≤ a → a < dW → b < dW → ∀ j < MSCRtw c,
        ek (twMergeScr c t + (a * Dtw c + b) * MSCRtw c + j) = false) ∧
      (∀ i, i < twMergeScr c t ∨ twMergeBase c t + TBYTEStw c ≤ i → ek i = e i) := by
    intro k hk
    induction k with
    | zero =>
      simp only [List.range_zero, List.flatMap_nil, runN_nil]
      refine ⟨fun _ _ ha _ _ _ => by omega, fun a b _ ha hb j hj => ?_, fun a b _ ha hb j hj => ?_, fun _ _ => trivial⟩
      · have hco := twCellOff_add_le c (Nat.lt_of_lt_of_le ha hdW) (Nat.lt_of_lt_of_le hb hdW)
        exact hzero _ (by omega) (by omega)
      · have hcr := twMergeCell_range c (t := t) (Nat.lt_of_lt_of_le ha hdW) (Nat.lt_of_lt_of_le hb hdW)
        exact hzero _ (by omega) (by omega)
    | succ a' ih =>
      obtain ⟨hDoneA, hRemDstA, hRemScrA, hFrA⟩ := ih (by omega)
      simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, runN_append]
      let ea := runN (Wtw c) ((List.range a').flatMap fun a =>
        (List.range dW).flatMap fun b => twMergeCellNG c t a b) e
      have hInvB : ∀ r ≤ dW,
          let er := runN (Wtw c) ((List.range r).flatMap fun b => twMergeCellNG c t a' b) ea
          (∀ a0 b0, a0 < a' → b0 < dW → ∀ j < Btw c,
            er (twMergeBase c t + twCellOff c a0 b0 + j) = (toTC (Btw c) (M a0 b0)).testBit j) ∧
          (∀ b0, b0 < r → ∀ j < Btw c,
            er (twMergeBase c t + twCellOff c a' b0 + j) = (toTC (Btw c) (M a' b0)).testBit j) ∧
          (∀ a0 b0, (a0 = a' ∧ r ≤ b0 ∨ a' < a0) → a0 < dW → b0 < dW → ∀ j < Btw c,
            er (twMergeBase c t + twCellOff c a0 b0 + j) = false) ∧
          (∀ a0 b0, (a0 = a' ∧ r ≤ b0 ∨ a' < a0) → a0 < dW → b0 < dW → ∀ j < MSCRtw c,
            er (twMergeScr c t + (a0 * Dtw c + b0) * MSCRtw c + j) = false) ∧
          (∀ i, i < twMergeScr c t ∨ twMergeBase c t + TBYTEStw c ≤ i → er i = e i) := by
        intro r hr
        induction r with
        | zero =>
          simp only [List.range_zero, List.flatMap_nil, runN_nil]
          refine ⟨hDoneA, fun _ hb _ _ => by omega,
            fun a0 b0 hcond ha0 hb0 j hj => hRemDstA a0 b0 (by rcases hcond with ⟨rfl, _⟩ | hlt <;> omega) ha0 hb0 j hj,
            fun a0 b0 hcond ha0 hb0 j hj => hRemScrA a0 b0 (by rcases hcond with ⟨rfl, _⟩ | hlt <;> omega) ha0 hb0 j hj,
            hFrA⟩
        | succ b' ihB =>
          obtain ⟨hDA, hDB, hRD, hRS, hFrB⟩ := ihB (by omega)
          simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, runN_append]
          let eb := runN (Wtw c) ((List.range b').flatMap fun b => twMergeCellNG c t a' b) ea
          have ha'lt : a' < dW := by omega
          have hb'lt : b' < dW := by omega
          have hzb : eb 0 = false := by dsimp only [eb]; rw [hFrB 0 (Or.inl (by omega))]; exact hz
          have h1b : eb 1 = true := by dsimp only [eb]; rw [hFrB 1 (Or.inl (by unfold twMergeScr twStepBase; omega))]; exact h1
          have hxb : ∀ i (hi : i < n), eb (Atw c + i) = x.get ⟨i, hi⟩ := fun i hi => by
            dsimp only [eb]; rw [hFrB (Atw c + i) (Or.inr (by omega))]; exact hx i hi
          have htabsb : ∀ s < t, TwTableEnc c (twTabBase c s) (outBagAt c s) (twTableAt c x s) eb := by
            intro s hs a0 b0 ha0 hb0 j hj
            have hs_le := twTabBase_le_stepBase c hs
            have hOle := outBagAt_le_treewidth c (Nat.lt_trans hs ht)
            have hco := twCellOff_add_le c
              (Nat.lt_of_lt_of_le ha0 (Nat.pow_le_pow_right (by decide) hOle))
              (Nat.lt_of_lt_of_le hb0 (Nat.pow_le_pow_right (by decide) hOle))
            dsimp only [eb]; rw [hFrB _ (Or.inl (by unfold twMergeScr; omega))]
            exact htabs s hs a0 b0 ha0 hb0 j hj
          have hStep := twMergeCell_spec c x ht ha'lt hb'lt eb hzb h1b hxb htabsb
            (hRS a' b' (Or.inl ⟨rfl, Nat.le_refl _⟩) ha'lt hb'lt)
            (hRD a' b' (Or.inl ⟨rfl, Nat.le_refl _⟩) ha'lt hb'lt)
          have hcr' := twMergeCell_range c (t := t) (Nat.lt_of_lt_of_le ha'lt hdW) (Nat.lt_of_lt_of_le hb'lt hdW)
          have hco' := twCellOff_add_le c (Nat.lt_of_lt_of_le ha'lt hdW) (Nat.lt_of_lt_of_le hb'lt hdW)
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · intro a0 b0 ha0 hb0 j hj
            have hlt : a0 * Dtw c + b0 < a' * Dtw c + b' := by
              have h1' : a0 * Dtw c + Dtw c ≤ a' * Dtw c := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
              have : b0 < Dtw c := Nat.lt_of_lt_of_le hb0 hdW
              omega
            have hdisj : twCellOff c a0 b0 + j < twCellOff c a' b' := by
              unfold twCellOff
              have : (a0 * Dtw c + b0 + 1) * Btw c ≤ (a' * Dtw c + b') * Btw c := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.succ_mul] at this; omega
            rw [hStep.2 _ (by omega) (by omega)]
            exact hDA a0 b0 ha0 hb0 j hj
          · intro b0 hb0 j hj
            by_cases heq : b0 = b'
            · subst heq; exact hStep.1 j hj
            · have hdisj : twCellOff c a' b0 + j < twCellOff c a' b' := by
                unfold twCellOff
                have : (a' * Dtw c + b0 + 1) * Btw c ≤ (a' * Dtw c + b') * Btw c := Nat.mul_le_mul_right _ (by omega)
                rw [Nat.succ_mul] at this; omega
              rw [hStep.2 _ (by omega) (by omega)]
              exact hDB b0 (by omega) j hj
          · intro a0 b0 hcond ha0 hb0 j hj
            have hgt : a' * Dtw c + b' < a0 * Dtw c + b0 := by
              rcases hcond with ⟨rfl, hle⟩ | hlt
              · omega
              · have h1' : a' * Dtw c + Dtw c ≤ a0 * Dtw c := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hlt
                have : b' < Dtw c := Nat.lt_of_lt_of_le hb'lt hdW
                omega
            have hdisj : twCellOff c a' b' + Btw c ≤ twCellOff c a0 b0 := by
              unfold twCellOff
              have : (a' * Dtw c + b' + 1) * Btw c ≤ (a0 * Dtw c + b0) * Btw c := Nat.mul_le_mul_right _ hgt
              rw [Nat.succ_mul] at this; omega
            rw [hStep.2 _ (by omega) (by omega)]
            exact hRD a0 b0 (by rcases hcond with ⟨rfl, hle⟩ | hlt; exact Or.inl ⟨rfl, by omega⟩; exact Or.inr hlt) ha0 hb0 j hj
          · intro a0 b0 hcond ha0 hb0 j hj
            have hgt : a' * Dtw c + b' < a0 * Dtw c + b0 := by
              rcases hcond with ⟨rfl, hle⟩ | hlt
              · omega
              · have h1' : a' * Dtw c + Dtw c ≤ a0 * Dtw c := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hlt
                have : b' < Dtw c := Nat.lt_of_lt_of_le hb'lt hdW
                omega
            have hdisj : (a' * Dtw c + b') * MSCRtw c + MSCRtw c ≤ (a0 * Dtw c + b0) * MSCRtw c := by
              rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hgt
            have hcr0 := twMergeCell_range c (t := t) (Nat.lt_of_lt_of_le ha0 hdW) (Nat.lt_of_lt_of_le hb0 hdW)
            rw [hStep.2 _ (by omega) (by omega)]
            exact hRS a0 b0 (by rcases hcond with ⟨rfl, hle⟩ | hlt; exact Or.inl ⟨rfl, by omega⟩; exact Or.inr hlt) ha0 hb0 j hj
          · intro i hi
            rw [hStep.2 i (by omega) (by omega)]
            exact hFrB i hi
      obtain ⟨hDA, hDB, hRD, hRS, hFrB⟩ := hInvB dW (Nat.le_refl _)
      refine ⟨fun a0 b0 ha0 hb0 j hj => ?_,
        fun a0 b0 hle ha0 hb0 j hj => hRD a0 b0 (Or.inr hle) ha0 hb0 j hj,
        fun a0 b0 hle ha0 hb0 j hj => hRS a0 b0 (Or.inr hle) ha0 hb0 j hj, hFrB⟩
      by_cases heq : a0 = a'
      · subst heq; exact hDB b0 hb0 j hj
      · exact hDA a0 b0 (by omega) hb0 j hj
  obtain ⟨hDone, _, _, hFr⟩ := hInv dW (Nat.le_refl _)
  exact ⟨hDone, hFr⟩

/-- Correctness of twGateCellNG. -/
private theorem twGateCell_spec {n : Nat} (c : QuantumCircuit n) (M : Nat → Nat → Int)
    {t a b : Nat} (ht : t < Ltw c) (ha : a < 2 ^ (workBagAt c t).length)
    (hb : b < 2 ^ (workBagAt c t).length) (e : Env)
    (hz : e 0 = false)
    (hM : TwTableEnc c (twMergeBase c t) (workBagAt c t) M e)
    (hscr0 : ∀ j < GSCRtw c, e (twGateScr c t + (a * Dtw c + b) * GSCRtw c + j) = false)
    (hdst0 : ∀ j < Btw c, e (twGateBase c t + twCellOff c a b + j) = false) :
    let e' := runN (Wtw c) (twGateCellNG c t a b) e
    (∀ j < Btw c, e' (twGateBase c t + twCellOff c a b + j) =
      (toTC (Btw c) (dmGate (workBagAt c t) c.gates[t] M a b)).testBit j) ∧
    (∀ i, ¬(twGateScr c t + (a * Dtw c + b) * GSCRtw c ≤ i ∧
            i < twGateScr c t + (a * Dtw c + b) * GSCRtw c + GSCRtw c) →
          ¬(twGateBase c t + twCellOff c a b ≤ i ∧
            i < twGateBase c t + twCellOff c a b + Btw c) → e' i = e i) := by
  have hWle : (workBagAt c t).length ≤ Ktw c := workBagAt_le_treewidth c ht
  have haD : a < Dtw c := Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hWle)
  have hbD : b < Dtw c := Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) hWle)
  let W := workBagAt c t
  let g := c.gates[t]
  let gs := twGateScr c t + (a * Dtw c + b) * GSCRtw c
  let dst := twGateBase c t + twCellOff c a b
  have hgt : c.gates[t]? = some g := List.getElem?_eq_getElem ht
  have hgs_hi := twGateCell_range c (t := t) haD hbD
  have hdst_hi := twCellOff_add_le c haD hbD
  have hdst_W : dst + Btw c ≤ Wtw c := by
    have h1' : twGateBase c t + TBYTEStw c ≤ twStepBase c (t + 1) := by
      rw [twStepBase_succ]; unfold twTabBase twTraceScr; omega
    have h2' := twStepBase_le_finalBase c (show t + 1 ≤ Ltw c by omega)
    have h3' : twFinalBase c ≤ Wtw c := by
      unfold Wtw Atw OUTtw twDiffCarry twDiffBase twThrBase twT3Carry twT3Base twT2Carry twT2Base; omega
    dsimp only [dst]; omega
  have hmb_le_gs : twMergeBase c t + TBYTEStw c ≤ gs := by dsimp only [gs, twGateScr]; omega
  have hgs_le_dst : gs + GSCRtw c ≤ dst := by dsimp only [gs, dst]; omega
  have hgs_pos : 0 < gs := by unfold gs twGateScr twMergeBase twMergeScr twStepBase; omega
  have hdst_pos : 0 < dst := by unfold dst twGateBase twGateScr twMergeBase twMergeScr twStepBase; omega
  have hGSCR : 2 * Btw c + 3 * Ctw c = GSCRtw c := rfl
  have hCtw : 4 * Btw c + 1 = Ctw c := rfl
  change (∀ j < Btw c, runN (Wtw c) (twGateCellNG c t a b) e (dst + j) = (toTC (Btw c) (dmGate W g M a b)).testBit j) ∧ _
  unfold twGateCellNG
  rw [hgt]
  dsimp only
  cases hg : g with
  | x tgt =>
    have ht_mem : tgt ∈ W := by unfold W workBagAt; rw [hgt, hg]; exact List.mem_filter.mpr ⟨List.mem_finRange _, by simp [stepWorkPred, CutwidthCore.gateTouches]⟩
    have ht_lt : idxOf W tgt < W.length := idxOf_lt_length ht_mem
    have ha' : flipBit a (idxOf W tgt) < 2 ^ W.length := flipBit_lt ha ht_lt
    have hb' : flipBit b (idxOf W tgt) < 2 ^ W.length := flipBit_lt hb ht_lt
    have hco' := twCellOff_add_le c
      (Nat.lt_of_lt_of_le ha' (Nat.pow_le_pow_right (by decide) hWle))
      (Nat.lt_of_lt_of_le hb' (Nat.pow_le_pow_right (by decide) hWle))
    have hcp := CutwidthUniform.copyRegG_spec (W := Wtw c) (B := Btw c)
      (src := twMergeBase c t + twCellOff c (flipBit a (idxOf W tgt)) (flipBit b (idxOf W tgt))) (dst := dst) e hz
      (by omega) (by omega) (by omega) (Or.inl (by omega)) hdst0
    refine ⟨fun j hj => ?_, fun i _ hi2 => hcp.2 i hi2⟩
    rw [hcp.1 j hj, hM _ _ ha' hb' j hj]
    simp [dmGate, W]
  | cnot ctrl tgt _ =>
    have ht_mem : tgt ∈ W := by unfold W workBagAt; rw [hgt, hg]; exact List.mem_filter.mpr ⟨List.mem_finRange _, by simp [stepWorkPred, CutwidthCore.gateTouches]⟩
    have ht_lt : idxOf W tgt < W.length := idxOf_lt_length ht_mem
    let fa := if a.testBit (idxOf W ctrl) then flipBit a (idxOf W tgt) else a
    let fb := if b.testBit (idxOf W ctrl) then flipBit b (idxOf W tgt) else b
    have ha' : fa < 2 ^ W.length := by dsimp only [fa]; split; exact flipBit_lt ha ht_lt; exact ha
    have hb' : fb < 2 ^ W.length := by dsimp only [fb]; split; exact flipBit_lt hb ht_lt; exact hb
    have hco' := twCellOff_add_le c
      (Nat.lt_of_lt_of_le ha' (Nat.pow_le_pow_right (by decide) hWle))
      (Nat.lt_of_lt_of_le hb' (Nat.pow_le_pow_right (by decide) hWle))
    have hcp := CutwidthUniform.copyRegG_spec (W := Wtw c) (B := Btw c)
      (src := twMergeBase c t + twCellOff c fa fb) (dst := dst) e hz
      (by omega) (by omega) (by omega) (Or.inl (by omega)) hdst0
    refine ⟨fun j hj => ?_, fun i _ hi2 => hcp.2 i hi2⟩
    rw [hcp.1 j hj, hM fa fb ha' hb' j hj]
    simp [dmGate, W, fa, fb]
  | toffoli c1 c2 tgt _ _ =>
    have ht_mem : tgt ∈ W := by unfold W workBagAt; rw [hgt, hg]; exact List.mem_filter.mpr ⟨List.mem_finRange _, by simp [stepWorkPred, CutwidthCore.gateTouches]⟩
    have ht_lt : idxOf W tgt < W.length := idxOf_lt_length ht_mem
    let fa := if a.testBit (idxOf W c1) && a.testBit (idxOf W c2) then flipBit a (idxOf W tgt) else a
    let fb := if b.testBit (idxOf W c1) && b.testBit (idxOf W c2) then flipBit b (idxOf W tgt) else b
    have ha' : fa < 2 ^ W.length := by dsimp only [fa]; split; exact flipBit_lt ha ht_lt; exact ha
    have hb' : fb < 2 ^ W.length := by dsimp only [fb]; split; exact flipBit_lt hb ht_lt; exact hb
    have hco' := twCellOff_add_le c
      (Nat.lt_of_lt_of_le ha' (Nat.pow_le_pow_right (by decide) hWle))
      (Nat.lt_of_lt_of_le hb' (Nat.pow_le_pow_right (by decide) hWle))
    have hcp := CutwidthUniform.copyRegG_spec (W := Wtw c) (B := Btw c)
      (src := twMergeBase c t + twCellOff c fa fb) (dst := dst) e hz
      (by omega) (by omega) (by omega) (Or.inl (by omega)) hdst0
    refine ⟨fun j hj => ?_, fun i _ hi2 => hcp.2 i hi2⟩
    rw [hcp.1 j hj, hM fa fb ha' hb' j hj]
    simp [dmGate, W, fa, fb]
  | h tgt =>
    have hq_mem : tgt ∈ W := by unfold W workBagAt; rw [hgt, hg]; exact List.mem_filter.mpr ⟨List.mem_finRange _, by simp [stepWorkPred, CutwidthCore.gateTouches]⟩
    have hq_lt : idxOf W tgt < W.length := idxOf_lt_length hq_mem
    let k := idxOf W tgt
    let a0 := setBitVal a k false
    let a1 := setBitVal a k true
    let b0 := setBitVal b k false
    let b1 := setBitVal b k true
    let sa := a.testBit k
    let sb := b.testBit k
    have ha0 : a0 < 2 ^ W.length := setBitVal_lt ha hq_lt false
    have ha1 : a1 < 2 ^ W.length := setBitVal_lt ha hq_lt true
    have hb0 : b0 < 2 ^ W.length := setBitVal_lt hb hq_lt false
    have hb1 : b1 < 2 ^ W.length := setBitVal_lt hb hq_lt true
    have ha0D : a0 < Dtw c := Nat.lt_of_lt_of_le ha0 (Nat.pow_le_pow_right (by decide) hWle)
    have ha1D : a1 < Dtw c := Nat.lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hWle)
    have hb0D : b0 < Dtw c := Nat.lt_of_lt_of_le hb0 (Nat.pow_le_pow_right (by decide) hWle)
    have hb1D : b1 < Dtw c := Nat.lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hWle)
    have hco00 := twCellOff_add_le c ha0D hb0D
    have hco01 := twCellOff_add_le c ha0D hb1D
    have hco10 := twCellOff_add_le c ha1D hb0D
    have hco11 := twCellOff_add_le c ha1D hb1D
    let r00 := twMergeBase c t + twCellOff c a0 b0
    let r01 := twMergeBase c t + twCellOff c a0 b1
    let r10 := twMergeBase c t + twCellOff c a1 b0
    let r11 := twMergeBase c t + twCellOff c a1 b1
    let t1 := gs
    let c1 := t1 + Btw c
    let t2 := c1 + Ctw c
    let c2 := t2 + Btw c
    let c3 := c2 + Ctw c
    have hsp1 := addSubG_spec (W := Wtw c) (B := Btw c) sb r00 r01 t1 c1 (M a0 b0) (M a0 b1) e hz
      (by dsimp only [r00]; omega) (by dsimp only [r01]; omega) (by dsimp only [t1]; omega) (by dsimp only [c1, t1]; omega)
      (by dsimp only [t1]; omega) (by dsimp only [c1, t1]; omega)
      (Or.inl (by dsimp only [r00, t1]; omega)) (Or.inl (by dsimp only [r01, t1]; omega))
      (Or.inl (by dsimp only [r00, c1, t1]; omega)) (Or.inl (by dsimp only [r01, c1, t1]; omega))
      (Or.inl (by dsimp only [c1, t1]; omega))
      (hM a0 b0 ha0 hb0) (hM a0 b1 ha0 hb1)
      (fun j hj => by simpa [t1] using hscr0 j (by omega))
      (fun j hj => by simpa [c1, t1, gs, Nat.add_assoc] using hscr0 (Btw c + j) (by omega))
    let e1 := runN (Wtw c) (addSubG (Btw c) sb r00 r01 t1 c1) e
    have hz1 : e1 0 = false := by dsimp only [e1]; rw [hsp1.2 0 (by dsimp only [t1]; omega) (by dsimp only [c1, t1]; omega)]; exact hz
    let v1 := if sb then M a0 b0 - M a0 b1 else M a0 b0 + M a0 b1
    have hsp2 := addSubG_spec (W := Wtw c) (B := Btw c) sa t1 r10 t2 c2 v1 (M a1 b0) e1 hz1
      (by dsimp only [t1]; omega) (by dsimp only [r10]; omega) (by dsimp only [t2, c1, t1]; omega) (by dsimp only [c2, t2, c1, t1]; omega)
      (by dsimp only [t2, c1, t1]; omega) (by dsimp only [c2, t2, c1, t1]; omega)
      (Or.inl (by dsimp only [t1, t2, c1]; omega)) (Or.inl (by dsimp only [r10, t2, c1, t1]; omega))
      (Or.inl (by dsimp only [t1, c2, t2, c1]; omega)) (Or.inl (by dsimp only [r10, c2, t2, c1, t1]; omega))
      (Or.inl (by dsimp only [c2, t2]; omega))
      hsp1.1
      (fun j hj => by dsimp only [e1]; rw [hsp1.2 _ (by dsimp only [r10, t1]; omega) (by dsimp only [r10, c1, t1]; omega)]; exact hM a1 b0 ha1 hb0 j hj)
      (fun j hj => by dsimp only [e1]; rw [hsp1.2 _ (by dsimp only [t2, c1, t1]; omega) (by dsimp only [t2, c1, t1]; omega)]; simpa [t2, c1, t1, gs, Nat.add_assoc] using hscr0 (Btw c + Ctw c + j) (by omega))
      (fun j hj => by dsimp only [e1]; rw [hsp1.2 _ (by dsimp only [c2, t2, c1, t1]; omega) (by dsimp only [c2, t2, c1, t1]; omega)]; simpa [c2, t2, c1, t1, gs, Nat.add_assoc] using hscr0 (Btw c + Ctw c + Btw c + j) (by omega))
    let e2 := runN (Wtw c) (addSubG (Btw c) sa t1 r10 t2 c2) e1
    have hz2 : e2 0 = false := by dsimp only [e2]; rw [hsp2.2 0 (by dsimp only [t2, c1, t1]; omega) (by dsimp only [c2, t2, c1, t1]; omega)]; exact hz1
    let v2 := if sa then v1 - M a1 b0 else v1 + M a1 b0
    have hsp3 := addSubG_spec (W := Wtw c) (B := Btw c) (sa != sb) t2 r11 dst c3 v2 (M a1 b1) e2 hz2
      (by dsimp only [t2, c1, t1]; omega) (by dsimp only [r11]; omega) (by omega) (by dsimp only [c3, c2, t2, c1, t1]; omega)
      (by omega) (by dsimp only [c3, c2, t2, c1, t1]; omega)
      (Or.inl (by dsimp only [t2, c1, t1]; omega)) (Or.inl (by dsimp only [r11]; omega))
      (Or.inl (by dsimp only [t2, c3, c2]; omega)) (Or.inl (by dsimp only [r11, c3, c2, t2, c1, t1]; omega))
      (Or.inr (by dsimp only [c3, c2, t2, c1, t1]; omega))
      hsp2.1
      (fun j hj => by
        dsimp only [e2]; rw [hsp2.2 _ (by dsimp only [r11, t2, c1, t1]; omega) (by dsimp only [r11, c2, t2, c1, t1]; omega)]
        dsimp only [e1]; rw [hsp1.2 _ (by dsimp only [r11, t1]; omega) (by dsimp only [r11, c1, t1]; omega)]
        exact hM a1 b1 ha1 hb1 j hj)
      (fun j hj => by
        dsimp only [e2]; rw [hsp2.2 _ (by dsimp only [t2, c1, t1]; omega) (by dsimp only [c2, t2, c1, t1]; omega)]
        dsimp only [e1]; rw [hsp1.2 _ (by dsimp only [t1]; omega) (by dsimp only [c1, t1]; omega)]
        exact hdst0 j hj)
      (fun j hj => by
        dsimp only [e2]; rw [hsp2.2 _ (by dsimp only [c3, c2, t2, c1, t1]; omega) (by dsimp only [c3, c2, t2, c1, t1]; omega)]
        dsimp only [e1]; rw [hsp1.2 _ (by dsimp only [c3, c2, t2, c1, t1]; omega) (by dsimp only [c3, c2, t2, c1, t1]; omega)]
        simpa [c3, c2, t2, c1, t1, gs, Nat.add_assoc] using hscr0 (Btw c + Ctw c + Btw c + Ctw c + j) (by omega))
    rw [runN_append, runN_append]
    refine ⟨fun j hj => ?_, fun i hi1 hi2 => ?_⟩
    · change runN (Wtw c) (addSubG (Btw c) (sa != sb) t2 r11 dst c3) e2 (dst + j) = _
      rw [hsp3.1 j hj]
      congr 1; congr 1
      unfold dmGate
      simp only [v2, v1, sa, sb, W, k, a0, a1, b0, b1]
      cases a.testBit (idxOf (workBagAt c t) tgt) <;> cases b.testBit (idxOf (workBagAt c t) tgt) <;> simp <;> omega
    · change runN (Wtw c) (addSubG (Btw c) (sa != sb) t2 r11 dst c3) e2 i = e i
      rw [hsp3.2 i hi2 (by dsimp only [c3, c2, t2, c1, t1, gs]; omega)]
      dsimp only [e2]
      rw [hsp2.2 i (by dsimp only [t2, c1, t1, gs]; omega) (by dsimp only [c2, t2, c1, t1, gs]; omega)]
      dsimp only [e1]
      rw [hsp1.2 i (by dsimp only [t1, gs]; omega) (by dsimp only [c1, t1, gs]; omega)]

/-- Correctness of twGateStageNG. -/
private theorem twGateStage_spec {n : Nat} (c : QuantumCircuit n) (M : Nat → Nat → Int)
    {t : Nat} (ht : t < Ltw c) (e : Env)
    (hz : e 0 = false)
    (hM : TwTableEnc c (twMergeBase c t) (workBagAt c t) M e)
    (hzero : ∀ i, twGateScr c t ≤ i → i < twGateBase c t + TBYTEStw c → e i = false) :
    let e' := runN (Wtw c) (twGateStageNG c t) e
    TwTableEnc c (twGateBase c t) (workBagAt c t) (dmGate (workBagAt c t) c.gates[t] M) e' ∧
    (∀ i, i < twGateScr c t ∨ twGateBase c t + TBYTEStw c ≤ i → e' i = e i) := by
  let W := workBagAt c t
  let dW := 2 ^ W.length
  let G := dmGate W c.gates[t] M
  have hWle : W.length ≤ Ktw c := workBagAt_le_treewidth c ht
  have hdW : dW ≤ Dtw c := Nat.pow_le_pow_right (by decide) hWle
  have hgs_pos : 0 < twGateScr c t := by unfold twGateScr twMergeBase twMergeScr twStepBase; omega
  unfold twGateStageNG
  have hInv : ∀ k ≤ dW,
      let ek := runN (Wtw c) ((List.range k).flatMap fun a =>
        (List.range dW).flatMap fun b => twGateCellNG c t a b) e
      (∀ a b, a < k → b < dW → ∀ j < Btw c,
        ek (twGateBase c t + twCellOff c a b + j) = (toTC (Btw c) (G a b)).testBit j) ∧
      (∀ a b, k ≤ a → a < dW → b < dW → ∀ j < Btw c,
        ek (twGateBase c t + twCellOff c a b + j) = false) ∧
      (∀ a b, k ≤ a → a < dW → b < dW → ∀ j < GSCRtw c,
        ek (twGateScr c t + (a * Dtw c + b) * GSCRtw c + j) = false) ∧
      (∀ i, i < twGateScr c t ∨ twGateBase c t + TBYTEStw c ≤ i → ek i = e i) := by
    intro k hk
    induction k with
    | zero =>
      simp only [List.range_zero, List.flatMap_nil, runN_nil]
      refine ⟨fun _ _ ha _ _ _ => by omega, fun a b _ ha hb j hj => ?_, fun a b _ ha hb j hj => ?_, fun _ _ => trivial⟩
      · have hco := twCellOff_add_le c (Nat.lt_of_lt_of_le ha hdW) (Nat.lt_of_lt_of_le hb hdW)
        exact hzero _ (by unfold twGateBase; omega) (by omega)
      · have hcr := twGateCell_range c (t := t) (Nat.lt_of_lt_of_le ha hdW) (Nat.lt_of_lt_of_le hb hdW)
        exact hzero _ (by omega) (by omega)
    | succ a' ih =>
      obtain ⟨hDoneA, hRemDstA, hRemScrA, hFrA⟩ := ih (by omega)
      simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, runN_append]
      let ea := runN (Wtw c) ((List.range a').flatMap fun a =>
        (List.range dW).flatMap fun b => twGateCellNG c t a b) e
      have hInvB : ∀ r ≤ dW,
          let er := runN (Wtw c) ((List.range r).flatMap fun b => twGateCellNG c t a' b) ea
          (∀ a0 b0, a0 < a' → b0 < dW → ∀ j < Btw c,
            er (twGateBase c t + twCellOff c a0 b0 + j) = (toTC (Btw c) (G a0 b0)).testBit j) ∧
          (∀ b0, b0 < r → ∀ j < Btw c,
            er (twGateBase c t + twCellOff c a' b0 + j) = (toTC (Btw c) (G a' b0)).testBit j) ∧
          (∀ a0 b0, (a0 = a' ∧ r ≤ b0 ∨ a' < a0) → a0 < dW → b0 < dW → ∀ j < Btw c,
            er (twGateBase c t + twCellOff c a0 b0 + j) = false) ∧
          (∀ a0 b0, (a0 = a' ∧ r ≤ b0 ∨ a' < a0) → a0 < dW → b0 < dW → ∀ j < GSCRtw c,
            er (twGateScr c t + (a0 * Dtw c + b0) * GSCRtw c + j) = false) ∧
          (∀ i, i < twGateScr c t ∨ twGateBase c t + TBYTEStw c ≤ i → er i = e i) := by
        intro r hr
        induction r with
        | zero =>
          simp only [List.range_zero, List.flatMap_nil, runN_nil]
          refine ⟨hDoneA, fun _ hb _ _ => by omega,
            fun a0 b0 hcond ha0 hb0 j hj => hRemDstA a0 b0 (by rcases hcond with ⟨rfl, _⟩ | hlt <;> omega) ha0 hb0 j hj,
            fun a0 b0 hcond ha0 hb0 j hj => hRemScrA a0 b0 (by rcases hcond with ⟨rfl, _⟩ | hlt <;> omega) ha0 hb0 j hj,
            hFrA⟩
        | succ b' ihB =>
          obtain ⟨hDA, hDB, hRD, hRS, hFrB⟩ := ihB (by omega)
          simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, runN_append]
          let eb := runN (Wtw c) ((List.range b').flatMap fun b => twGateCellNG c t a' b) ea
          have ha'lt : a' < dW := by omega
          have hb'lt : b' < dW := by omega
          have hzb : eb 0 = false := by dsimp only [eb]; rw [hFrB 0 (Or.inl (by omega))]; exact hz
          have hMb : TwTableEnc c (twMergeBase c t) W M eb := by
            intro a0 b0 ha0 hb0 j hj
            have hco := twCellOff_add_le c (Nat.lt_of_lt_of_le ha0 hdW) (Nat.lt_of_lt_of_le hb0 hdW)
            dsimp only [eb]; rw [hFrB _ (Or.inl (by unfold twGateScr; omega))]; exact hM a0 b0 ha0 hb0 j hj
          have hStep := twGateCell_spec c M ht ha'lt hb'lt eb hzb hMb
            (hRS a' b' (Or.inl ⟨rfl, Nat.le_refl _⟩) ha'lt hb'lt)
            (hRD a' b' (Or.inl ⟨rfl, Nat.le_refl _⟩) ha'lt hb'lt)
          have hcr' := twGateCell_range c (t := t) (Nat.lt_of_lt_of_le ha'lt hdW) (Nat.lt_of_lt_of_le hb'lt hdW)
          have hco' := twCellOff_add_le c (Nat.lt_of_lt_of_le ha'lt hdW) (Nat.lt_of_lt_of_le hb'lt hdW)
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · intro a0 b0 ha0 hb0 j hj
            have hlt : a0 * Dtw c + b0 < a' * Dtw c + b' := by
              have h1' : a0 * Dtw c + Dtw c ≤ a' * Dtw c := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
              have : b0 < Dtw c := Nat.lt_of_lt_of_le hb0 hdW
              omega
            have hdisj : twCellOff c a0 b0 + j < twCellOff c a' b' := by
              unfold twCellOff
              have : (a0 * Dtw c + b0 + 1) * Btw c ≤ (a' * Dtw c + b') * Btw c := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.succ_mul] at this; omega
            rw [hStep.2 _ (by omega) (by omega)]; exact hDA a0 b0 ha0 hb0 j hj
          · intro b0 hb0 j hj
            by_cases heq : b0 = b'
            · subst heq; exact hStep.1 j hj
            · have hdisj : twCellOff c a' b0 + j < twCellOff c a' b' := by
                unfold twCellOff
                have : (a' * Dtw c + b0 + 1) * Btw c ≤ (a' * Dtw c + b') * Btw c := Nat.mul_le_mul_right _ (by omega)
                rw [Nat.succ_mul] at this; omega
              rw [hStep.2 _ (by omega) (by omega)]; exact hDB b0 (by omega) j hj
          · intro a0 b0 hcond ha0 hb0 j hj
            have hgt : a' * Dtw c + b' < a0 * Dtw c + b0 := by
              rcases hcond with ⟨rfl, hle⟩ | hlt
              · omega
              · have h1' : a' * Dtw c + Dtw c ≤ a0 * Dtw c := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hlt
                have : b' < Dtw c := Nat.lt_of_lt_of_le hb'lt hdW
                omega
            have hdisj : twCellOff c a' b' + Btw c ≤ twCellOff c a0 b0 := by
              unfold twCellOff
              have : (a' * Dtw c + b' + 1) * Btw c ≤ (a0 * Dtw c + b0) * Btw c := Nat.mul_le_mul_right _ hgt
              rw [Nat.succ_mul] at this; omega
            rw [hStep.2 _ (by omega) (by omega)]
            exact hRD a0 b0 (by rcases hcond with ⟨rfl, hle⟩ | hlt; exact Or.inl ⟨rfl, by omega⟩; exact Or.inr hlt) ha0 hb0 j hj
          · intro a0 b0 hcond ha0 hb0 j hj
            have hgt : a' * Dtw c + b' < a0 * Dtw c + b0 := by
              rcases hcond with ⟨rfl, hle⟩ | hlt
              · omega
              · have h1' : a' * Dtw c + Dtw c ≤ a0 * Dtw c := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hlt
                have : b' < Dtw c := Nat.lt_of_lt_of_le hb'lt hdW
                omega
            have hdisj : (a' * Dtw c + b') * GSCRtw c + GSCRtw c ≤ (a0 * Dtw c + b0) * GSCRtw c := by
              rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hgt
            have hcr0 := twGateCell_range c (t := t) (Nat.lt_of_lt_of_le ha0 hdW) (Nat.lt_of_lt_of_le hb0 hdW)
            rw [hStep.2 _ (by omega) (by omega)]
            exact hRS a0 b0 (by rcases hcond with ⟨rfl, hle⟩ | hlt; exact Or.inl ⟨rfl, by omega⟩; exact Or.inr hlt) ha0 hb0 j hj
          · intro i hi
            rw [hStep.2 i (by omega) (by omega)]; exact hFrB i hi
      obtain ⟨hDA, hDB, hRD, hRS, hFrB⟩ := hInvB dW (Nat.le_refl _)
      refine ⟨fun a0 b0 ha0 hb0 j hj => ?_,
        fun a0 b0 hle ha0 hb0 j hj => hRD a0 b0 (Or.inr hle) ha0 hb0 j hj,
        fun a0 b0 hle ha0 hb0 j hj => hRS a0 b0 (Or.inr hle) ha0 hb0 j hj, hFrB⟩
      by_cases heq : a0 = a'
      · subst heq; exact hDB b0 hb0 j hj
      · exact hDA a0 b0 (by omega) hb0 j hj
  obtain ⟨hDone, _, _, hFr⟩ := hInv dW (Nat.le_refl _)
  exact ⟨hDone, hFr⟩

/-- Correctness of twTraceCellNG. -/
private theorem twTraceCell_spec {n : Nat} (c : QuantumCircuit n) (G : Nat → Nat → Int)
    {t a' b' : Nat} (ht : t < Ltw c) (ha' : a' < 2 ^ (outBagAt c t).length)
    (hb' : b' < 2 ^ (outBagAt c t).length) (e : Env)
    (hz : e 0 = false)
    (hG : TwTableEnc c (twGateBase c t) (workBagAt c t) G e)
    (hscr0 : ∀ j < TSCRtw c, e (twTraceScr c t + (a' * Dtw c + b') * TSCRtw c + j) = false)
    (hdst0 : ∀ j < Btw c, e (twTabBase c t + twCellOff c a' b' + j) = false) :
    let e' := runN (Wtw c) (twTraceCellNG c t a' b') e
    (∀ j < Btw c, e' (twTabBase c t + twCellOff c a' b' + j) =
      (toTC (Btw c) (dmTrace (workBagAt c t) (outBagAt c t) G a' b')).testBit j) ∧
    (∀ i, ¬(twTraceScr c t + (a' * Dtw c + b') * TSCRtw c ≤ i ∧
            i < twTraceScr c t + (a' * Dtw c + b') * TSCRtw c + TSCRtw c) →
          ¬(twTabBase c t + twCellOff c a' b' ≤ i ∧
            i < twTabBase c t + twCellOff c a' b' + Btw c) → e' i = e i) := by
  let W := workBagAt c t
  let S' := outBagAt c t
  let dW := 2 ^ W.length
  let scr := twTraceScr c t + (a' * Dtw c + b') * TSCRtw c
  let accBase (k : Nat) : Nat := scr + k * Btw c
  let carBase (k : Nat) : Nat := scr + (Dtw c + 1) * Btw c + k * Ctw c
  let dst := twTabBase c t + twCellOff c a' b'
  have hWle : W.length ≤ Ktw c := workBagAt_le_treewidth c ht
  have hOle : S'.length ≤ Ktw c := outBagAt_le_treewidth c ht
  have hdW : dW ≤ Dtw c := Nat.pow_le_pow_right (by decide) hWle
  have ha'D : a' < Dtw c := Nat.lt_of_lt_of_le ha' (Nat.pow_le_pow_right (by decide) hOle)
  have hb'D : b' < Dtw c := Nat.lt_of_lt_of_le hb' (Nat.pow_le_pow_right (by decide) hOle)
  have hts_hi := twTraceCell_range c (t := t) ha'D hb'D
  have hdst_hi := twCellOff_add_le c ha'D hb'D
  have hdst_W : dst + Btw c ≤ Wtw c := by
    have h1' : twTabBase c t + TBYTEStw c ≤ twStepBase c (t + 1) := by rw [twStepBase_succ]; exact Nat.le_refl _
    have h2' := twStepBase_le_finalBase c (show t + 1 ≤ Ltw c by omega)
    have h3' : twFinalBase c ≤ Wtw c := by
      unfold Wtw Atw OUTtw twDiffCarry twDiffBase twThrBase twT3Carry twT3Base twT2Carry twT2Base; omega
    dsimp only [dst]; omega
  have hgb_le_ts : twGateBase c t + TBYTEStw c ≤ scr := by dsimp only [scr, twTraceScr]; omega
  have hts_le_dst : scr + TSCRtw c ≤ dst := by dsimp only [scr, dst]; omega
  have hts_pos : 0 < scr := by unfold scr twTraceScr twGateBase twGateScr twMergeBase twMergeScr twStepBase; omega
  have hdst_pos : 0 < dst := by unfold dst twTabBase twTraceScr twGateBase twGateScr twMergeBase twMergeScr twStepBase; omega
  have hTSCR_ge : (Dtw c + 1) * Btw c + Dtw c * Ctw c ≤ TSCRtw c := Nat.le_refl _
  let sumPrefix (r : Nat) : Int :=
    (List.range r).foldl (fun acc a =>
      if projBits S' W a == a' then acc + G a (replaceBits S' W a b') else acc) 0
  have hsum_succ : ∀ r, sumPrefix (r + 1) =
      if projBits S' W r == a' then sumPrefix r + G r (replaceBits S' W r b') else sumPrefix r := fun r => by
    unfold sumPrefix; rw [List.range_succ, List.foldl_append]; rfl
  unfold twTraceCellNG
  dsimp only
  have hLoop : ∀ r ≤ dW,
      let er := runN (Wtw c) ((List.range r).flatMap fun a =>
        if projBits S' W a == a' then
          addSubG (Btw c) false (accBase a) (twGateBase c t + twCellOff c a (replaceBits S' W a b'))
            (accBase (a + 1)) (carBase a)
        else
          CutwidthUniform.copyRegG (Btw c) (accBase a) (accBase (a + 1))) e
      er 0 = false ∧
      (∀ j < Btw c, er (accBase r + j) = (toTC (Btw c) (sumPrefix r)).testBit j) ∧
      (∀ k, r < k → k ≤ dW → ∀ j < Btw c, er (accBase k + j) = false) ∧
      (∀ k, r ≤ k → k < dW → ∀ j < Ctw c, er (carBase k + j) = false) ∧
      (∀ i, ¬(scr ≤ i ∧ i < scr + TSCRtw c) → er i = e i) := by
    intro r hr
    induction r with
    | zero =>
      simp only [List.range_zero, List.flatMap_nil, runN_nil, sumPrefix, List.foldl_nil, toTC_zero, Nat.zero_testBit]
      refine ⟨hz, fun j hj => by simpa [accBase, scr] using hscr0 j (by
          have : Btw c ≤ (Dtw c + 1) * Btw c := by
            calc Btw c = 1 * Btw c := (Nat.one_mul _).symm
              _ ≤ (Dtw c + 1) * Btw c := Nat.mul_le_mul_right _ (by omega)
          omega),
        fun k _ hk j hj => by
          have : k * Btw c + Btw c ≤ (Dtw c + 1) * Btw c := by
            rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
          simpa [accBase, scr, Nat.add_assoc] using hscr0 (k * Btw c + j) (by omega),
        fun k _ hk j hj => by
          have : k * Ctw c + Ctw c ≤ Dtw c * Ctw c := by
            rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
          simpa [carBase, scr, Nat.add_assoc] using hscr0 ((Dtw c + 1) * Btw c + k * Ctw c + j) (by omega),
        fun _ _ => trivial⟩
    | succ a ih =>
      obtain ⟨hza, hacca, hremA, hremC, hfra⟩ := ih (by omega)
      simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, runN_append]
      let ea := runN (Wtw c) ((List.range a).flatMap fun a0 =>
        if projBits S' W a0 == a' then
          addSubG (Btw c) false (accBase a0) (twGateBase c t + twCellOff c a0 (replaceBits S' W a0 b'))
            (accBase (a0 + 1)) (carBase a0)
        else
          CutwidthUniform.copyRegG (Btw c) (accBase a0) (accBase (a0 + 1))) e
      have hacc_next_hi : (a + 1) * Btw c + Btw c ≤ (Dtw c + 1) * Btw c := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
      have hcar_hi : (Dtw c + 1) * Btw c + a * Ctw c + Ctw c ≤ TSCRtw c := by
        have : a * Ctw c + Ctw c ≤ Dtw c * Ctw c := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
        omega
      have hacc_disj : accBase a + Btw c = accBase (a + 1) := by
        dsimp only [accBase]; rw [Nat.succ_mul]; omega
      have hout0 : ∀ j < Btw c, ea (accBase (a + 1) + j) = false := hremA (a + 1) (by omega) hr
      have hacc_a_hi : accBase a + Btw c ≤ scr + (Dtw c + 1) * Btw c := by
        dsimp only [accBase] at hacc_disj ⊢; omega
      have hCtw_eq : Ctw c = 4 * Btw c + 1 := rfl
      by_cases hmatch : (projBits S' W a == a') = true
      · simp only [hmatch, ↓reduceIte]
        have halt : a < 2 ^ W.length := by omega
        have hblt : replaceBits S' W a b' < 2 ^ W.length := replaceBits_lt (fun _ hw => outBagAt_sub_workBagAt c t hw) halt b'
        have hco := twCellOff_add_le c
          (Nat.lt_of_lt_of_le halt hdW) (Nat.lt_of_lt_of_le hblt hdW)
        let src := twGateBase c t + twCellOff c a (replaceBits S' W a b')
        have hsrc_ea : ∀ j < Btw c, ea (src + j) = (toTC (Btw c) (G a (replaceBits S' W a b'))).testBit j := fun j hj => by
          dsimp only [ea]
          rw [hfra (src + j) (by dsimp only [src]; omega)]
          exact hG a (replaceBits S' W a b') halt hblt j hj
        have hcar0 : ∀ j < Ctw c, ea (carBase a + j) = false := hremC a (Nat.le_refl _) (by omega)
        have hadd := addSubG_spec (W := Wtw c) (B := Btw c) false (accBase a) src (accBase (a + 1)) (carBase a)
          (sumPrefix a) (G a (replaceBits S' W a b')) ea hza
          (by omega) (by dsimp only [src]; omega)
          (by dsimp only [accBase]; omega) (by dsimp only [carBase]; omega)
          (by dsimp only [accBase]; omega) (by dsimp only [carBase]; omega)
          (Or.inl (by omega))
          (Or.inl (by dsimp only [src, accBase]; omega))
          (Or.inl (by dsimp only [carBase]; omega))
          (Or.inl (by dsimp only [src, carBase]; omega))
          (Or.inl (by dsimp only [accBase, carBase]; omega))
          hacca hsrc_ea hout0 hcar0
        refine ⟨by rw [hadd.2 0 (by dsimp only [accBase]; omega) (by dsimp only [carBase]; omega)]; exact hza,
          fun j hj => by rw [hadd.1 j hj, hsum_succ a, hmatch]; simp,
          fun k hk1 hk2 j hj => by
            have hle1 : (a + 1) * Btw c + Btw c ≤ k * Btw c := by
              rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
            have hle2 : k * Btw c + Btw c ≤ (Dtw c + 1) * Btw c := by
              rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
            rw [hadd.2 _ (by dsimp only [accBase]; omega) (by dsimp only [accBase, carBase]; omega)]
            exact hremA k (by omega) hk2 j hj,
          fun k hk1 hk2 j hj => by
            have hle1 : a * Ctw c + Ctw c ≤ k * Ctw c := by
              rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
            rw [hadd.2 _ (by dsimp only [accBase, carBase]; omega) (by dsimp only [carBase]; omega)]
            exact hremC k (by omega) hk2 j hj,
          fun i hi => by
            rw [hadd.2 i (by dsimp only [accBase]; omega) (by dsimp only [carBase]; omega)]
            exact hfra i hi⟩
      · have hmatchF : (projBits S' W a == a') = false := by cases h' : (projBits S' W a == a') <;> simp_all
        simp only [hmatchF, Bool.false_eq_true, ↓reduceIte]
        have hacc_a_hi : accBase a + Btw c ≤ Wtw c := by dsimp only [accBase] at hacc_disj ⊢; omega
        have hcp := CutwidthUniform.copyRegG_spec (W := Wtw c) (B := Btw c)
          (src := accBase a) (dst := accBase (a + 1)) ea hza
          hacc_a_hi (by dsimp only [accBase]; omega) (by dsimp only [accBase]; omega)
          (Or.inl (by omega)) hout0
        refine ⟨by rw [hcp.2 0 (by dsimp only [accBase]; omega)]; exact hza,
          fun j hj => by rw [hcp.1 j hj]; dsimp only [ea]; rw [hacca j hj, hsum_succ a, hmatchF]; simp,
          fun k hk1 hk2 j hj => by
            have hle1 : (a + 1) * Btw c + Btw c ≤ k * Btw c := by
              rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
            rw [hcp.2 _ (by dsimp only [accBase]; omega)]
            exact hremA k (by omega) hk2 j hj,
          fun k hk1 hk2 j hj => by
            rw [hcp.2 _ (by dsimp only [accBase, carBase]; omega)]
            exact hremC k (by omega) hk2 j hj,
          fun i hi => by
            rw [hcp.2 i (by dsimp only [accBase]; omega)]
            exact hfra i hi⟩
  obtain ⟨hzL, haccL, _, _, hfrL⟩ := hLoop dW (Nat.le_refl _)
  rw [runN_append]
  let eL := runN (Wtw c) ((List.range dW).flatMap fun a =>
    if projBits S' W a == a' then
      addSubG (Btw c) false (accBase a) (twGateBase c t + twCellOff c a (replaceBits S' W a b'))
        (accBase (a + 1)) (carBase a)
    else
      CutwidthUniform.copyRegG (Btw c) (accBase a) (accBase (a + 1))) e
  have haccL_hi : accBase dW + Btw c ≤ dst := by
    have : dW * Btw c + Btw c ≤ (Dtw c + 1) * Btw c := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    dsimp only [accBase]; omega
  have hcp := CutwidthUniform.copyRegG_spec (W := Wtw c) (B := Btw c)
    (src := accBase dW) (dst := dst) eL hzL
    (by omega) (by omega) (by omega) (Or.inl haccL_hi)
    (fun j hj => by dsimp only [eL]; rw [hfrL (dst + j) (by omega)]; exact hdst0 j hj)
  refine ⟨fun j hj => ?_, fun i hi1 hi2 => ?_⟩
  · change runN (Wtw c) (CutwidthUniform.copyRegG (Btw c) (accBase dW) dst) eL (dst + j) = _
    rw [hcp.1 j hj]; dsimp only [eL]; rw [haccL j hj]
    have hsum_eq : sumPrefix dW = dmTrace W S' G a' b' := by
      unfold sumPrefix dmTrace
      have hfl : ∀ (l : List Nat) (acc : Int),
          l.foldl (fun s a => if projBits S' W a == a' then s + G a (replaceBits S' W a b') else s) acc =
          acc + (l.map fun a => if projBits S' W a == a' then G a (replaceBits S' W a b') else 0).sum := by
        intro l; induction l with
        | nil => intro acc; simp
        | cons a as ih =>
          intro acc
          simp only [List.foldl_cons, List.map_cons, List.sum_cons]
          rw [ih]
          split <;> omega
      rw [hfl, Int.zero_add]
    rw [hsum_eq]
  · change runN (Wtw c) (CutwidthUniform.copyRegG (Btw c) (accBase dW) dst) eL i = e i
    rw [hcp.2 i hi2]
    exact hfrL i hi1

/-- Correctness of twTraceStageNG. -/
private theorem twTraceStage_spec {n : Nat} (c : QuantumCircuit n) (G : Nat → Nat → Int)
    {t : Nat} (ht : t < Ltw c) (e : Env)
    (hz : e 0 = false)
    (hG : TwTableEnc c (twGateBase c t) (workBagAt c t) G e)
    (hzero : ∀ i, twTraceScr c t ≤ i → i < twTabBase c t + TBYTEStw c → e i = false) :
    let e' := runN (Wtw c) (twTraceStageNG c t) e
    TwTableEnc c (twTabBase c t) (outBagAt c t) (dmTrace (workBagAt c t) (outBagAt c t) G) e' ∧
    (∀ i, i < twTraceScr c t ∨ twTabBase c t + TBYTEStw c ≤ i → e' i = e i) := by
  let O := outBagAt c t
  let dO := 2 ^ O.length
  let T := dmTrace (workBagAt c t) O G
  have hOle : O.length ≤ Ktw c := outBagAt_le_treewidth c ht
  have hdO : dO ≤ Dtw c := Nat.pow_le_pow_right (by decide) hOle
  have hts_pos : 0 < twTraceScr c t := by unfold twTraceScr twGateBase twGateScr twMergeBase twMergeScr twStepBase; omega
  unfold twTraceStageNG
  have hInv : ∀ k ≤ dO,
      let ek := runN (Wtw c) ((List.range k).flatMap fun a' =>
        (List.range dO).flatMap fun b' => twTraceCellNG c t a' b') e
      (∀ a0 b0, a0 < k → b0 < dO → ∀ j < Btw c,
        ek (twTabBase c t + twCellOff c a0 b0 + j) = (toTC (Btw c) (T a0 b0)).testBit j) ∧
      (∀ a0 b0, k ≤ a0 → a0 < dO → b0 < dO → ∀ j < Btw c,
        ek (twTabBase c t + twCellOff c a0 b0 + j) = false) ∧
      (∀ a0 b0, k ≤ a0 → a0 < dO → b0 < dO → ∀ j < TSCRtw c,
        ek (twTraceScr c t + (a0 * Dtw c + b0) * TSCRtw c + j) = false) ∧
      (∀ i, i < twTraceScr c t ∨ twTabBase c t + TBYTEStw c ≤ i → ek i = e i) := by
    intro k hk
    induction k with
    | zero =>
      simp only [List.range_zero, List.flatMap_nil, runN_nil]
      refine ⟨fun _ _ ha _ _ _ => by omega, fun a0 b0 _ ha hb j hj => ?_, fun a0 b0 _ ha hb j hj => ?_, fun _ _ => trivial⟩
      · have hco := twCellOff_add_le c (Nat.lt_of_lt_of_le ha hdO) (Nat.lt_of_lt_of_le hb hdO)
        exact hzero _ (by unfold twTabBase; omega) (by omega)
      · have hcr := twTraceCell_range c (t := t) (Nat.lt_of_lt_of_le ha hdO) (Nat.lt_of_lt_of_le hb hdO)
        exact hzero _ (by omega) (by omega)
    | succ a' ih =>
      obtain ⟨hDoneA, hRemDstA, hRemScrA, hFrA⟩ := ih (by omega)
      simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, runN_append]
      let ea := runN (Wtw c) ((List.range a').flatMap fun a0 =>
        (List.range dO).flatMap fun b0 => twTraceCellNG c t a0 b0) e
      have hInvB : ∀ r ≤ dO,
          let er := runN (Wtw c) ((List.range r).flatMap fun b0 => twTraceCellNG c t a' b0) ea
          (∀ a0 b0, a0 < a' → b0 < dO → ∀ j < Btw c,
            er (twTabBase c t + twCellOff c a0 b0 + j) = (toTC (Btw c) (T a0 b0)).testBit j) ∧
          (∀ b0, b0 < r → ∀ j < Btw c,
            er (twTabBase c t + twCellOff c a' b0 + j) = (toTC (Btw c) (T a' b0)).testBit j) ∧
          (∀ a0 b0, (a0 = a' ∧ r ≤ b0 ∨ a' < a0) → a0 < dO → b0 < dO → ∀ j < Btw c,
            er (twTabBase c t + twCellOff c a0 b0 + j) = false) ∧
          (∀ a0 b0, (a0 = a' ∧ r ≤ b0 ∨ a' < a0) → a0 < dO → b0 < dO → ∀ j < TSCRtw c,
            er (twTraceScr c t + (a0 * Dtw c + b0) * TSCRtw c + j) = false) ∧
          (∀ i, i < twTraceScr c t ∨ twTabBase c t + TBYTEStw c ≤ i → er i = e i) := by
        intro r hr
        induction r with
        | zero =>
          simp only [List.range_zero, List.flatMap_nil, runN_nil]
          refine ⟨hDoneA, fun _ hb _ _ => by omega,
            fun a0 b0 hcond ha0 hb0 j hj => hRemDstA a0 b0 (by rcases hcond with ⟨rfl, _⟩ | hlt <;> omega) ha0 hb0 j hj,
            fun a0 b0 hcond ha0 hb0 j hj => hRemScrA a0 b0 (by rcases hcond with ⟨rfl, _⟩ | hlt <;> omega) ha0 hb0 j hj,
            hFrA⟩
        | succ b' ihB =>
          obtain ⟨hDA, hDB, hRD, hRS, hFrB⟩ := ihB (by omega)
          simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, runN_append]
          let eb := runN (Wtw c) ((List.range b').flatMap fun b0 => twTraceCellNG c t a' b0) ea
          have ha'lt : a' < dO := by omega
          have hb'lt : b' < dO := by omega
          have hzb : eb 0 = false := by dsimp only [eb]; rw [hFrB 0 (Or.inl (by omega))]; exact hz
          have hGb : TwTableEnc c (twGateBase c t) (workBagAt c t) G eb := by
            intro a0 b0 ha0 hb0 j hj
            have hWle : (workBagAt c t).length ≤ Ktw c := workBagAt_le_treewidth c ht
            have hco := twCellOff_add_le c
              (Nat.lt_of_lt_of_le ha0 (Nat.pow_le_pow_right (by decide) hWle))
              (Nat.lt_of_lt_of_le hb0 (Nat.pow_le_pow_right (by decide) hWle))
            dsimp only [eb]; rw [hFrB _ (Or.inl (by unfold twTraceScr; omega))]; exact hG a0 b0 ha0 hb0 j hj
          have hStep := twTraceCell_spec c G ht ha'lt hb'lt eb hzb hGb
            (hRS a' b' (Or.inl ⟨rfl, Nat.le_refl _⟩) ha'lt hb'lt)
            (hRD a' b' (Or.inl ⟨rfl, Nat.le_refl _⟩) ha'lt hb'lt)
          have hcr' := twTraceCell_range c (t := t) (Nat.lt_of_lt_of_le ha'lt hdO) (Nat.lt_of_lt_of_le hb'lt hdO)
          have hco' := twCellOff_add_le c (Nat.lt_of_lt_of_le ha'lt hdO) (Nat.lt_of_lt_of_le hb'lt hdO)
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · intro a0 b0 ha0 hb0 j hj
            have hlt : a0 * Dtw c + b0 < a' * Dtw c + b' := by
              have h1' : a0 * Dtw c + Dtw c ≤ a' * Dtw c := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
              have : b0 < Dtw c := Nat.lt_of_lt_of_le hb0 hdO
              omega
            have hdisj : twCellOff c a0 b0 + j < twCellOff c a' b' := by
              unfold twCellOff
              have : (a0 * Dtw c + b0 + 1) * Btw c ≤ (a' * Dtw c + b') * Btw c := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.succ_mul] at this; omega
            rw [hStep.2 _ (by omega) (by omega)]; exact hDA a0 b0 ha0 hb0 j hj
          · intro b0 hb0 j hj
            by_cases heq : b0 = b'
            · subst heq; exact hStep.1 j hj
            · have hdisj : twCellOff c a' b0 + j < twCellOff c a' b' := by
                unfold twCellOff
                have : (a' * Dtw c + b0 + 1) * Btw c ≤ (a' * Dtw c + b') * Btw c := Nat.mul_le_mul_right _ (by omega)
                rw [Nat.succ_mul] at this; omega
              rw [hStep.2 _ (by omega) (by omega)]; exact hDB b0 (by omega) j hj
          · intro a0 b0 hcond ha0 hb0 j hj
            have hgt : a' * Dtw c + b' < a0 * Dtw c + b0 := by
              rcases hcond with ⟨rfl, hle⟩ | hlt
              · omega
              · have h1' : a' * Dtw c + Dtw c ≤ a0 * Dtw c := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hlt
                have : b' < Dtw c := Nat.lt_of_lt_of_le hb'lt hdO
                omega
            have hdisj : twCellOff c a' b' + Btw c ≤ twCellOff c a0 b0 := by
              unfold twCellOff
              have : (a' * Dtw c + b' + 1) * Btw c ≤ (a0 * Dtw c + b0) * Btw c := Nat.mul_le_mul_right _ hgt
              rw [Nat.succ_mul] at this; omega
            rw [hStep.2 _ (by omega) (by omega)]
            exact hRD a0 b0 (by rcases hcond with ⟨rfl, hle⟩ | hlt; exact Or.inl ⟨rfl, by omega⟩; exact Or.inr hlt) ha0 hb0 j hj
          · intro a0 b0 hcond ha0 hb0 j hj
            have hgt : a' * Dtw c + b' < a0 * Dtw c + b0 := by
              rcases hcond with ⟨rfl, hle⟩ | hlt
              · omega
              · have h1' : a' * Dtw c + Dtw c ≤ a0 * Dtw c := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hlt
                have : b' < Dtw c := Nat.lt_of_lt_of_le hb'lt hdO
                omega
            have hdisj : (a' * Dtw c + b') * TSCRtw c + TSCRtw c ≤ (a0 * Dtw c + b0) * TSCRtw c := by
              rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hgt
            have hcr0 := twTraceCell_range c (t := t) (Nat.lt_of_lt_of_le ha0 hdO) (Nat.lt_of_lt_of_le hb0 hdO)
            rw [hStep.2 _ (by omega) (by omega)]
            exact hRS a0 b0 (by rcases hcond with ⟨rfl, hle⟩ | hlt; exact Or.inl ⟨rfl, by omega⟩; exact Or.inr hlt) ha0 hb0 j hj
          · intro i hi
            rw [hStep.2 i (by omega) (by omega)]; exact hFrB i hi
      obtain ⟨hDA, hDB, hRD, hRS, hFrB⟩ := hInvB dO (Nat.le_refl _)
      refine ⟨fun a0 b0 ha0 hb0 j hj => ?_,
        fun a0 b0 hle ha0 hb0 j hj => hRD a0 b0 (Or.inr hle) ha0 hb0 j hj,
        fun a0 b0 hle ha0 hb0 j hj => hRS a0 b0 (Or.inr hle) ha0 hb0 j hj, hFrB⟩
      by_cases heq : a0 = a'
      · subst heq; exact hDB b0 hb0 j hj
      · exact hDA a0 b0 (by omega) hb0 j hj
  obtain ⟨hDone, _, _, hFr⟩ := hInv dO (Nat.le_refl _)
  exact ⟨hDone, hFr⟩

/-- Exact correctness of compileTreewidth: it agrees with treewidthSimAccept c x on every input x. -/
theorem compileTreewidth_correct {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    evalClassical (compileTreewidth c) x = treewidthSimAccept c x := by
  have hev : evalClassical (compileTreewidth c) x =
      runN (Wtw c) (compileTreewidthNG c) (envOf (x.padZeros (Atw c))) (OUTtw c) := by
    unfold evalClassical compileTreewidth
    have hbr := envOf_bridge (W := Wtw c) (compileTreewidthNG c) (x.padZeros (Atw c))
    have hout : OUTtw c < Wtw c := by unfold Wtw Atw; omega
    have h1 := congrFun hbr (OUTtw c)
    simp only [envOf, dite_eq_left hout] at h1
    exact h1
  rw [hev]
  unfold compileTreewidthNG
  simp only [runN_append]
  let eInit := envOf (x.padZeros (Atw c))
  have hAtw_pos : 2 ≤ Atw c := by
    unfold Atw OUTtw twDiffCarry twDiffBase twThrBase twT3Carry twT3Base twT2Carry twT2Base twFinalBase twStepBase; omega
  have heInit_z : eInit 0 = false := by
    have h0' : 0 < n + Atw c := by omega
    have h : eInit 0 = (x.padZeros (Atw c)).get ⟨0, h0'⟩ := by
      dsimp only [eInit, envOf]; rw [dite_eq_left h0']
    rw [h, Bits.get_padZeros x (Atw c) 0 h0', dite_eq_left (by omega)]
  have heInit_zero : ∀ i, i < Atw c → eInit i = false := fun i hi => by
    have hlt : i < n + Atw c := by omega
    have h : eInit i = (x.padZeros (Atw c)).get ⟨i, hlt⟩ := by
      dsimp only [eInit, envOf]; rw [dite_eq_left hlt]
    rw [h, Bits.get_padZeros x (Atw c) i hlt, dite_eq_left hi]
  have heInit_X : ∀ i (hi : i < n), eInit (Atw c + i) = x.get ⟨i, hi⟩ := fun i hi => by
    have hlt : Atw c + i < n + Atw c := by omega
    have h : eInit (Atw c + i) = (x.padZeros (Atw c)).get ⟨Atw c + i, hlt⟩ := by
      dsimp only [eInit, envOf]; rw [dite_eq_left hlt]
    rw [h, Bits.get_padZeros x (Atw c) (Atw c + i) hlt, dite_eq_right (by omega)]
    congr 1; apply Fin.ext; simp
  let e0 := runN (Wtw c) (notG 1) eInit
  have he0_eq : ∀ i, e0 i = if i = 1 then true else eInit i := fun i => by
    dsimp only [e0]
    rw [notG_run (W := Wtw c) (t := 1) eInit heInit_z (by unfold Wtw; omega) (by decide) i]
    by_cases hi : i = 1
    · subst hi; simp [heInit_zero 1 (by omega)]
    · simp [hi]
  have hStepInv : ∀ t ≤ Ltw c,
      let et := runN (Wtw c) ((List.range t).flatMap fun s => twStepNG c s) e0
      et 0 = false ∧
      et 1 = true ∧
      (∀ i (hi : i < n), et (Atw c + i) = x.get ⟨i, hi⟩) ∧
      (∀ i, twStepBase c t ≤ i → i < Atw c → et i = false) ∧
      (∀ s < t, TwTableEnc c (twTabBase c s) (outBagAt c s) (twTableAt c x s) et) := by
    intro t ht
    induction t with
    | zero =>
      simp only [List.range_zero, List.flatMap_nil, runN_nil]
      refine ⟨by rw [he0_eq 0]; simp [heInit_z], by rw [he0_eq 1]; simp,
        fun i hi => by rw [he0_eq (Atw c + i), ite_eq_right (by omega)]; exact heInit_X i hi,
        fun i hlo hhi => by
          have : 2 ≤ i := by unfold twStepBase at hlo; omega
          rw [he0_eq i, ite_eq_right (by omega)]; exact heInit_zero i hhi,
        fun _ hs => by omega⟩
    | succ t ih =>
      obtain ⟨hzt, h1t, hXt, hzerot, hTabst⟩ := ih (by omega)
      simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, runN_append]
      let et := runN (Wtw c) ((List.range t).flatMap fun s => twStepNG c s) e0
      unfold twStepNG
      simp only [runN_append]
      have htlt : t < Ltw c := by omega
      have hsb_le_A : twStepBase c (t + 1) ≤ Atw c := by
        have h1' := twStepBase_le_finalBase c ht
        have h2' : twFinalBase c ≤ Atw c := by
          unfold Atw OUTtw twDiffCarry twDiffBase twThrBase twT3Carry twT3Base twT2Carry twT2Base; omega
        omega
      have hms_eq : twMergeScr c t = twStepBase c t := rfl
      have hmb_le_gs : twMergeBase c t + TBYTEStw c = twGateScr c t := rfl
      have hgb_le_ts : twGateBase c t + TBYTEStw c = twTraceScr c t := rfl
      have htb_eq : twTabBase c t + TBYTEStw c = twStepBase c (t + 1) := (twStepBase_succ c t).symm
      have hsb_le_gs : twStepBase c t ≤ twGateScr c t := by
        unfold twGateScr twMergeBase twMergeScr; omega
      have hgs_le_ts : twGateScr c t ≤ twTraceScr c t := by
        unfold twTraceScr twGateBase; omega
      have hgs_le_tb : twGateScr c t ≤ twStepBase c (t + 1) := by
        rw [← htb_eq]; unfold twTabBase twTraceScr twGateBase; omega
      have hts_le_tb : twTraceScr c t ≤ twStepBase c (t + 1) := by
        rw [← htb_eq]; unfold twTabBase; omega
      have hM := twMergeStage_spec c x htlt et hzt h1t hXt hTabst
        (fun i hlo hhi => hzerot i hlo (by omega))
      let eM := runN (Wtw c) (twMergeStageNG c t) et
      have hzM : eM 0 = false := by dsimp only [eM]; rw [hM.2 0 (Or.inl (by unfold twMergeScr twStepBase; omega))]; exact hzt
      have hG := twGateStage_spec c _ htlt eM hzM hM.1
        (fun i hlo hhi => by
          dsimp only [eM]; rw [hM.2 i (Or.inr (by omega))]
          exact hzerot i (by omega) (by omega))
      let eG := runN (Wtw c) (twGateStageNG c t) eM
      have hzG : eG 0 = false := by dsimp only [eG]; rw [hG.2 0 (Or.inl (by unfold twGateScr twMergeBase twMergeScr twStepBase; omega))]; exact hzM
      have hT := twTraceStage_spec c _ htlt eG hzG hG.1
        (fun i hlo hhi => by
          dsimp only [eG]; rw [hG.2 i (Or.inr (by omega))]
          dsimp only [eM]; rw [hM.2 i (Or.inr (by omega))]
          exact hzerot i (by omega) (by omega))
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · change runN (Wtw c) (twTraceStageNG c t) eG 0 = false
        rw [hT.2 0 (Or.inl (by unfold twTraceScr twGateBase twGateScr twMergeBase twMergeScr twStepBase; omega))]; exact hzG
      · change runN (Wtw c) (twTraceStageNG c t) eG 1 = true
        rw [hT.2 1 (Or.inl (by unfold twTraceScr twGateBase twGateScr twMergeBase twMergeScr twStepBase; omega))]
        dsimp only [eG]; rw [hG.2 1 (Or.inl (by unfold twGateScr twMergeBase twMergeScr twStepBase; omega))]
        dsimp only [eM]; rw [hM.2 1 (Or.inl (by unfold twMergeScr twStepBase; omega))]
        exact h1t
      · intro i hi
        change runN (Wtw c) (twTraceStageNG c t) eG (Atw c + i) = x.get ⟨i, hi⟩
        rw [hT.2 _ (Or.inr (by omega))]
        dsimp only [eG]; rw [hG.2 _ (Or.inr (by omega))]
        dsimp only [eM]; rw [hM.2 _ (Or.inr (by omega))]
        exact hXt i hi
      · intro i hlo hhi
        change runN (Wtw c) (twTraceStageNG c t) eG i = false
        rw [hT.2 i (Or.inr (by omega))]
        dsimp only [eG]; rw [hG.2 i (Or.inr (by omega))]
        dsimp only [eM]; rw [hM.2 i (Or.inr (by omega))]
        exact hzerot i (by omega) hhi
      · intro s hs
        by_cases hst : s = t
        · subst hst
          have htwEq : twTableAt c x s =
              dmTrace (workBagAt c s) (outBagAt c s)
                (dmGate (workBagAt c s) c.gates[s]
                  (dmMerge (x.padZeros c.ancillas) (workBagAt c s)
                    ((parentsAt c s).map fun p => (outBagAt c p, twTableAt c x p)))) :=
            twTableAt_eq c x htlt
          rw [htwEq]
          exact hT.1
        · have hslt : s < t := by omega
          intro a0 b0 ha0 hb0 j hj
          have hs_le := twTabBase_le_stepBase c hslt
          have hOle := outBagAt_le_treewidth c (Nat.lt_trans hslt htlt)
          have hco := twCellOff_add_le c
            (Nat.lt_of_lt_of_le ha0 (Nat.pow_le_pow_right (by decide) hOle))
            (Nat.lt_of_lt_of_le hb0 (Nat.pow_le_pow_right (by decide) hOle))
          change runN (Wtw c) (twTraceStageNG c t) eG _ = _
          rw [hT.2 _ (Or.inl (by unfold twTraceScr twGateBase twGateScr twMergeBase twMergeScr; omega))]
          dsimp only [eG]; rw [hG.2 _ (Or.inl (by unfold twGateScr twMergeBase twMergeScr; omega))]
          dsimp only [eM]; rw [hM.2 _ (Or.inl (by unfold twMergeScr; omega))]
          exact hTabst s hslt a0 b0 ha0 hb0 j hj
  obtain ⟨hzL, _, hXL, hzeroL, hTabsL⟩ := hStepInv (Ltw c) (Nat.le_refl _)
  let eL := runN (Wtw c) ((List.range (Ltw c)).flatMap fun t => twStepNG c t) e0
  unfold twFinalStageNG treewidthSimAccept treewidthAcceptWeight treewidthOutH
  cases hown : ownerAt c (Ltw c) c.output with
  | none =>
    have hown' : ownerAt c c.gates.length c.output = none := hown
    rw [hown']
    simp only
    by_cases hanc : c.output.val < c.ancillas
    · simp only [hanc, ↓reduceIte, runN_nil]
      have hpad : (x.padZeros c.ancillas).get c.output = false := by
        rw [Bits.get_padZeros x c.ancillas c.output.val c.output.isLt, dite_eq_left hanc]
      rw [hpad]
      have hout_lt_A : OUTtw c < Atw c := by unfold Atw; omega
      have hout_ge_L : twStepBase c (Ltw c) ≤ OUTtw c := by
        unfold OUTtw twDiffCarry twDiffBase twThrBase twT3Carry twT3Base twT2Carry twT2Base twFinalBase twStepBase; omega
      have hzout : eL (OUTtw c) = false := hzeroL (OUTtw c) hout_ge_L hout_lt_A
      change eL (OUTtw c) = _
      rw [hzout]
      simp
    · simp only [hanc, ↓reduceIte]
      have hwlt : c.output.val - c.ancillas < n := by have := c.output.isLt; omega
      have hpad : (x.padZeros c.ancillas).get c.output = x.get ⟨c.output.val - c.ancillas, hwlt⟩ := by
        rw [Bits.get_padZeros x c.ancillas c.output.val c.output.isLt, dite_eq_right hanc]
      rw [hpad]
      have hout_lt_A : OUTtw c < Atw c := by unfold Atw; omega
      have hout_ge_L : twStepBase c (Ltw c) ≤ OUTtw c := by
        unfold OUTtw twDiffCarry twDiffBase twThrBase twT3Carry twT3Base twT2Carry twT2Base twFinalBase twStepBase; omega
      have hout0 : eL (OUTtw c) = false := hzeroL (OUTtw c) hout_ge_L hout_lt_A
      have hcp := copyG_run (W := Wtw c) (a := Atw c + (c.output.val - c.ancillas)) (t := OUTtw c) eL hzL
        (by unfold Wtw; omega) (by unfold Wtw; omega) (by omega) (by unfold OUTtw twDiffCarry twDiffBase twThrBase twT3Carry twT3Base twT2Carry twT2Base twFinalBase twStepBase; omega) (OUTtw c)
      change runN (Wtw c) (copyG (Atw c + (c.output.val - c.ancillas)) (OUTtw c)) eL (OUTtw c) = _
      rw [hcp]
      simp only [↓reduceIte, hout0, Bool.false_xor]
      rw [show eL (Atw c + (c.output.val - c.ancillas)) = x.get ⟨c.output.val - c.ancillas, hwlt⟩ from hXL _ hwlt]
      cases x.get ⟨c.output.val - c.ancillas, hwlt⟩ <;> simp
  | some t_out =>
    simp only [runN_append]
    have ht_out : t_out < Ltw c := ownerAt_lt c (Ltw c) c.output t_out hown
    have hO_sing : outBagAt c t_out = [c.output] := outBagAt_final_eq_singleton c hown
    have h1lt : 1 < 2 ^ (outBagAt c t_out).length := by rw [hO_sing]; simp
    have hOle : (outBagAt c t_out).length ≤ Ktw c := outBagAt_le_treewidth c ht_out
    have h1D : 1 < Dtw c := Nat.lt_of_lt_of_le h1lt (Nat.pow_le_pow_right (by decide) hOle)
    have hco11 := twCellOff_add_le c h1D h1D
    have htab_le : twTabBase c t_out + TBYTEStw c ≤ twFinalBase c := by
      have h1' : twTabBase c t_out + TBYTEStw c = twStepBase c (t_out + 1) := (twStepBase_succ c t_out).symm
      have h2' := twStepBase_le_finalBase c (show t_out + 1 ≤ Ltw c by omega)
      omega
    have hCtw : Ctw c = 4 * Btw c + 1 := rfl
    have hBtw_ge : 4 ≤ Btw c := by unfold Btw; omega
    have hH_le : compHAt c t_out ≤ Htw c := compHAt_le_hCount c ht_out
    have hH1_lt_B : compHAt c t_out + 1 < Btw c := by unfold Btw; omega
    have hfb_eq : twFinalBase c = twStepBase c (Ltw c) := rfl
    have ht2b : twT2Base c = twFinalBase c := rfl
    have ht2c : twT2Carry c = twT2Base c + Btw c := rfl
    have ht3b : twT3Base c = twT2Carry c + Ctw c := rfl
    have ht3c : twT3Carry c = twT3Base c + Btw c := rfl
    have hthrb : twThrBase c = twT3Carry c + Ctw c := rfl
    have hdiffb : twDiffBase c = twThrBase c + Btw c := rfl
    have hdiffc : twDiffCarry c = twDiffBase c + Btw c := rfl
    have houttw : OUTtw c = twDiffCarry c + Ctw c := rfl
    have hAtw : Atw c = OUTtw c + 1 := rfl
    have hWtw : Wtw c = n + Atw c := rfl
    have hfb_pos : 0 < twFinalBase c := by unfold twFinalBase twStepBase; omega
    let Hout := compHAt c t_out
    let W_acc_int : Int := twTableAt c x t_out 1 1
    have hown' : ownerAt c c.gates.length c.output = some t_out := hown
    rw [hown']
    have hW_nonneg : 0 ≤ W_acc_int := by
      have heq := (treewidthAcceptWeight_eq c x).2
      unfold treewidthAcceptWeight at heq
      rw [hown'] at heq
      dsimp only at heq
      have hpow_eq : ((2 ^ (hCount c.gates - treewidthOutH c) : Nat) : Int) = (2 : Int) ^ (hCount c.gates - treewidthOutH c) := by simp
      have hpos : (0 : Int) < (2 : Int) ^ (hCount c.gates - treewidthOutH c) := by
        rw [← hpow_eq]; exact Int.natCast_pos.mpr (Nat.two_pow_pos _)
      have hnn : (0 : Int) ≤ (acceptWeight (runQuantum c x) c.output : Nat) := Int.natCast_nonneg _
      have hprod : 0 ≤ W_acc_int * (2 : Int) ^ (hCount c.gates - treewidthOutH c) := by
        dsimp only [W_acc_int]; rw [← heq]; exact hnn
      exact Int.nonneg_of_mul_nonneg_left hprod hpos
    have hW_abs : W_acc_int.natAbs ≤ 2 ^ Hout := twTableAt_natAbs_le c x ht_out h1lt h1lt
    have hsp1 := addSubG_spec (W := Wtw c) (B := Btw c) false
      (twTabBase c t_out + twCellOff c 1 1) (twTabBase c t_out + twCellOff c 1 1)
      (twT2Base c) (twT2Carry c) W_acc_int W_acc_int eL hzL
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (hTabsL t_out ht_out 1 1 h1lt h1lt) (hTabsL t_out ht_out 1 1 h1lt h1lt)
      (fun j hj => hzeroL _ (by omega) (by omega))
      (fun j hj => hzeroL _ (by omega) (by omega))
    let e1 := runN (Wtw c) (addSubG (Btw c) false (twTabBase c t_out + twCellOff c 1 1)
      (twTabBase c t_out + twCellOff c 1 1) (twT2Base c) (twT2Carry c)) eL
    have hz1 : e1 0 = false := by dsimp only [e1]; rw [hsp1.2 0 (by omega) (by omega)]; exact hzL
    have hsp2 := addSubG_spec (W := Wtw c) (B := Btw c) false
      (twT2Base c) (twTabBase c t_out + twCellOff c 1 1)
      (twT3Base c) (twT3Carry c) (W_acc_int + W_acc_int) W_acc_int e1 hz1
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (by simpa using hsp1.1)
      (fun j hj => by dsimp only [e1]; rw [hsp1.2 _ (by omega) (by omega)]; exact hTabsL t_out ht_out 1 1 h1lt h1lt j hj)
      (fun j hj => by dsimp only [e1]; rw [hsp1.2 _ (by omega) (by omega)]; exact hzeroL _ (by omega) (by omega))
      (fun j hj => by dsimp only [e1]; rw [hsp1.2 _ (by omega) (by omega)]; exact hzeroL _ (by omega) (by omega))
    let e2 := runN (Wtw c) (addSubG (Btw c) false (twT2Base c) (twTabBase c t_out + twCellOff c 1 1)
      (twT3Base c) (twT3Carry c)) e1
    have hz2 : e2 0 = false := by dsimp only [e2]; rw [hsp2.2 0 (by omega) (by omega)]; exact hz1
    let e3 := runN (Wtw c) (notG (twThrBase c + (Hout + 1))) e2
    have he3_eq : ∀ i, e3 i = if i = twThrBase c + (Hout + 1) then true else e2 i := fun i => by
      dsimp only [e3]
      rw [notG_run (W := Wtw c) (t := twThrBase c + (Hout + 1)) e2 hz2 (by omega) (by omega) i]
      by_cases hi : i = twThrBase c + (Hout + 1)
      · subst hi
        have hz_thr : e2 (twThrBase c + (Hout + 1)) = false := by
          dsimp only [e2]; rw [hsp2.2 _ (by omega) (by omega)]
          dsimp only [e1]; rw [hsp1.2 _ (by omega) (by omega)]
          exact hzeroL _ (by omega) (by omega)
        simp [hz_thr]
      · simp [hi]
    have hz3 : e3 0 = false := by rw [he3_eq 0, ite_eq_right (by omega)]; exact hz2
    have he3_thr : ∀ j < Btw c, e3 (twThrBase c + j) = (toTC (Btw c) ((2 * 2 ^ Hout : Nat) : Int)).testBit j := fun j hj => by
      rw [toTC_ofNat]
      have hpow_eq : 2 * 2 ^ Hout = 2 ^ (Hout + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      have hlt_B : 2 ^ (Hout + 1) < 2 ^ Btw c := Nat.pow_lt_pow_right (by decide) hH1_lt_B
      rw [hpow_eq, Nat.mod_eq_of_lt hlt_B, he3_eq]
      have htb : (2 ^ (Hout + 1)).testBit j = decide (j = Hout + 1) := by
        have hsh : 2 ^ (Hout + 1) = 1 <<< (Hout + 1) := by rw [Nat.shiftLeft_eq, Nat.one_mul]
        rw [hsh, Nat.testBit_shiftLeft]
        by_cases heq : j = Hout + 1
        · subst heq; simp
        · by_cases hle : Hout + 1 ≤ j
          · cases hm : j - (Hout + 1) with
            | zero => omega
            | succ r =>
              have h0 : 1 >>> (r + 1) = 0 := by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))
              simp [Nat.testBit, h0, heq, hle]
          · simp [heq, hle]
      rw [htb]
      by_cases heq : j = Hout + 1
      · subst heq; simp
      · have hne : twThrBase c + j ≠ twThrBase c + (Hout + 1) := by omega
        rw [ite_eq_right hne, decide_eq_false heq]
        dsimp only [e2]; rw [hsp2.2 _ (by omega) (by omega)]
        dsimp only [e1]; rw [hsp1.2 _ (by omega) (by omega)]
        exact hzeroL _ (by omega) (by omega)
    have hsp4 := addSubG_spec (W := Wtw c) (B := Btw c) true
      (twT3Base c) (twThrBase c) (twDiffBase c) (twDiffCarry c)
      (W_acc_int + W_acc_int + W_acc_int) ((2 * 2 ^ Hout : Nat) : Int) e3 hz3
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (fun j hj => by rw [he3_eq, ite_eq_right (by omega)]; exact hsp2.1 j hj)
      he3_thr
      (fun j hj => by
        rw [he3_eq, ite_eq_right (by omega)]
        dsimp only [e2]; rw [hsp2.2 _ (by omega) (by omega)]
        dsimp only [e1]; rw [hsp1.2 _ (by omega) (by omega)]
        exact hzeroL _ (by omega) (by omega))
      (fun j hj => by
        rw [he3_eq, ite_eq_right (by omega)]
        dsimp only [e2]; rw [hsp2.2 _ (by omega) (by omega)]
        dsimp only [e1]; rw [hsp1.2 _ (by omega) (by omega)]
        exact hzeroL _ (by omega) (by omega))
    let e4 := runN (Wtw c) (addSubG (Btw c) true (twT3Base c) (twThrBase c) (twDiffBase c) (twDiffCarry c)) e3
    have hz4 : e4 0 = false := by dsimp only [e4]; rw [hsp4.2 0 (by omega) (by omega)]; exact hz3
    have hout4 : e4 (OUTtw c) = false := by
      dsimp only [e4]; rw [hsp4.2 (OUTtw c) (by omega) (by omega), he3_eq, ite_eq_right (by omega)]
      dsimp only [e2]; rw [hsp2.2 (OUTtw c) (by omega) (by omega)]
      dsimp only [e1]; rw [hsp1.2 (OUTtw c) (by omega) (by omega)]
      exact hzeroL (OUTtw c) (by omega) (by omega)
    let e5 := runN (Wtw c) (notG (OUTtw c)) e4
    have hz5 : e5 0 = false := by
      dsimp only [e5]; rw [notG_run (W := Wtw c) (t := OUTtw c) e4 hz4 (by omega) (by omega) 0, ite_eq_right (by omega)]; exact hz4
    have he5_out : e5 (OUTtw c) = true := by
      dsimp only [e5]; rw [notG_run (W := Wtw c) (t := OUTtw c) e4 hz4 (by omega) (by omega) (OUTtw c)]
      simp [hout4]
    have he5_sign : e5 (twDiffBase c + (Btw c - 1)) =
        (toTC (Btw c) ((W_acc_int + W_acc_int + W_acc_int) - ((2 * 2 ^ Hout : Nat) : Int))).testBit (Btw c - 1) := by
      dsimp only [e5]
      rw [notG_run (W := Wtw c) (t := OUTtw c) e4 hz4 (by omega) (by omega) _, ite_eq_right (by omega)]
      simpa using hsp4.1 (Btw c - 1) (by omega)
    change runN (Wtw c) (copyG (twDiffBase c + (Btw c - 1)) (OUTtw c)) e5 (OUTtw c) = _
    rw [copyG_run (W := Wtw c) (a := twDiffBase c + (Btw c - 1)) (t := OUTtw c) e5 hz5
      (by omega) (by omega) (by omega) (by omega) (OUTtw c)]
    simp only [↓reduceIte, he5_out, he5_sign, Bool.true_xor]
    let v : Int := (W_acc_int + W_acc_int + W_acc_int) - ((2 * 2 ^ Hout : Nat) : Int)
    have hpow_B1 : 4 * 2 ^ Hout ≤ 2 ^ (Btw c - 1) := by
      have hle : Hout + 2 ≤ Btw c - 1 := by unfold Btw; omega
      calc 4 * 2 ^ Hout = 2 ^ (Hout + 2) := by rw [Nat.pow_succ, Nat.pow_succ]; omega
        _ ≤ 2 ^ (Btw c - 1) := Nat.pow_le_pow_right (by decide) hle
    have h2H_pos : 0 < 2 ^ Hout := Nat.two_pow_pos Hout
    have hW_le_int : W_acc_int ≤ (2 ^ Hout : Nat) := by omega
    have hv_lo : -((2 ^ (Btw c - 1) : Nat) : Int) ≤ v := by dsimp only [v]; omega
    have hv_hi : v < ((2 ^ (Btw c - 1) : Nat) : Int) := by dsimp only [v]; omega
    have hpow_split : 2 ^ Btw c = 2 * 2 ^ (Btw c - 1) := by
      have hEq : Btw c = (Btw c - 1) + 1 := by omega
      calc 2 ^ Btw c = 2 ^ ((Btw c - 1) + 1) := by rw [← hEq]
        _ = 2 ^ (Btw c - 1) * 2 := Nat.pow_succ _ _
        _ = 2 * 2 ^ (Btw c - 1) := Nat.mul_comm _ _
    have htb_sign : ∀ m : Nat, m < 2 ^ Btw c → m.testBit (Btw c - 1) = decide (2 ^ (Btw c - 1) ≤ m) := by
      intro m hm
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      by_cases hge : 2 ^ (Btw c - 1) ≤ m
      · have hdiv : m / 2 ^ (Btw c - 1) = 1 := by
          have h1 : 1 ≤ m / 2 ^ (Btw c - 1) := Nat.le_div_iff_mul_le (Nat.two_pow_pos _) |>.mpr (by omega)
          have h2 : m / 2 ^ (Btw c - 1) < 2 := Nat.div_lt_of_lt_mul (by omega)
          omega
        simp [hdiv, hge]
      · have hdiv : m / 2 ^ (Btw c - 1) = 0 := Nat.div_eq_of_lt (by omega)
        simp [hdiv, hge]
    have hsign_eq : (toTC (Btw c) v).testBit (Btw c - 1) = decide (v < 0) := by
      rw [htb_sign (toTC (Btw c) v) (toTC_lt (Btw c) v)]
      have hpow_int : (2 ^ Btw c : Int) = 2 * ((2 ^ (Btw c - 1) : Nat) : Int) := by exact_mod_cast hpow_split
      unfold toTC
      by_cases hv : v < 0
      · have hge : 2 ^ (Btw c - 1) ≤ (v % (2 ^ Btw c : Int)).toNat := by
          have hmod : v % (2 ^ Btw c : Int) = v + (2 ^ Btw c : Int) := by
            have h1 : v + (2 ^ Btw c : Int) = (v + (2 ^ Btw c : Int)) % (2 ^ Btw c : Int) :=
              (Int.emod_eq_of_lt (by omega) (by omega)).symm
            rw [Int.add_emod_right] at h1; exact h1.symm
          rw [hmod]; omega
        simp [hv, hge]
      · have hlt : (v % (2 ^ Btw c : Int)).toNat < 2 ^ (Btw c - 1) := by
          have hmod : v % (2 ^ Btw c : Int) = v := Int.emod_eq_of_lt (by omega) (by omega)
          rw [hmod]; omega
        simp [hv, Nat.not_le.mpr hlt]
    have hnot : (!(toTC (Btw c) v).testBit (Btw c - 1)) = decide (0 ≤ v) := by
      rw [hsign_eq]; by_cases hv : v < 0 <;> simp [hv] <;> omega
    have h3eq : (3 * W_acc_int ≥ 2 * ((2 ^ Hout : Nat) : Int)) ↔ (0 ≤ v) := by
      dsimp only [v]; omega
    have hv_eq2 : W_acc_int + W_acc_int + W_acc_int - ((2 * 2 ^ Hout : Nat) : Int) = v := by
      dsimp only [v]
    rw [show (toTC (Btw c) (W_acc_int + W_acc_int + W_acc_int - ((2 * 2 ^ Hout : Nat) : Int))).testBit (Btw c - 1) =
        (toTC (Btw c) v).testBit (Btw c - 1) by rw [hv_eq2], hnot]
    have hpow_cast : (2 : Int) * (2 ^ Hout : Int) = 2 * ((2 ^ Hout : Nat) : Int) := by simp
    by_cases h0 : 0 ≤ v
    · rw [decide_eq_true h0]
      symm; exact decide_eq_true (by dsimp only [Hout, W_acc_int] at h3eq; rw [hpow_cast]; exact h3eq.mpr h0)
    · rw [decide_eq_false h0]
      symm; exact decide_eq_false (by intro h'; dsimp only [Hout, W_acc_int] at h3eq; rw [hpow_cast] at h'; exact h0 (h3eq.mp h'))

/-! ### Polynomial Size Bound: compileTreewidth_size_poly -/

private theorem two_pow_logTreewidth_poly (f : QuantumFamily) (hLog : LogTreewidth f) :
    PolyBounded (fun n => Dtw (f n)) := by
  obtain ⟨a, b, hbd⟩ := hLog
  refine ⟨2 ^ b, a, fun n => ?_⟩
  unfold Dtw Ktw
  have h1 : 2 ^ treewidth (f n) ≤ 2 ^ (a * Nat.log2 n + b) :=
    Nat.pow_le_pow_right (by decide) (hbd n)
  have h2 : 2 ^ (a * Nat.log2 n + b) = 2 ^ b * (2 ^ Nat.log2 n) ^ a := by
    rw [Nat.pow_add, Nat.mul_comm a, Nat.pow_mul, Nat.mul_comm]
  have h3 : 2 ^ Nat.log2 n ≤ n + 1 := by
    by_cases hn : n = 0
    · subst hn; decide
    · exact Nat.le_trans ((Nat.le_log2 hn).mp (Nat.le_refl _)) (Nat.le_succ n)
  have h4 : (2 ^ Nat.log2 n) ^ a ≤ (n + 1) ^ a := Nat.pow_le_pow_left h3 a
  calc 2 ^ treewidth (f n) ≤ 2 ^ b * (2 ^ Nat.log2 n) ^ a := by rw [← h2]; exact h1
    _ ≤ 2 ^ b * (n + 1) ^ a := Nat.mul_le_mul_left _ h4

private theorem list_flatMap_length_le {α β : Type _} (l : List α) (f : α → List β) (M : Nat)
    (h : ∀ x ∈ l, (f x).length ≤ M) :
    (l.flatMap f).length ≤ l.length * M := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := h x (List.mem_cons_self ..)
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [Nat.succ_mul]
    omega

private theorem twMergeCellNG_length_le {n : Nat} (c : QuantumCircuit n) (t a b : Nat) (ht : t < Ltw c) :
    (twMergeCellNG c t a b).length ≤ 1 + 5 * Ktw c + 2 * (Btw c * (21 * Btw c + 1)) + 2 * Btw c := by
  unfold twMergeCellNG
  simp only [List.length_append, notG]
  have hWle : (workBagAt c t).length ≤ Ktw c := workBagAt_le_treewidth c ht
  have hloop : ((List.range (workBagAt c t).length).flatMap fun j =>
      match (workBagAt c t)[j]? with
      | none => []
      | some w =>
        let cIn := twMergeScr c t + (a * Dtw c + b) * MSCRtw c + 2 * j
        let nx := twMergeScr c t + (a * Dtw c + b) * MSCRtw c + 2 * j + 1
        let cOut := twMergeScr c t + (a * Dtw c + b) * MSCRtw c + 2 * (j + 1)
        if (ownerAt c t w).isSome then copyG cIn cOut
        else if w.val < c.ancillas then
          if !(a.testBit j) && !(b.testBit j) then copyG cIn cOut else []
        else
          if a.testBit j != b.testBit j then []
          else if a.testBit j then
            andG cIn (Atw c + (w.val - c.ancillas)) cOut
          else
            notG nx ++ copyG (Atw c + (w.val - c.ancillas)) nx ++ andG cIn nx cOut).length ≤ 5 * Ktw c := by
    refine Nat.le_trans (list_flatMap_length_le (List.range (workBagAt c t).length) _ 5 (fun j _ => by
      dsimp only
      cases (workBagAt c t)[j]? with
      | none => simp
      | some w =>
        dsimp only
        split
        · simp [copyG]
        · split
          · split <;> simp [copyG]
          · split
            · simp
            · split <;> simp [andG, notG, copyG])) ?_
    simp only [List.length_range]
    have : (workBagAt c t).length * 5 ≤ Ktw c * 5 := Nat.mul_le_mul_right 5 hWle
    omega
  have htail : (match parentsAt c t with
      | [] => copyG (twMergeScr c t + (a * Dtw c + b) * MSCRtw c + 2 * (workBagAt c t).length) (twMergeBase c t + twCellOff c a b)
      | [s1] =>
        let r1 := twTabBase c s1 + twCellOff c (projBits (outBagAt c s1) (workBagAt c t) a) (projBits (outBagAt c s1) (workBagAt c t) b)
        andRegG (Btw c) (twMergeScr c t + (a * Dtw c + b) * MSCRtw c + 2 * (workBagAt c t).length) r1 (twMergeBase c t + twCellOff c a b)
      | [s1, s2] =>
        let r1 := twTabBase c s1 + twCellOff c (projBits (outBagAt c s1) (workBagAt c t) a) (projBits (outBagAt c s1) (workBagAt c t) b)
        let r2 := twTabBase c s2 + twCellOff c (projBits (outBagAt c s2) (workBagAt c t) a) (projBits (outBagAt c s2) (workBagAt c t) b)
        mulRegG (Btw c) r1 r2 (twMergeScr c t + (a * Dtw c + b) * MSCRtw c + 2 * (Ktw c + 1)) ++
        andRegG (Btw c) (twMergeScr c t + (a * Dtw c + b) * MSCRtw c + 2 * (workBagAt c t).length)
          (mulOut (Btw c) (twMergeScr c t + (a * Dtw c + b) * MSCRtw c + 2 * (Ktw c + 1))) (twMergeBase c t + twCellOff c a b)
      | s1 :: s2 :: s3 :: _ =>
        let r1 := twTabBase c s1 + twCellOff c (projBits (outBagAt c s1) (workBagAt c t) a) (projBits (outBagAt c s1) (workBagAt c t) b)
        let r2 := twTabBase c s2 + twCellOff c (projBits (outBagAt c s2) (workBagAt c t) a) (projBits (outBagAt c s2) (workBagAt c t) b)
        let r3 := twTabBase c s3 + twCellOff c (projBits (outBagAt c s3) (workBagAt c t) a) (projBits (outBagAt c s3) (workBagAt c t) b)
        mulRegG (Btw c) r1 r2 (twMergeScr c t + (a * Dtw c + b) * MSCRtw c + 2 * (Ktw c + 1)) ++
        mulRegG (Btw c) (mulOut (Btw c) (twMergeScr c t + (a * Dtw c + b) * MSCRtw c + 2 * (Ktw c + 1))) r3
          (twMergeScr c t + (a * Dtw c + b) * MSCRtw c + 2 * (Ktw c + 1) + MULStw c) ++
        andRegG (Btw c) (twMergeScr c t + (a * Dtw c + b) * MSCRtw c + 2 * (workBagAt c t).length)
          (mulOut (Btw c) (twMergeScr c t + (a * Dtw c + b) * MSCRtw c + 2 * (Ktw c + 1) + MULStw c))
          (twMergeBase c t + twCellOff c a b)).length ≤ 2 * (Btw c * (21 * Btw c + 1)) + 2 * Btw c := by
    cases parentsAt c t with
    | nil => simp [copyG]; unfold Btw; omega
    | cons s1 r1 =>
      cases r1 with
      | nil => rw [andRegG_length]; omega
      | cons s2 r2 =>
        cases r2 with
        | nil =>
          simp only [List.length_append, andRegG_length]
          have h1 := mulRegG_length (Btw c)
            (twTabBase c s1 + twCellOff c (projBits (outBagAt c s1) (workBagAt c t) a) (projBits (outBagAt c s1) (workBagAt c t) b))
            (twTabBase c s2 + twCellOff c (projBits (outBagAt c s2) (workBagAt c t) a) (projBits (outBagAt c s2) (workBagAt c t) b))
            (twMergeScr c t + (a * Dtw c + b) * MSCRtw c + 2 * (Ktw c + 1))
          omega
        | cons s3 r3 =>
          simp only [List.length_append, andRegG_length]
          have h1 := mulRegG_length (Btw c)
            (twTabBase c s1 + twCellOff c (projBits (outBagAt c s1) (workBagAt c t) a) (projBits (outBagAt c s1) (workBagAt c t) b))
            (twTabBase c s2 + twCellOff c (projBits (outBagAt c s2) (workBagAt c t) a) (projBits (outBagAt c s2) (workBagAt c t) b))
            (twMergeScr c t + (a * Dtw c + b) * MSCRtw c + 2 * (Ktw c + 1))
          have h2 := mulRegG_length (Btw c)
            (mulOut (Btw c) (twMergeScr c t + (a * Dtw c + b) * MSCRtw c + 2 * (Ktw c + 1)))
            (twTabBase c s3 + twCellOff c (projBits (outBagAt c s3) (workBagAt c t) a) (projBits (outBagAt c s3) (workBagAt c t) b))
            (twMergeScr c t + (a * Dtw c + b) * MSCRtw c + 2 * (Ktw c + 1) + MULStw c)
          omega
  simp only [List.length_singleton]
  exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.le_refl 1) hloop) htail) (by omega)

private theorem twGateCellNG_length_le {n : Nat} (c : QuantumCircuit n) (t a b : Nat) :
    (twGateCellNG c t a b).length ≤ 3 * (20 * Btw c + 2) := by
  unfold twGateCellNG
  cases c.gates[t]? with
  | none => simp
  | some g =>
    cases g with
    | x _ => rw [CutwidthUniform.copyRegG_length]; omega
    | cnot _ _ _ => rw [CutwidthUniform.copyRegG_length]; omega
    | toffoli _ _ _ _ _ => rw [CutwidthUniform.copyRegG_length]; omega
    | h tgt =>
      simp only [List.length_append]
      have h1 := addSubG_length (Btw c) (b.testBit (idxOf (workBagAt c t) tgt))
      have h2 := addSubG_length (Btw c) (a.testBit (idxOf (workBagAt c t) tgt))
      have h3 := addSubG_length (Btw c) (a.testBit (idxOf (workBagAt c t) tgt) != b.testBit (idxOf (workBagAt c t) tgt))
      exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add (h1 _ _ _ _) (h2 _ _ _ _)) (h3 _ _ _ _)) (by omega)

private theorem twTraceCellNG_length_le {n : Nat} (c : QuantumCircuit n) (t a' b' : Nat) (ht : t < Ltw c) :
    (twTraceCellNG c t a' b').length ≤ Dtw c * (20 * Btw c + 2) + 2 * Btw c := by
  unfold twTraceCellNG
  simp only [List.length_append, CutwidthUniform.copyRegG_length]
  have hdW : 2 ^ (workBagAt c t).length ≤ Dtw c :=
    Nat.pow_le_pow_right (by decide) (workBagAt_le_treewidth c ht)
  have h1 : ((List.range (2 ^ (workBagAt c t).length)).flatMap fun a =>
      if projBits (outBagAt c t) (workBagAt c t) a == a' then
        addSubG (Btw c) false (twTraceScr c t + (a' * Dtw c + b') * TSCRtw c + a * Btw c)
          (twGateBase c t + twCellOff c a (replaceBits (outBagAt c t) (workBagAt c t) a b'))
          (twTraceScr c t + (a' * Dtw c + b') * TSCRtw c + (a + 1) * Btw c)
          (twTraceScr c t + (a' * Dtw c + b') * TSCRtw c + (Dtw c + 1) * Btw c + a * Ctw c)
      else
        CutwidthUniform.copyRegG (Btw c)
          (twTraceScr c t + (a' * Dtw c + b') * TSCRtw c + a * Btw c)
          (twTraceScr c t + (a' * Dtw c + b') * TSCRtw c + (a + 1) * Btw c)).length ≤
      (List.range (2 ^ (workBagAt c t).length)).length * (20 * Btw c + 2) :=
    list_flatMap_length_le _ _ _ (fun a _ => by
      by_cases hm : (projBits (outBagAt c t) (workBagAt c t) a == a') = true
      · simp only [hm, ↓reduceIte]
        have := addSubG_length (Btw c) false
        exact Nat.le_trans (this _ _ _ _) (by omega)
      · simp only [hm, Bool.false_eq_true, ↓reduceIte]
        rw [CutwidthUniform.copyRegG_length]; omega)
  simp only [List.length_range] at h1
  have : 2 ^ (workBagAt c t).length * (20 * Btw c + 2) ≤ Dtw c * (20 * Btw c + 2) :=
    Nat.mul_le_mul_right _ hdW
  omega

/-- POLYNOMIAL SIZE THEOREM. Under polynomial ancillas, polynomial gates, and LogTreewidth f,
    compileTreewidth (f n) has polynomial ancillas and polynomial gate count. -/
theorem compileTreewidth_size_poly (f : QuantumFamily)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hLog : LogTreewidth f) :
    PolyBounded (fun n => (compileTreewidth (f n)).ancillas) ∧
    PolyBounded (fun n => (compileTreewidth (f n)).gates.length) := by
  have hD : PolyBounded (fun n => Dtw (f n)) := two_pow_logTreewidth_poly f hLog
  have hL : PolyBounded (fun n => Ltw (f n)) := hGates
  have hH : PolyBounded (fun n => Htw (f n)) :=
    PolyBounded.mono (fun n => by
      have haux : ∀ {m : Nat} (gs : List (QGate m)), hCount gs ≤ gs.length := fun gs => by
        induction gs with
        | nil => simp [hCount]
        | cons g r ih => cases g <;> simp [hCount] <;> omega
      exact haux (f n).gates) hL
  have hB : PolyBounded (fun n => Btw (f n)) :=
    PolyBounded.add hH (PolyBounded.const 4)
  have hC : PolyBounded (fun n => Ctw (f n)) :=
    PolyBounded.add (PolyBounded.mul (PolyBounded.const 4) hB) (PolyBounded.const 1)
  have hM : PolyBounded (fun n => Mtw (f n)) :=
    PolyBounded.add (PolyBounded.mono (fun n => by rw [Nat.pow_one]; omega) (PolyBounded.succ_pow 1)) hAnc
  have hK : PolyBounded (fun n => Ktw (f n)) :=
    PolyBounded.mono (fun n => by
      have h1 : treewidth (f n) ≤ cutwidth (f n) := treewidth_le_cutwidth (f n)
      have h2 : cutwidth (f n) ≤ n + (f n).ancillas := by
        unfold cutwidth
        have hfold : ∀ (l : List Nat) (acc : Nat), acc ≤ n + (f n).ancillas →
            l.foldl (fun a t => max a (workFrontier (f n) t).length) acc ≤ n + (f n).ancillas := by
          intro l; induction l with
          | nil => intro acc ha; exact ha
          | cons t ts ih =>
            intro acc ha
            apply ih
            refine Nat.max_le.mpr ⟨ha, ?_⟩
            have := List.length_filter_le (p := workPred (f n) t) (List.finRange (n + (f n).ancillas))
            simpa [workFrontier] using this
        exact hfold _ 0 (Nat.zero_le _)
      exact Nat.le_trans h1 h2) hM
  have hCELLS : PolyBounded (fun n => CELLStw (f n)) := PolyBounded.mul hD hD
  have hTBYTES : PolyBounded (fun n => TBYTEStw (f n)) := PolyBounded.mul hCELLS hB
  have hMULS : PolyBounded (fun n => MULStw (f n)) :=
    PolyBounded.add
      (PolyBounded.mul (PolyBounded.add (PolyBounded.mul (PolyBounded.const 2) hB) (PolyBounded.const 1)) hB)
      (PolyBounded.mul hB (PolyBounded.add (PolyBounded.mul (PolyBounded.const 4) hB) (PolyBounded.const 1)))
  have hMSCR : PolyBounded (fun n => MSCRtw (f n)) :=
    PolyBounded.add (PolyBounded.mul (PolyBounded.const 2) (PolyBounded.add hK (PolyBounded.const 1)))
      (PolyBounded.mul (PolyBounded.const 2) hMULS)
  have hGSCR : PolyBounded (fun n => GSCRtw (f n)) :=
    PolyBounded.add (PolyBounded.mul (PolyBounded.const 2) hB) (PolyBounded.mul (PolyBounded.const 3) hC)
  have hTSCR : PolyBounded (fun n => TSCRtw (f n)) :=
    PolyBounded.add (PolyBounded.mul (PolyBounded.add hD (PolyBounded.const 1)) hB) (PolyBounded.mul hD hC)
  have hSTEP : PolyBounded (fun n => STEPtw (f n)) :=
    PolyBounded.add
      (PolyBounded.add
        (PolyBounded.add
          (PolyBounded.add
            (PolyBounded.add (PolyBounded.mul hCELLS hMSCR) hTBYTES)
            (PolyBounded.mul hCELLS hGSCR))
          hTBYTES)
        (PolyBounded.mul hCELLS hTSCR))
      hTBYTES
  have hA : PolyBounded (fun n => Atw (f n)) := by
    have hfb : PolyBounded (fun n => twFinalBase (f n)) :=
      PolyBounded.add (PolyBounded.const 2) (PolyBounded.mul hL hSTEP)
    exact PolyBounded.mono (fun n => by
      show Atw (f n) ≤ twFinalBase (f n) + 4 * Btw (f n) + 3 * Ctw (f n) + 1
      unfold Atw OUTtw twDiffCarry twDiffBase twThrBase twT3Carry twT3Base twT2Carry twT2Base; omega)
      (PolyBounded.add
        (PolyBounded.add (PolyBounded.add hfb (PolyBounded.mul (PolyBounded.const 4) hB))
          (PolyBounded.mul (PolyBounded.const 3) hC))
        (PolyBounded.const 1))
  refine ⟨hA, ?_⟩
  have hMulLen : PolyBounded (fun n => Btw (f n) * (21 * Btw (f n) + 1)) :=
    PolyBounded.mul hB (PolyBounded.add (PolyBounded.mul (PolyBounded.const 21) hB) (PolyBounded.const 1))
  have hMC : PolyBounded (fun n => 1 + 5 * Ktw (f n) + 2 * (Btw (f n) * (21 * Btw (f n) + 1)) + 2 * Btw (f n)) :=
    PolyBounded.add
      (PolyBounded.add (PolyBounded.add (PolyBounded.const 1) (PolyBounded.mul (PolyBounded.const 5) hK))
        (PolyBounded.mul (PolyBounded.const 2) hMulLen))
      (PolyBounded.mul (PolyBounded.const 2) hB)
  have h20B2 : PolyBounded (fun n => 20 * Btw (f n) + 2) :=
    PolyBounded.add (PolyBounded.mul (PolyBounded.const 20) hB) (PolyBounded.const 2)
  have hGC : PolyBounded (fun n => 3 * (20 * Btw (f n) + 2)) :=
    PolyBounded.mul (PolyBounded.const 3) h20B2
  have hTC : PolyBounded (fun n => Dtw (f n) * (20 * Btw (f n) + 2) + 2 * Btw (f n)) :=
    PolyBounded.add (PolyBounded.mul hD h20B2) (PolyBounded.mul (PolyBounded.const 2) hB)
  have hStepLen : PolyBounded (fun n =>
      CELLStw (f n) * (1 + 5 * Ktw (f n) + 2 * (Btw (f n) * (21 * Btw (f n) + 1)) + 2 * Btw (f n)) +
      CELLStw (f n) * (3 * (20 * Btw (f n) + 2)) +
      CELLStw (f n) * (Dtw (f n) * (20 * Btw (f n) + 2) + 2 * Btw (f n))) :=
    PolyBounded.add (PolyBounded.add (PolyBounded.mul hCELLS hMC) (PolyBounded.mul hCELLS hGC))
      (PolyBounded.mul hCELLS hTC)
  have hTot : PolyBounded (fun n =>
      1 + Ltw (f n) * (CELLStw (f n) * (1 + 5 * Ktw (f n) + 2 * (Btw (f n) * (21 * Btw (f n) + 1)) + 2 * Btw (f n)) +
        CELLStw (f n) * (3 * (20 * Btw (f n) + 2)) +
        CELLStw (f n) * (Dtw (f n) * (20 * Btw (f n) + 2) + 2 * Btw (f n))) +
      (3 * (20 * Btw (f n) + 2) + 5)) :=
    PolyBounded.add
      (PolyBounded.add (PolyBounded.const 1) (PolyBounded.mul hL hStepLen))
      (PolyBounded.add hGC (PolyBounded.const 5))
  refine PolyBounded.mono (fun n => ?_) hTot
  have hfm : (compileTreewidth (f n)).gates.length ≤ (compileTreewidthNG (f n)).length :=
    List.length_filterMap_le _ _
  refine Nat.le_trans hfm ?_
  unfold compileTreewidthNG
  simp only [List.length_append, notG, List.length_singleton]
  have hSteps : ((List.range (Ltw (f n))).flatMap (twStepNG (f n))).length ≤
      Ltw (f n) * (CELLStw (f n) * (1 + 5 * Ktw (f n) + 2 * (Btw (f n) * (21 * Btw (f n) + 1)) + 2 * Btw (f n)) +
        CELLStw (f n) * (3 * (20 * Btw (f n) + 2)) +
        CELLStw (f n) * (Dtw (f n) * (20 * Btw (f n) + 2) + 2 * Btw (f n))) := by
    have h1 := list_flatMap_length_le (List.range (Ltw (f n))) (twStepNG (f n))
      (CELLStw (f n) * (1 + 5 * Ktw (f n) + 2 * (Btw (f n) * (21 * Btw (f n) + 1)) + 2 * Btw (f n)) +
       CELLStw (f n) * (3 * (20 * Btw (f n) + 2)) +
       CELLStw (f n) * (Dtw (f n) * (20 * Btw (f n) + 2) + 2 * Btw (f n))) (fun t ht => by
        have htlt : t < Ltw (f n) := List.mem_range.mp ht
        unfold twStepNG
        simp only [List.length_append]
        have hWle : 2 ^ (workBagAt (f n) t).length ≤ Dtw (f n) :=
          Nat.pow_le_pow_right (by decide) (workBagAt_le_treewidth (f n) htlt)
        have hOle : 2 ^ (outBagAt (f n) t).length ≤ Dtw (f n) :=
          Nat.pow_le_pow_right (by decide) (outBagAt_le_treewidth (f n) htlt)
        have hm1 : (twMergeStageNG (f n) t).length ≤
            CELLStw (f n) * (1 + 5 * Ktw (f n) + 2 * (Btw (f n) * (21 * Btw (f n) + 1)) + 2 * Btw (f n)) := by
          unfold twMergeStageNG
          have ha := list_flatMap_length_le (List.range (2 ^ (workBagAt (f n) t).length)) _
            (Dtw (f n) * (1 + 5 * Ktw (f n) + 2 * (Btw (f n) * (21 * Btw (f n) + 1)) + 2 * Btw (f n))) (fun a _ => by
              have hb := list_flatMap_length_le (List.range (2 ^ (workBagAt (f n) t).length)) _
                (1 + 5 * Ktw (f n) + 2 * (Btw (f n) * (21 * Btw (f n) + 1)) + 2 * Btw (f n))
                (fun b _ => twMergeCellNG_length_le (f n) t a b htlt)
              simp only [List.length_range] at hb
              exact Nat.le_trans hb (Nat.mul_le_mul_right _ hWle))
          simp only [List.length_range] at ha
          calc _ ≤ 2 ^ (workBagAt (f n) t).length * (Dtw (f n) * _) := ha
            _ ≤ Dtw (f n) * (Dtw (f n) * _) := Nat.mul_le_mul_right _ hWle
            _ = CELLStw (f n) * _ := by unfold CELLStw; rw [Nat.mul_assoc]
        have hg1 : (twGateStageNG (f n) t).length ≤ CELLStw (f n) * (3 * (20 * Btw (f n) + 2)) := by
          unfold twGateStageNG
          have ha := list_flatMap_length_le (List.range (2 ^ (workBagAt (f n) t).length)) _
            (Dtw (f n) * (3 * (20 * Btw (f n) + 2))) (fun a _ => by
              have hb := list_flatMap_length_le (List.range (2 ^ (workBagAt (f n) t).length)) _
                (3 * (20 * Btw (f n) + 2)) (fun b _ => twGateCellNG_length_le (f n) t a b)
              simp only [List.length_range] at hb
              exact Nat.le_trans hb (Nat.mul_le_mul_right _ hWle))
          simp only [List.length_range] at ha
          calc _ ≤ 2 ^ (workBagAt (f n) t).length * (Dtw (f n) * _) := ha
            _ ≤ Dtw (f n) * (Dtw (f n) * _) := Nat.mul_le_mul_right _ hWle
            _ = CELLStw (f n) * _ := by unfold CELLStw; rw [Nat.mul_assoc]
        have ht1 : (twTraceStageNG (f n) t).length ≤
            CELLStw (f n) * (Dtw (f n) * (20 * Btw (f n) + 2) + 2 * Btw (f n)) := by
          unfold twTraceStageNG
          have ha := list_flatMap_length_le (List.range (2 ^ (outBagAt (f n) t).length)) _
            (Dtw (f n) * (Dtw (f n) * (20 * Btw (f n) + 2) + 2 * Btw (f n))) (fun a' _ => by
              have hb := list_flatMap_length_le (List.range (2 ^ (outBagAt (f n) t).length)) _
                (Dtw (f n) * (20 * Btw (f n) + 2) + 2 * Btw (f n))
                (fun b' _ => twTraceCellNG_length_le (f n) t a' b' htlt)
              simp only [List.length_range] at hb
              exact Nat.le_trans hb (Nat.mul_le_mul_right _ hOle))
          simp only [List.length_range] at ha
          calc _ ≤ 2 ^ (outBagAt (f n) t).length * (Dtw (f n) * _) := ha
            _ ≤ Dtw (f n) * (Dtw (f n) * _) := Nat.mul_le_mul_right _ hOle
            _ = CELLStw (f n) * _ := by unfold CELLStw; rw [Nat.mul_assoc]
        omega)
    simpa [List.length_range] using h1
  have hFin : (twFinalStageNG (f n)).length ≤ 3 * (20 * Btw (f n) + 2) + 5 := by
    unfold twFinalStageNG
    cases ownerAt (f n) (Ltw (f n)) (f n).output with
    | none =>
      dsimp only; split <;> simp [copyG]
    | some t_out =>
      dsimp only
      simp only [List.length_append, notG, copyG, List.length_cons, List.length_nil]
      have h1 := addSubG_length (Btw (f n)) false
      have h2 := addSubG_length (Btw (f n)) true
      have := h1 (twTabBase (f n) t_out + twCellOff (f n) 1 1) (twTabBase (f n) t_out + twCellOff (f n) 1 1) (twT2Base (f n)) (twT2Carry (f n))
      have := h1 (twT2Base (f n)) (twTabBase (f n) t_out + twCellOff (f n) 1 1) (twT3Base (f n)) (twT3Carry (f n))
      have := h2 (twT3Base (f n)) (twThrBase (f n)) (twDiffBase (f n)) (twDiffCarry (f n))
      omega
  omega

/-! ## 3. P-Uniform `BitArrayRM` Emitter for `compileTreewidth` -/

section TreewidthEmitter

open RM

/-! ### 3a. Pure Combinatorial Lemmas for Bit-Array Tables (`arr 0` and `arr 1`) -/

/-- Index into `arr 0`: `s < Ltw c` encodes `ownerAt c t w = some s`; `s = Ltw c` encodes `w ∈ workBagAt c t`. -/
def twOwnerIdx {n : Nat} (c : QuantumCircuit n) (t w s : Nat) : Nat :=
  (t * Mtw c + w) * (Ltw c + 1) + s

/-- `arr 0` encodes `ownerAt c t w` for all `t ≤ T` and `workBagAt c t` for all `t < T`,
    and is `false` for all unwritten future slots. -/
def OwnerArr {n : Nat} (c : QuantumCircuit n) (T : Nat) (A : Arrs) : Prop :=
  (∀ t ≤ T, ∀ w : Fin (n + c.ancillas), ∀ s < Ltw c,
    A 0 (twOwnerIdx c t w.val s) = decide (ownerAt c t w = some s)) ∧
  (∀ t < T, ∀ w : Fin (n + c.ancillas),
    A 0 (twOwnerIdx c t w.val (Ltw c)) = decide (w ∈ workBagAt c t)) ∧
  (∀ t, T < t → ∀ w < Mtw c, ∀ s < Ltw c, A 0 (twOwnerIdx c t w s) = false) ∧
  (∀ t, T ≤ t → ∀ w < Mtw c, A 0 (twOwnerIdx c t w (Ltw c)) = false)

theorem twOwnerIdx_inj {n : Nat} (c : QuantumCircuit n)
    {t1 t2 w1 w2 s1 s2 : Nat}
    (hw1 : w1 < Mtw c) (hw2 : w2 < Mtw c) (hs1 : s1 ≤ Ltw c) (hs2 : s2 ≤ Ltw c)
    (h : twOwnerIdx c t1 w1 s1 = twOwnerIdx c t2 w2 s2) :
    t1 = t2 ∧ w1 = w2 ∧ s1 = s2 := by
  unfold twOwnerIdx at h
  have hL : 0 < Ltw c + 1 := Nat.succ_pos _
  have hM : 0 < Mtw c := by omega
  have hs1' : s1 < Ltw c + 1 := by omega
  have hs2' : s2 < Ltw c + 1 := by omega
  have hs : s1 = s2 := by
    have h1 := congrArg (· % (Ltw c + 1)) h
    simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hs1', Nat.mod_eq_of_lt hs2'] at h1
    exact h1
  have hq : t1 * Mtw c + w1 = t2 * Mtw c + w2 := by
    rw [hs] at h; exact Nat.eq_of_mul_eq_mul_right hL (by omega)
  have hw : w1 = w2 := by
    have h1 := congrArg (· % Mtw c) hq
    simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hw1, Nat.mod_eq_of_lt hw2] at h1
    exact h1
  have ht : t1 = t2 := by
    rw [hw] at hq; exact Nat.eq_of_mul_eq_mul_right hM (by omega)
  exact ⟨ht, hw, hs⟩

/-- A wire `w` belongs to `outBagAt c s` iff `ownerAt c (s + 1) w = some s`. -/
theorem mem_outBagAt_iff_ownerAt {n : Nat} (c : QuantumCircuit n) {s : Nat} (hs : s < Ltw c)
    (w : Fin (n + c.ancillas)) :
    w ∈ outBagAt c s ↔ ownerAt c (s + 1) w = some s := by
  have hget : c.gates[s]? = some c.gates[s] := List.getElem?_eq_getElem hs
  have hown_s : ownerAt c (s + 1) w = stepOwner c s (ownerAt c s) c.gates[s] w := by
    simp only [ownerAt, hget]
  rw [hown_s]
  unfold outBagAt
  rw [hget]
  unfold stepOutBag stepOutPred stepOwner
  simp only [List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true]
  by_cases hw : stepWorkPred (ownerAt c s) c.gates[s] w = true
  · simp only [hw, ↓reduceIte, true_and]
    by_cases hfut : (decide (w = c.output) || gatesTouch w (c.gates.drop (s + 1))) = true
    · simp [hfut]
    · simp [hfut]
  · simp only [hw, Bool.false_eq_true, ↓reduceIte, false_and, false_iff]
    intro hown
    have hlt := ownerAt_lt c s w s hown
    omega

/-- Gate `t` is a Hadamard gate. -/
def isHGateAt {n : Nat} (c : QuantumCircuit n) (t : Nat) : Bool :=
  match c.gates[t]? with
  | some (.h _) => true
  | _ => false

/-- Subtree membership in component `t`'s contraction tree. -/
def inSubtree {n : Nat} (c : QuantumCircuit n) (t s : Nat) : Bool :=
  decide (s = t) || ((parentsAt c t).attach.any fun ⟨p, hp⟩ =>
    have : p < t := parentsAt_lt c t p hp
    inSubtree c p s)
termination_by t

theorem inSubtree_le {n : Nat} (c : QuantumCircuit n) :
    ∀ t s, inSubtree c t s = true → s ≤ t := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro s hs
    unfold inSubtree at hs
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_attach, true_and,
      Subtype.exists] at hs
    rcases hs with rfl | ⟨p, hp, hsub⟩
    · exact Nat.le_refl _
    · have hpt : p < t := parentsAt_lt c t p hp
      exact Nat.le_trans (ih p hpt s hsub) (Nat.le_of_lt hpt)

theorem inSubtree_self {n : Nat} (c : QuantumCircuit n) (t : Nat) :
    inSubtree c t t = true := by
  unfold inSubtree; simp

/-- Once component `s` is merged at step `u`, no wire is owned by `s` at any step `t > u`. -/
private theorem ownerAt_ne_of_merged {n : Nat} (c : QuantumCircuit n) {u s : Nat}
    (hs : s ∈ parentsAt c u) :
    ∀ t, u < t → ∀ w, ownerAt c t w ≠ some s := by
  intro t ht
  induction t with
  | zero => omega
  | succ k ih =>
    intro w
    by_cases hku : k = u
    · subst hku
      exact ownerAt_not_eq_of_mem_parents c k s hs w
    · have huk : u < k := by omega
      cases hgk : c.gates[k]? with
      | none =>
        have : ownerAt c (k + 1) w = ownerAt c k w := by simp only [ownerAt, hgk]
        rw [this]; exact ih huk w
      | some g =>
        have : ownerAt c (k + 1) w = stepOwner c k (ownerAt c k) g w := by simp only [ownerAt, hgk]
        rw [this]; unfold stepOwner
        split
        · split
          · intro h; injection h with h; have := parentsAt_lt c u s hs; omega
          · intro h; cases h
        · exact ih huk w

/-- A component `s` cannot appear in `parentsAt c u1` and `parentsAt c u2` for `u1 ≠ u2`. -/
private theorem parentsAt_unique_child {n : Nat} (c : QuantumCircuit n) {s u1 u2 : Nat}
    (h1 : s ∈ parentsAt c u1) (h2 : s ∈ parentsAt c u2) : u1 = u2 := by
  by_contra hne
  have hlt_or : u1 < u2 ∨ u2 < u1 := by omega
  rcases hlt_or with hlt | hlt
  · unfold parentsAt at h2
    cases hg : c.gates[u2]? with
    | none => rw [hg] at h2; cases h2
    | some g =>
      rw [hg] at h2
      have hex : ∃ w ∈ gateWires g, ownerAt c u2 w = some s := by
        unfold stepParents at h2
        have hfold : ∀ (ws : List (Fin (n + c.ancillas))) (acc : List Nat),
            s ∈ ws.foldl (fun a w => addParent a (ownerAt c u2 w)) acc →
            s ∈ acc ∨ ∃ w ∈ ws, ownerAt c u2 w = some s := by
          intro ws; induction ws with
          | nil => intro acc h; exact Or.inl h
          | cons w r ih =>
            intro acc h
            rcases ih _ h with hacc | ⟨w', hw', ho⟩
            · dsimp only at hacc; unfold addParent at hacc
              cases ho : ownerAt c u2 w with
              | none => rw [ho] at hacc; exact Or.inl hacc
              | some p =>
                rw [ho] at hacc
                by_cases hm : p ∈ acc
                · simp [hm] at hacc; exact Or.inl hacc
                · simp [hm] at hacc
                  rcases hacc with hacc | rfl
                  · exact Or.inl hacc
                  · exact Or.inr ⟨w, List.mem_cons_self .., ho⟩
            · exact Or.inr ⟨w', List.mem_cons_of_mem _ hw', ho⟩
        rcases hfold (gateWires g) [] h2 with hnil | h
        · cases hnil
        · exact h
      obtain ⟨w, _, ho⟩ := hex
      exact ownerAt_ne_of_merged c h1 u2 hlt w ho
  · unfold parentsAt at h1
    cases hg : c.gates[u1]? with
    | none => rw [hg] at h1; cases h1
    | some g =>
      rw [hg] at h1
      have hex : ∃ w ∈ gateWires g, ownerAt c u1 w = some s := by
        unfold stepParents at h1
        have hfold : ∀ (ws : List (Fin (n + c.ancillas))) (acc : List Nat),
            s ∈ ws.foldl (fun a w => addParent a (ownerAt c u1 w)) acc →
            s ∈ acc ∨ ∃ w ∈ ws, ownerAt c u1 w = some s := by
          intro ws; induction ws with
          | nil => intro acc h; exact Or.inl h
          | cons w r ih =>
            intro acc h
            rcases ih _ h with hacc | ⟨w', hw', ho⟩
            · dsimp only at hacc; unfold addParent at hacc
              cases ho : ownerAt c u1 w with
              | none => rw [ho] at hacc; exact Or.inl hacc
              | some p =>
                rw [ho] at hacc
                by_cases hm : p ∈ acc
                · simp [hm] at hacc; exact Or.inl hacc
                · simp [hm] at hacc
                  rcases hacc with hacc | rfl
                  · exact Or.inl hacc
                  · exact Or.inr ⟨w, List.mem_cons_self .., ho⟩
            · exact Or.inr ⟨w', List.mem_cons_of_mem _ hw', ho⟩
        rcases hfold (gateWires g) [] h1 with hnil | h
        · cases hnil
        · exact h
      obtain ⟨w, _, ho⟩ := hex
      exact ownerAt_ne_of_merged c h2 u1 hlt w ho

/-- Distinct subtrees of `t`'s parents are pairwise disjoint. -/
private theorem inSubtree_disjoint {n : Nat} (c : QuantumCircuit n) :
    ∀ t p1 p2, p1 < p2 → p2 ≤ t → inSubtree c t p1 = true → inSubtree c t p2 = true →
    (∀ s, inSubtree c p1 s = true → inSubtree c p2 s = true → False) ∨ inSubtree c p2 p1 = true := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro p1 p2 h12 h2t hsub1 hsub2
    by_cases hp21 : inSubtree c p2 p1 = true
    · exact Or.inr hp21
    · left
      intro s hs1 hs2
      -- Find minimal ancestor difference: induct on s upward is messy; instead induct on p2!
      have hstep : ∀ q2, ∀ q1, q1 < q2 → inSubtree c q2 q1 = false →
          ∀ u, inSubtree c q1 u = true → inSubtree c q2 u = true → False := by
        intro q2
        induction q2 using Nat.strongRecOn with
        | ind q2 ih2 =>
          intro q1 hq12 hnot u hu1 hu2
          unfold inSubtree at hu2
          simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_attach, true_and,
            Subtype.exists] at hu2
          rcases hu2 with rfl | ⟨r2, hr2, hur2⟩
          · have := inSubtree_le c q1 u hu1; omega
          · have hr2lt : r2 < q2 := parentsAt_lt c q2 r2 hr2
            by_cases hq1r2 : q1 = r2
            · subst hq1r2
              have : inSubtree c q2 q1 = true := by
                unfold inSubtree
                simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_attach, true_and,
                  Subtype.exists]
                exact Or.inr ⟨q1, hr2, inSubtree_self c q1⟩
              rw [this] at hnot; cases hnot
            · by_cases hlt : q1 < r2
              · have hnot' : inSubtree c r2 q1 = false := by
                  cases h' : inSubtree c r2 q1 with
                  | false => rfl
                  | true =>
                    have : inSubtree c q2 q1 = true := by
                      unfold inSubtree
                      simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_attach, true_and,
                        Subtype.exists]
                      exact Or.inr ⟨r2, hr2, h'⟩
                    rw [this] at hnot; cases hnot
                exact ih2 r2 hr2lt q1 hlt hnot' u hu1 hur2
              · have hlt2 : r2 < q1 := by omega
                by_cases hr2q1 : inSubtree c q1 r2 = true
                · -- r2 is in subtree of q1, and r2 ∈ parentsAt c q2 with q1 < q2: impossible since r2's unique child is q2!
                  have hchild : ∀ a b, b < a → inSubtree c a b = true →
                      ∃ v, b < v ∧ v ≤ a ∧ b ∈ parentsAt c v := by
                    intro a
                    induction a using Nat.strongRecOn with
                    | ind a iha =>
                      intro b hba hab
                      unfold inSubtree at hab
                      simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_attach, true_and,
                        Subtype.exists] at hab
                      rcases hab with rfl | ⟨p, hp, hpb⟩
                      · omega
                      · by_cases hbp : b = p
                        · subst hbp; exact ⟨a, parentsAt_lt c a b hp, Nat.le_refl _, hp⟩
                        · have hltp : b < p := by have := inSubtree_le c p b hpb; omega
                          obtain ⟨v, hbv, hvp, hmem⟩ := iha p (parentsAt_lt c a p hp) b hltp hpb
                          exact ⟨v, hbv, Nat.le_trans hvp (Nat.le_of_lt (parentsAt_lt c a p hp)), hmem⟩
                  obtain ⟨v, _, hvq1, hmem⟩ := hchild q1 r2 hlt2 hr2q1
                  have heq := parentsAt_unique_child c hmem hr2
                  omega
                · have hr2f : inSubtree c q1 r2 = false := by cases h' : inSubtree c q1 r2 <;> simp_all
                  exact ih2 q1 hq12 r2 hlt2 hr2f u hur2 hu1
      have hp21f : inSubtree c p2 p1 = false := by cases h' : inSubtree c p2 p1 <;> simp_all
      exact hstep p2 p1 h12 hp21f s hs1 hs2

/-- Exact formula: `compHAt c t` equals the count of Hadamard gates in `inSubtree c t`. -/
theorem compHAt_eq_inSubtree_count {n : Nat} (c : QuantumCircuit n) :
    ∀ t < Ltw c,
      compHAt c t = ((List.range (t + 1)).filter fun s => inSubtree c t s && isHGateAt c s).length := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro ht
    rw [compHAt_eq c ht]
    have hself : isHGateAt c t = match c.gates[t] with | .h _ => true | _ => false := by
      unfold isHGateAt; rw [List.getElem?_eq_getElem ht]
      cases c.gates[t] <;> rfl
    rw [List.range_succ, List.filter_append, List.length_append]
    have hlast : ([t].filter fun s => inSubtree c t s && isHGateAt c s).length =
        match c.gates[t] with | .h _ => 1 | _ => 0 := by
      simp only [List.filter_cons, List.filter_nil, inSubtree_self, Bool.true_and, hself]
      cases c.gates[t] <;> simp
    rw [hlast]
    congr 1
    -- Show ((parentsAt c t).map (compHAt c)).sum = ((List.range t).filter ...).length
    have hdisj : ∀ p1 ∈ parentsAt c t, ∀ p2 ∈ parentsAt c t, p1 ≠ p2 →
        ∀ s, ¬(inSubtree c p1 s = true ∧ inSubtree c p2 s = true) := by
      intro p1 hp1 p2 hp2 hne s ⟨hs1, hs2⟩
      have h1lt : p1 < t := parentsAt_lt c t p1 hp1
      have h2lt : p2 < t := parentsAt_lt c t p2 hp2
      have hsub1 : inSubtree c t p1 = true := by
        unfold inSubtree
        simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
        exact Or.inr ⟨p1, hp1, inSubtree_self c p1⟩
      have hsub2 : inSubtree c t p2 = true := by
        unfold inSubtree
        simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
        exact Or.inr ⟨p2, hp2, inSubtree_self c p2⟩
      have hnot_anc : ∀ a b, a ∈ parentsAt c t → b ∈ parentsAt c t → a < b → inSubtree c b a = false := by
        intro a b ha hb hab
        cases h' : inSubtree c b a with
        | false => rfl
        | true =>
          have hchild : ∀ q r, r < q → inSubtree c q r = true → ∃ v, r < v ∧ v ≤ q ∧ r ∈ parentsAt c v := by
            intro q; induction q using Nat.strongRecOn with
            | ind q ihq =>
              intro r hrq hqr
              unfold inSubtree at hqr
              simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at hqr
              rcases hqr with rfl | ⟨p, hp, hpr⟩
              · omega
              · by_cases hrp : r = p
                · subst hrp; exact ⟨q, parentsAt_lt c q r hp, Nat.le_refl _, hp⟩
                · have : r < p := by have := inSubtree_le c p r hpr; omega
                  obtain ⟨v, hrv, hvp, hm⟩ := ihq p (parentsAt_lt c q p hp) r this hpr
                  exact ⟨v, hrv, Nat.le_trans hvp (Nat.le_of_lt (parentsAt_lt c q p hp)), hm⟩
          obtain ⟨v, _, hvb, hm⟩ := hchild b a hab h'
          have heq := parentsAt_unique_child c hm ha
          have := parentsAt_lt c t b hb
          omega
      rcases (show p1 < p2 ∨ p2 < p1 by omega) with h12 | h21
      · rcases inSubtree_disjoint c t p1 p2 h12 (Nat.le_of_lt h2lt) hsub1 hsub2 with h | h
        · exact h s hs1 hs2
        · rw [hnot_anc p1 p2 hp1 hp2 h12] at h; cases h
      · rcases inSubtree_disjoint c t p2 p1 h21 (Nat.le_of_lt h1lt) hsub2 hsub1 with h | h
        · exact h s hs2 hs1
        · rw [hnot_anc p2 p1 hp2 hp1 h21] at h; cases h
    have hsum_filter : ∀ (ps : List Nat), ps.Nodup → (∀ p ∈ ps, p < t) →
        (∀ p1 ∈ ps, ∀ p2 ∈ ps, p1 ≠ p2 → ∀ s, ¬(inSubtree c p1 s = true ∧ inSubtree c p2 s = true)) →
        (ps.map (fun p => ((List.range t).filter fun s => inSubtree c p s && isHGateAt c s).length)).sum =
        ((List.range t).filter fun s => ps.any (fun p => inSubtree c p s) && isHGateAt c s).length := by
      intro ps; induction ps with
      | nil => intro _ _ _; simp only [List.map_nil, List.sum_nil, List.any_nil, Bool.false_and]; rw [List.filter_eq_nil_iff.mpr (by simp)]; rfl
      | cons p r ih =>
        intro hnd hlt hdj
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.sum_cons]
        rw [ih hnd.2 (fun q hq => hlt q (List.mem_cons_of_mem _ hq))
          (fun p1 h1 p2 h2 hne => hdj p1 (List.mem_cons_of_mem _ h1) p2 (List.mem_cons_of_mem _ h2) hne)]
        have hpart : ∀ (l : List Nat) (f1 f2 : Nat → Bool),
            (∀ x ∈ l, ¬(f1 x = true ∧ f2 x = true)) →
            (l.filter f1).length + (l.filter f2).length = (l.filter fun x => f1 x || f2 x).length := by
          intro l f1 f2 hd; induction l with
          | nil => simp
          | cons x xs ihl =>
            simp only [List.filter_cons]
            have hdx := hd x (List.mem_cons_self ..)
            have hrest := ihl (fun y hy => hd y (List.mem_cons_of_mem _ hy))
            cases hf1 : f1 x <;> cases hf2 : f2 x <;> simp [hf1, hf2] at hdx ⊢
            · exact hrest
            · omega
            · omega
        rw [hpart (List.range t) _ _ (fun s _ ⟨h1, h2⟩ => by
          simp only [Bool.and_eq_true, List.any_eq_true] at h1 h2
          obtain ⟨q, hq, hqs⟩ := h2.1
          exact hdj p (List.mem_cons_self ..) q (List.mem_cons_of_mem _ hq) (fun he => hnd.1 (he ▸ hq)) s ⟨h1.1, hqs⟩)]
        congr 1; apply List.filter_congr
        intro s _
        simp only [List.any_cons]
        cases inSubtree c p s <;> cases r.any (fun q => inSubtree c q s) <;> cases isHGateAt c s <;> rfl
    have hmap_eq : (parentsAt c t).map (compHAt c) =
        (parentsAt c t).map (fun p => ((List.range t).filter fun s => inSubtree c p s && isHGateAt c s).length) := by
      apply List.map_congr_left
      intro p hp
      have hpt : p < t := parentsAt_lt c t p hp
      rw [ih p hpt (Nat.lt_trans hpt ht)]
      have hsplit : List.range t = List.range (p + 1) ++ (List.range (t - (p + 1))).map (· + (p + 1)) := by
        have h1 : t = (p + 1) + (t - (p + 1)) := by omega
        calc List.range t = List.range ((p + 1) + (t - (p + 1))) := by rw [← h1]
          _ = List.range (p + 1) ++ (List.range (t - (p + 1))).map (fun k => (p + 1) + k) := List.range_add
          _ = List.range (p + 1) ++ (List.range (t - (p + 1))).map (· + (p + 1)) := by
            congr 1; apply List.map_congr_left; intro k _; exact Nat.add_comm _ _
      rw [hsplit, List.filter_append, List.length_append]
      have hzero : (((List.range (t - (p + 1))).map (· + (p + 1))).filter fun s => inSubtree c p s && isHGateAt c s).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro s hs
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp hs
        intro h
        simp only [Bool.and_eq_true] at h
        have := inSubtree_le c p (k + (p + 1)) h.1
        omega
      omega
    rw [hmap_eq, hsum_filter (parentsAt c t) (parentsAt_nodup c t) (fun p hp => parentsAt_lt c t p hp) hdisj]
    congr 1; apply List.filter_congr
    intro s hs
    have hslt : s < t := List.mem_range.mp hs
    have hsub_eq : (parentsAt c t).any (fun p => inSubtree c p s) = inSubtree c t s := by
      symm; unfold inSubtree
      have hne : decide (s = t) = false := decide_eq_false (by omega)
      rw [hne, Bool.false_or]
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨a, ha, h⟩; exact ⟨a, ha, by unfold inSubtree at h; exact h⟩
      · rintro ⟨a, ha, h⟩; exact ⟨a, ha, by unfold inSubtree; exact h⟩
    rw [hsub_eq]

/-! ### 3b. `ArrStmt` Control-Flow Combinators & Register Layout -/

/-- Convenience output-rewrite for `ArrRuns`. -/
theorem ArrRuns.out {w : List OutSym} {s : ArrStmt NR}
    {ρ ρ' : Regs NR} {p p' : Nat} {A A' : Arrs} {b : Nat} {o o' : List OutSym}
    (h : ArrRuns w s ρ p A ρ' p' A' b o) (heq : o = o') :
    ArrRuns w s ρ p A ρ' p' A' b o' := heq ▸ h

theorem ArrRuns.setBit {w : List OutSym} (arr : Fin 2) (r : Rg)
    (ρ : Regs NR) (p : Nat) (A : Arrs) :
    ArrRuns w (.setBit arr r) ρ p A ρ p (setArr A arr (ρ r)) (2 * ρ r + 3) [] :=
  ⟨2 * ρ r + 3, Nat.le_refl _, .setBit⟩

theorem ArrRuns.ifBitT {w : List OutSym} (arr : Fin 2) (r : Rg)
    (sThen sElse : ArrStmt NR) {ρ ρ' : Regs NR} {p p' : Nat} {A A' : Arrs} {b : Nat} {o : List OutSym}
    (ht : A arr (ρ r) = true)
    (h : ArrRuns w sThen ρ p A ρ' p' A' b o) :
    ArrRuns w (.ifBit arr r sThen sElse) ρ p A ρ' p' A' (2 * ρ r + 3 + b) o := by
  obtain ⟨c, hc, he⟩ := h
  exact ⟨2 * ρ r + 3 + c, by omega, .ifBitT ht he⟩

theorem ArrRuns.ifBitF {w : List OutSym} (arr : Fin 2) (r : Rg)
    (sThen sElse : ArrStmt NR) {ρ ρ' : Regs NR} {p p' : Nat} {A A' : Arrs} {b : Nat} {o : List OutSym}
    (hf : A arr (ρ r) = false)
    (h : ArrRuns w sElse ρ p A ρ' p' A' b o) :
    ArrRuns w (.ifBit arr r sThen sElse) ρ p A ρ' p' A' (2 * ρ r + 4 + b) o := by
  obtain ⟨c, hc, he⟩ := h
  exact ⟨2 * ρ r + 3 + (c + 1), by omega, .ifBitF hf he⟩

/-- `ArrStmt` loop running `body` for `rIdx = 0, 1, ..., eN - 1` with counter `rCnt`. -/
def arrLoopE (rIdx rCnt : Rg) (eN : Ex NR) (body : ArrStmt NR) : ArrStmt NR :=
  .seq (.base (setE rCnt eN))
    (.seq (.whileDec rCnt (.seq body (.base (.inc rIdx))))
      (.base (clear rIdx)))

/-- General `ArrStmt` loop specification allowing `Arrs` and tape position `p` to evolve. -/
theorem arrLoopE_spec {w : List OutSym} (B : Nat) (rIdx rCnt : Rg)
    (hI : rIdx ∉ scratch) (hC : rCnt ∉ scratch) (hne : rIdx ≠ rCnt)
    (eN : Ex NR) (hSm : Good eN) (body : ArrStmt NR)
    (σ : Regs NR) (p0 : Nat) (A0 : Arrs)
    (hc : Clean σ) (hI0 : σ rIdx = 0) (hC0 : σ rCnt = 0)
    (hAll : eN.AllLe σ B) (cBody dBody : Nat) (hd : eN.dd ≤ dBody + 1)
    (P : Nat → Nat) (Af : Nat → Arrs) (F : Nat → List OutSym)
    (hP0 : P 0 = p0) (hA0 : Af 0 = A0)
    (hStep : ∀ j < eN.eval σ,
      ArrRuns w body (setR (setR σ rIdx j) rCnt (eN.eval σ - j - 1)) (P j) (Af j)
        (setR (setR σ rIdx j) rCnt (eN.eval σ - j - 1)) (P (j + 1)) (Af (j + 1))
        (cb B cBody dBody) (F j)) :
    ArrRuns w (arrLoopE rIdx rCnt eN body) σ p0 A0 σ (P (eN.eval σ)) (Af (eN.eval σ))
      (cb B (cBody + eN.cc + 40) (dBody + 1)) ((List.range (eN.eval σ)).flatMap F) := by
  let N := eN.eval σ
  have hNB : N ≤ B := Ex.eval_le eN hAll
  have hSet := ArrRuns.of_base A0 (setE_spec (w := w) B rCnt hC eN hSm σ p0 hc hAll (by omega))
  have hLoop : ∀ k ≤ N,
      ArrRuns w (.whileDec rCnt (.seq body (.base (.inc rIdx))))
        (setR (setR σ rIdx (N - k)) rCnt k) (P (N - k)) (Af (N - k))
        (setR (setR σ rIdx N) rCnt 0) (P N) (Af N)
        (k * (cb B cBody dBody + 6) + 2)
        (((List.range k).map (· + (N - k))).flatMap F) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Nat.sub_zero, Nat.zero_mul, Nat.zero_add, List.range_zero, List.map_nil, List.flatMap_nil]
      exact ⟨2, Nat.le_refl _, .whileDecZ (by simp [setR_same])⟩
    | succ k ih =>
      intro hk
      let j := N - (k + 1)
      have hjlt : j < N := by omega
      have hj1 : j + 1 = N - k := by omega
      have hsub : N - j - 1 = k := by omega
      have hBdy := hStep j hjlt
      rw [hsub] at hBdy
      obtain ⟨cb1, hcb1, heb1⟩ := hBdy
      have hInc : ArrRuns w (.base (.inc rIdx))
          (setR (setR σ rIdx j) rCnt k) (P (j + 1)) (Af (j + 1))
          (setR (setR σ rIdx (j + 1)) rCnt k) (P (j + 1)) (Af (j + 1)) 1 [] := by
        have heq1 : setR (setR (setR σ rIdx j) rCnt k) rIdx (setR (setR σ rIdx j) rCnt k rIdx + 1) =
            setR (setR σ rIdx (j + 1)) rCnt k := by
          funext r
          by_cases hr1 : r = rCnt
          · subst hr1; simp [setR_same, setR_other _ _ hne.symm]
          · by_cases hr2 : r = rIdx
            · subst hr2; simp [setR_same, setR_other _ _ hne]
            · simp [setR_other _ _ hr1, setR_other _ _ hr2]
        have h1 := Runs.inc (w := w) rIdx (setR (setR σ rIdx j) rCnt k) (P (j + 1))
        rw [heq1] at h1
        exact ArrRuns.of_base (Af (j + 1)) h1
      obtain ⟨c1, hc1, he1⟩ := hInc
      have hRest := ih (by omega)
      rw [← hj1] at hRest
      obtain ⟨cr, hcr, her⟩ := hRest
      have hDec : setR (setR (setR σ rIdx j) rCnt (k + 1)) rCnt k = setR (setR σ rIdx j) rCnt k := by
        rw [setR_setR]
      refine ⟨2 + (cb1 + c1) + 1 + cr, ?_, ?_⟩
      · have : (k + 1) * (cb B cBody dBody + 6) + 2 = (cb B cBody dBody + 6) + (k * (cb B cBody dBody + 6) + 2) := by
          rw [Nat.succ_mul]; omega
        omega
      · have hCntEq : setR (setR σ rIdx j) rCnt (k + 1) rCnt = k + 1 := setR_same _ _ _
        have hEx := ArrExec.whileDecS (r := rCnt) (v := k) hCntEq
          (by rw [hDec]; exact ArrExec.seq heb1 he1) her
        have hout : ((List.range (k + 1)).map (· + j)).flatMap F = F j ++ [] ++ ((List.range k).map (· + (j + 1))).flatMap F := by
          rw [List.append_nil, List.range_succ_eq_map, List.map_cons, List.flatMap_cons, Nat.zero_add]
          congr 1; rw [List.map_map]
          congr 1
          apply List.map_congr_left
          intro x _; dsimp only [Function.comp_def]; omega
        rw [hout]
        exact hEx
  have hL := hLoop N (Nat.le_refl N)
  simp only [Nat.sub_self, hP0, hA0] at hL
  have hEq0 : setR (setR σ rIdx 0) rCnt N = setR σ rCnt N := by
    rw [setR_of_eq σ rIdx 0 hI0]
  rw [hEq0] at hL
  have hClr : ArrRuns w (.base (clear rIdx)) (setR (setR σ rIdx N) rCnt 0) (P N) (Af N)
      σ (P N) (Af N) (6 * N + 2) [] := by
    have h1 := clear_spec (w := w) rIdx (setR (setR σ rIdx N) rCnt 0) (P N)
    have hval : setR (setR σ rIdx N) rCnt 0 rIdx = N := by simp [setR_other _ _ hne, setR_same]
    have hst : setR (setR (setR σ rIdx N) rCnt 0) rIdx 0 = σ := by
      funext r
      by_cases hr1 : r = rIdx
      · subst hr1; simp [setR_same, hI0]
      · by_cases hr2 : r = rCnt
        · subst hr2; simp [setR_other _ _ hr1, setR_same, hC0]
        · simp [setR_other _ _ hr1, setR_other _ _ hr2]
    rw [hval, hst] at h1
    exact ArrRuns.of_base (Af N) h1
  have hAllRun := hSet.seq (hL.seq hClr)
  refine ArrRuns.out (hAllRun.mono ?_) ?_
  · have h1 : N * (cb B cBody dBody + 6) ≤ B * cb B (cBody + 6) dBody := by
      have : cb B cBody dBody + 6 ≤ cb B (cBody + 6) dBody := by
        unfold cb; rw [Nat.add_mul]; have := one_le_pw B dBody; omega
      exact Nat.mul_le_mul hNB this
    have h2 : B * cb B (cBody + 6) dBody ≤ cb B (cBody + 6) (dBody + 1) := by
      unfold cb; rw [Nat.pow_succ]
      have : B * ((cBody + 6) * (B + 1) ^ dBody) = (cBody + 6) * ((B + 1) ^ dBody * B) := by
        rw [Nat.mul_comm B, Nat.mul_assoc, Nat.mul_comm ((B + 1) ^ dBody) B]
      rw [this]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    have h3 : cb B (eN.cc + 20) (max eN.dd 1) ≤ cb B (eN.cc + 20) (dBody + 1) := cb_d (by omega)
    have h4 : 6 * N + 2 ≤ cb B 8 (dBody + 1) :=
      Nat.le_trans (cb_lin 6 2 hNB) (cb_d (by omega))
    have h5 : 2 ≤ cb B 2 (dBody + 1) := le_cb B 2 (dBody + 1)
    have h6 : cb B (eN.cc + 20) (dBody + 1) + (cb B (cBody + 6) (dBody + 1) + cb B 2 (dBody + 1) + cb B 8 (dBody + 1)) ≤
        cb B (cBody + eN.cc + 40) (dBody + 1) := by
      unfold cb
      have hpw := one_le_pw B (dBody + 1)
      have hsum : (eN.cc + 20) * (B + 1) ^ (dBody + 1) + ((cBody + 6) * (B + 1) ^ (dBody + 1) +
          2 * (B + 1) ^ (dBody + 1) + 8 * (B + 1) ^ (dBody + 1)) =
          (eN.cc + cBody + 36) * (B + 1) ^ (dBody + 1) := by
        simp only [Nat.add_mul]; omega
      rw [hsum]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  · simp only [List.nil_append, List.append_nil]
    have : (List.range N).map (· + 0) = List.range N := by simp
    rw [this]

/-- Simpler `arrLoopE` spec when `body` leaves `p` and `A` unchanged. -/
theorem arrLoopConstE_spec {w : List OutSym} (B : Nat) (rIdx rCnt : Rg)
    (hI : rIdx ∉ scratch) (hC : rCnt ∉ scratch) (hne : rIdx ≠ rCnt)
    (eN : Ex NR) (hSm : Good eN) (body : ArrStmt NR)
    (σ : Regs NR) (p : Nat) (A : Arrs)
    (hc : Clean σ) (hI0 : σ rIdx = 0) (hC0 : σ rCnt = 0)
    (hAll : eN.AllLe σ B) (cBody dBody : Nat) (hd : eN.dd ≤ dBody + 1)
    (F : Nat → List OutSym)
    (hStep : ∀ j < eN.eval σ,
      ArrRuns w body (setR (setR σ rIdx j) rCnt (eN.eval σ - j - 1)) p A
        (setR (setR σ rIdx j) rCnt (eN.eval σ - j - 1)) p A
        (cb B cBody dBody) (F j)) :
    ArrRuns w (arrLoopE rIdx rCnt eN body) σ p A σ p A
      (cb B (cBody + eN.cc + 40) (dBody + 1)) ((List.range (eN.eval σ)).flatMap F) :=
  arrLoopE_spec B rIdx rCnt hI hC hne eN hSm body σ p A hc hI0 hC0 hAll cBody dBody hd
    (fun _ => p) (fun _ => A) F rfl rfl hStep

/-- Register layout for `TreewidthEmitter` (0..19 match `CutwidthUniform` globals; 20..39 = `scratch`). -/
abbrev twT   : Rg := 40
abbrev twTC  : Rg := 41
abbrev twNP  : Rg := 42
abbrev twP0  : Rg := 43
abbrev twP1  : Rg := 44
abbrev twP2  : Rg := 45
abbrev twDW  : Rg := 46
abbrev twDO  : Rg := 47
abbrev twA   : Rg := 48
abbrev twAC  : Rg := 49
abbrev twB   : Rg := 50
abbrev twBC  : Rg := 51
abbrev twJ   : Rg := 52
abbrev twJC  : Rg := 53
abbrev twX1  : Rg := 54

/-- Global register state after `twSetup` (all registers 40..63 and `scratch` are 0). -/
def TWG {n : Nat} (c : QuantumCircuit n) : Regs NR :=
  setR (setR (setR (setR (setR (setR (setR (setR (setR (setR
  (setR (setR (setR (setR (setR (setR (setR (setR (setR (init0 n)
    rANC c.ancillas) rOQ c.output.val) rH (Htw c)) rM (Mtw c))
    cwL (Ltw c)) cwB (Btw c)) cwC (Ctw c)) cwK (Ktw c))
    cwD (Dtw c)) cwCELLS (CELLStw c)) cwTBYTES (TBYTEStw c))
    cwSTRIDE (STEPtw c)) cwA (Atw c)) rW (Wtw c)) cwOUT (OUTtw c))
    cwISCR (MSCRtw c)) cwGSCR (GSCRtw c)) cwTSCR (TSCRtw c)) cwFB (twFinalBase c)

theorem TWG_clean {n : Nat} (c : QuantumCircuit n) : Clean (TWG c) := by
  intro s hs
  have h19 : 20 ≤ s.val := by
    rcases (show s = 20 ∨ s = 21 ∨ s = 22 ∨ s = 23 ∨ s = 24 ∨ s = 25 ∨ s = 26 ∨ s = 27 ∨ s = 28 ∨ s = 29 ∨
                 s = 30 ∨ s = 31 ∨ s = 32 ∨ s = 33 ∨ s = 34 ∨ s = 35 ∨ s = 36 ∨ s = 37 ∨ s = 38 ∨ s = 39 by
      simpa [scratch] using hs) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hne : ∀ k : Rg, k.val < 20 → s ≠ k := fun k hk h => by rw [h] at h19; omega
  unfold TWG init0
  simp only [setR, hne rANC (by decide), hne rOQ (by decide), hne rH (by decide),
    hne rM (by decide), hne cwL (by decide), hne cwB (by decide), hne cwC (by decide), hne cwK (by decide),
    hne cwD (by decide), hne cwCELLS (by decide), hne cwTBYTES (by decide), hne cwSTRIDE (by decide),
    hne cwA (by decide), hne rW (by decide), hne cwOUT (by decide), hne cwISCR (by decide),
    hne cwGSCR (by decide), hne cwTSCR (by decide), hne cwFB (by decide), ↓reduceIte]
  have : s.val ≠ 0 := by omega
  simp [this]

theorem TWG_hi {n : Nat} (c : QuantumCircuit n) (r : Rg) (hr : 40 ≤ r.val) : TWG c r = 0 := by
  have hne : ∀ k : Rg, k.val < 20 → r ≠ k := fun k hk h => by rw [h] at hr; omega
  unfold TWG init0
  simp only [setR, hne rANC (by decide), hne rOQ (by decide), hne rH (by decide),
    hne rM (by decide), hne cwL (by decide), hne cwB (by decide), hne cwC (by decide), hne cwK (by decide),
    hne cwD (by decide), hne cwCELLS (by decide), hne cwTBYTES (by decide), hne cwSTRIDE (by decide),
    hne cwA (by decide), hne rW (by decide), hne cwOUT (by decide), hne cwISCR (by decide),
    hne cwGSCR (by decide), hne cwTSCR (by decide), hne cwFB (by decide), ↓reduceIte]
  have : r.val ≠ 0 := by omega
  simp [this]

theorem TWG_N {n : Nat} (c : QuantumCircuit n) : TWG c rN = n := by
  unfold TWG init0; simp (disch := decide) only [setR_other]; rfl
theorem TWG_ANC {n : Nat} (c : QuantumCircuit n) : TWG c rANC = c.ancillas := by
  unfold TWG; simp (disch := decide) only [setR_other, setR_same]
theorem TWG_OQ {n : Nat} (c : QuantumCircuit n) : TWG c rOQ = c.output.val := by
  unfold TWG; simp (disch := decide) only [setR_other, setR_same]
theorem TWG_H {n : Nat} (c : QuantumCircuit n) : TWG c rH = Htw c := by
  unfold TWG; simp (disch := decide) only [setR_other, setR_same]
theorem TWG_M {n : Nat} (c : QuantumCircuit n) : TWG c rM = Mtw c := by
  unfold TWG; simp (disch := decide) only [setR_other, setR_same]
theorem TWG_L {n : Nat} (c : QuantumCircuit n) : TWG c cwL = Ltw c := by
  unfold TWG; simp (disch := decide) only [setR_other, setR_same]
theorem TWG_B {n : Nat} (c : QuantumCircuit n) : TWG c cwB = Btw c := by
  unfold TWG; simp (disch := decide) only [setR_other, setR_same]
theorem TWG_C {n : Nat} (c : QuantumCircuit n) : TWG c cwC = Ctw c := by
  unfold TWG; simp (disch := decide) only [setR_other, setR_same]
theorem TWG_K {n : Nat} (c : QuantumCircuit n) : TWG c cwK = Ktw c := by
  unfold TWG; simp (disch := decide) only [setR_other, setR_same]
theorem TWG_D {n : Nat} (c : QuantumCircuit n) : TWG c cwD = Dtw c := by
  unfold TWG; simp (disch := decide) only [setR_other, setR_same]
theorem TWG_CELLS {n : Nat} (c : QuantumCircuit n) : TWG c cwCELLS = CELLStw c := by
  unfold TWG; simp (disch := decide) only [setR_other, setR_same]
theorem TWG_TBYTES {n : Nat} (c : QuantumCircuit n) : TWG c cwTBYTES = TBYTEStw c := by
  unfold TWG; simp (disch := decide) only [setR_other, setR_same]
theorem TWG_STRIDE {n : Nat} (c : QuantumCircuit n) : TWG c cwSTRIDE = STEPtw c := by
  unfold TWG; simp (disch := decide) only [setR_other, setR_same]
theorem TWG_A {n : Nat} (c : QuantumCircuit n) : TWG c cwA = Atw c := by
  unfold TWG; simp (disch := decide) only [setR_other, setR_same]
theorem TWG_W {n : Nat} (c : QuantumCircuit n) : TWG c rW = Wtw c := by
  unfold TWG; simp (disch := decide) only [setR_other, setR_same]
theorem TWG_OUT {n : Nat} (c : QuantumCircuit n) : TWG c cwOUT = OUTtw c := by
  unfold TWG; simp (disch := decide) only [setR_other, setR_same]
theorem TWG_ISCR {n : Nat} (c : QuantumCircuit n) : TWG c cwISCR = MSCRtw c := by
  unfold TWG; simp (disch := decide) only [setR_other, setR_same]
theorem TWG_GSCR {n : Nat} (c : QuantumCircuit n) : TWG c cwGSCR = GSCRtw c := by
  unfold TWG; simp (disch := decide) only [setR_other, setR_same]
theorem TWG_TSCR {n : Nat} (c : QuantumCircuit n) : TWG c cwTSCR = TSCRtw c := by
  unfold TWG; simp (disch := decide) only [setR_other, setR_same]
theorem TWG_FB {n : Nat} (c : QuantumCircuit n) : TWG c cwFB = twFinalBase c := by
  unfold TWG; simp only [setR_same]

/-! ### 3c. Core Bit-Array & Tape Primitives (`twLookupOwner`, `twReadGate`, `twAddParent`, `twLoadParents`) -/

/-- Canonical encoding of `Option Nat`: `none ↦ 0`, `some s ↦ s + 1`. -/
def ownerEnc : Option Nat → Nat
  | none => 0
  | some s => s + 1

/-- Canonical encoding of a `QGate m` into `(kind, w1, w2, w3)`. -/
def gateEnc {m : Nat} : QGate m → Nat × Nat × Nat × Nat
  | .x tgt => (0, tgt.val, 0, 0)
  | .cnot c1 tgt _ => (1, c1.val, tgt.val, 0)
  | .toffoli c1 c2 tgt _ _ => (2, c1.val, c2.val, tgt.val)
  | .h tgt => (3, tgt.val, 0, 0)

/-- Look up `ownerAt c (ρ rT) (ρ rU)` from `arr 0` into `rOut` (starts at 0),
    using `cwQ2, cwQ3, cwQ4` (start & end at 0). -/
def twLookupOwner (rT rU rOut : Rg) : ArrStmt NR :=
  arrLoopE cwQ2 cwQ3 (.reg rT)
    (.seq (.base (setE cwQ4 (.add (.mul (.add (.mul (.reg rT) (.reg rM)) (.reg rU)) (.add (.reg cwL) (.const 1))) (.reg cwQ2))))
      (.seq (.ifBit 0 cwQ4 (.base (setE rOut (.add (.reg cwQ2) (.const 1)))) (.base .skip))
        (.base (clear cwQ4))))

theorem twLookupOwner_spec_row {n : Nat} (c : QuantumCircuit n) (B T : Nat) (rT rU rOut : Rg)
    (hT : rT ∉ scratch) (hU : rU ∉ scratch) (hO : rOut ∉ scratch)
    (hTQ : rT ≠ cwQ2 ∧ rT ≠ cwQ3 ∧ rT ≠ cwQ4 ∧ rT ≠ rOut)
    (hUQ : rU ≠ cwQ2 ∧ rU ≠ cwQ3 ∧ rU ≠ cwQ4 ∧ rU ≠ rOut)
    (hOQ : rOut ≠ cwQ2 ∧ rOut ≠ cwQ3 ∧ rOut ≠ cwQ4 ∧ rOut ≠ rM ∧ rOut ≠ cwL)
    (σ : Regs NR) (p : Nat) (A : Arrs)
    (hc : Clean σ)
    (hM : σ rM = Mtw c) (hL : σ cwL = Ltw c)
    (hQ2 : σ cwQ2 = 0) (hQ3 : σ cwQ3 = 0) (hQ4 : σ cwQ4 = 0) (hO0 : σ rOut = 0)
    (htT : σ rT ≤ T) (htL : σ rT ≤ Ltw c) (hu : σ rU < Mtw c)
    (hRow : ∀ s < Ltw c, A 0 (twOwnerIdx c (σ rT) (σ rU) s) = decide (ownerAt c (σ rT) ⟨σ rU, hu⟩ = some s))
    (hB : 2 * ((T + 1) * Mtw c * (Ltw c + 1) + Ltw c + Mtw c + 20) ≤ B) :
    ArrRuns (encodeQuantumCircuit c) (twLookupOwner rT rU rOut) σ p A
      (setR σ rOut (ownerEnc (ownerAt c (σ rT) ⟨σ rU, hu⟩))) p A (cb B 2000 3) [] := by
  let w := encodeQuantumCircuit c
  let t := σ rT
  let uFin : Fin (n + c.ancillas) := ⟨σ rU, hu⟩
  let eIdx : Ex NR := .add (.mul (.add (.mul (.reg rT) (.reg rM)) (.reg rU)) (.add (.reg cwL) (.const 1))) (.reg cwQ2)
  have hGoodIdx : Good eIdx := by
    refine ⟨?_, by simp [eIdx, Ex.need]⟩
    intro r hr
    simp only [eIdx, Ex.regs, List.mem_append, List.mem_singleton, List.not_mem_nil] at hr
    rcases hr with (((rfl | rfl) | rfl) | (rfl | h)) | rfl
    · exact hT
    · decide
    · exact hU
    · decide
    · cases h
    · decide
  have hTM_le : (t * Mtw c + σ rU) * (Ltw c + 1) + t ≤ (T + 1) * Mtw c * (Ltw c + 1) := by
    have h1 : t * Mtw c + σ rU + 1 ≤ (T + 1) * Mtw c := by
      have : t * Mtw c + Mtw c ≤ (T + 1) * Mtw c := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
      omega
    have h2 : (t * Mtw c + σ rU + 1) * (Ltw c + 1) ≤ (T + 1) * Mtw c * (Ltw c + 1) :=
      Nat.mul_le_mul_right _ h1
    rw [Nat.add_mul, Nat.one_mul] at h2
    omega
  let valAt (k : Nat) : Nat :=
    match ownerAt c t uFin with
    | none => 0
    | some s => if s < k then s + 1 else 0
  have hVal0 : valAt 0 = 0 := by dsimp only [valAt]; cases ownerAt c t uFin <;> simp
  have hValT : valAt t = ownerEnc (ownerAt c t uFin) := by
    dsimp only [valAt, ownerEnc]
    cases ho : ownerAt c t uFin with
    | none => rfl
    | some s => have hlt := ownerAt_lt c t uFin s ho; simp [hlt]
  have hSet := ArrRuns.of_base A (setE_spec (w := w) B cwQ3 (by decide) (.reg rT)
    ⟨fun r hr => by simp only [Ex.regs, List.mem_singleton] at hr; subst hr; exact hT, by simp [Ex.need]⟩
    σ p hc (by simp [Ex.AllLe]; omega) (by omega))
  have hLoop : ∀ k ≤ t,
      let j := t - k
      ArrRuns w (.whileDec cwQ3
        (.seq (.seq (.base (setE cwQ4 eIdx))
          (.seq (.ifBit 0 cwQ4 (.base (setE rOut (.add (.reg cwQ2) (.const 1)))) (.base .skip))
            (.base (clear cwQ4))))
          (.base (.inc cwQ2))))
        (setR (setR (setR σ rOut (valAt j)) cwQ2 j) cwQ3 k) p A
        (setR (setR (setR σ rOut (valAt t)) cwQ2 t) cwQ3 0) p A
        (k * (cb B 1500 2) + 2) [] := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Nat.sub_zero, Nat.zero_mul, Nat.zero_add]
      exact ⟨2, Nat.le_refl _, .whileDecZ (by simp [setR_same])⟩
    | succ k ih =>
      intro hk
      let j := t - (k + 1)
      have hjlt : j < t := by omega
      have hjL : j < Ltw c := by omega
      have hj1 : j + 1 = t - k := by omega
      let ρ := setR (setR (setR σ rOut (valAt j)) cwQ2 j) cwQ3 k
      have hcρ : Clean ρ := ((hc.setR _ hO _).setR _ (by decide) _).setR _ (by decide) _
      have hρT : ρ rT = t := by simp [ρ, setR_other _ _ hTQ.2.1, setR_other _ _ hTQ.1, setR_other _ _ hTQ.2.2.2, t]
      have hρU : ρ rU = σ rU := by simp [ρ, setR_other _ _ hUQ.2.1, setR_other _ _ hUQ.1, setR_other _ _ hUQ.2.2.2]
      have hρM : ρ rM = Mtw c := by
        simp [ρ, setR_other _ _ (show rM ≠ cwQ3 by decide), setR_other _ _ (show rM ≠ cwQ2 by decide),
          setR_other _ _ hOQ.2.2.2.1.symm, hM]
      have hρL : ρ cwL = Ltw c := by
        simp [ρ, setR_other _ _ (show cwL ≠ cwQ3 by decide), setR_other _ _ (show cwL ≠ cwQ2 by decide),
          setR_other _ _ hOQ.2.2.2.2.symm, hL]
      have hρ2 : ρ cwQ2 = j := by simp (disch := decide) only [ρ, setR_other, setR_same]
      have hρ4 : ρ cwQ4 = 0 := by
        simp [ρ, setR_other _ _ (show cwQ4 ≠ cwQ3 by decide), setR_other _ _ (show cwQ4 ≠ cwQ2 by decide),
          setR_other _ _ hOQ.2.2.1.symm, hQ4]
      have hρO : ρ rOut = valAt j := by
        simp [ρ, setR_other _ _ hOQ.2.1, setR_other _ _ hOQ.1, setR_same]
      have hIdxEval : eIdx.eval ρ = twOwnerIdx c t (σ rU) j := by
        simp [eIdx, Ex.eval, hρT, hρM, hρU, hρL, hρ2, twOwnerIdx]
      have hIdxLe : twOwnerIdx c t (σ rU) j ≤ B := by unfold twOwnerIdx; omega
      have hAllIdx : eIdx.AllLe ρ B := by
        have h1 : t * Mtw c + σ rU ≤ (t * Mtw c + σ rU) * (Ltw c + 1) := by
          calc t * Mtw c + σ rU = (t * Mtw c + σ rU) * 1 := (Nat.mul_one _).symm
            _ ≤ (t * Mtw c + σ rU) * (Ltw c + 1) := Nat.mul_le_mul_left _ (by omega)
        simp only [eIdx, Ex.AllLe, Ex.eval, hρT, hρM, hρU, hρL, hρ2]
        repeat' constructor <;> omega
      have hS1 := ArrRuns.of_base A (setE_spec (w := w) B cwQ4 (by decide) eIdx hGoodIdx ρ p hcρ hAllIdx (by omega))
      rw [hIdxEval] at hS1
      let ρ1 := setR ρ cwQ4 (twOwnerIdx c t (σ rU) j)
      have hcρ1 : Clean ρ1 := hcρ.setR _ (by decide) _
      have hBitEq : A 0 (ρ1 cwQ4) = decide (ownerAt c t uFin = some j) := by
        simp only [ρ1, setR_same]
        exact hRow j hjL
      have hValStep : valAt (j + 1) = if ownerAt c t uFin = some j then j + 1 else valAt j := by
        dsimp only [valAt]
        cases ho : ownerAt c t uFin with
        | none => simp
        | some s =>
          by_cases hsj : s = j
          · subst hsj; simp
          · have : (s < j + 1) ↔ (s < j) := by omega
            simp [hsj, this]
      have hValLe : valAt j ≤ B := by
        dsimp only [valAt]
        cases ho : ownerAt c t uFin with
        | none => simp
        | some s =>
          have hlt := ownerAt_lt c t uFin s ho
          simp only; split <;> omega
      have hS2 : ArrRuns w (.ifBit 0 cwQ4 (.base (setE rOut (.add (.reg cwQ2) (.const 1)))) (.base .skip))
          ρ1 p A (setR ρ1 rOut (valAt (j + 1))) p A (cb B 650 2) [] := by
        by_cases hhit : ownerAt c t uFin = some j
        · have htBit : A 0 (ρ1 cwQ4) = true := by rw [hBitEq, decide_eq_true hhit]
          have hSetO := ArrRuns.of_base A (setE_spec (w := w) B rOut hO (.add (.reg cwQ2) (.const 1)) (by decide)
            ρ1 p hcρ1
            (by simp only [Ex.AllLe, Ex.eval, ρ1, setR_other _ _ (show cwQ2 ≠ cwQ4 by decide), hρ2]; omega)
            (by simp only [ρ1, setR_other _ _ hOQ.2.2.1, hρO]; exact hValLe))
          have hEvalO : (Ex.add (.reg cwQ2) (.const 1)).eval ρ1 = valAt (j + 1) := by
            rw [hValStep, ite_eq_left hhit]
            simp [Ex.eval, ρ1, setR_other _ _ (show cwQ2 ≠ cwQ4 by decide), hρ2]
          rw [hEvalO] at hSetO
          have hBr := ArrRuns.ifBitT 0 cwQ4 _ (.base .skip) htBit hSetO
          refine hBr.mono ?_
          have h1 : 2 * ρ1 cwQ4 + 3 ≤ cb B 5 2 :=
            Nat.le_trans (cb_lin 2 3 (by simp only [ρ1, setR_same]; exact hIdxLe)) (cb_d (d := 1) (d' := 2) (by decide))
          have h2 : cb B ((Ex.add (.reg cwQ2) (.const 1)).cc + 20) (max (Ex.add (.reg cwQ2) (.const 1)).dd 1) ≤ cb B 200 2 :=
            Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
          unfold cb at h1 h2 ⊢; omega
        · have hfBit : A 0 (ρ1 cwQ4) = false := by rw [hBitEq, decide_eq_false hhit]
          have hEqR : setR ρ1 rOut (valAt (j + 1)) = ρ1 := by
            rw [hValStep, ite_eq_right hhit, setR_of_eq]
            simp only [ρ1, setR_other _ _ hOQ.2.2.1, hρO]
          rw [hEqR]
          have hSk : ArrRuns w (.base .skip) ρ1 p A ρ1 p A 1 [] := ArrRuns.of_base A (Runs.skip ρ1 p |>.mono (by omega))
          have hBr := ArrRuns.ifBitF 0 cwQ4 (.base (setE rOut (.add (.reg cwQ2) (.const 1)))) _ hfBit hSk
          refine hBr.mono ?_
          have h1 : 2 * ρ1 cwQ4 + 4 ≤ cb B 6 2 :=
            Nat.le_trans (cb_lin 2 4 (by simp only [ρ1, setR_same]; exact hIdxLe)) (cb_d (d := 1) (d' := 2) (by decide))
          have h2 : 1 ≤ cb B 1 2 := le_cb B 1 2
          unfold cb at h1 h2 ⊢; omega
      let ρ2 := setR ρ1 rOut (valAt (j + 1))
      have hS3 : ArrRuns w (.base (clear cwQ4)) ρ2 p A
          (setR (setR (setR σ rOut (valAt (j + 1))) cwQ2 j) cwQ3 k) p A (6 * twOwnerIdx c t (σ rU) j + 2) [] := by
        have h1 := clear_spec (w := w) cwQ4 ρ2 p
        have hv : ρ2 cwQ4 = twOwnerIdx c t (σ rU) j := by
          simp [ρ2, ρ1, setR_other _ _ hOQ.2.2.1.symm, setR_same]
        have hst : setR ρ2 cwQ4 0 = setR (setR (setR σ rOut (valAt (j + 1))) cwQ2 j) cwQ3 k := by
          funext r
          by_cases hr4 : r = cwQ4
          · subst hr4; simp [setR_same, setR_other _ _ (show cwQ4 ≠ cwQ3 by decide),
              setR_other _ _ (show cwQ4 ≠ cwQ2 by decide), setR_other _ _ hOQ.2.2.1.symm, hQ4]
          · by_cases hrO : r = rOut
            · subst hrO; simp [ρ2, setR_other _ _ hr4, setR_same, setR_other _ _ hOQ.2.1, setR_other _ _ hOQ.1]
            · by_cases hr3 : r = cwQ3
              · subst hr3; simp [ρ2, ρ1, ρ, setR_other _ _ hr4, setR_other _ _ hrO, setR_same]
              · by_cases hr2 : r = cwQ2
                · subst hr2; simp [ρ2, ρ1, ρ, setR_other _ _ hr4, setR_other _ _ hrO, setR_other _ _ hr3, setR_same]
                · simp [ρ2, ρ1, ρ, setR_other _ _ hr4, setR_other _ _ hrO, setR_other _ _ hr3, setR_other _ _ hr2]
        rw [hv, hst] at h1
        exact ArrRuns.of_base A h1
      have hInc : ArrRuns w (.base (.inc cwQ2))
          (setR (setR (setR σ rOut (valAt (j + 1))) cwQ2 j) cwQ3 k) p A
          (setR (setR (setR σ rOut (valAt (j + 1))) cwQ2 (j + 1)) cwQ3 k) p A 1 [] := by
        have h1 := Runs.inc (w := w) cwQ2 (setR (setR (setR σ rOut (valAt (j + 1))) cwQ2 j) cwQ3 k) p
        have hst : setR (setR (setR (setR σ rOut (valAt (j + 1))) cwQ2 j) cwQ3 k) cwQ2
            (setR (setR (setR σ rOut (valAt (j + 1))) cwQ2 j) cwQ3 k cwQ2 + 1) =
            setR (setR (setR σ rOut (valAt (j + 1))) cwQ2 (j + 1)) cwQ3 k := by
          funext r
          by_cases hr3 : r = cwQ3
          · subst hr3; simp (disch := decide) only [setR_other, setR_same]
          · by_cases hr2 : r = cwQ2
            · subst hr2; simp (disch := decide) only [setR_other, setR_same]
            · simp [setR_other _ _ hr2, setR_other _ _ hr3]
        rw [hst] at h1
        exact ArrRuns.of_base A h1
      have hBody := (hS1.seq (hS2.seq hS3)).seq hInc
      obtain ⟨cb1, hcb1, heb1⟩ := hBody
      have hRest := ih (by omega)
      rw [← hj1] at hRest
      obtain ⟨cr, hcr, her⟩ := hRest
      have hDec : setR (setR (setR (setR σ rOut (valAt j)) cwQ2 j) cwQ3 (k + 1)) cwQ3 k = ρ := by
        simp only [ρ, setR_setR]
      refine ⟨2 + cb1 + 1 + cr, ?_, ?_⟩
      · have h1 : cb B (eIdx.cc + 20) (max eIdx.dd 1) ≤ cb B 600 2 := by
          have hc1 : eIdx.cc + 20 ≤ 600 := by simp [eIdx, Ex.cc]
          have hd1 : max eIdx.dd 1 ≤ 2 := by simp [eIdx, Ex.dd]
          exact Nat.le_trans (cb_c hc1) (cb_d hd1)
        have h2 : 6 * twOwnerIdx c t (σ rU) j + 2 ≤ cb B 8 2 :=
          Nat.le_trans (cb_lin 6 2 hIdxLe) (cb_d (by decide))
        have h3 : 4 ≤ cb B 4 2 := le_cb B 4 2
        have hstep_le : 2 + cb1 + 1 ≤ cb B 1500 2 := by
          have hsum : cb B 600 2 + (cb B 650 2 + cb B 8 2) + cb B 4 2 ≤ cb B 1500 2 := by
            unfold cb; simp only [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by decide)
          omega
        have hmul : (k + 1) * cb B 1500 2 + 2 = cb B 1500 2 + (k * cb B 1500 2 + 2) := by
          rw [Nat.succ_mul]; omega
        omega
      · have hEx := ArrExec.whileDecS (r := cwQ3) (v := k) (setR_same _ _ _) (by rw [hDec]; exact heb1) her
        simpa only [List.nil_append] using hEx
  have hLrun := hLoop t (Nat.le_refl t)
  simp only [Nat.sub_self, hVal0, hValT] at hLrun
  have hStartEq : setR (setR (setR σ rOut 0) cwQ2 0) cwQ3 t = setR σ cwQ3 t := by
    rw [setR_of_eq σ rOut 0 hO0, setR_of_eq σ cwQ2 0 hQ2]
  rw [hStartEq] at hLrun
  have hClr := ArrRuns.of_base A (clear_spec (w := w) cwQ2
    (setR (setR (setR σ rOut (ownerEnc (ownerAt c t uFin))) cwQ2 t) cwQ3 0) p)
  have hClrVal : setR (setR (setR σ rOut (ownerEnc (ownerAt c t uFin))) cwQ2 t) cwQ3 0 cwQ2 = t := by
    simp (disch := decide) only [setR_other, setR_same]
  have hClrSt : setR (setR (setR (setR σ rOut (ownerEnc (ownerAt c t uFin))) cwQ2 t) cwQ3 0) cwQ2 0 =
      setR σ rOut (ownerEnc (ownerAt c t uFin)) := by
    funext r
    by_cases hr2 : r = cwQ2
    · subst hr2; simp [setR_same, setR_other _ _ hOQ.1.symm, hQ2]
    · by_cases hr3 : r = cwQ3
      · subst hr3; simp [setR_other _ _ hr2, setR_same, setR_other _ _ hOQ.2.1.symm, hQ3]
      · by_cases hrO : r = rOut
        · subst hrO; simp [setR_other _ _ hr2, setR_other _ _ hr3, setR_same]
        · simp [setR_other _ _ hr2, setR_other _ _ hr3, setR_other _ _ hrO]
  simp only [hClrVal, hClrSt] at hClr
  refine ArrRuns.out ((hSet.seq (hLrun.seq hClr)).mono ?_) (by simp)
  have h1 : cb B ((Ex.reg rT).cc + 20) (max (Ex.reg rT).dd 1) ≤ cb B 40 3 :=
    Nat.le_trans (cb_c (by simp [Ex.cc])) (cb_d (by simp [Ex.dd]))
  have h2 : t * cb B 1500 2 ≤ cb B 1500 3 := by
    unfold cb
    calc t * (1500 * (B + 1) ^ 2) = 1500 * ((B + 1) ^ 2 * t) := by rw [Nat.mul_left_comm, Nat.mul_comm t]
      _ ≤ 1500 * ((B + 1) ^ 2 * (B + 1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ = 1500 * (B + 1) ^ 3 := by rw [← Nat.pow_succ]
  have h3 : 6 * t + 2 ≤ cb B 8 3 := Nat.le_trans (cb_lin 6 2 (by omega)) (cb_d (by decide))
  have h4 : 2 ≤ cb B 2 3 := le_cb B 2 3
  have hsum : cb B 40 3 + (cb B 1500 3 + cb B 2 3 + cb B 8 3) ≤ cb B 2000 3 := by
    unfold cb; simp only [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by decide)
  omega

/-- Scan `encodeQuantumCircuit c` once to read gate `ρ twT` into `(twNP, twP0, twP1, twP2)`
    (all four start at 0), using `cwQ4` (starts & ends at 0). -/
theorem twLookupOwner_spec {n : Nat} (c : QuantumCircuit n) (B T : Nat) (rT rU rOut : Rg)
    (hT : rT ∉ scratch) (hU : rU ∉ scratch) (hO : rOut ∉ scratch)
    (hTQ : rT ≠ cwQ2 ∧ rT ≠ cwQ3 ∧ rT ≠ cwQ4 ∧ rT ≠ rOut)
    (hUQ : rU ≠ cwQ2 ∧ rU ≠ cwQ3 ∧ rU ≠ cwQ4 ∧ rU ≠ rOut)
    (hOQ : rOut ≠ cwQ2 ∧ rOut ≠ cwQ3 ∧ rOut ≠ cwQ4 ∧ rOut ≠ rM ∧ rOut ≠ cwL)
    (σ : Regs NR) (p : Nat) (A : Arrs)
    (hc : Clean σ) (hOwn : OwnerArr c T A)
    (hM : σ rM = Mtw c) (hL : σ cwL = Ltw c)
    (hQ2 : σ cwQ2 = 0) (hQ3 : σ cwQ3 = 0) (hQ4 : σ cwQ4 = 0) (hO0 : σ rOut = 0)
    (htT : σ rT ≤ T) (htL : σ rT ≤ Ltw c) (hu : σ rU < Mtw c)
    (hB : 2 * ((T + 1) * Mtw c * (Ltw c + 1) + Ltw c + Mtw c + 20) ≤ B) :
    ArrRuns (encodeQuantumCircuit c) (twLookupOwner rT rU rOut) σ p A
      (setR σ rOut (ownerEnc (ownerAt c (σ rT) ⟨σ rU, hu⟩))) p A (cb B 2000 3) [] :=
  twLookupOwner_spec_row c B T rT rU rOut hT hU hO hTQ hUQ hOQ σ p A hc hM hL hQ2 hQ3 hQ4 hO0 htT htL hu
    (fun s hs => hOwn.1 (σ rT) htT ⟨σ rU, hu⟩ s hs) hB

def twReadGate : Stmt NR :=
  .seq .rewind
    (.seq cwSkipHdr
      (.seq
        (scan
          (.seq (ifE (cwDiff cwQ4 twT) (setE twP0 (.reg rG3)) .skip) (.inc cwQ4))
          (.seq (ifE (cwDiff cwQ4 twT) (.seq (.inc twNP) (.seq (setE twP0 (.reg rG1)) (setE twP1 (.reg rG3)))) .skip) (.inc cwQ4))
          (.seq (ifE (cwDiff cwQ4 twT) (.seq (setE twNP (.const 2)) (.seq (setE twP0 (.reg rG1)) (.seq (setE twP1 (.reg rG2)) (setE twP2 (.reg rG3))))) .skip) (.inc cwQ4))
          (.seq (ifE (cwDiff cwQ4 twT) (.seq (setE twNP (.const 3)) (setE twP0 (.reg rG3))) .skip) (.inc cwQ4)))
        (clear cwQ4)))

private def nxReadGate {m : Nat} (t : Nat) (g : QGate m)
    (st : Nat × Nat × Nat × Nat × Nat) : Nat × Nat × Nat × Nat × Nat :=
  let (k, kd, w1, w2, w3) := st
  if k = t then
    let e := gateEnc g
    (k + 1, e.1, e.2.1, e.2.2.1, e.2.2.2)
  else (k + 1, kd, w1, w2, w3)

private theorem scanFold_nxReadGate {m : Nat} (t : Nat) :
    ∀ (gs : List (QGate m)) (k kd w1 w2 w3 : Nat),
      let r := scanFold (nxReadGate t) gs (k, kd, w1, w2, w3)
      r.1 = k + gs.length ∧
      (k ≤ t → t < k + gs.length →
        match gs[t - k]? with
        | some g => (r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2) = gateEnc g
        | none => True) ∧
      (t < k → (r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2) = (kd, w1, w2, w3)) := by
  intro gs; induction gs with
  | nil =>
    intro k kd w1 w2 w3
    simp [scanFold]
  | cons g rest ih =>
    intro k kd w1 w2 w3
    simp only [scanFold, List.length_cons]
    by_cases hkt : k = t
    · subst hkt
      have hnx : nxReadGate k g (k, kd, w1, w2, w3) =
          (k + 1, (gateEnc g).1, (gateEnc g).2.1, (gateEnc g).2.2.1, (gateEnc g).2.2.2) := by
        simp [nxReadGate]
      rw [hnx]
      have hst := ih (k + 1) (gateEnc g).1 (gateEnc g).2.1 (gateEnc g).2.2.1 (gateEnc g).2.2.2
      refine ⟨by omega, fun _ _ => ?_, fun h => by omega⟩
      simp only [Nat.sub_self, List.getElem?_cons_zero]
      exact hst.2.2 (by omega)
    · have hnx : nxReadGate t g (k, kd, w1, w2, w3) = (k + 1, kd, w1, w2, w3) := by
        simp [nxReadGate, hkt]
      rw [hnx]
      have hst := ih (k + 1) kd w1 w2 w3
      refine ⟨by omega, fun h1 h2 => ?_, fun h => hst.2.2 (by omega)⟩
      have hsub : t - k = (t - (k + 1)) + 1 := by omega
      rw [hsub, List.getElem?_cons_succ]
      exact hst.2.1 (by omega) (by omega)

theorem twReadGate_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (σ : Regs NR) (p : Nat) (hc : Clean σ)
    (hScan0 : σ rFL = 0 ∧ σ rG1 = 0 ∧ σ rG2 = 0 ∧ σ rG3 = 0 ∧ σ cwQ1 = 0 ∧ σ cwQ4 = 0)
    (hOut0 : σ twNP = 0 ∧ σ twP0 = 0 ∧ σ twP1 = 0 ∧ σ twP2 = 0)
    (hp : p ≤ B) (ht : σ twT < Ltw c)
    (hB : 2 * (n + c.ancillas) + c.gates.length + (encodeQuantumCircuit c).length + 20 ≤ B) :
    let e := gateEnc c.gates[σ twT]
    Runs (encodeQuantumCircuit c) twReadGate σ p
      (setR (setR (setR (setR σ twNP e.1) twP0 e.2.1) twP1 e.2.2.1) twP2 e.2.2.2)
      (encodeQuantumCircuit c).length (cb B 4500 3) [] := by
  let w := encodeQuantumCircuit c
  let t := σ twT
  let St : Nat × Nat × Nat × Nat × Nat → Regs NR := fun st =>
    setR (setR (setR (setR (setR σ cwQ4 st.1) twNP st.2.1) twP0 st.2.2.1) twP1 st.2.2.2.1) twP2 st.2.2.2.2
  have hStC : ∀ st, Clean (St st) := fun st =>
    ((((hc.setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _
  have hSt0 : ∀ st, St st rFL = 0 ∧ St st rG1 = 0 ∧ St st rG2 = 0 ∧ St st rG3 = 0 := fun st =>
    ⟨by simp (disch := decide) only [St, setR_other, hScan0.1],
     by simp (disch := decide) only [St, setR_other, hScan0.2.1],
     by simp (disch := decide) only [St, setR_other, hScan0.2.2.1],
     by simp (disch := decide) only [St, setR_other, hScan0.2.2.2.1]⟩
  have hStInit : St (0, 0, 0, 0, 0) = σ := by
    funext r
    by_cases h1 : r = twP2; · subst h1; simp (disch := decide) only [St, setR_same, hOut0.2.2.2]
    by_cases h2 : r = twP1; · subst h2; simp (disch := decide) only [St, setR_other, setR_same, hOut0.2.2.1]
    by_cases h3 : r = twP0; · subst h3; simp (disch := decide) only [St, setR_other, setR_same, hOut0.2.1]
    by_cases h4 : r = twNP; · subst h4; simp (disch := decide) only [St, setR_other, setR_same, hOut0.1]
    by_cases h5 : r = cwQ4; · subst h5; simp (disch := decide) only [St, setR_other, setR_same, hScan0.2.2.2.2.2]
    simp [St, setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3, setR_other _ _ h4, setR_other _ _ h5]
  let okPred : List (QGate (n + c.ancillas)) → Nat × Nat × Nat × Nat × Nat → Prop := fun gs st =>
    st.1 + gs.length ≤ Ltw c ∧ st.2.1 ≤ 3 ∧
    st.2.2.1 ≤ n + c.ancillas ∧ st.2.2.2.1 ≤ n + c.ancillas ∧ st.2.2.2.2 ≤ n + c.ancillas ∧
    (st.1 ≤ t → st.2 = (0, 0, 0, 0))
  have hR0 := Runs.rewind (w := w) σ p
  have hSkip := cwSkipHdr_spec c B σ hc hScan0.2.2.2.2.1 (by have := c.output.isLt; omega)
  have hScan := scan_spec (w := w) B 2400 2 (by decide) _ _ _ _ St (nxReadGate t) (fun _ _ => [])
    hStC hSt0 (by omega) okPred
    (fun g rest st hok => by
      simp only [okPred, List.length_cons] at hok ⊢
      unfold nxReadGate
      by_cases heq : st.1 = t
      · simp only [heq, ↓reduceIte]
        cases g with
        | x tgt => simp [gateEnc]; have := tgt.isLt; omega
        | cnot c1 tgt _ => simp [gateEnc]; have := c1.isLt; have := tgt.isLt; omega
        | toffoli c1 c2 tgt _ _ => simp [gateEnc]; have := c1.isLt; have := c2.isLt; have := tgt.isLt; omega
        | h tgt => simp [gateEnc]; have := tgt.isLt; omega
      · simp only [heq, ↓reduceIte]
        exact ⟨by omega, hok.2.1, hok.2.2.1, hok.2.2.2.1, hok.2.2.2.2.1, fun h => hok.2.2.2.2.2 (by omega)⟩)
    -- X branch
    (fun rest st tgt p' hok => by
      let ρ := setR (setR (St st) rFL 1) rG3 tgt.val
      have hcρ : Clean ρ := ((hStC st).setR _ (by decide) _).setR _ (by decide) _
      have hρT : ρ twT = t := by simp (disch := decide) only [ρ, St, setR_other, t]
      have hρQ4 : ρ cwQ4 = st.1 := by simp (disch := decide) only [ρ, St, setR_other, setR_same]
      have hDiff : (cwDiff cwQ4 twT).eval ρ = 0 ↔ st.1 = t := by simp [cwDiff, Ex.eval, hρQ4, hρT]; omega
      let ρ' := if st.1 = t then setR ρ twP0 tgt.val else ρ
      have hIf := ifE_spec (w := w) B (cwDiff cwQ4 twT) (setE twP0 (.reg rG3)) .skip
        ρ ρ' p' p' (cb B 700 2) []
        (hcρ _ (by decide)) hcρ.tz (by decide) (by decide)
        (by
          have hstL : st.1 ≤ c.gates.length := by have := hok.1; unfold Ltw at this; simp at this; omega
          have htL : t ≤ c.gates.length := by unfold Ltw at ht; omega
          simp only [cwDiff, Ex.AllLe, Ex.eval, hρQ4, hρT]; repeat' constructor <;> omega)
        (fun h0 => by
          have heq : st.1 = t := hDiff.mp h0
          simp only [ρ', heq, ↓reduceIte]
          have hs := setE_spec (w := w) B twP0 (by decide) (.reg rG3) (by decide) ρ p' hcρ
            (by simp [Ex.AllLe, ρ, setR_same]; have := tgt.isLt; omega)
            (by simp (disch := decide) only [ρ, St, setR_other, setR_same]; omega)
          simpa [Ex.eval, ρ, setR_same] using hs.mono (Nat.le_trans (cb_c (by decide)) (cb_d (by decide))))
        (fun hne0 => by
          have heq : st.1 ≠ t := fun h => hne0 (hDiff.mpr h)
          simp only [ρ', heq, ↓reduceIte]
          exact (Runs.skip ρ p').mono (Nat.le_trans (by decide) (le_cb B 700 2)))
      have hInc := Runs.inc (w := w) cwQ4 ρ' p'
      have hEqSt : setR ρ' cwQ4 (ρ' cwQ4 + 1) =
          setR (setR (St (nxReadGate t (.x tgt) st)) rFL 1) rG3 tgt.val := by
        by_cases heq : st.1 = t
        · have hz := hok.2.2.2.2.2 (by omega)
          rcases st with ⟨k, kd, w1, w2, w3⟩; simp only [Prod.mk.injEq] at hz
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hz
          change k = t at heq; subst heq
          simp only [ρ', ↓reduceIte, nxReadGate, gateEnc]
          funext r
          by_cases h1 : r = cwQ4; · subst h1; simp (disch := decide) only [ρ, St, setR_other, setR_same]
          by_cases h2 : r = rG3; · subst h2; simp (disch := decide) only [ρ, St, setR_other, setR_same]
          by_cases h3 : r = rFL; · subst h3; simp (disch := decide) only [ρ, St, setR_other, setR_same]
          by_cases h4 : r = twP0; · subst h4; simp (disch := decide) only [ρ, St, setR_other, setR_same]
          simp only [ρ, St, setR, h1, h2, h3, h4, ↓reduceIte]
        · simp only [ρ', heq, ↓reduceIte, nxReadGate]
          funext r
          by_cases h1 : r = cwQ4; · subst h1; simp (disch := decide) only [ρ, St, setR_other, setR_same]
          by_cases h2 : r = rG3; · subst h2; simp (disch := decide) only [ρ, St, setR_other, setR_same]
          by_cases h3 : r = rFL; · subst h3; simp (disch := decide) only [ρ, St, setR_other, setR_same]
          simp only [ρ, St, setR, h1, h2, h3, ↓reduceIte]
      rw [hEqSt] at hInc
      refine ((hIf.seq hInc).mono ?_).out (by simp)
      have h1 : cb B (cwDiff cwQ4 twT).cc (cwDiff cwQ4 twT).dd ≤ cb B 200 2 :=
        Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
      have h2 : 6 * B + 6 ≤ cb B 12 2 := Nat.le_trans (cb_lin 6 6 (Nat.le_refl B)) (cb_d (by decide))
      have h3 : 1 ≤ cb B 1 2 := le_cb B 1 2
      have hsum : cb B 200 2 + (cb B 12 2 + cb B 700 2) + cb B 1 2 ≤ cb B 2400 2 := by
        unfold cb; simp only [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by decide)
      omega)
    -- CNOT branch
    (fun rest st c1 tgt hne p' hok => by
      let ρ := setR (setR (setR (St st) rFL 1) rG1 c1.val) rG3 tgt.val
      have hcρ : Clean ρ := (((hStC st).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _
      have hρT : ρ twT = t := by simp (disch := decide) only [ρ, St, setR_other, t]
      have hρQ4 : ρ cwQ4 = st.1 := by simp (disch := decide) only [ρ, St, setR_other, setR_same]
      have hDiff : (cwDiff cwQ4 twT).eval ρ = 0 ↔ st.1 = t := by simp [cwDiff, Ex.eval, hρQ4, hρT]; omega
      let ρ' := if st.1 = t then setR (setR (setR ρ twNP 1) twP0 c1.val) twP1 tgt.val else ρ
      have hIf := ifE_spec (w := w) B (cwDiff cwQ4 twT)
        ((Stmt.inc twNP).seq ((setE twP0 (.reg rG1)).seq (setE twP1 (.reg rG3)))) .skip
        ρ ρ' p' p' (cb B 1400 2) []
        (hcρ _ (by decide)) hcρ.tz (by decide) (by decide)
        (by
          have hstL : st.1 ≤ c.gates.length := by have := hok.1; unfold Ltw at this; simp at this; omega
          have htL : t ≤ c.gates.length := by unfold Ltw at ht; omega
          simp only [cwDiff, Ex.AllLe, Ex.eval, hρQ4, hρT]; repeat' constructor <;> omega)
        (fun h0 => by
          have heq : st.1 = t := hDiff.mp h0
          simp only [ρ', heq, ↓reduceIte]
          have hNP0 : ρ twNP = 0 := by
            have hz := hok.2.2.2.2.2 (by omega)
            simp only [ρ, St, setR_other _ _ (show twNP ≠ rG3 by decide), setR_other _ _ (show twNP ≠ rG1 by decide),
              setR_other _ _ (show twNP ≠ rFL by decide), setR_other _ _ (show twNP ≠ twP2 by decide),
              setR_other _ _ (show twNP ≠ twP1 by decide), setR_other _ _ (show twNP ≠ twP0 by decide), setR_same]
            exact congrArg Prod.fst hz
          have hs1 := (Runs.inc (w := w) twNP ρ p').mono (Nat.le_trans (by decide) (le_cb B 400 2))
          rw [hNP0] at hs1
          let ρ1 := setR ρ twNP 1
          have hcρ1 : Clean ρ1 := hcρ.setR _ (by decide) _
          have hs2 := setE_spec (w := w) B twP0 (by decide) (.reg rG1) (by decide) ρ1 p' hcρ1
            (by simp (disch := decide) only [Ex.AllLe, ρ1, ρ, setR_other, setR_same]; have := c1.isLt; omega)
            (by simp (disch := decide) only [ρ1, ρ, St, setR_other, setR_same]; omega)
          let ρ2 := setR ρ1 twP0 c1.val
          have hcρ2 : Clean ρ2 := hcρ1.setR _ (by decide) _
          have hs3 := setE_spec (w := w) B twP1 (by decide) (.reg rG3) (by decide) ρ2 p' hcρ2
            (by simp (disch := decide) only [Ex.AllLe, ρ2, ρ1, ρ, setR_other, setR_same]; have := tgt.isLt; omega)
            (by simp (disch := decide) only [ρ2, ρ1, ρ, St, setR_other, setR_same]; omega)
          simp only [Ex.eval] at hs2 hs3
          have hv2 : ρ1 rG1 = c1.val := by simp (disch := decide) only [ρ1, ρ, setR_other, setR_same]
          have hv3 : ρ2 rG3 = tgt.val := by simp (disch := decide) only [ρ2, ρ1, ρ, setR_other, setR_same]
          rw [hv2] at hs2; rw [hv3] at hs3
          exact ((hs1.seq (hs2.seq hs3)).out (by simp)).mono (by
            have hb : cb B ((Ex.reg rG1).cc + 20) (max (Ex.reg rG1).dd 1) ≤ cb B 400 2 :=
              Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
            have hc' : cb B ((Ex.reg rG3).cc + 20) (max (Ex.reg rG3).dd 1) ≤ cb B 400 2 :=
              Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
            have hsum : cb B 400 2 + (cb B 400 2 + cb B 400 2) ≤ cb B 1400 2 := by
              unfold cb; simp only [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by decide)
            omega))
        (fun hne0 => by
          have heq : st.1 ≠ t := fun h => hne0 (hDiff.mpr h)
          simp only [ρ', heq, ↓reduceIte]
          exact (Runs.skip ρ p').mono (Nat.le_trans (by decide) (le_cb B 1400 2)))
      have hInc := Runs.inc (w := w) cwQ4 ρ' p'
      have hEqSt : setR ρ' cwQ4 (ρ' cwQ4 + 1) =
          setR (setR (setR (St (nxReadGate t (.cnot c1 tgt hne) st)) rFL 1) rG1 c1.val) rG3 tgt.val := by
        by_cases heq : st.1 = t
        · have hz := hok.2.2.2.2.2 (by omega)
          rcases st with ⟨k, kd, w1, w2, w3⟩; simp only [Prod.mk.injEq] at hz
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hz
          change k = t at heq; subst heq
          simp only [ρ', ↓reduceIte, nxReadGate, gateEnc]
          funext r
          by_cases h1 : r = cwQ4; · subst h1; simp (disch := decide) only [ρ, St, setR_other, setR_same]
          by_cases h2 : r = rG3; · subst h2; simp (disch := decide) only [ρ, St, setR_other, setR_same]
          by_cases h3 : r = rG1; · subst h3; simp (disch := decide) only [ρ, St, setR_other, setR_same]
          by_cases h4 : r = rFL; · subst h4; simp (disch := decide) only [ρ, St, setR_other, setR_same]
          by_cases h5 : r = twP1; · subst h5; simp (disch := decide) only [ρ, St, setR_other, setR_same]
          by_cases h6 : r = twP0; · subst h6; simp (disch := decide) only [ρ, St, setR_other, setR_same]
          by_cases h7 : r = twNP; · subst h7; simp (disch := decide) only [ρ, St, setR_other, setR_same]
          simp only [ρ, St, setR, h1, h2, h3, h4, h5, h6, h7, ↓reduceIte]
        · simp only [ρ', heq, ↓reduceIte, nxReadGate]
          funext r
          by_cases h1 : r = cwQ4; · subst h1; simp (disch := decide) only [ρ, St, setR_other, setR_same]
          by_cases h2 : r = rG3; · subst h2; simp (disch := decide) only [ρ, St, setR_other, setR_same]
          by_cases h3 : r = rG1; · subst h3; simp (disch := decide) only [ρ, St, setR_other, setR_same]
          by_cases h4 : r = rFL; · subst h4; simp (disch := decide) only [ρ, St, setR_other, setR_same]
          simp only [ρ, St, setR, h1, h2, h3, h4, ↓reduceIte]
      rw [hEqSt] at hInc
      refine ((hIf.seq hInc).mono ?_).out (by simp)
      have h1 : cb B (cwDiff cwQ4 twT).cc (cwDiff cwQ4 twT).dd ≤ cb B 200 2 :=
        Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
      have h2 : 6 * B + 6 ≤ cb B 12 2 := Nat.le_trans (cb_lin 6 6 (Nat.le_refl B)) (cb_d (by decide))
      have h3 : 1 ≤ cb B 1 2 := le_cb B 1 2
      have hsum : cb B 200 2 + (cb B 12 2 + cb B 1400 2) + cb B 1 2 ≤ cb B 2400 2 := by
        unfold cb; simp only [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by decide)
      omega)
    -- Toffoli branch
    (fun rest st c1 c2 tgt h1ne h2ne p' hok => by
      let ρ := setR (setR (setR (setR (St st) rFL 1) rG1 c1.val) rG2 c2.val) rG3 tgt.val
      have hcρ : Clean ρ := ((((hStC st).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _
      have hρT : ρ twT = t := by simp (disch := decide) only [ρ, St, setR_other, t]
      have hρQ4 : ρ cwQ4 = st.1 := by simp (disch := decide) only [ρ, St, setR_other, setR_same]
      have hDiff : (cwDiff cwQ4 twT).eval ρ = 0 ↔ st.1 = t := by simp [cwDiff, Ex.eval, hρQ4, hρT]; omega
      let ρ' := if st.1 = t then setR (setR (setR (setR ρ twNP 2) twP0 c1.val) twP1 c2.val) twP2 tgt.val else ρ
      have hIf := ifE_spec (w := w) B (cwDiff cwQ4 twT)
        ((setE twNP (.const 2)).seq ((setE twP0 (.reg rG1)).seq ((setE twP1 (.reg rG2)).seq (setE twP2 (.reg rG3))))) .skip
        ρ ρ' p' p' (cb B 1800 2) []
        (hcρ _ (by decide)) hcρ.tz (by decide) (by decide)
        (by
          have hstL : st.1 ≤ c.gates.length := by have := hok.1; unfold Ltw at this; simp at this; omega
          have htL : t ≤ c.gates.length := by unfold Ltw at ht; omega
          simp only [cwDiff, Ex.AllLe, Ex.eval, hρQ4, hρT]; repeat' constructor <;> omega)
        (fun h0 => by
          have heq : st.1 = t := hDiff.mp h0
          simp only [ρ', heq, ↓reduceIte]
          have hs1 := setE_spec (w := w) B twNP (by decide) (.const 2) (by decide) ρ p' hcρ
            (by simp [Ex.AllLe]; omega)
            (by simp (disch := decide) only [ρ, St, setR_other, setR_same]; omega)
          let ρ1 := setR ρ twNP 2
          have hcρ1 : Clean ρ1 := hcρ.setR _ (by decide) _
          have hs2 := setE_spec (w := w) B twP0 (by decide) (.reg rG1) (by decide) ρ1 p' hcρ1
            (by simp (disch := decide) only [Ex.AllLe, ρ1, ρ, setR_other, setR_same]; have := c1.isLt; omega)
            (by simp (disch := decide) only [ρ1, ρ, St, setR_other, setR_same]; omega)
          let ρ2 := setR ρ1 twP0 c1.val
          have hcρ2 : Clean ρ2 := hcρ1.setR _ (by decide) _
          have hs3 := setE_spec (w := w) B twP1 (by decide) (.reg rG2) (by decide) ρ2 p' hcρ2
            (by simp (disch := decide) only [Ex.AllLe, ρ2, ρ1, ρ, setR_other, setR_same]; have := c2.isLt; omega)
            (by simp (disch := decide) only [ρ2, ρ1, ρ, St, setR_other, setR_same]; omega)
          let ρ3 := setR ρ2 twP1 c2.val
          have hcρ3 : Clean ρ3 := hcρ2.setR _ (by decide) _
          have hs4 := setE_spec (w := w) B twP2 (by decide) (.reg rG3) (by decide) ρ3 p' hcρ3
            (by simp (disch := decide) only [Ex.AllLe, ρ3, ρ2, ρ1, ρ, setR_other, setR_same]; have := tgt.isLt; omega)
            (by simp (disch := decide) only [ρ3, ρ2, ρ1, ρ, St, setR_other, setR_same]; omega)
          simp only [Ex.eval] at hs1 hs2 hs3 hs4
          have hv2 : ρ1 rG1 = c1.val := by simp (disch := decide) only [ρ1, ρ, setR_other, setR_same]
          have hv3 : ρ2 rG2 = c2.val := by simp (disch := decide) only [ρ2, ρ1, ρ, setR_other, setR_same]
          have hv4 : ρ3 rG3 = tgt.val := by simp (disch := decide) only [ρ3, ρ2, ρ1, ρ, setR_other, setR_same]
          rw [hv2] at hs2; rw [hv3] at hs3; rw [hv4] at hs4
          exact ((hs1.seq (hs2.seq (hs3.seq hs4))).out (by simp)).mono (by
            have ha : cb B ((Ex.const 2 : Ex NR).cc + 20) (max (Ex.const 2 : Ex NR).dd 1) ≤ cb B 400 2 :=
              Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
            have hb : cb B ((Ex.reg rG1).cc + 20) (max (Ex.reg rG1).dd 1) ≤ cb B 400 2 :=
              Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
            have hc' : cb B ((Ex.reg rG2).cc + 20) (max (Ex.reg rG2).dd 1) ≤ cb B 400 2 :=
              Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
            have hd' : cb B ((Ex.reg rG3).cc + 20) (max (Ex.reg rG3).dd 1) ≤ cb B 400 2 :=
              Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
            have hsum : cb B 400 2 + (cb B 400 2 + (cb B 400 2 + cb B 400 2)) ≤ cb B 1800 2 := by
              unfold cb; simp only [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by decide)
            omega))
        (fun hne0 => by
          have heq : st.1 ≠ t := fun h => hne0 (hDiff.mpr h)
          simp only [ρ', heq, ↓reduceIte]
          exact (Runs.skip ρ p').mono (Nat.le_trans (by decide) (le_cb B 1800 2)))
      have hInc := Runs.inc (w := w) cwQ4 ρ' p'
      have hEqSt : setR ρ' cwQ4 (ρ' cwQ4 + 1) =
          setR (setR (setR (setR (St (nxReadGate t (.toffoli c1 c2 tgt h1ne h2ne) st)) rFL 1) rG1 c1.val) rG2 c2.val) rG3 tgt.val := by
        by_cases heq : st.1 = t
        · have hz := hok.2.2.2.2.2 (by omega)
          rcases st with ⟨k, kd, w1, w2, w3⟩; simp only [Prod.mk.injEq] at hz
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hz
          change k = t at heq; subst heq
          simp only [ρ', ↓reduceIte, nxReadGate, gateEnc]
          funext r
          by_cases h1 : r = cwQ4; · subst h1; simp (disch := decide) only [ρ, St, setR_other, setR_same]
          by_cases h2 : r = rG3; · subst h2; simp (disch := decide) only [ρ, St, setR_other, setR_same]
          by_cases h3 : r = rG2; · subst h3; simp (disch := decide) only [ρ, St, setR_other, setR_same]
          by_cases h4 : r = rG1; · subst h4; simp (disch := decide) only [ρ, St, setR_other, setR_same]
          by_cases h5 : r = rFL; · subst h5; simp (disch := decide) only [ρ, St, setR_other, setR_same]
          by_cases h6 : r = twP2; · subst h6; simp (disch := decide) only [ρ, St, setR_other, setR_same]
          by_cases h7 : r = twP1; · subst h7; simp (disch := decide) only [ρ, St, setR_other, setR_same]
          by_cases h8 : r = twP0; · subst h8; simp (disch := decide) only [ρ, St, setR_other, setR_same]
          by_cases h9 : r = twNP; · subst h9; simp (disch := decide) only [ρ, St, setR_other, setR_same]
          simp only [ρ, St, setR, h1, h2, h3, h4, h5, h6, h7, h8, h9, ↓reduceIte]
        · simp only [ρ', heq, ↓reduceIte, nxReadGate]
          funext r
          by_cases h1 : r = cwQ4; · subst h1; simp (disch := decide) only [ρ, St, setR_other, setR_same]
          by_cases h2 : r = rG3; · subst h2; simp (disch := decide) only [ρ, St, setR_other, setR_same]
          by_cases h3 : r = rG2; · subst h3; simp (disch := decide) only [ρ, St, setR_other, setR_same]
          by_cases h4 : r = rG1; · subst h4; simp (disch := decide) only [ρ, St, setR_other, setR_same]
          by_cases h5 : r = rFL; · subst h5; simp (disch := decide) only [ρ, St, setR_other, setR_same]
          simp only [ρ, St, setR, h1, h2, h3, h4, h5, ↓reduceIte]
      rw [hEqSt] at hInc
      refine ((hIf.seq hInc).mono ?_).out (by simp)
      have h1 : cb B (cwDiff cwQ4 twT).cc (cwDiff cwQ4 twT).dd ≤ cb B 200 2 :=
        Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
      have h2 : 6 * B + 6 ≤ cb B 12 2 := Nat.le_trans (cb_lin 6 6 (Nat.le_refl B)) (cb_d (by decide))
      have h3 : 1 ≤ cb B 1 2 := le_cb B 1 2
      have hsum : cb B 200 2 + (cb B 12 2 + cb B 1800 2) + cb B 1 2 ≤ cb B 2400 2 := by
        unfold cb; simp only [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by decide)
      omega)
    -- H branch
    (fun rest st tgt p' hok => by
      let ρ := setR (setR (St st) rFL 1) rG3 tgt.val
      have hcρ : Clean ρ := ((hStC st).setR _ (by decide) _).setR _ (by decide) _
      have hρT : ρ twT = t := by simp (disch := decide) only [ρ, St, setR_other, t]
      have hρQ4 : ρ cwQ4 = st.1 := by simp (disch := decide) only [ρ, St, setR_other, setR_same]
      have hDiff : (cwDiff cwQ4 twT).eval ρ = 0 ↔ st.1 = t := by simp [cwDiff, Ex.eval, hρQ4, hρT]; omega
      let ρ' := if st.1 = t then setR (setR ρ twNP 3) twP0 tgt.val else ρ
      have hIf := ifE_spec (w := w) B (cwDiff cwQ4 twT)
        ((setE twNP (.const 3)).seq (setE twP0 (.reg rG3))) .skip
        ρ ρ' p' p' (cb B 1000 2) []
        (hcρ _ (by decide)) hcρ.tz (by decide) (by decide)
        (by
          have hstL : st.1 ≤ c.gates.length := by have := hok.1; unfold Ltw at this; simp at this; omega
          have htL : t ≤ c.gates.length := by unfold Ltw at ht; omega
          simp only [cwDiff, Ex.AllLe, Ex.eval, hρQ4, hρT]; repeat' constructor <;> omega)
        (fun h0 => by
          have heq : st.1 = t := hDiff.mp h0
          simp only [ρ', heq, ↓reduceIte]
          have hs1 := setE_spec (w := w) B twNP (by decide) (.const 3) (by decide) ρ p' hcρ
            (by simp [Ex.AllLe]; omega)
            (by simp (disch := decide) only [ρ, St, setR_other, setR_same]; omega)
          let ρ1 := setR ρ twNP 3
          have hcρ1 : Clean ρ1 := hcρ.setR _ (by decide) _
          have hs2 := setE_spec (w := w) B twP0 (by decide) (.reg rG3) (by decide) ρ1 p' hcρ1
            (by simp (disch := decide) only [Ex.AllLe, ρ1, ρ, setR_other, setR_same]; have := tgt.isLt; omega)
            (by simp (disch := decide) only [ρ1, ρ, St, setR_other, setR_same]; omega)
          simp only [Ex.eval] at hs1 hs2
          have hv2 : ρ1 rG3 = tgt.val := by simp (disch := decide) only [ρ1, ρ, setR_other, setR_same]
          rw [hv2] at hs2
          exact ((hs1.seq hs2).out (by simp)).mono (by
            have ha : cb B ((Ex.const 3 : Ex NR).cc + 20) (max (Ex.const 3 : Ex NR).dd 1) ≤ cb B 400 2 :=
              Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
            have hb : cb B ((Ex.reg rG3).cc + 20) (max (Ex.reg rG3).dd 1) ≤ cb B 400 2 :=
              Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
            have hsum : cb B 400 2 + cb B 400 2 ≤ cb B 1000 2 := by
              unfold cb; simp only [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by decide)
            omega))
        (fun hne0 => by
          have heq : st.1 ≠ t := fun h => hne0 (hDiff.mpr h)
          simp only [ρ', heq, ↓reduceIte]
          exact (Runs.skip ρ p').mono (Nat.le_trans (by decide) (le_cb B 1000 2)))
      have hInc := Runs.inc (w := w) cwQ4 ρ' p'
      have hEqSt : setR ρ' cwQ4 (ρ' cwQ4 + 1) =
          setR (setR (St (nxReadGate t (.h tgt) st)) rFL 1) rG3 tgt.val := by
        by_cases heq : st.1 = t
        · have hz := hok.2.2.2.2.2 (by omega)
          rcases st with ⟨k, kd, w1, w2, w3⟩; simp only [Prod.mk.injEq] at hz
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hz
          change k = t at heq; subst heq
          simp only [ρ', ↓reduceIte, nxReadGate, gateEnc]
          funext r
          by_cases h1 : r = cwQ4; · subst h1; simp (disch := decide) only [ρ, St, setR_other, setR_same]
          by_cases h2 : r = rG3; · subst h2; simp (disch := decide) only [ρ, St, setR_other, setR_same]
          by_cases h3 : r = rFL; · subst h3; simp (disch := decide) only [ρ, St, setR_other, setR_same]
          by_cases h4 : r = twP0; · subst h4; simp (disch := decide) only [ρ, St, setR_other, setR_same]
          by_cases h5 : r = twNP; · subst h5; simp (disch := decide) only [ρ, St, setR_other, setR_same]
          simp only [ρ, St, setR, h1, h2, h3, h4, h5, ↓reduceIte]
        · simp only [ρ', heq, ↓reduceIte, nxReadGate]
          funext r
          by_cases h1 : r = cwQ4; · subst h1; simp (disch := decide) only [ρ, St, setR_other, setR_same]
          by_cases h2 : r = rG3; · subst h2; simp (disch := decide) only [ρ, St, setR_other, setR_same]
          by_cases h3 : r = rFL; · subst h3; simp (disch := decide) only [ρ, St, setR_other, setR_same]
          simp only [ρ, St, setR, h1, h2, h3, ↓reduceIte]
      rw [hEqSt] at hInc
      refine ((hIf.seq hInc).mono ?_).out (by simp)
      have h1 : cb B (cwDiff cwQ4 twT).cc (cwDiff cwQ4 twT).dd ≤ cb B 200 2 :=
        Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
      have h2 : 6 * B + 6 ≤ cb B 12 2 := Nat.le_trans (cb_lin 6 6 (Nat.le_refl B)) (cb_d (by decide))
      have h3 : 1 ≤ cb B 1 2 := le_cb B 1 2
      have hsum : cb B 200 2 + (cb B 12 2 + cb B 1000 2) + cb B 1 2 ≤ cb B 2400 2 := by
        unfold cb; simp only [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by decide)
      omega)
    c.gates (0, 0, 0, 0, 0) (encodeHeader c.ancillas c.output.val)
    (by simp [w, encodeQuantumCircuit])
    (by omega)
    (by simp [okPred, Ltw])
  have hScan' := hScan
  rw [hStInit] at hScan'
  have hRes := scanFold_nxReadGate t c.gates 0 0 0 0 0
  have hRes1 : (scanFold (nxReadGate t) c.gates (0, 0, 0, 0, 0)).1 = Ltw c := by simpa [Ltw] using hRes.1
  have ht' : t < c.gates.length := ht
  have hRes2 : (scanFold (nxReadGate t) c.gates (0, 0, 0, 0, 0)).2 = gateEnc c.gates[t] := by
    have h2 := hRes.2.1 (Nat.zero_le t) (by omega)
    simp only [Nat.sub_zero, List.getElem?_eq_getElem ht'] at h2
    exact h2
  have hResEq : scanFold (nxReadGate t) c.gates (0, 0, 0, 0, 0) = (Ltw c, gateEnc c.gates[t]) := Prod.ext hRes1 hRes2
  rw [hResEq] at hScan'
  let res := (Ltw c, gateEnc c.gates[t])
  have hClr := clear_spec (w := w) cwQ4 (St res) w.length
  have hClrV : St res cwQ4 = Ltw c := by simp (disch := decide) only [St, res, setR_other, setR_same]
  have hClrS : setR (St res) cwQ4 0 =
      setR (setR (setR (setR σ twNP (gateEnc c.gates[t]).1) twP0 (gateEnc c.gates[t]).2.1)
        twP1 (gateEnc c.gates[t]).2.2.1) twP2 (gateEnc c.gates[t]).2.2.2 := by
    funext r
    by_cases h1 : r = cwQ4; · subst h1; simp (disch := decide) only [setR_other, setR_same, hScan0.2.2.2.2.2]
    by_cases h2 : r = twP2; · subst h2; simp (disch := decide) only [St, res, setR_other, setR_same]
    by_cases h3 : r = twP1; · subst h3; simp (disch := decide) only [St, res, setR_other, setR_same]
    by_cases h4 : r = twP0; · subst h4; simp (disch := decide) only [St, res, setR_other, setR_same]
    by_cases h5 : r = twNP; · subst h5; simp (disch := decide) only [St, res, setR_other, setR_same]
    simp only [St, res, setR, h1, h2, h3, h4, h5, ↓reduceIte]
  rw [hClrV, hClrS] at hClr

  have hOutNil : scanOut (fun _ _ => []) (nxReadGate t) c.gates (0, 0, 0, 0, 0) = [] := by
    have : ∀ (gs : List (QGate (n + c.ancillas))) a, scanOut (fun _ _ => []) (nxReadGate t) gs a = [] := by
      intro gs; induction gs with | nil => intro _; rfl | cons g r ih => intro a; simp [scanOut, ih]
    exact this _ _
  rw [hOutNil] at hScan'
  refine ((hR0.seq (hSkip.seq (hScan'.seq hClr))).mono ?_).out (by simp)
  have h0 : p + 2 ≤ cb B 3 3 := by simpa using Nat.le_trans (cb_lin 1 2 hp) (cb_d (d := 1) (d' := 3) (by decide))
  have h1 : cb B 750 2 ≤ cb B 750 3 := cb_d (by decide)
  have h2 : cb B (2400 + 900) (2 + 1) ≤ cb B 3300 3 := cb_c (by decide)
  have h3 : 6 * Ltw c + 2 ≤ cb B 8 3 := Nat.le_trans (cb_lin 6 2 (by unfold Ltw; omega)) (cb_d (by decide))
  have hsum : cb B 3 3 + (cb B 750 3 + (cb B 3300 3 + cb B 8 3)) ≤ cb B 4500 3 := by
    unfold cb; simp only [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by decide)
  omega


/-- Branch on `e.eval ρ = 0` in `ArrStmt`, using `cwQ1` (zero flag) and `cwQ5` (nonzero flag),
    both `0` before and after. Disjoint from `cwQ2, cwQ3, cwQ4`. -/
def twIfEArr (e : Ex NR) (sZ sNZ : ArrStmt NR) : ArrStmt NR :=
  .seq (.base (ifE e (.inc cwQ1) (.inc cwQ5)))
    (.seq (.whileDec cwQ1 sZ) (.whileDec cwQ5 sNZ))

private theorem twIfEArr_spec {w : List OutSym} (B C : Nat) (e : Ex NR)
    (sZ sNZ : ArrStmt NR) (ρ ρ' : Regs NR) (p p' : Nat) (A A' : Arrs) (o : List OutSym)
    (hc : Clean ρ) (hg : Good e) (hAll : e.AllLe ρ B)
    (hf1 : ρ cwQ1 = 0) (hf5 : ρ cwQ5 = 0)
    (hf1' : ρ' cwQ1 = 0) (hf5' : ρ' cwQ5 = 0)
    (hZ : e.eval ρ = 0 → ArrRuns w sZ ρ p A ρ' p' A' C o)
    (hNZ : e.eval ρ ≠ 0 → ArrRuns w sNZ ρ p A ρ' p' A' C o) :
    ArrRuns w (twIfEArr e sZ sNZ) ρ p A ρ' p' A'
      (cb B e.cc e.dd + (6 * B + 6 + 1) + (C + 10)) o := by
  unfold twIfEArr
  by_cases hz : e.eval ρ = 0
  · have hInc : Runs w (.inc cwQ1) ρ p (setR ρ cwQ1 1) p 1 [] := by
      have h := Runs.inc (w := w) cwQ1 ρ p; rw [hf1] at h; exact h
    have hIf : ArrRuns w (.base (ifE e (.inc cwQ1) (.inc cwQ5)))
        ρ p A (setR ρ cwQ1 1) p A (cb B e.cc e.dd + (6 * B + 6 + 1)) [] :=
      ArrRuns.of_base A (ifE_spec (w := w) B e (.inc cwQ1) (.inc cwQ5)
        ρ (setR ρ cwQ1 1) p p 1 [] (hc _ (by decide)) hc.tz
        (hg.out _ (by decide) _ tmps_sub) hg.2 hAll
        (fun _ => hInc) (fun hne => absurd hz hne))
    obtain ⟨c_, hc_, he_⟩ := hZ hz
    have hWT : ArrRuns w (.whileDec cwQ1 sZ) (setR ρ cwQ1 1) p A ρ' p' A' (C + 5) o := by
      refine ⟨2 + c_ + 1 + 2, by omega, ?_⟩
      have hst : setR (setR ρ cwQ1 1) cwQ1 0 = ρ := by rw [setR_setR, setR_of_eq ρ cwQ1 0 hf1]
      have hbr : ArrExec w sZ (setR (setR ρ cwQ1 1) cwQ1 0) p A ρ' p' A' c_ o := by rwa [hst]
      simpa using ArrExec.whileDecS (r := cwQ1) (v := 0) (by simp [setR_same]) hbr (ArrExec.whileDecZ hf1')
    have hWF : ArrRuns w (.whileDec cwQ5 sNZ) ρ' p' A' ρ' p' A' 2 [] :=
      ⟨2, Nat.le_refl _, ArrExec.whileDecZ hf5'⟩
    exact ArrRuns.out ((hIf.seq (hWT.seq hWF)).mono (by omega)) (by simp)
  · have hInc : Runs w (.inc cwQ5) ρ p (setR ρ cwQ5 1) p 1 [] := by
      have h := Runs.inc (w := w) cwQ5 ρ p; rw [hf5] at h; exact h
    have hIf : ArrRuns w (.base (ifE e (.inc cwQ1) (.inc cwQ5)))
        ρ p A (setR ρ cwQ5 1) p A (cb B e.cc e.dd + (6 * B + 6 + 1)) [] :=
      ArrRuns.of_base A (ifE_spec (w := w) B e (.inc cwQ1) (.inc cwQ5)
        ρ (setR ρ cwQ5 1) p p 1 [] (hc _ (by decide)) hc.tz
        (hg.out _ (by decide) _ tmps_sub) hg.2 hAll
        (fun h0 => absurd h0 hz) (fun _ => hInc))
    obtain ⟨c_, hc_, he_⟩ := hNZ hz
    have hWT : ArrRuns w (.whileDec cwQ1 sZ) (setR ρ cwQ5 1) p A (setR ρ cwQ5 1) p A 2 [] :=
      ⟨2, Nat.le_refl _, ArrExec.whileDecZ (by simp (disch := decide) only [setR_other, hf1])⟩
    have hWF : ArrRuns w (.whileDec cwQ5 sNZ) (setR ρ cwQ5 1) p A ρ' p' A' (C + 5) o := by
      refine ⟨2 + c_ + 1 + 2, by omega, ?_⟩
      have hst : setR (setR ρ cwQ5 1) cwQ5 0 = ρ := by rw [setR_setR, setR_of_eq ρ cwQ5 0 hf5]
      have hbr : ArrExec w sNZ (setR (setR ρ cwQ5 1) cwQ5 0) p A ρ' p' A' c_ o := by rwa [hst]
      simpa using ArrExec.whileDecS (r := cwQ5) (v := 0) (by simp [setR_same]) hbr (ArrExec.whileDecZ hf5')
    exact ArrRuns.out ((hIf.seq (hWT.seq hWF)).mono (by omega)) (by simp)

/-! ### Section 3d: `twLoadParents` (Load Deduplicated `parentsAt c t` into `twNP, twP0..twP2`) -/

/-- Expression that evaluates to `0` iff `ρ r = k`. -/
def twEqC (r : Rg) (k : Nat) : Ex NR :=
  .add (.sub (.reg r) (.const k)) (.sub (.const k) (.reg r))

/-- Encode a list of ≤ 3 parent steps into `(len, p0+1|0, p1+1|0, p2+1|0)`. -/
def parentsEnc (ps : List Nat) : Nat × Nat × Nat × Nat :=
  (ps.length, (ps[0]?.map (· + 1)).getD 0, (ps[1]?.map (· + 1)).getD 0, (ps[2]?.map (· + 1)).getD 0)

/-- Insert nonzero encoded parent `rVal` (holding `p + 1` or `0`) into `(twNP, twP0, twP1, twP2)`
    if not already equal to `twP0` or `twP1`. Pure register `Stmt NR`. -/
def twPushParent (rVal : Rg) : Stmt NR :=
  ifE (.reg rVal) .skip
    (ifE (cwDiff rVal twP0) .skip
      (ifE (cwDiff rVal twP1) .skip
        (.seq
          (ifE (.reg twNP) (setE twP0 (.reg rVal))
            (ifE (twEqC twNP 1) (setE twP1 (.reg rVal))
              (setE twP2 (.reg rVal))))
          (.inc twNP))))

private theorem twPushParent_spec {w : List OutSym} (B : Nat) (rVal : Rg)
    (hV : rVal ∉ scratch)
    (hVne : rVal ≠ twNP ∧ rVal ≠ twP0 ∧ rVal ≠ twP1 ∧ rVal ≠ twP2)
    (σ : Regs NR) (p : Nat) (hc : Clean σ)
    (ps : List Nat) (hlen : ps.length ≤ 2) (hple : ∀ x ∈ ps, x + 1 ≤ B)
    (hEnc : σ twNP = (parentsEnc ps).1 ∧ σ twP0 = (parentsEnc ps).2.1 ∧
            σ twP1 = (parentsEnc ps).2.2.1 ∧ σ twP2 = (parentsEnc ps).2.2.2)
    (o : Option Nat) (hoVal : σ rVal = ownerEnc o) (hoLe : ownerEnc o ≤ B)
    (hB : 10 ≤ B) :
    let ps' := addParent ps o
    Runs w (twPushParent rVal) σ p
      (setR (setR (setR (setR σ twNP (parentsEnc ps').1) twP0 (parentsEnc ps').2.1)
        twP1 (parentsEnc ps').2.2.1) twP2 (parentsEnc ps').2.2.2)
      p (cb B 1600 2) [] := by
  intro ps'
  have hGoodV : Good (.reg rVal) := ⟨fun r hr => by simp only [Ex.regs, List.mem_singleton] at hr; subst hr; exact hV, by simp [Ex.need]⟩
  have hGoodD0 : Good (cwDiff rVal twP0) := by
    refine ⟨fun r hr => ?_, by simp [cwDiff, Ex.need]⟩
    simp only [cwDiff, Ex.regs, List.mem_append, List.mem_singleton] at hr
    rcases hr with ((rfl | rfl) | (rfl | rfl)) <;> first | exact hV | decide
  have hGoodD1 : Good (cwDiff rVal twP1) := by
    refine ⟨fun r hr => ?_, by simp [cwDiff, Ex.need]⟩
    simp only [cwDiff, Ex.regs, List.mem_append, List.mem_singleton] at hr
    rcases hr with ((rfl | rfl) | (rfl | rfl)) <;> first | exact hV | decide
  have hNPle : σ twNP ≤ B := by rw [hEnc.1]; simp [parentsEnc]; omega
  have hP0le : σ twP0 ≤ B := by
    rw [hEnc.2.1]; simp only [parentsEnc]
    cases h0 : ps[0]? with
    | none => simp
    | some x => simp; exact hple x (List.mem_of_getElem? h0)
  have hP1le : σ twP1 ≤ B := by
    rw [hEnc.2.2.1]; simp only [parentsEnc]
    cases h1 : ps[1]? with
    | none => simp
    | some x => simp; exact hple x (List.mem_of_getElem? h1)
  have hP2z : σ twP2 = 0 := by
    rw [hEnc.2.2.2]; simp only [parentsEnc]
    have hnone : ps[2]? = none := List.getElem?_eq_none (by omega)
    simp [hnone]
  have hP2le : σ twP2 ≤ B := by omega
  -- Helper: when addParent ps o = ps, target state equals σ
  have hIdEq : ∀ (h : ps' = ps),
      setR (setR (setR (setR σ twNP (parentsEnc ps').1) twP0 (parentsEnc ps').2.1)
        twP1 (parentsEnc ps').2.2.1) twP2 (parentsEnc ps').2.2.2 = σ := by
    intro h; rw [h, ← hEnc.1, ← hEnc.2.1, ← hEnc.2.2.1, ← hEnc.2.2.2]
    funext r
    by_cases h1 : r = twP2; · subst h1; simp [setR_same]
    by_cases h2 : r = twP1; · subst h2; simp [setR_other _ _ h1, setR_same]
    by_cases h3 : r = twP0; · subst h3; simp [setR_other _ _ h1, setR_other _ _ h2, setR_same]
    by_cases h4 : r = twNP; · subst h4; simp [setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3, setR_same]
    simp [setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3, setR_other _ _ h4]
  let tgt := setR (setR (setR (setR σ twNP (parentsEnc ps').1) twP0 (parentsEnc ps').2.1)
    twP1 (parentsEnc ps').2.2.1) twP2 (parentsEnc ps').2.2.2
  have h1 := ifE_spec (w := w) B (.reg rVal) .skip
    (ifE (cwDiff rVal twP0) .skip
      (ifE (cwDiff rVal twP1) .skip
        (.seq (ifE (.reg twNP) (setE twP0 (.reg rVal))
          (ifE (twEqC twNP 1) (setE twP1 (.reg rVal)) (setE twP2 (.reg rVal)))) (.inc twNP))))
    σ tgt p p (cb B 1300 2) []
    (hc _ (by decide)) hc.tz (hGoodV.out _ (by decide) _ tmps_sub) hGoodV.2
    (by simp [Ex.AllLe, hoVal]; exact hoLe)
    (fun hv0 => by
      simp only [Ex.eval, hoVal] at hv0
      have hoNone : o = none := by cases o with | none => rfl | some x => simp [ownerEnc] at hv0
      have hpsEq : ps' = ps := by simp [ps', hoNone, addParent]
      rw [show tgt = σ from hIdEq hpsEq]
      exact (Runs.skip σ p).mono (Nat.le_trans (by decide) (le_cb B 1300 2)))
    (fun hvne => by
      simp only [Ex.eval, hoVal] at hvne
      cases o with
      | none => simp [ownerEnc] at hvne
      | some s =>
        simp only [ownerEnc] at hvne hoVal hoLe
        have h2 := ifE_spec (w := w) B (cwDiff rVal twP0) .skip
          (ifE (cwDiff rVal twP1) .skip
            (.seq (ifE (.reg twNP) (setE twP0 (.reg rVal))
              (ifE (twEqC twNP 1) (setE twP1 (.reg rVal)) (setE twP2 (.reg rVal)))) (.inc twNP)))
          σ tgt p p (cb B 1000 2) []
          (hc _ (by decide)) hc.tz (hGoodD0.out _ (by decide) _ tmps_sub) hGoodD0.2
          (by simp only [cwDiff, Ex.AllLe, Ex.eval, hoVal]; repeat' constructor <;> omega)
          (fun hd0 => by
            simp only [cwDiff, Ex.eval, hoVal] at hd0
            have hP0eq : σ twP0 = s + 1 := by omega
            have hmem : s ∈ ps := by
              rw [hEnc.2.1] at hP0eq; simp only [parentsEnc] at hP0eq
              cases h0 : ps[0]? with
              | none => simp [h0] at hP0eq
              | some x =>
                simp [h0] at hP0eq; subst hP0eq
                exact List.mem_of_getElem? h0
            have hpsEq : ps' = ps := by simp [ps', addParent, hmem]
            rw [show tgt = σ from hIdEq hpsEq]
            exact (Runs.skip σ p).mono (Nat.le_trans (by decide) (le_cb B 1000 2)))
          (fun hd0ne => by
            simp only [cwDiff, Ex.eval, hoVal] at hd0ne
            have hP0ne : σ twP0 ≠ s + 1 := by omega
            have h3 := ifE_spec (w := w) B (cwDiff rVal twP1) .skip
              (.seq (ifE (.reg twNP) (setE twP0 (.reg rVal))
                (ifE (twEqC twNP 1) (setE twP1 (.reg rVal)) (setE twP2 (.reg rVal)))) (.inc twNP))
              σ tgt p p (cb B 700 2) []
              (hc _ (by decide)) hc.tz (hGoodD1.out _ (by decide) _ tmps_sub) hGoodD1.2
              (by simp only [cwDiff, Ex.AllLe, Ex.eval, hoVal]; repeat' constructor <;> omega)
              (fun hd1 => by
                simp only [cwDiff, Ex.eval, hoVal] at hd1
                have hP1eq : σ twP1 = s + 1 := by omega
                have hmem : s ∈ ps := by
                  rw [hEnc.2.2.1] at hP1eq; simp only [parentsEnc] at hP1eq
                  cases h1 : ps[1]? with
                  | none => simp [h1] at hP1eq
                  | some x =>
                    simp [h1] at hP1eq; subst hP1eq
                    exact List.mem_of_getElem? h1
                have hpsEq : ps' = ps := by simp [ps', addParent, hmem]
                rw [show tgt = σ from hIdEq hpsEq]
                exact (Runs.skip σ p).mono (Nat.le_trans (by decide) (le_cb B 700 2)))
              (fun hd1ne => by
                simp only [cwDiff, Ex.eval, hoVal] at hd1ne
                have hP1ne : σ twP1 ≠ s + 1 := by omega
                have hnotmem : s ∉ ps := by
                  intro hm
                  cases ps with
                  | nil => simp at hm
                  | cons a t =>
                    cases t with
                    | nil =>
                      simp only [List.mem_singleton] at hm; subst hm
                      rw [hEnc.2.1] at hP0ne; simp [parentsEnc] at hP0ne
                    | cons b t2 =>
                      cases t2 with
                      | nil =>
                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                        rcases hm with rfl | rfl
                        · rw [hEnc.2.1] at hP0ne; simp [parentsEnc] at hP0ne
                        · rw [hEnc.2.2.1] at hP1ne; simp [parentsEnc] at hP1ne
                      | cons _ _ => simp at hlen
                have hpsEq : ps' = ps ++ [s] := by simp [ps', addParent, hnotmem]
                -- Inner write to twP0 / twP1 / twP2 followed by inc twNP
                let σW := if σ twNP = 0 then setR σ twP0 (s + 1)
                          else if σ twNP = 1 then setR σ twP1 (s + 1)
                          else setR σ twP2 (s + 1)
                have hW := ifE_spec (w := w) B (.reg twNP) (setE twP0 (.reg rVal))
                  (ifE (twEqC twNP 1) (setE twP1 (.reg rVal)) (setE twP2 (.reg rVal)))
                  σ σW p p (cb B 450 2) []
                  (hc _ (by decide)) hc.tz (by decide) (by decide)
                  (by simp [Ex.AllLe, hNPle])
                  (fun hnp0 => by
                    simp only [Ex.eval] at hnp0
                    simp only [σW, hnp0, ↓reduceIte]
                    have hs := setE_spec (w := w) B twP0 (by decide) (.reg rVal) hGoodV σ p hc
                      (by simp [Ex.AllLe, hoVal]; exact hoLe) hP0le
                    rw [show (Ex.reg rVal).eval σ = s + 1 from hoVal] at hs
                    exact hs.mono (Nat.le_trans (cb_c (by simp [Ex.cc])) (cb_d (by simp [Ex.dd]))))
                  (fun hnpne => by
                    simp only [Ex.eval] at hnpne
                    simp only [σW, hnpne, ↓reduceIte]
                    have hW2 := ifE_spec (w := w) B (twEqC twNP 1) (setE twP1 (.reg rVal)) (setE twP2 (.reg rVal))
                      σ (if σ twNP = 1 then setR σ twP1 (s + 1) else setR σ twP2 (s + 1)) p p (cb B 200 2) []
                      (hc _ (by decide)) hc.tz (by decide) (by decide)
                      (by simp only [twEqC, Ex.AllLe, Ex.eval]; repeat' constructor <;> omega)
                      (fun hnp1 => by
                        simp only [twEqC, Ex.eval] at hnp1
                        have h1eq : σ twNP = 1 := by omega
                        simp only [h1eq, ↓reduceIte]
                        have hs := setE_spec (w := w) B twP1 (by decide) (.reg rVal) hGoodV σ p hc
                          (by simp [Ex.AllLe, hoVal]; exact hoLe) hP1le
                        rw [show (Ex.reg rVal).eval σ = s + 1 from hoVal] at hs
                        exact hs.mono (Nat.le_trans (cb_c (by simp [Ex.cc])) (cb_d (by simp [Ex.dd]))))
                      (fun hnp1ne => by
                        simp only [twEqC, Ex.eval] at hnp1ne
                        have h1ne : σ twNP ≠ 1 := by omega
                        simp only [h1ne, ↓reduceIte]
                        have hs := setE_spec (w := w) B twP2 (by decide) (.reg rVal) hGoodV σ p hc
                          (by simp [Ex.AllLe, hoVal]; exact hoLe) hP2le
                        rw [show (Ex.reg rVal).eval σ = s + 1 from hoVal] at hs
                        exact hs.mono (Nat.le_trans (cb_c (by simp [Ex.cc])) (cb_d (by simp [Ex.dd]))))
                    refine hW2.mono ?_
                    have ha : cb B (twEqC twNP 1).cc (twEqC twNP 1).dd ≤ cb B 200 2 :=
                      Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
                    have hb : 6 * B + 6 ≤ cb B 12 2 := Nat.le_trans (cb_lin 6 6 (Nat.le_refl B)) (cb_d (by decide))
                    have hsum : cb B 200 2 + (cb B 12 2 + cb B 200 2) ≤ cb B 450 2 := by
                      unfold cb; simp only [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by decide)
                    omega)
                have hInc := Runs.inc (w := w) twNP σW p
                have hFinalEq : setR σW twNP (σW twNP + 1) = tgt := by
                  cases ps with
                  | nil =>
                    have hnp0 : σ twNP = 0 := by rw [hEnc.1]; rfl
                    simp only [σW, hnp0, ↓reduceIte, tgt, hpsEq, parentsEnc, List.nil_append, List.length_singleton]
                    funext r
                    by_cases h1 : r = twNP; · subst h1; simp (disch := decide) only [setR_other, setR_same, hnp0]
                    by_cases h2 : r = twP2; · subst h2; simp (disch := decide) only [setR_other, setR_same, hP2z]; rfl
                    by_cases h3 : r = twP1; · subst h3; simp (disch := decide) only [setR_other, setR_same, hEnc.2.2.1, parentsEnc]; rfl
                    by_cases h4 : r = twP0; · subst h4; simp (disch := decide) only [setR_other, setR_same]; rfl
                    simp only [setR, h1, h2, h3, h4, ↓reduceIte]
                  | cons a t =>
                    cases t with
                    | nil =>
                      have hnp1 : σ twNP = 1 := by rw [hEnc.1]; rfl
                      simp only [σW, hnp1, show ¬(1 = 0) by decide, ↓reduceIte, tgt, hpsEq, parentsEnc]
                      funext r
                      by_cases h1 : r = twNP; · subst h1; simp (disch := decide) only [setR_other, setR_same, hnp1]; rfl
                      by_cases h2 : r = twP2; · subst h2; simp (disch := decide) only [setR_other, setR_same, hP2z]; rfl
                      by_cases h3 : r = twP1; · subst h3; simp (disch := decide) only [setR_other, setR_same]; rfl
                      by_cases h4 : r = twP0; · subst h4; simp (disch := decide) only [setR_other, setR_same, hEnc.2.1, parentsEnc]; rfl
                      simp only [setR, h1, h2, h3, h4, ↓reduceIte]
                    | cons b t2 =>
                      cases t2 with
                      | nil =>
                        have hnp2 : σ twNP = 2 := by rw [hEnc.1]; rfl
                        simp only [σW, hnp2, show ¬(2 = 0) by decide, show ¬(2 = 1) by decide, ↓reduceIte, tgt, hpsEq, parentsEnc]
                        funext r
                        by_cases h1 : r = twNP; · subst h1; simp (disch := decide) only [setR_other, setR_same, hnp2]; rfl
                        by_cases h2 : r = twP2; · subst h2; simp (disch := decide) only [setR_other, setR_same]; rfl
                        by_cases h3 : r = twP1; · subst h3; simp (disch := decide) only [setR_other, setR_same, hEnc.2.2.1, parentsEnc]; rfl
                        by_cases h4 : r = twP0; · subst h4; simp (disch := decide) only [setR_other, setR_same, hEnc.2.1, parentsEnc]; rfl
                        simp only [setR, h1, h2, h3, h4, ↓reduceIte]
                      | cons _ _ => simp at hlen
                rw [hFinalEq] at hInc
                refine ((hW.seq hInc).mono ?_).out (by simp)
                have ha : cb B (Ex.reg twNP).cc (Ex.reg twNP).dd ≤ cb B 40 2 :=
                  Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
                have hb : 6 * B + 6 ≤ cb B 12 2 := Nat.le_trans (cb_lin 6 6 (Nat.le_refl B)) (cb_d (by decide))
                have hc' : 1 ≤ cb B 1 2 := le_cb B 1 2
                have hsum : cb B 40 2 + (cb B 12 2 + cb B 450 2) + cb B 1 2 ≤ cb B 700 2 := by
                  unfold cb; simp only [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by decide)
                omega)
            refine h3.mono ?_
            have ha : cb B (cwDiff rVal twP1).cc (cwDiff rVal twP1).dd ≤ cb B 200 2 :=
              Nat.le_trans (cb_c (by simp [cwDiff, Ex.cc])) (cb_d (by simp [cwDiff, Ex.dd]))
            have hb : 6 * B + 6 ≤ cb B 12 2 := Nat.le_trans (cb_lin 6 6 (Nat.le_refl B)) (cb_d (by decide))
            have hsum : cb B 200 2 + (cb B 12 2 + cb B 700 2) ≤ cb B 1000 2 := by
              unfold cb; simp only [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by decide)
            omega)
        refine h2.mono ?_
        have ha : cb B (cwDiff rVal twP0).cc (cwDiff rVal twP0).dd ≤ cb B 200 2 :=
          Nat.le_trans (cb_c (by simp [cwDiff, Ex.cc])) (cb_d (by simp [cwDiff, Ex.dd]))
        have hb : 6 * B + 6 ≤ cb B 12 2 := Nat.le_trans (cb_lin 6 6 (Nat.le_refl B)) (cb_d (by decide))
        have hsum : cb B 200 2 + (cb B 12 2 + cb B 1000 2) ≤ cb B 1300 2 := by
          unfold cb; simp only [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by decide)
        omega)
  refine h1.mono ?_
  have ha : cb B (Ex.reg rVal).cc (Ex.reg rVal).dd ≤ cb B 40 2 :=
    Nat.le_trans (cb_c (by simp [Ex.cc])) (cb_d (by simp [Ex.dd]))
  have hb : 6 * B + 6 ≤ cb B 12 2 := Nat.le_trans (cb_lin 6 6 (Nat.le_refl B)) (cb_d (by decide))
  have hsum : cb B 40 2 + (cb B 12 2 + cb B 1300 2) ≤ cb B 1600 2 := by
    unfold cb; simp only [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by decide)
  omega

/-- Load the deduplicated `parentsAt c t` (for `t = ρ twT`) into `(twNP, twP0, twP1, twP2)`.
    Uses `twDW, twDO, twA` (start & end at 0) and `cwQ1..cwQ4` (start & end at 0). -/
def twLoadParents : ArrStmt NR :=
  .seq (.base twReadGate)
    (.seq (twLookupOwner twT twP0 twDW)
      (.seq (twIfEArr (twEqC twNP 1) (twLookupOwner twT twP1 twDO) (.base .skip))
        (.seq (twIfEArr (twEqC twNP 2) (.seq (twLookupOwner twT twP1 twDO) (twLookupOwner twT twP2 twA)) (.base .skip))
          (.seq (.base (.seq (clear twNP) (.seq (clear twP0) (.seq (clear twP1) (clear twP2)))))
            (.seq (.base (.seq (twPushParent twDW) (.seq (twPushParent twDO) (twPushParent twA))))
              (.base (.seq (clear twDW) (.seq (clear twDO) (clear twA)))))))))

private theorem twLoadParents_spec {n : Nat} (c : QuantumCircuit n) (B T : Nat)
    (σ : Regs NR) (p : Nat) (A : Arrs) (hc : Clean σ)
    (hOwn : OwnerArr c T A)
    (hM : σ rM = Mtw c) (hL : σ cwL = Ltw c)
    (hScan0 : σ rFL = 0 ∧ σ rG1 = 0 ∧ σ rG2 = 0 ∧ σ rG3 = 0 ∧
              σ cwQ1 = 0 ∧ σ cwQ2 = 0 ∧ σ cwQ3 = 0 ∧ σ cwQ4 = 0 ∧ σ cwQ5 = 0)
    (hOut0 : σ twNP = 0 ∧ σ twP0 = 0 ∧ σ twP1 = 0 ∧ σ twP2 = 0)
    (hTmp0 : σ twDW = 0 ∧ σ twDO = 0 ∧ σ twA = 0)
    (hp : p ≤ B) (htT : σ twT ≤ T) (htL : σ twT < Ltw c)
    (hB : 2 * ((T + 1) * Mtw c * (Ltw c + 1) + 2 * Mtw c + Ltw c + (encodeQuantumCircuit c).length + 20) ≤ B) :
    let ps := parentsAt c (σ twT)
    ArrRuns (encodeQuantumCircuit c) twLoadParents σ p A
      (setR (setR (setR (setR σ twNP (parentsEnc ps).1) twP0 (parentsEnc ps).2.1)
        twP1 (parentsEnc ps).2.2.1) twP2 (parentsEnc ps).2.2.2)
      (encodeQuantumCircuit c).length A (cb B 20000 3) [] := by
  intro ps
  set w := encodeQuantumCircuit c
  set t := σ twT
  have ht' : t < c.gates.length := htL
  generalize hg : c.gates[t] = g
  have hpsEq : ps = stepParents (ownerAt c t) g := by
    simp only [ps, parentsAt]; rw [show σ twT = t from rfl, List.getElem?_eq_getElem ht', hg]
  have hRead := ArrRuns.of_base A (twReadGate_spec c B σ p hc
    ⟨hScan0.1, hScan0.2.1, hScan0.2.2.1, hScan0.2.2.2.1, hScan0.2.2.2.2.1, hScan0.2.2.2.2.2.2.2.1⟩
    hOut0 hp htL (by unfold Mtw Ltw at hB; simp only [w] at hB; omega))
  have hRead : ArrRuns w (.base twReadGate) σ p A
      (setR (setR (setR (setR σ twNP (gateEnc g).1) twP0 (gateEnc g).2.1) twP1 (gateEnc g).2.2.1) twP2 (gateEnc g).2.2.2)
      w.length A (cb B 4500 3) [] := by rw [← hg]; exact hRead
  let e := gateEnc g
  let σ1 := setR (setR (setR (setR σ twNP e.1) twP0 e.2.1) twP1 e.2.2.1) twP2 e.2.2.2
  have hc1 : Clean σ1 := (((hc.setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _
  -- Helper: wires of g and their owners
  have hW0lt : e.2.1 < Mtw c := by cases g with | x a => exact a.isLt | cnot a _ _ => exact a.isLt | toffoli a _ _ _ _ => exact a.isLt | h a => exact a.isLt
  let o0 : Option Nat := ownerAt c t ⟨e.2.1, hW0lt⟩
  let o1 : Option Nat := match g with
    | .cnot _ b _ => ownerAt c t b
    | .toffoli _ b _ _ _ => ownerAt c t b
    | _ => none
  let o2 : Option Nat := match g with
    | .toffoli _ _ tgt _ _ => ownerAt c t tgt
    | _ => none
  have hStepPs : stepParents (ownerAt c t) g = addParent (addParent (addParent [] o0) o1) o2 := by
    cases g with
    | x a => simp [stepParents, gateWires, o0, o1, o2, e, gateEnc, addParent]
    | h a => simp [stepParents, gateWires, o0, o1, o2, e, gateEnc, addParent]
    | cnot a b _ => simp [stepParents, gateWires, o0, o1, o2, e, gateEnc, addParent]
    | toffoli a b tgt _ _ => simp [stepParents, gateWires, o0, o1, o2, e, gateEnc, addParent]
  have hLook0 := twLookupOwner_spec c B T twT twP0 twDW (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) σ1 w.length A hc1 hOwn
    (by simp (disch := decide) only [σ1, setR_other, hM])
    (by simp (disch := decide) only [σ1, setR_other, hL])
    (by simp (disch := decide) only [σ1, setR_other, hScan0.2.2.2.2.2.1])
    (by simp (disch := decide) only [σ1, setR_other, hScan0.2.2.2.2.2.2.1])
    (by simp (disch := decide) only [σ1, setR_other, hScan0.2.2.2.2.2.2.2])
    (by simp (disch := decide) only [σ1, setR_other, hTmp0.1])
    (by simp (disch := decide) only [σ1, setR_other]; exact htT)
    (by simp (disch := decide) only [σ1, setR_other]; omega)
    (by simp (disch := decide) only [σ1, setR_other, setR_same]; exact hW0lt)
    (by omega)
  have hLook0Eq : ownerEnc (ownerAt c (σ1 twT) ⟨σ1 twP0, by simp (disch := decide) only [σ1, setR_other, setR_same]; exact hW0lt⟩) = ownerEnc o0 := by
    have h1 : σ1 twT = t := by simp (disch := decide) only [σ1, setR_other, t]
    have h2 : σ1 twP0 = e.2.1 := by simp (disch := decide) only [σ1, setR_other, setR_same]
    simp [o0, h1, h2]
  rw [hLook0Eq] at hLook0
  let σ2 := setR σ1 twDW (ownerEnc o0)
  have hc2 : Clean σ2 := hc1.setR _ (by decide) _
  -- Step 3: if twNP = 1 then lookup twP1 into twDO
  let o1_cnot : Option Nat := match g with | .cnot _ b _ => ownerAt c t b | _ => none
  let σ3 := setR σ2 twDO (ownerEnc o1_cnot)
  have hIf1 : ArrRuns w (twIfEArr (twEqC twNP 1) (twLookupOwner twT twP1 twDO) (.base .skip))
      σ2 w.length A σ3 w.length A (cb B 2500 3) [] := by
    have hσ2NP : σ2 twNP = e.1 := by simp (disch := decide) only [σ2, σ1, setR_other, setR_same]
    have hB_eq : (twEqC twNP 1).AllLe σ2 B := by
      have he1 : e.1 ≤ 3 := by cases g <;> simp [e, gateEnc]
      simp only [twEqC, Ex.AllLe, Ex.eval, hσ2NP]; repeat' constructor <;> omega
    refine (twIfEArr_spec (w := w) B (cb B 2000 3) (twEqC twNP 1) (twLookupOwner twT twP1 twDO) (.base .skip)
      σ2 σ3 w.length w.length A A [] hc2 (by decide) hB_eq
      (by simp (disch := decide) only [σ2, σ1, setR_other, hScan0.2.2.2.2.1])
      (by simp (disch := decide) only [σ2, σ1, setR_other, hScan0.2.2.2.2.2.2.2.2])
      (by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hScan0.2.2.2.2.1])
      (by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hScan0.2.2.2.2.2.2.2.2]) ?_ ?_).mono ?_
    · intro h0
      simp only [twEqC, Ex.eval, hσ2NP] at h0
      have he1 : e.1 = 1 := by omega
      cases g with
      | x _ | toffoli _ _ _ _ _ | h _ => simp [e, gateEnc] at he1
      | cnot a b _ =>
        have hLook1 := twLookupOwner_spec c B T twT twP1 twDO (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) σ2 w.length A hc2 hOwn
          (by simp (disch := decide) only [σ2, σ1, setR_other, hM])
          (by simp (disch := decide) only [σ2, σ1, setR_other, hL])
          (by simp (disch := decide) only [σ2, σ1, setR_other, hScan0.2.2.2.2.2.1])
          (by simp (disch := decide) only [σ2, σ1, setR_other, hScan0.2.2.2.2.2.2.1])
          (by simp (disch := decide) only [σ2, σ1, setR_other, hScan0.2.2.2.2.2.2.2.1])
          (by simp (disch := decide) only [σ2, σ1, setR_other, hTmp0.2.1])
          (by simp (disch := decide) only [σ2, σ1, setR_other]; exact htT)
          (by simp (disch := decide) only [σ2, σ1, setR_other]; omega)
          (by simp (disch := decide) only [σ2, σ1, setR_other, setR_same, e, gateEnc]; exact b.isLt)
          (by omega)
        have hEq1 : ownerEnc (ownerAt c (σ2 twT) ⟨σ2 twP1, by simp (disch := decide) only [σ2, σ1, setR_other, setR_same, e, gateEnc]; exact b.isLt⟩) = ownerEnc o1_cnot := by
          have h1 : σ2 twT = t := by simp (disch := decide) only [σ2, σ1, setR_other, t]
          have h2 : σ2 twP1 = b.val := by simp (disch := decide) only [σ2, σ1, setR_other, setR_same, e, gateEnc]
          simp [o1_cnot, h1, h2]
        rw [hEq1] at hLook1; exact hLook1
    · intro hne
      simp only [twEqC, Ex.eval, hσ2NP] at hne
      have he1 : e.1 ≠ 1 := by omega
      have hNone : o1_cnot = none := by cases g <;> simp [e, gateEnc, o1_cnot] at he1 ⊢
      have hEq3 : σ3 = σ2 := by
        simp only [σ3, hNone, ownerEnc]
        exact setR_of_eq _ _ _ (by simp (disch := decide) only [σ2, σ1, setR_other, hTmp0.2.1])
      rw [hEq3]
      exact ArrRuns.of_base A ((Runs.skip σ2 w.length).mono (Nat.le_trans (by decide) (le_cb B 2000 3)))
    · have ha : cb B (twEqC twNP 1).cc (twEqC twNP 1).dd ≤ cb B 200 3 :=
        Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
      have hb : 6 * B + 6 + 1 + 10 ≤ cb B 23 3 := Nat.le_trans (cb_lin 6 17 (Nat.le_refl B)) (cb_d (d := 1) (d' := 3) (by decide))
      have hsum : cb B 200 3 + cb B 23 3 + cb B 2000 3 ≤ cb B 2500 3 := by
        unfold cb; simp only [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by decide)
      omega
  have hc3 : Clean σ3 := hc2.setR _ (by decide) _
  -- Step 4: if twNP = 2 then lookup twP1 into twDO and twP2 into twA
  let σ4 := setR (setR (setR σ1 twDW (ownerEnc o0)) twDO (ownerEnc o1)) twA (ownerEnc o2)
  have hIf2 : ArrRuns w (twIfEArr (twEqC twNP 2) (.seq (twLookupOwner twT twP1 twDO) (twLookupOwner twT twP2 twA)) (.base .skip))
      σ3 w.length A σ4 w.length A (cb B 4500 3) [] := by
    have hσ3NP : σ3 twNP = e.1 := by simp (disch := decide) only [σ3, σ2, σ1, setR_other, setR_same]
    have hB_eq : (twEqC twNP 2).AllLe σ3 B := by
      have he1 : e.1 ≤ 3 := by cases g <;> simp [e, gateEnc]
      simp only [twEqC, Ex.AllLe, Ex.eval, hσ3NP]; repeat' constructor <;> omega
    refine (twIfEArr_spec (w := w) B (cb B 4000 3) (twEqC twNP 2) (.seq (twLookupOwner twT twP1 twDO) (twLookupOwner twT twP2 twA)) (.base .skip)
      σ3 σ4 w.length w.length A A [] hc3 (by decide) hB_eq
      (by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hScan0.2.2.2.2.1])
      (by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hScan0.2.2.2.2.2.2.2.2])
      (by simp (disch := decide) only [σ4, σ1, setR_other, hScan0.2.2.2.2.1])
      (by simp (disch := decide) only [σ4, σ1, setR_other, hScan0.2.2.2.2.2.2.2.2]) ?_ ?_).mono ?_
    · intro h0
      simp only [twEqC, Ex.eval, hσ3NP] at h0
      have he1 : e.1 = 2 := by omega
      cases g with
      | x _ | cnot _ _ _ | h _ => simp [e, gateEnc] at he1
      | toffoli a b tgt _ _ =>
        have hDO0 : σ3 twDO = 0 := by simp (disch := decide) only [σ3, o1_cnot, ownerEnc, setR_same]
        have hLook1 := twLookupOwner_spec c B T twT twP1 twDO (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) σ3 w.length A hc3 hOwn
          (by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hM])
          (by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hL])
          (by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hScan0.2.2.2.2.2.1])
          (by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hScan0.2.2.2.2.2.2.1])
          (by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hScan0.2.2.2.2.2.2.2])
          hDO0
          (by simp (disch := decide) only [σ3, σ2, σ1, setR_other]; exact htT)
          (by simp (disch := decide) only [σ3, σ2, σ1, setR_other]; omega)
          (by simp (disch := decide) only [σ3, σ2, σ1, setR_other, setR_same, e, gateEnc]; exact b.isLt)
          (by omega)
        have hEq1 : ownerEnc (ownerAt c (σ3 twT) ⟨σ3 twP1, by simp (disch := decide) only [σ3, σ2, σ1, setR_other, setR_same, e, gateEnc]; exact b.isLt⟩) = ownerEnc o1 := by
          have h1 : σ3 twT = t := by simp (disch := decide) only [σ3, σ2, σ1, setR_other, t]
          have h2 : σ3 twP1 = b.val := by simp (disch := decide) only [σ3, σ2, σ1, setR_other, setR_same, e, gateEnc]
          simp [o1, h1, h2]
        rw [hEq1] at hLook1
        let σ3b := setR σ3 twDO (ownerEnc o1)
        have hc3b : Clean σ3b := hc3.setR _ (by decide) _
        have hLook2 := twLookupOwner_spec c B T twT twP2 twA (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) σ3b w.length A hc3b hOwn
          (by simp (disch := decide) only [σ3b, σ3, σ2, σ1, setR_other, hM])
          (by simp (disch := decide) only [σ3b, σ3, σ2, σ1, setR_other, hL])
          (by simp (disch := decide) only [σ3b, σ3, σ2, σ1, setR_other, hScan0.2.2.2.2.2.1])
          (by simp (disch := decide) only [σ3b, σ3, σ2, σ1, setR_other, hScan0.2.2.2.2.2.2.1])
          (by simp (disch := decide) only [σ3b, σ3, σ2, σ1, setR_other, hScan0.2.2.2.2.2.2.2])
          (by simp (disch := decide) only [σ3b, σ3, σ2, σ1, setR_other, hTmp0.2.2])
          (by simp (disch := decide) only [σ3b, σ3, σ2, σ1, setR_other]; exact htT)
          (by simp (disch := decide) only [σ3b, σ3, σ2, σ1, setR_other]; omega)
          (by simp (disch := decide) only [σ3b, σ3, σ2, σ1, setR_other, setR_same, e, gateEnc]; exact tgt.isLt)
          (by omega)
        have hEq2 : ownerEnc (ownerAt c (σ3b twT) ⟨σ3b twP2, by simp (disch := decide) only [σ3b, σ3, σ2, σ1, setR_other, setR_same, e, gateEnc]; exact tgt.isLt⟩) = ownerEnc o2 := by
          have h1 : σ3b twT = t := by simp (disch := decide) only [σ3b, σ3, σ2, σ1, setR_other, t]
          have h2 : σ3b twP2 = tgt.val := by simp (disch := decide) only [σ3b, σ3, σ2, σ1, setR_other, setR_same, e, gateEnc]
          simp [o2, h1, h2]
        rw [hEq2] at hLook2
        have hEq4 : setR σ3b twA (ownerEnc o2) = σ4 := by
          simp only [σ3b, σ3, σ2, σ4, setR_setR]
        rw [hEq4] at hLook2
        exact ArrRuns.out ((hLook1.seq hLook2).mono (by
          unfold cb; simp only [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by decide))) (by simp)
    · intro hne
      simp only [twEqC, Ex.eval, hσ3NP] at hne
      have he1 : e.1 ≠ 2 := by omega
      have hEq1 : o1 = o1_cnot := by cases g <;> simp [e, gateEnc, o1, o1_cnot] at he1 ⊢
      have hNone2 : o2 = none := by cases g <;> simp [e, gateEnc, o2] at he1 ⊢
      have hEq4 : σ4 = σ3 := by
        simp only [σ4, σ3, σ2, hEq1, hNone2, ownerEnc]
        exact setR_of_eq _ _ _ (by simp (disch := decide) only [σ1, setR_other, hTmp0.2.2])
      rw [hEq4]
      exact ArrRuns.of_base A ((Runs.skip σ3 w.length).mono (Nat.le_trans (by decide) (le_cb B 4000 3)))
    · have ha : cb B (twEqC twNP 2).cc (twEqC twNP 2).dd ≤ cb B 200 3 :=
        Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
      have hb : 6 * B + 6 + 1 + 10 ≤ cb B 23 3 := Nat.le_trans (cb_lin 6 17 (Nat.le_refl B)) (cb_d (d := 1) (d' := 3) (by decide))
      have hsum : cb B 200 3 + cb B 23 3 + cb B 4000 3 ≤ cb B 4500 3 := by
        unfold cb; simp only [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by decide)
      omega
  -- Step 5: clear twNP, twP0, twP1, twP2
  let σ5 := setR (setR (setR σ twDW (ownerEnc o0)) twDO (ownerEnc o1)) twA (ownerEnc o2)
  have hClrOut : ArrRuns w (.base (.seq (clear twNP) (.seq (clear twP0) (.seq (clear twP1) (clear twP2)))))
      σ4 w.length A σ5 w.length A (cb B 40 3) [] := by
    have c1 := clear_spec (w := w) twNP σ4 w.length
    have c2 := clear_spec (w := w) twP0 (setR σ4 twNP 0) w.length
    have c3 := clear_spec (w := w) twP1 (setR (setR σ4 twNP 0) twP0 0) w.length
    have c4 := clear_spec (w := w) twP2 (setR (setR (setR σ4 twNP 0) twP0 0) twP1 0) w.length
    have hEq5 : setR (setR (setR (setR σ4 twNP 0) twP0 0) twP1 0) twP2 0 = σ5 := by
      funext r
      by_cases h1 : r = twP2; · subst h1; simp (disch := decide) only [σ5, setR_other, setR_same, hOut0.2.2.2]
      by_cases h2 : r = twP1; · subst h2; simp (disch := decide) only [σ5, setR_other, setR_same, hOut0.2.2.1]
      by_cases h3 : r = twP0; · subst h3; simp (disch := decide) only [σ5, setR_other, setR_same, hOut0.2.1]
      by_cases h4 : r = twNP; · subst h4; simp (disch := decide) only [σ5, setR_other, setR_same, hOut0.1]
      simp only [σ4, σ1, σ5, setR, h1, h2, h3, h4, ↓reduceIte]
    rw [hEq5] at c4
    have hv1 : σ4 twNP ≤ B := by
      have : e.1 ≤ 3 := by cases g <;> simp [e, gateEnc]
      simp (disch := decide) only [σ4, σ1, setR_other, setR_same]; omega
    have hv2 : setR σ4 twNP 0 twP0 ≤ B := by
      simp (disch := decide) only [σ4, σ1, setR_other, setR_same]; omega
    have hv3 : setR (setR σ4 twNP 0) twP0 0 twP1 ≤ B := by
      have : e.2.2.1 ≤ Mtw c := by cases g with | x _ | h _ => simp [e, gateEnc] | cnot _ b _ => exact Nat.le_of_lt b.isLt | toffoli _ b _ _ _ => exact Nat.le_of_lt b.isLt
      simp (disch := decide) only [σ4, σ1, setR_other, setR_same]; omega
    have hv4 : setR (setR (setR σ4 twNP 0) twP0 0) twP1 0 twP2 ≤ B := by
      have : e.2.2.2 ≤ Mtw c := by cases g with | x _ | h _ | cnot _ _ _ => simp [e, gateEnc] | toffoli _ _ tgt _ _ => exact Nat.le_of_lt tgt.isLt
      simp (disch := decide) only [σ4, σ1, setR_other, setR_same]; omega
    exact ArrRuns.of_base A (((c1.seq (c2.seq (c3.seq c4))).out (by simp)).mono (by
      have h1 : 6 * σ4 twNP + 2 ≤ cb B 8 3 := Nat.le_trans (cb_lin 6 2 hv1) (cb_d (d := 1) (d' := 3) (by decide))
      have h2 : 6 * setR σ4 twNP 0 twP0 + 2 ≤ cb B 8 3 := Nat.le_trans (cb_lin 6 2 hv2) (cb_d (d := 1) (d' := 3) (by decide))
      have h3 : 6 * setR (setR σ4 twNP 0) twP0 0 twP1 + 2 ≤ cb B 8 3 := Nat.le_trans (cb_lin 6 2 hv3) (cb_d (d := 1) (d' := 3) (by decide))
      have h4 : 6 * setR (setR (setR σ4 twNP 0) twP0 0) twP1 0 twP2 + 2 ≤ cb B 8 3 := Nat.le_trans (cb_lin 6 2 hv4) (cb_d (d := 1) (d' := 3) (by decide))
      have hsum : cb B 8 3 + (cb B 8 3 + (cb B 8 3 + cb B 8 3)) ≤ cb B 40 3 := by
        unfold cb; simp only [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by decide)
      omega))
  -- Step 6: push twDW, twDO, twA into (twNP, twP0, twP1, twP2)
  have hc5 : Clean σ5 := ((hc.setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _
  have ho0le : ownerEnc o0 ≤ B := by
    cases ho : o0 with
    | none => simp [ownerEnc]
    | some s =>
      have := ownerAt_lt c t ⟨e.2.1, hW0lt⟩ s ho
      simp [ownerEnc]; omega
  have ho1le : ownerEnc o1 ≤ B := by
    cases ho : o1 with
    | none => simp [ownerEnc]
    | some s =>
      have hs : s < t := by
        cases g with
        | x _ | h _ => simp [o1] at ho
        | cnot _ b _ => exact ownerAt_lt c t b s ho
        | toffoli _ b _ _ _ => exact ownerAt_lt c t b s ho
      simp [ownerEnc]; omega
  have ho2le : ownerEnc o2 ≤ B := by
    cases ho : o2 with
    | none => simp [ownerEnc]
    | some s =>
      have hs : s < t := by
        cases g with
        | x _ | h _ | cnot _ _ _ => simp [o2] at ho
        | toffoli _ _ tgt _ _ => exact ownerAt_lt c t tgt s ho
      simp [ownerEnc]; omega
  let ps1 := addParent [] o0
  let ps2 := addParent ps1 o1
  let ps3 := addParent ps2 o2
  have hPush0 := twPushParent_spec (w := w) B twDW (by decide) (by decide) σ5 w.length hc5
    [] (by decide) (by intro x hx; simp at hx)
    ⟨by simp (disch := decide) only [σ5, setR_other, hOut0.1, parentsEnc]; rfl,
     by simp (disch := decide) only [σ5, setR_other, hOut0.2.1, parentsEnc]; rfl,
     by simp (disch := decide) only [σ5, setR_other, hOut0.2.2.1, parentsEnc]; rfl,
     by simp (disch := decide) only [σ5, setR_other, hOut0.2.2.2, parentsEnc]; rfl⟩
    o0 (by simp (disch := decide) only [σ5, setR_other, setR_same]) ho0le (by omega)
  let σ6 := setR (setR (setR (setR σ5 twNP (parentsEnc ps1).1) twP0 (parentsEnc ps1).2.1)
    twP1 (parentsEnc ps1).2.2.1) twP2 (parentsEnc ps1).2.2.2
  have hc6 : Clean σ6 := (((hc5.setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _
  have hps1len : ps1.length ≤ 1 := by have := addParent_length_le [] o0; simp at this; exact this
  have hps1le : ∀ x ∈ ps1, x + 1 ≤ B := by
    intro x hx; cases ho : o0 with
    | none => simp [ps1, ho, addParent] at hx
    | some s => simp [ps1, ho, addParent] at hx; subst hx; simp [ho, ownerEnc] at ho0le; exact ho0le
  have hPush1 := twPushParent_spec (w := w) B twDO (by decide) (by decide) σ6 w.length hc6
    ps1 (by omega) hps1le
    ⟨by simp (disch := decide) only [σ6, setR_other, setR_same],
     by simp (disch := decide) only [σ6, setR_other, setR_same],
     by simp (disch := decide) only [σ6, setR_other, setR_same],
     by simp (disch := decide) only [σ6, setR_same]⟩
    o1 (by simp (disch := decide) only [σ6, σ5, setR_other, setR_same]) ho1le (by omega)
  let σ7 := setR (setR (setR (setR σ6 twNP (parentsEnc ps2).1) twP0 (parentsEnc ps2).2.1)
    twP1 (parentsEnc ps2).2.2.1) twP2 (parentsEnc ps2).2.2.2
  have hc7 : Clean σ7 := (((hc6.setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _
  have hps2len : ps2.length ≤ 2 := by change (addParent ps1 o1).length ≤ 2; have := addParent_length_le ps1 o1; omega
  have hps2le : ∀ x ∈ ps2, x + 1 ≤ B := by
    intro x hx; cases ho : o1 with
    | none => simp [ps2, ho, addParent] at hx; exact hps1le x hx
    | some s =>
      simp only [ps2, ho, addParent] at hx
      split at hx
      · exact hps1le x hx
      · simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hps1le x hx
        · simp [ho, ownerEnc] at ho1le; exact ho1le
  have hPush2 := twPushParent_spec (w := w) B twA (by decide) (by decide) σ7 w.length hc7
    ps2 hps2len hps2le
    ⟨by simp (disch := decide) only [σ7, setR_other, setR_same],
     by simp (disch := decide) only [σ7, setR_other, setR_same],
     by simp (disch := decide) only [σ7, setR_other, setR_same],
     by simp (disch := decide) only [σ7, setR_same]⟩
    o2 (by simp (disch := decide) only [σ7, σ6, σ5, setR_other, setR_same]) ho2le (by omega)
  let σ8 := setR (setR (setR (setR σ7 twNP (parentsEnc ps3).1) twP0 (parentsEnc ps3).2.1)
    twP1 (parentsEnc ps3).2.2.1) twP2 (parentsEnc ps3).2.2.2
  -- Step 7: clear twDW, twDO, twA
  have hClrTmp : ArrRuns w (.base (.seq (clear twDW) (.seq (clear twDO) (clear twA))))
      σ8 w.length A
      (setR (setR (setR (setR σ twNP (parentsEnc ps).1) twP0 (parentsEnc ps).2.1)
        twP1 (parentsEnc ps).2.2.1) twP2 (parentsEnc ps).2.2.2)
      w.length A (cb B 30 3) [] := by
    have c1 := clear_spec (w := w) twDW σ8 w.length
    have c2 := clear_spec (w := w) twDO (setR σ8 twDW 0) w.length
    have c3 := clear_spec (w := w) twA (setR (setR σ8 twDW 0) twDO 0) w.length
    have hps3Eq : ps3 = ps := by rw [hpsEq, hStepPs]
    have hEqFinal : setR (setR (setR σ8 twDW 0) twDO 0) twA 0 =
        setR (setR (setR (setR σ twNP (parentsEnc ps).1) twP0 (parentsEnc ps).2.1)
          twP1 (parentsEnc ps).2.2.1) twP2 (parentsEnc ps).2.2.2 := by
      rw [← hps3Eq]
      funext r
      by_cases h1 : r = twA; · subst h1; simp (disch := decide) only [setR_other, setR_same, hTmp0.2.2]
      by_cases h2 : r = twDO; · subst h2; simp (disch := decide) only [setR_other, setR_same, hTmp0.2.1]
      by_cases h3 : r = twDW; · subst h3; simp (disch := decide) only [setR_other, setR_same, hTmp0.1]
      by_cases h4 : r = twP2; · subst h4; simp (disch := decide) only [σ8, setR_other, setR_same]
      by_cases h5 : r = twP1; · subst h5; simp (disch := decide) only [σ8, setR_other, setR_same]
      by_cases h6 : r = twP0; · subst h6; simp (disch := decide) only [σ8, setR_other, setR_same]
      by_cases h7 : r = twNP; · subst h7; simp (disch := decide) only [σ8, setR_other, setR_same]
      simp only [σ8, σ7, σ6, σ5, setR, h1, h2, h3, h4, h5, h6, h7, ↓reduceIte]
    rw [hEqFinal] at c3
    have hv1 : σ8 twDW ≤ B := by simp (disch := decide) only [σ8, σ7, σ6, σ5, setR_other, setR_same]; exact ho0le
    have hv2 : setR σ8 twDW 0 twDO ≤ B := by simp (disch := decide) only [σ8, σ7, σ6, σ5, setR_other, setR_same]; exact ho1le
    have hv3 : setR (setR σ8 twDW 0) twDO 0 twA ≤ B := by simp (disch := decide) only [σ8, σ7, σ6, σ5, setR_other, setR_same]; exact ho2le
    exact ArrRuns.of_base A (((c1.seq (c2.seq c3)).out (by simp)).mono (by
      have h1 : 6 * σ8 twDW + 2 ≤ cb B 8 3 := Nat.le_trans (cb_lin 6 2 hv1) (cb_d (d := 1) (d' := 3) (by decide))
      have h2 : 6 * setR σ8 twDW 0 twDO + 2 ≤ cb B 8 3 := Nat.le_trans (cb_lin 6 2 hv2) (cb_d (d := 1) (d' := 3) (by decide))
      have h3 : 6 * setR (setR σ8 twDW 0) twDO 0 twA + 2 ≤ cb B 8 3 := Nat.le_trans (cb_lin 6 2 hv3) (cb_d (d := 1) (d' := 3) (by decide))
      have hsum : cb B 8 3 + (cb B 8 3 + cb B 8 3) ≤ cb B 30 3 := by
        unfold cb; simp only [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by decide)
      omega))
  have hPushAll := ArrRuns.of_base A ((hPush0.seq (hPush1.seq hPush2)).out (out' := []) (by simp))
  refine ArrRuns.out ((hRead.seq (hLook0.seq (hIf1.seq (hIf2.seq (hClrOut.seq (hPushAll.seq hClrTmp)))))).mono ?_) (by simp)
  have hp1 : cb B 1600 2 ≤ cb B 1600 3 := cb_d (by decide)
  have hsum : cb B 4500 3 + (cb B 2000 3 + (cb B 2500 3 + (cb B 4500 3 +
      (cb B 40 3 + ((cb B 1600 3 + (cb B 1600 3 + cb B 1600 3)) + cb B 30 3))))) ≤ cb B 20000 3 := by
    unfold cb; simp only [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by decide)
  omega

/-! ### 3d. Bit-Array Helpers, `SubtreeArr`, and `twSetup` -/

/-- Index into `arr 1`: `twSubIdx c t s = t * Ltw c + s` encodes `inSubtree c t s`. -/
def twSubIdx {n : Nat} (c : QuantumCircuit n) (t s : Nat) : Nat :=
  t * Ltw c + s

/-- `arr 1` encodes `inSubtree c t s` for all `t < T, s < Ltw c`, and is `false` for `t ≥ T`. -/
def SubtreeArr {n : Nat} (c : QuantumCircuit n) (T : Nat) (A : Arrs) : Prop :=
  (∀ t < T, ∀ s < Ltw c, A 1 (twSubIdx c t s) = inSubtree c t s) ∧
  (∀ t, T ≤ t → ∀ s < Ltw c, A 1 (twSubIdx c t s) = false)

theorem twSubIdx_inj {n : Nat} (c : QuantumCircuit n) {t1 t2 s1 s2 : Nat}
    (hs1 : s1 < Ltw c) (hs2 : s2 < Ltw c)
    (h : twSubIdx c t1 s1 = twSubIdx c t2 s2) : t1 = t2 ∧ s1 = s2 := by
  unfold twSubIdx at h
  have hL : 0 < Ltw c := by omega
  have hs : s1 = s2 := by
    have h1 := congrArg (· % Ltw c) h
    simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hs1, Nat.mod_eq_of_lt hs2] at h1
    exact h1
  have ht : t1 = t2 := by
    rw [hs] at h; exact Nat.eq_of_mul_eq_mul_right hL (by omega)
  exact ⟨ht, hs⟩

/-- Set bit `eIdx` of bit-array `arr`, using `cwQ1` (starts & ends at 0). -/
def twSetBitEx (arr : Fin 2) (eIdx : Ex NR) : ArrStmt NR :=
  .seq (.base (setE cwQ1 eIdx)) (.seq (.setBit arr cwQ1) (.base (clear cwQ1)))

private theorem twSetBitEx_spec {w : List OutSym} (B : Nat) (arr : Fin 2)
    (eIdx : Ex NR) (hSm : Good eIdx)
    (σ : Regs NR) (p : Nat) (A : Arrs) (hc : Clean σ)
    (hQ1 : σ cwQ1 = 0) (hAll : eIdx.AllLe σ B)
    (hcc : eIdx.cc + 20 ≤ 600 ∧ eIdx.dd ≤ 2) :
    ArrRuns w (twSetBitEx arr eIdx) σ p A σ p (setArr A arr (eIdx.eval σ)) (cb B 1000 2) [] := by
  have h1 := ArrRuns.of_base A (setE_to (w := w) B cwQ1 (by decide) eIdx hSm σ p hc hAll hQ1
    (eIdx.eval σ) rfl hcc)
  let σ1 := setR σ cwQ1 (eIdx.eval σ)
  have h2 := ArrRuns.setBit (w := w) arr cwQ1 σ1 p A
  have h2Eq : σ1 cwQ1 = eIdx.eval σ := by simp [σ1, setR_same]
  rw [h2Eq] at h2
  have h3 := ArrRuns.of_base (setArr A arr (eIdx.eval σ)) (clear_spec (w := w) cwQ1 σ1 p)
  have h3Eq : setR σ1 cwQ1 0 = σ := by
    funext r; by_cases h : r = cwQ1
    · subst h; simp [setR_same, hQ1]
    · simp [σ1, setR_other _ _ h]
  rw [h3Eq] at h3
  have hv : eIdx.eval σ ≤ B := Ex.eval_le eIdx hAll
  refine ArrRuns.out ((h1.seq (h2.seq h3)).mono ?_) (by simp)
  have ha : 2 * eIdx.eval σ + 3 ≤ cb B 5 2 :=
    Nat.le_trans (cb_lin 2 3 hv) (cb_d (d := 1) (d' := 2) (by decide))
  have hb : 6 * σ1 cwQ1 + 2 ≤ cb B 8 2 := by
    rw [h2Eq]; exact Nat.le_trans (cb_lin 6 2 hv) (cb_d (d := 1) (d' := 2) (by decide))
  unfold cb at *; omega

/-- Branch on bit `eIdx` of bit-array `arr`, using `cwQ1` (starts & ends at 0). -/
def twTestBitEx (arr : Fin 2) (eIdx : Ex NR) (sT sF : ArrStmt NR) : ArrStmt NR :=
  .seq (.base (setE cwQ1 eIdx))
    (.ifBit arr cwQ1 (.seq (.base (clear cwQ1)) sT) (.seq (.base (clear cwQ1)) sF))

private theorem twTestBitEx_spec {w : List OutSym} (B C : Nat) (arr : Fin 2)
    (eIdx : Ex NR) (hSm : Good eIdx) (sT sF : ArrStmt NR)
    (σ σ' : Regs NR) (p p' : Nat) (A A' : Arrs) (out : List OutSym) (hc : Clean σ)
    (hQ1 : σ cwQ1 = 0) (hAll : eIdx.AllLe σ B)
    (hcc : eIdx.cc + 20 ≤ 600 ∧ eIdx.dd ≤ 2)
    (hT : A arr (eIdx.eval σ) = true → ArrRuns w sT σ p A σ' p' A' C out)
    (hF : A arr (eIdx.eval σ) = false → ArrRuns w sF σ p A σ' p' A' C out) :
    ArrRuns w (twTestBitEx arr eIdx sT sF) σ p A σ' p' A' (C + cb B 1000 2) out := by
  have h1 := ArrRuns.of_base A (setE_to (w := w) B cwQ1 (by decide) eIdx hSm σ p hc hAll hQ1
    (eIdx.eval σ) rfl hcc)
  let σ1 := setR σ cwQ1 (eIdx.eval σ)
  have h1Eq : σ1 cwQ1 = eIdx.eval σ := by simp [σ1, setR_same]
  have hClrEq : setR σ1 cwQ1 0 = σ := by
    funext r; by_cases h : r = cwQ1
    · subst h; simp [setR_same, hQ1]
    · simp [σ1, setR_other _ _ h]
  have hv : eIdx.eval σ ≤ B := Ex.eval_le eIdx hAll
  have hClr := ArrRuns.of_base A (clear_spec (w := w) cwQ1 σ1 p)
  rw [hClrEq] at hClr
  have hBr : ArrRuns w (.ifBit arr cwQ1 (.seq (.base (clear cwQ1)) sT) (.seq (.base (clear cwQ1)) sF))
      σ1 p A σ' p' A' (2 * eIdx.eval σ + 4 + (6 * eIdx.eval σ + 2 + C)) out := by
    cases hb : A arr (eIdx.eval σ) with
    | true =>
      have hrun := ArrRuns.out (hClr.seq (hT hb)) (by simp : [] ++ out = out)
      rw [h1Eq] at hrun
      have := ArrRuns.ifBitT arr cwQ1 (.seq (.base (clear cwQ1)) sT) (.seq (.base (clear cwQ1)) sF) (by rw [h1Eq]; exact hb) hrun
      rw [h1Eq] at this; exact this.mono (by omega)
    | false =>
      have hrun := ArrRuns.out (hClr.seq (hF hb)) (by simp : [] ++ out = out)
      rw [h1Eq] at hrun
      have := ArrRuns.ifBitF arr cwQ1 (.seq (.base (clear cwQ1)) sT) (.seq (.base (clear cwQ1)) sF) (by rw [h1Eq]; exact hb) hrun
      rw [h1Eq] at this; exact this
  refine ArrRuns.out ((h1.seq hBr).mono ?_) (by simp : [] ++ out = out)
  have ha : 2 * eIdx.eval σ + 4 + (6 * eIdx.eval σ + 2) ≤ cb B 20 2 := by
    have h86 := Nat.le_trans (cb_lin 8 6 hv) (Nat.le_trans (cb_c (c' := 20) (by decide)) (cb_d (d := 1) (d' := 2) (by decide)))
    omega
  unfold cb at *; omega

private def twBase0 {n : Nat} (c : QuantumCircuit n) : Regs NR :=
  setR (setR (setR (setR (setR (init0 n) rANC c.ancillas) rOQ c.output.val) rM (Mtw c)) cwL (Ltw c)) rH (Htw c)

private theorem twReadHdr_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (hB : 20 * (n + c.ancillas + Atw c + (Ltw c + 1) * Mtw c * (Ltw c + 1) + (encodeQuantumCircuit c).length + 100) ≤ B) :
    let w := encodeQuantumCircuit c
    Runs w cwReadHdr (init0 n) w.length (twBase0 c) w.length (cb B 6000 3) [] := by
  intro w
  have hc0 : Clean (init0 n) := fun s hs => by
    unfold init0
    have : s.val ≠ 0 := by intro e; have : s = rN := Fin.ext e; rw [this] at hs; revert hs; decide
    simp [this]
  have hz0 : ∀ r : Rg, r ≠ rN → init0 n r = 0 := fun r hr => by
    unfold init0; have : r.val ≠ 0 := fun e => hr (Fin.ext e); simp [this]
  have r0 := Runs.rewind (w := w) (init0 n) w.length
  have r1 := readN_spec (w := w) B rANC (by decide) (init0 n) hc0 (hz0 rANC (by decide)) []
    (encodeNat c.output.val ++ .sep :: encodeQuantumGates c.gates) c.ancillas
    (by simp [w, encodeQuantumCircuit, encodeHeader]) (by omega)
  let p1 := (encodeNat c.ancillas ++ [OutSym.sep]).length
  rw [show ([] : List OutSym).length + (encodeNat c.ancillas).length + 1 = p1 by simp [p1]] at r1
  let ρ1 := setR (init0 n) rANC c.ancillas
  have hc1 : Clean ρ1 := hc0.setR rANC (by decide) _
  have r2 := readN_spec (w := w) B rOQ (by decide) ρ1 hc1
    (by simp (disch := decide) only [ρ1, setR_other]; exact hz0 rOQ (by decide))
    (encodeNat c.ancillas ++ [OutSym.sep]) (encodeQuantumGates c.gates) c.output.val
    (by simp [w, encodeQuantumCircuit, encodeHeader]) (by have := c.output.isLt; omega)
  let ph := (encodeHeader c.ancillas c.output.val).length
  rw [show p1 + (encodeNat c.output.val).length + 1 = ph by simp [ph, p1, encodeHeader]; omega] at r2
  let ρ2 := setR ρ1 rOQ c.output.val
  have hc2 : Clean ρ2 := hc1.setR rOQ (by decide) _
  have hSetM := setE_to (w := w) B rM (by decide) (.add (.reg rN) (.reg rANC)) (by decide) ρ2 ph hc2
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ2, ρ1, setR_other, setR_same]; unfold init0; simp; omega)
    (by simp (disch := decide) only [ρ2, ρ1, setR_other]; exact hz0 rM (by decide))
    (Mtw c) (by simp (disch := decide) only [Ex.eval, ρ2, ρ1, setR_other, setR_same]; rfl) (by decide)
  let ρ3 := setR ρ2 rM (Mtw c)
  have hc3 : Clean ρ3 := hc2.setR rM (by decide) _
  let St : Nat × Nat → Regs NR := fun st => setR (setR ρ3 cwL st.1) rH st.2
  let nx : QGate (n + c.ancillas) → Nat × Nat → Nat × Nat := fun g st =>
    match g with
    | .h _ => (st.1 + 1, st.2 + 1)
    | _ => (st.1 + 1, st.2)
  have hFold : ∀ (gs : List (QGate (n + c.ancillas))) (l h : Nat),
      scanFold nx gs (l, h) = (l + gs.length, h + hCount gs) := by
    intro gs; induction gs with
    | nil => intro l h; simp [scanFold, hCount]
    | cons g rest ih =>
      intro l h; cases g <;> (simp [scanFold, nx, hCount, ih]; omega)
  have hStC : ∀ st, Clean (St st) := fun st => (hc3.setR _ (by decide) _).setR _ (by decide) _
  have hSt0 : ∀ st, St st rFL = 0 ∧ St st rG1 = 0 ∧ St st rG2 = 0 ∧ St st rG3 = 0 := fun st =>
    ⟨by simp (disch := decide) only [St, ρ3, ρ2, ρ1, setR_other]; exact hz0 rFL (by decide),
     by simp (disch := decide) only [St, ρ3, ρ2, ρ1, setR_other]; exact hz0 rG1 (by decide),
     by simp (disch := decide) only [St, ρ3, ρ2, ρ1, setR_other]; exact hz0 rG2 (by decide),
     by simp (disch := decide) only [St, ρ3, ρ2, ρ1, setR_other]; exact hz0 rG3 (by decide)⟩
  have hScan := scan_spec (w := w) (m := n + c.ancillas) B 10 2 (by decide)
    (.inc cwL) (.inc cwL) (.inc cwL) (.seq (.inc cwL) (.inc rH))
    St nx (fun _ _ => []) hStC hSt0 (by omega) (fun _ _ => True)
    (fun _ _ _ _ => trivial)
    (fun _ st a p _ => by
      let τ := setR (setR (St st) rFL 1) rG3 a.val
      have h : Runs w (.inc cwL) τ p (setR τ cwL (τ cwL + 1)) p 1 [] := ⟨1, Nat.le_refl _, Exec.inc cwL τ p⟩
      have hEq : setR τ cwL (τ cwL + 1) = setR (setR (St (nx (.x a) st)) rFL 1) rG3 a.val := by
        funext u
        by_cases h3 : u = rG3; · subst h3; simp (disch := decide) only [τ, setR_other, setR_same]
        by_cases hf : u = rFL; · subst hf; simp (disch := decide) only [τ, setR_other, setR_same]
        by_cases hl : u = cwL; · subst hl; simp (disch := decide) only [τ, St, nx, setR_other, setR_same]
        by_cases hh : u = rH; · subst hh; simp (disch := decide) only [τ, St, nx, setR_other, setR_same]
        simp [τ, St, nx, setR_other _ _ h3, setR_other _ _ hf, setR_other _ _ hl, setR_other _ _ hh]
      rw [hEq] at h; exact h.mono (by have := Nat.one_le_pow 2 (B + 1) (by omega); unfold cb; omega))
    (fun _ st a b hne p _ => by
      let τ := setR (setR (setR (St st) rFL 1) rG1 a.val) rG3 b.val
      have h : Runs w (.inc cwL) τ p (setR τ cwL (τ cwL + 1)) p 1 [] := ⟨1, Nat.le_refl _, Exec.inc cwL τ p⟩
      have hEq : setR τ cwL (τ cwL + 1) = setR (setR (setR (St (nx (.cnot a b hne) st)) rFL 1) rG1 a.val) rG3 b.val := by
        funext u
        by_cases h3 : u = rG3; · subst h3; simp (disch := decide) only [τ, setR_other, setR_same]
        by_cases h1 : u = rG1; · subst h1; simp (disch := decide) only [τ, setR_other, setR_same]
        by_cases hf : u = rFL; · subst hf; simp (disch := decide) only [τ, setR_other, setR_same]
        by_cases hl : u = cwL; · subst hl; simp (disch := decide) only [τ, St, nx, setR_other, setR_same]
        by_cases hh : u = rH; · subst hh; simp (disch := decide) only [τ, St, nx, setR_other, setR_same]
        simp [τ, St, nx, setR_other _ _ h3, setR_other _ _ h1, setR_other _ _ hf, setR_other _ _ hl, setR_other _ _ hh]
      rw [hEq] at h; exact h.mono (by have := Nat.one_le_pow 2 (B + 1) (by omega); unfold cb; omega))
    (fun _ st a b d h12 h13 p _ => by
      let τ := setR (setR (setR (setR (St st) rFL 1) rG1 a.val) rG2 b.val) rG3 d.val
      have h : Runs w (.inc cwL) τ p (setR τ cwL (τ cwL + 1)) p 1 [] := ⟨1, Nat.le_refl _, Exec.inc cwL τ p⟩
      have hEq : setR τ cwL (τ cwL + 1) = setR (setR (setR (setR (St (nx (.toffoli a b d h12 h13) st)) rFL 1) rG1 a.val) rG2 b.val) rG3 d.val := by
        funext u
        by_cases h3 : u = rG3; · subst h3; simp (disch := decide) only [τ, setR_other, setR_same]
        by_cases h2 : u = rG2; · subst h2; simp (disch := decide) only [τ, setR_other, setR_same]
        by_cases h1 : u = rG1; · subst h1; simp (disch := decide) only [τ, setR_other, setR_same]
        by_cases hf : u = rFL; · subst hf; simp (disch := decide) only [τ, setR_other, setR_same]
        by_cases hl : u = cwL; · subst hl; simp (disch := decide) only [τ, St, nx, setR_other, setR_same]
        by_cases hh : u = rH; · subst hh; simp (disch := decide) only [τ, St, nx, setR_other, setR_same]
        simp [τ, St, nx, setR_other _ _ h3, setR_other _ _ h2, setR_other _ _ h1, setR_other _ _ hf, setR_other _ _ hl, setR_other _ _ hh]
      rw [hEq] at h; exact h.mono (by have := Nat.one_le_pow 2 (B + 1) (by omega); unfold cb; omega))
    (fun _ st a p _ => by
      let τ := setR (setR (St st) rFL 1) rG3 a.val
      have h1 : Runs w (.inc cwL) τ p (setR τ cwL (τ cwL + 1)) p 1 [] := ⟨1, Nat.le_refl _, Exec.inc cwL τ p⟩
      have h2 : Runs w (.inc rH) (setR τ cwL (τ cwL + 1)) p
          (setR (setR τ cwL (τ cwL + 1)) rH ((setR τ cwL (τ cwL + 1)) rH + 1)) p 1 [] :=
        ⟨1, Nat.le_refl _, Exec.inc rH _ p⟩
      have hEq : setR (setR τ cwL (τ cwL + 1)) rH ((setR τ cwL (τ cwL + 1)) rH + 1) =
          setR (setR (St (nx (.h a) st)) rFL 1) rG3 a.val := by
        funext u
        by_cases h3 : u = rG3; · subst h3; simp (disch := decide) only [τ, setR_other, setR_same]
        by_cases hf : u = rFL; · subst hf; simp (disch := decide) only [τ, setR_other, setR_same]
        by_cases hh : u = rH; · subst hh; simp (disch := decide) only [τ, St, nx, setR_other, setR_same]
        by_cases hl : u = cwL; · subst hl; simp (disch := decide) only [τ, St, nx, setR_other, setR_same]
        simp [τ, St, nx, setR_other _ _ h3, setR_other _ _ hf, setR_other _ _ hh, setR_other _ _ hl]
      rw [hEq] at h2
      exact ((h1.seq h2).mono (by have := Nat.one_le_pow 2 (B + 1) (by omega); unfold cb; omega)).out (by simp))
    c.gates (0, 0) (encodeHeader c.ancillas c.output.val) (by simp [w, encodeQuantumCircuit])
    (by have hMpos : 1 ≤ Mtw c := by have := c.output.isLt; unfold Mtw; omega
        have h1 : Ltw c + 1 ≤ (Ltw c + 1) * Mtw c := Nat.le_mul_of_pos_right _ hMpos
        have h2 : (Ltw c + 1) * Mtw c ≤ (Ltw c + 1) * Mtw c * (Ltw c + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
        have hLle : Ltw c ≤ B := by omega
        have : c.gates.length = Ltw c := rfl
        have hwB : w.length ≤ B := by simp only [w]; omega
        omega) trivial
  have hSt0Eq : St (0, 0) = ρ3 := by
    funext r; by_cases h1 : r = rH; · subst h1; simp (disch := decide) only [St, ρ3, ρ2, ρ1, setR_other, setR_same]; exact (hz0 rH (by decide)).symm
    by_cases h2 : r = cwL; · subst h2; simp (disch := decide) only [St, ρ3, ρ2, ρ1, setR_other, setR_same]; exact (hz0 cwL (by decide)).symm
    simp [St, setR_other _ _ h1, setR_other _ _ h2]
  have hEndEq : St (scanFold nx c.gates (0, 0)) = twBase0 c := by
    rw [hFold c.gates 0 0]; simp only [Nat.zero_add]; rfl
  have hOutNil : scanOut (fun _ _ => []) nx c.gates (0, 0) = [] := by
    clear hScan; generalize (0, 0) = st
    induction c.gates generalizing st with | nil => rfl | cons g rest ih => simp [scanOut, ih]
  rw [hSt0Eq, hEndEq, hOutNil] at hScan

  refine ((r0.seq (r1.seq (r2.seq (hSetM.seq hScan)))).mono ?_).out (by simp)
  have hwB : w.length ≤ B := by simp only [w]; omega
  have h1 : w.length + 2 ≤ cb B 5 3 := by
    have := Nat.le_trans (cb_lin 1 2 hwB) (Nat.le_trans (cb_c (c' := 5) (by decide)) (cb_d (d := 1) (d' := 3) (by decide)))
    omega
  have h2 : cb B 400 2 ≤ cb B 400 3 := cb_d (by decide)
  have h3 : cb B 600 2 ≤ cb B 600 3 := cb_d (by decide)
  have h4 : cb B (10 + 900) (2 + 1) ≤ cb B 1000 3 := cb_c (by decide)
  unfold cb at *; omega

/-- Helper: if `rP ≠ 0` (encoding `p + 1`) and `arr 1 ((rP - 1) * cwL + twJ) = true`, increment `twX1`. -/
def twOrSubtreeBit (rP : Rg) : ArrStmt NR :=
  twIfEArr (.reg rP) (.base .skip)
    (twTestBitEx 1 (.add (.mul (.sub (.reg rP) (.const 1)) (.reg cwL)) (.reg twJ)) (.base (.inc twX1)) (.base .skip))

private theorem twOrSubtreeBit_spec {w : List OutSym} (B : Nat) (rP : Rg)
    (hP : rP ∉ scratch) (hSm : Good (.add (.mul (.sub (.reg rP) (.const 1)) (.reg cwL)) (.reg twJ)))
    (σ : Regs NR) (p : Nat) (A : Arrs) (hc : Clean σ) (hQ1 : σ cwQ1 = 0) (hQ5 : σ cwQ5 = 0)
    (hP_le : σ rP ≤ B) (hL_le : σ cwL ≤ B) (hJ_le : σ twJ ≤ B)
    (hIdx_le : (σ rP - 1) * σ cwL + σ twJ ≤ B) (hB1 : 1 ≤ B) :
    let inc := if σ rP ≠ 0 ∧ A 1 ((σ rP - 1) * σ cwL + σ twJ) = true then 1 else 0
    ArrRuns w (twOrSubtreeBit rP) σ p A (setR σ twX1 (σ twX1 + inc)) p A (cb B 2000 2) [] := by
  intro inc
  refine (twIfEArr_spec (w := w) B (cb B 1100 2) (.reg rP)
    _ _ σ (setR σ twX1 (σ twX1 + inc)) p p A A [] hc
    (by refine ⟨fun r hr => ?_, by simp [Ex.need]⟩; simp [Ex.regs] at hr; subst hr; exact hP)
    (by simp [Ex.AllLe]; omega) hQ1 hQ5
    (by simp (disch := decide) only [setR_other, hQ1])
    (by simp (disch := decide) only [setR_other, hQ5]) ?_ ?_).mono ?_
  · intro hz
    simp only [Ex.eval] at hz
    have hinc : inc = 0 := by simp [inc, hz]
    rw [hinc]
    have hEq : setR σ twX1 (σ twX1 + 0) = σ := by
      funext r; by_cases h : r = twX1; · subst h; simp [setR_same]
      · simp [setR_other _ _ h]
    rw [hEq]; exact (ArrRuns.of_base A (Runs.skip σ p)).mono (Nat.zero_le _)
  · intro hnz
    simp only [Ex.eval] at hnz
    refine (twTestBitEx_spec (w := w) B 5 1 _ hSm (.base (.inc twX1)) (.base .skip)
      σ (setR σ twX1 (σ twX1 + inc)) p p A A [] hc hQ1
      (by simp [Ex.AllLe, Ex.eval]; omega) (by simp [Ex.cc, Ex.dd]) ?_ ?_).mono ?_
    · intro hT
      simp only [Ex.eval] at hT
      have hinc : inc = 1 := by simp [inc, hnz, hT]
      rw [hinc]
      exact (ArrRuns.of_base A (Runs.inc twX1 σ p)).mono (by decide)
    · intro hF
      simp only [Ex.eval] at hF
      have hinc : inc = 0 := by simp [inc, hnz, hF]
      rw [hinc]
      have hEq : setR σ twX1 (σ twX1 + 0) = σ := by
        funext r; by_cases h : r = twX1; · subst h; simp [setR_same]
        · simp [setR_other _ _ h]
      rw [hEq]; exact (ArrRuns.of_base A (Runs.skip σ p)).mono (Nat.zero_le _)
    · have : 5 ≤ cb B 100 2 := Nat.le_trans (by decide) (le_cb B 100 2)
      unfold cb at *; omega
  · have hcc : cb B (Ex.reg rP).cc (Ex.reg rP).dd ≤ cb B 100 2 :=
      Nat.le_trans (cb_c (by simp [Ex.cc])) (cb_d (by simp [Ex.dd]))
    have h6 : 6 * B + 6 + 1 + 10 ≤ cb B 100 2 := by
      have := Nat.le_trans (cb_lin (B := B) 6 17 (Nat.le_refl B))
        (Nat.le_trans (cb_c (c' := 100) (by decide)) (cb_d (d := 1) (d' := 2) (by decide)))
      omega
    unfold cb at *; omega

/-- Populate row `twT` of `arr 1` (`SubtreeArr`) given `parentsAt c (σ twT)` in `twNP, twP0, twP1, twP2`. -/
def twBuildSubtree : ArrStmt NR :=
  .seq (twSetBitEx 1 (.add (.mul (.reg twT) (.reg cwL)) (.reg twT)))
    (arrLoopE twJ twJC (.reg twT)
      (.seq (twOrSubtreeBit twP0)
        (.seq (twOrSubtreeBit twP1)
          (.seq (twOrSubtreeBit twP2)
            (twIfEArr (.reg twX1) (.base .skip)
              (.seq (.base (clear twX1))
                (twSetBitEx 1 (.add (.mul (.reg twT) (.reg cwL)) (.reg twJ)))))))))

private theorem twBuildSubtree_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (σ : Regs NR) (p : Nat) (A : Arrs) (hc : Clean σ)
    (hSub : SubtreeArr c (σ twT) A)
    (hL : σ cwL = Ltw c) (htL : σ twT < Ltw c)
    (hPar : σ twNP = (parentsEnc (parentsAt c (σ twT))).1 ∧
            σ twP0 = (parentsEnc (parentsAt c (σ twT))).2.1 ∧
            σ twP1 = (parentsEnc (parentsAt c (σ twT))).2.2.1 ∧
            σ twP2 = (parentsEnc (parentsAt c (σ twT))).2.2.2)
    (hZ : σ twJ = 0 ∧ σ twJC = 0 ∧ σ twX1 = 0 ∧ σ cwQ1 = 0 ∧ σ cwQ5 = 0)
    (hB : 20 * ((Ltw c + 1) * (Ltw c + 1) + 20) ≤ B) :
    ∃ A', SubtreeArr c (σ twT + 1) A' ∧ (∀ i, A' 0 i = A 0 i) ∧
      ArrRuns (encodeQuantumCircuit c) twBuildSubtree σ p A σ p A' (cb B 10000 3) [] := by
  set t := σ twT
  set ps := parentsAt c t
  have hpsLen : ps.length ≤ 3 := parentsAt_length_le c t
  have hpsLt : ∀ x ∈ ps, x < t := fun x hx => parentsAt_lt c t x hx
  have hLsq : t * Ltw c ≤ Ltw c * Ltw c := Nat.mul_le_mul_right _ (by omega)
  have hLL : Ltw c * Ltw c ≤ (Ltw c + 1) * (Ltw c + 1) := Nat.mul_le_mul (by omega) (by omega)
  have hLle : Ltw c ≤ (Ltw c + 1) * (Ltw c + 1) := Nat.le_trans (Nat.le_succ _) (Nat.le_mul_self _)
  have hSetSelf := twSetBitEx_spec (w := encodeQuantumCircuit c) B 1
    (.add (.mul (.reg twT) (.reg cwL)) (.reg twT)) (by decide) σ p A hc hZ.2.2.2.1
    (by simp only [Ex.AllLe, Ex.eval, hL]; rw [show σ twT = t from rfl]; omega) (by decide)
  let A0 := setArr A 1 (twSubIdx c t t)
  have hSelfEq : (Ex.add (.mul (.reg twT) (.reg cwL)) (.reg twT)).eval σ = twSubIdx c t t := by
    simp [Ex.eval, twSubIdx, hL, t]
  rw [hSelfEq] at hSetSelf
  let Astep (j : Nat) : Arrs := fun arr idx =>
    if arr = 1 then
      if ∃ s < j, idx = twSubIdx c t s ∧ inSubtree c t s = true then true else A0 1 idx
    else A 0 idx
  have hA0Eq : Astep 0 = A0 := by
    funext arr idx
    match arr with
    | ⟨0, _⟩ => simp [Astep, A0, setArr]
    | ⟨1, _⟩ => simp [Astep]
  have hLoop := arrLoopE_spec (w := encodeQuantumCircuit c) B twJ twJC (by decide) (by decide) (by decide)
    (.reg twT) (by decide)
    (.seq (twOrSubtreeBit twP0)
      (.seq (twOrSubtreeBit twP1)
        (.seq (twOrSubtreeBit twP2)
          (twIfEArr (.reg twX1) (.base .skip)
            (.seq (.base (clear twX1))
              (twSetBitEx 1 (.add (.mul (.reg twT) (.reg cwL)) (.reg twJ))))))))
    σ p A0 hc hZ.1 hZ.2.1 (by simp [Ex.AllLe]; omega)
    8500 2 (by decide) (fun _ => p) Astep (fun _ => []) rfl hA0Eq
    (fun j hj => by
      simp only [Ex.eval] at hj
      let ρ := setR (setR σ twJ j) twJC (t - j - 1)
      have hcρ : Clean ρ := (hc.setR _ (by decide) _).setR _ (by decide) _
      have hρL : ρ cwL = Ltw c := by simp (disch := decide) only [ρ, setR_other, hL]
      have hρT : ρ twT = t := by simp (disch := decide) only [ρ, setR_other, t]
      have hρJ : ρ twJ = j := by simp (disch := decide) only [ρ, setR_other, setR_same]
      have hρP0 : ρ twP0 = (parentsEnc ps).2.1 := by simp (disch := decide) only [ρ, setR_other, hPar.2.1]
      have hρP1 : ρ twP1 = (parentsEnc ps).2.2.1 := by simp (disch := decide) only [ρ, setR_other, hPar.2.2.1]
      have hρP2 : ρ twP2 = (parentsEnc ps).2.2.2 := by simp (disch := decide) only [ρ, setR_other, hPar.2.2.2]
      have hρX1 : ρ twX1 = 0 := by simp (disch := decide) only [ρ, setR_other, hZ.2.2.1]
      have hρQ1 : ρ cwQ1 = 0 := by simp (disch := decide) only [ρ, setR_other, hZ.2.2.2.1]
      have hρQ5 : ρ cwQ5 = 0 := by simp (disch := decide) only [ρ, setR_other, hZ.2.2.2.2]
      have hP0lt : (parentsEnc ps).2.1 ≤ t := by
        rcases hps : ps with _ | ⟨a, _⟩
        · simp [parentsEnc]
        · have := hpsLt a (by rw [hps]; simp); simp [parentsEnc]; omega
      have hP1lt : (parentsEnc ps).2.2.1 ≤ t := by
        rcases hps : ps with _ | ⟨_, _ | ⟨b, _⟩⟩
        · simp [parentsEnc]
        · simp [parentsEnc]
        · have := hpsLt b (by rw [hps]; simp); simp [parentsEnc]; omega
      have hP2lt : (parentsEnc ps).2.2.2 ≤ t := by
        rcases hps : ps with _ | ⟨_, _ | ⟨_, _ | ⟨d, _⟩⟩⟩
        · simp [parentsEnc]
        · simp [parentsEnc]
        · simp [parentsEnc]
        · have := hpsLt d (by rw [hps]; simp); simp [parentsEnc]; omega
      have hMulLe : ∀ u, u ≤ t → u * Ltw c + j ≤ B := fun u hu => by
        have : u * Ltw c ≤ Ltw c * Ltw c := Nat.mul_le_mul_right _ (by omega); omega
      have ho0 := twOrSubtreeBit_spec (w := encodeQuantumCircuit c) B twP0 (by decide) (by decide)
        ρ p (Astep j) hcρ hρQ1 hρQ5 (by rw [hρP0]; omega) (by rw [hρL]; omega) (by rw [hρJ]; omega)
        (by rw [hρP0, hρL, hρJ]; exact hMulLe _ (by omega)) (by omega)
      let i0 := if ρ twP0 ≠ 0 ∧ Astep j 1 ((ρ twP0 - 1) * ρ cwL + ρ twJ) = true then 1 else 0
      let ρ1 := setR ρ twX1 (ρ twX1 + i0)
      have hcρ1 : Clean ρ1 := hcρ.setR _ (by decide) _
      have ho1 := twOrSubtreeBit_spec (w := encodeQuantumCircuit c) B twP1 (by decide) (by decide)
        ρ1 p (Astep j) hcρ1 (by simp (disch := decide) only [ρ1, setR_other, hρQ1])
        (by simp (disch := decide) only [ρ1, setR_other, hρQ5])
        (by simp (disch := decide) only [ρ1, setR_other, hρP1]; omega)
        (by simp (disch := decide) only [ρ1, setR_other, hρL]; omega)
        (by simp (disch := decide) only [ρ1, setR_other, hρJ]; omega)
        (by simp (disch := decide) only [ρ1, setR_other, hρP1, hρL, hρJ]; exact hMulLe _ (by omega)) (by omega)
      let i1 := if ρ1 twP1 ≠ 0 ∧ Astep j 1 ((ρ1 twP1 - 1) * ρ1 cwL + ρ1 twJ) = true then 1 else 0
      let ρ2 := setR ρ1 twX1 (ρ1 twX1 + i1)
      have hcρ2 : Clean ρ2 := hcρ1.setR _ (by decide) _
      have ho2 := twOrSubtreeBit_spec (w := encodeQuantumCircuit c) B twP2 (by decide) (by decide)
        ρ2 p (Astep j) hcρ2 (by simp (disch := decide) only [ρ2, ρ1, setR_other, hρQ1])
        (by simp (disch := decide) only [ρ2, ρ1, setR_other, hρQ5])
        (by simp (disch := decide) only [ρ2, ρ1, setR_other, hρP2]; omega)
        (by simp (disch := decide) only [ρ2, ρ1, setR_other, hρL]; omega)
        (by simp (disch := decide) only [ρ2, ρ1, setR_other, hρJ]; omega)
        (by simp (disch := decide) only [ρ2, ρ1, setR_other, hρP2, hρL, hρJ]; exact hMulLe _ (by omega)) (by omega)
      let i2 := if ρ2 twP2 ≠ 0 ∧ Astep j 1 ((ρ2 twP2 - 1) * ρ2 cwL + ρ2 twJ) = true then 1 else 0
      let ρ3 := setR ρ2 twX1 (ρ2 twX1 + i2)
      have hcρ3 : Clean ρ3 := hcρ2.setR _ (by decide) _
      have hReadSub : ∀ u < t, Astep j 1 (twSubIdx c u j) = inSubtree c u j := by
        intro u hu
        have hne1 : ∀ s < j, twSubIdx c u j ≠ twSubIdx c t s := by
          intro s hs heq
          have ⟨ht', _⟩ := twSubIdx_inj c (by omega) (by omega) heq; omega
        have hne2 : twSubIdx c u j ≠ twSubIdx c t t := by
          intro heq
          have ⟨ht', _⟩ := twSubIdx_inj c (by omega) htL heq; omega
        have h0 : A0 1 (twSubIdx c u j) = A 1 (twSubIdx c u j) := by simp [A0, setArr, hne2]
        have h1 : ¬∃ s < j, twSubIdx c u j = twSubIdx c t s ∧ inSubtree c t s = true := by
          rintro ⟨s, hs, heq, _⟩; exact hne1 s hs heq
        simp only [Astep, ↓reduceIte, h1, h0]
        exact hSub.1 u hu j (by omega)
      have hSubIff : ρ3 twX1 ≠ 0 ↔ inSubtree c t j = true := by
        have hXval : ρ3 twX1 = i0 + i1 + i2 := by simp only [ρ3, ρ2, ρ1, setR_same, hρX1]; omega
        have hi0 : i0 = if (parentsEnc ps).2.1 ≠ 0 ∧ Astep j 1 (twSubIdx c ((parentsEnc ps).2.1 - 1) j) = true then 1 else 0 := by
          dsimp only [i0]; rw [hρP0, hρL, hρJ]; rfl
        have hi1 : i1 = if (parentsEnc ps).2.2.1 ≠ 0 ∧ Astep j 1 (twSubIdx c ((parentsEnc ps).2.2.1 - 1) j) = true then 1 else 0 := by
          have h2 : ρ1 twP1 = (parentsEnc ps).2.2.1 := by simp (disch := decide) only [ρ1, setR_other, hρP1]
          have h3 : ρ1 cwL = Ltw c := by simp (disch := decide) only [ρ1, setR_other, hρL]
          have h4 : ρ1 twJ = j := by simp (disch := decide) only [ρ1, setR_other, hρJ]
          dsimp only [i1]; rw [h2, h3, h4]; rfl
        have hi2 : i2 = if (parentsEnc ps).2.2.2 ≠ 0 ∧ Astep j 1 (twSubIdx c ((parentsEnc ps).2.2.2 - 1) j) = true then 1 else 0 := by
          have h2 : ρ2 twP2 = (parentsEnc ps).2.2.2 := by simp (disch := decide) only [ρ2, ρ1, setR_other, hρP2]
          have h3 : ρ2 cwL = Ltw c := by simp (disch := decide) only [ρ2, ρ1, setR_other, hρL]
          have h4 : ρ2 twJ = j := by simp (disch := decide) only [ρ2, ρ1, setR_other, hρJ]
          dsimp only [i2]; rw [h2, h3, h4]; rfl
        have hin : inSubtree c t j = true ↔ ∃ p ∈ ps, inSubtree c p j = true := by
          rw [inSubtree]
          have hne : j ≠ t := by omega
          simp [hne, ps]
        rw [hin, hXval, hi0, hi1, hi2]
        rcases hps : ps with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | _⟩⟩⟩
        · simp [parentsEnc]
        · have ha : a < t := hpsLt a (by rw [hps]; simp)
          have h0' : (parentsEnc [a]).2.1 = a + 1 := rfl
          have h1' : (parentsEnc [a]).2.2.1 = 0 := rfl
          have h2' : (parentsEnc [a]).2.2.2 = 0 := rfl
          rw [h0', h1', h2']
          simp only [Nat.add_sub_cancel, hReadSub a ha, List.mem_cons, List.not_mem_nil, or_false, exists_eq_left]
          cases inSubtree c a j <;> simp
        · have ha : a < t := hpsLt a (by rw [hps]; simp)
          have hb : b < t := hpsLt b (by rw [hps]; simp)
          have h0' : (parentsEnc [a, b]).2.1 = a + 1 := rfl
          have h1' : (parentsEnc [a, b]).2.2.1 = b + 1 := rfl
          have h2' : (parentsEnc [a, b]).2.2.2 = 0 := rfl
          rw [h0', h1', h2']
          simp only [Nat.add_sub_cancel, hReadSub a ha, hReadSub b hb, List.mem_cons, List.not_mem_nil, or_false]
          cases h1 : inSubtree c a j <;> cases h2 : inSubtree c b j <;> simp [h1, h2]
        · have ha : a < t := hpsLt a (by rw [hps]; simp)
          have hb : b < t := hpsLt b (by rw [hps]; simp)
          have hd : d < t := hpsLt d (by rw [hps]; simp)
          have h0' : (parentsEnc [a, b, d]).2.1 = a + 1 := rfl
          have h1' : (parentsEnc [a, b, d]).2.2.1 = b + 1 := rfl
          have h2' : (parentsEnc [a, b, d]).2.2.2 = d + 1 := rfl
          rw [h0', h1', h2']
          simp only [Nat.add_sub_cancel, hReadSub a ha, hReadSub b hb, hReadSub d hd, List.mem_cons, List.not_mem_nil, or_false]
          cases h1 : inSubtree c a j <;> cases h2 : inSubtree c b j <;> cases h3 : inSubtree c d j <;> simp [h1, h2, h3]
        · exfalso; rw [hps] at hpsLen; simp at hpsLen
      have hClrEq : setR ρ3 twX1 0 = ρ := by
        funext r; by_cases h : r = twX1
        · subst h; simp [setR_same, hρX1]
        · simp [ρ3, ρ2, ρ1, setR_other _ _ h]
      have hXle : ρ3 twX1 ≤ 3 := by
        simp only [ρ3, ρ2, ρ1, setR_same, hρX1]
        have : i0 ≤ 1 := by dsimp only [i0]; split <;> omega
        have : i1 ≤ 1 := by dsimp only [i1]; split <;> omega
        have : i2 ≤ 1 := by dsimp only [i2]; split <;> omega
        omega
      have hIf := twIfEArr_spec (w := encodeQuantumCircuit c) B (cb B 1200 2) (.reg twX1)
        (.base .skip) (.seq (.base (clear twX1)) (twSetBitEx 1 (.add (.mul (.reg twT) (.reg cwL)) (.reg twJ))))
        ρ3 ρ p p (Astep j) (Astep (j + 1)) [] hcρ3 (by decide) (by simp [Ex.AllLe]; omega)
        (by simp (disch := decide) only [ρ3, ρ2, ρ1, setR_other, hρQ1])
        (by simp (disch := decide) only [ρ3, ρ2, ρ1, setR_other, hρQ5]) hρQ1 hρQ5
        (fun hz => by
          simp only [Ex.eval] at hz
          have hfalse : inSubtree c t j = false := by
            cases h : inSubtree c t j with
            | false => rfl
            | true => exact absurd (hSubIff.mpr h) (by omega)
          have hρEq : ρ3 = ρ := by
            funext r; by_cases h : r = twX1
            · subst h; rw [hz, hρX1]
            · simp [ρ3, ρ2, ρ1, setR_other _ _ h]
          have hAEq : Astep (j + 1) = Astep j := by
            funext arr idx
            match arr with
            | ⟨0, _⟩ => simp [Astep]
            | ⟨1, _⟩ =>
              have hiff : (∃ s < j + 1, idx = twSubIdx c t s ∧ inSubtree c t s = true) ↔
                          (∃ s < j, idx = twSubIdx c t s ∧ inSubtree c t s = true) := by
                constructor
                · rintro ⟨s, hs, h1, h2⟩
                  by_cases hsj : s = j
                  · subst hsj; rw [hfalse] at h2; cases h2
                  · exact ⟨s, by omega, h1, h2⟩
                · rintro ⟨s, hs, h1, h2⟩; exact ⟨s, by omega, h1, h2⟩
              have h1eq : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
              change (if (⟨1, by decide⟩ : Fin 2) = 1 then _ else _) = (if (⟨1, by decide⟩ : Fin 2) = 1 then _ else _)
              simp only [h1eq, ↓reduceIte, hiff]
          rw [hρEq, hAEq]; exact (ArrRuns.of_base (Astep j) (Runs.skip ρ p)).mono (Nat.zero_le _))
        (fun hnz => by
          simp only [Ex.eval] at hnz
          have htrue : inSubtree c t j = true := hSubIff.mp hnz
          have hc1 := ArrRuns.of_base (Astep j) (clear_spec (w := encodeQuantumCircuit c) twX1 ρ3 p)
          rw [hClrEq] at hc1
          have hs1 := twSetBitEx_spec (w := encodeQuantumCircuit c) B 1
            (.add (.mul (.reg twT) (.reg cwL)) (.reg twJ)) (by decide) ρ p (Astep j) hcρ hρQ1
            (by simp only [Ex.AllLe, Ex.eval, hρT, hρL, hρJ]; have := hMulLe t (Nat.le_refl _); omega) (by decide)
          have hIdxEq : (Ex.add (.mul (.reg twT) (.reg cwL)) (.reg twJ)).eval ρ = twSubIdx c t j := by
            simp [Ex.eval, twSubIdx, hρT, hρL, hρJ]
          rw [hIdxEq] at hs1
          have hAEq : setArr (Astep j) 1 (twSubIdx c t j) = Astep (j + 1) := by
            funext arr idx
            match arr with
            | ⟨0, _⟩ => simp [Astep, setArr]
            | ⟨1, _⟩ =>
              by_cases hi : idx = twSubIdx c t j
              · subst hi
                have hex : ∃ s < j + 1, twSubIdx c t j = twSubIdx c t s ∧ inSubtree c t s = true := ⟨j, by omega, rfl, htrue⟩
                simp [Astep, setArr, hex]
              · have hiff : (∃ s < j, idx = twSubIdx c t s ∧ inSubtree c t s = true) ↔
                            (∃ s < j + 1, idx = twSubIdx c t s ∧ inSubtree c t s = true) := by
                  constructor
                  · rintro ⟨s, hs, h1, h2⟩; exact ⟨s, by omega, h1, h2⟩
                  · rintro ⟨s, hs, h1, h2⟩
                    by_cases hsj : s = j
                    · subst hsj; exact absurd h1 hi
                    · exact ⟨s, by omega, h1, h2⟩
                simp [Astep, setArr, hi, hiff]
          rw [hAEq] at hs1
          refine ArrRuns.out ((hc1.seq hs1).mono ?_) (by simp)
          have hcl : 6 * ρ3 twX1 + 2 ≤ cb B 100 2 := Nat.le_trans (by omega) (le_cb B 100 2)
          unfold cb at *; omega)
      refine ArrRuns.out ((ho0.seq (ho1.seq (ho2.seq hIf))).mono ?_) (by simp)
      have hcc : cb B (Ex.reg twX1).cc (Ex.reg twX1).dd ≤ cb B 100 2 :=
        Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
      have h6 : 6 * B + 6 + 1 + 10 ≤ cb B 100 2 := by
        have := Nat.le_trans (cb_lin (B := B) 6 17 (Nat.le_refl B))
          (Nat.le_trans (cb_c (c' := 100) (by decide)) (cb_d (d := 1) (d' := 2) (by decide)))
        omega
      unfold cb at *; omega)
  refine ⟨Astep t, ?_, ?_, ?_⟩
  · constructor
    · intro u hu s hs
      by_cases hut : u = t
      · subst hut
        simp only [Astep, ↓reduceIte]
        by_cases hst : s = t
        · subst hst
          rw [inSubtree_self]
          split
          · rfl
          · simp [A0, setArr]
        · by_cases hslt : s < t
          · cases hval : inSubtree c t s with
            | true => simp [show ∃ s' < t, twSubIdx c t s = twSubIdx c t s' ∧ inSubtree c t s' = true from ⟨s, hslt, rfl, hval⟩]
            | false =>
              have hno : ¬∃ s' < t, twSubIdx c t s = twSubIdx c t s' ∧ inSubtree c t s' = true := by
                rintro ⟨s', hs', heq, ht'⟩
                have ⟨_, hss'⟩ := twSubIdx_inj c hs (by omega) heq
                subst hss'; rw [hval] at ht'; cases ht'
              simp only [hno, ↓reduceIte]
              have hne : twSubIdx c t s ≠ twSubIdx c t t := by
                intro heq; have ⟨_, hss⟩ := twSubIdx_inj c hs htL heq; exact hst hss
              simp [A0, setArr, hne, hSub.2 t (Nat.le_refl _) s hs]
          · have hfalse : inSubtree c t s = false := by
              cases h : inSubtree c t s with
              | false => rfl
              | true => have := inSubtree_le c t s h; omega
            rw [hfalse]
            have hno : ¬∃ s' < t, twSubIdx c t s = twSubIdx c t s' ∧ inSubtree c t s' = true := by
              rintro ⟨s', hs', heq, _⟩
              have ⟨_, hss'⟩ := twSubIdx_inj c hs (by omega) heq; omega
            simp only [hno, ↓reduceIte]
            have hne : twSubIdx c t s ≠ twSubIdx c t t := by
              intro heq; have ⟨_, hss⟩ := twSubIdx_inj c hs htL heq; exact hst hss
            simp [A0, setArr, hne, hSub.2 t (Nat.le_refl _) s hs]
      · have hult : u < t := by omega
        have hno : ¬∃ s' < t, twSubIdx c u s = twSubIdx c t s' ∧ inSubtree c t s' = true := by
          rintro ⟨s', hs', heq, _⟩
          have ⟨h1, _⟩ := twSubIdx_inj c hs (by omega) heq; omega
        have hne : twSubIdx c u s ≠ twSubIdx c t t := by
          intro heq; have ⟨h1, _⟩ := twSubIdx_inj c hs htL heq; omega
        simp [Astep, hno, A0, setArr, hne, hSub.1 u hult s hs]
    · intro u hu s hs
      have hno : ¬∃ s' < t, twSubIdx c u s = twSubIdx c t s' ∧ inSubtree c t s' = true := by
        rintro ⟨s', hs', heq, _⟩
        have ⟨h1, _⟩ := twSubIdx_inj c hs (by omega) heq; omega
      have hne : twSubIdx c u s ≠ twSubIdx c t t := by
        intro heq; have ⟨h1, _⟩ := twSubIdx_inj c hs htL heq; omega
      simp [Astep, hno, A0, setArr, hne, hSub.2 u (by omega) s hs]
  · intro i; simp [Astep]
  · have hflat : ((List.range (Ex.eval σ (.reg twT))).flatMap fun _ => ([] : List OutSym)) = [] := by
      simp
    rw [hflat] at hLoop
    refine ArrRuns.out ((hSetSelf.seq hLoop).mono ?_) (by simp)
    have h1 : cb B 1000 2 ≤ cb B 1000 3 := cb_d (by decide)
    have h2 : cb B (8500 + (Ex.reg twT).cc + 40) (2 + 1) ≤ cb B 8600 3 := cb_c (by decide)
    unfold cb at *; omega

/-- Check whether wire `twA` belongs to `workBagAt c (σ twT)` given `ownerEnc (ownerAt c t w)` in `twDW`
    and `parentsEnc (parentsAt c t)` in `(twNP, twP0, twP1, twP2)`. Sets `twX1 > 0` iff true. -/
def twCheckWork : Stmt NR :=
  .seq (cwScanWire twT twA)
    (.seq (ifE (.reg cwQ2) .skip (.inc twX1))
      (.seq (.seq (clear cwQ1) (.seq (clear cwQ2) (clear cwQ3)))
        (ifE (.reg twDW) .skip
          (.seq (ifE (cwDiff twDW twP0) (.inc twX1) .skip)
            (.seq (ifE (cwDiff twDW twP1) (.inc twX1) .skip)
              (ifE (cwDiff twDW twP2) (.inc twX1) .skip))))))

private theorem twCheckWork_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (σ : Regs NR) (p : Nat) (hc : Clean σ)
    (hScan0 : σ rFL = 0 ∧ σ rG1 = 0 ∧ σ rG2 = 0 ∧ σ rG3 = 0)
    (hQ0 : σ cwQ1 = 0 ∧ σ cwQ2 = 0 ∧ σ cwQ3 = 0 ∧ σ cwQ4 = 0)
    (hX1 : σ twX1 = 0) (hp : p ≤ B) (ht : σ twT < Ltw c) (hw : σ twA < n + c.ancillas)
    (hDW : σ twDW = ownerEnc (ownerAt c (σ twT) ⟨σ twA, hw⟩))
    (hPar : σ twP0 = (parentsEnc (parentsAt c (σ twT))).2.1 ∧
            σ twP1 = (parentsEnc (parentsAt c (σ twT))).2.2.1 ∧
            σ twP2 = (parentsEnc (parentsAt c (σ twT))).2.2.2)
    (hB : 20 * (n + c.ancillas + Ltw c + (encodeQuantumCircuit c).length + 20) ≤ B) :
    ∃ v, (v ≠ 0 ↔ ⟨σ twA, hw⟩ ∈ workBagAt c (σ twT)) ∧ v ≤ 4 ∧
      Runs (encodeQuantumCircuit c) twCheckWork σ p (setR σ twX1 v) (encodeQuantumCircuit c).length
        (cb B 4500 3) [] := by
  set w := encodeQuantumCircuit c
  set t := σ twT
  set u : Fin (n + c.ancillas) := ⟨σ twA, hw⟩
  have hScan := cwScanWire_spec c B twT twA (by decide) (by decide) (by decide) (by decide)
    σ p hc hScan0 hQ0 hp hw (by have hLdef : c.gates.length = Ltw c := rfl; rw [hLdef]; change 2 * (n + c.ancillas) + Ltw c + t + w.length + 20 ≤ B; omega)
  rcases hScan with ⟨v1, v2, v3, _, hv2, _, hv1le, hv2le, hv3le, hScanRun⟩
  let σ1 := setR (setR (setR σ cwQ1 v1) cwQ2 v2) cwQ3 v3
  have hc1 : Clean σ1 := ((hc.setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _
  have h1Q2 : σ1 cwQ2 = v2 := by simp (disch := decide) only [σ1, setR_other, setR_same]
  let iG := if v2 = 0 then 0 else 1
  have hIfG : Runs w (ifE (.reg cwQ2) .skip (.inc twX1)) σ1 w.length (setR σ1 twX1 iG) w.length (cb B 100 2) [] := by
    refine (ifE_spec (w := w) B (.reg cwQ2) .skip (.inc twX1) σ1 (setR σ1 twX1 iG) w.length w.length 1 []
      (hc1 _ (by decide)) hc1.tz (by intro r hr; simp [Ex.regs] at hr; subst hr; decide) (by simp [Ex.need])
      (by simp [Ex.AllLe, h1Q2]; unfold Ltw at hB; omega)
      (fun hz => by
        simp only [Ex.eval, h1Q2] at hz
        have : iG = 0 := by simp [iG, hz]
        rw [this]
        have hEq : setR σ1 twX1 0 = σ1 := by
          funext r; by_cases h : r = twX1
          · subst h; simp (disch := decide) only [σ1, setR_other, setR_same, hX1]
          · simp [setR_other _ _ h]
        rw [hEq]; exact (Runs.skip σ1 w.length).mono (Nat.zero_le _))
      (fun hnz => by
        simp only [Ex.eval, h1Q2] at hnz
        have : iG = 1 := by simp [iG, hnz]
        rw [this]
        have hInc := Runs.inc (w := w) twX1 σ1 w.length
        have hEq : setR σ1 twX1 (σ1 twX1 + 1) = setR σ1 twX1 1 := by
          congr 1; simp (disch := decide) only [σ1, setR_other, hX1]
        rw [hEq] at hInc; exact hInc)).mono ?_
    have h1 : cb B (Ex.reg cwQ2).cc (Ex.reg cwQ2).dd ≤ cb B 20 2 :=
      Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
    have h2 : 6 * B + 6 + 1 ≤ cb B 20 2 :=
      Nat.le_trans (cb_lin (B := B) 6 7 (Nat.le_refl B)) (Nat.le_trans (cb_c (c' := 20) (by decide)) (cb_d (d := 1) (d' := 2) (by decide)))
    unfold cb at *; omega
  let σ2 := setR σ1 twX1 iG
  have hc2 : Clean σ2 := hc1.setR _ (by decide) _
  -- Clear cwQ1, cwQ2, cwQ3
  have c1 := clear_spec (w := w) cwQ1 σ2 w.length
  have c2 := clear_spec (w := w) cwQ2 (setR σ2 cwQ1 0) w.length
  have c3 := clear_spec (w := w) cwQ3 (setR (setR σ2 cwQ1 0) cwQ2 0) w.length
  let σ3 := setR σ twX1 iG
  have hClrEq : setR (setR (setR σ2 cwQ1 0) cwQ2 0) cwQ3 0 = σ3 := by
    funext r
    by_cases h3 : r = cwQ3; · subst h3; simp (disch := decide) only [σ3, setR_other, setR_same, hQ0.2.2.1]
    by_cases h2 : r = cwQ2; · subst h2; simp (disch := decide) only [σ3, setR_other, setR_same, hQ0.2.1]
    by_cases h1 : r = cwQ1; · subst h1; simp (disch := decide) only [σ3, setR_other, setR_same, hQ0.1]
    by_cases hx : r = twX1; · subst hx; simp (disch := decide) only [σ3, σ2, setR_other, setR_same]
    simp [σ3, σ2, σ1, setR_other _ _ h3, setR_other _ _ h2, setR_other _ _ h1, setR_other _ _ hx]
  rw [hClrEq] at c3
  have hClr : Runs w (.seq (clear cwQ1) (.seq (clear cwQ2) (clear cwQ3))) σ2 w.length σ3 w.length (cb B 50 2) [] := by
    have hq1 : σ2 cwQ1 ≤ B := by simp (disch := decide) only [σ2, σ1, setR_other, setR_same]; unfold Ltw at hB; omega
    have hq2 : setR σ2 cwQ1 0 cwQ2 ≤ B := by simp (disch := decide) only [σ2, σ1, setR_other, setR_same]; unfold Ltw at hB; omega
    have hq3 : setR (setR σ2 cwQ1 0) cwQ2 0 cwQ3 ≤ B := by simp (disch := decide) only [σ2, σ1, setR_other, setR_same]; unfold Ltw at hB; omega
    refine ((c1.seq (c2.seq c3)).out (by simp)).mono ?_
    have k1 := Nat.le_trans (cb_lin 6 2 hq1) (cb_d (d := 1) (d' := 2) (by decide))
    have k2 := Nat.le_trans (cb_lin 6 2 hq2) (cb_d (d := 1) (d' := 2) (by decide))
    have k3 := Nat.le_trans (cb_lin 6 2 hq3) (cb_d (d := 1) (d' := 2) (by decide))
    unfold cb at *; omega
  have hc3 : Clean σ3 := hc.setR _ (by decide) _
  -- Helper: check cwDiff twDW rP
  have hChkP : ∀ (rP : Rg) (hrP : rP ∉ rCF :: tmps) (ρ : Regs NR) (hcρ : Clean ρ),
      ρ twDW ≤ B → ρ rP ≤ B →
      Runs w (ifE (cwDiff twDW rP) (.inc twX1) .skip) ρ w.length
        (setR ρ twX1 (ρ twX1 + if ρ twDW = ρ rP then 1 else 0)) w.length (cb B 300 2) [] := by
    intro rP hrP ρ hcρ hDle hPle
    have hdiff0 : (cwDiff twDW rP).eval ρ = 0 ↔ ρ twDW = ρ rP := by
      simp [cwDiff, Ex.eval]; omega
    refine (ifE_spec (w := w) B (cwDiff twDW rP) (.inc twX1) .skip ρ
      (setR ρ twX1 (ρ twX1 + if ρ twDW = ρ rP then 1 else 0)) w.length w.length 1 []
      (hcρ _ (by decide)) hcρ.tz
      (by intro r hr; simp [cwDiff, Ex.regs] at hr; rcases hr with (rfl | rfl) | (rfl | rfl) <;> first | decide | exact hrP)
      (by simp [cwDiff, Ex.need])
      (by simp [cwDiff, Ex.AllLe, Ex.eval]; omega)
      (fun hz => by
        have heq := hdiff0.mp hz
        simp only [heq, ↓reduceIte]
        exact Runs.inc twX1 ρ w.length)
      (fun hnz => by
        have hne : ρ twDW ≠ ρ rP := fun h => hnz (hdiff0.mpr h)
        simp only [hne, ↓reduceIte, Nat.add_zero]
        have hEq : setR ρ twX1 (ρ twX1) = ρ := by
          funext r; by_cases h : r = twX1; · subst h; simp [setR_same]
          · simp [setR_other _ _ h]
        rw [hEq]; exact (Runs.skip ρ w.length).mono (Nat.zero_le _))).mono ?_
    have h1 : cb B (cwDiff twDW rP).cc (cwDiff twDW rP).dd ≤ cb B 200 2 :=
      Nat.le_trans (cb_c (by simp [cwDiff, Ex.cc])) (cb_d (by simp [cwDiff, Ex.dd]))
    have h2 : 6 * B + 6 + 1 ≤ cb B 20 2 :=
      Nat.le_trans (cb_lin (B := B) 6 7 (Nat.le_refl B)) (Nat.le_trans (cb_c (c' := 20) (by decide)) (cb_d (d := 1) (d' := 2) (by decide)))
    unfold cb at *; omega
  have hDWle : σ twDW ≤ B := by
    rw [hDW]; cases ho : ownerAt c t u with
    | none => simp [ownerEnc]
    | some s => have := ownerAt_lt c t u s ho; simp [ownerEnc]; omega
  have hP0le : σ twP0 ≤ B := by
    rw [hPar.1]; rcases hps : parentsAt c t with _ | ⟨a, _⟩
    · simp [parentsEnc]
    · have := parentsAt_lt c t a (by rw [hps]; simp); simp [parentsEnc]; omega
  have hP1le : σ twP1 ≤ B := by
    rw [hPar.2.1]; rcases hps : parentsAt c t with _ | ⟨_, _ | ⟨b, _⟩⟩
    · simp [parentsEnc]
    · simp [parentsEnc]
    · have := parentsAt_lt c t b (by rw [hps]; simp); simp [parentsEnc]; omega
  have hP2le : σ twP2 ≤ B := by
    rw [hPar.2.2]; rcases hps : parentsAt c t with _ | ⟨_, _ | ⟨_, _ | ⟨d, _⟩⟩⟩
    · simp [parentsEnc]
    · simp [parentsEnc]
    · simp [parentsEnc]
    · have := parentsAt_lt c t d (by rw [hps]; simp); simp [parentsEnc]; omega
  let iP := if σ twDW = 0 then 0 else
    (if σ twDW = σ twP0 then 1 else 0) + (if σ twDW = σ twP1 then 1 else 0) + (if σ twDW = σ twP2 then 1 else 0)
  let v := iG + iP
  have hIfDW : Runs w (ifE (.reg twDW) .skip
      (.seq (ifE (cwDiff twDW twP0) (.inc twX1) .skip)
        (.seq (ifE (cwDiff twDW twP1) (.inc twX1) .skip)
          (ifE (cwDiff twDW twP2) (.inc twX1) .skip))))
      σ3 w.length (setR σ twX1 v) w.length (cb B 1000 2) [] := by
    refine (ifE_spec (w := w) B (.reg twDW) .skip _ σ3 (setR σ twX1 v) w.length w.length (cb B 900 2) []
      (hc3 _ (by decide)) hc3.tz (by intro r hr; simp [Ex.regs] at hr; subst hr; decide) (by simp [Ex.need])
      (by simp (disch := decide) only [Ex.AllLe, σ3, setR_other]; exact hDWle)
      (fun hz => by
        have hdz : σ twDW = 0 := by simp (disch := decide) only [Ex.eval, σ3, setR_other] at hz; exact hz
        have hvEq : v = iG := by simp [v, iP, hdz]
        rw [hvEq]; exact (Runs.skip σ3 w.length).mono (Nat.zero_le _))
      (fun hnz => by
        have hdnz : σ twDW ≠ 0 := by simp (disch := decide) only [Ex.eval, σ3, setR_other] at hnz; exact hnz
        have p0 := hChkP twP0 (by decide) σ3 hc3 (by simp (disch := decide) only [σ3, setR_other]; exact hDWle)
          (by simp (disch := decide) only [σ3, setR_other]; exact hP0le)
        let ρ1 := setR σ3 twX1 (σ3 twX1 + if σ3 twDW = σ3 twP0 then 1 else 0)
        have hcρ1 : Clean ρ1 := hc3.setR _ (by decide) _
        have p1 := hChkP twP1 (by decide) ρ1 hcρ1 (by simp (disch := decide) only [ρ1, σ3, setR_other]; exact hDWle)
          (by simp (disch := decide) only [ρ1, σ3, setR_other]; exact hP1le)
        let ρ2 := setR ρ1 twX1 (ρ1 twX1 + if ρ1 twDW = ρ1 twP1 then 1 else 0)
        have hcρ2 : Clean ρ2 := hcρ1.setR _ (by decide) _
        have p2 := hChkP twP2 (by decide) ρ2 hcρ2 (by simp (disch := decide) only [ρ2, ρ1, σ3, setR_other]; exact hDWle)
          (by simp (disch := decide) only [ρ2, ρ1, σ3, setR_other]; exact hP2le)
        have hEnd : setR ρ2 twX1 (ρ2 twX1 + if ρ2 twDW = ρ2 twP2 then 1 else 0) = setR σ twX1 v := by
          funext r; by_cases hx : r = twX1
          · subst hx
            simp (disch := decide) only [ρ2, ρ1, σ3, setR_other, setR_same, v, iP, hdnz, ↓reduceIte]
            omega
          · simp [ρ2, ρ1, σ3, setR_other _ _ hx]
        rw [hEnd] at p2
        refine ((p0.seq (p1.seq p2)).out (by simp)).mono ?_
        unfold cb at *; omega)).mono ?_
    have h1 : cb B (Ex.reg twDW).cc (Ex.reg twDW).dd ≤ cb B 20 2 :=
      Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
    have h2 : 6 * B + 6 ≤ cb B 20 2 :=
      Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (Nat.le_trans (cb_c (c' := 20) (by decide)) (cb_d (d := 1) (d' := 2) (by decide)))
    unfold cb at *; omega
  -- Prove v ≠ 0 ↔ u ∈ workBagAt c t
  have hvIff : v ≠ 0 ↔ u ∈ workBagAt c t := by
    have hget : c.gates[t]? = some c.gates[t] := List.getElem?_eq_getElem ht
    have hmem : u ∈ workBagAt c t ↔ stepWorkPred (ownerAt c t) c.gates[t] u = true := by
      simp [workBagAt, hget, stepWorkBag, List.mem_finRange]
    rw [hmem]
    unfold stepWorkPred
    rw [Bool.or_eq_true]
    have hgIff : iG ≠ 0 ↔ gateTouches u c.gates[t] = true := by
      have hv2' : v2 > 0 ↔ gateTouches u c.gates[t] = true := by
        have := hv2; simp only [show σ twT = t from rfl, hget] at this; exact this
      rw [← hv2']; simp only [iG]; split <;> omega
    have hpIff : iP ≠ 0 ↔ (match ownerAt c t u with | none => false | some s => decide (s ∈ stepParents (ownerAt c t) c.gates[t])) = true := by
      have hpsEq : parentsAt c t = stepParents (ownerAt c t) c.gates[t] := by simp [parentsAt, hget]
      have hpsLen : (parentsAt c t).length ≤ 3 := parentsAt_length_le c t
      cases ho : ownerAt c t u with
      | none =>
        have hdw0 : σ twDW = 0 := by rw [hDW, ho]; rfl
        simp [iP, hdw0]
      | some s =>
        have hdwS : σ twDW = s + 1 := by rw [hDW, ho]; rfl
        rw [← hpsEq]
        simp only [iP, hdwS, Nat.succ_ne_zero, ↓reduceIte, hPar.1, hPar.2.1, hPar.2.2, decide_eq_true_eq]
        rcases hps : parentsAt c t with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | _⟩⟩⟩
        · simp [parentsEnc]
        · simp only [parentsEnc, List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil,
            Option.map_some, Option.map_none, Option.getD_some, Option.getD_none, List.mem_cons, List.not_mem_nil, or_false]
          by_cases h1 : s = a <;> simp [h1]
        · simp only [parentsEnc, List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil,
            Option.map_some, Option.map_none, Option.getD_some, Option.getD_none, List.mem_cons, List.not_mem_nil, or_false]
          by_cases h1 : s = a <;> by_cases h2 : s = b <;> simp [h1, h2]
        · simp only [parentsEnc, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.map_some, Option.getD_some, List.mem_cons, List.not_mem_nil, or_false]
          by_cases h1 : s = a <;> by_cases h2 : s = b <;> by_cases h3 : s = d <;> simp [h1, h2, h3]
        · exfalso; rw [hps] at hpsLen; simp at hpsLen
    have : v ≠ 0 ↔ iG ≠ 0 ∨ iP ≠ 0 := by dsimp only [v]; omega
    rw [this, hgIff, hpIff]; rfl
  have hvLe : v ≤ 4 := by
    have : iG ≤ 1 := by dsimp only [iG]; split <;> omega
    have : iP ≤ 3 := by
      dsimp only [iP]; split
      · omega
      · have a0 : (if σ twDW = σ twP0 then 1 else 0) ≤ 1 := by split <;> omega
        have a1 : (if σ twDW = σ twP1 then 1 else 0) ≤ 1 := by split <;> omega
        have a2 : (if σ twDW = σ twP2 then 1 else 0) ≤ 1 := by split <;> omega
        omega
    dsimp only [v]; omega
  refine ⟨v, hvIff, hvLe, ?_⟩
  refine ((hScanRun.seq (hIfG.seq (hClr.seq hIfDW))).out (out' := []) (by simp)).mono ?_
  have hd : cb B 1150 2 ≤ cb B 1150 3 := cb_d (by decide)
  unfold cb at *; omega

/-- Check whether wire `twA` survives after step `twT` (`w = c.output ∨ gatesTouch w (c.gates.drop (t + 1))`).
    Sets `twX1 > 0` iff true. -/
def twCheckOut : Stmt NR :=
  .seq (ifE (cwDiff twA rOQ) (.inc twX1) .skip)
    (.seq (.inc twT)
      (.seq (cwScanWire twT twA)
        (.seq (.dec twT)
          (.seq (ifE (.reg cwQ3) .skip (.inc twX1))
            (.seq (clear cwQ1) (.seq (clear cwQ2) (clear cwQ3)))))))

private theorem twCheckOut_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (σ : Regs NR) (p : Nat) (hc : Clean σ)
    (hOQ : σ rOQ = c.output.val)
    (hScan0 : σ rFL = 0 ∧ σ rG1 = 0 ∧ σ rG2 = 0 ∧ σ rG3 = 0)
    (hQ0 : σ cwQ1 = 0 ∧ σ cwQ2 = 0 ∧ σ cwQ3 = 0 ∧ σ cwQ4 = 0)
    (hX1 : σ twX1 = 0) (hp : p ≤ B) (ht : σ twT < Ltw c) (hw : σ twA < n + c.ancillas)
    (hB : 20 * (n + c.ancillas + Ltw c + (encodeQuantumCircuit c).length + 20) ≤ B) :
    ∃ v, (v ≠ 0 ↔ (decide (⟨σ twA, hw⟩ = c.output) || gatesTouch ⟨σ twA, hw⟩ (c.gates.drop (σ twT + 1))) = true) ∧
      v ≤ 2 ∧
      Runs (encodeQuantumCircuit c) twCheckOut σ p (setR σ twX1 v) (encodeQuantumCircuit c).length
        (cb B 4000 3) [] := by
  set w := encodeQuantumCircuit c
  set t := σ twT
  set u : Fin (n + c.ancillas) := ⟨σ twA, hw⟩
  let iO := if σ twA = σ rOQ then 1 else 0
  have hDiff0 : (cwDiff twA rOQ).eval σ = 0 ↔ σ twA = σ rOQ := by simp [cwDiff, Ex.eval]; omega
  have hIfO : Runs w (ifE (cwDiff twA rOQ) (.inc twX1) .skip) σ p (setR σ twX1 iO) p (cb B 300 2) [] := by
    refine (ifE_spec (w := w) B (cwDiff twA rOQ) (.inc twX1) .skip σ (setR σ twX1 iO) p p 1 []
      (hc _ (by decide)) hc.tz (by intro r hr; simp [cwDiff, Ex.regs] at hr; rcases hr with (rfl | rfl) | (rfl | rfl) <;> decide)
      (by simp [cwDiff, Ex.need])
      (by simp [cwDiff, Ex.AllLe, Ex.eval, hOQ]; have := c.output.isLt; omega)
      (fun hz => by
        have heq := hDiff0.mp hz
        simp only [iO, heq, ↓reduceIte]
        have h := Runs.inc (w := w) twX1 σ p
        rw [hX1] at h; exact h)
      (fun hnz => by
        have hne : σ twA ≠ σ rOQ := fun h => hnz (hDiff0.mpr h)
        simp only [iO, hne, ↓reduceIte]
        have hEq : setR σ twX1 0 = σ := by
          funext r; by_cases h : r = twX1; · subst h; simp [setR_same, hX1]
          · simp [setR_other _ _ h]
        rw [hEq]; exact (Runs.skip σ p).mono (Nat.zero_le _))).mono ?_
    have h1 : cb B (cwDiff twA rOQ).cc (cwDiff twA rOQ).dd ≤ cb B 200 2 :=
      Nat.le_trans (cb_c (by simp [cwDiff, Ex.cc])) (cb_d (by simp [cwDiff, Ex.dd]))
    have h2 : 6 * B + 6 + 1 ≤ cb B 20 2 :=
      Nat.le_trans (cb_lin (B := B) 6 7 (Nat.le_refl B)) (Nat.le_trans (cb_c (c' := 20) (by decide)) (cb_d (d := 1) (d' := 2) (by decide)))
    unfold cb at *; omega
  let σ1 := setR σ twX1 iO
  have hIncT := Runs.inc (w := w) twT σ1 p
  let σ2 := setR σ1 twT (σ1 twT + 1)
  have hc2 : Clean σ2 := (hc.setR _ (by decide) _).setR _ (by decide) _
  have h2T : σ2 twT = t + 1 := by simp (disch := decide) only [σ2, σ1, setR_other, setR_same, t]
  have h2A : σ2 twA = σ twA := by simp (disch := decide) only [σ2, σ1, setR_other]
  have hScan := cwScanWire_spec c B twT twA (by decide) (by decide) (by decide) (by decide)
    σ2 p hc2
    ⟨by simp (disch := decide) only [σ2, σ1, setR_other, hScan0.1],
     by simp (disch := decide) only [σ2, σ1, setR_other, hScan0.2.1],
     by simp (disch := decide) only [σ2, σ1, setR_other, hScan0.2.2.1],
     by simp (disch := decide) only [σ2, σ1, setR_other, hScan0.2.2.2]⟩
    ⟨by simp (disch := decide) only [σ2, σ1, setR_other, hQ0.1],
     by simp (disch := decide) only [σ2, σ1, setR_other, hQ0.2.1],
     by simp (disch := decide) only [σ2, σ1, setR_other, hQ0.2.2.1],
     by simp (disch := decide) only [σ2, σ1, setR_other, hQ0.2.2.2]⟩
    hp (by rw [h2A]; exact hw) (by rw [h2T]; have hLdef : c.gates.length = Ltw c := rfl; rw [hLdef]; change 2 * (n + c.ancillas) + Ltw c + (t + 1) + w.length + 20 ≤ B; omega)
  rcases hScan with ⟨v1, v2, v3, _, _, hv3, hv1le, hv2le, hv3le, hScanRun⟩
  let σ3 := setR (setR (setR σ2 cwQ1 v1) cwQ2 v2) cwQ3 v3
  have hDecT : Runs w (.dec twT) σ3 w.length (setR σ3 twT t) w.length 2 [] := by
    have h := Runs.dec (w := w) twT σ3 w.length
    have h3T : σ3 twT = t + 1 := by simp (disch := decide) only [σ3, setR_other, h2T]
    rw [h3T] at h; simpa using h
  let σ4 := setR σ3 twT t
  have hc4 : Clean σ4 := (((hc2.setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _
  have h4Q3 : σ4 cwQ3 = v3 := by simp (disch := decide) only [σ4, σ3, setR_other, setR_same]
  let iF := if v3 = 0 then 0 else 1
  let v := iO + iF
  have hIfF : Runs w (ifE (.reg cwQ3) .skip (.inc twX1)) σ4 w.length (setR σ4 twX1 v) w.length (cb B 100 2) [] := by
    refine (ifE_spec (w := w) B (.reg cwQ3) .skip (.inc twX1) σ4 (setR σ4 twX1 v) w.length w.length 1 []
      (hc4 _ (by decide)) hc4.tz (by intro r hr; simp [Ex.regs] at hr; subst hr; decide) (by simp [Ex.need])
      (by simp [Ex.AllLe, h4Q3]; unfold Ltw at hB; omega)
      (fun hz => by
        simp only [Ex.eval, h4Q3] at hz
        have : v = iO := by simp [v, iF, hz]
        rw [this]
        have hEq : setR σ4 twX1 iO = σ4 := by
          funext r; by_cases h : r = twX1
          · subst h; simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other, setR_same]
          · simp [setR_other _ _ h]
        rw [hEq]; exact (Runs.skip σ4 w.length).mono (Nat.zero_le _))
      (fun hnz => by
        simp only [Ex.eval, h4Q3] at hnz
        have : v = iO + 1 := by simp [v, iF, hnz]
        rw [this]
        have hInc := Runs.inc (w := w) twX1 σ4 w.length
        have hEq : setR σ4 twX1 (σ4 twX1 + 1) = setR σ4 twX1 (iO + 1) := by
          have : σ4 twX1 = iO := by simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other, setR_same]
          rw [this]
        rw [hEq] at hInc; exact hInc)).mono ?_
    have h1 : cb B (Ex.reg cwQ3).cc (Ex.reg cwQ3).dd ≤ cb B 20 2 :=
      Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
    have h2 : 6 * B + 6 + 1 ≤ cb B 20 2 :=
      Nat.le_trans (cb_lin (B := B) 6 7 (Nat.le_refl B)) (Nat.le_trans (cb_c (c' := 20) (by decide)) (cb_d (d := 1) (d' := 2) (by decide)))
    unfold cb at *; omega
  let σ5 := setR σ4 twX1 v
  have c1 := clear_spec (w := w) cwQ1 σ5 w.length
  have c2 := clear_spec (w := w) cwQ2 (setR σ5 cwQ1 0) w.length
  have c3 := clear_spec (w := w) cwQ3 (setR (setR σ5 cwQ1 0) cwQ2 0) w.length
  have hClrEq : setR (setR (setR σ5 cwQ1 0) cwQ2 0) cwQ3 0 = setR σ twX1 v := by
    funext r
    by_cases h3 : r = cwQ3; · subst h3; simp (disch := decide) only [setR_other, setR_same, hQ0.2.2.1]
    by_cases h2 : r = cwQ2; · subst h2; simp (disch := decide) only [setR_other, setR_same, hQ0.2.1]
    by_cases h1 : r = cwQ1; · subst h1; simp (disch := decide) only [setR_other, setR_same, hQ0.1]
    by_cases hx : r = twX1; · subst hx; simp (disch := decide) only [σ5, setR_other, setR_same]
    by_cases ht' : r = twT; · subst ht'; simp (disch := decide) only [σ5, σ4, setR_other, setR_same, t]
    simp [σ5, σ4, σ3, σ2, σ1, setR_other _ _ h3, setR_other _ _ h2, setR_other _ _ h1, setR_other _ _ hx, setR_other _ _ ht']
  rw [hClrEq] at c3
  have hClr : Runs w (.seq (clear cwQ1) (.seq (clear cwQ2) (clear cwQ3))) σ5 w.length (setR σ twX1 v) w.length (cb B 50 2) [] := by
    have hq1 : σ5 cwQ1 ≤ B := by simp (disch := decide) only [σ5, σ4, σ3, setR_other, setR_same]; unfold Ltw at hB; omega
    have hq2 : setR σ5 cwQ1 0 cwQ2 ≤ B := by simp (disch := decide) only [σ5, σ4, σ3, setR_other, setR_same]; unfold Ltw at hB; omega
    have hq3 : setR (setR σ5 cwQ1 0) cwQ2 0 cwQ3 ≤ B := by simp (disch := decide) only [σ5, σ4, σ3, setR_other, setR_same]; unfold Ltw at hB; omega
    refine ((c1.seq (c2.seq c3)).out (by simp)).mono ?_
    have k1 := Nat.le_trans (cb_lin 6 2 hq1) (cb_d (d := 1) (d' := 2) (by decide))
    have k2 := Nat.le_trans (cb_lin 6 2 hq2) (cb_d (d := 1) (d' := 2) (by decide))
    have k3 := Nat.le_trans (cb_lin 6 2 hq3) (cb_d (d := 1) (d' := 2) (by decide))
    unfold cb at *; omega
  have hvIff : v ≠ 0 ↔ (decide (u = c.output) || gatesTouch u (c.gates.drop (t + 1))) = true := by
    rw [Bool.or_eq_true, decide_eq_true_eq]
    have hO : iO ≠ 0 ↔ u = c.output := by
      simp only [iO, hOQ, Fin.ext_iff, u]; split <;> omega
    have hF : iF ≠ 0 ↔ gatesTouch u (c.gates.drop (t + 1)) = true := by
      have hv3' : v3 > 0 ↔ gatesTouch u (c.gates.drop (t + 1)) = true := by
        simpa [h2T, h2A, u] using hv3
      rw [← hv3']; simp only [iF]; split <;> omega
    have : v ≠ 0 ↔ iO ≠ 0 ∨ iF ≠ 0 := by dsimp only [v]; omega
    rw [this, hO, hF]
  have hvLe : v ≤ 2 := by
    have : iO ≤ 1 := by dsimp only [iO]; split <;> omega
    have : iF ≤ 1 := by dsimp only [iF]; split <;> omega
    dsimp only [v]; omega
  refine ⟨v, hvIff, hvLe, ?_⟩
  refine ((hIfO.seq (hIncT.seq (hScanRun.seq (hDecT.seq (hIfF.seq hClr))))).out (by simp)).mono ?_
  have hd : cb B 450 2 ≤ cb B 450 3 := cb_d (by decide)
  have h2 : 3 ≤ cb B 10 3 := Nat.le_trans (by decide) (le_cb B 10 3)
  unfold cb at *; omega

/-- Partial `OwnerArr` invariant during the wire loop `w = 0 .. K - 1` at step `t`. -/
def OwnerArrStep {n : Nat} (c : QuantumCircuit n) (t K : Nat) (A : Arrs) : Prop :=
  (∀ t' ≤ t, ∀ w : Fin (n + c.ancillas), ∀ s < Ltw c,
    A 0 (twOwnerIdx c t' w.val s) = decide (ownerAt c t' w = some s)) ∧
  (∀ t' < t, ∀ w : Fin (n + c.ancillas),
    A 0 (twOwnerIdx c t' w.val (Ltw c)) = decide (w ∈ workBagAt c t')) ∧
  (∀ w : Fin (n + c.ancillas), w.val < K →
    A 0 (twOwnerIdx c t w.val (Ltw c)) = decide (w ∈ workBagAt c t) ∧
    ∀ s < Ltw c, A 0 (twOwnerIdx c (t + 1) w.val s) = decide (ownerAt c (t + 1) w = some s)) ∧
  (∀ w < Mtw c, K ≤ w →
    A 0 (twOwnerIdx c t w (Ltw c)) = false ∧
    ∀ s < Ltw c, A 0 (twOwnerIdx c (t + 1) w s) = false) ∧
  (∀ t', t + 1 < t' → ∀ w < Mtw c, ∀ s < Ltw c, A 0 (twOwnerIdx c t' w s) = false) ∧
  (∀ t', t + 1 ≤ t' → ∀ w < Mtw c, A 0 (twOwnerIdx c t' w (Ltw c)) = false)

private theorem ownerArrStep_zero {n : Nat} (c : QuantumCircuit n) (t : Nat) (A : Arrs)
    (h : OwnerArr c t A) : OwnerArrStep c t 0 A :=
  ⟨h.1, h.2.1, fun _ hw => absurd hw (Nat.not_lt_zero _),
   fun w hw _ => ⟨h.2.2.2 t (Nat.le_refl _) w hw, fun s hs => h.2.2.1 (t + 1) (by omega) w hw s hs⟩,
   fun t' ht' w hw s hs => h.2.2.1 t' (by omega) w hw s hs,
   fun t' ht' w hw => h.2.2.2 t' (by omega) w hw⟩

private theorem ownerArrStep_done {n : Nat} (c : QuantumCircuit n) (t : Nat) (A : Arrs)
    (h : OwnerArrStep c t (Mtw c) A) : OwnerArr c (t + 1) A := by
  refine ⟨?_, ?_, h.2.2.2.2.1, h.2.2.2.2.2⟩
  · intro t' ht' w s hs
    by_cases heq : t' = t + 1
    · subst heq; exact (h.2.2.1 w w.isLt).2 s hs
    · exact h.1 t' (by omega) w s hs
  · intro t' ht' w
    by_cases heq : t' = t
    · subst heq; exact (h.2.2.1 w w.isLt).1
    · exact h.2.1 t' (by omega) w

/-- Update `arr 0` for wire `twA` at step `twT` (workBag bit + step `t + 1` owner bit).
    Preserves all registers and `arr 1`. -/
def twBuildWire : ArrStmt NR :=
  .seq (twLookupOwner twT twA twDW)
    (.seq (.base twCheckWork)
      (.seq
        (twIfEArr (.reg twX1)
          (twIfEArr (.reg twDW) (.base .skip)
            (twSetBitEx 0 (.add (.mul (.add (.mul (.add (.reg twT) (.const 1)) (.reg rM)) (.reg twA))
              (.add (.reg cwL) (.const 1))) (.sub (.reg twDW) (.const 1)))))
          (.seq (.base (clear twX1))
            (.seq (twSetBitEx 0 (.add (.mul (.add (.mul (.reg twT) (.reg rM)) (.reg twA))
              (.add (.reg cwL) (.const 1))) (.reg cwL)))
              (.seq (.base twCheckOut)
                (twIfEArr (.reg twX1) (.base .skip)
                  (.seq (.base (clear twX1))
                    (twSetBitEx 0 (.add (.mul (.add (.mul (.add (.reg twT) (.const 1)) (.reg rM)) (.reg twA))
                      (.add (.reg cwL) (.const 1))) (.reg twT)))))))))
        (.base (clear twDW))))

private theorem twBuildWire_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (σ : Regs NR) (p : Nat) (A : Arrs) (hc : Clean σ)
    (hStep : OwnerArrStep c (σ twT) (σ twA) A)
    (hM : σ rM = Mtw c) (hL : σ cwL = Ltw c) (hOQ : σ rOQ = c.output.val)
    (hScan0 : σ rFL = 0 ∧ σ rG1 = 0 ∧ σ rG2 = 0 ∧ σ rG3 = 0)
    (hQ0 : σ cwQ1 = 0 ∧ σ cwQ2 = 0 ∧ σ cwQ3 = 0 ∧ σ cwQ4 = 0 ∧ σ cwQ5 = 0)
    (hZ : σ twDW = 0 ∧ σ twX1 = 0)
    (hp : p ≤ B) (ht : σ twT < Ltw c) (hw : σ twA < Mtw c)
    (hPar : σ twP0 = (parentsEnc (parentsAt c (σ twT))).2.1 ∧
            σ twP1 = (parentsEnc (parentsAt c (σ twT))).2.2.1 ∧
            σ twP2 = (parentsEnc (parentsAt c (σ twT))).2.2.2)
    (hB : 20 * (n + c.ancillas + (Ltw c + 1) * Mtw c * (Ltw c + 1) + (encodeQuantumCircuit c).length + 20) ≤ B) :
    ∃ A', OwnerArrStep c (σ twT) (σ twA + 1) A' ∧ (∀ i, A' 1 i = A 1 i) ∧
      ArrRuns (encodeQuantumCircuit c) twBuildWire σ p A σ (encodeQuantumCircuit c).length A' (cb B 20000 3) [] := by
  set w := encodeQuantumCircuit c
  set t := σ twT
  set u : Fin (n + c.ancillas) := ⟨σ twA, hw⟩
  have hMpos : 1 ≤ Mtw c := by have := c.output.isLt; unfold Mtw; omega
  have hLleB : Ltw c ≤ (Ltw c + 1) * Mtw c * (Ltw c + 1) := by
    have h1 : Ltw c + 1 ≤ (Ltw c + 1) * Mtw c := Nat.le_mul_of_pos_right _ hMpos
    have h2 : (Ltw c + 1) * Mtw c ≤ (Ltw c + 1) * Mtw c * (Ltw c + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega
  have hIdxLe : ∀ t' ≤ t + 1, ∀ s ≤ Ltw c, twOwnerIdx c t' u.val s ≤ (Ltw c + 1) * Mtw c * (Ltw c + 1) := by
    intro t' ht' s hs
    unfold twOwnerIdx
    have h1 : t' * Mtw c + u.val + 1 ≤ (Ltw c + 1) * Mtw c := by
      have ha : (t' + 1) * Mtw c = t' * Mtw c + Mtw c := by rw [Nat.add_mul, Nat.one_mul]
      have hb : (t' + 1) * Mtw c ≤ (Ltw c + 1) * Mtw c := Nat.mul_le_mul_right _ (by omega)
      have hu' : u.val < Mtw c := u.isLt
      omega
    have h2 : (t' * Mtw c + u.val + 1) * (Ltw c + 1) = (t' * Mtw c + u.val) * (Ltw c + 1) + (Ltw c + 1) := by
      rw [Nat.add_mul, Nat.one_mul]
    have h3 : (t' * Mtw c + u.val + 1) * (Ltw c + 1) ≤ (Ltw c + 1) * Mtw c * (Ltw c + 1) :=
      Nat.mul_le_mul_right _ h1
    omega
  have hLook := twLookupOwner_spec_row c B (Ltw c) twT twA twDW
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    σ p A hc hM hL hQ0.2.1 hQ0.2.2.1 hQ0.2.2.2.1 hZ.1 (by omega) (by omega) hw
    (fun s hs => hStep.1 t (Nat.le_refl _) u s hs)
    (by unfold Mtw at *; omega)
  let σ1 := setR σ twDW (ownerEnc (ownerAt c t u))
  have hc1 : Clean σ1 := hc.setR _ (by decide) _
  have hDWle : ownerEnc (ownerAt c t u) ≤ Ltw c := by
    cases ho : ownerAt c t u with
    | none => simp [ownerEnc]
    | some s => have := ownerAt_lt c t u s ho; simp [ownerEnc]; omega
  have hChk := twCheckWork_spec c B σ1 p hc1
    ⟨by simp (disch := decide) only [σ1, setR_other, hScan0.1],
     by simp (disch := decide) only [σ1, setR_other, hScan0.2.1],
     by simp (disch := decide) only [σ1, setR_other, hScan0.2.2.1],
     by simp (disch := decide) only [σ1, setR_other, hScan0.2.2.2]⟩
    ⟨by simp (disch := decide) only [σ1, setR_other, hQ0.1],
     by simp (disch := decide) only [σ1, setR_other, hQ0.2.1],
     by simp (disch := decide) only [σ1, setR_other, hQ0.2.2.1],
     by simp (disch := decide) only [σ1, setR_other, hQ0.2.2.2.1]⟩
    (by simp (disch := decide) only [σ1, setR_other, hZ.2]) hp
    (by simp (disch := decide) only [σ1, setR_other]; exact ht)
    (by simp (disch := decide) only [σ1, setR_other]; exact hw)
    (by simp (disch := decide) only [σ1, setR_other, setR_same]; rfl)
    ⟨by simp (disch := decide) only [σ1, setR_other]; exact hPar.1,
     by simp (disch := decide) only [σ1, setR_other]; exact hPar.2.1,
     by simp (disch := decide) only [σ1, setR_other]; exact hPar.2.2⟩
    (by change 20 * (n + c.ancillas + Ltw c + w.length + 20) ≤ B; omega)
  rcases hChk with ⟨vW, hvWIff, hvWle, hChkRun⟩
  have hChkArr := ArrRuns.of_base A hChkRun
  let σ2 := setR σ1 twX1 vW
  have hc2 : Clean σ2 := hc1.setR _ (by decide) _
  -- Define target array A' for both branches
  have hget : c.gates[t]? = some c.gates[t] := List.getElem?_eq_getElem ht
  have hownSucc : ownerAt c (t + 1) u = stepOwner c t (ownerAt c t) c.gates[t] u := by
    simp only [ownerAt, hget]
  let A_no : Arrs := match ownerAt c t u with
    | none => A
    | some s => setArr A 0 (twOwnerIdx c (t + 1) u.val s)
  let A_w : Arrs := setArr A 0 (twOwnerIdx c t u.val (Ltw c))
  let A_yes : Arrs :=
    if decide (u = c.output) || gatesTouch u (c.gates.drop (t + 1)) then
      setArr A_w 0 (twOwnerIdx c (t + 1) u.val t)
    else A_w
  let A' : Arrs := if vW = 0 then A_no else A_yes
  have hBr : ArrRuns w
      (twIfEArr (.reg twX1)
        (twIfEArr (.reg twDW) (.base .skip)
          (twSetBitEx 0 (.add (.mul (.add (.mul (.add (.reg twT) (.const 1)) (.reg rM)) (.reg twA))
            (.add (.reg cwL) (.const 1))) (.sub (.reg twDW) (.const 1)))))
        (.seq (.base (clear twX1))
          (.seq (twSetBitEx 0 (.add (.mul (.add (.mul (.reg twT) (.reg rM)) (.reg twA))
            (.add (.reg cwL) (.const 1))) (.reg cwL)))
            (.seq (.base twCheckOut)
              (twIfEArr (.reg twX1) (.base .skip)
                (.seq (.base (clear twX1))
                  (twSetBitEx 0 (.add (.mul (.add (.mul (.add (.reg twT) (.const 1)) (.reg rM)) (.reg twA))
                    (.add (.reg cwL) (.const 1))) (.reg twT)))))))))
      σ2 w.length A σ1 w.length A' (cb B 10000 3) [] := by
    refine (twIfEArr_spec (w := w) B (cb B 9000 3) (.reg twX1) _ _ σ2 σ1 w.length w.length A A' [] hc2
      (by decide) (by simp [Ex.AllLe, σ2, setR_same]; omega)
      (by simp (disch := decide) only [σ2, σ1, setR_other, hQ0.1])
      (by simp (disch := decide) only [σ2, σ1, setR_other, hQ0.2.2.2.2])
      (by simp (disch := decide) only [σ1, setR_other, hQ0.1])
      (by simp (disch := decide) only [σ1, setR_other, hQ0.2.2.2.2]) ?_ ?_).mono ?_
    · -- Branch vW = 0 (not in workBag)
      intro hz
      have hv0 : vW = 0 := by simp [Ex.eval, σ2, setR_same] at hz; exact hz
      have hσ2Eq : σ2 = σ1 := by
        funext r; by_cases h : r = twX1; · subst h; simp (disch := decide) only [σ2, σ1, setR_other, setR_same, hv0, hZ.2]
        · simp [σ2, setR_other _ _ h]
      have hA'Eq : A' = A_no := by simp [A', hv0]
      rw [hσ2Eq, hA'Eq]
      refine (twIfEArr_spec (w := w) B (cb B 1500 2) (.reg twDW) _ _ σ1 σ1 w.length w.length A A_no [] hc1
        (by decide) (by simp [Ex.AllLe, σ1, setR_same]; omega)
        (by simp (disch := decide) only [σ1, setR_other, hQ0.1])
        (by simp (disch := decide) only [σ1, setR_other, hQ0.2.2.2.2])
        (by simp (disch := decide) only [σ1, setR_other, hQ0.1])
        (by simp (disch := decide) only [σ1, setR_other, hQ0.2.2.2.2]) ?_ ?_).mono ?_
      · intro hdw0
        have hoNone : ownerAt c t u = none := by
          simp only [Ex.eval, σ1, setR_same] at hdw0
          cases ho : ownerAt c t u with | none => rfl | some s => simp [ho, ownerEnc] at hdw0
        have hAno : A_no = A := by simp [A_no, hoNone]
        rw [hAno]; exact (ArrRuns.of_base A (Runs.skip σ1 w.length)).mono (Nat.zero_le _)
      · intro hdwNZ
        cases ho : ownerAt c t u with
        | none => simp [Ex.eval, σ1, setR_same, ho, ownerEnc] at hdwNZ
        | some s =>
          have hsLt : s < t := ownerAt_lt c t u s ho
          have hAno : A_no = setArr A 0 (twOwnerIdx c (t + 1) u.val s) := by simp [A_no, ho]
          rw [hAno]
          have hS := twSetBitEx_spec (w := w) B 0
            (.add (.mul (.add (.mul (.add (.reg twT) (.const 1)) (.reg rM)) (.reg twA))
              (.add (.reg cwL) (.const 1))) (.sub (.reg twDW) (.const 1)))
            (by decide) σ1 w.length A hc1 (by simp (disch := decide) only [σ1, setR_other, hQ0.1])
            (by
              have h1 := hIdxLe (t + 1) (Nat.le_refl _) s (by omega)
              have h2 : (t + 1) * Mtw c + u.val ≤ (Ltw c + 1) * Mtw c := by
                have ha := Nat.mul_le_mul_right (Mtw c) (show t + 1 ≤ Ltw c by omega)
                have hb : (Ltw c + 1) * Mtw c = Ltw c * Mtw c + Mtw c := by rw [Nat.add_mul, Nat.one_mul]
                have hu' : u.val < Mtw c := u.isLt; omega
              have h3 : (t + 1) * Mtw c ≤ (Ltw c + 1) * Mtw c := Nat.mul_le_mul_right _ (by omega)
              have h4 : (Ltw c + 1) * Mtw c ≤ (Ltw c + 1) * Mtw c * (Ltw c + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
              simp (disch := decide) only [Ex.AllLe, Ex.eval, σ1, setR_other, setR_same, hM, hL, ho, ownerEnc, Nat.add_sub_cancel]
              rw [show σ twT = t from rfl, show σ twA = u.val from rfl]
              unfold twOwnerIdx at h1; unfold Mtw at *; omega)
            (by decide)
          have hEv : (Ex.add (.mul (.add (.mul (.add (.reg twT) (.const 1)) (.reg rM)) (.reg twA))
              (.add (.reg cwL) (.const 1))) (.sub (.reg twDW) (.const 1))).eval σ1 = twOwnerIdx c (t + 1) u.val s := by
            simp (disch := decide) only [Ex.eval, σ1, setR_other, setR_same, hM, hL, ho, ownerEnc, Nat.add_sub_cancel]; rfl
          rw [hEv] at hS; exact hS.mono (cb_c (by decide))
      · have hcc : cb B (Ex.reg twDW).cc (Ex.reg twDW).dd ≤ cb B 100 3 :=
          Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
        have h6 : 6 * B + 6 + 1 + 10 ≤ cb B 100 3 :=
          Nat.le_trans (cb_lin (B := B) 6 17 (Nat.le_refl B)) (Nat.le_trans (cb_c (c' := 100) (by decide)) (cb_d (d := 1) (d' := 3) (by decide)))
        have hd : cb B 1500 2 ≤ cb B 1500 3 := cb_d (by decide)
        unfold cb at *; omega
    · -- Branch vW ≠ 0 (in workBag)
      intro hnz
      have hvNZ : vW ≠ 0 := by simp [Ex.eval, σ2, setR_same] at hnz; exact hnz
      have hA'Eq : A' = A_yes := by simp [A', hvNZ]
      rw [hA'Eq]
      have hClr1 := ArrRuns.of_base A (clear_spec (w := w) twX1 σ2 w.length)
      have hClr1Eq : setR σ2 twX1 0 = σ1 := by
        funext r; by_cases h : r = twX1; · subst h; simp (disch := decide) only [σ1, setR_other, setR_same, hZ.2]
        · simp [σ2, setR_other _ _ h]
      rw [hClr1Eq] at hClr1
      have hSetW := twSetBitEx_spec (w := w) B 0
        (.add (.mul (.add (.mul (.reg twT) (.reg rM)) (.reg twA)) (.add (.reg cwL) (.const 1))) (.reg cwL))
        (by decide) σ1 w.length A hc1 (by simp (disch := decide) only [σ1, setR_other, hQ0.1])
        (by
          have h1 := hIdxLe t (by omega) (Ltw c) (Nat.le_refl _)
          have h2 : t * Mtw c + u.val ≤ (Ltw c + 1) * Mtw c := by
            have ha := Nat.mul_le_mul_right (Mtw c) (show t ≤ Ltw c by omega)
            have hb : (Ltw c + 1) * Mtw c = Ltw c * Mtw c + Mtw c := by rw [Nat.add_mul, Nat.one_mul]
            have hu' : u.val < Mtw c := u.isLt; omega
          have h3 : t * Mtw c ≤ (Ltw c + 1) * Mtw c := Nat.mul_le_mul_right _ (by omega)
          have h4 : (Ltw c + 1) * Mtw c ≤ (Ltw c + 1) * Mtw c * (Ltw c + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
          simp (disch := decide) only [Ex.AllLe, Ex.eval, σ1, setR_other, hM, hL]
          rw [show σ twT = t from rfl, show σ twA = u.val from rfl]
          unfold twOwnerIdx at h1; unfold Mtw at *; omega)
        (by decide)
      have hEvW : (Ex.add (.mul (.add (.mul (.reg twT) (.reg rM)) (.reg twA)) (.add (.reg cwL) (.const 1))) (.reg cwL)).eval σ1 =
          twOwnerIdx c t u.val (Ltw c) := by
        simp (disch := decide) only [Ex.eval, σ1, setR_other, hM, hL]; rfl
      rw [hEvW] at hSetW
      have hChkO := twCheckOut_spec c B σ1 w.length hc1
        (by simp (disch := decide) only [σ1, setR_other, hOQ])
        ⟨by simp (disch := decide) only [σ1, setR_other, hScan0.1],
         by simp (disch := decide) only [σ1, setR_other, hScan0.2.1],
         by simp (disch := decide) only [σ1, setR_other, hScan0.2.2.1],
         by simp (disch := decide) only [σ1, setR_other, hScan0.2.2.2]⟩
        ⟨by simp (disch := decide) only [σ1, setR_other, hQ0.1],
         by simp (disch := decide) only [σ1, setR_other, hQ0.2.1],
         by simp (disch := decide) only [σ1, setR_other, hQ0.2.2.1],
         by simp (disch := decide) only [σ1, setR_other, hQ0.2.2.2.1]⟩
        (by simp (disch := decide) only [σ1, setR_other, hZ.2]) (by omega)
        (by simp (disch := decide) only [σ1, setR_other]; exact ht)
        (by simp (disch := decide) only [σ1, setR_other]; exact hw)
        (by change 20 * (n + c.ancillas + Ltw c + w.length + 20) ≤ B; omega)
      rcases hChkO with ⟨vO, hvOIff, hvOle, hChkORun⟩
      have hChkOArr := ArrRuns.of_base A_w hChkORun
      let σ3 := setR σ1 twX1 vO
      have hc3 : Clean σ3 := hc1.setR _ (by decide) _
      have hIfO := twIfEArr_spec (w := w) B (cb B 1500 2) (.reg twX1) _ _ σ3 σ1 w.length w.length A_w A_yes [] hc3
        (by decide) (by simp [Ex.AllLe, σ3, setR_same]; omega)
        (by simp (disch := decide) only [σ3, σ1, setR_other, hQ0.1])
        (by simp (disch := decide) only [σ3, σ1, setR_other, hQ0.2.2.2.2])
        (by simp (disch := decide) only [σ1, setR_other, hQ0.1])
        (by simp (disch := decide) only [σ1, setR_other, hQ0.2.2.2.2])
        (fun hvo0 => by
          have hv0' : vO = 0 := by simp [Ex.eval, σ3, setR_same] at hvo0; exact hvo0
          have hfalse : (decide (u = c.output) || gatesTouch u (c.gates.drop (t + 1))) = false := by
            cases hb : (decide (u = c.output) || gatesTouch u (c.gates.drop (t + 1))) with
            | false => rfl
            | true =>
              have : vO ≠ 0 := hvOIff.mpr (by simpa (disch := decide) only [σ1, setR_other] using hb)
              exact absurd hv0' this
          have hσ3Eq : σ3 = σ1 := by
            funext r; by_cases h : r = twX1; · subst h; simp (disch := decide) only [σ3, σ1, setR_other, setR_same, hv0', hZ.2]
            · simp [σ3, setR_other _ _ h]
          have hAy : A_yes = A_w := by simp [A_yes, hfalse]
          rw [hσ3Eq, hAy]; exact (ArrRuns.of_base A_w (Runs.skip σ1 w.length)).mono (Nat.zero_le _))
        (fun hvoNZ => by
          have hvNZ' : vO ≠ 0 := by simp [Ex.eval, σ3, setR_same] at hvoNZ; exact hvoNZ
          have htrue : (decide (u = c.output) || gatesTouch u (c.gates.drop (t + 1))) = true := by
            have := hvOIff.mp hvNZ'; simpa (disch := decide) only [σ1, setR_other] using this
          have hAy : A_yes = setArr A_w 0 (twOwnerIdx c (t + 1) u.val t) := by simp [A_yes, htrue]
          rw [hAy]
          have hClr2 := ArrRuns.of_base A_w (clear_spec (w := w) twX1 σ3 w.length)
          have hClr2Eq : setR σ3 twX1 0 = σ1 := by
            funext r; by_cases h : r = twX1; · subst h; simp (disch := decide) only [σ1, setR_other, setR_same, hZ.2]
            · simp [σ3, setR_other _ _ h]
          rw [hClr2Eq] at hClr2
          have hSetO := twSetBitEx_spec (w := w) B 0
            (.add (.mul (.add (.mul (.add (.reg twT) (.const 1)) (.reg rM)) (.reg twA))
              (.add (.reg cwL) (.const 1))) (.reg twT))
            (by decide) σ1 w.length A_w hc1 (by simp (disch := decide) only [σ1, setR_other, hQ0.1])
            (by
              have h1 := hIdxLe (t + 1) (Nat.le_refl _) t (by omega)
              have h2 : (t + 1) * Mtw c + u.val ≤ (Ltw c + 1) * Mtw c := by
                have ha := Nat.mul_le_mul_right (Mtw c) (show t + 1 ≤ Ltw c by omega)
                have hb : (Ltw c + 1) * Mtw c = Ltw c * Mtw c + Mtw c := by rw [Nat.add_mul, Nat.one_mul]
                have hu' : u.val < Mtw c := u.isLt; omega
              have h3 : (t + 1) * Mtw c ≤ (Ltw c + 1) * Mtw c := Nat.mul_le_mul_right _ (by omega)
              have h4 : (Ltw c + 1) * Mtw c ≤ (Ltw c + 1) * Mtw c * (Ltw c + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
              simp (disch := decide) only [Ex.AllLe, Ex.eval, σ1, setR_other, hM, hL]
              rw [show σ twT = t from rfl, show σ twA = u.val from rfl]
              unfold twOwnerIdx at h1; unfold Mtw at *; omega)
            (by decide)
          have hEvO : (Ex.add (.mul (.add (.mul (.add (.reg twT) (.const 1)) (.reg rM)) (.reg twA))
              (.add (.reg cwL) (.const 1))) (.reg twT)).eval σ1 = twOwnerIdx c (t + 1) u.val t := by
            simp (disch := decide) only [Ex.eval, σ1, setR_other, hM, hL]; rfl
          rw [hEvO] at hSetO
          refine ArrRuns.out ((hClr2.seq hSetO).mono ?_) (by simp)
          have hc2 : 6 * σ3 twX1 + 2 ≤ cb B 100 2 := by
            have : σ3 twX1 = vO := by simp [σ3, setR_same]
            rw [this]; exact Nat.le_trans (by omega) (le_cb B 100 2)
          unfold cb at *; omega)
      refine ArrRuns.out ((hClr1.seq (hSetW.seq (hChkOArr.seq hIfO))).mono ?_) (by simp)
      have hc1' : 6 * σ2 twX1 + 2 ≤ cb B 100 3 := by
        have : σ2 twX1 = vW := by simp [σ2, setR_same]
        rw [this]; exact Nat.le_trans (by omega) (le_cb B 100 3)
      have hcc : cb B (Ex.reg twX1).cc (Ex.reg twX1).dd ≤ cb B 100 3 :=
        Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
      have h6 : 6 * B + 6 + 1 + 10 ≤ cb B 100 3 :=
        Nat.le_trans (cb_lin (B := B) 6 17 (Nat.le_refl B)) (Nat.le_trans (cb_c (c' := 100) (by decide)) (cb_d (d := 1) (d' := 3) (by decide)))
      have hd1 : cb B 1000 2 ≤ cb B 1000 3 := cb_d (by decide)
      have hd2 : cb B 1500 2 ≤ cb B 1500 3 := cb_d (by decide)
      unfold cb at *; omega
    · have hcc : cb B (Ex.reg twX1).cc (Ex.reg twX1).dd ≤ cb B 100 3 :=
        Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
      have h6 : 6 * B + 6 + 1 + 10 ≤ cb B 100 3 :=
        Nat.le_trans (cb_lin (B := B) 6 17 (Nat.le_refl B)) (Nat.le_trans (cb_c (c' := 100) (by decide)) (cb_d (d := 1) (d' := 3) (by decide)))
      unfold cb at *; omega
  -- Final clear twDW
  have hClrDW := ArrRuns.of_base A' (clear_spec (w := w) twDW σ1 w.length)
  have hClrDWEq : setR σ1 twDW 0 = σ := by
    funext r; by_cases h : r = twDW; · subst h; simp [setR_same, hZ.1]
    · simp [σ1, setR_other _ _ h]
  rw [hClrDWEq] at hClrDW
  -- Prove OwnerArrStep c t (u.val + 1) A' and A' 1 = A 1
  have hPres : ∀ idx, (idx ≠ twOwnerIdx c t u.val (Ltw c) ∧ ∀ s < Ltw c, idx ≠ twOwnerIdx c (t + 1) u.val s) →
      A' 0 idx = A 0 idx := by
    intro idx ⟨h1, h2⟩
    dsimp only [A']
    split
    · dsimp only [A_no]
      cases ho : ownerAt c t u with
      | none => rfl
      | some s =>
        have hs : s < Ltw c := Nat.lt_trans (ownerAt_lt c t u s ho) ht
        simp [setArr, h2 s hs]
    · dsimp only [A_yes]
      split
      · simp [setArr, A_w, h1, h2 t ht]
      · simp [setArr, A_w, h1]
  have hU_mem : vW ≠ 0 ↔ u ∈ workBagAt c t := by
    simpa (disch := decide) only [σ1, setR_other] using hvWIff
  have hU_stepWork : stepWorkPred (ownerAt c t) c.gates[t] u = decide (u ∈ workBagAt c t) := by
    simp [workBagAt, hget, stepWorkBag, List.mem_finRange]
  refine ⟨A', ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t' ht' w' s hs
      rw [hPres]
      · exact hStep.1 t' ht' w' s hs
      · constructor
        · intro heq; have ⟨_, _, h3⟩ := twOwnerIdx_inj c w'.isLt u.isLt (by omega) (Nat.le_refl _) heq; omega
        · intro s' hs' heq; have ⟨h1, _, _⟩ := twOwnerIdx_inj c w'.isLt u.isLt (by omega) (by omega) heq; omega
    · intro t' ht' w'
      rw [hPres]
      · exact hStep.2.1 t' ht' w'
      · constructor
        · intro heq; have ⟨h1, _, _⟩ := twOwnerIdx_inj c w'.isLt u.isLt (Nat.le_refl _) (Nat.le_refl _) heq; omega
        · intro s' hs' heq; have ⟨_, _, h3⟩ := twOwnerIdx_inj c w'.isLt u.isLt (Nat.le_refl _) (by omega) heq; omega
    · intro w' hw'
      by_cases hwu : w'.val = u.val
      · have hweq : w' = u := Fin.ext hwu; subst hweq
        by_cases hv : vW = 0
        · have hnot : u ∉ workBagAt c t := fun h => (hU_mem.mpr h) hv
          have hwp : stepWorkPred (ownerAt c t) c.gates[t] u = false := by
            rw [hU_stepWork]; simp [hnot]
          have hownEq : ownerAt c (t + 1) u = ownerAt c t u := by
            rw [hownSucc]; simp [stepOwner, hwp]
          constructor
          · simp only [A', hv, ↓reduceIte, A_no, hnot, decide_false]
            cases ho : ownerAt c t u with
            | none => exact (hStep.2.2.2.1 u.val u.isLt (Nat.le_refl _)).1
            | some s =>
              have hs : s < Ltw c := Nat.lt_trans (ownerAt_lt c t u s ho) ht
              have hne : twOwnerIdx c t u.val (Ltw c) ≠ twOwnerIdx c (t + 1) u.val s := by
                intro heq; have ⟨_, _, h3⟩ := twOwnerIdx_inj c u.isLt u.isLt (Nat.le_refl _) (by omega) heq; omega
              simp [setArr, hne, (hStep.2.2.2.1 u.val u.isLt (Nat.le_refl _)).1]
          · intro s hs
            rw [hownEq]
            simp only [A', hv, ↓reduceIte, A_no]
            cases ho : ownerAt c t u with
            | none => simp [(hStep.2.2.2.1 u.val u.isLt (Nat.le_refl _)).2 s hs]
            | some s0 =>
              have hs0 : s0 < Ltw c := Nat.lt_trans (ownerAt_lt c t u s0 ho) ht
              by_cases hss : s0 = s
              · subst hss; simp [setArr]
              · have hne : twOwnerIdx c (t + 1) u.val s ≠ twOwnerIdx c (t + 1) u.val s0 := by
                  intro heq; have ⟨_, _, h3⟩ := twOwnerIdx_inj c u.isLt u.isLt (by omega) (by omega) heq; exact hss h3.symm
                simp [setArr, hne, hss, (hStep.2.2.2.1 u.val u.isLt (Nat.le_refl _)).2 s hs]
        · have hin : u ∈ workBagAt c t := hU_mem.mp hv
          have hwp : stepWorkPred (ownerAt c t) c.gates[t] u = true := by
            rw [hU_stepWork]; simp [hin]
          constructor
          · simp only [A', hv, ↓reduceIte, A_yes, hin, decide_true]
            split <;> simp [setArr, A_w]
          · intro s hs
            rw [hownSucc]; unfold stepOwner; simp only [hwp, ↓reduceIte, A', hv, A_yes]
            cases hout : (decide (u = c.output) || gatesTouch u (c.gates.drop (t + 1))) with
            | true =>
              simp only [↓reduceIte]
              by_cases hst : s = t
              · subst hst; simp [setArr]
              · have hne1 : twOwnerIdx c (t + 1) u.val s ≠ twOwnerIdx c (t + 1) u.val t := by
                  intro heq; have ⟨_, _, h3⟩ := twOwnerIdx_inj c u.isLt u.isLt (by omega) (by omega) heq; exact hst h3
                have hne2 : twOwnerIdx c (t + 1) u.val s ≠ twOwnerIdx c t u.val (Ltw c) := by
                  intro heq; have ⟨_, _, h3⟩ := twOwnerIdx_inj c u.isLt u.isLt (by omega) (Nat.le_refl _) heq; omega
                simp [setArr, A_w, hne1, hne2, Ne.symm hst, (hStep.2.2.2.1 u.val u.isLt (Nat.le_refl _)).2 s hs]
            | false =>
              have hne2 : twOwnerIdx c (t + 1) u.val s ≠ twOwnerIdx c t u.val (Ltw c) := by
                intro heq; have ⟨_, _, h3⟩ := twOwnerIdx_inj c u.isLt u.isLt (by omega) (Nat.le_refl _) heq; omega
              simp [setArr, A_w, hne2, (hStep.2.2.2.1 u.val u.isLt (Nat.le_refl _)).2 s hs]
      · have hlt : w'.val < σ twA := by have : u.val = σ twA := rfl; omega
        constructor
        · rw [hPres]
          · exact (hStep.2.2.1 w' hlt).1
          · constructor
            · intro heq; have ⟨_, h2, _⟩ := twOwnerIdx_inj c w'.isLt u.isLt (Nat.le_refl _) (Nat.le_refl _) heq; omega
            · intro s' hs' heq; have ⟨_, _, h3⟩ := twOwnerIdx_inj c w'.isLt u.isLt (Nat.le_refl _) (by omega) heq; omega
        · intro s hs
          rw [hPres]
          · exact (hStep.2.2.1 w' hlt).2 s hs
          · constructor
            · intro heq; have ⟨_, _, h3⟩ := twOwnerIdx_inj c w'.isLt u.isLt (by omega) (Nat.le_refl _) heq; omega
            · intro s' hs' heq; have ⟨_, h2, _⟩ := twOwnerIdx_inj c w'.isLt u.isLt (by omega) (by omega) heq; omega
    · intro w' hw' hge
      constructor
      · rw [hPres]
        · exact (hStep.2.2.2.1 w' hw' (by change σ twA ≤ w'; omega)).1
        · constructor
          · intro heq; have ⟨_, h2, _⟩ := twOwnerIdx_inj c hw' u.isLt (Nat.le_refl _) (Nat.le_refl _) heq; have : u.val = σ twA := rfl; omega
          · intro s' hs' heq; have ⟨_, _, h3⟩ := twOwnerIdx_inj c hw' u.isLt (Nat.le_refl _) (by omega) heq; omega
      · intro s hs
        rw [hPres]
        · exact (hStep.2.2.2.1 w' hw' (by change σ twA ≤ w'; omega)).2 s hs
        · constructor
          · intro heq; have ⟨_, _, h3⟩ := twOwnerIdx_inj c hw' u.isLt (by omega) (Nat.le_refl _) heq; omega
          · intro s' hs' heq; have ⟨_, h2, _⟩ := twOwnerIdx_inj c hw' u.isLt (by omega) (by omega) heq; have : u.val = σ twA := rfl; omega
    · intro t' ht' w' hw' s hs
      rw [hPres]
      · exact hStep.2.2.2.2.1 t' ht' w' hw' s hs
      · constructor
        · intro heq; have ⟨h1, _, _⟩ := twOwnerIdx_inj c hw' u.isLt (by omega) (Nat.le_refl _) heq; omega
        · intro s' hs' heq; have ⟨h1, _, _⟩ := twOwnerIdx_inj c hw' u.isLt (by omega) (by omega) heq; omega
    · intro t' ht' w' hw'
      rw [hPres]
      · exact hStep.2.2.2.2.2 t' ht' w' hw'
      · constructor
        · intro heq; have ⟨h1, _, _⟩ := twOwnerIdx_inj c hw' u.isLt (Nat.le_refl _) (Nat.le_refl _) heq; omega
        · intro s' hs' heq; have ⟨_, _, h3⟩ := twOwnerIdx_inj c hw' u.isLt (Nat.le_refl _) (by omega) heq; omega
  · intro i
    dsimp only [A']
    split
    · dsimp only [A_no]; cases ownerAt c t u <;> simp [setArr]
    · dsimp only [A_yes]; split <;> simp [setArr, A_w]
  · refine ArrRuns.out ((hLook.seq (hChkArr.seq (hBr.seq hClrDW))).mono ?_) (by simp)
    have hcl : 6 * σ1 twDW + 2 ≤ cb B 100 3 := by
      have : σ1 twDW = ownerEnc (ownerAt c t u) := by simp [σ1, setR_same]
      rw [this]
      exact Nat.le_trans (cb_lin 6 2 (by omega)) (Nat.le_trans (cb_c (c' := 100) (by decide)) (cb_d (d := 1) (d' := 3) (by decide)))
    unfold cb at *; omega

private theorem filter_finRange_succ {m : Nat} (P : Fin m → Bool) (k : Nat) (hk : k < m) :
    ((List.finRange m).filter (fun u => decide (u.val < k + 1) && P u)).length =
    ((List.finRange m).filter (fun u => decide (u.val < k) && P u)).length +
      if P ⟨k, hk⟩ then 1 else 0 := by
  have haux : ∀ (l : List (Fin m)), l.Nodup →
      (l.filter (fun u => decide (u.val < k + 1) && P u)).length =
      (l.filter (fun u => decide (u.val < k) && P u)).length +
        if ⟨k, hk⟩ ∈ l ∧ P ⟨k, hk⟩ = true then 1 else 0 := by
    intro l; induction l with
    | nil => intro _; simp
    | cons a rest ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      have hih := ih hnd.2
      by_cases hak : a.val = k
      · have haEq : a = ⟨k, hk⟩ := Fin.ext hak
        subst haEq
        have hnot : ⟨k, hk⟩ ∉ rest := hnd.1
        simp only [List.filter_cons, Nat.lt_succ_self, decide_true, Bool.true_and,
          Nat.lt_irrefl, decide_false, Bool.false_and, List.mem_cons, true_or]
        simp only [hnot, false_and, ↓reduceIte, Nat.add_zero] at hih
        cases hP : P ⟨k, hk⟩ <;> simp [hih]
      · have haNe : a ≠ ⟨k, hk⟩ := fun h => hak (congrArg Fin.val h)
        have hlt : decide (a.val < k + 1) = decide (a.val < k) := by
          by_cases h : a.val < k <;> simp [h, show a.val < k + 1 ↔ a.val < k by omega]
        simp only [List.filter_cons, hlt, List.mem_cons, haNe.symm, false_or]
        cases decide (a.val < k) && P a <;> simp [hih] <;> omega
  simpa [List.mem_finRange] using haux (List.finRange m) (List.nodup_finRange m)

/-- Count wires `w < rLim` in `workBagAt c twT` into `rOut`, using `twJ, twJC, cwQ1` (all start & end at 0). -/
def twCountWork (rLim rOut : Rg) : ArrStmt NR :=
  .seq (.base (setE twJC (.reg rLim)))
    (.seq (.whileDec twJC
      (.seq (twTestBitEx 0
        (.add (.mul (.add (.mul (.reg twT) (.reg rM)) (.reg twJ)) (.add (.reg cwL) (.const 1))) (.reg cwL))
        (.base (.inc rOut)) (.base .skip))
        (.base (.inc twJ))))
      (.base (clear twJ)))

private theorem twCountWork_spec {n : Nat} (c : QuantumCircuit n) (B : Nat) (rLim rOut : Rg)
    (hLim : rLim ∉ scratch) (hOut : rOut ∉ scratch)
    (hLimNe : rLim ≠ twJ ∧ rLim ≠ twJC ∧ rLim ≠ cwQ1 ∧ rLim ≠ rOut)
    (hOutNe : rOut ≠ twJ ∧ rOut ≠ twJC ∧ rOut ≠ cwQ1 ∧ rOut ≠ twT ∧ rOut ≠ rM ∧ rOut ≠ cwL)
    (σ : Regs NR) (p : Nat) (A : Arrs) (hc : Clean σ)
    (hM : σ rM = Mtw c) (hL : σ cwL = Ltw c)
    (hZ : σ twJ = 0 ∧ σ twJC = 0 ∧ σ cwQ1 = 0 ∧ σ rOut = 0)
    (ht : σ twT < Ltw c) (hLimLe : σ rLim ≤ Mtw c)
    (hWork : ∀ w : Fin (n + c.ancillas), A 0 (twOwnerIdx c (σ twT) w.val (Ltw c)) = decide (w ∈ workBagAt c (σ twT)))
    (hB : 20 * (n + c.ancillas + (Ltw c + 1) * Mtw c * (Ltw c + 1) + 20) ≤ B) :
    let cnt := ((List.finRange (n + c.ancillas)).filter (fun w => w.val < σ rLim ∧ w ∈ workBagAt c (σ twT))).length
    ArrRuns (encodeQuantumCircuit c) (twCountWork rLim rOut) σ p A (setR σ rOut cnt) p A (cb B 2000 3) [] := by
  intro cnt
  set w := encodeQuantumCircuit c
  set t := σ twT
  set N := σ rLim
  let prefCnt (k : Nat) : Nat :=
    ((List.finRange (n + c.ancillas)).filter (fun u => decide (u.val < k) && decide (u ∈ workBagAt c t))).length
  have hPref0 : prefCnt 0 = 0 := by simp [prefCnt]
  have hPrefN_eq : prefCnt N = cnt := by
    dsimp only [prefCnt, cnt]; simp [N, t, Bool.decide_and]
  have hPrefSucc : ∀ k (hk : k < n + c.ancillas), prefCnt (k + 1) = prefCnt k + if ⟨k, hk⟩ ∈ workBagAt c t then 1 else 0 := by
    intro k hk
    simpa [prefCnt] using filter_finRange_succ (fun u => decide (u ∈ workBagAt c t)) k hk
  have hMpos : 1 ≤ Mtw c := by have := c.output.isLt; unfold Mtw; omega
  have hSet := ArrRuns.of_base A (setE_spec (w := w) B twJC (by decide) (.reg rLim)
    (by refine ⟨fun r hr => ?_, by simp [Ex.need]⟩; simp [Ex.regs] at hr; subst hr; exact hLim)
    σ p hc (by simp only [Ex.AllLe]; unfold Mtw at hLimLe; omega) (by rw [hZ.2.1]; exact Nat.zero_le _))
  have hIdxLe : ∀ j < Mtw c, twOwnerIdx c t j (Ltw c) ≤ (Ltw c + 1) * Mtw c * (Ltw c + 1) := by
    intro j hj
    unfold twOwnerIdx
    have ha : (t + 1) * Mtw c = t * Mtw c + Mtw c := by rw [Nat.add_mul, Nat.one_mul]
    have hb : (t + 1) * Mtw c ≤ (Ltw c + 1) * Mtw c := Nat.mul_le_mul_right _ (by omega)
    have hc' : (t * Mtw c + j + 1) * (Ltw c + 1) = (t * Mtw c + j) * (Ltw c + 1) + (Ltw c + 1) := by rw [Nat.add_mul, Nat.one_mul]
    have hd : (t * Mtw c + j + 1) * (Ltw c + 1) ≤ (Ltw c + 1) * Mtw c * (Ltw c + 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hLoop : ∀ k ≤ N,
      ArrRuns w (.whileDec twJC
        (.seq (twTestBitEx 0
          (.add (.mul (.add (.mul (.reg twT) (.reg rM)) (.reg twJ)) (.add (.reg cwL) (.const 1))) (.reg cwL))
          (.base (.inc rOut)) (.base .skip))
          (.base (.inc twJ))))
        (setR (setR (setR σ twJ (N - k)) twJC k) rOut (prefCnt (N - k))) p A
        (setR (setR (setR σ twJ N) twJC 0) rOut (prefCnt N)) p A
        (k * (cb B 1200 2 + 10) + 2) [] := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Nat.sub_zero, Nat.zero_mul, Nat.zero_add]
      exact ⟨2, Nat.le_refl _, .whileDecZ (by simp [setR_other _ _ hOutNe.2.1.symm, setR_same])⟩
    | succ k ih =>
      intro hk
      let j := N - (k + 1)
      have hjM : j < Mtw c := by dsimp only [j, N] at *; omega
      let ρ := setR (setR (setR σ twJ j) twJC k) rOut (prefCnt j)
      have hcρ : Clean ρ := ((hc.setR _ (by decide) _).setR _ (by decide) _).setR _ hOut _
      have hρT : ρ twT = t := by simp [ρ, setR_other _ _ hOutNe.2.2.2.1.symm, setR_other _ _ (by decide : twT ≠ twJC), setR_other _ _ (by decide : twT ≠ twJ), t]
      have hρM : ρ rM = Mtw c := by simp [ρ, setR_other _ _ hOutNe.2.2.2.2.1.symm, setR_other _ _ (by decide : rM ≠ twJC), setR_other _ _ (by decide : rM ≠ twJ), hM]
      have hρL : ρ cwL = Ltw c := by simp [ρ, setR_other _ _ hOutNe.2.2.2.2.2.symm, setR_other _ _ (by decide : cwL ≠ twJC), setR_other _ _ (by decide : cwL ≠ twJ), hL]
      have hρJ : ρ twJ = j := by simp [ρ, setR_other _ _ hOutNe.1.symm, setR_other _ _ (by decide : twJ ≠ twJC), setR_same]
      have hρQ1 : ρ cwQ1 = 0 := by simp [ρ, setR_other _ _ hOutNe.2.2.1.symm, setR_other _ _ (by decide : cwQ1 ≠ twJC), setR_other _ _ (by decide : cwQ1 ≠ twJ), hZ.2.2.1]
      have hEv : (Ex.add (.mul (.add (.mul (.reg twT) (.reg rM)) (.reg twJ)) (.add (.reg cwL) (.const 1))) (.reg cwL)).eval ρ =
          twOwnerIdx c t j (Ltw c) := by
        simp [Ex.eval, twOwnerIdx, hρT, hρM, hρL, hρJ]
      let ρ' := setR (setR (setR σ twJ j) twJC k) rOut (prefCnt (j + 1))
      have hTest := twTestBitEx_spec (w := w) B 5 0
        (.add (.mul (.add (.mul (.reg twT) (.reg rM)) (.reg twJ)) (.add (.reg cwL) (.const 1))) (.reg cwL))
        (by decide) (.base (.inc rOut)) (.base .skip) ρ ρ' p p A A [] hcρ hρQ1
        (by
          have h1 := hIdxLe j hjM
          have h2 : t * Mtw c + j ≤ (Ltw c + 1) * Mtw c := by
            have ha := Nat.mul_le_mul_right (Mtw c) (show t ≤ Ltw c by omega)
            have hb : (Ltw c + 1) * Mtw c = Ltw c * Mtw c + Mtw c := by rw [Nat.add_mul, Nat.one_mul]
            omega
          have h3 : t * Mtw c ≤ (Ltw c + 1) * Mtw c := Nat.mul_le_mul_right _ (by omega)
          have h4 : (Ltw c + 1) * Mtw c ≤ (Ltw c + 1) * Mtw c * (Ltw c + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
          have hLle : Ltw c ≤ (Ltw c + 1) * Mtw c * (Ltw c + 1) := by
            have : Ltw c + 1 ≤ (Ltw c + 1) * Mtw c := Nat.le_mul_of_pos_right _ hMpos
            omega
          simp only [Ex.AllLe, Ex.eval, hρT, hρM, hρL, hρJ]
          unfold twOwnerIdx at h1; unfold Mtw at *; omega)
        (by decide)
        (fun hT => by
          rw [hEv, hWork ⟨j, hjM⟩, decide_eq_true_eq] at hT
          have hInc := ArrRuns.of_base A (Runs.inc (w := w) rOut ρ p)
          have hEq : setR ρ rOut (ρ rOut + 1) = ρ' := by
            funext r; by_cases h : r = rOut
            · subst h; simp only [ρ', ρ, setR_same, hPrefSucc j hjM, hT, ↓reduceIte]
            · simp [ρ', ρ, setR_other _ _ h]
          rw [hEq] at hInc; exact hInc.mono (by decide))
        (fun hF => by
          rw [hEv, hWork ⟨j, hjM⟩, decide_eq_false_iff_not] at hF
          have hEq : ρ = ρ' := by
            funext r; by_cases h : r = rOut
            · subst h; simp only [ρ', ρ, setR_same, hPrefSucc j hjM, hF, ↓reduceIte, Nat.add_zero]
            · simp [ρ', ρ, setR_other _ _ h]
          rw [hEq]; exact (ArrRuns.of_base A (Runs.skip ρ' p)).mono (Nat.zero_le _))
      have hIncJ := ArrRuns.of_base A (Runs.inc (w := w) twJ ρ' p)
      have hStepEq : setR ρ' twJ (ρ' twJ + 1) =
          setR (setR (setR σ twJ (N - k)) twJC k) rOut (prefCnt (N - k)) := by
        have hj1 : j + 1 = N - k := by omega
        funext r
        by_cases h1 : r = rOut; · subst h1; simp [ρ', setR_other _ _ hOutNe.1, setR_same, hj1]
        by_cases h2 : r = twJ; · subst h2; simp [ρ', setR_other _ _ hOutNe.1.symm, setR_other _ _ (by decide : twJ ≠ twJC), setR_same, hj1]
        by_cases h3 : r = twJC; · subst h3; simp [ρ', setR_other _ _ h1, setR_other _ _ h2, setR_same]
        simp [ρ', setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3]
      rw [hStepEq] at hIncJ
      have hBody := (hTest.seq hIncJ).mono (b2 := cb B 1200 2) (by
        have h6 : 6 ≤ cb B 100 2 := Nat.le_trans (by decide) (le_cb B 100 2)
        unfold cb at *; omega)
      have hDecEq : setR (setR (setR (setR σ twJ j) twJC (k + 1)) rOut (prefCnt j)) twJC k = ρ := by
        funext r
        by_cases h1 : r = twJC; · subst h1; simp [ρ, setR, hOutNe.2.1.symm]
        by_cases h2 : r = rOut; · subst h2; simp [ρ, setR_other _ _ h1, setR_same]
        simp [ρ, setR_other _ _ h1, setR_other _ _ h2]
      obtain ⟨c1, hc1, he1⟩ := hBody
      obtain ⟨c2, hc2, he2⟩ := ih (by omega)
      refine ⟨2 + c1 + 1 + c2, ?_, ?_⟩
      · rw [Nat.add_mul, Nat.one_mul]; omega
      · have hPos : (setR (setR (setR σ twJ j) twJC (k + 1)) rOut (prefCnt j)) twJC = k + 1 := by
          simp [setR_other _ _ hOutNe.2.1.symm, setR_same]
        have hExec := ArrExec.whileDecS hPos (hDecEq ▸ he1) he2
        simpa using hExec
  have hInitEq : setR σ twJC (Ex.eval σ (.reg rLim)) = setR (setR (setR σ twJ (N - N)) twJC N) rOut (prefCnt (N - N)) := by
    simp only [Nat.sub_self, hPref0, Ex.eval]
    funext r
    by_cases h1 : r = rOut; · subst h1; simp [setR_other _ _ hOutNe.2.1, setR_same, hZ.2.2.2]
    by_cases h2 : r = twJC; · subst h2; simp [setR_other _ _ h1, setR_same, N]
    by_cases h3 : r = twJ; · subst h3; simp [setR_other _ _ h1, setR_other _ _ h2, setR_same, hZ.1]
    simp [setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3]
  have hL := hLoop N (Nat.le_refl N)
  rw [← hInitEq] at hL
  let σEnd := setR (setR (setR σ twJ N) twJC 0) rOut (prefCnt N)
  have hClr := ArrRuns.of_base A (clear_spec (w := w) twJ σEnd p)
  have hEndEq : setR σEnd twJ 0 = setR σ rOut cnt := by
    funext r
    by_cases h1 : r = twJ; · subst h1; simp [setR_other _ _ hOutNe.1.symm, setR_same, hZ.1]
    by_cases h2 : r = rOut; · subst h2; simp [σEnd, setR_other _ _ h1, setR_same, hPrefN_eq]
    by_cases h3 : r = twJC; · subst h3; simp [σEnd, setR_other _ _ h1, setR_other _ _ h2, setR_same, hZ.2.1]
    simp [σEnd, setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3]
  rw [hEndEq] at hClr
  refine ArrRuns.out ((hSet.seq (hL.seq hClr)).mono ?_) (by simp)
  have hNB : N ≤ B := by unfold Mtw at hLimLe; omega
  have h1 : cb B ((Ex.reg rLim).cc + 20) (max (Ex.reg rLim).dd 1) + (6 * σ twJC + 2) ≤ cb B 100 3 := by
    have ha : cb B ((Ex.reg rLim).cc + 20) (max (Ex.reg rLim).dd 1) ≤ cb B 50 3 :=
      Nat.le_trans (cb_c (by simp [Ex.cc])) (cb_d (by simp [Ex.dd]))
    have hb : 6 * σ twJC + 2 ≤ cb B 10 3 := by rw [hZ.2.1]; exact Nat.le_trans (by decide) (le_cb B 10 3)
    unfold cb at *; omega
  have h2 : N * (cb B 1200 2 + 10) + 2 ≤ cb B 1500 3 := by
    have ha : cb B 1200 2 + 10 ≤ cb B 1210 2 := by have := le_cb B 10 2; unfold cb at *; omega
    have hb : N * (cb B 1200 2 + 10) ≤ (B + 1) * cb B 1210 2 := Nat.mul_le_mul (by omega) ha
    have hc' : (B + 1) * cb B 1210 2 = cb B 1210 3 := by unfold cb; rw [Nat.mul_left_comm, Nat.mul_comm (B + 1), ← Nat.pow_succ]
    have hd : 2 ≤ cb B 10 3 := Nat.le_trans (by decide) (le_cb B 10 3)
    unfold cb at *; omega
  have h3 : 6 * σEnd twJ + 2 ≤ cb B 100 3 := by
    have : σEnd twJ = N := by simp [σEnd, setR_other _ _ hOutNe.1.symm, setR_other _ _ (by decide : twJ ≠ twJC), setR_same]
    rw [this]
    exact Nat.le_trans (cb_lin 6 2 hNB) (Nat.le_trans (cb_c (c' := 100) (by decide)) (cb_d (d := 1) (d' := 3) (by decide)))
  unfold cb at *; omega

/-- Count wires in `outBagAt c twT` into `rOut`, using `twJ, twJC, cwQ1` (all start & end at 0). -/
def twCountOut (rOut : Rg) : ArrStmt NR :=
  .seq (.base (setE twJC (.reg rM)))
    (.seq (.whileDec twJC
      (.seq (twTestBitEx 0
        (.add (.mul (.add (.mul (.add (.reg twT) (.const 1)) (.reg rM)) (.reg twJ)) (.add (.reg cwL) (.const 1))) (.reg twT))
        (.base (.inc rOut)) (.base .skip))
        (.base (.inc twJ))))
      (.base (clear twJ)))

private theorem twCountOut_spec {n : Nat} (c : QuantumCircuit n) (B : Nat) (rOut : Rg)
    (hOut : rOut ∉ scratch)
    (hOutNe : rOut ≠ twJ ∧ rOut ≠ twJC ∧ rOut ≠ cwQ1 ∧ rOut ≠ twT ∧ rOut ≠ rM ∧ rOut ≠ cwL)
    (σ : Regs NR) (p : Nat) (A : Arrs) (hc : Clean σ)
    (hM : σ rM = Mtw c) (hL : σ cwL = Ltw c)
    (hZ : σ twJ = 0 ∧ σ twJC = 0 ∧ σ cwQ1 = 0 ∧ σ rOut = 0)
    (ht : σ twT < Ltw c)
    (hOutBit : ∀ w : Fin (n + c.ancillas), A 0 (twOwnerIdx c (σ twT + 1) w.val (σ twT)) = decide (w ∈ outBagAt c (σ twT)))
    (hB : 20 * (n + c.ancillas + (Ltw c + 1) * Mtw c * (Ltw c + 1) + 20) ≤ B) :
    ArrRuns (encodeQuantumCircuit c) (twCountOut rOut) σ p A (setR σ rOut (outBagAt c (σ twT)).length) p A (cb B 2000 3) [] := by
  set w := encodeQuantumCircuit c
  set t := σ twT
  set N := Mtw c
  let prefCnt (k : Nat) : Nat :=
    ((List.finRange (n + c.ancillas)).filter (fun u => decide (u.val < k) && decide (u ∈ outBagAt c t))).length
  have hPref0 : prefCnt 0 = 0 := by simp [prefCnt]
  have hPrefN : prefCnt N = (outBagAt c t).length := by
    have hget : c.gates[t]? = some c.gates[t] := List.getElem?_eq_getElem ht
    have hsub : ∀ u : Fin (n + c.ancillas), (decide (u.val < N) && decide (u ∈ outBagAt c t)) = stepOutPred c t (ownerAt c t) c.gates[t] u := by
      intro u; simp [N, Mtw, u.isLt, outBagAt, hget, stepOutBag, List.mem_finRange]
    simp only [prefCnt, hsub]; simp [outBagAt, hget, stepOutBag]
  have hPrefSucc : ∀ k (hk : k < n + c.ancillas), prefCnt (k + 1) = prefCnt k + if ⟨k, hk⟩ ∈ outBagAt c t then 1 else 0 := by
    intro k hk
    simpa [prefCnt] using filter_finRange_succ (fun u => decide (u ∈ outBagAt c t)) k hk
  have hMpos : 1 ≤ Mtw c := by have := c.output.isLt; unfold Mtw; omega
  have hSet := ArrRuns.of_base A (setE_spec (w := w) B twJC (by decide) (.reg rM) (by decide)
    σ p hc (by simp only [Ex.AllLe, hM]; change Mtw c ≤ B; unfold Mtw; omega) (by rw [hZ.2.1]; exact Nat.zero_le _))
  have hIdxLe : ∀ j < Mtw c, twOwnerIdx c (t + 1) j t ≤ (Ltw c + 1) * Mtw c * (Ltw c + 1) := by
    intro j hj
    unfold twOwnerIdx
    have ha : (t + 1) * Mtw c + j + 1 ≤ (Ltw c + 1) * Mtw c := by
      have h1 := Nat.mul_le_mul_right (Mtw c) (show t + 1 ≤ Ltw c by omega)
      have h2 : (Ltw c + 1) * Mtw c = Ltw c * Mtw c + Mtw c := by rw [Nat.add_mul, Nat.one_mul]
      omega
    have hc' : ((t + 1) * Mtw c + j + 1) * (Ltw c + 1) = ((t + 1) * Mtw c + j) * (Ltw c + 1) + (Ltw c + 1) := by rw [Nat.add_mul, Nat.one_mul]
    have hd : ((t + 1) * Mtw c + j + 1) * (Ltw c + 1) ≤ (Ltw c + 1) * Mtw c * (Ltw c + 1) := Nat.mul_le_mul_right _ ha
    omega
  have hLoop : ∀ k ≤ N,
      ArrRuns w (.whileDec twJC
        (.seq (twTestBitEx 0
          (.add (.mul (.add (.mul (.add (.reg twT) (.const 1)) (.reg rM)) (.reg twJ)) (.add (.reg cwL) (.const 1))) (.reg twT))
          (.base (.inc rOut)) (.base .skip))
          (.base (.inc twJ))))
        (setR (setR (setR σ twJ (N - k)) twJC k) rOut (prefCnt (N - k))) p A
        (setR (setR (setR σ twJ N) twJC 0) rOut (prefCnt N)) p A
        (k * (cb B 1200 2 + 10) + 2) [] := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Nat.sub_zero, Nat.zero_mul, Nat.zero_add]
      exact ⟨2, Nat.le_refl _, .whileDecZ (by simp [setR_other _ _ hOutNe.2.1.symm, setR_same])⟩
    | succ k ih =>
      intro hk
      let j := N - (k + 1)
      have hjM : j < Mtw c := by dsimp only [j, N] at *; omega
      let ρ := setR (setR (setR σ twJ j) twJC k) rOut (prefCnt j)
      have hcρ : Clean ρ := ((hc.setR _ (by decide) _).setR _ (by decide) _).setR _ hOut _
      have hρT : ρ twT = t := by simp [ρ, setR_other _ _ hOutNe.2.2.2.1.symm, setR_other _ _ (by decide : twT ≠ twJC), setR_other _ _ (by decide : twT ≠ twJ), t]
      have hρM : ρ rM = Mtw c := by simp [ρ, setR_other _ _ hOutNe.2.2.2.2.1.symm, setR_other _ _ (by decide : rM ≠ twJC), setR_other _ _ (by decide : rM ≠ twJ), hM, N]
      have hρL : ρ cwL = Ltw c := by simp [ρ, setR_other _ _ hOutNe.2.2.2.2.2.symm, setR_other _ _ (by decide : cwL ≠ twJC), setR_other _ _ (by decide : cwL ≠ twJ), hL]
      have hρJ : ρ twJ = j := by simp [ρ, setR_other _ _ hOutNe.1.symm, setR_other _ _ (by decide : twJ ≠ twJC), setR_same]
      have hρQ1 : ρ cwQ1 = 0 := by simp [ρ, setR_other _ _ hOutNe.2.2.1.symm, setR_other _ _ (by decide : cwQ1 ≠ twJC), setR_other _ _ (by decide : cwQ1 ≠ twJ), hZ.2.2.1]
      have hEv : (Ex.add (.mul (.add (.mul (.add (.reg twT) (.const 1)) (.reg rM)) (.reg twJ)) (.add (.reg cwL) (.const 1))) (.reg twT)).eval ρ =
          twOwnerIdx c (t + 1) j t := by
        simp [Ex.eval, twOwnerIdx, hρT, hρM, hρL, hρJ]
      let ρ' := setR (setR (setR σ twJ j) twJC k) rOut (prefCnt (j + 1))
      have hTest := twTestBitEx_spec (w := w) B 5 0
        (.add (.mul (.add (.mul (.add (.reg twT) (.const 1)) (.reg rM)) (.reg twJ)) (.add (.reg cwL) (.const 1))) (.reg twT))
        (by decide) (.base (.inc rOut)) (.base .skip) ρ ρ' p p A A [] hcρ hρQ1
        (by
          have h1 := hIdxLe j hjM
          have h2 : (t + 1) * Mtw c + j ≤ (Ltw c + 1) * Mtw c := by
            have ha := Nat.mul_le_mul_right (Mtw c) (show t + 1 ≤ Ltw c by omega)
            have hb : (Ltw c + 1) * Mtw c = Ltw c * Mtw c + Mtw c := by rw [Nat.add_mul, Nat.one_mul]
            omega
          have h3 : (t + 1) * Mtw c ≤ (Ltw c + 1) * Mtw c := Nat.mul_le_mul_right _ (by omega)
          have h4 : (Ltw c + 1) * Mtw c ≤ (Ltw c + 1) * Mtw c * (Ltw c + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
          have hLle : Ltw c ≤ (Ltw c + 1) * Mtw c * (Ltw c + 1) := by
            have : Ltw c + 1 ≤ (Ltw c + 1) * Mtw c := Nat.le_mul_of_pos_right _ hMpos
            omega
          simp only [Ex.AllLe, Ex.eval, hρT, hρM, hρL, hρJ]
          have hMle : Mtw c ≤ B := by unfold Mtw; omega
          have hMul : ((t + 1) * Mtw c + j) * Ltw c ≤ (Ltw c + 1) * Mtw c * (Ltw c + 1) :=
            Nat.le_trans (Nat.mul_le_mul_right _ h2) (Nat.mul_le_mul_left _ (Nat.le_succ _))
          unfold twOwnerIdx at h1; dsimp only [N] at hB; omega)
        (by decide)
        (fun hT => by
          rw [hEv, hOutBit ⟨j, hjM⟩, decide_eq_true_eq] at hT
          have hInc := ArrRuns.of_base A (Runs.inc (w := w) rOut ρ p)
          have hEq : setR ρ rOut (ρ rOut + 1) = ρ' := by
            funext r; by_cases h : r = rOut
            · subst h; simp only [ρ', ρ, setR_same, hPrefSucc j hjM, hT, ↓reduceIte]
            · simp [ρ', ρ, setR_other _ _ h]
          rw [hEq] at hInc; exact hInc.mono (by decide))
        (fun hF => by
          rw [hEv, hOutBit ⟨j, hjM⟩, decide_eq_false_iff_not] at hF
          have hEq : ρ = ρ' := by
            funext r; by_cases h : r = rOut
            · subst h; simp only [ρ', ρ, setR_same, hPrefSucc j hjM, hF, ↓reduceIte, Nat.add_zero]
            · simp [ρ', ρ, setR_other _ _ h]
          rw [hEq]; exact (ArrRuns.of_base A (Runs.skip ρ' p)).mono (Nat.zero_le _))
      have hIncJ := ArrRuns.of_base A (Runs.inc (w := w) twJ ρ' p)
      have hStepEq : setR ρ' twJ (ρ' twJ + 1) =
          setR (setR (setR σ twJ (N - k)) twJC k) rOut (prefCnt (N - k)) := by
        have hj1 : j + 1 = N - k := by omega
        funext r
        by_cases h1 : r = rOut; · subst h1; simp [ρ', setR_other _ _ hOutNe.1, setR_same, hj1]
        by_cases h2 : r = twJ; · subst h2; simp [ρ', setR_other _ _ hOutNe.1.symm, setR_other _ _ (by decide : twJ ≠ twJC), setR_same, hj1]
        by_cases h3 : r = twJC; · subst h3; simp [ρ', setR_other _ _ h1, setR_other _ _ h2, setR_same]
        simp [ρ', setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3]
      rw [hStepEq] at hIncJ
      have hBody := (hTest.seq hIncJ).mono (b2 := cb B 1200 2) (by
        have h6 : 6 ≤ cb B 100 2 := Nat.le_trans (by decide) (le_cb B 100 2)
        unfold cb at *; omega)
      have hDecEq : setR (setR (setR (setR σ twJ j) twJC (k + 1)) rOut (prefCnt j)) twJC k = ρ := by
        funext r
        by_cases h1 : r = twJC; · subst h1; simp [ρ, setR, hOutNe.2.1.symm]
        by_cases h2 : r = rOut; · subst h2; simp [ρ, setR_other _ _ h1, setR_same]
        simp [ρ, setR_other _ _ h1, setR_other _ _ h2]
      obtain ⟨c1, hc1, he1⟩ := hBody
      obtain ⟨c2, hc2, he2⟩ := ih (by omega)
      refine ⟨2 + c1 + 1 + c2, ?_, ?_⟩
      · rw [Nat.add_mul, Nat.one_mul]; omega
      · have hPos : (setR (setR (setR σ twJ j) twJC (k + 1)) rOut (prefCnt j)) twJC = k + 1 := by
          simp [setR_other _ _ hOutNe.2.1.symm, setR_same]
        have hExec := ArrExec.whileDecS hPos (hDecEq ▸ he1) he2
        simpa using hExec
  have hInitEq : setR σ twJC (Ex.eval σ (.reg rM)) = setR (setR (setR σ twJ (N - N)) twJC N) rOut (prefCnt (N - N)) := by
    simp only [Nat.sub_self, hPref0, Ex.eval, hM]
    funext r
    by_cases h1 : r = rOut; · subst h1; simp [setR_other _ _ hOutNe.2.1, setR_same, hZ.2.2.2]
    by_cases h2 : r = twJC; · subst h2; simp [setR_other _ _ h1, setR_same, N]
    by_cases h3 : r = twJ; · subst h3; simp [setR_other _ _ h1, setR_other _ _ h2, setR_same, hZ.1]
    simp [setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3]
  have hL := hLoop N (Nat.le_refl N)
  rw [← hInitEq] at hL
  let σEnd := setR (setR (setR σ twJ N) twJC 0) rOut (prefCnt N)
  have hClr := ArrRuns.of_base A (clear_spec (w := w) twJ σEnd p)
  have hEndEq : setR σEnd twJ 0 = setR σ rOut (outBagAt c t).length := by
    funext r
    by_cases h1 : r = twJ; · subst h1; simp [setR_other _ _ hOutNe.1.symm, setR_same, hZ.1]
    by_cases h2 : r = rOut; · subst h2; simp [σEnd, setR_other _ _ h1, setR_same, hPrefN]
    by_cases h3 : r = twJC; · subst h3; simp [σEnd, setR_other _ _ h1, setR_other _ _ h2, setR_same, hZ.2.1]
    simp [σEnd, setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3]
  rw [hEndEq] at hClr
  refine ArrRuns.out ((hSet.seq (hL.seq hClr)).mono ?_) (by simp)
  have hNB : N ≤ B := by dsimp only [N]; unfold Mtw; omega
  have h1 : cb B ((Ex.reg rM).cc + 20) (max (Ex.reg rM).dd 1) + (6 * σ twJC + 2) ≤ cb B 100 3 := by
    have ha : cb B ((Ex.reg rM).cc + 20) (max (Ex.reg rM).dd 1) ≤ cb B 50 3 :=
      Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
    have hb : 6 * σ twJC + 2 ≤ cb B 10 3 := by rw [hZ.2.1]; exact Nat.le_trans (by decide) (le_cb B 10 3)
    unfold cb at *; omega
  have h2 : N * (cb B 1200 2 + 10) + 2 ≤ cb B 1500 3 := by
    have ha : cb B 1200 2 + 10 ≤ cb B 1210 2 := by have := le_cb B 10 2; unfold cb at *; omega
    have hb : N * (cb B 1200 2 + 10) ≤ (B + 1) * cb B 1210 2 := Nat.mul_le_mul (by omega) ha
    have hc' : (B + 1) * cb B 1210 2 = cb B 1210 3 := by unfold cb; rw [Nat.mul_left_comm, Nat.mul_comm (B + 1), ← Nat.pow_succ]
    have hd : 2 ≤ cb B 10 3 := Nat.le_trans (by decide) (le_cb B 10 3)
    unfold cb at *; omega
  have h3 : 6 * σEnd twJ + 2 ≤ cb B 100 3 := by
    have : σEnd twJ = N := by simp [σEnd, setR_other _ _ hOutNe.1.symm, setR_other _ _ (by decide : twJ ≠ twJC), setR_same]
    rw [this]
    exact Nat.le_trans (cb_lin 6 2 hNB) (Nat.le_trans (cb_c (c' := 100) (by decide)) (cb_d (d := 1) (d' := 3) (by decide)))
  unfold cb at *; omega

/-! ### 3d. Full Preprocessing & Layout (twBuildAll, twComputeK, twLayout, twSetup) -/

def twBuildStep : ArrStmt NR :=
  .seq twLoadParents
    (.seq twBuildSubtree
      (.seq (arrLoopE twA twAC (.reg rM) twBuildWire)
        (.base (.seq (clear twNP) (.seq (clear twP0) (.seq (clear twP1) (clear twP2)))))))

private theorem twBuildStep_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (σ : Regs NR) (p : Nat) (A : Arrs) (hc : Clean σ)
    (hOwn : OwnerArr c (σ twT) A) (hSub : SubtreeArr c (σ twT) A)
    (hM : σ rM = Mtw c) (hL : σ cwL = Ltw c) (hOQ : σ rOQ = c.output.val)
    (hScan0 : σ rFL = 0 ∧ σ rG1 = 0 ∧ σ rG2 = 0 ∧ σ rG3 = 0)
    (hQ0 : σ cwQ1 = 0 ∧ σ cwQ2 = 0 ∧ σ cwQ3 = 0 ∧ σ cwQ4 = 0 ∧ σ cwQ5 = 0)
    (hPar0 : σ twNP = 0 ∧ σ twP0 = 0 ∧ σ twP1 = 0 ∧ σ twP2 = 0)
    (hTmp0 : σ twDW = 0 ∧ σ twDO = 0 ∧ σ twA = 0 ∧ σ twAC = 0 ∧ σ twJ = 0 ∧ σ twJC = 0 ∧ σ twX1 = 0)
    (hp : p ≤ B) (ht : σ twT < Ltw c)
    (hB : 20 * (n + c.ancillas + (Ltw c + 1) * Mtw c * (Ltw c + 1) + (Ltw c + 1) * (Ltw c + 1) +
      (encodeQuantumCircuit c).length + 20) ≤ B) :
    ∃ A', OwnerArr c (σ twT + 1) A' ∧ SubtreeArr c (σ twT + 1) A' ∧
      ArrRuns (encodeQuantumCircuit c) twBuildStep σ p A σ (encodeQuantumCircuit c).length A' (cb B 60000 4) [] := by
  set w := encodeQuantumCircuit c
  set t := σ twT
  set ps := parentsAt c t
  have hMpos : 1 ≤ Mtw c := by have := c.output.isLt; unfold Mtw; omega
  have hLP := twLoadParents_spec c B t σ p A hc hOwn hM hL
    ⟨hScan0.1, hScan0.2.1, hScan0.2.2.1, hScan0.2.2.2, hQ0.1, hQ0.2.1, hQ0.2.2.1, hQ0.2.2.2.1, hQ0.2.2.2.2⟩
    hPar0 ⟨hTmp0.1, hTmp0.2.1, hTmp0.2.2.1⟩ hp (Nat.le_refl t) ht (by
      have h1 : (t + 1) * Mtw c * (Ltw c + 1) ≤ (Ltw c + 1) * Mtw c * (Ltw c + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      have h2 : Ltw c ≤ (Ltw c + 1) * (Ltw c + 1) := Nat.le_trans (Nat.le_succ _) (Nat.le_mul_self _)
      have hMle : Mtw c = n + c.ancillas := rfl
      dsimp only [w] at hB; omega)
  let σ1 := setR (setR (setR (setR σ twNP (parentsEnc ps).1) twP0 (parentsEnc ps).2.1)
    twP1 (parentsEnc ps).2.2.1) twP2 (parentsEnc ps).2.2.2
  have hc1 : Clean σ1 := (((hc.setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _
  have hSubR := twBuildSubtree_spec c B σ1 w.length A hc1
    (by simpa [σ1, setR_other _ _ (by decide : twT ≠ twP2), setR_other _ _ (by decide : twT ≠ twP1),
      setR_other _ _ (by decide : twT ≠ twP0), setR_other _ _ (by decide : twT ≠ twNP)] using hSub)
    (by simp (disch := decide) only [σ1, setR_other, hL])
    (by simp (disch := decide) only [σ1, setR_other, t, ht])
    (by simp (disch := decide) only [σ1, setR_same, setR_other, t, ps, and_self])
    (by simp (disch := decide) only [σ1, setR_other, hTmp0, hQ0, and_self])
    (by omega)
  obtain ⟨A1, hSub1, hA1_0, hRunSub⟩ := hSubR
  have hOwn1 : OwnerArr c t A1 :=
    ⟨fun t' ht' u s => by rw [hA1_0]; exact hOwn.1 t' ht' u s,
     fun t' ht' u => by rw [hA1_0]; exact hOwn.2.1 t' ht' u,
     fun t' ht' u hu s hs => by rw [hA1_0]; exact hOwn.2.2.1 t' ht' u hu s hs,
     fun t' ht' u hu => by rw [hA1_0]; exact hOwn.2.2.2 t' ht' u hu⟩
  have hSetAC := ArrRuns.of_base A1 (setE_spec (w := w) B twAC (by decide) (.reg rM) (by decide)
    σ1 w.length hc1 (by simp (disch := decide) only [Ex.AllLe, σ1, setR_other, hM]; change Mtw c ≤ B; unfold Mtw; omega)
    (by simp (disch := decide) only [σ1, setR_other, hTmp0]; exact Nat.zero_le _))
  have hWLoop : ∀ rem start, start + rem = Mtw c → ∀ A0, OwnerArrStep c t start A0 → (∀ i, A0 1 i = A1 1 i) →
      ∃ A', OwnerArrStep c t (start + rem) A' ∧ (∀ i, A' 1 i = A1 1 i) ∧
        ArrRuns w (.whileDec twAC (.seq twBuildWire (.base (.inc twA))))
          (setR (setR σ1 twA start) twAC rem) w.length A0
          (setR (setR σ1 twA (start + rem)) twAC 0) w.length A'
          (rem * (cb B 20000 3 + 5) + 2) [] := by
    intro rem
    induction rem with
    | zero =>
      intro start _ A0 hSt hEq1
      simp only [Nat.add_zero, Nat.zero_mul, Nat.zero_add]
      exact ⟨A0, hSt, hEq1, 2, Nat.le_refl _, .whileDecZ (setR_same _ _ _)⟩
    | succ rem ih =>
      intro start hsum A0 hSt hEq1
      let ρ := setR (setR σ1 twA start) twAC rem
      have hcρ : Clean ρ := (hc1.setR _ (by decide) _).setR _ (by decide) _
      have hBW := twBuildWire_spec c B ρ w.length A0 hcρ
        (by simpa [ρ, σ1, setR_same, setR_other _ _ (by decide : twA ≠ twAC),
          setR_other _ _ (by decide : twT ≠ twAC), setR_other _ _ (by decide : twT ≠ twA),
          setR_other _ _ (by decide : twT ≠ twP2), setR_other _ _ (by decide : twT ≠ twP1),
          setR_other _ _ (by decide : twT ≠ twP0), setR_other _ _ (by decide : twT ≠ twNP), t] using hSt)
        (by simp (disch := decide) only [ρ, σ1, setR_other, hM])
        (by simp (disch := decide) only [ρ, σ1, setR_other, hL])
        (by simp (disch := decide) only [ρ, σ1, setR_other, hOQ])
        (by simp (disch := decide) only [ρ, σ1, setR_other, hScan0, and_self])
        (by simp (disch := decide) only [ρ, σ1, setR_other, hQ0, and_self])
        (by simp (disch := decide) only [ρ, σ1, setR_other, hTmp0, and_self])
        (by omega)
        (by simp (disch := decide) only [ρ, σ1, setR_other, t, ht])
        (by simp (disch := decide) only [ρ, setR_other, setR_same]; omega)
        (by simp (disch := decide) only [ρ, σ1, setR_other, setR_same, t, ps, and_self])
        (by dsimp only [w] at hB; omega)
      obtain ⟨A2, hSt2, hA2_1, hRunBW⟩ := hBW
      have hSt2' : OwnerArrStep c t (start + 1) A2 := by
        simpa [ρ, σ1, setR_same, setR_other _ _ (by decide : twA ≠ twAC),
          setR_other _ _ (by decide : twT ≠ twAC), setR_other _ _ (by decide : twT ≠ twA),
          setR_other _ _ (by decide : twT ≠ twP2), setR_other _ _ (by decide : twT ≠ twP1),
          setR_other _ _ (by decide : twT ≠ twP0), setR_other _ _ (by decide : twT ≠ twNP), t] using hSt2
      have hEq1' : ∀ i, A2 1 i = A1 1 i := fun i => (hA2_1 i).trans (hEq1 i)
      have hInc := ArrRuns.of_base A2 (Runs.inc (w := w) twA ρ w.length)
      have hIncEq : setR ρ twA (ρ twA + 1) = setR (setR σ1 twA (start + 1)) twAC rem := by
        funext r
        by_cases h1 : r = twAC; · subst h1; simp [ρ, setR_other _ _ (by decide : twAC ≠ twA), setR_same]
        by_cases h2 : r = twA; · subst h2; simp [ρ, setR_same, setR_other _ _ (by decide : twA ≠ twAC)]
        simp [ρ, setR_other _ _ h2, setR_other _ _ h1]
      rw [hIncEq] at hInc
      obtain ⟨A', hSt', hA'1, hRest⟩ := ih (start + 1) (by omega) A2 hSt2' hEq1'
      have hDec : setR (setR (setR σ1 twA start) twAC (rem + 1)) twAC rem = ρ := setR_setR _ _ _ _
      obtain ⟨c1, hc1', he1⟩ := hRunBW.seq hInc
      obtain ⟨c2, hc2', he2⟩ := hRest
      have hAddEq : start + 1 + rem = start + (rem + 1) := by omega
      rw [hAddEq] at hSt' he2
      refine ⟨A', hSt', hA'1, 2 + c1 + 1 + c2, ?_, ?_⟩
      · rw [Nat.succ_mul]; omega
      · exact ArrExec.whileDecS (r := twAC) (v := rem) (setR_same _ _ _) (by rw [hDec]; exact he1) he2
  obtain ⟨A', hStEnd, hA'1, hRunW⟩ := hWLoop (Mtw c) 0 (Nat.zero_add _) A1 (ownerArrStep_zero c t A1 hOwn1) (fun _ => rfl)
  have hInitW : setR σ1 twAC (Ex.eval σ1 (.reg rM)) = setR (setR σ1 twA 0) twAC (Mtw c) := by
    simp only [Ex.eval]
    have hσ1M : σ1 rM = Mtw c := by simp (disch := decide) only [σ1, setR_other, hM]
    have hσ1A : σ1 twA = 0 := by simp (disch := decide) only [σ1, setR_other, hTmp0]
    rw [hσ1M]; funext r
    by_cases h1 : r = twAC; · subst h1; simp [setR_same]
    by_cases h2 : r = twA; · subst h2; simp [setR_other _ _ h1, setR_same, hσ1A]
    simp [setR_other _ _ h1, setR_other _ _ h2]
  rw [← hInitW] at hRunW
  have hClrA := ArrRuns.of_base A' (clear_spec (w := w) twA (setR (setR σ1 twA (0 + Mtw c)) twAC 0) w.length)
  have hClrAEq : setR (setR (setR σ1 twA (0 + Mtw c)) twAC 0) twA 0 = σ1 := by
    have hσ1A : σ1 twA = 0 := by simp (disch := decide) only [σ1, setR_other, hTmp0]
    have hσ1AC : σ1 twAC = 0 := by simp (disch := decide) only [σ1, setR_other, hTmp0]
    funext r
    by_cases h1 : r = twA; · subst h1; simp [setR_same, hσ1A]
    by_cases h2 : r = twAC; · subst h2; simp [setR_other _ _ h1, setR_same, hσ1AC]
    simp [setR_other _ _ h1, setR_other _ _ h2]
  rw [hClrAEq] at hClrA
  have hClrNP := clear_spec (w := w) twNP σ1 w.length
  let σ2 := setR σ1 twNP 0
  have hClrP0 := clear_spec (w := w) twP0 σ2 w.length
  let σ3 := setR σ2 twP0 0
  have hClrP1 := clear_spec (w := w) twP1 σ3 w.length
  let σ4 := setR σ3 twP1 0
  have hClrP2 := clear_spec (w := w) twP2 σ4 w.length
  have hClrEndEq : setR σ4 twP2 0 = σ := by
    funext r
    by_cases h1 : r = twP2; · subst h1; simp [σ4, setR_same, hPar0]
    by_cases h2 : r = twP1; · subst h2; simp [σ4, σ3, setR_other _ _ h1, setR_same, hPar0]
    by_cases h3 : r = twP0; · subst h3; simp [σ4, σ3, σ2, setR_other _ _ h1, setR_other _ _ h2, setR_same, hPar0]
    by_cases h4 : r = twNP; · subst h4; simp [σ4, σ3, σ2, setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3, setR_same, hPar0]
    simp [σ4, σ3, σ2, σ1, setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3, setR_other _ _ h4]
  rw [hClrEndEq] at hClrP2
  have hClrPars := ArrRuns.of_base A' (hClrNP.seq (hClrP0.seq (hClrP1.seq hClrP2)))
  have hOwnEnd : OwnerArr c (t + 1) A' := ownerArrStep_done c t A' (by simpa using hStEnd)
  have hSubEnd : SubtreeArr c (t + 1) A' :=
    ⟨fun t' ht' s hs => by rw [hA'1]; exact hSub1.1 t' ht' s hs,
     fun t' ht' s hs => by rw [hA'1]; exact hSub1.2 t' ht' s hs⟩
  refine ⟨A', hOwnEnd, hSubEnd, ?_⟩
  have hAll := hLP.seq (hRunSub.seq ((hSetAC.seq (hRunW.seq hClrA)).seq hClrPars))
  refine ArrRuns.out (hAll.mono ?_) (by simp)
  have hpsB : (parentsEnc ps).1 ≤ 3 ∧ (parentsEnc ps).2.1 ≤ Ltw c ∧ (parentsEnc ps).2.2.1 ≤ Ltw c ∧ (parentsEnc ps).2.2.2 ≤ Ltw c := by
    have hlen : ps.length ≤ 3 := parentsAt_length_le c t
    have hlt : ∀ x ∈ ps, x < t := fun x hx => parentsAt_lt c t x hx
    match hps : ps with
    | [] => simp [parentsEnc]
    | [a] => simp [parentsEnc]; have := hlt a (by simp); omega
    | [a, b] => simp [parentsEnc]; have := hlt a (by simp); have := hlt b (by simp); omega
    | [a, b, d] => simp [parentsEnc]; have := hlt a (by simp); have := hlt b (by simp); have := hlt d (by simp); omega
    | a :: b :: d :: e :: _ => simp at hlen
  have hLleB : Ltw c ≤ B := by
    have : Ltw c ≤ (Ltw c + 1) * (Ltw c + 1) := Nat.le_trans (Nat.le_succ _) (Nat.le_mul_self _)
    omega
  have hMleB : Mtw c ≤ B := by unfold Mtw; omega
  have h1 : cb B 20000 3 ≤ cb B 20000 4 := cb_d (by decide)
  have h2 : cb B 10000 3 ≤ cb B 10000 4 := cb_d (by decide)
  have h3 : cb B ((Ex.reg rM).cc + 20) (max (Ex.reg rM).dd 1) ≤ cb B 50 4 :=
    Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
  have h4 : Mtw c * (cb B 20000 3 + 5) + 2 ≤ cb B 21000 4 := by
    have ha : cb B 20000 3 + 5 ≤ cb B 20005 3 := by have := le_cb B 5 3; unfold cb at *; omega
    have hb : Mtw c * (cb B 20000 3 + 5) ≤ (B + 1) * cb B 20005 3 := Nat.mul_le_mul (by omega) ha
    have hc' : (B + 1) * cb B 20005 3 = cb B 20005 4 := by unfold cb; rw [Nat.mul_left_comm, Nat.mul_comm (B + 1), ← Nat.pow_succ]
    have hd : 2 ≤ cb B 10 4 := Nat.le_trans (by decide) (le_cb B 10 4)
    unfold cb at *; omega
  have h5 : 6 * (setR (setR σ1 twA (0 + Mtw c)) twAC 0 twA) + 2 ≤ cb B 100 4 := by
    have : setR (setR σ1 twA (0 + Mtw c)) twAC 0 twA = Mtw c := by simp [setR_other _ _ (by decide : twA ≠ twAC), setR_same]
    rw [this]; exact Nat.le_trans (cb_lin 6 2 hMleB) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
  have h6 : (6 * σ1 twNP + 2) + ((6 * σ2 twP0 + 2) + ((6 * σ3 twP1 + 2) + (6 * σ4 twP2 + 2))) ≤ cb B 100 4 := by
    have e1 : σ1 twNP = (parentsEnc ps).1 := by simp (disch := decide) only [σ1, setR_other, setR_same]
    have e2 : σ2 twP0 = (parentsEnc ps).2.1 := by simp (disch := decide) only [σ2, σ1, setR_other, setR_same]
    have e3 : σ3 twP1 = (parentsEnc ps).2.2.1 := by simp (disch := decide) only [σ3, σ2, σ1, setR_other, setR_same]
    have e4 : σ4 twP2 = (parentsEnc ps).2.2.2 := by simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other, setR_same]
    rw [e1, e2, e3, e4]
    have hsum : (6 * (parentsEnc ps).1 + 2) + ((6 * (parentsEnc ps).2.1 + 2) +
        ((6 * (parentsEnc ps).2.2.1 + 2) + (6 * (parentsEnc ps).2.2.2 + 2))) ≤ 24 * B + 30 := by omega
    exact Nat.le_trans hsum (Nat.le_trans (cb_lin 24 30 (Nat.le_refl B))
      (Nat.le_trans (cb_c (c' := 100) (by decide)) (cb_d (d' := 4) (by decide))))
  unfold cb at *; omega

def twBuildAll : ArrStmt NR :=
  arrLoopE twT twTC (.reg cwL) twBuildStep

private theorem twBuildAll_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (σ : Regs NR) (p : Nat) (hc : Clean σ)
    (hM : σ rM = Mtw c) (hL : σ cwL = Ltw c) (hOQ : σ rOQ = c.output.val)
    (hScan0 : σ rFL = 0 ∧ σ rG1 = 0 ∧ σ rG2 = 0 ∧ σ rG3 = 0)
    (hQ0 : σ cwQ1 = 0 ∧ σ cwQ2 = 0 ∧ σ cwQ3 = 0 ∧ σ cwQ4 = 0 ∧ σ cwQ5 = 0)
    (hPar0 : σ twNP = 0 ∧ σ twP0 = 0 ∧ σ twP1 = 0 ∧ σ twP2 = 0)
    (hTmp0 : σ twT = 0 ∧ σ twTC = 0 ∧ σ twDW = 0 ∧ σ twDO = 0 ∧ σ twA = 0 ∧ σ twAC = 0 ∧ σ twJ = 0 ∧ σ twJC = 0 ∧ σ twX1 = 0)
    (hp : p ≤ B)
    (hB : 20 * (n + c.ancillas + (Ltw c + 1) * Mtw c * (Ltw c + 1) + (Ltw c + 1) * (Ltw c + 1) +
      (encodeQuantumCircuit c).length + 20) ≤ B) :
    ∃ A', OwnerArr c (Ltw c) A' ∧ SubtreeArr c (Ltw c) A' ∧
      ∃ p', p' ≤ B ∧ ArrRuns (encodeQuantumCircuit c) twBuildAll σ p arrs0 σ p' A' (cb B 65000 5) [] := by
  set w := encodeQuantumCircuit c
  have hLleB : Ltw c ≤ B := by
    have : Ltw c ≤ (Ltw c + 1) * (Ltw c + 1) := Nat.le_trans (Nat.le_succ _) (Nat.le_mul_self _)
    omega
  have hOwn0 : OwnerArr c 0 arrs0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t' ht' u s; have h0 : t' = 0 := by omega
      subst h0; simp [arrs0, ownerAt]
    · intro t' ht' _; omega
    · intro _ _ _ _ _ _; rfl
    · intro _ _ _ _; rfl
  have hSub0 : SubtreeArr c 0 arrs0 :=
    ⟨fun t' ht' _ _ => by omega, fun _ _ _ _ => rfl⟩
  have hSetTC := ArrRuns.of_base arrs0 (setE_spec (w := w) B twTC (by decide) (.reg cwL) (by decide)
    σ p hc (by simp [Ex.AllLe, hL]; exact hLleB) (by rw [hTmp0.2.1]; exact Nat.zero_le _))
  have hLoop : ∀ rem start, start + rem = Ltw c → ∀ p0 A0, p0 ≤ B → OwnerArr c start A0 → SubtreeArr c start A0 →
      ∃ A' p', p' ≤ B ∧ OwnerArr c (start + rem) A' ∧ SubtreeArr c (start + rem) A' ∧
        ArrRuns w (.whileDec twTC (.seq twBuildStep (.base (.inc twT))))
          (setR (setR σ twT start) twTC rem) p0 A0
          (setR (setR σ twT (start + rem)) twTC 0) p' A'
          (rem * (cb B 60000 4 + 5) + 2) [] := by
    intro rem
    induction rem with
    | zero =>
      intro start _ p0 A0 hp0 hO hS
      simp only [Nat.add_zero, Nat.zero_mul, Nat.zero_add]
      exact ⟨A0, p0, hp0, hO, hS, 2, Nat.le_refl _, .whileDecZ (setR_same _ _ _)⟩
    | succ rem ih =>
      intro start hsum p0 A0 hp0 hO hS
      let ρ := setR (setR σ twT start) twTC rem
      have hcρ : Clean ρ := (hc.setR _ (by decide) _).setR _ (by decide) _
      have hStep := twBuildStep_spec c B ρ p0 A0 hcρ
        (by simpa [ρ, setR_other _ _ (by decide : twT ≠ twTC), setR_same] using hO)
        (by simpa [ρ, setR_other _ _ (by decide : twT ≠ twTC), setR_same] using hS)
        (by simp (disch := decide) only [ρ, setR_other, hM])
        (by simp (disch := decide) only [ρ, setR_other, hL])
        (by simp (disch := decide) only [ρ, setR_other, hOQ])
        (by simp (disch := decide) only [ρ, setR_other, hScan0, and_self])
        (by simp (disch := decide) only [ρ, setR_other, hQ0, and_self])
        (by simp (disch := decide) only [ρ, setR_other, hPar0, and_self])
        (by simp (disch := decide) only [ρ, setR_other, hTmp0, and_self])
        hp0 (by simp (disch := decide) only [ρ, setR_other, setR_same]; omega) hB
      obtain ⟨A1, hO1, hS1, hRunS⟩ := hStep
      have hO1' : OwnerArr c (start + 1) A1 := by
        simpa [ρ, setR_other _ _ (by decide : twT ≠ twTC), setR_same] using hO1
      have hS1' : SubtreeArr c (start + 1) A1 := by
        simpa [ρ, setR_other _ _ (by decide : twT ≠ twTC), setR_same] using hS1
      have hInc := ArrRuns.of_base A1 (Runs.inc (w := w) twT ρ w.length)
      have hIncEq : setR ρ twT (ρ twT + 1) = setR (setR σ twT (start + 1)) twTC rem := by
        funext r
        by_cases h1 : r = twTC; · subst h1; simp [ρ, setR_other _ _ (by decide : twTC ≠ twT), setR_same]
        by_cases h2 : r = twT; · subst h2; simp [ρ, setR_same, setR_other _ _ (by decide : twT ≠ twTC)]
        simp [ρ, setR_other _ _ h2, setR_other _ _ h1]
      rw [hIncEq] at hInc
      obtain ⟨A', p', hp', hO', hS', hRest⟩ := ih (start + 1) (by omega) w.length A1 (by omega) hO1' hS1'
      have hDec : setR (setR (setR σ twT start) twTC (rem + 1)) twTC rem = ρ := setR_setR _ _ _ _
      obtain ⟨c1, hc1', he1⟩ := hRunS.seq hInc
      obtain ⟨c2, hc2', he2⟩ := hRest
      have hAddEq : start + 1 + rem = start + (rem + 1) := by omega
      rw [hAddEq] at hO' hS' he2
      refine ⟨A', p', hp', hO', hS', 2 + c1 + 1 + c2, ?_, ?_⟩
      · rw [Nat.succ_mul]; omega
      · exact ArrExec.whileDecS (r := twTC) (v := rem) (setR_same _ _ _) (by rw [hDec]; exact he1) he2
  obtain ⟨A', p', hp', hO', hS', hRunL⟩ := hLoop (Ltw c) 0 (Nat.zero_add _) p arrs0 hp hOwn0 hSub0
  have hInitEq : setR σ twTC (Ex.eval σ (.reg cwL)) = setR (setR σ twT 0) twTC (Ltw c) := by
    simp only [Ex.eval, hL]
    funext r
    by_cases h1 : r = twTC; · subst h1; simp [setR_same]
    by_cases h2 : r = twT; · subst h2; simp [setR_other _ _ h1, setR_same, hTmp0.1]
    simp [setR_other _ _ h1, setR_other _ _ h2]
  rw [← hInitEq] at hRunL
  have hClr := ArrRuns.of_base A' (clear_spec (w := w) twT (setR (setR σ twT (0 + Ltw c)) twTC 0) p')
  have hClrEq : setR (setR (setR σ twT (0 + Ltw c)) twTC 0) twT 0 = σ := by
    funext r
    by_cases h1 : r = twT; · subst h1; simp [setR_same, hTmp0.1]
    by_cases h2 : r = twTC; · subst h2; simp [setR_other _ _ h1, setR_same, hTmp0.2.1]
    simp [setR_other _ _ h1, setR_other _ _ h2]
  rw [hClrEq] at hClr
  refine ⟨A', by simpa using hO', by simpa using hS', p', hp', ?_⟩
  refine ArrRuns.out ((hSetTC.seq (hRunL.seq hClr)).mono ?_) (by simp)
  have h1 : cb B ((Ex.reg cwL).cc + 20) (max (Ex.reg cwL).dd 1) ≤ cb B 50 5 :=
    Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
  have h2 : Ltw c * (cb B 60000 4 + 5) + 2 ≤ cb B 61000 5 := by
    have ha : cb B 60000 4 + 5 ≤ cb B 60005 4 := by have := le_cb B 5 4; unfold cb at *; omega
    have hb : Ltw c * (cb B 60000 4 + 5) ≤ (B + 1) * cb B 60005 4 := Nat.mul_le_mul (by omega) ha
    have hc' : (B + 1) * cb B 60005 4 = cb B 60005 5 := by unfold cb; rw [Nat.mul_left_comm, Nat.mul_comm (B + 1), ← Nat.pow_succ]
    have hd : 2 ≤ cb B 10 5 := Nat.le_trans (by decide) (le_cb B 10 5)
    unfold cb at *; omega
  have h3 : 6 * (setR (setR σ twT (0 + Ltw c)) twTC 0 twT) + 2 ≤ cb B 100 5 := by
    have : setR (setR σ twT (0 + Ltw c)) twTC 0 twT = Ltw c := by simp [setR_other _ _ (by decide : twT ≠ twTC), setR_same]
    rw [this]; exact Nat.le_trans (cb_lin 6 2 hLleB) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
  unfold cb at *; omega

def twComputeK : ArrStmt NR :=
  .seq (.base (setE twTC (.reg cwL)))
    (.seq (.whileDec twTC
      (.seq (twCountWork rM twX1)
        (.seq (twIfEArr (.sub (.reg twX1) (.reg cwK)) (.base .skip) (.base (setE cwK (.reg twX1))))
          (.seq (.base (clear twX1)) (.base (.inc twT))))))
      (.base (clear twT)))

private theorem twComputeK_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (σ : Regs NR) (p : Nat) (A : Arrs) (hc : Clean σ)
    (hOwn : OwnerArr c (Ltw c) A)
    (hM : σ rM = Mtw c) (hL : σ cwL = Ltw c) (hK0 : σ cwK = 0)
    (hZ : σ twT = 0 ∧ σ twTC = 0 ∧ σ twJ = 0 ∧ σ twJC = 0 ∧ σ twX1 = 0 ∧ σ cwQ1 = 0 ∧ σ cwQ5 = 0)
    (hB : 20 * (n + c.ancillas + (Ltw c + 1) * Mtw c * (Ltw c + 1) + (Ltw c + 1) * (Ltw c + 1) + 20) ≤ B) :
    ArrRuns (encodeQuantumCircuit c) twComputeK σ p A (setR σ cwK (Ktw c)) p A (cb B 5000 4) [] := by
  set w := encodeQuantumCircuit c
  let prefMax (k : Nat) : Nat :=
    ((List.range k).map (fun t => (workBagAt c t).length)).foldl max 0
  have hPM0 : prefMax 0 = 0 := rfl
  have hPM_L : prefMax (Ltw c) = Ktw c := rfl
  have hPM_succ : ∀ k, prefMax (k + 1) = max (prefMax k) (workBagAt c k).length := by
    intro k; simp [prefMax, List.range_succ, List.foldl_append]
  have hPM_le : ∀ k, prefMax k ≤ Mtw c := by
    intro k; induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      rw [hPM_succ]
      have hwk : (workBagAt c k).length ≤ Mtw c := by
        unfold workBagAt
        cases c.gates[k]? with
        | none => exact Nat.zero_le _
        | some g => exact Nat.le_trans (List.length_filter_le _ _) (by simp [Mtw])
      exact Nat.max_le.mpr ⟨ih, hwk⟩
  have hLleB : Ltw c ≤ B := by
    have : Ltw c ≤ (Ltw c + 1) * (Ltw c + 1) := Nat.le_trans (Nat.le_succ _) (Nat.le_mul_self _)
    omega
  have hMleB : Mtw c ≤ B := by unfold Mtw; omega
  have hSet := ArrRuns.of_base A (setE_spec (w := w) B twTC (by decide) (.reg cwL) (by decide)
    σ p hc (by simp [Ex.AllLe, hL]; exact hLleB) (by rw [hZ.2.1]; exact Nat.zero_le _))
  have hLoop : ∀ rem start, start + rem = Ltw c →
      ArrRuns w (.whileDec twTC
        (.seq (twCountWork rM twX1)
          (.seq (twIfEArr (.sub (.reg twX1) (.reg cwK)) (.base .skip) (.base (setE cwK (.reg twX1))))
            (.seq (.base (clear twX1)) (.base (.inc twT))))))
        (setR (setR (setR σ twT start) twTC rem) cwK (prefMax start)) p A
        (setR (setR (setR σ twT (start + rem)) twTC 0) cwK (prefMax (start + rem))) p A
        (rem * (cb B 3000 3 + 5) + 2) [] := by
    intro rem
    induction rem with
    | zero =>
      intro start _
      simp only [Nat.add_zero, Nat.zero_mul, Nat.zero_add]
      exact ⟨2, Nat.le_refl _, .whileDecZ (by simp [setR_other _ _ (by decide : twTC ≠ cwK), setR_same])⟩
    | succ rem ih =>
      intro start hsum
      have hstartLt : start < c.gates.length := by unfold Ltw at hsum; omega
      let ρ := setR (setR (setR σ twT start) twTC rem) cwK (prefMax start)
      have hcρ : Clean ρ := ((hc.setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _
      have hCnt := twCountWork_spec c B rM twX1 (by decide) (by decide)
        (by decide) (by decide) ρ p A hcρ
        (by simp (disch := decide) only [ρ, setR_other, hM])
        (by simp (disch := decide) only [ρ, setR_other, hL])
        (by simp (disch := decide) only [ρ, setR_other, hZ, and_self])
        (by simp (disch := decide) only [ρ, setR_other, setR_same]; omega)
        (by simp (disch := decide) only [ρ, setR_other, hM]; exact Nat.le_refl _)
        (fun u => by
          have : ρ twT = start := by simp (disch := decide) only [ρ, setR_other, setR_same]
          rw [this]; exact hOwn.2.1 start (by omega) u)
        (by omega)
      have hCntEq : (List.filter (fun u : Fin (n + c.ancillas) => decide (u.val < ρ rM ∧ u ∈ workBagAt c (ρ twT)))
          (List.finRange (n + c.ancillas))).length = (workBagAt c start).length := by
        have hρM : ρ rM = n + c.ancillas := by simp (disch := decide) only [ρ, setR_other, hM]; rfl
        have hρT : ρ twT = start := by simp (disch := decide) only [ρ, setR_other, setR_same]
        rw [hρM, hρT]
        have hget : c.gates[start]? = some (c.gates[start]'hstartLt) := List.getElem?_eq_getElem hstartLt
        have hsub : ∀ u : Fin (n + c.ancillas), decide (u.val < n + c.ancillas ∧ u ∈ workBagAt c start) =
            stepWorkPred (ownerAt c start) (c.gates[start]'hstartLt) u := by
          intro u; simp [u.isLt, workBagAt, hget, stepWorkBag, List.mem_finRange]
        simp only [hsub]; simp [workBagAt, hget, stepWorkBag]
      rw [hCntEq] at hCnt
      let ρ1 := setR ρ twX1 (workBagAt c start).length
      have hcρ1 : Clean ρ1 := hcρ.setR _ (by decide) _
      have hwkLe : (workBagAt c start).length ≤ Mtw c := by
        unfold workBagAt
        cases c.gates[start]? with
        | none => exact Nat.zero_le _
        | some g => exact Nat.le_trans (List.length_filter_le _ _) (by simp [Mtw])
      let ρ2 := setR ρ1 cwK (max (prefMax start) (workBagAt c start).length)
      have hIf := twIfEArr_spec (w := w) B (cb B 100 1) (.sub (.reg twX1) (.reg cwK))
        (.base .skip) (.base (setE cwK (.reg twX1))) ρ1 ρ2 p p A A [] hcρ1 (by decide)
        (by
          have h1 : ρ1 twX1 = (workBagAt c start).length := setR_same _ _ _
          have h2 : ρ1 cwK = prefMax start := by simp (disch := decide) only [ρ1, ρ, setR_other, setR_same]
          have h3 := hPM_le start
          simp only [Ex.AllLe, h1, h2]; omega)
        (by simp (disch := decide) only [ρ1, ρ, setR_other, hZ])
        (by simp (disch := decide) only [ρ1, ρ, setR_other, hZ])
        (by simp (disch := decide) only [ρ2, ρ1, ρ, setR_other, hZ])
        (by simp (disch := decide) only [ρ2, ρ1, ρ, setR_other, hZ])
        (fun hZ0 => by
          have h1 : ρ1 twX1 = (workBagAt c start).length := setR_same _ _ _
          have h2 : ρ1 cwK = prefMax start := by simp (disch := decide) only [ρ1, ρ, setR_other, setR_same]
          simp only [Ex.eval, h1, h2] at hZ0
          have hEq : ρ1 = ρ2 := by
            funext r; by_cases h : r = cwK
            · subst h; simp [ρ2, setR_same, h2, Nat.max_eq_left (by omega : (workBagAt c start).length ≤ prefMax start)]
            · simp [ρ2, setR_other _ _ h]
          rw [hEq]; exact (ArrRuns.of_base A (Runs.skip ρ2 p)).mono (Nat.zero_le _))
        (fun hNZ => by
          have h1 : ρ1 twX1 = (workBagAt c start).length := setR_same _ _ _
          have h2 : ρ1 cwK = prefMax start := by simp (disch := decide) only [ρ1, ρ, setR_other, setR_same]
          simp only [Ex.eval, h1, h2] at hNZ
          have hS := ArrRuns.of_base A (setE_spec (w := w) B cwK (by decide) (.reg twX1) (by decide)
            ρ1 p hcρ1 (by simp [Ex.AllLe, h1]; omega) (by rw [h2]; exact Nat.le_trans (hPM_le start) hMleB))
          have hEq : setR ρ1 cwK (Ex.eval ρ1 (.reg twX1)) = ρ2 := by
            funext r; by_cases h : r = cwK
            · subst h; simp [ρ2, Ex.eval, h1, setR_same, Nat.max_eq_right (by omega : prefMax start ≤ (workBagAt c start).length)]
            · simp [ρ2, setR_other _ _ h]
          rw [hEq] at hS
          exact hS.mono (Nat.le_trans (cb_c (by decide)) (cb_d (by decide))))
      have hClrX := ArrRuns.of_base A (clear_spec (w := w) twX1 ρ2 p)
      let ρ3 := setR ρ2 twX1 0
      have hIncT := ArrRuns.of_base A (Runs.inc (w := w) twT ρ3 p)
      have hEndStep : setR ρ3 twT (ρ3 twT + 1) =
          setR (setR (setR σ twT (start + 1)) twTC rem) cwK (prefMax (start + 1)) := by
        funext r
        by_cases h1 : r = cwK; · subst h1; simp [ρ3, ρ2, setR_other _ _ (by decide : cwK ≠ twT), setR_other _ _ (by decide : cwK ≠ twX1), setR_same, hPM_succ]
        by_cases h2 : r = twTC; · subst h2; simp [ρ3, ρ2, ρ1, ρ, setR_other _ _ (by decide : twTC ≠ twT), setR_other _ _ (by decide : twTC ≠ twX1), setR_other _ _ h1, setR_same]
        by_cases h3 : r = twT; · subst h3; simp [ρ3, ρ2, ρ1, ρ, setR_other _ _ h1, setR_other _ _ (by decide : twT ≠ twX1), setR_other _ _ (by decide : twT ≠ twTC), setR_same]
        by_cases h4 : r = twX1; · subst h4; simp [ρ3, ρ2, ρ1, ρ, setR_other _ _ h3, setR_other _ _ h1, setR_other _ _ h2, setR_same, hZ.2.2.2.2.1]
        simp [ρ3, ρ2, ρ1, ρ, setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3, setR_other _ _ h4]
      rw [hEndStep] at hIncT
      have hBody := (hCnt.seq (hIf.seq (hClrX.seq hIncT))).mono (b2 := cb B 3000 3) (by
        have ha : cb B ((Ex.sub (.reg twX1) (.reg cwK)).cc) ((Ex.sub (.reg twX1) (.reg cwK)).dd) ≤ cb B 100 3 :=
          Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
        have ha2 : 6 * B + 6 + 1 ≤ cb B 100 3 :=
          Nat.le_trans (cb_lin 6 7 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
        have ha3 : cb B 100 1 + 10 ≤ cb B 110 3 := by
          have x1 : cb B 100 1 ≤ cb B 100 3 := cb_d (by decide)
          have x2 : 10 ≤ cb B 10 3 := le_cb B 10 3
          unfold cb at *; omega
        have hb : 6 * ρ2 twX1 + 2 ≤ cb B 100 3 := by
          have : ρ2 twX1 = (workBagAt c start).length := by simp (disch := decide) only [ρ2, ρ1, setR_other, setR_same]
          rw [this]; exact Nat.le_trans (cb_lin 6 2 (by omega)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
        have hc' : 1 ≤ cb B 10 3 := Nat.le_trans (by decide) (le_cb B 10 3)
        unfold cb at *; omega)
      have hDec : setR (setR (setR (setR σ twT start) twTC (rem + 1)) cwK (prefMax start)) twTC rem = ρ := by
        funext r
        by_cases h1 : r = cwK; · subst h1; simp [ρ, setR_other _ _ (by decide : cwK ≠ twTC), setR_same]
        by_cases h2 : r = twTC; · subst h2; simp [ρ, setR_other _ _ h1, setR_same]
        simp [ρ, setR_other _ _ h1, setR_other _ _ h2]
      obtain ⟨c1, hc1', he1⟩ := hBody
      obtain ⟨c2, hc2', he2⟩ := ih (start + 1) (by omega)
      have hAddEq : start + 1 + rem = start + (rem + 1) := by omega
      rw [hAddEq] at he2
      refine ⟨2 + c1 + 1 + c2, ?_, ?_⟩
      · rw [Nat.succ_mul]; omega
      · have hPos : (setR (setR (setR σ twT start) twTC (rem + 1)) cwK (prefMax start)) twTC = rem + 1 := by
          simp [setR_other _ _ (by decide : twTC ≠ cwK), setR_same]
        have hEx := ArrExec.whileDecS hPos (by rw [hDec]; exact he1) he2
        simpa using hEx
  have hLRun := hLoop (Ltw c) 0 (Nat.zero_add _)
  have hInitEq : setR σ twTC (Ex.eval σ (.reg cwL)) = setR (setR (setR σ twT 0) twTC (Ltw c)) cwK (prefMax 0) := by
    simp only [Ex.eval, hL, hPM0]
    funext r
    by_cases h1 : r = cwK; · subst h1; simp [setR_other _ _ (by decide : cwK ≠ twTC), setR_same, hK0]
    by_cases h2 : r = twTC; · subst h2; simp [setR_other _ _ h1, setR_same]
    by_cases h3 : r = twT; · subst h3; simp [setR_other _ _ h1, setR_other _ _ h2, setR_same, hZ.1]
    simp [setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3]
  rw [← hInitEq] at hLRun
  let σEnd := setR (setR (setR σ twT (0 + Ltw c)) twTC 0) cwK (prefMax (0 + Ltw c))
  have hClrT := ArrRuns.of_base A (clear_spec (w := w) twT σEnd p)
  have hEndEq : setR σEnd twT 0 = setR σ cwK (Ktw c) := by
    funext r
    by_cases h1 : r = twT; · subst h1; simp [setR_other _ _ (by decide : twT ≠ cwK), setR_same, hZ.1]
    by_cases h2 : r = cwK; · subst h2; simp [σEnd, setR_other _ _ h1, setR_same, hPM_L]
    by_cases h3 : r = twTC; · subst h3; simp [σEnd, setR_other _ _ h1, setR_other _ _ h2, setR_same, hZ.2.1]
    simp [σEnd, setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3]
  rw [hEndEq] at hClrT
  refine ArrRuns.out ((hSet.seq (hLRun.seq hClrT)).mono ?_) (by simp)
  have h1 : cb B ((Ex.reg cwL).cc + 20) (max (Ex.reg cwL).dd 1) ≤ cb B 50 4 :=
    Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
  have h2 : Ltw c * (cb B 3000 3 + 5) + 2 ≤ cb B 4000 4 := by
    have ha : cb B 3000 3 + 5 ≤ cb B 3005 3 := by have := le_cb B 5 3; unfold cb at *; omega
    have hb : Ltw c * (cb B 3000 3 + 5) ≤ (B + 1) * cb B 3005 3 := Nat.mul_le_mul (by omega) ha
    have hc' : (B + 1) * cb B 3005 3 = cb B 3005 4 := by unfold cb; rw [Nat.mul_left_comm, Nat.mul_comm (B + 1), ← Nat.pow_succ]
    have hd : 2 ≤ cb B 10 4 := Nat.le_trans (by decide) (le_cb B 10 4)
    unfold cb at *; omega
  have h3 : 6 * σEnd twT + 2 ≤ cb B 100 4 := by
    have : σEnd twT = Ltw c := by simp [σEnd, setR_other _ _ (by decide : twT ≠ cwK), setR_other _ _ (by decide : twT ≠ twTC), setR_same]
    rw [this]; exact Nat.le_trans (cb_lin 6 2 hLleB) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
  unfold cb at *; omega

def twLayoutA : Stmt NR :=
  .seq (setE cwB (.add (.reg rH) (.const 4)))
    (.seq (setE cwC (.add (.mul (.const 4) (.reg cwB)) (.const 1)))
      (.seq (cwPow2 cwK cwD)
        (.seq (setE cwCELLS (.mul (.reg cwD) (.reg cwD)))
          (.seq (setE cwTBYTES (.mul (.reg cwCELLS) (.reg cwB)))
            (.seq (setE twX1 (.add (.mul (.add (.mul (.const 2) (.reg cwB)) (.const 1)) (.reg cwB))
                                   (.mul (.reg cwB) (.reg cwC))))
              (.seq (setE cwISCR (.add (.mul (.const 2) (.add (.reg cwK) (.const 1))) (.mul (.const 2) (.reg twX1))))
                (clear twX1)))))))

def twLayoutB : Stmt NR :=
  .seq (setE cwGSCR (.add (.mul (.const 2) (.reg cwB)) (.mul (.const 3) (.reg cwC))))
    (.seq (setE cwTSCR (.add (.mul (.add (.reg cwD) (.const 1)) (.reg cwB)) (.mul (.reg cwD) (.reg cwC))))
      (.seq (setE twX1 (.add (.add (.reg cwISCR) (.reg cwGSCR)) (.reg cwTSCR)))
        (.seq (setE cwSTRIDE (.add (.mul (.reg cwCELLS) (.reg twX1)) (.mul (.const 3) (.reg cwTBYTES))))
          (.seq (clear twX1)
            (.seq (setE cwFB (.add (.const 2) (.mul (.reg cwL) (.reg cwSTRIDE))))
              (.seq (setE cwOUT (.add (.reg cwFB) (.add (.mul (.const 4) (.reg cwB)) (.mul (.const 3) (.reg cwC)))))
                (.seq (setE cwA (.add (.reg cwOUT) (.const 1)))
                  (setE rW (.add (.reg rN) (.reg cwA))))))))))

def twLayout : Stmt NR := .seq twLayoutA twLayoutB

private def twMid {n : Nat} (c : QuantumCircuit n) : Regs NR :=
  setR (setR (setR (setR (setR (setR (setR (twBase0 c) cwK (Ktw c)) cwB (Btw c)) cwC (Ctw c))
    cwD (Dtw c)) cwCELLS (CELLStw c)) cwTBYTES (TBYTEStw c)) cwISCR (MSCRtw c)

private theorem twLayoutA_spec {n : Nat} (c : QuantumCircuit n) (B p : Nat)
    (hB : 20 * (Wtw c + STEPtw c + Ltw c + 20) ≤ B) :
    Runs (encodeQuantumCircuit c) twLayoutA (setR (twBase0 c) cwK (Ktw c)) p (twMid c) p (cb B 5000 3) [] := by
  set w := encodeQuantumCircuit c
  have hDpos : 1 ≤ Dtw c := Nat.one_le_pow _ _ (by decide)
  have hCELLSpos : 1 ≤ CELLStw c := Nat.mul_pos hDpos hDpos
  have hBpos : 4 ≤ Btw c := by unfold Btw; omega
  have hKleD : Ktw c ≤ Dtw c := Nat.le_of_lt Nat.lt_two_pow_self
  have hDleCELLS : Dtw c ≤ CELLStw c := Nat.le_mul_of_pos_right _ hDpos
  have hCELLSleTBYTES : CELLStw c ≤ TBYTEStw c := Nat.le_mul_of_pos_right _ (by omega)
  have hTBYTESleSTEP : 3 * TBYTEStw c ≤ STEPtw c := by unfold STEPtw; omega
  have hMSCRleSTEP : MSCRtw c ≤ STEPtw c := by
    have : MSCRtw c ≤ CELLStw c * MSCRtw c := Nat.le_mul_of_pos_left _ hCELLSpos
    unfold STEPtw; omega
  have hBtw_le : Btw c ≤ Wtw c := by
    unfold Wtw Atw OUTtw twDiffCarry twDiffBase twThrBase twT3Carry twT3Base twT2Carry twT2Base; omega
  have hCtw_le : Ctw c ≤ Wtw c := by
    unfold Wtw Atw OUTtw twDiffCarry twDiffBase twThrBase twT3Carry twT3Base twT2Carry twT2Base; omega
  have hHtw_le : Htw c ≤ Btw c := by unfold Btw; omega
  have hMul_le : MULStw c ≤ MSCRtw c := by unfold MSCRtw; omega
  have hBaseClean : Clean (setR (twBase0 c) cwK (Ktw c)) := by
    intro s hs
    have h20 : 20 ≤ s.val := by
      rcases (show s = 20 ∨ s = 21 ∨ s = 22 ∨ s = 23 ∨ s = 24 ∨ s = 25 ∨ s = 26 ∨ s = 27 ∨ s = 28 ∨ s = 29 ∨
        s = 30 ∨ s = 31 ∨ s = 32 ∨ s = 33 ∨ s = 34 ∨ s = 35 ∨ s = 36 ∨ s = 37 ∨ s = 38 ∨ s = 39 by
        simpa [scratch] using hs) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hne : ∀ k : Rg, k.val < 20 → s ≠ k := fun k hk h => by rw [h] at h20; omega
    have hs0 : s.val ≠ 0 := by omega
    simp [twBase0, init0, setR, hne cwK (by decide), hne cwL (by decide), hne rM (by decide),
      hne rH (by decide), hne rOQ (by decide), hne rANC (by decide), hs0]
  let ρ0 := setR (twBase0 c) cwK (Ktw c)
  have h1 := setE_spec (w := w) B cwB (by decide) (.add (.reg rH) (.const 4)) (by decide) ρ0 p hBaseClean
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ0, twBase0, setR_other, setR_same]; omega)
    (by simp (disch := decide) only [ρ0, twBase0, init0, setR_other]; simp)
  let ρ1 := setR ρ0 cwB (Btw c)
  have hc1 : Clean ρ1 := hBaseClean.setR _ (by decide) _
  have hEq1 : setR ρ0 cwB (Ex.eval ρ0 (.add (.reg rH) (.const 4))) = ρ1 := by
    simp (disch := decide) only [ρ1, ρ0, twBase0, Ex.eval, setR_other, setR_same]; rfl
  rw [hEq1] at h1
  have h2 := setE_spec (w := w) B cwC (by decide) (.add (.mul (.const 4) (.reg cwB)) (.const 1)) (by decide) ρ1 p hc1
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ1, setR_same]; omega)
    (by simp (disch := decide) only [ρ1, ρ0, twBase0, init0, setR_other]; simp)
  let ρ2 := setR ρ1 cwC (Ctw c)
  have hc2 : Clean ρ2 := hc1.setR _ (by decide) _
  have hEq2 : setR ρ1 cwC (Ex.eval ρ1 (.add (.mul (.const 4) (.reg cwB)) (.const 1))) = ρ2 := by
    simp only [ρ2, ρ1, Ex.eval, setR_same]; rfl
  rw [hEq2] at h2
  have h3 := cwPow2_spec (w := w) B cwK cwD (by decide) (by decide) (by decide) (by decide) (by decide) ρ2 p hc2
    (by simp (disch := decide) only [ρ2, ρ1, ρ0, twBase0, init0, setR_other]; simp)
    (by simp (disch := decide) only [ρ2, ρ1, ρ0, twBase0, init0, setR_other]; simp)
    (by simp (disch := decide) only [ρ2, ρ1, ρ0, twBase0, init0, setR_other]; simp)
    (by simp (disch := decide) only [ρ2, ρ1, ρ0, setR_other, setR_same]; omega)
    (by simp (disch := decide) only [ρ2, ρ1, ρ0, setR_other, setR_same]; change Dtw c ≤ B; omega)
  let ρ3 := setR ρ2 cwD (Dtw c)
  have hc3 : Clean ρ3 := hc2.setR _ (by decide) _
  have hEq3 : setR ρ2 cwD (2 ^ ρ2 cwK) = ρ3 := by
    simp (disch := decide) only [ρ3, ρ2, ρ1, ρ0, setR_other, setR_same]; rfl
  rw [hEq3] at h3
  have h4 := setE_spec (w := w) B cwCELLS (by decide) (.mul (.reg cwD) (.reg cwD)) (by decide) ρ3 p hc3
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ3, setR_same]; have : Dtw c * Dtw c = CELLStw c := rfl; omega)
    (by simp (disch := decide) only [ρ3, ρ2, ρ1, ρ0, twBase0, init0, setR_other]; simp)
  let ρ4 := setR ρ3 cwCELLS (CELLStw c)
  have hc4 : Clean ρ4 := hc3.setR _ (by decide) _
  have hEq4 : setR ρ3 cwCELLS (Ex.eval ρ3 (.mul (.reg cwD) (.reg cwD))) = ρ4 := by
    simp only [ρ4, ρ3, Ex.eval, setR_same]; rfl
  rw [hEq4] at h4
  have h5 := setE_spec (w := w) B cwTBYTES (by decide) (.mul (.reg cwCELLS) (.reg cwB)) (by decide) ρ4 p hc4
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ4, ρ3, ρ2, ρ1, setR_other, setR_same]; have : CELLStw c * Btw c = TBYTEStw c := rfl; omega)
    (by simp (disch := decide) only [ρ4, ρ3, ρ2, ρ1, ρ0, twBase0, init0, setR_other]; simp)
  let ρ5 := setR ρ4 cwTBYTES (TBYTEStw c)
  have hc5 : Clean ρ5 := hc4.setR _ (by decide) _
  have hEq5 : setR ρ4 cwTBYTES (Ex.eval ρ4 (.mul (.reg cwCELLS) (.reg cwB))) = ρ5 := by
    simp (disch := decide) only [ρ5, ρ4, ρ3, ρ2, ρ1, Ex.eval, setR_other, setR_same]; rfl
  rw [hEq5] at h5
  have h6 := setE_spec (w := w) B twX1 (by decide)
    (.add (.mul (.add (.mul (.const 2) (.reg cwB)) (.const 1)) (.reg cwB)) (.mul (.reg cwB) (.reg cwC)))
    (by decide) ρ5 p hc5
    (by
      have hMulDef : (2 * Btw c + 1) * Btw c + Btw c * Ctw c = MULStw c := rfl
      simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, setR_same]
      have ha : (2 * Btw c + 1) * Btw c ≤ MULStw c := by omega
      have hb : Btw c * Ctw c ≤ MULStw c := by omega
      omega)
    (by simp (disch := decide) only [ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, twBase0, init0, setR_other]; simp)
  let ρ6 := setR ρ5 twX1 (MULStw c)
  have hc6 : Clean ρ6 := hc5.setR _ (by decide) _
  have hEq6 : setR ρ5 twX1 (Ex.eval ρ5 (.add (.mul (.add (.mul (.const 2) (.reg cwB)) (.const 1)) (.reg cwB)) (.mul (.reg cwB) (.reg cwC)))) = ρ6 := by
    simp (disch := decide) only [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, Ex.eval, setR_other, setR_same]; rfl
  rw [hEq6] at h6
  have h7 := setE_spec (w := w) B cwISCR (by decide)
    (.add (.mul (.const 2) (.add (.reg cwK) (.const 1))) (.mul (.const 2) (.reg twX1)))
    (by decide) ρ6 p hc6
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same]; omega)
    (by simp (disch := decide) only [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, twBase0, init0, setR_other]; simp)
  let ρ7 := setR ρ6 cwISCR (MSCRtw c)
  have hEq7 : setR ρ6 cwISCR (Ex.eval ρ6 (.add (.mul (.const 2) (.add (.reg cwK) (.const 1))) (.mul (.const 2) (.reg twX1)))) = ρ7 := by
    simp (disch := decide) only [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, Ex.eval, setR_other, setR_same]; rfl
  rw [hEq7] at h7
  have h8 := clear_spec (w := w) twX1 ρ7 p
  have hEndEq : setR ρ7 twX1 0 = twMid c := by
    funext r
    by_cases h1 : r = twX1
    · subst h1; simp (disch := decide) only [twMid, twBase0, init0, setR_other, setR_same]; simp
    · by_cases h2 : r = cwISCR
      · subst h2; simp (disch := decide) only [ρ7, twMid, setR_other, setR_same]
      · simp only [ρ7, ρ6, twMid, setR_other _ _ h1, setR_other _ _ h2]; rfl
  rw [hEndEq] at h8
  refine ((h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq (h7.seq h8))))))).mono ?_).out (by simp)
  have hb1 : cb B ((Ex.add (.reg rH) (.const 4)).cc + 20) (max (Ex.add (.reg rH) (.const 4)).dd 1) ≤ cb B 400 3 :=
    Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
  have hb2 : cb B ((Ex.add (.mul (.const 4) (.reg cwB)) (.const 1)).cc + 20) (max (Ex.add (.mul (.const 4) (.reg cwB)) (.const 1)).dd 1) ≤ cb B 400 3 :=
    Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
  have hb4 : cb B ((Ex.mul (.reg cwD) (.reg cwD)).cc + 20) (max (Ex.mul (.reg cwD) (.reg cwD)).dd 1) ≤ cb B 400 3 :=
    Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
  have hb5 : cb B ((Ex.mul (.reg cwCELLS) (.reg cwB)).cc + 20) (max (Ex.mul (.reg cwCELLS) (.reg cwB)).dd 1) ≤ cb B 400 3 :=
    Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
  have hb6 : cb B ((Ex.add (.mul (.add (.mul (.const 2) (.reg cwB)) (.const 1)) (.reg cwB)) (.mul (.reg cwB) (.reg cwC))).cc + 20)
      (max (Ex.add (.mul (.add (.mul (.const 2) (.reg cwB)) (.const 1)) (.reg cwB)) (.mul (.reg cwB) (.reg cwC))).dd 1) ≤ cb B 600 3 :=
    Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
  have hb7 : cb B ((Ex.add (.mul (.const 2) (.add (.reg cwK) (.const 1))) (.mul (.const 2) (.reg twX1))).cc + 20)
      (max (Ex.add (.mul (.const 2) (.add (.reg cwK) (.const 1))) (.mul (.const 2) (.reg twX1))).dd 1) ≤ cb B 400 3 :=
    Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
  have hb8 : 6 * ρ7 twX1 + 2 ≤ cb B 400 3 := by
    have : ρ7 twX1 = MULStw c := by simp (disch := decide) only [ρ7, ρ6, setR_other, setR_same]
    rw [this]; exact Nat.le_trans (cb_lin 6 2 (by omega)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
  unfold cb at *; omega

private theorem twLayoutB_spec {n : Nat} (c : QuantumCircuit n) (B p : Nat)
    (hB : 20 * (Wtw c + STEPtw c + Ltw c + 20) ≤ B) :
    Runs (encodeQuantumCircuit c) twLayoutB (twMid c) p (TWG c) p (cb B 5000 3) [] := by
  set w := encodeQuantumCircuit c
  have hDpos : 1 ≤ Dtw c := Nat.one_le_pow _ _ (by decide)
  have hCELLSpos : 1 ≤ CELLStw c := Nat.mul_pos hDpos hDpos
  have hBpos : 4 ≤ Btw c := by unfold Btw; omega
  have hDleCELLS : Dtw c ≤ CELLStw c := Nat.le_mul_of_pos_right _ hDpos
  have hCELLSleTBYTES : CELLStw c ≤ TBYTEStw c := Nat.le_mul_of_pos_right _ (by omega)
  have hTBYTESleSTEP : 3 * TBYTEStw c ≤ STEPtw c := by unfold STEPtw; omega
  have hMSCRleSTEP : MSCRtw c ≤ STEPtw c := by
    have : MSCRtw c ≤ CELLStw c * MSCRtw c := Nat.le_mul_of_pos_left _ hCELLSpos
    unfold STEPtw; omega
  have hGSCRleSTEP : GSCRtw c ≤ STEPtw c := by
    have : GSCRtw c ≤ CELLStw c * GSCRtw c := Nat.le_mul_of_pos_left _ hCELLSpos
    unfold STEPtw; omega
  have hTSCRleSTEP : TSCRtw c ≤ STEPtw c := by
    have : TSCRtw c ≤ CELLStw c * TSCRtw c := Nat.le_mul_of_pos_left _ hCELLSpos
    unfold STEPtw; omega
  have hBtw_le : Btw c ≤ Wtw c := by
    unfold Wtw Atw OUTtw twDiffCarry twDiffBase twThrBase twT3Carry twT3Base twT2Carry twT2Base; omega
  have hCtw_le : Ctw c ≤ Wtw c := by
    unfold Wtw Atw OUTtw twDiffCarry twDiffBase twThrBase twT3Carry twT3Base twT2Carry twT2Base; omega
  have hFB_le : twFinalBase c ≤ Wtw c := by
    unfold Wtw Atw OUTtw twDiffCarry twDiffBase twThrBase twT3Carry twT3Base twT2Carry twT2Base; omega
  have hOUT_le : OUTtw c ≤ Wtw c := by unfold Wtw Atw; omega
  have hA_le : Atw c ≤ Wtw c := by unfold Wtw; omega
  have hN_le : n ≤ Wtw c := by unfold Wtw; omega
  have hcMid : Clean (twMid c) := by
    intro s hs
    have h20 : 20 ≤ s.val := by
      rcases (show s = 20 ∨ s = 21 ∨ s = 22 ∨ s = 23 ∨ s = 24 ∨ s = 25 ∨ s = 26 ∨ s = 27 ∨ s = 28 ∨ s = 29 ∨
        s = 30 ∨ s = 31 ∨ s = 32 ∨ s = 33 ∨ s = 34 ∨ s = 35 ∨ s = 36 ∨ s = 37 ∨ s = 38 ∨ s = 39 by
        simpa [scratch] using hs) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hne : ∀ k : Rg, k.val < 20 → s ≠ k := fun k hk h => by rw [h] at h20; omega
    have hs0 : s.val ≠ 0 := by omega
    simp [twMid, twBase0, init0, setR, hne cwISCR (by decide), hne cwTBYTES (by decide), hne cwCELLS (by decide),
      hne cwD (by decide), hne cwC (by decide), hne cwB (by decide), hne cwK (by decide),
      hne cwL (by decide), hne rM (by decide), hne rH (by decide), hne rOQ (by decide), hne rANC (by decide), hs0]
  have h9 := setE_spec (w := w) B cwGSCR (by decide)
    (.add (.mul (.const 2) (.reg cwB)) (.mul (.const 3) (.reg cwC))) (by decide) (twMid c) p hcMid
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, twMid, setR_other, setR_same]; omega)
    (by simp (disch := decide) only [twMid, twBase0, init0, setR_other]; simp)
  let ρ9 := setR (twMid c) cwGSCR (GSCRtw c)
  have hc9 : Clean ρ9 := hcMid.setR _ (by decide) _
  have hEq9 : setR (twMid c) cwGSCR (Ex.eval (twMid c) (.add (.mul (.const 2) (.reg cwB)) (.mul (.const 3) (.reg cwC)))) = ρ9 := by
    simp (disch := decide) only [ρ9, twMid, Ex.eval, setR_other, setR_same]; rfl
  rw [hEq9] at h9
  have h10 := setE_spec (w := w) B cwTSCR (by decide)
    (.add (.mul (.add (.reg cwD) (.const 1)) (.reg cwB)) (.mul (.reg cwD) (.reg cwC))) (by decide) ρ9 p hc9
    (by
      have hTDef : (Dtw c + 1) * Btw c + Dtw c * Ctw c = TSCRtw c := rfl
      simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ9, twMid, setR_other, setR_same]
      omega)
    (by simp (disch := decide) only [ρ9, twMid, twBase0, init0, setR_other]; simp)
  let ρ10 := setR ρ9 cwTSCR (TSCRtw c)
  have hc10 : Clean ρ10 := hc9.setR _ (by decide) _
  have hEq10 : setR ρ9 cwTSCR (Ex.eval ρ9 (.add (.mul (.add (.reg cwD) (.const 1)) (.reg cwB)) (.mul (.reg cwD) (.reg cwC)))) = ρ10 := by
    simp (disch := decide) only [ρ10, ρ9, twMid, Ex.eval, setR_other, setR_same]; rfl
  rw [hEq10] at h10
  have h11 := setE_spec (w := w) B twX1 (by decide)
    (.add (.add (.reg cwISCR) (.reg cwGSCR)) (.reg cwTSCR)) (by decide) ρ10 p hc10
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ10, ρ9, twMid, setR_other, setR_same]; omega)
    (by simp (disch := decide) only [ρ10, ρ9, twMid, twBase0, init0, setR_other]; simp)
  let ρ11 := setR ρ10 twX1 (MSCRtw c + GSCRtw c + TSCRtw c)
  have hc11 : Clean ρ11 := hc10.setR _ (by decide) _
  have hEq11 : setR ρ10 twX1 (Ex.eval ρ10 (.add (.add (.reg cwISCR) (.reg cwGSCR)) (.reg cwTSCR))) = ρ11 := by
    simp (disch := decide) only [ρ11, ρ10, ρ9, twMid, Ex.eval, setR_other, setR_same]
  rw [hEq11] at h11
  have hStepEq : CELLStw c * (MSCRtw c + GSCRtw c + TSCRtw c) + 3 * TBYTEStw c = STEPtw c := by
    unfold STEPtw; rw [Nat.mul_add, Nat.mul_add]; omega
  have h12 := setE_spec (w := w) B cwSTRIDE (by decide)
    (.add (.mul (.reg cwCELLS) (.reg twX1)) (.mul (.const 3) (.reg cwTBYTES))) (by decide) ρ11 p hc11
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ11, ρ10, ρ9, twMid, setR_other, setR_same]; omega)
    (by simp (disch := decide) only [ρ11, ρ10, ρ9, twMid, twBase0, init0, setR_other]; simp)
  let ρ12 := setR ρ11 cwSTRIDE (STEPtw c)
  have hc12 : Clean ρ12 := hc11.setR _ (by decide) _
  have hEq12 : setR ρ11 cwSTRIDE (Ex.eval ρ11 (.add (.mul (.reg cwCELLS) (.reg twX1)) (.mul (.const 3) (.reg cwTBYTES)))) = ρ12 := by
    simp (disch := decide) only [ρ12, ρ11, ρ10, ρ9, twMid, Ex.eval, setR_other, setR_same, hStepEq]
  rw [hEq12] at h12
  have h13 := clear_spec (w := w) twX1 ρ12 p
  let ρ13 := setR ρ12 twX1 0
  have hc13 : Clean ρ13 := hc12.setR _ (by decide) _
  have h14 := setE_spec (w := w) B cwFB (by decide)
    (.add (.const 2) (.mul (.reg cwL) (.reg cwSTRIDE))) (by decide) ρ13 p hc13
    (by
      have hFBDef : 2 + Ltw c * STEPtw c = twFinalBase c := rfl
      simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ13, ρ12, ρ11, ρ10, ρ9, twMid, twBase0, setR_other, setR_same]
      omega)
    (by simp (disch := decide) only [ρ13, ρ12, ρ11, ρ10, ρ9, twMid, twBase0, init0, setR_other]; simp)
  let ρ14 := setR ρ13 cwFB (twFinalBase c)
  have hc14 : Clean ρ14 := hc13.setR _ (by decide) _
  have hEq14 : setR ρ13 cwFB (Ex.eval ρ13 (.add (.const 2) (.mul (.reg cwL) (.reg cwSTRIDE)))) = ρ14 := by
    simp (disch := decide) only [ρ14, ρ13, ρ12, ρ11, ρ10, ρ9, twMid, twBase0, Ex.eval, setR_other, setR_same]; rfl
  rw [hEq14] at h14
  have hOutEq : twFinalBase c + (4 * Btw c + 3 * Ctw c) = OUTtw c := by
    unfold OUTtw twDiffCarry twDiffBase twThrBase twT3Carry twT3Base twT2Carry twT2Base; omega
  have h15 := setE_spec (w := w) B cwOUT (by decide)
    (.add (.reg cwFB) (.add (.mul (.const 4) (.reg cwB)) (.mul (.const 3) (.reg cwC)))) (by decide) ρ14 p hc14
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ14, ρ13, ρ12, ρ11, ρ10, ρ9, twMid, setR_other, setR_same]; omega)
    (by simp (disch := decide) only [ρ14, ρ13, ρ12, ρ11, ρ10, ρ9, twMid, twBase0, init0, setR_other]; simp)
  let ρ15 := setR ρ14 cwOUT (OUTtw c)
  have hc15 : Clean ρ15 := hc14.setR _ (by decide) _
  have hEq15 : setR ρ14 cwOUT (Ex.eval ρ14 (.add (.reg cwFB) (.add (.mul (.const 4) (.reg cwB)) (.mul (.const 3) (.reg cwC))))) = ρ15 := by
    simp (disch := decide) only [ρ15, ρ14, ρ13, ρ12, ρ11, ρ10, ρ9, twMid, Ex.eval, setR_other, setR_same, hOutEq]
  rw [hEq15] at h15
  have h16 := setE_spec (w := w) B cwA (by decide) (.add (.reg cwOUT) (.const 1)) (by decide) ρ15 p hc15
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ15, setR_same]; have : OUTtw c + 1 = Atw c := rfl; omega)
    (by simp (disch := decide) only [ρ15, ρ14, ρ13, ρ12, ρ11, ρ10, ρ9, twMid, twBase0, init0, setR_other]; simp)
  let ρ16 := setR ρ15 cwA (Atw c)
  have hc16 : Clean ρ16 := hc15.setR _ (by decide) _
  have hEq16 : setR ρ15 cwA (Ex.eval ρ15 (.add (.reg cwOUT) (.const 1))) = ρ16 := by
    simp only [ρ16, ρ15, Ex.eval, setR_same]; rfl
  rw [hEq16] at h16
  have h17 := setE_spec (w := w) B rW (by decide) (.add (.reg rN) (.reg cwA)) (by decide) ρ16 p hc16
    (by
      have hN : ρ16 rN = n := by simp (disch := decide) only [ρ16, ρ15, ρ14, ρ13, ρ12, ρ11, ρ10, ρ9, twMid, twBase0, init0, setR_other]; rfl
      have hA : ρ16 cwA = Atw c := setR_same _ _ _
      simp only [Ex.AllLe, Ex.eval, hN, hA]
      have : n + Atw c = Wtw c := rfl; omega)
    (by simp (disch := decide) only [ρ16, ρ15, ρ14, ρ13, ρ12, ρ11, ρ10, ρ9, twMid, twBase0, init0, setR_other]; simp)
  have hEndEq : setR ρ16 rW (Ex.eval ρ16 (.add (.reg rN) (.reg cwA))) = TWG c := by
    funext r
    rcases r with ⟨v, hv⟩
    match v with
    | 0 => rw [show (⟨0, hv⟩ : Rg) = rN from rfl, TWG_N]; simp (disch := decide) only [ρ16, ρ15, ρ14, ρ13, ρ12, ρ11, ρ10, ρ9, twMid, twBase0, init0, setR_other]; rfl
    | 1 => rw [show (⟨1, hv⟩ : Rg) = rANC from rfl, TWG_ANC]; simp (disch := decide) only [ρ16, ρ15, ρ14, ρ13, ρ12, ρ11, ρ10, ρ9, twMid, twBase0, setR_other, setR_same]
    | 2 => rw [show (⟨2, hv⟩ : Rg) = rOQ from rfl, TWG_OQ]; simp (disch := decide) only [ρ16, ρ15, ρ14, ρ13, ρ12, ρ11, ρ10, ρ9, twMid, twBase0, setR_other, setR_same]
    | 3 => rw [show (⟨3, hv⟩ : Rg) = rH from rfl, TWG_H]; simp (disch := decide) only [ρ16, ρ15, ρ14, ρ13, ρ12, ρ11, ρ10, ρ9, twMid, twBase0, setR_other, setR_same]
    | 4 => rw [show (⟨4, hv⟩ : Rg) = rM from rfl, TWG_M]; simp (disch := decide) only [ρ16, ρ15, ρ14, ρ13, ρ12, ρ11, ρ10, ρ9, twMid, twBase0, setR_other, setR_same]
    | 5 => rw [show (⟨5, hv⟩ : Rg) = cwL from rfl, TWG_L]; simp (disch := decide) only [ρ16, ρ15, ρ14, ρ13, ρ12, ρ11, ρ10, ρ9, twMid, twBase0, setR_other, setR_same]
    | 6 => rw [show (⟨6, hv⟩ : Rg) = cwB from rfl, TWG_B]; simp (disch := decide) only [ρ16, ρ15, ρ14, ρ13, ρ12, ρ11, ρ10, ρ9, twMid, setR_other, setR_same]
    | 7 => rw [show (⟨7, hv⟩ : Rg) = cwC from rfl, TWG_C]; simp (disch := decide) only [ρ16, ρ15, ρ14, ρ13, ρ12, ρ11, ρ10, ρ9, twMid, setR_other, setR_same]
    | 8 => rw [show (⟨8, hv⟩ : Rg) = cwK from rfl, TWG_K]; simp (disch := decide) only [ρ16, ρ15, ρ14, ρ13, ρ12, ρ11, ρ10, ρ9, twMid, setR_other, setR_same]
    | 9 => rw [show (⟨9, hv⟩ : Rg) = cwD from rfl, TWG_D]; simp (disch := decide) only [ρ16, ρ15, ρ14, ρ13, ρ12, ρ11, ρ10, ρ9, twMid, setR_other, setR_same]
    | 10 => rw [show (⟨10, hv⟩ : Rg) = cwCELLS from rfl, TWG_CELLS]; simp (disch := decide) only [ρ16, ρ15, ρ14, ρ13, ρ12, ρ11, ρ10, ρ9, twMid, setR_other, setR_same]
    | 11 => rw [show (⟨11, hv⟩ : Rg) = cwTBYTES from rfl, TWG_TBYTES]; simp (disch := decide) only [ρ16, ρ15, ρ14, ρ13, ρ12, ρ11, ρ10, ρ9, twMid, setR_other, setR_same]
    | 12 => rw [show (⟨12, hv⟩ : Rg) = cwSTRIDE from rfl, TWG_STRIDE]; simp (disch := decide) only [ρ16, ρ15, ρ14, ρ13, ρ12, setR_other, setR_same]
    | 13 => rw [show (⟨13, hv⟩ : Rg) = cwA from rfl, TWG_A]; simp (disch := decide) only [ρ16, setR_other, setR_same]
    | 14 => rw [show (⟨14, hv⟩ : Rg) = rW from rfl, TWG_W]; simp (disch := decide) only [ρ16, ρ15, ρ14, ρ13, ρ12, ρ11, ρ10, ρ9, twMid, twBase0, init0, Ex.eval, setR_other, setR_same]; rfl
    | 15 => rw [show (⟨15, hv⟩ : Rg) = cwOUT from rfl, TWG_OUT]; simp (disch := decide) only [ρ16, ρ15, setR_other, setR_same]
    | 16 => rw [show (⟨16, hv⟩ : Rg) = cwISCR from rfl, TWG_ISCR]; simp (disch := decide) only [ρ16, ρ15, ρ14, ρ13, ρ12, ρ11, ρ10, ρ9, twMid, setR_other, setR_same]
    | 17 => rw [show (⟨17, hv⟩ : Rg) = cwGSCR from rfl, TWG_GSCR]; simp (disch := decide) only [ρ16, ρ15, ρ14, ρ13, ρ12, ρ11, ρ10, ρ9, setR_other, setR_same]
    | 18 => rw [show (⟨18, hv⟩ : Rg) = cwTSCR from rfl, TWG_TSCR]; simp (disch := decide) only [ρ16, ρ15, ρ14, ρ13, ρ12, ρ11, ρ10, setR_other, setR_same]
    | 19 => rw [show (⟨19, hv⟩ : Rg) = cwFB from rfl, TWG_FB]; simp (disch := decide) only [ρ16, ρ15, ρ14, setR_other, setR_same]
    | k + 20 =>
      by_cases hk : k + 20 = 54
      · have : (⟨k + 20, hv⟩ : Rg) = twX1 := Fin.ext hk
        rw [this, TWG_hi c twX1 (by decide)]
        simp (disch := decide) only [ρ16, ρ15, ρ14, ρ13, setR_other, setR_same]
      · have hne : ∀ r0 : Rg, r0.val < 20 ∨ r0.val = 54 → (⟨k + 20, hv⟩ : Rg) ≠ r0 := fun r0 hr h => by
          have := congrArg Fin.val h; dsimp at this; omega
        have hk0 : k + 20 ≠ 0 := by omega
        simp only [TWG, ρ16, ρ15, ρ14, ρ13, ρ12, ρ11, ρ10, ρ9, twMid, twBase0, init0,
          setR_other _ _ (hne rW (by decide)), setR_other _ _ (hne cwA (by decide)),
          setR_other _ _ (hne cwOUT (by decide)), setR_other _ _ (hne cwFB (by decide)),
          setR_other _ _ (hne twX1 (by decide)), setR_other _ _ (hne cwSTRIDE (by decide)),
          setR_other _ _ (hne cwTSCR (by decide)), setR_other _ _ (hne cwGSCR (by decide)),
          setR_other _ _ (hne cwISCR (by decide)), setR_other _ _ (hne cwTBYTES (by decide)),
          setR_other _ _ (hne cwCELLS (by decide)), setR_other _ _ (hne cwD (by decide)),
          setR_other _ _ (hne cwC (by decide)), setR_other _ _ (hne cwB (by decide)),
          setR_other _ _ (hne cwK (by decide)), setR_other _ _ (hne cwL (by decide)),
          setR_other _ _ (hne rM (by decide)), setR_other _ _ (hne rH (by decide)),
          setR_other _ _ (hne rOQ (by decide)), setR_other _ _ (hne rANC (by decide)), hk0, ↓reduceIte]
  rw [hEndEq] at h17
  refine ((h9.seq (h10.seq (h11.seq (h12.seq (h13.seq (h14.seq (h15.seq (h16.seq h17)))))))).mono ?_).out (by simp)
  have hb9 : cb B ((Ex.add (.mul (.const 2) (.reg cwB)) (.mul (.const 3) (.reg cwC))).cc + 20)
      (max (Ex.add (.mul (.const 2) (.reg cwB)) (.mul (.const 3) (.reg cwC))).dd 1) ≤ cb B 400 3 :=
    Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
  have hb10 : cb B ((Ex.add (.mul (.add (.reg cwD) (.const 1)) (.reg cwB)) (.mul (.reg cwD) (.reg cwC))).cc + 20)
      (max (Ex.add (.mul (.add (.reg cwD) (.const 1)) (.reg cwB)) (.mul (.reg cwD) (.reg cwC))).dd 1) ≤ cb B 400 3 :=
    Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
  have hb11 : cb B ((Ex.add (.add (.reg cwISCR) (.reg cwGSCR)) (.reg cwTSCR)).cc + 20)
      (max (Ex.add (.add (.reg cwISCR) (.reg cwGSCR)) (.reg cwTSCR)).dd 1) ≤ cb B 400 3 :=
    Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
  have hb12 : cb B ((Ex.add (.mul (.reg cwCELLS) (.reg twX1)) (.mul (.const 3) (.reg cwTBYTES))).cc + 20)
      (max (Ex.add (.mul (.reg cwCELLS) (.reg twX1)) (.mul (.const 3) (.reg cwTBYTES))).dd 1) ≤ cb B 400 3 :=
    Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
  have hb13 : 6 * ρ12 twX1 + 2 ≤ cb B 400 3 := by
    have : ρ12 twX1 = MSCRtw c + GSCRtw c + TSCRtw c := by simp (disch := decide) only [ρ12, ρ11, setR_other, setR_same]
    rw [this]; exact Nat.le_trans (cb_lin 6 2 (by omega)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
  have hb14 : cb B ((Ex.add (.const 2) (.mul (.reg cwL) (.reg cwSTRIDE))).cc + 20)
      (max (Ex.add (.const 2) (.mul (.reg cwL) (.reg cwSTRIDE))).dd 1) ≤ cb B 400 3 :=
    Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
  have hb15 : cb B ((Ex.add (.reg cwFB) (.add (.mul (.const 4) (.reg cwB)) (.mul (.const 3) (.reg cwC)))).cc + 20)
      (max (Ex.add (.reg cwFB) (.add (.mul (.const 4) (.reg cwB)) (.mul (.const 3) (.reg cwC)))).dd 1) ≤ cb B 400 3 :=
    Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
  have hb16 : cb B ((Ex.add (.reg cwOUT) (.const 1)).cc + 20) (max (Ex.add (.reg cwOUT) (.const 1)).dd 1) ≤ cb B 400 3 :=
    Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
  have hb17 : cb B ((Ex.add (.reg rN) (.reg cwA)).cc + 20) (max (Ex.add (.reg rN) (.reg cwA)).dd 1) ≤ cb B 400 3 :=
    Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
  unfold cb at *; omega

private theorem twLayout_spec {n : Nat} (c : QuantumCircuit n) (B p : Nat)
    (hB : 20 * (Wtw c + STEPtw c + Ltw c + 20) ≤ B) :
    Runs (encodeQuantumCircuit c) twLayout (setR (twBase0 c) cwK (Ktw c)) p (TWG c) p (cb B 10000 3) [] :=
  (((twLayoutA_spec c B p hB).seq (twLayoutB_spec c B p hB)).mono (by unfold cb; omega)).out (by simp)

def twSetup : ArrStmt NR :=
  .seq (.base cwReadHdr) (.seq twBuildAll (.seq twComputeK (.base twLayout)))

private theorem twSetup_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (hB : 20 * (Wtw c + STEPtw c + n + c.ancillas + (Ltw c + 1) * Mtw c * (Ltw c + 1) +
      (Ltw c + 1) * (Ltw c + 1) + (encodeQuantumCircuit c).length + 100) ≤ B) :
    let w := encodeQuantumCircuit c
    ∃ A' p', p' ≤ B ∧ OwnerArr c (Ltw c) A' ∧ SubtreeArr c (Ltw c) A' ∧
      ArrRuns w twSetup (init0 n) w.length arrs0 (TWG c) p' A' (cb B 90000 5) [] := by
  intro w
  have hAtwLe : Atw c ≤ Wtw c := by unfold Wtw; omega
  have hHdr := ArrRuns.of_base arrs0 (twReadHdr_spec c B (by omega))
  have hBaseClean : Clean (twBase0 c) := by
    intro s hs
    have h20 : 20 ≤ s.val := by
      rcases (show s = 20 ∨ s = 21 ∨ s = 22 ∨ s = 23 ∨ s = 24 ∨ s = 25 ∨ s = 26 ∨ s = 27 ∨ s = 28 ∨ s = 29 ∨
        s = 30 ∨ s = 31 ∨ s = 32 ∨ s = 33 ∨ s = 34 ∨ s = 35 ∨ s = 36 ∨ s = 37 ∨ s = 38 ∨ s = 39 by
        simpa [scratch] using hs) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hne : ∀ k : Rg, k.val < 20 → s ≠ k := fun k hk h => by rw [h] at h20; omega
    have hs0 : s.val ≠ 0 := by omega
    simp [twBase0, init0, setR, hne cwL (by decide), hne rM (by decide),
      hne rH (by decide), hne rOQ (by decide), hne rANC (by decide), hs0]
  have hBuild := twBuildAll_spec c B (twBase0 c) w.length hBaseClean
    (by simp (disch := decide) only [twBase0, setR_other, setR_same])
    (by simp (disch := decide) only [twBase0, setR_other, setR_same])
    (by simp (disch := decide) only [twBase0, setR_other, setR_same])
    (by simp (disch := decide) only [twBase0, init0, setR_other]; simp)
    (by simp (disch := decide) only [twBase0, init0, setR_other]; simp)
    (by simp (disch := decide) only [twBase0, init0, setR_other]; simp)
    (by simp (disch := decide) only [twBase0, init0, setR_other]; simp)
    (by change (encodeQuantumCircuit c).length ≤ B; omega) (by omega)
  obtain ⟨A', hOwn', hSub', p', hp', hRunBuild⟩ := hBuild
  have hCompK := twComputeK_spec c B (twBase0 c) p' A' hBaseClean hOwn'
    (by simp (disch := decide) only [twBase0, setR_other, setR_same])
    (by simp (disch := decide) only [twBase0, setR_other, setR_same])
    (by simp (disch := decide) only [twBase0, init0, setR_other]; simp)
    (by simp (disch := decide) only [twBase0, init0, setR_other]; simp)
    (by omega)
  have hLay := ArrRuns.of_base A' (twLayout_spec c B p' (by
    have : Ltw c ≤ (Ltw c + 1) * (Ltw c + 1) := Nat.le_trans (Nat.le_succ _) (Nat.le_mul_self _)
    omega))
  refine ⟨A', p', hp', hOwn', hSub', ?_⟩
  refine ArrRuns.out ((hHdr.seq (hRunBuild.seq (hCompK.seq hLay))).mono ?_) (by simp)
  have h1 : cb B 6000 3 ≤ cb B 6000 5 := cb_d (by decide)
  have h2 : cb B 5000 4 ≤ cb B 5000 5 := cb_d (by decide)
  have h3 : cb B 10000 3 ≤ cb B 10000 5 := cb_d (by decide)
  unfold cb at *; omega

/-! ### 3e. Multiplier & Bit-Array Projection/Replacement Helpers (twEmitMulReg, twProjBits, twReplaceBits) -/

def twEmitMulReg : Stmt NR :=
  loopE twJ twJC (.reg cwB)
    (.seq
      (loopE twX1 cwQ1 (.sub (.reg cwB) (.reg twJ))
        (andM (.add (.reg rG2) (.reg twJ))
              (.add (.reg rG1) (.reg twX1))
              (.add (.add (.add (.reg rG3) (.mul (.reg twJ) (.reg cwB))) (.reg twJ)) (.reg twX1))))
      (.seq (setE twDO (.add (.add (.reg rG3) (.mul (.reg cwB) (.reg cwB))) (.mul (.reg twJ) (.reg cwB))))
        (.seq (setE twX1 (.add (.reg rG3) (.mul (.reg twJ) (.reg cwB))))
          (.seq (setE rFL (.add (.add (.reg rG3) (.mul (.reg cwB) (.reg cwB))) (.mul (.add (.reg twJ) (.const 1)) (.reg cwB))))
            (.seq (setE cwQ1 (.add (.add (.reg rG3) (.mul (.add (.mul (.const 2) (.reg cwB)) (.const 1)) (.reg cwB))) (.mul (.reg twJ) (.reg cwC))))
              (.seq (cwEmitAddSub cwQ5 twDO twX1 rFL cwQ1)
                (.seq (clear twDO) (.seq (clear twX1) (.seq (clear rFL) (clear cwQ1))))))))))

private theorem twEmitMulReg_spec {w : List OutSym} (B : Nat)
    (σ : Regs NR) (p : Nat) (hc : Clean σ)
    (hZ : σ twJ = 0 ∧ σ twJC = 0 ∧ σ twDO = 0 ∧ σ twX1 = 0 ∧ σ rFL = 0 ∧
          σ cwQ1 = 0 ∧ σ cwQ2 = 0 ∧ σ cwQ3 = 0 ∧ σ cwQ4 = 0 ∧ σ cwQ5 = 0)
    (hCeq : σ cwC = 4 * σ cwB + 1)
    (hbd : 25 * (σ rG1 + σ rG2 + σ rG3 + MULSTRIDE (σ cwB) + σ cwB + σ cwC + σ rW + 20) ≤ B) :
    Runs w twEmitMulReg σ p σ p (cb B 100000 4)
      (E (σ rW) (mulRegG (σ cwB) (σ rG1) (σ rG2) (σ rG3))) := by
  have hMulDef : MULSTRIDE (σ cwB) = (2 * σ cwB + 1) * σ cwB + σ cwB * (4 * σ cwB + 1) := rfl
  have hBB_le : σ cwB * σ cwB ≤ MULSTRIDE (σ cwB) := by
    have : σ cwB * σ cwB ≤ (2 * σ cwB + 1) * σ cwB := Nat.mul_le_mul_right _ (by omega)
    omega
  have hL := loopE_spec (w := w) B twJ twJC (by decide) (by decide) (by decide)
    (.reg cwB) (by decide) _ σ p hc hZ.1 hZ.2.1 (by simp [Ex.AllLe]; omega) 90000 3 (by decide)
    (fun j => E (σ rW) (
      ((List.range (σ cwB - j)).flatMap fun i =>
        andG (σ rG2 + j) (σ rG1 + i) (σ rG3 + j * σ cwB + j + i)) ++
      addSubG (σ cwB) false
        (σ rG3 + σ cwB * σ cwB + j * σ cwB) (σ rG3 + j * σ cwB)
        (σ rG3 + σ cwB * σ cwB + (j + 1) * σ cwB)
        (σ rG3 + (2 * σ cwB + 1) * σ cwB + j * (4 * σ cwB + 1))))
    (by
      intro j hj
      simp only [Ex.eval] at hj
      let ρ := setR (setR σ twJ j) twJC (σ cwB - j)
      have hcρ : Clean ρ := (hc.setR _ (by decide) _).setR _ (by decide) _
      have hjB_le : j * σ cwB ≤ σ cwB * σ cwB := Nat.mul_le_mul_right _ (by omega)
      have hj1B_le : (j + 1) * σ cwB ≤ σ cwB * σ cwB := Nat.mul_le_mul_right _ (by omega)
      have hjC_le : j * σ cwC ≤ σ cwB * σ cwC := Nat.mul_le_mul_right _ (by omega)
      have hBC_le : σ cwB * σ cwC ≤ MULSTRIDE (σ cwB) := by rw [hCeq]; omega
      have h2B1B_le : (2 * σ cwB + 1) * σ cwB ≤ MULSTRIDE (σ cwB) := by omega
      have hInner := loopE_spec (w := w) B twX1 cwQ1 (by decide) (by decide) (by decide)
        (.sub (.reg cwB) (.reg twJ)) (by decide) _ ρ p hcρ
        (by simp (disch := decide) only [ρ, setR_other, hZ])
        (by simp (disch := decide) only [ρ, setR_other, hZ])
        (by simp (disch := decide) only [Ex.AllLe, ρ, setR_other, setR_same]; omega)
        8000 2 (by decide)
        (fun i => E (σ rW) (andG (σ rG2 + j) (σ rG1 + i) (σ rG3 + j * σ cwB + j + i)))
        (by
          intro i hi
          simp (disch := decide) only [Ex.eval, ρ, setR_other, setR_same] at hi
          let ρi := setR (setR ρ twX1 i) cwQ1 (σ cwB - j - i)
          have hcρi : Clean ρi := (hcρ.setR _ (by decide) _).setR _ (by decide) _
          have hm := andM_spec (w := w) B
            (.add (.reg rG2) (.reg twJ)) (.add (.reg rG1) (.reg twX1))
            (.add (.add (.add (.reg rG3) (.mul (.reg twJ) (.reg cwB))) (.reg twJ)) (.reg twX1))
            (by decide) (by decide) (by decide) ρi p hcρi
            (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρi, ρ, setR_other, setR_same]; omega)
            (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρi, ρ, setR_other, setR_same]; omega)
            (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρi, ρ, setR_other, setR_same]; omega)
            (by simp (disch := decide) only [Ex.eval, ρi, ρ, setR_other, setR_same]; omega)
          have hOutEq : E (ρi rW) (andG (Ex.eval ρi (.add (.reg rG2) (.reg twJ)))
              (Ex.eval ρi (.add (.reg rG1) (.reg twX1)))
              (Ex.eval ρi (.add (.add (.add (.reg rG3) (.mul (.reg twJ) (.reg cwB))) (.reg twJ)) (.reg twX1)))) =
              E (σ rW) (andG (σ rG2 + j) (σ rG1 + i) (σ rG3 + j * σ cwB + j + i)) := by
            simp (disch := decide) only [Ex.eval, ρi, ρ, setR_other, setR_same]
          rw [hOutEq] at hm
          exact hm.mono (cb_c (by decide)))
      have hInner' := (hInner.mono (cb_c (c' := 8100) (by decide))).out
        (out' := E (σ rW) ((List.range (σ cwB - j)).flatMap fun i => andG (σ rG2 + j) (σ rG1 + i) (σ rG3 + j * σ cwB + j + i)))
        (by rw [E_flatMap]; simp (disch := decide) only [Ex.eval, ρ, setR_other, setR_same])
      let accJ := σ rG3 + σ cwB * σ cwB + j * σ cwB
      let partJ := σ rG3 + j * σ cwB
      let accJ1 := σ rG3 + σ cwB * σ cwB + (j + 1) * σ cwB
      let carJ := σ rG3 + (2 * σ cwB + 1) * σ cwB + j * σ cwC
      have hS1 := setE_spec (w := w) B twDO (by decide)
        (.add (.add (.reg rG3) (.mul (.reg cwB) (.reg cwB))) (.mul (.reg twJ) (.reg cwB))) (by decide) ρ p hcρ
        (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ, setR_other, setR_same]; omega)
        (by simp (disch := decide) only [ρ, setR_other, hZ]; exact Nat.zero_le _)
      let ρ1 := setR ρ twDO accJ
      have hc1 : Clean ρ1 := hcρ.setR _ (by decide) _
      rw [show setR ρ twDO (Ex.eval ρ _) = ρ1 by simp (disch := decide) only [ρ1, ρ, Ex.eval, setR_other, setR_same, accJ]] at hS1
      have hS2 := setE_spec (w := w) B twX1 (by decide)
        (.add (.reg rG3) (.mul (.reg twJ) (.reg cwB))) (by decide) ρ1 p hc1
        (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ1, ρ, setR_other, setR_same]; omega)
        (by simp (disch := decide) only [ρ1, ρ, setR_other, hZ]; exact Nat.zero_le _)
      let ρ2 := setR ρ1 twX1 partJ
      have hc2 : Clean ρ2 := hc1.setR _ (by decide) _
      rw [show setR ρ1 twX1 (Ex.eval ρ1 _) = ρ2 by simp (disch := decide) only [ρ2, ρ1, ρ, Ex.eval, setR_other, setR_same, partJ]] at hS2
      have hS3 := setE_spec (w := w) B rFL (by decide)
        (.add (.add (.reg rG3) (.mul (.reg cwB) (.reg cwB))) (.mul (.add (.reg twJ) (.const 1)) (.reg cwB))) (by decide) ρ2 p hc2
        (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ2, ρ1, ρ, setR_other, setR_same]; omega)
        (by simp (disch := decide) only [ρ2, ρ1, ρ, setR_other, hZ]; exact Nat.zero_le _)
      let ρ3 := setR ρ2 rFL accJ1
      have hc3 : Clean ρ3 := hc2.setR _ (by decide) _
      rw [show setR ρ2 rFL (Ex.eval ρ2 _) = ρ3 by simp (disch := decide) only [ρ3, ρ2, ρ1, ρ, Ex.eval, setR_other, setR_same, accJ1]] at hS3
      have hS4 := setE_spec (w := w) B cwQ1 (by decide)
        (.add (.add (.reg rG3) (.mul (.add (.mul (.const 2) (.reg cwB)) (.const 1)) (.reg cwB))) (.mul (.reg twJ) (.reg cwC))) (by decide) ρ3 p hc3
        (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ3, ρ2, ρ1, ρ, setR_other, setR_same]; omega)
        (by simp (disch := decide) only [ρ3, ρ2, ρ1, ρ, setR_other, hZ]; exact Nat.zero_le _)
      let ρ4 := setR ρ3 cwQ1 carJ
      have hc4 : Clean ρ4 := hc3.setR _ (by decide) _
      rw [show setR ρ3 cwQ1 (Ex.eval ρ3 _) = ρ4 by simp (disch := decide) only [ρ4, ρ3, ρ2, ρ1, ρ, Ex.eval, setR_other, setR_same, carJ]] at hS4
      have hAdd := cwEmitAddSub_spec (w := w) B cwQ5 twDO twX1 rFL cwQ1
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) ρ4 p hc4
        (by simp (disch := decide) only [ρ4, ρ3, ρ2, ρ1, ρ, setR_other, hZ])
        (by simp (disch := decide) only [ρ4, ρ3, ρ2, ρ1, ρ, setR_other, hZ])
        (by simp (disch := decide) only [ρ4, ρ3, ρ2, ρ1, ρ, setR_other, hZ])
        (by simp (disch := decide) only [ρ4, ρ3, ρ2, ρ1, ρ, setR_other, hZ]; exact Nat.zero_le _)
        (by simp (disch := decide) only [ρ4, ρ3, ρ2, ρ1, ρ, setR_other]; omega)
        (by simp (disch := decide) only [ρ4, ρ3, ρ2, ρ1, ρ, setR_other, setR_same, accJ, partJ, accJ1, carJ]; omega)
      have hAddOut : E (ρ4 rW) (addSubG (ρ4 cwB) (decide (ρ4 cwQ5 ≠ 0)) (ρ4 twDO) (ρ4 twX1) (ρ4 rFL) (ρ4 cwQ1)) =
          E (σ rW) (addSubG (σ cwB) false accJ partJ accJ1 (σ rG3 + (2 * σ cwB + 1) * σ cwB + j * (4 * σ cwB + 1))) := by
        simp (disch := decide) only [ρ4, ρ3, ρ2, ρ1, ρ, setR_other, setR_same, hZ, carJ, hCeq]; rfl
      rw [hAddOut] at hAdd
      have hC1 := clear_spec (w := w) twDO ρ4 p
      let ρ5 := setR ρ4 twDO 0
      have hC2 := clear_spec (w := w) twX1 ρ5 p
      let ρ6 := setR ρ5 twX1 0
      have hC3 := clear_spec (w := w) rFL ρ6 p
      let ρ7 := setR ρ6 rFL 0
      have hC4 := clear_spec (w := w) cwQ1 ρ7 p
      have hEndEq : setR ρ7 cwQ1 0 = ρ := by
        funext r
        by_cases h1 : r = cwQ1; · subst h1; simp [ρ7, setR_same, ρ, setR_other _ _ (by decide : cwQ1 ≠ twJC), setR_other _ _ (by decide : cwQ1 ≠ twJ), hZ]
        by_cases h2 : r = rFL; · subst h2; simp [ρ7, ρ6, setR_other _ _ h1, setR_same, ρ, setR_other _ _ (by decide : rFL ≠ twJC), setR_other _ _ (by decide : rFL ≠ twJ), hZ]
        by_cases h3 : r = twX1; · subst h3; simp [ρ7, ρ6, ρ5, setR_other _ _ h1, setR_other _ _ h2, setR_same, ρ, setR_other _ _ (by decide : twX1 ≠ twJC), setR_other _ _ (by decide : twX1 ≠ twJ), hZ]
        by_cases h4 : r = twDO; · subst h4; simp [ρ7, ρ6, ρ5, ρ4, setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3, setR_same, ρ, setR_other _ _ (by decide : twDO ≠ twJC), setR_other _ _ (by decide : twDO ≠ twJ), hZ]
        simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3, setR_other _ _ h4]
      rw [hEndEq] at hC4
      have hSeq := hInner'.seq (hS1.seq (hS2.seq (hS3.seq (hS4.seq (hAdd.seq (hC1.seq (hC2.seq (hC3.seq hC4))))))))
      refine (hSeq.mono ?_).out (by simp [accJ, partJ, accJ1, E_append])
      have hs1 : cb B (((Ex.add (.add (.reg rG3) (.mul (.reg cwB) (.reg cwB))) (.mul (.reg twJ) (.reg cwB)))).cc + 20)
          (max (((Ex.add (.add (.reg rG3) (.mul (.reg cwB) (.reg cwB))) (.mul (.reg twJ) (.reg cwB)))).dd) 1) ≤ cb B 400 3 :=
        Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
      have hs2 : cb B (((Ex.add (.reg rG3) (.mul (.reg twJ) (.reg cwB)))).cc + 20)
          (max (((Ex.add (.reg rG3) (.mul (.reg twJ) (.reg cwB)))).dd) 1) ≤ cb B 400 3 :=
        Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
      have hs3 : cb B (((Ex.add (.add (.reg rG3) (.mul (.reg cwB) (.reg cwB))) (.mul (.add (.reg twJ) (.const 1)) (.reg cwB)))).cc + 20)
          (max (((Ex.add (.add (.reg rG3) (.mul (.reg cwB) (.reg cwB))) (.mul (.add (.reg twJ) (.const 1)) (.reg cwB)))).dd) 1) ≤ cb B 400 3 :=
        Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
      have hs4 : cb B (((Ex.add (.add (.reg rG3) (.mul (.add (.mul (.const 2) (.reg cwB)) (.const 1)) (.reg cwB))) (.mul (.reg twJ) (.reg cwC)))).cc + 20)
          (max (((Ex.add (.add (.reg rG3) (.mul (.add (.mul (.const 2) (.reg cwB)) (.const 1)) (.reg cwB))) (.mul (.reg twJ) (.reg cwC)))).dd) 1) ≤ cb B 600 3 :=
        Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
      have hclr : (6 * ρ4 twDO + 2) + ((6 * ρ5 twX1 + 2) + ((6 * ρ6 rFL + 2) + (6 * ρ7 cwQ1 + 2))) ≤ cb B 200 3 := by
        have e1 : ρ4 twDO = accJ := by simp (disch := decide) only [ρ4, ρ3, ρ2, ρ1, setR_other, setR_same]
        have e2 : ρ5 twX1 = partJ := by simp (disch := decide) only [ρ5, ρ4, ρ3, ρ2, setR_other, setR_same]
        have e3 : ρ6 rFL = accJ1 := by simp (disch := decide) only [ρ6, ρ5, ρ4, ρ3, setR_other, setR_same]
        have e4 : ρ7 cwQ1 = carJ := by simp (disch := decide) only [ρ7, ρ6, ρ5, ρ4, setR_other, setR_same]
        rw [e1, e2, e3, e4]
        have hsum : (6 * accJ + 2) + ((6 * partJ + 2) + ((6 * accJ1 + 2) + (6 * carJ + 2))) ≤ 24 * B + 8 := by
          dsimp only [accJ, partJ, accJ1, carJ]; omega
        exact Nat.le_trans hsum (Nat.le_trans (cb_lin 24 8 (Nat.le_refl B))
          (Nat.le_trans (cb_c (c' := 200) (by decide)) (cb_d (d' := 3) (by decide))))
      simp only [show (2 : Nat) + 1 = 3 by rfl] at *
      unfold cb at *; omega)
  refine (hL.mono (cb_c (by decide))).out ?_
  simp only [Ex.eval, mulRegG, E_flatMap]

private def twProjScan {m : Nat} (pS pW : Fin m → Bool) (a : Nat) : Nat → Nat × Nat × Nat
  | 0 => (0, 0, 0)
  | k + 1 =>
    let (iW, iS, acc) := twProjScan pS pW a k
    if hk : k < m then
      let u : Fin m := ⟨k, hk⟩
      if pW u then
        if pS u then (iW + 1, iS + 1, acc + if a.testBit iW then 2 ^ iS else 0)
        else (iW + 1, iS, acc)
      else (iW, iS, acc)
    else (iW, iS, acc)

private theorem twFinRange_take_succ {m k : Nat} (hk : k < m) :
    (List.finRange m).take (k + 1) = (List.finRange m).take k ++ [⟨k, hk⟩] := by
  have h1 : k < (List.finRange m).length := by simp [hk]
  rw [List.take_add_one, List.getElem?_eq_getElem h1, Option.toList_some, List.getElem_finRange]; rfl

private theorem twIdxOf_filter_finRange {m : Nat} (p : Fin m → Bool) (u : Fin m) (hu : p u = true) :
    idxOf ((List.finRange m).filter p) u = (((List.finRange m).take u.val).filter p).length := by
  have hsplit : List.finRange m = (List.finRange m).take u.val ++ u :: (List.finRange m).drop (u.val + 1) := by
    have h1 := List.take_append_drop u.val (List.finRange m)
    have h2 : (List.finRange m).drop u.val = u :: (List.finRange m).drop (u.val + 1) := by
      have hlt : u.val < (List.finRange m).length := by simp [u.isLt]
      rw [List.drop_eq_getElem_cons hlt, List.getElem_finRange]; rfl
    rw [← h2, h1]
  have hnotmem : u ∉ ((List.finRange m).take u.val).filter p := by
    intro hm
    have hmem := (List.mem_filter.mp hm).1
    rw [List.mem_iff_getElem] at hmem
    obtain ⟨j, hj, hju⟩ := hmem
    rw [List.length_take, List.length_finRange, Nat.min_eq_left (Nat.le_of_lt u.isLt)] at hj
    rw [List.getElem_take, List.getElem_finRange] at hju
    have := congrArg Fin.val hju; dsimp at this; omega
  have haux : ∀ (l1 l2 : List (Fin m)), u ∉ l1 → idxOf (l1 ++ u :: l2) u = l1.length := by
    intro l1 l2 hnm
    induction l1 with
    | nil => simp [idxOf]
    | cons x r ih =>
      have hxu : x ≠ u := fun h => hnm (h ▸ List.mem_cons_self ..)
      simp only [List.cons_append, idxOf, hxu, ↓reduceIte, List.length_cons]
      rw [ih (fun h => hnm (List.mem_cons_of_mem _ h))]
  have hfilt : (List.finRange m).filter p =
      ((List.finRange m).take u.val).filter p ++ u :: ((List.finRange m).drop (u.val + 1)).filter p := by
    have := congrArg (List.filter p) hsplit
    simpa [List.filter_append, List.filter_cons, hu] using this
  rw [hfilt]
  exact haux _ _ hnotmem

private theorem twTestBit_add_two_pow_of_lt {x k j : Nat} (hx : x < 2 ^ k) :
    (x + 2 ^ k).testBit j = if j = k then true else x.testBit j := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  by_cases hjk : j = k
  · subst hjk
    have hdiv : (x + 2 ^ j) / 2 ^ j = 1 := by
      rw [Nat.add_div_right _ (Nat.two_pow_pos j), Nat.div_eq_of_lt hx]
    simp [hdiv]
  · simp only [hjk, ↓reduceIte]
    by_cases hlt : j < k
    · have hpow : 2 ^ k = 2 ^ (k - j) * 2 ^ j := by rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hlt)]
      have hdiv : (x + 2 ^ k) / 2 ^ j = x / 2 ^ j + 2 ^ (k - j) := by
        rw [hpow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos j)]
      have heven : 2 ^ (k - j) % 2 = 0 := by
        obtain ⟨d, hd⟩ : ∃ d, k - j = d + 1 := ⟨k - j - 1, by omega⟩
        rw [hd, Nat.pow_succ]; omega
      rw [hdiv]; change ((1 &&& (x / 2 ^ j + 2 ^ (k - j))) != 0) = ((1 &&& (x / 2 ^ j)) != 0)
      rw [Nat.and_comm 1, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_one_is_mod, Nat.add_mod, heven, Nat.add_zero, Nat.mod_mod]
    · have hgt : k < j := by omega
      have hlt1 : x < 2 ^ j := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega))
      have hlt2 : x + 2 ^ k < 2 ^ j := by
        have h1 : 2 ^ (k + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hgt
        rw [Nat.pow_succ] at h1; omega
      rw [Nat.div_eq_of_lt hlt1, Nat.div_eq_of_lt hlt2]

private theorem twProjScan_props {m : Nat} (pS pW : Fin m → Bool)
    (hsub : ∀ u, pS u = true → pW u = true) (a k : Nat) (hk : k ≤ m) :
    let (iW, iS, acc) := twProjScan pS pW a k
    iW = (((List.finRange m).take k).filter pW).length ∧
    iS = (((List.finRange m).take k).filter pS).length ∧
    acc < 2 ^ iS ∧
    ∀ j, acc.testBit j =
      match (((List.finRange m).take k).filter pS)[j]? with
      | some w => a.testBit (idxOf ((List.finRange m).filter pW) w)
      | none => false := by
  induction k with
  | zero => simp [twProjScan]
  | succ k ih =>
    obtain ⟨h1, h2, hlt, htb⟩ := ih (by omega)
    rcases hps : twProjScan pS pW a k with ⟨iW, iS, acc⟩
    rw [hps] at h1 h2 hlt htb; simp only at h1 h2 hlt htb
    have hkm : k < m := by omega
    let u : Fin m := ⟨k, hkm⟩
    have htake : (List.finRange m).take (k + 1) = (List.finRange m).take k ++ [u] := twFinRange_take_succ hkm
    have hpW_len : (((List.finRange m).take (k + 1)).filter pW).length =
        (((List.finRange m).take k).filter pW).length + if pW u then 1 else 0 := by
      rw [htake, List.filter_append]; cases h : pW u <;> simp [h]
    have hpS_len : (((List.finRange m).take (k + 1)).filter pS).length =
        (((List.finRange m).take k).filter pS).length + if pS u then 1 else 0 := by
      rw [htake, List.filter_append]; cases h : pS u <;> simp [h]
    unfold twProjScan; rw [hps]; simp only [hkm, ↓reduceDIte]
    cases hW : pW u
    · have hS : pS u = false := by
        cases hs : pS u
        · rfl
        · exact False.elim (by have := hsub u hs; rw [hW] at this; exact Bool.noConfusion this)
      simp only [hW, hS, Bool.false_eq_true, ↓reduceIte] at hpW_len hpS_len ⊢
      refine ⟨by omega, by omega, hlt, fun j => ?_⟩
      rw [htb j, htake, List.filter_append]; simp [hS]
    · simp only [hW, ↓reduceIte] at hpW_len ⊢
      cases hS : pS u
      · simp only [hS, Bool.false_eq_true, ↓reduceIte] at hpS_len ⊢
        refine ⟨by omega, by omega, hlt, fun j => ?_⟩
        rw [htb j, htake, List.filter_append]; simp [hS]
      · simp only [hS, ↓reduceIte] at hpS_len ⊢
        have hpow_succ : 2 ^ (iS + 1) = 2 ^ iS + 2 ^ iS := by rw [Nat.pow_succ]; omega
        have hidxU : idxOf ((List.finRange m).filter pW) u = iW := by
          rw [twIdxOf_filter_finRange pW u hW]; exact h1.symm
        refine ⟨by omega, by omega, by split <;> omega, fun j => ?_⟩
        rw [htake, List.filter_append]; simp only [List.filter_cons, hS, ↓reduceIte, List.filter_nil]
        by_cases hj : j < (((List.finRange m).take k).filter pS).length
        · rw [List.getElem?_append_left hj]
          split
          · rw [twTestBit_add_two_pow_of_lt hlt, ite_eq_right (by omega), htb j]
          · exact htb j
        · by_cases hjeq : j = (((List.finRange m).take k).filter pS).length
          · rw [hjeq, List.getElem?_append_right (Nat.le_refl _)]
            simp only [Nat.sub_self, List.getElem?_cons_zero, hidxU]
            cases ha : a.testBit iW
            · simp only [Bool.false_eq_true, ↓reduceIte]
              rw [Nat.testBit_lt_two_pow (by rw [← h2]; exact hlt)]
            · simp only [↓reduceIte]
              rw [twTestBit_add_two_pow_of_lt hlt, ite_eq_left h2.symm]
          · rw [List.getElem?_append_right (by omega)]
            have hnone : ([u] : List (Fin m))[j - (((List.finRange m).take k).filter pS).length]? = none :=
              List.getElem?_eq_none (by simp; omega)
            rw [hnone]
            split
            · rw [twTestBit_add_two_pow_of_lt hlt, ite_eq_right (by omega),
                  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))]
            · simp only [Nat.add_zero]
              rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))]

private theorem twProjScan_eq_projBits {m : Nat} (pS pW : Fin m → Bool)
    (hsub : ∀ u, pS u = true → pW u = true) (a : Nat) :
    (twProjScan pS pW a m).2.2 =
      projBits ((List.finRange m).filter pS) ((List.finRange m).filter pW) a := by
  let S := (List.finRange m).filter pS
  let W := (List.finRange m).filter pW
  have h := (twProjScan_props pS pW hsub a m (Nat.le_refl m)).2.2.2
  have htm : (List.finRange m).take m = List.finRange m := by rw [List.take_of_length_le]; simp
  apply Nat.eq_of_testBit_eq; intro j
  rw [h j, htm]
  change (match S[j]? with | some w => a.testBit (idxOf W w) | none => false) = (projBits S W a).testBit j
  rw [CutwidthCore.testBit_projBits]
  by_cases hj : j < S.length
  · rw [List.getElem?_eq_getElem hj]; simp [hj]
  · rw [List.getElem?_eq_none (by omega)]; simp [hj]

def twProjBits (rS rVal rOut : Rg) : ArrStmt NR :=
  .seq (.base (setE twJC (.reg rM)))
    (.seq (.whileDec twJC
      (.seq
        (twTestBitEx 0
          (.add (.mul (.add (.mul (.reg twT) (.reg rM)) (.reg twJ)) (.add (.reg cwL) (.const 1))) (.reg cwL))
          (.seq
            (twTestBitEx 0
              (.add (.mul (.add (.mul (.add (.reg rS) (.const 1)) (.reg rM)) (.reg twJ)) (.add (.reg cwL) (.const 1))) (.reg rS))
              (.seq (.base (cwExtractBit rVal twX1 cwQ1))
                (.seq (.base (ifE (.reg cwQ1) .skip
                  (.seq (cwPow2 rFL cwQ2) (.seq (move cwQ2 rOut) (clear cwQ1)))))
                  (.base (.inc rFL))))
              (.base .skip))
            (.base (.inc twX1)))
          (.base .skip))
        (.base (.inc twJ))))
      (.base (.seq (clear twJ) (.seq (clear twX1) (clear rFL)))))

private theorem twProjBits_spec {n : Nat} (c : QuantumCircuit n) (B : Nat) (rS rVal rOut : Rg)
    (hS : rS ∉ scratch) (hV : rVal ∉ scratch) (hO : rOut ∉ scratch)
    (hSNe : rS ≠ twJ ∧ rS ≠ twJC ∧ rS ≠ twX1 ∧ rS ≠ rFL ∧
            rS ≠ cwQ1 ∧ rS ≠ cwQ2 ∧ rS ≠ cwQ3 ∧ rS ≠ cwQ4 ∧ rS ≠ cwQ5 ∧ rS ≠ rOut)
    (hVNe : rVal ≠ twJ ∧ rVal ≠ twJC ∧ rVal ≠ twX1 ∧ rVal ≠ rFL ∧
            rVal ≠ cwQ1 ∧ rVal ≠ cwQ2 ∧ rVal ≠ cwQ3 ∧ rVal ≠ cwQ4 ∧ rVal ≠ cwQ5 ∧ rVal ≠ rOut)
    (hONe : rOut ≠ twJ ∧ rOut ≠ twJC ∧ rOut ≠ twX1 ∧ rOut ≠ rFL ∧
            rOut ≠ cwQ1 ∧ rOut ≠ cwQ2 ∧ rOut ≠ cwQ3 ∧ rOut ≠ cwQ4 ∧ rOut ≠ cwQ5 ∧
            rOut ≠ twT ∧ rOut ≠ rM ∧ rOut ≠ cwL)
    (σ : Regs NR) (p : Nat) (A : Arrs) (hc : Clean σ)
    (hOwn : OwnerArr c (Ltw c) A)
    (hM : σ rM = Mtw c) (hL : σ cwL = Ltw c)
    (hZ : σ twJ = 0 ∧ σ twJC = 0 ∧ σ twX1 = 0 ∧ σ rFL = 0 ∧ σ rOut = 0 ∧
          σ cwQ1 = 0 ∧ σ cwQ2 = 0 ∧ σ cwQ3 = 0 ∧ σ cwQ4 = 0 ∧ σ cwQ5 = 0)
    (ht : σ twT < Ltw c) (hs : σ rS < Ltw c)
    (hSub : ∀ u : Fin (n + c.ancillas), u ∈ outBagAt c (σ rS) → u ∈ workBagAt c (σ twT))
    (hValB : σ rVal ≤ B)
    (hB : 20 * (Dtw c + n + c.ancillas + (Ltw c + 1) * Mtw c * (Ltw c + 1) + 20) ≤ B) :
    ArrRuns (encodeQuantumCircuit c) (twProjBits rS rVal rOut) σ p A
      (setR σ rOut (projBits (outBagAt c (σ rS)) (workBagAt c (σ twT)) (σ rVal))) p A (cb B 10000 4) [] := by
  set w := encodeQuantumCircuit c
  set t := σ twT
  set s := σ rS
  set a := σ rVal
  have hMpos : 1 ≤ Mtw c := by have := c.output.isLt; unfold Mtw; omega
  have hDpos : 1 ≤ Dtw c := Nat.one_le_pow _ _ (by decide)
  have hKtw_ge_S : (outBagAt c s).length ≤ Ktw c := outBagAt_le_treewidth c hs
  let pW : Fin (n + c.ancillas) → Bool := fun u => decide (u ∈ workBagAt c t)
  let pS : Fin (n + c.ancillas) → Bool := fun u => decide (u ∈ outBagAt c s)
  have hpSub : ∀ u, pS u = true → pW u = true := fun u hu => by
    simp only [pS, pW, decide_eq_true_eq] at hu ⊢; exact hSub u hu
  have hW_eq : (List.finRange (n + c.ancillas)).filter pW = workBagAt c t := by
    have hget : c.gates[t]? = some c.gates[t] := List.getElem?_eq_getElem ht
    have hfun : pW = stepWorkPred (ownerAt c t) c.gates[t] := by
      funext u; simp [pW, workBagAt, hget, stepWorkBag, List.mem_finRange]
    rw [hfun]; simp [workBagAt, hget, stepWorkBag]
  have hS_eq : (List.finRange (n + c.ancillas)).filter pS = outBagAt c s := by
    have hget : c.gates[s]? = some c.gates[s] := List.getElem?_eq_getElem hs
    have hfun : pS = stepOutPred c s (ownerAt c s) c.gates[s] := by
      funext u; simp [pS, outBagAt, hget, stepOutBag, List.mem_finRange]
    rw [hfun]; simp [outBagAt, hget, stepOutBag]
  have hOutBit : ∀ u : Fin (n + c.ancillas), A 0 (twOwnerIdx c (s + 1) u.val s) = pS u := by
    intro u
    have h1 := hOwn.1 (s + 1) (by omega) u s hs
    rw [h1]; simp only [pS]
    have hiff : ownerAt c (s + 1) u = some s ↔ u ∈ outBagAt c s := by
      have hget : c.gates[s]? = some c.gates[s] := List.getElem?_eq_getElem hs
      simp only [ownerAt, hget, stepOwner, outBagAt, stepOutBag, List.mem_filter, List.mem_finRange, true_and]
      cases hso : stepOutPred c s (ownerAt c s) c.gates[s] u
      · simp only [Bool.false_eq_true, iff_false]
        cases hsw : stepWorkPred (ownerAt c s) c.gates[s] u
        · simp only [Bool.false_eq_true, ↓reduceIte]
          intro heq; have := ownerAt_lt c s u s heq; omega
        · unfold stepOutPred at hso; rw [hsw] at hso; simp at hso; simp [hso]
      · unfold stepOutPred at hso; simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hso
        simp only [hso.1, ↓reduceIte]
        rcases hso.2 with h | h <;> simp [h]
    congr 1; exact propext hiff
  have hIdxLe : ∀ t' ≤ Ltw c, ∀ j < Mtw c, ∀ s' ≤ Ltw c, twOwnerIdx c t' j s' ≤ (Ltw c + 1) * Mtw c * (Ltw c + 1) := by
    intro t' ht' j hj s' hs'
    unfold twOwnerIdx
    have ha : t' * Mtw c + j + 1 ≤ (Ltw c + 1) * Mtw c := by
      have h1 := Nat.mul_le_mul_right (Mtw c) ht'
      have h2 : (Ltw c + 1) * Mtw c = Ltw c * Mtw c + Mtw c := by rw [Nat.add_mul, Nat.one_mul]
      omega
    have hc' : (t' * Mtw c + j + 1) * (Ltw c + 1) = (t' * Mtw c + j) * (Ltw c + 1) + (Ltw c + 1) := by rw [Nat.add_mul, Nat.one_mul]
    have hd : (t' * Mtw c + j + 1) * (Ltw c + 1) ≤ (Ltw c + 1) * Mtw c * (Ltw c + 1) := Nat.mul_le_mul_right _ ha
    omega
  have hSet := ArrRuns.of_base A (setE_spec (w := w) B twJC (by decide) (.reg rM) (by decide)
    σ p hc (by simp [Ex.AllLe, hM]; change Mtw c ≤ B; unfold Mtw; omega) (by rw [hZ.2.1]; exact Nat.zero_le _))
  have hLoop : ∀ rem start, start + rem = Mtw c →
      ArrRuns w (.whileDec twJC
        (.seq
          (twTestBitEx 0
            (.add (.mul (.add (.mul (.reg twT) (.reg rM)) (.reg twJ)) (.add (.reg cwL) (.const 1))) (.reg cwL))
            (.seq
              (twTestBitEx 0
                (.add (.mul (.add (.mul (.add (.reg rS) (.const 1)) (.reg rM)) (.reg twJ)) (.add (.reg cwL) (.const 1))) (.reg rS))
                (.seq (.base (cwExtractBit rVal twX1 cwQ1))
                  (.seq (.base (ifE (.reg cwQ1) .skip
                    (.seq (cwPow2 rFL cwQ2) (.seq (move cwQ2 rOut) (clear cwQ1)))))
                    (.base (.inc rFL))))
                (.base .skip))
              (.base (.inc twX1)))
            (.base .skip))
          (.base (.inc twJ))))
        (setR (setR (setR (setR (setR σ twJ start) twJC rem) twX1 (twProjScan pS pW a start).1)
          rFL (twProjScan pS pW a start).2.1) rOut (twProjScan pS pW a start).2.2) p A
        (setR (setR (setR (setR (setR σ twJ (start + rem)) twJC 0) twX1 (twProjScan pS pW a (start + rem)).1)
          rFL (twProjScan pS pW a (start + rem)).2.1) rOut (twProjScan pS pW a (start + rem)).2.2) p A
        (rem * (cb B 8000 3 + 5) + 2) [] := by
    intro rem
    induction rem with
    | zero =>
      intro start _
      simp only [Nat.add_zero, Nat.zero_mul, Nat.zero_add]
      exact ⟨2, Nat.le_refl _, .whileDecZ (by
        simp [setR_other _ _ hONe.2.1.symm, setR_other _ _ (by decide : twJC ≠ rFL),
          setR_other _ _ (by decide : twJC ≠ twX1), setR_same])⟩
    | succ rem ih =>
      intro start hsum
      have hstM : start < n + c.ancillas := by unfold Mtw at hsum; omega
      let u : Fin (n + c.ancillas) := ⟨start, hstM⟩
      let st0 := twProjScan pS pW a start
      let st1 := twProjScan pS pW a (start + 1)
      have hprops := twProjScan_props pS pW hpSub a start (by omega)
      have hiW_le : st0.1 ≤ Mtw c := by
        have := hprops.1; dsimp only [st0] at *; rw [this]
        exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_take, List.length_finRange]; unfold Mtw; omega)
      have hiS_le : st0.2.1 ≤ Ktw c := by
        have := hprops.2.1; dsimp only [st0] at *; rw [this]
        have h1 : (((List.finRange (n + c.ancillas)).take start).filter pS).length ≤ ((List.finRange (n + c.ancillas)).filter pS).length := by
          have hsp := congrArg (fun l => (l.filter pS).length) (List.take_append_drop start (List.finRange (n + c.ancillas)))
          rw [List.filter_append, List.length_append] at hsp
          omega
        rw [hS_eq] at h1; exact Nat.le_trans h1 hKtw_ge_S
      have hpowS_le : 2 ^ st0.2.1 ≤ Dtw c := Nat.pow_le_pow_right (by decide) hiS_le
      let ρ := setR (setR (setR (setR (setR σ twJ start) twJC rem) twX1 st0.1) rFL st0.2.1) rOut st0.2.2
      have hcρ : Clean ρ := ((((hc.setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ hO _
      have hρT : ρ twT = t := by simp [ρ, setR_other _ _ hONe.2.2.2.2.2.2.2.2.2.1.symm, setR_other _ _ (by decide : twT ≠ rFL), setR_other _ _ (by decide : twT ≠ twX1), setR_other _ _ (by decide : twT ≠ twJC), setR_other _ _ (by decide : twT ≠ twJ), t]
      have hρM : ρ rM = Mtw c := by simp [ρ, setR_other _ _ hONe.2.2.2.2.2.2.2.2.2.2.1.symm, setR_other _ _ (by decide : rM ≠ rFL), setR_other _ _ (by decide : rM ≠ twX1), setR_other _ _ (by decide : rM ≠ twJC), setR_other _ _ (by decide : rM ≠ twJ), hM]
      have hρL : ρ cwL = Ltw c := by simp [ρ, setR_other _ _ hONe.2.2.2.2.2.2.2.2.2.2.2.symm, setR_other _ _ (by decide : cwL ≠ rFL), setR_other _ _ (by decide : cwL ≠ twX1), setR_other _ _ (by decide : cwL ≠ twJC), setR_other _ _ (by decide : cwL ≠ twJ), hL]
      have hρS : ρ rS = s := by simp [ρ, setR_other _ _ hSNe.2.2.2.2.2.2.2.2.2, setR_other _ _ hSNe.2.2.2.1, setR_other _ _ hSNe.2.2.1, setR_other _ _ hSNe.2.1, setR_other _ _ hSNe.1, s]
      have hρV : ρ rVal = a := by simp [ρ, setR_other _ _ hVNe.2.2.2.2.2.2.2.2.2, setR_other _ _ hVNe.2.2.2.1, setR_other _ _ hVNe.2.2.1, setR_other _ _ hVNe.2.1, setR_other _ _ hVNe.1, a]
      have hρJ : ρ twJ = start := by simp [ρ, setR_other _ _ hONe.1.symm, setR_other _ _ (by decide : twJ ≠ rFL), setR_other _ _ (by decide : twJ ≠ twX1), setR_other _ _ (by decide : twJ ≠ twJC), setR_same]
      have hρX1 : ρ twX1 = st0.1 := by simp [ρ, setR_other _ _ hONe.2.2.1.symm, setR_other _ _ (by decide : twX1 ≠ rFL), setR_same]
      have hρFL : ρ rFL = st0.2.1 := by simp [ρ, setR_other _ _ hONe.2.2.2.1.symm, setR_same]
      have hρOut : ρ rOut = st0.2.2 := setR_same _ _ _
      have hρQ : ρ cwQ1 = 0 ∧ ρ cwQ2 = 0 ∧ ρ cwQ3 = 0 ∧ ρ cwQ4 = 0 ∧ ρ cwQ5 = 0 := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · simp [ρ, setR_other _ _ hONe.2.2.2.2.1.symm, setR_other _ _ (by decide : cwQ1 ≠ rFL), setR_other _ _ (by decide : cwQ1 ≠ twX1), setR_other _ _ (by decide : cwQ1 ≠ twJC), setR_other _ _ (by decide : cwQ1 ≠ twJ), hZ]
        · simp [ρ, setR_other _ _ hONe.2.2.2.2.2.1.symm, setR_other _ _ (by decide : cwQ2 ≠ rFL), setR_other _ _ (by decide : cwQ2 ≠ twX1), setR_other _ _ (by decide : cwQ2 ≠ twJC), setR_other _ _ (by decide : cwQ2 ≠ twJ), hZ]
        · simp [ρ, setR_other _ _ hONe.2.2.2.2.2.2.1.symm, setR_other _ _ (by decide : cwQ3 ≠ rFL), setR_other _ _ (by decide : cwQ3 ≠ twX1), setR_other _ _ (by decide : cwQ3 ≠ twJC), setR_other _ _ (by decide : cwQ3 ≠ twJ), hZ]
        · simp [ρ, setR_other _ _ hONe.2.2.2.2.2.2.2.1.symm, setR_other _ _ (by decide : cwQ4 ≠ rFL), setR_other _ _ (by decide : cwQ4 ≠ twX1), setR_other _ _ (by decide : cwQ4 ≠ twJC), setR_other _ _ (by decide : cwQ4 ≠ twJ), hZ]
        · simp [ρ, setR_other _ _ hONe.2.2.2.2.2.2.2.2.1.symm, setR_other _ _ (by decide : cwQ5 ≠ rFL), setR_other _ _ (by decide : cwQ5 ≠ twX1), setR_other _ _ (by decide : cwQ5 ≠ twJC), setR_other _ _ (by decide : cwQ5 ≠ twJ), hZ]
      let ρ' := setR (setR (setR (setR (setR σ twJ start) twJC rem) twX1 st1.1) rFL st1.2.1) rOut st1.2.2
      have hAllLeW : (Ex.add (.mul (.add (.mul (.reg twT) (.reg rM)) (.reg twJ)) (.add (.reg cwL) (.const 1))) (.reg cwL)).AllLe ρ B := by
        have h1 := hIdxLe t (by omega) start hstM (Ltw c) (Nat.le_refl _)
        have h2 : t * Mtw c + start ≤ (Ltw c + 1) * Mtw c := by
          have ha := Nat.mul_le_mul_right (Mtw c) (show t ≤ Ltw c by omega)
          have hb : (Ltw c + 1) * Mtw c = Ltw c * Mtw c + Mtw c := by rw [Nat.add_mul, Nat.one_mul]
          omega
        have h3 : t * Mtw c ≤ (Ltw c + 1) * Mtw c := Nat.mul_le_mul_right _ (by omega)
        have h4 : (Ltw c + 1) * Mtw c ≤ (Ltw c + 1) * Mtw c * (Ltw c + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
        have hLle : Ltw c ≤ (Ltw c + 1) * Mtw c * (Ltw c + 1) := by
          have : Ltw c + 1 ≤ (Ltw c + 1) * Mtw c := Nat.le_mul_of_pos_right _ hMpos; omega
        have hMle : Mtw c ≤ B := by unfold Mtw; omega
        have hMul : (t * Mtw c + start) * Ltw c ≤ (Ltw c + 1) * Mtw c * (Ltw c + 1) :=
          Nat.le_trans (Nat.mul_le_mul_right _ h2) (Nat.mul_le_mul_left _ (Nat.le_succ _))
        simp only [Ex.AllLe, Ex.eval, hρT, hρM, hρL, hρJ]; unfold twOwnerIdx at h1
        have hEx : (t * Mtw c + start) * (Ltw c + 1) = (t * Mtw c + start) * Ltw c + (t * Mtw c + start) := by rw [Nat.mul_add, Nat.mul_one]
        omega
      have hAllLeS : (Ex.add (.mul (.add (.mul (.add (.reg rS) (.const 1)) (.reg rM)) (.reg twJ)) (.add (.reg cwL) (.const 1))) (.reg rS)).AllLe ρ B := by
        have h1 := hIdxLe (s + 1) (by omega) start hstM s (by omega)
        have h2 : (s + 1) * Mtw c + start ≤ (Ltw c + 1) * Mtw c := by
          have ha := Nat.mul_le_mul_right (Mtw c) (show s + 1 ≤ Ltw c by omega)
          have hb : (Ltw c + 1) * Mtw c = Ltw c * Mtw c + Mtw c := by rw [Nat.add_mul, Nat.one_mul]
          omega
        have h3 : (s + 1) * Mtw c ≤ (Ltw c + 1) * Mtw c := Nat.mul_le_mul_right _ (by omega)
        have h4 : (Ltw c + 1) * Mtw c ≤ (Ltw c + 1) * Mtw c * (Ltw c + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
        have hLle : Ltw c ≤ (Ltw c + 1) * Mtw c * (Ltw c + 1) := by
          have : Ltw c + 1 ≤ (Ltw c + 1) * Mtw c := Nat.le_mul_of_pos_right _ hMpos; omega
        have hMle : Mtw c ≤ B := by unfold Mtw; omega
        have hMul : ((s + 1) * Mtw c + start) * Ltw c ≤ (Ltw c + 1) * Mtw c * (Ltw c + 1) :=
          Nat.le_trans (Nat.mul_le_mul_right _ h2) (Nat.mul_le_mul_left _ (Nat.le_succ _))
        simp only [Ex.AllLe, Ex.eval, hρS, hρM, hρL, hρJ]; unfold twOwnerIdx at h1
        have hEx : ((s + 1) * Mtw c + start) * (Ltw c + 1) = ((s + 1) * Mtw c + start) * Ltw c + ((s + 1) * Mtw c + start) := by rw [Nat.mul_add, Nat.mul_one]
        omega
      have hEvW : (Ex.add (.mul (.add (.mul (.reg twT) (.reg rM)) (.reg twJ)) (.add (.reg cwL) (.const 1))) (.reg cwL)).eval ρ =
          twOwnerIdx c t start (Ltw c) := by simp [Ex.eval, twOwnerIdx, hρT, hρM, hρL, hρJ]
      have hEvS : (Ex.add (.mul (.add (.mul (.add (.reg rS) (.const 1)) (.reg rM)) (.reg twJ)) (.add (.reg cwL) (.const 1))) (.reg rS)).eval ρ =
          twOwnerIdx c (s + 1) start s := by simp [Ex.eval, twOwnerIdx, hρS, hρM, hρL, hρJ]
      have hTestW := twTestBitEx_spec (w := w) B (cb B 6500 3) 0
        (.add (.mul (.add (.mul (.reg twT) (.reg rM)) (.reg twJ)) (.add (.reg cwL) (.const 1))) (.reg cwL))
        (by decide) _ (.base .skip) ρ ρ' p p A A [] hcρ hρQ.1 hAllLeW (by decide)
        (fun hWT => by
          rw [hEvW, hOwn.2.1 t ht u] at hWT
          have hpWu : pW u = true := by simp [pW, hWT]
          let ρMid := setR (setR (setR (setR (setR σ twJ start) twJC rem) twX1 st0.1) rFL st1.2.1) rOut st1.2.2
          have hGoodS : Good (.add (.mul (.add (.mul (.add (.reg rS) (.const 1)) (.reg rM)) (.reg twJ)) (.add (.reg cwL) (.const 1))) (.reg rS)) :=
            ⟨fun r hr => by
              simp only [Ex.regs, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hr
              rcases hr with (((rfl | rfl) | rfl) | rfl) | rfl
              · exact hS
              · decide
              · decide
              · decide
              · exact hS, by simp [Ex.need]⟩
          have hTestS := twTestBitEx_spec (w := w) B (cb B 5000 3) 0
            (.add (.mul (.add (.mul (.add (.reg rS) (.const 1)) (.reg rM)) (.reg twJ)) (.add (.reg cwL) (.const 1))) (.reg rS))
            hGoodS _ (.base .skip) ρ ρMid p p A A [] hcρ hρQ.1 hAllLeS
            (by simp [Ex.cc, Ex.dd])
            (fun hST => by
              rw [hEvS, hOutBit u] at hST
              have hst1Eq : st1 = (st0.1 + 1, st0.2.1 + 1, st0.2.2 + if a.testBit st0.1 then 2 ^ st0.2.1 else 0) := by
                simp only [st1, twProjScan, hstM, ↓reduceDIte, u] at *; rw [hpWu, hST]; rfl
              have hExt := ArrRuns.of_base A (cwExtractBit_spec (w := w) B rVal twX1 cwQ1 hV (by decide) (by decide)
                (by decide) (by decide) (by decide) ρ p hcρ hρQ.1 hρQ.2.1 hρQ.2.2.1 hρQ.2.2.2.1 hρQ.2.2.2.2
                (by rw [hρV]; exact hValB) (by rw [hρX1]; unfold Mtw at hiW_le; omega))
              let bit := if a.testBit st0.1 then 1 else 0
              let ρ1 := setR ρ cwQ1 bit
              have hc1 : Clean ρ1 := hcρ.setR _ (by decide) _
              rw [show setR ρ cwQ1 (if (ρ rVal).testBit (ρ twX1) then 1 else 0) = ρ1 by simp [ρ1, hρV, hρX1, bit]] at hExt
              let ρ2 := setR ρ rOut (st0.2.2 + if a.testBit st0.1 then 2 ^ st0.2.1 else 0)
              have hIfBit := ArrRuns.of_base A (ifE_spec (w := w) B (.reg cwQ1) .skip
                (.seq (cwPow2 rFL cwQ2) (.seq (move cwQ2 rOut) (clear cwQ1)))
                ρ1 ρ2 p p (cb B 2000 3) []
                (hc1 rCF (by decide)) hc1.tz (by decide) (by decide)
                (by simp only [Ex.AllLe, ρ1, setR_same, bit]; split <;> omega)
                (fun hZ0 => by
                  simp [Ex.eval, ρ1, setR_same, bit] at hZ0
                  have haF : a.testBit st0.1 = false := by cases h : a.testBit st0.1 <;> simp [h] at hZ0 ⊢
                  have hEq : ρ1 = ρ2 := by
                    funext r
                    by_cases h1 : r = cwQ1; · subst h1; simp [ρ1, ρ2, setR_other _ _ hONe.2.2.2.2.1.symm, setR_same, bit, haF, hρQ.1]
                    by_cases h2 : r = rOut; · subst h2; simp [ρ1, ρ2, setR_other _ _ h1, setR_same, haF, hρOut]
                    simp [ρ1, ρ2, setR_other _ _ h1, setR_other _ _ h2]
                  rw [hEq]; exact (Runs.skip ρ2 p).mono (Nat.zero_le _))
                (fun hNZ => by
                  simp [Ex.eval, ρ1, setR_same, bit] at hNZ
                  have haT : a.testBit st0.1 = true := by cases h : a.testBit st0.1 <;> simp [h] at hNZ ⊢
                  have hPow := cwPow2_spec (w := w) B rFL cwQ2 (by decide) (by decide) (by decide) (by decide) (by decide) ρ1 p hc1
                    (by simp [ρ1, setR_other _ _ (by decide : cwQ2 ≠ cwQ1), hρQ])
                    (by simp [ρ1, setR_other _ _ (by decide : cwQ4 ≠ cwQ1), hρQ])
                    (by simp [ρ1, setR_other _ _ (by decide : cwQ5 ≠ cwQ1), hρQ])
                    (by simp [ρ1, setR_other _ _ (by decide : rFL ≠ cwQ1), hρFL]; have := Nat.lt_two_pow_self (n := st0.2.1); omega)
                    (by simp [ρ1, setR_other _ _ (by decide : rFL ≠ cwQ1), hρFL]; omega)
                  let ρ1a := setR ρ1 cwQ2 (2 ^ st0.2.1)
                  rw [show setR ρ1 cwQ2 (2 ^ ρ1 rFL) = ρ1a by simp [ρ1a, ρ1, setR_other _ _ (by decide : rFL ≠ cwQ1), hρFL]] at hPow
                  have hMv := move_spec (w := w) cwQ2 rOut hONe.2.2.2.2.2.1.symm ρ1a p
                  let ρ1b := setR (setR ρ1a cwQ2 0) rOut (st0.2.2 + 2 ^ st0.2.1)
                  rw [show setR (setR ρ1a cwQ2 0) rOut (ρ1a rOut + ρ1a cwQ2) = ρ1b by
                    simp [ρ1b, ρ1a, ρ1, setR_other _ _ hONe.2.2.2.2.2.1, setR_other _ _ hONe.2.2.2.2.1, setR_same, hρOut]] at hMv
                  have hClrQ := clear_spec (w := w) cwQ1 ρ1b p
                  have hEq : setR ρ1b cwQ1 0 = ρ2 := by
                    funext r
                    by_cases h1 : r = cwQ1; · subst h1; simp [ρ2, setR_other _ _ hONe.2.2.2.2.1.symm, setR_same, hρQ.1]
                    by_cases h2 : r = rOut; · subst h2; simp [ρ1b, ρ2, setR_other _ _ h1, setR_same, haT]
                    by_cases h3 : r = cwQ2; · subst h3; simp [ρ1b, ρ2, setR_other _ _ h1, setR_other _ _ h2, setR_same, hρQ.2.1]
                    simp [ρ1b, ρ1a, ρ1, ρ2, setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3]
                  rw [hEq] at hClrQ
                  refine ((hPow.seq (hMv.seq hClrQ)).mono ?_).out (by simp)
                  have h1 : 8 * ρ1a cwQ2 + 2 ≤ cb B 100 3 := by
                    simp only [ρ1a, setR_same]
                    exact Nat.le_trans (cb_lin 8 2 (by omega)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
                  have h2 : 6 * ρ1b cwQ1 + 2 ≤ cb B 100 3 := by
                    have : ρ1b cwQ1 = bit := by simp [ρ1b, ρ1a, ρ1, setR_other _ _ hONe.2.2.2.2.1.symm, setR_other _ _ (by decide : cwQ1 ≠ cwQ2), setR_same]
                    rw [this]; exact Nat.le_trans (by dsimp only [bit]; split <;> omega) (le_cb B 100 3)
                  unfold cb at *; omega))
              have hIncFL := ArrRuns.of_base A (Runs.inc (w := w) rFL ρ2 p)
              have hIncFLEq : setR ρ2 rFL (ρ2 rFL + 1) = ρMid := by
                funext r
                by_cases h1 : r = rFL; · subst h1; simp [ρMid, ρ2, setR_other _ _ hONe.2.2.2.1.symm, setR_same, hρFL, hst1Eq]
                by_cases h2 : r = rOut; · subst h2; simp [ρMid, ρ2, setR_other _ _ h1, setR_same, hst1Eq]
                simp [ρMid, ρ2, ρ, setR_other _ _ h1, setR_other _ _ h2]
              rw [hIncFLEq] at hIncFL
              refine ArrRuns.out ((hExt.seq (hIfBit.seq hIncFL)).mono ?_) (by simp)
              have h1 : cb B 2000 2 ≤ cb B 2000 3 := cb_d (by decide)
              have h2 : cb B ((Ex.reg cwQ1).cc) ((Ex.reg cwQ1).dd) ≤ cb B 50 3 := Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
              have h3 : 6 * B + 6 + 1 ≤ cb B 100 3 := Nat.le_trans (cb_lin 6 7 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
              have h4 : 1 ≤ cb B 10 3 := Nat.le_trans (by decide) (le_cb B 10 3)
              unfold cb at *; omega)
            (fun hSF => by
              rw [hEvS, hOutBit u] at hSF
              have hst1Eq : st1 = (st0.1 + 1, st0.2.1, st0.2.2) := by
                simp only [st1, twProjScan, hstM, ↓reduceDIte, u] at *; rw [hpWu, hSF]; rfl
              have hEq : ρ = ρMid := by
                funext r
                by_cases h1 : r = rOut; · subst h1; simp [ρMid, ρ, setR_same, hst1Eq]
                by_cases h2 : r = rFL; · subst h2; simp [ρMid, ρ, setR_other _ _ h1, setR_same, hst1Eq]
                simp [ρMid, ρ, setR_other _ _ h1, setR_other _ _ h2]
              rw [hEq]; exact (ArrRuns.of_base A (Runs.skip ρMid p)).mono (Nat.zero_le _))
          have hIncX1 := ArrRuns.of_base A (Runs.inc (w := w) twX1 ρMid p)
          have hIncX1Eq : setR ρMid twX1 (ρMid twX1 + 1) = ρ' := by
            have hst1_1 : st1.1 = st0.1 + 1 := by
              simp only [st1, twProjScan, hstM, ↓reduceDIte]; rw [hpWu]; cases pS u <;> rfl
            funext r
            by_cases h1 : r = twX1; · subst h1; simp [ρ', ρMid, setR_other _ _ hONe.2.2.1.symm, setR_other _ _ (by decide : twX1 ≠ rFL), setR_same, hst1_1]
            by_cases h2 : r = rOut; · subst h2; simp [ρ', ρMid, setR_other _ _ h1, setR_same]
            by_cases h3 : r = rFL; · subst h3; simp [ρ', ρMid, setR_other _ _ h1, setR_other _ _ h2, setR_same]
            simp [ρ', ρMid, setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3]
          rw [hIncX1Eq] at hIncX1
          refine ArrRuns.out ((hTestS.seq hIncX1).mono ?_) (by simp)
          have h1 : cb B 1000 2 ≤ cb B 1000 3 := cb_d (by decide)
          have h2 : 1 ≤ cb B 10 3 := Nat.le_trans (by decide) (le_cb B 10 3)
          unfold cb at *; omega)
        (fun hWF => by
          rw [hEvW, hOwn.2.1 t ht u] at hWF
          have hpWu : pW u = false := by simp [pW, hWF]
          have hst1Eq : st1 = st0 := by simp only [st1, twProjScan, hstM, ↓reduceDIte]; rw [hpWu]; rfl
          have hEq : ρ = ρ' := by
            funext r
            by_cases h1 : r = rOut; · subst h1; simp [ρ', ρ, setR_same, hst1Eq]
            by_cases h2 : r = rFL; · subst h2; simp [ρ', ρ, setR_other _ _ h1, setR_same, hst1Eq]
            by_cases h3 : r = twX1; · subst h3; simp [ρ', ρ, setR_other _ _ h1, setR_other _ _ h2, setR_same, hst1Eq]
            simp [ρ', ρ, setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3]
          rw [hEq]; exact (ArrRuns.of_base A (Runs.skip ρ' p)).mono (Nat.zero_le _))
      have hIncJ := ArrRuns.of_base A (Runs.inc (w := w) twJ ρ' p)
      have hIncJEq : setR ρ' twJ (ρ' twJ + 1) =
          setR (setR (setR (setR (setR σ twJ (start + 1)) twJC rem) twX1 st1.1) rFL st1.2.1) rOut st1.2.2 := by
        funext r
        by_cases h1 : r = rOut; · subst h1; simp [ρ', setR_other _ _ hONe.1, setR_same]
        by_cases h2 : r = rFL; · subst h2; simp [ρ', setR_other _ _ h1, setR_other _ _ (by decide : rFL ≠ twJ), setR_same]
        by_cases h3 : r = twX1; · subst h3; simp [ρ', setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ (by decide : twX1 ≠ twJ), setR_same]
        by_cases h4 : r = twJC; · subst h4; simp [ρ', setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3, setR_other _ _ (by decide : twJC ≠ twJ), setR_same]
        by_cases h5 : r = twJ; · subst h5; simp [ρ', setR_other _ _ hONe.1.symm, setR_other _ _ (by decide : twJ ≠ rFL), setR_other _ _ (by decide : twJ ≠ twX1), setR_other _ _ (by decide : twJ ≠ twJC), setR_same]
        simp [ρ', setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3, setR_other _ _ h4, setR_other _ _ h5]
      rw [hIncJEq] at hIncJ
      have hBody := (hTestW.seq hIncJ).mono (b2 := cb B 8000 3) (by
        have h1 : cb B 1000 2 ≤ cb B 1000 3 := cb_d (by decide)
        have h2 : 1 ≤ cb B 10 3 := Nat.le_trans (by decide) (le_cb B 10 3)
        unfold cb at *; omega)
      have hDec : setR (setR (setR (setR (setR (setR σ twJ start) twJC (rem + 1)) twX1 st0.1) rFL st0.2.1) rOut st0.2.2) twJC rem = ρ := by
        funext r
        by_cases h1 : r = twJC; · subst h1; simp [ρ, setR_other _ _ hONe.2.1.symm, setR_other _ _ (by decide : twJC ≠ rFL), setR_other _ _ (by decide : twJC ≠ twX1), setR_same]
        by_cases h2 : r = rOut; · subst h2; simp [ρ, setR_other _ _ h1, setR_same]
        by_cases h3 : r = rFL; · subst h3; simp [ρ, setR_other _ _ h1, setR_other _ _ h2, setR_same]
        by_cases h4 : r = twX1; · subst h4; simp [ρ, setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3, setR_same]
        simp [ρ, setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3, setR_other _ _ h4]
      obtain ⟨c1, hc1', he1⟩ := hBody
      obtain ⟨c2, hc2', he2⟩ := ih (start + 1) (by omega)
      have hAddEq : start + 1 + rem = start + (rem + 1) := by omega
      rw [hAddEq] at he2
      refine ⟨2 + c1 + 1 + c2, ?_, ?_⟩
      · rw [Nat.succ_mul]; omega
      · have hPos : (setR (setR (setR (setR (setR σ twJ start) twJC (rem + 1)) twX1 st0.1) rFL st0.2.1) rOut st0.2.2) twJC = rem + 1 := by
          simp [setR_other _ _ hONe.2.1.symm, setR_other _ _ (by decide : twJC ≠ rFL), setR_other _ _ (by decide : twJC ≠ twX1), setR_same]
        have hEx := ArrExec.whileDecS hPos (by rw [hDec]; exact he1) he2
        simpa using hEx
  have hLRun := hLoop (Mtw c) 0 (Nat.zero_add _)
  have hInitEq : setR σ twJC (Ex.eval σ (.reg rM)) =
      setR (setR (setR (setR (setR σ twJ 0) twJC (Mtw c)) twX1 (twProjScan pS pW a 0).1) rFL (twProjScan pS pW a 0).2.1) rOut (twProjScan pS pW a 0).2.2 := by
    simp only [Ex.eval, hM, twProjScan]
    funext r
    by_cases h1 : r = rOut; · subst h1; simp [setR_other _ _ hONe.2.1, setR_same, hZ]
    by_cases h2 : r = rFL; · subst h2; simp [setR_other _ _ h1, setR_other _ _ (by decide : rFL ≠ twJC), setR_same, hZ]
    by_cases h3 : r = twX1; · subst h3; simp [setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ (by decide : twX1 ≠ twJC), setR_same, hZ]
    by_cases h4 : r = twJC; · subst h4; simp [setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3, setR_same]
    by_cases h5 : r = twJ; · subst h5; simp [setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3, setR_other _ _ h4, setR_same, hZ]
    simp [setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3, setR_other _ _ h4, setR_other _ _ h5]
  rw [← hInitEq] at hLRun
  let stEnd := twProjScan pS pW a (Mtw c)
  rw [Nat.zero_add] at hLRun
  let σEnd := setR (setR (setR (setR (setR σ twJ (Mtw c)) twJC 0) twX1 stEnd.1) rFL stEnd.2.1) rOut stEnd.2.2
  have hstEndEq : stEnd.2.2 = projBits (outBagAt c s) (workBagAt c t) a := by
    rw [← hS_eq, ← hW_eq]; exact twProjScan_eq_projBits pS pW hpSub a
  have hstProps := twProjScan_props pS pW hpSub a (Mtw c) (Nat.le_refl _)
  have hClrJ := clear_spec (w := w) twJ σEnd p
  let σE1 := setR σEnd twJ 0
  have hClrX := clear_spec (w := w) twX1 σE1 p
  let σE2 := setR σE1 twX1 0
  have hClrFL := clear_spec (w := w) rFL σE2 p
  have hEndEq : setR σE2 rFL 0 = setR σ rOut (projBits (outBagAt c s) (workBagAt c t) a) := by
    funext r
    by_cases h1 : r = rFL; · subst h1; simp [setR_other _ _ hONe.2.2.2.1.symm, setR_same, hZ]
    by_cases h2 : r = twX1; · subst h2; simp [σE2, setR_other _ _ h1, setR_other _ _ hONe.2.2.1.symm, setR_same, hZ]
    by_cases h3 : r = twJ; · subst h3; simp [σE2, σE1, setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ hONe.1.symm, setR_same, hZ]
    by_cases h4 : r = rOut; · subst h4; simp [σE2, σE1, σEnd, setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3, setR_same, hstEndEq]
    by_cases h5 : r = twJC; · subst h5; simp [σE2, σE1, σEnd, setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3, setR_other _ _ h4, setR_same, hZ]
    simp [σE2, σE1, σEnd, setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3, setR_other _ _ h4, setR_other _ _ h5]
  rw [hEndEq] at hClrFL
  have hClrs := ArrRuns.of_base A (hClrJ.seq (hClrX.seq hClrFL))
  refine ArrRuns.out ((hSet.seq (hLRun.seq hClrs)).mono ?_) (by simp)
  have hMleB : Mtw c ≤ B := by unfold Mtw; omega
  have h1 : cb B ((Ex.reg rM).cc + 20) (max (Ex.reg rM).dd 1) ≤ cb B 50 4 :=
    Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
  have h2 : Mtw c * (cb B 8000 3 + 5) + 2 ≤ cb B 9000 4 := by
    have ha : cb B 8000 3 + 5 ≤ cb B 8005 3 := by have := le_cb B 5 3; unfold cb at *; omega
    have hb : Mtw c * (cb B 8000 3 + 5) ≤ (B + 1) * cb B 8005 3 := Nat.mul_le_mul (by omega) ha
    have hc' : (B + 1) * cb B 8005 3 = cb B 8005 4 := by unfold cb; rw [Nat.mul_left_comm, Nat.mul_comm (B + 1), ← Nat.pow_succ]
    have hd : 2 ≤ cb B 10 4 := Nat.le_trans (by decide) (le_cb B 10 4)
    unfold cb at *; omega
  have h3 : (6 * σEnd twJ + 2) + ((6 * σE1 twX1 + 2) + (6 * σE2 rFL + 2)) ≤ cb B 200 4 := by
    have e1 : σEnd twJ = Mtw c := by simp [σEnd, setR_other _ _ hONe.1.symm, setR_other _ _ (by decide : twJ ≠ rFL), setR_other _ _ (by decide : twJ ≠ twX1), setR_other _ _ (by decide : twJ ≠ twJC), setR_same]
    have e2 : σE1 twX1 ≤ Mtw c := by
      have : σE1 twX1 = stEnd.1 := by simp [σE1, σEnd, setR_other _ _ (by decide : twX1 ≠ twJ), setR_other _ _ hONe.2.2.1.symm, setR_other _ _ (by decide : twX1 ≠ rFL), setR_same]
      rw [this]; dsimp only [stEnd]; rw [hstProps.1]
      exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_take, List.length_finRange]; unfold Mtw; omega)
    have e3 : σE2 rFL ≤ Mtw c := by
      have : σE2 rFL = stEnd.2.1 := by simp [σE2, σE1, σEnd, setR_other _ _ (by decide : rFL ≠ twX1), setR_other _ _ (by decide : rFL ≠ twJ), setR_other _ _ hONe.2.2.2.1.symm, setR_same]
      rw [this]; dsimp only [stEnd]; rw [hstProps.2.1]
      exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_take, List.length_finRange]; unfold Mtw; omega)
    have hMleB : Mtw c ≤ B := by unfold Mtw; omega
    have hMleB : Mtw c ≤ B := by unfold Mtw; omega
    have hsum : (6 * σEnd twJ + 2) + ((6 * σE1 twX1 + 2) + (6 * σE2 rFL + 2)) ≤ 18 * B + 6 := by omega
    exact Nat.le_trans hsum (Nat.le_trans (cb_lin 18 6 (Nat.le_refl B))
      (Nat.le_trans (cb_c (c' := 200) (by decide)) (cb_d (d' := 4) (by decide))))
  unfold cb at *; omega

/-! ### 3e'. Bit-Array Replacement Helper (`twReplaceBits`) -/

private def twRepScan {m : Nat} (pS pW : Fin m → Bool) (a b' : Nat) : Nat → Nat × Nat × Nat
  | 0 => (0, 0, 0)
  | k + 1 =>
    let st := twRepScan pS pW a b' k
    if h : k < m then
      if pW ⟨k, h⟩ then
        if pS ⟨k, h⟩ then
          (st.1 + 1, st.2.1 + 1, if b'.testBit st.2.1 then st.2.2 + 2 ^ st.1 else st.2.2)
        else
          (st.1 + 1, st.2.1, if a.testBit st.1 then st.2.2 + 2 ^ st.1 else st.2.2)
      else st
    else st

private theorem twRepScan_props {m : Nat} (pS pW : Fin m → Bool)
    (hpSub : ∀ u : Fin m, pS u = true → pW u = true) (a b' : Nat) :
    ∀ k ≤ m,
      let st := twRepScan pS pW a b' k
      st.1 = (((List.finRange m).take k).filter pW).length ∧
      st.2.1 = (((List.finRange m).take k).filter pS).length ∧
      st.2.2 < 2 ^ st.1 ∧
      (∀ j, st.2.2.testBit j =
        match (((List.finRange m).take k).filter pW)[j]? with
        | some w =>
          if pS w then b'.testBit (idxOf ((List.finRange m).filter pS) w)
          else a.testBit j
        | none => false) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨by simp [twRepScan], by simp [twRepScan], by simp [twRepScan], fun j => by simp [twRepScan]⟩
  | succ k ih =>
    intro hk
    have hkm : k < m := by omega
    have ⟨h1, h2, hlt, hbit⟩ := ih (by omega)
    let st := twRepScan pS pW a b' k
    let u : Fin m := ⟨k, hkm⟩
    have htake : (List.finRange m).take (k + 1) = (List.finRange m).take k ++ [u] := twFinRange_take_succ hkm
    have hWfilt : ((List.finRange m).take (k + 1)).filter pW =
        (((List.finRange m).take k).filter pW) ++ (if pW u then [u] else []) := by
      rw [htake, List.filter_append]; cases hpw : pW u <;> simp [hpw]
    have hSfilt : ((List.finRange m).take (k + 1)).filter pS =
        (((List.finRange m).take k).filter pS) ++ (if pS u then [u] else []) := by
      rw [htake, List.filter_append]; cases hps : pS u <;> simp [hps]
    cases hpw : pW u with
    | false =>
      have hps : pS u = false := by
        cases h : pS u
        · rfl
        · exfalso; have := hpSub u h; rw [hpw] at this; cases this
      have hstep : twRepScan pS pW a b' (k + 1) = st := by simp [twRepScan, hkm, u, hpw, st]
      rw [hstep, hWfilt, hSfilt, hpw, hps]
      simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
      exact ⟨h1, h2, hlt, hbit⟩
    | true =>
      cases hps : pS u with
      | false =>
        have hstep : twRepScan pS pW a b' (k + 1) =
            (st.1 + 1, st.2.1, if a.testBit st.1 then st.2.2 + 2 ^ st.1 else st.2.2) := by
          simp [twRepScan, hkm, u, hpw, hps, st]
        rw [hstep, hWfilt, hSfilt, hpw, hps]
        simp only [↓reduceIte, Bool.false_eq_true, List.append_nil, List.length_append, List.length_singleton]
        refine ⟨by dsimp only [st] at h1 ⊢; omega, h2, ?_, ?_⟩
        · dsimp only [st] at hlt ⊢
          cases a.testBit (twRepScan pS pW a b' k).1
          · exact Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega))
          · simp only [↓reduceIte]; rw [Nat.pow_succ]; omega
        · intro j
          have hlenW : (((List.finRange m).take k).filter pW).length = st.1 := h1.symm
          by_cases hj : j < st.1
          · have hget : ((((List.finRange m).take k).filter pW) ++ [u])[j]? =
                (((List.finRange m).take k).filter pW)[j]? := by
              rw [List.getElem?_append_left (by omega)]
            rw [hget]
            cases hb : a.testBit st.1
            · simp only [Bool.false_eq_true, ↓reduceIte]; exact hbit j
            · simp only [↓reduceIte]; rw [twTestBit_add_two_pow_of_lt hlt, ite_eq_right (by omega)]; exact hbit j
          · by_cases hjeq : j = st.1
            · subst hjeq
              have hget : ((((List.finRange m).take k).filter pW) ++ [u])[st.1]? = some u := by
                rw [List.getElem?_append_right (by omega), hlenW, Nat.sub_self]; rfl
              rw [hget]; simp only [hps, Bool.false_eq_true, ↓reduceIte]
              cases hb : a.testBit st.1
              · simp only [Bool.false_eq_true, ↓reduceIte]
                have := hbit st.1
                rw [List.getElem?_eq_none (by omega)] at this; exact this
              · simp only [↓reduceIte]
                rw [twTestBit_add_two_pow_of_lt hlt]; simp [st]
            · have hget : ((((List.finRange m).take k).filter pW) ++ [u])[j]? = none := by
                rw [List.getElem?_eq_none (by simp [hlenW]; omega)]
              rw [hget]
              cases hb : a.testBit st.1
              · simp only [Bool.false_eq_true, ↓reduceIte]
                have := hbit j; rw [List.getElem?_eq_none (by omega)] at this; exact this
              · simp only [↓reduceIte]
                rw [twTestBit_add_two_pow_of_lt hlt, ite_eq_right (by omega)]
                have := hbit j; rw [List.getElem?_eq_none (by omega)] at this; exact this
      | true =>
        have hstep : twRepScan pS pW a b' (k + 1) =
            (st.1 + 1, st.2.1 + 1, if b'.testBit st.2.1 then st.2.2 + 2 ^ st.1 else st.2.2) := by
          simp [twRepScan, hkm, u, hpw, hps, st]
        rw [hstep, hWfilt, hSfilt, hpw, hps]
        simp only [↓reduceIte, List.length_append, List.length_singleton]
        refine ⟨by dsimp only [st] at h1 ⊢; omega, by dsimp only [st] at h2 ⊢; omega, ?_, ?_⟩
        · dsimp only [st] at hlt ⊢
          cases b'.testBit (twRepScan pS pW a b' k).2.1
          · exact Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega))
          · simp only [↓reduceIte]; rw [Nat.pow_succ]; omega
        · intro j
          have hlenW : (((List.finRange m).take k).filter pW).length = st.1 := h1.symm
          by_cases hj : j < st.1
          · have hget : ((((List.finRange m).take k).filter pW) ++ [u])[j]? =
                (((List.finRange m).take k).filter pW)[j]? := by
              rw [List.getElem?_append_left (by omega)]
            rw [hget]
            cases hb : b'.testBit st.2.1
            · simp only [Bool.false_eq_true, ↓reduceIte]; exact hbit j
            · simp only [↓reduceIte]; rw [twTestBit_add_two_pow_of_lt hlt, ite_eq_right (by omega)]; exact hbit j
          · by_cases hjeq : j = st.1
            · subst hjeq
              have hget : ((((List.finRange m).take k).filter pW) ++ [u])[st.1]? = some u := by
                rw [List.getElem?_append_right (by omega), hlenW, Nat.sub_self]; rfl
              rw [hget]; simp only [hps, ↓reduceIte]
              have hidx : idxOf ((List.finRange m).filter pS) u = st.2.1 := by
                rw [twIdxOf_filter_finRange pS u hps]; exact h2.symm
              rw [hidx]
              cases hb : b'.testBit st.2.1
              · simp only [Bool.false_eq_true, ↓reduceIte]
                have := hbit st.1
                rw [List.getElem?_eq_none (by omega)] at this; exact this
              · simp only [↓reduceIte]
                rw [twTestBit_add_two_pow_of_lt hlt]; simp [st]
            · have hget : ((((List.finRange m).take k).filter pW) ++ [u])[j]? = none := by
                rw [List.getElem?_eq_none (by simp [hlenW]; omega)]
              rw [hget]
              cases hb : b'.testBit st.2.1
              · simp only [Bool.false_eq_true, ↓reduceIte]
                have := hbit j; rw [List.getElem?_eq_none (by omega)] at this; exact this
              · simp only [↓reduceIte]
                rw [twTestBit_add_two_pow_of_lt hlt, ite_eq_right (by omega)]
                have := hbit j; rw [List.getElem?_eq_none (by omega)] at this; exact this

private theorem twRepScan_eq_replaceBits {m : Nat} (pS pW : Fin m → Bool)
    (hpSub : ∀ u : Fin m, pS u = true → pW u = true) (a b' : Nat)
    (ha : a < 2 ^ ((List.finRange m).filter pW).length) :
    (twRepScan pS pW a b' m).2.2 =
      replaceBits ((List.finRange m).filter pS) ((List.finRange m).filter pW) a b' := by
  let S := (List.finRange m).filter pS
  let W := (List.finRange m).filter pW
  have hsub : ∀ w ∈ S, w ∈ W := fun w hw => by
    simp only [S, W, List.mem_filter, List.mem_finRange, true_and] at hw ⊢; exact hpSub w hw
  have hndS : S.Nodup := (List.nodup_finRange m).filter pS
  have hndW : W.Nodup := (List.nodup_finRange m).filter pW
  have ⟨_, _, _, hbit⟩ := twRepScan_props pS pW hpSub a b' m (Nat.le_refl m)
  have htm : (List.finRange m).take m = List.finRange m := by rw [List.take_of_length_le]; simp
  apply Nat.eq_of_testBit_eq; intro j
  rw [hbit j, htm]
  change (match W[j]? with | some w => if pS w then b'.testBit (idxOf S w) else a.testBit j | none => false) =
    (replaceBits S W a b').testBit j
  by_cases hj : j < W.length
  · rw [List.getElem?_eq_getElem hj]
    let w := W[j]
    have hidxW : idxOf W w = j := CutwidthCore.idxOf_getElem hndW hj
    cases hps : pS w with
    | true =>
      change (if pS w then b'.testBit (idxOf S w) else a.testBit j) = (replaceBits S W a b').testBit j
      simp only [hps, ↓reduceIte]
      have hwS : w ∈ S := by simp [S, hps]
      have hltS : idxOf S w < S.length := CutwidthCore.idxOf_lt_length hwS
      have hgetS : S[idxOf S w] = w := CutwidthCore.getElem_idxOf hwS
      have hrep := CutwidthCore.testBit_replaceBitsAux_mem hsub hndS b' 0 a hltS
      rw [hgetS, hidxW, Nat.zero_add] at hrep
      exact hrep.symm
    | false =>
      change (if pS w then b'.testBit (idxOf S w) else a.testBit j) = (replaceBits S W a b').testBit j
      simp only [hps, Bool.false_eq_true, ↓reduceIte]
      have hnotS : ∀ u ∈ S, j ≠ idxOf W u := by
        intro u hu heq
        have huW : u ∈ W := hsub u hu
        have hgetu : W[idxOf W u]'(CutwidthCore.idxOf_lt_length huW) = u := CutwidthCore.getElem_idxOf huW
        have hwu : w = u := by
          have h1 : W[j] = W[idxOf W u]'(CutwidthCore.idxOf_lt_length huW) := by congr 1
          exact h1.trans hgetu
        rw [hwu] at hps
        simp only [S, List.mem_filter, List.mem_finRange, true_and] at hu
        rw [hu] at hps; cases hps
      exact (CutwidthCore.testBit_replaceBitsAux_not_mem W b' S 0 a j hnotS).symm
  · rw [List.getElem?_eq_none (by omega)]
    have hnotS : ∀ u ∈ S, j ≠ idxOf W u := fun u hu => by
      have := CutwidthCore.idxOf_lt_length (hsub u hu); omega
    rw [replaceBits, CutwidthCore.testBit_replaceBitsAux_not_mem W b' S 0 a j hnotS]
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by dsimp only [W] at hj; omega)))).symm

/-- Compute `replaceBits (outBagAt c twT) (workBagAt c twT) rA rBp` into `rOut`,
    using `twJ, twJC, twX1, rFL, cwQ1..cwQ5` (all start & end at 0). -/
def twReplaceBits (rA rBp rOut : Rg) : ArrStmt NR :=
  .seq (.base (setE twJC (.reg rM)))
    (.seq (.whileDec twJC
      (.seq
        (twTestBitEx 0
          (.add (.mul (.add (.mul (.reg twT) (.reg rM)) (.reg twJ)) (.add (.reg cwL) (.const 1))) (.reg cwL))
          (.seq
            (twTestBitEx 0
              (.add (.mul (.add (.mul (.add (.reg twT) (.const 1)) (.reg rM)) (.reg twJ)) (.add (.reg cwL) (.const 1))) (.reg twT))
              (.seq (.seq (.base (cwExtractBit rBp rFL cwQ1))
                (.base (ifE (.reg cwQ1) .skip
                  (.seq (cwPow2 twX1 cwQ2) (.seq (move cwQ2 rOut) (clear cwQ1))))))
                (.base (.inc rFL)))
              (.seq (.base (cwExtractBit rA twX1 cwQ1))
                (.base (ifE (.reg cwQ1) .skip
                  (.seq (cwPow2 twX1 cwQ2) (.seq (move cwQ2 rOut) (clear cwQ1)))))))
            (.base (.inc twX1)))
          (.base .skip))
        (.base (.inc twJ))))
      (.base (.seq (clear twJ) (.seq (clear twX1) (clear rFL)))))

private theorem twReplaceBits_spec {n : Nat} (c : QuantumCircuit n) (B : Nat) (rA rBp rOut : Rg)
    (hA : rA ∉ scratch) (hBp : rBp ∉ scratch) (hO : rOut ∉ scratch)
    (hANe : rA ≠ twJ ∧ rA ≠ twJC ∧ rA ≠ twX1 ∧ rA ≠ rFL ∧
            rA ≠ cwQ1 ∧ rA ≠ cwQ2 ∧ rA ≠ cwQ3 ∧ rA ≠ cwQ4 ∧ rA ≠ cwQ5 ∧ rA ≠ rOut)
    (hBpNe : rBp ≠ twJ ∧ rBp ≠ twJC ∧ rBp ≠ twX1 ∧ rBp ≠ rFL ∧
             rBp ≠ cwQ1 ∧ rBp ≠ cwQ2 ∧ rBp ≠ cwQ3 ∧ rBp ≠ cwQ4 ∧ rBp ≠ cwQ5 ∧ rBp ≠ rOut)
    (hONe : rOut ≠ twJ ∧ rOut ≠ twJC ∧ rOut ≠ twX1 ∧ rOut ≠ rFL ∧
            rOut ≠ cwQ1 ∧ rOut ≠ cwQ2 ∧ rOut ≠ cwQ3 ∧ rOut ≠ cwQ4 ∧ rOut ≠ cwQ5 ∧
            rOut ≠ twT ∧ rOut ≠ rM ∧ rOut ≠ cwL)
    (σ : Regs NR) (p : Nat) (A : Arrs) (hc : Clean σ)
    (hOwn : OwnerArr c (Ltw c) A)
    (hM : σ rM = Mtw c) (hL : σ cwL = Ltw c)
    (hZ : σ twJ = 0 ∧ σ twJC = 0 ∧ σ twX1 = 0 ∧ σ rFL = 0 ∧ σ rOut = 0 ∧
          σ cwQ1 = 0 ∧ σ cwQ2 = 0 ∧ σ cwQ3 = 0 ∧ σ cwQ4 = 0 ∧ σ cwQ5 = 0)
    (ht : σ twT < Ltw c)
    (hALt : σ rA < 2 ^ (workBagAt c (σ twT)).length)
    (hBpB : σ rBp ≤ B)
    (hB : 20 * (Dtw c + n + c.ancillas + (Ltw c + 1) * Mtw c * (Ltw c + 1) + 20) ≤ B) :
    ArrRuns (encodeQuantumCircuit c) (twReplaceBits rA rBp rOut) σ p A
      (setR σ rOut (replaceBits (outBagAt c (σ twT)) (workBagAt c (σ twT)) (σ rA) (σ rBp))) p A (cb B 10000 4) [] := by
  let w := encodeQuantumCircuit c
  let t := σ twT
  let a := σ rA
  let b' := σ rBp
  have hMpos : 1 ≤ Mtw c := by have := c.output.isLt; unfold Mtw; omega
  have hDpos : 1 ≤ Dtw c := Nat.one_le_pow _ _ (by decide)
  have hKtw_ge_W : (workBagAt c t).length ≤ Ktw c := workBagAt_le_treewidth c ht
  have haLeD : a < Dtw c := Nat.lt_of_lt_of_le hALt (Nat.pow_le_pow_right (by decide) hKtw_ge_W)
  let pW : Fin (n + c.ancillas) → Bool := fun u => decide (u ∈ workBagAt c t)
  let pS : Fin (n + c.ancillas) → Bool := fun u => decide (u ∈ outBagAt c t)
  have hpSub : ∀ u, pS u = true → pW u = true := fun u hu => by
    simp only [pS, pW, decide_eq_true_eq] at hu ⊢
    exact outBagAt_sub_workBagAt c t hu
  have hW_eq : (List.finRange (n + c.ancillas)).filter pW = workBagAt c t := by
    have hget : c.gates[t]? = some c.gates[t] := List.getElem?_eq_getElem ht
    have hfun : pW = stepWorkPred (ownerAt c t) c.gates[t] := by
      funext u; simp [pW, workBagAt, hget, stepWorkBag, List.mem_finRange]
    rw [hfun]; simp [workBagAt, hget, stepWorkBag]
  have hS_eq : (List.finRange (n + c.ancillas)).filter pS = outBagAt c t := by
    have hget : c.gates[t]? = some c.gates[t] := List.getElem?_eq_getElem ht
    have hfun : pS = stepOutPred c t (ownerAt c t) c.gates[t] := by
      funext u; simp [pS, outBagAt, hget, stepOutBag, List.mem_finRange]
    rw [hfun]; simp [outBagAt, hget, stepOutBag]
  have hOutBit : ∀ u : Fin (n + c.ancillas), A 0 (twOwnerIdx c (t + 1) u.val t) = pS u := by
    intro u
    have h1 := hOwn.1 (t + 1) (by omega) u t ht
    rw [h1]; simp only [pS]
    congr 1; exact propext (mem_outBagAt_iff_ownerAt c ht u).symm
  have hIdxLe : ∀ t' ≤ Ltw c, ∀ j < Mtw c, ∀ s' ≤ Ltw c, twOwnerIdx c t' j s' ≤ (Ltw c + 1) * Mtw c * (Ltw c + 1) := by
    intro t' ht' j hj s' hs'
    unfold twOwnerIdx
    have ha : t' * Mtw c + j + 1 ≤ (Ltw c + 1) * Mtw c := by
      have h1 := Nat.mul_le_mul_right (Mtw c) ht'
      have h2 : (Ltw c + 1) * Mtw c = Ltw c * Mtw c + Mtw c := by rw [Nat.add_mul, Nat.one_mul]
      omega
    have hc' : (t' * Mtw c + j + 1) * (Ltw c + 1) = (t' * Mtw c + j) * (Ltw c + 1) + (Ltw c + 1) := by rw [Nat.add_mul, Nat.one_mul]
    have hd : (t' * Mtw c + j + 1) * (Ltw c + 1) ≤ (Ltw c + 1) * Mtw c * (Ltw c + 1) := Nat.mul_le_mul_right _ ha
    omega
  have hSet := ArrRuns.of_base A (setE_spec (w := w) B twJC (by decide) (.reg rM) (by decide)
    σ p hc (by simp [Ex.AllLe, hM]; change Mtw c ≤ B; unfold Mtw; omega) (by rw [hZ.2.1]; exact Nat.zero_le _))
  have hLoop : ∀ rem start, start + rem = Mtw c →
      ArrRuns w (.whileDec twJC
        (.seq
          (twTestBitEx 0
            (.add (.mul (.add (.mul (.reg twT) (.reg rM)) (.reg twJ)) (.add (.reg cwL) (.const 1))) (.reg cwL))
            (.seq
              (twTestBitEx 0
                (.add (.mul (.add (.mul (.add (.reg twT) (.const 1)) (.reg rM)) (.reg twJ)) (.add (.reg cwL) (.const 1))) (.reg twT))
                (.seq (.seq (.base (cwExtractBit rBp rFL cwQ1))
                  (.base (ifE (.reg cwQ1) .skip
                    (.seq (cwPow2 twX1 cwQ2) (.seq (move cwQ2 rOut) (clear cwQ1))))))
                  (.base (.inc rFL)))
                (.seq (.base (cwExtractBit rA twX1 cwQ1))
                  (.base (ifE (.reg cwQ1) .skip
                    (.seq (cwPow2 twX1 cwQ2) (.seq (move cwQ2 rOut) (clear cwQ1)))))))
              (.base (.inc twX1)))
            (.base .skip))
          (.base (.inc twJ))))
        (setR (setR (setR (setR (setR σ twJ start) twJC rem) twX1 (twRepScan pS pW a b' start).1)
          rFL (twRepScan pS pW a b' start).2.1) rOut (twRepScan pS pW a b' start).2.2) p A
        (setR (setR (setR (setR (setR σ twJ (start + rem)) twJC 0) twX1 (twRepScan pS pW a b' (start + rem)).1)
          rFL (twRepScan pS pW a b' (start + rem)).2.1) rOut (twRepScan pS pW a b' (start + rem)).2.2) p A
        (rem * (cb B 8100 3 + 5) + 2) [] := by
    intro rem
    induction rem with
    | zero =>
      intro start _
      simp only [Nat.add_zero, Nat.zero_mul, Nat.zero_add]
      exact ⟨2, Nat.le_refl _, .whileDecZ (by
        simp [setR_other _ _ hONe.2.1.symm, setR_other _ _ (by decide : twJC ≠ rFL),
          setR_other _ _ (by decide : twJC ≠ twX1), setR_same])⟩
    | succ rem ih =>
      intro start hsum
      have hstart_lt : start < Mtw c := by omega
      have hstM : start < n + c.ancillas := by unfold Mtw at hstart_lt; exact hstart_lt
      let u : Fin (n + c.ancillas) := ⟨start, hstM⟩
      let st := twRepScan pS pW a b' start
      let st1 := twRepScan pS pW a b' (start + 1)
      have hstProps := twRepScan_props pS pW hpSub a b' start (by unfold Mtw at hsum; omega)
      have hst1Le : st.1 ≤ Ktw c := by
        have hsp := congrArg (fun l => (l.filter pW).length) (List.take_append_drop start (List.finRange (n + c.ancillas)))
        rw [List.filter_append, List.length_append] at hsp
        have h1 : (((List.finRange (n + c.ancillas)).take start).filter pW).length ≤ ((List.finRange (n + c.ancillas)).filter pW).length := by omega
        rw [hW_eq] at h1
        have hst1eq : st.1 = (((List.finRange (n + c.ancillas)).take start).filter pW).length := hstProps.1
        rw [hst1eq]; exact Nat.le_trans h1 hKtw_ge_W
      have hst21Le : st.2.1 ≤ Ktw c := by
        have hsp := congrArg (fun l => (l.filter pS).length) (List.take_append_drop start (List.finRange (n + c.ancillas)))
        rw [List.filter_append, List.length_append] at hsp
        have h1 : (((List.finRange (n + c.ancillas)).take start).filter pS).length ≤ ((List.finRange (n + c.ancillas)).filter pS).length := by omega
        rw [hS_eq] at h1
        have hst21eq : st.2.1 = (((List.finRange (n + c.ancillas)).take start).filter pS).length := hstProps.2.1
        rw [hst21eq]; exact Nat.le_trans h1 (outBagAt_le_treewidth c ht)
      let ρ := setR (setR (setR (setR (setR σ twJ start) twJC rem) twX1 st.1) rFL st.2.1) rOut st.2.2
      have hDecEq : setR (setR (setR (setR (setR (setR σ twJ start) twJC (rem + 1)) twX1 st.1) rFL st.2.1) rOut st.2.2) twJC rem = ρ := by
        funext r
        by_cases h1 : r = twJC; · subst h1; simp [ρ, setR_other _ _ hONe.2.1.symm, setR_other _ _ (by decide : twJC ≠ rFL), setR_other _ _ (by decide : twJC ≠ twX1), setR_same]
        by_cases h2 : r = rOut; · subst h2; simp [ρ, setR_other _ _ h1, setR_same]
        by_cases h3 : r = rFL; · subst h3; simp [ρ, setR_other _ _ h1, setR_other _ _ h2, setR_same]
        by_cases h4 : r = twX1; · subst h4; simp [ρ, setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3, setR_same]
        simp [ρ, setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3, setR_other _ _ h4]
      have hcρ : Clean ρ := ((((hc.setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ hO _
      have hρJ : ρ twJ = start := by simp [ρ, setR_other _ _ hONe.1.symm, setR_other _ _ (by decide : twJ ≠ rFL), setR_other _ _ (by decide : twJ ≠ twX1), setR_other _ _ (by decide : twJ ≠ twJC), setR_same]
      have hρX1 : ρ twX1 = st.1 := by simp [ρ, setR_other _ _ hONe.2.2.1.symm, setR_other _ _ (by decide : twX1 ≠ rFL), setR_same]
      have hρFL : ρ rFL = st.2.1 := by simp [ρ, setR_other _ _ hONe.2.2.2.1.symm, setR_same]
      have hρOut : ρ rOut = st.2.2 := setR_same _ _ _
      have hρT : ρ twT = t := by simp [ρ, setR_other _ _ hONe.2.2.2.2.2.2.2.2.2.1.symm, setR_other _ _ (by decide : twT ≠ rFL), setR_other _ _ (by decide : twT ≠ twX1), setR_other _ _ (by decide : twT ≠ twJC), setR_other _ _ (by decide : twT ≠ twJ), t]
      have hρM : ρ rM = Mtw c := by simp [ρ, setR_other _ _ hONe.2.2.2.2.2.2.2.2.2.2.1.symm, setR_other _ _ (by decide : rM ≠ rFL), setR_other _ _ (by decide : rM ≠ twX1), setR_other _ _ (by decide : rM ≠ twJC), setR_other _ _ (by decide : rM ≠ twJ), hM]
      have hρL : ρ cwL = Ltw c := by simp [ρ, setR_other _ _ hONe.2.2.2.2.2.2.2.2.2.2.2.symm, setR_other _ _ (by decide : cwL ≠ rFL), setR_other _ _ (by decide : cwL ≠ twX1), setR_other _ _ (by decide : cwL ≠ twJC), setR_other _ _ (by decide : cwL ≠ twJ), hL]
      have hρA : ρ rA = a := by simp [ρ, setR_other _ _ hANe.2.2.2.2.2.2.2.2.2, setR_other _ _ hANe.2.2.2.1, setR_other _ _ hANe.2.2.1, setR_other _ _ hANe.2.1, setR_other _ _ hANe.1, a]
      have hρBp : ρ rBp = b' := by simp [ρ, setR_other _ _ hBpNe.2.2.2.2.2.2.2.2.2, setR_other _ _ hBpNe.2.2.2.1, setR_other _ _ hBpNe.2.2.1, setR_other _ _ hBpNe.2.1, setR_other _ _ hBpNe.1, b']
      have hρQ1 : ρ cwQ1 = 0 := by simp [ρ, setR_other _ _ hONe.2.2.2.2.1.symm, setR_other _ _ (by decide : cwQ1 ≠ rFL), setR_other _ _ (by decide : cwQ1 ≠ twX1), setR_other _ _ (by decide : cwQ1 ≠ twJC), setR_other _ _ (by decide : cwQ1 ≠ twJ), hZ.2.2.2.2.2.1]
      have hρQ2 : ρ cwQ2 = 0 := by simp [ρ, setR_other _ _ hONe.2.2.2.2.2.1.symm, setR_other _ _ (by decide : cwQ2 ≠ rFL), setR_other _ _ (by decide : cwQ2 ≠ twX1), setR_other _ _ (by decide : cwQ2 ≠ twJC), setR_other _ _ (by decide : cwQ2 ≠ twJ), hZ.2.2.2.2.2.2.1]
      have hρQ3 : ρ cwQ3 = 0 := by simp [ρ, setR_other _ _ hONe.2.2.2.2.2.2.1.symm, setR_other _ _ (by decide : cwQ3 ≠ rFL), setR_other _ _ (by decide : cwQ3 ≠ twX1), setR_other _ _ (by decide : cwQ3 ≠ twJC), setR_other _ _ (by decide : cwQ3 ≠ twJ), hZ.2.2.2.2.2.2.2.1]
      have hρQ4 : ρ cwQ4 = 0 := by simp [ρ, setR_other _ _ hONe.2.2.2.2.2.2.2.1.symm, setR_other _ _ (by decide : cwQ4 ≠ rFL), setR_other _ _ (by decide : cwQ4 ≠ twX1), setR_other _ _ (by decide : cwQ4 ≠ twJC), setR_other _ _ (by decide : cwQ4 ≠ twJ), hZ.2.2.2.2.2.2.2.2.1]
      have hρQ5 : ρ cwQ5 = 0 := by simp [ρ, setR_other _ _ hONe.2.2.2.2.2.2.2.2.1.symm, setR_other _ _ (by decide : cwQ5 ≠ rFL), setR_other _ _ (by decide : cwQ5 ≠ twX1), setR_other _ _ (by decide : cwQ5 ≠ twJC), setR_other _ _ (by decide : cwQ5 ≠ twJ), hZ.2.2.2.2.2.2.2.2.2]
      let ρ' := setR (setR (setR (setR (setR σ twJ start) twJC rem) twX1 st1.1) rFL st1.2.1) rOut st1.2.2
      have h2pow : 2 ^ st.1 ≤ Dtw c := Nat.pow_le_pow_right (by decide) hst1Le
      have hBitAdd : ∀ (rSrc rIdx : Rg) (hSr : rSrc ∉ scratch) (hIr : rIdx ∉ scratch)
          (hI2 : rIdx ≠ cwQ2) (hSrcB : ρ rSrc ≤ B) (hIdxB : ρ rIdx ≤ B),
          ArrRuns w
            (.seq (.base (cwExtractBit rSrc rIdx cwQ1))
              (.base (ifE (.reg cwQ1) .skip
                (.seq (cwPow2 twX1 cwQ2) (.seq (move cwQ2 rOut) (clear cwQ1))))))
            ρ p A
            (setR ρ rOut (if (ρ rSrc).testBit (ρ rIdx) then st.2.2 + 2 ^ st.1 else st.2.2)) p A (cb B 5000 3) [] := by
        intro rSrc rIdx hSr hIr hI2 hSrcB hIdxB
        have hExt := ArrRuns.of_base A (cwExtractBit_spec (w := w) B rSrc rIdx cwQ1 hSr hIr hI2
          (by decide) (by decide) (by decide) ρ p hcρ hρQ1 hρQ2 hρQ3 hρQ4 hρQ5 hSrcB hIdxB)
        let bitVal := if (ρ rSrc).testBit (ρ rIdx) then 1 else 0
        let ρ1 := setR ρ cwQ1 bitVal
        have hcρ1 : Clean ρ1 := hcρ.setR _ (by decide) _
        have hIf := ArrRuns.of_base A (ifE_spec (w := w) B (.reg cwQ1) .skip
          (.seq (cwPow2 twX1 cwQ2) (.seq (move cwQ2 rOut) (clear cwQ1)))
          ρ1 (setR ρ rOut (if (ρ rSrc).testBit (ρ rIdx) then st.2.2 + 2 ^ st.1 else st.2.2))
          p p (cb B 2500 3) []
          (hcρ1 _ (by decide)) hcρ1.tz (by decide) (by decide)
          (by simp [Ex.AllLe, ρ1, bitVal]; split <;> omega)
          (fun h0 => by
            have hbf : (ρ rSrc).testBit (ρ rIdx) = false := by
              simp only [Ex.eval, ρ1, setR_same, bitVal] at h0; cases h : (ρ rSrc).testBit (ρ rIdx) <;> simp_all
            have hEq : ρ1 = setR ρ rOut (if (ρ rSrc).testBit (ρ rIdx) then st.2.2 + 2 ^ st.1 else st.2.2) := by
              funext r
              by_cases h1 : r = cwQ1; · subst h1; simp [ρ1, bitVal, hbf, hρQ1, setR_other _ _ hONe.2.2.2.2.1.symm]
              by_cases h2 : r = rOut; · subst h2; simp [ρ1, hbf, setR_other _ _ h1, hρOut]
              simp [ρ1, setR_other _ _ h1, setR_other _ _ h2]
            rw [← hEq]; exact (Runs.skip ρ1 p).mono (by omega))
          (fun hnz => by
            have hbt : (ρ rSrc).testBit (ρ rIdx) = true := by
              simp only [Ex.eval, ρ1, setR_same, bitVal] at hnz; cases h : (ρ rSrc).testBit (ρ rIdx) <;> simp_all
            have hP2 := cwPow2_spec (w := w) B twX1 cwQ2 (by decide) (by decide) (by decide) (by decide) (by decide)
              ρ1 p hcρ1
              (by simp [ρ1, setR_other _ _ (by decide : cwQ2 ≠ cwQ1), hρQ2])
              (by simp [ρ1, setR_other _ _ (by decide : cwQ4 ≠ cwQ1), hρQ4])
              (by simp [ρ1, setR_other _ _ (by decide : cwQ5 ≠ cwQ1), hρQ5])
              (by simp [ρ1, setR_other _ _ (by decide : twX1 ≠ cwQ1), hρX1]; have := Nat.lt_two_pow_self (n := st.1); omega)
              (by simp [ρ1, setR_other _ _ (by decide : twX1 ≠ cwQ1), hρX1]; omega)
            have hMv := move_spec (w := w) cwQ2 rOut hONe.2.2.2.2.2.1.symm
              (setR ρ1 cwQ2 (2 ^ ρ1 twX1)) p
            have hCl := clear_spec (w := w) cwQ1
              (setR (setR (setR ρ1 cwQ2 (2 ^ ρ1 twX1)) cwQ2 0) rOut
                ((setR ρ1 cwQ2 (2 ^ ρ1 twX1)) rOut + (setR ρ1 cwQ2 (2 ^ ρ1 twX1)) cwQ2)) p
            have hFin : setR (setR (setR (setR ρ1 cwQ2 (2 ^ ρ1 twX1)) cwQ2 0) rOut
                ((setR ρ1 cwQ2 (2 ^ ρ1 twX1)) rOut + (setR ρ1 cwQ2 (2 ^ ρ1 twX1)) cwQ2)) cwQ1 0 =
                setR ρ rOut (if (ρ rSrc).testBit (ρ rIdx) then st.2.2 + 2 ^ st.1 else st.2.2) := by
              have hX1eq : ρ1 twX1 = st.1 := by simp [ρ1, setR_other _ _ (by decide : twX1 ≠ cwQ1), hρX1]
              have hOeq : (setR ρ1 cwQ2 (2 ^ ρ1 twX1)) rOut = st.2.2 := by
                simp [ρ1, setR_other _ _ hONe.2.2.2.2.2.1, setR_other _ _ hONe.2.2.2.2.1, hρOut]
              rw [hbt, hOeq, setR_same, hX1eq]; simp only [↓reduceIte]
              funext r
              by_cases h1 : r = cwQ1; · subst h1; simp [setR_same, setR_other _ _ hONe.2.2.2.2.1.symm, hρQ1]
              by_cases h2 : r = rOut; · subst h2; simp [setR_other _ _ h1, setR_same]
              by_cases h3 : r = cwQ2; · subst h3; simp [setR_other _ _ h1, setR_other _ _ h2, setR_same, hρQ2]
              simp [ρ1, setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3]
            rw [hFin] at hCl
            refine ((hP2.seq (hMv.seq hCl)).mono ?_).out (by simp)
            have hx : ρ1 twX1 = st.1 := by simp [ρ1, setR_other _ _ (by decide : twX1 ≠ cwQ1), hρX1]
            have hq1 : (setR (setR (setR ρ1 cwQ2 (2 ^ ρ1 twX1)) cwQ2 0) rOut
                ((setR ρ1 cwQ2 (2 ^ ρ1 twX1)) rOut + (setR ρ1 cwQ2 (2 ^ ρ1 twX1)) cwQ2)) cwQ1 = 1 := by
              simp [ρ1, bitVal, hbt, setR_other _ _ hONe.2.2.2.2.1.symm, setR_other _ _ (by decide : cwQ1 ≠ cwQ2), setR_same]
            have hq2 : (setR ρ1 cwQ2 (2 ^ ρ1 twX1)) cwQ2 = 2 ^ st.1 := by rw [setR_same, hx]
            rw [hq1, hq2]
            have h1 := cb_d (B := B) (c := 2000) (d := 2) (d' := 3) (by decide)
            have h2 := le_cb B 10 3
            have h3 : 8 * 2 ^ st.1 + 10 ≤ cb B 100 3 := by
              exact Nat.le_trans (cb_lin 8 10 (by omega)) (Nat.le_trans (cb_c (c' := 100) (by decide)) (cb_d (d' := 3) (by decide)))
            unfold cb at *; omega))
        refine ArrRuns.out ((hExt.seq hIf).mono ?_) (by simp)
        have h1 := cb_d (B := B) (c := 2000) (d := 2) (d' := 3) (by decide)
        have h2 : cb B ((Ex.reg cwQ1).cc) ((Ex.reg cwQ1).dd) ≤ cb B 50 3 := Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
        have h3 : 6 * B + 6 + 1 ≤ cb B 100 3 := Nat.le_trans (cb_lin 6 7 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
        unfold cb at *; omega
      let eW : Ex NR := .add (.mul (.add (.mul (.reg twT) (.reg rM)) (.reg twJ)) (.add (.reg cwL) (.const 1))) (.reg cwL)
      let eS : Ex NR := .add (.mul (.add (.mul (.add (.reg twT) (.const 1)) (.reg rM)) (.reg twJ)) (.add (.reg cwL) (.const 1))) (.reg twT)
      have hEvW : Ex.eval ρ eW = twOwnerIdx c t start (Ltw c) := by
        simp [eW, Ex.eval, hρT, hρM, hρJ, hρL, twOwnerIdx]
      have hEvS : Ex.eval ρ eS = twOwnerIdx c (t + 1) start t := by
        simp [eS, Ex.eval, hρT, hρM, hρJ, hρL, twOwnerIdx]
      have hBody : ArrRuns w
          (twTestBitEx 0 eW
            (.seq
              (twTestBitEx 0 eS
                (.seq (.seq (.base (cwExtractBit rBp rFL cwQ1))
                  (.base (ifE (.reg cwQ1) .skip
                    (.seq (cwPow2 twX1 cwQ2) (.seq (move cwQ2 rOut) (clear cwQ1))))))
                  (.base (.inc rFL)))
                (.seq (.base (cwExtractBit rA twX1 cwQ1))
                  (.base (ifE (.reg cwQ1) .skip
                    (.seq (cwPow2 twX1 cwQ2) (.seq (move cwQ2 rOut) (clear cwQ1)))))))
              (.base (.inc twX1)))
            (.base .skip))
          ρ p A ρ' p A (cb B 8000 3) [] := by
        refine ArrRuns.mono (twTestBitEx_spec B (cb B 7000 3) 0 eW (by decide) _ _ ρ ρ' p p A A [] hcρ hρQ1
          (by simp only [eW, Ex.AllLe, Ex.eval, hρT, hρM, hρJ, hρL]
              have h1 := hIdxLe t (by omega) start hstart_lt (Ltw c) (Nat.le_refl _)
              unfold twOwnerIdx at h1
              have htM : t * Mtw c + start ≤ (t * Mtw c + start) * (Ltw c + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
              have hL1 : Ltw c + 1 ≤ (Ltw c + 1) * Mtw c * (Ltw c + 1) := by
                have ha := Nat.le_mul_of_pos_right (Ltw c + 1) hMpos
                have hb := Nat.le_mul_of_pos_right ((Ltw c + 1) * Mtw c) (Nat.succ_pos (Ltw c))
                exact Nat.le_trans ha hb
              have htLe : t * Mtw c ≤ t * Mtw c + start := Nat.le_add_right _ _
              have hMLt : Mtw c = n + c.ancillas := rfl
              omega)
          (by decide)
          (fun hW => by
            rw [hEvW] at hW
            have hpu : pW u = true := by
              have h2 := hOwn.2.1 t ht u; rw [h2] at hW; simpa [pW, u] using hW
            have hInner := twTestBitEx_spec B (cb B 5500 3) 0 eS (by decide) _ _ ρ
              (setR (setR ρ rFL st1.2.1) rOut st1.2.2) p p A A [] hcρ hρQ1
              (by simp only [eS, Ex.AllLe, Ex.eval, hρT, hρM, hρJ, hρL]
                  have h1 := hIdxLe (t + 1) (by omega) start hstart_lt t (by omega)
                  unfold twOwnerIdx at h1
                  have htM : (t + 1) * Mtw c + start ≤ ((t + 1) * Mtw c + start) * (Ltw c + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
                  have hL1 : Ltw c + 1 ≤ (Ltw c + 1) * Mtw c * (Ltw c + 1) := by
                    have ha := Nat.le_mul_of_pos_right (Ltw c + 1) hMpos
                    have hb := Nat.le_mul_of_pos_right ((Ltw c + 1) * Mtw c) (Nat.succ_pos (Ltw c))
                    exact Nat.le_trans ha hb
                  have htLe : (t + 1) * Mtw c ≤ (t + 1) * Mtw c + start := Nat.le_add_right _ _
                  have hMLt : Mtw c = n + c.ancillas := rfl
                  omega)
              (by decide)
              (fun hS => by
                rw [hEvS, hOutBit u] at hS
                have hst1Eq : st1 = (st.1 + 1, st.2.1 + 1, if b'.testBit st.2.1 then st.2.2 + 2 ^ st.1 else st.2.2) := by
                  simp [st1, st, twRepScan, hstM, u, hpu, hS]
                have hB1 := hBitAdd rBp rFL hBp (by decide) (by decide)
                  (by rw [hρBp]; omega) (by rw [hρFL]; have := Nat.lt_two_pow_self (n := st.2.1); have : 2 ^ st.2.1 ≤ Dtw c := Nat.pow_le_pow_right (by decide) hst21Le; omega)
                rw [hρBp, hρFL] at hB1
                have hIncFL := ArrRuns.of_base A (Runs.inc (w := w) rFL
                  (setR ρ rOut (if b'.testBit st.2.1 then st.2.2 + 2 ^ st.1 else st.2.2)) p)
                have hEq : setR (setR ρ rOut (if b'.testBit st.2.1 then st.2.2 + 2 ^ st.1 else st.2.2)) rFL
                    ((setR ρ rOut (if b'.testBit st.2.1 then st.2.2 + 2 ^ st.1 else st.2.2)) rFL + 1) =
                    setR (setR ρ rFL st1.2.1) rOut st1.2.2 := by
                  rw [hst1Eq]; dsimp only
                  have hfl : (setR ρ rOut (if b'.testBit st.2.1 then st.2.2 + 2 ^ st.1 else st.2.2)) rFL = st.2.1 := by
                    simp [setR_other _ _ hONe.2.2.2.1.symm, hρFL]
                  rw [hfl]
                  funext r
                  by_cases h1 : r = rOut; · subst h1; simp [setR_other _ _ hONe.2.2.2.1, setR_same]
                  by_cases h2 : r = rFL; · subst h2; simp [setR_other _ _ h1, setR_same]
                  simp [setR_other _ _ h1, setR_other _ _ h2]
                rw [hEq] at hIncFL
                refine ArrRuns.out ((hB1.seq hIncFL).mono ?_) (by simp)
                have h1 := le_cb B 10 3; unfold cb at *; omega)
              (fun hS => by
                rw [hEvS, hOutBit u] at hS
                have hst1Eq : st1 = (st.1 + 1, st.2.1, if a.testBit st.1 then st.2.2 + 2 ^ st.1 else st.2.2) := by
                  simp [st1, st, twRepScan, hstM, u, hpu, hS]
                have hB1 := hBitAdd rA twX1 hA (by decide) (by decide)
                  (by rw [hρA]; omega) (by rw [hρX1]; have := Nat.lt_two_pow_self (n := st.1); omega)
                rw [hρA, hρX1] at hB1
                have hEq : setR ρ rOut (if a.testBit st.1 then st.2.2 + 2 ^ st.1 else st.2.2) =
                    setR (setR ρ rFL st1.2.1) rOut st1.2.2 := by
                  rw [hst1Eq]; dsimp only
                  funext r
                  by_cases h1 : r = rOut; · subst h1; simp [setR_same]
                  by_cases h2 : r = rFL; · subst h2; simp [setR_other _ _ h1, setR_same, hρFL]
                  simp [setR_other _ _ h1, setR_other _ _ h2]
                rw [hEq] at hB1
                exact hB1.mono (by unfold cb; omega))
            have hIncX := ArrRuns.of_base A (Runs.inc (w := w) twX1 (setR (setR ρ rFL st1.2.1) rOut st1.2.2) p)
            have hst1_1 : st1.1 = st.1 + 1 := by
              cases hps : pS u <;> simp [st1, st, twRepScan, hstM, u, hpu, hps]
            have hEq : setR (setR (setR ρ rFL st1.2.1) rOut st1.2.2) twX1
                ((setR (setR ρ rFL st1.2.1) rOut st1.2.2) twX1 + 1) = ρ' := by
              have hx : (setR (setR ρ rFL st1.2.1) rOut st1.2.2) twX1 = st.1 := by
                simp [setR_other _ _ hONe.2.2.1.symm, setR_other _ _ (by decide : twX1 ≠ rFL), hρX1]
              rw [hx, ← hst1_1]
              funext r
              by_cases h1 : r = rOut; · subst h1; simp [ρ', setR_other _ _ hONe.2.2.1, setR_same]
              by_cases h2 : r = rFL; · subst h2; simp [ρ', setR_other _ _ h1, setR_other _ _ (by decide : rFL ≠ twX1), setR_same]
              by_cases h3 : r = twX1; · subst h3; simp [ρ', setR_other _ _ h1, setR_other _ _ h2, setR_same]
              simp [ρ', ρ, setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3]
            rw [hEq] at hIncX
            refine ArrRuns.out ((hInner.seq hIncX).mono ?_) (by simp)
            have h1 := cb_d (B := B) (c := 1000) (d := 2) (d' := 3) (by decide)
            have h2 := le_cb B 10 3
            unfold cb at *; omega)
          (fun hW => by
            rw [hEvW] at hW
            have hpu : pW u = false := by
              have h2 := hOwn.2.1 t ht u; rw [h2] at hW; simpa [pW, u] using hW
            have hst1Eq : st1 = st := by simp [st1, st, twRepScan, hstM, u, hpu]
            have hEq : ρ' = ρ := by dsimp only [ρ', ρ]; rw [hst1Eq]
            rw [hEq]; exact (ArrRuns.of_base A (Runs.skip ρ p)).mono (by omega)))
          (by have h1 := cb_d (B := B) (c := 1000) (d := 2) (d' := 3) (by decide); unfold cb at *; omega)
      have hIncJ := ArrRuns.of_base A (Runs.inc (w := w) twJ ρ' p)
      have hEqJ : setR ρ' twJ (ρ' twJ + 1) =
          setR (setR (setR (setR (setR σ twJ (start + 1)) twJC rem) twX1 st1.1) rFL st1.2.1) rOut st1.2.2 := by
        have hj : ρ' twJ = start := by
          simp [ρ', setR_other _ _ hONe.1.symm, setR_other _ _ (by decide : twJ ≠ rFL),
            setR_other _ _ (by decide : twJ ≠ twX1), setR_other _ _ (by decide : twJ ≠ twJC), setR_same]
        rw [hj]
        funext r
        by_cases h1 : r = rOut; · subst h1; simp [ρ', setR_other _ _ hONe.1, setR_same]
        by_cases h2 : r = rFL; · subst h2; simp [ρ', setR_other _ _ h1, setR_other _ _ (by decide : rFL ≠ twJ), setR_same]
        by_cases h3 : r = twX1; · subst h3; simp [ρ', setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ (by decide : twX1 ≠ twJ), setR_same]
        by_cases h4 : r = twJC; · subst h4; simp [ρ', setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3, setR_other _ _ (by decide : twJC ≠ twJ), setR_same]
        by_cases h5 : r = twJ; · subst h5; simp [ρ', setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3, setR_other _ _ h4, setR_same]
        simp [ρ', setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3, setR_other _ _ h4, setR_other _ _ h5]
      rw [hEqJ] at hIncJ
      have hStep := (hBody.seq hIncJ).mono (b2 := cb B 8100 3) (by
        have h1 : 1 ≤ cb B 10 3 := Nat.le_trans (by decide) (le_cb B 10 3)
        unfold cb at *; omega)
      obtain ⟨c1, hc1', he1⟩ := hStep
      obtain ⟨c2, hc2', he2⟩ := ih (start + 1) (by omega)
      have hAddEq : start + 1 + rem = start + (rem + 1) := by omega
      rw [hAddEq] at he2
      refine ⟨2 + c1 + 1 + c2, ?_, ?_⟩
      · rw [Nat.succ_mul]; omega
      · have hPos : (setR (setR (setR (setR (setR σ twJ start) twJC (rem + 1)) twX1 st.1) rFL st.2.1) rOut st.2.2) twJC = rem + 1 := by
          simp [setR_other _ _ hONe.2.1.symm, setR_other _ _ (by decide : twJC ≠ rFL),
            setR_other _ _ (by decide : twJC ≠ twX1), setR_same]
        have hEx := ArrExec.whileDecS hPos (by rw [hDecEq]; exact he1) he2
        simpa using hEx
  have hL0 := hLoop (Mtw c) 0 (Nat.zero_add _)
  rw [Nat.zero_add] at hL0
  have hInitEq : setR (setR (setR (setR (setR σ twJ 0) twJC (Mtw c)) twX1 (twRepScan pS pW a b' 0).1)
      rFL (twRepScan pS pW a b' 0).2.1) rOut (twRepScan pS pW a b' 0).2.2 = setR σ twJC (Mtw c) := by
    simp only [twRepScan]
    funext r
    by_cases h1 : r = rOut; · subst h1; simp [setR_same, setR_other _ _ hONe.2.1, hZ.2.2.2.2.1]
    by_cases h2 : r = rFL; · subst h2; simp [setR_other _ _ h1, setR_same, setR_other _ _ (by decide : rFL ≠ twJC), hZ.2.2.2.1]
    by_cases h3 : r = twX1; · subst h3; simp [setR_other _ _ h1, setR_other _ _ h2, setR_same, setR_other _ _ (by decide : twX1 ≠ twJC), hZ.2.2.1]
    by_cases h4 : r = twJC; · subst h4; simp [setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3, setR_same]
    by_cases h5 : r = twJ; · subst h5; simp [setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3, setR_other _ _ h4, setR_same, hZ.1]
    simp [setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3, setR_other _ _ h4, setR_other _ _ h5]
  rw [hInitEq] at hL0
  have hSetEq : setR σ twJC (Ex.eval σ (.reg rM)) = setR σ twJC (Mtw c) := by simp [Ex.eval, hM]
  rw [hSetEq] at hSet
  let stEnd := twRepScan pS pW a b' (Mtw c)
  have hstProps := twRepScan_props pS pW hpSub a b' (Mtw c) (Nat.le_refl _)
  have hstEndEq : stEnd.2.2 = replaceBits (outBagAt c t) (workBagAt c t) a b' := by
    rw [← hS_eq, ← hW_eq]
    exact twRepScan_eq_replaceBits pS pW hpSub a b' (by rw [hW_eq]; exact hALt)
  let σEnd := setR (setR (setR (setR (setR σ twJ (Mtw c)) twJC 0) twX1 stEnd.1) rFL stEnd.2.1) rOut stEnd.2.2
  have hCl1 := clear_spec (w := w) twJ σEnd p
  let σE1 := setR σEnd twJ 0
  have hCl2 := clear_spec (w := w) twX1 σE1 p
  let σE2 := setR σE1 twX1 0
  have hCl3 := clear_spec (w := w) rFL σE2 p
  have hFinEq : setR σE2 rFL 0 = setR σ rOut (replaceBits (outBagAt c t) (workBagAt c t) a b') := by
    rw [← hstEndEq]
    funext r
    by_cases h1 : r = rFL; · subst h1; simp [σE2, σE1, σEnd, setR_same, setR_other _ _ hONe.2.2.2.1.symm, hZ.2.2.2.1]
    by_cases h2 : r = twX1; · subst h2; simp [σE2, σE1, σEnd, setR_other _ _ h1, setR_same, setR_other _ _ hONe.2.2.1.symm, hZ.2.2.1]
    by_cases h3 : r = twJ; · subst h3; simp [σE2, σE1, σEnd, setR_other _ _ h1, setR_other _ _ h2, setR_same, setR_other _ _ hONe.1.symm, hZ.1]
    by_cases h4 : r = rOut; · subst h4; simp [σE2, σE1, σEnd, setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3, setR_same]
    by_cases h5 : r = twJC; · subst h5; simp [σE2, σE1, σEnd, setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3, setR_other _ _ h4, setR_same, hZ.2.1]
    simp [σE2, σE1, σEnd, setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3, setR_other _ _ h4, setR_other _ _ h5]
  rw [hFinEq] at hCl3
  have hSeq := hSet.seq (hL0.seq (ArrRuns.of_base A (hCl1.seq (hCl2.seq hCl3))))
  have hSeq' : ArrRuns w (twReplaceBits rA rBp rOut) σ p A (setR σ rOut (replaceBits (outBagAt c t) (workBagAt c t) a b')) p A _ [] :=
    ArrRuns.out hSeq (by simp)
  refine hSeq'.mono ?_
  have h1 : cb B ((Ex.reg rM).cc + 20) (max (Ex.reg rM).dd 1) ≤ cb B 300 4 := Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
  have h2 : Mtw c * (cb B 8100 3 + 5) + 2 ≤ cb B 9000 4 := by
    have ha : cb B 8100 3 + 5 ≤ cb B 8105 3 := by have := le_cb B 5 3; unfold cb at *; omega
    have hb : Mtw c * (cb B 8100 3 + 5) ≤ (B + 1) * cb B 8105 3 := Nat.mul_le_mul (by unfold Mtw; omega) ha
    have hc' : (B + 1) * cb B 8105 3 = cb B 8105 4 := by unfold cb; rw [Nat.mul_left_comm, Nat.mul_comm (B + 1), ← Nat.pow_succ]
    have hd : 2 ≤ cb B 10 4 := Nat.le_trans (by decide) (le_cb B 10 4)
    unfold cb at *; omega
  have h3 : (6 * σEnd twJ + 2) + ((6 * σE1 twX1 + 2) + (6 * σE2 rFL + 2)) ≤ cb B 200 4 := by
    have e1 : σEnd twJ = Mtw c := by simp [σEnd, setR_other _ _ hONe.1.symm, setR_other _ _ (by decide : twJ ≠ rFL), setR_other _ _ (by decide : twJ ≠ twX1), setR_other _ _ (by decide : twJ ≠ twJC), setR_same]
    have e2 : σE1 twX1 ≤ Mtw c := by
      have : σE1 twX1 = stEnd.1 := by simp [σE1, σEnd, setR_other _ _ (by decide : twX1 ≠ twJ), setR_other _ _ hONe.2.2.1.symm, setR_other _ _ (by decide : twX1 ≠ rFL), setR_same]
      rw [this]; dsimp only [stEnd]; rw [hstProps.1]
      exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_take, List.length_finRange]; unfold Mtw; omega)
    have e3 : σE2 rFL ≤ Mtw c := by
      have : σE2 rFL = stEnd.2.1 := by simp [σE2, σE1, σEnd, setR_other _ _ (by decide : rFL ≠ twX1), setR_other _ _ (by decide : rFL ≠ twJ), setR_other _ _ hONe.2.2.2.1.symm, setR_same]
      rw [this]; dsimp only [stEnd]; rw [hstProps.2.1]
      exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_take, List.length_finRange]; unfold Mtw; omega)
    have hMleB : Mtw c ≤ B := by unfold Mtw; omega
    have hsum : (6 * σEnd twJ + 2) + ((6 * σE1 twX1 + 2) + (6 * σE2 rFL + 2)) ≤ 18 * B + 6 := by omega
    exact Nat.le_trans hsum (Nat.le_trans (cb_lin 18 6 (Nat.le_refl B))
      (Nat.le_trans (cb_c (c' := 200) (by decide)) (cb_d (d' := 4) (by decide))))
  unfold cb at *; omega

/-! ### 3f. Address Expressions & Merge Stage Emitter (`twCalcTabAddr`, `twEmitMergeCell`, `twEmitMergeStage`) -/

private def eTwStepBase : Ex NR := .add (.const 2) (.mul (.reg twT) (.reg cwSTRIDE))
private def eTwMergeBase : Ex NR := .add eTwStepBase (.mul (.reg cwCELLS) (.reg cwISCR))
private def eTwGateScr : Ex NR := .add eTwMergeBase (.reg cwTBYTES)
private def eTwGateBase : Ex NR := .add eTwGateScr (.mul (.reg cwCELLS) (.reg cwGSCR))
private def eTwTraceScr : Ex NR := .add eTwGateBase (.reg cwTBYTES)
private def eTwTabBase (rS : Rg) : Ex NR :=
  .sub (.add (.const 2) (.mul (.add (.reg rS) (.const 1)) (.reg cwSTRIDE))) (.reg cwTBYTES)
private def eTwCellOff (rA rB : Rg) : Ex NR :=
  .mul (.add (.mul (.reg rA) (.reg cwD)) (.reg rB)) (.reg cwB)
private def eTwMergeCb : Ex NR :=
  .add eTwStepBase (.mul (.add (.mul (.reg twA) (.reg cwD)) (.reg twB)) (.reg cwISCR))
private def eTwMergeDst : Ex NR :=
  .add eTwMergeBase (eTwCellOff twA twB)

private theorem twTabBase_eq_sub {n : Nat} (c : QuantumCircuit n) (s : Nat) :
    twTabBase c s = 2 + (s + 1) * STEPtw c - TBYTEStw c := by
  unfold twTabBase twTraceScr twGateBase twGateScr twMergeBase twMergeScr twStepBase STEPtw
  rw [Nat.add_mul, Nat.one_mul]; omega

/-- Compute `twTabBase c (σ rP) + twCellOff c (projBits (outBagAt c (σ rP)) W (σ twA)) (projBits (outBagAt c (σ rP)) W (σ twB))`
    into `rOut`, using `rT1, rT2` (start & end at 0) and `twJ, twJC, twX1, rFL, cwQ1..cwQ5`. -/
def twCalcTabAddr (rP rT1 rT2 rOut : Rg) : ArrStmt NR :=
  .seq (twProjBits rP twA rT1)
    (.seq (twProjBits rP twB rT2)
      (.seq (.base (setE rOut (.add (eTwTabBase rP) (eTwCellOff rT1 rT2))))
        (.base (.seq (clear rT1) (clear rT2)))))

private theorem twCalcTabAddr_spec {n : Nat} (c : QuantumCircuit n) (B : Nat) (rP rT1 rT2 rOut : Rg)
    (hP : rP ∉ scratch) (hT1ge : 40 ≤ rT1.val) (hT2ge : 40 ≤ rT2.val) (hO : rOut ∉ scratch)
    (hPNe : rP ≠ twJ ∧ rP ≠ twJC ∧ rP ≠ twX1 ∧ rP ≠ rFL ∧
            rP ≠ cwQ1 ∧ rP ≠ cwQ2 ∧ rP ≠ cwQ3 ∧ rP ≠ cwQ4 ∧ rP ≠ cwQ5 ∧
            rP ≠ rT1 ∧ rP ≠ rT2 ∧ rP ≠ rOut)
    (hT1Ne : rT1 ≠ twJ ∧ rT1 ≠ twJC ∧ rT1 ≠ twX1 ∧ rT1 ≠ rFL ∧
             rT1 ≠ cwQ1 ∧ rT1 ≠ cwQ2 ∧ rT1 ≠ cwQ3 ∧ rT1 ≠ cwQ4 ∧ rT1 ≠ cwQ5 ∧
             rT1 ≠ twT ∧ rT1 ≠ twA ∧ rT1 ≠ twB ∧ rT1 ≠ rT2 ∧ rT1 ≠ rOut)
    (hT2Ne : rT2 ≠ twJ ∧ rT2 ≠ twJC ∧ rT2 ≠ twX1 ∧ rT2 ≠ rFL ∧
             rT2 ≠ cwQ1 ∧ rT2 ≠ cwQ2 ∧ rT2 ≠ cwQ3 ∧ rT2 ≠ cwQ4 ∧ rT2 ≠ cwQ5 ∧
             rT2 ≠ twT ∧ rT2 ≠ twA ∧ rT2 ≠ twB ∧ rT2 ≠ rOut)
    (σ : Regs NR) (p : Nat) (A : Arrs) (hc : Clean σ)
    (hOwn : OwnerArr c (Ltw c) A)
    (hG : σ rM = Mtw c ∧ σ cwL = Ltw c ∧ σ cwB = Btw c ∧ σ cwD = Dtw c ∧
          σ cwTBYTES = TBYTEStw c ∧ σ cwSTRIDE = STEPtw c)
    (hZ : σ twJ = 0 ∧ σ twJC = 0 ∧ σ twX1 = 0 ∧ σ rFL = 0 ∧
          σ cwQ1 = 0 ∧ σ cwQ2 = 0 ∧ σ cwQ3 = 0 ∧ σ cwQ4 = 0 ∧ σ cwQ5 = 0 ∧
          σ rT1 = 0 ∧ σ rT2 = 0 ∧ σ rOut = 0)
    (ht : σ twT < Ltw c) (hs : σ rP < Ltw c)
    (hSub : ∀ u : Fin (n + c.ancillas), u ∈ outBagAt c (σ rP) → u ∈ workBagAt c (σ twT))
    (hAB : σ twA < Dtw c ∧ σ twB < Dtw c)
    (hB : 20 * (Wtw c + STEPtw c + Dtw c + n + c.ancillas + (Ltw c + 1) * Mtw c * (Ltw c + 1) + 20) ≤ B) :
    let pa := projBits (outBagAt c (σ rP)) (workBagAt c (σ twT)) (σ twA)
    let pb := projBits (outBagAt c (σ rP)) (workBagAt c (σ twT)) (σ twB)
    ArrRuns (encodeQuantumCircuit c) (twCalcTabAddr rP rT1 rT2 rOut) σ p A
      (setR σ rOut (twTabBase c (σ rP) + twCellOff c pa pb)) p A (cb B 25000 4) [] := by
  intro pa pb
  let w := encodeQuantumCircuit c
  have hT1 : rT1 ∉ scratch := fun h => by
    have hlt : rT1.val < 40 := by
      rcases (show rT1 = 20 ∨ rT1 = 21 ∨ rT1 = 22 ∨ rT1 = 23 ∨ rT1 = 24 ∨ rT1 = 25 ∨ rT1 = 26 ∨ rT1 = 27 ∨ rT1 = 28 ∨ rT1 = 29 ∨
                   rT1 = 30 ∨ rT1 = 31 ∨ rT1 = 32 ∨ rT1 = 33 ∨ rT1 = 34 ∨ rT1 = 35 ∨ rT1 = 36 ∨ rT1 = 37 ∨ rT1 = 38 ∨ rT1 = 39 by
        simpa [scratch] using h) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    omega
  have hT2 : rT2 ∉ scratch := fun h => by
    have hlt : rT2.val < 40 := by
      rcases (show rT2 = 20 ∨ rT2 = 21 ∨ rT2 = 22 ∨ rT2 = 23 ∨ rT2 = 24 ∨ rT2 = 25 ∨ rT2 = 26 ∨ rT2 = 27 ∨ rT2 = 28 ∨ rT2 = 29 ∨
                   rT2 = 30 ∨ rT2 = 31 ∨ rT2 = 32 ∨ rT2 = 33 ∨ rT2 = 34 ∨ rT2 = 35 ∨ rT2 = 36 ∨ rT2 = 37 ∨ rT2 = 38 ∨ rT2 = 39 by
        simpa [scratch] using h) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    omega
  have hT1neG : ∀ g : Rg, g.val < 20 → rT1 ≠ g := fun g hg he => by rw [he] at hT1ge; omega
  have hT2neG : ∀ g : Rg, g.val < 20 → rT2 ≠ g := fun g hg he => by rw [he] at hT2ge; omega
  have h1 := twProjBits_spec c B rP twA rT1 hP (by decide) hT1
    ⟨hPNe.1, hPNe.2.1, hPNe.2.2.1, hPNe.2.2.2.1, hPNe.2.2.2.2.1, hPNe.2.2.2.2.2.1,
     hPNe.2.2.2.2.2.2.1, hPNe.2.2.2.2.2.2.2.1, hPNe.2.2.2.2.2.2.2.2.1, hPNe.2.2.2.2.2.2.2.2.2.1⟩
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, hT1Ne.2.2.2.2.2.2.2.2.2.2.1.symm⟩
    ⟨hT1Ne.1, hT1Ne.2.1, hT1Ne.2.2.1, hT1Ne.2.2.2.1, hT1Ne.2.2.2.2.1, hT1Ne.2.2.2.2.2.1,
     hT1Ne.2.2.2.2.2.2.1, hT1Ne.2.2.2.2.2.2.2.1, hT1Ne.2.2.2.2.2.2.2.2.1,
     hT1Ne.2.2.2.2.2.2.2.2.2.1, hT1neG rM (by decide), hT1neG cwL (by decide)⟩
    σ p A hc hOwn hG.1 hG.2.1
    ⟨hZ.1, hZ.2.1, hZ.2.2.1, hZ.2.2.2.1, hZ.2.2.2.2.2.2.2.2.2.1, hZ.2.2.2.2.1, hZ.2.2.2.2.2.1,
     hZ.2.2.2.2.2.2.1, hZ.2.2.2.2.2.2.2.1, hZ.2.2.2.2.2.2.2.2.1⟩
    ht hs hSub (by omega) (by omega)
  let σ1 := setR σ rT1 pa
  have hc1 : Clean σ1 := hc.setR _ hT1 _
  have h2 := twProjBits_spec c B rP twB rT2 hP (by decide) hT2
    ⟨hPNe.1, hPNe.2.1, hPNe.2.2.1, hPNe.2.2.2.1, hPNe.2.2.2.2.1, hPNe.2.2.2.2.2.1,
     hPNe.2.2.2.2.2.2.1, hPNe.2.2.2.2.2.2.2.1, hPNe.2.2.2.2.2.2.2.2.1, hPNe.2.2.2.2.2.2.2.2.2.2.1⟩
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, hT2Ne.2.2.2.2.2.2.2.2.2.2.2.1.symm⟩
    ⟨hT2Ne.1, hT2Ne.2.1, hT2Ne.2.2.1, hT2Ne.2.2.2.1, hT2Ne.2.2.2.2.1, hT2Ne.2.2.2.2.2.1,
     hT2Ne.2.2.2.2.2.2.1, hT2Ne.2.2.2.2.2.2.2.1, hT2Ne.2.2.2.2.2.2.2.2.1,
     hT2Ne.2.2.2.2.2.2.2.2.2.1, hT2neG rM (by decide), hT2neG cwL (by decide)⟩
    σ1 p A hc1 hOwn
    (by simp [σ1, setR_other _ _ (hT1neG rM (by decide)).symm, hG.1])
    (by simp [σ1, setR_other _ _ (hT1neG cwL (by decide)).symm, hG.2.1])
    ⟨by simp [σ1, setR_other _ _ hT1Ne.1.symm, hZ.1],
     by simp [σ1, setR_other _ _ hT1Ne.2.1.symm, hZ.2.1],
     by simp [σ1, setR_other _ _ hT1Ne.2.2.1.symm, hZ.2.2.1],
     by simp [σ1, setR_other _ _ hT1Ne.2.2.2.1.symm, hZ.2.2.2.1],
     by simp [σ1, setR_other _ _ hT1Ne.2.2.2.2.2.2.2.2.2.2.2.2.1.symm, hZ.2.2.2.2.2.2.2.2.2.2.1],
     by simp [σ1, setR_other _ _ hT1Ne.2.2.2.2.1.symm, hZ.2.2.2.2.1],
     by simp [σ1, setR_other _ _ hT1Ne.2.2.2.2.2.1.symm, hZ.2.2.2.2.2.1],
     by simp [σ1, setR_other _ _ hT1Ne.2.2.2.2.2.2.1.symm, hZ.2.2.2.2.2.2.1],
     by simp [σ1, setR_other _ _ hT1Ne.2.2.2.2.2.2.2.1.symm, hZ.2.2.2.2.2.2.2.1],
     by simp [σ1, setR_other _ _ hT1Ne.2.2.2.2.2.2.2.2.1.symm, hZ.2.2.2.2.2.2.2.2.1]⟩
    (by simp [σ1, setR_other _ _ hT1Ne.2.2.2.2.2.2.2.2.2.1.symm, ht])
    (by simp [σ1, setR_other _ _ hPNe.2.2.2.2.2.2.2.2.2.1, hs])
    (by simp [σ1, setR_other _ _ hPNe.2.2.2.2.2.2.2.2.2.1, setR_other _ _ hT1Ne.2.2.2.2.2.2.2.2.2.1.symm]; exact hSub)
    (by simp [σ1, setR_other _ _ hT1Ne.2.2.2.2.2.2.2.2.2.2.2.1.symm]; omega)
    (by omega)
  have hσ1P : σ1 rP = σ rP := by simp [σ1, setR_other _ _ hPNe.2.2.2.2.2.2.2.2.2.1]
  have hσ1T : σ1 twT = σ twT := by simp [σ1, setR_other _ _ hT1Ne.2.2.2.2.2.2.2.2.2.1.symm]
  have hσ1B : σ1 twB = σ twB := by simp [σ1, setR_other _ _ hT1Ne.2.2.2.2.2.2.2.2.2.2.2.1.symm]
  rw [hσ1P, hσ1T, hσ1B] at h2
  let σ2 := setR σ1 rT2 pb
  have hc2 : Clean σ2 := hc1.setR _ hT2 _
  have hGood : Good (.add (eTwTabBase rP) (eTwCellOff rT1 rT2)) := by
    refine ⟨?_, by simp [eTwTabBase, eTwCellOff, Ex.need]⟩
    intro r hr
    simp only [eTwTabBase, eTwCellOff, Ex.regs, List.mem_append, List.mem_singleton, List.not_mem_nil] at hr
    rcases hr with ((h | ((rfl | h) | rfl)) | rfl) | (((rfl | rfl) | rfl) | rfl)
    · cases h
    · exact hP
    · cases h
    · decide
    · decide
    · exact hT1
    · decide
    · exact hT2
    · decide
  have hpaLt : pa < Dtw c :=
    Nat.lt_of_lt_of_le (CutwidthCore.projBits_lt _ _ _) (Nat.pow_le_pow_right (by decide) (outBagAt_le_treewidth c hs))
  have hpbLt : pb < Dtw c :=
    Nat.lt_of_lt_of_le (CutwidthCore.projBits_lt _ _ _) (Nat.pow_le_pow_right (by decide) (outBagAt_le_treewidth c hs))
  have hOffLe : twCellOff c pa pb < TBYTEStw c := by
    unfold twCellOff TBYTEStw CELLStw
    have hBpos : 0 < Btw c := by unfold Btw; omega
    have : pa * Dtw c + pb < Dtw c * Dtw c := by
      have h1 : (pa + 1) * Dtw c ≤ Dtw c * Dtw c := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    exact Nat.mul_lt_mul_of_pos_right this hBpos
  have hStepLeW : 2 + (σ rP + 1) * STEPtw c ≤ Wtw c := by
    have h1 : (σ rP + 1) * STEPtw c ≤ Ltw c * STEPtw c := Nat.mul_le_mul_right _ (by omega)
    have h2 : twFinalBase c ≤ Wtw c := by
      unfold Wtw Atw OUTtw twDiffCarry twDiffBase twThrBase twT3Carry twT3Base twT2Carry twT2Base; omega
    unfold twFinalBase twStepBase at h2; omega
  have hTBle : TBYTEStw c ≤ STEPtw c := by unfold STEPtw; omega
  have hσ2P : σ2 rP = σ rP := by simp [σ2, σ1, setR_other _ _ hPNe.2.2.2.2.2.2.2.2.2.2.1, setR_other _ _ hPNe.2.2.2.2.2.2.2.2.2.1]
  have hσ2T1 : σ2 rT1 = pa := by simp [σ2, σ1, setR_other _ _ hT1Ne.2.2.2.2.2.2.2.2.2.2.2.2.1, setR_same]
  have hσ2T2 : σ2 rT2 = pb := setR_same _ _ _
  have hσ2STR : σ2 cwSTRIDE = STEPtw c := by simp [σ2, σ1, setR_other _ _ (hT2neG cwSTRIDE (by decide)).symm, setR_other _ _ (hT1neG cwSTRIDE (by decide)).symm, hG.2.2.2.2.2]
  have hσ2TB : σ2 cwTBYTES = TBYTEStw c := by simp [σ2, σ1, setR_other _ _ (hT2neG cwTBYTES (by decide)).symm, setR_other _ _ (hT1neG cwTBYTES (by decide)).symm, hG.2.2.2.2.1]
  have hσ2D : σ2 cwD = Dtw c := by simp [σ2, σ1, setR_other _ _ (hT2neG cwD (by decide)).symm, setR_other _ _ (hT1neG cwD (by decide)).symm, hG.2.2.2.1]
  have hσ2B : σ2 cwB = Btw c := by simp [σ2, σ1, setR_other _ _ (hT2neG cwB (by decide)).symm, setR_other _ _ (hT1neG cwB (by decide)).symm, hG.2.2.1]
  have hAllLe : (Ex.add (eTwTabBase rP) (eTwCellOff rT1 rT2)).AllLe σ2 B := by
    simp only [eTwTabBase, eTwCellOff, Ex.AllLe, Ex.eval, hσ2P, hσ2T1, hσ2T2, hσ2STR, hσ2TB, hσ2D, hσ2B]
    have hD1 : 1 ≤ Dtw c := Nat.one_le_pow _ _ (by decide)
    have hB1 : 1 ≤ Btw c := by unfold Btw; omega
    have hpaD : pa * Dtw c + pb ≤ Dtw c * Dtw c := by
      have h1 : (pa + 1) * Dtw c ≤ Dtw c * Dtw c := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    have hDD : Dtw c * Dtw c ≤ TBYTEStw c := by
      unfold TBYTEStw CELLStw; exact Nat.le_mul_of_pos_right _ hB1
    have hB_le : Btw c ≤ TBYTEStw c := by
      unfold TBYTEStw CELLStw; exact Nat.le_mul_of_pos_left _ (Nat.mul_pos hD1 hD1)
    have hP_le : σ rP + 1 ≤ B := by
      have : Ltw c ≤ (Ltw c + 1) * Mtw c * (Ltw c + 1) := by
        have hM1 : 1 ≤ Mtw c := by have := c.output.isLt; unfold Mtw; omega
        have : Ltw c + 1 ≤ (Ltw c + 1) * Mtw c := Nat.le_mul_of_pos_right _ hM1
        have : (Ltw c + 1) * Mtw c ≤ (Ltw c + 1) * Mtw c * (Ltw c + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
        omega
      omega
    have hOffEq : (pa * Dtw c + pb) * Btw c = twCellOff c pa pb := rfl
    omega
  have hSet := ArrRuns.of_base A (setE_spec (w := w) B rOut hO
    (Ex.add (eTwTabBase rP) (eTwCellOff rT1 rT2)) hGood σ2 p hc2 hAllLe
    (by simp [σ2, σ1, setR_other _ _ hT2Ne.2.2.2.2.2.2.2.2.2.2.2.2.symm,
              setR_other _ _ hT1Ne.2.2.2.2.2.2.2.2.2.2.2.2.2.symm, hZ.2.2.2.2.2.2.2.2.2.2.2]))
  have hEval : Ex.eval σ2 (Ex.add (eTwTabBase rP) (eTwCellOff rT1 rT2)) =
      twTabBase c (σ rP) + twCellOff c pa pb := by
    simp only [eTwTabBase, eTwCellOff, Ex.eval, hσ2P, hσ2T1, hσ2T2, hσ2STR, hσ2TB, hσ2D, hσ2B]
    rw [twTabBase_eq_sub]; rfl
  rw [hEval] at hSet
  let σ3 := setR σ2 rOut (twTabBase c (σ rP) + twCellOff c pa pb)
  have hCl1 := clear_spec (w := w) rT1 σ3 p
  have hCl2 := clear_spec (w := w) rT2 (setR σ3 rT1 0) p
  have hFin : setR (setR σ3 rT1 0) rT2 0 = setR σ rOut (twTabBase c (σ rP) + twCellOff c pa pb) := by
    funext r
    by_cases hr1 : r = rT2; · subst hr1; simp [setR_same, setR_other _ _ hT2Ne.2.2.2.2.2.2.2.2.2.2.2.2, hZ.2.2.2.2.2.2.2.2.2.2.1]
    by_cases hr2 : r = rT1; · subst hr2; simp [setR_other _ _ hr1, setR_same, setR_other _ _ hT1Ne.2.2.2.2.2.2.2.2.2.2.2.2.2, hZ.2.2.2.2.2.2.2.2.2.1]
    by_cases hr3 : r = rOut; · subst hr3; simp [σ3, setR_other _ _ hr1, setR_other _ _ hr2, setR_same]
    simp [σ3, σ2, σ1, setR_other _ _ hr1, setR_other _ _ hr2, setR_other _ _ hr3]
  rw [hFin] at hCl2
  have hSeq : ArrRuns w (twCalcTabAddr rP rT1 rT2 rOut) σ p A (setR σ rOut (twTabBase c (σ rP) + twCellOff c pa pb)) p A _ [] :=
    ArrRuns.out (h1.seq (h2.seq (hSet.seq (ArrRuns.of_base A (hCl1.seq hCl2))))) (by simp)
  refine hSeq.mono ?_
  have hc1 : cb B ((Ex.add (eTwTabBase rP) (eTwCellOff rT1 rT2)).cc + 20) (max (Ex.add (eTwTabBase rP) (eTwCellOff rT1 rT2)).dd 1) ≤ cb B 2000 4 := Nat.le_trans (cb_c (by simp [eTwTabBase, eTwCellOff, Ex.cc])) (cb_d (by simp [eTwTabBase, eTwCellOff, Ex.dd]))
  have hcl1 : 6 * σ3 rT1 + 2 ≤ cb B 20 4 := by
    have : σ3 rT1 = pa := by simp [σ3, setR_other _ _ hT1Ne.2.2.2.2.2.2.2.2.2.2.2.2.2, hσ2T1]
    rw [this]
    exact Nat.le_trans (show 6 * pa + 2 ≤ 6 * B + 2 by omega)
      (Nat.le_trans (cb_lin 6 2 (Nat.le_refl B)) (Nat.le_trans (cb_c (c' := 20) (by decide)) (cb_d (d' := 4) (by decide))))
  have hcl2 : 6 * (setR σ3 rT1 0) rT2 + 2 ≤ cb B 20 4 := by
    have : (setR σ3 rT1 0) rT2 = pb := by simp [σ3, setR_other _ _ hT1Ne.2.2.2.2.2.2.2.2.2.2.2.2.1.symm, setR_other _ _ hT2Ne.2.2.2.2.2.2.2.2.2.2.2.2, hσ2T2]
    rw [this]
    exact Nat.le_trans (show 6 * pb + 2 ≤ 6 * B + 2 by omega)
      (Nat.le_trans (cb_lin 6 2 (Nat.le_refl B)) (Nat.le_trans (cb_c (c' := 20) (by decide)) (cb_d (d' := 4) (by decide))))
  unfold cb at *; omega

/-! ### 3g. Global Register Invariant & Merge Stage Emitter (`twEmitMergeCond`, `twEmitMergeProd`, `twEmitMergeCell`, `twEmitMergeStage`) -/

private def HasTWG {n : Nat} (c : QuantumCircuit n) (σ : Regs NR) : Prop :=
  Clean σ ∧
  σ rN = n ∧ σ rANC = c.ancillas ∧ σ rOQ = c.output.val ∧ σ rH = Htw c ∧ σ rM = Mtw c ∧
  σ cwL = Ltw c ∧ σ cwB = Btw c ∧ σ cwC = Ctw c ∧ σ cwK = Ktw c ∧ σ cwD = Dtw c ∧
  σ cwCELLS = CELLStw c ∧ σ cwTBYTES = TBYTEStw c ∧ σ cwSTRIDE = STEPtw c ∧
  σ cwA = Atw c ∧ σ rW = Wtw c ∧ σ cwOUT = OUTtw c ∧
  σ cwISCR = MSCRtw c ∧ σ cwGSCR = GSCRtw c ∧ σ cwTSCR = TSCRtw c ∧ σ cwFB = twFinalBase c

private theorem HasTWG_TWG {n : Nat} (c : QuantumCircuit n) : HasTWG c (TWG c) :=
  ⟨TWG_clean c, TWG_N c, TWG_ANC c, TWG_OQ c, TWG_H c, TWG_M c,
   TWG_L c, TWG_B c, TWG_C c, TWG_K c, TWG_D c,
   TWG_CELLS c, TWG_TBYTES c, TWG_STRIDE c, TWG_A c, TWG_W c, TWG_OUT c,
   TWG_ISCR c, TWG_GSCR c, TWG_TSCR c, TWG_FB c⟩

private theorem not_mem_scratch_of_ge40 {r : Rg} (hr : 40 ≤ r.val) : r ∉ scratch := fun h => by
  have hlt : r.val < 40 := by
    rcases (show r = 20 ∨ r = 21 ∨ r = 22 ∨ r = 23 ∨ r = 24 ∨ r = 25 ∨ r = 26 ∨ r = 27 ∨ r = 28 ∨ r = 29 ∨
                 r = 30 ∨ r = 31 ∨ r = 32 ∨ r = 33 ∨ r = 34 ∨ r = 35 ∨ r = 36 ∨ r = 37 ∨ r = 38 ∨ r = 39 by
      simpa [scratch] using h) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  omega

private theorem HasTWG.setR {n : Nat} {c : QuantumCircuit n} {σ : Regs NR} (h : HasTWG c σ)
    (r : Rg) (hr : 40 ≤ r.val) (v : Nat) : HasTWG c (RM.setR σ r v) := by
  have hne : ∀ g : Rg, g.val < 20 → g ≠ r := fun g hg he => by rw [← he] at hr; omega
  exact ⟨h.1.setR r (not_mem_scratch_of_ge40 hr) v,
    by rw [setR_other _ _ (hne rN (by decide))]; exact h.2.1,
    by rw [setR_other _ _ (hne rANC (by decide))]; exact h.2.2.1,
    by rw [setR_other _ _ (hne rOQ (by decide))]; exact h.2.2.2.1,
    by rw [setR_other _ _ (hne rH (by decide))]; exact h.2.2.2.2.1,
    by rw [setR_other _ _ (hne rM (by decide))]; exact h.2.2.2.2.2.1,
    by rw [setR_other _ _ (hne cwL (by decide))]; exact h.2.2.2.2.2.2.1,
    by rw [setR_other _ _ (hne cwB (by decide))]; exact h.2.2.2.2.2.2.2.1,
    by rw [setR_other _ _ (hne cwC (by decide))]; exact h.2.2.2.2.2.2.2.2.1,
    by rw [setR_other _ _ (hne cwK (by decide))]; exact h.2.2.2.2.2.2.2.2.2.1,
    by rw [setR_other _ _ (hne cwD (by decide))]; exact h.2.2.2.2.2.2.2.2.2.2.1,
    by rw [setR_other _ _ (hne cwCELLS (by decide))]; exact h.2.2.2.2.2.2.2.2.2.2.2.1,
    by rw [setR_other _ _ (hne cwTBYTES (by decide))]; exact h.2.2.2.2.2.2.2.2.2.2.2.2.1,
    by rw [setR_other _ _ (hne cwSTRIDE (by decide))]; exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    by rw [setR_other _ _ (hne cwA (by decide))]; exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    by rw [setR_other _ _ (hne rW (by decide))]; exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    by rw [setR_other _ _ (hne cwOUT (by decide))]; exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    by rw [setR_other _ _ (hne cwISCR (by decide))]; exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    by rw [setR_other _ _ (hne cwGSCR (by decide))]; exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    by rw [setR_other _ _ (hne cwTSCR (by decide))]; exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    by rw [setR_other _ _ (hne cwFB (by decide))]; exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
private theorem HasTWG.clean {n : Nat} {c : QuantumCircuit n} {σ : Regs NR} (h : HasTWG c σ) : Clean σ := h.1
private theorem HasTWG.hN {n : Nat} {c : QuantumCircuit n} {σ : Regs NR} (h : HasTWG c σ) : σ rN = n := h.2.1
private theorem HasTWG.hANC {n : Nat} {c : QuantumCircuit n} {σ : Regs NR} (h : HasTWG c σ) : σ rANC = c.ancillas := h.2.2.1
private theorem HasTWG.hOQ {n : Nat} {c : QuantumCircuit n} {σ : Regs NR} (h : HasTWG c σ) : σ rOQ = c.output.val := h.2.2.2.1
private theorem HasTWG.hH {n : Nat} {c : QuantumCircuit n} {σ : Regs NR} (h : HasTWG c σ) : σ rH = Htw c := h.2.2.2.2.1
private theorem HasTWG.hM {n : Nat} {c : QuantumCircuit n} {σ : Regs NR} (h : HasTWG c σ) : σ rM = Mtw c := h.2.2.2.2.2.1
private theorem HasTWG.hL {n : Nat} {c : QuantumCircuit n} {σ : Regs NR} (h : HasTWG c σ) : σ cwL = Ltw c := h.2.2.2.2.2.2.1
private theorem HasTWG.hB {n : Nat} {c : QuantumCircuit n} {σ : Regs NR} (h : HasTWG c σ) : σ cwB = Btw c := h.2.2.2.2.2.2.2.1
private theorem HasTWG.hC {n : Nat} {c : QuantumCircuit n} {σ : Regs NR} (h : HasTWG c σ) : σ cwC = Ctw c := h.2.2.2.2.2.2.2.2.1
private theorem HasTWG.hK {n : Nat} {c : QuantumCircuit n} {σ : Regs NR} (h : HasTWG c σ) : σ cwK = Ktw c := h.2.2.2.2.2.2.2.2.2.1
private theorem HasTWG.hD {n : Nat} {c : QuantumCircuit n} {σ : Regs NR} (h : HasTWG c σ) : σ cwD = Dtw c := h.2.2.2.2.2.2.2.2.2.2.1
private theorem HasTWG.hCELLS {n : Nat} {c : QuantumCircuit n} {σ : Regs NR} (h : HasTWG c σ) : σ cwCELLS = CELLStw c := h.2.2.2.2.2.2.2.2.2.2.2.1
private theorem HasTWG.hTBYTES {n : Nat} {c : QuantumCircuit n} {σ : Regs NR} (h : HasTWG c σ) : σ cwTBYTES = TBYTEStw c := h.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem HasTWG.hSTRIDE {n : Nat} {c : QuantumCircuit n} {σ : Regs NR} (h : HasTWG c σ) : σ cwSTRIDE = STEPtw c := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem HasTWG.hA {n : Nat} {c : QuantumCircuit n} {σ : Regs NR} (h : HasTWG c σ) : σ cwA = Atw c := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem HasTWG.hW {n : Nat} {c : QuantumCircuit n} {σ : Regs NR} (h : HasTWG c σ) : σ rW = Wtw c := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem HasTWG.hOUT {n : Nat} {c : QuantumCircuit n} {σ : Regs NR} (h : HasTWG c σ) : σ cwOUT = OUTtw c := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem HasTWG.hISCR {n : Nat} {c : QuantumCircuit n} {σ : Regs NR} (h : HasTWG c σ) : σ cwISCR = MSCRtw c := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem HasTWG.hGSCR {n : Nat} {c : QuantumCircuit n} {σ : Regs NR} (h : HasTWG c σ) : σ cwGSCR = GSCRtw c := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem HasTWG.hTSCR {n : Nat} {c : QuantumCircuit n} {σ : Regs NR} (h : HasTWG c σ) : σ cwTSCR = TSCRtw c := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem HasTWG.hFB {n : Nat} {c : QuantumCircuit n} {σ : Regs NR} (h : HasTWG c σ) : σ cwFB = twFinalBase c := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem tw_layout_bounds {n : Nat} (c : QuantumCircuit n) :
    1 ≤ Mtw c ∧ 4 ≤ Btw c ∧ 1 ≤ Dtw c ∧ 1 ≤ CELLStw c ∧
    Ktw c ≤ Dtw c ∧ Dtw c ≤ CELLStw c ∧ Btw c ≤ TBYTEStw c ∧
    CELLStw c ≤ TBYTEStw c ∧ Ctw c ≤ GSCRtw c ∧
    MSCRtw c ≤ CELLStw c * MSCRtw c ∧ GSCRtw c ≤ CELLStw c * GSCRtw c ∧ TSCRtw c ≤ CELLStw c * TSCRtw c ∧
    TBYTEStw c ≤ STEPtw c ∧ MULStw c ≤ MSCRtw c ∧
    twFinalBase c ≤ Atw c ∧ Atw c ≤ Wtw c ∧ OUTtw c ≤ Atw c := by
  have hM : 1 ≤ Mtw c := by have := c.output.isLt; unfold Mtw; omega
  have hB : 4 ≤ Btw c := by unfold Btw; omega
  have hD : 1 ≤ Dtw c := Nat.one_le_pow _ _ (by decide)
  have hC : 1 ≤ CELLStw c := by unfold CELLStw; exact Nat.mul_pos hD hD
  have hKD : Ktw c ≤ Dtw c := Nat.le_of_lt Nat.lt_two_pow_self
  have hDC : Dtw c ≤ CELLStw c := by unfold CELLStw; exact Nat.le_mul_of_pos_right _ hD
  have hBT : Btw c ≤ TBYTEStw c := by unfold TBYTEStw; exact Nat.le_mul_of_pos_left _ hC
  have hCT : CELLStw c ≤ TBYTEStw c := by unfold TBYTEStw; exact Nat.le_mul_of_pos_right _ (by omega)
  have hCG : Ctw c ≤ GSCRtw c := by unfold GSCRtw; omega
  have hM1 : MSCRtw c ≤ CELLStw c * MSCRtw c := Nat.le_mul_of_pos_left _ hC
  have hG1 : GSCRtw c ≤ CELLStw c * GSCRtw c := Nat.le_mul_of_pos_left _ hC
  have hT1 : TSCRtw c ≤ CELLStw c * TSCRtw c := Nat.le_mul_of_pos_left _ hC
  have hTS : TBYTEStw c ≤ STEPtw c := by unfold STEPtw; omega
  have hMu : MULStw c ≤ MSCRtw c := by unfold MSCRtw; omega
  have hFA : twFinalBase c ≤ Atw c := by
    unfold Atw OUTtw twDiffCarry twDiffBase twThrBase twT3Carry twT3Base twT2Carry twT2Base; omega
  have hAW : Atw c ≤ Wtw c := by unfold Wtw; omega
  have hOA : OUTtw c ≤ Atw c := by unfold Atw; omega
  exact ⟨hM, hB, hD, hC, hKD, hDC, hBT, hCT, hCG, hM1, hG1, hT1, hTS, hMu, hFA, hAW, hOA⟩

private def eTwCIn : Ex NR := .add (.reg rG1) (.mul (.const 2) (.reg twX1))
private def eTwNX  : Ex NR := .add (.add (.reg rG1) (.mul (.const 2) (.reg twX1))) (.const 1)
private def eTwCOut : Ex NR := .add (.add (.reg rG1) (.mul (.const 2) (.reg twX1))) (.const 2)
private def eTwInW : Ex NR := .add (.reg cwA) (.sub (.reg twJ) (.reg rANC))

private def twCondWireNG {n : Nat} (c : QuantumCircuit n) (t a b cb : Nat) (w : Fin (n + c.ancillas)) (j : Nat) : List NG :=
  let cIn := cb + 2 * j
  let nx := cb + 2 * j + 1
  let cOut := cb + 2 * (j + 1)
  if (ownerAt c t w).isSome then copyG cIn cOut
  else if w.val < c.ancillas then
    if !(a.testBit j) && !(b.testBit j) then copyG cIn cOut else []
  else
    if a.testBit j != b.testBit j then []
    else if a.testBit j then
      andG cIn (Atw c + (w.val - c.ancillas)) cOut
    else
      notG nx ++ copyG (Atw c + (w.val - c.ancillas)) nx ++ andG cIn nx cOut

private theorem twCondLoop_eq_scan {n : Nat} (c : QuantumCircuit n) {t : Nat} (ht : t < Ltw c) (a b cb : Nat) :
    ((List.range (Mtw c)).flatMap fun k =>
      if h : k < n + c.ancillas then
        let u : Fin (n + c.ancillas) := ⟨k, h⟩
        if u ∈ workBagAt c t then
          twCondWireNG c t a b cb u
            (((List.finRange (n + c.ancillas)).take k).filter (fun v => decide (v ∈ workBagAt c t))).length
        else []
      else []) =
    (List.range (workBagAt c t).length).flatMap fun j =>
      match (workBagAt c t)[j]? with
      | none => []
      | some w => twCondWireNG c t a b cb w j := by
  let pW : Fin (n + c.ancillas) → Bool := fun u => decide (u ∈ workBagAt c t)
  have hW_eq : (List.finRange (n + c.ancillas)).filter pW = workBagAt c t := by
    have hget : c.gates[t]? = some c.gates[t] := List.getElem?_eq_getElem ht
    have hfun : pW = stepWorkPred (ownerAt c t) c.gates[t] := by
      funext u; simp [pW, workBagAt, hget, stepWorkBag, List.mem_finRange]
    rw [hfun]; simp [workBagAt, hget, stepWorkBag]
  have hgen : ∀ k ≤ n + c.ancillas,
      let L := ((List.finRange (n + c.ancillas)).take k).filter pW
      ((List.range k).flatMap fun i =>
        if h : i < n + c.ancillas then
          let u : Fin (n + c.ancillas) := ⟨i, h⟩
          if u ∈ workBagAt c t then
            twCondWireNG c t a b cb u (((List.finRange (n + c.ancillas)).take i).filter pW).length
          else []
        else []) =
      (List.range L.length).flatMap fun j =>
        match L[j]? with
        | none => []
        | some w => twCondWireNG c t a b cb w j := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hkm : k < n + c.ancillas := by omega
      let u : Fin (n + c.ancillas) := ⟨k, hkm⟩
      have htake : (List.finRange (n + c.ancillas)).take (k + 1) =
          (List.finRange (n + c.ancillas)).take k ++ [u] := twFinRange_take_succ hkm
      let L0 := ((List.finRange (n + c.ancillas)).take k).filter pW
      rw [List.range_succ, List.flatMap_append, ih (by omega)]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hkm, ↓reduceDIte]
      by_cases hu : u ∈ workBagAt c t
      · have hpu : pW u = true := by simp [pW, hu]
        have hL1 : ((List.finRange (n + c.ancillas)).take (k + 1)).filter pW = L0 ++ [u] := by
          rw [htake, List.filter_append]; simp [L0, hpu]
        dsimp only [u] at hu; simp only [hu, ↓reduceIte]; rw [hL1]
        simp only [List.length_append, List.length_singleton, List.range_succ, List.flatMap_append,
          List.flatMap_cons, List.flatMap_nil, List.append_nil]
        congr 1
        · have hfm : ∀ (l : List Nat) (f g : Nat → List NG), (∀ x ∈ l, f x = g x) → l.flatMap f = l.flatMap g := by
            intro l; induction l with | nil => intros; rfl | cons x xs ihl => intro f g h; simp [h x (List.mem_cons_self ..), ihl f g (fun y hy => h y (List.mem_cons_of_mem _ hy))]
          exact hfm _ _ _ (fun j hj => by simp only [List.mem_range] at hj; rw [List.getElem?_append_left hj])
        · rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
      · have hpu : pW u = false := by simp [pW, hu]
        have hL1 : ((List.finRange (n + c.ancillas)).take (k + 1)).filter pW = L0 := by
          rw [htake, List.filter_append]; simp [L0, hpu]
        dsimp only [u] at hu; simp only [hu, ↓reduceIte]; rw [hL1, List.append_nil]
  have hM := hgen (n + c.ancillas) (Nat.le_refl _)
  have htm : (List.finRange (n + c.ancillas)).take (n + c.ancillas) = List.finRange (n + c.ancillas) := by
    rw [List.take_of_length_le]; simp
  rw [htm, hW_eq] at hM
  exact hM

/-- Emit `notG cb ++ condLoop` of `twMergeCellNG c t a b`, using `twJ, twJC, twX1, rFL, rG1, rG2, cwQ1..cwQ5`
    (all start & end at 0). -/
def twEmitMergeCond : ArrStmt NR :=
  .seq (.base (.seq (setE rG1 eTwMergeCb) (.seq (notM (.reg rG1)) (setE twJC (.reg rM)))))
    (.seq (.whileDec twJC
      (.seq
        (twTestBitEx 0
          (.add (.mul (.add (.mul (.reg twT) (.reg rM)) (.reg twJ)) (.add (.reg cwL) (.const 1))) (.reg cwL))
          (.seq (twLookupOwner twT twJ rFL)
            (.seq (.base (ifE (.reg rFL)
              (.seq (cwExtractBit twA twX1 cwQ1)
                (.seq (cwExtractBit twB twX1 rG2)
                  (.seq (ifE (.sub (.reg rANC) (.reg twJ))
                    (ifE (cwDiff cwQ1 rG2)
                      (ifE (.reg cwQ1)
                        (.seq (notM eTwNX) (.seq (copyM eTwInW eTwNX) (andM eTwCIn eTwNX eTwCOut)))
                        (andM eTwCIn eTwInW eTwCOut))
                      .skip)
                    (ifE (.add (.reg cwQ1) (.reg rG2)) (copyM eTwCIn eTwCOut) .skip))
                    (.seq (clear cwQ1) (clear rG2)))))
              (.seq (copyM eTwCIn eTwCOut) (clear rFL))))
              (.base (.inc twX1))))
          (.base .skip))
        (.base (.inc twJ))))
      (.base (.seq (clear twJ) (.seq (clear twX1) (clear rG1)))))

private theorem twEmitMergeCond_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (σ : Regs NR) (p : Nat) (A : Arrs)
    (hG : HasTWG c σ) (hOwn : OwnerArr c (Ltw c) A)
    (hZ : σ twJ = 0 ∧ σ twJC = 0 ∧ σ twX1 = 0 ∧ σ rFL = 0 ∧ σ rG1 = 0 ∧ σ rG2 = 0 ∧
          σ cwQ1 = 0 ∧ σ cwQ2 = 0 ∧ σ cwQ3 = 0 ∧ σ cwQ4 = 0 ∧ σ cwQ5 = 0)
    (ht : σ twT < Ltw c) (ha : σ twA < Dtw c) (hb : σ twB < Dtw c)
    (hB : 30 * (Wtw c + STEPtw c + Dtw c + n + c.ancillas + (Ltw c + 1) * Mtw c * (Ltw c + 1) + 100) ≤ B) :
    let t := σ twT
    let a := σ twA
    let b := σ twB
    let cbW := twMergeScr c t + (a * Dtw c + b) * MSCRtw c
    ArrRuns (encodeQuantumCircuit c) twEmitMergeCond σ p A σ p A (cb B 40000 4)
      (E (Wtw c) (notG cbW ++
        ((List.range (workBagAt c t).length).flatMap fun j =>
          match (workBagAt c t)[j]? with
          | none => []
          | some w => twCondWireNG c t a b cbW w j))) := by
  intro t a b cbW
  let w := encodeQuantumCircuit c
  have htB : t < Ltw c := ht
  have haB : a < Dtw c := ha
  have hbB : b < Dtw c := hb
  have hBds := tw_layout_bounds c
  have hLleProd : Ltw c ≤ (Ltw c + 1) * Mtw c * (Ltw c + 1) := by
    have h1 : Ltw c + 1 ≤ (Ltw c + 1) * Mtw c := Nat.le_mul_of_pos_right _ (by omega)
    have h2 : (Ltw c + 1) * Mtw c ≤ (Ltw c + 1) * Mtw c * (Ltw c + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hStepW : twStepBase c t + STEPtw c ≤ Wtw c := by
    have h1 : (t + 1) * STEPtw c ≤ Ltw c * STEPtw c := Nat.mul_le_mul_right _ (by omega)
    have h2 : twFinalBase c ≤ Wtw c := Nat.le_trans hBds.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hBds.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    unfold twFinalBase at h2; unfold twStepBase at h2 ⊢
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have habC : a * Dtw c + b < CELLStw c := by
    unfold CELLStw
    have h1 : (a + 1) * Dtw c ≤ Dtw c * Dtw c := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hcbM : cbW + MSCRtw c ≤ twStepBase c t + CELLStw c * MSCRtw c := by
    dsimp only [cbW, twMergeScr]
    have h1 : (a * Dtw c + b + 1) * MSCRtw c ≤ CELLStw c * MSCRtw c := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hcbW : cbW + MSCRtw c ≤ Wtw c := by
    have : CELLStw c * MSCRtw c ≤ STEPtw c := by unfold STEPtw; omega
    omega
  have hKtw_ge_W : (workBagAt c t).length ≤ Ktw c := workBagAt_le_treewidth c ht
  have hMleB : Mtw c ≤ B := by unfold Mtw; omega
  have hLleB : Ltw c ≤ (Ltw c + 1) * Mtw c * (Ltw c + 1) :=
    Nat.le_trans (Nat.le_succ _) (Nat.le_trans (Nat.le_mul_of_pos_right _ hBds.1) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
  have hSetG1 := setE_spec (w := w) B rG1 (by decide) eTwMergeCb (by decide) σ p hG.1
    (by simp only [eTwMergeCb, eTwStepBase, Ex.AllLe, Ex.eval, hG.2.2.2.2.2.2.2.2.2.2.1,
          hG.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        have : t * STEPtw c ≤ Wtw c := by unfold twStepBase at hStepW; omega
        have : a * Dtw c ≤ CELLStw c := by omega
        have : (a * Dtw c + b) * MSCRtw c ≤ CELLStw c * MSCRtw c := Nat.mul_le_mul_right _ (by omega)
        have : CELLStw c * MSCRtw c ≤ STEPtw c := by unfold STEPtw; omega
        rw [show σ twA = a from rfl, show σ twB = b from rfl, show σ twT = t from rfl]; omega)
    (by rw [hZ.2.2.2.2.1]; exact Nat.zero_le _)
  have hEvCb : Ex.eval σ eTwMergeCb = cbW := by
    simp [eTwMergeCb, eTwStepBase, Ex.eval, hG.2.2.2.2.2.2.2.2.2.2.1,
      hG.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, cbW, twMergeScr, twStepBase, t, a, b]
  rw [hEvCb] at hSetG1
  let σ0 := setR σ rG1 cbW
  have hG0 : HasTWG c σ0 := hG.setR rG1 (by decide) cbW
  have hNot := notM_spec (w := w) B (.reg rG1) (by decide) σ0 p hG0.1
    (by simp [Ex.AllLe, σ0, setR_same]; omega)
    (by simp [Ex.eval, σ0, setR_same, hG0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; omega)
  simp only [Ex.eval, σ0, setR_same, hG0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hNot
  have hSetJC := setE_spec (w := w) B twJC (by decide) (.reg rM) (by decide) σ0 p hG0.1
    (by simp [Ex.AllLe, hG0.2.2.2.2.2.1]; omega)
    (by simp [σ0, setR_other _ _ (by decide : twJC ≠ rG1), hZ.2.1])
  have hEvM : Ex.eval σ0 (.reg rM) = Mtw c := hG0.2.2.2.2.2.1
  rw [hEvM] at hSetJC
  have hPre := ArrRuns.of_base A (hSetG1.seq (hNot.seq hSetJC))
  have hIdxLe : ∀ j < Mtw c, twOwnerIdx c t j (Ltw c) ≤ (Ltw c + 1) * Mtw c * (Ltw c + 1) := by
    intro j hj
    unfold twOwnerIdx
    have ha1 : t * Mtw c + j + 1 ≤ (Ltw c + 1) * Mtw c := by
      have h1 := Nat.mul_le_mul_right (Mtw c) (show t ≤ Ltw c by omega)
      have h2 : (Ltw c + 1) * Mtw c = Ltw c * Mtw c + Mtw c := by rw [Nat.add_mul, Nat.one_mul]
      omega
    have hc' : (t * Mtw c + j + 1) * (Ltw c + 1) = (t * Mtw c + j) * (Ltw c + 1) + (Ltw c + 1) := by rw [Nat.add_mul, Nat.one_mul]
    have hd : (t * Mtw c + j + 1) * (Ltw c + 1) ≤ (Ltw c + 1) * Mtw c * (Ltw c + 1) := Nat.mul_le_mul_right _ ha1
    omega
  let prefCnt (k : Nat) : Nat :=
    (((List.finRange (n + c.ancillas)).take k).filter (fun u => decide (u ∈ workBagAt c t))).length
  have hPrefLe : ∀ k ≤ Mtw c, prefCnt k ≤ Ktw c := by
    intro k hk
    have hsp := congrArg (fun l => (l.filter (fun u => decide (u ∈ workBagAt c t))).length)
      (List.take_append_drop k (List.finRange (n + c.ancillas)))
    rw [List.filter_append, List.length_append] at hsp
    have h1 : prefCnt k ≤ ((List.finRange (n + c.ancillas)).filter (fun u => decide (u ∈ workBagAt c t))).length := by
      dsimp only [prefCnt]; omega
    have hW_eq : (List.finRange (n + c.ancillas)).filter (fun u => decide (u ∈ workBagAt c t)) = workBagAt c t := by
      have hget : c.gates[t]? = some c.gates[t] := List.getElem?_eq_getElem ht
      have hfun : (fun u : Fin (n + c.ancillas) => decide (u ∈ workBagAt c t)) = stepWorkPred (ownerAt c t) c.gates[t] := by
        funext u; simp [workBagAt, hget, stepWorkBag, List.mem_finRange]
      rw [hfun]; simp [workBagAt, hget, stepWorkBag]
    rw [hW_eq] at h1; exact Nat.le_trans h1 hKtw_ge_W
  have hLoop : ∀ rem start, start + rem = Mtw c →
      ArrRuns w (.whileDec twJC
        (.seq
          (twTestBitEx 0
            (.add (.mul (.add (.mul (.reg twT) (.reg rM)) (.reg twJ)) (.add (.reg cwL) (.const 1))) (.reg cwL))
            (.seq (twLookupOwner twT twJ rFL)
              (.seq (.base (ifE (.reg rFL)
                (.seq (cwExtractBit twA twX1 cwQ1)
                  (.seq (cwExtractBit twB twX1 rG2)
                    (.seq (ifE (.sub (.reg rANC) (.reg twJ))
                      (ifE (cwDiff cwQ1 rG2)
                        (ifE (.reg cwQ1)
                          (.seq (notM eTwNX) (.seq (copyM eTwInW eTwNX) (andM eTwCIn eTwNX eTwCOut)))
                          (andM eTwCIn eTwInW eTwCOut))
                        .skip)
                      (ifE (.add (.reg cwQ1) (.reg rG2)) (copyM eTwCIn eTwCOut) .skip))
                      (.seq (clear cwQ1) (clear rG2)))))
                (.seq (copyM eTwCIn eTwCOut) (clear rFL))))
                (.base (.inc twX1))))
            (.base .skip))
          (.base (.inc twJ))))
        (setR (setR (setR σ0 twJ start) twJC rem) twX1 (prefCnt start)) p A
        (setR (setR (setR σ0 twJ (start + rem)) twJC 0) twX1 (prefCnt (start + rem))) p A
        (rem * (cb B 32000 3 + 5) + 2)
        (E (Wtw c) ((List.range rem).flatMap fun i =>
          if h : start + i < n + c.ancillas then
            let u : Fin (n + c.ancillas) := ⟨start + i, h⟩
            if u ∈ workBagAt c t then twCondWireNG c t a b cbW u (prefCnt (start + i)) else []
          else [])) := by
    intro rem
    induction rem with
    | zero =>
      intro start _
      simp only [Nat.add_zero, Nat.zero_mul, Nat.zero_add, List.range_zero, List.flatMap_nil, E_nil]
      exact ⟨2, Nat.le_refl _, .whileDecZ (by simp [setR_other _ _ (by decide : twJC ≠ twX1), setR_same])⟩
    | succ rem ih =>
      intro start hsum
      have hstM : start < n + c.ancillas := by unfold Mtw at hsum; omega
      let u : Fin (n + c.ancillas) := ⟨start, hstM⟩
      let j := prefCnt start
      have hjLe : j ≤ Ktw c := hPrefLe start (by omega)
      have hjB : j ≤ B := by have := hBds.2.2.2.2.1; omega
      have hcOutLe : cbW + 2 * j + 2 ≤ Wtw c := by
        have : 2 * (Ktw c + 1) ≤ MSCRtw c := by unfold MSCRtw; omega
        omega
      let ρ := setR (setR (setR σ0 twJ start) twJC rem) twX1 j
      have hGρ : HasTWG c ρ := ((hG0.setR twJ (by decide) start).setR twJC (by decide) rem).setR twX1 (by decide) j
      have hρT : ρ twT = t := by simp [ρ, σ0, setR_other _ _ (by decide : twT ≠ twX1), setR_other _ _ (by decide : twT ≠ twJC), setR_other _ _ (by decide : twT ≠ twJ), setR_other _ _ (by decide : twT ≠ rG1), t]
      have hρJ : ρ twJ = start := by simp [ρ, setR_other _ _ (by decide : twJ ≠ twX1), setR_other _ _ (by decide : twJ ≠ twJC), setR_same]
      have hρX1 : ρ twX1 = j := setR_same _ _ _
      have hρG1 : ρ rG1 = cbW := by simp [ρ, σ0, setR_other _ _ (by decide : rG1 ≠ twX1), setR_other _ _ (by decide : rG1 ≠ twJC), setR_other _ _ (by decide : rG1 ≠ twJ), setR_same]
      have hρG2 : ρ rG2 = 0 := by simp [ρ, σ0, setR_other _ _ (by decide : rG2 ≠ twX1), setR_other _ _ (by decide : rG2 ≠ twJC), setR_other _ _ (by decide : rG2 ≠ twJ), setR_other _ _ (by decide : rG2 ≠ rG1), hZ.2.2.2.2.2.1]
      have hρA : ρ twA = a := by simp [ρ, σ0, setR_other _ _ (by decide : twA ≠ twX1), setR_other _ _ (by decide : twA ≠ twJC), setR_other _ _ (by decide : twA ≠ twJ), setR_other _ _ (by decide : twA ≠ rG1), a]
      have hρB : ρ twB = b := by simp [ρ, σ0, setR_other _ _ (by decide : twB ≠ twX1), setR_other _ _ (by decide : twB ≠ twJC), setR_other _ _ (by decide : twB ≠ twJ), setR_other _ _ (by decide : twB ≠ rG1), b]
      have hρFL : ρ rFL = 0 := by simp [ρ, σ0, setR_other _ _ (by decide : rFL ≠ twX1), setR_other _ _ (by decide : rFL ≠ twJC), setR_other _ _ (by decide : rFL ≠ twJ), setR_other _ _ (by decide : rFL ≠ rG1), hZ.2.2.2.1]
      have hρQ : ρ cwQ1 = 0 ∧ ρ cwQ2 = 0 ∧ ρ cwQ3 = 0 ∧ ρ cwQ4 = 0 ∧ ρ cwQ5 = 0 := by
        refine ⟨by simp [ρ, σ0, setR_other _ _ (by decide : cwQ1 ≠ twX1), setR_other _ _ (by decide : cwQ1 ≠ twJC), setR_other _ _ (by decide : cwQ1 ≠ twJ), setR_other _ _ (by decide : cwQ1 ≠ rG1), hZ.2.2.2.2.2.2.1],
                by simp [ρ, σ0, setR_other _ _ (by decide : cwQ2 ≠ twX1), setR_other _ _ (by decide : cwQ2 ≠ twJC), setR_other _ _ (by decide : cwQ2 ≠ twJ), setR_other _ _ (by decide : cwQ2 ≠ rG1), hZ.2.2.2.2.2.2.2.1],
                by simp [ρ, σ0, setR_other _ _ (by decide : cwQ3 ≠ twX1), setR_other _ _ (by decide : cwQ3 ≠ twJC), setR_other _ _ (by decide : cwQ3 ≠ twJ), setR_other _ _ (by decide : cwQ3 ≠ rG1), hZ.2.2.2.2.2.2.2.2.1],
                by simp [ρ, σ0, setR_other _ _ (by decide : cwQ4 ≠ twX1), setR_other _ _ (by decide : cwQ4 ≠ twJC), setR_other _ _ (by decide : cwQ4 ≠ twJ), setR_other _ _ (by decide : cwQ4 ≠ rG1), hZ.2.2.2.2.2.2.2.2.2.1],
                by simp [ρ, σ0, setR_other _ _ (by decide : cwQ5 ≠ twX1), setR_other _ _ (by decide : cwQ5 ≠ twJC), setR_other _ _ (by decide : cwQ5 ≠ twJ), setR_other _ _ (by decide : cwQ5 ≠ rG1), hZ.2.2.2.2.2.2.2.2.2.2]⟩
      let j1 := prefCnt (start + 1)
      have hj1Eq : j1 = if u ∈ workBagAt c t then j + 1 else j := by
        dsimp only [j1, j, prefCnt]
        rw [twFinRange_take_succ hstM, List.filter_append]
        by_cases hu : u ∈ workBagAt c t <;> simp [u, hu]
      let ρ' := setR (setR (setR σ0 twJ start) twJC rem) twX1 j1
      let eW : Ex NR := .add (.mul (.add (.mul (.reg twT) (.reg rM)) (.reg twJ)) (.add (.reg cwL) (.const 1))) (.reg cwL)
      have hEvW : Ex.eval ρ eW = twOwnerIdx c t start (Ltw c) := by
        simp [eW, Ex.eval, hρT, hGρ.2.2.2.2.2.1, hρJ, hGρ.2.2.2.2.2.2.1, twOwnerIdx]
      have hTest := twTestBitEx_spec B (cb B 30000 3) 0 eW (by decide) _ _ ρ ρ' p p A A
        (E (Wtw c) (if u ∈ workBagAt c t then twCondWireNG c t a b cbW u j else []))
        hGρ.1 hρQ.1
        (by simp only [eW, Ex.AllLe, Ex.eval, hρT, hGρ.2.2.2.2.2.1, hρJ, hGρ.2.2.2.2.2.2.1]
            have h1 := hIdxLe start (by unfold Mtw; exact hstM)
            unfold twOwnerIdx at h1
            have htM : t * Mtw c + start ≤ (t * Mtw c + start) * (Ltw c + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
            have hL1 : Ltw c + 1 ≤ (Ltw c + 1) * Mtw c * (Ltw c + 1) :=
              Nat.le_trans (Nat.le_mul_of_pos_right (Ltw c + 1) hBds.1) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
            have htLe : t * Mtw c ≤ t * Mtw c + start := Nat.le_add_right _ _
            have hMLt : Mtw c = n + c.ancillas := rfl
            omega)
        (by decide)
        (fun hW => by
          rw [hEvW, hOwn.2.1 t ht u] at hW
          have hu : u ∈ workBagAt c t := by simpa [u] using hW
          simp only [hu, ↓reduceIte]
          have hLook := twLookupOwner_spec_row c B (Ltw c) twT twJ rFL (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) ρ p A hGρ.1 hGρ.2.2.2.2.2.1 hGρ.2.2.2.2.2.2.1
            hρQ.2.1 hρQ.2.2.1 hρQ.2.2.2.1 hρFL (by rw [hρT]; omega) (by rw [hρT]; omega)
            (by rw [hρJ]; unfold Mtw; exact hstM)
            (fun s hs => by
              have hFin : (⟨ρ twJ, by rw [hρJ]; exact hstM⟩ : Fin (n + c.ancillas)) = u := Fin.ext hρJ
              rw [hFin, hρT, hρJ]; exact hOwn.1 t (by omega) u s hs)
            (by have hM1 : Mtw c = n + c.ancillas := rfl; omega)
          have hLookEq : ownerEnc (ownerAt c (ρ twT) ⟨ρ twJ, by rw [hρJ]; exact hstM⟩) = ownerEnc (ownerAt c t u) := by
            have hFin : (⟨ρ twJ, by rw [hρJ]; exact hstM⟩ : Fin (n + c.ancillas)) = u := Fin.ext hρJ
            rw [hFin, hρT]
          rw [hLookEq] at hLook
          let ρ1 := setR ρ rFL (ownerEnc (ownerAt c t u))
          have hG1 : HasTWG c ρ1 := hGρ.setR rFL (by decide) _
          have hEvCIn : ∀ τ : Regs NR, τ rG1 = cbW → τ twX1 = j → Ex.eval τ eTwCIn = cbW + 2 * j := fun τ h1 h2 => by simp [eTwCIn, Ex.eval, h1, h2]
          have hEvNX : ∀ τ : Regs NR, τ rG1 = cbW → τ twX1 = j → Ex.eval τ eTwNX = cbW + 2 * j + 1 := fun τ h1 h2 => by simp [eTwNX, Ex.eval, h1, h2]
          have hEvCOut : ∀ τ : Regs NR, τ rG1 = cbW → τ twX1 = j → Ex.eval τ eTwCOut = cbW + 2 * (j + 1) := fun τ h1 h2 => by simp [eTwCOut, Ex.eval, h1, h2]; omega
          have hEvInW : ∀ τ : Regs NR, τ cwA = Atw c → τ twJ = start → τ rANC = c.ancillas → Ex.eval τ eTwInW = Atw c + (start - c.ancillas) := fun τ h1 h2 h3 => by simp [eTwInW, Ex.eval, h1, h2, h3]
          have hIfOwn := ArrRuns.of_base A (ifE_spec (w := w) B (.reg rFL) _ _ ρ1 ρ p p (cb B 26000 3)
            (E (Wtw c) (twCondWireNG c t a b cbW u j))
            (hG1.1 _ (by decide)) hG1.1.tz (by decide) (by decide)
            (by simp only [Ex.AllLe, ρ1, setR_same]
                cases h : ownerAt c t u with
                | none => simp [ownerEnc]
                | some s => have hlt := ownerAt_lt c t u s h; simp [ownerEnc]; omega)
            (fun h0 => by
              simp only [Ex.eval, ρ1, setR_same] at h0
              have hnone : ownerAt c t u = none := by cases h : ownerAt c t u <;> simp [ownerEnc, h] at h0 ⊢
              have hρ1Eq : ρ1 = ρ := by
                funext r; by_cases hr : r = rFL; · subst hr; simp [ρ1, hnone, ownerEnc, hρFL]
                simp [ρ1, setR_other _ _ hr]
              rw [hρ1Eq]
              have hExtA := cwExtractBit_spec (w := w) B twA twX1 cwQ1 (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) ρ p hGρ.1 hρQ.1 hρQ.2.1 hρQ.2.2.1 hρQ.2.2.2.1 hρQ.2.2.2.2
                (by rw [hρA]; omega) (by rw [hρX1]; omega)
              let ba := if a.testBit j then 1 else 0
              let bb := if b.testBit j then 1 else 0
              rw [hρA, hρX1] at hExtA
              let ρA := setR ρ cwQ1 ba
              have hGA : HasTWG c ρA := hGρ.setR cwQ1 (by decide) ba
              have hExtB := cwExtractBit_spec (w := w) B twB twX1 rG2 (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) ρA p hGA.1
                (by simp [ρA, setR_other _ _ (by decide : rG2 ≠ cwQ1), hρG2])
                (by simp [ρA, setR_other _ _ (by decide : cwQ2 ≠ cwQ1), hρQ.2.1])
                (by simp [ρA, setR_other _ _ (by decide : cwQ3 ≠ cwQ1), hρQ.2.2.1])
                (by simp [ρA, setR_other _ _ (by decide : cwQ4 ≠ cwQ1), hρQ.2.2.2.1])
                (by simp [ρA, setR_other _ _ (by decide : cwQ5 ≠ cwQ1), hρQ.2.2.2.2])
                (by simp [ρA, setR_other _ _ (by decide : twB ≠ cwQ1), hρB]; omega)
                (by simp [ρA, setR_other _ _ (by decide : twX1 ≠ cwQ1), hρX1]; omega)
              have hρAB : ρA twB = b := by simp [ρA, setR_other _ _ (by decide : twB ≠ cwQ1), hρB]
              have hρAX : ρA twX1 = j := by simp [ρA, setR_other _ _ (by decide : twX1 ≠ cwQ1), hρX1]
              rw [hρAB, hρAX] at hExtB
              let ρAB := setR ρA rG2 bb
              have hGAB : HasTWG c ρAB := hGA.setR rG2 (by decide) bb
              have hABG1 : ρAB rG1 = cbW := by simp [ρAB, ρA, setR_other _ _ (by decide : rG1 ≠ rG2), setR_other _ _ (by decide : rG1 ≠ cwQ1), hρG1]
              have hABX1 : ρAB twX1 = j := by simp [ρAB, ρA, setR_other _ _ (by decide : twX1 ≠ rG2), setR_other _ _ (by decide : twX1 ≠ cwQ1), hρX1]
              have hABJ : ρAB twJ = start := by simp [ρAB, ρA, setR_other _ _ (by decide : twJ ≠ rG2), setR_other _ _ (by decide : twJ ≠ cwQ1), hρJ]
              have hABQ1 : ρAB cwQ1 = ba := by simp [ρAB, ρA, setR_other _ _ (by decide : cwQ1 ≠ rG2), setR_same]
              have hABG2 : ρAB rG2 = bb := setR_same _ _ _
              have hInW_le : Atw c + (start - c.ancillas) ≤ Wtw c := by unfold Wtw; omega
              have hCInAll : eTwCIn.AllLe ρAB B := by simp [eTwCIn, Ex.AllLe, Ex.eval, hABG1, hABX1]; omega
              have hNXAll : eTwNX.AllLe ρAB B := by simp [eTwNX, Ex.AllLe, Ex.eval, hABG1, hABX1]; omega
              have hCOutAll : eTwCOut.AllLe ρAB B := by simp [eTwCOut, Ex.AllLe, Ex.eval, hABG1, hABX1]; omega
              have hInWAll : eTwInW.AllLe ρAB B := by simp [eTwInW, Ex.AllLe, Ex.eval, hGAB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hABJ, hGAB.2.2.1]; omega
              have hIfAnc := ifE_spec (w := w) B (.sub (.reg rANC) (.reg twJ)) _ _ ρAB ρAB p p (cb B 20000 3)
                (E (Wtw c) (twCondWireNG c t a b cbW u j))
                (hGAB.1 _ (by decide)) hGAB.1.tz (by decide) (by decide)
                (by simp [Ex.AllLe, hGAB.2.2.1, hABJ]; omega)
                (fun hge => by
                  simp only [Ex.eval, hGAB.2.2.1, hABJ] at hge
                  have hnotlt : ¬(u.val < c.ancillas) := by dsimp only [u]; omega
                  have hIfDiff := ifE_spec (w := w) B (cwDiff cwQ1 rG2) _ .skip ρAB ρAB p p (cb B 17000 3)
                    (E (Wtw c) (twCondWireNG c t a b cbW u j))
                    (hGAB.1 _ (by decide)) hGAB.1.tz (by decide) (by decide)
                    (by simp only [cwDiff, Ex.AllLe, Ex.eval, hABQ1, hABG2, ba, bb]; cases a.testBit j <;> cases b.testBit j <;> simp <;> omega)
                    (fun hEqBits => by
                      simp only [cwDiff, Ex.eval, hABQ1, hABG2, ba, bb] at hEqBits
                      have hba_eq_bb : a.testBit j = b.testBit j := by
                        cases h1 : a.testBit j <;> cases h2 : b.testBit j <;> simp_all
                      have hIfBit := ifE_spec (w := w) B (.reg cwQ1) _ _ ρAB ρAB p p (cb B 15000 3)
                        (E (Wtw c) (twCondWireNG c t a b cbW u j))
                        (hGAB.1 _ (by decide)) hGAB.1.tz (by decide) (by decide)
                        (by simp [Ex.AllLe, hABQ1, ba]; split <;> omega)
                        (fun hbit0 => by
                          simp only [Ex.eval, hABQ1, ba] at hbit0
                          have haf : a.testBit j = false := by cases h1 : a.testBit j <;> simp_all
                          have h1 := notM_spec (w := w) B eTwNX (by decide) ρAB p hGAB.1 hNXAll
                            (by rw [hEvNX ρAB hABG1 hABX1, hGAB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; omega)
                          have h2 := copyM_spec (w := w) B eTwInW eTwNX (by decide) (by decide) ρAB p hGAB.1 hInWAll hNXAll
                            (by rw [hEvInW ρAB hGAB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hABJ hGAB.2.2.1, hEvNX ρAB hABG1 hABX1, hGAB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; omega)
                          have h3 := andM_spec (w := w) B eTwCIn eTwNX eTwCOut (by decide) (by decide) (by decide) ρAB p hGAB.1
                            hCInAll hNXAll hCOutAll (by rw [hEvCIn ρAB hABG1 hABX1, hEvNX ρAB hABG1 hABX1, hEvCOut ρAB hABG1 hABX1, hGAB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; omega)
                          rw [hEvNX ρAB hABG1 hABX1, hGAB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h1
                          rw [hEvInW ρAB hGAB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hABJ hGAB.2.2.1, hEvNX ρAB hABG1 hABX1, hGAB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h2
                          rw [hEvCIn ρAB hABG1 hABX1, hEvNX ρAB hABG1 hABX1, hEvCOut ρAB hABG1 hABX1, hGAB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h3
                          refine ((h1.seq (h2.seq h3)).mono ?_).out ?_
                          · have ha1 := cb_d (B := B) (c := 3000) (d := 2) (d' := 3) (by decide)
                            have ha2 := cb_d (B := B) (c := 6000) (d := 2) (d' := 3) (by decide)
                            have ha3 := cb_d (B := B) (c := 4500) (d := 2) (d' := 3) (by decide)
                            unfold cb at *; omega
                          · simp [twCondWireNG, hnone, hnotlt, ← hba_eq_bb, haf, u, E_append, List.append_assoc])
                        (fun hbit1 => by
                          simp only [Ex.eval, hABQ1, ba] at hbit1
                          have hat : a.testBit j = true := by cases h1 : a.testBit j <;> simp_all
                          have h3 := andM_spec (w := w) B eTwCIn eTwInW eTwCOut (by decide) (by decide) (by decide) ρAB p hGAB.1
                            hCInAll hInWAll hCOutAll (by rw [hEvCIn ρAB hABG1 hABX1, hEvInW ρAB hGAB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hABJ hGAB.2.2.1, hEvCOut ρAB hABG1 hABX1, hGAB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; omega)
                          rw [hEvCIn ρAB hABG1 hABX1, hEvCOut ρAB hABG1 hABX1,
                              hEvInW ρAB hGAB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hABJ hGAB.2.2.1,
                              hGAB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h3
                          refine (h3.mono ?_).out ?_
                          · have ha3 := cb_d (B := B) (c := 4500) (d := 2) (d' := 3) (by decide)
                            unfold cb at *; omega
                          · simp [twCondWireNG, hnone, hnotlt, ← hba_eq_bb, hat, u])
                      exact hIfBit.mono (by
                        have h1 : cb B ((Ex.reg cwQ1).cc) ((Ex.reg cwQ1).dd) ≤ cb B 100 3 := Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
                        have h2 : 6 * B + 6 + 1 ≤ cb B 100 3 := Nat.le_trans (cb_lin 6 7 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
                        unfold cb at *; omega))
                    (fun hNeBits => by
                      simp only [cwDiff, Ex.eval, hABQ1, hABG2, ba, bb] at hNeBits
                      have hne : (a.testBit j != b.testBit j) = true := by
                        cases h1 : a.testBit j <;> cases h2 : b.testBit j <;> simp_all
                      exact ((Runs.skip ρAB p).mono (by omega)).out (by simp [twCondWireNG, hnone, hnotlt, hne]))
                  exact hIfDiff.mono (by
                    have h1 : cb B ((cwDiff cwQ1 rG2).cc) ((cwDiff cwQ1 rG2).dd) ≤ cb B 200 3 := Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
                    have h2 : 6 * B + 6 + 1 ≤ cb B 100 3 := Nat.le_trans (cb_lin 6 7 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
                    unfold cb at *; omega))
                (fun hlt => by
                  simp only [Ex.eval, hGAB.2.2.1, hABJ] at hlt
                  have hult : u.val < c.ancillas := by dsimp only [u]; omega
                  have hIfBoth0 := ifE_spec (w := w) B (.add (.reg cwQ1) (.reg rG2)) (copyM eTwCIn eTwCOut) .skip
                    ρAB ρAB p p (cb B 8000 3) (E (Wtw c) (twCondWireNG c t a b cbW u j))
                    (hGAB.1 _ (by decide)) hGAB.1.tz (by decide) (by decide)
                    (by simp only [Ex.AllLe, Ex.eval, hABQ1, hABG2, ba, bb]; cases a.testBit j <;> cases b.testBit j <;> simp <;> omega)
                    (fun hsum0 => by
                      simp only [Ex.eval, hABQ1, hABG2, ba, bb] at hsum0
                      have hbf : a.testBit j = false ∧ b.testBit j = false := by
                        cases h1 : a.testBit j <;> cases h2 : b.testBit j <;> simp_all
                      have hCopy := copyM_spec (w := w) B eTwCIn eTwCOut (by decide) (by decide) ρAB p hGAB.1
                        hCInAll hCOutAll (by rw [hEvCIn ρAB hABG1 hABX1, hEvCOut ρAB hABG1 hABX1, hGAB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; omega)
                      rw [hEvCIn ρAB hABG1 hABX1, hEvCOut ρAB hABG1 hABX1, hGAB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hCopy
                      exact (hCopy.mono (by have := cb_d (B := B) (c := 6000) (d := 2) (d' := 3) (by decide); unfold cb at *; omega)).out
                        (by simp [twCondWireNG, hnone, hult, hbf.1, hbf.2]))
                    (fun hsumnz => by
                      simp only [Ex.eval, hABQ1, hABG2, ba, bb] at hsumnz
                      have hnot : (!(a.testBit j) && !(b.testBit j)) = false := by
                        cases h1 : a.testBit j <;> cases h2 : b.testBit j <;> simp_all
                      exact ((Runs.skip ρAB p).mono (by omega)).out (by simp [twCondWireNG, hnone, hult, hnot]))
                  exact hIfBoth0.mono (by
                    have h1 : cb B ((Ex.add (.reg cwQ1) (.reg rG2)).cc) ((Ex.add (.reg cwQ1) (.reg rG2)).dd) ≤ cb B 200 3 := Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
                    have h2 : 6 * B + 6 + 1 ≤ cb B 100 3 := Nat.le_trans (cb_lin 6 7 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
                    unfold cb at *; omega))
              have hCl1 := clear_spec (w := w) cwQ1 ρAB p
              have hCl2 := clear_spec (w := w) rG2 (setR ρAB cwQ1 0) p
              have hFinEq : setR (setR ρAB cwQ1 0) rG2 0 = ρ := by
                funext r
                by_cases h1 : r = rG2; · subst h1; simp [setR_same, hρG2]
                by_cases h2 : r = cwQ1; · subst h2; simp [setR_other _ _ h1, setR_same, hρQ.1]
                simp [ρAB, ρA, setR_other _ _ h1, setR_other _ _ h2]
              rw [hFinEq] at hCl2
              refine ((hExtA.seq (hExtB.seq (hIfAnc.seq (hCl1.seq hCl2)))).mono ?_).out (by simp)
              have h1 := cb_d (B := B) (c := 2000) (d := 2) (d' := 3) (by decide)
              have h2 : cb B ((Ex.sub (.reg rANC) (.reg twJ)).cc) ((Ex.sub (.reg rANC) (.reg twJ)).dd) ≤ cb B 200 3 := Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
              have h3 : 6 * B + 6 + 1 ≤ cb B 100 3 := Nat.le_trans (cb_lin 6 7 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
              have h4 : 6 * ρAB cwQ1 + 2 ≤ cb B 20 3 := by rw [hABQ1]; dsimp only [ba]; exact Nat.le_trans (by split <;> omega) (le_cb B 20 3)
              have h5 : 6 * (setR ρAB cwQ1 0) rG2 + 2 ≤ cb B 20 3 := by
                simp only [setR_other _ _ (by decide : rG2 ≠ cwQ1), hABG2]; dsimp only [bb]
                exact Nat.le_trans (by split <;> omega) (le_cb B 20 3)
              unfold cb at *; omega)
            (fun hnz => by
              simp only [Ex.eval, ρ1, setR_same] at hnz
              have hsome : (ownerAt c t u).isSome = true := by cases h : ownerAt c t u <;> simp [ownerEnc, h] at hnz ⊢
              have hCopy := copyM_spec (w := w) B eTwCIn eTwCOut (by decide) (by decide) ρ1 p hG1.1
                (by simp [eTwCIn, Ex.AllLe, Ex.eval, ρ1, setR_other _ _ (by decide : rG1 ≠ rFL), setR_other _ _ (by decide : twX1 ≠ rFL), hρG1, hρX1]; omega)
                (by simp [eTwCOut, Ex.AllLe, Ex.eval, ρ1, setR_other _ _ (by decide : rG1 ≠ rFL), setR_other _ _ (by decide : twX1 ≠ rFL), hρG1, hρX1]; omega)
                (by rw [hEvCIn ρ1 (by simp [ρ1, setR_other _ _ (by decide : rG1 ≠ rFL), hρG1]) (by simp [ρ1, setR_other _ _ (by decide : twX1 ≠ rFL), hρX1]),
                        hEvCOut ρ1 (by simp [ρ1, setR_other _ _ (by decide : rG1 ≠ rFL), hρG1]) (by simp [ρ1, setR_other _ _ (by decide : twX1 ≠ rFL), hρX1]),
                        hG1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; omega)
              rw [hEvCIn ρ1 (by simp [ρ1, setR_other _ _ (by decide : rG1 ≠ rFL), hρG1]) (by simp [ρ1, setR_other _ _ (by decide : twX1 ≠ rFL), hρX1]),
                  hEvCOut ρ1 (by simp [ρ1, setR_other _ _ (by decide : rG1 ≠ rFL), hρG1]) (by simp [ρ1, setR_other _ _ (by decide : twX1 ≠ rFL), hρX1]),
                  hG1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hCopy
              have hClr := clear_spec (w := w) rFL ρ1 p
              have hEq : setR ρ1 rFL 0 = ρ := by
                funext r; by_cases hr : r = rFL; · subst hr; simp [setR_same, hρFL]
                simp [ρ1, setR_other _ _ hr]
              rw [hEq] at hClr
              refine ((hCopy.seq hClr).mono ?_).out (by simp [twCondWireNG, hsome])
              have hflB : ρ1 rFL ≤ B := by
                simp only [ρ1, setR_same]
                cases h : ownerAt c t u with
                | none => simp [ownerEnc]
                | some s => have hlt := ownerAt_lt c t u s h; simp [ownerEnc]; omega
              have h1 := cb_d (B := B) (c := 6000) (d := 2) (d' := 3) (by decide)
              have h2 : 6 * ρ1 rFL + 2 ≤ cb B 100 3 := Nat.le_trans (cb_lin 6 2 hflB) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
              unfold cb at *; omega))
          have hIncX := ArrRuns.of_base A (Runs.inc (w := w) twX1 ρ p)
          have hIncXEq : setR ρ twX1 (ρ twX1 + 1) = ρ' := by
            rw [hρX1, show j + 1 = j1 by simp [hj1Eq, hu]]
            funext r; by_cases hr : r = twX1; · subst hr; simp [ρ', setR_same]
            simp [ρ', ρ, setR_other _ _ hr]
          rw [hIncXEq] at hIncX
          refine ArrRuns.out ((hLook.seq (hIfOwn.seq hIncX)).mono ?_) (by simp)
          have h1 : cb B ((Ex.reg rFL).cc) ((Ex.reg rFL).dd) ≤ cb B 100 3 := Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
          have h2 : 6 * B + 6 + 1 ≤ cb B 100 3 := Nat.le_trans (cb_lin 6 7 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
          have h3 : 1 ≤ cb B 10 3 := Nat.le_trans (by decide) (le_cb B 10 3)
          unfold cb at *; omega)
        (fun hW => by
          rw [hEvW, hOwn.2.1 t ht u] at hW
          have hu : u ∉ workBagAt c t := by simpa [u] using hW
          simp only [hu, ↓reduceIte, E_nil]
          have hEq : ρ' = ρ := by
            have : j1 = j := by simp [hj1Eq, hu]
            dsimp only [ρ', ρ]; rw [this]
          rw [hEq]; exact (ArrRuns.of_base A (Runs.skip ρ p)).mono (by omega))
      have hIncJ := ArrRuns.of_base A (Runs.inc (w := w) twJ ρ' p)
      have hIncJEq : setR ρ' twJ (ρ' twJ + 1) = setR (setR (setR σ0 twJ (start + 1)) twJC rem) twX1 j1 := by
        have hj' : ρ' twJ = start := by simp [ρ', setR_other _ _ (by decide : twJ ≠ twX1), setR_other _ _ (by decide : twJ ≠ twJC), setR_same]
        rw [hj']
        funext r
        by_cases h1 : r = twX1; · subst h1; simp [ρ', setR_other _ _ (by decide : twX1 ≠ twJ), setR_same]
        by_cases h2 : r = twJC; · subst h2; simp [ρ', setR_other _ _ h1, setR_other _ _ (by decide : twJC ≠ twJ), setR_same]
        by_cases h3 : r = twJ; · subst h3; simp [ρ', setR_other _ _ h1, setR_other _ _ h2, setR_same]
        simp [ρ', setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3]
      rw [hIncJEq] at hIncJ
      have hBody := ArrRuns.out ((hTest.seq hIncJ).mono (b2 := cb B 32000 3) (by
        have h1 := cb_d (B := B) (c := 1000) (d := 2) (d' := 3) (by decide)
        have h2 : 1 ≤ cb B 10 3 := Nat.le_trans (by decide) (le_cb B 10 3)
        unfold cb at *; omega)) (List.append_nil _)
      have hDec : setR (setR (setR (setR σ0 twJ start) twJC (rem + 1)) twX1 j) twJC rem = ρ := by
        funext r
        by_cases h1 : r = twJC; · subst h1; simp [ρ, setR_other _ _ (by decide : twJC ≠ twX1), setR_same]
        by_cases h2 : r = twX1; · subst h2; simp [ρ, setR_other _ _ h1, setR_same]
        simp [ρ, setR_other _ _ h1, setR_other _ _ h2]
      obtain ⟨c1, hc1', he1⟩ := hBody
      obtain ⟨c2, hc2', he2⟩ := ih (start + 1) (by omega)
      have hAddEq : start + 1 + rem = start + (rem + 1) := by omega
      rw [hAddEq] at he2
      refine ⟨2 + c1 + 1 + c2, ?_, ?_⟩
      · rw [Nat.succ_mul]; omega
      · have hPos : (setR (setR (setR σ0 twJ start) twJC (rem + 1)) twX1 j) twJC = rem + 1 := by
          simp [setR_other _ _ (by decide : twJC ≠ twX1), setR_same]
        have hEx := ArrExec.whileDecS hPos (by rw [hDec]; exact he1) he2
        have hOutEq :
            E (Wtw c) (if u ∈ workBagAt c t then twCondWireNG c t a b cbW u j else []) ++
            E (Wtw c) ((List.range rem).flatMap fun i =>
              if h : start + 1 + i < n + c.ancillas then
                let u' : Fin (n + c.ancillas) := ⟨start + 1 + i, h⟩
                if u' ∈ workBagAt c t then twCondWireNG c t a b cbW u' (prefCnt (start + 1 + i)) else []
              else []) =
            E (Wtw c) ((List.range (rem + 1)).flatMap fun i =>
              if h : start + i < n + c.ancillas then
                let u' : Fin (n + c.ancillas) := ⟨start + i, h⟩
                if u' ∈ workBagAt c t then twCondWireNG c t a b cbW u' (prefCnt (start + i)) else []
              else []) := by
          rw [← E_append, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
          congr 1; congr 1
          · simp [hstM, u, j]
          · congr 1; funext i; simp [Nat.add_assoc, Nat.add_comm 1 i]
        rw [hOutEq] at hEx; exact hEx
  have hL0 := hLoop (Mtw c) 0 (Nat.zero_add _)
  rw [Nat.zero_add] at hL0
  have hInitEq : setR (setR (setR σ0 twJ 0) twJC (Mtw c)) twX1 (prefCnt 0) = setR σ0 twJC (Mtw c) := by
    have h0 : prefCnt 0 = 0 := by simp [prefCnt]
    rw [h0]
    funext r
    by_cases h1 : r = twX1; · subst h1; simp [σ0, setR_same, setR_other _ _ (by decide : twX1 ≠ twJC), setR_other _ _ (by decide : twX1 ≠ rG1), hZ.2.2.1]
    by_cases h2 : r = twJC; · subst h2; simp [setR_other _ _ h1, setR_same]
    by_cases h3 : r = twJ; · subst h3; simp [σ0, setR_other _ _ h1, setR_other _ _ h2, setR_same, setR_other _ _ (by decide : twJ ≠ rG1), hZ.1]
    simp [setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3]
  rw [hInitEq] at hL0
  let σEnd := setR (setR (setR σ0 twJ (Mtw c)) twJC 0) twX1 (prefCnt (Mtw c))
  have hCl1 := clear_spec (w := w) twJ σEnd p
  have hCl2 := clear_spec (w := w) twX1 (setR σEnd twJ 0) p
  have hCl3 := clear_spec (w := w) rG1 (setR (setR σEnd twJ 0) twX1 0) p
  have hFinEq : setR (setR (setR σEnd twJ 0) twX1 0) rG1 0 = σ := by
    funext r
    by_cases h1 : r = rG1; · subst h1; simp [setR_same, hZ.2.2.2.2.1]
    by_cases h2 : r = twX1; · subst h2; simp [setR_other _ _ h1, setR_same, hZ.2.2.1]
    by_cases h3 : r = twJ; · subst h3; simp [setR_other _ _ h1, setR_other _ _ h2, setR_same, hZ.1]
    by_cases h4 : r = twJC; · subst h4; simp [σEnd, setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3, setR_same, hZ.2.1]
    simp [σEnd, σ0, setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3, setR_other _ _ h4]
  rw [hFinEq] at hCl3
  have hSeq := hPre.seq (hL0.seq (ArrRuns.of_base A (hCl1.seq (hCl2.seq hCl3))))
  have hOutEq : ([] ++ (E (Wtw c) (notG cbW) ++ [])) ++
      (E (Wtw c) ((List.range (Mtw c)).flatMap fun i =>
        if h : 0 + i < n + c.ancillas then
          let u : Fin (n + c.ancillas) := ⟨0 + i, h⟩
          if u ∈ workBagAt c t then twCondWireNG c t a b cbW u (prefCnt (0 + i)) else []
        else []) ++ ([] ++ ([] ++ []))) =
      E (Wtw c) (notG cbW ++
        ((List.range (workBagAt c t).length).flatMap fun j =>
          match (workBagAt c t)[j]? with
          | none => []
          | some w => twCondWireNG c t a b cbW w j)) := by
    simp only [List.nil_append, List.append_nil, Nat.zero_add, ← E_append]
    congr 1; congr 1
    exact twCondLoop_eq_scan c ht a b cbW
  have hSeq' := ArrRuns.out hSeq hOutEq
  refine hSeq'.mono ?_
  have hPre1 : cb B (eTwMergeCb.cc + 20) (max eTwMergeCb.dd 1) ≤ cb B 1000 4 :=
    Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
  have hPre2 : cb B 3000 2 ≤ cb B 3000 4 := cb_d (by decide)
  have hPre3 : cb B ((Ex.reg rM).cc + 20) (max (Ex.reg rM).dd 1) ≤ cb B 300 4 :=
    Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
  have hLbd : Mtw c * (cb B 32000 3 + 5) + 2 ≤ cb B 33000 4 := by
    have ha1 : cb B 32000 3 + 5 ≤ cb B 32005 3 := by have := le_cb B 5 3; unfold cb at *; omega
    have hb1 : Mtw c * (cb B 32000 3 + 5) ≤ (B + 1) * cb B 32005 3 := Nat.mul_le_mul (by omega) ha1
    have hc1 : (B + 1) * cb B 32005 3 = cb B 32005 4 := by unfold cb; rw [Nat.mul_left_comm, Nat.mul_comm (B + 1), ← Nat.pow_succ]
    have hd1 : 2 ≤ cb B 10 4 := Nat.le_trans (by decide) (le_cb B 10 4)
    unfold cb at *; omega
  have hClr : (6 * σEnd twJ + 2) + ((6 * (setR σEnd twJ 0) twX1 + 2) + (6 * (setR (setR σEnd twJ 0) twX1 0) rG1 + 2)) ≤ cb B 200 4 := by
    have e1 : σEnd twJ = Mtw c := by simp [σEnd, setR_other _ _ (by decide : twJ ≠ twX1), setR_other _ _ (by decide : twJ ≠ twJC), setR_same]
    have e2 : (setR σEnd twJ 0) twX1 ≤ B := by
      simp [σEnd, setR_other _ _ (by decide : twX1 ≠ twJ), setR_same]
      have := hPrefLe (Mtw c) (Nat.le_refl _); have := hBds.2.2.2.2.1; omega
    have e3 : (setR (setR σEnd twJ 0) twX1 0) rG1 = cbW := by
      simp [σEnd, σ0, setR_other _ _ (by decide : rG1 ≠ twX1), setR_other _ _ (by decide : rG1 ≠ twJ), setR_other _ _ (by decide : rG1 ≠ twJC), setR_same]
    have hcbB : cbW ≤ B := by omega
    rw [e1, e3]
    exact Nat.le_trans (show (6 * Mtw c + 2) + ((6 * (setR σEnd twJ 0) twX1 + 2) + (6 * cbW + 2)) ≤ 18 * B + 6 by omega)
      (Nat.le_trans (cb_lin 18 6 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide))))
  unfold cb at *; omega


private theorem twCountWork_M_eq {n : Nat} (c : QuantumCircuit n) {t : Nat} (ht : t < Ltw c) :
    ((List.finRange (n + c.ancillas)).filter (fun w => w.val < Mtw c ∧ w ∈ workBagAt c t)).length =
      (workBagAt c t).length := by
  have hEq : (List.finRange (n + c.ancillas)).filter (fun w => decide (w.val < Mtw c ∧ w ∈ workBagAt c t)) =
      workBagAt c t := by
    unfold workBagAt
    rw [List.getElem?_eq_getElem ht]
    unfold stepWorkBag
    rw [List.filter_congr]
    intro w _
    simp only [Mtw, w.isLt, true_and, List.mem_filter, List.mem_finRange, true_and]
    cases stepWorkPred (ownerAt c t) c.gates[t] w <;> simp
  simpa using congrArg List.length hEq

private theorem mem_workBagAt_of_mem_outBagAt_parent {n : Nat} (c : QuantumCircuit n)
    {t s : Nat} (ht : t < Ltw c) (hs : s ∈ parentsAt c t)
    (u : Fin (n + c.ancillas)) (hu : u ∈ outBagAt c s) :
    u ∈ workBagAt c t := by
  have hslt : s < t := parentsAt_lt c t s hs
  have hown_u : ownerAt c t u = some s := by
    have hact : isActive c t s := by
      unfold parentsAt at hs
      rw [List.getElem?_eq_getElem ht] at hs
      obtain ⟨w, _, hw⟩ := (mem_stepParents_iff (ownerAt c t) c.gates[t] s).mp hs
      exact ⟨w, hw⟩
    exact (ownerAt_eq_outBag c t s hact u).mpr hu
  unfold workBagAt
  rw [List.getElem?_eq_getElem ht]
  unfold stepWorkBag
  rw [List.mem_filter]
  refine ⟨List.mem_finRange u, ?_⟩
  unfold stepWorkPred
  rw [hown_u]
  unfold parentsAt at hs
  rw [List.getElem?_eq_getElem ht] at hs
  simp [hs]

private def eTwCondW : Ex NR := .add eTwMergeCb (.mul (.const 2) (.reg twX1))
private def eTwM1    : Ex NR := .add eTwMergeCb (.mul (.const 2) (.add (.reg cwK) (.const 1)))
private def eTwMuls  : Ex NR :=
  .add (.mul (.add (.mul (.const 2) (.reg cwB)) (.const 1)) (.reg cwB)) (.mul (.reg cwB) (.reg cwC))
private def eTwM2    : Ex NR := .add eTwM1 eTwMuls
private def eTwMulOut (rM : Rg) : Ex NR :=
  .add (.reg rM) (.mul (.const 2) (.mul (.reg cwB) (.reg cwB)))

/-- Emit `prodNG` of `twMergeCellNG c t a b`, assuming `twNP = ps.length` and
    `twP0, twP1, twP2` hold the unshifted parent step indices `s1, s2, s3`.
    Uses `twDO, twJ, twJC, twX1, rFL, rG1, rG2, rG3, cwQ1..cwQ5` (all start & end at 0). -/
def twEmitMergeProd : ArrStmt NR :=
  let emitCondCopy : ArrStmt NR :=
    .seq (twCountWork rM twX1)
      (.base (.seq (setE rG1 eTwCondW)
        (.seq (setE rG2 eTwMergeDst)
          (.seq (copyM (.reg rG1) (.reg rG2))
            (.seq (clear rG1) (.seq (clear rG2) (clear twX1)))))))
  let emitAndFromG2 : ArrStmt NR :=
    .seq (twCountWork rM twX1)
      (.base (.seq (setE rG1 eTwCondW)
        (.seq (setE rG3 eTwMergeDst)
          (.seq (cwEmitAndReg rG1 rG2 rG3)
            (.seq (clear rG1) (.seq (clear rG2) (.seq (clear rG3) (clear twX1))))))))
  let br1 : ArrStmt NR :=
    .seq (twCalcTabAddr twP0 twDO rG3 rG2) emitAndFromG2
  let br2 : ArrStmt NR :=
    .seq (twCalcTabAddr twP0 twDO rG3 rG1)
      (.seq (twCalcTabAddr twP1 twDO rG3 rG2)
        (.seq (.base (.seq (setE rG3 eTwM1)
          (.seq twEmitMulReg
            (.seq (clear rG1) (.seq (clear rG2)
              (.seq (setE rG2 (eTwMulOut rG3)) (clear rG3)))))))
          emitAndFromG2))
  let br3 : ArrStmt NR :=
    .seq (twCalcTabAddr twP0 twDO rG3 rG1)
      (.seq (twCalcTabAddr twP1 twDO rG3 rG2)
        (.seq (.base (.seq (setE rG3 eTwM1)
          (.seq twEmitMulReg
            (.seq (clear rG1) (.seq (clear rG2)
              (.seq (setE rG1 (eTwMulOut rG3)) (clear rG3)))))))
          (.seq (twCalcTabAddr twP2 twDO rG3 rG2)
            (.seq (.base (.seq (setE rG3 eTwM2)
              (.seq twEmitMulReg
                (.seq (clear rG1) (.seq (clear rG2)
                  (.seq (setE rG2 (eTwMulOut rG3)) (clear rG3)))))))
              emitAndFromG2))))
  twIfEArr (.reg twNP) emitCondCopy
    (twIfEArr (twEqC twNP 1) br1
      (twIfEArr (twEqC twNP 2) br2 br3))

private theorem twEmitMergeProd_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (σ : Regs NR) (p : Nat) (A : Arrs)
    (hG : HasTWG c σ) (hOwn : OwnerArr c (Ltw c) A)
    (hZ : σ twDO = 0 ∧ σ twJ = 0 ∧ σ twJC = 0 ∧ σ twX1 = 0 ∧
          σ rFL = 0 ∧ σ rG1 = 0 ∧ σ rG2 = 0 ∧ σ rG3 = 0 ∧
          σ cwQ1 = 0 ∧ σ cwQ2 = 0 ∧ σ cwQ3 = 0 ∧ σ cwQ4 = 0 ∧ σ cwQ5 = 0)
    (ht : σ twT < Ltw c) (ha : σ twA < Dtw c) (hb : σ twB < Dtw c)
    (hP : σ twNP = (parentsAt c (σ twT)).length ∧
          (∀ s1, (parentsAt c (σ twT))[0]? = some s1 → σ twP0 = s1) ∧
          (∀ s2, (parentsAt c (σ twT))[1]? = some s2 → σ twP1 = s2) ∧
          (∀ s3, (parentsAt c (σ twT))[2]? = some s3 → σ twP2 = s3))
    (hB : 200 * (Wtw c + STEPtw c + Dtw c + n + c.ancillas + (Ltw c + 1) * Mtw c * (Ltw c + 1) + 100) ≤ B) :
    let t := σ twT
    let a := σ twA
    let b := σ twB
    let W := workBagAt c t
    let ps := parentsAt c t
    let cbW := twMergeScr c t + (a * Dtw c + b) * MSCRtw c
    let condW := cbW + 2 * W.length
    let m1 := cbW + 2 * (Ktw c + 1)
    let m2 := m1 + MULStw c
    let dst := twMergeBase c t + twCellOff c a b
    let prodNG :=
      match ps with
      | [] => copyG condW dst
      | [s1] =>
        let r1 := twTabBase c s1 + twCellOff c (projBits (outBagAt c s1) W a) (projBits (outBagAt c s1) W b)
        andRegG (Btw c) condW r1 dst
      | [s1, s2] =>
        let r1 := twTabBase c s1 + twCellOff c (projBits (outBagAt c s1) W a) (projBits (outBagAt c s1) W b)
        let r2 := twTabBase c s2 + twCellOff c (projBits (outBagAt c s2) W a) (projBits (outBagAt c s2) W b)
        mulRegG (Btw c) r1 r2 m1 ++
        andRegG (Btw c) condW (mulOut (Btw c) m1) dst
      | s1 :: s2 :: s3 :: _ =>
        let r1 := twTabBase c s1 + twCellOff c (projBits (outBagAt c s1) W a) (projBits (outBagAt c s1) W b)
        let r2 := twTabBase c s2 + twCellOff c (projBits (outBagAt c s2) W a) (projBits (outBagAt c s2) W b)
        let r3 := twTabBase c s3 + twCellOff c (projBits (outBagAt c s3) W a) (projBits (outBagAt c s3) W b)
        mulRegG (Btw c) r1 r2 m1 ++
        mulRegG (Btw c) (mulOut (Btw c) m1) r3 m2 ++
        andRegG (Btw c) condW (mulOut (Btw c) m2) dst
    ArrRuns (encodeQuantumCircuit c) twEmitMergeProd σ p A σ p A (cb B 350000 4) (E (Wtw c) prodNG) := by
  intro t a b W ps cbW condW m1 m2 dst prodNG
  let w := encodeQuantumCircuit c
  have htB : t < Ltw c := ht
  have haB : a < Dtw c := ha
  have hbB : b < Dtw c := hb
  have hBds := tw_layout_bounds c
  have hLleProd : Ltw c ≤ (Ltw c + 1) * Mtw c * (Ltw c + 1) := by
    have h1 : Ltw c + 1 ≤ (Ltw c + 1) * Mtw c := Nat.le_mul_of_pos_right _ (by omega)
    have h2 : (Ltw c + 1) * Mtw c ≤ (Ltw c + 1) * Mtw c * (Ltw c + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hStepW : twStepBase c t + STEPtw c ≤ Wtw c := by
    have h1 : (t + 1) * STEPtw c ≤ Ltw c * STEPtw c := Nat.mul_le_mul_right _ (by omega)
    have h2 : twFinalBase c ≤ Wtw c := Nat.le_trans hBds.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hBds.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    unfold twFinalBase at h2; unfold twStepBase at h2 ⊢
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have habC : a * Dtw c + b < CELLStw c := by
    unfold CELLStw
    have h1 : (a + 1) * Dtw c ≤ Dtw c * Dtw c := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hcbM : cbW + MSCRtw c ≤ twStepBase c t + CELLStw c * MSCRtw c := by
    have h1 : (a * Dtw c + b + 1) * MSCRtw c ≤ CELLStw c * MSCRtw c := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1; unfold cbW twMergeScr; omega
  have hWleK : W.length ≤ Ktw c := workBagAt_le_treewidth c ht
  have hMulsLe : MULStw c ≤ MSCRtw c := by unfold MSCRtw; omega
  have hCleW : Ctw c ≤ STEPtw c := by
    have h1 : Ctw c ≤ GSCRtw c := hBds.2.2.2.2.2.2.2.2.1
    have h2 : GSCRtw c ≤ CELLStw c * GSCRtw c := hBds.2.2.2.2.2.2.2.2.2.2.1
    unfold STEPtw; omega
  have hBleW : Btw c ≤ STEPtw c := by
    have h1 : Btw c ≤ TBYTEStw c := hBds.2.2.2.2.2.2.1
    have h2 : TBYTEStw c ≤ STEPtw c := hBds.2.2.2.2.2.2.2.2.2.2.2.2.1
    omega
  have hP1eq : σ twNP = ps.length := hP.1
  have hcbWle : cbW + MSCRtw c ≤ Wtw c := by
    have : CELLStw c * MSCRtw c ≤ STEPtw c := by unfold STEPtw; omega
    omega
  have hcondWle : condW ≤ Wtw c := by
    have : 2 * W.length ≤ MSCRtw c := by unfold MSCRtw; omega
    unfold condW; omega
  have hm1le : m1 + MULStw c ≤ Wtw c := by
    have : 2 * (Ktw c + 1) + MULStw c ≤ MSCRtw c := by unfold MSCRtw; omega
    unfold m1; omega
  have hm2le : m2 + MULStw c ≤ Wtw c := by
    have : 2 * (Ktw c + 1) + 2 * MULStw c = MSCRtw c := rfl
    unfold m2 m1; omega
  have hdstle : dst + Btw c ≤ Wtw c := by
    have h1 : twCellOff c a b + Btw c ≤ TBYTEStw c := twCellOff_add_le c ha hb
    have h2 : twMergeBase c t + TBYTEStw c ≤ twStepBase c t + STEPtw c := by
      unfold twMergeBase twMergeScr STEPtw; omega
    unfold dst; omega
  have hMulOutLe : ∀ m, m + MULStw c ≤ Wtw c → mulOut (Btw c) m + Btw c ≤ Wtw c := by
    intro m hm
    have hBB : 2 * Btw c * Btw c + Btw c ≤ MULStw c := by
      unfold MULStw MULSTRIDE; have : (2 * Btw c + 1) * Btw c = 2 * Btw c * Btw c + Btw c := by rw [Nat.add_mul, Nat.one_mul]
      omega
    unfold mulOut; omega
  have hTabAddrLe : ∀ s < Ltw c, ∀ x < Dtw c, ∀ y < Dtw c, twTabBase c s + twCellOff c x y + Btw c ≤ Wtw c := by
    intro s hs x hx y hy
    have h1 : twCellOff c x y + Btw c ≤ TBYTEStw c := twCellOff_add_le c hx hy
    have h2 : twTabBase c s + TBYTEStw c = twStepBase c (s + 1) := (twStepBase_succ c s).symm
    have h3 : twStepBase c (s + 1) ≤ twFinalBase c := twStepBase_le_finalBase c (by omega)
    have h4 : twFinalBase c ≤ Wtw c := Nat.le_trans hBds.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hBds.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    omega
  have hProjLt : ∀ s, projBits (outBagAt c s) W a < Dtw c ∧ projBits (outBagAt c s) W b < Dtw c := by
    intro s
    have hs1 : projBits (outBagAt c s) W a < 2 ^ (outBagAt c s).length := projBits_lt _ _ _
    have hs2 : projBits (outBagAt c s) W b < 2 ^ (outBagAt c s).length := projBits_lt _ _ _
    by_cases hsl : s < Ltw c
    · have hle : 2 ^ (outBagAt c s).length ≤ Dtw c := Nat.pow_le_pow_right (by decide) (outBagAt_le_treewidth c hsl)
      exact ⟨by omega, by omega⟩
    · have hemp : outBagAt c s = [] := by unfold outBagAt; rw [List.getElem?_eq_none (by unfold Ltw at hsl; omega)]
      rw [hemp]
      have h0 : projBits [] W a = 0 ∧ projBits [] W b = 0 := ⟨rfl, rfl⟩
      have : 1 ≤ Dtw c := Nat.one_le_pow _ 2 (by decide)
      omega
  have hBBleMuls : Btw c * Btw c ≤ MULStw c := by
    unfold MULStw MULSTRIDE
    have : Btw c * Btw c ≤ (2 * Btw c + 1) * Btw c := Nat.mul_le_mul_right _ (by omega)
    omega
  -- Common AllLe / eval lemmas for eTwCondW, eTwMergeDst, eTwM1, eTwM2, eTwMulOut
  have hCondW_ok : ∀ (ρ : Regs NR), HasTWG c ρ → ρ twT = t → ρ twA = a → ρ twB = b → ρ twX1 = W.length →
      eTwCondW.AllLe ρ B ∧ eTwCondW.eval ρ = condW := by
    intro ρ hGρ hρT hρA hρB hX1
    have h1 : t * STEPtw c ≤ Wtw c := by unfold twStepBase at hStepW; omega
    have h2 : (a * Dtw c + b) * MSCRtw c ≤ Wtw c := by
      have ha1 := Nat.mul_le_mul_right (MSCRtw c) (Nat.le_of_lt habC)
      have ha2 : CELLStw c * MSCRtw c ≤ STEPtw c := by unfold STEPtw; omega
      omega
    have h3 : 2 + t * STEPtw c + (a * Dtw c + b) * MSCRtw c = cbW := rfl
    refine ⟨?_, ?_⟩
    · simp only [eTwCondW, eTwMergeCb, eTwStepBase, Ex.AllLe, Ex.eval, hGρ.hD, hGρ.hSTRIDE, hGρ.hISCR, hρT, hρA, hρB, hX1]
      repeat (any_goals first | apply And.intro | omega)
    · simp only [eTwCondW, eTwMergeCb, eTwStepBase, Ex.eval, hGρ.hD, hGρ.hSTRIDE, hGρ.hISCR, hρT, hρA, hρB, hX1]; rfl
  have hDst_ok : ∀ (ρ : Regs NR), HasTWG c ρ → ρ twT = t → ρ twA = a → ρ twB = b →
      eTwMergeDst.AllLe ρ B ∧ eTwMergeDst.eval ρ = dst := by
    intro ρ hGρ hρT hρA hρB
    have h1 : t * STEPtw c ≤ Wtw c := by unfold twStepBase at hStepW; omega
    have h2 : CELLStw c * MSCRtw c ≤ STEPtw c := by unfold STEPtw; omega
    have h3 : (a * Dtw c + b) * Btw c ≤ TBYTEStw c := by have := twCellOff_add_le c haB hbB; unfold twCellOff at this; omega
    have hCELLSle : CELLStw c ≤ TBYTEStw c := hBds.2.2.2.2.2.2.2.1
    have h3b : TBYTEStw c ≤ STEPtw c := hBds.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h4 : 2 + t * STEPtw c + CELLStw c * MSCRtw c = twMergeBase c t := rfl
    have h5 : (a * Dtw c + b) * Btw c = twCellOff c a b := rfl
    have h6 : twMergeBase c t ≤ Wtw c := by unfold dst at hdstle; omega
    refine ⟨?_, ?_⟩
    · simp only [eTwMergeDst, eTwMergeBase, eTwStepBase, eTwCellOff, Ex.AllLe, Ex.eval,
        hGρ.hB, hGρ.hD, hGρ.hCELLS, hGρ.hSTRIDE, hGρ.hISCR, hρT, hρA, hρB]
      repeat (any_goals first | apply And.intro | omega)
    · simp only [eTwMergeDst, eTwMergeBase, eTwStepBase, eTwCellOff, Ex.eval,
        hGρ.hB, hGρ.hD, hGρ.hCELLS, hGρ.hSTRIDE, hGρ.hISCR, hρT, hρA, hρB]; rfl
  have hM1_ok : ∀ (ρ : Regs NR), HasTWG c ρ → ρ twT = t → ρ twA = a → ρ twB = b →
      eTwM1.AllLe ρ B ∧ eTwM1.eval ρ = m1 := by
    intro ρ hGρ hρT hρA hρB
    have h1 : t * STEPtw c ≤ Wtw c := by unfold twStepBase at hStepW; omega
    have h2 : (a * Dtw c + b) * MSCRtw c ≤ Wtw c := by
      have ha1 := Nat.mul_le_mul_right (MSCRtw c) (Nat.le_of_lt habC)
      have ha2 : CELLStw c * MSCRtw c ≤ STEPtw c := by unfold STEPtw; omega
      omega
    have h3 : 2 + t * STEPtw c + (a * Dtw c + b) * MSCRtw c = cbW := rfl
    have h4 : cbW + 2 * (Ktw c + 1) = m1 := rfl
    refine ⟨?_, ?_⟩
    · simp only [eTwM1, eTwMergeCb, eTwStepBase, Ex.AllLe, Ex.eval,
        hGρ.hK, hGρ.hD, hGρ.hSTRIDE, hGρ.hISCR, hρT, hρA, hρB]
      repeat (any_goals first | apply And.intro | omega)
    · simp only [eTwM1, eTwMergeCb, eTwStepBase, Ex.eval,
        hGρ.hK, hGρ.hD, hGρ.hSTRIDE, hGρ.hISCR, hρT, hρA, hρB]; rfl
  have hM2_ok : ∀ (ρ : Regs NR), HasTWG c ρ → ρ twT = t → ρ twA = a → ρ twB = b →
      eTwM2.AllLe ρ B ∧ eTwM2.eval ρ = m2 := by
    intro ρ hGρ hρT hρA hρB
    have hm1 := hM1_ok ρ hGρ hρT hρA hρB
    have h1 : (2 * Btw c + 1) * Btw c ≤ MULStw c := by unfold MULStw MULSTRIDE; omega
    have h2 : Btw c * Ctw c ≤ MULStw c := by unfold MULStw MULSTRIDE Ctw; omega
    have h3 : (2 * Btw c + 1) * Btw c + Btw c * Ctw c = MULStw c := rfl
    have h4 : 2 * Btw c + 1 ≤ (2 * Btw c + 1) * Btw c := Nat.le_mul_of_pos_right _ (by have := hBds.2.1; omega)
    have hmuls_ok : eTwMuls.AllLe ρ B ∧ eTwMuls.eval ρ = MULStw c := by
      refine ⟨?_, ?_⟩
      · simp only [eTwMuls, Ex.AllLe, Ex.eval, hGρ.hB, hGρ.hC]
        repeat (any_goals first | apply And.intro | omega)
      · simp only [eTwMuls, Ex.eval, hGρ.hB, hGρ.hC]; rfl
    refine ⟨?_, ?_⟩
    · exact ⟨by rw [hm1.2, hmuls_ok.2]; omega, hm1.1, hmuls_ok.1⟩
    · simp only [eTwM2, Ex.eval, hm1.2, hmuls_ok.2]; rfl
  have hMulOut_ok : ∀ (ρ : Regs NR) (m : Nat), HasTWG c ρ → ρ rG3 = m → m + MULStw c ≤ Wtw c →
      (eTwMulOut rG3).AllLe ρ B ∧ (eTwMulOut rG3).eval ρ = mulOut (Btw c) m := by
    intro ρ m hGρ hG3v hmle
    have hmo : mulOut (Btw c) m ≤ Wtw c := by have := hMulOutLe m hmle; omega
    have h2bb : 2 * (Btw c * Btw c) = 2 * Btw c * Btw c := by rw [Nat.mul_assoc]
    unfold mulOut at hmo
    refine ⟨?_, ?_⟩
    · simp only [eTwMulOut, Ex.AllLe, Ex.eval, hGρ.hB, hG3v]
      repeat (any_goals first | apply And.intro | omega)
    · simp only [eTwMulOut, Ex.eval, hGρ.hB, hG3v]; unfold mulOut; rw [Nat.mul_assoc]
  -- Helper: emitAndFromG2 spec for any register value r2Val in rG2
  have hEmitAnd : ∀ (ρ : Regs NR) (r2Val : Nat),
      HasTWG c ρ →
      ρ twT = t → ρ twA = a → ρ twB = b →
      ρ twJ = 0 → ρ twJC = 0 → ρ twX1 = 0 → ρ rG1 = 0 → ρ rG2 = r2Val → ρ rG3 = 0 →
      ρ cwQ1 = 0 → ρ cwQ2 = 0 → ρ cwQ3 = 0 →
      r2Val + Btw c ≤ Wtw c →
      ArrRuns w
        (.seq (twCountWork rM twX1)
          (.base (.seq (setE rG1 eTwCondW)
            (.seq (setE rG3 eTwMergeDst)
              (.seq (cwEmitAndReg rG1 rG2 rG3)
                (.seq (clear rG1) (.seq (clear rG2) (.seq (clear rG3) (clear twX1)))))))))
        ρ p A (setR ρ rG2 0) p A (cb B 15000 3) (E (Wtw c) (andRegG (Btw c) condW r2Val dst)) := by
    intro ρ r2Val hGρ hρT hρA hρB hJ0 hJC0 hX10 hG10 hG2v hG30 hQ10 hQ20 hQ30 hr2le
    have hCW := twCountWork_spec c B rM twX1 (by decide) (by decide)
      ⟨by decide, by decide, by decide, by decide⟩
      ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
      ρ p A hGρ.clean hGρ.hM hGρ.hL
      ⟨hJ0, hJC0, hQ10, hX10⟩ (by omega) (Nat.le_of_eq hGρ.hM)
      (fun u => hOwn.2.1 (ρ twT) (by omega) u) (by omega)
    rw [hGρ.hM, hρT, twCountWork_M_eq c ht] at hCW
    let ρ1 := setR ρ twX1 W.length
    have hG1 : HasTWG c ρ1 := hGρ.setR twX1 (by decide) W.length
    have hc1 := hCondW_ok ρ1 hG1 (by simp (disch := decide) only [ρ1, setR_other, hρT])
      (by simp (disch := decide) only [ρ1, setR_other, hρA])
      (by simp (disch := decide) only [ρ1, setR_other, hρB]) (by simp only [ρ1, setR_same])
    have hSet1 := setE_spec (w := w) B rG1 (by decide) eTwCondW (by decide) ρ1 p hG1.clean hc1.1
      (by simp (disch := decide) only [ρ1, setR_other, hG10]; exact Nat.zero_le _)
    rw [hc1.2] at hSet1
    let ρ2 := setR ρ1 rG1 condW
    have hG2 : HasTWG c ρ2 := hG1.setR rG1 (by decide) condW
    have hd2 := hDst_ok ρ2 hG2 (by simp (disch := decide) only [ρ2, ρ1, setR_other, hρT])
      (by simp (disch := decide) only [ρ2, ρ1, setR_other, hρA])
      (by simp (disch := decide) only [ρ2, ρ1, setR_other, hρB])
    have hSet2 := setE_spec (w := w) B rG3 (by decide) eTwMergeDst (by decide) ρ2 p hG2.clean hd2.1
      (by simp (disch := decide) only [ρ2, ρ1, setR_other, hG30]; exact Nat.zero_le _)
    rw [hd2.2] at hSet2
    let ρ3 := setR ρ2 rG3 dst
    have hG3 : HasTWG c ρ3 := hG2.setR rG3 (by decide) dst
    have hAnd := cwEmitAndReg_spec (w := w) B rG1 rG2 rG3 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      ρ3 p hG3.clean
      (by simp (disch := decide) only [ρ3, ρ2, ρ1, setR_other, hQ20])
      (by simp (disch := decide) only [ρ3, ρ2, ρ1, setR_other, hQ30])
      (by rw [hG3.hB]; omega)
      (by rw [hG3.hB, hG3.hW]; simp (disch := decide) only [ρ3, ρ2, ρ1, setR_other, setR_same, hG2v]; omega)
    have hAnd' : Runs w (cwEmitAndReg rG1 rG2 rG3) ρ3 p ρ3 p (cb B 6200 3) (E (Wtw c) (andRegG (Btw c) condW r2Val dst)) := by
      rw [hG3.hB, hG3.hW] at hAnd; simpa (disch := decide) only [ρ3, ρ2, ρ1, setR_other, setR_same, hG2v] using hAnd
    have hC1 := clear_spec (w := w) rG1 ρ3 p
    have hC2 := clear_spec (w := w) rG2 (setR ρ3 rG1 0) p
    have hC3 := clear_spec (w := w) rG3 (setR (setR ρ3 rG1 0) rG2 0) p
    have hC4 := clear_spec (w := w) twX1 (setR (setR (setR ρ3 rG1 0) rG2 0) rG3 0) p
    have hEndEq : setR (setR (setR (setR ρ3 rG1 0) rG2 0) rG3 0) twX1 0 = setR ρ rG2 0 := by
      funext r
      by_cases hr1 : r = twX1
      · subst hr1; simp [setR_same, setR_other _ _ (by decide : twX1 ≠ rG2), hX10]
      · by_cases hr2 : r = rG3
        · subst hr2; simp [setR_other _ _ hr1, setR_same, setR_other _ _ (by decide : rG3 ≠ rG2), hG30]
        · by_cases hr3 : r = rG2
          · subst hr3; simp [setR_other _ _ hr1, setR_other _ _ hr2, setR_same]
          · by_cases hr4 : r = rG1
            · subst hr4; simp [setR_other _ _ hr1, setR_other _ _ hr2, setR_other _ _ hr3, setR_same, hG10]
            · simp [ρ3, ρ2, ρ1, setR_other _ _ hr1, setR_other _ _ hr2, setR_other _ _ hr3, setR_other _ _ hr4]
    have hBase := hSet1.seq (hSet2.seq (hAnd'.seq (hC1.seq (hC2.seq (hC3.seq hC4)))))
    rw [hEndEq] at hBase
    refine ArrRuns.out ((hCW.seq (ArrRuns.of_base A hBase)).mono ?_) (by simp)
    have h1 : cb B (eTwCondW.cc + 20) (max eTwCondW.dd 1) ≤ cb B 1000 3 := Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
    have h2 : cb B (eTwMergeDst.cc + 20) (max eTwMergeDst.dd 1) ≤ cb B 1000 3 := Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
    have hClr : (6 * ρ3 rG1 + 2) + ((6 * (setR ρ3 rG1 0) rG2 + 2) +
        ((6 * (setR (setR ρ3 rG1 0) rG2 0) rG3 + 2) +
         (6 * (setR (setR (setR ρ3 rG1 0) rG2 0) rG3 0) twX1 + 2))) ≤ cb B 500 3 := by
      have e1 : ρ3 rG1 = condW := by simp (disch := decide) only [ρ3, ρ2, setR_other, setR_same]
      have e2 : (setR ρ3 rG1 0) rG2 = r2Val := by simp (disch := decide) only [ρ3, ρ2, ρ1, setR_other, hG2v]
      have e3 : (setR (setR ρ3 rG1 0) rG2 0) rG3 = dst := by simp (disch := decide) only [ρ3, setR_other, setR_same]
      have e4 : (setR (setR (setR ρ3 rG1 0) rG2 0) rG3 0) twX1 = W.length := by simp (disch := decide) only [ρ3, ρ2, ρ1, setR_other, setR_same]
      rw [e1, e2, e3, e4]
      exact Nat.le_trans (show (6 * condW + 2) + ((6 * r2Val + 2) + ((6 * dst + 2) + (6 * W.length + 2))) ≤ 24 * B + 8 by omega)
        (Nat.le_trans (cb_lin 24 8 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide))))
    unfold cb at *; omega
  -- Helper for twCalcTabAddr call
  have hCalcAddr : ∀ (rP rOut : Rg),
      rP ∈ ([twP0, twP1, twP2] : List Rg) → rOut ∈ ([rG1, rG2] : List Rg) →
      ∀ (ρ : Regs NR) (s : Nat),
      HasTWG c ρ → ρ twT = t → ρ twA = a → ρ twB = b → ρ rP = s →
      s ∈ ps →
      ρ twDO = 0 → ρ twJ = 0 → ρ twJC = 0 → ρ twX1 = 0 → ρ rFL = 0 →
      ρ cwQ1 = 0 → ρ cwQ2 = 0 → ρ cwQ3 = 0 → ρ cwQ4 = 0 → ρ cwQ5 = 0 →
      ρ rG3 = 0 → ρ rOut = 0 →
      let pa := projBits (outBagAt c s) W a
      let pb := projBits (outBagAt c s) W b
      ArrRuns w (twCalcTabAddr rP twDO rG3 rOut) ρ p A
        (setR ρ rOut (twTabBase c s + twCellOff c pa pb)) p A (cb B 25000 4) [] := by
    intro rP rOut hrP hrO ρ s hGρ hρT hρA hρB hρP hsMem hDO0 hJ0 hJC0 hX10 hFL0 hQ10 hQ20 hQ30 hQ40 hQ50 hG30 hOut0
    have hslt : s < Ltw c := Nat.lt_trans (parentsAt_lt c t s hsMem) ht
    have hSub : ∀ u, u ∈ outBagAt c s → u ∈ workBagAt c t :=
      mem_workBagAt_of_mem_outBagAt_parent c ht hsMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrP hrO
    rcases hrP with rfl | rfl | rfl <;> rcases hrO with rfl | rfl <;>
    · simp only [W, ← hρP, ← hρT, ← hρA, ← hρB]
      refine twCalcTabAddr_spec c B _ twDO rG3 _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ρ p A hGρ.clean hOwn
        ⟨hGρ.hM, hGρ.hL, hGρ.hB, hGρ.hD, hGρ.hTBYTES, hGρ.hSTRIDE⟩
        ⟨hJ0, hJC0, hX10, hFL0, hQ10, hQ20, hQ30, hQ40, hQ50, hDO0, hG30, hOut0⟩
        ?_ ?_ ?_ ?_ ?_
      all_goals first | decide | omega | (rw [hρP, hρT]; exact hSub) | exact ⟨by omega, by omega⟩
  -- Dispatch on twNP using twIfEArr
  have hNPle : σ twNP ≤ 3 := by rw [hP.1]; exact parentsAt_length_le c t
  have hIfCost0 : cb B (Ex.reg twNP).cc (Ex.reg twNP).dd + (6 * B + 6 + 1) + (cb B 345000 4 + 10) ≤ cb B 350000 4 := by
    have ha : cb B (Ex.reg twNP).cc (Ex.reg twNP).dd ≤ cb B 100 4 := Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
    have hb : 6 * B + 17 ≤ cb B 100 4 := Nat.le_trans (cb_lin 6 17 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
    unfold cb at *; omega
  unfold twEmitMergeProd
  refine (twIfEArr_spec (w := w) B (cb B 345000 4) (.reg twNP) _ _ σ σ p p A A (E (Wtw c) prodNG)
    hG.clean (by decide) (by simp [Ex.AllLe]; omega)
    hZ.2.2.2.2.2.2.2.2.1 hZ.2.2.2.2.2.2.2.2.2.2.2.2 hZ.2.2.2.2.2.2.2.2.1 hZ.2.2.2.2.2.2.2.2.2.2.2.2
    (fun h0 => by
      simp only [Ex.eval] at h0
      have hpsNil : ps = [] := List.eq_nil_of_length_eq_zero (by have := hP.1; omega)
      have hProdEq : prodNG = copyG condW dst := by simp [prodNG, hpsNil]
      rw [hProdEq]
      have hCW := twCountWork_spec c B rM twX1 (by decide) (by decide)
        ⟨by decide, by decide, by decide, by decide⟩
        ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
        σ p A hG.clean hG.hM hG.hL
        ⟨hZ.2.1, hZ.2.2.1, hZ.2.2.2.2.2.2.2.2.1, hZ.2.2.2.1⟩ ht (Nat.le_of_eq hG.hM)
        (fun u => hOwn.2.1 (σ twT) ht u) (by omega)
      rw [hG.hM, twCountWork_M_eq c ht] at hCW
      let σ1 := setR σ twX1 W.length
      have hG1 : HasTWG c σ1 := hG.setR twX1 (by decide) W.length
      have hc1 := hCondW_ok σ1 hG1 (by simp (disch := decide) only [σ1, setR_other]; rfl)
        (by simp (disch := decide) only [σ1, setR_other]; rfl)
        (by simp (disch := decide) only [σ1, setR_other]; rfl) (by simp only [σ1, setR_same])
      have hSet1 := setE_spec (w := w) B rG1 (by decide) eTwCondW (by decide) σ1 p hG1.clean hc1.1
        (by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.1]; exact Nat.zero_le _)
      rw [hc1.2] at hSet1
      let σ2 := setR σ1 rG1 condW
      have hG2 : HasTWG c σ2 := hG1.setR rG1 (by decide) condW
      have hd2 := hDst_ok σ2 hG2 (by simp (disch := decide) only [σ2, σ1, setR_other]; rfl)
        (by simp (disch := decide) only [σ2, σ1, setR_other]; rfl)
        (by simp (disch := decide) only [σ2, σ1, setR_other]; rfl)
      have hSet2 := setE_spec (w := w) B rG2 (by decide) eTwMergeDst (by decide) σ2 p hG2.clean hd2.1
        (by simp (disch := decide) only [σ2, σ1, setR_other, hZ.2.2.2.2.2.2.1]; exact Nat.zero_le _)
      rw [hd2.2] at hSet2
      let σ3 := setR σ2 rG2 dst
      have hG3 : HasTWG c σ3 := hG2.setR rG2 (by decide) dst
      have hCp := copyM_spec (w := w) B (.reg rG1) (.reg rG2) (by decide) (by decide) σ3 p hG3.clean
        (by simp (disch := decide) only [Ex.AllLe, σ3, σ2, setR_other, setR_same]; omega)
        (by simp (disch := decide) only [Ex.AllLe, σ3, setR_same]; omega)
        (by rw [hG3.hW]; simp (disch := decide) only [Ex.eval, σ3, σ2, setR_other, setR_same]; omega)
      have hCp' : Runs w (copyM (.reg rG1) (.reg rG2)) σ3 p σ3 p (cb B 6000 2) (E (Wtw c) (copyG condW dst)) := by
        rw [hG3.hW] at hCp; simpa (disch := decide) only [Ex.eval, σ3, σ2, setR_other, setR_same] using hCp
      have hC1 := clear_spec (w := w) rG1 σ3 p
      have hC2 := clear_spec (w := w) rG2 (setR σ3 rG1 0) p
      have hC3 := clear_spec (w := w) twX1 (setR (setR σ3 rG1 0) rG2 0) p
      have hEndEq : setR (setR (setR σ3 rG1 0) rG2 0) twX1 0 = σ := by
        funext r
        by_cases hr1 : r = twX1
        · subst hr1; simp [setR_same, hZ.2.2.2.1]
        · by_cases hr2 : r = rG2
          · subst hr2; simp [setR_other _ _ hr1, setR_same, hZ.2.2.2.2.2.2.1]
          · by_cases hr3 : r = rG1
            · subst hr3; simp [setR_other _ _ hr1, setR_other _ _ hr2, setR_same, hZ.2.2.2.2.2.1]
            · simp [σ3, σ2, σ1, setR_other _ _ hr1, setR_other _ _ hr2, setR_other _ _ hr3]
      have hBase := hSet1.seq (hSet2.seq (hCp'.seq (hC1.seq (hC2.seq hC3))))
      rw [hEndEq] at hBase
      refine ArrRuns.out ((hCW.seq (ArrRuns.of_base A hBase)).mono ?_) (by simp)
      have h1 : cb B (eTwCondW.cc + 20) (max eTwCondW.dd 1) ≤ cb B 1000 4 := Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
      have h2 : cb B (eTwMergeDst.cc + 20) (max eTwMergeDst.dd 1) ≤ cb B 1000 4 := Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
      have h3 : cb B 2000 3 ≤ cb B 2000 4 := cb_d (by decide)
      have h4 : cb B 6000 2 ≤ cb B 6000 4 := cb_d (by decide)
      have hClr : (6 * σ3 rG1 + 2) + ((6 * (setR σ3 rG1 0) rG2 + 2) + (6 * (setR (setR σ3 rG1 0) rG2 0) twX1 + 2)) ≤ cb B 500 4 := by
        have e1 : σ3 rG1 = condW := by simp (disch := decide) only [σ3, σ2, setR_other, setR_same]
        have e2 : (setR σ3 rG1 0) rG2 = dst := by simp (disch := decide) only [σ3, setR_other, setR_same]
        have e3 : (setR (setR σ3 rG1 0) rG2 0) twX1 = W.length := by simp (disch := decide) only [σ3, σ2, σ1, setR_other, setR_same]
        rw [e1, e2, e3]
        exact Nat.le_trans (show (6 * condW + 2) + ((6 * dst + 2) + (6 * W.length + 2)) ≤ 18 * B + 6 by omega)
          (Nat.le_trans (cb_lin 18 6 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide))))
      unfold cb at *; omega)
    (fun hnz0 => by
      simp only [Ex.eval] at hnz0
      have hIfCost1 : cb B (twEqC twNP 1).cc (twEqC twNP 1).dd + (6 * B + 6 + 1) + (cb B 340000 4 + 10) ≤ cb B 345000 4 := by
        have ha : cb B (twEqC twNP 1).cc (twEqC twNP 1).dd ≤ cb B 500 4 := Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
        have hb : 6 * B + 17 ≤ cb B 100 4 := Nat.le_trans (cb_lin 6 17 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
        unfold cb at *; omega
      refine (twIfEArr_spec (w := w) B (cb B 340000 4) (twEqC twNP 1) _ _ σ σ p p A A (E (Wtw c) prodNG)
        hG.clean (by decide) (by simp only [twEqC, Ex.AllLe, Ex.eval]; repeat (any_goals first | apply And.intro | omega))
        hZ.2.2.2.2.2.2.2.2.1 hZ.2.2.2.2.2.2.2.2.2.2.2.2 hZ.2.2.2.2.2.2.2.2.1 hZ.2.2.2.2.2.2.2.2.2.2.2.2
        (fun h1 => by
          simp only [twEqC, Ex.eval] at h1
          have hlen1 : ps.length = 1 := by have := hP.1; omega
          rcases hps : ps with _ | ⟨s1, _ | ⟨_, _⟩⟩
          · rw [hps] at hlen1; simp at hlen1
          · have hs1Eq : σ twP0 = s1 := hP.2.1 s1 (by change ps[0]? = some s1; rw [hps]; rfl)
            have hs1Mem : s1 ∈ ps := by rw [hps]; exact List.mem_cons_self ..
            have hslt : s1 < Ltw c := Nat.lt_trans (parentsAt_lt c t s1 hs1Mem) ht
            have hProdEq : prodNG =
                andRegG (Btw c) condW
                  (twTabBase c s1 + twCellOff c (projBits (outBagAt c s1) W a) (projBits (outBagAt c s1) W b)) dst := by
              simp [prodNG, hps]
            rw [hProdEq]
            let r1 := twTabBase c s1 + twCellOff c (projBits (outBagAt c s1) W a) (projBits (outBagAt c s1) W b)
            have hr1le : r1 + Btw c ≤ Wtw c := hTabAddrLe s1 hslt _ (hProjLt s1).1 _ (hProjLt s1).2
            have hA1 := hCalcAddr twP0 rG2 (by simp) (by simp) σ s1 hG rfl rfl rfl hs1Eq hs1Mem
              hZ.1 hZ.2.1 hZ.2.2.1 hZ.2.2.2.1 hZ.2.2.2.2.1
              hZ.2.2.2.2.2.2.2.2.1 hZ.2.2.2.2.2.2.2.2.2.1 hZ.2.2.2.2.2.2.2.2.2.2.1
              hZ.2.2.2.2.2.2.2.2.2.2.2.1 hZ.2.2.2.2.2.2.2.2.2.2.2.2 hZ.2.2.2.2.2.2.2.1 hZ.2.2.2.2.2.2.1
            have hA2 := hEmitAnd (setR σ rG2 r1) r1 (hG.setR rG2 (by decide) r1)
              (by simp (disch := decide) only [setR_other]; rfl)
              (by simp (disch := decide) only [setR_other]; rfl)
              (by simp (disch := decide) only [setR_other]; rfl)
              (by simp (disch := decide) only [setR_other, hZ.2.1])
              (by simp (disch := decide) only [setR_other, hZ.2.2.1])
              (by simp (disch := decide) only [setR_other, hZ.2.2.2.1])
              (by simp (disch := decide) only [setR_other, hZ.2.2.2.2.2.1])
              (by simp only [setR_same])
              (by simp (disch := decide) only [setR_other, hZ.2.2.2.2.2.2.2.1])
              (by simp (disch := decide) only [setR_other, hZ.2.2.2.2.2.2.2.2.1])
              (by simp (disch := decide) only [setR_other, hZ.2.2.2.2.2.2.2.2.2.1])
              (by simp (disch := decide) only [setR_other, hZ.2.2.2.2.2.2.2.2.2.2.1])
              hr1le
            have hEnd : setR (setR σ rG2 r1) rG2 0 = σ := by
              rw [setR_setR, setR_of_eq σ rG2 0 hZ.2.2.2.2.2.2.1]
            rw [hEnd] at hA2
            refine ArrRuns.out ((hA1.seq hA2).mono ?_) (List.nil_append _)
            have h2 : cb B 15000 3 ≤ cb B 15000 4 := cb_d (by decide)
            unfold cb at *; omega
          · rw [hps] at hlen1; simp at hlen1)
        (fun hnz1 => by
          simp only [twEqC, Ex.eval] at hnz1
          have hIfCost2 : cb B (twEqC twNP 2).cc (twEqC twNP 2).dd + (6 * B + 6 + 1) + (cb B 335000 4 + 10) ≤ cb B 340000 4 := by
            have ha : cb B (twEqC twNP 2).cc (twEqC twNP 2).dd ≤ cb B 500 4 := Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
            have hb : 6 * B + 17 ≤ cb B 100 4 := Nat.le_trans (cb_lin 6 17 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
            unfold cb at *; omega
          refine (twIfEArr_spec (w := w) B (cb B 335000 4) (twEqC twNP 2) _ _ σ σ p p A A (E (Wtw c) prodNG)
            hG.clean (by decide) (by simp only [twEqC, Ex.AllLe, Ex.eval]; repeat (any_goals first | apply And.intro | omega))
            hZ.2.2.2.2.2.2.2.2.1 hZ.2.2.2.2.2.2.2.2.2.2.2.2 hZ.2.2.2.2.2.2.2.2.1 hZ.2.2.2.2.2.2.2.2.2.2.2.2
            (fun h2 => by
              simp only [twEqC, Ex.eval] at h2
              have hlen2 : ps.length = 2 := by have := hP.1; omega
              rcases hps : ps with _ | ⟨s1, _ | ⟨s2, _ | ⟨_, _⟩⟩⟩
              · rw [hps] at hlen2; simp at hlen2
              · rw [hps] at hlen2; simp at hlen2
              · have hs1Eq : σ twP0 = s1 := hP.2.1 s1 (by change ps[0]? = some s1; rw [hps]; rfl)
                have hs2Eq : σ twP1 = s2 := hP.2.2.1 s2 (by change ps[1]? = some s2; rw [hps]; rfl)
                have hs1Mem : s1 ∈ ps := by rw [hps]; exact List.mem_cons_self ..
                have hs2Mem : s2 ∈ ps := by rw [hps]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
                have hs1lt : s1 < Ltw c := Nat.lt_trans (parentsAt_lt c t s1 hs1Mem) ht
                have hs2lt : s2 < Ltw c := Nat.lt_trans (parentsAt_lt c t s2 hs2Mem) ht
                let r1 := twTabBase c s1 + twCellOff c (projBits (outBagAt c s1) W a) (projBits (outBagAt c s1) W b)
                let r2 := twTabBase c s2 + twCellOff c (projBits (outBagAt c s2) W a) (projBits (outBagAt c s2) W b)
                have hr1le : r1 + Btw c ≤ Wtw c := hTabAddrLe s1 hs1lt _ (hProjLt s1).1 _ (hProjLt s1).2
                have hr2le : r2 + Btw c ≤ Wtw c := hTabAddrLe s2 hs2lt _ (hProjLt s2).1 _ (hProjLt s2).2
                have hProdEq : prodNG = mulRegG (Btw c) r1 r2 m1 ++ andRegG (Btw c) condW (mulOut (Btw c) m1) dst := by
                  simp [prodNG, hps, r1, r2]
                rw [hProdEq, E_append]
                have hA1 := hCalcAddr twP0 rG1 (by simp) (by simp) σ s1 hG rfl rfl rfl hs1Eq hs1Mem
                  hZ.1 hZ.2.1 hZ.2.2.1 hZ.2.2.2.1 hZ.2.2.2.2.1
                  hZ.2.2.2.2.2.2.2.2.1 hZ.2.2.2.2.2.2.2.2.2.1 hZ.2.2.2.2.2.2.2.2.2.2.1
                  hZ.2.2.2.2.2.2.2.2.2.2.2.1 hZ.2.2.2.2.2.2.2.2.2.2.2.2 hZ.2.2.2.2.2.2.2.1 hZ.2.2.2.2.2.1
                let σ1 := setR σ rG1 r1
                have hG1 : HasTWG c σ1 := hG.setR rG1 (by decide) r1
                have hA2 := hCalcAddr twP1 rG2 (by simp) (by simp) σ1 s2 hG1
                  (by simp (disch := decide) only [σ1, setR_other]; rfl)
                  (by simp (disch := decide) only [σ1, setR_other]; rfl)
                  (by simp (disch := decide) only [σ1, setR_other]; rfl)
                  (by simp (disch := decide) only [σ1, setR_other, hs2Eq]) hs2Mem
                  (by simp (disch := decide) only [σ1, setR_other, hZ.1])
                  (by simp (disch := decide) only [σ1, setR_other, hZ.2.1])
                  (by simp (disch := decide) only [σ1, setR_other, hZ.2.2.1])
                  (by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.1])
                  (by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.1])
                  (by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.2.1])
                  (by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.1])
                  (by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.1])
                  (by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.1])
                  (by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2])
                  (by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.1])
                  (by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.1])
                let σ2 := setR σ1 rG2 r2
                have hG2 : HasTWG c σ2 := hG1.setR rG2 (by decide) r2
                have hm1ok := hM1_ok σ2 hG2 (by simp (disch := decide) only [σ2, σ1, setR_other]; rfl)
                  (by simp (disch := decide) only [σ2, σ1, setR_other]; rfl)
                  (by simp (disch := decide) only [σ2, σ1, setR_other]; rfl)
                have hSetM1 := setE_spec (w := w) B rG3 (by decide) eTwM1 (by decide) σ2 p hG2.clean hm1ok.1
                  (by simp (disch := decide) only [σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.1]; exact Nat.zero_le _)
                rw [hm1ok.2] at hSetM1
                let σ3 := setR σ2 rG3 m1
                have hG3 : HasTWG c σ3 := hG2.setR rG3 (by decide) m1
                have hMul := twEmitMulReg_spec (w := w) B σ3 p hG3.clean
                  ⟨by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hZ.2.1],
                   by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hZ.2.2.1],
                   by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hZ.1],
                   by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hZ.2.2.2.1],
                   by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hZ.2.2.2.2.1],
                   by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.1],
                   by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.1],
                   by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.1],
                   by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.1],
                   by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2]⟩
                  (by rw [hG3.hB, hG3.hC]; rfl)
                  (by rw [hG3.hB, hG3.hC, hG3.hW]; simp (disch := decide) only [σ3, σ2, σ1, setR_other, setR_same]
                      have : MULSTRIDE (Btw c) = MULStw c := rfl; omega)
                have hMul' : Runs w twEmitMulReg σ3 p σ3 p (cb B 100000 4) (E (Wtw c) (mulRegG (Btw c) r1 r2 m1)) := by
                  rw [hG3.hB, hG3.hW] at hMul; simpa (disch := decide) only [σ3, σ2, σ1, setR_other, setR_same] using hMul
                have hC1 := clear_spec (w := w) rG1 σ3 p
                have hC2 := clear_spec (w := w) rG2 (setR σ3 rG1 0) p
                let σ4 := setR (setR σ3 rG1 0) rG2 0
                have hG4 : HasTWG c σ4 := (hG3.setR rG1 (by decide) 0).setR rG2 (by decide) 0
                have hmook := hMulOut_ok σ4 m1 hG4 (by simp (disch := decide) only [σ4, σ3, setR_other, setR_same]) hm1le
                have hSetMO := setE_spec (w := w) B rG2 (by decide) (eTwMulOut rG3) (by decide) σ4 p hG4.clean hmook.1
                  (by simp only [σ4, setR_same]; exact Nat.zero_le _)
                rw [hmook.2] at hSetMO
                have hC3 := clear_spec (w := w) rG3 (setR σ4 rG2 (mulOut (Btw c) m1)) p
                let σ5 := setR (setR σ4 rG2 (mulOut (Btw c) m1)) rG3 0
                have hσ5Eq : σ5 = setR σ rG2 (mulOut (Btw c) m1) := by
                  funext r
                  by_cases hr3 : r = rG3
                  · subst hr3; simp [σ5, setR_same, setR_other _ _ (by decide : rG3 ≠ rG2), hZ.2.2.2.2.2.2.2.1]
                  · by_cases hr2 : r = rG2
                    · subst hr2; simp [σ5, setR_other _ _ hr3, setR_same]
                    · by_cases hr1 : r = rG1
                      · subst hr1; simp [σ5, σ4, setR_other _ _ hr3, setR_other _ _ hr2, setR_same, hZ.2.2.2.2.2.1]
                      · simp [σ5, σ4, σ3, σ2, σ1, setR_other _ _ hr3, setR_other _ _ hr2, setR_other _ _ hr1]
                have hBase := hSetM1.seq (hMul'.seq (hC1.seq (hC2.seq (hSetMO.seq hC3))))
                rw [show setR (setR σ4 rG2 (mulOut (Btw c) m1)) rG3 0 = setR σ rG2 (mulOut (Btw c) m1) from hσ5Eq] at hBase
                have hA3 := hEmitAnd (setR σ rG2 (mulOut (Btw c) m1)) (mulOut (Btw c) m1)
                  (hG.setR rG2 (by decide) _)
                  (by simp (disch := decide) only [setR_other]; rfl)
                  (by simp (disch := decide) only [setR_other]; rfl)
                  (by simp (disch := decide) only [setR_other]; rfl)
                  (by simp (disch := decide) only [setR_other, hZ.2.1])
                  (by simp (disch := decide) only [setR_other, hZ.2.2.1])
                  (by simp (disch := decide) only [setR_other, hZ.2.2.2.1])
                  (by simp (disch := decide) only [setR_other, hZ.2.2.2.2.2.1])
                  (by simp only [setR_same])
                  (by simp (disch := decide) only [setR_other, hZ.2.2.2.2.2.2.2.1])
                  (by simp (disch := decide) only [setR_other, hZ.2.2.2.2.2.2.2.2.1])
                  (by simp (disch := decide) only [setR_other, hZ.2.2.2.2.2.2.2.2.2.1])
                  (by simp (disch := decide) only [setR_other, hZ.2.2.2.2.2.2.2.2.2.2.1])
                  (hMulOutLe m1 hm1le)
                have hEnd : setR (setR σ rG2 (mulOut (Btw c) m1)) rG2 0 = σ := by
                  rw [setR_setR, setR_of_eq σ rG2 0 hZ.2.2.2.2.2.2.1]
                rw [hEnd] at hA3
                refine ArrRuns.out ((hA1.seq (hA2.seq ((ArrRuns.of_base A hBase).seq hA3))).mono ?_) (by simp)
                have h1 : cb B (eTwM1.cc + 20) (max eTwM1.dd 1) ≤ cb B 1000 4 := Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
                have h2 : cb B ((eTwMulOut rG3).cc + 20) (max (eTwMulOut rG3).dd 1) ≤ cb B 1000 4 := Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
                have h3 : cb B 15000 3 ≤ cb B 15000 4 := cb_d (by decide)
                have hClr : (6 * σ3 rG1 + 2) + ((6 * (setR σ3 rG1 0) rG2 + 2) + (6 * (setR σ4 rG2 (mulOut (Btw c) m1)) rG3 + 2)) ≤ cb B 500 4 := by
                  have e1 : σ3 rG1 = r1 := by simp (disch := decide) only [σ3, σ2, σ1, setR_other, setR_same]
                  have e2 : (setR σ3 rG1 0) rG2 = r2 := by simp (disch := decide) only [σ3, σ2, setR_other, setR_same]
                  have e3 : (setR σ4 rG2 (mulOut (Btw c) m1)) rG3 = m1 := by simp (disch := decide) only [σ4, σ3, setR_other, setR_same]
                  rw [e1, e2, e3]
                  exact Nat.le_trans (show (6 * r1 + 2) + ((6 * r2 + 2) + (6 * m1 + 2)) ≤ 18 * B + 6 by omega)
                    (Nat.le_trans (cb_lin 18 6 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide))))
                unfold cb at *; omega
              · rw [hps] at hlen2; simp at hlen2)
            (fun hnz2 => by
              simp only [twEqC, Ex.eval] at hnz2
              have hlen3 : ps.length = 3 := by omega
              rcases hps : ps with _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, rest⟩⟩⟩
              · rw [hps] at hlen3; simp at hlen3
              · rw [hps] at hlen3; simp at hlen3
              · rw [hps] at hlen3; simp at hlen3
              · have hs1Eq : σ twP0 = s1 := hP.2.1 s1 (by change ps[0]? = some s1; rw [hps]; rfl)
                have hs2Eq : σ twP1 = s2 := hP.2.2.1 s2 (by change ps[1]? = some s2; rw [hps]; rfl)
                have hs3Eq : σ twP2 = s3 := hP.2.2.2 s3 (by change ps[2]? = some s3; rw [hps]; rfl)
                have hs1Mem : s1 ∈ ps := by rw [hps]; exact List.mem_cons_self ..
                have hs2Mem : s2 ∈ ps := by rw [hps]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
                have hs3Mem : s3 ∈ ps := by rw [hps]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
                have hs1lt : s1 < Ltw c := Nat.lt_trans (parentsAt_lt c t s1 hs1Mem) ht
                have hs2lt : s2 < Ltw c := Nat.lt_trans (parentsAt_lt c t s2 hs2Mem) ht
                have hs3lt : s3 < Ltw c := Nat.lt_trans (parentsAt_lt c t s3 hs3Mem) ht
                let r1 := twTabBase c s1 + twCellOff c (projBits (outBagAt c s1) W a) (projBits (outBagAt c s1) W b)
                let r2 := twTabBase c s2 + twCellOff c (projBits (outBagAt c s2) W a) (projBits (outBagAt c s2) W b)
                let r3 := twTabBase c s3 + twCellOff c (projBits (outBagAt c s3) W a) (projBits (outBagAt c s3) W b)
                have hr1le : r1 + Btw c ≤ Wtw c := hTabAddrLe s1 hs1lt _ (hProjLt s1).1 _ (hProjLt s1).2
                have hr2le : r2 + Btw c ≤ Wtw c := hTabAddrLe s2 hs2lt _ (hProjLt s2).1 _ (hProjLt s2).2
                have hr3le : r3 + Btw c ≤ Wtw c := hTabAddrLe s3 hs3lt _ (hProjLt s3).1 _ (hProjLt s3).2
                have hProdEq : prodNG =
                    mulRegG (Btw c) r1 r2 m1 ++
                    mulRegG (Btw c) (mulOut (Btw c) m1) r3 m2 ++
                    andRegG (Btw c) condW (mulOut (Btw c) m2) dst := by
                  simp [prodNG, hps, r1, r2, r3]
                rw [hProdEq, E_append, E_append]
                have hA1 := hCalcAddr twP0 rG1 (by simp) (by simp) σ s1 hG rfl rfl rfl hs1Eq hs1Mem
                  hZ.1 hZ.2.1 hZ.2.2.1 hZ.2.2.2.1 hZ.2.2.2.2.1
                  hZ.2.2.2.2.2.2.2.2.1 hZ.2.2.2.2.2.2.2.2.2.1 hZ.2.2.2.2.2.2.2.2.2.2.1
                  hZ.2.2.2.2.2.2.2.2.2.2.2.1 hZ.2.2.2.2.2.2.2.2.2.2.2.2 hZ.2.2.2.2.2.2.2.1 hZ.2.2.2.2.2.1
                let σ1 := setR σ rG1 r1
                have hG1 : HasTWG c σ1 := hG.setR rG1 (by decide) r1
                have hA2 := hCalcAddr twP1 rG2 (by simp) (by simp) σ1 s2 hG1
                  (by simp (disch := decide) only [σ1, setR_other]; rfl)
                  (by simp (disch := decide) only [σ1, setR_other]; rfl)
                  (by simp (disch := decide) only [σ1, setR_other]; rfl)
                  (by simp (disch := decide) only [σ1, setR_other, hs2Eq]) hs2Mem
                  (by simp (disch := decide) only [σ1, setR_other, hZ.1])
                  (by simp (disch := decide) only [σ1, setR_other, hZ.2.1])
                  (by simp (disch := decide) only [σ1, setR_other, hZ.2.2.1])
                  (by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.1])
                  (by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.1])
                  (by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.2.1])
                  (by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.1])
                  (by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.1])
                  (by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.1])
                  (by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2])
                  (by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.1])
                  (by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.1])
                let σ2 := setR σ1 rG2 r2
                have hG2 : HasTWG c σ2 := hG1.setR rG2 (by decide) r2
                have hm1ok := hM1_ok σ2 hG2 (by simp (disch := decide) only [σ2, σ1, setR_other]; rfl)
                  (by simp (disch := decide) only [σ2, σ1, setR_other]; rfl)
                  (by simp (disch := decide) only [σ2, σ1, setR_other]; rfl)
                have hSetM1 := setE_spec (w := w) B rG3 (by decide) eTwM1 (by decide) σ2 p hG2.clean hm1ok.1
                  (by simp (disch := decide) only [σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.1]; exact Nat.zero_le _)
                rw [hm1ok.2] at hSetM1
                let σ3 := setR σ2 rG3 m1
                have hG3 : HasTWG c σ3 := hG2.setR rG3 (by decide) m1
                have hMul1 := twEmitMulReg_spec (w := w) B σ3 p hG3.clean
                  ⟨by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hZ.2.1],
                   by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hZ.2.2.1],
                   by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hZ.1],
                   by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hZ.2.2.2.1],
                   by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hZ.2.2.2.2.1],
                   by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.1],
                   by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.1],
                   by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.1],
                   by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.1],
                   by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2]⟩
                  (by rw [hG3.hB, hG3.hC]; rfl)
                  (by rw [hG3.hB, hG3.hC, hG3.hW]; simp (disch := decide) only [σ3, σ2, σ1, setR_other, setR_same]
                      have : MULSTRIDE (Btw c) = MULStw c := rfl; omega)
                have hMul1' : Runs w twEmitMulReg σ3 p σ3 p (cb B 100000 4) (E (Wtw c) (mulRegG (Btw c) r1 r2 m1)) := by
                  rw [hG3.hB, hG3.hW] at hMul1; simpa (disch := decide) only [σ3, σ2, σ1, setR_other, setR_same] using hMul1
                have hC1a := clear_spec (w := w) rG1 σ3 p
                have hC2a := clear_spec (w := w) rG2 (setR σ3 rG1 0) p
                let σ4 := setR (setR σ3 rG1 0) rG2 0
                have hG4 : HasTWG c σ4 := (hG3.setR rG1 (by decide) 0).setR rG2 (by decide) 0
                have hmo1ok := hMulOut_ok σ4 m1 hG4 (by simp (disch := decide) only [σ4, σ3, setR_other, setR_same]) hm1le
                have hSetMO1 := setE_spec (w := w) B rG1 (by decide) (eTwMulOut rG3) (by decide) σ4 p hG4.clean hmo1ok.1
                  (by simp (disch := decide) only [σ4, setR_other, setR_same]; exact Nat.zero_le _)
                rw [hmo1ok.2] at hSetMO1
                have hC3a := clear_spec (w := w) rG3 (setR σ4 rG1 (mulOut (Btw c) m1)) p
                let σ5 := setR (setR σ4 rG1 (mulOut (Btw c) m1)) rG3 0
                have hσ5Eq : σ5 = setR σ rG1 (mulOut (Btw c) m1) := by
                  funext r
                  by_cases hr3 : r = rG3
                  · subst hr3; simp [σ5, setR_same, setR_other _ _ (by decide : rG3 ≠ rG1), hZ.2.2.2.2.2.2.2.1]
                  · by_cases hr1 : r = rG1
                    · subst hr1; simp [σ5, setR_other _ _ hr3, setR_same]
                    · by_cases hr2 : r = rG2
                      · subst hr2; simp [σ5, σ4, setR_other _ _ hr3, setR_other _ _ hr1, setR_same, hZ.2.2.2.2.2.2.1]
                      · simp [σ5, σ4, σ3, σ2, σ1, setR_other _ _ hr3, setR_other _ _ hr1, setR_other _ _ hr2]
                have hBase1 := hSetM1.seq (hMul1'.seq (hC1a.seq (hC2a.seq (hSetMO1.seq hC3a))))
                rw [show setR (setR σ4 rG1 (mulOut (Btw c) m1)) rG3 0 = setR σ rG1 (mulOut (Btw c) m1) from hσ5Eq] at hBase1
                let ρ1 := setR σ rG1 (mulOut (Btw c) m1)
                have hGρ1 : HasTWG c ρ1 := hG.setR rG1 (by decide) _
                have hA3 := hCalcAddr twP2 rG2 (by simp) (by simp) ρ1 s3 hGρ1
                  (by simp (disch := decide) only [ρ1, setR_other]; rfl)
                  (by simp (disch := decide) only [ρ1, setR_other]; rfl)
                  (by simp (disch := decide) only [ρ1, setR_other]; rfl)
                  (by simp (disch := decide) only [ρ1, setR_other, hs3Eq]) hs3Mem
                  (by simp (disch := decide) only [ρ1, setR_other, hZ.1])
                  (by simp (disch := decide) only [ρ1, setR_other, hZ.2.1])
                  (by simp (disch := decide) only [ρ1, setR_other, hZ.2.2.1])
                  (by simp (disch := decide) only [ρ1, setR_other, hZ.2.2.2.1])
                  (by simp (disch := decide) only [ρ1, setR_other, hZ.2.2.2.2.1])
                  (by simp (disch := decide) only [ρ1, setR_other, hZ.2.2.2.2.2.2.2.2.1])
                  (by simp (disch := decide) only [ρ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.1])
                  (by simp (disch := decide) only [ρ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.1])
                  (by simp (disch := decide) only [ρ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.1])
                  (by simp (disch := decide) only [ρ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2])
                  (by simp (disch := decide) only [ρ1, setR_other, hZ.2.2.2.2.2.2.2.1])
                  (by simp (disch := decide) only [ρ1, setR_other, hZ.2.2.2.2.2.2.1])
                let ρ2 := setR ρ1 rG2 r3
                have hGρ2 : HasTWG c ρ2 := hGρ1.setR rG2 (by decide) r3
                have hm2ok := hM2_ok ρ2 hGρ2 (by simp (disch := decide) only [ρ2, ρ1, setR_other]; rfl)
                  (by simp (disch := decide) only [ρ2, ρ1, setR_other]; rfl)
                  (by simp (disch := decide) only [ρ2, ρ1, setR_other]; rfl)
                have hSetM2 := setE_spec (w := w) B rG3 (by decide) eTwM2 (by decide) ρ2 p hGρ2.clean hm2ok.1
                  (by simp (disch := decide) only [ρ2, ρ1, setR_other, hZ.2.2.2.2.2.2.2.1]; exact Nat.zero_le _)
                rw [hm2ok.2] at hSetM2
                let ρ3 := setR ρ2 rG3 m2
                have hGρ3 : HasTWG c ρ3 := hGρ2.setR rG3 (by decide) m2
                have hMul2 := twEmitMulReg_spec (w := w) B ρ3 p hGρ3.clean
                  ⟨by simp (disch := decide) only [ρ3, ρ2, ρ1, setR_other, hZ.2.1],
                   by simp (disch := decide) only [ρ3, ρ2, ρ1, setR_other, hZ.2.2.1],
                   by simp (disch := decide) only [ρ3, ρ2, ρ1, setR_other, hZ.1],
                   by simp (disch := decide) only [ρ3, ρ2, ρ1, setR_other, hZ.2.2.2.1],
                   by simp (disch := decide) only [ρ3, ρ2, ρ1, setR_other, hZ.2.2.2.2.1],
                   by simp (disch := decide) only [ρ3, ρ2, ρ1, setR_other, hZ.2.2.2.2.2.2.2.2.1],
                   by simp (disch := decide) only [ρ3, ρ2, ρ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.1],
                   by simp (disch := decide) only [ρ3, ρ2, ρ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.1],
                   by simp (disch := decide) only [ρ3, ρ2, ρ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.1],
                   by simp (disch := decide) only [ρ3, ρ2, ρ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2]⟩
                  (by rw [hGρ3.hB, hGρ3.hC]; rfl)
                  (by rw [hGρ3.hB, hGρ3.hC, hGρ3.hW]; simp (disch := decide) only [ρ3, ρ2, ρ1, setR_other, setR_same]
                      have : MULSTRIDE (Btw c) = MULStw c := rfl
                      have := hMulOutLe m1 hm1le; omega)
                have hMul2' : Runs w twEmitMulReg ρ3 p ρ3 p (cb B 100000 4) (E (Wtw c) (mulRegG (Btw c) (mulOut (Btw c) m1) r3 m2)) := by
                  rw [hGρ3.hB, hGρ3.hW] at hMul2; simpa (disch := decide) only [ρ3, ρ2, ρ1, setR_other, setR_same] using hMul2
                have hC1b := clear_spec (w := w) rG1 ρ3 p
                have hC2b := clear_spec (w := w) rG2 (setR ρ3 rG1 0) p
                let ρ4 := setR (setR ρ3 rG1 0) rG2 0
                have hGρ4 : HasTWG c ρ4 := (hGρ3.setR rG1 (by decide) 0).setR rG2 (by decide) 0
                have hmo2ok := hMulOut_ok ρ4 m2 hGρ4 (by simp (disch := decide) only [ρ4, ρ3, setR_other, setR_same]) hm2le
                have hSetMO2 := setE_spec (w := w) B rG2 (by decide) (eTwMulOut rG3) (by decide) ρ4 p hGρ4.clean hmo2ok.1
                  (by simp only [ρ4, setR_same]; exact Nat.zero_le _)
                rw [hmo2ok.2] at hSetMO2
                have hC3b := clear_spec (w := w) rG3 (setR ρ4 rG2 (mulOut (Btw c) m2)) p
                let ρ5 := setR (setR ρ4 rG2 (mulOut (Btw c) m2)) rG3 0
                have hρ5Eq : ρ5 = setR σ rG2 (mulOut (Btw c) m2) := by
                  funext r
                  by_cases hr3 : r = rG3
                  · subst hr3; simp [ρ5, setR_same, setR_other _ _ (by decide : rG3 ≠ rG2), hZ.2.2.2.2.2.2.2.1]
                  · by_cases hr2 : r = rG2
                    · subst hr2; simp [ρ5, setR_other _ _ hr3, setR_same]
                    · by_cases hr1 : r = rG1
                      · subst hr1; simp [ρ5, ρ4, setR_other _ _ hr3, setR_other _ _ hr2, setR_same, hZ.2.2.2.2.2.1]
                      · simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other _ _ hr3, setR_other _ _ hr2, setR_other _ _ hr1]
                have hBase2 := hSetM2.seq (hMul2'.seq (hC1b.seq (hC2b.seq (hSetMO2.seq hC3b))))
                rw [show setR (setR ρ4 rG2 (mulOut (Btw c) m2)) rG3 0 = setR σ rG2 (mulOut (Btw c) m2) from hρ5Eq] at hBase2
                have hA4 := hEmitAnd (setR σ rG2 (mulOut (Btw c) m2)) (mulOut (Btw c) m2)
                  (hG.setR rG2 (by decide) _)
                  (by simp (disch := decide) only [setR_other]; rfl)
                  (by simp (disch := decide) only [setR_other]; rfl)
                  (by simp (disch := decide) only [setR_other]; rfl)
                  (by simp (disch := decide) only [setR_other, hZ.2.1])
                  (by simp (disch := decide) only [setR_other, hZ.2.2.1])
                  (by simp (disch := decide) only [setR_other, hZ.2.2.2.1])
                  (by simp (disch := decide) only [setR_other, hZ.2.2.2.2.2.1])
                  (by simp only [setR_same])
                  (by simp (disch := decide) only [setR_other, hZ.2.2.2.2.2.2.2.1])
                  (by simp (disch := decide) only [setR_other, hZ.2.2.2.2.2.2.2.2.1])
                  (by simp (disch := decide) only [setR_other, hZ.2.2.2.2.2.2.2.2.2.1])
                  (by simp (disch := decide) only [setR_other, hZ.2.2.2.2.2.2.2.2.2.2.1])
                  (hMulOutLe m2 hm2le)
                have hEnd : setR (setR σ rG2 (mulOut (Btw c) m2)) rG2 0 = σ := by
                  rw [setR_setR, setR_of_eq σ rG2 0 hZ.2.2.2.2.2.2.1]
                rw [hEnd] at hA4
                refine ArrRuns.out ((hA1.seq (hA2.seq ((ArrRuns.of_base A hBase1).seq (hA3.seq ((ArrRuns.of_base A hBase2).seq hA4))))).mono ?_) (by simp [List.append_assoc])
                have h1 : cb B (eTwM1.cc + 20) (max eTwM1.dd 1) ≤ cb B 1000 4 := Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
                have h2 : cb B (eTwM2.cc + 20) (max eTwM2.dd 1) ≤ cb B 2000 4 := Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
                have h3 : cb B ((eTwMulOut rG3).cc + 20) (max (eTwMulOut rG3).dd 1) ≤ cb B 1000 4 := Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
                have h4 : cb B 15000 3 ≤ cb B 15000 4 := cb_d (by decide)
                have hClra : (6 * σ3 rG1 + 2) + ((6 * (setR σ3 rG1 0) rG2 + 2) + (6 * (setR σ4 rG1 (mulOut (Btw c) m1)) rG3 + 2)) ≤ cb B 500 4 := by
                  have e1 : σ3 rG1 = r1 := by simp (disch := decide) only [σ3, σ2, σ1, setR_other, setR_same]
                  have e2 : (setR σ3 rG1 0) rG2 = r2 := by simp (disch := decide) only [σ3, σ2, setR_other, setR_same]
                  have e3 : (setR σ4 rG1 (mulOut (Btw c) m1)) rG3 = m1 := by simp (disch := decide) only [σ4, σ3, setR_other, setR_same]
                  rw [e1, e2, e3]
                  exact Nat.le_trans (show (6 * r1 + 2) + ((6 * r2 + 2) + (6 * m1 + 2)) ≤ 18 * B + 6 by omega)
                    (Nat.le_trans (cb_lin 18 6 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide))))
                have hClrb : (6 * ρ3 rG1 + 2) + ((6 * (setR ρ3 rG1 0) rG2 + 2) + (6 * (setR ρ4 rG2 (mulOut (Btw c) m2)) rG3 + 2)) ≤ cb B 500 4 := by
                  have e1 : ρ3 rG1 = mulOut (Btw c) m1 := by simp (disch := decide) only [ρ3, ρ2, ρ1, setR_other, setR_same]
                  have e2 : (setR ρ3 rG1 0) rG2 = r3 := by simp (disch := decide) only [ρ3, ρ2, setR_other, setR_same]
                  have e3 : (setR ρ4 rG2 (mulOut (Btw c) m2)) rG3 = m2 := by simp (disch := decide) only [ρ4, ρ3, setR_other, setR_same]
                  have hmo1 : mulOut (Btw c) m1 ≤ Wtw c := by have := hMulOutLe m1 hm1le; omega
                  rw [e1, e2, e3]
                  exact Nat.le_trans (show (6 * mulOut (Btw c) m1 + 2) + ((6 * r3 + 2) + (6 * m2 + 2)) ≤ 18 * B + 6 by omega)
                    (Nat.le_trans (cb_lin 18 6 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide))))
                unfold cb at *; omega)).mono hIfCost2)).mono hIfCost1)).mono hIfCost0

/-- Emit one complete merge cell `twMergeCellNG c t a b`. -/
def twEmitMergeCell : ArrStmt NR :=
  .seq twEmitMergeCond twEmitMergeProd

private theorem twEmitMergeCell_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (σ : Regs NR) (p : Nat) (A : Arrs)
    (hG : HasTWG c σ) (hOwn : OwnerArr c (Ltw c) A)
    (hZ : σ twDO = 0 ∧ σ twJ = 0 ∧ σ twJC = 0 ∧ σ twX1 = 0 ∧
          σ rFL = 0 ∧ σ rG1 = 0 ∧ σ rG2 = 0 ∧ σ rG3 = 0 ∧
          σ cwQ1 = 0 ∧ σ cwQ2 = 0 ∧ σ cwQ3 = 0 ∧ σ cwQ4 = 0 ∧ σ cwQ5 = 0)
    (ht : σ twT < Ltw c) (ha : σ twA < Dtw c) (hb : σ twB < Dtw c)
    (hP : σ twNP = (parentsAt c (σ twT)).length ∧
          (∀ s1, (parentsAt c (σ twT))[0]? = some s1 → σ twP0 = s1) ∧
          (∀ s2, (parentsAt c (σ twT))[1]? = some s2 → σ twP1 = s2) ∧
          (∀ s3, (parentsAt c (σ twT))[2]? = some s3 → σ twP2 = s3))
    (hB : 200 * (Wtw c + STEPtw c + Dtw c + n + c.ancillas + (Ltw c + 1) * Mtw c * (Ltw c + 1) + 100) ≤ B) :
    ArrRuns (encodeQuantumCircuit c) twEmitMergeCell σ p A σ p A (cb B 400000 4)
      (E (Wtw c) (twMergeCellNG c (σ twT) (σ twA) (σ twB))) := by
  have h1 := twEmitMergeCond_spec c B σ p A hG hOwn
    ⟨hZ.2.1, hZ.2.2.1, hZ.2.2.2.1, hZ.2.2.2.2.1, hZ.2.2.2.2.2.1, hZ.2.2.2.2.2.2.1,
     hZ.2.2.2.2.2.2.2.2.1, hZ.2.2.2.2.2.2.2.2.2.1, hZ.2.2.2.2.2.2.2.2.2.2.1,
     hZ.2.2.2.2.2.2.2.2.2.2.2.1, hZ.2.2.2.2.2.2.2.2.2.2.2.2⟩ ht ha hb (by omega)
  have h2 := twEmitMergeProd_spec c B σ p A hG hOwn hZ ht ha hb hP hB
  refine ArrRuns.out ((h1.seq h2).mono (by unfold cb; rw [← Nat.add_mul]; exact Nat.mul_le_mul_right ((B + 1) ^ 4) (by decide : 40000 + 350000 ≤ 400000))) ?_
  rw [← E_append]
  rfl

/-- Emit the entire merge stage `twMergeStageNG c t`, computing `twDW = 2 ^ (workBagAt c t).length`
    and leaving `twDW` set on exit for the subsequent gate and trace stages. -/
def twEmitMergeStage : ArrStmt NR :=
  .seq twLoadParents
    (.seq (.base (.seq (ifE (.reg twP0) .skip (.dec twP0))
      (.seq (ifE (.reg twP1) .skip (.dec twP1))
        (ifE (.reg twP2) .skip (.dec twP2)))))
      (.seq (twCountWork rM twX1)
        (.seq (.base (.seq (cwPow2 twX1 twDW) (clear twX1)))
          (.seq (arrLoopE twA twAC (.reg twDW) (arrLoopE twB twBC (.reg twDW) twEmitMergeCell))
            (.base (.seq (clear twNP) (.seq (clear twP0) (.seq (clear twP1) (clear twP2)))))))))

private theorem twEmitMergeStage_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (σ : Regs NR) (p : Nat) (A : Arrs)
    (hG : HasTWG c σ) (hOwn : OwnerArr c (Ltw c) A)
    (hZ : σ twNP = 0 ∧ σ twP0 = 0 ∧ σ twP1 = 0 ∧ σ twP2 = 0 ∧
          σ twDW = 0 ∧ σ twDO = 0 ∧ σ twA = 0 ∧ σ twAC = 0 ∧ σ twB = 0 ∧ σ twBC = 0 ∧
          σ twJ = 0 ∧ σ twJC = 0 ∧ σ twX1 = 0 ∧
          σ rFL = 0 ∧ σ rG1 = 0 ∧ σ rG2 = 0 ∧ σ rG3 = 0 ∧
          σ cwQ1 = 0 ∧ σ cwQ2 = 0 ∧ σ cwQ3 = 0 ∧ σ cwQ4 = 0 ∧ σ cwQ5 = 0)
    (hp : p ≤ B) (ht : σ twT < Ltw c)
    (hB : 200 * (Wtw c + STEPtw c + Dtw c + n + c.ancillas + (Ltw c + 1) * Mtw c * (Ltw c + 1) +
          (encodeQuantumCircuit c).length + 100) ≤ B) :
    let dW := 2 ^ (workBagAt c (σ twT)).length
    ArrRuns (encodeQuantumCircuit c) twEmitMergeStage σ p A
      (setR σ twDW dW) (encodeQuantumCircuit c).length A (cb B 500000 6)
      (E (Wtw c) (twMergeStageNG c (σ twT))) := by
  intro dW
  let w := encodeQuantumCircuit c
  let t := σ twT
  let ps := parentsAt c t
  have hdWle : dW ≤ Dtw c := Nat.pow_le_pow_right (by decide) (workBagAt_le_treewidth c ht)
  have hMpos : 1 ≤ Mtw c := (tw_layout_bounds c).1
  have hLleProd : Ltw c ≤ (Ltw c + 1) * Mtw c * (Ltw c + 1) := by
    have h1 : Ltw c + 1 ≤ (Ltw c + 1) * Mtw c := Nat.le_mul_of_pos_right _ (by omega)
    have h2 : (Ltw c + 1) * Mtw c ≤ (Ltw c + 1) * Mtw c * (Ltw c + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hLoad := twLoadParents_spec c B (Ltw c) σ p A hG.clean hOwn hG.hM hG.hL
    ⟨hZ.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hZ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hZ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hZ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hZ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hZ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hZ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hZ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hZ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
    ⟨hZ.1, hZ.2.1, hZ.2.2.1, hZ.2.2.2.1⟩
    ⟨hZ.2.2.2.2.1, hZ.2.2.2.2.2.1, hZ.2.2.2.2.2.2.1⟩
    hp (by omega) ht (by have : Mtw c = n + c.ancillas := rfl; omega)
  let σ1 := setR (setR (setR (setR σ twNP (parentsEnc ps).1) twP0 (parentsEnc ps).2.1)
    twP1 (parentsEnc ps).2.2.1) twP2 (parentsEnc ps).2.2.2
  have hG1 : HasTWG c σ1 := (((hG.setR twNP (by decide) _).setR twP0 (by decide) _).setR twP1 (by decide) _).setR twP2 (by decide) _
  have hDec : ∀ (r : Rg) (hr : 40 ≤ r.val) (ρ : Regs NR), HasTWG c ρ → ρ r ≤ B →
      Runs w (ifE (.reg r) .skip (.dec r)) ρ w.length (setR ρ r (ρ r - 1)) w.length (cb B 500 2) [] := by
    intro r hr ρ hGρ hrB
    have hns : r ∉ scratch := not_mem_scratch_of_ge40 hr
    refine (ifE_spec (w := w) B (.reg r) .skip (.dec r) ρ (setR ρ r (ρ r - 1)) w.length w.length 2 []
      (hGρ.clean rCF (by decide)) hGρ.clean.tz (fun u hu => by simp [Ex.regs] at hu; subst hu; intro hm; exact hns (by simp only [rCF, tmps, List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
      (by simp [Ex.need]) (by simp [Ex.AllLe, hrB])
      (fun hz => by
        simp only [Ex.eval] at hz
        have hsub : ρ r - 1 = 0 := by omega
        rw [hsub, setR_of_eq ρ r 0 hz]; exact (Runs.skip ρ w.length).mono (Nat.zero_le _))
      (fun _ => (Runs.dec r ρ w.length).mono (by decide))).mono ?_
    have ha : cb B (Ex.reg r).cc (Ex.reg r).dd ≤ cb B 100 2 := by simp only [Ex.cc, Ex.dd]; exact Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
    have hb : 6 * B + 8 ≤ cb B 100 2 := Nat.le_trans (cb_lin 6 8 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
    unfold cb at *; omega
  have hP0le : σ1 twP0 ≤ B := by
    simp only [σ1, setR_other _ _ (by decide : twP0 ≠ twP2), setR_other _ _ (by decide : twP0 ≠ twP1), setR_same, parentsEnc]
    cases h : ps[0]? with
    | none => simp
    | some s =>
      simp only [Option.map_some, Option.getD_some]
      have : s < t := parentsAt_lt c t s (List.mem_of_getElem? h); omega
  have hP1le : (setR σ1 twP0 (σ1 twP0 - 1)) twP1 ≤ B := by
    simp only [σ1, setR_other _ _ (by decide : twP1 ≠ twP0), setR_other _ _ (by decide : twP1 ≠ twP2), setR_same, parentsEnc]
    cases h : ps[1]? with
    | none => simp
    | some s =>
      simp only [Option.map_some, Option.getD_some]
      have : s < t := parentsAt_lt c t s (List.mem_of_getElem? h); omega
  have hP2le : (setR (setR σ1 twP0 (σ1 twP0 - 1)) twP1 ((setR σ1 twP0 (σ1 twP0 - 1)) twP1 - 1)) twP2 ≤ B := by
    simp only [σ1, setR_other _ _ (by decide : twP2 ≠ twP1), setR_other _ _ (by decide : twP2 ≠ twP0), setR_same, parentsEnc]
    cases h : ps[2]? with
    | none => simp
    | some s =>
      simp only [Option.map_some, Option.getD_some]
      have : s < t := parentsAt_lt c t s (List.mem_of_getElem? h); omega
  have hd0 := hDec twP0 (by decide) σ1 hG1 hP0le
  have hd1 := hDec twP1 (by decide) _ (hG1.setR twP0 (by decide) _) hP1le
  have hd2 := hDec twP2 (by decide) _ ((hG1.setR twP0 (by decide) _).setR twP1 (by decide) _) hP2le
  let σ2 := setR (setR (setR σ1 twP0 (σ1 twP0 - 1)) twP1 ((setR σ1 twP0 (σ1 twP0 - 1)) twP1 - 1))
    twP2 ((setR (setR σ1 twP0 (σ1 twP0 - 1)) twP1 ((setR σ1 twP0 (σ1 twP0 - 1)) twP1 - 1)) twP2 - 1)
  have hG2 : HasTWG c σ2 := ((hG1.setR twP0 (by decide) _).setR twP1 (by decide) _).setR twP2 (by decide) _
  have hCW := twCountWork_spec c B rM twX1 (by decide) (by decide)
    ⟨by decide, by decide, by decide, by decide⟩
    ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
    σ2 w.length A hG2.clean hG2.hM hG2.hL
    ⟨by simp (disch := decide) only [σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.1],
     by simp (disch := decide) only [σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.1],
     by simp (disch := decide) only [σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
     by simp (disch := decide) only [σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2.1]⟩
    (by simp (disch := decide) only [σ2, σ1, setR_other]; exact ht)
    (Nat.le_of_eq hG2.hM)
    (fun u => by simp (disch := decide) only [σ2, σ1, setR_other]; exact hOwn.2.1 t ht u) (by omega)
  have hCWt : σ2 twT = t := by simp (disch := decide) only [σ2, σ1, setR_other]; rfl
  rw [hG2.hM, hCWt, twCountWork_M_eq c ht] at hCW
  let σ3 := setR σ2 twX1 (workBagAt c t).length
  have hG3 : HasTWG c σ3 := hG2.setR twX1 (by decide) _
  have hPow := cwPow2_spec (w := w) B twX1 twDW (by decide) (by decide) (by decide) (by decide) (by decide)
    σ3 w.length hG3.clean
    (by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hZ.2.2.2.2.1])
    (by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1])
    (by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2])
    (by simp only [σ3, setR_same]; have h1 : (workBagAt c t).length ≤ treewidth c := workBagAt_le_treewidth c ht; have h2 : treewidth c ≤ Dtw c := Nat.le_of_lt Nat.lt_two_pow_self; omega)
    (by simp only [σ3, setR_same]; change dW ≤ B; omega)
  have hPow' : Runs w (cwPow2 twX1 twDW) σ3 w.length (setR σ3 twDW dW) w.length (cb B 1500 3) [] := by
    simpa only [σ3, setR_same] using hPow
  have hClrX := clear_spec (w := w) twX1 (setR σ3 twDW dW) w.length
  let σ4 := setR (setR σ3 twDW dW) twX1 0
  have hG4 : HasTWG c σ4 := (hG3.setR twDW (by decide) dW).setR twX1 (by decide) 0
  have hσ4P : σ4 twNP = ps.length ∧
      (∀ s1, ps[0]? = some s1 → σ4 twP0 = s1) ∧
      (∀ s2, ps[1]? = some s2 → σ4 twP1 = s2) ∧
      (∀ s3, ps[2]? = some s3 → σ4 twP2 = s3) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other, setR_same, parentsEnc]
    · intro s1 hs1
      simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other, setR_same, parentsEnc, hs1, Option.map_some, Option.getD_some]
      omega
    · intro s2 hs2
      simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other, setR_same, parentsEnc, hs2, Option.map_some, Option.getD_some]
      omega
    · intro s3 hs3
      simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other, setR_same, parentsEnc, hs3, Option.map_some, Option.getD_some]
      omega
  have hLoop := arrLoopConstE_spec (w := w) B twA twAC (by decide) (by decide) (by decide)
    (.reg twDW) (by decide) (arrLoopE twB twBC (.reg twDW) twEmitMergeCell)
    σ4 w.length A hG4.clean
    (by simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.1])
    (by simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.1])
    (by simp (disch := decide) only [Ex.AllLe, σ4, σ3, setR_other, setR_same]; omega)
    450000 5 (by decide)
    (fun a => E (Wtw c) ((List.range dW).flatMap fun b => twMergeCellNG c t a b))
    (fun a ha => by
      simp (disch := decide) only [Ex.eval, σ4, σ3, setR_other, setR_same] at ha
      let ρA := setR (setR σ4 twA a) twAC (dW - a - 1)
      have hGρA : HasTWG c ρA := (hG4.setR twA (by decide) a).setR twAC (by decide) (dW - a - 1)
      have hIn := arrLoopConstE_spec (w := w) B twB twBC (by decide) (by decide) (by decide)
        (.reg twDW) (by decide) twEmitMergeCell ρA w.length A hGρA.clean
        (by simp (disch := decide) only [ρA, σ4, σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.1])
        (by simp (disch := decide) only [ρA, σ4, σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.1])
        (by simp (disch := decide) only [Ex.AllLe, ρA, σ4, σ3, setR_other, setR_same]; omega)
        400000 4 (by decide)
        (fun b => E (Wtw c) (twMergeCellNG c t a b))
        (fun b hb => by
          simp (disch := decide) only [Ex.eval, ρA, σ4, σ3, setR_other, setR_same] at hb
          let ρB := setR (setR ρA twB b) twBC (dW - b - 1)
          have hGρB : HasTWG c ρB := (hGρA.setR twB (by decide) b).setR twBC (by decide) (dW - b - 1)
          have hCell := twEmitMergeCell_spec c B ρB w.length A hGρB hOwn
            ⟨by simp (disch := decide) only [ρB, ρA, σ4, σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.1],
             by simp (disch := decide) only [ρB, ρA, σ4, σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.1],
             by simp (disch := decide) only [ρB, ρA, σ4, σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.1],
             by simp (disch := decide) only [ρB, ρA, σ4, setR_other, setR_same],
             by simp (disch := decide) only [ρB, ρA, σ4, σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
             by simp (disch := decide) only [ρB, ρA, σ4, σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
             by simp (disch := decide) only [ρB, ρA, σ4, σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
             by simp (disch := decide) only [ρB, ρA, σ4, σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
             by simp (disch := decide) only [ρB, ρA, σ4, σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
             by simp (disch := decide) only [ρB, ρA, σ4, σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
             by simp (disch := decide) only [ρB, ρA, σ4, σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
             by simp (disch := decide) only [ρB, ρA, σ4, σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
             by simp (disch := decide) only [ρB, ρA, σ4, σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]⟩
            (by simp (disch := decide) only [ρB, ρA, σ4, σ3, σ2, σ1, setR_other]; exact ht)
            (by simp (disch := decide) only [ρB, ρA, setR_other, setR_same]; omega)
            (by simp (disch := decide) only [ρB, setR_other, setR_same]; omega)
            ⟨by simp (disch := decide) only [ρB, ρA, setR_other]; exact hσ4P.1,
             fun s1 hs1 => by simp (disch := decide) only [ρB, ρA, setR_other]; exact hσ4P.2.1 s1 (by simpa (disch := decide) only [ρB, ρA, σ4, σ3, σ2, σ1, setR_other] using hs1),
             fun s2 hs2 => by simp (disch := decide) only [ρB, ρA, setR_other]; exact hσ4P.2.2.1 s2 (by simpa (disch := decide) only [ρB, ρA, σ4, σ3, σ2, σ1, setR_other] using hs2),
             fun s3 hs3 => by simp (disch := decide) only [ρB, ρA, setR_other]; exact hσ4P.2.2.2 s3 (by simpa (disch := decide) only [ρB, ρA, σ4, σ3, σ2, σ1, setR_other] using hs3)⟩
            (by omega)
          rw [show ρB twT = t by simp (disch := decide) only [ρB, ρA, σ4, σ3, σ2, σ1, setR_other]; rfl,
              show ρB twA = a by simp (disch := decide) only [ρB, ρA, setR_other, setR_same],
              show ρB twB = b by simp (disch := decide) only [ρB, setR_other, setR_same]] at hCell
          exact hCell)
      refine ArrRuns.out (hIn.mono (cb_c (by decide : 400000 + (Ex.reg twDW).cc + 40 ≤ 450000))) ?_
      simp (disch := decide) only [Ex.eval, ρA, σ4, σ3, setR_other, setR_same, E_flatMap])
  have hCN := clear_spec (w := w) twNP σ4 w.length
  have hC0 := clear_spec (w := w) twP0 (setR σ4 twNP 0) w.length
  have hC1 := clear_spec (w := w) twP1 (setR (setR σ4 twNP 0) twP0 0) w.length
  have hC2 := clear_spec (w := w) twP2 (setR (setR (setR σ4 twNP 0) twP0 0) twP1 0) w.length
  have hEndEq : setR (setR (setR (setR σ4 twNP 0) twP0 0) twP1 0) twP2 0 = setR σ twDW dW := by
    funext r
    by_cases h2 : r = twP2
    · subst h2; simp [setR_same, setR_other _ _ (by decide : twP2 ≠ twDW), hZ.2.2.2.1]
    · by_cases h1 : r = twP1
      · subst h1; simp [setR_other _ _ h2, setR_same, setR_other _ _ (by decide : twP1 ≠ twDW), hZ.2.2.1]
      · by_cases h0 : r = twP0
        · subst h0; simp [setR_other _ _ h2, setR_other _ _ h1, setR_same, setR_other _ _ (by decide : twP0 ≠ twDW), hZ.2.1]
        · by_cases hn : r = twNP
          · subst hn; simp [setR_other _ _ h2, setR_other _ _ h1, setR_other _ _ h0, setR_same, setR_other _ _ (by decide : twNP ≠ twDW), hZ.1]
          · by_cases hx : r = twX1
            · subst hx; simp [σ4, setR_other _ _ h2, setR_other _ _ h1, setR_other _ _ h0, setR_other _ _ hn, setR_same, setR_other _ _ (by decide : twX1 ≠ twDW), hZ.2.2.2.2.2.2.2.2.2.2.2.2.1]
            · by_cases hd : r = twDW
              · subst hd; simp [σ4, setR_other _ _ h2, setR_other _ _ h1, setR_other _ _ h0, setR_other _ _ hn, setR_other _ _ hx, setR_same]
              · simp [σ4, σ3, σ2, σ1, setR_other _ _ h2, setR_other _ _ h1, setR_other _ _ h0, setR_other _ _ hn, setR_other _ _ hx, setR_other _ _ hd]
  have hClrAll := hCN.seq (hC0.seq (hC1.seq hC2))
  rw [hEndEq] at hClrAll
  have hSeq := hLoad.seq ((ArrRuns.of_base A (hd0.seq (hd1.seq hd2))).seq
    (hCW.seq ((ArrRuns.of_base A (hPow'.seq hClrX)).seq (hLoop.seq (ArrRuns.of_base A hClrAll)))))
  refine ArrRuns.out (hSeq.mono ?_) ?_
  · have h1 : cb B 20000 3 ≤ cb B 20000 6 := cb_d (by decide)
    have h2 : cb B 500 2 ≤ cb B 500 6 := cb_d (by decide)
    have h3 : cb B 2000 3 ≤ cb B 2000 6 := cb_d (by decide)
    have h4 : cb B 1500 3 ≤ cb B 1500 6 := cb_d (by decide)
    have h5 : cb B (450000 + (Ex.reg twDW).cc + 40) (5 + 1) ≤ cb B 451000 6 := cb_c (by decide)
    have hX : 6 * (setR σ3 twDW dW) twX1 + 2 ≤ cb B 100 6 := by
      have : (setR σ3 twDW dW) twX1 = (workBagAt c t).length := by simp (disch := decide) only [σ3, setR_other, setR_same]
      rw [this]
      have h1 : (workBagAt c t).length ≤ treewidth c := workBagAt_le_treewidth c ht
      have h2 : treewidth c ≤ Dtw c := Nat.le_of_lt Nat.lt_two_pow_self
      exact Nat.le_trans (show 6 * (workBagAt c t).length + 2 ≤ 6 * B + 2 by omega)
        (Nat.le_trans (cb_lin 6 2 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide))))
    have hClr : (6 * σ4 twNP + 2) + ((6 * (setR σ4 twNP 0) twP0 + 2) +
        ((6 * (setR (setR σ4 twNP 0) twP0 0) twP1 + 2) +
         (6 * (setR (setR (setR σ4 twNP 0) twP0 0) twP1 0) twP2 + 2))) ≤ cb B 500 6 := by
      have e0 : σ4 twNP ≤ B := by rw [hσ4P.1]; have : ps.length ≤ 3 := parentsAt_length_le c t; omega
      have e1 : (setR σ4 twNP 0) twP0 ≤ B := by
        simp (disch := decide) only [σ4, σ3, σ2, setR_other, setR_same]; exact Nat.le_trans (Nat.sub_le _ _) hP0le
      have e2 : (setR (setR σ4 twNP 0) twP0 0) twP1 ≤ B := by
        simp (disch := decide) only [σ4, σ3, σ2, setR_other, setR_same]; exact Nat.le_trans (Nat.sub_le _ _) hP1le
      have e3 : (setR (setR (setR σ4 twNP 0) twP0 0) twP1 0) twP2 ≤ B := by
        simp (disch := decide) only [σ4, σ3, σ2, setR_other, setR_same]; exact Nat.le_trans (Nat.sub_le _ _) hP2le
      exact Nat.le_trans (show (6 * σ4 twNP + 2) + ((6 * (setR σ4 twNP 0) twP0 + 2) +
          ((6 * (setR (setR σ4 twNP 0) twP0 0) twP1 + 2) +
           (6 * (setR (setR (setR σ4 twNP 0) twP0 0) twP1 0) twP2 + 2))) ≤ 24 * B + 8 by omega)
        (Nat.le_trans (cb_lin 24 8 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide))))
    unfold cb at *; omega
  · simp (disch := decide) only [Ex.eval, σ4, σ3, setR_other, setR_same, List.nil_append, List.append_nil]
    simp only [twMergeStageNG, E_flatMap, dW, t]

/-! ### 3g. Gate Stage Emitter (`twEmitGateCell`, `twEmitGateStage`) -/

private theorem idxOf_filter_finRange {m : Nat} (P : Fin m → Bool) (u : Fin m) (hu : P u = true) :
    idxOf ((List.finRange m).filter P) u =
      ((List.finRange m).filter (fun w => decide (w.val < u.val) && P w)).length := by
  suffices ∀ (l : List (Fin m)), l.Pairwise (fun a b => a.val < b.val) → u ∈ l →
      idxOf l u = (l.filter (fun w => decide (w.val < u.val))).length by
    have hpw : ((List.finRange m).filter P).Pairwise (fun a b => a.val < b.val) := by
      refine List.Pairwise.filter P ?_
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp [hij]
    have hmem : u ∈ (List.finRange m).filter P := List.mem_filter.mpr ⟨List.mem_finRange u, hu⟩
    have h := this ((List.finRange m).filter P) hpw hmem
    rw [List.filter_filter] at h
    simpa [Bool.and_comm] using h
  intro l hpw hmem
  induction l with
  | nil => cases hmem
  | cons x xs ih =>
    rw [List.pairwise_cons] at hpw
    by_cases hxu : x = u
    · subst hxu
      simp only [idxOf, ↓reduceIte, List.filter_cons, Nat.lt_irrefl,
        decide_false, Bool.false_eq_true]
      have hnil : xs.filter (fun w => decide (w.val < x.val)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy
        have := hpw.1 y hy
        simp; omega
      simp [hnil]
    · have hmem' : u ∈ xs := by
        rcases List.mem_cons.mp hmem with rfl | h
        · exact absurd rfl hxu
        · exact h
      have hlt : x.val < u.val := hpw.1 u hmem'
      simp only [idxOf, hxu, ↓reduceIte, List.filter_cons, hlt, decide_true, List.length_cons]
      have := ih hpw.2 hmem'
      omega

private theorem twCountWork_eq_idxOf {n : Nat} (c : QuantumCircuit n) {t : Nat} (ht : t < Ltw c)
    (u : Fin (n + c.ancillas)) (hu : u ∈ workBagAt c t) :
    ((List.finRange (n + c.ancillas)).filter (fun w => w.val < u.val ∧ w ∈ workBagAt c t)).length =
      idxOf (workBagAt c t) u := by
  have hget : c.gates[t]? = some c.gates[t] := List.getElem?_eq_getElem ht
  let P : Fin (n + c.ancillas) → Bool := stepWorkPred (ownerAt c t) c.gates[t]
  have hW : workBagAt c t = (List.finRange (n + c.ancillas)).filter P := by
    simp [workBagAt, hget, stepWorkBag, P]
  have hPu : P u = true := by
    rw [hW] at hu; exact (List.mem_filter.mp hu).2
  rw [hW, idxOf_filter_finRange P u hPu]
  congr 1
  apply List.filter_congr
  intro w _
  simp [List.mem_finRange, Bool.decide_and]

private theorem flipBit_lt_two_pow {a k i : Nat} (ha : a < 2 ^ k) (hi : i < k) :
    flipBit a i < 2 ^ k := by
  unfold flipBit
  exact Nat.xor_lt_two_pow ha (by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide) hi)

private theorem setBitVal_lt_two_pow {a k i : Nat} (v : Bool) (ha : a < 2 ^ k) (hi : i < k) :
    setBitVal a i v < 2 ^ k := by
  unfold setBitVal
  cases v
  · exact Nat.lt_of_le_of_lt Nat.and_le_left ha
  · exact Nat.or_lt_two_pow ha (by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide) hi)

private def eTwGateCellScr : Ex NR :=
  .add eTwGateScr (.mul (.add (.mul (.reg twA) (.reg cwD)) (.reg twB)) (.reg cwGSCR))

private theorem decide_ite_one_zero (b : Bool) : decide ((if b then (1 : Nat) else 0) ≠ 0) = b := by
  cases b <;> rfl

private theorem twEmitGateH_bounds {n : Nat} (c : QuantumCircuit n) {t a b : Nat}
    (ht : t < Ltw c) (ha : a < Dtw c) (hb : b < Dtw c) :
    let scr := twGateScr c t + (a * Dtw c + b) * GSCRtw c
    twStepBase c t + STEPtw c ≤ Wtw c ∧
    scr + GSCRtw c ≤ twGateBase c t ∧
    twGateBase c t + TBYTEStw c ≤ Wtw c ∧
    a * Dtw c + b + 1 ≤ CELLStw c := by
  have hStepLe : twStepBase c t + STEPtw c ≤ Wtw c := by
    have := twStepBase_le_finalBase c (t := t + 1) (by omega)
    have hlb := tw_layout_bounds c
    rw [twStepBase_succ] at this
    have hsub : twStepBase c t + STEPtw c = twTabBase c t + TBYTEStw c := by
      unfold twTabBase twTraceScr twGateBase twGateScr twMergeBase twMergeScr STEPtw; omega
    omega
  have hCell : a * Dtw c + b + 1 ≤ CELLStw c := by
    have : a * Dtw c + b < Dtw c * Dtw c := by
      calc a * Dtw c + b < a * Dtw c + Dtw c := Nat.add_lt_add_left hb _
        _ = (a + 1) * Dtw c := by simp [Nat.add_mul]
        _ ≤ Dtw c * Dtw c := Nat.mul_le_mul_right _ ha
    unfold CELLStw; omega
  have hScr : twGateScr c t + (a * Dtw c + b) * GSCRtw c + GSCRtw c ≤ twGateBase c t := by
    unfold twGateBase
    have h1 : (a * Dtw c + b) * GSCRtw c + GSCRtw c = (a * Dtw c + b + 1) * GSCRtw c := by
      simp [Nat.add_mul]
    have h2 : (a * Dtw c + b + 1) * GSCRtw c ≤ CELLStw c * GSCRtw c := Nat.mul_le_mul_right _ hCell
    omega
  have hGB : twGateBase c t + TBYTEStw c ≤ Wtw c := by
    have : twGateBase c t + TBYTEStw c ≤ twStepBase c t + STEPtw c := by
      unfold twGateBase twGateScr twMergeBase twMergeScr STEPtw; omega
    omega
  exact ⟨hStepLe, hScr, hGB, hCell⟩

private theorem twMergeAddr_allLe {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (r1 r2 : Rg) (σ : Regs NR) (hG : HasTWG c σ)
    (ht : σ twT < Ltw c) (h1 : σ r1 < Dtw c) (h2 : σ r2 < Dtw c)
    (hB : 200 * (Wtw c + STEPtw c + Dtw c + 100) ≤ B) :
    (Ex.add eTwMergeBase (eTwCellOff r1 r2)).AllLe σ B := by
  have hb := tw_layout_bounds c
  have ⟨hStepLe, _, _, hCell⟩ := twEmitGateH_bounds c ht h1 h2
  have hOff := twCellOff_add_le c h1 h2
  have hStPos : 1 ≤ STEPtw c := by unfold STEPtw; omega
  have htSt : σ twT * STEPtw c ≤ Wtw c := by unfold twStepBase at hStepLe; omega
  have htle : σ twT ≤ Wtw c := Nat.le_trans (Nat.le_mul_of_pos_right _ hStPos) htSt
  have hCM : CELLStw c * MSCRtw c ≤ STEPtw c := by unfold STEPtw; omega
  have hMSle : MSCRtw c ≤ STEPtw c := by have := hb.2.2.2.2.2.2.2.2.2.1; unfold STEPtw; omega
  have hCLle : CELLStw c ≤ STEPtw c := by have := hb.2.2.2.2.2.2.1; unfold STEPtw; omega
  have hBle : Btw c ≤ STEPtw c := by have := hb.2.2.2.2.2.2.1; unfold STEPtw; omega
  have hMB : twMergeBase c (σ twT) + TBYTEStw c ≤ Wtw c := by
    have : twMergeBase c (σ twT) + TBYTEStw c ≤ twStepBase c (σ twT) + STEPtw c := by
      unfold twMergeBase twMergeScr STEPtw; omega
    omega
  simp only [Ex.AllLe, Ex.eval, eTwMergeBase, eTwStepBase, eTwCellOff, hG.hSTRIDE, hG.hCELLS, hG.hISCR, hG.hD, hG.hB]
  have hMBeq : twMergeBase c (σ twT) = 2 + σ twT * STEPtw c + CELLStw c * MSCRtw c := rfl
  have hOeq : twCellOff c (σ r1) (σ r2) = (σ r1 * Dtw c + σ r2) * Btw c := rfl
  repeat (first | apply And.intro | omega)

private theorem twGateAddr_allLe {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (σ : Regs NR) (hG : HasTWG c σ)
    (ht : σ twT < Ltw c) (ha : σ twA < Dtw c) (hb : σ twB < Dtw c)
    (hB : 200 * (Wtw c + STEPtw c + Dtw c + 100) ≤ B) :
    (Ex.add eTwGateBase (eTwCellOff twA twB)).AllLe σ B ∧
    eTwGateCellScr.AllLe σ B ∧
    (Ex.add (.add eTwGateCellScr (.reg cwB)) (.reg cwC)).AllLe σ B := by
  have hlb := tw_layout_bounds c
  have ⟨hStepLe, hScrLe, hGBLe, hCell⟩ := twEmitGateH_bounds c ht ha hb
  have hOff := twCellOff_add_le c ha hb
  have hStPos : 1 ≤ STEPtw c := by unfold STEPtw; omega
  have htSt : σ twT * STEPtw c ≤ Wtw c := by unfold twStepBase at hStepLe; omega
  have htle : σ twT ≤ Wtw c := Nat.le_trans (Nat.le_mul_of_pos_right _ hStPos) htSt
  have hCM : CELLStw c * MSCRtw c ≤ STEPtw c := by unfold STEPtw; omega
  have hCG : CELLStw c * GSCRtw c ≤ STEPtw c := by unfold STEPtw; omega
  have hMSle : MSCRtw c ≤ STEPtw c := by have := hlb.2.2.2.2.2.2.2.2.2.1; unfold STEPtw; omega
  have hGSle : GSCRtw c ≤ STEPtw c := by have := hlb.2.2.2.2.2.2.2.2.2.2.1; unfold STEPtw; omega
  have hTBle : TBYTEStw c ≤ STEPtw c := by unfold STEPtw; omega
  have hCLle : CELLStw c ≤ STEPtw c := by have := hlb.2.2.2.2.2.2.1; unfold STEPtw; omega
  have hBle : Btw c ≤ STEPtw c := by have := hlb.2.2.2.2.2.2.1; unfold STEPtw; omega
  have hCle : Ctw c ≤ STEPtw c := by have := hlb.2.2.2.2.2.2.2.2.1; unfold STEPtw; omega
  have hProdG : (σ twA * Dtw c + σ twB) * GSCRtw c ≤ CELLStw c * GSCRtw c := Nat.mul_le_mul_right _ (by omega)
  have hMBeq : twMergeBase c (σ twT) = 2 + σ twT * STEPtw c + CELLStw c * MSCRtw c := rfl
  have hGSeq : twGateScr c (σ twT) = twMergeBase c (σ twT) + TBYTEStw c := rfl
  have hGBeq : twGateBase c (σ twT) = twGateScr c (σ twT) + CELLStw c * GSCRtw c := rfl
  have hOeq : twCellOff c (σ twA) (σ twB) = (σ twA * Dtw c + σ twB) * Btw c := rfl
  have hGScrDef : GSCRtw c = 2 * Btw c + 3 * Ctw c := rfl
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [Ex.AllLe, Ex.eval, eTwGateBase, eTwGateCellScr, eTwGateScr, eTwMergeBase, eTwStepBase, eTwCellOff,
      hG.hSTRIDE, hG.hCELLS, hG.hISCR, hG.hTBYTES, hG.hGSCR, hG.hD, hG.hB, hG.hC]
    repeat (first | apply And.intro | omega)

private def twEmitGateCopy : Stmt NR :=
  .seq (setE rG1 (.add eTwMergeBase (eTwCellOff twJ twJC)))
    (.seq (setE rG2 (.add eTwGateBase (eTwCellOff twA twB)))
      (.seq (cwEmitCopyReg rG1 rG2)
        (.seq (clear rG1) (.seq (clear rG2) (.seq (clear twJ) (clear twJC))))))

private theorem twEmitGateCopy_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (σ : Regs NR) (p : Nat) (hG : HasTWG c σ)
    (hZ : σ rG1 = 0 ∧ σ rG2 = 0 ∧ σ cwQ2 = 0 ∧ σ cwQ3 = 0)
    (ht : σ twT < Ltw c) (ha : σ twA < Dtw c) (hb : σ twB < Dtw c)
    (hfa : σ twJ < Dtw c) (hfb : σ twJC < Dtw c)
    (hB : 200 * (Wtw c + STEPtw c + Dtw c + 100) ≤ B) :
    let w := encodeQuantumCircuit c
    Runs w twEmitGateCopy σ p (setR (setR σ twJ 0) twJC 0) p (cb B 10000 3)
      (E (Wtw c) (CutwidthUniform.copyRegG (Btw c)
        (twMergeBase c (σ twT) + twCellOff c (σ twJ) (σ twJC))
        (twGateBase c (σ twT) + twCellOff c (σ twA) (σ twB)))) := by
  let w := encodeQuantumCircuit c
  have h1 := tw_layout_bounds c
  have ⟨hStepLe, _, hGBLe, _⟩ := twEmitGateH_bounds c ht ha hb
  have hOffAB := twCellOff_add_le c ha hb
  have hOffF := twCellOff_add_le c hfa hfb
  have hSrcLe : twMergeBase c (σ twT) + twCellOff c (σ twJ) (σ twJC) + Btw c ≤ Wtw c := by
    have : twMergeBase c (σ twT) + TBYTEStw c ≤ twStepBase c (σ twT) + STEPtw c := by
      unfold twMergeBase twMergeScr STEPtw; omega
    omega
  have hDstLe : twGateBase c (σ twT) + twCellOff c (σ twA) (σ twB) + Btw c ≤ Wtw c := by omega
  have hSrcVal : (Ex.add eTwMergeBase (eTwCellOff twJ twJC)).eval σ =
      twMergeBase c (σ twT) + twCellOff c (σ twJ) (σ twJC) := by
    simp only [Ex.eval, eTwMergeBase, eTwStepBase, eTwCellOff, hG.hSTRIDE, hG.hCELLS, hG.hISCR, hG.hD, hG.hB]; rfl
  have hS1 := setE_spec (w := w) B rG1 (by decide) (.add eTwMergeBase (eTwCellOff twJ twJC)) (by decide)
    σ p hG.clean (twMergeAddr_allLe c B twJ twJC σ hG ht hfa hfb hB) (by rw [hZ.1]; exact Nat.zero_le _)
  rw [hSrcVal] at hS1
  let σ1 := setR σ rG1 (twMergeBase c (σ twT) + twCellOff c (σ twJ) (σ twJC))
  have hG1 : HasTWG c σ1 := hG.setR rG1 (by decide) _
  have hDstVal : (Ex.add eTwGateBase (eTwCellOff twA twB)).eval σ1 =
      twGateBase c (σ twT) + twCellOff c (σ twA) (σ twB) := by
    simp (disch := decide) only [Ex.eval, eTwGateBase, eTwGateScr, eTwMergeBase, eTwStepBase, eTwCellOff,
      σ1, setR_other, hG.hSTRIDE, hG.hCELLS, hG.hISCR, hG.hTBYTES, hG.hGSCR, hG.hD, hG.hB]; rfl
  have hS2 := setE_spec (w := w) B rG2 (by decide) (.add eTwGateBase (eTwCellOff twA twB)) (by decide)
    σ1 p hG1.clean
    ((twGateAddr_allLe c B σ1 hG1
      (by simp (disch := decide) only [σ1, setR_other]; exact ht)
      (by simp (disch := decide) only [σ1, setR_other]; exact ha)
      (by simp (disch := decide) only [σ1, setR_other]; exact hb) hB).1)
    (by simp (disch := decide) only [σ1, setR_other, hZ.2.1]; exact Nat.zero_le _)
  rw [hDstVal] at hS2
  let σ2 := setR σ1 rG2 (twGateBase c (σ twT) + twCellOff c (σ twA) (σ twB))
  have hG2 : HasTWG c σ2 := hG1.setR rG2 (by decide) _
  have hCp := cwEmitCopyReg_spec (w := w) B rG1 rG2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    σ2 p hG2.clean
    (by simp (disch := decide) only [σ2, σ1, setR_other, hZ.2.2.1])
    (by simp (disch := decide) only [σ2, σ1, setR_other, hZ.2.2.2])
    (by rw [hG2.hB]; have := h1.2.2.2.2.2.2.1; have := h1.2.2.2.2.2.2.2.2.2.2.2.2.1; omega)
    (by rw [hG2.hB, hG2.hW]; simp (disch := decide) only [σ2, σ1, setR_other, setR_same]; omega)
  have hC1 := clear_spec (w := w) rG1 σ2 p
  have hC2 := clear_spec (w := w) rG2 (setR σ2 rG1 0) p
  have hC3 := clear_spec (w := w) twJ (setR (setR σ2 rG1 0) rG2 0) p
  have hC4 := clear_spec (w := w) twJC (setR (setR (setR σ2 rG1 0) rG2 0) twJ 0) p
  have hEnd : setR (setR (setR (setR σ2 rG1 0) rG2 0) twJ 0) twJC 0 = setR (setR σ twJ 0) twJC 0 := by
    funext r
    by_cases hjc : r = twJC; · subst hjc; simp [setR_same]
    by_cases hj : r = twJ; · subst hj; simp [setR_other _ _ hjc, setR_same]
    by_cases h2 : r = rG2; · subst h2; simp [setR_other _ _ hjc, setR_other _ _ hj, setR_same, hZ.2.1]
    by_cases h1' : r = rG1; · subst h1'; simp [setR_other _ _ hjc, setR_other _ _ hj, setR_other _ _ h2, setR_same, hZ.1]
    simp [σ2, σ1, setR_other _ _ hjc, setR_other _ _ hj, setR_other _ _ h2, setR_other _ _ h1']
  have hAll := hS1.seq (hS2.seq (hCp.seq (hC1.seq (hC2.seq (hC3.seq hC4)))))
  rw [hEnd] at hAll
  refine (hAll.mono ?_).out ?_
  · have hc1 : cb B ((Ex.add eTwMergeBase (eTwCellOff twJ twJC)).cc + 20)
        (max (Ex.add eTwMergeBase (eTwCellOff twJ twJC)).dd 1) ≤ cb B 500 3 :=
      Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
    have hc2 : cb B ((Ex.add eTwGateBase (eTwCellOff twA twB)).cc + 20)
        (max (Ex.add eTwGateBase (eTwCellOff twA twB)).dd 1) ≤ cb B 500 3 :=
      Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
    have hcl : (6 * σ2 rG1 + 2) + ((6 * (setR σ2 rG1 0) rG2 + 2) +
        ((6 * (setR (setR σ2 rG1 0) rG2 0) twJ + 2) +
         (6 * (setR (setR (setR σ2 rG1 0) rG2 0) twJ 0) twJC + 2))) ≤ cb B 500 3 := by
      simp (disch := decide) only [σ2, σ1, setR_other, setR_same]
      exact Nat.le_trans (show (6 * (twMergeBase c (σ twT) + twCellOff c (σ twJ) (σ twJC)) + 2) +
          ((6 * (twGateBase c (σ twT) + twCellOff c (σ twA) (σ twB)) + 2) + ((6 * σ twJ + 2) + (6 * σ twJC + 2))) ≤ 24 * B + 8 by omega)
        (Nat.le_trans (cb_lin 24 8 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide))))
    unfold cb at *; omega
  · rw [hG2.hW, hG2.hB]
    simp (disch := decide) only [σ2, σ1, setR_other, setR_same, List.nil_append, List.append_nil]

private def twEmitGateX : Stmt NR :=
  .seq (cwFlipBit twA twP0 twJ) (.seq (cwFlipBit twB twP0 twJC) twEmitGateCopy)

private theorem twEmitGateX_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (σ : Regs NR) (p : Nat) (hG : HasTWG c σ)
    (hZ : σ twJ = 0 ∧ σ twJC = 0 ∧ σ rG1 = 0 ∧ σ rG2 = 0 ∧
      σ cwQ1 = 0 ∧ σ cwQ2 = 0 ∧ σ cwQ3 = 0 ∧ σ cwQ4 = 0 ∧ σ cwQ5 = 0)
    (ht : σ twT < Ltw c) (ha : σ twA < 2 ^ (workBagAt c (σ twT)).length)
    (hb : σ twB < 2 ^ (workBagAt c (σ twT)).length)
    (hit : σ twP0 < (workBagAt c (σ twT)).length)
    (hB : 200 * (Wtw c + STEPtw c + Dtw c + 100) ≤ B) :
    let w := encodeQuantumCircuit c
    Runs w twEmitGateX σ p σ p (cb B 20000 3)
      (E (Wtw c) (CutwidthUniform.copyRegG (Btw c)
        (twMergeBase c (σ twT) + twCellOff c (flipBit (σ twA) (σ twP0)) (flipBit (σ twB) (σ twP0)))
        (twGateBase c (σ twT) + twCellOff c (σ twA) (σ twB)))) := by
  let w := encodeQuantumCircuit c
  have hdWle : 2 ^ (workBagAt c (σ twT)).length ≤ Dtw c :=
    Nat.pow_le_pow_right (by decide) (workBagAt_le_treewidth c ht)
  have hPowLe : 2 ^ σ twP0 ≤ Dtw c :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt hit)) hdWle
  have hfa : flipBit (σ twA) (σ twP0) < Dtw c := Nat.lt_of_lt_of_le (flipBit_lt_two_pow ha hit) hdWle
  have hfb : flipBit (σ twB) (σ twP0) < Dtw c := Nat.lt_of_lt_of_le (flipBit_lt_two_pow hb hit) hdWle
  have hF1 := cwFlipBit_spec (w := w) B twA twP0 twJ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    σ p hG.clean ⟨hZ.2.2.2.2.1, hZ.2.2.2.2.2.1, hZ.2.2.2.2.2.2.1, hZ.2.2.2.2.2.2.2.1, hZ.2.2.2.2.2.2.2.2⟩
    hZ.1 (by omega) (by omega) (by omega)
  let σ1 := setR σ twJ (flipBit (σ twA) (σ twP0))
  have hG1 : HasTWG c σ1 := hG.setR twJ (by decide) _
  have hF2 := cwFlipBit_spec (w := w) B twB twP0 twJC (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    σ1 p hG1.clean
    ⟨by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.1],
     by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.1],
     by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.1],
     by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.1],
     by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.2]⟩
    (by simp (disch := decide) only [σ1, setR_other, hZ.2.1])
    (by simp (disch := decide) only [σ1, setR_other]; omega)
    (by simp (disch := decide) only [σ1, setR_other]; omega)
    (by simp (disch := decide) only [σ1, setR_other]; omega)
  let σ2 := setR σ1 twJC (flipBit (σ twB) (σ twP0))
  have hF2' : Runs w (cwFlipBit twB twP0 twJC) σ1 p σ2 p (cb B 4500 3) [] := by
    simpa (disch := decide) only [σ2, σ1, setR_other] using hF2
  have hG2 : HasTWG c σ2 := hG1.setR twJC (by decide) _
  have hCp := twEmitGateCopy_spec c B σ2 p hG2
    ⟨by simp (disch := decide) only [σ2, σ1, setR_other, hZ.2.2.1],
     by simp (disch := decide) only [σ2, σ1, setR_other, hZ.2.2.2.1],
     by simp (disch := decide) only [σ2, σ1, setR_other, hZ.2.2.2.2.2.1],
     by simp (disch := decide) only [σ2, σ1, setR_other, hZ.2.2.2.2.2.2.1]⟩
    (by simp (disch := decide) only [σ2, σ1, setR_other]; exact ht)
    (by simp (disch := decide) only [σ2, σ1, setR_other]; omega)
    (by simp (disch := decide) only [σ2, σ1, setR_other]; omega)
    (by simp (disch := decide) only [σ2, σ1, setR_other, setR_same]; exact hfa)
    (by simp (disch := decide) only [σ2, setR_same]; exact hfb) hB
  have hEnd : setR (setR σ2 twJ 0) twJC 0 = σ := by
    funext r
    by_cases hjc : r = twJC; · subst hjc; simp [setR_same, hZ.2.1]
    by_cases hj : r = twJ; · subst hj; simp [setR_other _ _ hjc, setR_same, hZ.1]
    simp [σ2, σ1, setR_other _ _ hjc, setR_other _ _ hj]
  have hAll := hF1.seq (hF2'.seq hCp)
  rw [hEnd] at hAll
  refine (hAll.mono (by unfold cb; omega)).out ?_
  simp (disch := decide) only [σ2, σ1, setR_other, setR_same, List.nil_append]

private def twCNOTAxis (rVal rOut : Rg) : Stmt NR :=
  .seq (cwExtractBit rVal twP0 twX1)
    (.seq (ifE (.reg twX1) (setE rOut (.reg rVal)) (cwFlipBit rVal twP1 rOut)) (clear twX1))

private theorem twCNOTAxis_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (rVal rOut : Rg) (hV : rVal ∉ scratch) (hO : rOut ∉ scratch)
    (hVQ : rVal ≠ cwQ1 ∧ rVal ≠ cwQ2 ∧ rVal ≠ cwQ3 ∧ rVal ≠ cwQ4 ∧ rVal ≠ cwQ5 ∧ rVal ≠ twX1)
    (hOQ : rOut ≠ cwQ1 ∧ rOut ≠ cwQ2 ∧ rOut ≠ cwQ3 ∧ rOut ≠ cwQ4 ∧ rOut ≠ cwQ5 ∧ rOut ≠ twX1 ∧ rOut ≠ rVal ∧ rOut ≠ twP1)
    (ρ : Regs NR) (p : Nat) (hGρ : HasTWG c ρ)
    (ht : ρ twT < Ltw c) (hVal : ρ rVal < 2 ^ (workBagAt c (ρ twT)).length)
    (hic : ρ twP0 < (workBagAt c (ρ twT)).length) (hit : ρ twP1 < (workBagAt c (ρ twT)).length)
    (hOut0 : ρ rOut = 0) (hX0 : ρ twX1 = 0)
    (hQ0 : ρ cwQ1 = 0 ∧ ρ cwQ2 = 0 ∧ ρ cwQ3 = 0 ∧ ρ cwQ4 = 0 ∧ ρ cwQ5 = 0)
    (hB : 200 * (Wtw c + STEPtw c + Dtw c + 100) ≤ B) :
    Runs (encodeQuantumCircuit c) (twCNOTAxis rVal rOut) ρ p
      (setR ρ rOut (if (ρ rVal).testBit (ρ twP0) then flipBit (ρ rVal) (ρ twP1) else ρ rVal))
      p (cb B 12000 3) [] := by
  let w := encodeQuantumCircuit c
  have hdWle : 2 ^ (workBagAt c (ρ twT)).length ≤ Dtw c :=
    Nat.pow_le_pow_right (by decide) (workBagAt_le_treewidth c ht)
  have hKle : (workBagAt c (ρ twT)).length ≤ Dtw c :=
    Nat.le_trans (workBagAt_le_treewidth c ht) (Nat.le_of_lt Nat.lt_two_pow_self)
  have hPowIt : 2 ^ ρ twP1 ≤ Dtw c := Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt hit)) hdWle
  have hEx := cwExtractBit_spec (w := w) B rVal twP0 twX1 hV (by decide) (by decide)
    (by decide) (by decide) (by decide) ρ p hGρ.clean hX0 hQ0.2.1 hQ0.2.2.1 hQ0.2.2.2.1 hQ0.2.2.2.2
    (by omega) (by omega)
  let bit := if (ρ rVal).testBit (ρ twP0) then 1 else 0
  let ρ1 := setR ρ twX1 bit
  have hGρ1 : HasTWG c ρ1 := hGρ.setR twX1 (by decide) bit
  let res := if (ρ rVal).testBit (ρ twP0) then flipBit (ρ rVal) (ρ twP1) else ρ rVal
  have hIf := ifE_spec (w := w) B (.reg twX1) (setE rOut (.reg rVal)) (cwFlipBit rVal twP1 rOut)
    ρ1 (setR ρ1 rOut res) p p (cb B 5000 3) []
    (hGρ1.clean rCF (by decide)) hGρ1.clean.tz (by decide) (by decide)
    (by simp [Ex.AllLe, ρ1, setR_same, bit]; split <;> omega)
    (fun hz => by
      simp only [Ex.eval, ρ1, setR_same, bit] at hz
      have hbf : (ρ rVal).testBit (ρ twP0) = false := by
        cases hb' : (ρ rVal).testBit (ρ twP0) <;> simp [hb'] at hz ⊢
      have hres : res = ρ rVal := by simp [res, hbf]
      rw [hres]
      have hS := setE_spec (w := w) B rOut hO (.reg rVal) ⟨fun r hr => by simp [Ex.regs] at hr; subst hr; exact hV, by simp [Ex.need]⟩ ρ1 p hGρ1.clean
        (by simp [Ex.AllLe, ρ1, setR_other _ _ hVQ.2.2.2.2.2]; omega)
        (by simp [ρ1, setR_other _ _ hOQ.2.2.2.2.2.1, hOut0])
      have hS' : Runs w (setE rOut (.reg rVal)) ρ1 p (setR ρ1 rOut (ρ rVal)) p (cb B 5000 3) [] := by
        simpa [Ex.eval, ρ1, setR_other _ _ hVQ.2.2.2.2.2] using
          hS.mono (Nat.le_trans (cb_c (by simp [Ex.cc])) (cb_d (by simp [Ex.dd])))
      exact hS')
    (fun hnz => by
      simp only [Ex.eval, ρ1, setR_same, bit] at hnz
      have hbt : (ρ rVal).testBit (ρ twP0) = true := by
        cases hb' : (ρ rVal).testBit (ρ twP0) <;> simp [hb'] at hnz ⊢
      have hres : res = flipBit (ρ rVal) (ρ twP1) := by simp [res, hbt]
      rw [hres]
      have hFl := cwFlipBit_spec (w := w) B rVal twP1 rOut hV (by decide) hO
        ⟨hVQ.1, hVQ.2.1, hVQ.2.2.1, hVQ.2.2.2.1, hVQ.2.2.2.2.1⟩ (by decide)
        ⟨hOQ.1, hOQ.2.1, hOQ.2.2.1, hOQ.2.2.2.1, hOQ.2.2.2.2.1⟩ hOQ.2.2.2.2.2.2.1 hOQ.2.2.2.2.2.2.2
        ρ1 p hGρ1.clean
        ⟨by simp (disch := decide) only [ρ1, setR_other, hQ0.1],
         by simp (disch := decide) only [ρ1, setR_other, hQ0.2.1],
         by simp (disch := decide) only [ρ1, setR_other, hQ0.2.2.1],
         by simp (disch := decide) only [ρ1, setR_other, hQ0.2.2.2.1],
         by simp (disch := decide) only [ρ1, setR_other, hQ0.2.2.2.2]⟩
        (by simp [ρ1, setR_other _ _ hOQ.2.2.2.2.2.1, hOut0])
        (by simp [ρ1, setR_other _ _ hVQ.2.2.2.2.2]; omega)
        (by simp (disch := decide) only [ρ1, setR_other]; omega)
        (by simp [ρ1, setR_other _ _ hVQ.2.2.2.2.2, setR_other _ _ (by decide : twP1 ≠ twX1)]; omega)
      simpa [ρ1, setR_other _ _ hVQ.2.2.2.2.2, setR_other _ _ (by decide : twP1 ≠ twX1)] using
        hFl.mono (cb_c (by decide)))
  have hCl := clear_spec (w := w) twX1 (setR ρ1 rOut res) p
  have hEnd : setR (setR ρ1 rOut res) twX1 0 = setR ρ rOut res := by
    funext r
    by_cases hx : r = twX1; · subst hx; simp [setR_same, setR_other _ _ (Ne.symm hOQ.2.2.2.2.2.1), hX0]
    by_cases ho : r = rOut; · subst ho; simp [setR_other _ _ hx, setR_same]
    simp [ρ1, setR_other _ _ hx, setR_other _ _ ho]
  have hAll := hEx.seq (hIf.seq hCl)
  rw [hEnd] at hAll
  refine (hAll.mono ?_).out (by simp)
  have ha0 : cb B 2000 2 ≤ cb B 2000 3 := cb_d (by decide)
  have ha1 : cb B (Ex.reg twX1).cc (Ex.reg twX1).dd ≤ cb B 100 3 := Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
  have ha2 : 6 * B + 17 ≤ cb B 100 3 := Nat.le_trans (cb_lin 6 17 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
  have ha3 : 6 * (setR ρ1 rOut res) twX1 + 2 ≤ cb B 100 3 := by
    have : (setR ρ1 rOut res) twX1 = bit := by simp [ρ1, setR_other _ _ (Ne.symm hOQ.2.2.2.2.2.1), setR_same]
    rw [this]; have : bit ≤ 1 := by dsimp [bit]; split <;> omega
    exact Nat.le_trans (show 6 * bit + 2 ≤ cb B 8 0 by simp [cb]; omega) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
  unfold cb at *; omega

private def twEmitGateCNOT : Stmt NR :=
  .seq (twCNOTAxis twA twJ) (.seq (twCNOTAxis twB twJC) twEmitGateCopy)

private theorem twEmitGateCNOT_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (σ : Regs NR) (p : Nat) (hG : HasTWG c σ)
    (hZ : σ twJ = 0 ∧ σ twJC = 0 ∧ σ twX1 = 0 ∧ σ rG1 = 0 ∧ σ rG2 = 0 ∧
      σ cwQ1 = 0 ∧ σ cwQ2 = 0 ∧ σ cwQ3 = 0 ∧ σ cwQ4 = 0 ∧ σ cwQ5 = 0)
    (ht : σ twT < Ltw c) (ha : σ twA < 2 ^ (workBagAt c (σ twT)).length)
    (hb : σ twB < 2 ^ (workBagAt c (σ twT)).length)
    (hic : σ twP0 < (workBagAt c (σ twT)).length) (hit : σ twP1 < (workBagAt c (σ twT)).length)
    (hB : 200 * (Wtw c + STEPtw c + Dtw c + 100) ≤ B) :
    let w := encodeQuantumCircuit c
    let fa := if (σ twA).testBit (σ twP0) then flipBit (σ twA) (σ twP1) else σ twA
    let fb := if (σ twB).testBit (σ twP0) then flipBit (σ twB) (σ twP1) else σ twB
    Runs w twEmitGateCNOT σ p σ p (cb B 35000 3)
      (E (Wtw c) (CutwidthUniform.copyRegG (Btw c)
        (twMergeBase c (σ twT) + twCellOff c fa fb)
        (twGateBase c (σ twT) + twCellOff c (σ twA) (σ twB)))) := by
  let w := encodeQuantumCircuit c
  have hdWle : 2 ^ (workBagAt c (σ twT)).length ≤ Dtw c :=
    Nat.pow_le_pow_right (by decide) (workBagAt_le_treewidth c ht)
  let fa := if (σ twA).testBit (σ twP0) then flipBit (σ twA) (σ twP1) else σ twA
  let fb := if (σ twB).testBit (σ twP0) then flipBit (σ twB) (σ twP1) else σ twB
  have hfa : fa < Dtw c := by
    by_cases h : (σ twA).testBit (σ twP0) = true
    · simp [fa, h]; exact Nat.lt_of_lt_of_le (flipBit_lt_two_pow ha hit) hdWle
    · simp [fa, h]; exact Nat.lt_of_lt_of_le ha hdWle
  have hfb : fb < Dtw c := by
    by_cases h : (σ twB).testBit (σ twP0) = true
    · simp [fb, h]; exact Nat.lt_of_lt_of_le (flipBit_lt_two_pow hb hit) hdWle
    · simp [fb, h]; exact Nat.lt_of_lt_of_le hb hdWle
  have hA := twCNOTAxis_spec c B twA twJ (by decide) (by decide) (by decide) (by decide)
    σ p hG ht ha hic hit hZ.1 hZ.2.2.1
    ⟨hZ.2.2.2.2.2.1, hZ.2.2.2.2.2.2.1, hZ.2.2.2.2.2.2.2.1, hZ.2.2.2.2.2.2.2.2.1, hZ.2.2.2.2.2.2.2.2.2⟩ hB
  let σ1 := setR σ twJ fa
  have hG1 : HasTWG c σ1 := hG.setR twJ (by decide) fa
  have hB' := twCNOTAxis_spec c B twB twJC (by decide) (by decide) (by decide) (by decide) σ1 p hG1
    (by simp (disch := decide) only [σ1, setR_other]; exact ht)
    (by simp (disch := decide) only [σ1, setR_other]; exact hb)
    (by simp (disch := decide) only [σ1, setR_other]; exact hic)
    (by simp (disch := decide) only [σ1, setR_other]; exact hit)
    (by simp (disch := decide) only [σ1, setR_other, hZ.2.1])
    (by simp (disch := decide) only [σ1, setR_other, hZ.2.2.1])
    ⟨by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.1],
     by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.1],
     by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.1],
     by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.2.1],
     by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2]⟩ hB
  let σ2 := setR σ1 twJC fb
  have hB'' : Runs w (twCNOTAxis twB twJC) σ1 p σ2 p (cb B 12000 3) [] := by
    simpa (disch := decide) only [σ2, σ1, setR_other] using hB'
  have hG2 : HasTWG c σ2 := hG1.setR twJC (by decide) fb
  have hCp := twEmitGateCopy_spec c B σ2 p hG2
    ⟨by simp (disch := decide) only [σ2, σ1, setR_other, hZ.2.2.2.1],
     by simp (disch := decide) only [σ2, σ1, setR_other, hZ.2.2.2.2.1],
     by simp (disch := decide) only [σ2, σ1, setR_other, hZ.2.2.2.2.2.2.1],
     by simp (disch := decide) only [σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.1]⟩
    (by simp (disch := decide) only [σ2, σ1, setR_other]; exact ht)
    (by simp (disch := decide) only [σ2, σ1, setR_other]; omega)
    (by simp (disch := decide) only [σ2, σ1, setR_other]; omega)
    (by simp (disch := decide) only [σ2, σ1, setR_other, setR_same]; exact hfa)
    (by simp (disch := decide) only [σ2, setR_same]; exact hfb) hB
  have hEnd : setR (setR σ2 twJ 0) twJC 0 = σ := by
    funext r
    by_cases hjc : r = twJC; · subst hjc; simp [setR_same, hZ.2.1]
    by_cases hj : r = twJ; · subst hj; simp [setR_other _ _ hjc, setR_same, hZ.1]
    simp [σ2, σ1, setR_other _ _ hjc, setR_other _ _ hj]
  have hAll := hA.seq (hB''.seq hCp)
  rw [hEnd] at hAll
  refine (hAll.mono (by unfold cb; omega)).out ?_
  simp (disch := decide) only [σ2, σ1, setR_other, setR_same, List.nil_append]; rfl

private def twToffAxis (rVal rOut : Rg) : Stmt NR :=
  .seq (cwExtractBit rVal twP0 twX1)
    (.seq (cwExtractBit rVal twP1 rFL)
      (.seq (ifE (.mul (.reg twX1) (.reg rFL)) (setE rOut (.reg rVal)) (cwFlipBit rVal twP2 rOut))
        (.seq (clear twX1) (clear rFL))))

private theorem twToffAxis_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (rVal rOut : Rg) (hV : rVal ∉ scratch) (hO : rOut ∉ scratch)
    (hVQ : rVal ≠ cwQ1 ∧ rVal ≠ cwQ2 ∧ rVal ≠ cwQ3 ∧ rVal ≠ cwQ4 ∧ rVal ≠ cwQ5 ∧ rVal ≠ twX1 ∧ rVal ≠ rFL)
    (hOQ : rOut ≠ cwQ1 ∧ rOut ≠ cwQ2 ∧ rOut ≠ cwQ3 ∧ rOut ≠ cwQ4 ∧ rOut ≠ cwQ5 ∧ rOut ≠ twX1 ∧ rOut ≠ rFL ∧ rOut ≠ rVal ∧ rOut ≠ twP2)
    (ρ : Regs NR) (p : Nat) (hGρ : HasTWG c ρ)
    (ht : ρ twT < Ltw c) (hVal : ρ rVal < 2 ^ (workBagAt c (ρ twT)).length)
    (hic1 : ρ twP0 < (workBagAt c (ρ twT)).length) (hic2 : ρ twP1 < (workBagAt c (ρ twT)).length)
    (hit : ρ twP2 < (workBagAt c (ρ twT)).length)
    (hOut0 : ρ rOut = 0) (hX0 : ρ twX1 = 0) (hFL0 : ρ rFL = 0)
    (hQ0 : ρ cwQ1 = 0 ∧ ρ cwQ2 = 0 ∧ ρ cwQ3 = 0 ∧ ρ cwQ4 = 0 ∧ ρ cwQ5 = 0)
    (hB : 200 * (Wtw c + STEPtw c + Dtw c + 100) ≤ B) :
    Runs (encodeQuantumCircuit c) (twToffAxis rVal rOut) ρ p
      (setR ρ rOut (if (ρ rVal).testBit (ρ twP0) && (ρ rVal).testBit (ρ twP1) then flipBit (ρ rVal) (ρ twP2) else ρ rVal))
      p (cb B 16000 3) [] := by
  let w := encodeQuantumCircuit c
  have hdWle : 2 ^ (workBagAt c (ρ twT)).length ≤ Dtw c :=
    Nat.pow_le_pow_right (by decide) (workBagAt_le_treewidth c ht)
  have hKle : (workBagAt c (ρ twT)).length ≤ Dtw c :=
    Nat.le_trans (workBagAt_le_treewidth c ht) (Nat.le_of_lt Nat.lt_two_pow_self)
  have hPowIt : 2 ^ ρ twP2 ≤ Dtw c := Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt hit)) hdWle
  have hEx1 := cwExtractBit_spec (w := w) B rVal twP0 twX1 hV (by decide) (by decide)
    (by decide) (by decide) (by decide) ρ p hGρ.clean hX0 hQ0.2.1 hQ0.2.2.1 hQ0.2.2.2.1 hQ0.2.2.2.2
    (by omega) (by omega)
  let b1 := if (ρ rVal).testBit (ρ twP0) then 1 else 0
  let ρ1 := setR ρ twX1 b1
  have hGρ1 : HasTWG c ρ1 := hGρ.setR twX1 (by decide) b1
  have hEx2 := cwExtractBit_spec (w := w) B rVal twP1 rFL hV (by decide) (by decide)
    (by decide) (by decide) (by decide) ρ1 p hGρ1.clean
    (by simp (disch := decide) only [ρ1, setR_other, hFL0])
    (by simp (disch := decide) only [ρ1, setR_other, hQ0.2.1])
    (by simp (disch := decide) only [ρ1, setR_other, hQ0.2.2.1])
    (by simp (disch := decide) only [ρ1, setR_other, hQ0.2.2.2.1])
    (by simp (disch := decide) only [ρ1, setR_other, hQ0.2.2.2.2])
    (by simp [ρ1, setR_other _ _ hVQ.2.2.2.2.2.1]; omega)
    (by simp (disch := decide) only [ρ1, setR_other]; omega)
  let b2 := if (ρ rVal).testBit (ρ twP1) then 1 else 0
  let ρ2 := setR ρ1 rFL b2
  have hEx2' : Runs w (cwExtractBit rVal twP1 rFL) ρ1 p ρ2 p (cb B 2000 2) [] := by
    simpa [ρ2, ρ1, setR_other _ _ hVQ.2.2.2.2.2.1, setR_other _ _ (by decide : twP1 ≠ twX1)] using hEx2
  have hGρ2 : HasTWG c ρ2 := hGρ1.setR rFL (by decide) b2
  let res := if (ρ rVal).testBit (ρ twP0) && (ρ rVal).testBit (ρ twP1) then flipBit (ρ rVal) (ρ twP2) else ρ rVal
  have hIf := ifE_spec (w := w) B (.mul (.reg twX1) (.reg rFL)) (setE rOut (.reg rVal)) (cwFlipBit rVal twP2 rOut)
    ρ2 (setR ρ2 rOut res) p p (cb B 5000 3) []
    (hGρ2.clean rCF (by decide)) hGρ2.clean.tz (by decide) (by decide)
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ2, ρ1, setR_other, setR_same, b1, b2]
        split <;> split <;> omega)
    (fun hz => by
      simp (disch := decide) only [Ex.eval, ρ2, ρ1, setR_other, setR_same, b1, b2] at hz
      have hbf : ((ρ rVal).testBit (ρ twP0) && (ρ rVal).testBit (ρ twP1)) = false := by
        cases h1' : (ρ rVal).testBit (ρ twP0) <;> cases h2' : (ρ rVal).testBit (ρ twP1) <;> simp [h1', h2'] at hz ⊢
      have hres : res = ρ rVal := by simp [res, hbf]
      rw [hres]
      have hS := setE_spec (w := w) B rOut hO (.reg rVal) ⟨fun r hr => by simp [Ex.regs] at hr; subst hr; exact hV, by simp [Ex.need]⟩ ρ2 p hGρ2.clean
        (by simp [Ex.AllLe, ρ2, ρ1, setR_other _ _ hVQ.2.2.2.2.2.2, setR_other _ _ hVQ.2.2.2.2.2.1]; omega)
        (by simp [ρ2, ρ1, setR_other _ _ hOQ.2.2.2.2.2.2.1, setR_other _ _ hOQ.2.2.2.2.2.1, hOut0])
      have hS' : Runs w (setE rOut (.reg rVal)) ρ2 p (setR ρ2 rOut (ρ rVal)) p (cb B 5000 3) [] := by
        simpa [Ex.eval, ρ2, ρ1, setR_other _ _ hVQ.2.2.2.2.2.2, setR_other _ _ hVQ.2.2.2.2.2.1] using
          hS.mono (Nat.le_trans (cb_c (by simp [Ex.cc])) (cb_d (by simp [Ex.dd])))
      exact hS')
    (fun hnz => by
      simp (disch := decide) only [Ex.eval, ρ2, ρ1, setR_other, setR_same, b1, b2] at hnz
      have hbt : ((ρ rVal).testBit (ρ twP0) && (ρ rVal).testBit (ρ twP1)) = true := by
        cases h1' : (ρ rVal).testBit (ρ twP0) <;> cases h2' : (ρ rVal).testBit (ρ twP1) <;> simp [h1', h2'] at hnz ⊢
      have hres : res = flipBit (ρ rVal) (ρ twP2) := by simp [res, hbt]
      rw [hres]
      have hFl := cwFlipBit_spec (w := w) B rVal twP2 rOut hV (by decide) hO
        ⟨hVQ.1, hVQ.2.1, hVQ.2.2.1, hVQ.2.2.2.1, hVQ.2.2.2.2.1⟩ (by decide)
        ⟨hOQ.1, hOQ.2.1, hOQ.2.2.1, hOQ.2.2.2.1, hOQ.2.2.2.2.1⟩ hOQ.2.2.2.2.2.2.2.1 hOQ.2.2.2.2.2.2.2.2
        ρ2 p hGρ2.clean
        ⟨by simp (disch := decide) only [ρ2, ρ1, setR_other, hQ0.1],
         by simp (disch := decide) only [ρ2, ρ1, setR_other, hQ0.2.1],
         by simp (disch := decide) only [ρ2, ρ1, setR_other, hQ0.2.2.1],
         by simp (disch := decide) only [ρ2, ρ1, setR_other, hQ0.2.2.2.1],
         by simp (disch := decide) only [ρ2, ρ1, setR_other, hQ0.2.2.2.2]⟩
        (by simp [ρ2, ρ1, setR_other _ _ hOQ.2.2.2.2.2.2.1, setR_other _ _ hOQ.2.2.2.2.2.1, hOut0])
        (by simp [ρ2, ρ1, setR_other _ _ hVQ.2.2.2.2.2.2, setR_other _ _ hVQ.2.2.2.2.2.1]; omega)
        (by simp (disch := decide) only [ρ2, ρ1, setR_other]; omega)
        (by simp [ρ2, ρ1, setR_other _ _ hVQ.2.2.2.2.2.2, setR_other _ _ hVQ.2.2.2.2.2.1,
              setR_other _ _ (by decide : twP2 ≠ rFL), setR_other _ _ (by decide : twP2 ≠ twX1)]; omega)
      simpa [ρ2, ρ1, setR_other _ _ hVQ.2.2.2.2.2.2, setR_other _ _ hVQ.2.2.2.2.2.1,
             setR_other _ _ (by decide : twP2 ≠ rFL), setR_other _ _ (by decide : twP2 ≠ twX1)] using
        hFl.mono (cb_c (by decide)))
  have hCl1 := clear_spec (w := w) twX1 (setR ρ2 rOut res) p
  have hCl2 := clear_spec (w := w) rFL (setR (setR ρ2 rOut res) twX1 0) p
  have hEnd : setR (setR (setR ρ2 rOut res) twX1 0) rFL 0 = setR ρ rOut res := by
    funext r
    by_cases hf : r = rFL; · subst hf; simp [setR_same, setR_other _ _ (Ne.symm hOQ.2.2.2.2.2.2.1), hFL0]
    by_cases hx : r = twX1; · subst hx; simp [setR_other _ _ hf, setR_same, setR_other _ _ (Ne.symm hOQ.2.2.2.2.2.1), hX0]
    by_cases ho : r = rOut; · subst ho; simp [setR_other _ _ hf, setR_other _ _ hx, setR_same]
    simp [ρ2, ρ1, setR_other _ _ hf, setR_other _ _ hx, setR_other _ _ ho]
  have hAll := hEx1.seq (hEx2'.seq (hIf.seq (hCl1.seq hCl2)))
  rw [hEnd] at hAll
  refine (hAll.mono ?_).out (by simp)
  have ha0 : cb B 2000 2 ≤ cb B 2000 3 := cb_d (by decide)
  have ha1 : cb B (Ex.mul (.reg twX1) (.reg rFL)).cc (Ex.mul (.reg twX1) (.reg rFL)).dd ≤ cb B 200 3 :=
    Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
  have ha2 : 6 * B + 17 ≤ cb B 100 3 := Nat.le_trans (cb_lin 6 17 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
  have ha3 : (6 * (setR ρ2 rOut res) twX1 + 2) + (6 * (setR (setR ρ2 rOut res) twX1 0) rFL + 2) ≤ cb B 100 3 := by
    have e1 : (setR ρ2 rOut res) twX1 = b1 := by
      simp [ρ2, ρ1, setR_other _ _ (Ne.symm hOQ.2.2.2.2.2.1), setR_other _ _ (by decide : twX1 ≠ rFL), setR_same]
    have e2 : (setR (setR ρ2 rOut res) twX1 0) rFL = b2 := by
      simp [ρ2, setR_other _ _ (by decide : rFL ≠ twX1), setR_other _ _ (Ne.symm hOQ.2.2.2.2.2.2.1), setR_same]
    rw [e1, e2]; have : b1 ≤ 1 := by dsimp [b1]; split <;> omega
    have : b2 ≤ 1 := by dsimp [b2]; split <;> omega
    exact Nat.le_trans (show (6 * b1 + 2) + (6 * b2 + 2) ≤ cb B 16 0 by simp [cb]; omega) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
  unfold cb at *; omega

private def twEmitGateToffoli : Stmt NR :=
  .seq (twToffAxis twA twJ) (.seq (twToffAxis twB twJC) twEmitGateCopy)

private theorem twEmitGateToffoli_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (σ : Regs NR) (p : Nat) (hG : HasTWG c σ)
    (hZ : σ twJ = 0 ∧ σ twJC = 0 ∧ σ twX1 = 0 ∧ σ rFL = 0 ∧ σ rG1 = 0 ∧ σ rG2 = 0 ∧
      σ cwQ1 = 0 ∧ σ cwQ2 = 0 ∧ σ cwQ3 = 0 ∧ σ cwQ4 = 0 ∧ σ cwQ5 = 0)
    (ht : σ twT < Ltw c) (ha : σ twA < 2 ^ (workBagAt c (σ twT)).length)
    (hb : σ twB < 2 ^ (workBagAt c (σ twT)).length)
    (hic1 : σ twP0 < (workBagAt c (σ twT)).length) (hic2 : σ twP1 < (workBagAt c (σ twT)).length)
    (hit : σ twP2 < (workBagAt c (σ twT)).length)
    (hB : 200 * (Wtw c + STEPtw c + Dtw c + 100) ≤ B) :
    let w := encodeQuantumCircuit c
    let fa := if (σ twA).testBit (σ twP0) && (σ twA).testBit (σ twP1) then flipBit (σ twA) (σ twP2) else σ twA
    let fb := if (σ twB).testBit (σ twP0) && (σ twB).testBit (σ twP1) then flipBit (σ twB) (σ twP2) else σ twB
    Runs w twEmitGateToffoli σ p σ p (cb B 45000 3)
      (E (Wtw c) (CutwidthUniform.copyRegG (Btw c)
        (twMergeBase c (σ twT) + twCellOff c fa fb)
        (twGateBase c (σ twT) + twCellOff c (σ twA) (σ twB)))) := by
  let w := encodeQuantumCircuit c
  have hdWle : 2 ^ (workBagAt c (σ twT)).length ≤ Dtw c :=
    Nat.pow_le_pow_right (by decide) (workBagAt_le_treewidth c ht)
  let fa := if (σ twA).testBit (σ twP0) && (σ twA).testBit (σ twP1) then flipBit (σ twA) (σ twP2) else σ twA
  let fb := if (σ twB).testBit (σ twP0) && (σ twB).testBit (σ twP1) then flipBit (σ twB) (σ twP2) else σ twB
  have hfa : fa < Dtw c := by
    by_cases h : ((σ twA).testBit (σ twP0) && (σ twA).testBit (σ twP1)) = true
    · simp [fa, h]; exact Nat.lt_of_lt_of_le (flipBit_lt_two_pow ha hit) hdWle
    · simp [fa, h]; exact Nat.lt_of_lt_of_le ha hdWle
  have hfb : fb < Dtw c := by
    by_cases h : ((σ twB).testBit (σ twP0) && (σ twB).testBit (σ twP1)) = true
    · simp [fb, h]; exact Nat.lt_of_lt_of_le (flipBit_lt_two_pow hb hit) hdWle
    · simp [fb, h]; exact Nat.lt_of_lt_of_le hb hdWle
  have hA := twToffAxis_spec c B twA twJ (by decide) (by decide) (by decide) (by decide)
    σ p hG ht ha hic1 hic2 hit hZ.1 hZ.2.2.1 hZ.2.2.2.1
    ⟨hZ.2.2.2.2.2.2.1, hZ.2.2.2.2.2.2.2.1, hZ.2.2.2.2.2.2.2.2.1, hZ.2.2.2.2.2.2.2.2.2.1, hZ.2.2.2.2.2.2.2.2.2.2⟩ hB
  let σ1 := setR σ twJ fa
  have hG1 : HasTWG c σ1 := hG.setR twJ (by decide) fa
  have hB' := twToffAxis_spec c B twB twJC (by decide) (by decide) (by decide) (by decide) σ1 p hG1
    (by simp (disch := decide) only [σ1, setR_other]; exact ht)
    (by simp (disch := decide) only [σ1, setR_other]; exact hb)
    (by simp (disch := decide) only [σ1, setR_other]; exact hic1)
    (by simp (disch := decide) only [σ1, setR_other]; exact hic2)
    (by simp (disch := decide) only [σ1, setR_other]; exact hit)
    (by simp (disch := decide) only [σ1, setR_other, hZ.2.1])
    (by simp (disch := decide) only [σ1, setR_other, hZ.2.2.1])
    (by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.1])
    ⟨by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.1],
     by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.1],
     by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.2.1],
     by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.1],
     by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2]⟩ hB
  let σ2 := setR σ1 twJC fb
  have hB'' : Runs w (twToffAxis twB twJC) σ1 p σ2 p (cb B 16000 3) [] := by
    simpa (disch := decide) only [σ2, σ1, setR_other] using hB'
  have hG2 : HasTWG c σ2 := hG1.setR twJC (by decide) fb
  have hCp := twEmitGateCopy_spec c B σ2 p hG2
    ⟨by simp (disch := decide) only [σ2, σ1, setR_other, hZ.2.2.2.2.1],
     by simp (disch := decide) only [σ2, σ1, setR_other, hZ.2.2.2.2.2.1],
     by simp (disch := decide) only [σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.1],
     by simp (disch := decide) only [σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.1]⟩
    (by simp (disch := decide) only [σ2, σ1, setR_other]; exact ht)
    (by simp (disch := decide) only [σ2, σ1, setR_other]; omega)
    (by simp (disch := decide) only [σ2, σ1, setR_other]; omega)
    (by simp (disch := decide) only [σ2, σ1, setR_other, setR_same]; exact hfa)
    (by simp (disch := decide) only [σ2, setR_same]; exact hfb) hB
  have hEnd : setR (setR σ2 twJ 0) twJC 0 = σ := by
    funext r
    by_cases hjc : r = twJC; · subst hjc; simp [setR_same, hZ.2.1]
    by_cases hj : r = twJ; · subst hj; simp [setR_other _ _ hjc, setR_same, hZ.1]
    simp [σ2, σ1, setR_other _ _ hjc, setR_other _ _ hj]
  have hAll := hA.seq (hB''.seq hCp)
  rw [hEnd] at hAll
  refine (hAll.mono (by unfold cb; omega)).out ?_
  simp (disch := decide) only [σ2, σ1, setR_other, setR_same, List.nil_append]; rfl

private def twEmitGateH1 : Stmt NR :=
  .seq (cwExtractBit twB twP0 rFL)
    (.seq (setE rG1 (.add eTwMergeBase (eTwCellOff twJ twJC)))
      (.seq (setE rG2 (.add eTwMergeBase (eTwCellOff twJ twX1)))
        (.seq (setE rG3 eTwGateCellScr)
          (.seq (setE twDO (.add (.reg rG3) (.reg cwB)))
            (.seq (cwEmitAddSub rFL rG1 rG2 rG3 twDO)
              (.seq (clear rG1) (.seq (clear rG2) (.seq (clear rG3)
                (.seq (clear twDO) (clear rFL))))))))))

private def twEmitGateH2 : Stmt NR :=
  .seq (cwExtractBit twA twP0 rFL)
    (.seq (setE rG1 eTwGateCellScr)
      (.seq (setE rG2 (.add eTwMergeBase (eTwCellOff twJ twJC)))
        (.seq (setE rG3 (.add (.add (.reg rG1) (.reg cwB)) (.reg cwC)))
          (.seq (setE twDO (.add (.reg rG3) (.reg cwB)))
            (.seq (cwEmitAddSub rFL rG1 rG2 rG3 twDO)
              (.seq (clear rG1) (.seq (clear rG2) (.seq (clear rG3)
                (.seq (clear twDO) (clear rFL))))))))))

private def twEmitGateHXor : Stmt NR :=
  .seq (cwExtractBit twA twP0 twJC)
    (.seq (cwExtractBit twB twP0 rG1)
      (.seq (setE rFL (.add (.sub (.reg twJC) (.reg rG1)) (.sub (.reg rG1) (.reg twJC))))
        (.seq (clear twJC) (clear rG1))))

private def twEmitGateH3Body : Stmt NR :=
  .seq (setE rG1 (.add (.add eTwGateCellScr (.reg cwB)) (.reg cwC)))
    (.seq (setE rG2 (.add eTwMergeBase (eTwCellOff twJ twX1)))
      (.seq (setE rG3 (.add eTwGateBase (eTwCellOff twA twB)))
        (.seq (setE twDO (.add (.add (.reg rG1) (.reg cwB)) (.reg cwC)))
          (.seq (cwEmitAddSub rFL rG1 rG2 rG3 twDO)
            (.seq (clear rG1) (.seq (clear rG2) (.seq (clear rG3)
              (.seq (clear twDO) (clear rFL)))))))))

private def twEmitGateH3 : Stmt NR :=
  .seq twEmitGateHXor twEmitGateH3Body

private theorem twEmitGateH1_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (σ : Regs NR) (p : Nat) (hG : HasTWG c σ)
    (hZ : σ twDO = 0 ∧ σ rFL = 0 ∧ σ rG1 = 0 ∧ σ rG2 = 0 ∧ σ rG3 = 0 ∧
      σ cwQ2 = 0 ∧ σ cwQ3 = 0 ∧ σ cwQ4 = 0 ∧ σ cwQ5 = 0)
    (ht : σ twT < Ltw c) (ha : σ twA < Dtw c) (hb : σ twB < Dtw c)
    (hJ : σ twJ < Dtw c) (hJC : σ twJC < Dtw c) (hX1 : σ twX1 < Dtw c) (hP0 : σ twP0 < Dtw c)
    (hB : 200 * (Wtw c + STEPtw c + Dtw c + 100) ≤ B) :
    let w := encodeQuantumCircuit c
    let scr := twGateScr c (σ twT) + (σ twA * Dtw c + σ twB) * GSCRtw c
    Runs w twEmitGateH1 σ p σ p (cb B 75000 3)
      (E (Wtw c) (addSubG (Btw c) ((σ twB).testBit (σ twP0))
        (twMergeBase c (σ twT) + twCellOff c (σ twJ) (σ twJC))
        (twMergeBase c (σ twT) + twCellOff c (σ twJ) (σ twX1))
        scr (scr + Btw c))) := by
  let w := encodeQuantumCircuit c
  have h1 := tw_layout_bounds c
  have ⟨hStepLe, hScrLe, hGBLe, _⟩ := twEmitGateH_bounds c ht ha hb
  have hOff1 := twCellOff_add_le c hJ hJC
  have hOff2 := twCellOff_add_le c hJ hX1
  have hMB : twMergeBase c (σ twT) + TBYTEStw c ≤ Wtw c := by
    have : twMergeBase c (σ twT) + TBYTEStw c ≤ twStepBase c (σ twT) + STEPtw c := by
      unfold twMergeBase twMergeScr STEPtw; omega
    omega
  have hBle : Btw c ≤ STEPtw c := by have := h1.2.2.2.2.2.2.1; unfold STEPtw; omega
  have hEx := cwExtractBit_spec (w := w) B twB twP0 rFL (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) σ p hG.clean hZ.2.1
    hZ.2.2.2.2.2.1 hZ.2.2.2.2.2.2.1 hZ.2.2.2.2.2.2.2.1 hZ.2.2.2.2.2.2.2.2 (by omega) (by omega)
  let sb := if (σ twB).testBit (σ twP0) then 1 else 0
  let σ1 := setR σ rFL sb
  have hG1 : HasTWG c σ1 := hG.setR rFL (by decide) sb
  let v1 := twMergeBase c (σ twT) + twCellOff c (σ twJ) (σ twJC)
  let v2 := twMergeBase c (σ twT) + twCellOff c (σ twJ) (σ twX1)
  let scr := twGateScr c (σ twT) + (σ twA * Dtw c + σ twB) * GSCRtw c
  have hS1 := setE_spec (w := w) B rG1 (by decide) (.add eTwMergeBase (eTwCellOff twJ twJC)) (by decide)
    σ1 p hG1.clean
    (twMergeAddr_allLe c B twJ twJC σ1 hG1 (by simp (disch := decide) only [σ1, setR_other]; exact ht)
      (by simp (disch := decide) only [σ1, setR_other]; exact hJ)
      (by simp (disch := decide) only [σ1, setR_other]; exact hJC) hB)
    (by simp (disch := decide) only [σ1, setR_other, hZ.2.2.1]; exact Nat.zero_le _)
  have hEv1 : (Ex.add eTwMergeBase (eTwCellOff twJ twJC)).eval σ1 = v1 := by
    simp (disch := decide) only [Ex.eval, eTwMergeBase, eTwStepBase, eTwCellOff, σ1, setR_other,
      hG.hSTRIDE, hG.hCELLS, hG.hISCR, hG.hD, hG.hB]; rfl
  rw [hEv1] at hS1
  let σ2 := setR σ1 rG1 v1
  have hG2 : HasTWG c σ2 := hG1.setR rG1 (by decide) v1
  have hS2 := setE_spec (w := w) B rG2 (by decide) (.add eTwMergeBase (eTwCellOff twJ twX1)) (by decide)
    σ2 p hG2.clean
    (twMergeAddr_allLe c B twJ twX1 σ2 hG2 (by simp (disch := decide) only [σ2, σ1, setR_other]; exact ht)
      (by simp (disch := decide) only [σ2, σ1, setR_other]; exact hJ)
      (by simp (disch := decide) only [σ2, σ1, setR_other]; exact hX1) hB)
    (by simp (disch := decide) only [σ2, σ1, setR_other, hZ.2.2.2.1]; exact Nat.zero_le _)
  have hEv2 : (Ex.add eTwMergeBase (eTwCellOff twJ twX1)).eval σ2 = v2 := by
    simp (disch := decide) only [Ex.eval, eTwMergeBase, eTwStepBase, eTwCellOff, σ2, σ1, setR_other,
      hG.hSTRIDE, hG.hCELLS, hG.hISCR, hG.hD, hG.hB]; rfl
  rw [hEv2] at hS2
  let σ3 := setR σ2 rG2 v2
  have hG3 : HasTWG c σ3 := hG2.setR rG2 (by decide) v2
  have hS3 := setE_spec (w := w) B rG3 (by decide) eTwGateCellScr (by decide)
    σ3 p hG3.clean
    ((twGateAddr_allLe c B σ3 hG3 (by simp (disch := decide) only [σ3, σ2, σ1, setR_other]; exact ht)
      (by simp (disch := decide) only [σ3, σ2, σ1, setR_other]; exact ha)
      (by simp (disch := decide) only [σ3, σ2, σ1, setR_other]; exact hb) hB).2.1)
    (by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hZ.2.2.2.2.1]; exact Nat.zero_le _)
  have hEv3 : eTwGateCellScr.eval σ3 = scr := by
    simp (disch := decide) only [Ex.eval, eTwGateCellScr, eTwGateScr, eTwMergeBase, eTwStepBase,
      σ3, σ2, σ1, setR_other, hG.hSTRIDE, hG.hCELLS, hG.hISCR, hG.hTBYTES, hG.hD, hG.hGSCR]; rfl
  rw [hEv3] at hS3
  let σ4 := setR σ3 rG3 scr
  have hG4 : HasTWG c σ4 := hG3.setR rG3 (by decide) scr
  have hS4 := setE_spec (w := w) B twDO (by decide) (.add (.reg rG3) (.reg cwB)) (by decide)
    σ4 p hG4.clean (by
      simp only [Ex.AllLe, Ex.eval, hG4.hB]
      simp (disch := decide) only [σ4, setR_same]
      have : GSCRtw c = 2 * Btw c + 3 * Ctw c := rfl
      repeat (first | apply And.intro | omega))
    (by simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other, hZ.1]; exact Nat.zero_le _)
  have hEv4 : (Ex.add (.reg rG3) (.reg cwB)).eval σ4 = scr + Btw c := by
    simp only [Ex.eval, hG4.hB]; simp (disch := decide) only [σ4, setR_same]
  rw [hEv4] at hS4
  let σ5 := setR σ4 twDO (scr + Btw c)
  have hG5 : HasTWG c σ5 := hG4.setR twDO (by decide) (scr + Btw c)
  have hAdd := cwEmitAddSub_spec (w := w) B rFL rG1 rG2 rG3 twDO
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    σ5 p hG5.clean
    (by simp (disch := decide) only [σ5, σ4, σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.1])
    (by simp (disch := decide) only [σ5, σ4, σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.1])
    (by simp (disch := decide) only [σ5, σ4, σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.1])
    (by simp (disch := decide) only [σ5, σ4, σ3, σ2, σ1, setR_other, setR_same, sb]; split <;> omega)
    (by rw [hG5.hB]; omega)
    (by rw [hG5.hB, hG5.hW]; simp (disch := decide) only [σ5, σ4, σ3, σ2, σ1, setR_other, setR_same]
        have : GSCRtw c = 2 * Btw c + 3 * Ctw c := rfl; omega)
  have hC1 := clear_spec (w := w) rG1 σ5 p
  have hC2 := clear_spec (w := w) rG2 (setR σ5 rG1 0) p
  have hC3 := clear_spec (w := w) rG3 (setR (setR σ5 rG1 0) rG2 0) p
  have hC4 := clear_spec (w := w) twDO (setR (setR (setR σ5 rG1 0) rG2 0) rG3 0) p
  have hC5 := clear_spec (w := w) rFL (setR (setR (setR (setR σ5 rG1 0) rG2 0) rG3 0) twDO 0) p
  have hEnd : setR (setR (setR (setR (setR σ5 rG1 0) rG2 0) rG3 0) twDO 0) rFL 0 = σ := by
    funext r
    by_cases hf : r = rFL; · subst hf; simp [setR_same, hZ.2.1]
    by_cases hd : r = twDO; · subst hd; simp [setR_other _ _ hf, setR_same, hZ.1]
    by_cases h3 : r = rG3; · subst h3; simp [setR_other _ _ hf, setR_other _ _ hd, setR_same, hZ.2.2.2.2.1]
    by_cases h2 : r = rG2; · subst h2; simp [setR_other _ _ hf, setR_other _ _ hd, setR_other _ _ h3, setR_same, hZ.2.2.2.1]
    by_cases h1' : r = rG1; · subst h1'; simp [setR_other _ _ hf, setR_other _ _ hd, setR_other _ _ h3, setR_other _ _ h2, setR_same, hZ.2.2.1]
    simp [σ5, σ4, σ3, σ2, σ1, setR_other _ _ hf, setR_other _ _ hd, setR_other _ _ h3, setR_other _ _ h2, setR_other _ _ h1']
  have hAll := hEx.seq (hS1.seq (hS2.seq (hS3.seq (hS4.seq (hAdd.seq (hC1.seq (hC2.seq (hC3.seq (hC4.seq hC5)))))))))
  rw [hEnd] at hAll
  refine (hAll.mono ?_).out ?_
  · have hc0 : cb B 2000 2 ≤ cb B 2000 3 := cb_d (by decide)
    have hc1 : cb B ((Ex.add eTwMergeBase (eTwCellOff twJ twJC)).cc + 20) (max (Ex.add eTwMergeBase (eTwCellOff twJ twJC)).dd 1) ≤ cb B 500 3 :=
      Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
    have hc2 : cb B ((Ex.add eTwMergeBase (eTwCellOff twJ twX1)).cc + 20) (max (Ex.add eTwMergeBase (eTwCellOff twJ twX1)).dd 1) ≤ cb B 500 3 :=
      Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
    have hc3 : cb B (eTwGateCellScr.cc + 20) (max eTwGateCellScr.dd 1) ≤ cb B 500 3 :=
      Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
    have hc4 : cb B ((Ex.add (.reg rG3) (.reg cwB)).cc + 20) (max (Ex.add (.reg rG3) (.reg cwB)).dd 1) ≤ cb B 200 3 :=
      Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
    have hcl : (6 * σ5 rG1 + 2) + ((6 * (setR σ5 rG1 0) rG2 + 2) +
        ((6 * (setR (setR σ5 rG1 0) rG2 0) rG3 + 2) +
         ((6 * (setR (setR (setR σ5 rG1 0) rG2 0) rG3 0) twDO + 2) +
          (6 * (setR (setR (setR (setR σ5 rG1 0) rG2 0) rG3 0) twDO 0) rFL + 2)))) ≤ cb B 500 3 := by
      simp (disch := decide) only [σ5, σ4, σ3, σ2, σ1, setR_other, setR_same]
      have : sb ≤ 1 := by dsimp [sb]; split <;> omega
      have : GSCRtw c = 2 * Btw c + 3 * Ctw c := rfl
      exact Nat.le_trans (show (6 * v1 + 2) + ((6 * v2 + 2) + ((6 * scr + 2) + ((6 * (scr + Btw c) + 2) + (6 * sb + 2)))) ≤ 30 * B + 10 by omega)
        (Nat.le_trans (cb_lin 30 10 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide))))
    unfold cb at *; omega
  · rw [hG5.hW, hG5.hB]
    simp (disch := decide) only [σ5, σ4, σ3, σ2, σ1, setR_other, setR_same, List.nil_append, List.append_nil]
    rw [show decide (sb ≠ 0) = (σ twB).testBit (σ twP0) from decide_ite_one_zero _]

private theorem twEmitGateH2_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (σ : Regs NR) (p : Nat) (hG : HasTWG c σ)
    (hZ : σ twDO = 0 ∧ σ rFL = 0 ∧ σ rG1 = 0 ∧ σ rG2 = 0 ∧ σ rG3 = 0 ∧
      σ cwQ2 = 0 ∧ σ cwQ3 = 0 ∧ σ cwQ4 = 0 ∧ σ cwQ5 = 0)
    (ht : σ twT < Ltw c) (ha : σ twA < Dtw c) (hb : σ twB < Dtw c)
    (hJ : σ twJ < Dtw c) (hJC : σ twJC < Dtw c) (hP0 : σ twP0 < Dtw c)
    (hB : 200 * (Wtw c + STEPtw c + Dtw c + 100) ≤ B) :
    let w := encodeQuantumCircuit c
    let scr := twGateScr c (σ twT) + (σ twA * Dtw c + σ twB) * GSCRtw c
    let tmp2 := scr + Btw c + Ctw c
    Runs w twEmitGateH2 σ p σ p (cb B 75000 3)
      (E (Wtw c) (addSubG (Btw c) ((σ twA).testBit (σ twP0))
        scr (twMergeBase c (σ twT) + twCellOff c (σ twJ) (σ twJC))
        tmp2 (tmp2 + Btw c))) := by
  let w := encodeQuantumCircuit c
  have h1 := tw_layout_bounds c
  have ⟨hStepLe, hScrLe, hGBLe, _⟩ := twEmitGateH_bounds c ht ha hb
  have hOff2 := twCellOff_add_le c hJ hJC
  have hMB : twMergeBase c (σ twT) + TBYTEStw c ≤ Wtw c := by
    have : twMergeBase c (σ twT) + TBYTEStw c ≤ twStepBase c (σ twT) + STEPtw c := by
      unfold twMergeBase twMergeScr STEPtw; omega
    omega
  have hBle : Btw c ≤ STEPtw c := by have := h1.2.2.2.2.2.2.1; unfold STEPtw; omega
  have hCle : Ctw c ≤ STEPtw c := by
    have := h1.2.2.2.2.2.2.2.2.1; have := h1.2.2.2.2.2.2.2.2.2.2.1; unfold STEPtw; omega
  have hEx := cwExtractBit_spec (w := w) B twA twP0 rFL (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) σ p hG.clean hZ.2.1
    hZ.2.2.2.2.2.1 hZ.2.2.2.2.2.2.1 hZ.2.2.2.2.2.2.2.1 hZ.2.2.2.2.2.2.2.2 (by omega) (by omega)
  let sa := if (σ twA).testBit (σ twP0) then 1 else 0
  let σ1 := setR σ rFL sa
  have hG1 : HasTWG c σ1 := hG.setR rFL (by decide) sa
  let scr := twGateScr c (σ twT) + (σ twA * Dtw c + σ twB) * GSCRtw c
  let v2 := twMergeBase c (σ twT) + twCellOff c (σ twJ) (σ twJC)
  let tmp2 := scr + Btw c + Ctw c
  have hS1 := setE_spec (w := w) B rG1 (by decide) eTwGateCellScr (by decide)
    σ1 p hG1.clean
    ((twGateAddr_allLe c B σ1 hG1 (by simp (disch := decide) only [σ1, setR_other]; exact ht)
      (by simp (disch := decide) only [σ1, setR_other]; exact ha)
      (by simp (disch := decide) only [σ1, setR_other]; exact hb) hB).2.1)
    (by simp (disch := decide) only [σ1, setR_other, hZ.2.2.1]; exact Nat.zero_le _)
  have hEv1 : eTwGateCellScr.eval σ1 = scr := by
    simp (disch := decide) only [Ex.eval, eTwGateCellScr, eTwGateScr, eTwMergeBase, eTwStepBase,
      σ1, setR_other, hG.hSTRIDE, hG.hCELLS, hG.hISCR, hG.hTBYTES, hG.hD, hG.hGSCR]; rfl
  rw [hEv1] at hS1
  let σ2 := setR σ1 rG1 scr
  have hG2 : HasTWG c σ2 := hG1.setR rG1 (by decide) scr
  have hS2 := setE_spec (w := w) B rG2 (by decide) (.add eTwMergeBase (eTwCellOff twJ twJC)) (by decide)
    σ2 p hG2.clean
    (twMergeAddr_allLe c B twJ twJC σ2 hG2 (by simp (disch := decide) only [σ2, σ1, setR_other]; exact ht)
      (by simp (disch := decide) only [σ2, σ1, setR_other]; exact hJ)
      (by simp (disch := decide) only [σ2, σ1, setR_other]; exact hJC) hB)
    (by simp (disch := decide) only [σ2, σ1, setR_other, hZ.2.2.2.1]; exact Nat.zero_le _)
  have hEv2 : (Ex.add eTwMergeBase (eTwCellOff twJ twJC)).eval σ2 = v2 := by
    simp (disch := decide) only [Ex.eval, eTwMergeBase, eTwStepBase, eTwCellOff, σ2, σ1, setR_other,
      hG.hSTRIDE, hG.hCELLS, hG.hISCR, hG.hD, hG.hB]; rfl
  rw [hEv2] at hS2
  let σ3 := setR σ2 rG2 v2
  have hG3 : HasTWG c σ3 := hG2.setR rG2 (by decide) v2
  have hS3 := setE_spec (w := w) B rG3 (by decide) (.add (.add (.reg rG1) (.reg cwB)) (.reg cwC)) (by decide)
    σ3 p hG3.clean (by
      simp only [Ex.AllLe, Ex.eval, hG3.hB, hG3.hC]
      simp (disch := decide) only [σ3, σ2, setR_other, setR_same]
      have : GSCRtw c = 2 * Btw c + 3 * Ctw c := rfl
      repeat (first | apply And.intro | omega))
    (by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hZ.2.2.2.2.1]; exact Nat.zero_le _)
  have hEv3 : (Ex.add (.add (.reg rG1) (.reg cwB)) (.reg cwC)).eval σ3 = tmp2 := by
    simp only [Ex.eval, hG3.hB, hG3.hC]; simp (disch := decide) only [σ3, σ2, setR_other, setR_same]; rfl
  rw [hEv3] at hS3
  let σ4 := setR σ3 rG3 tmp2
  have hG4 : HasTWG c σ4 := hG3.setR rG3 (by decide) tmp2
  have hS4 := setE_spec (w := w) B twDO (by decide) (.add (.reg rG3) (.reg cwB)) (by decide)
    σ4 p hG4.clean (by
      simp only [Ex.AllLe, Ex.eval, hG4.hB]
      simp (disch := decide) only [σ4, setR_same]
      have : GSCRtw c = 2 * Btw c + 3 * Ctw c := rfl
      repeat (first | apply And.intro | omega))
    (by simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other, hZ.1]; exact Nat.zero_le _)
  have hEv4 : (Ex.add (.reg rG3) (.reg cwB)).eval σ4 = tmp2 + Btw c := by
    simp only [Ex.eval, hG4.hB]; simp (disch := decide) only [σ4, setR_same]
  rw [hEv4] at hS4
  let σ5 := setR σ4 twDO (tmp2 + Btw c)
  have hG5 : HasTWG c σ5 := hG4.setR twDO (by decide) (tmp2 + Btw c)
  have hAdd := cwEmitAddSub_spec (w := w) B rFL rG1 rG2 rG3 twDO
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    σ5 p hG5.clean
    (by simp (disch := decide) only [σ5, σ4, σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.1])
    (by simp (disch := decide) only [σ5, σ4, σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.1])
    (by simp (disch := decide) only [σ5, σ4, σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.1])
    (by simp (disch := decide) only [σ5, σ4, σ3, σ2, σ1, setR_other, setR_same, sa]; split <;> omega)
    (by rw [hG5.hB]; omega)
    (by rw [hG5.hB, hG5.hW]; simp (disch := decide) only [σ5, σ4, σ3, σ2, σ1, setR_other, setR_same]
        have : GSCRtw c = 2 * Btw c + 3 * Ctw c := rfl; omega)
  have hC1 := clear_spec (w := w) rG1 σ5 p
  have hC2 := clear_spec (w := w) rG2 (setR σ5 rG1 0) p
  have hC3 := clear_spec (w := w) rG3 (setR (setR σ5 rG1 0) rG2 0) p
  have hC4 := clear_spec (w := w) twDO (setR (setR (setR σ5 rG1 0) rG2 0) rG3 0) p
  have hC5 := clear_spec (w := w) rFL (setR (setR (setR (setR σ5 rG1 0) rG2 0) rG3 0) twDO 0) p
  have hEnd : setR (setR (setR (setR (setR σ5 rG1 0) rG2 0) rG3 0) twDO 0) rFL 0 = σ := by
    funext r
    by_cases hf : r = rFL; · subst hf; simp [setR_same, hZ.2.1]
    by_cases hd : r = twDO; · subst hd; simp [setR_other _ _ hf, setR_same, hZ.1]
    by_cases h3 : r = rG3; · subst h3; simp [setR_other _ _ hf, setR_other _ _ hd, setR_same, hZ.2.2.2.2.1]
    by_cases h2 : r = rG2; · subst h2; simp [setR_other _ _ hf, setR_other _ _ hd, setR_other _ _ h3, setR_same, hZ.2.2.2.1]
    by_cases h1' : r = rG1; · subst h1'; simp [setR_other _ _ hf, setR_other _ _ hd, setR_other _ _ h3, setR_other _ _ h2, setR_same, hZ.2.2.1]
    simp [σ5, σ4, σ3, σ2, σ1, setR_other _ _ hf, setR_other _ _ hd, setR_other _ _ h3, setR_other _ _ h2, setR_other _ _ h1']
  have hAll := hEx.seq (hS1.seq (hS2.seq (hS3.seq (hS4.seq (hAdd.seq (hC1.seq (hC2.seq (hC3.seq (hC4.seq hC5)))))))))
  rw [hEnd] at hAll
  refine (hAll.mono ?_).out ?_
  · have hc0 : cb B 2000 2 ≤ cb B 2000 3 := cb_d (by decide)
    have hc1 : cb B (eTwGateCellScr.cc + 20) (max eTwGateCellScr.dd 1) ≤ cb B 500 3 :=
      Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
    have hc2 : cb B ((Ex.add eTwMergeBase (eTwCellOff twJ twJC)).cc + 20) (max (Ex.add eTwMergeBase (eTwCellOff twJ twJC)).dd 1) ≤ cb B 500 3 :=
      Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
    have hc3 : cb B ((Ex.add (.add (.reg rG1) (.reg cwB)) (.reg cwC)).cc + 20) (max (Ex.add (.add (.reg rG1) (.reg cwB)) (.reg cwC)).dd 1) ≤ cb B 200 3 :=
      Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
    have hc4 : cb B ((Ex.add (.reg rG3) (.reg cwB)).cc + 20) (max (Ex.add (.reg rG3) (.reg cwB)).dd 1) ≤ cb B 200 3 :=
      Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
    have hcl : (6 * σ5 rG1 + 2) + ((6 * (setR σ5 rG1 0) rG2 + 2) +
        ((6 * (setR (setR σ5 rG1 0) rG2 0) rG3 + 2) +
         ((6 * (setR (setR (setR σ5 rG1 0) rG2 0) rG3 0) twDO + 2) +
          (6 * (setR (setR (setR (setR σ5 rG1 0) rG2 0) rG3 0) twDO 0) rFL + 2)))) ≤ cb B 500 3 := by
      simp (disch := decide) only [σ5, σ4, σ3, σ2, σ1, setR_other, setR_same]
      have : sa ≤ 1 := by dsimp [sa]; split <;> omega
      have : GSCRtw c = 2 * Btw c + 3 * Ctw c := rfl
      exact Nat.le_trans (show (6 * scr + 2) + ((6 * v2 + 2) + ((6 * tmp2 + 2) + ((6 * (tmp2 + Btw c) + 2) + (6 * sa + 2)))) ≤ 30 * B + 10 by omega)
        (Nat.le_trans (cb_lin 30 10 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide))))
    unfold cb at *; omega
  · rw [hG5.hW, hG5.hB]
    simp (disch := decide) only [σ5, σ4, σ3, σ2, σ1, setR_other, setR_same, List.nil_append, List.append_nil]
    rw [show decide (sa ≠ 0) = (σ twA).testBit (σ twP0) from decide_ite_one_zero _]

private theorem twEmitGateHXor_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (σ : Regs NR) (p : Nat) (hG : HasTWG c σ)
    (hZ : σ twJC = 0 ∧ σ rFL = 0 ∧ σ rG1 = 0 ∧
      σ cwQ2 = 0 ∧ σ cwQ3 = 0 ∧ σ cwQ4 = 0 ∧ σ cwQ5 = 0)
    (ha : σ twA < Dtw c) (hb : σ twB < Dtw c) (hP0 : σ twP0 < Dtw c)
    (hB : 200 * (Wtw c + STEPtw c + Dtw c + 100) ≤ B) :
    Runs (encodeQuantumCircuit c) twEmitGateHXor σ p
      (setR σ rFL (if (σ twA).testBit (σ twP0) != (σ twB).testBit (σ twP0) then 1 else 0)) p (cb B 6000 3) [] := by
  let w := encodeQuantumCircuit c
  have hExA := cwExtractBit_spec (w := w) B twA twP0 twJC (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) σ p hG.clean hZ.1
    hZ.2.2.2.1 hZ.2.2.2.2.1 hZ.2.2.2.2.2.1 hZ.2.2.2.2.2.2 (by omega) (by omega)
  let sa := if (σ twA).testBit (σ twP0) then 1 else 0
  let ρ1 := setR σ twJC sa
  have hGρ1 : HasTWG c ρ1 := hG.setR twJC (by decide) sa
  have hExB := cwExtractBit_spec (w := w) B twB twP0 rG1 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ρ1 p hGρ1.clean
    (by simp (disch := decide) only [ρ1, setR_other, hZ.2.2.1])
    (by simp (disch := decide) only [ρ1, setR_other, hZ.2.2.2.1])
    (by simp (disch := decide) only [ρ1, setR_other, hZ.2.2.2.2.1])
    (by simp (disch := decide) only [ρ1, setR_other, hZ.2.2.2.2.2.1])
    (by simp (disch := decide) only [ρ1, setR_other, hZ.2.2.2.2.2.2])
    (by simp (disch := decide) only [ρ1, setR_other]; omega)
    (by simp (disch := decide) only [ρ1, setR_other]; omega)
  let sb := if (σ twB).testBit (σ twP0) then 1 else 0
  let ρ2 := setR ρ1 rG1 sb
  have hExB' : Runs w (cwExtractBit twB twP0 rG1) ρ1 p ρ2 p (cb B 2000 2) [] := by
    simpa (disch := decide) only [ρ2, ρ1, setR_other] using hExB
  have hGρ2 : HasTWG c ρ2 := hGρ1.setR rG1 (by decide) sb
  let xorv := if (σ twA).testBit (σ twP0) != (σ twB).testBit (σ twP0) then 1 else 0
  have hXorEq : (sa - sb) + (sb - sa) = xorv := by
    dsimp [sa, sb, xorv]; cases (σ twA).testBit (σ twP0) <;> cases (σ twB).testBit (σ twP0) <;> rfl
  have hSXor := setE_spec (w := w) B rFL (by decide)
    (.add (.sub (.reg twJC) (.reg rG1)) (.sub (.reg rG1) (.reg twJC))) (by decide)
    ρ2 p hGρ2.clean (by
      simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ2, ρ1, setR_other, setR_same]
      have : sa ≤ 1 := by dsimp [sa]; split <;> omega
      have : sb ≤ 1 := by dsimp [sb]; split <;> omega
      repeat (first | apply And.intro | omega))
    (by simp (disch := decide) only [ρ2, ρ1, setR_other, hZ.2.1]; exact Nat.zero_le _)
  have hEvXor : (Ex.add (.sub (.reg twJC) (.reg rG1)) (.sub (.reg rG1) (.reg twJC))).eval ρ2 = xorv := by
    simp (disch := decide) only [Ex.eval, ρ2, ρ1, setR_other, setR_same]; exact hXorEq
  rw [hEvXor] at hSXor
  let ρ3 := setR ρ2 rFL xorv
  have hClA := clear_spec (w := w) twJC ρ3 p
  have hClB := clear_spec (w := w) rG1 (setR ρ3 twJC 0) p
  have hEnd : setR (setR ρ3 twJC 0) rG1 0 = setR σ rFL xorv := by
    funext r
    by_cases h1' : r = rG1; · subst h1'; simp (disch := decide) only [setR_same, setR_other, hZ.2.2.1]
    by_cases hjc : r = twJC; · subst hjc; simp (disch := decide) only [setR_other _ _ h1', setR_same, setR_other, hZ.1]
    by_cases hf : r = rFL; · subst hf; simp [ρ3, setR_other _ _ h1', setR_other _ _ hjc, setR_same]
    simp [ρ3, ρ2, ρ1, setR_other _ _ h1', setR_other _ _ hjc, setR_other _ _ hf]
  have hAll := hExA.seq (hExB'.seq (hSXor.seq (hClA.seq hClB)))
  rw [hEnd] at hAll
  refine (hAll.mono ?_).out (by simp)
  have hcE : cb B 2000 2 ≤ cb B 2000 3 := cb_d (by decide)
  have hc0 : cb B ((Ex.add (.sub (.reg twJC) (.reg rG1)) (.sub (.reg rG1) (.reg twJC))).cc + 20)
      (max (Ex.add (.sub (.reg twJC) (.reg rG1)) (.sub (.reg rG1) (.reg twJC))).dd 1) ≤ cb B 300 3 :=
    Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
  have hcl : (6 * ρ3 twJC + 2) + (6 * (setR ρ3 twJC 0) rG1 + 2) ≤ cb B 100 3 := by
    simp (disch := decide) only [ρ3, ρ2, ρ1, setR_other, setR_same]
    have : sa ≤ 1 := by dsimp [sa]; split <;> omega
    have : sb ≤ 1 := by dsimp [sb]; split <;> omega
    exact Nat.le_trans (show (6 * sa + 2) + (6 * sb + 2) ≤ cb B 16 0 by simp [cb]; omega) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
  unfold cb at *; omega

private theorem twEmitGateH3Body_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (σ : Regs NR) (p : Nat) (hG : HasTWG c σ)
    (hZ : σ twDO = 0 ∧ σ rG1 = 0 ∧ σ rG2 = 0 ∧ σ rG3 = 0 ∧
      σ cwQ2 = 0 ∧ σ cwQ3 = 0 ∧ σ cwQ4 = 0)
    (hFLle : σ rFL ≤ 1)
    (ht : σ twT < Ltw c) (ha : σ twA < Dtw c) (hb : σ twB < Dtw c)
    (hJ : σ twJ < Dtw c) (hX1 : σ twX1 < Dtw c)
    (hB : 200 * (Wtw c + STEPtw c + Dtw c + 100) ≤ B) :
    let w := encodeQuantumCircuit c
    let scr := twGateScr c (σ twT) + (σ twA * Dtw c + σ twB) * GSCRtw c
    let tmp2 := scr + Btw c + Ctw c
    let c3 := tmp2 + Btw c + Ctw c
    Runs w twEmitGateH3Body σ p (setR σ rFL 0) p (cb B 75000 3)
      (E (Wtw c) (addSubG (Btw c) (decide (σ rFL ≠ 0))
        tmp2 (twMergeBase c (σ twT) + twCellOff c (σ twJ) (σ twX1))
        (twGateBase c (σ twT) + twCellOff c (σ twA) (σ twB)) c3)) := by
  let w := encodeQuantumCircuit c
  have h1 := tw_layout_bounds c
  have ⟨hStepLe, hScrLe, hGBLe, _⟩ := twEmitGateH_bounds c ht ha hb
  have hOff2 := twCellOff_add_le c hJ hX1
  have hOffAB := twCellOff_add_le c ha hb
  have hMB : twMergeBase c (σ twT) + TBYTEStw c ≤ Wtw c := by
    have : twMergeBase c (σ twT) + TBYTEStw c ≤ twStepBase c (σ twT) + STEPtw c := by
      unfold twMergeBase twMergeScr STEPtw; omega
    omega
  have hBle : Btw c ≤ STEPtw c := by have := h1.2.2.2.2.2.2.1; unfold STEPtw; omega
  have hCle : Ctw c ≤ STEPtw c := by
    have := h1.2.2.2.2.2.2.2.1; have := h1.2.2.2.2.2.2.2.2.2.2.1; unfold STEPtw; omega
  let scr := twGateScr c (σ twT) + (σ twA * Dtw c + σ twB) * GSCRtw c
  let tmp2 := scr + Btw c + Ctw c
  let v2 := twMergeBase c (σ twT) + twCellOff c (σ twJ) (σ twX1)
  let dst := twGateBase c (σ twT) + twCellOff c (σ twA) (σ twB)
  let c3 := tmp2 + Btw c + Ctw c
  have hS1 := setE_spec (w := w) B rG1 (by decide) (.add (.add eTwGateCellScr (.reg cwB)) (.reg cwC)) (by decide)
    σ p hG.clean ((twGateAddr_allLe c B σ hG ht ha hb hB).2.2) (by rw [hZ.2.1]; exact Nat.zero_le _)
  have hEv1 : (Ex.add (.add eTwGateCellScr (.reg cwB)) (.reg cwC)).eval σ = tmp2 := by
    simp only [Ex.eval, eTwGateCellScr, eTwGateScr, eTwMergeBase, eTwStepBase,
      hG.hSTRIDE, hG.hCELLS, hG.hISCR, hG.hTBYTES, hG.hD, hG.hGSCR, hG.hB, hG.hC]; rfl
  rw [hEv1] at hS1
  let σ2 := setR σ rG1 tmp2
  have hG2 : HasTWG c σ2 := hG.setR rG1 (by decide) tmp2
  have hS2 := setE_spec (w := w) B rG2 (by decide) (.add eTwMergeBase (eTwCellOff twJ twX1)) (by decide)
    σ2 p hG2.clean
    (twMergeAddr_allLe c B twJ twX1 σ2 hG2 (by simp (disch := decide) only [σ2, setR_other]; exact ht)
      (by simp (disch := decide) only [σ2, setR_other]; exact hJ)
      (by simp (disch := decide) only [σ2, setR_other]; exact hX1) hB)
    (by simp (disch := decide) only [σ2, setR_other, hZ.2.2.1]; exact Nat.zero_le _)
  have hEv2 : (Ex.add eTwMergeBase (eTwCellOff twJ twX1)).eval σ2 = v2 := by
    simp (disch := decide) only [Ex.eval, eTwMergeBase, eTwStepBase, eTwCellOff, σ2, setR_other,
      hG.hSTRIDE, hG.hCELLS, hG.hISCR, hG.hD, hG.hB]; rfl
  rw [hEv2] at hS2
  let σ3 := setR σ2 rG2 v2
  have hG3 : HasTWG c σ3 := hG2.setR rG2 (by decide) v2
  have hS3 := setE_spec (w := w) B rG3 (by decide) (.add eTwGateBase (eTwCellOff twA twB)) (by decide)
    σ3 p hG3.clean
    ((twGateAddr_allLe c B σ3 hG3 (by simp (disch := decide) only [σ3, σ2, setR_other]; exact ht)
      (by simp (disch := decide) only [σ3, σ2, setR_other]; exact ha)
      (by simp (disch := decide) only [σ3, σ2, setR_other]; exact hb) hB).1)
    (by simp (disch := decide) only [σ3, σ2, setR_other, hZ.2.2.2.1]; exact Nat.zero_le _)
  have hEv3 : (Ex.add eTwGateBase (eTwCellOff twA twB)).eval σ3 = dst := by
    simp (disch := decide) only [Ex.eval, eTwGateBase, eTwGateScr, eTwMergeBase, eTwStepBase, eTwCellOff,
      σ3, σ2, setR_other, hG.hSTRIDE, hG.hCELLS, hG.hISCR, hG.hTBYTES, hG.hGSCR, hG.hD, hG.hB]; rfl
  rw [hEv3] at hS3
  let σ4 := setR σ3 rG3 dst
  have hG4 : HasTWG c σ4 := hG3.setR rG3 (by decide) dst
  have hS4 := setE_spec (w := w) B twDO (by decide) (.add (.add (.reg rG1) (.reg cwB)) (.reg cwC)) (by decide)
    σ4 p hG4.clean (by
      simp only [Ex.AllLe, Ex.eval, hG4.hB, hG4.hC]
      simp (disch := decide) only [σ4, σ3, σ2, setR_other, setR_same]
      have : GSCRtw c = 2 * Btw c + 3 * Ctw c := rfl
      repeat (first | apply And.intro | omega))
    (by simp (disch := decide) only [σ4, σ3, σ2, setR_other, hZ.1]; exact Nat.zero_le _)
  have hEv4 : (Ex.add (.add (.reg rG1) (.reg cwB)) (.reg cwC)).eval σ4 = c3 := by
    simp only [Ex.eval, hG4.hB, hG4.hC]; simp (disch := decide) only [σ4, σ3, σ2, setR_other, setR_same]; rfl
  rw [hEv4] at hS4
  let σ5 := setR σ4 twDO c3
  have hG5 : HasTWG c σ5 := hG4.setR twDO (by decide) c3
  have hAdd := cwEmitAddSub_spec (w := w) B rFL rG1 rG2 rG3 twDO
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    σ5 p hG5.clean
    (by simp (disch := decide) only [σ5, σ4, σ3, σ2, setR_other, hZ.2.2.2.2.1])
    (by simp (disch := decide) only [σ5, σ4, σ3, σ2, setR_other, hZ.2.2.2.2.2.1])
    (by simp (disch := decide) only [σ5, σ4, σ3, σ2, setR_other, hZ.2.2.2.2.2.2])
    (by simp (disch := decide) only [σ5, σ4, σ3, σ2, setR_other]; omega)
    (by rw [hG5.hB]; omega)
    (by rw [hG5.hB, hG5.hW]; simp (disch := decide) only [σ5, σ4, σ3, σ2, setR_other, setR_same]
        have : GSCRtw c = 2 * Btw c + 3 * Ctw c := rfl; omega)
  have hC1 := clear_spec (w := w) rG1 σ5 p
  have hC2 := clear_spec (w := w) rG2 (setR σ5 rG1 0) p
  have hC3 := clear_spec (w := w) rG3 (setR (setR σ5 rG1 0) rG2 0) p
  have hC4 := clear_spec (w := w) twDO (setR (setR (setR σ5 rG1 0) rG2 0) rG3 0) p
  have hC5 := clear_spec (w := w) rFL (setR (setR (setR (setR σ5 rG1 0) rG2 0) rG3 0) twDO 0) p
  have hEnd : setR (setR (setR (setR (setR σ5 rG1 0) rG2 0) rG3 0) twDO 0) rFL 0 = setR σ rFL 0 := by
    funext r
    by_cases hf : r = rFL; · subst hf; simp [setR_same]
    by_cases hd : r = twDO; · subst hd; simp [setR_other _ _ hf, setR_same, hZ.1]
    by_cases h3 : r = rG3; · subst h3; simp [setR_other _ _ hf, setR_other _ _ hd, setR_same, hZ.2.2.2.1]
    by_cases h2 : r = rG2; · subst h2; simp [setR_other _ _ hf, setR_other _ _ hd, setR_other _ _ h3, setR_same, hZ.2.2.1]
    by_cases h1' : r = rG1; · subst h1'; simp [setR_other _ _ hf, setR_other _ _ hd, setR_other _ _ h3, setR_other _ _ h2, setR_same, hZ.2.1]
    simp [σ5, σ4, σ3, σ2, setR_other _ _ hf, setR_other _ _ hd, setR_other _ _ h3, setR_other _ _ h2, setR_other _ _ h1']
  have hAll := hS1.seq (hS2.seq (hS3.seq (hS4.seq (hAdd.seq (hC1.seq (hC2.seq (hC3.seq (hC4.seq hC5))))))))
  rw [hEnd] at hAll
  refine (hAll.mono ?_).out ?_
  · have hc1 : cb B ((Ex.add (.add eTwGateCellScr (.reg cwB)) (.reg cwC)).cc + 20)
        (max (Ex.add (.add eTwGateCellScr (.reg cwB)) (.reg cwC)).dd 1) ≤ cb B 600 3 :=
      Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
    have hc2 : cb B ((Ex.add eTwMergeBase (eTwCellOff twJ twX1)).cc + 20)
        (max (Ex.add eTwMergeBase (eTwCellOff twJ twX1)).dd 1) ≤ cb B 500 3 :=
      Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
    have hc3 : cb B ((Ex.add eTwGateBase (eTwCellOff twA twB)).cc + 20)
        (max (Ex.add eTwGateBase (eTwCellOff twA twB)).dd 1) ≤ cb B 600 3 :=
      Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
    have hc4 : cb B ((Ex.add (.add (.reg rG1) (.reg cwB)) (.reg cwC)).cc + 20)
        (max (Ex.add (.add (.reg rG1) (.reg cwB)) (.reg cwC)).dd 1) ≤ cb B 200 3 :=
      Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
    have hcl : (6 * σ5 rG1 + 2) + ((6 * (setR σ5 rG1 0) rG2 + 2) +
        ((6 * (setR (setR σ5 rG1 0) rG2 0) rG3 + 2) +
         ((6 * (setR (setR (setR σ5 rG1 0) rG2 0) rG3 0) twDO + 2) +
          (6 * (setR (setR (setR (setR σ5 rG1 0) rG2 0) rG3 0) twDO 0) rFL + 2)))) ≤ cb B 500 3 := by
      simp (disch := decide) only [σ5, σ4, σ3, σ2, setR_other, setR_same]
      have : GSCRtw c = 2 * Btw c + 3 * Ctw c := rfl
      exact Nat.le_trans (show (6 * tmp2 + 2) + ((6 * v2 + 2) + ((6 * dst + 2) + ((6 * c3 + 2) + (6 * σ rFL + 2)))) ≤ 30 * B + 10 by omega)
        (Nat.le_trans (cb_lin 30 10 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide))))
    unfold cb at *; omega
  · rw [hG5.hW, hG5.hB]
    simp (disch := decide) only [σ5, σ4, σ3, σ2, setR_other, setR_same, List.nil_append, List.append_nil]
    rfl

private theorem twEmitGateH3_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (σ : Regs NR) (p : Nat) (hG : HasTWG c σ)
    (hZ : σ twJC = 0 ∧ σ twDO = 0 ∧ σ rFL = 0 ∧ σ rG1 = 0 ∧ σ rG2 = 0 ∧ σ rG3 = 0 ∧
      σ cwQ2 = 0 ∧ σ cwQ3 = 0 ∧ σ cwQ4 = 0 ∧ σ cwQ5 = 0)
    (ht : σ twT < Ltw c) (ha : σ twA < Dtw c) (hb : σ twB < Dtw c)
    (hJ : σ twJ < Dtw c) (hX1 : σ twX1 < Dtw c) (hP0 : σ twP0 < Dtw c)
    (hB : 200 * (Wtw c + STEPtw c + Dtw c + 100) ≤ B) :
    let w := encodeQuantumCircuit c
    let scr := twGateScr c (σ twT) + (σ twA * Dtw c + σ twB) * GSCRtw c
    let tmp2 := scr + Btw c + Ctw c
    let c3 := tmp2 + Btw c + Ctw c
    Runs w twEmitGateH3 σ p σ p (cb B 85000 3)
      (E (Wtw c) (addSubG (Btw c) ((σ twA).testBit (σ twP0) != (σ twB).testBit (σ twP0))
        tmp2 (twMergeBase c (σ twT) + twCellOff c (σ twJ) (σ twX1))
        (twGateBase c (σ twT) + twCellOff c (σ twA) (σ twB)) c3)) := by
  let w := encodeQuantumCircuit c
  have hXor := twEmitGateHXor_spec c B σ p hG
    ⟨hZ.1, hZ.2.2.1, hZ.2.2.2.1, hZ.2.2.2.2.2.2.1, hZ.2.2.2.2.2.2.2.1, hZ.2.2.2.2.2.2.2.2.1, hZ.2.2.2.2.2.2.2.2.2⟩
    ha hb hP0 hB
  let xv := if (σ twA).testBit (σ twP0) != (σ twB).testBit (σ twP0) then 1 else 0
  let σ1 := setR σ rFL xv
  have hG1 : HasTWG c σ1 := hG.setR rFL (by decide) xv
  have hBody := twEmitGateH3Body_spec c B σ1 p hG1
    ⟨by simp (disch := decide) only [σ1, setR_other, hZ.2.1],
     by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.1],
     by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.1],
     by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.1],
     by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.1],
     by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.1],
     by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.2.1]⟩
    (by simp [σ1, setR_same, xv]; split <;> omega)
    (by simp (disch := decide) only [σ1, setR_other]; exact ht)
    (by simp (disch := decide) only [σ1, setR_other]; exact ha)
    (by simp (disch := decide) only [σ1, setR_other]; exact hb)
    (by simp (disch := decide) only [σ1, setR_other]; exact hJ)
    (by simp (disch := decide) only [σ1, setR_other]; exact hX1) hB
  have hEnd : setR σ1 rFL 0 = σ := by
    rw [show σ1 = setR σ rFL xv from rfl, setR_setR, setR_of_eq _ rFL 0 hZ.2.2.1]
  have hAll := hXor.seq hBody
  rw [hEnd] at hAll
  refine (hAll.mono (by unfold cb; omega)).out ?_
  simp (disch := decide) only [σ1, setR_other, setR_same, List.nil_append]
  rw [show decide (xv ≠ 0) = ((σ twA).testBit (σ twP0) != (σ twB).testBit (σ twP0)) from decide_ite_one_zero _]

private def twEmitGateH : Stmt NR :=
  .seq (cwSetBitVal false twA twP0 twJ)
    (.seq (cwSetBitVal false twB twP0 twJC)
      (.seq (cwSetBitVal true twB twP0 twX1)
        (.seq twEmitGateH1
          (.seq (clear twJ)
            (.seq (cwSetBitVal true twA twP0 twJ)
              (.seq twEmitGateH2
                (.seq (clear twJC)
                  (.seq twEmitGateH3
                    (.seq (clear twJ) (clear twX1))))))))))

private theorem twEmitGateH_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (σ : Regs NR) (p : Nat) (hG : HasTWG c σ)
    (hZ : σ twDO = 0 ∧ σ twJ = 0 ∧ σ twJC = 0 ∧ σ twX1 = 0 ∧ σ rFL = 0 ∧
      σ rG1 = 0 ∧ σ rG2 = 0 ∧ σ rG3 = 0 ∧
      σ cwQ1 = 0 ∧ σ cwQ2 = 0 ∧ σ cwQ3 = 0 ∧ σ cwQ4 = 0 ∧ σ cwQ5 = 0)
    (ht : σ twT < Ltw c) (ha : σ twA < 2 ^ (workBagAt c (σ twT)).length)
    (hb : σ twB < 2 ^ (workBagAt c (σ twT)).length)
    (hit : σ twP0 < (workBagAt c (σ twT)).length)
    (hB : 200 * (Wtw c + STEPtw c + Dtw c + 100) ≤ B) :
    let w := encodeQuantumCircuit c
    let a := σ twA; let b := σ twB; let it := σ twP0
    let a0 := setBitVal a it false; let a1 := setBitVal a it true
    let b0 := setBitVal b it false; let b1 := setBitVal b it true
    let sa := a.testBit it; let sb := b.testBit it
    let scr := twGateScr c (σ twT) + (a * Dtw c + b) * GSCRtw c
    let tmp1 := scr; let c1 := tmp1 + Btw c
    let tmp2 := c1 + Ctw c; let c2 := tmp2 + Btw c; let c3 := c2 + Ctw c
    Runs w twEmitGateH σ p σ p (cb B 260000 3)
      (E (Wtw c) (
        addSubG (Btw c) sb (twMergeBase c (σ twT) + twCellOff c a0 b0) (twMergeBase c (σ twT) + twCellOff c a0 b1) tmp1 c1 ++
        addSubG (Btw c) sa tmp1 (twMergeBase c (σ twT) + twCellOff c a1 b0) tmp2 c2 ++
        addSubG (Btw c) (sa != sb) tmp2 (twMergeBase c (σ twT) + twCellOff c a1 b1)
          (twGateBase c (σ twT) + twCellOff c a b) c3)) := by
  let w := encodeQuantumCircuit c
  have hdWle : 2 ^ (workBagAt c (σ twT)).length ≤ Dtw c := Nat.pow_le_pow_right (by decide) (workBagAt_le_treewidth c ht)
  have hKle : (workBagAt c (σ twT)).length ≤ Dtw c := Nat.le_trans (workBagAt_le_treewidth c ht) (Nat.le_of_lt Nat.lt_two_pow_self)
  have hPowIt : 2 ^ σ twP0 ≤ Dtw c := Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt hit)) hdWle
  let a0 := setBitVal (σ twA) (σ twP0) false; let a1 := setBitVal (σ twA) (σ twP0) true
  let b0 := setBitVal (σ twB) (σ twP0) false; let b1 := setBitVal (σ twB) (σ twP0) true
  have ha0 : a0 < Dtw c := Nat.lt_of_lt_of_le (setBitVal_lt_two_pow false ha hit) hdWle
  have ha1 : a1 < Dtw c := Nat.lt_of_lt_of_le (setBitVal_lt_two_pow true ha hit) hdWle
  have hb0 : b0 < Dtw c := Nat.lt_of_lt_of_le (setBitVal_lt_two_pow false hb hit) hdWle
  have hb1 : b1 < Dtw c := Nat.lt_of_lt_of_le (setBitVal_lt_two_pow true hb hit) hdWle
  have hS1 := cwSetBitVal_spec (w := w) B false twA twP0 twJ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) σ p hG.clean
    ⟨hZ.2.2.2.2.2.2.2.2.1, hZ.2.2.2.2.2.2.2.2.2.1, hZ.2.2.2.2.2.2.2.2.2.2.1,
     hZ.2.2.2.2.2.2.2.2.2.2.2.1, hZ.2.2.2.2.2.2.2.2.2.2.2.2⟩
    hZ.2.1 (by omega) (by omega) (by omega)
  let σ1 := setR σ twJ a0
  have hG1 : HasTWG c σ1 := hG.setR twJ (by decide) a0
  have hS2 := cwSetBitVal_spec (w := w) B false twB twP0 twJC (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) σ1 p hG1.clean
    ⟨by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.2.1],
     by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.1],
     by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.1],
     by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.1],
     by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2]⟩
    (by simp (disch := decide) only [σ1, setR_other, hZ.2.2.1])
    (by simp (disch := decide) only [σ1, setR_other]; omega)
    (by simp (disch := decide) only [σ1, setR_other]; omega)
    (by simp (disch := decide) only [σ1, setR_other]; omega)
  let σ2 := setR σ1 twJC b0
  have hS2' : Runs w (cwSetBitVal false twB twP0 twJC) σ1 p σ2 p (cb B 4500 3) [] := by
    simpa (disch := decide) only [σ2, σ1, setR_other] using hS2
  have hG2 : HasTWG c σ2 := hG1.setR twJC (by decide) b0
  have hS3 := cwSetBitVal_spec (w := w) B true twB twP0 twX1 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) σ2 p hG2.clean
    ⟨by simp (disch := decide) only [σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.1],
     by simp (disch := decide) only [σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.1],
     by simp (disch := decide) only [σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.1],
     by simp (disch := decide) only [σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.1],
     by simp (disch := decide) only [σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2]⟩
    (by simp (disch := decide) only [σ2, σ1, setR_other, hZ.2.2.2.1])
    (by simp (disch := decide) only [σ2, σ1, setR_other]; omega)
    (by simp (disch := decide) only [σ2, σ1, setR_other]; omega)
    (by simp (disch := decide) only [σ2, σ1, setR_other]; omega)
  let σ3 := setR σ2 twX1 b1
  have hS3' : Runs w (cwSetBitVal true twB twP0 twX1) σ2 p σ3 p (cb B 4500 3) [] := by
    simpa (disch := decide) only [σ3, σ2, σ1, setR_other] using hS3
  have hG3 : HasTWG c σ3 := hG2.setR twX1 (by decide) b1
  have hH1 := twEmitGateH1_spec c B σ3 p hG3
    ⟨by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hZ.1],
     by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hZ.2.2.2.2.1],
     by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.1],
     by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.1],
     by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.1],
     by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.1],
     by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.1],
     by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.1],
     by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2]⟩
    (by simp (disch := decide) only [σ3, σ2, σ1, setR_other]; exact ht)
    (by simp (disch := decide) only [σ3, σ2, σ1, setR_other]; omega)
    (by simp (disch := decide) only [σ3, σ2, σ1, setR_other]; omega)
    (by simp (disch := decide) only [σ3, σ2, σ1, setR_other, setR_same]; exact ha0)
    (by simp (disch := decide) only [σ3, σ2, setR_other, setR_same]; exact hb0)
    (by simp (disch := decide) only [σ3, setR_same]; exact hb1)
    (by simp (disch := decide) only [σ3, σ2, σ1, setR_other]; omega) hB
  have hCJ1 := clear_spec (w := w) twJ σ3 p
  let σ4 := setR σ3 twJ 0
  have hG4 : HasTWG c σ4 := hG3.setR twJ (by decide) 0
  have hS4 := cwSetBitVal_spec (w := w) B true twA twP0 twJ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) σ4 p hG4.clean
    ⟨by simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.1],
     by simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.1],
     by simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.1],
     by simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.1],
     by simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2]⟩
    (by simp (disch := decide) only [σ4, setR_same])
    (by simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other]; omega)
    (by simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other]; omega)
    (by simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other]; omega)
  let σ5 := setR σ4 twJ a1
  have hS4' : Runs w (cwSetBitVal true twA twP0 twJ) σ4 p σ5 p (cb B 4500 3) [] := by
    simpa (disch := decide) only [σ5, σ4, σ3, σ2, σ1, setR_other] using hS4
  have hG5 : HasTWG c σ5 := hG4.setR twJ (by decide) a1
  have hH2 := twEmitGateH2_spec c B σ5 p hG5
    ⟨by simp (disch := decide) only [σ5, σ4, σ3, σ2, σ1, setR_other, hZ.1],
     by simp (disch := decide) only [σ5, σ4, σ3, σ2, σ1, setR_other, hZ.2.2.2.2.1],
     by simp (disch := decide) only [σ5, σ4, σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.1],
     by simp (disch := decide) only [σ5, σ4, σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.1],
     by simp (disch := decide) only [σ5, σ4, σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.1],
     by simp (disch := decide) only [σ5, σ4, σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.1],
     by simp (disch := decide) only [σ5, σ4, σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.1],
     by simp (disch := decide) only [σ5, σ4, σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.1],
     by simp (disch := decide) only [σ5, σ4, σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2]⟩
    (by simp (disch := decide) only [σ5, σ4, σ3, σ2, σ1, setR_other]; exact ht)
    (by simp (disch := decide) only [σ5, σ4, σ3, σ2, σ1, setR_other]; omega)
    (by simp (disch := decide) only [σ5, σ4, σ3, σ2, σ1, setR_other]; omega)
    (by simp (disch := decide) only [σ5, setR_same]; exact ha1)
    (by simp (disch := decide) only [σ5, σ4, σ3, σ2, setR_other, setR_same]; exact hb0)
    (by simp (disch := decide) only [σ5, σ4, σ3, σ2, σ1, setR_other]; omega) hB
  have hCJC := clear_spec (w := w) twJC σ5 p
  let σ6 := setR σ5 twJC 0
  have hG6 : HasTWG c σ6 := hG5.setR twJC (by decide) 0
  have hH3 := twEmitGateH3_spec c B σ6 p hG6
    ⟨by simp (disch := decide) only [σ6, setR_same],
     by simp (disch := decide) only [σ6, σ5, σ4, σ3, σ2, σ1, setR_other, hZ.1],
     by simp (disch := decide) only [σ6, σ5, σ4, σ3, σ2, σ1, setR_other, hZ.2.2.2.2.1],
     by simp (disch := decide) only [σ6, σ5, σ4, σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.1],
     by simp (disch := decide) only [σ6, σ5, σ4, σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.1],
     by simp (disch := decide) only [σ6, σ5, σ4, σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.1],
     by simp (disch := decide) only [σ6, σ5, σ4, σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.1],
     by simp (disch := decide) only [σ6, σ5, σ4, σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.1],
     by simp (disch := decide) only [σ6, σ5, σ4, σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.1],
     by simp (disch := decide) only [σ6, σ5, σ4, σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2]⟩
    (by simp (disch := decide) only [σ6, σ5, σ4, σ3, σ2, σ1, setR_other]; exact ht)
    (by simp (disch := decide) only [σ6, σ5, σ4, σ3, σ2, σ1, setR_other]; omega)
    (by simp (disch := decide) only [σ6, σ5, σ4, σ3, σ2, σ1, setR_other]; omega)
    (by simp (disch := decide) only [σ6, σ5, setR_other, setR_same]; exact ha1)
    (by simp (disch := decide) only [σ6, σ5, σ4, σ3, setR_other, setR_same]; exact hb1)
    (by simp (disch := decide) only [σ6, σ5, σ4, σ3, σ2, σ1, setR_other]; omega) hB
  have hCJ2 := clear_spec (w := w) twJ σ6 p
  have hCX1 := clear_spec (w := w) twX1 (setR σ6 twJ 0) p
  have hEnd : setR (setR σ6 twJ 0) twX1 0 = σ := by
    funext r
    by_cases hx : r = twX1; · subst hx; simp [setR_same, hZ.2.2.2.1]
    by_cases hj : r = twJ; · subst hj; simp [setR_other _ _ hx, setR_same, hZ.2.1]
    by_cases hjc : r = twJC; · subst hjc; simp [σ6, setR_other _ _ hx, setR_other _ _ hj, setR_same, hZ.2.2.1]
    simp [σ6, σ5, σ4, σ3, σ2, σ1, setR_other _ _ hx, setR_other _ _ hj, setR_other _ _ hjc]
  have hAll := hS1.seq (hS2'.seq (hS3'.seq (hH1.seq (hCJ1.seq (hS4'.seq (hH2.seq (hCJC.seq (hH3.seq (hCJ2.seq hCX1)))))))))
  rw [hEnd] at hAll
  refine (hAll.mono ?_).out ?_
  · have hcl : (6 * σ3 twJ + 2) + (6 * σ5 twJC + 2) + ((6 * σ6 twJ + 2) + (6 * (setR σ6 twJ 0) twX1 + 2)) ≤ cb B 500 3 := by
      simp (disch := decide) only [σ6, σ5, σ4, σ3, σ2, σ1, setR_other, setR_same]
      exact Nat.le_trans (show (6 * a0 + 2) + (6 * b0 + 2) + ((6 * a1 + 2) + (6 * b1 + 2)) ≤ 24 * B + 8 by omega)
        (Nat.le_trans (cb_lin 24 8 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide))))
    unfold cb at *; omega
  · simp (disch := decide) only [σ6, σ5, σ4, σ3, σ2, σ1, setR_other, setR_same, List.nil_append, List.append_nil,
      E_append, List.append_assoc]
    rfl

def twEmitGateCell : Stmt NR :=
  ifE (.reg twNP)
    twEmitGateX
    (ifE (.sub (.reg twNP) (.const 1))
      twEmitGateCNOT
      (ifE (.sub (.reg twNP) (.const 2))
        twEmitGateToffoli
        twEmitGateH))

private theorem twEmitGateCell_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (σ : Regs NR) (p : Nat) (hG : HasTWG c σ)
    (hZ : σ twDO = 0 ∧ σ twJ = 0 ∧ σ twJC = 0 ∧ σ twX1 = 0 ∧ σ rFL = 0 ∧
      σ rG1 = 0 ∧ σ rG2 = 0 ∧ σ rG3 = 0 ∧
      σ cwQ1 = 0 ∧ σ cwQ2 = 0 ∧ σ cwQ3 = 0 ∧ σ cwQ4 = 0 ∧ σ cwQ5 = 0)
    (ht : σ twT < Ltw c) (ha : σ twA < 2 ^ (workBagAt c (σ twT)).length)
    (hb : σ twB < 2 ^ (workBagAt c (σ twT)).length)
    (hGate : let g := c.gates[σ twT]
             let W := workBagAt c (σ twT)
             match g with
             | .x tgt => σ twNP = 0 ∧ σ twP0 = idxOf W tgt
             | .cnot ctrl tgt _ => σ twNP = 1 ∧ σ twP0 = idxOf W ctrl ∧ σ twP1 = idxOf W tgt
             | .toffoli c1 c2 tgt _ _ => σ twNP = 2 ∧ σ twP0 = idxOf W c1 ∧ σ twP1 = idxOf W c2 ∧ σ twP2 = idxOf W tgt
             | .h tgt => σ twNP = 3 ∧ σ twP0 = idxOf W tgt)
    (hB : 200 * (Wtw c + STEPtw c + Dtw c + 100) ≤ B) :
    Runs (encodeQuantumCircuit c) twEmitGateCell σ p σ p (cb B 280000 3)
      (E (Wtw c) (twGateCellNG c (σ twT) (σ twA) (σ twB))) := by
  let w := encodeQuantumCircuit c
  have hget : c.gates[σ twT]? = some c.gates[σ twT] := List.getElem?_eq_getElem ht
  have hNPle : σ twNP ≤ 3 := by
    dsimp only at hGate; cases hg : c.gates[σ twT] <;> simp [hg] at hGate <;> omega
  have hTouchMem : ∀ u, gateTouches u c.gates[σ twT] = true → u ∈ workBagAt c (σ twT) := by
    intro u hu
    simp [workBagAt, hget, stepWorkBag, stepWorkPred, hu]
  have hIfCost : ∀ K, cb B (Ex.reg twNP).cc (Ex.reg twNP).dd + (6 * B + 6 + 1) + (K + 10) ≤ K + cb B 5000 3 := by
    intro K
    have h1 : cb B (Ex.reg twNP).cc (Ex.reg twNP).dd ≤ cb B 100 3 := Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
    have h2 : 6 * B + 17 ≤ cb B 100 3 := Nat.le_trans (cb_lin 6 17 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
    unfold cb at *; omega
  have hSubCost1 : ∀ K, cb B (Ex.sub (.reg twNP) (.const 1)).cc (Ex.sub (.reg twNP) (.const 1)).dd +
      (6 * B + 6 + 1) + (K + 10) ≤ K + cb B 5000 3 := by
    intro K
    have h1 : cb B (Ex.sub (.reg twNP) (.const 1)).cc (Ex.sub (.reg twNP) (.const 1)).dd ≤ cb B 200 3 :=
      Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
    have h2 : 6 * B + 17 ≤ cb B 100 3 := Nat.le_trans (cb_lin 6 17 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
    unfold cb at *; omega
  have hSubCost2 : ∀ K, cb B (Ex.sub (.reg twNP) (.const 2)).cc (Ex.sub (.reg twNP) (.const 2)).dd +
      (6 * B + 6 + 1) + (K + 10) ≤ K + cb B 5000 3 := by
    intro K
    have h1 : cb B (Ex.sub (.reg twNP) (.const 2)).cc (Ex.sub (.reg twNP) (.const 2)).dd ≤ cb B 200 3 :=
      Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
    have h2 : 6 * B + 17 ≤ cb B 100 3 := Nat.le_trans (cb_lin 6 17 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
    unfold cb at *; omega
  unfold twEmitGateCell
  refine (ifE_spec (w := w) B (.reg twNP) twEmitGateX _ σ σ p p (cb B 275000 3)
    (E (Wtw c) (twGateCellNG c (σ twT) (σ twA) (σ twB)))
    (hG.clean rCF (by decide)) hG.clean.tz (by decide) (by decide)
    (by simp [Ex.AllLe]; omega)
    (fun hz0 => by
      simp only [Ex.eval] at hz0
      cases hg : c.gates[σ twT] with
      | x tgt =>
        simp only [hg] at hGate
        have hmem : tgt ∈ workBagAt c (σ twT) := hTouchMem tgt (by simp [hg, CutwidthCore.gateTouches])
        have hit : σ twP0 < (workBagAt c (σ twT)).length := by rw [hGate.2]; exact idxOf_lt_length hmem
        have hX := twEmitGateX_spec c B σ p hG
          ⟨hZ.2.1, hZ.2.2.1, hZ.2.2.2.2.2.1, hZ.2.2.2.2.2.2.1,
           hZ.2.2.2.2.2.2.2.2.1, hZ.2.2.2.2.2.2.2.2.2.1, hZ.2.2.2.2.2.2.2.2.2.2.1,
           hZ.2.2.2.2.2.2.2.2.2.2.2.1, hZ.2.2.2.2.2.2.2.2.2.2.2.2⟩ ht ha hb hit hB
        refine (hX.mono (cb_c (by decide))).out ?_
        simp [twGateCellNG, hget, hg, hGate.2]
      | cnot _ _ _ => simp only [hg] at hGate; omega
      | toffoli _ _ _ _ _ => simp only [hg] at hGate; omega
      | h _ => simp only [hg] at hGate; omega)
    (fun hnz0 => by
      simp only [Ex.eval] at hnz0
      refine (ifE_spec (w := w) B (.sub (.reg twNP) (.const 1)) twEmitGateCNOT _ σ σ p p (cb B 270000 3)
        (E (Wtw c) (twGateCellNG c (σ twT) (σ twA) (σ twB)))
        (hG.clean rCF (by decide)) hG.clean.tz (by decide) (by decide)
        (by simp [Ex.AllLe]; omega)
        (fun hz1 => by
          simp only [Ex.eval] at hz1
          cases hg : c.gates[σ twT] with
          | x _ => simp only [hg] at hGate; omega
          | cnot ctrl tgt _ =>
            simp only [hg] at hGate
            have hic : σ twP0 < (workBagAt c (σ twT)).length := by
              rw [hGate.2.1]; exact idxOf_lt_length (hTouchMem ctrl (by simp [hg, CutwidthCore.gateTouches]))
            have hit : σ twP1 < (workBagAt c (σ twT)).length := by
              rw [hGate.2.2]; exact idxOf_lt_length (hTouchMem tgt (by simp [hg, CutwidthCore.gateTouches]))
            have hC := twEmitGateCNOT_spec c B σ p hG
              ⟨hZ.2.1, hZ.2.2.1, hZ.2.2.2.1, hZ.2.2.2.2.2.1, hZ.2.2.2.2.2.2.1,
               hZ.2.2.2.2.2.2.2.2.1, hZ.2.2.2.2.2.2.2.2.2.1, hZ.2.2.2.2.2.2.2.2.2.2.1,
               hZ.2.2.2.2.2.2.2.2.2.2.2.1, hZ.2.2.2.2.2.2.2.2.2.2.2.2⟩ ht ha hb hic hit hB
            refine (hC.mono (cb_c (by decide))).out ?_
            simp [twGateCellNG, hget, hg, hGate.2.1, hGate.2.2]
          | toffoli _ _ _ _ _ => simp only [hg] at hGate; omega
          | h _ => simp only [hg] at hGate; omega)
        (fun hnz1 => by
          simp only [Ex.eval] at hnz1
          refine (ifE_spec (w := w) B (.sub (.reg twNP) (.const 2)) twEmitGateToffoli twEmitGateH σ σ p p (cb B 265000 3)
            (E (Wtw c) (twGateCellNG c (σ twT) (σ twA) (σ twB)))
            (hG.clean rCF (by decide)) hG.clean.tz (by decide) (by decide)
            (by simp [Ex.AllLe]; omega)
            (fun hz2 => by
              simp only [Ex.eval] at hz2
              cases hg : c.gates[σ twT] with
              | x _ => simp only [hg] at hGate; omega
              | cnot _ _ _ => simp only [hg] at hGate; omega
              | toffoli c1 c2 tgt _ _ =>
                simp only [hg] at hGate
                have hic1 : σ twP0 < (workBagAt c (σ twT)).length := by
                  rw [hGate.2.1]; exact idxOf_lt_length (hTouchMem c1 (by simp [hg, CutwidthCore.gateTouches]))
                have hic2 : σ twP1 < (workBagAt c (σ twT)).length := by
                  rw [hGate.2.2.1]; exact idxOf_lt_length (hTouchMem c2 (by simp [hg, CutwidthCore.gateTouches]))
                have hit : σ twP2 < (workBagAt c (σ twT)).length := by
                  rw [hGate.2.2.2]; exact idxOf_lt_length (hTouchMem tgt (by simp [hg, CutwidthCore.gateTouches]))
                have hT := twEmitGateToffoli_spec c B σ p hG
                  ⟨hZ.2.1, hZ.2.2.1, hZ.2.2.2.1, hZ.2.2.2.2.1, hZ.2.2.2.2.2.1, hZ.2.2.2.2.2.2.1,
                   hZ.2.2.2.2.2.2.2.2.1, hZ.2.2.2.2.2.2.2.2.2.1, hZ.2.2.2.2.2.2.2.2.2.2.1,
                   hZ.2.2.2.2.2.2.2.2.2.2.2.1, hZ.2.2.2.2.2.2.2.2.2.2.2.2⟩ ht ha hb hic1 hic2 hit hB
                refine (hT.mono (cb_c (by decide))).out ?_
                simp [twGateCellNG, hget, hg, hGate.2.1, hGate.2.2.1, hGate.2.2.2]
              | h _ => simp only [hg] at hGate; omega)
            (fun hnz2 => by
              simp only [Ex.eval] at hnz2
              cases hg : c.gates[σ twT] with
              | x _ => simp only [hg] at hGate; omega
              | cnot _ _ _ => simp only [hg] at hGate; omega
              | toffoli _ _ _ _ _ => simp only [hg] at hGate; omega
              | h tgt =>
                simp only [hg] at hGate
                have hit : σ twP0 < (workBagAt c (σ twT)).length := by
                  rw [hGate.2]; exact idxOf_lt_length (hTouchMem tgt (by simp [hg, CutwidthCore.gateTouches]))
                have hH := twEmitGateH_spec c B σ p hG hZ ht ha hb hit hB
                refine (hH.mono (cb_c (by decide))).out ?_
                simp [twGateCellNG, hget, hg, hGate.2])).mono (by have := hSubCost2 (cb B 265000 3); unfold cb at *; omega))).mono
        (by have := hSubCost1 (cb B 270000 3); unfold cb at *; omega))).mono
    (by have := hIfCost (cb B 275000 3); unfold cb at *; omega)

private def twMapToWorkIdx (rP : Rg) : ArrStmt NR :=
  .seq (twCountWork rP twX1)
    (.base (.seq (clear rP) (.seq (setE rP (.reg twX1)) (clear twX1))))

def twEmitGateStage : ArrStmt NR :=
  .seq (.base twReadGate)
    (.seq (twMapToWorkIdx twP0)
      (.seq (twMapToWorkIdx twP1)
        (.seq (twMapToWorkIdx twP2)
          (.seq (.base (loopE twA twAC (.reg twDW) (loopE twB twBC (.reg twDW) twEmitGateCell)))
            (.base (.seq (clear twNP) (.seq (clear twP0) (.seq (clear twP1) (clear twP2)))))))))

private theorem twEmitGateStage_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (σ : Regs NR) (p : Nat) (A : Arrs)
    (hG : HasTWG c σ) (hOwn : OwnerArr c (Ltw c) A)
    (hZ : σ twNP = 0 ∧ σ twP0 = 0 ∧ σ twP1 = 0 ∧ σ twP2 = 0 ∧
      σ twDO = 0 ∧ σ twA = 0 ∧ σ twAC = 0 ∧ σ twB = 0 ∧ σ twBC = 0 ∧
      σ twJ = 0 ∧ σ twJC = 0 ∧ σ twX1 = 0 ∧ σ rFL = 0 ∧
      σ rG1 = 0 ∧ σ rG2 = 0 ∧ σ rG3 = 0 ∧
      σ cwQ1 = 0 ∧ σ cwQ2 = 0 ∧ σ cwQ3 = 0 ∧ σ cwQ4 = 0 ∧ σ cwQ5 = 0)
    (hDW : σ twDW = 2 ^ (workBagAt c (σ twT)).length)
    (hp : p ≤ B) (ht : σ twT < Ltw c)
    (hB : 200 * (Wtw c + STEPtw c + Dtw c + n + c.ancillas +
      (Ltw c + 1) * Mtw c * (Ltw c + 1) + (encodeQuantumCircuit c).length + 100) ≤ B) :
    let w := encodeQuantumCircuit c
    ArrRuns w twEmitGateStage σ p A σ w.length A (cb B 330000 5)
      (E (Wtw c) (twGateStageNG c (σ twT))) := by
  let w := encodeQuantumCircuit c
  let t := σ twT
  let dW := 2 ^ (workBagAt c t).length
  have hdWle : dW ≤ Dtw c := Nat.pow_le_pow_right (by decide) (workBagAt_le_treewidth c ht)
  have hMpos : 1 ≤ Mtw c := (tw_layout_bounds c).1
  have hLleProd : Ltw c ≤ (Ltw c + 1) * Mtw c * (Ltw c + 1) := by
    have h1 : Ltw c + 1 ≤ (Ltw c + 1) * Mtw c := Nat.le_mul_of_pos_right _ (by omega)
    have h2 : (Ltw c + 1) * Mtw c ≤ (Ltw c + 1) * Mtw c * (Ltw c + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hRead := ArrRuns.of_base A (twReadGate_spec c B σ p hG.clean
    ⟨hZ.2.2.2.2.2.2.2.2.2.2.2.2.1, hZ.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hZ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hZ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
     hZ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hZ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
    ⟨hZ.1, hZ.2.1, hZ.2.2.1, hZ.2.2.2.1⟩ hp ht (by have : c.gates.length = Ltw c := rfl; omega))
  let e := gateEnc c.gates[t]
  let cntOf (lim : Nat) : Nat :=
    ((List.finRange (n + c.ancillas)).filter (fun u => u.val < lim ∧ u ∈ workBagAt c t)).length
  have hMap : ∀ (rP : Rg), rP ∈ ([twP0, twP1, twP2] : List Rg) →
      ∀ (ρ : Regs NR), HasTWG c ρ → ρ twT = t → ρ rP ≤ Mtw c →
      ρ twJ = 0 → ρ twJC = 0 → ρ twX1 = 0 → ρ cwQ1 = 0 →
      ArrRuns w (twMapToWorkIdx rP) ρ w.length A (setR ρ rP (cntOf (ρ rP))) w.length A (cb B 3000 3) [] := by
    intro rP hrP ρ hGρ hρT hPle hJ0 hJC0 hX0 hQ10
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrP
    have hPns : rP ∉ scratch := by rcases hrP with rfl | rfl | rfl <;> decide
    have hPne : rP ≠ twJ ∧ rP ≠ twJC ∧ rP ≠ cwQ1 ∧ rP ≠ twX1 := by rcases hrP with rfl | rfl | rfl <;> decide
    have hCW := twCountWork_spec c B rP twX1 hPns (by decide)
      hPne ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
      ρ w.length A hGρ.clean hGρ.hM hGρ.hL ⟨hJ0, hJC0, hQ10, hX0⟩
      (by rw [hρT]; exact ht) hPle (fun u => by rw [hρT]; exact hOwn.2.1 t ht u) (by omega)
    let ρ1 := setR ρ twX1 (cntOf (ρ rP))
    have hCW' : ArrRuns w (twCountWork rP twX1) ρ w.length A ρ1 w.length A (cb B 2000 3) [] := by
      simpa [ρ1, cntOf, hρT] using hCW
    have hGρ1 : HasTWG c ρ1 := hGρ.setR twX1 (by decide) _
    have hCntLe : cntOf (ρ rP) ≤ Mtw c := by
      calc cntOf (ρ rP) ≤ (List.finRange (n + c.ancillas)).length := List.length_filter_le _ _
        _ = Mtw c := by simp [Mtw]
    have hClP := clear_spec (w := w) rP ρ1 w.length
    have hSetP := setE_spec (w := w) B rP hPns (.reg twX1) (by decide) (setR ρ1 rP 0) w.length
      (hGρ1.clean.setR rP hPns 0)
      (by simp only [Ex.AllLe, ρ1, setR_other _ _ (Ne.symm hPne.2.2.2), setR_same]; unfold Mtw at hCntLe; omega)
      (by simp [setR_same])
    have hSetP' : Runs w (setE rP (.reg twX1)) (setR ρ1 rP 0) w.length
        (setR (setR ρ1 rP 0) rP (cntOf (ρ rP))) w.length (cb B ((Ex.reg twX1).cc + 20) (max (Ex.reg twX1).dd 1)) [] := by
      simpa only [Ex.eval, ρ1, setR_other _ _ (Ne.symm hPne.2.2.2), setR_same] using hSetP
    have hClX := clear_spec (w := w) twX1 (setR (setR ρ1 rP 0) rP (cntOf (ρ rP))) w.length
    have hEnd : setR (setR (setR ρ1 rP 0) rP (cntOf (ρ rP))) twX1 0 = setR ρ rP (cntOf (ρ rP)) := by
      funext r
      by_cases hx : r = twX1; · subst hx; simp [setR_same, setR_other _ _ (Ne.symm hPne.2.2.2), hX0]
      by_cases hp' : r = rP; · subst hp'; simp [setR_other _ _ hx, setR_same]
      simp [ρ1, setR_other _ _ hx, setR_other _ _ hp']
    have hTail := hClP.seq (hSetP'.seq hClX)
    rw [hEnd] at hTail
    have hAll := hCW'.seq (ArrRuns.of_base A hTail)
    refine ArrRuns.out (hAll.mono ?_) (by simp)
    have hc1 : cb B ((Ex.reg twX1).cc + 20) (max (Ex.reg twX1).dd 1) ≤ cb B 100 3 :=
      Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
    have hcl : (6 * ρ1 rP + 2) + (6 * (setR (setR ρ1 rP 0) rP (cntOf (ρ rP))) twX1 + 2) ≤ cb B 500 3 := by
      simp only [ρ1, setR_other _ _ hPne.2.2.2, setR_other _ _ (Ne.symm hPne.2.2.2), setR_same]
      have : Mtw c ≤ B := by unfold Mtw; omega
      exact Nat.le_trans (show (6 * ρ rP + 2) + (6 * cntOf (ρ rP) + 2) ≤ 12 * B + 4 by omega)
        (Nat.le_trans (cb_lin 12 4 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide))))
    unfold cb at *; omega
  have heLe : e.2.1 ≤ Mtw c ∧ e.2.2.1 ≤ Mtw c ∧ e.2.2.2 ≤ Mtw c := by
    dsimp only [e]; cases c.gates[t] <;> simp [gateEnc, Mtw] <;> omega
  let σ1 := setR (setR (setR (setR σ twNP e.1) twP0 e.2.1) twP1 e.2.2.1) twP2 e.2.2.2
  have hG1 : HasTWG c σ1 := (((hG.setR twNP (by decide) _).setR twP0 (by decide) _).setR twP1 (by decide) _).setR twP2 (by decide) _
  have hM0 := hMap twP0 (by simp) σ1 hG1 (by simp (disch := decide) only [σ1, setR_other]; rfl)
    (by simp (disch := decide) only [σ1, setR_other, setR_same]; exact heLe.1)
    (by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.1])
    (by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.1])
    (by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.1])
    (by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1])
  let σ2 := setR σ1 twP0 (cntOf e.2.1)
  have hM0' : ArrRuns w (twMapToWorkIdx twP0) σ1 w.length A σ2 w.length A (cb B 3000 3) [] := by
    have : σ1 twP0 = e.2.1 := by simp (disch := decide) only [σ1, setR_other, setR_same]
    rw [this] at hM0; exact hM0
  have hG2 : HasTWG c σ2 := hG1.setR twP0 (by decide) _
  have hM1 := hMap twP1 (by simp) σ2 hG2 (by simp (disch := decide) only [σ2, σ1, setR_other]; rfl)
    (by simp (disch := decide) only [σ2, σ1, setR_other, setR_same]; exact heLe.2.1)
    (by simp (disch := decide) only [σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.1])
    (by simp (disch := decide) only [σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.1])
    (by simp (disch := decide) only [σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.1])
    (by simp (disch := decide) only [σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1])
  let σ3 := setR σ2 twP1 (cntOf e.2.2.1)
  have hM1' : ArrRuns w (twMapToWorkIdx twP1) σ2 w.length A σ3 w.length A (cb B 3000 3) [] := by
    have : σ2 twP1 = e.2.2.1 := by simp (disch := decide) only [σ2, σ1, setR_other, setR_same]
    rw [this] at hM1; exact hM1
  have hG3 : HasTWG c σ3 := hG2.setR twP1 (by decide) _
  have hM2 := hMap twP2 (by simp) σ3 hG3 (by simp (disch := decide) only [σ3, σ2, σ1, setR_other]; rfl)
    (by simp (disch := decide) only [σ3, σ2, σ1, setR_other, setR_same]; exact heLe.2.2)
    (by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.1])
    (by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.1])
    (by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.1])
    (by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1])
  let σ4 := setR σ3 twP2 (cntOf e.2.2.2)
  have hM2' : ArrRuns w (twMapToWorkIdx twP2) σ3 w.length A σ4 w.length A (cb B 3000 3) [] := by
    have : σ3 twP2 = e.2.2.2 := by simp (disch := decide) only [σ3, σ2, σ1, setR_other, setR_same]
    rw [this] at hM2; exact hM2
  have hG4 : HasTWG c σ4 := hG3.setR twP2 (by decide) _
  have hget : c.gates[t]? = some c.gates[t] := List.getElem?_eq_getElem ht
  have hTouchMem : ∀ u, gateTouches u c.gates[t] = true → u ∈ workBagAt c t := fun u hu => by
    simp [workBagAt, hget, stepWorkBag, stepWorkPred, hu]
  have hGate4 : match c.gates[t] with
      | .x tgt => σ4 twNP = 0 ∧ σ4 twP0 = idxOf (workBagAt c t) tgt
      | .cnot ctrl tgt _ => σ4 twNP = 1 ∧ σ4 twP0 = idxOf (workBagAt c t) ctrl ∧ σ4 twP1 = idxOf (workBagAt c t) tgt
      | .toffoli c1 c2 tgt _ _ => σ4 twNP = 2 ∧ σ4 twP0 = idxOf (workBagAt c t) c1 ∧ σ4 twP1 = idxOf (workBagAt c t) c2 ∧ σ4 twP2 = idxOf (workBagAt c t) tgt
      | .h tgt => σ4 twNP = 3 ∧ σ4 twP0 = idxOf (workBagAt c t) tgt := by
    cases hg : c.gates[t] with
    | x tgt =>
      have hmem := hTouchMem tgt (by simp [hg, CutwidthCore.gateTouches])
      simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other, setR_same, e, hg, gateEnc]
      exact ⟨trivial, twCountWork_eq_idxOf c ht tgt hmem⟩
    | cnot ctrl tgt _ =>
      have h1 := hTouchMem ctrl (by simp [hg, CutwidthCore.gateTouches])
      have h2 := hTouchMem tgt (by simp [hg, CutwidthCore.gateTouches])
      simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other, setR_same, e, hg, gateEnc]
      exact ⟨trivial, twCountWork_eq_idxOf c ht ctrl h1, twCountWork_eq_idxOf c ht tgt h2⟩
    | toffoli c1 c2 tgt _ _ =>
      have h1 := hTouchMem c1 (by simp [hg, CutwidthCore.gateTouches])
      have h2 := hTouchMem c2 (by simp [hg, CutwidthCore.gateTouches])
      have h3 := hTouchMem tgt (by simp [hg, CutwidthCore.gateTouches])
      simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other, setR_same, e, hg, gateEnc]
      exact ⟨trivial, twCountWork_eq_idxOf c ht c1 h1, twCountWork_eq_idxOf c ht c2 h2, twCountWork_eq_idxOf c ht tgt h3⟩
    | h tgt =>
      have hmem := hTouchMem tgt (by simp [hg, CutwidthCore.gateTouches])
      simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other, setR_same, e, hg, gateEnc]
      exact ⟨trivial, twCountWork_eq_idxOf c ht tgt hmem⟩
  have hLoop := loopE_spec (w := w) B twA twAC (by decide) (by decide) (by decide)
    (.reg twDW) (by decide) (loopE twB twBC (.reg twDW) twEmitGateCell)
    σ4 w.length hG4.clean
    (by simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.1])
    (by simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.1])
    (by simp (disch := decide) only [Ex.AllLe, σ4, σ3, σ2, σ1, setR_other, hDW]; change dW ≤ B; omega)
    290000 4 (by decide)
    (fun a => E (Wtw c) ((List.range dW).flatMap fun b => twGateCellNG c t a b))
    (fun a ha => by
      simp (disch := decide) only [Ex.eval, σ4, σ3, σ2, σ1, setR_other, hDW] at ha
      let ρA := setR (setR σ4 twA a) twAC (dW - a)
      have hGρA : HasTWG c ρA := (hG4.setR twA (by decide) a).setR twAC (by decide) (dW - a)
      have hIn := loopE_spec (w := w) B twB twBC (by decide) (by decide) (by decide)
        (.reg twDW) (by decide) twEmitGateCell ρA w.length hGρA.clean
        (by simp (disch := decide) only [ρA, σ4, σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.1])
        (by simp (disch := decide) only [ρA, σ4, σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.1])
        (by simp (disch := decide) only [Ex.AllLe, ρA, σ4, σ3, σ2, σ1, setR_other, hDW]; change dW ≤ B; omega)
        280000 3 (by decide)
        (fun b => E (Wtw c) (twGateCellNG c t a b))
        (fun b hb => by
          simp (disch := decide) only [Ex.eval, ρA, σ4, σ3, σ2, σ1, setR_other, hDW] at hb
          let ρB := setR (setR ρA twB b) twBC (dW - b)
          have hGρB : HasTWG c ρB := (hGρA.setR twB (by decide) b).setR twBC (by decide) (dW - b)
          have hρBT : ρB twT = t := by simp (disch := decide) only [ρB, ρA, σ4, σ3, σ2, σ1, setR_other]; rfl
          have hρBA : ρB twA = a := by simp (disch := decide) only [ρB, ρA, setR_other, setR_same]
          have hρBB : ρB twB = b := by simp (disch := decide) only [ρB, setR_other, setR_same]
          have hCell := twEmitGateCell_spec c B ρB w.length hGρB
            ⟨by simp (disch := decide) only [ρB, ρA, σ4, σ3, σ2, σ1, setR_other, hZ.2.2.2.2.1],
             by simp (disch := decide) only [ρB, ρA, σ4, σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.1],
             by simp (disch := decide) only [ρB, ρA, σ4, σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.1],
             by simp (disch := decide) only [ρB, ρA, σ4, σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.1],
             by simp (disch := decide) only [ρB, ρA, σ4, σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2.1],
             by simp (disch := decide) only [ρB, ρA, σ4, σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
             by simp (disch := decide) only [ρB, ρA, σ4, σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
             by simp (disch := decide) only [ρB, ρA, σ4, σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
             by simp (disch := decide) only [ρB, ρA, σ4, σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
             by simp (disch := decide) only [ρB, ρA, σ4, σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
             by simp (disch := decide) only [ρB, ρA, σ4, σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
             by simp (disch := decide) only [ρB, ρA, σ4, σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
             by simp (disch := decide) only [ρB, ρA, σ4, σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]⟩
            (by rw [hρBT]; exact ht) (by rw [hρBT, hρBA]; exact ha) (by rw [hρBT, hρBB]; exact hb)
            (by dsimp only; simp (disch := decide) only [ρB, ρA, setR_other]; exact hGate4)
            (by omega)
          rw [hρBT, hρBA, hρBB] at hCell
          have hEvDW : Ex.eval ρA (Ex.reg twDW) = dW := by
            simp (disch := decide) only [Ex.eval, ρA, σ4, σ3, σ2, σ1, setR_other, hDW]; rfl
          rw [hEvDW]; exact hCell)
      have hEvDW4 : Ex.eval σ4 (Ex.reg twDW) = dW := by
        simp (disch := decide) only [Ex.eval, σ4, σ3, σ2, σ1, setR_other, hDW]; rfl
      rw [hEvDW4]
      refine (hIn.mono (cb_c (c' := 290000) (by decide))).out ?_
      simp (disch := decide) only [Ex.eval, ρA, σ4, σ3, σ2, σ1, setR_other, hDW, E_flatMap]; rfl)
  have hCN := clear_spec (w := w) twNP σ4 w.length
  have hC0 := clear_spec (w := w) twP0 (setR σ4 twNP 0) w.length
  have hC1 := clear_spec (w := w) twP1 (setR (setR σ4 twNP 0) twP0 0) w.length
  have hC2 := clear_spec (w := w) twP2 (setR (setR (setR σ4 twNP 0) twP0 0) twP1 0) w.length
  have hEnd : setR (setR (setR (setR σ4 twNP 0) twP0 0) twP1 0) twP2 0 = σ := by
    funext r
    by_cases h2 : r = twP2; · subst h2; simp [setR_same, hZ.2.2.2.1]
    by_cases h1 : r = twP1; · subst h1; simp [setR_other _ _ h2, setR_same, hZ.2.2.1]
    by_cases h0 : r = twP0; · subst h0; simp [setR_other _ _ h2, setR_other _ _ h1, setR_same, hZ.2.1]
    by_cases hn : r = twNP; · subst hn; simp [setR_other _ _ h2, setR_other _ _ h1, setR_other _ _ h0, setR_same, hZ.1]
    simp [σ4, σ3, σ2, σ1, setR_other _ _ h2, setR_other _ _ h1, setR_other _ _ h0, setR_other _ _ hn]
  have hClrAll := hCN.seq (hC0.seq (hC1.seq hC2))
  rw [hEnd] at hClrAll
  have hSeq := hRead.seq (hM0'.seq (hM1'.seq (hM2'.seq ((ArrRuns.of_base A hLoop).seq (ArrRuns.of_base A hClrAll)))))
  refine ArrRuns.out (hSeq.mono ?_) ?_
  · have h1 : cb B 4500 3 ≤ cb B 4500 5 := cb_d (by decide)
    have h2 : cb B 3000 3 ≤ cb B 3000 5 := cb_d (by decide)
    have h3 : cb B (290000 + (Ex.reg twDW).cc + 40) (4 + 1) ≤ cb B 291000 5 := cb_c (by decide)
    have hcl : (6 * σ4 twNP + 2) + ((6 * (setR σ4 twNP 0) twP0 + 2) +
        ((6 * (setR (setR σ4 twNP 0) twP0 0) twP1 + 2) +
         (6 * (setR (setR (setR σ4 twNP 0) twP0 0) twP1 0) twP2 + 2))) ≤ cb B 500 5 := by
      simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other, setR_same]
      have hcnt : ∀ lim, cntOf lim ≤ Mtw c := fun lim => by
        calc cntOf lim ≤ (List.finRange (n + c.ancillas)).length := List.length_filter_le _ _
          _ = Mtw c := by simp [Mtw]
      have he1 : e.1 ≤ 3 := by dsimp [e]; cases c.gates[t] <;> simp [gateEnc]
      have hMle : Mtw c ≤ B := by unfold Mtw; omega
      have := hcnt e.2.1; have := hcnt e.2.2.1; have := hcnt e.2.2.2
      exact Nat.le_trans (show (6 * e.1 + 2) + ((6 * cntOf e.2.1 + 2) + ((6 * cntOf e.2.2.1 + 2) + (6 * cntOf e.2.2.2 + 2))) ≤ 24 * B + 8 by omega)
        (Nat.le_trans (cb_lin 24 8 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide))))
    unfold cb at *; omega
  · simp (disch := decide) only [Ex.eval, σ4, σ3, σ2, σ1, setR_other, hDW, List.nil_append, List.append_nil]
    simp only [twGateStageNG, E_flatMap, dW, t]

/-! ### 3i. Trace Stage Emitter (`twEmitTraceIter`, `twEmitTraceCell`, `twEmitTraceStage`) -/

private def eTwTraceCellScr : Ex NR :=
  .add eTwTraceScr (.mul (.add (.mul (.reg twA) (.reg cwD)) (.reg twB)) (.reg cwTSCR))

private def eTwTraceAcc (rIdx : Rg) : Ex NR :=
  .add eTwTraceCellScr (.mul (.reg rIdx) (.reg cwB))

private def eTwTraceCar (rIdx : Rg) : Ex NR :=
  .add (.add eTwTraceCellScr (.mul (.add (.reg cwD) (.const 1)) (.reg cwB))) (.mul (.reg rIdx) (.reg cwC))

private theorem twTraceCell_bounds {n : Nat} (c : QuantumCircuit n) {t a' b' : Nat}
    (ht : t < Ltw c) (ha' : a' < Dtw c) (hb' : b' < Dtw c) :
    let scr := twTraceScr c t + (a' * Dtw c + b') * TSCRtw c
    twStepBase c t + STEPtw c ≤ Wtw c ∧
    scr + TSCRtw c ≤ twTabBase c t ∧
    twTabBase c t + TBYTEStw c ≤ Wtw c ∧
    twGateBase c t + TBYTEStw c ≤ Wtw c ∧
    a' * Dtw c + b' + 1 ≤ CELLStw c := by
  have ⟨hStepLe, _, hGBLe, hCell⟩ := twEmitGateH_bounds c ht ha' hb'
  have hScr : twTraceScr c t + (a' * Dtw c + b') * TSCRtw c + TSCRtw c ≤ twTabBase c t :=
    twTraceCell_range c ha' hb'
  have hTab : twTabBase c t + TBYTEStw c ≤ Wtw c := by
    have : twTabBase c t + TBYTEStw c = twStepBase c t + STEPtw c := by
      unfold twTabBase twTraceScr twGateBase twGateScr twMergeBase twMergeScr STEPtw; omega
    omega
  exact ⟨hStepLe, hScr, hTab, hGBLe, hCell⟩

private theorem twTraceAddr_allLe {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (rIdx : Rg) (σ : Regs NR) (hG : HasTWG c σ)
    (ht : σ twT < Ltw c) (ha' : σ twA < Dtw c) (hb' : σ twB < Dtw c) (hIdx : σ rIdx ≤ Dtw c)
    (hB : 200 * (Wtw c + STEPtw c + Dtw c + 100) ≤ B) :
    (eTwTraceAcc rIdx).AllLe σ B ∧
    (eTwTraceCar rIdx).AllLe σ B ∧
    (Ex.add (eTwTabBase twT) (eTwCellOff twA twB)).AllLe σ B := by
  have hlb := tw_layout_bounds c
  have ⟨hStepLe, hScrLe, hTabLe, hGBLe, hCell⟩ := twTraceCell_bounds c ht ha' hb'
  have hOff := twCellOff_add_le c ha' hb'
  have hStPos : 1 ≤ STEPtw c := by unfold STEPtw; omega
  have htSt : σ twT * STEPtw c ≤ Wtw c := by unfold twStepBase at hStepLe; omega
  have htle : σ twT ≤ Wtw c := Nat.le_trans (Nat.le_mul_of_pos_right _ hStPos) htSt
  have hCM : CELLStw c * MSCRtw c ≤ STEPtw c := by unfold STEPtw; omega
  have hCG : CELLStw c * GSCRtw c ≤ STEPtw c := by unfold STEPtw; omega
  have hCT : CELLStw c * TSCRtw c ≤ STEPtw c := by unfold STEPtw; omega
  have hMSle : MSCRtw c ≤ STEPtw c := by have := hlb.2.2.2.2.2.2.2.2.2.1; unfold STEPtw; omega
  have hGSle : GSCRtw c ≤ STEPtw c := by have := hlb.2.2.2.2.2.2.2.2.2.2.1; unfold STEPtw; omega
  have hTSle : TSCRtw c ≤ STEPtw c := by have := hlb.2.2.2.2.2.2.2.2.2.2.2.1; unfold STEPtw; omega
  have hTBle : TBYTEStw c ≤ STEPtw c := by unfold STEPtw; omega
  have hCLle : CELLStw c ≤ STEPtw c := by have := hlb.2.2.2.2.2.2.1; unfold STEPtw; omega
  have hBle : Btw c ≤ STEPtw c := by have := hlb.2.2.2.2.2.2.1; unfold STEPtw; omega
  have hCle : Ctw c ≤ STEPtw c := by have := hlb.2.2.2.2.2.2.2.2.1; unfold STEPtw; omega
  have hProdT : (σ twA * Dtw c + σ twB) * TSCRtw c ≤ CELLStw c * TSCRtw c := Nat.mul_le_mul_right _ (by omega)
  have hTScrDef : TSCRtw c = (Dtw c + 1) * Btw c + Dtw c * Ctw c := rfl
  have hIdxB : σ rIdx * Btw c ≤ (Dtw c + 1) * Btw c := Nat.mul_le_mul_right _ (by omega)
  have hIdxC : σ rIdx * Ctw c ≤ Dtw c * Ctw c := Nat.mul_le_mul_right _ hIdx
  have hDBle : (Dtw c + 1) * Btw c ≤ TSCRtw c := by omega
  have hDCle : Dtw c * Ctw c ≤ TSCRtw c := by omega
  have hMBeq : twMergeBase c (σ twT) = 2 + σ twT * STEPtw c + CELLStw c * MSCRtw c := rfl
  have hGSeq : twGateScr c (σ twT) = twMergeBase c (σ twT) + TBYTEStw c := rfl
  have hGBeq : twGateBase c (σ twT) = twGateScr c (σ twT) + CELLStw c * GSCRtw c := rfl
  have hTSeq : twTraceScr c (σ twT) = twGateBase c (σ twT) + TBYTEStw c := rfl
  have hOeq : twCellOff c (σ twA) (σ twB) = (σ twA * Dtw c + σ twB) * Btw c := rfl
  have hTabSub : 2 + (σ twT + 1) * STEPtw c = twStepBase c (σ twT) + STEPtw c := by
    unfold twStepBase; rw [Nat.add_mul, Nat.one_mul]; omega
  have hTabEq : twTabBase c (σ twT) = 2 + (σ twT + 1) * STEPtw c - TBYTEStw c := twTabBase_eq_sub c (σ twT)
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [Ex.AllLe, Ex.eval, eTwTraceAcc, eTwTraceCar, eTwTraceCellScr, eTwTraceScr,
      eTwGateBase, eTwGateScr, eTwMergeBase, eTwStepBase, eTwTabBase, eTwCellOff,
      hG.hSTRIDE, hG.hCELLS, hG.hISCR, hG.hTBYTES, hG.hGSCR, hG.hTSCR, hG.hD, hG.hB, hG.hC]
    repeat (first | apply And.intro | omega)

private theorem twGateOff_allLe {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (r1 r2 : Rg) (σ : Regs NR) (hG : HasTWG c σ)
    (ht : σ twT < Ltw c) (h1 : σ r1 < Dtw c) (h2 : σ r2 < Dtw c)
    (hB : 200 * (Wtw c + STEPtw c + Dtw c + 100) ≤ B) :
    (Ex.add eTwGateBase (eTwCellOff r1 r2)).AllLe σ B := by
  have hlb := tw_layout_bounds c
  have ⟨hStepLe, _, hGBLe, hCell⟩ := twEmitGateH_bounds c ht h1 h2
  have hOff := twCellOff_add_le c h1 h2
  have hStPos : 1 ≤ STEPtw c := by unfold STEPtw; omega
  have htSt : σ twT * STEPtw c ≤ Wtw c := by unfold twStepBase at hStepLe; omega
  have htle : σ twT ≤ Wtw c := Nat.le_trans (Nat.le_mul_of_pos_right _ hStPos) htSt
  have hCM : CELLStw c * MSCRtw c ≤ STEPtw c := by unfold STEPtw; omega
  have hCG : CELLStw c * GSCRtw c ≤ STEPtw c := by unfold STEPtw; omega
  have hMSle : MSCRtw c ≤ STEPtw c := by have := hlb.2.2.2.2.2.2.2.2.2.1; unfold STEPtw; omega
  have hGSle : GSCRtw c ≤ STEPtw c := by have := hlb.2.2.2.2.2.2.2.2.2.2.1; unfold STEPtw; omega
  have hTBle : TBYTEStw c ≤ STEPtw c := by unfold STEPtw; omega
  have hCLle : CELLStw c ≤ STEPtw c := by have := hlb.2.2.2.2.2.2.1; unfold STEPtw; omega
  have hBle : Btw c ≤ STEPtw c := by have := hlb.2.2.2.2.2.2.1; unfold STEPtw; omega
  have hMBeq : twMergeBase c (σ twT) = 2 + σ twT * STEPtw c + CELLStw c * MSCRtw c := rfl
  have hGSeq : twGateScr c (σ twT) = twMergeBase c (σ twT) + TBYTEStw c := rfl
  have hGBeq : twGateBase c (σ twT) = twGateScr c (σ twT) + CELLStw c * GSCRtw c := rfl
  have hOeq : twCellOff c (σ r1) (σ r2) = (σ r1 * Dtw c + σ r2) * Btw c := rfl
  simp only [Ex.AllLe, Ex.eval, eTwGateBase, eTwGateScr, eTwMergeBase, eTwStepBase, eTwCellOff,
    hG.hSTRIDE, hG.hCELLS, hG.hISCR, hG.hTBYTES, hG.hGSCR, hG.hD, hG.hB]
  repeat (first | apply And.intro | omega)

private def twEmitTraceAdd : ArrStmt NR :=
  .seq (twReplaceBits twP0 twB twNP)
    (.base
      (.seq (setE rG1 (eTwTraceAcc twP0))
        (.seq (setE rG2 (.add eTwGateBase (eTwCellOff twP0 twNP)))
          (.seq (setE rG3 (.add (.reg rG1) (.reg cwB)))
            (.seq (setE twX1 (eTwTraceCar twP0))
              (.seq (cwEmitAddSub rFL rG1 rG2 rG3 twX1)
                (.seq (clear rG1) (.seq (clear rG2) (.seq (clear rG3) (.seq (clear twX1) (clear twNP)))))))))))

private def twEmitTraceCopy : Stmt NR :=
  .seq (setE rG1 (eTwTraceAcc twP0))
    (.seq (setE rG2 (.add (.reg rG1) (.reg cwB)))
      (.seq (cwEmitCopyReg rG1 rG2)
        (.seq (clear rG1) (clear rG2))))

private def twEmitTraceIter : ArrStmt NR :=
  .seq (twProjBits twT twP0 twP2)
    (.seq
      (twIfEArr (.add (.sub (.reg twP2) (.reg twA)) (.sub (.reg twA) (.reg twP2)))
        twEmitTraceAdd
        (.base twEmitTraceCopy))
      (.base (clear twP2)))

def twEmitTraceCell : ArrStmt NR :=
  .seq (arrLoopE twP0 twP1 (.reg twDW) twEmitTraceIter)
    (.base
      (.seq (setE rG1 (eTwTraceAcc twDW))
        (.seq (setE rG2 (.add (eTwTabBase twT) (eTwCellOff twA twB)))
          (.seq (cwEmitCopyReg rG1 rG2)
            (.seq (clear rG1) (clear rG2))))))

def twEmitTraceStage : ArrStmt NR :=
  .seq (twCountOut twX1)
    (.seq (.base (.seq (cwPow2 twX1 twDO) (clear twX1)))
      (.seq (arrLoopE twA twAC (.reg twDO) (arrLoopE twB twBC (.reg twDO) twEmitTraceCell))
        (.base (.seq (clear twDO) (clear twDW)))))

private theorem twEmitTraceAdd_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (σ : Regs NR) (p : Nat) (A : Arrs)
    (hG : HasTWG c σ) (hOwn : OwnerArr c (Ltw c) A)
    (hZ : σ twNP = 0 ∧ σ twJ = 0 ∧ σ twJC = 0 ∧ σ twX1 = 0 ∧ σ rFL = 0 ∧
      σ rG1 = 0 ∧ σ rG2 = 0 ∧ σ rG3 = 0 ∧
      σ cwQ1 = 0 ∧ σ cwQ2 = 0 ∧ σ cwQ3 = 0 ∧ σ cwQ4 = 0 ∧ σ cwQ5 = 0)
    (ht : σ twT < Ltw c) (ha' : σ twA < Dtw c) (hb' : σ twB < Dtw c)
    (ha : σ twP0 < 2 ^ (workBagAt c (σ twT)).length)
    (hB : 200 * (Wtw c + STEPtw c + Dtw c + n + c.ancillas + (Ltw c + 1) * Mtw c * (Ltw c + 1) + 100) ≤ B) :
    let w := encodeQuantumCircuit c
    let t := σ twT
    let scr := twTraceScr c t + (σ twA * Dtw c + σ twB) * TSCRtw c
    let accA := scr + σ twP0 * Btw c
    let carA := scr + (Dtw c + 1) * Btw c + σ twP0 * Ctw c
    let rb := replaceBits (outBagAt c t) (workBagAt c t) (σ twP0) (σ twB)
    ArrRuns w twEmitTraceAdd σ p A σ p A (cb B 85000 4)
      (E (Wtw c) (addSubG (Btw c) false accA (twGateBase c t + twCellOff c (σ twP0) rb) (accA + Btw c) carA)) := by
  let w := encodeQuantumCircuit c
  let scr := twTraceScr c (σ twT) + (σ twA * Dtw c + σ twB) * TSCRtw c
  let accA := scr + σ twP0 * Btw c
  let carA := scr + (Dtw c + 1) * Btw c + σ twP0 * Ctw c
  let rb := replaceBits (outBagAt c (σ twT)) (workBagAt c (σ twT)) (σ twP0) (σ twB)
  have hdWle : 2 ^ (workBagAt c (σ twT)).length ≤ Dtw c :=
    Nat.pow_le_pow_right (by decide) (workBagAt_le_treewidth c ht)
  have haD : σ twP0 < Dtw c := Nat.lt_of_lt_of_le ha hdWle
  have hrbW : rb < 2 ^ (workBagAt c (σ twT)).length := replaceBits_lt (fun _ hw => outBagAt_sub_workBagAt c (σ twT) hw) ha (σ twB)
  have hrbD : rb < Dtw c := Nat.lt_of_lt_of_le hrbW hdWle
  have hlb := tw_layout_bounds c
  have ⟨_, hScrLe, hTabLe, hGBLe, _⟩ := twTraceCell_bounds c ht ha' hb'
  have hTScrDef : TSCRtw c = (Dtw c + 1) * Btw c + Dtw c * Ctw c := rfl
  have hAccLe : accA + Btw c + Btw c ≤ twTabBase c (σ twT) := by
    have : (σ twP0 + 2) * Btw c ≤ (Dtw c + 1) * Btw c := Nat.mul_le_mul_right _ (by omega)
    have : σ twP0 * Btw c + Btw c + Btw c = (σ twP0 + 2) * Btw c := by simp [Nat.add_mul]; omega
    omega
  have hCarLe : carA + Ctw c ≤ twTabBase c (σ twT) := by
    have : (σ twP0 + 1) * Ctw c ≤ Dtw c * Ctw c := Nat.mul_le_mul_right _ (by omega)
    have : σ twP0 * Ctw c + Ctw c = (σ twP0 + 1) * Ctw c := by simp [Nat.add_mul]
    omega
  have hOffG := twCellOff_add_le c haD hrbD
  have hRep := twReplaceBits_spec c B twP0 twB twNP (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) σ p A hG.clean hOwn hG.hM hG.hL
    ⟨hZ.2.1, hZ.2.2.1, hZ.2.2.2.1, hZ.2.2.2.2.1, hZ.1,
     hZ.2.2.2.2.2.2.2.2.1, hZ.2.2.2.2.2.2.2.2.2.1, hZ.2.2.2.2.2.2.2.2.2.2.1,
     hZ.2.2.2.2.2.2.2.2.2.2.2.1, hZ.2.2.2.2.2.2.2.2.2.2.2.2⟩
    ht ha (by omega) (by omega)
  let σ1 := setR σ twNP rb
  have hG1 : HasTWG c σ1 := hG.setR twNP (by decide) rb
  have hS1 := setE_spec (w := w) B rG1 (by decide) (eTwTraceAcc twP0) (by decide) σ1 p hG1.clean
    ((twTraceAddr_allLe c B twP0 σ1 hG1
      (by simp (disch := decide) only [σ1, setR_other]; exact ht)
      (by simp (disch := decide) only [σ1, setR_other]; exact ha')
      (by simp (disch := decide) only [σ1, setR_other]; exact hb')
      (by simp (disch := decide) only [σ1, setR_other]; omega) (by omega)).1)
    (by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.1]; exact Nat.zero_le _)
  have hEv1 : (eTwTraceAcc twP0).eval σ1 = accA := by
    simp (disch := decide) only [Ex.eval, eTwTraceAcc, eTwTraceCellScr, eTwTraceScr, eTwGateBase,
      eTwGateScr, eTwMergeBase, eTwStepBase, σ1, setR_other,
      hG.hSTRIDE, hG.hCELLS, hG.hISCR, hG.hTBYTES, hG.hGSCR, hG.hTSCR, hG.hD, hG.hB]; rfl
  rw [hEv1] at hS1
  let σ2 := setR σ1 rG1 accA
  have hG2 : HasTWG c σ2 := hG1.setR rG1 (by decide) accA
  have hS2 := setE_spec (w := w) B rG2 (by decide) (.add eTwGateBase (eTwCellOff twP0 twNP)) (by decide)
    σ2 p hG2.clean
    (twGateOff_allLe c B twP0 twNP σ2 hG2
      (by simp (disch := decide) only [σ2, σ1, setR_other]; exact ht)
      (by simp (disch := decide) only [σ2, σ1, setR_other]; exact haD)
      (by simp (disch := decide) only [σ2, σ1, setR_other, setR_same]; exact hrbD) (by omega))
    (by simp (disch := decide) only [σ2, σ1, setR_other, hZ.2.2.2.2.2.2.1]; exact Nat.zero_le _)
  have hEv2 : (Ex.add eTwGateBase (eTwCellOff twP0 twNP)).eval σ2 = twGateBase c (σ twT) + twCellOff c (σ twP0) rb := by
    simp (disch := decide) only [Ex.eval, eTwGateBase, eTwGateScr, eTwMergeBase, eTwStepBase, eTwCellOff,
      σ2, σ1, setR_other, setR_same, hG.hSTRIDE, hG.hCELLS, hG.hISCR, hG.hTBYTES, hG.hGSCR, hG.hD, hG.hB]; rfl
  rw [hEv2] at hS2
  let σ3 := setR σ2 rG2 (twGateBase c (σ twT) + twCellOff c (σ twP0) rb)
  have hG3 : HasTWG c σ3 := hG2.setR rG2 (by decide) _
  have hS3 := setE_spec (w := w) B rG3 (by decide) (.add (.reg rG1) (.reg cwB)) (by decide) σ3 p hG3.clean
    (by simp only [Ex.AllLe, Ex.eval, hG3.hB]; simp (disch := decide) only [σ3, σ2, setR_other, setR_same]
        repeat (first | apply And.intro | omega))
    (by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.1]; exact Nat.zero_le _)
  have hEv3 : (Ex.add (.reg rG1) (.reg cwB)).eval σ3 = accA + Btw c := by
    simp only [Ex.eval, hG3.hB]; simp (disch := decide) only [σ3, σ2, setR_other, setR_same]
  rw [hEv3] at hS3
  let σ4 := setR σ3 rG3 (accA + Btw c)
  have hG4 : HasTWG c σ4 := hG3.setR rG3 (by decide) _
  have hS4 := setE_spec (w := w) B twX1 (by decide) (eTwTraceCar twP0) (by decide) σ4 p hG4.clean
    ((twTraceAddr_allLe c B twP0 σ4 hG4
      (by simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other]; exact ht)
      (by simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other]; exact ha')
      (by simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other]; exact hb')
      (by simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other]; omega) (by omega)).2.1)
    (by simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other, hZ.2.2.2.1]; exact Nat.zero_le _)
  have hEv4 : (eTwTraceCar twP0).eval σ4 = carA := by
    simp (disch := decide) only [Ex.eval, eTwTraceCar, eTwTraceCellScr, eTwTraceScr, eTwGateBase,
      eTwGateScr, eTwMergeBase, eTwStepBase, σ4, σ3, σ2, σ1, setR_other,
      hG.hSTRIDE, hG.hCELLS, hG.hISCR, hG.hTBYTES, hG.hGSCR, hG.hTSCR, hG.hD, hG.hB, hG.hC]; rfl
  rw [hEv4] at hS4
  let σ5 := setR σ4 twX1 carA
  have hG5 : HasTWG c σ5 := hG4.setR twX1 (by decide) carA
  have hAdd := cwEmitAddSub_spec (w := w) B rFL rG1 rG2 rG3 twX1
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    σ5 p hG5.clean
    (by simp (disch := decide) only [σ5, σ4, σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.1])
    (by simp (disch := decide) only [σ5, σ4, σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.1])
    (by simp (disch := decide) only [σ5, σ4, σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.1])
    (by simp (disch := decide) only [σ5, σ4, σ3, σ2, σ1, setR_other, hZ.2.2.2.2.1]; omega)
    (by rw [hG5.hB]; omega)
    (by rw [hG5.hB, hG5.hW]; simp (disch := decide) only [σ5, σ4, σ3, σ2, σ1, setR_other, setR_same]
        have : Ctw c = 4 * Btw c + 1 := rfl; omega)
  have hC1 := clear_spec (w := w) rG1 σ5 p
  have hC2 := clear_spec (w := w) rG2 (setR σ5 rG1 0) p
  have hC3 := clear_spec (w := w) rG3 (setR (setR σ5 rG1 0) rG2 0) p
  have hC4 := clear_spec (w := w) twX1 (setR (setR (setR σ5 rG1 0) rG2 0) rG3 0) p
  have hC5 := clear_spec (w := w) twNP (setR (setR (setR (setR σ5 rG1 0) rG2 0) rG3 0) twX1 0) p
  have hEnd : setR (setR (setR (setR (setR σ5 rG1 0) rG2 0) rG3 0) twX1 0) twNP 0 = σ := by
    funext r
    by_cases hn : r = twNP; · subst hn; simp [setR_same, hZ.1]
    by_cases hx : r = twX1; · subst hx; simp [setR_other _ _ hn, setR_same, hZ.2.2.2.1]
    by_cases h3 : r = rG3; · subst h3; simp [setR_other _ _ hn, setR_other _ _ hx, setR_same, hZ.2.2.2.2.2.2.2.1]
    by_cases h2 : r = rG2; · subst h2; simp [setR_other _ _ hn, setR_other _ _ hx, setR_other _ _ h3, setR_same, hZ.2.2.2.2.2.2.1]
    by_cases h1 : r = rG1; · subst h1; simp [setR_other _ _ hn, setR_other _ _ hx, setR_other _ _ h3, setR_other _ _ h2, setR_same, hZ.2.2.2.2.2.1]
    simp [σ5, σ4, σ3, σ2, σ1, setR_other _ _ hn, setR_other _ _ hx, setR_other _ _ h3, setR_other _ _ h2, setR_other _ _ h1]
  have hBase := hS1.seq (hS2.seq (hS3.seq (hS4.seq (hAdd.seq (hC1.seq (hC2.seq (hC3.seq (hC4.seq hC5))))))))
  rw [hEnd] at hBase
  have hAll := hRep.seq (ArrRuns.of_base A hBase)
  refine ArrRuns.out (hAll.mono ?_) ?_
  · have hc1 : cb B ((eTwTraceAcc twP0).cc + 20) (max (eTwTraceAcc twP0).dd 1) ≤ cb B 600 4 :=
      Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
    have hc2 : cb B ((Ex.add eTwGateBase (eTwCellOff twP0 twNP)).cc + 20)
        (max (Ex.add eTwGateBase (eTwCellOff twP0 twNP)).dd 1) ≤ cb B 600 4 :=
      Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
    have hc3 : cb B ((Ex.add (.reg rG1) (.reg cwB)).cc + 20)
        (max (Ex.add (.reg rG1) (.reg cwB)).dd 1) ≤ cb B 200 4 :=
      Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
    have hc4 : cb B ((eTwTraceCar twP0).cc + 20) (max (eTwTraceCar twP0).dd 1) ≤ cb B 800 4 :=
      Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
    have hcA : cb B 65000 3 ≤ cb B 65000 4 := cb_d (by decide)
    have hcl : (6 * σ5 rG1 + 2) + ((6 * (setR σ5 rG1 0) rG2 + 2) +
        ((6 * (setR (setR σ5 rG1 0) rG2 0) rG3 + 2) +
         ((6 * (setR (setR (setR σ5 rG1 0) rG2 0) rG3 0) twX1 + 2) +
          (6 * (setR (setR (setR (setR σ5 rG1 0) rG2 0) rG3 0) twX1 0) twNP + 2)))) ≤ cb B 500 4 := by
      simp (disch := decide) only [σ5, σ4, σ3, σ2, σ1, setR_other, setR_same]
      exact Nat.le_trans (show (6 * accA + 2) + ((6 * (twGateBase c (σ twT) + twCellOff c (σ twP0) rb) + 2) +
          ((6 * (accA + Btw c) + 2) + ((6 * carA + 2) + (6 * rb + 2)))) ≤ 30 * B + 10 by omega)
        (Nat.le_trans (cb_lin 30 10 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide))))
    unfold cb at *; omega
  · rw [hG5.hW, hG5.hB]
    simp (disch := decide) only [σ5, σ4, σ3, σ2, σ1, setR_other, setR_same, hZ.2.2.2.2.1, List.nil_append, List.append_nil]
    rfl

private theorem twEmitTraceCopy_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (σ : Regs NR) (p : Nat) (hG : HasTWG c σ)
    (hZ : σ rG1 = 0 ∧ σ rG2 = 0 ∧ σ cwQ2 = 0 ∧ σ cwQ3 = 0)
    (ht : σ twT < Ltw c) (ha' : σ twA < Dtw c) (hb' : σ twB < Dtw c) (ha : σ twP0 < Dtw c)
    (hB : 200 * (Wtw c + STEPtw c + Dtw c + 100) ≤ B) :
    let w := encodeQuantumCircuit c
    let scr := twTraceScr c (σ twT) + (σ twA * Dtw c + σ twB) * TSCRtw c
    let accA := scr + σ twP0 * Btw c
    Runs w twEmitTraceCopy σ p σ p (cb B 10000 3)
      (E (Wtw c) (CutwidthUniform.copyRegG (Btw c) accA (accA + Btw c))) := by
  let w := encodeQuantumCircuit c
  let scr := twTraceScr c (σ twT) + (σ twA * Dtw c + σ twB) * TSCRtw c
  let accA := scr + σ twP0 * Btw c
  have hlb := tw_layout_bounds c
  have ⟨_, hScrLe, hTabLe, _, _⟩ := twTraceCell_bounds c ht ha' hb'
  have hTScrDef : TSCRtw c = (Dtw c + 1) * Btw c + Dtw c * Ctw c := rfl
  have hAccLe : accA + Btw c + Btw c ≤ twTabBase c (σ twT) := by
    have : (σ twP0 + 2) * Btw c ≤ (Dtw c + 1) * Btw c := Nat.mul_le_mul_right _ (by omega)
    have : σ twP0 * Btw c + Btw c + Btw c = (σ twP0 + 2) * Btw c := by simp [Nat.add_mul]; omega
    omega
  have hS1 := setE_spec (w := w) B rG1 (by decide) (eTwTraceAcc twP0) (by decide) σ p hG.clean
    ((twTraceAddr_allLe c B twP0 σ hG ht ha' hb' (by omega) hB).1)
    (by rw [hZ.1]; exact Nat.zero_le _)
  have hEv1 : (eTwTraceAcc twP0).eval σ = accA := by
    simp only [Ex.eval, eTwTraceAcc, eTwTraceCellScr, eTwTraceScr, eTwGateBase,
      eTwGateScr, eTwMergeBase, eTwStepBase,
      hG.hSTRIDE, hG.hCELLS, hG.hISCR, hG.hTBYTES, hG.hGSCR, hG.hTSCR, hG.hD, hG.hB]; rfl
  rw [hEv1] at hS1
  let σ1 := setR σ rG1 accA
  have hG1 : HasTWG c σ1 := hG.setR rG1 (by decide) accA
  have hS2 := setE_spec (w := w) B rG2 (by decide) (.add (.reg rG1) (.reg cwB)) (by decide) σ1 p hG1.clean
    (by simp only [Ex.AllLe, Ex.eval, hG1.hB]; simp (disch := decide) only [σ1, setR_same]
        repeat (first | apply And.intro | omega))
    (by simp (disch := decide) only [σ1, setR_other, hZ.2.1]; exact Nat.zero_le _)
  have hEv2 : (Ex.add (.reg rG1) (.reg cwB)).eval σ1 = accA + Btw c := by
    simp only [Ex.eval, hG1.hB]; simp (disch := decide) only [σ1, setR_same]
  rw [hEv2] at hS2
  let σ2 := setR σ1 rG2 (accA + Btw c)
  have hG2 : HasTWG c σ2 := hG1.setR rG2 (by decide) _
  have hCp := cwEmitCopyReg_spec (w := w) B rG1 rG2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    σ2 p hG2.clean
    (by simp (disch := decide) only [σ2, σ1, setR_other, hZ.2.2.1])
    (by simp (disch := decide) only [σ2, σ1, setR_other, hZ.2.2.2])
    (by rw [hG2.hB]; have := hlb.2.2.2.2.2.2.1; have := hlb.2.2.2.2.2.2.2.2.2.2.2.2.1; omega)
    (by rw [hG2.hB, hG2.hW]; simp (disch := decide) only [σ2, σ1, setR_other, setR_same]; omega)
  have hC1 := clear_spec (w := w) rG1 σ2 p
  have hC2 := clear_spec (w := w) rG2 (setR σ2 rG1 0) p
  have hEnd : setR (setR σ2 rG1 0) rG2 0 = σ := by
    funext r
    by_cases h2 : r = rG2; · subst h2; simp [setR_same, hZ.2.1]
    by_cases h1 : r = rG1; · subst h1; simp [setR_other _ _ h2, setR_same, hZ.1]
    simp [σ2, σ1, setR_other _ _ h2, setR_other _ _ h1]
  have hAll := hS1.seq (hS2.seq (hCp.seq (hC1.seq hC2)))
  rw [hEnd] at hAll
  refine (hAll.mono ?_).out ?_
  · have hc1 : cb B ((eTwTraceAcc twP0).cc + 20) (max (eTwTraceAcc twP0).dd 1) ≤ cb B 600 3 :=
      Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
    have hc2 : cb B ((Ex.add (.reg rG1) (.reg cwB)).cc + 20)
        (max (Ex.add (.reg rG1) (.reg cwB)).dd 1) ≤ cb B 200 3 :=
      Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
    have hcl : (6 * σ2 rG1 + 2) + (6 * (setR σ2 rG1 0) rG2 + 2) ≤ cb B 500 3 := by
      simp (disch := decide) only [σ2, σ1, setR_other, setR_same]
      exact Nat.le_trans (show (6 * accA + 2) + (6 * (accA + Btw c) + 2) ≤ 12 * B + 4 by omega)
        (Nat.le_trans (cb_lin 12 4 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide))))
    unfold cb at *; omega
  · rw [hG2.hW, hG2.hB]
    simp (disch := decide) only [σ2, σ1, setR_other, setR_same, List.nil_append, List.append_nil]; rfl

private theorem twEmitTraceIter_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (σ : Regs NR) (p : Nat) (A : Arrs)
    (hG : HasTWG c σ) (hOwn : OwnerArr c (Ltw c) A)
    (hZ : σ twNP = 0 ∧ σ twP2 = 0 ∧ σ twJ = 0 ∧ σ twJC = 0 ∧ σ twX1 = 0 ∧ σ rFL = 0 ∧
      σ rG1 = 0 ∧ σ rG2 = 0 ∧ σ rG3 = 0 ∧
      σ cwQ1 = 0 ∧ σ cwQ2 = 0 ∧ σ cwQ3 = 0 ∧ σ cwQ4 = 0 ∧ σ cwQ5 = 0)
    (ht : σ twT < Ltw c) (ha' : σ twA < Dtw c) (hb' : σ twB < Dtw c)
    (ha : σ twP0 < 2 ^ (workBagAt c (σ twT)).length)
    (hB : 200 * (Wtw c + STEPtw c + Dtw c + n + c.ancillas + (Ltw c + 1) * Mtw c * (Ltw c + 1) + 100) ≤ B) :
    let w := encodeQuantumCircuit c
    let t := σ twT
    let W := workBagAt c t
    let S' := outBagAt c t
    let scr := twTraceScr c t + (σ twA * Dtw c + σ twB) * TSCRtw c
    let accA := scr + σ twP0 * Btw c
    let carA := scr + (Dtw c + 1) * Btw c + σ twP0 * Ctw c
    ArrRuns w twEmitTraceIter σ p A σ p A (cb B 105000 4)
      (E (Wtw c)
        (if projBits S' W (σ twP0) == σ twA then
          addSubG (Btw c) false accA (twGateBase c t + twCellOff c (σ twP0) (replaceBits S' W (σ twP0) (σ twB)))
            (accA + Btw c) carA
         else
          CutwidthUniform.copyRegG (Btw c) accA (accA + Btw c))) := by
  let w := encodeQuantumCircuit c
  let t := σ twT
  let W := workBagAt c t
  let S' := outBagAt c t
  let pv := projBits S' W (σ twP0)
  have hdWle : 2 ^ W.length ≤ Dtw c := Nat.pow_le_pow_right (by decide) (workBagAt_le_treewidth c ht)
  have hdSle : 2 ^ S'.length ≤ Dtw c := Nat.pow_le_pow_right (by decide) (outBagAt_le_treewidth c ht)
  have haD : σ twP0 < Dtw c := Nat.lt_of_lt_of_le ha hdWle
  have hpvD : pv < Dtw c := Nat.lt_of_lt_of_le (projBits_lt S' W (σ twP0)) hdSle
  have hSub : ∀ u : Fin (n + c.ancillas), u ∈ outBagAt c t → u ∈ workBagAt c t := fun u hu => by
    have hget : c.gates[t]? = some c.gates[t] := List.getElem?_eq_getElem ht
    simp only [outBagAt, workBagAt, hget, stepOutBag, stepWorkBag, stepOutPred, List.mem_filter,
      Bool.and_eq_true] at hu ⊢
    exact ⟨hu.1, hu.2.1⟩
  have hProj := twProjBits_spec c B twT twP0 twP2 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) σ p A hG.clean hOwn hG.hM hG.hL
    ⟨hZ.2.2.1, hZ.2.2.2.1, hZ.2.2.2.2.1, hZ.2.2.2.2.2.1, hZ.2.1,
     hZ.2.2.2.2.2.2.2.2.2.1, hZ.2.2.2.2.2.2.2.2.2.2.1, hZ.2.2.2.2.2.2.2.2.2.2.2.1,
     hZ.2.2.2.2.2.2.2.2.2.2.2.2.1, hZ.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
    ht ht hSub (by omega) (by omega)
  let σ1 := setR σ twP2 pv
  have hG1 : HasTWG c σ1 := hG.setR twP2 (by decide) pv
  have hIf := twIfEArr_spec (w := w) B (cb B 85000 4) (.add (.sub (.reg twP2) (.reg twA)) (.sub (.reg twA) (.reg twP2)))
    twEmitTraceAdd (.base twEmitTraceCopy) σ1 σ1 p p A A
    (E (Wtw c)
      (if pv == σ twA then
        addSubG (Btw c) false (twTraceScr c t + (σ twA * Dtw c + σ twB) * TSCRtw c + σ twP0 * Btw c)
          (twGateBase c t + twCellOff c (σ twP0) (replaceBits S' W (σ twP0) (σ twB)))
          (twTraceScr c t + (σ twA * Dtw c + σ twB) * TSCRtw c + σ twP0 * Btw c + Btw c)
          (twTraceScr c t + (σ twA * Dtw c + σ twB) * TSCRtw c + (Dtw c + 1) * Btw c + σ twP0 * Ctw c)
       else
        CutwidthUniform.copyRegG (Btw c)
          (twTraceScr c t + (σ twA * Dtw c + σ twB) * TSCRtw c + σ twP0 * Btw c)
          (twTraceScr c t + (σ twA * Dtw c + σ twB) * TSCRtw c + σ twP0 * Btw c + Btw c)))
    hG1.clean (by decide)
    (by simp only [Ex.AllLe, Ex.eval]; simp (disch := decide) only [σ1, setR_other, setR_same]
        repeat (first | apply And.intro | omega))
    (by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.1])
    (by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2.2])
    (by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.1])
    (by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2.2])
    (fun hz => by
      simp only [Ex.eval] at hz; simp (disch := decide) only [σ1, setR_other, setR_same] at hz
      have heq : pv = σ twA := by omega
      have hAdd := twEmitTraceAdd_spec c B σ1 p A hG1 hOwn
        ⟨by simp (disch := decide) only [σ1, setR_other, hZ.1],
         by simp (disch := decide) only [σ1, setR_other, hZ.2.2.1],
         by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.1],
         by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.1],
         by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.1],
         by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.1],
         by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.1],
         by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.2.1],
         by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.1],
         by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.1],
         by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.1],
         by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2.1],
         by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2.2]⟩
        (by simp (disch := decide) only [σ1, setR_other]; exact ht)
        (by simp (disch := decide) only [σ1, setR_other]; exact ha')
        (by simp (disch := decide) only [σ1, setR_other]; exact hb')
        (by simp (disch := decide) only [σ1, setR_other]; exact ha) hB
      refine ArrRuns.out hAdd ?_
      simp (disch := decide) only [σ1, setR_other, heq, beq_self_eq_true, ↓reduceIte]; rfl)
    (fun hnz => by
      simp only [Ex.eval] at hnz; simp (disch := decide) only [σ1, setR_other, setR_same] at hnz
      have hne : pv ≠ σ twA := by omega
      have hCp := ArrRuns.of_base A (twEmitTraceCopy_spec c B σ1 p hG1
        ⟨by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.1],
         by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.1],
         by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.1],
         by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.1]⟩
        (by simp (disch := decide) only [σ1, setR_other]; exact ht)
        (by simp (disch := decide) only [σ1, setR_other]; exact ha')
        (by simp (disch := decide) only [σ1, setR_other]; exact hb')
        (by simp (disch := decide) only [σ1, setR_other]; exact haD) (by omega))
      refine ArrRuns.out (hCp.mono (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))) ?_
      have hbeq : (pv == σ twA) = false := beq_false_of_ne hne
      simp (disch := decide) only [σ1, setR_other, hbeq]; rfl)
  have hCl := ArrRuns.of_base A (clear_spec (w := w) twP2 σ1 p)
  have hEnd : setR σ1 twP2 0 = σ := by
    rw [show σ1 = setR σ twP2 pv from rfl, setR_setR, setR_of_eq _ twP2 0 hZ.2.1]
  rw [hEnd] at hCl
  have hAll := hProj.seq (hIf.seq hCl)
  refine ArrRuns.out (hAll.mono ?_) (by simp; rfl)
  have hcl : 6 * σ1 twP2 + 2 ≤ cb B 100 4 := by
    simp only [σ1, setR_same]
    exact Nat.le_trans (show 6 * pv + 2 ≤ 6 * B + 2 by omega)
      (Nat.le_trans (cb_lin 6 2 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide))))
  have hev : cb B ((Ex.add (.sub (.reg twP2) (.reg twA)) (.sub (.reg twA) (.reg twP2))).cc)
      ((Ex.add (.sub (.reg twP2) (.reg twA)) (.sub (.reg twA) (.reg twP2))).dd) ≤ cb B 500 4 :=
    Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
  have hl : 6 * B + 17 ≤ cb B 100 4 :=
    Nat.le_trans (cb_lin 6 17 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
  unfold cb at *; omega

private theorem twEmitTraceCell_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (σ : Regs NR) (p : Nat) (A : Arrs)
    (hG : HasTWG c σ) (hOwn : OwnerArr c (Ltw c) A)
    (hZ : σ twNP = 0 ∧ σ twP0 = 0 ∧ σ twP1 = 0 ∧ σ twP2 = 0 ∧
      σ twJ = 0 ∧ σ twJC = 0 ∧ σ twX1 = 0 ∧ σ rFL = 0 ∧
      σ rG1 = 0 ∧ σ rG2 = 0 ∧ σ rG3 = 0 ∧
      σ cwQ1 = 0 ∧ σ cwQ2 = 0 ∧ σ cwQ3 = 0 ∧ σ cwQ4 = 0 ∧ σ cwQ5 = 0)
    (hDW : σ twDW = 2 ^ (workBagAt c (σ twT)).length)
    (ht : σ twT < Ltw c) (ha' : σ twA < Dtw c) (hb' : σ twB < Dtw c)
    (hB : 200 * (Wtw c + STEPtw c + Dtw c + n + c.ancillas + (Ltw c + 1) * Mtw c * (Ltw c + 1) + 100) ≤ B) :
    ArrRuns (encodeQuantumCircuit c) twEmitTraceCell σ p A σ p A (cb B 125000 5)
      (E (Wtw c) (twTraceCellNG c (σ twT) (σ twA) (σ twB))) := by
  let w := encodeQuantumCircuit c
  let dW := 2 ^ (workBagAt c (σ twT)).length
  let scr := twTraceScr c (σ twT) + (σ twA * Dtw c + σ twB) * TSCRtw c
  have hdWle : dW ≤ Dtw c := Nat.pow_le_pow_right (by decide) (workBagAt_le_treewidth c ht)
  have hlb := tw_layout_bounds c
  have ⟨_, hScrLe, hTabLe, _, _⟩ := twTraceCell_bounds c ht ha' hb'
  have hOff := twCellOff_add_le c ha' hb'
  have hTScrDef : TSCRtw c = (Dtw c + 1) * Btw c + Dtw c * Ctw c := rfl
  have hAccEndLe : scr + dW * Btw c + Btw c ≤ twTabBase c (σ twT) := by
    have : (dW + 1) * Btw c ≤ (Dtw c + 1) * Btw c := Nat.mul_le_mul_right _ (by omega)
    have : dW * Btw c + Btw c = (dW + 1) * Btw c := by simp [Nat.add_mul]
    omega
  have hLoop := arrLoopE_spec (w := w) B twP0 twP1 (by decide) (by decide) (by decide)
    (.reg twDW) (by decide) twEmitTraceIter σ p A hG.clean hZ.2.1 hZ.2.2.1
    (by simp only [Ex.AllLe, hDW]; change dW ≤ B; omega)
    105000 4 (by decide)
    (fun _ => p) (fun _ => A)
    (fun a => E (Wtw c)
      (if projBits (outBagAt c (σ twT)) (workBagAt c (σ twT)) a == σ twA then
        addSubG (Btw c) false (scr + a * Btw c)
          (twGateBase c (σ twT) + twCellOff c a (replaceBits (outBagAt c (σ twT)) (workBagAt c (σ twT)) a (σ twB)))
          (scr + (a + 1) * Btw c) (scr + (Dtw c + 1) * Btw c + a * Ctw c)
       else
        CutwidthUniform.copyRegG (Btw c) (scr + a * Btw c) (scr + (a + 1) * Btw c)))
    rfl rfl
    (fun a ha => by
      simp only [Ex.eval, hDW] at ha
      let ρ := setR (setR σ twP0 a) twP1 (dW - a - 1)
      have hGρ : HasTWG c ρ := (hG.setR twP0 (by decide) a).setR twP1 (by decide) (dW - a - 1)
      have hIt := twEmitTraceIter_spec c B ρ p A hGρ hOwn
        ⟨by simp (disch := decide) only [ρ, setR_other, hZ.1],
         by simp (disch := decide) only [ρ, setR_other, hZ.2.2.2.1],
         by simp (disch := decide) only [ρ, setR_other, hZ.2.2.2.2.1],
         by simp (disch := decide) only [ρ, setR_other, hZ.2.2.2.2.2.1],
         by simp (disch := decide) only [ρ, setR_other, hZ.2.2.2.2.2.2.1],
         by simp (disch := decide) only [ρ, setR_other, hZ.2.2.2.2.2.2.2.1],
         by simp (disch := decide) only [ρ, setR_other, hZ.2.2.2.2.2.2.2.2.1],
         by simp (disch := decide) only [ρ, setR_other, hZ.2.2.2.2.2.2.2.2.2.1],
         by simp (disch := decide) only [ρ, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.1],
         by simp (disch := decide) only [ρ, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.1],
         by simp (disch := decide) only [ρ, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2.1],
         by simp (disch := decide) only [ρ, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
         by simp (disch := decide) only [ρ, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
         by simp (disch := decide) only [ρ, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]⟩
        (by simp (disch := decide) only [ρ, setR_other]; exact ht)
        (by simp (disch := decide) only [ρ, setR_other]; exact ha')
        (by simp (disch := decide) only [ρ, setR_other]; exact hb')
        (by simp (disch := decide) only [ρ, setR_other, setR_same]; exact ha) hB
      have hEvDW : Ex.eval σ (Ex.reg twDW) = dW := by simp [Ex.eval, hDW]; rfl
      rw [hEvDW]
      refine ArrRuns.out hIt ?_
      have hadd1 : scr + a * Btw c + Btw c = scr + (a + 1) * Btw c := by simp [Nat.add_mul]; omega
      simp (disch := decide) only [ρ, setR_other, setR_same]
      rw [show twTraceScr c (σ twT) + (σ twA * Dtw c + σ twB) * TSCRtw c = scr from rfl, hadd1])
  have hS1 := setE_spec (w := w) B rG1 (by decide) (eTwTraceAcc twDW) (by decide) σ p hG.clean
    ((twTraceAddr_allLe c B twDW σ hG ht ha' hb' (by rw [hDW]; exact hdWle) (by omega)).1)
    (by rw [hZ.2.2.2.2.2.2.2.2.1]; exact Nat.zero_le _)
  have hEv1 : (eTwTraceAcc twDW).eval σ = scr + dW * Btw c := by
    simp only [Ex.eval, eTwTraceAcc, eTwTraceCellScr, eTwTraceScr, eTwGateBase,
      eTwGateScr, eTwMergeBase, eTwStepBase, hDW,
      hG.hSTRIDE, hG.hCELLS, hG.hISCR, hG.hTBYTES, hG.hGSCR, hG.hTSCR, hG.hD, hG.hB]; rfl
  rw [hEv1] at hS1
  let σ1 := setR σ rG1 (scr + dW * Btw c)
  have hG1 : HasTWG c σ1 := hG.setR rG1 (by decide) _
  have hS2 := setE_spec (w := w) B rG2 (by decide) (.add (eTwTabBase twT) (eTwCellOff twA twB)) (by decide)
    σ1 p hG1.clean
    ((twTraceAddr_allLe c B twDW σ1 hG1
      (by simp (disch := decide) only [σ1, setR_other]; exact ht)
      (by simp (disch := decide) only [σ1, setR_other]; exact ha')
      (by simp (disch := decide) only [σ1, setR_other]; exact hb')
      (by simp (disch := decide) only [σ1, setR_other, hDW]; exact hdWle) (by omega)).2.2)
    (by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.1]; exact Nat.zero_le _)
  have hEv2 : (Ex.add (eTwTabBase twT) (eTwCellOff twA twB)).eval σ1 = twTabBase c (σ twT) + twCellOff c (σ twA) (σ twB) := by
    simp (disch := decide) only [Ex.eval, eTwTabBase, eTwCellOff, σ1, setR_other,
      hG.hSTRIDE, hG.hTBYTES, hG.hD, hG.hB]
    rw [← twTabBase_eq_sub c (σ twT)]; rfl
  rw [hEv2] at hS2
  let σ2 := setR σ1 rG2 (twTabBase c (σ twT) + twCellOff c (σ twA) (σ twB))
  have hG2 : HasTWG c σ2 := hG1.setR rG2 (by decide) _
  have hCp := cwEmitCopyReg_spec (w := w) B rG1 rG2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    σ2 p hG2.clean
    (by simp (disch := decide) only [σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2.1])
    (by simp (disch := decide) only [σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2.2.1])
    (by rw [hG2.hB]; have := hlb.2.2.2.2.2.2.1; have := hlb.2.2.2.2.2.2.2.2.2.2.2.2.1; omega)
    (by rw [hG2.hB, hG2.hW]; simp (disch := decide) only [σ2, σ1, setR_other, setR_same]; omega)
  have hC1 := clear_spec (w := w) rG1 σ2 p
  have hC2 := clear_spec (w := w) rG2 (setR σ2 rG1 0) p
  have hEnd : setR (setR σ2 rG1 0) rG2 0 = σ := by
    funext r
    by_cases h2 : r = rG2; · subst h2; simp [setR_same, hZ.2.2.2.2.2.2.2.2.2.1]
    by_cases h1 : r = rG1; · subst h1; simp [setR_other _ _ h2, setR_same, hZ.2.2.2.2.2.2.2.2.1]
    simp [σ2, σ1, setR_other _ _ h2, setR_other _ _ h1]
  have hTail := hS1.seq (hS2.seq (hCp.seq (hC1.seq hC2)))
  rw [hEnd] at hTail
  have hAll := hLoop.seq (ArrRuns.of_base A hTail)
  refine ArrRuns.out (hAll.mono ?_) ?_
  · have hl1 : cb B (105000 + (Ex.reg twDW).cc + 40) (4 + 1) ≤ cb B 106000 5 := cb_c (by decide)
    have hc1 : cb B ((eTwTraceAcc twDW).cc + 20) (max (eTwTraceAcc twDW).dd 1) ≤ cb B 600 5 :=
      Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
    have hc2 : cb B ((Ex.add (eTwTabBase twT) (eTwCellOff twA twB)).cc + 20)
        (max (Ex.add (eTwTabBase twT) (eTwCellOff twA twB)).dd 1) ≤ cb B 600 5 :=
      Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
    have hcp : cb B 8000 3 ≤ cb B 8000 5 := cb_d (by decide)
    have hcl : (6 * σ2 rG1 + 2) + (6 * (setR σ2 rG1 0) rG2 + 2) ≤ cb B 500 5 := by
      simp (disch := decide) only [σ2, σ1, setR_other, setR_same]
      exact Nat.le_trans (show (6 * (scr + dW * Btw c) + 2) + (6 * (twTabBase c (σ twT) + twCellOff c (σ twA) (σ twB)) + 2) ≤ 12 * B + 4 by omega)
        (Nat.le_trans (cb_lin 12 4 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide))))
    unfold cb at *; omega
  · rw [hG2.hW, hG2.hB]
    simp (disch := decide) only [Ex.eval, σ2, σ1, setR_other, setR_same, hDW, List.nil_append, List.append_nil,
      twTraceCellNG, E_append, E_flatMap]
    rfl

private theorem twEmitTraceStage_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (σ : Regs NR) (p : Nat) (A : Arrs)
    (hG : HasTWG c σ) (hOwn : OwnerArr c (Ltw c) A)
    (hZ : σ twNP = 0 ∧ σ twP0 = 0 ∧ σ twP1 = 0 ∧ σ twP2 = 0 ∧
      σ twDO = 0 ∧ σ twA = 0 ∧ σ twAC = 0 ∧ σ twB = 0 ∧ σ twBC = 0 ∧
      σ twJ = 0 ∧ σ twJC = 0 ∧ σ twX1 = 0 ∧ σ rFL = 0 ∧
      σ rG1 = 0 ∧ σ rG2 = 0 ∧ σ rG3 = 0 ∧
      σ cwQ1 = 0 ∧ σ cwQ2 = 0 ∧ σ cwQ3 = 0 ∧ σ cwQ4 = 0 ∧ σ cwQ5 = 0)
    (hDW : σ twDW = 2 ^ (workBagAt c (σ twT)).length)
    (ht : σ twT < Ltw c)
    (hB : 200 * (Wtw c + STEPtw c + Dtw c + n + c.ancillas + (Ltw c + 1) * Mtw c * (Ltw c + 1) + 100) ≤ B) :
    ArrRuns (encodeQuantumCircuit c) twEmitTraceStage σ p A (setR σ twDW 0) p A (cb B 150000 7)
      (E (Wtw c) (twTraceStageNG c (σ twT))) := by
  let w := encodeQuantumCircuit c
  let t := σ twT
  let dW := 2 ^ (workBagAt c t).length
  let dS' := 2 ^ (outBagAt c t).length
  have hdWle : dW ≤ Dtw c := Nat.pow_le_pow_right (by decide) (workBagAt_le_treewidth c ht)
  have hdSle : dS' ≤ Dtw c := Nat.pow_le_pow_right (by decide) (outBagAt_le_treewidth c ht)
  have hOutBit : ∀ u : Fin (n + c.ancillas), A 0 (twOwnerIdx c (t + 1) u.val t) = decide (u ∈ outBagAt c t) := fun u => by
    have h1 := hOwn.1 (t + 1) (by omega) u t ht
    have h2 : ownerAt c (t + 1) u = some t ↔ u ∈ outBagAt c t := by
      have hget : c.gates[t]? = some c.gates[t] := List.getElem?_eq_getElem ht
      simp only [ownerAt, outBagAt, hget, stepOwner, stepOutBag, List.mem_filter, List.mem_finRange, true_and]
      by_cases hp : stepOutPred c t (ownerAt c t) c.gates[t] u = true
      · simp only [stepOutPred, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hp
        simp [stepOutPred, hp.1, hp.2]
      · simp only [hp, Bool.false_eq_true, iff_false]
        by_cases hwp : stepWorkPred (ownerAt c t) c.gates[t] u = true
        · simp only [stepOutPred, hwp, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq, not_or] at hp
          simp [hwp, hp.1, hp.2]
        · simp only [hwp, Bool.false_eq_true, ↓reduceIte]
          intro hEq
          have := ownerAt_lt c t u t hEq
          omega
    rw [h1, decide_eq_decide.mpr h2]
  have hCnt := twCountOut_spec c B twX1 (by decide) (by decide) σ p A hG.clean hG.hM hG.hL
    ⟨hZ.2.2.2.2.2.2.2.2.2.1, hZ.2.2.2.2.2.2.2.2.2.2.1,
     hZ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hZ.2.2.2.2.2.2.2.2.2.2.2.1⟩
    ht hOutBit (by omega)
  let σ1 := setR σ twX1 (outBagAt c t).length
  have hG1 : HasTWG c σ1 := hG.setR twX1 (by decide) _
  have hPow := cwPow2_spec (w := w) B twX1 twDO (by decide) (by decide) (by decide) (by decide) (by decide)
    σ1 p hG1.clean
    (by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.1])
    (by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1])
    (by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2])
    (by simp only [σ1, setR_same]; exact Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (by change dS' ≤ B; omega))
    (by simp only [σ1, setR_same]; change dS' ≤ B; omega)
  have hClX := clear_spec (w := w) twX1 (setR σ1 twDO dS') p
  have hσ2eq : setR (setR σ1 twDO dS') twX1 0 = setR σ twDO dS' := by
    funext r
    by_cases hx : r = twX1; · subst hx; simp [setR_same, setR_other _ _ (by decide : twX1 ≠ twDO), hZ.2.2.2.2.2.2.2.2.2.2.2.1]
    by_cases hd : r = twDO; · subst hd; simp [setR_other _ _ hx, setR_same]
    simp [σ1, setR_other _ _ hx, setR_other _ _ hd]
  have hPowCl := hPow.seq hClX
  rw [hσ2eq] at hPowCl
  let σ2 := setR σ twDO dS'
  have hG2 : HasTWG c σ2 := hG.setR twDO (by decide) dS'
  have hLoop := arrLoopE_spec (w := w) B twA twAC (by decide) (by decide) (by decide)
    (.reg twDO) (by decide) (arrLoopE twB twBC (.reg twDO) twEmitTraceCell)
    σ2 p A hG2.clean
    (by simp (disch := decide) only [σ2, setR_other, hZ.2.2.2.2.2.1])
    (by simp (disch := decide) only [σ2, setR_other, hZ.2.2.2.2.2.2.1])
    (by simp only [Ex.AllLe, σ2, setR_same]; omega)
    130000 6 (by decide)
    (fun _ => p) (fun _ => A)
    (fun a' => E (Wtw c) ((List.range dS').flatMap fun b' => twTraceCellNG c t a' b'))
    rfl rfl
    (fun a' ha' => by
      simp only [Ex.eval, σ2, setR_same] at ha'
      let ρA := setR (setR σ2 twA a') twAC (dS' - a' - 1)
      have hGρA : HasTWG c ρA := (hG2.setR twA (by decide) a').setR twAC (by decide) (dS' - a' - 1)
      have hIn := arrLoopE_spec (w := w) B twB twBC (by decide) (by decide) (by decide)
        (.reg twDO) (by decide) twEmitTraceCell ρA p A hGρA.clean
        (by simp (disch := decide) only [ρA, σ2, setR_other, hZ.2.2.2.2.2.2.2.1])
        (by simp (disch := decide) only [ρA, σ2, setR_other, hZ.2.2.2.2.2.2.2.2.1])
        (by simp (disch := decide) only [Ex.AllLe, ρA, σ2, setR_other, setR_same]; omega)
        125000 5 (by decide)
        (fun _ => p) (fun _ => A)
        (fun b' => E (Wtw c) (twTraceCellNG c t a' b'))
        rfl rfl
        (fun b' hb' => by
          simp (disch := decide) only [Ex.eval, ρA, σ2, setR_other, setR_same] at hb'
          let ρB := setR (setR ρA twB b') twBC (dS' - b' - 1)
          have hGρB : HasTWG c ρB := (hGρA.setR twB (by decide) b').setR twBC (by decide) (dS' - b' - 1)
          have hCell := twEmitTraceCell_spec c B ρB p A hGρB hOwn
            ⟨by simp (disch := decide) only [ρB, ρA, σ2, setR_other, hZ.1],
             by simp (disch := decide) only [ρB, ρA, σ2, setR_other, hZ.2.1],
             by simp (disch := decide) only [ρB, ρA, σ2, setR_other, hZ.2.2.1],
             by simp (disch := decide) only [ρB, ρA, σ2, setR_other, hZ.2.2.2.1],
             by simp (disch := decide) only [ρB, ρA, σ2, setR_other, hZ.2.2.2.2.2.2.2.2.2.1],
             by simp (disch := decide) only [ρB, ρA, σ2, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.1],
             by simp (disch := decide) only [ρB, ρA, σ2, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.1],
             by simp (disch := decide) only [ρB, ρA, σ2, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2.1],
             by simp (disch := decide) only [ρB, ρA, σ2, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
             by simp (disch := decide) only [ρB, ρA, σ2, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
             by simp (disch := decide) only [ρB, ρA, σ2, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
             by simp (disch := decide) only [ρB, ρA, σ2, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
             by simp (disch := decide) only [ρB, ρA, σ2, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
             by simp (disch := decide) only [ρB, ρA, σ2, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
             by simp (disch := decide) only [ρB, ρA, σ2, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
             by simp (disch := decide) only [ρB, ρA, σ2, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]⟩
            (by simp (disch := decide) only [ρB, ρA, σ2, setR_other, hDW])
            (by simp (disch := decide) only [ρB, ρA, σ2, setR_other]; exact ht)
            (by simp (disch := decide) only [ρB, ρA, σ2, setR_other, setR_same]; omega)
            (by simp (disch := decide) only [ρB, ρA, σ2, setR_other, setR_same]; omega) hB
          have hEvDO : Ex.eval ρA (Ex.reg twDO) = dS' := by
            simp (disch := decide) only [Ex.eval, ρA, σ2, setR_other, setR_same]
          rw [hEvDO]
          refine ArrRuns.out hCell ?_
          simp (disch := decide) only [ρB, ρA, σ2, setR_other, setR_same]; rfl)
      have hEvDO2 : Ex.eval σ2 (Ex.reg twDO) = dS' := by simp [Ex.eval, σ2, setR_same]
      rw [hEvDO2]
      refine ArrRuns.out (hIn.mono (cb_c (c' := 130000) (by decide))) ?_
      simp (disch := decide) only [Ex.eval, ρA, σ2, setR_other, setR_same, E_flatMap])
  have hCDO := clear_spec (w := w) twDO σ2 p
  have hCDW := clear_spec (w := w) twDW (setR σ2 twDO 0) p
  have hEnd : setR (setR σ2 twDO 0) twDW 0 = setR σ twDW 0 := by
    funext r
    by_cases hdw : r = twDW; · subst hdw; simp [setR_same]
    by_cases hdo : r = twDO; · subst hdo; simp [setR_other _ _ hdw, setR_same, hZ.2.2.2.2.1]
    simp [σ2, setR_other _ _ hdw, setR_other _ _ hdo]
  have hClr := hCDO.seq hCDW
  rw [hEnd] at hClr
  have hAll := hCnt.seq ((ArrRuns.of_base A hPowCl).seq (hLoop.seq (ArrRuns.of_base A hClr)))
  refine ArrRuns.out (hAll.mono ?_) ?_
  · have h1 : cb B 2000 3 ≤ cb B 2000 7 := cb_d (by decide)
    have h2 : cb B 200 2 ≤ cb B 200 7 := cb_d (by decide)
    have h3 : cb B (130000 + (Ex.reg twDO).cc + 40) (6 + 1) ≤ cb B 131000 7 := cb_c (by decide)
    have hcl1 : 6 * (setR σ1 twDO dS') twX1 + 2 ≤ cb B 200 7 := by
      simp (disch := decide) only [σ1, setR_other, setR_same]
      have : (outBagAt c t).length ≤ dS' := Nat.le_of_lt Nat.lt_two_pow_self
      exact Nat.le_trans (show 6 * (outBagAt c t).length + 2 ≤ 6 * B + 2 by omega)
        (Nat.le_trans (cb_lin 6 2 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide))))
    have hcl2 : (6 * σ2 twDO + 2) + (6 * (setR σ2 twDO 0) twDW + 2) ≤ cb B 500 7 := by
      simp (disch := decide) only [σ2, setR_other, setR_same, hDW]
      exact Nat.le_trans (show (6 * dS' + 2) + (6 * dW + 2) ≤ 12 * B + 4 by omega)
        (Nat.le_trans (cb_lin 12 4 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide))))
    unfold cb at *; omega
  · simp (disch := decide) only [Ex.eval, σ2, setR_same, List.nil_append, List.append_nil, twTraceStageNG, E_flatMap, dS', t]

/-! ### 3j. Step Loop, Final Acceptance Readout, and Complete `treewidthEmitter` -/

def twEmitStep : ArrStmt NR :=
  .seq twEmitMergeStage (.seq twEmitGateStage twEmitTraceStage)

private theorem twEmitStep_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (σ : Regs NR) (p : Nat) (A : Arrs)
    (hG : HasTWG c σ) (hOwn : OwnerArr c (Ltw c) A)
    (hZ : σ twNP = 0 ∧ σ twP0 = 0 ∧ σ twP1 = 0 ∧ σ twP2 = 0 ∧
      σ twDW = 0 ∧ σ twDO = 0 ∧ σ twA = 0 ∧ σ twAC = 0 ∧ σ twB = 0 ∧ σ twBC = 0 ∧
      σ twJ = 0 ∧ σ twJC = 0 ∧ σ twX1 = 0 ∧ σ rFL = 0 ∧
      σ rG1 = 0 ∧ σ rG2 = 0 ∧ σ rG3 = 0 ∧
      σ cwQ1 = 0 ∧ σ cwQ2 = 0 ∧ σ cwQ3 = 0 ∧ σ cwQ4 = 0 ∧ σ cwQ5 = 0)
    (hp : p ≤ B) (ht : σ twT < Ltw c)
    (hB : 200 * (Wtw c + STEPtw c + Dtw c + n + c.ancillas +
      (Ltw c + 1) * Mtw c * (Ltw c + 1) + (encodeQuantumCircuit c).length + 100) ≤ B) :
    let w := encodeQuantumCircuit c
    ArrRuns w twEmitStep σ p A σ w.length A (cb B 1000000 7) (E (Wtw c) (twStepNG c (σ twT))) := by
  let w := encodeQuantumCircuit c
  let dW := 2 ^ (workBagAt c (σ twT)).length
  have hM := twEmitMergeStage_spec c B σ p A hG hOwn hZ hp ht hB
  let σ1 := setR σ twDW dW
  have hG1 : HasTWG c σ1 := hG.setR twDW (by decide) dW
  have hGSt := twEmitGateStage_spec c B σ1 w.length A hG1 hOwn
    ⟨by simp (disch := decide) only [σ1, setR_other, hZ.1],
     by simp (disch := decide) only [σ1, setR_other, hZ.2.1],
     by simp (disch := decide) only [σ1, setR_other, hZ.2.2.1],
     by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.1],
     by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.1],
     by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.1],
     by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.1],
     by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.2.1],
     by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.1],
     by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.1],
     by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.1],
     by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2.1],
     by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
     by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
     by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
     by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
     by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
     by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
     by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
     by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
     by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]⟩
    (by simp (disch := decide) only [σ1, setR_other, setR_same]; rfl)
    (by change (encodeQuantumCircuit c).length ≤ B; omega)
    (by simp (disch := decide) only [σ1, setR_other]; exact ht) hB
  have hTSt := twEmitTraceStage_spec c B σ1 w.length A hG1 hOwn
    ⟨by simp (disch := decide) only [σ1, setR_other, hZ.1],
     by simp (disch := decide) only [σ1, setR_other, hZ.2.1],
     by simp (disch := decide) only [σ1, setR_other, hZ.2.2.1],
     by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.1],
     by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.1],
     by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.1],
     by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.1],
     by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.2.1],
     by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.1],
     by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.1],
     by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.1],
     by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2.1],
     by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
     by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
     by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
     by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
     by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
     by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
     by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
     by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
     by simp (disch := decide) only [σ1, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]⟩
    (by simp (disch := decide) only [σ1, setR_other, setR_same]; rfl)
    (by simp (disch := decide) only [σ1, setR_other]; exact ht) (by omega)
  have hEnd : setR σ1 twDW 0 = σ := by
    rw [show σ1 = setR σ twDW dW from rfl, setR_setR, setR_of_eq _ twDW 0 hZ.2.2.2.2.1]
  rw [hEnd] at hTSt
  have hAll := hM.seq (hGSt.seq hTSt)
  refine ArrRuns.out (hAll.mono ?_) ?_
  · have h1 : cb B 500000 6 ≤ cb B 500000 7 := cb_d (by decide)
    have h2 : cb B 330000 5 ≤ cb B 330000 7 := cb_d (by decide)
    unfold cb at *; omega
  · simp (disch := decide) only [σ1, setR_other, twStepNG, E_append, List.append_assoc]

/-- Count `compHAt c (σ twA)` into `twB` (starts at 0), using `twT, twTC, twNP, twP0, twP1, twP2, cwQ1, cwQ4, rFL, rG1, rG2, rG3`. -/
private def twEmitCompH : ArrStmt NR :=
  arrLoopE twT twTC (.reg cwL)
    (.seq (.base twReadGate)
      (.seq
        (twTestBitEx 1 (.add (.mul (.reg twA) (.reg cwL)) (.reg twT))
          (.base (ifE (.add (.sub (.reg twNP) (.const 3)) (.sub (.const 3) (.reg twNP))) (.inc twB) .skip))
          (.base .skip))
        (.base (.seq (clear twNP) (.seq (clear twP0) (.seq (clear twP1) (clear twP2)))))))

private theorem twEmitCompH_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (σ : Regs NR) (p : Nat) (A : Arrs)
    (hG : HasTWG c σ) (hSub : SubtreeArr c (Ltw c) A)
    (hZ : σ twT = 0 ∧ σ twTC = 0 ∧ σ twB = 0 ∧
      σ twNP = 0 ∧ σ twP0 = 0 ∧ σ twP1 = 0 ∧ σ twP2 = 0 ∧
      σ rFL = 0 ∧ σ rG1 = 0 ∧ σ rG2 = 0 ∧ σ rG3 = 0 ∧
      σ cwQ1 = 0 ∧ σ cwQ4 = 0)
    (hp : p ≤ B) (hA : σ twA < Ltw c)
    (hB : 200 * (Wtw c + STEPtw c + Dtw c + n + c.ancillas +
      (Ltw c + 1) * Mtw c * (Ltw c + 1) + (Ltw c + 1) * (Ltw c + 1) + (encodeQuantumCircuit c).length + 100) ≤ B) :
    let w := encodeQuantumCircuit c
    ∃ p', p' ≤ B ∧
      ArrRuns w twEmitCompH σ p A (setR σ twB (compHAt c (σ twA))) p' A (cb B 10000 4) [] := by
  let w := encodeQuantumCircuit c
  let t0 := σ twA
  let prefH (k : Nat) : Nat := ((List.range k).filter fun s => inSubtree c t0 s && isHGateAt c s).length
  have hPref0 : prefH 0 = 0 := by simp [prefH]
  have hPrefL : prefH (Ltw c) = compHAt c t0 := by
    rw [compHAt_eq_inSubtree_count c t0 hA]
    have hsplit : List.range (Ltw c) = List.range (t0 + 1) ++ (List.range (Ltw c - (t0 + 1))).map (· + (t0 + 1)) := by
      have h1 : Ltw c = (t0 + 1) + (Ltw c - (t0 + 1)) := by omega
      calc List.range (Ltw c) = List.range ((t0 + 1) + (Ltw c - (t0 + 1))) := by rw [← h1]
        _ = List.range (t0 + 1) ++ (List.range (Ltw c - (t0 + 1))).map (fun k => (t0 + 1) + k) := List.range_add
        _ = List.range (t0 + 1) ++ (List.range (Ltw c - (t0 + 1))).map (· + (t0 + 1)) := by
          congr 1; apply List.map_congr_left; intro k _; exact Nat.add_comm _ _
    dsimp only [prefH]; rw [hsplit, List.filter_append, List.length_append]
    have hzero : (((List.range (Ltw c - (t0 + 1))).map (· + (t0 + 1))).filter fun s => inSubtree c t0 s && isHGateAt c s).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro s hs; obtain ⟨k, _, rfl⟩ := List.mem_map.mp hs; intro h
      simp only [Bool.and_eq_true] at h
      have := inSubtree_le c t0 (k + (t0 + 1)) h.1; omega
    omega
  have hLleSq : Ltw c ≤ (Ltw c + 1) * (Ltw c + 1) := Nat.le_trans (Nat.le_succ _) (Nat.le_mul_self _)
  -- Use explicit induction on whileDec twTC
  let St (k : Nat) : Regs NR := setR (setR (setR σ twT k) twTC (Ltw c - k)) twB (prefH k)
  let P (k : Nat) : Nat := if k = 0 then p else w.length
  have hPLe : ∀ k, P k ≤ B := fun k => by
    dsimp only [P]; split
    · exact hp
    · change (encodeQuantumCircuit c).length ≤ B; omega
  have hBody : ∀ k < Ltw c,
      ArrRuns w
        (.seq (.seq (.base twReadGate)
          (.seq
            (twTestBitEx 1 (.add (.mul (.reg twA) (.reg cwL)) (.reg twT))
              (.base (ifE (.add (.sub (.reg twNP) (.const 3)) (.sub (.const 3) (.reg twNP))) (.inc twB) .skip))
              (.base .skip))
            (.base (.seq (clear twNP) (.seq (clear twP0) (.seq (clear twP1) (clear twP2)))))))
          (.base (.inc twT)))
        (setR (St k) twTC (Ltw c - k - 1)) (P k) A (St (k + 1)) (P (k + 1)) A (cb B 9000 3) [] := by
    intro k hk
    let ρ := setR (St k) twTC (Ltw c - k - 1)
    have hGρ : HasTWG c ρ := (((hG.setR twT (by decide) k).setR twTC (by decide) (Ltw c - k)).setR twB (by decide) (prefH k)).setR twTC (by decide) (Ltw c - k - 1)
    have hρT : ρ twT = k := by simp (disch := decide) only [ρ, St, setR_other, setR_same]
    have hρA : ρ twA = t0 := by simp (disch := decide) only [ρ, St, setR_other]; rfl
    have hRead := ArrRuns.of_base A (twReadGate_spec c B ρ (P k) hGρ.clean
      ⟨by simp (disch := decide) only [ρ, St, setR_other, hZ.2.2.2.2.2.2.2.1],
       by simp (disch := decide) only [ρ, St, setR_other, hZ.2.2.2.2.2.2.2.2.1],
       by simp (disch := decide) only [ρ, St, setR_other, hZ.2.2.2.2.2.2.2.2.2.1],
       by simp (disch := decide) only [ρ, St, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.1],
       by simp (disch := decide) only [ρ, St, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.1],
       by simp (disch := decide) only [ρ, St, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.2]⟩
      ⟨by simp (disch := decide) only [ρ, St, setR_other, hZ.2.2.2.1],
       by simp (disch := decide) only [ρ, St, setR_other, hZ.2.2.2.2.1],
       by simp (disch := decide) only [ρ, St, setR_other, hZ.2.2.2.2.2.1],
       by simp (disch := decide) only [ρ, St, setR_other, hZ.2.2.2.2.2.2.1]⟩
      (hPLe k) (by rw [hρT]; exact hk) (by have : c.gates.length = Ltw c := rfl; omega))
    let e := gateEnc c.gates[k]
    let ρ1 := setR (setR (setR (setR ρ twNP e.1) twP0 e.2.1) twP1 e.2.2.1) twP2 e.2.2.2
    have hRead' : ArrRuns w (.base twReadGate) ρ (P k) A ρ1 w.length A (cb B 4500 3) [] := by
      have hge : ∀ i (hi : i < c.gates.length), i = k → gateEnc c.gates[i] = e := by rintro _ _ rfl; rfl
      have h1 : setR (setR (setR (setR ρ twNP (gateEnc (c.gates[ρ twT]'(by rw [hρT]; exact hk))).1)
          twP0 (gateEnc (c.gates[ρ twT]'(by rw [hρT]; exact hk))).2.1)
          twP1 (gateEnc (c.gates[ρ twT]'(by rw [hρT]; exact hk))).2.2.1)
          twP2 (gateEnc (c.gates[ρ twT]'(by rw [hρT]; exact hk))).2.2.2 = ρ1 := by
        dsimp only [ρ1]; rw [hge (ρ twT) (by rw [hρT]; exact hk) hρT]
      exact h1 ▸ hRead
    have hGρ1 : HasTWG c ρ1 := (((hGρ.setR twNP (by decide) _).setR twP0 (by decide) _).setR twP1 (by decide) _).setR twP2 (by decide) _
    have hAdd : (if inSubtree c t0 k && isHGateAt c k then 1 else 0) + prefH k = prefH (k + 1) := by
      dsimp only [prefH]; rw [List.range_succ, List.filter_append, List.length_append]
      cases h : (inSubtree c t0 k && isHGateAt c k) <;> simp [h] <;> omega
    let incVal := if inSubtree c t0 k && isHGateAt c k then 1 else 0
    let ρ2 := setR ρ1 twB (prefH k + incVal)
    have hIdxLe : t0 * Ltw c + k ≤ B := by
      have : t0 * Ltw c + k ≤ (Ltw c + 1) * (Ltw c + 1) := by
        have : t0 * Ltw c ≤ Ltw c * Ltw c := Nat.mul_le_mul_right _ (by omega)
        have : Ltw c * Ltw c + Ltw c ≤ (Ltw c + 1) * (Ltw c + 1) := by
          rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
        omega
      omega
    have hTest := twTestBitEx_spec (w := w) B (cb B 1000 3) 1 (.add (.mul (.reg twA) (.reg cwL)) (.reg twT)) (by decide)
      (.base (ifE (.add (.sub (.reg twNP) (.const 3)) (.sub (.const 3) (.reg twNP))) (.inc twB) .skip))
      (.base .skip) ρ1 ρ2 w.length w.length A A [] hGρ1.clean
      (by simp (disch := decide) only [ρ1, ρ, St, setR_other, hZ.2.2.2.2.2.2.2.2.2.2.2.1])
      (by simp only [Ex.AllLe, Ex.eval, hGρ1.hL]; simp (disch := decide) only [ρ1, setR_other, hρT, hρA]
          repeat (first | apply And.intro | omega))
      (by decide)
      (fun htBit => by
        have hSubT : inSubtree c t0 k = true := by
          simp only [Ex.eval, hGρ1.hL] at htBit; simp (disch := decide) only [ρ1, setR_other, hρT, hρA] at htBit
          rw [show t0 * Ltw c + k = twSubIdx c t0 k from rfl, hSub.1 t0 hA k hk] at htBit; exact htBit
        have hE1le : e.1 ≤ 3 := by dsimp [e]; cases c.gates[k] <;> simp [gateEnc]
        have hIf := ifE_spec (w := w) B (.add (.sub (.reg twNP) (.const 3)) (.sub (.const 3) (.reg twNP)))
          (.inc twB) .skip ρ1 ρ2 w.length w.length 1 []
          (hGρ1.clean rCF (by decide)) hGρ1.clean.tz (by decide) (by decide)
          (by simp only [Ex.AllLe, Ex.eval]; simp (disch := decide) only [ρ1, setR_other, setR_same]
              repeat (first | apply And.intro | omega))
          (fun hz => by
            simp only [Ex.eval] at hz; simp (disch := decide) only [ρ1, setR_other, setR_same] at hz
            have hIsH : isHGateAt c k = true := by
              unfold isHGateAt; rw [List.getElem?_eq_getElem hk]
              dsimp [e] at hz; generalize c.gates[k] = g at hz ⊢; cases g <;> simp [gateEnc] at hz ⊢
            have hInc : ρ2 = setR ρ1 twB (ρ1 twB + 1) := by
              have hρ1B : ρ1 twB = prefH k := by simp (disch := decide) only [ρ1, ρ, St, setR_other, setR_same]
              simp [ρ2, incVal, hSubT, hIsH, hρ1B]
            rw [hInc]; exact Runs.inc twB ρ1 w.length)
          (fun hnz => by
            simp only [Ex.eval] at hnz; simp (disch := decide) only [ρ1, setR_other, setR_same] at hnz
            have hNotH : isHGateAt c k = false := by
              unfold isHGateAt; rw [List.getElem?_eq_getElem hk]
              dsimp [e] at hnz; generalize c.gates[k] = g at hnz ⊢; cases g <;> simp [gateEnc] at hnz ⊢
            have hEq : ρ2 = ρ1 := by
              have hρ1B : ρ1 twB = prefH k := by simp (disch := decide) only [ρ1, ρ, St, setR_other, setR_same]
              simp only [ρ2, incVal, hSubT, hNotH, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
              exact setR_of_eq _ _ _ hρ1B
            rw [hEq]; exact (Runs.skip ρ1 w.length).mono (by decide))
        refine ArrRuns.of_base A (hIf.mono ?_)
        have hev : cb B ((Ex.add (.sub (.reg twNP) (.const 3)) (.sub (.const 3) (.reg twNP))).cc)
            ((Ex.add (.sub (.reg twNP) (.const 3)) (.sub (.const 3) (.reg twNP))).dd) ≤ cb B 500 3 :=
          Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
        have hl : 6 * B + 7 + 1 ≤ cb B 100 3 :=
          Nat.le_trans (cb_lin 6 8 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
        unfold cb at *; omega)
      (fun hfBit => by
        have hSubF : inSubtree c t0 k = false := by
          simp only [Ex.eval, hGρ1.hL] at hfBit; simp (disch := decide) only [ρ1, setR_other, hρT, hρA] at hfBit
          rw [show t0 * Ltw c + k = twSubIdx c t0 k from rfl, hSub.1 t0 hA k hk] at hfBit; exact hfBit
        have hEq : ρ2 = ρ1 := by
          have hρ1B : ρ1 twB = prefH k := by simp (disch := decide) only [ρ1, ρ, St, setR_other, setR_same]
          simp only [ρ2, incVal, hSubF, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          exact setR_of_eq _ _ _ hρ1B
        rw [hEq]; exact (ArrRuns.of_base A (Runs.skip ρ1 w.length)).mono (Nat.zero_le _))
    have hCN := clear_spec (w := w) twNP ρ2 w.length
    have hC0 := clear_spec (w := w) twP0 (setR ρ2 twNP 0) w.length
    have hC1 := clear_spec (w := w) twP1 (setR (setR ρ2 twNP 0) twP0 0) w.length
    have hC2 := clear_spec (w := w) twP2 (setR (setR (setR ρ2 twNP 0) twP0 0) twP1 0) w.length
    let ρ3 := setR (setR (setR (setR ρ2 twNP 0) twP0 0) twP1 0) twP2 0
    have hIncT := Runs.inc (w := w) twT ρ3 w.length
    have hEnd : setR ρ3 twT (ρ3 twT + 1) = St (k + 1) := by
      have hρ3T : ρ3 twT = k := by simp (disch := decide) only [ρ3, ρ2, ρ1, setR_other, hρT]
      rw [hρ3T]; funext r
      by_cases ht' : r = twT; · subst ht'; simp [St, setR_other _ _ (by decide : twT ≠ twB), setR_other _ _ (by decide : twT ≠ twTC), setR_same]
      by_cases hb' : r = twB; · subst hb'; simp (disch := decide) only [ρ3, ρ2, St, setR_other, setR_same]; omega
      by_cases htc : r = twTC; · subst htc; simp (disch := decide) only [ρ3, ρ2, ρ1, ρ, St, setR_other, setR_same]; omega
      by_cases h2 : r = twP2; · subst h2; simp (disch := decide) only [ρ3, St, setR_other, setR_same, hZ.2.2.2.2.2.2.1]
      by_cases h1 : r = twP1; · subst h1; simp (disch := decide) only [ρ3, St, setR_other, setR_same, hZ.2.2.2.2.2.1]
      by_cases h0 : r = twP0; · subst h0; simp (disch := decide) only [ρ3, St, setR_other, setR_same, hZ.2.2.2.2.1]
      by_cases hn : r = twNP; · subst hn; simp (disch := decide) only [ρ3, St, setR_other, setR_same, hZ.2.2.2.1]
      simp [ρ3, ρ2, ρ1, ρ, St, setR_other _ _ ht', setR_other _ _ hb', setR_other _ _ htc,
        setR_other _ _ h2, setR_other _ _ h1, setR_other _ _ h0, setR_other _ _ hn]
    have hPsucc : P (k + 1) = w.length := rfl
    rw [hEnd, ← hPsucc] at hIncT
    have hClrInc := ArrRuns.of_base A (hCN.seq (hC0.seq (hC1.seq hC2)))
    have hAll := (hRead'.seq (hTest.seq hClrInc)).seq (ArrRuns.of_base A hIncT)
    refine ArrRuns.out (hAll.mono ?_) (by simp)
    have hte : cb B 1000 2 ≤ cb B 1000 3 := cb_d (by decide)
    have heLe : e.1 ≤ 3 ∧ e.2.1 ≤ Mtw c ∧ e.2.2.1 ≤ Mtw c ∧ e.2.2.2 ≤ Mtw c := by
      dsimp [e]; cases c.gates[k] <;> simp [gateEnc, Mtw] <;> omega
    have hcl4 : (6 * ρ2 twNP + 2) + ((6 * (setR ρ2 twNP 0) twP0 + 2) +
        ((6 * (setR (setR ρ2 twNP 0) twP0 0) twP1 + 2) +
         (6 * (setR (setR (setR ρ2 twNP 0) twP0 0) twP1 0) twP2 + 2))) ≤ cb B 500 3 := by
      simp (disch := decide) only [ρ2, ρ1, setR_other, setR_same]
      have : Mtw c ≤ B := by unfold Mtw; omega
      exact Nat.le_trans (show (6 * e.1 + 2) + ((6 * e.2.1 + 2) + ((6 * e.2.2.1 + 2) + (6 * e.2.2.2 + 2))) ≤ 24 * B + 8 by omega)
        (Nat.le_trans (cb_lin 24 8 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide))))
    have h1le : 1 ≤ cb B 10 3 := Nat.le_trans (by decide) (le_cb B 10 3)
    unfold cb at *; omega
  have hS0 := setE_spec (w := w) B twTC (by decide) (.reg cwL) (by decide) σ p hG.clean
    (by simp [Ex.AllLe, hG.hL]; omega) (by rw [hZ.2.1]; exact Nat.zero_le _)
  have hSt0 : setR σ twTC ((Ex.reg cwL).eval σ) = St 0 := by
    simp only [Ex.eval, hG.hL, St, hPref0, Nat.sub_zero]
    rw [setR_of_eq _ twT 0 hZ.1, setR_of_eq _ twB 0 (by simp (disch := decide) only [setR_other, hZ.2.2.1])]
  rw [hSt0] at hS0
  have hLoop : ∀ k ≤ Ltw c,
      ArrRuns w (.whileDec twTC
        (.seq (.seq (.base twReadGate)
          (.seq
            (twTestBitEx 1 (.add (.mul (.reg twA) (.reg cwL)) (.reg twT))
              (.base (ifE (.add (.sub (.reg twNP) (.const 3)) (.sub (.const 3) (.reg twNP))) (.inc twB) .skip))
              (.base .skip))
            (.base (.seq (clear twNP) (.seq (clear twP0) (.seq (clear twP1) (clear twP2)))))))
          (.base (.inc twT))))
        (St (Ltw c - k)) (P (Ltw c - k)) A (St (Ltw c)) (P (Ltw c)) A (k * (cb B 9000 3 + 3) + 2) [] := by
    intro k
    induction k with
    | zero =>
      intro _; simp only [Nat.sub_zero, Nat.zero_mul, Nat.zero_add]
      exact ⟨2, Nat.le_refl _, .whileDecZ (by simp [St, setR_other _ _ (by decide : twTC ≠ twB), setR_same])⟩
    | succ k ih =>
      intro hk
      have hsub : Ltw c - (k + 1) < Ltw c := by omega
      have hsucc : Ltw c - (k + 1) + 1 = Ltw c - k := by omega
      have hTC : St (Ltw c - (k + 1)) twTC = k + 1 := by
        simp [St, setR_other _ _ (by decide : twTC ≠ twB), setR_same]; omega
      have hB' := hBody (Ltw c - (k + 1)) hsub
      rw [hsucc, show Ltw c - (Ltw c - (k + 1)) - 1 = k by omega] at hB'
      obtain ⟨c1, hc1, he1⟩ := hB'
      obtain ⟨c2, hc2, he2⟩ := ih (by omega)
      refine ⟨2 + c1 + 1 + c2, by simp [Nat.add_mul]; omega, ?_⟩
      simpa using ArrExec.whileDecS hTC he1 he2
  have hLoopFull := hLoop (Ltw c) (Nat.le_refl _)
  rw [Nat.sub_self] at hLoopFull
  have hClT := clear_spec (w := w) twT (St (Ltw c)) (P (Ltw c))
  have hEnd : setR (St (Ltw c)) twT 0 = setR σ twB (compHAt c t0) := by
    funext r
    by_cases ht' : r = twT; · subst ht'; simp [setR_same, setR_other _ _ (by decide : twT ≠ twB), hZ.1]
    by_cases hb' : r = twB; · subst hb'; simp [St, setR_other _ _ ht', setR_same, hPrefL]
    by_cases htc : r = twTC; · subst htc; simp [St, setR_other _ _ ht', setR_other _ _ hb', setR_same, hZ.2.1]
    simp [St, setR_other _ _ ht', setR_other _ _ hb', setR_other _ _ htc]
  rw [hEnd] at hClT
  have hAll := (ArrRuns.of_base A hS0).seq (hLoopFull.seq (ArrRuns.of_base A hClT))
  refine ⟨P (Ltw c), hPLe (Ltw c), ArrRuns.out (hAll.mono ?_) (by simp)⟩
  have h1 : cb B ((Ex.reg cwL).cc + 20) (max (Ex.reg cwL).dd 1) ≤ cb B 100 4 :=
    Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
  have h2 : Ltw c * (cb B 9000 3 + 3) + 2 ≤ cb B 9500 4 := by
    have : cb B 9000 3 + 3 ≤ cb B 9003 3 := by unfold cb; have : 1 ≤ (B + 1) ^ 3 := Nat.one_le_pow _ _ (by omega); omega
    have hmul : Ltw c * (cb B 9000 3 + 3) ≤ (B + 1) * cb B 9003 3 := Nat.mul_le_mul (by omega) this
    have hpow : (B + 1) * cb B 9003 3 = cb B 9003 4 := by unfold cb; rw [Nat.mul_left_comm, ← Nat.pow_succ']
    have h2' : 2 ≤ cb B 10 4 := Nat.le_trans (by decide) (le_cb B 10 4)
    unfold cb at *; omega
  have h3 : 6 * St (Ltw c) twT + 2 ≤ cb B 100 4 := by
    simp [St, setR_other _ _ (by decide : twT ≠ twB), setR_other _ _ (by decide : twT ≠ twTC), setR_same]
    exact Nat.le_trans (cb_lin 6 2 (by omega)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
  unfold cb at *; omega

private def twEmitFinalSomeBody1 : Stmt NR :=
  .seq (setE rG1 (.add (eTwTabBase twA) (.mul (.add (.reg cwD) (.const 1)) (.reg cwB))))
    (.seq (setE twP0 (.reg rG1))
      (.seq (setE rG2 (.reg cwFB))
        (.seq (setE twX1 (.add (.reg cwFB) (.reg cwB)))
          (.seq (cwEmitAddSub rFL rG1 twP0 rG2 twX1)
            (.seq (clear twP0) (.seq (clear twX1)
              (.seq (setE rG3 (.add (.add (.reg cwFB) (.reg cwB)) (.reg cwC)))
                (.seq (setE twX1 (.add (.reg rG3) (.reg cwB)))
                  (.seq (cwEmitAddSub rFL rG2 rG1 rG3 twX1)
                    (.seq (clear twX1) (.seq (clear rG1) (clear rG2))))))))))))

private def twEmitFinalSomeBody2 : Stmt NR :=
  .seq (setE rG1 (.add (.add (.reg rG3) (.reg cwB)) (.reg cwC)))
    (.seq (notM (.add (.reg rG1) (.add (.reg twB) (.const 1))))
      (.seq (setE rG2 (.add (.reg rG1) (.reg cwB)))
        (.seq (setE twX1 (.add (.reg rG2) (.reg cwB)))
          (.seq (.inc rFL)
            (.seq (cwEmitAddSub rFL rG3 rG1 rG2 twX1)
              (.seq (clear rFL) (.seq (clear twX1) (.seq (clear rG1) (.seq (clear rG3)
                (.seq (notM (.reg cwOUT))
                  (.seq (copyM (.add (.reg rG2) (.sub (.reg cwB) (.const 1))) (.reg cwOUT))
                    (clear rG2))))))))))))

private def twEmitFinalSomeBody : Stmt NR :=
  .seq twEmitFinalSomeBody1 twEmitFinalSomeBody2

private theorem twEmitFinalSomeBody1_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (σ : Regs NR) (p : Nat) (hG : HasTWG c σ)
    (hZ : σ twP0 = 0 ∧ σ twX1 = 0 ∧ σ rFL = 0 ∧ σ rG1 = 0 ∧ σ rG2 = 0 ∧ σ rG3 = 0 ∧
      σ cwQ2 = 0 ∧ σ cwQ3 = 0 ∧ σ cwQ4 = 0)
    (hA : σ twA < Ltw c)
    (hB : 200 * (Wtw c + STEPtw c + Dtw c + 100) ≤ B) :
    let w := encodeQuantumCircuit c
    let t_out := σ twA
    let r := twTabBase c t_out + twCellOff c 1 1
    Runs w twEmitFinalSomeBody1 σ p (setR σ rG3 (twT3Base c)) p (cb B 140000 3)
      (E (Wtw c)
        (addSubG (Btw c) false r r (twT2Base c) (twT2Carry c) ++
         addSubG (Btw c) false (twT2Base c) r (twT3Base c) (twT3Carry c))) := by
  let w := encodeQuantumCircuit c
  let t_out := σ twA
  let r := twTabBase c t_out + twCellOff c 1 1
  have hlb := tw_layout_bounds c
  have hStepLe : twStepBase c t_out + STEPtw c ≤ Wtw c := by
    have := twStepBase_le_finalBase c (t := t_out + 1) (by omega)
    rw [twStepBase_succ] at this
    have hsub : twStepBase c t_out + STEPtw c = twTabBase c t_out + TBYTEStw c := by
      unfold twTabBase twTraceScr twGateBase twGateScr twMergeBase twMergeScr STEPtw; omega
    omega
  have hTabSub : 2 + (t_out + 1) * STEPtw c = twStepBase c t_out + STEPtw c := by
    unfold twStepBase; rw [Nat.add_mul, Nat.one_mul]; omega
  have hTabEq : twTabBase c t_out = 2 + (t_out + 1) * STEPtw c - TBYTEStw c := twTabBase_eq_sub c t_out
  have hOff11 : twCellOff c 1 1 = (Dtw c + 1) * Btw c := by unfold twCellOff; rw [Nat.one_mul]
  have hRle : r + Btw c ≤ Wtw c := by
    have hCell11 : 1 * Dtw c + 1 + 1 ≤ CELLStw c ∨ (Dtw c = 1 ∧ 1 * Dtw c + 1 ≤ 2) := by
      by_cases hD : Dtw c = 1
      · right; exact ⟨hD, by omega⟩
      · left; unfold CELLStw; have : 2 ≤ Dtw c := by omega
        have : Dtw c * Dtw c ≥ 2 * Dtw c := Nat.mul_le_mul_right _ this
        omega
    have hTabLt : twTabBase c t_out + TBYTEStw c = twStepBase c t_out + STEPtw c := by
      unfold twTabBase twTraceScr twGateBase twGateScr twMergeBase twMergeScr STEPtw; omega
    have hFinLe : twTabBase c t_out + TBYTEStw c ≤ twFinalBase c := by
      have := twStepBase_le_finalBase c (t := t_out + 1) (by omega)
      rw [twStepBase_succ] at this; omega
    have hFinGap : twFinalBase c + 4 * Btw c + 3 * Ctw c < Wtw c := by
      unfold Wtw Atw OUTtw twDiffCarry twDiffBase twThrBase twT3Carry twT3Base twT2Carry twT2Base; omega
    rcases hCell11 with h1 | ⟨hD1, _⟩
    · have : (Dtw c + 1) * Btw c + Btw c ≤ TBYTEStw c := by
        unfold TBYTEStw; rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
      dsimp only [r]; rw [hOff11]; omega
    · dsimp only [r]; rw [hOff11, hD1]; omega
  have hFB := twFinalBase_lt_Wtw c
  have hT2 : twT2Base c = twFinalBase c := rfl
  have hT2C : twT2Carry c = twFinalBase c + Btw c := rfl
  have hT3 : twT3Base c = twFinalBase c + Btw c + Ctw c := rfl
  have hT3C : twT3Carry c = twFinalBase c + 2 * Btw c + Ctw c := by unfold twT3Carry twT3Base twT2Carry twT2Base; omega
  have hStPos : 1 ≤ STEPtw c := by unfold STEPtw; omega
  have htSt : t_out * STEPtw c ≤ Wtw c := by unfold twStepBase at hStepLe; omega
  have htle : t_out ≤ Wtw c := Nat.le_trans (Nat.le_mul_of_pos_right _ hStPos) htSt
  have hBle : Btw c ≤ STEPtw c := by have := hlb.2.2.2.2.2.2.1; unfold STEPtw; omega
  have hCle : Ctw c ≤ STEPtw c := by have := hlb.2.2.2.2.2.2.2.2.1; unfold STEPtw; omega
  have hCdef : Ctw c = 4 * Btw c + 1 := rfl
  have hDBle : (Dtw c + 1) * Btw c ≤ Wtw c := by
    have : twTabBase c t_out ≤ r := by omega
    rw [← hOff11]; omega
  have htA_eq : σ twA = t_out := rfl
  have hS1 := setE_spec (w := w) B rG1 (by decide)
    (.add (eTwTabBase twA) (.mul (.add (.reg cwD) (.const 1)) (.reg cwB))) (by decide) σ p hG.clean
    (by simp only [Ex.AllLe, Ex.eval, eTwTabBase, hG.hSTRIDE, hG.hTBYTES, hG.hD, hG.hB, htA_eq]
        repeat (first | apply And.intro | omega))
    (by rw [hZ.2.2.2.1]; exact Nat.zero_le _)
  have hEv1 : (Ex.add (eTwTabBase twA) (.mul (.add (.reg cwD) (.const 1)) (.reg cwB))).eval σ = r := by
    simp only [Ex.eval, eTwTabBase, hG.hSTRIDE, hG.hTBYTES, hG.hD, hG.hB, htA_eq]
    rw [← hTabEq, ← hOff11]
  rw [hEv1] at hS1
  let σ1 := setR σ rG1 r
  have hG1 : HasTWG c σ1 := hG.setR rG1 (by decide) r
  have hS2 := setE_spec (w := w) B twP0 (by decide) (.reg rG1) (by decide) σ1 p hG1.clean
    (by simp only [Ex.AllLe, σ1, setR_same]; omega)
    (by simp (disch := decide) only [σ1, setR_other, hZ.1]; exact Nat.zero_le _)
  rw [show (Ex.reg rG1).eval σ1 = r by simp [Ex.eval, σ1, setR_same]] at hS2
  let σ2 := setR σ1 twP0 r
  have hG2 : HasTWG c σ2 := hG1.setR twP0 (by decide) r
  have hS3 := setE_spec (w := w) B rG2 (by decide) (.reg cwFB) (by decide) σ2 p hG2.clean
    (by simp only [Ex.AllLe, hG2.hFB]; omega)
    (by simp (disch := decide) only [σ2, σ1, setR_other, hZ.2.2.2.2.1]; exact Nat.zero_le _)
  rw [show (Ex.reg cwFB).eval σ2 = twT2Base c by simp [Ex.eval, hG2.hFB, hT2]] at hS3
  let σ3 := setR σ2 rG2 (twT2Base c)
  have hG3 : HasTWG c σ3 := hG2.setR rG2 (by decide) _
  have hS4 := setE_spec (w := w) B twX1 (by decide) (.add (.reg cwFB) (.reg cwB)) (by decide) σ3 p hG3.clean
    (by simp only [Ex.AllLe, Ex.eval, hG3.hFB, hG3.hB]; repeat (first | apply And.intro | omega))
    (by simp (disch := decide) only [σ3, σ2, σ1, setR_other, hZ.2.1]; exact Nat.zero_le _)
  rw [show (Ex.add (.reg cwFB) (.reg cwB)).eval σ3 = twT2Carry c by simp [Ex.eval, hG3.hFB, hG3.hB, hT2C]] at hS4
  let σ4 := setR σ3 twX1 (twT2Carry c)
  have hG4 : HasTWG c σ4 := hG3.setR twX1 (by decide) _
  have hAdd1 := cwEmitAddSub_spec (w := w) B rFL rG1 twP0 rG2 twX1
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) σ4 p hG4.clean
    (by simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.1])
    (by simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.1])
    (by simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2])
    (by simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other, hZ.2.2.1]; omega)
    (by rw [hG4.hB]; omega)
    (by rw [hG4.hB, hG4.hW]; simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other, setR_same]; omega)
  have hCP0 := clear_spec (w := w) twP0 σ4 p
  have hCX1 := clear_spec (w := w) twX1 (setR σ4 twP0 0) p
  let σ5 := setR (setR σ4 twP0 0) twX1 0
  have hG5 : HasTWG c σ5 := (hG4.setR twP0 (by decide) 0).setR twX1 (by decide) 0
  have hS5 := setE_spec (w := w) B rG3 (by decide) (.add (.add (.reg cwFB) (.reg cwB)) (.reg cwC)) (by decide) σ5 p hG5.clean
    (by simp only [Ex.AllLe, Ex.eval, hG5.hFB, hG5.hB, hG5.hC]; repeat (first | apply And.intro | omega))
    (by simp (disch := decide) only [σ5, σ4, σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.1]; exact Nat.zero_le _)
  rw [show (Ex.add (.add (.reg cwFB) (.reg cwB)) (.reg cwC)).eval σ5 = twT3Base c by
    simp [Ex.eval, hG5.hFB, hG5.hB, hG5.hC, hT3]] at hS5
  let σ6 := setR σ5 rG3 (twT3Base c)
  have hG6 : HasTWG c σ6 := hG5.setR rG3 (by decide) _
  have hS6 := setE_spec (w := w) B twX1 (by decide) (.add (.reg rG3) (.reg cwB)) (by decide) σ6 p hG6.clean
    (by simp only [Ex.AllLe, Ex.eval, hG6.hB]; simp (disch := decide) only [σ6, setR_same]
        repeat (first | apply And.intro | omega))
    (by simp (disch := decide) only [σ6, σ5, setR_other, setR_same]; exact Nat.zero_le _)
  rw [show (Ex.add (.reg rG3) (.reg cwB)).eval σ6 = twT3Carry c by
    simp only [Ex.eval, hG6.hB]; simp (disch := decide) only [σ6, setR_same]; rw [hT3, hT3C]; omega] at hS6
  let σ7 := setR σ6 twX1 (twT3Carry c)
  have hG7 : HasTWG c σ7 := hG6.setR twX1 (by decide) _
  have hAdd2 := cwEmitAddSub_spec (w := w) B rFL rG2 rG1 rG3 twX1
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) σ7 p hG7.clean
    (by simp (disch := decide) only [σ7, σ6, σ5, σ4, σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.1])
    (by simp (disch := decide) only [σ7, σ6, σ5, σ4, σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.1])
    (by simp (disch := decide) only [σ7, σ6, σ5, σ4, σ3, σ2, σ1, setR_other, hZ.2.2.2.2.2.2.2.2])
    (by simp (disch := decide) only [σ7, σ6, σ5, σ4, σ3, σ2, σ1, setR_other, hZ.2.2.1]; omega)
    (by rw [hG7.hB]; omega)
    (by rw [hG7.hB, hG7.hW]; simp (disch := decide) only [σ7, σ6, σ5, σ4, σ3, σ2, σ1, setR_other, setR_same]; omega)
  have hCX2 := clear_spec (w := w) twX1 σ7 p
  have hCG1 := clear_spec (w := w) rG1 (setR σ7 twX1 0) p
  have hCG2 := clear_spec (w := w) rG2 (setR (setR σ7 twX1 0) rG1 0) p
  have hσ8_eq : setR (setR (setR σ7 twX1 0) rG1 0) rG2 0 = setR σ rG3 (twT3Base c) := by
    funext x
    by_cases h2 : x = rG2; · subst h2; simp (disch := decide) only [setR_other, setR_same, hZ.2.2.2.2.1]
    by_cases h1 : x = rG1; · subst h1; simp (disch := decide) only [setR_other _ _ h2, setR_other, setR_same, hZ.2.2.2.1]
    by_cases hx : x = twX1; · subst hx; simp (disch := decide) only [setR_other _ _ h2, setR_other _ _ h1, setR_other, setR_same, hZ.2.1]
    by_cases h3 : x = rG3; · subst h3; simp (disch := decide) only [σ7, σ6, setR_other, setR_same]
    by_cases hp0 : x = twP0; · subst hp0; simp (disch := decide) only [σ7, σ6, σ5, setR_other, setR_same, hZ.1]
    simp only [σ7, σ6, σ5, σ4, σ3, σ2, σ1, setR_other _ _ h2, setR_other _ _ h1, setR_other _ _ hx, setR_other _ _ h3, setR_other _ _ hp0]
  rw [hσ8_eq] at hCG2
  have hAll := hS1.seq (hS2.seq (hS3.seq (hS4.seq (hAdd1.seq (hCP0.seq (hCX1.seq
    (hS5.seq (hS6.seq (hAdd2.seq (hCX2.seq (hCG1.seq hCG2)))))))))))
  refine (hAll.mono ?_).out ?_
  · have hs : ∀ (e : Ex NR), e.cc + 20 ≤ 500 → max e.dd 1 ≤ 3 → cb B (e.cc + 20) (max e.dd 1) ≤ cb B 500 3 :=
      fun _ hc hd => Nat.le_trans (cb_c hc) (cb_d hd)
    have h1 := hs (.add (eTwTabBase twA) (.mul (.add (.reg cwD) (.const 1)) (.reg cwB))) (by decide) (by decide)
    have h2 := hs (.reg rG1) (by decide) (by decide)
    have h3 := hs (.reg cwFB) (by decide) (by decide)
    have h4 := hs (.add (.reg cwFB) (.reg cwB)) (by decide) (by decide)
    have h5 := hs (.add (.add (.reg cwFB) (.reg cwB)) (.reg cwC)) (by decide) (by decide)
    have h6 := hs (.add (.reg rG3) (.reg cwB)) (by decide) (by decide)
    have hcl : (6 * σ4 twP0 + 2) + (6 * (setR σ4 twP0 0) twX1 + 2) +
        (6 * σ7 twX1 + 2) + (6 * (setR σ7 twX1 0) rG1 + 2) + (6 * (setR (setR σ7 twX1 0) rG1 0) rG2 + 2) ≤ cb B 1000 3 := by
      simp (disch := decide) only [σ7, σ6, σ5, σ4, σ3, σ2, σ1, setR_other, setR_same]
      exact Nat.le_trans (show (6 * r + 2) + (6 * twT2Carry c + 2) +
          (6 * twT3Carry c + 2) + (6 * r + 2) + (6 * twT2Base c + 2) ≤ 30 * B + 10 by omega)
        (Nat.le_trans (cb_lin 30 10 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide))))
    unfold cb at *; omega
  · rw [hG4.hW, hG4.hB, hG7.hW, hG7.hB]
    have h4_1 : σ4 rFL = 0 := by simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other, hZ.2.2.1]
    have h4_2 : σ4 rG1 = r := by simp (disch := decide) only [σ4, σ3, σ2, σ1, setR_other, setR_same]
    have h4_3 : σ4 twP0 = r := by simp (disch := decide) only [σ4, σ3, σ2, setR_other, setR_same]
    have h4_4 : σ4 rG2 = twT2Base c := by simp (disch := decide) only [σ4, σ3, setR_other, setR_same]
    have h4_5 : σ4 twX1 = twT2Carry c := by simp (disch := decide) only [σ4, setR_same]
    have h7_1 : σ7 rFL = 0 := by simp (disch := decide) only [σ7, σ6, σ5, σ4, σ3, σ2, σ1, setR_other, hZ.2.2.1]
    have h7_2 : σ7 rG2 = twT2Base c := by simp (disch := decide) only [σ7, σ6, σ5, σ4, σ3, setR_other, setR_same]
    have h7_3 : σ7 rG1 = r := by simp (disch := decide) only [σ7, σ6, σ5, σ4, σ3, σ2, σ1, setR_other, setR_same]
    have h7_4 : σ7 rG3 = twT3Base c := by simp (disch := decide) only [σ7, σ6, setR_other, setR_same]
    have h7_5 : σ7 twX1 = twT3Carry c := by simp (disch := decide) only [σ7, setR_same]
    simp only [h4_1, h4_2, h4_3, h4_4, h4_5, h7_1, h7_2, h7_3, h7_4, h7_5,
      List.nil_append, List.append_nil, E_append]
    rfl

private theorem twEmitFinalSomeBody2_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (σ : Regs NR) (p : Nat) (hG : HasTWG c σ)
    (hZ : σ twP0 = 0 ∧ σ twX1 = 0 ∧ σ rFL = 0 ∧ σ rG1 = 0 ∧ σ rG2 = 0 ∧ σ rG3 = 0 ∧
      σ cwQ2 = 0 ∧ σ cwQ3 = 0 ∧ σ cwQ4 = 0)
    (hA : σ twA < Ltw c) (hBval : σ twB = compHAt c (σ twA))
    (hB : 200 * (Wtw c + STEPtw c + Dtw c + 100) ≤ B) :
    let w := encodeQuantumCircuit c
    let t_out := σ twA
    Runs w twEmitFinalSomeBody2 (setR σ rG3 (twT3Base c)) p σ p (cb B 80000 3)
      (E (Wtw c)
        (notG (twThrBase c + (compHAt c t_out + 1)) ++
         addSubG (Btw c) true (twT3Base c) (twThrBase c) (twDiffBase c) (twDiffCarry c) ++
         notG (OUTtw c) ++
         copyG (twDiffBase c + (Btw c - 1)) (OUTtw c))) := by
  let w := encodeQuantumCircuit c
  let t_out := σ twA
  have hlb := tw_layout_bounds c
  have hHle : compHAt c (σ twA) ≤ Htw c := compHAt_le_hCount c hA
  have hH1ltB : compHAt c (σ twA) + 1 < Btw c := by unfold Btw; omega
  have hFB := twFinalBase_lt_Wtw c
  have hT3 : twT3Base c = twFinalBase c + Btw c + Ctw c := rfl
  have hThr : twThrBase c = twFinalBase c + 2 * Btw c + 2 * Ctw c := by unfold twThrBase twT3Carry twT3Base twT2Carry twT2Base; omega
  have hDiff : twDiffBase c = twFinalBase c + 3 * Btw c + 2 * Ctw c := by unfold twDiffBase twThrBase twT3Carry twT3Base twT2Carry twT2Base; omega
  have hDiffC : twDiffCarry c = twFinalBase c + 4 * Btw c + 2 * Ctw c := by unfold twDiffCarry twDiffBase twThrBase twT3Carry twT3Base twT2Carry twT2Base; omega
  have hOUT : OUTtw c = twFinalBase c + 4 * Btw c + 3 * Ctw c := by unfold OUTtw twDiffCarry twDiffBase twThrBase twT3Carry twT3Base twT2Carry twT2Base; omega
  have hBle : Btw c ≤ STEPtw c := by have := hlb.2.2.2.2.2.2.1; unfold STEPtw; omega
  have hCle : Ctw c ≤ STEPtw c := by have := hlb.2.2.2.2.2.2.2.2.1; unfold STEPtw; omega
  let σ8 := setR σ rG3 (twT3Base c)
  have hG8 : HasTWG c σ8 := hG.setR rG3 (by decide) _
  have hS7 := setE_spec (w := w) B rG1 (by decide) (.add (.add (.reg rG3) (.reg cwB)) (.reg cwC)) (by decide) σ8 p hG8.clean
    (by simp only [Ex.AllLe, Ex.eval, hG8.hB, hG8.hC]
        simp (disch := decide) only [σ8, setR_same]
        repeat (first | apply And.intro | omega))
    (by simp (disch := decide) only [σ8, setR_other, hZ.2.2.2.1]; exact Nat.zero_le _)
  rw [show (Ex.add (.add (.reg rG3) (.reg cwB)) (.reg cwC)).eval σ8 = twThrBase c by
    simp only [Ex.eval, hG8.hB, hG8.hC]; simp (disch := decide) only [σ8, setR_same]
    rw [hT3, hThr]; omega] at hS7
  let σ9 := setR σ8 rG1 (twThrBase c)
  have hG9 : HasTWG c σ9 := hG8.setR rG1 (by decide) _
  have hNot1 := notM_spec (w := w) B (.add (.reg rG1) (.add (.reg twB) (.const 1))) (by decide) σ9 p hG9.clean
    (by simp only [Ex.AllLe, Ex.eval]; simp (disch := decide) only [σ9, σ8, setR_other, setR_same, hBval]
        repeat (first | apply And.intro | omega))
    (by rw [hG9.hW]; simp only [Ex.eval]
        simp (disch := decide) only [σ9, σ8, setR_other, setR_same, hBval]; omega)
  have hS8 := setE_spec (w := w) B rG2 (by decide) (.add (.reg rG1) (.reg cwB)) (by decide) σ9 p hG9.clean
    (by simp only [Ex.AllLe, Ex.eval, hG9.hB]; simp (disch := decide) only [σ9, setR_same]
        repeat (first | apply And.intro | omega))
    (by simp (disch := decide) only [σ9, σ8, setR_other, hZ.2.2.2.2.1]; exact Nat.zero_le _)
  rw [show (Ex.add (.reg rG1) (.reg cwB)).eval σ9 = twDiffBase c by
    simp only [Ex.eval, hG9.hB]; simp (disch := decide) only [σ9, setR_same]; rw [hThr, hDiff]; omega] at hS8
  let σ10 := setR σ9 rG2 (twDiffBase c)
  have hG10 : HasTWG c σ10 := hG9.setR rG2 (by decide) _
  have hS9 := setE_spec (w := w) B twX1 (by decide) (.add (.reg rG2) (.reg cwB)) (by decide) σ10 p hG10.clean
    (by simp only [Ex.AllLe, Ex.eval, hG10.hB]; simp (disch := decide) only [σ10, setR_same]
        repeat (first | apply And.intro | omega))
    (by simp (disch := decide) only [σ10, σ9, σ8, setR_other, hZ.2.1]; exact Nat.zero_le _)
  rw [show (Ex.add (.reg rG2) (.reg cwB)).eval σ10 = twDiffCarry c by
    simp only [Ex.eval, hG10.hB]; simp (disch := decide) only [σ10, setR_same]; rw [hDiff, hDiffC]; omega] at hS9
  let σ11 := setR σ10 twX1 (twDiffCarry c)
  have hG11 : HasTWG c σ11 := hG10.setR twX1 (by decide) _
  have hIncFL := Runs.inc (w := w) rFL σ11 p
  rw [show σ11 rFL + 1 = 1 by simp (disch := decide) only [σ11, σ10, σ9, σ8, setR_other, hZ.2.2.1]] at hIncFL
  let σ12 := setR σ11 rFL 1
  have hG12 : HasTWG c σ12 := hG11.setR rFL (by decide) 1
  have hAdd3 := cwEmitAddSub_spec (w := w) B rFL rG3 rG1 rG2 twX1
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) σ12 p hG12.clean
    (by simp (disch := decide) only [σ12, σ11, σ10, σ9, σ8, setR_other, hZ.2.2.2.2.2.2.1])
    (by simp (disch := decide) only [σ12, σ11, σ10, σ9, σ8, setR_other, hZ.2.2.2.2.2.2.2.1])
    (by simp (disch := decide) only [σ12, σ11, σ10, σ9, σ8, setR_other, hZ.2.2.2.2.2.2.2.2])
    (by simp (disch := decide) only [σ12, setR_same]; omega)
    (by rw [hG12.hB]; omega)
    (by rw [hG12.hB, hG12.hW]; simp (disch := decide) only [σ12, σ11, σ10, σ9, σ8, setR_other, setR_same]; omega)
  have hCFL := clear_spec (w := w) rFL σ12 p
  have hCX3 := clear_spec (w := w) twX1 (setR σ12 rFL 0) p
  have hCG1' := clear_spec (w := w) rG1 (setR (setR σ12 rFL 0) twX1 0) p
  have hCG3' := clear_spec (w := w) rG3 (setR (setR (setR σ12 rFL 0) twX1 0) rG1 0) p
  let σ13 := setR σ rG2 (twDiffBase c)
  have hσ13_eq : setR (setR (setR (setR σ12 rFL 0) twX1 0) rG1 0) rG3 0 = σ13 := by
    funext x
    by_cases h3 : x = rG3; · subst h3; simp (disch := decide) only [σ13, setR_other, setR_same, hZ.2.2.2.2.2.1]
    by_cases h1 : x = rG1; · subst h1; simp (disch := decide) only [σ13, setR_other _ _ h3, setR_other, setR_same, hZ.2.2.2.1]
    by_cases hx : x = twX1; · subst hx; simp (disch := decide) only [σ13, setR_other _ _ h3, setR_other _ _ h1, setR_other, setR_same, hZ.2.1]
    by_cases hf : x = rFL; · subst hf; simp (disch := decide) only [σ13, setR_other _ _ h3, setR_other _ _ h1, setR_other _ _ hx, setR_other, setR_same, hZ.2.2.1]
    by_cases h2 : x = rG2; · subst h2; simp (disch := decide) only [σ13, σ12, σ11, σ10, setR_other, setR_same]
    simp only [σ13, σ12, σ11, σ10, σ9, σ8, setR_other _ _ h3, setR_other _ _ h1, setR_other _ _ hx, setR_other _ _ hf, setR_other _ _ h2]
  rw [hσ13_eq] at hCG3'
  have hG13 : HasTWG c σ13 := hG.setR rG2 (by decide) _
  have hNot2 := notM_spec (w := w) B (.reg cwOUT) (by decide) σ13 p hG13.clean
    (by simp only [Ex.AllLe, hG13.hOUT]; omega)
    (by rw [hG13.hW]; simp only [Ex.eval, hG13.hOUT]; omega)
  have hCp := copyM_spec (w := w) B (.add (.reg rG2) (.sub (.reg cwB) (.const 1))) (.reg cwOUT)
    (by decide) (by decide) σ13 p hG13.clean
    (by simp only [Ex.AllLe, Ex.eval, hG13.hB]; simp (disch := decide) only [σ13, setR_same]
        repeat (first | apply And.intro | omega))
    (by simp only [Ex.AllLe, hG13.hOUT]; omega)
    (by rw [hG13.hW]; simp only [Ex.eval, hG13.hB, hG13.hOUT]
        simp (disch := decide) only [σ13, setR_same]; omega)
  have hCG2' := clear_spec (w := w) rG2 σ13 p
  have hEnd : setR σ13 rG2 0 = σ := by
    funext x
    by_cases h2 : x = rG2; · subst h2; simp [setR_same, hZ.2.2.2.2.1]
    simp only [σ13, setR_other _ _ h2]
  rw [hEnd] at hCG2'
  have hAll := hS7.seq (hNot1.seq (hS8.seq (hS9.seq (hIncFL.seq (hAdd3.seq
    (hCFL.seq (hCX3.seq (hCG1'.seq (hCG3'.seq (hNot2.seq (hCp.seq hCG2')))))))))))
  refine (hAll.mono ?_).out ?_
  · have hs : ∀ (e : Ex NR), e.cc + 20 ≤ 500 → max e.dd 1 ≤ 3 → cb B (e.cc + 20) (max e.dd 1) ≤ cb B 500 3 :=
      fun _ hc hd => Nat.le_trans (cb_c hc) (cb_d hd)
    have h7 := hs (.add (.add (.reg rG3) (.reg cwB)) (.reg cwC)) (by decide) (by decide)
    have h8 := hs (.add (.reg rG1) (.reg cwB)) (by decide) (by decide)
    have h9 := hs (.add (.reg rG2) (.reg cwB)) (by decide) (by decide)
    have hn1 : cb B 3000 2 ≤ cb B 3000 3 := cb_d (by decide)
    have hcp : cb B 6000 2 ≤ cb B 6000 3 := cb_d (by decide)
    have hcl : (6 * σ12 rFL + 2) + (6 * (setR σ12 rFL 0) twX1 + 2) +
        (6 * (setR (setR σ12 rFL 0) twX1 0) rG1 + 2) + (6 * (setR (setR (setR σ12 rFL 0) twX1 0) rG1 0) rG3 + 2) +
        (6 * σ13 rG2 + 2) + 1 ≤ cb B 1000 3 := by
      simp (disch := decide) only [σ13, σ12, σ11, σ10, σ9, σ8, setR_other, setR_same]
      exact Nat.le_trans (show (6 * 1 + 2) + (6 * twDiffCarry c + 2) +
          (6 * twThrBase c + 2) + (6 * twT3Base c + 2) +
          (6 * twDiffBase c + 2) + 1 ≤ 30 * B + 20 by omega)
        (Nat.le_trans (cb_lin 30 20 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide))))
    unfold cb at *; omega
  · rw [hG9.hW, hG12.hW, hG12.hB, hG13.hW]
    have h9_1 : σ9 rG1 = twThrBase c := by simp (disch := decide) only [σ9, setR_same]
    have h9_2 : σ9 twB = compHAt c t_out := by simp (disch := decide) only [σ9, σ8, setR_other, hBval]; rfl
    have h12_1 : σ12 rFL = 1 := by simp (disch := decide) only [σ12, setR_same]
    have h12_2 : σ12 rG3 = twT3Base c := by simp (disch := decide) only [σ12, σ11, σ10, σ9, σ8, setR_other, setR_same]
    have h12_3 : σ12 rG1 = twThrBase c := by simp (disch := decide) only [σ12, σ11, σ10, σ9, setR_other, setR_same]
    have h12_4 : σ12 rG2 = twDiffBase c := by simp (disch := decide) only [σ12, σ11, σ10, setR_other, setR_same]
    have h12_5 : σ12 twX1 = twDiffCarry c := by simp (disch := decide) only [σ12, σ11, setR_other, setR_same]
    have h13_2 : σ13 rG2 = twDiffBase c := by simp (disch := decide) only [σ13, setR_same]
    simp only [Ex.eval, h9_1, h9_2, h12_1, h12_2, h12_3, h12_4, h12_5, h13_2, hG13.hOUT, hG13.hB,
      List.nil_append, List.append_nil, E_append, List.append_assoc]
    rfl

private theorem twEmitFinalSomeBody_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (σ : Regs NR) (p : Nat) (hG : HasTWG c σ)
    (hZ : σ twP0 = 0 ∧ σ twX1 = 0 ∧ σ rFL = 0 ∧ σ rG1 = 0 ∧ σ rG2 = 0 ∧ σ rG3 = 0 ∧
      σ cwQ2 = 0 ∧ σ cwQ3 = 0 ∧ σ cwQ4 = 0)
    (hA : σ twA < Ltw c) (hBval : σ twB = compHAt c (σ twA))
    (hB : 200 * (Wtw c + STEPtw c + Dtw c + 100) ≤ B) :
    let w := encodeQuantumCircuit c
    let t_out := σ twA
    let r := twTabBase c t_out + twCellOff c 1 1
    Runs w twEmitFinalSomeBody σ p σ p (cb B 220000 3)
      (E (Wtw c)
        (addSubG (Btw c) false r r (twT2Base c) (twT2Carry c) ++
         addSubG (Btw c) false (twT2Base c) r (twT3Base c) (twT3Carry c) ++
         notG (twThrBase c + (compHAt c t_out + 1)) ++
         addSubG (Btw c) true (twT3Base c) (twThrBase c) (twDiffBase c) (twDiffCarry c) ++
         notG (OUTtw c) ++
         copyG (twDiffBase c + (Btw c - 1)) (OUTtw c))) := by
  have h1 := twEmitFinalSomeBody1_spec c B σ p hG hZ hA hB
  have h2 := twEmitFinalSomeBody2_spec c B σ p hG hZ hA hBval hB
  refine ((h1.seq h2).mono ?_).out ?_
  · unfold cb; omega
  · simp only [E_append, List.append_assoc]

def twEmitFinal : ArrStmt NR :=
  .seq (twLookupOwner cwL rOQ twA)
    (twIfEArr (.reg twA)
      (.base (ifE (.sub (.reg rANC) (.reg rOQ))
        (copyM (.add (.reg cwA) (.sub (.reg rOQ) (.reg rANC))) (.reg cwOUT))
        .skip))
      (.seq (.base (.dec twA))
        (.seq twEmitCompH
          (.seq (.base twEmitFinalSomeBody)
            (.base (.seq (clear twB) (clear twA)))))))

private theorem twEmitFinal_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (p : Nat) (A : Arrs)
    (hOwn : OwnerArr c (Ltw c) A) (hSub : SubtreeArr c (Ltw c) A)
    (hp : p ≤ B)
    (hB : 200 * (Wtw c + STEPtw c + Dtw c + n + c.ancillas +
      (Ltw c + 1) * Mtw c * (Ltw c + 1) + (Ltw c + 1) * (Ltw c + 1) + (encodeQuantumCircuit c).length + 100) ≤ B) :
    let w := encodeQuantumCircuit c
    ∃ p', p' ≤ B ∧
      ArrRuns w twEmitFinal (TWG c) p A (TWG c) p' A (cb B 260000 4) (E (Wtw c) (twFinalStageNG c)) := by
  let w := encodeQuantumCircuit c
  have hG : HasTWG c (TWG c) := HasTWG_TWG c
  have hlb := tw_layout_bounds c
  have hOQlt : c.output.val < Mtw c := c.output.isLt
  have hLleSq : Ltw c ≤ (Ltw c + 1) * (Ltw c + 1) := Nat.le_trans (Nat.le_succ _) (Nat.le_mul_self _)
  have hMdef : Mtw c = n + c.ancillas := rfl
  have hLook := twLookupOwner_spec c B (Ltw c) cwL rOQ twA (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (TWG c) p A hG.clean hOwn hG.hM hG.hL
    (TWG_hi c cwQ2 (by decide)) (TWG_hi c cwQ3 (by decide)) (TWG_hi c cwQ4 (by decide)) (TWG_hi c twA (by decide))
    (by rw [hG.hL]; exact Nat.le_refl _) (by rw [hG.hL]; exact Nat.le_refl _) (by rw [hG.hOQ]; exact hOQlt) (by omega)
  let ov := ownerEnc (ownerAt c (Ltw c) c.output)
  let σ1 := setR (TWG c) twA ov
  have hLook' : ArrRuns w (twLookupOwner cwL rOQ twA) (TWG c) p A σ1 p A (cb B 2000 3) [] := by
    have hEq : ownerAt c ((TWG c) cwL) ⟨(TWG c) rOQ, by rw [hG.hOQ]; exact hOQlt⟩ = ownerAt c (Ltw c) c.output := by
      rw [hG.hL]; exact congrArg (ownerAt c (Ltw c)) (Fin.ext hG.hOQ)
    simpa only [w, σ1, ov, hEq] using hLook
  have hG1 : HasTWG c σ1 := hG.setR twA (by decide) ov
  have hovLe : ov ≤ Ltw c := by
    cases ho : ownerAt c (Ltw c) c.output with
    | none => simp [ov, ownerEnc, ho]
    | some s =>
      have := ownerAt_lt c (Ltw c) c.output s ho
      simp only [ov, ownerEnc, ho]; omega
  cases ho : ownerAt c (Ltw c) c.output with
  | none =>
    have hov0 : ov = 0 := by simp [ov, ownerEnc, ho]
    have hσ1eq : σ1 = TWG c := by simp [σ1, hov0, setR_of_eq _ twA 0 (TWG_hi c twA (by decide))]
    have hIf := twIfEArr_spec (w := w) B (cb B 250000 4) (.reg twA)
      (.base (ifE (.sub (.reg rANC) (.reg rOQ))
        (copyM (.add (.reg cwA) (.sub (.reg rOQ) (.reg rANC))) (.reg cwOUT)) .skip))
      (.seq (.base (.dec twA))
        (.seq twEmitCompH (.seq (.base twEmitFinalSomeBody) (.base (.seq (clear twB) (clear twA))))))
      σ1 (TWG c) p p A A (E (Wtw c) (twFinalStageNG c)) hG1.clean (by decide)
      (by simp only [Ex.AllLe, σ1, setR_same]; omega)
      (by simp (disch := decide) only [σ1, setR_other, TWG_hi c cwQ1 (by decide)])
      (by simp (disch := decide) only [σ1, setR_other, TWG_hi c cwQ5 (by decide)])
      (TWG_hi c cwQ1 (by decide)) (TWG_hi c cwQ5 (by decide))
      (fun _ => by
        rw [hσ1eq]
        have hIfN := ifE_spec (w := w) B (.sub (.reg rANC) (.reg rOQ))
          (copyM (.add (.reg cwA) (.sub (.reg rOQ) (.reg rANC))) (.reg cwOUT)) .skip
          (TWG c) (TWG c) p p (cb B 6000 3) (E (Wtw c) (twFinalStageNG c))
          (hG.clean rCF (by decide)) hG.clean.tz (by decide) (by decide)
          (by simp only [Ex.AllLe, hG.hANC, hG.hOQ]; repeat (first | apply And.intro | omega))
          (fun hz => by
            simp only [Ex.eval, hG.hANC, hG.hOQ] at hz
            have hge : ¬(c.output.val < c.ancillas) := by omega
            have hCp := copyM_spec (w := w) B (.add (.reg cwA) (.sub (.reg rOQ) (.reg rANC))) (.reg cwOUT)
              (by decide) (by decide) (TWG c) p hG.clean
              (by simp only [Ex.AllLe, Ex.eval, hG.hA, hG.hOQ, hG.hANC]; repeat (first | apply And.intro | omega))
              (by simp only [Ex.AllLe, hG.hOUT]; omega)
              (by rw [hG.hW]; simp only [Ex.eval, hG.hA, hG.hOQ, hG.hANC, hG.hOUT]; omega)
            refine (hCp.mono (cb_d (by decide))).out ?_
            rw [hG.hW]; simp only [Ex.eval, hG.hA, hG.hOQ, hG.hANC, hG.hOUT, twFinalStageNG, ho, hge, ↓reduceIte])
          (fun hnz => by
            simp only [Ex.eval, hG.hANC, hG.hOQ] at hnz
            have hlt : c.output.val < c.ancillas := by omega
            refine ((Runs.skip (w := w) (TWG c) p).mono (Nat.zero_le _)).out ?_
            simp [twFinalStageNG, ho, hlt, E, encodeClassicalGates])
        refine ArrRuns.of_base A (hIfN.mono ?_)
        have h1 : cb B (Ex.sub (.reg rANC) (.reg rOQ)).cc (Ex.sub (.reg rANC) (.reg rOQ)).dd ≤ cb B 200 4 :=
          Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
        have h2 : 6 * B + 6 + 1 ≤ cb B 100 4 :=
          Nat.le_trans (cb_lin 6 7 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
        have h3 : cb B 6000 3 ≤ cb B 6000 4 := cb_d (by decide)
        unfold cb at *; omega)
      (fun hnz => by simp [Ex.eval, σ1, setR_same, hov0] at hnz)
    refine ⟨p, hp, ArrRuns.out ((hLook'.seq hIf).mono ?_) (by simp)⟩
    have h1 : cb B 2000 3 ≤ cb B 2000 4 := cb_d (by decide)
    have h2 : cb B (Ex.reg twA).cc (Ex.reg twA).dd ≤ cb B 100 4 :=
      Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
    have h3 : 6 * B + 6 + 1 + 10 ≤ cb B 100 4 :=
      Nat.le_trans (cb_lin 6 17 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
    unfold cb at *; omega
  | some t_out =>
    have ht_out : t_out < Ltw c := ownerAt_lt c (Ltw c) c.output t_out ho
    have hovS : ov = t_out + 1 := by simp [ov, ownerEnc, ho]
    let σ2 := setR (TWG c) twA t_out
    have hG2 : HasTWG c σ2 := hG.setR twA (by decide) t_out
    have hDec : Runs w (.dec twA) σ1 p σ2 p 2 [] := by
      have h := Runs.dec (w := w) twA σ1 p
      rw [show setR σ1 twA (σ1 twA - 1) = σ2 by simp [σ1, σ2, setR_same, hovS]] at h
      exact h
    obtain ⟨p', hp', hCH⟩ := twEmitCompH_spec c B σ2 p A hG2 hSub
      ⟨by simp (disch := decide) only [σ2, setR_other, TWG_hi c twT (by decide)],
       by simp (disch := decide) only [σ2, setR_other, TWG_hi c twTC (by decide)],
       by simp (disch := decide) only [σ2, setR_other, TWG_hi c twB (by decide)],
       by simp (disch := decide) only [σ2, setR_other, TWG_hi c twNP (by decide)],
       by simp (disch := decide) only [σ2, setR_other, TWG_hi c twP0 (by decide)],
       by simp (disch := decide) only [σ2, setR_other, TWG_hi c twP1 (by decide)],
       by simp (disch := decide) only [σ2, setR_other, TWG_hi c twP2 (by decide)],
       by simp (disch := decide) only [σ2, setR_other, TWG_hi c rFL (by decide)],
       by simp (disch := decide) only [σ2, setR_other, TWG_hi c rG1 (by decide)],
       by simp (disch := decide) only [σ2, setR_other, TWG_hi c rG2 (by decide)],
       by simp (disch := decide) only [σ2, setR_other, TWG_hi c rG3 (by decide)],
       by simp (disch := decide) only [σ2, setR_other, TWG_hi c cwQ1 (by decide)],
       by simp (disch := decide) only [σ2, setR_other, TWG_hi c cwQ4 (by decide)]⟩
      hp (by simp [σ2, setR_same]; exact ht_out) hB
    let σ3 := setR σ2 twB (compHAt c t_out)
    have hCH' : ArrRuns w twEmitCompH σ2 p A σ3 p' A (cb B 10000 4) [] := by
      simpa [σ3, σ2, setR_same] using hCH
    have hG3 : HasTWG c σ3 := hG2.setR twB (by decide) _
    have hBody := twEmitFinalSomeBody_spec c B σ3 p' hG3
      ⟨by simp (disch := decide) only [σ3, σ2, setR_other, TWG_hi c twP0 (by decide)],
       by simp (disch := decide) only [σ3, σ2, setR_other, TWG_hi c twX1 (by decide)],
       by simp (disch := decide) only [σ3, σ2, setR_other, TWG_hi c rFL (by decide)],
       by simp (disch := decide) only [σ3, σ2, setR_other, TWG_hi c rG1 (by decide)],
       by simp (disch := decide) only [σ3, σ2, setR_other, TWG_hi c rG2 (by decide)],
       by simp (disch := decide) only [σ3, σ2, setR_other, TWG_hi c rG3 (by decide)],
       by simp (disch := decide) only [σ3, σ2, setR_other, TWG_hi c cwQ2 (by decide)],
       by simp (disch := decide) only [σ3, σ2, setR_other, TWG_hi c cwQ3 (by decide)],
       by simp (disch := decide) only [σ3, σ2, setR_other, TWG_hi c cwQ4 (by decide)]⟩
      (by simp (disch := decide) only [σ3, σ2, setR_other, setR_same]; exact ht_out)
      (by simp (disch := decide) only [σ3, σ2, setR_other, setR_same]) (by omega)
    have hCB := clear_spec (w := w) twB σ3 p'
    have hCA := clear_spec (w := w) twA (setR σ3 twB 0) p'
    have hEnd : setR (setR σ3 twB 0) twA 0 = TWG c := by
      funext r
      by_cases ha : r = twA; · subst ha; simp [setR_same, TWG_hi c twA (by decide)]
      by_cases hb : r = twB; · subst hb; simp [setR_other _ _ ha, setR_same, TWG_hi c twB (by decide)]
      simp [σ3, σ2, setR_other _ _ ha, setR_other _ _ hb]
    have hClr := hCB.seq hCA
    rw [hEnd] at hClr
    have hIf := twIfEArr_spec (w := w) B (cb B 250000 4) (.reg twA)
      (.base (ifE (.sub (.reg rANC) (.reg rOQ))
        (copyM (.add (.reg cwA) (.sub (.reg rOQ) (.reg rANC))) (.reg cwOUT)) .skip))
      (.seq (.base (.dec twA))
        (.seq twEmitCompH (.seq (.base twEmitFinalSomeBody) (.base (.seq (clear twB) (clear twA))))))
      σ1 (TWG c) p p' A A (E (Wtw c) (twFinalStageNG c)) hG1.clean (by decide)
      (by simp only [Ex.AllLe, σ1, setR_same]; omega)
      (by simp (disch := decide) only [σ1, setR_other, TWG_hi c cwQ1 (by decide)])
      (by simp (disch := decide) only [σ1, setR_other, TWG_hi c cwQ5 (by decide)])
      (TWG_hi c cwQ1 (by decide)) (TWG_hi c cwQ5 (by decide))
      (fun hz => by simp [Ex.eval, σ1, setR_same, hovS] at hz)
      (fun _ => by
        have hSeq := (ArrRuns.of_base A hDec).seq (hCH'.seq ((ArrRuns.of_base A hBody).seq (ArrRuns.of_base A hClr)))
        refine ArrRuns.out (hSeq.mono ?_) ?_
        · have hb1 : cb B 220000 3 ≤ cb B 220000 4 := cb_d (by decide)
          have hcl : (6 * σ3 twB + 2) + (6 * (setR σ3 twB 0) twA + 2) + 2 ≤ cb B 500 4 := by
            simp (disch := decide) only [σ3, σ2, setR_other, setR_same]
            have hHle : compHAt c t_out ≤ Ltw c := by
              rw [compHAt_eq_inSubtree_count c t_out ht_out]
              exact Nat.le_trans (List.length_filter_le _ _) (by simp; omega)
            exact Nat.le_trans (show (6 * compHAt c t_out + 2) + (6 * t_out + 2) + 2 ≤ 12 * B + 6 by omega)
              (Nat.le_trans (cb_lin 12 6 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide))))
          unfold cb at *; omega
        · simp (disch := decide) only [σ3, σ2, setR_other, setR_same, List.nil_append, List.append_nil, twFinalStageNG, ho])
    refine ⟨p', hp', ArrRuns.out ((hLook'.seq hIf).mono ?_) (by simp)⟩
    have h1 : cb B 2000 3 ≤ cb B 2000 4 := cb_d (by decide)
    have h2 : cb B (Ex.reg twA).cc (Ex.reg twA).dd ≤ cb B 100 4 :=
      Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
    have h3 : 6 * B + 6 + 1 + 10 ≤ cb B 100 4 :=
      Nat.le_trans (cb_lin 6 17 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
    unfold cb at *; omega

private theorem twHeader_spec {n : Nat} (c : QuantumCircuit n) (B p : Nat)
    (hB : 20 * (Wtw c + 100) ≤ B) :
    Runs (encodeQuantumCircuit c) cwHeader (TWG c) p (TWG c) p (cb B 4000 2)
      (encodeHeader (Atw c) (OUTtw c)) := by
  have hG := HasTWG_TWG c
  have hlb := tw_layout_bounds c
  have h1 := emitN_spec (w := encodeQuantumCircuit c) B cwA (by decide) (by decide) (TWG c) p
    (hG.clean rEy (by decide)) (hG.clean rEq (by decide)) (hG.clean rEb (by decide)) (hG.clean rEt (by decide))
    (by rw [hG.hA]; omega)
  have h2 := Runs.emit (w := encodeQuantumCircuit c) .sep (TWG c) p
  have h3 := emitN_spec (w := encodeQuantumCircuit c) B cwOUT (by decide) (by decide) (TWG c) p
    (hG.clean rEy (by decide)) (hG.clean rEq (by decide)) (hG.clean rEb (by decide)) (hG.clean rEt (by decide))
    (by rw [hG.hOUT]; omega)
  have h4 := Runs.emit (w := encodeQuantumCircuit c) .sep (TWG c) p
  refine ((h1.seq (h2.seq (h3.seq h4))).mono ?_).out ?_
  · have h104 : cb B 104 1 ≤ cb B 104 2 := cb_d (by decide)
    have h2' : 2 ≤ cb B 2 2 := le_cb B 2 2
    unfold cb at *; omega
  · rw [hG.hA, hG.hOUT]; simp [encodeHeader]

/-- **The full P-uniform `BitArrayRM` emitter for `compileTreewidth`.** -/
def treewidthEmitter : ArrStmt NR :=
  .seq twSetup
    (.seq (.base cwHeader)
      (.seq (.base (notM (.const 1)))
        (.seq (arrLoopE twT twTC (.reg cwL) twEmitStep)
          twEmitFinal)))

/-- **FULL EMITTER SPECIFICATION.** `treewidthEmitter` computes
    `encodeClassicalCircuit (compileTreewidth c)` from `encodeQuantumCircuit c`
    in `O(B^8)` `BitArrayRM` steps. -/
theorem treewidthEmitter_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (hB : 200 * (Wtw c + STEPtw c + Dtw c + n + c.ancillas +
      (Ltw c + 1) * Mtw c * (Ltw c + 1) + (Ltw c + 1) * (Ltw c + 1) + (encodeQuantumCircuit c).length + 100) ≤ B) :
    let w := encodeQuantumCircuit c
    ∃ p' A', ArrRuns w treewidthEmitter (init0 n) w.length arrs0 (TWG c) p' A'
      (cb B 2000000 8) (encodeClassicalCircuit (compileTreewidth c)) := by
  let w := encodeQuantumCircuit c
  have hG := HasTWG_TWG c
  have hlb := tw_layout_bounds c
  have hLleSq : Ltw c ≤ (Ltw c + 1) * (Ltw c + 1) := Nat.le_trans (Nat.le_succ _) (Nat.le_mul_self _)
  obtain ⟨A', p1, hp1, hOwn, hSub, hSetup⟩ := twSetup_spec c B (by omega)
  have hHdr := ArrRuns.of_base A' (twHeader_spec c B p1 (by omega))
  have hNot1 := ArrRuns.of_base A' (notM_spec (w := w) B (.const 1) (by decide) (TWG c) p1 hG.clean
    (by simp [Ex.AllLe]; omega) (by rw [hG.hW]; simp [Ex.eval]; omega))
  let P (k : Nat) : Nat := if k = 0 then p1 else w.length
  have hPLe : ∀ k, P k ≤ B := fun k => by
    dsimp only [P]; split
    · exact hp1
    · change (encodeQuantumCircuit c).length ≤ B; omega
  have hSteps := arrLoopE_spec (w := w) B twT twTC (by decide) (by decide) (by decide)
    (.reg cwL) (by decide) twEmitStep (TWG c) p1 A' hG.clean
    (TWG_hi c twT (by decide)) (TWG_hi c twTC (by decide))
    (by simp [Ex.AllLe, hG.hL]; omega) 1000000 7 (by decide)
    P (fun _ => A') (fun t => E (Wtw c) (twStepNG c t)) rfl rfl
    (fun t ht => by
      simp only [Ex.eval, hG.hL] at ht
      let ρ := setR (setR (TWG c) twT t) twTC (Ltw c - t - 1)
      have hGρ : HasTWG c ρ := (hG.setR twT (by decide) t).setR twTC (by decide) (Ltw c - t - 1)
      have hSt := twEmitStep_spec c B ρ (P t) A' hGρ hOwn
        ⟨by simp (disch := decide) only [ρ, setR_other, TWG_hi c twNP (by decide)],
         by simp (disch := decide) only [ρ, setR_other, TWG_hi c twP0 (by decide)],
         by simp (disch := decide) only [ρ, setR_other, TWG_hi c twP1 (by decide)],
         by simp (disch := decide) only [ρ, setR_other, TWG_hi c twP2 (by decide)],
         by simp (disch := decide) only [ρ, setR_other, TWG_hi c twDW (by decide)],
         by simp (disch := decide) only [ρ, setR_other, TWG_hi c twDO (by decide)],
         by simp (disch := decide) only [ρ, setR_other, TWG_hi c twA (by decide)],
         by simp (disch := decide) only [ρ, setR_other, TWG_hi c twAC (by decide)],
         by simp (disch := decide) only [ρ, setR_other, TWG_hi c twB (by decide)],
         by simp (disch := decide) only [ρ, setR_other, TWG_hi c twBC (by decide)],
         by simp (disch := decide) only [ρ, setR_other, TWG_hi c twJ (by decide)],
         by simp (disch := decide) only [ρ, setR_other, TWG_hi c twJC (by decide)],
         by simp (disch := decide) only [ρ, setR_other, TWG_hi c twX1 (by decide)],
         by simp (disch := decide) only [ρ, setR_other, TWG_hi c rFL (by decide)],
         by simp (disch := decide) only [ρ, setR_other, TWG_hi c rG1 (by decide)],
         by simp (disch := decide) only [ρ, setR_other, TWG_hi c rG2 (by decide)],
         by simp (disch := decide) only [ρ, setR_other, TWG_hi c rG3 (by decide)],
         by simp (disch := decide) only [ρ, setR_other, TWG_hi c cwQ1 (by decide)],
         by simp (disch := decide) only [ρ, setR_other, TWG_hi c cwQ2 (by decide)],
         by simp (disch := decide) only [ρ, setR_other, TWG_hi c cwQ3 (by decide)],
         by simp (disch := decide) only [ρ, setR_other, TWG_hi c cwQ4 (by decide)],
         by simp (disch := decide) only [ρ, setR_other, TWG_hi c cwQ5 (by decide)]⟩
        (hPLe t) (by simp (disch := decide) only [ρ, setR_other, setR_same]; exact ht) (by omega)
      have hEvL : Ex.eval (TWG c) (Ex.reg cwL) = Ltw c := by simp [Ex.eval, hG.hL]
      rw [hEvL]
      have hPsucc : P (t + 1) = w.length := rfl
      rw [hPsucc]
      refine ArrRuns.out hSt ?_
      simp (disch := decide) only [ρ, setR_other, setR_same])
  obtain ⟨p', _, hFinal⟩ := twEmitFinal_spec c B (P (Ltw c)) A' hOwn hSub (hPLe (Ltw c)) hB
  rw [show Ex.eval (TWG c) (Ex.reg cwL) = Ltw c by simp [Ex.eval, hG.hL]] at hSteps
  have hAll := hSetup.seq (hHdr.seq (hNot1.seq (hSteps.seq hFinal)))
  refine ⟨p', A', ArrRuns.out (hAll.mono ?_) ?_⟩
  · have h1 : cb B 90000 5 ≤ cb B 90000 8 := cb_d (by decide)
    have h2 : cb B 4000 2 ≤ cb B 4000 8 := cb_d (by decide)
    have h3 : cb B 3000 2 ≤ cb B 3000 8 := cb_d (by decide)
    have h4 : cb B (1000000 + (Ex.reg cwL).cc + 40) (7 + 1) ≤ cb B 1001000 8 := cb_c (by decide)
    have h5 : cb B 260000 4 ≤ cb B 260000 8 := cb_d (by decide)
    unfold cb at *; omega
  · rw [hG.hW]
    simp only [Ex.eval, List.nil_append, encodeClassicalCircuit, compileTreewidth, compileTreewidthNG]
    change encodeHeader (Atw c) (OUTtw c) ++
        (E (Wtw c) (notG 1) ++
          (List.flatMap (fun t => E (Wtw c) (twStepNG c t)) (List.range (Ltw c)) ++
            E (Wtw c) (twFinalStageNG c))) =
      encodeHeader (Atw c) (OUTtw c) ++
        E (Wtw c) (notG 1 ++ (List.flatMap (twStepNG c) (List.range (Ltw c)) ++ twFinalStageNG c))
    rw [E_append, E_append, E_flatMap]

end TreewidthEmitter

/-! ## 4. Top-Level P-Uniformity & `UniformP` Inclusion -/

private theorem tw_poly_params (f : QuantumFamily)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hLog : LogTreewidth f) :
    PolyBounded (fun n => Wtw (f n)) ∧
    PolyBounded (fun n => STEPtw (f n)) ∧
    PolyBounded (fun n => Dtw (f n)) ∧
    PolyBounded (fun n => Mtw (f n)) := by
  have hSize := compileTreewidth_size_poly f hAnc hGates hLog
  have hA : PolyBounded (fun n => Atw (f n)) := hSize.1
  have hn : PolyBounded (fun n => n) :=
    PolyBounded.mono (fun n => by rw [Nat.pow_one]; omega) (PolyBounded.succ_pow 1)
  have hW : PolyBounded (fun n => Wtw (f n)) := PolyBounded.add hn hA
  have hD : PolyBounded (fun n => Dtw (f n)) := two_pow_logTreewidth_poly f hLog
  have hM : PolyBounded (fun n => Mtw (f n)) := PolyBounded.add hn hAnc
  have hH : PolyBounded (fun n => Htw (f n)) :=
    PolyBounded.mono (fun n => by
      have haux : ∀ {m : Nat} (gs : List (QGate m)), hCount gs ≤ gs.length := fun gs => by
        induction gs with
        | nil => simp [hCount]
        | cons g r ih => cases g <;> simp [hCount] <;> omega
      exact haux (f n).gates) hGates
  have hB : PolyBounded (fun n => Btw (f n)) := PolyBounded.add hH (PolyBounded.const 4)
  have hC : PolyBounded (fun n => Ctw (f n)) :=
    PolyBounded.add (PolyBounded.mul (PolyBounded.const 4) hB) (PolyBounded.const 1)
  have hK : PolyBounded (fun n => Ktw (f n)) :=
    PolyBounded.mono (fun n => by
      have h1 : treewidth (f n) ≤ cutwidth (f n) := treewidth_le_cutwidth (f n)
      have h2 : cutwidth (f n) ≤ n + (f n).ancillas := by
        unfold cutwidth
        have hfold : ∀ (l : List Nat) (acc : Nat), acc ≤ n + (f n).ancillas →
            l.foldl (fun a t => max a (workFrontier (f n) t).length) acc ≤ n + (f n).ancillas := by
          intro l; induction l with
          | nil => intro acc ha; exact ha
          | cons t ts ih =>
            intro acc ha; apply ih; refine Nat.max_le.mpr ⟨ha, ?_⟩
            have := List.length_filter_le (p := workPred (f n) t) (List.finRange (n + (f n).ancillas))
            simpa [workFrontier] using this
        exact hfold _ 0 (Nat.zero_le _)
      exact Nat.le_trans h1 h2) hM
  have hCELLS : PolyBounded (fun n => CELLStw (f n)) := PolyBounded.mul hD hD
  have hTBYTES : PolyBounded (fun n => TBYTEStw (f n)) := PolyBounded.mul hCELLS hB
  have hMULS : PolyBounded (fun n => MULStw (f n)) :=
    PolyBounded.add
      (PolyBounded.mul (PolyBounded.add (PolyBounded.mul (PolyBounded.const 2) hB) (PolyBounded.const 1)) hB)
      (PolyBounded.mul hB (PolyBounded.add (PolyBounded.mul (PolyBounded.const 4) hB) (PolyBounded.const 1)))
  have hMSCR : PolyBounded (fun n => MSCRtw (f n)) :=
    PolyBounded.add (PolyBounded.mul (PolyBounded.const 2) (PolyBounded.add hK (PolyBounded.const 1)))
      (PolyBounded.mul (PolyBounded.const 2) hMULS)
  have hGSCR : PolyBounded (fun n => GSCRtw (f n)) :=
    PolyBounded.add (PolyBounded.mul (PolyBounded.const 2) hB) (PolyBounded.mul (PolyBounded.const 3) hC)
  have hTSCR : PolyBounded (fun n => TSCRtw (f n)) :=
    PolyBounded.add (PolyBounded.mul (PolyBounded.add hD (PolyBounded.const 1)) hB) (PolyBounded.mul hD hC)
  have hStep : PolyBounded (fun n => STEPtw (f n)) :=
    PolyBounded.add (PolyBounded.add (PolyBounded.add (PolyBounded.add (PolyBounded.add
      (PolyBounded.mul hCELLS hMSCR) hTBYTES) (PolyBounded.mul hCELLS hGSCR)) hTBYTES)
      (PolyBounded.mul hCELLS hTSCR)) hTBYTES
  exact ⟨hW, hStep, hD, hM⟩

private theorem tw_poly_pow8 {g : Nat → Nat} (hg : PolyBounded g) :
    PolyBounded (fun n => g n ^ 8) := by
  have h4 := CliffordUniform.PolyBounded.pow4 hg
  exact PolyBounded.mono (fun n => by
    show g n ^ 8 ≤ g n ^ 4 * g n ^ 4
    rw [← Nat.pow_add]; exact Nat.le_refl _) (PolyBounded.mul h4 h4)

/-- **PROVED.** `compileTreewidth` preserves P-uniformity on every polynomial-size
    `LogTreewidth` quantum circuit family (with arbitrary Hadamard count, arbitrary
    Toffoli count, arbitrary stabilizer rank, and arbitrary cutwidth). -/
theorem compileTreewidth_pUniform (f : QuantumFamily) (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hLog : LogTreewidth f) :
    PUniformClassical (fun n => compileTreewidth (f n)) := by
  obtain ⟨hW, hStep, hD, hM⟩ := tw_poly_params f hAnc hGates hLog
  obtain ⟨Lb, hLb, hlen⟩ := RM.PolyTimeComputable.length_bound hU
  have hn : PolyBounded (fun n => n) :=
    PolyBounded.mono (fun n => by rw [Nat.pow_one]; omega) (PolyBounded.succ_pow 1)
  have hL1 : PolyBounded (fun n => Ltw (f n) + 1) := PolyBounded.add hGates (PolyBounded.const 1)
  let Bf : Nat → Nat := fun n =>
    200 * (Wtw (f n) + STEPtw (f n) + Dtw (f n) + n + (f n).ancillas +
      (Ltw (f n) + 1) * Mtw (f n) * (Ltw (f n) + 1) + (Ltw (f n) + 1) * (Ltw (f n) + 1) +
      Lb n + 100)
  have hBf : PolyBounded Bf :=
    PolyBounded.scale 200
      (PolyBounded.add
        (PolyBounded.add
          (PolyBounded.add
            (PolyBounded.add
              (PolyBounded.add
                (PolyBounded.add
                  (PolyBounded.add (PolyBounded.add hW hStep) hD)
                  hn)
                hAnc)
              (PolyBounded.mul (PolyBounded.mul hL1 hM) hL1))
            (PolyBounded.mul hL1 hL1))
          hLb)
        (PolyBounded.const 100))
  have hBf1 : PolyBounded (fun n => Bf n + 1) := PolyBounded.add hBf (PolyBounded.const 1)
  have hcost : PolyBounded (fun n => RM.cb (Bf n) 2000000 8) :=
    PolyBounded.mono (fun n => Nat.le_refl _) (PolyBounded.scale 2000000 (tw_poly_pow8 hBf1))
  unfold PUniformClassical
  refine BitArrayRM.arr_polyTime_compose hU treewidthEmitter
    (fun n => encodeClassicalCircuit (compileTreewidth (f n))) _ hcost ?_
  intro n
  obtain ⟨p', A', cost, hle, hexec⟩ :=
    treewidthEmitter_spec (f n) (Bf n) (by have := hlen n; dsimp only [Bf]; omega)
  exact ⟨TWG (f n), p', A', cost, hle, hexec⟩

/-- **PROVED (unconditional).** Every language decided by a P-uniform polynomial-size
    `LogTreewidth` quantum circuit family belongs to `UniformP`. -/
theorem treewidth_in_uniformP {L : Language} {f : QuantumFamily}
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hDec : DecidesQuantum f L)
    (hLog : LogTreewidth f) :
    UniformP L := by
  have hSize := compileTreewidth_size_poly f hAnc hGates hLog
  refine ⟨fun n => compileTreewidth (f n),
    compileTreewidth_pUniform f hU hAnc hGates hLog,
    hSize.1, hSize.2, ?_⟩
  intro x
  have hcorr := compileTreewidth_correct (f x.length) (Bits.ofList x)
  constructor
  · intro hL
    rw [hcorr]
    exact (TreewidthCore.treewidthSimAccept_iff_accepts (f x.length) (Bits.ofList x)).mpr ((hDec x).1 hL)
  · intro ha
    apply Classical.byContradiction
    intro hn
    have hf := TreewidthCore.treewidthSimAccept_false_of_rejects (f x.length) (Bits.ofList x) ((hDec x).2 hn)
    rw [hcorr, hf] at ha; cases ha

/-- **PROVED (composed with `normalizeConeTableau`).** Every language decided by a P-uniform
    polynomial-size quantum circuit family whose `normalizeConeTableau` normal form satisfies
    `LogTreewidth` belongs to `UniformP`. -/
theorem normalizeConeTableau_treewidth_in_uniformP {L : Language} {f : QuantumFamily}
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hDec : DecidesQuantum f L)
    (hLog : LogTreewidth (fun n => normalizeConeTableau (f n))) :
    UniformP L := by
  refine treewidth_in_uniformP
    (TableauToffoliUniform.normalizeConeTableau_pUniform f hU hAnc hGates)
    hAnc
    (PolyBounded.mono (fun n => TableauToffoliCore.normalizeConeTableau_gates_le (f n)) hGates)
    (TableauToffoliCore.normalizeConeTableau_decides hDec)
    hLog

/-! ## 5. Strict Quadruple-Separation Witness (`treewidthWitnessFamily`) -/

/-- `n + 2` parallel single-qubit Hadamard gates on wires `4, 5, ..., n + 5`. -/
def twPhaseGates (n : Nat) : List (QGate (n + (n + 6))) :=
  (List.finRange (n + 2)).map fun i => QGate.h ⟨4 + i.val, by omega⟩

/-- **Quadruple-separation witness family.**
    On `n + (n + 6)` qubits (`n + 6` ancillas):
    - Phase 1: `twPhaseGates n` (parallel `H` on wires `4 .. n + 5`)
    - Middle: `cutwidthWitnessBlock 0 1 2 (n + 2)` (exponential stabilizer rank on wires `0, 1, 2`)
    - Phase 3: `twPhaseGates n` (parallel `H` on wires `4 .. n + 5`, keeping all `n + 2` wires
      simultaneously live across the middle block, forcing cutwidth `≥ n + 2`)
    - Output: `[QGate.x 3]` on isolated output wire `3`.

    Because the `n + 4` connected components (`{0,1,2}`, `{3}`, and `{4+i}` for `i < n+2`)
    never interact, the contraction treewidth is at most `3` for every `n`, while the family
    simultaneously escapes `StabRank`, `Cutwidth`, `Matchgate`, and `SymSubspace`. -/
def treewidthWitnessFamily (n : Nat) : QuantumCircuit n where
  ancillas := n + 6
  gates :=
    twPhaseGates n ++
    cutwidthWitnessBlock (m := n + (n + 6)) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
      (by intro h; cases h) (by intro h; cases h) (n + 2) ++
    twPhaseGates n ++
    [QGate.x ⟨3, by omega⟩]
  output := ⟨3, by omega⟩

/-- Language decided by `treewidthWitnessFamily` (all-accept). -/
def treewidthWitnessLang : Language := fun _ => True

private theorem twPhaseGates_length (n : Nat) : (twPhaseGates n).length = n + 2 := by
  simp [twPhaseGates]

private theorem twMid_length (n : Nat) :
    (cutwidthWitnessBlock (m := n + (n + 6)) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
      (by intro h; cases h) (by intro h; cases h) (n + 2)).length = 3 * (n + 2) := by
  have hlen : ∀ (m : Nat) (a b c : Fin m) (ha : a ≠ c) (hb : b ≠ c) (k : Nat),
      (cutwidthWitnessBlock a b c ha hb k).length = 3 * k := by
    intro m a b c ha hb k
    induction k with
    | zero => rfl
    | succ k ih => simp [cutwidthWitnessBlock, ih]; omega
  exact hlen _ _ _ _ _ _ _

theorem treewidthWitnessFamily_gates_length (n : Nat) :
    (treewidthWitnessFamily n).gates.length = 5 * n + 11 := by
  simp only [treewidthWitnessFamily, List.length_append, List.length_singleton,
    twPhaseGates_length, twMid_length]
  omega

theorem treewidthWitnessFamily_poly :
    PolyBounded (fun n => (treewidthWitnessFamily n).ancillas) ∧
    PolyBounded (fun n => (treewidthWitnessFamily n).gates.length) := by
  constructor
  · exact ⟨6, 1, fun n => by
      change n + 6 ≤ 6 * (n + 1) ^ 1
      rw [Nat.pow_one]; omega⟩
  · exact ⟨11, 1, fun n => by
      dsimp only; rw [treewidthWitnessFamily_gates_length, Nat.pow_one]; omega⟩

/-! ### 5.1 Inside `LogTreewidth`: Constant Treewidth `≤ 3` -/

private def twWitnessComp (n : Nat) (w : Fin (n + (n + 6))) : Nat :=
  if w.val < 3 then 0 else w.val

private def twGateComp {n : Nat} (g : QGate (n + (n + 6))) : Nat :=
  match g with
  | .x t => twWitnessComp n t
  | .cnot _ t _ => twWitnessComp n t
  | .toffoli _ _ t _ _ => twWitnessComp n t
  | .h t => twWitnessComp n t

private theorem twMem_four {α : Type} {a b : α} {l1 l2 l3 : List α}
    (h : a ∈ l1 ++ l2 ++ l3 ++ [b]) :
    ((a ∈ l1 ∨ a ∈ l2) ∨ a ∈ l3) ∨ a = b := by
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · exact Or.inl (Or.inl (List.mem_append.mp h))
    · exact Or.inl (Or.inr h)
  · exact Or.inr (List.mem_singleton.mp h)

private theorem twWitness_gate_local (n : Nat) :
    ∀ g ∈ (treewidthWitnessFamily n).gates,
      ∀ w : Fin (n + (n + 6)), CutwidthCore.gateTouches w g = true →
        twWitnessComp n w = twGateComp g := by
  intro g hg w hw
  have hmid : ∀ (k : Nat) (g' : QGate (n + (n + 6))),
      g' ∈ cutwidthWitnessBlock (m := n + (n + 6)) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
        (by intro h; cases h) (by intro h; cases h) k →
      CutwidthCore.gateTouches w g' = true → twWitnessComp n w = twGateComp g' := by
    intro k
    induction k with
    | zero => intro _ h; cases h
    | succ k ih =>
      intro g' hg' hw'
      simp only [cutwidthWitnessBlock, List.mem_cons] at hg'
      rcases hg' with rfl | rfl | rfl | hg'
      · simp only [CutwidthCore.gateTouches, decide_eq_true_eq] at hw'
        subst hw'; rfl
      · simp only [CutwidthCore.gateTouches, decide_eq_true_eq] at hw'
        subst hw'; rfl
      · simp only [CutwidthCore.gateTouches, Bool.or_eq_true, decide_eq_true_eq] at hw'
        rcases hw' with (rfl | rfl) | rfl <;> rfl
      · exact ih g' hg' hw'
  have hg' : g ∈ twPhaseGates n ++
      cutwidthWitnessBlock (m := n + (n + 6)) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
        (by intro h; cases h) (by intro h; cases h) (n + 2) ++
      twPhaseGates n ++ [QGate.x ⟨3, by omega⟩] := hg
  rcases twMem_four hg' with ((h | h) | h) | rfl
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
    simp only [CutwidthCore.gateTouches, decide_eq_true_eq] at hw; subst hw; rfl
  · exact hmid (n + 2) g h hw
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
    simp only [CutwidthCore.gateTouches, decide_eq_true_eq] at hw; subst hw; rfl
  · simp only [CutwidthCore.gateTouches, decide_eq_true_eq] at hw; subst hw; rfl

private theorem twWitness_owner_comp (n : Nat) :
    ∀ t (w1 w2 : Fin (n + (n + 6))) (s : Nat),
      ownerAt (treewidthWitnessFamily n) t w1 = some s →
      ownerAt (treewidthWitnessFamily n) t w2 = some s →
      twWitnessComp n w1 = twWitnessComp n w2 := by
  intro t
  induction t with
  | zero => intro _ _ _ h1; simp [ownerAt] at h1
  | succ t ih =>
    intro w1 w2 s h1 h2
    simp only [ownerAt] at h1 h2
    cases hg : (treewidthWitnessFamily n).gates[t]? with
    | none => simp [hg] at h1 h2; exact ih w1 w2 s h1 h2
    | some g =>
      simp only [hg] at h1 h2
      have hgMem : g ∈ (treewidthWitnessFamily n).gates := List.mem_of_getElem? hg
      have hloc := twWitness_gate_local n g hgMem
      have hstep : ∀ w, stepOwner (treewidthWitnessFamily n) t (ownerAt (treewidthWitnessFamily n) t) g w = some s →
          (s = t ∧ twWitnessComp n w = twGateComp g) ∨
          (s ≠ t ∧ ownerAt (treewidthWitnessFamily n) t w = some s) := by
        intro w hw
        unfold stepOwner at hw
        by_cases hwp : stepWorkPred (ownerAt (treewidthWitnessFamily n) t) g w = true
        · simp only [hwp, ↓reduceIte] at hw
          split at hw
          · cases hw
            left; refine ⟨rfl, ?_⟩
            unfold stepWorkPred at hwp
            rcases Bool.or_eq_true _ _ |>.mp hwp with htouch | hpar
            · exact hloc w htouch
            · cases ho : ownerAt (treewidthWitnessFamily n) t w with
              | none => simp [ho] at hpar
              | some p =>
                simp only [ho] at hpar
                obtain ⟨u, htu, hou⟩ := (mem_stepParents_iff _ g p).mp (List.elem_iff.mp hpar)
                exact (ih w u p ho hou).trans (hloc u htu)
          · cases hw
        · simp only [Bool.not_eq_true] at hwp
          simp only [hwp, Bool.false_eq_true, ↓reduceIte] at hw
          have hlt := ownerAt_lt (treewidthWitnessFamily n) t w s hw
          exact Or.inr ⟨by omega, hw⟩
      rcases hstep w1 h1 with ⟨rfl, hc1⟩ | ⟨hne1, ho1⟩
      · rcases hstep w2 h2 with ⟨_, hc2⟩ | ⟨hne2, _⟩
        · exact hc1.trans hc2.symm
        · exact False.elim (hne2 rfl)
      · rcases hstep w2 h2 with ⟨rfl, _⟩ | ⟨_, ho2⟩
        · exact False.elim (hne1 rfl)
        · exact ih w1 w2 s ho1 ho2

/-- **Constant treewidth bound:** `treewidth (treewidthWitnessFamily n) ≤ 3` for every `n`. -/
theorem treewidthWitnessFamily_treewidth_le (n : Nat) :
    treewidth (treewidthWitnessFamily n) ≤ 3 := by
  apply treewidth_le_of_forall
  intro t _
  unfold workBagAt
  cases hg : (treewidthWitnessFamily n).gates[t]? with
  | none => simp
  | some g =>
    have hgMem : g ∈ (treewidthWitnessFamily n).gates := List.mem_of_getElem? hg
    have hloc := twWitness_gate_local n g hgMem
    have hcomp : ∀ w ∈ stepWorkBag (ownerAt (treewidthWitnessFamily n) t) g,
        twWitnessComp n w = twGateComp g := by
      intro w hw
      simp only [stepWorkBag, List.mem_filter] at hw
      have hwp := hw.2
      unfold stepWorkPred at hwp
      rcases Bool.or_eq_true _ _ |>.mp hwp with htouch | hpar
      · exact hloc w htouch
      · cases ho : ownerAt (treewidthWitnessFamily n) t w with
        | none => simp [ho] at hpar
        | some p =>
          simp only [ho] at hpar
          obtain ⟨u, htu, hou⟩ := (mem_stepParents_iff _ g p).mp (List.elem_iff.mp hpar)
          exact (twWitness_owner_comp n t w u p ho hou).trans (hloc u htu)
    have hnd : (stepWorkBag (ownerAt (treewidthWitnessFamily n) t) g).Nodup :=
      (List.nodup_finRange _).filter _
    by_cases h0 : twGateComp g = 0
    · let S : List (Fin (n + (treewidthWitnessFamily n).ancillas)) :=
        [⟨0, by dsimp [treewidthWitnessFamily]; omega⟩,
         ⟨1, by dsimp [treewidthWitnessFamily]; omega⟩,
         ⟨2, by dsimp [treewidthWitnessFamily]; omega⟩]
      have hsub : ∀ w ∈ stepWorkBag (ownerAt (treewidthWitnessFamily n) t) g, w ∈ S := by
        intro w hw
        have hc := (hcomp w hw).trans h0
        unfold twWitnessComp at hc
        by_cases hlt : w.val < 3
        · have : w.val = 0 ∨ w.val = 1 ∨ w.val = 2 := by omega
          rcases this with h | h | h
          · simp only [S, List.mem_cons, Fin.ext_iff]; left; exact h
          · simp only [S, List.mem_cons, Fin.ext_iff]; right; left; exact h
          · simp only [S, List.mem_cons, Fin.ext_iff]; right; right; left; exact h
        · simp [hlt] at hc; omega
      exact List.Nodup.length_le_of_subset hnd hsub
    · have hge : twGateComp g < n + (treewidthWitnessFamily n).ancillas := by
        have hlt_u : ∀ u : Fin (n + (n + 6)), twWitnessComp n u < n + (n + 6) := fun u => by
          unfold twWitnessComp; split <;> have := u.isLt <;> omega
        cases g with
        | x u | cnot _ u _ | toffoli _ _ u _ _ | h u => exact hlt_u u
      let S : List (Fin (n + (treewidthWitnessFamily n).ancillas)) := [⟨twGateComp g, hge⟩]
      have hsub : ∀ w ∈ stepWorkBag (ownerAt (treewidthWitnessFamily n) t) g, w ∈ S := by
        intro w hw
        have hc := hcomp w hw
        unfold twWitnessComp at hc
        by_cases hlt : w.val < 3
        · simp [hlt] at hc; exact False.elim (h0 hc.symm)
        · simp only [hlt, ↓reduceIte] at hc
          simp only [S, List.mem_singleton, Fin.ext_iff]
          exact hc
      exact Nat.le_trans (List.Nodup.length_le_of_subset hnd hsub) (by simp [S])

theorem treewidthWitnessFamily_logTreewidth : LogTreewidth treewidthWitnessFamily :=
  ⟨0, 3, fun n => by simpa using treewidthWitnessFamily_treewidth_le n⟩

/-! ### 5.2 Correctness: Decides `treewidthWitnessLang` with Probability 1 -/

private theorem twPhase_preserves_wire3 (n : Nat) (z : Fin (n + (n + 6)) → Option Bool)
    (st : QState (n + (n + 6))) (hs : ZKnownSound z st) (hz3 : z ⟨3, by omega⟩ = some false) :
    ∃ z', ZKnownSound z' (evalQGates (twPhaseGates n) st) ∧ z' ⟨3, by omega⟩ = some false := by
  have haux : ∀ (l : List (Fin (n + 2))) (z0 : Fin (n + (n + 6)) → Option Bool) (st0 : QState (n + (n + 6))),
      ZKnownSound z0 st0 → z0 ⟨3, by omega⟩ = some false →
      ∃ z', ZKnownSound z' (evalQGates (l.map fun i => QGate.h ⟨4 + i.val, by omega⟩) st0) ∧
        z' ⟨3, by omega⟩ = some false := by
    intro l
    induction l with
    | nil => intro z0 st0 hs0 hz0; exact ⟨z0, hs0, hz0⟩
    | cons i r ih =>
      intro z0 st0 hs0 hz0
      simp only [List.map_cons, evalQGates]
      refine ih (updateZKnown (.h ⟨4 + i.val, by omega⟩) z0) _ (updateZKnown_sound hs0 _) ?_
      simp [updateZKnown, Fin.ext_iff, hz0]; omega
  exact haux (List.finRange (n + 2)) z st hs hz3

private theorem twMid_preserves_wire3 (n : Nat) :
    ∀ k (z : Fin (n + (n + 6)) → Option Bool) (st : QState (n + (n + 6))),
      ZKnownSound z st → z ⟨3, by omega⟩ = some false →
      ∃ z', ZKnownSound z'
        (evalQGates (cutwidthWitnessBlock (m := n + (n + 6)) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
          (by intro h; cases h) (by intro h; cases h) k) st) ∧
        z' ⟨3, by omega⟩ = some false := by
  intro k
  induction k with
  | zero => intro z st hs hz; exact ⟨z, hs, hz⟩
  | succ k ih =>
    intro z st hs hz
    let g0 : QGate (n + (n + 6)) := .h ⟨0, by omega⟩
    let g1 : QGate (n + (n + 6)) := .h ⟨1, by omega⟩
    let g2 : QGate (n + (n + 6)) := .toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
      (by intro h; cases h) (by intro h; cases h)
    let z1 := updateZKnown g0 z
    let z2 := updateZKnown g1 z1
    let z3 := updateZKnown g2 z2
    have hs1 := updateZKnown_sound hs g0
    have hs2 := updateZKnown_sound hs1 g1
    have hs3 := updateZKnown_sound hs2 g2
    refine ih z3 _ hs3 ?_
    have h32 : (⟨3, by omega⟩ : Fin (n + (n + 6))) ≠ ⟨2, by omega⟩ := by intro h; cases h
    have h31 : (⟨3, by omega⟩ : Fin (n + (n + 6))) ≠ ⟨1, by omega⟩ := by intro h; cases h
    have h30 : (⟨3, by omega⟩ : Fin (n + (n + 6))) ≠ ⟨0, by omega⟩ := by intro h; cases h
    simp only [z3, z2, z1, g0, g1, g2, updateZKnown, h32, h31, h30, ↓reduceIte, hz]

private theorem evalQGates_append_tw {m : Nat} (g1 g2 : List (QGate m)) (st : QState m) :
    evalQGates (g1 ++ g2) st = evalQGates g2 (evalQGates g1 st) := by
  induction g1 generalizing st with
  | nil => rfl
  | cons g r ih => exact ih (applyQGate g st)

theorem treewidthWitnessFamily_decides :
    DecidesQuantum treewidthWitnessFamily treewidthWitnessLang := by
  intro x
  constructor
  · intro _
    let n := x.length
    let st0 := basisState ((Bits.ofList x).padZeros (n + 6))
    let o : Fin (n + (n + 6)) := ⟨3, by omega⟩
    have hs0 : ZKnownSound (initZKnown (n + 6)) st0 := initZKnown_sound (Bits.ofList x)
    have hz0 : initZKnown (m := n + (n + 6)) (n + 6) o = some false := by
      simp [initZKnown, o]
    obtain ⟨z1, hs1, hz1⟩ := twPhase_preserves_wire3 n _ st0 hs0 hz0
    obtain ⟨z2, hs2, hz2⟩ := twMid_preserves_wire3 n (n + 2) z1 _ hs1 hz1
    obtain ⟨z3, hs3, hz3⟩ := twPhase_preserves_wire3 n z2 _ hs2 hz2
    have hs4 := updateZKnown_sound hs3 (.x o)
    have hz4 : updateZKnown (.x o) z3 o = some true := by simp [updateZKnown, o, hz3]
    let stF : QState (n + (n + 6)) := runQuantum (treewidthWitnessFamily n) (Bits.ofList x)
    have hstF : stF = applyQGate (.x o) (evalQGates (twPhaseGates n)
        (evalQGates (cutwidthWitnessBlock (m := n + (n + 6)) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
          (by intro h; cases h) (by intro h; cases h) (n + 2))
          (evalQGates (twPhaseGates n) st0))) := by
      dsimp only [stF, runQuantum, treewidthWitnessFamily, st0, o]
      rw [evalQGates_append_tw, evalQGates_append_tw, evalQGates_append_tw]
      rfl
    have hfinal : ZKnownSound (updateZKnown (.x o) z3) stF := hstF ▸ hs4
    have hsum : acceptWeight stF o = stateNormSq stF := by
      unfold acceptWeight stateNormSq
      apply sumOver_congr
      intro bs
      cases hbs : bs.get o with
      | true => simp
      | false =>
        have hne : bs.get o ≠ true := by rw [hbs]; decide
        have hzero := hfinal o true hz4 bs hne
        simp [hzero]
    have hnorm : stateNormSq stF = 2 ^ stF.hadamards :=
      evalQGates_norm_preserving _ _ (stateNormSq_basisState ((Bits.ofList x).padZeros (n + 6)))
    change 3 * acceptWeight stF o ≥ 2 * 2 ^ stF.hadamards
    rw [hsum, hnorm]; omega
  · intro h; exact False.elim (h trivial)

/-! ### 5.3 Escapes `StabRank`: `¬ LogStabSplit` & Exact `2 ^ (n + 2)` Branches -/

private theorem hCountOn_append {m : Nat} (w : Fin m) (g1 g2 : List (QGate m)) :
    hCountOn w (g1 ++ g2) = hCountOn w g1 + hCountOn w g2 := by
  induction g1 with
  | nil => simp [hCountOn]
  | cons g r ih => cases g <;> simp [hCountOn, ih] <;> omega

private theorem isToffoliControl_append {m : Nat} (w : Fin m) (g1 g2 : List (QGate m)) :
    isToffoliControl w (g1 ++ g2) = (isToffoliControl w g1 || isToffoliControl w g2) := by
  simp [isToffoliControl, List.any_append]

private theorem twPhase_not_toffoliControl (n : Nat) (w : Fin (n + (n + 6))) :
    isToffoliControl w (twPhaseGates n) = false := by
  simp [twPhaseGates, isToffoliControl]

private theorem twMid_counts_and_ctrl (n : Nat) :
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

theorem treewidthWitnessFamily_safeSplitWires (n : Nat) :
    safeSplitWires (treewidthWitnessFamily n) = [] := by
  have hgeneric : ∀ w : Fin (n + (n + 6)),
      isToffoliControl w
        (twPhaseGates n ++
          cutwidthWitnessBlock (m := n + (n + 6)) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
            (by intro h; cases h) (by intro h; cases h) (n + 2) ++
          twPhaseGates n ++ [QGate.x ⟨3, by omega⟩]) = true →
      hCountOn w
        (twPhaseGates n ++
          cutwidthWitnessBlock (m := n + (n + 6)) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
            (by intro h; cases h) (by intro h; cases h) (n + 2) ++
          twPhaseGates n ++ [QGate.x ⟨3, by omega⟩]) = 1 → False := by
    intro w ht h1
    rw [isToffoliControl_append, isToffoliControl_append, isToffoliControl_append,
      twPhase_not_toffoliControl] at ht
    have hx0 : isToffoliControl w [QGate.x ⟨3, by omega⟩] = false := rfl
    rw [hx0, Bool.false_or, Bool.or_false, Bool.or_false] at ht
    have hmc := twMid_counts_and_ctrl n (n + 2)
    rcases hmc.2.2.2 w ht with rfl | rfl
    · rw [hCountOn_append, hCountOn_append, hCountOn_append] at h1
      have := hmc.2.1; omega
    · rw [hCountOn_append, hCountOn_append, hCountOn_append] at h1
      have := hmc.2.2.1; omega
  unfold safeSplitWires
  apply List.filter_eq_nil_iff.mpr
  intro w _ hboth
  obtain ⟨hs, ht⟩ := (Bool.and_eq_true _ _).mp hboth
  unfold isSafeSplitWire at hs
  have h1 : hCountOn w (treewidthWitnessFamily n).gates = 1 :=
    of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hs).1).2
  exact hgeneric w ht h1

private theorem toffoliCount_append {m : Nat} (g1 g2 : List (QGate m)) :
    toffoliCount (g1 ++ g2) = toffoliCount g1 + toffoliCount g2 := by
  induction g1 with
  | nil => simp [toffoliCount]
  | cons g r ih => cases g <;> simp [toffoliCount, ih] <;> omega

theorem treewidthWitnessFamily_not_logStabSplit : ¬ LogStabSplit treewidthWitnessFamily := by
  intro h
  have hb := h.2 0 (treewidthWitnessFamily 0) (by
    rw [treewidthWitnessFamily_safeSplitWires]
    simp [condBranches, condGatesBranches])
  dsimp only [treewidthWitnessFamily] at hb
  rw [toffoliCount_append, toffoliCount_append, toffoliCount_append] at hb
  have hmc : toffoliCount
      (cutwidthWitnessBlock (m := 0 + (0 + 6)) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
        (by intro h; cases h) (by intro h; cases h) (0 + 2)) = 2 :=
    (twMid_counts_and_ctrl 0 (0 + 2)).1
  rw [hmc] at hb
  omega

private theorem stabRankLoop_append_tw {m : Nat} (g1 g2 : List (QGate m)) (bs : List (StabBranch m)) :
    stabRankLoop (g1 ++ g2) bs = stabRankLoop g2 (stabRankLoop g1 bs) := by
  induction g1 generalizing bs with
  | nil => rfl
  | cons g r ih => exact ih _

private theorem flatMap_singleton_len {α β : Type} (l : List α) (f : α → List β) (k : Nat)
    (h : ∀ x ∈ l, (f x).length = k) : (l.flatMap f).length = k * l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem _ hy)), Nat.mul_succ]; omega

private theorem twPhase_stabRank_len (n : Nat) (bs : List (StabBranch (n + (n + 6)))) :
    (stabRankLoop (twPhaseGates n) bs).length = bs.length := by
  have haux : ∀ (l : List (Fin (n + 2))) (bs0 : List (StabBranch (n + (n + 6)))),
      (stabRankLoop (l.map fun i => QGate.h ⟨4 + i.val, by omega⟩) bs0).length = bs0.length := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons i r ih =>
      intro bs0
      simp only [List.map_cons, stabRankLoop]
      rw [ih, flatMap_singleton_len bs0 _ 1 (fun _ _ => rfl), Nat.one_mul]
  exact haux (List.finRange (n + 2)) bs

private theorem twMid_stabRank_len (n : Nat) :
    ∀ k (bs : List (StabBranch (n + (n + 6)))),
      (stabRankLoop (cutwidthWitnessBlock (m := n + (n + 6)) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
        (by intro h; cases h) (by intro h; cases h) k) bs).length = 2 ^ k * bs.length := by
  intro k
  induction k with
  | zero => intro bs; simp [cutwidthWitnessBlock, stabRankLoop]
  | succ k ih =>
    intro bs
    let s1 := bs.flatMap (StabRankCore.stepBranch (.h (⟨0, by omega⟩ : Fin (n + (n + 6)))))
    let s2 := s1.flatMap (StabRankCore.stepBranch (.h (⟨1, by omega⟩ : Fin (n + (n + 6)))))
    have h1 : s1.length = bs.length := by
      simpa [s1] using flatMap_singleton_len bs _ 1 (fun _ _ => rfl)
    have h2 : s2.length = s1.length := by
      simpa [s2] using flatMap_singleton_len s1 _ 1 (fun _ _ => rfl)
    have hunk : ∀ br ∈ s2, br.zKnown ⟨0, by omega⟩ = none ∧ br.zKnown ⟨1, by omega⟩ = none := by
      intro br hbr
      obtain ⟨br1, hbr1, hbr⟩ := List.mem_flatMap.mp hbr
      obtain ⟨br0, _, hbr1⟩ := List.mem_flatMap.mp hbr1
      simp only [StabRankCore.stepBranch, List.mem_singleton] at hbr hbr1
      subst hbr; subst hbr1
      simp [updateZKnown, Fin.ext_iff]
    have h3 : (s2.flatMap (StabRankCore.stepBranch (.toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
        (by intro h; cases h) (by intro h; cases h)))).length = 2 * s2.length := by
      apply flatMap_singleton_len
      intro br hbr
      obtain ⟨h0, h1'⟩ := hunk br hbr
      simp only [StabRankCore.stepBranch, h0, h1']; rfl
    change (stabRankLoop (cutwidthWitnessBlock _ _ _ _ _ k) _).length = _
    rw [ih, h3, h2, h1, Nat.pow_succ, Nat.mul_assoc]

theorem treewidthWitnessFamily_stabRank (n : Nat) :
    (stabRankDecomp (treewidthWitnessFamily n)).length = 2 ^ (n + 2) := by
  unfold stabRankDecomp treewidthWitnessFamily
  simp only [stabRankLoop_append_tw]
  have hx : ∀ bs : List (StabBranch (n + (n + 6))),
      (stabRankLoop [QGate.x ⟨3, by omega⟩] bs).length = bs.length := fun bs => by
    simp only [stabRankLoop]
    simpa using flatMap_singleton_len bs _ 1 (fun _ _ => rfl)
  rw [hx, twPhase_stabRank_len, twMid_stabRank_len, twPhase_stabRank_len]
  simp

/-! ### 5.4 Escapes `Cutwidth`: Linear Cutwidth `≥ n + 2` & `¬ LogCutwidth` -/

private theorem twPhase_gatesTouch (n : Nat) (i : Fin (n + 2)) :
    CutwidthCore.gatesTouch (⟨4 + i.val, by omega⟩ : Fin (n + (n + 6))) (twPhaseGates n) = true := by
  simp only [twPhaseGates, CutwidthCore.gatesTouch, List.any_eq_true]
  exact ⟨QGate.h ⟨4 + i.val, by omega⟩, List.mem_map_of_mem (List.mem_finRange i), by simp [CutwidthCore.gateTouches]⟩

private theorem twNodup_map {α β : Type} (f : α → β) (hf : ∀ a b, f a = f b → a = b)
    (l : List α) (hl : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a r ih =>
    obtain ⟨ha, hr⟩ := List.nodup_cons.mp hl
    refine List.nodup_cons.mpr ⟨?_, ih hr⟩
    intro hm
    obtain ⟨b, hb, hab⟩ := List.mem_map.mp hm
    exact ha ((hf b a hab) ▸ hb)

/-- Linear cutwidth lower bound: at cut `n + 2` (right after Phase 1), all `n + 2`
    phase wires `4 .. n + 5` are simultaneously live. -/
theorem treewidthWitnessFamily_cutwidth_ge (n : Nat) :
    n + 2 ≤ cutwidth (treewidthWitnessFamily n) := by
  let g1 := twPhaseGates n
  let g2 :=
    cutwidthWitnessBlock (m := n + (n + 6)) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
      (by intro h; cases h) (by intro h; cases h) (n + 2) ++
    twPhaseGates n ++ [QGate.x ⟨3, by omega⟩]
  have hgates : (treewidthWitnessFamily n).gates = g1 ++ g2 := by
    simp [treewidthWitnessFamily, g1, g2, List.append_assoc]
  have hlen1 : g1.length = n + 2 := twPhaseGates_length n
  have hlt : n + 2 < (treewidthWitnessFamily n).gates.length := by
    rw [treewidthWitnessFamily_gates_length]; omega
  have htake : (treewidthWitnessFamily n).gates.take (n + 2) = g1 := by
    rw [hgates]; exact List.take_left' hlen1
  have hdrop : (treewidthWitnessFamily n).gates.drop (n + 2) = g2 := by
    rw [hgates]; exact List.drop_left' hlen1
  let W : List (Fin (n + (treewidthWitnessFamily n).ancillas)) :=
    (List.finRange (n + 2)).map fun i => ⟨4 + i.val, by dsimp [treewidthWitnessFamily]; omega⟩
  have hWnd : W.Nodup :=
    twNodup_map _ (fun a b hab => by simp only [Fin.ext_iff] at hab; exact Fin.ext (by omega))
      (List.finRange (n + 2)) (List.nodup_finRange _)
  have hWsub : ∀ w ∈ W, w ∈ workFrontier (treewidthWitnessFamily n) (n + 2) := by
    intro w hw
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
    rw [mem_workFrontier]
    unfold workPred activePred
    simp only [Bool.or_eq_true, Bool.and_eq_true]
    left
    refine ⟨?_, Or.inl ?_⟩
    · rw [htake]; exact twPhase_gatesTouch n i
    · rw [hdrop]
      change CutwidthCore.gatesTouch
        (⟨4 + i.val, by omega⟩ : Fin (n + (n + 6)))
        (cutwidthWitnessBlock (m := n + (n + 6)) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
          (by intro h; cases h) (by intro h; cases h) (n + 2) ++
          twPhaseGates n ++ [QGate.x ⟨3, by omega⟩]) = true
      rw [CutwidthCore.gatesTouch_append, CutwidthCore.gatesTouch_append,
        twPhase_gatesTouch n i]
      simp
  have hle : W.length ≤ (workFrontier (treewidthWitnessFamily n) (n + 2)).length :=
    List.Nodup.length_le_of_subset hWnd hWsub
  have hWlen : W.length = n + 2 := by simp [W]
  rw [hWlen] at hle
  exact Nat.le_trans hle (workFrontier_le_cutwidth (treewidthWitnessFamily n) hlt)

theorem treewidthWitnessFamily_not_logCutwidth : ¬ LogCutwidth treewidthWitnessFamily := by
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
  have h2 := treewidthWitnessFamily_cutwidth_ge (2 ^ k)
  rw [Nat.log2_two_pow] at h1
  have hq : k * k ≤ 2 ^ k := hquad (a + b)
  have hd : b ≤ b * k := Nat.le_mul_of_pos_right b (by dsimp [k]; omega)
  have hsum : a * k + b * k = (a + b) * k := (Nat.add_mul a b k).symm
  have hlt : (a + b) * k + k = (a + b + 1) * k := by rw [Nat.succ_mul]
  have hle : (a + b + 1) * k ≤ k * k := Nat.mul_le_mul_right k (by dsimp [k]; omega)
  have hk : 0 < k := by dsimp [k]; omega
  omega

/-! ### 5.5 Escapes `Matchgate` & `SymSubspace` -/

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

private theorem twWitness_prefix (n : Nat) :
    ∃ rest : List (QGate (n + (n + 6))),
      (treewidthWitnessFamily n).gates = QGate.h ⟨4, by omega⟩ :: QGate.h ⟨5, by omega⟩ :: rest := by
  obtain ⟨r, hr⟩ := twFinRange_first_two n
  refine ⟨r.map (fun i => QGate.h ⟨4 + i.val, by omega⟩) ++
    cutwidthWitnessBlock (m := n + (n + 6)) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
      (by intro h; cases h) (by intro h; cases h) (n + 2) ++
    twPhaseGates n ++ [QGate.x ⟨3, by omega⟩], ?_⟩
  simp [treewidthWitnessFamily, twPhaseGates, hr, List.append_assoc]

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

theorem treewidthWitnessFamily_not_matchgate (n : Nat) :
    ¬ MatchgateCore.IsMatchgateCircuit (treewidthWitnessFamily n) := by
  rintro ⟨ops, hgates, _⟩
  obtain ⟨rest, hr⟩ := twWitness_prefix n
  rw [hr] at hgates
  exact twMatchgate_no_hh_prefix _ _ _ ops hgates.symm

theorem treewidthWitnessFamily_parseMatchgate_mismatch (n : Nat) :
    MatchgateCore.opsGates (MatchgateCore.parseMatchgate (treewidthWitnessFamily n).gates) ≠
      (treewidthWitnessFamily n).gates := by
  intro heq
  obtain ⟨rest, hr⟩ := twWitness_prefix n
  rw [hr] at heq
  exact twMatchgate_no_hh_prefix _ _ _ _ heq

theorem treewidthWitnessFamily_not_isMatchgateFamily :
    ¬ IsMatchgateFamily treewidthWitnessFamily :=
  fun h => treewidthWitnessFamily_not_matchgate 0 (h 0)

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

theorem treewidthWitnessFamily_not_symSubspace (n : Nat) :
    ¬ SymSubspaceCore.IsSymSubspaceCircuit (treewidthWitnessFamily n) := by
  rintro ⟨ops, hgates, _⟩
  obtain ⟨rest, hr⟩ := twWitness_prefix n
  rw [hr] at hgates
  exact twSym_no_h4_head (m := n + (n + 6)) (by omega) _ ops hgates.symm

theorem treewidthWitnessFamily_parseSymOps_mismatch (n : Nat) :
    SymSubspaceCore.opsGates (SymSubspaceCore.parseSymOps (treewidthWitnessFamily n).gates) ≠
      (treewidthWitnessFamily n).gates := by
  intro heq
  obtain ⟨rest, hr⟩ := twWitness_prefix n
  rw [hr] at heq
  exact twSym_no_h4_head (m := n + (n + 6)) (by omega) _ _ heq

theorem treewidthWitnessFamily_not_isSymSubspaceFamily :
    ¬ IsSymSubspaceFamily treewidthWitnessFamily :=
  fun h => treewidthWitnessFamily_not_symSubspace 0 (h 0)

/-! ### 5.6 Combined Strict Quadruple-Separation Theorem -/

/-- **STRICT QUADRUPLE-SEPARATION WITNESS (PROVED).**
    `treewidthWitnessFamily` is a polynomial-size `LogTreewidth` quantum circuit family
    (constant treewidth `≤ 3`) deciding `treewidthWitnessLang` with probability 1, yet it
    simultaneously escapes ALL FOUR orthogonal pillars:
    1. **`StabRank`**: `¬ LogStabSplit` and exact exponential adaptive stabilizer-rank
       decomposition (`2 ^ (n + 2)` branches);
    2. **`Cutwidth`**: `¬ LogCutwidth` and linear cutwidth (`≥ n + 2`);
    3. **`Matchgate`**: `¬ IsMatchgateFamily` (and `parseMatchgate` mismatch on every `n`);
    4. **`SymSubspace`**: `¬ IsSymSubspaceFamily` (and `parseSymOps` mismatch on every `n`). -/
theorem treewidthWitnessFamily_quadruple_separation :
    PolyBounded (fun n => (treewidthWitnessFamily n).ancillas) ∧
    PolyBounded (fun n => (treewidthWitnessFamily n).gates.length) ∧
    DecidesQuantum treewidthWitnessFamily treewidthWitnessLang ∧
    LogTreewidth treewidthWitnessFamily ∧
    (∀ n, treewidth (treewidthWitnessFamily n) ≤ 3) ∧
    ¬ LogStabSplit treewidthWitnessFamily ∧
    (∀ n, (stabRankDecomp (treewidthWitnessFamily n)).length = 2 ^ (n + 2)) ∧
    ¬ LogCutwidth treewidthWitnessFamily ∧
    (∀ n, n + 2 ≤ cutwidth (treewidthWitnessFamily n)) ∧
    ¬ IsMatchgateFamily treewidthWitnessFamily ∧
    (∀ n, MatchgateCore.opsGates (MatchgateCore.parseMatchgate (treewidthWitnessFamily n).gates) ≠
      (treewidthWitnessFamily n).gates) ∧
    ¬ IsSymSubspaceFamily treewidthWitnessFamily ∧
    (∀ n, SymSubspaceCore.opsGates (SymSubspaceCore.parseSymOps (treewidthWitnessFamily n).gates) ≠
      (treewidthWitnessFamily n).gates) :=
  ⟨treewidthWitnessFamily_poly.1, treewidthWitnessFamily_poly.2,
   treewidthWitnessFamily_decides,
   treewidthWitnessFamily_logTreewidth, treewidthWitnessFamily_treewidth_le,
   treewidthWitnessFamily_not_logStabSplit, treewidthWitnessFamily_stabRank,
   treewidthWitnessFamily_not_logCutwidth, treewidthWitnessFamily_cutwidth_ge,
   treewidthWitnessFamily_not_isMatchgateFamily, treewidthWitnessFamily_parseMatchgate_mismatch,
   treewidthWitnessFamily_not_isSymSubspaceFamily, treewidthWitnessFamily_parseSymOps_mismatch⟩

/-! ## 6. Honest Open Frontier: `TreewidthCoreCompressionOpen` -/

/-- **OPEN RESIDUAL.**
    Every P-uniform poly-size quantum family whose `normalizeConeTableau` normal form
    still fails `SplitLogToffoli`, `LogHadamard`, `LogStabSplit`, `LogCutwidth`,
    `IsMatchgateFamily`, `IsSymSubspaceFamily`, AND `LogTreewidth` can be compressed
    to a P-uniform poly-size `SplitLogToffoli` family deciding the same language.
    This proposition is not proved here; `P_eq_BQP_uniform` remains honestly open. -/
def TreewidthCoreCompressionOpen : Prop :=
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
    ¬ LogTreewidth (fun n => normalizeConeTableau (f n)) →
    ∃ f' : QuantumFamily,
      PUniformQuantum f' ∧
      PolyBounded (fun n => (f' n).ancillas) ∧
      PolyBounded (fun n => (f' n).gates.length) ∧
      DecidesQuantum f' L ∧
      SplitLogToffoli f'

/-- **EXACT BICONDITIONAL (PROVED).**
    `TreewidthCoreCompressionOpen ↔ SymSubspaceCoreCompressionOpen`. -/
theorem treewidthCoreCompression_iff_symSubspaceCoreCompression :
    TreewidthCoreCompressionOpen ↔ SymSubspaceCoreCompressionOpen := by
  constructor
  · intro hCore L f hunif hanc hsz hdec hSplit hLogH hLogS hCut hMG hSym
    by_cases hTW : LogTreewidth (fun n => normalizeConeTableau (f n))
    · obtain ⟨g, hU, hA, hG, hD, hH⟩ :=
        uniformP_hfree_family
          (normalizeConeTableau_treewidth_in_uniformP hunif hanc hsz hdec hTW)
      exact ⟨g, hU, hA, hG, hD, splitLogToffoli_of_hFree hH⟩
    · exact hCore L f hunif hanc hsz hdec hSplit hLogH hLogS hCut hMG hSym hTW
  · intro hSym L f hunif hanc hsz hdec hSplit hLogH hLogS hCut hMG hNotSym _
    exact hSym L f hunif hanc hsz hdec hSplit hLogH hLogS hCut hMG hNotSym

/-- **EXACT BICONDITIONAL (PROVED).**
    `TreewidthCoreCompressionOpen ↔ P_eq_BQP_uniform`. -/
theorem treewidthCoreCompression_iff_P_eq_BQP :
    TreewidthCoreCompressionOpen ↔ P_eq_BQP_uniform :=
  treewidthCoreCompression_iff_symSubspaceCoreCompression.trans
    symSubspaceCoreCompression_iff_P_eq_BQP

end TreewidthUniform
end PvsBQP
