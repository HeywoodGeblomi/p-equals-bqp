import ReduceHUniformCore

/-!
# Pass 1: `elimHCNOTH` preserves `PUniformQuantum`

Single-scan `Stmt NR` emitter over `encodeQuantumCircuit c` maintaining a 4-gate sliding window
in 16 non-scratch registers (`r0T..r3C`, slots `0..3`, 4 registers per slot: `(tag, a1, a2, a3)`).
On each incoming gate `g`, if the 4-slot window plus `g` matches `matchHCNOTH`, emit the
reversed `CNOT` and clear the window; otherwise push `g` into the window (emitting slot 0 and
shifting if all 4 slots are full). After the scan, flush the remaining `0..4` slots.
-/

namespace PvsBQP
namespace ReduceHUniform

open RM SparseHadamardAttack

/-! ## Pure 4-gate sliding-window characterization of `elimHCNOTH` -/

def elimHCNOTHCircuit {n : Nat} (c : QuantumCircuit n) : QuantumCircuit n where
  ancillas := c.ancillas
  gates := elimHCNOTH c.gates
  output := c.output

def nxElim {m : Nat} (g : QGate m) (win : List (QGate m)) : List (QGate m) :=
  match win with
  | [g0, g1, g2, g3] =>
    match matchHCNOTH g0 g1 g2 g3 g with
    | some _ => []
    | none => [g1, g2, g3, g]
  | _ => win ++ [g]

def outElim {m : Nat} (g : QGate m) (win : List (QGate m)) : List OutSym :=
  match win with
  | [g0, g1, g2, g3] =>
    match matchHCNOTH g0 g1 g2 g3 g with
    | some g' => encodeQuantumGate g'
    | none => encodeQuantumGate g0
  | _ => []

theorem nxElim_len {m : Nat} (g : QGate m) (win : List (QGate m)) (h : win.length ≤ 4) :
    (nxElim g win).length ≤ 4 := by
  match win with
  | [] => simp [nxElim]
  | [_] => simp [nxElim]
  | [_, _] => simp [nxElim]
  | [_, _, _] => simp [nxElim]
  | [g0, g1, g2, g3] =>
    simp only [nxElim]
    cases matchHCNOTH g0 g1 g2 g3 g <;> simp
  | _ :: _ :: _ :: _ :: _ :: _ => simp at h

theorem elimHCNOTH_of_len_le4 {m : Nat} (win : List (QGate m)) (h : win.length ≤ 4) :
    elimHCNOTH win = win := by
  match win with
  | [] => simp [elimHCNOTH]
  | [_] => simp [elimHCNOTH]
  | [_, _] => simp [elimHCNOTH]
  | [_, _, _] => simp [elimHCNOTH]
  | [_, _, _, _] => simp [elimHCNOTH]
  | _ :: _ :: _ :: _ :: _ :: _ => simp at h

theorem scanOut_elim {m : Nat} :
    ∀ (gs win : List (QGate m)), win.length ≤ 4 →
      scanOut outElim nxElim gs win ++ encodeQuantumGates (scanFold nxElim gs win) =
      encodeQuantumGates (elimHCNOTH (win ++ gs))
  | [], win, h => by
    simp only [scanOut, scanFold, List.nil_append, List.append_nil, elimHCNOTH_of_len_le4 win h]
  | g :: rest, win, h => by
    match win with
    | [] =>
      simp only [scanOut, scanFold, outElim, nxElim, List.nil_append]
      exact scanOut_elim rest [g] (by simp)
    | [g0] =>
      simp only [scanOut, scanFold, outElim, nxElim, List.nil_append]
      exact scanOut_elim rest [g0, g] (by simp)
    | [g0, g1] =>
      simp only [scanOut, scanFold, outElim, nxElim, List.nil_append]
      exact scanOut_elim rest [g0, g1, g] (by simp)
    | [g0, g1, g2] =>
      simp only [scanOut, scanFold, outElim, nxElim, List.nil_append]
      exact scanOut_elim rest [g0, g1, g2, g] (by simp)
    | [g0, g1, g2, g3] =>
      simp only [scanOut, scanFold, outElim, nxElim, List.cons_append, List.nil_append, List.append_assoc]
      rw [elimHCNOTH]
      cases hm : matchHCNOTH g0 g1 g2 g3 g with
      | some g' =>
        simp only [encodeQuantumGates]
        rw [scanOut_elim rest [] (by simp)]
        rfl
      | none =>
        simp only [encodeQuantumGates]
        rw [scanOut_elim rest [g1, g2, g3, g] (by simp)]
        rfl
    | _ :: _ :: _ :: _ :: _ :: _ => simp at h

/-! ## Slot encoding and register assignment -/

private abbrev rAnc : Rg := 1
private abbrev rOut : Rg := 2
private abbrev r0T  : Rg := 3
private abbrev r0A  : Rg := 4
private abbrev r0B  : Rg := 5
private abbrev r0C  : Rg := 6
private abbrev r1T  : Rg := 7
private abbrev r1A  : Rg := 8
private abbrev r1B  : Rg := 9
private abbrev r1C  : Rg := 10
private abbrev r2T  : Rg := 11
private abbrev r2A  : Rg := 12
private abbrev r2B  : Rg := 13
private abbrev r2C  : Rg := 14
private abbrev r3T  : Rg := 15
private abbrev r3A  : Rg := 16
private abbrev r3B  : Rg := 17
private abbrev r3C  : Rg := 18
private abbrev rM   : Rg := 40

private def slotTag {m : Nat} : Option (QGate m) → Nat
  | none => 0
  | some (.x _) => 1
  | some (.cnot _ _ _) => 2
  | some (.toffoli _ _ _ _ _) => 3
  | some (.h _) => 4

private def slotA {m : Nat} : Option (QGate m) → Nat
  | some (.cnot c _ _) => c.val
  | some (.toffoli c1 _ _ _ _) => c1.val
  | _ => 0

private def slotB {m : Nat} : Option (QGate m) → Nat
  | some (.toffoli _ c2 _ _ _) => c2.val
  | _ => 0

private def slotC {m : Nat} : Option (QGate m) → Nat
  | some (.x t) => t.val
  | some (.cnot _ t _) => t.val
  | some (.toffoli _ _ t _ _) => t.val
  | some (.h t) => t.val
  | none => 0

private def eqK (r : Rg) (k : Nat) : Ex NR :=
  .add (.sub (.reg r) (.const k)) (.sub (.const k) (.reg r))

private theorem eqK_eval (r : Rg) (k : Nat) (ρ : Regs NR) :
    (eqK r k).eval ρ = 0 ↔ ρ r = k := by
  simp only [eqK, Ex.eval]; omega

private theorem eqK_allLe (r : Rg) (k : Nat) (ρ : Regs NR) (B : Nat)
    (hr : ρ r ≤ B) (hk : k ≤ B) : (eqK r k).AllLe ρ B := by
  simp only [eqK, Ex.AllLe, Ex.eval]; omega

private theorem eqK_good (r : Rg) (k : Nat) (hr : r ∉ scratch) : Good (eqK r k) := by
  refine ⟨fun x hx => ?_, by simp [eqK, Ex.need]⟩
  simp only [eqK, Ex.regs, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false, false_or] at hx
  rcases hx with rfl | rfl <;> exact hr

private def emitSlot (rT rA rB rC : Rg) : Stmt NR :=
  ifE (eqK rT 1) (emitQX rC)
    (ifE (eqK rT 2) (emitQCNOT rA rC)
      (ifE (eqK rT 3) (emitQToffoli rA rB rC)
        (ifE (eqK rT 4) (emitQH rC) .skip)))

private def writeSlot (rT rA rB rC : Rg) (eT eA eB eC : Ex NR) : Stmt NR :=
  .seq (setE rT eT) (.seq (setE rA eA) (.seq (setE rB eB) (setE rC eC)))

private def shiftAndPush (t : Nat) (eA eB eC : Ex NR) : Stmt NR :=
  .ifZ r0T (writeSlot r0T r0A r0B r0C (.const t) eA eB eC)
    (.ifZ r1T (writeSlot r1T r1A r1B r1C (.const t) eA eB eC)
      (.ifZ r2T (writeSlot r2T r2A r2B r2C (.const t) eA eB eC)
        (.ifZ r3T (writeSlot r3T r3A r3B r3C (.const t) eA eB eC)
          (.seq (emitSlot r0T r0A r0B r0C)
            (.seq (writeSlot r0T r0A r0B r0C (.reg r1T) (.reg r1A) (.reg r1B) (.reg r1C))
              (.seq (writeSlot r1T r1A r1B r1C (.reg r2T) (.reg r2A) (.reg r2B) (.reg r2C))
                (.seq (writeSlot r2T r2A r2B r2C (.reg r3T) (.reg r3A) (.reg r3B) (.reg r3C))
                  (writeSlot r3T r3A r3B r3C (.const t) eA eB eC))))))))

private def clearAllSlots : Stmt NR :=
  .seq (clear r0T) (.seq (clear r0A) (.seq (clear r0B) (.seq (clear r0C)
  (.seq (clear r1T) (.seq (clear r1A) (.seq (clear r1B) (.seq (clear r1C)
  (.seq (clear r2T) (.seq (clear r2A) (.seq (clear r2B) (.seq (clear r2C)
  (.seq (clear r3T) (.seq (clear r3A) (.seq (clear r3B) (clear r3C)))))))))))))))

private def checkPair (x y c t : Rg) (yes : Stmt NR) : Stmt NR :=
  ifE (eqE x c) (ifE (eqE y t) yes .skip) (ifE (eqE x t) (ifE (eqE y c) yes .skip) .skip)

private def setMatchFlag : Stmt NR :=
  ifE (eqK r0T 4)
    (ifE (eqK r1T 4)
      (ifE (eqK r2T 2)
        (ifE (eqK r3T 4)
          (checkPair r0C r1C r2A r2C (checkPair r3C rG3 r2A r2C (.inc rM)))
          .skip)
        .skip)
      .skip)
    .skip

private def elimScan : Stmt NR :=
  scan
    (shiftAndPush 1 (.const 0) (.const 0) (.reg rG3))
    (shiftAndPush 2 (.reg rG1) (.const 0) (.reg rG3))
    (shiftAndPush 3 (.reg rG1) (.reg rG2) (.reg rG3))
    (.seq setMatchFlag
      (.ifZ rM
        (shiftAndPush 4 (.const 0) (.const 0) (.reg rG3))
        (.seq (.dec rM) (.seq (emitQCNOT r2C r2A) clearAllSlots))))

def elimEmitter : Stmt NR :=
  .seq (readHdr rAnc rOut)
    (.seq (emitQHeader rAnc rOut)
      (.seq elimScan
        (.seq (emitSlot r0T r0A r0B r0C)
          (.seq (emitSlot r1T r1A r1B r1C)
            (.seq (emitSlot r2T r2A r2B r2C)
              (emitSlot r3T r3A r3B r3C))))))

section ElimProof
variable {w : List OutSym}

private def optOut {m : Nat} : Option (QGate m) → List OutSym
  | none => []
  | some g => encodeQuantumGate g

private theorem emitSlot_spec {m : Nat} (B : Nat) (rT rA rB rC : Rg)
    (hT : rT ∉ scratch) (hA : rA ∉ scratch) (hB' : rB ∉ scratch) (hC : rC ∉ scratch)
    (σ : Regs NR) (p : Nat) (hc : Clean σ) (hB4 : 4 ≤ B) (hm : m ≤ B)
    (og : Option (QGate m))
    (eT : σ rT = slotTag og) (eA : σ rA = slotA og) (eB : σ rB = slotB og) (eC : σ rC = slotC og) :
    Runs w (emitSlot rT rA rB rC) σ p σ p (cb B 1200 2) (optOut og) := by
  have hTle : σ rT ≤ B := by rw [eT]; cases og with | none => simp [slotTag] | some g => cases g <;> simp [slotTag] <;> omega
  have h1 := ifE_spec (w := w) B (eqK rT 1) (emitQX rC)
    (ifE (eqK rT 2) (emitQCNOT rA rC) (ifE (eqK rT 3) (emitQToffoli rA rB rC) (ifE (eqK rT 4) (emitQH rC) .skip)))
    σ σ p p (cb B 1000 2) (optOut og)
    (hc _ (by decide)) hc.tz
    ((eqK_good rT 1 hT).out rCF (by decide) tmps tmps_sub)
    (by simp [eqK, Ex.need])
    (eqK_allLe rT 1 σ B hTle (by omega))
    (fun hz => by
      have h1' : σ rT = 1 := (eqK_eval rT 1 σ).mp hz
      cases og with
      | none => simp [slotTag] at eT; omega
      | some g =>
        cases g with
        | x t =>
          simp only [optOut, encodeQuantumGate]
          have he := emitQX_spec (w := w) B rC hC σ p hc (by rw [eC]; simp [slotC]; have := t.isLt; omega)
          rw [eC] at he; simp only [slotC] at he
          exact he.mono (Nat.le_trans (cb_c (c' := 1000) (by omega)) (cb_d (d := 1) (d' := 2) (by omega)))
        | cnot _ _ _ => simp [slotTag] at eT; omega
        | toffoli _ _ _ _ _ => simp [slotTag] at eT; omega
        | h _ => simp [slotTag] at eT; omega)
    (fun hnz1 => by
      have hne1 : σ rT ≠ 1 := fun h => hnz1 ((eqK_eval rT 1 σ).mpr h)
      have h2 := ifE_spec (w := w) B (eqK rT 2) (emitQCNOT rA rC)
        (ifE (eqK rT 3) (emitQToffoli rA rB rC) (ifE (eqK rT 4) (emitQH rC) .skip))
        σ σ p p (cb B 800 2) (optOut og)
        (hc _ (by decide)) hc.tz
        ((eqK_good rT 2 hT).out rCF (by decide) tmps tmps_sub)
        (by simp [eqK, Ex.need])
        (eqK_allLe rT 2 σ B hTle (by omega))
        (fun hz2 => by
          have h2' : σ rT = 2 := (eqK_eval rT 2 σ).mp hz2
          cases og with
          | none => simp [slotTag] at eT; omega
          | some g =>
            cases g with
            | x _ => simp [slotTag] at eT; omega
            | cnot c0 t _ =>
              simp only [optOut, encodeQuantumGate]
              have he := emitQCNOT_spec (w := w) B rA rC hA hC σ p hc
                (by rw [eA]; simp [slotA]; have := c0.isLt; omega)
                (by rw [eC]; simp [slotC]; have := t.isLt; omega)
              rw [eA, eC] at he; simp only [slotA, slotC] at he
              exact he.mono (Nat.le_trans (cb_c (c' := 800) (by omega)) (cb_d (d := 1) (d' := 2) (by omega)))
            | toffoli _ _ _ _ _ => simp [slotTag] at eT; omega
            | h _ => simp [slotTag] at eT; omega)
        (fun hnz2 => by
          have hne2 : σ rT ≠ 2 := fun h => hnz2 ((eqK_eval rT 2 σ).mpr h)
          have h3 := ifE_spec (w := w) B (eqK rT 3) (emitQToffoli rA rB rC)
            (ifE (eqK rT 4) (emitQH rC) .skip)
            σ σ p p (cb B 600 2) (optOut og)
            (hc _ (by decide)) hc.tz
            ((eqK_good rT 3 hT).out rCF (by decide) tmps tmps_sub)
            (by simp [eqK, Ex.need])
            (eqK_allLe rT 3 σ B hTle (by omega))
            (fun hz3 => by
              have h3' : σ rT = 3 := (eqK_eval rT 3 σ).mp hz3
              cases og with
              | none => simp [slotTag] at eT; omega
              | some g =>
                cases g with
                | x _ => simp [slotTag] at eT; omega
                | cnot _ _ _ => simp [slotTag] at eT; omega
                | toffoli c1 c2 t _ _ =>
                  simp only [optOut, encodeQuantumGate]
                  have he := emitQToffoli_spec (w := w) B rA rB rC hA hB' hC σ p hc
                    (by rw [eA]; simp [slotA]; have := c1.isLt; omega)
                    (by rw [eB]; simp [slotB]; have := c2.isLt; omega)
                    (by rw [eC]; simp [slotC]; have := t.isLt; omega)
                  rw [eA, eB, eC] at he; simp only [slotA, slotB, slotC] at he
                  exact he.mono (Nat.le_trans (cb_c (c' := 600) (by omega)) (cb_d (d := 1) (d' := 2) (by omega)))
                | h _ => simp [slotTag] at eT; omega)
            (fun hnz3 => by
              have hne3 : σ rT ≠ 3 := fun h => hnz3 ((eqK_eval rT 3 σ).mpr h)
              have h4 := ifE_spec (w := w) B (eqK rT 4) (emitQH rC) .skip
                σ σ p p (cb B 200 2) (optOut og)
                (hc _ (by decide)) hc.tz
                ((eqK_good rT 4 hT).out rCF (by decide) tmps tmps_sub)
                (by simp [eqK, Ex.need])
                (eqK_allLe rT 4 σ B hTle (by omega))
                (fun hz4 => by
                  have h4' : σ rT = 4 := (eqK_eval rT 4 σ).mp hz4
                  cases og with
                  | none => simp [slotTag] at eT; omega
                  | some g =>
                    cases g with
                    | x _ => simp [slotTag] at eT; omega
                    | cnot _ _ _ => simp [slotTag] at eT; omega
                    | toffoli _ _ _ _ _ => simp [slotTag] at eT; omega
                    | h t =>
                      simp only [optOut, encodeQuantumGate]
                      have he := emitQH_spec (w := w) B rC hC σ p hc (by rw [eC]; simp [slotC]; have := t.isLt; omega)
                      rw [eC] at he; simp only [slotC] at he
                      exact he.mono (Nat.le_trans (cb_c (c' := 200) (by omega)) (cb_d (d := 1) (d' := 2) (by omega))))
                (fun hnz4 => by
                  have hne4 : σ rT ≠ 4 := fun h => hnz4 ((eqK_eval rT 4 σ).mpr h)
                  cases og with
                  | none => simp only [optOut]; exact (Runs.skip σ p).mono (Nat.zero_le _)
                  | some g => cases g <;> simp [slotTag] at eT <;> omega)
              refine h4.mono ?_
              have hcEq : cb B (eqK rT 4).cc (eqK rT 4).dd ≤ cb B 150 2 := by
                simp only [eqK, Ex.cc, Ex.dd]
                exact Nat.le_trans (cb_c (by omega)) (cb_d (d := 1) (d' := 2) (by omega))
              have h6B : 6 * B + 6 ≤ cb B 12 2 :=
                Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (cb_d (d := 1) (d' := 2) (by omega))
              unfold cb at hcEq h6B ⊢; omega)
          refine h3.mono ?_
          have hcEq : cb B (eqK rT 3).cc (eqK rT 3).dd ≤ cb B 150 2 := by
            simp only [eqK, Ex.cc, Ex.dd]
            exact Nat.le_trans (cb_c (by omega)) (cb_d (d := 1) (d' := 2) (by omega))
          have h6B : 6 * B + 6 ≤ cb B 12 2 :=
            Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (cb_d (d := 1) (d' := 2) (by omega))
          unfold cb at hcEq h6B ⊢; omega)
      refine h2.mono ?_
      have hcEq : cb B (eqK rT 2).cc (eqK rT 2).dd ≤ cb B 150 2 := by
        simp only [eqK, Ex.cc, Ex.dd]
        exact Nat.le_trans (cb_c (by omega)) (cb_d (d := 1) (d' := 2) (by omega))
      have h6B : 6 * B + 6 ≤ cb B 12 2 :=
        Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (cb_d (d := 1) (d' := 2) (by omega))
      unfold cb at hcEq h6B ⊢; omega)
  refine h1.mono ?_
  have hcEq : cb B (eqK rT 1).cc (eqK rT 1).dd ≤ cb B 150 2 := by
    simp only [eqK, Ex.cc, Ex.dd]
    exact Nat.le_trans (cb_c (by omega)) (cb_d (d := 1) (d' := 2) (by omega))
  have h6B : 6 * B + 6 ≤ cb B 12 2 :=
    Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (cb_d (d := 1) (d' := 2) (by omega))
  unfold cb at hcEq h6B ⊢; omega

private theorem writeSlot_spec (B : Nat) (rT rA rB rC : Rg)
    (hT : rT ∉ scratch) (hA : rA ∉ scratch) (hB' : rB ∉ scratch) (hC : rC ∉ scratch)
    (eT eA eB eC : Ex NR)
    (gT : Good eT) (gA : Good eA) (gB : Good eB) (gC : Good eC)
    (cT : eT.cc ≤ 20 ∧ eT.dd ≤ 1) (cA : eA.cc ≤ 20 ∧ eA.dd ≤ 1)
    (cB : eB.cc ≤ 20 ∧ eB.dd ≤ 1) (cC : eC.cc ≤ 20 ∧ eC.dd ≤ 1)
    (nA : rT ∉ eA.regs) (nB1 : rT ∉ eB.regs) (nB2 : rA ∉ eB.regs)
    (nC1 : rT ∉ eC.regs) (nC2 : rA ∉ eC.regs) (nC3 : rB ∉ eC.regs)
    (σ : Regs NR) (p : Nat) (hc : Clean σ)
    (lT : eT.AllLe σ B) (lA : eA.AllLe σ B) (lB : eB.AllLe σ B) (lC : eC.AllLe σ B)
    (bT : σ rT ≤ B) (bA : σ rA ≤ B) (bB : σ rB ≤ B) (bC : σ rC ≤ B)
    (dTA : rT ≠ rA) (dTB : rT ≠ rB) (dTC : rT ≠ rC) (dAB : rA ≠ rB) (dAC : rA ≠ rC) (dBC : rB ≠ rC) :
    Runs w (writeSlot rT rA rB rC eT eA eB eC) σ p
      (setR (setR (setR (setR σ rT (eT.eval σ)) rA (eA.eval σ)) rB (eB.eval σ)) rC (eC.eval σ))
      p (cb B 200 2) [] := by
  have evA : eA.eval (setR σ rT (eT.eval σ)) = eA.eval σ := Ex.eval_setR σ rT _ eA nA
  have alA : eA.AllLe (setR σ rT (eT.eval σ)) B := Ex.allLe_setR σ rT _ B eA nA lA
  let σ1 := setR σ rT (eT.eval σ)
  let σ2 := setR σ1 rA (eA.eval σ)
  have evB : eB.eval σ2 = eB.eval σ := by
    rw [Ex.eval_setR σ1 rA _ eB nB2, Ex.eval_setR σ rT _ eB nB1]
  have alB : eB.AllLe σ2 B := Ex.allLe_setR σ1 rA _ B eB nB2 (Ex.allLe_setR σ rT _ B eB nB1 lB)
  let σ3 := setR σ2 rB (eB.eval σ)
  have evC : eC.eval σ3 = eC.eval σ := by
    rw [Ex.eval_setR σ2 rB _ eC nC3, Ex.eval_setR σ1 rA _ eC nC2, Ex.eval_setR σ rT _ eC nC1]
  have alC : eC.AllLe σ3 B :=
    Ex.allLe_setR σ2 rB _ B eC nC3 (Ex.allLe_setR σ1 rA _ B eC nC2 (Ex.allLe_setR σ rT _ B eC nC1 lC))
  have s1 := setE_spec (w := w) B rT hT eT gT σ p hc lT bT
  have s2 := setE_spec (w := w) B rA hA eA gA σ1 p (hc.setR rT hT _) alA (by simp [σ1, setR_other, dTA.symm, bA])
  rw [evA] at s2
  have s3 := setE_spec (w := w) B rB hB' eB gB σ2 p ((hc.setR rT hT _).setR rA hA _) alB
    (by simp [σ2, σ1, setR_other, dTB.symm, dAB.symm, bB])
  rw [evB] at s3
  have s4 := setE_spec (w := w) B rC hC eC gC σ3 p (((hc.setR rT hT _).setR rA hA _).setR rB hB' _) alC
    (by simp [σ3, σ2, σ1, setR_other, dTC.symm, dAC.symm, dBC.symm, bC])
  rw [evC] at s4
  refine ((s1.seq (s2.seq (s3.seq s4))).mono ?_).out (by simp)
  have a1 : cb B (eT.cc + 20) (max eT.dd 1) ≤ cb B 40 2 := Nat.le_trans (cb_c (by omega)) (cb_d (by omega))
  have a2 : cb B (eA.cc + 20) (max eA.dd 1) ≤ cb B 40 2 := Nat.le_trans (cb_c (by omega)) (cb_d (by omega))
  have a3 : cb B (eB.cc + 20) (max eB.dd 1) ≤ cb B 40 2 := Nat.le_trans (cb_c (by omega)) (cb_d (by omega))
  have a4 : cb B (eC.cc + 20) (max eC.dd 1) ≤ cb B 40 2 := Nat.le_trans (cb_c (by omega)) (cb_d (by omega))
  unfold cb at a1 a2 a3 a4 ⊢; omega

private theorem checkPair_spec (B C : Nat) (x y c t : Rg)
    (hx : x ∉ scratch) (hy : y ∉ scratch) (hc' : c ∉ scratch) (ht : t ∉ scratch)
    (yes : Stmt NR) (σ σ' : Regs NR) (p : Nat) (hc : Clean σ)
    (hX : σ x ≤ B) (hY : σ y ≤ B) (hC : σ c ≤ B) (hT : σ t ≤ B) (_hCT : σ c ≠ σ t)
    (hYes : ((σ x = σ c ∧ σ y = σ t) ∨ (σ x = σ t ∧ σ y = σ c)) → Runs w yes σ p σ' p (cb B C 2) [])
    (hNo : ¬ ((σ x = σ c ∧ σ y = σ t) ∨ (σ x = σ t ∧ σ y = σ c)) → σ' = σ) :
    Runs w (checkPair x y c t yes) σ p σ' p (cb B (C + 600) 2) [] := by
  have h1 := ifE_spec (w := w) B (eqE x c) (ifE (eqE y t) yes .skip)
    (ifE (eqE x t) (ifE (eqE y c) yes .skip) .skip) σ σ' p p (cb B (C + 400) 2) []
    (hc _ (by decide)) hc.tz
    ((eqE_good x c hx hc').out rCF (by decide) tmps tmps_sub)
    (by simp [eqE, Ex.need])
    (eqE_allLe x c σ B hX hC)
    (fun hxc => by
      have hxc' : σ x = σ c := (eqE_eq_zero_iff x c σ).mp hxc
      have h2 := ifE_spec (w := w) B (eqE y t) yes .skip σ σ' p p (cb B C 2) []
        (hc _ (by decide)) hc.tz
        ((eqE_good y t hy ht).out rCF (by decide) tmps tmps_sub)
        (by simp [eqE, Ex.need])
        (eqE_allLe y t σ B hY hT)
        (fun hyt => hYes (Or.inl ⟨hxc', (eqE_eq_zero_iff y t σ).mp hyt⟩))
        (fun hnyt => by
          have hne : σ y ≠ σ t := fun h => hnyt ((eqE_eq_zero_iff y t σ).mpr h)
          rw [hNo (by intro h; rcases h with ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega)]
          exact (Runs.skip σ p).mono (Nat.zero_le _))
      refine h2.mono ?_
      have hcEq : cb B (eqE y t).cc (eqE y t).dd ≤ cb B 150 2 := by
        simp only [eqE, Ex.cc, Ex.dd, Nat.max_self]
        exact Nat.le_trans (cb_c (by omega)) (cb_d (d := 1) (d' := 2) (by omega))
      have h6B : 6 * B + 6 ≤ cb B 12 2 :=
        Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (cb_d (d := 1) (d' := 2) (by omega))
      simp only [cb, Nat.add_mul] at hcEq h6B ⊢; omega)
    (fun hnxc => by
      have hxc' : σ x ≠ σ c := fun h => hnxc ((eqE_eq_zero_iff x c σ).mpr h)
      have h2 := ifE_spec (w := w) B (eqE x t) (ifE (eqE y c) yes .skip) .skip σ σ' p p (cb B (C + 200) 2) []
        (hc _ (by decide)) hc.tz
        ((eqE_good x t hx ht).out rCF (by decide) tmps tmps_sub)
        (by simp [eqE, Ex.need])
        (eqE_allLe x t σ B hX hT)
        (fun hxt => by
          have hxt' : σ x = σ t := (eqE_eq_zero_iff x t σ).mp hxt
          have h3 := ifE_spec (w := w) B (eqE y c) yes .skip σ σ' p p (cb B C 2) []
            (hc _ (by decide)) hc.tz
            ((eqE_good y c hy hc').out rCF (by decide) tmps tmps_sub)
            (by simp [eqE, Ex.need])
            (eqE_allLe y c σ B hY hC)
            (fun hyc => hYes (Or.inr ⟨hxt', (eqE_eq_zero_iff y c σ).mp hyc⟩))
            (fun hnyc => by
              have hne : σ y ≠ σ c := fun h => hnyc ((eqE_eq_zero_iff y c σ).mpr h)
              rw [hNo (by intro h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> omega)]
              exact (Runs.skip σ p).mono (Nat.zero_le _))
          refine h3.mono ?_
          have hcEq : cb B (eqE y c).cc (eqE y c).dd ≤ cb B 150 2 := by
            simp only [eqE, Ex.cc, Ex.dd, Nat.max_self]
            exact Nat.le_trans (cb_c (by omega)) (cb_d (d := 1) (d' := 2) (by omega))
          have h6B : 6 * B + 6 ≤ cb B 12 2 :=
            Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (cb_d (d := 1) (d' := 2) (by omega))
          simp only [cb, Nat.add_mul] at hcEq h6B ⊢; omega)
        (fun hnxt => by
          have hxt' : σ x ≠ σ t := fun h => hnxt ((eqE_eq_zero_iff x t σ).mpr h)
          rw [hNo (by intro h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega)]
          exact (Runs.skip σ p).mono (Nat.zero_le _))
      refine h2.mono ?_
      have hcEq : cb B (eqE x t).cc (eqE x t).dd ≤ cb B 150 2 := by
        simp only [eqE, Ex.cc, Ex.dd, Nat.max_self]
        exact Nat.le_trans (cb_c (by omega)) (cb_d (d := 1) (d' := 2) (by omega))
      have h6B : 6 * B + 6 ≤ cb B 12 2 :=
        Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (cb_d (d := 1) (d' := 2) (by omega))
      simp only [cb, Nat.add_mul] at hcEq h6B ⊢; omega)
  refine h1.mono ?_
  have hcEq : cb B (eqE x c).cc (eqE x c).dd ≤ cb B 150 2 := by
    simp only [eqE, Ex.cc, Ex.dd, Nat.max_self]
    exact Nat.le_trans (cb_c (by omega)) (cb_d (d := 1) (d' := 2) (by omega))
  have h6B : 6 * B + 6 ≤ cb B 12 2 :=
    Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (cb_d (d := 1) (d' := 2) (by omega))
  simp only [cb, Nat.add_mul] at hcEq h6B ⊢; omega

private def putSlot (rT rA rB rC : Rg) {m : Nat} (og : Option (QGate m)) (ρ : Regs NR) : Regs NR :=
  setR (setR (setR (setR ρ rT (slotTag og)) rA (slotA og)) rB (slotB og)) rC (slotC og)

private def StWin {m : Nat} (ρBase : Regs NR) (win : List (QGate m)) : Regs NR :=
  putSlot r3T r3A r3B r3C win[3]?
    (putSlot r2T r2A r2B r2C win[2]?
      (putSlot r1T r1A r1B r1C win[1]?
        (putSlot r0T r0A r0B r0C win[0]? ρBase)))


private theorem putSlot_other {rT rA rB rC : Rg} {m : Nat} (og : Option (QGate m))
    (ρ : Regs NR) (j : Rg) (hT : j ≠ rT) (hA : j ≠ rA) (hB : j ≠ rB) (hC : j ≠ rC) :
    putSlot rT rA rB rC og ρ j = ρ j := by
  simp only [putSlot, setR_other _ _ hC, setR_other _ _ hB, setR_other _ _ hA, setR_other _ _ hT]

private theorem StWin_other {m : Nat} (ρ : Regs NR) (win : List (QGate m)) (j : Rg)
    (hj : j.val < 3 ∨ j.val > 18) : StWin ρ win j = ρ j := by
  have hne : ∀ (r : Rg), 3 ≤ r.val → r.val ≤ 18 → j ≠ r := fun r h1 h2 heq => by subst heq; omega
  simp only [StWin]
  rw [putSlot_other _ _ _ (hne _ (by decide) (by decide)) (hne _ (by decide) (by decide)) (hne _ (by decide) (by decide)) (hne _ (by decide) (by decide))]
  rw [putSlot_other _ _ _ (hne _ (by decide) (by decide)) (hne _ (by decide) (by decide)) (hne _ (by decide) (by decide)) (hne _ (by decide) (by decide))]
  rw [putSlot_other _ _ _ (hne _ (by decide) (by decide)) (hne _ (by decide) (by decide)) (hne _ (by decide) (by decide)) (hne _ (by decide) (by decide))]
  rw [putSlot_other _ _ _ (hne _ (by decide) (by decide)) (hne _ (by decide) (by decide)) (hne _ (by decide) (by decide)) (hne _ (by decide) (by decide))]

private theorem putSlot_eq_StWin {m : Nat} (σ : Regs NR) (win win' : List (QGate m))
    (h1 : ∀ j : Rg, j.val < 3 ∨ j.val > 18 → σ j = σ j)
    (hs0 : σ r0T = slotTag win[0]? ∧ σ r0A = slotA win[0]? ∧ σ r0B = slotB win[0]? ∧ σ r0C = slotC win[0]?)
    (hs1 : σ r1T = slotTag win[1]? ∧ σ r1A = slotA win[1]? ∧ σ r1B = slotB win[1]? ∧ σ r1C = slotC win[1]?)
    (hs2 : σ r2T = slotTag win[2]? ∧ σ r2A = slotA win[2]? ∧ σ r2B = slotB win[2]? ∧ σ r2C = slotC win[2]?)
    (hs3 : σ r3T = slotTag win[3]? ∧ σ r3A = slotA win[3]? ∧ σ r3B = slotB win[3]? ∧ σ r3C = slotC win[3]?)
    (ρ' : Regs NR)
    (hOut : ∀ j : Rg, j.val < 3 ∨ j.val > 18 → ρ' j = σ j)
    (hS0 : ρ' r0T = slotTag win'[0]? ∧ ρ' r0A = slotA win'[0]? ∧ ρ' r0B = slotB win'[0]? ∧ ρ' r0C = slotC win'[0]?)
    (hS1 : ρ' r1T = slotTag win'[1]? ∧ ρ' r1A = slotA win'[1]? ∧ ρ' r1B = slotB win'[1]? ∧ ρ' r1C = slotC win'[1]?)
    (hS2 : ρ' r2T = slotTag win'[2]? ∧ ρ' r2A = slotA win'[2]? ∧ ρ' r2B = slotB win'[2]? ∧ ρ' r2C = slotC win'[2]?)
    (hS3 : ρ' r3T = slotTag win'[3]? ∧ ρ' r3A = slotA win'[3]? ∧ ρ' r3B = slotB win'[3]? ∧ ρ' r3C = slotC win'[3]?) :
    ρ' = StWin σ win' := by
  let _ := h1; let _ := hs0; let _ := hs1; let _ := hs2; let _ := hs3
  funext j
  by_cases hj : j.val < 3 ∨ j.val > 18
  · rw [hOut j hj, StWin_other σ win' j hj]
  · rcases j with ⟨jv, hjv⟩
    match jv with
    | 0 | 1 | 2 | _ + 19 => simp at hj
    | 3 => exact hS0.1 | 4 => exact hS0.2.1 | 5 => exact hS0.2.2.1 | 6 => exact hS0.2.2.2
    | 7 => exact hS1.1 | 8 => exact hS1.2.1 | 9 => exact hS1.2.2.1 | 10 => exact hS1.2.2.2
    | 11 => exact hS2.1 | 12 => exact hS2.2.1 | 13 => exact hS2.2.2.1 | 14 => exact hS2.2.2.2
    | 15 => exact hS3.1 | 16 => exact hS3.2.1 | 17 => exact hS3.2.2.1 | 18 => exact hS3.2.2.2

private theorem slotTag_pos {m : Nat} (g : QGate m) : slotTag (some g) ≠ 0 := by
  cases g <;> simp [slotTag]

private theorem slot_le {m : Nat} (B : Nat) (hm : m ≤ B) (hB4 : 4 ≤ B) (og : Option (QGate m)) :
    slotTag og ≤ B ∧ slotA og ≤ B ∧ slotB og ≤ B ∧ slotC og ≤ B := by
  cases og with
  | none => simp [slotTag, slotA, slotB, slotC]
  | some g =>
    cases g with
    | x t => simp [slotTag, slotA, slotB, slotC]; exact ⟨by omega, by have := t.isLt; omega⟩
    | cnot c t _ => simp [slotTag, slotA, slotB, slotC]; exact ⟨by omega, by have := c.isLt; omega, by have := t.isLt; omega⟩
    | toffoli c1 c2 t _ _ => simp [slotTag, slotA, slotB, slotC]; exact ⟨by omega, by have := c1.isLt; omega, by have := c2.isLt; omega, by have := t.isLt; omega⟩
    | h t => simp [slotTag, slotA, slotB, slotC]; exact ⟨by omega, by have := t.isLt; omega⟩

private theorem putSlot_clean {m : Nat} {rT rA rB rC : Rg}
    (hT : rT ∉ scratch) (hA : rA ∉ scratch) (hB : rB ∉ scratch) (hC : rC ∉ scratch)
    {ρ : Regs NR} (hc : Clean ρ) (og : Option (QGate m)) :
    Clean (putSlot rT rA rB rC og ρ) :=
  (((hc.setR rT hT _).setR rA hA _).setR rB hB _).setR rC hC _

private theorem StWin_clean {m : Nat} {ρBase : Regs NR} (hc : Clean ρBase) (win : List (QGate m)) :
    Clean (StWin ρBase win) :=
  putSlot_clean (by decide) (by decide) (by decide) (by decide)
    (putSlot_clean (by decide) (by decide) (by decide) (by decide)
      (putSlot_clean (by decide) (by decide) (by decide) (by decide)
        (putSlot_clean (by decide) (by decide) (by decide) (by decide) hc _) _) _) _

private def pushWin {m : Nat} (win : List (QGate m)) (g : QGate m) : List (QGate m) :=
  match win with | [_, g1, g2, g3] => [g1, g2, g3, g] | _ => win ++ [g]

private def pushOut {m : Nat} (win : List (QGate m)) : List OutSym :=
  match win with | [g0, _, _, _] => encodeQuantumGate g0 | _ => []

private theorem shiftAndPush_spec {m : Nat} (B : Nat) (hm : m ≤ B) (hB4 : 4 ≤ B)
    (g : QGate m) (eA eB eC : Ex NR)
    (gA : Good eA) (gB : Good eB) (gC : Good eC)
    (cA : eA.cc ≤ 20 ∧ eA.dd ≤ 1) (cB : eB.cc ≤ 20 ∧ eB.dd ≤ 1) (cC : eC.cc ≤ 20 ∧ eC.dd ≤ 1)
    (hRegsA : ∀ r ∈ eA.regs, r.val ≥ 55) (hRegsB : ∀ r ∈ eB.regs, r.val ≥ 55) (hRegsC : ∀ r ∈ eC.regs, r.val ≥ 55)
    (σ : Regs NR) (p : Nat) (hc : Clean σ)
    (win : List (QGate m)) (hwin : win.length ≤ 4)
    (hs0 : σ r0T = slotTag win[0]? ∧ σ r0A = slotA win[0]? ∧ σ r0B = slotB win[0]? ∧ σ r0C = slotC win[0]?)
    (hs1 : σ r1T = slotTag win[1]? ∧ σ r1A = slotA win[1]? ∧ σ r1B = slotB win[1]? ∧ σ r1C = slotC win[1]?)
    (hs2 : σ r2T = slotTag win[2]? ∧ σ r2A = slotA win[2]? ∧ σ r2B = slotB win[2]? ∧ σ r2C = slotC win[2]?)
    (hs3 : σ r3T = slotTag win[3]? ∧ σ r3A = slotA win[3]? ∧ σ r3B = slotB win[3]? ∧ σ r3C = slotC win[3]?)
    (evA : eA.eval σ = slotA (some g)) (evB : eB.eval σ = slotB (some g)) (evC : eC.eval σ = slotC (some g))
    (alA : eA.AllLe σ B) (alB : eB.AllLe σ B) (alC : eC.AllLe σ B) :
    Runs w (shiftAndPush (slotTag (some g)) eA eB eC) σ p (StWin σ (pushWin win g)) p (cb B 2500 2) (pushOut win) := by
  have gT : Good (Ex.const (k := NR) (slotTag (some g))) := ⟨fun _ h => (by cases h), by simp [Ex.need]⟩
  have cT : (Ex.const (k := NR) (slotTag (some g))).cc ≤ 20 ∧ (Ex.const (k := NR) (slotTag (some g))).dd ≤ 1 := by cases g <;> simp [slotTag, Ex.cc, Ex.dd]
  have lT : (Ex.const (k := NR) (slotTag (some g))).AllLe σ B := by
    simp only [Ex.AllLe]; exact (slot_le B hm hB4 (some g)).1
  have nSlot : ∀ (r : Rg), r.val ≤ 18 → r ∉ eA.regs ∧ r ∉ eB.regs ∧ r ∉ eC.regs := by
    intro r hr
    exact ⟨fun h => by have := hRegsA r h; omega, fun h => by have := hRegsB r h; omega, fun h => by have := hRegsC r h; omega⟩
  have b0 := slot_le B hm hB4 win[0]?
  have b1 := slot_le B hm hB4 win[1]?
  have b2 := slot_le B hm hB4 win[2]?
  have b3 := slot_le B hm hB4 win[3]?
  match win with
  | [] =>
    simp only [pushWin, pushOut, List.nil_append]
    have hr := writeSlot_spec (w := w) B r0T r0A r0B r0C (by decide) (by decide) (by decide) (by decide)
      (.const (slotTag (some g))) eA eB eC gT gA gB gC cT cA cB cC
      (nSlot r0T (by decide)).1 (nSlot r0T (by decide)).2.1 (nSlot r0A (by decide)).2.1
      (nSlot r0T (by decide)).2.2 (nSlot r0A (by decide)).2.2 (nSlot r0B (by decide)).2.2
      σ p hc lT alA alB alC (by omega) (by omega) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [Ex.eval, evA, evB, evC] at hr
    have hst : setR (setR (setR (setR σ r0T (slotTag (some g))) r0A (slotA (some g))) r0B (slotB (some g))) r0C (slotC (some g)) =
        StWin σ [g] :=
      putSlot_eq_StWin σ [] [g] (fun _ _ => rfl) hs0 hs1 hs2 hs3 _
        (fun j hj => putSlot_other (some g) σ j (fun h => by subst h; exact absurd hj (by decide)) (fun h => by subst h; exact absurd hj (by decide)) (fun h => by subst h; exact absurd hj (by decide)) (fun h => by subst h; exact absurd hj (by decide)))
        (by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp (disch := decide) only [setR_other, setR_same, List.getElem?_cons_zero])
        (by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp (disch := decide) only [setR_other, List.getElem?_cons_succ, List.getElem?_nil, hs1.1, hs1.2.1, hs1.2.2.1, hs1.2.2.2])
        (by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp (disch := decide) only [setR_other, List.getElem?_cons_succ, List.getElem?_nil, hs2.1, hs2.2.1, hs2.2.2.1, hs2.2.2.2])
        (by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp (disch := decide) only [setR_other, List.getElem?_cons_succ, List.getElem?_nil, hs3.1, hs3.2.1, hs3.2.2.1, hs3.2.2.2])
    rw [hst] at hr
    refine (Runs.ifZT (by rw [hs0.1]; rfl) hr).mono ?_
    have h1 : 10 ≤ cb B 10 2 := le_cb B 10 2; unfold cb at h1 ⊢; omega
  | [g0] =>
    simp only [pushWin, pushOut, List.cons_append, List.nil_append]
    have hr := writeSlot_spec (w := w) B r1T r1A r1B r1C (by decide) (by decide) (by decide) (by decide)
      (.const (slotTag (some g))) eA eB eC gT gA gB gC cT cA cB cC
      (nSlot r1T (by decide)).1 (nSlot r1T (by decide)).2.1 (nSlot r1A (by decide)).2.1
      (nSlot r1T (by decide)).2.2 (nSlot r1A (by decide)).2.2 (nSlot r1B (by decide)).2.2
      σ p hc lT alA alB alC (by omega) (by omega) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [Ex.eval, evA, evB, evC] at hr
    have hst : setR (setR (setR (setR σ r1T (slotTag (some g))) r1A (slotA (some g))) r1B (slotB (some g))) r1C (slotC (some g)) =
        StWin σ [g0, g] :=
      putSlot_eq_StWin σ [g0] [g0, g] (fun _ _ => rfl) hs0 hs1 hs2 hs3 _
        (fun j hj => putSlot_other (some g) σ j (fun h => by subst h; exact absurd hj (by decide)) (fun h => by subst h; exact absurd hj (by decide)) (fun h => by subst h; exact absurd hj (by decide)) (fun h => by subst h; exact absurd hj (by decide)))
        (by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp (disch := decide) only [setR_other, List.getElem?_cons_zero, hs0.1, hs0.2.1, hs0.2.2.1, hs0.2.2.2])
        (by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp (disch := decide) only [setR_other, setR_same, List.getElem?_cons_succ, List.getElem?_cons_zero])
        (by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp (disch := decide) only [setR_other, List.getElem?_cons_succ, List.getElem?_nil, hs2.1, hs2.2.1, hs2.2.2.1, hs2.2.2.2])
        (by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp (disch := decide) only [setR_other, List.getElem?_cons_succ, List.getElem?_nil, hs3.1, hs3.2.1, hs3.2.2.1, hs3.2.2.2])
    rw [hst] at hr
    refine (Runs.ifZF (by rw [hs0.1]; exact slotTag_pos g0)
      (Runs.ifZT (by rw [hs1.1]; rfl) hr)).mono ?_
    have h1 : 10 ≤ cb B 10 2 := le_cb B 10 2; unfold cb at h1 ⊢; omega
  | [g0, g1] =>
    simp only [pushWin, pushOut, List.cons_append, List.nil_append]
    have hr := writeSlot_spec (w := w) B r2T r2A r2B r2C (by decide) (by decide) (by decide) (by decide)
      (.const (slotTag (some g))) eA eB eC gT gA gB gC cT cA cB cC
      (nSlot r2T (by decide)).1 (nSlot r2T (by decide)).2.1 (nSlot r2A (by decide)).2.1
      (nSlot r2T (by decide)).2.2 (nSlot r2A (by decide)).2.2 (nSlot r2B (by decide)).2.2
      σ p hc lT alA alB alC (by omega) (by omega) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [Ex.eval, evA, evB, evC] at hr
    have hst : setR (setR (setR (setR σ r2T (slotTag (some g))) r2A (slotA (some g))) r2B (slotB (some g))) r2C (slotC (some g)) =
        StWin σ [g0, g1, g] :=
      putSlot_eq_StWin σ [g0, g1] [g0, g1, g] (fun _ _ => rfl) hs0 hs1 hs2 hs3 _
        (fun j hj => putSlot_other (some g) σ j (fun h => by subst h; exact absurd hj (by decide)) (fun h => by subst h; exact absurd hj (by decide)) (fun h => by subst h; exact absurd hj (by decide)) (fun h => by subst h; exact absurd hj (by decide)))
        (by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp (disch := decide) only [setR_other, List.getElem?_cons_zero, hs0.1, hs0.2.1, hs0.2.2.1, hs0.2.2.2])
        (by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp (disch := decide) only [setR_other, List.getElem?_cons_succ, List.getElem?_cons_zero, hs1.1, hs1.2.1, hs1.2.2.1, hs1.2.2.2])
        (by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp (disch := decide) only [setR_other, setR_same, List.getElem?_cons_succ, List.getElem?_cons_zero])
        (by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp (disch := decide) only [setR_other, List.getElem?_cons_succ, List.getElem?_nil, hs3.1, hs3.2.1, hs3.2.2.1, hs3.2.2.2])
    rw [hst] at hr
    refine (Runs.ifZF (by rw [hs0.1]; exact slotTag_pos g0)
      (Runs.ifZF (by rw [hs1.1]; exact slotTag_pos g1)
        (Runs.ifZT (by rw [hs2.1]; rfl) hr))).mono ?_
    have h1 : 10 ≤ cb B 10 2 := le_cb B 10 2; unfold cb at h1 ⊢; omega
  | [g0, g1, g2] =>
    simp only [pushWin, pushOut, List.cons_append, List.nil_append]
    have hr := writeSlot_spec (w := w) B r3T r3A r3B r3C (by decide) (by decide) (by decide) (by decide)
      (.const (slotTag (some g))) eA eB eC gT gA gB gC cT cA cB cC
      (nSlot r3T (by decide)).1 (nSlot r3T (by decide)).2.1 (nSlot r3A (by decide)).2.1
      (nSlot r3T (by decide)).2.2 (nSlot r3A (by decide)).2.2 (nSlot r3B (by decide)).2.2
      σ p hc lT alA alB alC (by omega) (by omega) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [Ex.eval, evA, evB, evC] at hr
    have hst : setR (setR (setR (setR σ r3T (slotTag (some g))) r3A (slotA (some g))) r3B (slotB (some g))) r3C (slotC (some g)) =
        StWin σ [g0, g1, g2, g] :=
      putSlot_eq_StWin σ [g0, g1, g2] [g0, g1, g2, g] (fun _ _ => rfl) hs0 hs1 hs2 hs3 _
        (fun j hj => putSlot_other (some g) σ j (fun h => by subst h; exact absurd hj (by decide)) (fun h => by subst h; exact absurd hj (by decide)) (fun h => by subst h; exact absurd hj (by decide)) (fun h => by subst h; exact absurd hj (by decide)))
        (by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp (disch := decide) only [setR_other, List.getElem?_cons_zero, hs0.1, hs0.2.1, hs0.2.2.1, hs0.2.2.2])
        (by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp (disch := decide) only [setR_other, List.getElem?_cons_succ, List.getElem?_cons_zero, hs1.1, hs1.2.1, hs1.2.2.1, hs1.2.2.2])
        (by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp (disch := decide) only [setR_other, List.getElem?_cons_succ, List.getElem?_cons_zero, hs2.1, hs2.2.1, hs2.2.2.1, hs2.2.2.2])
        (by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp (disch := decide) only [setR_other, setR_same, List.getElem?_cons_succ, List.getElem?_cons_zero])
    rw [hst] at hr
    refine (Runs.ifZF (by rw [hs0.1]; exact slotTag_pos g0)
      (Runs.ifZF (by rw [hs1.1]; exact slotTag_pos g1)
        (Runs.ifZF (by rw [hs2.1]; exact slotTag_pos g2)
          (Runs.ifZT (by rw [hs3.1]; rfl) hr)))).mono ?_
    have h1 : 10 ≤ cb B 10 2 := le_cb B 10 2; unfold cb at h1 ⊢; omega
  | [g0, g1, g2, g3] =>
    simp only [pushWin, pushOut]
    have hem := emitSlot_spec (w := w) B r0T r0A r0B r0C (by decide) (by decide) (by decide) (by decide)
      σ p hc hB4 hm (some g0) hs0.1 hs0.2.1 hs0.2.2.1 hs0.2.2.2
    simp only [optOut] at hem
    have hw0 := writeSlot_spec (w := w) B r0T r0A r0B r0C (by decide) (by decide) (by decide) (by decide)
      (.reg r1T) (.reg r1A) (.reg r1B) (.reg r1C) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      σ p hc (by simp [Ex.AllLe]; omega) (by simp [Ex.AllLe]; omega) (by simp [Ex.AllLe]; omega) (by simp [Ex.AllLe]; omega)
      (by omega) (by omega) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [Ex.eval, hs1.1, hs1.2.1, hs1.2.2.1, hs1.2.2.2] at hw0
    let σ1 := putSlot r0T r0A r0B r0C (some g1) σ
    have hc1 : Clean σ1 := putSlot_clean (by decide) (by decide) (by decide) (by decide) hc _
    have hw1 := writeSlot_spec (w := w) B r1T r1A r1B r1C (by decide) (by decide) (by decide) (by decide)
      (.reg r2T) (.reg r2A) (.reg r2B) (.reg r2C) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      σ1 p hc1
      (by simp (disch := decide) only [Ex.AllLe, σ1, putSlot, setR_other]; omega)
      (by simp (disch := decide) only [Ex.AllLe, σ1, putSlot, setR_other]; omega)
      (by simp (disch := decide) only [Ex.AllLe, σ1, putSlot, setR_other]; omega)
      (by simp (disch := decide) only [Ex.AllLe, σ1, putSlot, setR_other]; omega)
      (by simp (disch := decide) only [σ1, putSlot, setR_other]; omega)
      (by simp (disch := decide) only [σ1, putSlot, setR_other]; omega)
      (by simp (disch := decide) only [σ1, putSlot, setR_other]; omega)
      (by simp (disch := decide) only [σ1, putSlot, setR_other]; omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) only [Ex.eval, σ1, putSlot, setR_other, hs2.1, hs2.2.1, hs2.2.2.1, hs2.2.2.2] at hw1
    let σ2 := putSlot r1T r1A r1B r1C (some g2) σ1
    have hc2 : Clean σ2 := putSlot_clean (by decide) (by decide) (by decide) (by decide) hc1 _
    have hw2 := writeSlot_spec (w := w) B r2T r2A r2B r2C (by decide) (by decide) (by decide) (by decide)
      (.reg r3T) (.reg r3A) (.reg r3B) (.reg r3C) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      σ2 p hc2
      (by simp (disch := decide) only [Ex.AllLe, σ2, σ1, putSlot, setR_other]; omega)
      (by simp (disch := decide) only [Ex.AllLe, σ2, σ1, putSlot, setR_other]; omega)
      (by simp (disch := decide) only [Ex.AllLe, σ2, σ1, putSlot, setR_other]; omega)
      (by simp (disch := decide) only [Ex.AllLe, σ2, σ1, putSlot, setR_other]; omega)
      (by simp (disch := decide) only [σ2, σ1, putSlot, setR_other]; omega)
      (by simp (disch := decide) only [σ2, σ1, putSlot, setR_other]; omega)
      (by simp (disch := decide) only [σ2, σ1, putSlot, setR_other]; omega)
      (by simp (disch := decide) only [σ2, σ1, putSlot, setR_other]; omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) only [Ex.eval, σ2, σ1, putSlot, setR_other, hs3.1, hs3.2.1, hs3.2.2.1, hs3.2.2.2] at hw2
    let σ3 := putSlot r2T r2A r2B r2C (some g3) σ2
    have hc3 : Clean σ3 := putSlot_clean (by decide) (by decide) (by decide) (by decide) hc2 _
    have hAgree : ∀ (e : Ex NR), (∀ r ∈ e.regs, r.val ≥ 55) → e.eval σ3 = e.eval σ ∧ (e.AllLe σ B → e.AllLe σ3 B) := by
      intro e hr
      have hEq : ∀ r ∈ e.regs, σ3 r = σ r := by
        intro r hrm; have h55 := hr r hrm
        have hne : ∀ (q : Rg), q.val ≤ 18 → r ≠ q := fun q hq heq => by subst heq; omega
        dsimp [σ3, σ2, σ1]
        rw [putSlot_other _ _ _ (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide))]
        rw [putSlot_other _ _ _ (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide))]
        rw [putSlot_other _ _ _ (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide))]
      have hev : ∀ (e' : Ex NR), (∀ r ∈ e'.regs, σ3 r = σ r) → e'.eval σ3 = e'.eval σ ∧ (e'.AllLe σ B → e'.AllLe σ3 B) := by
        intro e'; induction e' with
        | reg r => intro h; have := h r (by simp [Ex.regs]); simp [Ex.eval, Ex.AllLe, this]
        | const k => intro _; simp [Ex.eval, Ex.AllLe]
        | add a b iha ihb =>
          intro h
          have ha := iha (fun r hr' => h r (by simp [Ex.regs, hr']))
          have hb := ihb (fun r hr' => h r (by simp [Ex.regs, hr']))
          exact ⟨by simp [Ex.eval, ha.1, hb.1], fun hal => by simp only [Ex.AllLe, ha.1, hb.1] at hal ⊢; exact ⟨hal.1, ha.2 hal.2.1, hb.2 hal.2.2⟩⟩
        | sub a b iha ihb =>
          intro h
          have ha := iha (fun r hr' => h r (by simp [Ex.regs, hr']))
          have hb := ihb (fun r hr' => h r (by simp [Ex.regs, hr']))
          exact ⟨by simp [Ex.eval, ha.1, hb.1], fun hal => by simp only [Ex.AllLe] at hal ⊢; exact ⟨ha.2 hal.1, hb.2 hal.2⟩⟩
        | mul a b iha ihb =>
          intro h
          have ha := iha (fun r hr' => h r (by simp [Ex.regs, hr']))
          have hb := ihb (fun r hr' => h r (by simp [Ex.regs, hr']))
          exact ⟨by simp [Ex.eval, ha.1, hb.1], fun hal => by simp only [Ex.AllLe, ha.1, hb.1] at hal ⊢; exact ⟨hal.1, ha.2 hal.2.1, hb.2 hal.2.2⟩⟩
      exact hev e hEq
    have hw3 := writeSlot_spec (w := w) B r3T r3A r3B r3C (by decide) (by decide) (by decide) (by decide)
      (.const (slotTag (some g))) eA eB eC gT gA gB gC cT cA cB cC
      (nSlot r3T (by decide)).1 (nSlot r3T (by decide)).2.1 (nSlot r3A (by decide)).2.1
      (nSlot r3T (by decide)).2.2 (nSlot r3A (by decide)).2.2 (nSlot r3B (by decide)).2.2
      σ3 p hc3 lT ((hAgree eA hRegsA).2 alA) ((hAgree eB hRegsB).2 alB) ((hAgree eC hRegsC).2 alC)
      (by simp (disch := decide) only [σ3, σ2, σ1, putSlot, setR_other]; omega)
      (by simp (disch := decide) only [σ3, σ2, σ1, putSlot, setR_other]; omega)
      (by simp (disch := decide) only [σ3, σ2, σ1, putSlot, setR_other]; omega)
      (by simp (disch := decide) only [σ3, σ2, σ1, putSlot, setR_other]; omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [(hAgree eA hRegsA).1, (hAgree eB hRegsB).1, (hAgree eC hRegsC).1, evA, evB, evC] at hw3
    simp only [Ex.eval] at hw3
    have hst : setR (setR (setR (setR σ3 r3T (slotTag (some g))) r3A (slotA (some g))) r3B (slotB (some g))) r3C (slotC (some g)) =
        StWin σ [g1, g2, g3, g] := rfl
    rw [hst] at hw3
    have hfull := hem.seq (hw0.seq (hw1.seq (hw2.seq hw3)))
    refine ((Runs.ifZF (by rw [hs0.1]; exact slotTag_pos g0)
      (Runs.ifZF (by rw [hs1.1]; exact slotTag_pos g1)
        (Runs.ifZF (by rw [hs2.1]; exact slotTag_pos g2)
          (Runs.ifZF (by rw [hs3.1]; exact slotTag_pos g3) hfull)))).mono ?_).out (by simp)
    have h1 : 10 ≤ cb B 10 2 := le_cb B 10 2
    unfold cb at h1 ⊢; omega
  | _ :: _ :: _ :: _ :: _ :: _ => simp at hwin

private theorem clearAllSlots_spec {m : Nat} (B : Nat) (hm : m ≤ B) (hB4 : 4 ≤ B)
    (σ : Regs NR) (p : Nat) (win : List (QGate m))
    (hs0 : σ r0T = slotTag win[0]? ∧ σ r0A = slotA win[0]? ∧ σ r0B = slotB win[0]? ∧ σ r0C = slotC win[0]?)
    (hs1 : σ r1T = slotTag win[1]? ∧ σ r1A = slotA win[1]? ∧ σ r1B = slotB win[1]? ∧ σ r1C = slotC win[1]?)
    (hs2 : σ r2T = slotTag win[2]? ∧ σ r2A = slotA win[2]? ∧ σ r2B = slotB win[2]? ∧ σ r2C = slotC win[2]?)
    (hs3 : σ r3T = slotTag win[3]? ∧ σ r3A = slotA win[3]? ∧ σ r3B = slotB win[3]? ∧ σ r3C = slotC win[3]?):
    Runs w clearAllSlots σ p (StWin (m := m) σ []) p (cb B 200 2) [] := by
  have b0 := slot_le B hm hB4 win[0]?
  have b1 := slot_le B hm hB4 win[1]?
  have b2 := slot_le B hm hB4 win[2]?
  have b3 := slot_le B hm hB4 win[3]?
  have hall :=
    (clear_spec (w := w) r0T σ p).seq
      ((clear_spec (w := w) r0A _ p).seq
        ((clear_spec (w := w) r0B _ p).seq
          ((clear_spec (w := w) r0C _ p).seq
            ((clear_spec (w := w) r1T _ p).seq
              ((clear_spec (w := w) r1A _ p).seq
                ((clear_spec (w := w) r1B _ p).seq
                  ((clear_spec (w := w) r1C _ p).seq
                    ((clear_spec (w := w) r2T _ p).seq
                      ((clear_spec (w := w) r2A _ p).seq
                        ((clear_spec (w := w) r2B _ p).seq
                          ((clear_spec (w := w) r2C _ p).seq
                            ((clear_spec (w := w) r3T _ p).seq
                              ((clear_spec (w := w) r3A _ p).seq
                                ((clear_spec (w := w) r3B _ p).seq
                                  (clear_spec (w := w) r3C _ p)))))))))))))))
  have hst : setR (setR (setR (setR (setR (setR (setR (setR (setR (setR (setR (setR
      (setR (setR (setR (setR σ r0T 0) r0A 0) r0B 0) r0C 0) r1T 0) r1A 0) r1B 0) r1C 0)
      r2T 0) r2A 0) r2B 0) r2C 0) r3T 0) r3A 0) r3B 0) r3C 0 = StWin (m := m) σ [] := rfl
  rw [hst] at hall
  refine (hall.mono ?_).out (by simp)
  simp (disch := decide) only [setR_other]
  have hlin : 16 * (6 * B + 2) ≤ cb B 128 2 :=
    Nat.le_trans (by have := cb_lin (B := B) 96 32 (Nat.le_refl B); unfold cb at *; omega)
      (cb_d (d := 1) (d' := 2) (by omega))
  unfold cb at hlin ⊢; omega

private def isMatchH {m : Nat} (win : List (QGate m)) (b2 : Fin m) : Bool :=
  match win with
  | [g0, g1, g2, g3] => (matchHCNOTH g0 g1 g2 g3 (.h b2)).isSome
  | _ => false

private theorem setMatchFlag_spec {m : Nat} (B : Nat) (hm : m ≤ B) (hB4 : 4 ≤ B)
    (b2 : Fin m) (σ : Regs NR) (p : Nat) (hc : Clean σ) (hM0 : σ rM = 0) (hG3 : σ rG3 = b2.val)
    (win : List (QGate m)) (hwin : win.length ≤ 4)
    (hs0 : σ r0T = slotTag win[0]? ∧ σ r0A = slotA win[0]? ∧ σ r0B = slotB win[0]? ∧ σ r0C = slotC win[0]?)
    (hs1 : σ r1T = slotTag win[1]? ∧ σ r1A = slotA win[1]? ∧ σ r1B = slotB win[1]? ∧ σ r1C = slotC win[1]?)
    (hs2 : σ r2T = slotTag win[2]? ∧ σ r2A = slotA win[2]? ∧ σ r2B = slotB win[2]? ∧ σ r2C = slotC win[2]?)
    (hs3 : σ r3T = slotTag win[3]? ∧ σ r3A = slotA win[3]? ∧ σ r3B = slotB win[3]? ∧ σ r3C = slotC win[3]?) :
    Runs w setMatchFlag σ p (setR σ rM (if isMatchH win b2 then 1 else 0)) p (cb B 2400 2) [] := by
  have b0 := slot_le B hm hB4 win[0]?
  have b1 := slot_le B hm hB4 win[1]?
  have b2' := slot_le B hm hB4 win[2]?
  have b3 := slot_le B hm hB4 win[3]?
  let σEnd := setR σ rM (if isMatchH win b2 then 1 else 0)
  have hFalse : isMatchH win b2 = false → σEnd = σ := fun hf => by
    simp only [σEnd, hf, Bool.false_eq_true, ↓reduceIte]; exact setR_of_eq σ rM 0 hM0
  have h1 := ifE_spec (w := w) B (eqK r0T 4)
    (ifE (eqK r1T 4) (ifE (eqK r2T 2) (ifE (eqK r3T 4) (checkPair r0C r1C r2A r2C (checkPair r3C rG3 r2A r2C (.inc rM))) .skip) .skip) .skip)
    .skip σ σEnd p p (cb B 2200 2) []
    (hc _ (by decide)) hc.tz
    ((eqK_good r0T 4 (by decide)).out rCF (by decide) tmps tmps_sub)
    (by simp [eqK, Ex.need])
    (eqK_allLe r0T 4 σ B (by omega) hB4)
    (fun hz0 => by
      have ht0 : σ r0T = 4 := (eqK_eval r0T 4 σ).mp hz0
      have h2 := ifE_spec (w := w) B (eqK r1T 4)
        (ifE (eqK r2T 2) (ifE (eqK r3T 4) (checkPair r0C r1C r2A r2C (checkPair r3C rG3 r2A r2C (.inc rM))) .skip) .skip)
        .skip σ σEnd p p (cb B 2000 2) []
        (hc _ (by decide)) hc.tz
        ((eqK_good r1T 4 (by decide)).out rCF (by decide) tmps tmps_sub)
        (by simp [eqK, Ex.need])
        (eqK_allLe r1T 4 σ B (by omega) hB4)
        (fun hz1 => by
          have ht1 : σ r1T = 4 := (eqK_eval r1T 4 σ).mp hz1
          have h3 := ifE_spec (w := w) B (eqK r2T 2)
            (ifE (eqK r3T 4) (checkPair r0C r1C r2A r2C (checkPair r3C rG3 r2A r2C (.inc rM))) .skip)
            .skip σ σEnd p p (cb B 1800 2) []
            (hc _ (by decide)) hc.tz
            ((eqK_good r2T 2 (by decide)).out rCF (by decide) tmps tmps_sub)
            (by simp [eqK, Ex.need])
            (eqK_allLe r2T 2 σ B (by omega) (by omega))
            (fun hz2 => by
              have ht2 : σ r2T = 2 := (eqK_eval r2T 2 σ).mp hz2
              have h4 := ifE_spec (w := w) B (eqK r3T 4)
                (checkPair r0C r1C r2A r2C (checkPair r3C rG3 r2A r2C (.inc rM)))
                .skip σ σEnd p p (cb B 1600 2) []
                (hc _ (by decide)) hc.tz
                ((eqK_good r3T 4 (by decide)).out rCF (by decide) tmps tmps_sub)
                (by simp [eqK, Ex.need])
                (eqK_allLe r3T 4 σ B (by omega) hB4)
                (fun hz3 => by
                  have ht3 : σ r3T = 4 := (eqK_eval r3T 4 σ).mp hz3
                  match hwinEq : win with
                  | [] => simp [slotTag] at hs0; omega
                  | [_] => simp [slotTag] at hs1; omega
                  | [_, _] => simp [slotTag] at hs2; omega
                  | [_, _, _] => simp [slotTag] at hs3; omega
                  | [g0, g1, g2, g3] =>
                    cases g0 <;> simp [slotTag] at hs0 <;> try omega
                    cases g1 <;> simp [slotTag] at hs1 <;> try omega
                    cases g2 <;> simp [slotTag] at hs2 <;> try omega
                    cases g3 <;> simp [slotTag] at hs3 <;> try omega
                    rename_i a1 a2 c0 t0 hct b1'
                    have hct' : σ r2A ≠ σ r2C := by
                      rw [hs2.2.1, hs2.2.2.2]; simp only [slotA, slotC]; exact fun h => hct (Fin.ext h)
                    refine (checkPair_spec B 700 r0C r1C r2A r2C (by decide) (by decide) (by decide) (by decide)
                      (checkPair r3C rG3 r2A r2C (.inc rM)) σ σEnd p hc
                      (by rw [hs0.2.2.2]; simp only [slotC]; have := a1.isLt; omega)
                      (by rw [hs1.2.2.2]; simp only [slotC]; have := a2.isLt; omega)
                      (by rw [hs2.2.1]; simp only [slotA]; have := c0.isLt; omega)
                      (by rw [hs2.2.2.2]; simp only [slotC]; have := t0.isLt; omega) hct'
                      (fun hp1 => by
                        refine (checkPair_spec B 10 r3C rG3 r2A r2C (by decide) (by decide) (by decide) (by decide)
                          (.inc rM) σ σEnd p hc
                          (by rw [hs3.2.2.2]; simp only [slotC]; have := b1'.isLt; omega)
                          (by rw [hG3]; have := b2.isLt; omega)
                          (by rw [hs2.2.1]; simp only [slotA]; have := c0.isLt; omega)
                          (by rw [hs2.2.2.2]; simp only [slotC]; have := t0.isLt; omega) hct'
                          (fun hp2 => by
                            have hmTrue : isMatchH [.h a1, .h a2, .cnot c0 t0 hct, .h b1'] b2 = true := by
                              rw [hs0.2.2.2, hs1.2.2.2, hs2.2.1, hs2.2.2.2] at hp1
                              rw [hs3.2.2.2, hG3, hs2.2.1, hs2.2.2.2] at hp2
                              simp only [slotA, slotC] at hp1 hp2
                              simp only [isMatchH, matchHCNOTH]
                              have h1' : ((a1 == c0 && a2 == t0) || (a1 == t0 && a2 == c0)) = true := by
                                rcases hp1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [Fin.ext h1, Fin.ext h2]
                              have h2' : ((b1' == c0 && b2 == t0) || (b1' == t0 && b2 == c0)) = true := by
                                rcases hp2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [Fin.ext h1, Fin.ext h2]
                              simp [h1', h2']
                            have hinc := Runs.inc (w := w) rM σ p
                            rw [hM0] at hinc
                            have heqEnd : setR σ rM 1 = σEnd := by simp [σEnd, hwinEq, hmTrue]
                            rw [heqEnd] at hinc
                            exact hinc.mono (Nat.le_trans (by decide) (le_cb B 10 2)))
                          (fun hnp2 => by
                            apply hFalse
                            simp only [isMatchH, matchHCNOTH]
                            have hf2 : ((b1' == c0 && b2 == t0) || (b1' == t0 && b2 == c0)) = false := by
                              cases h : ((b1' == c0 && b2 == t0) || (b1' == t0 && b2 == c0))
                              · rfl
                              · exfalso; apply hnp2
                                rw [hs3.2.2.2, hG3, hs2.2.1, hs2.2.2.2]; simp only [slotA, slotC]
                                simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
                                rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
                                · exact Or.inl ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩
                                · exact Or.inr ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩
                            simp [hf2])).mono (cb_c (by omega)))
                      (fun hnp1 => by
                        apply hFalse
                        simp only [isMatchH, matchHCNOTH]
                        have hf1 : ((a1 == c0 && a2 == t0) || (a1 == t0 && a2 == c0)) = false := by
                          cases h : ((a1 == c0 && a2 == t0) || (a1 == t0 && a2 == c0))
                          · rfl
                          · exfalso; apply hnp1
                            rw [hs0.2.2.2, hs1.2.2.2, hs2.2.1, hs2.2.2.2]; simp only [slotA, slotC]
                            simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
                            rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
                            · exact Or.inl ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩
                            · exact Or.inr ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩
                        simp [hf1])).mono (cb_c (by omega))
                  | _ :: _ :: _ :: _ :: _ :: _ => simp at hwin)
                (fun hnz3 => by
                  have hne3 : σ r3T ≠ 4 := fun h => hnz3 ((eqK_eval r3T 4 σ).mpr h)
                  rw [hFalse (by match win with | [g0, g1, g2, g3] => cases g3 <;> simp [isMatchH, matchHCNOTH, slotTag] at hs3 ⊢ <;> omega | [] | [_] | [_, _] | [_, _, _] => rfl | _ :: _ :: _ :: _ :: _ :: _ => simp at hwin)]
                  exact (Runs.skip σ p).mono (Nat.zero_le _))
              refine h4.mono ?_
              have hcEq : cb B (eqK r3T 4).cc (eqK r3T 4).dd ≤ cb B 150 2 := by
                simp only [eqK, Ex.cc, Ex.dd]; exact Nat.le_trans (cb_c (by omega)) (cb_d (d := 1) (d' := 2) (by omega))
              have h6B : 6 * B + 6 ≤ cb B 12 2 := Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (cb_d (d := 1) (d' := 2) (by omega))
              unfold cb at hcEq h6B ⊢; omega)
            (fun hnz2 => by
              have hne2 : σ r2T ≠ 2 := fun h => hnz2 ((eqK_eval r2T 2 σ).mpr h)
              rw [hFalse (by match win with | [g0, g1, g2, g3] => cases g2 <;> simp [isMatchH, matchHCNOTH, slotTag] at hs2 ⊢ <;> omega | [] | [_] | [_, _] | [_, _, _] => rfl | _ :: _ :: _ :: _ :: _ :: _ => simp at hwin)]
              exact (Runs.skip σ p).mono (Nat.zero_le _))
          refine h3.mono ?_
          have hcEq : cb B (eqK r2T 2).cc (eqK r2T 2).dd ≤ cb B 150 2 := by
            simp only [eqK, Ex.cc, Ex.dd]; exact Nat.le_trans (cb_c (by omega)) (cb_d (d := 1) (d' := 2) (by omega))
          have h6B : 6 * B + 6 ≤ cb B 12 2 := Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (cb_d (d := 1) (d' := 2) (by omega))
          unfold cb at hcEq h6B ⊢; omega)
        (fun hnz1 => by
          have hne1 : σ r1T ≠ 4 := fun h => hnz1 ((eqK_eval r1T 4 σ).mpr h)
          rw [hFalse (by match win with | [g0, g1, g2, g3] => cases g1 <;> simp [isMatchH, matchHCNOTH, slotTag] at hs1 ⊢ <;> omega | [] | [_] | [_, _] | [_, _, _] => rfl | _ :: _ :: _ :: _ :: _ :: _ => simp at hwin)]
          exact (Runs.skip σ p).mono (Nat.zero_le _))
      refine h2.mono ?_
      have hcEq : cb B (eqK r1T 4).cc (eqK r1T 4).dd ≤ cb B 150 2 := by
        simp only [eqK, Ex.cc, Ex.dd]; exact Nat.le_trans (cb_c (by omega)) (cb_d (d := 1) (d' := 2) (by omega))
      have h6B : 6 * B + 6 ≤ cb B 12 2 := Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (cb_d (d := 1) (d' := 2) (by omega))
      unfold cb at hcEq h6B ⊢; omega)
    (fun hnz0 => by
      have hne0 : σ r0T ≠ 4 := fun h => hnz0 ((eqK_eval r0T 4 σ).mpr h)
      rw [hFalse (by match win with | [g0, g1, g2, g3] => cases g0 <;> simp [isMatchH, matchHCNOTH, slotTag] at hs0 ⊢ <;> omega | [] | [_] | [_, _] | [_, _, _] => rfl | _ :: _ :: _ :: _ :: _ :: _ => simp at hwin)]
      exact (Runs.skip σ p).mono (Nat.zero_le _))
  refine h1.mono ?_
  have hcEq : cb B (eqK r0T 4).cc (eqK r0T 4).dd ≤ cb B 150 2 := by
    simp only [eqK, Ex.cc, Ex.dd]; exact Nat.le_trans (cb_c (by omega)) (cb_d (d := 1) (d' := 2) (by omega))
  have h6B : 6 * B + 6 ≤ cb B 12 2 := Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (cb_d (d := 1) (d' := 2) (by omega))
  unfold cb at hcEq h6B ⊢; omega

private theorem flushSlots_eq {m : Nat} (win : List (QGate m)) (hwin : win.length ≤ 4) :
    optOut win[0]? ++ (optOut win[1]? ++ (optOut win[2]? ++ optOut win[3]?)) =
    encodeQuantumGates win := by
  match win with
  | [] => rfl
  | [g0] => simp [optOut, encodeQuantumGates]
  | [g0, g1] => simp [optOut, encodeQuantumGates]
  | [g0, g1, g2] => simp [optOut, encodeQuantumGates]
  | [g0, g1, g2, g3] => simp [optOut, encodeQuantumGates]
  | _ :: _ :: _ :: _ :: _ :: _ => simp at hwin

private theorem StWin_eq {m : Nat} {ρ1 ρ2 : Regs NR} (win : List (QGate m))
    (h : ∀ r : Rg, r.val < 3 ∨ r.val > 18 → ρ1 r = ρ2 r) :
    StWin ρ1 win = StWin ρ2 win := by
  funext j
  by_cases hj : j.val < 3 ∨ j.val > 18
  · rw [StWin_other _ _ j hj, StWin_other _ _ j hj]; exact h j hj
  · simp only [StWin, putSlot, setR]
    rcases j with ⟨jv, hjv⟩
    match jv with
    | 0 | 1 | 2 | _ + 19 => simp at hj
    | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 => rfl

private theorem elimStep_aux {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (hm : n + c.ancillas ≤ B) (hB4 : 4 ≤ B) (ρ1 : Regs NR) (hc1 : Clean ρ1)
    (hM0 : ρ1 rM = 0)
    (win : List (QGate (n + c.ancillas))) (hwin : win.length ≤ 4)
    (g : QGate (n + c.ancillas)) (p : Nat) :
    let w := encodeQuantumCircuit c
    let ρg := match g with
      | .x t => setR (setR (StWin ρ1 win) rFL 1) rG3 t.val
      | .cnot c0 t _ => setR (setR (setR (StWin ρ1 win) rFL 1) rG1 c0.val) rG3 t.val
      | .toffoli c1 c2 t _ _ => setR (setR (setR (setR (StWin ρ1 win) rFL 1) rG1 c1.val) rG2 c2.val) rG3 t.val
      | .h t => setR (setR (StWin ρ1 win) rFL 1) rG3 t.val
    let win' := nxElim g win
    let out' := outElim g win
    let ρg' := match g with
      | .x t => setR (setR (StWin ρ1 win') rFL 1) rG3 t.val
      | .cnot c0 t _ => setR (setR (setR (StWin ρ1 win') rFL 1) rG1 c0.val) rG3 t.val
      | .toffoli c1 c2 t _ _ => setR (setR (setR (setR (StWin ρ1 win') rFL 1) rG1 c1.val) rG2 c2.val) rG3 t.val
      | .h t => setR (setR (StWin ρ1 win') rFL 1) rG3 t.val
    Runs w (match g with
      | .x _ => shiftAndPush 1 (.const 0) (.const 0) (.reg rG3)
      | .cnot _ _ _ => shiftAndPush 2 (.reg rG1) (.const 0) (.reg rG3)
      | .toffoli _ _ _ _ _ => shiftAndPush 3 (.reg rG1) (.reg rG2) (.reg rG3)
      | .h _ => .seq setMatchFlag (.ifZ rM (shiftAndPush 4 (.const 0) (.const 0) (.reg rG3))
          (.seq (.dec rM) (.seq (emitQCNOT r2C r2A) clearAllSlots))))
      ρg p ρg' p (cb B 6000 2) out' := by
  intro w ρg win' out' ρg'
  have hStc : Clean (StWin ρ1 win) := StWin_clean hc1 win
  have hSlots : ∀ (σ : Regs NR), (∀ r : Rg, 3 ≤ r.val → r.val ≤ 18 → σ r = StWin ρ1 win r) →
      (σ r0T = slotTag win[0]? ∧ σ r0A = slotA win[0]? ∧ σ r0B = slotB win[0]? ∧ σ r0C = slotC win[0]?) ∧
      (σ r1T = slotTag win[1]? ∧ σ r1A = slotA win[1]? ∧ σ r1B = slotB win[1]? ∧ σ r1C = slotC win[1]?) ∧
      (σ r2T = slotTag win[2]? ∧ σ r2A = slotA win[2]? ∧ σ r2B = slotB win[2]? ∧ σ r2C = slotC win[2]?) ∧
      (σ r3T = slotTag win[3]? ∧ σ r3A = slotA win[3]? ∧ σ r3B = slotB win[3]? ∧ σ r3C = slotC win[3]?) := by
    intro σ h
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
      rw [h _ (by decide) (by decide)] <;> simp (disch := decide) only [StWin, putSlot, setR_other, setR_same]
  have hNe : ∀ (r q : Rg), 3 ≤ r.val → r.val ≤ 18 → q.val ≥ 55 → r ≠ q := fun r q h1 h2 h3 heq => by subst heq; omega
  cases g with
  | x t =>
    have hs := hSlots ρg (fun r h1 h2 => by
      dsimp [ρg]; rw [setR_other _ _ (hNe r rG3 h1 h2 (by decide)), setR_other _ _ (hNe r rFL h1 h2 (by decide))])
    have hsh := shiftAndPush_spec (w := w) B hm hB4 (.x t) (.const 0) (.const 0) (.reg rG3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by intro _ h; cases h) (by intro _ h; cases h) (by intro r h; simp [Ex.regs] at h; subst h; decide)
      ρg p ((hStc.setR rFL (by decide) _).setR rG3 (by decide) _) win hwin hs.1 hs.2.1 hs.2.2.1 hs.2.2.2
      rfl rfl (by simp (disch := decide) only [ρg, Ex.eval, setR_same, slotC])
      (by simp [Ex.AllLe]) (by simp [Ex.AllLe]) (by simp (disch := decide) only [ρg, Ex.AllLe, setR_same]; have := t.isLt; omega)
    have hwinEq : pushWin win (.x t) = win' := by
      dsimp only [win', nxElim, pushWin]; match win with | [] | [_] | [_, _] | [_, _, _] => rfl | [g0, g1, g2, g3] => cases g0 <;> cases g1 <;> cases g2 <;> cases g3 <;> rfl | _ :: _ :: _ :: _ :: _ :: _ => simp at hwin
    have houtEq : pushOut win = out' := by
      dsimp only [out', outElim, pushOut]; match win with | [] | [_] | [_, _] | [_, _, _] => rfl | [g0, g1, g2, g3] => cases g0 <;> cases g1 <;> cases g2 <;> cases g3 <;> rfl | _ :: _ :: _ :: _ :: _ :: _ => simp at hwin
    have hstEq : StWin ρg (pushWin win (.x t)) = ρg' := by
      rw [hwinEq]; funext j; dsimp [ρg, ρg']
      by_cases hj : j.val < 3 ∨ j.val > 18
      · rw [StWin_other _ _ j hj]; simp only [setR]
        split; · rfl
        split; · rfl
        exact (StWin_other _ _ j hj).trans (StWin_other _ _ j hj).symm
      · rcases j with ⟨jv, hjv⟩
        match jv with
        | 0 | 1 | 2 | _ + 19 => simp at hj
        | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 => rfl
    rw [hstEq, houtEq] at hsh
    exact hsh.mono (cb_c (by omega))
  | cnot c0 t hct =>
    have hs := hSlots ρg (fun r h1 h2 => by
      dsimp [ρg]
      rw [setR_other _ _ (hNe r rG3 h1 h2 (by decide)), setR_other _ _ (hNe r rG1 h1 h2 (by decide)), setR_other _ _ (hNe r rFL h1 h2 (by decide))])
    have hsh := shiftAndPush_spec (w := w) B hm hB4 (.cnot c0 t hct) (.reg rG1) (.const 0) (.reg rG3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by intro r h; simp [Ex.regs] at h; subst h; decide) (by intro _ h; cases h) (by intro r h; simp [Ex.regs] at h; subst h; decide)
      ρg p (((hStc.setR rFL (by decide) _).setR rG1 (by decide) _).setR rG3 (by decide) _) win hwin hs.1 hs.2.1 hs.2.2.1 hs.2.2.2
      (by simp (disch := decide) only [ρg, Ex.eval, setR_other, setR_same, slotA]) rfl
      (by simp (disch := decide) only [ρg, Ex.eval, setR_same, slotC])
      (by simp (disch := decide) only [ρg, Ex.AllLe, setR_other, setR_same]; have := c0.isLt; omega)
      (by simp [Ex.AllLe]) (by simp (disch := decide) only [ρg, Ex.AllLe, setR_same]; have := t.isLt; omega)
    have hwinEq : pushWin win (.cnot c0 t hct) = win' := by
      dsimp only [win', nxElim, pushWin]; match win with | [] | [_] | [_, _] | [_, _, _] => rfl | [g0, g1, g2, g3] => cases g0 <;> cases g1 <;> cases g2 <;> cases g3 <;> rfl | _ :: _ :: _ :: _ :: _ :: _ => simp at hwin
    have houtEq : pushOut win = out' := by
      dsimp only [out', outElim, pushOut]; match win with | [] | [_] | [_, _] | [_, _, _] => rfl | [g0, g1, g2, g3] => cases g0 <;> cases g1 <;> cases g2 <;> cases g3 <;> rfl | _ :: _ :: _ :: _ :: _ :: _ => simp at hwin
    have hstEq : StWin ρg (pushWin win (.cnot c0 t hct)) = ρg' := by
      rw [hwinEq]; funext j; dsimp [ρg, ρg']
      by_cases hj : j.val < 3 ∨ j.val > 18
      · rw [StWin_other _ _ j hj]; simp only [setR]
        split; · rfl
        split; · rfl
        split; · rfl
        exact (StWin_other _ _ j hj).trans (StWin_other _ _ j hj).symm
      · rcases j with ⟨jv, hjv⟩
        match jv with
        | 0 | 1 | 2 | _ + 19 => simp at hj
        | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 => rfl
    rw [hstEq, houtEq] at hsh
    exact hsh.mono (cb_c (by omega))
  | toffoli c1 c2 t h1 h2 =>
    have hs := hSlots ρg (fun r h1' h2' => by
      dsimp [ρg]
      rw [setR_other _ _ (hNe r rG3 h1' h2' (by decide)), setR_other _ _ (hNe r rG2 h1' h2' (by decide)),
          setR_other _ _ (hNe r rG1 h1' h2' (by decide)), setR_other _ _ (hNe r rFL h1' h2' (by decide))])
    have hsh := shiftAndPush_spec (w := w) B hm hB4 (.toffoli c1 c2 t h1 h2) (.reg rG1) (.reg rG2) (.reg rG3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by intro r h; simp [Ex.regs] at h; subst h; decide)
      (by intro r h; simp [Ex.regs] at h; subst h; decide)
      (by intro r h; simp [Ex.regs] at h; subst h; decide)
      ρg p ((((hStc.setR rFL (by decide) _).setR rG1 (by decide) _).setR rG2 (by decide) _).setR rG3 (by decide) _) win hwin hs.1 hs.2.1 hs.2.2.1 hs.2.2.2
      (by simp (disch := decide) only [ρg, Ex.eval, setR_other, setR_same, slotA])
      (by simp (disch := decide) only [ρg, Ex.eval, setR_other, setR_same, slotB])
      (by simp (disch := decide) only [ρg, Ex.eval, setR_same, slotC])
      (by simp (disch := decide) only [ρg, Ex.AllLe, setR_other, setR_same]; have := c1.isLt; omega)
      (by simp (disch := decide) only [ρg, Ex.AllLe, setR_other, setR_same]; have := c2.isLt; omega)
      (by simp (disch := decide) only [ρg, Ex.AllLe, setR_same]; have := t.isLt; omega)
    have hwinEq : pushWin win (.toffoli c1 c2 t h1 h2) = win' := by
      dsimp only [win', nxElim, pushWin]; match win with | [] | [_] | [_, _] | [_, _, _] => rfl | [g0, g1, g2, g3] => cases g0 <;> cases g1 <;> cases g2 <;> cases g3 <;> rfl | _ :: _ :: _ :: _ :: _ :: _ => simp at hwin
    have houtEq : pushOut win = out' := by
      dsimp only [out', outElim, pushOut]; match win with | [] | [_] | [_, _] | [_, _, _] => rfl | [g0, g1, g2, g3] => cases g0 <;> cases g1 <;> cases g2 <;> cases g3 <;> rfl | _ :: _ :: _ :: _ :: _ :: _ => simp at hwin
    have hstEq : StWin ρg (pushWin win (.toffoli c1 c2 t h1 h2)) = ρg' := by
      rw [hwinEq]; funext j; dsimp [ρg, ρg']
      by_cases hj : j.val < 3 ∨ j.val > 18
      · rw [StWin_other _ _ j hj]; simp only [setR]
        split; · rfl
        split; · rfl
        split; · rfl
        split; · rfl
        exact (StWin_other _ _ j hj).trans (StWin_other _ _ j hj).symm
      · rcases j with ⟨jv, hjv⟩
        match jv with
        | 0 | 1 | 2 | _ + 19 => simp at hj
        | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 => rfl
    rw [hstEq, houtEq] at hsh
    exact hsh.mono (cb_c (by omega))
  | h b2 =>
    have hs := hSlots ρg (fun r h1 h2 => by
      dsimp [ρg]; rw [setR_other _ _ (hNe r rG3 h1 h2 (by decide)), setR_other _ _ (hNe r rFL h1 h2 (by decide))])
    have hc_g : Clean ρg := (hStc.setR rFL (by decide) _).setR rG3 (by decide) _
    have hMg : ρg rM = 0 := by simp (disch := decide) only [ρg, StWin, putSlot, setR_other]; exact hM0
    have hG3g : ρg rG3 = b2.val := by simp (disch := decide) only [ρg, setR_same]
    have hf := setMatchFlag_spec (w := w) B hm hB4 b2 ρg p hc_g hMg hG3g win hwin hs.1 hs.2.1 hs.2.2.1 hs.2.2.2
    cases hmB : isMatchH win b2 with
    | false =>
      simp only [hmB, Bool.false_eq_true, ↓reduceIte] at hf
      rw [setR_of_eq ρg rM 0 hMg] at hf
      have hsh := shiftAndPush_spec (w := w) B hm hB4 (.h b2) (.const 0) (.const 0) (.reg rG3)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by intro _ h; cases h) (by intro _ h; cases h) (by intro r h; simp [Ex.regs] at h; subst h; decide)
        ρg p hc_g win hwin hs.1 hs.2.1 hs.2.2.1 hs.2.2.2
        rfl rfl (by simp only [Ex.eval, hG3g, slotC])
        (by simp [Ex.AllLe]) (by simp [Ex.AllLe]) (by simp only [Ex.AllLe, hG3g]; have := b2.isLt; omega)
      have hwinEq : pushWin win (.h b2) = win' := by
        dsimp only [win', nxElim, pushWin]; match win with
        | [] | [_] | [_, _] | [_, _, _] => rfl
        | [g0, g1, g2, g3] =>
          simp only [isMatchH] at hmB
          cases hmc : matchHCNOTH g0 g1 g2 g3 (.h b2) with
          | none => simp [hmc]
          | some _ => simp [hmc] at hmB
        | _ :: _ :: _ :: _ :: _ :: _ => simp at hwin
      have houtEq : pushOut win = out' := by
        dsimp only [out', outElim, pushOut]; match win with
        | [] | [_] | [_, _] | [_, _, _] => rfl
        | [g0, g1, g2, g3] =>
          simp only [isMatchH] at hmB
          cases hmc : matchHCNOTH g0 g1 g2 g3 (.h b2) with
          | none => simp [hmc]
          | some _ => simp [hmc] at hmB
        | _ :: _ :: _ :: _ :: _ :: _ => simp at hwin
      have hstEq : StWin ρg (pushWin win (.h b2)) = ρg' := by
        rw [hwinEq]; funext j; dsimp [ρg, ρg']
        by_cases hj : j.val < 3 ∨ j.val > 18
        · rw [StWin_other _ _ j hj]; simp only [setR]
          split; · rfl
          split; · rfl
          exact (StWin_other _ _ j hj).trans (StWin_other _ _ j hj).symm
        · rcases j with ⟨jv, hjv⟩
          match jv with
          | 0 | 1 | 2 | _ + 19 => simp at hj
          | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 => rfl
      rw [hstEq, houtEq] at hsh
      refine ((hf.seq (Runs.ifZT hMg hsh)).mono ?_).out (by simp)
      have h1 : 10 ≤ cb B 10 2 := le_cb B 10 2; unfold cb at h1 ⊢; omega
    | true =>
      simp only [hmB, ↓reduceIte] at hf
      match hwinM : win with
      | [] | [_] | [_, _] | [_, _, _] => simp [isMatchH] at hmB
      | [g0, g1, g2, g3] =>
        simp only [isMatchH] at hmB
        cases hmc : matchHCNOTH g0 g1 g2 g3 (.h b2) with
        | none => simp [hmc] at hmB
        | some gRev =>
          cases g0 <;> cases g1 <;> cases g2 <;> cases g3 <;> simp [matchHCNOTH] at hmc
          rename_i a1 a2 c0 t0 hct b1'
          rcases hmc with ⟨hmCond, hgRev⟩
          subst hgRev
          have hwinEq : win' = [] := by
            simp [win', hwinM, nxElim, matchHCNOTH, hmCond]
          have houtEq : out' = encodeQuantumGate (.cnot t0 c0 hct.symm) := by
            simp [out', hwinM, outElim, matchHCNOTH, hmCond]
          let ρm := setR ρg rM 1
          have hDec : Runs w (.dec rM) ρm p ρg p 2 [] := by
            have hd := Runs.dec (w := w) rM ρm p
            simp only [ρm, setR_same] at hd
            have heq : setR (setR ρg rM 1) rM 0 = ρg := by
              funext j; by_cases hj : j = rM
              · subst hj; simp [setR_same, hMg]
              · simp [setR_other _ _ hj]
            rw [heq] at hd; exact hd
          have hEm := emitQCNOT_spec (w := w) B r2C r2A (by decide) (by decide) ρg p hc_g
            (by rw [hs.2.2.1.2.2.2]; simp [slotC]; have := t0.isLt; omega)
            (by rw [hs.2.2.1.2.1]; simp [slotA]; have := c0.isLt; omega)
          rw [hs.2.2.1.2.2.2, hs.2.2.1.2.1] at hEm
          simp [slotA, slotC] at hEm
          have hCl := clearAllSlots_spec (w := w) B hm hB4 ρg p [.h a1, .h a2, .cnot c0 t0 hct, .h b1']
            hs.1 hs.2.1 hs.2.2.1 hs.2.2.2
          have hstEq : StWin (m := n + c.ancillas) ρg [] = ρg' := by
            funext j; dsimp [ρg, ρg']; rw [hwinEq]
            by_cases hj : j.val < 3 ∨ j.val > 18
            · rw [StWin_other _ _ j hj]; simp only [setR]
              split; · rfl
              split; · rfl
              exact (StWin_other _ _ j hj).trans (StWin_other _ _ j hj).symm
            · rcases j with ⟨jv, hjv⟩
              match jv with
              | 0 | 1 | 2 | _ + 19 => simp at hj
              | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 => rfl
          rw [hstEq] at hCl
          have hbranch := hDec.seq (hEm.seq hCl)
          refine ((hf.seq (Runs.ifZF (by simp [setR_same]) hbranch)).mono ?_).out ?_
          · have h1 : 10 ≤ cb B 10 2 := le_cb B 10 2
            have hd1 : cb B 220 1 ≤ cb B 220 2 := cb_d (d := 1) (d' := 2) (by omega)
            unfold cb at h1 hd1 ⊢; omega
          · rw [houtEq]; simp [encodeQuantumGate]
      | _ :: _ :: _ :: _ :: _ :: _ => simp at hwin

theorem elimEmitter_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (hB : n + c.ancillas + c.gates.length + (encodeQuantumCircuit c).length + 10 ≤ B) :
    ∃ ρ p, Runs (encodeQuantumCircuit c) elimEmitter (regs0 NR n)
      (encodeQuantumCircuit c).length ρ p (cb B 13000 3)
      (encodeQuantumCircuit (elimHCNOTHCircuit c)) := by
  let w := encodeQuantumCircuit c
  have hm : n + c.ancillas ≤ B := by omega
  have hB4 : 4 ≤ B := by omega
  have hout : c.output.val ≤ B := by have := c.output.isLt; omega
  have hAnc : c.ancillas ≤ B := by omega
  have hW : w.length ≤ B := by dsimp [w]; omega
  have hL : c.gates.length + 1 ≤ B := by omega
  have s1 := readHdr_spec c B rAnc rOut (by decide) (by decide) (by decide)
    (regs0 NR n) w.length (regs0_clean n) (regs0_ne_zero n rAnc (by decide))
    (regs0_ne_zero n rOut (by decide)) hW hAnc hout
  let ρ1 := setR (setR (regs0 NR n) rAnc c.ancillas) rOut c.output.val
  have hc1 : Clean ρ1 := ((regs0_clean n).setR rAnc (by decide) _).setR rOut (by decide) _
  have s2 := emitQHeader_spec (w := w) B rAnc rOut (by decide) (by decide) ρ1
    (encodeHeader c.ancillas c.output.val).length hc1
    (by simp (disch := decide) only [ρ1, setR_other, setR_same]; exact hAnc)
    (by simp (disch := decide) only [ρ1, setR_same]; exact hout)
  simp (disch := decide) only [ρ1, setR_other, setR_same] at s2
  have hρ1_slots : StWin ρ1 ([] : List (QGate (n + c.ancillas))) = ρ1 := by
    funext j
    by_cases hj : j.val < 3 ∨ j.val > 18
    · exact StWin_other ρ1 [] j hj
    · rcases j with ⟨jv, hjv⟩
      match jv with
      | 0 | 1 | 2 | _ + 19 => simp at hj
      | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 =>
        rfl
  have hM0 : ρ1 rM = 0 := by simp (disch := decide) only [ρ1, setR_other]; exact regs0_ne_zero n rM (by decide)
  have h0s : ρ1 rFL = 0 ∧ ρ1 rG1 = 0 ∧ ρ1 rG2 = 0 ∧ ρ1 rG3 = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp (disch := decide) only [ρ1, setR_other] <;> exact regs0_ne_zero n _ (by decide)
  have s3 := scan_spec (w := w) B 6000 2 (Nat.le_refl 2)
    (shiftAndPush 1 (.const 0) (.const 0) (.reg rG3))
    (shiftAndPush 2 (.reg rG1) (.const 0) (.reg rG3))
    (shiftAndPush 3 (.reg rG1) (.reg rG2) (.reg rG3))
    (.seq setMatchFlag (.ifZ rM (shiftAndPush 4 (.const 0) (.const 0) (.reg rG3))
      (.seq (.dec rM) (.seq (emitQCNOT r2C r2A) clearAllSlots))))
    (StWin ρ1) nxElim outElim
    (fun win => StWin_clean hc1 win)
    (fun win => by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp (disch := decide) only [StWin, putSlot, setR_other] <;> exact (by first | exact h0s.1 | exact h0s.2.1 | exact h0s.2.2.1 | exact h0s.2.2.2))
    hm (fun _ win => win.length ≤ 4)
    (fun g _ win h => nxElim_len g win h)
    (fun _ win t p h => elimStep_aux c B hm hB4 ρ1 hc1 hM0 win h (.x t) p)
    (fun _ win c0 t hct p h => elimStep_aux c B hm hB4 ρ1 hc1 hM0 win h (.cnot c0 t hct) p)
    (fun _ win c1 c2 t h1 h2 p h => elimStep_aux c B hm hB4 ρ1 hc1 hM0 win h (.toffoli c1 c2 t h1 h2) p)
    (fun _ win t p h => elimStep_aux c B hm hB4 ρ1 hc1 hM0 win h (.h t) p)
    c.gates [] (encodeHeader c.ancillas c.output.val) rfl hL (by simp)
  rw [hρ1_slots] at s3
  let winFin := scanFold nxElim c.gates []
  have hwinFin : winFin.length ≤ 4 := by
    have hgen : ∀ (gs win : List (QGate (n + c.ancillas))), win.length ≤ 4 → (scanFold nxElim gs win).length ≤ 4 := by
      intro gs; induction gs with
      | nil => intro win h; exact h
      | cons g rest ih => intro win h; exact ih (nxElim g win) (nxElim_len g win h)
    exact hgen c.gates [] (by simp)
  have hsf := StWin_clean hc1 winFin
  have hF0 := emitSlot_spec (w := w) B r0T r0A r0B r0C (by decide) (by decide) (by decide) (by decide)
    (StWin ρ1 winFin) w.length hsf hB4 hm winFin[0]?
    (by simp (disch := decide) only [StWin, putSlot, setR_other, setR_same])
    (by simp (disch := decide) only [StWin, putSlot, setR_other, setR_same])
    (by simp (disch := decide) only [StWin, putSlot, setR_other, setR_same])
    (by simp (disch := decide) only [StWin, putSlot, setR_other, setR_same])
  have hF1 := emitSlot_spec (w := w) B r1T r1A r1B r1C (by decide) (by decide) (by decide) (by decide)
    (StWin ρ1 winFin) w.length hsf hB4 hm winFin[1]?
    (by simp (disch := decide) only [StWin, putSlot, setR_other, setR_same])
    (by simp (disch := decide) only [StWin, putSlot, setR_other, setR_same])
    (by simp (disch := decide) only [StWin, putSlot, setR_other, setR_same])
    (by simp (disch := decide) only [StWin, putSlot, setR_other, setR_same])
  have hF2 := emitSlot_spec (w := w) B r2T r2A r2B r2C (by decide) (by decide) (by decide) (by decide)
    (StWin ρ1 winFin) w.length hsf hB4 hm winFin[2]?
    (by simp (disch := decide) only [StWin, putSlot, setR_other, setR_same])
    (by simp (disch := decide) only [StWin, putSlot, setR_other, setR_same])
    (by simp (disch := decide) only [StWin, putSlot, setR_other, setR_same])
    (by simp (disch := decide) only [StWin, putSlot, setR_other, setR_same])
  have hF3 := emitSlot_spec (w := w) B r3T r3A r3B r3C (by decide) (by decide) (by decide) (by decide)
    (StWin ρ1 winFin) w.length hsf hB4 hm winFin[3]?
    (by simp (disch := decide) only [StWin, putSlot, setR_other, setR_same])
    (by simp (disch := decide) only [StWin, putSlot, setR_other, setR_same])
    (by simp (disch := decide) only [StWin, putSlot, setR_other, setR_same])
    (by simp (disch := decide) only [StWin, putSlot, setR_same])
  have hFlush := hF0.seq (hF1.seq (hF2.seq hF3))
  have hAll := s1.seq (s2.seq (s3.seq hFlush))
  refine ⟨StWin ρ1 winFin, w.length, (hAll.mono ?_).out ?_⟩
  · have hd1 : cb B 220 1 ≤ cb B 220 3 := cb_d (d := 1) (d' := 3) (by omega)
    have hd2 : cb B 5210 2 ≤ cb B 5210 3 := cb_d (d := 2) (d' := 3) (by omega)
    simp only [Nat.reduceAdd, cb] at hd1 hd2 ⊢; omega
  · simp only [List.nil_append, encodeQuantumCircuit, elimHCNOTHCircuit]
    congr 1
    rw [flushSlots_eq winFin hwinFin]
    exact scanOut_elim c.gates [] (by simp)

end ElimProof

theorem elimHCNOTH_pUniform (f : QuantumFamily)
    (hU : Uniformity.pUniform.quantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hG : PolyBounded (fun n => (f n).gates.length)) :
    Uniformity.pUniform.quantum (fun n => elimHCNOTHCircuit (f n)) := by
  exact polyTime_of_emitter (fun {_} c => elimHCNOTHCircuit c) elimEmitter 13000 3
    (fun c B hB => elimEmitter_spec c B hB) f hU hAnc hG

end ReduceHUniform
end PvsBQP