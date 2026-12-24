/-
  Stage4RMEmitGcdWitnessFull.lean — Stage 4: Tiered RM Emitters and `PUniformQuantum` for
  `gcdWitnessCheckG` and `evenOrGcdWitnessG`

  Builds on `Stage4RMEmitGcdClean` and `Stage4RMEmitGcdWitness` (`Stmt 37`):
  - Section 1: Generic `Stmt 37` arithmetic helpers (`addMulLin37`, `addGcdSize`, `addDivCheckSize`)
  - Section 2: State-preserving `gcdWitnessCheckG` emitter (`emitGcdWitnessAt_spec`, Tier 0 = `0..9`)
  - Section 3: State-preserving `evenFactorCheckG` (`emitEvenFactorCheckAt_spec`, Tier 0 = `0..9`)
    and `orAccumG` (`emitOrAccumAt_spec`, `Stmt 25`) emitters
  - Section 4: State-preserving `evenOrGcdWitnessG` emitter (`emitEvenOrGcdWitnessAt_spec`, Tier 0 = `0..7`)
  - Section 5: End-to-end `PUniformQuantum` theorems for `gcdWitnessCheckFamily` and
    `evenOrGcdWitnessFamily` via `Stage4PolySize.polyTime_of_rm`

  Zero `sorry`, zero `admit`, zero `native_decide`.
-/
import Stage4RMEmitGcdWitness

namespace PvsBQP.Stage4.RMEmitGcdWitnessFull

open PvsBQP
open PvsBQP.RM
open PvsBQP.Stage4
open PvsBQP.Stage4.Arith
open PvsBQP.Stage4.PolySize
open PvsBQP.Stage4.DivVerify
open PvsBQP.Stage4.GcdAG
open PvsBQP.Stage4.CFAG
open PvsBQP.Stage4.PostProc
open PvsBQP.Stage4.RMEmit
open PvsBQP.Stage4.RMEmitAG
open PvsBQP.Stage4.RMEmitAnd
open PvsBQP.Stage4.RMEmitArith
open PvsBQP.Stage4.RMEmitDiv
open PvsBQP.Stage4.RMEmitDivFull
open PvsBQP.Stage4.RMEmitDivCheck
open PvsBQP.Stage4.RMEmitGcd
open PvsBQP.Stage4.RMEmitGcdFull
open PvsBQP.Stage4.RMEmitGcdEuclid
open PvsBQP.Stage4.RMEmitGcdClean
open PvsBQP.Stage4.RMEmitGcdWitness

/-! ## 0. Local combinators and closed-form size lemmas -/

private theorem runs_seq {k : Nat} {w : List OutSym} {s1 s2 : Stmt k}
    {ρ0 ρ1 ρ2 : Regs k} {p0 p1 p2 b1 b2 : Nat} {o1 o2 : List OutSym}
    (h1 : Runs w s1 ρ0 p0 ρ1 p1 b1 o1) (h2 : Runs w s2 ρ1 p1 ρ2 p2 b2 o2) :
    Runs w (.seq s1 s2) ρ0 p0 ρ2 p2 (b1 + b2) (o1 ++ o2) := by
  obtain ⟨c1, hc1, e1⟩ := h1; obtain ⟨c2, hc2, e2⟩ := h2
  exact ⟨c1 + c2, Nat.add_le_add hc1 hc2, Exec.seq e1 e2⟩

private theorem runs_mono {k : Nat} {w : List OutSym} {s : Stmt k}
    {ρ0 ρ1 : Regs k} {p0 p1 b1 b2 : Nat} {out : List OutSym}
    (h : b1 ≤ b2) (hr : Runs w s ρ0 p0 ρ1 p1 b1 out) :
    Runs w s ρ0 p0 ρ1 p1 b2 out := by
  obtain ⟨c, hc, e⟩ := hr; exact ⟨c, Nat.le_trans hc h, e⟩

private theorem fin38_ne_of_lt {a b : Fin 38} (h : a.val < b.val) : a ≠ b :=
  Fin.ne_of_val_ne (Nat.ne_of_lt h)

private theorem setR38_ne {ρ : Regs 37} {r i : Fin 38} {v : Nat}
    (h : i.val ≠ r.val) : setR ρ r v i = ρ i :=
  setR_other ρ v (Fin.ne_of_val_ne h)

theorem divCheckSize_closed (W : Nat) :
    divCheckSize W = 13 * (W + 1) + 11 + (W + 1) * (5 * (W + 1) + 1) := by
  have hdz := divSize_closed W
  unfold divCheckSize dcOffAnd dcOffFlags dcOffZ dcOffDiv dcOffG3 dcOffG2 dcOffG1 geqSize
  omega

theorem gcdSize_closed (W : Nat) :
    gcdSize W = 4 * (W + 1) + 1 + 2 * (W + 1) * euSize W := rfl

theorem eogOffGcd_closed (W : Nat) :
    eogOffGcd W = 8 * (W + 1) + 10 := by
  unfold eogOffGcd; rw [evenCheckSize_closed]; omega

/-! ## 1. Generic `Stmt 37` arithmetic helpers (`addMulLin37`, `addGcdSize`, `addDivCheckSize`) -/

/-- Add `(ρ rCnt) * (c * ρ rBase + d)` to `rDst`, zeroing `rCnt`, using zeroed `rTmp`. -/
private def addMulLin37 (rBase rCnt rDst rTmp : Fin 38) (c d : Nat) : Stmt 37 :=
  .whileNZ rCnt (.seq (.dec rCnt) (.seq (addCopies rBase rDst rTmp c) (addIncs rDst d)))

private theorem addMulLin37_spec {m : Nat} {w : List OutSym}
    (rBase rCnt rDst rTmp : Fin 38)
    (hBC : rBase ≠ rCnt) (hBD : rBase ≠ rDst) (hBT : rBase ≠ rTmp)
    (hCD : rCnt ≠ rDst) (hCT : rCnt ≠ rTmp) (hDT : rDst ≠ rTmp) (c d : Nat) :
    ∀ (k pCur : Nat) (ρ : Regs 37) (pos : Nat),
      ρ rTmp = 0 → ρ rCnt = k → ρ rDst = pCur → ρ rBase ≤ m →
      Runs w (addMulLin37 rBase rCnt rDst rTmp c d) ρ pos
        (setR (setR ρ rDst (pCur + k * (c * ρ rBase + d))) rCnt 0) pos
        (k * (c * (16 * m + 10) + 2 * d + 10) + 2) []
  | 0, pCur, ρ, pos, _, hc, hd, _ => by
    have hfin : setR (setR ρ rDst (pCur + 0 * (c * ρ rBase + d))) rCnt 0 = ρ := by
      funext i
      by_cases hiC : i = rCnt
      · subst hiC; rw [setR_same, hc]
      · rw [setR_other _ _ hiC]
        by_cases hiD : i = rDst
        · subst hiD; rw [setR_same, Nat.zero_mul, Nat.add_zero, hd]
        · rw [setR_other _ _ hiD]
    rw [hfin]
    exact ⟨2, by omega, Exec.whileZ hc⟩
  | k + 1, pCur, ρ, pos, ht, hc, hd, hBm => by
    have hdec : Runs w (.dec rCnt) ρ pos (setR ρ rCnt (ρ rCnt - 1)) pos 2 [] :=
      ⟨2, Nat.le_refl _, Exec.dec rCnt ρ pos⟩
    set ρ1 := setR ρ rCnt (ρ rCnt - 1)
    have h1_B : ρ1 rBase = ρ rBase := setR_other _ _ hBC
    have h1_D : ρ1 rDst = pCur := by dsimp only [ρ1]; rw [setR_other _ _ hCD.symm, hd]
    have h1_T : ρ1 rTmp = 0 := by dsimp only [ρ1]; rw [setR_other _ _ hCT.symm, ht]
    have h1_C : ρ1 rCnt = k := by simp [ρ1, setR_same, hc]
    have hcp := addCopies_spec (w := w) rBase rDst rTmp hBD hBT hDT c ρ1 pos h1_T
    set ρ2 := setR ρ1 rDst (ρ1 rDst + c * ρ1 rBase)
    have hinc := addIncs_spec (w := w) rDst d ρ2 pos
    set ρ3 := setR ρ2 rDst (ρ2 rDst + d)
    have h3_B : ρ3 rBase = ρ rBase := by simp [ρ3, ρ2, setR_other _ _ hBD, h1_B]
    have h3_T : ρ3 rTmp = 0 := by simp [ρ3, ρ2, setR_other _ _ hDT.symm, h1_T]
    have h3_C : ρ3 rCnt = k := by simp [ρ3, ρ2, setR_other _ _ hCD, h1_C]
    have h3_D : ρ3 rDst = pCur + (c * ρ rBase + d) := by
      simp [ρ3, ρ2, setR_same, h1_D, h1_B]; omega
    have hbody := runs_seq hdec (runs_seq hcp hinc)
    simp only [List.append_nil] at hbody
    have hih := addMulLin37_spec (m := m) (w := w) rBase rCnt rDst rTmp hBC hBD hBT hCD hCT hDT c d
      k (pCur + (c * ρ rBase + d)) ρ3 pos h3_T h3_C h3_D (by rw [h3_B]; exact hBm)
    obtain ⟨cb, hcb, heb⟩ := hbody
    obtain ⟨cr, hcr, her⟩ := hih
    have hfin : setR (setR ρ3 rDst (pCur + (c * ρ rBase + d) + k * (c * ρ3 rBase + d))) rCnt 0 =
        setR (setR ρ rDst (pCur + (k + 1) * (c * ρ rBase + d))) rCnt 0 := by
      funext i
      by_cases hiC : i = rCnt
      · subst hiC; simp [setR_same]
      · rw [setR_other _ _ hiC, setR_other _ _ hiC]
        by_cases hiD : i = rDst
        · subst hiD; rw [setR_same, setR_same, h3_B, Nat.add_mul, Nat.one_mul]; omega
        · simp [ρ3, ρ2, ρ1, setR_other _ _ hiD, setR_other _ _ hiC]
    rw [hfin] at her
    rw [h1_B] at hcb
    have hmul : c * (16 * ρ rBase + 10) ≤ c * (16 * m + 10) :=
      Nat.mul_le_mul_left c (by omega)
    have htot : (k + 1) * (c * (16 * m + 10) + 2 * d + 10) + 2 =
        k * (c * (16 * m + 10) + 2 * d + 10) + 2 + (c * (16 * m + 10) + 2 * d + 10) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    exact ⟨cb + cr + 4, by omega, Exec.whileS (by omega : ρ rCnt ≠ 0) heb her⟩

/-- Step A of `addGcdSize`: compute `euSize W` into register `12`, preserving `< 12` and `ZeroFrom 13`. -/
private def setEuSize12 (rW1 : Fin 38) : Stmt 37 :=
  .seq (addCopies rW1 12 15 10)
  (.seq (addIncs 12 2)
  (.seq (addCopies rW1 13 15 1)
        (addMulLin37 rW1 13 12 15 18 5)))

private theorem setEuSize12_spec {m : Nat} {w : List OutSym}
    (rW1 : Fin 38) (hW1 : rW1.val < 10) (W : Nat) (ρ : Regs 37) (pos : Nat)
    (hz : ZeroFrom 12 ρ) (hW1eq : ρ rW1 = W + 1) (hWm : W + 1 ≤ m) :
    Runs w (setEuSize12 rW1) ρ pos (setR ρ 12 (euSize W)) pos
      ((W + 1) * (290 * m + 200) + 180 * m + 130) [] := by
  have heu := euSize_closed W
  have s1 := addCopies_spec (w := w) rW1 12 15 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide)
    10 ρ pos (hz 15 (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 12 (ρ 12 + 10 * ρ rW1) := ⟨_, rfl⟩; rw [← hρ1] at s1
  have s2 := addIncs_spec (w := w) (12 : Fin 38) 2 ρ1 pos
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 12 (ρ1 12 + 2) := ⟨_, rfl⟩; rw [← hρ2] at s2
  have h2_W1 : ρ2 rW1 = W + 1 := by rw [hρ2, setR38_ne (by omega), hρ1, setR38_ne (by omega), hW1eq]
  have h2_15 : ρ2 15 = 0 := by rw [hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide)]; exact hz 15 (by decide)
  have s3 := addCopies_spec (w := w) rW1 13 15 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide)
    1 ρ2 pos h2_15
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 13 (ρ2 13 + 1 * ρ2 rW1) := ⟨_, rfl⟩; rw [← hρ3] at s3
  have h3_W1 : ρ3 rW1 = W + 1 := by rw [hρ3, setR38_ne (by omega), h2_W1]
  have h3_12 : ρ3 12 = 10 * (W + 1) + 2 := by
    rw [hρ3, setR38_ne (by decide), hρ2, setR_same, hρ1, setR_same, hz 12 (by decide), hW1eq]; omega
  have h3_13 : ρ3 13 = W + 1 := by
    rw [hρ3, setR_same, h2_W1, hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide), hz 13 (by decide)]; omega
  have h3_15 : ρ3 15 = 0 := by rw [hρ3, setR38_ne (by decide), h2_15]
  have s4 := addMulLin37_spec (m := m) (w := w) rW1 13 12 15
    (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega))
    (by decide) (by decide) (by decide) 18 5 (W + 1) (10 * (W + 1) + 2) ρ3 pos h3_15 h3_13 h3_12 (by rw [h3_W1]; exact hWm)
  have hfin : setR (setR ρ3 12 (10 * (W + 1) + 2 + (W + 1) * (18 * ρ3 rW1 + 5))) 13 0 =
      setR ρ 12 (euSize W) := by
    funext i
    by_cases hi13 : i = 13
    · subst hi13; rw [setR_same, setR38_ne (by decide), hz 13 (by decide)]
    · rw [setR_other _ _ hi13]
      by_cases hi12 : i = 12
      · subst hi12; rw [setR_same, setR_same, h3_W1, heu]
      · rw [setR_other _ _ hi12, setR_other _ _ hi12, hρ3, setR_other _ _ hi13,
            hρ2, setR_other _ _ hi12, hρ1, setR_other _ _ hi12]
  rw [hfin] at s4
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 s4))
  simp only [List.append_nil] at hseq
  refine runs_mono ?_ hseq
  rw [hW1eq, h2_W1]
  clear s1 s2 s3 s4 hseq hfin hρ1 hρ2 hρ3
  have hstep : ∀ A B : Nat, A ≤ B →
      10 * (16 * (W + 1) + 10) + 1 + (2 * 2 + 1 + (1 * (16 * (W + 1) + 10) + 1 + (A + 2))) ≤
      B + 180 * m + 130 := by intros; omega
  have hmul : (W + 1) * (18 * (16 * m + 10) + 2 * 5 + 10) ≤ (W + 1) * (290 * m + 200) :=
    Nat.mul_le_mul_left (W + 1) (by rw [Nat.mul_add, ← Nat.mul_assoc]; omega)
  exact hstep _ _ hmul

/-- Add `gcdSize W` to `rDst` (`rDst.val < 12`), given `ρ rW1 = W + 1` (`rW1.val < 10`),
    using `12, 13, 15` as scratch and preserving `ZeroFrom 12` and all other regs `< 12`. -/
private def addGcdSize (rW1 rDst : Fin 38) : Stmt 37 :=
  .seq (addCopies rW1 rDst 15 4)
  (.seq (.inc rDst)
  (.seq (setEuSize12 rW1)
  (.seq (addCopies rW1 13 15 2)
  (.seq (addMulLin37 12 13 rDst 15 1 0)
        (zeroReg 12)))))

private theorem addGcdSize_spec {m : Nat} {w : List OutSym}
    (rW1 rDst : Fin 38) (hW1 : rW1.val < 10) (hDst : rDst.val < 12) (hWD : rW1 ≠ rDst)
    (W : Nat) (ρ : Regs 37) (pos : Nat) (hz : ZeroFrom 12 ρ)
    (hW1eq : ρ rW1 = W + 1) (hEuM : euSize W ≤ m) :
    Runs w (addGcdSize rW1 rDst) ρ pos (setR ρ rDst (ρ rDst + gcdSize W)) pos
      ((W + 1) * (350 * m + 250) + 290 * m + 220) [] := by
  have heu := euSize_closed W
  have hWm : W + 1 ≤ m := by omega
  have s1 := addCopies_spec (w := w) rW1 rDst 15 hWD (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega))
    4 ρ pos (hz 15 (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ rDst (ρ rDst + 4 * ρ rW1) := ⟨_, rfl⟩; rw [← hρ1] at s1
  have s2 : Runs w (.inc rDst) ρ1 pos (setR ρ1 rDst (ρ1 rDst + 1)) pos 1 [] :=
    ⟨1, Nat.le_refl _, Exec.inc rDst ρ1 pos⟩
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 rDst (ρ1 rDst + 1) := ⟨_, rfl⟩; rw [← hρ2] at s2
  have h2_W1 : ρ2 rW1 = W + 1 := by rw [hρ2, setR_other _ _ hWD, hρ1, setR_other _ _ hWD, hW1eq]
  have h2_z : ZeroFrom 12 ρ2 := fun i hi => by
    rw [hρ2, setR38_ne (by omega), hρ1, setR38_ne (by omega)]; exact hz i hi
  have s3 := setEuSize12_spec (m := m) (w := w) rW1 hW1 W ρ2 pos h2_z h2_W1 hWm
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 12 (euSize W) := ⟨_, rfl⟩; rw [← hρ3] at s3
  have h3_W1 : ρ3 rW1 = W + 1 := by rw [hρ3, setR38_ne (by omega), h2_W1]
  have h3_15 : ρ3 15 = 0 := by rw [hρ3, setR38_ne (by decide)]; exact h2_z 15 (by decide)
  have s4 := addCopies_spec (w := w) rW1 13 15 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide)
    2 ρ3 pos h3_15
  obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 13 (ρ3 13 + 2 * ρ3 rW1) := ⟨_, rfl⟩; rw [← hρ4] at s4
  have h4_12 : ρ4 12 = euSize W := by rw [hρ4, setR38_ne (by decide), hρ3, setR_same]
  have h4_13 : ρ4 13 = 2 * (W + 1) := by
    rw [hρ4, setR_same, h3_W1, hρ3, setR38_ne (by decide), h2_z 13 (by decide)]; omega
  have h4_15 : ρ4 15 = 0 := by rw [hρ4, setR38_ne (by decide), h3_15]
  have h4_Dst : ρ4 rDst = ρ rDst + 4 * (W + 1) + 1 := by
    rw [hρ4, setR38_ne (by omega), hρ3, setR38_ne (by omega), hρ2, setR_same, hρ1, setR_same, hW1eq]
  have s5 := addMulLin37_spec (m := m) (w := w) 12 13 rDst 15
    (by decide) (fin38_ne_of_lt (by omega)).symm (by decide)
    (fin38_ne_of_lt (by omega)).symm (by decide) (fin38_ne_of_lt (by omega))
    1 0 (2 * (W + 1)) (ρ rDst + 4 * (W + 1) + 1) ρ4 pos h4_15 h4_13 h4_Dst (by rw [h4_12]; exact hEuM)
  obtain ⟨ρ5, hρ5⟩ : ∃ x, x = setR (setR ρ4 rDst (ρ rDst + 4 * (W + 1) + 1 + 2 * (W + 1) * (1 * ρ4 12 + 0))) 13 0 := ⟨_, rfl⟩
  rw [← hρ5] at s5
  have h5_12 : ρ5 12 = euSize W := by rw [hρ5, setR38_ne (by decide), setR38_ne (by omega), h4_12]
  have s6 := zeroReg_spec (w := w) (12 : Fin 38) (euSize W) ρ5 pos h5_12
  have hfin : setR ρ5 12 0 = setR ρ rDst (ρ rDst + gcdSize W) := by
    funext i
    by_cases hi12 : i = 12
    · subst hi12; rw [setR_same, setR38_ne (by omega), hz 12 (by decide)]
    · rw [setR_other _ _ hi12]
      by_cases hi13 : i = 13
      · subst hi13; rw [hρ5, setR_same, setR38_ne (by omega), hz 13 (by decide)]
      · rw [hρ5, setR_other _ _ hi13]
        by_cases hiD : i = rDst
        · subst hiD; rw [setR_same, setR_same, h4_12, gcdSize_closed]; simp only [Nat.one_mul, Nat.add_zero]; omega
        · rw [setR_other _ _ hiD, setR_other _ _ hiD, hρ4, setR_other _ _ hi13,
              hρ3, setR_other _ _ hi12, hρ2, setR_other _ _ hiD, hρ1, setR_other _ _ hiD]
  rw [hfin] at s6
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 s6))))
  simp only [List.append_nil] at hseq
  refine runs_mono ?_ hseq
  rw [hW1eq, h3_W1]
  clear s1 s2 s3 s4 s5 s6 hseq hfin hρ1 hρ2 hρ3 hρ4 hρ5
  have hstep : ∀ A B C D : Nat, B ≤ C → A + C ≤ D →
      4 * (16 * (W + 1) + 10) + 1 + (1 + (A + 180 * m + 130 + (2 * (16 * (W + 1) + 10) + 1 +
      (B + 2 + (6 * euSize W + 2))))) ≤ D + 290 * m + 220 := by intros; omega
  have hmul2 : 2 * (W + 1) * (1 * (16 * m + 10) + 2 * 0 + 10) ≤ (W + 1) * (40 * m + 40) := by
    rw [show 2 * (W + 1) * (1 * (16 * m + 10) + 2 * 0 + 10) = (W + 1) * (2 * (16 * m + 20)) by
      rw [Nat.mul_comm 2 (W + 1), Nat.mul_assoc]; apply congrArg ((W + 1) * ·); omega]
    exact Nat.mul_le_mul_left (W + 1) (by rw [Nat.mul_add, ← Nat.mul_assoc]; omega)
  have hadd : (W + 1) * (290 * m + 200) + (W + 1) * (40 * m + 40) ≤ (W + 1) * (350 * m + 250) := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left (W + 1) (by omega)
  exact hstep _ _ _ _ hmul2 hadd

/-- Add `divCheckSize W` to `rDst` (`rDst.val < 12`), given `ρ rW1 = W + 1` (`rW1.val < 10`),
    using `13, 15` as scratch and preserving `ZeroFrom 12` and all other regs `< 12`. -/
private def addDivCheckSize (rW1 rDst : Fin 38) : Stmt 37 :=
  .seq (addCopies rW1 rDst 15 13)
  (.seq (addIncs rDst 11)
  (.seq (addCopies rW1 13 15 1)
        (addMulLin37 rW1 13 rDst 15 5 1)))

private theorem addDivCheckSize_spec {m : Nat} {w : List OutSym}
    (rW1 rDst : Fin 38) (hW1 : rW1.val < 10) (hDst : rDst.val < 12) (hWD : rW1 ≠ rDst)
    (W : Nat) (ρ : Regs 37) (pos : Nat) (hz : ZeroFrom 12 ρ)
    (hW1eq : ρ rW1 = W + 1) (hWm : W + 1 ≤ m) :
    Runs w (addDivCheckSize rW1 rDst) ρ pos (setR ρ rDst (ρ rDst + divCheckSize W)) pos
      ((W + 1) * (90 * m + 70) + 240 * m + 200) [] := by
  have s1 := addCopies_spec (w := w) rW1 rDst 15 hWD (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega))
    13 ρ pos (hz 15 (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ rDst (ρ rDst + 13 * ρ rW1) := ⟨_, rfl⟩; rw [← hρ1] at s1
  have s2 := addIncs_spec (w := w) rDst 11 ρ1 pos
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 rDst (ρ1 rDst + 11) := ⟨_, rfl⟩; rw [← hρ2] at s2
  have h2_W1 : ρ2 rW1 = W + 1 := by rw [hρ2, setR_other _ _ hWD, hρ1, setR_other _ _ hWD, hW1eq]
  have h2_15 : ρ2 15 = 0 := by rw [hρ2, setR38_ne (by omega), hρ1, setR38_ne (by omega)]; exact hz 15 (by decide)
  have s3 := addCopies_spec (w := w) rW1 13 15 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide)
    1 ρ2 pos h2_15
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 13 (ρ2 13 + 1 * ρ2 rW1) := ⟨_, rfl⟩; rw [← hρ3] at s3
  have h3_W1 : ρ3 rW1 = W + 1 := by rw [hρ3, setR38_ne (by omega), h2_W1]
  have h3_13 : ρ3 13 = W + 1 := by
    rw [hρ3, setR_same, h2_W1, hρ2, setR38_ne (by omega), hρ1, setR38_ne (by omega), hz 13 (by decide)]; omega
  have h3_15 : ρ3 15 = 0 := by rw [hρ3, setR38_ne (by decide), h2_15]
  have h3_Dst : ρ3 rDst = ρ rDst + 13 * (W + 1) + 11 := by
    rw [hρ3, setR38_ne (by omega), hρ2, setR_same, hρ1, setR_same, hW1eq]
  have s4 := addMulLin37_spec (m := m) (w := w) rW1 13 rDst 15
    (fin38_ne_of_lt (by omega)) hWD (fin38_ne_of_lt (by omega))
    (fin38_ne_of_lt (by omega)).symm (by decide) (fin38_ne_of_lt (by omega))
    5 1 (W + 1) (ρ rDst + 13 * (W + 1) + 11) ρ3 pos h3_15 h3_13 h3_Dst (by rw [h3_W1]; exact hWm)
  have hfin : setR (setR ρ3 rDst (ρ rDst + 13 * (W + 1) + 11 + (W + 1) * (5 * ρ3 rW1 + 1))) 13 0 =
      setR ρ rDst (ρ rDst + divCheckSize W) := by
    funext i
    by_cases hi13 : i = 13
    · subst hi13; rw [setR_same, setR38_ne (by omega), hz 13 (by decide)]
    · rw [setR_other _ _ hi13]
      by_cases hiD : i = rDst
      · subst hiD; rw [setR_same, setR_same, h3_W1, divCheckSize_closed]; omega
      · rw [setR_other _ _ hiD, setR_other _ _ hiD, hρ3, setR_other _ _ hi13,
            hρ2, setR_other _ _ hiD, hρ1, setR_other _ _ hiD]
  rw [hfin] at s4
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 s4))
  simp only [List.append_nil] at hseq
  refine runs_mono ?_ hseq
  rw [hW1eq, h2_W1]
  clear s1 s2 s3 s4 hseq hfin hρ1 hρ2 hρ3
  have hstep : ∀ A B : Nat, A ≤ B →
      13 * (16 * (W + 1) + 10) + 1 + (2 * 11 + 1 + (1 * (16 * (W + 1) + 10) + 1 + (A + 2))) ≤
      B + 240 * m + 200 := by intros; omega
  have hmul : (W + 1) * (5 * (16 * m + 10) + 2 * 1 + 10) ≤ (W + 1) * (90 * m + 70) :=
    Nat.mul_le_mul_left (W + 1) (by rw [Nat.mul_add, ← Nat.mul_assoc]; omega)
  exact hstep _ _ hmul

/-! ## 2. State-preserving `gcdWitnessCheckG` emitter (`Stmt 37`, Tier 0 = `0..9`) -/

/-- State-preserving `gcdWitnessCheckG` emitter (`Stmt 37`, Tier 0 = `0..9`).
    Also emits `(gcdWitnessCheckG ...).reverse` since `gcdWitnessCheckG_reverse` is a palindrome. -/
def emitGcdWitnessAt (rNb rKb rAb rOut rW rW1 rP : Fin 38) : Stmt 37 :=
  .seq (addCopies rP 10 15 1)
  (.seq (addCopies rW1 10 15 1)
  (.seq (addCopies 10 11 15 1)
  (.seq (addGcdSize rW1 11)
  (.seq (emitGcdCleanAt rAb rNb rP rW rW1 10)
  (.seq (emitDivCheckAt rNb rKb rP rOut rW rW1 11)
  (.seq (emitGcdCleanRevAt rAb rNb rP rW rW1 10)
  (.seq (zeroReg 11)
        (zeroReg 10))))))))

private theorem gw_cost_le (k m : Nat) :
    (k * (k * (k * (48768 * m + 8412) + 64400 * m + 32600) + 57800 * m + 37000) + 3400 * m + 2100) +
    (k * (k * (5760 * m + 990) + 21900 * m + 7760) + 23500 * m + 12000) +
    (k * (k * (k * (48768 * m + 8412) + 64400 * m + 32600) + 57800 * m + 37000) + 3400 * m + 2100) +
    (k * (350 * m + 250) + 290 * m + 220) + 100 * m + 100 ≤
    k * (k * (k * (97536 * m + 16824) + 134560 * m + 66190) + 138000 * m + 82100) + 31000 * m + 17000 := by
  have hma : ∀ a b : Nat, k * a + k * b = k * (a + b) := fun a b => (Nat.mul_add k a b).symm
  have h1 : k * (48768 * m + 8412) + k * (48768 * m + 8412) = k * (97536 * m + 16824) := by
    rw [hma, show (48768 * m + 8412) + (48768 * m + 8412) = 97536 * m + 16824 by omega]
  have h2 : k * (k * (48768 * m + 8412) + 64400 * m + 32600) +
      k * (k * (48768 * m + 8412) + 64400 * m + 32600) =
      k * (k * (97536 * m + 16824) + 128800 * m + 65200) := by
    rw [hma]; apply congrArg (k * ·)
    have h : ∀ A B : Nat, A + A = B → A + 64400 * m + 32600 + (A + 64400 * m + 32600) = B + 128800 * m + 65200 := by intros; omega
    exact h _ _ h1
  have h3 : k * (k * (k * (48768 * m + 8412) + 64400 * m + 32600) + 57800 * m + 37000) +
      k * (k * (k * (48768 * m + 8412) + 64400 * m + 32600) + 57800 * m + 37000) =
      k * (k * (k * (97536 * m + 16824) + 128800 * m + 65200) + 115600 * m + 74000) := by
    rw [hma]; apply congrArg (k * ·)
    have h : ∀ A B : Nat, A + A = B → A + 57800 * m + 37000 + (A + 57800 * m + 37000) = B + 115600 * m + 74000 := by intros; omega
    exact h _ _ h2
  have h4 : k * (k * (97536 * m + 16824) + 128800 * m + 65200) + k * (5760 * m + 990) =
      k * (k * (97536 * m + 16824) + 134560 * m + 66190) := by
    rw [hma]; apply congrArg (k * ·)
    have h : ∀ A : Nat, A + 128800 * m + 65200 + (5760 * m + 990) = A + 134560 * m + 66190 := by intros; omega
    exact h _
  have h5 : k * (k * (k * (97536 * m + 16824) + 128800 * m + 65200) + 115600 * m + 74000) +
      k * (k * (5760 * m + 990) + 21900 * m + 7760) + k * (350 * m + 250) ≤
      k * (k * (k * (97536 * m + 16824) + 134560 * m + 66190) + 138000 * m + 82100) := by
    rw [hma, hma]; refine Nat.mul_le_mul_left k ?_
    have h : ∀ A B C : Nat, A + B = C → A + 115600 * m + 74000 + (B + 21900 * m + 7760) + (350 * m + 250) ≤
        C + 138000 * m + 82100 := by intros; omega
    exact h _ _ _ h4
  have hfin : ∀ A B C D E : Nat, A + A = B → B + C + D ≤ E →
      (A + 3400 * m + 2100) + (C + 23500 * m + 12000) + (A + 3400 * m + 2100) +
      (D + 290 * m + 220) + 100 * m + 100 ≤ E + 31000 * m + 17000 := by intros; omega
  exact hfin _ _ _ _ _ h3 h5

theorem emitGcdWitnessAt_spec {m : Nat} {w : List OutSym}
    (rNb rKb rAb rOut rW rW1 rP : Fin 38)
    (hNb : rNb.val < 10) (hKb : rKb.val < 10) (hAb : rAb.val < 10) (hOut : rOut.val < 10)
    (hW : rW.val < 10) (hW1 : rW1.val < 10) (hP : rP.val < 10)
    (ρ : Regs 37) (pos : Nat) (hz : ZeroFrom 10 ρ)
    (hW1eq : ρ rW1 = ρ rW + 1) (hWpos : 1 ≤ ρ rW)
    (hNm : ρ rNb + (ρ rW + 1) ≤ m) (hKm : ρ rKb + (ρ rW + 1) ≤ m)
    (hAm : ρ rAb + (ρ rW + 1) ≤ m) (hPm : ρ rP + gcdWitnessSize (ρ rW) ≤ m) (hOm : ρ rOut < m)
    (hNP : Out (ρ rNb) (ρ rW + 1) (ρ rP) (gcdWitnessSize (ρ rW)))
    (hKP : Out (ρ rKb) (ρ rW + 1) (ρ rP) (gcdWitnessSize (ρ rW)))
    (hAP : Out (ρ rAb) (ρ rW + 1) (ρ rP) (gcdWitnessSize (ρ rW)))
    (hOP : ρ rOut < ρ rP ∨ ρ rP + gcdWitnessSize (ρ rW) ≤ ρ rOut) :
    Runs w (emitGcdWitnessAt rNb rKb rAb rOut rW rW1 rP) ρ pos ρ pos
      ((ρ rW + 1) * ((ρ rW + 1) * ((ρ rW + 1) * (97536 * m + 16824) + 134560 * m + 66190) +
        138000 * m + 82100) + 31000 * m + 17000)
      (encodeQuantumGates (compile m (gcdWitnessCheckG (ρ rNb) (ρ rKb) (ρ rAb) (ρ rOut) (ρ rW) (ρ rP)))) := by
  have hgws : gcdWitnessSize (ρ rW) = (ρ rW + 1) + gcdSize (ρ rW) + divCheckSize (ρ rW) := rfl
  have hEuM : euSize (ρ rW) ≤ m := by
    have hgs : gcdSize (ρ rW) = 4 * (ρ rW + 1) + 1 + 2 * (ρ rW + 1) * euSize (ρ rW) := rfl
    have hle : euSize (ρ rW) ≤ 2 * (ρ rW + 1) * euSize (ρ rW) :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  have s1 := addCopies_spec (w := w) rP 10 15 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide)
    1 ρ pos (hz 15 (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 10 (ρ 10 + 1 * ρ rP) := ⟨_, rfl⟩; rw [← hρ1] at s1
  have s2 := addCopies_spec (w := w) rW1 10 15 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide)
    1 ρ1 pos (by rw [hρ1, setR38_ne (by decide)]; exact hz 15 (by decide))
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 10 (ρ1 10 + 1 * ρ1 rW1) := ⟨_, rfl⟩; rw [← hρ2] at s2
  have s3 := addCopies_spec (w := w) (10 : Fin 38) 11 15 (by decide) (by decide) (by decide)
    1 ρ2 pos (by rw [hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide)]; exact hz 15 (by decide))
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 11 (ρ2 11 + 1 * ρ2 10) := ⟨_, rfl⟩; rw [← hρ3] at s3
  have h3_lo : ∀ i : Fin 38, i.val < 10 → ρ3 i = ρ i := fun i hi => by
    rw [hρ3, setR38_ne (by omega), hρ2, setR38_ne (by omega), hρ1, setR38_ne (by omega)]
  have h2_10 : ρ2 10 = ρ rP + gwOffGcd (ρ rW) := by
    rw [hρ2, setR_same, hρ1, setR_same, setR38_ne (by omega), hz 10 (by decide), hW1eq]; unfold gwOffGcd; omega
  have h3_10 : ρ3 10 = ρ rP + gwOffGcd (ρ rW) := by rw [hρ3, setR38_ne (by decide), h2_10]
  have h3_11 : ρ3 11 = ρ rP + gwOffGcd (ρ rW) := by
    rw [hρ3, setR_same, h2_10, hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide), hz 11 (by decide)]; omega
  have h3_z12 : ZeroFrom 12 ρ3 := fun i hi => by
    rw [hρ3, setR38_ne (by omega), hρ2, setR38_ne (by omega), hρ1, setR38_ne (by omega)]
    exact hz i (by omega)
  have s4 := addGcdSize_spec (m := m) (w := w) rW1 11 hW1 (by decide) (fin38_ne_of_lt (by omega))
    (ρ rW) ρ3 pos h3_z12 (by rw [h3_lo rW1 hW1, hW1eq]) hEuM
  obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 11 (ρ3 11 + gcdSize (ρ rW)) := ⟨_, rfl⟩; rw [← hρ4] at s4
  have h4_lo : ∀ i : Fin 38, i.val < 10 → ρ4 i = ρ i := fun i hi => by
    rw [hρ4, setR38_ne (by omega), h3_lo i hi]
  have h4_10 : ρ4 10 = ρ rP + gwOffGcd (ρ rW) := by rw [hρ4, setR38_ne (by decide), h3_10]
  have h4_11 : ρ4 11 = ρ rP + gwOffDiv (ρ rW) := by
    rw [hρ4, setR_same, h3_11]; unfold gwOffDiv gwOffGcd; omega
  have h4_z12 : ZeroFrom 12 ρ4 := fun i hi => by rw [hρ4, setR38_ne (by omega)]; exact h3_z12 i hi
  have s5 := emitGcdCleanAt_spec (m := m) (w := w) rAb rNb rP rW rW1 10
    (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) ρ4 pos h4_z12
    (by rw [h4_lo rW1 hW1, h4_lo rW hW, hW1eq])
    (by rw [h4_lo rAb hAb, h4_lo rW hW]; exact hAm)
    (by rw [h4_lo rNb hNb, h4_lo rW hW]; exact hNm)
    (by rw [h4_lo rP hP, h4_lo rW hW]; omega)
    (by rw [h4_10, h4_lo rW hW]; unfold gwOffGcd; omega)
    (by rw [h4_lo rAb hAb, h4_lo rW hW, h4_10]; unfold Out gwOffGcd at *; omega)
    (by rw [h4_lo rNb hNb, h4_lo rW hW, h4_10]; unfold Out gwOffGcd at *; omega)
    (by rw [h4_lo rP hP, h4_lo rW hW, h4_10]; unfold Out gwOffGcd; omega)
  have s6 := emitDivCheckAt_spec (m := m) (w := w) rNb rKb rP rOut rW rW1 11
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) ρ4 pos h4_z12
    (by rw [h4_lo rW1 hW1, h4_lo rW hW, hW1eq])
    (by rw [h4_lo rW hW]; exact hWpos)
    (by rw [h4_lo rNb hNb, h4_lo rW hW]; exact hNm)
    (by rw [h4_lo rKb hKb, h4_lo rW hW]; exact hKm)
    (by rw [h4_lo rP hP, h4_lo rW hW]; omega)
    (by rw [h4_11, h4_lo rW hW]; unfold gwOffDiv; omega)
    (by rw [h4_lo rOut hOut]; exact hOm)
    (by rw [h4_lo rNb hNb, h4_lo rW hW, h4_11]; unfold Out gwOffDiv at *; omega)
    (by rw [h4_lo rKb hKb, h4_lo rW hW, h4_11]; unfold Out gwOffDiv at *; omega)
    (by rw [h4_lo rP hP, h4_lo rW hW, h4_11]; unfold Out gwOffDiv; omega)
    (by rw [h4_lo rOut hOut, h4_11, h4_lo rW hW]; unfold gwOffDiv; omega)
  have s7 := emitGcdCleanRevAt_spec (m := m) (w := w) rAb rNb rP rW rW1 10
    (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) ρ4 pos h4_z12
    (by rw [h4_lo rW1 hW1, h4_lo rW hW, hW1eq])
    (by rw [h4_lo rAb hAb, h4_lo rW hW]; exact hAm)
    (by rw [h4_lo rNb hNb, h4_lo rW hW]; exact hNm)
    (by rw [h4_lo rP hP, h4_lo rW hW]; omega)
    (by rw [h4_10, h4_lo rW hW]; unfold gwOffGcd; omega)
    (by rw [h4_lo rAb hAb, h4_lo rW hW, h4_10]; unfold Out gwOffGcd at *; omega)
    (by rw [h4_lo rNb hNb, h4_lo rW hW, h4_10]; unfold Out gwOffGcd at *; omega)
    (by rw [h4_lo rP hP, h4_lo rW hW, h4_10]; unfold Out gwOffGcd; omega)
  rw [h4_lo rAb hAb, h4_lo rNb hNb, h4_lo rP hP, h4_lo rW hW, h4_10] at s5 s7
  rw [h4_lo rNb hNb, h4_lo rKb hKb, h4_lo rP hP, h4_lo rOut hOut, h4_lo rW hW, h4_11] at s6
  have s8 := zeroReg_spec (w := w) (11 : Fin 38) (ρ rP + gwOffDiv (ρ rW)) ρ4 pos h4_11
  set ρ5 := setR ρ4 11 0
  have s9 := zeroReg_spec (w := w) (10 : Fin 38) (ρ rP + gwOffGcd (ρ rW)) ρ5 pos
    (by dsimp only [ρ5]; rw [setR38_ne (by decide), h4_10])
  have hfin : setR ρ5 10 0 = ρ := by
    funext i
    by_cases hi10 : i = 10
    · subst hi10; rw [setR_same, hz 10 (by decide)]
    · rw [setR_other _ _ hi10]
      by_cases hi11 : i = 11
      · subst hi11; simp [ρ5, setR_same, hz 11 (by decide)]
      · simp only [ρ5, setR_other _ _ hi11, hρ4, hρ3, hρ2, hρ1, setR_other _ _ hi10]
  rw [hfin] at s9
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6 (runs_seq s7 (runs_seq s8 s9)))))))
  simp only [List.nil_append, List.append_nil] at hseq
  have hout :
      encodeQuantumGates (compile m (gcdCleanG (ρ rAb) (ρ rNb) (ρ rP) (ρ rW) (ρ rP + gwOffGcd (ρ rW)))) ++
      (encodeQuantumGates (compile m (divCheckG (ρ rNb) (ρ rKb) (ρ rP) (ρ rOut) (ρ rW) (ρ rP + gwOffDiv (ρ rW)))) ++
       encodeQuantumGates (compile m (gcdCleanG (ρ rAb) (ρ rNb) (ρ rP) (ρ rW) (ρ rP + gwOffGcd (ρ rW))).reverse)) =
      encodeQuantumGates (compile m (gcdWitnessCheckG (ρ rNb) (ρ rKb) (ρ rAb) (ρ rOut) (ρ rW) (ρ rP))) := by
    unfold gcdWitnessCheckG; simp only [encodeQuantumGates_compile_append, List.append_assoc]
  rw [hout] at hseq
  refine runs_mono ?_ hseq
  have h1_W1 : ρ1 rW1 = ρ rW + 1 := by rw [hρ1, setR38_ne (by omega), hW1eq]
  rw [h1_W1, h2_10]
  have hmain := gw_cost_le (ρ rW + 1) m
  have hle1 : ρ rP ≤ m := by omega
  have hle2 : ρ rW + 1 ≤ m := by omega
  have hle3 : ρ rP + gwOffGcd (ρ rW) ≤ m := by unfold gwOffGcd; omega
  have hle4 : ρ rP + gwOffDiv (ρ rW) ≤ m := by unfold gwOffDiv; omega
  omega

/-! ## 3. State-preserving `evenFactorCheckG` and `orAccumG` emitters -/

/-- State-preserving `orAccumG (ρ rF1) (ρ rF2) (ρ rOut)` emitter (`Stmt 25`, `ZeroFrom 14`). -/
def emitOrAccumAt (rF1 rF2 rOut : Fin 26) : Stmt 25 :=
  .seq (emitXOff rF1 0)
  (.seq (emitXOff rF2 0)
  (.seq (emitXOff rOut 0)
  (.seq (emitCCXOff rF1 rF2 rOut 0 0 0)
  (.seq (emitXOff rF1 0)
        (emitXOff rF2 0)))))

theorem emitOrAccumAt_spec {m : Nat} {w : List OutSym}
    (rF1 rF2 rOut : Fin 26) (h1 : rF1.val < 14) (h2 : rF2.val < 14) (hO : rOut.val < 14)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ)
    (h1m : ρ rF1 < m) (h2m : ρ rF2 < m) (hOm : ρ rOut < m)
    (h1O : ρ rF1 ≠ ρ rOut) (h2O : ρ rF2 ≠ ρ rOut) :
    Runs w (emitOrAccumAt rF1 rF2 rOut) ρ pos ρ pos (1300 * m + 600)
      (encodeQuantumGates (compile m (orAccumG (ρ rF1) (ρ rF2) (ρ rOut)))) := by
  have s1 := emitXOff_spec (m := m) (w := w) rF1 h1 0 ρ pos hz (by omega)
  have s2 := emitXOff_spec (m := m) (w := w) rF2 h2 0 ρ pos hz (by omega)
  have s3 := emitXOff_spec (m := m) (w := w) rOut hO 0 ρ pos hz (by omega)
  have s4 := emitCCXOff_spec (m := m) (w := w) rF1 rF2 rOut h1 h2 hO 0 0 0 ρ pos hz
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have s5 := emitXOff_spec (m := m) (w := w) rF1 h1 0 ρ pos hz (by omega)
  have s6 := emitXOff_spec (m := m) (w := w) rF2 h2 0 ρ pos hz (by omega)
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 s6))))
  have hout :
      encodeQuantumGates (compile m [AG.x (ρ rF1 + 0)]) ++
      (encodeQuantumGates (compile m [AG.x (ρ rF2 + 0)]) ++
      (encodeQuantumGates (compile m [AG.x (ρ rOut + 0)]) ++
      (encodeQuantumGates (compile m [AG.ccx (ρ rF1 + 0) (ρ rF2 + 0) (ρ rOut + 0)]) ++
      (encodeQuantumGates (compile m [AG.x (ρ rF1 + 0)]) ++
       encodeQuantumGates (compile m [AG.x (ρ rF2 + 0)]))))) =
      encodeQuantumGates (compile m (orAccumG (ρ rF1) (ρ rF2) (ρ rOut))) := by
    unfold orAccumG
    simp only [Nat.add_zero, ← encodeQuantumGates_compile_append, List.cons_append, List.nil_append]
  rw [hout] at hseq
  exact runs_mono (by omega) hseq

/-- Setup `13..17` for `evenCheckSetup`. -/
private def evenCheckSetupA (rNb rKb rOut rW1 rP : Fin 38) : Stmt 37 :=
  .seq (addCopies rNb 13 26 1)
  (.seq (addCopies rKb 14 26 1)
  (.seq (addCopies rOut 15 26 1)
  (.seq (addCopies rP 16 26 1)
        (addCopies rW1 17 26 1))))

private theorem evenCheckSetupA_spec {m : Nat} {w : List OutSym}
    (rNb rKb rOut rW1 rP : Fin 38)
    (hNb : rNb.val < 10) (hKb : rKb.val < 10) (hOut : rOut.val < 10)
    (hW1 : rW1.val < 10) (hP : rP.val < 10)
    (W : Nat) (ρ : Regs 37) (pos : Nat) (hz : ZeroFrom 10 ρ)
    (hW1eq : ρ rW1 = W + 1)
    (hNm : ρ rNb + (W + 1) ≤ m) (hKm : ρ rKb + (W + 1) ≤ m)
    (hOm : ρ rOut < m) (hPm : ρ rP + evenCheckSize W ≤ m) :
    ∃ ρ5, (∀ i : Fin 38, i.val < 13 → ρ5 i = ρ i) ∧ ZeroFrom 18 ρ5 ∧
      ρ5 13 = ρ rNb ∧ ρ5 14 = ρ rKb ∧ ρ5 15 = ρ rOut ∧ ρ5 16 = ρ rP ∧ ρ5 17 = W + 1 ∧
      Runs w (evenCheckSetupA rNb rKb rOut rW1 rP) ρ pos ρ5 pos (100 * m + 70) [] := by
  have hsz := evenCheckSize_closed W
  have s1 := addCopies_spec (w := w) rNb 13 26 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide) 1 ρ pos (hz 26 (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 13 (ρ 13 + 1 * ρ rNb) := ⟨_, rfl⟩; rw [← hρ1] at s1
  have s2 := addCopies_spec (w := w) rKb 14 26 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide) 1 ρ1 pos
    (by rw [hρ1, setR38_ne (by decide)]; exact hz 26 (by decide))
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 14 (ρ1 14 + 1 * ρ1 rKb) := ⟨_, rfl⟩; rw [← hρ2] at s2
  have s3 := addCopies_spec (w := w) rOut 15 26 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide) 1 ρ2 pos
    (by rw [hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide)]; exact hz 26 (by decide))
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 15 (ρ2 15 + 1 * ρ2 rOut) := ⟨_, rfl⟩; rw [← hρ3] at s3
  have s4 := addCopies_spec (w := w) rP 16 26 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide) 1 ρ3 pos
    (by rw [hρ3, setR38_ne (by decide), hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide)]; exact hz 26 (by decide))
  obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 16 (ρ3 16 + 1 * ρ3 rP) := ⟨_, rfl⟩; rw [← hρ4] at s4
  have s5 := addCopies_spec (w := w) rW1 17 26 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide) 1 ρ4 pos
    (by rw [hρ4, setR38_ne (by decide), hρ3, setR38_ne (by decide), hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide)]; exact hz 26 (by decide))
  obtain ⟨ρ5, hρ5⟩ : ∃ x, x = setR ρ4 17 (ρ4 17 + 1 * ρ4 rW1) := ⟨_, rfl⟩; rw [← hρ5] at s5
  have h1_Kb : ρ1 rKb = ρ rKb := by rw [hρ1, setR38_ne (by omega)]
  have h2_Out : ρ2 rOut = ρ rOut := by rw [hρ2, setR38_ne (by omega), hρ1, setR38_ne (by omega)]
  have h3_P : ρ3 rP = ρ rP := by rw [hρ3, setR38_ne (by omega), hρ2, setR38_ne (by omega), hρ1, setR38_ne (by omega)]
  have h4_W1 : ρ4 rW1 = W + 1 := by rw [hρ4, setR38_ne (by omega), hρ3, setR38_ne (by omega), hρ2, setR38_ne (by omega), hρ1, setR38_ne (by omega), hW1eq]
  have h5_lo : ∀ i : Fin 38, i.val < 13 → ρ5 i = ρ i := fun i hi => by
    rw [hρ5, setR38_ne (by omega), hρ4, setR38_ne (by omega), hρ3, setR38_ne (by omega),
        hρ2, setR38_ne (by omega), hρ1, setR38_ne (by omega)]
  have h5_z18 : ZeroFrom 18 ρ5 := fun i hi => by
    rw [hρ5, setR38_ne (by omega), hρ4, setR38_ne (by omega), hρ3, setR38_ne (by omega),
        hρ2, setR38_ne (by omega), hρ1, setR38_ne (by omega)]
    exact hz i (by omega)
  have h5_13 : ρ5 13 = ρ rNb := by
    rw [hρ5, setR38_ne (by decide), hρ4, setR38_ne (by decide), hρ3, setR38_ne (by decide),
        hρ2, setR38_ne (by decide), hρ1, setR_same, hz 13 (by decide)]; omega
  have h5_14 : ρ5 14 = ρ rKb := by
    rw [hρ5, setR38_ne (by decide), hρ4, setR38_ne (by decide), hρ3, setR38_ne (by decide),
        hρ2, setR_same, h1_Kb, hρ1, setR38_ne (by decide), hz 14 (by decide)]; omega
  have h5_15 : ρ5 15 = ρ rOut := by
    rw [hρ5, setR38_ne (by decide), hρ4, setR38_ne (by decide), hρ3, setR_same, h2_Out,
        hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide), hz 15 (by decide)]; omega
  have h5_16 : ρ5 16 = ρ rP := by
    rw [hρ5, setR38_ne (by decide), hρ4, setR_same, h3_P,
        hρ3, setR38_ne (by decide), hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide), hz 16 (by decide)]; omega
  have h5_17 : ρ5 17 = W + 1 := by
    rw [hρ5, setR_same, h4_W1, hρ4, setR38_ne (by decide), hρ3, setR38_ne (by decide),
        hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide), hz 17 (by decide)]; omega
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 s5)))
  simp only [List.append_nil] at hseq
  refine ⟨ρ5, h5_lo, h5_z18, h5_13, h5_14, h5_15, h5_16, h5_17, runs_mono ?_ hseq⟩
  rw [h1_Kb, h2_Out, h3_P, h4_W1]
  omega

/-- Setup `18..20` for `evenCheckSetup`. -/
private def evenCheckSetupB (rW1 rP : Fin 38) : Stmt 37 :=
  .seq (addCopies rP 18 26 1)
  (.seq (addCopies rW1 18 26 1)
  (.seq (addCopies rP 19 26 1)
  (.seq (addCopies rW1 19 26 2)
  (.seq (addCopies rP 20 26 1)
  (.seq (addCopies rW1 20 26 5)
        (.inc 20))))))

private theorem evenCheckSetupB_spec {m : Nat} {w : List OutSym}
    (rW1 rP : Fin 38) (hW1 : rW1.val < 10) (hP : rP.val < 10)
    (W p : Nat) (ρ5 : Regs 37) (pos : Nat) (hz : ZeroFrom 18 ρ5)
    (hW1eq : ρ5 rW1 = W + 1) (hPeq : ρ5 rP = p) (hPm : p + evenCheckSize W ≤ m) :
    ∃ ρ12, (∀ i : Fin 38, i.val < 18 → ρ12 i = ρ5 i) ∧ ZeroFrom 21 ρ12 ∧
      ρ12 18 = p + (W + 1) ∧ ρ12 19 = p + 2 * (W + 1) ∧ ρ12 20 = p + 5 * (W + 1) + 1 ∧
      Runs w (evenCheckSetupB rW1 rP) ρ5 pos ρ12 pos (180 * m + 120) [] := by
  have hsz := evenCheckSize_closed W
  have s6 := addCopies_spec (w := w) rP 18 26 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide) 1 ρ5 pos (hz 26 (by decide))
  obtain ⟨ρ6, hρ6⟩ : ∃ x, x = setR ρ5 18 (ρ5 18 + 1 * ρ5 rP) := ⟨_, rfl⟩; rw [← hρ6] at s6
  have s7 := addCopies_spec (w := w) rW1 18 26 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide) 1 ρ6 pos
    (by rw [hρ6, setR38_ne (by decide)]; exact hz 26 (by decide))
  obtain ⟨ρ7, hρ7⟩ : ∃ x, x = setR ρ6 18 (ρ6 18 + 1 * ρ6 rW1) := ⟨_, rfl⟩; rw [← hρ7] at s7
  have s8 := addCopies_spec (w := w) rP 19 26 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide) 1 ρ7 pos
    (by rw [hρ7, setR38_ne (by decide), hρ6, setR38_ne (by decide)]; exact hz 26 (by decide))
  obtain ⟨ρ8, hρ8⟩ : ∃ x, x = setR ρ7 19 (ρ7 19 + 1 * ρ7 rP) := ⟨_, rfl⟩; rw [← hρ8] at s8
  have s9 := addCopies_spec (w := w) rW1 19 26 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide) 2 ρ8 pos
    (by rw [hρ8, setR38_ne (by decide), hρ7, setR38_ne (by decide), hρ6, setR38_ne (by decide)]; exact hz 26 (by decide))
  obtain ⟨ρ9, hρ9⟩ : ∃ x, x = setR ρ8 19 (ρ8 19 + 2 * ρ8 rW1) := ⟨_, rfl⟩; rw [← hρ9] at s9
  have s10 := addCopies_spec (w := w) rP 20 26 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide) 1 ρ9 pos
    (by rw [hρ9, setR38_ne (by decide), hρ8, setR38_ne (by decide), hρ7, setR38_ne (by decide), hρ6, setR38_ne (by decide)]; exact hz 26 (by decide))
  obtain ⟨ρ10, hρ10⟩ : ∃ x, x = setR ρ9 20 (ρ9 20 + 1 * ρ9 rP) := ⟨_, rfl⟩; rw [← hρ10] at s10
  have s11 := addCopies_spec (w := w) rW1 20 26 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide) 5 ρ10 pos
    (by rw [hρ10, setR38_ne (by decide), hρ9, setR38_ne (by decide), hρ8, setR38_ne (by decide),
            hρ7, setR38_ne (by decide), hρ6, setR38_ne (by decide)]; exact hz 26 (by decide))
  obtain ⟨ρ11, hρ11⟩ : ∃ x, x = setR ρ10 20 (ρ10 20 + 5 * ρ10 rW1) := ⟨_, rfl⟩; rw [← hρ11] at s11
  have s12 : Runs w (.inc (20 : Fin 38)) ρ11 pos (setR ρ11 20 (ρ11 20 + 1)) pos 1 [] :=
    ⟨1, Nat.le_refl _, Exec.inc 20 ρ11 pos⟩
  obtain ⟨ρ12, hρ12⟩ : ∃ x, x = setR ρ11 20 (ρ11 20 + 1) := ⟨_, rfl⟩; rw [← hρ12] at s12
  have h6_W1 : ρ6 rW1 = W + 1 := by rw [hρ6, setR38_ne (by omega), hW1eq]
  have h7_P : ρ7 rP = p := by rw [hρ7, setR38_ne (by omega), hρ6, setR38_ne (by omega), hPeq]
  have h8_W1 : ρ8 rW1 = W + 1 := by rw [hρ8, setR38_ne (by omega), hρ7, setR38_ne (by omega), h6_W1]
  have h9_P : ρ9 rP = p := by rw [hρ9, setR38_ne (by omega), hρ8, setR38_ne (by omega), h7_P]
  have h10_W1 : ρ10 rW1 = W + 1 := by rw [hρ10, setR38_ne (by omega), hρ9, setR38_ne (by omega), h8_W1]
  have h12_lo : ∀ i : Fin 38, i.val < 18 → ρ12 i = ρ5 i := fun i hi => by
    rw [hρ12, setR38_ne (by omega), hρ11, setR38_ne (by omega), hρ10, setR38_ne (by omega),
        hρ9, setR38_ne (by omega), hρ8, setR38_ne (by omega), hρ7, setR38_ne (by omega),
        hρ6, setR38_ne (by omega)]
  have h12_z21 : ZeroFrom 21 ρ12 := fun i hi => by
    rw [hρ12, setR38_ne (by omega), hρ11, setR38_ne (by omega), hρ10, setR38_ne (by omega),
        hρ9, setR38_ne (by omega), hρ8, setR38_ne (by omega), hρ7, setR38_ne (by omega),
        hρ6, setR38_ne (by omega)]
    exact hz i (by omega)
  have h12_18 : ρ12 18 = p + (W + 1) := by
    rw [hρ12, setR38_ne (by decide), hρ11, setR38_ne (by decide), hρ10, setR38_ne (by decide),
        hρ9, setR38_ne (by decide), hρ8, setR38_ne (by decide), hρ7, setR_same, h6_W1,
        hρ6, setR_same, hz 18 (by decide), hPeq]; omega
  have h12_19 : ρ12 19 = p + 2 * (W + 1) := by
    rw [hρ12, setR38_ne (by decide), hρ11, setR38_ne (by decide), hρ10, setR38_ne (by decide),
        hρ9, setR_same, h8_W1, hρ8, setR_same, h7_P,
        hρ7, setR38_ne (by decide), hρ6, setR38_ne (by decide), hz 19 (by decide)]; omega
  have h12_20 : ρ12 20 = p + 5 * (W + 1) + 1 := by
    rw [hρ12, setR_same, hρ11, setR_same, h10_W1, hρ10, setR_same, h9_P,
        hρ9, setR38_ne (by decide), hρ8, setR38_ne (by decide),
        hρ7, setR38_ne (by decide), hρ6, setR38_ne (by decide), hz 20 (by decide)]; omega
  have hseq := runs_seq s6 (runs_seq s7 (runs_seq s8 (runs_seq s9 (runs_seq s10 (runs_seq s11 s12)))))
  simp only [List.append_nil] at hseq
  refine ⟨ρ12, h12_lo, h12_z21, h12_18, h12_19, h12_20, runs_mono ?_ hseq⟩
  rw [hPeq, h6_W1, h7_P, h8_W1, h9_P, h10_W1]
  omega

private def evenCheckTeardown : Stmt 37 :=
  .seq (zeroReg 20)
  (.seq (zeroReg 19)
  (.seq (zeroReg 18)
  (.seq (zeroReg 17)
  (.seq (zeroReg 16)
  (.seq (zeroReg 15)
  (.seq (zeroReg 14)
        (zeroReg 13)))))))

private theorem evenCheckTeardown_spec {m : Nat} {w : List OutSym}
    (ρ ρ1 : Regs 37) (pos : Nat) (hz : ZeroFrom 10 ρ)
    (h1_lo : ∀ i : Fin 38, i.val < 13 → ρ1 i = ρ i) (h1_z21 : ZeroFrom 21 ρ1)
    (h13 : ρ1 13 ≤ m) (h14 : ρ1 14 ≤ m) (h15 : ρ1 15 ≤ m) (h16 : ρ1 16 ≤ m)
    (h17 : ρ1 17 ≤ m) (h18 : ρ1 18 ≤ m) (h19 : ρ1 19 ≤ m) (h20 : ρ1 20 ≤ m) :
    Runs w evenCheckTeardown ρ1 pos ρ pos (48 * m + 20) [] := by
  have t20 := zeroReg_spec (w := w) (20 : Fin 38) (ρ1 20) ρ1 pos rfl
  obtain ⟨τ1, hτ1⟩ : ∃ x, x = setR ρ1 20 0 := ⟨_, rfl⟩; rw [← hτ1] at t20
  have t19 := zeroReg_spec (w := w) (19 : Fin 38) (ρ1 19) τ1 pos (by rw [hτ1, setR38_ne (by decide)])
  obtain ⟨τ2, hτ2⟩ : ∃ x, x = setR τ1 19 0 := ⟨_, rfl⟩; rw [← hτ2] at t19
  have t18 := zeroReg_spec (w := w) (18 : Fin 38) (ρ1 18) τ2 pos (by rw [hτ2, setR38_ne (by decide), hτ1, setR38_ne (by decide)])
  obtain ⟨τ3, hτ3⟩ : ∃ x, x = setR τ2 18 0 := ⟨_, rfl⟩; rw [← hτ3] at t18
  have t17 := zeroReg_spec (w := w) (17 : Fin 38) (ρ1 17) τ3 pos
    (by rw [hτ3, setR38_ne (by decide), hτ2, setR38_ne (by decide), hτ1, setR38_ne (by decide)])
  obtain ⟨τ4, hτ4⟩ : ∃ x, x = setR τ3 17 0 := ⟨_, rfl⟩; rw [← hτ4] at t17
  have t16 := zeroReg_spec (w := w) (16 : Fin 38) (ρ1 16) τ4 pos
    (by rw [hτ4, setR38_ne (by decide), hτ3, setR38_ne (by decide), hτ2, setR38_ne (by decide), hτ1, setR38_ne (by decide)])
  obtain ⟨τ5, hτ5⟩ : ∃ x, x = setR τ4 16 0 := ⟨_, rfl⟩; rw [← hτ5] at t16
  have t15 := zeroReg_spec (w := w) (15 : Fin 38) (ρ1 15) τ5 pos
    (by rw [hτ5, setR38_ne (by decide), hτ4, setR38_ne (by decide), hτ3, setR38_ne (by decide), hτ2, setR38_ne (by decide), hτ1, setR38_ne (by decide)])
  obtain ⟨τ6, hτ6⟩ : ∃ x, x = setR τ5 15 0 := ⟨_, rfl⟩; rw [← hτ6] at t15
  have t14 := zeroReg_spec (w := w) (14 : Fin 38) (ρ1 14) τ6 pos
    (by rw [hτ6, setR38_ne (by decide), hτ5, setR38_ne (by decide), hτ4, setR38_ne (by decide),
            hτ3, setR38_ne (by decide), hτ2, setR38_ne (by decide), hτ1, setR38_ne (by decide)])
  obtain ⟨τ7, hτ7⟩ : ∃ x, x = setR τ6 14 0 := ⟨_, rfl⟩; rw [← hτ7] at t14
  have t13 := zeroReg_spec (w := w) (13 : Fin 38) (ρ1 13) τ7 pos
    (by rw [hτ7, setR38_ne (by decide), hτ6, setR38_ne (by decide), hτ5, setR38_ne (by decide),
            hτ4, setR38_ne (by decide), hτ3, setR38_ne (by decide), hτ2, setR38_ne (by decide), hτ1, setR38_ne (by decide)])
  have hfin : setR τ7 13 0 = ρ := by
    funext i
    by_cases h13i : i.val < 13
    · rw [setR38_ne (by omega), hτ7, setR38_ne (by omega), hτ6, setR38_ne (by omega),
          hτ5, setR38_ne (by omega), hτ4, setR38_ne (by omega), hτ3, setR38_ne (by omega),
          hτ2, setR38_ne (by omega), hτ1, setR38_ne (by omega), h1_lo i h13i]
    · by_cases h21i : 21 ≤ i.val
      · rw [setR38_ne (by omega), hτ7, setR38_ne (by omega), hτ6, setR38_ne (by omega),
            hτ5, setR38_ne (by omega), hτ4, setR38_ne (by omega), hτ3, setR38_ne (by omega),
            hτ2, setR38_ne (by omega), hτ1, setR38_ne (by omega), h1_z21 i h21i, hz i (by omega)]
      · have hv : i.val = 13 ∨ i.val = 14 ∨ i.val = 15 ∨ i.val = 16 ∨
                  i.val = 17 ∨ i.val = 18 ∨ i.val = 19 ∨ i.val = 20 := by omega
        rcases hv with h | h | h | h | h | h | h | h
        · have : i = 13 := Fin.ext h; subst this; rw [setR_same, hz 13 (by decide)]
        · have : i = 14 := Fin.ext h; subst this; rw [setR38_ne (by decide), hτ7, setR_same, hz 14 (by decide)]
        · have : i = 15 := Fin.ext h; subst this; rw [setR38_ne (by decide), hτ7, setR38_ne (by decide), hτ6, setR_same, hz 15 (by decide)]
        · have : i = 16 := Fin.ext h; subst this
          rw [setR38_ne (by decide), hτ7, setR38_ne (by decide), hτ6, setR38_ne (by decide), hτ5, setR_same, hz 16 (by decide)]
        · have : i = 17 := Fin.ext h; subst this
          rw [setR38_ne (by decide), hτ7, setR38_ne (by decide), hτ6, setR38_ne (by decide), hτ5, setR38_ne (by decide), hτ4, setR_same, hz 17 (by decide)]
        · have : i = 18 := Fin.ext h; subst this
          rw [setR38_ne (by decide), hτ7, setR38_ne (by decide), hτ6, setR38_ne (by decide), hτ5, setR38_ne (by decide), hτ4, setR38_ne (by decide), hτ3, setR_same, hz 18 (by decide)]
        · have : i = 19 := Fin.ext h; subst this
          rw [setR38_ne (by decide), hτ7, setR38_ne (by decide), hτ6, setR38_ne (by decide), hτ5, setR38_ne (by decide), hτ4, setR38_ne (by decide), hτ3, setR38_ne (by decide), hτ2, setR_same, hz 19 (by decide)]
        · have : i = 20 := Fin.ext h; subst this
          rw [setR38_ne (by decide), hτ7, setR38_ne (by decide), hτ6, setR38_ne (by decide), hτ5, setR38_ne (by decide), hτ4, setR38_ne (by decide), hτ3, setR38_ne (by decide), hτ2, setR38_ne (by decide), hτ1, setR_same, hz 20 (by decide)]
  rw [hfin] at t13
  have hseq := runs_seq t20 (runs_seq t19 (runs_seq t18 (runs_seq t17 (runs_seq t16 (runs_seq t15 (runs_seq t14 t13))))))
  simp only [List.append_nil] at hseq
  exact runs_mono (by omega) hseq

/-- State-preserving `evenFactorCheckG` emitter (`Stmt 37`, Tier 0 = `0..9`, `ZeroFrom 10`).
    Also emits `(evenFactorCheckG ...).reverse` since `evenFactorCheckG_reverse` is a palindrome. -/
def emitEvenFactorCheckAt (rNb rKb rOut rW1 rP : Fin 38) : Stmt 37 :=
  .seq (evenCheckSetupA rNb rKb rOut rW1 rP)
  (.seq (evenCheckSetupB rW1 rP)
  (.seq (shiftStmt 12 emitEvenCheckFwdAt)
  (.seq (shiftStmt 12 (emitCXLin 4 3 5 8 7 0 0))
  (.seq (shiftStmt 12 emitEvenCheckRevAt)
        evenCheckTeardown))))

theorem emitEvenFactorCheckAt_spec {m : Nat} {w : List OutSym}
    (rNb rKb rOut rW1 rP : Fin 38)
    (hNb : rNb.val < 10) (hKb : rKb.val < 10) (hOut : rOut.val < 10)
    (hW1 : rW1.val < 10) (hP : rP.val < 10)
    (W : Nat) (ρ : Regs 37) (pos : Nat) (hz : ZeroFrom 10 ρ)
    (hW1eq : ρ rW1 = W + 1) (hW2 : 2 ≤ W)
    (hNm : ρ rNb + (W + 1) ≤ m) (hKm : ρ rKb + (W + 1) ≤ m)
    (hOm : ρ rOut < m) (hPm : ρ rP + evenCheckSize W ≤ m)
    (hNP : ρ rNb + (W + 1) ≤ ρ rP ∨ ρ rP + evenCheckSize W ≤ ρ rNb)
    (hKP : ρ rKb + (W + 1) ≤ ρ rP ∨ ρ rP + evenCheckSize W ≤ ρ rKb)
    (hOP : ρ rOut < ρ rP ∨ ρ rP + evenCheckSize W ≤ ρ rOut) :
    Runs w (emitEvenFactorCheckAt rNb rKb rOut rW1 rP) ρ pos ρ pos
      ((W + 1) * (8448 * m + 1500) + 13000 * m + 6500)
      (encodeQuantumGates (compile m (evenFactorCheckG (ρ rNb) (ρ rKb) (ρ rOut) W (ρ rP)))) := by
  have hsz := evenCheckSize_closed W
  obtain ⟨ρ5, h5_lo, h5_z18, h5_13, h5_14, h5_15, h5_16, h5_17, s1a⟩ :=
    evenCheckSetupA_spec (m := m) (w := w) rNb rKb rOut rW1 rP hNb hKb hOut hW1 hP W ρ pos hz
      hW1eq hNm hKm hOm hPm
  obtain ⟨ρ1, h1_5, h1_z21, h1_18, h1_19, h1_20, s1b⟩ :=
    evenCheckSetupB_spec (m := m) (w := w) rW1 rP hW1 hP W (ρ rP) ρ5 pos h5_z18
      (by rw [h5_lo rW1 (by omega), hW1eq]) (h5_lo rP (by omega)) hPm
  have h1_lo : ∀ i : Fin 38, i.val < 13 → ρ1 i = ρ i := fun i hi => by rw [h1_5 i (by omega), h5_lo i hi]
  have h1_13 : ρ1 13 = ρ rNb := by rw [h1_5 13 (by decide), h5_13]
  have h1_14 : ρ1 14 = ρ rKb := by rw [h1_5 14 (by decide), h5_14]
  have h1_15 : ρ1 15 = ρ rOut := by rw [h1_5 15 (by decide), h5_15]
  have h1_16 : ρ1 16 = ρ rP := by rw [h1_5 16 (by decide), h5_16]
  have h1_17 : ρ1 17 = W + 1 := by rw [h1_5 17 (by decide), h5_17]
  let σ1 : Regs 25 := fun i => ρ1 (shiftReg 12 25 i)
  have hσ1_z : ZeroFrom 14 σ1 := fun i hi => by
    simp only [σ1, shiftReg]; exact h1_z21 ⟨12 + i.val, by omega⟩ (by dsimp; omega)
  have s2' := emitEvenCheckFwdAt_spec (m := m) (w := w) (ρ rNb) (ρ rKb) (ρ rP) W σ1 pos hσ1_z
    h1_13 h1_14 h1_16 h1_17 h1_18 h1_19 h1_20 hW2 hNm hKm hPm hNP hKP
  have s2 := runs_shiftStmt_self (d := 12) s2' ρ1 (fun _ => rfl)
  have s3' := emitCXLin_spec (m := m) (w := w) 4 3 5 (by decide) (by decide) (by decide) 8 7 0 0
    σ1 pos hσ1_z
    (by show ρ1 16 + 8 * ρ1 17 + 7 < m; rw [h1_16, h1_17]; omega)
    (by show ρ1 15 + 0 * ρ1 17 + 0 < m; rw [h1_15]; omega)
    (by show ρ1 16 + 8 * ρ1 17 + 7 ≠ ρ1 15 + 0 * ρ1 17 + 0; rw [h1_16, h1_17, h1_15]; omega)
  have s3 := runs_shiftStmt_self (d := 12) s3' ρ1 (fun _ => rfl)
  have s4' := emitEvenCheckRevAt_spec (m := m) (w := w) (ρ rNb) (ρ rKb) (ρ rP) W σ1 pos hσ1_z
    h1_13 h1_14 h1_16 h1_17 h1_18 h1_19 h1_20 hW2 hNm hKm hPm hNP hKP
  have s4 := runs_shiftStmt_self (d := 12) s4' ρ1 (fun _ => rfl)
  have s5 := evenCheckTeardown_spec (m := m) (w := w) ρ ρ1 pos hz h1_lo h1_z21
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hseq := runs_seq s1a (runs_seq s1b (runs_seq s2 (runs_seq s3 (runs_seq s4 s5))))
  simp only [List.nil_append, List.append_nil] at hseq
  have hout :
      encodeQuantumGates (compile m (evenCheckFwd (ρ rNb) (ρ rKb) W (ρ rP))) ++
      (encodeQuantumGates (compile m [AG.cx (σ1 4 + 8 * σ1 5 + 7) (σ1 3 + 0 * σ1 5 + 0)]) ++
       encodeQuantumGates (compile m (evenCheckFwd (ρ rNb) (ρ rKb) W (ρ rP)).reverse)) =
      encodeQuantumGates (compile m (evenFactorCheckG (ρ rNb) (ρ rKb) (ρ rOut) W (ρ rP))) := by
    have hcx : σ1 4 + 8 * σ1 5 + 7 = ρ rP + ecOffAnd W + 2 := by
      show ρ1 16 + 8 * ρ1 17 + 7 = _; rw [h1_16, h1_17]
      unfold ecOffAnd ecOffFl ecOffG2 ecOffG1 geqSize; omega
    have hout_w : σ1 3 + 0 * σ1 5 + 0 = ρ rOut := by
      show ρ1 15 + 0 * ρ1 17 + 0 = _; rw [h1_15]; omega
    rw [hcx, hout_w]
    unfold evenFactorCheckG; simp only [encodeQuantumGates_compile_append, List.append_assoc]
  rw [hout] at hseq
  refine runs_mono ?_ hseq
  have hmul : (W + 1) * (4224 * m + 740) + (W + 1) * (4224 * m + 760) =
      (W + 1) * (8448 * m + 1500) := by
    rw [← Nat.mul_add, show (4224 * m + 740) + (4224 * m + 760) = 8448 * m + 1500 by omega]
  have hlin : (16 * (8 + 0) + 276) * m = 404 * m := rfl
  rw [hlin]
  omega

/-! ## 4. State-preserving `evenOrGcdWitnessG` emitter (`Stmt 37`, Tier 0 = `0..7`) -/

/-- Emit `evenFactorCheckG Nb Kb p W (p + 2)` using `reg 8 := p + 2` as temp, restoring `ZeroFrom 8`. -/
private def emitEogEvenPart (rNb rKb rW1 rP : Fin 38) : Stmt 37 :=
  .seq (addCopies rP 8 15 1)
  (.seq (addIncs 8 2)
  (.seq (emitEvenFactorCheckAt rNb rKb rP rW1 8)
        (zeroReg 8)))

private theorem emitEogEvenPart_spec {m : Nat} {w : List OutSym}
    (rNb rKb rW1 rP : Fin 38)
    (hNb : rNb.val < 8) (hKb : rKb.val < 8) (hW1 : rW1.val < 8) (hP : rP.val < 8)
    (W : Nat) (ρ : Regs 37) (pos : Nat) (hz : ZeroFrom 8 ρ)
    (hW1eq : ρ rW1 = W + 1) (hW2 : 2 ≤ W)
    (hNm : ρ rNb + (W + 1) ≤ m) (hKm : ρ rKb + (W + 1) ≤ m)
    (hPm : ρ rP + evenOrGcdSize W ≤ m)
    (hNP : Out (ρ rNb) (W + 1) (ρ rP) (evenOrGcdSize W))
    (hKP : Out (ρ rKb) (W + 1) (ρ rP) (evenOrGcdSize W)) :
    Runs w (emitEogEvenPart rNb rKb rW1 rP) ρ pos ρ pos
      ((W + 1) * (8448 * m + 1500) + 13100 * m + 6600)
      (encodeQuantumGates (compile m (evenFactorCheckG (ρ rNb) (ρ rKb) (ρ rP + eogOffF1 W) W (ρ rP + eogOffEven W)))) := by
  have heog : evenOrGcdSize W = 2 + evenCheckSize W + gcdWitnessSize W := rfl
  have s1 := addCopies_spec (w := w) rP 8 15 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide) 1 ρ pos (hz 15 (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 8 (ρ 8 + 1 * ρ rP) := ⟨_, rfl⟩; rw [← hρ1] at s1
  have s2 := addIncs_spec (w := w) (8 : Fin 38) 2 ρ1 pos
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 8 (ρ1 8 + 2) := ⟨_, rfl⟩; rw [← hρ2] at s2
  have h2_lo : ∀ i : Fin 38, i.val < 8 → ρ2 i = ρ i := fun i hi => by
    rw [hρ2, setR38_ne (by omega), hρ1, setR38_ne (by omega)]
  have h2_8 : ρ2 8 = ρ rP + 2 := by rw [hρ2, setR_same, hρ1, setR_same, hz 8 (by decide)]; omega
  have h2_z10 : ZeroFrom 10 ρ2 := fun i hi => by
    rw [hρ2, setR38_ne (by omega), hρ1, setR38_ne (by omega)]; exact hz i (by omega)
  have s3 := emitEvenFactorCheckAt_spec (m := m) (w := w) rNb rKb rP rW1 8
    (by omega) (by omega) (by omega) (by omega) (by decide) W ρ2 pos h2_z10
    (by rw [h2_lo rW1 hW1, hW1eq]) hW2
    (by rw [h2_lo rNb hNb]; exact hNm) (by rw [h2_lo rKb hKb]; exact hKm)
    (by rw [h2_lo rP hP]; omega) (by rw [h2_8]; omega)
    (by rw [h2_lo rNb hNb, h2_8]; unfold Out at hNP; omega)
    (by rw [h2_lo rKb hKb, h2_8]; unfold Out at hKP; omega)
    (by rw [h2_lo rP hP, h2_8]; omega)
  rw [h2_lo rNb hNb, h2_lo rKb hKb, h2_lo rP hP, h2_8] at s3
  have s4 := zeroReg_spec (w := w) (8 : Fin 38) (ρ rP + 2) ρ2 pos h2_8
  have hfin : setR ρ2 8 0 = ρ := by
    funext i; by_cases hi : i = 8
    · subst hi; rw [setR_same, hz 8 (by decide)]
    · rw [setR_other _ _ hi, hρ2, setR_other _ _ hi, hρ1, setR_other _ _ hi]
  rw [hfin] at s4
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 s4))
  simp only [List.nil_append, List.append_nil] at hseq
  have hout : evenFactorCheckG (ρ rNb) (ρ rKb) (ρ rP) W (ρ rP + 2) =
      evenFactorCheckG (ρ rNb) (ρ rKb) (ρ rP + eogOffF1 W) W (ρ rP + eogOffEven W) := by
    unfold eogOffF1 eogOffEven; simp
  rw [hout] at hseq
  refine runs_mono ?_ hseq
  have hleP : ρ rP ≤ m := by omega
  have hleP2 : ρ rP + 2 ≤ m := by omega
  omega

/-- Emit `orAccumG (ρ rP) (ρ rF2) (ρ rOut)` using `12, 13, 14` via `shiftStmt 12`. -/
private def emitEogOrPart (rP rF2 rOut : Fin 38) : Stmt 37 :=
  .seq (addCopies rP 12 26 1)
  (.seq (addCopies rF2 13 26 1)
  (.seq (addCopies rOut 14 26 1)
  (.seq (shiftStmt 12 (emitOrAccumAt 0 1 2))
  (.seq (zeroReg 14)
  (.seq (zeroReg 13)
        (zeroReg 12))))))

private theorem emitEogOrPart_spec {m : Nat} {w : List OutSym}
    (rP rF2 rOut : Fin 38) (hP : rP.val < 10) (hF2 : rF2.val < 10) (hOut : rOut.val < 10)
    (ρ : Regs 37) (pos : Nat) (hz : ZeroFrom 10 ρ)
    (hPm : ρ rP < m) (hF2m : ρ rF2 < m) (hOm : ρ rOut < m)
    (hPO : ρ rP ≠ ρ rOut) (hF2O : ρ rF2 ≠ ρ rOut) :
    Runs w (emitEogOrPart rP rF2 rOut) ρ pos ρ pos (1400 * m + 700)
      (encodeQuantumGates (compile m (orAccumG (ρ rP) (ρ rF2) (ρ rOut)))) := by
  have s1 := addCopies_spec (w := w) rP 12 26 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide) 1 ρ pos (hz 26 (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 12 (ρ 12 + 1 * ρ rP) := ⟨_, rfl⟩; rw [← hρ1] at s1
  have s2 := addCopies_spec (w := w) rF2 13 26 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide) 1 ρ1 pos
    (by rw [hρ1, setR38_ne (by decide)]; exact hz 26 (by decide))
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 13 (ρ1 13 + 1 * ρ1 rF2) := ⟨_, rfl⟩; rw [← hρ2] at s2
  have s3 := addCopies_spec (w := w) rOut 14 26 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide) 1 ρ2 pos
    (by rw [hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide)]; exact hz 26 (by decide))
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 14 (ρ2 14 + 1 * ρ2 rOut) := ⟨_, rfl⟩; rw [← hρ3] at s3
  have h1_F2 : ρ1 rF2 = ρ rF2 := by rw [hρ1, setR38_ne (by omega)]
  have h2_Out : ρ2 rOut = ρ rOut := by rw [hρ2, setR38_ne (by omega), hρ1, setR38_ne (by omega)]
  have h3_12 : ρ3 12 = ρ rP := by
    rw [hρ3, setR38_ne (by decide), hρ2, setR38_ne (by decide), hρ1, setR_same, hz 12 (by decide)]; omega
  have h3_13 : ρ3 13 = ρ rF2 := by
    rw [hρ3, setR38_ne (by decide), hρ2, setR_same, h1_F2, hρ1, setR38_ne (by decide), hz 13 (by decide)]; omega
  have h3_14 : ρ3 14 = ρ rOut := by
    rw [hρ3, setR_same, h2_Out, hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide), hz 14 (by decide)]; omega
  let σ3 : Regs 25 := fun i => ρ3 (shiftReg 12 25 i)
  have hσ3_z : ZeroFrom 14 σ3 := fun i hi => by
    simp only [σ3, shiftReg]
    rw [hρ3, setR38_ne (by dsimp; omega), hρ2, setR38_ne (by dsimp; omega), hρ1, setR38_ne (by dsimp; omega)]
    exact hz ⟨12 + i.val, by omega⟩ (by dsimp; omega)
  have s4' := emitOrAccumAt_spec (m := m) (w := w) 0 1 2 (by decide) (by decide) (by decide) σ3 pos hσ3_z
    (by show ρ3 12 < m; rw [h3_12]; exact hPm)
    (by show ρ3 13 < m; rw [h3_13]; exact hF2m)
    (by show ρ3 14 < m; rw [h3_14]; exact hOm)
    (by show ρ3 12 ≠ ρ3 14; rw [h3_12, h3_14]; exact hPO)
    (by show ρ3 13 ≠ ρ3 14; rw [h3_13, h3_14]; exact hF2O)
  have s4 := runs_shiftStmt_self (d := 12) s4' ρ3 (fun _ => rfl)
  have h3_eq : orAccumG (σ3 0) (σ3 1) (σ3 2) = orAccumG (ρ rP) (ρ rF2) (ρ rOut) := by
    show orAccumG (ρ3 12) (ρ3 13) (ρ3 14) = _; rw [h3_12, h3_13, h3_14]
  rw [h3_eq] at s4
  have s5 := zeroReg_spec (w := w) (14 : Fin 38) (ρ rOut) ρ3 pos h3_14
  set ρ4 := setR ρ3 14 0
  have s6 := zeroReg_spec (w := w) (13 : Fin 38) (ρ rF2) ρ4 pos (by dsimp only [ρ4]; rw [setR38_ne (by decide), h3_13])
  set ρ5 := setR ρ4 13 0
  have s7 := zeroReg_spec (w := w) (12 : Fin 38) (ρ rP) ρ5 pos (by dsimp only [ρ5, ρ4]; rw [setR38_ne (by decide), setR38_ne (by decide), h3_12])
  have hfin : setR ρ5 12 0 = ρ := by
    funext i
    by_cases h12 : i = 12
    · subst h12; rw [setR_same, hz 12 (by decide)]
    · rw [setR_other _ _ h12]
      by_cases h13 : i = 13
      · subst h13; simp [ρ5, setR_same, hz 13 (by decide)]
      · simp only [ρ5, setR_other _ _ h13]
        by_cases h14 : i = 14
        · subst h14; simp [ρ4, setR_same, hz 14 (by decide)]
        · simp only [ρ4, setR_other _ _ h14, hρ3, hρ2, hρ1, setR_other _ _ h13, setR_other _ _ h12]
  rw [hfin] at s7
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6 s7)))))
  simp only [List.nil_append, List.append_nil] at hseq
  refine runs_mono ?_ hseq
  rw [h1_F2, h2_Out]
  omega

/-- Setup `8 := p + 1` and `9 := p + eogOffGcd W` for `emitEvenOrGcdWitnessAt`. -/
private def eogGcdSetup (rW1 rP : Fin 38) : Stmt 37 :=
  .seq (addCopies rP 8 15 1)
  (.seq (.inc 8)
  (.seq (addCopies rP 9 15 1)
  (.seq (addCopies rW1 9 15 8)
        (addIncs 9 10))))

private theorem eogGcdSetup_spec {m : Nat} {w : List OutSym}
    (rW1 rP : Fin 38) (hW1 : rW1.val < 8) (hP : rP.val < 8)
    (W : Nat) (ρ : Regs 37) (pos : Nat) (hz : ZeroFrom 8 ρ)
    (hW1eq : ρ rW1 = W + 1) (hPm : ρ rP + evenOrGcdSize W ≤ m) :
    ∃ ρ5, (∀ i : Fin 38, i.val < 8 → ρ5 i = ρ i) ∧ ZeroFrom 10 ρ5 ∧
      ρ5 8 = ρ rP + 1 ∧ ρ5 9 = ρ rP + eogOffGcd W ∧
      Runs w (eogGcdSetup rW1 rP) ρ pos ρ5 pos (180 * m + 120) [] := by
  have heog : evenOrGcdSize W = eogOffGcd W + gcdWitnessSize W := rfl
  have hoff := eogOffGcd_closed W
  have s2 := addCopies_spec (w := w) rP 8 15 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide) 1 ρ pos (hz 15 (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 8 (ρ 8 + 1 * ρ rP) := ⟨_, rfl⟩; rw [← hρ1] at s2
  have s3 : Runs w (.inc (8 : Fin 38)) ρ1 pos (setR ρ1 8 (ρ1 8 + 1)) pos 1 [] :=
    ⟨1, Nat.le_refl _, Exec.inc 8 ρ1 pos⟩
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 8 (ρ1 8 + 1) := ⟨_, rfl⟩; rw [← hρ2] at s3
  have s4 := addCopies_spec (w := w) rP 9 15 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide) 1 ρ2 pos
    (by rw [hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide)]; exact hz 15 (by decide))
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 9 (ρ2 9 + 1 * ρ2 rP) := ⟨_, rfl⟩; rw [← hρ3] at s4
  have s5 := addCopies_spec (w := w) rW1 9 15 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide) 8 ρ3 pos
    (by rw [hρ3, setR38_ne (by decide), hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide)]; exact hz 15 (by decide))
  obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 9 (ρ3 9 + 8 * ρ3 rW1) := ⟨_, rfl⟩; rw [← hρ4] at s5
  have s6 := addIncs_spec (w := w) (9 : Fin 38) 10 ρ4 pos
  obtain ⟨ρ5, hρ5⟩ : ∃ x, x = setR ρ4 9 (ρ4 9 + 10) := ⟨_, rfl⟩; rw [← hρ5] at s6
  have h2_P : ρ2 rP = ρ rP := by rw [hρ2, setR38_ne (by omega), hρ1, setR38_ne (by omega)]
  have h3_W1 : ρ3 rW1 = W + 1 := by rw [hρ3, setR38_ne (by omega), hρ2, setR38_ne (by omega), hρ1, setR38_ne (by omega), hW1eq]
  have h5_lo : ∀ i : Fin 38, i.val < 8 → ρ5 i = ρ i := fun i hi => by
    rw [hρ5, setR38_ne (by omega), hρ4, setR38_ne (by omega), hρ3, setR38_ne (by omega),
        hρ2, setR38_ne (by omega), hρ1, setR38_ne (by omega)]
  have h5_8 : ρ5 8 = ρ rP + 1 := by
    rw [hρ5, setR38_ne (by decide), hρ4, setR38_ne (by decide), hρ3, setR38_ne (by decide),
        hρ2, setR_same, hρ1, setR_same, hz 8 (by decide)]; omega
  have h5_9 : ρ5 9 = ρ rP + eogOffGcd W := by
    rw [hρ5, setR_same, hρ4, setR_same, h3_W1, hρ3, setR_same, h2_P,
        hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide), hz 9 (by decide), hoff]; omega
  have h5_z10 : ZeroFrom 10 ρ5 := fun i hi => by
    rw [hρ5, setR38_ne (by omega), hρ4, setR38_ne (by omega), hρ3, setR38_ne (by omega),
        hρ2, setR38_ne (by omega), hρ1, setR38_ne (by omega)]
    exact hz i (by omega)
  have hseq := runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 s6)))
  simp only [List.append_nil] at hseq
  refine ⟨ρ5, h5_lo, h5_z10, h5_8, h5_9, runs_mono ?_ hseq⟩
  rw [h2_P, h3_W1]
  omega

/-- State-preserving `evenOrGcdWitnessG` emitter (`Stmt 37`, Tier 0 = `0..7`, `ZeroFrom 8`). -/
def emitEvenOrGcdWitnessAt (rNb rKb rAb rOut rW rW1 rP : Fin 38) : Stmt 37 :=
  .seq (emitEogEvenPart rNb rKb rW1 rP)
  (.seq (eogGcdSetup rW1 rP)
  (.seq (emitGcdWitnessAt rNb rKb rAb 8 rW rW1 9)
  (.seq (emitEogOrPart rP 8 rOut)
  (.seq (emitGcdWitnessAt rNb rKb rAb 8 rW rW1 9)
  (.seq (zeroReg 9)
  (.seq (zeroReg 8)
        (emitEogEvenPart rNb rKb rW1 rP)))))))

private theorem eog_cost_le (k m : Nat) :
    ((k * (8448 * m + 1500) + 13100 * m + 6600) +
     (k * (k * (k * (97536 * m + 16824) + 134560 * m + 66190) + 138000 * m + 82100) + 31000 * m + 17000) +
     (1400 * m + 700) +
     (k * (k * (k * (97536 * m + 16824) + 134560 * m + 66190) + 138000 * m + 82100) + 31000 * m + 17000) +
     (k * (8448 * m + 1500) + 13100 * m + 6600) + 300 * m + 200) ≤
    k * (k * (k * (195072 * m + 33648) + 269120 * m + 132380) + 292896 * m + 167200) + 90000 * m + 49000 := by
  have hma : ∀ a b : Nat, k * a + k * b = k * (a + b) := fun a b => (Nat.mul_add k a b).symm
  have h1 : k * (97536 * m + 16824) + k * (97536 * m + 16824) = k * (195072 * m + 33648) := by
    rw [hma, show (97536 * m + 16824) + (97536 * m + 16824) = 195072 * m + 33648 by omega]
  have h2 : k * (k * (97536 * m + 16824) + 134560 * m + 66190) +
      k * (k * (97536 * m + 16824) + 134560 * m + 66190) =
      k * (k * (195072 * m + 33648) + 269120 * m + 132380) := by
    rw [hma]; apply congrArg (k * ·)
    have h : ∀ A B : Nat, A + A = B → A + 134560 * m + 66190 + (A + 134560 * m + 66190) = B + 269120 * m + 132380 := by intros; omega
    exact h _ _ h1
  have h3 : k * (k * (k * (97536 * m + 16824) + 134560 * m + 66190) + 138000 * m + 82100) +
      k * (k * (k * (97536 * m + 16824) + 134560 * m + 66190) + 138000 * m + 82100) =
      k * (k * (k * (195072 * m + 33648) + 269120 * m + 132380) + 276000 * m + 164200) := by
    rw [hma]; apply congrArg (k * ·)
    have h : ∀ A B : Nat, A + A = B → A + 138000 * m + 82100 + (A + 138000 * m + 82100) = B + 276000 * m + 164200 := by intros; omega
    exact h _ _ h2
  have h4 : k * (8448 * m + 1500) + k * (8448 * m + 1500) = k * (16896 * m + 3000) := by
    rw [hma, show (8448 * m + 1500) + (8448 * m + 1500) = 16896 * m + 3000 by omega]
  have h5 : k * (k * (k * (195072 * m + 33648) + 269120 * m + 132380) + 276000 * m + 164200) +
      k * (16896 * m + 3000) =
      k * (k * (k * (195072 * m + 33648) + 269120 * m + 132380) + 292896 * m + 167200) := by
    rw [hma]; apply congrArg (k * ·)
    have h : ∀ A : Nat, A + 276000 * m + 164200 + (16896 * m + 3000) = A + 292896 * m + 167200 := by intros; omega
    exact h _
  have hfin : ∀ A B C D E : Nat, A + A = C → B + B = D → D + C = E →
      ((A + 13100 * m + 6600) + (B + 31000 * m + 17000) + (1400 * m + 700) +
       (B + 31000 * m + 17000) + (A + 13100 * m + 6600) + 300 * m + 200) ≤
      E + 90000 * m + 49000 := by intros; omega
  exact hfin _ _ _ _ _ h4 h3 h5

theorem emitEvenOrGcdWitnessAt_spec {m : Nat} {w : List OutSym}
    (rNb rKb rAb rOut rW rW1 rP : Fin 38)
    (hNb : rNb.val < 8) (hKb : rKb.val < 8) (hAb : rAb.val < 8) (hOut : rOut.val < 8)
    (hW : rW.val < 8) (hW1 : rW1.val < 8) (hP : rP.val < 8)
    (ρ : Regs 37) (pos : Nat) (hz : ZeroFrom 8 ρ)
    (hW1eq : ρ rW1 = ρ rW + 1) (hW2 : 2 ≤ ρ rW)
    (hNm : ρ rNb + (ρ rW + 1) ≤ m) (hKm : ρ rKb + (ρ rW + 1) ≤ m)
    (hAm : ρ rAb + (ρ rW + 1) ≤ m) (hPm : ρ rP + evenOrGcdSize (ρ rW) ≤ m) (hOm : ρ rOut < m)
    (hNP : Out (ρ rNb) (ρ rW + 1) (ρ rP) (evenOrGcdSize (ρ rW)))
    (hKP : Out (ρ rKb) (ρ rW + 1) (ρ rP) (evenOrGcdSize (ρ rW)))
    (hAP : Out (ρ rAb) (ρ rW + 1) (ρ rP) (evenOrGcdSize (ρ rW)))
    (hOP : ρ rOut < ρ rP ∨ ρ rP + evenOrGcdSize (ρ rW) ≤ ρ rOut) :
    Runs w (emitEvenOrGcdWitnessAt rNb rKb rAb rOut rW rW1 rP) ρ pos ρ pos
      ((ρ rW + 1) * ((ρ rW + 1) * ((ρ rW + 1) * (195072 * m + 33648) + 269120 * m + 132380) +
        292896 * m + 167200) + 90000 * m + 49000)
      (encodeQuantumGates (compile m (evenOrGcdWitnessG (ρ rNb) (ρ rKb) (ρ rAb) (ρ rOut) (ρ rW) (ρ rP)))) := by
  have heog : evenOrGcdSize (ρ rW) = eogOffGcd (ρ rW) + gcdWitnessSize (ρ rW) := rfl
  have hoff := eogOffGcd_closed (ρ rW)
  have s1 := emitEogEvenPart_spec (m := m) (w := w) rNb rKb rW1 rP hNb hKb hW1 hP (ρ rW) ρ pos hz
    hW1eq hW2 hNm hKm hPm hNP hKP
  obtain ⟨ρ5, h5_lo, h5_z10, h5_8, h5_9, s2⟩ :=
    eogGcdSetup_spec (m := m) (w := w) rW1 rP hW1 hP (ρ rW) ρ pos hz hW1eq hPm
  have s3 := emitGcdWitnessAt_spec (m := m) (w := w) rNb rKb rAb 8 rW rW1 9
    (by omega) (by omega) (by omega) (by decide) (by omega) (by omega) (by decide) ρ5 pos h5_z10
    (by rw [h5_lo rW1 hW1, h5_lo rW hW, hW1eq]) (by rw [h5_lo rW hW]; omega)
    (by rw [h5_lo rNb hNb, h5_lo rW hW]; exact hNm)
    (by rw [h5_lo rKb hKb, h5_lo rW hW]; exact hKm)
    (by rw [h5_lo rAb hAb, h5_lo rW hW]; exact hAm)
    (by rw [h5_9, h5_lo rW hW]; omega)
    (by rw [h5_8]; omega)
    (by rw [h5_lo rNb hNb, h5_lo rW hW, h5_9]; unfold Out at hNP ⊢; omega)
    (by rw [h5_lo rKb hKb, h5_lo rW hW, h5_9]; unfold Out at hKP ⊢; omega)
    (by rw [h5_lo rAb hAb, h5_lo rW hW, h5_9]; unfold Out at hAP ⊢; omega)
    (by rw [h5_8, h5_9, h5_lo rW hW]; omega)
  rw [h5_lo rNb hNb, h5_lo rKb hKb, h5_lo rAb hAb, h5_lo rW hW, h5_8, h5_9] at s3
  have s4 := emitEogOrPart_spec (m := m) (w := w) rP 8 rOut (by omega) (by decide) (by omega) ρ5 pos h5_z10
    (by rw [h5_lo rP hP]; omega) (by rw [h5_8]; omega) (by rw [h5_lo rOut hOut]; exact hOm)
    (by rw [h5_lo rP hP, h5_lo rOut hOut]; omega)
    (by rw [h5_8, h5_lo rOut hOut]; omega)
  rw [h5_lo rP hP, h5_8, h5_lo rOut hOut] at s4
  have s5 := s3
  have s6 := zeroReg_spec (w := w) (9 : Fin 38) (ρ rP + eogOffGcd (ρ rW)) ρ5 pos h5_9
  set ρ6 := setR ρ5 9 0
  have s7 := zeroReg_spec (w := w) (8 : Fin 38) (ρ rP + 1) ρ6 pos (by dsimp only [ρ6]; rw [setR38_ne (by decide), h5_8])
  have hfin : setR ρ6 8 0 = ρ := by
    funext i
    by_cases h8 : i = 8
    · subst h8; rw [setR_same, hz 8 (by decide)]
    · rw [setR_other _ _ h8]
      by_cases h9 : i = 9
      · subst h9; simp [ρ6, setR_same, hz 9 (by decide)]
      · dsimp only [ρ6]; rw [setR_other _ _ h9]
        by_cases hlt : i.val < 8
        · exact h5_lo i hlt
        · have hi8 : i.val ≠ 8 := fun h => h8 (Fin.ext h)
          have hi9 : i.val ≠ 9 := fun h => h9 (Fin.ext h)
          rw [h5_z10 i (by omega), hz i (by omega)]
  rw [hfin] at s7
  have s8 := s1
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6 (runs_seq s7 s8))))))
  simp only [List.nil_append] at hseq
  have hout :
      encodeQuantumGates (compile m (evenFactorCheckG (ρ rNb) (ρ rKb) (ρ rP + eogOffF1 (ρ rW)) (ρ rW) (ρ rP + eogOffEven (ρ rW)))) ++
      (encodeQuantumGates (compile m (gcdWitnessCheckG (ρ rNb) (ρ rKb) (ρ rAb) (ρ rP + 1) (ρ rW) (ρ rP + eogOffGcd (ρ rW)))) ++
      (encodeQuantumGates (compile m (orAccumG (ρ rP) (ρ rP + 1) (ρ rOut))) ++
      (encodeQuantumGates (compile m (gcdWitnessCheckG (ρ rNb) (ρ rKb) (ρ rAb) (ρ rP + 1) (ρ rW) (ρ rP + eogOffGcd (ρ rW)))) ++
       encodeQuantumGates (compile m (evenFactorCheckG (ρ rNb) (ρ rKb) (ρ rP + eogOffF1 (ρ rW)) (ρ rW) (ρ rP + eogOffEven (ρ rW))))))) =
      encodeQuantumGates (compile m (evenOrGcdWitnessG (ρ rNb) (ρ rKb) (ρ rAb) (ρ rOut) (ρ rW) (ρ rP))) := by
    have hrev1 := gcdWitnessCheckG_reverse (ρ rNb) (ρ rKb) (ρ rAb) (ρ rP + eogOffF2 (ρ rW)) (ρ rW) (ρ rP + eogOffGcd (ρ rW))
    have hrev2 := evenFactorCheckG_reverse (ρ rNb) (ρ rKb) (ρ rP + eogOffF1 (ρ rW)) (ρ rW) (ρ rP + eogOffEven (ρ rW))
    have hf1 : ρ rP + eogOffF1 (ρ rW) = ρ rP := by unfold eogOffF1; omega
    have hf2 : ρ rP + eogOffF2 (ρ rW) = ρ rP + 1 := rfl
    unfold evenOrGcdWitnessG evenOrGcdFwd
    rw [List.reverse_append, hrev1, hrev2, hf1, hf2]
    simp only [encodeQuantumGates_compile_append, List.append_assoc]
  rw [hout] at hseq
  refine runs_mono ?_ hseq
  have hmain := eog_cost_le (ρ rW + 1) m
  have hle3 : ρ rP + eogOffGcd (ρ rW) ≤ m := by omega
  have hle4 : ρ rP + 1 ≤ m := by omega
  omega


/-- State-preserving reverse `(orAccumG (ρ rF1) (ρ rF2) (ρ rOut)).reverse` emitter (`Stmt 25`, `ZeroFrom 14`). -/
def emitOrAccumRevAt (rF1 rF2 rOut : Fin 26) : Stmt 25 :=
  .seq (emitXOff rF2 0)
  (.seq (emitXOff rF1 0)
  (.seq (emitCCXOff rF1 rF2 rOut 0 0 0)
  (.seq (emitXOff rOut 0)
  (.seq (emitXOff rF2 0)
        (emitXOff rF1 0)))))

theorem emitOrAccumRevAt_spec {m : Nat} {w : List OutSym}
    (rF1 rF2 rOut : Fin 26) (h1 : rF1.val < 14) (h2 : rF2.val < 14) (hO : rOut.val < 14)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ)
    (h1m : ρ rF1 < m) (h2m : ρ rF2 < m) (hOm : ρ rOut < m)
    (h1O : ρ rF1 ≠ ρ rOut) (h2O : ρ rF2 ≠ ρ rOut) :
    Runs w (emitOrAccumRevAt rF1 rF2 rOut) ρ pos ρ pos (1300 * m + 600)
      (encodeQuantumGates (compile m (orAccumG (ρ rF1) (ρ rF2) (ρ rOut)).reverse)) := by
  have s1 := emitXOff_spec (m := m) (w := w) rF2 h2 0 ρ pos hz (by omega)
  have s2 := emitXOff_spec (m := m) (w := w) rF1 h1 0 ρ pos hz (by omega)
  have s3 := emitCCXOff_spec (m := m) (w := w) rF1 rF2 rOut h1 h2 hO 0 0 0 ρ pos hz
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have s4 := emitXOff_spec (m := m) (w := w) rOut hO 0 ρ pos hz (by omega)
  have s5 := emitXOff_spec (m := m) (w := w) rF2 h2 0 ρ pos hz (by omega)
  have s6 := emitXOff_spec (m := m) (w := w) rF1 h1 0 ρ pos hz (by omega)
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 s6))))
  have hout :
      encodeQuantumGates (compile m [AG.x (ρ rF2 + 0)]) ++
      (encodeQuantumGates (compile m [AG.x (ρ rF1 + 0)]) ++
      (encodeQuantumGates (compile m [AG.ccx (ρ rF1 + 0) (ρ rF2 + 0) (ρ rOut + 0)]) ++
      (encodeQuantumGates (compile m [AG.x (ρ rOut + 0)]) ++
      (encodeQuantumGates (compile m [AG.x (ρ rF2 + 0)]) ++
       encodeQuantumGates (compile m [AG.x (ρ rF1 + 0)]))))) =
      encodeQuantumGates (compile m (orAccumG (ρ rF1) (ρ rF2) (ρ rOut)).reverse) := by
    unfold orAccumG
    simp only [List.reverse_cons, List.reverse_nil, Nat.add_zero, ← encodeQuantumGates_compile_append,
      List.cons_append, List.nil_append]
  rw [hout] at hseq
  exact runs_mono (by omega) hseq

/-- Emit `(orAccumG (ρ rP) (ρ rF2) (ρ rOut)).reverse` using `12, 13, 14` via `shiftStmt 12`. -/
private def emitEogOrRevPart (rP rF2 rOut : Fin 38) : Stmt 37 :=
  .seq (addCopies rP 12 26 1)
  (.seq (addCopies rF2 13 26 1)
  (.seq (addCopies rOut 14 26 1)
  (.seq (shiftStmt 12 (emitOrAccumRevAt 0 1 2))
  (.seq (zeroReg 14)
  (.seq (zeroReg 13)
        (zeroReg 12))))))

private theorem emitEogOrRevPart_spec {m : Nat} {w : List OutSym}
    (rP rF2 rOut : Fin 38) (hP : rP.val < 10) (hF2 : rF2.val < 10) (hOut : rOut.val < 10)
    (ρ : Regs 37) (pos : Nat) (hz : ZeroFrom 10 ρ)
    (hPm : ρ rP < m) (hF2m : ρ rF2 < m) (hOm : ρ rOut < m)
    (hPO : ρ rP ≠ ρ rOut) (hF2O : ρ rF2 ≠ ρ rOut) :
    Runs w (emitEogOrRevPart rP rF2 rOut) ρ pos ρ pos (1400 * m + 700)
      (encodeQuantumGates (compile m (orAccumG (ρ rP) (ρ rF2) (ρ rOut)).reverse)) := by
  have s1 := addCopies_spec (w := w) rP 12 26 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide) 1 ρ pos (hz 26 (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 12 (ρ 12 + 1 * ρ rP) := ⟨_, rfl⟩; rw [← hρ1] at s1
  have s2 := addCopies_spec (w := w) rF2 13 26 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide) 1 ρ1 pos
    (by rw [hρ1, setR38_ne (by decide)]; exact hz 26 (by decide))
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 13 (ρ1 13 + 1 * ρ1 rF2) := ⟨_, rfl⟩; rw [← hρ2] at s2
  have s3 := addCopies_spec (w := w) rOut 14 26 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide) 1 ρ2 pos
    (by rw [hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide)]; exact hz 26 (by decide))
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 14 (ρ2 14 + 1 * ρ2 rOut) := ⟨_, rfl⟩; rw [← hρ3] at s3
  have h1_F2 : ρ1 rF2 = ρ rF2 := by rw [hρ1, setR38_ne (by omega)]
  have h2_Out : ρ2 rOut = ρ rOut := by rw [hρ2, setR38_ne (by omega), hρ1, setR38_ne (by omega)]
  have h3_12 : ρ3 12 = ρ rP := by
    rw [hρ3, setR38_ne (by decide), hρ2, setR38_ne (by decide), hρ1, setR_same, hz 12 (by decide)]; omega
  have h3_13 : ρ3 13 = ρ rF2 := by
    rw [hρ3, setR38_ne (by decide), hρ2, setR_same, h1_F2, hρ1, setR38_ne (by decide), hz 13 (by decide)]; omega
  have h3_14 : ρ3 14 = ρ rOut := by
    rw [hρ3, setR_same, h2_Out, hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide), hz 14 (by decide)]; omega
  let σ3 : Regs 25 := fun i => ρ3 (shiftReg 12 25 i)
  have hσ3_z : ZeroFrom 14 σ3 := fun i hi => by
    simp only [σ3, shiftReg]
    rw [hρ3, setR38_ne (by dsimp; omega), hρ2, setR38_ne (by dsimp; omega), hρ1, setR38_ne (by dsimp; omega)]
    exact hz ⟨12 + i.val, by omega⟩ (by dsimp; omega)
  have s4' := emitOrAccumRevAt_spec (m := m) (w := w) 0 1 2 (by decide) (by decide) (by decide) σ3 pos hσ3_z
    (by show ρ3 12 < m; rw [h3_12]; exact hPm)
    (by show ρ3 13 < m; rw [h3_13]; exact hF2m)
    (by show ρ3 14 < m; rw [h3_14]; exact hOm)
    (by show ρ3 12 ≠ ρ3 14; rw [h3_12, h3_14]; exact hPO)
    (by show ρ3 13 ≠ ρ3 14; rw [h3_13, h3_14]; exact hF2O)
  have s4 := runs_shiftStmt_self (d := 12) s4' ρ3 (fun _ => rfl)
  have h3_eq : (orAccumG (σ3 0) (σ3 1) (σ3 2)).reverse = (orAccumG (ρ rP) (ρ rF2) (ρ rOut)).reverse := by
    show (orAccumG (ρ3 12) (ρ3 13) (ρ3 14)).reverse = _; rw [h3_12, h3_13, h3_14]
  rw [h3_eq] at s4
  have s5 := zeroReg_spec (w := w) (14 : Fin 38) (ρ rOut) ρ3 pos h3_14
  set ρ4 := setR ρ3 14 0
  have s6 := zeroReg_spec (w := w) (13 : Fin 38) (ρ rF2) ρ4 pos (by dsimp only [ρ4]; rw [setR38_ne (by decide), h3_13])
  set ρ5 := setR ρ4 13 0
  have s7 := zeroReg_spec (w := w) (12 : Fin 38) (ρ rP) ρ5 pos (by dsimp only [ρ5, ρ4]; rw [setR38_ne (by decide), setR38_ne (by decide), h3_12])
  have hfin : setR ρ5 12 0 = ρ := by
    funext i
    by_cases h12 : i = 12
    · subst h12; rw [setR_same, hz 12 (by decide)]
    · rw [setR_other _ _ h12]
      by_cases h13 : i = 13
      · subst h13; simp [ρ5, setR_same, hz 13 (by decide)]
      · simp only [ρ5, setR_other _ _ h13]
        by_cases h14 : i = 14
        · subst h14; simp [ρ4, setR_same, hz 14 (by decide)]
        · simp only [ρ4, setR_other _ _ h14, hρ3, hρ2, hρ1, setR_other _ _ h13, setR_other _ _ h12]
  rw [hfin] at s7
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6 s7)))))
  simp only [List.nil_append, List.append_nil] at hseq
  refine runs_mono ?_ hseq
  rw [h1_F2, h2_Out]
  omega

/-- State-preserving reverse `(evenOrGcdWitnessG ...).reverse` emitter (`Stmt 37`, Tier 0 = `0..7`, `ZeroFrom 8`). -/
def emitEvenOrGcdWitnessRevAt (rNb rKb rAb rOut rW rW1 rP : Fin 38) : Stmt 37 :=
  .seq (emitEogEvenPart rNb rKb rW1 rP)
  (.seq (eogGcdSetup rW1 rP)
  (.seq (emitGcdWitnessAt rNb rKb rAb 8 rW rW1 9)
  (.seq (emitEogOrRevPart rP 8 rOut)
  (.seq (emitGcdWitnessAt rNb rKb rAb 8 rW rW1 9)
  (.seq (zeroReg 9)
  (.seq (zeroReg 8)
        (emitEogEvenPart rNb rKb rW1 rP)))))))

theorem emitEvenOrGcdWitnessRevAt_spec {m : Nat} {w : List OutSym}
    (rNb rKb rAb rOut rW rW1 rP : Fin 38)
    (hNb : rNb.val < 8) (hKb : rKb.val < 8) (hAb : rAb.val < 8) (hOut : rOut.val < 8)
    (hW : rW.val < 8) (hW1 : rW1.val < 8) (hP : rP.val < 8)
    (ρ : Regs 37) (pos : Nat) (hz : ZeroFrom 8 ρ)
    (hW1eq : ρ rW1 = ρ rW + 1) (hW2 : 2 ≤ ρ rW)
    (hNm : ρ rNb + (ρ rW + 1) ≤ m) (hKm : ρ rKb + (ρ rW + 1) ≤ m)
    (hAm : ρ rAb + (ρ rW + 1) ≤ m) (hPm : ρ rP + evenOrGcdSize (ρ rW) ≤ m) (hOm : ρ rOut < m)
    (hNP : Out (ρ rNb) (ρ rW + 1) (ρ rP) (evenOrGcdSize (ρ rW)))
    (hKP : Out (ρ rKb) (ρ rW + 1) (ρ rP) (evenOrGcdSize (ρ rW)))
    (hAP : Out (ρ rAb) (ρ rW + 1) (ρ rP) (evenOrGcdSize (ρ rW)))
    (hOP : ρ rOut < ρ rP ∨ ρ rP + evenOrGcdSize (ρ rW) ≤ ρ rOut) :
    Runs w (emitEvenOrGcdWitnessRevAt rNb rKb rAb rOut rW rW1 rP) ρ pos ρ pos
      ((ρ rW + 1) * ((ρ rW + 1) * ((ρ rW + 1) * (195072 * m + 33648) + 269120 * m + 132380) +
        292896 * m + 167200) + 90000 * m + 49000)
      (encodeQuantumGates (compile m (evenOrGcdWitnessG (ρ rNb) (ρ rKb) (ρ rAb) (ρ rOut) (ρ rW) (ρ rP)).reverse)) := by
  have heog : evenOrGcdSize (ρ rW) = eogOffGcd (ρ rW) + gcdWitnessSize (ρ rW) := rfl
  have hoff := eogOffGcd_closed (ρ rW)
  have s1 := emitEogEvenPart_spec (m := m) (w := w) rNb rKb rW1 rP hNb hKb hW1 hP (ρ rW) ρ pos hz
    hW1eq hW2 hNm hKm hPm hNP hKP
  obtain ⟨ρ5, h5_lo, h5_z10, h5_8, h5_9, s2⟩ :=
    eogGcdSetup_spec (m := m) (w := w) rW1 rP hW1 hP (ρ rW) ρ pos hz hW1eq hPm
  have s3 := emitGcdWitnessAt_spec (m := m) (w := w) rNb rKb rAb 8 rW rW1 9
    (by omega) (by omega) (by omega) (by decide) (by omega) (by omega) (by decide) ρ5 pos h5_z10
    (by rw [h5_lo rW1 hW1, h5_lo rW hW, hW1eq]) (by rw [h5_lo rW hW]; omega)
    (by rw [h5_lo rNb hNb, h5_lo rW hW]; exact hNm)
    (by rw [h5_lo rKb hKb, h5_lo rW hW]; exact hKm)
    (by rw [h5_lo rAb hAb, h5_lo rW hW]; exact hAm)
    (by rw [h5_9, h5_lo rW hW]; omega)
    (by rw [h5_8]; omega)
    (by rw [h5_lo rNb hNb, h5_lo rW hW, h5_9]; unfold Out at hNP ⊢; omega)
    (by rw [h5_lo rKb hKb, h5_lo rW hW, h5_9]; unfold Out at hKP ⊢; omega)
    (by rw [h5_lo rAb hAb, h5_lo rW hW, h5_9]; unfold Out at hAP ⊢; omega)
    (by rw [h5_8, h5_9, h5_lo rW hW]; omega)
  rw [h5_lo rNb hNb, h5_lo rKb hKb, h5_lo rAb hAb, h5_lo rW hW, h5_8, h5_9] at s3
  have s4 := emitEogOrRevPart_spec (m := m) (w := w) rP 8 rOut (by omega) (by decide) (by omega) ρ5 pos h5_z10
    (by rw [h5_lo rP hP]; omega) (by rw [h5_8]; omega) (by rw [h5_lo rOut hOut]; exact hOm)
    (by rw [h5_lo rP hP, h5_lo rOut hOut]; omega)
    (by rw [h5_8, h5_lo rOut hOut]; omega)
  rw [h5_lo rP hP, h5_8, h5_lo rOut hOut] at s4
  have s5 := s3
  have s6 := zeroReg_spec (w := w) (9 : Fin 38) (ρ rP + eogOffGcd (ρ rW)) ρ5 pos h5_9
  set ρ6 := setR ρ5 9 0
  have s7 := zeroReg_spec (w := w) (8 : Fin 38) (ρ rP + 1) ρ6 pos (by dsimp only [ρ6]; rw [setR38_ne (by decide), h5_8])
  have hfin : setR ρ6 8 0 = ρ := by
    funext i
    by_cases h8 : i = 8
    · subst h8; rw [setR_same, hz 8 (by decide)]
    · rw [setR_other _ _ h8]
      by_cases h9 : i = 9
      · subst h9; simp [ρ6, setR_same, hz 9 (by decide)]
      · dsimp only [ρ6]; rw [setR_other _ _ h9]
        by_cases hlt : i.val < 8
        · exact h5_lo i hlt
        · have hi8 : i.val ≠ 8 := fun h => h8 (Fin.ext h)
          have hi9 : i.val ≠ 9 := fun h => h9 (Fin.ext h)
          rw [h5_z10 i (by omega), hz i (by omega)]
  rw [hfin] at s7
  have s8 := s1
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6 (runs_seq s7 s8))))))
  simp only [List.nil_append] at hseq
  have hout :
      encodeQuantumGates (compile m (evenFactorCheckG (ρ rNb) (ρ rKb) (ρ rP + eogOffF1 (ρ rW)) (ρ rW) (ρ rP + eogOffEven (ρ rW)))) ++
      (encodeQuantumGates (compile m (gcdWitnessCheckG (ρ rNb) (ρ rKb) (ρ rAb) (ρ rP + 1) (ρ rW) (ρ rP + eogOffGcd (ρ rW)))) ++
      (encodeQuantumGates (compile m (orAccumG (ρ rP) (ρ rP + 1) (ρ rOut)).reverse) ++
      (encodeQuantumGates (compile m (gcdWitnessCheckG (ρ rNb) (ρ rKb) (ρ rAb) (ρ rP + 1) (ρ rW) (ρ rP + eogOffGcd (ρ rW)))) ++
       encodeQuantumGates (compile m (evenFactorCheckG (ρ rNb) (ρ rKb) (ρ rP + eogOffF1 (ρ rW)) (ρ rW) (ρ rP + eogOffEven (ρ rW))))))) =
      encodeQuantumGates (compile m (evenOrGcdWitnessG (ρ rNb) (ρ rKb) (ρ rAb) (ρ rOut) (ρ rW) (ρ rP)).reverse) := by
    have hrev1 := gcdWitnessCheckG_reverse (ρ rNb) (ρ rKb) (ρ rAb) (ρ rP + eogOffF2 (ρ rW)) (ρ rW) (ρ rP + eogOffGcd (ρ rW))
    have hrev2 := evenFactorCheckG_reverse (ρ rNb) (ρ rKb) (ρ rP + eogOffF1 (ρ rW)) (ρ rW) (ρ rP + eogOffEven (ρ rW))
    have hf1 : ρ rP + eogOffF1 (ρ rW) = ρ rP := by unfold eogOffF1; omega
    have hf2 : ρ rP + eogOffF2 (ρ rW) = ρ rP + 1 := rfl
    unfold evenOrGcdWitnessG evenOrGcdFwd
    simp only [List.reverse_append, List.reverse_reverse, encodeQuantumGates_compile_append,
      List.append_assoc]
    rw [hrev1, hrev2, hf1, hf2]
  rw [hout] at hseq
  refine runs_mono ?_ hseq
  have hmain := eog_cost_le (ρ rW + 1) m
  have hle3 : ρ rP + eogOffGcd (ρ rW) ≤ m := by omega
  have hle4 : ρ rP + 1 ≤ m := by omega
  omega


/-! ## 5. End-to-end `PUniformQuantum` for `gcdWitnessCheckFamily` and `evenOrGcdWitnessFamily` -/

/-- Generic degree-6 polynomial step bound helper: if `k ≤ K * P` and `m ≤ M * P ^ 3` (`1 ≤ P`),
    then `k * (k * (k * (C1 * m + C2) + C3 * m + C4) + C5 * m + C6) + C7 * m + C8 + A * P ^ 3 ≤ B * P ^ 6`. -/
private theorem poly6_bound (k m C1 C2 C3 C4 C5 C6 C7 C8 A B K M P : Nat)
    (hk : k ≤ K * P) (hm : m ≤ M * P ^ 3) (hP : 1 ≤ P)
    (hcoef : K * (K * (K * (C1 * M + C2) + (C3 * M + C4)) + (C5 * M + C6)) + (C7 * M + C8) + A ≤ B) :
    k * (k * (k * (C1 * m + C2) + C3 * m + C4) + C5 * m + C6) + C7 * m + C8 + A * P ^ 3 ≤ B * P ^ 6 := by
  have hP2 : 1 ≤ P ^ 2 := Nat.one_le_pow 2 P hP
  have hP3 : 1 ≤ P ^ 3 := Nat.one_le_pow 3 P hP
  have hP4 : P ^ 3 ≤ P ^ 4 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ hP
  have hP5 : P ^ 4 ≤ P ^ 5 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ hP
  have hP6 : P ^ 5 ≤ P ^ 6 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ hP
  have hP36 : P ^ 3 ≤ P ^ 6 := Nat.le_trans hP4 (Nat.le_trans hP5 hP6)
  have hlin : ∀ c1 c2 : Nat, c1 * m + c2 ≤ (c1 * M + c2) * P ^ 3 := fun c1 c2 => by
    calc c1 * m + c2
      _ ≤ c1 * (M * P ^ 3) + c2 * P ^ 3 := Nat.add_le_add (Nat.mul_le_mul_left c1 hm) (Nat.le_mul_of_pos_right c2 hP3)
      _ = (c1 * M + c2) * P ^ 3 := by rw [Nat.add_mul, Nat.mul_assoc]
  have hL1 : k * (C1 * m + C2) + (C3 * m + C4) ≤ (K * (C1 * M + C2) + (C3 * M + C4)) * P ^ 4 := by
    have a1 : k * (C1 * m + C2) ≤ (K * (C1 * M + C2)) * P ^ 4 := by
      calc k * (C1 * m + C2)
        _ ≤ (K * P) * ((C1 * M + C2) * P ^ 3) := Nat.mul_le_mul hk (hlin C1 C2)
        _ = (K * (C1 * M + C2)) * (P ^ 3 * P) := by
          simp only [Nat.mul_assoc]; rw [Nat.mul_comm P ((C1 * M + C2) * P ^ 3), Nat.mul_assoc]
        _ = (K * (C1 * M + C2)) * P ^ 4 := by rw [← Nat.pow_succ]
    have a2 : C3 * m + C4 ≤ (C3 * M + C4) * P ^ 4 :=
      Nat.le_trans (hlin C3 C4) (Nat.mul_le_mul_left _ hP4)
    calc k * (C1 * m + C2) + (C3 * m + C4)
      _ ≤ (K * (C1 * M + C2)) * P ^ 4 + (C3 * M + C4) * P ^ 4 := Nat.add_le_add a1 a2
      _ = (K * (C1 * M + C2) + (C3 * M + C4)) * P ^ 4 := (Nat.add_mul _ _ _).symm
  have hL2 : k * (k * (C1 * m + C2) + C3 * m + C4) + (C5 * m + C6) ≤
      (K * (K * (C1 * M + C2) + (C3 * M + C4)) + (C5 * M + C6)) * P ^ 5 := by
    have a1 : k * (k * (C1 * m + C2) + C3 * m + C4) ≤ (K * (K * (C1 * M + C2) + (C3 * M + C4))) * P ^ 5 := by
      calc k * (k * (C1 * m + C2) + C3 * m + C4)
        _ = k * (k * (C1 * m + C2) + (C3 * m + C4)) := by rw [Nat.add_assoc]
        _ ≤ (K * P) * ((K * (C1 * M + C2) + (C3 * M + C4)) * P ^ 4) := Nat.mul_le_mul hk hL1
        _ = (K * (K * (C1 * M + C2) + (C3 * M + C4))) * (P ^ 4 * P) := by
          simp only [Nat.mul_assoc]; rw [Nat.mul_comm P ((K * (C1 * M + C2) + (C3 * M + C4)) * P ^ 4), Nat.mul_assoc]
        _ = (K * (K * (C1 * M + C2) + (C3 * M + C4))) * P ^ 5 := by rw [← Nat.pow_succ]
    have a2 : C5 * m + C6 ≤ (C5 * M + C6) * P ^ 5 :=
      Nat.le_trans (hlin C5 C6) (Nat.mul_le_mul_left _ (Nat.le_trans hP4 hP5))
    calc k * (k * (C1 * m + C2) + C3 * m + C4) + (C5 * m + C6)
      _ ≤ (K * (K * (C1 * M + C2) + (C3 * M + C4))) * P ^ 5 + (C5 * M + C6) * P ^ 5 := Nat.add_le_add a1 a2
      _ = (K * (K * (C1 * M + C2) + (C3 * M + C4)) + (C5 * M + C6)) * P ^ 5 := (Nat.add_mul _ _ _).symm
  have hL3 : k * (k * (k * (C1 * m + C2) + C3 * m + C4) + C5 * m + C6) ≤
      (K * (K * (K * (C1 * M + C2) + (C3 * M + C4)) + (C5 * M + C6))) * P ^ 6 := by
    calc k * (k * (k * (C1 * m + C2) + C3 * m + C4) + C5 * m + C6)
      _ = k * (k * (k * (C1 * m + C2) + C3 * m + C4) + (C5 * m + C6)) := by rw [Nat.add_assoc]
      _ ≤ (K * P) * ((K * (K * (C1 * M + C2) + (C3 * M + C4)) + (C5 * M + C6)) * P ^ 5) := Nat.mul_le_mul hk hL2
      _ = (K * (K * (K * (C1 * M + C2) + (C3 * M + C4)) + (C5 * M + C6))) * (P ^ 5 * P) := by
        simp only [Nat.mul_assoc]
        rw [Nat.mul_comm P ((K * (K * (C1 * M + C2) + (C3 * M + C4)) + (C5 * M + C6)) * P ^ 5), Nat.mul_assoc]
      _ = (K * (K * (K * (C1 * M + C2) + (C3 * M + C4)) + (C5 * M + C6))) * P ^ 6 := by rw [← Nat.pow_succ]
  have hL4 : C7 * m + C8 ≤ (C7 * M + C8) * P ^ 6 :=
    Nat.le_trans (hlin C7 C8) (Nat.mul_le_mul_left _ hP36)
  have hL5 : A * P ^ 3 ≤ A * P ^ 6 := Nat.mul_le_mul_left A hP36
  calc k * (k * (k * (C1 * m + C2) + C3 * m + C4) + C5 * m + C6) + C7 * m + C8 + A * P ^ 3
    _ = k * (k * (k * (C1 * m + C2) + C3 * m + C4) + C5 * m + C6) + (C7 * m + C8) + A * P ^ 3 := by omega
    _ ≤ (K * (K * (K * (C1 * M + C2) + (C3 * M + C4)) + (C5 * M + C6))) * P ^ 6 +
        (C7 * M + C8) * P ^ 6 + A * P ^ 6 := Nat.add_le_add (Nat.add_le_add hL3 hL4) hL5
    _ = (K * (K * (K * (C1 * M + C2) + (C3 * M + C4)) + (C5 * M + C6)) + (C7 * M + C8) + A) * P ^ 6 := by
      rw [← Nat.add_mul, ← Nat.add_mul]
    _ ≤ B * P ^ 6 := Nat.mul_le_mul_right _ hcoef

/-- Generic setup of registers `2, 3, 4` from `reg 0 = n` for `(c2*n+d2, c3*n+d3, c4*n+d4)`. -/
private def setupRegs234 (c2 d2 c3 d3 c4 d4 : Nat) : Stmt 37 :=
  .seq (addCopies 0 2 15 c2)
  (.seq (addIncs 2 d2)
  (.seq (addCopies 0 3 15 c3)
  (.seq (addIncs 3 d3)
  (.seq (addCopies 0 4 15 c4)
        (addIncs 4 d4)))))

private theorem setupRegs234_spec (c2 d2 c3 d3 c4 d4 n : Nat) :
    ∃ ρ1, ρ1 0 = n ∧ ρ1 1 = 0 ∧ ρ1 2 = c2 * n + d2 ∧ ρ1 3 = c3 * n + d3 ∧ ρ1 4 = c4 * n + d4 ∧
      ZeroFrom 5 ρ1 ∧
      Runs [] (setupRegs234 c2 d2 c3 d3 c4 d4) (regs0 37 n) 0 ρ1 0
        ((c2 + c3 + c4) * (16 * n + 10) + 2 * (d2 + d3 + d4) + 10) [] := by
  set ρ0 := regs0 37 n
  have h0_0 : ρ0 0 = n := rfl
  have h0_z : ∀ i : Fin 38, 1 ≤ i.val → ρ0 i = 0 := fun i hi => by
    rcases i with ⟨v, hv⟩; simp only [ρ0, regs0]; exact ite_eq_right_iff.mpr (fun h => by dsimp at hi; omega)
  have s1 := addCopies_spec (w := []) (0 : Fin 38) 2 15 (by decide) (by decide) (by decide) c2 ρ0 0 (h0_z 15 (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ0 2 (ρ0 2 + c2 * ρ0 0) := ⟨_, rfl⟩; rw [← hρ1] at s1
  have s2 := addIncs_spec (w := []) (2 : Fin 38) d2 ρ1 0
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 2 (ρ1 2 + d2) := ⟨_, rfl⟩; rw [← hρ2] at s2
  have s3 := addCopies_spec (w := []) (0 : Fin 38) 3 15 (by decide) (by decide) (by decide) c3 ρ2 0
    (by rw [hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide)]; exact h0_z 15 (by decide))
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 3 (ρ2 3 + c3 * ρ2 0) := ⟨_, rfl⟩; rw [← hρ3] at s3
  have s4 := addIncs_spec (w := []) (3 : Fin 38) d3 ρ3 0
  obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 3 (ρ3 3 + d3) := ⟨_, rfl⟩; rw [← hρ4] at s4
  have s5 := addCopies_spec (w := []) (0 : Fin 38) 4 15 (by decide) (by decide) (by decide) c4 ρ4 0
    (by rw [hρ4, setR38_ne (by decide), hρ3, setR38_ne (by decide), hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide)]; exact h0_z 15 (by decide))
  obtain ⟨ρ5, hρ5⟩ : ∃ x, x = setR ρ4 4 (ρ4 4 + c4 * ρ4 0) := ⟨_, rfl⟩; rw [← hρ5] at s5
  have s6 := addIncs_spec (w := []) (4 : Fin 38) d4 ρ5 0
  obtain ⟨ρ6, hρ6⟩ : ∃ x, x = setR ρ5 4 (ρ5 4 + d4) := ⟨_, rfl⟩; rw [← hρ6] at s6
  have h2_0 : ρ2 0 = n := by rw [hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide), h0_0]
  have h4_0 : ρ4 0 = n := by rw [hρ4, setR38_ne (by decide), hρ3, setR38_ne (by decide), h2_0]
  have h6_0 : ρ6 0 = n := by rw [hρ6, setR38_ne (by decide), hρ5, setR38_ne (by decide), h4_0]
  have h6_1 : ρ6 1 = 0 := by
    rw [hρ6, setR38_ne (by decide), hρ5, setR38_ne (by decide), hρ4, setR38_ne (by decide),
        hρ3, setR38_ne (by decide), hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide)]; exact h0_z 1 (by decide)
  have h6_2 : ρ6 2 = c2 * n + d2 := by
    rw [hρ6, setR38_ne (by decide), hρ5, setR38_ne (by decide), hρ4, setR38_ne (by decide),
        hρ3, setR38_ne (by decide), hρ2, setR_same, hρ1, setR_same, h0_z 2 (by decide), h0_0]; omega
  have h6_3 : ρ6 3 = c3 * n + d3 := by
    rw [hρ6, setR38_ne (by decide), hρ5, setR38_ne (by decide), hρ4, setR_same, hρ3, setR_same, h2_0,
        hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide), h0_z 3 (by decide)]; omega
  have h6_4 : ρ6 4 = c4 * n + d4 := by
    rw [hρ6, setR_same, hρ5, setR_same, h4_0, hρ4, setR38_ne (by decide), hρ3, setR38_ne (by decide),
        hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide), h0_z 4 (by decide)]; omega
  have h6_z5 : ZeroFrom 5 ρ6 := fun i hi => by
    rw [hρ6, setR38_ne (by omega), hρ5, setR38_ne (by omega), hρ4, setR38_ne (by omega),
        hρ3, setR38_ne (by omega), hρ2, setR38_ne (by omega), hρ1, setR38_ne (by omega)]
    exact h0_z i (by omega)
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 s6))))
  simp only [List.append_nil] at hseq
  refine ⟨ρ6, h6_0, h6_1, h6_2, h6_3, h6_4, h6_z5, runs_mono ?_ hseq⟩
  rw [h0_0, h2_0, h4_0]
  have hd : (c2 + c3 + c4) * (16 * n + 10) = c2 * (16 * n + 10) + c3 * (16 * n + 10) + c4 * (16 * n + 10) := by
    rw [Nat.add_mul, Nat.add_mul]
  rw [hd]; omega

/-- Generic setup of registers `5, 6, 7` from `reg 0 = n` preserving `0..4`. -/
private def setupRegs567 (c5 d5 c6 d6 c7 d7 : Nat) : Stmt 37 :=
  .seq (addCopies 0 5 15 c5)
  (.seq (addIncs 5 d5)
  (.seq (addCopies 0 6 15 c6)
  (.seq (addIncs 6 d6)
  (.seq (addCopies 0 7 15 c7)
        (addIncs 7 d7)))))

private theorem setupRegs567_spec (c5 d5 c6 d6 c7 d7 n : Nat) (ρ0 : Regs 37)
    (h0 : ρ0 0 = n) (hz5 : ZeroFrom 5 ρ0) :
    ∃ ρ6, (∀ i : Fin 38, i.val < 5 → ρ6 i = ρ0 i) ∧
      ρ6 5 = c5 * n + d5 ∧ ρ6 6 = c6 * n + d6 ∧ ρ6 7 = c7 * n + d7 ∧ ZeroFrom 8 ρ6 ∧
      Runs [] (setupRegs567 c5 d5 c6 d6 c7 d7) ρ0 0 ρ6 0
        ((c5 + c6 + c7) * (16 * n + 10) + 2 * (d5 + d6 + d7) + 10) [] := by
  have s1 := addCopies_spec (w := []) (0 : Fin 38) 5 15 (by decide) (by decide) (by decide) c5 ρ0 0 (hz5 15 (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ0 5 (ρ0 5 + c5 * ρ0 0) := ⟨_, rfl⟩; rw [← hρ1] at s1
  have s2 := addIncs_spec (w := []) (5 : Fin 38) d5 ρ1 0
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 5 (ρ1 5 + d5) := ⟨_, rfl⟩; rw [← hρ2] at s2
  have s3 := addCopies_spec (w := []) (0 : Fin 38) 6 15 (by decide) (by decide) (by decide) c6 ρ2 0
    (by rw [hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide)]; exact hz5 15 (by decide))
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 6 (ρ2 6 + c6 * ρ2 0) := ⟨_, rfl⟩; rw [← hρ3] at s3
  have s4 := addIncs_spec (w := []) (6 : Fin 38) d6 ρ3 0
  obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 6 (ρ3 6 + d6) := ⟨_, rfl⟩; rw [← hρ4] at s4
  have s5 := addCopies_spec (w := []) (0 : Fin 38) 7 15 (by decide) (by decide) (by decide) c7 ρ4 0
    (by rw [hρ4, setR38_ne (by decide), hρ3, setR38_ne (by decide), hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide)]; exact hz5 15 (by decide))
  obtain ⟨ρ5, hρ5⟩ : ∃ x, x = setR ρ4 7 (ρ4 7 + c7 * ρ4 0) := ⟨_, rfl⟩; rw [← hρ5] at s5
  have s6 := addIncs_spec (w := []) (7 : Fin 38) d7 ρ5 0
  obtain ⟨ρ6, hρ6⟩ : ∃ x, x = setR ρ5 7 (ρ5 7 + d7) := ⟨_, rfl⟩; rw [← hρ6] at s6
  have h2_0 : ρ2 0 = n := by rw [hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide), h0]
  have h4_0 : ρ4 0 = n := by rw [hρ4, setR38_ne (by decide), hρ3, setR38_ne (by decide), h2_0]
  have h6_lo : ∀ i : Fin 38, i.val < 5 → ρ6 i = ρ0 i := fun i hi => by
    rw [hρ6, setR38_ne (by omega), hρ5, setR38_ne (by omega), hρ4, setR38_ne (by omega),
        hρ3, setR38_ne (by omega), hρ2, setR38_ne (by omega), hρ1, setR38_ne (by omega)]
  have h6_5 : ρ6 5 = c5 * n + d5 := by
    rw [hρ6, setR38_ne (by decide), hρ5, setR38_ne (by decide), hρ4, setR38_ne (by decide),
        hρ3, setR38_ne (by decide), hρ2, setR_same, hρ1, setR_same, hz5 5 (by decide), h0]; omega
  have h6_6 : ρ6 6 = c6 * n + d6 := by
    rw [hρ6, setR38_ne (by decide), hρ5, setR38_ne (by decide), hρ4, setR_same, hρ3, setR_same, h2_0,
        hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide), hz5 6 (by decide)]; omega
  have h6_7 : ρ6 7 = c7 * n + d7 := by
    rw [hρ6, setR_same, hρ5, setR_same, h4_0, hρ4, setR38_ne (by decide), hρ3, setR38_ne (by decide),
        hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide), hz5 7 (by decide)]; omega
  have h6_z8 : ZeroFrom 8 ρ6 := fun i hi => by
    rw [hρ6, setR38_ne (by omega), hρ5, setR38_ne (by omega), hρ4, setR38_ne (by omega),
        hρ3, setR38_ne (by omega), hρ2, setR38_ne (by omega), hρ1, setR38_ne (by omega)]
    exact hz5 i (by omega)
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 s6))))
  simp only [List.append_nil] at hseq
  refine ⟨ρ6, h6_lo, h6_5, h6_6, h6_7, h6_z8, runs_mono ?_ hseq⟩
  rw [h0, h2_0, h4_0]
  have hd : (c5 + c6 + c7) * (16 * n + 10) = c5 * (16 * n + 10) + c6 * (16 * n + 10) + c7 * (16 * n + 10) := by
    rw [Nat.add_mul, Nat.add_mul]
  rw [hd]; omega

/-- Generic header emitter on `Stmt 37`: computes `c0*n + d0 + c6*(W+1) + gcdSize W + divCheckSize W`
    into reg `8`, emits `encodeHeader (ρ 8) (ρ 4)`, and zeroes reg `8`, preserving all registers. -/
private def emitGcdWitnessHdr (c0 d0 c6 : Nat) : Stmt 37 :=
  .seq (addCopies 0 8 15 c0)
  (.seq (addIncs 8 d0)
  (.seq (addCopies 6 8 15 c6)
  (.seq (addGcdSize 6 8)
  (.seq (addDivCheckSize 6 8)
  (.seq (emitQHeader 8 4 12 13 14 15)
        (zeroReg 8))))))

private theorem emitGcdWitnessHdr_spec {m : Nat} (c0 d0 c6 W n : Nat) (ρ : Regs 37)
    (h0 : ρ 0 = n) (h6 : ρ 6 = W + 1) (hz8 : ZeroFrom 8 ρ)
    (hNm : n ≤ m) (hWm : W + 1 ≤ m) (hEuM : euSize W ≤ m) (hOutM : ρ 4 ≤ m)
    (hAncM : c0 * n + d0 + c6 * (W + 1) + gcdSize W + divCheckSize W ≤ m) :
    Runs [] (emitGcdWitnessHdr c0 d0 c6) ρ 0 ρ 0
      ((W + 1) * (440 * m + 320) + (16 * (c0 + c6)) * m + 730 * m + 10 * (c0 + c6) + 2 * d0 + 460)
      (encodeHeader (c0 * n + d0 + c6 * (W + 1) + gcdSize W + divCheckSize W) (ρ 4)) := by
  have s1 := addCopies_spec (w := []) (0 : Fin 38) 8 15 (by decide) (by decide) (by decide) c0 ρ 0 (hz8 15 (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 8 (ρ 8 + c0 * ρ 0) := ⟨_, rfl⟩; rw [← hρ1] at s1
  have s2 := addIncs_spec (w := []) (8 : Fin 38) d0 ρ1 0
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 8 (ρ1 8 + d0) := ⟨_, rfl⟩; rw [← hρ2] at s2
  have s3 := addCopies_spec (w := []) (6 : Fin 38) 8 15 (by decide) (by decide) (by decide) c6 ρ2 0
    (by rw [hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide)]; exact hz8 15 (by decide))
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 8 (ρ2 8 + c6 * ρ2 6) := ⟨_, rfl⟩; rw [← hρ3] at s3
  have h2_6 : ρ2 6 = W + 1 := by rw [hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide), h6]
  have h3_6 : ρ3 6 = W + 1 := by rw [hρ3, setR38_ne (by decide), h2_6]
  have h3_z12 : ZeroFrom 12 ρ3 := fun i hi => by
    rw [hρ3, setR38_ne (by omega), hρ2, setR38_ne (by omega), hρ1, setR38_ne (by omega)]; exact hz8 i (by omega)
  have h3_8 : ρ3 8 = c0 * n + d0 + c6 * (W + 1) := by
    rw [hρ3, setR_same, h2_6, hρ2, setR_same, hρ1, setR_same, hz8 8 (by decide), h0]; omega
  have s4 := addGcdSize_spec (m := m) (w := []) 6 8 (by decide) (by decide) (by decide) W ρ3 0 h3_z12 h3_6 hEuM
  obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 8 (ρ3 8 + gcdSize W) := ⟨_, rfl⟩; rw [← hρ4] at s4
  have h4_6 : ρ4 6 = W + 1 := by rw [hρ4, setR38_ne (by decide), h3_6]
  have h4_z12 : ZeroFrom 12 ρ4 := fun i hi => by rw [hρ4, setR38_ne (by omega)]; exact h3_z12 i hi
  have s5 := addDivCheckSize_spec (m := m) (w := []) 6 8 (by decide) (by decide) (by decide) W ρ4 0 h4_z12 h4_6 hWm
  obtain ⟨ρ5, hρ5⟩ : ∃ x, x = setR ρ4 8 (ρ4 8 + divCheckSize W) := ⟨_, rfl⟩; rw [← hρ5] at s5
  have h5_8 : ρ5 8 = c0 * n + d0 + c6 * (W + 1) + gcdSize W + divCheckSize W := by
    rw [hρ5, setR_same, hρ4, setR_same, h3_8]
  have h5_4 : ρ5 4 = ρ 4 := by
    rw [hρ5, setR38_ne (by decide), hρ4, setR38_ne (by decide), hρ3, setR38_ne (by decide),
        hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide)]
  have h5_z12 : ZeroFrom 12 ρ5 := fun i hi => by rw [hρ5, setR38_ne (by omega)]; exact h4_z12 i hi
  have s6 := emitQHeader_spec (w := []) (8 : Fin 38) 4 12 13 14 15
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ5 0 (h5_z12 12 (by decide)) (h5_z12 13 (by decide)) (h5_z12 14 (by decide)) (h5_z12 15 (by decide))
  rw [h5_8, h5_4] at s6
  have s7 := zeroReg_spec (w := []) (8 : Fin 38) (c0 * n + d0 + c6 * (W + 1) + gcdSize W + divCheckSize W) ρ5 0 h5_8
  have hfin : setR ρ5 8 0 = ρ := by
    funext i; by_cases hi : i = 8
    · subst hi; rw [setR_same, hz8 8 (by decide)]
    · rw [setR_other _ _ hi, hρ5, setR_other _ _ hi, hρ4, setR_other _ _ hi,
          hρ3, setR_other _ _ hi, hρ2, setR_other _ _ hi, hρ1, setR_other _ _ hi]
  rw [hfin] at s7
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6 s7)))))
  simp only [List.nil_append, List.append_nil] at hseq
  refine runs_mono ?_ hseq
  rw [h0, h2_6]
  clear s1 s2 s3 s4 s5 s6 s7 hseq hfin hρ1 hρ2 hρ3 hρ4 hρ5
  have hc0 : c0 * (16 * n + 10) ≤ c0 * (16 * m + 10) := Nat.mul_le_mul_left c0 (by omega)
  have hc6 : c6 * (16 * (W + 1) + 10) ≤ c6 * (16 * m + 10) := Nat.mul_le_mul_left c6 (by omega)
  have hcc : c0 * (16 * m + 10) + c6 * (16 * m + 10) = (16 * (c0 + c6)) * m + 10 * (c0 + c6) := by
    rw [← Nat.add_mul, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (c0 + c6) 16, Nat.mul_comm (c0 + c6) 10]
  have hww : (W + 1) * (350 * m + 250) + (W + 1) * (90 * m + 70) = (W + 1) * (440 * m + 320) := by
    rw [← Nat.mul_add]; apply congrArg ((W + 1) * ·); omega
  have hstep : ∀ A B C D E : Nat, A ≤ C → B ≤ D → C + D = (16 * (c0 + c6)) * m + 10 * (c0 + c6) →
      A + 1 + (2 * d0 + 1 + (B + 1 + (E + 290 * m + 220 + (240 * m + 200 +
      (96 * (c0 * n + d0 + c6 * (W + 1) + gcdSize W + divCheckSize W) + 96 * ρ 4 + 18 +
      (6 * (c0 * n + d0 + c6 * (W + 1) + gcdSize W + divCheckSize W) + 2)))))) ≤
      E + (16 * (c0 + c6)) * m + 730 * m + 10 * (c0 + c6) + 2 * d0 + 460 := by
    intros; omega
  have hre : (W + 1) * (350 * m + 250) + 290 * m + 220 + ((W + 1) * (90 * m + 70) + 240 * m + 200 +
      (96 * (c0 * n + d0 + c6 * (W + 1) + gcdSize W + divCheckSize W) + 96 * ρ 4 + 18 +
      (6 * (c0 * n + d0 + c6 * (W + 1) + gcdSize W + divCheckSize W) + 2))) =
      ((W + 1) * (350 * m + 250) + (W + 1) * (90 * m + 70)) + 290 * m + 220 + (240 * m + 200 +
      (96 * (c0 * n + d0 + c6 * (W + 1) + gcdSize W + divCheckSize W) + 96 * ρ 4 + 18 +
      (6 * (c0 * n + d0 + c6 * (W + 1) + gcdSize W + divCheckSize W) + 2))) := by omega
  rw [hre, hww]
  exact hstep _ _ _ _ ((W + 1) * (440 * m + 320)) hc0 hc6 hcc

/-! ### 5A. `gcdWitnessCheckFamily_pUniform` -/

/-- Ancilla count for `gcdWitnessCheckFamily n`. -/
def gwAnc (n : Nat) : Nat := 2 * n + 7 + gcdWitnessSize (n + 1)

/-- Output wire for `gcdWitnessCheckFamily n`. -/
def gwOut (n : Nat) : Nat := 3 * n + 6

/-- Total wires for `gcdWitnessCheckFamily n`. -/
def gwTotal (n : Nat) : Nat := n + gwAnc n

/-- Full clean-ancilla Bennett GCD divisor-witness circuit family:
    `n ↦ gcdWitnessCheckG 0 (n + 2) (2 * n + 4) (3 * n + 6) (n + 1) (3 * n + 7)`. -/
def gcdWitnessCheckFamily : QuantumFamily := fun n =>
  { ancillas := gwAnc n
    gates := compile (n + gwAnc n) (gcdWitnessCheckG 0 (n + 2) (2 * n + 4) (3 * n + 6) (n + 1) (3 * n + 7))
    output := ⟨gwOut n, by unfold gwAnc gwOut; omega⟩ }

/-- Complete `RM.Stmt 37` emitter for `gcdWitnessCheckFamily`. -/
def emitGcdWitnessCheckFamily : Stmt 37 :=
  .seq (setupRegs234 1 2 2 4 3 6)
  (.seq (setupRegs567 1 1 1 2 3 7)
  (.seq (emitGcdWitnessHdr 2 7 1)
        (emitGcdWitnessAt 1 2 3 4 5 6 7)))

/-- **PROVED (zero `sorry`).** The clean-ancilla Bennett GCD divisor-witness verifier family
    `gcdWitnessCheckFamily` (`Stage4.GcdAG.gcdWitnessCheckG`) is polynomial-time uniform
    (`PUniformQuantum gcdWitnessCheckFamily`) in `O(n ^ 6)` register-machine steps
    (`≤ 2000000000 * (n + 1) ^ 6`). -/
theorem gcdWitnessCheckFamily_pUniform : PUniformQuantum gcdWitnessCheckFamily := by
  unfold PUniformQuantum
  refine polyTime_of_rm emitGcdWitnessCheckFamily
    (fun n => encodeQuantumCircuit (gcdWitnessCheckFamily n))
    (fun n => 2000000000 * (n + 1) ^ 6)
    (⟨2000000000, 6, fun _ => Nat.le_refl _⟩)
    (fun n => by
      have hm_le : gwTotal n ≤ 930 * (n + 1) ^ 3 := by
        have hg := gcdWitnessSize_le (n + 1)
        have h2 : n + 2 ≤ 2 * (n + 1) := by omega
        have h2c : (n + 1 + 1) ^ 3 ≤ 8 * (n + 1) ^ 3 := by
          calc (n + 1 + 1) ^ 3 ≤ (2 * (n + 1)) ^ 3 := Nat.pow_le_pow_left h2 3
            _ = 2 ^ 3 * (n + 1) ^ 3 := Nat.mul_pow 2 (n + 1) 3
            _ = 8 * (n + 1) ^ 3 := rfl
        have h13 : n + 1 ≤ (n + 1) ^ 3 := by
          have hsq : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow 2 (n + 1) (Nat.succ_pos n)
          calc n + 1 = (n + 1) * 1 := (Nat.mul_one _).symm
            _ ≤ (n + 1) * (n + 1) ^ 2 := Nat.mul_le_mul_left _ hsq
            _ = (n + 1) ^ 3 := by rw [Nat.mul_comm]; rfl
        have h03 : 1 ≤ (n + 1) ^ 3 := Nat.le_trans (Nat.succ_pos n) h13
        unfold gwTotal gwAnc; omega
      have hEuM : euSize (n + 1) ≤ gwTotal n := by
        have hgs : gcdSize (n + 1) = 4 * (n + 2) + 1 + 2 * (n + 2) * euSize (n + 1) := rfl
        have hgws : gcdWitnessSize (n + 1) = (n + 2) + gcdSize (n + 1) + divCheckSize (n + 1) := rfl
        have hle : euSize (n + 1) ≤ 2 * (n + 2) * euSize (n + 1) := Nat.le_mul_of_pos_left _ (by omega)
        unfold gwTotal gwAnc; omega
      have hAncEq : 2 * n + 7 + 1 * (n + 1 + 1) + gcdSize (n + 1) + divCheckSize (n + 1) = gwAnc n := by
        unfold gwAnc gcdWitnessSize gwOffDiv; omega
      obtain ⟨ρ1, h1_0, h1_1, h1_2, h1_3, h1_4, h1_z5, s1⟩ := setupRegs234_spec 1 2 2 4 3 6 n
      obtain ⟨ρ2, h2_lo, h2_5, h2_6, h2_7, h2_z8, s2⟩ := setupRegs567_spec 1 1 1 2 3 7 n ρ1 h1_0 h1_z5
      have h2_0 : ρ2 0 = n := by rw [h2_lo 0 (by decide), h1_0]
      have h2_1 : ρ2 1 = 0 := by rw [h2_lo 1 (by decide), h1_1]
      have h2_2 : ρ2 2 = n + 2 := by rw [h2_lo 2 (by decide), h1_2]; omega
      have h2_3 : ρ2 3 = 2 * n + 4 := by rw [h2_lo 3 (by decide), h1_3]
      have h2_4 : ρ2 4 = 3 * n + 6 := by rw [h2_lo 4 (by decide), h1_4]
      have h2_5' : ρ2 5 = n + 1 := by omega
      have h2_6' : ρ2 6 = (n + 1) + 1 := by omega
      have h2_7' : ρ2 7 = 3 * n + 7 := by omega
      have s3 := emitGcdWitnessHdr_spec (m := gwTotal n) 2 7 1 (n + 1) n ρ2 h2_0 h2_6' h2_z8
        (by unfold gwTotal gwAnc; omega) (by unfold gwTotal gwAnc gcdWitnessSize gwOffDiv; omega)
        hEuM (by rw [h2_4]; unfold gwTotal gwAnc; omega) (by rw [hAncEq]; unfold gwTotal; omega)
      rw [hAncEq, h2_4] at s3
      have s4 := emitGcdWitnessAt_spec (m := gwTotal n) (w := []) 1 2 3 4 5 6 7
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        ρ2 0 (fun i hi => h2_z8 i (by omega))
        (by rw [h2_6', h2_5']) (by rw [h2_5']; omega)
        (by rw [h2_1, h2_5']; unfold gwTotal gwAnc; omega)
        (by rw [h2_2, h2_5']; unfold gwTotal gwAnc; omega)
        (by rw [h2_3, h2_5']; unfold gwTotal gwAnc; omega)
        (by rw [h2_7', h2_5']; unfold gwTotal gwAnc; omega)
        (by rw [h2_4]; unfold gwTotal gwAnc; omega)
        (by rw [h2_1, h2_5', h2_7']; unfold Out; omega)
        (by rw [h2_2, h2_5', h2_7']; unfold Out; omega)
        (by rw [h2_3, h2_5', h2_7']; unfold Out; omega)
        (by rw [h2_4, h2_7']; omega)
      rw [h2_1, h2_2, h2_3, h2_4, h2_5', h2_7'] at s4
      have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 s4))
      simp only [List.nil_append] at hseq
      have hout :
          encodeHeader (gwAnc n) (3 * n + 6) ++
          encodeQuantumGates (compile (gwTotal n)
            (gcdWitnessCheckG 0 (n + 2) (2 * n + 4) (3 * n + 6) (n + 1) (3 * n + 7))) =
          encodeQuantumCircuit (gcdWitnessCheckFamily n) := by
        unfold encodeQuantumCircuit gcdWitnessCheckFamily gwTotal gwOut; rfl
      rw [hout] at hseq
      refine ⟨ρ2, 0, ?_⟩
      refine runs_mono ?_ hseq
      clear s1 s2 s3 s4 hseq hout h2_lo h1_z5 h2_z8
      have hP1 : 1 ≤ n + 1 := Nat.succ_pos n
      have hP3 : 1 ≤ (n + 1) ^ 3 := Nat.one_le_pow 3 (n + 1) hP1
      have hlin3 : n + 1 ≤ (n + 1) ^ 3 := by
        have hsq : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow 2 (n + 1) hP1
        calc n + 1 = (n + 1) * 1 := (Nat.mul_one _).symm
          _ ≤ (n + 1) * (n + 1) ^ 2 := Nat.mul_le_mul_left _ hsq
          _ = (n + 1) ^ 3 := by rw [Nat.mul_comm]; rfl
      have hfin : ∀ A B C : Nat, A + B = C →
          (1 + 2 + 3) * (16 * n + 10) + 2 * (2 + 4 + 6) + 10 +
          ((1 + 1 + 3) * (16 * n + 10) + 2 * (1 + 2 + 7) + 10 +
           (A + (16 * (2 + 1)) * gwTotal n + 730 * gwTotal n + 10 * (2 + 1) + 2 * 7 + 460 +
            (B + 31000 * gwTotal n + 17000))) ≤
          C + 31800 * gwTotal n + 17600 + 1000 * (n + 1) ^ 3 := by intros; omega
      have hadd_k : (n + 2) * (440 * gwTotal n + 320) +
          (n + 2) * ((n + 2) * ((n + 2) * (97536 * gwTotal n + 16824) + 134560 * gwTotal n + 66190) +
            138000 * gwTotal n + 82100) =
          (n + 2) * ((n + 2) * ((n + 2) * (97536 * gwTotal n + 16824) + 134560 * gwTotal n + 66190) +
            138440 * gwTotal n + 82420) := by
        rw [← Nat.mul_add]; apply congrArg ((n + 2) * ·); omega
      have hpb := poly6_bound (n + 2) (gwTotal n) 97536 16824 134560 66190 138440 82420 31800 17600 1000
        2000000000 2 930 (n + 1) (by omega) hm_le hP1 (by decide)
      exact Nat.le_trans (hfin _ _ _ hadd_k) hpb)

/-! ### 5B. `evenOrGcdWitnessFamily_pUniform` -/

/-- Ancilla count for `evenOrGcdWitnessFamily n`. -/
def eogAnc (n : Nat) : Nat := 2 * n + 10 + evenOrGcdSize (n + 2)

/-- Output wire for `evenOrGcdWitnessFamily n`. -/
def eogOut (n : Nat) : Nat := 3 * n + 9

/-- Total wires for `evenOrGcdWitnessFamily n`. -/
def eogTotal (n : Nat) : Nat := n + eogAnc n

/-- Full clean-ancilla Bennett combined even-or-GCD factoring witness circuit family:
    `n ↦ evenOrGcdWitnessG 0 (n + 3) (2 * n + 6) (3 * n + 9) (n + 2) (3 * n + 10)`. -/
def evenOrGcdWitnessFamily : QuantumFamily := fun n =>
  { ancillas := eogAnc n
    gates := compile (n + eogAnc n) (evenOrGcdWitnessG 0 (n + 3) (2 * n + 6) (3 * n + 9) (n + 2) (3 * n + 10))
    output := ⟨eogOut n, by unfold eogAnc eogOut; omega⟩ }

/-- Complete `RM.Stmt 37` emitter for `evenOrGcdWitnessFamily`. -/
def emitEvenOrGcdWitnessFamily : Stmt 37 :=
  .seq (setupRegs234 1 3 2 6 3 9)
  (.seq (setupRegs567 1 2 1 3 3 10)
  (.seq (emitGcdWitnessHdr 2 20 9)
        (emitEvenOrGcdWitnessAt 1 2 3 4 5 6 7)))

/-- **PROVED (zero `sorry`).** The clean-ancilla Bennett combined even-or-GCD factoring witness
    family `evenOrGcdWitnessFamily` (`Stage4.CFAG.evenOrGcdWitnessG`) is polynomial-time uniform
    (`PUniformQuantum evenOrGcdWitnessFamily`) in `O(n ^ 6)` register-machine steps
    (`≤ 40000000000 * (n + 1) ^ 6`). -/
theorem evenOrGcdWitnessFamily_pUniform : PUniformQuantum evenOrGcdWitnessFamily := by
  unfold PUniformQuantum
  refine polyTime_of_rm emitEvenOrGcdWitnessFamily
    (fun n => encodeQuantumCircuit (evenOrGcdWitnessFamily n))
    (fun n => 40000000000 * (n + 1) ^ 6)
    (⟨40000000000, 6, fun _ => Nat.le_refl _⟩)
    (fun n => by
      have hm_le : eogTotal n ≤ 4100 * (n + 1) ^ 3 := by
        have hg := evenOrGcdSize_le (n + 2)
        have h3 : n + 3 ≤ 3 * (n + 1) := by omega
        have h3c : (n + 2 + 1) ^ 3 ≤ 27 * (n + 1) ^ 3 := by
          calc (n + 2 + 1) ^ 3 ≤ (3 * (n + 1)) ^ 3 := Nat.pow_le_pow_left h3 3
            _ = 3 ^ 3 * (n + 1) ^ 3 := Nat.mul_pow 3 (n + 1) 3
            _ = 27 * (n + 1) ^ 3 := rfl
        have h13 : n + 1 ≤ (n + 1) ^ 3 := by
          have hsq : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow 2 (n + 1) (Nat.succ_pos n)
          calc n + 1 = (n + 1) * 1 := (Nat.mul_one _).symm
            _ ≤ (n + 1) * (n + 1) ^ 2 := Nat.mul_le_mul_left _ hsq
            _ = (n + 1) ^ 3 := by rw [Nat.mul_comm]; rfl
        have h03 : 1 ≤ (n + 1) ^ 3 := Nat.le_trans (Nat.succ_pos n) h13
        unfold eogTotal eogAnc; omega
      have hEuM : euSize (n + 2) ≤ eogTotal n := by
        have hgs : gcdSize (n + 2) = 4 * (n + 3) + 1 + 2 * (n + 3) * euSize (n + 2) := rfl
        have hgws : gcdWitnessSize (n + 2) = (n + 3) + gcdSize (n + 2) + divCheckSize (n + 2) := rfl
        have heog : evenOrGcdSize (n + 2) = eogOffGcd (n + 2) + gcdWitnessSize (n + 2) := rfl
        have hle : euSize (n + 2) ≤ 2 * (n + 3) * euSize (n + 2) := Nat.le_mul_of_pos_left _ (by omega)
        unfold eogTotal eogAnc; omega
      have hAncEq : 2 * n + 20 + 9 * (n + 2 + 1) + gcdSize (n + 2) + divCheckSize (n + 2) = eogAnc n := by
        have hoff := eogOffGcd_closed (n + 2)
        unfold eogAnc evenOrGcdSize gcdWitnessSize gwOffDiv; omega
      obtain ⟨ρ1, h1_0, h1_1, h1_2, h1_3, h1_4, h1_z5, s1⟩ := setupRegs234_spec 1 3 2 6 3 9 n
      obtain ⟨ρ2, h2_lo, h2_5, h2_6, h2_7, h2_z8, s2⟩ := setupRegs567_spec 1 2 1 3 3 10 n ρ1 h1_0 h1_z5
      have h2_0 : ρ2 0 = n := by rw [h2_lo 0 (by decide), h1_0]
      have h2_1 : ρ2 1 = 0 := by rw [h2_lo 1 (by decide), h1_1]
      have h2_2 : ρ2 2 = n + 3 := by rw [h2_lo 2 (by decide), h1_2]; omega
      have h2_3 : ρ2 3 = 2 * n + 6 := by rw [h2_lo 3 (by decide), h1_3]
      have h2_4 : ρ2 4 = 3 * n + 9 := by rw [h2_lo 4 (by decide), h1_4]
      have h2_5' : ρ2 5 = n + 2 := by omega
      have h2_6' : ρ2 6 = (n + 2) + 1 := by omega
      have h2_7' : ρ2 7 = 3 * n + 10 := by omega
      have s3 := emitGcdWitnessHdr_spec (m := eogTotal n) 2 20 9 (n + 2) n ρ2 h2_0 h2_6' h2_z8
        (by unfold eogTotal eogAnc; omega) (by unfold eogTotal eogAnc evenOrGcdSize gcdWitnessSize gwOffDiv; omega)
        hEuM (by rw [h2_4]; unfold eogTotal eogAnc; omega) (by rw [hAncEq]; unfold eogTotal; omega)
      rw [hAncEq, h2_4] at s3
      have s4 := emitEvenOrGcdWitnessAt_spec (m := eogTotal n) (w := []) 1 2 3 4 5 6 7
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        ρ2 0 h2_z8
        (by rw [h2_6', h2_5']) (by rw [h2_5']; omega)
        (by rw [h2_1, h2_5']; unfold eogTotal eogAnc; omega)
        (by rw [h2_2, h2_5']; unfold eogTotal eogAnc; omega)
        (by rw [h2_3, h2_5']; unfold eogTotal eogAnc; omega)
        (by rw [h2_7', h2_5']; unfold eogTotal eogAnc; omega)
        (by rw [h2_4]; unfold eogTotal eogAnc; omega)
        (by rw [h2_1, h2_5', h2_7']; unfold Out; omega)
        (by rw [h2_2, h2_5', h2_7']; unfold Out; omega)
        (by rw [h2_3, h2_5', h2_7']; unfold Out; omega)
        (by rw [h2_4, h2_7']; omega)
      rw [h2_1, h2_2, h2_3, h2_4, h2_5', h2_7'] at s4
      have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 s4))
      simp only [List.nil_append] at hseq
      have hout :
          encodeHeader (eogAnc n) (3 * n + 9) ++
          encodeQuantumGates (compile (eogTotal n)
            (evenOrGcdWitnessG 0 (n + 3) (2 * n + 6) (3 * n + 9) (n + 2) (3 * n + 10))) =
          encodeQuantumCircuit (evenOrGcdWitnessFamily n) := by
        unfold encodeQuantumCircuit evenOrGcdWitnessFamily eogTotal eogOut; rfl
      rw [hout] at hseq
      refine ⟨ρ2, 0, ?_⟩
      refine runs_mono ?_ hseq
      clear s1 s2 s3 s4 hseq hout h2_lo h1_z5 h2_z8
      have hP1 : 1 ≤ n + 1 := Nat.succ_pos n
      have hP3 : 1 ≤ (n + 1) ^ 3 := Nat.one_le_pow 3 (n + 1) hP1
      have hlin3 : n + 1 ≤ (n + 1) ^ 3 := by
        have hsq : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow 2 (n + 1) hP1
        calc n + 1 = (n + 1) * 1 := (Nat.mul_one _).symm
          _ ≤ (n + 1) * (n + 1) ^ 2 := Nat.mul_le_mul_left _ hsq
          _ = (n + 1) ^ 3 := by rw [Nat.mul_comm]; rfl
      have hfin : ∀ A B C : Nat, A + B = C →
          (1 + 2 + 3) * (16 * n + 10) + 2 * (3 + 6 + 9) + 10 +
          ((1 + 1 + 3) * (16 * n + 10) + 2 * (2 + 3 + 10) + 10 +
           (A + (16 * (2 + 9)) * eogTotal n + 730 * eogTotal n + 10 * (2 + 9) + 2 * 20 + 460 +
            (B + 90000 * eogTotal n + 49000))) ≤
          C + 91000 * eogTotal n + 50000 + 1000 * (n + 1) ^ 3 := by intros; omega
      have hadd_k : (n + 3) * (440 * eogTotal n + 320) +
          (n + 3) * ((n + 3) * ((n + 3) * (195072 * eogTotal n + 33648) + 269120 * eogTotal n + 132380) +
            292896 * eogTotal n + 167200) =
          (n + 3) * ((n + 3) * ((n + 3) * (195072 * eogTotal n + 33648) + 269120 * eogTotal n + 132380) +
            293336 * eogTotal n + 167520) := by
        rw [← Nat.mul_add]; apply congrArg ((n + 3) * ·); omega
      have hpb := poly6_bound (n + 3) (eogTotal n) 195072 33648 269120 132380 293336 167520 91000 50000 1000
        40000000000 3 4100 (n + 1) (by omega) hm_le hP1 (by decide)
      exact Nat.le_trans (hfin _ _ _ hadd_k) hpb)

end PvsBQP.Stage4.RMEmitGcdWitnessFull
