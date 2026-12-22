import Stage4RMEmitModPow

/-!
# Stage 4: Tiered RM Emitters for `mpLoopG` and `modPowCleanG` (`Stmt 37`)

State-preserving register-machine emitters (zero `sorry`, standard axioms only, default
heartbeats/recDepth) for `Stage4OrderAG.mpLoopG` and `Stage4OrderAG.modPowCleanG`:
1. `emitMpLoopFwd` and `emitMpLoopRevTail` (`Stmt 37`, loop regs `11..17`, `ZeroFrom 18`).
2. `emitModPowCleanAt` and `emitModPowCleanRevAt` (`Stmt 37`, Tier 0 = `0..10`, `ZeroFrom 11`).
-/

namespace PvsBQP.Stage4.RMEmitModPowFull

open PvsBQP
open PvsBQP.RM
open PvsBQP.Stage4
open PvsBQP.Stage4.Arith
open PvsBQP.Stage4.PolySize
open PvsBQP.Stage4.DivVerify
open PvsBQP.Stage4.GcdAG
open PvsBQP.Stage4.CFAG
open PvsBQP.Stage4.OrderAG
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
open PvsBQP.Stage4.RMEmitGcdWitnessFull
open PvsBQP.Stage4.RMEmitCF
open PvsBQP.Stage4.RMEmitModPow

private theorem runs_seq {k : Nat} {w : List OutSym} {a b : Stmt k}
    {ρ0 ρ1 ρ2 : Regs k} {p0 p1 p2 c1 c2 : Nat} {o1 o2 : List OutSym}
    (h1 : Runs w a ρ0 p0 ρ1 p1 c1 o1) (h2 : Runs w b ρ1 p1 ρ2 p2 c2 o2) :
    Runs w (.seq a b) ρ0 p0 ρ2 p2 (c1 + c2) (o1 ++ o2) := by
  rcases h1 with ⟨n1, hn1, e1⟩
  rcases h2 with ⟨n2, hn2, e2⟩
  exact ⟨n1 + n2, Nat.add_le_add hn1 hn2, Exec.seq e1 e2⟩

private theorem runs_mono {k : Nat} {w : List OutSym} {s : Stmt k}
    {ρ ρ' : Regs k} {p p' c1 c2 : Nat} {o : List OutSym}
    (h : c1 ≤ c2) (hr : Runs w s ρ p ρ' p' c1 o) : Runs w s ρ p ρ' p' c2 o := by
  rcases hr with ⟨n, hn, ex⟩
  exact ⟨n, Nat.le_trans hn h, ex⟩

private theorem patchHi_hi (d k : Nat) (ρ : Regs (d + k)) (σ : Regs k) (i : Fin (k + 1)) :
    patchHi d k ρ σ (shiftReg d k i) = σ i := by
  simp only [patchHi, shiftReg]
  have hge : d ≤ d + i.val := Nat.le_add_right d i.val
  simp only [hge, ↓reduceDIte]
  have hsub : d + i.val - d = i.val := Nat.add_sub_cancel_left d i.val
  congr 1; exact Fin.ext hsub

private theorem fin38_ne_of_lt {a b : Fin 38} (h : a.val < b.val) : a ≠ b :=
  Fin.ne_of_val_ne (Nat.ne_of_lt h)

private theorem setR38_ne {ρ : Regs 37} {r i : Fin 38} {v : Nat}
    (h : i.val ≠ r.val) : setR ρ r v i = ρ i :=
  setR_other ρ v (Fin.ne_of_val_ne h)

private theorem mpSqOut_eq (w q : Nat) :
    mpSqOut w q = mpAccOut w q + 8 * (w + 1) + 2 + w * (13 * (w + 1) + 4) := by
  unfold mpSqOut mpAccOut
  rw [mulOutRes_closed (w + 1) _ (Nat.succ_pos w), Nat.add_sub_cancel]
  omega

/-! ## 1. Arithmetic step-update helpers (`Stmt 37`, preserving `0..10`, `ZeroFrom 18`) -/

/-- Load `mulOutSize (ρ 16) (ρ 16)` into zeroed reg `19` (= `12 + 7`), preserving `0..18`, `ZeroFrom 20`. -/
private def loadMulOutSize19 : Stmt 37 :=
  .seq (addCopies 16 19 26 1)
  (.seq (addCopies 16 25 26 1)
        (shiftStmt 12 (addMulLinLoop 4 13 7 13 4)))

private theorem loadMulOutSize19_spec {m : Nat} {w : List OutSym}
    (ρ : Regs 37) (pos : Nat) (hz : ZeroFrom 19 ρ) (h16m : ρ 16 ≤ m) :
    Runs w loadMulOutSize19 ρ pos (setR ρ 19 (mulOutSize (ρ 16) (ρ 16))) pos
      (ρ 16 * (300 * m + 200) + 40 * m + 30) [] := by
  have hms := mulOutSize_closed (ρ 16)
  have s1 := addCopies_spec (w := w) (16 : Fin 38) 19 26 (by decide) (by decide) (by decide) 1 ρ pos (hz 26 (by decide))
  set ρ1 := setR ρ 19 (ρ 19 + 1 * ρ 16)
  have s2 := addCopies_spec (w := w) (16 : Fin 38) 25 26 (by decide) (by decide) (by decide) 1 ρ1 pos
    (by simp [ρ1, setR_other, hz 26 (by decide)])
  set ρ2 := setR ρ1 25 (ρ1 25 + 1 * ρ1 16)
  let σ2 : Regs 25 := fun i => ρ2 (shiftReg 12 25 i)
  have hσ2_z : ZeroFrom 14 σ2 := fun i hi => by
    simp only [σ2, ρ2, ρ1, shiftReg]
    rw [setR38_ne (by dsimp; omega), setR38_ne (by dsimp; omega)]
    exact hz ⟨12 + i.val, by omega⟩ (by dsimp; omega)
  have hσ2_4 : σ2 4 = ρ 16 := by show ρ2 16 = ρ 16; simp [ρ2, ρ1, setR_other]
  have hσ2_13 : σ2 13 = ρ 16 := by
    show ρ2 25 = ρ 16; simp [ρ2, ρ1, setR_same, setR_other, hz 25 (by decide)]
  have hσ2_7 : σ2 7 = ρ 16 := by
    show ρ2 19 = ρ 16; simp [ρ2, ρ1, setR_same, setR_other, hz 19 (by decide)]
  have s3' := addMulLinLoop_spec (m := m) (w := w) 4 13 7 (by decide) (by decide) (by decide) (by decide)
    13 4 (ρ 16) (ρ 16) σ2 pos hσ2_z hσ2_13 hσ2_7 (by rw [hσ2_4]; exact h16m)
  rw [hσ2_4] at s3'
  have s3 := runs_shiftStmt (d := 12) s3' ρ2 (fun _ => rfl)
  have hfin : patchHi 12 25 ρ2 (setR (setR σ2 7 (ρ 16 + ρ 16 * (13 * ρ 16 + 4))) 13 0) =
      setR ρ 19 (mulOutSize (ρ 16) (ρ 16)) := by
    funext j
    by_cases h12 : 12 ≤ j.val
    · simp only [patchHi, h12, ↓reduceDIte]
      by_cases hj19 : j = 19
      · subst hj19
        change setR (setR σ2 7 (ρ 16 + ρ 16 * (13 * ρ 16 + 4))) 13 0 7 = setR ρ 19 (mulOutSize (ρ 16) (ρ 16)) 19
        rw [setR_other _ _ (by decide), setR_same, setR_same, hms]
      · rw [setR_other _ _ hj19]
        by_cases hj25 : j = 25
        · subst hj25
          change setR (setR σ2 7 _) 13 0 13 = ρ 25
          rw [setR_same]; exact (hz 25 (by decide)).symm
        · have hne7 : (⟨j.val - 12, by omega⟩ : Fin 26) ≠ 7 := by
            intro h; apply hj19; apply Fin.ext; show j.val = 19; have hv := congrArg Fin.val h; dsimp at hv; omega
          have hne13 : (⟨j.val - 12, by omega⟩ : Fin 26) ≠ 13 := by
            intro h; apply hj25; apply Fin.ext; show j.val = 25; have hv := congrArg Fin.val h; dsimp at hv; omega
          rw [setR_other _ _ hne13, setR_other _ _ hne7]
          simp only [σ2, ρ2, ρ1, shiftReg]
          have hjeq : (⟨12 + (j.val - 12), by omega⟩ : Fin 38) = j := by apply Fin.ext; dsimp; omega
          rw [hjeq, setR_other _ _ hj25, setR_other _ _ hj19]
    · simp only [patchHi, h12, ↓reduceDIte, ρ2, ρ1]
      rw [setR38_ne (by omega), setR38_ne (by omega), setR38_ne (by omega)]
  rw [hfin] at s3
  have hseq := runs_seq s1 (runs_seq s2 s3)
  simp only [List.nil_append] at hseq
  have h1_16 : ρ1 16 = ρ 16 := by simp [ρ1, setR_other]
  rw [h1_16] at hseq
  have hloop : ρ 16 * (13 * (16 * m + 10) + 4 + 10) ≤ ρ 16 * (300 * m + 200) :=
    Nat.mul_le_mul_left _ (by omega)
  exact runs_mono (by omega) hseq

/-- Given `13 = mpAccOut w q` and `14 = 0`, `16 = w + 1`, `ZeroFrom 20`, load
    `mpSqOut w q` into `14`, preserving all other registers. -/
private def loadMpSqOut14 : Stmt 37 :=
  .seq (addCopies 13 14 26 1)
  (.seq (addCopies 16 14 26 8)
  (.seq (.inc 14)
  (.seq (.inc 14)
  (.seq (addCopies 16 25 26 1)
  (.seq (.dec 25)
  (.seq (shiftStmt 12 (addMulLinLoop 4 13 8 13 4))
  (.seq (addCopies 20 14 26 1)
        (zeroReg 20))))))))

private theorem loadMpSqOut14_spec {m : Nat} {w : List OutSym}
    (ww q : Nat) (ρ : Regs 37) (pos : Nat) (hz : ZeroFrom 20 ρ)
    (h13 : ρ 13 = mpAccOut ww q) (h14 : ρ 14 = 0) (h16 : ρ 16 = ww + 1)
    (hsq_m : mpSqOut ww q ≤ m) :
    Runs w loadMpSqOut14 ρ pos (setR ρ 14 (mpSqOut ww q)) pos
      ((ww + 1) * (300 * m + 200) + 200 * m + 130) [] := by
  have hsq := mpSqOut_eq ww q
  have hW_m : ww + 1 ≤ m := by omega
  have h13_m : ρ 13 ≤ m := by omega
  have s1 := addCopies_spec (w := w) (13 : Fin 38) 14 26 (by decide) (by decide) (by decide) 1 ρ pos (hz 26 (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 14 (ρ 14 + 1 * ρ 13) := ⟨_, rfl⟩; rw [← hρ1] at s1
  have s2 := addCopies_spec (w := w) (16 : Fin 38) 14 26 (by decide) (by decide) (by decide) 8 ρ1 pos
    (by rw [hρ1, setR38_ne (by decide)]; exact hz 26 (by decide))
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 14 (ρ1 14 + 8 * ρ1 16) := ⟨_, rfl⟩; rw [← hρ2] at s2
  have s3 : Runs w (.inc (14 : Fin 38)) ρ2 pos (setR ρ2 14 (ρ2 14 + 1)) pos 1 [] := ⟨1, Nat.le_refl _, Exec.inc 14 ρ2 pos⟩
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 14 (ρ2 14 + 1) := ⟨_, rfl⟩; rw [← hρ3] at s3
  have s4 : Runs w (.inc (14 : Fin 38)) ρ3 pos (setR ρ3 14 (ρ3 14 + 1)) pos 1 [] := ⟨1, Nat.le_refl _, Exec.inc 14 ρ3 pos⟩
  obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 14 (ρ3 14 + 1) := ⟨_, rfl⟩; rw [← hρ4] at s4
  have s5 := addCopies_spec (w := w) (16 : Fin 38) 25 26 (by decide) (by decide) (by decide) 1 ρ4 pos
    (by rw [hρ4, setR38_ne (by decide), hρ3, setR38_ne (by decide), hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide)]; exact hz 26 (by decide))
  obtain ⟨ρ5, hρ5⟩ : ∃ x, x = setR ρ4 25 (ρ4 25 + 1 * ρ4 16) := ⟨_, rfl⟩; rw [← hρ5] at s5
  have s6 : Runs w (.dec (25 : Fin 38)) ρ5 pos (setR ρ5 25 (ρ5 25 - 1)) pos 2 [] := ⟨2, Nat.le_refl _, Exec.dec 25 ρ5 pos⟩
  obtain ⟨ρ6, hρ6⟩ : ∃ x, x = setR ρ5 25 (ρ5 25 - 1) := ⟨_, rfl⟩; rw [← hρ6] at s6
  have h1_16 : ρ1 16 = ww + 1 := by rw [hρ1, setR38_ne (by decide)]; exact h16
  have h4_16 : ρ4 16 = ww + 1 := by rw [hρ4, setR38_ne (by decide), hρ3, setR38_ne (by decide), hρ2, setR38_ne (by decide), h1_16]
  let σ6 : Regs 25 := fun i => ρ6 (shiftReg 12 25 i)
  have hσ6_z : ZeroFrom 14 σ6 := fun i hi => by
    simp only [σ6, shiftReg]
    rw [hρ6, setR38_ne (by dsimp; omega), hρ5, setR38_ne (by dsimp; omega),
        hρ4, setR38_ne (by dsimp; omega), hρ3, setR38_ne (by dsimp; omega),
        hρ2, setR38_ne (by dsimp; omega), hρ1, setR38_ne (by dsimp; omega)]
    exact hz ⟨12 + i.val, by omega⟩ (by dsimp; omega)
  have hσ6_4 : σ6 4 = ww + 1 := by show ρ6 16 = ww + 1; rw [hρ6, setR38_ne (by decide), hρ5, setR38_ne (by decide), h4_16]
  have hσ6_13 : σ6 13 = ww := by
    show ρ6 25 = ww
    rw [hρ6, setR_same, hρ5, setR_same, h4_16, hρ4, setR38_ne (by decide), hρ3, setR38_ne (by decide),
        hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide), hz 25 (by decide)]; omega
  have hσ6_8 : σ6 8 = 0 := by
    show ρ6 20 = 0
    rw [hρ6, setR38_ne (by decide), hρ5, setR38_ne (by decide), hρ4, setR38_ne (by decide),
        hρ3, setR38_ne (by decide), hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide)]; exact hz 20 (by decide)
  have s7' := addMulLinLoop_spec (m := m) (w := w) 4 13 8 (by decide) (by decide) (by decide) (by decide)
    13 4 ww 0 σ6 pos hσ6_z hσ6_13 hσ6_8 (by rw [hσ6_4]; exact hW_m)
  rw [hσ6_4, Nat.zero_add] at s7'
  have s7 := runs_shiftStmt (d := 12) s7' ρ6 (fun _ => rfl)
  obtain ⟨ρ7, hρ7⟩ : ∃ x, x = patchHi 12 25 ρ6 (setR (setR σ6 8 (ww * (13 * (ww + 1) + 4))) 13 0) := ⟨_, rfl⟩
  rw [← hρ7] at s7
  have h7_20 : ρ7 20 = ww * (13 * (ww + 1) + 4) := by
    have h20 : (20 : Fin 38) = shiftReg 12 25 8 := rfl
    rw [hρ7, h20, patchHi_hi, setR_other _ _ (by decide), setR_same]
  have h7_26 : ρ7 26 = 0 := by
    have h26 : (26 : Fin 38) = shiftReg 12 25 14 := rfl
    rw [hρ7, h26, patchHi_hi, setR_other _ _ (by decide), setR_other _ _ (by decide)]
    exact hσ6_z 14 (by decide)
  have s8 := addCopies_spec (w := w) (20 : Fin 38) 14 26 (by decide) (by decide) (by decide) 1 ρ7 pos h7_26
  obtain ⟨ρ8, hρ8⟩ : ∃ x, x = setR ρ7 14 (ρ7 14 + 1 * ρ7 20) := ⟨_, rfl⟩; rw [← hρ8] at s8
  have s9 := zeroReg_spec (w := w) (20 : Fin 38) (ww * (13 * (ww + 1) + 4)) ρ8 pos
    (by rw [hρ8, setR38_ne (by decide)]; exact h7_20)
  have hfin : setR ρ8 20 0 = setR ρ 14 (mpSqOut ww q) := by
    funext j
    by_cases hj20 : j = 20
    · subst hj20; rw [setR_same, setR38_ne (by decide), hz 20 (by decide)]
    · rw [setR_other _ _ hj20, hρ8]
      by_cases hj14 : j = 14
      · subst hj14; rw [setR_same, setR_same, h7_20]
        have h7_14 : ρ7 14 = mpAccOut ww q + 8 * (ww + 1) + 2 := by
          have h14' : (14 : Fin 38) = shiftReg 12 25 2 := rfl
          rw [hρ7, h14', patchHi_hi, setR_other _ _ (by decide), setR_other _ _ (by decide)]
          show ρ6 14 = _
          rw [hρ6, setR38_ne (by decide), hρ5, setR38_ne (by decide), hρ4, setR_same, hρ3, setR_same,
              hρ2, setR_same, h1_16, hρ1, setR_same, h14, h13]; omega
        rw [h7_14, hsq]; omega
      · rw [setR_other _ _ hj14, setR_other _ _ hj14, hρ7]
        by_cases h12 : 12 ≤ j.val
        · simp only [patchHi, h12, ↓reduceDIte]
          by_cases hj25 : j = 25
          · subst hj25; change setR (setR σ6 8 _) 13 0 13 = ρ 25; rw [setR_same]; exact (hz 25 (by decide)).symm
          · have hne8 : (⟨j.val - 12, by omega⟩ : Fin 26) ≠ 8 := by
              intro h; apply hj20; apply Fin.ext; show j.val = 20; have hv := congrArg Fin.val h; dsimp at hv; omega
            have hne13 : (⟨j.val - 12, by omega⟩ : Fin 26) ≠ 13 := by
              intro h; apply hj25; apply Fin.ext; show j.val = 25; have hv := congrArg Fin.val h; dsimp at hv; omega
            rw [setR_other _ _ hne13, setR_other _ _ hne8]
            simp only [σ6, shiftReg]
            have hjeq : (⟨12 + (j.val - 12), by omega⟩ : Fin 38) = j := by apply Fin.ext; dsimp; omega
            rw [hjeq, hρ6, setR_other _ _ hj25, hρ5, setR_other _ _ hj25,
                hρ4, setR_other _ _ hj14, hρ3, setR_other _ _ hj14, hρ2, setR_other _ _ hj14, hρ1, setR_other _ _ hj14]
        · simp only [patchHi, h12, ↓reduceDIte]
          rw [hρ6, setR38_ne (by omega), hρ5, setR38_ne (by omega), hρ4, setR38_ne (by omega),
              hρ3, setR38_ne (by omega), hρ2, setR38_ne (by omega), hρ1, setR38_ne (by omega)]
  rw [hfin] at s9
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6 (runs_seq s7 (runs_seq s8 s9)))))))
  simp only [List.nil_append] at hseq
  rw [h1_16, h4_16, h7_20] at hseq
  have hloop : ww * (13 * (16 * m + 10) + 4 + 10) ≤ (ww + 1) * (300 * m + 200) := by
    calc ww * (13 * (16 * m + 10) + 4 + 10)
        ≤ (ww + 1) * (13 * (16 * m + 10) + 4 + 10) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ (ww + 1) * (300 * m + 200) := Nat.mul_le_mul_left _ (by omega)
  have hprod_le : ww * (13 * (ww + 1) + 4) ≤ m := by omega
  exact runs_mono (by omega) hseq

/-- Forward loop update: `11 ← 11 - 1`, `12 ← 12 + 1`, `13 ← mpAccOut w q`,
    `14 ← mpSqOut w q`, `17 ← q + mpStepSize w`. -/
private def mpLoopFwdUpd : Stmt 37 :=
  .seq (.dec 11)
  (.seq (.inc 12)
  (.seq loadMulOutSize19
  (.seq (zeroReg 13)
  (.seq (addCopies 17 13 26 1)
  (.seq (addCopies 19 13 26 1)
  (.seq (zeroReg 14)
  (.seq loadMpSqOut14
  (.seq (addCopies 19 17 26 2)
  (.seq (addCopies 16 17 26 1)
        (zeroReg 19))))))))))

private theorem mpLoopFwdUpd_spec {m : Nat} {w : List OutSym}
    (ww q : Nat) (ρ : Regs 37) (pos : Nat) (hz : ZeroFrom 18 ρ)
    (h16 : ρ 16 = ww + 1) (h17 : ρ 17 = q)
    (h13m : ρ 13 ≤ m) (h14m : ρ 14 ≤ m) (hqm : q + mpStepSize ww ≤ m) :
    ∃ ρ', (∀ i : Fin 38, i.val < 11 → ρ' i = ρ i) ∧ ZeroFrom 18 ρ' ∧
      ρ' 11 = ρ 11 - 1 ∧ ρ' 12 = ρ 12 + 1 ∧ ρ' 13 = mpAccOut ww q ∧
      ρ' 14 = mpSqOut ww q ∧ ρ' 15 = ρ 15 ∧ ρ' 16 = ww + 1 ∧
      ρ' 17 = q + mpStepSize ww ∧
      Runs w mpLoopFwdUpd ρ pos ρ' pos
        ((ww + 1) * (600 * m + 400) + 360 * m + 250) [] := by
  have hmps : mpStepSize ww = mulOutSize (ww + 1) (ww + 1) + (ww + 1) + mulOutSize (ww + 1) (ww + 1) := rfl
  have hmos_m : mulOutSize (ww + 1) (ww + 1) ≤ m := by omega
  have hW_m : ww + 1 ≤ m := by omega
  have hsq_m : mpSqOut ww q ≤ m := by
    have hloc := mulOutRes_loc (ww + 1) (ww + 1) (q + mulOutSize (ww + 1) (ww + 1) + (ww + 1))
    unfold mpSqOut; omega
  have s1 : Runs w (.dec (11 : Fin 38)) ρ pos (setR ρ 11 (ρ 11 - 1)) pos 2 [] := ⟨2, Nat.le_refl _, Exec.dec 11 ρ pos⟩
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 11 (ρ 11 - 1) := ⟨_, rfl⟩; rw [← hρ1] at s1
  have s2 : Runs w (.inc (12 : Fin 38)) ρ1 pos (setR ρ1 12 (ρ1 12 + 1)) pos 1 [] := ⟨1, Nat.le_refl _, Exec.inc 12 ρ1 pos⟩
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 12 (ρ1 12 + 1) := ⟨_, rfl⟩; rw [← hρ2] at s2
  have h2_16 : ρ2 16 = ww + 1 := by rw [hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide)]; exact h16
  have s3 := loadMulOutSize19_spec (m := m) (w := w) ρ2 pos
    (fun i hi => by rw [hρ2, setR38_ne (by omega), hρ1, setR38_ne (by omega)]; exact hz i (by omega))
    (by rw [h2_16]; exact hW_m)
  rw [h2_16] at s3
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 19 (mulOutSize (ww + 1) (ww + 1)) := ⟨_, rfl⟩; rw [← hρ3] at s3
  have s4 := zeroReg_spec (w := w) (13 : Fin 38) (ρ 13) ρ3 pos
    (by rw [hρ3, setR38_ne (by decide), hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide)])
  obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 13 0 := ⟨_, rfl⟩; rw [← hρ4] at s4
  have h4_26 : ρ4 26 = 0 := by
    rw [hρ4, setR38_ne (by decide), hρ3, setR38_ne (by decide), hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide)]; exact hz 26 (by decide)
  have s5 := addCopies_spec (w := w) (17 : Fin 38) 13 26 (by decide) (by decide) (by decide) 1 ρ4 pos h4_26
  obtain ⟨ρ5, hρ5⟩ : ∃ x, x = setR ρ4 13 (ρ4 13 + 1 * ρ4 17) := ⟨_, rfl⟩; rw [← hρ5] at s5
  have s6 := addCopies_spec (w := w) (19 : Fin 38) 13 26 (by decide) (by decide) (by decide) 1 ρ5 pos
    (by rw [hρ5, setR38_ne (by decide)]; exact h4_26)
  obtain ⟨ρ6, hρ6⟩ : ∃ x, x = setR ρ5 13 (ρ5 13 + 1 * ρ5 19) := ⟨_, rfl⟩; rw [← hρ6] at s6
  have s7 := zeroReg_spec (w := w) (14 : Fin 38) (ρ 14) ρ6 pos
    (by rw [hρ6, setR38_ne (by decide), hρ5, setR38_ne (by decide), hρ4, setR38_ne (by decide),
            hρ3, setR38_ne (by decide), hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide)])
  obtain ⟨ρ7, hρ7⟩ : ∃ x, x = setR ρ6 14 0 := ⟨_, rfl⟩; rw [← hρ7] at s7
  have h4_17 : ρ4 17 = q := by
    rw [hρ4, setR38_ne (by decide), hρ3, setR38_ne (by decide), hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide)]; exact h17
  have h5_19 : ρ5 19 = mulOutSize (ww + 1) (ww + 1) := by
    rw [hρ5, setR38_ne (by decide), hρ4, setR38_ne (by decide), hρ3, setR_same]
  have h7_13 : ρ7 13 = mpAccOut ww q := by
    rw [hρ7, setR38_ne (by decide), hρ6, setR_same, h5_19, hρ5, setR_same, h4_17, hρ4, setR_same]; unfold mpAccOut; omega
  have h7_16 : ρ7 16 = ww + 1 := by
    rw [hρ7, setR38_ne (by decide), hρ6, setR38_ne (by decide), hρ5, setR38_ne (by decide),
        hρ4, setR38_ne (by decide), hρ3, setR38_ne (by decide)]; exact h2_16
  have h7_z20 : ZeroFrom 20 ρ7 := fun i hi => by
    rw [hρ7, setR38_ne (by omega), hρ6, setR38_ne (by omega), hρ5, setR38_ne (by omega),
        hρ4, setR38_ne (by omega), hρ3, setR38_ne (by omega), hρ2, setR38_ne (by omega), hρ1, setR38_ne (by omega)]
    exact hz i (by omega)
  have s8 := loadMpSqOut14_spec (m := m) (w := w) ww q ρ7 pos h7_z20 h7_13 (by rw [hρ7, setR_same]) h7_16 hsq_m
  obtain ⟨ρ8, hρ8⟩ : ∃ x, x = setR ρ7 14 (mpSqOut ww q) := ⟨_, rfl⟩; rw [← hρ8] at s8
  have s9 := addCopies_spec (w := w) (19 : Fin 38) 17 26 (by decide) (by decide) (by decide) 2 ρ8 pos
    (by rw [hρ8, setR38_ne (by decide)]; exact h7_z20 26 (by decide))
  obtain ⟨ρ9, hρ9⟩ : ∃ x, x = setR ρ8 17 (ρ8 17 + 2 * ρ8 19) := ⟨_, rfl⟩; rw [← hρ9] at s9
  have s10 := addCopies_spec (w := w) (16 : Fin 38) 17 26 (by decide) (by decide) (by decide) 1 ρ9 pos
    (by rw [hρ9, setR38_ne (by decide), hρ8, setR38_ne (by decide)]; exact h7_z20 26 (by decide))
  obtain ⟨ρ10, hρ10⟩ : ∃ x, x = setR ρ9 17 (ρ9 17 + 1 * ρ9 16) := ⟨_, rfl⟩; rw [← hρ10] at s10
  have h8_19 : ρ8 19 = mulOutSize (ww + 1) (ww + 1) := by
    rw [hρ8, setR38_ne (by decide), hρ7, setR38_ne (by decide), hρ6, setR38_ne (by decide)]; exact h5_19
  have h9_16 : ρ9 16 = ww + 1 := by rw [hρ9, setR38_ne (by decide), hρ8, setR38_ne (by decide)]; exact h7_16
  have s11 := zeroReg_spec (w := w) (19 : Fin 38) (mulOutSize (ww + 1) (ww + 1)) ρ10 pos
    (by rw [hρ10, setR38_ne (by decide), hρ9, setR38_ne (by decide)]; exact h8_19)
  obtain ⟨ρ11, hρ11⟩ : ∃ x, x = setR ρ10 19 0 := ⟨_, rfl⟩; rw [← hρ11] at s11
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5
    (runs_seq s6 (runs_seq s7 (runs_seq s8 (runs_seq s9 (runs_seq s10 s11)))))))))
  simp only [List.nil_append] at hseq
  rw [h4_17, h5_19, h8_19, h9_16] at hseq
  refine ⟨ρ11,
    fun i hi => by
      rw [hρ11, setR38_ne (by omega), hρ10, setR38_ne (by omega), hρ9, setR38_ne (by omega),
          hρ8, setR38_ne (by omega), hρ7, setR38_ne (by omega), hρ6, setR38_ne (by omega),
          hρ5, setR38_ne (by omega), hρ4, setR38_ne (by omega), hρ3, setR38_ne (by omega),
          hρ2, setR38_ne (by omega), hρ1, setR38_ne (by omega)],
    fun i hi => by
      by_cases hi19 : i = 19
      · subst hi19; rw [hρ11, setR_same]
      · rw [hρ11, setR_other _ _ hi19, hρ10, setR38_ne (by omega), hρ9, setR38_ne (by omega),
            hρ8, setR38_ne (by omega), hρ7, setR38_ne (by omega), hρ6, setR38_ne (by omega),
            hρ5, setR38_ne (by omega), hρ4, setR38_ne (by omega), hρ3, setR_other _ _ hi19,
            hρ2, setR38_ne (by omega), hρ1, setR38_ne (by omega)]; exact hz i hi,
    by rw [hρ11, setR38_ne (by decide), hρ10, setR38_ne (by decide), hρ9, setR38_ne (by decide),
           hρ8, setR38_ne (by decide), hρ7, setR38_ne (by decide), hρ6, setR38_ne (by decide),
           hρ5, setR38_ne (by decide), hρ4, setR38_ne (by decide), hρ3, setR38_ne (by decide),
           hρ2, setR38_ne (by decide), hρ1, setR_same],
    by rw [hρ11, setR38_ne (by decide), hρ10, setR38_ne (by decide), hρ9, setR38_ne (by decide),
           hρ8, setR38_ne (by decide), hρ7, setR38_ne (by decide), hρ6, setR38_ne (by decide),
           hρ5, setR38_ne (by decide), hρ4, setR38_ne (by decide), hρ3, setR38_ne (by decide),
           hρ2, setR_same, hρ1, setR38_ne (by decide)],
    by rw [hρ11, setR38_ne (by decide), hρ10, setR38_ne (by decide), hρ9, setR38_ne (by decide),
           hρ8, setR38_ne (by decide)]; exact h7_13,
    by rw [hρ11, setR38_ne (by decide), hρ10, setR38_ne (by decide), hρ9, setR38_ne (by decide), hρ8, setR_same],
    by rw [hρ11, setR38_ne (by decide), hρ10, setR38_ne (by decide), hρ9, setR38_ne (by decide),
           hρ8, setR38_ne (by decide), hρ7, setR38_ne (by decide), hρ6, setR38_ne (by decide),
           hρ5, setR38_ne (by decide), hρ4, setR38_ne (by decide), hρ3, setR38_ne (by decide),
           hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide)],
    by rw [hρ11, setR38_ne (by decide), hρ10, setR38_ne (by decide)]; exact h9_16,
    by rw [hρ11, setR38_ne (by decide), hρ10, setR_same, h9_16, hρ9, setR_same, h8_19]
       have h8_17 : ρ8 17 = q := by
         rw [hρ8, setR38_ne (by decide), hρ7, setR38_ne (by decide), hρ6, setR38_ne (by decide), hρ5, setR38_ne (by decide)]; exact h4_17
       rw [h8_17]; omega,
    ?_⟩
  have hmul : (ww + 1) * (300 * m + 200) + (ww + 1) * (300 * m + 200) = (ww + 1) * (600 * m + 400) := by
    rw [← Nat.mul_add]; apply congrArg ((ww + 1) * ·); omega
  exact runs_mono (by omega) hseq

/-! ## 2. Forward `mpLoopG` emitter (`emitMpLoopFwd`, `Stmt 37`) -/

/-- Forward `mpLoopG` emitter: runs `ρ 11` iterations of `mpStepG` on `(12..17)`. -/
def emitMpLoopFwd : Stmt 37 :=
  .whileNZ 11 (.seq (shiftStmt 12 (emitMpStepAt 0 1 2 3 4 5)) mpLoopFwdUpd)

theorem emitMpLoopFwd_spec {m : Nat} {w : List OutSym} :
    ∀ (k Eb accB sqB ww q : Nat) (ρ : Regs 37) (pos : Nat),
      ZeroFrom 18 ρ → ρ 11 = k → ρ 12 = Eb → ρ 13 = accB → ρ 14 = sqB →
      ρ 16 = ww + 1 → ρ 17 = q →
      Eb + k ≤ m → accB + (ww + 1) ≤ m → sqB + (ww + 1) ≤ m → ρ 15 + (ww + 1) ≤ m →
      q + k * mpStepSize ww ≤ m →
      (Eb + k ≤ q ∨ q + k * mpStepSize ww ≤ Eb) →
      Out accB (ww + 1) q (k * mpStepSize ww) →
      Out sqB (ww + 1) q (k * mpStepSize ww) →
      Out (ρ 15) (ww + 1) q (k * mpStepSize ww) →
      ∃ ρ', (∀ i : Fin 38, i.val < 11 → ρ' i = ρ i) ∧ ZeroFrom 18 ρ' ∧
        ρ' 11 = 0 ∧ ρ' 12 = Eb + k ∧ ρ' 13 = mpFinalAcc ww k accB q ∧
        ρ' 14 ≤ m ∧ ρ' 15 = ρ 15 ∧ ρ' 16 = ww + 1 ∧ ρ' 17 = q + k * mpStepSize ww ∧
        Runs w emitMpLoopFwd ρ pos ρ' pos
          (k * ((ww + 1) * ((ww + 1) * (18624 * m + 3112) + 15976 * m + 8872) + 1600 * m + 1000) + 2)
          (encodeQuantumGates (compile m (mpLoopG Eb (ρ 15) ww k accB sqB q)))
  | 0, Eb, accB, sqB, ww, q, ρ, pos, hz, h11, h12, h13, h14, h16, h17, _, _, hsqm, _, _, _, _, _, _ => by
    refine ⟨ρ, fun _ _ => rfl, hz, h11, by omega, by simp [mpFinalAcc, h13], by omega, rfl, h16, by simp [h17], ?_⟩
    simp only [mpLoopG, compile, List.flatMap_nil, encodeQuantumGates, List.flatMap_nil]
    exact ⟨2, by omega, Exec.whileZ h11⟩
  | k + 1, Eb, accB, sqB, ww, q, ρ, pos, hz, h11, h12, h13, h14, h16, h17,
      hEm, hAccm, hSqm, hNbm, hqm, hEQ, hAccQ, hSqQ, hNbQ => by
    have hk1 : (k + 1) * mpStepSize ww = mpStepSize ww + k * mpStepSize ww := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    let σ : Regs 25 := fun i => ρ (shiftReg 12 25 i)
    have hσ_z : ZeroFrom 6 σ := fun i hi => hz ⟨12 + i.val, by omega⟩ (by dsimp; omega)
    have hstep' := emitMpStepAt_spec (m := m) (w := w) 0 1 2 3 4 5
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      σ pos hσ_z (by show 1 ≤ ρ 16; omega)
      (by show ρ 12 < m; omega) (by show ρ 13 + ρ 16 ≤ m; omega)
      (by show ρ 14 + ρ 16 ≤ m; omega) (by show ρ 15 + ρ 16 ≤ m; omega)
      (by show ρ 17 + mpStepSize (ρ 16 - 1) ≤ m; rw [h16, Nat.add_sub_cancel, h17]; omega)
      (by show ρ 12 < ρ 17 ∨ ρ 17 + mpStepSize (ρ 16 - 1) ≤ ρ 12; rw [h16, Nat.add_sub_cancel, h12, h17]; omega)
      (by show Out (ρ 13) (ρ 16) (ρ 17) (mpStepSize (ρ 16 - 1)); rw [h16, Nat.add_sub_cancel, h13, h17]; unfold Out at hAccQ ⊢; omega)
      (by show Out (ρ 14) (ρ 16) (ρ 17) (mpStepSize (ρ 16 - 1)); rw [h16, Nat.add_sub_cancel, h14, h17]; unfold Out at hSqQ ⊢; omega)
      (by show Out (ρ 15) (ρ 16) (ρ 17) (mpStepSize (ρ 16 - 1)); rw [h16, Nat.add_sub_cancel, h17]; unfold Out at hNbQ ⊢; omega)
    have hσ_eq : σ 0 = Eb ∧ σ 1 = accB ∧ σ 2 = sqB ∧ σ 3 = ρ 15 ∧ σ 4 = ww + 1 ∧ σ 5 = q :=
      ⟨h12, h13, h14, rfl, h16, h17⟩
    rw [hσ_eq.1, hσ_eq.2.1, hσ_eq.2.2.1, hσ_eq.2.2.2.1, hσ_eq.2.2.2.2.1, hσ_eq.2.2.2.2.2, Nat.add_sub_cancel] at hstep'
    have hstep := runs_shiftStmt_self (d := 12) hstep' ρ (fun _ => rfl)
    have hupd := mpLoopFwdUpd_spec (m := m) (w := w) ww q ρ pos hz h16 h17 (by omega) (by omega) (by omega)
    obtain ⟨ρ1, h1_lo, hz1, h1_11, h1_12, h1_13, h1_14, h1_15, h1_16, h1_17, sUpd⟩ := hupd
    have hbody := runs_seq hstep sUpd
    simp only [List.append_nil] at hbody
    have hacc_loc : mpAccOut ww q + (ww + 1) ≤ q + mpStepSize ww := by unfold mpAccOut mpStepSize; omega
    have hsq_loc : mpSqOut ww q + (ww + 1) ≤ q + mpStepSize ww := by
      have := mulOutRes_loc (ww + 1) (ww + 1) (q + mulOutSize (ww + 1) (ww + 1) + (ww + 1))
      unfold mpSqOut mpStepSize; omega
    have hrec := emitMpLoopFwd_spec (m := m) (w := w) k (Eb + 1) (mpAccOut ww q) (mpSqOut ww q) ww
      (q + mpStepSize ww) ρ1 pos hz1 (by omega) (by omega) h1_13 h1_14 h1_16 h1_17
      (by omega) (by omega) (by omega) (by rw [h1_15]; exact hNbm) (by omega)
      (by omega) (by unfold Out; left; omega) (by unfold Out; left; omega)
      (by rw [h1_15]; unfold Out at hNbQ ⊢; omega)
    obtain ⟨ρ2, h2_lo, hz2, h2_11, h2_12, h2_13, h2_14, h2_15, h2_16, h2_17, sRec⟩ := hrec
    rw [h1_15] at sRec h2_15
    rcases hbody with ⟨n1, hn1, e1⟩
    rcases sRec with ⟨n2, hn2, e2⟩
    refine ⟨ρ2, fun i hi => (h2_lo i hi).trans (h1_lo i hi), hz2, h2_11, by omega, h2_13, h2_14, h2_15, h2_16,
      by rw [h2_17, hk1, Nat.add_assoc], ?_⟩
    have hout :
        encodeQuantumGates (compile m (mpStepG Eb accB sqB (ρ 15) ww q)) ++
        encodeQuantumGates (compile m (mpLoopG (Eb + 1) (ρ 15) ww k (mpAccOut ww q) (mpSqOut ww q) (q + mpStepSize ww))) =
        encodeQuantumGates (compile m (mpLoopG Eb (ρ 15) ww (k + 1) accB sqB q)) := by
      dsimp only [mpLoopG]; rw [encodeQuantumGates_compile_append]
    refine ⟨n1 + n2 + 4, ?_, ?_⟩
    · have hadd : (ww + 1) * ((ww + 1) * (18624 * m + 3112) + 15376 * m + 8472) +
          (ww + 1) * (600 * m + 400) =
          (ww + 1) * ((ww + 1) * (18624 * m + 3112) + 15976 * m + 8872) := by
        rw [← Nat.mul_add]; apply congrArg ((ww + 1) * ·); omega
      set B := (ww + 1) * ((ww + 1) * (18624 * m + 3112) + 15976 * m + 8872) + 1600 * m + 1000
      have hkB : (k + 1) * B = B + k * B := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      have h1 : n1 + 4 ≤ B := by dsimp only [B]; omega
      omega
    · rw [← hout]; exact Exec.whileS (by omega) e1 e2

/-! ## 3. Reverse `mpLoopG` tail emitter (`emitMpLoopRevTail`, `Stmt 37`) -/

private theorem runs_ifZ_zero {k : Nat} {w : List OutSym} {r : Fin (k + 1)} {t e : Stmt k}
    {ρ ρ' : Regs k} {p p' c : Nat} {o : List OutSym}
    (hr : ρ r = 0) (ht : Runs w t ρ p ρ' p' c o) :
    Runs w (.ifZ r t e) ρ p ρ' p' (c + 2) o := by
  rcases ht with ⟨n, hn, ex⟩
  exact ⟨n + 2, Nat.add_le_add_right hn 2, Exec.ifZT hr ex⟩

private theorem runs_ifZ_nz {k : Nat} {w : List OutSym} {r : Fin (k + 1)} {t e : Stmt k}
    {ρ ρ' : Regs k} {p p' c : Nat} {o : List OutSym}
    (hr : ρ r ≠ 0) (he : Runs w e ρ p ρ' p' c o) :
    Runs w (.ifZ r t e) ρ p ρ' p' (c + 4) o := by
  rcases he with ⟨n, hn, ex⟩
  exact ⟨n + 4, Nat.add_le_add_right hn 4, Exec.ifZF hr ex⟩

/-- Subtract `mpStepSize ww` from register `17` using `19` and `26` as zeroed scratch. -/
private def subMpStepSize17 : Stmt 37 :=
  .seq loadMulOutSize19
  (.seq (RMEmitGcdFull.subCopies 19 17 26 2)
  (.seq (RMEmitGcdFull.subCopies 16 17 26 1)
        (zeroReg 19)))

private theorem subMpStepSize17_spec {m : Nat} {w : List OutSym}
    (ww : Nat) (ρ : Regs 37) (pos : Nat) (hz : ZeroFrom 19 ρ)
    (h16 : ρ 16 = ww + 1) (h17 : mpStepSize ww ≤ ρ 17) (h17m : ρ 17 ≤ m) :
    Runs w subMpStepSize17 ρ pos (setR ρ 17 (ρ 17 - mpStepSize ww)) pos
      ((ww + 1) * (300 * m + 200) + 110 * m + 60) [] := by
  have hmps : mpStepSize ww = mulOutSize (ww + 1) (ww + 1) + (ww + 1) + mulOutSize (ww + 1) (ww + 1) := rfl
  have hmos_m : mulOutSize (ww + 1) (ww + 1) ≤ m := by omega
  have hW_m : ww + 1 ≤ m := by omega
  have s1 := loadMulOutSize19_spec (m := m) (w := w) ρ pos hz (by rw [h16]; exact hW_m)
  rw [h16] at s1
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 19 (mulOutSize (ww + 1) (ww + 1)) := ⟨_, rfl⟩; rw [← hρ1] at s1
  have s2 := RMEmitGcdFull.subCopies_spec (w := w) (19 : Fin 38) 17 26 (by decide) (by decide) (by decide) 2 ρ1 pos
    (by rw [hρ1, setR38_ne (by decide)]; exact hz 26 (by decide))
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 17 (ρ1 17 - 2 * ρ1 19) := ⟨_, rfl⟩; rw [← hρ2] at s2
  have s3 := RMEmitGcdFull.subCopies_spec (w := w) (16 : Fin 38) 17 26 (by decide) (by decide) (by decide) 1 ρ2 pos
    (by rw [hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide)]; exact hz 26 (by decide))
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 17 (ρ2 17 - 1 * ρ2 16) := ⟨_, rfl⟩; rw [← hρ3] at s3
  have h1_19 : ρ1 19 = mulOutSize (ww + 1) (ww + 1) := by rw [hρ1, setR_same]
  have h2_16 : ρ2 16 = ww + 1 := by rw [hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide)]; exact h16
  have s4 := zeroReg_spec (w := w) (19 : Fin 38) (mulOutSize (ww + 1) (ww + 1)) ρ3 pos
    (by rw [hρ3, setR38_ne (by decide), hρ2, setR38_ne (by decide)]; exact h1_19)
  have hfin : setR ρ3 19 0 = setR ρ 17 (ρ 17 - mpStepSize ww) := by
    funext j
    by_cases hj19 : j = 19
    · subst hj19; rw [setR_same, setR38_ne (by decide), hz 19 (by decide)]
    · rw [setR_other _ _ hj19, hρ3]
      by_cases hj17 : j = 17
      · subst hj17; rw [setR_same, setR_same, h2_16, hρ2, setR_same, h1_19, hρ1, setR38_ne (by decide)]; omega
      · rw [setR_other _ _ hj17, setR_other _ _ hj17, hρ2, setR_other _ _ hj17, hρ1, setR_other _ _ hj19]
  rw [hfin] at s4
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 s4))
  simp only [List.nil_append] at hseq
  rw [h1_19, h2_16] at hseq
  exact runs_mono (by omega) hseq

private def mpLoopRevPrep : Stmt 37 :=
  .seq (.dec 11)
  (.seq (.dec 12)
  (.seq loadMulOutSize19
  (.seq (RMEmitGcdFull.subCopies 19 17 26 2)
  (.seq (RMEmitGcdFull.subCopies 16 17 26 1)
  (.seq (addCopies 17 13 26 1)
  (.seq (addCopies 19 13 26 1)
  (.seq loadMpSqOut14
  (.seq (addCopies 19 17 26 2)
  (.seq (addCopies 16 17 26 1)
        (zeroReg 19))))))))))

private theorem mpLoopRevPrep_spec {m : Nat} {w : List OutSym}
    (k Eb ww qPrev : Nat) (ρ : Regs 37) (pos : Nat) (hz : ZeroFrom 18 ρ)
    (h11 : ρ 11 = k + 1) (h12 : ρ 12 = Eb + (k + 1)) (h13 : ρ 13 = 0) (h14 : ρ 14 = 0)
    (h16 : ρ 16 = ww + 1) (h17 : ρ 17 = qPrev + mpStepSize ww)
    (hqm : qPrev + mpStepSize ww ≤ m) :
    ∃ ρ', (∀ i : Fin 38, i.val < 11 → ρ' i = ρ i) ∧ ZeroFrom 18 ρ' ∧
      ρ' 11 = k ∧ ρ' 12 = Eb + k ∧ ρ' 13 = mpAccOut ww qPrev ∧
      ρ' 14 = mpSqOut ww qPrev ∧ ρ' 15 = ρ 15 ∧ ρ' 16 = ww + 1 ∧
      ρ' 17 = qPrev + mpStepSize ww ∧
      Runs w mpLoopRevPrep ρ pos ρ' pos
        ((ww + 1) * (600 * m + 400) + 410 * m + 260) [] := by
  have hmps : mpStepSize ww = mulOutSize (ww + 1) (ww + 1) + (ww + 1) + mulOutSize (ww + 1) (ww + 1) := rfl
  have hmos_m : mulOutSize (ww + 1) (ww + 1) ≤ m := by omega
  have hW_m : ww + 1 ≤ m := by omega
  have hsq_m : mpSqOut ww qPrev ≤ m := by
    have := mulOutRes_loc (ww + 1) (ww + 1) (qPrev + mulOutSize (ww + 1) (ww + 1) + (ww + 1))
    unfold mpSqOut; omega
  have s1 : Runs w (.dec (11 : Fin 38)) ρ pos (setR ρ 11 (ρ 11 - 1)) pos 2 [] := ⟨2, Nat.le_refl _, Exec.dec 11 ρ pos⟩
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 11 (ρ 11 - 1) := ⟨_, rfl⟩; rw [← hρ1] at s1
  have s2 : Runs w (.dec (12 : Fin 38)) ρ1 pos (setR ρ1 12 (ρ1 12 - 1)) pos 2 [] := ⟨2, Nat.le_refl _, Exec.dec 12 ρ1 pos⟩
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 12 (ρ1 12 - 1) := ⟨_, rfl⟩; rw [← hρ2] at s2
  have h2_16 : ρ2 16 = ww + 1 := by rw [hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide)]; exact h16
  have s3 := loadMulOutSize19_spec (m := m) (w := w) ρ2 pos
    (fun i hi => by rw [hρ2, setR38_ne (by omega), hρ1, setR38_ne (by omega)]; exact hz i (by omega))
    (by rw [h2_16]; exact hW_m)
  rw [h2_16] at s3
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 19 (mulOutSize (ww + 1) (ww + 1)) := ⟨_, rfl⟩; rw [← hρ3] at s3
  have h3_26 : ρ3 26 = 0 := by rw [hρ3, setR38_ne (by decide), hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide)]; exact hz 26 (by decide)
  have s4 := RMEmitGcdFull.subCopies_spec (w := w) (19 : Fin 38) 17 26 (by decide) (by decide) (by decide) 2 ρ3 pos h3_26
  obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 17 (ρ3 17 - 2 * ρ3 19) := ⟨_, rfl⟩; rw [← hρ4] at s4
  have s5 := RMEmitGcdFull.subCopies_spec (w := w) (16 : Fin 38) 17 26 (by decide) (by decide) (by decide) 1 ρ4 pos
    (by rw [hρ4, setR38_ne (by decide)]; exact h3_26)
  obtain ⟨ρ5, hρ5⟩ : ∃ x, x = setR ρ4 17 (ρ4 17 - 1 * ρ4 16) := ⟨_, rfl⟩; rw [← hρ5] at s5
  have h3_19 : ρ3 19 = mulOutSize (ww + 1) (ww + 1) := by rw [hρ3, setR_same]
  have h4_16 : ρ4 16 = ww + 1 := by rw [hρ4, setR38_ne (by decide), hρ3, setR38_ne (by decide)]; exact h2_16
  have h5_17 : ρ5 17 = qPrev := by
    rw [hρ5, setR_same, h4_16, hρ4, setR_same, h3_19, hρ3, setR38_ne (by decide),
        hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide), h17]; omega
  have h5_26 : ρ5 26 = 0 := by rw [hρ5, setR38_ne (by decide), hρ4, setR38_ne (by decide)]; exact h3_26
  have s6 := addCopies_spec (w := w) (17 : Fin 38) 13 26 (by decide) (by decide) (by decide) 1 ρ5 pos h5_26
  obtain ⟨ρ6, hρ6⟩ : ∃ x, x = setR ρ5 13 (ρ5 13 + 1 * ρ5 17) := ⟨_, rfl⟩; rw [← hρ6] at s6
  have s7 := addCopies_spec (w := w) (19 : Fin 38) 13 26 (by decide) (by decide) (by decide) 1 ρ6 pos
    (by rw [hρ6, setR38_ne (by decide)]; exact h5_26)
  obtain ⟨ρ7, hρ7⟩ : ∃ x, x = setR ρ6 13 (ρ6 13 + 1 * ρ6 19) := ⟨_, rfl⟩; rw [← hρ7] at s7
  have h6_19 : ρ6 19 = mulOutSize (ww + 1) (ww + 1) := by
    rw [hρ6, setR38_ne (by decide), hρ5, setR38_ne (by decide), hρ4, setR38_ne (by decide)]; exact h3_19
  have h7_13 : ρ7 13 = mpAccOut ww qPrev := by
    rw [hρ7, setR_same, h6_19, hρ6, setR_same, h5_17]
    have h5_13 : ρ5 13 = 0 := by
      rw [hρ5, setR38_ne (by decide), hρ4, setR38_ne (by decide), hρ3, setR38_ne (by decide),
          hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide)]; exact h13
    rw [h5_13]; unfold mpAccOut; omega
  have h7_14 : ρ7 14 = 0 := by
    rw [hρ7, setR38_ne (by decide), hρ6, setR38_ne (by decide), hρ5, setR38_ne (by decide),
        hρ4, setR38_ne (by decide), hρ3, setR38_ne (by decide), hρ2, setR38_ne (by decide),
        hρ1, setR38_ne (by decide)]; exact h14
  have h7_16 : ρ7 16 = ww + 1 := by
    rw [hρ7, setR38_ne (by decide), hρ6, setR38_ne (by decide), hρ5, setR38_ne (by decide)]; exact h4_16
  have h7_z20 : ZeroFrom 20 ρ7 := fun i hi => by
    rw [hρ7, setR38_ne (by omega), hρ6, setR38_ne (by omega), hρ5, setR38_ne (by omega),
        hρ4, setR38_ne (by omega), hρ3, setR38_ne (by omega), hρ2, setR38_ne (by omega), hρ1, setR38_ne (by omega)]
    exact hz i (by omega)
  have s8 := loadMpSqOut14_spec (m := m) (w := w) ww qPrev ρ7 pos h7_z20 h7_13 h7_14 h7_16 hsq_m
  obtain ⟨ρ8, hρ8⟩ : ∃ x, x = setR ρ7 14 (mpSqOut ww qPrev) := ⟨_, rfl⟩; rw [← hρ8] at s8
  have s9 := addCopies_spec (w := w) (19 : Fin 38) 17 26 (by decide) (by decide) (by decide) 2 ρ8 pos
    (by rw [hρ8, setR38_ne (by decide)]; exact h7_z20 26 (by decide))
  obtain ⟨ρ9, hρ9⟩ : ∃ x, x = setR ρ8 17 (ρ8 17 + 2 * ρ8 19) := ⟨_, rfl⟩; rw [← hρ9] at s9
  have s10 := addCopies_spec (w := w) (16 : Fin 38) 17 26 (by decide) (by decide) (by decide) 1 ρ9 pos
    (by rw [hρ9, setR38_ne (by decide), hρ8, setR38_ne (by decide)]; exact h7_z20 26 (by decide))
  obtain ⟨ρ10, hρ10⟩ : ∃ x, x = setR ρ9 17 (ρ9 17 + 1 * ρ9 16) := ⟨_, rfl⟩; rw [← hρ10] at s10
  have h8_19 : ρ8 19 = mulOutSize (ww + 1) (ww + 1) := by rw [hρ8, setR38_ne (by decide), hρ7, setR38_ne (by decide)]; exact h6_19
  have h9_16 : ρ9 16 = ww + 1 := by rw [hρ9, setR38_ne (by decide), hρ8, setR38_ne (by decide)]; exact h7_16
  have s11 := zeroReg_spec (w := w) (19 : Fin 38) (mulOutSize (ww + 1) (ww + 1)) ρ10 pos
    (by rw [hρ10, setR38_ne (by decide), hρ9, setR38_ne (by decide)]; exact h8_19)
  obtain ⟨ρ11, hρ11⟩ : ∃ x, x = setR ρ10 19 0 := ⟨_, rfl⟩; rw [← hρ11] at s11
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5
    (runs_seq s6 (runs_seq s7 (runs_seq s8 (runs_seq s9 (runs_seq s10 s11)))))))))
  simp only [List.nil_append] at hseq
  rw [h3_19, h4_16, h5_17, h6_19, h8_19, h9_16] at hseq
  refine ⟨ρ11,
    fun i hi => by
      rw [hρ11, setR38_ne (by omega), hρ10, setR38_ne (by omega), hρ9, setR38_ne (by omega),
          hρ8, setR38_ne (by omega), hρ7, setR38_ne (by omega), hρ6, setR38_ne (by omega),
          hρ5, setR38_ne (by omega), hρ4, setR38_ne (by omega), hρ3, setR38_ne (by omega),
          hρ2, setR38_ne (by omega), hρ1, setR38_ne (by omega)],
    fun i hi => by
      by_cases hi19 : i = 19
      · subst hi19; rw [hρ11, setR_same]
      · rw [hρ11, setR_other _ _ hi19, hρ10, setR38_ne (by omega), hρ9, setR38_ne (by omega),
            hρ8, setR38_ne (by omega), hρ7, setR38_ne (by omega), hρ6, setR38_ne (by omega),
            hρ5, setR38_ne (by omega), hρ4, setR38_ne (by omega), hρ3, setR_other _ _ hi19,
            hρ2, setR38_ne (by omega), hρ1, setR38_ne (by omega)]; exact hz i hi,
    by rw [hρ11, setR38_ne (by decide), hρ10, setR38_ne (by decide), hρ9, setR38_ne (by decide),
           hρ8, setR38_ne (by decide), hρ7, setR38_ne (by decide), hρ6, setR38_ne (by decide),
           hρ5, setR38_ne (by decide), hρ4, setR38_ne (by decide), hρ3, setR38_ne (by decide),
           hρ2, setR38_ne (by decide), hρ1, setR_same, h11]; omega,
    by rw [hρ11, setR38_ne (by decide), hρ10, setR38_ne (by decide), hρ9, setR38_ne (by decide),
           hρ8, setR38_ne (by decide), hρ7, setR38_ne (by decide), hρ6, setR38_ne (by decide),
           hρ5, setR38_ne (by decide), hρ4, setR38_ne (by decide), hρ3, setR38_ne (by decide),
           hρ2, setR_same, hρ1, setR38_ne (by decide), h12]; omega,
    by rw [hρ11, setR38_ne (by decide), hρ10, setR38_ne (by decide), hρ9, setR38_ne (by decide),
           hρ8, setR38_ne (by decide)]; exact h7_13,
    by rw [hρ11, setR38_ne (by decide), hρ10, setR38_ne (by decide), hρ9, setR38_ne (by decide), hρ8, setR_same],
    by rw [hρ11, setR38_ne (by decide), hρ10, setR38_ne (by decide), hρ9, setR38_ne (by decide),
           hρ8, setR38_ne (by decide), hρ7, setR38_ne (by decide), hρ6, setR38_ne (by decide),
           hρ5, setR38_ne (by decide), hρ4, setR38_ne (by decide), hρ3, setR38_ne (by decide),
           hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide)],
    by rw [hρ11, setR38_ne (by decide), hρ10, setR38_ne (by decide)]; exact h9_16,
    by rw [hρ11, setR38_ne (by decide), hρ10, setR_same, h9_16, hρ9, setR_same, h8_19]
       have h8_17 : ρ8 17 = qPrev := by
         rw [hρ8, setR38_ne (by decide), hρ7, setR38_ne (by decide), hρ6, setR38_ne (by decide)]; exact h5_17
       rw [h8_17]; omega,
    ?_⟩
  have hmul : (ww + 1) * (300 * m + 200) + (ww + 1) * (300 * m + 200) = (ww + 1) * (600 * m + 400) := by
    rw [← Nat.mul_add]; apply congrArg ((ww + 1) * ·); omega
  exact runs_mono (by omega) hseq

private def mpLoopRevClean : Stmt 37 :=
  .seq (zeroReg 13)
  (.seq (zeroReg 14)
        subMpStepSize17)

private theorem mpLoopRevClean_spec {m : Nat} {w : List OutSym}
    (ww qPrev : Nat) (ρ : Regs 37) (pos : Nat) (hz : ZeroFrom 18 ρ)
    (h13 : ρ 13 ≤ m) (h14 : ρ 14 ≤ m) (h16 : ρ 16 = ww + 1) (h17 : ρ 17 = qPrev + mpStepSize ww)
    (hqm : qPrev + mpStepSize ww ≤ m) :
    Runs w mpLoopRevClean ρ pos
      (setR (setR (setR ρ 13 0) 14 0) 17 qPrev) pos
      ((ww + 1) * (300 * m + 200) + 130 * m + 70) [] := by
  have s1 := zeroReg_spec (w := w) (13 : Fin 38) (ρ 13) ρ pos rfl
  set ρ1 := setR ρ 13 0
  have s2 := zeroReg_spec (w := w) (14 : Fin 38) (ρ 14) ρ1 pos (by simp [ρ1, setR_other])
  set ρ2 := setR ρ1 14 0
  have s3 := subMpStepSize17_spec (m := m) (w := w) ww ρ2 pos
    (fun i hi => by simp only [ρ2, ρ1]; rw [setR38_ne (by omega), setR38_ne (by omega)]; exact hz i (by omega))
    (by simp [ρ2, ρ1, setR_other, h16])
    (by simp [ρ2, ρ1, setR_other, h17])
    (by simp [ρ2, ρ1, setR_other, h17]; exact hqm)
  have hfin : setR ρ2 17 (ρ2 17 - mpStepSize ww) = setR (setR (setR ρ 13 0) 14 0) 17 qPrev := by
    have h2_17 : ρ2 17 = qPrev + mpStepSize ww := by simp [ρ2, ρ1, setR_other, h17]
    rw [h2_17, Nat.add_sub_cancel]
  rw [hfin] at s3
  have hseq := runs_seq s1 (runs_seq s2 s3)
  simp only [List.nil_append] at hseq
  exact runs_mono (by omega) hseq

/-- Reverse `mpLoopG` tail emitter: reverses `k` steps of `mpLoopG` starting after `q`. -/
def emitMpLoopRevTail : Stmt 37 :=
  .whileNZ 11 (.seq mpLoopRevPrep (.seq (shiftStmt 12 (emitMpStepRevAt 0 1 2 3 4 5)) mpLoopRevClean))

theorem emitMpLoopRevTail_spec {m : Nat} {w : List OutSym} :
    ∀ (k Eb ww q : Nat) (ρ : Regs 37) (pos : Nat),
      ZeroFrom 18 ρ → ρ 11 = k → ρ 12 = Eb + k → ρ 13 = 0 → ρ 14 = 0 →
      ρ 16 = ww + 1 → ρ 17 = q + k * mpStepSize ww →
      Eb + k ≤ m → ρ 15 + (ww + 1) ≤ m → q + (k + 1) * mpStepSize ww ≤ m →
      (Eb + k ≤ q + mpStepSize ww ∨ q + (k + 1) * mpStepSize ww ≤ Eb) →
      Out (ρ 15) (ww + 1) (q + mpStepSize ww) (k * mpStepSize ww) →
      ∃ ρ', (∀ i : Fin 38, i.val < 11 → ρ' i = ρ i) ∧ ZeroFrom 18 ρ' ∧
        ρ' 11 = 0 ∧ ρ' 12 = Eb ∧ ρ' 13 = 0 ∧ ρ' 14 = 0 ∧ ρ' 15 = ρ 15 ∧
        ρ' 16 = ww + 1 ∧ ρ' 17 = q ∧
        Runs w emitMpLoopRevTail ρ pos ρ' pos
          (k * ((ww + 1) * ((ww + 1) * (18624 * m + 3220) + 17376 * m + 9900) + 2350 * m + 1350) + 2)
          (encodeQuantumGates (compile m
            (mpLoopG Eb (ρ 15) ww k (mpAccOut ww q) (mpSqOut ww q) (q + mpStepSize ww)).reverse))
  | 0, Eb, ww, q, ρ, pos, hz, h11, h12, h13, h14, h16, h17, _, _, _, _, _ => by
    refine ⟨ρ, fun _ _ => rfl, hz, h11, by omega, h13, h14, rfl, h16, by simp [h17], ?_⟩
    simp only [mpLoopG, List.reverse_nil, compile, List.flatMap_nil, encodeQuantumGates, List.flatMap_nil]
    exact ⟨2, by omega, Exec.whileZ h11⟩
  | k + 1, Eb, ww, q, ρ, pos, hz, h11, h12, h13, h14, h16, h17, hEm, hNbm, hqm, hEQ, hNbQ => by
    have hk1 : (k + 1) * mpStepSize ww = k * mpStepSize ww + mpStepSize ww := by rw [Nat.add_mul, Nat.one_mul]
    have hk2 : (k + 1 + 1) * mpStepSize ww = (k + 1) * mpStepSize ww + mpStepSize ww := by rw [Nat.add_mul, Nat.one_mul]
    let qPrev := q + k * mpStepSize ww
    have h17' : ρ 17 = qPrev + mpStepSize ww := by rw [h17, hk1, Nat.add_assoc]
    have hprep := mpLoopRevPrep_spec (m := m) (w := w) k Eb ww qPrev ρ pos hz h11 h12 h13 h14 h16 h17' (by omega)
    obtain ⟨ρ1, h1_lo, hz1, h1_11, h1_12, h1_13, h1_14, h1_15, h1_16, h1_17, sPrep⟩ := hprep
    have hacc_loc : mpAccOut ww qPrev + (ww + 1) ≤ qPrev + mpStepSize ww := by unfold mpAccOut mpStepSize; omega
    have hsq_loc : mpSqOut ww qPrev + (ww + 1) ≤ qPrev + mpStepSize ww := by
      have := mulOutRes_loc (ww + 1) (ww + 1) (qPrev + mulOutSize (ww + 1) (ww + 1) + (ww + 1))
      unfold mpSqOut mpStepSize; omega
    let σ1 : Regs 25 := fun i => ρ1 (shiftReg 12 25 i)
    have hσ1_z : ZeroFrom 6 σ1 := fun i hi => hz1 ⟨12 + i.val, by omega⟩ (by dsimp; omega)
    have hstep' := emitMpStepRevAt_spec (m := m) (w := w) 0 1 2 3 4 5
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      σ1 pos hσ1_z (by show 1 ≤ ρ1 16; omega)
      (by show ρ1 12 < m; omega) (by show ρ1 13 + ρ1 16 ≤ m; omega)
      (by show ρ1 14 + ρ1 16 ≤ m; omega) (by show ρ1 15 + ρ1 16 ≤ m; omega)
      (by show ρ1 17 + mpStepSize (ρ1 16 - 1) ≤ m; rw [h1_16, Nat.add_sub_cancel, h1_17]; omega)
      (by show ρ1 12 < ρ1 17 ∨ ρ1 17 + mpStepSize (ρ1 16 - 1) ≤ ρ1 12; rw [h1_16, Nat.add_sub_cancel, h1_12, h1_17]; omega)
      (by show Out (ρ1 13) (ρ1 16) (ρ1 17) (mpStepSize (ρ1 16 - 1)); rw [h1_16, Nat.add_sub_cancel, h1_13, h1_17]; unfold Out; left; omega)
      (by show Out (ρ1 14) (ρ1 16) (ρ1 17) (mpStepSize (ρ1 16 - 1)); rw [h1_16, Nat.add_sub_cancel, h1_14, h1_17]; unfold Out; left; omega)
      (by show Out (ρ1 15) (ρ1 16) (ρ1 17) (mpStepSize (ρ1 16 - 1)); rw [h1_16, Nat.add_sub_cancel, h1_15, h1_17]; unfold Out at hNbQ ⊢; omega)
    have hσ1_eq : σ1 0 = Eb + k ∧ σ1 1 = mpAccOut ww qPrev ∧ σ1 2 = mpSqOut ww qPrev ∧
        σ1 3 = ρ 15 ∧ σ1 4 = ww + 1 ∧ σ1 5 = qPrev + mpStepSize ww :=
      ⟨h1_12, h1_13, h1_14, h1_15, h1_16, h1_17⟩
    rw [hσ1_eq.1, hσ1_eq.2.1, hσ1_eq.2.2.1, hσ1_eq.2.2.2.1, hσ1_eq.2.2.2.2.1, hσ1_eq.2.2.2.2.2, Nat.add_sub_cancel] at hstep'
    have sStep := runs_shiftStmt_self (d := 12) hstep' ρ1 (fun _ => rfl)
    have sClean := mpLoopRevClean_spec (m := m) (w := w) ww qPrev ρ1 pos hz1 (by omega) (by omega) h1_16 h1_17 (by omega)
    set ρ2 := setR (setR (setR ρ1 13 0) 14 0) 17 qPrev
    have hbody := runs_seq sPrep (runs_seq sStep sClean)
    simp only [List.nil_append, List.append_nil] at hbody
    have h2_lo : ∀ i : Fin 38, i.val < 11 → ρ2 i = ρ i := fun i hi => by
      simp only [ρ2]; rw [setR38_ne (by omega), setR38_ne (by omega), setR38_ne (by omega)]; exact h1_lo i hi
    have hz2 : ZeroFrom 18 ρ2 := fun i hi => by
      simp only [ρ2]; rw [setR38_ne (by omega), setR38_ne (by omega), setR38_ne (by omega)]; exact hz1 i hi
    have h2_15 : ρ2 15 = ρ 15 := by simp [ρ2, setR_other, h1_15]
    have hrec := emitMpLoopRevTail_spec (m := m) (w := w) k Eb ww q ρ2 pos hz2
      (by simp [ρ2, setR_other, h1_11]) (by simp [ρ2, setR_other, h1_12])
      (by simp [ρ2, setR_other, setR_same]) (by simp [ρ2, setR_other, setR_same])
      (by simp [ρ2, setR_other, h1_16]) (by simp [ρ2, setR_same]; rfl)
      (by omega) (by rw [h2_15]; exact hNbm) (by omega) (by omega)
      (by rw [h2_15]; unfold Out at hNbQ ⊢; omega)
    obtain ⟨ρ3, h3_lo, hz3, h3_11, h3_12, h3_13, h3_14, h3_15, h3_16, h3_17, sRec⟩ := hrec
    rw [h2_15] at sRec h3_15
    rcases hbody with ⟨n1, hn1, e1⟩
    rcases sRec with ⟨n2, hn2, e2⟩
    refine ⟨ρ3, fun i hi => (h3_lo i hi).trans (h2_lo i hi), hz3, h3_11, h3_12, h3_13, h3_14, h3_15, h3_16, h3_17, ?_⟩
    have hsnoc : ∀ (j Eb' q' : Nat),
        mpLoopG Eb' (ρ 15) ww (j + 1) (mpAccOut ww q') (mpSqOut ww q') (q' + mpStepSize ww) =
        mpLoopG Eb' (ρ 15) ww j (mpAccOut ww q') (mpSqOut ww q') (q' + mpStepSize ww) ++
        mpStepG (Eb' + j) (mpAccOut ww (q' + j * mpStepSize ww)) (mpSqOut ww (q' + j * mpStepSize ww))
          (ρ 15) ww ((q' + j * mpStepSize ww) + mpStepSize ww) := by
      intro j
      induction j with
      | zero => intro Eb' q'; simp [mpLoopG]
      | succ j ih =>
        intro Eb' q'
        have hstep_eq : mpLoopG Eb' (ρ 15) ww (j + 1 + 1) (mpAccOut ww q') (mpSqOut ww q') (q' + mpStepSize ww) =
            mpStepG Eb' (mpAccOut ww q') (mpSqOut ww q') (ρ 15) ww (q' + mpStepSize ww) ++
            mpLoopG (Eb' + 1) (ρ 15) ww (j + 1) (mpAccOut ww (q' + mpStepSize ww))
              (mpSqOut ww (q' + mpStepSize ww)) ((q' + mpStepSize ww) + mpStepSize ww) := rfl
        have hstep_j : mpLoopG Eb' (ρ 15) ww (j + 1) (mpAccOut ww q') (mpSqOut ww q') (q' + mpStepSize ww) =
            mpStepG Eb' (mpAccOut ww q') (mpSqOut ww q') (ρ 15) ww (q' + mpStepSize ww) ++
            mpLoopG (Eb' + 1) (ρ 15) ww j (mpAccOut ww (q' + mpStepSize ww))
              (mpSqOut ww (q' + mpStepSize ww)) ((q' + mpStepSize ww) + mpStepSize ww) := rfl
        rw [hstep_eq, ih (Eb' + 1) (q' + mpStepSize ww), ← List.append_assoc, ← hstep_j]
        have ha1 : Eb' + 1 + j = Eb' + (j + 1) := by omega
        have ha2 : q' + mpStepSize ww + j * mpStepSize ww = q' + (j + 1) * mpStepSize ww := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        rw [ha1, ha2]
    have hout :
        encodeQuantumGates (compile m
          (mpStepG (Eb + k) (mpAccOut ww qPrev) (mpSqOut ww qPrev) (ρ 15) ww (qPrev + mpStepSize ww)).reverse) ++
        encodeQuantumGates (compile m
          (mpLoopG Eb (ρ 15) ww k (mpAccOut ww q) (mpSqOut ww q) (q + mpStepSize ww)).reverse) =
        encodeQuantumGates (compile m
          (mpLoopG Eb (ρ 15) ww (k + 1) (mpAccOut ww q) (mpSqOut ww q) (q + mpStepSize ww)).reverse) := by
      rw [hsnoc k Eb q, List.reverse_append, encodeQuantumGates_compile_append]
    refine ⟨n1 + n2 + 4, ?_, ?_⟩
    · have hadd : (ww + 1) * (600 * m + 400) +
          ((ww + 1) * ((ww + 1) * (18624 * m + 3220) + 16476 * m + 9300) + (ww + 1) * (300 * m + 200)) =
          (ww + 1) * ((ww + 1) * (18624 * m + 3220) + 17376 * m + 9900) := by
        rw [← Nat.mul_add, ← Nat.mul_add]; apply congrArg ((ww + 1) * ·); omega
      set B := (ww + 1) * ((ww + 1) * (18624 * m + 3220) + 17376 * m + 9900) + 2350 * m + 1350
      have hkB : (k + 1) * B = B + k * B := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      have h1 : n1 + 4 ≤ B := by
        have hlin : ∀ X Y Z : Nat, X + (Y + Z) = (ww + 1) * ((ww + 1) * (18624 * m + 3220) + 17376 * m + 9900) →
            X + 410 * m + 260 + (Y + 1800 * m + 1000 + (Z + 130 * m + 70)) + 4 ≤ B := by
          intro X Y Z hXYZ; dsimp only [B]; omega
        exact Nat.le_trans (Nat.add_le_add_right hn1 4) (hlin _ _ _ hadd)
      omega
    · rw [← hout]; exact Exec.whileS (by omega) e1 e2

/-! ## 4. State-preserving `modPowCleanG` and `(modPowCleanG).reverse` (`Stmt 37`, Tier 0 = `0..10`, `ZeroFrom 11`) -/

private def emitMpFwdPart (rAb rEb rNb rW1 rM rP : Fin 38) : Stmt 37 :=
  .seq (addCopies rP 17 26 1)
  (.seq (shiftStmt 12 (emitXOff 5 0))
  (.seq (addCopies rAb 13 26 1)
  (.seq (addCopies rW1 16 26 1)
  (.seq (shiftStmt 12 (emitCopyLin 1 5 4 0 0 1 0))
  (.seq (zeroReg 13)
  (.seq (addCopies rM 11 26 1)
  (.seq (addCopies rEb 12 26 1)
  (.seq (addCopies rP 13 26 1)
  (.seq (addCopies rP 14 26 1)
  (.seq (addCopies rW1 14 26 1)
  (.seq (addCopies rNb 15 26 1)
  (.seq (addCopies rW1 17 26 2)
        emitMpLoopFwd))))))))))))

private theorem emitMpFwdPart_spec {m : Nat} {w : List OutSym}
    (rAb rEb rNb rW1 rM rP : Fin 38)
    (hAb : rAb.val < 11) (hEb : rEb.val < 11) (hNb : rNb.val < 11)
    (hW1 : rW1.val < 11) (hM : rM.val < 11) (hP : rP.val < 11)
    (ww : Nat) (ρ : Regs 37) (pos : Nat) (hz : ZeroFrom 11 ρ)
    (hW1eq : ρ rW1 = ww + 1)
    (hAbm : ρ rAb + (ww + 1) ≤ m) (hEbm : ρ rEb + ρ rM ≤ m) (hNbm : ρ rNb + (ww + 1) ≤ m)
    (hPm : ρ rP + mpSize ww (ρ rM) ≤ m) (_hMm : ρ rM ≤ m)
    (hAbP : Out (ρ rAb) (ww + 1) (ρ rP) (mpSize ww (ρ rM)))
    (hEbP : Out (ρ rEb) (ρ rM) (ρ rP) (mpSize ww (ρ rM)))
    (hNbP : Out (ρ rNb) (ww + 1) (ρ rP) (mpSize ww (ρ rM))) :
    ∃ ρ', (∀ i : Fin 38, i.val < 11 → ρ' i = ρ i) ∧ ZeroFrom 18 ρ' ∧
      ρ' 11 = 0 ∧ ρ' 12 = ρ rEb + ρ rM ∧ ρ' 13 = mpRes ww (ρ rM) (ρ rP) ∧
      ρ' 14 ≤ m ∧ ρ' 15 = ρ rNb ∧ ρ' 16 = ww + 1 ∧ ρ' 17 = ρ rP + mpSize ww (ρ rM) ∧
      Runs w (emitMpFwdPart rAb rEb rNb rW1 rM rP) ρ pos ρ' pos
        (ρ rM * ((ww + 1) * ((ww + 1) * (18624 * m + 3112) + 15976 * m + 8872) + 1600 * m + 1000) +
          (ww + 1) * (192 * m + 27) + 400 * m + 250)
        (encodeQuantumGates (compile m (mpFwdG (ρ rAb) (ρ rEb) (ρ rNb) ww (ρ rM) (ρ rP)))) := by
  have hmps : mpSize ww (ρ rM) = 2 * (ww + 1) + ρ rM * mpStepSize ww := rfl
  have s1 := addCopies_spec (w := w) rP 17 26 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide) 1 ρ pos (hz 26 (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 17 (ρ 17 + 1 * ρ rP) := ⟨_, rfl⟩; rw [← hρ1] at s1
  let σ1 : Regs 25 := fun i => ρ1 (shiftReg 12 25 i)
  have hσ1_z : ZeroFrom 14 σ1 := fun i hi => by
    simp only [σ1, shiftReg]; rw [hρ1, setR38_ne (by dsimp; omega)]; exact hz ⟨12 + i.val, by omega⟩ (by dsimp; omega)
  have hσ1_5 : σ1 5 = ρ rP := by show ρ1 17 = ρ rP; rw [hρ1, setR_same, hz 17 (by decide)]; omega
  have s2' := emitXOff_spec (m := m) (w := w) 5 (by decide) 0 σ1 pos hσ1_z (by rw [hσ1_5]; omega)
  rw [hσ1_5] at s2'; simp only [Nat.add_zero] at s2'
  have s2 := runs_shiftStmt_self (d := 12) s2' ρ1 (fun _ => rfl)
  have s3 := addCopies_spec (w := w) rAb 13 26 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide) 1 ρ1 pos
    (by rw [hρ1, setR38_ne (by decide)]; exact hz 26 (by decide))
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ1 13 (ρ1 13 + 1 * ρ1 rAb) := ⟨_, rfl⟩; rw [← hρ3] at s3
  have s4 := addCopies_spec (w := w) rW1 16 26 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide) 1 ρ3 pos
    (by rw [hρ3, setR38_ne (by decide), hρ1, setR38_ne (by decide)]; exact hz 26 (by decide))
  obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 16 (ρ3 16 + 1 * ρ3 rW1) := ⟨_, rfl⟩; rw [← hρ4] at s4
  let σ4 : Regs 25 := fun i => ρ4 (shiftReg 12 25 i)
  have hσ4_z : ZeroFrom 14 σ4 := fun i hi => by
    simp only [σ4, shiftReg]; rw [hρ4, setR38_ne (by dsimp; omega), hρ3, setR38_ne (by dsimp; omega), hρ1, setR38_ne (by dsimp; omega)]
    exact hz ⟨12 + i.val, by omega⟩ (by dsimp; omega)
  have hσ4_1 : σ4 1 = ρ rAb := by
    show ρ4 13 = ρ rAb; rw [hρ4, setR38_ne (by decide), hρ3, setR_same, hρ1, setR38_ne (by decide), setR38_ne (by omega), hz 13 (by decide)]; omega
  have hσ4_4 : σ4 4 = ww + 1 := by
    show ρ4 16 = ww + 1; rw [hρ4, setR_same, hρ3, setR38_ne (by decide), setR38_ne (by omega), hρ1, setR38_ne (by decide), setR38_ne (by omega), hz 16 (by decide), hW1eq]; omega
  have hσ4_5 : σ4 5 = ρ rP := by show ρ4 17 = ρ rP; rw [hρ4, setR38_ne (by decide), hρ3, setR38_ne (by decide)]; exact hσ1_5
  have s5' := emitCopyLin_spec (m := m) (w := w) 1 5 4 (by decide) (by decide) (by decide) 0 0 1 0
    σ4 pos hσ4_z
    (by rw [hσ4_1, hσ4_4]; simp only [Nat.zero_mul, Nat.add_zero]; exact hAbm)
    (by rw [hσ4_5, hσ4_4]; simp only [Nat.one_mul, Nat.add_zero]; omega)
    (by rw [hσ4_1, hσ4_5, hσ4_4]; simp only [Nat.zero_mul, Nat.one_mul, Nat.add_zero]; unfold Out at hAbP; omega)
  simp only [Nat.zero_mul, Nat.one_mul, Nat.add_zero] at s5'
  rw [hσ4_1, hσ4_5, hσ4_4] at s5'
  have s5 := runs_shiftStmt_self (d := 12) s5' ρ4 (fun _ => rfl)
  have s6 := zeroReg_spec (w := w) (13 : Fin 38) (ρ rAb) ρ4 pos hσ4_1
  obtain ⟨ρ6, hρ6⟩ : ∃ x, x = setR ρ4 13 0 := ⟨_, rfl⟩; rw [← hρ6] at s6
  have h6_lo : ∀ i : Fin 38, i.val < 11 → ρ6 i = ρ i := fun i hi => by
    rw [hρ6, setR38_ne (by omega), hρ4, setR38_ne (by omega), hρ3, setR38_ne (by omega), hρ1, setR38_ne (by omega)]
  have h6_26 : ρ6 26 = 0 := by
    rw [hρ6, setR38_ne (by decide), hρ4, setR38_ne (by decide), hρ3, setR38_ne (by decide), hρ1, setR38_ne (by decide)]; exact hz 26 (by decide)
  have s7 := addCopies_spec (w := w) rM 11 26 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide) 1 ρ6 pos h6_26
  obtain ⟨ρ7, hρ7⟩ : ∃ x, x = setR ρ6 11 (ρ6 11 + 1 * ρ6 rM) := ⟨_, rfl⟩; rw [← hρ7] at s7
  have s8 := addCopies_spec (w := w) rEb 12 26 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide) 1 ρ7 pos
    (by rw [hρ7, setR38_ne (by decide)]; exact h6_26)
  obtain ⟨ρ8, hρ8⟩ : ∃ x, x = setR ρ7 12 (ρ7 12 + 1 * ρ7 rEb) := ⟨_, rfl⟩; rw [← hρ8] at s8
  have s9 := addCopies_spec (w := w) rP 13 26 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide) 1 ρ8 pos
    (by rw [hρ8, setR38_ne (by decide), hρ7, setR38_ne (by decide)]; exact h6_26)
  obtain ⟨ρ9, hρ9⟩ : ∃ x, x = setR ρ8 13 (ρ8 13 + 1 * ρ8 rP) := ⟨_, rfl⟩; rw [← hρ9] at s9
  have s10 := addCopies_spec (w := w) rP 14 26 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide) 1 ρ9 pos
    (by rw [hρ9, setR38_ne (by decide), hρ8, setR38_ne (by decide), hρ7, setR38_ne (by decide)]; exact h6_26)
  obtain ⟨ρ10, hρ10⟩ : ∃ x, x = setR ρ9 14 (ρ9 14 + 1 * ρ9 rP) := ⟨_, rfl⟩; rw [← hρ10] at s10
  have s11 := addCopies_spec (w := w) rW1 14 26 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide) 1 ρ10 pos
    (by rw [hρ10, setR38_ne (by decide), hρ9, setR38_ne (by decide), hρ8, setR38_ne (by decide), hρ7, setR38_ne (by decide)]; exact h6_26)
  obtain ⟨ρ11, hρ11⟩ : ∃ x, x = setR ρ10 14 (ρ10 14 + 1 * ρ10 rW1) := ⟨_, rfl⟩; rw [← hρ11] at s11
  have s12 := addCopies_spec (w := w) rNb 15 26 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide) 1 ρ11 pos
    (by rw [hρ11, setR38_ne (by decide), hρ10, setR38_ne (by decide), hρ9, setR38_ne (by decide), hρ8, setR38_ne (by decide), hρ7, setR38_ne (by decide)]; exact h6_26)
  obtain ⟨ρ12, hρ12⟩ : ∃ x, x = setR ρ11 15 (ρ11 15 + 1 * ρ11 rNb) := ⟨_, rfl⟩; rw [← hρ12] at s12
  have s13 := addCopies_spec (w := w) rW1 17 26 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide) 2 ρ12 pos
    (by rw [hρ12, setR38_ne (by decide), hρ11, setR38_ne (by decide), hρ10, setR38_ne (by decide), hρ9, setR38_ne (by decide), hρ8, setR38_ne (by decide), hρ7, setR38_ne (by decide)]; exact h6_26)
  obtain ⟨ρ13, hρ13⟩ : ∃ x, x = setR ρ12 17 (ρ12 17 + 2 * ρ12 rW1) := ⟨_, rfl⟩; rw [← hρ13] at s13
  have h13_lo : ∀ i : Fin 38, i.val < 11 → ρ13 i = ρ i := fun i hi => by
    rw [hρ13, setR38_ne (by omega), hρ12, setR38_ne (by omega), hρ11, setR38_ne (by omega),
        hρ10, setR38_ne (by omega), hρ9, setR38_ne (by omega), hρ8, setR38_ne (by omega), hρ7, setR38_ne (by omega)]; exact h6_lo i hi
  have h13_z18 : ZeroFrom 18 ρ13 := fun i hi => by
    rw [hρ13, setR38_ne (by omega), hρ12, setR38_ne (by omega), hρ11, setR38_ne (by omega),
        hρ10, setR38_ne (by omega), hρ9, setR38_ne (by omega), hρ8, setR38_ne (by omega), hρ7, setR38_ne (by omega),
        hρ6, setR38_ne (by omega), hρ4, setR38_ne (by omega), hρ3, setR38_ne (by omega), hρ1, setR38_ne (by omega)]
    exact hz i (by omega)
  have h13_11 : ρ13 11 = ρ rM := by
    rw [hρ13, setR38_ne (by decide), hρ12, setR38_ne (by decide), hρ11, setR38_ne (by decide),
        hρ10, setR38_ne (by decide), hρ9, setR38_ne (by decide), hρ8, setR38_ne (by decide),
        hρ7, setR_same, h6_lo rM hM, hρ6, setR38_ne (by decide), hρ4, setR38_ne (by decide),
        hρ3, setR38_ne (by decide), hρ1, setR38_ne (by decide), hz 11 (by decide)]; omega
  have h13_12 : ρ13 12 = ρ rEb := by
    rw [hρ13, setR38_ne (by decide), hρ12, setR38_ne (by decide), hρ11, setR38_ne (by decide),
        hρ10, setR38_ne (by decide), hρ9, setR38_ne (by decide), hρ8, setR_same,
        hρ7, setR38_ne (by decide), setR38_ne (by omega), h6_lo rEb hEb, hρ6, setR38_ne (by decide),
        hρ4, setR38_ne (by decide), hρ3, setR38_ne (by decide), hρ1, setR38_ne (by decide), hz 12 (by decide)]; omega
  have h13_13 : ρ13 13 = ρ rP := by
    rw [hρ13, setR38_ne (by decide), hρ12, setR38_ne (by decide), hρ11, setR38_ne (by decide),
        hρ10, setR38_ne (by decide), hρ9, setR_same, hρ8, setR38_ne (by decide), setR38_ne (by omega),
        hρ7, setR38_ne (by decide), setR38_ne (by omega), h6_lo rP hP, hρ6, setR_same]; omega
  have h13_14 : ρ13 14 = ρ rP + (ww + 1) := by
    have h10_W1 : ρ10 rW1 = ww + 1 := by
      rw [hρ10, setR38_ne (by omega), hρ9, setR38_ne (by omega), hρ8, setR38_ne (by omega), hρ7, setR38_ne (by omega), h6_lo rW1 hW1, hW1eq]
    have h9_P : ρ9 rP = ρ rP := by
      rw [hρ9, setR38_ne (by omega), hρ8, setR38_ne (by omega), hρ7, setR38_ne (by omega), h6_lo rP hP]
    have h9_14 : ρ9 14 = 0 := by
      rw [hρ9, setR38_ne (by decide), hρ8, setR38_ne (by decide), hρ7, setR38_ne (by decide),
          hρ6, setR38_ne (by decide), hρ4, setR38_ne (by decide), hρ3, setR38_ne (by decide),
          hρ1, setR38_ne (by decide)]; exact hz 14 (by decide)
    rw [hρ13, setR38_ne (by decide), hρ12, setR38_ne (by decide), hρ11, setR_same, h10_W1, hρ10, setR_same, h9_14, h9_P]; omega
  have h13_15 : ρ13 15 = ρ rNb := by
    have h11_Nb : ρ11 rNb = ρ rNb := by
      rw [hρ11, setR38_ne (by omega), hρ10, setR38_ne (by omega), hρ9, setR38_ne (by omega),
          hρ8, setR38_ne (by omega), hρ7, setR38_ne (by omega), h6_lo rNb hNb]
    have h11_15 : ρ11 15 = 0 := by
      rw [hρ11, setR38_ne (by decide), hρ10, setR38_ne (by decide), hρ9, setR38_ne (by decide),
          hρ8, setR38_ne (by decide), hρ7, setR38_ne (by decide), hρ6, setR38_ne (by decide),
          hρ4, setR38_ne (by decide), hρ3, setR38_ne (by decide), hρ1, setR38_ne (by decide)]; exact hz 15 (by decide)
    rw [hρ13, setR38_ne (by decide), hρ12, setR_same, h11_15, h11_Nb]; omega
  have h13_16 : ρ13 16 = ww + 1 := by
    rw [hρ13, setR38_ne (by decide), hρ12, setR38_ne (by decide), hρ11, setR38_ne (by decide),
        hρ10, setR38_ne (by decide), hρ9, setR38_ne (by decide), hρ8, setR38_ne (by decide),
        hρ7, setR38_ne (by decide), hρ6, setR38_ne (by decide)]; exact hσ4_4
  have h13_17 : ρ13 17 = ρ rP + 2 * (ww + 1) := by
    have h12_W1 : ρ12 rW1 = ww + 1 := by
      rw [hρ12, setR38_ne (by omega), hρ11, setR38_ne (by omega), hρ10, setR38_ne (by omega),
          hρ9, setR38_ne (by omega), hρ8, setR38_ne (by omega), hρ7, setR38_ne (by omega), h6_lo rW1 hW1, hW1eq]
    have h12_17 : ρ12 17 = ρ rP := by
      rw [hρ12, setR38_ne (by decide), hρ11, setR38_ne (by decide), hρ10, setR38_ne (by decide),
          hρ9, setR38_ne (by decide), hρ8, setR38_ne (by decide), hρ7, setR38_ne (by decide),
          hρ6, setR38_ne (by decide)]; exact hσ4_5
    rw [hρ13, setR_same, h12_17, h12_W1]
  have s14_spec := emitMpLoopFwd_spec (m := m) (w := w) (ρ rM) (ρ rEb) (ρ rP) (ρ rP + (ww + 1)) ww
    (ρ rP + 2 * (ww + 1)) ρ13 pos h13_z18 h13_11 h13_12 h13_13 h13_14 h13_16 h13_17
    hEbm (by omega) (by omega) (by rw [h13_15]; exact hNbm) (by omega)
    (by unfold Out at hEbP; omega) (by unfold Out; left; omega) (by unfold Out; left; omega)
    (by rw [h13_15]; unfold Out at hNbP ⊢; omega)
  obtain ⟨ρ14, h14_lo, hz14, h14_11, h14_12, h14_13, h14_14, h14_15, h14_16, h14_17, s14⟩ := s14_spec
  rw [h13_15] at s14 h14_15
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6
    (runs_seq s7 (runs_seq s8 (runs_seq s9 (runs_seq s10 (runs_seq s11 (runs_seq s12 (runs_seq s13 s14))))))))))))
  simp only [List.nil_append] at hseq
  have hout :
      encodeQuantumGates (compile m [AG.x (ρ rP)]) ++
      (encodeQuantumGates (compile m (copyG (ρ rAb) (ρ rP + (ww + 1)) (ww + 1))) ++
       encodeQuantumGates (compile m (mpLoopG (ρ rEb) (ρ rNb) ww (ρ rM) (ρ rP) (ρ rP + (ww + 1)) (ρ rP + 2 * (ww + 1))))) =
      encodeQuantumGates (compile m (mpFwdG (ρ rAb) (ρ rEb) (ρ rNb) ww (ρ rM) (ρ rP))) := by
    unfold mpFwdG; simp only [encodeQuantumGates_compile_append, List.append_assoc]
  rw [hout] at hseq
  have h1_Ab : ρ1 rAb = ρ rAb := by rw [hρ1, setR38_ne (by omega)]
  have h3_W1 : ρ3 rW1 = ww + 1 := by rw [hρ3, setR38_ne (by omega), hρ1, setR38_ne (by omega), hW1eq]
  have h7_Eb : ρ7 rEb = ρ rEb := by rw [hρ7, setR38_ne (by omega), h6_lo rEb hEb]
  have h8_P : ρ8 rP = ρ rP := by rw [hρ8, setR38_ne (by omega), hρ7, setR38_ne (by omega), h6_lo rP hP]
  have h9_P : ρ9 rP = ρ rP := by rw [hρ9, setR38_ne (by omega), h8_P]
  have h10_W1 : ρ10 rW1 = ww + 1 := by
    rw [hρ10, setR38_ne (by omega), hρ9, setR38_ne (by omega), hρ8, setR38_ne (by omega), hρ7, setR38_ne (by omega), h6_lo rW1 hW1, hW1eq]
  have h11_Nb : ρ11 rNb = ρ rNb := by
    rw [hρ11, setR38_ne (by omega), hρ10, setR38_ne (by omega), hρ9, setR38_ne (by omega),
        hρ8, setR38_ne (by omega), hρ7, setR38_ne (by omega), h6_lo rNb hNb]
  have h12_W1 : ρ12 rW1 = ww + 1 := by rw [hρ12, setR38_ne (by omega), hρ11, setR38_ne (by omega), h10_W1]
  rw [h1_Ab, h3_W1, h6_lo rM hM, h7_Eb, h8_P, h9_P, h10_W1, h11_Nb, h12_W1] at hseq
  refine ⟨ρ14, fun i hi => (h14_lo i hi).trans (h13_lo i hi), hz14, h14_11, h14_12, h14_13, h14_14, h14_15, h14_16,
    by rw [h14_17, hmps, Nat.add_assoc], ?_⟩
  exact runs_mono (by omega) hseq

/-- Nonzero branch of reverse `mpLoopG`: reverses tail `k = m - 1` steps, then step 0. -/
private def emitMpRevLoopNonzero (rW1 rM rP : Fin 38) : Stmt 37 :=
  .seq (zeroReg 13)
  (.seq (zeroReg 14)
  (.seq subMpStepSize17
  (.seq (addCopies rM 11 26 1)
  (.seq (.dec 11)
  (.seq emitMpLoopRevTail
  (.seq (.dec 12)
  (.seq (addCopies rP 13 26 1)
  (.seq (addCopies rP 14 26 1)
  (.seq (addCopies rW1 14 26 1)
        (shiftStmt 12 (emitMpStepRevAt 0 1 2 3 4 5)))))))))))

private theorem mpRevLoop_cost_le (k ww m : Nat) :
    k * ((ww + 1) * ((ww + 1) * (18624 * m + 3220) + 17376 * m + 9900) + 2350 * m + 1350) +
    ((ww + 1) * ((ww + 1) * (18624 * m + 3220) + 16476 * m + 9300) + 1800 * m + 1000) ≤
    (k + 1) * ((ww + 1) * ((ww + 1) * (18624 * m + 3220) + 17376 * m + 9900) + 2350 * m + 1350) := by
  set B := (ww + 1) * ((ww + 1) * (18624 * m + 3220) + 17376 * m + 9900) + 2350 * m + 1350
  have hstep : (ww + 1) * ((ww + 1) * (18624 * m + 3220) + 16476 * m + 9300) + 1800 * m + 1000 ≤ B := by
    have h1 : (ww + 1) * ((ww + 1) * (18624 * m + 3220) + 16476 * m + 9300) ≤
        (ww + 1) * ((ww + 1) * (18624 * m + 3220) + 17376 * m + 9900) :=
      Nat.mul_le_mul_left _ (by omega)
    dsimp only [B]; omega
  calc k * B + ((ww + 1) * ((ww + 1) * (18624 * m + 3220) + 16476 * m + 9300) + 1800 * m + 1000)
      ≤ k * B + B := Nat.add_le_add_left hstep _
    _ = (k + 1) * B := by rw [Nat.add_mul k 1 B, Nat.one_mul]

private theorem mpRevLoop_wrap (m A B C D r1 r2 r3 r4 r5 : Nat)
    (hAB : A + B ≤ C) (h1 : r1 ≤ m) (h2 : r2 ≤ m) (h3 : r3 ≤ m) (h4 : r4 ≤ m) (h5 : r5 ≤ m) :
    6 * r1 + 2 + (6 * r2 + 2 + (D + 110 * m + 60 +
    (1 * (16 * r3 + 10) + 1 + (2 + (A + 2 + (2 + (1 * (16 * r4 + 10) + 1 +
    (1 * (16 * r4 + 10) + 1 + (1 * (16 * r5 + 10) + 1 + B))))))))) + 4 ≤
    C + D + 220 * m + 130 := by omega

private theorem emitMpRevLoopPart_spec {m : Nat} {w : List OutSym}
    (rEb rNb rW1 rM rP : Fin 38) (hW1 : rW1.val < 11) (hM : rM.val < 11) (hP : rP.val < 11)
    (ww : Nat) (ρ ρ' : Regs 37) (pos : Nat) (hz' : ZeroFrom 18 ρ')
    (hlo : ∀ i : Fin 38, i.val < 11 → ρ' i = ρ i)
    (hW1eq : ρ rW1 = ww + 1)
    (h11 : ρ' 11 = 0) (h12 : ρ' 12 = ρ rEb + ρ rM) (h13 : ρ' 13 = mpRes ww (ρ rM) (ρ rP))
    (h14 : ρ' 14 ≤ m) (h15 : ρ' 15 = ρ rNb) (h16 : ρ' 16 = ww + 1)
    (h17 : ρ' 17 = ρ rP + mpSize ww (ρ rM))
    (hEbm : ρ rEb + ρ rM ≤ m) (hNbm : ρ rNb + (ww + 1) ≤ m)
    (hPm : ρ rP + mpSize ww (ρ rM) ≤ m) (hMm : ρ rM ≤ m)
    (hEbP : Out (ρ rEb) (ρ rM) (ρ rP) (mpSize ww (ρ rM)))
    (hNbP : Out (ρ rNb) (ww + 1) (ρ rP) (mpSize ww (ρ rM))) :
    ∃ ρF, (∀ i : Fin 38, i.val < 11 → ρF i = ρ i) ∧ ZeroFrom 18 ρF ∧
      ρF 11 = 0 ∧ ρF 12 ≤ m ∧ ρF 13 ≤ m ∧ ρF 14 ≤ m ∧ ρF 15 = ρ rNb ∧
      ρF 16 = ww + 1 ∧ ρF 17 ≤ m ∧
      Runs w (.ifZ rM .skip (emitMpRevLoopNonzero rW1 rM rP)) ρ' pos ρF pos
        (ρ rM * ((ww + 1) * ((ww + 1) * (18624 * m + 3220) + 17376 * m + 9900) + 2350 * m + 1350) +
          (ww + 1) * (300 * m + 200) + 220 * m + 130)
        (encodeQuantumGates (compile m
          (mpLoopG (ρ rEb) (ρ rNb) ww (ρ rM) (ρ rP) (ρ rP + (ww + 1)) (ρ rP + 2 * (ww + 1))).reverse)) := by
  cases hm : ρ rM with
  | zero =>
    have h13m : ρ' 13 ≤ m := by have := mpRes_loc ww 0 (ρ rP); rw [h13, hm]; rw [hm] at hPm; omega
    refine ⟨ρ', hlo, hz', h11, by omega, h13m, h14, h15, h16, by omega, ?_⟩
    simp only [mpLoopG, List.reverse_nil, compile, List.flatMap_nil, encodeQuantumGates, List.flatMap_nil]
    have hskip : Runs w .skip ρ' pos ρ' pos 0 [] := ⟨0, Nat.le_refl _, Exec.skip ρ' pos⟩
    exact runs_mono (by omega) (runs_ifZ_zero (e := emitMpRevLoopNonzero rW1 rM rP) (by rw [hlo rM hM, hm]) hskip)
  | succ k =>
    rw [hm] at h12 h13 h17 hEbm hPm hMm hEbP hNbP
    have hmps : mpSize ww (k + 1) = 2 * (ww + 1) + (k + 1) * mpStepSize ww := rfl
    have hk1 : (k + 1) * mpStepSize ww = k * mpStepSize ww + mpStepSize ww := by rw [Nat.add_mul, Nat.one_mul]
    have hres_le : mpRes ww (k + 1) (ρ rP) ≤ m := by have := mpRes_loc ww (k + 1) (ρ rP); omega
    have s1 := zeroReg_spec (w := w) (13 : Fin 38) (mpRes ww (k + 1) (ρ rP)) ρ' pos h13
    obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ' 13 0 := ⟨_, rfl⟩; rw [← hρ1] at s1
    have s2 := zeroReg_spec (w := w) (14 : Fin 38) (ρ' 14) ρ1 pos (by rw [hρ1, setR38_ne (by decide)])
    obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 14 0 := ⟨_, rfl⟩; rw [← hρ2] at s2
    have s3 := subMpStepSize17_spec (m := m) (w := w) ww ρ2 pos
      (fun i hi => by rw [hρ2, setR38_ne (by omega), hρ1, setR38_ne (by omega)]; exact hz' i (by omega))
      (by rw [hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide)]; exact h16)
      (by rw [hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide), h17, hmps, hk1]; omega)
      (by rw [hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide), h17]; exact hPm)
    obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 17 (ρ2 17 - mpStepSize ww) := ⟨_, rfl⟩; rw [← hρ3] at s3
    have h3_lo : ∀ i : Fin 38, i.val < 11 → ρ3 i = ρ i := fun i hi => by
      rw [hρ3, setR38_ne (by omega), hρ2, setR38_ne (by omega), hρ1, setR38_ne (by omega)]; exact hlo i hi
    have h3_26 : ρ3 26 = 0 := by
      rw [hρ3, setR38_ne (by decide), hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide)]; exact hz' 26 (by decide)
    have s4 := addCopies_spec (w := w) rM 11 26 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide) 1 ρ3 pos h3_26
    obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 11 (ρ3 11 + 1 * ρ3 rM) := ⟨_, rfl⟩; rw [← hρ4] at s4
    have s5 : Runs w (.dec (11 : Fin 38)) ρ4 pos (setR ρ4 11 (ρ4 11 - 1)) pos 2 [] := ⟨2, Nat.le_refl _, Exec.dec 11 ρ4 pos⟩
    obtain ⟨ρ5, hρ5⟩ : ∃ x, x = setR ρ4 11 (ρ4 11 - 1) := ⟨_, rfl⟩; rw [← hρ5] at s5
    have h5_lo : ∀ i : Fin 38, i.val < 11 → ρ5 i = ρ i := fun i hi => by
      rw [hρ5, setR38_ne (by omega), hρ4, setR38_ne (by omega)]; exact h3_lo i hi
    have h5_z18 : ZeroFrom 18 ρ5 := fun i hi => by
      rw [hρ5, setR38_ne (by omega), hρ4, setR38_ne (by omega), hρ3, setR38_ne (by omega),
          hρ2, setR38_ne (by omega), hρ1, setR38_ne (by omega)]; exact hz' i hi
    have h5_11 : ρ5 11 = k := by
      rw [hρ5, setR_same, hρ4, setR_same, h3_lo rM hM, hm, hρ3, setR38_ne (by decide),
          hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide), h11]; omega
    have h5_12 : ρ5 12 = (ρ rEb + 1) + k := by
      rw [hρ5, setR38_ne (by decide), hρ4, setR38_ne (by decide), hρ3, setR38_ne (by decide),
          hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide), h12]; omega
    have h5_13 : ρ5 13 = 0 := by
      rw [hρ5, setR38_ne (by decide), hρ4, setR38_ne (by decide), hρ3, setR38_ne (by decide),
          hρ2, setR38_ne (by decide), hρ1, setR_same]
    have h5_14 : ρ5 14 = 0 := by
      rw [hρ5, setR38_ne (by decide), hρ4, setR38_ne (by decide), hρ3, setR38_ne (by decide), hρ2, setR_same]
    have h5_15 : ρ5 15 = ρ rNb := by
      rw [hρ5, setR38_ne (by decide), hρ4, setR38_ne (by decide), hρ3, setR38_ne (by decide),
          hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide)]; exact h15
    have h5_16 : ρ5 16 = ww + 1 := by
      rw [hρ5, setR38_ne (by decide), hρ4, setR38_ne (by decide), hρ3, setR38_ne (by decide),
          hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide)]; exact h16
    have h5_17 : ρ5 17 = (ρ rP + 2 * (ww + 1)) + k * mpStepSize ww := by
      rw [hρ5, setR38_ne (by decide), hρ4, setR38_ne (by decide), hρ3, setR_same,
          hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide), h17, hmps, hk1]; omega
    have s6_spec := emitMpLoopRevTail_spec (m := m) (w := w) k (ρ rEb + 1) ww (ρ rP + 2 * (ww + 1))
      ρ5 pos h5_z18 h5_11 h5_12 h5_13 h5_14 h5_16 h5_17
      (by omega) (by rw [h5_15]; exact hNbm) (by omega)
      (by unfold Out at hEbP; omega)
      (by rw [h5_15]; unfold Out at hNbP ⊢; omega)
    obtain ⟨ρ6, h6_lo, hz6, h6_11, h6_12, h6_13, h6_14, h6_15, h6_16, h6_17, s6⟩ := s6_spec
    rw [h5_15] at s6 h6_15
    have h6_lo' : ∀ i : Fin 38, i.val < 11 → ρ6 i = ρ i := fun i hi => (h6_lo i hi).trans (h5_lo i hi)
    have s7 : Runs w (.dec (12 : Fin 38)) ρ6 pos (setR ρ6 12 (ρ6 12 - 1)) pos 2 [] := ⟨2, Nat.le_refl _, Exec.dec 12 ρ6 pos⟩
    obtain ⟨ρ7, hρ7⟩ : ∃ x, x = setR ρ6 12 (ρ6 12 - 1) := ⟨_, rfl⟩; rw [← hρ7] at s7
    have s8 := addCopies_spec (w := w) rP 13 26 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide) 1 ρ7 pos
      (by rw [hρ7, setR38_ne (by decide)]; exact hz6 26 (by decide))
    obtain ⟨ρ8, hρ8⟩ : ∃ x, x = setR ρ7 13 (ρ7 13 + 1 * ρ7 rP) := ⟨_, rfl⟩; rw [← hρ8] at s8
    have s9 := addCopies_spec (w := w) rP 14 26 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide) 1 ρ8 pos
      (by rw [hρ8, setR38_ne (by decide), hρ7, setR38_ne (by decide)]; exact hz6 26 (by decide))
    obtain ⟨ρ9, hρ9⟩ : ∃ x, x = setR ρ8 14 (ρ8 14 + 1 * ρ8 rP) := ⟨_, rfl⟩; rw [← hρ9] at s9
    have s10 := addCopies_spec (w := w) rW1 14 26 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide) 1 ρ9 pos
      (by rw [hρ9, setR38_ne (by decide), hρ8, setR38_ne (by decide), hρ7, setR38_ne (by decide)]; exact hz6 26 (by decide))
    obtain ⟨ρ10, hρ10⟩ : ∃ x, x = setR ρ9 14 (ρ9 14 + 1 * ρ9 rW1) := ⟨_, rfl⟩; rw [← hρ10] at s10
    have h10_lo : ∀ i : Fin 38, i.val < 11 → ρ10 i = ρ i := fun i hi => by
      rw [hρ10, setR38_ne (by omega), hρ9, setR38_ne (by omega), hρ8, setR38_ne (by omega), hρ7, setR38_ne (by omega)]; exact h6_lo' i hi
    have h10_z18 : ZeroFrom 18 ρ10 := fun i hi => by
      rw [hρ10, setR38_ne (by omega), hρ9, setR38_ne (by omega), hρ8, setR38_ne (by omega), hρ7, setR38_ne (by omega)]; exact hz6 i hi
    have h10_12 : ρ10 12 = ρ rEb := by
      rw [hρ10, setR38_ne (by decide), hρ9, setR38_ne (by decide), hρ8, setR38_ne (by decide), hρ7, setR_same, h6_12]; omega
    have h10_13 : ρ10 13 = ρ rP := by
      rw [hρ10, setR38_ne (by decide), hρ9, setR38_ne (by decide), hρ8, setR_same,
          hρ7, setR38_ne (by decide), setR38_ne (by omega), h6_13, h6_lo' rP hP]; omega
    have h10_14 : ρ10 14 = ρ rP + (ww + 1) := by
      have h9_W1 : ρ9 rW1 = ww + 1 := by
        rw [hρ9, setR38_ne (by omega), hρ8, setR38_ne (by omega), hρ7, setR38_ne (by omega), h6_lo' rW1 hW1, hW1eq]
      have h8_P : ρ8 rP = ρ rP := by rw [hρ8, setR38_ne (by omega), hρ7, setR38_ne (by omega), h6_lo' rP hP]
      have h8_14 : ρ8 14 = 0 := by rw [hρ8, setR38_ne (by decide), hρ7, setR38_ne (by decide)]; exact h6_14
      rw [hρ10, setR_same, h9_W1, hρ9, setR_same, h8_14, h8_P]; omega
    have h10_15 : ρ10 15 = ρ rNb := by
      rw [hρ10, setR38_ne (by decide), hρ9, setR38_ne (by decide), hρ8, setR38_ne (by decide), hρ7, setR38_ne (by decide)]; exact h6_15
    have h10_16 : ρ10 16 = ww + 1 := by
      rw [hρ10, setR38_ne (by decide), hρ9, setR38_ne (by decide), hρ8, setR38_ne (by decide), hρ7, setR38_ne (by decide)]; exact h6_16
    have h10_17 : ρ10 17 = ρ rP + 2 * (ww + 1) := by
      rw [hρ10, setR38_ne (by decide), hρ9, setR38_ne (by decide), hρ8, setR38_ne (by decide), hρ7, setR38_ne (by decide)]; exact h6_17
    let σ10 : Regs 25 := fun i => ρ10 (shiftReg 12 25 i)
    have hσ10_z : ZeroFrom 6 σ10 := fun i hi => h10_z18 ⟨12 + i.val, by omega⟩ (by dsimp; omega)
    have s11' := emitMpStepRevAt_spec (m := m) (w := w) 0 1 2 3 4 5
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      σ10 pos hσ10_z (by show 1 ≤ ρ10 16; omega)
      (by show ρ10 12 < m; omega) (by show ρ10 13 + ρ10 16 ≤ m; omega)
      (by show ρ10 14 + ρ10 16 ≤ m; omega) (by show ρ10 15 + ρ10 16 ≤ m; omega)
      (by show ρ10 17 + mpStepSize (ρ10 16 - 1) ≤ m; rw [h10_16, Nat.add_sub_cancel, h10_17]; omega)
      (by show ρ10 12 < ρ10 17 ∨ ρ10 17 + mpStepSize (ρ10 16 - 1) ≤ ρ10 12; rw [h10_16, Nat.add_sub_cancel, h10_12, h10_17]; unfold Out at hEbP; omega)
      (by show Out (ρ10 13) (ρ10 16) (ρ10 17) (mpStepSize (ρ10 16 - 1)); rw [h10_16, Nat.add_sub_cancel, h10_13, h10_17]; unfold Out; left; omega)
      (by show Out (ρ10 14) (ρ10 16) (ρ10 17) (mpStepSize (ρ10 16 - 1)); rw [h10_16, Nat.add_sub_cancel, h10_14, h10_17]; unfold Out; left; omega)
      (by show Out (ρ10 15) (ρ10 16) (ρ10 17) (mpStepSize (ρ10 16 - 1)); rw [h10_16, Nat.add_sub_cancel, h10_15, h10_17]; unfold Out at hNbP ⊢; omega)
    have hσ10_eq : σ10 0 = ρ rEb ∧ σ10 1 = ρ rP ∧ σ10 2 = ρ rP + (ww + 1) ∧
        σ10 3 = ρ rNb ∧ σ10 4 = ww + 1 ∧ σ10 5 = ρ rP + 2 * (ww + 1) :=
      ⟨h10_12, h10_13, h10_14, h10_15, h10_16, h10_17⟩
    rw [hσ10_eq.1, hσ10_eq.2.1, hσ10_eq.2.2.1, hσ10_eq.2.2.2.1, hσ10_eq.2.2.2.2.1, hσ10_eq.2.2.2.2.2, Nat.add_sub_cancel] at s11'
    have s11 := runs_shiftStmt_self (d := 12) s11' ρ10 (fun _ => rfl)
    have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5
      (runs_seq s6 (runs_seq s7 (runs_seq s8 (runs_seq s9 (runs_seq s10 s11)))))))))
    simp only [List.nil_append] at hseq
    have hout :
        encodeQuantumGates (compile m
          (mpLoopG (ρ rEb + 1) (ρ rNb) ww k (mpAccOut ww (ρ rP + 2 * (ww + 1)))
            (mpSqOut ww (ρ rP + 2 * (ww + 1))) ((ρ rP + 2 * (ww + 1)) + mpStepSize ww)).reverse) ++
        encodeQuantumGates (compile m
          (mpStepG (ρ rEb) (ρ rP) (ρ rP + (ww + 1)) (ρ rNb) ww (ρ rP + 2 * (ww + 1))).reverse) =
        encodeQuantumGates (compile m
          (mpLoopG (ρ rEb) (ρ rNb) ww (k + 1) (ρ rP) (ρ rP + (ww + 1)) (ρ rP + 2 * (ww + 1))).reverse) := by
      dsimp only [mpLoopG]; rw [List.reverse_append, encodeQuantumGates_compile_append]
    rw [hout] at hseq
    have hif := runs_ifZ_nz (t := .skip) (by rw [hlo rM hM, hm]; exact Nat.succ_ne_zero k) hseq
    have h7_P : ρ7 rP = ρ rP := by rw [hρ7, setR38_ne (by omega), h6_lo' rP hP]
    have h8_P : ρ8 rP = ρ rP := by rw [hρ8, setR38_ne (by omega), h7_P]
    have h9_W1 : ρ9 rW1 = ww + 1 := by
      rw [hρ9, setR38_ne (by omega), hρ8, setR38_ne (by omega), hρ7, setR38_ne (by omega), h6_lo' rW1 hW1, hW1eq]
    rw [h3_lo rM hM, hm, h7_P, h8_P, h9_W1] at hif
    refine ⟨ρ10, h10_lo, h10_z18,
      by rw [hρ10, setR38_ne (by decide), hρ9, setR38_ne (by decide), hρ8, setR38_ne (by decide), hρ7, setR38_ne (by decide)]; exact h6_11,
      by rw [h10_12]; exact Nat.le_trans (Nat.le_add_right _ _) hEbm,
      by rw [h10_13]; exact Nat.le_trans (Nat.le_add_right _ _) hPm,
      by rw [h10_14]; exact Nat.le_trans (Nat.add_le_add_left (by rw [hmps]; exact Nat.le_trans (Nat.le_mul_of_pos_left _ (by omega)) (Nat.le_add_right _ _)) _) hPm,
      h10_15, h10_16,
      by rw [h10_17]; exact Nat.le_trans (Nat.add_le_add_left (by rw [hmps]; exact Nat.le_add_right _ _) _) hPm, ?_⟩
    unfold emitMpRevLoopNonzero; refine runs_mono ?_ hif
    have hmain := mpRevLoop_cost_le k ww m
    exact mpRevLoop_wrap m _ _ _ _ _ _ _ _ _ hmain hres_le h14 hMm (Nat.le_trans (Nat.le_add_right _ _) hPm)
      (Nat.le_trans (Nat.le_add_left _ _) hNbm)

private def emitMpRevPart (rAb rW1 rM rP : Fin 38) : Stmt 37 :=
  .seq (.ifZ rM .skip (emitMpRevLoopNonzero rW1 rM rP))
  (.seq (zeroReg 12)
  (.seq (zeroReg 13)
  (.seq (zeroReg 14)
  (.seq (zeroReg 17)
  (.seq (addCopies rAb 13 26 1)
  (.seq (addCopies rP 17 26 1)
  (.seq (shiftStmt 12 (emitCopyLinRev 1 5 4 0 0 1 0))
  (.seq (shiftStmt 12 (emitXOff 5 0))
  (.seq (zeroReg 13)
  (.seq (zeroReg 15)
  (.seq (zeroReg 16)
        (zeroReg 17))))))))))))

private theorem emitMpRevPart_spec {m : Nat} {w : List OutSym}
    (rAb rEb rNb rW1 rM rP : Fin 38)
    (hAb : rAb.val < 11) (hW1 : rW1.val < 11) (hM : rM.val < 11) (hP : rP.val < 11)
    (ww : Nat) (ρ ρ' : Regs 37) (pos : Nat) (hz : ZeroFrom 11 ρ) (hz' : ZeroFrom 18 ρ')
    (hlo : ∀ i : Fin 38, i.val < 11 → ρ' i = ρ i)
    (hW1eq : ρ rW1 = ww + 1)
    (h11 : ρ' 11 = 0) (h12 : ρ' 12 = ρ rEb + ρ rM) (h13 : ρ' 13 = mpRes ww (ρ rM) (ρ rP))
    (h14 : ρ' 14 ≤ m) (h15 : ρ' 15 = ρ rNb) (h16 : ρ' 16 = ww + 1)
    (h17 : ρ' 17 = ρ rP + mpSize ww (ρ rM))
    (hAbm : ρ rAb + (ww + 1) ≤ m) (hEbm : ρ rEb + ρ rM ≤ m) (hNbm : ρ rNb + (ww + 1) ≤ m)
    (hPm : ρ rP + mpSize ww (ρ rM) ≤ m) (hMm : ρ rM ≤ m)
    (hAbP : Out (ρ rAb) (ww + 1) (ρ rP) (mpSize ww (ρ rM)))
    (hEbP : Out (ρ rEb) (ρ rM) (ρ rP) (mpSize ww (ρ rM)))
    (hNbP : Out (ρ rNb) (ww + 1) (ρ rP) (mpSize ww (ρ rM))) :
    Runs w (emitMpRevPart rAb rW1 rM rP) ρ' pos ρ pos
      (ρ rM * ((ww + 1) * ((ww + 1) * (18624 * m + 3220) + 17376 * m + 9900) + 2350 * m + 1350) +
        (ww + 1) * (492 * m + 240) + 640 * m + 380)
      (encodeQuantumGates (compile m (mpFwdG (ρ rAb) (ρ rEb) (ρ rNb) ww (ρ rM) (ρ rP)).reverse)) := by
  have hmps : mpSize ww (ρ rM) = 2 * (ww + 1) + ρ rM * mpStepSize ww := rfl
  obtain ⟨ρF, hF_lo, hzF, hF_11, hF_12, hF_13, hF_14, hF_15, hF_16, hF_17, s1⟩ :=
    emitMpRevLoopPart_spec (m := m) (w := w) rEb rNb rW1 rM rP hW1 hM hP ww ρ ρ' pos hz' hlo
      hW1eq h11 h12 h13 h14 h15 h16 h17 hEbm hNbm hPm hMm hEbP hNbP
  have s2 := zeroReg_spec (w := w) (12 : Fin 38) (ρF 12) ρF pos rfl
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρF 12 0 := ⟨_, rfl⟩; rw [← hρ2] at s2
  have s3 := zeroReg_spec (w := w) (13 : Fin 38) (ρF 13) ρ2 pos (by rw [hρ2, setR38_ne (by decide)])
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 13 0 := ⟨_, rfl⟩; rw [← hρ3] at s3
  have s4 := zeroReg_spec (w := w) (14 : Fin 38) (ρF 14) ρ3 pos (by rw [hρ3, setR38_ne (by decide), hρ2, setR38_ne (by decide)])
  obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 14 0 := ⟨_, rfl⟩; rw [← hρ4] at s4
  have s5 := zeroReg_spec (w := w) (17 : Fin 38) (ρF 17) ρ4 pos
    (by rw [hρ4, setR38_ne (by decide), hρ3, setR38_ne (by decide), hρ2, setR38_ne (by decide)])
  obtain ⟨ρ5, hρ5⟩ : ∃ x, x = setR ρ4 17 0 := ⟨_, rfl⟩; rw [← hρ5] at s5
  have h5_lo : ∀ i : Fin 38, i.val < 11 → ρ5 i = ρ i := fun i hi => by
    rw [hρ5, setR38_ne (by omega), hρ4, setR38_ne (by omega), hρ3, setR38_ne (by omega), hρ2, setR38_ne (by omega)]; exact hF_lo i hi
  have h5_26 : ρ5 26 = 0 := by
    rw [hρ5, setR38_ne (by decide), hρ4, setR38_ne (by decide), hρ3, setR38_ne (by decide), hρ2, setR38_ne (by decide)]; exact hzF 26 (by decide)
  have s6 := addCopies_spec (w := w) rAb 13 26 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide) 1 ρ5 pos h5_26
  obtain ⟨ρ6, hρ6⟩ : ∃ x, x = setR ρ5 13 (ρ5 13 + 1 * ρ5 rAb) := ⟨_, rfl⟩; rw [← hρ6] at s6
  have s7 := addCopies_spec (w := w) rP 17 26 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide) 1 ρ6 pos
    (by rw [hρ6, setR38_ne (by decide)]; exact h5_26)
  obtain ⟨ρ7, hρ7⟩ : ∃ x, x = setR ρ6 17 (ρ6 17 + 1 * ρ6 rP) := ⟨_, rfl⟩; rw [← hρ7] at s7
  let σ7 : Regs 25 := fun i => ρ7 (shiftReg 12 25 i)
  have hσ7_z : ZeroFrom 14 σ7 := fun i hi => by
    simp only [σ7, shiftReg]
    rw [hρ7, setR38_ne (by dsimp; omega), hρ6, setR38_ne (by dsimp; omega),
        hρ5, setR38_ne (by dsimp; omega), hρ4, setR38_ne (by dsimp; omega),
        hρ3, setR38_ne (by dsimp; omega), hρ2, setR38_ne (by dsimp; omega)]
    exact hzF ⟨12 + i.val, by omega⟩ (by dsimp; omega)
  have hσ7_1 : σ7 1 = ρ rAb := by
    show ρ7 13 = ρ rAb; rw [hρ7, setR38_ne (by decide), hρ6, setR_same, h5_lo rAb hAb,
      hρ5, setR38_ne (by decide), hρ4, setR38_ne (by decide), hρ3, setR_same]; omega
  have hσ7_4 : σ7 4 = ww + 1 := by
    show ρ7 16 = ww + 1; rw [hρ7, setR38_ne (by decide), hρ6, setR38_ne (by decide),
      hρ5, setR38_ne (by decide), hρ4, setR38_ne (by decide), hρ3, setR38_ne (by decide), hρ2, setR38_ne (by decide)]; exact hF_16
  have hσ7_5 : σ7 5 = ρ rP := by
    show ρ7 17 = ρ rP; rw [hρ7, setR_same, hρ6, setR38_ne (by decide), setR38_ne (by omega), h5_lo rP hP, hρ5, setR_same]; omega
  have s8' := emitCopyLinRev_spec (m := m) (w := w) 1 5 4 (by decide) (by decide) (by decide) 0 0 1 0
    σ7 pos hσ7_z
    (by rw [hσ7_1, hσ7_4]; simp only [Nat.zero_mul, Nat.add_zero]; exact hAbm)
    (by rw [hσ7_5, hσ7_4]; simp only [Nat.one_mul, Nat.add_zero]; omega)
    (by rw [hσ7_1, hσ7_5, hσ7_4]; simp only [Nat.zero_mul, Nat.one_mul, Nat.add_zero]; unfold Out at hAbP; omega)
  simp only [Nat.zero_mul, Nat.one_mul, Nat.add_zero] at s8'
  rw [hσ7_1, hσ7_5, hσ7_4] at s8'
  have s8 := runs_shiftStmt_self (d := 12) s8' ρ7 (fun _ => rfl)
  have s9' := emitXOff_spec (m := m) (w := w) 5 (by decide) 0 σ7 pos hσ7_z (by rw [hσ7_5]; omega)
  rw [hσ7_5] at s9'; simp only [Nat.add_zero] at s9'
  have s9 := runs_shiftStmt_self (d := 12) s9' ρ7 (fun _ => rfl)
  have s10 := zeroReg_spec (w := w) (13 : Fin 38) (ρ rAb) ρ7 pos hσ7_1
  obtain ⟨ρ10, hρ10⟩ : ∃ x, x = setR ρ7 13 0 := ⟨_, rfl⟩; rw [← hρ10] at s10
  have s11 := zeroReg_spec (w := w) (15 : Fin 38) (ρ rNb) ρ10 pos
    (by rw [hρ10, setR38_ne (by decide), hρ7, setR38_ne (by decide), hρ6, setR38_ne (by decide),
            hρ5, setR38_ne (by decide), hρ4, setR38_ne (by decide), hρ3, setR38_ne (by decide),
            hρ2, setR38_ne (by decide)]; exact hF_15)
  obtain ⟨ρ11, hρ11⟩ : ∃ x, x = setR ρ10 15 0 := ⟨_, rfl⟩; rw [← hρ11] at s11
  have s12 := zeroReg_spec (w := w) (16 : Fin 38) (ww + 1) ρ11 pos
    (by rw [hρ11, setR38_ne (by decide), hρ10, setR38_ne (by decide)]; exact hσ7_4)
  obtain ⟨ρ12, hρ12⟩ : ∃ x, x = setR ρ11 16 0 := ⟨_, rfl⟩; rw [← hρ12] at s12
  have s13 := zeroReg_spec (w := w) (17 : Fin 38) (ρ rP) ρ12 pos
    (by rw [hρ12, setR38_ne (by decide), hρ11, setR38_ne (by decide), hρ10, setR38_ne (by decide)]; exact hσ7_5)
  have hfin : setR ρ12 17 0 = ρ := by
    funext j
    by_cases hj : j.val < 11
    · rw [setR38_ne (by omega), hρ12, setR38_ne (by omega), hρ11, setR38_ne (by omega),
          hρ10, setR38_ne (by omega), hρ7, setR38_ne (by omega), hρ6, setR38_ne (by omega)]; exact h5_lo j hj
    · rw [hz j (by omega)]
      by_cases h17j : j = 17
      · subst h17j; simp [setR_same]
      rw [setR_other _ _ h17j, hρ12]
      by_cases h16j : j = 16
      · subst h16j; simp [setR_same]
      rw [setR_other _ _ h16j, hρ11]
      by_cases h15j : j = 15
      · subst h15j; simp [setR_same]
      rw [setR_other _ _ h15j, hρ10]
      by_cases h13j : j = 13
      · subst h13j; simp [setR_same]
      rw [setR_other _ _ h13j, hρ7, setR_other _ _ h17j, hρ6, setR_other _ _ h13j,
          hρ5, setR_other _ _ h17j, hρ4]
      by_cases h14j : j = 14
      · subst h14j; simp [setR_same]
      rw [setR_other _ _ h14j, hρ3, setR_other _ _ h13j, hρ2]
      by_cases h12j : j = 12
      · subst h12j; simp [setR_same]
      rw [setR_other _ _ h12j]
      by_cases h11j : j = 11
      · subst h11j; exact hF_11
      have hge18 : 18 ≤ j.val := by
        have := Fin.val_ne_of_ne h11j; have := Fin.val_ne_of_ne h12j
        have := Fin.val_ne_of_ne h13j; have := Fin.val_ne_of_ne h14j
        have := Fin.val_ne_of_ne h15j; have := Fin.val_ne_of_ne h16j
        have := Fin.val_ne_of_ne h17j; dsimp at *; omega
      exact hzF j hge18
  rw [hfin] at s13
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6
    (runs_seq s7 (runs_seq s8 (runs_seq s9 (runs_seq s10 (runs_seq s11 (runs_seq s12 s13)))))))))))
  simp only [List.nil_append, List.append_nil] at hseq
  have hout :
      encodeQuantumGates (compile m (mpLoopG (ρ rEb) (ρ rNb) ww (ρ rM) (ρ rP) (ρ rP + (ww + 1)) (ρ rP + 2 * (ww + 1))).reverse) ++
      (encodeQuantumGates (compile m (copyG (ρ rAb) (ρ rP + (ww + 1)) (ww + 1)).reverse) ++
       encodeQuantumGates (compile m [AG.x (ρ rP)])) =
      encodeQuantumGates (compile m (mpFwdG (ρ rAb) (ρ rEb) (ρ rNb) ww (ρ rM) (ρ rP)).reverse) := by
    unfold mpFwdG
    simp only [List.reverse_append, List.reverse_singleton, encodeQuantumGates_compile_append, List.append_assoc]
  rw [hout] at hseq
  have h6_P : ρ6 rP = ρ rP := by rw [hρ6, setR38_ne (by omega), h5_lo rP hP]
  rw [h5_lo rAb hAb, h6_P] at hseq
  have haddW : (ww + 1) * (300 * m + 200) + (ww + 1) * (192 * m + 40) = (ww + 1) * (492 * m + 240) := by
    rw [← Nat.mul_add]; apply congrArg ((ww + 1) * ·); omega
  exact runs_mono (by omega) hseq

private theorem modPowClean_cost_le (M W m cCopy : Nat) (hc : cCopy ≤ 40) :
    M * (W * (W * (18624 * m + 3112) + 15976 * m + 8872) + 1600 * m + 1000) +
    M * (W * (W * (18624 * m + 3220) + 17376 * m + 9900) + 2350 * m + 1350) +
    (W * (192 * m + 27) + W * (192 * m + cCopy) + W * (492 * m + 240)) ≤
    M * (W * (W * (37248 * m + 6332) + 33352 * m + 18772) + 3950 * m + 2350) +
    W * (876 * m + 307) := by
  have h1 : M * (W * (W * (18624 * m + 3112) + 15976 * m + 8872) + 1600 * m + 1000) +
      M * (W * (W * (18624 * m + 3220) + 17376 * m + 9900) + 2350 * m + 1350) =
      M * (W * (W * (37248 * m + 6332) + 33352 * m + 18772) + 3950 * m + 2350) := by
    rw [← Nat.mul_add]; apply congrArg (M * ·)
    have ha : W * (W * (18624 * m + 3112) + 15976 * m + 8872) +
        W * (W * (18624 * m + 3220) + 17376 * m + 9900) =
        W * (W * (37248 * m + 6332) + 33352 * m + 18772) := by
      rw [← Nat.mul_add]; apply congrArg (W * ·)
      have hb : W * (18624 * m + 3112) + W * (18624 * m + 3220) = W * (37248 * m + 6332) := by
        rw [← Nat.mul_add]; apply congrArg (W * ·); omega
      have hc1 : ∀ x y z : Nat, x + y = z →
          x + 15976 * m + 8872 + (y + 17376 * m + 9900) = z + 33352 * m + 18772 := by intros; omega
      exact hc1 _ _ _ hb
    have hd : ∀ x y z : Nat, x + y = z →
        x + 1600 * m + 1000 + (y + 2350 * m + 1350) = z + 3950 * m + 2350 := by intros; omega
    exact hd _ _ _ ha
  have h2 : W * (192 * m + 27) + W * (192 * m + cCopy) + W * (492 * m + 240) ≤ W * (876 * m + 307) := by
    rw [← Nat.mul_add, ← Nat.mul_add]; exact Nat.mul_le_mul_left W (by omega)
  rw [h1]; exact Nat.add_le_add_left h2 _

/-- State-preserving forward `modPowCleanG Ab Eb Nb Tb w m p` emitter
    (`Stmt 37`, Tier 0 = `0..10`, `ZeroFrom 11`). -/
def emitModPowCleanAt (rAb rEb rNb rTb rW1 rM rP : Fin 38) : Stmt 37 :=
  .seq (emitMpFwdPart rAb rEb rNb rW1 rM rP)
  (.seq (addCopies rTb 18 26 1)
  (.seq (shiftStmt 12 (emitCopyLin 1 6 4 0 0 0 0))
  (.seq (zeroReg 18)
        (emitMpRevPart rAb rW1 rM rP))))

theorem emitModPowCleanAt_spec {m : Nat} {w : List OutSym}
    (rAb rEb rNb rTb rW1 rM rP : Fin 38)
    (hAb : rAb.val < 11) (hEb : rEb.val < 11) (hNb : rNb.val < 11) (hTb : rTb.val < 11)
    (hW1 : rW1.val < 11) (hM : rM.val < 11) (hP : rP.val < 11)
    (ww : Nat) (ρ : Regs 37) (pos : Nat) (hz : ZeroFrom 11 ρ)
    (hW1eq : ρ rW1 = ww + 1)
    (hAbm : ρ rAb + (ww + 1) ≤ m) (hEbm : ρ rEb + ρ rM ≤ m) (hNbm : ρ rNb + (ww + 1) ≤ m)
    (hTbm : ρ rTb + (ww + 1) ≤ m) (hPm : ρ rP + mpSize ww (ρ rM) ≤ m) (hMm : ρ rM ≤ m)
    (hAbP : Out (ρ rAb) (ww + 1) (ρ rP) (mpSize ww (ρ rM)))
    (hEbP : Out (ρ rEb) (ρ rM) (ρ rP) (mpSize ww (ρ rM)))
    (hNbP : Out (ρ rNb) (ww + 1) (ρ rP) (mpSize ww (ρ rM)))
    (hTbP : Out (ρ rTb) (ww + 1) (ρ rP) (mpSize ww (ρ rM))) :
    Runs w (emitModPowCleanAt rAb rEb rNb rTb rW1 rM rP) ρ pos ρ pos
      (ρ rM * ((ww + 1) * ((ww + 1) * (37248 * m + 6332) + 33352 * m + 18772) + 3950 * m + 2350) +
        (ww + 1) * (876 * m + 307) + 1320 * m + 800)
      (encodeQuantumGates (compile m (modPowCleanG (ρ rAb) (ρ rEb) (ρ rNb) (ρ rTb) ww (ρ rM) (ρ rP)))) := by
  obtain ⟨ρ1, h1_lo, hz1, h1_11, h1_12, h1_13, h1_14, h1_15, h1_16, h1_17, s1⟩ :=
    emitMpFwdPart_spec (m := m) (w := w) rAb rEb rNb rW1 rM rP hAb hEb hNb hW1 hM hP ww
      ρ pos hz hW1eq hAbm hEbm hNbm hPm hMm hAbP hEbP hNbP
  have s2 := addCopies_spec (w := w) rTb 18 26 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide) 1 ρ1 pos (hz1 26 (by decide))
  set ρ2 := setR ρ1 18 (ρ1 18 + 1 * ρ1 rTb)
  let σ2 : Regs 25 := fun i => ρ2 (shiftReg 12 25 i)
  have hσ2_z : ZeroFrom 14 σ2 := fun i hi => by
    simp only [σ2, ρ2, shiftReg]; rw [setR38_ne (by dsimp; omega)]; exact hz1 ⟨12 + i.val, by omega⟩ (by dsimp; omega)
  have hσ2_1 : σ2 1 = mpRes ww (ρ rM) (ρ rP) := by show ρ2 13 = _; dsimp only [ρ2]; rw [setR38_ne (by decide)]; exact h1_13
  have hσ2_6 : σ2 6 = ρ rTb := by show ρ2 18 = _; simp [ρ2, setR_same, hz1 18 (by decide), h1_lo rTb hTb]
  have hσ2_4 : σ2 4 = ww + 1 := by show ρ2 16 = _; dsimp only [ρ2]; rw [setR38_ne (by decide)]; exact h1_16
  have hloc := mpRes_loc ww (ρ rM) (ρ rP)
  have s3' := emitCopyLin_spec (m := m) (w := w) 1 6 4 (by decide) (by decide) (by decide) 0 0 0 0
    σ2 pos hσ2_z
    (by rw [hσ2_1, hσ2_4]; omega) (by rw [hσ2_6, hσ2_4]; omega)
    (by rw [hσ2_1, hσ2_6, hσ2_4]; unfold Out at hTbP; omega)
  simp only [Nat.zero_mul, Nat.add_zero] at s3'
  rw [hσ2_1, hσ2_6, hσ2_4] at s3'
  have s3 := runs_shiftStmt_self (d := 12) s3' ρ2 (fun _ => rfl)
  have s4 := zeroReg_spec (w := w) (18 : Fin 38) (ρ rTb) ρ2 pos hσ2_6
  have h4_eq : setR ρ2 18 0 = ρ1 := by
    funext j; by_cases hj : j = 18
    · subst hj; simp [setR_same, hz1 18 (by decide)]
    · simp [ρ2, setR_other _ _ hj]
  rw [h4_eq] at s4
  have s5 := emitMpRevPart_spec (m := m) (w := w) rAb rEb rNb rW1 rM rP hAb hW1 hM hP ww
    ρ ρ1 pos hz hz1 h1_lo hW1eq h1_11 h1_12 h1_13 h1_14 h1_15 h1_16 h1_17
    hAbm hEbm hNbm hPm hMm hAbP hEbP hNbP
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 s5)))
  simp only [List.nil_append] at hseq
  have hout :
      encodeQuantumGates (compile m (mpFwdG (ρ rAb) (ρ rEb) (ρ rNb) ww (ρ rM) (ρ rP))) ++
      (encodeQuantumGates (compile m (copyG (mpRes ww (ρ rM) (ρ rP)) (ρ rTb) (ww + 1))) ++
       encodeQuantumGates (compile m (mpFwdG (ρ rAb) (ρ rEb) (ρ rNb) ww (ρ rM) (ρ rP)).reverse)) =
      encodeQuantumGates (compile m (modPowCleanG (ρ rAb) (ρ rEb) (ρ rNb) (ρ rTb) ww (ρ rM) (ρ rP))) := by
    unfold modPowCleanG; simp only [encodeQuantumGates_compile_append, List.append_assoc]
  rw [hout] at hseq
  refine runs_mono ?_ hseq
  rw [h1_lo rTb hTb]
  have hmain := modPowClean_cost_le (ρ rM) (ww + 1) m 27 (by omega)
  have hwrap : ∀ A B C D E F : Nat, A + B + (C + D + E) ≤ F →
      A + C + 400 * m + 250 + (1 * (16 * ρ rTb + 10) + 1 +
      (D + 96 * m + 70 + (6 * ρ rTb + 2 + (B + E + 640 * m + 380)))) ≤
      F + 1320 * m + 800 := by intros; omega
  exact hwrap _ _ _ _ _ _ hmain

/-- State-preserving reverse `(modPowCleanG Ab Eb Nb Tb w m p).reverse` emitter
    (`Stmt 37`, Tier 0 = `0..10`, `ZeroFrom 11`). -/
def emitModPowCleanRevAt (rAb rEb rNb rTb rW1 rM rP : Fin 38) : Stmt 37 :=
  .seq (emitMpFwdPart rAb rEb rNb rW1 rM rP)
  (.seq (addCopies rTb 18 26 1)
  (.seq (shiftStmt 12 (emitCopyLinRev 1 6 4 0 0 0 0))
  (.seq (zeroReg 18)
        (emitMpRevPart rAb rW1 rM rP))))

theorem emitModPowCleanRevAt_spec {m : Nat} {w : List OutSym}
    (rAb rEb rNb rTb rW1 rM rP : Fin 38)
    (hAb : rAb.val < 11) (hEb : rEb.val < 11) (hNb : rNb.val < 11) (hTb : rTb.val < 11)
    (hW1 : rW1.val < 11) (hM : rM.val < 11) (hP : rP.val < 11)
    (ww : Nat) (ρ : Regs 37) (pos : Nat) (hz : ZeroFrom 11 ρ)
    (hW1eq : ρ rW1 = ww + 1)
    (hAbm : ρ rAb + (ww + 1) ≤ m) (hEbm : ρ rEb + ρ rM ≤ m) (hNbm : ρ rNb + (ww + 1) ≤ m)
    (hTbm : ρ rTb + (ww + 1) ≤ m) (hPm : ρ rP + mpSize ww (ρ rM) ≤ m) (hMm : ρ rM ≤ m)
    (hAbP : Out (ρ rAb) (ww + 1) (ρ rP) (mpSize ww (ρ rM)))
    (hEbP : Out (ρ rEb) (ρ rM) (ρ rP) (mpSize ww (ρ rM)))
    (hNbP : Out (ρ rNb) (ww + 1) (ρ rP) (mpSize ww (ρ rM)))
    (hTbP : Out (ρ rTb) (ww + 1) (ρ rP) (mpSize ww (ρ rM))) :
    Runs w (emitModPowCleanRevAt rAb rEb rNb rTb rW1 rM rP) ρ pos ρ pos
      (ρ rM * ((ww + 1) * ((ww + 1) * (37248 * m + 6332) + 33352 * m + 18772) + 3950 * m + 2350) +
        (ww + 1) * (876 * m + 307) + 1320 * m + 800)
      (encodeQuantumGates (compile m (modPowCleanG (ρ rAb) (ρ rEb) (ρ rNb) (ρ rTb) ww (ρ rM) (ρ rP)).reverse)) := by
  obtain ⟨ρ1, h1_lo, hz1, h1_11, h1_12, h1_13, h1_14, h1_15, h1_16, h1_17, s1⟩ :=
    emitMpFwdPart_spec (m := m) (w := w) rAb rEb rNb rW1 rM rP hAb hEb hNb hW1 hM hP ww
      ρ pos hz hW1eq hAbm hEbm hNbm hPm hMm hAbP hEbP hNbP
  have s2 := addCopies_spec (w := w) rTb 18 26 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide) 1 ρ1 pos (hz1 26 (by decide))
  set ρ2 := setR ρ1 18 (ρ1 18 + 1 * ρ1 rTb)
  let σ2 : Regs 25 := fun i => ρ2 (shiftReg 12 25 i)
  have hσ2_z : ZeroFrom 14 σ2 := fun i hi => by
    simp only [σ2, ρ2, shiftReg]; rw [setR38_ne (by dsimp; omega)]; exact hz1 ⟨12 + i.val, by omega⟩ (by dsimp; omega)
  have hσ2_1 : σ2 1 = mpRes ww (ρ rM) (ρ rP) := by show ρ2 13 = _; dsimp only [ρ2]; rw [setR38_ne (by decide)]; exact h1_13
  have hσ2_6 : σ2 6 = ρ rTb := by show ρ2 18 = _; simp [ρ2, setR_same, hz1 18 (by decide), h1_lo rTb hTb]
  have hσ2_4 : σ2 4 = ww + 1 := by show ρ2 16 = _; dsimp only [ρ2]; rw [setR38_ne (by decide)]; exact h1_16
  have hloc := mpRes_loc ww (ρ rM) (ρ rP)
  have s3' := emitCopyLinRev_spec (m := m) (w := w) 1 6 4 (by decide) (by decide) (by decide) 0 0 0 0
    σ2 pos hσ2_z
    (by rw [hσ2_1, hσ2_4]; omega) (by rw [hσ2_6, hσ2_4]; omega)
    (by rw [hσ2_1, hσ2_6, hσ2_4]; unfold Out at hTbP; omega)
  simp only [Nat.zero_mul, Nat.add_zero] at s3'
  rw [hσ2_1, hσ2_6, hσ2_4] at s3'
  have s3 := runs_shiftStmt_self (d := 12) s3' ρ2 (fun _ => rfl)
  have s4 := zeroReg_spec (w := w) (18 : Fin 38) (ρ rTb) ρ2 pos hσ2_6
  have h4_eq : setR ρ2 18 0 = ρ1 := by
    funext j; by_cases hj : j = 18
    · subst hj; simp [setR_same, hz1 18 (by decide)]
    · simp [ρ2, setR_other _ _ hj]
  rw [h4_eq] at s4
  have s5 := emitMpRevPart_spec (m := m) (w := w) rAb rEb rNb rW1 rM rP hAb hW1 hM hP ww
    ρ ρ1 pos hz hz1 h1_lo hW1eq h1_11 h1_12 h1_13 h1_14 h1_15 h1_16 h1_17
    hAbm hEbm hNbm hPm hMm hAbP hEbP hNbP
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 s5)))
  simp only [List.nil_append] at hseq
  have hout :
      encodeQuantumGates (compile m (mpFwdG (ρ rAb) (ρ rEb) (ρ rNb) ww (ρ rM) (ρ rP))) ++
      (encodeQuantumGates (compile m (copyG (mpRes ww (ρ rM) (ρ rP)) (ρ rTb) (ww + 1)).reverse) ++
       encodeQuantumGates (compile m (mpFwdG (ρ rAb) (ρ rEb) (ρ rNb) ww (ρ rM) (ρ rP)).reverse)) =
      encodeQuantumGates (compile m (modPowCleanG (ρ rAb) (ρ rEb) (ρ rNb) (ρ rTb) ww (ρ rM) (ρ rP)).reverse) := by
    unfold modPowCleanG
    simp only [List.reverse_append, List.reverse_reverse, encodeQuantumGates_compile_append, List.append_assoc]
  rw [hout] at hseq
  refine runs_mono ?_ hseq
  rw [h1_lo rTb hTb]
  have hmain := modPowClean_cost_le (ρ rM) (ww + 1) m 40 (by omega)
  have hwrap : ∀ A B C D E F : Nat, A + B + (C + D + E) ≤ F →
      A + C + 400 * m + 250 + (1 * (16 * ρ rTb + 10) + 1 +
      (D + 128 * m + 90 + (6 * ρ rTb + 2 + (B + E + 640 * m + 380)))) ≤
      F + 1320 * m + 800 := by intros; omega
  exact hwrap _ _ _ _ _ _ hmain

end PvsBQP.Stage4.RMEmitModPowFull
