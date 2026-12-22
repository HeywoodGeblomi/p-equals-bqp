import Stage4CFAG
import Stage4OrderAG
import Stage4RMEmitGcdWitnessFull

/-!
# Stage 4: Register-Machine Emitters for Continued-Fraction & Order Primitives

State-preserving register-machine emitters (zero `sorry`, standard axioms only, default
heartbeats/recDepth) for the core post-processing building blocks of `Stage4CFAG` and
`Stage4OrderAG`:
1. `cfDenomCleanG` and `(cfDenomCleanG).reverse` (`emitCfDenomCleanAt`, `emitCfDenomCleanRevAt`).
2. `dec1CleanG` and `(dec1CleanG).reverse` (`emitDec1CleanAt`, `emitDec1CleanRevAt`).
-/

namespace PvsBQP.Stage4.RMEmitCF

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


private theorem runs_seq {k : Nat} {w : List OutSym} {a b : Stmt k}
    {ρ0 ρ1 ρ2 : Regs k} {p0 p1 p2 c1 c2 : Nat} {o1 o2 : List OutSym}
    (h1 : Runs w a ρ0 p0 ρ1 p1 c1 o1) (h2 : Runs w b ρ1 p1 ρ2 p2 c2 o2) :
    Runs w (.seq a b) ρ0 p0 ρ2 p2 (c1 + c2) (o1 ++ o2) := by
  rcases h1 with ⟨n1, hn1, e1⟩
  rcases h2 with ⟨n2, hn2, e2⟩
  exact ⟨n1 + n2, Nat.add_le_add hn1 hn2, Exec.seq e1 e2⟩

private theorem patchHi_hi (d k : Nat) (ρ : Regs (d + k)) (σ : Regs k) (i : Fin (k + 1)) :
    patchHi d k ρ σ (shiftReg d k i) = σ i := by
  simp only [patchHi, shiftReg]
  have hge : d ≤ d + i.val := Nat.le_add_right d i.val
  simp only [hge, ↓reduceDIte]
  have hsub : d + i.val - d = i.val := Nat.add_sub_cancel_left d i.val
  congr 1; exact Fin.ext hsub

private theorem runs_mono {k : Nat} {w : List OutSym} {s : Stmt k}
    {ρ ρ' : Regs k} {p p' c1 c2 : Nat} {o : List OutSym}
    (h : c1 ≤ c2) (hr : Runs w s ρ p ρ' p' c1 o) : Runs w s ρ p ρ' p' c2 o := by
  rcases hr with ⟨n, hn, ex⟩
  exact ⟨n, Nat.le_trans hn h, ex⟩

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

/-! ## 1. State-preserving `cfDenomCleanG` and `(cfDenomCleanG).reverse` (`Stmt 37`, Tier 0 = `0..11`) -/

private theorem fin38_ne_of_lt {a b : Fin 38} (h : a.val < b.val) : a ≠ b :=
  Fin.ne_of_val_ne (Nat.ne_of_lt h)

private theorem setR38_ne {ρ : Regs 37} {r i : Fin 38} {v : Nat}
    (h : i.val ≠ r.val) : setR ρ r v i = ρ i :=
  setR_other ρ v (Fin.ne_of_val_ne h)

/-- Subtract `euSize (ρ 13)` from register `17`, using `19`, `25`, `26` as zeroed scratch. -/
private def subEuSizeRegCF : Stmt 37 :=
  .seq (addCopies 14 19 26 10)
  (.seq (.inc 19)
  (.seq (.inc 19)
  (.seq (addCopies 14 25 26 1)
  (.seq (shiftStmt 12 (addMulLinLoop 2 13 7 18 5))
  (.seq (RMEmitGcdFull.subCopies 19 17 26 1)
        (zeroReg 19))))))

private theorem subEuSizeRegCF_spec {m : Nat} {w : List OutSym}
    (ρ : Regs 37) (pos : Nat) (hz : ZeroFrom 19 ρ)
    (h14 : ρ 14 = ρ 13 + 1) (h17 : euSize (ρ 13) ≤ ρ 17) (h17m : ρ 17 ≤ m) :
    Runs w subEuSizeRegCF ρ pos (setR ρ 17 (ρ 17 - euSize (ρ 13))) pos
      ((ρ 13 + 1) * (350 * m + 250) + 220 * m + 200) [] := by
  have heu := euSize_closed (ρ 13)
  have h14_le : ρ 14 ≤ m := by omega
  have s1 := addCopies_spec (w := w) (14 : Fin 38) 19 26 (by decide) (by decide) (by decide) 10 ρ pos (hz 26 (by decide))
  set ρ1 := setR ρ 19 (ρ 19 + 10 * ρ 14)
  have s2 : Runs w (.inc (19 : Fin 38)) ρ1 pos (setR ρ1 19 (ρ1 19 + 1)) pos 1 [] :=
    ⟨1, Nat.le_refl _, Exec.inc 19 ρ1 pos⟩
  set ρ2 := setR ρ1 19 (ρ1 19 + 1)
  have s3 : Runs w (.inc (19 : Fin 38)) ρ2 pos (setR ρ2 19 (ρ2 19 + 1)) pos 1 [] :=
    ⟨1, Nat.le_refl _, Exec.inc 19 ρ2 pos⟩
  set ρ3 := setR ρ2 19 (ρ2 19 + 1)
  have s4 := addCopies_spec (w := w) (14 : Fin 38) 25 26 (by decide) (by decide) (by decide) 1 ρ3 pos
    (by simp [ρ3, ρ2, ρ1, setR_other, hz 26 (by decide)])
  set ρ4 := setR ρ3 25 (ρ3 25 + 1 * ρ3 14)
  let σ4 : Regs 25 := fun i => ρ4 (shiftReg 12 25 i)
  have hσ4_z : ZeroFrom 14 σ4 := fun i hi => by
    simp only [σ4, ρ4, ρ3, ρ2, ρ1, shiftReg]
    rw [setR38_ne (by dsimp; omega), setR38_ne (by dsimp; omega),
        setR38_ne (by dsimp; omega), setR38_ne (by dsimp; omega)]
    exact hz ⟨12 + i.val, by omega⟩ (by dsimp; omega)
  have hσ4_2 : σ4 2 = ρ 14 := by show ρ4 14 = ρ 14; simp [ρ4, ρ3, ρ2, ρ1, setR_other]
  have hσ4_13 : σ4 13 = ρ 14 := by
    show ρ4 25 = ρ 14; simp [ρ4, ρ3, ρ2, ρ1, setR_same, setR_other, hz 25 (by decide)]
  have hσ4_7 : σ4 7 = 10 * ρ 14 + 2 := by
    show ρ4 19 = 10 * ρ 14 + 2; simp [ρ4, ρ3, ρ2, ρ1, setR_same, setR_other, hz 19 (by decide)]
  have s5' := addMulLinLoop_spec (m := m) (w := w) 2 13 7 (by decide) (by decide) (by decide) (by decide)
    18 5 (ρ 14) (10 * ρ 14 + 2) σ4 pos hσ4_z hσ4_13 hσ4_7 (by rw [hσ4_2]; omega)
  rw [hσ4_2] at s5'
  have s5 := runs_shiftStmt (d := 12) s5' ρ4 (fun _ => rfl)
  set ρ5 := patchHi 12 25 ρ4 (setR (setR σ4 7 (10 * ρ 14 + 2 + ρ 14 * (18 * ρ 14 + 5))) 13 0)
  have h5_19 : ρ5 19 = euSize (ρ 13) := by
    have h19 : (19 : Fin 38) = shiftReg 12 25 7 := rfl
    dsimp only [ρ5]; rw [h19, patchHi_hi, setR_other _ _ (by decide), setR_same, h14, heu]
  have h5_17 : ρ5 17 = ρ 17 := by
    have h17' : (17 : Fin 38) = shiftReg 12 25 5 := rfl
    dsimp only [ρ5]; rw [h17', patchHi_hi, setR_other _ _ (by decide), setR_other _ _ (by decide)]
    show ρ4 17 = ρ 17; simp [ρ4, ρ3, ρ2, ρ1, setR_other]
  have h5_26 : ρ5 26 = 0 := by
    have h26 : (26 : Fin 38) = shiftReg 12 25 14 := rfl
    dsimp only [ρ5]; rw [h26, patchHi_hi, setR_other _ _ (by decide), setR_other _ _ (by decide)]
    exact hσ4_z 14 (by decide)
  have s6 := RMEmitGcdFull.subCopies_spec (w := w) (19 : Fin 38) 17 26 (by decide) (by decide) (by decide) 1 ρ5 pos h5_26
  set ρ6 := setR ρ5 17 (ρ5 17 - 1 * ρ5 19)
  have s7 := zeroReg_spec (w := w) (19 : Fin 38) (euSize (ρ 13)) ρ6 pos
    (by simp [ρ6, setR_other, h5_19])
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6 s7)))))
  have hfin : setR ρ6 19 0 = setR ρ 17 (ρ 17 - euSize (ρ 13)) := by
    funext j
    by_cases hj19 : j = 19
    · subst hj19; simp [setR_same, setR_other, hz 19 (by decide)]
    · rw [setR_other _ _ hj19]
      by_cases hj17 : j = 17
      · subst hj17; simp [ρ6, setR_same, h5_17, h5_19]
      · dsimp only [ρ6]; rw [setR_other _ _ hj17, setR_other _ _ hj17]
        by_cases h12 : 12 ≤ j.val
        · simp only [ρ5, patchHi, h12, ↓reduceDIte]
          by_cases hj25 : j = 25
          · subst hj25
            change setR (setR σ4 7 _) 13 0 13 = ρ 25
            rw [setR_same]; exact (hz 25 (by decide)).symm
          · have hne7 : (⟨j.val - 12, by omega⟩ : Fin 26) ≠ 7 := by
              intro h; apply hj19; apply Fin.ext; show j.val = 19; have hv := congrArg Fin.val h; dsimp at hv; omega
            have hne13 : (⟨j.val - 12, by omega⟩ : Fin 26) ≠ 13 := by
              intro h; apply hj25; apply Fin.ext; show j.val = 25; have hv := congrArg Fin.val h; dsimp at hv; omega
            rw [setR_other _ _ hne13, setR_other _ _ hne7]
            simp only [σ4, ρ4, ρ3, ρ2, ρ1, shiftReg]
            have hjeq : (⟨12 + (j.val - 12), by omega⟩ : Fin 38) = j := by apply Fin.ext; dsimp; omega
            rw [hjeq, setR_other _ _ hj25, setR_other _ _ hj19, setR_other _ _ hj19, setR_other _ _ hj19]
        · simp only [ρ5, patchHi, h12, ↓reduceDIte, ρ4, ρ3, ρ2, ρ1]
          rw [setR38_ne (by omega), setR38_ne (by omega),
              setR38_ne (by omega), setR38_ne (by omega)]
  rw [hfin] at hseq
  simp only [List.append_nil] at hseq
  have hcost_mul : ρ 14 * (18 * (16 * m + 10) + 5 + 10) ≤ (ρ 13 + 1) * (350 * m + 250) := by
    rw [h14]; exact Nat.mul_le_mul_left _ (by omega)
  have h3_14 : ρ3 14 = ρ 14 := by simp [ρ3, ρ2, ρ1, setR_other]
  rw [h3_14, h5_19] at hseq
  exact runs_mono (by omega) hseq

/-- Forward half of `cfDenomCleanG`: emits `cfDenomFwdG Cb Qb w t p`, preserving Tier 0 (`0..11`)
    and leaving `13 = w, 14 = w+1, 15 = Qb, 16 = euBase w p t (p + invLoopOff w), 17 = p + cfSize w t, ZeroFrom 19`. -/
private def emitCfFwdPart (rCb rQb rW rW1 rT rP : Fin 38) : Stmt 37 :=
  .seq (addCopies rW 13 26 1)
  (.seq (addCopies rW1 14 26 1)
  (.seq (addCopies rQb 15 26 1)
  (.seq (addCopies rP 16 26 1)
  (.seq (addCopies rCb 19 26 1)
  (.seq (shiftStmt 12 (emitInvInitAt 7 3 2 4))
  (.seq (zeroReg 19)
  (.seq (addCopies rT 12 26 1)
  (.seq (addCopies rP 17 26 1)
  (.seq (addCopies rW1 17 26 4)
  (.seq (.inc 17)
        (shiftStmt 12 emitEuLoopFwd)))))))))))

private theorem emitCfFwdPart_spec {m : Nat} {w : List OutSym}
    (rCb rQb rW rW1 rT rP : Fin 38)
    (hCb : rCb.val < 12) (hQb : rQb.val < 12) (hW : rW.val < 12)
    (hW1 : rW1.val < 12) (hT : rT.val < 12) (hP : rP.val < 12)
    (ρ : Regs 37) (pos : Nat) (hz : ZeroFrom 12 ρ)
    (hW1eq : ρ rW1 = ρ rW + 1)
    (hCbm : ρ rCb + (ρ rW + 1) ≤ m) (hQbm : ρ rQb + (ρ rW + 1) ≤ m)
    (hPm : ρ rP + cfSize (ρ rW) (ρ rT) ≤ m) (hTm : ρ rT ≤ m)
    (hCbP : Out (ρ rCb) (ρ rW + 1) (ρ rP) (cfSize (ρ rW) (ρ rT)))
    (hQbP : Out (ρ rQb) (ρ rW + 1) (ρ rP) (cfSize (ρ rW) (ρ rT))) :
    ∃ ρ', ZeroFrom 19 ρ' ∧
      (∀ i : Fin 38, i.val < 12 → ρ' i = ρ i) ∧
      ρ' 12 = 0 ∧ ρ' 13 = ρ rW ∧ ρ' 14 = ρ rW + 1 ∧ ρ' 15 = ρ rQb ∧
      ρ' 16 = euBase (ρ rW) (ρ rP) (ρ rT) (ρ rP + invLoopOff (ρ rW)) ∧
      ρ' 17 = ρ rP + cfSize (ρ rW) (ρ rT) ∧ ρ' 18 = 0 ∧
      Runs w (emitCfFwdPart rCb rQb rW rW1 rT rP) ρ pos ρ' pos
        (ρ rT * ((ρ rW + 1) * ((ρ rW + 1) * (12192 * m + 2076) + 15900 * m + 7950) +
          10200 * m + 6760) + (ρ rW + 1) * (512 * m + 64) + 1400 * m + 800)
        (encodeQuantumGates (compile m (cfDenomFwdG (ρ rCb) (ρ rQb) (ρ rW) (ρ rT) (ρ rP)))) := by
  have hcfs : cfSize (ρ rW) (ρ rT) = 4 * (ρ rW + 1) + 1 + ρ rT * euSize (ρ rW) := rfl
  have his : invStateSize (ρ rW) = 4 * (ρ rW + 1) + 1 := rfl
  have hio : invLoopOff (ρ rW) = 4 * (ρ rW + 1) + 1 := rfl
  have heu_ge : 5 * (ρ rW + 1) ≤ euSize (ρ rW) := by rw [euSize_closed]; omega
  have s1 := addCopies_spec (w := w) rW 13 26 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide) 1 ρ pos (hz 26 (by decide))
  set ρ1 := setR ρ 13 (ρ 13 + 1 * ρ rW)
  have h1_lo : ∀ i : Fin 38, i.val < 12 → ρ1 i = ρ i := fun i hi => setR38_ne (by omega)
  have s2 := addCopies_spec (w := w) rW1 14 26 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide) 1 ρ1 pos
    (by simp [ρ1, setR_other, hz 26 (by decide)])
  set ρ2 := setR ρ1 14 (ρ1 14 + 1 * ρ1 rW1)
  have h2_lo : ∀ i : Fin 38, i.val < 12 → ρ2 i = ρ i := fun i hi => (setR38_ne (by omega)).trans (h1_lo i hi)
  have s3 := addCopies_spec (w := w) rQb 15 26 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide) 1 ρ2 pos
    (by simp [ρ2, ρ1, setR_other, hz 26 (by decide)])
  set ρ3 := setR ρ2 15 (ρ2 15 + 1 * ρ2 rQb)
  have h3_lo : ∀ i : Fin 38, i.val < 12 → ρ3 i = ρ i := fun i hi => (setR38_ne (by omega)).trans (h2_lo i hi)
  have s4 := addCopies_spec (w := w) rP 16 26 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide) 1 ρ3 pos
    (by simp [ρ3, ρ2, ρ1, setR_other, hz 26 (by decide)])
  set ρ4 := setR ρ3 16 (ρ3 16 + 1 * ρ3 rP)
  have h4_lo : ∀ i : Fin 38, i.val < 12 → ρ4 i = ρ i := fun i hi => (setR38_ne (by omega)).trans (h3_lo i hi)
  have s5 := addCopies_spec (w := w) rCb 19 26 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide) 1 ρ4 pos
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 26 (by decide)])
  set ρ5 := setR ρ4 19 (ρ4 19 + 1 * ρ4 rCb)
  have h5_lo : ∀ i : Fin 38, i.val < 12 → ρ5 i = ρ i := fun i hi => (setR38_ne (by omega)).trans (h4_lo i hi)
  have h5_13 : ρ5 13 = ρ rW := by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_same, setR_other, hz 13 (by decide)]
  have h5_14 : ρ5 14 = ρ rW + 1 := by
    have hr := h1_lo rW1 hW1
    simp only [ρ5, ρ4, ρ3, ρ2, setR_other _ _ (by decide : (14 : Fin 38) ≠ 19),
      setR_other _ _ (by decide : (14 : Fin 38) ≠ 16), setR_other _ _ (by decide : (14 : Fin 38) ≠ 15),
      setR_same, hr, hW1eq]
    simp [ρ1, setR_other, hz 14 (by decide)]
  have h5_15 : ρ5 15 = ρ rQb := by
    have hr := h2_lo rQb hQb
    simp only [ρ5, ρ4, ρ3, setR_other _ _ (by decide : (15 : Fin 38) ≠ 19),
      setR_other _ _ (by decide : (15 : Fin 38) ≠ 16), setR_same, hr]
    simp [ρ2, ρ1, setR_other, hz 15 (by decide)]
  have h5_16 : ρ5 16 = ρ rP := by
    have hr := h3_lo rP hP
    simp only [ρ5, ρ4, setR_other _ _ (by decide : (16 : Fin 38) ≠ 19), setR_same, hr]
    simp [ρ3, ρ2, ρ1, setR_other, hz 16 (by decide)]
  have h5_19 : ρ5 19 = ρ rCb := by
    have hr := h4_lo rCb hCb
    simp only [ρ5, setR_same, hr]
    simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 19 (by decide)]
  let σ5 : Regs 25 := fun i => ρ5 (shiftReg 12 25 i)
  have hσ5_z : ZeroFrom 14 σ5 := fun i hi => by
    simp only [σ5, ρ5, ρ4, ρ3, ρ2, ρ1, shiftReg]
    rw [setR38_ne (by dsimp; omega), setR38_ne (by dsimp; omega), setR38_ne (by dsimp; omega),
        setR38_ne (by dsimp; omega), setR38_ne (by dsimp; omega)]
    exact hz ⟨12 + i.val, by omega⟩ (by dsimp; omega)
  have hσ5_eq : σ5 7 = ρ rCb ∧ σ5 3 = ρ rQb ∧ σ5 2 = ρ rW + 1 ∧ σ5 4 = ρ rP :=
    ⟨h5_19, h5_15, h5_14, h5_16⟩
  have s6' := emitInvInitAt_spec (m := m) (w := w) 7 3 2 4 (by decide) (by decide) (by decide) (by decide)
    σ5 pos hσ5_z
    (by rw [hσ5_eq.1, hσ5_eq.2.2.1]; exact hCbm)
    (by rw [hσ5_eq.2.1, hσ5_eq.2.2.1]; exact hQbm)
    (by rw [hσ5_eq.2.2.2, hσ5_eq.2.2.1, Nat.add_sub_cancel]; omega)
    (by rw [hσ5_eq.2.2.1]; omega)
    (by rw [hσ5_eq.1, hσ5_eq.2.2.1, hσ5_eq.2.2.2, Nat.add_sub_cancel]; unfold Out at hCbP ⊢; omega)
    (by rw [hσ5_eq.2.1, hσ5_eq.2.2.1, hσ5_eq.2.2.2, Nat.add_sub_cancel]; unfold Out at hQbP ⊢; omega)
  rw [hσ5_eq.1, hσ5_eq.2.1, hσ5_eq.2.2.1, hσ5_eq.2.2.2, Nat.add_sub_cancel] at s6'
  have s6 := runs_shiftStmt_self (d := 12) s6' ρ5 (fun _ => rfl)
  have s7 := zeroReg_spec (w := w) (19 : Fin 38) (ρ rCb) ρ5 pos h5_19
  set ρ7 := setR ρ5 19 0
  have h7_lo : ∀ i : Fin 38, i.val < 12 → ρ7 i = ρ i := fun i hi => (setR38_ne (by omega)).trans (h5_lo i hi)
  have s8 := addCopies_spec (w := w) rT 12 26 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide) 1 ρ7 pos
    (by simp [ρ7, setR_other, ρ5, ρ4, ρ3, ρ2, ρ1, hz 26 (by decide)])
  set ρ8 := setR ρ7 12 (ρ7 12 + 1 * ρ7 rT)
  have h8_lo : ∀ i : Fin 38, i.val < 12 → ρ8 i = ρ i := fun i hi => (setR38_ne (by omega)).trans (h7_lo i hi)
  have s9 := addCopies_spec (w := w) rP 17 26 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide) 1 ρ8 pos
    (by simp [ρ8, ρ7, setR_other, ρ5, ρ4, ρ3, ρ2, ρ1, hz 26 (by decide)])
  set ρ9 := setR ρ8 17 (ρ8 17 + 1 * ρ8 rP)
  have h9_lo : ∀ i : Fin 38, i.val < 12 → ρ9 i = ρ i := fun i hi => (setR38_ne (by omega)).trans (h8_lo i hi)
  have s10 := addCopies_spec (w := w) rW1 17 26 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide) 4 ρ9 pos
    (by simp [ρ9, ρ8, ρ7, setR_other, ρ5, ρ4, ρ3, ρ2, ρ1, hz 26 (by decide)])
  set ρ10 := setR ρ9 17 (ρ9 17 + 4 * ρ9 rW1)
  have h10_lo : ∀ i : Fin 38, i.val < 12 → ρ10 i = ρ i := fun i hi => (setR38_ne (by omega)).trans (h9_lo i hi)
  have s11 : Runs w (.inc (17 : Fin 38)) ρ10 pos (setR ρ10 17 (ρ10 17 + 1)) pos 1 [] :=
    ⟨1, Nat.le_refl _, Exec.inc 17 ρ10 pos⟩
  set ρ11 := setR ρ10 17 (ρ10 17 + 1)
  have h11_lo : ∀ i : Fin 38, i.val < 12 → ρ11 i = ρ i := fun i hi => (setR38_ne (by omega)).trans (h10_lo i hi)
  let σ11 : Regs 25 := fun i => ρ11 (shiftReg 12 25 i)
  have hσ11_z : ZeroFrom 7 σ11 := fun i hi => by
    simp only [σ11, ρ11, ρ10, ρ9, ρ8, ρ7, shiftReg]
    by_cases hi7 : i.val = 7
    · have h19 : (⟨12 + i.val, by omega⟩ : Fin 38) = 19 := by apply Fin.ext; dsimp; omega
      rw [h19]; simp [setR_other, setR_same]
    · rw [setR38_ne (by dsimp; omega), setR38_ne (by dsimp; omega), setR38_ne (by dsimp; omega),
          setR38_ne (by dsimp; omega), setR38_ne (by dsimp; omega)]
      simp only [ρ5, ρ4, ρ3, ρ2, ρ1]
      rw [setR38_ne (by dsimp; omega), setR38_ne (by dsimp; omega), setR38_ne (by dsimp; omega),
          setR38_ne (by dsimp; omega), setR38_ne (by dsimp; omega)]
      exact hz ⟨12 + i.val, by omega⟩ (by dsimp; omega)
  have hσ11_0 : σ11 0 = ρ rT := by
    show ρ11 12 = ρ rT
    have hr := h7_lo rT hT
    simp only [ρ11, ρ10, ρ9, setR_other _ _ (by decide : (12 : Fin 38) ≠ 17), ρ8, setR_same, hr]
    simp [ρ7, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 12 (by decide)]
  have hσ11_1 : σ11 1 = ρ rW := by
    show ρ11 13 = ρ rW; simp [ρ11, ρ10, ρ9, ρ8, ρ7, setR_other, h5_13]
  have hσ11_2 : σ11 2 = ρ rW + 1 := by
    show ρ11 14 = ρ rW + 1; simp [ρ11, ρ10, ρ9, ρ8, ρ7, setR_other, h5_14]
  have hσ11_3 : σ11 3 = ρ rQb := by
    show ρ11 15 = ρ rQb; simp [ρ11, ρ10, ρ9, ρ8, ρ7, setR_other, h5_15]
  have hσ11_4 : σ11 4 = ρ rP := by
    show ρ11 16 = ρ rP; simp [ρ11, ρ10, ρ9, ρ8, ρ7, setR_other, h5_16]
  have hσ11_5 : σ11 5 = ρ rP + invLoopOff (ρ rW) := by
    show ρ11 17 = _
    have hrP := h8_lo rP hP; have hrW1 := h9_lo rW1 hW1
    dsimp only [ρ11, ρ10]; rw [setR_same, setR_same, hrW1, hW1eq]
    dsimp only [ρ9]; rw [setR_same, hrP]
    have h8_17 : ρ8 17 = 0 := by simp [ρ8, ρ7, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 17 (by decide)]
    rw [h8_17]; omega
  have hσ11_6 : σ11 6 = 0 := by
    show ρ11 18 = 0; simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 18 (by decide)]
  have h12_spec := emitEuLoopFwd_spec (m := m) (w := w) (ρ rT) (ρ rP) (ρ rP + invLoopOff (ρ rW))
    σ11 pos hσ11_z hσ11_0 (by rw [hσ11_2, hσ11_1]) hσ11_4 hσ11_5 hσ11_6
    (by omega)
    (fun htpos => by
      have h1 : 1 * euSize (ρ rW) ≤ ρ rT * euSize (ρ rW) := Nat.mul_le_mul_right _ htpos
      rw [hσ11_1]; omega)
    (by rw [hσ11_3, hσ11_1]; exact hQbm)
    (by rw [hσ11_1]; omega)
    (by rw [hσ11_1]; unfold Out; left; omega)
    (by rw [hσ11_3, hσ11_1]; unfold Out at hQbP ⊢; omega)
  obtain ⟨σ12, hσ12_z, hσ12_0, hσ12_1, hσ12_2, hσ12_3, hσ12_4, hσ12_5, hσ12_6, s12'⟩ := h12_spec
  rw [hσ11_1] at s12' hσ12_1 hσ12_4 hσ12_5; rw [hσ11_3] at s12' hσ12_3
  have s12 := runs_shiftStmt (d := 12) s12' ρ11 (fun _ => rfl)
  set ρ12 := patchHi 12 25 ρ11 σ12
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5
    (runs_seq s6 (runs_seq s7 (runs_seq s8 (runs_seq s9 (runs_seq s10 (runs_seq s11 s12))))))))))
  simp only [List.nil_append] at hseq
  have hout :
      encodeQuantumGates (compile m (invInitG (ρ rCb) (ρ rQb) (ρ rW) (ρ rP))) ++
      encodeQuantumGates (compile m (euLoopG (ρ rQb) (ρ rW) (ρ rP) (ρ rT) (ρ rP + invLoopOff (ρ rW)))) =
      encodeQuantumGates (compile m (cfDenomFwdG (ρ rCb) (ρ rQb) (ρ rW) (ρ rT) (ρ rP))) := by
    unfold cfDenomFwdG; rw [encodeQuantumGates_compile_append]
  rw [hout] at hseq
  refine ⟨ρ12,
    fun i hi => by
      have hi12 : 12 ≤ i.val := by omega
      simp only [ρ12, patchHi, hi12, ↓reduceDIte]
      exact hσ12_z ⟨i.val - 12, by omega⟩ (by dsimp; omega),
    fun i hi => by
      have hi12 : ¬ 12 ≤ i.val := by omega
      simp only [ρ12, patchHi, hi12, ↓reduceDIte]; exact h11_lo i hi,
    by change ρ12 (shiftReg 12 25 0) = 0; simp [ρ12, patchHi_hi, hσ12_0],
    by change ρ12 (shiftReg 12 25 1) = _; simp [ρ12, patchHi_hi, hσ12_1],
    by change ρ12 (shiftReg 12 25 2) = _; simp [ρ12, patchHi_hi, hσ12_2, hσ11_2],
    by change ρ12 (shiftReg 12 25 3) = _; simp [ρ12, patchHi_hi, hσ12_3],
    by change ρ12 (shiftReg 12 25 4) = _; simp [ρ12, patchHi_hi, hσ12_4],
    by change ρ12 (shiftReg 12 25 5) = _; simp [ρ12, patchHi_hi, hσ12_5]; omega,
    by change ρ12 (shiftReg 12 25 6) = 0; simp [ρ12, patchHi_hi, hσ12_6],
    ?_⟩
  rw [h1_lo rW1 hW1, h2_lo rQb hQb, h3_lo rP hP, h4_lo rCb hCb,
      h7_lo rT hT, h8_lo rP hP, h9_lo rW1 hW1, hW1eq] at hseq
  exact runs_mono (by omega) hseq

/-- Reverse `euLoopG` when `t ≥ 1`: decrements `rT` copy, runs `emitEuLoopRevTail`, then step 0. -/
private def emitCfRevLoopNonzero (rT rP : Fin 38) : Stmt 37 :=
  .seq (zeroReg 16)
  (.seq subEuSizeRegCF
  (.seq (addCopies rT 12 26 1)
  (.seq (.dec 12)
  (.seq (shiftStmt 12 emitEuLoopRevTail)
  (.seq (addCopies rP 16 26 1)
        (shiftStmt 12 (emitEuStepRevAt 1 2 3 4 5 6)))))))

private theorem cfRevLoop_cost_le (k W m : Nat) :
    k * ((W + 1) * ((W + 1) * (12192 * m + 2130) + 16300 * m + 8350) + 17800 * m + 11400) +
    ((W + 1) * ((W + 1) * (12192 * m + 2130) + 16000 * m + 8150) + 17400 * m + 11100) ≤
    (k + 1) * ((W + 1) * ((W + 1) * (12192 * m + 2130) + 16300 * m + 8350) + 17800 * m + 11400) := by
  set B := (W + 1) * ((W + 1) * (12192 * m + 2130) + 16300 * m + 8350) + 17800 * m + 11400
  have hstep : (W + 1) * ((W + 1) * (12192 * m + 2130) + 16000 * m + 8150) + 17400 * m + 11100 ≤ B := by
    have h1 : (W + 1) * ((W + 1) * (12192 * m + 2130) + 16000 * m + 8150) ≤
        (W + 1) * ((W + 1) * (12192 * m + 2130) + 16300 * m + 8350) :=
      Nat.mul_le_mul_left _ (by omega)
    dsimp only [B]; omega
  calc k * B + ((W + 1) * ((W + 1) * (12192 * m + 2130) + 16000 * m + 8150) + 17400 * m + 11100)
      ≤ k * B + B := Nat.add_le_add_left hstep _
    _ = (k + 1) * B := by rw [Nat.add_mul k 1 B, Nat.one_mul]

private theorem cfRevLoop_wrap_le (m A B C D E F G : Nat)
    (h1 : A + B ≤ C) (hE : E ≤ m) (hF : F ≤ m) (hG : G ≤ m) :
    6 * E + 2 + (D + 220 * m + 200 + (1 * (16 * F + 10) + 1 + (2 + (A + 2 + (1 * (16 * G + 10) + 1 + B))))) + 4 ≤
    C + D + 320 * m + 310 := by
  omega

private theorem emitCfRevLoopPart_spec {m : Nat} {w : List OutSym}
    (rQb rW rT rP : Fin 38) (hT : rT.val < 12) (hP : rP.val < 12)
    (ρ ρ' : Regs 37) (pos : Nat) (hz' : ZeroFrom 19 ρ')
    (hlo : ∀ i : Fin 38, i.val < 12 → ρ' i = ρ i)
    (h12 : ρ' 12 = 0) (h13 : ρ' 13 = ρ rW) (h14 : ρ' 14 = ρ rW + 1)
    (h15 : ρ' 15 = ρ rQb)
    (h16 : ρ' 16 = euBase (ρ rW) (ρ rP) (ρ rT) (ρ rP + invLoopOff (ρ rW)))
    (h17 : ρ' 17 = ρ rP + cfSize (ρ rW) (ρ rT)) (h18 : ρ' 18 = 0)
    (hQbm : ρ rQb + (ρ rW + 1) ≤ m) (hPm : ρ rP + cfSize (ρ rW) (ρ rT) ≤ m) (hTm : ρ rT ≤ m)
    (hQbP : Out (ρ rQb) (ρ rW + 1) (ρ rP) (cfSize (ρ rW) (ρ rT))) :
    ∃ ρ6, ZeroFrom 19 ρ6 ∧
      (∀ i : Fin 38, i.val < 12 → ρ6 i = ρ i) ∧
      ρ6 12 = 0 ∧ ρ6 13 = ρ rW ∧ ρ6 14 = ρ rW + 1 ∧ ρ6 15 = ρ rQb ∧
      ρ6 16 = ρ rP ∧ ρ6 17 = ρ rP + invLoopOff (ρ rW) ∧ ρ6 18 = 0 ∧
      Runs w (.ifZ rT .skip (emitCfRevLoopNonzero rT rP)) ρ' pos ρ6 pos
        (ρ rT * ((ρ rW + 1) * ((ρ rW + 1) * (12192 * m + 2130) + 16300 * m + 8350) +
          17800 * m + 11400) + (ρ rW + 1) * (350 * m + 250) + 320 * m + 310)
        (encodeQuantumGates (compile m
          (euLoopG (ρ rQb) (ρ rW) (ρ rP) (ρ rT) (ρ rP + invLoopOff (ρ rW))).reverse)) := by
  cases ht : ρ rT with
  | zero =>
    have h16' : ρ' 16 = ρ rP := by rw [h16, ht]; rfl
    have h17' : ρ' 17 = ρ rP + invLoopOff (ρ rW) := by
      rw [h17, ht]; unfold cfSize; simp
    refine ⟨ρ', hz', hlo, h12, h13, h14, h15, h16', h17', h18, ?_⟩
    simp only [euLoopG, List.reverse_nil, compile, List.flatMap_nil, encodeQuantumGates, List.flatMap_nil]
    have hskip : Runs w .skip ρ' pos ρ' pos 0 [] := ⟨0, Nat.le_refl _, Exec.skip ρ' pos⟩
    have hif := runs_ifZ_zero (e := emitCfRevLoopNonzero rT rP) (by rw [hlo rT hT, ht]) hskip
    exact runs_mono (by omega) hif
  | succ k =>
    have hcfs : cfSize (ρ rW) (k + 1) = invLoopOff (ρ rW) + (k + 1) * euSize (ρ rW) := rfl
    have hio : invLoopOff (ρ rW) = 4 * (ρ rW + 1) + 1 := rfl
    have hkmul : (k + 1) * euSize (ρ rW) = k * euSize (ρ rW) + euSize (ρ rW) := by
      rw [Nat.add_mul, Nat.one_mul]
    have heu_ge : 5 * (ρ rW + 1) ≤ euSize (ρ rW) := by rw [euSize_closed]; omega
    have h5w_le : 5 * (ρ rW + 1) ≤ cfSize (ρ rW) (k + 1) := by
      have h1 : 1 * euSize (ρ rW) ≤ (k + 1) * euSize (ρ rW) := Nat.mul_le_mul_right _ (Nat.succ_pos k)
      omega
    have hres_le : euBase (ρ rW) (ρ rP) (k + 1) (ρ rP + invLoopOff (ρ rW)) ≤ m := by
      have hloc := euBase_loc (ρ rW) (ρ rP) (k + 1) (ρ rP + invLoopOff (ρ rW))
      rw [ht] at hPm
      rcases hloc with h | ⟨_, h2⟩ <;> omega
    have h16' : ρ' 16 = euBase (ρ rW) (ρ rP) (k + 1) (ρ rP + invLoopOff (ρ rW)) := by rw [h16, ht]
    have h17' : ρ' 17 = ρ rP + cfSize (ρ rW) (k + 1) := by rw [h17, ht]
    have s1 := zeroReg_spec (w := w) (16 : Fin 38) (euBase (ρ rW) (ρ rP) (k + 1) (ρ rP + invLoopOff (ρ rW))) ρ' pos h16'
    obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ' 16 0 := ⟨_, rfl⟩; rw [← hρ1] at s1
    have hz1 : ZeroFrom 19 ρ1 := fun i hi => by rw [hρ1, setR38_ne (by omega)]; exact hz' i hi
    have s2 := subEuSizeRegCF_spec (m := m) (w := w) ρ1 pos hz1
      (by simp [hρ1, setR_other, h13, h14])
      (by simp [hρ1, setR_other, h13, h17', hcfs, hkmul]; omega)
      (by simp [hρ1, setR_other, h17']; rw [ht] at hPm; exact hPm)
    obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 17 (ρ1 17 - euSize (ρ1 13)) := ⟨_, rfl⟩; rw [← hρ2] at s2
    have h2_lo : ∀ i : Fin 38, i.val < 12 → ρ2 i = ρ i := fun i hi => by
      rw [hρ2, setR38_ne (by omega), hρ1, setR38_ne (by omega)]; exact hlo i hi
    have h1_13 : ρ1 13 = ρ rW := by rw [hρ1, setR38_ne (by decide)]; exact h13
    have h2_17 : ρ2 17 = (ρ rP + invLoopOff (ρ rW)) + k * euSize (ρ rW) := by
      have h1_17 : ρ1 17 = ρ rP + cfSize (ρ rW) (k + 1) := by rw [hρ1, setR38_ne (by decide)]; exact h17'
      rw [hρ2, setR_same, h1_17, h1_13, hcfs, hkmul]; omega
    have s3 := addCopies_spec (w := w) rT 12 26 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide) 1 ρ2 pos
      (by rw [hρ2, setR38_ne (by decide)]; exact hz1 26 (by decide))
    obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 12 (ρ2 12 + 1 * ρ2 rT) := ⟨_, rfl⟩; rw [← hρ3] at s3
    have s4 : Runs w (.dec (12 : Fin 38)) ρ3 pos (setR ρ3 12 (ρ3 12 - 1)) pos 2 [] :=
      ⟨2, Nat.le_refl _, Exec.dec 12 ρ3 pos⟩
    obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 12 (ρ3 12 - 1) := ⟨_, rfl⟩; rw [← hρ4] at s4
    have h4_lo : ∀ i : Fin 38, i.val < 12 → ρ4 i = ρ i := fun i hi => by
      rw [hρ4, setR38_ne (by omega), hρ3, setR38_ne (by omega)]; exact h2_lo i hi
    let σ4 : Regs 25 := fun i => ρ4 (shiftReg 12 25 i)
    have hσ4_z : ZeroFrom 7 σ4 := fun i hi => by
      simp only [σ4, shiftReg]
      rw [hρ4, setR38_ne (by dsimp; omega), hρ3, setR38_ne (by dsimp; omega), hρ2, setR38_ne (by dsimp; omega)]
      exact hz1 ⟨12 + i.val, by omega⟩ (by dsimp; omega)
    have hσ4_0 : σ4 0 = k := by
      show ρ4 12 = k
      rw [hρ4, setR_same, hρ3, setR_same, h2_lo rT hT, ht]
      have h2_12 : ρ2 12 = 0 := by rw [hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide)]; exact h12
      rw [h2_12]; omega
    have hσ4_1 : σ4 1 = ρ rW := by
      show ρ4 13 = ρ rW; rw [hρ4, setR38_ne (by decide), hρ3, setR38_ne (by decide), hρ2, setR38_ne (by decide)]; exact h1_13
    have hσ4_2 : σ4 2 = ρ rW + 1 := by
      show ρ4 14 = ρ rW + 1
      rw [hρ4, setR38_ne (by decide), hρ3, setR38_ne (by decide), hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide)]; exact h14
    have hσ4_3 : σ4 3 = ρ rQb := by
      show ρ4 15 = ρ rQb
      rw [hρ4, setR38_ne (by decide), hρ3, setR38_ne (by decide), hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide)]; exact h15
    have hσ4_4 : σ4 4 = 0 := by
      show ρ4 16 = 0
      rw [hρ4, setR38_ne (by decide), hρ3, setR38_ne (by decide), hρ2, setR38_ne (by decide), hρ1, setR_same]
    have hσ4_5 : σ4 5 = (ρ rP + invLoopOff (ρ rW)) + k * euSize (ρ rW) := by
      show ρ4 17 = _; rw [hρ4, setR38_ne (by decide), hρ3, setR38_ne (by decide)]; exact h2_17
    have hσ4_6 : σ4 6 = 0 := by
      show ρ4 18 = 0
      rw [hρ4, setR38_ne (by decide), hρ3, setR38_ne (by decide), hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide)]; exact h18
    rw [ht] at hPm hQbP
    have s5_spec := emitEuLoopRevTail_spec (m := m) (w := w) k (ρ rP + invLoopOff (ρ rW))
      σ4 pos hσ4_z hσ4_0 (by rw [hσ4_2, hσ4_1]) hσ4_4 (by rw [hσ4_1]; exact hσ4_5) hσ4_6
      (by rw [hσ4_3, hσ4_1]; exact hQbm) (by rw [hσ4_1]; omega)
      (by rw [hσ4_3, hσ4_1]; unfold Out at hQbP ⊢; omega)
    obtain ⟨σ5, hσ5_z, hσ5_0, hσ5_1, hσ5_2, hσ5_3, hσ5_4, hσ5_5, hσ5_6, s5'⟩ := s5_spec
    rw [hσ4_1] at s5' hσ5_1; rw [hσ4_3] at s5' hσ5_3
    have s5 := runs_shiftStmt (d := 12) s5' ρ4 (fun _ => rfl)
    obtain ⟨ρ5, hρ5⟩ : ∃ x, x = patchHi 12 25 ρ4 σ5 := ⟨_, rfl⟩; rw [← hρ5] at s5
    have h5_lo : ∀ i : Fin 38, i.val < 12 → ρ5 i = ρ i := fun i hi => by
      have hi12 : ¬ 12 ≤ i.val := by omega
      rw [hρ5]; simp only [patchHi, hi12, ↓reduceDIte]; exact h4_lo i hi
    have h5_26 : ρ5 26 = 0 := by
      have h26 : (26 : Fin 38) = shiftReg 12 25 14 := rfl
      rw [hρ5, h26, patchHi_hi]; exact hσ5_z 14 (by decide)
    have s6 := addCopies_spec (w := w) rP 16 26 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide) 1 ρ5 pos h5_26
    obtain ⟨ρ6, hρ6⟩ : ∃ x, x = setR ρ5 16 (ρ5 16 + 1 * ρ5 rP) := ⟨_, rfl⟩; rw [← hρ6] at s6
    have h6_lo : ∀ i : Fin 38, i.val < 12 → ρ6 i = ρ i := fun i hi => by
      rw [hρ6, setR38_ne (by omega)]; exact h5_lo i hi
    let σ6 : Regs 25 := fun i => ρ6 (shiftReg 12 25 i)
    have hσ6_z : ZeroFrom 7 σ6 := fun i hi => by
      change ρ6 (shiftReg 12 25 i) = 0
      rw [hρ6, setR38_ne (by show (12 + i.val) ≠ 16; omega), hρ5, patchHi_hi]; exact hσ5_z i hi
    have hσ6_1 : σ6 1 = ρ rW := by
      show ρ6 13 = ρ rW; rw [hρ6, setR38_ne (by decide), hρ5]; exact hσ5_1
    have hσ6_2 : σ6 2 = ρ rW + 1 := by
      show ρ6 14 = ρ rW + 1; rw [hρ6, setR38_ne (by decide), hρ5]; exact hσ5_2.trans hσ4_2
    have hσ6_3 : σ6 3 = ρ rQb := by
      show ρ6 15 = ρ rQb; rw [hρ6, setR38_ne (by decide), hρ5]; exact hσ5_3
    have hσ6_4 : σ6 4 = ρ rP := by
      show ρ6 16 = ρ rP
      rw [hρ6, setR_same, h5_lo rP hP]
      have h5_16 : ρ5 16 = 0 := by rw [hρ5]; exact hσ5_4
      rw [h5_16]; omega
    have hσ6_5 : σ6 5 = ρ rP + invLoopOff (ρ rW) := by
      show ρ6 17 = _; rw [hρ6, setR38_ne (by decide), hρ5]; exact hσ5_5
    have hσ6_6 : σ6 6 = 0 := by
      show ρ6 18 = 0; rw [hρ6, setR38_ne (by decide), hρ5]; exact hσ5_6
    have s7' := emitEuStepRevAt_spec (m := m) (w := w) 1 2 3 4 5 6
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      σ6 pos hσ6_z hσ6_6 (by rw [hσ6_2, hσ6_1])
      (by rw [hσ6_4, hσ6_1]; omega) (by rw [hσ6_3, hσ6_1]; exact hQbm)
      (by rw [hσ6_5, hσ6_1]; omega)
      (by rw [hσ6_4, hσ6_5, hσ6_1]; unfold Out; left; omega)
      (by rw [hσ6_3, hσ6_5, hσ6_1]; unfold Out at hQbP ⊢; omega)
    rw [hσ6_1, hσ6_3, hσ6_4, hσ6_5] at s7'
    have s7 := runs_shiftStmt_self (d := 12) s7' ρ6 (fun _ => rfl)
    have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6 s7)))))
    simp only [List.nil_append] at hseq
    have hout :
        encodeQuantumGates (compile m
          (euLoopG (ρ rQb) (ρ rW) (eS (ρ rW) (ρ rP + invLoopOff (ρ rW))) k
            ((ρ rP + invLoopOff (ρ rW)) + euSize (ρ rW))).reverse) ++
        encodeQuantumGates (compile m
          (euStepG (ρ rP) (ρ rP + (ρ rW + 1)) (ρ rP + 2 * (ρ rW + 1)) (ρ rP + 3 * (ρ rW + 1))
            (ρ rP + 4 * (ρ rW + 1)) (ρ rQb) (ρ rW) (ρ rP + invLoopOff (ρ rW))).reverse) =
        encodeQuantumGates (compile m
          (euLoopG (ρ rQb) (ρ rW) (ρ rP) (k + 1) (ρ rP + invLoopOff (ρ rW))).reverse) := by
      simp only [euLoopG, List.reverse_append, encodeQuantumGates_compile_append]
    rw [hout] at hseq
    have hif := runs_ifZ_nz (t := .skip) (by rw [hlo rT hT, ht]; exact Nat.succ_ne_zero k) hseq
    refine ⟨ρ6,
      fun i hi => by
        rw [hρ6, setR38_ne (by omega), hρ5]
        have hi12 : 12 ≤ i.val := by omega
        simp only [patchHi, hi12, ↓reduceDIte]
        exact hσ5_z ⟨i.val - 12, by omega⟩ (by dsimp; omega),
      h6_lo,
      by rw [hρ6, setR38_ne (by decide), hρ5]; exact hσ5_0,
      hσ6_1, hσ6_2, hσ6_3, hσ6_4, hσ6_5, hσ6_6, ?_⟩
    rw [h1_13, h2_lo rT hT, ht, h5_lo rP hP] at hif
    refine runs_mono ?_ hif
    have hmain := cfRevLoop_cost_le k (ρ rW) m
    exact cfRevLoop_wrap_le m _ _ _ _ _ _ _ hmain hres_le (by omega) (by omega)

/-- Reverse half of `cfDenomCleanG`: emits `(cfDenomFwdG Cb Qb w t p).reverse` and restores `ρ`. -/
private def emitCfRevPart (rCb rT rP : Fin 38) : Stmt 37 :=
  .seq (.ifZ rT .skip (emitCfRevLoopNonzero rT rP))
  (.seq (addCopies rCb 19 26 1)
  (.seq (shiftStmt 12 (emitInvInitRevAt 7 3 2 4))
  (.seq (zeroReg 19)
  (.seq (zeroReg 17)
  (.seq (zeroReg 16)
  (.seq (zeroReg 15)
  (.seq (zeroReg 14)
        (zeroReg 13))))))))

private theorem emitCfRevPart_spec {m : Nat} {w : List OutSym}
    (rCb rQb rW rT rP : Fin 38) (hCb : rCb.val < 12)
    (hT : rT.val < 12) (hP : rP.val < 12)
    (ρ ρ' : Regs 37) (pos : Nat) (hz : ZeroFrom 12 ρ) (hz' : ZeroFrom 19 ρ')
    (hlo : ∀ i : Fin 38, i.val < 12 → ρ' i = ρ i)
    (h12 : ρ' 12 = 0) (h13 : ρ' 13 = ρ rW) (h14 : ρ' 14 = ρ rW + 1)
    (h15 : ρ' 15 = ρ rQb)
    (h16 : ρ' 16 = euBase (ρ rW) (ρ rP) (ρ rT) (ρ rP + invLoopOff (ρ rW)))
    (h17 : ρ' 17 = ρ rP + cfSize (ρ rW) (ρ rT)) (h18 : ρ' 18 = 0)
    (hCbm : ρ rCb + (ρ rW + 1) ≤ m) (hQbm : ρ rQb + (ρ rW + 1) ≤ m)
    (hPm : ρ rP + cfSize (ρ rW) (ρ rT) ≤ m) (hTm : ρ rT ≤ m)
    (hCbP : Out (ρ rCb) (ρ rW + 1) (ρ rP) (cfSize (ρ rW) (ρ rT)))
    (hQbP : Out (ρ rQb) (ρ rW + 1) (ρ rP) (cfSize (ρ rW) (ρ rT))) :
    Runs w (emitCfRevPart rCb rT rP) ρ' pos ρ pos
      (ρ rT * ((ρ rW + 1) * ((ρ rW + 1) * (12192 * m + 2130) + 16300 * m + 8350) +
        17800 * m + 11400) + (ρ rW + 1) * (900 * m + 400) + 1650 * m + 1010)
      (encodeQuantumGates (compile m (cfDenomFwdG (ρ rCb) (ρ rQb) (ρ rW) (ρ rT) (ρ rP)).reverse)) := by
  have his : invStateSize (ρ rW) = 4 * (ρ rW + 1) + 1 := rfl
  have hio : invLoopOff (ρ rW) = 4 * (ρ rW + 1) + 1 := rfl
  have hcfs : cfSize (ρ rW) (ρ rT) = 4 * (ρ rW + 1) + 1 + ρ rT * euSize (ρ rW) := rfl
  have sA := emitCfRevLoopPart_spec (m := m) (w := w) rQb rW rT rP hT hP
    ρ ρ' pos hz' hlo h12 h13 h14 h15 h16 h17 h18 hQbm hPm hTm hQbP
  obtain ⟨ρ6, hz6, h6_lo, h6_12, h6_13, h6_14, h6_15, h6_16, h6_17, h6_18, s1⟩ := sA
  have s2 := addCopies_spec (w := w) rCb 19 26 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide) 1 ρ6 pos (hz6 26 (by decide))
  obtain ⟨ρ7, hρ7⟩ : ∃ x, x = setR ρ6 19 (ρ6 19 + 1 * ρ6 rCb) := ⟨_, rfl⟩; rw [← hρ7] at s2
  let σ7 : Regs 25 := fun i => ρ7 (shiftReg 12 25 i)
  have hσ7_z : ZeroFrom 14 σ7 := fun i hi => by
    simp only [σ7, shiftReg]; rw [hρ7, setR38_ne (by dsimp; omega)]; exact hz6 ⟨12 + i.val, by omega⟩ (by dsimp; omega)
  have hσ7_7 : σ7 7 = ρ rCb := by
    show ρ7 19 = ρ rCb; rw [hρ7, setR_same, hz6 19 (by decide), h6_lo rCb hCb]; omega
  have hσ7_3 : σ7 3 = ρ rQb := by show ρ7 15 = ρ rQb; rw [hρ7, setR38_ne (by decide)]; exact h6_15
  have hσ7_2 : σ7 2 = ρ rW + 1 := by show ρ7 14 = ρ rW + 1; rw [hρ7, setR38_ne (by decide)]; exact h6_14
  have hσ7_4 : σ7 4 = ρ rP := by show ρ7 16 = ρ rP; rw [hρ7, setR38_ne (by decide)]; exact h6_16
  have s3' := emitInvInitRevAt_spec (m := m) (w := w) 7 3 2 4 (by decide) (by decide) (by decide) (by decide)
    σ7 pos hσ7_z
    (by rw [hσ7_7, hσ7_2]; exact hCbm) (by rw [hσ7_3, hσ7_2]; exact hQbm)
    (by rw [hσ7_4, hσ7_2, Nat.add_sub_cancel]; omega) (by rw [hσ7_2]; omega)
    (by rw [hσ7_7, hσ7_2, hσ7_4, Nat.add_sub_cancel]; unfold Out at hCbP ⊢; omega)
    (by rw [hσ7_3, hσ7_2, hσ7_4, Nat.add_sub_cancel]; unfold Out at hQbP ⊢; omega)
  rw [hσ7_7, hσ7_3, hσ7_2, hσ7_4, Nat.add_sub_cancel] at s3'
  have s3 := runs_shiftStmt_self (d := 12) s3' ρ7 (fun _ => rfl)
  have s4 := zeroReg_spec (w := w) (19 : Fin 38) (ρ rCb) ρ7 pos hσ7_7
  obtain ⟨ρ8, hρ8⟩ : ∃ x, x = setR ρ7 19 0 := ⟨_, rfl⟩; rw [← hρ8] at s4
  have s5 := zeroReg_spec (w := w) (17 : Fin 38) (ρ rP + invLoopOff (ρ rW)) ρ8 pos
    (by rw [hρ8, setR38_ne (by decide), hρ7, setR38_ne (by decide)]; exact h6_17)
  obtain ⟨ρ9, hρ9⟩ : ∃ x, x = setR ρ8 17 0 := ⟨_, rfl⟩; rw [← hρ9] at s5
  have s6 := zeroReg_spec (w := w) (16 : Fin 38) (ρ rP) ρ9 pos
    (by rw [hρ9, setR38_ne (by decide), hρ8, setR38_ne (by decide), hρ7, setR38_ne (by decide)]; exact h6_16)
  obtain ⟨ρ10, hρ10⟩ : ∃ x, x = setR ρ9 16 0 := ⟨_, rfl⟩; rw [← hρ10] at s6
  have s7 := zeroReg_spec (w := w) (15 : Fin 38) (ρ rQb) ρ10 pos
    (by rw [hρ10, setR38_ne (by decide), hρ9, setR38_ne (by decide), hρ8, setR38_ne (by decide), hρ7, setR38_ne (by decide)]; exact h6_15)
  obtain ⟨ρ11, hρ11⟩ : ∃ x, x = setR ρ10 15 0 := ⟨_, rfl⟩; rw [← hρ11] at s7
  have s8 := zeroReg_spec (w := w) (14 : Fin 38) (ρ rW + 1) ρ11 pos
    (by rw [hρ11, setR38_ne (by decide), hρ10, setR38_ne (by decide), hρ9, setR38_ne (by decide), hρ8, setR38_ne (by decide), hρ7, setR38_ne (by decide)]; exact h6_14)
  obtain ⟨ρ12, hρ12⟩ : ∃ x, x = setR ρ11 14 0 := ⟨_, rfl⟩; rw [← hρ12] at s8
  have s9 := zeroReg_spec (w := w) (13 : Fin 38) (ρ rW) ρ12 pos
    (by rw [hρ12, setR38_ne (by decide), hρ11, setR38_ne (by decide), hρ10, setR38_ne (by decide), hρ9, setR38_ne (by decide), hρ8, setR38_ne (by decide), hρ7, setR38_ne (by decide)]; exact h6_13)
  have hfin : setR ρ12 13 0 = ρ := by
    funext j
    by_cases hj : j.val < 12
    · rw [setR38_ne (by omega), hρ12, setR38_ne (by omega), hρ11, setR38_ne (by omega),
          hρ10, setR38_ne (by omega), hρ9, setR38_ne (by omega), hρ8, setR38_ne (by omega),
          hρ7, setR38_ne (by omega)]
      exact h6_lo j hj
    · rw [hz j (by omega)]
      by_cases h13j : j = 13
      · subst h13j; simp [setR_same]
      rw [setR_other _ _ h13j, hρ12]
      by_cases h14j : j = 14
      · subst h14j; simp [setR_same]
      rw [setR_other _ _ h14j, hρ11]
      by_cases h15j : j = 15
      · subst h15j; simp [setR_same]
      rw [setR_other _ _ h15j, hρ10]
      by_cases h16j : j = 16
      · subst h16j; simp [setR_same]
      rw [setR_other _ _ h16j, hρ9]
      by_cases h17j : j = 17
      · subst h17j; simp [setR_same]
      rw [setR_other _ _ h17j, hρ8]
      by_cases h19j : j = 19
      · subst h19j; simp [setR_same]
      rw [setR_other _ _ h19j, hρ7, setR_other _ _ h19j]
      by_cases h12j : j = 12
      · subst h12j; exact h6_12
      by_cases h18j : j = 18
      · subst h18j; exact h6_18
      have hge19 : 19 ≤ j.val := by
        have := Fin.val_ne_of_ne h12j; have := Fin.val_ne_of_ne h13j
        have := Fin.val_ne_of_ne h14j; have := Fin.val_ne_of_ne h15j
        have := Fin.val_ne_of_ne h16j; have := Fin.val_ne_of_ne h17j
        have := Fin.val_ne_of_ne h18j; have := Fin.val_ne_of_ne h19j
        change j.val ≠ 12 at *; dsimp at *; omega
      exact hz6 j hge19
  rw [hfin] at s9
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6 (runs_seq s7 (runs_seq s8 s9)))))))
  simp only [List.nil_append, List.append_nil] at hseq
  have hout :
      encodeQuantumGates (compile m (euLoopG (ρ rQb) (ρ rW) (ρ rP) (ρ rT) (ρ rP + invLoopOff (ρ rW))).reverse) ++
      encodeQuantumGates (compile m (invInitG (ρ rCb) (ρ rQb) (ρ rW) (ρ rP)).reverse) =
      encodeQuantumGates (compile m (cfDenomFwdG (ρ rCb) (ρ rQb) (ρ rW) (ρ rT) (ρ rP)).reverse) := by
    unfold cfDenomFwdG; simp only [List.reverse_append, encodeQuantumGates_compile_append]
  rw [hout] at hseq
  have haddW : (ρ rW + 1) * (350 * m + 250) + (ρ rW + 1) * (512 * m + 100) ≤
      (ρ rW + 1) * (900 * m + 400) := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
  rw [h6_lo rCb hCb] at hseq
  have hpm2 : ρ rP + invLoopOff (ρ rW) ≤ m := by omega
  exact runs_mono (by omega) hseq

private theorem cfDenomClean_cost_le (T W m cCopy : Nat) (hc : cCopy ≤ 40) :
    T * (W * (W * (12192 * m + 2076) + 15900 * m + 7950) + 10200 * m + 6760) +
    T * (W * (W * (12192 * m + 2130) + 16300 * m + 8350) + 17800 * m + 11400) +
    (W * (512 * m + 64) + W * (192 * m + cCopy) + W * (900 * m + 400)) ≤
    T * (W * (W * (24384 * m + 4206) + 32200 * m + 16300) + 28000 * m + 18160) +
    W * (1604 * m + 504) := by
  have h1 : T * (W * (W * (12192 * m + 2076) + 15900 * m + 7950) + 10200 * m + 6760) +
      T * (W * (W * (12192 * m + 2130) + 16300 * m + 8350) + 17800 * m + 11400) =
      T * (W * (W * (24384 * m + 4206) + 32200 * m + 16300) + 28000 * m + 18160) := by
    rw [← Nat.mul_add]
    apply congrArg (T * ·)
    have ha : W * (W * (12192 * m + 2076) + 15900 * m + 7950) +
        W * (W * (12192 * m + 2130) + 16300 * m + 8350) =
        W * (W * (24384 * m + 4206) + 32200 * m + 16300) := by
      rw [← Nat.mul_add]; apply congrArg (W * ·)
      have hb : W * (12192 * m + 2076) + W * (12192 * m + 2130) = W * (24384 * m + 4206) := by
        rw [← Nat.mul_add]; apply congrArg (W * ·); omega
      have hc : ∀ x y z : Nat, x + y = z →
          x + 15900 * m + 7950 + (y + 16300 * m + 8350) = z + 32200 * m + 16300 := by intros; omega
      exact hc _ _ _ hb
    have hd : ∀ x y z : Nat, x + y = z →
        x + 10200 * m + 6760 + (y + 17800 * m + 11400) = z + 28000 * m + 18160 := by intros; omega
    exact hd _ _ _ ha
  have h2 : W * (512 * m + 64) + W * (192 * m + cCopy) + W * (900 * m + 400) ≤
      W * (1604 * m + 504) := by
    rw [← Nat.mul_add, ← Nat.mul_add]; exact Nat.mul_le_mul_left W (by omega)
  rw [h1]; exact Nat.add_le_add_left h2 _

private theorem cfDenomClean_wrap_le (m c1 c2 A B C D E F G : Nat)
    (hc1 : c1 ≤ 160) (hc2 : c2 ≤ 120) (h1 : A + B + (C + D + E) ≤ F) (hG : G ≤ m) :
    A + C + 1400 * m + 800 + (1 * (16 * G + 10) + 1 +
      (D + (16 * 2 + c1) * m + 10 * 2 + 2 * 0 + c2 +
        (6 * G + 2 + (B + E + 1650 * m + 1010)))) ≤ F + 3500 * m + 2200 := by
  have hcm : (16 * 2 + c1) * m ≤ 192 * m := Nat.mul_le_mul_right m (by omega)
  omega

/-- State-preserving forward `cfDenomCleanG Cb Qb Tb w t p` emitter (`Stmt 37`, Tier 0 = `0..11`). -/
def emitCfDenomCleanAt (rCb rQb rTb rW rW1 rT rP : Fin 38) : Stmt 37 :=
  .seq (emitCfFwdPart rCb rQb rW rW1 rT rP)
  (.seq (addCopies rTb 19 26 1)
  (.seq (shiftStmt 12 (emitCopyLin 4 7 2 2 0 0 0))
  (.seq (zeroReg 19)
        (emitCfRevPart rCb rT rP))))

theorem emitCfDenomCleanAt_spec {m : Nat} {w : List OutSym}
    (rCb rQb rTb rW rW1 rT rP : Fin 38)
    (hCb : rCb.val < 12) (hQb : rQb.val < 12) (hTb : rTb.val < 12)
    (hW : rW.val < 12) (hW1 : rW1.val < 12) (hT : rT.val < 12) (hP : rP.val < 12)
    (ρ : Regs 37) (pos : Nat) (hz : ZeroFrom 12 ρ)
    (hW1eq : ρ rW1 = ρ rW + 1)
    (hCbm : ρ rCb + (ρ rW + 1) ≤ m) (hQbm : ρ rQb + (ρ rW + 1) ≤ m)
    (hTbm : ρ rTb + (ρ rW + 1) ≤ m) (hPm : ρ rP + cfSize (ρ rW) (ρ rT) ≤ m) (hTm : ρ rT ≤ m)
    (hCbP : Out (ρ rCb) (ρ rW + 1) (ρ rP) (cfSize (ρ rW) (ρ rT)))
    (hQbP : Out (ρ rQb) (ρ rW + 1) (ρ rP) (cfSize (ρ rW) (ρ rT)))
    (hTbP : Out (ρ rTb) (ρ rW + 1) (ρ rP) (cfSize (ρ rW) (ρ rT))) :
    Runs w (emitCfDenomCleanAt rCb rQb rTb rW rW1 rT rP) ρ pos ρ pos
      (ρ rT * ((ρ rW + 1) * ((ρ rW + 1) * (24384 * m + 4206) + 32200 * m + 16300) +
        28000 * m + 18160) + (ρ rW + 1) * (1604 * m + 504) + 3500 * m + 2200)
      (encodeQuantumGates (compile m (cfDenomCleanG (ρ rCb) (ρ rQb) (ρ rTb) (ρ rW) (ρ rT) (ρ rP)))) := by
  have hfwd := emitCfFwdPart_spec (m := m) (w := w) rCb rQb rW rW1 rT rP hCb hQb hW hW1 hT hP
    ρ pos hz hW1eq hCbm hQbm hPm hTm hCbP hQbP
  obtain ⟨ρ1, hz1, h1_lo, h1_12, h1_13, h1_14, h1_15, h1_16, h1_17, h1_18, s1⟩ := hfwd
  have s2 := addCopies_spec (w := w) rTb 19 26 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide) 1 ρ1 pos (hz1 26 (by decide))
  set ρ2 := setR ρ1 19 (ρ1 19 + 1 * ρ1 rTb)
  let σ2 : Regs 25 := fun i => ρ2 (shiftReg 12 25 i)
  have hσ2_z : ZeroFrom 14 σ2 := fun i hi => by
    simp only [σ2, ρ2, shiftReg]; rw [setR38_ne (by dsimp; omega)]; exact hz1 ⟨12 + i.val, by omega⟩ (by dsimp; omega)
  have hσ2_4 : σ2 4 = euBase (ρ rW) (ρ rP) (ρ rT) (ρ rP + invLoopOff (ρ rW)) := by
    show ρ2 16 = _; dsimp only [ρ2]; rw [setR38_ne (by decide)]; exact h1_16
  have hσ2_7 : σ2 7 = ρ rTb := by show ρ2 19 = _; simp [ρ2, setR_same, hz1 19 (by decide), h1_lo rTb hTb]
  have hσ2_2 : σ2 2 = ρ rW + 1 := by show ρ2 14 = _; dsimp only [ρ2]; rw [setR38_ne (by decide)]; exact h1_14
  have hloc := cfRes_loc (ρ rW) (ρ rT) (ρ rP)
  have hres_eq : euBase (ρ rW) (ρ rP) (ρ rT) (ρ rP + invLoopOff (ρ rW)) + 2 * (ρ rW + 1) =
      cfRes (ρ rW) (ρ rT) (ρ rP) := rfl
  have s3' := emitCopyLin_spec (m := m) (w := w) 4 7 2 (by decide) (by decide) (by decide) 2 0 0 0
    σ2 pos hσ2_z
    (by rw [hσ2_4, hσ2_2]; simp only [Nat.add_zero, hres_eq]; omega)
    (by rw [hσ2_7, hσ2_2]; simp only [Nat.zero_mul, Nat.add_zero]; omega)
    (by rw [hσ2_4, hσ2_7, hσ2_2]; simp only [Nat.zero_mul, Nat.add_zero, hres_eq]; unfold Out at hTbP; omega)
  simp only [Nat.zero_mul, Nat.add_zero] at s3'
  rw [hσ2_4, hσ2_7, hσ2_2, hres_eq] at s3'
  have s3 := runs_shiftStmt_self (d := 12) s3' ρ2 (fun _ => rfl)
  have s4 := zeroReg_spec (w := w) (19 : Fin 38) (ρ rTb) ρ2 pos hσ2_7
  have h4_eq : setR ρ2 19 0 = ρ1 := by
    funext j; by_cases hj : j = 19
    · subst hj; simp [setR_same, hz1 19 (by decide)]
    · simp [ρ2, setR_other _ _ hj]
  rw [h4_eq] at s4
  have s5 := emitCfRevPart_spec (m := m) (w := w) rCb rQb rW rT rP hCb hT hP
    ρ ρ1 pos hz hz1 h1_lo h1_12 h1_13 h1_14 h1_15 h1_16 h1_17 h1_18
    hCbm hQbm hPm hTm hCbP hQbP
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 s5)))
  simp only [List.nil_append] at hseq
  have hout :
      encodeQuantumGates (compile m (cfDenomFwdG (ρ rCb) (ρ rQb) (ρ rW) (ρ rT) (ρ rP))) ++
      (encodeQuantumGates (compile m (copyG (cfRes (ρ rW) (ρ rT) (ρ rP)) (ρ rTb) (ρ rW + 1))) ++
       encodeQuantumGates (compile m (cfDenomFwdG (ρ rCb) (ρ rQb) (ρ rW) (ρ rT) (ρ rP)).reverse)) =
      encodeQuantumGates (compile m (cfDenomCleanG (ρ rCb) (ρ rQb) (ρ rTb) (ρ rW) (ρ rT) (ρ rP))) := by
    unfold cfDenomCleanG; simp only [encodeQuantumGates_compile_append, List.append_assoc]
  rw [hout] at hseq
  refine runs_mono ?_ hseq
  rw [h1_lo rTb hTb]
  have hmain := cfDenomClean_cost_le (ρ rT) (ρ rW + 1) m 27 (by omega)
  exact cfDenomClean_wrap_le m 96 70 _ _ _ _ _ _ _ (by omega) (by omega) hmain (by omega)

/-- State-preserving reverse `(cfDenomCleanG Cb Qb Tb w t p).reverse` emitter (`Stmt 37`, Tier 0 = `0..11`). -/
def emitCfDenomCleanRevAt (rCb rQb rTb rW rW1 rT rP : Fin 38) : Stmt 37 :=
  .seq (emitCfFwdPart rCb rQb rW rW1 rT rP)
  (.seq (addCopies rTb 19 26 1)
  (.seq (shiftStmt 12 (emitCopyLinRev 4 7 2 2 0 0 0))
  (.seq (zeroReg 19)
        (emitCfRevPart rCb rT rP))))

theorem emitCfDenomCleanRevAt_spec {m : Nat} {w : List OutSym}
    (rCb rQb rTb rW rW1 rT rP : Fin 38)
    (hCb : rCb.val < 12) (hQb : rQb.val < 12) (hTb : rTb.val < 12)
    (hW : rW.val < 12) (hW1 : rW1.val < 12) (hT : rT.val < 12) (hP : rP.val < 12)
    (ρ : Regs 37) (pos : Nat) (hz : ZeroFrom 12 ρ)
    (hW1eq : ρ rW1 = ρ rW + 1)
    (hCbm : ρ rCb + (ρ rW + 1) ≤ m) (hQbm : ρ rQb + (ρ rW + 1) ≤ m)
    (hTbm : ρ rTb + (ρ rW + 1) ≤ m) (hPm : ρ rP + cfSize (ρ rW) (ρ rT) ≤ m) (hTm : ρ rT ≤ m)
    (hCbP : Out (ρ rCb) (ρ rW + 1) (ρ rP) (cfSize (ρ rW) (ρ rT)))
    (hQbP : Out (ρ rQb) (ρ rW + 1) (ρ rP) (cfSize (ρ rW) (ρ rT)))
    (hTbP : Out (ρ rTb) (ρ rW + 1) (ρ rP) (cfSize (ρ rW) (ρ rT))) :
    Runs w (emitCfDenomCleanRevAt rCb rQb rTb rW rW1 rT rP) ρ pos ρ pos
      (ρ rT * ((ρ rW + 1) * ((ρ rW + 1) * (24384 * m + 4206) + 32200 * m + 16300) +
        28000 * m + 18160) + (ρ rW + 1) * (1604 * m + 504) + 3500 * m + 2200)
      (encodeQuantumGates (compile m (cfDenomCleanG (ρ rCb) (ρ rQb) (ρ rTb) (ρ rW) (ρ rT) (ρ rP)).reverse)) := by
  have hfwd := emitCfFwdPart_spec (m := m) (w := w) rCb rQb rW rW1 rT rP hCb hQb hW hW1 hT hP
    ρ pos hz hW1eq hCbm hQbm hPm hTm hCbP hQbP
  obtain ⟨ρ1, hz1, h1_lo, h1_12, h1_13, h1_14, h1_15, h1_16, h1_17, h1_18, s1⟩ := hfwd
  have s2 := addCopies_spec (w := w) rTb 19 26 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide) 1 ρ1 pos (hz1 26 (by decide))
  set ρ2 := setR ρ1 19 (ρ1 19 + 1 * ρ1 rTb)
  let σ2 : Regs 25 := fun i => ρ2 (shiftReg 12 25 i)
  have hσ2_z : ZeroFrom 14 σ2 := fun i hi => by
    simp only [σ2, ρ2, shiftReg]; rw [setR38_ne (by dsimp; omega)]; exact hz1 ⟨12 + i.val, by omega⟩ (by dsimp; omega)
  have hσ2_4 : σ2 4 = euBase (ρ rW) (ρ rP) (ρ rT) (ρ rP + invLoopOff (ρ rW)) := by
    show ρ2 16 = _; dsimp only [ρ2]; rw [setR38_ne (by decide)]; exact h1_16
  have hσ2_7 : σ2 7 = ρ rTb := by show ρ2 19 = _; simp [ρ2, setR_same, hz1 19 (by decide), h1_lo rTb hTb]
  have hσ2_2 : σ2 2 = ρ rW + 1 := by show ρ2 14 = _; dsimp only [ρ2]; rw [setR38_ne (by decide)]; exact h1_14
  have hloc := cfRes_loc (ρ rW) (ρ rT) (ρ rP)
  have hres_eq : euBase (ρ rW) (ρ rP) (ρ rT) (ρ rP + invLoopOff (ρ rW)) + 2 * (ρ rW + 1) =
      cfRes (ρ rW) (ρ rT) (ρ rP) := rfl
  have s3' := emitCopyLinRev_spec (m := m) (w := w) 4 7 2 (by decide) (by decide) (by decide) 2 0 0 0
    σ2 pos hσ2_z
    (by rw [hσ2_4, hσ2_2]; simp only [Nat.add_zero, hres_eq]; omega)
    (by rw [hσ2_7, hσ2_2]; simp only [Nat.zero_mul, Nat.add_zero]; omega)
    (by rw [hσ2_4, hσ2_7, hσ2_2]; simp only [Nat.zero_mul, Nat.add_zero, hres_eq]; unfold Out at hTbP; omega)
  simp only [Nat.zero_mul, Nat.add_zero] at s3'
  rw [hσ2_4, hσ2_7, hσ2_2, hres_eq] at s3'
  have s3 := runs_shiftStmt_self (d := 12) s3' ρ2 (fun _ => rfl)
  have s4 := zeroReg_spec (w := w) (19 : Fin 38) (ρ rTb) ρ2 pos hσ2_7
  have h4_eq : setR ρ2 19 0 = ρ1 := by
    funext j; by_cases hj : j = 19
    · subst hj; simp [setR_same, hz1 19 (by decide)]
    · simp [ρ2, setR_other _ _ hj]
  rw [h4_eq] at s4
  have s5 := emitCfRevPart_spec (m := m) (w := w) rCb rQb rW rT rP hCb hT hP
    ρ ρ1 pos hz hz1 h1_lo h1_12 h1_13 h1_14 h1_15 h1_16 h1_17 h1_18
    hCbm hQbm hPm hTm hCbP hQbP
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 s5)))
  simp only [List.nil_append] at hseq
  have hout :
      encodeQuantumGates (compile m (cfDenomFwdG (ρ rCb) (ρ rQb) (ρ rW) (ρ rT) (ρ rP))) ++
      (encodeQuantumGates (compile m (copyG (cfRes (ρ rW) (ρ rT) (ρ rP)) (ρ rTb) (ρ rW + 1)).reverse) ++
       encodeQuantumGates (compile m (cfDenomFwdG (ρ rCb) (ρ rQb) (ρ rW) (ρ rT) (ρ rP)).reverse)) =
      encodeQuantumGates (compile m (cfDenomCleanG (ρ rCb) (ρ rQb) (ρ rTb) (ρ rW) (ρ rT) (ρ rP)).reverse) := by
    unfold cfDenomCleanG
    simp only [List.reverse_append, List.reverse_reverse, encodeQuantumGates_compile_append, List.append_assoc]
  rw [hout] at hseq
  refine runs_mono ?_ hseq
  rw [h1_lo rTb hTb]
  have hmain := cfDenomClean_cost_le (ρ rT) (ρ rW + 1) m 40 (by omega)
  exact cfDenomClean_wrap_le m 128 90 _ _ _ _ _ _ _ (by omega) (by omega) hmain (by omega)

/-! ## 2. State-preserving `dec1CleanG` and `(dec1CleanG).reverse` (`Stmt 25`, Tier 0 = `0..12`) -/

private theorem setR26_ne {ρ : Regs 25} {r i : Fin 26} {v : Nat}
    (h : i.val ≠ r.val) : setR ρ r v i = ρ i :=
  setR_other ρ v (Fin.ne_of_val_ne h)

private theorem dec1_offsets (w : Nat) :
    d1OffZ w = 0 ∧ d1OffIsZ w = 1 ∧ d1OffOnes w = 1 * (w + 1) + 1 ∧
    d1OffCar w = 2 * (w + 1) + 1 ∧ d1OffSum w = 3 * (w + 1) + 2 ∧
    d1OffZero w = 4 * (w + 1) + 2 ∧ d1OffRes w = 5 * (w + 1) + 2 ∧
    dec1Size w = 6 * (w + 1) + 2 := by
  unfold dec1Size d1OffRes d1OffZero d1OffSum d1OffCar d1OffOnes d1OffIsZ d1OffZ
  omega

/-- Forward `dec1FwdG Yb w p` emitter (`Stmt 25`, inputs in `0..12`, `ZeroFrom 13`). -/
private def emitDec1FwdAt (rYb rW1 rP : Fin 26) : Stmt 25 :=
  .seq (addCopies rP 13 21 1)
  (.seq (.inc 13)
  (.seq (emitIsZeroAt rYb rP rW1 13)
  (.seq (zeroReg 13)
  (.seq (emitNotLin rP rW1 1 1)
  (.seq (emitAddLin rYb rP rP rP rW1 0 0 1 1 2 1 3 2)
        (emitSelLin rP rP rP rP rW1 0 0 4 2 3 2 5 2))))))

private theorem emitDec1FwdAt_spec {m : Nat} {w : List OutSym}
    (rYb rW1 rP : Fin 26) (hYb : rYb.val < 13) (hW1 : rW1.val < 13) (hP : rP.val < 13)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 13 ρ)
    (hW1pos : 1 ≤ ρ rW1)
    (hYbm : ρ rYb + ρ rW1 ≤ m) (hPm : ρ rP + dec1Size (ρ rW1 - 1) ≤ m)
    (hYbP : Out (ρ rYb) (ρ rW1) (ρ rP) (dec1Size (ρ rW1 - 1))) :
    Runs w (emitDec1FwdAt rYb rW1 rP) ρ pos ρ pos
      (ρ rW1 * (3264 * m + 530) + 3300 * m + 1600)
      (encodeQuantumGates (compile m (dec1FwdG (ρ rYb) (ρ rW1 - 1) (ρ rP)))) := by
  have hw1 : ρ rW1 - 1 + 1 = ρ rW1 := by omega
  have hoff := dec1_offsets (ρ rW1 - 1)
  rw [hw1] at hoff
  have hz14 : ZeroFrom 14 ρ := fun i hi => hz i (by omega)
  have s1 := addCopies_spec (w := w) rP 13 21 (Fin.ne_of_val_ne (by omega)) (Fin.ne_of_val_ne (by omega)) (by decide) 1 ρ pos (hz 21 (by decide))
  set ρ1 := setR ρ 13 (ρ 13 + 1 * ρ rP)
  have s2 : Runs w (.inc (13 : Fin 26)) ρ1 pos (setR ρ1 13 (ρ1 13 + 1)) pos 1 [] :=
    ⟨1, Nat.le_refl _, Exec.inc 13 ρ1 pos⟩
  set ρ2 := setR ρ1 13 (ρ1 13 + 1)
  have h2_z14 : ZeroFrom 14 ρ2 := fun i hi => by
    simp only [ρ2, ρ1]; rw [setR26_ne (by omega), setR26_ne (by omega)]; exact hz i (by omega)
  have h2_lo : ∀ i : Fin 26, i.val < 13 → ρ2 i = ρ i := fun i hi => by
    simp only [ρ2, ρ1]; rw [setR26_ne (by omega), setR26_ne (by omega)]
  have h2_13 : ρ2 13 = ρ rP + 1 := by
    simp only [ρ2, ρ1, setR_same, hz 13 (by decide)]; omega
  have s3 := emitIsZeroAt_spec (m := m) (w := w) rYb rP rW1 13 (by omega) (by omega) (by omega) (by decide)
    ρ2 pos h2_z14
    (by rw [h2_lo rW1 hW1]; exact hW1pos)
    (by rw [h2_lo rYb hYb, h2_lo rW1 hW1]; exact hYbm)
    (by rw [h2_13, h2_lo rW1 hW1]; omega)
    (by rw [h2_lo rP hP]; omega)
    (by rw [h2_lo rYb hYb, h2_lo rW1 hW1, h2_13]; unfold Out at hYbP; omega)
    (by rw [h2_13, h2_lo rW1 hW1, h2_lo rP hP]; omega)
  rw [h2_lo rYb hYb, h2_lo rP hP, h2_lo rW1 hW1, h2_13] at s3
  have s4 := zeroReg_spec (w := w) (13 : Fin 26) (ρ rP + 1) ρ2 pos h2_13
  have h4_eq : setR ρ2 13 0 = ρ := by
    funext j; by_cases hj : j = 13
    · subst hj; simp [setR_same, hz 13 (by decide)]
    · simp [ρ2, ρ1, setR_other _ _ hj]
  rw [h4_eq] at s4
  have s5 := emitNotLin_spec (m := m) (w := w) rP rW1 (by omega) (by omega) 1 1 ρ pos hz14 (by omega)
  have s6 := emitAddLin_spec (m := m) (w := w) rYb rP rP rP rW1
    (by omega) (by omega) (by omega) (by omega) (by omega)
    0 0 1 1 2 1 3 2 ρ pos hz14
    (by omega) (by omega) (by omega) (by omega)
    (by unfold Out at hYbP; omega) (by omega) (by omega)
    (by unfold Out at hYbP; omega) (by omega)
  have s7 := emitSelLin_spec (m := m) (w := w) rP rP rP rP rW1
    (by omega) (by omega) (by omega) (by omega) (by omega)
    0 0 4 2 3 2 5 2 ρ pos hz14
    (by omega) (by omega) (by omega) (by omega)
    (by left; omega) (by omega) (by omega)
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6 s7)))))
  simp only [List.nil_append] at hseq
  have hout :
      encodeQuantumGates (compile m (isZeroG (ρ rYb) (ρ rP) (ρ rW1) (ρ rP + 1))) ++
      (encodeQuantumGates (compile m (notG (ρ rP + 1 * ρ rW1 + 1) (ρ rW1))) ++
       (encodeQuantumGates (compile m (addG (ρ rYb + 0 * ρ rW1 + 0) (ρ rP + 1 * ρ rW1 + 1)
          (ρ rP + 2 * ρ rW1 + 1) (ρ rP + 3 * ρ rW1 + 2) (ρ rW1))) ++
        encodeQuantumGates (compile m (selG (ρ rP + 0 * ρ rW1 + 0) (ρ rP + 4 * ρ rW1 + 2)
          (ρ rP + 3 * ρ rW1 + 2) (ρ rP + 5 * ρ rW1 + 2) (ρ rW1))))) =
      encodeQuantumGates (compile m (dec1FwdG (ρ rYb) (ρ rW1 - 1) (ρ rP))) := by
    unfold dec1FwdG
    simp only [hoff.1, hoff.2.1, hoff.2.2.1, hoff.2.2.2.1, hoff.2.2.2.2.1, hoff.2.2.2.2.2.1,
      hoff.2.2.2.2.2.2.1, hw1, Nat.zero_mul, Nat.one_mul, Nat.add_zero, Nat.add_assoc, encodeQuantumGates_compile_append, List.append_assoc]
  rw [hout] at hseq
  have hmul : ρ rW1 * (768 * m + 120) + ρ rW1 * (96 * m + 17) + ρ rW1 * (1824 * m + 320) + ρ rW1 * (576 * m + 72) ≤
      ρ rW1 * (3264 * m + 530) := by
    rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
  exact runs_mono (by omega) hseq

/-- Reverse `(dec1FwdG Yb w p).reverse` emitter (`Stmt 25`, inputs in `0..12`, `ZeroFrom 13`). -/
private def emitDec1RevAt (rYb rW1 rP : Fin 26) : Stmt 25 :=
  .seq (emitSelLinRev rP rP rP rP rW1 0 0 4 2 3 2 5 2)
  (.seq (emitAddLinRev rYb rP rP rP rW1 0 0 1 1 2 1 3 2)
  (.seq (emitNotLinRev rP rW1 1 1)
  (.seq (addCopies rP 13 21 1)
  (.seq (.inc 13)
  (.seq (emitIsZeroRevAt rYb rP rW1 13)
        (zeroReg 13))))))

private theorem emitDec1RevAt_spec {m : Nat} {w : List OutSym}
    (rYb rW1 rP : Fin 26) (hYb : rYb.val < 13) (hW1 : rW1.val < 13) (hP : rP.val < 13)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 13 ρ)
    (hW1pos : 1 ≤ ρ rW1)
    (hYbm : ρ rYb + ρ rW1 ≤ m) (hPm : ρ rP + dec1Size (ρ rW1 - 1) ≤ m)
    (hYbP : Out (ρ rYb) (ρ rW1) (ρ rP) (dec1Size (ρ rW1 - 1))) :
    Runs w (emitDec1RevAt rYb rW1 rP) ρ pos ρ pos
      (ρ rW1 * (3264 * m + 650) + 3700 * m + 1900)
      (encodeQuantumGates (compile m (dec1FwdG (ρ rYb) (ρ rW1 - 1) (ρ rP)).reverse)) := by
  have hw1 : ρ rW1 - 1 + 1 = ρ rW1 := by omega
  have hoff := dec1_offsets (ρ rW1 - 1)
  rw [hw1] at hoff
  have hz14 : ZeroFrom 14 ρ := fun i hi => hz i (by omega)
  have s1 := emitSelLinRev_spec (m := m) (w := w) rP rP rP rP rW1
    (by omega) (by omega) (by omega) (by omega) (by omega)
    0 0 4 2 3 2 5 2 ρ pos hz14
    (by omega) (by omega) (by omega) (by omega)
    (by left; omega) (by omega) (by omega)
  have s2 := emitAddLinRev_spec (m := m) (w := w) rYb rP rP rP rW1
    (by omega) (by omega) (by omega) (by omega) (by omega)
    0 0 1 1 2 1 3 2 ρ pos hz14
    (by omega) (by omega) (by omega) (by omega)
    (by unfold Out at hYbP; omega) (by omega) (by omega)
    (by unfold Out at hYbP; omega) (by omega)
  have s3 := emitNotLinRev_spec (m := m) (w := w) rP rW1 (by omega) (by omega) 1 1 ρ pos hz14 (by omega)
  have s4 := addCopies_spec (w := w) rP 13 21 (Fin.ne_of_val_ne (by omega)) (Fin.ne_of_val_ne (by omega)) (by decide) 1 ρ pos (hz 21 (by decide))
  set ρ4 := setR ρ 13 (ρ 13 + 1 * ρ rP)
  have s5 : Runs w (.inc (13 : Fin 26)) ρ4 pos (setR ρ4 13 (ρ4 13 + 1)) pos 1 [] :=
    ⟨1, Nat.le_refl _, Exec.inc 13 ρ4 pos⟩
  set ρ5 := setR ρ4 13 (ρ4 13 + 1)
  have h5_z14 : ZeroFrom 14 ρ5 := fun i hi => by
    simp only [ρ5, ρ4]; rw [setR26_ne (by omega), setR26_ne (by omega)]; exact hz i (by omega)
  have h5_lo : ∀ i : Fin 26, i.val < 13 → ρ5 i = ρ i := fun i hi => by
    simp only [ρ5, ρ4]; rw [setR26_ne (by omega), setR26_ne (by omega)]
  have h5_13 : ρ5 13 = ρ rP + 1 := by
    simp only [ρ5, ρ4, setR_same, hz 13 (by decide)]; omega
  have s6 := emitIsZeroRevAt_spec (m := m) (w := w) rYb rP rW1 13 (by omega) (by omega) (by omega) (by decide)
    ρ5 pos h5_z14
    (by rw [h5_lo rW1 hW1]; exact hW1pos)
    (by rw [h5_lo rYb hYb, h5_lo rW1 hW1]; exact hYbm)
    (by rw [h5_13, h5_lo rW1 hW1]; omega)
    (by rw [h5_lo rP hP]; omega)
    (by rw [h5_lo rYb hYb, h5_lo rW1 hW1, h5_13]; unfold Out at hYbP; omega)
    (by rw [h5_13, h5_lo rW1 hW1, h5_lo rP hP]; omega)
  rw [h5_lo rYb hYb, h5_lo rP hP, h5_lo rW1 hW1, h5_13] at s6
  have s7 := zeroReg_spec (w := w) (13 : Fin 26) (ρ rP + 1) ρ5 pos h5_13
  have h7_eq : setR ρ5 13 0 = ρ := by
    funext j; by_cases hj : j = 13
    · subst hj; simp [setR_same, hz 13 (by decide)]
    · simp [ρ5, ρ4, setR_other _ _ hj]
  rw [h7_eq] at s7
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6 s7)))))
  simp only [List.nil_append, List.append_nil] at hseq
  have hout :
      encodeQuantumGates (compile m (selG (ρ rP + 0 * ρ rW1 + 0) (ρ rP + 4 * ρ rW1 + 2)
        (ρ rP + 3 * ρ rW1 + 2) (ρ rP + 5 * ρ rW1 + 2) (ρ rW1)).reverse) ++
      (encodeQuantumGates (compile m (addG (ρ rYb + 0 * ρ rW1 + 0) (ρ rP + 1 * ρ rW1 + 1)
        (ρ rP + 2 * ρ rW1 + 1) (ρ rP + 3 * ρ rW1 + 2) (ρ rW1)).reverse) ++
       (encodeQuantumGates (compile m (notG (ρ rP + 1 * ρ rW1 + 1) (ρ rW1)).reverse) ++
        encodeQuantumGates (compile m (isZeroG (ρ rYb) (ρ rP) (ρ rW1) (ρ rP + 1)).reverse))) =
      encodeQuantumGates (compile m (dec1FwdG (ρ rYb) (ρ rW1 - 1) (ρ rP)).reverse) := by
    unfold dec1FwdG
    simp only [hoff.1, hoff.2.1, hoff.2.2.1, hoff.2.2.2.1, hoff.2.2.2.2.1, hoff.2.2.2.2.2.1,
      hoff.2.2.2.2.2.2.1, hw1, Nat.zero_mul, Nat.one_mul, Nat.add_zero, Nat.add_assoc, List.reverse_append,
      encodeQuantumGates_compile_append, List.append_assoc]
  rw [hout] at hseq
  have hmul : ρ rW1 * (576 * m + 100) + ρ rW1 * (1824 * m + 300) + ρ rW1 * (96 * m + 30) + ρ rW1 * (768 * m + 150) ≤
      ρ rW1 * (3264 * m + 650) := by
    rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
  exact runs_mono (by omega) hseq

/-- State-preserving forward `dec1CleanG Yb Tb w p` emitter (`Stmt 25`, inputs in `0..12`, `ZeroFrom 13`). -/
def emitDec1CleanAt (rYb rTb rW1 rP : Fin 26) : Stmt 25 :=
  .seq (emitDec1FwdAt rYb rW1 rP)
  (.seq (emitCopyLin rP rTb rW1 5 2 0 0)
        (emitDec1RevAt rYb rW1 rP))

theorem emitDec1CleanAt_spec {m : Nat} {w : List OutSym}
    (rYb rTb rW1 rP : Fin 26)
    (hYb : rYb.val < 13) (hTb : rTb.val < 13) (hW1 : rW1.val < 13) (hP : rP.val < 13)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 13 ρ)
    (hW1pos : 1 ≤ ρ rW1)
    (hYbm : ρ rYb + ρ rW1 ≤ m) (hTbm : ρ rTb + ρ rW1 ≤ m)
    (hPm : ρ rP + dec1Size (ρ rW1 - 1) ≤ m)
    (hYbP : Out (ρ rYb) (ρ rW1) (ρ rP) (dec1Size (ρ rW1 - 1)))
    (hTbP : Out (ρ rTb) (ρ rW1) (ρ rP) (dec1Size (ρ rW1 - 1))) :
    Runs w (emitDec1CleanAt rYb rTb rW1 rP) ρ pos ρ pos
      (ρ rW1 * (6720 * m + 1220) + 7300 * m + 3700)
      (encodeQuantumGates (compile m (dec1CleanG (ρ rYb) (ρ rTb) (ρ rW1 - 1) (ρ rP)))) := by
  have hw1 : ρ rW1 - 1 + 1 = ρ rW1 := by omega
  have hoff := dec1_offsets (ρ rW1 - 1)
  rw [hw1] at hoff
  have hz14 : ZeroFrom 14 ρ := fun i hi => hz i (by omega)
  have s1 := emitDec1FwdAt_spec (m := m) (w := w) rYb rW1 rP hYb hW1 hP ρ pos hz hW1pos hYbm hPm hYbP
  have s2 := emitCopyLin_spec (m := m) (w := w) rP rTb rW1 (by omega) (by omega) (by omega) 5 2 0 0 ρ pos hz14
    (by omega) (by omega) (by unfold Out at hTbP; omega)
  have s3 := emitDec1RevAt_spec (m := m) (w := w) rYb rW1 rP hYb hW1 hP ρ pos hz hW1pos hYbm hPm hYbP
  have hseq := runs_seq s1 (runs_seq s2 s3)
  have hout :
      encodeQuantumGates (compile m (dec1FwdG (ρ rYb) (ρ rW1 - 1) (ρ rP))) ++
      (encodeQuantumGates (compile m (copyG (ρ rP + 5 * ρ rW1 + 2) (ρ rTb + 0 * ρ rW1 + 0) (ρ rW1))) ++
       encodeQuantumGates (compile m (dec1FwdG (ρ rYb) (ρ rW1 - 1) (ρ rP)).reverse)) =
      encodeQuantumGates (compile m (dec1CleanG (ρ rYb) (ρ rTb) (ρ rW1 - 1) (ρ rP))) := by
    unfold dec1CleanG
    simp only [hoff.2.2.2.2.2.2.1, hw1, Nat.zero_mul, Nat.add_zero, Nat.add_assoc, encodeQuantumGates_compile_append, List.append_assoc]
  rw [hout] at hseq
  have hmul : ρ rW1 * (3264 * m + 530) + ρ rW1 * (192 * m + 27) + ρ rW1 * (3264 * m + 650) ≤
      ρ rW1 * (6720 * m + 1220) := by
    rw [← Nat.mul_add, ← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
  have hfin : ∀ A B C D : Nat, A + B + C ≤ D →
      A + 3300 * m + 1600 + (B + (16 * (5 + 0) + 96) * m + 10 * (5 + 0) + 2 * (2 + 0) + 70 +
        (C + 3700 * m + 1900)) ≤ D + 7300 * m + 3700 := by intros; omega
  exact runs_mono (hfin _ _ _ _ hmul) hseq

/-- State-preserving reverse `(dec1CleanG Yb Tb w p).reverse` emitter (`Stmt 25`, inputs in `0..12`, `ZeroFrom 13`). -/
def emitDec1CleanRevAt (rYb rTb rW1 rP : Fin 26) : Stmt 25 :=
  .seq (emitDec1FwdAt rYb rW1 rP)
  (.seq (emitCopyLinRev rP rTb rW1 5 2 0 0)
        (emitDec1RevAt rYb rW1 rP))

theorem emitDec1CleanRevAt_spec {m : Nat} {w : List OutSym}
    (rYb rTb rW1 rP : Fin 26)
    (hYb : rYb.val < 13) (hTb : rTb.val < 13) (hW1 : rW1.val < 13) (hP : rP.val < 13)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 13 ρ)
    (hW1pos : 1 ≤ ρ rW1)
    (hYbm : ρ rYb + ρ rW1 ≤ m) (hTbm : ρ rTb + ρ rW1 ≤ m)
    (hPm : ρ rP + dec1Size (ρ rW1 - 1) ≤ m)
    (hYbP : Out (ρ rYb) (ρ rW1) (ρ rP) (dec1Size (ρ rW1 - 1)))
    (hTbP : Out (ρ rTb) (ρ rW1) (ρ rP) (dec1Size (ρ rW1 - 1))) :
    Runs w (emitDec1CleanRevAt rYb rTb rW1 rP) ρ pos ρ pos
      (ρ rW1 * (6720 * m + 1220) + 7300 * m + 3700)
      (encodeQuantumGates (compile m (dec1CleanG (ρ rYb) (ρ rTb) (ρ rW1 - 1) (ρ rP)).reverse)) := by
  have hw1 : ρ rW1 - 1 + 1 = ρ rW1 := by omega
  have hoff := dec1_offsets (ρ rW1 - 1)
  rw [hw1] at hoff
  have hz14 : ZeroFrom 14 ρ := fun i hi => hz i (by omega)
  have s1 := emitDec1FwdAt_spec (m := m) (w := w) rYb rW1 rP hYb hW1 hP ρ pos hz hW1pos hYbm hPm hYbP
  have s2 := emitCopyLinRev_spec (m := m) (w := w) rP rTb rW1 (by omega) (by omega) (by omega) 5 2 0 0 ρ pos hz14
    (by omega) (by omega) (by unfold Out at hTbP; omega)
  have s3 := emitDec1RevAt_spec (m := m) (w := w) rYb rW1 rP hYb hW1 hP ρ pos hz hW1pos hYbm hPm hYbP
  have hseq := runs_seq s1 (runs_seq s2 s3)
  have hout :
      encodeQuantumGates (compile m (dec1FwdG (ρ rYb) (ρ rW1 - 1) (ρ rP))) ++
      (encodeQuantumGates (compile m (copyG (ρ rP + 5 * ρ rW1 + 2) (ρ rTb + 0 * ρ rW1 + 0) (ρ rW1)).reverse) ++
       encodeQuantumGates (compile m (dec1FwdG (ρ rYb) (ρ rW1 - 1) (ρ rP)).reverse)) =
      encodeQuantumGates (compile m (dec1CleanG (ρ rYb) (ρ rTb) (ρ rW1 - 1) (ρ rP)).reverse) := by
    unfold dec1CleanG
    simp only [hoff.2.2.2.2.2.2.1, hw1, Nat.zero_mul, Nat.add_zero, Nat.add_assoc, List.reverse_append,
      List.reverse_reverse, encodeQuantumGates_compile_append, List.append_assoc]
  rw [hout] at hseq
  have hmul : ρ rW1 * (3264 * m + 530) + ρ rW1 * (192 * m + 40) + ρ rW1 * (3264 * m + 650) ≤
      ρ rW1 * (6720 * m + 1220) := by
    rw [← Nat.mul_add, ← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
  have hfin : ∀ A B C D : Nat, A + B + C ≤ D →
      A + 3300 * m + 1600 + (B + (16 * (5 + 0) + 128) * m + 10 * (5 + 0) + 2 * (2 + 0) + 90 +
        (C + 3700 * m + 1900)) ≤ D + 7300 * m + 3700 := by intros; omega
  exact runs_mono (hfin _ _ _ _ hmul) hseq

end PvsBQP.Stage4.RMEmitCF
