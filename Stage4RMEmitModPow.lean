import Stage4OrderAG
import Stage4RMEmitCF

/-!
# Stage 4: Register-Machine Emitters for Modular Binary Exponentiation (`modPowCleanG`)

State-preserving register-machine emitters (zero `sorry`, standard axioms only, default
heartbeats/recDepth) for `Stage4OrderAG.modPowCleanG`:
1. `mulOutG` and `(mulOutG).reverse` (`emitMulOutAt`, `emitMulOutRevAt`, `Stmt 25`).
2. `mpStepG` and `(mpStepG).reverse` (`emitMpStepAt`, `emitMpStepRevAt`, `Stmt 25`).
-/

namespace PvsBQP.Stage4.RMEmitModPow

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

private theorem setR26_ne {ρ : Regs 25} {r i : Fin 26} {v : Nat}
    (h : i.val ≠ r.val) : setR ρ r v i = ρ i :=
  setR_other ρ v (Fin.ne_of_val_ne h)

private theorem fin26_ne_of_lt {a b : Fin 26} (h : a.val < b.val) : a ≠ b :=
  Fin.ne_of_val_ne (Nat.ne_of_lt h)

/-! ## Closed-form arithmetic identities for `mulOutSize`, `mulOutRes`, `mpStepSize` -/

theorem stepSize_closed (W : Nat) : stepSize W = 13 * W + 4 := by
  unfold stepSize modaddSize; omega

theorem mulOutSize_closed (W : Nat) : mulOutSize W W = W + W * (13 * W + 4) := by
  unfold mulOutSize; rw [stepSize_closed]

theorem mulOutRes_closed (W q : Nat) (hW : 1 ≤ W) :
    mulOutRes W W q = q + 7 * W + 2 + (W - 1) * (13 * W + 4) := by
  obtain ⟨w, rfl⟩ : ∃ w, W = w + 1 := ⟨W - 1, by omega⟩
  unfold mulOutRes
  rw [mulRes_eq_succ, stepSize_closed, Nat.add_sub_cancel]
  omega

theorem mpStepSize_closed (w : Nat) :
    mpStepSize w = 3 * (w + 1) + (w + 1) * (26 * (w + 1) + 8) := by
  unfold mpStepSize
  rw [mulOutSize_closed]
  have h2 : (w + 1) * (13 * (w + 1) + 4) + (w + 1) * (13 * (w + 1) + 4) =
      (w + 1) * (26 * (w + 1) + 8) := by
    rw [← Nat.mul_add]; apply congrArg ((w + 1) * ·); omega
  omega

/-! ## 1. State-preserving `mulOutG` and `(mulOutG).reverse` (`Stmt 25`, inputs in `0..6`, `ZeroFrom 7`) -/

/-- State-preserving forward `mulOutG Mb xb W Nr W p` emitter (`Stmt 25`, inputs in `0..6`, `ZeroFrom 7`). -/
def emitMulOutAt (rMb rXb rNr rW1 rP : Fin 26) : Stmt 25 :=
  .seq (addCopies rW1 7 14 1)
  (.seq (addCopies rMb 8 14 1)
  (.seq (addCopies rP 9 14 1)
  (.seq (addCopies rXb 10 14 1)
  (.seq (addCopies rP 11 14 1)
  (.seq (addCopies rW1 11 14 1)
  (.seq (emitMulLoopFwd rNr rW1)
  (.seq (zeroReg 8)
  (.seq (zeroReg 9)
  (.seq (zeroReg 10)
        (zeroReg 11))))))))))

theorem emitMulOutAt_spec {m : Nat} {w : List OutSym}
    (rMb rXb rNr rW1 rP : Fin 26)
    (hMb : rMb.val < 7) (hXb : rXb.val < 7) (hNr : rNr.val < 7) (hW1 : rW1.val < 7) (hP : rP.val < 7)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 7 ρ) (hW1pos : 1 ≤ ρ rW1)
    (hMbm : ρ rMb + ρ rW1 ≤ m) (hXbm : ρ rXb + ρ rW1 ≤ m) (hNrm : ρ rNr + ρ rW1 ≤ m)
    (hPm : ρ rP + mulOutSize (ρ rW1) (ρ rW1) ≤ m)
    (hMbP : Out (ρ rMb) (ρ rW1) (ρ rP) (mulOutSize (ρ rW1) (ρ rW1)))
    (hXbP : Out (ρ rXb) (ρ rW1) (ρ rP) (mulOutSize (ρ rW1) (ρ rW1)))
    (hNrP : Out (ρ rNr) (ρ rW1) (ρ rP) (mulOutSize (ρ rW1) (ρ rW1))) :
    Runs w (emitMulOutAt rMb rXb rNr rW1 rP) ρ pos ρ pos
      (ρ rW1 * (ρ rW1 * (9312 * m + 1556) + 7100 * m + 4000) + 150 * m + 100)
      (encodeQuantumGates (compile m (mulOutG (ρ rMb) (ρ rXb) (ρ rW1) (ρ rNr) (ρ rW1) (ρ rP)))) := by
  have hms : mulOutSize (ρ rW1) (ρ rW1) = ρ rW1 + ρ rW1 * stepSize (ρ rW1) := rfl
  have s1 := addCopies_spec (w := w) rW1 7 14 (fin26_ne_of_lt (by omega)) (fin26_ne_of_lt (by omega)) (by decide) 1 ρ pos (hz 14 (by decide))
  set ρ1 := setR ρ 7 (ρ 7 + 1 * ρ rW1)
  have h1_lo : ∀ i : Fin 26, i.val < 7 → ρ1 i = ρ i := fun i hi => setR26_ne (by omega)
  have s2 := addCopies_spec (w := w) rMb 8 14 (fin26_ne_of_lt (by omega)) (fin26_ne_of_lt (by omega)) (by decide) 1 ρ1 pos
    (by simp [ρ1, setR_other, hz 14 (by decide)])
  set ρ2 := setR ρ1 8 (ρ1 8 + 1 * ρ1 rMb)
  have h2_lo : ∀ i : Fin 26, i.val < 7 → ρ2 i = ρ i := fun i hi => (setR26_ne (by omega)).trans (h1_lo i hi)
  have s3 := addCopies_spec (w := w) rP 9 14 (fin26_ne_of_lt (by omega)) (fin26_ne_of_lt (by omega)) (by decide) 1 ρ2 pos
    (by simp [ρ2, ρ1, setR_other, hz 14 (by decide)])
  set ρ3 := setR ρ2 9 (ρ2 9 + 1 * ρ2 rP)
  have h3_lo : ∀ i : Fin 26, i.val < 7 → ρ3 i = ρ i := fun i hi => (setR26_ne (by omega)).trans (h2_lo i hi)
  have s4 := addCopies_spec (w := w) rXb 10 14 (fin26_ne_of_lt (by omega)) (fin26_ne_of_lt (by omega)) (by decide) 1 ρ3 pos
    (by simp [ρ3, ρ2, ρ1, setR_other, hz 14 (by decide)])
  set ρ4 := setR ρ3 10 (ρ3 10 + 1 * ρ3 rXb)
  have h4_lo : ∀ i : Fin 26, i.val < 7 → ρ4 i = ρ i := fun i hi => (setR26_ne (by omega)).trans (h3_lo i hi)
  have s5 := addCopies_spec (w := w) rP 11 14 (fin26_ne_of_lt (by omega)) (fin26_ne_of_lt (by omega)) (by decide) 1 ρ4 pos
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 14 (by decide)])
  set ρ5 := setR ρ4 11 (ρ4 11 + 1 * ρ4 rP)
  have h5_lo : ∀ i : Fin 26, i.val < 7 → ρ5 i = ρ i := fun i hi => (setR26_ne (by omega)).trans (h4_lo i hi)
  have s6 := addCopies_spec (w := w) rW1 11 14 (fin26_ne_of_lt (by omega)) (fin26_ne_of_lt (by omega)) (by decide) 1 ρ5 pos
    (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 14 (by decide)])
  set ρ6 := setR ρ5 11 (ρ5 11 + 1 * ρ5 rW1)
  have h6_lo : ∀ i : Fin 26, i.val < 7 → ρ6 i = ρ i := fun i hi => (setR26_ne (by omega)).trans (h5_lo i hi)
  have h6_z14 : ZeroFrom 14 ρ6 := fun i hi => by
    simp only [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]
    rw [setR26_ne (by omega), setR26_ne (by omega), setR26_ne (by omega),
        setR26_ne (by omega), setR26_ne (by omega), setR26_ne (by omega)]
    exact hz i (by omega)
  have h6_7 : ρ6 7 = ρ rW1 := by
    simp only [ρ6, ρ5, ρ4, ρ3, ρ2, setR_other _ _ (by decide : (7 : Fin 26) ≠ 11),
      setR_other _ _ (by decide : (7 : Fin 26) ≠ 10), setR_other _ _ (by decide : (7 : Fin 26) ≠ 9),
      setR_other _ _ (by decide : (7 : Fin 26) ≠ 8), ρ1, setR_same, hz 7 (by decide)]; omega
  have h6_8 : ρ6 8 = ρ rMb := by
    have hr := h1_lo rMb hMb
    simp only [ρ6, ρ5, ρ4, ρ3, setR_other _ _ (by decide : (8 : Fin 26) ≠ 11),
      setR_other _ _ (by decide : (8 : Fin 26) ≠ 10), setR_other _ _ (by decide : (8 : Fin 26) ≠ 9),
      ρ2, setR_same, hr, ρ1, setR_other _ _ (by decide : (8 : Fin 26) ≠ 7), hz 8 (by decide)]; omega
  have h6_9 : ρ6 9 = ρ rP := by
    have hr := h2_lo rP hP
    dsimp only [ρ6, ρ5, ρ4, ρ3]
    rw [setR26_ne (by decide), setR26_ne (by decide), setR26_ne (by decide), setR_same, hr]
    have h2_9 : ρ2 9 = 0 := by simp [ρ2, ρ1, setR_other, hz 9 (by decide)]
    rw [h2_9]; omega
  have h6_10 : ρ6 10 = ρ rXb := by
    have hr := h3_lo rXb hXb
    dsimp only [ρ6, ρ5, ρ4]
    rw [setR26_ne (by decide), setR26_ne (by decide), setR_same, hr]
    have h3_10 : ρ3 10 = 0 := by simp [ρ3, ρ2, ρ1, setR_other, hz 10 (by decide)]
    rw [h3_10]; omega
  have h6_11 : ρ6 11 = ρ rP + ρ rW1 := by
    have hrP := h4_lo rP hP; have hrW1 := h5_lo rW1 hW1
    dsimp only [ρ6]; rw [setR_same, hrW1]
    dsimp only [ρ5]; rw [setR_same, hrP]
    have h4_11 : ρ4 11 = 0 := by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 11 (by decide)]
    rw [h4_11]; omega
  have h6_12 : ρ6 12 = 0 := by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 12 (by decide)]
  have h6_13 : ρ6 13 = 0 := by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 13 (by decide)]
  have h7_spec := emitMulLoopFwd_spec (m := m) (w := w) rNr rW1 hNr hW1
    (ρ rW1) (ρ rMb) (ρ rP) (ρ rXb) (ρ rP + ρ rW1) ρ6 pos h6_z14
    (by rw [h6_lo rW1 hW1]; exact hW1pos) h6_7 h6_8 h6_9 h6_10 h6_11 h6_12
    (by rw [h6_lo rW1 hW1]; exact hMbm) (by rw [h6_lo rW1 hW1]; omega)
    (by exact hXbm) (by rw [h6_lo rNr hNr, h6_lo rW1 hW1]; exact hNrm)
    (by rw [h6_lo rW1 hW1]; omega)
    (by rw [h6_lo rW1 hW1]; unfold Out at hMbP ⊢; omega)
    (by rw [h6_lo rW1 hW1]; unfold Out; left; omega)
    (by rw [h6_lo rNr hNr, h6_lo rW1 hW1]; unfold Out at hNrP ⊢; omega)
    (by rw [h6_lo rW1 hW1]; unfold Out at hXbP; omega)
  obtain ⟨ρ7, h7_lo, h7_z14, h7_7, h7_8, h7_9, h7_10, h7_11, h7_12, h7_13, s7⟩ := h7_spec
  rw [h6_lo rW1 hW1] at s7 h7_11; rw [h6_lo rNr hNr] at s7
  have s8 := zeroReg_spec (w := w) (8 : Fin 26) (ρ7 8) ρ7 pos rfl
  obtain ⟨ρ8, hρ8⟩ : ∃ x, x = setR ρ7 8 0 := ⟨_, rfl⟩; rw [← hρ8] at s8
  have s9 := zeroReg_spec (w := w) (9 : Fin 26) (ρ7 9) ρ8 pos (by rw [hρ8, setR26_ne (by decide)])
  obtain ⟨ρ9, hρ9⟩ : ∃ x, x = setR ρ8 9 0 := ⟨_, rfl⟩; rw [← hρ9] at s9
  have s10 := zeroReg_spec (w := w) (10 : Fin 26) (ρ rXb + ρ rW1) ρ9 pos
    (by rw [hρ9, setR26_ne (by decide), hρ8, setR26_ne (by decide)]; exact h7_10)
  obtain ⟨ρ10, hρ10⟩ : ∃ x, x = setR ρ9 10 0 := ⟨_, rfl⟩; rw [← hρ10] at s10
  have s11 := zeroReg_spec (w := w) (11 : Fin 26) (ρ rP + ρ rW1 + ρ rW1 * stepSize (ρ rW1)) ρ10 pos
    (by rw [hρ10, setR26_ne (by decide), hρ9, setR26_ne (by decide), hρ8, setR26_ne (by decide)]; exact h7_11)
  have hfin : setR ρ10 11 0 = ρ := by
    funext j
    by_cases hj : j.val < 7
    · rw [setR26_ne (by omega), hρ10, setR26_ne (by omega), hρ9, setR26_ne (by omega), hρ8, setR26_ne (by omega)]
      exact (h7_lo j hj).trans (h6_lo j hj)
    · rw [hz j (by omega)]
      by_cases h11j : j = 11
      · subst h11j; simp [setR_same]
      rw [setR_other _ _ h11j, hρ10]
      by_cases h10j : j = 10
      · subst h10j; simp [setR_same]
      rw [setR_other _ _ h10j, hρ9]
      by_cases h9j : j = 9
      · subst h9j; simp [setR_same]
      rw [setR_other _ _ h9j, hρ8]
      by_cases h8j : j = 8
      · subst h8j; simp [setR_same]
      rw [setR_other _ _ h8j]
      by_cases h7j : j = 7
      · subst h7j; exact h7_7
      by_cases h12j : j = 12
      · subst h12j; exact h7_12
      by_cases h13j : j = 13
      · subst h13j; exact h7_13.trans h6_13
      have hge14 : 14 ≤ j.val := by
        have := Fin.val_ne_of_ne h7j; have := Fin.val_ne_of_ne h8j
        have := Fin.val_ne_of_ne h9j; have := Fin.val_ne_of_ne h10j
        have := Fin.val_ne_of_ne h11j; have := Fin.val_ne_of_ne h12j
        have := Fin.val_ne_of_ne h13j; dsimp at *; omega
      exact h7_z14 j hge14
  rw [hfin] at s11
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5
    (runs_seq s6 (runs_seq s7 (runs_seq s8 (runs_seq s9 (runs_seq s10 s11)))))))))
  simp only [List.nil_append, List.append_nil] at hseq
  rw [h1_lo rMb hMb, h2_lo rP hP, h3_lo rXb hXb, h4_lo rP hP, h5_lo rW1 hW1] at hseq
  exact runs_mono (by omega) hseq

private theorem mulOutRev_cost_le (w m : Nat) :
    w * ((w + 1) * (9312 * m + 1610) + 7200 * m + 4100) +
    ((w + 1) * (9312 * m + 1610) + 6500 * m + 3600) ≤
    (w + 1) * ((w + 1) * (9312 * m + 1610) + 7200 * m + 4100) := by
  set B := (w + 1) * (9312 * m + 1610) + 7200 * m + 4100
  have h1 : (w + 1) * (9312 * m + 1610) + 6500 * m + 3600 ≤ B := by dsimp only [B]; omega
  calc w * B + ((w + 1) * (9312 * m + 1610) + 6500 * m + 3600)
      ≤ w * B + B := Nat.add_le_add_left h1 _
    _ = (w + 1) * B := by rw [Nat.add_mul w 1 B, Nat.one_mul]

private def emitMulOutRevSetup (rXb rW1 rP : Fin 26) : Stmt 25 :=
  .seq (addCopies rW1 7 14 1)
  (.seq (.dec 7)
  (.seq (addCopies rXb 10 14 1)
  (.seq (addCopies 7 10 14 1)
  (.seq (addCopies rP 11 14 1)
  (.seq (addCopies rW1 11 14 1)
  (.seq (addCopies 7 13 14 1)
        (addMulLinLoop rW1 13 11 13 4)))))))

private theorem emitMulOutRevSetup_spec {m : Nat} {w : List OutSym}
    (rXb rW1 rP : Fin 26) (hXb : rXb.val < 7) (hW1 : rW1.val < 7) (hP : rP.val < 7)
    (ww : Nat) (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 7 ρ) (hww : ρ rW1 = ww + 1)
    (hXbm : ρ rXb + (ww + 1) ≤ m) (hPm : ρ rP + mulOutSize (ww + 1) (ww + 1) ≤ m) :
    ∃ ρ8, (∀ i : Fin 26, i.val < 7 → ρ8 i = ρ i) ∧ ZeroFrom 14 ρ8 ∧
      ρ8 7 = ww ∧ ρ8 8 = 0 ∧ ρ8 9 = 0 ∧ ρ8 10 = ρ rXb + ww ∧
      ρ8 11 = (ρ rP + (ww + 1)) + ww * stepSize (ww + 1) ∧ ρ8 12 = 0 ∧ ρ8 13 = 0 ∧
      Runs w (emitMulOutRevSetup rXb rW1 rP) ρ pos ρ8 pos
        (ww * (13 * (16 * m + 10) + 4 + 10) + 120 * m + 80) [] := by
  have hms : mulOutSize (ww + 1) (ww + 1) = (ww + 1) + (ww + 1) * stepSize (ww + 1) := rfl
  have hst : stepSize (ww + 1) = 13 * (ww + 1) + 4 := stepSize_closed (ww + 1)
  have s1 := addCopies_spec (w := w) rW1 7 14 (fin26_ne_of_lt (by omega)) (fin26_ne_of_lt (by omega)) (by decide) 1 ρ pos (hz 14 (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 7 (ρ 7 + 1 * ρ rW1) := ⟨_, rfl⟩; rw [← hρ1] at s1
  have s2 : Runs w (.dec (7 : Fin 26)) ρ1 pos (setR ρ1 7 (ρ1 7 - 1)) pos 2 [] :=
    ⟨2, Nat.le_refl _, Exec.dec 7 ρ1 pos⟩
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 7 (ρ1 7 - 1) := ⟨_, rfl⟩; rw [← hρ2] at s2
  have h2_lo : ∀ i : Fin 26, i.val < 7 → ρ2 i = ρ i := fun i hi => by
    rw [hρ2, setR26_ne (by omega), hρ1, setR26_ne (by omega)]
  have h2_7 : ρ2 7 = ww := by rw [hρ2, setR_same, hρ1, setR_same, hz 7 (by decide), hww]; omega
  have s3 := addCopies_spec (w := w) rXb 10 14 (fin26_ne_of_lt (by omega)) (fin26_ne_of_lt (by omega)) (by decide) 1 ρ2 pos
    (by rw [hρ2, setR26_ne (by decide), hρ1, setR26_ne (by decide)]; exact hz 14 (by decide))
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 10 (ρ2 10 + 1 * ρ2 rXb) := ⟨_, rfl⟩; rw [← hρ3] at s3
  have s4 := addCopies_spec (w := w) (7 : Fin 26) 10 14 (by decide) (by decide) (by decide) 1 ρ3 pos
    (by rw [hρ3, setR26_ne (by decide), hρ2, setR26_ne (by decide), hρ1, setR26_ne (by decide)]; exact hz 14 (by decide))
  obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 10 (ρ3 10 + 1 * ρ3 7) := ⟨_, rfl⟩; rw [← hρ4] at s4
  have s5 := addCopies_spec (w := w) rP 11 14 (fin26_ne_of_lt (by omega)) (fin26_ne_of_lt (by omega)) (by decide) 1 ρ4 pos
    (by rw [hρ4, setR26_ne (by decide), hρ3, setR26_ne (by decide), hρ2, setR26_ne (by decide), hρ1, setR26_ne (by decide)]; exact hz 14 (by decide))
  obtain ⟨ρ5, hρ5⟩ : ∃ x, x = setR ρ4 11 (ρ4 11 + 1 * ρ4 rP) := ⟨_, rfl⟩; rw [← hρ5] at s5
  have s6 := addCopies_spec (w := w) rW1 11 14 (fin26_ne_of_lt (by omega)) (fin26_ne_of_lt (by omega)) (by decide) 1 ρ5 pos
    (by rw [hρ5, setR26_ne (by decide), hρ4, setR26_ne (by decide), hρ3, setR26_ne (by decide), hρ2, setR26_ne (by decide), hρ1, setR26_ne (by decide)]; exact hz 14 (by decide))
  obtain ⟨ρ6, hρ6⟩ : ∃ x, x = setR ρ5 11 (ρ5 11 + 1 * ρ5 rW1) := ⟨_, rfl⟩; rw [← hρ6] at s6
  have s7 := addCopies_spec (w := w) (7 : Fin 26) 13 14 (by decide) (by decide) (by decide) 1 ρ6 pos
    (by rw [hρ6, setR26_ne (by decide), hρ5, setR26_ne (by decide), hρ4, setR26_ne (by decide), hρ3, setR26_ne (by decide), hρ2, setR26_ne (by decide), hρ1, setR26_ne (by decide)]; exact hz 14 (by decide))
  obtain ⟨ρ7, hρ7⟩ : ∃ x, x = setR ρ6 13 (ρ6 13 + 1 * ρ6 7) := ⟨_, rfl⟩; rw [← hρ7] at s7
  have h7_lo : ∀ i : Fin 26, i.val < 7 → ρ7 i = ρ i := fun i hi => by
    rw [hρ7, setR26_ne (by omega), hρ6, setR26_ne (by omega), hρ5, setR26_ne (by omega),
        hρ4, setR26_ne (by omega), hρ3, setR26_ne (by omega)]; exact h2_lo i hi
  have h7_z14 : ZeroFrom 14 ρ7 := fun i hi => by
    rw [hρ7, setR26_ne (by omega), hρ6, setR26_ne (by omega), hρ5, setR26_ne (by omega),
        hρ4, setR26_ne (by omega), hρ3, setR26_ne (by omega), hρ2, setR26_ne (by omega), hρ1, setR26_ne (by omega)]
    exact hz i (by omega)
  have h7_7 : ρ7 7 = ww := by
    rw [hρ7, setR26_ne (by decide), hρ6, setR26_ne (by decide), hρ5, setR26_ne (by decide),
        hρ4, setR26_ne (by decide), hρ3, setR26_ne (by decide)]; exact h2_7
  have h6_7 : ρ6 7 = ww := by
    rw [hρ6, setR26_ne (by decide), hρ5, setR26_ne (by decide), hρ4, setR26_ne (by decide),
        hρ3, setR26_ne (by decide)]; exact h2_7
  have h7_13 : ρ7 13 = ww := by
    rw [hρ7, setR_same, h6_7]
    have h6_13 : ρ6 13 = 0 := by
      rw [hρ6, setR26_ne (by decide), hρ5, setR26_ne (by decide), hρ4, setR26_ne (by decide),
          hρ3, setR26_ne (by decide), hρ2, setR26_ne (by decide), hρ1, setR26_ne (by decide)]; exact hz 13 (by decide)
    rw [h6_13]; omega
  have h5_W1 : ρ5 rW1 = ww + 1 := by
    rw [hρ5, setR26_ne (by omega), hρ4, setR26_ne (by omega), hρ3, setR26_ne (by omega), h2_lo rW1 hW1, hww]
  have h4_P : ρ4 rP = ρ rP := by
    rw [hρ4, setR26_ne (by omega), hρ3, setR26_ne (by omega)]; exact h2_lo rP hP
  have h7_11 : ρ7 11 = ρ rP + (ww + 1) := by
    have h4_11 : ρ4 11 = 0 := by
      rw [hρ4, setR26_ne (by decide), hρ3, setR26_ne (by decide), hρ2, setR26_ne (by decide), hρ1, setR26_ne (by decide)]; exact hz 11 (by decide)
    rw [hρ7, setR26_ne (by decide), hρ6, setR_same, h5_W1, hρ5, setR_same, h4_11, h4_P]; omega
  have s8 := addMulLinLoop_spec (m := m) (w := w) rW1 13 11 (by omega) (by decide) (by decide) (by decide)
    13 4 ww (ρ rP + (ww + 1)) ρ7 pos h7_z14 h7_13 h7_11 (by rw [h7_lo rW1 hW1, hww]; omega)
  obtain ⟨ρ8, hρ8⟩ : ∃ x, x = setR (setR ρ7 11 (ρ rP + (ww + 1) + ww * (13 * ρ7 rW1 + 4))) 13 0 := ⟨_, rfl⟩
  rw [← hρ8] at s8
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6 (runs_seq s7 s8))))))
  simp only [List.nil_append] at hseq
  have h3_7 : ρ3 7 = ww := by rw [hρ3, setR26_ne (by decide)]; exact h2_7
  rw [hww, h2_lo rXb hXb, h3_7, h4_P, h5_W1, h6_7] at hseq
  refine ⟨ρ8,
    fun i hi => by rw [hρ8, setR26_ne (by omega), setR26_ne (by omega)]; exact h7_lo i hi,
    fun i hi => by rw [hρ8, setR26_ne (by omega), setR26_ne (by omega)]; exact h7_z14 i hi,
    by rw [hρ8, setR26_ne (by decide), setR26_ne (by decide)]; exact h7_7,
    by rw [hρ8, setR26_ne (by decide), setR26_ne (by decide), hρ7, setR26_ne (by decide),
        hρ6, setR26_ne (by decide), hρ5, setR26_ne (by decide), hρ4, setR26_ne (by decide),
        hρ3, setR26_ne (by decide), hρ2, setR26_ne (by decide), hρ1, setR26_ne (by decide)]; exact hz 8 (by decide),
    by rw [hρ8, setR26_ne (by decide), setR26_ne (by decide), hρ7, setR26_ne (by decide),
        hρ6, setR26_ne (by decide), hρ5, setR26_ne (by decide), hρ4, setR26_ne (by decide),
        hρ3, setR26_ne (by decide), hρ2, setR26_ne (by decide), hρ1, setR26_ne (by decide)]; exact hz 9 (by decide),
    by rw [hρ8, setR26_ne (by decide), setR26_ne (by decide), hρ7, setR26_ne (by decide),
        hρ6, setR26_ne (by decide), hρ5, setR26_ne (by decide), hρ4, setR_same, h3_7]
       have h3_10 : ρ3 10 = ρ rXb := by
         rw [hρ3, setR_same, h2_lo rXb hXb, hρ2, setR26_ne (by decide), hρ1, setR26_ne (by decide), hz 10 (by decide)]; omega
       rw [h3_10]; omega,
    by rw [hρ8, setR26_ne (by decide), setR_same, h7_lo rW1 hW1, hww, hst],
    by rw [hρ8, setR26_ne (by decide), setR26_ne (by decide), hρ7, setR26_ne (by decide),
        hρ6, setR26_ne (by decide), hρ5, setR26_ne (by decide), hρ4, setR26_ne (by decide),
        hρ3, setR26_ne (by decide), hρ2, setR26_ne (by decide), hρ1, setR26_ne (by decide)]; exact hz 12 (by decide),
    by rw [hρ8, setR_same],
    runs_mono (by omega) hseq⟩

/-- State-preserving reverse `(mulOutG Mb xb W Nr W p).reverse` emitter
    (`Stmt 25`, inputs in `0..6`, `ZeroFrom 7`). -/
def emitMulOutRevAt (rMb rXb rNr rW1 rP : Fin 26) : Stmt 25 :=
  .seq (emitMulOutRevSetup rXb rW1 rP)
  (.seq (emitMulLoopRevTail rNr rW1)
  (.seq (addCopies rMb 8 14 1)
  (.seq (addCopies rP 9 14 1)
  (.seq (addCopies 11 13 14 1)
  (.seq (emitMulStepRevEmit rNr rW1)
  (.seq (zeroReg 8)
  (.seq (zeroReg 9)
  (.seq (zeroReg 10)
  (.seq (zeroReg 11)
        (zeroReg 13))))))))))

theorem emitMulOutRevAt_spec {m : Nat} {w : List OutSym}
    (rMb rXb rNr rW1 rP : Fin 26)
    (hMb : rMb.val < 7) (hXb : rXb.val < 7) (hNr : rNr.val < 7) (hW1 : rW1.val < 7) (hP : rP.val < 7)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 7 ρ) (hW1pos : 1 ≤ ρ rW1)
    (hMbm : ρ rMb + ρ rW1 ≤ m) (hXbm : ρ rXb + ρ rW1 ≤ m) (hNrm : ρ rNr + ρ rW1 ≤ m)
    (hPm : ρ rP + mulOutSize (ρ rW1) (ρ rW1) ≤ m)
    (hMbP : Out (ρ rMb) (ρ rW1) (ρ rP) (mulOutSize (ρ rW1) (ρ rW1)))
    (hXbP : Out (ρ rXb) (ρ rW1) (ρ rP) (mulOutSize (ρ rW1) (ρ rW1)))
    (hNrP : Out (ρ rNr) (ρ rW1) (ρ rP) (mulOutSize (ρ rW1) (ρ rW1))) :
    Runs w (emitMulOutRevAt rMb rXb rNr rW1 rP) ρ pos ρ pos
      (ρ rW1 * (ρ rW1 * (9312 * m + 1610) + 7500 * m + 4300) + 260 * m + 150)
      (encodeQuantumGates (compile m (mulOutG (ρ rMb) (ρ rXb) (ρ rW1) (ρ rNr) (ρ rW1) (ρ rP)).reverse)) := by
  obtain ⟨ww, hww⟩ : ∃ ww, ρ rW1 = ww + 1 := ⟨ρ rW1 - 1, by omega⟩
  rw [hww] at hMbm hXbm hNrm hPm hMbP hXbP hNrP
  have hms : mulOutSize (ww + 1) (ww + 1) = (ww + 1) + (ww + 1) * stepSize (ww + 1) := rfl
  have hkmul : (ww + 1) * stepSize (ww + 1) = stepSize (ww + 1) + ww * stepSize (ww + 1) := by
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
  have hst_ge : ww + 1 ≤ (ww + 1) * stepSize (ww + 1) := Nat.le_mul_of_pos_right _ (by rw [stepSize_closed]; omega)
  obtain ⟨ρ8, h8_lo, h8_z14, h8_7, h8_8, h8_9, h8_10, h8_11, h8_12, h8_13, sSetup⟩ :=
    emitMulOutRevSetup_spec (m := m) (w := w) rXb rW1 rP hXb hW1 hP ww ρ pos hz hww hXbm hPm
  have s9_spec := emitMulLoopRevTail_spec (m := m) (w := w) rNr rW1 hNr hW1
    ww (ρ rXb) (ρ rP + (ww + 1)) ρ8 pos h8_z14
    (by rw [h8_lo rW1 hW1]; exact hW1pos) h8_7 h8_8 h8_9 h8_10
    (by rw [h8_lo rW1 hW1, hww]; exact h8_11) h8_12 h8_13
    (by omega) (by rw [h8_lo rNr hNr, h8_lo rW1 hW1, hww]; exact hNrm)
    (by rw [h8_lo rW1 hW1, hww]; omega)
    (by rw [h8_lo rNr hNr, h8_lo rW1 hW1, hww]; unfold Out at hNrP ⊢; omega)
    (by rw [h8_lo rW1 hW1, hww]; unfold Out at hXbP; omega)
  obtain ⟨ρ9, h9_lo, h9_z14, h9_7, h9_8, h9_9, h9_10, h9_11, h9_12, h9_13, s9⟩ := s9_spec
  rw [h8_lo rW1 hW1, hww] at s9; rw [h8_lo rNr hNr] at s9
  have h9_lo' : ∀ i : Fin 26, i.val < 7 → ρ9 i = ρ i := fun i hi => (h9_lo i hi).trans (h8_lo i hi)
  have s10 := addCopies_spec (w := w) rMb 8 14 (fin26_ne_of_lt (by omega)) (fin26_ne_of_lt (by omega)) (by decide) 1 ρ9 pos (h9_z14 14 (by decide))
  obtain ⟨ρ10, hρ10⟩ : ∃ x, x = setR ρ9 8 (ρ9 8 + 1 * ρ9 rMb) := ⟨_, rfl⟩; rw [← hρ10] at s10
  have s11 := addCopies_spec (w := w) rP 9 14 (fin26_ne_of_lt (by omega)) (fin26_ne_of_lt (by omega)) (by decide) 1 ρ10 pos
    (by rw [hρ10, setR26_ne (by decide)]; exact h9_z14 14 (by decide))
  obtain ⟨ρ11, hρ11⟩ : ∃ x, x = setR ρ10 9 (ρ10 9 + 1 * ρ10 rP) := ⟨_, rfl⟩; rw [← hρ11] at s11
  have s12 := addCopies_spec (w := w) (11 : Fin 26) 13 14 (by decide) (by decide) (by decide) 1 ρ11 pos
    (by rw [hρ11, setR26_ne (by decide), hρ10, setR26_ne (by decide)]; exact h9_z14 14 (by decide))
  obtain ⟨ρ12, hρ12⟩ : ∃ x, x = setR ρ11 13 (ρ11 13 + 1 * ρ11 11) := ⟨_, rfl⟩; rw [← hρ12] at s12
  have h12_lo : ∀ i : Fin 26, i.val < 7 → ρ12 i = ρ i := fun i hi => by
    rw [hρ12, setR26_ne (by omega), hρ11, setR26_ne (by omega), hρ10, setR26_ne (by omega)]; exact h9_lo' i hi
  have h12_z14 : ZeroFrom 14 ρ12 := fun i hi => by
    rw [hρ12, setR26_ne (by omega), hρ11, setR26_ne (by omega), hρ10, setR26_ne (by omega)]; exact h9_z14 i hi
  have h12_8 : ρ12 8 = ρ rMb := by
    rw [hρ12, setR26_ne (by decide), hρ11, setR26_ne (by decide), hρ10, setR_same, h9_8, h9_lo' rMb hMb]; omega
  have h12_9 : ρ12 9 = ρ rP := by
    rw [hρ12, setR26_ne (by decide), hρ11, setR_same, hρ10, setR26_ne (by decide), setR26_ne (by omega), h9_9, h9_lo' rP hP]; omega
  have h12_10 : ρ12 10 = ρ rXb := by
    rw [hρ12, setR26_ne (by decide), hρ11, setR26_ne (by decide), hρ10, setR26_ne (by decide)]; exact h9_10
  have h12_11 : ρ12 11 = ρ rP + (ww + 1) := by
    rw [hρ12, setR26_ne (by decide), hρ11, setR26_ne (by decide), hρ10, setR26_ne (by decide)]; exact h9_11
  have h12_12 : ρ12 12 = 0 := by
    rw [hρ12, setR26_ne (by decide), hρ11, setR26_ne (by decide), hρ10, setR26_ne (by decide)]; exact h9_12
  have h12_13 : ρ12 13 = ρ rP + (ww + 1) := by
    rw [hρ12, setR_same, hρ11, setR26_ne (by decide), setR26_ne (by decide),
        hρ10, setR26_ne (by decide), setR26_ne (by decide), h9_13, h9_11]; omega
  have s13 := emitMulStepRevEmit_spec (m := m) (w := w) rNr rW1 hNr hW1 ρ12 pos h12_z14 h12_12
    (by rw [h12_lo rW1 hW1]; exact hW1pos)
    (by rw [h12_8, h12_lo rW1 hW1, hww]; exact hMbm)
    (by rw [h12_9, h12_lo rW1 hW1, hww]; omega)
    (by rw [h12_10]; omega)
    (by rw [h12_lo rNr hNr, h12_lo rW1 hW1, hww]; exact hNrm)
    (by rw [h12_13, h12_lo rW1 hW1, hww]; omega)
    (by rw [h12_8, h12_13, h12_lo rW1 hW1, hww]; unfold Out at hMbP ⊢; omega)
    (by rw [h12_9, h12_13, h12_lo rW1 hW1, hww]; unfold Out; left; omega)
    (by rw [h12_lo rNr hNr, h12_13, h12_lo rW1 hW1, hww]; unfold Out at hNrP ⊢; omega)
    (by rw [h12_10, h12_13, h12_lo rW1 hW1, hww]; unfold Out at hXbP; omega)
  rw [h12_lo rW1 hW1, hww, h12_8, h12_9, h12_10, h12_13] at s13; rw [h12_lo rNr hNr] at s13
  have s14 := zeroReg_spec (w := w) (8 : Fin 26) (ρ rMb) ρ12 pos h12_8
  obtain ⟨ρ14, hρ14⟩ : ∃ x, x = setR ρ12 8 0 := ⟨_, rfl⟩; rw [← hρ14] at s14
  have s15 := zeroReg_spec (w := w) (9 : Fin 26) (ρ rP) ρ14 pos (by rw [hρ14, setR26_ne (by decide)]; exact h12_9)
  obtain ⟨ρ15, hρ15⟩ : ∃ x, x = setR ρ14 9 0 := ⟨_, rfl⟩; rw [← hρ15] at s15
  have s16 := zeroReg_spec (w := w) (10 : Fin 26) (ρ rXb) ρ15 pos
    (by rw [hρ15, setR26_ne (by decide), hρ14, setR26_ne (by decide)]; exact h12_10)
  obtain ⟨ρ16, hρ16⟩ : ∃ x, x = setR ρ15 10 0 := ⟨_, rfl⟩; rw [← hρ16] at s16
  have s17 := zeroReg_spec (w := w) (11 : Fin 26) (ρ rP + (ww + 1)) ρ16 pos
    (by rw [hρ16, setR26_ne (by decide), hρ15, setR26_ne (by decide), hρ14, setR26_ne (by decide)]; exact h12_11)
  obtain ⟨ρ17, hρ17⟩ : ∃ x, x = setR ρ16 11 0 := ⟨_, rfl⟩; rw [← hρ17] at s17
  have s18 := zeroReg_spec (w := w) (13 : Fin 26) (ρ rP + (ww + 1)) ρ17 pos
    (by rw [hρ17, setR26_ne (by decide), hρ16, setR26_ne (by decide), hρ15, setR26_ne (by decide), hρ14, setR26_ne (by decide)]; exact h12_13)
  have hfin : setR ρ17 13 0 = ρ := by
    funext j
    by_cases hj : j.val < 7
    · rw [setR26_ne (by omega), hρ17, setR26_ne (by omega), hρ16, setR26_ne (by omega),
          hρ15, setR26_ne (by omega), hρ14, setR26_ne (by omega)]; exact h12_lo j hj
    · rw [hz j (by omega)]
      by_cases h13j : j = 13
      · subst h13j; simp [setR_same]
      rw [setR_other _ _ h13j, hρ17]
      by_cases h11j : j = 11
      · subst h11j; simp [setR_same]
      rw [setR_other _ _ h11j, hρ16]
      by_cases h10j : j = 10
      · subst h10j; simp [setR_same]
      rw [setR_other _ _ h10j, hρ15]
      by_cases h9j : j = 9
      · subst h9j; simp [setR_same]
      rw [setR_other _ _ h9j, hρ14]
      by_cases h8j : j = 8
      · subst h8j; simp [setR_same]
      rw [setR_other _ _ h8j]
      by_cases h7j : j = 7
      · subst h7j; rw [hρ12, setR26_ne (by decide), hρ11, setR26_ne (by decide), hρ10, setR26_ne (by decide)]; exact h9_7
      by_cases h12j : j = 12
      · subst h12j; exact h12_12
      have hge14 : 14 ≤ j.val := by
        have := Fin.val_ne_of_ne h7j; have := Fin.val_ne_of_ne h8j
        have := Fin.val_ne_of_ne h9j; have := Fin.val_ne_of_ne h10j
        have := Fin.val_ne_of_ne h11j; have := Fin.val_ne_of_ne h12j
        have := Fin.val_ne_of_ne h13j; dsimp at *; omega
      exact h12_z14 j hge14
  rw [hfin] at s18
  have hseq := runs_seq sSetup (runs_seq s9 (runs_seq s10 (runs_seq s11 (runs_seq s12
    (runs_seq s13 (runs_seq s14 (runs_seq s15 (runs_seq s16 (runs_seq s17 s18)))))))))
  simp only [List.nil_append, List.append_nil] at hseq
  have hout :
      encodeQuantumGates (compile m
        (mulLoopG (ρ rNr) (ww + 1) (ρ rP + (ww + 1) + 12 * (ww + 1) + 4)
          (ρ rP + (ww + 1) + 6 * (ww + 1) + 2) (ρ rXb + 1) ww
          (ρ rP + (ww + 1) + stepSize (ww + 1))).reverse) ++
      encodeQuantumGates (compile m
        (ccopyG (ρ rXb) (ρ rMb) (ρ rP + (ww + 1)) (ww + 1) ++
         modaddG (ρ rP) (ρ rP + (ww + 1)) (ρ rNr) (ww + 1) (ρ rP + (ww + 1) + (ww + 1)) ++
         modaddG (ρ rMb) (ρ rMb) (ρ rNr) (ww + 1)
           (ρ rP + (ww + 1) + (ww + 1) + modaddSize (ww + 1))).reverse) =
      encodeQuantumGates (compile m (mulOutG (ρ rMb) (ρ rXb) (ρ rW1) (ρ rNr) (ρ rW1) (ρ rP)).reverse) := by
    rw [hww]; unfold mulOutG; dsimp only [mulLoopG]
    have h1 : ρ rP + (ww + 1) + (ww + 1) + 5 * (ww + 1) + 2 = ρ rP + (ww + 1) + 6 * (ww + 1) + 2 := by omega
    have h2 : ρ rP + (ww + 1) + (ww + 1) + modaddSize (ww + 1) + 5 * (ww + 1) + 2 =
        ρ rP + (ww + 1) + 12 * (ww + 1) + 4 := by unfold modaddSize; omega
    rw [h1, h2]
    simp only [List.reverse_append, encodeQuantumGates_compile_append, List.append_assoc]
  rw [hout] at hseq
  have h10_P : ρ10 rP = ρ rP := by rw [hρ10, setR26_ne (by omega)]; exact h9_lo' rP hP
  have h11_11 : ρ11 11 = ρ rP + (ww + 1) := by
    rw [hρ11, setR26_ne (by decide), hρ10, setR26_ne (by decide)]; exact h9_11
  rw [h9_lo' rMb hMb, h10_P, h11_11] at hseq
  have hmain := mulOutRev_cost_le ww m
  have hloop_le : ww * (13 * (16 * m + 10) + 4 + 10) ≤ (ww + 1) * (300 * m + 200) := by
    calc ww * (13 * (16 * m + 10) + 4 + 10)
        ≤ (ww + 1) * (13 * (16 * m + 10) + 4 + 10) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ (ww + 1) * (300 * m + 200) := Nat.mul_le_mul_left _ (by omega)
  have hcomb : (ww + 1) * ((ww + 1) * (9312 * m + 1610) + 7200 * m + 4100) +
      (ww + 1) * (300 * m + 200) =
      (ww + 1) * ((ww + 1) * (9312 * m + 1610) + 7500 * m + 4300) := by
    rw [← Nat.mul_add]; apply congrArg ((ww + 1) * ·); omega
  refine runs_mono ?_ hseq
  rw [hww]
  have htail : ∀ A B C J K : Nat, A + B ≤ C → J ≤ K → C + K = (ww + 1) * ((ww + 1) * (9312 * m + 1610) + 7500 * m + 4300) →
      J + 120 * m + 80 + (A + 2 + (1 * (16 * ρ rMb + 10) + 1 + (1 * (16 * ρ rP + 10) + 1 +
      (1 * (16 * (ρ rP + (ww + 1)) + 10) + 1 + (B + (6 * ρ rMb + 2 + (6 * ρ rP + 2 +
      (6 * ρ rXb + 2 + (6 * (ρ rP + (ww + 1)) + 2 + (6 * (ρ rP + (ww + 1)) + 2)))))))))) ≤
      (ww + 1) * ((ww + 1) * (9312 * m + 1610) + 7500 * m + 4300) + 260 * m + 150 := by intros; omega
  exact htail _ _ _ _ _ hmain hloop_le hcomb

/-! ## 2. State-preserving `mpStepG` and `(mpStepG).reverse` (`Stmt 25`, inputs in `0..5`, `ZeroFrom 6`) -/

/-- Load `mulOutRes (ρ rW1) (ρ rW1) (ρ rQ)` into zeroed reg `6`, preserving `0..5` and `ZeroFrom 7`. -/
private def loadMulOutRes8 (rW1 rQ : Fin 26) : Stmt 25 :=
  .seq (addCopies rQ 8 14 1)
  (.seq (addCopies rW1 8 14 7)
  (.seq (.inc 8)
  (.seq (.inc 8)
  (.seq (addCopies rW1 13 14 1)
  (.seq (.dec 13)
        (addMulLinLoop rW1 13 8 13 4))))))

private theorem loadMulOutRes8_spec {m : Nat} {w : List OutSym}
    (rW1 rQ : Fin 26) (hW1 : rW1.val < 6) (hQ : rQ.val < 6)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 6 ρ) (hW1pos : 1 ≤ ρ rW1)
    (hQm : ρ rQ + mulOutSize (ρ rW1) (ρ rW1) ≤ m) :
    Runs w (loadMulOutRes8 rW1 rQ) ρ pos
      (setR ρ 8 (mulOutRes (ρ rW1) (ρ rW1) (ρ rQ))) pos
      (ρ rW1 * (300 * m + 200) + 140 * m + 100) [] := by
  have hres := mulOutRes_closed (ρ rW1) (ρ rQ) hW1pos
  have hms := mulOutSize_closed (ρ rW1)
  have hW1m : ρ rW1 ≤ m := by omega
  have s1 := addCopies_spec (w := w) rQ 8 14 (fin26_ne_of_lt (by omega)) (fin26_ne_of_lt (by omega)) (by decide) 1 ρ pos (hz 14 (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 8 (ρ 8 + 1 * ρ rQ) := ⟨_, rfl⟩; rw [← hρ1] at s1
  have s2 := addCopies_spec (w := w) rW1 8 14 (fin26_ne_of_lt (by omega)) (fin26_ne_of_lt (by omega)) (by decide) 7 ρ1 pos
    (by rw [hρ1, setR26_ne (by decide)]; exact hz 14 (by decide))
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 8 (ρ1 8 + 7 * ρ1 rW1) := ⟨_, rfl⟩; rw [← hρ2] at s2
  have s3 : Runs w (.inc (8 : Fin 26)) ρ2 pos (setR ρ2 8 (ρ2 8 + 1)) pos 1 [] := ⟨1, Nat.le_refl _, Exec.inc 8 ρ2 pos⟩
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 8 (ρ2 8 + 1) := ⟨_, rfl⟩; rw [← hρ3] at s3
  have s4 : Runs w (.inc (8 : Fin 26)) ρ3 pos (setR ρ3 8 (ρ3 8 + 1)) pos 1 [] := ⟨1, Nat.le_refl _, Exec.inc 8 ρ3 pos⟩
  obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 8 (ρ3 8 + 1) := ⟨_, rfl⟩; rw [← hρ4] at s4
  have s5 := addCopies_spec (w := w) rW1 13 14 (fin26_ne_of_lt (by omega)) (fin26_ne_of_lt (by omega)) (by decide) 1 ρ4 pos
    (by rw [hρ4, setR26_ne (by decide), hρ3, setR26_ne (by decide), hρ2, setR26_ne (by decide), hρ1, setR26_ne (by decide)]; exact hz 14 (by decide))
  obtain ⟨ρ5, hρ5⟩ : ∃ x, x = setR ρ4 13 (ρ4 13 + 1 * ρ4 rW1) := ⟨_, rfl⟩; rw [← hρ5] at s5
  have s6 : Runs w (.dec (13 : Fin 26)) ρ5 pos (setR ρ5 13 (ρ5 13 - 1)) pos 2 [] := ⟨2, Nat.le_refl _, Exec.dec 13 ρ5 pos⟩
  obtain ⟨ρ6, hρ6⟩ : ∃ x, x = setR ρ5 13 (ρ5 13 - 1) := ⟨_, rfl⟩; rw [← hρ6] at s6
  have h1_W1 : ρ1 rW1 = ρ rW1 := by rw [hρ1, setR26_ne (by omega)]
  have h4_W1 : ρ4 rW1 = ρ rW1 := by rw [hρ4, setR26_ne (by omega), hρ3, setR26_ne (by omega), hρ2, setR26_ne (by omega), h1_W1]
  have h6_W1 : ρ6 rW1 = ρ rW1 := by rw [hρ6, setR26_ne (by omega), hρ5, setR26_ne (by omega), h4_W1]
  have h6_z14 : ZeroFrom 14 ρ6 := fun i hi => by
    rw [hρ6, setR26_ne (by omega), hρ5, setR26_ne (by omega), hρ4, setR26_ne (by omega),
        hρ3, setR26_ne (by omega), hρ2, setR26_ne (by omega), hρ1, setR26_ne (by omega)]
    exact hz i (by omega)
  have h6_13 : ρ6 13 = ρ rW1 - 1 := by
    rw [hρ6, setR_same, hρ5, setR_same, h4_W1]
    have h4_13 : ρ4 13 = 0 := by
      rw [hρ4, setR26_ne (by decide), hρ3, setR26_ne (by decide), hρ2, setR26_ne (by decide), hρ1, setR26_ne (by decide)]; exact hz 13 (by decide)
    rw [h4_13]; omega
  have h6_8 : ρ6 8 = ρ rQ + 7 * ρ rW1 + 2 := by
    rw [hρ6, setR26_ne (by decide), hρ5, setR26_ne (by decide), hρ4, setR_same, hρ3, setR_same,
        hρ2, setR_same, h1_W1, hρ1, setR_same, hz 8 (by decide)]; omega
  have s7 := addMulLinLoop_spec (m := m) (w := w) rW1 13 8 (by omega) (by decide) (by decide) (by decide)
    13 4 (ρ rW1 - 1) (ρ rQ + 7 * ρ rW1 + 2) ρ6 pos h6_z14 h6_13 h6_8 (by rw [h6_W1]; exact hW1m)
  have hfin : setR (setR ρ6 8 (ρ rQ + 7 * ρ rW1 + 2 + (ρ rW1 - 1) * (13 * ρ6 rW1 + 4))) 13 0 =
      setR ρ 8 (mulOutRes (ρ rW1) (ρ rW1) (ρ rQ)) := by
    funext j
    by_cases hj13 : j = 13
    · subst hj13; simp [setR_same, setR_other, hz 13 (by decide)]
    · rw [setR_other _ _ hj13]
      by_cases hj6 : j = 8
      · subst hj6; rw [setR_same, setR_same, h6_W1, hres]
      · rw [setR_other _ _ hj6, setR_other _ _ hj6, hρ6, setR_other _ _ hj13, hρ5, setR_other _ _ hj13,
            hρ4, setR_other _ _ hj6, hρ3, setR_other _ _ hj6, hρ2, setR_other _ _ hj6, hρ1, setR_other _ _ hj6]
  rw [hfin] at s7
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6 s7)))))
  simp only [List.nil_append] at hseq
  rw [h1_W1, h4_W1] at hseq
  have hloop : (ρ rW1 - 1) * (13 * (16 * m + 10) + 4 + 10) ≤ ρ rW1 * (300 * m + 200) := by
    calc (ρ rW1 - 1) * (13 * (16 * m + 10) + 4 + 10)
        ≤ ρ rW1 * (13 * (16 * m + 10) + 4 + 10) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ ρ rW1 * (300 * m + 200) := Nat.mul_le_mul_left _ (by omega)
  exact runs_mono (by omega) hseq

/-- Load `ρ rQ + mulOutSize (ρ rW1) (ρ rW1)` into zeroed reg `rDst` (`6` or `7`), preserving all other regs. -/
private def loadMpAccOut (rW1 rQ rDst : Fin 26) : Stmt 25 :=
  .seq (addCopies rQ rDst 14 1)
  (.seq (addCopies rW1 rDst 14 1)
  (.seq (addCopies rW1 13 14 1)
        (addMulLinLoop rW1 13 rDst 13 4)))

private theorem loadMpAccOut_spec {m : Nat} {w : List OutSym}
    (rW1 rQ rDst : Fin 26) (hW1 : rW1.val < 6) (hQ : rQ.val < 6)
    (hDlo : 7 ≤ rDst.val) (hDhi : rDst.val < 13)
    (ρ : Regs 25) (pos : Nat) (hzD : ρ rDst = 0) (hz13 : ZeroFrom 13 ρ)
    (hQm : ρ rQ + mulOutSize (ρ rW1) (ρ rW1) ≤ m) :
    Runs w (loadMpAccOut rW1 rQ rDst) ρ pos
      (setR ρ rDst (ρ rQ + mulOutSize (ρ rW1) (ρ rW1))) pos
      (ρ rW1 * (300 * m + 200) + 60 * m + 40) [] := by
  have hms := mulOutSize_closed (ρ rW1)
  have hW1m : ρ rW1 ≤ m := by omega
  have s1 := addCopies_spec (w := w) rQ rDst 14 (fin26_ne_of_lt (by omega)) (fin26_ne_of_lt (by omega)) (fin26_ne_of_lt (by omega)) 1 ρ pos (hz13 14 (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ rDst (ρ rDst + 1 * ρ rQ) := ⟨_, rfl⟩; rw [← hρ1] at s1
  have s2 := addCopies_spec (w := w) rW1 rDst 14 (fin26_ne_of_lt (by omega)) (fin26_ne_of_lt (by omega)) (fin26_ne_of_lt (by omega)) 1 ρ1 pos
    (by rw [hρ1, setR26_ne (by omega)]; exact hz13 14 (by decide))
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 rDst (ρ1 rDst + 1 * ρ1 rW1) := ⟨_, rfl⟩; rw [← hρ2] at s2
  have s3 := addCopies_spec (w := w) rW1 13 14 (fin26_ne_of_lt (by omega)) (fin26_ne_of_lt (by omega)) (by decide) 1 ρ2 pos
    (by rw [hρ2, setR26_ne (by omega), hρ1, setR26_ne (by omega)]; exact hz13 14 (by decide))
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 13 (ρ2 13 + 1 * ρ2 rW1) := ⟨_, rfl⟩; rw [← hρ3] at s3
  have h1_W1 : ρ1 rW1 = ρ rW1 := by rw [hρ1, setR26_ne (by omega)]
  have h2_W1 : ρ2 rW1 = ρ rW1 := by rw [hρ2, setR26_ne (by omega), h1_W1]
  have h3_W1 : ρ3 rW1 = ρ rW1 := by rw [hρ3, setR26_ne (by omega), h2_W1]
  have h3_z14 : ZeroFrom 14 ρ3 := fun i hi => by
    rw [hρ3, setR26_ne (by omega), hρ2, setR26_ne (by omega), hρ1, setR26_ne (by omega)]
    exact hz13 i (by omega)
  have h3_13 : ρ3 13 = ρ rW1 := by
    rw [hρ3, setR_same, h2_W1, hρ2, setR26_ne (by omega), hρ1, setR26_ne (by omega), hz13 13 (by decide)]; omega
  have h3_D : ρ3 rDst = ρ rQ + ρ rW1 := by
    rw [hρ3, setR26_ne (by omega), hρ2, setR_same, h1_W1, hρ1, setR_same, hzD]; omega
  have s4 := addMulLinLoop_spec (m := m) (w := w) rW1 13 rDst (by omega) (by decide) (by omega) (Fin.ne_of_val_ne (by omega))
    13 4 (ρ rW1) (ρ rQ + ρ rW1) ρ3 pos h3_z14 h3_13 h3_D (by rw [h3_W1]; exact hW1m)
  have hfin : setR (setR ρ3 rDst (ρ rQ + ρ rW1 + ρ rW1 * (13 * ρ3 rW1 + 4))) 13 0 =
      setR ρ rDst (ρ rQ + mulOutSize (ρ rW1) (ρ rW1)) := by
    funext j
    by_cases hj13 : j = 13
    · subst hj13; rw [setR_same, setR26_ne (by omega), hz13 13 (by decide)]
    · rw [setR_other _ _ hj13]
      by_cases hjD : j = rDst
      · subst hjD; rw [setR_same, setR_same, h3_W1, hms]; omega
      · rw [setR_other _ _ hjD, setR_other _ _ hjD, hρ3, setR_other _ _ hj13, hρ2, setR_other _ _ hjD, hρ1, setR_other _ _ hjD]
  rw [hfin] at s4
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 s4))
  simp only [List.nil_append] at hseq
  rw [h1_W1, h2_W1] at hseq
  have hloop : ρ rW1 * (13 * (16 * m + 10) + 4 + 10) ≤ ρ rW1 * (300 * m + 200) :=
    Nat.mul_le_mul_left _ (by omega)
  exact runs_mono (by omega) hseq

/-- State-preserving forward `mpStepG eBit accB sqB Nb w q` emitter
    (`Stmt 25`, inputs in `0..5`, `ZeroFrom 6`). -/
def emitMpStepAt (rE rAcc rSq rNb rW1 rQ : Fin 26) : Stmt 25 :=
  .seq (emitMulOutAt rAcc rSq rNb rW1 rQ)
  (.seq (loadMulOutRes8 rW1 rQ)
  (.seq (loadMpAccOut rW1 rQ 7)
  (.seq (emitSelLin rE 8 rAcc 7 rW1 0 0 0 0 0 0 0 0)
  (.seq (zeroReg 8)
  (.seq (addCopies 7 6 14 1)
  (.seq (zeroReg 7)
  (.seq (addCopies rW1 6 14 1)
  (.seq (emitMulOutAt rSq rSq rNb rW1 6)
        (zeroReg 6)))))))))

private theorem mpStep_cost_le (W m : Nat) :
    W * (W * (9312 * m + 1556) + 7100 * m + 4000) +
    W * (W * (9312 * m + 1556) + 7100 * m + 4000) +
    (W * (300 * m + 200) + W * (300 * m + 200) + W * (576 * m + 72)) ≤
    W * (W * (18624 * m + 3112) + 15376 * m + 8472) := by
  have h1 : W * (W * (9312 * m + 1556) + 7100 * m + 4000) +
      W * (W * (9312 * m + 1556) + 7100 * m + 4000) =
      W * (W * (18624 * m + 3112) + 14200 * m + 8000) := by
    rw [← Nat.mul_add]; apply congrArg (W * ·)
    have ha : W * (9312 * m + 1556) + W * (9312 * m + 1556) = W * (18624 * m + 3112) := by
      rw [← Nat.mul_add]; apply congrArg (W * ·); omega
    have hc : ∀ x y z : Nat, x + y = z → x + 7100 * m + 4000 + (y + 7100 * m + 4000) = z + 14200 * m + 8000 := by intros; omega
    exact hc _ _ _ ha
  have h2 : W * (300 * m + 200) + W * (300 * m + 200) + W * (576 * m + 72) =
      W * (1176 * m + 472) := by
    rw [← Nat.mul_add, ← Nat.mul_add]; apply congrArg (W * ·); omega
  rw [h1, h2, ← Nat.mul_add]; apply Nat.mul_le_mul_left; omega

theorem emitMpStepAt_spec {m : Nat} {w : List OutSym}
    (rE rAcc rSq rNb rW1 rQ : Fin 26)
    (hE : rE.val < 6) (hAcc : rAcc.val < 6) (hSq : rSq.val < 6)
    (hNb : rNb.val < 6) (hW1 : rW1.val < 6) (hQ : rQ.val < 6)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 6 ρ) (hW1pos : 1 ≤ ρ rW1)
    (hEm : ρ rE < m) (hAccm : ρ rAcc + ρ rW1 ≤ m) (hSqm : ρ rSq + ρ rW1 ≤ m) (hNbm : ρ rNb + ρ rW1 ≤ m)
    (hQm : ρ rQ + mpStepSize (ρ rW1 - 1) ≤ m)
    (hEQ : ρ rE < ρ rQ ∨ ρ rQ + mpStepSize (ρ rW1 - 1) ≤ ρ rE)
    (hAccQ : Out (ρ rAcc) (ρ rW1) (ρ rQ) (mpStepSize (ρ rW1 - 1)))
    (hSqQ : Out (ρ rSq) (ρ rW1) (ρ rQ) (mpStepSize (ρ rW1 - 1)))
    (hNbQ : Out (ρ rNb) (ρ rW1) (ρ rQ) (mpStepSize (ρ rW1 - 1))) :
    Runs w (emitMpStepAt rE rAcc rSq rNb rW1 rQ) ρ pos ρ pos
      (ρ rW1 * (ρ rW1 * (18624 * m + 3112) + 15376 * m + 8472) + 1200 * m + 700)
      (encodeQuantumGates (compile m
        (mpStepG (ρ rE) (ρ rAcc) (ρ rSq) (ρ rNb) (ρ rW1 - 1) (ρ rQ)))) := by
  have hw1 : ρ rW1 - 1 + 1 = ρ rW1 := by omega
  have hmps : mpStepSize (ρ rW1 - 1) = mulOutSize (ρ rW1) (ρ rW1) + ρ rW1 + mulOutSize (ρ rW1) (ρ rW1) := by
    unfold mpStepSize; rw [hw1]
  have hloc := mulOutRes_loc (ρ rW1) (ρ rW1) (ρ rQ)
  have hz7 : ZeroFrom 7 ρ := fun i hi => hz i (by omega)
  have s1 := emitMulOutAt_spec (m := m) (w := w) rAcc rSq rNb rW1 rQ
    (by omega) (by omega) (by omega) (by omega) (by omega)
    ρ pos hz7 hW1pos hAccm hSqm hNbm (by omega)
    (by unfold Out at hAccQ ⊢; omega) (by unfold Out at hSqQ ⊢; omega) (by unfold Out at hNbQ ⊢; omega)
  have s2 := loadMulOutRes8_spec (m := m) (w := w) rW1 rQ hW1 hQ ρ pos hz hW1pos (by omega)
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ 8 (mulOutRes (ρ rW1) (ρ rW1) (ρ rQ)) := ⟨_, rfl⟩; rw [← hρ2] at s2
  have s3 := loadMpAccOut_spec (m := m) (w := w) rW1 rQ 7 hW1 hQ (by decide) (by decide)
    ρ2 pos (by rw [hρ2, setR26_ne (by decide)]; exact hz 7 (by decide))
    (fun i hi => by rw [hρ2, setR26_ne (by omega)]; exact hz i (by omega))
    (by rw [hρ2, setR26_ne (by omega), setR26_ne (by omega)]; omega)
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 7 (ρ2 rQ + mulOutSize (ρ2 rW1) (ρ2 rW1)) := ⟨_, rfl⟩; rw [← hρ3] at s3
  have h3_lo : ∀ i : Fin 26, i.val < 6 → ρ3 i = ρ i := fun i hi => by
    rw [hρ3, setR26_ne (by omega), hρ2, setR26_ne (by omega)]
  have h3_8 : ρ3 8 = mulOutRes (ρ rW1) (ρ rW1) (ρ rQ) := by rw [hρ3, setR26_ne (by decide), hρ2, setR_same]
  have h3_7 : ρ3 7 = ρ rQ + mulOutSize (ρ rW1) (ρ rW1) := by
    rw [hρ3, setR_same, hρ2, setR26_ne (by omega), setR26_ne (by omega)]
  have h3_z14 : ZeroFrom 14 ρ3 := fun i hi => by
    rw [hρ3, setR26_ne (by omega), hρ2, setR26_ne (by omega)]; exact hz i (by omega)
  have s4 := emitSelLin_spec (m := m) (w := w) rE 8 rAcc 7 rW1
    (by omega) (by decide) (by omega) (by decide) (by omega)
    0 0 0 0 0 0 0 0 ρ3 pos h3_z14
    (by rw [h3_lo rE hE]; omega) (by rw [h3_8, h3_lo rW1 hW1]; omega)
    (by rw [h3_lo rAcc hAcc, h3_lo rW1 hW1]; omega) (by rw [h3_7, h3_lo rW1 hW1]; omega)
    (by rw [h3_lo rE hE, h3_7, h3_lo rW1 hW1]; omega)
    (by rw [h3_8, h3_7]; omega)
    (by rw [h3_lo rAcc hAcc, h3_7]; unfold Out at hAccQ; omega)
  simp only [Nat.zero_mul, Nat.add_zero] at s4
  rw [h3_lo rE hE, h3_8, h3_lo rAcc hAcc, h3_7, h3_lo rW1 hW1] at s4
  have s5 := zeroReg_spec (w := w) (8 : Fin 26) (mulOutRes (ρ rW1) (ρ rW1) (ρ rQ)) ρ3 pos h3_8
  obtain ⟨ρ5, hρ5⟩ : ∃ x, x = setR ρ3 8 0 := ⟨_, rfl⟩; rw [← hρ5] at s5
  have s6 := addCopies_spec (w := w) (7 : Fin 26) 6 14 (by decide) (by decide) (by decide) 1 ρ5 pos
    (by rw [hρ5, setR26_ne (by decide)]; exact h3_z14 14 (by decide))
  obtain ⟨ρ6, hρ6⟩ : ∃ x, x = setR ρ5 6 (ρ5 6 + 1 * ρ5 7) := ⟨_, rfl⟩; rw [← hρ6] at s6
  have s7 := zeroReg_spec (w := w) (7 : Fin 26) (ρ rQ + mulOutSize (ρ rW1) (ρ rW1)) ρ6 pos
    (by rw [hρ6, setR26_ne (by decide), hρ5, setR26_ne (by decide)]; exact h3_7)
  obtain ⟨ρ7, hρ7⟩ : ∃ x, x = setR ρ6 7 0 := ⟨_, rfl⟩; rw [← hρ7] at s7
  have s8 := addCopies_spec (w := w) rW1 6 14 (fin26_ne_of_lt (by omega)) (fin26_ne_of_lt (by omega)) (by decide) 1 ρ7 pos
    (by rw [hρ7, setR26_ne (by decide), hρ6, setR26_ne (by decide), hρ5, setR26_ne (by decide)]; exact h3_z14 14 (by decide))
  obtain ⟨ρ8, hρ8⟩ : ∃ x, x = setR ρ7 6 (ρ7 6 + 1 * ρ7 rW1) := ⟨_, rfl⟩; rw [← hρ8] at s8
  have h8_lo : ∀ i : Fin 26, i.val < 6 → ρ8 i = ρ i := fun i hi => by
    rw [hρ8, setR26_ne (by omega), hρ7, setR26_ne (by omega), hρ6, setR26_ne (by omega), hρ5, setR26_ne (by omega)]; exact h3_lo i hi
  have h8_6 : ρ8 6 = ρ rQ + mulOutSize (ρ rW1) (ρ rW1) + ρ rW1 := by
    rw [hρ8, setR_same, hρ7, setR26_ne (by decide), setR26_ne (by omega),
        hρ6, setR_same, setR26_ne (by omega), hρ5, setR26_ne (by decide), setR26_ne (by decide), setR26_ne (by omega),
        h3_7, h3_lo rW1 hW1, hρ3, setR26_ne (by decide), hρ2, setR26_ne (by decide), hz 6 (by decide)]; omega
  have h8_z7 : ZeroFrom 7 ρ8 := fun i hi => by
    rw [hρ8, setR26_ne (by omega)]
    by_cases hi7 : i = 7
    · subst hi7; rw [hρ7, setR_same]
    · rw [hρ7, setR_other _ _ hi7, hρ6, setR26_ne (by omega), hρ5]
      by_cases hi8 : i = 8
      · subst hi8; rw [setR_same]
      · rw [setR_other _ _ hi8, hρ3, setR_other _ _ hi7, hρ2, setR_other _ _ hi8]; exact hz i (by omega)
  have s9 := emitMulOutAt_spec (m := m) (w := w) rSq rSq rNb rW1 6
    (by omega) (by omega) (by omega) (by omega) (by decide)
    ρ8 pos h8_z7 (by rw [h8_lo rW1 hW1]; exact hW1pos)
    (by rw [h8_lo rSq hSq, h8_lo rW1 hW1]; exact hSqm)
    (by rw [h8_lo rSq hSq, h8_lo rW1 hW1]; exact hSqm)
    (by rw [h8_lo rNb hNb, h8_lo rW1 hW1]; exact hNbm)
    (by rw [h8_6, h8_lo rW1 hW1]; omega)
    (by rw [h8_lo rSq hSq, h8_lo rW1 hW1, h8_6]; unfold Out at hSqQ ⊢; omega)
    (by rw [h8_lo rSq hSq, h8_lo rW1 hW1, h8_6]; unfold Out at hSqQ ⊢; omega)
    (by rw [h8_lo rNb hNb, h8_lo rW1 hW1, h8_6]; unfold Out at hNbQ ⊢; omega)
  rw [h8_lo rSq hSq, h8_lo rNb hNb, h8_lo rW1 hW1, h8_6] at s9
  have s10 := zeroReg_spec (w := w) (6 : Fin 26) (ρ rQ + mulOutSize (ρ rW1) (ρ rW1) + ρ rW1) ρ8 pos h8_6
  have hfin : setR ρ8 6 0 = ρ := by
    funext j
    by_cases hj : j.val < 6
    · rw [setR26_ne (by omega)]; exact h8_lo j hj
    · rw [hz j (by omega)]
      by_cases hj6 : j = 6
      · subst hj6; simp [setR_same]
      · rw [setR_other _ _ hj6]; exact h8_z7 j (by have := Fin.val_ne_of_ne hj6; dsimp at *; omega)
  rw [hfin] at s10
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5
    (runs_seq s6 (runs_seq s7 (runs_seq s8 (runs_seq s9 s10))))))))
  simp only [List.nil_append, List.append_nil] at hseq
  have hout :
      encodeQuantumGates (compile m (mulOutG (ρ rAcc) (ρ rSq) (ρ rW1) (ρ rNb) (ρ rW1) (ρ rQ))) ++
      (encodeQuantumGates (compile m (selG (ρ rE) (mulOutRes (ρ rW1) (ρ rW1) (ρ rQ)) (ρ rAcc)
          (ρ rQ + mulOutSize (ρ rW1) (ρ rW1)) (ρ rW1))) ++
       encodeQuantumGates (compile m (mulOutG (ρ rSq) (ρ rSq) (ρ rW1) (ρ rNb) (ρ rW1)
          (ρ rQ + mulOutSize (ρ rW1) (ρ rW1) + ρ rW1)))) =
      encodeQuantumGates (compile m (mpStepG (ρ rE) (ρ rAcc) (ρ rSq) (ρ rNb) (ρ rW1 - 1) (ρ rQ))) := by
    unfold mpStepG mpAccOut; simp only [hw1, encodeQuantumGates_compile_append, List.append_assoc]
  rw [hout] at hseq
  have h2_W1 : ρ2 rW1 = ρ rW1 := by rw [hρ2, setR26_ne (by omega)]
  have h5_7 : ρ5 7 = ρ rQ + mulOutSize (ρ rW1) (ρ rW1) := by rw [hρ5, setR26_ne (by decide)]; exact h3_7
  have h7_W1 : ρ7 rW1 = ρ rW1 := by rw [hρ7, setR26_ne (by omega), hρ6, setR26_ne (by omega), hρ5, setR26_ne (by omega)]; exact h3_lo rW1 hW1
  rw [h2_W1, h5_7, h7_W1] at hseq
  have hmain := mpStep_cost_le (ρ rW1) m
  have hwrap : ∀ A1 A2 B1 B2 B3 C : Nat, A1 + A2 + (B1 + B2 + B3) ≤ C →
      A1 + 150 * m + 100 + (B1 + 140 * m + 100 + (B2 + 60 * m + 40 + (B3 + 548 * m + 270 +
      (6 * mulOutRes (ρ rW1) (ρ rW1) (ρ rQ) + 2 + (1 * (16 * (ρ rQ + mulOutSize (ρ rW1) (ρ rW1)) + 10) + 1 +
      (6 * (ρ rQ + mulOutSize (ρ rW1) (ρ rW1)) + 2 + (1 * (16 * ρ rW1 + 10) + 1 +
      (A2 + 150 * m + 100 + (6 * (ρ rQ + mulOutSize (ρ rW1) (ρ rW1) + ρ rW1) + 2))))))))) ≤
      C + 1200 * m + 700 := by intros; omega
  exact runs_mono (hwrap _ _ _ _ _ _ hmain) hseq

/-- State-preserving reverse `(mpStepG eBit accB sqB Nb w q).reverse` emitter
    (`Stmt 25`, inputs in `0..5`, `ZeroFrom 6`). -/
def emitMpStepRevAt (rE rAcc rSq rNb rW1 rQ : Fin 26) : Stmt 25 :=
  .seq (loadMpAccOut rW1 rQ 7)
  (.seq (addCopies 7 6 14 1)
  (.seq (zeroReg 7)
  (.seq (addCopies rW1 6 14 1)
  (.seq (emitMulOutRevAt rSq rSq rNb rW1 6)
  (.seq (zeroReg 6)
  (.seq (loadMulOutRes8 rW1 rQ)
  (.seq (loadMpAccOut rW1 rQ 7)
  (.seq (emitSelLinRev rE 8 rAcc 7 rW1 0 0 0 0 0 0 0 0)
  (.seq (zeroReg 8)
  (.seq (zeroReg 7)
        (emitMulOutRevAt rAcc rSq rNb rW1 rQ)))))))))))

private theorem mpStepRev_cost_le (W m : Nat) :
    W * (W * (9312 * m + 1610) + 7500 * m + 4300) +
    W * (W * (9312 * m + 1610) + 7500 * m + 4300) +
    (W * (300 * m + 200) + W * (300 * m + 200) + W * (300 * m + 200) + W * (576 * m + 100)) ≤
    W * (W * (18624 * m + 3220) + 16476 * m + 9300) := by
  have h1 : W * (W * (9312 * m + 1610) + 7500 * m + 4300) +
      W * (W * (9312 * m + 1610) + 7500 * m + 4300) =
      W * (W * (18624 * m + 3220) + 15000 * m + 8600) := by
    rw [← Nat.mul_add]; apply congrArg (W * ·)
    have ha : W * (9312 * m + 1610) + W * (9312 * m + 1610) = W * (18624 * m + 3220) := by
      rw [← Nat.mul_add]; apply congrArg (W * ·); omega
    have hc : ∀ x y z : Nat, x + y = z → x + 7500 * m + 4300 + (y + 7500 * m + 4300) = z + 15000 * m + 8600 := by intros; omega
    exact hc _ _ _ ha
  have h2 : W * (300 * m + 200) + W * (300 * m + 200) + W * (300 * m + 200) + W * (576 * m + 100) =
      W * (1476 * m + 700) := by
    rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add]; apply congrArg (W * ·); omega
  rw [h1, h2, ← Nat.mul_add]; apply Nat.mul_le_mul_left; omega

theorem emitMpStepRevAt_spec {m : Nat} {w : List OutSym}
    (rE rAcc rSq rNb rW1 rQ : Fin 26)
    (hE : rE.val < 6) (hAcc : rAcc.val < 6) (hSq : rSq.val < 6)
    (hNb : rNb.val < 6) (hW1 : rW1.val < 6) (hQ : rQ.val < 6)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 6 ρ) (hW1pos : 1 ≤ ρ rW1)
    (hEm : ρ rE < m) (hAccm : ρ rAcc + ρ rW1 ≤ m) (hSqm : ρ rSq + ρ rW1 ≤ m) (hNbm : ρ rNb + ρ rW1 ≤ m)
    (hQm : ρ rQ + mpStepSize (ρ rW1 - 1) ≤ m)
    (hEQ : ρ rE < ρ rQ ∨ ρ rQ + mpStepSize (ρ rW1 - 1) ≤ ρ rE)
    (hAccQ : Out (ρ rAcc) (ρ rW1) (ρ rQ) (mpStepSize (ρ rW1 - 1)))
    (hSqQ : Out (ρ rSq) (ρ rW1) (ρ rQ) (mpStepSize (ρ rW1 - 1)))
    (hNbQ : Out (ρ rNb) (ρ rW1) (ρ rQ) (mpStepSize (ρ rW1 - 1))) :
    Runs w (emitMpStepRevAt rE rAcc rSq rNb rW1 rQ) ρ pos ρ pos
      (ρ rW1 * (ρ rW1 * (18624 * m + 3220) + 16476 * m + 9300) + 1800 * m + 1000)
      (encodeQuantumGates (compile m
        (mpStepG (ρ rE) (ρ rAcc) (ρ rSq) (ρ rNb) (ρ rW1 - 1) (ρ rQ)).reverse)) := by
  have hw1 : ρ rW1 - 1 + 1 = ρ rW1 := by omega
  have hmps : mpStepSize (ρ rW1 - 1) = mulOutSize (ρ rW1) (ρ rW1) + ρ rW1 + mulOutSize (ρ rW1) (ρ rW1) := by
    unfold mpStepSize; rw [hw1]
  have hloc := mulOutRes_loc (ρ rW1) (ρ rW1) (ρ rQ)
  have hz7 : ZeroFrom 7 ρ := fun i hi => hz i (by omega)
  have s1 := loadMpAccOut_spec (m := m) (w := w) rW1 rQ 7 hW1 hQ (by decide) (by decide)
    ρ pos (hz 7 (by decide)) (fun i hi => hz i (by omega)) (by omega)
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 7 (ρ rQ + mulOutSize (ρ rW1) (ρ rW1)) := ⟨_, rfl⟩; rw [← hρ1] at s1
  have s1b := addCopies_spec (w := w) (7 : Fin 26) 6 14 (by decide) (by decide) (by decide) 1 ρ1 pos
    (by rw [hρ1, setR26_ne (by decide)]; exact hz 14 (by decide))
  obtain ⟨ρ1b, hρ1b⟩ : ∃ x, x = setR ρ1 6 (ρ1 6 + 1 * ρ1 7) := ⟨_, rfl⟩; rw [← hρ1b] at s1b
  have s1c := zeroReg_spec (w := w) (7 : Fin 26) (ρ rQ + mulOutSize (ρ rW1) (ρ rW1)) ρ1b pos
    (by rw [hρ1b, setR26_ne (by decide), hρ1, setR_same])
  obtain ⟨ρ1c, hρ1c⟩ : ∃ x, x = setR ρ1b 7 0 := ⟨_, rfl⟩; rw [← hρ1c] at s1c
  have s2 := addCopies_spec (w := w) rW1 6 14 (fin26_ne_of_lt (by omega)) (fin26_ne_of_lt (by omega)) (by decide) 1 ρ1c pos
    (by rw [hρ1c, setR26_ne (by decide), hρ1b, setR26_ne (by decide), hρ1, setR26_ne (by decide)]; exact hz 14 (by decide))
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1c 6 (ρ1c 6 + 1 * ρ1c rW1) := ⟨_, rfl⟩; rw [← hρ2] at s2
  have h2_lo : ∀ i : Fin 26, i.val < 6 → ρ2 i = ρ i := fun i hi => by
    rw [hρ2, setR26_ne (by omega), hρ1c, setR26_ne (by omega), hρ1b, setR26_ne (by omega), hρ1, setR26_ne (by omega)]
  have h1c_W1 : ρ1c rW1 = ρ rW1 := by
    rw [hρ1c, setR26_ne (by omega), hρ1b, setR26_ne (by omega), hρ1, setR26_ne (by omega)]
  have h2_6 : ρ2 6 = ρ rQ + mulOutSize (ρ rW1) (ρ rW1) + ρ rW1 := by
    rw [hρ2, setR_same, h1c_W1, hρ1c, setR26_ne (by decide), hρ1b, setR_same, hρ1, setR_same, setR26_ne (by decide), hz 6 (by decide)]; omega
  have h2_z7 : ZeroFrom 7 ρ2 := fun i hi => by
    rw [hρ2, setR26_ne (by omega)]
    by_cases hi7 : i = 7
    · subst hi7; rw [hρ1c, setR_same]
    · rw [hρ1c, setR_other _ _ hi7, hρ1b, setR26_ne (by omega), hρ1, setR_other _ _ hi7]; exact hz i (by omega)
  have s3 := emitMulOutRevAt_spec (m := m) (w := w) rSq rSq rNb rW1 6
    (by omega) (by omega) (by omega) (by omega) (by decide)
    ρ2 pos h2_z7 (by rw [h2_lo rW1 hW1]; exact hW1pos)
    (by rw [h2_lo rSq hSq, h2_lo rW1 hW1]; exact hSqm)
    (by rw [h2_lo rSq hSq, h2_lo rW1 hW1]; exact hSqm)
    (by rw [h2_lo rNb hNb, h2_lo rW1 hW1]; exact hNbm)
    (by rw [h2_6, h2_lo rW1 hW1]; omega)
    (by rw [h2_lo rSq hSq, h2_lo rW1 hW1, h2_6]; unfold Out at hSqQ ⊢; omega)
    (by rw [h2_lo rSq hSq, h2_lo rW1 hW1, h2_6]; unfold Out at hSqQ ⊢; omega)
    (by rw [h2_lo rNb hNb, h2_lo rW1 hW1, h2_6]; unfold Out at hNbQ ⊢; omega)
  rw [h2_lo rSq hSq, h2_lo rNb hNb, h2_lo rW1 hW1, h2_6] at s3
  have s4 := zeroReg_spec (w := w) (6 : Fin 26) (ρ rQ + mulOutSize (ρ rW1) (ρ rW1) + ρ rW1) ρ2 pos h2_6
  have h4_eq : setR ρ2 6 0 = ρ := by
    funext j; by_cases hj : j.val < 6
    · rw [setR26_ne (by omega)]; exact h2_lo j hj
    · rw [hz j (by omega)]
      by_cases hj6 : j = 6
      · subst hj6; simp [setR_same]
      · rw [setR_other _ _ hj6]; exact h2_z7 j (by have := Fin.val_ne_of_ne hj6; dsimp at *; omega)
  rw [h4_eq] at s4
  have s5 := loadMulOutRes8_spec (m := m) (w := w) rW1 rQ hW1 hQ ρ pos hz hW1pos (by omega)
  obtain ⟨ρ5, hρ5⟩ : ∃ x, x = setR ρ 8 (mulOutRes (ρ rW1) (ρ rW1) (ρ rQ)) := ⟨_, rfl⟩; rw [← hρ5] at s5
  have s6 := loadMpAccOut_spec (m := m) (w := w) rW1 rQ 7 hW1 hQ (by decide) (by decide)
    ρ5 pos (by rw [hρ5, setR26_ne (by decide)]; exact hz 7 (by decide))
    (fun i hi => by rw [hρ5, setR26_ne (by omega)]; exact hz i (by omega))
    (by rw [hρ5, setR26_ne (by omega), setR26_ne (by omega)]; omega)
  obtain ⟨ρ6, hρ6⟩ : ∃ x, x = setR ρ5 7 (ρ5 rQ + mulOutSize (ρ5 rW1) (ρ5 rW1)) := ⟨_, rfl⟩; rw [← hρ6] at s6
  have h6_lo : ∀ i : Fin 26, i.val < 6 → ρ6 i = ρ i := fun i hi => by
    rw [hρ6, setR26_ne (by omega), hρ5, setR26_ne (by omega)]
  have h6_8 : ρ6 8 = mulOutRes (ρ rW1) (ρ rW1) (ρ rQ) := by rw [hρ6, setR26_ne (by decide), hρ5, setR_same]
  have h6_7 : ρ6 7 = ρ rQ + mulOutSize (ρ rW1) (ρ rW1) := by
    rw [hρ6, setR_same, hρ5, setR26_ne (by omega), setR26_ne (by omega)]
  have h6_z14 : ZeroFrom 14 ρ6 := fun i hi => by
    rw [hρ6, setR26_ne (by omega), hρ5, setR26_ne (by omega)]; exact hz i (by omega)
  have s7 := emitSelLinRev_spec (m := m) (w := w) rE 8 rAcc 7 rW1
    (by omega) (by decide) (by omega) (by decide) (by omega)
    0 0 0 0 0 0 0 0 ρ6 pos h6_z14
    (by rw [h6_lo rE hE]; omega) (by rw [h6_8, h6_lo rW1 hW1]; omega)
    (by rw [h6_lo rAcc hAcc, h6_lo rW1 hW1]; omega) (by rw [h6_7, h6_lo rW1 hW1]; omega)
    (by rw [h6_lo rE hE, h6_7, h6_lo rW1 hW1]; omega)
    (by rw [h6_8, h6_7]; omega)
    (by rw [h6_lo rAcc hAcc, h6_7]; unfold Out at hAccQ; omega)
  simp only [Nat.zero_mul, Nat.add_zero] at s7
  rw [h6_lo rE hE, h6_8, h6_lo rAcc hAcc, h6_7, h6_lo rW1 hW1] at s7
  have s8 := zeroReg_spec (w := w) (8 : Fin 26) (mulOutRes (ρ rW1) (ρ rW1) (ρ rQ)) ρ6 pos h6_8
  obtain ⟨ρ8, hρ8⟩ : ∃ x, x = setR ρ6 8 0 := ⟨_, rfl⟩; rw [← hρ8] at s8
  have s9 := zeroReg_spec (w := w) (7 : Fin 26) (ρ rQ + mulOutSize (ρ rW1) (ρ rW1)) ρ8 pos
    (by rw [hρ8, setR26_ne (by decide)]; exact h6_7)
  have h9_eq : setR ρ8 7 0 = ρ := by
    funext j
    by_cases hj7 : j = 7
    · subst hj7; simp [setR_same, hz 7 (by decide)]
    · rw [setR_other _ _ hj7, hρ8]
      by_cases hj8 : j = 8
      · subst hj8; simp [setR_same, hz 8 (by decide)]
      · rw [setR_other _ _ hj8, hρ6, setR_other _ _ hj7, hρ5, setR_other _ _ hj8]
  rw [h9_eq] at s9
  have s10 := emitMulOutRevAt_spec (m := m) (w := w) rAcc rSq rNb rW1 rQ
    (by omega) (by omega) (by omega) (by omega) (by omega)
    ρ pos hz7 hW1pos hAccm hSqm hNbm (by omega)
    (by unfold Out at hAccQ ⊢; omega) (by unfold Out at hSqQ ⊢; omega) (by unfold Out at hNbQ ⊢; omega)
  have hseq := runs_seq s1 (runs_seq s1b (runs_seq s1c (runs_seq s2 (runs_seq s3 (runs_seq s4
    (runs_seq s5 (runs_seq s6 (runs_seq s7 (runs_seq s8 (runs_seq s9 s10))))))))))
  simp only [List.nil_append] at hseq
  have hout :
      encodeQuantumGates (compile m (mulOutG (ρ rSq) (ρ rSq) (ρ rW1) (ρ rNb) (ρ rW1)
          (ρ rQ + mulOutSize (ρ rW1) (ρ rW1) + ρ rW1)).reverse) ++
      (encodeQuantumGates (compile m (selG (ρ rE) (mulOutRes (ρ rW1) (ρ rW1) (ρ rQ)) (ρ rAcc)
          (ρ rQ + mulOutSize (ρ rW1) (ρ rW1)) (ρ rW1)).reverse) ++
       encodeQuantumGates (compile m (mulOutG (ρ rAcc) (ρ rSq) (ρ rW1) (ρ rNb) (ρ rW1) (ρ rQ)).reverse)) =
      encodeQuantumGates (compile m (mpStepG (ρ rE) (ρ rAcc) (ρ rSq) (ρ rNb) (ρ rW1 - 1) (ρ rQ)).reverse) := by
    unfold mpStepG mpAccOut
    simp only [hw1, List.reverse_append, encodeQuantumGates_compile_append, List.append_assoc]
  rw [hout] at hseq
  have h1_7 : ρ1 7 = ρ rQ + mulOutSize (ρ rW1) (ρ rW1) := by rw [hρ1, setR_same]
  have h5_W1 : ρ5 rW1 = ρ rW1 := by rw [hρ5, setR26_ne (by omega)]
  rw [h1_7, h1c_W1, h5_W1] at hseq
  have hmain := mpStepRev_cost_le (ρ rW1) m
  have hwrap : ∀ A1 A2 B1 B2 B3 B4 C : Nat, A1 + A2 + (B1 + B2 + B3 + B4) ≤ C →
      B1 + 60 * m + 40 + (1 * (16 * (ρ rQ + mulOutSize (ρ rW1) (ρ rW1)) + 10) + 1 +
      (6 * (ρ rQ + mulOutSize (ρ rW1) (ρ rW1)) + 2 + (1 * (16 * ρ rW1 + 10) + 1 +
      (A1 + 260 * m + 150 + (6 * (ρ rQ + mulOutSize (ρ rW1) (ρ rW1) + ρ rW1) + 2 +
      (B2 + 140 * m + 100 + (B3 + 60 * m + 40 + (B4 + 612 * m + 310 +
      (6 * mulOutRes (ρ rW1) (ρ rW1) (ρ rQ) + 2 + (6 * (ρ rQ + mulOutSize (ρ rW1) (ρ rW1)) + 2 +
      (A2 + 260 * m + 150))))))))))) ≤
      C + 1800 * m + 1000 := by intros; omega
  refine runs_mono ?_ hseq; exact hwrap _ _ _ _ _ _ _ hmain

end PvsBQP.Stage4.RMEmitModPow
