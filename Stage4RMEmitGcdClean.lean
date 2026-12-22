/-
  Stage4RMEmitGcdClean.lean — Parameterized Tiered RM Emitters for Stage 4
  Euclidean Loop (`euLoopG`), Euclid Init (`invInitG`), and Clean-Ancilla GCD (`gcdCleanG`)

  Builds on `Stage4RMEmitGcdEuclid` using the same 3-tier state-preserving register convention:
  - Registers `0..6`: Tier 1
  - Registers `7..13`: Tier 2 (zeroed on exit)
  - Registers `14..21`: Tier 3 (zeroed on exit)
  - Registers `22..25`: Tier 4 (zeroed on exit)

  Zero `sorry`, zero `admit`, zero `native_decide`.
-/
import Stage4RMEmitGcdEuclid

namespace PvsBQP.Stage4.RMEmitGcdClean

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

/-! ## 1. Local `Runs` & arithmetic helpers -/

private theorem runs_inc {k : Nat} {w : List OutSym} (r : Fin (k + 1)) (ρ : Regs k) (pos : Nat) :
    Runs w (.inc r) ρ pos (setR ρ r (ρ r + 1)) pos 1 [] :=
  ⟨1, Nat.le_refl _, Exec.inc r ρ pos⟩

private theorem runs_dec {k : Nat} {w : List OutSym} (r : Fin (k + 1)) (ρ : Regs k) (pos : Nat) :
    Runs w (.dec r) ρ pos (setR ρ r (ρ r - 1)) pos 2 [] :=
  ⟨2, Nat.le_refl _, Exec.dec r ρ pos⟩

private theorem runs_seq {k : Nat} {w : List OutSym} {s1 s2 : Stmt k}
    {ρ0 ρ1 ρ2 : Regs k} {p0 p1 p2 b1 b2 : Nat} {o1 o2 : List OutSym}
    (h1 : Runs w s1 ρ0 p0 ρ1 p1 b1 o1) (h2 : Runs w s2 ρ1 p1 ρ2 p2 b2 o2) :
    Runs w (.seq s1 s2) ρ0 p0 ρ2 p2 (b1 + b2) (o1 ++ o2) := by
  obtain ⟨c1, hc1, e1⟩ := h1
  obtain ⟨c2, hc2, e2⟩ := h2
  exact ⟨c1 + c2, Nat.add_le_add hc1 hc2, Exec.seq e1 e2⟩

private theorem runs_mono {k : Nat} {w : List OutSym} {s : Stmt k}
    {ρ0 ρ1 : Regs k} {p0 p1 b1 b2 : Nat} {out : List OutSym}
    (h : b1 ≤ b2) (hr : Runs w s ρ0 p0 ρ1 p1 b1 out) :
    Runs w s ρ0 p0 ρ1 p1 b2 out := by
  obtain ⟨c, hc, e⟩ := hr
  exact ⟨c, Nat.le_trans hc h, e⟩

private theorem fin_ne_of_lt {a b : Fin 26} (h : a.val < b.val) : a ≠ b := by
  intro heq; rw [heq] at h; exact Nat.lt_irrefl _ h

private theorem setR_other_of_ge7 (ρ : Regs 25) (r : Fin 26) (v : Nat)
    (hr : r.val < 7) (i : Fin 26) (hi : 7 ≤ i.val) : setR ρ r v i = ρ i :=
  setR_other ρ v (Ne.symm (fin_ne_of_lt (Nat.lt_of_lt_of_le hr hi)))

private theorem setR_other_of_ge14 (ρ : Regs 25) (r : Fin 26) (v : Nat)
    (hr : r.val < 14) (i : Fin 26) (hi : 14 ≤ i.val) : setR ρ r v i = ρ i :=
  setR_other ρ v (Ne.symm (fin_ne_of_lt (Nat.lt_of_lt_of_le hr hi)))

theorem eS_closed (w p : Nat) :
    eS w p = p + 6 * (w + 1) + 1 + (w + 1) * (18 * (w + 1) + 5) := by
  unfold eS eM eD divSize divStepSize stepSize modaddSize
  have h1 : (w + 1) * (5 * (w + 1) + 1) + (w + 1) * (w + 1 + 2 * (6 * (w + 1) + 2)) =
      (w + 1) * (18 * (w + 1) + 5) := by
    rw [← Nat.mul_add]; exact congrArg ((w + 1) * ·) (by omega)
  omega

theorem euSize_closed (w : Nat) :
    euSize w = 10 * (w + 1) + 2 + (w + 1) * (18 * (w + 1) + 5) := by
  unfold euSize divSize divStepSize stepSize modaddSize
  have h1 : (w + 1) * (5 * (w + 1) + 1) + (w + 1) * (w + 1 + 2 * (6 * (w + 1) + 2)) =
      (w + 1) * (18 * (w + 1) + 5) := by
    rw [← Nat.mul_add]; exact congrArg ((w + 1) * ·) (by omega)
  omega

theorem eS_add_state_eq (w p : Nat) :
    eS w p + (4 * (w + 1) + 1) = p + euSize w := by
  rw [eS_closed, euSize_closed]; omega

/-! ## 2. Forward and reverse `euLoopG` emitters (Tier-1 loop on regs `0..6`) -/

/-- Advance `(4 = Ib, 5 = p)` to `(eS w p, p + euSize w)` and decrement `0`, restoring `ZeroFrom 7`. -/
def euLoopFwdUpd : Stmt 25 :=
  .seq (addCopies 5 7 14 1)
  (.seq (addCopies 2 7 14 6)
  (.seq (.inc 7)
  (.seq (addCopies 2 13 14 1)
  (.seq (addMulLinLoop 2 13 7 18 5)
  (.seq (zeroReg 4)
  (.seq (addCopies 7 4 14 1)
  (.seq (zeroReg 5)
  (.seq (addCopies 7 5 14 1)
  (.seq (addCopies 2 5 14 4)
  (.seq (.inc 5)
  (.seq (zeroReg 7)
        (.dec 0))))))))))))

private theorem euLoopFwdUpd_spec {m : Nat} {w : List OutSym}
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 7 ρ)
    (h2 : ρ 2 = ρ 1 + 1) (h4m : ρ 4 ≤ m) (h5m : ρ 5 + euSize (ρ 1) ≤ m) :
    ∃ ρ', ZeroFrom 7 ρ' ∧
      ρ' 0 = ρ 0 - 1 ∧ ρ' 1 = ρ 1 ∧ ρ' 2 = ρ 2 ∧ ρ' 3 = ρ 3 ∧
      ρ' 4 = eS (ρ 1) (ρ 5) ∧ ρ' 5 = ρ 5 + euSize (ρ 1) ∧ ρ' 6 = ρ 6 ∧
      Runs w euLoopFwdUpd ρ pos ρ' pos ((ρ 1 + 1) * (300 * m + 200) + 300 * m + 200) [] := by
  have heS := eS_closed (ρ 1) (ρ 5)
  have heu := euSize_closed (ρ 1)
  have h5_le : ρ 5 ≤ m := by omega
  have hW1_le : ρ 1 + 1 ≤ m := by omega
  have heS_le : eS (ρ 1) (ρ 5) ≤ m := by omega
  have s1 := addCopies_spec (w := w) 5 7 14 (by decide) (by decide) (by decide) 1 ρ pos (hz 14 (by decide))
  obtain ⟨r1, hr1⟩ : ∃ x, x = setR ρ 7 (ρ 7 + 1 * ρ 5) := ⟨_, rfl⟩; rw [← hr1] at s1
  have s2 := addCopies_spec (w := w) 2 7 14 (by decide) (by decide) (by decide) 6 r1 pos
    (by simp [hr1, setR_other, hz 14 (by decide)])
  obtain ⟨r2, hr2⟩ : ∃ x, x = setR r1 7 (r1 7 + 6 * r1 2) := ⟨_, rfl⟩; rw [← hr2] at s2
  have s3 := runs_inc (w := w) (7 : Fin 26) r2 pos
  obtain ⟨r3, hr3⟩ : ∃ x, x = setR r2 7 (r2 7 + 1) := ⟨_, rfl⟩; rw [← hr3] at s3
  have s4 := addCopies_spec (w := w) 2 13 14 (by decide) (by decide) (by decide) 1 r3 pos
    (by simp [hr3, hr2, hr1, setR_other, hz 14 (by decide)])
  obtain ⟨r4, hr4⟩ : ∃ x, x = setR r3 13 (r3 13 + 1 * r3 2) := ⟨_, rfl⟩; rw [← hr4] at s4
  have h1_2 : r1 2 = ρ 1 + 1 := by simp [hr1, setR_other, h2]
  have h3_2 : r3 2 = ρ 1 + 1 := by simp [hr3, hr2, setR_other, h1_2]
  have h4_2 : r4 2 = ρ 1 + 1 := by simp [hr4, setR_other, h3_2]
  have hz4 : ZeroFrom 14 r4 := fun i hi => by
    simp only [hr4, hr3, hr2, hr1]
    rw [setR_other_of_ge14 _ 13 _ (by decide) i hi, setR_other_of_ge14 _ 7 _ (by decide) i hi,
        setR_other_of_ge14 _ 7 _ (by decide) i hi, setR_other_of_ge14 _ 7 _ (by decide) i hi]
    exact hz i (by omega)
  have h4_13 : r4 13 = ρ 1 + 1 := by
    simp only [hr4, setR_same, h3_2]; simp [hr3, hr2, hr1, setR_other, hz 13 (by decide)]
  have h4_7 : r4 7 = ρ 5 + 6 * (ρ 1 + 1) + 1 := by
    simp only [hr4, setR_other _ _ (by decide : (7 : Fin 26) ≠ 13), hr3, hr2, setR_same, h1_2]
    simp [hr1, setR_same, hz 7 (by decide)]
  have s5 := addMulLinLoop_spec (m := m) (w := w) 2 13 7 (by decide) (by decide) (by decide) (by decide)
    18 5 (ρ 1 + 1) (ρ 5 + 6 * (ρ 1 + 1) + 1) r4 pos hz4 h4_13 h4_7 (by rw [h4_2]; exact hW1_le)
  rw [h4_2] at s5
  obtain ⟨r5, hr5⟩ : ∃ x, x = setR (setR r4 7 (ρ 5 + 6 * (ρ 1 + 1) + 1 + (ρ 1 + 1) * (18 * (ρ 1 + 1) + 5))) 13 0 := ⟨_, rfl⟩
  rw [← hr5] at s5
  have h5_7 : r5 7 = eS (ρ 1) (ρ 5) := by simp [hr5, setR_other, setR_same, heS]
  have h5_4 : r5 4 = ρ 4 := by simp [hr5, hr4, hr3, hr2, hr1, setR_other]
  have h5_5 : r5 5 = ρ 5 := by simp [hr5, hr4, hr3, hr2, hr1, setR_other]
  have h5_2 : r5 2 = ρ 1 + 1 := by simp [hr5, setR_other, h4_2]
  have hz5 : ZeroFrom 14 r5 := fun i hi => by
    simp only [hr5, setR_other_of_ge14 _ 13 _ (by decide) i hi, setR_other_of_ge14 _ 7 _ (by decide) i hi]
    exact hz4 i hi
  have s6 := zeroReg_spec (w := w) (4 : Fin 26) (r5 4) r5 pos rfl
  obtain ⟨r6, hr6⟩ : ∃ x, x = setR r5 4 0 := ⟨_, rfl⟩; rw [← hr6] at s6
  have s7 := addCopies_spec (w := w) 7 4 14 (by decide) (by decide) (by decide) 1 r6 pos
    (by simp [hr6, setR_other, hz5 14 (by decide)])
  obtain ⟨r7, hr7⟩ : ∃ x, x = setR r6 4 (r6 4 + 1 * r6 7) := ⟨_, rfl⟩; rw [← hr7] at s7
  have s8 := zeroReg_spec (w := w) (5 : Fin 26) (r7 5) r7 pos rfl
  obtain ⟨r8, hr8⟩ : ∃ x, x = setR r7 5 0 := ⟨_, rfl⟩; rw [← hr8] at s8
  have s9 := addCopies_spec (w := w) 7 5 14 (by decide) (by decide) (by decide) 1 r8 pos
    (by simp [hr8, hr7, hr6, setR_other, hz5 14 (by decide)])
  obtain ⟨r9, hr9⟩ : ∃ x, x = setR r8 5 (r8 5 + 1 * r8 7) := ⟨_, rfl⟩; rw [← hr9] at s9
  have s10 := addCopies_spec (w := w) 2 5 14 (by decide) (by decide) (by decide) 4 r9 pos
    (by simp [hr9, hr8, hr7, hr6, setR_other, hz5 14 (by decide)])
  obtain ⟨r10, hr10⟩ : ∃ x, x = setR r9 5 (r9 5 + 4 * r9 2) := ⟨_, rfl⟩; rw [← hr10] at s10
  have s11 := runs_inc (w := w) (5 : Fin 26) r10 pos
  obtain ⟨r11, hr11⟩ : ∃ x, x = setR r10 5 (r10 5 + 1) := ⟨_, rfl⟩; rw [← hr11] at s11
  have s12 := zeroReg_spec (w := w) (7 : Fin 26) (r11 7) r11 pos rfl
  obtain ⟨r12, hr12⟩ : ∃ x, x = setR r11 7 0 := ⟨_, rfl⟩; rw [← hr12] at s12
  have s13 := runs_dec (w := w) (0 : Fin 26) r12 pos
  obtain ⟨r13, hr13⟩ : ∃ x, x = setR r12 0 (r12 0 - 1) := ⟨_, rfl⟩; rw [← hr13] at s13
  have h6_7 : r6 7 = eS (ρ 1) (ρ 5) := by simp [hr6, setR_other, h5_7]
  have h7_5 : r7 5 = ρ 5 := by simp [hr7, hr6, setR_other, h5_5]
  have h8_7 : r8 7 = eS (ρ 1) (ρ 5) := by simp [hr8, hr7, setR_other, h6_7]
  have h9_2 : r9 2 = ρ 1 + 1 := by simp [hr9, hr8, hr7, hr6, setR_other, h5_2]
  have h11_7 : r11 7 = eS (ρ 1) (ρ 5) := by simp [hr11, hr10, hr9, setR_other, h8_7]
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5
    (runs_seq s6 (runs_seq s7 (runs_seq s8 (runs_seq s9 (runs_seq s10
    (runs_seq s11 (runs_seq s12 s13)))))))))))
  simp only [List.append_nil] at hseq
  rw [h1_2, h3_2, h5_4, h6_7, h7_5, h8_7, h9_2, h11_7] at hseq
  have hm : (ρ 1 + 1) * (18 * (16 * m + 10) + 5 + 10) ≤ (ρ 1 + 1) * (300 * m + 200) :=
    Nat.mul_le_mul_left _ (by omega)
  refine ⟨r13, fun i hi => by
    by_cases h7 : i = 7
    · subst h7; simp [hr13, hr12, setR_other, setR_same]
    · by_cases h13 : i = 13
      · subst h13; simp [hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, setR_other, setR_same]
      · simp only [hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6]
        rw [setR_other_of_ge7 _ 0 _ (by decide) i hi, setR_other _ _ h7,
            setR_other_of_ge7 _ 5 _ (by decide) i hi, setR_other_of_ge7 _ 5 _ (by decide) i hi,
            setR_other_of_ge7 _ 5 _ (by decide) i hi, setR_other_of_ge7 _ 5 _ (by decide) i hi,
            setR_other_of_ge7 _ 4 _ (by decide) i hi, setR_other_of_ge7 _ 4 _ (by decide) i hi]
        simp only [hr5, hr4, hr3, hr2, hr1, setR_other _ _ h13, setR_other _ _ h7]; exact hz i hi,
    by simp [hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, setR_same, setR_other],
    by simp [hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, setR_other],
    by simp [hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, setR_other],
    by simp [hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, setR_other],
    by
      simp only [hr13, hr12, hr11, hr10, hr9, hr8, setR_other _ _ (by decide : (4 : Fin 26) ≠ 0),
        setR_other _ _ (by decide : (4 : Fin 26) ≠ 7), setR_other _ _ (by decide : (4 : Fin 26) ≠ 5)]
      rw [hr7, setR_same, h6_7, hr6, setR_same]; omega,
    by
      simp only [hr13, hr12, setR_other _ _ (by decide : (5 : Fin 26) ≠ 0),
        setR_other _ _ (by decide : (5 : Fin 26) ≠ 7), hr11, hr10, setR_same, h9_2]
      rw [hr9, setR_same, h8_7, hr8, setR_same]; have := eS_add_state_eq (ρ 1) (ρ 5); omega,
    by simp [hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, setR_other],
    runs_mono (by omega) hseq⟩

/-- Forward `euLoopG` emitter: runs `ρ 0` iterations of `emitEuStepAt 1 2 3 4 5 6`. -/
def emitEuLoopFwd : Stmt 25 :=
  .whileNZ 0 (.seq (emitEuStepAt 1 2 3 4 5 6) euLoopFwdUpd)

theorem emitEuLoopFwd_spec {m : Nat} {w : List OutSym} :
    ∀ (k Ib p : Nat) (ρ : Regs 25) (pos : Nat),
      ZeroFrom 7 ρ → ρ 0 = k → ρ 2 = ρ 1 + 1 → ρ 4 = Ib → ρ 5 = p → ρ 6 = 0 →
      Ib ≤ m → (0 < k → Ib + 5 * (ρ 1 + 1) ≤ m) → ρ 3 + (ρ 1 + 1) ≤ m → p + k * euSize (ρ 1) ≤ m →
      Out Ib (4 * (ρ 1 + 1) + 1) p (k * euSize (ρ 1)) →
      Out (ρ 3) (ρ 1 + 1) p (k * euSize (ρ 1)) →
      ∃ ρ', ZeroFrom 7 ρ' ∧
        ρ' 0 = 0 ∧ ρ' 1 = ρ 1 ∧ ρ' 2 = ρ 2 ∧ ρ' 3 = ρ 3 ∧
        ρ' 4 = euBase (ρ 1) Ib k p ∧ ρ' 5 = p + k * euSize (ρ 1) ∧ ρ' 6 = 0 ∧
        Runs w emitEuLoopFwd ρ pos ρ' pos
          (k * ((ρ 1 + 1) * ((ρ 1 + 1) * (12192 * m + 2076) + 15900 * m + 7950) + 10200 * m + 6760) + 2)
          (encodeQuantumGates (compile m (euLoopG (ρ 3) (ρ 1) Ib k p)))
  | 0, Ib, p, ρ, pos, hz, h0, _, h4, h5, h6, _, _, _, _, _, _ => by
    refine ⟨ρ, hz, h0, rfl, rfl, rfl, by simp [euBase, h4], by simp [h5], h6, ?_⟩
    simp only [euLoopG, compile, List.flatMap_nil, encodeQuantumGates, List.flatMap_nil]
    exact ⟨2, by omega, Exec.whileZ h0⟩
  | k + 1, Ib, p, ρ, pos, hz, h0, h2, h4, h5, h6, hIb_le, hIbm, hNrm, hpm, hIbP, hNrP => by
    have hIbm' : Ib + 5 * (ρ 1 + 1) ≤ m := hIbm (Nat.succ_pos k)
    have hk1 : (k + 1) * euSize (ρ 1) = euSize (ρ 1) + k * euSize (ρ 1) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    have hstep := emitEuStepAt_spec (m := m) (w := w) 1 2 3 4 5 6
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      ρ pos hz h6 h2 (by rw [h4]; exact hIbm') hNrm (by omega)
      (by rw [h4, h5]; unfold Out at hIbP ⊢; omega)
      (by rw [h5]; unfold Out at hNrP ⊢; omega)
    rw [h4, h5] at hstep
    have hupd := euLoopFwdUpd_spec (m := m) (w := w) ρ pos hz h2 (by omega) (by omega)
    obtain ⟨ρ1, hz1, h1_0, h1_1, h1_2, h1_3, h1_4, h1_5, h1_6, hrunUpd⟩ := hupd
    have hbody := runs_seq hstep hrunUpd
    simp only [List.append_nil] at hbody
    have heS_add := eS_add_state_eq (ρ 1) p
    have heu_ge : 5 * (ρ 1 + 1) ≤ euSize (ρ 1) := by rw [euSize_closed]; omega
    have hrec := emitEuLoopFwd_spec (m := m) (w := w) k (eS (ρ 1) p) (p + euSize (ρ 1)) ρ1 pos hz1
      (by omega) (by rw [h1_2, h1_1]; exact h2) (by rw [h1_4, h5])
      (by rw [h1_5, h5]) (by rw [h1_6, h6])
      (by omega)
      (fun hkpos => by
        have hk2 : 2 * euSize (ρ 1) ≤ (k + 1) * euSize (ρ 1) :=
          Nat.mul_le_mul_right _ (by omega)
        rw [h1_1]; omega)
      (by rw [h1_3, h1_1]; exact hNrm)
      (by rw [h1_1]; omega)
      (by rw [h1_1]; unfold Out; left; omega)
      (by rw [h1_3, h1_1]; unfold Out at hNrP ⊢; omega)
    rw [h1_1, h1_2, h1_3] at hrec
    obtain ⟨ρ2, hz2, h2_0, h2_1, h2_2, h2_3, h2_4, h2_5, h2_6, hrunRec⟩ := hrec
    refine ⟨ρ2, hz2, h2_0, h2_1, h2_2, h2_3, h2_4, by rw [h2_5, hk1, Nat.add_assoc], h2_6, ?_⟩
    obtain ⟨cb, hcb, heb⟩ := hbody
    obtain ⟨cr, hcr, her⟩ := hrunRec
    have hout :
        encodeQuantumGates (compile m
          (euStepG Ib (Ib + (ρ 1 + 1)) (Ib + 2 * (ρ 1 + 1)) (Ib + 3 * (ρ 1 + 1))
            (Ib + 4 * (ρ 1 + 1)) (ρ 3) (ρ 1) p)) ++
        encodeQuantumGates (compile m (euLoopG (ρ 3) (ρ 1) (eS (ρ 1) p) k (p + euSize (ρ 1)))) =
        encodeQuantumGates (compile m (euLoopG (ρ 3) (ρ 1) Ib (k + 1) p)) := by
      change _ = encodeQuantumGates (compile m
        (euStepG Ib (Ib + (ρ 1 + 1)) (Ib + 2 * (ρ 1 + 1)) (Ib + 3 * (ρ 1 + 1))
          (Ib + 4 * (ρ 1 + 1)) (ρ 3) (ρ 1) p ++
         euLoopG (ρ 3) (ρ 1) (eS (ρ 1) p) k (p + euSize (ρ 1))))
      rw [encodeQuantumGates_compile_append]
    have hmul : (ρ 1 + 1) * ((ρ 1 + 1) * (12192 * m + 2076) + 15600 * m + 7750) +
        (ρ 1 + 1) * (300 * m + 200) =
        (ρ 1 + 1) * ((ρ 1 + 1) * (12192 * m + 2076) + 15900 * m + 7950) := by
      rw [← Nat.mul_add]; exact congrArg ((ρ 1 + 1) * ·) (by omega)
    have htot : (k + 1) * ((ρ 1 + 1) * ((ρ 1 + 1) * (12192 * m + 2076) + 15900 * m + 7950) + 10200 * m + 6760) + 2 =
        k * ((ρ 1 + 1) * ((ρ 1 + 1) * (12192 * m + 2076) + 15900 * m + 7950) + 10200 * m + 6760) + 2 +
        ((ρ 1 + 1) * ((ρ 1 + 1) * (12192 * m + 2076) + 15900 * m + 7950) + 10200 * m + 6760) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    rw [← hout]
    exact ⟨cb + cr + 4, by omega, Exec.whileS (by omega : ρ 0 ≠ 0) heb her⟩

/-- Reverse tail loop step setup: decrements `0` and loads `4 = pCur - (4*(w+1) + 1) = eS w pPrev`. -/
def euLoopRevPrep : Stmt 25 :=
  .seq (.dec 0)
  (.seq (addCopies 5 4 14 1)
  (.seq (RMEmitGcdFull.subCopies 2 4 14 4)
        (.dec 4)))

/-- Reverse tail loop step cleanup: zeroes `4` and subtracts `euSize (ρ 1)` from `5`, restoring `ZeroFrom 7`. -/
def euLoopRevClean : Stmt 25 :=
  .seq (zeroReg 4)
  (.seq (addCopies 2 7 14 10)
  (.seq (incN 7 2)
  (.seq (addCopies 2 13 14 1)
  (.seq (addMulLinLoop 2 13 7 18 5)
  (.seq (RMEmitGcdFull.subOne 7 5 14)
        (zeroReg 7))))))

/-- Reverse tail loop for `euLoopG`: emits
    `(euLoopG (ρ 3) (ρ 1) (eS (ρ 1) p) k (p + euSize (ρ 1))).reverse`
    with entry `0 = k, 1 = w, 2 = w + 1, 3 = Nr, 4 = 0, 5 = p + k * euSize w, 6 = 0`
    and exit `0 = 0, 4 = 0, 5 = p, 6 = 0`. -/
def emitEuLoopRevTail : Stmt 25 :=
  .whileNZ 0 (.seq euLoopRevPrep (.seq (emitEuStepRevAt 1 2 3 4 5 6) euLoopRevClean))

private theorem euLoopRevPrep_spec {m : Nat} {w : List OutSym} (k pPrev : Nat)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 7 ρ)
    (h0 : ρ 0 = k + 1) (h2 : ρ 2 = ρ 1 + 1) (h4 : ρ 4 = 0)
    (h5 : ρ 5 = pPrev + euSize (ρ 1)) (h5m : pPrev + euSize (ρ 1) ≤ m) :
    ∃ ρ', ZeroFrom 7 ρ' ∧
      ρ' 0 = k ∧ ρ' 1 = ρ 1 ∧ ρ' 2 = ρ 2 ∧ ρ' 3 = ρ 3 ∧
      ρ' 4 = eS (ρ 1) pPrev ∧ ρ' 5 = pPrev + euSize (ρ 1) ∧ ρ' 6 = ρ 6 ∧
      Runs w euLoopRevPrep ρ pos ρ' pos (100 * m + 60) [] := by
  have heS_add := eS_add_state_eq (ρ 1) pPrev
  have heu := euSize_closed (ρ 1)
  have s1 := runs_dec (w := w) (0 : Fin 26) ρ pos
  obtain ⟨r1, hr1⟩ : ∃ x, x = setR ρ 0 (ρ 0 - 1) := ⟨_, rfl⟩; rw [← hr1] at s1
  have s2 := addCopies_spec (w := w) 5 4 14 (by decide) (by decide) (by decide) 1 r1 pos
    (by simp [hr1, setR_other, hz 14 (by decide)])
  obtain ⟨r2, hr2⟩ : ∃ x, x = setR r1 4 (r1 4 + 1 * r1 5) := ⟨_, rfl⟩; rw [← hr2] at s2
  have s3 := RMEmitGcdFull.subCopies_spec (w := w) 2 4 14 (by decide) (by decide) (by decide) 4 r2 pos
    (by simp [hr2, hr1, setR_other, hz 14 (by decide)])
  obtain ⟨r3, hr3⟩ : ∃ x, x = setR r2 4 (r2 4 - 4 * r2 2) := ⟨_, rfl⟩; rw [← hr3] at s3
  have s4 := runs_dec (w := w) (4 : Fin 26) r3 pos
  obtain ⟨r4, hr4⟩ : ∃ x, x = setR r3 4 (r3 4 - 1) := ⟨_, rfl⟩; rw [← hr4] at s4
  have h1_5 : r1 5 = pPrev + euSize (ρ 1) := by simp [hr1, setR_other, h5]
  have h2_2 : r2 2 = ρ 1 + 1 := by simp [hr2, hr1, setR_other, h2]
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 s4))
  simp only [List.append_nil] at hseq
  rw [h1_5, h2_2] at hseq
  refine ⟨r4, fun i hi => by
    simp only [hr4, hr3, hr2, hr1]
    rw [setR_other_of_ge7 _ 4 _ (by decide) i hi, setR_other_of_ge7 _ 4 _ (by decide) i hi,
        setR_other_of_ge7 _ 4 _ (by decide) i hi, setR_other_of_ge7 _ 0 _ (by decide) i hi]
    exact hz i hi,
    by simp [hr4, hr3, hr2, hr1, setR_other, setR_same, h0],
    by simp [hr4, hr3, hr2, hr1, setR_other],
    by simp [hr4, hr3, hr2, hr1, setR_other],
    by simp [hr4, hr3, hr2, hr1, setR_other],
    by
      simp only [hr4, hr3, setR_same, h2_2]; simp only [hr2, setR_same, h1_5]
      have h1_4 : r1 4 = 0 := by simp [hr1, setR_other, h4]
      rw [h1_4]; omega,
    by simp [hr4, hr3, hr2, setR_other, h1_5],
    by simp [hr4, hr3, hr2, hr1, setR_other],
    runs_mono (by omega) hseq⟩

private theorem euLoopRevClean_spec {m : Nat} {w : List OutSym} (pPrev : Nat)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 7 ρ)
    (h2 : ρ 2 = ρ 1 + 1) (h4m : ρ 4 ≤ m) (h5 : ρ 5 = pPrev + euSize (ρ 1))
    (h5m : pPrev + euSize (ρ 1) ≤ m) :
    ∃ ρ', ZeroFrom 7 ρ' ∧
      ρ' 0 = ρ 0 ∧ ρ' 1 = ρ 1 ∧ ρ' 2 = ρ 2 ∧ ρ' 3 = ρ 3 ∧
      ρ' 4 = 0 ∧ ρ' 5 = pPrev ∧ ρ' 6 = ρ 6 ∧
      Runs w euLoopRevClean ρ pos ρ' pos ((ρ 1 + 1) * (300 * m + 200) + 250 * m + 160) [] := by
  have heu := euSize_closed (ρ 1)
  have hW1_le : ρ 1 + 1 ≤ m := by omega
  have heu_le : euSize (ρ 1) ≤ m := by omega
  have s1 := zeroReg_spec (w := w) (4 : Fin 26) (ρ 4) ρ pos rfl
  obtain ⟨r1, hr1⟩ : ∃ x, x = setR ρ 4 0 := ⟨_, rfl⟩; rw [← hr1] at s1
  have s2 := addCopies_spec (w := w) 2 7 14 (by decide) (by decide) (by decide) 10 r1 pos
    (by simp [hr1, setR_other, hz 14 (by decide)])
  obtain ⟨r2, hr2⟩ : ∃ x, x = setR r1 7 (r1 7 + 10 * r1 2) := ⟨_, rfl⟩; rw [← hr2] at s2
  have s3 := incN_spec (w := w) (7 : Fin 26) 2 r2 pos
  obtain ⟨r3, hr3⟩ : ∃ x, x = setR r2 7 (r2 7 + 2) := ⟨_, rfl⟩; rw [← hr3] at s3
  have s4 := addCopies_spec (w := w) 2 13 14 (by decide) (by decide) (by decide) 1 r3 pos
    (by simp [hr3, hr2, hr1, setR_other, hz 14 (by decide)])
  obtain ⟨r4, hr4⟩ : ∃ x, x = setR r3 13 (r3 13 + 1 * r3 2) := ⟨_, rfl⟩; rw [← hr4] at s4
  have h1_2 : r1 2 = ρ 1 + 1 := by simp [hr1, setR_other, h2]
  have h3_2 : r3 2 = ρ 1 + 1 := by simp [hr3, hr2, setR_other, h1_2]
  have h4_2 : r4 2 = ρ 1 + 1 := by simp [hr4, setR_other, h3_2]
  have hz4 : ZeroFrom 14 r4 := fun i hi => by
    simp only [hr4, hr3, hr2, hr1]
    rw [setR_other_of_ge14 _ 13 _ (by decide) i hi, setR_other_of_ge14 _ 7 _ (by decide) i hi,
        setR_other_of_ge14 _ 7 _ (by decide) i hi, setR_other_of_ge14 _ 4 _ (by decide) i hi]
    exact hz i (by omega)
  have h4_13 : r4 13 = ρ 1 + 1 := by
    simp only [hr4, setR_same, h3_2]; simp [hr3, hr2, hr1, setR_other, hz 13 (by decide)]
  have h4_7 : r4 7 = 10 * (ρ 1 + 1) + 2 := by
    simp only [hr4, setR_other _ _ (by decide : (7 : Fin 26) ≠ 13), hr3, hr2, setR_same, h1_2]
    simp [hr1, setR_other, hz 7 (by decide)]
  have s5 := addMulLinLoop_spec (m := m) (w := w) 2 13 7 (by decide) (by decide) (by decide) (by decide)
    18 5 (ρ 1 + 1) (10 * (ρ 1 + 1) + 2) r4 pos hz4 h4_13 h4_7 (by rw [h4_2]; exact hW1_le)
  rw [h4_2] at s5
  obtain ⟨r5, hr5⟩ : ∃ x, x = setR (setR r4 7 (10 * (ρ 1 + 1) + 2 + (ρ 1 + 1) * (18 * (ρ 1 + 1) + 5))) 13 0 := ⟨_, rfl⟩
  rw [← hr5] at s5
  have h5_7 : r5 7 = euSize (ρ 1) := by simp [hr5, setR_other, setR_same, heu]
  have h5_5 : r5 5 = pPrev + euSize (ρ 1) := by simp [hr5, hr4, hr3, hr2, hr1, setR_other, h5]
  have hz5 : ZeroFrom 14 r5 := fun i hi => by
    simp only [hr5, setR_other_of_ge14 _ 13 _ (by decide) i hi, setR_other_of_ge14 _ 7 _ (by decide) i hi]
    exact hz4 i hi
  have s6 := RMEmitGcdFull.subOne_spec (w := w) (7 : Fin 26) 5 14 (by decide) (by decide) (by decide)
    r5 pos (hz5 14 (by decide))
  obtain ⟨r6, hr6⟩ : ∃ x, x = setR r5 5 (r5 5 - r5 7) := ⟨_, rfl⟩; rw [← hr6] at s6
  have h6_7 : r6 7 = euSize (ρ 1) := by simp [hr6, setR_other, h5_7]
  have s7 := zeroReg_spec (w := w) (7 : Fin 26) (r6 7) r6 pos rfl
  obtain ⟨r7, hr7⟩ : ∃ x, x = setR r6 7 0 := ⟨_, rfl⟩; rw [← hr7] at s7
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6 s7)))))
  simp only [List.append_nil] at hseq
  rw [h1_2, h3_2, h5_7, h6_7] at hseq
  have hm : (ρ 1 + 1) * (18 * (16 * m + 10) + 5 + 10) ≤ (ρ 1 + 1) * (300 * m + 200) :=
    Nat.mul_le_mul_left _ (by omega)
  refine ⟨r7, fun i hi => by
    by_cases h7 : i = 7
    · subst h7; simp [hr7, setR_same]
    · by_cases h13 : i = 13
      · subst h13; simp [hr7, hr6, hr5, setR_other, setR_same]
      · simp only [hr7, hr6, setR_other _ _ h7, setR_other_of_ge7 _ 5 _ (by decide) i hi,
          hr5, hr4, hr3, hr2, hr1, setR_other _ _ h13,
          setR_other_of_ge7 _ 4 _ (by decide) i hi]
        exact hz i hi,
    by simp [hr7, hr6, hr5, hr4, hr3, hr2, hr1, setR_other],
    by simp [hr7, hr6, hr5, hr4, hr3, hr2, hr1, setR_other],
    by simp [hr7, hr6, hr5, hr4, hr3, hr2, hr1, setR_other],
    by simp [hr7, hr6, hr5, hr4, hr3, hr2, hr1, setR_other],
    by simp [hr7, hr6, hr5, hr4, hr3, hr2, setR_other, hr1, setR_same],
    by simp [hr7, hr6, setR_other, setR_same, h5_5, h5_7],
    by simp [hr7, hr6, hr5, hr4, hr3, hr2, hr1, setR_other],
    runs_mono (by omega) hseq⟩

theorem emitEuLoopRevTail_spec {m : Nat} {w : List OutSym} :
    ∀ (k p : Nat) (ρ : Regs 25) (pos : Nat),
      ZeroFrom 7 ρ → ρ 0 = k → ρ 2 = ρ 1 + 1 → ρ 4 = 0 →
      ρ 5 = p + k * euSize (ρ 1) → ρ 6 = 0 →
      ρ 3 + (ρ 1 + 1) ≤ m → p + (k + 1) * euSize (ρ 1) ≤ m →
      Out (ρ 3) (ρ 1 + 1) (p + euSize (ρ 1)) (k * euSize (ρ 1)) →
      ∃ ρ', ZeroFrom 7 ρ' ∧
        ρ' 0 = 0 ∧ ρ' 1 = ρ 1 ∧ ρ' 2 = ρ 2 ∧ ρ' 3 = ρ 3 ∧
        ρ' 4 = 0 ∧ ρ' 5 = p ∧ ρ' 6 = 0 ∧
        Runs w emitEuLoopRevTail ρ pos ρ' pos
          (k * ((ρ 1 + 1) * ((ρ 1 + 1) * (12192 * m + 2130) + 16300 * m + 8350) + 17800 * m + 11400) + 2)
          (encodeQuantumGates (compile m
            (euLoopG (ρ 3) (ρ 1) (eS (ρ 1) p) k (p + euSize (ρ 1))).reverse))
  | 0, p, ρ, pos, hz, h0, _, h4, h5, h6, _, _, _ => by
    refine ⟨ρ, hz, h0, rfl, rfl, rfl, h4, by simp [h5], h6, ?_⟩
    simp only [euLoopG, List.reverse_nil, compile, List.flatMap_nil, encodeQuantumGates, List.flatMap_nil]
    exact ⟨2, by omega, Exec.whileZ h0⟩
  | k + 1, p, ρ, pos, hz, h0, h2, h4, h5, h6, hNrm, hpm, hNrP => by
    have hk1 : (k + 1) * euSize (ρ 1) = k * euSize (ρ 1) + euSize (ρ 1) := by rw [Nat.add_mul, Nat.one_mul]
    have hk2 : (k + 1 + 1) * euSize (ρ 1) = (k + 1) * euSize (ρ 1) + euSize (ρ 1) := by rw [Nat.add_mul, Nat.one_mul]
    let pPrev := p + k * euSize (ρ 1)
    let pCur := pPrev + euSize (ρ 1)
    have h5' : ρ 5 = pPrev + euSize (ρ 1) := by rw [h5, hk1, Nat.add_assoc]
    have hprep := euLoopRevPrep_spec (m := m) (w := w) k pPrev ρ pos hz h0 h2 h4 h5' (by omega)
    obtain ⟨ρ1, hz1, h1_0, h1_1, h1_2, h1_3, h1_4, h1_5, h1_6, hrunPrep⟩ := hprep
    have heS_add := eS_add_state_eq (ρ 1) pPrev
    have heu_ge : 5 * (ρ 1 + 1) ≤ euSize (ρ 1) := by rw [euSize_closed]; omega
    have hstep := emitEuStepRevAt_spec (m := m) (w := w) 1 2 3 4 5 6
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      ρ1 pos hz1 (by rw [h1_6, h6]) (by rw [h1_2, h1_1]; exact h2)
      (by rw [h1_4, h1_1]; omega)
      (by rw [h1_3, h1_1]; exact hNrm)
      (by rw [h1_5, h1_1]; omega)
      (by rw [h1_4, h1_5, h1_1]; unfold Out; left; omega)
      (by rw [h1_3, h1_5, h1_1]; unfold Out at hNrP ⊢; omega)
    rw [h1_1, h1_3, h1_4, h1_5] at hstep
    have hclean := euLoopRevClean_spec (m := m) (w := w) pPrev ρ1 pos hz1
      (by rw [h1_2, h1_1]; exact h2) (by rw [h1_4]; omega) (by rw [h1_5, h1_1]) (by rw [h1_1]; omega)
    rw [h1_1] at hclean
    obtain ⟨ρ2, hz2, h2_0, h2_1, h2_2, h2_3, h2_4, h2_5, h2_6, hrunClean⟩ := hclean
    have hbody := runs_seq hrunPrep (runs_seq hstep hrunClean)
    simp only [List.nil_append, List.append_nil] at hbody
    have hrec := emitEuLoopRevTail_spec (m := m) (w := w) k p ρ2 pos hz2
      (by rw [h2_0, h1_0]) (by rw [h2_2, h1_2, h2_1]; exact h2) h2_4
      (by rw [h2_5, h2_1]) (by rw [h2_6, h1_6, h6])
      (by rw [h2_3, h1_3, h2_1]; exact hNrm)
      (by rw [h2_1]; omega)
      (by rw [h2_3, h1_3, h2_1]; unfold Out at hNrP ⊢; omega)
    rw [h2_1, h2_2, h1_2, h2_3, h1_3] at hrec
    obtain ⟨ρ3, hz3, h3_0, h3_1, h3_2, h3_3, h3_4, h3_5, h3_6, hrunRec⟩ := hrec
    refine ⟨ρ3, hz3, h3_0, h3_1, h3_2, h3_3, h3_4, h3_5, h3_6, ?_⟩
    obtain ⟨cb, hcb, heb⟩ := hbody
    obtain ⟨cr, hcr, her⟩ := hrunRec
    have hout :
        encodeQuantumGates (compile m
          (euStepG (eS (ρ 1) pPrev) (eS (ρ 1) pPrev + (ρ 1 + 1)) (eS (ρ 1) pPrev + 2 * (ρ 1 + 1))
            (eS (ρ 1) pPrev + 3 * (ρ 1 + 1)) (eS (ρ 1) pPrev + 4 * (ρ 1 + 1)) (ρ 3) (ρ 1) pCur).reverse) ++
        encodeQuantumGates (compile m (euLoopG (ρ 3) (ρ 1) (eS (ρ 1) p) k (p + euSize (ρ 1))).reverse) =
        encodeQuantumGates (compile m (euLoopG (ρ 3) (ρ 1) (eS (ρ 1) p) (k + 1) (p + euSize (ρ 1))).reverse) := by
      have hsnoc := euLoopG_snoc_shift (ρ 3) (ρ 1) k (eS (ρ 1) p) (p + euSize (ρ 1))
      dsimp only at hsnoc
      have hp1 : p + euSize (ρ 1) + k * euSize (ρ 1) = pCur := by dsimp only [pCur, pPrev]; omega
      have hIb1 : (if k = 0 then eS (ρ 1) p else eS (ρ 1) (p + euSize (ρ 1) + (k - 1) * euSize (ρ 1))) =
          eS (ρ 1) pPrev := by
        cases k with
        | zero => simp [pPrev]
        | succ j =>
          simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
          congr 1; dsimp only [pPrev]; rw [Nat.add_mul, Nat.one_mul]; omega
      rw [hp1, hIb1] at hsnoc
      rw [hsnoc, List.reverse_append, encodeQuantumGates_compile_append]
    have hmul : (ρ 1 + 1) * ((ρ 1 + 1) * (12192 * m + 2130) + 16000 * m + 8150) +
        (ρ 1 + 1) * (300 * m + 200) =
        (ρ 1 + 1) * ((ρ 1 + 1) * (12192 * m + 2130) + 16300 * m + 8350) := by
      rw [← Nat.mul_add]; exact congrArg ((ρ 1 + 1) * ·) (by omega)
    have htot : (k + 1) * ((ρ 1 + 1) * ((ρ 1 + 1) * (12192 * m + 2130) + 16300 * m + 8350) + 17800 * m + 11400) + 2 =
        k * ((ρ 1 + 1) * ((ρ 1 + 1) * (12192 * m + 2130) + 16300 * m + 8350) + 17800 * m + 11400) + 2 +
        ((ρ 1 + 1) * ((ρ 1 + 1) * (12192 * m + 2130) + 16300 * m + 8350) + 17800 * m + 11400) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    rw [← hout]
    exact ⟨cb + cr + 4, by omega, Exec.whileS (by omega : ρ 0 ≠ 0) heb her⟩

/-! ## 3. `invInitG` forward and reverse emitters -/

/-- Forward `invInitG Ab Nr w p`: `copyG Nr p n ++ copyG Ab (p + n) n ++ [AG.x (p + 3*n), AG.x (p + 4*n)]`. -/
def emitInvInitAt (rAb rNr rW1 rP : Fin 26) : Stmt 25 :=
  .seq (emitCopyLin rNr rP rW1 0 0 0 0)
  (.seq (emitCopyLin rAb rP rW1 0 0 1 0)
  (.seq (emitXLin rP rW1 3 0)
        (emitXLin rP rW1 4 0)))

theorem emitInvInitAt_spec {m : Nat} {w : List OutSym} (rAb rNr rW1 rP : Fin 26)
    (hAb : rAb.val < 14) (hNr : rNr.val < 14) (hW1 : rW1.val < 14) (hP : rP.val < 14)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ)
    (hAbm : ρ rAb + ρ rW1 ≤ m) (hNrm : ρ rNr + ρ rW1 ≤ m)
    (hPm : ρ rP + invStateSize (ρ rW1 - 1) ≤ m) (hW1pos : 1 ≤ ρ rW1)
    (hAbP : Out (ρ rAb) (ρ rW1) (ρ rP) (invStateSize (ρ rW1 - 1)))
    (hNrP : Out (ρ rNr) (ρ rW1) (ρ rP) (invStateSize (ρ rW1 - 1))) :
    Runs w (emitInvInitAt rAb rNr rW1 rP) ρ pos ρ pos
      (ρ rW1 * (512 * m + 64) + 1200 * m + 600)
      (encodeQuantumGates (compile m (invInitG (ρ rAb) (ρ rNr) (ρ rW1 - 1) (ρ rP)))) := by
  have hW1eq : ρ rW1 - 1 + 1 = ρ rW1 := by omega
  have his : invStateSize (ρ rW1 - 1) = 4 * ρ rW1 + 1 := by unfold invStateSize; omega
  unfold Out at hAbP hNrP
  have s1 := emitCopyLin_spec (m := m) (w := w) rNr rP rW1 hNr hP hW1 0 0 0 0 ρ pos hz
    (by omega) (by omega) (by omega)
  have s2 := emitCopyLin_spec (m := m) (w := w) rAb rP rW1 hAb hP hW1 0 0 1 0 ρ pos hz
    (by omega) (by omega) (by omega)
  have s3 := emitXLin_spec (m := m) (w := w) rP rW1 hP hW1 3 0 ρ pos hz (by omega)
  have s4 := emitXLin_spec (m := m) (w := w) rP rW1 hP hW1 4 0 ρ pos hz (by omega)
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 s4))
  simp only [Nat.zero_mul, Nat.one_mul, Nat.add_zero] at hseq
  have hout :
      encodeQuantumGates (compile m (copyG (ρ rNr) (ρ rP) (ρ rW1))) ++
      (encodeQuantumGates (compile m (copyG (ρ rAb) (ρ rP + ρ rW1) (ρ rW1))) ++
       (encodeQuantumGates (compile m [AG.x (ρ rP + 3 * ρ rW1)]) ++
        encodeQuantumGates (compile m [AG.x (ρ rP + 4 * ρ rW1)]))) =
      encodeQuantumGates (compile m (invInitG (ρ rAb) (ρ rNr) (ρ rW1 - 1) (ρ rP))) := by
    unfold invInitG; rw [hW1eq]
    have hp : [AG.x (ρ rP + 3 * ρ rW1), AG.x (ρ rP + 4 * ρ rW1)] =
        [AG.x (ρ rP + 3 * ρ rW1)] ++ [AG.x (ρ rP + 4 * ρ rW1)] := rfl
    rw [hp]; simp only [encodeQuantumGates_compile_append, List.append_assoc]
  rw [hout] at hseq
  have hmul : ρ rW1 * (192 * m + 27) + ρ rW1 * (192 * m + 27) ≤ ρ rW1 * (512 * m + 64) := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
  exact runs_mono (by omega) hseq

/-- Reverse `invInitG Ab Nr w p`. -/
def emitInvInitRevAt (rAb rNr rW1 rP : Fin 26) : Stmt 25 :=
  .seq (emitXLin rP rW1 4 0)
  (.seq (emitXLin rP rW1 3 0)
  (.seq (emitCopyLinRev rAb rP rW1 0 0 1 0)
        (emitCopyLinRev rNr rP rW1 0 0 0 0)))

theorem emitInvInitRevAt_spec {m : Nat} {w : List OutSym} (rAb rNr rW1 rP : Fin 26)
    (hAb : rAb.val < 14) (hNr : rNr.val < 14) (hW1 : rW1.val < 14) (hP : rP.val < 14)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ)
    (hAbm : ρ rAb + ρ rW1 ≤ m) (hNrm : ρ rNr + ρ rW1 ≤ m)
    (hPm : ρ rP + invStateSize (ρ rW1 - 1) ≤ m) (hW1pos : 1 ≤ ρ rW1)
    (hAbP : Out (ρ rAb) (ρ rW1) (ρ rP) (invStateSize (ρ rW1 - 1)))
    (hNrP : Out (ρ rNr) (ρ rW1) (ρ rP) (invStateSize (ρ rW1 - 1))) :
    Runs w (emitInvInitRevAt rAb rNr rW1 rP) ρ pos ρ pos
      (ρ rW1 * (512 * m + 100) + 1200 * m + 600)
      (encodeQuantumGates (compile m (invInitG (ρ rAb) (ρ rNr) (ρ rW1 - 1) (ρ rP)).reverse)) := by
  have hW1eq : ρ rW1 - 1 + 1 = ρ rW1 := by omega
  have his : invStateSize (ρ rW1 - 1) = 4 * ρ rW1 + 1 := by unfold invStateSize; omega
  unfold Out at hAbP hNrP
  have s1 := emitXLin_spec (m := m) (w := w) rP rW1 hP hW1 4 0 ρ pos hz (by omega)
  have s2 := emitXLin_spec (m := m) (w := w) rP rW1 hP hW1 3 0 ρ pos hz (by omega)
  have s3 := emitCopyLinRev_spec (m := m) (w := w) rAb rP rW1 hAb hP hW1 0 0 1 0 ρ pos hz
    (by omega) (by omega) (by omega)
  have s4 := emitCopyLinRev_spec (m := m) (w := w) rNr rP rW1 hNr hP hW1 0 0 0 0 ρ pos hz
    (by omega) (by omega) (by omega)
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 s4))
  simp only [Nat.zero_mul, Nat.one_mul, Nat.add_zero] at hseq
  have hout :
      encodeQuantumGates (compile m [AG.x (ρ rP + 4 * ρ rW1)]) ++
      (encodeQuantumGates (compile m [AG.x (ρ rP + 3 * ρ rW1)]) ++
       (encodeQuantumGates (compile m (copyG (ρ rAb) (ρ rP + ρ rW1) (ρ rW1)).reverse) ++
        encodeQuantumGates (compile m (copyG (ρ rNr) (ρ rP) (ρ rW1)).reverse))) =
      encodeQuantumGates (compile m (invInitG (ρ rAb) (ρ rNr) (ρ rW1 - 1) (ρ rP)).reverse) := by
    unfold invInitG; rw [hW1eq]
    have hp : [AG.x (ρ rP + 3 * ρ rW1), AG.x (ρ rP + 4 * ρ rW1)] =
        [AG.x (ρ rP + 3 * ρ rW1)] ++ [AG.x (ρ rP + 4 * ρ rW1)] := rfl
    rw [hp]
    simp only [List.reverse_append, List.reverse_singleton, encodeQuantumGates_compile_append, List.append_assoc]
  rw [hout] at hseq
  have hmul : ρ rW1 * (192 * m + 40) + ρ rW1 * (192 * m + 40) ≤ ρ rW1 * (512 * m + 100) := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
  exact runs_mono (by omega) hseq

end PvsBQP.Stage4.RMEmitGcdClean
