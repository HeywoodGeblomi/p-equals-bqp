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


/-! ## 4. Generic register-frame shifting (`shiftStmt`) -/

/-- Shift a register index in `Fin (k + 1)` upward by `d`. -/
def shiftReg (d k : Nat) (r : Fin (k + 1)) : Fin (d + k + 1) :=
  ⟨d + r.val, by omega⟩

/-- Shift every register reference in `s : Stmt k` upward by `d`, leaving registers `0 .. d - 1`
    untouched. -/
def shiftStmt (d : Nat) {k : Nat} : Stmt k → Stmt (d + k)
  | .skip => .skip
  | .inc r => .inc (shiftReg d k r)
  | .dec r => .dec (shiftReg d k r)
  | .emit sym => .emit sym
  | .seq a b => .seq (shiftStmt d a) (shiftStmt d b)
  | .whileNZ r body => .whileNZ (shiftReg d k r) (shiftStmt d body)
  | .ifZ r a b => .ifZ (shiftReg d k r) (shiftStmt d a) (shiftStmt d b)
  | .ifSym sym a b => .ifSym sym (shiftStmt d a) (shiftStmt d b)
  | .adv => .adv
  | .rewind => .rewind

/-- Replace registers `d .. d + k` of `ρ` with `ρ1`, keeping registers `0 .. d - 1` unchanged. -/
def patchHi (d k : Nat) (ρ : Regs (d + k)) (ρ1 : Regs k) : Regs (d + k) :=
  fun j => if h : d ≤ j.val then ρ1 ⟨j.val - d, by omega⟩ else ρ j

private theorem patchHi_lo {d k : Nat} (ρ : Regs (d + k)) (ρ1 : Regs k)
    (j : Fin (d + k + 1)) (hj : j.val < d) : patchHi d k ρ ρ1 j = ρ j := by
  unfold patchHi
  have h : ¬ d ≤ j.val := by omega
  simp [h]

private theorem patchHi_hi {d k : Nat} (ρ : Regs (d + k)) (ρ1 : Regs k) (i : Fin (k + 1)) :
    patchHi d k ρ ρ1 (shiftReg d k i) = ρ1 i := by
  unfold patchHi shiftReg
  have h : d ≤ d + i.val := Nat.le_add_right d i.val
  simp only [h, ↓reduceDIte]
  congr 1; apply Fin.ext; dsimp; omega

private theorem patchHi_id {d k : Nat} (ρ : Regs (d + k)) (ρ0 : Regs k)
    (hm : ∀ i : Fin (k + 1), ρ (shiftReg d k i) = ρ0 i) :
    patchHi d k ρ ρ0 = ρ := by
  funext j
  unfold patchHi
  split
  · rename_i h
    have := hm ⟨j.val - d, by omega⟩
    rw [← this]; congr 1; apply Fin.ext; dsimp [shiftReg]; omega
  · rfl

private theorem patchHi_patchHi {d k : Nat} (ρ : Regs (d + k)) (ρ1 ρ2 : Regs k) :
    patchHi d k (patchHi d k ρ ρ1) ρ2 = patchHi d k ρ ρ2 := by
  funext j; unfold patchHi; split <;> rfl

private theorem setR_shiftReg {d k : Nat} (ρ : Regs (d + k)) (ρ0 : Regs k)
    (hm : ∀ i : Fin (k + 1), ρ (shiftReg d k i) = ρ0 i) (r : Fin (k + 1)) (v : Nat) :
    setR ρ (shiftReg d k r) v = patchHi d k ρ (setR ρ0 r v) := by
  funext j
  unfold patchHi setR
  by_cases h : d ≤ j.val
  · simp only [h, ↓reduceDIte]
    by_cases heq : j = shiftReg d k r
    · subst heq
      have hr : (⟨d + r.val - d, by omega⟩ : Fin (k + 1)) = r := by apply Fin.ext; dsimp; omega
      simp [shiftReg]
    · have hne : (⟨j.val - d, by omega⟩ : Fin (k + 1)) ≠ r := by
        intro h'; apply heq; apply Fin.ext; dsimp [shiftReg]
        have := congrArg Fin.val h'; dsimp at this; omega
      simp only [heq, hne, ↓reduceIte]
      have := hm ⟨j.val - d, by omega⟩
      rw [← this]; congr 1; apply Fin.ext; dsimp [shiftReg]; omega
  · simp only [h, ↓reduceDIte]
    have hne : j ≠ shiftReg d k r := by
      intro heq; have := congrArg Fin.val heq; dsimp [shiftReg] at this; omega
    simp [hne]

theorem exec_shiftStmt {d k : Nat} {w : List OutSym} {s : Stmt k}
    {ρ0 ρ1 : Regs k} {p0 p1 c : Nat} {out : List OutSym}
    (he : Exec w s ρ0 p0 ρ1 p1 c out) :
    ∀ (ρ : Regs (d + k)), (∀ i : Fin (k + 1), ρ (shiftReg d k i) = ρ0 i) →
      Exec w (shiftStmt d s) ρ p0 (patchHi d k ρ ρ1) p1 c out := by
  induction he with
  | skip ρ0 p0 =>
    intro ρ hm; rw [patchHi_id ρ ρ0 hm]; exact Exec.skip ρ p0
  | inc r ρ0 p0 =>
    intro ρ hm
    have hsr := setR_shiftReg ρ ρ0 hm r (ρ0 r + 1)
    rw [← hsr, ← hm r]
    exact Exec.inc (shiftReg d k r) ρ p0
  | dec r ρ0 p0 =>
    intro ρ hm
    have hsr := setR_shiftReg ρ ρ0 hm r (ρ0 r - 1)
    rw [← hsr, ← hm r]
    exact Exec.dec (shiftReg d k r) ρ p0
  | emit sym ρ0 p0 =>
    intro ρ hm; rw [patchHi_id ρ ρ0 hm]; exact Exec.emit sym ρ p0
  | seq _ _ ih1 ih2 =>
    intro ρ hm
    have h1 := ih1 ρ hm
    have h2 := ih2 (patchHi d k ρ _) (patchHi_hi ρ _)
    rw [patchHi_patchHi] at h2
    exact Exec.seq h1 h2
  | whileZ hz =>
    intro ρ hm; rw [patchHi_id ρ _ hm]
    exact Exec.whileZ (by rw [hm]; exact hz)
  | whileS hnz _ _ ih1 ih2 =>
    intro ρ hm
    have h1 := ih1 ρ hm
    have h2 := ih2 (patchHi d k ρ _) (patchHi_hi ρ _)
    rw [patchHi_patchHi] at h2
    exact Exec.whileS (by rw [hm]; exact hnz) h1 h2
  | ifZT hz _ ih =>
    intro ρ hm; exact Exec.ifZT (by rw [hm]; exact hz) (ih ρ hm)
  | ifZF hnz _ ih =>
    intro ρ hm; exact Exec.ifZF (by rw [hm]; exact hnz) (ih ρ hm)
  | ifSymT hs _ ih =>
    intro ρ hm; exact Exec.ifSymT hs (ih ρ hm)
  | ifSymF hs _ ih =>
    intro ρ hm; exact Exec.ifSymF hs (ih ρ hm)
  | adv ρ0 p0 =>
    intro ρ hm; rw [patchHi_id ρ ρ0 hm]; exact Exec.adv ρ p0
  | rewind ρ0 p0 =>
    intro ρ hm; rw [patchHi_id ρ ρ0 hm]; exact Exec.rewind ρ p0

theorem runs_shiftStmt {d k : Nat} {w : List OutSym} {s : Stmt k}
    {ρ0 ρ1 : Regs k} {p0 p1 B : Nat} {out : List OutSym}
    (hr : Runs w s ρ0 p0 ρ1 p1 B out) (ρ : Regs (d + k))
    (hm : ∀ i : Fin (k + 1), ρ (shiftReg d k i) = ρ0 i) :
    Runs w (shiftStmt d s) ρ p0 (patchHi d k ρ ρ1) p1 B out := by
  obtain ⟨c, hc, he⟩ := hr
  exact ⟨c, hc, exec_shiftStmt he ρ hm⟩

theorem runs_shiftStmt_self {d k : Nat} {w : List OutSym} {s : Stmt k}
    {ρ0 : Regs k} {p0 B : Nat} {out : List OutSym}
    (hr : Runs w s ρ0 p0 ρ0 p0 B out) (ρ : Regs (d + k))
    (hm : ∀ i : Fin (k + 1), ρ (shiftReg d k i) = ρ0 i) :
    Runs w (shiftStmt d s) ρ p0 ρ p0 B out := by
  have h := runs_shiftStmt hr ρ hm
  rwa [patchHi_id ρ ρ0 hm] at h

/-! ## 5. State-preserving `gcdCleanG` and `(gcdCleanG).reverse` emitters (`Stmt 37`, Tier 0 = `0..11`) -/

private theorem fin38_ne_of_lt {a b : Fin 38} (h : a.val < b.val) : a ≠ b :=
  Fin.ne_of_val_ne (Nat.ne_of_lt h)

private theorem setR38_ne {ρ : Regs 37} {r i : Fin 38} {v : Nat}
    (h : i.val ≠ r.val) : setR ρ r v i = ρ i :=
  setR_other ρ v (Fin.ne_of_val_ne h)

/-- Subtract `euSize (ρ 13)` from register `17` (= `12 + 5`), using `19` (= `12 + 7`),
    `25` (= `12 + 13`), and `26` (= `12 + 14`) as zeroed scratch. -/
private def subEuSizeReg : Stmt 37 :=
  .seq (addCopies 14 19 26 10)
  (.seq (.inc 19)
  (.seq (.inc 19)
  (.seq (addCopies 14 25 26 1)
  (.seq (shiftStmt 12 (addMulLinLoop 2 13 7 18 5))
  (.seq (RMEmitGcdFull.subCopies 19 17 26 1)
        (zeroReg 19))))))

private theorem subEuSizeReg_spec {m : Nat} {w : List OutSym}
    (ρ : Regs 37) (pos : Nat) (hz : ZeroFrom 19 ρ)
    (h14 : ρ 14 = ρ 13 + 1) (h17 : euSize (ρ 13) ≤ ρ 17) (h17m : ρ 17 ≤ m) :
    Runs w subEuSizeReg ρ pos (setR ρ 17 (ρ 17 - euSize (ρ 13))) pos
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
  have hσ4_2 : σ4 2 = ρ 14 := by
    show ρ4 14 = ρ 14; simp [ρ4, ρ3, ρ2, ρ1, setR_other]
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

/-- Forward half of `gcdCleanG`: emits `gcdFwdG Ab Nr w p`, preserving Tier 0 (`0..11`)
    and leaving `13 = w, 14 = w+1, 15 = Nr, 16 = gcdRes w p, 17 = p + gcdSize w, ZeroFrom 19`. -/
private def emitGcdFwdPart (rAb rNr rW rW1 rP : Fin 38) : Stmt 37 :=
  .seq (addCopies rW 13 26 1)
  (.seq (addCopies rW1 14 26 1)
  (.seq (addCopies rNr 15 26 1)
  (.seq (addCopies rP 16 26 1)
  (.seq (addCopies rAb 19 26 1)
  (.seq (shiftStmt 12 (emitInvInitAt 7 3 2 4))
  (.seq (zeroReg 19)
  (.seq (addCopies rW1 12 26 2)
  (.seq (addCopies rP 17 26 1)
  (.seq (addCopies rW1 17 26 4)
  (.seq (.inc 17)
        (shiftStmt 12 emitEuLoopFwd)))))))))))

private theorem emitGcdFwdPart_spec {m : Nat} {w : List OutSym}
    (rAb rNr rW rW1 rP : Fin 38)
    (hAb : rAb.val < 12) (hNr : rNr.val < 12) (hW : rW.val < 12)
    (hW1 : rW1.val < 12) (hP : rP.val < 12)
    (ρ : Regs 37) (pos : Nat) (hz : ZeroFrom 12 ρ)
    (hW1eq : ρ rW1 = ρ rW + 1)
    (hAbm : ρ rAb + (ρ rW + 1) ≤ m) (hNrm : ρ rNr + (ρ rW + 1) ≤ m)
    (hPm : ρ rP + gcdSize (ρ rW) ≤ m)
    (hAbP : Out (ρ rAb) (ρ rW + 1) (ρ rP) (gcdSize (ρ rW)))
    (hNrP : Out (ρ rNr) (ρ rW + 1) (ρ rP) (gcdSize (ρ rW))) :
    ∃ ρ', ZeroFrom 19 ρ' ∧
      (∀ i : Fin 38, i.val < 12 → ρ' i = ρ i) ∧
      ρ' 12 = 0 ∧ ρ' 13 = ρ rW ∧ ρ' 14 = ρ rW + 1 ∧ ρ' 15 = ρ rNr ∧
      ρ' 16 = gcdRes (ρ rW) (ρ rP) ∧ ρ' 17 = ρ rP + gcdSize (ρ rW) ∧ ρ' 18 = 0 ∧
      Runs w (emitGcdFwdPart rAb rNr rW rW1 rP) ρ pos ρ' pos
        (2 * (ρ rW + 1) * ((ρ rW + 1) * ((ρ rW + 1) * (12192 * m + 2076) + 15900 * m + 7950) +
          10200 * m + 6760) + (ρ rW + 1) * (512 * m + 64) + 1400 * m + 800)
        (encodeQuantumGates (compile m (gcdFwdG (ρ rAb) (ρ rNr) (ρ rW) (ρ rP)))) := by
  have hgs : gcdSize (ρ rW) = 4 * (ρ rW + 1) + 1 + 2 * (ρ rW + 1) * euSize (ρ rW) := rfl
  have his : invStateSize (ρ rW) = 4 * (ρ rW + 1) + 1 := rfl
  have hio : invLoopOff (ρ rW) = 4 * (ρ rW + 1) + 1 := rfl
  have hist : invSteps (ρ rW) = 2 * (ρ rW + 1) := rfl
  have heu_ge : 5 * (ρ rW + 1) ≤ euSize (ρ rW) := by rw [euSize_closed]; omega
  have h5w_le : 5 * (ρ rW + 1) ≤ gcdSize (ρ rW) := by
    have h1 : 1 * euSize (ρ rW) ≤ 2 * (ρ rW + 1) * euSize (ρ rW) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have s1 := addCopies_spec (w := w) rW 13 26 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide) 1 ρ pos (hz 26 (by decide))
  set ρ1 := setR ρ 13 (ρ 13 + 1 * ρ rW)
  have h1_lo : ∀ i : Fin 38, i.val < 12 → ρ1 i = ρ i := fun i hi => setR38_ne (by omega)
  have s2 := addCopies_spec (w := w) rW1 14 26 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide) 1 ρ1 pos
    (by simp [ρ1, setR_other, hz 26 (by decide)])
  set ρ2 := setR ρ1 14 (ρ1 14 + 1 * ρ1 rW1)
  have h2_lo : ∀ i : Fin 38, i.val < 12 → ρ2 i = ρ i := fun i hi => (setR38_ne (by omega)).trans (h1_lo i hi)
  have s3 := addCopies_spec (w := w) rNr 15 26 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide) 1 ρ2 pos
    (by simp [ρ2, ρ1, setR_other, hz 26 (by decide)])
  set ρ3 := setR ρ2 15 (ρ2 15 + 1 * ρ2 rNr)
  have h3_lo : ∀ i : Fin 38, i.val < 12 → ρ3 i = ρ i := fun i hi => (setR38_ne (by omega)).trans (h2_lo i hi)
  have s4 := addCopies_spec (w := w) rP 16 26 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide) 1 ρ3 pos
    (by simp [ρ3, ρ2, ρ1, setR_other, hz 26 (by decide)])
  set ρ4 := setR ρ3 16 (ρ3 16 + 1 * ρ3 rP)
  have h4_lo : ∀ i : Fin 38, i.val < 12 → ρ4 i = ρ i := fun i hi => (setR38_ne (by omega)).trans (h3_lo i hi)
  have s5 := addCopies_spec (w := w) rAb 19 26 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide) 1 ρ4 pos
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 26 (by decide)])
  set ρ5 := setR ρ4 19 (ρ4 19 + 1 * ρ4 rAb)
  have h5_lo : ∀ i : Fin 38, i.val < 12 → ρ5 i = ρ i := fun i hi => (setR38_ne (by omega)).trans (h4_lo i hi)
  have h5_13 : ρ5 13 = ρ rW := by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_same, setR_other, hz 13 (by decide)]
  have h5_14 : ρ5 14 = ρ rW + 1 := by
    have hr := h1_lo rW1 hW1
    simp only [ρ5, ρ4, ρ3, ρ2, setR_other _ _ (by decide : (14 : Fin 38) ≠ 19),
      setR_other _ _ (by decide : (14 : Fin 38) ≠ 16), setR_other _ _ (by decide : (14 : Fin 38) ≠ 15),
      setR_same, hr, hW1eq]
    simp [ρ1, setR_other, hz 14 (by decide)]
  have h5_15 : ρ5 15 = ρ rNr := by
    have hr := h2_lo rNr hNr
    simp only [ρ5, ρ4, ρ3, setR_other _ _ (by decide : (15 : Fin 38) ≠ 19),
      setR_other _ _ (by decide : (15 : Fin 38) ≠ 16), setR_same, hr]
    simp [ρ2, ρ1, setR_other, hz 15 (by decide)]
  have h5_16 : ρ5 16 = ρ rP := by
    have hr := h3_lo rP hP
    simp only [ρ5, ρ4, setR_other _ _ (by decide : (16 : Fin 38) ≠ 19), setR_same, hr]
    simp [ρ3, ρ2, ρ1, setR_other, hz 16 (by decide)]
  have h5_19 : ρ5 19 = ρ rAb := by
    have hr := h4_lo rAb hAb
    simp only [ρ5, setR_same, hr]
    simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 19 (by decide)]
  let σ5 : Regs 25 := fun i => ρ5 (shiftReg 12 25 i)
  have hσ5_z : ZeroFrom 14 σ5 := fun i hi => by
    simp only [σ5, ρ5, ρ4, ρ3, ρ2, ρ1, shiftReg]
    rw [setR38_ne (by dsimp; omega), setR38_ne (by dsimp; omega), setR38_ne (by dsimp; omega),
        setR38_ne (by dsimp; omega), setR38_ne (by dsimp; omega)]
    exact hz ⟨12 + i.val, by omega⟩ (by dsimp; omega)
  have hσ5_eq : σ5 7 = ρ rAb ∧ σ5 3 = ρ rNr ∧ σ5 2 = ρ rW + 1 ∧ σ5 4 = ρ rP :=
    ⟨h5_19, h5_15, h5_14, h5_16⟩
  have s6' := emitInvInitAt_spec (m := m) (w := w) 7 3 2 4 (by decide) (by decide) (by decide) (by decide)
    σ5 pos hσ5_z
    (by rw [hσ5_eq.1, hσ5_eq.2.2.1]; exact hAbm)
    (by rw [hσ5_eq.2.1, hσ5_eq.2.2.1]; exact hNrm)
    (by rw [hσ5_eq.2.2.2, hσ5_eq.2.2.1, Nat.add_sub_cancel]; omega)
    (by rw [hσ5_eq.2.2.1]; omega)
    (by rw [hσ5_eq.1, hσ5_eq.2.2.1, hσ5_eq.2.2.2, Nat.add_sub_cancel]; unfold Out at hAbP ⊢; omega)
    (by rw [hσ5_eq.2.1, hσ5_eq.2.2.1, hσ5_eq.2.2.2, Nat.add_sub_cancel]; unfold Out at hNrP ⊢; omega)
  rw [hσ5_eq.1, hσ5_eq.2.1, hσ5_eq.2.2.1, hσ5_eq.2.2.2, Nat.add_sub_cancel] at s6'
  have s6 := runs_shiftStmt_self (d := 12) s6' ρ5 (fun _ => rfl)
  have s7 := zeroReg_spec (w := w) (19 : Fin 38) (ρ rAb) ρ5 pos h5_19
  set ρ7 := setR ρ5 19 0
  have h7_lo : ∀ i : Fin 38, i.val < 12 → ρ7 i = ρ i := fun i hi => (setR38_ne (by omega)).trans (h5_lo i hi)
  have s8 := addCopies_spec (w := w) rW1 12 26 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide) 2 ρ7 pos
    (by simp [ρ7, setR_other, ρ5, ρ4, ρ3, ρ2, ρ1, hz 26 (by decide)])
  set ρ8 := setR ρ7 12 (ρ7 12 + 2 * ρ7 rW1)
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
    rw [setR38_ne (by dsimp; omega), setR38_ne (by dsimp; omega), setR38_ne (by dsimp; omega),
        setR38_ne (by dsimp; omega)]
    by_cases hi7 : i.val = 7
    · have : (⟨12 + i.val, by omega⟩ : Fin 38) = 19 := by apply Fin.ext; dsimp; omega
      rw [this, setR_same]
    · rw [setR38_ne (by dsimp; omega)]
      simp only [ρ5, ρ4, ρ3, ρ2, ρ1]
      rw [setR38_ne (by dsimp; omega), setR38_ne (by dsimp; omega), setR38_ne (by dsimp; omega),
          setR38_ne (by dsimp; omega), setR38_ne (by dsimp; omega)]
      exact hz ⟨12 + i.val, by omega⟩ (by dsimp; omega)
  have hσ11_0 : σ11 0 = 2 * (ρ rW + 1) := by
    show ρ11 12 = 2 * (ρ rW + 1)
    have hr := h7_lo rW1 hW1
    simp only [ρ11, ρ10, ρ9, ρ8, setR_other _ _ (by decide : (12 : Fin 38) ≠ 17), setR_same, hr, hW1eq]
    simp [ρ7, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 12 (by decide)]
  have hσ11_1 : σ11 1 = ρ rW := by
    show ρ11 13 = ρ rW; simp [ρ11, ρ10, ρ9, ρ8, ρ7, setR_other, h5_13]
  have hσ11_2 : σ11 2 = ρ rW + 1 := by
    show ρ11 14 = ρ rW + 1; simp [ρ11, ρ10, ρ9, ρ8, ρ7, setR_other, h5_14]
  have hσ11_3 : σ11 3 = ρ rNr := by
    show ρ11 15 = ρ rNr; simp [ρ11, ρ10, ρ9, ρ8, ρ7, setR_other, h5_15]
  have hσ11_4 : σ11 4 = ρ rP := by
    show ρ11 16 = ρ rP; simp [ρ11, ρ10, ρ9, ρ8, ρ7, setR_other, h5_16]
  have hσ11_5 : σ11 5 = ρ rP + invLoopOff (ρ rW) := by
    show ρ11 17 = ρ rP + invLoopOff (ρ rW)
    have h8_17 : ρ8 17 = 0 := by simp [ρ8, ρ7, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 17 (by decide)]
    have hrP := h8_lo rP hP
    have hrW1 := h9_lo rW1 hW1
    have h9_17 : ρ9 17 = ρ rP := by simp [ρ9, setR_same, h8_17, hrP]
    have h10_17 : ρ10 17 = ρ rP + 4 * (ρ rW + 1) := by simp [ρ10, setR_same, h9_17, hrW1, hW1eq]
    simp only [ρ11, setR_same, h10_17]; omega
  have hσ11_6 : σ11 6 = 0 := by
    show ρ11 18 = 0; simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 18 (by decide)]
  have s12' := emitEuLoopFwd_spec (m := m) (w := w) (invSteps (ρ rW)) (ρ rP) (ρ rP + invLoopOff (ρ rW))
    σ11 pos hσ11_z hσ11_0 (by rw [hσ11_1, hσ11_2]) hσ11_4 hσ11_5 hσ11_6
    (by omega) (fun _ => by rw [hσ11_1]; omega) (by rw [hσ11_3, hσ11_1]; exact hNrm)
    (by rw [hσ11_1, hist, hio]; omega)
    (by rw [hσ11_1, hio]; unfold Out; left; omega)
    (by rw [hσ11_3, hσ11_1, hist, hio]; unfold Out at hNrP ⊢; omega)
  obtain ⟨σ12, hσ12_z, h12_0, h12_1, h12_2, h12_3, h12_4, h12_5, h12_6, hrun12'⟩ := s12'
  rw [hσ11_1] at h12_1 h12_4 h12_5 hrun12'
  rw [hσ11_3] at h12_3 hrun12'
  rw [hσ11_2] at h12_2
  have s12 := runs_shiftStmt (d := 12) hrun12' ρ11 (fun _ => rfl)
  set ρ12 := patchHi 12 25 ρ11 σ12
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6
    (runs_seq s7 (runs_seq s8 (runs_seq s9 (runs_seq s10 (runs_seq s11 s12))))))))))
  simp only [List.nil_append] at hseq
  have hout :
      encodeQuantumGates (compile m (invInitG (ρ rAb) (ρ rNr) (ρ rW) (ρ rP))) ++
      encodeQuantumGates (compile m (euLoopG (ρ rNr) (ρ rW) (ρ rP) (invSteps (ρ rW)) (ρ rP + invLoopOff (ρ rW)))) =
      encodeQuantumGates (compile m (gcdFwdG (ρ rAb) (ρ rNr) (ρ rW) (ρ rP))) := by
    unfold gcdFwdG; rw [encodeQuantumGates_compile_append]
  rw [hout] at hseq
  refine ⟨ρ12, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, runs_mono ?_ hseq⟩
  · intro i hi
    have h12 : 12 ≤ i.val := by omega
    simp only [ρ12, patchHi, h12, ↓reduceDIte]
    exact hσ12_z ⟨i.val - 12, by omega⟩ (by dsimp; omega)
  · intro i hi; dsimp only [ρ12]; rw [patchHi_lo _ _ _ hi]; exact h11_lo i hi
  · exact (patchHi_hi ρ11 σ12 0).trans h12_0
  · exact (patchHi_hi ρ11 σ12 1).trans h12_1
  · exact (patchHi_hi ρ11 σ12 2).trans h12_2
  · exact (patchHi_hi ρ11 σ12 3).trans h12_3
  · exact (patchHi_hi ρ11 σ12 4).trans h12_4
  · show patchHi 12 25 ρ11 σ12 (shiftReg 12 25 5) = ρ rP + gcdSize (ρ rW)
    rw [patchHi_hi, h12_5, hist, hio, hgs, Nat.add_assoc]
  · exact (patchHi_hi ρ11 σ12 6).trans h12_6
  · rw [h1_lo rW1 hW1, h2_lo rNr hNr, h3_lo rP hP, h4_lo rAb hAb, h7_lo rW1 hW1, h8_lo rP hP, h9_lo rW1 hW1]
    rw [hist]; omega

/-- Reverse Euclid loop part (steps 1–7): emits `(euLoopG ...).reverse`, leaving
    `12 = 0, 13 = w, 14 = w+1, 15 = Nr, 16 = p, 17 = p + invLoopOff w, 18 = 0, ZeroFrom 19`. -/
private def emitGcdRevLoopPart (rW rP : Fin 38) : Stmt 37 :=
  .seq (zeroReg 16)
  (.seq subEuSizeReg
  (.seq (addCopies rW 12 26 2)
  (.seq (.inc 12)
  (.seq (shiftStmt 12 emitEuLoopRevTail)
  (.seq (addCopies rP 16 26 1)
        (shiftStmt 12 (emitEuStepRevAt 1 2 3 4 5 6)))))))

private theorem gcdRevPart_loop_comb (W m : Nat) :
    (2 * W + 1) * ((W + 1) * ((W + 1) * (12192 * m + 2130) + 16300 * m + 8350) + 17800 * m + 11400) +
    ((W + 1) * ((W + 1) * (12192 * m + 2130) + 16000 * m + 8150) + 17400 * m + 11100) ≤
    2 * (W + 1) * ((W + 1) * ((W + 1) * (12192 * m + 2130) + 16300 * m + 8350) + 17800 * m + 11400) := by
  set B := (W + 1) * ((W + 1) * (12192 * m + 2130) + 16300 * m + 8350) + 17800 * m + 11400
  have hstep : (W + 1) * ((W + 1) * (12192 * m + 2130) + 16000 * m + 8150) + 17400 * m + 11100 ≤ B := by
    have h1 : (W + 1) * ((W + 1) * (12192 * m + 2130) + 16000 * m + 8150) ≤
        (W + 1) * ((W + 1) * (12192 * m + 2130) + 16300 * m + 8350) :=
      Nat.mul_le_mul_left _ (by omega)
    dsimp only [B]; omega
  calc (2 * W + 1) * B + ((W + 1) * ((W + 1) * (12192 * m + 2130) + 16000 * m + 8150) + 17400 * m + 11100)
      ≤ (2 * W + 1) * B + B := Nat.add_le_add_left hstep _
    _ = ((2 * W + 1) + 1) * B := by rw [Nat.add_mul (2 * W + 1) 1 B, Nat.one_mul]
    _ = 2 * (W + 1) * B := by rw [show (2 * W + 1) + 1 = 2 * (W + 1) by omega]

private theorem gcdRevLoop_wrap_le (m A B C D E F G : Nat)
    (h1 : A + B ≤ C) (hE : E ≤ m) (hF : F ≤ m) (hG : G ≤ m) :
    6 * E + 2 + (D + 220 * m + 200 + (2 * (16 * F + 10) + 1 + (1 + (A + 2 + (1 * (16 * G + 10) + 1 + B))))) ≤
    C + D + 320 * m + 300 := by
  omega

private theorem emitGcdRevLoopPart_spec {m : Nat} {w : List OutSym}
    (rNr rW rP : Fin 38) (hW : rW.val < 12) (hP : rP.val < 12)
    (ρ ρ' : Regs 37) (pos : Nat) (hz' : ZeroFrom 19 ρ')
    (hlo : ∀ i : Fin 38, i.val < 12 → ρ' i = ρ i)
    (h12 : ρ' 12 = 0) (h13 : ρ' 13 = ρ rW) (h14 : ρ' 14 = ρ rW + 1)
    (h15 : ρ' 15 = ρ rNr) (h16 : ρ' 16 = gcdRes (ρ rW) (ρ rP))
    (h17 : ρ' 17 = ρ rP + gcdSize (ρ rW)) (h18 : ρ' 18 = 0)
    (hNrm : ρ rNr + (ρ rW + 1) ≤ m) (hPm : ρ rP + gcdSize (ρ rW) ≤ m)
    (hNrP : Out (ρ rNr) (ρ rW + 1) (ρ rP) (gcdSize (ρ rW))) :
    ∃ ρ6, ZeroFrom 19 ρ6 ∧
      (∀ i : Fin 38, i.val < 12 → ρ6 i = ρ i) ∧
      ρ6 12 = 0 ∧ ρ6 13 = ρ rW ∧ ρ6 14 = ρ rW + 1 ∧ ρ6 15 = ρ rNr ∧
      ρ6 16 = ρ rP ∧ ρ6 17 = ρ rP + invLoopOff (ρ rW) ∧ ρ6 18 = 0 ∧
      Runs w (emitGcdRevLoopPart rW rP) ρ' pos ρ6 pos
        (2 * (ρ rW + 1) * ((ρ rW + 1) * ((ρ rW + 1) * (12192 * m + 2130) + 16300 * m + 8350) +
          17800 * m + 11400) + (ρ rW + 1) * (350 * m + 250) + 320 * m + 300)
        (encodeQuantumGates (compile m
          (euLoopG (ρ rNr) (ρ rW) (ρ rP) (invSteps (ρ rW)) (ρ rP + invLoopOff (ρ rW))).reverse)) := by
  have hgs : gcdSize (ρ rW) = invLoopOff (ρ rW) + (2 * (ρ rW + 1)) * euSize (ρ rW) := rfl
  have hio : invLoopOff (ρ rW) = 4 * (ρ rW + 1) + 1 := rfl
  have hk_eq : 2 * (ρ rW + 1) = (2 * ρ rW + 1) + 1 := by omega
  have hkmul : 2 * (ρ rW + 1) * euSize (ρ rW) = (2 * ρ rW + 1) * euSize (ρ rW) + euSize (ρ rW) := by
    rw [hk_eq, Nat.add_mul, Nat.one_mul]
  have heu_ge : 5 * (ρ rW + 1) ≤ euSize (ρ rW) := by rw [euSize_closed]; omega
  have h5w_le : 5 * (ρ rW + 1) ≤ gcdSize (ρ rW) := by
    have h1 : 1 * euSize (ρ rW) ≤ 2 * (ρ rW + 1) * euSize (ρ rW) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hres_le : gcdRes (ρ rW) (ρ rP) ≤ m := by have := gcdRes_loc (ρ rW) (ρ rP); omega
  have s1 := zeroReg_spec (w := w) (16 : Fin 38) (gcdRes (ρ rW) (ρ rP)) ρ' pos h16
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ' 16 0 := ⟨_, rfl⟩
  rw [← hρ1] at s1
  have hz1 : ZeroFrom 19 ρ1 := fun i hi => by rw [hρ1, setR38_ne (by omega)]; exact hz' i hi
  have s2 := subEuSizeReg_spec (m := m) (w := w) ρ1 pos hz1
    (by simp [hρ1, setR_other, h13, h14])
    (by simp [hρ1, setR_other, h13, h17, hgs, hkmul]; omega)
    (by simp [hρ1, setR_other, h17]; exact hPm)
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 17 (ρ1 17 - euSize (ρ1 13)) := ⟨_, rfl⟩
  rw [← hρ2] at s2
  have h2_lo : ∀ i : Fin 38, i.val < 12 → ρ2 i = ρ i := fun i hi => by
    rw [hρ2, setR38_ne (by omega), hρ1, setR38_ne (by omega)]; exact hlo i hi
  have h1_13 : ρ1 13 = ρ rW := by rw [hρ1, setR38_ne (by decide)]; exact h13
  have h2_17 : ρ2 17 = (ρ rP + invLoopOff (ρ rW)) + (2 * ρ rW + 1) * euSize (ρ rW) := by
    have h1_17 : ρ1 17 = ρ rP + gcdSize (ρ rW) := by rw [hρ1, setR38_ne (by decide)]; exact h17
    rw [hρ2, setR_same, h1_17, h1_13, hgs, hkmul]; omega
  have s3 := addCopies_spec (w := w) rW 12 26 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide) 2 ρ2 pos
    (by rw [hρ2, setR38_ne (by decide)]; exact hz1 26 (by decide))
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 12 (ρ2 12 + 2 * ρ2 rW) := ⟨_, rfl⟩
  rw [← hρ3] at s3
  have s4 : Runs w (.inc (12 : Fin 38)) ρ3 pos (setR ρ3 12 (ρ3 12 + 1)) pos 1 [] :=
    ⟨1, Nat.le_refl _, Exec.inc 12 ρ3 pos⟩
  obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 12 (ρ3 12 + 1) := ⟨_, rfl⟩
  rw [← hρ4] at s4
  let σ4 : Regs 25 := fun i => ρ4 (shiftReg 12 25 i)
  have hσ4_z : ZeroFrom 7 σ4 := fun i hi => by
    simp only [σ4, shiftReg]
    rw [hρ4, setR38_ne (by dsimp; omega), hρ3, setR38_ne (by dsimp; omega),
        hρ2, setR38_ne (by dsimp; omega)]
    exact hz1 ⟨12 + i.val, by omega⟩ (by dsimp; omega)
  have hσ4_0 : σ4 0 = 2 * ρ rW + 1 := by
    show ρ4 12 = _; rw [hρ4, setR_same, hρ3, setR_same, h2_lo rW hW, hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide), h12]; omega
  have hσ4_1 : σ4 1 = ρ rW := by
    show ρ4 13 = _; rw [hρ4, setR38_ne (by decide), hρ3, setR38_ne (by decide), hρ2, setR38_ne (by decide)]; exact h1_13
  have hσ4_2 : σ4 2 = ρ rW + 1 := by
    show ρ4 14 = _; rw [hρ4, setR38_ne (by decide), hρ3, setR38_ne (by decide), hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide)]; exact h14
  have hσ4_3 : σ4 3 = ρ rNr := by
    show ρ4 15 = _; rw [hρ4, setR38_ne (by decide), hρ3, setR38_ne (by decide), hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide)]; exact h15
  have hσ4_4 : σ4 4 = 0 := by
    show ρ4 16 = _; rw [hρ4, setR38_ne (by decide), hρ3, setR38_ne (by decide), hρ2, setR38_ne (by decide), hρ1, setR_same]
  have hσ4_5 : σ4 5 = (ρ rP + invLoopOff (ρ rW)) + (2 * ρ rW + 1) * euSize (ρ rW) := by
    show ρ4 17 = _; rw [hρ4, setR38_ne (by decide), hρ3, setR38_ne (by decide)]; exact h2_17
  have hσ4_6 : σ4 6 = 0 := by
    show ρ4 18 = _; rw [hρ4, setR38_ne (by decide), hρ3, setR38_ne (by decide), hρ2, setR38_ne (by decide), hρ1, setR38_ne (by decide)]; exact h18
  have s5' := emitEuLoopRevTail_spec (m := m) (w := w) (2 * ρ rW + 1) (ρ rP + invLoopOff (ρ rW))
    σ4 pos hσ4_z hσ4_0 (by rw [hσ4_1, hσ4_2]) hσ4_4 (by rw [hσ4_1]; exact hσ4_5) hσ4_6
    (by rw [hσ4_3, hσ4_1]; exact hNrm)
    (by rw [hσ4_1, ← hk_eq]; omega)
    (by rw [hσ4_3, hσ4_1]; unfold Out at hNrP ⊢; omega)
  obtain ⟨σ5, hσ5_z, h5_0, h5_1, h5_2, h5_3, h5_4, h5_5, h5_6, hrun5'⟩ := s5'
  rw [hσ4_1] at h5_1 hrun5'; rw [hσ4_3] at h5_3 hrun5'; rw [hσ4_2] at h5_2
  have s5 := runs_shiftStmt (d := 12) hrun5' ρ4 (fun _ => rfl)
  obtain ⟨ρ5, hρ5⟩ : ∃ x, x = patchHi 12 25 ρ4 σ5 := ⟨_, rfl⟩
  rw [← hρ5] at s5
  have h5_lo : ∀ i : Fin 38, i.val < 12 → ρ5 i = ρ i := fun i hi => by
    rw [hρ5, patchHi_lo _ _ _ hi, hρ4, setR38_ne (by omega), hρ3, setR38_ne (by omega)]; exact h2_lo i hi
  have s6 := addCopies_spec (w := w) rP 16 26 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide) 1 ρ5 pos
    (by have h26 : (26 : Fin 38) = shiftReg 12 25 14 := rfl; rw [hρ5, h26, patchHi_hi]; exact hσ5_z 14 (by decide))
  obtain ⟨ρ6, hρ6⟩ : ∃ x, x = setR ρ5 16 (ρ5 16 + 1 * ρ5 rP) := ⟨_, rfl⟩
  rw [← hρ6] at s6
  let σ6 : Regs 25 := fun i => ρ6 (shiftReg 12 25 i)
  have hσ6_z : ZeroFrom 7 σ6 := fun i hi => by
    dsimp only [σ6]; rw [hρ6, setR38_ne (by dsimp [shiftReg]; omega), hρ5, patchHi_hi]; exact hσ5_z i hi
  have h6_12 : ρ6 12 = 0 := by rw [hρ6, setR38_ne (by decide), hρ5]; exact (patchHi_hi ρ4 σ5 0).trans h5_0
  have h6_13 : ρ6 13 = ρ rW := by rw [hρ6, setR38_ne (by decide), hρ5]; exact (patchHi_hi ρ4 σ5 1).trans h5_1
  have h6_14 : ρ6 14 = ρ rW + 1 := by rw [hρ6, setR38_ne (by decide), hρ5]; exact (patchHi_hi ρ4 σ5 2).trans h5_2
  have h6_15 : ρ6 15 = ρ rNr := by rw [hρ6, setR38_ne (by decide), hρ5]; exact (patchHi_hi ρ4 σ5 3).trans h5_3
  have h6_16 : ρ6 16 = ρ rP := by
    have h5_16 : ρ5 16 = 0 := by rw [hρ5]; exact (patchHi_hi ρ4 σ5 4).trans h5_4
    rw [hρ6, setR_same, h5_16, h5_lo rP hP]; omega
  have h6_17 : ρ6 17 = ρ rP + invLoopOff (ρ rW) := by rw [hρ6, setR38_ne (by decide), hρ5]; exact (patchHi_hi ρ4 σ5 5).trans h5_5
  have h6_18 : ρ6 18 = 0 := by rw [hρ6, setR38_ne (by decide), hρ5]; exact (patchHi_hi ρ4 σ5 6).trans h5_6
  have s7' := emitEuStepRevAt_spec (m := m) (w := w) 1 2 3 4 5 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    σ6 pos hσ6_z h6_18 (by show ρ6 14 = ρ6 13 + 1; rw [h6_13, h6_14])
    (by show ρ6 16 + 5 * (ρ6 13 + 1) ≤ m; rw [h6_16, h6_13]; omega)
    (by show ρ6 15 + (ρ6 13 + 1) ≤ m; rw [h6_15, h6_13]; exact hNrm)
    (by show ρ6 17 + euSize (ρ6 13) ≤ m; rw [h6_17, h6_13]; omega)
    (by show Out (ρ6 16) (4 * (ρ6 13 + 1) + 1) (ρ6 17) (euSize (ρ6 13)); rw [h6_16, h6_13, h6_17]; unfold Out; left; omega)
    (by show Out (ρ6 15) (ρ6 13 + 1) (ρ6 17) (euSize (ρ6 13)); rw [h6_15, h6_13, h6_17]; unfold Out at hNrP ⊢; omega)
  have hσ6_eq : σ6 1 = ρ rW ∧ σ6 3 = ρ rNr ∧ σ6 4 = ρ rP ∧ σ6 5 = ρ rP + invLoopOff (ρ rW) :=
    ⟨h6_13, h6_15, h6_16, h6_17⟩
  rw [hσ6_eq.1, hσ6_eq.2.1, hσ6_eq.2.2.1, hσ6_eq.2.2.2] at s7'
  have s7 := runs_shiftStmt_self (d := 12) s7' ρ6 (fun _ => rfl)
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6 s7)))))
  simp only [List.nil_append] at hseq
  have hout :
      encodeQuantumGates (compile m
        (euLoopG (ρ rNr) (ρ rW) (eS (ρ rW) (ρ rP + invLoopOff (ρ rW))) (2 * ρ rW + 1)
          (ρ rP + invLoopOff (ρ rW) + euSize (ρ rW))).reverse) ++
      encodeQuantumGates (compile m
        (euStepG (ρ rP) (ρ rP + (ρ rW + 1)) (ρ rP + 2 * (ρ rW + 1))
          (ρ rP + 3 * (ρ rW + 1)) (ρ rP + 4 * (ρ rW + 1)) (ρ rNr) (ρ rW) (ρ rP + invLoopOff (ρ rW))).reverse) =
      encodeQuantumGates (compile m
        (euLoopG (ρ rNr) (ρ rW) (ρ rP) (invSteps (ρ rW)) (ρ rP + invLoopOff (ρ rW))).reverse) := by
    unfold invSteps; rw [hk_eq]
    change _ = encodeQuantumGates (compile m
      (euStepG (ρ rP) (ρ rP + (ρ rW + 1)) (ρ rP + 2 * (ρ rW + 1))
        (ρ rP + 3 * (ρ rW + 1)) (ρ rP + 4 * (ρ rW + 1)) (ρ rNr) (ρ rW) (ρ rP + invLoopOff (ρ rW)) ++
       euLoopG (ρ rNr) (ρ rW) (eS (ρ rW) (ρ rP + invLoopOff (ρ rW))) (2 * ρ rW + 1)
         (ρ rP + invLoopOff (ρ rW) + euSize (ρ rW))).reverse)
    rw [List.reverse_append, encodeQuantumGates_compile_append]; rfl
  rw [hout] at hseq
  refine ⟨ρ6, fun i hi => by
      have : i = shiftReg 12 25 ⟨i.val - 12, by omega⟩ := by apply Fin.ext; dsimp [shiftReg]; omega
      rw [this]; exact hσ6_z ⟨i.val - 12, by omega⟩ (by dsimp; omega),
    fun i hi => by rw [hρ6, setR38_ne (by omega)]; exact h5_lo i hi,
    h6_12, h6_13, h6_14, h6_15, h6_16, h6_17, h6_18, runs_mono ?_ hseq⟩
  rw [h1_13, h2_lo rW hW, h5_lo rP hP]
  have hloop_comb := gcdRevPart_loop_comb (ρ rW) m
  have hW_le : ρ rW ≤ m := by omega
  have hP_le : ρ rP ≤ m := by omega
  exact gcdRevLoop_wrap_le m _ _ _ _ _ _ _ hloop_comb hres_le hW_le hP_le

/-- Reverse `invInitG` cleanup part (steps 8–15): emits `(invInitG Ab Nr w p).reverse` and
    restores `ZeroFrom 12` and exact original Tier-0 state `ρ`. -/
private def emitGcdRevInitPart (rAb : Fin 38) : Stmt 37 :=
  .seq (zeroReg 17)
  (.seq (addCopies rAb 19 26 1)
  (.seq (shiftStmt 12 (emitInvInitRevAt 7 3 2 4))
  (.seq (zeroReg 19)
  (.seq (zeroReg 16)
  (.seq (zeroReg 15)
  (.seq (zeroReg 14)
        (zeroReg 13)))))))

private theorem emitGcdRevInitPart_spec {m : Nat} {w : List OutSym}
    (rAb rNr rW rP : Fin 38) (hAb : rAb.val < 12)
    (ρ ρ6 : Regs 37) (pos : Nat) (hz0 : ZeroFrom 12 ρ) (hz6 : ZeroFrom 19 ρ6)
    (hlo6 : ∀ i : Fin 38, i.val < 12 → ρ6 i = ρ i)
    (h6_12 : ρ6 12 = 0) (h6_13 : ρ6 13 = ρ rW) (h6_14 : ρ6 14 = ρ rW + 1)
    (h6_15 : ρ6 15 = ρ rNr) (h6_16 : ρ6 16 = ρ rP)
    (h6_17 : ρ6 17 = ρ rP + invLoopOff (ρ rW)) (h6_18 : ρ6 18 = 0)
    (hAbm : ρ rAb + (ρ rW + 1) ≤ m) (hNrm : ρ rNr + (ρ rW + 1) ≤ m)
    (hPm : ρ rP + gcdSize (ρ rW) ≤ m)
    (hAbP : Out (ρ rAb) (ρ rW + 1) (ρ rP) (gcdSize (ρ rW)))
    (hNrP : Out (ρ rNr) (ρ rW + 1) (ρ rP) (gcdSize (ρ rW))) :
    Runs w (emitGcdRevInitPart rAb) ρ6 pos ρ pos
      ((ρ rW + 1) * (512 * m + 100) + 1300 * m + 700)
      (encodeQuantumGates (compile m (invInitG (ρ rAb) (ρ rNr) (ρ rW) (ρ rP)).reverse)) := by
  have hgs : gcdSize (ρ rW) = invStateSize (ρ rW) + 2 * (ρ rW + 1) * euSize (ρ rW) := rfl
  have hio : invLoopOff (ρ rW) = invStateSize (ρ rW) := rfl
  have s8 := zeroReg_spec (w := w) (17 : Fin 38) (ρ rP + invLoopOff (ρ rW)) ρ6 pos h6_17
  obtain ⟨ρ8, hρ8⟩ : ∃ x, x = setR ρ6 17 0 := ⟨_, rfl⟩
  rw [← hρ8] at s8
  have s9 := addCopies_spec (w := w) rAb 19 26 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide) 1 ρ8 pos
    (by rw [hρ8, setR38_ne (by decide)]; exact hz6 26 (by decide))
  obtain ⟨ρ9, hρ9⟩ : ∃ x, x = setR ρ8 19 (ρ8 19 + 1 * ρ8 rAb) := ⟨_, rfl⟩
  rw [← hρ9] at s9
  let σ9 : Regs 25 := fun i => ρ9 (shiftReg 12 25 i)
  have hσ9_z : ZeroFrom 14 σ9 := fun i hi => by
    simp only [σ9, shiftReg]
    rw [hρ9, setR38_ne (by dsimp; omega), hρ8, setR38_ne (by dsimp; omega)]
    exact hz6 ⟨12 + i.val, by omega⟩ (by dsimp; omega)
  have h9_19 : ρ9 19 = ρ rAb := by
    have h8_19 : ρ8 19 = 0 := by rw [hρ8, setR38_ne (by decide)]; exact hz6 19 (by decide)
    have h8_Ab : ρ8 rAb = ρ rAb := by rw [hρ8, setR38_ne (by omega)]; exact hlo6 rAb hAb
    rw [hρ9, setR_same, h8_19, h8_Ab]; omega
  have h9_15 : ρ9 15 = ρ rNr := by rw [hρ9, setR38_ne (by decide), hρ8, setR38_ne (by decide)]; exact h6_15
  have h9_14 : ρ9 14 = ρ rW + 1 := by rw [hρ9, setR38_ne (by decide), hρ8, setR38_ne (by decide)]; exact h6_14
  have h9_16 : ρ9 16 = ρ rP := by rw [hρ9, setR38_ne (by decide), hρ8, setR38_ne (by decide)]; exact h6_16
  have h9_13 : ρ9 13 = ρ rW := by rw [hρ9, setR38_ne (by decide), hρ8, setR38_ne (by decide)]; exact h6_13
  have s10' := emitInvInitRevAt_spec (m := m) (w := w) 7 3 2 4 (by decide) (by decide) (by decide) (by decide)
    σ9 pos hσ9_z
    (by show ρ9 19 + ρ9 14 ≤ m; rw [h9_19, h9_14]; exact hAbm)
    (by show ρ9 15 + ρ9 14 ≤ m; rw [h9_15, h9_14]; exact hNrm)
    (by show ρ9 16 + invStateSize (ρ9 14 - 1) ≤ m; rw [h9_16, h9_14, Nat.add_sub_cancel]; omega)
    (by show 1 ≤ ρ9 14; rw [h9_14]; omega)
    (by show Out (ρ9 19) (ρ9 14) (ρ9 16) (invStateSize (ρ9 14 - 1))
        rw [h9_19, h9_14, h9_16, Nat.add_sub_cancel]; unfold Out at hAbP ⊢; omega)
    (by show Out (ρ9 15) (ρ9 14) (ρ9 16) (invStateSize (ρ9 14 - 1))
        rw [h9_15, h9_14, h9_16, Nat.add_sub_cancel]; unfold Out at hNrP ⊢; omega)
  have hσ9_eq : σ9 7 = ρ rAb ∧ σ9 3 = ρ rNr ∧ σ9 2 = ρ rW + 1 ∧ σ9 4 = ρ rP := ⟨h9_19, h9_15, h9_14, h9_16⟩
  rw [hσ9_eq.1, hσ9_eq.2.1, hσ9_eq.2.2.1, hσ9_eq.2.2.2, Nat.add_sub_cancel] at s10'
  have s10 := runs_shiftStmt_self (d := 12) s10' ρ9 (fun _ => rfl)
  have s11 := zeroReg_spec (w := w) (19 : Fin 38) (ρ rAb) ρ9 pos h9_19
  obtain ⟨ρ11, hρ11⟩ : ∃ x, x = setR ρ9 19 0 := ⟨_, rfl⟩
  rw [← hρ11] at s11
  have s12 := zeroReg_spec (w := w) (16 : Fin 38) (ρ rP) ρ11 pos (by rw [hρ11, setR38_ne (by decide)]; exact h9_16)
  obtain ⟨ρ12, hρ12⟩ : ∃ x, x = setR ρ11 16 0 := ⟨_, rfl⟩
  rw [← hρ12] at s12
  have s13 := zeroReg_spec (w := w) (15 : Fin 38) (ρ rNr) ρ12 pos
    (by rw [hρ12, setR38_ne (by decide), hρ11, setR38_ne (by decide)]; exact h9_15)
  obtain ⟨ρ13, hρ13⟩ : ∃ x, x = setR ρ12 15 0 := ⟨_, rfl⟩
  rw [← hρ13] at s13
  have s14 := zeroReg_spec (w := w) (14 : Fin 38) (ρ rW + 1) ρ13 pos
    (by rw [hρ13, setR38_ne (by decide), hρ12, setR38_ne (by decide), hρ11, setR38_ne (by decide)]; exact h9_14)
  obtain ⟨ρ14, hρ14⟩ : ∃ x, x = setR ρ13 14 0 := ⟨_, rfl⟩
  rw [← hρ14] at s14
  have s15 := zeroReg_spec (w := w) (13 : Fin 38) (ρ rW) ρ14 pos
    (by rw [hρ14, setR38_ne (by decide), hρ13, setR38_ne (by decide), hρ12, setR38_ne (by decide), hρ11, setR38_ne (by decide)]; exact h9_13)
  have hfin : setR ρ14 13 0 = ρ := by
    funext j
    by_cases hj : j.val < 12
    · rw [setR38_ne (by omega), hρ14, setR38_ne (by omega), hρ13, setR38_ne (by omega),
          hρ12, setR38_ne (by omega), hρ11, setR38_ne (by omega), hρ9, setR38_ne (by omega),
          hρ8, setR38_ne (by omega)]
      exact hlo6 j hj
    · rw [hz0 j (by omega)]
      by_cases h13j : j = 13
      · subst h13j; simp [setR_same]
      · rw [setR_other _ _ h13j, hρ14]
        by_cases h14j : j = 14
        · subst h14j; simp [setR_same]
        · rw [setR_other _ _ h14j, hρ13]
          by_cases h15j : j = 15
          · subst h15j; simp [setR_same]
          · rw [setR_other _ _ h15j, hρ12]
            by_cases h16j : j = 16
            · subst h16j; simp [setR_same]
            · rw [setR_other _ _ h16j, hρ11]
              by_cases h19j : j = 19
              · subst h19j; simp [setR_same]
              · rw [setR_other _ _ h19j, hρ9, setR_other _ _ h19j, hρ8]
                by_cases h17j : j = 17
                · subst h17j; simp [setR_same]
                · rw [setR_other _ _ h17j]
                  by_cases h12j : j = 12
                  · subst h12j; exact h6_12
                  · by_cases h18j : j = 18
                    · subst h18j; exact h6_18
                    · exact hz6 j (by
                        have : j.val ≠ 12 ∧ j.val ≠ 13 ∧ j.val ≠ 14 ∧ j.val ≠ 15 ∧
                          j.val ≠ 16 ∧ j.val ≠ 17 ∧ j.val ≠ 18 :=
                          ⟨fun h => h12j (Fin.ext h), fun h => h13j (Fin.ext h),
                           fun h => h14j (Fin.ext h), fun h => h15j (Fin.ext h),
                           fun h => h16j (Fin.ext h), fun h => h17j (Fin.ext h),
                           fun h => h18j (Fin.ext h)⟩
                        omega)
  have hseq := runs_seq s8 (runs_seq s9 (runs_seq s10 (runs_seq s11 (runs_seq s12 (runs_seq s13 (runs_seq s14 s15))))))
  rw [hfin] at hseq
  simp only [List.nil_append, List.append_nil] at hseq
  have h8_Ab : ρ8 rAb = ρ rAb := by rw [hρ8, setR38_ne (by omega)]; exact hlo6 rAb hAb
  rw [h8_Ab] at hseq
  exact runs_mono (by omega) hseq

/-- Reverse half of `gcdCleanG`: emits `(gcdFwdG Ab Nr w p).reverse`, restoring `ZeroFrom 12`
    and exact original Tier-0 state `ρ`. -/
private def emitGcdRevPart (rAb rW rP : Fin 38) : Stmt 37 :=
  .seq (emitGcdRevLoopPart rW rP) (emitGcdRevInitPart rAb)

private theorem emitGcdRevPart_spec {m : Nat} {w : List OutSym}
    (rAb rNr rW rP : Fin 38)
    (hAb : rAb.val < 12) (hW : rW.val < 12) (hP : rP.val < 12)
    (ρ ρ' : Regs 37) (pos : Nat) (hz0 : ZeroFrom 12 ρ) (hz' : ZeroFrom 19 ρ')
    (hlo : ∀ i : Fin 38, i.val < 12 → ρ' i = ρ i)
    (h12 : ρ' 12 = 0) (h13 : ρ' 13 = ρ rW) (h14 : ρ' 14 = ρ rW + 1)
    (h15 : ρ' 15 = ρ rNr) (h16 : ρ' 16 = gcdRes (ρ rW) (ρ rP))
    (h17 : ρ' 17 = ρ rP + gcdSize (ρ rW)) (h18 : ρ' 18 = 0)
    (hAbm : ρ rAb + (ρ rW + 1) ≤ m) (hNrm : ρ rNr + (ρ rW + 1) ≤ m)
    (hPm : ρ rP + gcdSize (ρ rW) ≤ m)
    (hAbP : Out (ρ rAb) (ρ rW + 1) (ρ rP) (gcdSize (ρ rW)))
    (hNrP : Out (ρ rNr) (ρ rW + 1) (ρ rP) (gcdSize (ρ rW))) :
    Runs w (emitGcdRevPart rAb rW rP) ρ' pos ρ pos
      (2 * (ρ rW + 1) * ((ρ rW + 1) * ((ρ rW + 1) * (12192 * m + 2130) + 16300 * m + 8350) +
        17800 * m + 11400) + (ρ rW + 1) * (900 * m + 400) + 1650 * m + 1000)
      (encodeQuantumGates (compile m (gcdFwdG (ρ rAb) (ρ rNr) (ρ rW) (ρ rP)).reverse)) := by
  obtain ⟨ρ6, hz6, hlo6, h6_12, h6_13, h6_14, h6_15, h6_16, h6_17, h6_18, s1⟩ :=
    emitGcdRevLoopPart_spec (m := m) (w := w) rNr rW rP hW hP ρ ρ' pos hz' hlo
      h12 h13 h14 h15 h16 h17 h18 hNrm hPm hNrP
  have s2 := emitGcdRevInitPart_spec (m := m) (w := w) rAb rNr rW rP hAb ρ ρ6 pos hz0 hz6 hlo6
    h6_12 h6_13 h6_14 h6_15 h6_16 h6_17 h6_18 hAbm hNrm hPm hAbP hNrP
  have hseq := runs_seq s1 s2
  have hout :
      encodeQuantumGates (compile m
        (euLoopG (ρ rNr) (ρ rW) (ρ rP) (invSteps (ρ rW)) (ρ rP + invLoopOff (ρ rW))).reverse) ++
      encodeQuantumGates (compile m (invInitG (ρ rAb) (ρ rNr) (ρ rW) (ρ rP)).reverse) =
      encodeQuantumGates (compile m (gcdFwdG (ρ rAb) (ρ rNr) (ρ rW) (ρ rP)).reverse) := by
    unfold gcdFwdG; rw [List.reverse_append, encodeQuantumGates_compile_append]
  rw [hout] at hseq
  have hlin : (ρ rW + 1) * (350 * m + 250) + (ρ rW + 1) * (512 * m + 100) ≤ (ρ rW + 1) * (900 * m + 400) := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
  exact runs_mono (by omega) hseq

private theorem gcdClean_cost_inner (W m : Nat) :
    2 * (W * (W * (12192 * m + 2076) + 15900 * m + 7950) + 10200 * m + 6760) +
    2 * (W * (W * (12192 * m + 2130) + 16300 * m + 8350) + 17800 * m + 11400) + (1604 * m + 504) ≤
    W * (W * (48768 * m + 8412) + 64400 * m + 32600) + 57800 * m + 37000 := by
  have h2a : ∀ a b : Nat, 2 * (a + b) = 2 * a + 2 * b := Nat.mul_add 2
  have h2W : ∀ a : Nat, 2 * (W * a) = W * (2 * a) := fun a => by
    rw [← Nat.mul_assoc, Nat.mul_comm 2 W, Nat.mul_assoc]
  have hc1 : 2 * (12192 * m + 2076) + 2 * (12192 * m + 2130) = 48768 * m + 8412 := by omega
  have hb : W * (2 * (12192 * m + 2076)) + W * (2 * (12192 * m + 2130)) = W * (48768 * m + 8412) := by
    rw [← Nat.mul_add, hc1]
  have hc2 : (2 * (15900 * m) + 2 * 7950) + (2 * (16300 * m) + 2 * 8350) = 64400 * m + 32600 := by
    rw [← Nat.mul_assoc 2 15900 m, ← Nat.mul_assoc 2 16300 m]
    change (31800 * m + 15900) + (32600 * m + 16700) = 64400 * m + 32600
    have hm : 31800 * m + 32600 * m = 64400 * m := by rw [← Nat.add_mul]
    have hc : 15900 + 16700 = 32600 := rfl
    have hre : ∀ a b c d : Nat, (a + b) + (c + d) = (a + c) + (b + d) := by intros; omega
    rw [hre, hm, hc]
  have ha : W * (2 * (W * (12192 * m + 2076) + 15900 * m + 7950)) +
      W * (2 * (W * (12192 * m + 2130) + 16300 * m + 8350)) =
      W * (W * (48768 * m + 8412) + 64400 * m + 32600) := by
    rw [← Nat.mul_add]
    apply congrArg (W * ·)
    rw [h2a, h2a, h2a, h2a, h2W, h2W]
    have hassoc : ∀ a b c d e f : Nat, a + b + c + (d + e + f) = (a + d) + ((b + c) + (e + f)) := by intros; omega
    rw [hassoc, hb, hc2, Nat.add_assoc]
  have hc3 : (2 * (10200 * m) + 2 * 6760) + (2 * (17800 * m) + 2 * 11400) + (1604 * m + 504) ≤
      57800 * m + 37000 := by
    have : ∀ x : Nat, (2 * (10200 * x) + 2 * 6760) + (2 * (17800 * x) + 2 * 11400) + (1604 * x + 504) ≤
        57800 * x + 37000 := by intro x; omega
    exact this m
  rw [h2a, h2a, h2a, h2a, h2W, h2W]
  have hassoc2 : ∀ a b c d e f r z w1 : Nat, a + d = z → (b + c) + (e + f) + r ≤ w1 →
      a + b + c + (d + e + f) + r ≤ z + w1 := by intros; omega
  rw [Nat.add_assoc (W * (W * (48768 * m + 8412) + 64400 * m + 32600))]
  exact hassoc2 _ _ _ _ _ _ _ _ _ ha hc3

private theorem gcdClean_cost_le (W m cCopy : Nat) (hc : cCopy ≤ 40) :
    2 * W * (W * (W * (12192 * m + 2076) + 15900 * m + 7950) + 10200 * m + 6760) +
    2 * W * (W * (W * (12192 * m + 2130) + 16300 * m + 8350) + 17800 * m + 11400) +
    (W * (512 * m + 64) + W * (192 * m + cCopy) + W * (900 * m + 400)) ≤
    W * (W * (W * (48768 * m + 8412) + 64400 * m + 32600) + 57800 * m + 37000) := by
  have h1 : 2 * W * (W * (W * (12192 * m + 2076) + 15900 * m + 7950) + 10200 * m + 6760) +
      2 * W * (W * (W * (12192 * m + 2130) + 16300 * m + 8350) + 17800 * m + 11400) =
      W * (2 * (W * (W * (12192 * m + 2076) + 15900 * m + 7950) + 10200 * m + 6760) +
           2 * (W * (W * (12192 * m + 2130) + 16300 * m + 8350) + 17800 * m + 11400)) := by
    rw [Nat.mul_comm 2 W, Nat.mul_assoc, Nat.mul_assoc, ← Nat.mul_add]
  have h2 : W * (512 * m + 64) + W * (192 * m + cCopy) + W * (900 * m + 400) ≤
      W * (1604 * m + 504) := by
    rw [← Nat.mul_add, ← Nat.mul_add]; exact Nat.mul_le_mul_left W (by omega)
  calc _ ≤ W * (2 * (W * (W * (12192 * m + 2076) + 15900 * m + 7950) + 10200 * m + 6760) +
                2 * (W * (W * (12192 * m + 2130) + 16300 * m + 8350) + 17800 * m + 11400)) +
           W * (1604 * m + 504) := by rw [h1]; exact Nat.add_le_add_left h2 _
    _ = W * (2 * (W * (W * (12192 * m + 2076) + 15900 * m + 7950) + 10200 * m + 6760) +
             2 * (W * (W * (12192 * m + 2130) + 16300 * m + 8350) + 17800 * m + 11400) +
             (1604 * m + 504)) := (Nat.mul_add W _ _).symm
    _ ≤ _ := Nat.mul_le_mul_left W (gcdClean_cost_inner W m)

private theorem gcdClean_wrap_le (m c1 c2 A B C D E F G : Nat)
    (hc1 : c1 ≤ 128) (hc2 : c2 ≤ 90) (h1 : A + B + (C + D + E) ≤ F) (hG : G ≤ m) :
    A + C + 1400 * m + 800 + (1 * (16 * G + 10) + 1 +
      (D + (16 * 0 + c1) * m + 10 * 0 + 2 * 0 + c2 +
        (6 * G + 2 + (B + E + 1650 * m + 1000)))) ≤ F + 3400 * m + 2100 := by
  have hcm : (16 * 0 + c1) * m ≤ 128 * m := Nat.mul_le_mul_right m (by omega)
  omega

/-- State-preserving forward `gcdCleanG Ab Nr Tb w p` emitter (`Stmt 37`, Tier 0 = `0..11`). -/
def emitGcdCleanAt (rAb rNr rTb rW rW1 rP : Fin 38) : Stmt 37 :=
  .seq (emitGcdFwdPart rAb rNr rW rW1 rP)
  (.seq (addCopies rTb 19 26 1)
  (.seq (shiftStmt 12 (emitCopyLin 4 7 2 0 0 0 0))
  (.seq (zeroReg 19)
        (emitGcdRevPart rAb rW rP))))

theorem emitGcdCleanAt_spec {m : Nat} {w : List OutSym}
    (rAb rNr rTb rW rW1 rP : Fin 38)
    (hAb : rAb.val < 12) (hNr : rNr.val < 12) (hTb : rTb.val < 12)
    (hW : rW.val < 12) (hW1 : rW1.val < 12) (hP : rP.val < 12)
    (ρ : Regs 37) (pos : Nat) (hz : ZeroFrom 12 ρ)
    (hW1eq : ρ rW1 = ρ rW + 1)
    (hAbm : ρ rAb + (ρ rW + 1) ≤ m) (hNrm : ρ rNr + (ρ rW + 1) ≤ m)
    (hTbm : ρ rTb + (ρ rW + 1) ≤ m) (hPm : ρ rP + gcdSize (ρ rW) ≤ m)
    (hAbP : Out (ρ rAb) (ρ rW + 1) (ρ rP) (gcdSize (ρ rW)))
    (hNrP : Out (ρ rNr) (ρ rW + 1) (ρ rP) (gcdSize (ρ rW)))
    (hTbP : Out (ρ rTb) (ρ rW + 1) (ρ rP) (gcdSize (ρ rW))) :
    Runs w (emitGcdCleanAt rAb rNr rTb rW rW1 rP) ρ pos ρ pos
      ((ρ rW + 1) * ((ρ rW + 1) * ((ρ rW + 1) * (48768 * m + 8412) + 64400 * m + 32600) +
        57800 * m + 37000) + 3400 * m + 2100)
      (encodeQuantumGates (compile m (gcdCleanG (ρ rAb) (ρ rNr) (ρ rTb) (ρ rW) (ρ rP)))) := by
  have hfwd := emitGcdFwdPart_spec (m := m) (w := w) rAb rNr rW rW1 rP hAb hNr hW hW1 hP
    ρ pos hz hW1eq hAbm hNrm hPm hAbP hNrP
  obtain ⟨ρ1, hz1, h1_lo, h1_12, h1_13, h1_14, h1_15, h1_16, h1_17, h1_18, s1⟩ := hfwd
  have s2 := addCopies_spec (w := w) rTb 19 26 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide) 1 ρ1 pos (hz1 26 (by decide))
  set ρ2 := setR ρ1 19 (ρ1 19 + 1 * ρ1 rTb)
  let σ2 : Regs 25 := fun i => ρ2 (shiftReg 12 25 i)
  have hσ2_z : ZeroFrom 14 σ2 := fun i hi => by
    simp only [σ2, ρ2, shiftReg]; rw [setR38_ne (by dsimp; omega)]; exact hz1 ⟨12 + i.val, by omega⟩ (by dsimp; omega)
  have hσ2_4 : σ2 4 = gcdRes (ρ rW) (ρ rP) := by show ρ2 16 = _; dsimp only [ρ2]; rw [setR38_ne (by decide)]; exact h1_16
  have hσ2_7 : σ2 7 = ρ rTb := by show ρ2 19 = _; simp [ρ2, setR_same, hz1 19 (by decide), h1_lo rTb hTb]
  have hσ2_2 : σ2 2 = ρ rW + 1 := by show ρ2 14 = _; dsimp only [ρ2]; rw [setR38_ne (by decide)]; exact h1_14
  have hloc := gcdRes_loc (ρ rW) (ρ rP)
  have s3' := emitCopyLin_spec (m := m) (w := w) 4 7 2 (by decide) (by decide) (by decide) 0 0 0 0
    σ2 pos hσ2_z
    (by rw [hσ2_4, hσ2_2]; omega) (by rw [hσ2_7, hσ2_2]; omega)
    (by rw [hσ2_4, hσ2_7, hσ2_2]; unfold Out at hTbP; omega)
  simp only [Nat.zero_mul, Nat.add_zero] at s3'
  rw [hσ2_4, hσ2_7, hσ2_2] at s3'
  have s3 := runs_shiftStmt_self (d := 12) s3' ρ2 (fun _ => rfl)
  have s4 := zeroReg_spec (w := w) (19 : Fin 38) (ρ rTb) ρ2 pos hσ2_7
  have h4_eq : setR ρ2 19 0 = ρ1 := by
    funext j; by_cases hj : j = 19
    · subst hj; simp [setR_same, hz1 19 (by decide)]
    · simp [ρ2, setR_other _ _ hj]
  rw [h4_eq] at s4
  have s5 := emitGcdRevPart_spec (m := m) (w := w) rAb rNr rW rP hAb hW hP
    ρ ρ1 pos hz hz1 h1_lo h1_12 h1_13 h1_14 h1_15 h1_16 h1_17 h1_18
    hAbm hNrm hPm hAbP hNrP
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 s5)))
  simp only [List.nil_append] at hseq
  have hout :
      encodeQuantumGates (compile m (gcdFwdG (ρ rAb) (ρ rNr) (ρ rW) (ρ rP))) ++
      (encodeQuantumGates (compile m (copyG (gcdRes (ρ rW) (ρ rP)) (ρ rTb) (ρ rW + 1))) ++
       encodeQuantumGates (compile m (gcdFwdG (ρ rAb) (ρ rNr) (ρ rW) (ρ rP)).reverse)) =
      encodeQuantumGates (compile m (gcdCleanG (ρ rAb) (ρ rNr) (ρ rTb) (ρ rW) (ρ rP))) := by
    unfold gcdCleanG; simp only [encodeQuantumGates_compile_append, List.append_assoc]
  rw [hout] at hseq
  refine runs_mono ?_ hseq
  rw [h1_lo rTb hTb]
  have hmain := gcdClean_cost_le (ρ rW + 1) m 27 (by omega)
  have hTb_le : ρ rTb ≤ m := by omega
  exact gcdClean_wrap_le m 96 70 _ _ _ _ _ _ _ (by omega) (by omega) hmain hTb_le

/-- State-preserving reverse `(gcdCleanG Ab Nr Tb w p).reverse` emitter (`Stmt 37`, Tier 0 = `0..11`). -/
def emitGcdCleanRevAt (rAb rNr rTb rW rW1 rP : Fin 38) : Stmt 37 :=
  .seq (emitGcdFwdPart rAb rNr rW rW1 rP)
  (.seq (addCopies rTb 19 26 1)
  (.seq (shiftStmt 12 (emitCopyLinRev 4 7 2 0 0 0 0))
  (.seq (zeroReg 19)
        (emitGcdRevPart rAb rW rP))))

theorem emitGcdCleanRevAt_spec {m : Nat} {w : List OutSym}
    (rAb rNr rTb rW rW1 rP : Fin 38)
    (hAb : rAb.val < 12) (hNr : rNr.val < 12) (hTb : rTb.val < 12)
    (hW : rW.val < 12) (hW1 : rW1.val < 12) (hP : rP.val < 12)
    (ρ : Regs 37) (pos : Nat) (hz : ZeroFrom 12 ρ)
    (hW1eq : ρ rW1 = ρ rW + 1)
    (hAbm : ρ rAb + (ρ rW + 1) ≤ m) (hNrm : ρ rNr + (ρ rW + 1) ≤ m)
    (hTbm : ρ rTb + (ρ rW + 1) ≤ m) (hPm : ρ rP + gcdSize (ρ rW) ≤ m)
    (hAbP : Out (ρ rAb) (ρ rW + 1) (ρ rP) (gcdSize (ρ rW)))
    (hNrP : Out (ρ rNr) (ρ rW + 1) (ρ rP) (gcdSize (ρ rW)))
    (hTbP : Out (ρ rTb) (ρ rW + 1) (ρ rP) (gcdSize (ρ rW))) :
    Runs w (emitGcdCleanRevAt rAb rNr rTb rW rW1 rP) ρ pos ρ pos
      ((ρ rW + 1) * ((ρ rW + 1) * ((ρ rW + 1) * (48768 * m + 8412) + 64400 * m + 32600) +
        57800 * m + 37000) + 3400 * m + 2100)
      (encodeQuantumGates (compile m (gcdCleanG (ρ rAb) (ρ rNr) (ρ rTb) (ρ rW) (ρ rP)).reverse)) := by
  have hfwd := emitGcdFwdPart_spec (m := m) (w := w) rAb rNr rW rW1 rP hAb hNr hW hW1 hP
    ρ pos hz hW1eq hAbm hNrm hPm hAbP hNrP
  obtain ⟨ρ1, hz1, h1_lo, h1_12, h1_13, h1_14, h1_15, h1_16, h1_17, h1_18, s1⟩ := hfwd
  have s2 := addCopies_spec (w := w) rTb 19 26 (fin38_ne_of_lt (by omega)) (fin38_ne_of_lt (by omega)) (by decide) 1 ρ1 pos (hz1 26 (by decide))
  set ρ2 := setR ρ1 19 (ρ1 19 + 1 * ρ1 rTb)
  let σ2 : Regs 25 := fun i => ρ2 (shiftReg 12 25 i)
  have hσ2_z : ZeroFrom 14 σ2 := fun i hi => by
    simp only [σ2, ρ2, shiftReg]; rw [setR38_ne (by dsimp; omega)]; exact hz1 ⟨12 + i.val, by omega⟩ (by dsimp; omega)
  have hσ2_4 : σ2 4 = gcdRes (ρ rW) (ρ rP) := by show ρ2 16 = _; dsimp only [ρ2]; rw [setR38_ne (by decide)]; exact h1_16
  have hσ2_7 : σ2 7 = ρ rTb := by show ρ2 19 = _; simp [ρ2, setR_same, hz1 19 (by decide), h1_lo rTb hTb]
  have hσ2_2 : σ2 2 = ρ rW + 1 := by show ρ2 14 = _; dsimp only [ρ2]; rw [setR38_ne (by decide)]; exact h1_14
  have hloc := gcdRes_loc (ρ rW) (ρ rP)
  have s3' := emitCopyLinRev_spec (m := m) (w := w) 4 7 2 (by decide) (by decide) (by decide) 0 0 0 0
    σ2 pos hσ2_z
    (by rw [hσ2_4, hσ2_2]; omega) (by rw [hσ2_7, hσ2_2]; omega)
    (by rw [hσ2_4, hσ2_7, hσ2_2]; unfold Out at hTbP; omega)
  simp only [Nat.zero_mul, Nat.add_zero] at s3'
  rw [hσ2_4, hσ2_7, hσ2_2] at s3'
  have s3 := runs_shiftStmt_self (d := 12) s3' ρ2 (fun _ => rfl)
  have s4 := zeroReg_spec (w := w) (19 : Fin 38) (ρ rTb) ρ2 pos hσ2_7
  have h4_eq : setR ρ2 19 0 = ρ1 := by
    funext j; by_cases hj : j = 19
    · subst hj; simp [setR_same, hz1 19 (by decide)]
    · simp [ρ2, setR_other _ _ hj]
  rw [h4_eq] at s4
  have s5 := emitGcdRevPart_spec (m := m) (w := w) rAb rNr rW rP hAb hW hP
    ρ ρ1 pos hz hz1 h1_lo h1_12 h1_13 h1_14 h1_15 h1_16 h1_17 h1_18
    hAbm hNrm hPm hAbP hNrP
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 s5)))
  simp only [List.nil_append] at hseq
  have hout :
      encodeQuantumGates (compile m (gcdFwdG (ρ rAb) (ρ rNr) (ρ rW) (ρ rP))) ++
      (encodeQuantumGates (compile m (copyG (gcdRes (ρ rW) (ρ rP)) (ρ rTb) (ρ rW + 1)).reverse) ++
       encodeQuantumGates (compile m (gcdFwdG (ρ rAb) (ρ rNr) (ρ rW) (ρ rP)).reverse)) =
      encodeQuantumGates (compile m (gcdCleanG (ρ rAb) (ρ rNr) (ρ rTb) (ρ rW) (ρ rP)).reverse) := by
    unfold gcdCleanG
    simp only [List.reverse_append, List.reverse_reverse, encodeQuantumGates_compile_append, List.append_assoc]
  rw [hout] at hseq
  refine runs_mono ?_ hseq
  rw [h1_lo rTb hTb]
  have hmain := gcdClean_cost_le (ρ rW + 1) m 40 (by omega)
  have hTb_le : ρ rTb ≤ m := by omega
  exact gcdClean_wrap_le m 128 90 _ _ _ _ _ _ _ (by omega) (by omega) hmain hTb_le

end PvsBQP.Stage4.RMEmitGcdClean
