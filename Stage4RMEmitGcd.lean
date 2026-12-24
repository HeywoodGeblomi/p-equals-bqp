/-
  Stage4RMEmitGcd.lean — Parameterized Tiered RM Emitters for Stage 4 GCD & Even-Factor Circuits

  Uses a 3-tier state-preserving register convention on `Stmt 25` (26 registers `0..25`):
  - Register `0`: input `n` (read-only)
  - Registers `1..6`: Tier 1 (outer loop / top-level parameters)
  - Registers `7..13`: Tier 2 (mid-level loop parameters: `divG`, `mulLoopG`, `euStepG`)
  - Registers `14..21`: Tier 3 (leaf scratch `s0..s7`, zero on entry and exit)
  - Registers `22..25`: Tier 4 (gate-emitter scratch `y, q, b, t`, zero on entry and exit)

  Every block emitter restores its own scratch tier to `0`, returning the exact caller state `ρ`.

  Zero `sorry`, zero `admit`, zero `native_decide`.
-/
import Stage4GcdAG
import Stage4CFAG
import Stage4RMEmitDivCheckFull

namespace PvsBQP.Stage4.RMEmitGcd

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

/-! ## 1. Local `Runs` combinators and `ZeroFrom` tier infrastructure -/

private theorem mul_lin_bound (c w m : Nat) (hw : w ≤ m) :
    c * (16 * w + 10) ≤ 16 * c * m + 10 * c := by
  rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm c 16, Nat.mul_assoc]
  have h1 : 16 * (c * w) ≤ 16 * c * m := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 16 (Nat.mul_le_mul_left c hw)
  omega

private theorem mul_lin_bound_succ (c w m : Nat) (hw : w ≤ m) :
    (c + 1) * (16 * w + 10) ≤ 16 * c * m + 16 * m + 10 * c + 10 := by
  rw [Nat.add_mul, Nat.one_mul]
  have h1 := mul_lin_bound c w m hw
  omega

private theorem runs_seq {k : Nat} {w : List OutSym} {s1 s2 : Stmt k}
    {ρ0 ρ1 ρ2 : Regs k} {p0 p1 p2 b1 b2 : Nat} {o1 o2 : List OutSym}
    (h1 : Runs w s1 ρ0 p0 ρ1 p1 b1 o1) (h2 : Runs w s2 ρ1 p1 ρ2 p2 b2 o2) :
    Runs w (.seq s1 s2) ρ0 p0 ρ2 p2 (b1 + b2) (o1 ++ o2) := by
  obtain ⟨c1, hc1, he1⟩ := h1; obtain ⟨c2, hc2, he2⟩ := h2
  exact ⟨c1 + c2, Nat.add_le_add hc1 hc2, Exec.seq he1 he2⟩

private theorem runs_mono {k : Nat} {w : List OutSym} {s : Stmt k}
    {ρ0 ρ1 : Regs k} {p0 p1 b b' : Nat} {o : List OutSym}
    (hle : b ≤ b') (h : Runs w s ρ0 p0 ρ1 p1 b o) :
    Runs w s ρ0 p0 ρ1 p1 b' o := by
  obtain ⟨c, hc, he⟩ := h; exact ⟨c, Nat.le_trans hc hle, he⟩

private theorem fin_ne_of_lt {n : Nat} {a b : Fin n} (h : a.val < b.val) : a ≠ b :=
  Fin.ne_of_val_ne (Nat.ne_of_lt h)

private theorem fin_ne_of_gt {n : Nat} {a b : Fin n} (h : b.val < a.val) : a ≠ b :=
  Fin.ne_of_val_ne (Nat.ne_of_gt h)

private theorem t3_ne_lt14 (i : Fin 26) (hi : i.val < 14) :
    i ≠ 14 ∧ i ≠ 15 ∧ i ≠ 16 ∧ i ≠ 17 ∧ i ≠ 18 ∧ i ≠ 19 ∧ i ≠ 20 ∧ i ≠ 21 :=
  ⟨fin_ne_of_lt hi, fin_ne_of_lt (Nat.lt_trans hi (by decide)),
   fin_ne_of_lt (Nat.lt_trans hi (by decide)), fin_ne_of_lt (Nat.lt_trans hi (by decide)),
   fin_ne_of_lt (Nat.lt_trans hi (by decide)), fin_ne_of_lt (Nat.lt_trans hi (by decide)),
   fin_ne_of_lt (Nat.lt_trans hi (by decide)), fin_ne_of_lt (Nat.lt_trans hi (by decide))⟩

private theorem t3_ne_ge22 (i : Fin 26) (hi : 22 ≤ i.val) :
    i ≠ 14 ∧ i ≠ 15 ∧ i ≠ 16 ∧ i ≠ 17 ∧ i ≠ 18 ∧ i ≠ 19 ∧ i ≠ 20 ∧ i ≠ 21 :=
  ⟨fin_ne_of_gt (Nat.lt_of_lt_of_le (by decide) hi), fin_ne_of_gt (Nat.lt_of_lt_of_le (by decide) hi),
   fin_ne_of_gt (Nat.lt_of_lt_of_le (by decide) hi), fin_ne_of_gt (Nat.lt_of_lt_of_le (by decide) hi),
   fin_ne_of_gt (Nat.lt_of_lt_of_le (by decide) hi), fin_ne_of_gt (Nat.lt_of_lt_of_le (by decide) hi),
   fin_ne_of_gt (Nat.lt_of_lt_of_le (by decide) hi), fin_ne_of_gt (Nat.lt_of_lt_of_le (by decide) hi)⟩

private theorem setR_other_of_lt14 (ρ : Regs 25) (r : Fin 26) (v : Nat)
    (hr : 14 ≤ r.val) (i : Fin 26) (hi : i.val < 14) : setR ρ r v i = ρ i :=
  setR_other _ _ (fin_ne_of_lt (Nat.lt_of_lt_of_le hi hr))

private theorem setR_other_of_ge22 (ρ : Regs 25) (r : Fin 26) (v : Nat)
    (hr : r.val < 22) (i : Fin 26) (hi : 22 ≤ i.val) : setR ρ r v i = ρ i :=
  setR_other _ _ (fin_ne_of_gt (Nat.lt_of_lt_of_le hr hi))

private theorem setR_other_of_lt7 (ρ : Regs 25) (r : Fin 26) (v : Nat)
    (hr : 7 ≤ r.val) (i : Fin 26) (hi : i.val < 7) : setR ρ r v i = ρ i :=
  setR_other _ _ (fin_ne_of_lt (Nat.lt_of_lt_of_le hi hr))

private theorem setR_other_of_ge14 (ρ : Regs 25) (r : Fin 26) (v : Nat)
    (hr : r.val < 14) (i : Fin 26) (hi : 14 ≤ i.val) : setR ρ r v i = ρ i :=
  setR_other _ _ (fin_ne_of_gt (Nat.lt_of_lt_of_le hr hi))

/-- All registers with index `≥ start` are `0`. -/
def ZeroFrom {k : Nat} (start : Nat) (ρ : Regs k) : Prop :=
  ∀ i : Fin (k + 1), start ≤ i.val → ρ i = 0

theorem ZeroFrom.mono {k : Nat} {a b : Nat} {ρ : Regs k} (hab : a ≤ b) (h : ZeroFrom a ρ) :
    ZeroFrom b ρ := fun i hi => h i (Nat.le_trans hab hi)

/-- Zero all Tier-3 scratch registers `14..21` in `Stmt 25`. -/
def zeroTier3 : Stmt 25 :=
  .seq (zeroReg 14) (.seq (zeroReg 15) (.seq (zeroReg 16) (.seq (zeroReg 17)
  (.seq (zeroReg 18) (.seq (zeroReg 19) (.seq (zeroReg 20) (zeroReg 21)))))))

theorem zeroTier3_spec {w : List OutSym} (ρ0 ρ : Regs 25) (pos B : Nat)
    (h0 : ZeroFrom 14 ρ0)
    (hlo : ∀ i : Fin 26, i.val < 14 → ρ i = ρ0 i)
    (hhi : ZeroFrom 22 ρ)
    (hB : ∀ i : Fin 26, 14 ≤ i.val → i.val < 22 → ρ i ≤ B) :
    Runs w zeroTier3 ρ pos ρ0 pos (48 * B + 16) [] := by
  have z14 := zeroReg_spec (w := w) (14 : Fin 26) (ρ 14) ρ pos rfl
  set ρ1 := setR ρ 14 0
  have z15 := zeroReg_spec (w := w) (15 : Fin 26) (ρ1 15) ρ1 pos rfl
  set ρ2 := setR ρ1 15 0
  have z16 := zeroReg_spec (w := w) (16 : Fin 26) (ρ2 16) ρ2 pos rfl
  set ρ3 := setR ρ2 16 0
  have z17 := zeroReg_spec (w := w) (17 : Fin 26) (ρ3 17) ρ3 pos rfl
  set ρ4 := setR ρ3 17 0
  have z18 := zeroReg_spec (w := w) (18 : Fin 26) (ρ4 18) ρ4 pos rfl
  set ρ5 := setR ρ4 18 0
  have z19 := zeroReg_spec (w := w) (19 : Fin 26) (ρ5 19) ρ5 pos rfl
  set ρ6 := setR ρ5 19 0
  have z20 := zeroReg_spec (w := w) (20 : Fin 26) (ρ6 20) ρ6 pos rfl
  set ρ7 := setR ρ6 20 0
  have z21 := zeroReg_spec (w := w) (21 : Fin 26) (ρ7 21) ρ7 pos rfl
  set ρ8 := setR ρ7 21 0
  have h14 : ρ 14 ≤ B := hB 14 (by decide) (by decide)
  have h15 : ρ1 15 ≤ B := by simp only [ρ1, setR_other _ _ (by decide : (15 : Fin 26) ≠ 14)]; exact hB 15 (by decide) (by decide)
  have h16 : ρ2 16 ≤ B := by simp only [ρ2, ρ1, setR_other _ _ (by decide : (16 : Fin 26) ≠ 15), setR_other _ _ (by decide : (16 : Fin 26) ≠ 14)]; exact hB 16 (by decide) (by decide)
  have h17 : ρ3 17 ≤ B := by simp only [ρ3, ρ2, ρ1, setR_other _ _ (by decide : (17 : Fin 26) ≠ 16), setR_other _ _ (by decide : (17 : Fin 26) ≠ 15), setR_other _ _ (by decide : (17 : Fin 26) ≠ 14)]; exact hB 17 (by decide) (by decide)
  have h18 : ρ4 18 ≤ B := by simp only [ρ4, ρ3, ρ2, ρ1, setR_other _ _ (by decide : (18 : Fin 26) ≠ 17), setR_other _ _ (by decide : (18 : Fin 26) ≠ 16), setR_other _ _ (by decide : (18 : Fin 26) ≠ 15), setR_other _ _ (by decide : (18 : Fin 26) ≠ 14)]; exact hB 18 (by decide) (by decide)
  have h19 : ρ5 19 ≤ B := by simp only [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other _ _ (by decide : (19 : Fin 26) ≠ 18), setR_other _ _ (by decide : (19 : Fin 26) ≠ 17), setR_other _ _ (by decide : (19 : Fin 26) ≠ 16), setR_other _ _ (by decide : (19 : Fin 26) ≠ 15), setR_other _ _ (by decide : (19 : Fin 26) ≠ 14)]; exact hB 19 (by decide) (by decide)
  have h20 : ρ6 20 ≤ B := by simp only [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other _ _ (by decide : (20 : Fin 26) ≠ 19), setR_other _ _ (by decide : (20 : Fin 26) ≠ 18), setR_other _ _ (by decide : (20 : Fin 26) ≠ 17), setR_other _ _ (by decide : (20 : Fin 26) ≠ 16), setR_other _ _ (by decide : (20 : Fin 26) ≠ 15), setR_other _ _ (by decide : (20 : Fin 26) ≠ 14)]; exact hB 20 (by decide) (by decide)
  have h21 : ρ7 21 ≤ B := by simp only [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other _ _ (by decide : (21 : Fin 26) ≠ 20), setR_other _ _ (by decide : (21 : Fin 26) ≠ 19), setR_other _ _ (by decide : (21 : Fin 26) ≠ 18), setR_other _ _ (by decide : (21 : Fin 26) ≠ 17), setR_other _ _ (by decide : (21 : Fin 26) ≠ 16), setR_other _ _ (by decide : (21 : Fin 26) ≠ 15), setR_other _ _ (by decide : (21 : Fin 26) ≠ 14)]; exact hB 21 (by decide) (by decide)
  have heq : ρ8 = ρ0 := by
    funext i
    by_cases hlt : i.val < 14
    · simp only [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; repeat rw [setR_other_of_lt14 _ _ _ (by decide) i hlt]
      exact hlo i hlt
    · by_cases hge : 22 ≤ i.val
      · simp only [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; repeat rw [setR_other_of_ge22 _ _ _ (by decide) i hge]
        rw [hhi i hge, h0 i (by omega)]
      · rw [h0 i (by omega)]
        rcases i with ⟨v, hv⟩; dsimp only at hlt hge
        have : v = 14 ∨ v = 15 ∨ v = 16 ∨ v = 17 ∨ v = 18 ∨ v = 19 ∨ v = 20 ∨ v = 21 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_same, setR_other]
  have hseq := runs_seq z14 (runs_seq z15 (runs_seq z16 (runs_seq z17
    (runs_seq z18 (runs_seq z19 (runs_seq z20 z21))))))
  rw [heq] at hseq
  simpa [zeroTier3] using runs_mono (by omega) hseq

/-- Zero all Tier-2 registers `7..13` in `Stmt 25`. -/
def zeroTier2 : Stmt 25 :=
  .seq (zeroReg 7) (.seq (zeroReg 8) (.seq (zeroReg 9) (.seq (zeroReg 10)
  (.seq (zeroReg 11) (.seq (zeroReg 12) (zeroReg 13))))))

theorem zeroTier2_spec {w : List OutSym} (ρ0 ρ : Regs 25) (pos B : Nat)
    (h0 : ZeroFrom 7 ρ0)
    (hlo : ∀ i : Fin 26, i.val < 7 → ρ i = ρ0 i)
    (hhi : ZeroFrom 14 ρ)
    (hB : ∀ i : Fin 26, 7 ≤ i.val → i.val < 14 → ρ i ≤ B) :
    Runs w zeroTier2 ρ pos ρ0 pos (42 * B + 14) [] := by
  have z7 := zeroReg_spec (w := w) (7 : Fin 26) (ρ 7) ρ pos rfl
  set ρ1 := setR ρ 7 0
  have z8 := zeroReg_spec (w := w) (8 : Fin 26) (ρ1 8) ρ1 pos rfl
  set ρ2 := setR ρ1 8 0
  have z9 := zeroReg_spec (w := w) (9 : Fin 26) (ρ2 9) ρ2 pos rfl
  set ρ3 := setR ρ2 9 0
  have z10 := zeroReg_spec (w := w) (10 : Fin 26) (ρ3 10) ρ3 pos rfl
  set ρ4 := setR ρ3 10 0
  have z11 := zeroReg_spec (w := w) (11 : Fin 26) (ρ4 11) ρ4 pos rfl
  set ρ5 := setR ρ4 11 0
  have z12 := zeroReg_spec (w := w) (12 : Fin 26) (ρ5 12) ρ5 pos rfl
  set ρ6 := setR ρ5 12 0
  have z13 := zeroReg_spec (w := w) (13 : Fin 26) (ρ6 13) ρ6 pos rfl
  set ρ7 := setR ρ6 13 0
  have h7 : ρ 7 ≤ B := hB 7 (by decide) (by decide)
  have h8 : ρ1 8 ≤ B := by simp only [ρ1, setR_other _ _ (by decide : (8 : Fin 26) ≠ 7)]; exact hB 8 (by decide) (by decide)
  have h9 : ρ2 9 ≤ B := by simp only [ρ2, ρ1, setR_other _ _ (by decide : (9 : Fin 26) ≠ 8), setR_other _ _ (by decide : (9 : Fin 26) ≠ 7)]; exact hB 9 (by decide) (by decide)
  have h10 : ρ3 10 ≤ B := by simp only [ρ3, ρ2, ρ1, setR_other _ _ (by decide : (10 : Fin 26) ≠ 9), setR_other _ _ (by decide : (10 : Fin 26) ≠ 8), setR_other _ _ (by decide : (10 : Fin 26) ≠ 7)]; exact hB 10 (by decide) (by decide)
  have h11 : ρ4 11 ≤ B := by simp only [ρ4, ρ3, ρ2, ρ1, setR_other _ _ (by decide : (11 : Fin 26) ≠ 10), setR_other _ _ (by decide : (11 : Fin 26) ≠ 9), setR_other _ _ (by decide : (11 : Fin 26) ≠ 8), setR_other _ _ (by decide : (11 : Fin 26) ≠ 7)]; exact hB 11 (by decide) (by decide)
  have h12 : ρ5 12 ≤ B := by simp only [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other _ _ (by decide : (12 : Fin 26) ≠ 11), setR_other _ _ (by decide : (12 : Fin 26) ≠ 10), setR_other _ _ (by decide : (12 : Fin 26) ≠ 9), setR_other _ _ (by decide : (12 : Fin 26) ≠ 8), setR_other _ _ (by decide : (12 : Fin 26) ≠ 7)]; exact hB 12 (by decide) (by decide)
  have h13 : ρ6 13 ≤ B := by simp only [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other _ _ (by decide : (13 : Fin 26) ≠ 12), setR_other _ _ (by decide : (13 : Fin 26) ≠ 11), setR_other _ _ (by decide : (13 : Fin 26) ≠ 10), setR_other _ _ (by decide : (13 : Fin 26) ≠ 9), setR_other _ _ (by decide : (13 : Fin 26) ≠ 8), setR_other _ _ (by decide : (13 : Fin 26) ≠ 7)]; exact hB 13 (by decide) (by decide)
  have heq : ρ7 = ρ0 := by
    funext i
    by_cases hlt : i.val < 7
    · simp only [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; repeat rw [setR_other_of_lt7 _ _ _ (by decide) i hlt]
      exact hlo i hlt
    · by_cases hge : 14 ≤ i.val
      · simp only [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; repeat rw [setR_other_of_ge14 _ _ _ (by decide) i hge]
        rw [hhi i hge, h0 i (by omega)]
      · rw [h0 i (by omega)]
        rcases i with ⟨v, hv⟩; dsimp only at hlt hge
        have : v = 7 ∨ v = 8 ∨ v = 9 ∨ v = 10 ∨ v = 11 ∨ v = 12 ∨ v = 13 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_same, setR_other]
  have hseq := runs_seq z7 (runs_seq z8 (runs_seq z9 (runs_seq z10
    (runs_seq z11 (runs_seq z12 z13)))))
  rw [heq] at hseq
  simpa [zeroTier2] using runs_mono (by omega) hseq

/-- Zero all Tier-1 registers `1..6` in `Stmt 25`. -/
def zeroTier1 : Stmt 25 :=
  .seq (zeroReg 1) (.seq (zeroReg 2) (.seq (zeroReg 3) (.seq (zeroReg 4)
  (.seq (zeroReg 5) (zeroReg 6)))))

theorem zeroTier1_spec {w : List OutSym} (ρ0 ρ : Regs 25) (pos B : Nat)
    (h0 : ZeroFrom 1 ρ0)
    (hlo : ρ 0 = ρ0 0)
    (hhi : ZeroFrom 7 ρ)
    (hB : ∀ i : Fin 26, 1 ≤ i.val → i.val < 7 → ρ i ≤ B) :
    Runs w zeroTier1 ρ pos ρ0 pos (36 * B + 12) [] := by
  have z1 := zeroReg_spec (w := w) (1 : Fin 26) (ρ 1) ρ pos rfl
  set ρ1 := setR ρ 1 0
  have z2 := zeroReg_spec (w := w) (2 : Fin 26) (ρ1 2) ρ1 pos rfl
  set ρ2 := setR ρ1 2 0
  have z3 := zeroReg_spec (w := w) (3 : Fin 26) (ρ2 3) ρ2 pos rfl
  set ρ3 := setR ρ2 3 0
  have z4 := zeroReg_spec (w := w) (4 : Fin 26) (ρ3 4) ρ3 pos rfl
  set ρ4 := setR ρ3 4 0
  have z5 := zeroReg_spec (w := w) (5 : Fin 26) (ρ4 5) ρ4 pos rfl
  set ρ5 := setR ρ4 5 0
  have z6 := zeroReg_spec (w := w) (6 : Fin 26) (ρ5 6) ρ5 pos rfl
  set ρ6 := setR ρ5 6 0
  have h1 : ρ 1 ≤ B := hB 1 (by decide) (by decide)
  have h2 : ρ1 2 ≤ B := by simp only [ρ1, setR_other _ _ (by decide : (2 : Fin 26) ≠ 1)]; exact hB 2 (by decide) (by decide)
  have h3 : ρ2 3 ≤ B := by simp only [ρ2, ρ1, setR_other _ _ (by decide : (3 : Fin 26) ≠ 2), setR_other _ _ (by decide : (3 : Fin 26) ≠ 1)]; exact hB 3 (by decide) (by decide)
  have h4 : ρ3 4 ≤ B := by simp only [ρ3, ρ2, ρ1, setR_other _ _ (by decide : (4 : Fin 26) ≠ 3), setR_other _ _ (by decide : (4 : Fin 26) ≠ 2), setR_other _ _ (by decide : (4 : Fin 26) ≠ 1)]; exact hB 4 (by decide) (by decide)
  have h5 : ρ4 5 ≤ B := by simp only [ρ4, ρ3, ρ2, ρ1, setR_other _ _ (by decide : (5 : Fin 26) ≠ 4), setR_other _ _ (by decide : (5 : Fin 26) ≠ 3), setR_other _ _ (by decide : (5 : Fin 26) ≠ 2), setR_other _ _ (by decide : (5 : Fin 26) ≠ 1)]; exact hB 5 (by decide) (by decide)
  have h6 : ρ5 6 ≤ B := by simp only [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other _ _ (by decide : (6 : Fin 26) ≠ 5), setR_other _ _ (by decide : (6 : Fin 26) ≠ 4), setR_other _ _ (by decide : (6 : Fin 26) ≠ 3), setR_other _ _ (by decide : (6 : Fin 26) ≠ 2), setR_other _ _ (by decide : (6 : Fin 26) ≠ 1)]; exact hB 6 (by decide) (by decide)
  have heq : ρ6 = ρ0 := by
    funext i
    by_cases hlt : i.val = 0
    · have hi0 : i = 0 := Fin.ext hlt
      subst hi0
      simp only [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other _ _ (by decide : (0 : Fin 26) ≠ 6),
        setR_other _ _ (by decide : (0 : Fin 26) ≠ 5), setR_other _ _ (by decide : (0 : Fin 26) ≠ 4),
        setR_other _ _ (by decide : (0 : Fin 26) ≠ 3), setR_other _ _ (by decide : (0 : Fin 26) ≠ 2),
        setR_other _ _ (by decide : (0 : Fin 26) ≠ 1)]
      exact hlo
    · by_cases hge : 7 ≤ i.val
      · simp only [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1,
          setR_other _ _ (fin_ne_of_gt (Nat.lt_of_lt_of_le (by decide : (6 : Fin 26).val < 7) hge)),
          setR_other _ _ (fin_ne_of_gt (Nat.lt_of_lt_of_le (by decide : (5 : Fin 26).val < 7) hge)),
          setR_other _ _ (fin_ne_of_gt (Nat.lt_of_lt_of_le (by decide : (4 : Fin 26).val < 7) hge)),
          setR_other _ _ (fin_ne_of_gt (Nat.lt_of_lt_of_le (by decide : (3 : Fin 26).val < 7) hge)),
          setR_other _ _ (fin_ne_of_gt (Nat.lt_of_lt_of_le (by decide : (2 : Fin 26).val < 7) hge)),
          setR_other _ _ (fin_ne_of_gt (Nat.lt_of_lt_of_le (by decide : (1 : Fin 26).val < 7) hge))]
        rw [hhi i hge, h0 i (by omega)]
      · rw [h0 i (by omega)]
        rcases i with ⟨v, hv⟩; dsimp only at hlt hge
        have : v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_same, setR_other]
  have hseq := runs_seq z1 (runs_seq z2 (runs_seq z3 (runs_seq z4 (runs_seq z5 z6))))
  rw [heq] at hseq
  simpa [zeroTier1] using runs_mono (by omega) hseq

/-! ## 2. Tier-3 state-preserving leaf emitters (`ρ → ρ`, `ZeroFrom 14 ρ`) -/

/-- State-preserving `[AG.x (ρ rT + d)]` reading `rT < 14`. -/
def emitXOff (rT : Fin 26) (d : Nat) : Stmt 25 :=
  .seq (addCopies rT 14 21 1)
  (.seq (addIncs 14 d)
  (.seq (emitQX 14 22 23 24 25)
        zeroTier3))

theorem emitXOff_spec {m : Nat} {w : List OutSym} (rT : Fin 26) (hT : rT.val < 14) (d : Nat)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ) (htm : ρ rT + d < m) :
    Runs w (emitXOff rT d) ρ pos ρ pos (162 * m + 50)
      (encodeQuantumGates (compile m [AG.x (ρ rT + d)])) := by
  have h1 := addCopies_spec (w := w) rT 14 21 (fin_ne_of_lt hT)
    (fin_ne_of_lt (Nat.lt_trans hT (by decide))) (by decide) 1 ρ pos (hz 21 (by decide))
  set ρ1 := setR ρ 14 (ρ 14 + 1 * ρ rT)
  have h2 := addIncs_spec (w := w) (14 : Fin 26) d ρ1 pos
  set ρ2 := setR ρ1 14 (ρ1 14 + d)
  have hρ2_14 : ρ2 14 = ρ rT + d := by simp [ρ2, ρ1, setR_same, hz 14 (by decide)]
  have h3 := emitQX_spec (m := m) (w := w) 14 22 23 24 25
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ2 pos
    (by simp [ρ2, ρ1, setR_other, hz 22 (by decide)])
    (by simp [ρ2, ρ1, setR_other, hz 23 (by decide)])
    (by simp [ρ2, ρ1, setR_other, hz 24 (by decide)])
    (by simp [ρ2, ρ1, setR_other, hz 25 (by decide)])
    ⟨ρ rT + d, htm⟩ hρ2_14
  have h4 := zeroTier3_spec (w := w) ρ ρ2 pos m hz
    (fun i hi => by have h := t3_ne_lt14 i hi; simp [ρ2, ρ1, setR_other, h])
    (fun i hi => by have h := t3_ne_ge22 i hi; simp [ρ2, ρ1, setR_other, h, hz i (by omega)])
    (fun i hi1 hi2 => by
      rcases i with ⟨v, hv⟩; dsimp only at hi1 hi2
      have : v = 14 ∨ v = 15 ∨ v = 16 ∨ v = 17 ∨ v = 18 ∨ v = 19 ∨ v = 20 ∨ v = 21 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · change ρ2 14 ≤ m; rw [hρ2_14]; omega
      · simp [ρ2, ρ1, setR_other, hz 15 (by decide)]
      · simp [ρ2, ρ1, setR_other, hz 16 (by decide)]
      · simp [ρ2, ρ1, setR_other, hz 17 (by decide)]
      · simp [ρ2, ρ1, setR_other, hz 18 (by decide)]
      · simp [ρ2, ρ1, setR_other, hz 19 (by decide)]
      · simp [ρ2, ρ1, setR_other, hz 20 (by decide)]
      · simp [ρ2, ρ1, setR_other, hz 21 (by decide)])
  have hseq := runs_seq h1 (runs_seq h2 (runs_seq h3 h4))
  simp only [List.nil_append, List.append_nil] at hseq
  have hout : encodeQuantumGates (compile m [AG.x (ρ rT + d)]) = encodeQuantumGate (.x ⟨ρ rT + d, htm⟩) := by
    rw [encodeQuantumGates_compile_x htm []]; simp [compile, encodeQuantumGates]
  rw [hout]; exact runs_mono (by omega) hseq

/-- State-preserving `[AG.cx (ρ rC + dC) (ρ rT + dT)]` reading `rC, rT < 14`. -/
def emitCXOff (rC rT : Fin 26) (dC dT : Nat) : Stmt 25 :=
  .seq (addCopies rC 14 21 1)
  (.seq (addIncs 14 dC)
  (.seq (addCopies rT 15 21 1)
  (.seq (addIncs 15 dT)
  (.seq (emitQCNOT 14 15 22 23 24 25)
        zeroTier3))))

theorem emitCXOff_spec {m : Nat} {w : List OutSym} (rC rT : Fin 26)
    (hC : rC.val < 14) (hT : rT.val < 14) (dC dT : Nat)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ)
    (hcm : ρ rC + dC < m) (htm : ρ rT + dT < m) (hne : ρ rC + dC ≠ ρ rT + dT) :
    Runs w (emitCXOff rC rT dC dT) ρ pos ρ pos (276 * m + 70)
      (encodeQuantumGates (compile m [AG.cx (ρ rC + dC) (ρ rT + dT)])) := by
  have h1 := addCopies_spec (w := w) rC 14 21 (fin_ne_of_lt hC)
    (fin_ne_of_lt (Nat.lt_trans hC (by decide))) (by decide) 1 ρ pos (hz 21 (by decide))
  set ρ1 := setR ρ 14 (ρ 14 + 1 * ρ rC)
  have h2 := addIncs_spec (w := w) (14 : Fin 26) dC ρ1 pos
  set ρ2 := setR ρ1 14 (ρ1 14 + dC)
  have hρ2T : ρ2 rT = ρ rT := by simp only [ρ2, ρ1]; repeat rw [setR_other_of_lt14 _ _ _ (by decide) rT hT]
  have h3 := addCopies_spec (w := w) rT 15 21 (fin_ne_of_lt (Nat.lt_trans hT (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hT (by decide))) (by decide) 1 ρ2 pos
    (by simp [ρ2, ρ1, setR_other, hz 21 (by decide)])
  set ρ3 := setR ρ2 15 (ρ2 15 + 1 * ρ2 rT)
  have h4 := addIncs_spec (w := w) (15 : Fin 26) dT ρ3 pos
  set ρ4 := setR ρ3 15 (ρ3 15 + dT)
  have hρ4_14 : ρ4 14 = ρ rC + dC := by simp [ρ4, ρ3, ρ2, ρ1, setR_other, setR_same, hz 14 (by decide)]
  have hρ4_15 : ρ4 15 = ρ rT + dT := by simp only [ρ4, ρ3, setR_same, hρ2T]; simp [ρ2, ρ1, setR_other, hz 15 (by decide)]
  have h5 := emitQCNOT_spec (m := m) (w := w) 14 15 22 23 24 25
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ4 pos
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 22 (by decide)])
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 23 (by decide)])
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 24 (by decide)])
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 25 (by decide)])
    ⟨ρ rC + dC, hcm⟩ ⟨ρ rT + dT, htm⟩ (by intro h; exact hne (congrArg Fin.val h)) hρ4_14 hρ4_15
  have h6 := zeroTier3_spec (w := w) ρ ρ4 pos m hz
    (fun i hi => by have h := t3_ne_lt14 i hi; simp [ρ4, ρ3, ρ2, ρ1, setR_other, h])
    (fun i hi => by have h := t3_ne_ge22 i hi; simp [ρ4, ρ3, ρ2, ρ1, setR_other, h, hz i (by omega)])
    (fun i hi1 hi2 => by
      rcases i with ⟨v, hv⟩; dsimp only at hi1 hi2
      have : v = 14 ∨ v = 15 ∨ v = 16 ∨ v = 17 ∨ v = 18 ∨ v = 19 ∨ v = 20 ∨ v = 21 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · change ρ4 14 ≤ m; rw [hρ4_14]; omega
      · change ρ4 15 ≤ m; rw [hρ4_15]; omega
      · simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 16 (by decide)]
      · simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 17 (by decide)]
      · simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 18 (by decide)]
      · simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 19 (by decide)]
      · simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 20 (by decide)]
      · simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 21 (by decide)])
  have hseq := runs_seq h1 (runs_seq h2 (runs_seq h3 (runs_seq h4 (runs_seq h5 h6))))
  simp only [List.nil_append, List.append_nil] at hseq
  rw [hρ2T] at hseq
  have hout : encodeQuantumGates (compile m [AG.cx (ρ rC + dC) (ρ rT + dT)]) = encodeQuantumGate (.cnot ⟨ρ rC + dC, hcm⟩ ⟨ρ rT + dT, htm⟩ (by intro h; exact hne (congrArg Fin.val h))) := by
    rw [encodeQuantumGates_compile_cx hcm htm hne []]; simp [compile, encodeQuantumGates]
  rw [hout]; exact runs_mono (by omega) hseq

/-- State-preserving `[AG.ccx (ρ rC1 + d1) (ρ rC2 + d2) (ρ rT + dT)]` reading `rC1, rC2, rT < 14`. -/
def emitCCXOff (rC1 rC2 rT : Fin 26) (d1 d2 dT : Nat) : Stmt 25 :=
  .seq (addCopies rC1 14 21 1)
  (.seq (addIncs 14 d1)
  (.seq (addCopies rC2 15 21 1)
  (.seq (addIncs 15 d2)
  (.seq (addCopies rT 16 21 1)
  (.seq (addIncs 16 dT)
  (.seq (emitQToffoli 14 15 16 22 23 24 25)
        zeroTier3))))))

theorem emitCCXOff_spec {m : Nat} {w : List OutSym} (rC1 rC2 rT : Fin 26)
    (h1 : rC1.val < 14) (h2 : rC2.val < 14) (hT : rT.val < 14) (d1 d2 dT : Nat)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ)
    (hm1 : ρ rC1 + d1 < m) (hm2 : ρ rC2 + d2 < m) (hmt : ρ rT + dT < m)
    (hn1 : ρ rC1 + d1 ≠ ρ rT + dT) (hn2 : ρ rC2 + d2 ≠ ρ rT + dT) :
    Runs w (emitCCXOff rC1 rC2 rT d1 d2 dT) ρ pos ρ pos (390 * m + 90)
      (encodeQuantumGates (compile m [AG.ccx (ρ rC1 + d1) (ρ rC2 + d2) (ρ rT + dT)])) := by
  have s1 := addCopies_spec (w := w) rC1 14 21 (fin_ne_of_lt h1)
    (fin_ne_of_lt (Nat.lt_trans h1 (by decide))) (by decide) 1 ρ pos (hz 21 (by decide))
  set ρ1 := setR ρ 14 (ρ 14 + 1 * ρ rC1)
  have s2 := addIncs_spec (w := w) (14 : Fin 26) d1 ρ1 pos
  set ρ2 := setR ρ1 14 (ρ1 14 + d1)
  have hρ2C2 : ρ2 rC2 = ρ rC2 := by simp only [ρ2, ρ1]; repeat rw [setR_other_of_lt14 _ _ _ (by decide) rC2 h2]
  have s3 := addCopies_spec (w := w) rC2 15 21 (fin_ne_of_lt (Nat.lt_trans h2 (by decide)))
    (fin_ne_of_lt (Nat.lt_trans h2 (by decide))) (by decide) 1 ρ2 pos
    (by simp [ρ2, ρ1, setR_other, hz 21 (by decide)])
  set ρ3 := setR ρ2 15 (ρ2 15 + 1 * ρ2 rC2)
  have s4 := addIncs_spec (w := w) (15 : Fin 26) d2 ρ3 pos
  set ρ4 := setR ρ3 15 (ρ3 15 + d2)
  have hρ4T : ρ4 rT = ρ rT := by simp only [ρ4, ρ3, ρ2, ρ1]; repeat rw [setR_other_of_lt14 _ _ _ (by decide) rT hT]
  have s5 := addCopies_spec (w := w) rT 16 21 (fin_ne_of_lt (Nat.lt_trans hT (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hT (by decide))) (by decide) 1 ρ4 pos
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 21 (by decide)])
  set ρ5 := setR ρ4 16 (ρ4 16 + 1 * ρ4 rT)
  have s6 := addIncs_spec (w := w) (16 : Fin 26) dT ρ5 pos
  set ρ6 := setR ρ5 16 (ρ5 16 + dT)
  have hρ6_14 : ρ6 14 = ρ rC1 + d1 := by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, setR_same, hz 14 (by decide)]
  have hρ6_15 : ρ6 15 = ρ rC2 + d2 := by simp only [ρ6, ρ5, setR_other _ _ (by decide : (15 : Fin 26) ≠ 16)]; simp only [ρ4, ρ3, setR_same, hρ2C2]; simp [ρ2, ρ1, setR_other, hz 15 (by decide)]
  have hρ6_16 : ρ6 16 = ρ rT + dT := by simp only [ρ6, ρ5, setR_same, hρ4T]; simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 16 (by decide)]
  have s7 := emitQToffoli_spec (m := m) (w := w) 14 15 16 22 23 24 25
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    ρ6 pos
    (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 22 (by decide)])
    (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 23 (by decide)])
    (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 24 (by decide)])
    (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 25 (by decide)])
    ⟨ρ rC1 + d1, hm1⟩ ⟨ρ rC2 + d2, hm2⟩ ⟨ρ rT + dT, hmt⟩
    (by intro h; exact hn1 (congrArg Fin.val h))
    (by intro h; exact hn2 (congrArg Fin.val h))
    hρ6_14 hρ6_15 hρ6_16
  have s8 := zeroTier3_spec (w := w) ρ ρ6 pos m hz
    (fun i hi => by have h := t3_ne_lt14 i hi; simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h])
    (fun i hi => by have h := t3_ne_ge22 i hi; simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h, hz i (by omega)])
    (fun i hi1 hi2 => by
      rcases i with ⟨v, hv⟩; dsimp only at hi1 hi2
      have : v = 14 ∨ v = 15 ∨ v = 16 ∨ v = 17 ∨ v = 18 ∨ v = 19 ∨ v = 20 ∨ v = 21 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · change ρ6 14 ≤ m; rw [hρ6_14]; omega
      · change ρ6 15 ≤ m; rw [hρ6_15]; omega
      · change ρ6 16 ≤ m; rw [hρ6_16]; omega
      · simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 17 (by decide)]
      · simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 18 (by decide)]
      · simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 19 (by decide)]
      · simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 20 (by decide)]
      · simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 21 (by decide)])
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6 (runs_seq s7 s8))))))
  simp only [List.nil_append, List.append_nil] at hseq
  rw [hρ2C2, hρ4T] at hseq
  have hout : encodeQuantumGates (compile m [AG.ccx (ρ rC1 + d1) (ρ rC2 + d2) (ρ rT + dT)]) = encodeQuantumGate (.toffoli ⟨ρ rC1 + d1, hm1⟩ ⟨ρ rC2 + d2, hm2⟩ ⟨ρ rT + dT, hmt⟩ (by intro h; exact hn1 (congrArg Fin.val h)) (by intro h; exact hn2 (congrArg Fin.val h))) := by
    rw [encodeQuantumGates_compile_ccx hm1 hm2 hmt hn1 hn2 []]; simp [compile, encodeQuantumGates]
  rw [hout]; exact runs_mono (by omega) hseq

/-- State-preserving `copyG s d cnt` reading `(rS, rD, rCnt)` from registers `< 14`. -/
def emitCopyAt (rS rD rCnt : Fin 26) : Stmt 25 :=
  .seq (addCopies rS 14 21 1)
  (.seq (addCopies rD 15 21 1)
  (.seq (addCopies rCnt 16 21 1)
  (.seq (emitCopyG 16 14 15 22 23 24 25)
        zeroTier3)))

theorem emitCopyAt_spec {m : Nat} {w : List OutSym} (rS rD rCnt : Fin 26)
    (hS : rS.val < 14) (hD : rD.val < 14) (hC : rCnt.val < 14)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ)
    (hsm : ρ rS + ρ rCnt ≤ m) (hdm : ρ rD + ρ rCnt ≤ m) (hsd : ρ rS ≠ ρ rD) :
    Runs w (emitCopyAt rS rD rCnt) ρ pos ρ pos
      (ρ rCnt * (192 * m + 27) + 96 * m + 60)
      (encodeQuantumGates (compile m (copyG (ρ rS) (ρ rD) (ρ rCnt)))) := by
  have h1 := addCopies_spec (w := w) rS 14 21 (fin_ne_of_lt hS)
    (fin_ne_of_lt (Nat.lt_trans hS (by decide))) (by decide) 1 ρ pos (hz 21 (by decide))
  set ρ1 := setR ρ 14 (ρ 14 + 1 * ρ rS)
  have hρ1D : ρ1 rD = ρ rD := by simp only [ρ1]; repeat rw [setR_other_of_lt14 _ _ _ (by decide) rD hD]
  have h2 := addCopies_spec (w := w) rD 15 21 (fin_ne_of_lt (Nat.lt_trans hD (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hD (by decide))) (by decide) 1 ρ1 pos
    (by simp [ρ1, setR_other, hz 21 (by decide)])
  set ρ2 := setR ρ1 15 (ρ1 15 + 1 * ρ1 rD)
  have hρ2C : ρ2 rCnt = ρ rCnt := by simp only [ρ2, ρ1]; repeat rw [setR_other_of_lt14 _ _ _ (by decide) rCnt hC]
  have h3 := addCopies_spec (w := w) rCnt 16 21 (fin_ne_of_lt (Nat.lt_trans hC (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hC (by decide))) (by decide) 1 ρ2 pos
    (by simp [ρ2, ρ1, setR_other, hz 21 (by decide)])
  set ρ3 := setR ρ2 16 (ρ2 16 + 1 * ρ2 rCnt)
  have hρ3_14 : ρ3 14 = ρ rS := by simp [ρ3, ρ2, ρ1, setR_other, setR_same, hz 14 (by decide)]
  have hρ3_15 : ρ3 15 = ρ rD := by simp only [ρ3, setR_other _ _ (by decide : (15 : Fin 26) ≠ 16)]; simp only [ρ2, setR_same, hρ1D]; simp [ρ1, setR_other, hz 15 (by decide)]
  have hρ3_16 : ρ3 16 = ρ rCnt := by simp only [ρ3, setR_same, hρ2C]; simp [ρ2, ρ1, setR_other, hz 16 (by decide)]
  have h4 := emitCopyG_spec (m := m) (w := w) 16 14 15 22 23 24 25
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ρ rCnt) (ρ rS) (ρ rD) hsm hdm hsd ρ3 pos hρ3_16 hρ3_14 hρ3_15
    (by simp [ρ3, ρ2, ρ1, setR_other, hz 22 (by decide)])
    (by simp [ρ3, ρ2, ρ1, setR_other, hz 23 (by decide)])
    (by simp [ρ3, ρ2, ρ1, setR_other, hz 24 (by decide)])
    (by simp [ρ3, ρ2, ρ1, setR_other, hz 25 (by decide)])
  set ρ4 := setR (setR (setR ρ3 14 (ρ rS + ρ rCnt)) 15 (ρ rD + ρ rCnt)) 16 0
  have h5 := zeroTier3_spec (w := w) ρ ρ4 pos m hz
    (fun i hi => by have h := t3_ne_lt14 i hi; simp [ρ4, ρ3, ρ2, ρ1, setR_other, h])
    (fun i hi => by have h := t3_ne_ge22 i hi; simp [ρ4, ρ3, ρ2, ρ1, setR_other, h, hz i (by omega)])
    (fun i hi1 hi2 => by
      rcases i with ⟨v, hv⟩; dsimp only at hi1 hi2
      have : v = 14 ∨ v = 15 ∨ v = 16 ∨ v = 17 ∨ v = 18 ∨ v = 19 ∨ v = 20 ∨ v = 21 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [ρ4, setR_same, setR_other]; omega
      · simp [ρ4, setR_same, setR_other]; omega
      · simp [ρ4, setR_same]
      · simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 17 (by decide)]
      · simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 18 (by decide)]
      · simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 19 (by decide)]
      · simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 20 (by decide)]
      · simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 21 (by decide)])
  have hseq := runs_seq h1 (runs_seq h2 (runs_seq h3 (runs_seq h4 h5)))
  simp only [List.nil_append, List.append_nil] at hseq
  rw [hρ1D, hρ2C] at hseq
  have hmul : ρ rCnt * (96 * (ρ rS + ρ rCnt) + 96 * (ρ rD + ρ rCnt) + 27) ≤
      ρ rCnt * (192 * m + 27) := Nat.mul_le_mul_left _ (by omega)
  exact runs_mono (by omega) hseq

/-- State-preserving `(copyG s d cnt).reverse` reading `(rS, rD, rCnt)` from registers `< 14`. -/
def emitCopyRevAt (rS rD rCnt : Fin 26) : Stmt 25 :=
  .seq (addCopies rS 14 21 1)
  (.seq (addCopies rCnt 14 21 1)
  (.seq (addCopies rD 15 21 1)
  (.seq (addCopies rCnt 15 21 1)
  (.seq (addCopies rCnt 16 21 1)
  (.seq (emitCopyGRev 16 14 15 22 23 24 25)
        zeroTier3)))))

theorem emitCopyRevAt_spec {m : Nat} {w : List OutSym} (rS rD rCnt : Fin 26)
    (hS : rS.val < 14) (hD : rD.val < 14) (hC : rCnt.val < 14)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ)
    (hsm : ρ rS + ρ rCnt ≤ m) (hdm : ρ rD + ρ rCnt ≤ m) (hsd : ρ rS ≠ ρ rD) :
    Runs w (emitCopyRevAt rS rD rCnt) ρ pos ρ pos
      (ρ rCnt * (192 * m + 40) + 128 * m + 80)
      (encodeQuantumGates (compile m (copyG (ρ rS) (ρ rD) (ρ rCnt)).reverse)) := by
  have h1 := addCopies_spec (w := w) rS 14 21 (fin_ne_of_lt hS)
    (fin_ne_of_lt (Nat.lt_trans hS (by decide))) (by decide) 1 ρ pos (hz 21 (by decide))
  set ρ1 := setR ρ 14 (ρ 14 + 1 * ρ rS)
  have hρ1C : ρ1 rCnt = ρ rCnt := by simp only [ρ1]; repeat rw [setR_other_of_lt14 _ _ _ (by decide) rCnt hC]
  have h2 := addCopies_spec (w := w) rCnt 14 21 (fin_ne_of_lt hC)
    (fin_ne_of_lt (Nat.lt_trans hC (by decide))) (by decide) 1 ρ1 pos
    (by simp [ρ1, setR_other, hz 21 (by decide)])
  set ρ2 := setR ρ1 14 (ρ1 14 + 1 * ρ1 rCnt)
  have hρ2D : ρ2 rD = ρ rD := by simp only [ρ2, ρ1]; repeat rw [setR_other_of_lt14 _ _ _ (by decide) rD hD]
  have h3 := addCopies_spec (w := w) rD 15 21 (fin_ne_of_lt (Nat.lt_trans hD (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hD (by decide))) (by decide) 1 ρ2 pos
    (by simp [ρ2, ρ1, setR_other, hz 21 (by decide)])
  set ρ3 := setR ρ2 15 (ρ2 15 + 1 * ρ2 rD)
  have hρ3C : ρ3 rCnt = ρ rCnt := by simp only [ρ3, ρ2, ρ1]; repeat rw [setR_other_of_lt14 _ _ _ (by decide) rCnt hC]
  have h4 := addCopies_spec (w := w) rCnt 15 21 (fin_ne_of_lt (Nat.lt_trans hC (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hC (by decide))) (by decide) 1 ρ3 pos
    (by simp [ρ3, ρ2, ρ1, setR_other, hz 21 (by decide)])
  set ρ4 := setR ρ3 15 (ρ3 15 + 1 * ρ3 rCnt)
  have hρ4C : ρ4 rCnt = ρ rCnt := by simp only [ρ4, ρ3, ρ2, ρ1]; repeat rw [setR_other_of_lt14 _ _ _ (by decide) rCnt hC]
  have h5 := addCopies_spec (w := w) rCnt 16 21 (fin_ne_of_lt (Nat.lt_trans hC (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hC (by decide))) (by decide) 1 ρ4 pos
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 21 (by decide)])
  set ρ5 := setR ρ4 16 (ρ4 16 + 1 * ρ4 rCnt)
  have hρ5_14 : ρ5 14 = ρ rS + ρ rCnt := by
    simp only [ρ5, ρ4, ρ3, setR_other _ _ (by decide : (14 : Fin 26) ≠ 16), setR_other _ _ (by decide : (14 : Fin 26) ≠ 15)]
    simp only [ρ2, setR_same, hρ1C]; simp [ρ1, setR_same, hz 14 (by decide)]
  have hρ5_15 : ρ5 15 = ρ rD + ρ rCnt := by
    simp only [ρ5, setR_other _ _ (by decide : (15 : Fin 26) ≠ 16)]
    simp only [ρ4, setR_same, hρ3C]; simp only [ρ3, setR_same, hρ2D]; simp [ρ2, ρ1, setR_other, hz 15 (by decide)]
  have hρ5_16 : ρ5 16 = ρ rCnt := by
    simp only [ρ5, setR_same, hρ4C]; simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 16 (by decide)]
  have h6 := emitCopyGRev_spec (m := m) (w := w) 16 14 15 22 23 24 25
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ρ rCnt) (ρ rS) (ρ rD) hsm hdm hsd ρ5 pos hρ5_16 hρ5_14 hρ5_15
    (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 22 (by decide)])
    (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 23 (by decide)])
    (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 24 (by decide)])
    (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 25 (by decide)])
  set ρ6 := setR (setR (setR ρ5 16 0) 14 (ρ rS)) 15 (ρ rD)
  have h7 := zeroTier3_spec (w := w) ρ ρ6 pos m hz
    (fun i hi => by have h := t3_ne_lt14 i hi; simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h])
    (fun i hi => by have h := t3_ne_ge22 i hi; simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h, hz i (by omega)])
    (fun i hi1 hi2 => by
      rcases i with ⟨v, hv⟩; dsimp only at hi1 hi2
      have : v = 14 ∨ v = 15 ∨ v = 16 ∨ v = 17 ∨ v = 18 ∨ v = 19 ∨ v = 20 ∨ v = 21 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [ρ6, setR_same, setR_other]; omega
      · simp [ρ6, setR_same]; omega
      · simp [ρ6, setR_same, setR_other]
      · simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 17 (by decide)]
      · simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 18 (by decide)]
      · simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 19 (by decide)]
      · simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 20 (by decide)]
      · simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 21 (by decide)])
  have hseq := runs_seq h1 (runs_seq h2 (runs_seq h3 (runs_seq h4 (runs_seq h5 (runs_seq h6 h7)))))
  simp only [List.nil_append, List.append_nil] at hseq
  rw [hρ1C, hρ2D, hρ3C, hρ4C] at hseq
  have hmul : ρ rCnt * (96 * (ρ rS + ρ rCnt) + 96 * (ρ rD + ρ rCnt) + 40) ≤
      ρ rCnt * (192 * m + 40) := Nat.mul_le_mul_left _ (by omega)
  exact runs_mono (by omega) hseq

/-- State-preserving `notG d cnt` reading `(rD, rCnt)` from registers `< 14`. -/
def emitNotAt (rD rCnt : Fin 26) : Stmt 25 :=
  .seq (addCopies rD 14 21 1)
  (.seq (addCopies rCnt 15 21 1)
  (.seq (emitNotG 15 14 22 23 24 25)
        zeroTier3))

theorem emitNotAt_spec {m : Nat} {w : List OutSym} (rD rCnt : Fin 26)
    (hD : rD.val < 14) (hC : rCnt.val < 14)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ) (hdm : ρ rD + ρ rCnt ≤ m) :
    Runs w (emitNotAt rD rCnt) ρ pos ρ pos
      (ρ rCnt * (96 * m + 17) + 80 * m + 50)
      (encodeQuantumGates (compile m (notG (ρ rD) (ρ rCnt)))) := by
  have h1 := addCopies_spec (w := w) rD 14 21 (fin_ne_of_lt hD)
    (fin_ne_of_lt (Nat.lt_trans hD (by decide))) (by decide) 1 ρ pos (hz 21 (by decide))
  set ρ1 := setR ρ 14 (ρ 14 + 1 * ρ rD)
  have hρ1C : ρ1 rCnt = ρ rCnt := by simp only [ρ1]; repeat rw [setR_other_of_lt14 _ _ _ (by decide) rCnt hC]
  have h2 := addCopies_spec (w := w) rCnt 15 21 (fin_ne_of_lt (Nat.lt_trans hC (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hC (by decide))) (by decide) 1 ρ1 pos
    (by simp [ρ1, setR_other, hz 21 (by decide)])
  set ρ2 := setR ρ1 15 (ρ1 15 + 1 * ρ1 rCnt)
  have hρ2_14 : ρ2 14 = ρ rD := by simp [ρ2, ρ1, setR_other, setR_same, hz 14 (by decide)]
  have hρ2_15 : ρ2 15 = ρ rCnt := by simp only [ρ2, setR_same, hρ1C]; simp [ρ1, setR_other, hz 15 (by decide)]
  have h3 := emitNotG_spec (m := m) (w := w) 15 14 22 23 24 25
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (ρ rCnt) (ρ rD) hdm ρ2 pos hρ2_15 hρ2_14
    (by simp [ρ2, ρ1, setR_other, hz 22 (by decide)])
    (by simp [ρ2, ρ1, setR_other, hz 23 (by decide)])
    (by simp [ρ2, ρ1, setR_other, hz 24 (by decide)])
    (by simp [ρ2, ρ1, setR_other, hz 25 (by decide)])
  set ρ3 := setR (setR ρ2 14 (ρ rD + ρ rCnt)) 15 0
  have h4 := zeroTier3_spec (w := w) ρ ρ3 pos m hz
    (fun i hi => by have h := t3_ne_lt14 i hi; simp [ρ3, ρ2, ρ1, setR_other, h])
    (fun i hi => by have h := t3_ne_ge22 i hi; simp [ρ3, ρ2, ρ1, setR_other, h, hz i (by omega)])
    (fun i hi1 hi2 => by
      rcases i with ⟨v, hv⟩; dsimp only at hi1 hi2
      have : v = 14 ∨ v = 15 ∨ v = 16 ∨ v = 17 ∨ v = 18 ∨ v = 19 ∨ v = 20 ∨ v = 21 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [ρ3, setR_same, setR_other]; omega
      · simp [ρ3, setR_same]
      · simp [ρ3, ρ2, ρ1, setR_other, hz 16 (by decide)]
      · simp [ρ3, ρ2, ρ1, setR_other, hz 17 (by decide)]
      · simp [ρ3, ρ2, ρ1, setR_other, hz 18 (by decide)]
      · simp [ρ3, ρ2, ρ1, setR_other, hz 19 (by decide)]
      · simp [ρ3, ρ2, ρ1, setR_other, hz 20 (by decide)]
      · simp [ρ3, ρ2, ρ1, setR_other, hz 21 (by decide)])
  have hseq := runs_seq h1 (runs_seq h2 (runs_seq h3 h4))
  simp only [List.nil_append, List.append_nil] at hseq
  rw [hρ1C] at hseq
  have hmul : ρ rCnt * (96 * (ρ rD + ρ rCnt) + 17) ≤ ρ rCnt * (96 * m + 17) :=
    Nat.mul_le_mul_left _ (by omega)
  exact runs_mono (by omega) hseq

/-- State-preserving `(notG d cnt).reverse` reading `(rD, rCnt)` from registers `< 14`. -/
def emitNotRevAt (rD rCnt : Fin 26) : Stmt 25 :=
  .seq (addCopies rD 14 21 1)
  (.seq (addCopies rCnt 14 21 1)
  (.seq (addCopies rCnt 15 21 1)
  (.seq (emitNotGRev 15 14 22 23 24 25)
        zeroTier3)))

theorem emitNotRevAt_spec {m : Nat} {w : List OutSym} (rD rCnt : Fin 26)
    (hD : rD.val < 14) (hC : rCnt.val < 14)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ) (hdm : ρ rD + ρ rCnt ≤ m) :
    Runs w (emitNotRevAt rD rCnt) ρ pos ρ pos
      (ρ rCnt * (96 * m + 30) + 96 * m + 60)
      (encodeQuantumGates (compile m (notG (ρ rD) (ρ rCnt)).reverse)) := by
  have h1 := addCopies_spec (w := w) rD 14 21 (fin_ne_of_lt hD)
    (fin_ne_of_lt (Nat.lt_trans hD (by decide))) (by decide) 1 ρ pos (hz 21 (by decide))
  set ρ1 := setR ρ 14 (ρ 14 + 1 * ρ rD)
  have hρ1C : ρ1 rCnt = ρ rCnt := by simp only [ρ1]; repeat rw [setR_other_of_lt14 _ _ _ (by decide) rCnt hC]
  have h2 := addCopies_spec (w := w) rCnt 14 21 (fin_ne_of_lt hC)
    (fin_ne_of_lt (Nat.lt_trans hC (by decide))) (by decide) 1 ρ1 pos
    (by simp [ρ1, setR_other, hz 21 (by decide)])
  set ρ2 := setR ρ1 14 (ρ1 14 + 1 * ρ1 rCnt)
  have hρ2C : ρ2 rCnt = ρ rCnt := by simp only [ρ2, ρ1]; repeat rw [setR_other_of_lt14 _ _ _ (by decide) rCnt hC]
  have h3 := addCopies_spec (w := w) rCnt 15 21 (fin_ne_of_lt (Nat.lt_trans hC (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hC (by decide))) (by decide) 1 ρ2 pos
    (by simp [ρ2, ρ1, setR_other, hz 21 (by decide)])
  set ρ3 := setR ρ2 15 (ρ2 15 + 1 * ρ2 rCnt)
  have hρ3_14 : ρ3 14 = ρ rD + ρ rCnt := by
    simp only [ρ3, setR_other _ _ (by decide : (14 : Fin 26) ≠ 15)]
    simp only [ρ2, setR_same, hρ1C]; simp [ρ1, setR_same, hz 14 (by decide)]
  have hρ3_15 : ρ3 15 = ρ rCnt := by
    simp only [ρ3, setR_same, hρ2C]; simp [ρ2, ρ1, setR_other, hz 15 (by decide)]
  have h4 := emitNotGRev_spec (m := m) (w := w) 15 14 22 23 24 25
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (ρ rCnt) (ρ rD) hdm ρ3 pos hρ3_15 hρ3_14
    (by simp [ρ3, ρ2, ρ1, setR_other, hz 22 (by decide)])
    (by simp [ρ3, ρ2, ρ1, setR_other, hz 23 (by decide)])
    (by simp [ρ3, ρ2, ρ1, setR_other, hz 24 (by decide)])
    (by simp [ρ3, ρ2, ρ1, setR_other, hz 25 (by decide)])
  set ρ4 := setR (setR ρ3 15 0) 14 (ρ rD)
  have h5 := zeroTier3_spec (w := w) ρ ρ4 pos m hz
    (fun i hi => by have h := t3_ne_lt14 i hi; simp [ρ4, ρ3, ρ2, ρ1, setR_other, h])
    (fun i hi => by have h := t3_ne_ge22 i hi; simp [ρ4, ρ3, ρ2, ρ1, setR_other, h, hz i (by omega)])
    (fun i hi1 hi2 => by
      rcases i with ⟨v, hv⟩; dsimp only at hi1 hi2
      have : v = 14 ∨ v = 15 ∨ v = 16 ∨ v = 17 ∨ v = 18 ∨ v = 19 ∨ v = 20 ∨ v = 21 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [ρ4, setR_same]; omega
      · simp [ρ4, setR_same, setR_other]
      · simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 16 (by decide)]
      · simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 17 (by decide)]
      · simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 18 (by decide)]
      · simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 19 (by decide)]
      · simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 20 (by decide)]
      · simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 21 (by decide)])
  have hseq := runs_seq h1 (runs_seq h2 (runs_seq h3 (runs_seq h4 h5)))
  simp only [List.nil_append, List.append_nil] at hseq
  rw [hρ1C, hρ2C] at hseq
  have hmul : ρ rCnt * (96 * (ρ rD + ρ rCnt) + 30) ≤ ρ rCnt * (96 * m + 30) :=
    Nat.mul_le_mul_left _ (by omega)
  exact runs_mono (by omega) hseq

/-- State-preserving `ccopyG qW s d cnt` reading `(rQ, rS, rD, rCnt)` from registers `< 14`. -/
def emitCCopyAt (rQ rS rD rCnt : Fin 26) : Stmt 25 :=
  .seq (addCopies rQ 14 21 1)
  (.seq (addCopies rS 15 21 1)
  (.seq (addCopies rD 16 21 1)
  (.seq (addCopies rCnt 17 21 1)
  (.seq (emitCCopyG 17 14 15 16 22 23 24 25)
        zeroTier3))))

theorem emitCCopyAt_spec {m : Nat} {w : List OutSym} (rQ rS rD rCnt : Fin 26)
    (hQ : rQ.val < 14) (hS : rS.val < 14) (hD : rD.val < 14) (hC : rCnt.val < 14)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ)
    (hqm : ρ rQ < m) (hsm : ρ rS + ρ rCnt ≤ m) (hdm : ρ rD + ρ rCnt ≤ m)
    (hqd : ρ rQ < ρ rD ∨ ρ rD + ρ rCnt ≤ ρ rQ) (hsd : ρ rS ≠ ρ rD) :
    Runs w (emitCCopyAt rQ rS rD rCnt) ρ pos ρ pos
      (ρ rCnt * (288 * m + 36) + 112 * m + 70)
      (encodeQuantumGates (compile m (ccopyG (ρ rQ) (ρ rS) (ρ rD) (ρ rCnt)))) := by
  have h1 := addCopies_spec (w := w) rQ 14 21 (fin_ne_of_lt hQ)
    (fin_ne_of_lt (Nat.lt_trans hQ (by decide))) (by decide) 1 ρ pos (hz 21 (by decide))
  set ρ1 := setR ρ 14 (ρ 14 + 1 * ρ rQ)
  have hρ1S : ρ1 rS = ρ rS := by simp only [ρ1]; repeat rw [setR_other_of_lt14 _ _ _ (by decide) rS hS]
  have h2 := addCopies_spec (w := w) rS 15 21 (fin_ne_of_lt (Nat.lt_trans hS (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hS (by decide))) (by decide) 1 ρ1 pos
    (by simp [ρ1, setR_other, hz 21 (by decide)])
  set ρ2 := setR ρ1 15 (ρ1 15 + 1 * ρ1 rS)
  have hρ2D : ρ2 rD = ρ rD := by simp only [ρ2, ρ1]; repeat rw [setR_other_of_lt14 _ _ _ (by decide) rD hD]
  have h3 := addCopies_spec (w := w) rD 16 21 (fin_ne_of_lt (Nat.lt_trans hD (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hD (by decide))) (by decide) 1 ρ2 pos
    (by simp [ρ2, ρ1, setR_other, hz 21 (by decide)])
  set ρ3 := setR ρ2 16 (ρ2 16 + 1 * ρ2 rD)
  have hρ3C : ρ3 rCnt = ρ rCnt := by simp only [ρ3, ρ2, ρ1]; repeat rw [setR_other_of_lt14 _ _ _ (by decide) rCnt hC]
  have h4 := addCopies_spec (w := w) rCnt 17 21 (fin_ne_of_lt (Nat.lt_trans hC (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hC (by decide))) (by decide) 1 ρ3 pos
    (by simp [ρ3, ρ2, ρ1, setR_other, hz 21 (by decide)])
  set ρ4 := setR ρ3 17 (ρ3 17 + 1 * ρ3 rCnt)
  have hρ4_14 : ρ4 14 = ρ rQ := by simp [ρ4, ρ3, ρ2, ρ1, setR_other, setR_same, hz 14 (by decide)]
  have hρ4_15 : ρ4 15 = ρ rS := by simp only [ρ4, ρ3, setR_other _ _ (by decide : (15 : Fin 26) ≠ 17), setR_other _ _ (by decide : (15 : Fin 26) ≠ 16)]; simp only [ρ2, setR_same, hρ1S]; simp [ρ1, setR_other, hz 15 (by decide)]
  have hρ4_16 : ρ4 16 = ρ rD := by simp only [ρ4, setR_other _ _ (by decide : (16 : Fin 26) ≠ 17)]; simp only [ρ3, setR_same, hρ2D]; simp [ρ2, ρ1, setR_other, hz 16 (by decide)]
  have hρ4_17 : ρ4 17 = ρ rCnt := by simp only [ρ4, setR_same, hρ3C]; simp [ρ3, ρ2, ρ1, setR_other, hz 17 (by decide)]
  have h5 := emitCCopyG_spec (m := m) (w := w) 17 14 15 16 22 23 24 25
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (ρ rCnt) (ρ rQ) (ρ rS) (ρ rD) hqm hsm hdm hqd hsd ρ4 pos hρ4_17 hρ4_14 hρ4_15 hρ4_16
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 22 (by decide)])
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 23 (by decide)])
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 24 (by decide)])
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 25 (by decide)])
  set ρ5 := setR (setR (setR ρ4 15 (ρ rS + ρ rCnt)) 16 (ρ rD + ρ rCnt)) 17 0
  have h6 := zeroTier3_spec (w := w) ρ ρ5 pos m hz
    (fun i hi => by have h := t3_ne_lt14 i hi; simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h])
    (fun i hi => by have h := t3_ne_ge22 i hi; simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h, hz i (by omega)])
    (fun i hi1 hi2 => by
      rcases i with ⟨v, hv⟩; dsimp only at hi1 hi2
      have : v = 14 ∨ v = 15 ∨ v = 16 ∨ v = 17 ∨ v = 18 ∨ v = 19 ∨ v = 20 ∨ v = 21 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [ρ5, setR_other, hρ4_14]; omega
      · simp [ρ5, setR_same, setR_other]; omega
      · simp [ρ5, setR_same, setR_other]; omega
      · simp [ρ5, setR_same]
      · simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 18 (by decide)]
      · simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 19 (by decide)]
      · simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 20 (by decide)]
      · simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 21 (by decide)])
  have hseq := runs_seq h1 (runs_seq h2 (runs_seq h3 (runs_seq h4 (runs_seq h5 h6))))
  simp only [List.nil_append, List.append_nil] at hseq
  rw [hρ1S, hρ2D, hρ3C] at hseq
  have hmul : ρ rCnt * (96 * ρ rQ + 96 * (ρ rS + ρ rCnt) + 96 * (ρ rD + ρ rCnt) + 36) ≤
      ρ rCnt * (288 * m + 36) := Nat.mul_le_mul_left _ (by omega)
  exact runs_mono (by omega) hseq

/-- State-preserving `(ccopyG qW s d cnt).reverse` reading `(rQ, rS, rD, rCnt)` from registers `< 14`. -/
def emitCCopyRevAt (rQ rS rD rCnt : Fin 26) : Stmt 25 :=
  .seq (addCopies rQ 14 21 1)
  (.seq (addCopies rS 15 21 1)
  (.seq (addCopies rCnt 15 21 1)
  (.seq (addCopies rD 16 21 1)
  (.seq (addCopies rCnt 16 21 1)
  (.seq (addCopies rCnt 17 21 1)
  (.seq (emitCCopyGRev 17 14 15 16 22 23 24 25)
        zeroTier3))))))

theorem emitCCopyRevAt_spec {m : Nat} {w : List OutSym} (rQ rS rD rCnt : Fin 26)
    (hQ : rQ.val < 14) (hS : rS.val < 14) (hD : rD.val < 14) (hC : rCnt.val < 14)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ)
    (hqm : ρ rQ < m) (hsm : ρ rS + ρ rCnt ≤ m) (hdm : ρ rD + ρ rCnt ≤ m)
    (hqd : ρ rQ < ρ rD ∨ ρ rD + ρ rCnt ≤ ρ rQ) (hsd : ρ rS ≠ ρ rD) :
    Runs w (emitCCopyRevAt rQ rS rD rCnt) ρ pos ρ pos
      (ρ rCnt * (288 * m + 50) + 144 * m + 90)
      (encodeQuantumGates (compile m (ccopyG (ρ rQ) (ρ rS) (ρ rD) (ρ rCnt)).reverse)) := by
  have h1 := addCopies_spec (w := w) rQ 14 21 (fin_ne_of_lt hQ)
    (fin_ne_of_lt (Nat.lt_trans hQ (by decide))) (by decide) 1 ρ pos (hz 21 (by decide))
  set ρ1 := setR ρ 14 (ρ 14 + 1 * ρ rQ)
  have hρ1S : ρ1 rS = ρ rS := by simp only [ρ1]; repeat rw [setR_other_of_lt14 _ _ _ (by decide) rS hS]
  have h2 := addCopies_spec (w := w) rS 15 21 (fin_ne_of_lt (Nat.lt_trans hS (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hS (by decide))) (by decide) 1 ρ1 pos
    (by simp [ρ1, setR_other, hz 21 (by decide)])
  set ρ2 := setR ρ1 15 (ρ1 15 + 1 * ρ1 rS)
  have hρ2C : ρ2 rCnt = ρ rCnt := by simp only [ρ2, ρ1]; repeat rw [setR_other_of_lt14 _ _ _ (by decide) rCnt hC]
  have h3 := addCopies_spec (w := w) rCnt 15 21 (fin_ne_of_lt (Nat.lt_trans hC (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hC (by decide))) (by decide) 1 ρ2 pos
    (by simp [ρ2, ρ1, setR_other, hz 21 (by decide)])
  set ρ3 := setR ρ2 15 (ρ2 15 + 1 * ρ2 rCnt)
  have hρ3D : ρ3 rD = ρ rD := by simp only [ρ3, ρ2, ρ1]; repeat rw [setR_other_of_lt14 _ _ _ (by decide) rD hD]
  have h4 := addCopies_spec (w := w) rD 16 21 (fin_ne_of_lt (Nat.lt_trans hD (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hD (by decide))) (by decide) 1 ρ3 pos
    (by simp [ρ3, ρ2, ρ1, setR_other, hz 21 (by decide)])
  set ρ4 := setR ρ3 16 (ρ3 16 + 1 * ρ3 rD)
  have hρ4C : ρ4 rCnt = ρ rCnt := by simp only [ρ4, ρ3, ρ2, ρ1]; repeat rw [setR_other_of_lt14 _ _ _ (by decide) rCnt hC]
  have h5 := addCopies_spec (w := w) rCnt 16 21 (fin_ne_of_lt (Nat.lt_trans hC (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hC (by decide))) (by decide) 1 ρ4 pos
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 21 (by decide)])
  set ρ5 := setR ρ4 16 (ρ4 16 + 1 * ρ4 rCnt)
  have hρ5C : ρ5 rCnt = ρ rCnt := by simp only [ρ5, ρ4, ρ3, ρ2, ρ1]; repeat rw [setR_other_of_lt14 _ _ _ (by decide) rCnt hC]
  have h6 := addCopies_spec (w := w) rCnt 17 21 (fin_ne_of_lt (Nat.lt_trans hC (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hC (by decide))) (by decide) 1 ρ5 pos
    (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 21 (by decide)])
  set ρ6 := setR ρ5 17 (ρ5 17 + 1 * ρ5 rCnt)
  have hρ6_14 : ρ6 14 = ρ rQ := by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, setR_same, hz 14 (by decide)]
  have hρ6_15 : ρ6 15 = ρ rS + ρ rCnt := by
    simp only [ρ6, ρ5, ρ4, setR_other _ _ (by decide : (15 : Fin 26) ≠ 17), setR_other _ _ (by decide : (15 : Fin 26) ≠ 16)]
    simp only [ρ3, setR_same, hρ2C]; simp only [ρ2, setR_same, hρ1S]; simp [ρ1, setR_other, hz 15 (by decide)]
  have hρ6_16 : ρ6 16 = ρ rD + ρ rCnt := by
    simp only [ρ6, setR_other _ _ (by decide : (16 : Fin 26) ≠ 17)]
    simp only [ρ5, setR_same, hρ4C]; simp only [ρ4, setR_same, hρ3D]; simp [ρ3, ρ2, ρ1, setR_other, hz 16 (by decide)]
  have hρ6_17 : ρ6 17 = ρ rCnt := by
    simp only [ρ6, setR_same, hρ5C]; simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 17 (by decide)]
  have h7 := emitCCopyGRev_spec (m := m) (w := w) 17 14 15 16 22 23 24 25
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (ρ rCnt) (ρ rQ) (ρ rS) (ρ rD) hqm hsm hdm hqd hsd ρ6 pos hρ6_17 hρ6_14 hρ6_15 hρ6_16
    (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 22 (by decide)])
    (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 23 (by decide)])
    (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 24 (by decide)])
    (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 25 (by decide)])
  set ρ7 := setR (setR (setR ρ6 17 0) 15 (ρ rS)) 16 (ρ rD)
  have h8 := zeroTier3_spec (w := w) ρ ρ7 pos m hz
    (fun i hi => by have h := t3_ne_lt14 i hi; simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h])
    (fun i hi => by have h := t3_ne_ge22 i hi; simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h, hz i (by omega)])
    (fun i hi1 hi2 => by
      rcases i with ⟨v, hv⟩; dsimp only at hi1 hi2
      have : v = 14 ∨ v = 15 ∨ v = 16 ∨ v = 17 ∨ v = 18 ∨ v = 19 ∨ v = 20 ∨ v = 21 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [ρ7, setR_other, hρ6_14]; omega
      · simp [ρ7, setR_same, setR_other]; omega
      · simp [ρ7, setR_same]; omega
      · simp [ρ7, setR_same, setR_other]
      · simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 18 (by decide)]
      · simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 19 (by decide)]
      · simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 20 (by decide)]
      · simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 21 (by decide)])
  have hseq := runs_seq h1 (runs_seq h2 (runs_seq h3 (runs_seq h4 (runs_seq h5 (runs_seq h6 (runs_seq h7 h8))))))
  simp only [List.nil_append, List.append_nil] at hseq
  rw [hρ1S, hρ2C, hρ3D, hρ4C, hρ5C] at hseq
  have hmul : ρ rCnt * (96 * ρ rQ + 96 * (ρ rS + ρ rCnt) + 96 * (ρ rD + ρ rCnt) + 50) ≤
      ρ rCnt * (288 * m + 50) := Nat.mul_le_mul_left _ (by omega)
  exact runs_mono (by omega) hseq


/-! ## 2b. Linear-offset Tier-3 leaf emitters (`rBase + c * rW + d`, `ρ → ρ`) -/

/-- State-preserving `[AG.x (ρ rB + c * ρ rW + d)]` reading `rB, rW < 14`. -/
def emitXLin (rB rW : Fin 26) (c d : Nat) : Stmt 25 :=
  .seq (addCopies rB 14 21 1)
  (.seq (addLin rW 14 21 c d)
  (.seq (emitQX 14 22 23 24 25)
        zeroTier3))

theorem emitXLin_spec {m : Nat} {w : List OutSym} (rB rW : Fin 26)
    (hB : rB.val < 14) (hW : rW.val < 14) (c d : Nat)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ)
    (htm : ρ rB + c * ρ rW + d < m) :
    Runs w (emitXLin rB rW c d) ρ pos ρ pos ((16 * c + 162) * m + 10 * c + 2 * d + 50)
      (encodeQuantumGates (compile m [AG.x (ρ rB + c * ρ rW + d)])) := by
  have h1 := addCopies_spec (w := w) rB 14 21 (fin_ne_of_lt hB)
    (fin_ne_of_lt (Nat.lt_trans hB (by decide))) (by decide) 1 ρ pos (hz 21 (by decide))
  set ρ1 := setR ρ 14 (ρ 14 + 1 * ρ rB)
  have hρ1W : ρ1 rW = ρ rW := by have h := t3_ne_lt14 rW hW; simp [ρ1, setR_other, h]
  have h2 := addLin_spec (w := w) rW 14 21 (fin_ne_of_lt hW)
    (fin_ne_of_lt (Nat.lt_trans hW (by decide))) (by decide) c d ρ1 pos
    (by simp [ρ1, setR_other, hz 21 (by decide)])
  set ρ2 := setR ρ1 14 (ρ1 14 + c * ρ1 rW + d)
  have hρ2_14 : ρ2 14 = ρ rB + c * ρ rW + d := by
    simp only [ρ2, setR_same, hρ1W]; simp [ρ1, setR_same, hz 14 (by decide)]
  have h3 := emitQX_spec (m := m) (w := w) 14 22 23 24 25
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ2 pos
    (by simp [ρ2, ρ1, setR_other, hz 22 (by decide)])
    (by simp [ρ2, ρ1, setR_other, hz 23 (by decide)])
    (by simp [ρ2, ρ1, setR_other, hz 24 (by decide)])
    (by simp [ρ2, ρ1, setR_other, hz 25 (by decide)])
    ⟨ρ rB + c * ρ rW + d, htm⟩ hρ2_14
  have h4 := zeroTier3_spec (w := w) ρ ρ2 pos m hz
    (fun i hi => by have h := t3_ne_lt14 i hi; simp [ρ2, ρ1, setR_other, h])
    (fun i hi => by have h := t3_ne_ge22 i hi; simp [ρ2, ρ1, setR_other, h, hz i (by omega)])
    (fun i hi1 hi2 => by
      rcases i with ⟨v, hv⟩; dsimp only at hi1 hi2
      have : v = 14 ∨ v = 15 ∨ v = 16 ∨ v = 17 ∨ v = 18 ∨ v = 19 ∨ v = 20 ∨ v = 21 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · change ρ2 14 ≤ m; rw [hρ2_14]; omega
      · simp [ρ2, ρ1, setR_other, hz 15 (by decide)]
      · simp [ρ2, ρ1, setR_other, hz 16 (by decide)]
      · simp [ρ2, ρ1, setR_other, hz 17 (by decide)]
      · simp [ρ2, ρ1, setR_other, hz 18 (by decide)]
      · simp [ρ2, ρ1, setR_other, hz 19 (by decide)]
      · simp [ρ2, ρ1, setR_other, hz 20 (by decide)]
      · simp [ρ2, ρ1, setR_other, hz 21 (by decide)])
  have hseq := runs_seq h1 (runs_seq h2 (runs_seq h3 h4))
  simp only [List.nil_append, List.append_nil] at hseq
  rw [hρ1W] at hseq
  have hcm : c * (16 * ρ rW + 10) ≤ 16 * c * m + 10 * c := by
    have h1 : c * ρ rW ≤ c * m := by
      by_cases hc : c = 0
      · subst hc; simp
      · have : ρ rW ≤ m := by
          have : 1 * ρ rW ≤ c * ρ rW := Nat.mul_le_mul_right _ (by omega)
          omega
        exact Nat.mul_le_mul_left c this
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm c 16, Nat.mul_assoc]
    have h16 : 16 * (c * ρ rW) ≤ 16 * c * m := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 16 h1
    omega
  have hout : encodeQuantumGates (compile m [AG.x (ρ rB + c * ρ rW + d)]) =
      encodeQuantumGate (.x ⟨ρ rB + c * ρ rW + d, htm⟩) := by
    rw [encodeQuantumGates_compile_x htm []]; simp [compile, encodeQuantumGates]
  rw [hout]
  have hdist : (16 * c + 162) * m = 16 * c * m + 162 * m := by rw [Nat.add_mul]
  exact runs_mono (by omega) hseq

/-- State-preserving `[AG.cx (ρ rC + c1*ρ rW + d1) (ρ rT + c2*ρ rW + d2)]` reading `rC, rT, rW < 14`. -/
def emitCXLin (rC rT rW : Fin 26) (c1 d1 c2 d2 : Nat) : Stmt 25 :=
  .seq (addCopies rC 14 21 1)
  (.seq (addLin rW 14 21 c1 d1)
  (.seq (addCopies rT 15 21 1)
  (.seq (addLin rW 15 21 c2 d2)
  (.seq (emitQCNOT 14 15 22 23 24 25)
        zeroTier3))))

theorem emitCXLin_spec {m : Nat} {w : List OutSym} (rC rT rW : Fin 26)
    (hC : rC.val < 14) (hT : rT.val < 14) (hW : rW.val < 14) (c1 d1 c2 d2 : Nat)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ)
    (hcm : ρ rC + c1 * ρ rW + d1 < m) (htm : ρ rT + c2 * ρ rW + d2 < m)
    (hne : ρ rC + c1 * ρ rW + d1 ≠ ρ rT + c2 * ρ rW + d2) :
    Runs w (emitCXLin rC rT rW c1 d1 c2 d2) ρ pos ρ pos
      ((16 * (c1 + c2) + 276) * m + 10 * (c1 + c2) + 2 * (d1 + d2) + 80)
      (encodeQuantumGates (compile m [AG.cx (ρ rC + c1 * ρ rW + d1) (ρ rT + c2 * ρ rW + d2)])) := by
  have h1 := addCopies_spec (w := w) rC 14 21 (fin_ne_of_lt hC)
    (fin_ne_of_lt (Nat.lt_trans hC (by decide))) (by decide) 1 ρ pos (hz 21 (by decide))
  set ρ1 := setR ρ 14 (ρ 14 + 1 * ρ rC)
  have hρ1W : ρ1 rW = ρ rW := by have h := t3_ne_lt14 rW hW; simp [ρ1, setR_other, h]
  have h2 := addLin_spec (w := w) rW 14 21 (fin_ne_of_lt hW)
    (fin_ne_of_lt (Nat.lt_trans hW (by decide))) (by decide) c1 d1 ρ1 pos
    (by simp [ρ1, setR_other, hz 21 (by decide)])
  set ρ2 := setR ρ1 14 (ρ1 14 + c1 * ρ1 rW + d1)
  have hρ2T : ρ2 rT = ρ rT := by have h := t3_ne_lt14 rT hT; simp [ρ2, ρ1, setR_other, h]
  have h3 := addCopies_spec (w := w) rT 15 21 (fin_ne_of_lt (Nat.lt_trans hT (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hT (by decide))) (by decide) 1 ρ2 pos
    (by simp [ρ2, ρ1, setR_other, hz 21 (by decide)])
  set ρ3 := setR ρ2 15 (ρ2 15 + 1 * ρ2 rT)
  have hρ3W : ρ3 rW = ρ rW := by have h := t3_ne_lt14 rW hW; simp [ρ3, ρ2, ρ1, setR_other, h]
  have h4 := addLin_spec (w := w) rW 15 21 (fin_ne_of_lt (Nat.lt_trans hW (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hW (by decide))) (by decide) c2 d2 ρ3 pos
    (by simp [ρ3, ρ2, ρ1, setR_other, hz 21 (by decide)])
  set ρ4 := setR ρ3 15 (ρ3 15 + c2 * ρ3 rW + d2)
  have hρ4_14 : ρ4 14 = ρ rC + c1 * ρ rW + d1 := by
    simp only [ρ4, ρ3, setR_other _ _ (by decide : (14 : Fin 26) ≠ 15)]
    simp only [ρ2, setR_same, hρ1W]; simp [ρ1, setR_same, hz 14 (by decide)]
  have hρ4_15 : ρ4 15 = ρ rT + c2 * ρ rW + d2 := by
    simp only [ρ4, setR_same, hρ3W]; simp only [ρ3, setR_same, hρ2T]
    simp [ρ2, ρ1, setR_other, hz 15 (by decide)]
  have h5 := emitQCNOT_spec (m := m) (w := w) 14 15 22 23 24 25
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ4 pos
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 22 (by decide)])
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 23 (by decide)])
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 24 (by decide)])
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 25 (by decide)])
    ⟨ρ rC + c1 * ρ rW + d1, hcm⟩ ⟨ρ rT + c2 * ρ rW + d2, htm⟩
    (by intro h; exact hne (congrArg Fin.val h)) hρ4_14 hρ4_15
  have h6 := zeroTier3_spec (w := w) ρ ρ4 pos m hz
    (fun i hi => by have h := t3_ne_lt14 i hi; simp [ρ4, ρ3, ρ2, ρ1, setR_other, h])
    (fun i hi => by have h := t3_ne_ge22 i hi; simp [ρ4, ρ3, ρ2, ρ1, setR_other, h, hz i (by omega)])
    (fun i hi1 hi2 => by
      rcases i with ⟨v, hv⟩; dsimp only at hi1 hi2
      have : v = 14 ∨ v = 15 ∨ v = 16 ∨ v = 17 ∨ v = 18 ∨ v = 19 ∨ v = 20 ∨ v = 21 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · change ρ4 14 ≤ m; rw [hρ4_14]; omega
      · change ρ4 15 ≤ m; rw [hρ4_15]; omega
      · simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 16 (by decide)]
      · simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 17 (by decide)]
      · simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 18 (by decide)]
      · simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 19 (by decide)]
      · simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 20 (by decide)]
      · simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 21 (by decide)])
  have hseq := runs_seq h1 (runs_seq h2 (runs_seq h3 (runs_seq h4 (runs_seq h5 h6))))
  simp only [List.nil_append, List.append_nil] at hseq
  rw [hρ1W, hρ2T, hρ3W] at hseq
  have hbnd1 : c1 * (16 * ρ rW + 10) ≤ 16 * c1 * m + 10 * c1 := by
    by_cases hc : c1 = 0
    · subst hc; simp
    · exact mul_lin_bound c1 (ρ rW) m (by have := Nat.mul_le_mul_right (ρ rW) (show 1 ≤ c1 by omega); omega)
  have hbnd2 : c2 * (16 * ρ rW + 10) ≤ 16 * c2 * m + 10 * c2 := by
    by_cases hc : c2 = 0
    · subst hc; simp
    · exact mul_lin_bound c2 (ρ rW) m (by have := Nat.mul_le_mul_right (ρ rW) (show 1 ≤ c2 by omega); omega)
  have hout : encodeQuantumGates (compile m [AG.cx (ρ rC + c1 * ρ rW + d1) (ρ rT + c2 * ρ rW + d2)]) =
      encodeQuantumGate (.cnot ⟨ρ rC + c1 * ρ rW + d1, hcm⟩ ⟨ρ rT + c2 * ρ rW + d2, htm⟩
        (by intro h; exact hne (congrArg Fin.val h))) := by
    rw [encodeQuantumGates_compile_cx hcm htm hne []]; simp [compile, encodeQuantumGates]
  rw [hout]
  have hd : (16 * (c1 + c2) + 276) * m = 16 * c1 * m + 16 * c2 * m + 276 * m := by
    rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]
  exact runs_mono (by omega) hseq

/-- State-preserving `[AG.ccx (ρ r1 + c1*ρ rW + d1) (ρ r2 + c2*ρ rW + d2) (ρ rT + c3*ρ rW + d3)]`
    reading `r1, r2, rT, rW < 14`. -/
def emitCCXLin (r1 r2 rT rW : Fin 26) (c1 d1 c2 d2 c3 d3 : Nat) : Stmt 25 :=
  .seq (addCopies r1 14 21 1)
  (.seq (addLin rW 14 21 c1 d1)
  (.seq (addCopies r2 15 21 1)
  (.seq (addLin rW 15 21 c2 d2)
  (.seq (addCopies rT 16 21 1)
  (.seq (addLin rW 16 21 c3 d3)
  (.seq (emitQToffoli 14 15 16 22 23 24 25)
        zeroTier3))))))

theorem emitCCXLin_spec {m : Nat} {w : List OutSym} (r1 r2 rT rW : Fin 26)
    (h1 : r1.val < 14) (h2 : r2.val < 14) (hT : rT.val < 14) (hW : rW.val < 14)
    (c1 d1 c2 d2 c3 d3 : Nat) (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ)
    (hm1 : ρ r1 + c1 * ρ rW + d1 < m) (hm2 : ρ r2 + c2 * ρ rW + d2 < m) (hmt : ρ rT + c3 * ρ rW + d3 < m)
    (hn1 : ρ r1 + c1 * ρ rW + d1 ≠ ρ rT + c3 * ρ rW + d3)
    (hn2 : ρ r2 + c2 * ρ rW + d2 ≠ ρ rT + c3 * ρ rW + d3) :
    Runs w (emitCCXLin r1 r2 rT rW c1 d1 c2 d2 c3 d3) ρ pos ρ pos
      ((16 * (c1 + c2 + c3) + 390) * m + 10 * (c1 + c2 + c3) + 2 * (d1 + d2 + d3) + 100)
      (encodeQuantumGates (compile m [AG.ccx (ρ r1 + c1 * ρ rW + d1) (ρ r2 + c2 * ρ rW + d2) (ρ rT + c3 * ρ rW + d3)])) := by
  have s1 := addCopies_spec (w := w) r1 14 21 (fin_ne_of_lt h1)
    (fin_ne_of_lt (Nat.lt_trans h1 (by decide))) (by decide) 1 ρ pos (hz 21 (by decide))
  set ρ1 := setR ρ 14 (ρ 14 + 1 * ρ r1)
  have hρ1W : ρ1 rW = ρ rW := by have h := t3_ne_lt14 rW hW; simp [ρ1, setR_other, h]
  have s2 := addLin_spec (w := w) rW 14 21 (fin_ne_of_lt hW)
    (fin_ne_of_lt (Nat.lt_trans hW (by decide))) (by decide) c1 d1 ρ1 pos
    (by simp [ρ1, setR_other, hz 21 (by decide)])
  set ρ2 := setR ρ1 14 (ρ1 14 + c1 * ρ1 rW + d1)
  have hρ2R2 : ρ2 r2 = ρ r2 := by have h := t3_ne_lt14 r2 h2; simp [ρ2, ρ1, setR_other, h]
  have s3 := addCopies_spec (w := w) r2 15 21 (fin_ne_of_lt (Nat.lt_trans h2 (by decide)))
    (fin_ne_of_lt (Nat.lt_trans h2 (by decide))) (by decide) 1 ρ2 pos
    (by simp [ρ2, ρ1, setR_other, hz 21 (by decide)])
  set ρ3 := setR ρ2 15 (ρ2 15 + 1 * ρ2 r2)
  have hρ3W : ρ3 rW = ρ rW := by have h := t3_ne_lt14 rW hW; simp [ρ3, ρ2, ρ1, setR_other, h]
  have s4 := addLin_spec (w := w) rW 15 21 (fin_ne_of_lt (Nat.lt_trans hW (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hW (by decide))) (by decide) c2 d2 ρ3 pos
    (by simp [ρ3, ρ2, ρ1, setR_other, hz 21 (by decide)])
  set ρ4 := setR ρ3 15 (ρ3 15 + c2 * ρ3 rW + d2)
  have hρ4T : ρ4 rT = ρ rT := by have h := t3_ne_lt14 rT hT; simp [ρ4, ρ3, ρ2, ρ1, setR_other, h]
  have s5 := addCopies_spec (w := w) rT 16 21 (fin_ne_of_lt (Nat.lt_trans hT (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hT (by decide))) (by decide) 1 ρ4 pos
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 21 (by decide)])
  set ρ5 := setR ρ4 16 (ρ4 16 + 1 * ρ4 rT)
  have hρ5W : ρ5 rW = ρ rW := by have h := t3_ne_lt14 rW hW; simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h]
  have s6 := addLin_spec (w := w) rW 16 21 (fin_ne_of_lt (Nat.lt_trans hW (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hW (by decide))) (by decide) c3 d3 ρ5 pos
    (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 21 (by decide)])
  set ρ6 := setR ρ5 16 (ρ5 16 + c3 * ρ5 rW + d3)
  have hρ6_14 : ρ6 14 = ρ r1 + c1 * ρ rW + d1 := by
    simp only [ρ6, ρ5, ρ4, ρ3, setR_other _ _ (by decide : (14 : Fin 26) ≠ 16), setR_other _ _ (by decide : (14 : Fin 26) ≠ 15)]
    simp only [ρ2, setR_same, hρ1W]; simp [ρ1, setR_same, hz 14 (by decide)]
  have hρ6_15 : ρ6 15 = ρ r2 + c2 * ρ rW + d2 := by
    simp only [ρ6, ρ5, setR_other _ _ (by decide : (15 : Fin 26) ≠ 16)]
    simp only [ρ4, setR_same, hρ3W]; simp only [ρ3, setR_same, hρ2R2]
    simp [ρ2, ρ1, setR_other, hz 15 (by decide)]
  have hρ6_16 : ρ6 16 = ρ rT + c3 * ρ rW + d3 := by
    simp only [ρ6, setR_same, hρ5W]; simp only [ρ5, setR_same, hρ4T]
    simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 16 (by decide)]
  have s7 := emitQToffoli_spec (m := m) (w := w) 14 15 16 22 23 24 25
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    ρ6 pos
    (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 22 (by decide)])
    (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 23 (by decide)])
    (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 24 (by decide)])
    (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 25 (by decide)])
    ⟨ρ r1 + c1 * ρ rW + d1, hm1⟩ ⟨ρ r2 + c2 * ρ rW + d2, hm2⟩ ⟨ρ rT + c3 * ρ rW + d3, hmt⟩
    (by intro h; exact hn1 (congrArg Fin.val h))
    (by intro h; exact hn2 (congrArg Fin.val h))
    hρ6_14 hρ6_15 hρ6_16
  have s8 := zeroTier3_spec (w := w) ρ ρ6 pos m hz
    (fun i hi => by have h := t3_ne_lt14 i hi; simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h])
    (fun i hi => by have h := t3_ne_ge22 i hi; simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h, hz i (by omega)])
    (fun i hi1 hi2 => by
      rcases i with ⟨v, hv⟩; dsimp only at hi1 hi2
      have : v = 14 ∨ v = 15 ∨ v = 16 ∨ v = 17 ∨ v = 18 ∨ v = 19 ∨ v = 20 ∨ v = 21 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · change ρ6 14 ≤ m; rw [hρ6_14]; omega
      · change ρ6 15 ≤ m; rw [hρ6_15]; omega
      · change ρ6 16 ≤ m; rw [hρ6_16]; omega
      · simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 17 (by decide)]
      · simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 18 (by decide)]
      · simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 19 (by decide)]
      · simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 20 (by decide)]
      · simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 21 (by decide)])
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6 (runs_seq s7 s8))))))
  simp only [List.nil_append, List.append_nil] at hseq
  rw [hρ1W, hρ2R2, hρ3W, hρ4T, hρ5W] at hseq
  have hlin : ∀ (c x : Nat), c * ρ rW ≤ m → c * (16 * ρ rW + 10) ≤ 16 * c * m + 10 * c := fun c _ hc => by
    by_cases hcz : c = 0
    · subst hcz; simp
    · exact mul_lin_bound c (ρ rW) m (by have := Nat.mul_le_mul_right (ρ rW) (show 1 ≤ c by omega); omega)
  have hb1 := hlin c1 0 (by omega)
  have hb2 := hlin c2 0 (by omega)
  have hb3 := hlin c3 0 (by omega)
  have hout : encodeQuantumGates (compile m [AG.ccx (ρ r1 + c1 * ρ rW + d1) (ρ r2 + c2 * ρ rW + d2) (ρ rT + c3 * ρ rW + d3)]) =
      encodeQuantumGate (.toffoli ⟨ρ r1 + c1 * ρ rW + d1, hm1⟩ ⟨ρ r2 + c2 * ρ rW + d2, hm2⟩ ⟨ρ rT + c3 * ρ rW + d3, hmt⟩
        (by intro h; exact hn1 (congrArg Fin.val h)) (by intro h; exact hn2 (congrArg Fin.val h))) := by
    rw [encodeQuantumGates_compile_ccx hm1 hm2 hmt hn1 hn2 []]; simp [compile, encodeQuantumGates]
  rw [hout]
  have hd : (16 * (c1 + c2 + c3) + 390) * m = 16 * c1 * m + 16 * c2 * m + 16 * c3 * m + 390 * m := by
    rw [Nat.mul_add, Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.add_mul]
  exact runs_mono (by omega) hseq

/-- State-preserving `addG (ρ rA + ca*w + da) (ρ rB + cb*w + db) (ρ rC + cc*w + dc) (ρ rS + cs*w + ds) w`
    reading `rA, rB, rC, rS, rW < 14`. -/
def emitAddLin (rA rB rC rS rW : Fin 26) (ca da cb db cc dc cs ds : Nat) : Stmt 25 :=
  .seq (addCopies rW 14 21 1)
  (.seq (addCopies rA 15 21 1) (.seq (addLin rW 15 21 ca da)
  (.seq (addCopies rB 16 21 1) (.seq (addLin rW 16 21 cb db)
  (.seq (addCopies rC 17 21 1) (.seq (addLin rW 17 21 cc dc)
  (.seq (addCopies rC 18 21 1) (.seq (addLin rW 18 21 cc (dc + 1))
  (.seq (addCopies rS 19 21 1) (.seq (addLin rW 19 21 cs ds)
  (.seq (emitAddG 14 15 16 17 18 19 22 23 24 25)
        zeroTier3)))))))))))

theorem emitAddLin_spec {m : Nat} {w : List OutSym} (rA rB rC rS rW : Fin 26)
    (hA : rA.val < 14) (hB : rB.val < 14) (hC : rC.val < 14) (hS : rS.val < 14) (hW : rW.val < 14)
    (ca da cb db cc dc cs ds : Nat) (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ)
    (ham : (ρ rA + ca * ρ rW + da) + ρ rW ≤ m)
    (hbm : (ρ rB + cb * ρ rW + db) + ρ rW ≤ m)
    (hcm : (ρ rC + cc * ρ rW + dc) + 1 + ρ rW ≤ m)
    (hsm : (ρ rS + cs * ρ rW + ds) + ρ rW ≤ m)
    (has : ρ rA + ca * ρ rW + da ≠ ρ rS + cs * ρ rW + ds)
    (hbs : ρ rB + cb * ρ rW + db ≠ ρ rS + cs * ρ rW + ds)
    (hcs : ρ rC + cc * ρ rW + dc ≠ ρ rS + cs * ρ rW + ds)
    (hac1 : ρ rA + ca * ρ rW + da ≠ (ρ rC + cc * ρ rW + dc) + 1)
    (hbc1 : ρ rB + cb * ρ rW + db ≠ (ρ rC + cc * ρ rW + dc) + 1) :
    Runs w (emitAddLin rA rB rC rS rW ca da cb db cc dc cs ds) ρ pos ρ pos
      (ρ rW * (1824 * m + 320) + (16 * (ca + cb + 2 * cc + cs) + 144) * m +
       10 * (ca + cb + 2 * cc + cs) + 2 * (da + db + 2 * dc + ds) + 200)
      (encodeQuantumGates (compile m
        (addG (ρ rA + ca * ρ rW + da) (ρ rB + cb * ρ rW + db)
              (ρ rC + cc * ρ rW + dc) (ρ rS + cs * ρ rW + ds) (ρ rW)))) := by
  have s0 := addCopies_spec (w := w) rW 14 21 (fin_ne_of_lt hW)
    (fin_ne_of_lt (Nat.lt_trans hW (by decide))) (by decide) 1 ρ pos (hz 21 (by decide))
  set ρ0 := setR ρ 14 (ρ 14 + 1 * ρ rW)
  have h0A : ρ0 rA = ρ rA := by have h := t3_ne_lt14 rA hA; simp [ρ0, setR_other, h]
  have s1 := addCopies_spec (w := w) rA 15 21 (fin_ne_of_lt (Nat.lt_trans hA (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hA (by decide))) (by decide) 1 ρ0 pos
    (by simp [ρ0, setR_other, hz 21 (by decide)])
  set ρ1 := setR ρ0 15 (ρ0 15 + 1 * ρ0 rA)
  have h1W : ρ1 rW = ρ rW := by have h := t3_ne_lt14 rW hW; simp [ρ1, ρ0, setR_other, h]
  have s2 := addLin_spec (w := w) rW 15 21 (fin_ne_of_lt (Nat.lt_trans hW (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hW (by decide))) (by decide) ca da ρ1 pos
    (by simp [ρ1, ρ0, setR_other, hz 21 (by decide)])
  set ρ2 := setR ρ1 15 (ρ1 15 + ca * ρ1 rW + da)
  have h2B : ρ2 rB = ρ rB := by have h := t3_ne_lt14 rB hB; simp [ρ2, ρ1, ρ0, setR_other, h]
  have s3 := addCopies_spec (w := w) rB 16 21 (fin_ne_of_lt (Nat.lt_trans hB (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hB (by decide))) (by decide) 1 ρ2 pos
    (by simp [ρ2, ρ1, ρ0, setR_other, hz 21 (by decide)])
  set ρ3 := setR ρ2 16 (ρ2 16 + 1 * ρ2 rB)
  have h3W : ρ3 rW = ρ rW := by have h := t3_ne_lt14 rW hW; simp [ρ3, ρ2, ρ1, ρ0, setR_other, h]
  have s4 := addLin_spec (w := w) rW 16 21 (fin_ne_of_lt (Nat.lt_trans hW (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hW (by decide))) (by decide) cb db ρ3 pos
    (by simp [ρ3, ρ2, ρ1, ρ0, setR_other, hz 21 (by decide)])
  set ρ4 := setR ρ3 16 (ρ3 16 + cb * ρ3 rW + db)
  have h4C : ρ4 rC = ρ rC := by have h := t3_ne_lt14 rC hC; simp [ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, h]
  have s5 := addCopies_spec (w := w) rC 17 21 (fin_ne_of_lt (Nat.lt_trans hC (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hC (by decide))) (by decide) 1 ρ4 pos
    (by simp [ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz 21 (by decide)])
  set ρ5 := setR ρ4 17 (ρ4 17 + 1 * ρ4 rC)
  have h5W : ρ5 rW = ρ rW := by have h := t3_ne_lt14 rW hW; simp [ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, h]
  have s6 := addLin_spec (w := w) rW 17 21 (fin_ne_of_lt (Nat.lt_trans hW (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hW (by decide))) (by decide) cc dc ρ5 pos
    (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz 21 (by decide)])
  set ρ6 := setR ρ5 17 (ρ5 17 + cc * ρ5 rW + dc)
  have h6C : ρ6 rC = ρ rC := by have h := t3_ne_lt14 rC hC; simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, h]
  have s7 := addCopies_spec (w := w) rC 18 21 (fin_ne_of_lt (Nat.lt_trans hC (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hC (by decide))) (by decide) 1 ρ6 pos
    (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz 21 (by decide)])
  set ρ7 := setR ρ6 18 (ρ6 18 + 1 * ρ6 rC)
  have h7W : ρ7 rW = ρ rW := by have h := t3_ne_lt14 rW hW; simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, h]
  have s8 := addLin_spec (w := w) rW 18 21 (fin_ne_of_lt (Nat.lt_trans hW (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hW (by decide))) (by decide) cc (dc + 1) ρ7 pos
    (by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz 21 (by decide)])
  set ρ8 := setR ρ7 18 (ρ7 18 + cc * ρ7 rW + (dc + 1))
  have h8S : ρ8 rS = ρ rS := by have h := t3_ne_lt14 rS hS; simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, h]
  have s9 := addCopies_spec (w := w) rS 19 21 (fin_ne_of_lt (Nat.lt_trans hS (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hS (by decide))) (by decide) 1 ρ8 pos
    (by simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz 21 (by decide)])
  set ρ9 := setR ρ8 19 (ρ8 19 + 1 * ρ8 rS)
  have h9W : ρ9 rW = ρ rW := by have h := t3_ne_lt14 rW hW; simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, h]
  have s10 := addLin_spec (w := w) rW 19 21 (fin_ne_of_lt (Nat.lt_trans hW (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hW (by decide))) (by decide) cs ds ρ9 pos
    (by simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz 21 (by decide)])
  set ρ10 := setR ρ9 19 (ρ9 19 + cs * ρ9 rW + ds)
  have h10_14 : ρ10 14 = ρ rW := by
    simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 14 (by decide)]
  have h10_15 : ρ10 15 = ρ rA + ca * ρ rW + da := by
    simp only [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3,
      setR_other _ _ (by decide : (15 : Fin 26) ≠ 19), setR_other _ _ (by decide : (15 : Fin 26) ≠ 18),
      setR_other _ _ (by decide : (15 : Fin 26) ≠ 17), setR_other _ _ (by decide : (15 : Fin 26) ≠ 16)]
    simp only [ρ2, setR_same, h1W]; simp only [ρ1, setR_same, h0A]; simp [ρ0, setR_other, hz 15 (by decide)]
  have h10_16 : ρ10 16 = ρ rB + cb * ρ rW + db := by
    simp only [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5,
      setR_other _ _ (by decide : (16 : Fin 26) ≠ 19), setR_other _ _ (by decide : (16 : Fin 26) ≠ 18),
      setR_other _ _ (by decide : (16 : Fin 26) ≠ 17)]
    simp only [ρ4, setR_same, h3W]; simp only [ρ3, setR_same, h2B]; simp [ρ2, ρ1, ρ0, setR_other, hz 16 (by decide)]
  have h10_17 : ρ10 17 = ρ rC + cc * ρ rW + dc := by
    simp only [ρ10, ρ9, ρ8, ρ7,
      setR_other _ _ (by decide : (17 : Fin 26) ≠ 19), setR_other _ _ (by decide : (17 : Fin 26) ≠ 18)]
    simp only [ρ6, setR_same, h5W]; simp only [ρ5, setR_same, h4C]; simp [ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz 17 (by decide)]
  have h10_18 : ρ10 18 = (ρ rC + cc * ρ rW + dc) + 1 := by
    simp only [ρ10, ρ9, setR_other _ _ (by decide : (18 : Fin 26) ≠ 19)]
    simp only [ρ8, setR_same, h7W]; simp only [ρ7, setR_same, h6C]
    simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz 18 (by decide)]; omega
  have h10_19 : ρ10 19 = ρ rS + cs * ρ rW + ds := by
    simp only [ρ10, setR_same, h9W]; simp only [ρ9, setR_same, h8S]
    simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz 19 (by decide)]
  have s11 := emitAddG_spec (m := m) (w := w) 14 15 16 17 18 19 22 23 24 25
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (ρ rW) (ρ rA + ca * ρ rW + da) (ρ rB + cb * ρ rW + db)
    (ρ rC + cc * ρ rW + dc) (ρ rS + cs * ρ rW + ds)
    ham hbm hcm hsm has hbs hcs hac1 hbc1 ρ10 pos
    h10_14 h10_15 h10_16 h10_17 h10_18 h10_19
    (by simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz 22 (by decide)])
    (by simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz 23 (by decide)])
    (by simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz 24 (by decide)])
    (by simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz 25 (by decide)])
  set ρ11 := setR (setR (setR (setR (setR (setR ρ10 15 ((ρ rA + ca * ρ rW + da) + ρ rW))
    16 ((ρ rB + cb * ρ rW + db) + ρ rW)) 17 ((ρ rC + cc * ρ rW + dc) + ρ rW))
    18 ((ρ rC + cc * ρ rW + dc) + 1 + ρ rW)) 19 ((ρ rS + cs * ρ rW + ds) + ρ rW)) 14 0
  have s12 := zeroTier3_spec (w := w) ρ ρ11 pos m hz
    (fun i hi => by have h := t3_ne_lt14 i hi; simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, h])
    (fun i hi => by have h := t3_ne_ge22 i hi; simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, h, hz i (by omega)])
    (fun i hi1 hi2 => by
      rcases i with ⟨v, hv⟩; dsimp only at hi1 hi2
      have : v = 14 ∨ v = 15 ∨ v = 16 ∨ v = 17 ∨ v = 18 ∨ v = 19 ∨ v = 20 ∨ v = 21 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [ρ11, setR_same]
      · simp [ρ11, setR_same, setR_other]; omega
      · simp [ρ11, setR_same, setR_other]; omega
      · simp [ρ11, setR_same, setR_other]; omega
      · simp [ρ11, setR_same, setR_other]; omega
      · simp [ρ11, setR_same, setR_other]; omega
      · simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz 20 (by decide)]
      · simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz 21 (by decide)])
  have hseq := runs_seq s0 (runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5
    (runs_seq s6 (runs_seq s7 (runs_seq s8 (runs_seq s9 (runs_seq s10 (runs_seq s11 s12)))))))))))
  simp only [List.nil_append, List.append_nil] at hseq
  rw [h0A, h1W, h2B, h3W, h4C, h5W, h6C, h7W, h8S, h9W] at hseq
  have hmul : ρ rW * (384 * ((ρ rA + ca * ρ rW + da) + ρ rW) +
      384 * ((ρ rB + cb * ρ rW + db) + ρ rW) +
      600 * ((ρ rC + cc * ρ rW + dc) + 1 + ρ rW) +
      288 * ((ρ rS + cs * ρ rW + ds) + ρ rW) + 320) ≤ ρ rW * (1824 * m + 320) :=
    Nat.mul_le_mul_left _ (by omega)
  have hlin : ∀ (c : Nat), c * (16 * ρ rW + 10) ≤ 16 * c * m + 10 * c := fun c =>
    mul_lin_bound c (ρ rW) m (by omega)
  have ha := hlin ca; have hb := hlin cb; have hc := hlin cc; have hs := hlin cs
  have hd : (16 * (ca + cb + 2 * cc + cs) + 144) * m =
      16 * ca * m + 16 * cb * m + 16 * cc * m + 16 * cc * m + 16 * cs * m + 144 * m := by
    have h0 : 16 * (ca + cb + 2 * cc + cs) + 144 =
        16 * ca + 16 * cb + 16 * cc + 16 * cc + 16 * cs + 144 := by omega
    rw [h0]; simp only [Nat.add_mul]
  refine runs_mono ?_ hseq; rw [hd]; omega

/-- State-preserving `(addG (ρ rA + ca*w + da) ... w).reverse` reading `rA, rB, rC, rS, rW < 14`. -/
def emitAddLinRev (rA rB rC rS rW : Fin 26) (ca da cb db cc dc cs ds : Nat) : Stmt 25 :=
  .seq (addCopies rW 14 21 1)
  (.seq (addCopies rA 15 21 1) (.seq (addLin rW 15 21 (ca + 1) da)
  (.seq (addCopies rB 16 21 1) (.seq (addLin rW 16 21 (cb + 1) db)
  (.seq (addCopies rC 17 21 1) (.seq (addLin rW 17 21 (cc + 1) dc)
  (.seq (addCopies rC 18 21 1) (.seq (addLin rW 18 21 (cc + 1) (dc + 1))
  (.seq (addCopies rS 19 21 1) (.seq (addLin rW 19 21 (cs + 1) ds)
  (.seq (emitAddGRev 14 15 16 17 18 19 22 23 24 25)
        zeroTier3)))))))))))

theorem emitAddLinRev_spec {m : Nat} {w : List OutSym} (rA rB rC rS rW : Fin 26)
    (hA : rA.val < 14) (hB : rB.val < 14) (hC : rC.val < 14) (hS : rS.val < 14) (hW : rW.val < 14)
    (ca da cb db cc dc cs ds : Nat) (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ)
    (ham : (ρ rA + ca * ρ rW + da) + ρ rW ≤ m)
    (hbm : (ρ rB + cb * ρ rW + db) + ρ rW ≤ m)
    (hcm : (ρ rC + cc * ρ rW + dc) + 1 + ρ rW ≤ m)
    (hsm : (ρ rS + cs * ρ rW + ds) + ρ rW ≤ m)
    (has : ρ rA + ca * ρ rW + da ≠ ρ rS + cs * ρ rW + ds)
    (hbs : ρ rB + cb * ρ rW + db ≠ ρ rS + cs * ρ rW + ds)
    (hcs : ρ rC + cc * ρ rW + dc ≠ ρ rS + cs * ρ rW + ds)
    (hac1 : ρ rA + ca * ρ rW + da ≠ (ρ rC + cc * ρ rW + dc) + 1)
    (hbc1 : ρ rB + cb * ρ rW + db ≠ (ρ rC + cc * ρ rW + dc) + 1) :
    Runs w (emitAddLinRev rA rB rC rS rW ca da cb db cc dc cs ds) ρ pos ρ pos
      (ρ rW * (1824 * m + 300) + (16 * (ca + cb + 2 * cc + cs) + 224) * m +
       10 * (ca + cb + 2 * cc + cs) + 2 * (da + db + 2 * dc + ds) + 260)
      (encodeQuantumGates (compile m
        (addG (ρ rA + ca * ρ rW + da) (ρ rB + cb * ρ rW + db)
              (ρ rC + cc * ρ rW + dc) (ρ rS + cs * ρ rW + ds) (ρ rW)).reverse)) := by
  have s0 := addCopies_spec (w := w) rW 14 21 (fin_ne_of_lt hW)
    (fin_ne_of_lt (Nat.lt_trans hW (by decide))) (by decide) 1 ρ pos (hz 21 (by decide))
  set ρ0 := setR ρ 14 (ρ 14 + 1 * ρ rW)
  have h0A : ρ0 rA = ρ rA := by have h := t3_ne_lt14 rA hA; simp [ρ0, setR_other, h]
  have s1 := addCopies_spec (w := w) rA 15 21 (fin_ne_of_lt (Nat.lt_trans hA (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hA (by decide))) (by decide) 1 ρ0 pos
    (by simp [ρ0, setR_other, hz 21 (by decide)])
  set ρ1 := setR ρ0 15 (ρ0 15 + 1 * ρ0 rA)
  have h1W : ρ1 rW = ρ rW := by have h := t3_ne_lt14 rW hW; simp [ρ1, ρ0, setR_other, h]
  have s2 := addLin_spec (w := w) rW 15 21 (fin_ne_of_lt (Nat.lt_trans hW (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hW (by decide))) (by decide) (ca + 1) da ρ1 pos
    (by simp [ρ1, ρ0, setR_other, hz 21 (by decide)])
  set ρ2 := setR ρ1 15 (ρ1 15 + (ca + 1) * ρ1 rW + da)
  have h2B : ρ2 rB = ρ rB := by have h := t3_ne_lt14 rB hB; simp [ρ2, ρ1, ρ0, setR_other, h]
  have s3 := addCopies_spec (w := w) rB 16 21 (fin_ne_of_lt (Nat.lt_trans hB (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hB (by decide))) (by decide) 1 ρ2 pos
    (by simp [ρ2, ρ1, ρ0, setR_other, hz 21 (by decide)])
  set ρ3 := setR ρ2 16 (ρ2 16 + 1 * ρ2 rB)
  have h3W : ρ3 rW = ρ rW := by have h := t3_ne_lt14 rW hW; simp [ρ3, ρ2, ρ1, ρ0, setR_other, h]
  have s4 := addLin_spec (w := w) rW 16 21 (fin_ne_of_lt (Nat.lt_trans hW (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hW (by decide))) (by decide) (cb + 1) db ρ3 pos
    (by simp [ρ3, ρ2, ρ1, ρ0, setR_other, hz 21 (by decide)])
  set ρ4 := setR ρ3 16 (ρ3 16 + (cb + 1) * ρ3 rW + db)
  have h4C : ρ4 rC = ρ rC := by have h := t3_ne_lt14 rC hC; simp [ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, h]
  have s5 := addCopies_spec (w := w) rC 17 21 (fin_ne_of_lt (Nat.lt_trans hC (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hC (by decide))) (by decide) 1 ρ4 pos
    (by simp [ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz 21 (by decide)])
  set ρ5 := setR ρ4 17 (ρ4 17 + 1 * ρ4 rC)
  have h5W : ρ5 rW = ρ rW := by have h := t3_ne_lt14 rW hW; simp [ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, h]
  have s6 := addLin_spec (w := w) rW 17 21 (fin_ne_of_lt (Nat.lt_trans hW (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hW (by decide))) (by decide) (cc + 1) dc ρ5 pos
    (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz 21 (by decide)])
  set ρ6 := setR ρ5 17 (ρ5 17 + (cc + 1) * ρ5 rW + dc)
  have h6C : ρ6 rC = ρ rC := by have h := t3_ne_lt14 rC hC; simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, h]
  have s7 := addCopies_spec (w := w) rC 18 21 (fin_ne_of_lt (Nat.lt_trans hC (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hC (by decide))) (by decide) 1 ρ6 pos
    (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz 21 (by decide)])
  set ρ7 := setR ρ6 18 (ρ6 18 + 1 * ρ6 rC)
  have h7W : ρ7 rW = ρ rW := by have h := t3_ne_lt14 rW hW; simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, h]
  have s8 := addLin_spec (w := w) rW 18 21 (fin_ne_of_lt (Nat.lt_trans hW (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hW (by decide))) (by decide) (cc + 1) (dc + 1) ρ7 pos
    (by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz 21 (by decide)])
  set ρ8 := setR ρ7 18 (ρ7 18 + (cc + 1) * ρ7 rW + (dc + 1))
  have h8S : ρ8 rS = ρ rS := by have h := t3_ne_lt14 rS hS; simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, h]
  have s9 := addCopies_spec (w := w) rS 19 21 (fin_ne_of_lt (Nat.lt_trans hS (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hS (by decide))) (by decide) 1 ρ8 pos
    (by simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz 21 (by decide)])
  set ρ9 := setR ρ8 19 (ρ8 19 + 1 * ρ8 rS)
  have h9W : ρ9 rW = ρ rW := by have h := t3_ne_lt14 rW hW; simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, h]
  have s10 := addLin_spec (w := w) rW 19 21 (fin_ne_of_lt (Nat.lt_trans hW (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hW (by decide))) (by decide) (cs + 1) ds ρ9 pos
    (by simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz 21 (by decide)])
  set ρ10 := setR ρ9 19 (ρ9 19 + (cs + 1) * ρ9 rW + ds)
  have h10_14 : ρ10 14 = ρ rW := by
    simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 14 (by decide)]
  have h10_15 : ρ10 15 = (ρ rA + ca * ρ rW + da) + ρ rW := by
    simp only [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3,
      setR_other _ _ (by decide : (15 : Fin 26) ≠ 19), setR_other _ _ (by decide : (15 : Fin 26) ≠ 18),
      setR_other _ _ (by decide : (15 : Fin 26) ≠ 17), setR_other _ _ (by decide : (15 : Fin 26) ≠ 16)]
    simp only [ρ2, setR_same, h1W]; simp only [ρ1, setR_same, h0A]
    simp [ρ0, setR_other, hz 15 (by decide), Nat.add_mul, Nat.one_mul]; omega
  have h10_16 : ρ10 16 = (ρ rB + cb * ρ rW + db) + ρ rW := by
    simp only [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5,
      setR_other _ _ (by decide : (16 : Fin 26) ≠ 19), setR_other _ _ (by decide : (16 : Fin 26) ≠ 18),
      setR_other _ _ (by decide : (16 : Fin 26) ≠ 17)]
    simp only [ρ4, setR_same, h3W]; simp only [ρ3, setR_same, h2B]
    simp [ρ2, ρ1, ρ0, setR_other, hz 16 (by decide), Nat.add_mul, Nat.one_mul]; omega
  have h10_17 : ρ10 17 = (ρ rC + cc * ρ rW + dc) + ρ rW := by
    simp only [ρ10, ρ9, ρ8, ρ7,
      setR_other _ _ (by decide : (17 : Fin 26) ≠ 19), setR_other _ _ (by decide : (17 : Fin 26) ≠ 18)]
    simp only [ρ6, setR_same, h5W]; simp only [ρ5, setR_same, h4C]
    simp [ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz 17 (by decide), Nat.add_mul, Nat.one_mul]; omega
  have h10_18 : ρ10 18 = (ρ rC + cc * ρ rW + dc) + 1 + ρ rW := by
    simp only [ρ10, ρ9, setR_other _ _ (by decide : (18 : Fin 26) ≠ 19)]
    simp only [ρ8, setR_same, h7W]; simp only [ρ7, setR_same, h6C]
    simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz 18 (by decide), Nat.add_mul, Nat.one_mul]; omega
  have h10_19 : ρ10 19 = (ρ rS + cs * ρ rW + ds) + ρ rW := by
    simp only [ρ10, setR_same, h9W]; simp only [ρ9, setR_same, h8S]
    simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz 19 (by decide), Nat.add_mul, Nat.one_mul]; omega
  have s11 := emitAddGRev_spec (m := m) (w := w) 14 15 16 17 18 19 22 23 24 25
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (ρ rW) (ρ rA + ca * ρ rW + da) (ρ rB + cb * ρ rW + db)
    (ρ rC + cc * ρ rW + dc) (ρ rS + cs * ρ rW + ds)
    ham hbm hcm hsm has hbs hcs hac1 hbc1 ρ10 pos
    h10_14 h10_15 h10_16 h10_17 h10_18 h10_19
    (by simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz 22 (by decide)])
    (by simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz 23 (by decide)])
    (by simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz 24 (by decide)])
    (by simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz 25 (by decide)])
  set ρ11 := setR (setR (setR (setR (setR (setR ρ10 14 0) 15 (ρ rA + ca * ρ rW + da))
    16 (ρ rB + cb * ρ rW + db)) 17 (ρ rC + cc * ρ rW + dc))
    18 ((ρ rC + cc * ρ rW + dc) + 1)) 19 (ρ rS + cs * ρ rW + ds)
  have s12 := zeroTier3_spec (w := w) ρ ρ11 pos m hz
    (fun i hi => by have h := t3_ne_lt14 i hi; simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, h])
    (fun i hi => by have h := t3_ne_ge22 i hi; simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, h, hz i (by omega)])
    (fun i hi1 hi2 => by
      rcases i with ⟨v, hv⟩; dsimp only at hi1 hi2
      have : v = 14 ∨ v = 15 ∨ v = 16 ∨ v = 17 ∨ v = 18 ∨ v = 19 ∨ v = 20 ∨ v = 21 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [ρ11, setR_same, setR_other]
      · simp [ρ11, setR_same, setR_other]; omega
      · simp [ρ11, setR_same, setR_other]; omega
      · simp [ρ11, setR_same, setR_other]; omega
      · simp [ρ11, setR_same, setR_other]; omega
      · simp [ρ11, setR_same]; omega
      · simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz 20 (by decide)]
      · simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz 21 (by decide)])
  have hseq := runs_seq s0 (runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5
    (runs_seq s6 (runs_seq s7 (runs_seq s8 (runs_seq s9 (runs_seq s10 (runs_seq s11 s12)))))))))))
  simp only [List.nil_append, List.append_nil] at hseq
  rw [h0A, h1W, h2B, h3W, h4C, h5W, h6C, h7W, h8S, h9W] at hseq
  have hmul : ρ rW * (384 * ((ρ rA + ca * ρ rW + da) + ρ rW) +
      384 * ((ρ rB + cb * ρ rW + db) + ρ rW) +
      672 * ((ρ rC + cc * ρ rW + dc) + 1 + ρ rW) +
      384 * ((ρ rS + cs * ρ rW + ds) + ρ rW) + 300) ≤ ρ rW * (1824 * m + 300) :=
    Nat.mul_le_mul_left _ (by omega)
  have hlin : ∀ (c : Nat), (c + 1) * (16 * ρ rW + 10) ≤ 16 * c * m + 16 * m + 10 * c + 10 := fun c =>
    mul_lin_bound_succ c (ρ rW) m (by omega)
  have ha := hlin ca; have hb := hlin cb; have hc := hlin cc; have hs := hlin cs
  have hd : (16 * (ca + cb + 2 * cc + cs) + 224) * m =
      16 * ca * m + 16 * cb * m + 16 * cc * m + 16 * cc * m + 16 * cs * m + 224 * m := by
    have h0 : 16 * (ca + cb + 2 * cc + cs) + 224 =
        16 * ca + 16 * cb + 16 * cc + 16 * cc + 16 * cs + 224 := by omega
    rw [h0]; simp only [Nat.add_mul]
  refine runs_mono ?_ hseq; rw [hd]; omega

/-! ## 2c. State-preserving `geqG` and `(geqG).reverse` emitters (`ρ → ρ`) -/

/-- State-preserving `geqG (ρ rA) (ρ rB) (ρ rW) (ρ rP)` reading `rA, rB, rW, rP < 14`. -/
def emitGeqAt (rA rB rW rP : Fin 26) : Stmt 25 :=
  .seq (emitCopyAt rB rP rW)
  (.seq (emitNotAt rP rW)
  (.seq (emitXLin rP rW 1 0)
        (emitAddLin rA rP rP rP rW 0 0 0 0 1 0 2 1)))

theorem emitGeqAt_spec {m : Nat} {w : List OutSym} (rA rB rW rP : Fin 26)
    (hA : rA.val < 14) (hB : rB.val < 14) (hW : rW.val < 14) (hP : rP.val < 14)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ)
    (ham : ρ rA + ρ rW ≤ m) (hbm : ρ rB + ρ rW ≤ m) (hpm : ρ rP + geqSize (ρ rW) ≤ m)
    (hWpos : 1 ≤ ρ rW) (hbp : ρ rB ≠ ρ rP)
    (hAp : ρ rA + ρ rW ≤ ρ rP ∨ ρ rP + geqSize (ρ rW) ≤ ρ rA) :
    Runs w (emitGeqAt rA rB rW rP) ρ pos ρ pos
      (ρ rW * (2112 * m + 370) + 580 * m + 450)
      (encodeQuantumGates (compile m (geqG (ρ rA) (ρ rB) (ρ rW) (ρ rP)))) := by
  have hgs : geqSize (ρ rW) = 3 * ρ rW + 1 := rfl
  have s1 := emitCopyAt_spec (m := m) (w := w) rB rP rW hB hP hW ρ pos hz hbm (by omega) hbp
  have s2 := emitNotAt_spec (m := m) (w := w) rP rW hP hW ρ pos hz (by omega)
  have s3 := emitXLin_spec (m := m) (w := w) rP rW hP hW 1 0 ρ pos hz (by omega)
  have s4 := emitAddLin_spec (m := m) (w := w) rA rP rP rP rW hA hP hP hP hW 0 0 0 0 1 0 2 1 ρ pos hz
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 s4))
  have hout :
      encodeQuantumGates (compile m (copyG (ρ rB) (ρ rP) (ρ rW))) ++
        (encodeQuantumGates (compile m (notG (ρ rP) (ρ rW))) ++
        (encodeQuantumGates (compile m [AG.x (ρ rP + 1 * ρ rW + 0)]) ++
         encodeQuantumGates (compile m (addG (ρ rA + 0 * ρ rW + 0) (ρ rP + 0 * ρ rW + 0)
           (ρ rP + 1 * ρ rW + 0) (ρ rP + 2 * ρ rW + 1) (ρ rW))))) =
      encodeQuantumGates (compile m (geqG (ρ rA) (ρ rB) (ρ rW) (ρ rP))) := by
    unfold geqG
    simp only [Nat.one_mul, Nat.zero_mul, Nat.add_zero, encodeQuantumGates_compile_append, List.append_assoc]
  rw [hout] at hseq
  have hmul : ρ rW * (192 * m + 27) + ρ rW * (96 * m + 17) + ρ rW * (1824 * m + 320) ≤
      ρ rW * (2112 * m + 370) := by
    rw [← Nat.mul_add, ← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
  exact runs_mono (by omega) hseq

/-- State-preserving `(geqG (ρ rA) (ρ rB) (ρ rW) (ρ rP)).reverse` reading `rA, rB, rW, rP < 14`. -/
def emitGeqRevAt (rA rB rW rP : Fin 26) : Stmt 25 :=
  .seq (emitAddLinRev rA rP rP rP rW 0 0 0 0 1 0 2 1)
  (.seq (emitXLin rP rW 1 0)
  (.seq (emitNotRevAt rP rW)
        (emitCopyRevAt rB rP rW)))

theorem emitGeqRevAt_spec {m : Nat} {w : List OutSym} (rA rB rW rP : Fin 26)
    (hA : rA.val < 14) (hB : rB.val < 14) (hW : rW.val < 14) (hP : rP.val < 14)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ)
    (ham : ρ rA + ρ rW ≤ m) (hbm : ρ rB + ρ rW ≤ m) (hpm : ρ rP + geqSize (ρ rW) ≤ m)
    (hWpos : 1 ≤ ρ rW) (hbp : ρ rB ≠ ρ rP)
    (hAp : ρ rA + ρ rW ≤ ρ rP ∨ ρ rP + geqSize (ρ rW) ≤ ρ rA) :
    Runs w (emitGeqRevAt rA rB rW rP) ρ pos ρ pos
      (ρ rW * (2112 * m + 380) + 720 * m + 550)
      (encodeQuantumGates (compile m (geqG (ρ rA) (ρ rB) (ρ rW) (ρ rP)).reverse)) := by
  have hgs : geqSize (ρ rW) = 3 * ρ rW + 1 := rfl
  have s1 := emitAddLinRev_spec (m := m) (w := w) rA rP rP rP rW hA hP hP hP hW 0 0 0 0 1 0 2 1 ρ pos hz
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have s2 := emitXLin_spec (m := m) (w := w) rP rW hP hW 1 0 ρ pos hz (by omega)
  have s3 := emitNotRevAt_spec (m := m) (w := w) rP rW hP hW ρ pos hz (by omega)
  have s4 := emitCopyRevAt_spec (m := m) (w := w) rB rP rW hB hP hW ρ pos hz hbm (by omega) hbp
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 s4))
  have hout :
      encodeQuantumGates (compile m (addG (ρ rA + 0 * ρ rW + 0) (ρ rP + 0 * ρ rW + 0)
           (ρ rP + 1 * ρ rW + 0) (ρ rP + 2 * ρ rW + 1) (ρ rW)).reverse) ++
        (encodeQuantumGates (compile m [AG.x (ρ rP + 1 * ρ rW + 0)]) ++
        (encodeQuantumGates (compile m (notG (ρ rP) (ρ rW)).reverse) ++
         encodeQuantumGates (compile m (copyG (ρ rB) (ρ rP) (ρ rW)).reverse))) =
      encodeQuantumGates (compile m (geqG (ρ rA) (ρ rB) (ρ rW) (ρ rP)).reverse) := by
    unfold geqG
    simp only [Nat.one_mul, Nat.zero_mul, Nat.add_zero, List.reverse_append, List.reverse_singleton,
      encodeQuantumGates_compile_append, List.append_assoc]
  rw [hout] at hseq
  have hmul : ρ rW * (1824 * m + 300) + ρ rW * (96 * m + 30) + ρ rW * (192 * m + 40) ≤
      ρ rW * (2112 * m + 380) := by
    rw [← Nat.mul_add, ← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
  have h1 : (16 * (0 + 0 + 2 * 1 + 2) + 224) * m = 288 * m := by rw [show 16 * (0 + 0 + 2 * 1 + 2) + 224 = 288 by decide]
  have h2 : (16 * 1 + 162) * m = 178 * m := by rw [show 16 * 1 + 162 = 178 by decide]
  refine runs_mono ?_ hseq
  rw [h1, h2]
  have h3 : (ρ rW * (1824 * m + 300) + 288 * m + 10 * (0 + 0 + 2 * 1 + 2) + 2 * (0 + 0 + 2 * 0 + 1) + 260) +
      ((178 * m + 10 * 1 + 2 * 0 + 50) +
       ((ρ rW * (96 * m + 30) + 96 * m + 60) +
        (ρ rW * (192 * m + 40) + 128 * m + 80))) =
      (ρ rW * (1824 * m + 300) + ρ rW * (96 * m + 30) + ρ rW * (192 * m + 40)) + 690 * m + 502 := by
    have ha : ∀ a b c d e f : Nat,
        (a + 288 * m + 40 + 2 + 260) + ((178 * m + 10 + 0 + 50) + ((b + 96 * m + 60) + (c + 128 * m + 80))) =
        (a + b + c) + 690 * m + 502 := fun _ _ _ _ _ _ => by omega
    exact ha _ _ _ 0 0 0
  rw [h3]; exact Nat.add_le_add (Nat.add_le_add hmul (Nat.mul_le_mul_right m (by decide))) (by decide)


/-! ## 3. State-preserving `evenFactorCheckG` emitter and `evenFactorCheckFamily_pUniform` -/

/-- Exact unfolding of `andChainAux A p 3` into its 3 `AG` gates. -/
theorem andChainAux_three (A p : Nat) :
    andChainAux A p 3 =
      [AG.cx A p, AG.ccx p (A + 1) (p + 1), AG.ccx (p + 1) (A + 2) (p + 2)] := by
  rfl

/-- Offset identities for `evenFactorCheckG` in terms of `w1 = w + 1`. -/
theorem ecOffsets (w p : Nat) :
    p + ecOff4 w = p ∧
    p + ecOff2 w = p + (w + 1) ∧
    p + ecOffG1 w = p + 2 * (w + 1) ∧
    p + ecOffG2 w = p + 5 * (w + 1) + 1 ∧
    p + ecOffFl w = p + 8 * (w + 1) + 2 ∧
    p + ecOffAnd w = p + 8 * (w + 1) + 5 ∧
    p + evenCheckSize w = p + 8 * (w + 1) + 8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold ecOff4; omega
  · unfold ecOff2; rfl
  · unfold ecOffG1; rfl
  · unfold ecOffG2 ecOffG1 geqSize; omega
  · unfold ecOffFl ecOffG2 ecOffG1 geqSize; omega
  · unfold ecOffAnd ecOffFl ecOffG2 ecOffG1 geqSize; omega
  · unfold evenCheckSize ecOffAnd ecOffFl ecOffG2 ecOffG1 geqSize; omega

/-- State-preserving `evenCheckFwd (ρ 1) (ρ 2) w (ρ 4)` assuming
    `ρ 5 = w + 1`, `ρ 6 = ρ 4 + (w + 1)`, `ρ 7 = ρ 4 + 2*(w + 1)`, `ρ 8 = ρ 4 + 5*(w + 1) + 1`,
    and `ZeroFrom 14 ρ`. -/
def emitEvenCheckFwdAt : Stmt 25 :=
  .seq (emitXOff 4 2)
  (.seq (emitXLin 4 5 1 1)
  (.seq (emitGeqAt 1 4 5 7)
  (.seq (emitGeqAt 2 6 5 8)
  (.seq (emitCXLin 4 4 5 4 0 8 2)
  (.seq (emitCXLin 1 4 5 0 0 8 3)
  (.seq (emitXLin 4 5 8 3)
  (.seq (emitCXLin 4 4 5 7 1 8 4)
  (.seq (emitCXLin 4 4 5 8 2 8 5)
  (.seq (emitCCXLin 4 4 4 5 8 5 8 3 8 6)
        (emitCCXLin 4 4 4 5 8 6 8 4 8 7))))))))))

theorem emitEvenCheckFwdAt_spec {m : Nat} {w : List OutSym} (Nb Kb p ww : Nat)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ)
    (h1 : ρ 1 = Nb) (h2 : ρ 2 = Kb) (h4 : ρ 4 = p) (h5 : ρ 5 = ww + 1)
    (h6 : ρ 6 = p + (ww + 1)) (h7 : ρ 7 = p + 2 * (ww + 1)) (h8 : ρ 8 = p + 5 * (ww + 1) + 1)
    (hw : 2 ≤ ww) (hNm : Nb + (ww + 1) ≤ m) (hKm : Kb + (ww + 1) ≤ m)
    (hpm : p + evenCheckSize ww ≤ m)
    (hNp : Nb + (ww + 1) ≤ p ∨ p + evenCheckSize ww ≤ Nb)
    (hKp : Kb + (ww + 1) ≤ p ∨ p + evenCheckSize ww ≤ Kb) :
    Runs w emitEvenCheckFwdAt ρ pos ρ pos
      ((ww + 1) * (4224 * m + 740) + 5300 * m + 2500)
      (encodeQuantumGates (compile m (evenCheckFwd Nb Kb ww p))) := by
  have hsz : evenCheckSize ww = 8 * (ww + 1) + 8 := by
    unfold evenCheckSize ecOffAnd ecOffFl ecOffG2 ecOffG1 geqSize; omega
  have hgs : geqSize (ww + 1) = 3 * (ww + 1) + 1 := rfl
  have s1 := emitXOff_spec (m := m) (w := w) 4 (by decide) 2 ρ pos hz (by rw [h4]; omega)
  have s2 := emitXLin_spec (m := m) (w := w) 4 5 (by decide) (by decide) 1 1 ρ pos hz (by rw [h4, h5]; omega)
  have s3 := emitGeqAt_spec (m := m) (w := w) 1 4 5 7 (by decide) (by decide) (by decide) (by decide)
    ρ pos hz (by rw [h1, h5]; omega) (by rw [h4, h5]; omega) (by rw [h7, h5]; omega)
    (by rw [h5]; omega) (by rw [h4, h7]; omega) (by rw [h1, h5, h7]; omega)
  have s4 := emitGeqAt_spec (m := m) (w := w) 2 6 5 8 (by decide) (by decide) (by decide) (by decide)
    ρ pos hz (by rw [h2, h5]; omega) (by rw [h6, h5]; omega) (by rw [h8, h5]; omega)
    (by rw [h5]; omega) (by rw [h6, h8]; omega) (by rw [h2, h5, h8]; omega)
  have s5 := emitCXLin_spec (m := m) (w := w) 4 4 5 (by decide) (by decide) (by decide) 4 0 8 2
    ρ pos hz (by rw [h4, h5]; omega) (by rw [h4, h5]; omega) (by rw [h4, h5]; omega)
  have s6 := emitCXLin_spec (m := m) (w := w) 1 4 5 (by decide) (by decide) (by decide) 0 0 8 3
    ρ pos hz (by rw [h1, h5]; omega) (by rw [h4, h5]; omega) (by rw [h1, h4, h5]; omega)
  have s7 := emitXLin_spec (m := m) (w := w) 4 5 (by decide) (by decide) 8 3
    ρ pos hz (by rw [h4, h5]; omega)
  have s8 := emitCXLin_spec (m := m) (w := w) 4 4 5 (by decide) (by decide) (by decide) 7 1 8 4
    ρ pos hz (by rw [h4, h5]; omega) (by rw [h4, h5]; omega) (by rw [h4, h5]; omega)
  have s9 := emitCXLin_spec (m := m) (w := w) 4 4 5 (by decide) (by decide) (by decide) 8 2 8 5
    ρ pos hz (by rw [h4, h5]; omega) (by rw [h4, h5]; omega) (by rw [h4, h5]; omega)
  have s10 := emitCCXLin_spec (m := m) (w := w) 4 4 4 5 (by decide) (by decide) (by decide) (by decide)
    8 5 8 3 8 6 ρ pos hz (by rw [h4, h5]; omega) (by rw [h4, h5]; omega) (by rw [h4, h5]; omega)
    (by rw [h4, h5]; omega) (by rw [h4, h5]; omega)
  have s11 := emitCCXLin_spec (m := m) (w := w) 4 4 4 5 (by decide) (by decide) (by decide) (by decide)
    8 6 8 4 8 7 ρ pos hz (by rw [h4, h5]; omega) (by rw [h4, h5]; omega) (by rw [h4, h5]; omega)
    (by rw [h4, h5]; omega) (by rw [h4, h5]; omega)
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5
    (runs_seq s6 (runs_seq s7 (runs_seq s8 (runs_seq s9 (runs_seq s10 s11)))))))))
  rw [h1, h2, h4, h5, h6, h7, h8] at hseq
  have hout :
      encodeQuantumGates (compile m [AG.x (p + 2)]) ++
      (encodeQuantumGates (compile m [AG.x (p + 1 * (ww + 1) + 1)]) ++
      (encodeQuantumGates (compile m (geqG Nb p (ww + 1) (p + 2 * (ww + 1)))) ++
      (encodeQuantumGates (compile m (geqG Kb (p + (ww + 1)) (ww + 1) (p + 5 * (ww + 1) + 1))) ++
      (encodeQuantumGates (compile m [AG.cx (p + 4 * (ww + 1) + 0) (p + 8 * (ww + 1) + 2)]) ++
      (encodeQuantumGates (compile m [AG.cx (Nb + 0 * (ww + 1) + 0) (p + 8 * (ww + 1) + 3)]) ++
      (encodeQuantumGates (compile m [AG.x (p + 8 * (ww + 1) + 3)]) ++
      (encodeQuantumGates (compile m [AG.cx (p + 7 * (ww + 1) + 1) (p + 8 * (ww + 1) + 4)]) ++
      (encodeQuantumGates (compile m [AG.cx (p + 8 * (ww + 1) + 2) (p + 8 * (ww + 1) + 5)]) ++
      (encodeQuantumGates (compile m [AG.ccx (p + 8 * (ww + 1) + 5) (p + 8 * (ww + 1) + 3) (p + 8 * (ww + 1) + 6)]) ++
       encodeQuantumGates (compile m [AG.ccx (p + 8 * (ww + 1) + 6) (p + 8 * (ww + 1) + 4) (p + 8 * (ww + 1) + 7)])))))))))) =
      encodeQuantumGates (compile m (evenCheckFwd Nb Kb ww p)) := by
    obtain ⟨o4, o2, og1, og2, ofl, oand, _⟩ := ecOffsets ww p
    unfold evenCheckFwd
    rw [o4, o2, og1, og2, ofl, oand, andChainAux_three]
    have e1 : p + 2 * (ww + 1) + 2 * (ww + 1) = p + 4 * (ww + 1) := by omega
    have e2 : p + 5 * (ww + 1) + 1 + 2 * (ww + 1) = p + 7 * (ww + 1) + 1 := by omega
    have e3 : p + 8 * (ww + 1) + 2 + 1 = p + 8 * (ww + 1) + 3 := by omega
    have e4 : p + 8 * (ww + 1) + 2 + 2 = p + 8 * (ww + 1) + 4 := by omega
    have e5 : p + 8 * (ww + 1) + 5 + 1 = p + 8 * (ww + 1) + 6 := by omega
    have e6 : p + 8 * (ww + 1) + 5 + 2 = p + 8 * (ww + 1) + 7 := by omega
    rw [e1, e2, e3, e4, e5, e6]
    simp only [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
    simp only [← encodeQuantumGates_compile_append, List.cons_append, List.nil_append, List.append_assoc]
  rw [hout] at hseq
  refine runs_mono ?_ hseq
  clear s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 hseq hout
  have hmul : (ww + 1) * (2112 * m + 370) + (ww + 1) * (2112 * m + 370) =
      (ww + 1) * (4224 * m + 740) := by
    rw [← Nat.mul_add, show (2112 * m + 370) + (2112 * m + 370) = 4224 * m + 740 by omega]
  have hlin : (16 * 1 + 162) * m = 178 * m ∧ (16 * (4 + 8) + 276) * m = 468 * m ∧
      (16 * (0 + 8) + 276) * m = 404 * m ∧ (16 * 8 + 162) * m = 290 * m ∧
      (16 * (7 + 8) + 276) * m = 516 * m ∧ (16 * (8 + 8) + 276) * m = 532 * m ∧
      (16 * (8 + 8 + 8) + 390) * m = 774 * m := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl
  rw [hlin.1, hlin.2.1, hlin.2.2.1, hlin.2.2.2.1, hlin.2.2.2.2.1, hlin.2.2.2.2.2.1, hlin.2.2.2.2.2.2]
  omega

/-- State-preserving `(evenCheckFwd (ρ 1) (ρ 2) w (ρ 4)).reverse`. -/
def emitEvenCheckRevAt : Stmt 25 :=
  .seq (emitCCXLin 4 4 4 5 8 6 8 4 8 7)
  (.seq (emitCCXLin 4 4 4 5 8 5 8 3 8 6)
  (.seq (emitCXLin 4 4 5 8 2 8 5)
  (.seq (emitCXLin 4 4 5 7 1 8 4)
  (.seq (emitXLin 4 5 8 3)
  (.seq (emitCXLin 1 4 5 0 0 8 3)
  (.seq (emitCXLin 4 4 5 4 0 8 2)
  (.seq (emitGeqRevAt 2 6 5 8)
  (.seq (emitGeqRevAt 1 4 5 7)
  (.seq (emitXLin 4 5 1 1)
        (emitXOff 4 2))))))))))

theorem emitEvenCheckRevAt_spec {m : Nat} {w : List OutSym} (Nb Kb p ww : Nat)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ)
    (h1 : ρ 1 = Nb) (h2 : ρ 2 = Kb) (h4 : ρ 4 = p) (h5 : ρ 5 = ww + 1)
    (h6 : ρ 6 = p + (ww + 1)) (h7 : ρ 7 = p + 2 * (ww + 1)) (h8 : ρ 8 = p + 5 * (ww + 1) + 1)
    (hw : 2 ≤ ww) (hNm : Nb + (ww + 1) ≤ m) (hKm : Kb + (ww + 1) ≤ m)
    (hpm : p + evenCheckSize ww ≤ m)
    (hNp : Nb + (ww + 1) ≤ p ∨ p + evenCheckSize ww ≤ Nb)
    (hKp : Kb + (ww + 1) ≤ p ∨ p + evenCheckSize ww ≤ Kb) :
    Runs w emitEvenCheckRevAt ρ pos ρ pos
      ((ww + 1) * (4224 * m + 760) + 5600 * m + 2700)
      (encodeQuantumGates (compile m (evenCheckFwd Nb Kb ww p).reverse)) := by
  have hsz : evenCheckSize ww = 8 * (ww + 1) + 8 := by
    unfold evenCheckSize ecOffAnd ecOffFl ecOffG2 ecOffG1 geqSize; omega
  have hgs : geqSize (ww + 1) = 3 * (ww + 1) + 1 := rfl
  have s1 := emitCCXLin_spec (m := m) (w := w) 4 4 4 5 (by decide) (by decide) (by decide) (by decide)
    8 6 8 4 8 7 ρ pos hz (by rw [h4, h5]; omega) (by rw [h4, h5]; omega) (by rw [h4, h5]; omega)
    (by rw [h4, h5]; omega) (by rw [h4, h5]; omega)
  have s2 := emitCCXLin_spec (m := m) (w := w) 4 4 4 5 (by decide) (by decide) (by decide) (by decide)
    8 5 8 3 8 6 ρ pos hz (by rw [h4, h5]; omega) (by rw [h4, h5]; omega) (by rw [h4, h5]; omega)
    (by rw [h4, h5]; omega) (by rw [h4, h5]; omega)
  have s3 := emitCXLin_spec (m := m) (w := w) 4 4 5 (by decide) (by decide) (by decide) 8 2 8 5
    ρ pos hz (by rw [h4, h5]; omega) (by rw [h4, h5]; omega) (by rw [h4, h5]; omega)
  have s4 := emitCXLin_spec (m := m) (w := w) 4 4 5 (by decide) (by decide) (by decide) 7 1 8 4
    ρ pos hz (by rw [h4, h5]; omega) (by rw [h4, h5]; omega) (by rw [h4, h5]; omega)
  have s5 := emitXLin_spec (m := m) (w := w) 4 5 (by decide) (by decide) 8 3
    ρ pos hz (by rw [h4, h5]; omega)
  have s6 := emitCXLin_spec (m := m) (w := w) 1 4 5 (by decide) (by decide) (by decide) 0 0 8 3
    ρ pos hz (by rw [h1, h5]; omega) (by rw [h4, h5]; omega) (by rw [h1, h4, h5]; omega)
  have s7 := emitCXLin_spec (m := m) (w := w) 4 4 5 (by decide) (by decide) (by decide) 4 0 8 2
    ρ pos hz (by rw [h4, h5]; omega) (by rw [h4, h5]; omega) (by rw [h4, h5]; omega)
  have s8 := emitGeqRevAt_spec (m := m) (w := w) 2 6 5 8 (by decide) (by decide) (by decide) (by decide)
    ρ pos hz (by rw [h2, h5]; omega) (by rw [h6, h5]; omega) (by rw [h8, h5]; omega)
    (by rw [h5]; omega) (by rw [h6, h8]; omega) (by rw [h2, h5, h8]; omega)
  have s9 := emitGeqRevAt_spec (m := m) (w := w) 1 4 5 7 (by decide) (by decide) (by decide) (by decide)
    ρ pos hz (by rw [h1, h5]; omega) (by rw [h4, h5]; omega) (by rw [h7, h5]; omega)
    (by rw [h5]; omega) (by rw [h4, h7]; omega) (by rw [h1, h5, h7]; omega)
  have s10 := emitXLin_spec (m := m) (w := w) 4 5 (by decide) (by decide) 1 1 ρ pos hz (by rw [h4, h5]; omega)
  have s11 := emitXOff_spec (m := m) (w := w) 4 (by decide) 2 ρ pos hz (by rw [h4]; omega)
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5
    (runs_seq s6 (runs_seq s7 (runs_seq s8 (runs_seq s9 (runs_seq s10 s11)))))))))
  rw [h1, h2, h4, h5, h6, h7, h8] at hseq
  have hout :
      encodeQuantumGates (compile m [AG.ccx (p + 8 * (ww + 1) + 6) (p + 8 * (ww + 1) + 4) (p + 8 * (ww + 1) + 7)]) ++
      (encodeQuantumGates (compile m [AG.ccx (p + 8 * (ww + 1) + 5) (p + 8 * (ww + 1) + 3) (p + 8 * (ww + 1) + 6)]) ++
      (encodeQuantumGates (compile m [AG.cx (p + 8 * (ww + 1) + 2) (p + 8 * (ww + 1) + 5)]) ++
      (encodeQuantumGates (compile m [AG.cx (p + 7 * (ww + 1) + 1) (p + 8 * (ww + 1) + 4)]) ++
      (encodeQuantumGates (compile m [AG.x (p + 8 * (ww + 1) + 3)]) ++
      (encodeQuantumGates (compile m [AG.cx (Nb + 0 * (ww + 1) + 0) (p + 8 * (ww + 1) + 3)]) ++
      (encodeQuantumGates (compile m [AG.cx (p + 4 * (ww + 1) + 0) (p + 8 * (ww + 1) + 2)]) ++
      (encodeQuantumGates (compile m (geqG Kb (p + (ww + 1)) (ww + 1) (p + 5 * (ww + 1) + 1)).reverse) ++
      (encodeQuantumGates (compile m (geqG Nb p (ww + 1) (p + 2 * (ww + 1))).reverse) ++
      (encodeQuantumGates (compile m [AG.x (p + 1 * (ww + 1) + 1)]) ++
       encodeQuantumGates (compile m [AG.x (p + 2)])))))))))) =
      encodeQuantumGates (compile m (evenCheckFwd Nb Kb ww p).reverse) := by
    obtain ⟨o4, o2, og1, og2, ofl, oand, _⟩ := ecOffsets ww p
    unfold evenCheckFwd
    rw [o4, o2, og1, og2, ofl, oand, andChainAux_three]
    have e1 : p + 2 * (ww + 1) + 2 * (ww + 1) = p + 4 * (ww + 1) := by omega
    have e2 : p + 5 * (ww + 1) + 1 + 2 * (ww + 1) = p + 7 * (ww + 1) + 1 := by omega
    have e3 : p + 8 * (ww + 1) + 2 + 1 = p + 8 * (ww + 1) + 3 := by omega
    have e4 : p + 8 * (ww + 1) + 2 + 2 = p + 8 * (ww + 1) + 4 := by omega
    have e5 : p + 8 * (ww + 1) + 5 + 1 = p + 8 * (ww + 1) + 6 := by omega
    have e6 : p + 8 * (ww + 1) + 5 + 2 = p + 8 * (ww + 1) + 7 := by omega
    rw [e1, e2, e3, e4, e5, e6]
    simp only [Nat.one_mul, Nat.zero_mul, Nat.add_zero, List.reverse_append, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.cons_append]
    simp only [← encodeQuantumGates_compile_append, List.cons_append, List.nil_append, List.append_assoc]
  rw [hout] at hseq
  refine runs_mono ?_ hseq
  clear s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 hseq hout
  have hmul : (ww + 1) * (2112 * m + 380) + (ww + 1) * (2112 * m + 380) =
      (ww + 1) * (4224 * m + 760) := by
    rw [← Nat.mul_add, show (2112 * m + 380) + (2112 * m + 380) = 4224 * m + 760 by omega]
  have hlin : (16 * 1 + 162) * m = 178 * m ∧ (16 * (4 + 8) + 276) * m = 468 * m ∧
      (16 * (0 + 8) + 276) * m = 404 * m ∧ (16 * 8 + 162) * m = 290 * m ∧
      (16 * (7 + 8) + 276) * m = 516 * m ∧ (16 * (8 + 8) + 276) * m = 532 * m ∧
      (16 * (8 + 8 + 8) + 390) * m = 774 * m := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl
  rw [hlin.1, hlin.2.1, hlin.2.2.1, hlin.2.2.2.1, hlin.2.2.2.2.1, hlin.2.2.2.2.2.1, hlin.2.2.2.2.2.2]
  omega

/-- Total wires for `evenFactorCheckFamily n`: `10 * n + 39`. -/
def ecTotal (n : Nat) : Nat := 10 * n + 39

/-- Ancilla count for `evenFactorCheckFamily n`: `9 * n + 39`. -/
def ecAnc (n : Nat) : Nat := 9 * n + 39

/-- Output wire for `evenFactorCheckFamily n`: `2 * n + 6`. -/
def ecOut (n : Nat) : Nat := 2 * n + 6

/-- Full `evenFactorCheckG` circuit family:
    `n ↦ evenFactorCheckG 0 (n + 3) (2 * n + 6) (n + 2) (2 * n + 7)`. -/
def evenFactorCheckFamily : QuantumFamily := fun n =>
  { ancillas := ecAnc n
    gates := compile (n + ecAnc n) (evenFactorCheckG 0 (n + 3) (2 * n + 6) (n + 2) (2 * n + 7))
    output := ⟨ecOut n, by unfold ecAnc ecOut; omega⟩ }

private def emitEvenHeaderSetup : Stmt 25 :=
  .seq (addLin 0 1 21 9 39)
  (.seq (addLin 0 2 21 2 6)
  (.seq (emitQHeader 1 2 22 23 24 25)
  (.seq (zeroReg 1)
  (.seq (zeroReg 2)
  (.seq (addLin 0 2 21 1 3)
  (.seq (addLin 0 3 21 2 6)
  (.seq (addLin 0 4 21 2 7)
  (.seq (addLin 0 5 21 1 3)
  (.seq (addLin 0 6 21 3 10)
  (.seq (addLin 0 7 21 4 13)
        (addLin 0 8 21 7 23)))))))))))

private theorem emitEvenHeaderSetup_spec (n : Nat) :
    ∃ ρ11,
      ZeroFrom 14 ρ11 ∧
      ρ11 1 = 0 ∧ ρ11 2 = n + 3 ∧ ρ11 3 = 2 * n + 6 ∧ ρ11 4 = 2 * n + 7 ∧
      ρ11 5 = (n + 2) + 1 ∧ ρ11 6 = (2 * n + 7) + ((n + 2) + 1) ∧
      ρ11 7 = (2 * n + 7) + 2 * ((n + 2) + 1) ∧ ρ11 8 = (2 * n + 7) + 5 * ((n + 2) + 1) + 1 ∧
      Runs [] emitEvenHeaderSetup (regs0 25 n) 0 ρ11 0 (3000 * n + 10000)
        (encodeHeader (ecAnc n) (ecOut n)) := by
  set ρ0 : Regs 25 := regs0 25 n
  have h0_0 : ρ0 0 = n := rfl
  have h0_z : ∀ i : Fin 26, i ≠ 0 → ρ0 i = 0 := fun i hi => by
    rcases i with ⟨v, hv⟩; simp only [ρ0, regs0]; exact ite_eq_right_iff.mpr (fun h => absurd (Fin.ext h) hi)
  have s1 := addLin_spec (w := []) (0 : Fin 26) 1 21 (by decide) (by decide) (by decide) 9 39 ρ0 0 (h0_z 21 (by decide))
  set ρ1 := setR ρ0 1 (ρ0 1 + 9 * ρ0 0 + 39)
  have s2 := addLin_spec (w := []) (0 : Fin 26) 2 21 (by decide) (by decide) (by decide) 2 6 ρ1 0
    (by simp [ρ1, setR_other, h0_z 21 (by decide)])
  set ρ2 := setR ρ1 2 (ρ1 2 + 2 * ρ1 0 + 6)
  have h2_1 : ρ2 1 = ecAnc n := by simp [ρ2, ρ1, setR_other, setR_same, h0_0, h0_z 1 (by decide), ecAnc]
  have h2_2 : ρ2 2 = ecOut n := by simp [ρ2, ρ1, setR_other, setR_same, h0_0, h0_z 2 (by decide), ecOut]
  have s3 := emitQHeader_spec (w := []) (1 : Fin 26) 2 22 23 24 25
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ2 0
    (by simp [ρ2, ρ1, setR_other, h0_z 22 (by decide)])
    (by simp [ρ2, ρ1, setR_other, h0_z 23 (by decide)])
    (by simp [ρ2, ρ1, setR_other, h0_z 24 (by decide)])
    (by simp [ρ2, ρ1, setR_other, h0_z 25 (by decide)])
  rw [h2_1, h2_2] at s3
  have s4 := zeroReg_spec (w := []) (1 : Fin 26) (ecAnc n) ρ2 0 h2_1
  set ρ3 := setR ρ2 1 0
  have s5 := zeroReg_spec (w := []) (2 : Fin 26) (ecOut n) ρ3 0 (by simp [ρ3, setR_other, h2_2])
  set ρ4 := setR ρ3 2 0
  have h4_0 : ρ4 0 = n := by simp [ρ4, ρ3, ρ2, ρ1, setR_other, h0_0]
  have h4_z : ∀ i : Fin 26, i ≠ 0 → ρ4 i = 0 := fun i hi => by
    by_cases h2 : i = 2
    · subst h2; simp [ρ4, setR_same]
    · by_cases h1 : i = 1
      · subst h1; simp [ρ4, ρ3, setR_other, setR_same]
      · simp [ρ4, ρ3, ρ2, ρ1, setR_other _ _ h2, setR_other _ _ h1, h0_z i hi]
  have s6 := addLin_spec (w := []) (0 : Fin 26) 2 21 (by decide) (by decide) (by decide) 1 3 ρ4 0 (h4_z 21 (by decide))
  set ρ5 := setR ρ4 2 (ρ4 2 + 1 * ρ4 0 + 3)
  have s7 := addLin_spec (w := []) (0 : Fin 26) 3 21 (by decide) (by decide) (by decide) 2 6 ρ5 0 (by simp [ρ5, setR_other, h4_z 21 (by decide)])
  set ρ6 := setR ρ5 3 (ρ5 3 + 2 * ρ5 0 + 6)
  have s8 := addLin_spec (w := []) (0 : Fin 26) 4 21 (by decide) (by decide) (by decide) 2 7 ρ6 0 (by simp [ρ6, ρ5, setR_other, h4_z 21 (by decide)])
  set ρ7 := setR ρ6 4 (ρ6 4 + 2 * ρ6 0 + 7)
  have s9 := addLin_spec (w := []) (0 : Fin 26) 5 21 (by decide) (by decide) (by decide) 1 3 ρ7 0 (by simp [ρ7, ρ6, ρ5, setR_other, h4_z 21 (by decide)])
  set ρ8 := setR ρ7 5 (ρ7 5 + 1 * ρ7 0 + 3)
  have s10 := addLin_spec (w := []) (0 : Fin 26) 6 21 (by decide) (by decide) (by decide) 3 10 ρ8 0 (by simp [ρ8, ρ7, ρ6, ρ5, setR_other, h4_z 21 (by decide)])
  set ρ9 := setR ρ8 6 (ρ8 6 + 3 * ρ8 0 + 10)
  have s11 := addLin_spec (w := []) (0 : Fin 26) 7 21 (by decide) (by decide) (by decide) 4 13 ρ9 0 (by simp [ρ9, ρ8, ρ7, ρ6, ρ5, setR_other, h4_z 21 (by decide)])
  set ρ10 := setR ρ9 7 (ρ9 7 + 4 * ρ9 0 + 13)
  have s12 := addLin_spec (w := []) (0 : Fin 26) 8 21 (by decide) (by decide) (by decide) 7 23 ρ10 0 (by simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, setR_other, h4_z 21 (by decide)])
  set ρ11 := setR ρ10 8 (ρ10 8 + 7 * ρ10 0 + 23)
  have h0_1 : ρ1 0 = n := by simp [ρ1, setR_other, h0_0]
  have h0_5 : ρ5 0 = n := by simp [ρ5, setR_other, h4_0]
  have h0_6 : ρ6 0 = n := by simp [ρ6, setR_other, h0_5]
  have h0_7 : ρ7 0 = n := by simp [ρ7, setR_other, h0_6]
  have h0_8 : ρ8 0 = n := by simp [ρ8, setR_other, h0_7]
  have h0_9 : ρ9 0 = n := by simp [ρ9, setR_other, h0_8]
  have h0_10 : ρ10 0 = n := by simp [ρ10, setR_other, h0_9]
  have h11_z : ZeroFrom 14 ρ11 := fun i hi => by
    have hne : i ≠ 8 ∧ i ≠ 7 ∧ i ≠ 6 ∧ i ≠ 5 ∧ i ≠ 4 ∧ i ≠ 3 ∧ i ≠ 2 ∧ i ≠ 0 :=
      ⟨fin_ne_of_gt (Nat.lt_of_lt_of_le (by decide) hi), fin_ne_of_gt (Nat.lt_of_lt_of_le (by decide) hi),
       fin_ne_of_gt (Nat.lt_of_lt_of_le (by decide) hi), fin_ne_of_gt (Nat.lt_of_lt_of_le (by decide) hi),
       fin_ne_of_gt (Nat.lt_of_lt_of_le (by decide) hi), fin_ne_of_gt (Nat.lt_of_lt_of_le (by decide) hi),
       fin_ne_of_gt (Nat.lt_of_lt_of_le (by decide) hi), fin_ne_of_gt (Nat.lt_of_lt_of_le (by decide) hi)⟩
    simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, setR_other, hne, h4_z i hne.2.2.2.2.2.2.2]
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5
    (runs_seq s6 (runs_seq s7 (runs_seq s8 (runs_seq s9 (runs_seq s10 (runs_seq s11 s12))))))))))
  simp only [List.nil_append, List.append_nil] at hseq
  rw [h0_0, h0_1, h4_0, h0_5, h0_6, h0_7, h0_8, h0_9, h0_10] at hseq
  refine ⟨ρ11, h11_z,
    by simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, setR_other, h4_z 1 (by decide)],
    by simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, setR_other, setR_same, h4_0, h4_z 2 (by decide)],
    by simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, setR_other, setR_same, h4_0, h4_z 3 (by decide)],
    by simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, setR_other, setR_same, h4_0, h4_z 4 (by decide)],
    by simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, setR_other, setR_same, h4_0, h4_z 5 (by decide)],
    by simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, setR_other, setR_same, h4_0, h4_z 6 (by decide)]; omega,
    by simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, setR_other, setR_same, h4_0, h4_z 7 (by decide)]; omega,
    by simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, setR_other, setR_same, h4_0, h4_z 8 (by decide)]; omega,
    runs_mono (by clear s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 hseq; unfold ecAnc ecOut; omega) hseq⟩

/-- Complete `RM.Stmt 25` emitter for `evenFactorCheckFamily`. -/
def emitEvenFactorCheckFamily : Stmt 25 :=
  .seq emitEvenHeaderSetup
  (.seq emitEvenCheckFwdAt
  (.seq (emitCXLin 4 3 5 8 7 0 0)
        emitEvenCheckRevAt))

private theorem ec_k4224 : 4224 * 39 ≤ 170 * 1000 := by
  have : 4224 ≤ 43 * 100 := by omega
  calc 4224 * 39 ≤ (43 * 100) * 39 := Nat.mul_le_mul_right 39 this
    _ = (43 * 39) * 100 := by rw [Nat.mul_right_comm]
    _ ≤ 1700 * 100 := Nat.mul_le_mul_right 100 (by omega)
    _ = 170 * 1000 := by rw [show (1700 : Nat) = 170 * 10 from rfl, Nat.mul_assoc]

private theorem ec_k5300 : 5300 * 39 ≤ 210 * 1000 := by
  have : 5300 = 53 * 100 := by omega
  calc 5300 * 39 = (53 * 100) * 39 := by rw [this]
    _ = (53 * 39) * 100 := by rw [Nat.mul_right_comm]
    _ ≤ 2100 * 100 := Nat.mul_le_mul_right 100 (by omega)
    _ = 210 * 1000 := by rw [show (2100 : Nat) = 210 * 10 from rfl, Nat.mul_assoc]

private theorem ec_k5600 : 5600 * 39 ≤ 220 * 1000 := by
  have : 5600 = 56 * 100 := by omega
  calc 5600 * 39 = (56 * 100) * 39 := by rw [this]
    _ = (56 * 39) * 100 := by rw [Nat.mul_right_comm]
    _ ≤ 2200 * 100 := Nat.mul_le_mul_right 100 (by omega)
    _ = 220 * 1000 := by rw [show (2200 : Nat) = 220 * 10 from rfl, Nat.mul_assoc]

private theorem ec_k404 : 404 * 39 ≤ 20 * 1000 := by
  have : 404 ≤ 5 * 100 := by omega
  calc 404 * 39 ≤ (5 * 100) * 39 := Nat.mul_le_mul_right 39 this
    _ = (5 * 39) * 100 := by rw [Nat.mul_right_comm]
    _ ≤ 200 * 100 := Nat.mul_le_mul_right 100 (by omega)
    _ = 20 * 1000 := by rw [show (200 : Nat) = 20 * 10 from rfl, Nat.mul_assoc]

private theorem ec_sum_le (a b c d e f g h j S : Nat)
    (ha : a ≤ 10 * S) (hb : b ≤ 600 * S) (hc : c ≤ 210 * S) (hd : d ≤ 3 * S)
    (he : e ≤ 20 * S) (hf : f ≤ 1 * S) (hg : g ≤ 600 * S) (hh : h ≤ 220 * S) (hj : j ≤ 3 * S) :
    a + ((b + c + d) + ((e + f) + (g + h + j))) ≤ 2000 * S := by
  omega

private theorem ec_cost_bound (n : Nat) :
    (3000 * n + 10000) +
      (((n + 2 + 1) * (4224 * (10 * n + 39) + 740) + 5300 * (10 * n + 39) + 2500) +
       (((16 * (8 + 0) + 276) * (10 * n + 39) + 10 * (8 + 0) + 2 * (7 + 0) + 80) +
        ((n + 2 + 1) * (4224 * (10 * n + 39) + 760) + 5600 * (10 * n + 39) + 2700))) ≤
      2000000 * (n + 1) ^ 2 := by
  set m := n + 1
  have hm_pos : 1 ≤ m := Nat.succ_pos n
  have hm_le_sq : m ≤ m ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right m hm_pos
  have h1_le_sq : 1 ≤ m ^ 2 := Nat.le_trans hm_pos hm_le_sq
  have hlin : 10 * n + 39 ≤ 39 * m := by dsimp [m]; omega
  set S := 1000 * m ^ 2
  have hkm : 1000 * m ≤ S := Nat.mul_le_mul_left 1000 hm_le_sq
  have hk1 : 1000 ≤ S := Nat.le_trans (by omega : 1000 ≤ 1000 * 1) (Nat.mul_le_mul_left 1000 h1_le_sq)
  have h4224 : 4224 * (10 * n + 39) + 760 ≤ 200 * (1000 * m) := by
    have ha : 4224 * (10 * n + 39) ≤ 170 * (1000 * m) := by
      have h1 : 4224 * (10 * n + 39) ≤ (4224 * 39) * m := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 4224 hlin
      exact Nat.le_trans h1 (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right m ec_k4224)
    have hb : 760 ≤ 30 * (1000 * m) :=
      Nat.le_trans (by omega : 760 ≤ 30 * (1000 * 1))
        (Nat.mul_le_mul_left 30 (Nat.mul_le_mul_left 1000 hm_pos))
    calc 4224 * (10 * n + 39) + 760
        ≤ 170 * (1000 * m) + 30 * (1000 * m) := Nat.add_le_add ha hb
      _ = (170 + 30) * (1000 * m) := (Nat.add_mul 170 30 (1000 * m)).symm
      _ = 200 * (1000 * m) := rfl
  have h3_200 : (3 * m) * (200 * (1000 * m)) = 600 * S := by
    dsimp [S]
    rw [Nat.pow_two]
    calc (3 * m) * (200 * (1000 * m))
        = (3 * 200) * (m * (1000 * m)) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm m 200 (1000 * m), ← Nat.mul_assoc]
      _ = 600 * (1000 * (m * m)) := by
          rw [Nat.mul_left_comm m 1000 m]
  have hn3 : n + 2 + 1 ≤ 3 * m := by dsimp [m]; omega
  have hmul1 : (n + 2 + 1) * (4224 * (10 * n + 39) + 740) ≤ 600 * S :=
    Nat.le_trans (Nat.mul_le_mul hn3 (Nat.le_trans (Nat.add_le_add_left (by omega) _) h4224))
      (Nat.le_of_eq h3_200)
  have hmul2 : (n + 2 + 1) * (4224 * (10 * n + 39) + 760) ≤ 600 * S :=
    Nat.le_trans (Nat.mul_le_mul hn3 h4224) (Nat.le_of_eq h3_200)
  have hlin53 : 5300 * (10 * n + 39) ≤ 210 * S := by
    have h1 : 5300 * (10 * n + 39) ≤ (5300 * 39) * m := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 5300 hlin
    exact Nat.le_trans h1 (Nat.le_trans (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right m ec_k5300)
      (Nat.mul_le_mul_left 210 hkm))
  have hlin56 : 5600 * (10 * n + 39) ≤ 220 * S := by
    have h1 : 5600 * (10 * n + 39) ≤ (5600 * 39) * m := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 5600 hlin
    exact Nat.le_trans h1 (Nat.le_trans (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right m ec_k5600)
      (Nat.mul_le_mul_left 220 hkm))
  have hlin4 : (16 * (8 + 0) + 276) * (10 * n + 39) ≤ 20 * S := by
    have h404 : 16 * (8 + 0) + 276 = 404 := by omega
    rw [h404]
    have h1 : 404 * (10 * n + 39) ≤ (404 * 39) * m := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 404 hlin
    exact Nat.le_trans h1 (Nat.le_trans (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right m ec_k404)
      (Nat.mul_le_mul_left 20 hkm))
  have hhdr : 3000 * n + 10000 ≤ 10 * S := by
    have : 3000 * n + 10000 ≤ 10 * (1000 * m) := by dsimp [m]; omega
    exact Nat.le_trans this (Nat.mul_le_mul_left 10 hkm)
  have hc1 : 2500 ≤ 3 * S := Nat.le_trans (by omega : 2500 ≤ 3 * 1000) (Nat.mul_le_mul_left 3 hk1)
  have hc2 : 10 * (8 + 0) + 2 * (7 + 0) + 80 ≤ 1 * S :=
    Nat.le_trans (by omega : 10 * (8 + 0) + 2 * (7 + 0) + 80 ≤ 1 * 1000) (Nat.mul_le_mul_left 1 hk1)
  have hc3 : 2700 ≤ 3 * S := Nat.le_trans (by omega : 2700 ≤ 3 * 1000) (Nat.mul_le_mul_left 3 hk1)
  have hgoal : 2000 * S = 2000000 * m ^ 2 := by
    dsimp [S]; rw [← Nat.mul_assoc]
  rw [← hgoal]
  have hre : ((16 * (8 + 0) + 276) * (10 * n + 39) + 10 * (8 + 0) + 2 * (7 + 0) + 80) =
      (16 * (8 + 0) + 276) * (10 * n + 39) + (10 * (8 + 0) + 2 * (7 + 0) + 80) := by
    simp only [Nat.add_assoc]
  rw [hre]
  exact ec_sum_le _ _ _ _ _ _ _ _ _ S hhdr hmul1 hlin53 hc1 hlin4 hc2 hmul2 hlin56 hc3

/-- **PROVED (zero `sorry`).** The clean-ancilla reversible even-factor check family
    `evenFactorCheckFamily` (`Stage4.GcdAG.evenFactorCheckG 0 (n+3) (2*n+6) (n+2) (2*n+7)`,
    `10*n + 39` qubits) is polynomial-time uniform (`PUniformQuantum evenFactorCheckFamily`)
    in `O(n ^ 2)` register-machine steps (`≤ 2000000 * (n + 1) ^ 2`). -/
theorem evenFactorCheckFamily_pUniform : PUniformQuantum evenFactorCheckFamily := by
  unfold PUniformQuantum
  refine polyTime_of_rm emitEvenFactorCheckFamily
    (fun n => encodeQuantumCircuit (evenFactorCheckFamily n))
    (fun n => 2000000 * (n + 1) ^ 2)
    (⟨2000000, 2, fun _ => Nat.le_refl _⟩)
    (fun n => by
      obtain ⟨ρ11, h11_z, h11_1, h11_2, h11_3, h11_4, h11_5, h11_6, h11_7, h11_8, sHdr⟩ :=
        emitEvenHeaderSetup_spec n
      have hsz : evenCheckSize (n + 2) = 8 * n + 32 := by
        unfold evenCheckSize ecOffAnd ecOffFl ecOffG2 ecOffG1 geqSize; omega
      have htot : n + ecAnc n = ecTotal n := by unfold ecAnc ecTotal; omega
      have s13 := emitEvenCheckFwdAt_spec (m := ecTotal n) (w := []) 0 (n + 3) (2 * n + 7) (n + 2)
        ρ11 0 h11_z h11_1 h11_2 h11_4 h11_5 h11_6 h11_7 h11_8 (by omega)
        (by unfold ecTotal; omega) (by unfold ecTotal; omega) (by unfold ecTotal; omega)
        (by omega) (by omega)
      have s14 := emitCXLin_spec (m := ecTotal n) (w := []) 4 3 5 (by decide) (by decide) (by decide) 8 7 0 0
        ρ11 0 h11_z (by rw [h11_4, h11_5]; unfold ecTotal; omega)
        (by rw [h11_3, h11_5]; unfold ecTotal; omega) (by rw [h11_3, h11_4, h11_5]; omega)
      have s15 := emitEvenCheckRevAt_spec (m := ecTotal n) (w := []) 0 (n + 3) (2 * n + 7) (n + 2)
        ρ11 0 h11_z h11_1 h11_2 h11_4 h11_5 h11_6 h11_7 h11_8 (by omega)
        (by unfold ecTotal; omega) (by unfold ecTotal; omega) (by unfold ecTotal; omega)
        (by omega) (by omega)
      have hseq := runs_seq sHdr (runs_seq s13 (runs_seq s14 s15))
      rw [h11_3, h11_4, h11_5] at hseq
      have hout :
          encodeHeader (ecAnc n) (ecOut n) ++
            (encodeQuantumGates (compile (ecTotal n) (evenCheckFwd 0 (n + 3) (n + 2) (2 * n + 7))) ++
            (encodeQuantumGates (compile (ecTotal n)
              [AG.cx (2 * n + 7 + 8 * (n + 2 + 1) + 7) (2 * n + 6 + 0 * (n + 2 + 1) + 0)]) ++
             encodeQuantumGates (compile (ecTotal n) (evenCheckFwd 0 (n + 3) (n + 2) (2 * n + 7)).reverse))) =
          encodeQuantumCircuit (evenFactorCheckFamily n) := by
        unfold encodeQuantumCircuit evenFactorCheckFamily
        dsimp only
        rw [htot]
        unfold evenFactorCheckG
        have hcx : (2 * n + 7) + ecOffAnd (n + 2) + 2 = 2 * n + 7 + 8 * (n + 2 + 1) + 7 := by
          unfold ecOffAnd ecOffFl ecOffG2 ecOffG1 geqSize; omega
        rw [hcx]
        simp only [Nat.zero_mul, Nat.add_zero, encodeQuantumGates_compile_append, List.append_assoc]
      rw [hout] at hseq
      refine ⟨ρ11, 0, ?_⟩
      exact runs_mono (ec_cost_bound n) hseq)


/-! ## 4. Linear-Offset Leaf Emitters (copyG, notG, ccopyG, selG, modaddG, geqG, divStepG) -/

/-- Load `ρ rB + c * ρ rW + d` into zeroed scratch register `dst` (using zeroed `tmp`). -/
def loadLin (rB rW dst tmp : Fin 26) (c d : Nat) : Stmt 25 :=
  .seq (addCopies rB dst tmp 1)
  (.seq (addCopies rW dst tmp c)
        (addIncs dst d))

theorem loadLin_spec {m : Nat} {w : List OutSym} (rB rW dst tmp : Fin 26)
    (hB : rB.val < 14) (hW : rW.val < 14) (hdst : 14 ≤ dst.val) (htmp : 14 ≤ tmp.val)
    (hdt : dst ≠ tmp) (c d : Nat) (ρ : Regs 25) (pos : Nat)
    (hd0 : ρ dst = 0) (ht0 : ρ tmp = 0) (hBm : ρ rB ≤ m) (hWm : ρ rW ≤ m) :
    Runs w (loadLin rB rW dst tmp c d) ρ pos
      (setR ρ dst (ρ rB + c * ρ rW + d)) pos
      ((16 * c + 16) * m + 10 * c + 2 * d + 13) [] := by
  have hBd : rB ≠ dst := fin_ne_of_lt (Nat.lt_of_lt_of_le hB hdst)
  have hBt : rB ≠ tmp := fin_ne_of_lt (Nat.lt_of_lt_of_le hB htmp)
  have hWd : rW ≠ dst := fin_ne_of_lt (Nat.lt_of_lt_of_le hW hdst)
  have hWt : rW ≠ tmp := fin_ne_of_lt (Nat.lt_of_lt_of_le hW htmp)
  have h1 := addCopies_spec (w := w) rB dst tmp hBd hBt hdt 1 ρ pos ht0
  set ρ1 := setR ρ dst (ρ dst + 1 * ρ rB)
  have hρ1W : ρ1 rW = ρ rW := setR_other _ _ hWd
  have hρ1t : ρ1 tmp = 0 := by simp [ρ1, setR_other _ _ hdt.symm, ht0]
  have h2 := addCopies_spec (w := w) rW dst tmp hWd hWt hdt c ρ1 pos hρ1t
  set ρ2 := setR ρ1 dst (ρ1 dst + c * ρ1 rW)
  have h3 := addIncs_spec (w := w) dst d ρ2 pos
  have hseq := runs_seq h1 (runs_seq h2 h3)
  have hfin : setR ρ2 dst (ρ2 dst + d) = setR ρ dst (ρ rB + c * ρ rW + d) := by
    funext i
    by_cases hi : i = dst
    · subst hi; simp [ρ2, ρ1, setR_same, hd0, setR_other _ _ hWd, Nat.one_mul, Nat.zero_add]
    · simp [ρ2, ρ1, setR_other _ _ hi]
  rw [hfin] at hseq
  simp only [List.append_nil] at hseq
  have hm1 : 1 * (16 * ρ rB + 10) ≤ 16 * m + 10 := by omega
  have hm2 : c * (16 * ρ1 rW + 10) ≤ 16 * c * m + 10 * c := by
    rw [hρ1W]; exact mul_lin_bound c (ρ rW) m hWm
  have hsum : (16 * c + 16) * m = 16 * c * m + 16 * m := by
    rw [Nat.add_mul]
  exact runs_mono (by omega) hseq

/-- State-preserving `copyG (ρ rS + cs * ρ rW + ds) (ρ rD + cd * ρ rW + dd) (ρ rW)`. -/
def emitCopyLin (rS rD rW : Fin 26) (cs ds cd dd : Nat) : Stmt 25 :=
  .seq (loadLin rS rW 14 21 cs ds)
  (.seq (loadLin rD rW 15 21 cd dd)
  (.seq (addCopies rW 16 21 1)
  (.seq (emitCopyG 16 14 15 22 23 24 25)
        zeroTier3)))

theorem emitCopyLin_spec {m : Nat} {w : List OutSym} (rS rD rW : Fin 26)
    (hS : rS.val < 14) (hD : rD.val < 14) (hW : rW.val < 14)
    (cs ds cd dd : Nat) (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ)
    (hsm : ρ rS + cs * ρ rW + ds + ρ rW ≤ m) (hdm : ρ rD + cd * ρ rW + dd + ρ rW ≤ m)
    (hsd : ρ rS + cs * ρ rW + ds ≠ ρ rD + cd * ρ rW + dd) :
    Runs w (emitCopyLin rS rD rW cs ds cd dd) ρ pos ρ pos
      (ρ rW * (192 * m + 27) + (16 * (cs + cd) + 96) * m + 10 * (cs + cd) + 2 * (ds + dd) + 70)
      (encodeQuantumGates (compile m
        (copyG (ρ rS + cs * ρ rW + ds) (ρ rD + cd * ρ rW + dd) (ρ rW)))) := by
  have h1 := loadLin_spec (m := m) (w := w) rS rW 14 21 hS hW (by decide) (by decide) (by decide)
    cs ds ρ pos (hz 14 (by decide)) (hz 21 (by decide)) (by omega) (by omega)
  set ρ1 := setR ρ 14 (ρ rS + cs * ρ rW + ds)
  have hρ1D : ρ1 rD = ρ rD := setR_other_of_lt14 _ _ _ (by decide) rD hD
  have hρ1W : ρ1 rW = ρ rW := setR_other_of_lt14 _ _ _ (by decide) rW hW
  have h2 := loadLin_spec (m := m) (w := w) rD rW 15 21 hD hW (by decide) (by decide) (by decide)
    cd dd ρ1 pos (by simp [ρ1, setR_other, hz 15 (by decide)])
    (by simp [ρ1, setR_other, hz 21 (by decide)]) (by omega) (by omega)
  set ρ2 := setR ρ1 15 (ρ1 rD + cd * ρ1 rW + dd)
  have hρ2W : ρ2 rW = ρ rW := by simp only [ρ2]; rw [setR_other_of_lt14 _ _ _ (by decide) rW hW, hρ1W]
  have h3 := addCopies_spec (w := w) rW 16 21
    (fin_ne_of_lt (Nat.lt_trans hW (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hW (by decide))) (by decide) 1 ρ2 pos
    (by simp [ρ2, ρ1, setR_other, hz 21 (by decide)])
  set ρ3 := setR ρ2 16 (ρ2 16 + 1 * ρ2 rW)
  have hρ3_14 : ρ3 14 = ρ rS + cs * ρ rW + ds := by
    simp [ρ3, ρ2, ρ1, setR_other, setR_same]
  have hρ3_15 : ρ3 15 = ρ rD + cd * ρ rW + dd := by
    simp [ρ3, ρ2, setR_other, setR_same, hρ1D, hρ1W]
  have hρ3_16 : ρ3 16 = ρ rW := by
    simp [ρ3, ρ2, ρ1, setR_same, setR_other, hz 16 (by decide), hρ2W]
  have h4 := emitCopyG_spec (m := m) (w := w) 16 14 15 22 23 24 25
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ρ rW) (ρ rS + cs * ρ rW + ds) (ρ rD + cd * ρ rW + dd) hsm hdm hsd
    ρ3 pos hρ3_16 hρ3_14 hρ3_15
    (by simp [ρ3, ρ2, ρ1, setR_other, hz 22 (by decide)])
    (by simp [ρ3, ρ2, ρ1, setR_other, hz 23 (by decide)])
    (by simp [ρ3, ρ2, ρ1, setR_other, hz 24 (by decide)])
    (by simp [ρ3, ρ2, ρ1, setR_other, hz 25 (by decide)])
  set ρ4 := setR (setR (setR ρ3 14 (ρ rS + cs * ρ rW + ds + ρ rW))
    15 (ρ rD + cd * ρ rW + dd + ρ rW)) 16 0
  have h5 := zeroTier3_spec (w := w) ρ ρ4 pos m hz
    (fun i hi => by have h := t3_ne_lt14 i hi; simp [ρ4, ρ3, ρ2, ρ1, setR_other, h])
    (fun i hi => by have h := t3_ne_ge22 i hi; simp [ρ4, ρ3, ρ2, ρ1, setR_other, h, hz i (by omega)])
    (fun i hi1 hi2 => by
      rcases i with ⟨v, hv⟩; dsimp only at hi1 hi2
      have : v = 14 ∨ v = 15 ∨ v = 16 ∨ v = 17 ∨ v = 18 ∨ v = 19 ∨ v = 20 ∨ v = 21 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [ρ4, setR_same, setR_other]; omega
      · simp [ρ4, setR_same, setR_other]; omega
      · simp [ρ4, setR_same]
      · simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 17 (by decide)]
      · simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 18 (by decide)]
      · simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 19 (by decide)]
      · simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 20 (by decide)]
      · simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 21 (by decide)])
  have hseq := runs_seq h1 (runs_seq h2 (runs_seq h3 (runs_seq h4 h5)))
  simp only [List.nil_append, List.append_nil] at hseq
  rw [hρ2W] at hseq
  have hmul : ρ rW * (96 * (ρ rS + cs * ρ rW + ds + ρ rW) + 96 * (ρ rD + cd * ρ rW + dd + ρ rW) + 27) ≤
      ρ rW * (192 * m + 27) := Nat.mul_le_mul_left _ (by omega)
  have hm_sum : (16 * cs + 16) * m + (16 * cd + 16) * m + 16 * m + 48 * m =
      (16 * (cs + cd) + 96) * m := by
    rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]; congr 1; omega
  exact runs_mono (by omega) hseq

/-- State-preserving `(copyG ...).reverse`. -/
def emitCopyLinRev (rS rD rW : Fin 26) (cs ds cd dd : Nat) : Stmt 25 :=
  .seq (loadLin rS rW 14 21 (cs + 1) ds)
  (.seq (loadLin rD rW 15 21 (cd + 1) dd)
  (.seq (addCopies rW 16 21 1)
  (.seq (emitCopyGRev 16 14 15 22 23 24 25)
        zeroTier3)))

theorem emitCopyLinRev_spec {m : Nat} {w : List OutSym} (rS rD rW : Fin 26)
    (hS : rS.val < 14) (hD : rD.val < 14) (hW : rW.val < 14)
    (cs ds cd dd : Nat) (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ)
    (hsm : ρ rS + cs * ρ rW + ds + ρ rW ≤ m) (hdm : ρ rD + cd * ρ rW + dd + ρ rW ≤ m)
    (hsd : ρ rS + cs * ρ rW + ds ≠ ρ rD + cd * ρ rW + dd) :
    Runs w (emitCopyLinRev rS rD rW cs ds cd dd) ρ pos ρ pos
      (ρ rW * (192 * m + 40) + (16 * (cs + cd) + 128) * m + 10 * (cs + cd) + 2 * (ds + dd) + 90)
      (encodeQuantumGates (compile m
        (copyG (ρ rS + cs * ρ rW + ds) (ρ rD + cd * ρ rW + dd) (ρ rW)).reverse)) := by
  have h1 := loadLin_spec (m := m) (w := w) rS rW 14 21 hS hW (by decide) (by decide) (by decide)
    (cs + 1) ds ρ pos (hz 14 (by decide)) (hz 21 (by decide)) (by omega) (by omega)
  set ρ1 := setR ρ 14 (ρ rS + (cs + 1) * ρ rW + ds)
  have hρ1D : ρ1 rD = ρ rD := setR_other_of_lt14 _ _ _ (by decide) rD hD
  have hρ1W : ρ1 rW = ρ rW := setR_other_of_lt14 _ _ _ (by decide) rW hW
  have h2 := loadLin_spec (m := m) (w := w) rD rW 15 21 hD hW (by decide) (by decide) (by decide)
    (cd + 1) dd ρ1 pos (by simp [ρ1, setR_other, hz 15 (by decide)])
    (by simp [ρ1, setR_other, hz 21 (by decide)]) (by omega) (by omega)
  set ρ2 := setR ρ1 15 (ρ1 rD + (cd + 1) * ρ1 rW + dd)
  have hρ2W : ρ2 rW = ρ rW := by simp only [ρ2]; rw [setR_other_of_lt14 _ _ _ (by decide) rW hW, hρ1W]
  have h3 := addCopies_spec (w := w) rW 16 21
    (fin_ne_of_lt (Nat.lt_trans hW (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hW (by decide))) (by decide) 1 ρ2 pos
    (by simp [ρ2, ρ1, setR_other, hz 21 (by decide)])
  set ρ3 := setR ρ2 16 (ρ2 16 + 1 * ρ2 rW)
  have hρ3_14 : ρ3 14 = ρ rS + cs * ρ rW + ds + ρ rW := by
    simp [ρ3, ρ2, ρ1, setR_other, setR_same, Nat.add_mul, Nat.one_mul]; omega
  have hρ3_15 : ρ3 15 = ρ rD + cd * ρ rW + dd + ρ rW := by
    simp [ρ3, ρ2, setR_other, setR_same, hρ1D, hρ1W, Nat.add_mul, Nat.one_mul]; omega
  have hρ3_16 : ρ3 16 = ρ rW := by
    simp [ρ3, ρ2, ρ1, setR_same, setR_other, hz 16 (by decide), hρ2W]
  have h4 := emitCopyGRev_spec (m := m) (w := w) 16 14 15 22 23 24 25
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ρ rW) (ρ rS + cs * ρ rW + ds) (ρ rD + cd * ρ rW + dd) hsm hdm hsd
    ρ3 pos hρ3_16 hρ3_14 hρ3_15
    (by simp [ρ3, ρ2, ρ1, setR_other, hz 22 (by decide)])
    (by simp [ρ3, ρ2, ρ1, setR_other, hz 23 (by decide)])
    (by simp [ρ3, ρ2, ρ1, setR_other, hz 24 (by decide)])
    (by simp [ρ3, ρ2, ρ1, setR_other, hz 25 (by decide)])
  set ρ4 := setR (setR (setR ρ3 16 0) 14 (ρ rS + cs * ρ rW + ds)) 15 (ρ rD + cd * ρ rW + dd)
  have h5 := zeroTier3_spec (w := w) ρ ρ4 pos m hz
    (fun i hi => by have h := t3_ne_lt14 i hi; simp [ρ4, ρ3, ρ2, ρ1, setR_other, h])
    (fun i hi => by have h := t3_ne_ge22 i hi; simp [ρ4, ρ3, ρ2, ρ1, setR_other, h, hz i (by omega)])
    (fun i hi1 hi2 => by
      rcases i with ⟨v, hv⟩; dsimp only at hi1 hi2
      have : v = 14 ∨ v = 15 ∨ v = 16 ∨ v = 17 ∨ v = 18 ∨ v = 19 ∨ v = 20 ∨ v = 21 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [ρ4, setR_same, setR_other]; omega
      · simp [ρ4, setR_same]; omega
      · simp [ρ4, setR_same, setR_other]
      · simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 17 (by decide)]
      · simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 18 (by decide)]
      · simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 19 (by decide)]
      · simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 20 (by decide)]
      · simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 21 (by decide)])
  have hseq := runs_seq h1 (runs_seq h2 (runs_seq h3 (runs_seq h4 h5)))
  simp only [List.nil_append, List.append_nil] at hseq
  rw [hρ2W] at hseq
  have hmul : ρ rW * (96 * (ρ rS + cs * ρ rW + ds + ρ rW) + 96 * (ρ rD + cd * ρ rW + dd + ρ rW) + 40) ≤
      ρ rW * (192 * m + 40) := Nat.mul_le_mul_left _ (by omega)
  have hm_sum : (16 * (cs + 1) + 16) * m + (16 * (cd + 1) + 16) * m + 16 * m + 48 * m =
      (16 * (cs + cd) + 128) * m := by
    rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]; congr 1; omega
  exact runs_mono (by omega) hseq

/-- State-preserving `notG (ρ rD + cd * ρ rW + dd) (ρ rW)`. -/
def emitNotLin (rD rW : Fin 26) (cd dd : Nat) : Stmt 25 :=
  .seq (loadLin rD rW 14 21 cd dd)
  (.seq (addCopies rW 15 21 1)
  (.seq (emitNotG 15 14 22 23 24 25)
        zeroTier3))

theorem emitNotLin_spec {m : Nat} {w : List OutSym} (rD rW : Fin 26)
    (hD : rD.val < 14) (hW : rW.val < 14) (cd dd : Nat)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ)
    (hdm : ρ rD + cd * ρ rW + dd + ρ rW ≤ m) :
    Runs w (emitNotLin rD rW cd dd) ρ pos ρ pos
      (ρ rW * (96 * m + 17) + (16 * cd + 80) * m + 10 * cd + 2 * dd + 50)
      (encodeQuantumGates (compile m (notG (ρ rD + cd * ρ rW + dd) (ρ rW)))) := by
  have h1 := loadLin_spec (m := m) (w := w) rD rW 14 21 hD hW (by decide) (by decide) (by decide)
    cd dd ρ pos (hz 14 (by decide)) (hz 21 (by decide)) (by omega) (by omega)
  set ρ1 := setR ρ 14 (ρ rD + cd * ρ rW + dd)
  have hρ1W : ρ1 rW = ρ rW := setR_other_of_lt14 _ _ _ (by decide) rW hW
  have h2 := addCopies_spec (w := w) rW 15 21
    (fin_ne_of_lt (Nat.lt_trans hW (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hW (by decide))) (by decide) 1 ρ1 pos
    (by simp [ρ1, setR_other, hz 21 (by decide)])
  set ρ2 := setR ρ1 15 (ρ1 15 + 1 * ρ1 rW)
  have hρ2_14 : ρ2 14 = ρ rD + cd * ρ rW + dd := by simp [ρ2, ρ1, setR_other, setR_same]
  have hρ2_15 : ρ2 15 = ρ rW := by simp [ρ2, ρ1, setR_same, setR_other, hz 15 (by decide), hρ1W]
  have h3 := emitNotG_spec (m := m) (w := w) 15 14 22 23 24 25
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (ρ rW) (ρ rD + cd * ρ rW + dd) hdm ρ2 pos hρ2_15 hρ2_14
    (by simp [ρ2, ρ1, setR_other, hz 22 (by decide)])
    (by simp [ρ2, ρ1, setR_other, hz 23 (by decide)])
    (by simp [ρ2, ρ1, setR_other, hz 24 (by decide)])
    (by simp [ρ2, ρ1, setR_other, hz 25 (by decide)])
  set ρ3 := setR (setR ρ2 14 (ρ rD + cd * ρ rW + dd + ρ rW)) 15 0
  have h4 := zeroTier3_spec (w := w) ρ ρ3 pos m hz
    (fun i hi => by have h := t3_ne_lt14 i hi; simp [ρ3, ρ2, ρ1, setR_other, h])
    (fun i hi => by have h := t3_ne_ge22 i hi; simp [ρ3, ρ2, ρ1, setR_other, h, hz i (by omega)])
    (fun i hi1 hi2 => by
      rcases i with ⟨v, hv⟩; dsimp only at hi1 hi2
      have : v = 14 ∨ v = 15 ∨ v = 16 ∨ v = 17 ∨ v = 18 ∨ v = 19 ∨ v = 20 ∨ v = 21 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [ρ3, setR_same, setR_other]; omega
      · simp [ρ3, setR_same]
      · simp [ρ3, ρ2, ρ1, setR_other, hz 16 (by decide)]
      · simp [ρ3, ρ2, ρ1, setR_other, hz 17 (by decide)]
      · simp [ρ3, ρ2, ρ1, setR_other, hz 18 (by decide)]
      · simp [ρ3, ρ2, ρ1, setR_other, hz 19 (by decide)]
      · simp [ρ3, ρ2, ρ1, setR_other, hz 20 (by decide)]
      · simp [ρ3, ρ2, ρ1, setR_other, hz 21 (by decide)])
  have hseq := runs_seq h1 (runs_seq h2 (runs_seq h3 h4))
  simp only [List.nil_append, List.append_nil] at hseq
  rw [hρ1W] at hseq
  have hmul : ρ rW * (96 * (ρ rD + cd * ρ rW + dd + ρ rW) + 17) ≤ ρ rW * (96 * m + 17) :=
    Nat.mul_le_mul_left _ (by omega)
  have hm_sum : (16 * cd + 16) * m + 16 * m + 48 * m = (16 * cd + 80) * m := by
    rw [← Nat.add_mul, ← Nat.add_mul]
  exact runs_mono (by omega) hseq

/-- State-preserving `(notG (ρ rD + cd * ρ rW + dd) (ρ rW)).reverse`. -/
def emitNotLinRev (rD rW : Fin 26) (cd dd : Nat) : Stmt 25 :=
  .seq (loadLin rD rW 14 21 (cd + 1) dd)
  (.seq (addCopies rW 15 21 1)
  (.seq (emitNotGRev 15 14 22 23 24 25)
        zeroTier3))

theorem emitNotLinRev_spec {m : Nat} {w : List OutSym} (rD rW : Fin 26)
    (hD : rD.val < 14) (hW : rW.val < 14) (cd dd : Nat)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ)
    (hdm : ρ rD + cd * ρ rW + dd + ρ rW ≤ m) :
    Runs w (emitNotLinRev rD rW cd dd) ρ pos ρ pos
      (ρ rW * (96 * m + 30) + (16 * cd + 96) * m + 10 * cd + 2 * dd + 65)
      (encodeQuantumGates (compile m (notG (ρ rD + cd * ρ rW + dd) (ρ rW)).reverse)) := by
  have h1 := loadLin_spec (m := m) (w := w) rD rW 14 21 hD hW (by decide) (by decide) (by decide)
    (cd + 1) dd ρ pos (hz 14 (by decide)) (hz 21 (by decide)) (by omega) (by omega)
  set ρ1 := setR ρ 14 (ρ rD + (cd + 1) * ρ rW + dd)
  have hρ1W : ρ1 rW = ρ rW := setR_other_of_lt14 _ _ _ (by decide) rW hW
  have h2 := addCopies_spec (w := w) rW 15 21
    (fin_ne_of_lt (Nat.lt_trans hW (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hW (by decide))) (by decide) 1 ρ1 pos
    (by simp [ρ1, setR_other, hz 21 (by decide)])
  set ρ2 := setR ρ1 15 (ρ1 15 + 1 * ρ1 rW)
  have hρ2_14 : ρ2 14 = ρ rD + cd * ρ rW + dd + ρ rW := by
    simp [ρ2, ρ1, setR_other, setR_same, Nat.add_mul, Nat.one_mul]; omega
  have hρ2_15 : ρ2 15 = ρ rW := by simp [ρ2, ρ1, setR_same, setR_other, hz 15 (by decide), hρ1W]
  have h3 := emitNotGRev_spec (m := m) (w := w) 15 14 22 23 24 25
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (ρ rW) (ρ rD + cd * ρ rW + dd) hdm ρ2 pos hρ2_15 hρ2_14
    (by simp [ρ2, ρ1, setR_other, hz 22 (by decide)])
    (by simp [ρ2, ρ1, setR_other, hz 23 (by decide)])
    (by simp [ρ2, ρ1, setR_other, hz 24 (by decide)])
    (by simp [ρ2, ρ1, setR_other, hz 25 (by decide)])
  set ρ3 := setR (setR ρ2 15 0) 14 (ρ rD + cd * ρ rW + dd)
  have h4 := zeroTier3_spec (w := w) ρ ρ3 pos m hz
    (fun i hi => by have h := t3_ne_lt14 i hi; simp [ρ3, ρ2, ρ1, setR_other, h])
    (fun i hi => by have h := t3_ne_ge22 i hi; simp [ρ3, ρ2, ρ1, setR_other, h, hz i (by omega)])
    (fun i hi1 hi2 => by
      rcases i with ⟨v, hv⟩; dsimp only at hi1 hi2
      have : v = 14 ∨ v = 15 ∨ v = 16 ∨ v = 17 ∨ v = 18 ∨ v = 19 ∨ v = 20 ∨ v = 21 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [ρ3, setR_same]; omega
      · simp [ρ3, setR_same, setR_other]
      · simp [ρ3, ρ2, ρ1, setR_other, hz 16 (by decide)]
      · simp [ρ3, ρ2, ρ1, setR_other, hz 17 (by decide)]
      · simp [ρ3, ρ2, ρ1, setR_other, hz 18 (by decide)]
      · simp [ρ3, ρ2, ρ1, setR_other, hz 19 (by decide)]
      · simp [ρ3, ρ2, ρ1, setR_other, hz 20 (by decide)]
      · simp [ρ3, ρ2, ρ1, setR_other, hz 21 (by decide)])
  have hseq := runs_seq h1 (runs_seq h2 (runs_seq h3 h4))
  simp only [List.nil_append, List.append_nil] at hseq
  rw [hρ1W] at hseq
  have hmul : ρ rW * (96 * (ρ rD + cd * ρ rW + dd + ρ rW) + 30) ≤ ρ rW * (96 * m + 30) :=
    Nat.mul_le_mul_left _ (by omega)
  have hm_sum : (16 * (cd + 1) + 16) * m + 16 * m + 48 * m = (16 * cd + 96) * m := by
    rw [← Nat.add_mul, ← Nat.add_mul]; exact congrArg (· * m) (by omega)
  exact runs_mono (by omega) hseq

/-- State-preserving `ccopyG` with linear offsets. -/
def emitCCopyLin (rQ rS rD rW : Fin 26) (cq dq cs ds cd dd : Nat) : Stmt 25 :=
  .seq (loadLin rQ rW 14 21 cq dq)
  (.seq (loadLin rS rW 15 21 cs ds)
  (.seq (loadLin rD rW 16 21 cd dd)
  (.seq (addCopies rW 17 21 1)
  (.seq (emitCCopyG 17 14 15 16 22 23 24 25)
        zeroTier3))))

theorem emitCCopyLin_spec {m : Nat} {w : List OutSym} (rQ rS rD rW : Fin 26)
    (hQ : rQ.val < 14) (hS : rS.val < 14) (hD : rD.val < 14) (hW : rW.val < 14)
    (cq dq cs ds cd dd : Nat) (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ)
    (hqm : ρ rQ + cq * ρ rW + dq < m)
    (hsm : ρ rS + cs * ρ rW + ds + ρ rW ≤ m)
    (hdm : ρ rD + cd * ρ rW + dd + ρ rW ≤ m)
    (hqd : ρ rQ + cq * ρ rW + dq < ρ rD + cd * ρ rW + dd ∨
           ρ rD + cd * ρ rW + dd + ρ rW ≤ ρ rQ + cq * ρ rW + dq)
    (hsd : ρ rS + cs * ρ rW + ds ≠ ρ rD + cd * ρ rW + dd) :
    Runs w (emitCCopyLin rQ rS rD rW cq dq cs ds cd dd) ρ pos ρ pos
      (ρ rW * (288 * m + 36) + (16 * (cq + cs + cd) + 112) * m +
        10 * (cq + cs + cd) + 2 * (dq + ds + dd) + 85)
      (encodeQuantumGates (compile m
        (ccopyG (ρ rQ + cq * ρ rW + dq) (ρ rS + cs * ρ rW + ds) (ρ rD + cd * ρ rW + dd) (ρ rW)))) := by
  have h1 := loadLin_spec (m := m) (w := w) rQ rW 14 21 hQ hW (by decide) (by decide) (by decide)
    cq dq ρ pos (hz 14 (by decide)) (hz 21 (by decide)) (by omega) (by omega)
  set ρ1 := setR ρ 14 (ρ rQ + cq * ρ rW + dq)
  have hρ1S : ρ1 rS = ρ rS := setR_other_of_lt14 _ _ _ (by decide) rS hS
  have hρ1D : ρ1 rD = ρ rD := setR_other_of_lt14 _ _ _ (by decide) rD hD
  have hρ1W : ρ1 rW = ρ rW := setR_other_of_lt14 _ _ _ (by decide) rW hW
  have h2 := loadLin_spec (m := m) (w := w) rS rW 15 21 hS hW (by decide) (by decide) (by decide)
    cs ds ρ1 pos (by simp [ρ1, setR_other, hz 15 (by decide)])
    (by simp [ρ1, setR_other, hz 21 (by decide)]) (by omega) (by omega)
  set ρ2 := setR ρ1 15 (ρ1 rS + cs * ρ1 rW + ds)
  have hρ2D : ρ2 rD = ρ rD := by simp only [ρ2]; rw [setR_other_of_lt14 _ _ _ (by decide) rD hD, hρ1D]
  have hρ2W : ρ2 rW = ρ rW := by simp only [ρ2]; rw [setR_other_of_lt14 _ _ _ (by decide) rW hW, hρ1W]
  have h3 := loadLin_spec (m := m) (w := w) rD rW 16 21 hD hW (by decide) (by decide) (by decide)
    cd dd ρ2 pos (by simp [ρ2, ρ1, setR_other, hz 16 (by decide)])
    (by simp [ρ2, ρ1, setR_other, hz 21 (by decide)]) (by omega) (by omega)
  set ρ3 := setR ρ2 16 (ρ2 rD + cd * ρ2 rW + dd)
  have hρ3W : ρ3 rW = ρ rW := by simp only [ρ3]; rw [setR_other_of_lt14 _ _ _ (by decide) rW hW, hρ2W]
  have h4 := addCopies_spec (w := w) rW 17 21
    (fin_ne_of_lt (Nat.lt_trans hW (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hW (by decide))) (by decide) 1 ρ3 pos
    (by simp [ρ3, ρ2, ρ1, setR_other, hz 21 (by decide)])
  set ρ4 := setR ρ3 17 (ρ3 17 + 1 * ρ3 rW)
  have hρ4_14 : ρ4 14 = ρ rQ + cq * ρ rW + dq := by
    simp [ρ4, ρ3, ρ2, ρ1, setR_other, setR_same]
  have hρ4_15 : ρ4 15 = ρ rS + cs * ρ rW + ds := by
    simp [ρ4, ρ3, ρ2, setR_other, setR_same, hρ1S, hρ1W]
  have hρ4_16 : ρ4 16 = ρ rD + cd * ρ rW + dd := by
    simp [ρ4, ρ3, setR_other, setR_same, hρ2D, hρ2W]
  have hρ4_17 : ρ4 17 = ρ rW := by
    simp [ρ4, ρ3, ρ2, ρ1, setR_same, setR_other, hz 17 (by decide), hρ3W]
  have h5 := emitCCopyG_spec (m := m) (w := w) 17 14 15 16 22 23 24 25
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (ρ rW) (ρ rQ + cq * ρ rW + dq) (ρ rS + cs * ρ rW + ds) (ρ rD + cd * ρ rW + dd)
    hqm hsm hdm hqd hsd ρ4 pos hρ4_17 hρ4_14 hρ4_15 hρ4_16
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 22 (by decide)])
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 23 (by decide)])
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 24 (by decide)])
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 25 (by decide)])
  set ρ5 := setR (setR (setR ρ4 15 (ρ rS + cs * ρ rW + ds + ρ rW))
    16 (ρ rD + cd * ρ rW + dd + ρ rW)) 17 0
  have h6 := zeroTier3_spec (w := w) ρ ρ5 pos m hz
    (fun i hi => by have h := t3_ne_lt14 i hi; simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h])
    (fun i hi => by have h := t3_ne_ge22 i hi; simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h, hz i (by omega)])
    (fun i hi1 hi2 => by
      rcases i with ⟨v, hv⟩; dsimp only at hi1 hi2
      have : v = 14 ∨ v = 15 ∨ v = 16 ∨ v = 17 ∨ v = 18 ∨ v = 19 ∨ v = 20 ∨ v = 21 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [ρ5, setR_other, hρ4_14]; omega
      · simp [ρ5, setR_same, setR_other]; omega
      · simp [ρ5, setR_same, setR_other]; omega
      · simp [ρ5, setR_same]
      · simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 18 (by decide)]
      · simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 19 (by decide)]
      · simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 20 (by decide)]
      · simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 21 (by decide)])
  have hseq := runs_seq h1 (runs_seq h2 (runs_seq h3 (runs_seq h4 (runs_seq h5 h6))))
  simp only [List.nil_append, List.append_nil] at hseq
  rw [hρ3W] at hseq
  have hmul : ρ rW * (96 * (ρ rQ + cq * ρ rW + dq) + 96 * (ρ rS + cs * ρ rW + ds + ρ rW) +
      96 * (ρ rD + cd * ρ rW + dd + ρ rW) + 36) ≤ ρ rW * (288 * m + 36) :=
    Nat.mul_le_mul_left _ (by omega)
  have hm_sum : (16 * cq + 16) * m + (16 * cs + 16) * m + (16 * cd + 16) * m + 16 * m + 48 * m =
      (16 * (cq + cs + cd) + 112) * m := by
    rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]; congr 1; omega
  exact runs_mono (by omega) hseq

/-- State-preserving `(ccopyG ...).reverse` with linear offsets. -/
def emitCCopyLinRev (rQ rS rD rW : Fin 26) (cq dq cs ds cd dd : Nat) : Stmt 25 :=
  .seq (loadLin rQ rW 14 21 cq dq)
  (.seq (loadLin rS rW 15 21 (cs + 1) ds)
  (.seq (loadLin rD rW 16 21 (cd + 1) dd)
  (.seq (addCopies rW 17 21 1)
  (.seq (emitCCopyGRev 17 14 15 16 22 23 24 25)
        zeroTier3))))

theorem emitCCopyLinRev_spec {m : Nat} {w : List OutSym} (rQ rS rD rW : Fin 26)
    (hQ : rQ.val < 14) (hS : rS.val < 14) (hD : rD.val < 14) (hW : rW.val < 14)
    (cq dq cs ds cd dd : Nat) (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ)
    (hqm : ρ rQ + cq * ρ rW + dq < m)
    (hsm : ρ rS + cs * ρ rW + ds + ρ rW ≤ m)
    (hdm : ρ rD + cd * ρ rW + dd + ρ rW ≤ m)
    (hqd : ρ rQ + cq * ρ rW + dq < ρ rD + cd * ρ rW + dd ∨
           ρ rD + cd * ρ rW + dd + ρ rW ≤ ρ rQ + cq * ρ rW + dq)
    (hsd : ρ rS + cs * ρ rW + ds ≠ ρ rD + cd * ρ rW + dd) :
    Runs w (emitCCopyLinRev rQ rS rD rW cq dq cs ds cd dd) ρ pos ρ pos
      (ρ rW * (288 * m + 50) + (16 * (cq + cs + cd) + 144) * m +
        10 * (cq + cs + cd) + 2 * (dq + ds + dd) + 105)
      (encodeQuantumGates (compile m
        (ccopyG (ρ rQ + cq * ρ rW + dq) (ρ rS + cs * ρ rW + ds) (ρ rD + cd * ρ rW + dd) (ρ rW)).reverse)) := by
  have h1 := loadLin_spec (m := m) (w := w) rQ rW 14 21 hQ hW (by decide) (by decide) (by decide)
    cq dq ρ pos (hz 14 (by decide)) (hz 21 (by decide)) (by omega) (by omega)
  set ρ1 := setR ρ 14 (ρ rQ + cq * ρ rW + dq)
  have hρ1S : ρ1 rS = ρ rS := setR_other_of_lt14 _ _ _ (by decide) rS hS
  have hρ1D : ρ1 rD = ρ rD := setR_other_of_lt14 _ _ _ (by decide) rD hD
  have hρ1W : ρ1 rW = ρ rW := setR_other_of_lt14 _ _ _ (by decide) rW hW
  have h2 := loadLin_spec (m := m) (w := w) rS rW 15 21 hS hW (by decide) (by decide) (by decide)
    (cs + 1) ds ρ1 pos (by simp [ρ1, setR_other, hz 15 (by decide)])
    (by simp [ρ1, setR_other, hz 21 (by decide)]) (by omega) (by omega)
  set ρ2 := setR ρ1 15 (ρ1 rS + (cs + 1) * ρ1 rW + ds)
  have hρ2D : ρ2 rD = ρ rD := by simp only [ρ2]; rw [setR_other_of_lt14 _ _ _ (by decide) rD hD, hρ1D]
  have hρ2W : ρ2 rW = ρ rW := by simp only [ρ2]; rw [setR_other_of_lt14 _ _ _ (by decide) rW hW, hρ1W]
  have h3 := loadLin_spec (m := m) (w := w) rD rW 16 21 hD hW (by decide) (by decide) (by decide)
    (cd + 1) dd ρ2 pos (by simp [ρ2, ρ1, setR_other, hz 16 (by decide)])
    (by simp [ρ2, ρ1, setR_other, hz 21 (by decide)]) (by omega) (by omega)
  set ρ3 := setR ρ2 16 (ρ2 rD + (cd + 1) * ρ2 rW + dd)
  have hρ3W : ρ3 rW = ρ rW := by simp only [ρ3]; rw [setR_other_of_lt14 _ _ _ (by decide) rW hW, hρ2W]
  have h4 := addCopies_spec (w := w) rW 17 21
    (fin_ne_of_lt (Nat.lt_trans hW (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hW (by decide))) (by decide) 1 ρ3 pos
    (by simp [ρ3, ρ2, ρ1, setR_other, hz 21 (by decide)])
  set ρ4 := setR ρ3 17 (ρ3 17 + 1 * ρ3 rW)
  have hρ4_14 : ρ4 14 = ρ rQ + cq * ρ rW + dq := by
    simp [ρ4, ρ3, ρ2, ρ1, setR_other, setR_same]
  have hρ4_15 : ρ4 15 = ρ rS + cs * ρ rW + ds + ρ rW := by
    simp [ρ4, ρ3, ρ2, setR_other, setR_same, hρ1S, hρ1W, Nat.add_mul, Nat.one_mul]; omega
  have hρ4_16 : ρ4 16 = ρ rD + cd * ρ rW + dd + ρ rW := by
    simp [ρ4, ρ3, setR_other, setR_same, hρ2D, hρ2W, Nat.add_mul, Nat.one_mul]; omega
  have hρ4_17 : ρ4 17 = ρ rW := by
    simp [ρ4, ρ3, ρ2, ρ1, setR_same, setR_other, hz 17 (by decide), hρ3W]
  have h5 := emitCCopyGRev_spec (m := m) (w := w) 17 14 15 16 22 23 24 25
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (ρ rW) (ρ rQ + cq * ρ rW + dq) (ρ rS + cs * ρ rW + ds) (ρ rD + cd * ρ rW + dd)
    hqm hsm hdm hqd hsd ρ4 pos hρ4_17 hρ4_14 hρ4_15 hρ4_16
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 22 (by decide)])
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 23 (by decide)])
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 24 (by decide)])
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 25 (by decide)])
  set ρ5 := setR (setR (setR ρ4 17 0) 15 (ρ rS + cs * ρ rW + ds)) 16 (ρ rD + cd * ρ rW + dd)
  have h6 := zeroTier3_spec (w := w) ρ ρ5 pos m hz
    (fun i hi => by have h := t3_ne_lt14 i hi; simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h])
    (fun i hi => by have h := t3_ne_ge22 i hi; simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h, hz i (by omega)])
    (fun i hi1 hi2 => by
      rcases i with ⟨v, hv⟩; dsimp only at hi1 hi2
      have : v = 14 ∨ v = 15 ∨ v = 16 ∨ v = 17 ∨ v = 18 ∨ v = 19 ∨ v = 20 ∨ v = 21 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [ρ5, setR_other, hρ4_14]; omega
      · simp [ρ5, setR_same, setR_other]; omega
      · simp [ρ5, setR_same]; omega
      · simp [ρ5, setR_same, setR_other]
      · simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 18 (by decide)]
      · simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 19 (by decide)]
      · simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 20 (by decide)]
      · simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 21 (by decide)])
  have hseq := runs_seq h1 (runs_seq h2 (runs_seq h3 (runs_seq h4 (runs_seq h5 h6))))
  simp only [List.nil_append, List.append_nil] at hseq
  rw [hρ3W] at hseq
  have hmul : ρ rW * (96 * (ρ rQ + cq * ρ rW + dq) + 96 * (ρ rS + cs * ρ rW + ds + ρ rW) +
      96 * (ρ rD + cd * ρ rW + dd + ρ rW) + 50) ≤ ρ rW * (288 * m + 50) :=
    Nat.mul_le_mul_left _ (by omega)
  have hm_sum : (16 * cq + 16) * m + (16 * (cs + 1) + 16) * m + (16 * (cd + 1) + 16) * m +
      16 * m + 48 * m = (16 * (cq + cs + cd) + 144) * m := by
    rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]; congr 1; omega
  exact runs_mono (by omega) hseq

/-- State-preserving `selG` with linear offsets. -/
def emitSelLin (rZ rU rT rR rW : Fin 26) (cz dz cu du ct dt cr dr : Nat) : Stmt 25 :=
  .seq (emitCCopyLin rZ rU rR rW cz dz cu du cr dr)
  (.seq (emitXLin rZ rW cz dz)
  (.seq (emitCCopyLin rZ rT rR rW cz dz ct dt cr dr)
        (emitXLin rZ rW cz dz)))

theorem emitSelLin_spec {m : Nat} {w : List OutSym} (rZ rU rT rR rW : Fin 26)
    (hZ : rZ.val < 14) (hU : rU.val < 14) (hT : rT.val < 14) (hR : rR.val < 14) (hW : rW.val < 14)
    (cz dz cu du ct dt cr dr : Nat) (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ)
    (hzm : ρ rZ + cz * ρ rW + dz < m)
    (hum : ρ rU + cu * ρ rW + du + ρ rW ≤ m)
    (htm : ρ rT + ct * ρ rW + dt + ρ rW ≤ m)
    (hrm : ρ rR + cr * ρ rW + dr + ρ rW ≤ m)
    (hzr : ρ rZ + cz * ρ rW + dz < ρ rR + cr * ρ rW + dr ∨
           ρ rR + cr * ρ rW + dr + ρ rW ≤ ρ rZ + cz * ρ rW + dz)
    (hur : ρ rU + cu * ρ rW + du ≠ ρ rR + cr * ρ rW + dr)
    (htr : ρ rT + ct * ρ rW + dt ≠ ρ rR + cr * ρ rW + dr) :
    Runs w (emitSelLin rZ rU rT rR rW cz dz cu du ct dt cr dr) ρ pos ρ pos
      (ρ rW * (576 * m + 72) + (64 * cz + 16 * cu + 16 * ct + 32 * cr + 548) * m +
        40 * cz + 10 * cu + 10 * ct + 20 * cr + 8 * dz + 2 * du + 2 * dt + 4 * dr + 270)
      (encodeQuantumGates (compile m
        (selG (ρ rZ + cz * ρ rW + dz) (ρ rU + cu * ρ rW + du)
              (ρ rT + ct * ρ rW + dt) (ρ rR + cr * ρ rW + dr) (ρ rW)))) := by
  have s1 := emitCCopyLin_spec (m := m) (w := w) rZ rU rR rW hZ hU hR hW cz dz cu du cr dr ρ pos hz
    hzm hum hrm hzr hur
  have s2 := emitXLin_spec (m := m) (w := w) rZ rW hZ hW cz dz ρ pos hz hzm
  have s3 := emitCCopyLin_spec (m := m) (w := w) rZ rT rR rW hZ hT hR hW cz dz ct dt cr dr ρ pos hz
    hzm htm hrm hzr htr
  have s4 := emitXLin_spec (m := m) (w := w) rZ rW hZ hW cz dz ρ pos hz hzm
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 s4))
  have hout :
      encodeQuantumGates (compile m (ccopyG (ρ rZ + cz * ρ rW + dz) (ρ rU + cu * ρ rW + du)
        (ρ rR + cr * ρ rW + dr) (ρ rW))) ++
      (encodeQuantumGates (compile m [AG.x (ρ rZ + cz * ρ rW + dz)]) ++
      (encodeQuantumGates (compile m (ccopyG (ρ rZ + cz * ρ rW + dz) (ρ rT + ct * ρ rW + dt)
        (ρ rR + cr * ρ rW + dr) (ρ rW))) ++
       encodeQuantumGates (compile m [AG.x (ρ rZ + cz * ρ rW + dz)]))) =
      encodeQuantumGates (compile m
        (selG (ρ rZ + cz * ρ rW + dz) (ρ rU + cu * ρ rW + du)
              (ρ rT + ct * ρ rW + dt) (ρ rR + cr * ρ rW + dr) (ρ rW))) := by
    unfold selG
    simp only [encodeQuantumGates_compile_append, List.append_assoc]
  rw [hout] at hseq
  have hmul : ρ rW * (288 * m + 36) + ρ rW * (288 * m + 36) = ρ rW * (576 * m + 72) := by
    rw [← Nat.mul_add]; congr 1; omega
  have hm_sum : (16 * (cz + cu + cr) + 112) * m + (16 * cz + 162) * m +
      (16 * (cz + ct + cr) + 112) * m + (16 * cz + 162) * m =
      (64 * cz + 16 * cu + 16 * ct + 32 * cr + 548) * m := by
    rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]; exact congrArg (· * m) (by omega)
  exact runs_mono (by omega) hseq

/-- State-preserving `(selG ...).reverse`. -/
def emitSelLinRev (rZ rU rT rR rW : Fin 26) (cz dz cu du ct dt cr dr : Nat) : Stmt 25 :=
  .seq (emitXLin rZ rW cz dz)
  (.seq (emitCCopyLinRev rZ rT rR rW cz dz ct dt cr dr)
  (.seq (emitXLin rZ rW cz dz)
        (emitCCopyLinRev rZ rU rR rW cz dz cu du cr dr)))

theorem emitSelLinRev_spec {m : Nat} {w : List OutSym} (rZ rU rT rR rW : Fin 26)
    (hZ : rZ.val < 14) (hU : rU.val < 14) (hT : rT.val < 14) (hR : rR.val < 14) (hW : rW.val < 14)
    (cz dz cu du ct dt cr dr : Nat) (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ)
    (hzm : ρ rZ + cz * ρ rW + dz < m)
    (hum : ρ rU + cu * ρ rW + du + ρ rW ≤ m)
    (htm : ρ rT + ct * ρ rW + dt + ρ rW ≤ m)
    (hrm : ρ rR + cr * ρ rW + dr + ρ rW ≤ m)
    (hzr : ρ rZ + cz * ρ rW + dz < ρ rR + cr * ρ rW + dr ∨
           ρ rR + cr * ρ rW + dr + ρ rW ≤ ρ rZ + cz * ρ rW + dz)
    (hur : ρ rU + cu * ρ rW + du ≠ ρ rR + cr * ρ rW + dr)
    (htr : ρ rT + ct * ρ rW + dt ≠ ρ rR + cr * ρ rW + dr) :
    Runs w (emitSelLinRev rZ rU rT rR rW cz dz cu du ct dt cr dr) ρ pos ρ pos
      (ρ rW * (576 * m + 100) + (64 * cz + 16 * cu + 16 * ct + 32 * cr + 612) * m +
        40 * cz + 10 * cu + 10 * ct + 20 * cr + 8 * dz + 2 * du + 2 * dt + 4 * dr + 310)
      (encodeQuantumGates (compile m
        (selG (ρ rZ + cz * ρ rW + dz) (ρ rU + cu * ρ rW + du)
              (ρ rT + ct * ρ rW + dt) (ρ rR + cr * ρ rW + dr) (ρ rW)).reverse)) := by
  have s1 := emitXLin_spec (m := m) (w := w) rZ rW hZ hW cz dz ρ pos hz hzm
  have s2 := emitCCopyLinRev_spec (m := m) (w := w) rZ rT rR rW hZ hT hR hW cz dz ct dt cr dr ρ pos hz
    hzm htm hrm hzr htr
  have s3 := emitXLin_spec (m := m) (w := w) rZ rW hZ hW cz dz ρ pos hz hzm
  have s4 := emitCCopyLinRev_spec (m := m) (w := w) rZ rU rR rW hZ hU hR hW cz dz cu du cr dr ρ pos hz
    hzm hum hrm hzr hur
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 s4))
  have hout :
      encodeQuantumGates (compile m [AG.x (ρ rZ + cz * ρ rW + dz)]) ++
      (encodeQuantumGates (compile m (ccopyG (ρ rZ + cz * ρ rW + dz) (ρ rT + ct * ρ rW + dt)
        (ρ rR + cr * ρ rW + dr) (ρ rW)).reverse) ++
      (encodeQuantumGates (compile m [AG.x (ρ rZ + cz * ρ rW + dz)]) ++
       encodeQuantumGates (compile m (ccopyG (ρ rZ + cz * ρ rW + dz) (ρ rU + cu * ρ rW + du)
        (ρ rR + cr * ρ rW + dr) (ρ rW)).reverse))) =
      encodeQuantumGates (compile m
        (selG (ρ rZ + cz * ρ rW + dz) (ρ rU + cu * ρ rW + du)
              (ρ rT + ct * ρ rW + dt) (ρ rR + cr * ρ rW + dr) (ρ rW)).reverse) := by
    unfold selG
    simp only [List.reverse_append, List.reverse_singleton,
      encodeQuantumGates_compile_append, List.append_assoc]
  rw [hout] at hseq
  have hmul : ρ rW * (288 * m + 50) + ρ rW * (288 * m + 50) = ρ rW * (576 * m + 100) := by
    rw [← Nat.mul_add]; congr 1; omega
  have hm_sum : (16 * cz + 162) * m + (16 * (cz + ct + cr) + 144) * m +
      (16 * cz + 162) * m + (16 * (cz + cu + cr) + 144) * m =
      (64 * cz + 16 * cu + 16 * ct + 32 * cr + 612) * m := by
    rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]; exact congrArg (· * m) (by omega)
  exact runs_mono (by omega) hseq

/-- State-preserving `modaddG (ρ rP) (ρ rQ) (ρ rNr) (ρ rW) (ρ rBase)`. -/
def emitModAddAt (rP rQ rNr rW rBase : Fin 26) : Stmt 25 :=
  .seq (emitAddLin rP rQ rBase rBase rW 0 0 0 0 0 0 1 1)
  (.seq (emitCopyLin rNr rBase rW 0 0 2 1)
  (.seq (emitNotLin rBase rW 2 1)
  (.seq (emitXLin rBase rW 3 1)
  (.seq (emitAddLin rBase rBase rBase rBase rW 1 1 2 1 3 1 4 2)
        (emitSelLin rBase rBase rBase rBase rW 4 1 4 2 1 1 5 2)))))

theorem emitModAddAt_spec {m : Nat} {w : List OutSym} (rP rQ rNr rW rBase : Fin 26)
    (hP : rP.val < 14) (hQ : rQ.val < 14) (hNr : rNr.val < 14)
    (hW : rW.val < 14) (hB : rBase.val < 14)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ)
    (hWpos : 1 ≤ ρ rW)
    (hPm : ρ rP + ρ rW ≤ m) (hQm : ρ rQ + ρ rW ≤ m) (hNrm : ρ rNr + ρ rW ≤ m)
    (hBm : ρ rBase + modaddSize (ρ rW) ≤ m)
    (hPB : Out (ρ rP) (ρ rW) (ρ rBase) (modaddSize (ρ rW)))
    (hQB : Out (ρ rQ) (ρ rW) (ρ rBase) (modaddSize (ρ rW)))
    (hNrB : Out (ρ rNr) (ρ rW) (ρ rBase) (modaddSize (ρ rW))) :
    Runs w (emitModAddAt rP rQ rNr rW rBase) ρ pos ρ pos
      (ρ rW * (4512 * m + 760) + 3000 * m + 1600)
      (encodeQuantumGates (compile m (modaddG (ρ rP) (ρ rQ) (ρ rNr) (ρ rW) (ρ rBase)))) := by
  have hms : modaddSize (ρ rW) = 6 * ρ rW + 2 := rfl
  unfold Out at hPB hQB hNrB
  have s1 := emitAddLin_spec (m := m) (w := w) rP rQ rBase rBase rW hP hQ hB hB hW
    0 0 0 0 0 0 1 1 ρ pos hz (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have s2 := emitCopyLin_spec (m := m) (w := w) rNr rBase rW hNr hB hW 0 0 2 1 ρ pos hz
    (by omega) (by omega) (by omega)
  have s3 := emitNotLin_spec (m := m) (w := w) rBase rW hB hW 2 1 ρ pos hz (by omega)
  have s4 := emitXLin_spec (m := m) (w := w) rBase rW hB hW 3 1 ρ pos hz (by omega)
  have s5 := emitAddLin_spec (m := m) (w := w) rBase rBase rBase rBase rW hB hB hB hB hW
    1 1 2 1 3 1 4 2 ρ pos hz (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have s6 := emitSelLin_spec (m := m) (w := w) rBase rBase rBase rBase rW hB hB hB hB hW
    4 1 4 2 1 1 5 2 ρ pos hz (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 s6))))
  have hout :
      encodeQuantumGates (compile m (addG (ρ rP + 0 * ρ rW + 0) (ρ rQ + 0 * ρ rW + 0)
        (ρ rBase + 0 * ρ rW + 0) (ρ rBase + 1 * ρ rW + 1) (ρ rW))) ++
      (encodeQuantumGates (compile m (copyG (ρ rNr + 0 * ρ rW + 0) (ρ rBase + 2 * ρ rW + 1) (ρ rW))) ++
      (encodeQuantumGates (compile m (notG (ρ rBase + 2 * ρ rW + 1) (ρ rW))) ++
      (encodeQuantumGates (compile m [AG.x (ρ rBase + 3 * ρ rW + 1)]) ++
      (encodeQuantumGates (compile m (addG (ρ rBase + 1 * ρ rW + 1) (ρ rBase + 2 * ρ rW + 1)
        (ρ rBase + 3 * ρ rW + 1) (ρ rBase + 4 * ρ rW + 2) (ρ rW))) ++
       encodeQuantumGates (compile m (selG (ρ rBase + 4 * ρ rW + 1) (ρ rBase + 4 * ρ rW + 2)
        (ρ rBase + 1 * ρ rW + 1) (ρ rBase + 5 * ρ rW + 2) (ρ rW))))))) =
      encodeQuantumGates (compile m (modaddG (ρ rP) (ρ rQ) (ρ rNr) (ρ rW) (ρ rBase))) := by
    unfold modaddG
    have h1 : ρ rBase + 1 * ρ rW + 1 = ρ rBase + ρ rW + 1 := by omega
    simp only [Nat.zero_mul, Nat.add_zero, h1, encodeQuantumGates_compile_append, List.append_assoc]
  rw [hout] at hseq
  have hmul :
      ρ rW * (1824 * m + 320) + ρ rW * (192 * m + 27) + ρ rW * (96 * m + 17) +
      ρ rW * (1824 * m + 320) + ρ rW * (576 * m + 72) ≤ ρ rW * (4512 * m + 760) := by
    rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  have hc1 : (16 * (0 + 0 + 2 * 0 + 1) + 144) * m = 160 * m := by
    rw [show 16 * (0 + 0 + 2 * 0 + 1) + 144 = 160 by decide]
  have hc2 : (16 * (0 + 2) + 96) * m = 128 * m := by rw [show 16 * (0 + 2) + 96 = 128 by decide]
  have hc3 : (16 * 2 + 80) * m = 112 * m := by rw [show 16 * 2 + 80 = 112 by decide]
  have hc4 : (16 * 3 + 162) * m = 210 * m := by rw [show 16 * 3 + 162 = 210 by decide]
  have hc5 : (16 * (1 + 2 + 2 * 3 + 4) + 144) * m = 352 * m := by
    rw [show 16 * (1 + 2 + 2 * 3 + 4) + 144 = 352 by decide]
  have hc6 : (64 * 4 + 16 * 4 + 16 * 1 + 32 * 5 + 548) * m = 1044 * m := by
    rw [show 64 * 4 + 16 * 4 + 16 * 1 + 32 * 5 + 548 = 1044 by decide]
  have hbd :
      ρ rW * (1824 * m + 320) + (16 * (0 + 0 + 2 * 0 + 1) + 144) * m + 10 * (0 + 0 + 2 * 0 + 1) +
        2 * (0 + 0 + 2 * 0 + 1) + 200 +
      (ρ rW * (192 * m + 27) + (16 * (0 + 2) + 96) * m + 10 * (0 + 2) + 2 * (0 + 1) + 70 +
      (ρ rW * (96 * m + 17) + (16 * 2 + 80) * m + 10 * 2 + 2 * 1 + 50 +
      ((16 * 3 + 162) * m + 10 * 3 + 2 * 1 + 50 +
      (ρ rW * (1824 * m + 320) + (16 * (1 + 2 + 2 * 3 + 4) + 144) * m + 10 * (1 + 2 + 2 * 3 + 4) +
        2 * (1 + 1 + 2 * 1 + 2) + 200 +
      (ρ rW * (576 * m + 72) + (64 * 4 + 16 * 4 + 16 * 1 + 32 * 5 + 548) * m +
        40 * 4 + 10 * 4 + 10 * 1 + 20 * 5 + 8 * 1 + 2 * 2 + 2 * 1 + 4 * 2 + 270))))) ≤
      ρ rW * (4512 * m + 760) + 3000 * m + 1600 := by
    rw [hc1, hc2, hc3, hc4, hc5, hc6]
    have aux : ∀ a1 a2 a3 a4 a5 m : Nat, a1 + a2 + a3 + a1 + a4 ≤ a5 →
        a1 + 160 * m + 10 * (0 + 0 + 2 * 0 + 1) + 2 * (0 + 0 + 2 * 0 + 1) + 200 +
        (a2 + 128 * m + 10 * (0 + 2) + 2 * (0 + 1) + 70 +
        (a3 + 112 * m + 10 * 2 + 2 * 1 + 50 +
        (210 * m + 10 * 3 + 2 * 1 + 50 +
        (a1 + 352 * m + 10 * (1 + 2 + 2 * 3 + 4) + 2 * (1 + 1 + 2 * 1 + 2) + 200 +
        (a4 + 1044 * m + 40 * 4 + 10 * 4 + 10 * 1 + 20 * 5 + 8 * 1 + 2 * 2 + 2 * 1 + 4 * 2 + 270))))) ≤
        a5 + 3000 * m + 1600 := fun _ _ _ _ _ _ h => by omega
    exact aux _ _ _ _ _ _ hmul
  exact runs_mono hbd hseq

/-- State-preserving `(modaddG (ρ rP) (ρ rQ) (ρ rNr) (ρ rW) (ρ rBase)).reverse`. -/
def emitModAddRevAt (rP rQ rNr rW rBase : Fin 26) : Stmt 25 :=
  .seq (emitSelLinRev rBase rBase rBase rBase rW 4 1 4 2 1 1 5 2)
  (.seq (emitAddLinRev rBase rBase rBase rBase rW 1 1 2 1 3 1 4 2)
  (.seq (emitXLin rBase rW 3 1)
  (.seq (emitNotLinRev rBase rW 2 1)
  (.seq (emitCopyLinRev rNr rBase rW 0 0 2 1)
        (emitAddLinRev rP rQ rBase rBase rW 0 0 0 0 0 0 1 1)))))

theorem emitModAddRevAt_spec {m : Nat} {w : List OutSym} (rP rQ rNr rW rBase : Fin 26)
    (hP : rP.val < 14) (hQ : rQ.val < 14) (hNr : rNr.val < 14)
    (hW : rW.val < 14) (hB : rBase.val < 14)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ)
    (hWpos : 1 ≤ ρ rW)
    (hPm : ρ rP + ρ rW ≤ m) (hQm : ρ rQ + ρ rW ≤ m) (hNrm : ρ rNr + ρ rW ≤ m)
    (hBm : ρ rBase + modaddSize (ρ rW) ≤ m)
    (hPB : Out (ρ rP) (ρ rW) (ρ rBase) (modaddSize (ρ rW)))
    (hQB : Out (ρ rQ) (ρ rW) (ρ rBase) (modaddSize (ρ rW)))
    (hNrB : Out (ρ rNr) (ρ rW) (ρ rBase) (modaddSize (ρ rW))) :
    Runs w (emitModAddRevAt rP rQ rNr rW rBase) ρ pos ρ pos
      (ρ rW * (4512 * m + 780) + 3000 * m + 1600)
      (encodeQuantumGates (compile m (modaddG (ρ rP) (ρ rQ) (ρ rNr) (ρ rW) (ρ rBase)).reverse)) := by
  have hms : modaddSize (ρ rW) = 6 * ρ rW + 2 := rfl
  unfold Out at hPB hQB hNrB
  have s1 := emitSelLinRev_spec (m := m) (w := w) rBase rBase rBase rBase rW hB hB hB hB hW
    4 1 4 2 1 1 5 2 ρ pos hz (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  have s2 := emitAddLinRev_spec (m := m) (w := w) rBase rBase rBase rBase rW hB hB hB hB hW
    1 1 2 1 3 1 4 2 ρ pos hz (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have s3 := emitXLin_spec (m := m) (w := w) rBase rW hB hW 3 1 ρ pos hz (by omega)
  have s4 := emitNotLinRev_spec (m := m) (w := w) rBase rW hB hW 2 1 ρ pos hz (by omega)
  have s5 := emitCopyLinRev_spec (m := m) (w := w) rNr rBase rW hNr hB hW 0 0 2 1 ρ pos hz
    (by omega) (by omega) (by omega)
  have s6 := emitAddLinRev_spec (m := m) (w := w) rP rQ rBase rBase rW hP hQ hB hB hW
    0 0 0 0 0 0 1 1 ρ pos hz (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 s6))))
  have hout :
      encodeQuantumGates (compile m (selG (ρ rBase + 4 * ρ rW + 1) (ρ rBase + 4 * ρ rW + 2)
        (ρ rBase + 1 * ρ rW + 1) (ρ rBase + 5 * ρ rW + 2) (ρ rW)).reverse) ++
      (encodeQuantumGates (compile m (addG (ρ rBase + 1 * ρ rW + 1) (ρ rBase + 2 * ρ rW + 1)
        (ρ rBase + 3 * ρ rW + 1) (ρ rBase + 4 * ρ rW + 2) (ρ rW)).reverse) ++
      (encodeQuantumGates (compile m [AG.x (ρ rBase + 3 * ρ rW + 1)]) ++
      (encodeQuantumGates (compile m (notG (ρ rBase + 2 * ρ rW + 1) (ρ rW)).reverse) ++
      (encodeQuantumGates (compile m (copyG (ρ rNr + 0 * ρ rW + 0) (ρ rBase + 2 * ρ rW + 1) (ρ rW)).reverse) ++
       encodeQuantumGates (compile m (addG (ρ rP + 0 * ρ rW + 0) (ρ rQ + 0 * ρ rW + 0)
        (ρ rBase + 0 * ρ rW + 0) (ρ rBase + 1 * ρ rW + 1) (ρ rW)).reverse))))) =
      encodeQuantumGates (compile m (modaddG (ρ rP) (ρ rQ) (ρ rNr) (ρ rW) (ρ rBase)).reverse) := by
    unfold modaddG
    have h1 : ρ rBase + 1 * ρ rW + 1 = ρ rBase + ρ rW + 1 := by omega
    simp only [Nat.zero_mul, Nat.add_zero, h1, List.reverse_append, List.reverse_singleton,
      encodeQuantumGates_compile_append, List.append_assoc]
  rw [hout] at hseq
  have hmul :
      ρ rW * (576 * m + 100) + ρ rW * (1824 * m + 300) + ρ rW * (96 * m + 30) +
      ρ rW * (192 * m + 40) + ρ rW * (1824 * m + 300) ≤ ρ rW * (4512 * m + 780) := by
    rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  have hc1 : (64 * 4 + 16 * 4 + 16 * 1 + 32 * 5 + 612) * m = 1108 * m := by
    rw [show 64 * 4 + 16 * 4 + 16 * 1 + 32 * 5 + 612 = 1108 by decide]
  have hc2 : (16 * (1 + 2 + 2 * 3 + 4) + 224) * m = 432 * m := by
    rw [show 16 * (1 + 2 + 2 * 3 + 4) + 224 = 432 by decide]
  have hc3 : (16 * 3 + 162) * m = 210 * m := by rw [show 16 * 3 + 162 = 210 by decide]
  have hc4 : (16 * 2 + 96) * m = 128 * m := by rw [show 16 * 2 + 96 = 128 by decide]
  have hc5 : (16 * (0 + 2) + 128) * m = 160 * m := by rw [show 16 * (0 + 2) + 128 = 160 by decide]
  have hc6 : (16 * (0 + 0 + 2 * 0 + 1) + 224) * m = 240 * m := by
    rw [show 16 * (0 + 0 + 2 * 0 + 1) + 224 = 240 by decide]
  refine runs_mono ?_ hseq
  rw [hc1, hc2, hc3, hc4, hc5, hc6]
  omega

/-- State-preserving `geqG` with linear offsets. -/
def emitGeqLin (rA rB rW rP : Fin 26) (ca da cb db cp dp : Nat) : Stmt 25 :=
  .seq (emitCopyLin rB rP rW cb db cp dp)
  (.seq (emitNotLin rP rW cp dp)
  (.seq (emitXLin rP rW (cp + 1) dp)
        (emitAddLin rA rP rP rP rW ca da cp dp (cp + 1) dp (cp + 2) (dp + 1))))

theorem emitGeqLin_spec {m : Nat} {w : List OutSym} (rA rB rW rP : Fin 26)
    (hA : rA.val < 14) (hB : rB.val < 14) (hW : rW.val < 14) (hP : rP.val < 14)
    (ca da cb db cp dp : Nat) (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ)
    (hWpos : 1 ≤ ρ rW)
    (ham : ρ rA + ca * ρ rW + da + ρ rW ≤ m)
    (hbm : ρ rB + cb * ρ rW + db + ρ rW ≤ m)
    (hpm : ρ rP + cp * ρ rW + dp + geqSize (ρ rW) ≤ m)
    (hap : Out (ρ rA + ca * ρ rW + da) (ρ rW) (ρ rP + cp * ρ rW + dp) (geqSize (ρ rW)))
    (hbp : Out (ρ rB + cb * ρ rW + db) (ρ rW) (ρ rP + cp * ρ rW + dp) (geqSize (ρ rW))) :
    Runs w (emitGeqLin rA rB rW rP ca da cb db cp dp) ρ pos ρ pos
      (ρ rW * (2112 * m + 370) + (16 * ca + 16 * cb + 112 * cp + 660) * m +
        10 * ca + 10 * cb + 70 * cp + 2 * da + 2 * db + 20 * dp + 450)
      (encodeQuantumGates (compile m
        (geqG (ρ rA + ca * ρ rW + da) (ρ rB + cb * ρ rW + db) (ρ rW) (ρ rP + cp * ρ rW + dp)))) := by
  have hgs : geqSize (ρ rW) = 3 * ρ rW + 1 := rfl
  have hcp1 : (cp + 1) * ρ rW = cp * ρ rW + ρ rW := by rw [Nat.add_mul, Nat.one_mul]
  have hcp2 : (cp + 2) * ρ rW = cp * ρ rW + 2 * ρ rW := by rw [Nat.add_mul]
  unfold Out at hap hbp
  have s1 := emitCopyLin_spec (m := m) (w := w) rB rP rW hB hP hW cb db cp dp ρ pos hz
    hbm (by omega) (by omega)
  have s2 := emitNotLin_spec (m := m) (w := w) rP rW hP hW cp dp ρ pos hz (by omega)
  have s3 := emitXLin_spec (m := m) (w := w) rP rW hP hW (cp + 1) dp ρ pos hz (by omega)
  have s4 := emitAddLin_spec (m := m) (w := w) rA rP rP rP rW hA hP hP hP hW
    ca da cp dp (cp + 1) dp (cp + 2) (dp + 1) ρ pos hz
    ham (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 s4))
  have hout :
      encodeQuantumGates (compile m (copyG (ρ rB + cb * ρ rW + db) (ρ rP + cp * ρ rW + dp) (ρ rW))) ++
      (encodeQuantumGates (compile m (notG (ρ rP + cp * ρ rW + dp) (ρ rW))) ++
      (encodeQuantumGates (compile m [AG.x (ρ rP + (cp + 1) * ρ rW + dp)]) ++
       encodeQuantumGates (compile m (addG (ρ rA + ca * ρ rW + da) (ρ rP + cp * ρ rW + dp)
        (ρ rP + (cp + 1) * ρ rW + dp) (ρ rP + (cp + 2) * ρ rW + (dp + 1)) (ρ rW))))) =
      encodeQuantumGates (compile m
        (geqG (ρ rA + ca * ρ rW + da) (ρ rB + cb * ρ rW + db) (ρ rW) (ρ rP + cp * ρ rW + dp))) := by
    unfold geqG
    have h1 : ρ rP + (cp + 1) * ρ rW + dp = ρ rP + cp * ρ rW + dp + ρ rW := by omega
    have h2 : ρ rP + (cp + 2) * ρ rW + (dp + 1) = ρ rP + cp * ρ rW + dp + 2 * ρ rW + 1 := by omega
    rw [h1, h2]
    simp only [encodeQuantumGates_compile_append, List.append_assoc]
  rw [hout] at hseq
  have hmul : ρ rW * (192 * m + 27) + ρ rW * (96 * m + 17) + ρ rW * (1824 * m + 320) ≤
      ρ rW * (2112 * m + 370) := by
    rw [← Nat.mul_add, ← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
  have hm_sum : (16 * (cb + cp) + 96) * m + (16 * cp + 80) * m +
      (16 * (cp + 1) + 162) * m + (16 * (ca + cp + 2 * (cp + 1) + (cp + 2)) + 144) * m ≤
      (16 * ca + 16 * cb + 112 * cp + 660) * m := by
    rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
    exact Nat.mul_le_mul_right m (by omega)
  exact runs_mono (by omega) hseq

/-- State-preserving `(geqG ...).reverse` with linear offsets. -/
def emitGeqLinRev (rA rB rW rP : Fin 26) (ca da cb db cp dp : Nat) : Stmt 25 :=
  .seq (emitAddLinRev rA rP rP rP rW ca da cp dp (cp + 1) dp (cp + 2) (dp + 1))
  (.seq (emitXLin rP rW (cp + 1) dp)
  (.seq (emitNotLinRev rP rW cp dp)
        (emitCopyLinRev rB rP rW cb db cp dp)))

theorem emitGeqLinRev_spec {m : Nat} {w : List OutSym} (rA rB rW rP : Fin 26)
    (hA : rA.val < 14) (hB : rB.val < 14) (hW : rW.val < 14) (hP : rP.val < 14)
    (ca da cb db cp dp : Nat) (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ)
    (hWpos : 1 ≤ ρ rW)
    (ham : ρ rA + ca * ρ rW + da + ρ rW ≤ m)
    (hbm : ρ rB + cb * ρ rW + db + ρ rW ≤ m)
    (hpm : ρ rP + cp * ρ rW + dp + geqSize (ρ rW) ≤ m)
    (hap : Out (ρ rA + ca * ρ rW + da) (ρ rW) (ρ rP + cp * ρ rW + dp) (geqSize (ρ rW)))
    (hbp : Out (ρ rB + cb * ρ rW + db) (ρ rW) (ρ rP + cp * ρ rW + dp) (geqSize (ρ rW))) :
    Runs w (emitGeqLinRev rA rB rW rP ca da cb db cp dp) ρ pos ρ pos
      (ρ rW * (2112 * m + 380) + (16 * ca + 16 * cb + 112 * cp + 710) * m +
        10 * ca + 10 * cb + 70 * cp + 2 * da + 2 * db + 20 * dp + 550)
      (encodeQuantumGates (compile m
        (geqG (ρ rA + ca * ρ rW + da) (ρ rB + cb * ρ rW + db) (ρ rW) (ρ rP + cp * ρ rW + dp)).reverse)) := by
  have hgs : geqSize (ρ rW) = 3 * ρ rW + 1 := rfl
  have hcp1 : (cp + 1) * ρ rW = cp * ρ rW + ρ rW := by rw [Nat.add_mul, Nat.one_mul]
  have hcp2 : (cp + 2) * ρ rW = cp * ρ rW + 2 * ρ rW := by rw [Nat.add_mul]
  unfold Out at hap hbp
  have s1 := emitAddLinRev_spec (m := m) (w := w) rA rP rP rP rW hA hP hP hP hW
    ca da cp dp (cp + 1) dp (cp + 2) (dp + 1) ρ pos hz
    ham (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have s2 := emitXLin_spec (m := m) (w := w) rP rW hP hW (cp + 1) dp ρ pos hz (by omega)
  have s3 := emitNotLinRev_spec (m := m) (w := w) rP rW hP hW cp dp ρ pos hz (by omega)
  have s4 := emitCopyLinRev_spec (m := m) (w := w) rB rP rW hB hP hW cb db cp dp ρ pos hz
    hbm (by omega) (by omega)
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 s4))
  have hout :
      encodeQuantumGates (compile m (addG (ρ rA + ca * ρ rW + da) (ρ rP + cp * ρ rW + dp)
        (ρ rP + (cp + 1) * ρ rW + dp) (ρ rP + (cp + 2) * ρ rW + (dp + 1)) (ρ rW)).reverse) ++
      (encodeQuantumGates (compile m [AG.x (ρ rP + (cp + 1) * ρ rW + dp)]) ++
      (encodeQuantumGates (compile m (notG (ρ rP + cp * ρ rW + dp) (ρ rW)).reverse) ++
       encodeQuantumGates (compile m (copyG (ρ rB + cb * ρ rW + db) (ρ rP + cp * ρ rW + dp) (ρ rW)).reverse))) =
      encodeQuantumGates (compile m
        (geqG (ρ rA + ca * ρ rW + da) (ρ rB + cb * ρ rW + db) (ρ rW) (ρ rP + cp * ρ rW + dp)).reverse) := by
    unfold geqG
    have h1 : ρ rP + (cp + 1) * ρ rW + dp = ρ rP + cp * ρ rW + dp + ρ rW := by omega
    have h2 : ρ rP + (cp + 2) * ρ rW + (dp + 1) = ρ rP + cp * ρ rW + dp + 2 * ρ rW + 1 := by omega
    rw [h1, h2]
    simp only [List.reverse_append, List.reverse_singleton,
      encodeQuantumGates_compile_append, List.append_assoc]
  rw [hout] at hseq
  have hmul : ρ rW * (1824 * m + 300) + ρ rW * (96 * m + 30) + ρ rW * (192 * m + 40) ≤
      ρ rW * (2112 * m + 380) := by
    rw [← Nat.mul_add, ← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
  have hm_sum : (16 * (ca + cp + 2 * (cp + 1) + (cp + 2)) + 224) * m +
      (16 * (cp + 1) + 162) * m + (16 * cp + 96) * m + (16 * (cb + cp) + 128) * m ≤
      (16 * ca + 16 * cb + 112 * cp + 710) * m := by
    rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
    exact Nat.mul_le_mul_right m (by omega)
  have hconst : 10 * (ca + cp + 2 * (cp + 1) + (cp + 2)) + 2 * (da + dp + 2 * dp + (dp + 1)) + 260 +
      (10 * (cp + 1) + 2 * dp + 50 + (10 * cp + 2 * dp + 65 + (10 * (cb + cp) + 2 * (db + dp) + 90))) ≤
      10 * ca + 10 * cb + 70 * cp + 2 * da + 2 * db + 20 * dp + 550 := by omega
  have hbd :
      ρ rW * (1824 * m + 300) + (16 * (ca + cp + 2 * (cp + 1) + (cp + 2)) + 224) * m +
        10 * (ca + cp + 2 * (cp + 1) + (cp + 2)) + 2 * (da + dp + 2 * dp + (dp + 1)) + 260 +
      ((16 * (cp + 1) + 162) * m + 10 * (cp + 1) + 2 * dp + 50 +
      (ρ rW * (96 * m + 30) + (16 * cp + 96) * m + 10 * cp + 2 * dp + 65 +
      (ρ rW * (192 * m + 40) + (16 * (cb + cp) + 128) * m + 10 * (cb + cp) + 2 * (db + dp) + 90))) ≤
      ρ rW * (2112 * m + 380) + (16 * ca + 16 * cb + 112 * cp + 710) * m +
        10 * ca + 10 * cb + 70 * cp + 2 * da + 2 * db + 20 * dp + 550 := by
    have aux : ∀ a1 a2 a3 a4 b1 b2 b3 b4 b5 c1 c2 c3 c4 c5 : Nat,
        a1 + a2 + a3 ≤ a4 → b1 + b2 + b3 + b4 ≤ b5 → c1 + (c2 + (c3 + c4)) ≤ c5 →
        a1 + b1 + c1 + (b2 + c2 + (a2 + b3 + c3 + (a3 + b4 + c4))) ≤ a4 + b5 + c5 :=
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 => by omega
    have h := aux _ _ _ _ _ _ _ _ _ _ _ _ _ _ hmul hm_sum hconst
    simp only [Nat.add_assoc] at h ⊢
    exact h
  exact runs_mono hbd hseq

/-- State-preserving `divStepG (ρ rXbit) (ρ rRb) (ρ rDb) (ρ rW) (ρ rBase)`, given `ρ rW1 = ρ rW + 1`. -/
def emitDivStepAt (rXbit rRb rDb rW rW1 rBase : Fin 26) : Stmt 25 :=
  .seq (emitCXOff rXbit rBase 0 0)
  (.seq (emitCopyLin rRb rBase rW 0 0 0 1)
  (.seq (emitGeqLin rBase rDb rW1 rBase 0 0 0 0 1 0)
        (emitSelLin rBase rBase rBase rBase rW1 3 0 3 1 0 0 4 1)))

theorem emitDivStepAt_spec {m : Nat} {w : List OutSym} (rXbit rRb rDb rW rW1 rBase : Fin 26)
    (hX : rXbit.val < 14) (hRb : rRb.val < 14) (hDb : rDb.val < 14)
    (hW : rW.val < 14) (hW1 : rW1.val < 14) (hB : rBase.val < 14)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ)
    (hW1eq : ρ rW1 = ρ rW + 1)
    (hXm : ρ rXbit < m) (hXne : ρ rXbit ≠ ρ rBase)
    (hRbm : ρ rRb + (ρ rW + 1) ≤ m) (hDbm : ρ rDb + (ρ rW + 1) ≤ m)
    (hBm : ρ rBase + divStepSize (ρ rW) ≤ m)
    (hRbB : Out (ρ rRb) (ρ rW + 1) (ρ rBase) (divStepSize (ρ rW)))
    (hDbB : Out (ρ rDb) (ρ rW + 1) (ρ rBase) (divStepSize (ρ rW))) :
    Runs w (emitDivStepAt rXbit rRb rDb rW rW1 rBase) ρ pos ρ pos
      ((ρ rW + 1) * (2880 * m + 470) + 2500 * m + 1500)
      (encodeQuantumGates (compile m (divStepG (ρ rXbit) (ρ rRb) (ρ rDb) (ρ rW) (ρ rBase)))) := by
  have hds : divStepSize (ρ rW) = 5 * (ρ rW + 1) + 1 := rfl
  have hgs : geqSize (ρ rW + 1) = 3 * (ρ rW + 1) + 1 := rfl
  unfold Out at hRbB hDbB
  have s1 := emitCXOff_spec (m := m) (w := w) rXbit rBase hX hB 0 0 ρ pos hz
    (by omega) (by omega) (by omega)
  have s2 := emitCopyLin_spec (m := m) (w := w) rRb rBase rW hRb hB hW 0 0 0 1 ρ pos hz
    (by omega) (by omega) (by omega)
  have s3 := emitGeqLin_spec (m := m) (w := w) rBase rDb rW1 rBase hB hDb hW1 hB 0 0 0 0 1 0
    ρ pos hz (by rw [hW1eq]; omega) (by rw [hW1eq]; omega) (by rw [hW1eq]; omega)
    (by rw [hW1eq, hgs]; omega)
    (by unfold Out; rw [hW1eq]; left; omega)
    (by unfold Out; rw [hW1eq, hgs]; rcases hDbB with h | h; · left; omega
        · right; omega)
  have s4 := emitSelLin_spec (m := m) (w := w) rBase rBase rBase rBase rW1 hB hB hB hB hW1
    3 0 3 1 0 0 4 1 ρ pos hz (by rw [hW1eq]; omega) (by rw [hW1eq]; omega)
    (by rw [hW1eq]; omega) (by rw [hW1eq]; omega) (by rw [hW1eq]; omega)
    (by rw [hW1eq]; omega) (by rw [hW1eq]; omega)
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 s4))
  rw [hW1eq] at hseq
  have hout :
      encodeQuantumGates (compile m [AG.cx (ρ rXbit + 0) (ρ rBase + 0)]) ++
      (encodeQuantumGates (compile m (copyG (ρ rRb + 0 * ρ rW + 0) (ρ rBase + 0 * ρ rW + 1) (ρ rW))) ++
      (encodeQuantumGates (compile m (geqG (ρ rBase + 0 * (ρ rW + 1) + 0) (ρ rDb + 0 * (ρ rW + 1) + 0)
        (ρ rW + 1) (ρ rBase + 1 * (ρ rW + 1) + 0))) ++
       encodeQuantumGates (compile m (selG (ρ rBase + 3 * (ρ rW + 1) + 0) (ρ rBase + 3 * (ρ rW + 1) + 1)
        (ρ rBase + 0 * (ρ rW + 1) + 0) (ρ rBase + 4 * (ρ rW + 1) + 1) (ρ rW + 1))))) =
      encodeQuantumGates (compile m (divStepG (ρ rXbit) (ρ rRb) (ρ rDb) (ρ rW) (ρ rBase))) := by
    unfold divStepG
    simp only [Nat.zero_mul, Nat.one_mul, Nat.add_zero, encodeQuantumGates_compile_append, List.append_assoc]
  rw [hout] at hseq
  have hmul0 : ρ rW * (192 * m + 27) ≤ (ρ rW + 1) * (192 * m + 27) :=
    Nat.mul_le_mul_right _ (Nat.le_succ _)
  have hmul :
      (ρ rW + 1) * (192 * m + 27) + (ρ rW + 1) * (2112 * m + 370) + (ρ rW + 1) * (576 * m + 72) ≤
      (ρ rW + 1) * (2880 * m + 470) := by
    rw [← Nat.mul_add, ← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  have hc2 : (16 * (0 + 0) + 96) * m = 96 * m := by rw [show 16 * (0 + 0) + 96 = 96 by decide]
  have hc3 : (16 * 0 + 16 * 0 + 112 * 1 + 660) * m = 772 * m := by
    rw [show 16 * 0 + 16 * 0 + 112 * 1 + 660 = 772 by decide]
  have hc4 : (64 * 3 + 16 * 3 + 16 * 0 + 32 * 4 + 548) * m = 916 * m := by
    rw [show 64 * 3 + 16 * 3 + 16 * 0 + 32 * 4 + 548 = 916 by decide]
  refine runs_mono ?_ hseq
  rw [hc2, hc3, hc4]
  omega

/-- State-preserving `(divStepG (ρ rXbit) (ρ rRb) (ρ rDb) (ρ rW) (ρ rBase)).reverse`. -/
def emitDivStepRevAt (rXbit rRb rDb rW rW1 rBase : Fin 26) : Stmt 25 :=
  .seq (emitSelLinRev rBase rBase rBase rBase rW1 3 0 3 1 0 0 4 1)
  (.seq (emitGeqLinRev rBase rDb rW1 rBase 0 0 0 0 1 0)
  (.seq (emitCopyLinRev rRb rBase rW 0 0 0 1)
        (emitCXOff rXbit rBase 0 0)))

theorem emitDivStepRevAt_spec {m : Nat} {w : List OutSym} (rXbit rRb rDb rW rW1 rBase : Fin 26)
    (hX : rXbit.val < 14) (hRb : rRb.val < 14) (hDb : rDb.val < 14)
    (hW : rW.val < 14) (hW1 : rW1.val < 14) (hB : rBase.val < 14)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ)
    (hW1eq : ρ rW1 = ρ rW + 1)
    (hXm : ρ rXbit < m) (hXne : ρ rXbit ≠ ρ rBase)
    (hRbm : ρ rRb + (ρ rW + 1) ≤ m) (hDbm : ρ rDb + (ρ rW + 1) ≤ m)
    (hBm : ρ rBase + divStepSize (ρ rW) ≤ m)
    (hRbB : Out (ρ rRb) (ρ rW + 1) (ρ rBase) (divStepSize (ρ rW)))
    (hDbB : Out (ρ rDb) (ρ rW + 1) (ρ rBase) (divStepSize (ρ rW))) :
    Runs w (emitDivStepRevAt rXbit rRb rDb rW rW1 rBase) ρ pos ρ pos
      ((ρ rW + 1) * (2880 * m + 520) + 2500 * m + 1800)
      (encodeQuantumGates (compile m (divStepG (ρ rXbit) (ρ rRb) (ρ rDb) (ρ rW) (ρ rBase)).reverse)) := by
  have hds : divStepSize (ρ rW) = 5 * (ρ rW + 1) + 1 := rfl
  have hgs : geqSize (ρ rW + 1) = 3 * (ρ rW + 1) + 1 := rfl
  unfold Out at hRbB hDbB
  have s1 := emitSelLinRev_spec (m := m) (w := w) rBase rBase rBase rBase rW1 hB hB hB hB hW1
    3 0 3 1 0 0 4 1 ρ pos hz (by rw [hW1eq]; omega) (by rw [hW1eq]; omega)
    (by rw [hW1eq]; omega) (by rw [hW1eq]; omega) (by rw [hW1eq]; omega)
    (by rw [hW1eq]; omega) (by rw [hW1eq]; omega)
  have s2 := emitGeqLinRev_spec (m := m) (w := w) rBase rDb rW1 rBase hB hDb hW1 hB 0 0 0 0 1 0
    ρ pos hz (by rw [hW1eq]; omega) (by rw [hW1eq]; omega) (by rw [hW1eq]; omega)
    (by rw [hW1eq, hgs]; omega)
    (by unfold Out; rw [hW1eq]; left; omega)
    (by unfold Out; rw [hW1eq, hgs]; rcases hDbB with h | h; · left; omega
        · right; omega)
  have s3 := emitCopyLinRev_spec (m := m) (w := w) rRb rBase rW hRb hB hW 0 0 0 1 ρ pos hz
    (by omega) (by omega) (by omega)
  have s4 := emitCXOff_spec (m := m) (w := w) rXbit rBase hX hB 0 0 ρ pos hz
    (by omega) (by omega) (by omega)
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 s4))
  rw [hW1eq] at hseq
  have hout :
      encodeQuantumGates (compile m (selG (ρ rBase + 3 * (ρ rW + 1) + 0) (ρ rBase + 3 * (ρ rW + 1) + 1)
        (ρ rBase + 0 * (ρ rW + 1) + 0) (ρ rBase + 4 * (ρ rW + 1) + 1) (ρ rW + 1)).reverse) ++
      (encodeQuantumGates (compile m (geqG (ρ rBase + 0 * (ρ rW + 1) + 0) (ρ rDb + 0 * (ρ rW + 1) + 0)
        (ρ rW + 1) (ρ rBase + 1 * (ρ rW + 1) + 0)).reverse) ++
      (encodeQuantumGates (compile m (copyG (ρ rRb + 0 * ρ rW + 0) (ρ rBase + 0 * ρ rW + 1) (ρ rW)).reverse) ++
       encodeQuantumGates (compile m [AG.cx (ρ rXbit + 0) (ρ rBase + 0)]))) =
      encodeQuantumGates (compile m (divStepG (ρ rXbit) (ρ rRb) (ρ rDb) (ρ rW) (ρ rBase)).reverse) := by
    unfold divStepG
    simp only [Nat.zero_mul, Nat.one_mul, Nat.add_zero, List.reverse_append, List.reverse_singleton,
      encodeQuantumGates_compile_append, List.append_assoc]
  rw [hout] at hseq
  have hmul0 : ρ rW * (192 * m + 40) ≤ (ρ rW + 1) * (192 * m + 40) :=
    Nat.mul_le_mul_right _ (Nat.le_succ _)
  have hmul :
      (ρ rW + 1) * (576 * m + 100) + (ρ rW + 1) * (2112 * m + 380) + (ρ rW + 1) * (192 * m + 40) ≤
      (ρ rW + 1) * (2880 * m + 520) := by
    rw [← Nat.mul_add, ← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  have hc1 : (64 * 3 + 16 * 3 + 16 * 0 + 32 * 4 + 612) * m = 980 * m := by
    rw [show 64 * 3 + 16 * 3 + 16 * 0 + 32 * 4 + 612 = 980 by decide]
  have hc2 : (16 * 0 + 16 * 0 + 112 * 1 + 710) * m = 822 * m := by
    rw [show 16 * 0 + 16 * 0 + 112 * 1 + 710 = 822 by decide]
  have hc3 : (16 * (0 + 0) + 128) * m = 128 * m := by rw [show 16 * (0 + 0) + 128 = 128 by decide]
  refine runs_mono ?_ hseq
  rw [hc1, hc2, hc3]
  omega

end PvsBQP.Stage4.RMEmitGcd
