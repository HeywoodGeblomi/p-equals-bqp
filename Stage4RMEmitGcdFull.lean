/-
  Stage4RMEmitGcdFull.lean — Tier-2/Tier-1 Loop & Euclidean GCD Emitters

  Builds on `Stage4RMEmitGcd` (3-tier state-preserving RM emitters on `Stmt 25`)
  to emit forward and reverse loops for:
  - `divLoopG` / `divG`
  - `mulLoopG`
  - `euStepG` / `euLoopG`
  - `gcdCleanG` / `gcdWitnessCheckG` / `evenOrGcdWitnessG`

  Zero `sorry`, zero `admit`, zero `native_decide`.
-/
import Stage4RMEmitGcd

namespace PvsBQP.Stage4.RMEmitGcdFull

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

/-! ## 1. Local `Runs` helpers, `subCopies`, and `zeroTier2` -/

private theorem runs_skip {k : Nat} {w : List OutSym} (ρ : Regs k) (pos : Nat) :
    Runs w .skip ρ pos ρ pos 0 [] := ⟨0, Nat.le_refl _, Exec.skip ρ pos⟩

private theorem runs_inc {k : Nat} {w : List OutSym} (r : Fin (k + 1)) (ρ : Regs k) (pos : Nat) :
    Runs w (.inc r) ρ pos (setR ρ r (ρ r + 1)) pos 1 [] := ⟨1, Nat.le_refl _, Exec.inc r ρ pos⟩

private theorem runs_dec {k : Nat} {w : List OutSym} (r : Fin (k + 1)) (ρ : Regs k) (pos : Nat) :
    Runs w (.dec r) ρ pos (setR ρ r (ρ r - 1)) pos 2 [] := ⟨2, Nat.le_refl _, Exec.dec r ρ pos⟩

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

private theorem setR_other_of_lt7 (ρ : Regs 25) (r : Fin 26) (v : Nat)
    (hr : 7 ≤ r.val) (i : Fin 26) (hi : i.val < 7) : setR ρ r v i = ρ i :=
  setR_other _ _ (fin_ne_of_lt (Nat.lt_of_lt_of_le hi hr))

private theorem setR_other_of_ge14 (ρ : Regs 25) (r : Fin 26) (v : Nat)
    (hr : r.val < 14) (i : Fin 26) (hi : 14 ≤ i.val) : setR ρ r v i = ρ i :=
  setR_other _ _ (fin_ne_of_gt (Nat.lt_of_lt_of_le hr hi))


private theorem setR_lt7_7 (ρ : Regs 25) (v : Nat) (i : Fin 26) (hi : i.val < 7) : setR ρ 7 v i = ρ i := setR_other_of_lt7 ρ 7 v (by decide) i hi
private theorem setR_lt7_8 (ρ : Regs 25) (v : Nat) (i : Fin 26) (hi : i.val < 7) : setR ρ 8 v i = ρ i := setR_other_of_lt7 ρ 8 v (by decide) i hi
private theorem setR_lt7_9 (ρ : Regs 25) (v : Nat) (i : Fin 26) (hi : i.val < 7) : setR ρ 9 v i = ρ i := setR_other_of_lt7 ρ 9 v (by decide) i hi
private theorem setR_lt7_10 (ρ : Regs 25) (v : Nat) (i : Fin 26) (hi : i.val < 7) : setR ρ 10 v i = ρ i := setR_other_of_lt7 ρ 10 v (by decide) i hi
private theorem setR_lt7_11 (ρ : Regs 25) (v : Nat) (i : Fin 26) (hi : i.val < 7) : setR ρ 11 v i = ρ i := setR_other_of_lt7 ρ 11 v (by decide) i hi
private theorem setR_lt7_12 (ρ : Regs 25) (v : Nat) (i : Fin 26) (hi : i.val < 7) : setR ρ 12 v i = ρ i := setR_other_of_lt7 ρ 12 v (by decide) i hi
private theorem setR_lt7_13 (ρ : Regs 25) (v : Nat) (i : Fin 26) (hi : i.val < 7) : setR ρ 13 v i = ρ i := setR_other_of_lt7 ρ 13 v (by decide) i hi
private theorem setR_ge14_7 (ρ : Regs 25) (v : Nat) (i : Fin 26) (hi : 14 ≤ i.val) : setR ρ 7 v i = ρ i := setR_other_of_ge14 ρ 7 v (by decide) i hi
private theorem setR_ge14_8 (ρ : Regs 25) (v : Nat) (i : Fin 26) (hi : 14 ≤ i.val) : setR ρ 8 v i = ρ i := setR_other_of_ge14 ρ 8 v (by decide) i hi
private theorem setR_ge14_9 (ρ : Regs 25) (v : Nat) (i : Fin 26) (hi : 14 ≤ i.val) : setR ρ 9 v i = ρ i := setR_other_of_ge14 ρ 9 v (by decide) i hi
private theorem setR_ge14_10 (ρ : Regs 25) (v : Nat) (i : Fin 26) (hi : 14 ≤ i.val) : setR ρ 10 v i = ρ i := setR_other_of_ge14 ρ 10 v (by decide) i hi
private theorem setR_ge14_11 (ρ : Regs 25) (v : Nat) (i : Fin 26) (hi : 14 ≤ i.val) : setR ρ 11 v i = ρ i := setR_other_of_ge14 ρ 11 v (by decide) i hi
private theorem setR_ge14_12 (ρ : Regs 25) (v : Nat) (i : Fin 26) (hi : 14 ≤ i.val) : setR ρ 12 v i = ρ i := setR_other_of_ge14 ρ 12 v (by decide) i hi
private theorem setR_ge14_13 (ρ : Regs 25) (v : Nat) (i : Fin 26) (hi : 14 ≤ i.val) : setR ρ 13 v i = ρ i := setR_other_of_ge14 ρ 13 v (by decide) i hi

/-- Subtract `ρ src` from `dst`, preserving `src` and restoring `tmp = 0`. -/
def subOne {k : Nat} (src dst tmp : Fin (k + 1)) : Stmt k :=
  .seq (.whileNZ src (.seq (.dec src) (.seq (.dec dst) (.inc tmp))))
       (.whileNZ tmp (.seq (.dec tmp) (.inc src)))

private theorem subOne_loop1 {k : Nat} {w : List OutSym} (src dst tmp : Fin (k + 1))
    (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp) :
    ∀ (v : Nat) (ρ : Regs k) (pos : Nat), ρ src = v →
      Runs w (.whileNZ src (.seq (.dec src) (.seq (.dec dst) (.inc tmp)))) ρ pos
        (setR (setR (setR ρ src 0) dst (ρ dst - v)) tmp (ρ tmp + v)) pos
        (9 * v + 2) []
  | 0, ρ, pos, hs => by
    have hfin : setR (setR (setR ρ src 0) dst (ρ dst - 0)) tmp (ρ tmp + 0) = ρ := by
      funext i
      by_cases hi1 : i = tmp
      · subst hi1; simp [setR_same]
      · rw [setR_other _ _ hi1]
        by_cases hi2 : i = dst
        · subst hi2; simp [setR_same]
        · rw [setR_other _ _ hi2]
          by_cases hi3 : i = src
          · subst hi3; simp [setR_same, hs]
          · rw [setR_other _ _ hi3]
    rw [hfin]
    exact ⟨2, by omega, Exec.whileZ hs⟩
  | v + 1, ρ, pos, hs => by
    have h1 := runs_dec (w := w) src ρ pos
    set ρ1 := setR ρ src (ρ src - 1)
    have h2 := runs_dec (w := w) dst ρ1 pos
    set ρ2 := setR ρ1 dst (ρ1 dst - 1)
    have h3 := runs_inc (w := w) tmp ρ2 pos
    set ρ3 := setR ρ2 tmp (ρ2 tmp + 1)
    have hbody := runs_seq h1 (runs_seq h2 h3)
    simp only [List.append_nil] at hbody
    have hρ3s : ρ3 src = v := by
      simp [ρ3, ρ2, ρ1, setR_other _ _ hst, setR_other _ _ hsd, setR_same, hs]
    have hrec := subOne_loop1 (w := w) src dst tmp hsd hst hdt v ρ3 pos hρ3s
    obtain ⟨c1, hc1, he1⟩ := hbody
    obtain ⟨c2, hc2, he2⟩ := hrec
    have hfin : setR (setR (setR ρ3 src 0) dst (ρ3 dst - v)) tmp (ρ3 tmp + v) =
        setR (setR (setR ρ src 0) dst (ρ dst - (v + 1))) tmp (ρ tmp + (v + 1)) := by
      funext i
      by_cases hi1 : i = tmp
      · subst hi1
        simp [ρ3, ρ2, ρ1, setR_same, setR_other _ _ hdt.symm, setR_other _ _ hst.symm]; omega
      · rw [setR_other _ _ hi1, setR_other _ _ hi1]
        by_cases hi2 : i = dst
        · subst hi2
          simp [ρ3, ρ2, ρ1, setR_same, setR_other _ _ hdt, setR_other _ _ hsd.symm]; omega
        · rw [setR_other _ _ hi2, setR_other _ _ hi2]
          by_cases hi3 : i = src
          · subst hi3; simp [setR_same]
          · simp [ρ3, ρ2, ρ1, setR_other _ _ hi1, setR_other _ _ hi2, setR_other _ _ hi3]
    rw [hfin] at he2
    refine ⟨c1 + c2 + 4, by omega, ?_⟩
    simpa [List.nil_append] using Exec.whileS (by omega : ρ src ≠ 0) he1 he2

theorem subOne_spec {k : Nat} {w : List OutSym} (src dst tmp : Fin (k + 1))
    (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp)
    (ρ : Regs k) (pos : Nat) (ht : ρ tmp = 0) :
    Runs w (subOne src dst tmp) ρ pos (setR ρ dst (ρ dst - ρ src)) pos
      (17 * ρ src + 4) [] := by
  have h1 := subOne_loop1 (w := w) src dst tmp hsd hst hdt (ρ src) ρ pos rfl
  set ρ1 := setR (setR (setR ρ src 0) dst (ρ dst - ρ src)) tmp (ρ tmp + ρ src)
  have h2 := move_spec (w := w) tmp src hst.symm ρ1 pos
  have hseq := runs_seq h1 h2
  simp only [List.append_nil] at hseq
  have hρ1t : ρ1 tmp = ρ src := by simp [ρ1, setR_same, ht]
  have hfin : setR (setR ρ1 tmp 0) src (ρ1 src + ρ1 tmp) = setR ρ dst (ρ dst - ρ src) := by
    funext i
    by_cases hi1 : i = src
    · subst hi1
      simp [ρ1, setR_same, setR_other _ _ hst, setR_other _ _ hsd, ht]
    · rw [setR_other _ _ hi1]
      by_cases hi2 : i = tmp
      · subst hi2; simp [setR_same, setR_other _ _ hdt.symm, ht]
      · rw [setR_other _ _ hi2]
        by_cases hi3 : i = dst
        · subst hi3; simp [ρ1, setR_same, setR_other _ _ hdt]
        · simp [ρ1, setR_other _ _ hi1, setR_other _ _ hi2, setR_other _ _ hi3]
  rw [hfin, hρ1t] at hseq
  exact runs_mono (by omega) hseq

/-- Subtract `c * ρ src` from `dst`, preserving `src` and restoring `tmp = 0`. -/
def subCopies {k : Nat} (src dst tmp : Fin (k + 1)) : Nat → Stmt k
  | 0 => .skip
  | c + 1 => .seq (subOne src dst tmp) (subCopies src dst tmp c)

theorem subCopies_spec {k : Nat} {w : List OutSym} (src dst tmp : Fin (k + 1))
    (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp) :
    ∀ (c : Nat) (ρ : Regs k) (pos : Nat), ρ tmp = 0 →
      Runs w (subCopies src dst tmp c) ρ pos
        (setR ρ dst (ρ dst - c * ρ src)) pos (c * (17 * ρ src + 4) + 1) []
  | 0, ρ, pos, _ => by
    have h0 : setR ρ dst (ρ dst - 0 * ρ src) = ρ := by
      funext i; by_cases h : i = dst
      · subst h; simp [setR_same]
      · rw [setR_other _ _ h]
    rw [h0]; exact runs_mono (by omega) (runs_skip (w := w) ρ pos)
  | c + 1, ρ, pos, ht => by
    have h1 := subOne_spec (w := w) src dst tmp hsd hst hdt ρ pos ht
    set ρ1 := setR ρ dst (ρ dst - ρ src)
    have ht1 : ρ1 tmp = 0 := by simp [ρ1, setR_other _ _ hdt.symm, ht]
    have hs1 : ρ1 src = ρ src := by simp [ρ1, setR_other _ _ hsd]
    have h2 := subCopies_spec (w := w) src dst tmp hsd hst hdt c ρ1 pos ht1
    rw [hs1] at h2
    have hfin : setR ρ1 dst (ρ1 dst - c * ρ src) = setR ρ dst (ρ dst - (c + 1) * ρ src) := by
      funext i; by_cases h : i = dst
      · subst h; simp [ρ1, setR_same, Nat.add_mul, Nat.one_mul]; omega
      · simp [ρ1, setR_other _ _ h]
    rw [hfin] at h2
    have hmul : (c + 1) * (17 * ρ src + 4) + 1 = c * (17 * ρ src + 4) + 1 + (17 * ρ src + 4) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    simpa [subCopies] using runs_mono (by omega) (runs_seq h1 h2)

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
  set ρ7 := setR ρ 7 0
  have z8 := zeroReg_spec (w := w) (8 : Fin 26) (ρ7 8) ρ7 pos rfl
  set ρ8 := setR ρ7 8 0
  have z9 := zeroReg_spec (w := w) (9 : Fin 26) (ρ8 9) ρ8 pos rfl
  set ρ9 := setR ρ8 9 0
  have z10 := zeroReg_spec (w := w) (10 : Fin 26) (ρ9 10) ρ9 pos rfl
  set ρ10 := setR ρ9 10 0
  have z11 := zeroReg_spec (w := w) (11 : Fin 26) (ρ10 11) ρ10 pos rfl
  set ρ11 := setR ρ10 11 0
  have z12 := zeroReg_spec (w := w) (12 : Fin 26) (ρ11 12) ρ11 pos rfl
  set ρ12 := setR ρ11 12 0
  have z13 := zeroReg_spec (w := w) (13 : Fin 26) (ρ12 13) ρ12 pos rfl
  set ρ13 := setR ρ12 13 0
  have hseq := runs_seq z7 (runs_seq z8 (runs_seq z9 (runs_seq z10 (runs_seq z11 (runs_seq z12 z13)))))
  simp only [List.append_nil] at hseq
  have hfin : ρ13 = ρ0 := by
    funext i
    rcases i with ⟨v, hv⟩
    by_cases hlt : v < 7
    · have h7 : (⟨v, hv⟩ : Fin 26) ≠ 7 := fin_ne_of_lt hlt
      have h8 : (⟨v, hv⟩ : Fin 26) ≠ 8 := Fin.ne_of_val_ne (by dsimp; omega)
      have h9 : (⟨v, hv⟩ : Fin 26) ≠ 9 := Fin.ne_of_val_ne (by dsimp; omega)
      have h10 : (⟨v, hv⟩ : Fin 26) ≠ 10 := Fin.ne_of_val_ne (by dsimp; omega)
      have h11 : (⟨v, hv⟩ : Fin 26) ≠ 11 := Fin.ne_of_val_ne (by dsimp; omega)
      have h12 : (⟨v, hv⟩ : Fin 26) ≠ 12 := Fin.ne_of_val_ne (by dsimp; omega)
      have h13 : (⟨v, hv⟩ : Fin 26) ≠ 13 := Fin.ne_of_val_ne (by dsimp; omega)
      simp [ρ13, ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, setR_other, h7, h8, h9, h10, h11, h12, h13, hlo ⟨v, hv⟩ hlt]
    · by_cases h14 : 14 ≤ v
      · have h7 : (⟨v, hv⟩ : Fin 26) ≠ 7 := Fin.ne_of_val_ne (by dsimp; omega)
        have h8 : (⟨v, hv⟩ : Fin 26) ≠ 8 := Fin.ne_of_val_ne (by dsimp; omega)
        have h9 : (⟨v, hv⟩ : Fin 26) ≠ 9 := Fin.ne_of_val_ne (by dsimp; omega)
        have h10 : (⟨v, hv⟩ : Fin 26) ≠ 10 := Fin.ne_of_val_ne (by dsimp; omega)
        have h11 : (⟨v, hv⟩ : Fin 26) ≠ 11 := Fin.ne_of_val_ne (by dsimp; omega)
        have h12 : (⟨v, hv⟩ : Fin 26) ≠ 12 := Fin.ne_of_val_ne (by dsimp; omega)
        have h13 : (⟨v, hv⟩ : Fin 26) ≠ 13 := Fin.ne_of_val_ne (by dsimp; omega)
        simp [ρ13, ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, setR_other, h7, h8, h9, h10, h11, h12, h13,
          hhi ⟨v, hv⟩ h14, h0 ⟨v, hv⟩ (by dsimp; omega)]
      · have hcases : v = 7 ∨ v = 8 ∨ v = 9 ∨ v = 10 ∨ v = 11 ∨ v = 12 ∨ v = 13 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp [ρ13, ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, setR_same, setR_other, h0 7 (by decide)]
        · simp [ρ13, ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, setR_same, setR_other, h0 8 (by decide)]
        · simp [ρ13, ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, setR_same, setR_other, h0 9 (by decide)]
        · simp [ρ13, ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, setR_same, setR_other, h0 10 (by decide)]
        · simp [ρ13, ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, setR_same, setR_other, h0 11 (by decide)]
        · simp [ρ13, ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, setR_same, setR_other, h0 12 (by decide)]
        · simp [ρ13, ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, setR_same, h0 13 (by decide)]
  rw [hfin] at hseq
  have hb7 : ρ 7 ≤ B := hB 7 (by decide) (by decide)
  have hb8 : ρ7 8 ≤ B := by simp [ρ7, setR_other]; exact hB 8 (by decide) (by decide)
  have hb9 : ρ8 9 ≤ B := by simp [ρ8, ρ7, setR_other]; exact hB 9 (by decide) (by decide)
  have hb10 : ρ9 10 ≤ B := by simp [ρ9, ρ8, ρ7, setR_other]; exact hB 10 (by decide) (by decide)
  have hb11 : ρ10 11 ≤ B := by simp [ρ10, ρ9, ρ8, ρ7, setR_other]; exact hB 11 (by decide) (by decide)
  have hb12 : ρ11 12 ≤ B := by simp [ρ11, ρ10, ρ9, ρ8, ρ7, setR_other]; exact hB 12 (by decide) (by decide)
  have hb13 : ρ12 13 ≤ B := by simp [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, setR_other]; exact hB 13 (by decide) (by decide)
  exact runs_mono (by omega) hseq

/-! ## 2. Forward & Reverse `divLoopG` / `divG` Emitters -/

/-- One forward iteration of `divLoopG` using Tier-2 registers `7..12` and Tier-1 `rW, rW1, rDb < 7`.
    Registers: `7 = cnt`, `8 = Xb + cnt`, `9 = Qb + cnt`, `10 = Rb`, `11 = p`, `12 = 0`. -/
def divLoopFwdBody (rW rW1 rDb : Fin 26) : Stmt 25 :=
  .seq (.dec 7)
  (.seq (.dec 8)
  (.seq (.dec 9)
  (.seq (emitDivStepAt 8 10 rDb rW rW1 11)
  (.seq (addCopies 11 12 14 1)
  (.seq (addCopies rW1 12 14 3)
  (.seq (emitCXOff 12 9 0 0)
  (.seq (zeroReg 12)
  (.seq (zeroReg 10)
  (.seq (addCopies 11 10 14 1)
  (.seq (addCopies rW1 10 14 4)
  (.seq (.inc 10)
  (.seq (addCopies rW1 11 14 5)
        (.inc 11)))))))))))))

/-- Forward `divLoopG` loop: `whilePos 7 (divLoopFwdBody rW rW1 rDb)`. -/
def emitDivLoopFwd (rW rW1 rDb : Fin 26) : Stmt 25 :=
  .whileNZ 7 (divLoopFwdBody rW rW1 rDb)

theorem emitDivLoopFwd_spec {m : Nat} {w : List OutSym} (rW rW1 rDb : Fin 26)
    (hW : rW.val < 7) (hW1 : rW1.val < 7) (hDb : rDb.val < 7) :
    ∀ (cnt Xb Qb Rb p : Nat) (ρ : Regs 25) (pos : Nat),
      ZeroFrom 14 ρ →
      ρ rW1 = ρ rW + 1 →
      ρ 7 = cnt → ρ 8 = Xb + cnt → ρ 9 = Qb + cnt → ρ 10 = Rb → ρ 11 = p → ρ 12 = 0 →
      Xb + cnt ≤ m → Qb + cnt ≤ m → ρ rDb + (ρ rW + 1) ≤ m →
      Rb + (ρ rW + 1) ≤ m → p + cnt * divStepSize (ρ rW) ≤ m →
      Out Xb cnt p (cnt * divStepSize (ρ rW)) →
      Out Qb cnt p (cnt * divStepSize (ρ rW)) →
      Out (ρ rDb) (ρ rW + 1) p (cnt * divStepSize (ρ rW)) →
      Out Rb (ρ rW + 1) p (cnt * divStepSize (ρ rW)) →
      ∃ ρ', (∀ i : Fin 26, i.val < 7 → ρ' i = ρ i) ∧
        ZeroFrom 14 ρ' ∧
        (∀ i : Fin 26, 7 ≤ i.val → i.val < 14 → ρ' i ≤ m + ρ 13) ∧
        Runs w (emitDivLoopFwd rW rW1 rDb) ρ pos ρ' pos
          (cnt * ((ρ rW + 1) * (2880 * m + 470) + 3100 * m + 1800) + 2)
          (encodeQuantumGates (compile m (divLoopG Xb (ρ rDb) Qb (ρ rW) cnt Rb p)))
  | 0, Xb, Qb, Rb, p, ρ, pos, hz, _, h7, h8, h9, h10, h11, h12, hXm, hQm, _, hRbm, hpm, _, _, _, _ => by
    refine ⟨ρ, fun _ _ => rfl, hz, fun i hi1 hi2 => ?_, ?_⟩
    · rcases i with ⟨v, hv⟩; dsimp only at hi1 hi2
      have : v = 7 ∨ v = 8 ∨ v = 9 ∨ v = 10 ∨ v = 11 ∨ v = 12 ∨ v = 13 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · change ρ 7 ≤ m + ρ 13; omega
      · change ρ 8 ≤ m + ρ 13; omega
      · change ρ 9 ≤ m + ρ 13; omega
      · change ρ 10 ≤ m + ρ 13; omega
      · change ρ 11 ≤ m + ρ 13; omega
      · change ρ 12 ≤ m + ρ 13; omega
      · change ρ 13 ≤ m + ρ 13; omega
    · simp only [divLoopG, compile]
      exact ⟨2, by omega, Exec.whileZ h7⟩
  | cnt + 1, Xb, Qb, Rb, p, ρ, pos, hz, hW1eq, h7, h8, h9, h10, h11, h12,
      hXm, hQm, hDbm, hRbm, hpm, hXO, hQO, hDbO, hRbO => by
    have hds : divStepSize (ρ rW) = 5 * (ρ rW + 1) + 1 := rfl
    have hsm : (cnt + 1) * divStepSize (ρ rW) = cnt * divStepSize (ρ rW) + divStepSize (ρ rW) := by
      rw [Nat.add_mul, Nat.one_mul]
    have h1 := runs_dec (w := w) (7 : Fin 26) ρ pos
    set ρ1 := setR ρ 7 (ρ 7 - 1)
    have h2 := runs_dec (w := w) (8 : Fin 26) ρ1 pos
    set ρ2 := setR ρ1 8 (ρ1 8 - 1)
    have h3 := runs_dec (w := w) (9 : Fin 26) ρ2 pos
    set ρ3 := setR ρ2 9 (ρ2 9 - 1)
    have hz3 : ZeroFrom 14 ρ3 := fun i hi => by
      simp only [ρ3, ρ2, ρ1]; (repeat first | rw [setR_ge14_7 _ _ i hi] | rw [setR_ge14_8 _ _ i hi] | rw [setR_ge14_9 _ _ i hi] | rw [setR_ge14_10 _ _ i hi] | rw [setR_ge14_11 _ _ i hi] | rw [setR_ge14_12 _ _ i hi] | rw [setR_ge14_13 _ _ i hi])
      exact hz i hi
    have hρ3W : ρ3 rW = ρ rW := by
      simp only [ρ3, ρ2, ρ1]; (repeat first | rw [setR_lt7_7 _ _ rW hW] | rw [setR_lt7_8 _ _ rW hW] | rw [setR_lt7_9 _ _ rW hW] | rw [setR_lt7_10 _ _ rW hW] | rw [setR_lt7_11 _ _ rW hW] | rw [setR_lt7_12 _ _ rW hW] | rw [setR_lt7_13 _ _ rW hW])
    have hρ3W1 : ρ3 rW1 = ρ rW + 1 := by
      simp only [ρ3, ρ2, ρ1]; (repeat first | rw [setR_lt7_7 _ _ rW1 hW1] | rw [setR_lt7_8 _ _ rW1 hW1] | rw [setR_lt7_9 _ _ rW1 hW1] | rw [setR_lt7_10 _ _ rW1 hW1] | rw [setR_lt7_11 _ _ rW1 hW1] | rw [setR_lt7_12 _ _ rW1 hW1] | rw [setR_lt7_13 _ _ rW1 hW1])
      exact hW1eq
    have hρ3Db : ρ3 rDb = ρ rDb := by
      simp only [ρ3, ρ2, ρ1]; (repeat first | rw [setR_lt7_7 _ _ rDb hDb] | rw [setR_lt7_8 _ _ rDb hDb] | rw [setR_lt7_9 _ _ rDb hDb] | rw [setR_lt7_10 _ _ rDb hDb] | rw [setR_lt7_11 _ _ rDb hDb] | rw [setR_lt7_12 _ _ rDb hDb] | rw [setR_lt7_13 _ _ rDb hDb])
    have hρ3_8 : ρ3 8 = Xb + cnt := by simp [ρ3, ρ2, ρ1, setR_other, setR_same, h8]
    have hρ3_9 : ρ3 9 = Qb + cnt := by simp [ρ3, ρ2, ρ1, setR_other, setR_same, h9]
    have hρ3_10 : ρ3 10 = Rb := by simp [ρ3, ρ2, ρ1, setR_other, h10]
    have hρ3_11 : ρ3 11 = p := by simp [ρ3, ρ2, ρ1, setR_other, h11]
    have hρ3_12 : ρ3 12 = 0 := by simp [ρ3, ρ2, ρ1, setR_other, h12]
    have h4 := emitDivStepAt_spec (m := m) (w := w) 8 10 rDb rW rW1 11
      (by decide) (by decide) (by omega) (by omega) (by omega) (by decide)
      ρ3 pos hz3 (by rw [hρ3W1, hρ3W])
      (by rw [hρ3_8]; omega)
      (by rw [hρ3_8, hρ3_11]; unfold Out at hXO; omega)
      (by rw [hρ3_10, hρ3W]; omega)
      (by rw [hρ3Db, hρ3W]; omega)
      (by rw [hρ3_11, hρ3W]; omega)
      (by rw [hρ3_10, hρ3W, hρ3_11]; unfold Out at hRbO ⊢; rcases hRbO with h | h; · left; omega
          · right; omega)
      (by rw [hρ3Db, hρ3W, hρ3_11]; unfold Out at hDbO ⊢; rcases hDbO with h | h; · left; omega
          · right; omega)
    rw [hρ3_8, hρ3_10, hρ3Db, hρ3W, hρ3_11] at h4
    have h5 := addCopies_spec (w := w) 11 12 14 (by decide) (by decide) (by decide) 1 ρ3 pos
      (hz3 14 (by decide))
    set ρ5 := setR ρ3 12 (ρ3 12 + 1 * ρ3 11)
    have h6 := addCopies_spec (w := w) rW1 12 14
      (fin_ne_of_lt (Nat.lt_trans hW1 (by decide)))
      (fin_ne_of_lt (Nat.lt_trans hW1 (by decide))) (by decide) 3 ρ5 pos
      (by simp [ρ5, setR_other, hz3 14 (by decide)])
    set ρ6 := setR ρ5 12 (ρ5 12 + 3 * ρ5 rW1)
    have hz6 : ZeroFrom 14 ρ6 := fun i hi => by
      simp only [ρ6, ρ5]; (repeat first | rw [setR_ge14_7 _ _ i hi] | rw [setR_ge14_8 _ _ i hi] | rw [setR_ge14_9 _ _ i hi] | rw [setR_ge14_10 _ _ i hi] | rw [setR_ge14_11 _ _ i hi] | rw [setR_ge14_12 _ _ i hi] | rw [setR_ge14_13 _ _ i hi])
      exact hz3 i hi
    have hρ5W1 : ρ5 rW1 = ρ rW + 1 := by simp only [ρ5]; rw [setR_other_of_lt7 _ _ _ (by decide) rW1 hW1, hρ3W1]
    have hρ6_12 : ρ6 12 = p + 3 * (ρ rW + 1) := by
      simp only [ρ6, setR_same, hρ5W1]; simp [ρ5, setR_same, hρ3_12, hρ3_11]
    have hρ6_9 : ρ6 9 = Qb + cnt := by simp [ρ6, ρ5, setR_other, hρ3_9]
    have h7cx := emitCXOff_spec (m := m) (w := w) 12 9 (by decide) (by decide) 0 0 ρ6 pos hz6
      (by rw [hρ6_12]; omega) (by rw [hρ6_9]; omega)
      (by rw [hρ6_12, hρ6_9]; unfold Out at hQO; omega)
    rw [hρ6_12, hρ6_9] at h7cx
    have h8z := zeroReg_spec (w := w) (12 : Fin 26) (ρ6 12) ρ6 pos rfl
    set ρ8 := setR ρ6 12 0
    have h9z := zeroReg_spec (w := w) (10 : Fin 26) (ρ8 10) ρ8 pos rfl
    set ρ9 := setR ρ8 10 0
    have h10c := addCopies_spec (w := w) 11 10 14 (by decide) (by decide) (by decide) 1 ρ9 pos
      (by simp [ρ9, ρ8, setR_other, hz6 14 (by decide)])
    set ρ10 := setR ρ9 10 (ρ9 10 + 1 * ρ9 11)
    have h11c := addCopies_spec (w := w) rW1 10 14
      (fin_ne_of_lt (Nat.lt_trans hW1 (by decide)))
      (fin_ne_of_lt (Nat.lt_trans hW1 (by decide))) (by decide) 4 ρ10 pos
      (by simp [ρ10, ρ9, ρ8, setR_other, hz6 14 (by decide)])
    set ρ11 := setR ρ10 10 (ρ10 10 + 4 * ρ10 rW1)
    have h12i := runs_inc (w := w) (10 : Fin 26) ρ11 pos
    set ρ12 := setR ρ11 10 (ρ11 10 + 1)
    have h13c := addCopies_spec (w := w) rW1 11 14
      (fin_ne_of_lt (Nat.lt_trans hW1 (by decide)))
      (fin_ne_of_lt (Nat.lt_trans hW1 (by decide))) (by decide) 5 ρ12 pos
      (by simp [ρ12, ρ11, ρ10, ρ9, ρ8, setR_other, hz6 14 (by decide)])
    set ρ13 := setR ρ12 11 (ρ12 11 + 5 * ρ12 rW1)
    have h14i := runs_inc (w := w) (11 : Fin 26) ρ13 pos
    set ρ14 := setR ρ13 11 (ρ13 11 + 1)
    have hbody := runs_seq h1 (runs_seq h2 (runs_seq h3 (runs_seq h4 (runs_seq h5 (runs_seq h6
      (runs_seq h7cx (runs_seq h8z (runs_seq h9z (runs_seq h10c (runs_seq h11c (runs_seq h12i
      (runs_seq h13c h14i))))))))))))
    simp only [List.nil_append, List.append_nil, Nat.add_zero] at hbody
    have hlo14 : ∀ i : Fin 26, i.val < 7 → ρ14 i = ρ i := fun i hi => by
      simp only [ρ14, ρ13, ρ12, ρ11, ρ10, ρ9, ρ8, ρ6, ρ5, ρ3, ρ2, ρ1]
      (repeat first | rw [setR_lt7_7 _ _ i hi] | rw [setR_lt7_8 _ _ i hi] | rw [setR_lt7_9 _ _ i hi] | rw [setR_lt7_10 _ _ i hi] | rw [setR_lt7_11 _ _ i hi] | rw [setR_lt7_12 _ _ i hi] | rw [setR_lt7_13 _ _ i hi])
    have hz14 : ZeroFrom 14 ρ14 := fun i hi => by
      simp only [ρ14, ρ13, ρ12, ρ11, ρ10, ρ9, ρ8, ρ6, ρ5, ρ3, ρ2, ρ1]
      (repeat first | rw [setR_ge14_7 _ _ i hi] | rw [setR_ge14_8 _ _ i hi] | rw [setR_ge14_9 _ _ i hi] | rw [setR_ge14_10 _ _ i hi] | rw [setR_ge14_11 _ _ i hi] | rw [setR_ge14_12 _ _ i hi] | rw [setR_ge14_13 _ _ i hi])
      exact hz i hi
    have hρ14_7 : ρ14 7 = cnt := by
      simp [ρ14, ρ13, ρ12, ρ11, ρ10, ρ9, ρ8, ρ6, ρ5, ρ3, ρ2, ρ1, setR_other, setR_same, h7]
    have hρ14_8 : ρ14 8 = Xb + cnt := by
      simp [ρ14, ρ13, ρ12, ρ11, ρ10, ρ9, ρ8, ρ6, ρ5, setR_other, hρ3_8]
    have hρ14_9 : ρ14 9 = Qb + cnt := by
      simp [ρ14, ρ13, ρ12, ρ11, ρ10, ρ9, ρ8, ρ6, ρ5, setR_other, hρ3_9]
    have hρ10W1 : ρ10 rW1 = ρ rW + 1 := by
      simp only [ρ10, ρ9, ρ8, ρ6, ρ5]; (repeat first | rw [setR_lt7_7 _ _ rW1 hW1] | rw [setR_lt7_8 _ _ rW1 hW1] | rw [setR_lt7_9 _ _ rW1 hW1] | rw [setR_lt7_10 _ _ rW1 hW1] | rw [setR_lt7_11 _ _ rW1 hW1] | rw [setR_lt7_12 _ _ rW1 hW1] | rw [setR_lt7_13 _ _ rW1 hW1])
      exact hρ3W1
    have hρ12W1 : ρ12 rW1 = ρ rW + 1 := by
      simp only [ρ12, ρ11, ρ10, ρ9, ρ8, ρ6, ρ5]; (repeat first | rw [setR_lt7_7 _ _ rW1 hW1] | rw [setR_lt7_8 _ _ rW1 hW1] | rw [setR_lt7_9 _ _ rW1 hW1] | rw [setR_lt7_10 _ _ rW1 hW1] | rw [setR_lt7_11 _ _ rW1 hW1] | rw [setR_lt7_12 _ _ rW1 hW1] | rw [setR_lt7_13 _ _ rW1 hW1])
      exact hρ3W1
    have hρ14_10 : ρ14 10 = p + 4 * (ρ rW + 1) + 1 := by
      simp only [ρ14, ρ13, setR_other _ _ (by decide : (10 : Fin 26) ≠ 11)]
      simp only [ρ12, ρ11, setR_same, hρ10W1]
      simp [ρ10, ρ9, ρ8, ρ6, ρ5, setR_other, setR_same, hρ3_11]
    have hρ14_11 : ρ14 11 = p + divStepSize (ρ rW) := by
      simp only [ρ14, ρ13, setR_same, hρ12W1]
      simp [ρ12, ρ11, ρ10, ρ9, ρ8, ρ6, ρ5, setR_other, hρ3_11, hds]; omega
    have hρ14_12 : ρ14 12 = 0 := by
      simp [ρ14, ρ13, ρ12, ρ11, ρ10, ρ9, ρ8, setR_other, setR_same]
    have hρ14_13 : ρ14 13 = ρ 13 := by
      simp [ρ14, ρ13, ρ12, ρ11, ρ10, ρ9, ρ8, ρ6, ρ5, ρ3, ρ2, ρ1, setR_other]
    have hrec := emitDivLoopFwd_spec (m := m) (w := w) rW rW1 rDb hW hW1 hDb cnt Xb Qb
      (p + 4 * (ρ rW + 1) + 1) (p + divStepSize (ρ rW)) ρ14 pos hz14
      (by rw [hlo14 rW1 hW1, hlo14 rW hW]; exact hW1eq)
      hρ14_7 hρ14_8 hρ14_9 hρ14_10 hρ14_11 hρ14_12
      (by omega) (by omega)
      (by rw [hlo14 rDb hDb, hlo14 rW hW]; exact hDbm)
      (by rw [hlo14 rW hW]; omega)
      (by rw [hlo14 rW hW]; omega)
      (by rw [hlo14 rW hW]; unfold Out at hXO ⊢; rcases hXO with h | h; · left; omega
          · right; omega)
      (by rw [hlo14 rW hW]; unfold Out at hQO ⊢; rcases hQO with h | h; · left; omega
          · right; omega)
      (by rw [hlo14 rDb hDb, hlo14 rW hW]; unfold Out at hDbO ⊢; rcases hDbO with h | h; · left; omega
          · right; omega)
      (by rw [hlo14 rW hW]; unfold Out; left; omega)
    rw [hlo14 rDb hDb, hlo14 rW hW, hρ14_13] at hrec
    obtain ⟨ρ', hlo', hz', hB', hrun'⟩ := hrec
    refine ⟨ρ', fun i hi => by rw [hlo' i hi, hlo14 i hi], hz', hB', ?_⟩
    obtain ⟨cb, hcb, heb⟩ := hbody
    obtain ⟨cr, hcr, her⟩ := hrun'
    have hstep_cost : cb + 4 ≤ (ρ rW + 1) * (2880 * m + 470) + 3100 * m + 1800 := by
      have hρ8_10 : ρ8 10 = Rb := by simp [ρ8, ρ6, ρ5, setR_other, hρ3_10]
      have hρ9_11 : ρ9 11 = p := by simp [ρ9, ρ8, ρ6, ρ5, setR_other, hρ3_11]
      rw [hρ5W1, hρ6_12, hρ8_10, hρ9_11, hρ10W1, hρ12W1, hρ3_11] at hcb
      omega
    have htot : (cnt + 1) * ((ρ rW + 1) * (2880 * m + 470) + 3100 * m + 1800) + 2 =
        cnt * ((ρ rW + 1) * (2880 * m + 470) + 3100 * m + 1800) + 2 +
        ((ρ rW + 1) * (2880 * m + 470) + 3100 * m + 1800) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hout :
        (encodeQuantumGates (compile m (divStepG (Xb + cnt) Rb (ρ rDb) (ρ rW) p)) ++
         encodeQuantumGates (compile m [AG.cx (p + 3 * (ρ rW + 1)) (Qb + cnt)])) ++
        encodeQuantumGates (compile m (divLoopG Xb (ρ rDb) Qb (ρ rW) cnt
          (p + 4 * (ρ rW + 1) + 1) (p + divStepSize (ρ rW)))) =
        encodeQuantumGates (compile m (divLoopG Xb (ρ rDb) Qb (ρ rW) (cnt + 1) Rb p)) := by
      simp only [divLoopG, encodeQuantumGates_compile_append, List.append_assoc]
    rw [← hout]
    exact ⟨cb + cr + 4, by omega, Exec.whileS (by omega : ρ 7 ≠ 0) heb her⟩


/-- State-preserving `divG (ρ rXb) (ρ rDb) (ρ rW) (ρ rW1) (ρ rP)` reading Tier-1 registers `< 7`,
    preserving `0..6` and restoring `ZeroFrom 7`. -/
def emitDivAt (rXb rDb rW rW1 rP : Fin 26) : Stmt 25 :=
  .seq (addCopies rW1 7 14 1)
  (.seq (addCopies rXb 8 14 1)
  (.seq (addCopies rW1 8 14 1)
  (.seq (addCopies rP 9 14 1)
  (.seq (addCopies rW1 9 14 2)
  (.seq (addCopies rP 10 14 1)
  (.seq (addCopies rP 11 14 1)
  (.seq (addCopies rW1 11 14 2)
  (.seq (emitDivLoopFwd rW rW1 rDb)
        zeroTier2))))))))

theorem emitDivAt_spec {m : Nat} {w : List OutSym} (rXb rDb rW rW1 rP : Fin 26)
    (hXb : rXb.val < 7) (hDb : rDb.val < 7) (hW : rW.val < 7) (hW1 : rW1.val < 7) (hP : rP.val < 7)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 7 ρ)
    (hW1eq : ρ rW1 = ρ rW + 1)
    (hXm : ρ rXb + (ρ rW + 1) ≤ m) (hDbm : ρ rDb + (ρ rW + 1) ≤ m)
    (hPm : ρ rP + divSize (ρ rW) (ρ rW + 1) ≤ m)
    (hXP : Out (ρ rXb) (ρ rW + 1) (ρ rP) (divSize (ρ rW) (ρ rW + 1)))
    (hDbP : Out (ρ rDb) (ρ rW + 1) (ρ rP) (divSize (ρ rW) (ρ rW + 1))) :
    Runs w (emitDivAt rXb rDb rW rW1 rP) ρ pos ρ pos
      ((ρ rW + 1) * ((ρ rW + 1) * (2880 * m + 470) + 3100 * m + 1800) + 300 * m + 200)
      (encodeQuantumGates (compile m (divG (ρ rXb) (ρ rDb) (ρ rW) (ρ rW + 1) (ρ rP)))) := by
  have hdz : divSize (ρ rW) (ρ rW + 1) = (ρ rW + 1) + (ρ rW + 1) + (ρ rW + 1) * divStepSize (ρ rW) := rfl
  have h1 := addCopies_spec (w := w) rW1 7 14 (fin_ne_of_lt hW1)
    (fin_ne_of_lt (Nat.lt_trans hW1 (by decide))) (by decide) 1 ρ pos (hz 14 (by decide))
  set ρ1 := setR ρ 7 (ρ 7 + 1 * ρ rW1)
  have h2 := addCopies_spec (w := w) rXb 8 14 (fin_ne_of_lt (Nat.lt_trans hXb (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hXb (by decide))) (by decide) 1 ρ1 pos
    (by simp [ρ1, setR_other, hz 14 (by decide)])
  set ρ2 := setR ρ1 8 (ρ1 8 + 1 * ρ1 rXb)
  have h3 := addCopies_spec (w := w) rW1 8 14 (fin_ne_of_lt (Nat.lt_trans hW1 (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hW1 (by decide))) (by decide) 1 ρ2 pos
    (by simp [ρ2, ρ1, setR_other, hz 14 (by decide)])
  set ρ3 := setR ρ2 8 (ρ2 8 + 1 * ρ2 rW1)
  have h4 := addCopies_spec (w := w) rP 9 14 (fin_ne_of_lt (Nat.lt_trans hP (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hP (by decide))) (by decide) 1 ρ3 pos
    (by simp [ρ3, ρ2, ρ1, setR_other, hz 14 (by decide)])
  set ρ4 := setR ρ3 9 (ρ3 9 + 1 * ρ3 rP)
  have h5 := addCopies_spec (w := w) rW1 9 14 (fin_ne_of_lt (Nat.lt_trans hW1 (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hW1 (by decide))) (by decide) 2 ρ4 pos
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 14 (by decide)])
  set ρ5 := setR ρ4 9 (ρ4 9 + 2 * ρ4 rW1)
  have h6 := addCopies_spec (w := w) rP 10 14 (fin_ne_of_lt (Nat.lt_trans hP (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hP (by decide))) (by decide) 1 ρ5 pos
    (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 14 (by decide)])
  set ρ6 := setR ρ5 10 (ρ5 10 + 1 * ρ5 rP)
  have h7 := addCopies_spec (w := w) rP 11 14 (fin_ne_of_lt (Nat.lt_trans hP (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hP (by decide))) (by decide) 1 ρ6 pos
    (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 14 (by decide)])
  set ρ7 := setR ρ6 11 (ρ6 11 + 1 * ρ6 rP)
  have h8 := addCopies_spec (w := w) rW1 11 14 (fin_ne_of_lt (Nat.lt_trans hW1 (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hW1 (by decide))) (by decide) 2 ρ7 pos
    (by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 14 (by decide)])
  set ρ8 := setR ρ7 11 (ρ7 11 + 2 * ρ7 rW1)
  have hlo8 : ∀ i : Fin 26, i.val < 7 → ρ8 i = ρ i := fun i hi => by
    simp only [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; (repeat first | rw [setR_lt7_7 _ _ i hi] | rw [setR_lt7_8 _ _ i hi] | rw [setR_lt7_9 _ _ i hi] | rw [setR_lt7_10 _ _ i hi] | rw [setR_lt7_11 _ _ i hi] | rw [setR_lt7_12 _ _ i hi] | rw [setR_lt7_13 _ _ i hi])
  have hz8 : ZeroFrom 14 ρ8 := fun i hi => by
    simp only [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; (repeat first | rw [setR_ge14_7 _ _ i hi] | rw [setR_ge14_8 _ _ i hi] | rw [setR_ge14_9 _ _ i hi] | rw [setR_ge14_10 _ _ i hi] | rw [setR_ge14_11 _ _ i hi] | rw [setR_ge14_12 _ _ i hi] | rw [setR_ge14_13 _ _ i hi])
    exact hz i (by omega)
  have hρ1Xb : ρ1 rXb = ρ rXb := by simp only [ρ1]; rw [setR_other_of_lt7 _ _ _ (by decide) rXb hXb]
  have hρ2W1 : ρ2 rW1 = ρ rW + 1 := by simp only [ρ2, ρ1]; (repeat first | rw [setR_lt7_7 _ _ rW1 hW1] | rw [setR_lt7_8 _ _ rW1 hW1] | rw [setR_lt7_9 _ _ rW1 hW1] | rw [setR_lt7_10 _ _ rW1 hW1] | rw [setR_lt7_11 _ _ rW1 hW1] | rw [setR_lt7_12 _ _ rW1 hW1] | rw [setR_lt7_13 _ _ rW1 hW1]); exact hW1eq
  have hρ3P : ρ3 rP = ρ rP := by simp only [ρ3, ρ2, ρ1]; (repeat first | rw [setR_lt7_7 _ _ rP hP] | rw [setR_lt7_8 _ _ rP hP] | rw [setR_lt7_9 _ _ rP hP] | rw [setR_lt7_10 _ _ rP hP] | rw [setR_lt7_11 _ _ rP hP] | rw [setR_lt7_12 _ _ rP hP] | rw [setR_lt7_13 _ _ rP hP])
  have hρ4W1 : ρ4 rW1 = ρ rW + 1 := by simp only [ρ4, ρ3, ρ2, ρ1]; (repeat first | rw [setR_lt7_7 _ _ rW1 hW1] | rw [setR_lt7_8 _ _ rW1 hW1] | rw [setR_lt7_9 _ _ rW1 hW1] | rw [setR_lt7_10 _ _ rW1 hW1] | rw [setR_lt7_11 _ _ rW1 hW1] | rw [setR_lt7_12 _ _ rW1 hW1] | rw [setR_lt7_13 _ _ rW1 hW1]); exact hW1eq
  have hρ5P : ρ5 rP = ρ rP := by simp only [ρ5, ρ4, ρ3, ρ2, ρ1]; (repeat first | rw [setR_lt7_7 _ _ rP hP] | rw [setR_lt7_8 _ _ rP hP] | rw [setR_lt7_9 _ _ rP hP] | rw [setR_lt7_10 _ _ rP hP] | rw [setR_lt7_11 _ _ rP hP] | rw [setR_lt7_12 _ _ rP hP] | rw [setR_lt7_13 _ _ rP hP])
  have hρ6P : ρ6 rP = ρ rP := by simp only [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; (repeat first | rw [setR_lt7_7 _ _ rP hP] | rw [setR_lt7_8 _ _ rP hP] | rw [setR_lt7_9 _ _ rP hP] | rw [setR_lt7_10 _ _ rP hP] | rw [setR_lt7_11 _ _ rP hP] | rw [setR_lt7_12 _ _ rP hP] | rw [setR_lt7_13 _ _ rP hP])
  have hρ7W1 : ρ7 rW1 = ρ rW + 1 := by simp only [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; (repeat first | rw [setR_lt7_7 _ _ rW1 hW1] | rw [setR_lt7_8 _ _ rW1 hW1] | rw [setR_lt7_9 _ _ rW1 hW1] | rw [setR_lt7_10 _ _ rW1 hW1] | rw [setR_lt7_11 _ _ rW1 hW1] | rw [setR_lt7_12 _ _ rW1 hW1] | rw [setR_lt7_13 _ _ rW1 hW1]); exact hW1eq
  have hρ8_7 : ρ8 7 = ρ rW + 1 := by
    simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, setR_same, hz 7 (by decide), hW1eq]
  have hρ8_8 : ρ8 8 = ρ rXb + (ρ rW + 1) := by
    simp only [ρ8, ρ7, ρ6, ρ5, ρ4, setR_other _ _ (by decide : (8 : Fin 26) ≠ 11),
      setR_other _ _ (by decide : (8 : Fin 26) ≠ 10), setR_other _ _ (by decide : (8 : Fin 26) ≠ 9)]
    simp only [ρ3, setR_same, hρ2W1]; simp only [ρ2, setR_same, hρ1Xb]
    simp [ρ1, setR_other, hz 8 (by decide)]
  have hρ8_9 : ρ8 9 = (ρ rP + (ρ rW + 1)) + (ρ rW + 1) := by
    simp only [ρ8, ρ7, ρ6, setR_other _ _ (by decide : (9 : Fin 26) ≠ 11),
      setR_other _ _ (by decide : (9 : Fin 26) ≠ 10)]
    simp only [ρ5, setR_same, hρ4W1]; simp only [ρ4, setR_same, hρ3P]
    simp [ρ3, ρ2, ρ1, setR_other, hz 9 (by decide)]; omega
  have hρ8_10 : ρ8 10 = ρ rP := by
    simp only [ρ8, ρ7, setR_other _ _ (by decide : (10 : Fin 26) ≠ 11)]
    simp only [ρ6, setR_same, hρ5P]; simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 10 (by decide)]
  have hρ8_11 : ρ8 11 = ρ rP + (ρ rW + 1) + (ρ rW + 1) := by
    simp only [ρ8, setR_same, hρ7W1]; simp only [ρ7, setR_same, hρ6P]
    simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 11 (by decide)]; omega
  have hρ8_12 : ρ8 12 = 0 := by
    simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 12 (by decide)]
  have hρ8_13 : ρ8 13 = 0 := by
    simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 13 (by decide)]
  have hloop := emitDivLoopFwd_spec (m := m) (w := w) rW rW1 rDb hW hW1 hDb
    (ρ rW + 1) (ρ rXb) (ρ rP + (ρ rW + 1)) (ρ rP) (ρ rP + (ρ rW + 1) + (ρ rW + 1)) ρ8 pos hz8
    (by rw [hlo8 rW1 hW1, hlo8 rW hW]; exact hW1eq)
    hρ8_7 hρ8_8 hρ8_9 hρ8_10 hρ8_11 hρ8_12
    hXm (by omega) (by rw [hlo8 rDb hDb, hlo8 rW hW]; exact hDbm)
    (by rw [hlo8 rW hW]; omega) (by rw [hlo8 rW hW]; omega)
    (by rw [hlo8 rW hW]; unfold Out at hXP ⊢; rcases hXP with h | h; · left; omega
        · right; omega)
    (by rw [hlo8 rW hW]; unfold Out; left; omega)
    (by rw [hlo8 rDb hDb, hlo8 rW hW]; unfold Out at hDbP ⊢; rcases hDbP with h | h; · left; omega
        · right; omega)
    (by rw [hlo8 rW hW]; unfold Out; left; omega)
  rw [hlo8 rDb hDb, hlo8 rW hW, hρ8_13, Nat.add_zero] at hloop
  obtain ⟨ρ9, hlo9, hz9, hB9, hrun9⟩ := hloop
  have hzt := zeroTier2_spec (w := w) ρ ρ9 pos m hz
    (fun i hi => by rw [hlo9 i hi, hlo8 i hi]) hz9 hB9
  have hseq := runs_seq h1 (runs_seq h2 (runs_seq h3 (runs_seq h4 (runs_seq h5 (runs_seq h6
    (runs_seq h7 (runs_seq h8 (runs_seq hrun9 hzt))))))))
  simp only [List.nil_append, List.append_nil] at hseq
  rw [hW1eq, hρ1Xb, hρ2W1, hρ3P, hρ4W1, hρ5P, hρ6P, hρ7W1] at hseq
  unfold divG
  exact runs_mono (by omega) hseq

/-! ### Reverse `divLoopG` / `divG` emitter -/

theorem divLoopG_snoc_shift (Db w : Nat) :
    ∀ (k Xb Qb Rb p : Nat),
      divLoopG Xb Db Qb w (k + 1) Rb p =
        divLoopG (Xb + 1) Db (Qb + 1) w k Rb p ++
          (divStepG Xb (if k = 0 then Rb else p + (k - 1) * divStepSize w + 4 * (w + 1) + 1) Db w
            (p + k * divStepSize w) ++
           [AG.cx (p + k * divStepSize w + 3 * (w + 1)) Qb])
  | 0, Xb, Qb, Rb, p => by
    simp [divLoopG]
  | k + 1, Xb, Qb, Rb, p => by
    have ih := divLoopG_snoc_shift Db w k Xb Qb (p + 4 * (w + 1) + 1) (p + divStepSize w)
    have hp : p + divStepSize w + k * divStepSize w = p + (k + 1) * divStepSize w := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hrb : (if k = 0 then p + 4 * (w + 1) + 1
        else p + divStepSize w + (k - 1) * divStepSize w + 4 * (w + 1) + 1) =
        p + k * divStepSize w + 4 * (w + 1) + 1 := by
      cases k with
      | zero => simp
      | succ j =>
        simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        rw [Nat.add_mul, Nat.one_mul]; omega
    rw [hp, hrb] at ih
    change divStepG (Xb + (k + 1)) Rb Db w p ++ [AG.cx (p + 3 * (w + 1)) (Qb + (k + 1))] ++
      divLoopG Xb Db Qb w (k + 1) (p + 4 * (w + 1) + 1) (p + divStepSize w) =
      (divStepG (Xb + 1 + k) Rb Db w p ++ [AG.cx (p + 3 * (w + 1)) (Qb + 1 + k)] ++
        divLoopG (Xb + 1) Db (Qb + 1) w k (p + 4 * (w + 1) + 1) (p + divStepSize w)) ++ _
    rw [ih]
    simp only [List.append_assoc, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false,
      ↓reduceIte, Nat.add_sub_cancel, show Xb + (k + 1) = Xb + 1 + k by omega,
      show Qb + (k + 1) = Qb + 1 + k by omega]

/-- One reverse iteration of `divLoopG` tail (where `Rb = p_cur - (w + 1)`).
    Registers: `7 = k`, `8 = Xb`, `9 = Qb`, `10 = 0`, `11 = p_cur`, `12 = 0`. -/
def divLoopRevBody (rW rW1 rDb : Fin 26) : Stmt 25 :=
  .seq (.dec 7)
  (.seq (addCopies 11 10 14 1)
  (.seq (subCopies rW1 10 14 1)
  (.seq (addCopies 11 12 14 1)
  (.seq (addCopies rW1 12 14 3)
  (.seq (emitCXOff 12 9 0 0)
  (.seq (zeroReg 12)
  (.seq (emitDivStepRevAt 8 10 rDb rW rW1 11)
  (.seq (zeroReg 10)
  (.seq (.inc 8)
  (.seq (.inc 9)
  (.seq (subCopies rW1 11 14 5)
        (.dec 11))))))))))))

/-- Reverse `divLoopG` tail loop (`k` steps starting from `p + k * divStepSize w` down to `p`). -/
def emitDivLoopRevTail (rW rW1 rDb : Fin 26) : Stmt 25 :=
  .whileNZ 7 (divLoopRevBody rW rW1 rDb)

private theorem divLoopRev_step_cost (m W pCur rbCur cb big : Nat)
    (hp : pCur + 5 * (W + 1) + 1 ≤ m) (hrb : rbCur ≤ m)
    (_hW : W + 1 ≤ m)
    (hcb : cb ≤ 2 + (1 * (16 * pCur + 10) + 1 + (1 * (17 * (W + 1) + 4) + 1 + (1 * (16 * pCur + 10) + 1 +
      (3 * (16 * (W + 1) + 10) + 1 + (276 * m + 70 + (6 * (pCur + 3 * (W + 1)) + 2 +
      (big + 2500 * m + 1800 + (6 * rbCur + 2 + (1 + (1 + (5 * (17 * (W + 1) + 4) + 1 + 2)))))))))))) :
    cb + 4 ≤ big + 3300 * m + 2300 := by omega

/-- Prefix of one reverse `divLoopG` iteration: decrement the counter, load `rbCur`/`pCur`,
    emit the `CX`, and clear register `12`. -/
private def divLoopRevSetup (rW1 : Fin 26) : Stmt 25 :=
  .seq (.dec 7)
  (.seq (addCopies 11 10 14 1)
  (.seq (subCopies rW1 10 14 1)
  (.seq (addCopies 11 12 14 1)
  (.seq (addCopies rW1 12 14 3)
  (.seq (emitCXOff 12 9 0 0)
        (zeroReg 12))))))

/-- Suffix of one reverse `divLoopG` iteration: reverse `divStepG`, then restore counters. -/
private def divLoopRevFinish (rW rW1 rDb : Fin 26) : Stmt 25 :=
  .seq (emitDivStepRevAt 8 10 rDb rW rW1 11)
  (.seq (zeroReg 10)
  (.seq (.inc 8)
  (.seq (.inc 9)
  (.seq (subCopies rW1 11 14 5)
        (.dec 11)))))

private theorem runs_divLoopRevBody_of_parts {w : List OutSym} {rW rW1 rDb : Fin 26}
    {ρ ρ7 ρ13 : Regs 25} {pos b1 b2 : Nat} {o1 o2 : List OutSym}
    (h1 : Runs w (divLoopRevSetup rW1) ρ pos ρ7 pos b1 o1)
    (h2 : Runs w (divLoopRevFinish rW rW1 rDb) ρ7 pos ρ13 pos b2 o2) :
    Runs w (divLoopRevBody rW rW1 rDb) ρ pos ρ13 pos (b1 + b2) (o1 ++ o2) := by
  obtain ⟨c1, hc1, he1⟩ := h1
  obtain ⟨c2, hc2, he2⟩ := h2
  refine ⟨c1 + c2, Nat.add_le_add hc1 hc2, ?_⟩
  dsimp [divLoopRevSetup] at he1
  dsimp [divLoopRevFinish] at he2
  dsimp [divLoopRevBody]
  cases he1 with
  | seq eDec e1 =>
    cases e1 with
    | seq eAdd10 e2 =>
      cases e2 with
      | seq eSub1 e3 =>
        cases e3 with
        | seq eAdd12 e4 =>
          cases e4 with
          | seq eAdd3 e5 =>
            cases e5 with
            | seq eCx eZero12 =>
              simp only [Nat.add_assoc, List.append_assoc]
              exact Exec.seq eDec (Exec.seq eAdd10 (Exec.seq eSub1 (Exec.seq eAdd12
                (Exec.seq eAdd3 (Exec.seq eCx (Exec.seq eZero12 he2))))))

private theorem divLoopRev_out_eq (m Xb Db Qb W k p : Nat) :
    (encodeQuantumGates (compile m
        [AG.cx (p + (k + 1) * divStepSize W + 3 * (W + 1)) Qb]) ++
      encodeQuantumGates (compile m
        (divStepG Xb (p + k * divStepSize W + 4 * (W + 1) + 1) Db W
          (p + (k + 1) * divStepSize W)).reverse)) ++
      encodeQuantumGates (compile m
        (divLoopG (Xb + 1) Db (Qb + 1) W k (p + 4 * (W + 1) + 1)
          (p + divStepSize W)).reverse) =
    encodeQuantumGates (compile m
      (divLoopG Xb Db Qb W (k + 1) (p + 4 * (W + 1) + 1) (p + divStepSize W)).reverse) := by
  set pCur := p + (k + 1) * divStepSize W
  set rbCur := p + k * divStepSize W + 4 * (W + 1) + 1
  have hsnoc := divLoopG_snoc_shift Db W k Xb Qb (p + 4 * (W + 1) + 1) (p + divStepSize W)
  have hp1 : p + divStepSize W + k * divStepSize W = pCur := by
    simp only [pCur]; rw [Nat.add_mul, Nat.one_mul]; omega
  have hrb1 : (if k = 0 then p + 4 * (W + 1) + 1
      else p + divStepSize W + (k - 1) * divStepSize W + 4 * (W + 1) + 1) = rbCur := by
    cases k with
    | zero => simp [rbCur]
    | succ j =>
      simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel, rbCur]
      rw [Nat.add_mul, Nat.one_mul]; omega
  rw [hp1, hrb1] at hsnoc
  rw [hsnoc]
  simp only [List.reverse_append, List.reverse_singleton,
    encodeQuantumGates_compile_append, List.append_assoc, pCur, rbCur]

set_option maxRecDepth 4000 in
private theorem divLoopRevSetup_spec {m : Nat} {w : List OutSym} (rW rW1 rDb : Fin 26)
    (hW : rW.val < 7) (hW1 : rW1.val < 7) (hDb : rDb.val < 7)
    (k Xb Qb p : Nat) (ρ : Regs 25) (pos : Nat)
    (hz : ZeroFrom 14 ρ)
    (hW1eq : ρ rW1 = ρ rW + 1)
    (h7 : ρ 7 = k + 1) (h8 : ρ 8 = Xb) (h9 : ρ 9 = Qb) (h10 : ρ 10 = 0)
    (h11 : ρ 11 = p + (k + 1) * divStepSize (ρ rW)) (h12 : ρ 12 = 0)
    (_hXm : Xb + (k + 1) ≤ m) (hQm : Qb + (k + 1) ≤ m)
    (_hDbm : ρ rDb + (ρ rW + 1) ≤ m)
    (hpm : p + (k + 1 + 1) * divStepSize (ρ rW) ≤ m)
    (_hXO : Out Xb (k + 1) p ((k + 1 + 1) * divStepSize (ρ rW)))
    (hQO : Out Qb (k + 1) p ((k + 1 + 1) * divStepSize (ρ rW)))
    (_hDbO : Out (ρ rDb) (ρ rW + 1) p ((k + 1 + 1) * divStepSize (ρ rW))) :
    ∃ ρ7,
      (∀ i : Fin 26, i.val < 7 → ρ7 i = ρ i) ∧
      ZeroFrom 14 ρ7 ∧
      ρ7 rW = ρ rW ∧ ρ7 rW1 = ρ rW + 1 ∧ ρ7 rDb = ρ rDb ∧
      ρ7 7 = k ∧ ρ7 8 = Xb ∧ ρ7 9 = Qb ∧
      ρ7 10 = p + k * divStepSize (ρ rW) + 4 * (ρ rW + 1) + 1 ∧
      ρ7 11 = p + (k + 1) * divStepSize (ρ rW) ∧
      ρ7 12 = 0 ∧ ρ7 13 = ρ 13 ∧
      Runs w (divLoopRevSetup rW1) ρ pos ρ7 pos
        (2 + (1 * (16 * (p + (k + 1) * divStepSize (ρ rW)) + 10) + 1 +
          (1 * (17 * (ρ rW + 1) + 4) + 1 +
          (1 * (16 * (p + (k + 1) * divStepSize (ρ rW)) + 10) + 1 +
          (3 * (16 * (ρ rW + 1) + 10) + 1 +
          (276 * m + 70 +
          (6 * (p + (k + 1) * divStepSize (ρ rW) + 3 * (ρ rW + 1)) + 2)))))))
        (encodeQuantumGates (compile m
          [AG.cx (p + (k + 1) * divStepSize (ρ rW) + 3 * (ρ rW + 1)) Qb])) := by
  have hds : divStepSize (ρ rW) = 5 * (ρ rW + 1) + 1 := rfl
  have hk1 : (k + 1) * divStepSize (ρ rW) = k * divStepSize (ρ rW) + divStepSize (ρ rW) := by
    rw [Nat.add_mul, Nat.one_mul]
  have hk2 : (k + 1 + 1) * divStepSize (ρ rW) = (k + 1) * divStepSize (ρ rW) + divStepSize (ρ rW) := by
    rw [Nat.add_mul, Nat.one_mul]
  set pCur := p + (k + 1) * divStepSize (ρ rW)
  set rbCur := p + k * divStepSize (ρ rW) + 4 * (ρ rW + 1) + 1
  have hrb_sub : pCur - (ρ rW + 1) = rbCur := by omega
  have h1 := runs_dec (w := w) (7 : Fin 26) ρ pos
  set ρ1 := setR ρ 7 (ρ 7 - 1)
  have h2 := addCopies_spec (w := w) 11 10 14 (by decide) (by decide) (by decide) 1 ρ1 pos
    (by simp [ρ1, setR_other, hz 14 (by decide)])
  set ρ2 := setR ρ1 10 (ρ1 10 + 1 * ρ1 11)
  have h3 := subCopies_spec (w := w) rW1 10 14
    (fin_ne_of_lt (Nat.lt_trans hW1 (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hW1 (by decide))) (by decide) 1 ρ2 pos
    (by simp [ρ2, ρ1, setR_other, hz 14 (by decide)])
  set ρ3 := setR ρ2 10 (ρ2 10 - 1 * ρ2 rW1)
  have h4 := addCopies_spec (w := w) 11 12 14 (by decide) (by decide) (by decide) 1 ρ3 pos
    (by simp [ρ3, ρ2, ρ1, setR_other, hz 14 (by decide)])
  set ρ4 := setR ρ3 12 (ρ3 12 + 1 * ρ3 11)
  have h5 := addCopies_spec (w := w) rW1 12 14
    (fin_ne_of_lt (Nat.lt_trans hW1 (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hW1 (by decide))) (by decide) 3 ρ4 pos
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 14 (by decide)])
  obtain ⟨ρ5, hρ5_def⟩ : ∃ x, x = setR ρ4 12 (ρ4 12 + 3 * ρ4 rW1) := ⟨_, rfl⟩
  rw [← hρ5_def] at h5
  have hρ2W1 : ρ2 rW1 = ρ rW + 1 := by
    simp only [ρ2, ρ1]; (repeat first | rw [setR_lt7_7 _ _ rW1 hW1] | rw [setR_lt7_8 _ _ rW1 hW1] | rw [setR_lt7_9 _ _ rW1 hW1] | rw [setR_lt7_10 _ _ rW1 hW1] | rw [setR_lt7_11 _ _ rW1 hW1] | rw [setR_lt7_12 _ _ rW1 hW1] | rw [setR_lt7_13 _ _ rW1 hW1]); exact hW1eq
  have hρ4W1 : ρ4 rW1 = ρ rW + 1 := by
    simp only [ρ4, ρ3, ρ2, ρ1]; (repeat first | rw [setR_lt7_7 _ _ rW1 hW1] | rw [setR_lt7_8 _ _ rW1 hW1] | rw [setR_lt7_9 _ _ rW1 hW1] | rw [setR_lt7_10 _ _ rW1 hW1] | rw [setR_lt7_11 _ _ rW1 hW1] | rw [setR_lt7_12 _ _ rW1 hW1] | rw [setR_lt7_13 _ _ rW1 hW1]); exact hW1eq
  have hρ5_12 : ρ5 12 = pCur + 3 * (ρ rW + 1) := by
    simp only [hρ5_def, setR_same, hρ4W1]; simp [ρ4, ρ3, ρ2, ρ1, setR_same, setR_other, h12, h11, pCur]
  have hρ5_9 : ρ5 9 = Qb := by simp [hρ5_def, ρ4, ρ3, ρ2, ρ1, setR_other, h9]
  have hz5 : ZeroFrom 14 ρ5 := fun i hi => by
    simp only [hρ5_def, ρ4, ρ3, ρ2, ρ1]; (repeat first | rw [setR_ge14_7 _ _ i hi] | rw [setR_ge14_8 _ _ i hi] | rw [setR_ge14_9 _ _ i hi] | rw [setR_ge14_10 _ _ i hi] | rw [setR_ge14_11 _ _ i hi] | rw [setR_ge14_12 _ _ i hi] | rw [setR_ge14_13 _ _ i hi]); exact hz i hi
  have h6cx := emitCXOff_spec (m := m) (w := w) 12 9 (by decide) (by decide) 0 0 ρ5 pos hz5
    (by rw [hρ5_12]; omega) (by rw [hρ5_9]; omega)
    (by rw [hρ5_12, hρ5_9]; unfold Out at hQO; omega)
  rw [hρ5_12, hρ5_9] at h6cx
  have h7z := zeroReg_spec (w := w) (12 : Fin 26) (ρ5 12) ρ5 pos rfl
  obtain ⟨ρ7, hρ7_def⟩ : ∃ x, x = setR ρ5 12 0 := ⟨_, rfl⟩
  rw [← hρ7_def] at h7z
  have hz7 : ZeroFrom 14 ρ7 := fun i hi => by
    simp only [hρ7_def]; rw [setR_other_of_ge14 _ _ _ (by decide) i hi]; exact hz5 i hi
  have hρ7W : ρ7 rW = ρ rW := by
    simp only [hρ7_def, hρ5_def, ρ4, ρ3, ρ2, ρ1]; (repeat first | rw [setR_lt7_7 _ _ rW hW] | rw [setR_lt7_8 _ _ rW hW] | rw [setR_lt7_9 _ _ rW hW] | rw [setR_lt7_10 _ _ rW hW] | rw [setR_lt7_11 _ _ rW hW] | rw [setR_lt7_12 _ _ rW hW] | rw [setR_lt7_13 _ _ rW hW])
  have hρ7W1 : ρ7 rW1 = ρ rW + 1 := by
    simp only [hρ7_def, hρ5_def, ρ4, ρ3, ρ2, ρ1]; (repeat first | rw [setR_lt7_7 _ _ rW1 hW1] | rw [setR_lt7_8 _ _ rW1 hW1] | rw [setR_lt7_9 _ _ rW1 hW1] | rw [setR_lt7_10 _ _ rW1 hW1] | rw [setR_lt7_11 _ _ rW1 hW1] | rw [setR_lt7_12 _ _ rW1 hW1] | rw [setR_lt7_13 _ _ rW1 hW1]); exact hW1eq
  have hρ7Db : ρ7 rDb = ρ rDb := by
    simp only [hρ7_def, hρ5_def, ρ4, ρ3, ρ2, ρ1]; (repeat first | rw [setR_lt7_7 _ _ rDb hDb] | rw [setR_lt7_8 _ _ rDb hDb] | rw [setR_lt7_9 _ _ rDb hDb] | rw [setR_lt7_10 _ _ rDb hDb] | rw [setR_lt7_11 _ _ rDb hDb] | rw [setR_lt7_12 _ _ rDb hDb] | rw [setR_lt7_13 _ _ rDb hDb])
  have hlo7 : ∀ i : Fin 26, i.val < 7 → ρ7 i = ρ i := fun i hi => by
    simp only [hρ7_def, hρ5_def, ρ4, ρ3, ρ2, ρ1]
    (repeat first | rw [setR_lt7_7 _ _ i hi] | rw [setR_lt7_8 _ _ i hi] | rw [setR_lt7_9 _ _ i hi] | rw [setR_lt7_10 _ _ i hi] | rw [setR_lt7_11 _ _ i hi] | rw [setR_lt7_12 _ _ i hi] | rw [setR_lt7_13 _ _ i hi])
  have hρ7_8 : ρ7 8 = Xb := by simp [hρ7_def, hρ5_def, ρ4, ρ3, ρ2, ρ1, setR_other, h8]
  have hρ7_9 : ρ7 9 = Qb := by simp [hρ7_def, hρ5_9, setR_other]
  have hρ7_10 : ρ7 10 = rbCur := by
    simp only [hρ7_def, hρ5_def, ρ4, setR_other _ _ (by decide : (10 : Fin 26) ≠ 12)]
    simp only [ρ3, setR_same, hρ2W1]
    simp [ρ2, ρ1, setR_same, setR_other, h10, h11, pCur, hrb_sub]
  have hρ7_11 : ρ7 11 = pCur := by simp [hρ7_def, hρ5_def, ρ4, ρ3, ρ2, ρ1, setR_other, h11, pCur]
  have hρ7_12 : ρ7 12 = 0 := by simp [hρ7_def, setR_same]
  have hρ7_7 : ρ7 7 = k := by
    simp only [hρ7_def, hρ5_def, ρ4, ρ3, ρ2, setR_other _ _ (by decide : (7 : Fin 26) ≠ 12),
      setR_other _ _ (by decide : (7 : Fin 26) ≠ 10)]
    simp [ρ1, setR_same, h7]
  have hρ7_13 : ρ7 13 = ρ 13 := by
    simp only [hρ7_def, hρ5_def, ρ4, ρ3, ρ2, ρ1, setR_other _ _ (by decide : (13 : Fin 26) ≠ 12),
      setR_other _ _ (by decide : (13 : Fin 26) ≠ 10), setR_other _ _ (by decide : (13 : Fin 26) ≠ 7)]
  have hsetup := runs_seq h1 (runs_seq h2 (runs_seq h3 (runs_seq h4 (runs_seq h5 (runs_seq h6cx h7z)))))
  simp only [List.nil_append, List.append_nil, Nat.add_zero] at hsetup
  have hρ1_11 : ρ1 11 = pCur := by simp [ρ1, setR_other, h11, pCur]
  have hρ3_11 : ρ3 11 = pCur := by simp [ρ3, ρ2, setR_other, hρ1_11]
  rw [hρ1_11, hρ2W1, hρ3_11, hρ4W1, hρ5_12] at hsetup
  refine ⟨ρ7, hlo7, hz7, hρ7W, hρ7W1, hρ7Db, hρ7_7, hρ7_8, hρ7_9, ?_, ?_, hρ7_12, hρ7_13, ?_⟩
  · simpa [rbCur] using hρ7_10
  · simpa [pCur] using hρ7_11
  · simpa [divLoopRevSetup, pCur] using hsetup

/-- Register state after the reverse-step cleanup: clear `10`, increment `8`/`9`,
    subtract `5 * (W+1)` from `11`, then decrement `11`. -/
private def divLoopRevFinishState (rW1 : Fin 26) (ρ7 : Regs 25) : Regs 25 :=
  let ρ9 := setR ρ7 10 0
  let ρ10 := setR ρ9 8 (ρ9 8 + 1)
  let ρ11 := setR ρ10 9 (ρ10 9 + 1)
  let ρ12 := setR ρ11 11 (ρ11 11 - 5 * ρ11 rW1)
  setR ρ12 11 (ρ12 11 - 1)

set_option maxRecDepth 4000 in
private theorem divLoopRevFinish_regs_spec (rW rW1 : Fin 26)
    (hW1 : rW1.val < 7)
    (k Xb Qb p : Nat) (ρ ρ7 : Regs 25)
    (hlo7 : ∀ i : Fin 26, i.val < 7 → ρ7 i = ρ i)
    (hz7 : ZeroFrom 14 ρ7)
    (hρ7W1 : ρ7 rW1 = ρ rW + 1)
    (hρ7_7 : ρ7 7 = k) (hρ7_8 : ρ7 8 = Xb) (hρ7_9 : ρ7 9 = Qb)
    (hρ7_11 : ρ7 11 = p + (k + 1) * divStepSize (ρ rW))
    (hρ7_12 : ρ7 12 = 0) (hρ7_13 : ρ7 13 = ρ 13) :
    let ρ13 := divLoopRevFinishState rW1 ρ7
    (∀ i : Fin 26, i.val < 7 → ρ13 i = ρ i) ∧
      ZeroFrom 14 ρ13 ∧
      ρ13 7 = k ∧ ρ13 8 = Xb + 1 ∧ ρ13 9 = Qb + 1 ∧ ρ13 10 = 0 ∧
      ρ13 11 = p + k * divStepSize (ρ rW) ∧ ρ13 12 = 0 ∧ ρ13 13 = ρ 13 := by
  intro ρ13
  have hds : divStepSize (ρ rW) = 5 * (ρ rW + 1) + 1 := rfl
  set pCur := p + (k + 1) * divStepSize (ρ rW)
  set ρ9 := setR ρ7 10 0
  set ρ10 := setR ρ9 8 (ρ9 8 + 1)
  set ρ11 := setR ρ10 9 (ρ10 9 + 1)
  set ρ12 := setR ρ11 11 (ρ11 11 - 5 * ρ11 rW1)
  have hρ13 : ρ13 = setR ρ12 11 (ρ12 11 - 1) := rfl
  have hlo13 : ∀ i : Fin 26, i.val < 7 → ρ13 i = ρ i := fun i hi => by
    have : ρ13 i = ρ7 i := by
      simp only [hρ13, ρ12, ρ11, ρ10, ρ9]
      (repeat first | rw [setR_lt7_8 _ _ i hi] | rw [setR_lt7_9 _ _ i hi] | rw [setR_lt7_10 _ _ i hi] | rw [setR_lt7_11 _ _ i hi])
    rw [this, hlo7 i hi]
  have hz13 : ZeroFrom 14 ρ13 := fun i hi => by
    simp only [hρ13, ρ12, ρ11, ρ10, ρ9]
    (repeat first | rw [setR_ge14_8 _ _ i hi] | rw [setR_ge14_9 _ _ i hi] | rw [setR_ge14_10 _ _ i hi] | rw [setR_ge14_11 _ _ i hi])
    exact hz7 i hi
  have hρ11W1 : ρ11 rW1 = ρ rW + 1 := by
    simp only [ρ11, ρ10, ρ9]
    rw [setR_other_of_lt7 _ 9 _ (by decide) rW1 hW1, setR_other_of_lt7 _ 8 _ (by decide) rW1 hW1,
      setR_other_of_lt7 _ 10 _ (by decide) rW1 hW1, hρ7W1]
  have hρ13_7 : ρ13 7 = k := by
    simp only [hρ13, ρ12, ρ11, ρ10, ρ9, setR_other _ _ (by decide : (7 : Fin 26) ≠ 11),
      setR_other _ _ (by decide : (7 : Fin 26) ≠ 9), setR_other _ _ (by decide : (7 : Fin 26) ≠ 8),
      setR_other _ _ (by decide : (7 : Fin 26) ≠ 10), hρ7_7]
  have hρ13_8 : ρ13 8 = Xb + 1 := by
    simp [hρ13, ρ12, ρ11, ρ10, ρ9, setR_other, setR_same, hρ7_8]
  have hρ13_9 : ρ13 9 = Qb + 1 := by
    simp [hρ13, ρ12, ρ11, ρ10, ρ9, setR_other, setR_same, hρ7_9]
  have hρ13_10 : ρ13 10 = 0 := by
    simp [hρ13, ρ12, ρ11, ρ10, ρ9, setR_other, setR_same]
  have hρ13_11 : ρ13 11 = p + k * divStepSize (ρ rW) := by
    simp only [hρ13, ρ12, setR_same, hρ11W1]
    simp only [ρ11, ρ10, ρ9, setR_other _ _ (by decide : (11 : Fin 26) ≠ 9),
      setR_other _ _ (by decide : (11 : Fin 26) ≠ 8), setR_other _ _ (by decide : (11 : Fin 26) ≠ 10),
      hρ7_11, pCur]
    have hsub : ∀ a b : Nat, a + (b + 1) - b - 1 = a := fun _ _ => by omega
    rw [Nat.succ_mul, ← Nat.add_assoc, hds]; exact hsub _ _
  have hρ13_12 : ρ13 12 = 0 := by
    simp only [hρ13, ρ12, ρ11, ρ10, ρ9, setR_other _ _ (by decide : (12 : Fin 26) ≠ 11),
      setR_other _ _ (by decide : (12 : Fin 26) ≠ 9), setR_other _ _ (by decide : (12 : Fin 26) ≠ 8),
      setR_other _ _ (by decide : (12 : Fin 26) ≠ 10), hρ7_12]
  have hρ13_13 : ρ13 13 = ρ 13 := by
    simp only [hρ13, ρ12, ρ11, ρ10, ρ9, setR_other _ _ (by decide : (13 : Fin 26) ≠ 11),
      setR_other _ _ (by decide : (13 : Fin 26) ≠ 9), setR_other _ _ (by decide : (13 : Fin 26) ≠ 8),
      setR_other _ _ (by decide : (13 : Fin 26) ≠ 10), hρ7_13]
  exact ⟨hlo13, hz13, hρ13_7, hρ13_8, hρ13_9, hρ13_10, hρ13_11, hρ13_12, hρ13_13⟩

set_option maxRecDepth 4000 in
private theorem divLoopRevFinish_runs_spec {m : Nat} {w : List OutSym} (rW rW1 rDb : Fin 26)
    (hW : rW.val < 7) (hW1 : rW1.val < 7) (hDb : rDb.val < 7)
    (k Xb _Qb p : Nat) (ρ ρ7 : Regs 25) (pos : Nat)
    (hz7 : ZeroFrom 14 ρ7)
    (hρ7W : ρ7 rW = ρ rW) (hρ7W1 : ρ7 rW1 = ρ rW + 1) (hρ7Db : ρ7 rDb = ρ rDb)
    (hρ7_8 : ρ7 8 = Xb)
    (hρ7_10 : ρ7 10 = p + k * divStepSize (ρ rW) + 4 * (ρ rW + 1) + 1)
    (hρ7_11 : ρ7 11 = p + (k + 1) * divStepSize (ρ rW))
    (hXm : Xb + (k + 1) ≤ m)
    (hDbm : ρ rDb + (ρ rW + 1) ≤ m)
    (hpm : p + (k + 1 + 1) * divStepSize (ρ rW) ≤ m)
    (hXO : Out Xb (k + 1) p ((k + 1 + 1) * divStepSize (ρ rW)))
    (hDbO : Out (ρ rDb) (ρ rW + 1) p ((k + 1 + 1) * divStepSize (ρ rW))) :
    Runs w (divLoopRevFinish rW rW1 rDb) ρ7 pos (divLoopRevFinishState rW1 ρ7) pos
      (((ρ rW + 1) * (2880 * m + 520) + 2500 * m + 1800) +
        (6 * (p + k * divStepSize (ρ rW) + 4 * (ρ rW + 1) + 1) + 2) +
        (1 + (1 + (5 * (17 * (ρ rW + 1) + 4) + 1 + 2))))
      (encodeQuantumGates (compile m
        (divStepG Xb (p + k * divStepSize (ρ rW) + 4 * (ρ rW + 1) + 1)
          (ρ rDb) (ρ rW) (p + (k + 1) * divStepSize (ρ rW))).reverse)) := by
  have hds : divStepSize (ρ rW) = 5 * (ρ rW + 1) + 1 := rfl
  have hk1 : (k + 1) * divStepSize (ρ rW) = k * divStepSize (ρ rW) + divStepSize (ρ rW) := by
    rw [Nat.add_mul, Nat.one_mul]
  have hk2 : (k + 1 + 1) * divStepSize (ρ rW) = (k + 1) * divStepSize (ρ rW) + divStepSize (ρ rW) := by
    rw [Nat.add_mul, Nat.one_mul]
  set pCur := p + (k + 1) * divStepSize (ρ rW)
  set rbCur := p + k * divStepSize (ρ rW) + 4 * (ρ rW + 1) + 1
  have h8ds := emitDivStepRevAt_spec (m := m) (w := w) 8 10 rDb rW rW1 11
    (by decide) (by decide) (by omega) (by omega) (by omega) (by decide)
    ρ7 pos hz7 (by rw [hρ7W1, hρ7W])
    (by rw [hρ7_8]; omega)
    (by rw [hρ7_8, hρ7_11]; unfold Out at hXO; omega)
    (by rw [hρ7_10, hρ7W]; omega)
    (by rw [hρ7Db, hρ7W]; omega)
    (by rw [hρ7_11, hρ7W]; omega)
    (by rw [hρ7_10, hρ7W, hρ7_11]; unfold Out; left; omega)
    (by rw [hρ7Db, hρ7W, hρ7_11]; unfold Out at hDbO ⊢; rcases hDbO with h | h; · left; omega
        · right; omega)
  rw [hρ7_8, hρ7_10, hρ7Db, hρ7W, hρ7_11] at h8ds
  have h9z := zeroReg_spec (w := w) (10 : Fin 26) (ρ7 10) ρ7 pos rfl
  set ρ9 := setR ρ7 10 0
  have h10i := runs_inc (w := w) (8 : Fin 26) ρ9 pos
  set ρ10 := setR ρ9 8 (ρ9 8 + 1)
  have h11i := runs_inc (w := w) (9 : Fin 26) ρ10 pos
  set ρ11 := setR ρ10 9 (ρ10 9 + 1)
  have h12s := subCopies_spec (w := w) rW1 11 14
    (fin_ne_of_lt (Nat.lt_trans hW1 (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hW1 (by decide))) (by decide) 5 ρ11 pos
    (by simp [ρ11, ρ10, ρ9, setR_other, hz7 14 (by decide)])
  set ρ12 := setR ρ11 11 (ρ11 11 - 5 * ρ11 rW1)
  have h13d := runs_dec (w := w) (11 : Fin 26) ρ12 pos
  have hfin := runs_seq h8ds (runs_seq h9z (runs_seq h10i (runs_seq h11i (runs_seq h12s h13d))))
  simp only [List.append_nil] at hfin
  have hρ11W1 : ρ11 rW1 = ρ rW + 1 := by
    simp only [ρ11, ρ10, ρ9]
    rw [setR_other_of_lt7 _ 9 _ (by decide) rW1 hW1, setR_other_of_lt7 _ 8 _ (by decide) rW1 hW1,
      setR_other_of_lt7 _ 10 _ (by decide) rW1 hW1, hρ7W1]
  rw [hρ7_10, hρ11W1] at hfin
  have hstate : setR ρ12 11 (ρ12 11 - 1) = divLoopRevFinishState rW1 ρ7 := rfl
  rw [hstate] at hfin
  obtain ⟨c, hc, he⟩ := hfin
  refine ⟨c, ?_, ?_⟩
  · have hle :
        ((ρ rW + 1) * (2880 * m + 520) + 2500 * m + 1800) +
          (6 * rbCur + 2 + (1 + (1 + (5 * (17 * (ρ rW + 1) + 4) + 1 + 2)))) ≤
        ((ρ rW + 1) * (2880 * m + 520) + 2500 * m + 1800) +
          (6 * (p + k * divStepSize (ρ rW) + 4 * (ρ rW + 1) + 1) + 2) +
          (1 + (1 + (5 * (17 * (ρ rW + 1) + 4) + 1 + 2))) := by
      simp [rbCur, Nat.add_assoc]
    exact Nat.le_trans hc hle
  · simpa [divLoopRevFinish] using he

private theorem divLoopRevFinish_spec {m : Nat} {w : List OutSym} (rW rW1 rDb : Fin 26)
    (hW : rW.val < 7) (hW1 : rW1.val < 7) (hDb : rDb.val < 7)
    (k Xb Qb p : Nat) (ρ ρ7 : Regs 25) (pos : Nat)
    (_hz : ZeroFrom 14 ρ)
    (hlo7 : ∀ i : Fin 26, i.val < 7 → ρ7 i = ρ i)
    (hz7 : ZeroFrom 14 ρ7)
    (hρ7W : ρ7 rW = ρ rW) (hρ7W1 : ρ7 rW1 = ρ rW + 1) (hρ7Db : ρ7 rDb = ρ rDb)
    (hρ7_7 : ρ7 7 = k) (hρ7_8 : ρ7 8 = Xb) (hρ7_9 : ρ7 9 = Qb)
    (hρ7_10 : ρ7 10 = p + k * divStepSize (ρ rW) + 4 * (ρ rW + 1) + 1)
    (hρ7_11 : ρ7 11 = p + (k + 1) * divStepSize (ρ rW))
    (hρ7_12 : ρ7 12 = 0) (hρ7_13 : ρ7 13 = ρ 13)
    (hXm : Xb + (k + 1) ≤ m) (_hQm : Qb + (k + 1) ≤ m)
    (hDbm : ρ rDb + (ρ rW + 1) ≤ m)
    (hpm : p + (k + 1 + 1) * divStepSize (ρ rW) ≤ m)
    (hXO : Out Xb (k + 1) p ((k + 1 + 1) * divStepSize (ρ rW)))
    (_hQO : Out Qb (k + 1) p ((k + 1 + 1) * divStepSize (ρ rW)))
    (hDbO : Out (ρ rDb) (ρ rW + 1) p ((k + 1 + 1) * divStepSize (ρ rW))) :
    ∃ ρ13,
      (∀ i : Fin 26, i.val < 7 → ρ13 i = ρ i) ∧
      ZeroFrom 14 ρ13 ∧
      ρ13 7 = k ∧ ρ13 8 = Xb + 1 ∧ ρ13 9 = Qb + 1 ∧ ρ13 10 = 0 ∧
      ρ13 11 = p + k * divStepSize (ρ rW) ∧ ρ13 12 = 0 ∧ ρ13 13 = ρ 13 ∧
      Runs w (divLoopRevFinish rW rW1 rDb) ρ7 pos ρ13 pos
        (((ρ rW + 1) * (2880 * m + 520) + 2500 * m + 1800) +
          (6 * (p + k * divStepSize (ρ rW) + 4 * (ρ rW + 1) + 1) + 2) +
          (1 + (1 + (5 * (17 * (ρ rW + 1) + 4) + 1 + 2))))
        (encodeQuantumGates (compile m
          (divStepG Xb (p + k * divStepSize (ρ rW) + 4 * (ρ rW + 1) + 1)
            (ρ rDb) (ρ rW) (p + (k + 1) * divStepSize (ρ rW))).reverse)) := by
  obtain ⟨hlo13, hz13, hρ13_7, hρ13_8, hρ13_9, hρ13_10, hρ13_11, hρ13_12, hρ13_13⟩ :=
    divLoopRevFinish_regs_spec rW rW1 hW1 k Xb Qb p ρ ρ7 hlo7 hz7 hρ7W1
      hρ7_7 hρ7_8 hρ7_9 hρ7_11 hρ7_12 hρ7_13
  have hrun := divLoopRevFinish_runs_spec (m := m) (w := w) rW rW1 rDb hW hW1 hDb
    k Xb Qb p ρ ρ7 pos hz7 hρ7W hρ7W1 hρ7Db hρ7_8 hρ7_10 hρ7_11
    hXm hDbm hpm hXO hDbO
  exact ⟨divLoopRevFinishState rW1 ρ7, hlo13, hz13, hρ13_7, hρ13_8, hρ13_9, hρ13_10,
    hρ13_11, hρ13_12, hρ13_13, hrun⟩

set_option maxRecDepth 4000 in
private theorem divLoopRevBody_spec {m : Nat} {w : List OutSym} (rW rW1 rDb : Fin 26)
    (hW : rW.val < 7) (hW1 : rW1.val < 7) (hDb : rDb.val < 7)
    (k Xb Qb p : Nat) (ρ : Regs 25) (pos : Nat)
    (hz : ZeroFrom 14 ρ)
    (hW1eq : ρ rW1 = ρ rW + 1)
    (h7 : ρ 7 = k + 1) (h8 : ρ 8 = Xb) (h9 : ρ 9 = Qb) (h10 : ρ 10 = 0)
    (h11 : ρ 11 = p + (k + 1) * divStepSize (ρ rW)) (h12 : ρ 12 = 0)
    (hXm : Xb + (k + 1) ≤ m) (hQm : Qb + (k + 1) ≤ m)
    (hDbm : ρ rDb + (ρ rW + 1) ≤ m)
    (hpm : p + (k + 1 + 1) * divStepSize (ρ rW) ≤ m)
    (hXO : Out Xb (k + 1) p ((k + 1 + 1) * divStepSize (ρ rW)))
    (hQO : Out Qb (k + 1) p ((k + 1 + 1) * divStepSize (ρ rW)))
    (hDbO : Out (ρ rDb) (ρ rW + 1) p ((k + 1 + 1) * divStepSize (ρ rW))) :
    ∃ ρ13,
      (∀ i : Fin 26, i.val < 7 → ρ13 i = ρ i) ∧
      ZeroFrom 14 ρ13 ∧
      ρ13 7 = k ∧ ρ13 8 = Xb + 1 ∧ ρ13 9 = Qb + 1 ∧ ρ13 10 = 0 ∧
      ρ13 11 = p + k * divStepSize (ρ rW) ∧ ρ13 12 = 0 ∧ ρ13 13 = ρ 13 ∧
      Runs w (divLoopRevBody rW rW1 rDb) ρ pos ρ13 pos
        ((ρ rW + 1) * (2880 * m + 520) + 3300 * m + 2300 - 4)
        ((encodeQuantumGates (compile m
            [AG.cx (p + (k + 1) * divStepSize (ρ rW) + 3 * (ρ rW + 1)) Qb]) ++
          encodeQuantumGates (compile m
            (divStepG Xb (p + k * divStepSize (ρ rW) + 4 * (ρ rW + 1) + 1)
              (ρ rDb) (ρ rW) (p + (k + 1) * divStepSize (ρ rW))).reverse))) := by
  obtain ⟨ρ7, hlo7, hz7, hρ7W, hρ7W1, hρ7Db, hρ7_7, hρ7_8, hρ7_9, hρ7_10, hρ7_11, hρ7_12, hρ7_13,
      hsetup⟩ :=
    divLoopRevSetup_spec (m := m) (w := w) rW rW1 rDb hW hW1 hDb k Xb Qb p ρ pos
      hz hW1eq h7 h8 h9 h10 h11 h12 hXm hQm hDbm hpm hXO hQO hDbO
  obtain ⟨ρ13, hlo13, hz13, hρ13_7, hρ13_8, hρ13_9, hρ13_10, hρ13_11, hρ13_12, hρ13_13, hfinish⟩ :=
    divLoopRevFinish_spec (m := m) (w := w) rW rW1 rDb hW hW1 hDb k Xb Qb p ρ ρ7 pos
      hz hlo7 hz7 hρ7W hρ7W1 hρ7Db hρ7_7 hρ7_8 hρ7_9 hρ7_10 hρ7_11 hρ7_12 hρ7_13
      hXm hQm hDbm hpm hXO hQO hDbO
  have hbody := runs_divLoopRevBody_of_parts hsetup hfinish
  refine ⟨ρ13, hlo13, hz13, hρ13_7, hρ13_8, hρ13_9, hρ13_10, hρ13_11, hρ13_12, hρ13_13, ?_⟩
  refine runs_mono ?_ hbody
  set pCur := p + (k + 1) * divStepSize (ρ rW)
  set rbCur := p + k * divStepSize (ρ rW) + 4 * (ρ rW + 1) + 1
  have hds : divStepSize (ρ rW) = 5 * (ρ rW + 1) + 1 := rfl
  have hk2 : (k + 1 + 1) * divStepSize (ρ rW) = (k + 1) * divStepSize (ρ rW) + divStepSize (ρ rW) := by
    rw [Nat.add_mul, Nat.one_mul]
  obtain ⟨W0, hW0⟩ : ∃ W0, ρ rW = W0 := ⟨_, rfl⟩
  have hstep : pCur + divStepSize (ρ rW) ≤ m := by
    simp only [pCur]; rw [Nat.add_assoc, ← hk2]; exact hpm
  have hp' : pCur + 5 * (ρ rW + 1) + 1 ≤ m := by
    have := hstep; rw [hds] at this; omega
  have hrb' : rbCur ≤ m := by
    have hle : rbCur ≤ pCur := by
      have hk1 : (k + 1) * divStepSize (ρ rW) =
          k * divStepSize (ρ rW) + divStepSize (ρ rW) := by
        rw [Nat.add_mul, Nat.one_mul]
      dsimp [pCur, rbCur]; rw [hk1, hds]; omega
    have hpCur : pCur ≤ m := Nat.le_trans (Nat.le_add_right _ _) hstep
    exact Nat.le_trans hle hpCur
  have hWle : ρ rW + 1 ≤ m := by
    have := hDbm; omega
  let cb :=
    (2 + (1 * (16 * pCur + 10) + 1 +
      (1 * (17 * (ρ rW + 1) + 4) + 1 +
      (1 * (16 * pCur + 10) + 1 +
      (3 * (16 * (ρ rW + 1) + 10) + 1 +
      (276 * m + 70 +
      (6 * (pCur + 3 * (ρ rW + 1)) + 2))))))) +
    (((ρ rW + 1) * (2880 * m + 520) + 2500 * m + 1800) +
      (6 * rbCur + 2) +
      (1 + (1 + (5 * (17 * (ρ rW + 1) + 4) + 1 + 2))))
  have hbound : cb ≤
      2 + (1 * (16 * pCur + 10) + 1 + (1 * (17 * (ρ rW + 1) + 4) + 1 + (1 * (16 * pCur + 10) + 1 +
        (3 * (16 * (ρ rW + 1) + 10) + 1 + (276 * m + 70 + (6 * (pCur + 3 * (ρ rW + 1)) + 2 +
        ((ρ rW + 1) * (2880 * m + 520) + 2500 * m + 1800 + (6 * rbCur + 2 +
          (1 + (1 + (5 * (17 * (ρ rW + 1) + 4) + 1 + 2))))))))))) := by
    simp [cb, Nat.add_assoc]
  have hcost := divLoopRev_step_cost m (ρ rW) pCur rbCur cb
    ((ρ rW + 1) * (2880 * m + 520)) hp' hrb' hWle hbound
  -- close `hbody.bound ≤ target` using `hcost : cb + 4 ≤ target + 4`
  have hbody_le : cb ≤ (ρ rW + 1) * (2880 * m + 520) + 3300 * m + 2300 - 4 := by
    omega
  -- `hbody` bound is definitionally the setup/finish sum, i.e. `cb` after unfolding `pCur`/`rbCur`
  simpa [cb, pCur, rbCur, Nat.add_assoc] using hbody_le

set_option maxRecDepth 4000 in
theorem emitDivLoopRevTail_spec {m : Nat} {w : List OutSym} (rW rW1 rDb : Fin 26)
    (hW : rW.val < 7) (hW1 : rW1.val < 7) (hDb : rDb.val < 7) :
    ∀ (k Xb Qb p : Nat) (ρ : Regs 25) (pos : Nat),
      ZeroFrom 14 ρ →
      ρ rW1 = ρ rW + 1 →
      ρ 7 = k → ρ 8 = Xb → ρ 9 = Qb → ρ 10 = 0 → ρ 11 = p + k * divStepSize (ρ rW) → ρ 12 = 0 →
      Xb + k ≤ m → Qb + k ≤ m → ρ rDb + (ρ rW + 1) ≤ m →
      p + (k + 1) * divStepSize (ρ rW) ≤ m →
      Out Xb k p ((k + 1) * divStepSize (ρ rW)) →
      Out Qb k p ((k + 1) * divStepSize (ρ rW)) →
      Out (ρ rDb) (ρ rW + 1) p ((k + 1) * divStepSize (ρ rW)) →
      ∃ ρ', (∀ i : Fin 26, i.val < 7 → ρ' i = ρ i) ∧
        ZeroFrom 14 ρ' ∧
        ρ' 7 = 0 ∧ ρ' 8 = Xb + k ∧ ρ' 9 = Qb + k ∧ ρ' 10 = 0 ∧ ρ' 11 = p ∧ ρ' 12 = 0 ∧ ρ' 13 = ρ 13 ∧
        Runs w (emitDivLoopRevTail rW rW1 rDb) ρ pos ρ' pos
          (k * ((ρ rW + 1) * (2880 * m + 520) + 3300 * m + 2300) + 2)
          (encodeQuantumGates (compile m
            (divLoopG Xb (ρ rDb) Qb (ρ rW) k (p + 4 * (ρ rW + 1) + 1) (p + divStepSize (ρ rW))).reverse))
  | 0, Xb, Qb, p, ρ, pos, hz, _, h7, h8, h9, h10, h11, h12, _, _, _, _, _, _, _ => by
    refine ⟨ρ, fun _ _ => rfl, hz, h7, by omega, by omega, h10, by simpa using h11, h12, rfl, ?_⟩
    simp only [divLoopG, List.reverse_nil, compile]
    exact ⟨2, by omega, Exec.whileZ h7⟩
  | k + 1, Xb, Qb, p, ρ, pos, hz, hW1eq, h7, h8, h9, h10, h11, h12,
      hXm, hQm, hDbm, hpm, hXO, hQO, hDbO => by
    obtain ⟨ρ13, hlo13, hz13, hρ13_7, hρ13_8, hρ13_9, hρ13_10, hρ13_11, hρ13_12, hρ13_13, hbody⟩ :=
      divLoopRevBody_spec (m := m) (w := w) rW rW1 rDb hW hW1 hDb k Xb Qb p ρ pos
        hz hW1eq h7 h8 h9 h10 h11 h12 hXm hQm hDbm hpm hXO hQO hDbO
    have hrec := emitDivLoopRevTail_spec (m := m) (w := w) rW rW1 rDb hW hW1 hDb
      k (Xb + 1) (Qb + 1) p ρ13 pos hz13
      (by rw [hlo13 rW1 hW1, hlo13 rW hW]; exact hW1eq)
      hρ13_7 hρ13_8 hρ13_9 hρ13_10 (by rw [hlo13 rW hW]; exact hρ13_11) hρ13_12
      (by omega) (by omega)
      (by rw [hlo13 rDb hDb, hlo13 rW hW]; exact hDbm)
      (by
        rw [hlo13 rW hW]
        have hle : (k + 1) * divStepSize (ρ rW) ≤ (k + 1 + 1) * divStepSize (ρ rW) :=
          Nat.mul_le_mul_right _ (Nat.le_succ _)
        omega)
      (by
        rw [hlo13 rW hW]; unfold Out at hXO ⊢
        have hle : (k + 1) * divStepSize (ρ rW) ≤ (k + 1 + 1) * divStepSize (ρ rW) :=
          Nat.mul_le_mul_right _ (Nat.le_succ _)
        rcases hXO with h | h
        · left; omega
        · right; omega)
      (by
        rw [hlo13 rW hW]; unfold Out at hQO ⊢
        have hle : (k + 1) * divStepSize (ρ rW) ≤ (k + 1 + 1) * divStepSize (ρ rW) :=
          Nat.mul_le_mul_right _ (Nat.le_succ _)
        rcases hQO with h | h
        · left; omega
        · right; omega)
      (by
        rw [hlo13 rDb hDb, hlo13 rW hW]; unfold Out at hDbO ⊢
        have hle : (k + 1) * divStepSize (ρ rW) ≤ (k + 1 + 1) * divStepSize (ρ rW) :=
          Nat.mul_le_mul_right _ (Nat.le_succ _)
        rcases hDbO with h | h
        · left; omega
        · right; omega)
    rw [hlo13 rDb hDb, hlo13 rW hW, hρ13_13] at hrec
    obtain ⟨ρ', hlo', hz', h7', h8', h9', h10', h11', h12', h13', hrun'⟩ := hrec
    refine ⟨ρ', fun i hi => by rw [hlo' i hi, hlo13 i hi], hz', h7', by omega, by omega,
      h10', h11', h12', h13', ?_⟩
    obtain ⟨cb, hcb, heb⟩ := hbody
    obtain ⟨cr, hcr, her⟩ := hrun'
    have htot : (k + 1) * ((ρ rW + 1) * (2880 * m + 520) + 3300 * m + 2300) + 2 =
        k * ((ρ rW + 1) * (2880 * m + 520) + 3300 * m + 2300) + 2 +
        ((ρ rW + 1) * (2880 * m + 520) + 3300 * m + 2300) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hout := divLoopRev_out_eq m Xb (ρ rDb) Qb (ρ rW) k p
    rw [← hout]
    refine ⟨cb + cr + 4, ?_, Exec.whileS (by omega : ρ 7 ≠ 0) heb her⟩
    omega


/-- Load `ρ rP + 2 * (ρ rW + 1) + ρ rW * divStepSize (ρ rW)` into zeroed reg `11` using reg `13` as loop counter
    and `14` as `addCopies` tmp. -/
def loadDivLastP (rW rW1 rP : Fin 26) : Stmt 25 :=
  .seq (addCopies rP 11 14 1)
  (.seq (addCopies rW1 11 14 2)
  (.seq (addCopies rW 13 14 1)
        (.whileNZ 13 (.seq (.dec 13) (.seq (addCopies rW1 11 14 5) (.inc 11))))))

private theorem loadDivLastP_loop {m : Nat} {w : List OutSym} (rW1 : Fin 26) (hW1 : rW1.val < 7) :
    ∀ (k pCur : Nat) (ρ : Regs 25) (pos : Nat),
      ZeroFrom 14 ρ → ρ 13 = k → ρ 11 = pCur → ρ rW1 ≤ m →
      Runs w (.whileNZ 13 (.seq (.dec 13) (.seq (addCopies rW1 11 14 5) (.inc 11)))) ρ pos
        (setR (setR ρ 11 (pCur + k * (5 * ρ rW1 + 1))) 13 0) pos
        (k * (80 * m + 60) + 2) []
  | 0, pCur, ρ, pos, _, h13, h11, _ => by
    have hfin : setR (setR ρ 11 (pCur + 0 * (5 * ρ rW1 + 1))) 13 0 = ρ := by
      funext i
      by_cases h1 : i = 13
      · subst h1; simp [setR_same, h13]
      · rw [setR_other _ _ h1]
        by_cases h2 : i = 11
        · subst h2; simp [setR_same, h11]
        · rw [setR_other _ _ h2]
    rw [hfin]
    exact ⟨2, by omega, Exec.whileZ h13⟩
  | k + 1, pCur, ρ, pos, hz, h13, h11, hW1m => by
    have h1 := runs_dec (w := w) (13 : Fin 26) ρ pos
    set ρ1 := setR ρ 13 (ρ 13 - 1)
    have h2 := addCopies_spec (w := w) rW1 11 14
      (fin_ne_of_lt (Nat.lt_trans hW1 (by decide)))
      (fin_ne_of_lt (Nat.lt_trans hW1 (by decide))) (by decide) 5 ρ1 pos
      (by simp [ρ1, setR_other, hz 14 (by decide)])
    set ρ2 := setR ρ1 11 (ρ1 11 + 5 * ρ1 rW1)
    have h3 := runs_inc (w := w) (11 : Fin 26) ρ2 pos
    set ρ3 := setR ρ2 11 (ρ2 11 + 1)
    have hbody := runs_seq h1 (runs_seq h2 h3)
    simp only [List.append_nil] at hbody
    have hρ1W1 : ρ1 rW1 = ρ rW1 := by simp only [ρ1]; rw [setR_other_of_lt7 _ 13 _ (by decide) rW1 hW1]
    have hρ3W1 : ρ3 rW1 = ρ rW1 := by
      simp only [ρ3, ρ2]; rw [setR_other_of_lt7 _ 11 _ (by decide) rW1 hW1,
        setR_other_of_lt7 _ 11 _ (by decide) rW1 hW1, hρ1W1]
    have hz3 : ZeroFrom 14 ρ3 := fun i hi => by
      simp only [ρ3, ρ2, ρ1]; (repeat first | rw [setR_ge14_7 _ _ i hi] | rw [setR_ge14_8 _ _ i hi] | rw [setR_ge14_9 _ _ i hi] | rw [setR_ge14_10 _ _ i hi] | rw [setR_ge14_11 _ _ i hi] | rw [setR_ge14_12 _ _ i hi] | rw [setR_ge14_13 _ _ i hi]); exact hz i hi
    have hρ3_13 : ρ3 13 = k := by simp [ρ3, ρ2, ρ1, setR_other, setR_same, h13]
    have hρ3_11 : ρ3 11 = pCur + (5 * ρ rW1 + 1) := by
      simp only [ρ3, ρ2, setR_same, hρ1W1]; simp [ρ1, setR_other, h11]; omega
    have hrec := loadDivLastP_loop (m := m) (w := w) rW1 hW1 k (pCur + (5 * ρ rW1 + 1)) ρ3 pos
      hz3 hρ3_13 hρ3_11 (by rw [hρ3W1]; exact hW1m)
    rw [hρ3W1] at hrec
    have hfin : setR (setR ρ3 11 (pCur + (5 * ρ rW1 + 1) + k * (5 * ρ rW1 + 1))) 13 0 =
        setR (setR ρ 11 (pCur + (k + 1) * (5 * ρ rW1 + 1))) 13 0 := by
      funext i
      by_cases hi1 : i = 13
      · subst hi1; simp [setR_same]
      · rw [setR_other _ _ hi1, setR_other _ _ hi1]
        by_cases hi2 : i = 11
        · subst hi2; simp [setR_same, Nat.add_mul, Nat.one_mul]; omega
        · simp [ρ3, ρ2, ρ1, setR_other _ _ hi1, setR_other _ _ hi2]
    rw [hfin] at hrec
    obtain ⟨cb, hcb, heb⟩ := hbody
    obtain ⟨cr, hcr, her⟩ := hrec
    rw [hρ1W1] at hcb
    have htot : (k + 1) * (80 * m + 60) + 2 = k * (80 * m + 60) + 2 + (80 * m + 60) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    exact ⟨cb + cr + 4, by omega, Exec.whileS (by omega : ρ 13 ≠ 0) heb her⟩

/-- Setup stage for `emitDivRevAt`: loads Tier-2 registers `7, 8, 9, 11` for the reverse division loop. -/
def emitDivRevSetup (rXb rW rW1 rP : Fin 26) : Stmt 25 :=
  .seq (addCopies rW 7 14 1)
  (.seq (addCopies rXb 8 14 1)
  (.seq (addCopies rP 9 14 1)
  (.seq (addCopies rW1 9 14 1)
        (loadDivLastP rW rW1 rP))))

private theorem emitDivRevSetup_spec {m : Nat} {w : List OutSym} (rXb rW rW1 rP : Fin 26)
    (hXb : rXb.val < 7) (hW : rW.val < 7) (hW1 : rW1.val < 7) (hP : rP.val < 7)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 7 ρ)
    (hW1eq : ρ rW1 = ρ rW + 1)
    (hXm : ρ rXb ≤ m) (hPm : ρ rP + (ρ rW + 1) ≤ m) :
    ∃ ρ5, (∀ i : Fin 26, i.val < 7 → ρ5 i = ρ i) ∧ ZeroFrom 14 ρ5 ∧
      ρ5 7 = ρ rW ∧ ρ5 8 = ρ rXb ∧ ρ5 9 = ρ rP + (ρ rW + 1) ∧ ρ5 10 = 0 ∧
      ρ5 11 = (ρ rP + (ρ rW + 1) + (ρ rW + 1)) + ρ rW * divStepSize (ρ rW) ∧
      ρ5 12 = 0 ∧ ρ5 13 = 0 ∧
      Runs w (emitDivRevSetup rXb rW rW1 rP) ρ pos ρ5 pos
        (ρ rW * (80 * m + 60) + 150 * m + 100) [] := by
  have hds : divStepSize (ρ rW) = 5 * (ρ rW + 1) + 1 := rfl
  have h1 := addCopies_spec (w := w) rW 7 14 (fin_ne_of_lt hW)
    (fin_ne_of_lt (Nat.lt_trans hW (by decide))) (by decide) 1 ρ pos (hz 14 (by decide))
  obtain ⟨ρ1, hρ1_def⟩ : ∃ x, x = setR ρ 7 (ρ 7 + 1 * ρ rW) := ⟨_, rfl⟩
  rw [← hρ1_def] at h1
  have h2 := addCopies_spec (w := w) rXb 8 14 (fin_ne_of_lt (Nat.lt_trans hXb (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hXb (by decide))) (by decide) 1 ρ1 pos
    (by simp [hρ1_def, setR_other, hz 14 (by decide)])
  obtain ⟨ρ2, hρ2_def⟩ : ∃ x, x = setR ρ1 8 (ρ1 8 + 1 * ρ1 rXb) := ⟨_, rfl⟩
  rw [← hρ2_def] at h2
  have h3 := addCopies_spec (w := w) rP 9 14 (fin_ne_of_lt (Nat.lt_trans hP (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hP (by decide))) (by decide) 1 ρ2 pos
    (by simp [hρ2_def, hρ1_def, setR_other, hz 14 (by decide)])
  obtain ⟨ρ3, hρ3_def⟩ : ∃ x, x = setR ρ2 9 (ρ2 9 + 1 * ρ2 rP) := ⟨_, rfl⟩
  rw [← hρ3_def] at h3
  have h4 := addCopies_spec (w := w) rW1 9 14 (fin_ne_of_lt (Nat.lt_trans hW1 (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hW1 (by decide))) (by decide) 1 ρ3 pos
    (by simp [hρ3_def, hρ2_def, hρ1_def, setR_other, hz 14 (by decide)])
  obtain ⟨ρ4, hρ4_def⟩ : ∃ x, x = setR ρ3 9 (ρ3 9 + 1 * ρ3 rW1) := ⟨_, rfl⟩
  rw [← hρ4_def] at h4
  have h5a := addCopies_spec (w := w) rP 11 14 (fin_ne_of_lt (Nat.lt_trans hP (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hP (by decide))) (by decide) 1 ρ4 pos
    (by simp [hρ4_def, hρ3_def, hρ2_def, hρ1_def, setR_other, hz 14 (by decide)])
  obtain ⟨ρ5a, hρ5a_def⟩ : ∃ x, x = setR ρ4 11 (ρ4 11 + 1 * ρ4 rP) := ⟨_, rfl⟩
  rw [← hρ5a_def] at h5a
  have h5b := addCopies_spec (w := w) rW1 11 14 (fin_ne_of_lt (Nat.lt_trans hW1 (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hW1 (by decide))) (by decide) 2 ρ5a pos
    (by simp [hρ5a_def, hρ4_def, hρ3_def, hρ2_def, hρ1_def, setR_other, hz 14 (by decide)])
  obtain ⟨ρ5b, hρ5b_def⟩ : ∃ x, x = setR ρ5a 11 (ρ5a 11 + 2 * ρ5a rW1) := ⟨_, rfl⟩
  rw [← hρ5b_def] at h5b
  have h5c := addCopies_spec (w := w) rW 13 14 (fin_ne_of_lt (Nat.lt_trans hW (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hW (by decide))) (by decide) 1 ρ5b pos
    (by simp [hρ5b_def, hρ5a_def, hρ4_def, hρ3_def, hρ2_def, hρ1_def, setR_other, hz 14 (by decide)])
  obtain ⟨ρ5c, hρ5c_def⟩ : ∃ x, x = setR ρ5b 13 (ρ5b 13 + 1 * ρ5b rW) := ⟨_, rfl⟩
  rw [← hρ5c_def] at h5c
  have hρ1Xb : ρ1 rXb = ρ rXb := by simp only [hρ1_def]; rw [setR_other_of_lt7 _ 7 _ (by decide) rXb hXb]
  have hρ2P : ρ2 rP = ρ rP := by simp only [hρ2_def, hρ1_def]; rw [setR_other_of_lt7 _ 8 _ (by decide) rP hP, setR_other_of_lt7 _ 7 _ (by decide) rP hP]
  have hρ3W1 : ρ3 rW1 = ρ rW + 1 := by
    simp only [hρ3_def, hρ2_def, hρ1_def]; rw [setR_other_of_lt7 _ 9 _ (by decide) rW1 hW1,
      setR_other_of_lt7 _ 8 _ (by decide) rW1 hW1, setR_other_of_lt7 _ 7 _ (by decide) rW1 hW1, hW1eq]
  have hρ4P : ρ4 rP = ρ rP := by
    simp only [hρ4_def, hρ3_def]; rw [setR_other_of_lt7 _ 9 _ (by decide) rP hP, setR_other_of_lt7 _ 9 _ (by decide) rP hP, hρ2P]
  have hρ5aW1 : ρ5a rW1 = ρ rW + 1 := by
    simp only [hρ5a_def, hρ4_def]; rw [setR_other_of_lt7 _ 11 _ (by decide) rW1 hW1, setR_other_of_lt7 _ 9 _ (by decide) rW1 hW1, hρ3W1]
  have hρ5bW : ρ5b rW = ρ rW := by
    simp only [hρ5b_def, hρ5a_def, hρ4_def, hρ3_def, hρ2_def, hρ1_def]
    rw [setR_other_of_lt7 _ 11 _ (by decide) rW hW, setR_other_of_lt7 _ 11 _ (by decide) rW hW,
      setR_other_of_lt7 _ 9 _ (by decide) rW hW, setR_other_of_lt7 _ 9 _ (by decide) rW hW,
      setR_other_of_lt7 _ 8 _ (by decide) rW hW, setR_other_of_lt7 _ 7 _ (by decide) rW hW]
  have hρ5cW1 : ρ5c rW1 = ρ rW + 1 := by
    simp only [hρ5c_def, hρ5b_def]; rw [setR_other_of_lt7 _ 13 _ (by decide) rW1 hW1, setR_other_of_lt7 _ 11 _ (by decide) rW1 hW1, hρ5aW1]
  have hz5c : ZeroFrom 14 ρ5c := fun i hi => by
    simp only [hρ5c_def, hρ5b_def, hρ5a_def, hρ4_def, hρ3_def, hρ2_def, hρ1_def]
    (repeat first | rw [setR_ge14_7 _ _ i hi] | rw [setR_ge14_8 _ _ i hi] | rw [setR_ge14_9 _ _ i hi] | rw [setR_ge14_10 _ _ i hi] | rw [setR_ge14_11 _ _ i hi] | rw [setR_ge14_12 _ _ i hi] | rw [setR_ge14_13 _ _ i hi])
    exact hz i (by omega)
  have hρ5c_13 : ρ5c 13 = ρ rW := by
    simp only [hρ5c_def, setR_same, hρ5bW]
    simp [hρ5b_def, hρ5a_def, hρ4_def, hρ3_def, hρ2_def, hρ1_def, setR_other, hz 13 (by decide)]
  have hρ5c_11 : ρ5c 11 = ρ rP + (ρ rW + 1) + (ρ rW + 1) := by
    simp only [hρ5c_def, setR_other _ _ (by decide : (11 : Fin 26) ≠ 13)]
    simp only [hρ5b_def, setR_same, hρ5aW1]; simp only [hρ5a_def, setR_same, hρ4P]
    simp [hρ4_def, hρ3_def, hρ2_def, hρ1_def, setR_other, hz 11 (by decide)]; omega
  have h5d := loadDivLastP_loop (m := m) (w := w) rW1 hW1 (ρ rW) (ρ rP + (ρ rW + 1) + (ρ rW + 1))
    ρ5c pos hz5c hρ5c_13 hρ5c_11 (by rw [hρ5cW1]; omega)
  rw [hρ5cW1] at h5d
  obtain ⟨ρ5, hρ5_def⟩ : ∃ x, x = setR (setR ρ5c 11 (ρ rP + (ρ rW + 1) + (ρ rW + 1) + ρ rW * (5 * (ρ rW + 1) + 1))) 13 0 := ⟨_, rfl⟩
  rw [← hρ5_def] at h5d
  have hlo5 : ∀ i : Fin 26, i.val < 7 → ρ5 i = ρ i := fun i hi => by
    simp only [hρ5_def, hρ5c_def, hρ5b_def, hρ5a_def, hρ4_def, hρ3_def, hρ2_def, hρ1_def]
    (repeat first | rw [setR_lt7_7 _ _ i hi] | rw [setR_lt7_8 _ _ i hi] | rw [setR_lt7_9 _ _ i hi] | rw [setR_lt7_10 _ _ i hi] | rw [setR_lt7_11 _ _ i hi] | rw [setR_lt7_12 _ _ i hi] | rw [setR_lt7_13 _ _ i hi])
  have hz5 : ZeroFrom 14 ρ5 := fun i hi => by
    simp only [hρ5_def]
    (repeat first | rw [setR_ge14_7 _ _ i hi] | rw [setR_ge14_8 _ _ i hi] | rw [setR_ge14_9 _ _ i hi] | rw [setR_ge14_10 _ _ i hi] | rw [setR_ge14_11 _ _ i hi] | rw [setR_ge14_12 _ _ i hi] | rw [setR_ge14_13 _ _ i hi])
    exact hz5c i hi
  have hρ5_7 : ρ5 7 = ρ rW := by
    simp only [hρ5_def, hρ5c_def, hρ5b_def, hρ5a_def, hρ4_def, hρ3_def, hρ2_def,
      setR_other _ _ (by decide : (7 : Fin 26) ≠ 13), setR_other _ _ (by decide : (7 : Fin 26) ≠ 11),
      setR_other _ _ (by decide : (7 : Fin 26) ≠ 9), setR_other _ _ (by decide : (7 : Fin 26) ≠ 8)]
    simp [hρ1_def, setR_same, hz 7 (by decide)]
  have hρ5_8 : ρ5 8 = ρ rXb := by
    simp only [hρ5_def, hρ5c_def, hρ5b_def, hρ5a_def, hρ4_def, hρ3_def,
      setR_other _ _ (by decide : (8 : Fin 26) ≠ 13), setR_other _ _ (by decide : (8 : Fin 26) ≠ 11),
      setR_other _ _ (by decide : (8 : Fin 26) ≠ 9)]
    simp only [hρ2_def, setR_same, hρ1Xb]; simp [hρ1_def, setR_other, hz 8 (by decide)]
  have hρ5_9 : ρ5 9 = ρ rP + (ρ rW + 1) := by
    simp only [hρ5_def, hρ5c_def, hρ5b_def, hρ5a_def,
      setR_other _ _ (by decide : (9 : Fin 26) ≠ 13), setR_other _ _ (by decide : (9 : Fin 26) ≠ 11)]
    simp only [hρ4_def, setR_same, hρ3W1]; simp only [hρ3_def, setR_same, hρ2P]
    simp [hρ2_def, hρ1_def, setR_other, hz 9 (by decide)]
  have hρ5_10 : ρ5 10 = 0 := by
    simp only [hρ5_def, hρ5c_def, hρ5b_def, hρ5a_def, hρ4_def, hρ3_def, hρ2_def, hρ1_def,
      setR_other _ _ (by decide : (10 : Fin 26) ≠ 13), setR_other _ _ (by decide : (10 : Fin 26) ≠ 11),
      setR_other _ _ (by decide : (10 : Fin 26) ≠ 9), setR_other _ _ (by decide : (10 : Fin 26) ≠ 8),
      setR_other _ _ (by decide : (10 : Fin 26) ≠ 7), hz 10 (by decide)]
  have hρ5_11 : ρ5 11 = (ρ rP + (ρ rW + 1) + (ρ rW + 1)) + ρ rW * divStepSize (ρ rW) := by
    simp [hρ5_def, setR_other, setR_same, hds]
  have hρ5_12 : ρ5 12 = 0 := by
    simp only [hρ5_def, hρ5c_def, hρ5b_def, hρ5a_def, hρ4_def, hρ3_def, hρ2_def, hρ1_def,
      setR_other _ _ (by decide : (12 : Fin 26) ≠ 13), setR_other _ _ (by decide : (12 : Fin 26) ≠ 11),
      setR_other _ _ (by decide : (12 : Fin 26) ≠ 9), setR_other _ _ (by decide : (12 : Fin 26) ≠ 8),
      setR_other _ _ (by decide : (12 : Fin 26) ≠ 7), hz 12 (by decide)]
  have hρ5_13 : ρ5 13 = 0 := by simp [hρ5_def, setR_same]
  have hseq := runs_seq h1 (runs_seq h2 (runs_seq h3 (runs_seq h4
    (runs_seq h5a (runs_seq h5b (runs_seq h5c h5d))))))
  simp only [List.append_nil] at hseq
  rw [hρ1Xb, hρ2P, hρ3W1, hρ4P, hρ5aW1, hρ5bW] at hseq
  exact ⟨ρ5, hlo5, hz5, hρ5_7, hρ5_8, hρ5_9, hρ5_10, hρ5_11, hρ5_12, hρ5_13,
    runs_mono (by omega) hseq⟩

/-- Post-loop stage for `emitDivRevAt`: emits the final CX, the base reverse `divStepG`, and zeroes Tier 2. -/
def emitDivRevPost (rDb rW rW1 rP : Fin 26) : Stmt 25 :=
  .seq (addCopies 11 12 14 1)
  (.seq (addCopies rW1 12 14 3)
  (.seq (emitCXOff 12 9 0 0)
  (.seq (zeroReg 12)
  (.seq (emitDivStepRevAt 8 rP rDb rW rW1 11)
        zeroTier2))))

private theorem emitDivRevPost_spec {m : Nat} {w : List OutSym} (rXb rDb rW rW1 rP : Fin 26)
    (hDb : rDb.val < 7) (hW : rW.val < 7) (hW1 : rW1.val < 7) (hP : rP.val < 7)
    (ρ ρ6 : Regs 25) (pos : Nat) (hz : ZeroFrom 7 ρ)
    (hlo6' : ∀ i : Fin 26, i.val < 7 → ρ6 i = ρ i) (hz6 : ZeroFrom 14 ρ6)
    (hρ6_7 : ρ6 7 = 0) (hρ6_8 : ρ6 8 = ρ rXb + ρ rW)
    (hρ6_9 : ρ6 9 = ρ rP + (ρ rW + 1) + ρ rW) (hρ6_10 : ρ6 10 = 0)
    (hρ6_11 : ρ6 11 = ρ rP + (ρ rW + 1) + (ρ rW + 1)) (hρ6_12 : ρ6 12 = 0) (hρ6_13 : ρ6 13 = 0)
    (hW1eq : ρ rW1 = ρ rW + 1)
    (hXm : ρ rXb + (ρ rW + 1) ≤ m) (hDbm : ρ rDb + (ρ rW + 1) ≤ m)
    (hPm : ρ rP + divSize (ρ rW) (ρ rW + 1) ≤ m)
    (hXP : Out (ρ rXb) (ρ rW + 1) (ρ rP) (divSize (ρ rW) (ρ rW + 1)))
    (hDbP : Out (ρ rDb) (ρ rW + 1) (ρ rP) (divSize (ρ rW) (ρ rW + 1))) :
    Runs w (emitDivRevPost rDb rW rW1 rP) ρ6 pos ρ pos
      ((ρ rW + 1) * (2880 * m + 520) + 2900 * m + 2100)
      (encodeQuantumGates (compile m
        [AG.cx (ρ rP + (ρ rW + 1) + (ρ rW + 1) + 3 * (ρ rW + 1)) (ρ rP + (ρ rW + 1) + ρ rW)]) ++
       encodeQuantumGates (compile m
        (divStepG (ρ rXb + ρ rW) (ρ rP) (ρ rDb) (ρ rW) (ρ rP + (ρ rW + 1) + (ρ rW + 1))).reverse)) := by
  have hdz : divSize (ρ rW) (ρ rW + 1) = (ρ rW + 1) + (ρ rW + 1) + (ρ rW + 1) * divStepSize (ρ rW) := rfl
  have hds : divStepSize (ρ rW) = 5 * (ρ rW + 1) + 1 := rfl
  have hds1 : divStepSize (ρ rW) ≤ (ρ rW + 1) * divStepSize (ρ rW) := by
    calc divStepSize (ρ rW) = 1 * divStepSize (ρ rW) := (Nat.one_mul _).symm
      _ ≤ (ρ rW + 1) * divStepSize (ρ rW) := Nat.mul_le_mul_right _ (Nat.succ_pos _)
  have h7a := addCopies_spec (w := w) 11 12 14 (by decide) (by decide) (by decide) 1 ρ6 pos
    (hz6 14 (by decide))
  obtain ⟨ρ7a, hρ7a_def⟩ : ∃ x, x = setR ρ6 12 (ρ6 12 + 1 * ρ6 11) := ⟨_, rfl⟩
  rw [← hρ7a_def] at h7a
  have h7b := addCopies_spec (w := w) rW1 12 14
    (fin_ne_of_lt (Nat.lt_trans hW1 (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hW1 (by decide))) (by decide) 3 ρ7a pos
    (by simp [hρ7a_def, setR_other, hz6 14 (by decide)])
  obtain ⟨ρ7b, hρ7b_def⟩ : ∃ x, x = setR ρ7a 12 (ρ7a 12 + 3 * ρ7a rW1) := ⟨_, rfl⟩
  rw [← hρ7b_def] at h7b
  have hρ7aW1 : ρ7a rW1 = ρ rW + 1 := by
    simp only [hρ7a_def]; rw [setR_other_of_lt7 _ 12 _ (by decide) rW1 hW1, hlo6' rW1 hW1, hW1eq]
  have hz7b : ZeroFrom 14 ρ7b := fun i hi => by
    simp only [hρ7b_def, hρ7a_def]
    (repeat first | rw [setR_ge14_12 _ _ i hi])
    exact hz6 i hi
  have hρ7b_12 : ρ7b 12 = (ρ rP + (ρ rW + 1) + (ρ rW + 1)) + 3 * (ρ rW + 1) := by
    simp only [hρ7b_def, setR_same, hρ7aW1]; simp [hρ7a_def, setR_same, hρ6_12, hρ6_11]
  have hρ7b_9 : ρ7b 9 = ρ rP + (ρ rW + 1) + ρ rW := by simp [hρ7b_def, hρ7a_def, setR_other, hρ6_9]
  have h8cx := emitCXOff_spec (m := m) (w := w) 12 9 (by decide) (by decide) 0 0 ρ7b pos hz7b
    (by rw [hρ7b_12]; omega) (by rw [hρ7b_9]; omega) (by rw [hρ7b_12, hρ7b_9]; omega)
  rw [hρ7b_12, hρ7b_9] at h8cx
  have h9z := zeroReg_spec (w := w) (12 : Fin 26) (ρ7b 12) ρ7b pos rfl
  have hρ9_eq : setR ρ7b 12 0 = ρ6 := by
    funext i; by_cases hi : i = 12
    · subst hi; simp [setR_same, hρ6_12]
    · simp [hρ7b_def, hρ7a_def, setR_other _ _ hi]
  rw [hρ9_eq] at h9z
  have hXne10 : ρ6 8 ≠ ρ6 11 := by
    rw [hρ6_8, hρ6_11]; unfold Out at hXP
    rcases hXP with h | h
    · omega
    · omega
  have h10ds := emitDivStepRevAt_spec (m := m) (w := w) 8 rP rDb rW rW1 11
    (by decide) (by omega) (by omega) (by omega) (by omega) (by decide)
    ρ6 pos hz6
    (by rw [hlo6' rW1 hW1, hlo6' rW hW]; exact hW1eq)
    (by rw [hρ6_8]; omega)
    hXne10
    (by rw [hlo6' rP hP, hlo6' rW hW]; omega)
    (by rw [hlo6' rDb hDb, hlo6' rW hW]; exact hDbm)
    (by rw [hρ6_11, hlo6' rW hW]; omega)
    (by rw [hlo6' rP hP, hlo6' rW hW, hρ6_11]; unfold Out; left; omega)
    (by rw [hlo6' rDb hDb, hlo6' rW hW, hρ6_11]; unfold Out at hDbP ⊢
        rcases hDbP with h | h
        · left; omega
        · right; omega)
  rw [hρ6_8, hlo6' rP hP, hlo6' rDb hDb, hlo6' rW hW, hρ6_11] at h10ds
  have hzt := zeroTier2_spec (w := w) ρ ρ6 pos m hz hlo6' hz6 (fun i hi1 hi2 => by
    rcases i with ⟨v, hv⟩; dsimp only at hi1 hi2
    have : v = 7 ∨ v = 8 ∨ v = 9 ∨ v = 10 ∨ v = 11 ∨ v = 12 ∨ v = 13 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change ρ6 7 ≤ m; rw [hρ6_7]; omega
    · change ρ6 8 ≤ m; rw [hρ6_8]; omega
    · change ρ6 9 ≤ m; rw [hρ6_9]; omega
    · change ρ6 10 ≤ m; rw [hρ6_10]; omega
    · change ρ6 11 ≤ m; rw [hρ6_11]; omega
    · change ρ6 12 ≤ m; rw [hρ6_12]; omega
    · change ρ6 13 ≤ m; rw [hρ6_13]; omega)
  have hseq := runs_seq h7a (runs_seq h7b (runs_seq h8cx (runs_seq h9z (runs_seq h10ds hzt))))
  simp only [List.nil_append, List.append_nil, Nat.add_zero] at hseq
  rw [hρ6_11, hρ7aW1, hρ7b_12] at hseq
  exact runs_mono (by omega) hseq

/-- State-preserving `(divG (ρ rXb) (ρ rDb) (ρ rW) (ρ rW1) (ρ rP)).reverse` reading Tier-1 registers `< 7`,
    preserving `0..6` and restoring `ZeroFrom 7`. -/
def emitDivRevAt (rXb rDb rW rW1 rP : Fin 26) : Stmt 25 :=
  .seq (emitDivRevSetup rXb rW rW1 rP)
  (.seq (emitDivLoopRevTail rW rW1 rDb)
        (emitDivRevPost rDb rW rW1 rP))

private theorem divRevAt_total_cost (W m : Nat) :
    (W * (80 * m + 60) + 150 * m + 100) +
    ((W * ((W + 1) * (2880 * m + 520) + 3300 * m + 2300) + 2) +
     ((W + 1) * (2880 * m + 520) + 2900 * m + 2100)) ≤
    (W + 1) * ((W + 1) * (2880 * m + 520) + 3400 * m + 2400) + 3100 * m + 2300 := by
  have h1 : W * (80 * m + 60) + W * ((W + 1) * (2880 * m + 520) + 3300 * m + 2300) ≤
      W * ((W + 1) * (2880 * m + 520) + 3400 * m + 2400) := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left W (by omega)
  have h2 : (W + 1) * ((W + 1) * (2880 * m + 520) + 3400 * m + 2400) =
      W * ((W + 1) * (2880 * m + 520) + 3400 * m + 2400) +
      ((W + 1) * (2880 * m + 520) + 3400 * m + 2400) := by
    rw [Nat.add_mul, Nat.one_mul]
  omega

theorem emitDivRevAt_spec {m : Nat} {w : List OutSym} (rXb rDb rW rW1 rP : Fin 26)
    (hXb : rXb.val < 7) (hDb : rDb.val < 7) (hW : rW.val < 7) (hW1 : rW1.val < 7) (hP : rP.val < 7)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 7 ρ)
    (hW1eq : ρ rW1 = ρ rW + 1)
    (hXm : ρ rXb + (ρ rW + 1) ≤ m) (hDbm : ρ rDb + (ρ rW + 1) ≤ m)
    (hPm : ρ rP + divSize (ρ rW) (ρ rW + 1) ≤ m)
    (hXP : Out (ρ rXb) (ρ rW + 1) (ρ rP) (divSize (ρ rW) (ρ rW + 1)))
    (hDbP : Out (ρ rDb) (ρ rW + 1) (ρ rP) (divSize (ρ rW) (ρ rW + 1))) :
    Runs w (emitDivRevAt rXb rDb rW rW1 rP) ρ pos ρ pos
      ((ρ rW + 1) * ((ρ rW + 1) * (2880 * m + 520) + 3400 * m + 2400) + 3100 * m + 2300)
      (encodeQuantumGates (compile m (divG (ρ rXb) (ρ rDb) (ρ rW) (ρ rW + 1) (ρ rP)).reverse)) := by
  have hdz : divSize (ρ rW) (ρ rW + 1) = (ρ rW + 1) + (ρ rW + 1) + (ρ rW + 1) * divStepSize (ρ rW) := rfl
  have hds1 : divStepSize (ρ rW) ≤ (ρ rW + 1) * divStepSize (ρ rW) := by
    calc divStepSize (ρ rW) = 1 * divStepSize (ρ rW) := (Nat.one_mul _).symm
      _ ≤ (ρ rW + 1) * divStepSize (ρ rW) := Nat.mul_le_mul_right _ (Nat.succ_pos _)
  have hsetup := emitDivRevSetup_spec (m := m) (w := w) rXb rW rW1 rP hXb hW hW1 hP ρ pos hz hW1eq
    (by omega) (by omega)
  obtain ⟨ρ5, hlo5, hz5, hρ5_7, hρ5_8, hρ5_9, hρ5_10, hρ5_11, hρ5_12, hρ5_13, hrun5⟩ := hsetup
  have hloop := emitDivLoopRevTail_spec (m := m) (w := w) rW rW1 rDb hW hW1 hDb
    (ρ rW) (ρ rXb) (ρ rP + (ρ rW + 1)) (ρ rP + (ρ rW + 1) + (ρ rW + 1)) ρ5 pos hz5
    (by rw [hlo5 rW1 hW1, hlo5 rW hW]; exact hW1eq)
    hρ5_7 hρ5_8 hρ5_9 hρ5_10 (by rw [hlo5 rW hW]; exact hρ5_11) hρ5_12
    (by omega) (by omega)
    (by rw [hlo5 rDb hDb, hlo5 rW hW]; exact hDbm)
    (by rw [hlo5 rW hW]; omega)
    (by rw [hlo5 rW hW]; unfold Out at hXP ⊢; rcases hXP with h | h; · left; omega
        · right; omega)
    (by rw [hlo5 rW hW]; unfold Out; left; omega)
    (by rw [hlo5 rDb hDb, hlo5 rW hW]; unfold Out at hDbP ⊢; rcases hDbP with h | h; · left; omega
        · right; omega)
  rw [hlo5 rDb hDb, hlo5 rW hW, hρ5_13] at hloop
  obtain ⟨ρ6, hlo6, hz6, hρ6_7, hρ6_8, hρ6_9, hρ6_10, hρ6_11, hρ6_12, hρ6_13, hrun6⟩ := hloop
  have hlo6' : ∀ i : Fin 26, i.val < 7 → ρ6 i = ρ i := fun i hi => by rw [hlo6 i hi, hlo5 i hi]
  have hpost := emitDivRevPost_spec (m := m) (w := w) rXb rDb rW rW1 rP hDb hW hW1 hP
    ρ ρ6 pos hz hlo6' hz6 hρ6_7 hρ6_8 hρ6_9 hρ6_10 hρ6_11 hρ6_12 hρ6_13 hW1eq hXm hDbm hPm hXP hDbP
  have hseq := runs_seq hrun5 (runs_seq hrun6 hpost)
  simp only [List.nil_append] at hseq
  have hout :
      encodeQuantumGates (compile m
        (divLoopG (ρ rXb) (ρ rDb) (ρ rP + (ρ rW + 1)) (ρ rW) (ρ rW)
          (ρ rP + (ρ rW + 1) + (ρ rW + 1) + 4 * (ρ rW + 1) + 1)
          (ρ rP + (ρ rW + 1) + (ρ rW + 1) + divStepSize (ρ rW))).reverse) ++
      (encodeQuantumGates (compile m
        [AG.cx (ρ rP + (ρ rW + 1) + (ρ rW + 1) + 3 * (ρ rW + 1)) (ρ rP + (ρ rW + 1) + ρ rW)]) ++
       encodeQuantumGates (compile m
        (divStepG (ρ rXb + ρ rW) (ρ rP) (ρ rDb) (ρ rW) (ρ rP + (ρ rW + 1) + (ρ rW + 1))).reverse)) =
      encodeQuantumGates (compile m (divG (ρ rXb) (ρ rDb) (ρ rW) (ρ rW + 1) (ρ rP)).reverse) := by
    unfold divG
    simp only [divLoopG, List.reverse_append, List.reverse_singleton,
      encodeQuantumGates_compile_append, List.append_assoc]
  rw [hout] at hseq
  exact runs_mono (divRevAt_total_cost (ρ rW) m) hseq

end PvsBQP.Stage4.RMEmitGcdFull
