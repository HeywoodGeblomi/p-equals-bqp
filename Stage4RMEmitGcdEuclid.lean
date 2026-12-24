/-
  Stage4RMEmitGcdEuclid.lean — Parameterized Tiered RM Emitters for Stage 4
  Modular Multiplication Loop, Euclidean Step/Loop, Clean GCD, and Witness Circuits

  Builds on `Stage4RMEmitGcd` and `Stage4RMEmitGcdFull` using the same 3-tier
  state-preserving register convention on `Stmt 25`:
  - Registers `0..6`: Tier 1 (outer parameters; `emitDivAt` / `emitDivRevAt` read `< 7`)
  - Registers `7..13`: Tier 2 (mid-level loop parameters; zeroed on exit)
  - Registers `14..21`: Tier 3 (leaf scratch; zeroed on exit)
  - Registers `22..25`: Tier 4 (gate-emitter scratch; zeroed on exit)

  Zero `sorry`, zero `admit`, zero `native_decide`.
-/
import Stage4RMEmitGcdFull

namespace PvsBQP.Stage4.RMEmitGcdEuclid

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

/-! ## 1. Local `Runs` combinators & closed-form address lemmas -/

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

private theorem setR_other_of_lt7 (ρ : Regs 25) (r : Fin 26) (v : Nat)
    (hr : 7 ≤ r.val) (i : Fin 26) (hi : i.val < 7) : setR ρ r v i = ρ i :=
  setR_other ρ v (fin_ne_of_lt (Nat.lt_of_lt_of_le hi hr))

private theorem setR_other_of_ge14 (ρ : Regs 25) (r : Fin 26) (v : Nat)
    (hr : r.val < 14) (i : Fin 26) (hi : 14 ≤ i.val) : setR ρ r v i = ρ i :=
  setR_other ρ v (Ne.symm (fin_ne_of_lt (Nat.lt_of_lt_of_le hr hi)))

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

/-- Closed form for `divRem w (k + 1) Rb p`. -/
theorem divRem_eq_succ (w : Nat) : ∀ (k Rb p : Nat),
    divRem w (k + 1) Rb p = p + k * divStepSize w + 4 * (w + 1) + 1
  | 0, _, p => by simp [divRem]
  | k + 1, _, p => by
    change divRem w (k + 1) (p + 4 * (w + 1) + 1) (p + divStepSize w) = _
    rw [divRem_eq_succ w k (p + 4 * (w + 1) + 1) (p + divStepSize w)]
    rw [Nat.add_mul, Nat.one_mul]; omega

/-- Closed form for `divR w (w + 1) d`. -/
theorem divR_eq_succ (w d : Nat) :
    divR w (w + 1) d = d + (w + 1) + (w + 1) + w * divStepSize w + 4 * (w + 1) + 1 := by
  unfold divR
  exact divRem_eq_succ w w d (d + (w + 1) + (w + 1))

/-- Closed form for `mulRes n Ab (k + 1) p`. -/
theorem mulRes_eq_succ (n : Nat) : ∀ (k Ab p : Nat),
    mulRes n Ab (k + 1) p = p + k * stepSize n + 6 * n + 2
  | 0, _, p => by simp [mulRes]; omega
  | k + 1, _, p => by
    change mulRes n (p + n + 5 * n + 2) (k + 1) (p + stepSize n) = _
    rw [mulRes_eq_succ n k (p + n + 5 * n + 2) (p + stepSize n)]
    rw [Nat.add_mul, Nat.one_mul]; omega

/-- Closed form for `euBase w Ib (k + 1) p`. -/
theorem euBase_eq_succ (w : Nat) : ∀ (k Ib p : Nat),
    euBase w Ib (k + 1) p = eS w (p + k * euSize w)
  | 0, _, p => by simp [euBase]
  | k + 1, _, p => by
    change euBase w (eS w p) (k + 1) (p + euSize w) = _
    rw [euBase_eq_succ w k (eS w p) (p + euSize w)]
    congr 1; rw [Nat.add_mul, Nat.one_mul]; omega

/-- Snoc decomposition of `mulLoopG` for reverse emission. -/
theorem mulLoopG_snoc_shift (Nr n : Nat) :
    ∀ (k Db Ab xb p : Nat),
      mulLoopG Nr n Db Ab xb (k + 1) p =
        mulLoopG Nr n Db Ab xb k p ++
        (ccopyG (xb + k) (if k = 0 then Db else p + (k - 1) * stepSize n + 12 * n + 4)
            (p + k * stepSize n) n ++
         modaddG (if k = 0 then Ab else p + (k - 1) * stepSize n + 6 * n + 2)
            (p + k * stepSize n) Nr n (p + k * stepSize n + n) ++
         modaddG (if k = 0 then Db else p + (k - 1) * stepSize n + 12 * n + 4)
            (if k = 0 then Db else p + (k - 1) * stepSize n + 12 * n + 4)
            Nr n (p + k * stepSize n + n + modaddSize n))
  | 0, Db, Ab, xb, p => by
    simp [mulLoopG]
  | k + 1, Db, Ab, xb, p => by
    have ih := mulLoopG_snoc_shift Nr n k
      (p + n + modaddSize n + 5 * n + 2) (p + n + 5 * n + 2) (xb + 1) (p + stepSize n)
    change ccopyG xb Db p n ++ modaddG Ab p Nr n (p + n) ++
        modaddG Db Db Nr n (p + n + modaddSize n) ++
        mulLoopG Nr n (p + n + modaddSize n + 5 * n + 2) (p + n + 5 * n + 2) (xb + 1) (k + 1) (p + stepSize n) = _
    rw [ih]
    have hms : modaddSize n = 6 * n + 2 := rfl
    have hxb : xb + 1 + k = xb + (k + 1) := by omega
    have hp : p + stepSize n + k * stepSize n = p + (k + 1) * stepSize n := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hDb : (if k = 0 then p + n + modaddSize n + 5 * n + 2
        else p + stepSize n + (k - 1) * stepSize n + 12 * n + 4) =
        p + k * stepSize n + 12 * n + 4 := by
      cases k with
      | zero => simp [hms]; omega
      | succ j => simp [Nat.add_mul, Nat.one_mul]; omega
    have hAb : (if k = 0 then p + n + 5 * n + 2
        else p + stepSize n + (k - 1) * stepSize n + 6 * n + 2) =
        p + k * stepSize n + 6 * n + 2 := by
      cases k with
      | zero => simp; omega
      | succ j => simp [Nat.add_mul, Nat.one_mul]; omega
    simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    rw [hxb, hp, hDb, hAb]
    change _ = (ccopyG xb Db p n ++ modaddG Ab p Nr n (p + n) ++
        modaddG Db Db Nr n (p + n + modaddSize n) ++
        mulLoopG Nr n (p + n + modaddSize n + 5 * n + 2) (p + n + 5 * n + 2) (xb + 1) k (p + stepSize n)) ++ _
    simp only [List.append_assoc]

/-- Snoc decomposition of `euLoopG` for reverse emission. -/
theorem euLoopG_snoc_shift (Nr w : Nat) :
    ∀ (k Ib p : Nat),
      euLoopG Nr w Ib (k + 1) p =
        euLoopG Nr w Ib k p ++
        (let IbLast := if k = 0 then Ib else eS w (p + (k - 1) * euSize w)
         let pLast := p + k * euSize w
         euStepG IbLast (IbLast + (w + 1)) (IbLast + 2 * (w + 1))
           (IbLast + 3 * (w + 1)) (IbLast + 4 * (w + 1)) Nr w pLast)
  | 0, Ib, p => by simp [euLoopG]
  | k + 1, Ib, p => by
    have ih := euLoopG_snoc_shift Nr w k (eS w p) (p + euSize w)
    change euStepG Ib (Ib + (w + 1)) (Ib + 2 * (w + 1)) (Ib + 3 * (w + 1)) (Ib + 4 * (w + 1)) Nr w p ++
        euLoopG Nr w (eS w p) (k + 1) (p + euSize w) = _
    rw [ih]
    have hp : p + euSize w + k * euSize w = p + (k + 1) * euSize w := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hIb : (if k = 0 then eS w p else eS w (p + euSize w + (k - 1) * euSize w)) =
        eS w (p + k * euSize w) := by
      cases k with
      | zero => simp
      | succ j =>
        simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        congr 1; rw [Nat.add_mul, Nat.one_mul]; omega
    simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    rw [hp, hIb]
    change _ = (euStepG Ib (Ib + (w + 1)) (Ib + 2 * (w + 1)) (Ib + 3 * (w + 1)) (Ib + 4 * (w + 1)) Nr w p ++
        euLoopG Nr w (eS w p) k (p + euSize w)) ++ _
    simp only [List.append_assoc]

/-! ## 2. Forward and reverse `mulLoopG` emitters (Tier 2 loop) -/

/-- Emission half of one forward `mulLoopG` iteration. -/
def emitMulStepFwdEmit (rNr rW1 : Fin 26) : Stmt 25 :=
  .seq (emitCCopyAt 10 8 11 rW1)
  (.seq (addCopies 11 12 14 1)
  (.seq (addCopies rW1 12 14 1)
  (.seq (emitModAddAt 9 11 rNr rW1 12)
  (.seq (addCopies rW1 12 14 6)
  (.seq (.inc 12)
  (.seq (.inc 12)
  (.seq (emitModAddAt 8 8 rNr rW1 12)
        (zeroReg 12))))))))

/-- Register-update half of one forward `mulLoopG` iteration. -/
def emitMulStepFwdUpd (rW1 : Fin 26) : Stmt 25 :=
  .seq (zeroReg 8) (.seq (zeroReg 9)
  (.seq (addCopies 11 8 14 1) (.seq (addCopies rW1 8 14 12)
  (.seq (.inc 8) (.seq (.inc 8) (.seq (.inc 8) (.seq (.inc 8)
  (.seq (addCopies 11 9 14 1) (.seq (addCopies rW1 9 14 6)
  (.seq (.inc 9) (.seq (.inc 9)
  (.seq (.inc 10)
  (.seq (addCopies rW1 11 14 13)
  (.seq (.inc 11) (.seq (.inc 11) (.seq (.inc 11) (.seq (.inc 11)
        (.dec 7))))))))))))))))))

/-- Forward `mulLoopG` emitter: loops `ρ 7` times. -/
def emitMulLoopFwd (rNr rW1 : Fin 26) : Stmt 25 :=
  .whileNZ 7 (.seq (emitMulStepFwdEmit rNr rW1) (emitMulStepFwdUpd rW1))

private theorem emitMulStepFwdEmit_spec {m : Nat} {w : List OutSym} (rNr rW1 : Fin 26)
    (hNr : rNr.val < 7) (hW1 : rW1.val < 7)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ) (h12 : ρ 12 = 0)
    (hW1pos : 1 ≤ ρ rW1)
    (hDbm : ρ 8 + ρ rW1 ≤ m) (hAbm : ρ 9 + ρ rW1 ≤ m) (hxbm : ρ 10 < m)
    (hNrm : ρ rNr + ρ rW1 ≤ m) (hpm : ρ 11 + stepSize (ρ rW1) ≤ m)
    (hDbP : Out (ρ 8) (ρ rW1) (ρ 11) (stepSize (ρ rW1)))
    (hAbP : Out (ρ 9) (ρ rW1) (ρ 11) (stepSize (ρ rW1)))
    (hNrP : Out (ρ rNr) (ρ rW1) (ρ 11) (stepSize (ρ rW1)))
    (hxbP : ρ 10 < ρ 11 ∨ ρ 11 + ρ rW1 ≤ ρ 10) :
    Runs w (emitMulStepFwdEmit rNr rW1) ρ pos ρ pos
      (ρ rW1 * (9312 * m + 1556) + 6400 * m + 3500)
      (encodeQuantumGates (compile m
        (ccopyG (ρ 10) (ρ 8) (ρ 11) (ρ rW1) ++
         modaddG (ρ 9) (ρ 11) (ρ rNr) (ρ rW1) (ρ 11 + ρ rW1) ++
         modaddG (ρ 8) (ρ 8) (ρ rNr) (ρ rW1) (ρ 11 + ρ rW1 + modaddSize (ρ rW1))))) := by
  have hs : stepSize (ρ rW1) = ρ rW1 + 2 * modaddSize (ρ rW1) := rfl
  have hms : modaddSize (ρ rW1) = 6 * ρ rW1 + 2 := rfl
  unfold Out at hDbP hAbP hNrP
  have s1 := emitCCopyAt_spec (m := m) (w := w) 10 8 11 rW1
    (by decide) (by decide) (by decide) (by omega) ρ pos hz
    hxbm hDbm (by omega) hxbP (by omega)
  have s2a := addCopies_spec (w := w) 11 12 14 (by decide) (by decide) (by decide) 1 ρ pos (hz 14 (by decide))
  obtain ⟨ρ1, hρ1_def⟩ : ∃ x, x = setR ρ 12 (ρ 12 + 1 * ρ 11) := ⟨_, rfl⟩
  rw [← hρ1_def] at s2a
  have hρ1W1 : ρ1 rW1 = ρ rW1 := by simp only [hρ1_def]; rw [setR_lt7_12 _ _ rW1 hW1]
  have s2b := addCopies_spec (w := w) rW1 12 14
    (fin_ne_of_lt (Nat.lt_trans hW1 (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hW1 (by decide))) (by decide) 1 ρ1 pos
    (by simp [hρ1_def, setR_other, hz 14 (by decide)])
  obtain ⟨ρ2, hρ2_def⟩ : ∃ x, x = setR ρ1 12 (ρ1 12 + 1 * ρ1 rW1) := ⟨_, rfl⟩
  rw [← hρ2_def] at s2b
  have hρ2_12 : ρ2 12 = ρ 11 + ρ rW1 := by
    simp only [hρ2_def, setR_same, hρ1W1]; simp [hρ1_def, setR_same, h12]
  have hρ2_lt7 : ∀ i : Fin 26, i.val < 7 → ρ2 i = ρ i := fun i hi => by
    simp only [hρ2_def, hρ1_def, setR_lt7_12 _ _ i hi]
  have hρ2_8 : ρ2 8 = ρ 8 := by simp [hρ2_def, hρ1_def, setR_other]
  have hρ2_9 : ρ2 9 = ρ 9 := by simp [hρ2_def, hρ1_def, setR_other]
  have hρ2_11 : ρ2 11 = ρ 11 := by simp [hρ2_def, hρ1_def, setR_other]
  have hz2 : ZeroFrom 14 ρ2 := fun i hi => by
    simp only [hρ2_def, hρ1_def, setR_ge14_12 _ _ i hi]; exact hz i hi
  have s3 := emitModAddAt_spec (m := m) (w := w) 9 11 rNr rW1 12
    (by decide) (by decide) (by omega) (by omega) (by decide) ρ2 pos hz2
    (by rw [hρ2_lt7 rW1 hW1]; exact hW1pos)
    (by rw [hρ2_9, hρ2_lt7 rW1 hW1]; exact hAbm)
    (by rw [hρ2_11, hρ2_lt7 rW1 hW1]; omega)
    (by rw [hρ2_lt7 rNr hNr, hρ2_lt7 rW1 hW1]; exact hNrm)
    (by rw [hρ2_12, hρ2_lt7 rW1 hW1]; omega)
    (by rw [hρ2_9, hρ2_12, hρ2_lt7 rW1 hW1]; unfold Out; omega)
    (by rw [hρ2_11, hρ2_12, hρ2_lt7 rW1 hW1]; unfold Out; left; omega)
    (by rw [hρ2_lt7 rNr hNr, hρ2_12, hρ2_lt7 rW1 hW1]; unfold Out; omega)
  rw [hρ2_9, hρ2_11, hρ2_lt7 rNr hNr, hρ2_lt7 rW1 hW1, hρ2_12] at s3
  have s4a := addCopies_spec (w := w) rW1 12 14
    (fin_ne_of_lt (Nat.lt_trans hW1 (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hW1 (by decide))) (by decide) 6 ρ2 pos (hz2 14 (by decide))
  obtain ⟨ρ3a, hρ3a_def⟩ : ∃ x, x = setR ρ2 12 (ρ2 12 + 6 * ρ2 rW1) := ⟨_, rfl⟩
  rw [← hρ3a_def] at s4a
  have s4b := runs_inc (w := w) (12 : Fin 26) ρ3a pos
  obtain ⟨ρ3b, hρ3b_def⟩ : ∃ x, x = setR ρ3a 12 (ρ3a 12 + 1) := ⟨_, rfl⟩
  rw [← hρ3b_def] at s4b
  have s4c := runs_inc (w := w) (12 : Fin 26) ρ3b pos
  obtain ⟨ρ3, hρ3_def⟩ : ∃ x, x = setR ρ3b 12 (ρ3b 12 + 1) := ⟨_, rfl⟩
  rw [← hρ3_def] at s4c
  have hρ3_12 : ρ3 12 = ρ 11 + ρ rW1 + modaddSize (ρ rW1) := by
    simp only [hρ3_def, hρ3b_def, hρ3a_def, setR_same, hρ2_12, hρ2_lt7 rW1 hW1, hms]; omega
  have hρ3_lt7 : ∀ i : Fin 26, i.val < 7 → ρ3 i = ρ i := fun i hi => by
    simp only [hρ3_def, hρ3b_def, hρ3a_def, setR_lt7_12 _ _ i hi]; exact hρ2_lt7 i hi
  have hρ3_8 : ρ3 8 = ρ 8 := by simp [hρ3_def, hρ3b_def, hρ3a_def, setR_other, hρ2_8]
  have hz3 : ZeroFrom 14 ρ3 := fun i hi => by
    simp only [hρ3_def, hρ3b_def, hρ3a_def, setR_ge14_12 _ _ i hi]; exact hz2 i hi
  have s5 := emitModAddAt_spec (m := m) (w := w) 8 8 rNr rW1 12
    (by decide) (by decide) (by omega) (by omega) (by decide) ρ3 pos hz3
    (by rw [hρ3_lt7 rW1 hW1]; exact hW1pos)
    (by rw [hρ3_8, hρ3_lt7 rW1 hW1]; exact hDbm)
    (by rw [hρ3_8, hρ3_lt7 rW1 hW1]; exact hDbm)
    (by rw [hρ3_lt7 rNr hNr, hρ3_lt7 rW1 hW1]; exact hNrm)
    (by rw [hρ3_12, hρ3_lt7 rW1 hW1]; omega)
    (by rw [hρ3_8, hρ3_12, hρ3_lt7 rW1 hW1]; unfold Out; omega)
    (by rw [hρ3_8, hρ3_12, hρ3_lt7 rW1 hW1]; unfold Out; omega)
    (by rw [hρ3_lt7 rNr hNr, hρ3_12, hρ3_lt7 rW1 hW1]; unfold Out; omega)
  rw [hρ3_8, hρ3_lt7 rNr hNr, hρ3_lt7 rW1 hW1, hρ3_12] at s5
  have s6 := zeroReg_spec (w := w) (12 : Fin 26) (ρ3 12) ρ3 pos rfl
  have hρfin : setR ρ3 12 0 = ρ := by
    funext i; by_cases hi : i = 12
    · subst hi; simp [setR_same, h12]
    · simp [hρ3_def, hρ3b_def, hρ3a_def, hρ2_def, hρ1_def, setR_other _ _ hi]
  rw [hρfin] at s6
  have hseq := runs_seq s1 (runs_seq s2a (runs_seq s2b (runs_seq s3
    (runs_seq s4a (runs_seq s4b (runs_seq s4c (runs_seq s5 s6)))))))
  simp only [List.nil_append, List.append_nil] at hseq
  have hout : encodeQuantumGates (compile m (ccopyG (ρ 10) (ρ 8) (ρ 11) (ρ rW1))) ++
      (encodeQuantumGates (compile m (modaddG (ρ 9) (ρ 11) (ρ rNr) (ρ rW1) (ρ 11 + ρ rW1))) ++
       encodeQuantumGates (compile m (modaddG (ρ 8) (ρ 8) (ρ rNr) (ρ rW1) (ρ 11 + ρ rW1 + modaddSize (ρ rW1))))) =
      encodeQuantumGates (compile m
        (ccopyG (ρ 10) (ρ 8) (ρ 11) (ρ rW1) ++
         modaddG (ρ 9) (ρ 11) (ρ rNr) (ρ rW1) (ρ 11 + ρ rW1) ++
         modaddG (ρ 8) (ρ 8) (ρ rNr) (ρ rW1) (ρ 11 + ρ rW1 + modaddSize (ρ rW1)))) := by
    simp only [encodeQuantumGates_compile_append, List.append_assoc]
  rw [← hout]
  have hρ2W1 := hρ2_lt7 rW1 hW1
  rw [hρ1W1, hρ2W1, hρ3_12] at hseq
  have hmul : ρ rW1 * (288 * m + 36) + (ρ rW1 * (4512 * m + 760) + ρ rW1 * (4512 * m + 760)) =
      ρ rW1 * (9312 * m + 1556) := by
    rw [← Nat.mul_add, ← Nat.mul_add]; exact congrArg (ρ rW1 * ·) (by omega)
  exact runs_mono (by omega) hseq

private theorem emitMulStepFwdUpd_spec {m : Nat} {w : List OutSym} (rW1 : Fin 26) (hW1 : rW1.val < 7)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ)
    (hDbm : ρ 8 ≤ m) (hAbm : ρ 9 ≤ m) (hpm : ρ 11 + stepSize (ρ rW1) ≤ m) :
    ∃ ρ', (∀ i : Fin 26, i.val < 7 → ρ' i = ρ i) ∧ ZeroFrom 14 ρ' ∧
      ρ' 7 = ρ 7 - 1 ∧
      ρ' 8 = ρ 11 + 12 * ρ rW1 + 4 ∧
      ρ' 9 = ρ 11 + 6 * ρ rW1 + 2 ∧
      ρ' 10 = ρ 10 + 1 ∧
      ρ' 11 = ρ 11 + stepSize (ρ rW1) ∧
      ρ' 12 = ρ 12 ∧ ρ' 13 = ρ 13 ∧
      Runs w (emitMulStepFwdUpd rW1) ρ pos ρ' pos (600 * m + 400) [] := by
  have hs : stepSize (ρ rW1) = ρ rW1 + 2 * modaddSize (ρ rW1) := rfl
  have hms : modaddSize (ρ rW1) = 6 * ρ rW1 + 2 := rfl
  have u1 := zeroReg_spec (w := w) (8 : Fin 26) (ρ 8) ρ pos rfl
  obtain ⟨r1, hr1⟩ : ∃ x, x = setR ρ 8 0 := ⟨_, rfl⟩; rw [← hr1] at u1
  have u2 := zeroReg_spec (w := w) (9 : Fin 26) (r1 9) r1 pos rfl
  obtain ⟨r2, hr2⟩ : ∃ x, x = setR r1 9 0 := ⟨_, rfl⟩; rw [← hr2] at u2
  have u3 := addCopies_spec (w := w) 11 8 14 (by decide) (by decide) (by decide) 1 r2 pos
    (by simp [hr2, hr1, setR_other, hz 14 (by decide)])
  obtain ⟨r3, hr3⟩ : ∃ x, x = setR r2 8 (r2 8 + 1 * r2 11) := ⟨_, rfl⟩; rw [← hr3] at u3
  have u4 := addCopies_spec (w := w) rW1 8 14
    (fin_ne_of_lt (Nat.lt_trans hW1 (by decide))) (fin_ne_of_lt (Nat.lt_trans hW1 (by decide)))
    (by decide) 12 r3 pos (by simp [hr3, hr2, hr1, setR_other, hz 14 (by decide)])
  obtain ⟨r4, hr4⟩ : ∃ x, x = setR r3 8 (r3 8 + 12 * r3 rW1) := ⟨_, rfl⟩; rw [← hr4] at u4
  have u5a := runs_inc (w := w) (8 : Fin 26) r4 pos
  obtain ⟨r5a, hr5a⟩ : ∃ x, x = setR r4 8 (r4 8 + 1) := ⟨_, rfl⟩; rw [← hr5a] at u5a
  have u5b := runs_inc (w := w) (8 : Fin 26) r5a pos
  obtain ⟨r5b, hr5b⟩ : ∃ x, x = setR r5a 8 (r5a 8 + 1) := ⟨_, rfl⟩; rw [← hr5b] at u5b
  have u5c := runs_inc (w := w) (8 : Fin 26) r5b pos
  obtain ⟨r5c, hr5c⟩ : ∃ x, x = setR r5b 8 (r5b 8 + 1) := ⟨_, rfl⟩; rw [← hr5c] at u5c
  have u5d := runs_inc (w := w) (8 : Fin 26) r5c pos
  obtain ⟨r5, hr5⟩ : ∃ x, x = setR r5c 8 (r5c 8 + 1) := ⟨_, rfl⟩; rw [← hr5] at u5d
  have u6 := addCopies_spec (w := w) 11 9 14 (by decide) (by decide) (by decide) 1 r5 pos
    (by simp [hr5, hr5c, hr5b, hr5a, hr4, hr3, hr2, hr1, setR_other, hz 14 (by decide)])
  obtain ⟨r6, hr6⟩ : ∃ x, x = setR r5 9 (r5 9 + 1 * r5 11) := ⟨_, rfl⟩; rw [← hr6] at u6
  have u7 := addCopies_spec (w := w) rW1 9 14
    (fin_ne_of_lt (Nat.lt_trans hW1 (by decide))) (fin_ne_of_lt (Nat.lt_trans hW1 (by decide)))
    (by decide) 6 r6 pos (by simp [hr6, hr5, hr5c, hr5b, hr5a, hr4, hr3, hr2, hr1, setR_other, hz 14 (by decide)])
  obtain ⟨r7, hr7⟩ : ∃ x, x = setR r6 9 (r6 9 + 6 * r6 rW1) := ⟨_, rfl⟩; rw [← hr7] at u7
  have u8a := runs_inc (w := w) (9 : Fin 26) r7 pos
  obtain ⟨r8a, hr8a⟩ : ∃ x, x = setR r7 9 (r7 9 + 1) := ⟨_, rfl⟩; rw [← hr8a] at u8a
  have u8b := runs_inc (w := w) (9 : Fin 26) r8a pos
  obtain ⟨r8, hr8⟩ : ∃ x, x = setR r8a 9 (r8a 9 + 1) := ⟨_, rfl⟩; rw [← hr8] at u8b
  have u9 := runs_inc (w := w) (10 : Fin 26) r8 pos
  obtain ⟨r9, hr9⟩ : ∃ x, x = setR r8 10 (r8 10 + 1) := ⟨_, rfl⟩; rw [← hr9] at u9
  have u10 := addCopies_spec (w := w) rW1 11 14
    (fin_ne_of_lt (Nat.lt_trans hW1 (by decide))) (fin_ne_of_lt (Nat.lt_trans hW1 (by decide)))
    (by decide) 13 r9 pos (by simp [hr9, hr8, hr8a, hr7, hr6, hr5, hr5c, hr5b, hr5a, hr4, hr3, hr2, hr1, setR_other, hz 14 (by decide)])
  obtain ⟨r10, hr10⟩ : ∃ x, x = setR r9 11 (r9 11 + 13 * r9 rW1) := ⟨_, rfl⟩; rw [← hr10] at u10
  have u11a := runs_inc (w := w) (11 : Fin 26) r10 pos
  obtain ⟨r11a, hr11a⟩ : ∃ x, x = setR r10 11 (r10 11 + 1) := ⟨_, rfl⟩; rw [← hr11a] at u11a
  have u11b := runs_inc (w := w) (11 : Fin 26) r11a pos
  obtain ⟨r11b, hr11b⟩ : ∃ x, x = setR r11a 11 (r11a 11 + 1) := ⟨_, rfl⟩; rw [← hr11b] at u11b
  have u11c := runs_inc (w := w) (11 : Fin 26) r11b pos
  obtain ⟨r11c, hr11c⟩ : ∃ x, x = setR r11b 11 (r11b 11 + 1) := ⟨_, rfl⟩; rw [← hr11c] at u11c
  have u11d := runs_inc (w := w) (11 : Fin 26) r11c pos
  obtain ⟨r11, hr11⟩ : ∃ x, x = setR r11c 11 (r11c 11 + 1) := ⟨_, rfl⟩; rw [← hr11] at u11d
  have u12 := runs_dec (w := w) (7 : Fin 26) r11 pos
  obtain ⟨r12, hr12⟩ : ∃ x, x = setR r11 7 (r11 7 - 1) := ⟨_, rfl⟩; rw [← hr12] at u12
  have h1_9 : r1 9 = ρ 9 := by simp [hr1, setR_other]
  have h2_11 : r2 11 = ρ 11 := by simp [hr2, hr1, setR_other]
  have h3_W1 : r3 rW1 = ρ rW1 := by simp only [hr3, hr2, hr1, setR_lt7_8 _ _ rW1 hW1, setR_lt7_9 _ _ rW1 hW1]
  have h5_11 : r5 11 = ρ 11 := by simp [hr5, hr5c, hr5b, hr5a, hr4, hr3, setR_other, h2_11]
  have h6_W1 : r6 rW1 = ρ rW1 := by
    simp only [hr6, hr5, hr5c, hr5b, hr5a, hr4, setR_lt7_8 _ _ rW1 hW1, setR_lt7_9 _ _ rW1 hW1, h3_W1]
  have h9_W1 : r9 rW1 = ρ rW1 := by
    simp only [hr9, hr8, hr8a, hr7, setR_lt7_10 _ _ rW1 hW1, setR_lt7_9 _ _ rW1 hW1, h6_W1]
  have hlo : ∀ i : Fin 26, i.val < 7 → r12 i = ρ i := fun i hi => by
    simp only [hr12, hr11, hr11c, hr11b, hr11a, hr10, hr9, hr8, hr8a, hr7, hr6, hr5, hr5c, hr5b, hr5a, hr4, hr3, hr2, hr1,
      setR_lt7_7 _ _ i hi, setR_lt7_8 _ _ i hi, setR_lt7_9 _ _ i hi, setR_lt7_10 _ _ i hi, setR_lt7_11 _ _ i hi]
  have hzf : ZeroFrom 14 r12 := fun i hi => by
    simp only [hr12, hr11, hr11c, hr11b, hr11a, hr10, hr9, hr8, hr8a, hr7, hr6, hr5, hr5c, hr5b, hr5a, hr4, hr3, hr2, hr1,
      setR_ge14_7 _ _ i hi, setR_ge14_8 _ _ i hi, setR_ge14_9 _ _ i hi, setR_ge14_10 _ _ i hi, setR_ge14_11 _ _ i hi]
    exact hz i hi
  have hfin7 : r12 7 = ρ 7 - 1 := by
    simp [hr12, hr11, hr11c, hr11b, hr11a, hr10, hr9, hr8, hr8a, hr7, hr6, hr5, hr5c, hr5b, hr5a, hr4, hr3, hr2, hr1, setR_same, setR_other]
  have hfin8 : r12 8 = ρ 11 + 12 * ρ rW1 + 4 := by
    simp only [hr12, hr11, hr11c, hr11b, hr11a, hr10, hr9, hr8, hr8a, hr7, hr6,
      setR_other _ _ (by decide : (8 : Fin 26) ≠ 7), setR_other _ _ (by decide : (8 : Fin 26) ≠ 11),
      setR_other _ _ (by decide : (8 : Fin 26) ≠ 10), setR_other _ _ (by decide : (8 : Fin 26) ≠ 9)]
    simp only [hr5, hr5c, hr5b, hr5a, hr4, setR_same, h3_W1]
    simp only [hr3, setR_same, h2_11]
    have h2_8 : r2 8 = 0 := by simp [hr2, hr1, setR_other, setR_same]
    rw [h2_8]; omega
  have hfin9 : r12 9 = ρ 11 + 6 * ρ rW1 + 2 := by
    simp only [hr12, hr11, hr11c, hr11b, hr11a, hr10, hr9,
      setR_other _ _ (by decide : (9 : Fin 26) ≠ 7), setR_other _ _ (by decide : (9 : Fin 26) ≠ 11),
      setR_other _ _ (by decide : (9 : Fin 26) ≠ 10)]
    simp only [hr8, hr8a, hr7, setR_same, h6_W1]
    simp only [hr6, setR_same, h5_11]
    have h5_9 : r5 9 = 0 := by simp [hr5, hr5c, hr5b, hr5a, hr4, hr3, hr2, setR_other, setR_same]
    rw [h5_9]; omega
  have hfin10 : r12 10 = ρ 10 + 1 := by
    simp [hr12, hr11, hr11c, hr11b, hr11a, hr10, hr9, hr8, hr8a, hr7, hr6, hr5, hr5c, hr5b, hr5a, hr4, hr3, hr2, hr1, setR_same, setR_other]
  have hfin11 : r12 11 = ρ 11 + stepSize (ρ rW1) := by
    simp only [hr12, setR_other _ _ (by decide : (11 : Fin 26) ≠ 7)]
    simp only [hr11, hr11c, hr11b, hr11a, hr10, setR_same, h9_W1]
    simp only [hr9, hr8, hr8a, hr7, hr6, setR_other _ _ (by decide : (11 : Fin 26) ≠ 10),
      setR_other _ _ (by decide : (11 : Fin 26) ≠ 9), h5_11, hs, hms]; omega
  have hfin12 : r12 12 = ρ 12 := by
    simp [hr12, hr11, hr11c, hr11b, hr11a, hr10, hr9, hr8, hr8a, hr7, hr6, hr5, hr5c, hr5b, hr5a, hr4, hr3, hr2, hr1, setR_other]
  have hfin13 : r12 13 = ρ 13 := by
    simp [hr12, hr11, hr11c, hr11b, hr11a, hr10, hr9, hr8, hr8a, hr7, hr6, hr5, hr5c, hr5b, hr5a, hr4, hr3, hr2, hr1, setR_other]
  have hseq := runs_seq u1 (runs_seq u2 (runs_seq u3 (runs_seq u4
    (runs_seq u5a (runs_seq u5b (runs_seq u5c (runs_seq u5d
    (runs_seq u6 (runs_seq u7 (runs_seq u8a (runs_seq u8b
    (runs_seq u9 (runs_seq u10 (runs_seq u11a (runs_seq u11b
    (runs_seq u11c (runs_seq u11d u12)))))))))))))))))
  simp only [List.append_nil] at hseq
  rw [h1_9, h2_11, h3_W1, h5_11, h6_W1, h9_W1] at hseq
  exact ⟨r12, hlo, hzf, hfin7, hfin8, hfin9, hfin10, hfin11, hfin12, hfin13, runs_mono (by omega) hseq⟩

theorem emitMulLoopFwd_spec {m : Nat} {w : List OutSym} (rNr rW1 : Fin 26)
    (hNr : rNr.val < 7) (hW1 : rW1.val < 7) :
    ∀ (k Db Ab xb p : Nat) (ρ : Regs 25) (pos : Nat),
      ZeroFrom 14 ρ → 1 ≤ ρ rW1 →
      ρ 7 = k → ρ 8 = Db → ρ 9 = Ab → ρ 10 = xb → ρ 11 = p → ρ 12 = 0 →
      Db + ρ rW1 ≤ m → Ab + ρ rW1 ≤ m → xb + k ≤ m → ρ rNr + ρ rW1 ≤ m →
      p + k * stepSize (ρ rW1) ≤ m →
      Out Db (ρ rW1) p (k * stepSize (ρ rW1)) →
      Out Ab (ρ rW1) p (k * stepSize (ρ rW1)) →
      Out (ρ rNr) (ρ rW1) p (k * stepSize (ρ rW1)) →
      (xb + k ≤ p ∨ p + k * stepSize (ρ rW1) ≤ xb) →
      ∃ ρ', (∀ i : Fin 26, i.val < 7 → ρ' i = ρ i) ∧ ZeroFrom 14 ρ' ∧
        ρ' 7 = 0 ∧ ρ' 8 ≤ m ∧ ρ' 9 ≤ m ∧ ρ' 10 = xb + k ∧
        ρ' 11 = p + k * stepSize (ρ rW1) ∧ ρ' 12 = 0 ∧ ρ' 13 = ρ 13 ∧
        Runs w (emitMulLoopFwd rNr rW1) ρ pos ρ' pos
          (k * (ρ rW1 * (9312 * m + 1556) + 7100 * m + 4000) + 2)
          (encodeQuantumGates (compile m (mulLoopG (ρ rNr) (ρ rW1) Db Ab xb k p)))
  | 0, Db, Ab, xb, p, ρ, pos, hz, _, h7, h8, h9, h10, h11, h12, hDbm, hAbm, _, _, _, _, _, _, _ => by
    refine ⟨ρ, fun _ _ => rfl, hz, h7, by omega, by omega, by omega, by simp [h11], h12, rfl, ?_⟩
    simp only [mulLoopG, compile, List.flatMap_nil, encodeQuantumGates, List.flatMap_nil]
    exact ⟨2, by omega, Exec.whileZ h7⟩
  | k + 1, Db, Ab, xb, p, ρ, pos, hz, hW1pos, h7, h8, h9, h10, h11, h12,
      hDbm, hAbm, hxbm, hNrm, hpm, hDbP, hAbP, hNrP, hxbP => by
    have hs : stepSize (ρ rW1) = ρ rW1 + 2 * modaddSize (ρ rW1) := rfl
    have hms : modaddSize (ρ rW1) = 6 * ρ rW1 + 2 := rfl
    have hk1 : (k + 1) * stepSize (ρ rW1) = stepSize (ρ rW1) + k * stepSize (ρ rW1) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    have hEmit := emitMulStepFwdEmit_spec (m := m) (w := w) rNr rW1 hNr hW1 ρ pos hz h12 hW1pos
      (by omega) (by omega) (by omega) hNrm (by omega)
      (by rw [h8, h11]; unfold Out at hDbP ⊢; omega)
      (by rw [h9, h11]; unfold Out at hAbP ⊢; omega)
      (by rw [h11]; unfold Out at hNrP ⊢; omega)
      (by rw [h10, h11]; omega)
    rw [h8, h9, h10, h11] at hEmit
    have hUpd := emitMulStepFwdUpd_spec (m := m) (w := w) rW1 hW1 ρ pos hz
      (by omega) (by omega) (by omega)
    obtain ⟨ρ1, hlo1, hz1, h1_7, h1_8, h1_9, h1_10, h1_11, h1_12, h1_13, hrunUpd⟩ := hUpd
    have hbody := runs_seq hEmit hrunUpd
    simp only [List.append_nil] at hbody
    have hrec := emitMulLoopFwd_spec (m := m) (w := w) rNr rW1 hNr hW1 k
      (p + 12 * ρ rW1 + 4) (p + 6 * ρ rW1 + 2) (xb + 1) (p + stepSize (ρ rW1)) ρ1 pos hz1
      (by rw [hlo1 rW1 hW1]; exact hW1pos)
      (by omega) (by rw [h1_8, h11]) (by rw [h1_9, h11]) (by rw [h1_10, h10])
      (by rw [h1_11, h11]) (by rw [h1_12, h12])
      (by rw [hlo1 rW1 hW1]; omega) (by rw [hlo1 rW1 hW1]; omega) (by omega)
      (by rw [hlo1 rNr hNr, hlo1 rW1 hW1]; exact hNrm)
      (by rw [hlo1 rW1 hW1]; omega)
      (by rw [hlo1 rW1 hW1]; unfold Out; left; omega)
      (by rw [hlo1 rW1 hW1]; unfold Out; left; omega)
      (by rw [hlo1 rNr hNr, hlo1 rW1 hW1]; unfold Out at hNrP ⊢; omega)
      (by rw [hlo1 rW1 hW1]; omega)
    rw [hlo1 rNr hNr, hlo1 rW1 hW1] at hrec
    obtain ⟨ρ2, hlo2, hz2, h2_7, h2_8, h2_9, h2_10, h2_11, h2_12, h2_13, hrunRec⟩ := hrec
    refine ⟨ρ2, fun i hi => by rw [hlo2 i hi, hlo1 i hi], hz2, h2_7, h2_8, h2_9,
      by omega, by rw [h2_11, hk1, Nat.add_assoc], h2_12, by rw [h2_13, h1_13], ?_⟩
    obtain ⟨cb, hcb, heb⟩ := hbody
    obtain ⟨cr, hcr, her⟩ := hrunRec
    have hout :
        encodeQuantumGates (compile m
          (ccopyG xb Db p (ρ rW1) ++ modaddG Ab p (ρ rNr) (ρ rW1) (p + ρ rW1) ++
           modaddG Db Db (ρ rNr) (ρ rW1) (p + ρ rW1 + modaddSize (ρ rW1)))) ++
        encodeQuantumGates (compile m
          (mulLoopG (ρ rNr) (ρ rW1) (p + 12 * ρ rW1 + 4) (p + 6 * ρ rW1 + 2) (xb + 1) k (p + stepSize (ρ rW1)))) =
        encodeQuantumGates (compile m (mulLoopG (ρ rNr) (ρ rW1) Db Ab xb (k + 1) p)) := by
      have h1 : p + ρ rW1 + modaddSize (ρ rW1) + 5 * ρ rW1 + 2 = p + 12 * ρ rW1 + 4 := by omega
      have h2 : p + ρ rW1 + 5 * ρ rW1 + 2 = p + 6 * ρ rW1 + 2 := by omega
      change _ = encodeQuantumGates (compile m
        (ccopyG xb Db p (ρ rW1) ++ modaddG Ab p (ρ rNr) (ρ rW1) (p + ρ rW1) ++
         modaddG Db Db (ρ rNr) (ρ rW1) (p + ρ rW1 + modaddSize (ρ rW1)) ++
         mulLoopG (ρ rNr) (ρ rW1) (p + ρ rW1 + modaddSize (ρ rW1) + 5 * ρ rW1 + 2)
           (p + ρ rW1 + 5 * ρ rW1 + 2) (xb + 1) k (p + stepSize (ρ rW1))))
      rw [h1, h2]
      simp only [encodeQuantumGates_compile_append, List.append_assoc]
    have htot : (k + 1) * (ρ rW1 * (9312 * m + 1556) + 7100 * m + 4000) + 2 =
        k * (ρ rW1 * (9312 * m + 1556) + 7100 * m + 4000) + 2 +
        (ρ rW1 * (9312 * m + 1556) + 7100 * m + 4000) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    rw [← hout]
    exact ⟨cb + cr + 4, by omega, Exec.whileS (by omega : ρ 7 ≠ 0) heb her⟩


/-- Reverse emission of one `mulLoopG` step: reads `Db @ 8, Ab @ 9, xb @ 10, p @ 13`,
    with `12 = 0`, emits `(ccopyG ++ modaddG ++ modaddG).reverse`, restoring `ρ`. -/
def emitMulStepRevEmit (rNr rW1 : Fin 26) : Stmt 25 :=
  .seq (addCopies 13 12 14 1)
  (.seq (addCopies rW1 12 14 7)
  (.seq (.inc 12)
  (.seq (.inc 12)
  (.seq (emitModAddRevAt 8 8 rNr rW1 12)
  (.seq (RMEmitGcdFull.subCopies rW1 12 14 6)
  (.seq (.dec 12)
  (.seq (.dec 12)
  (.seq (emitModAddRevAt 9 13 rNr rW1 12)
  (.seq (zeroReg 12)
        (emitCCopyRevAt 10 8 13 rW1))))))))))

theorem emitMulStepRevEmit_spec {m : Nat} {w : List OutSym} (rNr rW1 : Fin 26)
    (hNr : rNr.val < 7) (hW1 : rW1.val < 7)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ) (h12 : ρ 12 = 0)
    (hW1pos : 1 ≤ ρ rW1)
    (hDbm : ρ 8 + ρ rW1 ≤ m) (hAbm : ρ 9 + ρ rW1 ≤ m) (hxbm : ρ 10 < m)
    (hNrm : ρ rNr + ρ rW1 ≤ m) (hpm : ρ 13 + stepSize (ρ rW1) ≤ m)
    (hDbP : Out (ρ 8) (ρ rW1) (ρ 13) (stepSize (ρ rW1)))
    (hAbP : Out (ρ 9) (ρ rW1) (ρ 13) (stepSize (ρ rW1)))
    (hNrP : Out (ρ rNr) (ρ rW1) (ρ 13) (stepSize (ρ rW1)))
    (hxbP : ρ 10 < ρ 13 ∨ ρ 13 + ρ rW1 ≤ ρ 10) :
    Runs w (emitMulStepRevEmit rNr rW1) ρ pos ρ pos
      (ρ rW1 * (9312 * m + 1610) + 6500 * m + 3600)
      (encodeQuantumGates (compile m
        (ccopyG (ρ 10) (ρ 8) (ρ 13) (ρ rW1) ++
         modaddG (ρ 9) (ρ 13) (ρ rNr) (ρ rW1) (ρ 13 + ρ rW1) ++
         modaddG (ρ 8) (ρ 8) (ρ rNr) (ρ rW1) (ρ 13 + ρ rW1 + modaddSize (ρ rW1))).reverse)) := by
  have hs : stepSize (ρ rW1) = ρ rW1 + 2 * modaddSize (ρ rW1) := rfl
  have hms : modaddSize (ρ rW1) = 6 * ρ rW1 + 2 := rfl
  unfold Out at hDbP hAbP hNrP
  have s1 := addCopies_spec (w := w) 13 12 14 (by decide) (by decide) (by decide) 1 ρ pos (hz 14 (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 12 (ρ 12 + 1 * ρ 13) := ⟨_, rfl⟩; rw [← hρ1] at s1
  have hρ1W1 : ρ1 rW1 = ρ rW1 := by simp only [hρ1, setR_lt7_12 _ _ rW1 hW1]
  have s2 := addCopies_spec (w := w) rW1 12 14
    (fin_ne_of_lt (Nat.lt_trans hW1 (by decide))) (fin_ne_of_lt (Nat.lt_trans hW1 (by decide)))
    (by decide) 7 ρ1 pos (by simp [hρ1, setR_other, hz 14 (by decide)])
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 12 (ρ1 12 + 7 * ρ1 rW1) := ⟨_, rfl⟩; rw [← hρ2] at s2
  have s3a := runs_inc (w := w) (12 : Fin 26) ρ2 pos
  obtain ⟨ρ3a, hρ3a⟩ : ∃ x, x = setR ρ2 12 (ρ2 12 + 1) := ⟨_, rfl⟩; rw [← hρ3a] at s3a
  have s3b := runs_inc (w := w) (12 : Fin 26) ρ3a pos
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ3a 12 (ρ3a 12 + 1) := ⟨_, rfl⟩; rw [← hρ3] at s3b
  have hρ3_12 : ρ3 12 = ρ 13 + ρ rW1 + modaddSize (ρ rW1) := by
    simp only [hρ3, hρ3a, hρ2, setR_same, hρ1W1]; simp only [hρ1, setR_same, h12, hms]; omega
  have hρ3_lt7 : ∀ i : Fin 26, i.val < 7 → ρ3 i = ρ i := fun i hi => by
    simp only [hρ3, hρ3a, hρ2, hρ1, setR_lt7_12 _ _ i hi]
  have hρ3_8 : ρ3 8 = ρ 8 := by simp [hρ3, hρ3a, hρ2, hρ1, setR_other]
  have hρ3_9 : ρ3 9 = ρ 9 := by simp [hρ3, hρ3a, hρ2, hρ1, setR_other]
  have hρ3_13 : ρ3 13 = ρ 13 := by simp [hρ3, hρ3a, hρ2, hρ1, setR_other]
  have hz3 : ZeroFrom 14 ρ3 := fun i hi => by
    simp only [hρ3, hρ3a, hρ2, hρ1, setR_ge14_12 _ _ i hi]; exact hz i hi
  have s4 := emitModAddRevAt_spec (m := m) (w := w) 8 8 rNr rW1 12
    (by decide) (by decide) (by omega) (by omega) (by decide) ρ3 pos hz3
    (by rw [hρ3_lt7 rW1 hW1]; exact hW1pos)
    (by rw [hρ3_8, hρ3_lt7 rW1 hW1]; exact hDbm)
    (by rw [hρ3_8, hρ3_lt7 rW1 hW1]; exact hDbm)
    (by rw [hρ3_lt7 rNr hNr, hρ3_lt7 rW1 hW1]; exact hNrm)
    (by rw [hρ3_12, hρ3_lt7 rW1 hW1]; omega)
    (by rw [hρ3_8, hρ3_12, hρ3_lt7 rW1 hW1]; unfold Out; omega)
    (by rw [hρ3_8, hρ3_12, hρ3_lt7 rW1 hW1]; unfold Out; omega)
    (by rw [hρ3_lt7 rNr hNr, hρ3_12, hρ3_lt7 rW1 hW1]; unfold Out; omega)
  rw [hρ3_8, hρ3_lt7 rNr hNr, hρ3_lt7 rW1 hW1, hρ3_12] at s4
  have s5a := RMEmitGcdFull.subCopies_spec (w := w) rW1 12 14
    (fin_ne_of_lt (Nat.lt_trans hW1 (by decide))) (fin_ne_of_lt (Nat.lt_trans hW1 (by decide)))
    (by decide) 6 ρ3 pos (hz3 14 (by decide))
  obtain ⟨ρ4a, hρ4a⟩ : ∃ x, x = setR ρ3 12 (ρ3 12 - 6 * ρ3 rW1) := ⟨_, rfl⟩; rw [← hρ4a] at s5a
  have s5b := runs_dec (w := w) (12 : Fin 26) ρ4a pos
  obtain ⟨ρ4b, hρ4b⟩ : ∃ x, x = setR ρ4a 12 (ρ4a 12 - 1) := ⟨_, rfl⟩; rw [← hρ4b] at s5b
  have s5c := runs_dec (w := w) (12 : Fin 26) ρ4b pos
  obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ4b 12 (ρ4b 12 - 1) := ⟨_, rfl⟩; rw [← hρ4] at s5c
  have hρ4_12 : ρ4 12 = ρ 13 + ρ rW1 := by
    simp only [hρ4, hρ4b, hρ4a, setR_same, hρ3_12, hρ3_lt7 rW1 hW1, hms]; omega
  have hρ4_lt7 : ∀ i : Fin 26, i.val < 7 → ρ4 i = ρ i := fun i hi => by
    simp only [hρ4, hρ4b, hρ4a, setR_lt7_12 _ _ i hi]; exact hρ3_lt7 i hi
  have hρ4_9 : ρ4 9 = ρ 9 := by simp [hρ4, hρ4b, hρ4a, setR_other, hρ3_9]
  have hρ4_13 : ρ4 13 = ρ 13 := by simp [hρ4, hρ4b, hρ4a, setR_other, hρ3_13]
  have hz4 : ZeroFrom 14 ρ4 := fun i hi => by
    simp only [hρ4, hρ4b, hρ4a, setR_ge14_12 _ _ i hi]; exact hz3 i hi
  have s6 := emitModAddRevAt_spec (m := m) (w := w) 9 13 rNr rW1 12
    (by decide) (by decide) (by omega) (by omega) (by decide) ρ4 pos hz4
    (by rw [hρ4_lt7 rW1 hW1]; exact hW1pos)
    (by rw [hρ4_9, hρ4_lt7 rW1 hW1]; exact hAbm)
    (by rw [hρ4_13, hρ4_lt7 rW1 hW1]; omega)
    (by rw [hρ4_lt7 rNr hNr, hρ4_lt7 rW1 hW1]; exact hNrm)
    (by rw [hρ4_12, hρ4_lt7 rW1 hW1]; omega)
    (by rw [hρ4_9, hρ4_12, hρ4_lt7 rW1 hW1]; unfold Out; omega)
    (by rw [hρ4_13, hρ4_12, hρ4_lt7 rW1 hW1]; unfold Out; left; omega)
    (by rw [hρ4_lt7 rNr hNr, hρ4_12, hρ4_lt7 rW1 hW1]; unfold Out; omega)
  rw [hρ4_9, hρ4_13, hρ4_lt7 rNr hNr, hρ4_lt7 rW1 hW1, hρ4_12] at s6
  have s7 := zeroReg_spec (w := w) (12 : Fin 26) (ρ4 12) ρ4 pos rfl
  have hρ7 : setR ρ4 12 0 = ρ := by
    funext i; by_cases hi : i = 12
    · subst hi; simp [setR_same, h12]
    · simp [hρ4, hρ4b, hρ4a, hρ3, hρ3a, hρ2, hρ1, setR_other _ _ hi]
  rw [hρ7] at s7
  have s8 := emitCCopyRevAt_spec (m := m) (w := w) 10 8 13 rW1
    (by decide) (by decide) (by decide) (by omega) ρ pos hz
    hxbm hDbm (by omega) hxbP (by omega)
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3a (runs_seq s3b (runs_seq s4
    (runs_seq s5a (runs_seq s5b (runs_seq s5c (runs_seq s6 (runs_seq s7 s8)))))))))
  simp only [List.nil_append] at hseq
  have hρ3W1 := hρ3_lt7 rW1 hW1
  rw [hρ1W1, hρ3W1, hρ4_12] at hseq
  have hout :
      encodeQuantumGates (compile m (modaddG (ρ 8) (ρ 8) (ρ rNr) (ρ rW1) (ρ 13 + ρ rW1 + modaddSize (ρ rW1))).reverse) ++
      (encodeQuantumGates (compile m (modaddG (ρ 9) (ρ 13) (ρ rNr) (ρ rW1) (ρ 13 + ρ rW1)).reverse) ++
       encodeQuantumGates (compile m (ccopyG (ρ 10) (ρ 8) (ρ 13) (ρ rW1)).reverse)) =
      encodeQuantumGates (compile m
        (ccopyG (ρ 10) (ρ 8) (ρ 13) (ρ rW1) ++
         modaddG (ρ 9) (ρ 13) (ρ rNr) (ρ rW1) (ρ 13 + ρ rW1) ++
         modaddG (ρ 8) (ρ 8) (ρ rNr) (ρ rW1) (ρ 13 + ρ rW1 + modaddSize (ρ rW1))).reverse) := by
    simp only [List.reverse_append, encodeQuantumGates_compile_append, List.append_assoc]
  rw [← hout]
  have hmul : ρ rW1 * (4512 * m + 780) + (ρ rW1 * (4512 * m + 780) + ρ rW1 * (288 * m + 50)) =
      ρ rW1 * (9312 * m + 1610) := by
    rw [← Nat.mul_add, ← Nat.mul_add]; congr 1; omega
  exact runs_mono (by omega) hseq

/-- Setup half of one reverse `mulLoopG` tail iteration. -/
def emitMulLoopRevPrep (rW1 : Fin 26) : Stmt 25 :=
  .seq (.dec 7)
  (.seq (addCopies 11 13 14 1)
  (.seq (RMEmitGcdFull.subCopies rW1 11 14 13)
  (.seq (.dec 11) (.seq (.dec 11) (.seq (.dec 11) (.seq (.dec 11)
  (.seq (addCopies 11 8 14 1) (.seq (addCopies rW1 8 14 12)
  (.seq (.inc 8) (.seq (.inc 8) (.seq (.inc 8) (.seq (.inc 8)
  (.seq (addCopies 11 9 14 1) (.seq (addCopies rW1 9 14 6)
  (.seq (.inc 9) (.inc 9))))))))))))))))

/-- Cleanup half of one reverse `mulLoopG` tail iteration. -/
def emitMulLoopRevClean : Stmt 25 :=
  .seq (zeroReg 8) (.seq (zeroReg 9) (.seq (zeroReg 13) (.dec 10)))

/-- Reverse tail loop for `mulLoopG`: emits
    `(mulLoopG (ρ rNr) (ρ rW1) (p + 12*n + 4) (p + 6*n + 2) (xb + 1) k (p + stepSize n)).reverse`
    with entry `7 = k, 8 = 0, 9 = 0, 10 = xb + k, 11 = p + k * stepSize n, 12 = 0, 13 = 0`
    and exit `7 = 0, 8 = 0, 9 = 0, 10 = xb, 11 = p, 12 = 0, 13 = 0`. -/
def emitMulLoopRevTail (rNr rW1 : Fin 26) : Stmt 25 :=
  .whileNZ 7 (.seq (emitMulLoopRevPrep rW1) (.seq (emitMulStepRevEmit rNr rW1) emitMulLoopRevClean))

private theorem emitMulLoopRevPrep_spec {m : Nat} {w : List OutSym} (rW1 : Fin 26) (hW1 : rW1.val < 7)
    (k pPrev : Nat) (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ)
    (h7 : ρ 7 = k + 1) (h8 : ρ 8 = 0) (h9 : ρ 9 = 0)
    (h11 : ρ 11 = pPrev + stepSize (ρ rW1)) (h12 : ρ 12 = 0) (h13 : ρ 13 = 0)
    (hpm : pPrev + stepSize (ρ rW1) ≤ m) :
    ∃ ρ', (∀ i : Fin 26, i.val < 7 → ρ' i = ρ i) ∧ ZeroFrom 14 ρ' ∧
      ρ' 7 = k ∧ ρ' 8 = pPrev + 12 * ρ rW1 + 4 ∧ ρ' 9 = pPrev + 6 * ρ rW1 + 2 ∧
      ρ' 10 = ρ 10 ∧ ρ' 11 = pPrev ∧ ρ' 12 = 0 ∧ ρ' 13 = pPrev + stepSize (ρ rW1) ∧
      Runs w (emitMulLoopRevPrep rW1) ρ pos ρ' pos (600 * m + 400) [] := by
  have hs : stepSize (ρ rW1) = ρ rW1 + 2 * modaddSize (ρ rW1) := rfl
  have hms : modaddSize (ρ rW1) = 6 * ρ rW1 + 2 := rfl
  have p1 := runs_dec (w := w) (7 : Fin 26) ρ pos
  obtain ⟨r1, hr1⟩ : ∃ x, x = setR ρ 7 (ρ 7 - 1) := ⟨_, rfl⟩; rw [← hr1] at p1
  have p2 := addCopies_spec (w := w) 11 13 14 (by decide) (by decide) (by decide) 1 r1 pos
    (by simp [hr1, setR_other, hz 14 (by decide)])
  obtain ⟨r2, hr2⟩ : ∃ x, x = setR r1 13 (r1 13 + 1 * r1 11) := ⟨_, rfl⟩; rw [← hr2] at p2
  have p3 := RMEmitGcdFull.subCopies_spec (w := w) rW1 11 14
    (fin_ne_of_lt (Nat.lt_trans hW1 (by decide))) (fin_ne_of_lt (Nat.lt_trans hW1 (by decide)))
    (by decide) 13 r2 pos (by simp [hr2, hr1, setR_other, hz 14 (by decide)])
  obtain ⟨r3, hr3⟩ : ∃ x, x = setR r2 11 (r2 11 - 13 * r2 rW1) := ⟨_, rfl⟩; rw [← hr3] at p3
  have p4a := runs_dec (w := w) (11 : Fin 26) r3 pos
  obtain ⟨r4a, hr4a⟩ : ∃ x, x = setR r3 11 (r3 11 - 1) := ⟨_, rfl⟩; rw [← hr4a] at p4a
  have p4b := runs_dec (w := w) (11 : Fin 26) r4a pos
  obtain ⟨r4b, hr4b⟩ : ∃ x, x = setR r4a 11 (r4a 11 - 1) := ⟨_, rfl⟩; rw [← hr4b] at p4b
  have p4c := runs_dec (w := w) (11 : Fin 26) r4b pos
  obtain ⟨r4c, hr4c⟩ : ∃ x, x = setR r4b 11 (r4b 11 - 1) := ⟨_, rfl⟩; rw [← hr4c] at p4c
  have p4d := runs_dec (w := w) (11 : Fin 26) r4c pos
  obtain ⟨r4, hr4⟩ : ∃ x, x = setR r4c 11 (r4c 11 - 1) := ⟨_, rfl⟩; rw [← hr4] at p4d
  have h1_11 : r1 11 = pPrev + stepSize (ρ rW1) := by simp [hr1, setR_other, h11]
  have h2_W1 : r2 rW1 = ρ rW1 := by simp only [hr2, hr1, setR_lt7_13 _ _ rW1 hW1, setR_lt7_7 _ _ rW1 hW1]
  have h4_11 : r4 11 = pPrev := by
    simp only [hr4, hr4c, hr4b, hr4a, hr3, setR_same, h2_W1]
    simp only [hr2, setR_other _ _ (by decide : (11 : Fin 26) ≠ 13), h1_11, hs, hms]; omega
  have h4_W1 : r4 rW1 = ρ rW1 := by
    simp only [hr4, hr4c, hr4b, hr4a, hr3, setR_lt7_11 _ _ rW1 hW1, h2_W1]
  have hz4 : ZeroFrom 14 r4 := fun i hi => by
    simp only [hr4, hr4c, hr4b, hr4a, hr3, hr2, hr1,
      setR_ge14_11 _ _ i hi, setR_ge14_13 _ _ i hi, setR_ge14_7 _ _ i hi]; exact hz i hi
  have p5 := addCopies_spec (w := w) 11 8 14 (by decide) (by decide) (by decide) 1 r4 pos (hz4 14 (by decide))
  obtain ⟨r5, hr5⟩ : ∃ x, x = setR r4 8 (r4 8 + 1 * r4 11) := ⟨_, rfl⟩; rw [← hr5] at p5
  have p6 := addCopies_spec (w := w) rW1 8 14
    (fin_ne_of_lt (Nat.lt_trans hW1 (by decide))) (fin_ne_of_lt (Nat.lt_trans hW1 (by decide)))
    (by decide) 12 r5 pos (by simp [hr5, setR_other, hz4 14 (by decide)])
  obtain ⟨r6, hr6⟩ : ∃ x, x = setR r5 8 (r5 8 + 12 * r5 rW1) := ⟨_, rfl⟩; rw [← hr6] at p6
  have p7a := runs_inc (w := w) (8 : Fin 26) r6 pos
  obtain ⟨r7a, hr7a⟩ : ∃ x, x = setR r6 8 (r6 8 + 1) := ⟨_, rfl⟩; rw [← hr7a] at p7a
  have p7b := runs_inc (w := w) (8 : Fin 26) r7a pos
  obtain ⟨r7b, hr7b⟩ : ∃ x, x = setR r7a 8 (r7a 8 + 1) := ⟨_, rfl⟩; rw [← hr7b] at p7b
  have p7c := runs_inc (w := w) (8 : Fin 26) r7b pos
  obtain ⟨r7c, hr7c⟩ : ∃ x, x = setR r7b 8 (r7b 8 + 1) := ⟨_, rfl⟩; rw [← hr7c] at p7c
  have p7d := runs_inc (w := w) (8 : Fin 26) r7c pos
  obtain ⟨r7, hr7⟩ : ∃ x, x = setR r7c 8 (r7c 8 + 1) := ⟨_, rfl⟩; rw [← hr7] at p7d
  have h5_W1 : r5 rW1 = ρ rW1 := by simp only [hr5, setR_lt7_8 _ _ rW1 hW1, h4_W1]
  have h7_11 : r7 11 = pPrev := by simp [hr7, hr7c, hr7b, hr7a, hr6, hr5, setR_other, h4_11]
  have h7_W1 : r7 rW1 = ρ rW1 := by simp only [hr7, hr7c, hr7b, hr7a, hr6, setR_lt7_8 _ _ rW1 hW1, h5_W1]
  have hz7 : ZeroFrom 14 r7 := fun i hi => by
    simp only [hr7, hr7c, hr7b, hr7a, hr6, hr5, setR_ge14_8 _ _ i hi]; exact hz4 i hi
  have p8 := addCopies_spec (w := w) 11 9 14 (by decide) (by decide) (by decide) 1 r7 pos (hz7 14 (by decide))
  obtain ⟨r8, hr8⟩ : ∃ x, x = setR r7 9 (r7 9 + 1 * r7 11) := ⟨_, rfl⟩; rw [← hr8] at p8
  have p9 := addCopies_spec (w := w) rW1 9 14
    (fin_ne_of_lt (Nat.lt_trans hW1 (by decide))) (fin_ne_of_lt (Nat.lt_trans hW1 (by decide)))
    (by decide) 6 r8 pos (by simp [hr8, setR_other, hz7 14 (by decide)])
  obtain ⟨r9, hr9⟩ : ∃ x, x = setR r8 9 (r8 9 + 6 * r8 rW1) := ⟨_, rfl⟩; rw [← hr9] at p9
  have p10a := runs_inc (w := w) (9 : Fin 26) r9 pos
  obtain ⟨r10a, hr10a⟩ : ∃ x, x = setR r9 9 (r9 9 + 1) := ⟨_, rfl⟩; rw [← hr10a] at p10a
  have p10b := runs_inc (w := w) (9 : Fin 26) r10a pos
  obtain ⟨r10, hr10⟩ : ∃ x, x = setR r10a 9 (r10a 9 + 1) := ⟨_, rfl⟩; rw [← hr10] at p10b
  have h8_W1 : r8 rW1 = ρ rW1 := by simp only [hr8, setR_lt7_9 _ _ rW1 hW1, h7_W1]
  have hlo : ∀ i : Fin 26, i.val < 7 → r10 i = ρ i := fun i hi => by
    simp only [hr10, hr10a, hr9, hr8, hr7, hr7c, hr7b, hr7a, hr6, hr5, hr4, hr4c, hr4b, hr4a, hr3, hr2, hr1,
      setR_lt7_9 _ _ i hi, setR_lt7_8 _ _ i hi, setR_lt7_11 _ _ i hi, setR_lt7_13 _ _ i hi, setR_lt7_7 _ _ i hi]
  have hzf : ZeroFrom 14 r10 := fun i hi => by
    simp only [hr10, hr10a, hr9, hr8, setR_ge14_9 _ _ i hi]; exact hz7 i hi
  have hfin7 : r10 7 = k := by
    simp [hr10, hr10a, hr9, hr8, hr7, hr7c, hr7b, hr7a, hr6, hr5, hr4, hr4c, hr4b, hr4a, hr3, hr2, hr1, setR_other, setR_same, h7]
  have hfin8 : r10 8 = pPrev + 12 * ρ rW1 + 4 := by
    simp only [hr10, hr10a, hr9, hr8, setR_other _ _ (by decide : (8 : Fin 26) ≠ 9)]
    simp only [hr7, hr7c, hr7b, hr7a, hr6, setR_same, h5_W1]
    simp only [hr5, setR_same, h4_11]
    have h4_8 : r4 8 = 0 := by simp [hr4, hr4c, hr4b, hr4a, hr3, hr2, hr1, setR_other, h8]
    rw [h4_8]; omega
  have hfin9 : r10 9 = pPrev + 6 * ρ rW1 + 2 := by
    simp only [hr10, hr10a, hr9, setR_same, h8_W1]
    simp only [hr8, setR_same, h7_11]
    have h7_9 : r7 9 = 0 := by simp [hr7, hr7c, hr7b, hr7a, hr6, hr5, hr4, hr4c, hr4b, hr4a, hr3, hr2, hr1, setR_other, h9]
    rw [h7_9]; omega
  have hfin10 : r10 10 = ρ 10 := by
    simp [hr10, hr10a, hr9, hr8, hr7, hr7c, hr7b, hr7a, hr6, hr5, hr4, hr4c, hr4b, hr4a, hr3, hr2, hr1, setR_other]
  have hfin11 : r10 11 = pPrev := by
    simp [hr10, hr10a, hr9, hr8, setR_other, h7_11]
  have hfin12 : r10 12 = 0 := by
    simp [hr10, hr10a, hr9, hr8, hr7, hr7c, hr7b, hr7a, hr6, hr5, hr4, hr4c, hr4b, hr4a, hr3, hr2, hr1, setR_other, h12]
  have hfin13 : r10 13 = pPrev + stepSize (ρ rW1) := by
    simp only [hr10, hr10a, hr9, hr8, hr7, hr7c, hr7b, hr7a, hr6, hr5, hr4, hr4c, hr4b, hr4a, hr3,
      setR_other _ _ (by decide : (13 : Fin 26) ≠ 9), setR_other _ _ (by decide : (13 : Fin 26) ≠ 8),
      setR_other _ _ (by decide : (13 : Fin 26) ≠ 11)]
    simp only [hr2, setR_same, h1_11]; simp [hr1, setR_other, h13]
  have hseq := runs_seq p1 (runs_seq p2 (runs_seq p3 (runs_seq p4a (runs_seq p4b
    (runs_seq p4c (runs_seq p4d (runs_seq p5 (runs_seq p6 (runs_seq p7a (runs_seq p7b
    (runs_seq p7c (runs_seq p7d (runs_seq p8 (runs_seq p9 (runs_seq p10a p10b)))))))))))))))
  simp only [List.append_nil] at hseq
  rw [h1_11, h2_W1, h4_11, h5_W1, h7_11, h8_W1] at hseq
  exact ⟨r10, hlo, hzf, hfin7, hfin8, hfin9, hfin10, hfin11, hfin12, hfin13, runs_mono (by omega) hseq⟩

private theorem emitMulLoopRevClean_spec {m : Nat} {w : List OutSym}
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ)
    (h8 : ρ 8 ≤ m) (h9 : ρ 9 ≤ m) (h13 : ρ 13 ≤ m) :
    ∃ ρ', (∀ i : Fin 26, i.val < 7 → ρ' i = ρ i) ∧ ZeroFrom 14 ρ' ∧
      ρ' 7 = ρ 7 ∧ ρ' 8 = 0 ∧ ρ' 9 = 0 ∧ ρ' 10 = ρ 10 - 1 ∧
      ρ' 11 = ρ 11 ∧ ρ' 12 = ρ 12 ∧ ρ' 13 = 0 ∧
      Runs w emitMulLoopRevClean ρ pos ρ' pos (20 * m + 20) [] := by
  have c1 := zeroReg_spec (w := w) (8 : Fin 26) (ρ 8) ρ pos rfl
  obtain ⟨r1, hr1⟩ : ∃ x, x = setR ρ 8 0 := ⟨_, rfl⟩; rw [← hr1] at c1
  have c2 := zeroReg_spec (w := w) (9 : Fin 26) (r1 9) r1 pos rfl
  obtain ⟨r2, hr2⟩ : ∃ x, x = setR r1 9 0 := ⟨_, rfl⟩; rw [← hr2] at c2
  have c3 := zeroReg_spec (w := w) (13 : Fin 26) (r2 13) r2 pos rfl
  obtain ⟨r3, hr3⟩ : ∃ x, x = setR r2 13 0 := ⟨_, rfl⟩; rw [← hr3] at c3
  have c4 := runs_dec (w := w) (10 : Fin 26) r3 pos
  obtain ⟨r4, hr4⟩ : ∃ x, x = setR r3 10 (r3 10 - 1) := ⟨_, rfl⟩; rw [← hr4] at c4
  have h1_9 : r1 9 = ρ 9 := by simp [hr1, setR_other]
  have h2_13 : r2 13 = ρ 13 := by simp [hr2, hr1, setR_other]
  have hseq := runs_seq c1 (runs_seq c2 (runs_seq c3 c4))
  simp only [List.append_nil] at hseq
  rw [h1_9, h2_13] at hseq
  refine ⟨r4,
    fun i hi => by simp only [hr4, hr3, hr2, hr1, setR_lt7_10 _ _ i hi, setR_lt7_13 _ _ i hi, setR_lt7_9 _ _ i hi, setR_lt7_8 _ _ i hi],
    fun i hi => by simp only [hr4, hr3, hr2, hr1, setR_ge14_10 _ _ i hi, setR_ge14_13 _ _ i hi, setR_ge14_9 _ _ i hi, setR_ge14_8 _ _ i hi]; exact hz i hi,
    by simp [hr4, hr3, hr2, hr1, setR_other],
    by simp [hr4, hr3, hr2, hr1, setR_other, setR_same],
    by simp [hr4, hr3, hr2, setR_other, setR_same],
    by simp [hr4, hr3, hr2, hr1, setR_other, setR_same],
    by simp [hr4, hr3, hr2, hr1, setR_other],
    by simp [hr4, hr3, hr2, hr1, setR_other],
    by simp [hr4, hr3, setR_other, setR_same],
    runs_mono (by omega) hseq⟩

theorem emitMulLoopRevTail_spec {m : Nat} {w : List OutSym} (rNr rW1 : Fin 26)
    (hNr : rNr.val < 7) (hW1 : rW1.val < 7) :
    ∀ (k xb p : Nat) (ρ : Regs 25) (pos : Nat),
      ZeroFrom 14 ρ → 1 ≤ ρ rW1 →
      ρ 7 = k → ρ 8 = 0 → ρ 9 = 0 → ρ 10 = xb + k →
      ρ 11 = p + k * stepSize (ρ rW1) → ρ 12 = 0 → ρ 13 = 0 →
      xb + (k + 1) ≤ m → ρ rNr + ρ rW1 ≤ m →
      p + (k + 1) * stepSize (ρ rW1) ≤ m →
      Out (ρ rNr) (ρ rW1) (p + stepSize (ρ rW1)) (k * stepSize (ρ rW1)) →
      (xb + (k + 1) ≤ p + stepSize (ρ rW1) ∨ p + (k + 1) * stepSize (ρ rW1) ≤ xb + 1) →
      ∃ ρ', (∀ i : Fin 26, i.val < 7 → ρ' i = ρ i) ∧ ZeroFrom 14 ρ' ∧
        ρ' 7 = 0 ∧ ρ' 8 = 0 ∧ ρ' 9 = 0 ∧ ρ' 10 = xb ∧ ρ' 11 = p ∧ ρ' 12 = 0 ∧ ρ' 13 = 0 ∧
        Runs w (emitMulLoopRevTail rNr rW1) ρ pos ρ' pos
          (k * (ρ rW1 * (9312 * m + 1610) + 7200 * m + 4100) + 2)
          (encodeQuantumGates (compile m
            (mulLoopG (ρ rNr) (ρ rW1) (p + 12 * ρ rW1 + 4) (p + 6 * ρ rW1 + 2) (xb + 1) k
              (p + stepSize (ρ rW1))).reverse))
  | 0, xb, p, ρ, pos, hz, _, h7, h8, h9, h10, h11, h12, h13, _, _, _, _, _ => by
    refine ⟨ρ, fun _ _ => rfl, hz, h7, h8, h9, by omega, by simp [h11], h12, h13, ?_⟩
    simp only [mulLoopG, List.reverse_nil, compile, List.flatMap_nil, encodeQuantumGates, List.flatMap_nil]
    exact ⟨2, by omega, Exec.whileZ h7⟩
  | k + 1, xb, p, ρ, pos, hz, hW1pos, h7, h8, h9, h10, h11, h12, h13,
      hxbm, hNrm, hpm, hNrP, hxbP => by
    have hs : stepSize (ρ rW1) = ρ rW1 + 2 * modaddSize (ρ rW1) := rfl
    have hms : modaddSize (ρ rW1) = 6 * ρ rW1 + 2 := rfl
    have hk1 : (k + 1) * stepSize (ρ rW1) = k * stepSize (ρ rW1) + stepSize (ρ rW1) := by
      rw [Nat.add_mul, Nat.one_mul]
    have hk2 : (k + 1 + 1) * stepSize (ρ rW1) = (k + 1) * stepSize (ρ rW1) + stepSize (ρ rW1) := by
      rw [Nat.add_mul, Nat.one_mul]
    let pPrev := p + k * stepSize (ρ rW1)
    let pCur := pPrev + stepSize (ρ rW1)
    have h11' : ρ 11 = pPrev + stepSize (ρ rW1) := by rw [h11, hk1, Nat.add_assoc]
    have hprep := emitMulLoopRevPrep_spec (m := m) (w := w) rW1 hW1 k pPrev ρ pos hz
      h7 h8 h9 h11' h12 h13 (by omega)
    obtain ⟨ρ1, hlo1, hz1, h1_7, h1_8, h1_9, h1_10, h1_11, h1_12, h1_13, hrunPrep⟩ := hprep
    have hemit := emitMulStepRevEmit_spec (m := m) (w := w) rNr rW1 hNr hW1 ρ1 pos hz1 h1_12
      (by rw [hlo1 rW1 hW1]; exact hW1pos)
      (by rw [h1_8, hlo1 rW1 hW1]; omega)
      (by rw [h1_9, hlo1 rW1 hW1]; omega)
      (by rw [h1_10, h10]; omega)
      (by rw [hlo1 rNr hNr, hlo1 rW1 hW1]; exact hNrm)
      (by rw [h1_13, hlo1 rW1 hW1]; omega)
      (by rw [h1_8, h1_13, hlo1 rW1 hW1]; unfold Out; left; omega)
      (by rw [h1_9, h1_13, hlo1 rW1 hW1]; unfold Out; left; omega)
      (by rw [h1_13, hlo1 rNr hNr, hlo1 rW1 hW1]; unfold Out at hNrP ⊢; omega)
      (by rw [h1_10, h10, h1_13, hlo1 rW1 hW1]; omega)
    have hlo1Nr := hlo1 rNr hNr; have hlo1W1 := hlo1 rW1 hW1
    rw [h1_8, h1_9, h1_10, h10, h1_13, hlo1Nr, hlo1W1] at hemit
    have hclean := emitMulLoopRevClean_spec (m := m) (w := w) ρ1 pos hz1
      (by rw [h1_8]; omega) (by rw [h1_9]; omega) (by rw [h1_13]; omega)
    obtain ⟨ρ2, hlo2, hz2, h2_7, h2_8, h2_9, h2_10, h2_11, h2_12, h2_13, hrunClean⟩ := hclean
    have hlo2' : ∀ i : Fin 26, i.val < 7 → ρ2 i = ρ i := fun i hi => by rw [hlo2 i hi, hlo1 i hi]
    have hbody := runs_seq hrunPrep (runs_seq hemit hrunClean)
    simp only [List.nil_append, List.append_nil] at hbody
    have hrec := emitMulLoopRevTail_spec (m := m) (w := w) rNr rW1 hNr hW1 k xb p ρ2 pos hz2
      (by rw [hlo2' rW1 hW1]; exact hW1pos)
      (by rw [h2_7, h1_7]) h2_8 h2_9 (by rw [h2_10, h1_10, h10]; omega)
      (by rw [h2_11, h1_11, hlo2' rW1 hW1]) (by rw [h2_12, h1_12]) h2_13
      (by omega) (by rw [hlo2' rNr hNr, hlo2' rW1 hW1]; exact hNrm)
      (by rw [hlo2' rW1 hW1]; omega)
      (by rw [hlo2' rNr hNr, hlo2' rW1 hW1]; unfold Out at hNrP ⊢; omega)
      (by rw [hlo2' rW1 hW1]; omega)
    have hlo2Nr := hlo2' rNr hNr; have hlo2W1 := hlo2' rW1 hW1
    rw [hlo2Nr, hlo2W1] at hrec
    obtain ⟨ρ3, hlo3, hz3, h3_7, h3_8, h3_9, h3_10, h3_11, h3_12, h3_13, hrunRec⟩ := hrec
    refine ⟨ρ3, fun i hi => by rw [hlo3 i hi, hlo2' i hi], hz3, h3_7, h3_8, h3_9, h3_10, h3_11, h3_12, h3_13, ?_⟩
    obtain ⟨cb, hcb, heb⟩ := hbody
    obtain ⟨cr, hcr, her⟩ := hrunRec
    have hout :
        encodeQuantumGates (compile m
          (ccopyG (xb + (k + 1)) (pPrev + 12 * ρ rW1 + 4) pCur (ρ rW1) ++
           modaddG (pPrev + 6 * ρ rW1 + 2) pCur (ρ rNr) (ρ rW1) (pCur + ρ rW1) ++
           modaddG (pPrev + 12 * ρ rW1 + 4) (pPrev + 12 * ρ rW1 + 4) (ρ rNr) (ρ rW1)
             (pCur + ρ rW1 + modaddSize (ρ rW1))).reverse) ++
        encodeQuantumGates (compile m
          (mulLoopG (ρ rNr) (ρ rW1) (p + 12 * ρ rW1 + 4) (p + 6 * ρ rW1 + 2) (xb + 1) k
            (p + stepSize (ρ rW1))).reverse) =
        encodeQuantumGates (compile m
          (mulLoopG (ρ rNr) (ρ rW1) (p + 12 * ρ rW1 + 4) (p + 6 * ρ rW1 + 2) (xb + 1) (k + 1)
            (p + stepSize (ρ rW1))).reverse) := by
      have hsnoc := mulLoopG_snoc_shift (ρ rNr) (ρ rW1) k
        (p + 12 * ρ rW1 + 4) (p + 6 * ρ rW1 + 2) (xb + 1) (p + stepSize (ρ rW1))
      have hp1 : p + stepSize (ρ rW1) + k * stepSize (ρ rW1) = pCur := by dsimp only [pCur, pPrev]; omega
      have hxb1 : xb + 1 + k = xb + (k + 1) := by omega
      have hDb1 : (if k = 0 then p + 12 * ρ rW1 + 4
          else p + stepSize (ρ rW1) + (k - 1) * stepSize (ρ rW1) + 12 * ρ rW1 + 4) =
          pPrev + 12 * ρ rW1 + 4 := by
        cases k with
        | zero => simp [pPrev]
        | succ j => simp [pPrev, Nat.add_mul, Nat.one_mul]; omega
      have hAb1 : (if k = 0 then p + 6 * ρ rW1 + 2
          else p + stepSize (ρ rW1) + (k - 1) * stepSize (ρ rW1) + 6 * ρ rW1 + 2) =
          pPrev + 6 * ρ rW1 + 2 := by
        cases k with
        | zero => simp [pPrev]
        | succ j => simp [pPrev, Nat.add_mul, Nat.one_mul]; omega
      rw [hp1, hxb1, hDb1, hAb1] at hsnoc
      rw [hsnoc]; simp only [List.reverse_append, encodeQuantumGates_compile_append, List.append_assoc]
    have htot : (k + 1) * (ρ rW1 * (9312 * m + 1610) + 7200 * m + 4100) + 2 =
        k * (ρ rW1 * (9312 * m + 1610) + 7200 * m + 4100) + 2 +
        (ρ rW1 * (9312 * m + 1610) + 7200 * m + 4100) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    rw [← hout]
    exact ⟨cb + cr + 4, by omega, Exec.whileS (by omega : ρ 7 ≠ 0) heb her⟩


/-! ## 3. Reusable quadratic-offset loader & forward `euStepG` emitter -/

private theorem runs_skip {k : Nat} {w : List OutSym} (ρ : Regs k) (pos : Nat) :
    Runs w .skip ρ pos ρ pos 0 [] :=
  ⟨0, Nat.le_refl _, Exec.skip ρ pos⟩

/-- Increment `dst` by constant `d`. -/
def incN (dst : Fin 26) : Nat → Stmt 25
  | 0 => .skip
  | d + 1 => .seq (.inc dst) (incN dst d)

theorem incN_spec {w : List OutSym} (dst : Fin 26) :
    ∀ (d : Nat) (ρ : Regs 25) (pos : Nat),
      Runs w (incN dst d) ρ pos (setR ρ dst (ρ dst + d)) pos (d + 1) []
  | 0, ρ, pos => by
    have h : setR ρ dst (ρ dst + 0) = ρ := by
      funext i; by_cases hi : i = dst
      · subst hi; simp [setR_same]
      · rw [setR_other _ _ hi]
    rw [h]; exact runs_mono (by omega) (runs_skip ρ pos)
  | d + 1, ρ, pos => by
    have h1 := runs_inc (w := w) dst ρ pos
    have h2 := incN_spec (w := w) dst d (setR ρ dst (ρ dst + 1)) pos
    have heq : setR (setR ρ dst (ρ dst + 1)) dst (setR ρ dst (ρ dst + 1) dst + d) =
        setR ρ dst (ρ dst + (d + 1)) := by
      funext i; by_cases hi : i = dst
      · subst hi; simp [setR_same]; omega
      · simp [setR_other _ _ hi]
    rw [heq] at h2
    have hseq := runs_seq h1 h2
    simp only [List.append_nil] at hseq
    exact runs_mono (by omega) hseq

/-- Decrement `dst` by constant `d`. -/
def decN (dst : Fin 26) : Nat → Stmt 25
  | 0 => .skip
  | d + 1 => .seq (.dec dst) (decN dst d)

theorem decN_spec {w : List OutSym} (dst : Fin 26) :
    ∀ (d : Nat) (ρ : Regs 25) (pos : Nat),
      Runs w (decN dst d) ρ pos (setR ρ dst (ρ dst - d)) pos (2 * d + 1) []
  | 0, ρ, pos => by
    have h : setR ρ dst (ρ dst - 0) = ρ := by
      funext i; by_cases hi : i = dst
      · subst hi; simp [setR_same]
      · rw [setR_other _ _ hi]
    rw [h]; exact runs_mono (by omega) (runs_skip ρ pos)
  | d + 1, ρ, pos => by
    have h1 := runs_dec (w := w) dst ρ pos
    have h2 := decN_spec (w := w) dst d (setR ρ dst (ρ dst - 1)) pos
    have heq : setR (setR ρ dst (ρ dst - 1)) dst (setR ρ dst (ρ dst - 1) dst - d) =
        setR ρ dst (ρ dst - (d + 1)) := by
      funext i; by_cases hi : i = dst
      · subst hi; simp [setR_same]; omega
      · simp [setR_other _ _ hi]
    rw [heq] at h2
    have hseq := runs_seq h1 h2
    simp only [List.append_nil] at hseq
    exact runs_mono (by omega) hseq

/-- Add `(ρ cnt) * (c * ρ rW1 + d)` to `dst`, zeroing `cnt`, using reg `14` as temp. -/
def addMulLinLoop (rW1 cnt dst : Fin 26) (c d : Nat) : Stmt 25 :=
  .whileNZ cnt (.seq (.dec cnt) (.seq (addCopies rW1 dst 14 c) (incN dst d)))

theorem addMulLinLoop_spec {m : Nat} {w : List OutSym} (rW1 cnt dst : Fin 26)
    (hW1 : rW1.val < 7) (hcnt : 7 ≤ cnt.val ∧ cnt.val < 14) (hdst : 7 ≤ dst.val ∧ dst.val < 14)
    (hcd : cnt ≠ dst) (c d : Nat) :
    ∀ (k pCur : Nat) (ρ : Regs 25) (pos : Nat),
      ZeroFrom 14 ρ → ρ cnt = k → ρ dst = pCur → ρ rW1 ≤ m →
      Runs w (addMulLinLoop rW1 cnt dst c d) ρ pos
        (setR (setR ρ dst (pCur + k * (c * ρ rW1 + d))) cnt 0) pos
        (k * (c * (16 * m + 10) + d + 10) + 2) []
  | 0, pCur, ρ, pos, _, hc, hd, _ => by
    have hfin : setR (setR ρ dst (pCur + 0 * (c * ρ rW1 + d))) cnt 0 = ρ := by
      funext i; by_cases h1 : i = cnt
      · subst h1; simp [setR_same, hc]
      · rw [setR_other _ _ h1]
        by_cases h2 : i = dst
        · subst h2; simp [setR_same, hd]
        · rw [setR_other _ _ h2]
    rw [hfin]; exact ⟨2, by omega, Exec.whileZ hc⟩
  | k + 1, pCur, ρ, pos, hz, hc, hd, hW1m => by
    have h1 := runs_dec (w := w) cnt ρ pos
    obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ cnt (ρ cnt - 1) := ⟨_, rfl⟩; rw [← hρ1] at h1
    have h2 := addCopies_spec (w := w) rW1 dst 14
      (fin_ne_of_lt (Nat.lt_of_lt_of_le hW1 hdst.1))
      (fin_ne_of_lt (Nat.lt_trans hW1 (by decide)))
      (fin_ne_of_lt hdst.2) c ρ1 pos
      (by simp only [hρ1]; rw [setR_other_of_ge14 _ _ _ hcnt.2 14 (by decide)]; exact hz 14 (by decide))
    obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 dst (ρ1 dst + c * ρ1 rW1) := ⟨_, rfl⟩; rw [← hρ2] at h2
    have h3 := incN_spec (w := w) dst d ρ2 pos
    obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 dst (ρ2 dst + d) := ⟨_, rfl⟩; rw [← hρ3] at h3
    have hbody := runs_seq h1 (runs_seq h2 h3)
    simp only [List.append_nil] at hbody
    have hρ1W1 : ρ1 rW1 = ρ rW1 := by simp only [hρ1]; exact setR_other_of_lt7 _ _ _ hcnt.1 rW1 hW1
    have hρ3W1 : ρ3 rW1 = ρ rW1 := by
      simp only [hρ3, hρ2]; rw [setR_other_of_lt7 _ _ _ hdst.1 rW1 hW1, setR_other_of_lt7 _ _ _ hdst.1 rW1 hW1, hρ1W1]
    have hz3 : ZeroFrom 14 ρ3 := fun i hi => by
      simp only [hρ3, hρ2, hρ1]
      rw [setR_other_of_ge14 _ _ _ hdst.2 i hi, setR_other_of_ge14 _ _ _ hdst.2 i hi,
          setR_other_of_ge14 _ _ _ hcnt.2 i hi]
      exact hz i hi
    have hρ3c : ρ3 cnt = k := by
      simp only [hρ3, hρ2, setR_other _ _ hcd, hρ1, setR_same, hc]; omega
    have hρ3d : ρ3 dst = pCur + (c * ρ rW1 + d) := by
      simp only [hρ3, hρ2, setR_same, hρ1W1]; simp only [hρ1, setR_other _ _ hcd.symm, hd]; omega
    have hrec := addMulLinLoop_spec (m := m) (w := w) rW1 cnt dst hW1 hcnt hdst hcd c d
      k (pCur + (c * ρ rW1 + d)) ρ3 pos hz3 hρ3c hρ3d (by rw [hρ3W1]; exact hW1m)
    rw [hρ3W1] at hrec
    have hfin : setR (setR ρ3 dst (pCur + (c * ρ rW1 + d) + k * (c * ρ rW1 + d))) cnt 0 =
        setR (setR ρ dst (pCur + (k + 1) * (c * ρ rW1 + d))) cnt 0 := by
      funext i; by_cases hi1 : i = cnt
      · subst hi1; simp [setR_same]
      · rw [setR_other _ _ hi1, setR_other _ _ hi1]
        by_cases hi2 : i = dst
        · subst hi2; simp [setR_same, Nat.add_mul, Nat.one_mul]; omega
        · simp [hρ3, hρ2, hρ1, setR_other _ _ hi1, setR_other _ _ hi2]
    rw [hfin] at hrec
    obtain ⟨cb, hcb, heb⟩ := hbody
    obtain ⟨cr, hcr, her⟩ := hrec
    rw [hρ1W1] at hcb
    have hcm : c * (16 * ρ rW1 + 10) ≤ c * (16 * m + 10) := Nat.mul_le_mul_left c (by omega)
    have htot : (k + 1) * (c * (16 * m + 10) + d + 10) + 2 =
        k * (c * (16 * m + 10) + d + 10) + 2 + (c * (16 * m + 10) + d + 10) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    exact ⟨cb + cr + 4, by omega, Exec.whileS (by omega : ρ cnt ≠ 0) heb her⟩

/-- Forward `euStepG` Stage A: `[AG.x p] ++ geqG (Ib + n) p n (p + n) ++ divG Ib (Ib + n) w n (eD w p)`.
    Uses Tier-1 `rTmp < 7` (zero on entry and exit) and shifts `rP` temporarily in place. -/
def emitEuStepA (rW rW1 rIb rP rTmp : Fin 26) : Stmt 25 :=
  .seq (emitXOff rP 0)
  (.seq (emitGeqLin rIb rP rW1 rP 1 0 0 0 1 0)
  (.seq (addCopies rIb rTmp 14 1)
  (.seq (addCopies rW1 rTmp 14 1)
  (.seq (addCopies rW1 rP 14 4)
  (.seq (.inc rP)
  (.seq (emitDivAt rIb rTmp rW rW1 rP)
  (.seq (RMEmitGcdFull.subCopies rW1 rP 14 4)
  (.seq (.dec rP)
        (zeroReg rTmp)))))))))

theorem emitEuStepA_spec {m : Nat} {w : List OutSym} (rW rW1 rIb rP rTmp : Fin 26)
    (hW : rW.val < 7) (hW1 : rW1.val < 7) (hIb : rIb.val < 7) (hP : rP.val < 7) (hTmp : rTmp.val < 7)
    (hP_W : rP ≠ rW) (hP_W1 : rP ≠ rW1) (hP_Ib : rP ≠ rIb) (hP_Tmp : rP ≠ rTmp)
    (hTmp_W : rTmp ≠ rW) (hTmp_W1 : rTmp ≠ rW1) (hTmp_Ib : rTmp ≠ rIb)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 7 ρ) (hTmp0 : ρ rTmp = 0)
    (hW1eq : ρ rW1 = ρ rW + 1)
    (hIbm : ρ rIb + 5 * (ρ rW + 1) ≤ m)
    (hPm : ρ rP + euSize (ρ rW) ≤ m)
    (hIbP : Out (ρ rIb) (4 * (ρ rW + 1) + 1) (ρ rP) (euSize (ρ rW))) :
    Runs w (emitEuStepA rW rW1 rIb rP rTmp) ρ pos ρ pos
      ((ρ rW + 1) * ((ρ rW + 1) * (2880 * m + 520) + 5600 * m + 3000) + 4200 * m + 3000)
      (encodeQuantumGates (compile m
        ([AG.x (ρ rP)] ++
         geqG (ρ rIb + (ρ rW + 1)) (ρ rP) (ρ rW + 1) (ρ rP + (ρ rW + 1)) ++
         divG (ρ rIb) (ρ rIb + (ρ rW + 1)) (ρ rW) (ρ rW + 1) (eD (ρ rW) (ρ rP))))) := by
  have heu : euSize (ρ rW) = 4 * (ρ rW + 1) + 1 + divSize (ρ rW) (ρ rW + 1) +
      (ρ rW + 1) * stepSize (ρ rW + 1) + 4 * (ρ rW + 1) + 1 := rfl
  have heD : eD (ρ rW) (ρ rP) = ρ rP + 4 * (ρ rW + 1) + 1 := rfl
  have hgs : geqSize (ρ rW + 1) = 3 * (ρ rW + 1) + 1 := rfl
  have hz14 : ZeroFrom 14 ρ := fun i hi => hz i (by omega)
  unfold Out at hIbP
  have s1 := emitXOff_spec (m := m) (w := w) rP (by omega) 0 ρ pos hz14 (by omega)
  have s2 := emitGeqLin_spec (m := m) (w := w) rIb rP rW1 rP
    (by omega) (by omega) (by omega) (by omega) 1 0 0 0 1 0 ρ pos hz14
    (by omega) (by rw [hW1eq]; omega) (by rw [hW1eq]; omega) (by rw [hW1eq]; omega)
    (by rw [hW1eq]; unfold Out; omega) (by rw [hW1eq]; unfold Out; left; omega)
  rw [hW1eq] at s2
  have s3 := addCopies_spec (w := w) rIb rTmp 14 hTmp_Ib.symm
    (fin_ne_of_lt (Nat.lt_trans hIb (by decide))) (fin_ne_of_lt (Nat.lt_trans hTmp (by decide)))
    1 ρ pos (hz 14 (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ rTmp (ρ rTmp + 1 * ρ rIb) := ⟨_, rfl⟩; rw [← hρ1] at s3
  have s4 := addCopies_spec (w := w) rW1 rTmp 14 hTmp_W1.symm
    (fin_ne_of_lt (Nat.lt_trans hW1 (by decide))) (fin_ne_of_lt (Nat.lt_trans hTmp (by decide)))
    1 ρ1 pos (by simp only [hρ1]; rw [setR_other _ _ (Ne.symm (fin_ne_of_lt (Nat.lt_trans hTmp (by decide))))]; exact hz 14 (by decide))
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 rTmp (ρ1 rTmp + 1 * ρ1 rW1) := ⟨_, rfl⟩; rw [← hρ2] at s4
  have s5 := addCopies_spec (w := w) rW1 rP 14 hP_W1.symm
    (fin_ne_of_lt (Nat.lt_trans hW1 (by decide))) (fin_ne_of_lt (Nat.lt_trans hP (by decide)))
    4 ρ2 pos (by simp only [hρ2, hρ1]; rw [setR_other _ _ (Ne.symm (fin_ne_of_lt (Nat.lt_trans hTmp (by decide)))), setR_other _ _ (Ne.symm (fin_ne_of_lt (Nat.lt_trans hTmp (by decide))))]; exact hz 14 (by decide))
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 rP (ρ2 rP + 4 * ρ2 rW1) := ⟨_, rfl⟩; rw [← hρ3] at s5
  have s6 := runs_inc (w := w) rP ρ3 pos
  obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 rP (ρ3 rP + 1) := ⟨_, rfl⟩; rw [← hρ4] at s6
  have h1W1 : ρ1 rW1 = ρ rW + 1 := by simp [hρ1, setR_other _ _ hTmp_W1.symm, hW1eq]
  have h2W1 : ρ2 rW1 = ρ rW + 1 := by simp [hρ2, setR_other _ _ hTmp_W1.symm, h1W1]
  have h4W : ρ4 rW = ρ rW := by
    simp [hρ4, hρ3, hρ2, hρ1, setR_other _ _ hP_W.symm, setR_other _ _ hTmp_W.symm]
  have h4W1 : ρ4 rW1 = ρ rW + 1 := by
    simp [hρ4, hρ3, setR_other _ _ hP_W1.symm, h2W1]
  have h4Ib : ρ4 rIb = ρ rIb := by
    simp [hρ4, hρ3, hρ2, hρ1, setR_other _ _ hP_Ib.symm, setR_other _ _ hTmp_Ib.symm]
  have h4Tmp : ρ4 rTmp = ρ rIb + (ρ rW + 1) := by
    simp only [hρ4, hρ3, setR_other _ _ hP_Tmp.symm, hρ2, setR_same, h1W1]; simp only [hρ1, setR_same, hTmp0]; omega
  have h4P : ρ4 rP = eD (ρ rW) (ρ rP) := by
    simp only [hρ4, hρ3, setR_same, h2W1]; simp only [hρ2, hρ1, setR_other _ _ hP_Tmp, heD]
  have hz4 : ZeroFrom 7 ρ4 := fun i hi => by
    simp only [hρ4, hρ3, hρ2, hρ1]
    rw [setR_other _ _ (Ne.symm (fin_ne_of_lt (Nat.lt_of_lt_of_le hP hi))),
        setR_other _ _ (Ne.symm (fin_ne_of_lt (Nat.lt_of_lt_of_le hP hi))),
        setR_other _ _ (Ne.symm (fin_ne_of_lt (Nat.lt_of_lt_of_le hTmp hi))),
        setR_other _ _ (Ne.symm (fin_ne_of_lt (Nat.lt_of_lt_of_le hTmp hi)))]
    exact hz i hi
  have s7 := emitDivAt_spec (m := m) (w := w) rIb rTmp rW rW1 rP hIb hTmp hW hW1 hP ρ4 pos hz4
    (by rw [h4W1, h4W])
    (by rw [h4Ib, h4W]; omega)
    (by rw [h4Tmp, h4W]; omega)
    (by rw [h4P, h4W, heD]; omega)
    (by rw [h4Ib, h4W, h4P, heD]; unfold Out; omega)
    (by rw [h4Tmp, h4W, h4P, heD]; unfold Out; omega)
  rw [h4Ib, h4Tmp, h4W, h4P] at s7
  have s8 := RMEmitGcdFull.subCopies_spec (w := w) rW1 rP 14 hP_W1.symm
    (fin_ne_of_lt (Nat.lt_trans hW1 (by decide))) (fin_ne_of_lt (Nat.lt_trans hP (by decide)))
    4 ρ4 pos (hz4 14 (by decide))
  obtain ⟨ρ5, hρ5⟩ : ∃ x, x = setR ρ4 rP (ρ4 rP - 4 * ρ4 rW1) := ⟨_, rfl⟩; rw [← hρ5] at s8
  have s9 := runs_dec (w := w) rP ρ5 pos
  obtain ⟨ρ6, hρ6⟩ : ∃ x, x = setR ρ5 rP (ρ5 rP - 1) := ⟨_, rfl⟩; rw [← hρ6] at s9
  have h6Tmp : ρ6 rTmp = ρ rIb + (ρ rW + 1) := by
    simp [hρ6, hρ5, setR_other _ _ hP_Tmp.symm, h4Tmp]
  have s10 := zeroReg_spec (w := w) rTmp (ρ6 rTmp) ρ6 pos rfl
  have hfin : setR ρ6 rTmp 0 = ρ := by
    funext i; by_cases h1 : i = rTmp
    · subst h1; simp [setR_same, hTmp0]
    · rw [setR_other _ _ h1]
      by_cases h2 : i = rP
      · subst h2; simp only [hρ6, hρ5, setR_same, h4P, h4W1, heD]; omega
      · simp [hρ6, hρ5, hρ4, hρ3, hρ2, hρ1, setR_other _ _ h1, setR_other _ _ h2]
  rw [hfin] at s10
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5
    (runs_seq s6 (runs_seq s7 (runs_seq s8 (runs_seq s9 s10))))))))
  simp only [List.nil_append, List.append_nil, Nat.add_zero, Nat.one_mul, Nat.zero_mul] at hseq
  rw [h1W1, h2W1, h4W1, h6Tmp] at hseq
  have hout :
      encodeQuantumGates (compile m [AG.x (ρ rP)]) ++
      (encodeQuantumGates (compile m (geqG (ρ rIb + (ρ rW + 1)) (ρ rP) (ρ rW + 1) (ρ rP + (ρ rW + 1)))) ++
       encodeQuantumGates (compile m (divG (ρ rIb) (ρ rIb + (ρ rW + 1)) (ρ rW) (ρ rW + 1) (eD (ρ rW) (ρ rP))))) =
      encodeQuantumGates (compile m
        ([AG.x (ρ rP)] ++
         geqG (ρ rIb + (ρ rW + 1)) (ρ rP) (ρ rW + 1) (ρ rP + (ρ rW + 1)) ++
         divG (ρ rIb) (ρ rIb + (ρ rW + 1)) (ρ rW) (ρ rW + 1) (eD (ρ rW) (ρ rP)))) := by
    simp only [encodeQuantumGates_compile_append, List.append_assoc]
  rw [← hout]
  have hmul : (ρ rW + 1) * (2112 * m + 370) +
      (ρ rW + 1) * ((ρ rW + 1) * (2880 * m + 470) + 3100 * m + 1800) ≤
      (ρ rW + 1) * ((ρ rW + 1) * (2880 * m + 520) + 5600 * m + 3000) := by
    rw [← Nat.mul_add]
    refine Nat.mul_le_mul_left (ρ rW + 1) ?_
    have hsq : (ρ rW + 1) * (2880 * m + 470) ≤ (ρ rW + 1) * (2880 * m + 520) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  exact runs_mono (by omega) hseq

/-- Forward `euStepG` Stage B: `mulLoopG Nr n (Ib + 3*n) (Ib + 2*n) (divQ w (eD w p)) n (eM w p)`. -/
def emitEuStepBSetup (rW1 rIb rP : Fin 26) : Stmt 25 :=
  .seq (addCopies rW1 7 14 1)
  (.seq (addCopies rIb 8 14 1) (.seq (addCopies rW1 8 14 3)
  (.seq (addCopies rIb 9 14 1) (.seq (addCopies rW1 9 14 2)
  (.seq (addCopies rP 10 14 1) (.seq (addCopies rW1 10 14 5) (.seq (.inc 10)
  (.seq (addCopies rP 11 14 1) (.seq (addCopies rW1 11 14 6) (.seq (.inc 11)
  (.seq (addCopies rW1 13 14 1) (addMulLinLoop rW1 13 11 5 1))))))))))))

def emitEuStepB (rW1 rNr rIb rP : Fin 26) : Stmt 25 :=
  .seq (emitEuStepBSetup rW1 rIb rP) (.seq (emitMulLoopFwd rNr rW1) RMEmitGcdFull.zeroTier2)

private theorem emitEuStepB_setup_spec {m : Nat} {w : List OutSym} (rW1 rIb rP : Fin 26)
    (hW1 : rW1.val < 7) (hIb : rIb.val < 7) (hP : rP.val < 7)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 7 ρ)
    (hIbm : ρ rIb ≤ m) (hPm : ρ rP ≤ m) (hW1m : ρ rW1 ≤ m) :
    ∃ ρ', (∀ i : Fin 26, i.val < 7 → ρ' i = ρ i) ∧ ZeroFrom 14 ρ' ∧
      ρ' 7 = ρ rW1 ∧ ρ' 8 = ρ rIb + 3 * ρ rW1 ∧ ρ' 9 = ρ rIb + 2 * ρ rW1 ∧
      ρ' 10 = ρ rP + 5 * ρ rW1 + 1 ∧
      ρ' 11 = ρ rP + 6 * ρ rW1 + 1 + ρ rW1 * (5 * ρ rW1 + 1) ∧
      ρ' 12 = 0 ∧ ρ' 13 = 0 ∧
      Runs w (emitEuStepBSetup rW1 rIb rP)
        ρ pos ρ' pos (ρ rW1 * (80 * m + 70) + 400 * m + 300) [] := by
  have s1 := addCopies_spec (w := w) rW1 7 14 (fin_ne_of_lt hW1)
    (fin_ne_of_lt (Nat.lt_trans hW1 (by decide))) (by decide) 1 ρ pos (hz 14 (by decide))
  obtain ⟨r1, hr1⟩ : ∃ x, x = setR ρ 7 (ρ 7 + 1 * ρ rW1) := ⟨_, rfl⟩; rw [← hr1] at s1
  have s2 := addCopies_spec (w := w) rIb 8 14 (fin_ne_of_lt (Nat.lt_trans hIb (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hIb (by decide))) (by decide) 1 r1 pos
    (by simp [hr1, setR_other, hz 14 (by decide)])
  obtain ⟨r2, hr2⟩ : ∃ x, x = setR r1 8 (r1 8 + 1 * r1 rIb) := ⟨_, rfl⟩; rw [← hr2] at s2
  have s3 := addCopies_spec (w := w) rW1 8 14 (fin_ne_of_lt (Nat.lt_trans hW1 (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hW1 (by decide))) (by decide) 3 r2 pos
    (by simp [hr2, hr1, setR_other, hz 14 (by decide)])
  obtain ⟨r3, hr3⟩ : ∃ x, x = setR r2 8 (r2 8 + 3 * r2 rW1) := ⟨_, rfl⟩; rw [← hr3] at s3
  have s4 := addCopies_spec (w := w) rIb 9 14 (fin_ne_of_lt (Nat.lt_trans hIb (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hIb (by decide))) (by decide) 1 r3 pos
    (by simp [hr3, hr2, hr1, setR_other, hz 14 (by decide)])
  obtain ⟨r4, hr4⟩ : ∃ x, x = setR r3 9 (r3 9 + 1 * r3 rIb) := ⟨_, rfl⟩; rw [← hr4] at s4
  have s5 := addCopies_spec (w := w) rW1 9 14 (fin_ne_of_lt (Nat.lt_trans hW1 (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hW1 (by decide))) (by decide) 2 r4 pos
    (by simp [hr4, hr3, hr2, hr1, setR_other, hz 14 (by decide)])
  obtain ⟨r5, hr5⟩ : ∃ x, x = setR r4 9 (r4 9 + 2 * r4 rW1) := ⟨_, rfl⟩; rw [← hr5] at s5
  have s6 := addCopies_spec (w := w) rP 10 14 (fin_ne_of_lt (Nat.lt_trans hP (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hP (by decide))) (by decide) 1 r5 pos
    (by simp [hr5, hr4, hr3, hr2, hr1, setR_other, hz 14 (by decide)])
  obtain ⟨r6, hr6⟩ : ∃ x, x = setR r5 10 (r5 10 + 1 * r5 rP) := ⟨_, rfl⟩; rw [← hr6] at s6
  have s7 := addCopies_spec (w := w) rW1 10 14 (fin_ne_of_lt (Nat.lt_trans hW1 (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hW1 (by decide))) (by decide) 5 r6 pos
    (by simp [hr6, hr5, hr4, hr3, hr2, hr1, setR_other, hz 14 (by decide)])
  obtain ⟨r7, hr7⟩ : ∃ x, x = setR r6 10 (r6 10 + 5 * r6 rW1) := ⟨_, rfl⟩; rw [← hr7] at s7
  have s8 := runs_inc (w := w) (10 : Fin 26) r7 pos
  obtain ⟨r8, hr8⟩ : ∃ x, x = setR r7 10 (r7 10 + 1) := ⟨_, rfl⟩; rw [← hr8] at s8
  have s9 := addCopies_spec (w := w) rP 11 14 (fin_ne_of_lt (Nat.lt_trans hP (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hP (by decide))) (by decide) 1 r8 pos
    (by simp [hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, setR_other, hz 14 (by decide)])
  obtain ⟨r9, hr9⟩ : ∃ x, x = setR r8 11 (r8 11 + 1 * r8 rP) := ⟨_, rfl⟩; rw [← hr9] at s9
  have s10 := addCopies_spec (w := w) rW1 11 14 (fin_ne_of_lt (Nat.lt_trans hW1 (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hW1 (by decide))) (by decide) 6 r9 pos
    (by simp [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, setR_other, hz 14 (by decide)])
  obtain ⟨r10, hr10⟩ : ∃ x, x = setR r9 11 (r9 11 + 6 * r9 rW1) := ⟨_, rfl⟩; rw [← hr10] at s10
  have s11 := runs_inc (w := w) (11 : Fin 26) r10 pos
  obtain ⟨r11, hr11⟩ : ∃ x, x = setR r10 11 (r10 11 + 1) := ⟨_, rfl⟩; rw [← hr11] at s11
  have s12 := addCopies_spec (w := w) rW1 13 14 (fin_ne_of_lt (Nat.lt_trans hW1 (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hW1 (by decide))) (by decide) 1 r11 pos
    (by simp [hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, setR_other, hz 14 (by decide)])
  obtain ⟨r12, hr12⟩ : ∃ x, x = setR r11 13 (r11 13 + 1 * r11 rW1) := ⟨_, rfl⟩; rw [← hr12] at s12
  have h1Ib : r1 rIb = ρ rIb := by simp only [hr1, setR_lt7_7 _ _ rIb hIb]
  have h2W1 : r2 rW1 = ρ rW1 := by simp only [hr2, hr1, setR_lt7_8 _ _ rW1 hW1, setR_lt7_7 _ _ rW1 hW1]
  have h3Ib : r3 rIb = ρ rIb := by simp only [hr3, hr2, setR_lt7_8 _ _ rIb hIb, h1Ib]
  have h4W1 : r4 rW1 = ρ rW1 := by simp only [hr4, hr3, setR_lt7_9 _ _ rW1 hW1, setR_lt7_8 _ _ rW1 hW1, h2W1]
  have h5P : r5 rP = ρ rP := by
    simp only [hr5, hr4, hr3, hr2, hr1, setR_lt7_9 _ _ rP hP, setR_lt7_8 _ _ rP hP, setR_lt7_7 _ _ rP hP]
  have h6W1 : r6 rW1 = ρ rW1 := by simp only [hr6, hr5, setR_lt7_10 _ _ rW1 hW1, setR_lt7_9 _ _ rW1 hW1, h4W1]
  have h8P : r8 rP = ρ rP := by simp only [hr8, hr7, hr6, setR_lt7_10 _ _ rP hP, h5P]
  have h9W1 : r9 rW1 = ρ rW1 := by simp only [hr9, hr8, hr7, setR_lt7_11 _ _ rW1 hW1, setR_lt7_10 _ _ rW1 hW1, h6W1]
  have h11W1 : r11 rW1 = ρ rW1 := by simp only [hr11, hr10, setR_lt7_11 _ _ rW1 hW1, h9W1]
  have h12W1 : r12 rW1 = ρ rW1 := by simp only [hr12, setR_lt7_13 _ _ rW1 hW1, h11W1]
  have hz12 : ZeroFrom 14 r12 := fun i hi => by
    simp only [hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1,
      setR_ge14_13 _ _ i hi, setR_ge14_11 _ _ i hi, setR_ge14_10 _ _ i hi,
      setR_ge14_9 _ _ i hi, setR_ge14_8 _ _ i hi, setR_ge14_7 _ _ i hi]
    exact hz i (by omega)
  have h12_13 : r12 13 = ρ rW1 := by
    simp only [hr12, setR_same, h11W1]
    simp [hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, setR_other, hz 13 (by decide)]
  have h12_11 : r12 11 = ρ rP + 6 * ρ rW1 + 1 := by
    simp only [hr12, setR_other _ _ (by decide : (11 : Fin 26) ≠ 13), hr11, hr10, setR_same, h9W1]
    simp only [hr9, setR_same, h8P]
    simp only [hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, setR_other _ _ (by decide : (11 : Fin 26) ≠ 10),
      setR_other _ _ (by decide : (11 : Fin 26) ≠ 9), setR_other _ _ (by decide : (11 : Fin 26) ≠ 8),
      setR_other _ _ (by decide : (11 : Fin 26) ≠ 7), hz 11 (by decide)]; omega
  have s13 := addMulLinLoop_spec (m := m) (w := w) rW1 13 11 hW1 (by decide) (by decide) (by decide)
    5 1 (ρ rW1) (ρ rP + 6 * ρ rW1 + 1) r12 pos hz12 h12_13 h12_11 (by rw [h12W1]; exact hW1m)
  rw [h12W1] at s13
  obtain ⟨r13, hr13⟩ : ∃ x, x = setR (setR r12 11 (ρ rP + 6 * ρ rW1 + 1 + ρ rW1 * (5 * ρ rW1 + 1))) 13 0 := ⟨_, rfl⟩
  rw [← hr13] at s13
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6
    (runs_seq s7 (runs_seq s8 (runs_seq s9 (runs_seq s10 (runs_seq s11 (runs_seq s12 s13)))))))))))
  simp only [List.append_nil] at hseq
  rw [h1Ib, h2W1, h3Ib, h4W1, h5P, h6W1, h8P, h9W1, h11W1] at hseq
  refine ⟨r13,
    fun i hi => by
      simp only [hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1,
        setR_lt7_13 _ _ i hi, setR_lt7_11 _ _ i hi, setR_lt7_10 _ _ i hi,
        setR_lt7_9 _ _ i hi, setR_lt7_8 _ _ i hi, setR_lt7_7 _ _ i hi],
    fun i hi => by
      simp only [hr13, setR_ge14_13 _ _ i hi, setR_ge14_11 _ _ i hi]; exact hz12 i hi,
    by
      simp only [hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2,
        setR_other _ _ (by decide : (7 : Fin 26) ≠ 13), setR_other _ _ (by decide : (7 : Fin 26) ≠ 11),
        setR_other _ _ (by decide : (7 : Fin 26) ≠ 10), setR_other _ _ (by decide : (7 : Fin 26) ≠ 9),
        setR_other _ _ (by decide : (7 : Fin 26) ≠ 8)]
      simp [hr1, setR_same, hz 7 (by decide)],
    by
      simp only [hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4,
        setR_other _ _ (by decide : (8 : Fin 26) ≠ 13), setR_other _ _ (by decide : (8 : Fin 26) ≠ 11),
        setR_other _ _ (by decide : (8 : Fin 26) ≠ 10), setR_other _ _ (by decide : (8 : Fin 26) ≠ 9)]
      simp only [hr3, setR_same, h2W1]; simp only [hr2, setR_same, h1Ib]
      simp [hr1, setR_other, hz 8 (by decide)],
    by
      simp only [hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6,
        setR_other _ _ (by decide : (9 : Fin 26) ≠ 13), setR_other _ _ (by decide : (9 : Fin 26) ≠ 11),
        setR_other _ _ (by decide : (9 : Fin 26) ≠ 10)]
      simp only [hr5, setR_same, h4W1]; simp only [hr4, setR_same, h3Ib]
      simp [hr3, hr2, hr1, setR_other, hz 9 (by decide)],
    by
      simp only [hr13, hr12, hr11, hr10, hr9,
        setR_other _ _ (by decide : (10 : Fin 26) ≠ 13), setR_other _ _ (by decide : (10 : Fin 26) ≠ 11)]
      simp only [hr8, hr7, setR_same, h6W1]; simp only [hr6, setR_same, h5P]
      simp [hr5, hr4, hr3, hr2, hr1, setR_other, hz 10 (by decide)],
    by simp [hr13, setR_other, setR_same],
    by
      simp only [hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1,
        setR_other _ _ (by decide : (12 : Fin 26) ≠ 13), setR_other _ _ (by decide : (12 : Fin 26) ≠ 11),
        setR_other _ _ (by decide : (12 : Fin 26) ≠ 10), setR_other _ _ (by decide : (12 : Fin 26) ≠ 9),
        setR_other _ _ (by decide : (12 : Fin 26) ≠ 8), setR_other _ _ (by decide : (12 : Fin 26) ≠ 7),
        hz 12 (by decide)],
    by simp [hr13, setR_same],
    runs_mono (by
      have hm : ρ rW1 * (5 * (16 * m + 10) + 1 + 10) ≤ ρ rW1 * (80 * m + 70) :=
        Nat.mul_le_mul_left _ (by omega)
      omega) hseq⟩

theorem emitEuStepB_spec {m : Nat} {w : List OutSym} (rW rW1 rNr rIb rP : Fin 26)
    (hW1 : rW1.val < 7) (hNr : rNr.val < 7) (hIb : rIb.val < 7) (hP : rP.val < 7)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 7 ρ) (hW1eq : ρ rW1 = ρ rW + 1)
    (hIbm : ρ rIb + 5 * (ρ rW + 1) ≤ m) (hNrm : ρ rNr + (ρ rW + 1) ≤ m)
    (hPm : ρ rP + euSize (ρ rW) ≤ m)
    (hIbP : Out (ρ rIb) (4 * (ρ rW + 1) + 1) (ρ rP) (euSize (ρ rW)))
    (hNrP : Out (ρ rNr) (ρ rW + 1) (ρ rP) (euSize (ρ rW))) :
    Runs w (emitEuStepB rW1 rNr rIb rP) ρ pos ρ pos
      ((ρ rW + 1) * ((ρ rW + 1) * (9312 * m + 1556) + 7200 * m + 4100) + 500 * m + 350)
      (encodeQuantumGates (compile m
        (mulLoopG (ρ rNr) (ρ rW + 1) (ρ rIb + 3 * (ρ rW + 1)) (ρ rIb + 2 * (ρ rW + 1))
          (divQ (ρ rW) (eD (ρ rW) (ρ rP))) (ρ rW + 1) (eM (ρ rW) (ρ rP))))) := by
  have heu : euSize (ρ rW) = 4 * (ρ rW + 1) + 1 + divSize (ρ rW) (ρ rW + 1) +
      (ρ rW + 1) * stepSize (ρ rW + 1) + 4 * (ρ rW + 1) + 1 := rfl
  have heD : eD (ρ rW) (ρ rP) = ρ rP + 4 * (ρ rW + 1) + 1 := rfl
  have heM : eM (ρ rW) (ρ rP) = ρ rP + 6 * (ρ rW + 1) + 1 + (ρ rW + 1) * (5 * (ρ rW + 1) + 1) := by
    unfold eM eD divSize divStepSize; omega
  have hdivQ : divQ (ρ rW) (eD (ρ rW) (ρ rP)) = ρ rP + 5 * (ρ rW + 1) + 1 := by
    unfold divQ eD; omega
  unfold Out at hIbP hNrP
  have hset := emitEuStepB_setup_spec (m := m) (w := w) rW1 rIb rP hW1 hIb hP ρ pos hz
    (by omega) (by omega) (by rw [hW1eq]; omega)
  obtain ⟨ρ1, hlo1, hz1, h1_7, h1_8, h1_9, h1_10, h1_11, h1_12, h1_13, hrunSet⟩ := hset
  rw [hW1eq] at h1_7 h1_8 h1_9 h1_10 h1_11 hrunSet
  have hloop := emitMulLoopFwd_spec (m := m) (w := w) rNr rW1 hNr hW1
    (ρ rW + 1) (ρ rIb + 3 * (ρ rW + 1)) (ρ rIb + 2 * (ρ rW + 1))
    (ρ rP + 5 * (ρ rW + 1) + 1) (eM (ρ rW) (ρ rP)) ρ1 pos hz1
    (by rw [hlo1 rW1 hW1, hW1eq]; omega)
    h1_7 h1_8 h1_9 h1_10 (by rw [h1_11, heM]) h1_12
    (by rw [hlo1 rW1 hW1, hW1eq]; omega)
    (by rw [hlo1 rW1 hW1, hW1eq]; omega)
    (by omega)
    (by rw [hlo1 rNr hNr, hlo1 rW1 hW1, hW1eq]; exact hNrm)
    (by rw [hlo1 rW1 hW1, hW1eq]; unfold eM eD at *; omega)
    (by rw [hlo1 rW1 hW1, hW1eq]; unfold Out eM eD; omega)
    (by rw [hlo1 rW1 hW1, hW1eq]; unfold Out eM eD; omega)
    (by rw [hlo1 rNr hNr, hlo1 rW1 hW1, hW1eq]; unfold Out eM eD; omega)
    (by rw [hlo1 rW1 hW1, hW1eq]; left; unfold eM eD divSize divStepSize; omega)
  have hlo1Nr := hlo1 rNr hNr; have hlo1W1 := hlo1 rW1 hW1
  rw [hlo1Nr, hlo1W1, hW1eq] at hloop
  obtain ⟨ρ2, hlo2, hz2, h2_7, h2_8, h2_9, h2_10, h2_11, h2_12, h2_13, hrunLoop⟩ := hloop
  have hlo2' : ∀ i : Fin 26, i.val < 7 → ρ2 i = ρ i := fun i hi => by rw [hlo2 i hi, hlo1 i hi]
  have hzt := RMEmitGcdFull.zeroTier2_spec (w := w) ρ ρ2 pos m hz hlo2' hz2 (fun i hi1 hi2 => by
    rcases i with ⟨v, hv⟩; dsimp only at hi1 hi2
    have : v = 7 ∨ v = 8 ∨ v = 9 ∨ v = 10 ∨ v = 11 ∨ v = 12 ∨ v = 13 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change ρ2 7 ≤ m; omega
    · exact h2_8
    · exact h2_9
    · change ρ2 10 ≤ m; rw [h2_10]; omega
    · change ρ2 11 ≤ m; rw [h2_11]; unfold eM eD at *; omega
    · change ρ2 12 ≤ m; omega
    · change ρ2 13 ≤ m; rw [h2_13, h1_13]; omega)
  have hseq := runs_seq hrunSet (runs_seq hrunLoop hzt)
  simp only [List.nil_append, List.append_nil] at hseq
  rw [← hdivQ] at hseq
  have hmul : (ρ rW + 1) * (80 * m + 70) + (ρ rW + 1) * ((ρ rW + 1) * (9312 * m + 1556) + 7100 * m + 4000) ≤
      (ρ rW + 1) * ((ρ rW + 1) * (9312 * m + 1556) + 7200 * m + 4100) := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left (ρ rW + 1) (by omega)
  exact runs_mono (by omega) hseq


/-- Load `7 = divR w (w+1) (eD w p)` into zeroed reg `7`, preserving `0..6` and `8..12`. -/
def loadEuDivR (rW rW1 rP : Fin 26) : Stmt 25 :=
  .seq (addCopies rP 7 14 1)
  (.seq (addCopies rW1 7 14 10)
  (.seq (incN 7 2)
  (.seq (addCopies rW 13 14 1)
        (addMulLinLoop rW1 13 7 5 1))))

private theorem loadEuDivR_spec {m : Nat} {w : List OutSym} (rW rW1 rP : Fin 26)
    (hW : rW.val < 7) (hW1 : rW1.val < 7) (hP : rP.val < 7)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 7 ρ) (hW1eq : ρ rW1 = ρ rW + 1)
    (hPm : ρ rP + euSize (ρ rW) ≤ m) :
    ∃ r5, (∀ i : Fin 26, i.val < 7 → r5 i = ρ i) ∧ ZeroFrom 14 r5 ∧
      r5 7 = divR (ρ rW) (ρ rW + 1) (eD (ρ rW) (ρ rP)) ∧
      r5 8 = 0 ∧ r5 9 = 0 ∧ r5 10 = 0 ∧ r5 11 = 0 ∧ r5 12 = 0 ∧ r5 13 = 0 ∧
      Runs w (loadEuDivR rW rW1 rP) ρ pos r5 pos ((ρ rW + 1) * (90 * m + 70) + 200 * m + 150) [] := by
  have heu : euSize (ρ rW) = 4 * (ρ rW + 1) + 1 + divSize (ρ rW) (ρ rW + 1) +
      (ρ rW + 1) * stepSize (ρ rW + 1) + 4 * (ρ rW + 1) + 1 := rfl
  have hdivR : divR (ρ rW) (ρ rW + 1) (eD (ρ rW) (ρ rP)) =
      ρ rP + 10 * (ρ rW + 1) + 2 + ρ rW * (5 * (ρ rW + 1) + 1) := by
    rw [divR_eq_succ]; unfold eD divStepSize; omega
  have s1 := addCopies_spec (w := w) rP 7 14 (fin_ne_of_lt hP)
    (fin_ne_of_lt (Nat.lt_trans hP (by decide))) (by decide) 1 ρ pos (hz 14 (by decide))
  obtain ⟨r1, hr1⟩ : ∃ x, x = setR ρ 7 (ρ 7 + 1 * ρ rP) := ⟨_, rfl⟩; rw [← hr1] at s1
  have s2 := addCopies_spec (w := w) rW1 7 14 (fin_ne_of_lt hW1)
    (fin_ne_of_lt (Nat.lt_trans hW1 (by decide))) (by decide) 10 r1 pos
    (by simp [hr1, setR_other, hz 14 (by decide)])
  obtain ⟨r2, hr2⟩ : ∃ x, x = setR r1 7 (r1 7 + 10 * r1 rW1) := ⟨_, rfl⟩; rw [← hr2] at s2
  have s3 := incN_spec (w := w) (7 : Fin 26) 2 r2 pos
  obtain ⟨r3, hr3⟩ : ∃ x, x = setR r2 7 (r2 7 + 2) := ⟨_, rfl⟩; rw [← hr3] at s3
  have s4 := addCopies_spec (w := w) rW 13 14 (fin_ne_of_lt (Nat.lt_trans hW (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hW (by decide))) (by decide) 1 r3 pos
    (by simp [hr3, hr2, hr1, setR_other, hz 14 (by decide)])
  obtain ⟨r4, hr4⟩ : ∃ x, x = setR r3 13 (r3 13 + 1 * r3 rW) := ⟨_, rfl⟩; rw [← hr4] at s4
  have h1W1 : r1 rW1 = ρ rW + 1 := by simp only [hr1, setR_lt7_7 _ _ rW1 hW1, hW1eq]
  have h3W : r3 rW = ρ rW := by simp only [hr3, hr2, hr1, setR_lt7_7 _ _ rW hW]
  have h4W1 : r4 rW1 = ρ rW + 1 := by
    simp only [hr4, hr3, hr2, setR_lt7_13 _ _ rW1 hW1, setR_lt7_7 _ _ rW1 hW1, h1W1]
  have hz4 : ZeroFrom 14 r4 := fun i hi => by
    simp only [hr4, hr3, hr2, hr1, setR_ge14_13 _ _ i hi, setR_ge14_7 _ _ i hi]; exact hz i (by omega)
  have h4_13 : r4 13 = ρ rW := by
    simp only [hr4, setR_same, h3W]; simp [hr3, hr2, hr1, setR_other, hz 13 (by decide)]
  have h4_7 : r4 7 = ρ rP + 10 * (ρ rW + 1) + 2 := by
    simp only [hr4, setR_other _ _ (by decide : (7 : Fin 26) ≠ 13), hr3, hr2, setR_same, h1W1]
    simp [hr1, setR_same, hz 7 (by decide)]
  have s5 := addMulLinLoop_spec (m := m) (w := w) rW1 13 7 hW1 (by decide) (by decide) (by decide)
    5 1 (ρ rW) (ρ rP + 10 * (ρ rW + 1) + 2) r4 pos hz4 h4_13 h4_7 (by rw [h4W1]; omega)
  rw [h4W1] at s5
  obtain ⟨r5, hr5⟩ : ∃ x, x = setR (setR r4 7 (ρ rP + 10 * (ρ rW + 1) + 2 + ρ rW * (5 * (ρ rW + 1) + 1))) 13 0 := ⟨_, rfl⟩
  rw [← hr5] at s5
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 s5)))
  simp only [List.append_nil] at hseq
  rw [h1W1, h3W] at hseq
  have hm1 : ρ rW * (5 * (16 * m + 10) + 1 + 10) ≤ (ρ rW + 1) * (90 * m + 70) :=
    Nat.mul_le_mul (by omega) (by omega)
  refine ⟨r5,
    fun i hi => by simp only [hr5, hr4, hr3, hr2, hr1, setR_lt7_13 _ _ i hi, setR_lt7_7 _ _ i hi],
    fun i hi => by simp only [hr5, setR_ge14_13 _ _ i hi, setR_ge14_7 _ _ i hi]; exact hz4 i hi,
    by simp [hr5, setR_other, setR_same, hdivR],
    by simp [hr5, hr4, hr3, hr2, hr1, setR_other, hz 8 (by decide)],
    by simp [hr5, hr4, hr3, hr2, hr1, setR_other, hz 9 (by decide)],
    by simp [hr5, hr4, hr3, hr2, hr1, setR_other, hz 10 (by decide)],
    by simp [hr5, hr4, hr3, hr2, hr1, setR_other, hz 11 (by decide)],
    by simp [hr5, hr4, hr3, hr2, hr1, setR_other, hz 12 (by decide)],
    by simp [hr5, setR_same],
    runs_mono (by omega) hseq⟩

/-- Load `8 = mulRes (w+1) _ (w+1) (eM w p)` into zeroed reg `8`, preserving `0..7` and `9..12`. -/
def loadEuMulRes (rW rW1 rP : Fin 26) : Stmt 25 :=
  .seq (addCopies rP 8 14 1)
  (.seq (addCopies rW1 8 14 12)
  (.seq (incN 8 3)
  (.seq (addCopies rW1 13 14 1)
  (.seq (addMulLinLoop rW1 13 8 5 1)
  (.seq (addCopies rW 13 14 1)
        (addMulLinLoop rW1 13 8 13 4))))))

private theorem loadEuMulRes_spec {m : Nat} {w : List OutSym} (rW rW1 rP : Fin 26)
    (hW : rW.val < 7) (hW1 : rW1.val < 7) (hP : rP.val < 7)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ)
    (h8 : ρ 8 = 0) (h13 : ρ 13 = 0) (hW1eq : ρ rW1 = ρ rW + 1)
    (hPm : ρ rP + euSize (ρ rW) ≤ m) :
    ∃ r7, (∀ i : Fin 26, i.val < 7 → r7 i = ρ i) ∧ ZeroFrom 14 r7 ∧
      r7 7 = ρ 7 ∧ r7 8 = mulRes (ρ rW + 1) (ρ rP) (ρ rW + 1) (eM (ρ rW) (ρ rP)) ∧
      r7 9 = ρ 9 ∧ r7 10 = ρ 10 ∧ r7 11 = ρ 11 ∧ r7 12 = ρ 12 ∧ r7 13 = 0 ∧
      Runs w (loadEuMulRes rW rW1 rP) ρ pos r7 pos ((ρ rW + 1) * (310 * m + 230) + 250 * m + 180) [] := by
  have heu : euSize (ρ rW) = 4 * (ρ rW + 1) + 1 + divSize (ρ rW) (ρ rW + 1) +
      (ρ rW + 1) * stepSize (ρ rW + 1) + 4 * (ρ rW + 1) + 1 := rfl
  have heM : eM (ρ rW) (ρ rP) = ρ rP + 6 * (ρ rW + 1) + 1 + (ρ rW + 1) * (5 * (ρ rW + 1) + 1) := by
    unfold eM eD divSize divStepSize; omega
  have hst : stepSize (ρ rW + 1) = 13 * (ρ rW + 1) + 4 := by unfold stepSize modaddSize; omega
  have hmulRes : mulRes (ρ rW + 1) (ρ rP) (ρ rW + 1) (eM (ρ rW) (ρ rP)) =
      ρ rP + 12 * (ρ rW + 1) + 3 + (ρ rW + 1) * (5 * (ρ rW + 1) + 1) +
      ρ rW * (13 * (ρ rW + 1) + 4) := by
    rw [mulRes_eq_succ, heM, hst]; omega
  have s1 := addCopies_spec (w := w) rP 8 14 (fin_ne_of_lt (Nat.lt_trans hP (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hP (by decide))) (by decide) 1 ρ pos (hz 14 (by decide))
  obtain ⟨r1, hr1⟩ : ∃ x, x = setR ρ 8 (ρ 8 + 1 * ρ rP) := ⟨_, rfl⟩; rw [← hr1] at s1
  have s2 := addCopies_spec (w := w) rW1 8 14 (fin_ne_of_lt (Nat.lt_trans hW1 (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hW1 (by decide))) (by decide) 12 r1 pos
    (by simp [hr1, setR_other, hz 14 (by decide)])
  obtain ⟨r2, hr2⟩ : ∃ x, x = setR r1 8 (r1 8 + 12 * r1 rW1) := ⟨_, rfl⟩; rw [← hr2] at s2
  have s3 := incN_spec (w := w) (8 : Fin 26) 3 r2 pos
  obtain ⟨r3, hr3⟩ : ∃ x, x = setR r2 8 (r2 8 + 3) := ⟨_, rfl⟩; rw [← hr3] at s3
  have s4 := addCopies_spec (w := w) rW1 13 14 (fin_ne_of_lt (Nat.lt_trans hW1 (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hW1 (by decide))) (by decide) 1 r3 pos
    (by simp [hr3, hr2, hr1, setR_other, hz 14 (by decide)])
  obtain ⟨r4, hr4⟩ : ∃ x, x = setR r3 13 (r3 13 + 1 * r3 rW1) := ⟨_, rfl⟩; rw [← hr4] at s4
  have h1W1 : r1 rW1 = ρ rW + 1 := by simp only [hr1, setR_lt7_8 _ _ rW1 hW1, hW1eq]
  have h3W1 : r3 rW1 = ρ rW + 1 := by simp only [hr3, hr2, setR_lt7_8 _ _ rW1 hW1, h1W1]
  have h4W1 : r4 rW1 = ρ rW + 1 := by simp only [hr4, setR_lt7_13 _ _ rW1 hW1, h3W1]
  have hz4 : ZeroFrom 14 r4 := fun i hi => by
    simp only [hr4, hr3, hr2, hr1, setR_ge14_13 _ _ i hi, setR_ge14_8 _ _ i hi]; exact hz i hi
  have h4_13 : r4 13 = ρ rW + 1 := by
    simp only [hr4, setR_same, h3W1]; simp [hr3, hr2, hr1, setR_other, h13]
  have h4_8 : r4 8 = ρ rP + 12 * (ρ rW + 1) + 3 := by
    simp only [hr4, setR_other _ _ (by decide : (8 : Fin 26) ≠ 13), hr3, hr2, setR_same, h1W1]
    simp [hr1, setR_same, h8]
  have s5 := addMulLinLoop_spec (m := m) (w := w) rW1 13 8 hW1 (by decide) (by decide) (by decide)
    5 1 (ρ rW + 1) (ρ rP + 12 * (ρ rW + 1) + 3) r4 pos hz4 h4_13 h4_8 (by rw [h4W1]; omega)
  rw [h4W1] at s5
  obtain ⟨r5, hr5⟩ : ∃ x, x = setR (setR r4 8 (ρ rP + 12 * (ρ rW + 1) + 3 + (ρ rW + 1) * (5 * (ρ rW + 1) + 1))) 13 0 := ⟨_, rfl⟩
  rw [← hr5] at s5
  have hz5 : ZeroFrom 14 r5 := fun i hi => by
    simp only [hr5, setR_ge14_13 _ _ i hi, setR_ge14_8 _ _ i hi]; exact hz4 i hi
  have s6 := addCopies_spec (w := w) rW 13 14 (fin_ne_of_lt (Nat.lt_trans hW (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hW (by decide))) (by decide) 1 r5 pos (hz5 14 (by decide))
  obtain ⟨r6, hr6⟩ : ∃ x, x = setR r5 13 (r5 13 + 1 * r5 rW) := ⟨_, rfl⟩; rw [← hr6] at s6
  have h5W : r5 rW = ρ rW := by
    simp only [hr5, hr4, hr3, hr2, hr1, setR_lt7_13 _ _ rW hW, setR_lt7_8 _ _ rW hW]
  have h6W1 : r6 rW1 = ρ rW + 1 := by
    simp only [hr6, hr5, setR_lt7_13 _ _ rW1 hW1, setR_lt7_8 _ _ rW1 hW1, h4W1]
  have hz6 : ZeroFrom 14 r6 := fun i hi => by simp only [hr6, setR_ge14_13 _ _ i hi]; exact hz5 i hi
  have h6_13 : r6 13 = ρ rW := by simp only [hr6, setR_same, h5W]; simp [hr5, setR_same]
  have h6_8 : r6 8 = ρ rP + 12 * (ρ rW + 1) + 3 + (ρ rW + 1) * (5 * (ρ rW + 1) + 1) := by
    simp [hr6, hr5, setR_other, setR_same]
  have s7 := addMulLinLoop_spec (m := m) (w := w) rW1 13 8 hW1 (by decide) (by decide) (by decide)
    13 4 (ρ rW) (ρ rP + 12 * (ρ rW + 1) + 3 + (ρ rW + 1) * (5 * (ρ rW + 1) + 1)) r6 pos hz6
    h6_13 h6_8 (by rw [h6W1]; omega)
  rw [h6W1] at s7
  obtain ⟨r7, hr7⟩ : ∃ x, x = setR (setR r6 8
      (ρ rP + 12 * (ρ rW + 1) + 3 + (ρ rW + 1) * (5 * (ρ rW + 1) + 1) + ρ rW * (13 * (ρ rW + 1) + 4))) 13 0 := ⟨_, rfl⟩
  rw [← hr7] at s7
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6 s7)))))
  simp only [List.append_nil] at hseq
  rw [h1W1, h3W1, h5W] at hseq
  have hm2 : (ρ rW + 1) * (5 * (16 * m + 10) + 1 + 10) ≤ (ρ rW + 1) * (90 * m + 70) :=
    Nat.mul_le_mul_left _ (by omega)
  have hm3 : ρ rW * (13 * (16 * m + 10) + 4 + 10) ≤ (ρ rW + 1) * (220 * m + 160) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hsum : (ρ rW + 1) * (90 * m + 70) + (ρ rW + 1) * (220 * m + 160) = (ρ rW + 1) * (310 * m + 230) := by
    rw [← Nat.mul_add]; exact congrArg ((ρ rW + 1) * ·) (by omega)
  refine ⟨r7,
    fun i hi => by simp only [hr7, hr6, hr5, hr4, hr3, hr2, hr1, setR_lt7_13 _ _ i hi, setR_lt7_8 _ _ i hi],
    fun i hi => by simp only [hr7, setR_ge14_13 _ _ i hi, setR_ge14_8 _ _ i hi]; exact hz6 i hi,
    by simp [hr7, hr6, hr5, hr4, hr3, hr2, hr1, setR_other],
    by simp [hr7, setR_other, setR_same, hmulRes],
    by simp [hr7, hr6, hr5, hr4, hr3, hr2, hr1, setR_other],
    by simp [hr7, hr6, hr5, hr4, hr3, hr2, hr1, setR_other],
    by simp [hr7, hr6, hr5, hr4, hr3, hr2, hr1, setR_other],
    by simp [hr7, hr6, hr5, hr4, hr3, hr2, hr1, setR_other],
    by simp [hr7, setR_same],
    runs_mono (by omega) hseq⟩

/-- Load `9 = eS w p = ρ 8 + 7 * (ρ rW + 1) + 2` into zeroed reg `9`. -/
def loadEuES (rW1 : Fin 26) : Stmt 25 :=
  .seq (addCopies 8 9 14 1) (.seq (addCopies rW1 9 14 7) (incN 9 2))

private theorem loadEuES_spec {m : Nat} {w : List OutSym} (rW rW1 rP : Fin 26)
    (hW1 : rW1.val < 7) (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ)
    (h8 : ρ 8 = mulRes (ρ rW + 1) (ρ rP) (ρ rW + 1) (eM (ρ rW) (ρ rP)))
    (h9 : ρ 9 = 0) (hW1eq : ρ rW1 = ρ rW + 1) (hPm : ρ rP + euSize (ρ rW) ≤ m) :
    ∃ r3, (∀ i : Fin 26, i.val < 7 → r3 i = ρ i) ∧ ZeroFrom 14 r3 ∧
      r3 7 = ρ 7 ∧ r3 8 = ρ 8 ∧ r3 9 = eS (ρ rW) (ρ rP) ∧
      r3 10 = ρ 10 ∧ r3 11 = ρ 11 ∧ r3 12 = ρ 12 ∧ r3 13 = ρ 13 ∧
      Runs w (loadEuES rW1) ρ pos r3 pos (150 * m + 100) [] := by
  have heu : euSize (ρ rW) = 4 * (ρ rW + 1) + 1 + divSize (ρ rW) (ρ rW + 1) +
      (ρ rW + 1) * stepSize (ρ rW + 1) + 4 * (ρ rW + 1) + 1 := rfl
  have hst : stepSize (ρ rW + 1) = 13 * (ρ rW + 1) + 4 := by unfold stepSize modaddSize; omega
  have heS : eS (ρ rW) (ρ rP) = mulRes (ρ rW + 1) (ρ rP) (ρ rW + 1) (eM (ρ rW) (ρ rP)) +
      7 * (ρ rW + 1) + 2 := by
    have hmul1 : (ρ rW + 1) * (13 * (ρ rW + 1) + 4) = ρ rW * (13 * (ρ rW + 1) + 4) + (13 * (ρ rW + 1) + 4) := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [mulRes_eq_succ]; unfold eS; rw [hst, hmul1]; omega
  have h8m : ρ 8 ≤ m := by
    have : eS (ρ rW) (ρ rP) ≤ m := by unfold eS eM eD at *; omega
    omega
  have s1 := addCopies_spec (w := w) 8 9 14 (by decide) (by decide) (by decide) 1 ρ pos (hz 14 (by decide))
  obtain ⟨r1, hr1⟩ : ∃ x, x = setR ρ 9 (ρ 9 + 1 * ρ 8) := ⟨_, rfl⟩; rw [← hr1] at s1
  have s2 := addCopies_spec (w := w) rW1 9 14 (fin_ne_of_lt (Nat.lt_trans hW1 (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hW1 (by decide))) (by decide) 7 r1 pos
    (by simp [hr1, setR_other, hz 14 (by decide)])
  obtain ⟨r2, hr2⟩ : ∃ x, x = setR r1 9 (r1 9 + 7 * r1 rW1) := ⟨_, rfl⟩; rw [← hr2] at s2
  have s3 := incN_spec (w := w) (9 : Fin 26) 2 r2 pos
  obtain ⟨r3, hr3⟩ : ∃ x, x = setR r2 9 (r2 9 + 2) := ⟨_, rfl⟩; rw [← hr3] at s3
  have h1W1 : r1 rW1 = ρ rW + 1 := by simp only [hr1, setR_lt7_9 _ _ rW1 hW1, hW1eq]
  have hseq := runs_seq s1 (runs_seq s2 s3)
  simp only [List.append_nil] at hseq
  rw [h1W1] at hseq
  refine ⟨r3,
    fun i hi => by simp only [hr3, hr2, hr1, setR_lt7_9 _ _ i hi],
    fun i hi => by simp only [hr3, hr2, hr1, setR_ge14_9 _ _ i hi]; exact hz i hi,
    by simp [hr3, hr2, hr1, setR_other],
    by simp [hr3, hr2, hr1, setR_other],
    by simp only [hr3, hr2, setR_same, h1W1]; simp only [hr1, setR_same, h9, h8, heS]; omega,
    by simp [hr3, hr2, hr1, setR_other],
    by simp [hr3, hr2, hr1, setR_other],
    by simp [hr3, hr2, hr1, setR_other],
    by simp [hr3, hr2, hr1, setR_other],
    runs_mono (by omega) hseq⟩

/-- Load `7 = divR w (w+1) (eD w p)`, `8 = mulRes (w+1) _ (w+1) (eM w p)`, `9 = eS w p` into Tier 2. -/
def emitEuStepCSetup (rW rW1 rP : Fin 26) : Stmt 25 :=
  .seq (loadEuDivR rW rW1 rP) (.seq (loadEuMulRes rW rW1 rP) (loadEuES rW1))

private theorem emitEuStepCSetup_spec {m : Nat} {w : List OutSym} (rW rW1 rP : Fin 26)
    (hW : rW.val < 7) (hW1 : rW1.val < 7) (hP : rP.val < 7)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 7 ρ) (hW1eq : ρ rW1 = ρ rW + 1)
    (hPm : ρ rP + euSize (ρ rW) ≤ m) :
    ∃ ρ', (∀ i : Fin 26, i.val < 7 → ρ' i = ρ i) ∧ ZeroFrom 14 ρ' ∧
      ρ' 7 = divR (ρ rW) (ρ rW + 1) (eD (ρ rW) (ρ rP)) ∧
      ρ' 8 = mulRes (ρ rW + 1) (ρ rP) (ρ rW + 1) (eM (ρ rW) (ρ rP)) ∧
      ρ' 9 = eS (ρ rW) (ρ rP) ∧
      ρ' 10 = 0 ∧ ρ' 11 = 0 ∧ ρ' 12 = 0 ∧ ρ' 13 = 0 ∧
      Runs w (emitEuStepCSetup rW rW1 rP) ρ pos ρ' pos
        ((ρ rW + 1) * (400 * m + 300) + 600 * m + 430) [] := by
  have h1 := loadEuDivR_spec (m := m) (w := w) rW rW1 rP hW hW1 hP ρ pos hz hW1eq hPm
  obtain ⟨r1, hlo1, hz1, h1_7, h1_8, h1_9, h1_10, h1_11, h1_12, h1_13, hrun1⟩ := h1
  have h2 := loadEuMulRes_spec (m := m) (w := w) rW rW1 rP hW hW1 hP r1 pos hz1 h1_8 h1_13
    (by rw [hlo1 rW1 hW1, hlo1 rW hW]; exact hW1eq) (by rw [hlo1 rP hP, hlo1 rW hW]; exact hPm)
  have hlo1W := hlo1 rW hW; have hlo1P := hlo1 rP hP
  rw [hlo1W, hlo1P] at h2
  obtain ⟨r2, hlo2, hz2, h2_7, h2_8, h2_9, h2_10, h2_11, h2_12, h2_13, hrun2⟩ := h2
  have hlo2' : ∀ i : Fin 26, i.val < 7 → r2 i = ρ i := fun i hi => by rw [hlo2 i hi, hlo1 i hi]
  have h3 := loadEuES_spec (m := m) (w := w) rW rW1 rP hW1 r2 pos hz2
    (by rw [h2_8, hlo2' rW hW, hlo2' rP hP]) (by rw [h2_9, h1_9])
    (by rw [hlo2' rW1 hW1, hlo2' rW hW]; exact hW1eq) (by rw [hlo2' rP hP, hlo2' rW hW]; exact hPm)
  have hlo2W := hlo2' rW hW; have hlo2P := hlo2' rP hP
  rw [hlo2W, hlo2P] at h3
  obtain ⟨r3, hlo3, hz3, h3_7, h3_8, h3_9, h3_10, h3_11, h3_12, h3_13, hrun3⟩ := h3
  have hseq := runs_seq hrun1 (runs_seq hrun2 hrun3)
  simp only [List.append_nil] at hseq
  have hsum : (ρ rW + 1) * (90 * m + 70) + (ρ rW + 1) * (310 * m + 230) = (ρ rW + 1) * (400 * m + 300) := by
    rw [← Nat.mul_add]; exact congrArg ((ρ rW + 1) * ·) (by omega)
  exact ⟨r3, fun i hi => by rw [hlo3 i hi, hlo2' i hi], hz3,
    by rw [h3_7, h2_7, h1_7], by rw [h3_8, h2_8], h3_9,
    by rw [h3_10, h2_10, h1_10], by rw [h3_11, h2_11, h1_11],
    by rw [h3_12, h2_12, h1_12], by rw [h3_13, h2_13],
    runs_mono (by omega) hseq⟩

/-- Forward `euStepG` Stage C: the 4 `selG`s and 2 `AG.cx`s. -/
def emitEuStepC (rW rW1 rIb rP : Fin 26) : Stmt 25 :=
  .seq (emitEuStepCSetup rW rW1 rP)
  (.seq (emitSelLin rP rIb rIb 9 rW1 3 0 1 0 0 0 0 0)
  (.seq (emitSelLin rP 7 rIb 9 rW1 3 0 0 0 1 0 1 0)
  (.seq (emitSelLin rP rIb rIb 9 rW1 3 0 3 0 2 0 2 0)
  (.seq (emitSelLin rP 8 rIb 9 rW1 3 0 0 0 3 0 3 0)
  (.seq (emitCXLin rIb 9 rW1 4 0 4 0)
  (.seq (emitCXLin rP 9 rW1 3 0 4 0)
        RMEmitGcdFull.zeroTier2))))))

theorem emitEuStepC_spec {m : Nat} {w : List OutSym} (rW rW1 rIb rP : Fin 26)
    (hW : rW.val < 7) (hW1 : rW1.val < 7) (hIb : rIb.val < 7) (hP : rP.val < 7)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 7 ρ) (hW1eq : ρ rW1 = ρ rW + 1)
    (hIbm : ρ rIb + 5 * (ρ rW + 1) ≤ m) (hPm : ρ rP + euSize (ρ rW) ≤ m)
    (hIbP : Out (ρ rIb) (4 * (ρ rW + 1) + 1) (ρ rP) (euSize (ρ rW))) :
    Runs w (emitEuStepC rW rW1 rIb rP) ρ pos ρ pos
      ((ρ rW + 1) * (2800 * m + 650) + 5200 * m + 3200)
      (encodeQuantumGates (compile m
        (selG (ρ rP + 3 * (ρ rW + 1)) (ρ rIb + (ρ rW + 1)) (ρ rIb) (eS (ρ rW) (ρ rP)) (ρ rW + 1) ++
         selG (ρ rP + 3 * (ρ rW + 1)) (divR (ρ rW) (ρ rW + 1) (eD (ρ rW) (ρ rP)))
           (ρ rIb + (ρ rW + 1)) (eS (ρ rW) (ρ rP) + (ρ rW + 1)) (ρ rW + 1) ++
         selG (ρ rP + 3 * (ρ rW + 1)) (ρ rIb + 3 * (ρ rW + 1)) (ρ rIb + 2 * (ρ rW + 1))
           (eS (ρ rW) (ρ rP) + 2 * (ρ rW + 1)) (ρ rW + 1) ++
         selG (ρ rP + 3 * (ρ rW + 1))
           (mulRes (ρ rW + 1) (ρ rIb + 2 * (ρ rW + 1)) (ρ rW + 1) (eM (ρ rW) (ρ rP)))
           (ρ rIb + 3 * (ρ rW + 1)) (eS (ρ rW) (ρ rP) + 3 * (ρ rW + 1)) (ρ rW + 1) ++
         [AG.cx (ρ rIb + 4 * (ρ rW + 1)) (eS (ρ rW) (ρ rP) + 4 * (ρ rW + 1)),
          AG.cx (ρ rP + 3 * (ρ rW + 1)) (eS (ρ rW) (ρ rP) + 4 * (ρ rW + 1))]))) := by
  have heu : euSize (ρ rW) = 4 * (ρ rW + 1) + 1 + divSize (ρ rW) (ρ rW + 1) +
      (ρ rW + 1) * stepSize (ρ rW + 1) + 4 * (ρ rW + 1) + 1 := rfl
  have heS_def : eS (ρ rW) (ρ rP) = ρ rP + 4 * (ρ rW + 1) + 1 + divSize (ρ rW) (ρ rW + 1) +
      (ρ rW + 1) * stepSize (ρ rW + 1) := by unfold eS eM eD; omega
  have hdivR_loc : ρ rP + 4 * (ρ rW + 1) + 1 ≤ divR (ρ rW) (ρ rW + 1) (eD (ρ rW) (ρ rP)) ∧
      divR (ρ rW) (ρ rW + 1) (eD (ρ rW) (ρ rP)) + (ρ rW + 1) ≤ eM (ρ rW) (ρ rP) := by
    have := divR_loc (ρ rW) (ρ rW + 1) (eD (ρ rW) (ρ rP))
    unfold eM eD at *; omega
  have hmulRes_eq : mulRes (ρ rW + 1) (ρ rP) (ρ rW + 1) (eM (ρ rW) (ρ rP)) =
      mulRes (ρ rW + 1) (ρ rIb + 2 * (ρ rW + 1)) (ρ rW + 1) (eM (ρ rW) (ρ rP)) := by
    rw [mulRes_eq_succ, mulRes_eq_succ]
  have hmulRes_lt : mulRes (ρ rW + 1) (ρ rIb + 2 * (ρ rW + 1)) (ρ rW + 1) (eM (ρ rW) (ρ rP)) + (ρ rW + 1) ≤
      eS (ρ rW) (ρ rP) := by
    rw [mulRes_eq_succ]; unfold eS
    have hst : stepSize (ρ rW + 1) = 13 * (ρ rW + 1) + 4 := by unfold stepSize modaddSize; omega
    rw [hst, Nat.add_mul, Nat.one_mul]; omega
  unfold Out at hIbP
  have hset := emitEuStepCSetup_spec (m := m) (w := w) rW rW1 rP hW hW1 hP ρ pos hz hW1eq hPm
  obtain ⟨ρ1, hlo1, hz1, h1_7, h1_8, h1_9, h1_10, h1_11, h1_12, h1_13, hrunSet⟩ := hset
  rw [hmulRes_eq] at h1_8
  have h1P : ρ1 rP = ρ rP := hlo1 rP hP
  have h1Ib : ρ1 rIb = ρ rIb := hlo1 rIb hIb
  have h1W1 : ρ1 rW1 = ρ rW + 1 := by rw [hlo1 rW1 hW1, hW1eq]
  have s1 := emitSelLin_spec (m := m) (w := w) rP rIb rIb 9 rW1
    (by omega) (by omega) (by omega) (by decide) (by omega) 3 0 1 0 0 0 0 0 ρ1 pos hz1
    (by rw [h1P, h1W1]; omega) (by rw [h1Ib, h1W1]; omega) (by rw [h1Ib, h1W1]; omega)
    (by rw [h1_9, h1W1]; omega) (by rw [h1P, h1_9, h1W1]; left; omega)
    (by rw [h1Ib, h1_9, h1W1]; omega) (by rw [h1Ib, h1_9, h1W1]; omega)
  rw [h1P, h1Ib, h1_9, h1W1] at s1
  have s2 := emitSelLin_spec (m := m) (w := w) rP 7 rIb 9 rW1
    (by omega) (by decide) (by omega) (by decide) (by omega) 3 0 0 0 1 0 1 0 ρ1 pos hz1
    (by rw [h1P, h1W1]; omega) (by rw [h1_7, h1W1]; unfold eM eD at *; omega)
    (by rw [h1Ib, h1W1]; omega) (by rw [h1_9, h1W1]; omega)
    (by rw [h1P, h1_9, h1W1]; left; omega)
    (by rw [h1_7, h1_9, h1W1]; unfold eM eD at *; omega)
    (by rw [h1Ib, h1_9, h1W1]; omega)
  rw [h1P, h1_7, h1Ib, h1_9, h1W1] at s2
  have s3 := emitSelLin_spec (m := m) (w := w) rP rIb rIb 9 rW1
    (by omega) (by omega) (by omega) (by decide) (by omega) 3 0 3 0 2 0 2 0 ρ1 pos hz1
    (by rw [h1P, h1W1]; omega) (by rw [h1Ib, h1W1]; omega) (by rw [h1Ib, h1W1]; omega)
    (by rw [h1_9, h1W1]; omega) (by rw [h1P, h1_9, h1W1]; left; omega)
    (by rw [h1Ib, h1_9, h1W1]; omega) (by rw [h1Ib, h1_9, h1W1]; omega)
  rw [h1P, h1Ib, h1_9, h1W1] at s3
  have s4 := emitSelLin_spec (m := m) (w := w) rP 8 rIb 9 rW1
    (by omega) (by decide) (by omega) (by decide) (by omega) 3 0 0 0 3 0 3 0 ρ1 pos hz1
    (by rw [h1P, h1W1]; omega) (by rw [h1_8, h1W1]; omega) (by rw [h1Ib, h1W1]; omega)
    (by rw [h1_9, h1W1]; omega) (by rw [h1P, h1_9, h1W1]; left; omega)
    (by rw [h1_8, h1_9, h1W1]; omega) (by rw [h1Ib, h1_9, h1W1]; omega)
  rw [h1P, h1_8, h1Ib, h1_9, h1W1] at s4
  have s5 := emitCXLin_spec (m := m) (w := w) rIb 9 rW1 (by omega) (by decide) (by omega) 4 0 4 0 ρ1 pos hz1
    (by rw [h1Ib, h1W1]; omega) (by rw [h1_9, h1W1]; omega) (by rw [h1Ib, h1_9, h1W1]; omega)
  rw [h1Ib, h1_9, h1W1] at s5
  have s6 := emitCXLin_spec (m := m) (w := w) rP 9 rW1 (by omega) (by decide) (by omega) 3 0 4 0 ρ1 pos hz1
    (by rw [h1P, h1W1]; omega) (by rw [h1_9, h1W1]; omega) (by rw [h1P, h1_9, h1W1]; omega)
  rw [h1P, h1_9, h1W1] at s6
  have hzt := RMEmitGcdFull.zeroTier2_spec (w := w) ρ ρ1 pos m hz hlo1 hz1 (fun i hi1 hi2 => by
    rcases i with ⟨v, hv⟩; dsimp only at hi1 hi2
    have : v = 7 ∨ v = 8 ∨ v = 9 ∨ v = 10 ∨ v = 11 ∨ v = 12 ∨ v = 13 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change ρ1 7 ≤ m; rw [h1_7]; unfold eM eD at *; omega
    · change ρ1 8 ≤ m; rw [h1_8]; omega
    · change ρ1 9 ≤ m; rw [h1_9]; omega
    · change ρ1 10 ≤ m; omega
    · change ρ1 11 ≤ m; omega
    · change ρ1 12 ≤ m; omega
    · change ρ1 13 ≤ m; omega)
  have hseq := runs_seq hrunSet (runs_seq s1 (runs_seq s2 (runs_seq s3
    (runs_seq s4 (runs_seq s5 (runs_seq s6 hzt))))))
  simp only [List.nil_append, List.append_nil, Nat.add_zero, Nat.one_mul, Nat.zero_mul] at hseq
  have hout :
      encodeQuantumGates (compile m (selG (ρ rP + 3 * (ρ rW + 1)) (ρ rIb + (ρ rW + 1)) (ρ rIb) (eS (ρ rW) (ρ rP)) (ρ rW + 1))) ++
      (encodeQuantumGates (compile m (selG (ρ rP + 3 * (ρ rW + 1)) (divR (ρ rW) (ρ rW + 1) (eD (ρ rW) (ρ rP))) (ρ rIb + (ρ rW + 1)) (eS (ρ rW) (ρ rP) + (ρ rW + 1)) (ρ rW + 1))) ++
       (encodeQuantumGates (compile m (selG (ρ rP + 3 * (ρ rW + 1)) (ρ rIb + 3 * (ρ rW + 1)) (ρ rIb + 2 * (ρ rW + 1)) (eS (ρ rW) (ρ rP) + 2 * (ρ rW + 1)) (ρ rW + 1))) ++
        (encodeQuantumGates (compile m (selG (ρ rP + 3 * (ρ rW + 1)) (mulRes (ρ rW + 1) (ρ rIb + 2 * (ρ rW + 1)) (ρ rW + 1) (eM (ρ rW) (ρ rP))) (ρ rIb + 3 * (ρ rW + 1)) (eS (ρ rW) (ρ rP) + 3 * (ρ rW + 1)) (ρ rW + 1))) ++
         (encodeQuantumGates (compile m [AG.cx (ρ rIb + 4 * (ρ rW + 1)) (eS (ρ rW) (ρ rP) + 4 * (ρ rW + 1))]) ++
          encodeQuantumGates (compile m [AG.cx (ρ rP + 3 * (ρ rW + 1)) (eS (ρ rW) (ρ rP) + 4 * (ρ rW + 1))]))))) =
      encodeQuantumGates (compile m
        (selG (ρ rP + 3 * (ρ rW + 1)) (ρ rIb + (ρ rW + 1)) (ρ rIb) (eS (ρ rW) (ρ rP)) (ρ rW + 1) ++
         selG (ρ rP + 3 * (ρ rW + 1)) (divR (ρ rW) (ρ rW + 1) (eD (ρ rW) (ρ rP)))
           (ρ rIb + (ρ rW + 1)) (eS (ρ rW) (ρ rP) + (ρ rW + 1)) (ρ rW + 1) ++
         selG (ρ rP + 3 * (ρ rW + 1)) (ρ rIb + 3 * (ρ rW + 1)) (ρ rIb + 2 * (ρ rW + 1))
           (eS (ρ rW) (ρ rP) + 2 * (ρ rW + 1)) (ρ rW + 1) ++
         selG (ρ rP + 3 * (ρ rW + 1))
           (mulRes (ρ rW + 1) (ρ rIb + 2 * (ρ rW + 1)) (ρ rW + 1) (eM (ρ rW) (ρ rP)))
           (ρ rIb + 3 * (ρ rW + 1)) (eS (ρ rW) (ρ rP) + 3 * (ρ rW + 1)) (ρ rW + 1) ++
         [AG.cx (ρ rIb + 4 * (ρ rW + 1)) (eS (ρ rW) (ρ rP) + 4 * (ρ rW + 1)),
          AG.cx (ρ rP + 3 * (ρ rW + 1)) (eS (ρ rW) (ρ rP) + 4 * (ρ rW + 1))])) := by
    have hpair : [AG.cx (ρ rIb + 4 * (ρ rW + 1)) (eS (ρ rW) (ρ rP) + 4 * (ρ rW + 1)),
        AG.cx (ρ rP + 3 * (ρ rW + 1)) (eS (ρ rW) (ρ rP) + 4 * (ρ rW + 1))] =
        [AG.cx (ρ rIb + 4 * (ρ rW + 1)) (eS (ρ rW) (ρ rP) + 4 * (ρ rW + 1))] ++
        [AG.cx (ρ rP + 3 * (ρ rW + 1)) (eS (ρ rW) (ρ rP) + 4 * (ρ rW + 1))] := rfl
    rw [hpair]
    simp only [encodeQuantumGates_compile_append, List.append_assoc]
  rw [← hout]
  have hmul : (ρ rW + 1) * (400 * m + 300) +
      ((ρ rW + 1) * (576 * m + 72) + ((ρ rW + 1) * (576 * m + 72) +
      ((ρ rW + 1) * (576 * m + 72) + (ρ rW + 1) * (576 * m + 72)))) ≤
      (ρ rW + 1) * (2800 * m + 650) := by
    repeat rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left (ρ rW + 1) (by omega)
  exact runs_mono (by omega) hseq

/-- Full state-preserving forward `euStepG` emitter (reading Tier-1 regs `< 7`, preserving `ρ`). -/
def emitEuStepAt (rW rW1 rNr rIb rP rTmp : Fin 26) : Stmt 25 :=
  .seq (emitEuStepA rW rW1 rIb rP rTmp)
  (.seq (emitEuStepB rW1 rNr rIb rP)
        (emitEuStepC rW rW1 rIb rP))

theorem emitEuStepAt_spec {m : Nat} {w : List OutSym} (rW rW1 rNr rIb rP rTmp : Fin 26)
    (hW : rW.val < 7) (hW1 : rW1.val < 7) (hNr : rNr.val < 7) (hIb : rIb.val < 7)
    (hP : rP.val < 7) (hTmp : rTmp.val < 7)
    (hP_W : rP ≠ rW) (hP_W1 : rP ≠ rW1) (hP_Ib : rP ≠ rIb) (hP_Tmp : rP ≠ rTmp)
    (hTmp_W : rTmp ≠ rW) (hTmp_W1 : rTmp ≠ rW1) (hTmp_Ib : rTmp ≠ rIb)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 7 ρ) (hTmp0 : ρ rTmp = 0)
    (hW1eq : ρ rW1 = ρ rW + 1)
    (hIbm : ρ rIb + 5 * (ρ rW + 1) ≤ m) (hNrm : ρ rNr + (ρ rW + 1) ≤ m)
    (hPm : ρ rP + euSize (ρ rW) ≤ m)
    (hIbP : Out (ρ rIb) (4 * (ρ rW + 1) + 1) (ρ rP) (euSize (ρ rW)))
    (hNrP : Out (ρ rNr) (ρ rW + 1) (ρ rP) (euSize (ρ rW))) :
    Runs w (emitEuStepAt rW rW1 rNr rIb rP rTmp) ρ pos ρ pos
      ((ρ rW + 1) * ((ρ rW + 1) * (12192 * m + 2076) + 15600 * m + 7750) + 9900 * m + 6550)
      (encodeQuantumGates (compile m
        (euStepG (ρ rIb) (ρ rIb + (ρ rW + 1)) (ρ rIb + 2 * (ρ rW + 1))
          (ρ rIb + 3 * (ρ rW + 1)) (ρ rIb + 4 * (ρ rW + 1)) (ρ rNr) (ρ rW) (ρ rP)))) := by
  have hA := emitEuStepA_spec (m := m) (w := w) rW rW1 rIb rP rTmp
    hW hW1 hIb hP hTmp hP_W hP_W1 hP_Ib hP_Tmp hTmp_W hTmp_W1 hTmp_Ib
    ρ pos hz hTmp0 hW1eq hIbm hPm hIbP
  have hB := emitEuStepB_spec (m := m) (w := w) rW rW1 rNr rIb rP
    hW1 hNr hIb hP ρ pos hz hW1eq hIbm hNrm hPm hIbP hNrP
  have hC := emitEuStepC_spec (m := m) (w := w) rW rW1 rIb rP
    hW hW1 hIb hP ρ pos hz hW1eq hIbm hPm hIbP
  have hseq := runs_seq hA (runs_seq hB hC)
  have hout :
      encodeQuantumGates (compile m
        ([AG.x (ρ rP)] ++
         geqG (ρ rIb + (ρ rW + 1)) (ρ rP) (ρ rW + 1) (ρ rP + (ρ rW + 1)) ++
         divG (ρ rIb) (ρ rIb + (ρ rW + 1)) (ρ rW) (ρ rW + 1) (eD (ρ rW) (ρ rP)))) ++
      (encodeQuantumGates (compile m
        (mulLoopG (ρ rNr) (ρ rW + 1) (ρ rIb + 3 * (ρ rW + 1)) (ρ rIb + 2 * (ρ rW + 1))
          (divQ (ρ rW) (eD (ρ rW) (ρ rP))) (ρ rW + 1) (eM (ρ rW) (ρ rP)))) ++
       encodeQuantumGates (compile m
        (selG (ρ rP + 3 * (ρ rW + 1)) (ρ rIb + (ρ rW + 1)) (ρ rIb) (eS (ρ rW) (ρ rP)) (ρ rW + 1) ++
         selG (ρ rP + 3 * (ρ rW + 1)) (divR (ρ rW) (ρ rW + 1) (eD (ρ rW) (ρ rP)))
           (ρ rIb + (ρ rW + 1)) (eS (ρ rW) (ρ rP) + (ρ rW + 1)) (ρ rW + 1) ++
         selG (ρ rP + 3 * (ρ rW + 1)) (ρ rIb + 3 * (ρ rW + 1)) (ρ rIb + 2 * (ρ rW + 1))
           (eS (ρ rW) (ρ rP) + 2 * (ρ rW + 1)) (ρ rW + 1) ++
         selG (ρ rP + 3 * (ρ rW + 1))
           (mulRes (ρ rW + 1) (ρ rIb + 2 * (ρ rW + 1)) (ρ rW + 1) (eM (ρ rW) (ρ rP)))
           (ρ rIb + 3 * (ρ rW + 1)) (eS (ρ rW) (ρ rP) + 3 * (ρ rW + 1)) (ρ rW + 1) ++
         [AG.cx (ρ rIb + 4 * (ρ rW + 1)) (eS (ρ rW) (ρ rP) + 4 * (ρ rW + 1)),
          AG.cx (ρ rP + 3 * (ρ rW + 1)) (eS (ρ rW) (ρ rP) + 4 * (ρ rW + 1))]))) =
      encodeQuantumGates (compile m
        (euStepG (ρ rIb) (ρ rIb + (ρ rW + 1)) (ρ rIb + 2 * (ρ rW + 1))
          (ρ rIb + 3 * (ρ rW + 1)) (ρ rIb + 4 * (ρ rW + 1)) (ρ rNr) (ρ rW) (ρ rP))) := by
    unfold euStepG
    simp only [encodeQuantumGates_compile_append, List.append_assoc]
  rw [hout] at hseq
  have hmul : (ρ rW + 1) * ((ρ rW + 1) * (2880 * m + 520) + 5600 * m + 3000) +
      ((ρ rW + 1) * ((ρ rW + 1) * (9312 * m + 1556) + 7200 * m + 4100) +
       (ρ rW + 1) * (2800 * m + 650)) ≤
      (ρ rW + 1) * ((ρ rW + 1) * (12192 * m + 2076) + 15600 * m + 7750) := by
    repeat rw [← Nat.mul_add]
    refine Nat.mul_le_mul_left (ρ rW + 1) ?_
    have hsq : (ρ rW + 1) * (2880 * m + 520) + (ρ rW + 1) * (9312 * m + 1556) =
        (ρ rW + 1) * (12192 * m + 2076) := by
      rw [← Nat.mul_add]; exact congrArg ((ρ rW + 1) * ·) (by omega)
    omega
  exact runs_mono (by omega) hseq


/-! ## 4. Reverse `euStepG` emitter (`emitEuStepRevAt`) -/

/-- Reverse `euStepG` Stage C: the 2 `AG.cx`s and 4 `selG`s in reverse. -/
def emitEuStepCRev (rW rW1 rIb rP : Fin 26) : Stmt 25 :=
  .seq (emitEuStepCSetup rW rW1 rP)
  (.seq (emitCXLin rP 9 rW1 3 0 4 0)
  (.seq (emitCXLin rIb 9 rW1 4 0 4 0)
  (.seq (emitSelLinRev rP 8 rIb 9 rW1 3 0 0 0 3 0 3 0)
  (.seq (emitSelLinRev rP rIb rIb 9 rW1 3 0 3 0 2 0 2 0)
  (.seq (emitSelLinRev rP 7 rIb 9 rW1 3 0 0 0 1 0 1 0)
  (.seq (emitSelLinRev rP rIb rIb 9 rW1 3 0 1 0 0 0 0 0)
        RMEmitGcdFull.zeroTier2))))))

theorem emitEuStepCRev_spec {m : Nat} {w : List OutSym} (rW rW1 rIb rP : Fin 26)
    (hW : rW.val < 7) (hW1 : rW1.val < 7) (hIb : rIb.val < 7) (hP : rP.val < 7)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 7 ρ) (hW1eq : ρ rW1 = ρ rW + 1)
    (hIbm : ρ rIb + 5 * (ρ rW + 1) ≤ m) (hPm : ρ rP + euSize (ρ rW) ≤ m)
    (hIbP : Out (ρ rIb) (4 * (ρ rW + 1) + 1) (ρ rP) (euSize (ρ rW))) :
    Runs w (emitEuStepCRev rW rW1 rIb rP) ρ pos ρ pos
      ((ρ rW + 1) * (2800 * m + 750) + 5600 * m + 3600)
      (encodeQuantumGates (compile m
        (selG (ρ rP + 3 * (ρ rW + 1)) (ρ rIb + (ρ rW + 1)) (ρ rIb) (eS (ρ rW) (ρ rP)) (ρ rW + 1) ++
         selG (ρ rP + 3 * (ρ rW + 1)) (divR (ρ rW) (ρ rW + 1) (eD (ρ rW) (ρ rP)))
           (ρ rIb + (ρ rW + 1)) (eS (ρ rW) (ρ rP) + (ρ rW + 1)) (ρ rW + 1) ++
         selG (ρ rP + 3 * (ρ rW + 1)) (ρ rIb + 3 * (ρ rW + 1)) (ρ rIb + 2 * (ρ rW + 1))
           (eS (ρ rW) (ρ rP) + 2 * (ρ rW + 1)) (ρ rW + 1) ++
         selG (ρ rP + 3 * (ρ rW + 1))
           (mulRes (ρ rW + 1) (ρ rIb + 2 * (ρ rW + 1)) (ρ rW + 1) (eM (ρ rW) (ρ rP)))
           (ρ rIb + 3 * (ρ rW + 1)) (eS (ρ rW) (ρ rP) + 3 * (ρ rW + 1)) (ρ rW + 1) ++
         [AG.cx (ρ rIb + 4 * (ρ rW + 1)) (eS (ρ rW) (ρ rP) + 4 * (ρ rW + 1)),
          AG.cx (ρ rP + 3 * (ρ rW + 1)) (eS (ρ rW) (ρ rP) + 4 * (ρ rW + 1))]).reverse)) := by
  have heu : euSize (ρ rW) = 4 * (ρ rW + 1) + 1 + divSize (ρ rW) (ρ rW + 1) +
      (ρ rW + 1) * stepSize (ρ rW + 1) + 4 * (ρ rW + 1) + 1 := rfl
  have heS_def : eS (ρ rW) (ρ rP) = ρ rP + 4 * (ρ rW + 1) + 1 + divSize (ρ rW) (ρ rW + 1) +
      (ρ rW + 1) * stepSize (ρ rW + 1) := by unfold eS eM eD; omega
  have hdivR_loc : ρ rP + 4 * (ρ rW + 1) + 1 ≤ divR (ρ rW) (ρ rW + 1) (eD (ρ rW) (ρ rP)) ∧
      divR (ρ rW) (ρ rW + 1) (eD (ρ rW) (ρ rP)) + (ρ rW + 1) ≤ eM (ρ rW) (ρ rP) := by
    have := divR_loc (ρ rW) (ρ rW + 1) (eD (ρ rW) (ρ rP))
    unfold eM eD at *; omega
  have hmulRes_eq : mulRes (ρ rW + 1) (ρ rP) (ρ rW + 1) (eM (ρ rW) (ρ rP)) =
      mulRes (ρ rW + 1) (ρ rIb + 2 * (ρ rW + 1)) (ρ rW + 1) (eM (ρ rW) (ρ rP)) := by
    rw [mulRes_eq_succ, mulRes_eq_succ]
  have hmulRes_lt : mulRes (ρ rW + 1) (ρ rIb + 2 * (ρ rW + 1)) (ρ rW + 1) (eM (ρ rW) (ρ rP)) + (ρ rW + 1) ≤
      eS (ρ rW) (ρ rP) := by
    rw [mulRes_eq_succ]; unfold eS
    have hst : stepSize (ρ rW + 1) = 13 * (ρ rW + 1) + 4 := by unfold stepSize modaddSize; omega
    rw [hst, Nat.add_mul, Nat.one_mul]; omega
  unfold Out at hIbP
  have hset := emitEuStepCSetup_spec (m := m) (w := w) rW rW1 rP hW hW1 hP ρ pos hz hW1eq hPm
  obtain ⟨ρ1, hlo1, hz1, h1_7, h1_8, h1_9, h1_10, h1_11, h1_12, h1_13, hrunSet⟩ := hset
  rw [hmulRes_eq] at h1_8
  have h1P : ρ1 rP = ρ rP := hlo1 rP hP
  have h1Ib : ρ1 rIb = ρ rIb := hlo1 rIb hIb
  have h1W1 : ρ1 rW1 = ρ rW + 1 := by rw [hlo1 rW1 hW1, hW1eq]
  have s1 := emitCXLin_spec (m := m) (w := w) rP 9 rW1 (by omega) (by decide) (by omega) 3 0 4 0 ρ1 pos hz1
    (by rw [h1P, h1W1]; omega) (by rw [h1_9, h1W1]; omega) (by rw [h1P, h1_9, h1W1]; omega)
  rw [h1P, h1_9, h1W1] at s1
  have s2 := emitCXLin_spec (m := m) (w := w) rIb 9 rW1 (by omega) (by decide) (by omega) 4 0 4 0 ρ1 pos hz1
    (by rw [h1Ib, h1W1]; omega) (by rw [h1_9, h1W1]; omega) (by rw [h1Ib, h1_9, h1W1]; omega)
  rw [h1Ib, h1_9, h1W1] at s2
  have s3 := emitSelLinRev_spec (m := m) (w := w) rP 8 rIb 9 rW1
    (by omega) (by decide) (by omega) (by decide) (by omega) 3 0 0 0 3 0 3 0 ρ1 pos hz1
    (by rw [h1P, h1W1]; omega) (by rw [h1_8, h1W1]; omega) (by rw [h1Ib, h1W1]; omega)
    (by rw [h1_9, h1W1]; omega) (by rw [h1P, h1_9, h1W1]; left; omega)
    (by rw [h1_8, h1_9, h1W1]; omega) (by rw [h1Ib, h1_9, h1W1]; omega)
  rw [h1P, h1_8, h1Ib, h1_9, h1W1] at s3
  have s4 := emitSelLinRev_spec (m := m) (w := w) rP rIb rIb 9 rW1
    (by omega) (by omega) (by omega) (by decide) (by omega) 3 0 3 0 2 0 2 0 ρ1 pos hz1
    (by rw [h1P, h1W1]; omega) (by rw [h1Ib, h1W1]; omega) (by rw [h1Ib, h1W1]; omega)
    (by rw [h1_9, h1W1]; omega) (by rw [h1P, h1_9, h1W1]; left; omega)
    (by rw [h1Ib, h1_9, h1W1]; omega) (by rw [h1Ib, h1_9, h1W1]; omega)
  rw [h1P, h1Ib, h1_9, h1W1] at s4
  have s5 := emitSelLinRev_spec (m := m) (w := w) rP 7 rIb 9 rW1
    (by omega) (by decide) (by omega) (by decide) (by omega) 3 0 0 0 1 0 1 0 ρ1 pos hz1
    (by rw [h1P, h1W1]; omega) (by rw [h1_7, h1W1]; unfold eM eD at *; omega)
    (by rw [h1Ib, h1W1]; omega) (by rw [h1_9, h1W1]; omega)
    (by rw [h1P, h1_9, h1W1]; left; omega)
    (by rw [h1_7, h1_9, h1W1]; unfold eM eD at *; omega)
    (by rw [h1Ib, h1_9, h1W1]; omega)
  rw [h1P, h1_7, h1Ib, h1_9, h1W1] at s5
  have s6 := emitSelLinRev_spec (m := m) (w := w) rP rIb rIb 9 rW1
    (by omega) (by omega) (by omega) (by decide) (by omega) 3 0 1 0 0 0 0 0 ρ1 pos hz1
    (by rw [h1P, h1W1]; omega) (by rw [h1Ib, h1W1]; omega) (by rw [h1Ib, h1W1]; omega)
    (by rw [h1_9, h1W1]; omega) (by rw [h1P, h1_9, h1W1]; left; omega)
    (by rw [h1Ib, h1_9, h1W1]; omega) (by rw [h1Ib, h1_9, h1W1]; omega)
  rw [h1P, h1Ib, h1_9, h1W1] at s6
  have hzt := RMEmitGcdFull.zeroTier2_spec (w := w) ρ ρ1 pos m hz hlo1 hz1 (fun i hi1 hi2 => by
    rcases i with ⟨v, hv⟩; dsimp only at hi1 hi2
    have : v = 7 ∨ v = 8 ∨ v = 9 ∨ v = 10 ∨ v = 11 ∨ v = 12 ∨ v = 13 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change ρ1 7 ≤ m; rw [h1_7]; unfold eM eD at *; omega
    · change ρ1 8 ≤ m; rw [h1_8]; omega
    · change ρ1 9 ≤ m; rw [h1_9]; omega
    · change ρ1 10 ≤ m; omega
    · change ρ1 11 ≤ m; omega
    · change ρ1 12 ≤ m; omega
    · change ρ1 13 ≤ m; omega)
  have hseq := runs_seq hrunSet (runs_seq s1 (runs_seq s2 (runs_seq s3
    (runs_seq s4 (runs_seq s5 (runs_seq s6 hzt))))))
  simp only [List.nil_append, List.append_nil, Nat.add_zero, Nat.one_mul, Nat.zero_mul] at hseq
  have hout :
      encodeQuantumGates (compile m [AG.cx (ρ rP + 3 * (ρ rW + 1)) (eS (ρ rW) (ρ rP) + 4 * (ρ rW + 1))]) ++
      (encodeQuantumGates (compile m [AG.cx (ρ rIb + 4 * (ρ rW + 1)) (eS (ρ rW) (ρ rP) + 4 * (ρ rW + 1))]) ++
       (encodeQuantumGates (compile m (selG (ρ rP + 3 * (ρ rW + 1)) (mulRes (ρ rW + 1) (ρ rIb + 2 * (ρ rW + 1)) (ρ rW + 1) (eM (ρ rW) (ρ rP))) (ρ rIb + 3 * (ρ rW + 1)) (eS (ρ rW) (ρ rP) + 3 * (ρ rW + 1)) (ρ rW + 1)).reverse) ++
        (encodeQuantumGates (compile m (selG (ρ rP + 3 * (ρ rW + 1)) (ρ rIb + 3 * (ρ rW + 1)) (ρ rIb + 2 * (ρ rW + 1)) (eS (ρ rW) (ρ rP) + 2 * (ρ rW + 1)) (ρ rW + 1)).reverse) ++
         (encodeQuantumGates (compile m (selG (ρ rP + 3 * (ρ rW + 1)) (divR (ρ rW) (ρ rW + 1) (eD (ρ rW) (ρ rP))) (ρ rIb + (ρ rW + 1)) (eS (ρ rW) (ρ rP) + (ρ rW + 1)) (ρ rW + 1)).reverse) ++
          encodeQuantumGates (compile m (selG (ρ rP + 3 * (ρ rW + 1)) (ρ rIb + (ρ rW + 1)) (ρ rIb) (eS (ρ rW) (ρ rP)) (ρ rW + 1)).reverse))))) =
      encodeQuantumGates (compile m
        (selG (ρ rP + 3 * (ρ rW + 1)) (ρ rIb + (ρ rW + 1)) (ρ rIb) (eS (ρ rW) (ρ rP)) (ρ rW + 1) ++
         selG (ρ rP + 3 * (ρ rW + 1)) (divR (ρ rW) (ρ rW + 1) (eD (ρ rW) (ρ rP)))
           (ρ rIb + (ρ rW + 1)) (eS (ρ rW) (ρ rP) + (ρ rW + 1)) (ρ rW + 1) ++
         selG (ρ rP + 3 * (ρ rW + 1)) (ρ rIb + 3 * (ρ rW + 1)) (ρ rIb + 2 * (ρ rW + 1))
           (eS (ρ rW) (ρ rP) + 2 * (ρ rW + 1)) (ρ rW + 1) ++
         selG (ρ rP + 3 * (ρ rW + 1))
           (mulRes (ρ rW + 1) (ρ rIb + 2 * (ρ rW + 1)) (ρ rW + 1) (eM (ρ rW) (ρ rP)))
           (ρ rIb + 3 * (ρ rW + 1)) (eS (ρ rW) (ρ rP) + 3 * (ρ rW + 1)) (ρ rW + 1) ++
         [AG.cx (ρ rIb + 4 * (ρ rW + 1)) (eS (ρ rW) (ρ rP) + 4 * (ρ rW + 1)),
          AG.cx (ρ rP + 3 * (ρ rW + 1)) (eS (ρ rW) (ρ rP) + 4 * (ρ rW + 1))]).reverse) := by
    have hpair : [AG.cx (ρ rIb + 4 * (ρ rW + 1)) (eS (ρ rW) (ρ rP) + 4 * (ρ rW + 1)),
        AG.cx (ρ rP + 3 * (ρ rW + 1)) (eS (ρ rW) (ρ rP) + 4 * (ρ rW + 1))] =
        [AG.cx (ρ rIb + 4 * (ρ rW + 1)) (eS (ρ rW) (ρ rP) + 4 * (ρ rW + 1))] ++
        [AG.cx (ρ rP + 3 * (ρ rW + 1)) (eS (ρ rW) (ρ rP) + 4 * (ρ rW + 1))] := rfl
    rw [hpair]
    simp only [List.reverse_append, List.reverse_singleton, encodeQuantumGates_compile_append, List.append_assoc]
  rw [← hout]
  have hmul : (ρ rW + 1) * (400 * m + 300) +
      ((ρ rW + 1) * (576 * m + 100) + ((ρ rW + 1) * (576 * m + 100) +
      ((ρ rW + 1) * (576 * m + 100) + (ρ rW + 1) * (576 * m + 100)))) ≤
      (ρ rW + 1) * (2800 * m + 750) := by
    repeat rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left (ρ rW + 1) (by omega)
  exact runs_mono (by omega) hseq

/-- Load `7 = w` and `10 = divQ + w` into zeroed Tier 2. -/
def emitEuStepBRevSetup1 (rW rW1 rP : Fin 26) : Stmt 25 :=
  .seq (addCopies rW 7 14 1)
  (.seq (addCopies rP 10 14 1)
  (.seq (addCopies rW1 10 14 5)
  (.seq (.inc 10)
        (addCopies rW 10 14 1))))

private theorem emitEuStepBRevSetup1_spec {m : Nat} {w : List OutSym} (rW rW1 rP : Fin 26)
    (hW : rW.val < 7) (hW1 : rW1.val < 7) (hP : rP.val < 7)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 7 ρ) (hW1eq : ρ rW1 = ρ rW + 1)
    (hPm : ρ rP + euSize (ρ rW) ≤ m) :
    ∃ r5, (∀ i : Fin 26, i.val < 7 → r5 i = ρ i) ∧ ZeroFrom 14 r5 ∧
      r5 7 = ρ rW ∧ r5 8 = 0 ∧ r5 9 = 0 ∧
      r5 10 = divQ (ρ rW) (eD (ρ rW) (ρ rP)) + ρ rW ∧
      r5 11 = 0 ∧ r5 12 = 0 ∧ r5 13 = 0 ∧
      Runs w (emitEuStepBRevSetup1 rW rW1 rP) ρ pos r5 pos (160 * m + 120) [] := by
  have heu : euSize (ρ rW) = 4 * (ρ rW + 1) + 1 + divSize (ρ rW) (ρ rW + 1) +
      (ρ rW + 1) * stepSize (ρ rW + 1) + 4 * (ρ rW + 1) + 1 := rfl
  have hdivQ : divQ (ρ rW) (eD (ρ rW) (ρ rP)) = ρ rP + 5 * (ρ rW + 1) + 1 := by unfold divQ eD; omega
  have s1 := addCopies_spec (w := w) rW 7 14 (fin_ne_of_lt hW)
    (fin_ne_of_lt (Nat.lt_trans hW (by decide))) (by decide) 1 ρ pos (hz 14 (by decide))
  obtain ⟨r1, hr1⟩ : ∃ x, x = setR ρ 7 (ρ 7 + 1 * ρ rW) := ⟨_, rfl⟩; rw [← hr1] at s1
  have s2 := addCopies_spec (w := w) rP 10 14 (fin_ne_of_lt (Nat.lt_trans hP (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hP (by decide))) (by decide) 1 r1 pos
    (by simp [hr1, setR_other, hz 14 (by decide)])
  obtain ⟨r2, hr2⟩ : ∃ x, x = setR r1 10 (r1 10 + 1 * r1 rP) := ⟨_, rfl⟩; rw [← hr2] at s2
  have s3 := addCopies_spec (w := w) rW1 10 14 (fin_ne_of_lt (Nat.lt_trans hW1 (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hW1 (by decide))) (by decide) 5 r2 pos
    (by simp [hr2, hr1, setR_other, hz 14 (by decide)])
  obtain ⟨r3, hr3⟩ : ∃ x, x = setR r2 10 (r2 10 + 5 * r2 rW1) := ⟨_, rfl⟩; rw [← hr3] at s3
  have s4 := runs_inc (w := w) (10 : Fin 26) r3 pos
  obtain ⟨r4, hr4⟩ : ∃ x, x = setR r3 10 (r3 10 + 1) := ⟨_, rfl⟩; rw [← hr4] at s4
  have s5 := addCopies_spec (w := w) rW 10 14 (fin_ne_of_lt (Nat.lt_trans hW (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hW (by decide))) (by decide) 1 r4 pos
    (by simp [hr4, hr3, hr2, hr1, setR_other, hz 14 (by decide)])
  obtain ⟨r5, hr5⟩ : ∃ x, x = setR r4 10 (r4 10 + 1 * r4 rW) := ⟨_, rfl⟩; rw [← hr5] at s5
  have h1P : r1 rP = ρ rP := by simp only [hr1, setR_lt7_7 _ _ rP hP]
  have h2W1 : r2 rW1 = ρ rW + 1 := by simp only [hr2, hr1, setR_lt7_10 _ _ rW1 hW1, setR_lt7_7 _ _ rW1 hW1, hW1eq]
  have h4W : r4 rW = ρ rW := by simp only [hr4, hr3, hr2, hr1, setR_lt7_10 _ _ rW hW, setR_lt7_7 _ _ rW hW]
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 s5)))
  simp only [List.append_nil] at hseq
  rw [h1P, h2W1, h4W] at hseq
  refine ⟨r5,
    fun i hi => by simp only [hr5, hr4, hr3, hr2, hr1, setR_lt7_10 _ _ i hi, setR_lt7_7 _ _ i hi],
    fun i hi => by simp only [hr5, hr4, hr3, hr2, hr1, setR_ge14_10 _ _ i hi, setR_ge14_7 _ _ i hi]; exact hz i (by omega),
    by simp [hr5, hr4, hr3, hr2, hr1, setR_other, setR_same, hz 7 (by decide)],
    by simp [hr5, hr4, hr3, hr2, hr1, setR_other, hz 8 (by decide)],
    by simp [hr5, hr4, hr3, hr2, hr1, setR_other, hz 9 (by decide)],
    by
      simp only [hr5, setR_same, h4W]; simp only [hr4, hr3, setR_same, h2W1]; simp only [hr2, setR_same, h1P]
      simp only [hr1, setR_other _ _ (by decide : (10 : Fin 26) ≠ 7), hz 10 (by decide), hdivQ]; omega,
    by simp [hr5, hr4, hr3, hr2, hr1, setR_other, hz 11 (by decide)],
    by simp [hr5, hr4, hr3, hr2, hr1, setR_other, hz 12 (by decide)],
    by simp [hr5, hr4, hr3, hr2, hr1, setR_other, hz 13 (by decide)],
    runs_mono (by omega) hseq⟩

/-- Load `11 = eM w p + w * stepSize (w+1)` into zeroed reg `11`, preserving `0..10` and `12`. -/
def emitEuStepBRevSetup2 (rW rW1 rP : Fin 26) : Stmt 25 :=
  .seq (addCopies rP 11 14 1)
  (.seq (addCopies rW1 11 14 6)
  (.seq (.inc 11)
  (.seq (addCopies rW1 13 14 1)
  (.seq (addMulLinLoop rW1 13 11 5 1)
  (.seq (addCopies rW 13 14 1)
        (addMulLinLoop rW1 13 11 13 4))))))

private theorem emitEuStepBRevSetup2_spec {m : Nat} {w : List OutSym} (rW rW1 rP : Fin 26)
    (hW : rW.val < 7) (hW1 : rW1.val < 7) (hP : rP.val < 7)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ)
    (h11 : ρ 11 = 0) (h13 : ρ 13 = 0) (hW1eq : ρ rW1 = ρ rW + 1)
    (hPm : ρ rP + euSize (ρ rW) ≤ m) :
    ∃ r7, (∀ i : Fin 26, i.val < 7 → r7 i = ρ i) ∧ ZeroFrom 14 r7 ∧
      r7 7 = ρ 7 ∧ r7 8 = ρ 8 ∧ r7 9 = ρ 9 ∧ r7 10 = ρ 10 ∧
      r7 11 = eM (ρ rW) (ρ rP) + ρ rW * stepSize (ρ rW + 1) ∧
      r7 12 = ρ 12 ∧ r7 13 = 0 ∧
      Runs w (emitEuStepBRevSetup2 rW rW1 rP) ρ pos r7 pos
        ((ρ rW + 1) * (310 * m + 230) + 150 * m + 120) [] := by
  have heu : euSize (ρ rW) = 4 * (ρ rW + 1) + 1 + divSize (ρ rW) (ρ rW + 1) +
      (ρ rW + 1) * stepSize (ρ rW + 1) + 4 * (ρ rW + 1) + 1 := rfl
  have heM : eM (ρ rW) (ρ rP) = ρ rP + 6 * (ρ rW + 1) + 1 + (ρ rW + 1) * (5 * (ρ rW + 1) + 1) := by
    unfold eM eD divSize divStepSize; omega
  have hst : stepSize (ρ rW + 1) = 13 * (ρ rW + 1) + 4 := by unfold stepSize modaddSize; omega
  have s1 := addCopies_spec (w := w) rP 11 14 (fin_ne_of_lt (Nat.lt_trans hP (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hP (by decide))) (by decide) 1 ρ pos (hz 14 (by decide))
  obtain ⟨r1, hr1⟩ : ∃ x, x = setR ρ 11 (ρ 11 + 1 * ρ rP) := ⟨_, rfl⟩; rw [← hr1] at s1
  have s2 := addCopies_spec (w := w) rW1 11 14 (fin_ne_of_lt (Nat.lt_trans hW1 (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hW1 (by decide))) (by decide) 6 r1 pos
    (by simp [hr1, setR_other, hz 14 (by decide)])
  obtain ⟨r2, hr2⟩ : ∃ x, x = setR r1 11 (r1 11 + 6 * r1 rW1) := ⟨_, rfl⟩; rw [← hr2] at s2
  have s3 := runs_inc (w := w) (11 : Fin 26) r2 pos
  obtain ⟨r3, hr3⟩ : ∃ x, x = setR r2 11 (r2 11 + 1) := ⟨_, rfl⟩; rw [← hr3] at s3
  have s4 := addCopies_spec (w := w) rW1 13 14 (fin_ne_of_lt (Nat.lt_trans hW1 (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hW1 (by decide))) (by decide) 1 r3 pos
    (by simp [hr3, hr2, hr1, setR_other, hz 14 (by decide)])
  obtain ⟨r4, hr4⟩ : ∃ x, x = setR r3 13 (r3 13 + 1 * r3 rW1) := ⟨_, rfl⟩; rw [← hr4] at s4
  have h1W1 : r1 rW1 = ρ rW + 1 := by simp only [hr1, setR_lt7_11 _ _ rW1 hW1, hW1eq]
  have h3W1 : r3 rW1 = ρ rW + 1 := by simp only [hr3, hr2, setR_lt7_11 _ _ rW1 hW1, h1W1]
  have h4W1 : r4 rW1 = ρ rW + 1 := by simp only [hr4, setR_lt7_13 _ _ rW1 hW1, h3W1]
  have hz4 : ZeroFrom 14 r4 := fun i hi => by
    simp only [hr4, hr3, hr2, hr1, setR_ge14_13 _ _ i hi, setR_ge14_11 _ _ i hi]; exact hz i hi
  have h4_13 : r4 13 = ρ rW + 1 := by
    simp only [hr4, setR_same, h3W1]; simp [hr3, hr2, hr1, setR_other, h13]
  have h4_11 : r4 11 = ρ rP + 6 * (ρ rW + 1) + 1 := by
    simp only [hr4, setR_other _ _ (by decide : (11 : Fin 26) ≠ 13), hr3, hr2, setR_same, h1W1]
    simp [hr1, setR_same, h11]
  have s5 := addMulLinLoop_spec (m := m) (w := w) rW1 13 11 hW1 (by decide) (by decide) (by decide)
    5 1 (ρ rW + 1) (ρ rP + 6 * (ρ rW + 1) + 1) r4 pos hz4 h4_13 h4_11 (by rw [h4W1]; omega)
  rw [h4W1] at s5
  obtain ⟨r5, hr5⟩ : ∃ x, x = setR (setR r4 11 (ρ rP + 6 * (ρ rW + 1) + 1 + (ρ rW + 1) * (5 * (ρ rW + 1) + 1))) 13 0 := ⟨_, rfl⟩
  rw [← hr5] at s5
  have hz5 : ZeroFrom 14 r5 := fun i hi => by
    simp only [hr5, setR_ge14_13 _ _ i hi, setR_ge14_11 _ _ i hi]; exact hz4 i hi
  have s6 := addCopies_spec (w := w) rW 13 14 (fin_ne_of_lt (Nat.lt_trans hW (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hW (by decide))) (by decide) 1 r5 pos (hz5 14 (by decide))
  obtain ⟨r6, hr6⟩ : ∃ x, x = setR r5 13 (r5 13 + 1 * r5 rW) := ⟨_, rfl⟩; rw [← hr6] at s6
  have h5W : r5 rW = ρ rW := by
    simp only [hr5, hr4, hr3, hr2, hr1, setR_lt7_13 _ _ rW hW, setR_lt7_11 _ _ rW hW]
  have h6W1 : r6 rW1 = ρ rW + 1 := by
    simp only [hr6, hr5, setR_lt7_13 _ _ rW1 hW1, setR_lt7_11 _ _ rW1 hW1, h4W1]
  have hz6 : ZeroFrom 14 r6 := fun i hi => by simp only [hr6, setR_ge14_13 _ _ i hi]; exact hz5 i hi
  have h6_13 : r6 13 = ρ rW := by simp only [hr6, setR_same, h5W]; simp [hr5, setR_same]
  have h6_11 : r6 11 = eM (ρ rW) (ρ rP) := by simp [hr6, hr5, setR_other, setR_same, heM]
  have s7 := addMulLinLoop_spec (m := m) (w := w) rW1 13 11 hW1 (by decide) (by decide) (by decide)
    13 4 (ρ rW) (eM (ρ rW) (ρ rP)) r6 pos hz6 h6_13 h6_11 (by rw [h6W1]; omega)
  rw [h6W1] at s7
  obtain ⟨r7, hr7⟩ : ∃ x, x = setR (setR r6 11 (eM (ρ rW) (ρ rP) + ρ rW * (13 * (ρ rW + 1) + 4))) 13 0 := ⟨_, rfl⟩
  rw [← hr7] at s7
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6 s7)))))
  simp only [List.append_nil] at hseq
  rw [h1W1, h3W1, h5W] at hseq
  have hm2 : (ρ rW + 1) * (5 * (16 * m + 10) + 1 + 10) ≤ (ρ rW + 1) * (90 * m + 70) :=
    Nat.mul_le_mul_left _ (by omega)
  have hm3 : ρ rW * (13 * (16 * m + 10) + 4 + 10) ≤ (ρ rW + 1) * (220 * m + 160) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hsum : (ρ rW + 1) * (90 * m + 70) + (ρ rW + 1) * (220 * m + 160) = (ρ rW + 1) * (310 * m + 230) := by
    rw [← Nat.mul_add]; exact congrArg ((ρ rW + 1) * ·) (by omega)
  refine ⟨r7,
    fun i hi => by simp only [hr7, hr6, hr5, hr4, hr3, hr2, hr1, setR_lt7_13 _ _ i hi, setR_lt7_11 _ _ i hi],
    fun i hi => by simp only [hr7, setR_ge14_13 _ _ i hi, setR_ge14_11 _ _ i hi]; exact hz6 i hi,
    by simp [hr7, hr6, hr5, hr4, hr3, hr2, hr1, setR_other],
    by simp [hr7, hr6, hr5, hr4, hr3, hr2, hr1, setR_other],
    by simp [hr7, hr6, hr5, hr4, hr3, hr2, hr1, setR_other],
    by simp [hr7, hr6, hr5, hr4, hr3, hr2, hr1, setR_other],
    by simp [hr7, setR_other, setR_same, hst],
    by simp [hr7, hr6, hr5, hr4, hr3, hr2, hr1, setR_other],
    by simp [hr7, setR_same],
    runs_mono (by omega) hseq⟩

/-- Setup for reverse `euStepG` Stage B: loads `7 = w`, `10 = divQ + w`, `11 = eM + w * stepSize`. -/
def emitEuStepBRevSetup (rW rW1 rP : Fin 26) : Stmt 25 :=
  .seq (emitEuStepBRevSetup1 rW rW1 rP) (emitEuStepBRevSetup2 rW rW1 rP)

private theorem emitEuStepBRevSetup_spec {m : Nat} {w : List OutSym} (rW rW1 rP : Fin 26)
    (hW : rW.val < 7) (hW1 : rW1.val < 7) (hP : rP.val < 7)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 7 ρ) (hW1eq : ρ rW1 = ρ rW + 1)
    (hPm : ρ rP + euSize (ρ rW) ≤ m) :
    ∃ r2, (∀ i : Fin 26, i.val < 7 → r2 i = ρ i) ∧ ZeroFrom 14 r2 ∧
      r2 7 = ρ rW ∧ r2 8 = 0 ∧ r2 9 = 0 ∧
      r2 10 = divQ (ρ rW) (eD (ρ rW) (ρ rP)) + ρ rW ∧
      r2 11 = eM (ρ rW) (ρ rP) + ρ rW * stepSize (ρ rW + 1) ∧
      r2 12 = 0 ∧ r2 13 = 0 ∧
      Runs w (emitEuStepBRevSetup rW rW1 rP) ρ pos r2 pos
        ((ρ rW + 1) * (310 * m + 230) + 310 * m + 240) [] := by
  have h1 := emitEuStepBRevSetup1_spec (m := m) (w := w) rW rW1 rP hW hW1 hP ρ pos hz hW1eq hPm
  obtain ⟨r1, hlo1, hz1, h1_7, h1_8, h1_9, h1_10, h1_11, h1_12, h1_13, hrun1⟩ := h1
  have h2 := emitEuStepBRevSetup2_spec (m := m) (w := w) rW rW1 rP hW hW1 hP r1 pos hz1 h1_11 h1_13
    (by rw [hlo1 rW1 hW1, hlo1 rW hW]; exact hW1eq) (by rw [hlo1 rP hP, hlo1 rW hW]; exact hPm)
  have hlo1W := hlo1 rW hW; have hlo1P := hlo1 rP hP
  rw [hlo1W, hlo1P] at h2
  obtain ⟨r2, hlo2, hz2, h2_7, h2_8, h2_9, h2_10, h2_11, h2_12, h2_13, hrun2⟩ := h2
  have hseq := runs_seq hrun1 hrun2
  simp only [List.append_nil] at hseq
  exact ⟨r2, fun i hi => by rw [hlo2 i hi, hlo1 i hi], hz2,
    by rw [h2_7, h1_7], by rw [h2_8, h1_8], by rw [h2_9, h1_9], by rw [h2_10, h1_10],
    h2_11, by rw [h2_12, h1_12], h2_13, runs_mono (by omega) hseq⟩

/-- Base step + cleanup for reverse `euStepG` Stage B. -/
def emitEuStepBRevBase (rW1 rNr rIb : Fin 26) : Stmt 25 :=
  .seq (addCopies rIb 8 14 1)
  (.seq (addCopies rW1 8 14 3)
  (.seq (addCopies rIb 9 14 1)
  (.seq (addCopies rW1 9 14 2)
  (.seq (addCopies 11 13 14 1)
  (.seq (emitMulStepRevEmit rNr rW1)
        RMEmitGcdFull.zeroTier2)))))

private theorem emitEuStepBRevBase_spec {m : Nat} {w : List OutSym} (rW rW1 rNr rIb rP : Fin 26)
    (hW1 : rW1.val < 7) (hNr : rNr.val < 7) (hIb : rIb.val < 7)
    (ρ ρ2 : Regs 25) (pos : Nat) (hz : ZeroFrom 7 ρ)
    (hlo2 : ∀ i : Fin 26, i.val < 7 → ρ2 i = ρ i) (hz2 : ZeroFrom 14 ρ2)
    (h2_7 : ρ2 7 = 0) (h2_8 : ρ2 8 = 0) (h2_9 : ρ2 9 = 0)
    (h2_10 : ρ2 10 = divQ (ρ rW) (eD (ρ rW) (ρ rP)))
    (h2_11 : ρ2 11 = eM (ρ rW) (ρ rP)) (h2_12 : ρ2 12 = 0) (h2_13 : ρ2 13 = 0)
    (hW1eq : ρ rW1 = ρ rW + 1)
    (hIbm : ρ rIb + 5 * (ρ rW + 1) ≤ m) (hNrm : ρ rNr + (ρ rW + 1) ≤ m)
    (hPm : ρ rP + euSize (ρ rW) ≤ m)
    (hIbP : Out (ρ rIb) (4 * (ρ rW + 1) + 1) (ρ rP) (euSize (ρ rW)))
    (hNrP : Out (ρ rNr) (ρ rW + 1) (ρ rP) (euSize (ρ rW))) :
    Runs w (emitEuStepBRevBase rW1 rNr rIb) ρ2 pos ρ pos
      ((ρ rW + 1) * (9312 * m + 1610) + 6800 * m + 3800)
      (encodeQuantumGates (compile m
        (ccopyG (divQ (ρ rW) (eD (ρ rW) (ρ rP))) (ρ rIb + 3 * (ρ rW + 1)) (eM (ρ rW) (ρ rP)) (ρ rW + 1) ++
         modaddG (ρ rIb + 2 * (ρ rW + 1)) (eM (ρ rW) (ρ rP)) (ρ rNr) (ρ rW + 1) (eM (ρ rW) (ρ rP) + (ρ rW + 1)) ++
         modaddG (ρ rIb + 3 * (ρ rW + 1)) (ρ rIb + 3 * (ρ rW + 1)) (ρ rNr) (ρ rW + 1)
           (eM (ρ rW) (ρ rP) + (ρ rW + 1) + modaddSize (ρ rW + 1))).reverse)) := by
  have heu : euSize (ρ rW) = 4 * (ρ rW + 1) + 1 + divSize (ρ rW) (ρ rW + 1) +
      (ρ rW + 1) * stepSize (ρ rW + 1) + 4 * (ρ rW + 1) + 1 := rfl
  have hst1 : stepSize (ρ rW + 1) ≤ (ρ rW + 1) * stepSize (ρ rW + 1) := by
    calc stepSize (ρ rW + 1) = 1 * stepSize (ρ rW + 1) := (Nat.one_mul _).symm
      _ ≤ (ρ rW + 1) * stepSize (ρ rW + 1) := Nat.mul_le_mul_right _ (Nat.succ_pos _)
  have hdivQ : divQ (ρ rW) (eD (ρ rW) (ρ rP)) = ρ rP + 5 * (ρ rW + 1) + 1 := by unfold divQ eD; omega
  have heM_ge : ρ rP + 6 * (ρ rW + 1) + 1 ≤ eM (ρ rW) (ρ rP) := by unfold eM eD divSize divStepSize; omega
  unfold Out at hIbP hNrP
  have s1 := addCopies_spec (w := w) rIb 8 14 (fin_ne_of_lt (Nat.lt_trans hIb (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hIb (by decide))) (by decide) 1 ρ2 pos (hz2 14 (by decide))
  obtain ⟨r1, hr1⟩ : ∃ x, x = setR ρ2 8 (ρ2 8 + 1 * ρ2 rIb) := ⟨_, rfl⟩; rw [← hr1] at s1
  have s2 := addCopies_spec (w := w) rW1 8 14 (fin_ne_of_lt (Nat.lt_trans hW1 (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hW1 (by decide))) (by decide) 3 r1 pos
    (by simp [hr1, setR_other, hz2 14 (by decide)])
  obtain ⟨r2, hr2⟩ : ∃ x, x = setR r1 8 (r1 8 + 3 * r1 rW1) := ⟨_, rfl⟩; rw [← hr2] at s2
  have s3 := addCopies_spec (w := w) rIb 9 14 (fin_ne_of_lt (Nat.lt_trans hIb (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hIb (by decide))) (by decide) 1 r2 pos
    (by simp [hr2, hr1, setR_other, hz2 14 (by decide)])
  obtain ⟨r3, hr3⟩ : ∃ x, x = setR r2 9 (r2 9 + 1 * r2 rIb) := ⟨_, rfl⟩; rw [← hr3] at s3
  have s4 := addCopies_spec (w := w) rW1 9 14 (fin_ne_of_lt (Nat.lt_trans hW1 (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hW1 (by decide))) (by decide) 2 r3 pos
    (by simp [hr3, hr2, hr1, setR_other, hz2 14 (by decide)])
  obtain ⟨r4, hr4⟩ : ∃ x, x = setR r3 9 (r3 9 + 2 * r3 rW1) := ⟨_, rfl⟩; rw [← hr4] at s4
  have s5 := addCopies_spec (w := w) 11 13 14 (by decide) (by decide) (by decide) 1 r4 pos
    (by simp [hr4, hr3, hr2, hr1, setR_other, hz2 14 (by decide)])
  obtain ⟨r5, hr5⟩ : ∃ x, x = setR r4 13 (r4 13 + 1 * r4 11) := ⟨_, rfl⟩; rw [← hr5] at s5
  have hρ2Ib : ρ2 rIb = ρ rIb := hlo2 rIb hIb
  have h1W1 : r1 rW1 = ρ rW + 1 := by simp only [hr1, setR_lt7_8 _ _ rW1 hW1, hlo2 rW1 hW1, hW1eq]
  have h2Ib : r2 rIb = ρ rIb := by simp only [hr2, hr1, setR_lt7_8 _ _ rIb hIb, hρ2Ib]
  have h3W1 : r3 rW1 = ρ rW + 1 := by simp only [hr3, hr2, setR_lt7_9 _ _ rW1 hW1, setR_lt7_8 _ _ rW1 hW1, h1W1]
  have h4_11 : r4 11 = eM (ρ rW) (ρ rP) := by simp [hr4, hr3, hr2, hr1, setR_other, h2_11]
  have hlo5 : ∀ i : Fin 26, i.val < 7 → r5 i = ρ i := fun i hi => by
    simp only [hr5, hr4, hr3, hr2, hr1, setR_lt7_13 _ _ i hi, setR_lt7_9 _ _ i hi, setR_lt7_8 _ _ i hi]
    exact hlo2 i hi
  have hz5 : ZeroFrom 14 r5 := fun i hi => by
    simp only [hr5, hr4, hr3, hr2, hr1, setR_ge14_13 _ _ i hi, setR_ge14_9 _ _ i hi, setR_ge14_8 _ _ i hi]
    exact hz2 i hi
  have h5_8 : r5 8 = ρ rIb + 3 * (ρ rW + 1) := by
    simp only [hr5, hr4, hr3, setR_other _ _ (by decide : (8 : Fin 26) ≠ 13),
      setR_other _ _ (by decide : (8 : Fin 26) ≠ 9)]
    simp only [hr2, setR_same, h1W1]; simp [hr1, setR_same, h2_8, hρ2Ib]
  have h5_9 : r5 9 = ρ rIb + 2 * (ρ rW + 1) := by
    simp only [hr5, setR_other _ _ (by decide : (9 : Fin 26) ≠ 13), hr4, setR_same, h3W1]
    simp only [hr3, setR_same, h2Ib]; simp [hr2, hr1, setR_other, h2_9]
  have h5_10 : r5 10 = divQ (ρ rW) (eD (ρ rW) (ρ rP)) := by simp [hr5, hr4, hr3, hr2, hr1, setR_other, h2_10]
  have h5_12 : r5 12 = 0 := by simp [hr5, hr4, hr3, hr2, hr1, setR_other, h2_12]
  have h5_13 : r5 13 = eM (ρ rW) (ρ rP) := by
    simp only [hr5, setR_same, h4_11]; simp [hr4, hr3, hr2, hr1, setR_other, h2_13]
  have h5W1 : r5 rW1 = ρ rW + 1 := by rw [hlo5 rW1 hW1, hW1eq]
  have h5Nr : r5 rNr = ρ rNr := hlo5 rNr hNr
  have s6 := emitMulStepRevEmit_spec (m := m) (w := w) rNr rW1 hNr hW1 r5 pos hz5 h5_12
    (by rw [h5W1]; omega)
    (by rw [h5_8, h5W1]; omega) (by rw [h5_9, h5W1]; omega) (by rw [h5_10, hdivQ]; omega)
    (by rw [h5Nr, h5W1]; exact hNrm) (by rw [h5_13, h5W1]; unfold eM eD at *; omega)
    (by rw [h5_8, h5_13, h5W1]; unfold Out eM eD; omega)
    (by rw [h5_9, h5_13, h5W1]; unfold Out eM eD; omega)
    (by rw [h5Nr, h5_13, h5W1]; unfold Out eM eD; omega)
    (by rw [h5_10, h5_13, hdivQ]; left; omega)
  rw [h5_8, h5_9, h5_10, h5_13, h5Nr, h5W1] at s6
  have hzt := RMEmitGcdFull.zeroTier2_spec (w := w) ρ r5 pos m hz hlo5 hz5 (fun i hi1 hi2 => by
    rcases i with ⟨v, hv⟩; dsimp only at hi1 hi2
    have : v = 7 ∨ v = 8 ∨ v = 9 ∨ v = 10 ∨ v = 11 ∨ v = 12 ∨ v = 13 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change r5 7 ≤ m; simp [hr5, hr4, hr3, hr2, hr1, setR_other, h2_7]
    · change r5 8 ≤ m; rw [h5_8]; omega
    · change r5 9 ≤ m; rw [h5_9]; omega
    · change r5 10 ≤ m; rw [h5_10, hdivQ]; omega
    · change r5 11 ≤ m; simp [hr5, setR_other, h4_11]; unfold eM eD at *; omega
    · change r5 12 ≤ m; rw [h5_12]; omega
    · change r5 13 ≤ m; rw [h5_13]; unfold eM eD at *; omega)
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6 hzt)))))
  simp only [List.nil_append, List.append_nil] at hseq
  rw [hρ2Ib, h1W1, h2Ib, h3W1, h4_11] at hseq
  have heM_le : eM (ρ rW) (ρ rP) ≤ m := by unfold eM eD at *; omega
  exact runs_mono (by omega) hseq

/-- Reverse `euStepG` Stage B: `(mulLoopG ...).reverse`. -/
def emitEuStepBRev (rW rW1 rNr rIb rP : Fin 26) : Stmt 25 :=
  .seq (emitEuStepBRevSetup rW rW1 rP)
  (.seq (emitMulLoopRevTail rNr rW1)
        (emitEuStepBRevBase rW1 rNr rIb))

theorem emitEuStepBRev_spec {m : Nat} {w : List OutSym} (rW rW1 rNr rIb rP : Fin 26)
    (hW : rW.val < 7) (hW1 : rW1.val < 7) (hNr : rNr.val < 7) (hIb : rIb.val < 7) (hP : rP.val < 7)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 7 ρ) (hW1eq : ρ rW1 = ρ rW + 1)
    (hIbm : ρ rIb + 5 * (ρ rW + 1) ≤ m) (hNrm : ρ rNr + (ρ rW + 1) ≤ m)
    (hPm : ρ rP + euSize (ρ rW) ≤ m)
    (hIbP : Out (ρ rIb) (4 * (ρ rW + 1) + 1) (ρ rP) (euSize (ρ rW)))
    (hNrP : Out (ρ rNr) (ρ rW + 1) (ρ rP) (euSize (ρ rW))) :
    Runs w (emitEuStepBRev rW rW1 rNr rIb rP) ρ pos ρ pos
      ((ρ rW + 1) * ((ρ rW + 1) * (9312 * m + 1610) + 7600 * m + 4400) + 7200 * m + 4100)
      (encodeQuantumGates (compile m
        (mulLoopG (ρ rNr) (ρ rW + 1) (ρ rIb + 3 * (ρ rW + 1)) (ρ rIb + 2 * (ρ rW + 1))
          (divQ (ρ rW) (eD (ρ rW) (ρ rP))) (ρ rW + 1) (eM (ρ rW) (ρ rP))).reverse)) := by
  have heu : euSize (ρ rW) = 4 * (ρ rW + 1) + 1 + divSize (ρ rW) (ρ rW + 1) +
      (ρ rW + 1) * stepSize (ρ rW + 1) + 4 * (ρ rW + 1) + 1 := rfl
  have hdivQ : divQ (ρ rW) (eD (ρ rW) (ρ rP)) = ρ rP + 5 * (ρ rW + 1) + 1 := by unfold divQ eD; omega
  have heM_ge : ρ rP + 6 * (ρ rW + 1) + 1 ≤ eM (ρ rW) (ρ rP) := by unfold eM eD divSize divStepSize; omega
  unfold Out at hNrP
  have hset := emitEuStepBRevSetup_spec (m := m) (w := w) rW rW1 rP hW hW1 hP ρ pos hz hW1eq hPm
  obtain ⟨ρ1, hlo1, hz1, h1_7, h1_8, h1_9, h1_10, h1_11, h1_12, h1_13, hrunSet⟩ := hset
  have hlo1Nr := hlo1 rNr hNr; have hlo1W1 := hlo1 rW1 hW1
  have htail := emitMulLoopRevTail_spec (m := m) (w := w) rNr rW1 hNr hW1
    (ρ rW) (divQ (ρ rW) (eD (ρ rW) (ρ rP))) (eM (ρ rW) (ρ rP)) ρ1 pos hz1
    (by rw [hlo1W1, hW1eq]; omega)
    h1_7 h1_8 h1_9 h1_10 (by rw [hlo1W1, hW1eq]; exact h1_11) h1_12 h1_13
    (by rw [hdivQ]; omega) (by rw [hlo1Nr, hlo1W1, hW1eq]; exact hNrm)
    (by rw [hlo1W1, hW1eq]; unfold eM eD at *; omega)
    (by rw [hlo1Nr, hlo1W1, hW1eq]; unfold Out eM eD
        have : stepSize (ρ rW + 1) + ρ rW * stepSize (ρ rW + 1) = (ρ rW + 1) * stepSize (ρ rW + 1) := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        omega)
    (by rw [hlo1W1, hW1eq, hdivQ]; left; omega)
  rw [hlo1Nr, hlo1W1, hW1eq] at htail
  obtain ⟨ρ2, hlo2, hz2, h2_7, h2_8, h2_9, h2_10, h2_11, h2_12, h2_13, hrunTail⟩ := htail
  have hlo2' : ∀ i : Fin 26, i.val < 7 → ρ2 i = ρ i := fun i hi => by rw [hlo2 i hi, hlo1 i hi]
  have hbase := emitEuStepBRevBase_spec (m := m) (w := w) rW rW1 rNr rIb rP hW1 hNr hIb
    ρ ρ2 pos hz hlo2' hz2 h2_7 h2_8 h2_9 h2_10 h2_11 h2_12 h2_13 hW1eq hIbm hNrm hPm hIbP hNrP
  have hseq := runs_seq hrunSet (runs_seq hrunTail hbase)
  simp only [List.nil_append] at hseq
  have hout :
      encodeQuantumGates (compile m
        (mulLoopG (ρ rNr) (ρ rW + 1) (eM (ρ rW) (ρ rP) + 12 * (ρ rW + 1) + 4)
          (eM (ρ rW) (ρ rP) + 6 * (ρ rW + 1) + 2) (divQ (ρ rW) (eD (ρ rW) (ρ rP)) + 1) (ρ rW)
          (eM (ρ rW) (ρ rP) + stepSize (ρ rW + 1))).reverse) ++
      encodeQuantumGates (compile m
        (ccopyG (divQ (ρ rW) (eD (ρ rW) (ρ rP))) (ρ rIb + 3 * (ρ rW + 1)) (eM (ρ rW) (ρ rP)) (ρ rW + 1) ++
         modaddG (ρ rIb + 2 * (ρ rW + 1)) (eM (ρ rW) (ρ rP)) (ρ rNr) (ρ rW + 1) (eM (ρ rW) (ρ rP) + (ρ rW + 1)) ++
         modaddG (ρ rIb + 3 * (ρ rW + 1)) (ρ rIb + 3 * (ρ rW + 1)) (ρ rNr) (ρ rW + 1)
           (eM (ρ rW) (ρ rP) + (ρ rW + 1) + modaddSize (ρ rW + 1))).reverse) =
      encodeQuantumGates (compile m
        (mulLoopG (ρ rNr) (ρ rW + 1) (ρ rIb + 3 * (ρ rW + 1)) (ρ rIb + 2 * (ρ rW + 1))
          (divQ (ρ rW) (eD (ρ rW) (ρ rP))) (ρ rW + 1) (eM (ρ rW) (ρ rP))).reverse) := by
    have h1 : eM (ρ rW) (ρ rP) + (ρ rW + 1) + modaddSize (ρ rW + 1) + 5 * (ρ rW + 1) + 2 =
        eM (ρ rW) (ρ rP) + 12 * (ρ rW + 1) + 4 := by unfold modaddSize; omega
    have h2 : eM (ρ rW) (ρ rP) + (ρ rW + 1) + 5 * (ρ rW + 1) + 2 =
        eM (ρ rW) (ρ rP) + 6 * (ρ rW + 1) + 2 := by omega
    have hml : mulLoopG (ρ rNr) (ρ rW + 1) (ρ rIb + 3 * (ρ rW + 1)) (ρ rIb + 2 * (ρ rW + 1))
          (divQ (ρ rW) (eD (ρ rW) (ρ rP))) (ρ rW + 1) (eM (ρ rW) (ρ rP)) =
        (ccopyG (divQ (ρ rW) (eD (ρ rW) (ρ rP))) (ρ rIb + 3 * (ρ rW + 1)) (eM (ρ rW) (ρ rP)) (ρ rW + 1) ++
         modaddG (ρ rIb + 2 * (ρ rW + 1)) (eM (ρ rW) (ρ rP)) (ρ rNr) (ρ rW + 1) (eM (ρ rW) (ρ rP) + (ρ rW + 1)) ++
         modaddG (ρ rIb + 3 * (ρ rW + 1)) (ρ rIb + 3 * (ρ rW + 1)) (ρ rNr) (ρ rW + 1)
           (eM (ρ rW) (ρ rP) + (ρ rW + 1) + modaddSize (ρ rW + 1))) ++
        mulLoopG (ρ rNr) (ρ rW + 1)
          (eM (ρ rW) (ρ rP) + (ρ rW + 1) + modaddSize (ρ rW + 1) + 5 * (ρ rW + 1) + 2)
          (eM (ρ rW) (ρ rP) + (ρ rW + 1) + 5 * (ρ rW + 1) + 2)
          (divQ (ρ rW) (eD (ρ rW) (ρ rP)) + 1) (ρ rW)
          (eM (ρ rW) (ρ rP) + stepSize (ρ rW + 1)) := rfl
    rw [hml, h1, h2]; simp only [List.reverse_append, encodeQuantumGates_compile_append, List.append_assoc]
  rw [hout] at hseq
  have hmul : (ρ rW + 1) * (310 * m + 230) +
      (ρ rW * ((ρ rW + 1) * (9312 * m + 1610) + 7200 * m + 4100) +
       (ρ rW + 1) * (9312 * m + 1610)) ≤
      (ρ rW + 1) * ((ρ rW + 1) * (9312 * m + 1610) + 7600 * m + 4400) := by
    have hsplit : (ρ rW + 1) * ((ρ rW + 1) * (9312 * m + 1610) + 7600 * m + 4400) =
        ρ rW * ((ρ rW + 1) * (9312 * m + 1610) + 7600 * m + 4400) +
        ((ρ rW + 1) * (9312 * m + 1610) + 7600 * m + 4400) := by
      rw [Nat.add_mul, Nat.one_mul]
    have hle1 : ρ rW * ((ρ rW + 1) * (9312 * m + 1610) + 7200 * m + 4100) + ρ rW * (310 * m + 230) ≤
        ρ rW * ((ρ rW + 1) * (9312 * m + 1610) + 7600 * m + 4400) := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
    have hle2 : (ρ rW + 1) * (310 * m + 230) = ρ rW * (310 * m + 230) + (310 * m + 230) := by
      rw [Nat.add_mul, Nat.one_mul]
    omega
  exact runs_mono (by omega) hseq

/-- Reverse `euStepG` Stage A: `([AG.x p] ++ geqG ... ++ divG ...).reverse`. -/
def emitEuStepARev (rW rW1 rIb rP rTmp : Fin 26) : Stmt 25 :=
  .seq (addCopies rIb rTmp 14 1)
  (.seq (addCopies rW1 rTmp 14 1)
  (.seq (addCopies rW1 rP 14 4)
  (.seq (.inc rP)
  (.seq (emitDivRevAt rIb rTmp rW rW1 rP)
  (.seq (RMEmitGcdFull.subCopies rW1 rP 14 4)
  (.seq (.dec rP)
  (.seq (zeroReg rTmp)
  (.seq (emitGeqLinRev rIb rP rW1 rP 1 0 0 0 1 0)
        (emitXOff rP 0)))))))))

theorem emitEuStepARev_spec {m : Nat} {w : List OutSym} (rW rW1 rIb rP rTmp : Fin 26)
    (hW : rW.val < 7) (hW1 : rW1.val < 7) (hIb : rIb.val < 7) (hP : rP.val < 7) (hTmp : rTmp.val < 7)
    (hP_W : rP ≠ rW) (hP_W1 : rP ≠ rW1) (hP_Ib : rP ≠ rIb) (hP_Tmp : rP ≠ rTmp)
    (hTmp_W : rTmp ≠ rW) (hTmp_W1 : rTmp ≠ rW1) (hTmp_Ib : rTmp ≠ rIb)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 7 ρ) (hTmp0 : ρ rTmp = 0)
    (hW1eq : ρ rW1 = ρ rW + 1)
    (hIbm : ρ rIb + 5 * (ρ rW + 1) ≤ m)
    (hPm : ρ rP + euSize (ρ rW) ≤ m)
    (hIbP : Out (ρ rIb) (4 * (ρ rW + 1) + 1) (ρ rP) (euSize (ρ rW))) :
    Runs w (emitEuStepARev rW rW1 rIb rP rTmp) ρ pos ρ pos
      ((ρ rW + 1) * ((ρ rW + 1) * (2880 * m + 520) + 5600 * m + 3000) + 4600 * m + 3400)
      (encodeQuantumGates (compile m
        ([AG.x (ρ rP)] ++
         geqG (ρ rIb + (ρ rW + 1)) (ρ rP) (ρ rW + 1) (ρ rP + (ρ rW + 1)) ++
         divG (ρ rIb) (ρ rIb + (ρ rW + 1)) (ρ rW) (ρ rW + 1) (eD (ρ rW) (ρ rP))).reverse)) := by
  have heu : euSize (ρ rW) = 4 * (ρ rW + 1) + 1 + divSize (ρ rW) (ρ rW + 1) +
      (ρ rW + 1) * stepSize (ρ rW + 1) + 4 * (ρ rW + 1) + 1 := rfl
  have heD : eD (ρ rW) (ρ rP) = ρ rP + 4 * (ρ rW + 1) + 1 := rfl
  have hgs : geqSize (ρ rW + 1) = 3 * (ρ rW + 1) + 1 := rfl
  have hz14 : ZeroFrom 14 ρ := fun i hi => hz i (by omega)
  unfold Out at hIbP
  have s1 := addCopies_spec (w := w) rIb rTmp 14 hTmp_Ib.symm
    (fin_ne_of_lt (Nat.lt_trans hIb (by decide))) (fin_ne_of_lt (Nat.lt_trans hTmp (by decide)))
    1 ρ pos (hz 14 (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ rTmp (ρ rTmp + 1 * ρ rIb) := ⟨_, rfl⟩; rw [← hρ1] at s1
  have s2 := addCopies_spec (w := w) rW1 rTmp 14 hTmp_W1.symm
    (fin_ne_of_lt (Nat.lt_trans hW1 (by decide))) (fin_ne_of_lt (Nat.lt_trans hTmp (by decide)))
    1 ρ1 pos (by simp only [hρ1]; rw [setR_other _ _ (Ne.symm (fin_ne_of_lt (Nat.lt_trans hTmp (by decide))))]; exact hz 14 (by decide))
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 rTmp (ρ1 rTmp + 1 * ρ1 rW1) := ⟨_, rfl⟩; rw [← hρ2] at s2
  have s3 := addCopies_spec (w := w) rW1 rP 14 hP_W1.symm
    (fin_ne_of_lt (Nat.lt_trans hW1 (by decide))) (fin_ne_of_lt (Nat.lt_trans hP (by decide)))
    4 ρ2 pos (by simp only [hρ2, hρ1]; rw [setR_other _ _ (Ne.symm (fin_ne_of_lt (Nat.lt_trans hTmp (by decide)))), setR_other _ _ (Ne.symm (fin_ne_of_lt (Nat.lt_trans hTmp (by decide))))]; exact hz 14 (by decide))
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 rP (ρ2 rP + 4 * ρ2 rW1) := ⟨_, rfl⟩; rw [← hρ3] at s3
  have s4 := runs_inc (w := w) rP ρ3 pos
  obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 rP (ρ3 rP + 1) := ⟨_, rfl⟩; rw [← hρ4] at s4
  have h1W1 : ρ1 rW1 = ρ rW + 1 := by simp [hρ1, setR_other _ _ hTmp_W1.symm, hW1eq]
  have h2W1 : ρ2 rW1 = ρ rW + 1 := by simp [hρ2, setR_other _ _ hTmp_W1.symm, h1W1]
  have h4W : ρ4 rW = ρ rW := by
    simp [hρ4, hρ3, hρ2, hρ1, setR_other _ _ hP_W.symm, setR_other _ _ hTmp_W.symm]
  have h4W1 : ρ4 rW1 = ρ rW + 1 := by simp [hρ4, hρ3, setR_other _ _ hP_W1.symm, h2W1]
  have h4Ib : ρ4 rIb = ρ rIb := by
    simp [hρ4, hρ3, hρ2, hρ1, setR_other _ _ hP_Ib.symm, setR_other _ _ hTmp_Ib.symm]
  have h4Tmp : ρ4 rTmp = ρ rIb + (ρ rW + 1) := by
    simp only [hρ4, hρ3, setR_other _ _ hP_Tmp.symm, hρ2, setR_same, h1W1]; simp only [hρ1, setR_same, hTmp0]; omega
  have h4P : ρ4 rP = eD (ρ rW) (ρ rP) := by
    simp only [hρ4, hρ3, setR_same, h2W1]; simp only [hρ2, hρ1, setR_other _ _ hP_Tmp, heD]
  have hz4 : ZeroFrom 7 ρ4 := fun i hi => by
    simp only [hρ4, hρ3, hρ2, hρ1]
    rw [setR_other _ _ (Ne.symm (fin_ne_of_lt (Nat.lt_of_lt_of_le hP hi))),
        setR_other _ _ (Ne.symm (fin_ne_of_lt (Nat.lt_of_lt_of_le hP hi))),
        setR_other _ _ (Ne.symm (fin_ne_of_lt (Nat.lt_of_lt_of_le hTmp hi))),
        setR_other _ _ (Ne.symm (fin_ne_of_lt (Nat.lt_of_lt_of_le hTmp hi)))]
    exact hz i hi
  have s5 := emitDivRevAt_spec (m := m) (w := w) rIb rTmp rW rW1 rP hIb hTmp hW hW1 hP ρ4 pos hz4
    (by rw [h4W1, h4W]) (by rw [h4Ib, h4W]; omega) (by rw [h4Tmp, h4W]; omega)
    (by rw [h4P, h4W, heD]; omega)
    (by rw [h4Ib, h4W, h4P, heD]; unfold Out; omega)
    (by rw [h4Tmp, h4W, h4P, heD]; unfold Out; omega)
  rw [h4Ib, h4Tmp, h4W, h4P] at s5
  have s6 := RMEmitGcdFull.subCopies_spec (w := w) rW1 rP 14 hP_W1.symm
    (fin_ne_of_lt (Nat.lt_trans hW1 (by decide))) (fin_ne_of_lt (Nat.lt_trans hP (by decide)))
    4 ρ4 pos (hz4 14 (by decide))
  obtain ⟨ρ5, hρ5⟩ : ∃ x, x = setR ρ4 rP (ρ4 rP - 4 * ρ4 rW1) := ⟨_, rfl⟩; rw [← hρ5] at s6
  have s7 := runs_dec (w := w) rP ρ5 pos
  obtain ⟨ρ6, hρ6⟩ : ∃ x, x = setR ρ5 rP (ρ5 rP - 1) := ⟨_, rfl⟩; rw [← hρ6] at s7
  have h6Tmp : ρ6 rTmp = ρ rIb + (ρ rW + 1) := by
    simp [hρ6, hρ5, setR_other _ _ hP_Tmp.symm, h4Tmp]
  have s8 := zeroReg_spec (w := w) rTmp (ρ6 rTmp) ρ6 pos rfl
  have hfin : setR ρ6 rTmp 0 = ρ := by
    funext i; by_cases h1 : i = rTmp
    · subst h1; simp [setR_same, hTmp0]
    · rw [setR_other _ _ h1]
      by_cases h2 : i = rP
      · subst h2; simp only [hρ6, hρ5, setR_same, h4P, h4W1, heD]; omega
      · simp [hρ6, hρ5, hρ4, hρ3, hρ2, hρ1, setR_other _ _ h1, setR_other _ _ h2]
  rw [hfin] at s8
  have s9 := emitGeqLinRev_spec (m := m) (w := w) rIb rP rW1 rP
    (by omega) (by omega) (by omega) (by omega) 1 0 0 0 1 0 ρ pos hz14
    (by omega) (by rw [hW1eq]; omega) (by rw [hW1eq]; omega) (by rw [hW1eq]; omega)
    (by rw [hW1eq]; unfold Out; omega) (by rw [hW1eq]; unfold Out; left; omega)
  rw [hW1eq] at s9
  have s10 := emitXOff_spec (m := m) (w := w) rP (by omega) 0 ρ pos hz14 (by omega)
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5
    (runs_seq s6 (runs_seq s7 (runs_seq s8 (runs_seq s9 s10))))))))
  simp only [List.nil_append, Nat.add_zero, Nat.one_mul, Nat.zero_mul] at hseq
  rw [h1W1, h2W1, h4W1, h6Tmp] at hseq
  have hout :
      encodeQuantumGates (compile m (divG (ρ rIb) (ρ rIb + (ρ rW + 1)) (ρ rW) (ρ rW + 1) (eD (ρ rW) (ρ rP))).reverse) ++
      (encodeQuantumGates (compile m (geqG (ρ rIb + (ρ rW + 1)) (ρ rP) (ρ rW + 1) (ρ rP + (ρ rW + 1))).reverse) ++
       encodeQuantumGates (compile m [AG.x (ρ rP)])) =
      encodeQuantumGates (compile m
        ([AG.x (ρ rP)] ++
         geqG (ρ rIb + (ρ rW + 1)) (ρ rP) (ρ rW + 1) (ρ rP + (ρ rW + 1)) ++
         divG (ρ rIb) (ρ rIb + (ρ rW + 1)) (ρ rW) (ρ rW + 1) (eD (ρ rW) (ρ rP))).reverse) := by
    simp only [List.reverse_append, List.reverse_singleton, encodeQuantumGates_compile_append, List.append_assoc]
  rw [← hout]
  have hmul : (ρ rW + 1) * ((ρ rW + 1) * (2880 * m + 520) + 3400 * m + 2400) +
      (ρ rW + 1) * (2112 * m + 380) ≤
      (ρ rW + 1) * ((ρ rW + 1) * (2880 * m + 520) + 5600 * m + 3000) := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left (ρ rW + 1) (by omega)
  exact runs_mono (by omega) hseq

/-- Full state-preserving reverse `euStepG` emitter (reading Tier-1 regs `< 7`, preserving `ρ`). -/
def emitEuStepRevAt (rW rW1 rNr rIb rP rTmp : Fin 26) : Stmt 25 :=
  .seq (emitEuStepCRev rW rW1 rIb rP)
  (.seq (emitEuStepBRev rW rW1 rNr rIb rP)
        (emitEuStepARev rW rW1 rIb rP rTmp))

theorem emitEuStepRevAt_spec {m : Nat} {w : List OutSym} (rW rW1 rNr rIb rP rTmp : Fin 26)
    (hW : rW.val < 7) (hW1 : rW1.val < 7) (hNr : rNr.val < 7) (hIb : rIb.val < 7)
    (hP : rP.val < 7) (hTmp : rTmp.val < 7)
    (hP_W : rP ≠ rW) (hP_W1 : rP ≠ rW1) (hP_Ib : rP ≠ rIb) (hP_Tmp : rP ≠ rTmp)
    (hTmp_W : rTmp ≠ rW) (hTmp_W1 : rTmp ≠ rW1) (hTmp_Ib : rTmp ≠ rIb)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 7 ρ) (hTmp0 : ρ rTmp = 0)
    (hW1eq : ρ rW1 = ρ rW + 1)
    (hIbm : ρ rIb + 5 * (ρ rW + 1) ≤ m) (hNrm : ρ rNr + (ρ rW + 1) ≤ m)
    (hPm : ρ rP + euSize (ρ rW) ≤ m)
    (hIbP : Out (ρ rIb) (4 * (ρ rW + 1) + 1) (ρ rP) (euSize (ρ rW)))
    (hNrP : Out (ρ rNr) (ρ rW + 1) (ρ rP) (euSize (ρ rW))) :
    Runs w (emitEuStepRevAt rW rW1 rNr rIb rP rTmp) ρ pos ρ pos
      ((ρ rW + 1) * ((ρ rW + 1) * (12192 * m + 2130) + 16000 * m + 8150) + 17400 * m + 11100)
      (encodeQuantumGates (compile m
        (euStepG (ρ rIb) (ρ rIb + (ρ rW + 1)) (ρ rIb + 2 * (ρ rW + 1))
          (ρ rIb + 3 * (ρ rW + 1)) (ρ rIb + 4 * (ρ rW + 1)) (ρ rNr) (ρ rW) (ρ rP)).reverse)) := by
  have hC := emitEuStepCRev_spec (m := m) (w := w) rW rW1 rIb rP
    hW hW1 hIb hP ρ pos hz hW1eq hIbm hPm hIbP
  have hB := emitEuStepBRev_spec (m := m) (w := w) rW rW1 rNr rIb rP
    hW hW1 hNr hIb hP ρ pos hz hW1eq hIbm hNrm hPm hIbP hNrP
  have hA := emitEuStepARev_spec (m := m) (w := w) rW rW1 rIb rP rTmp
    hW hW1 hIb hP hTmp hP_W hP_W1 hP_Ib hP_Tmp hTmp_W hTmp_W1 hTmp_Ib
    ρ pos hz hTmp0 hW1eq hIbm hPm hIbP
  have hseq := runs_seq hC (runs_seq hB hA)
  have hout :
      encodeQuantumGates (compile m
        (selG (ρ rP + 3 * (ρ rW + 1)) (ρ rIb + (ρ rW + 1)) (ρ rIb) (eS (ρ rW) (ρ rP)) (ρ rW + 1) ++
         selG (ρ rP + 3 * (ρ rW + 1)) (divR (ρ rW) (ρ rW + 1) (eD (ρ rW) (ρ rP)))
           (ρ rIb + (ρ rW + 1)) (eS (ρ rW) (ρ rP) + (ρ rW + 1)) (ρ rW + 1) ++
         selG (ρ rP + 3 * (ρ rW + 1)) (ρ rIb + 3 * (ρ rW + 1)) (ρ rIb + 2 * (ρ rW + 1))
           (eS (ρ rW) (ρ rP) + 2 * (ρ rW + 1)) (ρ rW + 1) ++
         selG (ρ rP + 3 * (ρ rW + 1))
           (mulRes (ρ rW + 1) (ρ rIb + 2 * (ρ rW + 1)) (ρ rW + 1) (eM (ρ rW) (ρ rP)))
           (ρ rIb + 3 * (ρ rW + 1)) (eS (ρ rW) (ρ rP) + 3 * (ρ rW + 1)) (ρ rW + 1) ++
         [AG.cx (ρ rIb + 4 * (ρ rW + 1)) (eS (ρ rW) (ρ rP) + 4 * (ρ rW + 1)),
          AG.cx (ρ rP + 3 * (ρ rW + 1)) (eS (ρ rW) (ρ rP) + 4 * (ρ rW + 1))]).reverse) ++
      (encodeQuantumGates (compile m
        (mulLoopG (ρ rNr) (ρ rW + 1) (ρ rIb + 3 * (ρ rW + 1)) (ρ rIb + 2 * (ρ rW + 1))
          (divQ (ρ rW) (eD (ρ rW) (ρ rP))) (ρ rW + 1) (eM (ρ rW) (ρ rP))).reverse) ++
       encodeQuantumGates (compile m
        ([AG.x (ρ rP)] ++
         geqG (ρ rIb + (ρ rW + 1)) (ρ rP) (ρ rW + 1) (ρ rP + (ρ rW + 1)) ++
         divG (ρ rIb) (ρ rIb + (ρ rW + 1)) (ρ rW) (ρ rW + 1) (eD (ρ rW) (ρ rP))).reverse)) =
      encodeQuantumGates (compile m
        (euStepG (ρ rIb) (ρ rIb + (ρ rW + 1)) (ρ rIb + 2 * (ρ rW + 1))
          (ρ rIb + 3 * (ρ rW + 1)) (ρ rIb + 4 * (ρ rW + 1)) (ρ rNr) (ρ rW) (ρ rP)).reverse) := by
    unfold euStepG
    simp only [List.reverse_append, encodeQuantumGates_compile_append, List.append_assoc]
  rw [hout] at hseq
  have hmul : (ρ rW + 1) * (2800 * m + 750) +
      ((ρ rW + 1) * ((ρ rW + 1) * (9312 * m + 1610) + 7600 * m + 4400) +
       (ρ rW + 1) * ((ρ rW + 1) * (2880 * m + 520) + 5600 * m + 3000)) ≤
      (ρ rW + 1) * ((ρ rW + 1) * (12192 * m + 2130) + 16000 * m + 8150) := by
    repeat rw [← Nat.mul_add]
    refine Nat.mul_le_mul_left (ρ rW + 1) ?_
    have hsq : (ρ rW + 1) * (9312 * m + 1610) + (ρ rW + 1) * (2880 * m + 520) =
        (ρ rW + 1) * (12192 * m + 2130) := by
      rw [← Nat.mul_add]; exact congrArg ((ρ rW + 1) * ·) (by omega)
    omega
  exact runs_mono (by omega) hseq

end PvsBQP.Stage4.RMEmitGcdEuclid
