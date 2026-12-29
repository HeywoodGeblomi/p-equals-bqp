/-
  Stage4RMEmitSweep.lean — Stage 4: Tiered RM Emitters and `PUniformQuantum` for
  `shorHalfWitnessG`, `cfStepWitnessG`, and `cfSweepWitnessG`

  Closes the full Shor continued-fraction → modular-exponentiation → GCD witness sweep
  post-processing RM-emitter layer:
  - Section 0: Generic `liftStmt` / `runs_liftStmt`, palindrome lemmas
    (`shorHalfWitnessG_reverse`, `cfStepWitnessG_reverse`), and closed-form size helpers
  - Section 1: State-preserving `shorHalfWitnessG` emitter (`emitShorHalfWitnessAt_spec`,
    `Stmt 37`, Tier 0 = `0..7`, `ZeroFrom 8`)
  - Section 2: State-preserving `cfStepWitnessG` emitter (`emitCfStepWitnessAt_spec`,
    `Stmt 49`, Tier 0 = `0..11`, `ZeroFrom 12`)
  - Section 3: State-preserving `cfSweepWitnessG` emitter (`emitCfSweepWitnessAt_spec`,
    `Stmt 61`, Tier 0 = `0..10`, `ZeroFrom 11`)
  - Section 4: End-to-end `PUniformQuantum` theorems for `shorHalfWitnessFamily` and
    `cfSweepWitnessFamily` via `Stage4PolySize.polyTime_of_rm`

  Zero `sorry`, zero `admit`, zero `native_decide`.
-/
import Stage4SweepAG
import Stage4RMEmitCF
import Stage4RMEmitModPowFull
import Stage4RMEmitGcdWitnessFull

set_option maxRecDepth 100000

namespace PvsBQP.Stage4.RMEmitSweep

open PvsBQP
open PvsBQP.RM
open PvsBQP.Stage4
open PvsBQP.Stage4.Arith
open PvsBQP.Stage4.PolySize
open PvsBQP.Stage4.DivVerify
open PvsBQP.Stage4.GcdAG
open PvsBQP.Stage4.CFAG
open PvsBQP.Stage4.OrderAG
open PvsBQP.Stage4.SweepAG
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
open PvsBQP.Stage4.RMEmitModPowFull

/-! ## 0. Local combinators, `liftStmt`, palindrome lemmas, and closed-form sizes -/

private theorem runs_seq {k : Nat} {w : List OutSym} {s1 s2 : Stmt k}
    {ρ0 ρ1 ρ2 : Regs k} {p0 p1 p2 b1 b2 : Nat} {o1 o2 : List OutSym}
    (h1 : Runs w s1 ρ0 p0 ρ1 p1 b1 o1) (h2 : Runs w s2 ρ1 p1 ρ2 p2 b2 o2) :
    Runs w (.seq s1 s2) ρ0 p0 ρ2 p2 (b1 + b2) (o1 ++ o2) := by
  obtain ⟨c1, hc1, e1⟩ := h1; obtain ⟨c2, hc2, e2⟩ := h2
  exact ⟨c1 + c2, Nat.add_le_add hc1 hc2, Exec.seq e1 e2⟩

private theorem runs_mono {k : Nat} {w : List OutSym} {s : Stmt k}
    {ρ0 ρ1 : Regs k} {p0 p1 b1 b2 : Nat} {o : List OutSym}
    (hle : b1 ≤ b2) (h : Runs w s ρ0 p0 ρ1 p1 b1 o) :
    Runs w s ρ0 p0 ρ1 p1 b2 o := by
  obtain ⟨c, hc, e⟩ := h; exact ⟨c, Nat.le_trans hc hle, e⟩

private theorem fin_ne_of_lt {n : Nat} {a b : Fin n} (h : a.val < b.val) : a ≠ b :=
  fun heq => by subst heq; exact Nat.lt_irrefl _ h

private theorem setR_ne {ρ : Regs 37} {a b : Fin 38} {v : Nat}
    (h : a.val ≠ b.val) : setR ρ a v b = ρ b :=
  setR_other ρ v (fun heq => h (congrArg Fin.val heq.symm))

/-- Lift a `Stmt k1` into a larger register file `Stmt k2` (`k1 ≤ k2`) without shifting indices. -/
def liftReg {k1 k2 : Nat} (h : k1 ≤ k2) (r : Fin (k1 + 1)) : Fin (k2 + 1) :=
  ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.add_le_add_right h 1)⟩

def liftStmt {k1 k2 : Nat} (h : k1 ≤ k2) : Stmt k1 → Stmt k2
  | .skip => .skip
  | .inc r => .inc (liftReg h r)
  | .dec r => .dec (liftReg h r)
  | .emit b => .emit b
  | .adv => .adv
  | .rewind => .rewind
  | .ifSym b t e => .ifSym b (liftStmt h t) (liftStmt h e)
  | .seq s1 s2 => .seq (liftStmt h s1) (liftStmt h s2)
  | .ifZ r t e => .ifZ (liftReg h r) (liftStmt h t) (liftStmt h e)
  | .whileNZ r body => .whileNZ (liftReg h r) (liftStmt h body)

private def patchLo {k1 k2 : Nat} (_h : k1 ≤ k2) (ρ : Regs k2) (σ : Regs k1) : Regs k2 :=
  fun j => if hj : j.val < k1 + 1 then σ ⟨j.val, hj⟩ else ρ j

private theorem exec_liftStmt {k1 k2 : Nat} (h : k1 ≤ k2) {w : List OutSym} {s : Stmt k1}
    {σ0 σ1 : Regs k1} {p0 p1 c : Nat} {o : List OutSym}
    (ex : Exec w s σ0 p0 σ1 p1 c o) :
    ∀ (ρ : Regs k2), (∀ i : Fin (k1 + 1), ρ (liftReg h i) = σ0 i) →
      Exec w (liftStmt h s) ρ p0 (patchLo h ρ σ1) p1 c o := by
  induction ex with
  | skip σ p =>
    intro ρ hρ
    have hEq : patchLo h ρ σ = ρ := by
      funext j; dsimp [patchLo]; split
      · next hj => exact (hρ ⟨j.val, hj⟩).symm
      · rfl
    rw [hEq]; exact Exec.skip ρ p
  | inc r σ p =>
    intro ρ hρ
    have hEq : patchLo h ρ (setR σ r (σ r + 1)) = setR ρ (liftReg h r) (ρ (liftReg h r) + 1) := by
      funext j; dsimp only [patchLo]; split
      · next hj =>
        by_cases hjr : j.val = r.val
        · have h1 : (⟨j.val, hj⟩ : Fin (k1 + 1)) = r := Fin.ext hjr
          have h2 : j = liftReg h r := Fin.ext hjr
          rw [h1, h2, setR_same, setR_same, hρ r]
        · have h1 : (⟨j.val, hj⟩ : Fin (k1 + 1)) ≠ r := fun e => hjr (congrArg Fin.val e)
          have h2 : j ≠ liftReg h r := fun e => hjr (congrArg Fin.val e)
          rw [setR_other _ _ h1, setR_other _ _ h2]
          exact (hρ ⟨j.val, hj⟩).symm
      · next hj =>
        have h2 : j ≠ liftReg h r := fun e => hj (by rw [e]; exact r.isLt)
        rw [setR_other _ _ h2]
    rw [hEq]; exact Exec.inc (liftReg h r) ρ p
  | dec r σ p =>
    intro ρ hρ
    have hEq : patchLo h ρ (setR σ r (σ r - 1)) = setR ρ (liftReg h r) (ρ (liftReg h r) - 1) := by
      funext j; dsimp only [patchLo]; split
      · next hj =>
        by_cases hjr : j.val = r.val
        · have h1 : (⟨j.val, hj⟩ : Fin (k1 + 1)) = r := Fin.ext hjr
          have h2 : j = liftReg h r := Fin.ext hjr
          rw [h1, h2, setR_same, setR_same, hρ r]
        · have h1 : (⟨j.val, hj⟩ : Fin (k1 + 1)) ≠ r := fun e => hjr (congrArg Fin.val e)
          have h2 : j ≠ liftReg h r := fun e => hjr (congrArg Fin.val e)
          rw [setR_other _ _ h1, setR_other _ _ h2]
          exact (hρ ⟨j.val, hj⟩).symm
      · next hj =>
        have h2 : j ≠ liftReg h r := fun e => hj (by rw [e]; exact r.isLt)
        rw [setR_other _ _ h2]
    rw [hEq]; exact Exec.dec (liftReg h r) ρ p
  | emit b σ p =>
    intro ρ hρ
    have hEq : patchLo h ρ σ = ρ := by
      funext j; dsimp [patchLo]; split
      · next hj => exact (hρ ⟨j.val, hj⟩).symm
      · rfl
    rw [hEq]; exact Exec.emit b ρ p
  | adv σ p =>
    intro ρ hρ
    have hEq : patchLo h ρ σ = ρ := by
      funext j; dsimp [patchLo]; split
      · next hj => exact (hρ ⟨j.val, hj⟩).symm
      · rfl
    rw [hEq]; exact Exec.adv ρ p
  | rewind σ p =>
    intro ρ hρ
    have hEq : patchLo h ρ σ = ρ := by
      funext j; dsimp [patchLo]; split
      · next hj => exact (hρ ⟨j.val, hj⟩).symm
      · rfl
    rw [hEq]; exact Exec.rewind ρ p
  | ifSymT hp _ ih =>
    intro ρ hρ; exact Exec.ifSymT hp (ih ρ hρ)
  | ifSymF hp _ ih =>
    intro ρ hρ; exact Exec.ifSymF hp (ih ρ hρ)
  | seq _ _ ih1 ih2 =>
    rename_i ρ1 _ ρ2 _ _ _ _ _ _ _
    intro ρ hρ
    have h1 := ih1 ρ hρ
    have h2 := ih2 (patchLo h ρ ρ1) (fun i => by simp [patchLo, liftReg, i.isLt])
    have hEq : patchLo h (patchLo h ρ ρ1) ρ2 = patchLo h ρ ρ2 := by
      funext j; dsimp [patchLo]; split <;> rfl
    rw [hEq] at h2; exact Exec.seq h1 h2
  | ifZT hr _ ih =>
    intro ρ hρ; exact Exec.ifZT (by rw [hρ]; exact hr) (ih ρ hρ)
  | ifZF hr _ ih =>
    intro ρ hρ; exact Exec.ifZF (by rw [hρ]; exact hr) (ih ρ hρ)
  | whileZ hr =>
    rename_i σ _
    intro ρ hρ
    have hEq : patchLo h ρ σ = ρ := by
      funext j; dsimp [patchLo]; split
      · next hj => exact (hρ ⟨j.val, hj⟩).symm
      · rfl
    rw [hEq]; exact Exec.whileZ (by rw [hρ]; exact hr)
  | whileS hr _ _ ih1 ih2 =>
    rename_i ρ1 _ ρ2 _ _ _ _ _ _ _
    intro ρ hρ
    have h1 := ih1 ρ hρ
    have h2 := ih2 (patchLo h ρ ρ1) (fun i => by simp [patchLo, liftReg, i.isLt])
    have hEq : patchLo h (patchLo h ρ ρ1) ρ2 = patchLo h ρ ρ2 := by
      funext j; dsimp [patchLo]; split <;> rfl
    rw [hEq] at h2; exact Exec.whileS (by rw [hρ]; exact hr) h1 h2

theorem runs_liftStmt_self {k1 k2 : Nat} (h : k1 ≤ k2) {w : List OutSym} {s : Stmt k1}
    {σ : Regs k1} {p0 p1 b : Nat} {o : List OutSym}
    (hr : Runs w s σ p0 σ p1 b o) (ρ : Regs k2) (hρ : ∀ i : Fin (k1 + 1), ρ (liftReg h i) = σ i) :
    Runs w (liftStmt h s) ρ p0 ρ p1 b o := by
  obtain ⟨c, hc, ex⟩ := hr
  have he := exec_liftStmt h ex ρ hρ
  have hEq : patchLo h ρ σ = ρ := by
    funext j; dsimp [patchLo]; split
    · next hj => exact (hρ ⟨j.val, hj⟩).symm
    · rfl
  rw [hEq] at he; exact ⟨c, hc, he⟩

/-- Palindrome property of `shorHalfWitnessG`. -/
theorem shorHalfWitnessG_reverse (Nb Kb Ab Rb out w p : Nat) :
    (shorHalfWitnessG Nb Kb Ab Rb out w p).reverse = shorHalfWitnessG Nb Kb Ab Rb out w p := by
  unfold shorHalfWitnessG
  simp only [List.reverse_append, List.reverse_reverse, gcdWitnessCheckG_reverse, List.append_assoc]

/-- Palindrome property of `cfStepWitnessG`. -/
theorem cfStepWitnessG_reverse (Nb Kb Ab Cb Qb out w t p : Nat) :
    (cfStepWitnessG Nb Kb Ab Cb Qb out w t p).reverse = cfStepWitnessG Nb Kb Ab Cb Qb out w t p := by
  unfold cfStepWitnessG
  simp only [List.reverse_append, List.reverse_reverse, shorHalfWitnessG_reverse, List.append_assoc]

theorem dec1Size_closed (w : Nat) : dec1Size w = 6 * (w + 1) + 2 := by
  unfold dec1Size d1OffRes d1OffZero d1OffSum d1OffCar d1OffOnes; omega

theorem mpSize_self_eq (w : Nat) :
    mpSize w w = 2 * (w + 1) + w * mpStepSize w := rfl


/-- Generic `rDst += ρ rCnt * ρ rVal` on `Stmt k` using zeroed scratch `rSave, rTmp`. -/
private def addMul {k : Nat} (rCnt rVal rDst rSave rTmp : Fin (k + 1)) : Stmt k :=
  .seq (.whileNZ rCnt (.seq (.dec rCnt) (.seq (.inc rSave) (addCopies rVal rDst rTmp 1))))
       (.whileNZ rSave (.seq (.dec rSave) (.inc rCnt)))

private theorem addMul_loop_spec {k : Nat} {w : List OutSym} (rCnt rVal rDst rSave rTmp : Fin (k + 1))
    (hCV : rCnt ≠ rVal) (hCD : rCnt ≠ rDst) (hCS : rCnt ≠ rSave) (hCT : rCnt ≠ rTmp)
    (hVD : rVal ≠ rDst) (hVS : rVal ≠ rSave) (hVT : rVal ≠ rTmp)
    (hDS : rDst ≠ rSave) (hDT : rDst ≠ rTmp) (hST : rSave ≠ rTmp) :
    ∀ (n : Nat) (ρ : Regs k) (pos : Nat),
      ρ rCnt = n → ρ rTmp = 0 →
      Runs w (.whileNZ rCnt (.seq (.dec rCnt) (.seq (.inc rSave) (addCopies rVal rDst rTmp 1))))
        ρ pos (setR (setR (setR ρ rCnt 0) rSave (ρ rSave + n)) rDst (ρ rDst + n * ρ rVal)) pos
        (n * (16 * ρ rVal + 18) + 2) []
  | 0, ρ, pos, hC, _ => by
    have hEq : setR (setR (setR ρ rCnt 0) rSave (ρ rSave + 0)) rDst (ρ rDst + 0 * ρ rVal) = ρ := by
      funext j
      by_cases hD : j = rDst
      · subst hD; simp [setR_same]
      rw [setR_other _ _ hD]
      by_cases hS : j = rSave
      · subst hS; simp [setR_same]
      rw [setR_other _ _ hS]
      by_cases hCj : j = rCnt
      · subst hCj; simp [setR_same, hC]
      rw [setR_other _ _ hCj]
    rw [hEq]; exact ⟨2, by omega, Exec.whileZ hC⟩
  | n + 1, ρ, pos, hC, hT => by
    have s1 : Runs w (.dec rCnt) ρ pos (setR ρ rCnt (ρ rCnt - 1)) pos 2 [] := ⟨2, Nat.le_refl _, Exec.dec rCnt ρ pos⟩
    set ρ1 := setR ρ rCnt (ρ rCnt - 1)
    have s2 : Runs w (.inc rSave) ρ1 pos (setR ρ1 rSave (ρ1 rSave + 1)) pos 1 [] := ⟨1, Nat.le_refl _, Exec.inc rSave ρ1 pos⟩
    set ρ2 := setR ρ1 rSave (ρ1 rSave + 1)
    have h2_T : ρ2 rTmp = 0 := by simp [ρ2, ρ1, setR_other, hST.symm, hCT.symm, hT]
    have h2_V : ρ2 rVal = ρ rVal := by simp [ρ2, ρ1, setR_other, hVS, hCV.symm]
    have s3 := addCopies_spec (w := w) rVal rDst rTmp hVD hVT hDT 1 ρ2 pos h2_T
    set ρ3 := setR ρ2 rDst (ρ2 rDst + 1 * ρ2 rVal)
    have hbody := runs_seq s1 (runs_seq s2 s3)
    simp only [List.nil_append] at hbody
    have hrec := addMul_loop_spec (w := w) rCnt rVal rDst rSave rTmp hCV hCD hCS hCT hVD hVS hVT hDS hDT hST
      n ρ3 pos
      (by simp [ρ3, ρ2, ρ1, setR_other, hCD, hCS, setR_same, hC])
      (by simp [ρ3, setR_other, hDT.symm, h2_T])
    have h3_V : ρ3 rVal = ρ rVal := by simp [ρ3, setR_other, hVD, h2_V]
    rw [h2_V] at hbody; rw [h3_V] at hrec
    have hfin : setR (setR (setR ρ3 rCnt 0) rSave (ρ3 rSave + n)) rDst (ρ3 rDst + n * ρ rVal) =
        setR (setR (setR ρ rCnt 0) rSave (ρ rSave + (n + 1))) rDst (ρ rDst + (n + 1) * ρ rVal) := by
      funext j
      by_cases hD : j = rDst
      · subst hD; rw [setR_same, setR_same]; simp only [ρ3, ρ2, ρ1, setR_same, setR_other _ _ hDS, setR_other _ _ hCD.symm, h2_V]
        rw [Nat.add_mul]; omega
      rw [setR_other _ _ hD, setR_other _ _ hD]
      by_cases hS : j = rSave
      · subst hS; rw [setR_same, setR_same]; simp only [ρ3, ρ2, ρ1, setR_other _ _ hDS.symm, setR_same, setR_other _ _ hCS.symm]; omega
      rw [setR_other _ _ hS, setR_other _ _ hS]
      by_cases hCj : j = rCnt
      · subst hCj; rw [setR_same, setR_same]
      rw [setR_other _ _ hCj, setR_other _ _ hCj]; simp [ρ3, ρ2, ρ1, setR_other, hD, hS, hCj]
    rw [hfin] at hrec
    rcases hbody with ⟨c1, hc1, e1⟩; rcases hrec with ⟨c2, hc2, e2⟩
    refine ⟨c1 + c2 + 4, ?_, Exec.whileS (by omega) e1 e2⟩
    rw [Nat.add_mul, Nat.one_mul]; omega

private theorem moveBack_spec {k : Nat} {w : List OutSym} (rSave rCnt : Fin (k + 1)) (hSC : rSave ≠ rCnt) :
    ∀ (n : Nat) (ρ : Regs k) (pos : Nat), ρ rSave = n →
      Runs w (.whileNZ rSave (.seq (.dec rSave) (.inc rCnt))) ρ pos
        (setR (setR ρ rSave 0) rCnt (ρ rCnt + n)) pos (7 * n + 2) []
  | 0, ρ, pos, hS => by
    have hEq : setR (setR ρ rSave 0) rCnt (ρ rCnt + 0) = ρ := by
      funext j
      by_cases hC : j = rCnt
      · subst hC; simp [setR_same]
      rw [setR_other _ _ hC]
      by_cases hSj : j = rSave
      · subst hSj; simp [setR_same, hS]
      rw [setR_other _ _ hSj]
    rw [hEq]; exact ⟨2, by omega, Exec.whileZ hS⟩
  | n + 1, ρ, pos, hS => by
    have s1 : Runs w (.dec rSave) ρ pos (setR ρ rSave (ρ rSave - 1)) pos 2 [] := ⟨2, Nat.le_refl _, Exec.dec rSave ρ pos⟩
    set ρ1 := setR ρ rSave (ρ rSave - 1)
    have s2 : Runs w (.inc rCnt) ρ1 pos (setR ρ1 rCnt (ρ1 rCnt + 1)) pos 1 [] := ⟨1, Nat.le_refl _, Exec.inc rCnt ρ1 pos⟩
    set ρ2 := setR ρ1 rCnt (ρ1 rCnt + 1)
    have hbody := runs_seq s1 s2; simp only [List.nil_append] at hbody
    have hrec := moveBack_spec (w := w) rSave rCnt hSC n ρ2 pos (by simp [ρ2, ρ1, setR_other, hSC, setR_same, hS])
    have hfin : setR (setR ρ2 rSave 0) rCnt (ρ2 rCnt + n) = setR (setR ρ rSave 0) rCnt (ρ rCnt + (n + 1)) := by
      funext j
      by_cases hC : j = rCnt
      · subst hC; rw [setR_same, setR_same]; simp only [ρ2, ρ1, setR_same, setR_other _ _ hSC.symm]; omega
      rw [setR_other _ _ hC, setR_other _ _ hC]
      by_cases hSj : j = rSave
      · subst hSj; rw [setR_same, setR_same]
      rw [setR_other _ _ hSj, setR_other _ _ hSj]; simp [ρ2, ρ1, setR_other, hC, hSj]
    rw [hfin] at hrec
    rcases hbody with ⟨c1, hc1, e1⟩; rcases hrec with ⟨c2, hc2, e2⟩
    exact ⟨c1 + c2 + 4, by omega, Exec.whileS (by omega) e1 e2⟩

private theorem addMul_spec {k : Nat} {w : List OutSym} (rCnt rVal rDst rSave rTmp : Fin (k + 1))
    (hCV : rCnt ≠ rVal) (hCD : rCnt ≠ rDst) (hCS : rCnt ≠ rSave) (hCT : rCnt ≠ rTmp)
    (hVD : rVal ≠ rDst) (hVS : rVal ≠ rSave) (hVT : rVal ≠ rTmp)
    (hDS : rDst ≠ rSave) (hDT : rDst ≠ rTmp) (hST : rSave ≠ rTmp)
    (ρ : Regs k) (pos : Nat) (hS : ρ rSave = 0) (hT : ρ rTmp = 0) :
    Runs w (addMul rCnt rVal rDst rSave rTmp) ρ pos
      (setR ρ rDst (ρ rDst + ρ rCnt * ρ rVal)) pos
      (ρ rCnt * (16 * ρ rVal + 25) + 4) [] := by
  have s1 := addMul_loop_spec (w := w) rCnt rVal rDst rSave rTmp hCV hCD hCS hCT hVD hVS hVT hDS hDT hST (ρ rCnt) ρ pos rfl hT
  set ρ1 := setR (setR (setR ρ rCnt 0) rSave (ρ rSave + ρ rCnt)) rDst (ρ rDst + ρ rCnt * ρ rVal)
  have s2 := moveBack_spec (w := w) rSave rCnt hCS.symm (ρ rCnt) ρ1 pos
    (by simp [ρ1, setR_other, hDS.symm, setR_same, hS])
  have hfin : setR (setR ρ1 rSave 0) rCnt (ρ1 rCnt + ρ rCnt) = setR ρ rDst (ρ rDst + ρ rCnt * ρ rVal) := by
    funext j
    by_cases hC : j = rCnt
    · subst hC; rw [setR_same, setR_other _ _ hCD]; simp [ρ1, setR_other, hCD, hCS, setR_same]
    rw [setR_other _ _ hC]
    by_cases hSj : j = rSave
    · subst hSj; rw [setR_same, setR_other _ _ hDS.symm, hS]
    rw [setR_other _ _ hSj]; simp only [ρ1]
    by_cases hD : j = rDst
    · subst hD; rw [setR_same, setR_same]
    rw [setR_other _ _ hD, setR_other _ _ hD, setR_other _ _ hSj, setR_other _ _ hC]
  rw [hfin] at s2
  have hseq := runs_seq s1 s2; simp only [List.nil_append] at hseq
  refine runs_mono ?_ hseq
  have h1 : ρ rCnt * (16 * ρ rVal + 18) + 7 * ρ rCnt = ρ rCnt * (16 * ρ rVal + 25) := by
    rw [Nat.mul_comm 7 (ρ rCnt), ← Nat.mul_add]
  omega

/-! ## 1. State-preserving `shorHalfWitnessG` emitter (`Stmt 37`, Tier 0 = `0..7`, `ZeroFrom 8`) -/

/-- Add `mpSize w w` to register `rDst` (`< 10`), given `ρ rW = w` and `ρ rW1 = w + 1`,
    using scratch `10..15` (preserving `0..9` except `rDst` and keeping `ZeroFrom 10`). -/
private def addMpSize37 (rW rW1 rDst : Fin 38) : Stmt 37 :=
  -- 10 := 26*(w+1) + 11, 11 := (w+1) * 10 = mpStepSize w, rDst += 2*(w+1) + w * 11
  .seq (addCopies rW1 10 15 26)
  (.seq (addIncs 10 11)
  (.seq (addMul rW1 10 11 14 15)
  (.seq (addCopies rW1 rDst 15 2)
  (.seq (addMul rW 11 rDst 14 15)
  (.seq (zeroReg 11)
        (zeroReg 10))))))

private theorem addMpSize37_spec {m : Nat} {w : List OutSym} (rW rW1 rDst : Fin 38)
    (hW : rW.val < 10) (hW1 : rW1.val < 10) (hDst : rDst.val < 10)
    (hWD : rW ≠ rDst) (hW1D : rW1 ≠ rDst)
    (W : Nat) (ρ : Regs 37) (pos : Nat) (hz : ZeroFrom 10 ρ)
    (hWeq : ρ rW = W) (hW1eq : ρ rW1 = W + 1)
    (hMpm : mpSize W W ≤ m) :
    Runs w (addMpSize37 rW rW1 rDst) ρ pos (setR ρ rDst (ρ rDst + mpSize W W)) pos
      ((W + 1) * ((W + 1) * 620 + 20 * m + 40) + 620 * m + 650) [] := by
  have hmps : mpStepSize W = (W + 1) * (26 * (W + 1) + 11) := by
    rw [mpStepSize_closed, Nat.mul_comm 3 (W + 1), ← Nat.mul_add]; exact congrArg ((W + 1) * ·) (by omega)
  have hmp_le : mpStepSize W ≤ m ∨ W = 0 := by
    cases W with
    | zero => right; rfl
    | succ k =>
      left; have : mpSize (k + 1) (k + 1) = 2 * (k + 2) + (k + 1) * mpStepSize (k + 1) := rfl
      have h1 : 1 * mpStepSize (k + 1) ≤ (k + 1) * mpStepSize (k + 1) := Nat.mul_le_mul_right _ (by omega)
      omega
  have hW1m : W + 1 ≤ m := by unfold mpSize at hMpm; omega
  have s1 := addCopies_spec (w := w) rW1 10 15 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (by decide) 26 ρ pos (hz 15 (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 10 (ρ 10 + 26 * ρ rW1) := ⟨_, rfl⟩; rw [← hρ1] at s1
  have s2 := addIncs_spec (w := w) (10 : Fin 38) 11 ρ1 pos
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 10 (ρ1 10 + 11) := ⟨_, rfl⟩; rw [← hρ2] at s2
  have h2_10 : ρ2 10 = 26 * (W + 1) + 11 := by rw [hρ2, setR_same, hρ1, setR_same, hz 10 (by decide), hW1eq]; omega
  have h2_W1 : ρ2 rW1 = W + 1 := by rw [hρ2, setR_ne (by show (10 : Fin 38).val ≠ rW1.val; omega), hρ1, setR_ne (by show (10 : Fin 38).val ≠ rW1.val; omega), hW1eq]
  have h2_W : ρ2 rW = W := by rw [hρ2, setR_ne (by show (10 : Fin 38).val ≠ rW.val; omega), hρ1, setR_ne (by show (10 : Fin 38).val ≠ rW.val; omega), hWeq]
  have h2_z11 : ZeroFrom 11 ρ2 := fun i hi => by
    rw [hρ2, setR_ne (by omega), hρ1, setR_ne (by omega)]; exact hz i (by omega)
  have s3 := addMul_spec (w := w) rW1 10 11 14 15
    (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ2 pos (h2_z11 14 (by decide)) (h2_z11 15 (by decide))
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 11 (ρ2 11 + ρ2 rW1 * ρ2 10) := ⟨_, rfl⟩; rw [← hρ3] at s3
  have h3_11 : ρ3 11 = mpStepSize W := by
    rw [hρ3, setR_same, h2_z11 11 (by decide), h2_W1, h2_10, Nat.zero_add, ← hmps]
  have h3_W1 : ρ3 rW1 = W + 1 := by rw [hρ3, setR_ne (by omega), h2_W1]
  have h3_W : ρ3 rW = W := by rw [hρ3, setR_ne (by omega), h2_W]
  have s4 := addCopies_spec (w := w) rW1 rDst 15 hW1D (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) 2 ρ3 pos
    (by rw [hρ3, setR_ne (by decide)]; exact h2_z11 15 (by decide))
  obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 rDst (ρ3 rDst + 2 * ρ3 rW1) := ⟨_, rfl⟩; rw [← hρ4] at s4
  have h4_W : ρ4 rW = W := by rw [hρ4, setR_other _ _ hWD, h3_W]
  have h4_11 : ρ4 11 = mpStepSize W := by rw [hρ4, setR_ne (by omega), h3_11]
  have h4_z12 : ZeroFrom 12 ρ4 := fun i hi => by
    rw [hρ4, setR_ne (by omega), hρ3, setR_ne (by omega)]; exact h2_z11 i (by omega)
  have s5 := addMul_spec (w := w) rW 11 rDst 14 15
    (fin_ne_of_lt (by omega)) hWD (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega))
    (fin_ne_of_lt (by show rDst.val < (11 : Fin 38).val; omega)).symm (by decide) (by decide) (fin_ne_of_lt (by show rDst.val < (14 : Fin 38).val; omega)) (fin_ne_of_lt (by show rDst.val < (15 : Fin 38).val; omega)) (by decide)
    ρ4 pos (h4_z12 14 (by decide)) (h4_z12 15 (by decide))
  obtain ⟨ρ5, hρ5⟩ : ∃ x, x = setR ρ4 rDst (ρ4 rDst + ρ4 rW * ρ4 11) := ⟨_, rfl⟩; rw [← hρ5] at s5
  have s6 := zeroReg_spec (w := w) (11 : Fin 38) (mpStepSize W) ρ5 pos (by rw [hρ5, setR_ne (by omega), h4_11])
  obtain ⟨ρ6, hρ6⟩ : ∃ x, x = setR ρ5 11 0 := ⟨_, rfl⟩; rw [← hρ6] at s6
  have s7 := zeroReg_spec (w := w) (10 : Fin 38) (26 * (W + 1) + 11) ρ6 pos
    (by rw [hρ6, setR_ne (by decide), hρ5, setR_ne (by omega), hρ4, setR_ne (by omega), hρ3, setR_ne (by decide), h2_10])
  have hfin : setR ρ6 10 0 = setR ρ rDst (ρ rDst + mpSize W W) := by
    funext j
    by_cases hj10 : j = 10
    · subst hj10; rw [setR_same, setR_ne (by omega), hz 10 (by decide)]
    rw [setR_other _ _ hj10, hρ6]
    by_cases hj11 : j = 11
    · subst hj11; rw [setR_same, setR_ne (by omega), hz 11 (by decide)]
    rw [setR_other _ _ hj11, hρ5]
    by_cases hjD : j = rDst
    · subst hjD; rw [setR_same, setR_same, h4_W, h4_11, hρ4, setR_same, h3_W1,
        hρ3, setR_ne (by omega), hρ2, setR_ne (by omega), hρ1, setR_ne (by omega)]
      unfold mpSize; omega
    · rw [setR_other _ _ hjD, setR_other _ _ hjD, hρ4, setR_other _ _ hjD,
          hρ3, setR_other _ _ hj11, hρ2, setR_other _ _ hj10, hρ1, setR_other _ _ hj10]
  rw [hfin] at s7
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6 s7)))))
  simp only [List.nil_append] at hseq
  rw [hW1eq, h2_W1, h2_10, h3_W1, h4_W, h4_11] at hseq
  refine runs_mono ?_ hseq
  clear hseq s1 s2 s3 s4 s5 s6 s7 hfin hρ1 hρ2 hρ3 hρ4 hρ5 hρ6 h2_10 h2_W1 h2_W h2_z11 h3_11 h3_W1 h3_W h4_W h4_11 h4_z12
  have h3_le : (W + 1) * (16 * (26 * (W + 1) + 11) + 25) ≤ (W + 1) * ((W + 1) * 620) :=
    Nat.mul_le_mul_left _ (by omega)
  rcases hmp_le with hmp_m | hW0
  · have h5_le : W * (16 * mpStepSize W + 25) ≤ (W + 1) * (20 * m + 40) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hsum : (W + 1) * ((W + 1) * 620) + (W + 1) * (20 * m + 40) = (W + 1) * ((W + 1) * 620 + 20 * m + 40) := by
      rw [← Nat.mul_add]; exact congrArg ((W + 1) * ·) (by omega)
    have hfin : ∀ A B C D E : Nat, A ≤ C → B ≤ D → C + D = E →
        26 * (16 * (W + 1) + 10) + 1 + (2 * 11 + 1 + (A + 4 + (2 * (16 * (W + 1) + 10) + 1 +
        (B + 4 + (6 * mpStepSize W + 2 + (6 * (26 * (W + 1) + 11) + 2)))))) ≤
        E + 620 * m + 650 := by
      clear h3_le h5_le hsum hMpm hmps; intros; omega
    exact hfin _ _ _ _ _ h3_le h5_le hsum
  · subst hW0
    have hms0 : mpStepSize 0 = 37 := by omega
    clear hMpm hmps h3_le; rw [hms0]; omega

private theorem shorHalf_cost_le (W m : Nat) :
    (W * ((W + 1) * ((W + 1) * (37248 * m + 6332) + 33352 * m + 18772) + 3950 * m + 2350) +
      (W + 1) * (876 * m + 307) + 1320 * m + 800) +
    ((W + 1) * (6720 * m + 1220) + 7300 * m + 3700) +
    ((W + 1) * ((W + 1) * ((W + 1) * (97536 * m + 16824) + 134560 * m + 66190) + 138000 * m + 82100) + 31000 * m + 17000) +
    ((W + 1) * (6720 * m + 1220) + 7300 * m + 3700) +
    (W * ((W + 1) * ((W + 1) * (37248 * m + 6332) + 33352 * m + 18772) + 3950 * m + 2350) +
      (W + 1) * (876 * m + 307) + 1320 * m + 800) +
    ((W + 1) * ((W + 1) * 620 + 20 * m + 40) + 620 * m + 650) +
    450 * m + 350 ≤
    (W + 1) * ((W + 1) * ((W + 1) * (172032 * m + 29488) + 201264 * m + 104354) + 161112 * m + 89894) + 50000 * m + 28000 := by
  set k := W + 1
  have hW_le : W ≤ k := Nat.le_succ W
  have hmp1 : W * (k * (k * (37248 * m + 6332) + 33352 * m + 18772) + 3950 * m + 2350) ≤
      k * (k * (k * (37248 * m + 6332) + 33352 * m + 18772) + 3950 * m + 2350) :=
    Nat.mul_le_mul_right _ hW_le
  have hcomb :
      k * (k * (k * (37248 * m + 6332) + 33352 * m + 18772) + 3950 * m + 2350) +
      k * (k * (k * (37248 * m + 6332) + 33352 * m + 18772) + 3950 * m + 2350) +
      k * (k * (k * (97536 * m + 16824) + 134560 * m + 66190) + 138000 * m + 82100) +
      k * (k * 620 + 20 * m + 40) +
      (k * (876 * m + 307) + k * (6720 * m + 1220) + k * (6720 * m + 1220) + k * (876 * m + 307)) =
      k * (k * (k * (172032 * m + 29488) + 201264 * m + 104354) + 161112 * m + 89894) := by
    have hma : ∀ a b : Nat, k * a + k * b = k * (a + b) := fun a b => (Nat.mul_add k a b).symm
    have h1 : k * (37248 * m + 6332) + k * (37248 * m + 6332) + k * (97536 * m + 16824) =
        k * (172032 * m + 29488) := by rw [hma, hma]; apply congrArg (k * ·); omega
    have h2 : k * (k * (37248 * m + 6332) + 33352 * m + 18772) +
        k * (k * (37248 * m + 6332) + 33352 * m + 18772) +
        k * (k * (97536 * m + 16824) + 134560 * m + 66190) + k * 620 =
        k * (k * (172032 * m + 29488) + 201264 * m + 104354) := by
      rw [hma, hma, hma]; apply congrArg (k * ·)
      have h : ∀ A B C : Nat, A + A + B = C →
          A + 33352 * m + 18772 + (A + 33352 * m + 18772) + (B + 134560 * m + 66190) + 620 =
          C + 201264 * m + 104354 := by intros; omega
      exact h _ _ _ h1
    rw [hma, hma, hma, hma, hma, hma, hma]; apply congrArg (k * ·)
    have h : ∀ A B C E : Nat, A + A + B + C = E →
        A + 3950 * m + 2350 + (A + 3950 * m + 2350) + (B + 138000 * m + 82100) + (C + 20 * m + 40) +
        (876 * m + 307 + (6720 * m + 1220) + (6720 * m + 1220) + (876 * m + 307)) =
        E + 161112 * m + 89894 := by intros; omega
    exact h _ _ _ _ h2
  have hfin : ∀ A B C D E F G H I : Nat, A ≤ B → B + B + C + D + (E + F + G + E) = H →
      (A + E + 1320 * m + 800) + (F + 7300 * m + 3700) + (C + 31000 * m + 17000) +
      (G + 7300 * m + 3700) + (A + E + 1320 * m + 800) + (D + 620 * m + 650) + 450 * m + 350 ≤
      H + 50000 * m + 28000 := by intros; omega
  exact hfin _ _ _ _ _ _ _ _ 0 hmp1 hcomb

/-- Forward half of `shorHalfWitnessG`: computes `y` and `y - 1` via `modPowCleanG` + `dec1CleanG`,
    leaving `8 = p + (W+1)`, `9 = p + shOffDec W`, `ZeroFrom 10`. -/
private def emitShorHalfFwd (rNb rAb rRb rW rW1 rP : Fin 38) (hW1 : rW1.val < 8) (hP : rP.val < 8) : Stmt 37 :=
  let rP25 : Fin 26 := ⟨rP.val, by omega⟩
  let rW125 : Fin 26 := ⟨rW1.val, by omega⟩
  .seq (addCopies rRb 8 15 1)
  (.seq (.inc 8)
  (.seq (addCopies rP 9 15 1)
  (.seq (addCopies rW1 9 15 2)
  (.seq (emitModPowCleanAt rAb 8 rNb rP rW1 rW 9)
  (.seq (zeroReg 8)
  (.seq (addCopies rP 8 15 1)
  (.seq (addCopies rW1 8 15 1)
  (.seq (addMpSize37 rW rW1 9)
        (liftStmt (by decide : 25 ≤ 37) (emitDec1CleanAt rP25 8 rW125 9))))))))))

private theorem emitShorHalfFwd_spec {m : Nat} {w : List OutSym}
    (rNb rAb rRb rW rW1 rP : Fin 38)
    (hNb : rNb.val < 8) (hAb : rAb.val < 8) (hRb : rRb.val < 8)
    (hW : rW.val < 8) (hW1 : rW1.val < 8) (hP : rP.val < 8)
    (W : Nat) (ρ : Regs 37) (pos : Nat) (hz : ZeroFrom 8 ρ)
    (hWeq : ρ rW = W) (hW1eq : ρ rW1 = W + 1)
    (hNm : ρ rNb + (W + 1) ≤ m) (hAm : ρ rAb + (W + 1) ≤ m)
    (hRm : ρ rRb + (W + 1) ≤ m) (hPm : ρ rP + shorHalfSize W ≤ m)
    (hNP : Out (ρ rNb) (W + 1) (ρ rP) (shorHalfSize W))
    (hAP : Out (ρ rAb) (W + 1) (ρ rP) (shorHalfSize W))
    (hRP : Out (ρ rRb) (W + 1) (ρ rP) (shorHalfSize W)) :
    ∃ ρ9, (∀ i : Fin 38, i.val < 8 → ρ9 i = ρ i) ∧ ZeroFrom 10 ρ9 ∧
      ρ9 8 = ρ rP + (W + 1) ∧ ρ9 9 = ρ rP + shOffDec W ∧
      Runs w (emitShorHalfFwd rNb rAb rRb rW rW1 rP hW1 hP) ρ pos ρ9 pos
        ((W * ((W + 1) * ((W + 1) * (37248 * m + 6332) + 33352 * m + 18772) + 3950 * m + 2350) +
          (W + 1) * (876 * m + 307) + 1320 * m + 800) +
         ((W + 1) * (6720 * m + 1220) + 7300 * m + 3700) +
         ((W + 1) * ((W + 1) * 620 + 20 * m + 40) + 620 * m + 650) +
         110 * m + 80)
        (encodeQuantumGates (compile m (shorHalfPrep (ρ rAb) (ρ rRb) (ρ rNb) W (ρ rP)))) := by
  have hshs : shorHalfSize W = 2 * (W + 1) + mpSize W W + dec1Size W + gcdWitnessSize W := rfl
  have hMpm : mpSize W W ≤ m := by omega
  have s1 := addCopies_spec (w := w) rRb 8 15 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (by decide) 1 ρ pos (hz 15 (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 8 (ρ 8 + 1 * ρ rRb) := ⟨_, rfl⟩; rw [← hρ1] at s1
  have s2 : Runs w (.inc (8 : Fin 38)) ρ1 pos (setR ρ1 8 (ρ1 8 + 1)) pos 1 [] := ⟨1, Nat.le_refl _, Exec.inc 8 ρ1 pos⟩
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 8 (ρ1 8 + 1) := ⟨_, rfl⟩; rw [← hρ2] at s2
  have s3 := addCopies_spec (w := w) rP 9 15 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (by decide) 1 ρ2 pos
    (by rw [hρ2, setR_ne (by decide), hρ1, setR_ne (by decide)]; exact hz 15 (by decide))
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 9 (ρ2 9 + 1 * ρ2 rP) := ⟨_, rfl⟩; rw [← hρ3] at s3
  have s4 := addCopies_spec (w := w) rW1 9 15 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (by decide) 2 ρ3 pos
    (by rw [hρ3, setR_ne (by decide), hρ2, setR_ne (by decide), hρ1, setR_ne (by decide)]; exact hz 15 (by decide))
  obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 9 (ρ3 9 + 2 * ρ3 rW1) := ⟨_, rfl⟩; rw [← hρ4] at s4
  have h4_lo : ∀ i : Fin 38, i.val < 8 → ρ4 i = ρ i := fun i hi => by
    rw [hρ4, setR_ne (by omega), hρ3, setR_ne (by omega), hρ2, setR_ne (by omega), hρ1, setR_ne (by omega)]
  have h4_8 : ρ4 8 = ρ rRb + 1 := by
    rw [hρ4, setR_ne (by decide), hρ3, setR_ne (by decide), hρ2, setR_same, hρ1, setR_same, hz 8 (by decide)]; omega
  have h4_9 : ρ4 9 = ρ rP + 2 * (W + 1) := by
    have h3_W1 : ρ3 rW1 = W + 1 := by rw [hρ3, setR_ne (by omega), hρ2, setR_ne (by omega), hρ1, setR_ne (by omega), hW1eq]
    have h2_P : ρ2 rP = ρ rP := by rw [hρ2, setR_ne (by omega), hρ1, setR_ne (by omega)]
    rw [hρ4, setR_same, h3_W1, hρ3, setR_same, h2_P, hρ2, setR_ne (by decide), hρ1, setR_ne (by decide), hz 9 (by decide)]; omega
  have h4_z10 : ZeroFrom 10 ρ4 := fun i hi => by
    rw [hρ4, setR_ne (by omega), hρ3, setR_ne (by omega), hρ2, setR_ne (by omega), hρ1, setR_ne (by omega)]; exact hz i (by omega)
  have s5 := emitModPowCleanAt_spec (m := m) (w := w) rAb 8 rNb rP rW1 rW 9
    (by omega) (by decide) (by omega) (by omega) (by omega) (by omega) (by decide)
    W ρ4 pos (fun i hi => h4_z10 i (Nat.le_trans (by decide : 10 ≤ 11) hi))
    (by rw [h4_lo rW1 hW1, hW1eq])
    (by rw [h4_lo rAb hAb]; exact hAm) (by rw [h4_8, h4_lo rW hW, hWeq]; omega)
    (by rw [h4_lo rNb hNb]; exact hNm) (by rw [h4_lo rP hP]; omega)
    (by rw [h4_9, h4_lo rW hW, hWeq]; omega) (by rw [h4_lo rW hW, hWeq]; omega)
    (by rw [h4_lo rAb hAb, h4_9, h4_lo rW hW, hWeq]; unfold Out at hAP ⊢; omega)
    (by rw [h4_8, h4_lo rW hW, hWeq, h4_9]; unfold Out at hRP ⊢; omega)
    (by rw [h4_lo rNb hNb, h4_9, h4_lo rW hW, hWeq]; unfold Out at hNP ⊢; omega)
    (by rw [h4_lo rP hP, h4_9, h4_lo rW hW, hWeq]; unfold Out; left; omega)
  rw [h4_lo rAb hAb, h4_8, h4_lo rNb hNb, h4_lo rP hP, h4_lo rW hW, hWeq, h4_9] at s5
  have s6 := zeroReg_spec (w := w) (8 : Fin 38) (ρ rRb + 1) ρ4 pos h4_8
  obtain ⟨ρ6, hρ6⟩ : ∃ x, x = setR ρ4 8 0 := ⟨_, rfl⟩; rw [← hρ6] at s6
  have s7 := addCopies_spec (w := w) rP 8 15 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (by decide) 1 ρ6 pos
    (by rw [hρ6, setR_ne (by decide)]; exact h4_z10 15 (by decide))
  obtain ⟨ρ7, hρ7⟩ : ∃ x, x = setR ρ6 8 (ρ6 8 + 1 * ρ6 rP) := ⟨_, rfl⟩; rw [← hρ7] at s7
  have s8 := addCopies_spec (w := w) rW1 8 15 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (by decide) 1 ρ7 pos
    (by rw [hρ7, setR_ne (by decide), hρ6, setR_ne (by decide)]; exact h4_z10 15 (by decide))
  obtain ⟨ρ8, hρ8⟩ : ∃ x, x = setR ρ7 8 (ρ7 8 + 1 * ρ7 rW1) := ⟨_, rfl⟩; rw [← hρ8] at s8
  have h8_lo : ∀ i : Fin 38, i.val < 8 → ρ8 i = ρ i := fun i hi => by
    rw [hρ8, setR_ne (by omega), hρ7, setR_ne (by omega), hρ6, setR_ne (by omega)]; exact h4_lo i hi
  have h8_8 : ρ8 8 = ρ rP + (W + 1) := by
    have h7_W1 : ρ7 rW1 = W + 1 := by rw [hρ7, setR_ne (by omega), hρ6, setR_ne (by omega), h4_lo rW1 hW1, hW1eq]
    have h6_P : ρ6 rP = ρ rP := by rw [hρ6, setR_ne (by omega), h4_lo rP hP]
    rw [hρ8, setR_same, h7_W1, hρ7, setR_same, h6_P, hρ6, setR_same]; omega
  have h8_9 : ρ8 9 = ρ rP + 2 * (W + 1) := by
    rw [hρ8, setR_ne (by decide), hρ7, setR_ne (by decide), hρ6, setR_ne (by decide), h4_9]
  have h8_z10 : ZeroFrom 10 ρ8 := fun i hi => by
    rw [hρ8, setR_ne (by omega), hρ7, setR_ne (by omega), hρ6, setR_ne (by omega)]; exact h4_z10 i hi
  have s9 := addMpSize37_spec (m := m) (w := w) rW rW1 9 (by omega) (by omega) (by decide)
    (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) W ρ8 pos h8_z10
    (by rw [h8_lo rW hW, hWeq]) (by rw [h8_lo rW1 hW1, hW1eq]) hMpm
  obtain ⟨ρ9, hρ9⟩ : ∃ x, x = setR ρ8 9 (ρ8 9 + mpSize W W) := ⟨_, rfl⟩; rw [← hρ9] at s9
  have h9_lo : ∀ i : Fin 38, i.val < 8 → ρ9 i = ρ i := fun i hi => by rw [hρ9, setR_ne (by omega)]; exact h8_lo i hi
  have h9_8 : ρ9 8 = ρ rP + (W + 1) := by rw [hρ9, setR_ne (by decide), h8_8]
  have h9_9 : ρ9 9 = ρ rP + shOffDec W := by rw [hρ9, setR_same, h8_9]; unfold shOffDec; omega
  have h9_z10 : ZeroFrom 10 ρ9 := fun i hi => by rw [hρ9, setR_ne (by omega)]; exact h8_z10 i hi
  let σ9 : Regs 25 := fun i => ρ9 (liftReg (by decide : 25 ≤ 37) i)
  have hσ9_z : ZeroFrom 13 σ9 := fun i hi => h9_z10 ⟨i.val, by omega⟩ (by dsimp; omega)
  have hσ9_eq : σ9 ⟨rP.val, by omega⟩ = ρ rP ∧ σ9 8 = ρ rP + (W + 1) ∧
      σ9 ⟨rW1.val, by omega⟩ = W + 1 ∧ σ9 9 = ρ rP + shOffDec W :=
    ⟨h9_lo rP hP, h9_8, by show ρ9 rW1 = W + 1; rw [h9_lo rW1 hW1, hW1eq], h9_9⟩
  have s10' := emitDec1CleanAt_spec (m := m) (w := w) ⟨rP.val, by omega⟩ 8 ⟨rW1.val, by omega⟩ 9
    (by dsimp; omega) (by decide) (by dsimp; omega) (by decide)
    σ9 pos hσ9_z (by rw [hσ9_eq.2.2.1]; omega)
    (by rw [hσ9_eq.1, hσ9_eq.2.2.1]; omega)
    (by rw [hσ9_eq.2.1, hσ9_eq.2.2.1]; omega)
    (by rw [hσ9_eq.2.2.1, Nat.add_sub_cancel, hσ9_eq.2.2.2]; unfold shOffDec; omega)
    (by rw [hσ9_eq.1, hσ9_eq.2.2.1, Nat.add_sub_cancel, hσ9_eq.2.2.2]; unfold Out shOffDec; left; omega)
    (by rw [hσ9_eq.2.1, hσ9_eq.2.2.1, Nat.add_sub_cancel, hσ9_eq.2.2.2]; unfold Out shOffDec; left; omega)
  rw [hσ9_eq.1, hσ9_eq.2.1, hσ9_eq.2.2.1, Nat.add_sub_cancel, hσ9_eq.2.2.2] at s10'
  have s10 := runs_liftStmt_self (by decide : 25 ≤ 37) s10' ρ9 (fun _ => rfl)
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5
    (runs_seq s6 (runs_seq s7 (runs_seq s8 (runs_seq s9 s10))))))))
  simp only [List.nil_append] at hseq
  have hout :
      encodeQuantumGates (compile m (modPowCleanG (ρ rAb) (ρ rRb + 1) (ρ rNb) (ρ rP) W W (ρ rP + 2 * (W + 1)))) ++
      encodeQuantumGates (compile m (dec1CleanG (ρ rP) (ρ rP + (W + 1)) W (ρ rP + shOffDec W))) =
      encodeQuantumGates (compile m (shorHalfPrep (ρ rAb) (ρ rRb) (ρ rNb) W (ρ rP))) := by
    unfold shorHalfPrep shOffY shOffYm1 shOffPow
    simp only [Nat.add_zero, encodeQuantumGates_compile_append]
  rw [hout] at hseq
  have h2_P : ρ2 rP = ρ rP := by rw [hρ2, setR_ne (by omega), hρ1, setR_ne (by omega)]
  have h3_W1 : ρ3 rW1 = W + 1 := by rw [hρ3, setR_ne (by omega), hρ2, setR_ne (by omega), hρ1, setR_ne (by omega), hW1eq]
  have h6_P : ρ6 rP = ρ rP := by rw [hρ6, setR_ne (by omega), h4_lo rP hP]
  have h7_W1 : ρ7 rW1 = W + 1 := by rw [hρ7, setR_ne (by omega), hρ6, setR_ne (by omega), h4_lo rW1 hW1, hW1eq]
  rw [h2_P, h3_W1, h6_P, h7_W1] at hseq
  refine ⟨ρ9, h9_lo, h9_z10, h9_8, h9_9, ?_⟩
  unfold emitShorHalfFwd
  refine runs_mono ?_ hseq
  clear hseq s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s10'
  have hwrap : ∀ A B F r1 r2 r3 : Nat, r1 ≤ m → r2 ≤ m → r3 ≤ m →
      1 * (16 * r1 + 10) + 1 + (1 + (1 * (16 * r2 + 10) + 1 + (2 * (16 * r3 + 10) + 1 +
      (A + (6 * (r1 + 1) + 2 + (1 * (16 * r2 + 10) + 1 + (1 * (16 * r3 + 10) + 1 + (F + B)))))))) ≤
      A + B + F + 110 * m + 80 := by intros; omega
  exact hwrap _ _ _ _ _ _ (by omega) (by omega) (by omega)

/-- Reverse half of `shorHalfWitnessG`: uncomputes `dec1CleanG` and `modPowCleanG` and restores
    `8 = 0, 9 = 0` (`ρ`). -/
private def emitShorHalfRev (rNb rAb rRb rW rW1 rP : Fin 38) (hW1 : rW1.val < 8) (hP : rP.val < 8) : Stmt 37 :=
  let rP25 : Fin 26 := ⟨rP.val, by omega⟩
  let rW125 : Fin 26 := ⟨rW1.val, by omega⟩
  .seq (liftStmt (by decide : 25 ≤ 37) (emitDec1CleanRevAt rP25 8 rW125 9))
  (.seq (zeroReg 8)
  (.seq (zeroReg 9)
  (.seq (addCopies rRb 8 15 1)
  (.seq (.inc 8)
  (.seq (addCopies rP 9 15 1)
  (.seq (addCopies rW1 9 15 2)
  (.seq (emitModPowCleanRevAt rAb 8 rNb rP rW1 rW 9)
  (.seq (zeroReg 8)
        (zeroReg 9)))))))))

private theorem emitShorHalfRev_spec {m : Nat} {w : List OutSym}
    (rNb rAb rRb rW rW1 rP : Fin 38)
    (hNb : rNb.val < 8) (hAb : rAb.val < 8) (hRb : rRb.val < 8)
    (hW : rW.val < 8) (hW1 : rW1.val < 8) (hP : rP.val < 8)
    (W : Nat) (ρ ρ9 : Regs 37) (pos : Nat) (hz : ZeroFrom 8 ρ)
    (h9_lo : ∀ i : Fin 38, i.val < 8 → ρ9 i = ρ i) (h9_z10 : ZeroFrom 10 ρ9)
    (h9_8 : ρ9 8 = ρ rP + (W + 1)) (h9_9 : ρ9 9 = ρ rP + shOffDec W)
    (hWeq : ρ rW = W) (hW1eq : ρ rW1 = W + 1)
    (hNm : ρ rNb + (W + 1) ≤ m) (hAm : ρ rAb + (W + 1) ≤ m)
    (hRm : ρ rRb + (W + 1) ≤ m) (hPm : ρ rP + shorHalfSize W ≤ m)
    (hNP : Out (ρ rNb) (W + 1) (ρ rP) (shorHalfSize W))
    (hAP : Out (ρ rAb) (W + 1) (ρ rP) (shorHalfSize W))
    (hRP : Out (ρ rRb) (W + 1) (ρ rP) (shorHalfSize W)) :
    Runs w (emitShorHalfRev rNb rAb rRb rW rW1 rP hW1 hP) ρ9 pos ρ pos
      (((W + 1) * (6720 * m + 1220) + 7300 * m + 3700) +
       (W * ((W + 1) * ((W + 1) * (37248 * m + 6332) + 33352 * m + 18772) + 3950 * m + 2350) +
        (W + 1) * (876 * m + 307) + 1320 * m + 800) +
       110 * m + 80)
      (encodeQuantumGates (compile m (shorHalfPrep (ρ rAb) (ρ rRb) (ρ rNb) W (ρ rP)).reverse)) := by
  have hshs : shorHalfSize W = 2 * (W + 1) + mpSize W W + dec1Size W + gcdWitnessSize W := rfl
  let σ9 : Regs 25 := fun i => ρ9 (liftReg (by decide : 25 ≤ 37) i)
  have hσ9_z : ZeroFrom 13 σ9 := fun i hi => h9_z10 ⟨i.val, by omega⟩ (by dsimp; omega)
  have hσ9_eq : σ9 ⟨rP.val, by omega⟩ = ρ rP ∧ σ9 8 = ρ rP + (W + 1) ∧
      σ9 ⟨rW1.val, by omega⟩ = W + 1 ∧ σ9 9 = ρ rP + shOffDec W :=
    ⟨h9_lo rP hP, h9_8, by show ρ9 rW1 = W + 1; rw [h9_lo rW1 hW1, hW1eq], h9_9⟩
  have s1' := emitDec1CleanRevAt_spec (m := m) (w := w) ⟨rP.val, by omega⟩ 8 ⟨rW1.val, by omega⟩ 9
    (by dsimp; omega) (by decide) (by dsimp; omega) (by decide)
    σ9 pos hσ9_z (by rw [hσ9_eq.2.2.1]; omega)
    (by rw [hσ9_eq.1, hσ9_eq.2.2.1]; omega)
    (by rw [hσ9_eq.2.1, hσ9_eq.2.2.1]; omega)
    (by rw [hσ9_eq.2.2.1, Nat.add_sub_cancel, hσ9_eq.2.2.2]; unfold shOffDec; omega)
    (by rw [hσ9_eq.1, hσ9_eq.2.2.1, Nat.add_sub_cancel, hσ9_eq.2.2.2]; unfold Out shOffDec; left; omega)
    (by rw [hσ9_eq.2.1, hσ9_eq.2.2.1, Nat.add_sub_cancel, hσ9_eq.2.2.2]; unfold Out shOffDec; left; omega)
  rw [hσ9_eq.1, hσ9_eq.2.1, hσ9_eq.2.2.1, Nat.add_sub_cancel, hσ9_eq.2.2.2] at s1'
  have s1 := runs_liftStmt_self (by decide : 25 ≤ 37) s1' ρ9 (fun _ => rfl)
  have s2 := zeroReg_spec (w := w) (8 : Fin 38) (ρ rP + (W + 1)) ρ9 pos h9_8
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ9 8 0 := ⟨_, rfl⟩; rw [← hρ2] at s2
  have s3 := zeroReg_spec (w := w) (9 : Fin 38) (ρ rP + shOffDec W) ρ2 pos (by rw [hρ2, setR_ne (by decide), h9_9])
  have h3_eq : setR ρ2 9 0 = ρ := by
    funext j
    by_cases hj : j.val < 8
    · rw [setR_ne (by omega), hρ2, setR_ne (by omega)]; exact h9_lo j hj
    · rw [hz j (by omega)]
      by_cases h9j : j = 9
      · subst h9j; simp [setR_same]
      rw [setR_other _ _ h9j, hρ2]
      by_cases h8j : j = 8
      · subst h8j; simp [setR_same]
      rw [setR_other _ _ h8j]
      exact h9_z10 j (by have := Fin.val_ne_of_ne h8j; have := Fin.val_ne_of_ne h9j; dsimp at *; omega)
  rw [h3_eq] at s3
  have s4 := addCopies_spec (w := w) rRb 8 15 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (by decide) 1 ρ pos (hz 15 (by decide))
  obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ 8 (ρ 8 + 1 * ρ rRb) := ⟨_, rfl⟩; rw [← hρ4] at s4
  have s5 : Runs w (.inc (8 : Fin 38)) ρ4 pos (setR ρ4 8 (ρ4 8 + 1)) pos 1 [] := ⟨1, Nat.le_refl _, Exec.inc 8 ρ4 pos⟩
  obtain ⟨ρ5, hρ5⟩ : ∃ x, x = setR ρ4 8 (ρ4 8 + 1) := ⟨_, rfl⟩; rw [← hρ5] at s5
  have s6 := addCopies_spec (w := w) rP 9 15 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (by decide) 1 ρ5 pos
    (by rw [hρ5, setR_ne (by decide), hρ4, setR_ne (by decide)]; exact hz 15 (by decide))
  obtain ⟨ρ6, hρ6⟩ : ∃ x, x = setR ρ5 9 (ρ5 9 + 1 * ρ5 rP) := ⟨_, rfl⟩; rw [← hρ6] at s6
  have s7 := addCopies_spec (w := w) rW1 9 15 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (by decide) 2 ρ6 pos
    (by rw [hρ6, setR_ne (by decide), hρ5, setR_ne (by decide), hρ4, setR_ne (by decide)]; exact hz 15 (by decide))
  obtain ⟨ρ7, hρ7⟩ : ∃ x, x = setR ρ6 9 (ρ6 9 + 2 * ρ6 rW1) := ⟨_, rfl⟩; rw [← hρ7] at s7
  have h7_lo : ∀ i : Fin 38, i.val < 8 → ρ7 i = ρ i := fun i hi => by
    rw [hρ7, setR_ne (by omega), hρ6, setR_ne (by omega), hρ5, setR_ne (by omega), hρ4, setR_ne (by omega)]
  have h7_8 : ρ7 8 = ρ rRb + 1 := by
    rw [hρ7, setR_ne (by decide), hρ6, setR_ne (by decide), hρ5, setR_same, hρ4, setR_same, hz 8 (by decide)]; omega
  have h7_9 : ρ7 9 = ρ rP + 2 * (W + 1) := by
    have h6_W1 : ρ6 rW1 = W + 1 := by rw [hρ6, setR_ne (by omega), hρ5, setR_ne (by omega), hρ4, setR_ne (by omega), hW1eq]
    have h5_P : ρ5 rP = ρ rP := by rw [hρ5, setR_ne (by omega), hρ4, setR_ne (by omega)]
    rw [hρ7, setR_same, h6_W1, hρ6, setR_same, h5_P, hρ5, setR_ne (by decide), hρ4, setR_ne (by decide), hz 9 (by decide)]; omega
  have h7_z10 : ZeroFrom 10 ρ7 := fun i hi => by
    rw [hρ7, setR_ne (by omega), hρ6, setR_ne (by omega), hρ5, setR_ne (by omega), hρ4, setR_ne (by omega)]; exact hz i (by omega)
  have s8 := emitModPowCleanRevAt_spec (m := m) (w := w) rAb 8 rNb rP rW1 rW 9
    (by omega) (by decide) (by omega) (by omega) (by omega) (by omega) (by decide)
    W ρ7 pos (fun i hi => h7_z10 i (Nat.le_trans (by decide : 10 ≤ 11) hi))
    (by rw [h7_lo rW1 hW1, hW1eq])
    (by rw [h7_lo rAb hAb]; exact hAm) (by rw [h7_8, h7_lo rW hW, hWeq]; omega)
    (by rw [h7_lo rNb hNb]; exact hNm) (by rw [h7_lo rP hP]; omega)
    (by rw [h7_9, h7_lo rW hW, hWeq]; omega) (by rw [h7_lo rW hW, hWeq]; omega)
    (by rw [h7_lo rAb hAb, h7_9, h7_lo rW hW, hWeq]; unfold Out at hAP ⊢; omega)
    (by rw [h7_8, h7_lo rW hW, hWeq, h7_9]; unfold Out at hRP ⊢; omega)
    (by rw [h7_lo rNb hNb, h7_9, h7_lo rW hW, hWeq]; unfold Out at hNP ⊢; omega)
    (by rw [h7_lo rP hP, h7_9, h7_lo rW hW, hWeq]; unfold Out; left; omega)
  rw [h7_lo rAb hAb, h7_8, h7_lo rNb hNb, h7_lo rP hP, h7_lo rW hW, hWeq, h7_9] at s8
  have s9 := zeroReg_spec (w := w) (8 : Fin 38) (ρ rRb + 1) ρ7 pos h7_8
  obtain ⟨ρ10, hρ10⟩ : ∃ x, x = setR ρ7 8 0 := ⟨_, rfl⟩; rw [← hρ10] at s9
  have s10 := zeroReg_spec (w := w) (9 : Fin 38) (ρ rP + 2 * (W + 1)) ρ10 pos (by rw [hρ10, setR_ne (by decide), h7_9])
  have h10_eq : setR ρ10 9 0 = ρ := by
    funext j
    by_cases hj : j.val < 8
    · rw [setR_ne (by omega), hρ10, setR_ne (by omega)]; exact h7_lo j hj
    · rw [hz j (by omega)]
      by_cases h9j : j = 9
      · subst h9j; simp [setR_same]
      rw [setR_other _ _ h9j, hρ10]
      by_cases h8j : j = 8
      · subst h8j; simp [setR_same]
      rw [setR_other _ _ h8j]
      exact h7_z10 j (by have := Fin.val_ne_of_ne h8j; have := Fin.val_ne_of_ne h9j; dsimp at *; omega)
  rw [h10_eq] at s10
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5
    (runs_seq s6 (runs_seq s7 (runs_seq s8 (runs_seq s9 s10))))))))
  simp only [List.nil_append, List.append_nil] at hseq
  have hout :
      encodeQuantumGates (compile m (dec1CleanG (ρ rP) (ρ rP + (W + 1)) W (ρ rP + shOffDec W)).reverse) ++
      encodeQuantumGates (compile m (modPowCleanG (ρ rAb) (ρ rRb + 1) (ρ rNb) (ρ rP) W W (ρ rP + 2 * (W + 1))).reverse) =
      encodeQuantumGates (compile m (shorHalfPrep (ρ rAb) (ρ rRb) (ρ rNb) W (ρ rP)).reverse) := by
    unfold shorHalfPrep shOffY shOffYm1 shOffPow
    simp only [Nat.add_zero, List.reverse_append, encodeQuantumGates_compile_append]
  rw [hout] at hseq
  have h5_P : ρ5 rP = ρ rP := by rw [hρ5, setR_ne (by omega), hρ4, setR_ne (by omega)]
  have h6_W1 : ρ6 rW1 = W + 1 := by rw [hρ6, setR_ne (by omega), hρ5, setR_ne (by omega), hρ4, setR_ne (by omega), hW1eq]
  rw [h5_P, h6_W1] at hseq
  unfold emitShorHalfRev
  refine runs_mono ?_ hseq
  have hdec_le : ρ rP + shOffDec W ≤ m := by unfold shOffDec; omega
  clear hseq s1 s1' s2 s3 s4 s5 s6 s7 s8 s9 s10
  have hwrap : ∀ D A r1 r2 r3 r4 r5 r6 : Nat,
      r1 ≤ m → r2 ≤ m → r3 ≤ m → r4 ≤ m → r5 ≤ m → r6 ≤ m →
      D + (6 * r4 + 2 + (6 * r5 + 2 + (1 * (16 * r1 + 10) + 1 + (1 + (1 * (16 * r2 + 10) + 1 +
      (2 * (16 * r3 + 10) + 1 + (A + (6 * (r1 + 1) + 2 + (6 * r6 + 2))))))))) ≤
      D + A + 110 * m + 80 := by intros; omega
  exact hwrap _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) hdec_le (by omega)

/-- State-preserving `shorHalfWitnessG` emitter (`Stmt 37`, Tier 0 = `0..7`, `ZeroFrom 8`).
    Also emits `(shorHalfWitnessG ...).reverse` since `shorHalfWitnessG_reverse` is a palindrome. -/
def emitShorHalfWitnessAt (rNb rKb rAb rRb rOut rW rW1 rP : Fin 38)
    (hW1 : rW1.val < 8) (hP : rP.val < 8) : Stmt 37 :=
  .seq (emitShorHalfFwd rNb rAb rRb rW rW1 rP hW1 hP)
  (.seq (addCopies rW1 9 15 6)
  (.seq (addIncs 9 2)
  (.seq (emitGcdWitnessAt rNb rKb 8 rOut rW rW1 9)
  (.seq (RMEmitGcdFull.subCopies rW1 9 15 6)
  (.seq (.dec 9)
  (.seq (.dec 9)
        (emitShorHalfRev rNb rAb rRb rW rW1 rP hW1 hP)))))))

theorem emitShorHalfWitnessAt_spec {m : Nat} {w : List OutSym}
    (rNb rKb rAb rRb rOut rW rW1 rP : Fin 38)
    (hNb : rNb.val < 8) (hKb : rKb.val < 8) (hAb : rAb.val < 8) (hRb : rRb.val < 8)
    (hOut : rOut.val < 8) (hW : rW.val < 8) (hW1 : rW1.val < 8) (hP : rP.val < 8)
    (ρ : Regs 37) (pos : Nat) (hz : ZeroFrom 8 ρ)
    (hW1eq : ρ rW1 = ρ rW + 1) (hWpos : 1 ≤ ρ rW)
    (hNm : ρ rNb + (ρ rW + 1) ≤ m) (hKm : ρ rKb + (ρ rW + 1) ≤ m)
    (hAm : ρ rAb + (ρ rW + 1) ≤ m) (hRm : ρ rRb + (ρ rW + 1) ≤ m)
    (hOutm : ρ rOut < m) (hPm : ρ rP + shorHalfSize (ρ rW) ≤ m)
    (hNP : Out (ρ rNb) (ρ rW + 1) (ρ rP) (shorHalfSize (ρ rW)))
    (hKP : Out (ρ rKb) (ρ rW + 1) (ρ rP) (shorHalfSize (ρ rW)))
    (hAP : Out (ρ rAb) (ρ rW + 1) (ρ rP) (shorHalfSize (ρ rW)))
    (hRP : Out (ρ rRb) (ρ rW + 1) (ρ rP) (shorHalfSize (ρ rW)))
    (hOutP : ρ rOut < ρ rP ∨ ρ rP + shorHalfSize (ρ rW) ≤ ρ rOut) :
    Runs w (emitShorHalfWitnessAt rNb rKb rAb rRb rOut rW rW1 rP hW1 hP) ρ pos ρ pos
      ((ρ rW + 1) * ((ρ rW + 1) * ((ρ rW + 1) * (172032 * m + 29488) + 201264 * m + 104354) + 161112 * m + 89894) + 50000 * m + 28000)
      (encodeQuantumGates (compile m (shorHalfWitnessG (ρ rNb) (ρ rKb) (ρ rAb) (ρ rRb) (ρ rOut) (ρ rW) (ρ rP)))) := by
  generalize hWeq : ρ rW = W
  rw [hWeq] at hW1eq hWpos hNm hKm hAm hRm hPm hNP hKP hAP hRP hOutP
  have hshs : shorHalfSize W = 2 * (W + 1) + mpSize W W + dec1Size W + gcdWitnessSize W := rfl
  have hdec : dec1Size W = 6 * (W + 1) + 2 := dec1Size_closed W
  obtain ⟨ρ9, h9_lo, h9_z10, h9_8, h9_9, s1⟩ :=
    emitShorHalfFwd_spec (m := m) (w := w) rNb rAb rRb rW rW1 rP hNb hAb hRb hW hW1 hP W
      ρ pos hz hWeq hW1eq hNm hAm hRm hPm hNP hAP hRP
  have s2 := addCopies_spec (w := w) rW1 9 15 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (by decide) 6 ρ9 pos (h9_z10 15 (by decide))
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ9 9 (ρ9 9 + 6 * ρ9 rW1) := ⟨_, rfl⟩; rw [← hρ2] at s2
  have s3 := addIncs_spec (w := w) (9 : Fin 38) 2 ρ2 pos
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 9 (ρ2 9 + 2) := ⟨_, rfl⟩; rw [← hρ3] at s3
  have h3_lo : ∀ i : Fin 38, i.val < 8 → ρ3 i = ρ i := fun i hi => by
    rw [hρ3, setR_ne (by omega), hρ2, setR_ne (by omega)]; exact h9_lo i hi
  have h3_8 : ρ3 8 = ρ rP + (W + 1) := by rw [hρ3, setR_ne (by decide), hρ2, setR_ne (by decide), h9_8]
  have h3_9 : ρ3 9 = ρ rP + shOffGcd W := by
    rw [hρ3, setR_same, hρ2, setR_same, h9_9, h9_lo rW1 hW1, hW1eq]; unfold shOffGcd; omega
  have h3_z10 : ZeroFrom 10 ρ3 := fun i hi => by
    rw [hρ3, setR_ne (by omega), hρ2, setR_ne (by omega)]; exact h9_z10 i hi
  have s4 := emitGcdWitnessAt_spec (m := m) (w := w) rNb rKb 8 rOut rW rW1 9
    (by omega) (by omega) (by decide) (by omega) (by omega) (by omega) (by decide)
    ρ3 pos h3_z10 (by rw [h3_lo rW1 hW1, h3_lo rW hW, hWeq, hW1eq]) (by rw [h3_lo rW hW, hWeq]; exact hWpos)
    (by rw [h3_lo rNb hNb, h3_lo rW hW, hWeq]; exact hNm) (by rw [h3_lo rKb hKb, h3_lo rW hW, hWeq]; exact hKm)
    (by rw [h3_8, h3_lo rW hW, hWeq]; omega)
    (by rw [h3_9, h3_lo rW hW, hWeq]; unfold shOffGcd shOffDec; omega)
    (by rw [h3_lo rOut hOut]; exact hOutm)
    (by rw [h3_lo rNb hNb, h3_lo rW hW, hWeq, h3_9]; unfold Out at hNP ⊢; unfold shOffGcd shOffDec; omega)
    (by rw [h3_lo rKb hKb, h3_lo rW hW, hWeq, h3_9]; unfold Out at hKP ⊢; unfold shOffGcd shOffDec; omega)
    (by rw [h3_8, h3_lo rW hW, hWeq, h3_9]; unfold Out shOffGcd shOffDec; left; omega)
    (by rw [h3_lo rOut hOut, h3_9, h3_lo rW hW, hWeq]; unfold shOffGcd shOffDec at *; omega)
  rw [h3_lo rNb hNb, h3_lo rKb hKb, h3_8, h3_lo rOut hOut, h3_lo rW hW, hWeq, h3_9] at s4
  have s5 := RMEmitGcdFull.subCopies_spec (w := w) rW1 9 15 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (by decide) 6 ρ3 pos (h3_z10 15 (by decide))
  obtain ⟨ρ5, hρ5⟩ : ∃ x, x = setR ρ3 9 (ρ3 9 - 6 * ρ3 rW1) := ⟨_, rfl⟩; rw [← hρ5] at s5
  have s6 : Runs w (.dec (9 : Fin 38)) ρ5 pos (setR ρ5 9 (ρ5 9 - 1)) pos 2 [] := ⟨2, Nat.le_refl _, Exec.dec 9 ρ5 pos⟩
  obtain ⟨ρ6, hρ6⟩ : ∃ x, x = setR ρ5 9 (ρ5 9 - 1) := ⟨_, rfl⟩; rw [← hρ6] at s6
  have s7 : Runs w (.dec (9 : Fin 38)) ρ6 pos (setR ρ6 9 (ρ6 9 - 1)) pos 2 [] := ⟨2, Nat.le_refl _, Exec.dec 9 ρ6 pos⟩
  have h7_eq : setR ρ6 9 (ρ6 9 - 1) = ρ9 := by
    funext j
    by_cases hj : j = 9
    · subst hj
      rw [setR_same, hρ6, setR_same, hρ5, setR_same, h3_9, h3_lo rW1 hW1, hW1eq, h9_9]
      have : shOffGcd W = shOffDec W + (6 * (W + 1) + 2) := by rw [← hdec]; rfl
      rw [this]; omega
    · rw [setR_other _ _ hj, hρ6, setR_other _ _ hj, hρ5, setR_other _ _ hj,
          hρ3, setR_other _ _ hj, hρ2, setR_other _ _ hj]
  rw [h7_eq] at s7
  have s8 := emitShorHalfRev_spec (m := m) (w := w) rNb rAb rRb rW rW1 rP hNb hAb hRb hW hW1 hP W
    ρ ρ9 pos hz h9_lo h9_z10 h9_8 h9_9 hWeq hW1eq hNm hAm hRm hPm hNP hAP hRP
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6 (runs_seq s7 s8))))))
  simp only [List.nil_append] at hseq
  have hout :
      encodeQuantumGates (compile m (shorHalfPrep (ρ rAb) (ρ rRb) (ρ rNb) W (ρ rP))) ++
      (encodeQuantumGates (compile m (gcdWitnessCheckG (ρ rNb) (ρ rKb) (ρ rP + (W + 1)) (ρ rOut) W (ρ rP + shOffGcd W))) ++
       encodeQuantumGates (compile m (shorHalfPrep (ρ rAb) (ρ rRb) (ρ rNb) W (ρ rP)).reverse)) =
      encodeQuantumGates (compile m (shorHalfWitnessG (ρ rNb) (ρ rKb) (ρ rAb) (ρ rRb) (ρ rOut) W (ρ rP))) := by
    unfold shorHalfWitnessG shOffYm1; simp only [encodeQuantumGates_compile_append, List.append_assoc]
  rw [hout] at hseq
  rw [h9_lo rW1 hW1, h3_lo rW1 hW1, hW1eq] at hseq
  unfold emitShorHalfWitnessAt
  refine runs_mono ?_ hseq
  have hmain := shorHalf_cost_le W m
  clear hseq s1 s2 s3 s4 s5 s6 s7 s8
  have hwrap : ∀ A B C D F G : Nat,
      A + B + C + D + A + F + 450 * m + 350 ≤ G →
      A + B + F + 110 * m + 80 + (6 * (16 * (W + 1) + 10) + 1 + (2 * 2 + 1 +
      (C + (6 * (17 * (W + 1) + 4) + 1 + (2 + (2 + (D + A + 110 * m + 80))))))) ≤ G := by
    clear hmain; intros; omega
  exact hwrap _ _ _ _ _ _ hmain

/-! ## 2. State-preserving `cfStepWitnessG` emitter (`Stmt 49`, Tier 0 = `0..11`, `ZeroFrom 12`) -/


private theorem six_euSize_eq (W : Nat) : 6 * euSize W = (W + 1) * (108 * (W + 1) + 90) + 12 := by
  have heu := euSize_closed W
  have h1 : 6 * (10 * (W + 1) + 2) = (W + 1) * 60 + 12 := by omega
  have h2 : 6 * ((W + 1) * (18 * (W + 1) + 5)) = (W + 1) * (108 * (W + 1) + 30) := by
    rw [← Nat.mul_assoc, Nat.mul_comm 6 (W + 1), Nat.mul_assoc]; apply congrArg ((W + 1) * ·); omega
  have h3 : (W + 1) * 60 + (W + 1) * (108 * (W + 1) + 30) = (W + 1) * (108 * (W + 1) + 90) := by
    rw [← Nat.mul_add]; apply congrArg ((W + 1) * ·); omega
  rw [heu, Nat.mul_add, h1, h2]
  rw [Nat.add_right_comm ((W + 1) * 60) 12 _, h3]

private theorem cfStepCfPart_wrap_le (m A r1 r2 r3 r4 r5 r6 r7 : Nat)
    (h1 : r1 ≤ m) (h2 : r2 ≤ m) (h3 : r3 ≤ m) (h4 : r4 ≤ m) (h5 : r5 ≤ m) (h6 : r6 ≤ m) (h7 : r7 ≤ m) :
    1 * (16 * r1 + 10) + 1 + (1 * (16 * r2 + 10) + 1 + (1 * (16 * r3 + 10) + 1 +
    (1 * (16 * r4 + 10) + 1 + (1 * (16 * r5 + 10) + 1 + (1 * (16 * r6 + 10) + 1 +
    (1 * (16 * r3 + 10) + 1 + (1 * (16 * r5 + 10) + 1 + (A + 3500 * m + 2200 +
    (6 * r7 + 2 + (6 * r6 + 2 + (6 * r5 + 2 + (6 * r4 + 2 + (6 * r3 + 2 + (6 * r2 + 2 + (6 * r1 + 2))))))))))))))) ≤
    A + 3700 * m + 2350 := by omega

private theorem cfStepShPart_wrap_le (m A B r1 r2 r3 r4 r5 r6 r7 r8 : Nat)
    (h1 : r1 ≤ m) (h2 : r2 ≤ m) (h3 : r3 ≤ m) (h4 : r4 ≤ m) (h5 : r5 ≤ m) (h6 : r6 ≤ m) (h7 : r7 ≤ m) (h8 : r8 ≤ m) :
    1 * (16 * r1 + 10) + 1 + (1 * (16 * r2 + 10) + 1 + (1 * (16 * r3 + 10) + 1 +
    (1 * (16 * r4 + 10) + 1 + (1 * (16 * r5 + 10) + 1 + (1 * (16 * r6 + 10) + 1 +
    (1 * (16 * r7 + 10) + 1 + (B + 60 * m + 450 + (A + 50000 * m + 28000 +
    (6 * r8 + 2 + (6 * r7 + 2 + (6 * r6 + 2 + (6 * r5 + 2 + (6 * r4 + 2 + (6 * r3 + 2 + (6 * r2 + 2 + (6 * r1 + 2)))))))))))))))) ≤
    A + B + 50260 * m + 28600 := by
  have hs1 : r1 + r2 + r3 + r4 ≤ 4 * m := by clear h5 h6 h7 h8; omega
  have hs2 : r5 + r6 + r7 ≤ 3 * m := by clear h1 h2 h3 h4 h8; omega
  clear h1 h2 h3 h4 h5 h6 h7
  have h12 : (r1 + r2 + r3 + r4) + (r5 + r6 + r7) ≤ 7 * m := by omega
  have hmul : 22 * ((r1 + r2 + r3 + r4) + (r5 + r6 + r7)) ≤ 22 * (7 * m) := Nat.mul_le_mul_left 22 h12
  clear hs1 hs2 h12
  omega

private theorem setR50_ne {ρ : Regs 49} {a b : Fin 50} {v : Nat}
    (h : a.val ≠ b.val) : setR ρ a v b = ρ b :=
  setR_other ρ v (fun heq => h (congrArg Fin.val heq.symm))

/-- Add `ρ rP + csOffSH W T` to `rDst` (where `rDst = 19`, initially `0`) on `Stmt 49`,
    using zeroed scratch `20, 21, 22, 23` and preserving all other registers. -/
private def addCfOffSH49 (rW1 rT rP : Fin 50) : Stmt 49 :=
  .seq (addCopies rW1 20 23 18)
  (.seq (addIncs 20 5)
  (.seq (addCopies rW1 21 23 10)
  (.seq (addIncs 21 2)
  (.seq (addMul rW1 20 21 22 23)
  (.seq (addCopies rP 19 23 1)
  (.seq (addCopies rW1 19 23 5)
  (.seq (.inc 19)
  (.seq (addMul rT 21 19 22 23)
  (.seq (zeroReg 21)
        (zeroReg 20))))))))))

private theorem addCfOffSH49_spec {m : Nat} {w : List OutSym} (rW1 rT rP : Fin 50)
    (hW1 : rW1.val < 12) (hT : rT.val < 12) (hP : rP.val < 12)
    (W T : Nat) (ρ : Regs 49) (pos : Nat) (hz : ZeroFrom 19 ρ)
    (hW1eq : ρ rW1 = W + 1) (hTeq : ρ rT = T)
    (hPm : ρ rP ≤ m) (hTm : T ≤ m) (hCFm : cfSize W T ≤ m) :
    Runs w (addCfOffSH49 rW1 rT rP) ρ pos (setR ρ 19 (ρ rP + csOffSH W T)) pos
      ((W + 1) * (396 * (W + 1) + 840) + 60 * m + 450) [] := by
  have heu : euSize W = 10 * (W + 1) + 2 + (W + 1) * (18 * (W + 1) + 5) := euSize_closed W
  have hcf : cfSize W T = 4 * (W + 1) + 1 + T * euSize W := rfl
  have hcs : csOffSH W T = 5 * (W + 1) + 1 + T * euSize W := by unfold csOffSH; rw [hcf]; omega
  have hTeu_le : T * euSize W ≤ m := by omega
  have s1 := addCopies_spec (w := w) rW1 20 23 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (by decide) 18 ρ pos (hz 23 (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 20 (ρ 20 + 18 * ρ rW1) := ⟨_, rfl⟩; rw [← hρ1] at s1
  have s2 := addIncs_spec (w := w) (20 : Fin 50) 5 ρ1 pos
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 20 (ρ1 20 + 5) := ⟨_, rfl⟩; rw [← hρ2] at s2
  have h2_20 : ρ2 20 = 18 * (W + 1) + 5 := by rw [hρ2, setR_same, hρ1, setR_same, hz 20 (by decide), hW1eq]; omega
  have h2_W1 : ρ2 rW1 = W + 1 := by rw [hρ2, setR50_ne (by omega), hρ1, setR50_ne (by omega), hW1eq]
  have h2_z23 : ρ2 23 = 0 := by rw [hρ2, setR50_ne (by decide), hρ1, setR50_ne (by decide)]; exact hz 23 (by decide)
  have s3 := addCopies_spec (w := w) rW1 21 23 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (by decide) 10 ρ2 pos h2_z23
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 21 (ρ2 21 + 10 * ρ2 rW1) := ⟨_, rfl⟩; rw [← hρ3] at s3
  have s4 := addIncs_spec (w := w) (21 : Fin 50) 2 ρ3 pos
  obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 21 (ρ3 21 + 2) := ⟨_, rfl⟩; rw [← hρ4] at s4
  have h4_21 : ρ4 21 = 10 * (W + 1) + 2 := by
    rw [hρ4, setR_same, hρ3, setR_same, h2_W1, hρ2, setR50_ne (by decide), hρ1, setR50_ne (by decide), hz 21 (by decide)]; omega
  have h4_20 : ρ4 20 = 18 * (W + 1) + 5 := by rw [hρ4, setR50_ne (by decide), hρ3, setR50_ne (by decide), h2_20]
  have h4_W1 : ρ4 rW1 = W + 1 := by rw [hρ4, setR50_ne (by omega), hρ3, setR50_ne (by omega), h2_W1]
  have h4_z22 : ρ4 22 = 0 := by
    rw [hρ4, setR50_ne (by decide), hρ3, setR50_ne (by decide), hρ2, setR50_ne (by decide), hρ1, setR50_ne (by decide)]; exact hz 22 (by decide)
  have h4_z23 : ρ4 23 = 0 := by rw [hρ4, setR50_ne (by decide), hρ3, setR50_ne (by decide), h2_z23]
  have s5 := addMul_spec (w := w) rW1 20 21 22 23
    (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ρ4 pos h4_z22 h4_z23
  obtain ⟨ρ5, hρ5⟩ : ∃ x, x = setR ρ4 21 (ρ4 21 + ρ4 rW1 * ρ4 20) := ⟨_, rfl⟩; rw [← hρ5] at s5
  have h5_21 : ρ5 21 = euSize W := by rw [hρ5, setR_same, h4_21, h4_W1, h4_20, heu]
  have h5_P : ρ5 rP = ρ rP := by
    rw [hρ5, setR50_ne (by omega), hρ4, setR50_ne (by omega), hρ3, setR50_ne (by omega), hρ2, setR50_ne (by omega), hρ1, setR50_ne (by omega)]
  have h5_W1 : ρ5 rW1 = W + 1 := by rw [hρ5, setR50_ne (by omega), h4_W1]
  have h5_T : ρ5 rT = T := by
    rw [hρ5, setR50_ne (by omega), hρ4, setR50_ne (by omega), hρ3, setR50_ne (by omega), hρ2, setR50_ne (by omega), hρ1, setR50_ne (by omega), hTeq]
  have h5_z23 : ρ5 23 = 0 := by rw [hρ5, setR50_ne (by decide), h4_z23]
  have s6 := addCopies_spec (w := w) rP 19 23 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (by decide) 1 ρ5 pos h5_z23
  obtain ⟨ρ6, hρ6⟩ : ∃ x, x = setR ρ5 19 (ρ5 19 + 1 * ρ5 rP) := ⟨_, rfl⟩; rw [← hρ6] at s6
  have s7 := addCopies_spec (w := w) rW1 19 23 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (by decide) 5 ρ6 pos
    (by rw [hρ6, setR50_ne (by decide), h5_z23])
  obtain ⟨ρ7, hρ7⟩ : ∃ x, x = setR ρ6 19 (ρ6 19 + 5 * ρ6 rW1) := ⟨_, rfl⟩; rw [← hρ7] at s7
  have s8 : Runs w (.inc (19 : Fin 50)) ρ7 pos (setR ρ7 19 (ρ7 19 + 1)) pos 1 [] := ⟨1, Nat.le_refl _, Exec.inc 19 ρ7 pos⟩
  obtain ⟨ρ8, hρ8⟩ : ∃ x, x = setR ρ7 19 (ρ7 19 + 1) := ⟨_, rfl⟩; rw [← hρ8] at s8
  have h8_19 : ρ8 19 = ρ rP + 5 * (W + 1) + 1 := by
    have h6_W1 : ρ6 rW1 = W + 1 := by rw [hρ6, setR50_ne (by omega), h5_W1]
    have h5_19 : ρ5 19 = 0 := by
      rw [hρ5, setR50_ne (by decide), hρ4, setR50_ne (by decide), hρ3, setR50_ne (by decide), hρ2, setR50_ne (by decide), hρ1, setR50_ne (by decide)]
      exact hz 19 (by decide)
    rw [hρ8, setR_same, hρ7, setR_same, h6_W1, hρ6, setR_same, h5_19, h5_P]; omega
  have h8_T : ρ8 rT = T := by rw [hρ8, setR50_ne (by omega), hρ7, setR50_ne (by omega), hρ6, setR50_ne (by omega), h5_T]
  have h8_21 : ρ8 21 = euSize W := by rw [hρ8, setR50_ne (by decide), hρ7, setR50_ne (by decide), hρ6, setR50_ne (by decide), h5_21]
  have h8_z22 : ρ8 22 = 0 := by
    rw [hρ8, setR50_ne (by decide), hρ7, setR50_ne (by decide), hρ6, setR50_ne (by decide), hρ5, setR50_ne (by decide), h4_z22]
  have h8_z23 : ρ8 23 = 0 := by rw [hρ8, setR50_ne (by decide), hρ7, setR50_ne (by decide), hρ6, setR50_ne (by decide), h5_z23]
  have s9 := addMul_spec (w := w) rT 21 19 22 23
    (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ρ8 pos h8_z22 h8_z23
  obtain ⟨ρ9, hρ9⟩ : ∃ x, x = setR ρ8 19 (ρ8 19 + ρ8 rT * ρ8 21) := ⟨_, rfl⟩; rw [← hρ9] at s9
  have h9_19 : ρ9 19 = ρ rP + csOffSH W T := by rw [hρ9, setR_same, h8_19, h8_T, h8_21, hcs]; omega
  have h9_21 : ρ9 21 = euSize W := by rw [hρ9, setR50_ne (by decide), h8_21]
  have h9_20 : ρ9 20 = 18 * (W + 1) + 5 := by
    rw [hρ9, setR50_ne (by decide), hρ8, setR50_ne (by decide), hρ7, setR50_ne (by decide), hρ6, setR50_ne (by decide), hρ5, setR50_ne (by decide), h4_20]
  have s10 := zeroReg_spec (w := w) (21 : Fin 50) (euSize W) ρ9 pos h9_21
  obtain ⟨ρ10, hρ10⟩ : ∃ x, x = setR ρ9 21 0 := ⟨_, rfl⟩; rw [← hρ10] at s10
  have s11 := zeroReg_spec (w := w) (20 : Fin 50) (18 * (W + 1) + 5) ρ10 pos (by rw [hρ10, setR50_ne (by decide), h9_20])
  have hfin : setR ρ10 20 0 = setR ρ 19 (ρ rP + csOffSH W T) := by
    funext j
    by_cases h20 : j = 20
    · subst h20; rw [setR_same, setR50_ne (by decide), hz 20 (by decide)]
    rw [setR_other _ _ h20, hρ10]
    by_cases h21 : j = 21
    · subst h21; rw [setR_same, setR50_ne (by decide), hz 21 (by decide)]
    rw [setR_other _ _ h21]
    by_cases h19 : j = 19
    · subst h19; rw [h9_19, setR_same]
    rw [setR_other _ _ h19, hρ9, setR_other _ _ h19, hρ8, setR_other _ _ h19, hρ7, setR_other _ _ h19,
        hρ6, setR_other _ _ h19, hρ5, setR_other _ _ h21, hρ4, setR_other _ _ h21, hρ3, setR_other _ _ h21,
        hρ2, setR_other _ _ h20, hρ1, setR_other _ _ h20]
  rw [hfin] at s11
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5
    (runs_seq s6 (runs_seq s7 (runs_seq s8 (runs_seq s9 (runs_seq s10 s11)))))))))
  simp only [List.nil_append] at hseq
  have h6_W1 : ρ6 rW1 = W + 1 := by rw [hρ6, setR50_ne (by omega), h5_W1]
  rw [hW1eq, h2_W1, h4_W1, h4_20, h5_P, h6_W1, h8_T, h8_21] at hseq
  refine runs_mono ?_ hseq
  clear hseq s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
  have h1 : (W + 1) * (16 * (18 * (W + 1) + 5) + 25) = (W + 1) * (288 * (W + 1) + 105) := by
    apply congrArg ((W + 1) * ·); omega
  have h2 : T * (16 * euSize W + 25) ≤ 41 * m := by
    have : T * (16 * euSize W + 25) = 16 * (T * euSize W) + 25 * T := by
      rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm T 16, Nat.mul_assoc, Nat.mul_comm T 25]
    omega
  have h3 := six_euSize_eq W
  have h4 : (W + 1) * (288 * (W + 1) + 105) + (W + 1) * (108 * (W + 1) + 90) + 636 * (W + 1) ≤
      (W + 1) * (396 * (W + 1) + 840) := by
    have : 636 * (W + 1) = (W + 1) * 636 := Nat.mul_comm 636 (W + 1)
    rw [this, ← Nat.mul_add, ← Nat.mul_add]; exact Nat.mul_le_mul_left (W + 1) (by omega)
  rw [h1, h3]
  have hfin2 : ∀ A B C D : Nat, B ≤ 41 * m → A + C + 636 * (W + 1) ≤ D →
      18 * (16 * (W + 1) + 10) + 1 + (2 * 5 + 1 + (10 * (16 * (W + 1) + 10) + 1 + (2 * 2 + 1 +
      (A + 4 + (1 * (16 * ρ rP + 10) + 1 + (5 * (16 * (W + 1) + 10) + 1 + (1 +
      (B + 4 + (C + 12 + 2 + (6 * (18 * (W + 1) + 5) + 2)))))))))) ≤
      D + 60 * m + 450 := by
    clear h1 h2 h3 h4 hTeu_le hCFm heu hcf hcs; intros; omega
  exact hfin2 _ _ _ _ h2 h4

/-- Emit `cfDenomCleanG Cb Qb p w t (p + (w + 1))` on `Stmt 49` (`Tier 0 = 0..11`, `ZeroFrom 12`). -/
private def emitCfStepCfPart (rCb rQb rW rW1 rT rP : Fin 50) (rev : Bool) : Stmt 49 :=
  .seq (addCopies rCb 12 25 1)
  (.seq (addCopies rQb 13 25 1)
  (.seq (addCopies rP 14 25 1)
  (.seq (addCopies rW 15 25 1)
  (.seq (addCopies rW1 16 25 1)
  (.seq (addCopies rT 17 25 1)
  (.seq (addCopies rP 18 25 1)
  (.seq (addCopies rW1 18 25 1)
  (.seq (shiftStmt 12 (if rev then emitCfDenomCleanRevAt 0 1 2 3 4 5 6 else emitCfDenomCleanAt 0 1 2 3 4 5 6))
  (.seq (zeroReg 18)
  (.seq (zeroReg 17)
  (.seq (zeroReg 16)
  (.seq (zeroReg 15)
  (.seq (zeroReg 14)
  (.seq (zeroReg 13)
        (zeroReg 12)))))))))))))))

private theorem emitCfStepCfPart_spec {m : Nat} {w : List OutSym}
    (rCb rQb rW rW1 rT rP : Fin 50) (rev : Bool)
    (hCb : rCb.val < 12) (hQb : rQb.val < 12) (hW : rW.val < 12)
    (hW1 : rW1.val < 12) (hT : rT.val < 12) (hP : rP.val < 12)
    (W T : Nat) (ρ : Regs 49) (pos : Nat) (hz : ZeroFrom 12 ρ)
    (hWeq : ρ rW = W) (hW1eq : ρ rW1 = W + 1) (hTeq : ρ rT = T)
    (hCm : ρ rCb + (W + 1) ≤ m) (hQm : ρ rQb + (W + 1) ≤ m)
    (hPm : ρ rP + cfStepSize W T ≤ m) (hTm : T ≤ m)
    (hCP : Out (ρ rCb) (W + 1) (ρ rP) (cfStepSize W T))
    (hQP : Out (ρ rQb) (W + 1) (ρ rP) (cfStepSize W T)) :
    Runs w (emitCfStepCfPart rCb rQb rW rW1 rT rP rev) ρ pos ρ pos
      (T * ((W + 1) * ((W + 1) * (24384 * m + 4206) + 32200 * m + 16300) +
        28000 * m + 18160) + (W + 1) * (1604 * m + 504) + 3700 * m + 2350)
      (encodeQuantumGates (compile m
        (if rev then (cfDenomCleanG (ρ rCb) (ρ rQb) (ρ rP) W T (ρ rP + (W + 1))).reverse
         else cfDenomCleanG (ρ rCb) (ρ rQb) (ρ rP) W T (ρ rP + (W + 1))))) := by
  have hcfs : cfStepSize W T = (W + 1) + cfSize W T + shorHalfSize W := rfl
  have s1 := addCopies_spec (w := w) rCb 12 25 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (by decide) 1 ρ pos (hz 25 (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 12 (ρ 12 + 1 * ρ rCb) := ⟨_, rfl⟩; rw [← hρ1] at s1
  have s2 := addCopies_spec (w := w) rQb 13 25 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (by decide) 1 ρ1 pos
    (by rw [hρ1, setR50_ne (by decide)]; exact hz 25 (by decide))
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 13 (ρ1 13 + 1 * ρ1 rQb) := ⟨_, rfl⟩; rw [← hρ2] at s2
  have s3 := addCopies_spec (w := w) rP 14 25 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (by decide) 1 ρ2 pos
    (by rw [hρ2, setR50_ne (by decide), hρ1, setR50_ne (by decide)]; exact hz 25 (by decide))
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 14 (ρ2 14 + 1 * ρ2 rP) := ⟨_, rfl⟩; rw [← hρ3] at s3
  have s4 := addCopies_spec (w := w) rW 15 25 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (by decide) 1 ρ3 pos
    (by rw [hρ3, setR50_ne (by decide), hρ2, setR50_ne (by decide), hρ1, setR50_ne (by decide)]; exact hz 25 (by decide))
  obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 15 (ρ3 15 + 1 * ρ3 rW) := ⟨_, rfl⟩; rw [← hρ4] at s4
  have s5 := addCopies_spec (w := w) rW1 16 25 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (by decide) 1 ρ4 pos
    (by rw [hρ4, setR50_ne (by decide), hρ3, setR50_ne (by decide), hρ2, setR50_ne (by decide), hρ1, setR50_ne (by decide)]; exact hz 25 (by decide))
  obtain ⟨ρ5, hρ5⟩ : ∃ x, x = setR ρ4 16 (ρ4 16 + 1 * ρ4 rW1) := ⟨_, rfl⟩; rw [← hρ5] at s5
  have s6 := addCopies_spec (w := w) rT 17 25 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (by decide) 1 ρ5 pos
    (by rw [hρ5, setR50_ne (by decide), hρ4, setR50_ne (by decide), hρ3, setR50_ne (by decide), hρ2, setR50_ne (by decide), hρ1, setR50_ne (by decide)]; exact hz 25 (by decide))
  obtain ⟨ρ6, hρ6⟩ : ∃ x, x = setR ρ5 17 (ρ5 17 + 1 * ρ5 rT) := ⟨_, rfl⟩; rw [← hρ6] at s6
  have s7 := addCopies_spec (w := w) rP 18 25 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (by decide) 1 ρ6 pos
    (by rw [hρ6, setR50_ne (by decide), hρ5, setR50_ne (by decide), hρ4, setR50_ne (by decide), hρ3, setR50_ne (by decide), hρ2, setR50_ne (by decide), hρ1, setR50_ne (by decide)]; exact hz 25 (by decide))
  obtain ⟨ρ7, hρ7⟩ : ∃ x, x = setR ρ6 18 (ρ6 18 + 1 * ρ6 rP) := ⟨_, rfl⟩; rw [← hρ7] at s7
  have s8 := addCopies_spec (w := w) rW1 18 25 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (by decide) 1 ρ7 pos
    (by rw [hρ7, setR50_ne (by decide), hρ6, setR50_ne (by decide), hρ5, setR50_ne (by decide), hρ4, setR50_ne (by decide), hρ3, setR50_ne (by decide), hρ2, setR50_ne (by decide), hρ1, setR50_ne (by decide)]; exact hz 25 (by decide))
  obtain ⟨ρ8, hρ8⟩ : ∃ x, x = setR ρ7 18 (ρ7 18 + 1 * ρ7 rW1) := ⟨_, rfl⟩; rw [← hρ8] at s8
  have h1_Qb : ρ1 rQb = ρ rQb := by rw [hρ1, setR50_ne (by omega)]
  have h2_P : ρ2 rP = ρ rP := by rw [hρ2, setR50_ne (by omega), hρ1, setR50_ne (by omega)]
  have h3_W : ρ3 rW = W := by rw [hρ3, setR50_ne (by omega), hρ2, setR50_ne (by omega), hρ1, setR50_ne (by omega), hWeq]
  have h4_W1 : ρ4 rW1 = W + 1 := by rw [hρ4, setR50_ne (by omega), hρ3, setR50_ne (by omega), hρ2, setR50_ne (by omega), hρ1, setR50_ne (by omega), hW1eq]
  have h5_T : ρ5 rT = T := by rw [hρ5, setR50_ne (by omega), hρ4, setR50_ne (by omega), hρ3, setR50_ne (by omega), hρ2, setR50_ne (by omega), hρ1, setR50_ne (by omega), hTeq]
  have h6_P : ρ6 rP = ρ rP := by rw [hρ6, setR50_ne (by omega), hρ5, setR50_ne (by omega), hρ4, setR50_ne (by omega), hρ3, setR50_ne (by omega), h2_P]
  have h7_W1 : ρ7 rW1 = W + 1 := by rw [hρ7, setR50_ne (by omega), hρ6, setR50_ne (by omega), hρ5, setR50_ne (by omega), h4_W1]
  have h8_lo : ∀ i : Fin 50, i.val < 12 → ρ8 i = ρ i := fun i hi => by
    rw [hρ8, setR50_ne (by omega), hρ7, setR50_ne (by omega), hρ6, setR50_ne (by omega), hρ5, setR50_ne (by omega),
        hρ4, setR50_ne (by omega), hρ3, setR50_ne (by omega), hρ2, setR50_ne (by omega), hρ1, setR50_ne (by omega)]
  have h8_z19 : ZeroFrom 19 ρ8 := fun i hi => by
    rw [hρ8, setR50_ne (by omega), hρ7, setR50_ne (by omega), hρ6, setR50_ne (by omega), hρ5, setR50_ne (by omega),
        hρ4, setR50_ne (by omega), hρ3, setR50_ne (by omega), hρ2, setR50_ne (by omega), hρ1, setR50_ne (by omega)]
    exact hz i (by omega)
  have h8_12 : ρ8 12 = ρ rCb := by
    rw [hρ8, setR50_ne (by decide), hρ7, setR50_ne (by decide), hρ6, setR50_ne (by decide), hρ5, setR50_ne (by decide),
        hρ4, setR50_ne (by decide), hρ3, setR50_ne (by decide), hρ2, setR50_ne (by decide), hρ1, setR_same, hz 12 (by decide)]; omega
  have h8_13 : ρ8 13 = ρ rQb := by
    rw [hρ8, setR50_ne (by decide), hρ7, setR50_ne (by decide), hρ6, setR50_ne (by decide), hρ5, setR50_ne (by decide),
        hρ4, setR50_ne (by decide), hρ3, setR50_ne (by decide), hρ2, setR_same, h1_Qb, hρ1, setR50_ne (by decide), hz 13 (by decide)]; omega
  have h8_14 : ρ8 14 = ρ rP := by
    rw [hρ8, setR50_ne (by decide), hρ7, setR50_ne (by decide), hρ6, setR50_ne (by decide), hρ5, setR50_ne (by decide),
        hρ4, setR50_ne (by decide), hρ3, setR_same, h2_P, hρ2, setR50_ne (by decide), hρ1, setR50_ne (by decide), hz 14 (by decide)]; omega
  have h8_15 : ρ8 15 = W := by
    rw [hρ8, setR50_ne (by decide), hρ7, setR50_ne (by decide), hρ6, setR50_ne (by decide), hρ5, setR50_ne (by decide),
        hρ4, setR_same, h3_W, hρ3, setR50_ne (by decide), hρ2, setR50_ne (by decide), hρ1, setR50_ne (by decide), hz 15 (by decide)]; omega
  have h8_16 : ρ8 16 = W + 1 := by
    rw [hρ8, setR50_ne (by decide), hρ7, setR50_ne (by decide), hρ6, setR50_ne (by decide), hρ5, setR_same, h4_W1,
        hρ4, setR50_ne (by decide), hρ3, setR50_ne (by decide), hρ2, setR50_ne (by decide), hρ1, setR50_ne (by decide), hz 16 (by decide)]; omega
  have h8_17 : ρ8 17 = T := by
    rw [hρ8, setR50_ne (by decide), hρ7, setR50_ne (by decide), hρ6, setR_same, h5_T,
        hρ5, setR50_ne (by decide), hρ4, setR50_ne (by decide), hρ3, setR50_ne (by decide), hρ2, setR50_ne (by decide), hρ1, setR50_ne (by decide), hz 17 (by decide)]; omega
  have h8_18 : ρ8 18 = ρ rP + (W + 1) := by
    rw [hρ8, setR_same, h7_W1, hρ7, setR_same, h6_P, hρ6, setR50_ne (by decide), hρ5, setR50_ne (by decide),
        hρ4, setR50_ne (by decide), hρ3, setR50_ne (by decide), hρ2, setR50_ne (by decide), hρ1, setR50_ne (by decide), hz 18 (by decide)]; omega
  let σ8 : Regs 37 := fun i => ρ8 (shiftReg 12 37 i)
  have hσ8_z : ZeroFrom 12 σ8 := fun i hi => h8_z19 (shiftReg 12 37 i) (by dsimp [shiftReg]; omega)
  have s9' : Runs w (if rev then emitCfDenomCleanRevAt 0 1 2 3 4 5 6 else emitCfDenomCleanAt 0 1 2 3 4 5 6) σ8 pos σ8 pos
      (T * ((W + 1) * ((W + 1) * (24384 * m + 4206) + 32200 * m + 16300) +
        28000 * m + 18160) + (W + 1) * (1604 * m + 504) + 3500 * m + 2200)
      (encodeQuantumGates (compile m
        (if rev then (cfDenomCleanG (ρ rCb) (ρ rQb) (ρ rP) W T (ρ rP + (W + 1))).reverse
         else cfDenomCleanG (ρ rCb) (ρ rQb) (ρ rP) W T (ρ rP + (W + 1))))) := by
    cases rev
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h := emitCfDenomCleanAt_spec (m := m) (w := w) 0 1 2 3 4 5 6
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        σ8 pos hσ8_z
        (by show ρ8 16 = ρ8 15 + 1; rw [h8_16, h8_15])
        (by show ρ8 12 + (ρ8 15 + 1) ≤ m; rw [h8_12, h8_15]; exact hCm)
        (by show ρ8 13 + (ρ8 15 + 1) ≤ m; rw [h8_13, h8_15]; exact hQm)
        (by show ρ8 14 + (ρ8 15 + 1) ≤ m; rw [h8_14, h8_15]; omega)
        (by show ρ8 18 + cfSize (ρ8 15) (ρ8 17) ≤ m; rw [h8_18, h8_15, h8_17]; omega)
        (by show ρ8 17 ≤ m; rw [h8_17]; exact hTm)
        (by show Out (ρ8 12) (ρ8 15 + 1) (ρ8 18) (cfSize (ρ8 15) (ρ8 17)); rw [h8_12, h8_15, h8_18, h8_17]; unfold Out at hCP ⊢; omega)
        (by show Out (ρ8 13) (ρ8 15 + 1) (ρ8 18) (cfSize (ρ8 15) (ρ8 17)); rw [h8_13, h8_15, h8_18, h8_17]; unfold Out at hQP ⊢; omega)
        (by show Out (ρ8 14) (ρ8 15 + 1) (ρ8 18) (cfSize (ρ8 15) (ρ8 17)); rw [h8_14, h8_15, h8_18, h8_17]; unfold Out; left; omega)
      have hσ_eq : σ8 0 = ρ rCb ∧ σ8 1 = ρ rQb ∧ σ8 2 = ρ rP ∧ σ8 3 = W ∧ σ8 5 = T ∧ σ8 6 = ρ rP + (W + 1) :=
        ⟨h8_12, h8_13, h8_14, h8_15, h8_17, h8_18⟩
      rw [hσ_eq.1, hσ_eq.2.1, hσ_eq.2.2.1, hσ_eq.2.2.2.1, hσ_eq.2.2.2.2.1, hσ_eq.2.2.2.2.2] at h
      exact h
    · simp only [↓reduceIte]
      have h := emitCfDenomCleanRevAt_spec (m := m) (w := w) 0 1 2 3 4 5 6
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        σ8 pos hσ8_z
        (by show ρ8 16 = ρ8 15 + 1; rw [h8_16, h8_15])
        (by show ρ8 12 + (ρ8 15 + 1) ≤ m; rw [h8_12, h8_15]; exact hCm)
        (by show ρ8 13 + (ρ8 15 + 1) ≤ m; rw [h8_13, h8_15]; exact hQm)
        (by show ρ8 14 + (ρ8 15 + 1) ≤ m; rw [h8_14, h8_15]; omega)
        (by show ρ8 18 + cfSize (ρ8 15) (ρ8 17) ≤ m; rw [h8_18, h8_15, h8_17]; omega)
        (by show ρ8 17 ≤ m; rw [h8_17]; exact hTm)
        (by show Out (ρ8 12) (ρ8 15 + 1) (ρ8 18) (cfSize (ρ8 15) (ρ8 17)); rw [h8_12, h8_15, h8_18, h8_17]; unfold Out at hCP ⊢; omega)
        (by show Out (ρ8 13) (ρ8 15 + 1) (ρ8 18) (cfSize (ρ8 15) (ρ8 17)); rw [h8_13, h8_15, h8_18, h8_17]; unfold Out at hQP ⊢; omega)
        (by show Out (ρ8 14) (ρ8 15 + 1) (ρ8 18) (cfSize (ρ8 15) (ρ8 17)); rw [h8_14, h8_15, h8_18, h8_17]; unfold Out; left; omega)
      have hσ_eq : σ8 0 = ρ rCb ∧ σ8 1 = ρ rQb ∧ σ8 2 = ρ rP ∧ σ8 3 = W ∧ σ8 5 = T ∧ σ8 6 = ρ rP + (W + 1) :=
        ⟨h8_12, h8_13, h8_14, h8_15, h8_17, h8_18⟩
      rw [hσ_eq.1, hσ_eq.2.1, hσ_eq.2.2.1, hσ_eq.2.2.2.1, hσ_eq.2.2.2.2.1, hσ_eq.2.2.2.2.2] at h
      exact h
  have s9 := runs_shiftStmt_self (d := 12) s9' ρ8 (fun _ => rfl)
  have s10 := zeroReg_spec (w := w) (18 : Fin 50) (ρ rP + (W + 1)) ρ8 pos h8_18
  obtain ⟨ρ10, hρ10⟩ : ∃ x, x = setR ρ8 18 0 := ⟨_, rfl⟩; rw [← hρ10] at s10
  have s11 := zeroReg_spec (w := w) (17 : Fin 50) T ρ10 pos (by rw [hρ10, setR50_ne (by decide), h8_17])
  obtain ⟨ρ11, hρ11⟩ : ∃ x, x = setR ρ10 17 0 := ⟨_, rfl⟩; rw [← hρ11] at s11
  have s12 := zeroReg_spec (w := w) (16 : Fin 50) (W + 1) ρ11 pos (by rw [hρ11, setR50_ne (by decide), hρ10, setR50_ne (by decide), h8_16])
  obtain ⟨ρ12, hρ12⟩ : ∃ x, x = setR ρ11 16 0 := ⟨_, rfl⟩; rw [← hρ12] at s12
  have s13 := zeroReg_spec (w := w) (15 : Fin 50) W ρ12 pos (by rw [hρ12, setR50_ne (by decide), hρ11, setR50_ne (by decide), hρ10, setR50_ne (by decide), h8_15])
  obtain ⟨ρ13, hρ13⟩ : ∃ x, x = setR ρ12 15 0 := ⟨_, rfl⟩; rw [← hρ13] at s13
  have s14 := zeroReg_spec (w := w) (14 : Fin 50) (ρ rP) ρ13 pos (by rw [hρ13, setR50_ne (by decide), hρ12, setR50_ne (by decide), hρ11, setR50_ne (by decide), hρ10, setR50_ne (by decide), h8_14])
  obtain ⟨ρ14, hρ14⟩ : ∃ x, x = setR ρ13 14 0 := ⟨_, rfl⟩; rw [← hρ14] at s14
  have s15 := zeroReg_spec (w := w) (13 : Fin 50) (ρ rQb) ρ14 pos (by rw [hρ14, setR50_ne (by decide), hρ13, setR50_ne (by decide), hρ12, setR50_ne (by decide), hρ11, setR50_ne (by decide), hρ10, setR50_ne (by decide), h8_13])
  obtain ⟨ρ15, hρ15⟩ : ∃ x, x = setR ρ14 13 0 := ⟨_, rfl⟩; rw [← hρ15] at s15
  have s16 := zeroReg_spec (w := w) (12 : Fin 50) (ρ rCb) ρ15 pos (by rw [hρ15, setR50_ne (by decide), hρ14, setR50_ne (by decide), hρ13, setR50_ne (by decide), hρ12, setR50_ne (by decide), hρ11, setR50_ne (by decide), hρ10, setR50_ne (by decide), h8_12])
  have hfin : setR ρ15 12 0 = ρ := by
    funext j
    by_cases hlt : j.val < 12
    · rw [setR50_ne (by omega), hρ15, setR50_ne (by omega), hρ14, setR50_ne (by omega), hρ13, setR50_ne (by omega),
          hρ12, setR50_ne (by omega), hρ11, setR50_ne (by omega), hρ10, setR50_ne (by omega)]; exact h8_lo j hlt
    · rw [hz j (by omega)]
      by_cases hge : 19 ≤ j.val
      · rw [setR50_ne (by omega), hρ15, setR50_ne (by omega), hρ14, setR50_ne (by omega), hρ13, setR50_ne (by omega),
            hρ12, setR50_ne (by omega), hρ11, setR50_ne (by omega), hρ10, setR50_ne (by omega)]; exact h8_z19 j hge
      · have hcases : j.val = 12 ∨ j.val = 13 ∨ j.val = 14 ∨ j.val = 15 ∨ j.val = 16 ∨ j.val = 17 ∨ j.val = 18 := by omega
        rcases hcases with h | h | h | h | h | h | h
        · have : j = 12 := Fin.ext h; subst this; rw [setR_same]
        · have : j = 13 := Fin.ext h; subst this; rw [setR50_ne (by decide), hρ15, setR_same]
        · have : j = 14 := Fin.ext h; subst this; rw [setR50_ne (by decide), hρ15, setR50_ne (by decide), hρ14, setR_same]
        · have : j = 15 := Fin.ext h; subst this; rw [setR50_ne (by decide), hρ15, setR50_ne (by decide), hρ14, setR50_ne (by decide), hρ13, setR_same]
        · have : j = 16 := Fin.ext h; subst this; rw [setR50_ne (by decide), hρ15, setR50_ne (by decide), hρ14, setR50_ne (by decide), hρ13, setR50_ne (by decide), hρ12, setR_same]
        · have : j = 17 := Fin.ext h; subst this; rw [setR50_ne (by decide), hρ15, setR50_ne (by decide), hρ14, setR50_ne (by decide), hρ13, setR50_ne (by decide), hρ12, setR50_ne (by decide), hρ11, setR_same]
        · have : j = 18 := Fin.ext h; subst this; rw [setR50_ne (by decide), hρ15, setR50_ne (by decide), hρ14, setR50_ne (by decide), hρ13, setR50_ne (by decide), hρ12, setR50_ne (by decide), hρ11, setR50_ne (by decide), hρ10, setR_same]
  rw [hfin] at s16
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6
    (runs_seq s7 (runs_seq s8 (runs_seq s9 (runs_seq s10 (runs_seq s11 (runs_seq s12
      (runs_seq s13 (runs_seq s14 (runs_seq s15 s16))))))))))))))
  simp only [List.nil_append, List.append_nil] at hseq
  rw [h1_Qb, h2_P, h3_W, h4_W1, h5_T, h6_P, h7_W1] at hseq
  unfold emitCfStepCfPart
  refine runs_mono ?_ hseq
  clear hseq s1 s2 s3 s4 s5 s6 s7 s8 s9 s9' s10 s11 s12 s13 s14 s15 s16
  exact cfStepCfPart_wrap_le m _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) hTm (by omega)

/-- Emit `shorHalfWitnessG Nb Kb Ab p out w (p + csOffSH w t)` on `Stmt 49` (`Tier 0 = 0..11`, `ZeroFrom 12`). -/
private def emitCfStepShPart (rNb rKb rAb rOut rW rW1 rT rP : Fin 50) : Stmt 49 :=
  .seq (addCopies rNb 12 23 1)
  (.seq (addCopies rKb 13 23 1)
  (.seq (addCopies rAb 14 23 1)
  (.seq (addCopies rP 15 23 1)
  (.seq (addCopies rOut 16 23 1)
  (.seq (addCopies rW 17 23 1)
  (.seq (addCopies rW1 18 23 1)
  (.seq (addCfOffSH49 rW1 rT rP)
  (.seq (shiftStmt 12 (emitShorHalfWitnessAt 0 1 2 3 4 5 6 7 (by decide) (by decide)))
  (.seq (zeroReg 19)
  (.seq (zeroReg 18)
  (.seq (zeroReg 17)
  (.seq (zeroReg 16)
  (.seq (zeroReg 15)
  (.seq (zeroReg 14)
  (.seq (zeroReg 13)
        (zeroReg 12))))))))))))))))

private theorem emitCfStepShPart_spec {m : Nat} {w : List OutSym}
    (rNb rKb rAb rOut rW rW1 rT rP : Fin 50)
    (hNb : rNb.val < 12) (hKb : rKb.val < 12) (hAb : rAb.val < 12) (hOut : rOut.val < 12)
    (hW : rW.val < 12) (hW1 : rW1.val < 12) (hT : rT.val < 12) (hP : rP.val < 12)
    (W T : Nat) (ρ : Regs 49) (pos : Nat) (hz : ZeroFrom 12 ρ)
    (hWeq : ρ rW = W) (hW1eq : ρ rW1 = W + 1) (hTeq : ρ rT = T) (hWpos : 1 ≤ W)
    (hNm : ρ rNb + (W + 1) ≤ m) (hKm : ρ rKb + (W + 1) ≤ m) (hAm : ρ rAb + (W + 1) ≤ m)
    (hOutm : ρ rOut < m) (hPm : ρ rP + cfStepSize W T ≤ m) (hTm : T ≤ m)
    (hNP : Out (ρ rNb) (W + 1) (ρ rP) (cfStepSize W T))
    (hKP : Out (ρ rKb) (W + 1) (ρ rP) (cfStepSize W T))
    (hAP : Out (ρ rAb) (W + 1) (ρ rP) (cfStepSize W T))
    (hOutP : ρ rOut < ρ rP ∨ ρ rP + cfStepSize W T ≤ ρ rOut) :
    Runs w (emitCfStepShPart rNb rKb rAb rOut rW rW1 rT rP) ρ pos ρ pos
      ((W + 1) * ((W + 1) * ((W + 1) * (172032 * m + 29488) + 201264 * m + 104354) + 161112 * m + 89894) +
       (W + 1) * (396 * (W + 1) + 840) + 50260 * m + 28600)
      (encodeQuantumGates (compile m (shorHalfWitnessG (ρ rNb) (ρ rKb) (ρ rAb) (ρ rP) (ρ rOut) W (ρ rP + csOffSH W T)))) := by
  have hcfs : cfStepSize W T = csOffSH W T + shorHalfSize W := rfl
  have hcs : csOffSH W T = (W + 1) + cfSize W T := rfl
  have s1 := addCopies_spec (w := w) rNb 12 23 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (by decide) 1 ρ pos (hz 23 (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 12 (ρ 12 + 1 * ρ rNb) := ⟨_, rfl⟩; rw [← hρ1] at s1
  have s2 := addCopies_spec (w := w) rKb 13 23 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (by decide) 1 ρ1 pos
    (by rw [hρ1, setR50_ne (by decide)]; exact hz 23 (by decide))
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 13 (ρ1 13 + 1 * ρ1 rKb) := ⟨_, rfl⟩; rw [← hρ2] at s2
  have s3 := addCopies_spec (w := w) rAb 14 23 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (by decide) 1 ρ2 pos
    (by rw [hρ2, setR50_ne (by decide), hρ1, setR50_ne (by decide)]; exact hz 23 (by decide))
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 14 (ρ2 14 + 1 * ρ2 rAb) := ⟨_, rfl⟩; rw [← hρ3] at s3
  have s4 := addCopies_spec (w := w) rP 15 23 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (by decide) 1 ρ3 pos
    (by rw [hρ3, setR50_ne (by decide), hρ2, setR50_ne (by decide), hρ1, setR50_ne (by decide)]; exact hz 23 (by decide))
  obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 15 (ρ3 15 + 1 * ρ3 rP) := ⟨_, rfl⟩; rw [← hρ4] at s4
  have s5 := addCopies_spec (w := w) rOut 16 23 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (by decide) 1 ρ4 pos
    (by rw [hρ4, setR50_ne (by decide), hρ3, setR50_ne (by decide), hρ2, setR50_ne (by decide), hρ1, setR50_ne (by decide)]; exact hz 23 (by decide))
  obtain ⟨ρ5, hρ5⟩ : ∃ x, x = setR ρ4 16 (ρ4 16 + 1 * ρ4 rOut) := ⟨_, rfl⟩; rw [← hρ5] at s5
  have s6 := addCopies_spec (w := w) rW 17 23 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (by decide) 1 ρ5 pos
    (by rw [hρ5, setR50_ne (by decide), hρ4, setR50_ne (by decide), hρ3, setR50_ne (by decide), hρ2, setR50_ne (by decide), hρ1, setR50_ne (by decide)]; exact hz 23 (by decide))
  obtain ⟨ρ6, hρ6⟩ : ∃ x, x = setR ρ5 17 (ρ5 17 + 1 * ρ5 rW) := ⟨_, rfl⟩; rw [← hρ6] at s6
  have s7 := addCopies_spec (w := w) rW1 18 23 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (by decide) 1 ρ6 pos
    (by rw [hρ6, setR50_ne (by decide), hρ5, setR50_ne (by decide), hρ4, setR50_ne (by decide), hρ3, setR50_ne (by decide), hρ2, setR50_ne (by decide), hρ1, setR50_ne (by decide)]; exact hz 23 (by decide))
  obtain ⟨ρ7, hρ7⟩ : ∃ x, x = setR ρ6 18 (ρ6 18 + 1 * ρ6 rW1) := ⟨_, rfl⟩; rw [← hρ7] at s7
  have h1_Kb : ρ1 rKb = ρ rKb := by rw [hρ1, setR50_ne (by omega)]
  have h2_Ab : ρ2 rAb = ρ rAb := by rw [hρ2, setR50_ne (by omega), hρ1, setR50_ne (by omega)]
  have h3_P : ρ3 rP = ρ rP := by rw [hρ3, setR50_ne (by omega), hρ2, setR50_ne (by omega), hρ1, setR50_ne (by omega)]
  have h4_Out : ρ4 rOut = ρ rOut := by rw [hρ4, setR50_ne (by omega), hρ3, setR50_ne (by omega), hρ2, setR50_ne (by omega), hρ1, setR50_ne (by omega)]
  have h5_W : ρ5 rW = W := by rw [hρ5, setR50_ne (by omega), hρ4, setR50_ne (by omega), hρ3, setR50_ne (by omega), hρ2, setR50_ne (by omega), hρ1, setR50_ne (by omega), hWeq]
  have h6_W1 : ρ6 rW1 = W + 1 := by rw [hρ6, setR50_ne (by omega), hρ5, setR50_ne (by omega), hρ4, setR50_ne (by omega), hρ3, setR50_ne (by omega), hρ2, setR50_ne (by omega), hρ1, setR50_ne (by omega), hW1eq]
  have h7_lo : ∀ i : Fin 50, i.val < 12 → ρ7 i = ρ i := fun i hi => by
    rw [hρ7, setR50_ne (by omega), hρ6, setR50_ne (by omega), hρ5, setR50_ne (by omega),
        hρ4, setR50_ne (by omega), hρ3, setR50_ne (by omega), hρ2, setR50_ne (by omega), hρ1, setR50_ne (by omega)]
  have h7_z19 : ZeroFrom 19 ρ7 := fun i hi => by
    rw [hρ7, setR50_ne (by omega), hρ6, setR50_ne (by omega), hρ5, setR50_ne (by omega),
        hρ4, setR50_ne (by omega), hρ3, setR50_ne (by omega), hρ2, setR50_ne (by omega), hρ1, setR50_ne (by omega)]
    exact hz i (by omega)
  have s8 := addCfOffSH49_spec (m := m) (w := w) rW1 rT rP hW1 hT hP W T ρ7 pos h7_z19
    (by rw [h7_lo rW1 hW1, hW1eq]) (by rw [h7_lo rT hT, hTeq])
    (by rw [h7_lo rP hP]; omega) hTm (by omega)
  rw [h7_lo rP hP] at s8
  obtain ⟨ρ8, hρ8⟩ : ∃ x, x = setR ρ7 19 (ρ rP + csOffSH W T) := ⟨_, rfl⟩; rw [← hρ8] at s8
  have h8_lo : ∀ i : Fin 50, i.val < 12 → ρ8 i = ρ i := fun i hi => by rw [hρ8, setR50_ne (by omega)]; exact h7_lo i hi
  have h8_z20 : ZeroFrom 20 ρ8 := fun i hi => by rw [hρ8, setR50_ne (by omega)]; exact h7_z19 i (by omega)
  have h8_12 : ρ8 12 = ρ rNb := by
    rw [hρ8, setR50_ne (by decide), hρ7, setR50_ne (by decide), hρ6, setR50_ne (by decide), hρ5, setR50_ne (by decide),
        hρ4, setR50_ne (by decide), hρ3, setR50_ne (by decide), hρ2, setR50_ne (by decide), hρ1, setR_same, hz 12 (by decide)]; omega
  have h8_13 : ρ8 13 = ρ rKb := by
    rw [hρ8, setR50_ne (by decide), hρ7, setR50_ne (by decide), hρ6, setR50_ne (by decide), hρ5, setR50_ne (by decide),
        hρ4, setR50_ne (by decide), hρ3, setR50_ne (by decide), hρ2, setR_same, h1_Kb, hρ1, setR50_ne (by decide), hz 13 (by decide)]; omega
  have h8_14 : ρ8 14 = ρ rAb := by
    rw [hρ8, setR50_ne (by decide), hρ7, setR50_ne (by decide), hρ6, setR50_ne (by decide), hρ5, setR50_ne (by decide),
        hρ4, setR50_ne (by decide), hρ3, setR_same, h2_Ab, hρ2, setR50_ne (by decide), hρ1, setR50_ne (by decide), hz 14 (by decide)]; omega
  have h8_15 : ρ8 15 = ρ rP := by
    rw [hρ8, setR50_ne (by decide), hρ7, setR50_ne (by decide), hρ6, setR50_ne (by decide), hρ5, setR50_ne (by decide),
        hρ4, setR_same, h3_P, hρ3, setR50_ne (by decide), hρ2, setR50_ne (by decide), hρ1, setR50_ne (by decide), hz 15 (by decide)]; omega
  have h8_16 : ρ8 16 = ρ rOut := by
    rw [hρ8, setR50_ne (by decide), hρ7, setR50_ne (by decide), hρ6, setR50_ne (by decide), hρ5, setR_same, h4_Out,
        hρ4, setR50_ne (by decide), hρ3, setR50_ne (by decide), hρ2, setR50_ne (by decide), hρ1, setR50_ne (by decide), hz 16 (by decide)]; omega
  have h8_17 : ρ8 17 = W := by
    rw [hρ8, setR50_ne (by decide), hρ7, setR50_ne (by decide), hρ6, setR_same, h5_W,
        hρ5, setR50_ne (by decide), hρ4, setR50_ne (by decide), hρ3, setR50_ne (by decide), hρ2, setR50_ne (by decide), hρ1, setR50_ne (by decide), hz 17 (by decide)]; omega
  have h8_18 : ρ8 18 = W + 1 := by
    rw [hρ8, setR50_ne (by decide), hρ7, setR_same, h6_W1, hρ6, setR50_ne (by decide), hρ5, setR50_ne (by decide),
        hρ4, setR50_ne (by decide), hρ3, setR50_ne (by decide), hρ2, setR50_ne (by decide), hρ1, setR50_ne (by decide), hz 18 (by decide)]; omega
  have h8_19 : ρ8 19 = ρ rP + csOffSH W T := by rw [hρ8, setR_same]
  let σ8 : Regs 37 := fun i => ρ8 (shiftReg 12 37 i)
  have hσ8_z : ZeroFrom 8 σ8 := fun i hi => h8_z20 (shiftReg 12 37 i) (by dsimp [shiftReg]; omega)
  have s9' := emitShorHalfWitnessAt_spec (m := m) (w := w) 0 1 2 3 4 5 6 7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    σ8 pos hσ8_z
    (by show ρ8 18 = ρ8 17 + 1; rw [h8_18, h8_17])
    (by show 1 ≤ ρ8 17; rw [h8_17]; exact hWpos)
    (by show ρ8 12 + (ρ8 17 + 1) ≤ m; rw [h8_12, h8_17]; exact hNm)
    (by show ρ8 13 + (ρ8 17 + 1) ≤ m; rw [h8_13, h8_17]; exact hKm)
    (by show ρ8 14 + (ρ8 17 + 1) ≤ m; rw [h8_14, h8_17]; exact hAm)
    (by show ρ8 15 + (ρ8 17 + 1) ≤ m; rw [h8_15, h8_17]; omega)
    (by show ρ8 16 < m; rw [h8_16]; exact hOutm)
    (by show ρ8 19 + shorHalfSize (ρ8 17) ≤ m; rw [h8_19, h8_17]; omega)
    (by show Out (ρ8 12) (ρ8 17 + 1) (ρ8 19) (shorHalfSize (ρ8 17)); rw [h8_12, h8_17, h8_19]; unfold Out at hNP ⊢; omega)
    (by show Out (ρ8 13) (ρ8 17 + 1) (ρ8 19) (shorHalfSize (ρ8 17)); rw [h8_13, h8_17, h8_19]; unfold Out at hKP ⊢; omega)
    (by show Out (ρ8 14) (ρ8 17 + 1) (ρ8 19) (shorHalfSize (ρ8 17)); rw [h8_14, h8_17, h8_19]; unfold Out at hAP ⊢; omega)
    (by show Out (ρ8 15) (ρ8 17 + 1) (ρ8 19) (shorHalfSize (ρ8 17)); rw [h8_15, h8_17, h8_19]; unfold Out; left; omega)
    (by show ρ8 16 < ρ8 19 ∨ ρ8 19 + shorHalfSize (ρ8 17) ≤ ρ8 16; rw [h8_16, h8_17, h8_19]; exact hOutP.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
  have hσ_eq : σ8 0 = ρ rNb ∧ σ8 1 = ρ rKb ∧ σ8 2 = ρ rAb ∧ σ8 3 = ρ rP ∧
      σ8 4 = ρ rOut ∧ σ8 5 = W ∧ σ8 7 = ρ rP + csOffSH W T :=
    ⟨h8_12, h8_13, h8_14, h8_15, h8_16, h8_17, h8_19⟩
  rw [hσ_eq.1, hσ_eq.2.1, hσ_eq.2.2.1, hσ_eq.2.2.2.1, hσ_eq.2.2.2.2.1, hσ_eq.2.2.2.2.2.1, hσ_eq.2.2.2.2.2.2] at s9'
  have s9 := runs_shiftStmt_self (d := 12) s9' ρ8 (fun _ => rfl)
  have s10 := zeroReg_spec (w := w) (19 : Fin 50) (ρ rP + csOffSH W T) ρ8 pos h8_19
  obtain ⟨ρ10, hρ10⟩ : ∃ x, x = setR ρ8 19 0 := ⟨_, rfl⟩; rw [← hρ10] at s10
  have s11 := zeroReg_spec (w := w) (18 : Fin 50) (W + 1) ρ10 pos (by rw [hρ10, setR50_ne (by decide), h8_18])
  obtain ⟨ρ11, hρ11⟩ : ∃ x, x = setR ρ10 18 0 := ⟨_, rfl⟩; rw [← hρ11] at s11
  have s12 := zeroReg_spec (w := w) (17 : Fin 50) W ρ11 pos (by rw [hρ11, setR50_ne (by decide), hρ10, setR50_ne (by decide), h8_17])
  obtain ⟨ρ12, hρ12⟩ : ∃ x, x = setR ρ11 17 0 := ⟨_, rfl⟩; rw [← hρ12] at s12
  have s13 := zeroReg_spec (w := w) (16 : Fin 50) (ρ rOut) ρ12 pos (by rw [hρ12, setR50_ne (by decide), hρ11, setR50_ne (by decide), hρ10, setR50_ne (by decide), h8_16])
  obtain ⟨ρ13, hρ13⟩ : ∃ x, x = setR ρ12 16 0 := ⟨_, rfl⟩; rw [← hρ13] at s13
  have s14 := zeroReg_spec (w := w) (15 : Fin 50) (ρ rP) ρ13 pos (by rw [hρ13, setR50_ne (by decide), hρ12, setR50_ne (by decide), hρ11, setR50_ne (by decide), hρ10, setR50_ne (by decide), h8_15])
  obtain ⟨ρ14, hρ14⟩ : ∃ x, x = setR ρ13 15 0 := ⟨_, rfl⟩; rw [← hρ14] at s14
  have s15 := zeroReg_spec (w := w) (14 : Fin 50) (ρ rAb) ρ14 pos (by rw [hρ14, setR50_ne (by decide), hρ13, setR50_ne (by decide), hρ12, setR50_ne (by decide), hρ11, setR50_ne (by decide), hρ10, setR50_ne (by decide), h8_14])
  obtain ⟨ρ15, hρ15⟩ : ∃ x, x = setR ρ14 14 0 := ⟨_, rfl⟩; rw [← hρ15] at s15
  have s16 := zeroReg_spec (w := w) (13 : Fin 50) (ρ rKb) ρ15 pos (by rw [hρ15, setR50_ne (by decide), hρ14, setR50_ne (by decide), hρ13, setR50_ne (by decide), hρ12, setR50_ne (by decide), hρ11, setR50_ne (by decide), hρ10, setR50_ne (by decide), h8_13])
  obtain ⟨ρ16, hρ16⟩ : ∃ x, x = setR ρ15 13 0 := ⟨_, rfl⟩; rw [← hρ16] at s16
  have s17 := zeroReg_spec (w := w) (12 : Fin 50) (ρ rNb) ρ16 pos (by rw [hρ16, setR50_ne (by decide), hρ15, setR50_ne (by decide), hρ14, setR50_ne (by decide), hρ13, setR50_ne (by decide), hρ12, setR50_ne (by decide), hρ11, setR50_ne (by decide), hρ10, setR50_ne (by decide), h8_12])
  have hfin : setR ρ16 12 0 = ρ := by
    funext j
    by_cases hlt : j.val < 12
    · rw [setR50_ne (by omega), hρ16, setR50_ne (by omega), hρ15, setR50_ne (by omega), hρ14, setR50_ne (by omega),
          hρ13, setR50_ne (by omega), hρ12, setR50_ne (by omega), hρ11, setR50_ne (by omega), hρ10, setR50_ne (by omega)]
      exact h8_lo j hlt
    · rw [hz j (by omega)]
      by_cases hge : 20 ≤ j.val
      · rw [setR50_ne (by omega), hρ16, setR50_ne (by omega), hρ15, setR50_ne (by omega), hρ14, setR50_ne (by omega),
            hρ13, setR50_ne (by omega), hρ12, setR50_ne (by omega), hρ11, setR50_ne (by omega), hρ10, setR50_ne (by omega)]
        exact h8_z20 j hge
      · have hcases : j.val = 12 ∨ j.val = 13 ∨ j.val = 14 ∨ j.val = 15 ∨ j.val = 16 ∨ j.val = 17 ∨ j.val = 18 ∨ j.val = 19 := by omega
        rcases hcases with h | h | h | h | h | h | h | h
        · have : j = 12 := Fin.ext h; subst this; rw [setR_same]
        · have : j = 13 := Fin.ext h; subst this; rw [setR50_ne (by decide), hρ16, setR_same]
        · have : j = 14 := Fin.ext h; subst this; rw [setR50_ne (by decide), hρ16, setR50_ne (by decide), hρ15, setR_same]
        · have : j = 15 := Fin.ext h; subst this; rw [setR50_ne (by decide), hρ16, setR50_ne (by decide), hρ15, setR50_ne (by decide), hρ14, setR_same]
        · have : j = 16 := Fin.ext h; subst this; rw [setR50_ne (by decide), hρ16, setR50_ne (by decide), hρ15, setR50_ne (by decide), hρ14, setR50_ne (by decide), hρ13, setR_same]
        · have : j = 17 := Fin.ext h; subst this; rw [setR50_ne (by decide), hρ16, setR50_ne (by decide), hρ15, setR50_ne (by decide), hρ14, setR50_ne (by decide), hρ13, setR50_ne (by decide), hρ12, setR_same]
        · have : j = 18 := Fin.ext h; subst this; rw [setR50_ne (by decide), hρ16, setR50_ne (by decide), hρ15, setR50_ne (by decide), hρ14, setR50_ne (by decide), hρ13, setR50_ne (by decide), hρ12, setR50_ne (by decide), hρ11, setR_same]
        · have : j = 19 := Fin.ext h; subst this; rw [setR50_ne (by decide), hρ16, setR50_ne (by decide), hρ15, setR50_ne (by decide), hρ14, setR50_ne (by decide), hρ13, setR50_ne (by decide), hρ12, setR50_ne (by decide), hρ11, setR50_ne (by decide), hρ10, setR_same]
  rw [hfin] at s17
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6
    (runs_seq s7 (runs_seq s8 (runs_seq s9 (runs_seq s10 (runs_seq s11 (runs_seq s12
      (runs_seq s13 (runs_seq s14 (runs_seq s15 (runs_seq s16 s17)))))))))))))))
  simp only [List.nil_append, List.append_nil] at hseq
  rw [h1_Kb, h2_Ab, h3_P, h4_Out, h5_W, h6_W1] at hseq
  unfold emitCfStepShPart
  refine runs_mono ?_ hseq
  clear hseq s1 s2 s3 s4 s5 s6 s7 s8 s9 s9' s10 s11 s12 s13 s14 s15 s16 s17
  exact cfStepShPart_wrap_le m _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

private theorem cfStep_cost_le (W T m : Nat) :
    (T * ((W + 1) * ((W + 1) * (24384 * m + 4206) + 32200 * m + 16300) +
      28000 * m + 18160) + (W + 1) * (1604 * m + 504) + 3700 * m + 2350) +
    (((W + 1) * ((W + 1) * ((W + 1) * (172032 * m + 29488) + 201264 * m + 104354) + 161112 * m + 89894) +
      (W + 1) * (396 * (W + 1) + 840) + 50260 * m + 28600) +
     (T * ((W + 1) * ((W + 1) * (24384 * m + 4206) + 32200 * m + 16300) +
      28000 * m + 18160) + (W + 1) * (1604 * m + 504) + 3700 * m + 2350)) ≤
    T * ((W + 1) * ((W + 1) * (48768 * m + 8412) + 64400 * m + 32600) + 56000 * m + 36320) +
    (W + 1) * ((W + 1) * ((W + 1) * (172032 * m + 29488) + 201264 * m + 104750) + 164320 * m + 91742) +
    58000 * m + 34000 := by
  set k := W + 1
  have hT : T * (k * (k * (24384 * m + 4206) + 32200 * m + 16300) + 28000 * m + 18160) +
      T * (k * (k * (24384 * m + 4206) + 32200 * m + 16300) + 28000 * m + 18160) =
      T * (k * (k * (48768 * m + 8412) + 64400 * m + 32600) + 56000 * m + 36320) := by
    rw [← Nat.mul_add]; apply congrArg (T * ·)
    have h1 : k * (k * (24384 * m + 4206) + 32200 * m + 16300) +
        k * (k * (24384 * m + 4206) + 32200 * m + 16300) =
        k * (k * (48768 * m + 8412) + 64400 * m + 32600) := by
      rw [← Nat.mul_add]; apply congrArg (k * ·)
      have h0 : k * (24384 * m + 4206) + k * (24384 * m + 4206) = k * (48768 * m + 8412) := by
        rw [← Nat.mul_add]; apply congrArg (k * ·); omega
      have : ∀ A B : Nat, A + A = B → A + 32200 * m + 16300 + (A + 32200 * m + 16300) = B + 64400 * m + 32600 := by
        intros; omega
      exact this _ _ h0
    have : ∀ A B : Nat, A + A = B → A + 28000 * m + 18160 + (A + 28000 * m + 18160) = B + 56000 * m + 36320 := by
      intros; omega
    exact this _ _ h1
  have hK : k * (k * (k * (172032 * m + 29488) + 201264 * m + 104354) + 161112 * m + 89894) +
      k * (396 * k + 840) + k * (1604 * m + 504) + k * (1604 * m + 504) =
      k * (k * (k * (172032 * m + 29488) + 201264 * m + 104750) + 164320 * m + 91742) := by
    rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add]; apply congrArg (k * ·)
    have h2 : k * (k * (172032 * m + 29488) + 201264 * m + 104354) + 396 * k =
        k * (k * (172032 * m + 29488) + 201264 * m + 104750) := by
      rw [Nat.mul_comm 396 k, ← Nat.mul_add]
    have : ∀ A B C : Nat, A + C = B →
        A + 161112 * m + 89894 + (C + 840) + (1604 * m + 504) + (1604 * m + 504) =
        B + 164320 * m + 91742 := by clear hT h2; intros; omega
    exact this _ _ (396 * k) h2
  have hfin : ∀ A B C D E F G : Nat, A + A = B → C + D + E + E = F →
      (A + E + 3700 * m + 2350) + ((C + D + 50260 * m + 28600) + (A + E + 3700 * m + 2350)) ≤
      B + F + 58000 * m + 34000 := by intros; omega
  exact hfin _ _ _ _ _ _ 0 hT hK

/-- State-preserving `cfStepWitnessG` emitter (`Stmt 49`, Tier 0 = `0..11`, `ZeroFrom 12`).
    Also emits `(cfStepWitnessG ...).reverse` since `cfStepWitnessG_reverse` is a palindrome. -/
def emitCfStepWitnessAt (rNb rKb rAb rCb rQb rOut rW rW1 rT rP : Fin 50) : Stmt 49 :=
  .seq (emitCfStepCfPart rCb rQb rW rW1 rT rP false)
  (.seq (emitCfStepShPart rNb rKb rAb rOut rW rW1 rT rP)
        (emitCfStepCfPart rCb rQb rW rW1 rT rP true))

theorem emitCfStepWitnessAt_spec {m : Nat} {w : List OutSym}
    (rNb rKb rAb rCb rQb rOut rW rW1 rT rP : Fin 50)
    (hNb : rNb.val < 12) (hKb : rKb.val < 12) (hAb : rAb.val < 12)
    (hCb : rCb.val < 12) (hQb : rQb.val < 12) (hOut : rOut.val < 12)
    (hW : rW.val < 12) (hW1 : rW1.val < 12) (hT : rT.val < 12) (hP : rP.val < 12)
    (ρ : Regs 49) (pos : Nat) (hz : ZeroFrom 12 ρ)
    (hW1eq : ρ rW1 = ρ rW + 1) (hWpos : 1 ≤ ρ rW)
    (hNm : ρ rNb + (ρ rW + 1) ≤ m) (hKm : ρ rKb + (ρ rW + 1) ≤ m) (hAm : ρ rAb + (ρ rW + 1) ≤ m)
    (hCm : ρ rCb + (ρ rW + 1) ≤ m) (hQm : ρ rQb + (ρ rW + 1) ≤ m)
    (hOutm : ρ rOut < m) (hPm : ρ rP + cfStepSize (ρ rW) (ρ rT) ≤ m) (hTm : ρ rT ≤ m)
    (hNP : Out (ρ rNb) (ρ rW + 1) (ρ rP) (cfStepSize (ρ rW) (ρ rT)))
    (hKP : Out (ρ rKb) (ρ rW + 1) (ρ rP) (cfStepSize (ρ rW) (ρ rT)))
    (hAP : Out (ρ rAb) (ρ rW + 1) (ρ rP) (cfStepSize (ρ rW) (ρ rT)))
    (hCP : Out (ρ rCb) (ρ rW + 1) (ρ rP) (cfStepSize (ρ rW) (ρ rT)))
    (hQP : Out (ρ rQb) (ρ rW + 1) (ρ rP) (cfStepSize (ρ rW) (ρ rT)))
    (hOutP : ρ rOut < ρ rP ∨ ρ rP + cfStepSize (ρ rW) (ρ rT) ≤ ρ rOut) :
    Runs w (emitCfStepWitnessAt rNb rKb rAb rCb rQb rOut rW rW1 rT rP) ρ pos ρ pos
      (ρ rT * ((ρ rW + 1) * ((ρ rW + 1) * (48768 * m + 8412) + 64400 * m + 32600) + 56000 * m + 36320) +
       (ρ rW + 1) * ((ρ rW + 1) * ((ρ rW + 1) * (172032 * m + 29488) + 201264 * m + 104750) + 164320 * m + 91742) +
       58000 * m + 34000)
      (encodeQuantumGates (compile m
        (cfStepWitnessG (ρ rNb) (ρ rKb) (ρ rAb) (ρ rCb) (ρ rQb) (ρ rOut) (ρ rW) (ρ rT) (ρ rP)))) := by
  generalize hWeq : ρ rW = W
  generalize hTeq : ρ rT = T
  rw [hWeq] at hW1eq hWpos hNm hKm hAm hCm hQm hPm hNP hKP hAP hCP hQP hOutP
  rw [hTeq] at hPm hTm hNP hKP hAP hCP hQP hOutP
  have s1 := emitCfStepCfPart_spec (m := m) (w := w) rCb rQb rW rW1 rT rP false
    hCb hQb hW hW1 hT hP W T ρ pos hz hWeq hW1eq hTeq hCm hQm hPm hTm hCP hQP
  have s2 := emitCfStepShPart_spec (m := m) (w := w) rNb rKb rAb rOut rW rW1 rT rP
    hNb hKb hAb hOut hW hW1 hT hP W T ρ pos hz hWeq hW1eq hTeq hWpos hNm hKm hAm hOutm hPm hTm hNP hKP hAP hOutP
  have s3 := emitCfStepCfPart_spec (m := m) (w := w) rCb rQb rW rW1 rT rP true
    hCb hQb hW hW1 hT hP W T ρ pos hz hWeq hW1eq hTeq hCm hQm hPm hTm hCP hQP
  simp only [Bool.false_eq_true, ↓reduceIte] at s1
  simp only [↓reduceIte] at s3
  have hseq := runs_seq s1 (runs_seq s2 s3)
  have hout :
      encodeQuantumGates (compile m (cfDenomCleanG (ρ rCb) (ρ rQb) (ρ rP) W T (ρ rP + (W + 1)))) ++
      (encodeQuantumGates (compile m (shorHalfWitnessG (ρ rNb) (ρ rKb) (ρ rAb) (ρ rP) (ρ rOut) W (ρ rP + csOffSH W T))) ++
       encodeQuantumGates (compile m (cfDenomCleanG (ρ rCb) (ρ rQb) (ρ rP) W T (ρ rP + (W + 1))).reverse)) =
      encodeQuantumGates (compile m (cfStepWitnessG (ρ rNb) (ρ rKb) (ρ rAb) (ρ rCb) (ρ rQb) (ρ rOut) W T (ρ rP))) := by
    unfold cfStepWitnessG csOffR csOffCF
    simp only [Nat.add_zero, encodeQuantumGates_compile_append, List.append_assoc]
  rw [hout] at hseq
  unfold emitCfStepWitnessAt
  exact runs_mono (cfStep_cost_le W T m) hseq

/-! ## 3. State-preserving `cfSweepWitnessG` emitter (`Stmt 61`, Tier 0 = `0..10`, `ZeroFrom 11`) -/

private theorem setR62_ne {ρ : Regs 61} {a b : Fin 62} {v : Nat}
    (h : a.val ≠ b.val) : setR ρ a v b = ρ b :=
  setR_other ρ v (fun heq => h (congrArg Fin.val heq.symm))

/-- Closed-form per-step cost bound of emitCfStepWitnessAt. -/
def cfStepCost (W T m : Nat) : Nat :=
  T * ((W + 1) * ((W + 1) * (48768 * m + 8412) + 64400 * m + 32600) + 56000 * m + 36320) +
  (W + 1) * ((W + 1) * ((W + 1) * (172032 * m + 29488) + 201264 * m + 104750) + 164320 * m + 91742) +
  58000 * m + 34000

private theorem cfStepCost_mono (W t T m : Nat) (h : t ≤ T) :
    cfStepCost W t m ≤ cfStepCost W T m := by
  unfold cfStepCost
  have h1 := Nat.mul_le_mul_right ((W + 1) * ((W + 1) * (48768 * m + 8412) + 64400 * m + 32600) + 56000 * m + 36320) h
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right h1 _) _) _

private def cfSweepSeg (Nb Kb Ab Cb Qb w T p : Nat) : Nat → Nat → List AG
  | _, 0 => []
  | t, k + 1 => cfStepWitnessG Nb Kb Ab Cb Qb (p + t) w t (p + T) ++
      cfSweepSeg Nb Kb Ab Cb Qb w T p (t + 1) k

private theorem cfSweepSeg_succ_right (Nb Kb Ab Cb Qb w T p : Nat) :
    ∀ k t, cfSweepSeg Nb Kb Ab Cb Qb w T p t (k + 1) =
      cfSweepSeg Nb Kb Ab Cb Qb w T p t k ++ cfStepWitnessG Nb Kb Ab Cb Qb (p + (t + k)) w (t + k) (p + T)
  | 0, t => by simp [cfSweepSeg]
  | k + 1, t => by
    change cfStepWitnessG Nb Kb Ab Cb Qb (p + t) w t (p + T) ++
        cfSweepSeg Nb Kb Ab Cb Qb w T p (t + 1) (k + 1) =
      (cfStepWitnessG Nb Kb Ab Cb Qb (p + t) w t (p + T) ++
        cfSweepSeg Nb Kb Ab Cb Qb w T p (t + 1) k) ++
        cfStepWitnessG Nb Kb Ab Cb Qb (p + (t + (k + 1))) w (t + (k + 1)) (p + T)
    rw [cfSweepSeg_succ_right Nb Kb Ab Cb Qb w T p k (t + 1), List.append_assoc]
    have h1 : t + 1 + k = t + (k + 1) := by omega
    rw [h1]

private theorem cfSweepSeg_zero_eq (Nb Kb Ab Cb Qb w T p : Nat) :
    ∀ k, cfSweepSeg Nb Kb Ab Cb Qb w T p 0 k = cfSweepFwd Nb Kb Ab Cb Qb w T p k
  | 0 => rfl
  | k + 1 => by
    rw [cfSweepSeg_succ_right, cfSweepSeg_zero_eq Nb Kb Ab Cb Qb w T p k, Nat.zero_add]
    rfl

/-- Forward sweep loop on Stmt 61: iterates t .. t + k - 1 with 11 = k, 17 = p + t, 20 = t. -/
private def emitCfSweepFwdLoop : Stmt 61 :=
  .whileNZ 11
    (.seq (shiftStmt 12 (emitCfStepWitnessAt 0 1 2 3 4 5 6 7 8 9))
    (.seq (.inc 17)
    (.seq (.inc 20)
          (.dec 11))))

private theorem emitCfSweepFwdLoop_spec {m : Nat} {w : List OutSym}
    (Nb Kb Ab Cb Qb W T p : Nat) (hWpos : 1 ≤ W)
    (hNm : Nb + (W + 1) ≤ m) (hKm : Kb + (W + 1) ≤ m) (hAm : Ab + (W + 1) ≤ m)
    (hCm : Cb + (W + 1) ≤ m) (hQm : Qb + (W + 1) ≤ m)
    (hPm : p + cfSweepSize W T ≤ m) (hTm : T ≤ m)
    (hNP : Out Nb (W + 1) p (cfSweepSize W T))
    (hKP : Out Kb (W + 1) p (cfSweepSize W T))
    (hAP : Out Ab (W + 1) p (cfSweepSize W T))
    (hCP : Out Cb (W + 1) p (cfSweepSize W T))
    (hQP : Out Qb (W + 1) p (cfSweepSize W T)) :
    ∀ (k t : Nat) (ρ : Regs 61) (pos : Nat),
      t + k ≤ T → ZeroFrom 22 ρ →
      ρ 11 = k → ρ 12 = Nb → ρ 13 = Kb → ρ 14 = Ab → ρ 15 = Cb → ρ 16 = Qb →
      ρ 17 = p + t → ρ 18 = W → ρ 19 = W + 1 → ρ 20 = t → ρ 21 = p + T →
      Runs w emitCfSweepFwdLoop ρ pos
        (setR (setR (setR ρ 11 0) 17 (p + (t + k))) 20 (t + k)) pos
        (k * (cfStepCost W T m + 10) + 2)
        (encodeQuantumGates (compile m (cfSweepSeg Nb Kb Ab Cb Qb W T p t k)))
  | 0, t, ρ, pos, _, _, h11, _, _, _, _, _, h17, _, _, h20, _ => by
    have hEq : setR (setR (setR ρ 11 0) 17 (p + (t + 0))) 20 (t + 0) = ρ := by
      funext j
      by_cases h20j : j = 20
      · subst h20j; rw [setR_same, Nat.add_zero, h20]
      rw [setR_other _ _ h20j]
      by_cases h17j : j = 17
      · subst h17j; rw [setR_same, Nat.add_zero, h17]
      rw [setR_other _ _ h17j]
      by_cases h11j : j = 11
      · subst h11j; rw [setR_same, h11]
      rw [setR_other _ _ h11j]
    rw [hEq]
    exact ⟨2, by omega, Exec.whileZ h11⟩
  | k + 1, t, ρ, pos, htk, hz22, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21 => by
    have hsws : cfSweepSize W T = T + (T + cfStepSize W T) := rfl
    have hmono := cfStepSize_mono W t T (by omega)
    let σ : Regs 49 := fun i => ρ (shiftReg 12 49 i)
    have hσz : ZeroFrom 12 σ := fun i hi => hz22 (shiftReg 12 49 i) (by dsimp [shiftReg]; omega)
    have s1' := emitCfStepWitnessAt_spec (m := m) (w := w) 0 1 2 3 4 5 6 7 8 9
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      σ pos hσz
      (by show ρ 19 = ρ 18 + 1; rw [h19, h18])
      (by show 1 ≤ ρ 18; rw [h18]; exact hWpos)
      (by show ρ 12 + (ρ 18 + 1) ≤ m; rw [h12, h18]; exact hNm)
      (by show ρ 13 + (ρ 18 + 1) ≤ m; rw [h13, h18]; exact hKm)
      (by show ρ 14 + (ρ 18 + 1) ≤ m; rw [h14, h18]; exact hAm)
      (by show ρ 15 + (ρ 18 + 1) ≤ m; rw [h15, h18]; exact hCm)
      (by show ρ 16 + (ρ 18 + 1) ≤ m; rw [h16, h18]; exact hQm)
      (by show ρ 17 < m; rw [h17]; omega)
      (by show ρ 21 + cfStepSize (ρ 18) (ρ 20) ≤ m; rw [h21, h18, h20]; omega)
      (by show ρ 20 ≤ m; rw [h20]; omega)
      (by show Out (ρ 12) (ρ 18 + 1) (ρ 21) (cfStepSize (ρ 18) (ρ 20)); rw [h12, h18, h21, h20]; unfold Out at hNP ⊢; omega)
      (by show Out (ρ 13) (ρ 18 + 1) (ρ 21) (cfStepSize (ρ 18) (ρ 20)); rw [h13, h18, h21, h20]; unfold Out at hKP ⊢; omega)
      (by show Out (ρ 14) (ρ 18 + 1) (ρ 21) (cfStepSize (ρ 18) (ρ 20)); rw [h14, h18, h21, h20]; unfold Out at hAP ⊢; omega)
      (by show Out (ρ 15) (ρ 18 + 1) (ρ 21) (cfStepSize (ρ 18) (ρ 20)); rw [h15, h18, h21, h20]; unfold Out at hCP ⊢; omega)
      (by show Out (ρ 16) (ρ 18 + 1) (ρ 21) (cfStepSize (ρ 18) (ρ 20)); rw [h16, h18, h21, h20]; unfold Out at hQP ⊢; omega)
      (by show ρ 17 < ρ 21 ∨ ρ 21 + cfStepSize (ρ 18) (ρ 20) ≤ ρ 17; rw [h17, h21]; exact Or.inl (by omega))
    have hσ_eq : σ 0 = Nb ∧ σ 1 = Kb ∧ σ 2 = Ab ∧ σ 3 = Cb ∧ σ 4 = Qb ∧
        σ 5 = p + t ∧ σ 6 = W ∧ σ 8 = t ∧ σ 9 = p + T :=
      ⟨h12, h13, h14, h15, h16, h17, h18, h20, h21⟩
    rw [hσ_eq.1, hσ_eq.2.1, hσ_eq.2.2.1, hσ_eq.2.2.2.1, hσ_eq.2.2.2.2.1,
        hσ_eq.2.2.2.2.2.1, hσ_eq.2.2.2.2.2.2.1, hσ_eq.2.2.2.2.2.2.2.1, hσ_eq.2.2.2.2.2.2.2.2] at s1'
    have s1 := runs_mono (cfStepCost_mono W t T m (by omega)) (runs_shiftStmt_self (d := 12) s1' ρ (fun _ => rfl))
    have s2 : Runs w (.inc (17 : Fin 62)) ρ pos (setR ρ 17 (ρ 17 + 1)) pos 1 [] := ⟨1, Nat.le_refl _, Exec.inc 17 ρ pos⟩
    obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ 17 (ρ 17 + 1) := ⟨_, rfl⟩; rw [← hρ2] at s2
    have s3 : Runs w (.inc (20 : Fin 62)) ρ2 pos (setR ρ2 20 (ρ2 20 + 1)) pos 1 [] := ⟨1, Nat.le_refl _, Exec.inc 20 ρ2 pos⟩
    obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 20 (ρ2 20 + 1) := ⟨_, rfl⟩; rw [← hρ3] at s3
    have s4 : Runs w (.dec (11 : Fin 62)) ρ3 pos (setR ρ3 11 (ρ3 11 - 1)) pos 2 [] := ⟨2, Nat.le_refl _, Exec.dec 11 ρ3 pos⟩
    obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 11 (ρ3 11 - 1) := ⟨_, rfl⟩; rw [← hρ4] at s4
    have hbody := runs_seq s1 (runs_seq s2 (runs_seq s3 s4))
    simp only [List.append_nil] at hbody
    have hrec := emitCfSweepFwdLoop_spec (w := w) Nb Kb Ab Cb Qb W T p hWpos hNm hKm hAm hCm hQm hPm hTm hNP hKP hAP hCP hQP
      k (t + 1) ρ4 pos (by omega)
      (fun i hi => by rw [hρ4, setR62_ne (by omega), hρ3, setR62_ne (by omega), hρ2, setR62_ne (by omega)]; exact hz22 i hi)
      (by rw [hρ4, setR_same, hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), h11]; omega)
      (by rw [hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), h12])
      (by rw [hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), h13])
      (by rw [hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), h14])
      (by rw [hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), h15])
      (by rw [hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), h16])
      (by rw [hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR_same, h17]; omega)
      (by rw [hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), h18])
      (by rw [hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), h19])
      (by rw [hρ4, setR62_ne (by decide), hρ3, setR_same, hρ2, setR62_ne (by decide), h20])
      (by rw [hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), h21])
    have hfin : setR (setR (setR ρ4 11 0) 17 (p + (t + 1 + k))) 20 (t + 1 + k) =
        setR (setR (setR ρ 11 0) 17 (p + (t + (k + 1)))) 20 (t + (k + 1)) := by
      have ht : t + 1 + k = t + (k + 1) := by omega
      rw [ht]; funext j
      by_cases h20j : j = 20
      · subst h20j; rw [setR_same, setR_same]
      rw [setR_other _ _ h20j, setR_other _ _ h20j]
      by_cases h17j : j = 17
      · subst h17j; rw [setR_same, setR_same]
      rw [setR_other _ _ h17j, setR_other _ _ h17j]
      by_cases h11j : j = 11
      · subst h11j; rw [setR_same, setR_same]
      rw [setR_other _ _ h11j, setR_other _ _ h11j, hρ4, setR_other _ _ h11j, hρ3, setR_other _ _ h20j, hρ2, setR_other _ _ h17j]
    rw [hfin] at hrec
    rcases hbody with ⟨c1, hc1, e1⟩; rcases hrec with ⟨c2, hc2, e2⟩
    have hout : encodeQuantumGates (compile m (cfStepWitnessG Nb Kb Ab Cb Qb (p + t) W t (p + T))) ++
        encodeQuantumGates (compile m (cfSweepSeg Nb Kb Ab Cb Qb W T p (t + 1) k)) =
        encodeQuantumGates (compile m (cfSweepSeg Nb Kb Ab Cb Qb W T p t (k + 1))) := by
      change _ = encodeQuantumGates (compile m
        (cfStepWitnessG Nb Kb Ab Cb Qb (p + t) W t (p + T) ++
         cfSweepSeg Nb Kb Ab Cb Qb W T p (t + 1) k))
      rw [encodeQuantumGates_compile_append]
    refine ⟨c1 + c2 + 4, ?_, ?_⟩
    · rw [Nat.add_mul, Nat.one_mul]; omega
    · rw [← hout]; exact Exec.whileS (by omega) e1 e2

/-- Reverse sweep loop on Stmt 61: iterates k - 1 down to 0 with 11 = k, 17 = p + k, 20 = k. -/
private def emitCfSweepRevLoop : Stmt 61 :=
  .whileNZ 11
    (.seq (.dec 11)
    (.seq (.dec 17)
    (.seq (.dec 20)
          (shiftStmt 12 (emitCfStepWitnessAt 0 1 2 3 4 5 6 7 8 9)))))

private theorem emitCfSweepRevLoop_spec {m : Nat} {w : List OutSym}
    (Nb Kb Ab Cb Qb W T p : Nat) (hWpos : 1 ≤ W)
    (hNm : Nb + (W + 1) ≤ m) (hKm : Kb + (W + 1) ≤ m) (hAm : Ab + (W + 1) ≤ m)
    (hCm : Cb + (W + 1) ≤ m) (hQm : Qb + (W + 1) ≤ m)
    (hPm : p + cfSweepSize W T ≤ m) (hTm : T ≤ m)
    (hNP : Out Nb (W + 1) p (cfSweepSize W T))
    (hKP : Out Kb (W + 1) p (cfSweepSize W T))
    (hAP : Out Ab (W + 1) p (cfSweepSize W T))
    (hCP : Out Cb (W + 1) p (cfSweepSize W T))
    (hQP : Out Qb (W + 1) p (cfSweepSize W T)) :
    ∀ (k : Nat) (ρ : Regs 61) (pos : Nat),
      k ≤ T → ZeroFrom 22 ρ →
      ρ 11 = k → ρ 12 = Nb → ρ 13 = Kb → ρ 14 = Ab → ρ 15 = Cb → ρ 16 = Qb →
      ρ 17 = p + k → ρ 18 = W → ρ 19 = W + 1 → ρ 20 = k → ρ 21 = p + T →
      Runs w emitCfSweepRevLoop ρ pos
        (setR (setR (setR ρ 11 0) 17 p) 20 0) pos
        (k * (cfStepCost W T m + 10) + 2)
        (encodeQuantumGates (compile m (cfSweepFwd Nb Kb Ab Cb Qb W T p k).reverse))
  | 0, ρ, pos, _, _, h11, _, _, _, _, _, h17, _, _, h20, _ => by
    have hEq : setR (setR (setR ρ 11 0) 17 p) 20 0 = ρ := by
      funext j
      by_cases h20j : j = 20
      · subst h20j; rw [setR_same, h20]
      rw [setR_other _ _ h20j]
      by_cases h17j : j = 17
      · subst h17j; rw [setR_same, h17, Nat.add_zero]
      rw [setR_other _ _ h17j]
      by_cases h11j : j = 11
      · subst h11j; rw [setR_same, h11]
      rw [setR_other _ _ h11j]
    rw [hEq]
    exact ⟨2, by omega, Exec.whileZ h11⟩
  | k + 1, ρ, pos, hkT, hz22, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21 => by
    have hsws : cfSweepSize W T = T + (T + cfStepSize W T) := rfl
    have hmono := cfStepSize_mono W k T (by omega)
    have s1 : Runs w (.dec (11 : Fin 62)) ρ pos (setR ρ 11 (ρ 11 - 1)) pos 2 [] := ⟨2, Nat.le_refl _, Exec.dec 11 ρ pos⟩
    obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 11 (ρ 11 - 1) := ⟨_, rfl⟩; rw [← hρ1] at s1
    have s2 : Runs w (.dec (17 : Fin 62)) ρ1 pos (setR ρ1 17 (ρ1 17 - 1)) pos 2 [] := ⟨2, Nat.le_refl _, Exec.dec 17 ρ1 pos⟩
    obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 17 (ρ1 17 - 1) := ⟨_, rfl⟩; rw [← hρ2] at s2
    have s3 : Runs w (.dec (20 : Fin 62)) ρ2 pos (setR ρ2 20 (ρ2 20 - 1)) pos 2 [] := ⟨2, Nat.le_refl _, Exec.dec 20 ρ2 pos⟩
    obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 20 (ρ2 20 - 1) := ⟨_, rfl⟩; rw [← hρ3] at s3
    have h3_11 : ρ3 11 = k := by rw [hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR_same, h11]; omega
    have h3_12 : ρ3 12 = Nb := by rw [hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide), h12]
    have h3_13 : ρ3 13 = Kb := by rw [hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide), h13]
    have h3_14 : ρ3 14 = Ab := by rw [hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide), h14]
    have h3_15 : ρ3 15 = Cb := by rw [hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide), h15]
    have h3_16 : ρ3 16 = Qb := by rw [hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide), h16]
    have h3_17 : ρ3 17 = p + k := by rw [hρ3, setR62_ne (by decide), hρ2, setR_same, hρ1, setR62_ne (by decide), h17]; omega
    have h3_18 : ρ3 18 = W := by rw [hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide), h18]
    have h3_19 : ρ3 19 = W + 1 := by rw [hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide), h19]
    have h3_20 : ρ3 20 = k := by rw [hρ3, setR_same, hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide), h20]; omega
    have h3_21 : ρ3 21 = p + T := by rw [hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide), h21]
    have h3_z22 : ZeroFrom 22 ρ3 := fun i hi => by
      rw [hρ3, setR62_ne (by omega), hρ2, setR62_ne (by omega), hρ1, setR62_ne (by omega)]; exact hz22 i hi
    let σ : Regs 49 := fun i => ρ3 (shiftReg 12 49 i)
    have hσz : ZeroFrom 12 σ := fun i hi => h3_z22 (shiftReg 12 49 i) (by dsimp [shiftReg]; omega)
    have s4' := emitCfStepWitnessAt_spec (m := m) (w := w) 0 1 2 3 4 5 6 7 8 9
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      σ pos hσz
      (by show ρ3 19 = ρ3 18 + 1; rw [h3_19, h3_18])
      (by show 1 ≤ ρ3 18; rw [h3_18]; exact hWpos)
      (by show ρ3 12 + (ρ3 18 + 1) ≤ m; rw [h3_12, h3_18]; exact hNm)
      (by show ρ3 13 + (ρ3 18 + 1) ≤ m; rw [h3_13, h3_18]; exact hKm)
      (by show ρ3 14 + (ρ3 18 + 1) ≤ m; rw [h3_14, h3_18]; exact hAm)
      (by show ρ3 15 + (ρ3 18 + 1) ≤ m; rw [h3_15, h3_18]; exact hCm)
      (by show ρ3 16 + (ρ3 18 + 1) ≤ m; rw [h3_16, h3_18]; exact hQm)
      (by show ρ3 17 < m; rw [h3_17]; omega)
      (by show ρ3 21 + cfStepSize (ρ3 18) (ρ3 20) ≤ m; rw [h3_21, h3_18, h3_20]; omega)
      (by show ρ3 20 ≤ m; rw [h3_20]; omega)
      (by show Out (ρ3 12) (ρ3 18 + 1) (ρ3 21) (cfStepSize (ρ3 18) (ρ3 20)); rw [h3_12, h3_18, h3_21, h3_20]; unfold Out at hNP ⊢; omega)
      (by show Out (ρ3 13) (ρ3 18 + 1) (ρ3 21) (cfStepSize (ρ3 18) (ρ3 20)); rw [h3_13, h3_18, h3_21, h3_20]; unfold Out at hKP ⊢; omega)
      (by show Out (ρ3 14) (ρ3 18 + 1) (ρ3 21) (cfStepSize (ρ3 18) (ρ3 20)); rw [h3_14, h3_18, h3_21, h3_20]; unfold Out at hAP ⊢; omega)
      (by show Out (ρ3 15) (ρ3 18 + 1) (ρ3 21) (cfStepSize (ρ3 18) (ρ3 20)); rw [h3_15, h3_18, h3_21, h3_20]; unfold Out at hCP ⊢; omega)
      (by show Out (ρ3 16) (ρ3 18 + 1) (ρ3 21) (cfStepSize (ρ3 18) (ρ3 20)); rw [h3_16, h3_18, h3_21, h3_20]; unfold Out at hQP ⊢; omega)
      (by show ρ3 17 < ρ3 21 ∨ ρ3 21 + cfStepSize (ρ3 18) (ρ3 20) ≤ ρ3 17; rw [h3_17, h3_21]; exact Or.inl (by omega))
    have hσ_eq : σ 0 = Nb ∧ σ 1 = Kb ∧ σ 2 = Ab ∧ σ 3 = Cb ∧ σ 4 = Qb ∧
        σ 5 = p + k ∧ σ 6 = W ∧ σ 8 = k ∧ σ 9 = p + T :=
      ⟨h3_12, h3_13, h3_14, h3_15, h3_16, h3_17, h3_18, h3_20, h3_21⟩
    rw [hσ_eq.1, hσ_eq.2.1, hσ_eq.2.2.1, hσ_eq.2.2.2.1, hσ_eq.2.2.2.2.1,
        hσ_eq.2.2.2.2.2.1, hσ_eq.2.2.2.2.2.2.1, hσ_eq.2.2.2.2.2.2.2.1, hσ_eq.2.2.2.2.2.2.2.2] at s4'
    have s4 := runs_mono (cfStepCost_mono W k T m (by omega)) (runs_shiftStmt_self (d := 12) s4' ρ3 (fun _ => rfl))
    have hbody := runs_seq s1 (runs_seq s2 (runs_seq s3 s4))
    simp only [List.nil_append] at hbody
    have hrec := emitCfSweepRevLoop_spec (w := w) Nb Kb Ab Cb Qb W T p hWpos hNm hKm hAm hCm hQm hPm hTm hNP hKP hAP hCP hQP
      k ρ3 pos (by omega) h3_z22 h3_11 h3_12 h3_13 h3_14 h3_15 h3_16 h3_17 h3_18 h3_19 h3_20 h3_21
    have hfin : setR (setR (setR ρ3 11 0) 17 p) 20 0 = setR (setR (setR ρ 11 0) 17 p) 20 0 := by
      funext j
      by_cases h20j : j = 20
      · subst h20j; rw [setR_same, setR_same]
      rw [setR_other _ _ h20j, setR_other _ _ h20j]
      by_cases h17j : j = 17
      · subst h17j; rw [setR_same, setR_same]
      rw [setR_other _ _ h17j, setR_other _ _ h17j]
      by_cases h11j : j = 11
      · subst h11j; rw [setR_same, setR_same]
      rw [setR_other _ _ h11j, setR_other _ _ h11j, hρ3, setR_other _ _ h20j, hρ2, setR_other _ _ h17j, hρ1, setR_other _ _ h11j]
    rw [hfin] at hrec
    rcases hbody with ⟨c1, hc1, e1⟩; rcases hrec with ⟨c2, hc2, e2⟩
    have hout : encodeQuantumGates (compile m (cfStepWitnessG Nb Kb Ab Cb Qb (p + k) W k (p + T))) ++
        encodeQuantumGates (compile m (cfSweepFwd Nb Kb Ab Cb Qb W T p k).reverse) =
        encodeQuantumGates (compile m (cfSweepFwd Nb Kb Ab Cb Qb W T p (k + 1)).reverse) := by
      change _ = encodeQuantumGates (compile m
        (cfSweepFwd Nb Kb Ab Cb Qb W T p k ++
         cfStepWitnessG Nb Kb Ab Cb Qb (p + k) W k (p + T)).reverse)
      rw [List.reverse_append, cfStepWitnessG_reverse, encodeQuantumGates_compile_append]
    refine ⟨c1 + c2 + 4, ?_, ?_⟩
    · rw [Nat.add_mul, Nat.one_mul]; omega
    · rw [← hout]; exact Exec.whileS (by omega) e1 e2

private theorem copy1_le {r m : Nat} (h : r ≤ m) : 1 * (16 * r + 10) + 1 ≤ 16 * m + 11 := by omega
private theorem zero1_le {r m : Nat} (h : r ≤ m) : 6 * r + 2 ≤ 6 * m + 2 := by omega

private theorem cfSweepLoop_wrap_le (m L r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 : Nat)
    (h1 : r1 ≤ m) (h2 : r2 ≤ m) (h3 : r3 ≤ m) (h4 : r4 ≤ m) (h5 : r5 ≤ m)
    (h6 : r6 ≤ m) (h7 : r7 ≤ m) (h8 : r8 ≤ m) (h9 : r9 ≤ m) (h10 : r10 ≤ m) :
    1 * (16 * r1 + 10) + 1 + (1 * (16 * r2 + 10) + 1 + (1 * (16 * r3 + 10) + 1 +
    (1 * (16 * r4 + 10) + 1 + (1 * (16 * r5 + 10) + 1 + (1 * (16 * r6 + 10) + 1 +
    (1 * (16 * r7 + 10) + 1 + (1 * (16 * r8 + 10) + 1 + (1 * (16 * r9 + 10) + 1 +
    (1 * (16 * r7 + 10) + 1 + (1 * (16 * r1 + 10) + 1 + (L + 2 +
    (6 * r10 + 2 + (6 * r1 + 2 + (6 * r9 + 2 + (6 * r8 + 2 + (6 * r10 + 2 +
    (6 * r6 + 2 + (6 * r5 + 2 + (6 * r4 + 2 + (6 * r3 + 2 + (6 * r2 + 2))))))))))))))))))))) ≤
    L + 260 * m + 160 := by
  have hstep :=
    Nat.add_le_add (copy1_le h1) (Nat.add_le_add (copy1_le h2) (Nat.add_le_add (copy1_le h3)
    (Nat.add_le_add (copy1_le h4) (Nat.add_le_add (copy1_le h5) (Nat.add_le_add (copy1_le h6)
    (Nat.add_le_add (copy1_le h7) (Nat.add_le_add (copy1_le h8) (Nat.add_le_add (copy1_le h9)
    (Nat.add_le_add (copy1_le h7) (Nat.add_le_add (copy1_le h1) (Nat.add_le_add (Nat.le_refl (L + 2))
    (Nat.add_le_add (zero1_le h10) (Nat.add_le_add (zero1_le h1) (Nat.add_le_add (zero1_le h9)
    (Nat.add_le_add (zero1_le h8) (Nat.add_le_add (zero1_le h10) (Nat.add_le_add (zero1_le h6)
    (Nat.add_le_add (zero1_le h5) (Nat.add_le_add (zero1_le h4) (Nat.add_le_add (zero1_le h3)
    (zero1_le h2)))))))))))))))))))))
  exact Nat.le_trans hstep (by clear hstep h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; omega)

private theorem cfSweepRev_wrap_le (m L r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 : Nat)
    (h1 : r1 ≤ m) (h2 : r2 ≤ m) (h3 : r3 ≤ m) (h4 : r4 ≤ m) (h5 : r5 ≤ m)
    (h6 : r6 ≤ m) (h7 : r7 ≤ m) (h8 : r8 ≤ m) (h9 : r9 ≤ m) (h10 : r10 ≤ m) :
    1 * (16 * r1 + 10) + 1 + (1 * (16 * r2 + 10) + 1 + (1 * (16 * r3 + 10) + 1 +
    (1 * (16 * r4 + 10) + 1 + (1 * (16 * r5 + 10) + 1 + (1 * (16 * r6 + 10) + 1 +
    (1 * (16 * r7 + 10) + 1 + (1 * (16 * r1 + 10) + 1 + (1 * (16 * r8 + 10) + 1 +
    (1 * (16 * r9 + 10) + 1 + (1 * (16 * r1 + 10) + 1 + (1 * (16 * r7 + 10) + 1 +
    (1 * (16 * r1 + 10) + 1 + (L + 2 +
    (6 * r10 + 2 + (6 * r9 + 2 + (6 * r8 + 2 + (6 * r7 + 2 +
    (6 * r6 + 2 + (6 * r5 + 2 + (6 * r4 + 2 + (6 * r3 + 2 + (6 * r2 + 2)))))))))))))))))))))) ≤
    L + 310 * m + 180 := by
  have hstep :=
    Nat.add_le_add (copy1_le h1) (Nat.add_le_add (copy1_le h2) (Nat.add_le_add (copy1_le h3)
    (Nat.add_le_add (copy1_le h4) (Nat.add_le_add (copy1_le h5) (Nat.add_le_add (copy1_le h6)
    (Nat.add_le_add (copy1_le h7) (Nat.add_le_add (copy1_le h1) (Nat.add_le_add (copy1_le h8)
    (Nat.add_le_add (copy1_le h9) (Nat.add_le_add (copy1_le h1) (Nat.add_le_add (copy1_le h7)
    (Nat.add_le_add (copy1_le h1) (Nat.add_le_add (Nat.le_refl (L + 2))
    (Nat.add_le_add (zero1_le h10) (Nat.add_le_add (zero1_le h9) (Nat.add_le_add (zero1_le h8)
    (Nat.add_le_add (zero1_le h7) (Nat.add_le_add (zero1_le h6) (Nat.add_le_add (zero1_le h5)
    (Nat.add_le_add (zero1_le h4) (Nat.add_le_add (zero1_le h3)
    (zero1_le h2))))))))))))))))))))))
  exact Nat.le_trans hstep (by clear hstep h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; omega)

/-- State-preserving forward cfSweepFwd ... T emitter on Stmt 61 (Tier 0 = 0..10, ZeroFrom 11). -/
private def emitCfSweepFwdPart (rNb rKb rAb rCb rQb rW rW1 rT rP : Fin 62) : Stmt 61 :=
  .seq (addCopies rT 11 25 1)
  (.seq (addCopies rNb 12 25 1)
  (.seq (addCopies rKb 13 25 1)
  (.seq (addCopies rAb 14 25 1)
  (.seq (addCopies rCb 15 25 1)
  (.seq (addCopies rQb 16 25 1)
  (.seq (addCopies rP 17 25 1)
  (.seq (addCopies rW 18 25 1)
  (.seq (addCopies rW1 19 25 1)
  (.seq (addCopies rP 21 25 1)
  (.seq (addCopies rT 21 25 1)
  (.seq emitCfSweepFwdLoop
  (.seq (zeroReg 21)
  (.seq (zeroReg 20)
  (.seq (zeroReg 19)
  (.seq (zeroReg 18)
  (.seq (zeroReg 17)
  (.seq (zeroReg 16)
  (.seq (zeroReg 15)
  (.seq (zeroReg 14)
  (.seq (zeroReg 13)
        (zeroReg 12)))))))))))))))))))))

private theorem emitCfSweepFwdPart_spec {m : Nat} {w : List OutSym}
    (rNb rKb rAb rCb rQb rW rW1 rT rP : Fin 62)
    (hNb : rNb.val < 11) (hKb : rKb.val < 11) (hAb : rAb.val < 11)
    (hCb : rCb.val < 11) (hQb : rQb.val < 11) (hW : rW.val < 11)
    (hW1 : rW1.val < 11) (hT : rT.val < 11) (hP : rP.val < 11)
    (W T : Nat) (ρ : Regs 61) (pos : Nat) (hz : ZeroFrom 11 ρ)
    (hWeq : ρ rW = W) (hW1eq : ρ rW1 = W + 1) (hTeq : ρ rT = T) (hWpos : 1 ≤ W)
    (hNm : ρ rNb + (W + 1) ≤ m) (hKm : ρ rKb + (W + 1) ≤ m) (hAm : ρ rAb + (W + 1) ≤ m)
    (hCm : ρ rCb + (W + 1) ≤ m) (hQm : ρ rQb + (W + 1) ≤ m)
    (hPm : ρ rP + cfSweepSize W T ≤ m) (hTm : T ≤ m)
    (hNP : Out (ρ rNb) (W + 1) (ρ rP) (cfSweepSize W T))
    (hKP : Out (ρ rKb) (W + 1) (ρ rP) (cfSweepSize W T))
    (hAP : Out (ρ rAb) (W + 1) (ρ rP) (cfSweepSize W T))
    (hCP : Out (ρ rCb) (W + 1) (ρ rP) (cfSweepSize W T))
    (hQP : Out (ρ rQb) (W + 1) (ρ rP) (cfSweepSize W T)) :
    Runs w (emitCfSweepFwdPart rNb rKb rAb rCb rQb rW rW1 rT rP) ρ pos ρ pos
      (T * (cfStepCost W T m + 10) + 260 * m + 160)
      (encodeQuantumGates (compile m (cfSweepFwd (ρ rNb) (ρ rKb) (ρ rAb) (ρ rCb) (ρ rQb) W T (ρ rP) T))) := by
  have hsws : cfSweepSize W T = T + (T + cfStepSize W T) := rfl
  have s1 := addCopies_spec (w := w) rT 11 25 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (by decide) 1 ρ pos (hz 25 (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 11 (ρ 11 + 1 * ρ rT) := ⟨_, rfl⟩; rw [← hρ1] at s1
  have s2 := addCopies_spec (w := w) rNb 12 25 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (by decide) 1 ρ1 pos
    (by rw [hρ1, setR62_ne (by decide)]; exact hz 25 (by decide))
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 12 (ρ1 12 + 1 * ρ1 rNb) := ⟨_, rfl⟩; rw [← hρ2] at s2
  have s3 := addCopies_spec (w := w) rKb 13 25 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (by decide) 1 ρ2 pos
    (by rw [hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]; exact hz 25 (by decide))
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 13 (ρ2 13 + 1 * ρ2 rKb) := ⟨_, rfl⟩; rw [← hρ3] at s3
  have s4 := addCopies_spec (w := w) rAb 14 25 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (by decide) 1 ρ3 pos
    (by rw [hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]; exact hz 25 (by decide))
  obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 14 (ρ3 14 + 1 * ρ3 rAb) := ⟨_, rfl⟩; rw [← hρ4] at s4
  have s5 := addCopies_spec (w := w) rCb 15 25 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (by decide) 1 ρ4 pos
    (by rw [hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]; exact hz 25 (by decide))
  obtain ⟨ρ5, hρ5⟩ : ∃ x, x = setR ρ4 15 (ρ4 15 + 1 * ρ4 rCb) := ⟨_, rfl⟩; rw [← hρ5] at s5
  have s6 := addCopies_spec (w := w) rQb 16 25 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (by decide) 1 ρ5 pos
    (by rw [hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]; exact hz 25 (by decide))
  obtain ⟨ρ6, hρ6⟩ : ∃ x, x = setR ρ5 16 (ρ5 16 + 1 * ρ5 rQb) := ⟨_, rfl⟩; rw [← hρ6] at s6
  have s7 := addCopies_spec (w := w) rP 17 25 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (by decide) 1 ρ6 pos
    (by rw [hρ6, setR62_ne (by decide), hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]; exact hz 25 (by decide))
  obtain ⟨ρ7, hρ7⟩ : ∃ x, x = setR ρ6 17 (ρ6 17 + 1 * ρ6 rP) := ⟨_, rfl⟩; rw [← hρ7] at s7
  have s8 := addCopies_spec (w := w) rW 18 25 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (by decide) 1 ρ7 pos
    (by rw [hρ7, setR62_ne (by decide), hρ6, setR62_ne (by decide), hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]; exact hz 25 (by decide))
  obtain ⟨ρ8, hρ8⟩ : ∃ x, x = setR ρ7 18 (ρ7 18 + 1 * ρ7 rW) := ⟨_, rfl⟩; rw [← hρ8] at s8
  have s9 := addCopies_spec (w := w) rW1 19 25 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (by decide) 1 ρ8 pos
    (by rw [hρ8, setR62_ne (by decide), hρ7, setR62_ne (by decide), hρ6, setR62_ne (by decide), hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]; exact hz 25 (by decide))
  obtain ⟨ρ9, hρ9⟩ : ∃ x, x = setR ρ8 19 (ρ8 19 + 1 * ρ8 rW1) := ⟨_, rfl⟩; rw [← hρ9] at s9
  have s10 := addCopies_spec (w := w) rP 21 25 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (by decide) 1 ρ9 pos
    (by rw [hρ9, setR62_ne (by decide), hρ8, setR62_ne (by decide), hρ7, setR62_ne (by decide), hρ6, setR62_ne (by decide), hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]; exact hz 25 (by decide))
  obtain ⟨ρ10, hρ10⟩ : ∃ x, x = setR ρ9 21 (ρ9 21 + 1 * ρ9 rP) := ⟨_, rfl⟩; rw [← hρ10] at s10
  have s11 := addCopies_spec (w := w) rT 21 25 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (by decide) 1 ρ10 pos
    (by rw [hρ10, setR62_ne (by decide), hρ9, setR62_ne (by decide), hρ8, setR62_ne (by decide), hρ7, setR62_ne (by decide), hρ6, setR62_ne (by decide), hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]; exact hz 25 (by decide))
  obtain ⟨ρ11, hρ11⟩ : ∃ x, x = setR ρ10 21 (ρ10 21 + 1 * ρ10 rT) := ⟨_, rfl⟩; rw [← hρ11] at s11
  have hlo1 : ∀ i : Fin 62, i.val < 11 → ρ1 i = ρ i := fun i hi => by rw [hρ1, setR62_ne (by omega)]
  have hlo2 : ∀ i : Fin 62, i.val < 11 → ρ2 i = ρ i := fun i hi => by rw [hρ2, setR62_ne (by omega)]; exact hlo1 i hi
  have hlo3 : ∀ i : Fin 62, i.val < 11 → ρ3 i = ρ i := fun i hi => by rw [hρ3, setR62_ne (by omega)]; exact hlo2 i hi
  have hlo4 : ∀ i : Fin 62, i.val < 11 → ρ4 i = ρ i := fun i hi => by rw [hρ4, setR62_ne (by omega)]; exact hlo3 i hi
  have hlo5 : ∀ i : Fin 62, i.val < 11 → ρ5 i = ρ i := fun i hi => by rw [hρ5, setR62_ne (by omega)]; exact hlo4 i hi
  have hlo6 : ∀ i : Fin 62, i.val < 11 → ρ6 i = ρ i := fun i hi => by rw [hρ6, setR62_ne (by omega)]; exact hlo5 i hi
  have hlo7 : ∀ i : Fin 62, i.val < 11 → ρ7 i = ρ i := fun i hi => by rw [hρ7, setR62_ne (by omega)]; exact hlo6 i hi
  have hlo8 : ∀ i : Fin 62, i.val < 11 → ρ8 i = ρ i := fun i hi => by rw [hρ8, setR62_ne (by omega)]; exact hlo7 i hi
  have hlo9 : ∀ i : Fin 62, i.val < 11 → ρ9 i = ρ i := fun i hi => by rw [hρ9, setR62_ne (by omega)]; exact hlo8 i hi
  have hlo10 : ∀ i : Fin 62, i.val < 11 → ρ10 i = ρ i := fun i hi => by rw [hρ10, setR62_ne (by omega)]; exact hlo9 i hi
  have hlo11 : ∀ i : Fin 62, i.val < 11 → ρ11 i = ρ i := fun i hi => by rw [hρ11, setR62_ne (by omega)]; exact hlo10 i hi
  have hz22_11 : ZeroFrom 22 ρ11 := fun i hi => by
    rw [hρ11, setR62_ne (by omega), hρ10, setR62_ne (by omega), hρ9, setR62_ne (by omega), hρ8, setR62_ne (by omega),
        hρ7, setR62_ne (by omega), hρ6, setR62_ne (by omega), hρ5, setR62_ne (by omega), hρ4, setR62_ne (by omega),
        hρ3, setR62_ne (by omega), hρ2, setR62_ne (by omega), hρ1, setR62_ne (by omega)]; exact hz i (by omega)
  have h11_11 : ρ11 11 = T := by
    rw [hρ11, setR62_ne (by decide), hρ10, setR62_ne (by decide), hρ9, setR62_ne (by decide), hρ8, setR62_ne (by decide),
        hρ7, setR62_ne (by decide), hρ6, setR62_ne (by decide), hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide),
        hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR_same, hz 11 (by decide), hTeq]; omega
  have h11_12 : ρ11 12 = ρ rNb := by
    rw [hρ11, setR62_ne (by decide), hρ10, setR62_ne (by decide), hρ9, setR62_ne (by decide), hρ8, setR62_ne (by decide),
        hρ7, setR62_ne (by decide), hρ6, setR62_ne (by decide), hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide),
        hρ3, setR62_ne (by decide), hρ2, setR_same, hlo1 rNb hNb, hρ1, setR62_ne (by decide), hz 12 (by decide)]; omega
  have h11_13 : ρ11 13 = ρ rKb := by
    rw [hρ11, setR62_ne (by decide), hρ10, setR62_ne (by decide), hρ9, setR62_ne (by decide), hρ8, setR62_ne (by decide),
        hρ7, setR62_ne (by decide), hρ6, setR62_ne (by decide), hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide),
        hρ3, setR_same, hlo2 rKb hKb, hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide), hz 13 (by decide)]; omega
  have h11_14 : ρ11 14 = ρ rAb := by
    rw [hρ11, setR62_ne (by decide), hρ10, setR62_ne (by decide), hρ9, setR62_ne (by decide), hρ8, setR62_ne (by decide),
        hρ7, setR62_ne (by decide), hρ6, setR62_ne (by decide), hρ5, setR62_ne (by decide), hρ4, setR_same, hlo3 rAb hAb,
        hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide), hz 14 (by decide)]; omega
  have h11_15 : ρ11 15 = ρ rCb := by
    rw [hρ11, setR62_ne (by decide), hρ10, setR62_ne (by decide), hρ9, setR62_ne (by decide), hρ8, setR62_ne (by decide),
        hρ7, setR62_ne (by decide), hρ6, setR62_ne (by decide), hρ5, setR_same, hlo4 rCb hCb, hρ4, setR62_ne (by decide),
        hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide), hz 15 (by decide)]; omega
  have h11_16 : ρ11 16 = ρ rQb := by
    rw [hρ11, setR62_ne (by decide), hρ10, setR62_ne (by decide), hρ9, setR62_ne (by decide), hρ8, setR62_ne (by decide),
        hρ7, setR62_ne (by decide), hρ6, setR_same, hlo5 rQb hQb, hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide),
        hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide), hz 16 (by decide)]; omega
  have h11_17 : ρ11 17 = ρ rP := by
    rw [hρ11, setR62_ne (by decide), hρ10, setR62_ne (by decide), hρ9, setR62_ne (by decide), hρ8, setR62_ne (by decide),
        hρ7, setR_same, hlo6 rP hP, hρ6, setR62_ne (by decide), hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide),
        hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide), hz 17 (by decide)]; omega
  have h11_18 : ρ11 18 = W := by
    rw [hρ11, setR62_ne (by decide), hρ10, setR62_ne (by decide), hρ9, setR62_ne (by decide), hρ8, setR_same, hlo7 rW hW, hWeq,
        hρ7, setR62_ne (by decide), hρ6, setR62_ne (by decide), hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide),
        hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide), hz 18 (by decide)]; omega
  have h11_19 : ρ11 19 = W + 1 := by
    rw [hρ11, setR62_ne (by decide), hρ10, setR62_ne (by decide), hρ9, setR_same, hlo8 rW1 hW1, hW1eq,
        hρ8, setR62_ne (by decide), hρ7, setR62_ne (by decide), hρ6, setR62_ne (by decide), hρ5, setR62_ne (by decide),
        hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide), hz 19 (by decide)]; omega
  have h11_20 : ρ11 20 = 0 := by
    rw [hρ11, setR62_ne (by decide), hρ10, setR62_ne (by decide), hρ9, setR62_ne (by decide), hρ8, setR62_ne (by decide),
        hρ7, setR62_ne (by decide), hρ6, setR62_ne (by decide), hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide),
        hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]; exact hz 20 (by decide)
  have h11_21 : ρ11 21 = ρ rP + T := by
    rw [hρ11, setR_same, hlo10 rT hT, hTeq, hρ10, setR_same, hlo9 rP hP, hρ9, setR62_ne (by decide), hρ8, setR62_ne (by decide),
        hρ7, setR62_ne (by decide), hρ6, setR62_ne (by decide), hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide),
        hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide), hz 21 (by decide)]; omega
  have s12 := emitCfSweepFwdLoop_spec (m := m) (w := w) (ρ rNb) (ρ rKb) (ρ rAb) (ρ rCb) (ρ rQb) W T (ρ rP)
    hWpos hNm hKm hAm hCm hQm hPm hTm hNP hKP hAP hCP hQP
    T 0 ρ11 pos (by omega) hz22_11 h11_11 h11_12 h11_13 h11_14 h11_15 h11_16 (by rw [h11_17]; omega) h11_18 h11_19 h11_20 h11_21
  rw [cfSweepSeg_zero_eq, Nat.zero_add] at s12
  obtain ⟨ρ12, hρ12⟩ : ∃ x, x = setR (setR (setR ρ11 11 0) 17 (ρ rP + T)) 20 T := ⟨_, rfl⟩; rw [← hρ12] at s12
  have s13 := zeroReg_spec (w := w) (21 : Fin 62) (ρ rP + T) ρ12 pos
    (by rw [hρ12, setR62_ne (by decide), setR62_ne (by decide), setR62_ne (by decide), h11_21])
  obtain ⟨ρ13, hρ13⟩ : ∃ x, x = setR ρ12 21 0 := ⟨_, rfl⟩; rw [← hρ13] at s13
  have s14 := zeroReg_spec (w := w) (20 : Fin 62) T ρ13 pos (by rw [hρ13, setR62_ne (by decide), hρ12, setR_same])
  obtain ⟨ρ14, hρ14⟩ : ∃ x, x = setR ρ13 20 0 := ⟨_, rfl⟩; rw [← hρ14] at s14
  have s15 := zeroReg_spec (w := w) (19 : Fin 62) (W + 1) ρ14 pos
    (by rw [hρ14, setR62_ne (by decide), hρ13, setR62_ne (by decide), hρ12, setR62_ne (by decide), setR62_ne (by decide), setR62_ne (by decide), h11_19])
  obtain ⟨ρ15, hρ15⟩ : ∃ x, x = setR ρ14 19 0 := ⟨_, rfl⟩; rw [← hρ15] at s15
  have s16 := zeroReg_spec (w := w) (18 : Fin 62) W ρ15 pos
    (by rw [hρ15, setR62_ne (by decide), hρ14, setR62_ne (by decide), hρ13, setR62_ne (by decide), hρ12, setR62_ne (by decide), setR62_ne (by decide), setR62_ne (by decide), h11_18])
  obtain ⟨ρ16, hρ16⟩ : ∃ x, x = setR ρ15 18 0 := ⟨_, rfl⟩; rw [← hρ16] at s16
  have s17 := zeroReg_spec (w := w) (17 : Fin 62) (ρ rP + T) ρ16 pos
    (by rw [hρ16, setR62_ne (by decide), hρ15, setR62_ne (by decide), hρ14, setR62_ne (by decide), hρ13, setR62_ne (by decide), hρ12, setR62_ne (by decide), setR_same])
  obtain ⟨ρ17, hρ17⟩ : ∃ x, x = setR ρ16 17 0 := ⟨_, rfl⟩; rw [← hρ17] at s17
  have s18 := zeroReg_spec (w := w) (16 : Fin 62) (ρ rQb) ρ17 pos
    (by rw [hρ17, setR62_ne (by decide), hρ16, setR62_ne (by decide), hρ15, setR62_ne (by decide), hρ14, setR62_ne (by decide), hρ13, setR62_ne (by decide), hρ12, setR62_ne (by decide), setR62_ne (by decide), setR62_ne (by decide), h11_16])
  obtain ⟨ρ18, hρ18⟩ : ∃ x, x = setR ρ17 16 0 := ⟨_, rfl⟩; rw [← hρ18] at s18
  have s19 := zeroReg_spec (w := w) (15 : Fin 62) (ρ rCb) ρ18 pos
    (by rw [hρ18, setR62_ne (by decide), hρ17, setR62_ne (by decide), hρ16, setR62_ne (by decide), hρ15, setR62_ne (by decide), hρ14, setR62_ne (by decide), hρ13, setR62_ne (by decide), hρ12, setR62_ne (by decide), setR62_ne (by decide), setR62_ne (by decide), h11_15])
  obtain ⟨ρ19, hρ19⟩ : ∃ x, x = setR ρ18 15 0 := ⟨_, rfl⟩; rw [← hρ19] at s19
  have s20 := zeroReg_spec (w := w) (14 : Fin 62) (ρ rAb) ρ19 pos
    (by rw [hρ19, setR62_ne (by decide), hρ18, setR62_ne (by decide), hρ17, setR62_ne (by decide), hρ16, setR62_ne (by decide), hρ15, setR62_ne (by decide), hρ14, setR62_ne (by decide), hρ13, setR62_ne (by decide), hρ12, setR62_ne (by decide), setR62_ne (by decide), setR62_ne (by decide), h11_14])
  obtain ⟨ρ20, hρ20⟩ : ∃ x, x = setR ρ19 14 0 := ⟨_, rfl⟩; rw [← hρ20] at s20
  have s21 := zeroReg_spec (w := w) (13 : Fin 62) (ρ rKb) ρ20 pos
    (by rw [hρ20, setR62_ne (by decide), hρ19, setR62_ne (by decide), hρ18, setR62_ne (by decide), hρ17, setR62_ne (by decide), hρ16, setR62_ne (by decide), hρ15, setR62_ne (by decide), hρ14, setR62_ne (by decide), hρ13, setR62_ne (by decide), hρ12, setR62_ne (by decide), setR62_ne (by decide), setR62_ne (by decide), h11_13])
  obtain ⟨ρ21, hρ21⟩ : ∃ x, x = setR ρ20 13 0 := ⟨_, rfl⟩; rw [← hρ21] at s21
  have s22 := zeroReg_spec (w := w) (12 : Fin 62) (ρ rNb) ρ21 pos
    (by rw [hρ21, setR62_ne (by decide), hρ20, setR62_ne (by decide), hρ19, setR62_ne (by decide), hρ18, setR62_ne (by decide), hρ17, setR62_ne (by decide), hρ16, setR62_ne (by decide), hρ15, setR62_ne (by decide), hρ14, setR62_ne (by decide), hρ13, setR62_ne (by decide), hρ12, setR62_ne (by decide), setR62_ne (by decide), setR62_ne (by decide), h11_12])
  have hfin : setR ρ21 12 0 = ρ := by
    funext j
    by_cases hlt : j.val < 11
    · rw [setR62_ne (by omega), hρ21, setR62_ne (by omega), hρ20, setR62_ne (by omega), hρ19, setR62_ne (by omega),
          hρ18, setR62_ne (by omega), hρ17, setR62_ne (by omega), hρ16, setR62_ne (by omega), hρ15, setR62_ne (by omega),
          hρ14, setR62_ne (by omega), hρ13, setR62_ne (by omega), hρ12, setR62_ne (by omega), setR62_ne (by omega), setR62_ne (by omega)]
      exact hlo11 j hlt
    · rw [hz j (by omega)]
      by_cases hge : 22 ≤ j.val
      · rw [setR62_ne (by omega), hρ21, setR62_ne (by omega), hρ20, setR62_ne (by omega), hρ19, setR62_ne (by omega),
            hρ18, setR62_ne (by omega), hρ17, setR62_ne (by omega), hρ16, setR62_ne (by omega), hρ15, setR62_ne (by omega),
            hρ14, setR62_ne (by omega), hρ13, setR62_ne (by omega), hρ12, setR62_ne (by omega), setR62_ne (by omega), setR62_ne (by omega)]
        exact hz22_11 j hge
      · have hcases : j.val = 11 ∨ j.val = 12 ∨ j.val = 13 ∨ j.val = 14 ∨ j.val = 15 ∨
            j.val = 16 ∨ j.val = 17 ∨ j.val = 18 ∨ j.val = 19 ∨ j.val = 20 ∨ j.val = 21 := by omega
        rcases hcases with h | h | h | h | h | h | h | h | h | h | h
        · have : j = 11 := Fin.ext h; subst this
          rw [setR62_ne (by decide), hρ21, setR62_ne (by decide), hρ20, setR62_ne (by decide), hρ19, setR62_ne (by decide),
              hρ18, setR62_ne (by decide), hρ17, setR62_ne (by decide), hρ16, setR62_ne (by decide), hρ15, setR62_ne (by decide),
              hρ14, setR62_ne (by decide), hρ13, setR62_ne (by decide), hρ12, setR62_ne (by decide), setR62_ne (by decide), setR_same]
        · have : j = 12 := Fin.ext h; subst this; rw [setR_same]
        · have : j = 13 := Fin.ext h; subst this; rw [setR62_ne (by decide), hρ21, setR_same]
        · have : j = 14 := Fin.ext h; subst this; rw [setR62_ne (by decide), hρ21, setR62_ne (by decide), hρ20, setR_same]
        · have : j = 15 := Fin.ext h; subst this; rw [setR62_ne (by decide), hρ21, setR62_ne (by decide), hρ20, setR62_ne (by decide), hρ19, setR_same]
        · have : j = 16 := Fin.ext h; subst this; rw [setR62_ne (by decide), hρ21, setR62_ne (by decide), hρ20, setR62_ne (by decide), hρ19, setR62_ne (by decide), hρ18, setR_same]
        · have : j = 17 := Fin.ext h; subst this; rw [setR62_ne (by decide), hρ21, setR62_ne (by decide), hρ20, setR62_ne (by decide), hρ19, setR62_ne (by decide), hρ18, setR62_ne (by decide), hρ17, setR_same]
        · have : j = 18 := Fin.ext h; subst this; rw [setR62_ne (by decide), hρ21, setR62_ne (by decide), hρ20, setR62_ne (by decide), hρ19, setR62_ne (by decide), hρ18, setR62_ne (by decide), hρ17, setR62_ne (by decide), hρ16, setR_same]
        · have : j = 19 := Fin.ext h; subst this; rw [setR62_ne (by decide), hρ21, setR62_ne (by decide), hρ20, setR62_ne (by decide), hρ19, setR62_ne (by decide), hρ18, setR62_ne (by decide), hρ17, setR62_ne (by decide), hρ16, setR62_ne (by decide), hρ15, setR_same]
        · have : j = 20 := Fin.ext h; subst this; rw [setR62_ne (by decide), hρ21, setR62_ne (by decide), hρ20, setR62_ne (by decide), hρ19, setR62_ne (by decide), hρ18, setR62_ne (by decide), hρ17, setR62_ne (by decide), hρ16, setR62_ne (by decide), hρ15, setR62_ne (by decide), hρ14, setR_same]
        · have : j = 21 := Fin.ext h; subst this; rw [setR62_ne (by decide), hρ21, setR62_ne (by decide), hρ20, setR62_ne (by decide), hρ19, setR62_ne (by decide), hρ18, setR62_ne (by decide), hρ17, setR62_ne (by decide), hρ16, setR62_ne (by decide), hρ15, setR62_ne (by decide), hρ14, setR62_ne (by decide), hρ13, setR_same]
  rw [hfin] at s22
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6
    (runs_seq s7 (runs_seq s8 (runs_seq s9 (runs_seq s10 (runs_seq s11 (runs_seq s12
      (runs_seq s13 (runs_seq s14 (runs_seq s15 (runs_seq s16 (runs_seq s17 (runs_seq s18
        (runs_seq s19 (runs_seq s20 (runs_seq s21 s22))))))))))))))))))))
  simp only [List.nil_append, List.append_nil] at hseq
  rw [hTeq, hlo1 rNb hNb, hlo2 rKb hKb, hlo3 rAb hAb, hlo4 rCb hCb, hlo5 rQb hQb,
      hlo6 rP hP, hlo7 rW hW, hWeq, hlo8 rW1 hW1, hW1eq, hlo9 rP hP, hlo10 rT hT, hTeq] at hseq
  unfold emitCfSweepFwdPart
  refine runs_mono ?_ hseq
  clear hseq s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22
  exact cfSweepLoop_wrap_le m _ _ _ _ _ _ _ _ _ _ _ hTm (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- State-preserving reverse (cfSweepFwd ... T).reverse emitter on Stmt 61 (Tier 0 = 0..10, ZeroFrom 11). -/
private def emitCfSweepRevPart (rNb rKb rAb rCb rQb rW rW1 rT rP : Fin 62) : Stmt 61 :=
  .seq (addCopies rT 11 25 1)
  (.seq (addCopies rNb 12 25 1)
  (.seq (addCopies rKb 13 25 1)
  (.seq (addCopies rAb 14 25 1)
  (.seq (addCopies rCb 15 25 1)
  (.seq (addCopies rQb 16 25 1)
  (.seq (addCopies rP 17 25 1)
  (.seq (addCopies rT 17 25 1)
  (.seq (addCopies rW 18 25 1)
  (.seq (addCopies rW1 19 25 1)
  (.seq (addCopies rT 20 25 1)
  (.seq (addCopies rP 21 25 1)
  (.seq (addCopies rT 21 25 1)
  (.seq emitCfSweepRevLoop
  (.seq (zeroReg 21)
  (.seq (zeroReg 19)
  (.seq (zeroReg 18)
  (.seq (zeroReg 17)
  (.seq (zeroReg 16)
  (.seq (zeroReg 15)
  (.seq (zeroReg 14)
  (.seq (zeroReg 13)
        (zeroReg 12))))))))))))))))))))))

private theorem emitCfSweepRevPart_spec {m : Nat} {w : List OutSym}
    (rNb rKb rAb rCb rQb rW rW1 rT rP : Fin 62)
    (hNb : rNb.val < 11) (hKb : rKb.val < 11) (hAb : rAb.val < 11)
    (hCb : rCb.val < 11) (hQb : rQb.val < 11) (hW : rW.val < 11)
    (hW1 : rW1.val < 11) (hT : rT.val < 11) (hP : rP.val < 11)
    (W T : Nat) (ρ : Regs 61) (pos : Nat) (hz : ZeroFrom 11 ρ)
    (hWeq : ρ rW = W) (hW1eq : ρ rW1 = W + 1) (hTeq : ρ rT = T) (hWpos : 1 ≤ W)
    (hNm : ρ rNb + (W + 1) ≤ m) (hKm : ρ rKb + (W + 1) ≤ m) (hAm : ρ rAb + (W + 1) ≤ m)
    (hCm : ρ rCb + (W + 1) ≤ m) (hQm : ρ rQb + (W + 1) ≤ m)
    (hPm : ρ rP + cfSweepSize W T ≤ m) (hTm : T ≤ m)
    (hNP : Out (ρ rNb) (W + 1) (ρ rP) (cfSweepSize W T))
    (hKP : Out (ρ rKb) (W + 1) (ρ rP) (cfSweepSize W T))
    (hAP : Out (ρ rAb) (W + 1) (ρ rP) (cfSweepSize W T))
    (hCP : Out (ρ rCb) (W + 1) (ρ rP) (cfSweepSize W T))
    (hQP : Out (ρ rQb) (W + 1) (ρ rP) (cfSweepSize W T)) :
    Runs w (emitCfSweepRevPart rNb rKb rAb rCb rQb rW rW1 rT rP) ρ pos ρ pos
      (T * (cfStepCost W T m + 10) + 310 * m + 180)
      (encodeQuantumGates (compile m (cfSweepFwd (ρ rNb) (ρ rKb) (ρ rAb) (ρ rCb) (ρ rQb) W T (ρ rP) T).reverse)) := by
  have hsws : cfSweepSize W T = T + (T + cfStepSize W T) := rfl
  have s1 := addCopies_spec (w := w) rT 11 25 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (by decide) 1 ρ pos (hz 25 (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 11 (ρ 11 + 1 * ρ rT) := ⟨_, rfl⟩; rw [← hρ1] at s1
  have s2 := addCopies_spec (w := w) rNb 12 25 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (by decide) 1 ρ1 pos
    (by rw [hρ1, setR62_ne (by decide)]; exact hz 25 (by decide))
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 12 (ρ1 12 + 1 * ρ1 rNb) := ⟨_, rfl⟩; rw [← hρ2] at s2
  have s3 := addCopies_spec (w := w) rKb 13 25 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (by decide) 1 ρ2 pos
    (by rw [hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]; exact hz 25 (by decide))
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 13 (ρ2 13 + 1 * ρ2 rKb) := ⟨_, rfl⟩; rw [← hρ3] at s3
  have s4 := addCopies_spec (w := w) rAb 14 25 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (by decide) 1 ρ3 pos
    (by rw [hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]; exact hz 25 (by decide))
  obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 14 (ρ3 14 + 1 * ρ3 rAb) := ⟨_, rfl⟩; rw [← hρ4] at s4
  have s5 := addCopies_spec (w := w) rCb 15 25 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (by decide) 1 ρ4 pos
    (by rw [hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]; exact hz 25 (by decide))
  obtain ⟨ρ5, hρ5⟩ : ∃ x, x = setR ρ4 15 (ρ4 15 + 1 * ρ4 rCb) := ⟨_, rfl⟩; rw [← hρ5] at s5
  have s6 := addCopies_spec (w := w) rQb 16 25 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (by decide) 1 ρ5 pos
    (by rw [hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]; exact hz 25 (by decide))
  obtain ⟨ρ6, hρ6⟩ : ∃ x, x = setR ρ5 16 (ρ5 16 + 1 * ρ5 rQb) := ⟨_, rfl⟩; rw [← hρ6] at s6
  have s7 := addCopies_spec (w := w) rP 17 25 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (by decide) 1 ρ6 pos
    (by rw [hρ6, setR62_ne (by decide), hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]; exact hz 25 (by decide))
  obtain ⟨ρ7, hρ7⟩ : ∃ x, x = setR ρ6 17 (ρ6 17 + 1 * ρ6 rP) := ⟨_, rfl⟩; rw [← hρ7] at s7
  have s8 := addCopies_spec (w := w) rT 17 25 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (by decide) 1 ρ7 pos
    (by rw [hρ7, setR62_ne (by decide), hρ6, setR62_ne (by decide), hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]; exact hz 25 (by decide))
  obtain ⟨ρ8, hρ8⟩ : ∃ x, x = setR ρ7 17 (ρ7 17 + 1 * ρ7 rT) := ⟨_, rfl⟩; rw [← hρ8] at s8
  have s9 := addCopies_spec (w := w) rW 18 25 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (by decide) 1 ρ8 pos
    (by rw [hρ8, setR62_ne (by decide), hρ7, setR62_ne (by decide), hρ6, setR62_ne (by decide), hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]; exact hz 25 (by decide))
  obtain ⟨ρ9, hρ9⟩ : ∃ x, x = setR ρ8 18 (ρ8 18 + 1 * ρ8 rW) := ⟨_, rfl⟩; rw [← hρ9] at s9
  have s10 := addCopies_spec (w := w) rW1 19 25 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (by decide) 1 ρ9 pos
    (by rw [hρ9, setR62_ne (by decide), hρ8, setR62_ne (by decide), hρ7, setR62_ne (by decide), hρ6, setR62_ne (by decide), hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]; exact hz 25 (by decide))
  obtain ⟨ρ10, hρ10⟩ : ∃ x, x = setR ρ9 19 (ρ9 19 + 1 * ρ9 rW1) := ⟨_, rfl⟩; rw [← hρ10] at s10
  have s11 := addCopies_spec (w := w) rT 20 25 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (by decide) 1 ρ10 pos
    (by rw [hρ10, setR62_ne (by decide), hρ9, setR62_ne (by decide), hρ8, setR62_ne (by decide), hρ7, setR62_ne (by decide), hρ6, setR62_ne (by decide), hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]; exact hz 25 (by decide))
  obtain ⟨ρ11, hρ11⟩ : ∃ x, x = setR ρ10 20 (ρ10 20 + 1 * ρ10 rT) := ⟨_, rfl⟩; rw [← hρ11] at s11
  have s12 := addCopies_spec (w := w) rP 21 25 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (by decide) 1 ρ11 pos
    (by rw [hρ11, setR62_ne (by decide), hρ10, setR62_ne (by decide), hρ9, setR62_ne (by decide), hρ8, setR62_ne (by decide), hρ7, setR62_ne (by decide), hρ6, setR62_ne (by decide), hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]; exact hz 25 (by decide))
  obtain ⟨ρ12, hρ12⟩ : ∃ x, x = setR ρ11 21 (ρ11 21 + 1 * ρ11 rP) := ⟨_, rfl⟩; rw [← hρ12] at s12
  have s13 := addCopies_spec (w := w) rT 21 25 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (by decide) 1 ρ12 pos
    (by rw [hρ12, setR62_ne (by decide), hρ11, setR62_ne (by decide), hρ10, setR62_ne (by decide), hρ9, setR62_ne (by decide), hρ8, setR62_ne (by decide), hρ7, setR62_ne (by decide), hρ6, setR62_ne (by decide), hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]; exact hz 25 (by decide))
  obtain ⟨ρ13, hρ13⟩ : ∃ x, x = setR ρ12 21 (ρ12 21 + 1 * ρ12 rT) := ⟨_, rfl⟩; rw [← hρ13] at s13
  have hlo1 : ∀ i : Fin 62, i.val < 11 → ρ1 i = ρ i := fun i hi => by rw [hρ1, setR62_ne (by omega)]
  have hlo2 : ∀ i : Fin 62, i.val < 11 → ρ2 i = ρ i := fun i hi => by rw [hρ2, setR62_ne (by omega)]; exact hlo1 i hi
  have hlo3 : ∀ i : Fin 62, i.val < 11 → ρ3 i = ρ i := fun i hi => by rw [hρ3, setR62_ne (by omega)]; exact hlo2 i hi
  have hlo4 : ∀ i : Fin 62, i.val < 11 → ρ4 i = ρ i := fun i hi => by rw [hρ4, setR62_ne (by omega)]; exact hlo3 i hi
  have hlo5 : ∀ i : Fin 62, i.val < 11 → ρ5 i = ρ i := fun i hi => by rw [hρ5, setR62_ne (by omega)]; exact hlo4 i hi
  have hlo6 : ∀ i : Fin 62, i.val < 11 → ρ6 i = ρ i := fun i hi => by rw [hρ6, setR62_ne (by omega)]; exact hlo5 i hi
  have hlo7 : ∀ i : Fin 62, i.val < 11 → ρ7 i = ρ i := fun i hi => by rw [hρ7, setR62_ne (by omega)]; exact hlo6 i hi
  have hlo8 : ∀ i : Fin 62, i.val < 11 → ρ8 i = ρ i := fun i hi => by rw [hρ8, setR62_ne (by omega)]; exact hlo7 i hi
  have hlo9 : ∀ i : Fin 62, i.val < 11 → ρ9 i = ρ i := fun i hi => by rw [hρ9, setR62_ne (by omega)]; exact hlo8 i hi
  have hlo10 : ∀ i : Fin 62, i.val < 11 → ρ10 i = ρ i := fun i hi => by rw [hρ10, setR62_ne (by omega)]; exact hlo9 i hi
  have hlo11 : ∀ i : Fin 62, i.val < 11 → ρ11 i = ρ i := fun i hi => by rw [hρ11, setR62_ne (by omega)]; exact hlo10 i hi
  have hlo12 : ∀ i : Fin 62, i.val < 11 → ρ12 i = ρ i := fun i hi => by rw [hρ12, setR62_ne (by omega)]; exact hlo11 i hi
  have hlo13 : ∀ i : Fin 62, i.val < 11 → ρ13 i = ρ i := fun i hi => by rw [hρ13, setR62_ne (by omega)]; exact hlo12 i hi
  have hz22_13 : ZeroFrom 22 ρ13 := fun i hi => by
    rw [hρ13, setR62_ne (by omega), hρ12, setR62_ne (by omega), hρ11, setR62_ne (by omega), hρ10, setR62_ne (by omega),
        hρ9, setR62_ne (by omega), hρ8, setR62_ne (by omega), hρ7, setR62_ne (by omega), hρ6, setR62_ne (by omega),
        hρ5, setR62_ne (by omega), hρ4, setR62_ne (by omega), hρ3, setR62_ne (by omega), hρ2, setR62_ne (by omega),
        hρ1, setR62_ne (by omega)]; exact hz i (by omega)
  have h13_11 : ρ13 11 = T := by
    rw [hρ13, setR62_ne (by decide), hρ12, setR62_ne (by decide), hρ11, setR62_ne (by decide), hρ10, setR62_ne (by decide),
        hρ9, setR62_ne (by decide), hρ8, setR62_ne (by decide), hρ7, setR62_ne (by decide), hρ6, setR62_ne (by decide),
        hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide),
        hρ1, setR_same, hz 11 (by decide), hTeq]; omega
  have h13_12 : ρ13 12 = ρ rNb := by
    rw [hρ13, setR62_ne (by decide), hρ12, setR62_ne (by decide), hρ11, setR62_ne (by decide), hρ10, setR62_ne (by decide),
        hρ9, setR62_ne (by decide), hρ8, setR62_ne (by decide), hρ7, setR62_ne (by decide), hρ6, setR62_ne (by decide),
        hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR_same, hlo1 rNb hNb,
        hρ1, setR62_ne (by decide), hz 12 (by decide)]; omega
  have h13_13 : ρ13 13 = ρ rKb := by
    rw [hρ13, setR62_ne (by decide), hρ12, setR62_ne (by decide), hρ11, setR62_ne (by decide), hρ10, setR62_ne (by decide),
        hρ9, setR62_ne (by decide), hρ8, setR62_ne (by decide), hρ7, setR62_ne (by decide), hρ6, setR62_ne (by decide),
        hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide), hρ3, setR_same, hlo2 rKb hKb, hρ2, setR62_ne (by decide),
        hρ1, setR62_ne (by decide), hz 13 (by decide)]; omega
  have h13_14 : ρ13 14 = ρ rAb := by
    rw [hρ13, setR62_ne (by decide), hρ12, setR62_ne (by decide), hρ11, setR62_ne (by decide), hρ10, setR62_ne (by decide),
        hρ9, setR62_ne (by decide), hρ8, setR62_ne (by decide), hρ7, setR62_ne (by decide), hρ6, setR62_ne (by decide),
        hρ5, setR62_ne (by decide), hρ4, setR_same, hlo3 rAb hAb, hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide),
        hρ1, setR62_ne (by decide), hz 14 (by decide)]; omega
  have h13_15 : ρ13 15 = ρ rCb := by
    rw [hρ13, setR62_ne (by decide), hρ12, setR62_ne (by decide), hρ11, setR62_ne (by decide), hρ10, setR62_ne (by decide),
        hρ9, setR62_ne (by decide), hρ8, setR62_ne (by decide), hρ7, setR62_ne (by decide), hρ6, setR62_ne (by decide),
        hρ5, setR_same, hlo4 rCb hCb, hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide),
        hρ1, setR62_ne (by decide), hz 15 (by decide)]; omega
  have h13_16 : ρ13 16 = ρ rQb := by
    rw [hρ13, setR62_ne (by decide), hρ12, setR62_ne (by decide), hρ11, setR62_ne (by decide), hρ10, setR62_ne (by decide),
        hρ9, setR62_ne (by decide), hρ8, setR62_ne (by decide), hρ7, setR62_ne (by decide), hρ6, setR_same, hlo5 rQb hQb,
        hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide),
        hρ1, setR62_ne (by decide), hz 16 (by decide)]; omega
  have h13_17 : ρ13 17 = ρ rP + T := by
    rw [hρ13, setR62_ne (by decide), hρ12, setR62_ne (by decide), hρ11, setR62_ne (by decide), hρ10, setR62_ne (by decide),
        hρ9, setR62_ne (by decide), hρ8, setR_same, hlo7 rT hT, hTeq, hρ7, setR_same, hlo6 rP hP,
        hρ6, setR62_ne (by decide), hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide),
        hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide), hz 17 (by decide)]; omega
  have h13_18 : ρ13 18 = W := by
    rw [hρ13, setR62_ne (by decide), hρ12, setR62_ne (by decide), hρ11, setR62_ne (by decide), hρ10, setR62_ne (by decide),
        hρ9, setR_same, hlo8 rW hW, hWeq, hρ8, setR62_ne (by decide), hρ7, setR62_ne (by decide), hρ6, setR62_ne (by decide),
        hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide),
        hρ1, setR62_ne (by decide), hz 18 (by decide)]; omega
  have h13_19 : ρ13 19 = W + 1 := by
    rw [hρ13, setR62_ne (by decide), hρ12, setR62_ne (by decide), hρ11, setR62_ne (by decide), hρ10, setR_same, hlo9 rW1 hW1, hW1eq,
        hρ9, setR62_ne (by decide), hρ8, setR62_ne (by decide), hρ7, setR62_ne (by decide), hρ6, setR62_ne (by decide),
        hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide),
        hρ1, setR62_ne (by decide), hz 19 (by decide)]; omega
  have h13_20 : ρ13 20 = T := by
    rw [hρ13, setR62_ne (by decide), hρ12, setR62_ne (by decide), hρ11, setR_same, hlo10 rT hT, hTeq,
        hρ10, setR62_ne (by decide), hρ9, setR62_ne (by decide), hρ8, setR62_ne (by decide), hρ7, setR62_ne (by decide),
        hρ6, setR62_ne (by decide), hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide),
        hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide), hz 20 (by decide)]; omega
  have h13_21 : ρ13 21 = ρ rP + T := by
    rw [hρ13, setR_same, hlo12 rT hT, hTeq, hρ12, setR_same, hlo11 rP hP,
        hρ11, setR62_ne (by decide), hρ10, setR62_ne (by decide), hρ9, setR62_ne (by decide), hρ8, setR62_ne (by decide),
        hρ7, setR62_ne (by decide), hρ6, setR62_ne (by decide), hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide),
        hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide), hz 21 (by decide)]; omega
  have s14 := emitCfSweepRevLoop_spec (m := m) (w := w) (ρ rNb) (ρ rKb) (ρ rAb) (ρ rCb) (ρ rQb) W T (ρ rP)
    hWpos hNm hKm hAm hCm hQm hPm hTm hNP hKP hAP hCP hQP
    T ρ13 pos (Nat.le_refl T) hz22_13 h13_11 h13_12 h13_13 h13_14 h13_15 h13_16 h13_17 h13_18 h13_19 h13_20 h13_21
  obtain ⟨ρ14, hρ14⟩ : ∃ x, x = setR (setR (setR ρ13 11 0) 17 (ρ rP)) 20 0 := ⟨_, rfl⟩; rw [← hρ14] at s14
  have s15 := zeroReg_spec (w := w) (21 : Fin 62) (ρ rP + T) ρ14 pos
    (by rw [hρ14, setR62_ne (by decide), setR62_ne (by decide), setR62_ne (by decide), h13_21])
  obtain ⟨ρ15, hρ15⟩ : ∃ x, x = setR ρ14 21 0 := ⟨_, rfl⟩; rw [← hρ15] at s15
  have s16 := zeroReg_spec (w := w) (19 : Fin 62) (W + 1) ρ15 pos
    (by rw [hρ15, setR62_ne (by decide), hρ14, setR62_ne (by decide), setR62_ne (by decide), setR62_ne (by decide), h13_19])
  obtain ⟨ρ16, hρ16⟩ : ∃ x, x = setR ρ15 19 0 := ⟨_, rfl⟩; rw [← hρ16] at s16
  have s17 := zeroReg_spec (w := w) (18 : Fin 62) W ρ16 pos
    (by rw [hρ16, setR62_ne (by decide), hρ15, setR62_ne (by decide), hρ14, setR62_ne (by decide), setR62_ne (by decide), setR62_ne (by decide), h13_18])
  obtain ⟨ρ17, hρ17⟩ : ∃ x, x = setR ρ16 18 0 := ⟨_, rfl⟩; rw [← hρ17] at s17
  have s18 := zeroReg_spec (w := w) (17 : Fin 62) (ρ rP) ρ17 pos
    (by rw [hρ17, setR62_ne (by decide), hρ16, setR62_ne (by decide), hρ15, setR62_ne (by decide), hρ14, setR62_ne (by decide), setR_same])
  obtain ⟨ρ18, hρ18⟩ : ∃ x, x = setR ρ17 17 0 := ⟨_, rfl⟩; rw [← hρ18] at s18
  have s19 := zeroReg_spec (w := w) (16 : Fin 62) (ρ rQb) ρ18 pos
    (by rw [hρ18, setR62_ne (by decide), hρ17, setR62_ne (by decide), hρ16, setR62_ne (by decide), hρ15, setR62_ne (by decide), hρ14, setR62_ne (by decide), setR62_ne (by decide), setR62_ne (by decide), h13_16])
  obtain ⟨ρ19, hρ19⟩ : ∃ x, x = setR ρ18 16 0 := ⟨_, rfl⟩; rw [← hρ19] at s19
  have s20 := zeroReg_spec (w := w) (15 : Fin 62) (ρ rCb) ρ19 pos
    (by rw [hρ19, setR62_ne (by decide), hρ18, setR62_ne (by decide), hρ17, setR62_ne (by decide), hρ16, setR62_ne (by decide), hρ15, setR62_ne (by decide), hρ14, setR62_ne (by decide), setR62_ne (by decide), setR62_ne (by decide), h13_15])
  obtain ⟨ρ20, hρ20⟩ : ∃ x, x = setR ρ19 15 0 := ⟨_, rfl⟩; rw [← hρ20] at s20
  have s21 := zeroReg_spec (w := w) (14 : Fin 62) (ρ rAb) ρ20 pos
    (by rw [hρ20, setR62_ne (by decide), hρ19, setR62_ne (by decide), hρ18, setR62_ne (by decide), hρ17, setR62_ne (by decide), hρ16, setR62_ne (by decide), hρ15, setR62_ne (by decide), hρ14, setR62_ne (by decide), setR62_ne (by decide), setR62_ne (by decide), h13_14])
  obtain ⟨ρ21, hρ21⟩ : ∃ x, x = setR ρ20 14 0 := ⟨_, rfl⟩; rw [← hρ21] at s21
  have s22 := zeroReg_spec (w := w) (13 : Fin 62) (ρ rKb) ρ21 pos
    (by rw [hρ21, setR62_ne (by decide), hρ20, setR62_ne (by decide), hρ19, setR62_ne (by decide), hρ18, setR62_ne (by decide), hρ17, setR62_ne (by decide), hρ16, setR62_ne (by decide), hρ15, setR62_ne (by decide), hρ14, setR62_ne (by decide), setR62_ne (by decide), setR62_ne (by decide), h13_13])
  obtain ⟨ρ22, hρ22⟩ : ∃ x, x = setR ρ21 13 0 := ⟨_, rfl⟩; rw [← hρ22] at s22
  have s23 := zeroReg_spec (w := w) (12 : Fin 62) (ρ rNb) ρ22 pos
    (by rw [hρ22, setR62_ne (by decide), hρ21, setR62_ne (by decide), hρ20, setR62_ne (by decide), hρ19, setR62_ne (by decide), hρ18, setR62_ne (by decide), hρ17, setR62_ne (by decide), hρ16, setR62_ne (by decide), hρ15, setR62_ne (by decide), hρ14, setR62_ne (by decide), setR62_ne (by decide), setR62_ne (by decide), h13_12])
  have hfin : setR ρ22 12 0 = ρ := by
    funext j
    by_cases hlt : j.val < 11
    · rw [setR62_ne (by omega), hρ22, setR62_ne (by omega), hρ21, setR62_ne (by omega), hρ20, setR62_ne (by omega),
          hρ19, setR62_ne (by omega), hρ18, setR62_ne (by omega), hρ17, setR62_ne (by omega), hρ16, setR62_ne (by omega),
          hρ15, setR62_ne (by omega), hρ14, setR62_ne (by omega), setR62_ne (by omega), setR62_ne (by omega)]
      exact hlo13 j hlt
    · rw [hz j (by omega)]
      by_cases hge : 22 ≤ j.val
      · rw [setR62_ne (by omega), hρ22, setR62_ne (by omega), hρ21, setR62_ne (by omega), hρ20, setR62_ne (by omega),
            hρ19, setR62_ne (by omega), hρ18, setR62_ne (by omega), hρ17, setR62_ne (by omega), hρ16, setR62_ne (by omega),
            hρ15, setR62_ne (by omega), hρ14, setR62_ne (by omega), setR62_ne (by omega), setR62_ne (by omega)]
        exact hz22_13 j hge
      · have hcases : j.val = 11 ∨ j.val = 12 ∨ j.val = 13 ∨ j.val = 14 ∨ j.val = 15 ∨
            j.val = 16 ∨ j.val = 17 ∨ j.val = 18 ∨ j.val = 19 ∨ j.val = 20 ∨ j.val = 21 := by omega
        rcases hcases with h | h | h | h | h | h | h | h | h | h | h
        · have : j = 11 := Fin.ext h; subst this
          rw [setR62_ne (by decide), hρ22, setR62_ne (by decide), hρ21, setR62_ne (by decide), hρ20, setR62_ne (by decide),
              hρ19, setR62_ne (by decide), hρ18, setR62_ne (by decide), hρ17, setR62_ne (by decide), hρ16, setR62_ne (by decide),
              hρ15, setR62_ne (by decide), hρ14, setR62_ne (by decide), setR62_ne (by decide), setR_same]
        · have : j = 12 := Fin.ext h; subst this; rw [setR_same]
        · have : j = 13 := Fin.ext h; subst this; rw [setR62_ne (by decide), hρ22, setR_same]
        · have : j = 14 := Fin.ext h; subst this; rw [setR62_ne (by decide), hρ22, setR62_ne (by decide), hρ21, setR_same]
        · have : j = 15 := Fin.ext h; subst this; rw [setR62_ne (by decide), hρ22, setR62_ne (by decide), hρ21, setR62_ne (by decide), hρ20, setR_same]
        · have : j = 16 := Fin.ext h; subst this; rw [setR62_ne (by decide), hρ22, setR62_ne (by decide), hρ21, setR62_ne (by decide), hρ20, setR62_ne (by decide), hρ19, setR_same]
        · have : j = 17 := Fin.ext h; subst this; rw [setR62_ne (by decide), hρ22, setR62_ne (by decide), hρ21, setR62_ne (by decide), hρ20, setR62_ne (by decide), hρ19, setR62_ne (by decide), hρ18, setR_same]
        · have : j = 18 := Fin.ext h; subst this; rw [setR62_ne (by decide), hρ22, setR62_ne (by decide), hρ21, setR62_ne (by decide), hρ20, setR62_ne (by decide), hρ19, setR62_ne (by decide), hρ18, setR62_ne (by decide), hρ17, setR_same]
        · have : j = 19 := Fin.ext h; subst this; rw [setR62_ne (by decide), hρ22, setR62_ne (by decide), hρ21, setR62_ne (by decide), hρ20, setR62_ne (by decide), hρ19, setR62_ne (by decide), hρ18, setR62_ne (by decide), hρ17, setR62_ne (by decide), hρ16, setR_same]
        · have : j = 20 := Fin.ext h; subst this
          rw [setR62_ne (by decide), hρ22, setR62_ne (by decide), hρ21, setR62_ne (by decide), hρ20, setR62_ne (by decide),
              hρ19, setR62_ne (by decide), hρ18, setR62_ne (by decide), hρ17, setR62_ne (by decide), hρ16, setR62_ne (by decide),
              hρ15, setR62_ne (by decide), hρ14, setR_same]
        · have : j = 21 := Fin.ext h; subst this; rw [setR62_ne (by decide), hρ22, setR62_ne (by decide), hρ21, setR62_ne (by decide), hρ20, setR62_ne (by decide), hρ19, setR62_ne (by decide), hρ18, setR62_ne (by decide), hρ17, setR62_ne (by decide), hρ16, setR62_ne (by decide), hρ15, setR_same]
  rw [hfin] at s23
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6
    (runs_seq s7 (runs_seq s8 (runs_seq s9 (runs_seq s10 (runs_seq s11 (runs_seq s12
      (runs_seq s13 (runs_seq s14 (runs_seq s15 (runs_seq s16 (runs_seq s17 (runs_seq s18
        (runs_seq s19 (runs_seq s20 (runs_seq s21 (runs_seq s22 s23)))))))))))))))))))))
  simp only [List.nil_append, List.append_nil] at hseq
  rw [hTeq, hlo1 rNb hNb, hlo2 rKb hKb, hlo3 rAb hAb, hlo4 rCb hCb, hlo5 rQb hQb,
      hlo6 rP hP, hlo7 rT hT, hTeq, hlo8 rW hW, hWeq, hlo9 rW1 hW1, hW1eq, hlo10 rT hT, hTeq, hlo11 rP hP, hlo12 rT hT, hTeq] at hseq
  unfold emitCfSweepRevPart
  refine runs_mono ?_ hseq
  clear hseq s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23
  exact cfSweepRev_wrap_le m _ _ _ _ _ _ _ _ _ _ _ hTm (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Middle OR-reduction [AG.x out] ++ isZeroG p out T (p + T) on Stmt 61 (Tier 0 = 0..10, ZeroFrom 11). -/
private def emitCfSweepMidPart (rOut rT rP : Fin 62) : Stmt 61 :=
  .seq (addCopies rP 12 25 1)
  (.seq (addCopies rOut 13 25 1)
  (.seq (addCopies rT 14 25 1)
  (.seq (addCopies rP 15 25 1)
  (.seq (addCopies rT 15 25 1)
  (.seq (liftStmt (by decide : 37 ≤ 61) (shiftStmt 12 (.seq (emitXOff 1 0) (emitIsZeroAt 0 1 2 3))))
  (.seq (zeroReg 15)
  (.seq (zeroReg 14)
  (.seq (zeroReg 13)
        (zeroReg 12)))))))))

private theorem cfSweepMid_wrap_le (m T r1 r2 r3 r4 : Nat)
    (h1 : r1 ≤ m) (h2 : r2 ≤ m) (h3 : r3 ≤ m) (h4 : r4 ≤ m) :
    1 * (16 * r1 + 10) + 1 + (1 * (16 * r2 + 10) + 1 + (1 * (16 * r3 + 10) + 1 +
    (1 * (16 * r1 + 10) + 1 + (1 * (16 * r3 + 10) + 1 +
    (162 * m + 50 + (T * (768 * m + 120) + 1500 * m + 600) +
    (6 * r4 + 2 + (6 * r3 + 2 + (6 * r2 + 2 + (6 * r1 + 2))))))))) ≤
    T * (768 * m + 120) + 1800 * m + 750 := by omega

private theorem emitCfSweepMidPart_spec {m : Nat} {w : List OutSym}
    (rOut rT rP : Fin 62) (hOut : rOut.val < 11) (hT : rT.val < 11) (hP : rP.val < 11)
    (T : Nat) (ρ : Regs 61) (pos : Nat) (hz : ZeroFrom 11 ρ)
    (hTeq : ρ rT = T) (hTpos : 1 ≤ T)
    (hOutm : ρ rOut < m) (hPm : ρ rP + 2 * T ≤ m)
    (hOutP : ρ rOut < ρ rP ∨ ρ rP + 2 * T ≤ ρ rOut) :
    Runs w (emitCfSweepMidPart rOut rT rP) ρ pos ρ pos
      (T * (768 * m + 120) + 1800 * m + 750)
      (encodeQuantumGates (compile m ([AG.x (ρ rOut)] ++ isZeroG (ρ rP) (ρ rOut) T (ρ rP + T)))) := by
  have s1 := addCopies_spec (w := w) rP 12 25 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (by decide) 1 ρ pos (hz 25 (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 12 (ρ 12 + 1 * ρ rP) := ⟨_, rfl⟩; rw [← hρ1] at s1
  have s2 := addCopies_spec (w := w) rOut 13 25 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (by decide) 1 ρ1 pos
    (by rw [hρ1, setR62_ne (by decide)]; exact hz 25 (by decide))
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 13 (ρ1 13 + 1 * ρ1 rOut) := ⟨_, rfl⟩; rw [← hρ2] at s2
  have s3 := addCopies_spec (w := w) rT 14 25 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (by decide) 1 ρ2 pos
    (by rw [hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]; exact hz 25 (by decide))
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 14 (ρ2 14 + 1 * ρ2 rT) := ⟨_, rfl⟩; rw [← hρ3] at s3
  have s4 := addCopies_spec (w := w) rP 15 25 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (by decide) 1 ρ3 pos
    (by rw [hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]; exact hz 25 (by decide))
  obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 15 (ρ3 15 + 1 * ρ3 rP) := ⟨_, rfl⟩; rw [← hρ4] at s4
  have s5 := addCopies_spec (w := w) rT 15 25 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (by decide) 1 ρ4 pos
    (by rw [hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]; exact hz 25 (by decide))
  obtain ⟨ρ5, hρ5⟩ : ∃ x, x = setR ρ4 15 (ρ4 15 + 1 * ρ4 rT) := ⟨_, rfl⟩; rw [← hρ5] at s5
  have h1_Out : ρ1 rOut = ρ rOut := by rw [hρ1, setR62_ne (by omega)]
  have h2_T : ρ2 rT = T := by rw [hρ2, setR62_ne (by omega), hρ1, setR62_ne (by omega), hTeq]
  have h3_P : ρ3 rP = ρ rP := by rw [hρ3, setR62_ne (by omega), hρ2, setR62_ne (by omega), hρ1, setR62_ne (by omega)]
  have h4_T : ρ4 rT = T := by rw [hρ4, setR62_ne (by omega), hρ3, setR62_ne (by omega), h2_T]
  have h5_lo : ∀ i : Fin 62, i.val < 11 → ρ5 i = ρ i := fun i hi => by
    rw [hρ5, setR62_ne (by omega), hρ4, setR62_ne (by omega), hρ3, setR62_ne (by omega), hρ2, setR62_ne (by omega), hρ1, setR62_ne (by omega)]
  have h5_z16 : ZeroFrom 16 ρ5 := fun i hi => by
    rw [hρ5, setR62_ne (by omega), hρ4, setR62_ne (by omega), hρ3, setR62_ne (by omega), hρ2, setR62_ne (by omega), hρ1, setR62_ne (by omega)]
    exact hz i (by omega)
  have h5_12 : ρ5 12 = ρ rP := by
    rw [hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR_same, hz 12 (by decide)]; omega
  have h5_13 : ρ5 13 = ρ rOut := by
    rw [hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR_same, h1_Out, hρ1, setR62_ne (by decide), hz 13 (by decide)]; omega
  have h5_14 : ρ5 14 = T := by
    rw [hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide), hρ3, setR_same, h2_T, hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide), hz 14 (by decide)]; omega
  have h5_15 : ρ5 15 = ρ rP + T := by
    rw [hρ5, setR_same, h4_T, hρ4, setR_same, h3_P, hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide), hz 15 (by decide)]; omega
  let σ37 : Regs 37 := fun i => ρ5 (liftReg (by decide : 37 ≤ 61) i)
  let σ25 : Regs 25 := fun i => σ37 (shiftReg 12 25 i)
  have hσ25_z : ZeroFrom 14 σ25 := fun i hi => h5_z16 ⟨12 + i.val, by omega⟩ (by dsimp; omega)
  have h6a := emitXOff_spec (m := m) (w := w) 1 (by decide) 0 σ25 pos hσ25_z (by show ρ5 13 + 0 < m; rw [h5_13]; omega)
  have h6b := emitIsZeroAt_spec (m := m) (w := w) 0 1 2 3 (by decide) (by decide) (by decide) (by decide)
    σ25 pos hσ25_z
    (by show 1 ≤ ρ5 14; rw [h5_14]; exact hTpos)
    (by show ρ5 12 + ρ5 14 ≤ m; rw [h5_12, h5_14]; omega)
    (by show ρ5 15 + ρ5 14 ≤ m; rw [h5_15, h5_14]; omega)
    (by show ρ5 13 < m; rw [h5_13]; exact hOutm)
    (by show ρ5 12 + ρ5 14 ≤ ρ5 15 ∨ ρ5 15 + ρ5 14 ≤ ρ5 12; rw [h5_12, h5_14, h5_15]; exact Or.inl (by omega))
    (by show ρ5 15 + (ρ5 14 - 1) ≠ ρ5 13; rw [h5_15, h5_14, h5_13]; omega)
  have hσ_eq : σ25 0 = ρ rP ∧ σ25 1 = ρ rOut ∧ σ25 2 = T ∧ σ25 3 = ρ rP + T := ⟨h5_12, h5_13, h5_14, h5_15⟩
  rw [hσ_eq.2.1, Nat.add_zero] at h6a
  rw [hσ_eq.1, hσ_eq.2.1, hσ_eq.2.2.1, hσ_eq.2.2.2] at h6b
  have s6'' := runs_seq h6a h6b
  rw [← encodeQuantumGates_compile_append] at s6''
  have s6' := runs_shiftStmt_self (d := 12) s6'' σ37 (fun _ => rfl)
  have s6 := runs_liftStmt_self (by decide : 37 ≤ 61) s6' ρ5 (fun _ => rfl)
  have s7 := zeroReg_spec (w := w) (15 : Fin 62) (ρ rP + T) ρ5 pos h5_15
  obtain ⟨ρ7, hρ7⟩ : ∃ x, x = setR ρ5 15 0 := ⟨_, rfl⟩; rw [← hρ7] at s7
  have s8 := zeroReg_spec (w := w) (14 : Fin 62) T ρ7 pos (by rw [hρ7, setR62_ne (by decide), h5_14])
  obtain ⟨ρ8, hρ8⟩ : ∃ x, x = setR ρ7 14 0 := ⟨_, rfl⟩; rw [← hρ8] at s8
  have s9 := zeroReg_spec (w := w) (13 : Fin 62) (ρ rOut) ρ8 pos (by rw [hρ8, setR62_ne (by decide), hρ7, setR62_ne (by decide), h5_13])
  obtain ⟨ρ9, hρ9⟩ : ∃ x, x = setR ρ8 13 0 := ⟨_, rfl⟩; rw [← hρ9] at s9
  have s10 := zeroReg_spec (w := w) (12 : Fin 62) (ρ rP) ρ9 pos (by rw [hρ9, setR62_ne (by decide), hρ8, setR62_ne (by decide), hρ7, setR62_ne (by decide), h5_12])
  have hfin : setR ρ9 12 0 = ρ := by
    funext j
    by_cases hlt : j.val < 11
    · rw [setR62_ne (by omega), hρ9, setR62_ne (by omega), hρ8, setR62_ne (by omega), hρ7, setR62_ne (by omega)]; exact h5_lo j hlt
    · rw [hz j (by omega)]
      by_cases hge : 16 ≤ j.val
      · rw [setR62_ne (by omega), hρ9, setR62_ne (by omega), hρ8, setR62_ne (by omega), hρ7, setR62_ne (by omega)]; exact h5_z16 j hge
      · have hcases : j.val = 11 ∨ j.val = 12 ∨ j.val = 13 ∨ j.val = 14 ∨ j.val = 15 := by omega
        rcases hcases with h | h | h | h | h
        · have : j = 11 := Fin.ext h; subst this
          rw [setR62_ne (by decide), hρ9, setR62_ne (by decide), hρ8, setR62_ne (by decide), hρ7, setR62_ne (by decide),
              hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]
          exact hz 11 (by decide)
        · have : j = 12 := Fin.ext h; subst this; rw [setR_same]
        · have : j = 13 := Fin.ext h; subst this; rw [setR62_ne (by decide), hρ9, setR_same]
        · have : j = 14 := Fin.ext h; subst this; rw [setR62_ne (by decide), hρ9, setR62_ne (by decide), hρ8, setR_same]
        · have : j = 15 := Fin.ext h; subst this; rw [setR62_ne (by decide), hρ9, setR62_ne (by decide), hρ8, setR62_ne (by decide), hρ7, setR_same]
  rw [hfin] at s10
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5
    (runs_seq s6 (runs_seq s7 (runs_seq s8 (runs_seq s9 s10))))))))
  simp only [List.nil_append, List.append_nil] at hseq
  rw [h1_Out, h2_T, h3_P, h4_T] at hseq
  unfold emitCfSweepMidPart
  refine runs_mono ?_ hseq
  clear hseq s1 s2 s3 s4 s5 s6 s6' s6'' h6a h6b s7 s8 s9 s10
  exact cfSweepMid_wrap_le m T _ _ _ _ (by omega) (by omega) (by omega) (by omega)

/-- State-preserving cfSweepWitnessG emitter (Stmt 61, Tier 0 = 0..10, ZeroFrom 11). -/
def emitCfSweepWitnessAt (rNb rKb rAb rCb rQb rOut rW rW1 rT rP : Fin 62) : Stmt 61 :=
  .seq (emitCfSweepFwdPart rNb rKb rAb rCb rQb rW rW1 rT rP)
  (.seq (emitCfSweepMidPart rOut rT rP)
        (emitCfSweepRevPart rNb rKb rAb rCb rQb rW rW1 rT rP))

theorem emitCfSweepWitnessAt_spec {m : Nat} {w : List OutSym}
    (rNb rKb rAb rCb rQb rOut rW rW1 rT rP : Fin 62)
    (hNb : rNb.val < 11) (hKb : rKb.val < 11) (hAb : rAb.val < 11)
    (hCb : rCb.val < 11) (hQb : rQb.val < 11) (hOut : rOut.val < 11)
    (hW : rW.val < 11) (hW1 : rW1.val < 11) (hT : rT.val < 11) (hP : rP.val < 11)
    (ρ : Regs 61) (pos : Nat) (hz : ZeroFrom 11 ρ)
    (hW1eq : ρ rW1 = ρ rW + 1) (hWpos : 1 ≤ ρ rW) (hTpos : 1 ≤ ρ rT)
    (hNm : ρ rNb + (ρ rW + 1) ≤ m) (hKm : ρ rKb + (ρ rW + 1) ≤ m) (hAm : ρ rAb + (ρ rW + 1) ≤ m)
    (hCm : ρ rCb + (ρ rW + 1) ≤ m) (hQm : ρ rQb + (ρ rW + 1) ≤ m)
    (hOutm : ρ rOut < m) (hPm : ρ rP + cfSweepSize (ρ rW) (ρ rT) ≤ m) (hTm : ρ rT ≤ m)
    (hNP : Out (ρ rNb) (ρ rW + 1) (ρ rP) (cfSweepSize (ρ rW) (ρ rT)))
    (hKP : Out (ρ rKb) (ρ rW + 1) (ρ rP) (cfSweepSize (ρ rW) (ρ rT)))
    (hAP : Out (ρ rAb) (ρ rW + 1) (ρ rP) (cfSweepSize (ρ rW) (ρ rT)))
    (hCP : Out (ρ rCb) (ρ rW + 1) (ρ rP) (cfSweepSize (ρ rW) (ρ rT)))
    (hQP : Out (ρ rQb) (ρ rW + 1) (ρ rP) (cfSweepSize (ρ rW) (ρ rT)))
    (hOutP : ρ rOut < ρ rP ∨ ρ rP + cfSweepSize (ρ rW) (ρ rT) ≤ ρ rOut) :
    Runs w (emitCfSweepWitnessAt rNb rKb rAb rCb rQb rOut rW rW1 rT rP) ρ pos ρ pos
      (ρ rT * (2 * cfStepCost (ρ rW) (ρ rT) m + 768 * m + 140) + 2500 * m + 1300)
      (encodeQuantumGates (compile m
        (cfSweepWitnessG (ρ rNb) (ρ rKb) (ρ rAb) (ρ rCb) (ρ rQb) (ρ rOut) (ρ rW) (ρ rT) (ρ rP)))) := by
  generalize hWeq : ρ rW = W
  generalize hTeq : ρ rT = T
  rw [hWeq] at hW1eq hWpos hNm hKm hAm hCm hQm hPm hNP hKP hAP hCP hQP hOutP
  rw [hTeq] at hTpos hPm hTm hNP hKP hAP hCP hQP hOutP
  have hsws : cfSweepSize W T = T + (T + cfStepSize W T) := rfl
  have s1 := emitCfSweepFwdPart_spec (m := m) (w := w) rNb rKb rAb rCb rQb rW rW1 rT rP
    hNb hKb hAb hCb hQb hW hW1 hT hP W T ρ pos hz hWeq hW1eq hTeq hWpos hNm hKm hAm hCm hQm hPm hTm hNP hKP hAP hCP hQP
  have s2 := emitCfSweepMidPart_spec (m := m) (w := w) rOut rT rP hOut hT hP T ρ pos hz hTeq hTpos hOutm (by omega)
    (hOutP.elim (fun h => Or.inl h) (fun h => Or.inr (by omega)))
  have s3 := emitCfSweepRevPart_spec (m := m) (w := w) rNb rKb rAb rCb rQb rW rW1 rT rP
    hNb hKb hAb hCb hQb hW hW1 hT hP W T ρ pos hz hWeq hW1eq hTeq hWpos hNm hKm hAm hCm hQm hPm hTm hNP hKP hAP hCP hQP
  have hseq := runs_seq s1 (runs_seq s2 s3)
  have hout :
      encodeQuantumGates (compile m (cfSweepFwd (ρ rNb) (ρ rKb) (ρ rAb) (ρ rCb) (ρ rQb) W T (ρ rP) T)) ++
      (encodeQuantumGates (compile m ([AG.x (ρ rOut)] ++ isZeroG (ρ rP) (ρ rOut) T (ρ rP + T))) ++
       encodeQuantumGates (compile m (cfSweepFwd (ρ rNb) (ρ rKb) (ρ rAb) (ρ rCb) (ρ rQb) W T (ρ rP) T).reverse)) =
      encodeQuantumGates (compile m (cfSweepWitnessG (ρ rNb) (ρ rKb) (ρ rAb) (ρ rCb) (ρ rQb) (ρ rOut) W T (ρ rP))) := by
    unfold cfSweepWitnessG; simp only [encodeQuantumGates_compile_append, List.append_assoc]
  rw [hout] at hseq
  unfold emitCfSweepWitnessAt
  refine runs_mono ?_ hseq
  have hmul : T * (cfStepCost W T m + 10) + T * (768 * m + 120) + T * (cfStepCost W T m + 10) =
      T * (2 * cfStepCost W T m + 768 * m + 140) := by
    rw [← Nat.mul_add, ← Nat.mul_add]; apply congrArg (T * ·); omega
  have hfin : ∀ A B D : Nat, A + B + A = D →
      A + 260 * m + 160 + (B + 1800 * m + 750 + (A + 310 * m + 180)) ≤ D + 2500 * m + 1300 := by
    clear hmul hseq s1 s2 s3; intros; omega
  exact hfin _ _ _ hmul

/-! ## 4. End-to-end `PUniformQuantum` for `shorHalfWitnessFamily` and `cfSweepWitnessFamily` -/

private theorem runs_liftStmt_setR {k1 k2 : Nat} (h : k1 ≤ k2) {w : List OutSym} {s : Stmt k1}
    {σ : Regs k1} {r : Fin (k1 + 1)} {v p0 p1 b : Nat} {o : List OutSym}
    (hr : Runs w s σ p0 (setR σ r v) p1 b o) (ρ : Regs k2)
    (hρ : ∀ i : Fin (k1 + 1), ρ (liftReg h i) = σ i) :
    Runs w (liftStmt h s) ρ p0 (setR ρ (liftReg h r) v) p1 b o := by
  obtain ⟨c, hc, ex⟩ := hr
  have he := exec_liftStmt h ex ρ hρ
  have hEq : patchLo h ρ (setR σ r v) = setR ρ (liftReg h r) v := by
    funext j; dsimp only [patchLo]; split
    · next hj =>
      by_cases hjr : j.val = r.val
      · have h1 : (⟨j.val, hj⟩ : Fin (k1 + 1)) = r := Fin.ext hjr
        have h2 : j = liftReg h r := Fin.ext hjr
        rw [h1, h2, setR_same, setR_same]
      · have h1 : (⟨j.val, hj⟩ : Fin (k1 + 1)) ≠ r := fun e => hjr (congrArg Fin.val e)
        have h2 : j ≠ liftReg h r := fun e => hjr (congrArg Fin.val e)
        rw [setR_other _ _ h1, setR_other _ _ h2]
        exact (hρ ⟨j.val, hj⟩).symm
    · next hj =>
      have h2 : j ≠ liftReg h r := fun e => hj (by rw [e]; exact r.isLt)
      rw [setR_other _ _ h2]
  rw [hEq] at he; exact ⟨c, hc, he⟩

/-- Polynomial upper bound on `shorHalfSize w`. -/
theorem shorHalfSize_le (w : Nat) : shorHalfSize w ≤ 165 * (w + 1) ^ 3 := by
  have hsq : (w + 1) ^ 2 = (w + 1) * (w + 1) := by rw [Nat.pow_two]
  have hcu : (w + 1) ^ 3 = (w + 1) * ((w + 1) * (w + 1)) := by
    rw [Nat.pow_succ, Nat.pow_two, Nat.mul_comm _ (w + 1)]
  have h12 : w + 1 ≤ (w + 1) ^ 2 := by
    rw [hsq]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos w)
  have h13 : w + 1 ≤ (w + 1) ^ 3 := by
    have h23 : (w + 1) ^ 2 ≤ (w + 1) ^ 3 := by
      rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos w)
    exact Nat.le_trans h12 h23
  have h03 : 1 ≤ (w + 1) ^ 3 := Nat.le_trans (Nat.succ_pos w) h13
  have hmps : mpStepSize w ≤ 37 * (w + 1) ^ 2 := by
    rw [mpStepSize_closed]
    have h1 : 26 * (w + 1) + 8 ≤ 34 * (w + 1) := by omega
    have h2 : (w + 1) * (26 * (w + 1) + 8) ≤ (w + 1) * (34 * (w + 1)) := Nat.mul_le_mul_left _ h1
    have h3 : (w + 1) * (34 * (w + 1)) = 34 * (w + 1) ^ 2 := by
      rw [hsq, ← Nat.mul_assoc, Nat.mul_comm (w + 1) 34, Nat.mul_assoc]
    omega
  have hmp : mpSize w w ≤ 39 * (w + 1) ^ 3 := by
    rw [mpSize_self_eq]
    have h1 : w * mpStepSize w ≤ (w + 1) * (37 * (w + 1) ^ 2) :=
      Nat.mul_le_mul (Nat.le_succ w) hmps
    have h2 : (w + 1) * (37 * (w + 1) ^ 2) = 37 * (w + 1) ^ 3 := by
      rw [hsq, hcu, ← Nat.mul_assoc, Nat.mul_comm (w + 1) 37, Nat.mul_assoc]
    omega
  have hgw := gcdWitnessSize_le w
  have hd1 := dec1Size_closed w
  have hshs : shorHalfSize w = 2 * (w + 1) + mpSize w w + dec1Size w + gcdWitnessSize w := rfl
  omega

/-- Generic degree-6 polynomial step-bound helper. -/
private theorem poly6_bound (k m C1 C2 C3 C4 C5 C6 C7 C8 B K M P : Nat)
    (hk : k ≤ K * P) (hm : m ≤ M * P ^ 3) (hP : 1 ≤ P)
    (hcoef : K * (K * (K * (C1 * M + C2) + (C3 * M + C4)) + (C5 * M + C6)) + (C7 * M + C8) ≤ B) :
    k * (k * (k * (C1 * m + C2) + C3 * m + C4) + C5 * m + C6) + C7 * m + C8 ≤ B * P ^ 6 := by
  have hP3 : 1 ≤ P ^ 3 := Nat.one_le_pow 3 P hP
  have hP4 : P ^ 3 ≤ P ^ 4 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ hP
  have hP5 : P ^ 4 ≤ P ^ 5 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ hP
  have hP6 : P ^ 5 ≤ P ^ 6 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ hP
  have hP36 : P ^ 3 ≤ P ^ 6 := Nat.le_trans hP4 (Nat.le_trans hP5 hP6)
  have hlin : ∀ c1 c2 : Nat, c1 * m + c2 ≤ (c1 * M + c2) * P ^ 3 := fun c1 c2 => by
    calc c1 * m + c2
      _ ≤ c1 * (M * P ^ 3) + c2 * P ^ 3 :=
          Nat.add_le_add (Nat.mul_le_mul_left c1 hm) (Nat.le_mul_of_pos_right c2 hP3)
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
    have a1 : k * (k * (C1 * m + C2) + C3 * m + C4) ≤
        (K * (K * (C1 * M + C2) + (C3 * M + C4))) * P ^ 5 := by
      calc k * (k * (C1 * m + C2) + C3 * m + C4)
        _ = k * (k * (C1 * m + C2) + (C3 * m + C4)) := by rw [Nat.add_assoc]
        _ ≤ (K * P) * ((K * (C1 * M + C2) + (C3 * M + C4)) * P ^ 4) := Nat.mul_le_mul hk hL1
        _ = (K * (K * (C1 * M + C2) + (C3 * M + C4))) * (P ^ 4 * P) := by
          simp only [Nat.mul_assoc]
          rw [Nat.mul_comm P ((K * (C1 * M + C2) + (C3 * M + C4)) * P ^ 4), Nat.mul_assoc]
        _ = (K * (K * (C1 * M + C2) + (C3 * M + C4))) * P ^ 5 := by rw [← Nat.pow_succ]
    have a2 : C5 * m + C6 ≤ (C5 * M + C6) * P ^ 5 :=
      Nat.le_trans (hlin C5 C6) (Nat.mul_le_mul_left _ (Nat.le_trans hP4 hP5))
    calc k * (k * (C1 * m + C2) + C3 * m + C4) + (C5 * m + C6)
      _ ≤ (K * (K * (C1 * M + C2) + (C3 * M + C4))) * P ^ 5 + (C5 * M + C6) * P ^ 5 :=
          Nat.add_le_add a1 a2
      _ = (K * (K * (C1 * M + C2) + (C3 * M + C4)) + (C5 * M + C6)) * P ^ 5 := (Nat.add_mul _ _ _).symm
  have hL3 : k * (k * (k * (C1 * m + C2) + C3 * m + C4) + C5 * m + C6) ≤
      (K * (K * (K * (C1 * M + C2) + (C3 * M + C4)) + (C5 * M + C6))) * P ^ 6 := by
    calc k * (k * (k * (C1 * m + C2) + C3 * m + C4) + C5 * m + C6)
      _ = k * (k * (k * (C1 * m + C2) + C3 * m + C4) + (C5 * m + C6)) := by rw [Nat.add_assoc]
      _ ≤ (K * P) * ((K * (K * (C1 * M + C2) + (C3 * M + C4)) + (C5 * M + C6)) * P ^ 5) :=
          Nat.mul_le_mul hk hL2
      _ = (K * (K * (K * (C1 * M + C2) + (C3 * M + C4)) + (C5 * M + C6))) * (P ^ 5 * P) := by
        simp only [Nat.mul_assoc]
        rw [Nat.mul_comm P ((K * (K * (C1 * M + C2) + (C3 * M + C4)) + (C5 * M + C6)) * P ^ 5),
            Nat.mul_assoc]
      _ = (K * (K * (K * (C1 * M + C2) + (C3 * M + C4)) + (C5 * M + C6))) * P ^ 6 := by
        rw [← Nat.pow_succ]
  have hL4 : C7 * m + C8 ≤ (C7 * M + C8) * P ^ 6 :=
    Nat.le_trans (hlin C7 C8) (Nat.mul_le_mul_left _ hP36)
  calc k * (k * (k * (C1 * m + C2) + C3 * m + C4) + C5 * m + C6) + C7 * m + C8
    _ = k * (k * (k * (C1 * m + C2) + C3 * m + C4) + C5 * m + C6) + (C7 * m + C8) := by
        rw [Nat.add_assoc]
    _ ≤ (K * (K * (K * (C1 * M + C2) + (C3 * M + C4)) + (C5 * M + C6))) * P ^ 6 +
        (C7 * M + C8) * P ^ 6 := Nat.add_le_add hL3 hL4
    _ = (K * (K * (K * (C1 * M + C2) + (C3 * M + C4)) + (C5 * M + C6)) + (C7 * M + C8)) * P ^ 6 :=
        (Nat.add_mul _ _ _).symm
    _ ≤ B * P ^ 6 := Nat.mul_le_mul_right _ hcoef

/-! ### Stmt 37 size helpers used by `addShorHalfSize37`

These combinators are private in `Stage4RMEmitGcdWitnessFull`, so this module
carries a local copy. They add `gcdSize` / `divCheckSize` into a destination
register using the same scratch layout (`12`, `13`, `15`). -/

private theorem fin38_ne_of_lt {a b : Fin 38} (h : a.val < b.val) : a ≠ b :=
  Fin.ne_of_val_ne (Nat.ne_of_lt h)

private theorem setR38_ne {ρ : Regs 37} {r i : Fin 38} {v : Nat}
    (h : i.val ≠ r.val) : setR ρ r v i = ρ i :=
  setR_other ρ v (Fin.ne_of_val_ne h)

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


/-- Add `shorHalfSize W` into register `rDst` (`< 10`) on `Stmt 37`, given `ρ rW = W`,
    `ρ rW1 = W + 1`, and `ZeroFrom 12 ρ`. -/
private def addShorHalfSize37 (rW rW1 rDst : Fin 38) : Stmt 37 :=
  .seq (addCopies rW1 rDst 15 9)
  (.seq (addIncs rDst 2)
  (.seq (addMpSize37 rW rW1 rDst)
  (.seq (addGcdSize rW1 rDst)
        (addDivCheckSize rW1 rDst))))

/-- Linearized cost bound for `addShorHalfSize37`. The quadratic pieces are
    compared first; the leftover linear terms are then discharged by `omega`. -/
private theorem addShorHalfSize37_cost_le (W m : Nat) (hW : W + 1 ≤ m) (hm : 19 ≤ m) :
    9 * (16 * (W + 1) + 10) + 1 + (2 * 2 + 1 +
      ((W + 1) * ((W + 1) * 620 + 20 * m + 40) + 620 * m + 650 +
        ((W + 1) * (350 * m + 250) + 290 * m + 220 +
          ((W + 1) * (90 * m + 70) + 240 * m + 200)))) ≤
    (W + 1) * (1080 * m + 360) + 1300 * m + 1200 := by
  have hmp0 : (W + 1) * 620 + 20 * m + 40 ≤ 640 * m + 40 := by
    have : (W + 1) * 620 ≤ m * 620 := Nat.mul_le_mul_right 620 hW
    omega
  have hmp : (W + 1) * ((W + 1) * 620 + 20 * m + 40) ≤ (W + 1) * (640 * m + 40) :=
    Nat.mul_le_mul_left _ hmp0
  have hsum : (W + 1) * (640 * m + 40) + (W + 1) * (350 * m + 250) + (W + 1) * (90 * m + 70) =
      (W + 1) * (1080 * m + 360) := by
    rw [← Nat.mul_add, ← Nat.mul_add]
    apply congrArg ((W + 1) * ·)
    omega
  have hquad :
      (W + 1) * ((W + 1) * 620 + 20 * m + 40) + (W + 1) * (350 * m + 250) + (W + 1) * (90 * m + 70) ≤
        (W + 1) * (1080 * m + 360) := by
    have := Nat.add_le_add (Nat.add_le_add hmp (Nat.le_refl ((W + 1) * (350 * m + 250))))
      (Nat.le_refl ((W + 1) * (90 * m + 70)))
    exact Nat.le_trans this (Nat.le_of_eq hsum)
  have h9 : 9 * (16 * (W + 1) + 10) = 144 * W + 234 := by
    calc 9 * (16 * (W + 1) + 10)
        = 9 * (16 * (W + 1)) + 9 * 10 := Nat.mul_add _ _ _
      _ = 144 * (W + 1) + 90 := by rw [← Nat.mul_assoc]
      _ = 144 * W + 144 + 90 := by rw [Nat.mul_add, Nat.mul_one]
      _ = 144 * W + 234 := by omega
  have hleft : 144 * W + 234 + 1 + 5 + 620 * m + 650 + 290 * m + 220 + 240 * m + 200 ≤ 1300 * m + 1200 := by
    have hWm : W ≤ m := Nat.le_trans (Nat.le_succ W) hW
    have : 144 * W ≤ 144 * m := Nat.mul_le_mul_left 144 hWm
    omega
  have hL :
      9 * (16 * (W + 1) + 10) + 1 + (2 * 2 + 1 +
        ((W + 1) * ((W + 1) * 620 + 20 * m + 40) + 620 * m + 650 +
          ((W + 1) * (350 * m + 250) + 290 * m + 220 +
            ((W + 1) * (90 * m + 70) + 240 * m + 200)))) =
      (144 * W + 234 + 1 + 5 + 620 * m + 650 + 290 * m + 220 + 240 * m + 200) +
        ((W + 1) * ((W + 1) * 620 + 20 * m + 40) + (W + 1) * (350 * m + 250) + (W + 1) * (90 * m + 70)) := by
    rw [h9]; omega
  rw [hL]
  have hR : 1300 * m + 1200 + (W + 1) * (1080 * m + 360) =
      (W + 1) * (1080 * m + 360) + 1300 * m + 1200 := by omega
  exact Nat.le_trans (Nat.add_le_add hleft hquad) (Nat.le_of_eq hR)

private theorem addShorHalfSize37_spec {m : Nat} {w : List OutSym} (rW rW1 rDst : Fin 38)
    (hW : rW.val < 10) (hW1 : rW1.val < 10) (hDst : rDst.val < 10)
    (hWD : rW ≠ rDst) (hW1D : rW1 ≠ rDst)
    (W : Nat) (ρ : Regs 37) (pos : Nat) (hz : ZeroFrom 10 ρ)
    (hWeq : ρ rW = W) (hW1eq : ρ rW1 = W + 1)
    (hSHm : shorHalfSize W ≤ m) (hm19 : 19 ≤ m) :
    Runs w (addShorHalfSize37 rW rW1 rDst) ρ pos (setR ρ rDst (ρ rDst + shorHalfSize W)) pos
      ((W + 1) * (1080 * m + 360) + 1300 * m + 1200) [] := by
  have hshs : shorHalfSize W = 2 * (W + 1) + mpSize W W + dec1Size W + gcdWitnessSize W := rfl
  have hd1 := dec1Size_closed W
  have hgws : gcdWitnessSize W = (W + 1) + gcdSize W + divCheckSize W := rfl
  have hgs : gcdSize W = 4 * (W + 1) + 1 + 2 * (W + 1) * euSize W := rfl
  have hSHm' : 2 * (W + 1) + mpSize W W + dec1Size W + gcdWitnessSize W ≤ m := by
    rwa [← hshs]
  have hMpm : mpSize W W ≤ m := by
    have : mpSize W W ≤ 2 * (W + 1) + mpSize W W + dec1Size W + gcdWitnessSize W := by omega
    exact Nat.le_trans this hSHm'
  have hW1m : W + 1 ≤ m := by
    have : W + 1 ≤ 2 * (W + 1) + mpSize W W + dec1Size W + gcdWitnessSize W := by omega
    exact Nat.le_trans this hSHm'
  have hEuM : euSize W ≤ m := by
    have h1 : euSize W ≤ 2 * (W + 1) * euSize W := Nat.le_mul_of_pos_left _ (by omega)
    have h2 : 2 * (W + 1) * euSize W ≤ gcdSize W := by rw [hgs]; omega
    have h3 : gcdSize W ≤ gcdWitnessSize W := by rw [hgws]; omega
    have h4 : gcdWitnessSize W ≤ 2 * (W + 1) + mpSize W W + dec1Size W + gcdWitnessSize W := by omega
    exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_trans h3 (Nat.le_trans h4 hSHm')))
  have s1 := addCopies_spec (w := w) rW1 rDst 15 hW1D (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega))
    9 ρ pos (hz 15 (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ rDst (ρ rDst + 9 * ρ rW1) := ⟨_, rfl⟩; rw [← hρ1] at s1
  have s2 := addIncs_spec (w := w) rDst 2 ρ1 pos
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 rDst (ρ1 rDst + 2) := ⟨_, rfl⟩; rw [← hρ2] at s2
  have h2_W : ρ2 rW = W := by rw [hρ2, setR_other _ _ hWD, hρ1, setR_other _ _ hWD, hWeq]
  have h2_W1 : ρ2 rW1 = W + 1 := by rw [hρ2, setR_other _ _ hW1D, hρ1, setR_other _ _ hW1D, hW1eq]
  have h2_z10 : ZeroFrom 10 ρ2 := fun i hi => by
    rw [hρ2, setR_ne (by show rDst.val ≠ i.val; omega), hρ1, setR_ne (by show rDst.val ≠ i.val; omega)]
    exact hz i hi
  have s3 := addMpSize37_spec (m := m) (w := w) rW rW1 rDst hW hW1 hDst hWD hW1D W ρ2 pos h2_z10 h2_W h2_W1 hMpm
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 rDst (ρ2 rDst + mpSize W W) := ⟨_, rfl⟩; rw [← hρ3] at s3
  have h3_W1 : ρ3 rW1 = W + 1 := by rw [hρ3, setR_other _ _ hW1D, h2_W1]
  have h3_z12 : ZeroFrom 12 ρ3 := fun i hi => by
    rw [hρ3, setR_ne (by show rDst.val ≠ i.val; omega)]
    exact h2_z10 i (by omega)
  have s4 := addGcdSize_spec (m := m) (w := w) rW1 rDst (by omega) (by omega) hW1D W ρ3 pos h3_z12 h3_W1 hEuM
  obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 rDst (ρ3 rDst + gcdSize W) := ⟨_, rfl⟩; rw [← hρ4] at s4
  have h4_W1 : ρ4 rW1 = W + 1 := by rw [hρ4, setR_other _ _ hW1D, h3_W1]
  have h4_z12 : ZeroFrom 12 ρ4 := fun i hi => by
    rw [hρ4, setR_ne (by show rDst.val ≠ i.val; omega)]
    exact h3_z12 i hi
  have s5 := addDivCheckSize_spec (m := m) (w := w) rW1 rDst (by omega) (by omega) hW1D W ρ4 pos h4_z12 h4_W1 hW1m
  have hfin : setR ρ4 rDst (ρ4 rDst + divCheckSize W) = setR ρ rDst (ρ rDst + shorHalfSize W) := by
    funext i; by_cases hi : i = rDst
    · subst hi; rw [setR_same, setR_same, hρ4, setR_same, hρ3, setR_same, hρ2, setR_same, hρ1, setR_same,
        hW1eq, hshs, hd1, hgws]
      omega
    · rw [setR_other _ _ hi, setR_other _ _ hi, hρ4, setR_other _ _ hi, hρ3, setR_other _ _ hi,
          hρ2, setR_other _ _ hi, hρ1, setR_other _ _ hi]
  rw [hfin] at s5
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 s5)))
  simp only [List.append_nil] at hseq
  refine runs_mono ?_ hseq
  rw [hW1eq]
  exact addShorHalfSize37_cost_le W m hW1m hm19

/-! ### 4A. `shorHalfWitnessFamily_pUniform` -/

/-- Ancilla count for `shorHalfWitnessFamily n`. -/
def shAnc (n : Nat) : Nat := 3 * n + 13 + shorHalfSize (n + 2)

/-- Output wire for `shorHalfWitnessFamily n`. -/
def shOut (n : Nat) : Nat := 4 * n + 12

/-- Total wires for `shorHalfWitnessFamily n`. -/
def shTotal (n : Nat) : Nat := n + shAnc n

/-- Full clean-ancilla Bennett Shor order-half-witness circuit family:
    `n ↦ shorHalfWitnessG 0 (n + 3) (2 * n + 6) (3 * n + 9) (4 * n + 12) (n + 2) (4 * n + 13)`. -/
def shorHalfWitnessFamily : QuantumFamily := fun n =>
  { ancillas := shAnc n
    gates := compile (n + shAnc n)
      (shorHalfWitnessG 0 (n + 3) (2 * n + 6) (3 * n + 9) (4 * n + 12) (n + 2) (4 * n + 13))
    output := ⟨shOut n, by unfold shAnc shOut; omega⟩ }

/-- Setup registers `1..7` on `Stmt 37` from `r0 = n` for `shorHalfWitnessFamily`. -/
private def setupSHRegs : Stmt 37 :=
  .seq (addCopies 0 1 15 1) (.seq (addIncs 1 3)
  (.seq (addCopies 0 2 15 2) (.seq (addIncs 2 6)
  (.seq (addCopies 0 3 15 3) (.seq (addIncs 3 9)
  (.seq (addCopies 0 4 15 4) (.seq (addIncs 4 12)
  (.seq (addCopies 0 5 15 1) (.seq (addIncs 5 2)
  (.seq (addCopies 0 6 15 1) (.seq (addIncs 6 3)
  (.seq (addCopies 0 7 15 4) (addIncs 7 13)))))))))))))

private theorem setupSHRegs_spec (n : Nat) :
    ∃ ρ : Regs 37,
      ρ 0 = n ∧ ρ 1 = n + 3 ∧ ρ 2 = 2 * n + 6 ∧ ρ 3 = 3 * n + 9 ∧
      ρ 4 = 4 * n + 12 ∧ ρ 5 = n + 2 ∧ ρ 6 = n + 3 ∧ ρ 7 = 4 * n + 13 ∧
      ZeroFrom 8 ρ ∧
      Runs [] setupSHRegs (regs0 37 n) 0 ρ 0 (260 * n + 300) [] := by
  have hz0 : ZeroFrom 1 (regs0 37 n) := fun i hi => by
    unfold regs0; split
    · next h => omega
    · rfl
  have h0 : regs0 37 n 0 = n := by unfold regs0; rfl
  have s1 := addCopies_spec (w := []) (0 : Fin 38) 1 15 (by decide) (by decide) (by decide) 1 (regs0 37 n) 0 (hz0 15 (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR (regs0 37 n) 1 (regs0 37 n 1 + 1 * regs0 37 n 0) := ⟨_, rfl⟩; rw [← hρ1] at s1
  have s2 := addIncs_spec (w := []) (1 : Fin 38) 3 ρ1 0
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 1 (ρ1 1 + 3) := ⟨_, rfl⟩; rw [← hρ2] at s2
  have s3 := addCopies_spec (w := []) (0 : Fin 38) 2 15 (by decide) (by decide) (by decide) 2 ρ2 0
    (by rw [hρ2, setR_ne (by decide), hρ1, setR_ne (by decide)]; exact hz0 15 (by decide))
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 2 (ρ2 2 + 2 * ρ2 0) := ⟨_, rfl⟩; rw [← hρ3] at s3
  have s4 := addIncs_spec (w := []) (2 : Fin 38) 6 ρ3 0
  obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 2 (ρ3 2 + 6) := ⟨_, rfl⟩; rw [← hρ4] at s4
  have s5 := addCopies_spec (w := []) (0 : Fin 38) 3 15 (by decide) (by decide) (by decide) 3 ρ4 0
    (by rw [hρ4, setR_ne (by decide), hρ3, setR_ne (by decide), hρ2, setR_ne (by decide), hρ1, setR_ne (by decide)]; exact hz0 15 (by decide))
  obtain ⟨ρ5, hρ5⟩ : ∃ x, x = setR ρ4 3 (ρ4 3 + 3 * ρ4 0) := ⟨_, rfl⟩; rw [← hρ5] at s5
  have s6 := addIncs_spec (w := []) (3 : Fin 38) 9 ρ5 0
  obtain ⟨ρ6, hρ6⟩ : ∃ x, x = setR ρ5 3 (ρ5 3 + 9) := ⟨_, rfl⟩; rw [← hρ6] at s6
  have s7 := addCopies_spec (w := []) (0 : Fin 38) 4 15 (by decide) (by decide) (by decide) 4 ρ6 0
    (by rw [hρ6, setR_ne (by decide), hρ5, setR_ne (by decide), hρ4, setR_ne (by decide), hρ3, setR_ne (by decide), hρ2, setR_ne (by decide), hρ1, setR_ne (by decide)]; exact hz0 15 (by decide))
  obtain ⟨ρ7, hρ7⟩ : ∃ x, x = setR ρ6 4 (ρ6 4 + 4 * ρ6 0) := ⟨_, rfl⟩; rw [← hρ7] at s7
  have s8 := addIncs_spec (w := []) (4 : Fin 38) 12 ρ7 0
  obtain ⟨ρ8, hρ8⟩ : ∃ x, x = setR ρ7 4 (ρ7 4 + 12) := ⟨_, rfl⟩; rw [← hρ8] at s8
  have s9 := addCopies_spec (w := []) (0 : Fin 38) 5 15 (by decide) (by decide) (by decide) 1 ρ8 0
    (by rw [hρ8, setR_ne (by decide), hρ7, setR_ne (by decide), hρ6, setR_ne (by decide), hρ5, setR_ne (by decide), hρ4, setR_ne (by decide), hρ3, setR_ne (by decide), hρ2, setR_ne (by decide), hρ1, setR_ne (by decide)]; exact hz0 15 (by decide))
  obtain ⟨ρ9, hρ9⟩ : ∃ x, x = setR ρ8 5 (ρ8 5 + 1 * ρ8 0) := ⟨_, rfl⟩; rw [← hρ9] at s9
  have s10 := addIncs_spec (w := []) (5 : Fin 38) 2 ρ9 0
  obtain ⟨ρ10, hρ10⟩ : ∃ x, x = setR ρ9 5 (ρ9 5 + 2) := ⟨_, rfl⟩; rw [← hρ10] at s10
  have s11 := addCopies_spec (w := []) (0 : Fin 38) 6 15 (by decide) (by decide) (by decide) 1 ρ10 0
    (by rw [hρ10, setR_ne (by decide), hρ9, setR_ne (by decide), hρ8, setR_ne (by decide), hρ7, setR_ne (by decide), hρ6, setR_ne (by decide), hρ5, setR_ne (by decide), hρ4, setR_ne (by decide), hρ3, setR_ne (by decide), hρ2, setR_ne (by decide), hρ1, setR_ne (by decide)]; exact hz0 15 (by decide))
  obtain ⟨ρ11, hρ11⟩ : ∃ x, x = setR ρ10 6 (ρ10 6 + 1 * ρ10 0) := ⟨_, rfl⟩; rw [← hρ11] at s11
  have s12 := addIncs_spec (w := []) (6 : Fin 38) 3 ρ11 0
  obtain ⟨ρ12, hρ12⟩ : ∃ x, x = setR ρ11 6 (ρ11 6 + 3) := ⟨_, rfl⟩; rw [← hρ12] at s12
  have s13 := addCopies_spec (w := []) (0 : Fin 38) 7 15 (by decide) (by decide) (by decide) 4 ρ12 0
    (by rw [hρ12, setR_ne (by decide), hρ11, setR_ne (by decide), hρ10, setR_ne (by decide), hρ9, setR_ne (by decide), hρ8, setR_ne (by decide), hρ7, setR_ne (by decide), hρ6, setR_ne (by decide), hρ5, setR_ne (by decide), hρ4, setR_ne (by decide), hρ3, setR_ne (by decide), hρ2, setR_ne (by decide), hρ1, setR_ne (by decide)]; exact hz0 15 (by decide))
  obtain ⟨ρ13, hρ13⟩ : ∃ x, x = setR ρ12 7 (ρ12 7 + 4 * ρ12 0) := ⟨_, rfl⟩; rw [← hρ13] at s13
  have s14 := addIncs_spec (w := []) (7 : Fin 38) 13 ρ13 0
  obtain ⟨ρ14, hρ14⟩ : ∃ x, x = setR ρ13 7 (ρ13 7 + 13) := ⟨_, rfl⟩; rw [← hρ14] at s14
  have h2_0 : ρ2 0 = n := by rw [hρ2, setR_ne (by decide), hρ1, setR_ne (by decide), h0]
  have h4_0 : ρ4 0 = n := by rw [hρ4, setR_ne (by decide), hρ3, setR_ne (by decide), h2_0]
  have h6_0 : ρ6 0 = n := by rw [hρ6, setR_ne (by decide), hρ5, setR_ne (by decide), h4_0]
  have h8_0 : ρ8 0 = n := by rw [hρ8, setR_ne (by decide), hρ7, setR_ne (by decide), h6_0]
  have h10_0 : ρ10 0 = n := by rw [hρ10, setR_ne (by decide), hρ9, setR_ne (by decide), h8_0]
  have h12_0 : ρ12 0 = n := by rw [hρ12, setR_ne (by decide), hρ11, setR_ne (by decide), h10_0]
  have h14_0 : ρ14 0 = n := by rw [hρ14, setR_ne (by decide), hρ13, setR_ne (by decide), h12_0]
  have h14_1 : ρ14 1 = n + 3 := by
    rw [hρ14, setR_ne (by decide), hρ13, setR_ne (by decide), hρ12, setR_ne (by decide), hρ11, setR_ne (by decide),
        hρ10, setR_ne (by decide), hρ9, setR_ne (by decide), hρ8, setR_ne (by decide), hρ7, setR_ne (by decide),
        hρ6, setR_ne (by decide), hρ5, setR_ne (by decide), hρ4, setR_ne (by decide), hρ3, setR_ne (by decide),
        hρ2, setR_same, hρ1, setR_same, hz0 1 (by decide), h0]; omega
  have h14_2 : ρ14 2 = 2 * n + 6 := by
    rw [hρ14, setR_ne (by decide), hρ13, setR_ne (by decide), hρ12, setR_ne (by decide), hρ11, setR_ne (by decide),
        hρ10, setR_ne (by decide), hρ9, setR_ne (by decide), hρ8, setR_ne (by decide), hρ7, setR_ne (by decide),
        hρ6, setR_ne (by decide), hρ5, setR_ne (by decide), hρ4, setR_same, hρ3, setR_same, h2_0,
        hρ2, setR_ne (by decide), hρ1, setR_ne (by decide), hz0 2 (by decide)]; omega
  have h14_3 : ρ14 3 = 3 * n + 9 := by
    rw [hρ14, setR_ne (by decide), hρ13, setR_ne (by decide), hρ12, setR_ne (by decide), hρ11, setR_ne (by decide),
        hρ10, setR_ne (by decide), hρ9, setR_ne (by decide), hρ8, setR_ne (by decide), hρ7, setR_ne (by decide),
        hρ6, setR_same, hρ5, setR_same, h4_0, hρ4, setR_ne (by decide), hρ3, setR_ne (by decide),
        hρ2, setR_ne (by decide), hρ1, setR_ne (by decide), hz0 3 (by decide)]; omega
  have h14_4 : ρ14 4 = 4 * n + 12 := by
    rw [hρ14, setR_ne (by decide), hρ13, setR_ne (by decide), hρ12, setR_ne (by decide), hρ11, setR_ne (by decide),
        hρ10, setR_ne (by decide), hρ9, setR_ne (by decide), hρ8, setR_same, hρ7, setR_same, h6_0,
        hρ6, setR_ne (by decide), hρ5, setR_ne (by decide), hρ4, setR_ne (by decide), hρ3, setR_ne (by decide),
        hρ2, setR_ne (by decide), hρ1, setR_ne (by decide), hz0 4 (by decide)]; omega
  have h14_5 : ρ14 5 = n + 2 := by
    rw [hρ14, setR_ne (by decide), hρ13, setR_ne (by decide), hρ12, setR_ne (by decide), hρ11, setR_ne (by decide),
        hρ10, setR_same, hρ9, setR_same, h8_0, hρ8, setR_ne (by decide), hρ7, setR_ne (by decide),
        hρ6, setR_ne (by decide), hρ5, setR_ne (by decide), hρ4, setR_ne (by decide), hρ3, setR_ne (by decide),
        hρ2, setR_ne (by decide), hρ1, setR_ne (by decide), hz0 5 (by decide)]; omega
  have h14_6 : ρ14 6 = n + 3 := by
    rw [hρ14, setR_ne (by decide), hρ13, setR_ne (by decide), hρ12, setR_same, hρ11, setR_same, h10_0,
        hρ10, setR_ne (by decide), hρ9, setR_ne (by decide), hρ8, setR_ne (by decide), hρ7, setR_ne (by decide),
        hρ6, setR_ne (by decide), hρ5, setR_ne (by decide), hρ4, setR_ne (by decide), hρ3, setR_ne (by decide),
        hρ2, setR_ne (by decide), hρ1, setR_ne (by decide), hz0 6 (by decide)]; omega
  have h14_7 : ρ14 7 = 4 * n + 13 := by
    rw [hρ14, setR_same, hρ13, setR_same, h12_0, hρ12, setR_ne (by decide), hρ11, setR_ne (by decide),
        hρ10, setR_ne (by decide), hρ9, setR_ne (by decide), hρ8, setR_ne (by decide), hρ7, setR_ne (by decide),
        hρ6, setR_ne (by decide), hρ5, setR_ne (by decide), hρ4, setR_ne (by decide), hρ3, setR_ne (by decide),
        hρ2, setR_ne (by decide), hρ1, setR_ne (by decide), hz0 7 (by decide)]; omega
  have h14_z8 : ZeroFrom 8 ρ14 := fun i hi => by
    rw [hρ14, setR_ne (by omega), hρ13, setR_ne (by omega), hρ12, setR_ne (by omega), hρ11, setR_ne (by omega),
        hρ10, setR_ne (by omega), hρ9, setR_ne (by omega), hρ8, setR_ne (by omega), hρ7, setR_ne (by omega),
        hρ6, setR_ne (by omega), hρ5, setR_ne (by omega), hρ4, setR_ne (by omega), hρ3, setR_ne (by omega),
        hρ2, setR_ne (by omega), hρ1, setR_ne (by omega)]
    exact hz0 i (by omega)
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6
    (runs_seq s7 (runs_seq s8 (runs_seq s9 (runs_seq s10 (runs_seq s11 (runs_seq s12
    (runs_seq s13 s14))))))))))))
  simp only [List.append_nil] at hseq
  refine ⟨ρ14, h14_0, h14_1, h14_2, h14_3, h14_4, h14_5, h14_6, h14_7, h14_z8, runs_mono ?_ hseq⟩
  rw [h0, h2_0, h4_0, h6_0, h8_0, h10_0, h12_0]
  omega

/-- Header emitter for `shorHalfWitnessFamily` on `Stmt 37`: computes `shAnc n` into reg `8`,
    emits `encodeHeader (shAnc n) (ρ 4)`, zeroes reg `8` and reg `0`. -/
private def emitShorHalfHdr : Stmt 37 :=
  .seq (addCopies 0 8 15 3)
  (.seq (addIncs 8 13)
  (.seq (addShorHalfSize37 5 6 8)
  (.seq (emitQHeader 8 4 12 13 14 15)
  (.seq (zeroReg 8)
        (zeroReg 0)))))

set_option maxHeartbeats 4000000 in
private theorem emitShorHalfHdr_spec (n : Nat) (ρ : Regs 37)
    (h0 : ρ 0 = n) (h4 : ρ 4 = 4 * n + 12) (h5 : ρ 5 = n + 2) (h6 : ρ 6 = n + 3)
    (hz8 : ZeroFrom 8 ρ) :
    Runs [] emitShorHalfHdr ρ 0 (setR ρ 0 0) 0
      ((n + 3) * (1080 * shTotal n + 360) + 1600 * shTotal n + 1400)
      (encodeHeader (shAnc n) (4 * n + 12)) := by
  have hm_n : n ≤ shTotal n := by unfold shTotal shAnc; omega
  have hm_o : 4 * n + 12 ≤ shTotal n := by unfold shTotal shAnc; omega
  have hm_a : shAnc n ≤ shTotal n := by unfold shTotal; omega
  have hm_sh : shorHalfSize (n + 2) ≤ shTotal n := by unfold shTotal shAnc; omega
  have hm19 : 19 ≤ shTotal n := by
    have hsz : 2 * (n + 3) ≤ shorHalfSize (n + 2) := by
      unfold shorHalfSize shOffGcd shOffDec
      omega
    have hanc : 3 * n + 13 + 2 * (n + 3) ≤ shAnc n := by
      unfold shAnc
      omega
    have htot : n + (3 * n + 13 + 2 * (n + 3)) ≤ shTotal n := by
      unfold shTotal
      exact Nat.add_le_add_left hanc n
    omega
  have s1 := addCopies_spec (w := []) (0 : Fin 38) 8 15 (by decide) (by decide) (by decide) 3 ρ 0 (hz8 15 (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 8 (ρ 8 + 3 * ρ 0) := ⟨_, rfl⟩; rw [← hρ1] at s1
  have s2 := addIncs_spec (w := []) (8 : Fin 38) 13 ρ1 0
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 8 (ρ1 8 + 13) := ⟨_, rfl⟩; rw [← hρ2] at s2
  have h2_5 : ρ2 5 = n + 2 := by rw [hρ2, setR_ne (by decide), hρ1, setR_ne (by decide), h5]
  have h2_6 : ρ2 6 = n + 3 := by rw [hρ2, setR_ne (by decide), hρ1, setR_ne (by decide), h6]
  have h2_z10 : ZeroFrom 10 ρ2 := fun i hi => by
    rw [hρ2, setR_ne (by omega), hρ1, setR_ne (by omega)]; exact hz8 i (by omega)
  have h2_z12 : ZeroFrom 12 ρ2 := fun i hi => h2_z10 i (by omega)
  have s3 := addShorHalfSize37_spec (m := shTotal n) (w := []) 5 6 8
    (by decide) (by decide) (by decide) (by decide) (by decide) (n + 2) ρ2 0 h2_z10 h2_5 h2_6 hm_sh hm19
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 8 (ρ2 8 + shorHalfSize (n + 2)) := ⟨_, rfl⟩; rw [← hρ3] at s3
  have h3_8 : ρ3 8 = shAnc n := by
    rw [hρ3, setR_same, hρ2, setR_same, hρ1, setR_same, hz8 8 (by decide), h0]; unfold shAnc; omega
  have h3_4 : ρ3 4 = 4 * n + 12 := by
    rw [hρ3, setR_ne (by decide), hρ2, setR_ne (by decide), hρ1, setR_ne (by decide), h4]
  have h3_z12 : ZeroFrom 12 ρ3 := fun i hi => by rw [hρ3, setR_ne (by omega)]; exact h2_z12 i hi
  have s4 := emitQHeader_spec (w := []) (8 : Fin 38) 4 12 13 14 15
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ3 0 (h3_z12 12 (by decide)) (h3_z12 13 (by decide)) (h3_z12 14 (by decide)) (h3_z12 15 (by decide))
  rw [h3_8, h3_4] at s4
  have s5 := zeroReg_spec (w := []) (8 : Fin 38) (shAnc n) ρ3 0 h3_8
  obtain ⟨ρ5, hρ5⟩ : ∃ x, x = setR ρ3 8 0 := ⟨_, rfl⟩; rw [← hρ5] at s5
  have h5_0 : ρ5 0 = n := by
    rw [hρ5, setR_ne (by decide), hρ3, setR_ne (by decide), hρ2, setR_ne (by decide), hρ1, setR_ne (by decide), h0]
  have s6 := zeroReg_spec (w := []) (0 : Fin 38) n ρ5 0 h5_0
  have hfin : setR ρ5 0 0 = setR ρ 0 0 := by
    funext i; by_cases hi : i = 0
    · subst hi; rw [setR_same, setR_same]
    · rw [setR_other _ _ hi, setR_other _ _ hi]
      by_cases h8 : i = 8
      · subst h8; rw [hρ5, setR_same, hz8 8 (by decide)]
      · rw [hρ5, setR_other _ _ h8, hρ3, setR_other _ _ h8, hρ2, setR_other _ _ h8, hρ1, setR_other _ _ h8]
  rw [hfin] at s6
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 s6))))
  simp only [List.nil_append, List.append_nil] at hseq
  refine runs_mono ?_ hseq
  rw [h0]
  clear s1 s2 s3 s4 s5 s6 hseq hfin hρ1 hρ2 hρ3 hρ5 h2_z10 h2_z12 h3_z12
  -- The quadratic header term is exactly `(n+3)*(1080*shTotal n+360)`; the rest is linear.
  have hlin :
      3 * (16 * n + 10) + 1 + (2 * 13 + 1 +
        (1300 * shTotal n + 1200 +
          (96 * shAnc n + 96 * (4 * n + 12) + 18 +
            (6 * shAnc n + 2 + (6 * n + 2))))) ≤
        1600 * shTotal n + 1400 := by
    have hn : n ≤ shTotal n := hm_n
    have ha : shAnc n ≤ shTotal n := hm_a
    omega
  have hreassoc :
      3 * (16 * n + 10) + 1 +
          (2 * 13 + 1 +
            ((n + 2 + 1) * (1080 * shTotal n + 360) + 1300 * shTotal n + 1200 +
              (96 * shAnc n + 96 * (4 * n + 12) + 18 +
                (6 * shAnc n + 2 + (6 * n + 2))))) =
        (n + 3) * (1080 * shTotal n + 360) +
          (3 * (16 * n + 10) + 1 + (2 * 13 + 1 +
            (1300 * shTotal n + 1200 +
              (96 * shAnc n + 96 * (4 * n + 12) + 18 +
                (6 * shAnc n + 2 + (6 * n + 2)))))) := by
    simp only [show n + 2 + 1 = n + 3 from rfl]
    omega
  rw [hreassoc]
  have hrhs :
      (n + 3) * (1080 * shTotal n + 360) + 1600 * shTotal n + 1400 =
        (n + 3) * (1080 * shTotal n + 360) + (1600 * shTotal n + 1400) := by
    omega
  rw [hrhs]
  exact Nat.add_le_add_left hlin _

/-- Complete `RM.Stmt 37` emitter for `shorHalfWitnessFamily`. -/
def emitShorHalfWitnessFamily : Stmt 37 :=
  .seq setupSHRegs (.seq emitShorHalfHdr (emitShorHalfWitnessAt 0 1 2 3 4 5 6 7 (by decide) (by decide)))

set_option maxHeartbeats 4000000 in
/-- Cost bound for the `shorHalfWitnessFamily` emitter. Kept separate so the
    register-machine run proof does not have to normalize the polynomial goal. -/
private theorem shorHalfWitness_cost_le (n : Nat) :
    260 * n + 300 +
      (((n + 3) * (1080 * shTotal n + 360) + 1600 * shTotal n + 1400) +
        ((n + 2 + 1) * ((n + 2 + 1) * ((n + 2 + 1) * (172032 * shTotal n + 29488) +
          201264 * shTotal n + 104354) + 161112 * shTotal n + 89894) +
          50000 * shTotal n + 28000)) ≤
      40000000000 * (n + 1) ^ 6 := by
  have hP1 : 1 ≤ n + 1 := Nat.succ_pos n
  have hP0 : 0 < n + 1 := Nat.succ_pos n
  have h3c : (n + 3) ^ 3 ≤ 27 * (n + 1) ^ 3 := by
    have h3 : n + 3 ≤ 3 * (n + 1) := by omega
    calc (n + 3) ^ 3 ≤ (3 * (n + 1)) ^ 3 := Nat.pow_le_pow_left h3 3
      _ = 3 ^ 3 * (n + 1) ^ 3 := Nat.mul_pow 3 (n + 1) 3
      _ = 27 * (n + 1) ^ 3 := rfl
  have hm_le : shTotal n ≤ 4500 * (n + 1) ^ 3 := by
    have hsh := shorHalfSize_le (n + 2)
    have hsh' : shorHalfSize (n + 2) ≤ 4455 * (n + 1) ^ 3 := by
      have := Nat.le_trans hsh (Nat.mul_le_mul_left 165 h3c)
      have hmul : 165 * (27 * (n + 1) ^ 3) = 4455 * (n + 1) ^ 3 := by
        rw [← Nat.mul_assoc]
      exact Nat.le_trans this (Nat.le_of_eq hmul)
    have htot : shTotal n = 4 * n + 13 + shorHalfSize (n + 2) := by
      unfold shTotal shAnc
      omega
    have hlin : 4 * n + 13 ≤ 45 * (n + 1) ^ 3 := by
      have h1 : n + 1 ≤ (n + 1) ^ 3 := by
        have hsq : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow 2 (n + 1) hP1
        calc n + 1 = (n + 1) * 1 := (Nat.mul_one _).symm
          _ ≤ (n + 1) * (n + 1) ^ 2 := Nat.mul_le_mul_left _ hsq
          _ = (n + 1) ^ 3 := by rw [Nat.mul_comm]; rfl
      have : 4 * n + 13 ≤ 17 * (n + 1) := by omega
      have : 17 * (n + 1) ≤ 17 * (n + 1) ^ 3 := Nat.mul_le_mul_left 17 h1
      omega
    rw [htot]
    have := Nat.add_le_add hlin hsh'
    have hsum : 45 * (n + 1) ^ 3 + 4455 * (n + 1) ^ 3 = 4500 * (n + 1) ^ 3 := by
      rw [← Nat.add_mul]
    exact Nat.le_trans this (Nat.le_of_eq hsum)
  have hcoef :
      3 * (3 * (3 * (172032 * 4500 + 29488) + (201264 * 4500 + 104354)) + (161112 * 4500 + 89894)) +
        (50000 * 4500 + 28000) ≤ 32000000000 := by
    decide
  have hwit := poly6_bound (n + 3) (shTotal n) 172032 29488 201264 104354 161112 89894 50000 28000
    32000000000 3 4500 (n + 1) (by omega) hm_le hP1 hcoef
  have hP3 : (n + 1) ^ 3 ≤ (n + 1) ^ 6 := Nat.pow_le_pow_right hP0 (by decide : 3 ≤ 6)
  have hP4 : (n + 1) ^ 4 ≤ (n + 1) ^ 6 := Nat.pow_le_pow_right hP0 (by decide : 4 ≤ 6)
  have hP16 : n + 1 ≤ (n + 1) ^ 6 := by
    calc n + 1 = (n + 1) ^ 1 := (Nat.pow_one _).symm
      _ ≤ (n + 1) ^ 6 := Nat.pow_le_pow_right hP0 (by decide : 1 ≤ 6)
  have hn : n ≤ shTotal n := by unfold shTotal shAnc; omega
  have hhdr_mono :
      260 * n + 300 + ((n + 3) * (1080 * shTotal n + 360) + 1600 * shTotal n + 1400) ≤
        260 * shTotal n + 300 + ((3 * (n + 1)) * (1080 * shTotal n + 360) + 1600 * shTotal n + 1400) := by
    have hmul := Nat.mul_le_mul_right (1080 * shTotal n + 360) (show n + 3 ≤ 3 * (n + 1) from by omega)
    have hn' : 260 * n ≤ 260 * shTotal n := Nat.mul_le_mul_left 260 hn
    omega
  have hA : 260 * shTotal n ≤ 1170000 * (n + 1) ^ 3 := by
    have := Nat.mul_le_mul_left 260 hm_le
    have : 260 * (4500 * (n + 1) ^ 3) = 1170000 * (n + 1) ^ 3 := by
      rw [← Nat.mul_assoc]
    exact Nat.le_trans ‹260 * shTotal n ≤ 260 * (4500 * (n + 1) ^ 3)› (Nat.le_of_eq this)
  have hB : 1600 * shTotal n ≤ 7200000 * (n + 1) ^ 3 := by
    have := Nat.mul_le_mul_left 1600 hm_le
    have : 1600 * (4500 * (n + 1) ^ 3) = 7200000 * (n + 1) ^ 3 := by
      rw [← Nat.mul_assoc]
    exact Nat.le_trans ‹1600 * shTotal n ≤ 1600 * (4500 * (n + 1) ^ 3)› (Nat.le_of_eq this)
  have hC0 : 1080 * shTotal n + 360 ≤ 4860000 * (n + 1) ^ 3 + 360 := by
    have := Nat.mul_le_mul_left 1080 hm_le
    have heq : 1080 * (4500 * (n + 1) ^ 3) = 4860000 * (n + 1) ^ 3 := by
      rw [← Nat.mul_assoc]
    exact Nat.add_le_add_right (Nat.le_trans this (Nat.le_of_eq heq)) 360
  have hC : (3 * (n + 1)) * (1080 * shTotal n + 360) ≤
      14580000 * (n + 1) ^ 4 + 1080 * (n + 1) := by
    have hmul := Nat.mul_le_mul_left (3 * (n + 1)) hC0
    have hexp :
        (3 * (n + 1)) * (4860000 * (n + 1) ^ 3 + 360) =
          14580000 * (n + 1) ^ 4 + 1080 * (n + 1) := by
      rw [Nat.mul_add]
      have h1 : (3 * (n + 1)) * (4860000 * (n + 1) ^ 3) = 14580000 * (n + 1) ^ 4 := by
        calc (3 * (n + 1)) * (4860000 * (n + 1) ^ 3)
            = 3 * 4860000 * ((n + 1) * (n + 1) ^ 3) := by
              simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          _ = 14580000 * ((n + 1) ^ 3 * (n + 1)) := by
              rw [Nat.mul_comm (n + 1) ((n + 1) ^ 3)]
          _ = 14580000 * (n + 1) ^ 4 := by rw [← Nat.pow_succ]
      have h2 : (3 * (n + 1)) * 360 = 1080 * (n + 1) := by
        rw [Nat.mul_assoc, Nat.mul_comm (n + 1) 360, ← Nat.mul_assoc]
      rw [h1, h2]
    exact Nat.le_trans hmul (Nat.le_of_eq hexp)
  have hhdr_poly :
      260 * shTotal n + 300 + ((3 * (n + 1)) * (1080 * shTotal n + 360) + 1600 * shTotal n + 1400) ≤
        1170000 * (n + 1) ^ 3 + 300 + (14580000 * (n + 1) ^ 4 + 1080 * (n + 1) +
          (7200000 * (n + 1) ^ 3 + 1400)) := by
    omega
  have hdeg :
      1170000 * (n + 1) ^ 3 + 300 + (14580000 * (n + 1) ^ 4 + 1080 * (n + 1) +
        (7200000 * (n + 1) ^ 3 + 1400)) ≤
        8000000000 * (n + 1) ^ 6 := by
    have h1 : 1170000 * (n + 1) ^ 3 ≤ 1170000 * (n + 1) ^ 6 := Nat.mul_le_mul_left _ hP3
    have h2 : 7200000 * (n + 1) ^ 3 ≤ 7200000 * (n + 1) ^ 6 := Nat.mul_le_mul_left _ hP3
    have h3 : 14580000 * (n + 1) ^ 4 ≤ 14580000 * (n + 1) ^ 6 := Nat.mul_le_mul_left _ hP4
    have h4 : 1080 * (n + 1) ≤ 1080 * (n + 1) ^ 6 := Nat.mul_le_mul_left _ hP16
    have h5 : 300 ≤ 300 * (n + 1) ^ 6 := Nat.le_mul_of_pos_right 300 (Nat.pow_pos hP0)
    have h6 : 1400 ≤ 1400 * (n + 1) ^ 6 := Nat.le_mul_of_pos_right 1400 (Nat.pow_pos hP0)
    have hsum :
        1170000 * (n + 1) ^ 6 + 300 * (n + 1) ^ 6 + 14580000 * (n + 1) ^ 6 +
          1080 * (n + 1) ^ 6 + 7200000 * (n + 1) ^ 6 + 1400 * (n + 1) ^ 6 =
        22952780 * (n + 1) ^ 6 := by
      rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
    have hfit : 22952780 * (n + 1) ^ 6 ≤ 8000000000 * (n + 1) ^ 6 :=
      Nat.mul_le_mul_right _ (by decide)
    have hL :
        1170000 * (n + 1) ^ 3 + 300 +
            (14580000 * (n + 1) ^ 4 + 1080 * (n + 1) + (7200000 * (n + 1) ^ 3 + 1400)) ≤
          1170000 * (n + 1) ^ 6 + 300 * (n + 1) ^ 6 +
            (14580000 * (n + 1) ^ 6 + 1080 * (n + 1) ^ 6 +
              (7200000 * (n + 1) ^ 6 + 1400 * (n + 1) ^ 6)) :=
      Nat.add_le_add (Nat.add_le_add h1 h5)
        (Nat.add_le_add (Nat.add_le_add h3 h4) (Nat.add_le_add h2 h6))
    have hR :
        1170000 * (n + 1) ^ 6 + 300 * (n + 1) ^ 6 +
            (14580000 * (n + 1) ^ 6 + 1080 * (n + 1) ^ 6 +
              (7200000 * (n + 1) ^ 6 + 1400 * (n + 1) ^ 6)) =
          1170000 * (n + 1) ^ 6 + 300 * (n + 1) ^ 6 + 14580000 * (n + 1) ^ 6 +
            1080 * (n + 1) ^ 6 + 7200000 * (n + 1) ^ 6 + 1400 * (n + 1) ^ 6 := by
      omega
    exact Nat.le_trans hL (Nat.le_trans (Nat.le_of_eq hR) (Nat.le_trans (Nat.le_of_eq hsum) hfit))
  have hhdr :
      260 * n + 300 + ((n + 3) * (1080 * shTotal n + 360) + 1600 * shTotal n + 1400) ≤
        8000000000 * (n + 1) ^ 6 :=
    Nat.le_trans hhdr_mono (Nat.le_trans hhdr_poly hdeg)
  rw [show n + 2 + 1 = n + 3 from rfl]
  have hsum := Nat.add_le_add hhdr hwit
  have hfit : 8000000000 * (n + 1) ^ 6 + 32000000000 * (n + 1) ^ 6 ≤
      40000000000 * (n + 1) ^ 6 := by
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by decide)
  have hre :
      260 * n + 300 +
        (((n + 3) * (1080 * shTotal n + 360) + 1600 * shTotal n + 1400) +
          ((n + 3) * ((n + 3) * ((n + 3) * (172032 * shTotal n + 29488) + 201264 * shTotal n + 104354) +
            161112 * shTotal n + 89894) + 50000 * shTotal n + 28000)) =
        (260 * n + 300 + ((n + 3) * (1080 * shTotal n + 360) + 1600 * shTotal n + 1400)) +
          ((n + 3) * ((n + 3) * ((n + 3) * (172032 * shTotal n + 29488) + 201264 * shTotal n + 104354) +
            161112 * shTotal n + 89894) + 50000 * shTotal n + 28000) := by
    omega
  rw [hre]
  exact Nat.le_trans hsum hfit

set_option maxHeartbeats 4000000 in
/-- **PROVED (zero `sorry`).** The clean-ancilla Bennett Shor order-half-witness circuit family
    `shorHalfWitnessFamily` (`Stage4.OrderAG.shorHalfWitnessG`) is polynomial-time uniform
    (`PUniformQuantum shorHalfWitnessFamily`) in `O(n ^ 6)` register-machine steps
    (`≤ 40000000000 * (n + 1) ^ 6`). -/
theorem shorHalfWitnessFamily_pUniform : PUniformQuantum shorHalfWitnessFamily := by
  unfold PUniformQuantum
  refine polyTime_of_rm emitShorHalfWitnessFamily
    (fun n => encodeQuantumCircuit (shorHalfWitnessFamily n))
    (fun n => 40000000000 * (n + 1) ^ 6)
    (⟨40000000000, 6, fun _ => Nat.le_refl _⟩)
    (fun n => by
      obtain ⟨ρ1, h1_0, h1_1, h1_2, h1_3, h1_4, h1_5, h1_6, h1_7, h1_z8, s1⟩ := setupSHRegs_spec n
      have s2 := emitShorHalfHdr_spec n ρ1 h1_0 h1_4 h1_5 h1_6 h1_z8
      obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 0 0 := ⟨_, rfl⟩; rw [← hρ2] at s2
      have h2_0 : ρ2 0 = 0 := by rw [hρ2, setR_same]
      have h2_1 : ρ2 1 = n + 3 := by rw [hρ2, setR_ne (by decide), h1_1]
      have h2_2 : ρ2 2 = 2 * n + 6 := by rw [hρ2, setR_ne (by decide), h1_2]
      have h2_3 : ρ2 3 = 3 * n + 9 := by rw [hρ2, setR_ne (by decide), h1_3]
      have h2_4 : ρ2 4 = 4 * n + 12 := by rw [hρ2, setR_ne (by decide), h1_4]
      have h2_5 : ρ2 5 = n + 2 := by rw [hρ2, setR_ne (by decide), h1_5]
      have h2_6 : ρ2 6 = n + 3 := by rw [hρ2, setR_ne (by decide), h1_6]
      have h2_7 : ρ2 7 = 4 * n + 13 := by rw [hρ2, setR_ne (by decide), h1_7]
      have h2_z8 : ZeroFrom 8 ρ2 := fun i hi => by rw [hρ2, setR_ne (by omega)]; exact h1_z8 i hi
      have s3 := emitShorHalfWitnessAt_spec (m := shTotal n) (w := []) 0 1 2 3 4 5 6 7
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        ρ2 0 h2_z8
        (by rw [h2_6, h2_5]) (by rw [h2_5]; omega)
        (by rw [h2_0, h2_5]; unfold shTotal shAnc; omega)
        (by rw [h2_1, h2_5]; unfold shTotal shAnc; omega)
        (by rw [h2_2, h2_5]; unfold shTotal shAnc; omega)
        (by rw [h2_3, h2_5]; unfold shTotal shAnc; omega)
        (by rw [h2_4]; unfold shTotal shAnc; omega)
        (by rw [h2_7, h2_5]; unfold shTotal shAnc; omega)
        (by rw [h2_0, h2_5, h2_7]; unfold Out; omega)
        (by rw [h2_1, h2_5, h2_7]; unfold Out; omega)
        (by rw [h2_2, h2_5, h2_7]; unfold Out; omega)
        (by rw [h2_3, h2_5, h2_7]; unfold Out; omega)
        (by rw [h2_4, h2_7]; omega)
      rw [h2_0, h2_1, h2_2, h2_3, h2_4, h2_5, h2_7] at s3
      have hseq := runs_seq s1 (runs_seq s2 s3)
      simp only [List.nil_append] at hseq
      have hout :
          encodeHeader (shAnc n) (4 * n + 12) ++
          encodeQuantumGates (compile (shTotal n)
            (shorHalfWitnessG 0 (n + 3) (2 * n + 6) (3 * n + 9) (4 * n + 12) (n + 2) (4 * n + 13))) =
          encodeQuantumCircuit (shorHalfWitnessFamily n) := by
        unfold encodeQuantumCircuit shorHalfWitnessFamily shTotal shOut; rfl
      rw [hout] at hseq
      refine ⟨ρ2, 0, ?_⟩
      exact runs_mono (shorHalfWitness_cost_le n) hseq)

/-! ### 4B. `cfSweepWitnessFamily_pUniform` -/

/-- Ancilla count for `cfSweepWitnessFamily n` (with `W = n + 2`, `T = 2 * n + 4`). -/
def cfSwAnc (n : Nat) : Nat := 4 * n + 16 + cfSweepSize (n + 2) (2 * n + 4)

/-- Output wire for `cfSweepWitnessFamily n`. -/
def cfSwOut (n : Nat) : Nat := 5 * n + 15

/-- Total wires for `cfSweepWitnessFamily n`. -/
def cfSwTotal (n : Nat) : Nat := n + cfSwAnc n

/-- Full clean-ancilla Bennett Shor continued-fraction sweep factoring witness circuit family:
    `n ↦ cfSweepWitnessG 0 (n+3) (2*n+6) (3*n+9) (4*n+12) (5*n+15) (n+2) (2*n+4) (5*n+16)`. -/
def cfSweepWitnessFamily : QuantumFamily := fun n =>
  { ancillas := cfSwAnc n
    gates := compile (n + cfSwAnc n)
      (cfSweepWitnessG 0 (n + 3) (2 * n + 6) (3 * n + 9) (4 * n + 12) (5 * n + 15)
        (n + 2) (2 * n + 4) (5 * n + 16))
    output := ⟨cfSwOut n, by unfold cfSwAnc cfSwOut; omega⟩ }

/-- Setup registers `1..9` on `Stmt 61` from `r0 = n` for `cfSweepWitnessFamily`. -/
private def setupCFSwRegs : Stmt 61 :=
  .seq (addCopies 0 1 15 1) (.seq (addIncs 1 3)
  (.seq (addCopies 0 2 15 2) (.seq (addIncs 2 6)
  (.seq (addCopies 0 3 15 3) (.seq (addIncs 3 9)
  (.seq (addCopies 0 4 15 4) (.seq (addIncs 4 12)
  (.seq (addCopies 0 5 15 5) (.seq (addIncs 5 15)
  (.seq (addCopies 0 6 15 1) (.seq (addIncs 6 2)
  (.seq (addCopies 0 7 15 1) (.seq (addIncs 7 3)
  (.seq (addCopies 0 8 15 2) (.seq (addIncs 8 4)
  (.seq (addCopies 0 9 15 5) (addIncs 9 16)))))))))))))))))

private theorem setupCFSwRegs_spec (n : Nat) :
    ∃ ρ : Regs 61,
      ρ 0 = n ∧ ρ 1 = n + 3 ∧ ρ 2 = 2 * n + 6 ∧ ρ 3 = 3 * n + 9 ∧
      ρ 4 = 4 * n + 12 ∧ ρ 5 = 5 * n + 15 ∧ ρ 6 = n + 2 ∧ ρ 7 = n + 3 ∧
      ρ 8 = 2 * n + 4 ∧ ρ 9 = 5 * n + 16 ∧ ZeroFrom 10 ρ ∧
      Runs [] setupCFSwRegs (regs0 61 n) 0 ρ 0 (400 * n + 450) [] := by
  have hz0 : ZeroFrom 1 (regs0 61 n) := fun i hi => by
    unfold regs0; split
    · next h => omega
    · rfl
  have h0 : regs0 61 n 0 = n := by unfold regs0; rfl
  have s1 := addCopies_spec (w := []) (0 : Fin 62) 1 15 (by decide) (by decide) (by decide) 1 (regs0 61 n) 0 (hz0 15 (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR (regs0 61 n) 1 (regs0 61 n 1 + 1 * regs0 61 n 0) := ⟨_, rfl⟩; rw [← hρ1] at s1
  have s2 := addIncs_spec (w := []) (1 : Fin 62) 3 ρ1 0
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 1 (ρ1 1 + 3) := ⟨_, rfl⟩; rw [← hρ2] at s2
  have s3 := addCopies_spec (w := []) (0 : Fin 62) 2 15 (by decide) (by decide) (by decide) 2 ρ2 0
    (by rw [hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]; exact hz0 15 (by decide))
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 2 (ρ2 2 + 2 * ρ2 0) := ⟨_, rfl⟩; rw [← hρ3] at s3
  have s4 := addIncs_spec (w := []) (2 : Fin 62) 6 ρ3 0
  obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 2 (ρ3 2 + 6) := ⟨_, rfl⟩; rw [← hρ4] at s4
  have s5 := addCopies_spec (w := []) (0 : Fin 62) 3 15 (by decide) (by decide) (by decide) 3 ρ4 0
    (by rw [hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]; exact hz0 15 (by decide))
  obtain ⟨ρ5, hρ5⟩ : ∃ x, x = setR ρ4 3 (ρ4 3 + 3 * ρ4 0) := ⟨_, rfl⟩; rw [← hρ5] at s5
  have s6 := addIncs_spec (w := []) (3 : Fin 62) 9 ρ5 0
  obtain ⟨ρ6, hρ6⟩ : ∃ x, x = setR ρ5 3 (ρ5 3 + 9) := ⟨_, rfl⟩; rw [← hρ6] at s6
  have s7 := addCopies_spec (w := []) (0 : Fin 62) 4 15 (by decide) (by decide) (by decide) 4 ρ6 0
    (by rw [hρ6, setR62_ne (by decide), hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]; exact hz0 15 (by decide))
  obtain ⟨ρ7, hρ7⟩ : ∃ x, x = setR ρ6 4 (ρ6 4 + 4 * ρ6 0) := ⟨_, rfl⟩; rw [← hρ7] at s7
  have s8 := addIncs_spec (w := []) (4 : Fin 62) 12 ρ7 0
  obtain ⟨ρ8, hρ8⟩ : ∃ x, x = setR ρ7 4 (ρ7 4 + 12) := ⟨_, rfl⟩; rw [← hρ8] at s8
  have s9 := addCopies_spec (w := []) (0 : Fin 62) 5 15 (by decide) (by decide) (by decide) 5 ρ8 0
    (by rw [hρ8, setR62_ne (by decide), hρ7, setR62_ne (by decide), hρ6, setR62_ne (by decide), hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]; exact hz0 15 (by decide))
  obtain ⟨ρ9, hρ9⟩ : ∃ x, x = setR ρ8 5 (ρ8 5 + 5 * ρ8 0) := ⟨_, rfl⟩; rw [← hρ9] at s9
  have s10 := addIncs_spec (w := []) (5 : Fin 62) 15 ρ9 0
  obtain ⟨ρ10, hρ10⟩ : ∃ x, x = setR ρ9 5 (ρ9 5 + 15) := ⟨_, rfl⟩; rw [← hρ10] at s10
  have s11 := addCopies_spec (w := []) (0 : Fin 62) 6 15 (by decide) (by decide) (by decide) 1 ρ10 0
    (by rw [hρ10, setR62_ne (by decide), hρ9, setR62_ne (by decide), hρ8, setR62_ne (by decide), hρ7, setR62_ne (by decide), hρ6, setR62_ne (by decide), hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]; exact hz0 15 (by decide))
  obtain ⟨ρ11, hρ11⟩ : ∃ x, x = setR ρ10 6 (ρ10 6 + 1 * ρ10 0) := ⟨_, rfl⟩; rw [← hρ11] at s11
  have s12 := addIncs_spec (w := []) (6 : Fin 62) 2 ρ11 0
  obtain ⟨ρ12, hρ12⟩ : ∃ x, x = setR ρ11 6 (ρ11 6 + 2) := ⟨_, rfl⟩; rw [← hρ12] at s12
  have s13 := addCopies_spec (w := []) (0 : Fin 62) 7 15 (by decide) (by decide) (by decide) 1 ρ12 0
    (by rw [hρ12, setR62_ne (by decide), hρ11, setR62_ne (by decide), hρ10, setR62_ne (by decide), hρ9, setR62_ne (by decide), hρ8, setR62_ne (by decide), hρ7, setR62_ne (by decide), hρ6, setR62_ne (by decide), hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]; exact hz0 15 (by decide))
  obtain ⟨ρ13, hρ13⟩ : ∃ x, x = setR ρ12 7 (ρ12 7 + 1 * ρ12 0) := ⟨_, rfl⟩; rw [← hρ13] at s13
  have s14 := addIncs_spec (w := []) (7 : Fin 62) 3 ρ13 0
  obtain ⟨ρ14, hρ14⟩ : ∃ x, x = setR ρ13 7 (ρ13 7 + 3) := ⟨_, rfl⟩; rw [← hρ14] at s14
  have s15 := addCopies_spec (w := []) (0 : Fin 62) 8 15 (by decide) (by decide) (by decide) 2 ρ14 0
    (by rw [hρ14, setR62_ne (by decide), hρ13, setR62_ne (by decide), hρ12, setR62_ne (by decide), hρ11, setR62_ne (by decide), hρ10, setR62_ne (by decide), hρ9, setR62_ne (by decide), hρ8, setR62_ne (by decide), hρ7, setR62_ne (by decide), hρ6, setR62_ne (by decide), hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]; exact hz0 15 (by decide))
  obtain ⟨ρ15, hρ15⟩ : ∃ x, x = setR ρ14 8 (ρ14 8 + 2 * ρ14 0) := ⟨_, rfl⟩; rw [← hρ15] at s15
  have s16 := addIncs_spec (w := []) (8 : Fin 62) 4 ρ15 0
  obtain ⟨ρ16, hρ16⟩ : ∃ x, x = setR ρ15 8 (ρ15 8 + 4) := ⟨_, rfl⟩; rw [← hρ16] at s16
  have s17 := addCopies_spec (w := []) (0 : Fin 62) 9 15 (by decide) (by decide) (by decide) 5 ρ16 0
    (by rw [hρ16, setR62_ne (by decide), hρ15, setR62_ne (by decide), hρ14, setR62_ne (by decide), hρ13, setR62_ne (by decide), hρ12, setR62_ne (by decide), hρ11, setR62_ne (by decide), hρ10, setR62_ne (by decide), hρ9, setR62_ne (by decide), hρ8, setR62_ne (by decide), hρ7, setR62_ne (by decide), hρ6, setR62_ne (by decide), hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]; exact hz0 15 (by decide))
  obtain ⟨ρ17, hρ17⟩ : ∃ x, x = setR ρ16 9 (ρ16 9 + 5 * ρ16 0) := ⟨_, rfl⟩; rw [← hρ17] at s17
  have s18 := addIncs_spec (w := []) (9 : Fin 62) 16 ρ17 0
  obtain ⟨ρ18, hρ18⟩ : ∃ x, x = setR ρ17 9 (ρ17 9 + 16) := ⟨_, rfl⟩; rw [← hρ18] at s18
  have h2_0 : ρ2 0 = n := by rw [hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide), h0]
  have h4_0 : ρ4 0 = n := by rw [hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), h2_0]
  have h6_0 : ρ6 0 = n := by rw [hρ6, setR62_ne (by decide), hρ5, setR62_ne (by decide), h4_0]
  have h8_0 : ρ8 0 = n := by rw [hρ8, setR62_ne (by decide), hρ7, setR62_ne (by decide), h6_0]
  have h10_0 : ρ10 0 = n := by rw [hρ10, setR62_ne (by decide), hρ9, setR62_ne (by decide), h8_0]
  have h12_0 : ρ12 0 = n := by rw [hρ12, setR62_ne (by decide), hρ11, setR62_ne (by decide), h10_0]
  have h14_0 : ρ14 0 = n := by rw [hρ14, setR62_ne (by decide), hρ13, setR62_ne (by decide), h12_0]
  have h16_0 : ρ16 0 = n := by rw [hρ16, setR62_ne (by decide), hρ15, setR62_ne (by decide), h14_0]
  have h18_0 : ρ18 0 = n := by rw [hρ18, setR62_ne (by decide), hρ17, setR62_ne (by decide), h16_0]
  have h18_1 : ρ18 1 = n + 3 := by
    rw [hρ18, setR62_ne (by decide), hρ17, setR62_ne (by decide), hρ16, setR62_ne (by decide), hρ15, setR62_ne (by decide),
        hρ14, setR62_ne (by decide), hρ13, setR62_ne (by decide), hρ12, setR62_ne (by decide), hρ11, setR62_ne (by decide),
        hρ10, setR62_ne (by decide), hρ9, setR62_ne (by decide), hρ8, setR62_ne (by decide), hρ7, setR62_ne (by decide),
        hρ6, setR62_ne (by decide), hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide),
        hρ2, setR_same, hρ1, setR_same, hz0 1 (by decide), h0]; omega
  have h18_2 : ρ18 2 = 2 * n + 6 := by
    rw [hρ18, setR62_ne (by decide), hρ17, setR62_ne (by decide), hρ16, setR62_ne (by decide), hρ15, setR62_ne (by decide),
        hρ14, setR62_ne (by decide), hρ13, setR62_ne (by decide), hρ12, setR62_ne (by decide), hρ11, setR62_ne (by decide),
        hρ10, setR62_ne (by decide), hρ9, setR62_ne (by decide), hρ8, setR62_ne (by decide), hρ7, setR62_ne (by decide),
        hρ6, setR62_ne (by decide), hρ5, setR62_ne (by decide), hρ4, setR_same, hρ3, setR_same, h2_0,
        hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide), hz0 2 (by decide)]; omega
  have h18_3 : ρ18 3 = 3 * n + 9 := by
    rw [hρ18, setR62_ne (by decide), hρ17, setR62_ne (by decide), hρ16, setR62_ne (by decide), hρ15, setR62_ne (by decide),
        hρ14, setR62_ne (by decide), hρ13, setR62_ne (by decide), hρ12, setR62_ne (by decide), hρ11, setR62_ne (by decide),
        hρ10, setR62_ne (by decide), hρ9, setR62_ne (by decide), hρ8, setR62_ne (by decide), hρ7, setR62_ne (by decide),
        hρ6, setR_same, hρ5, setR_same, h4_0, hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide),
        hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide), hz0 3 (by decide)]; omega
  have h18_4 : ρ18 4 = 4 * n + 12 := by
    rw [hρ18, setR62_ne (by decide), hρ17, setR62_ne (by decide), hρ16, setR62_ne (by decide), hρ15, setR62_ne (by decide),
        hρ14, setR62_ne (by decide), hρ13, setR62_ne (by decide), hρ12, setR62_ne (by decide), hρ11, setR62_ne (by decide),
        hρ10, setR62_ne (by decide), hρ9, setR62_ne (by decide), hρ8, setR_same, hρ7, setR_same, h6_0,
        hρ6, setR62_ne (by decide), hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide),
        hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide), hz0 4 (by decide)]; omega
  have h18_5 : ρ18 5 = 5 * n + 15 := by
    rw [hρ18, setR62_ne (by decide), hρ17, setR62_ne (by decide), hρ16, setR62_ne (by decide), hρ15, setR62_ne (by decide),
        hρ14, setR62_ne (by decide), hρ13, setR62_ne (by decide), hρ12, setR62_ne (by decide), hρ11, setR62_ne (by decide),
        hρ10, setR_same, hρ9, setR_same, h8_0, hρ8, setR62_ne (by decide), hρ7, setR62_ne (by decide),
        hρ6, setR62_ne (by decide), hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide),
        hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide), hz0 5 (by decide)]; omega
  have h18_6 : ρ18 6 = n + 2 := by
    rw [hρ18, setR62_ne (by decide), hρ17, setR62_ne (by decide), hρ16, setR62_ne (by decide), hρ15, setR62_ne (by decide),
        hρ14, setR62_ne (by decide), hρ13, setR62_ne (by decide), hρ12, setR_same, hρ11, setR_same, h10_0,
        hρ10, setR62_ne (by decide), hρ9, setR62_ne (by decide), hρ8, setR62_ne (by decide), hρ7, setR62_ne (by decide),
        hρ6, setR62_ne (by decide), hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide),
        hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide), hz0 6 (by decide)]; omega
  have h18_7 : ρ18 7 = n + 3 := by
    rw [hρ18, setR62_ne (by decide), hρ17, setR62_ne (by decide), hρ16, setR62_ne (by decide), hρ15, setR62_ne (by decide),
        hρ14, setR_same, hρ13, setR_same, h12_0, hρ12, setR62_ne (by decide), hρ11, setR62_ne (by decide),
        hρ10, setR62_ne (by decide), hρ9, setR62_ne (by decide), hρ8, setR62_ne (by decide), hρ7, setR62_ne (by decide),
        hρ6, setR62_ne (by decide), hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide),
        hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide), hz0 7 (by decide)]; omega
  have h18_8 : ρ18 8 = 2 * n + 4 := by
    rw [hρ18, setR62_ne (by decide), hρ17, setR62_ne (by decide), hρ16, setR_same, hρ15, setR_same, h14_0,
        hρ14, setR62_ne (by decide), hρ13, setR62_ne (by decide), hρ12, setR62_ne (by decide), hρ11, setR62_ne (by decide),
        hρ10, setR62_ne (by decide), hρ9, setR62_ne (by decide), hρ8, setR62_ne (by decide), hρ7, setR62_ne (by decide),
        hρ6, setR62_ne (by decide), hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide),
        hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide), hz0 8 (by decide)]; omega
  have h18_9 : ρ18 9 = 5 * n + 16 := by
    rw [hρ18, setR_same, hρ17, setR_same, h16_0, hρ16, setR62_ne (by decide), hρ15, setR62_ne (by decide),
        hρ14, setR62_ne (by decide), hρ13, setR62_ne (by decide), hρ12, setR62_ne (by decide), hρ11, setR62_ne (by decide),
        hρ10, setR62_ne (by decide), hρ9, setR62_ne (by decide), hρ8, setR62_ne (by decide), hρ7, setR62_ne (by decide),
        hρ6, setR62_ne (by decide), hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide),
        hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide), hz0 9 (by decide)]; omega
  have h18_z10 : ZeroFrom 10 ρ18 := fun i hi => by
    rw [hρ18, setR62_ne (by omega), hρ17, setR62_ne (by omega), hρ16, setR62_ne (by omega), hρ15, setR62_ne (by omega),
        hρ14, setR62_ne (by omega), hρ13, setR62_ne (by omega), hρ12, setR62_ne (by omega), hρ11, setR62_ne (by omega),
        hρ10, setR62_ne (by omega), hρ9, setR62_ne (by omega), hρ8, setR62_ne (by omega), hρ7, setR62_ne (by omega),
        hρ6, setR62_ne (by omega), hρ5, setR62_ne (by omega), hρ4, setR62_ne (by omega), hρ3, setR62_ne (by omega),
        hρ2, setR62_ne (by omega), hρ1, setR62_ne (by omega)]
    exact hz0 i (by omega)
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6
    (runs_seq s7 (runs_seq s8 (runs_seq s9 (runs_seq s10 (runs_seq s11 (runs_seq s12
    (runs_seq s13 (runs_seq s14 (runs_seq s15 (runs_seq s16 (runs_seq s17 s18))))))))))))))))
  simp only [List.append_nil] at hseq
  refine ⟨ρ18, h18_0, h18_1, h18_2, h18_3, h18_4, h18_5, h18_6, h18_7, h18_8, h18_9, h18_z10,
    runs_mono ?_ hseq⟩
  rw [h0, h2_0, h4_0, h6_0, h8_0, h10_0, h12_0, h14_0, h16_0]
  omega

/-- Header emitter for `cfSweepWitnessFamily` on `Stmt 61`: computes `cfSwAnc n` into reg `19`,
    emits `encodeHeader (cfSwAnc n) (ρ 5)`, zeroes reg `19` and reg `0`. -/
private def emitCFSwHdr : Stmt 61 :=
  .seq (liftStmt (by decide : 49 ≤ 61) (addCfOffSH49 7 8 10))
  (.seq (addCopies 0 19 25 4)
  (.seq (addIncs 19 16)
  (.seq (addCopies 8 19 25 2)
  (.seq (addCopies 6 12 25 1)
  (.seq (addCopies 7 13 25 1)
  (.seq (liftStmt (by decide : 49 ≤ 61) (shiftStmt 12 (addShorHalfSize37 0 1 8)))
  (.seq (addCopies 20 19 25 1)
  (.seq (zeroReg 20)
  (.seq (zeroReg 13)
  (.seq (zeroReg 12)
  (.seq (emitQHeader 19 5 24 25 26 27)
  (.seq (zeroReg 19)
        (zeroReg 0)))))))))))))

set_option maxHeartbeats 4000000 in
private theorem emitCFSwHdr_spec (n : Nat) (ρ : Regs 61)
    (h0 : ρ 0 = n) (h5 : ρ 5 = 5 * n + 15) (h6 : ρ 6 = n + 2) (h7 : ρ 7 = n + 3) (h8 : ρ 8 = 2 * n + 4)
    (hz10 : ZeroFrom 10 ρ) :
    Runs [] emitCFSwHdr ρ 0 (setR ρ 0 0) 0
      ((n + 3) * (1500 * cfSwTotal n + 1300) + 2000 * cfSwTotal n + 2000)
      (encodeHeader (cfSwAnc n) (5 * n + 15)) := by
  have hm_n : n ≤ cfSwTotal n := by unfold cfSwTotal cfSwAnc; omega
  have hm_w1 : n + 3 ≤ cfSwTotal n := by unfold cfSwTotal cfSwAnc; omega
  have hm_t : 2 * n + 4 ≤ cfSwTotal n := by unfold cfSwTotal cfSwAnc; omega
  have hm_o : 5 * n + 15 ≤ cfSwTotal n := by unfold cfSwTotal cfSwAnc; omega
  have hm_a : cfSwAnc n ≤ cfSwTotal n := by unfold cfSwTotal; omega
  have hm_cf : cfSize (n + 2) (2 * n + 4) ≤ cfSwTotal n := by
    unfold cfSwTotal cfSwAnc cfSweepSize cfStepSize csOffSH; omega
  have hm_sh : shorHalfSize (n + 2) ≤ cfSwTotal n := by
    unfold cfSwTotal cfSwAnc cfSweepSize cfStepSize; omega
  have hm19 : 19 ≤ cfSwTotal n := by
    have hsz : 2 * n + 4 ≤ cfSweepSize (n + 2) (2 * n + 4) := by
      unfold cfSweepSize
      omega
    have hanc : 4 * n + 16 + (2 * n + 4) ≤ cfSwAnc n := by
      unfold cfSwAnc
      omega
    have htot : n + (4 * n + 16 + (2 * n + 4)) ≤ cfSwTotal n := by
      unfold cfSwTotal
      exact Nat.add_le_add_left hanc n
    omega
  let σ0 : Regs 49 := fun i => ρ (liftReg (by decide : 49 ≤ 61) i)
  have s1' := addCfOffSH49_spec (m := cfSwTotal n) (w := []) 7 8 10
    (by decide) (by decide) (by decide) (n + 2) (2 * n + 4) σ0 0
    (fun i hi => hz10 (liftReg (by decide : 49 ≤ 61) i) (by dsimp [liftReg]; omega))
    h7 h8 (by
      have hσ : σ0 10 = 0 := by
        dsimp [σ0, liftReg]
        exact hz10 _ (by decide)
      omega) hm_t hm_cf
  have s1 := runs_liftStmt_setR (by decide : 49 ≤ 61) s1' ρ (fun _ => rfl)
  have h10_0 : σ0 10 = 0 := hz10 10 (by decide)
  rw [h10_0, Nat.zero_add] at s1
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 19 (csOffSH (n + 2) (2 * n + 4)) := ⟨_, rfl⟩
  rw [show liftReg (by decide : 49 ≤ 61) 19 = (19 : Fin 62) from rfl, ← hρ1] at s1
  have s2 := addCopies_spec (w := []) (0 : Fin 62) 19 25 (by decide) (by decide) (by decide) 4 ρ1 0
    (by rw [hρ1, setR62_ne (by decide)]; exact hz10 25 (by decide))
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 19 (ρ1 19 + 4 * ρ1 0) := ⟨_, rfl⟩; rw [← hρ2] at s2
  have s3 := addIncs_spec (w := []) (19 : Fin 62) 16 ρ2 0
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 19 (ρ2 19 + 16) := ⟨_, rfl⟩; rw [← hρ3] at s3
  have s4 := addCopies_spec (w := []) (8 : Fin 62) 19 25 (by decide) (by decide) (by decide) 2 ρ3 0
    (by rw [hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]; exact hz10 25 (by decide))
  obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 19 (ρ3 19 + 2 * ρ3 8) := ⟨_, rfl⟩; rw [← hρ4] at s4
  have s5 := addCopies_spec (w := []) (6 : Fin 62) 12 25 (by decide) (by decide) (by decide) 1 ρ4 0
    (by rw [hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]; exact hz10 25 (by decide))
  obtain ⟨ρ5, hρ5⟩ : ∃ x, x = setR ρ4 12 (ρ4 12 + 1 * ρ4 6) := ⟨_, rfl⟩; rw [← hρ5] at s5
  have s6 := addCopies_spec (w := []) (7 : Fin 62) 13 25 (by decide) (by decide) (by decide) 1 ρ5 0
    (by rw [hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide)]; exact hz10 25 (by decide))
  obtain ⟨ρ6, hρ6⟩ : ∃ x, x = setR ρ5 13 (ρ5 13 + 1 * ρ5 7) := ⟨_, rfl⟩; rw [← hρ6] at s6
  have h1_0 : ρ1 0 = n := by rw [hρ1, setR62_ne (by decide), h0]
  have h3_8 : ρ3 8 = 2 * n + 4 := by rw [hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide), h8]
  have h4_6 : ρ4 6 = n + 2 := by rw [hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide), h6]
  have h5_7 : ρ5 7 = n + 3 := by rw [hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide), h7]
  have h6_12 : ρ6 12 = n + 2 := by
    rw [hρ6, setR62_ne (by decide), hρ5, setR_same, h4_6,
        hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide),
        hz10 12 (by decide)]; omega
  have h6_13 : ρ6 13 = n + 3 := by
    rw [hρ6, setR_same, h5_7, hρ5, setR62_ne (by decide),
        hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide),
        hz10 13 (by decide)]; omega
  have h6_20 : ρ6 20 = 0 := by
    rw [hρ6, setR62_ne (by decide), hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide),
        hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide), hz10 20 (by decide)]
  let σ6 : Regs 49 := fun i => ρ6 (liftReg (by decide : 49 ≤ 61) i)
  let τ6 : Regs 37 := fun i => σ6 (shiftReg 12 37 i)
  have s7'' := addShorHalfSize37_spec (m := cfSwTotal n) (w := []) 0 1 8
    (by decide) (by decide) (by decide) (by decide) (by decide) (n + 2) τ6 0
    (fun i hi => by
      have hi10 : 10 ≤ i.val := hi
      have hidx : 12 + i.val < 62 := by
        have : i.val < 38 := i.isLt
        omega
      let j : Fin 62 := ⟨12 + i.val, hidx⟩
      change ρ6 (liftReg (by decide : 49 ≤ 61) (shiftReg 12 37 i)) = 0
      have hjeq : liftReg (by decide : 49 ≤ 61) (shiftReg 12 37 i) = j := Fin.ext rfl
      have hjv : j.val = 12 + i.val := rfl
      have h22 : 22 ≤ j.val := by
        rw [hjv]
        exact Nat.add_le_add_left hi10 12
      have hne13 : (13 : Nat) ≠ j.val :=
        Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide : (13 : Nat) < 22) h22)
      have hne12 : (12 : Nat) ≠ j.val :=
        Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide : (12 : Nat) < 22) h22)
      have hne19 : (19 : Nat) ≠ j.val :=
        Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide : (19 : Nat) < 22) h22)
      have h10 : 10 ≤ j.val := Nat.le_trans (by decide : (10 : Nat) ≤ 22) h22
      rw [hjeq, hρ6, setR62_ne hne13, hρ5, setR62_ne hne12, hρ4, setR62_ne hne19,
          hρ3, setR62_ne hne19, hρ2, setR62_ne hne19, hρ1, setR62_ne hne19]
      exact hz10 j h10)
    (by dsimp [τ6, σ6, shiftReg, liftReg]; exact h6_12)
    (by dsimp [τ6, σ6, shiftReg, liftReg]; exact h6_13)
    hm_sh hm19
  have s7' := runs_shiftStmt (d := 12) s7'' σ6 (fun _ => rfl)
  have hpatch : patchHi 12 37 σ6 (setR τ6 8 (τ6 8 + shorHalfSize (n + 2))) =
      setR σ6 20 (shorHalfSize (n + 2)) := by
    funext j; dsimp only [patchHi]; split
    · next hj =>
      have hjlt : j.val - 12 < 38 :=
        (Nat.sub_lt_iff_lt_add hj).mpr (by
          have : j.val < 50 := j.isLt
          simpa using this)
      by_cases h20 : j.val = 20
      · have hj1 : (⟨j.val - 12, hjlt⟩ : Fin 38) = 8 := Fin.ext (by
          change j.val - 12 = 8
          rw [h20])
        have hj2 : j = 20 := Fin.ext h20
        rw [hj1, hj2, setR_same, setR_same]
        -- `⟨12 + 8, _⟩` is register 20, which is zero before the size is added.
        have hτ : τ6 8 = 0 := by
          dsimp [τ6, σ6, shiftReg, liftReg]
          exact h6_20
        rw [hτ, Nat.zero_add]
      · have hj1 : (⟨j.val - 12, hjlt⟩ : Fin 38) ≠ 8 := by
          intro e
          apply h20
          have hsub : j.val - 12 = 8 := congrArg Fin.val e
          exact (Nat.sub_eq_iff_eq_add hj).mp hsub
        have hj2 : j ≠ 20 := fun e => h20 (congrArg Fin.val e)
        rw [setR_other _ _ hj1, setR_other _ _ hj2]
        dsimp [τ6, shiftReg]
        refine congrArg σ6 (Fin.ext ?_)
        exact Nat.add_sub_of_le hj
    · next hj =>
      have hj2 : j ≠ 20 := fun e => hj (by rw [e]; decide)
      rw [setR_other _ _ hj2]
  rw [hpatch] at s7'
  have s7 := runs_liftStmt_setR (by decide : 49 ≤ 61) s7' ρ6 (fun _ => rfl)
  obtain ⟨ρ7, hρ7⟩ : ∃ x, x = setR ρ6 20 (shorHalfSize (n + 2)) := ⟨_, rfl⟩
  rw [show liftReg (by decide : 49 ≤ 61) 20 = (20 : Fin 62) from rfl, ← hρ7] at s7
  have s8 := addCopies_spec (w := []) (20 : Fin 62) 19 25 (by decide) (by decide) (by decide) 1 ρ7 0
    (by rw [hρ7, setR62_ne (by decide), hρ6, setR62_ne (by decide), hρ5, setR62_ne (by decide),
            hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide),
            hρ1, setR62_ne (by decide)]; exact hz10 25 (by decide))
  obtain ⟨ρ8, hρ8⟩ : ∃ x, x = setR ρ7 19 (ρ7 19 + 1 * ρ7 20) := ⟨_, rfl⟩; rw [← hρ8] at s8
  have h7_20 : ρ7 20 = shorHalfSize (n + 2) := by rw [hρ7, setR_same]
  have h8_20 : ρ8 20 = shorHalfSize (n + 2) := by rw [hρ8, setR62_ne (by decide), h7_20]
  have s9 := zeroReg_spec (w := []) (20 : Fin 62) (shorHalfSize (n + 2)) ρ8 0 h8_20
  obtain ⟨ρ9, hρ9⟩ : ∃ x, x = setR ρ8 20 0 := ⟨_, rfl⟩; rw [← hρ9] at s9
  have h9_13 : ρ9 13 = n + 3 := by
    rw [hρ9, setR62_ne (by decide), hρ8, setR62_ne (by decide), hρ7, setR62_ne (by decide), h6_13]
  have s10 := zeroReg_spec (w := []) (13 : Fin 62) (n + 3) ρ9 0 h9_13
  obtain ⟨ρ10, hρ10⟩ : ∃ x, x = setR ρ9 13 0 := ⟨_, rfl⟩; rw [← hρ10] at s10
  have h10_12 : ρ10 12 = n + 2 := by
    rw [hρ10, setR62_ne (by decide), hρ9, setR62_ne (by decide), hρ8, setR62_ne (by decide),
        hρ7, setR62_ne (by decide), h6_12]
  have s11 := zeroReg_spec (w := []) (12 : Fin 62) (n + 2) ρ10 0 h10_12
  obtain ⟨ρ11, hρ11⟩ : ∃ x, x = setR ρ10 12 0 := ⟨_, rfl⟩; rw [← hρ11] at s11
  have h11_19 : ρ11 19 = cfSwAnc n := by
    rw [hρ11, setR62_ne (by decide), hρ10, setR62_ne (by decide), hρ9, setR62_ne (by decide),
        hρ8, setR_same, h7_20, hρ7, setR62_ne (by decide), hρ6, setR62_ne (by decide), hρ5, setR62_ne (by decide),
        hρ4, setR_same, h3_8, hρ3, setR_same, hρ2, setR_same, h1_0, hρ1, setR_same]
    unfold cfSwAnc cfSweepSize cfStepSize; omega
  have h11_5 : ρ11 5 = 5 * n + 15 := by
    rw [hρ11, setR62_ne (by decide), hρ10, setR62_ne (by decide), hρ9, setR62_ne (by decide),
        hρ8, setR62_ne (by decide), hρ7, setR62_ne (by decide), hρ6, setR62_ne (by decide),
        hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide), hρ3, setR62_ne (by decide),
        hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide), h5]
  have h11_z24 : ZeroFrom 24 ρ11 := fun i hi => by
    rw [hρ11, setR62_ne (by omega), hρ10, setR62_ne (by omega), hρ9, setR62_ne (by omega),
        hρ8, setR62_ne (by omega), hρ7, setR62_ne (by omega), hρ6, setR62_ne (by omega),
        hρ5, setR62_ne (by omega), hρ4, setR62_ne (by omega), hρ3, setR62_ne (by omega),
        hρ2, setR62_ne (by omega), hρ1, setR62_ne (by omega)]
    exact hz10 i (by omega)
  have s12 := emitQHeader_spec (w := []) (19 : Fin 62) 5 24 25 26 27
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ11 0 (h11_z24 24 (by decide)) (h11_z24 25 (by decide)) (h11_z24 26 (by decide)) (h11_z24 27 (by decide))
  rw [h11_19, h11_5] at s12
  have s13 := zeroReg_spec (w := []) (19 : Fin 62) (cfSwAnc n) ρ11 0 h11_19
  obtain ⟨ρ13, hρ13⟩ : ∃ x, x = setR ρ11 19 0 := ⟨_, rfl⟩; rw [← hρ13] at s13
  have h13_0 : ρ13 0 = n := by
    rw [hρ13, setR62_ne (by decide), hρ11, setR62_ne (by decide), hρ10, setR62_ne (by decide),
        hρ9, setR62_ne (by decide), hρ8, setR62_ne (by decide), hρ7, setR62_ne (by decide),
        hρ6, setR62_ne (by decide), hρ5, setR62_ne (by decide), hρ4, setR62_ne (by decide),
        hρ3, setR62_ne (by decide), hρ2, setR62_ne (by decide), hρ1, setR62_ne (by decide), h0]
  have s14 := zeroReg_spec (w := []) (0 : Fin 62) n ρ13 0 h13_0
  have hfin : setR ρ13 0 0 = setR ρ 0 0 := by
    funext i; by_cases hi : i = 0
    · subst hi; rw [setR_same, setR_same]
    · rw [setR_other _ _ hi, setR_other _ _ hi]
      by_cases h19 : i = 19
      · subst h19; rw [hρ13, setR_same, hz10 19 (by decide)]
      rw [hρ13, setR_other _ _ h19]
      by_cases h12 : i = 12
      · subst h12; rw [hρ11, setR_same, hz10 12 (by decide)]
      rw [hρ11, setR_other _ _ h12]
      by_cases h13 : i = 13
      · subst h13; rw [hρ10, setR_same, hz10 13 (by decide)]
      rw [hρ10, setR_other _ _ h13]
      by_cases h20 : i = 20
      · subst h20; rw [hρ9, setR_same, hz10 20 (by decide)]
      rw [hρ9, setR_other _ _ h20, hρ8, setR_other _ _ h19, hρ7, setR_other _ _ h20,
          hρ6, setR_other _ _ h13, hρ5, setR_other _ _ h12, hρ4, setR_other _ _ h19,
          hρ3, setR_other _ _ h19, hρ2, setR_other _ _ h19, hρ1, setR_other _ _ h19]
  rw [hfin] at s14
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6
    (runs_seq s7 (runs_seq s8 (runs_seq s9 (runs_seq s10 (runs_seq s11 (runs_seq s12
    (runs_seq s13 s14))))))))))))
  simp only [List.nil_append, List.append_nil] at hseq
  refine runs_mono ?_ hseq
  rw [h1_0, h3_8, h4_6, h5_7, h7_20]
  clear s1 s1' s2 s3 s4 s5 s6 s7 s7' s7'' s8 s9 s10 s11 s12 s13 s14 hseq hfin hpatch
    hρ1 hρ2 hρ3 hρ4 hρ5 hρ6 hρ7 hρ8 hρ9 hρ10 hρ11 hρ13 h11_z24
  have hc1 : (n + 3) * (396 * (n + 3) + 840) ≤ (n + 3) * (396 * cfSwTotal n + 840) :=
    Nat.mul_le_mul_left (n + 3) (by omega)
  have hsum : (n + 3) * (396 * cfSwTotal n + 840) + (n + 3) * (1080 * cfSwTotal n + 360) ≤
      (n + 3) * (1500 * cfSwTotal n + 1300) := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left (n + 3) (by omega)
  have hfin_c : ∀ A B C : Nat, A ≤ B → B + C ≤ (n + 3) * (1500 * cfSwTotal n + 1300) →
      A + 60 * cfSwTotal n + 450 + (4 * (16 * n + 10) + 1 + (2 * 16 + 1 + (2 * (16 * (2 * n + 4) + 10) + 1 +
      (1 * (16 * (n + 2) + 10) + 1 + (1 * (16 * (n + 3) + 10) + 1 + (C + 1300 * cfSwTotal n + 1200 +
      (1 * (16 * shorHalfSize (n + 2) + 10) + 1 + (6 * shorHalfSize (n + 2) + 2 +
      (6 * (n + 3) + 2 + (6 * (n + 2) + 2 + (96 * cfSwAnc n + 96 * (5 * n + 15) + 18 +
      (6 * cfSwAnc n + 2 + (6 * n + 2))))))))))))) ≤
      (n + 3) * (1500 * cfSwTotal n + 1300) + 2000 * cfSwTotal n + 2000 := by
    intros; omega
  exact hfin_c _ _ _ hc1 hsum

/-- Complete `RM.Stmt 61` emitter for `cfSweepWitnessFamily`. -/
def emitCfSweepWitnessFamily : Stmt 61 :=
  .seq setupCFSwRegs (.seq emitCFSwHdr (emitCfSweepWitnessAt 0 1 2 3 4 5 6 7 8 9))

set_option maxHeartbeats 4000000 in
/-- Polynomial upper bound on `cfSwTotal n`. -/
private theorem cfSwTotal_le (n : Nat) : cfSwTotal n ≤ 5800 * (n + 1) ^ 3 := by
  have hP1 : 1 ≤ n + 1 := Nat.succ_pos n
  have hP2 : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow 2 (n + 1) hP1
  have h3c : (n + 3) ^ 3 ≤ 27 * (n + 1) ^ 3 := by
    have h3 : n + 3 ≤ 3 * (n + 1) := by omega
    calc (n + 3) ^ 3 ≤ (3 * (n + 1)) ^ 3 := Nat.pow_le_pow_left h3 3
      _ = 3 ^ 3 * (n + 1) ^ 3 := Nat.mul_pow 3 (n + 1) 3
      _ = 27 * (n + 1) ^ 3 := rfl
  have h13 : n + 1 ≤ (n + 1) ^ 3 := by
    calc n + 1 = (n + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ (n + 1) * (n + 1) ^ 2 := Nat.mul_le_mul_left _ hP2
      _ = (n + 1) ^ 3 := by rw [Nat.mul_comm]; rfl
  have hTeu : (2 * n + 4) * euSize (n + 2) ≤ 1260 * (n + 1) ^ 3 := by
    have heu := euSize_le (n + 2)
    have h1 : euSize (n + 2) ≤ 315 * (n + 1) ^ 2 := by
      have hsq : (n + 2 + 1) ^ 2 ≤ 9 * (n + 1) ^ 2 := by
        have hn3 : n + 3 ≤ 3 * (n + 1) := by omega
        calc (n + 3) ^ 2 ≤ (3 * (n + 1)) ^ 2 := Nat.pow_le_pow_left hn3 2
          _ = 9 * (n + 1) ^ 2 := by rw [Nat.mul_pow]
      have heu' : euSize (n + 2) ≤ 35 * (9 * (n + 1) ^ 2) :=
        Nat.le_trans heu (Nat.mul_le_mul_left 35 hsq)
      have heq : 35 * (9 * (n + 1) ^ 2) = 315 * (n + 1) ^ 2 := by rw [← Nat.mul_assoc]
      exact Nat.le_trans heu' (Nat.le_of_eq heq)
    calc (2 * n + 4) * euSize (n + 2)
      _ ≤ (4 * (n + 1)) * (315 * (n + 1) ^ 2) := Nat.mul_le_mul (by omega) h1
      _ = 1260 * ((n + 1) ^ 2 * (n + 1)) := by
        simp only [Nat.mul_assoc]
        rw [Nat.mul_comm (n + 1) (315 * (n + 1) ^ 2), Nat.mul_assoc]
        rw [← Nat.mul_assoc 4 315, Nat.mul_assoc]
      _ = 1260 * (n + 1) ^ 3 := by rw [← Nat.pow_succ]
  have hsh := shorHalfSize_le (n + 2)
  have hsh3 : shorHalfSize (n + 2) ≤ 165 * (27 * (n + 1) ^ 3) :=
    Nat.le_trans hsh (Nat.mul_le_mul_left 165 h3c)
  have hsh' : shorHalfSize (n + 2) ≤ 4455 * (n + 1) ^ 3 := by
    have hmul : 165 * (27 * (n + 1) ^ 3) = 4455 * (n + 1) ^ 3 := by rw [← Nat.mul_assoc]
    exact Nat.le_trans hsh3 (Nat.le_of_eq hmul)
  have hcf : cfSize (n + 2) (2 * n + 4) = 4 * (n + 3) + 1 + (2 * n + 4) * euSize (n + 2) := rfl
  unfold cfSwTotal cfSwAnc cfSweepSize cfStepSize csOffSH
  omega

set_option maxHeartbeats 20000000 in
/-- Cost bound for the `cfSweepWitnessFamily` emitter. -/
private theorem cfSweepWitness_cost_le (n : Nat) :
    400 * n + 450 +
      (((n + 3) * (1500 * cfSwTotal n + 1300) + 2000 * cfSwTotal n + 2000) +
        ((2 * n + 4) * (2 * cfStepCost (n + 2) (2 * n + 4) (cfSwTotal n) + 768 * cfSwTotal n + 140) +
          2500 * cfSwTotal n + 1300)) ≤
      1000000000000 * (n + 1) ^ 7 := by
  have hP1 : 1 ≤ n + 1 := Nat.succ_pos n
  have hP0 : 0 < n + 1 := Nat.succ_pos n
  have hP3 : 1 ≤ (n + 1) ^ 3 := Nat.one_le_pow 3 (n + 1) hP1
  have hP4 : (n + 1) ^ 3 ≤ (n + 1) ^ 4 := Nat.pow_le_pow_right hP0 (by decide : 3 ≤ 4)
  have hP6 : (n + 1) ^ 3 ≤ (n + 1) ^ 6 := Nat.pow_le_pow_right hP0 (by decide : 3 ≤ 6)
  have hP67 : (n + 1) ^ 6 ≤ (n + 1) ^ 7 := Nat.pow_le_pow_right hP0 (by decide : 6 ≤ 7)
  have hm_le := cfSwTotal_le n
  have hstep_b : cfStepCost (n + 2) (2 * n + 4) (cfSwTotal n) + 10 ≤ 80000000000 * (n + 1) ^ 6 := by
    unfold cfStepCost
    have hinner2 : (n + 3) * ((n + 3) * (48768 * cfSwTotal n + 8412) +
        64400 * cfSwTotal n + 32600) + 56000 * cfSwTotal n + 36320 ≤
        5000000000 * (n + 1) ^ 5 := by
      have hlin : ∀ c1 c2 : Nat, c1 * cfSwTotal n + c2 ≤ (c1 * 5800 + c2) * (n + 1) ^ 3 :=
        fun c1 c2 => by
          calc c1 * cfSwTotal n + c2
            _ ≤ c1 * (5800 * (n + 1) ^ 3) + c2 * (n + 1) ^ 3 :=
                Nat.add_le_add (Nat.mul_le_mul_left c1 hm_le) (Nat.le_mul_of_pos_right c2 hP3)
            _ = (c1 * 5800 + c2) * (n + 1) ^ 3 := by rw [Nat.add_mul, Nat.mul_assoc]
      have hL1 : (n + 3) * (48768 * cfSwTotal n + 8412) + (64400 * cfSwTotal n + 32600) ≤
          (3 * (48768 * 5800 + 8412) + (64400 * 5800 + 32600)) * (n + 1) ^ 4 := by
        have a1 : (n + 3) * (48768 * cfSwTotal n + 8412) ≤
            (3 * (48768 * 5800 + 8412)) * (n + 1) ^ 4 := by
          calc (n + 3) * (48768 * cfSwTotal n + 8412)
            _ ≤ (3 * (n + 1)) * ((48768 * 5800 + 8412) * (n + 1) ^ 3) :=
                Nat.mul_le_mul (by omega) (hlin 48768 8412)
            _ = (3 * (48768 * 5800 + 8412)) * ((n + 1) ^ 3 * (n + 1)) := by
              simp only [Nat.mul_assoc]
              rw [Nat.mul_comm (n + 1) ((48768 * 5800 + 8412) * (n + 1) ^ 3), Nat.mul_assoc]
            _ = (3 * (48768 * 5800 + 8412)) * (n + 1) ^ 4 := by rw [← Nat.pow_succ]
        have a2 := Nat.le_trans (hlin 64400 32600) (Nat.mul_le_mul_left _ hP4)
        calc (n + 3) * (48768 * cfSwTotal n + 8412) + (64400 * cfSwTotal n + 32600)
          _ ≤ (3 * (48768 * 5800 + 8412)) * (n + 1) ^ 4 + (64400 * 5800 + 32600) * (n + 1) ^ 4 :=
              Nat.add_le_add a1 a2
          _ = _ := (Nat.add_mul _ _ _).symm
      have hP5 : (n + 1) ^ 3 ≤ (n + 1) ^ 5 :=
        Nat.le_trans hP4 (Nat.pow_le_pow_right hP0 (by decide : 4 ≤ 5))
      have a1 : (n + 3) * ((n + 3) * (48768 * cfSwTotal n + 8412) + 64400 * cfSwTotal n + 32600) ≤
          (3 * (3 * (48768 * 5800 + 8412) + (64400 * 5800 + 32600))) * (n + 1) ^ 5 := by
        calc (n + 3) * ((n + 3) * (48768 * cfSwTotal n + 8412) + 64400 * cfSwTotal n + 32600)
          _ = (n + 3) * ((n + 3) * (48768 * cfSwTotal n + 8412) + (64400 * cfSwTotal n + 32600)) := by
              rw [Nat.add_assoc]
          _ ≤ (3 * (n + 1)) * ((3 * (48768 * 5800 + 8412) + (64400 * 5800 + 32600)) * (n + 1) ^ 4) :=
              Nat.mul_le_mul (by omega) hL1
          _ = (3 * (3 * (48768 * 5800 + 8412) + (64400 * 5800 + 32600))) * ((n + 1) ^ 4 * (n + 1)) := by
            simp only [Nat.mul_assoc]
            rw [Nat.mul_comm (n + 1) ((3 * (48768 * 5800 + 8412) + (64400 * 5800 + 32600)) * (n + 1) ^ 4),
                Nat.mul_assoc]
          _ = _ := by rw [← Nat.pow_succ]
      have a2 := Nat.le_trans (hlin 56000 36320) (Nat.mul_le_mul_left _ hP5)
      calc (n + 3) * ((n + 3) * (48768 * cfSwTotal n + 8412) + 64400 * cfSwTotal n + 32600) +
            56000 * cfSwTotal n + 36320
        _ = (n + 3) * ((n + 3) * (48768 * cfSwTotal n + 8412) + 64400 * cfSwTotal n + 32600) +
            (56000 * cfSwTotal n + 36320) := by rw [Nat.add_assoc]
        _ ≤ (3 * (3 * (48768 * 5800 + 8412) + (64400 * 5800 + 32600))) * (n + 1) ^ 5 +
            (56000 * 5800 + 36320) * (n + 1) ^ 5 := Nat.add_le_add a1 a2
        _ = (3 * (3 * (48768 * 5800 + 8412) + (64400 * 5800 + 32600)) + (56000 * 5800 + 36320)) *
            (n + 1) ^ 5 := (Nat.add_mul _ _ _).symm
        _ ≤ 5000000000 * (n + 1) ^ 5 := Nat.mul_le_mul_right _ (by decide)
    have hb1 : (2 * n + 4) * ((n + 3) * ((n + 3) * (48768 * cfSwTotal n + 8412) +
        64400 * cfSwTotal n + 32600) + 56000 * cfSwTotal n + 36320) ≤
        20000000000 * (n + 1) ^ 6 := by
      calc (2 * n + 4) * ((n + 3) * ((n + 3) * (48768 * cfSwTotal n + 8412) +
            64400 * cfSwTotal n + 32600) + 56000 * cfSwTotal n + 36320)
        _ ≤ (4 * (n + 1)) * (5000000000 * (n + 1) ^ 5) := Nat.mul_le_mul (by omega) hinner2
        _ = 20000000000 * ((n + 1) ^ 5 * (n + 1)) := by
          simp only [Nat.mul_assoc]
          rw [Nat.mul_comm (n + 1) (5000000000 * (n + 1) ^ 5), Nat.mul_assoc]
          rw [← Nat.mul_assoc 4 5000000000, Nat.mul_assoc]
        _ = 20000000000 * (n + 1) ^ 6 := by rw [← Nat.pow_succ]
    have hb2 :
        (n + 3) * ((n + 3) * ((n + 3) * (172032 * cfSwTotal n + 29488) + 201264 * cfSwTotal n + 104750) +
          164320 * cfSwTotal n + 91742) + 58000 * cfSwTotal n + 34000 ≤
        50000000000 * (n + 1) ^ 6 :=
      poly6_bound (n + 3) (cfSwTotal n) 172032 29488 201264 104750 164320 91742 58000 34000
        50000000000 3 5800 (n + 1) (by omega) hm_le hP1 (by decide)
    -- cfStepCost + 10 = hb1-term + hb2-term + 10, and 10 ≤ 10 * P^6
    have h10 : 10 ≤ 10 * (n + 1) ^ 6 := Nat.le_mul_of_pos_right 10 (Nat.pow_pos hP0)
    have hsum1 := Nat.add_le_add hb1 hb2
    have hsum := Nat.add_le_add hsum1 h10
    have hfit : 20000000000 * (n + 1) ^ 6 + 50000000000 * (n + 1) ^ 6 + 10 * (n + 1) ^ 6 ≤
        80000000000 * (n + 1) ^ 6 := by
      rw [← Nat.add_mul, ← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (by decide)
    -- unfold already happened; match the sum
    have hre :
        (2 * n + 4) * ((n + 2 + 1) * ((n + 2 + 1) * (48768 * cfSwTotal n + 8412) +
            64400 * cfSwTotal n + 32600) + 56000 * cfSwTotal n + 36320) +
          ((n + 2 + 1) * ((n + 2 + 1) * ((n + 2 + 1) * (172032 * cfSwTotal n + 29488) +
            201264 * cfSwTotal n + 104750) + 164320 * cfSwTotal n + 91742) +
            58000 * cfSwTotal n + 34000) + 10 =
        (2 * n + 4) * ((n + 3) * ((n + 3) * (48768 * cfSwTotal n + 8412) +
            64400 * cfSwTotal n + 32600) + 56000 * cfSwTotal n + 36320) +
          ((n + 3) * ((n + 3) * ((n + 3) * (172032 * cfSwTotal n + 29488) + 201264 * cfSwTotal n + 104750) +
            164320 * cfSwTotal n + 91742) + 58000 * cfSwTotal n + 34000) + 10 := by
      simp only [show n + 2 + 1 = n + 3 from rfl]
    rw [show n + 2 + 1 = n + 3 from rfl]
    have hassoc :
        (2 * n + 4) *
              ((n + 3) * ((n + 3) * (48768 * cfSwTotal n + 8412) + 64400 * cfSwTotal n + 32600) +
                56000 * cfSwTotal n + 36320) +
            (n + 3) *
              ((n + 3) * ((n + 3) * (172032 * cfSwTotal n + 29488) + 201264 * cfSwTotal n + 104750) +
                164320 * cfSwTotal n + 91742) +
          58000 * cfSwTotal n + 34000 + 10 =
        (2 * n + 4) *
              ((n + 3) * ((n + 3) * (48768 * cfSwTotal n + 8412) + 64400 * cfSwTotal n + 32600) +
                56000 * cfSwTotal n + 36320) +
            ((n + 3) *
              ((n + 3) * ((n + 3) * (172032 * cfSwTotal n + 29488) + 201264 * cfSwTotal n + 104750) +
                164320 * cfSwTotal n + 91742) +
              58000 * cfSwTotal n + 34000) + 10 := by
      simp only [Nat.add_assoc]
    rw [hassoc]
    exact Nat.le_trans hsum hfit
  have hmain : (2 * n + 4) * (2 * cfStepCost (n + 2) (2 * n + 4) (cfSwTotal n) + 768 * cfSwTotal n + 140) ≤
      720000000000 * (n + 1) ^ 7 := by
    have hinner : 2 * cfStepCost (n + 2) (2 * n + 4) (cfSwTotal n) + 768 * cfSwTotal n + 140 ≤
        180000000000 * (n + 1) ^ 6 := by
      have h2 : 2 * cfStepCost (n + 2) (2 * n + 4) (cfSwTotal n) ≤
          2 * (80000000000 * (n + 1) ^ 6) :=
        Nat.mul_le_mul_left 2 (Nat.le_trans (Nat.le_add_right _ 10) hstep_b)
      have h2' : 2 * (80000000000 * (n + 1) ^ 6) = 160000000000 * (n + 1) ^ 6 := by
        rw [← Nat.mul_assoc]
      have h768 : 768 * cfSwTotal n ≤ 768 * (5800 * (n + 1) ^ 3) := Nat.mul_le_mul_left 768 hm_le
      have h768' : 768 * (5800 * (n + 1) ^ 3) = 4454400 * (n + 1) ^ 3 := by rw [← Nat.mul_assoc]
      have h768'' : 4454400 * (n + 1) ^ 3 ≤ 4454400 * (n + 1) ^ 6 := Nat.mul_le_mul_left _ hP6
      have h140 : 140 ≤ 140 * (n + 1) ^ 6 := Nat.le_mul_of_pos_right 140 (Nat.pow_pos hP0)
      have := Nat.add_le_add (Nat.add_le_add (Nat.le_trans h2 (Nat.le_of_eq h2'))
        (Nat.le_trans h768 (Nat.le_trans (Nat.le_of_eq h768') h768''))) h140
      have hfit : 160000000000 * (n + 1) ^ 6 + 4454400 * (n + 1) ^ 6 + 140 * (n + 1) ^ 6 ≤
          180000000000 * (n + 1) ^ 6 := by
        rw [← Nat.add_mul, ← Nat.add_mul]
        exact Nat.mul_le_mul_right _ (by decide)
      exact Nat.le_trans this hfit
    calc (2 * n + 4) * (2 * cfStepCost (n + 2) (2 * n + 4) (cfSwTotal n) + 768 * cfSwTotal n + 140)
      _ ≤ (4 * (n + 1)) * (180000000000 * (n + 1) ^ 6) := Nat.mul_le_mul (by omega) hinner
      _ = 720000000000 * ((n + 1) ^ 6 * (n + 1)) := by
        simp only [Nat.mul_assoc]
        rw [Nat.mul_comm (n + 1) (180000000000 * (n + 1) ^ 6), Nat.mul_assoc]
        rw [← Nat.mul_assoc 4 180000000000, Nat.mul_assoc]
      _ = 720000000000 * (n + 1) ^ 7 := by rw [← Nat.pow_succ]
      _ ≤ 720000000000 * (n + 1) ^ 7 := Nat.le_refl _
  have hhdr : 400 * n + 450 + ((n + 3) * (1500 * cfSwTotal n + 1300) + 2000 * cfSwTotal n + 2000) +
      2500 * cfSwTotal n + 1300 ≤ 100000000000 * (n + 1) ^ 7 := by
    have h1 := poly6_bound (n + 3) (cfSwTotal n) 0 0 0 0 1500 1300 4900 3750
      100000000000 3 5800 (n + 1) (by omega) hm_le hP1 (by decide)
    have hn_m : n ≤ cfSwTotal n := by unfold cfSwTotal cfSwAnc; omega
    have h2 : 100000000000 * (n + 1) ^ 6 ≤ 100000000000 * (n + 1) ^ 7 :=
      Nat.mul_le_mul_left _ hP67
    simp only [Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero] at h1
    have hmono :
        400 * n + 450 + ((n + 3) * (1500 * cfSwTotal n + 1300) + 2000 * cfSwTotal n + 2000) +
          2500 * cfSwTotal n + 1300 ≤
        (n + 3) * (1500 * cfSwTotal n + 1300) + 4900 * cfSwTotal n + 3750 := by
      have hn400 : 400 * n ≤ 400 * cfSwTotal n := Nat.mul_le_mul_left 400 hn_m
      have hconst : 400 * cfSwTotal n + 450 + 2000 + 1300 ≤ 400 * cfSwTotal n + 3750 := by omega
      have hm : 400 * cfSwTotal n + 2000 * cfSwTotal n + 2500 * cfSwTotal n ≤ 4900 * cfSwTotal n := by
        rw [← Nat.add_mul, ← Nat.add_mul]
        exact Nat.mul_le_mul_right _ (by decide)
      -- group linear terms
      have hL :
          400 * n + 450 + ((n + 3) * (1500 * cfSwTotal n + 1300) + 2000 * cfSwTotal n + 2000) +
            2500 * cfSwTotal n + 1300 ≤
          400 * cfSwTotal n + 450 + ((n + 3) * (1500 * cfSwTotal n + 1300) + 2000 * cfSwTotal n + 2000) +
            2500 * cfSwTotal n + 1300 :=
        Nat.add_le_add_right
          (Nat.add_le_add_right
            (Nat.add_le_add_right (Nat.add_le_add_right hn400 450) _) _) _
      have hR :
          400 * cfSwTotal n + 450 + ((n + 3) * (1500 * cfSwTotal n + 1300) + 2000 * cfSwTotal n + 2000) +
            2500 * cfSwTotal n + 1300 ≤
          (n + 3) * (1500 * cfSwTotal n + 1300) + 4900 * cfSwTotal n + 3750 := by
        let Q := (n + 3) * (1500 * cfSwTotal n + 1300)
        let m := cfSwTotal n
        have hEq :
            400 * m + 450 + (Q + 2000 * m + 2000) + 2500 * m + 1300 =
              Q + (400 * m + 2000 * m + 2500 * m) + 3750 := by
          calc 400 * m + 450 + (Q + 2000 * m + 2000) + 2500 * m + 1300
              = Q + (450 + (1300 + (2000 + (m * 400 + (m * 2000 + m * 2500))))) := by ac_rfl
            _ = Q + (450 + (1300 + (2000 + (400 * m + (2000 * m + 2500 * m))))) := by
                simp only [Nat.mul_comm]
            _ = Q + ((450 + 1300 + 2000) + (400 * m + 2000 * m + 2500 * m)) := by
                simp only [Nat.add_assoc]
            _ = Q + (3750 + (400 * m + 2000 * m + 2500 * m)) := by
                rw [show 450 + 1300 + 2000 = 3750 from by decide]
            _ = Q + (400 * m + 2000 * m + 2500 * m) + 3750 := by
                simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        change 400 * m + 450 + (Q + 2000 * m + 2000) + 2500 * m + 1300 ≤ Q + 4900 * m + 3750
        rw [hEq]
        exact Nat.add_le_add (Nat.add_le_add_left hm Q) (Nat.le_refl 3750)
      exact Nat.le_trans hL hR
    exact Nat.le_trans hmono (Nat.le_trans h1 h2)
  have hsum := Nat.add_le_add hhdr (Nat.add_le_add hmain (Nat.le_refl (0)))
  -- assemble
  have hfit : 100000000000 * (n + 1) ^ 7 + 720000000000 * (n + 1) ^ 7 ≤
      1000000000000 * (n + 1) ^ 7 := by
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by decide)
  have hre :
      400 * n + 450 +
        (((n + 3) * (1500 * cfSwTotal n + 1300) + 2000 * cfSwTotal n + 2000) +
          ((2 * n + 4) * (2 * cfStepCost (n + 2) (2 * n + 4) (cfSwTotal n) + 768 * cfSwTotal n + 140) +
            2500 * cfSwTotal n + 1300)) =
      (400 * n + 450 + ((n + 3) * (1500 * cfSwTotal n + 1300) + 2000 * cfSwTotal n + 2000) +
        2500 * cfSwTotal n + 1300) +
      ((2 * n + 4) * (2 * cfStepCost (n + 2) (2 * n + 4) (cfSwTotal n) + 768 * cfSwTotal n + 140)) := by
    generalize hC : cfStepCost (n + 2) (2 * n + 4) (cfSwTotal n) = C
    generalize hM : cfSwTotal n = M
    omega
  rw [hre]
  have := Nat.add_le_add hhdr hmain
  exact Nat.le_trans this hfit

set_option maxHeartbeats 4000000 in
/-- **PROVED (zero `sorry`).** The clean-ancilla Bennett Shor continued-fraction sweep factoring
    witness circuit family `cfSweepWitnessFamily` (`Stage4.SweepAG.cfSweepWitnessG`) is
    polynomial-time uniform (`PUniformQuantum cfSweepWitnessFamily`) in `O(n ^ 7)`
    register-machine steps (`≤ 1000000000000 * (n + 1) ^ 7`). -/
theorem cfSweepWitnessFamily_pUniform : PUniformQuantum cfSweepWitnessFamily := by
  unfold PUniformQuantum
  refine polyTime_of_rm emitCfSweepWitnessFamily
    (fun n => encodeQuantumCircuit (cfSweepWitnessFamily n))
    (fun n => 1000000000000 * (n + 1) ^ 7)
    (⟨1000000000000, 7, fun _ => Nat.le_refl _⟩)
    (fun n => by
      obtain ⟨ρ1, h1_0, h1_1, h1_2, h1_3, h1_4, h1_5, h1_6, h1_7, h1_8, h1_9, h1_z10, s1⟩ := setupCFSwRegs_spec n
      have s2 := emitCFSwHdr_spec n ρ1 h1_0 h1_5 h1_6 h1_7 h1_8 h1_z10
      obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 0 0 := ⟨_, rfl⟩; rw [← hρ2] at s2
      have h2_0 : ρ2 0 = 0 := by rw [hρ2, setR_same]
      have h2_1 : ρ2 1 = n + 3 := by rw [hρ2, setR62_ne (by decide), h1_1]
      have h2_2 : ρ2 2 = 2 * n + 6 := by rw [hρ2, setR62_ne (by decide), h1_2]
      have h2_3 : ρ2 3 = 3 * n + 9 := by rw [hρ2, setR62_ne (by decide), h1_3]
      have h2_4 : ρ2 4 = 4 * n + 12 := by rw [hρ2, setR62_ne (by decide), h1_4]
      have h2_5 : ρ2 5 = 5 * n + 15 := by rw [hρ2, setR62_ne (by decide), h1_5]
      have h2_6 : ρ2 6 = n + 2 := by rw [hρ2, setR62_ne (by decide), h1_6]
      have h2_7 : ρ2 7 = n + 3 := by rw [hρ2, setR62_ne (by decide), h1_7]
      have h2_8 : ρ2 8 = 2 * n + 4 := by rw [hρ2, setR62_ne (by decide), h1_8]
      have h2_9 : ρ2 9 = 5 * n + 16 := by rw [hρ2, setR62_ne (by decide), h1_9]
      have h2_z11 : ZeroFrom 11 ρ2 := fun i hi => by
        rw [hρ2, setR62_ne (by omega)]; exact h1_z10 i (by omega)
      have s3 := emitCfSweepWitnessAt_spec (m := cfSwTotal n) (w := []) 0 1 2 3 4 5 6 7 8 9
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        ρ2 0 h2_z11
        (by rw [h2_7, h2_6]) (by rw [h2_6]; omega)
        (by rw [h2_8]; omega)
        (by rw [h2_0, h2_6]; unfold cfSwTotal cfSwAnc; omega)
        (by rw [h2_1, h2_6]; unfold cfSwTotal cfSwAnc; omega)
        (by rw [h2_2, h2_6]; unfold cfSwTotal cfSwAnc; omega)
        (by rw [h2_3, h2_6]; unfold cfSwTotal cfSwAnc; omega)
        (by rw [h2_4, h2_6]; unfold cfSwTotal cfSwAnc; omega)
        (by rw [h2_5]; unfold cfSwTotal cfSwAnc; omega)
        (by rw [h2_9, h2_6, h2_8]; unfold cfSwTotal cfSwAnc; omega)
        (by rw [h2_8]; unfold cfSwTotal cfSwAnc; omega)
        (by rw [h2_0, h2_6, h2_8, h2_9]; unfold Out; omega)
        (by rw [h2_1, h2_6, h2_8, h2_9]; unfold Out; omega)
        (by rw [h2_2, h2_6, h2_8, h2_9]; unfold Out; omega)
        (by rw [h2_3, h2_6, h2_8, h2_9]; unfold Out; omega)
        (by rw [h2_4, h2_6, h2_8, h2_9]; unfold Out; omega)
        (by rw [h2_5, h2_9]; omega)
      rw [h2_0, h2_1, h2_2, h2_3, h2_4, h2_5, h2_6, h2_8, h2_9] at s3
      have hseq := runs_seq s1 (runs_seq s2 s3)
      simp only [List.nil_append] at hseq
      have hout :
          encodeHeader (cfSwAnc n) (5 * n + 15) ++
          encodeQuantumGates (compile (cfSwTotal n)
            (cfSweepWitnessG 0 (n + 3) (2 * n + 6) (3 * n + 9) (4 * n + 12) (5 * n + 15)
              (n + 2) (2 * n + 4) (5 * n + 16))) =
          encodeQuantumCircuit (cfSweepWitnessFamily n) := by
        unfold encodeQuantumCircuit cfSweepWitnessFamily cfSwTotal cfSwOut; rfl
      rw [hout] at hseq
      refine ⟨ρ2, 0, ?_⟩
      exact runs_mono (cfSweepWitness_cost_le n) hseq)

end PvsBQP.Stage4.RMEmitSweep
