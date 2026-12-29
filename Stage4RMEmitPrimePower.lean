-- Verified partial slice: Sections 0-2b (size/palindrome helpers, Or2, CmStep, CappedMulClean, liftStmt/call25On49).
-- Next residual: wire real child emitters into emitShorPostProcUnifiedAt + PUniformQuantum.

/-
  Stage4RMEmitPrimePower.lean — Stage 4: Tiered RM Emitters and `PUniformQuantum` for
  `Stage4PrimePowerAG` (`cappedMulCleanG`, `cappedPowLeG`, `nthRootCleanG`,
  `ppStepWitnessG`, `primePowerWitnessG`)

  Zero `sorry`, zero `admit`, zero `native_decide`.
-/
import Stage4PrimePowerAG
import Stage4RMEmitGcdWitness

namespace PvsBQP.Stage4.RMEmitPrimePower

open PvsBQP
open PvsBQP.RM
open PvsBQP.Stage4
open PvsBQP.Stage4.Arith
open PvsBQP.Stage4.PolySize
open PvsBQP.Stage4.DivVerify
open PvsBQP.Stage4.PostProc
open PvsBQP.Stage4.PrimePowerAG
open PvsBQP.Stage4.RMEmit
open PvsBQP.Stage4.RMEmitAG
open PvsBQP.Stage4.RMEmitAnd
open PvsBQP.Stage4.RMEmitArith
open PvsBQP.Stage4.RMEmitDiv
open PvsBQP.Stage4.RMEmitDivFull
open PvsBQP.Stage4.RMEmitDivCheck
open PvsBQP.Stage4.RMEmitGcd
open PvsBQP.Stage4.RMEmitGcdClean
open PvsBQP.Stage4.RMEmitGcdWitness

/-! ## 0. Local combinators, palindrome lemmas, and closed-form size helpers -/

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

private theorem setR_ne {k : Nat} {ρ : Regs k} {a b : Fin (k + 1)} {v : Nat}
    (h : b.val ≠ a.val) : setR ρ a v b = ρ b :=
  setR_other ρ v (fun heq => h (congrArg Fin.val heq))

private theorem zeroReg_run {k : Nat} {w : List OutSym} (r : Fin (k + 1)) (ρ : Regs k) (pos : Nat) :
    Runs w (zeroReg r) ρ pos (setR ρ r 0) pos (6 * ρ r + 2) [] :=
  zeroReg_spec (w := w) r (ρ r) ρ pos rfl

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

/-- Palindrome lemma: `cappedPowLeG` is self-reverse. -/
theorem cappedPowLeG_reverse (Tb Nb out W e p : Nat) :
    (cappedPowLeG Tb Nb out W e p).reverse = cappedPowLeG Tb Nb out W e p := by
  unfold cappedPowLeG
  simp only [List.reverse_append, List.reverse_reverse, List.reverse_singleton, List.append_assoc]

/-- Palindrome lemma: `ppStepWitnessG` is self-reverse (via `divCheckG_reverse`). -/
theorem ppStepWitnessG_reverse (Nb Kb out w e p : Nat) :
    (ppStepWitnessG Nb Kb out w e p).reverse = ppStepWitnessG Nb Kb out w e p := by
  unfold ppStepWitnessG
  simp only [List.reverse_append, List.reverse_reverse, divCheckG_reverse, List.append_assoc]

/-- Closed-form size helpers. -/
theorem cappedMulSize_closed (W : Nat) :
    cappedMulSize W = W + 1 + W * (4 * W + 7) := rfl

theorem nrSize_closed (W e : Nat) :
    nrSize W e = (e + 1) * (W + 2) + W * (4 * W + 7) + 6 * W + 3 := by
  unfold nrSize cpLeSize cpChainSize cappedMulSize cmStepSize geqSize
  omega

/-! ## 1. `Stmt 25` emitters: `or2G`, `cmStepG`, and their reverses (`ZeroFrom 14`) -/

/-- State-preserving `or2G (ρ rA) (ρ rB) (ρ rOut)` emitter (`Stmt 25`, `r < 14`). -/
def emitOr2At (rA rB rOut : Fin 26) : Stmt 25 :=
  .seq (emitXOff rA 0)
  (.seq (emitXOff rB 0)
  (.seq (emitCCXOff rA rB rOut 0 0 0)
  (.seq (emitXOff rA 0)
  (.seq (emitXOff rB 0)
        (emitXOff rOut 0)))))

theorem emitOr2At_spec {m : Nat} {w : List OutSym} (rA rB rOut : Fin 26)
    (hA : rA.val < 14) (hB : rB.val < 14) (hO : rOut.val < 14)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ)
    (hAm : ρ rA < m) (hBm : ρ rB < m) (hOm : ρ rOut < m)
    (hAO : ρ rA ≠ ρ rOut) (hBO : ρ rB ≠ ρ rOut) :
    Runs w (emitOr2At rA rB rOut) ρ pos ρ pos (1200 * m + 340)
      (encodeQuantumGates (compile m (or2G (ρ rA) (ρ rB) (ρ rOut)))) := by
  have s1 := emitXOff_spec (m := m) (w := w) rA hA 0 ρ pos hz (by omega)
  have s2 := emitXOff_spec (m := m) (w := w) rB hB 0 ρ pos hz (by omega)
  have s3 := emitCCXOff_spec (m := m) (w := w) rA rB rOut hA hB hO 0 0 0 ρ pos hz
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have s4 := emitXOff_spec (m := m) (w := w) rA hA 0 ρ pos hz (by omega)
  have s5 := emitXOff_spec (m := m) (w := w) rB hB 0 ρ pos hz (by omega)
  have s6 := emitXOff_spec (m := m) (w := w) rOut hO 0 ρ pos hz (by omega)
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 s6))))
  have hout :
      encodeQuantumGates (compile m [AG.x (ρ rA + 0)]) ++
      (encodeQuantumGates (compile m [AG.x (ρ rB + 0)]) ++
      (encodeQuantumGates (compile m [AG.ccx (ρ rA + 0) (ρ rB + 0) (ρ rOut + 0)]) ++
      (encodeQuantumGates (compile m [AG.x (ρ rA + 0)]) ++
      (encodeQuantumGates (compile m [AG.x (ρ rB + 0)]) ++
       encodeQuantumGates (compile m [AG.x (ρ rOut + 0)]))))) =
      encodeQuantumGates (compile m (or2G (ρ rA) (ρ rB) (ρ rOut))) := by
    unfold or2G
    simp only [Nat.add_zero, ← encodeQuantumGates_compile_append, List.singleton_append]
  rw [hout] at hseq
  exact runs_mono (by omega) hseq

/-- State-preserving `(or2G (ρ rA) (ρ rB) (ρ rOut)).reverse` emitter (`Stmt 25`, `r < 14`). -/
def emitOr2RevAt (rA rB rOut : Fin 26) : Stmt 25 :=
  .seq (emitXOff rOut 0)
  (.seq (emitXOff rB 0)
  (.seq (emitXOff rA 0)
  (.seq (emitCCXOff rA rB rOut 0 0 0)
  (.seq (emitXOff rB 0)
        (emitXOff rA 0)))))

theorem emitOr2RevAt_spec {m : Nat} {w : List OutSym} (rA rB rOut : Fin 26)
    (hA : rA.val < 14) (hB : rB.val < 14) (hO : rOut.val < 14)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ)
    (hAm : ρ rA < m) (hBm : ρ rB < m) (hOm : ρ rOut < m)
    (hAO : ρ rA ≠ ρ rOut) (hBO : ρ rB ≠ ρ rOut) :
    Runs w (emitOr2RevAt rA rB rOut) ρ pos ρ pos (1200 * m + 340)
      (encodeQuantumGates (compile m (or2G (ρ rA) (ρ rB) (ρ rOut)).reverse)) := by
  have s1 := emitXOff_spec (m := m) (w := w) rOut hO 0 ρ pos hz (by omega)
  have s2 := emitXOff_spec (m := m) (w := w) rB hB 0 ρ pos hz (by omega)
  have s3 := emitXOff_spec (m := m) (w := w) rA hA 0 ρ pos hz (by omega)
  have s4 := emitCCXOff_spec (m := m) (w := w) rA rB rOut hA hB hO 0 0 0 ρ pos hz
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have s5 := emitXOff_spec (m := m) (w := w) rB hB 0 ρ pos hz (by omega)
  have s6 := emitXOff_spec (m := m) (w := w) rA hA 0 ρ pos hz (by omega)
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 s6))))
  have hout :
      encodeQuantumGates (compile m [AG.x (ρ rOut + 0)]) ++
      (encodeQuantumGates (compile m [AG.x (ρ rB + 0)]) ++
      (encodeQuantumGates (compile m [AG.x (ρ rA + 0)]) ++
      (encodeQuantumGates (compile m [AG.ccx (ρ rA + 0) (ρ rB + 0) (ρ rOut + 0)]) ++
      (encodeQuantumGates (compile m [AG.x (ρ rB + 0)]) ++
       encodeQuantumGates (compile m [AG.x (ρ rA + 0)]))))) =
      encodeQuantumGates (compile m (or2G (ρ rA) (ρ rB) (ρ rOut)).reverse) := by
    unfold or2G
    simp only [Nat.add_zero, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      ← encodeQuantumGates_compile_append]
  rw [hout] at hseq
  exact runs_mono (by omega) hseq

/-- State-preserving linear-offset `or2G` emitter (`Stmt 25`, `r < 14`). -/
def emitOr2Lin (rA rB rOut rW : Fin 26) (ca da cb db co do_ : Nat) : Stmt 25 :=
  .seq (emitXLin rA rW ca da)
  (.seq (emitXLin rB rW cb db)
  (.seq (emitCCXLin rA rB rOut rW ca da cb db co do_)
  (.seq (emitXLin rA rW ca da)
  (.seq (emitXLin rB rW cb db)
        (emitXLin rOut rW co do_)))))

theorem emitOr2Lin_spec {m : Nat} {w : List OutSym} (rA rB rOut rW : Fin 26)
    (hA : rA.val < 14) (hB : rB.val < 14) (hO : rOut.val < 14) (hW : rW.val < 14)
    (ca da cb db co do_ : Nat) (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ)
    (hAm : ρ rA + ca * ρ rW + da < m) (hBm : ρ rB + cb * ρ rW + db < m)
    (hOm : ρ rOut + co * ρ rW + do_ < m)
    (hAO : ρ rA + ca * ρ rW + da ≠ ρ rOut + co * ρ rW + do_)
    (hBO : ρ rB + cb * ρ rW + db ≠ ρ rOut + co * ρ rW + do_) :
    Runs w (emitOr2Lin rA rB rOut rW ca da cb db co do_) ρ pos ρ pos
      ((16 * (3 * ca + 3 * cb + 2 * co) + 1200) * m +
       10 * (3 * ca + 3 * cb + 2 * co) + 2 * (3 * da + 3 * db + 2 * do_) + 350)
      (encodeQuantumGates (compile m
        (or2G (ρ rA + ca * ρ rW + da) (ρ rB + cb * ρ rW + db) (ρ rOut + co * ρ rW + do_)))) := by
  have s1 := emitXLin_spec (m := m) (w := w) rA rW hA hW ca da ρ pos hz hAm
  have s2 := emitXLin_spec (m := m) (w := w) rB rW hB hW cb db ρ pos hz hBm
  have s3 := emitCCXLin_spec (m := m) (w := w) rA rB rOut rW hA hB hO hW ca da cb db co do_
    ρ pos hz hAm hBm hOm hAO hBO
  have s4 := emitXLin_spec (m := m) (w := w) rA rW hA hW ca da ρ pos hz hAm
  have s5 := emitXLin_spec (m := m) (w := w) rB rW hB hW cb db ρ pos hz hBm
  have s6 := emitXLin_spec (m := m) (w := w) rOut rW hO hW co do_ ρ pos hz hOm
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 s6))))
  have hout :
      encodeQuantumGates (compile m [AG.x (ρ rA + ca * ρ rW + da)]) ++
      (encodeQuantumGates (compile m [AG.x (ρ rB + cb * ρ rW + db)]) ++
      (encodeQuantumGates (compile m [AG.ccx (ρ rA + ca * ρ rW + da) (ρ rB + cb * ρ rW + db) (ρ rOut + co * ρ rW + do_)]) ++
      (encodeQuantumGates (compile m [AG.x (ρ rA + ca * ρ rW + da)]) ++
      (encodeQuantumGates (compile m [AG.x (ρ rB + cb * ρ rW + db)]) ++
       encodeQuantumGates (compile m [AG.x (ρ rOut + co * ρ rW + do_)]))))) =
      encodeQuantumGates (compile m
        (or2G (ρ rA + ca * ρ rW + da) (ρ rB + cb * ρ rW + db) (ρ rOut + co * ρ rW + do_))) := by
    unfold or2G
    simp only [← encodeQuantumGates_compile_append, List.singleton_append]
  rw [hout] at hseq
  refine runs_mono ?_ hseq
  have hm : (16 * ca + 162) * m + ((16 * cb + 162) * m + ((16 * (ca + cb + co) + 390) * m +
      ((16 * ca + 162) * m + ((16 * cb + 162) * m + (16 * co + 162) * m)))) =
      (16 * (3 * ca + 3 * cb + 2 * co) + 1200) * m := by
    have hca : 16 * (3 * ca) = 3 * (16 * ca) := by omega
    have hcb : 16 * (3 * cb) = 3 * (16 * cb) := by omega
    have hco : 16 * (2 * co) = 2 * (16 * co) := by omega
    simp only [Nat.add_mul, Nat.mul_add, hca, hcb, hco, Nat.mul_assoc]; omega
  omega

/-- State-preserving linear-offset `(or2G).reverse` emitter (`Stmt 25`, `r < 14`). -/
def emitOr2LinRev (rA rB rOut rW : Fin 26) (ca da cb db co do_ : Nat) : Stmt 25 :=
  .seq (emitXLin rOut rW co do_)
  (.seq (emitXLin rB rW cb db)
  (.seq (emitXLin rA rW ca da)
  (.seq (emitCCXLin rA rB rOut rW ca da cb db co do_)
  (.seq (emitXLin rB rW cb db)
        (emitXLin rA rW ca da)))))

theorem emitOr2LinRev_spec {m : Nat} {w : List OutSym} (rA rB rOut rW : Fin 26)
    (hA : rA.val < 14) (hB : rB.val < 14) (hO : rOut.val < 14) (hW : rW.val < 14)
    (ca da cb db co do_ : Nat) (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ)
    (hAm : ρ rA + ca * ρ rW + da < m) (hBm : ρ rB + cb * ρ rW + db < m)
    (hOm : ρ rOut + co * ρ rW + do_ < m)
    (hAO : ρ rA + ca * ρ rW + da ≠ ρ rOut + co * ρ rW + do_)
    (hBO : ρ rB + cb * ρ rW + db ≠ ρ rOut + co * ρ rW + do_) :
    Runs w (emitOr2LinRev rA rB rOut rW ca da cb db co do_) ρ pos ρ pos
      ((16 * (3 * ca + 3 * cb + 2 * co) + 1200) * m +
       10 * (3 * ca + 3 * cb + 2 * co) + 2 * (3 * da + 3 * db + 2 * do_) + 350)
      (encodeQuantumGates (compile m
        (or2G (ρ rA + ca * ρ rW + da) (ρ rB + cb * ρ rW + db) (ρ rOut + co * ρ rW + do_)).reverse)) := by
  have s1 := emitXLin_spec (m := m) (w := w) rOut rW hO hW co do_ ρ pos hz hOm
  have s2 := emitXLin_spec (m := m) (w := w) rB rW hB hW cb db ρ pos hz hBm
  have s3 := emitXLin_spec (m := m) (w := w) rA rW hA hW ca da ρ pos hz hAm
  have s4 := emitCCXLin_spec (m := m) (w := w) rA rB rOut rW hA hB hO hW ca da cb db co do_
    ρ pos hz hAm hBm hOm hAO hBO
  have s5 := emitXLin_spec (m := m) (w := w) rB rW hB hW cb db ρ pos hz hBm
  have s6 := emitXLin_spec (m := m) (w := w) rA rW hA hW ca da ρ pos hz hAm
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 s6))))
  have hout :
      encodeQuantumGates (compile m [AG.x (ρ rOut + co * ρ rW + do_)]) ++
      (encodeQuantumGates (compile m [AG.x (ρ rB + cb * ρ rW + db)]) ++
      (encodeQuantumGates (compile m [AG.x (ρ rA + ca * ρ rW + da)]) ++
      (encodeQuantumGates (compile m [AG.ccx (ρ rA + ca * ρ rW + da) (ρ rB + cb * ρ rW + db) (ρ rOut + co * ρ rW + do_)]) ++
      (encodeQuantumGates (compile m [AG.x (ρ rB + cb * ρ rW + db)]) ++
       encodeQuantumGates (compile m [AG.x (ρ rA + ca * ρ rW + da)]))))) =
      encodeQuantumGates (compile m
        (or2G (ρ rA + ca * ρ rW + da) (ρ rB + cb * ρ rW + db) (ρ rOut + co * ρ rW + do_)).reverse) := by
    unfold or2G
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      ← encodeQuantumGates_compile_append]
  rw [hout] at hseq
  refine runs_mono ?_ hseq
  have hm : (16 * co + 162) * m + ((16 * cb + 162) * m + ((16 * ca + 162) * m +
      ((16 * (ca + cb + co) + 390) * m + ((16 * cb + 162) * m + (16 * ca + 162) * m)))) =
      (16 * (3 * ca + 3 * cb + 2 * co) + 1200) * m := by
    have hca : 16 * (3 * ca) = 3 * (16 * ca) := by omega
    have hcb : 16 * (3 * cb) = 3 * (16 * cb) := by omega
    have hco : 16 * (2 * co) = 2 * (16 * co) := by omega
    simp only [Nat.add_mul, Nat.mul_add, hca, hcb, hco, Nat.mul_assoc]; omega
  omega

/-- State-preserving `cmStepG` emitter (`Stmt 25`, `r < 14`, `ZeroFrom 14`). -/
def emitCmStepAt (rAb rBbit rRb rOvB rW rP : Fin 26) : Stmt 25 :=
  .seq (emitCopyLin rRb rP rW 0 0 0 1)
  (.seq (emitCXLin rOvB rP rW 0 0 1 1)
  (.seq (emitOr2Lin rP rP rP rW 1 1 1 0 1 2)
  (.seq (emitXLin rP rW 1 2)
  (.seq (emitCCXLin rBbit rP rP rW 0 0 1 2 1 3)
  (.seq (emitXLin rP rW 1 2)
  (.seq (emitAddLin rP rAb rP rP rW 0 0 0 0 1 4 2 5)
  (.seq (emitCCXLin rP rP rP rW 1 3 2 4 3 5)
  (.seq (emitOr2Lin rP rP rP rW 1 2 3 5 3 6)
        (emitSelLin rP rP rP rP rW 1 3 2 5 0 0 3 7)))))))))

theorem emitCmStepAt_spec {m : Nat} {w : List OutSym}
    (rAb rBbit rRb rOvB rW rP : Fin 26)
    (hAb : rAb.val < 14) (hBb : rBbit.val < 14) (hRb : rRb.val < 14)
    (hOv : rOvB.val < 14) (hW : rW.val < 14) (hP : rP.val < 14)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ)
    (hAbm : ρ rAb + ρ rW ≤ m) (hBbm : ρ rBbit < m)
    (hRbm : ρ rRb + ρ rW ≤ m) (hOvm : ρ rOvB < m)
    (hPm : ρ rP + cmStepSize (ρ rW) ≤ m)
    (hAbP : Out (ρ rAb) (ρ rW) (ρ rP) (cmStepSize (ρ rW)))
    (hRbP : Out (ρ rRb) (ρ rW) (ρ rP) (cmStepSize (ρ rW)))
    (hBbP : ρ rBbit < ρ rP ∨ ρ rP + cmStepSize (ρ rW) ≤ ρ rBbit)
    (hOvP : ρ rOvB < ρ rP ∨ ρ rP + cmStepSize (ρ rW) ≤ ρ rOvB) :
    Runs w (emitCmStepAt rAb rBbit rRb rOvB rW rP) ρ pos ρ pos
      (ρ rW * (2592 * m + 550) + 6000 * m + 3000)
      (encodeQuantumGates (compile m
        (cmStepG (ρ rAb) (ρ rBbit) (ρ rRb) (ρ rOvB) (ρ rW) (ρ rP)))) := by
  have hsz : cmStepSize (ρ rW) = 4 * ρ rW + 7 := rfl
  have s1 := emitCopyLin_spec (m := m) (w := w) rRb rP rW hRb hP hW 0 0 0 1 ρ pos hz
    (by omega) (by omega) (by rcases hRbP with h | h <;> omega)
  have s2 := emitCXLin_spec (m := m) (w := w) rOvB rP rW hOv hP hW 0 0 1 1 ρ pos hz
    (by omega) (by omega) (by rcases hOvP with h | h <;> omega)
  have s3 := emitOr2Lin_spec (m := m) (w := w) rP rP rP rW hP hP hP hW 1 1 1 0 1 2 ρ pos hz
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have s4 := emitXLin_spec (m := m) (w := w) rP rW hP hW 1 2 ρ pos hz (by omega)
  have s5 := emitCCXLin_spec (m := m) (w := w) rBbit rP rP rW hBb hP hP hW 0 0 1 2 1 3 ρ pos hz
    (by omega) (by omega) (by omega) (by rcases hBbP with h | h <;> omega) (by omega)
  have s6 := emitXLin_spec (m := m) (w := w) rP rW hP hW 1 2 ρ pos hz (by omega)
  have s7 := emitAddLin_spec (m := m) (w := w) rP rAb rP rP rW hP hAb hP hP hW 0 0 0 0 1 4 2 5 ρ pos hz
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by rcases hAbP with h | h <;> omega) (by omega) (by omega)
    (by rcases hAbP with h | h <;> omega)
  have s8 := emitCCXLin_spec (m := m) (w := w) rP rP rP rW hP hP hP hW 1 3 2 4 3 5 ρ pos hz
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have s9 := emitOr2Lin_spec (m := m) (w := w) rP rP rP rW hP hP hP hW 1 2 3 5 3 6 ρ pos hz
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have s10 := emitSelLin_spec (m := m) (w := w) rP rP rP rP rW hP hP hP hP hW 1 3 2 5 0 0 3 7 ρ pos hz
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5
    (runs_seq s6 (runs_seq s7 (runs_seq s8 (runs_seq s9 s10))))))))
  have hout :
      encodeQuantumGates (compile m (copyG (ρ rRb + 0 * ρ rW + 0) (ρ rP + 0 * ρ rW + 1) (ρ rW))) ++
      (encodeQuantumGates (compile m [AG.cx (ρ rOvB + 0 * ρ rW + 0) (ρ rP + 1 * ρ rW + 1)]) ++
      (encodeQuantumGates (compile m (or2G (ρ rP + 1 * ρ rW + 1) (ρ rP + 1 * ρ rW + 0) (ρ rP + 1 * ρ rW + 2))) ++
      (encodeQuantumGates (compile m [AG.x (ρ rP + 1 * ρ rW + 2)]) ++
      (encodeQuantumGates (compile m [AG.ccx (ρ rBbit + 0 * ρ rW + 0) (ρ rP + 1 * ρ rW + 2) (ρ rP + 1 * ρ rW + 3)]) ++
      (encodeQuantumGates (compile m [AG.x (ρ rP + 1 * ρ rW + 2)]) ++
      (encodeQuantumGates (compile m (addG (ρ rP + 0 * ρ rW + 0) (ρ rAb + 0 * ρ rW + 0)
        (ρ rP + 1 * ρ rW + 4) (ρ rP + 2 * ρ rW + 5) (ρ rW))) ++
      (encodeQuantumGates (compile m [AG.ccx (ρ rP + 1 * ρ rW + 3) (ρ rP + 2 * ρ rW + 4) (ρ rP + 3 * ρ rW + 5)]) ++
      (encodeQuantumGates (compile m (or2G (ρ rP + 1 * ρ rW + 2) (ρ rP + 3 * ρ rW + 5) (ρ rP + 3 * ρ rW + 6))) ++
       encodeQuantumGates (compile m (selG (ρ rP + 1 * ρ rW + 3) (ρ rP + 2 * ρ rW + 5)
        (ρ rP + 0 * ρ rW + 0) (ρ rP + 3 * ρ rW + 7) (ρ rW))))))))))) =
      encodeQuantumGates (compile m (cmStepG (ρ rAb) (ρ rBbit) (ρ rRb) (ρ rOvB) (ρ rW) (ρ rP))) := by
    have hC : ρ rP + cmOffC (ρ rW) + ρ rW = ρ rP + 2 * ρ rW + 4 := by unfold cmOffC; omega
    unfold cmStepG cmOffOvCopy cmOffOv1 cmOffDo cmOffS cmOffAnd cmOffOv2 cmOffR
    rw [hC]
    unfold cmOffC
    simp only [Nat.zero_mul, Nat.one_mul, Nat.add_zero, ← encodeQuantumGates_compile_append,
      List.append_assoc, List.singleton_append]
    rfl
  rw [hout] at hseq
  refine runs_mono ?_ hseq
  have h1 : ρ rW * (192 * m + 27) + ρ rW * (1824 * m + 320) + ρ rW * (576 * m + 72) ≤
      ρ rW * (2592 * m + 550) := by
    rw [← Nat.mul_add, ← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  omega

/-- State-preserving `(cmStepG).reverse` emitter (`Stmt 25`, `r < 14`, `ZeroFrom 14`). -/
def emitCmStepRevAt (rAb rBbit rRb rOvB rW rP : Fin 26) : Stmt 25 :=
  .seq (emitSelLinRev rP rP rP rP rW 1 3 2 5 0 0 3 7)
  (.seq (emitOr2LinRev rP rP rP rW 1 2 3 5 3 6)
  (.seq (emitCCXLin rP rP rP rW 1 3 2 4 3 5)
  (.seq (emitAddLinRev rP rAb rP rP rW 0 0 0 0 1 4 2 5)
  (.seq (emitXLin rP rW 1 2)
  (.seq (emitCCXLin rBbit rP rP rW 0 0 1 2 1 3)
  (.seq (emitXLin rP rW 1 2)
  (.seq (emitOr2LinRev rP rP rP rW 1 1 1 0 1 2)
  (.seq (emitCXLin rOvB rP rW 0 0 1 1)
        (emitCopyLinRev rRb rP rW 0 0 0 1)))))))))

theorem emitCmStepRevAt_spec {m : Nat} {w : List OutSym}
    (rAb rBbit rRb rOvB rW rP : Fin 26)
    (hAb : rAb.val < 14) (hBb : rBbit.val < 14) (hRb : rRb.val < 14)
    (hOv : rOvB.val < 14) (hW : rW.val < 14) (hP : rP.val < 14)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ)
    (hAbm : ρ rAb + ρ rW ≤ m) (hBbm : ρ rBbit < m)
    (hRbm : ρ rRb + ρ rW ≤ m) (hOvm : ρ rOvB < m)
    (hPm : ρ rP + cmStepSize (ρ rW) ≤ m)
    (hAbP : Out (ρ rAb) (ρ rW) (ρ rP) (cmStepSize (ρ rW)))
    (hRbP : Out (ρ rRb) (ρ rW) (ρ rP) (cmStepSize (ρ rW)))
    (hBbP : ρ rBbit < ρ rP ∨ ρ rP + cmStepSize (ρ rW) ≤ ρ rBbit)
    (hOvP : ρ rOvB < ρ rP ∨ ρ rP + cmStepSize (ρ rW) ≤ ρ rOvB) :
    Runs w (emitCmStepRevAt rAb rBbit rRb rOvB rW rP) ρ pos ρ pos
      (ρ rW * (2592 * m + 550) + 6000 * m + 3000)
      (encodeQuantumGates (compile m
        (cmStepG (ρ rAb) (ρ rBbit) (ρ rRb) (ρ rOvB) (ρ rW) (ρ rP)).reverse)) := by
  have hsz : cmStepSize (ρ rW) = 4 * ρ rW + 7 := rfl
  have s1 := emitSelLinRev_spec (m := m) (w := w) rP rP rP rP rW hP hP hP hP hW 1 3 2 5 0 0 3 7 ρ pos hz
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have s2 := emitOr2LinRev_spec (m := m) (w := w) rP rP rP rW hP hP hP hW 1 2 3 5 3 6 ρ pos hz
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have s3 := emitCCXLin_spec (m := m) (w := w) rP rP rP rW hP hP hP hW 1 3 2 4 3 5 ρ pos hz
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have s4 := emitAddLinRev_spec (m := m) (w := w) rP rAb rP rP rW hP hAb hP hP hW 0 0 0 0 1 4 2 5 ρ pos hz
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by rcases hAbP with h | h <;> omega) (by omega) (by omega)
    (by rcases hAbP with h | h <;> omega)
  have s5 := emitXLin_spec (m := m) (w := w) rP rW hP hW 1 2 ρ pos hz (by omega)
  have s6 := emitCCXLin_spec (m := m) (w := w) rBbit rP rP rW hBb hP hP hW 0 0 1 2 1 3 ρ pos hz
    (by omega) (by omega) (by omega) (by rcases hBbP with h | h <;> omega) (by omega)
  have s7 := emitXLin_spec (m := m) (w := w) rP rW hP hW 1 2 ρ pos hz (by omega)
  have s8 := emitOr2LinRev_spec (m := m) (w := w) rP rP rP rW hP hP hP hW 1 1 1 0 1 2 ρ pos hz
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have s9 := emitCXLin_spec (m := m) (w := w) rOvB rP rW hOv hP hW 0 0 1 1 ρ pos hz
    (by omega) (by omega) (by rcases hOvP with h | h <;> omega)
  have s10 := emitCopyLinRev_spec (m := m) (w := w) rRb rP rW hRb hP hW 0 0 0 1 ρ pos hz
    (by omega) (by omega) (by rcases hRbP with h | h <;> omega)
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5
    (runs_seq s6 (runs_seq s7 (runs_seq s8 (runs_seq s9 s10))))))))
  have hout :
      encodeQuantumGates (compile m (selG (ρ rP + 1 * ρ rW + 3) (ρ rP + 2 * ρ rW + 5)
        (ρ rP + 0 * ρ rW + 0) (ρ rP + 3 * ρ rW + 7) (ρ rW)).reverse) ++
      (encodeQuantumGates (compile m (or2G (ρ rP + 1 * ρ rW + 2) (ρ rP + 3 * ρ rW + 5) (ρ rP + 3 * ρ rW + 6)).reverse) ++
      (encodeQuantumGates (compile m [AG.ccx (ρ rP + 1 * ρ rW + 3) (ρ rP + 2 * ρ rW + 4) (ρ rP + 3 * ρ rW + 5)]) ++
      (encodeQuantumGates (compile m (addG (ρ rP + 0 * ρ rW + 0) (ρ rAb + 0 * ρ rW + 0)
        (ρ rP + 1 * ρ rW + 4) (ρ rP + 2 * ρ rW + 5) (ρ rW)).reverse) ++
      (encodeQuantumGates (compile m [AG.x (ρ rP + 1 * ρ rW + 2)]) ++
      (encodeQuantumGates (compile m [AG.ccx (ρ rBbit + 0 * ρ rW + 0) (ρ rP + 1 * ρ rW + 2) (ρ rP + 1 * ρ rW + 3)]) ++
      (encodeQuantumGates (compile m [AG.x (ρ rP + 1 * ρ rW + 2)]) ++
      (encodeQuantumGates (compile m (or2G (ρ rP + 1 * ρ rW + 1) (ρ rP + 1 * ρ rW + 0) (ρ rP + 1 * ρ rW + 2)).reverse) ++
      (encodeQuantumGates (compile m [AG.cx (ρ rOvB + 0 * ρ rW + 0) (ρ rP + 1 * ρ rW + 1)]) ++
       encodeQuantumGates (compile m (copyG (ρ rRb + 0 * ρ rW + 0) (ρ rP + 0 * ρ rW + 1) (ρ rW)).reverse))))))))) =
      encodeQuantumGates (compile m (cmStepG (ρ rAb) (ρ rBbit) (ρ rRb) (ρ rOvB) (ρ rW) (ρ rP)).reverse) := by
    have hC : ρ rP + cmOffC (ρ rW) + ρ rW = ρ rP + 2 * ρ rW + 4 := by unfold cmOffC; omega
    unfold cmStepG cmOffOvCopy cmOffOv1 cmOffDo cmOffS cmOffAnd cmOffOv2 cmOffR
    rw [hC]
    unfold cmOffC
    simp only [Nat.zero_mul, Nat.one_mul, Nat.add_zero, List.reverse_append, List.reverse_cons,
      List.nil_append, List.cons_append, ← encodeQuantumGates_compile_append,
      List.append_assoc]
    rfl
  rw [hout] at hseq
  refine runs_mono ?_ hseq
  have h1 : ρ rW * (576 * m + 100) + ρ rW * (1824 * m + 300) + ρ rW * (192 * m + 40) ≤
      ρ rW * (2592 * m + 550) := by
    rw [← Nat.mul_add, ← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  omega


/-! ## 2. State-preserving `cappedMulCleanG` / `(cappedMulCleanG).reverse` emitter (`Stmt 37`, `ZeroFrom 12`) -/

private theorem cmLoopG_snoc (Ab W : Nat) :
    ∀ (j b0 Rb0 ov0 p0 : Nat),
      cmLoopG Ab b0 W (j + 1) Rb0 ov0 p0 =
        cmLoopG Ab (b0 + 1) W j Rb0 ov0 p0 ++
        cmStepG Ab b0 (cmFinalR W j Rb0 p0) (cmFinalOv W j ov0 p0) W (p0 + j * cmStepSize W)
  | 0, b0, Rb0, ov0, p0 => by
    simp [cmLoopG, cmFinalR, cmFinalOv]
  | j + 1, b0, Rb0, ov0, p0 => by
    unfold cmLoopG cmFinalR cmFinalOv
    rw [cmLoopG_snoc Ab W j b0 (p0 + cmOffR W) (p0 + cmOffOv2 W) (p0 + cmStepSize W)]
    have hp : p0 + cmStepSize W + j * cmStepSize W = p0 + (j + 1) * cmStepSize W := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hb : b0 + (j + 1) = (b0 + 1) + j := by omega
    rw [hp, hb, List.append_assoc]

private theorem cmFinalR_from_prev (W : Nat) :
    ∀ (j pPrev : Nat),
      cmFinalR W j (pPrev + cmOffR W) (pPrev + cmStepSize W) =
        pPrev + j * cmStepSize W + cmOffR W
  | 0, pPrev => by simp [cmFinalR]
  | j + 1, pPrev => by
    unfold cmFinalR
    rw [cmFinalR_from_prev W j (pPrev + cmStepSize W)]
    rw [Nat.add_mul, Nat.one_mul]; omega

private theorem cmFinalOv_from_prev (W : Nat) :
    ∀ (j pPrev : Nat),
      cmFinalOv W j (pPrev + cmOffOv2 W) (pPrev + cmStepSize W) =
        pPrev + j * cmStepSize W + cmOffOv2 W
  | 0, pPrev => by simp [cmFinalOv]
  | j + 1, pPrev => by
    unfold cmFinalOv
    rw [cmFinalOv_from_prev W j (pPrev + cmStepSize W)]
    rw [Nat.add_mul, Nat.one_mul]; omega

private theorem cmFinalR_lt_end (W : Nat) :
    ∀ (k Rb p0 : Nat), Rb + W ≤ p0 → cmFinalR W k Rb p0 + W ≤ p0 + k * cmStepSize W
  | 0, Rb, p0, h => by simpa [cmFinalR] using h
  | k + 1, _, p0, _ => by
    unfold cmFinalR
    have hsz : cmStepSize W = 4 * W + 7 := rfl
    have hR : cmOffR W = 3 * W + 7 := rfl
    have h1 := cmFinalR_lt_end W k (p0 + cmOffR W) (p0 + cmStepSize W) (by omega)
    rw [Nat.add_mul, Nat.one_mul]; omega

private theorem cmFinalOv_lt_end (W : Nat) :
    ∀ (k ovB p0 : Nat), ovB < p0 → cmFinalOv W k ovB p0 < p0 + k * cmStepSize W
  | 0, ovB, p0, h => by simpa [cmFinalOv] using h
  | k + 1, _, p0, _ => by
    unfold cmFinalOv
    have hsz : cmStepSize W = 4 * W + 7 := rfl
    have hO : cmOffOv2 W = 3 * W + 6 := rfl
    have h1 := cmFinalOv_lt_end W k (p0 + cmOffOv2 W) (p0 + cmStepSize W) (by omega)
    rw [Nat.add_mul, Nat.one_mul]; omega

private theorem cmFinalR_ge_base (W : Nat) :
    ∀ (k Rb p0 base : Nat), base ≤ Rb → base ≤ p0 → base ≤ cmFinalR W k Rb p0
  | 0, Rb, _, _, h, _ => by simpa [cmFinalR] using h
  | k + 1, _, p0, base, _, hp => by
    unfold cmFinalR
    exact cmFinalR_ge_base W k (p0 + cmOffR W) (p0 + cmStepSize W) base (by omega) (by omega)

private theorem cmFinalOv_ge_base (W : Nat) :
    ∀ (k ovB p0 base : Nat), base ≤ ovB → base ≤ p0 → base ≤ cmFinalOv W k ovB p0
  | 0, ovB, _, _, h, _ => by simpa [cmFinalOv] using h
  | k + 1, _, p0, base, _, hp => by
    unfold cmFinalOv
    exact cmFinalOv_ge_base W k (p0 + cmOffOv2 W) (p0 + cmStepSize W) base (by omega) (by omega)

private def cmFwdLoop37 : Stmt 37 :=
  .whileNZ 18
    (.seq (.dec 18)
    (.seq (.dec 13)
    (.seq (shiftStmt 12 (emitCmStepAt 0 1 2 3 4 5))
    (.seq (zeroReg 14)
    (.seq (addCopies 17 14 26 1)
    (.seq (addCopies 16 14 26 3)
    (.seq (addIncs 14 7)
    (.seq (zeroReg 15)
    (.seq (addCopies 17 15 26 1)
    (.seq (addCopies 16 15 26 3)
    (.seq (addIncs 15 6)
    (.seq (addCopies 16 17 26 4)
          (addIncs 17 7)))))))))))))

private theorem cmFwdLoop37_spec {m : Nat} {w : List OutSym} (Ab Bb W : Nat) :
    ∀ (k Rb ovB pCur : Nat) (ρ : Regs 37) (pos : Nat),
      ZeroFrom 22 ρ →
      ρ 12 = Ab → ρ 13 = Bb + k → ρ 14 = Rb → ρ 15 = ovB →
      ρ 16 = W → ρ 17 = pCur → ρ 18 = k →
      Ab + W ≤ m → Bb + k ≤ m → Rb + W ≤ pCur → ovB < pCur →
      pCur + k * cmStepSize W ≤ m →
      (Ab + W ≤ pCur ∨ pCur + k * cmStepSize W ≤ Ab) →
      (Bb + k ≤ pCur ∨ pCur + k * cmStepSize W ≤ Bb) →
      Runs w cmFwdLoop37 ρ pos
        (setR (setR (setR (setR (setR ρ 13 Bb) 14 (cmFinalR W k Rb pCur))
          15 (cmFinalOv W k ovB pCur)) 17 (pCur + k * cmStepSize W)) 18 0)
        pos (k * (W * (2592 * m + 750) + 6070 * m + 3120) + 2)
        (encodeQuantumGates (compile m (cmLoopG Ab Bb W k Rb ovB pCur)))
  | 0, Rb, ovB, pCur, ρ, pos, _hz, _h12, h13, h14, h15, _h16, h17, h18, _, _, _, _, _, _, _ => by
    have hEq : setR (setR (setR (setR (setR ρ 13 Bb) 14 (cmFinalR W 0 Rb pCur))
        15 (cmFinalOv W 0 ovB pCur)) 17 (pCur + 0 * cmStepSize W)) 18 0 = ρ := by
      funext j
      by_cases j18 : j = 18; · subst j18; simp [setR_same, h18]
      rw [setR_other _ _ j18]
      by_cases j17 : j = 17; · subst j17; simp [setR_same, h17]
      rw [setR_other _ _ j17]
      by_cases j15 : j = 15; · subst j15; simp [setR_same, cmFinalOv, h15]
      rw [setR_other _ _ j15]
      by_cases j14 : j = 14; · subst j14; simp [setR_same, cmFinalR, h14]
      rw [setR_other _ _ j14]
      by_cases j13 : j = 13; · subst j13; simp [setR_same, h13]
      rw [setR_other _ _ j13]
    rw [hEq]
    simp only [cmLoopG, compile, Nat.zero_mul, Nat.zero_add]
    exact ⟨2, Nat.le_refl _, by unfold cmFwdLoop37; exact Exec.whileZ h18⟩
  | k + 1, Rb, ovB, pCur, ρ, pos, hz, h12, h13, h14, h15, h16, h17, h18,
      hAbm, hBbm, hRbP, hOvP, hPm, hAbP, hBbP => by
    have hsz : cmStepSize W = 4 * W + 7 := rfl
    have hPm1 : pCur + cmStepSize W ≤ m := by
      have : cmStepSize W ≤ (k + 1) * cmStepSize W := by rw [Nat.add_mul, Nat.one_mul]; omega
      omega
    have s1 : Runs w (.dec 18) ρ pos (setR ρ 18 (ρ 18 - 1)) pos 2 [] :=
      ⟨2, Nat.le_refl _, Exec.dec 18 ρ pos⟩
    set ρ1 := setR ρ 18 (ρ 18 - 1)
    have s2 : Runs w (.dec 13) ρ1 pos (setR ρ1 13 (ρ1 13 - 1)) pos 2 [] :=
      ⟨2, Nat.le_refl _, Exec.dec 13 ρ1 pos⟩
    set ρ2 := setR ρ1 13 (ρ1 13 - 1)
    -- Run shiftStmt 12 (emitCmStepAt 0 1 2 3 4 5) on ρ2
    let σ0 : Regs 25 := fun i => ρ2 (shiftReg 12 25 i)
    have hσ0_0 : σ0 0 = Ab := by change ρ2 12 = Ab; simp [ρ2, ρ1, setR_other, h12]
    have hσ0_1 : σ0 1 = Bb + k := by change ρ2 13 = Bb + k; simp [ρ2, ρ1, setR_same, setR_other, h13]
    have hσ0_2 : σ0 2 = Rb := by change ρ2 14 = Rb; simp [ρ2, ρ1, setR_other, h14]
    have hσ0_3 : σ0 3 = ovB := by change ρ2 15 = ovB; simp [ρ2, ρ1, setR_other, h15]
    have hσ0_4 : σ0 4 = W := by change ρ2 16 = W; simp [ρ2, ρ1, setR_other, h16]
    have hσ0_5 : σ0 5 = pCur := by change ρ2 17 = pCur; simp [ρ2, ρ1, setR_other, h17]
    have hσ0_z : ZeroFrom 14 σ0 := fun j hj => by
      have : (shiftReg 12 25 j).val ≥ 22 := by simp [shiftReg]; omega
      simp only [σ0, ρ2, ρ1, setR_ne (by omega : (shiftReg 12 25 j).val ≠ (13 : Fin 38).val),
        setR_ne (by omega : (shiftReg 12 25 j).val ≠ (18 : Fin 38).val)]
      exact hz (shiftReg 12 25 j) this
    have hStep0 := emitCmStepAt_spec (m := m) (w := w) 0 1 2 3 4 5
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      σ0 pos hσ0_z
      (by rw [hσ0_0, hσ0_4]; exact hAbm)
      (by rw [hσ0_1]; omega)
      (by rw [hσ0_2, hσ0_4]; omega)
      (by rw [hσ0_3]; omega)
      (by rw [hσ0_5, hσ0_4]; exact hPm1)
      (by rw [hσ0_0, hσ0_4, hσ0_5]; rcases hAbP with h | h
          · left; exact h
          · right; have : cmStepSize W ≤ (k + 1) * cmStepSize W := by rw [Nat.add_mul, Nat.one_mul]; omega
            omega)
      (by rw [hσ0_2, hσ0_4, hσ0_5]; left; exact hRbP)
      (by rw [hσ0_1, hσ0_5, hσ0_4]; rcases hBbP with h | h
          · left; omega
          · right; have : cmStepSize W ≤ (k + 1) * cmStepSize W := by rw [Nat.add_mul, Nat.one_mul]; omega
            omega)
      (by rw [hσ0_3, hσ0_5]; left; exact hOvP)
    rw [hσ0_0, hσ0_1, hσ0_2, hσ0_3, hσ0_4, hσ0_5] at hStep0
    have s3 := runs_shiftStmt_self hStep0 ρ2 (fun _ => rfl)
    -- Update 14, 15, 17
    have h2_26 : ρ2 26 = 0 := by
      simp only [ρ2, ρ1, setR_ne (by decide : (26 : Fin 38).val ≠ (13 : Fin 38).val),
        setR_ne (by decide : (26 : Fin 38).val ≠ (18 : Fin 38).val)]
      exact hz 26 (by decide)
    have s4 := zeroReg_run (w := w) (14 : Fin 38) ρ2 pos
    set ρ4 := setR ρ2 14 0
    have s5 := addCopies_spec (w := w) (17 : Fin 38) 14 26 (by decide) (by decide) (by decide) 1 ρ4 pos
      (by simp [ρ4, setR_other, h2_26])
    set ρ5 := setR ρ4 14 (ρ4 14 + 1 * ρ4 17)
    have s6 := addCopies_spec (w := w) (16 : Fin 38) 14 26 (by decide) (by decide) (by decide) 3 ρ5 pos
      (by simp [ρ5, ρ4, setR_other, h2_26])
    set ρ6 := setR ρ5 14 (ρ5 14 + 3 * ρ5 16)
    have s7 := addIncs_spec (w := w) (14 : Fin 38) 7 ρ6 pos
    set ρ7 := setR ρ6 14 (ρ6 14 + 7)
    have s8 := zeroReg_run (w := w) (15 : Fin 38) ρ7 pos
    set ρ8 := setR ρ7 15 0
    have s9 := addCopies_spec (w := w) (17 : Fin 38) 15 26 (by decide) (by decide) (by decide) 1 ρ8 pos
      (by simp [ρ8, ρ7, ρ6, ρ5, ρ4, setR_other, h2_26])
    set ρ9 := setR ρ8 15 (ρ8 15 + 1 * ρ8 17)
    have s10 := addCopies_spec (w := w) (16 : Fin 38) 15 26 (by decide) (by decide) (by decide) 3 ρ9 pos
      (by simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, setR_other, h2_26])
    set ρ10 := setR ρ9 15 (ρ9 15 + 3 * ρ9 16)
    have s11 := addIncs_spec (w := w) (15 : Fin 38) 6 ρ10 pos
    set ρ11 := setR ρ10 15 (ρ10 15 + 6)
    have s12 := addCopies_spec (w := w) (16 : Fin 38) 17 26 (by decide) (by decide) (by decide) 4 ρ11 pos
      (by simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, setR_other, h2_26])
    set ρ12 := setR ρ11 17 (ρ11 17 + 4 * ρ11 16)
    have s13 := addIncs_spec (w := w) (17 : Fin 38) 7 ρ12 pos
    set ρ13 := setR ρ12 17 (ρ12 17 + 7)
    have hbody := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6
      (runs_seq s7 (runs_seq s8 (runs_seq s9 (runs_seq s10 (runs_seq s11 (runs_seq s12 s13)))))))))))
    simp only [List.nil_append, List.append_nil] at hbody
    -- Check ρ13 register values
    have h13_z : ZeroFrom 22 ρ13 := fun j hj => by
      simp only [ρ13, ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ2, ρ1,
        setR_ne (by omega : j.val ≠ (17 : Fin 38).val),
        setR_ne (by omega : j.val ≠ (15 : Fin 38).val),
        setR_ne (by omega : j.val ≠ (14 : Fin 38).val),
        setR_ne (by omega : j.val ≠ (13 : Fin 38).val),
        setR_ne (by omega : j.val ≠ (18 : Fin 38).val)]
      exact hz j hj
    have h13_12 : ρ13 12 = Ab := by simp [ρ13, ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ2, ρ1, setR_other, h12]
    have h13_13 : ρ13 13 = Bb + k := by simp [ρ13, ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ2, ρ1, setR_same, setR_other, h13]
    have h13_14 : ρ13 14 = pCur + cmOffR W := by
      unfold cmOffR; simp [ρ13, ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ2, ρ1, setR_same, setR_other, h16, h17]; omega
    have h13_15 : ρ13 15 = pCur + cmOffOv2 W := by
      unfold cmOffOv2; simp [ρ13, ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ2, ρ1, setR_same, setR_other, h16, h17]; omega
    have h13_16 : ρ13 16 = W := by simp [ρ13, ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ2, ρ1, setR_other, h16]
    have h13_17 : ρ13 17 = pCur + cmStepSize W := by
      unfold cmStepSize; simp [ρ13, ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ2, ρ1, setR_same, setR_other, h16, h17]; omega
    have h13_18 : ρ13 18 = k := by simp [ρ13, ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ2, ρ1, setR_same, setR_other, h18]
    have hnextP : pCur + cmStepSize W + k * cmStepSize W = pCur + (k + 1) * cmStepSize W := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hrec := cmFwdLoop37_spec (m := m) (w := w) Ab Bb W k (pCur + cmOffR W) (pCur + cmOffOv2 W)
      (pCur + cmStepSize W) ρ13 pos h13_z h13_12 h13_13 h13_14 h13_15 h13_16 h13_17 h13_18
      hAbm (by omega)
      (by unfold cmOffR cmStepSize; omega)
      (by unfold cmOffOv2 cmStepSize; omega)
      (by omega)
      (by rcases hAbP with h | h
          · left; omega
          · right; omega)
      (by rcases hBbP with h | h
          · left; omega
          · right; omega)
    have hfin :
        setR (setR (setR (setR (setR ρ13 13 Bb) 14 (cmFinalR W k (pCur + cmOffR W) (pCur + cmStepSize W)))
          15 (cmFinalOv W k (pCur + cmOffOv2 W) (pCur + cmStepSize W)))
          17 (pCur + cmStepSize W + k * cmStepSize W)) 18 0 =
        setR (setR (setR (setR (setR ρ 13 Bb) 14 (cmFinalR W (k + 1) Rb pCur))
          15 (cmFinalOv W (k + 1) ovB pCur)) 17 (pCur + (k + 1) * cmStepSize W)) 18 0 := by
      funext j
      by_cases j18 : j = 18; · subst j18; simp [setR_same]
      rw [setR_other _ _ j18, setR_other _ _ j18]
      by_cases j17 : j = 17; · subst j17; simp [setR_same, hnextP]
      rw [setR_other _ _ j17, setR_other _ _ j17]
      by_cases j15 : j = 15; · subst j15; simp [setR_same, cmFinalOv]
      rw [setR_other _ _ j15, setR_other _ _ j15]
      by_cases j14 : j = 14; · subst j14; simp [setR_same, cmFinalR]
      rw [setR_other _ _ j14, setR_other _ _ j14]
      by_cases j13 : j = 13; · subst j13; simp [setR_same]
      rw [setR_other _ _ j13, setR_other _ _ j13]
      simp [ρ13, ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ2, ρ1, setR_other, j18, j17, j15, j14, j13]
    rw [hfin] at hrec
    have hout :
        encodeQuantumGates (compile m (cmStepG Ab (Bb + k) Rb ovB W pCur)) ++
        encodeQuantumGates (compile m (cmLoopG Ab Bb W k (pCur + cmOffR W) (pCur + cmOffOv2 W) (pCur + cmStepSize W))) =
        encodeQuantumGates (compile m (cmLoopG Ab Bb W (k + 1) Rb ovB pCur)) := by
      rw [← encodeQuantumGates_compile_append]; rfl
    -- Bound step counts
    have h2_14 : ρ2 14 = Rb := by simp [ρ2, ρ1, setR_other, h14]
    have h4_17 : ρ4 17 = pCur := by simp [ρ4, ρ2, ρ1, setR_other, h17]
    have h5_16 : ρ5 16 = W := by simp [ρ5, ρ4, ρ2, ρ1, setR_other, h16]
    have h7_15 : ρ7 15 = ovB := by simp [ρ7, ρ6, ρ5, ρ4, ρ2, ρ1, setR_other, h15]
    have h8_17 : ρ8 17 = pCur := by simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ2, ρ1, setR_other, h17]
    have h9_16 : ρ9 16 = W := by simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ2, ρ1, setR_other, h16]
    have h11_16 : ρ11 16 = W := by simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ2, ρ1, setR_other, h16]
    rw [h2_14, h4_17, h5_16, h7_15, h8_17, h9_16, h11_16] at hbody
    have hW_slack : W * (2592 * m + 550) + 200 * W = W * (2592 * m + 750) := by
      rw [Nat.mul_comm 200 W, ← Nat.mul_add]
    rcases hbody with ⟨c1, hc1, e1⟩; rcases hrec with ⟨c2, hc2, e2⟩
    refine ⟨c1 + c2 + 4, ?_, by rw [← hout]; unfold cmFwdLoop37; exact Exec.whileS (by omega) e1 e2⟩
    rw [Nat.add_mul, Nat.one_mul]; omega

private def cmRevPrep37 : Stmt 37 :=
  .seq (.dec 18)
  (.seq (subCopies 16 17 26 4)
  (.seq (subIncs 17 7)
  (.seq (zeroReg 14)
  (.seq (addCopies 17 14 26 1)
  (.seq (subCopies 16 14 26 1)
  (.seq (zeroReg 15)
  (.seq (addCopies 17 15 26 1)
  (.seq (subCopies 16 15 26 1)
        (.dec 15)))))))))

private def cmRevBody37 : Stmt 37 :=
  .seq cmRevPrep37
    (.seq (shiftStmt 12 (emitCmStepRevAt 0 1 2 3 4 5))
          (.inc 13))

private def cmRevLoop37 : Stmt 37 :=
  .whileNZ 18 cmRevBody37

private theorem nat_lt_of_add_succ_le {a k m : Nat} (h : a + (k + 1) ≤ m) : a < m := by
  omega

private theorem cmRev_offR_add_W_le (W k pPrev m : Nat)
    (hPm : pPrev + (k + 1 + 1) * cmStepSize W ≤ m) :
    pPrev + k * cmStepSize W + cmOffR W + W ≤ m := by
  have hsz : cmStepSize W = 4 * W + 7 := rfl
  have hR : cmOffR W = 3 * W + 7 := rfl
  have hk : (k + 1) * cmStepSize W = k * cmStepSize W + cmStepSize W := by
    rw [Nat.add_mul, Nat.one_mul]
  have hp : pPrev + (k + 1 + 1) * cmStepSize W =
      pPrev + (k + 1) * cmStepSize W + cmStepSize W := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  omega

private theorem cmRev_offOv2_lt (W k pPrev m : Nat)
    (hPm : pPrev + (k + 1 + 1) * cmStepSize W ≤ m) :
    pPrev + k * cmStepSize W + cmOffOv2 W < m := by
  have hsz : cmStepSize W = 4 * W + 7 := rfl
  have hO : cmOffOv2 W = 3 * W + 6 := rfl
  have hk : (k + 1) * cmStepSize W = k * cmStepSize W + cmStepSize W := by
    rw [Nat.add_mul, Nat.one_mul]
  have hp : pPrev + (k + 1 + 1) * cmStepSize W =
      pPrev + (k + 1) * cmStepSize W + cmStepSize W := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  omega

private theorem cmRev_offR_le_m (W k pPrev m : Nat)
    (hPm : pPrev + (k + 1 + 1) * cmStepSize W ≤ m) :
    pPrev + k * cmStepSize W + cmOffR W ≤ m := by
  have := cmRev_offR_add_W_le W k pPrev m hPm
  omega

private theorem cmRev_offOv2_le_m (W k pPrev m : Nat)
    (hPm : pPrev + (k + 1 + 1) * cmStepSize W ≤ m) :
    pPrev + k * cmStepSize W + cmOffOv2 W ≤ m := by
  have := cmRev_offOv2_lt W k pPrev m hPm
  omega

private theorem cmRev_prev_end_le_m (W k pPrev m : Nat)
    (hPm : pPrev + (k + 1 + 1) * cmStepSize W ≤ m) :
    pPrev + (k + 1) * cmStepSize W ≤ m := by
  have hp : pPrev + (k + 1 + 1) * cmStepSize W =
      pPrev + (k + 1) * cmStepSize W + cmStepSize W := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  omega

private theorem cmRev_step_end_le_m (W k pPrev m : Nat)
    (hPm : pPrev + (k + 1 + 1) * cmStepSize W ≤ m) :
    pPrev + (k + 1) * cmStepSize W + cmStepSize W ≤ m := by
  have hp : pPrev + (k + 1 + 1) * cmStepSize W =
      pPrev + (k + 1) * cmStepSize W + cmStepSize W := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  omega

private theorem cmRev_succ_le_m {a k m : Nat} (h : a + (k + 1) ≤ m) : a + 1 + k ≤ m := by
  omega

private theorem cmRev_rb_out (W k pPrev : Nat) :
    pPrev + k * cmStepSize W + cmOffR W + W ≤ pPrev + (k + 1) * cmStepSize W := by
  have hsz : cmStepSize W = 4 * W + 7 := rfl
  have hR : cmOffR W = 3 * W + 7 := rfl
  have hk : (k + 1) * cmStepSize W = k * cmStepSize W + cmStepSize W := by
    rw [Nat.add_mul, Nat.one_mul]
  omega

private theorem cmRev_ov_out (W k pPrev : Nat) :
    pPrev + k * cmStepSize W + cmOffOv2 W < pPrev + (k + 1) * cmStepSize W := by
  have hsz : cmStepSize W = 4 * W + 7 := rfl
  have hO : cmOffOv2 W = 3 * W + 6 := rfl
  have hk : (k + 1) * cmStepSize W = k * cmStepSize W + cmStepSize W := by
    rw [Nat.add_mul, Nat.one_mul]
  omega

private theorem cmRev_AbP_step (Ab W k pPrev : Nat)
    (h : Ab + W ≤ pPrev + cmStepSize W ∨ pPrev + (k + 1 + 1) * cmStepSize W ≤ Ab) :
    Ab + W ≤ pPrev + (k + 1) * cmStepSize W ∨
      pPrev + (k + 1) * cmStepSize W + cmStepSize W ≤ Ab := by
  have hp : pPrev + (k + 1 + 1) * cmStepSize W =
      pPrev + (k + 1) * cmStepSize W + cmStepSize W := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  have hge : pPrev + cmStepSize W ≤ pPrev + (k + 1) * cmStepSize W := by
    have : cmStepSize W ≤ (k + 1) * cmStepSize W := Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
    omega
  rcases h with h | h
  · left; omega
  · right; omega

private theorem cmRev_BbP_step (b0 W k pPrev : Nat)
    (h : b0 + (k + 1) ≤ pPrev + cmStepSize W ∨ pPrev + (k + 1 + 1) * cmStepSize W ≤ b0) :
    b0 < pPrev + (k + 1) * cmStepSize W ∨
      pPrev + (k + 1) * cmStepSize W + cmStepSize W ≤ b0 := by
  have hp : pPrev + (k + 1 + 1) * cmStepSize W =
      pPrev + (k + 1) * cmStepSize W + cmStepSize W := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  have hge : pPrev + cmStepSize W ≤ pPrev + (k + 1) * cmStepSize W := by
    have : cmStepSize W ≤ (k + 1) * cmStepSize W := Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
    omega
  rcases h with h | h
  · left; omega
  · right; omega

private theorem cmRev_AbP_rec (Ab W k pPrev : Nat)
    (h : Ab + W ≤ pPrev + cmStepSize W ∨ pPrev + (k + 1 + 1) * cmStepSize W ≤ Ab) :
    Ab + W ≤ pPrev + cmStepSize W ∨ pPrev + (k + 1) * cmStepSize W ≤ Ab := by
  have hp : pPrev + (k + 1 + 1) * cmStepSize W =
      pPrev + (k + 1) * cmStepSize W + cmStepSize W := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  rcases h with h | h
  · left; exact h
  · right; omega

private theorem cmRev_BbP_rec (b0 W k pPrev : Nat)
    (h : b0 + (k + 1) ≤ pPrev + cmStepSize W ∨ pPrev + (k + 1 + 1) * cmStepSize W ≤ b0) :
    (b0 + 1) + k ≤ pPrev + cmStepSize W ∨ pPrev + (k + 1) * cmStepSize W ≤ b0 + 1 := by
  have hp : pPrev + (k + 1 + 1) * cmStepSize W =
      pPrev + (k + 1) * cmStepSize W + cmStepSize W := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  rcases h with h | h
  · left; omega
  · right; omega

/-- Prefix of one reverse-loop iteration: rebuild the previous-step pointers. -/
private theorem cmRevPrep37_spec {w : List OutSym} (Ab W pPrev k b0 : Nat)
    (ρ : Regs 37) (pos : Nat)
    (hz : ZeroFrom 22 ρ)
    (h12 : ρ 12 = Ab) (h13 : ρ 13 = b0) (h16 : ρ 16 = W)
    (h17 : ρ 17 = pPrev + (k + 1 + 1) * cmStepSize W) (h18 : ρ 18 = k + 1) :
    ∃ ρ10 : Regs 37,
      ZeroFrom 22 ρ10 ∧
      ρ10 12 = Ab ∧ ρ10 13 = b0 ∧ ρ10 16 = W ∧
      ρ10 17 = pPrev + (k + 1) * cmStepSize W ∧ ρ10 18 = k ∧
      ρ10 14 = pPrev + k * cmStepSize W + cmOffR W ∧
      ρ10 15 = pPrev + k * cmStepSize W + cmOffOv2 W ∧
      (∀ j : Fin 38, j.val ≠ 14 → j.val ≠ 15 → j.val ≠ 17 → j.val ≠ 18 → ρ10 j = ρ j) ∧
      Runs w cmRevPrep37 ρ pos ρ10 pos
        (2 + (4 * (16 * W + 4) + (2 * 7 + ((6 * ρ 14 + 2) +
          ((1 * (16 * (pPrev + (k + 1) * cmStepSize W) + 10) + 1) + ((1 * (16 * W + 4)) +
          ((6 * ρ 15 + 2) + ((1 * (16 * (pPrev + (k + 1) * cmStepSize W) + 10) + 1) +
          ((1 * (16 * W + 4)) + 2))))))))) [] := by
  have hsz : cmStepSize W = 4 * W + 7 := rfl
  have hR : cmOffR W = 3 * W + 7 := rfl
  have hO : cmOffOv2 W = 3 * W + 6 := rfl
  have hpStep : pPrev + (k + 1 + 1) * cmStepSize W = pPrev + (k + 1) * cmStepSize W + cmStepSize W := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  have h26 : ρ 26 = 0 := hz 26 (by decide)
  have s1 : Runs w (.dec 18) ρ pos (setR ρ 18 (ρ 18 - 1)) pos 2 [] :=
    ⟨2, Nat.le_refl _, Exec.dec 18 ρ pos⟩
  set ρ1 := setR ρ 18 (ρ 18 - 1)
  have s2 := subCopies_spec (w := w) (16 : Fin 38) 17 26 (by decide) (by decide) (by decide) 4 ρ1 pos
    (by simp [ρ1, setR_other, h26])
  set ρ2 := setR ρ1 17 (ρ1 17 - 4 * ρ1 16)
  have s3 := subIncs_spec (w := w) (17 : Fin 38) 7 ρ2 pos
  set ρ3 := setR ρ2 17 (ρ2 17 - 7)
  have s4 := zeroReg_run (w := w) (14 : Fin 38) ρ3 pos
  set ρ4 := setR ρ3 14 0
  have s5 := addCopies_spec (w := w) (17 : Fin 38) 14 26 (by decide) (by decide) (by decide) 1 ρ4 pos
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, h26])
  set ρ5 := setR ρ4 14 (ρ4 14 + 1 * ρ4 17)
  have s6 := subCopies_spec (w := w) (16 : Fin 38) 14 26 (by decide) (by decide) (by decide) 1 ρ5 pos
    (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h26])
  set ρ6 := setR ρ5 14 (ρ5 14 - 1 * ρ5 16)
  have s7 := zeroReg_run (w := w) (15 : Fin 38) ρ6 pos
  set ρ7 := setR ρ6 15 0
  have s8 := addCopies_spec (w := w) (17 : Fin 38) 15 26 (by decide) (by decide) (by decide) 1 ρ7 pos
    (by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h26])
  set ρ8 := setR ρ7 15 (ρ7 15 + 1 * ρ7 17)
  have s9 := subCopies_spec (w := w) (16 : Fin 38) 15 26 (by decide) (by decide) (by decide) 1 ρ8 pos
    (by simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h26])
  set ρ9 := setR ρ8 15 (ρ8 15 - 1 * ρ8 16)
  have s10 : Runs w (.dec 15) ρ9 pos (setR ρ9 15 (ρ9 15 - 1)) pos 2 [] :=
    ⟨2, Nat.le_refl _, Exec.dec 15 ρ9 pos⟩
  set ρ10 := setR ρ9 15 (ρ9 15 - 1)
  have h10_12 : ρ10 12 = Ab := by simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h12]
  have h10_13 : ρ10 13 = b0 := by simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h13]
  have h10_16 : ρ10 16 = W := by simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h16]
  have h3_16 : ρ3 16 = W := by simp [ρ3, ρ2, ρ1, setR_other, h16]
  have h3_17 : ρ3 17 = pPrev + (k + 1) * cmStepSize W := by
    have h1_16' : ρ1 16 = W := by simp [ρ1, setR_other, h16]
    have h1_17' : ρ1 17 = pPrev + (k + 1 + 1) * cmStepSize W := by simp [ρ1, setR_other, h17]
    have h2_17' : ρ2 17 = ρ1 17 - 4 * ρ1 16 := by simp [ρ2, setR_same]
    have h3_17' : ρ3 17 = ρ2 17 - 7 := by simp [ρ3, setR_same]
    rw [h3_17', h2_17', h1_17', h1_16']; omega
  have h10_17 : ρ10 17 = pPrev + (k + 1) * cmStepSize W := by
    simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, setR_other, h3_17]
  have hk_step : pPrev + (k + 1) * cmStepSize W = pPrev + k * cmStepSize W + cmStepSize W := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  have h10_14 : ρ10 14 = pPrev + k * cmStepSize W + cmOffR W := by
    have h6_14 : ρ6 14 = ρ3 17 - W := by
      simp [ρ6, ρ5, ρ4, setR_same, setR_other, h3_16]
    have : ρ10 14 = ρ6 14 := by simp [ρ10, ρ9, ρ8, ρ7, setR_other]
    rw [this, h6_14, h3_17]; omega
  have h10_15 : ρ10 15 = pPrev + k * cmStepSize W + cmOffOv2 W := by
    have h9_15 : ρ9 15 = ρ3 17 - W := by
      simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, setR_same, setR_other, h3_16]
    have : ρ10 15 = ρ9 15 - 1 := by simp [ρ10, setR_same]
    rw [this, h9_15, h3_17]; omega
  have h10_18 : ρ10 18 = k := by
    simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_same, setR_other, h18]
  have h10_z : ZeroFrom 22 ρ10 := fun j hj => by
    simp only [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1,
      setR_ne (by omega : j.val ≠ (15 : Fin 38).val),
      setR_ne (by omega : j.val ≠ (14 : Fin 38).val),
      setR_ne (by omega : j.val ≠ (17 : Fin 38).val),
      setR_ne (by omega : j.val ≠ (18 : Fin 38).val)]
    exact hz j hj
  have h10_keep : ∀ j : Fin 38, j.val ≠ 14 → j.val ≠ 15 → j.val ≠ 17 → j.val ≠ 18 → ρ10 j = ρ j :=
    fun j hj14 hj15 hj17 hj18 => by
      have n14 : j ≠ 14 := fun h => hj14 (congrArg Fin.val h)
      have n15 : j ≠ 15 := fun h => hj15 (congrArg Fin.val h)
      have n17 : j ≠ 17 := fun h => hj17 (congrArg Fin.val h)
      have n18 : j ≠ 18 := fun h => hj18 (congrArg Fin.val h)
      simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, n14, n15, n17, n18]
  have hprep := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6
    (runs_seq s7 (runs_seq s8 (runs_seq s9 s10))))))))
  simp only [List.append_nil] at hprep
  have h1_16 : ρ1 16 = W := by simp [ρ1, setR_other, h16]
  have h3_14 : ρ3 14 = ρ 14 := by simp [ρ3, ρ2, ρ1, setR_other]
  have h4_17 : ρ4 17 = pPrev + (k + 1) * cmStepSize W := by simp [ρ4, setR_other, h3_17]
  have h5_16 : ρ5 16 = W := by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h16]
  have h6_15 : ρ6 15 = ρ 15 := by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other]
  have h7_17 : ρ7 17 = pPrev + (k + 1) * cmStepSize W := by simp [ρ7, ρ6, ρ5, ρ4, setR_other, h3_17]
  have h8_16 : ρ8 16 = W := by simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h16]
  rw [h1_16, h3_14, h4_17, h5_16, h6_15, h7_17, h8_16] at hprep
  exact ⟨ρ10, h10_z, h10_12, h10_13, h10_16, h10_17, h10_18, h10_14, h10_15, h10_keep, hprep⟩

/-- Reverse `cmStep` plus the `b0` increment, starting from the rebuilt pointers. -/
private theorem cmRevEmit37_spec {m : Nat} {w : List OutSym} (Ab W pPrev k b0 : Nat)
    (ρ10 : Regs 37) (pos : Nat)
    (hz : ZeroFrom 22 ρ10)
    (h12 : ρ10 12 = Ab) (h13 : ρ10 13 = b0) (h16 : ρ10 16 = W)
    (h17 : ρ10 17 = pPrev + (k + 1) * cmStepSize W)
    (h14 : ρ10 14 = pPrev + k * cmStepSize W + cmOffR W)
    (h15 : ρ10 15 = pPrev + k * cmStepSize W + cmOffOv2 W)
    (hAbm : Ab + W ≤ m) (hBbm : b0 + (k + 1) ≤ m)
    (hPm : pPrev + (k + 1 + 1) * cmStepSize W ≤ m)
    (hAbP : Ab + W ≤ pPrev + cmStepSize W ∨ pPrev + (k + 1 + 1) * cmStepSize W ≤ Ab)
    (hBbP : b0 + (k + 1) ≤ pPrev + cmStepSize W ∨ pPrev + (k + 1 + 1) * cmStepSize W ≤ b0) :
    ∃ ρ12 : Regs 37,
      ZeroFrom 22 ρ12 ∧
      ρ12 12 = Ab ∧ ρ12 13 = b0 + 1 ∧ ρ12 16 = W ∧
      ρ12 17 = pPrev + (k + 1) * cmStepSize W ∧
      ρ12 14 = pPrev + k * cmStepSize W + cmOffR W ∧
      ρ12 15 = pPrev + k * cmStepSize W + cmOffOv2 W ∧
      ρ12 18 = ρ10 18 ∧
      (∀ j : Fin 38, j.val ≠ 13 → ρ12 j = ρ10 j) ∧
      Runs w (.seq (shiftStmt 12 (emitCmStepRevAt 0 1 2 3 4 5)) (.inc 13))
        ρ10 pos ρ12 pos (W * (2592 * m + 550) + 6000 * m + 3000 + 1)
        (encodeQuantumGates (compile m
          (cmStepG Ab b0 (pPrev + k * cmStepSize W + cmOffR W)
            (pPrev + k * cmStepSize W + cmOffOv2 W) W
            (pPrev + (k + 1) * cmStepSize W)).reverse)) := by
  have hsz : cmStepSize W = 4 * W + 7 := rfl
  have hR : cmOffR W = 3 * W + 7 := rfl
  have hO : cmOffOv2 W = 3 * W + 6 := rfl
  have hk_eq : pPrev + (k + 1) * cmStepSize W = pPrev + k * cmStepSize W + cmStepSize W := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  have hk_ge : pPrev + cmStepSize W ≤ pPrev + (k + 1) * cmStepSize W := by
    have : cmStepSize W ≤ (k + 1) * cmStepSize W := by rw [Nat.add_mul, Nat.one_mul]; omega
    omega
  let σ0 : Regs 25 := fun i => ρ10 (shiftReg 12 25 i)
  have hσ0_z : ZeroFrom 14 σ0 := fun j hj => by
    have : (shiftReg 12 25 j).val ≥ 22 := by simp [shiftReg]; omega
    exact hz (shiftReg 12 25 j) this
  have hσ_0 : σ0 0 = Ab := h12
  have hσ_1 : σ0 1 = b0 := h13
  have hσ_2 : σ0 2 = pPrev + k * cmStepSize W + cmOffR W := h14
  have hσ_3 : σ0 3 = pPrev + k * cmStepSize W + cmOffOv2 W := h15
  have hσ_4 : σ0 4 = W := h16
  have hσ_5 : σ0 5 = pPrev + (k + 1) * cmStepSize W := h17
  have hStep0 := emitCmStepRevAt_spec (m := m) (w := w) 0 1 2 3 4 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    σ0 pos hσ0_z
    (by rw [hσ_0, hσ_4]; exact hAbm)
    (by rw [hσ_1]; exact nat_lt_of_add_succ_le hBbm)
    (by rw [hσ_2, hσ_4]; exact cmRev_offR_add_W_le W k pPrev m hPm)
    (by rw [hσ_3]; exact cmRev_offOv2_lt W k pPrev m hPm)
    (by rw [hσ_5, hσ_4]; exact cmRev_step_end_le_m W k pPrev m hPm)
    (by rw [hσ_0, hσ_4, hσ_5]; exact cmRev_AbP_step Ab W k pPrev hAbP)
    (by rw [hσ_2, hσ_4, hσ_5]; left; exact cmRev_rb_out W k pPrev)
    (by rw [hσ_1, hσ_5, hσ_4]; exact cmRev_BbP_step b0 W k pPrev hBbP)
    (by rw [hσ_3, hσ_5]; left; exact cmRev_ov_out W k pPrev)
  rw [hσ_0, hσ_1, hσ_2, hσ_3, hσ_4, hσ_5] at hStep0
  have s11 := runs_shiftStmt_self hStep0 ρ10 (fun _ => rfl)
  have s12 : Runs w (.inc 13) ρ10 pos (setR ρ10 13 (ρ10 13 + 1)) pos 1 [] :=
    ⟨1, Nat.le_refl _, Exec.inc 13 ρ10 pos⟩
  set ρ12 := setR ρ10 13 (ρ10 13 + 1)
  have h12_z : ZeroFrom 22 ρ12 := fun j hj => by
    simp only [ρ12, setR_ne (by omega : j.val ≠ (13 : Fin 38).val)]
    exact hz j hj
  have hseq := runs_seq s11 s12
  simp only [List.append_nil] at hseq
  refine ⟨ρ12, h12_z, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hseq⟩
  · simp [ρ12, setR_other, h12]
  · simp [ρ12, setR_same, h13]
  · simp [ρ12, setR_other, h16]
  · simp [ρ12, setR_other, h17]
  · simp [ρ12, setR_other, h14]
  · simp [ρ12, setR_other, h15]
  · simp [ρ12, setR_other]
  · intro j hj; exact setR_other _ _ (fun h => hj (congrArg Fin.val h))

private theorem cmRevLoop37_cost_bound (W m k pPrev ρ14 ρ15 c1 c2 : Nat)
    (h14 : ρ14 ≤ m) (h15 : ρ15 ≤ m)
    (hPm : pPrev + (k + 1 + 1) * cmStepSize W ≤ m)
    (hc1 : c1 ≤
      (2 + (4 * (16 * W + 4) + (2 * 7 + ((6 * ρ14 + 2) +
        ((1 * (16 * (pPrev + (k + 1) * cmStepSize W) + 10) + 1) + ((1 * (16 * W + 4)) +
        ((6 * ρ15 + 2) + ((1 * (16 * (pPrev + (k + 1) * cmStepSize W) + 10) + 1) +
        ((1 * (16 * W + 4)) + 2))))))))) +
      (W * (2592 * m + 550) + 6000 * m + 3000 + 1))
    (hc2 : c2 ≤ k * (W * (2592 * m + 750) + 6070 * m + 3120) + 2) :
    c1 + c2 + 4 ≤ (k + 1) * (W * (2592 * m + 750) + 6070 * m + 3120) + 2 := by
  have hW_slack : W * (2592 * m + 550) + 200 * W = W * (2592 * m + 750) := by
    rw [Nat.mul_comm 200 W, ← Nat.mul_add]
  have hsz : cmStepSize W = 4 * W + 7 := rfl
  have hpStep : pPrev + (k + 1 + 1) * cmStepSize W = pPrev + (k + 1) * cmStepSize W + cmStepSize W := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  have hp : pPrev + (k + 1) * cmStepSize W ≤ m := by omega
  rw [Nat.add_mul, Nat.one_mul]
  omega

private theorem cmRevLoop37_out (Ab W pPrev k b0 m : Nat) :
    encodeQuantumGates (compile m
      (cmStepG Ab b0 (pPrev + k * cmStepSize W + cmOffR W) (pPrev + k * cmStepSize W + cmOffOv2 W)
        W (pPrev + (k + 1) * cmStepSize W)).reverse) ++
    encodeQuantumGates (compile m
      (cmLoopG Ab (b0 + 1) W k (pPrev + cmOffR W) (pPrev + cmOffOv2 W) (pPrev + cmStepSize W)).reverse) =
    encodeQuantumGates (compile m
      (cmLoopG Ab b0 W (k + 1) (pPrev + cmOffR W) (pPrev + cmOffOv2 W) (pPrev + cmStepSize W)).reverse) := by
  rw [cmLoopG_snoc Ab W k b0 (pPrev + cmOffR W) (pPrev + cmOffOv2 W) (pPrev + cmStepSize W)]
  rw [cmFinalR_from_prev, cmFinalOv_from_prev, List.reverse_append, encodeQuantumGates_compile_append]
  have hp' : pPrev + cmStepSize W + k * cmStepSize W = pPrev + (k + 1) * cmStepSize W := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  rw [hp']

private theorem cmRevLoop37_spec {m : Nat} {w : List OutSym} (Ab W pPrev : Nat) :
    ∀ (k b0 : Nat) (ρ : Regs 37) (pos : Nat),
      ZeroFrom 22 ρ →
      ρ 12 = Ab → ρ 13 = b0 → ρ 16 = W →
      ρ 17 = pPrev + (k + 1) * cmStepSize W → ρ 18 = k →
      ρ 14 ≤ m → ρ 15 ≤ m →
      Ab + W ≤ m → b0 + k ≤ m →
      pPrev + (k + 1) * cmStepSize W ≤ m →
      (Ab + W ≤ pPrev + cmStepSize W ∨ pPrev + (k + 1) * cmStepSize W ≤ Ab) →
      (b0 + k ≤ pPrev + cmStepSize W ∨ pPrev + (k + 1) * cmStepSize W ≤ b0) →
      ∃ Rb' ovB', Rb' ≤ m ∧ ovB' ≤ m ∧
        Runs w cmRevLoop37 ρ pos
          (setR (setR (setR (setR (setR ρ 13 (b0 + k)) 14 Rb') 15 ovB')
            17 (pPrev + cmStepSize W)) 18 0)
          pos (k * (W * (2592 * m + 750) + 6070 * m + 3120) + 2)
          (encodeQuantumGates (compile m
            (cmLoopG Ab b0 W k (pPrev + cmOffR W) (pPrev + cmOffOv2 W) (pPrev + cmStepSize W)).reverse))
  | 0, b0, ρ, pos, _hz, _h12, h13, _h16, h17, h18, h14m, h15m, _, _, _, _, _ => by
    refine ⟨ρ 14, ρ 15, h14m, h15m, ?_⟩
    have hEq : setR (setR (setR (setR (setR ρ 13 (b0 + 0)) 14 (ρ 14)) 15 (ρ 15))
        17 (pPrev + cmStepSize W)) 18 0 = ρ := by
      funext j
      by_cases j18 : j = 18; · subst j18; simp [setR_same, h18]
      rw [setR_other _ _ j18]
      by_cases j17 : j = 17; · subst j17; simp [setR_same, h17]
      rw [setR_other _ _ j17]
      by_cases j15 : j = 15; · subst j15; simp [setR_same]
      rw [setR_other _ _ j15]
      by_cases j14 : j = 14; · subst j14; simp [setR_same]
      rw [setR_other _ _ j14]
      by_cases j13 : j = 13; · subst j13; simp [setR_same, h13]
      rw [setR_other _ _ j13]
    rw [hEq]
    simp only [cmLoopG, List.reverse_nil, compile, Nat.zero_mul, Nat.zero_add]
    exact ⟨2, Nat.le_refl _, by unfold cmRevLoop37; exact Exec.whileZ h18⟩
  | k + 1, b0, ρ, pos, hz, h12, h13, h16, h17, h18, h14m, h15m, hAbm, hBbm, hPm, hAbP, hBbP => by
    have hsz : cmStepSize W = 4 * W + 7 := rfl
    have hR : cmOffR W = 3 * W + 7 := rfl
    have hO : cmOffOv2 W = 3 * W + 6 := rfl
    have hpStep : pPrev + (k + 1 + 1) * cmStepSize W = pPrev + (k + 1) * cmStepSize W + cmStepSize W := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    obtain ⟨ρ10, h10_z, h10_12, h10_13, h10_16, h10_17, h10_18, h10_14, h10_15, h10_keep, hprep⟩ :=
      cmRevPrep37_spec (w := w) Ab W pPrev k b0 ρ pos hz h12 h13 h16 h17 h18
    obtain ⟨ρ12, h12_z, h12_12, h12_13, h12_16, h12_17, h12_14v, h12_15v, h12_18, h12_keep, hemit⟩ :=
      cmRevEmit37_spec (m := m) (w := w) Ab W pPrev k b0 ρ10 pos h10_z
        h10_12 h10_13 h10_16 h10_17 h10_14 h10_15 hAbm hBbm hPm hAbP hBbP
    have hbody := runs_seq hprep hemit
    simp only [List.nil_append] at hbody
    obtain ⟨Rb', ovB', hRb'm, hovB'm, hrec⟩ :=
      cmRevLoop37_spec (m := m) (w := w) Ab W pPrev k (b0 + 1) ρ12 pos h12_z
        h12_12 h12_13 h12_16 h12_17 (by rw [h12_18, h10_18])
        (by rw [h12_14v]; exact cmRev_offR_le_m W k pPrev m hPm)
        (by rw [h12_15v]; exact cmRev_offOv2_le_m W k pPrev m hPm)
        hAbm (cmRev_succ_le_m hBbm) (cmRev_prev_end_le_m W k pPrev m hPm)
        (cmRev_AbP_rec Ab W k pPrev hAbP)
        (cmRev_BbP_rec b0 W k pPrev hBbP)
    have hfin :
        setR (setR (setR (setR (setR ρ12 13 (b0 + 1 + k)) 14 Rb') 15 ovB')
          17 (pPrev + cmStepSize W)) 18 0 =
        setR (setR (setR (setR (setR ρ 13 (b0 + (k + 1))) 14 Rb') 15 ovB')
          17 (pPrev + cmStepSize W)) 18 0 := by
      funext j
      by_cases j18 : j = 18; · subst j18; simp [setR_same]
      rw [setR_other _ _ j18, setR_other _ _ j18]
      by_cases j17 : j = 17; · subst j17; simp [setR_same]
      rw [setR_other _ _ j17, setR_other _ _ j17]
      by_cases j15 : j = 15; · subst j15; simp [setR_same]
      rw [setR_other _ _ j15, setR_other _ _ j15]
      by_cases j14 : j = 14; · subst j14; simp [setR_same]
      rw [setR_other _ _ j14, setR_other _ _ j14]
      by_cases j13 : j = 13; · subst j13; simp [setR_same]; omega
      rw [setR_other _ _ j13, setR_other _ _ j13]
      have hj14 : j.val ≠ 14 := fun h => j14 (Fin.eq_of_val_eq h)
      have hj15 : j.val ≠ 15 := fun h => j15 (Fin.eq_of_val_eq h)
      have hj17 : j.val ≠ 17 := fun h => j17 (Fin.eq_of_val_eq h)
      have hj18 : j.val ≠ 18 := fun h => j18 (Fin.eq_of_val_eq h)
      have hj13 : j.val ≠ 13 := fun h => j13 (Fin.eq_of_val_eq h)
      rw [h12_keep j hj13, h10_keep j hj14 hj15 hj17 hj18]
    rw [hfin] at hrec
    have hout := cmRevLoop37_out Ab W pPrev k b0 m
    rcases hbody with ⟨c1, hc1, e1⟩; rcases hrec with ⟨c2, hc2, e2⟩
    refine ⟨Rb', ovB', hRb'm, hovB'm, c1 + c2 + 4, ?_,
      by rw [← hout]; unfold cmRevLoop37 cmRevBody37; exact Exec.whileS (by omega) e1 e2⟩
    exact cmRevLoop37_cost_bound W m k pPrev (ρ 14) (ρ 15) c1 c2 h14m h15m hPm hc1 hc2

/-- Setup registers 12..21 for `emitCappedMulCleanAt`. -/
private def cmSetup37 (rAb rBb rOutR rOutOv rW rP : Fin 38) : Stmt 37 :=
  .seq (addCopies rAb 12 26 1)
  (.seq (addCopies rBb 13 26 1) (.seq (addCopies rW 13 26 1)
  (.seq (addCopies rP 14 26 1)
  (.seq (addCopies rP 15 26 1) (.seq (addCopies rW 15 26 1)
  (.seq (addCopies rW 16 26 1)
  (.seq (addCopies rP 17 26 1) (.seq (addCopies rW 17 26 1) (.seq (.inc 17)
  (.seq (addCopies rW 18 26 1)
  (.seq (addCopies rOutR 19 26 1)
  (.seq (addCopies rOutOv 20 26 1)
        (addCopies rP 21 26 1)))))))))))))

private def cmTear37 : Stmt 37 :=
  .seq (zeroReg 12) (.seq (zeroReg 13) (.seq (zeroReg 14) (.seq (zeroReg 15)
  (.seq (zeroReg 16) (.seq (zeroReg 17) (.seq (zeroReg 18) (.seq (zeroReg 19)
  (.seq (zeroReg 20) (zeroReg 21)))))))))

private theorem cmSetup37_spec {m : Nat} {w : List OutSym}
    (rAb rBb rOutR rOutOv rW rP : Fin 38)
    (hAb : rAb.val < 12) (hBb : rBb.val < 12) (hOR : rOutR.val < 12)
    (hOO : rOutOv.val < 12) (hW : rW.val < 12) (hP : rP.val < 12)
    (ρ : Regs 37) (pos : Nat) (hz : ZeroFrom 12 ρ)
    (hAbm : ρ rAb ≤ m) (hBbm : ρ rBb ≤ m) (hORm : ρ rOutR ≤ m)
    (hOOm : ρ rOutOv ≤ m) (hWm : ρ rW ≤ m) (hPm : ρ rP ≤ m) :
    ∃ ρ14 : Regs 37,
      ZeroFrom 22 ρ14 ∧
      (∀ j : Fin 38, j.val < 12 → ρ14 j = ρ j) ∧
      ρ14 12 = ρ rAb ∧ ρ14 13 = ρ rBb + ρ rW ∧ ρ14 14 = ρ rP ∧
      ρ14 15 = ρ rP + ρ rW ∧ ρ14 16 = ρ rW ∧ ρ14 17 = ρ rP + (ρ rW + 1) ∧
      ρ14 18 = ρ rW ∧ ρ14 19 = ρ rOutR ∧ ρ14 20 = ρ rOutOv ∧ ρ14 21 = ρ rP ∧
      Runs w (cmSetup37 rAb rBb rOutR rOutOv rW rP) ρ pos ρ14 pos (224 * m + 160) [] := by
  have stepAdd : ∀ (rSrc rDst : Fin 38) (σ : Regs 37),
      rSrc.val < 12 → 12 ≤ rDst.val → rDst.val < 22 → σ 26 = 0 →
      Runs w (addCopies rSrc rDst 26 1) σ pos (setR σ rDst (σ rDst + σ rSrc)) pos (16 * σ rSrc + 11) [] := by
    intro rSrc rDst σ hS hD1 hD2 h26
    have h := addCopies_spec (w := w) rSrc rDst 26 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega))
      (fin_ne_of_lt (by omega)) 1 σ pos h26
    simpa [Nat.one_mul] using h
  have u1 := stepAdd rAb 12 ρ hAb (by decide) (by decide) (hz 26 (by decide))
  set ρ1 := setR ρ 12 (ρ 12 + ρ rAb)
  have h1lo : ∀ j : Fin 38, j.val < 12 → ρ1 j = ρ j := fun j hj => setR_ne (by omega : j.val ≠ (12 : Fin 38).val)
  have h1z : ∀ j : Fin 38, 13 ≤ j.val → ρ1 j = 0 := fun j hj => by
    rw [show ρ1 j = ρ j from setR_ne (by omega : j.val ≠ (12 : Fin 38).val)]; exact hz j (by omega)
  have u2 := stepAdd rBb 13 ρ1 hBb (by decide) (by decide) (h1z 26 (by decide))
  set ρ2 := setR ρ1 13 (ρ1 13 + ρ1 rBb)
  have u3 := stepAdd rW 13 ρ2 hW (by decide) (by decide) (by simp [ρ2, setR_other, h1z 26 (by decide)])
  set ρ3 := setR ρ2 13 (ρ2 13 + ρ2 rW)
  have h3lo : ∀ j : Fin 38, j.val < 12 → ρ3 j = ρ j := fun j hj => by
    rw [show ρ3 j = ρ2 j from setR_ne (by omega : j.val ≠ (13 : Fin 38).val),
        show ρ2 j = ρ1 j from setR_ne (by omega : j.val ≠ (13 : Fin 38).val)]; exact h1lo j hj
  have h3z : ∀ j : Fin 38, 14 ≤ j.val → ρ3 j = 0 := fun j hj => by
    rw [show ρ3 j = ρ2 j from setR_ne (by omega : j.val ≠ (13 : Fin 38).val),
        show ρ2 j = ρ1 j from setR_ne (by omega : j.val ≠ (13 : Fin 38).val)]; exact h1z j (by omega)
  have u4 := stepAdd rP 14 ρ3 hP (by decide) (by decide) (h3z 26 (by decide))
  set ρ4 := setR ρ3 14 (ρ3 14 + ρ3 rP)
  have h4lo : ∀ j : Fin 38, j.val < 12 → ρ4 j = ρ j := fun j hj => by
    rw [show ρ4 j = ρ3 j from setR_ne (by omega : j.val ≠ (14 : Fin 38).val)]; exact h3lo j hj
  have h4z : ∀ j : Fin 38, 15 ≤ j.val → ρ4 j = 0 := fun j hj => by
    rw [show ρ4 j = ρ3 j from setR_ne (by omega : j.val ≠ (14 : Fin 38).val)]; exact h3z j (by omega)
  have u5 := stepAdd rP 15 ρ4 hP (by decide) (by decide) (h4z 26 (by decide))
  set ρ5 := setR ρ4 15 (ρ4 15 + ρ4 rP)
  have u6 := stepAdd rW 15 ρ5 hW (by decide) (by decide) (by simp [ρ5, setR_other, h4z 26 (by decide)])
  set ρ6 := setR ρ5 15 (ρ5 15 + ρ5 rW)
  have h6lo : ∀ j : Fin 38, j.val < 12 → ρ6 j = ρ j := fun j hj => by
    rw [show ρ6 j = ρ5 j from setR_ne (by omega : j.val ≠ (15 : Fin 38).val),
        show ρ5 j = ρ4 j from setR_ne (by omega : j.val ≠ (15 : Fin 38).val)]; exact h4lo j hj
  have h6z : ∀ j : Fin 38, 16 ≤ j.val → ρ6 j = 0 := fun j hj => by
    rw [show ρ6 j = ρ5 j from setR_ne (by omega : j.val ≠ (15 : Fin 38).val),
        show ρ5 j = ρ4 j from setR_ne (by omega : j.val ≠ (15 : Fin 38).val)]; exact h4z j (by omega)
  have u7 := stepAdd rW 16 ρ6 hW (by decide) (by decide) (h6z 26 (by decide))
  set ρ7 := setR ρ6 16 (ρ6 16 + ρ6 rW)
  have h7lo : ∀ j : Fin 38, j.val < 12 → ρ7 j = ρ j := fun j hj => by
    rw [show ρ7 j = ρ6 j from setR_ne (by omega : j.val ≠ (16 : Fin 38).val)]; exact h6lo j hj
  have h7z : ∀ j : Fin 38, 17 ≤ j.val → ρ7 j = 0 := fun j hj => by
    rw [show ρ7 j = ρ6 j from setR_ne (by omega : j.val ≠ (16 : Fin 38).val)]; exact h6z j (by omega)
  have u8 := stepAdd rP 17 ρ7 hP (by decide) (by decide) (h7z 26 (by decide))
  set ρ8 := setR ρ7 17 (ρ7 17 + ρ7 rP)
  have u9 := stepAdd rW 17 ρ8 hW (by decide) (by decide) (by simp [ρ8, setR_other, h7z 26 (by decide)])
  set ρ9 := setR ρ8 17 (ρ8 17 + ρ8 rW)
  have u10 : Runs w (.inc 17) ρ9 pos (setR ρ9 17 (ρ9 17 + 1)) pos 1 [] := ⟨1, Nat.le_refl _, Exec.inc 17 ρ9 pos⟩
  set ρ10 := setR ρ9 17 (ρ9 17 + 1)
  have h10lo : ∀ j : Fin 38, j.val < 12 → ρ10 j = ρ j := fun j hj => by
    rw [show ρ10 j = ρ9 j from setR_ne (by omega : j.val ≠ (17 : Fin 38).val),
        show ρ9 j = ρ8 j from setR_ne (by omega : j.val ≠ (17 : Fin 38).val),
        show ρ8 j = ρ7 j from setR_ne (by omega : j.val ≠ (17 : Fin 38).val)]; exact h7lo j hj
  have h10z : ∀ j : Fin 38, 18 ≤ j.val → ρ10 j = 0 := fun j hj => by
    rw [show ρ10 j = ρ9 j from setR_ne (by omega : j.val ≠ (17 : Fin 38).val),
        show ρ9 j = ρ8 j from setR_ne (by omega : j.val ≠ (17 : Fin 38).val),
        show ρ8 j = ρ7 j from setR_ne (by omega : j.val ≠ (17 : Fin 38).val)]; exact h7z j (by omega)
  have u11 := stepAdd rW 18 ρ10 hW (by decide) (by decide) (h10z 26 (by decide))
  set ρ11 := setR ρ10 18 (ρ10 18 + ρ10 rW)
  have h11lo : ∀ j : Fin 38, j.val < 12 → ρ11 j = ρ j := fun j hj => by
    rw [show ρ11 j = ρ10 j from setR_ne (by omega : j.val ≠ (18 : Fin 38).val)]; exact h10lo j hj
  have h11z : ∀ j : Fin 38, 19 ≤ j.val → ρ11 j = 0 := fun j hj => by
    rw [show ρ11 j = ρ10 j from setR_ne (by omega : j.val ≠ (18 : Fin 38).val)]; exact h10z j (by omega)
  have u12 := stepAdd rOutR 19 ρ11 hOR (by decide) (by decide) (h11z 26 (by decide))
  set ρ12 := setR ρ11 19 (ρ11 19 + ρ11 rOutR)
  have h12lo : ∀ j : Fin 38, j.val < 12 → ρ12 j = ρ j := fun j hj => by
    rw [show ρ12 j = ρ11 j from setR_ne (by omega : j.val ≠ (19 : Fin 38).val)]; exact h11lo j hj
  have h12z : ∀ j : Fin 38, 20 ≤ j.val → ρ12 j = 0 := fun j hj => by
    rw [show ρ12 j = ρ11 j from setR_ne (by omega : j.val ≠ (19 : Fin 38).val)]; exact h11z j (by omega)
  have u13 := stepAdd rOutOv 20 ρ12 hOO (by decide) (by decide) (h12z 26 (by decide))
  set ρ13 := setR ρ12 20 (ρ12 20 + ρ12 rOutOv)
  have h13lo : ∀ j : Fin 38, j.val < 12 → ρ13 j = ρ j := fun j hj => by
    rw [show ρ13 j = ρ12 j from setR_ne (by omega : j.val ≠ (20 : Fin 38).val)]; exact h12lo j hj
  have h13z : ∀ j : Fin 38, 21 ≤ j.val → ρ13 j = 0 := fun j hj => by
    rw [show ρ13 j = ρ12 j from setR_ne (by omega : j.val ≠ (20 : Fin 38).val)]; exact h12z j (by omega)
  have u14 := stepAdd rP 21 ρ13 hP (by decide) (by decide) (h13z 26 (by decide))
  set ρ14 := setR ρ13 21 (ρ13 21 + ρ13 rP)
  have h14lo : ∀ j : Fin 38, j.val < 12 → ρ14 j = ρ j := fun j hj => by
    rw [show ρ14 j = ρ13 j from setR_ne (by omega : j.val ≠ (21 : Fin 38).val)]; exact h13lo j hj
  have h14z : ZeroFrom 22 ρ14 := fun j hj => by
    rw [show ρ14 j = ρ13 j from setR_ne (by omega : j.val ≠ (21 : Fin 38).val)]; exact h13z j (by omega)
  have h1_12 : ρ1 12 = ρ rAb := by simp [ρ1, setR_same, hz 12 (by decide)]
  have h3_13 : ρ3 13 = ρ rBb + ρ rW := by
    have h2rW : ρ2 rW = ρ rW := by rw [show ρ2 rW = ρ1 rW from setR_ne (by omega : rW.val ≠ (13 : Fin 38).val)]; exact h1lo rW hW
    have h2_13 : ρ2 13 = ρ rBb := by simp [ρ2, setR_same, h1z 13 (by decide), h1lo rBb hBb]
    rw [show ρ3 13 = ρ2 13 + ρ2 rW from setR_same .., h2_13, h2rW]
  have h4_14 : ρ4 14 = ρ rP := by simp [ρ4, setR_same, h3z 14 (by decide), h3lo rP hP]
  have h6_15 : ρ6 15 = ρ rP + ρ rW := by
    have h5rW : ρ5 rW = ρ rW := by rw [show ρ5 rW = ρ4 rW from setR_ne (by omega : rW.val ≠ (15 : Fin 38).val)]; exact h4lo rW hW
    have h5_15 : ρ5 15 = ρ rP := by simp [ρ5, setR_same, h4z 15 (by decide), h4lo rP hP]
    rw [show ρ6 15 = ρ5 15 + ρ5 rW from setR_same .., h5_15, h5rW]
  have h7_16 : ρ7 16 = ρ rW := by simp [ρ7, setR_same, h6z 16 (by decide), h6lo rW hW]
  have h10_17 : ρ10 17 = ρ rP + (ρ rW + 1) := by
    have h8rW : ρ8 rW = ρ rW := by rw [show ρ8 rW = ρ7 rW from setR_ne (by omega : rW.val ≠ (17 : Fin 38).val)]; exact h7lo rW hW
    have h8_17 : ρ8 17 = ρ rP := by simp [ρ8, setR_same, h7z 17 (by decide), h7lo rP hP]
    have h9_17 : ρ9 17 = ρ rP + ρ rW := by rw [show ρ9 17 = ρ8 17 + ρ8 rW from setR_same .., h8_17, h8rW]
    rw [show ρ10 17 = ρ9 17 + 1 from setR_same .., h9_17]; omega
  have h11_18 : ρ11 18 = ρ rW := by simp [ρ11, setR_same, h10z 18 (by decide), h10lo rW hW]
  have h12_19 : ρ12 19 = ρ rOutR := by simp [ρ12, setR_same, h11z 19 (by decide), h11lo rOutR hOR]
  have h13_20 : ρ13 20 = ρ rOutOv := by simp [ρ13, setR_same, h12z 20 (by decide), h12lo rOutOv hOO]
  have h14_21 : ρ14 21 = ρ rP := by simp [ρ14, setR_same, h13z 21 (by decide), h13lo rP hP]
  have hSeq := runs_seq u1 (runs_seq u2 (runs_seq u3 (runs_seq u4 (runs_seq u5 (runs_seq u6
    (runs_seq u7 (runs_seq u8 (runs_seq u9 (runs_seq u10 (runs_seq u11 (runs_seq u12 (runs_seq u13 u14))))))))))))
  simp only [List.nil_append] at hSeq
  have h2rW : ρ2 rW = ρ rW := by rw [show ρ2 rW = ρ1 rW from setR_ne (by omega : rW.val ≠ (13 : Fin 38).val)]; exact h1lo rW hW
  have h5rW : ρ5 rW = ρ rW := by rw [show ρ5 rW = ρ4 rW from setR_ne (by omega : rW.val ≠ (15 : Fin 38).val)]; exact h4lo rW hW
  have h8rW : ρ8 rW = ρ rW := by rw [show ρ8 rW = ρ7 rW from setR_ne (by omega : rW.val ≠ (17 : Fin 38).val)]; exact h7lo rW hW
  rw [h1lo rBb hBb, h2rW, h3lo rP hP, h4lo rP hP, h5rW, h6lo rW hW, h7lo rP hP, h8rW,
      h10lo rW hW, h11lo rOutR hOR, h12lo rOutOv hOO, h13lo rP hP] at hSeq
  refine ⟨ρ14, h14z, h14lo, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h14_21, runs_mono (by omega) hSeq⟩
  · simp [ρ14, ρ13, ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, setR_other, h1_12]
  · simp [ρ14, ρ13, ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, setR_other, h3_13]
  · simp [ρ14, ρ13, ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, setR_other, h4_14]
  · simp [ρ14, ρ13, ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, setR_other, h6_15]
  · simp [ρ14, ρ13, ρ12, ρ11, ρ10, ρ9, ρ8, setR_other, h7_16]
  · simp [ρ14, ρ13, ρ12, ρ11, setR_other, h10_17]
  · simp [ρ14, ρ13, ρ12, setR_other, h11_18]
  · simp [ρ14, ρ13, setR_other, h12_19]
  · simp [ρ14, setR_other, h13_20]

private theorem cmTear37_spec {m : Nat} {w : List OutSym} (ρ ρ0 : Regs 37) (pos : Nat)
    (hz0 : ZeroFrom 12 ρ0) (hz : ZeroFrom 22 ρ)
    (hlo : ∀ j : Fin 38, j.val < 12 → ρ j = ρ0 j)
    (h12 : ρ 12 ≤ m) (h13 : ρ 13 ≤ m) (h14 : ρ 14 ≤ m) (h15 : ρ 15 ≤ m) (h16 : ρ 16 ≤ m)
    (h17 : ρ 17 ≤ m) (h18 : ρ 18 ≤ m) (h19 : ρ 19 ≤ m) (h20 : ρ 20 ≤ m) (h21 : ρ 21 ≤ m) :
    Runs w cmTear37 ρ pos ρ0 pos (60 * m + 25) [] := by
  have t12 := zeroReg_run (w := w) (12 : Fin 38) ρ pos; set σ12 := setR ρ 12 0
  have t13 := zeroReg_run (w := w) (13 : Fin 38) σ12 pos; set σ13 := setR σ12 13 0
  have t14 := zeroReg_run (w := w) (14 : Fin 38) σ13 pos; set σ14 := setR σ13 14 0
  have t15 := zeroReg_run (w := w) (15 : Fin 38) σ14 pos; set σ15 := setR σ14 15 0
  have t16 := zeroReg_run (w := w) (16 : Fin 38) σ15 pos; set σ16 := setR σ15 16 0
  have t17 := zeroReg_run (w := w) (17 : Fin 38) σ16 pos; set σ17 := setR σ16 17 0
  have t18 := zeroReg_run (w := w) (18 : Fin 38) σ17 pos; set σ18 := setR σ17 18 0
  have t19 := zeroReg_run (w := w) (19 : Fin 38) σ18 pos; set σ19 := setR σ18 19 0
  have t20 := zeroReg_run (w := w) (20 : Fin 38) σ19 pos; set σ20 := setR σ19 20 0
  have t21 := zeroReg_run (w := w) (21 : Fin 38) σ20 pos; set σ21 := setR σ20 21 0
  have hSeq := runs_seq t12 (runs_seq t13 (runs_seq t14 (runs_seq t15 (runs_seq t16
    (runs_seq t17 (runs_seq t18 (runs_seq t19 (runs_seq t20 t21))))))))
  simp only [List.nil_append] at hSeq
  have hEq : σ21 = ρ0 := by
    funext j
    by_cases hj : j.val < 12
    · simp only [σ21, σ20, σ19, σ18, σ17, σ16, σ15, σ14, σ13, σ12,
        setR_ne (by omega : j.val ≠ (21 : Fin 38).val), setR_ne (by omega : j.val ≠ (20 : Fin 38).val),
        setR_ne (by omega : j.val ≠ (19 : Fin 38).val), setR_ne (by omega : j.val ≠ (18 : Fin 38).val),
        setR_ne (by omega : j.val ≠ (17 : Fin 38).val), setR_ne (by omega : j.val ≠ (16 : Fin 38).val),
        setR_ne (by omega : j.val ≠ (15 : Fin 38).val), setR_ne (by omega : j.val ≠ (14 : Fin 38).val),
        setR_ne (by omega : j.val ≠ (13 : Fin 38).val), setR_ne (by omega : j.val ≠ (12 : Fin 38).val)]
      exact hlo j hj
    · rw [hz0 j (by omega)]
      by_cases j21 : j = 21; · subst j21; simp [σ21, setR_same]
      rw [show σ21 j = σ20 j from setR_other _ _ j21]
      by_cases j20 : j = 20; · subst j20; simp [σ20, setR_same]
      rw [show σ20 j = σ19 j from setR_other _ _ j20]
      by_cases j19 : j = 19; · subst j19; simp [σ19, setR_same]
      rw [show σ19 j = σ18 j from setR_other _ _ j19]
      by_cases j18 : j = 18; · subst j18; simp [σ18, setR_same]
      rw [show σ18 j = σ17 j from setR_other _ _ j18]
      by_cases j17 : j = 17; · subst j17; simp [σ17, setR_same]
      rw [show σ17 j = σ16 j from setR_other _ _ j17]
      by_cases j16 : j = 16; · subst j16; simp [σ16, setR_same]
      rw [show σ16 j = σ15 j from setR_other _ _ j16]
      by_cases j15 : j = 15; · subst j15; simp [σ15, setR_same]
      rw [show σ15 j = σ14 j from setR_other _ _ j15]
      by_cases j14 : j = 14; · subst j14; simp [σ14, setR_same]
      rw [show σ14 j = σ13 j from setR_other _ _ j14]
      by_cases j13 : j = 13; · subst j13; simp [σ13, setR_same]
      rw [show σ13 j = σ12 j from setR_other _ _ j13]
      by_cases j12 : j = 12; · subst j12; simp [σ12, setR_same]
      rw [show σ12 j = ρ j from setR_other _ _ j12]
      have hj22 : j.val ≥ 22 := by
        have : j.val ≠ 12 ∧ j.val ≠ 13 ∧ j.val ≠ 14 ∧ j.val ≠ 15 ∧ j.val ≠ 16 ∧ j.val ≠ 17 ∧
               j.val ≠ 18 ∧ j.val ≠ 19 ∧ j.val ≠ 20 ∧ j.val ≠ 21 :=
          ⟨fun e => j12 (Fin.ext e), fun e => j13 (Fin.ext e), fun e => j14 (Fin.ext e),
           fun e => j15 (Fin.ext e), fun e => j16 (Fin.ext e), fun e => j17 (Fin.ext e),
           fun e => j18 (Fin.ext e), fun e => j19 (Fin.ext e), fun e => j20 (Fin.ext e),
           fun e => j21 (Fin.ext e)⟩
        omega
      exact hz j hj22
  rw [hEq] at hSeq
  have s12 : σ12 13 = ρ 13 := by simp [σ12, setR_other]
  have s13 : σ13 14 = ρ 14 := by simp [σ13, σ12, setR_other]
  have s14 : σ14 15 = ρ 15 := by simp [σ14, σ13, σ12, setR_other]
  have s15 : σ15 16 = ρ 16 := by simp [σ15, σ14, σ13, σ12, setR_other]
  have s16 : σ16 17 = ρ 17 := by simp [σ16, σ15, σ14, σ13, σ12, setR_other]
  have s17 : σ17 18 = ρ 18 := by simp [σ17, σ16, σ15, σ14, σ13, σ12, setR_other]
  have s18 : σ18 19 = ρ 19 := by simp [σ18, σ17, σ16, σ15, σ14, σ13, σ12, setR_other]
  have s19 : σ19 20 = ρ 20 := by simp [σ19, σ18, σ17, σ16, σ15, σ14, σ13, σ12, setR_other]
  have s20 : σ20 21 = ρ 21 := by simp [σ20, σ19, σ18, σ17, σ16, σ15, σ14, σ13, σ12, setR_other]
  rw [s12, s13, s14, s15, s16, s17, s18, s19, s20] at hSeq
  exact runs_mono (by omega) hSeq

private def cmRevLast37 : Stmt 37 :=
  .seq (subCopies 16 17 26 4) (.seq (subIncs 17 7)
  (.seq (zeroReg 14) (.seq (addCopies 21 14 26 1)
  (.seq (zeroReg 15) (.seq (addCopies 21 15 26 1) (.seq (addCopies 16 15 26 1)
        (shiftStmt 12 (emitCmStepRevAt 0 1 2 3 4 5))))))))

private theorem cmRevLast_cost_le (W p r14 r15 m : Nat)
    (h14 : r14 ≤ m) (h15 : r15 ≤ m) (hp : p ≤ m) :
    4 * (16 * W + 4) + (2 * 7 + (6 * r14 + 2 + (1 * (16 * p + 10) + 1 +
      (6 * r15 + 2 + (1 * (16 * p + 10) + 1 + (1 * (16 * W + 10) + 1 +
      (W * (2592 * m + 550) + 6000 * m + 3000))))))) ≤
    W * (2592 * m + 750) + 6070 * m + 3120 := by
  have hW_slack : W * (2592 * m + 550) + 200 * W = W * (2592 * m + 750) := by
    rw [Nat.mul_comm 200 W, ← Nat.mul_add]
  omega

private theorem cmRevLast37_spec {m : Nat} {w : List OutSym}
    (Ab Bb W p : Nat) (ρ ρ0 : Regs 37) (pos : Nat)
    (hz : ZeroFrom 22 ρ) (hlo : ∀ j : Fin 38, j.val < 12 → ρ j = ρ0 j)
    (h12 : ρ 12 = Ab) (h13 : ρ 13 = Bb + (W - 1))
    (h14m : ρ 14 ≤ m) (h15m : ρ 15 ≤ m)
    (h16 : ρ 16 = W) (h17 : ρ 17 = p + (W + 1) + cmStepSize W)
    (h18 : ρ 18 = 0) (h19m : ρ 19 ≤ m) (h20m : ρ 20 ≤ m) (h21 : ρ 21 = p)
    (hWpos : 1 ≤ W) (hAbm : Ab + W ≤ m) (hBbm : Bb + W ≤ m)
    (hPm : p + cappedMulSize W ≤ m)
    (hAbP : Out Ab W p (cappedMulSize W)) (hBbP : Out Bb W p (cappedMulSize W)) :
    ∃ ρL : Regs 37,
      ZeroFrom 22 ρL ∧ (∀ j : Fin 38, j.val < 12 → ρL j = ρ0 j) ∧
      ρL 12 ≤ m ∧ ρL 13 ≤ m ∧ ρL 14 ≤ m ∧ ρL 15 ≤ m ∧ ρL 16 ≤ m ∧
      ρL 17 ≤ m ∧ ρL 18 ≤ m ∧ ρL 19 ≤ m ∧ ρL 20 ≤ m ∧ ρL 21 ≤ m ∧
      Runs w cmRevLast37 ρ pos ρL pos (W * (2592 * m + 750) + 6070 * m + 3120)
        (encodeQuantumGates (compile m
          (cmStepG Ab (Bb + (W - 1)) p (p + W) W (p + (W + 1))).reverse)) := by
  have hcmsz : cappedMulSize W = W + 1 + W * cmStepSize W := rfl
  have hcsz : cmStepSize W = 4 * W + 7 := rfl
  have hStepLe : cmStepSize W ≤ W * cmStepSize W := Nat.le_mul_of_pos_left _ hWpos
  have hAb_m : Ab ≤ m := by omega
  have hBb_m : Bb + (W - 1) ≤ m := by omega
  have hp_m : p ≤ m := by omega
  have hpW_m : p + W ≤ m := by omega
  have hW_m : W ≤ m := by omega
  have hpW1_m : p + (W + 1) ≤ m := by omega
  have h26 : ρ 26 = 0 := hz 26 (by decide)
  have l1 := subCopies_spec (w := w) (16 : Fin 38) 17 26 (by decide) (by decide) (by decide) 4 ρ pos h26
  set ρL1 := setR ρ 17 (ρ 17 - 4 * ρ 16)
  have l2 := subIncs_spec (w := w) (17 : Fin 38) 7 ρL1 pos
  set ρL2 := setR ρL1 17 (ρL1 17 - 7)
  have hL2_17 : ρL2 17 = p + (W + 1) := by simp [ρL2, ρL1, setR_same, h16, h17, hcsz]; omega
  have hL2_eq : ρL2 = setR ρ 17 (p + (W + 1)) := by
    funext j; by_cases hj : j = 17
    · subst hj; rw [hL2_17, setR_same]
    · simp [ρL2, ρL1, setR_other _ _ hj]
  rw [hL2_eq] at l2
  set σ2 := setR ρ 17 (p + (W + 1))
  have l3 := zeroReg_run (w := w) (14 : Fin 38) σ2 pos
  set σ3 := setR σ2 14 0
  have l4 := addCopies_spec (w := w) (21 : Fin 38) 14 26 (by decide) (by decide) (by decide) 1 σ3 pos
    (by simp [σ3, σ2, setR_other, h26])
  have hσ4_eq : setR σ3 14 (σ3 14 + 1 * σ3 21) = setR σ2 14 p := by
    funext j; by_cases hj : j = 14
    · subst hj; simp [σ3, σ2, setR_same, setR_other, h21]
    · simp [σ3, setR_other _ _ hj]
  rw [hσ4_eq] at l4
  set σ4 := setR σ2 14 p
  have l5 := zeroReg_run (w := w) (15 : Fin 38) σ4 pos
  set σ5 := setR σ4 15 0
  have l6 := addCopies_spec (w := w) (21 : Fin 38) 15 26 (by decide) (by decide) (by decide) 1 σ5 pos
    (by simp [σ5, σ4, σ2, setR_other, h26])
  have hσ6_eq : setR σ5 15 (σ5 15 + 1 * σ5 21) = setR σ4 15 p := by
    funext j; by_cases hj : j = 15
    · subst hj; simp [σ5, σ4, σ2, setR_same, setR_other, h21]
    · simp [σ5, setR_other _ _ hj]
  rw [hσ6_eq] at l6
  set σ6 := setR σ4 15 p
  have l7 := addCopies_spec (w := w) (16 : Fin 38) 15 26 (by decide) (by decide) (by decide) 1 σ6 pos
    (by simp [σ6, σ4, σ2, setR_other, h26])
  have hσ7_eq : setR σ6 15 (σ6 15 + 1 * σ6 16) = setR σ4 15 (p + W) := by
    funext j; by_cases hj : j = 15
    · subst hj; simp [σ6, σ4, σ2, setR_same, setR_other, h16]
    · simp [σ6, setR_other _ _ hj]
  rw [hσ7_eq] at l7
  set ρL7 := setR σ4 15 (p + W)
  have hL7_12 : ρL7 12 = Ab := by simp [ρL7, σ4, σ2, setR_other, h12]
  have hL7_13 : ρL7 13 = Bb + (W - 1) := by simp [ρL7, σ4, σ2, setR_other, h13]
  have hL7_14 : ρL7 14 = p := by simp [ρL7, σ4, setR_same, setR_other]
  have hL7_15 : ρL7 15 = p + W := by simp [ρL7, setR_same]
  have hL7_16 : ρL7 16 = W := by simp [ρL7, σ4, σ2, setR_other, h16]
  have hL7_17 : ρL7 17 = p + (W + 1) := by simp [ρL7, σ4, σ2, setR_same, setR_other]
  have hL7_18 : ρL7 18 = 0 := by simp [ρL7, σ4, σ2, setR_other, h18]
  have hL7_19 : ρL7 19 = ρ 19 := by simp [ρL7, σ4, σ2, setR_other]
  have hL7_20 : ρL7 20 = ρ 20 := by simp [ρL7, σ4, σ2, setR_other]
  have hL7_21 : ρL7 21 = p := by simp [ρL7, σ4, σ2, setR_other, h21]
  have hL7_z : ZeroFrom 22 ρL7 := fun j hj => by
    simp only [ρL7, σ4, σ2,
      setR_ne (by omega : j.val ≠ (15 : Fin 38).val),
      setR_ne (by omega : j.val ≠ (14 : Fin 38).val),
      setR_ne (by omega : j.val ≠ (17 : Fin 38).val)]
    exact hz j hj
  have hL7_lo : ∀ j : Fin 38, j.val < 12 → ρL7 j = ρ0 j := fun j hj => by
    simp only [ρL7, σ4, σ2,
      setR_ne (by omega : j.val ≠ (15 : Fin 38).val),
      setR_ne (by omega : j.val ≠ (14 : Fin 38).val),
      setR_ne (by omega : j.val ≠ (17 : Fin 38).val)]
    exact hlo j hj
  let σL : Regs 25 := fun i => ρL7 (shiftReg 12 25 i)
  have hσL_z : ZeroFrom 14 σL := fun j hj => hL7_z (shiftReg 12 25 j) (by simp [shiftReg]; omega)
  have hσL_0 : σL 0 = Ab := by dsimp only [σL]; rw [show shiftReg 12 25 0 = (12 : Fin 38) from rfl]; exact hL7_12
  have hσL_1 : σL 1 = Bb + (W - 1) := by dsimp only [σL]; rw [show shiftReg 12 25 1 = (13 : Fin 38) from rfl]; exact hL7_13
  have hσL_2 : σL 2 = p := by dsimp only [σL]; rw [show shiftReg 12 25 2 = (14 : Fin 38) from rfl]; exact hL7_14
  have hσL_3 : σL 3 = p + W := by dsimp only [σL]; rw [show shiftReg 12 25 3 = (15 : Fin 38) from rfl]; exact hL7_15
  have hσL_4 : σL 4 = W := by dsimp only [σL]; rw [show shiftReg 12 25 4 = (16 : Fin 38) from rfl]; exact hL7_16
  have hσL_5 : σL 5 = p + (W + 1) := by dsimp only [σL]; rw [show shiftReg 12 25 5 = (17 : Fin 38) from rfl]; exact hL7_17
  have hLast0 := emitCmStepRevAt_spec (m := m) (w := w) 0 1 2 3 4 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    σL pos hσL_z
    (by rw [hσL_0, hσL_4]; exact hAbm)
    (by rw [hσL_1]; omega)
    (by rw [hσL_2, hσL_4]; omega)
    (by rw [hσL_3]; omega)
    (by rw [hσL_5, hσL_4]; omega)
    (by rw [hσL_0, hσL_4, hσL_5]; rcases hAbP with h | h
        · left; omega
        · right; omega)
    (by rw [hσL_2, hσL_4, hσL_5]; left; omega)
    (by rw [hσL_1, hσL_5, hσL_4]; rcases hBbP with h | h
        · left; omega
        · right; omega)
    (by rw [hσL_3, hσL_5]; left; omega)
  rw [hσL_0, hσL_1, hσL_2, hσL_3, hσL_4, hσL_5] at hLast0
  have l8 := runs_shiftStmt_self hLast0 ρL7 (fun _ => rfl)
  have hSeq := runs_seq l1 (runs_seq l2 (runs_seq l3 (runs_seq l4 (runs_seq l5 (runs_seq l6 (runs_seq l7 l8))))))
  simp only [List.nil_append] at hSeq
  have hσ2_14 : σ2 14 = ρ 14 := by simp [σ2, setR_other]
  have hσ3_21 : σ3 21 = p := by simp [σ3, σ2, setR_other, h21]
  have hσ4_15 : σ4 15 = ρ 15 := by simp [σ4, σ2, setR_other]
  have hσ5_21 : σ5 21 = p := by simp [σ5, σ4, σ2, setR_other, h21]
  have hσ6_16 : σ6 16 = W := by simp [σ6, σ4, σ2, setR_other, h16]
  have hCost : 4 * (16 * ρ 16 + 4) + (2 * 7 + (6 * σ2 14 + 2 + (1 * (16 * σ3 21 + 10) + 1 +
      (6 * σ4 15 + 2 + (1 * (16 * σ5 21 + 10) + 1 + (1 * (16 * σ6 16 + 10) + 1 +
      (W * (2592 * m + 550) + 6000 * m + 3000))))))) ≤
      W * (2592 * m + 750) + 6070 * m + 3120 := by
    rw [h16, hσ2_14, hσ3_21, hσ4_15, hσ5_21, hσ6_16]
    exact cmRevLast_cost_le W p (ρ 14) (ρ 15) m h14m h15m hp_m
  exact ⟨ρL7, hL7_z, hL7_lo,
    hL7_12 ▸ hAb_m, hL7_13 ▸ hBb_m, hL7_14 ▸ hp_m,
    hL7_15 ▸ hpW_m, hL7_16 ▸ hW_m, hL7_17 ▸ hpW1_m,
    by rw [hL7_18]; exact Nat.zero_le m, hL7_19 ▸ h19m, hL7_20 ▸ h20m,
    hL7_21 ▸ hp_m,
    by unfold cmRevLast37; exact runs_mono hCost hSeq⟩

/-- State-preserving `cappedMulCleanG` (`rev = false`) and `(cappedMulCleanG).reverse` (`rev = true`)
    emitter (`Stmt 37`, Tier 0 = `0..11`, `ZeroFrom 12`). -/
def emitCappedMulCleanAt (rev : Bool) (rAb rBb rOutR rOutOv rW rP : Fin 38) : Stmt 37 :=
  .seq (cmSetup37 rAb rBb rOutR rOutOv rW rP)
  (.seq cmFwdLoop37
  (.seq (if rev then
          .seq (shiftStmt 12 (emitCXOff 3 8 0 0)) (shiftStmt 12 (emitCopyRevAt 2 7 4))
         else
          .seq (shiftStmt 12 (emitCopyAt 2 7 4)) (shiftStmt 12 (emitCXOff 3 8 0 0)))
  (.seq (addCopies 16 18 26 1) (.seq (.dec 18)
  (.seq cmRevLoop37
  (.seq cmRevLast37
        cmTear37))))))

private theorem cmClean_cost_le (W m : Nat) (hWpos : 1 ≤ W) (hWm : W ≤ m) :
    224 * m + 160 + (W * (W * (2592 * m + 750) + 6070 * m + 3120) + 2 +
      (W * (192 * m + 40) + 410 * m + 160 +
        (1 * (16 * W + 10) + 1 + (2 + ((W - 1) * (W * (2592 * m + 750) + 6070 * m + 3120) + 2 +
          (W * (2592 * m + 750) + 6070 * m + 3120 + (60 * m + 25))))))) ≤
    W * (W * (5184 * m + 1500) + 12350 * m + 6300) + 1200 * m + 500 := by
  have hW_eq : Nat.succ (W - 1) = W := by omega
  have hRevComb :
      (W - 1) * (W * (2592 * m + 750) + 6070 * m + 3120) + (W * (2592 * m + 750) + 6070 * m + 3120) =
      W * (W * (2592 * m + 750) + 6070 * m + 3120) := by
    rw [← Nat.succ_mul, hW_eq]
  have hTwoLoops :
      W * (W * (2592 * m + 750) + 6070 * m + 3120) +
      W * (W * (2592 * m + 750) + 6070 * m + 3120) +
      W * (192 * m + 40) ≤
      W * (W * (5184 * m + 1500) + 12350 * m + 6300) := by
    rw [← Nat.mul_add, ← Nat.mul_add]
    refine Nat.mul_le_mul_left W ?_
    have h2 : W * (2592 * m + 750) + W * (2592 * m + 750) = W * (5184 * m + 1500) := by
      rw [← Nat.mul_add]
      have h2' : 2592 * m + 750 + (2592 * m + 750) = 5184 * m + 1500 := by
        rw [Nat.add_assoc, Nat.add_left_comm 750 (2592 * m) 750, ← Nat.add_assoc, ← Nat.add_mul]
      rw [h2']
    omega
  omega

theorem emitCappedMulCleanAt_spec {m : Nat} {w : List OutSym} (rev : Bool)
    (rAb rBb rOutR rOutOv rW rP : Fin 38)
    (hAb : rAb.val < 12) (hBb : rBb.val < 12) (hOR : rOutR.val < 12)
    (hOO : rOutOv.val < 12) (hW : rW.val < 12) (hP : rP.val < 12)
    (ρ : Regs 37) (pos : Nat) (hz : ZeroFrom 12 ρ)
    (hWpos : 1 ≤ ρ rW)
    (hAbm : ρ rAb + ρ rW ≤ m) (hBbm : ρ rBb + ρ rW ≤ m)
    (hORm : ρ rOutR + ρ rW ≤ m) (hOOm : ρ rOutOv < m)
    (hPm : ρ rP + cappedMulSize (ρ rW) ≤ m)
    (hAbP : Out (ρ rAb) (ρ rW) (ρ rP) (cappedMulSize (ρ rW)))
    (hBbP : Out (ρ rBb) (ρ rW) (ρ rP) (cappedMulSize (ρ rW)))
    (hORP : Out (ρ rOutR) (ρ rW) (ρ rP) (cappedMulSize (ρ rW)))
    (hOOP : ρ rOutOv < ρ rP ∨ ρ rP + cappedMulSize (ρ rW) ≤ ρ rOutOv) :
    Runs w (emitCappedMulCleanAt rev rAb rBb rOutR rOutOv rW rP) ρ pos ρ pos
      (ρ rW * (ρ rW * (5184 * m + 1500) + 12350 * m + 6300) + 1200 * m + 500)
      (encodeQuantumGates (compile m (if rev then
        (cappedMulCleanG (ρ rAb) (ρ rBb) (ρ rOutR) (ρ rOutOv) (ρ rW) (ρ rP)).reverse
       else
        cappedMulCleanG (ρ rAb) (ρ rBb) (ρ rOutR) (ρ rOutOv) (ρ rW) (ρ rP)))) := by
  generalize hWeq : ρ rW = W
  generalize hPeq : ρ rP = p
  generalize hAbeq : ρ rAb = Ab
  generalize hBbeq : ρ rBb = Bb
  generalize hOReq : ρ rOutR = outR
  generalize hOOeq : ρ rOutOv = outOv
  simp only [hWeq, hPeq, hAbeq, hBbeq, hOReq, hOOeq] at hWpos hAbm hBbm hORm hOOm hPm hAbP hBbP hORP hOOP
  have hcmsz : cappedMulSize W = W + 1 + W * cmStepSize W := rfl
  have hcsz : cmStepSize W = 4 * W + 7 := rfl
  obtain ⟨ρ14, h14_z, h14_lo, h14_12, h14_13, h14_14, h14_15, h14_16, h14_17, h14_18, h14_19, h14_20, h14_21, hSetup⟩ :=
    cmSetup37_spec (m := m) (w := w) rAb rBb rOutR rOutOv rW rP hAb hBb hOR hOO hW hP ρ pos hz
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  simp only [hWeq, hPeq, hAbeq, hBbeq, hOReq, hOOeq] at h14_12 h14_13 h14_14 h14_15 h14_16 h14_17 h14_18 h14_19 h14_20 h14_21
  -- Forward loop
  have hFwd := cmFwdLoop37_spec (m := m) (w := w) Ab Bb W W p (p + W) (p + (W + 1)) ρ14 pos
    h14_z h14_12 h14_13 h14_14 h14_15 h14_16 h14_17 h14_18
    hAbm hBbm (by omega) (by omega) (by omega)
    (by rcases hAbP with h | h
        · left; omega
        · right; omega)
    (by rcases hBbP with h | h
        · left; omega
        · right; omega)
  set ρF := setR (setR (setR (setR (setR ρ14 13 Bb) 14 (cmFinalR W W p (p + (W + 1))))
    15 (cmFinalOv W W (p + W) (p + (W + 1)))) 17 (p + (W + 1) + W * cmStepSize W)) 18 0
  set fR := cmFinalR W W p (p + (W + 1))
  set fOv := cmFinalOv W W (p + W) (p + (W + 1))
  have hfRm : fR + W ≤ p + cappedMulSize W := by
    have := cmFinalR_lt_end W W p (p + (W + 1)) (by omega); omega
  have hfOvm : fOv < p + cappedMulSize W := by
    have := cmFinalOv_lt_end W W (p + W) (p + (W + 1)) (by omega); omega
  have hfRge : p ≤ fR := cmFinalR_ge_base W W p (p + (W + 1)) p (by omega) (by omega)
  have hfOvge : p ≤ fOv := cmFinalOv_ge_base W W (p + W) (p + (W + 1)) p (by omega) (by omega)
  -- Middle copy + cx (or reversed)
  let σF : Regs 25 := fun i => ρF (shiftReg 12 25 i)
  have hσF_z : ZeroFrom 14 σF := fun j hj => by
    have : (shiftReg 12 25 j).val ≥ 22 := by simp [shiftReg]; omega
    simp only [σF, ρF,
      setR_ne (by omega : (shiftReg 12 25 j).val ≠ (18 : Fin 38).val),
      setR_ne (by omega : (shiftReg 12 25 j).val ≠ (17 : Fin 38).val),
      setR_ne (by omega : (shiftReg 12 25 j).val ≠ (15 : Fin 38).val),
      setR_ne (by omega : (shiftReg 12 25 j).val ≠ (14 : Fin 38).val),
      setR_ne (by omega : (shiftReg 12 25 j).val ≠ (13 : Fin 38).val)]
    exact h14_z (shiftReg 12 25 j) this
  have hσF_2 : σF 2 = fR := by change ρF 14 = fR; simp [ρF, setR_same, setR_other, fR]
  have hσF_3 : σF 3 = fOv := by change ρF 15 = fOv; simp [ρF, setR_same, setR_other, fOv]
  have hσF_4 : σF 4 = W := by change ρF 16 = W; simp [ρF, setR_other, h14_16]
  have hσF_7 : σF 7 = outR := by change ρF 19 = outR; simp [ρF, setR_other, h14_19]
  have hσF_8 : σF 8 = outOv := by change ρF 20 = outOv; simp [ρF, setR_other, h14_20]
  have hMid : Runs w (if rev then
          .seq (shiftStmt 12 (emitCXOff 3 8 0 0)) (shiftStmt 12 (emitCopyRevAt 2 7 4))
         else
          .seq (shiftStmt 12 (emitCopyAt 2 7 4)) (shiftStmt 12 (emitCXOff 3 8 0 0)))
      ρF pos ρF pos (W * (192 * m + 40) + 410 * m + 160)
      (encodeQuantumGates (compile m (if rev then
        [.cx fOv outOv] ++ (copyG fR outR W).reverse
       else
        copyG fR outR W ++ [.cx fOv outOv]))) := by
    have hCX0 := emitCXOff_spec (m := m) (w := w) 3 8 (by decide) (by decide) 0 0 σF pos hσF_z
      (by rw [hσF_3]; omega) (by rw [hσF_8]; omega)
      (by rw [hσF_3, hσF_8]; rcases hOOP with h | h <;> omega)
    rw [hσF_3, hσF_8, Nat.add_zero, Nat.add_zero] at hCX0
    have hCX := runs_shiftStmt_self hCX0 ρF (fun _ => rfl)
    cases rev
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hCp0 := emitCopyAt_spec (m := m) (w := w) 2 7 4 (by decide) (by decide) (by decide)
        σF pos hσF_z (by rw [hσF_2, hσF_4]; omega) (by rw [hσF_7, hσF_4]; omega)
        (by rw [hσF_2, hσF_7]; rcases hORP with h | h <;> omega)
      rw [hσF_2, hσF_7, hσF_4] at hCp0
      have hCp := runs_shiftStmt_self hCp0 ρF (fun _ => rfl)
      have hseq := runs_seq hCp hCX
      rw [← encodeQuantumGates_compile_append] at hseq
      have : W * (192 * m + 27) ≤ W * (192 * m + 40) := Nat.mul_le_mul_left W (by omega)
      exact runs_mono (by omega) hseq
    · simp only [↓reduceIte]
      have hCp0 := emitCopyRevAt_spec (m := m) (w := w) 2 7 4 (by decide) (by decide) (by decide)
        σF pos hσF_z (by rw [hσF_2, hσF_4]; omega) (by rw [hσF_7, hσF_4]; omega)
        (by rw [hσF_2, hσF_7]; rcases hORP with h | h <;> omega)
      rw [hσF_2, hσF_7, hσF_4] at hCp0
      have hCp := runs_shiftStmt_self hCp0 ρF (fun _ => rfl)
      have hseq := runs_seq hCX hCp
      rw [← encodeQuantumGates_compile_append] at hseq
      exact runs_mono (by omega) hseq
  -- Reverse loop: set 18 := W - 1, run cmRevLoop37, then cmRevLast37, then cmTear37
  have hF_26 : ρF 26 = 0 := by
    simp only [ρF, setR_ne (by decide : (26 : Fin 38).val ≠ (18 : Fin 38).val),
      setR_ne (by decide : (26 : Fin 38).val ≠ (17 : Fin 38).val),
      setR_ne (by decide : (26 : Fin 38).val ≠ (15 : Fin 38).val),
      setR_ne (by decide : (26 : Fin 38).val ≠ (14 : Fin 38).val),
      setR_ne (by decide : (26 : Fin 38).val ≠ (13 : Fin 38).val)]
    exact h14_z 26 (by decide)
  have r1 := addCopies_spec (w := w) (16 : Fin 38) 18 26 (by decide) (by decide) (by decide) 1 ρF pos hF_26
  set ρR1 := setR ρF 18 (ρF 18 + 1 * ρF 16)
  have r2 : Runs w (.dec 18) ρR1 pos (setR ρR1 18 (ρR1 18 - 1)) pos 2 [] :=
    ⟨2, Nat.le_refl _, Exec.dec 18 ρR1 pos⟩
  set ρR2 := setR ρR1 18 (ρR1 18 - 1)
  have hW_eq : (W - 1) + 1 = W := by omega
  have hR2_z : ZeroFrom 22 ρR2 := fun j hj => by
    simp only [ρR2, ρR1, ρF,
      setR_ne (by omega : j.val ≠ (18 : Fin 38).val), setR_ne (by omega : j.val ≠ (17 : Fin 38).val),
      setR_ne (by omega : j.val ≠ (15 : Fin 38).val), setR_ne (by omega : j.val ≠ (14 : Fin 38).val),
      setR_ne (by omega : j.val ≠ (13 : Fin 38).val)]
    exact h14_z j hj
  obtain ⟨Rb', ovB', hRb'm, hovB'm, hRevL⟩ :=
    cmRevLoop37_spec (m := m) (w := w) Ab W (p + (W + 1)) (W - 1) Bb ρR2 pos hR2_z
      (by simp [ρR2, ρR1, ρF, setR_other, h14_12])
      (by simp [ρR2, ρR1, ρF, setR_same, setR_other])
      (by simp [ρR2, ρR1, ρF, setR_other, h14_16])
      (by simp [ρR2, ρR1, ρF, setR_same, setR_other, hW_eq])
      (by simp [ρR2, ρR1, ρF, setR_same, setR_other, h14_16])
      (by simp [ρR2, ρR1, ρF, setR_same, setR_other]; omega)
      (by simp [ρR2, ρR1, ρF, setR_same, setR_other]; omega)
      hAbm (by omega) (by rw [hW_eq]; omega)
      (by rcases hAbP with h | h
          · left; omega
          · right; rw [hW_eq]; omega)
      (by rcases hBbP with h | h
          · left; omega
          · right; rw [hW_eq]; omega)
  set ρR3 := setR (setR (setR (setR (setR ρR2 13 (Bb + (W - 1))) 14 Rb') 15 ovB')
    17 (p + (W + 1) + cmStepSize W)) 18 0
  have hR3_z : ZeroFrom 22 ρR3 := fun j hj => by
    simp only [ρR3,
      setR_ne (by omega : j.val ≠ (18 : Fin 38).val), setR_ne (by omega : j.val ≠ (17 : Fin 38).val),
      setR_ne (by omega : j.val ≠ (15 : Fin 38).val), setR_ne (by omega : j.val ≠ (14 : Fin 38).val),
      setR_ne (by omega : j.val ≠ (13 : Fin 38).val)]
    exact hR2_z j hj
  have hR3_lo : ∀ j : Fin 38, j.val < 12 → ρR3 j = ρ j := fun j hj => by
    simp only [ρR3, ρR2, ρR1, ρF,
      setR_ne (by omega : j.val ≠ (18 : Fin 38).val), setR_ne (by omega : j.val ≠ (17 : Fin 38).val),
      setR_ne (by omega : j.val ≠ (15 : Fin 38).val), setR_ne (by omega : j.val ≠ (14 : Fin 38).val),
      setR_ne (by omega : j.val ≠ (13 : Fin 38).val)]
    exact h14_lo j hj
  obtain ⟨ρL, hLz, hLlo, hL12, hL13, hL14, hL15, hL16, hL17, hL18, hL19, hL20, hL21, hLast⟩ :=
    cmRevLast37_spec (m := m) (w := w) Ab Bb W p ρR3 ρ pos hR3_z hR3_lo
      (by simp [ρR3, ρR2, ρR1, ρF, setR_other, h14_12])
      (by simp [ρR3, setR_same, setR_other])
      (by simp [ρR3, setR_same, setR_other]; exact hRb'm)
      (by simp [ρR3, setR_same, setR_other]; exact hovB'm)
      (by simp [ρR3, ρR2, ρR1, ρF, setR_other, h14_16])
      (by simp [ρR3, setR_same, setR_other])
      (by simp [ρR3, setR_same])
      (by simp [ρR3, ρR2, ρR1, ρF, setR_other, h14_19]; omega)
      (by simp [ρR3, ρR2, ρR1, ρF, setR_other, h14_20]; omega)
      (by simp [ρR3, ρR2, ρR1, ρF, setR_other, h14_21])
      hWpos hAbm hBbm hPm hAbP hBbP
  have hTear := cmTear37_spec (m := m) (w := w) ρL ρ pos hz hLz hLlo
    hL12 hL13 hL14 hL15 hL16 hL17 hL18 hL19 hL20 hL21
  have hAll := runs_seq hSetup (runs_seq hFwd (runs_seq hMid
    (runs_seq r1 (runs_seq r2 (runs_seq hRevL (runs_seq hLast hTear))))))
  simp only [List.nil_append, List.append_nil] at hAll
  have hRevOut :
      (cmLoopG Ab Bb W (W - 1) (p + (W + 1) + cmOffR W) (p + (W + 1) + cmOffOv2 W)
        (p + (W + 1) + cmStepSize W)).reverse ++
      (cmStepG Ab (Bb + (W - 1)) p (p + W) W (p + (W + 1))).reverse =
      (cmLoopG Ab Bb W W p (p + W) (p + (W + 1))).reverse := by
    have hL : cmLoopG Ab Bb W W p (p + W) (p + (W + 1)) =
        cmStepG Ab (Bb + (W - 1)) p (p + W) W (p + (W + 1)) ++
        cmLoopG Ab Bb W (W - 1) (p + (W + 1) + cmOffR W) (p + (W + 1) + cmOffOv2 W)
          (p + (W + 1) + cmStepSize W) := by
      rw [← hW_eq]; rfl
    rw [hL, List.reverse_append]
  have hout :
      encodeQuantumGates (compile m (cmLoopG Ab Bb W W p (p + W) (p + (W + 1)))) ++
      (encodeQuantumGates (compile m (if rev then [.cx fOv outOv] ++ (copyG fR outR W).reverse else copyG fR outR W ++ [.cx fOv outOv])) ++
      (encodeQuantumGates (compile m (cmLoopG Ab Bb W (W - 1) (p + (W + 1) + cmOffR W) (p + (W + 1) + cmOffOv2 W) (p + (W + 1) + cmStepSize W)).reverse) ++
       encodeQuantumGates (compile m (cmStepG Ab (Bb + (W - 1)) p (p + W) W (p + (W + 1))).reverse))) =
      encodeQuantumGates (compile m (if rev then
        (cappedMulCleanG Ab Bb outR outOv W p).reverse
       else
        cappedMulCleanG Ab Bb outR outOv W p)) := by
    rw [← encodeQuantumGates_compile_append, hRevOut, ← encodeQuantumGates_compile_append,
        ← encodeQuantumGates_compile_append]
    cases rev
    · simp only [Bool.false_eq_true, ↓reduceIte, cappedMulCleanG, fR, fOv, List.append_assoc]
    · simp only [↓reduceIte, cappedMulCleanG, fR, fOv, List.reverse_append, List.reverse_reverse,
        List.reverse_singleton, List.append_assoc]
  rw [hout] at hAll
  have hF_16 : ρF 16 = W := by simp [ρF, setR_other, h14_16]
  rw [hF_16] at hAll
  unfold emitCappedMulCleanAt
  exact runs_mono (cmClean_cost_le W m hWpos (by omega)) hAll


/-! ## 2b. `liftStmt` for lifting `Stmt k1` into `Stmt k2` (`k1 ≤ k2`) -/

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
          rw [setR_other _ _ h1, setR_other _ _ h2]; exact (hρ ⟨j.val, hj⟩).symm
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
          rw [setR_other _ _ h1, setR_other _ _ h2]; exact (hρ ⟨j.val, hj⟩).symm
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
  | ifSymT hp _ ih => intro ρ hρ; exact Exec.ifSymT hp (ih ρ hρ)
  | ifSymF hp _ ih => intro ρ hρ; exact Exec.ifSymF hp (ih ρ hρ)
  | seq _ _ ih1 ih2 =>
    rename_i ρ1 _ ρ2 _ _ _ _ _ _ _
    intro ρ hρ
    have h1 := ih1 ρ hρ
    have h2 := ih2 (patchLo h ρ ρ1) (fun i => by simp [patchLo, liftReg, i.isLt])
    have hEq : patchLo h (patchLo h ρ ρ1) ρ2 = patchLo h ρ ρ2 := by
      funext j; dsimp [patchLo]; split <;> rfl
    rw [hEq] at h2; exact Exec.seq h1 h2
  | ifZT hr _ ih => intro ρ hρ; exact Exec.ifZT (by rw [hρ]; exact hr) (ih ρ hρ)
  | ifZF hr _ ih => intro ρ hρ; exact Exec.ifZF (by rw [hρ]; exact hr) (ih ρ hρ)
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
    {σ : Regs k1} {p0 B : Nat} {o : List OutSym}
    (hr : Runs w s σ p0 σ p0 B o) (ρ : Regs k2)
    (hρ : ∀ i : Fin (k1 + 1), ρ (liftReg h i) = σ i) :
    Runs w (liftStmt h s) ρ p0 ρ p0 B o := by
  obtain ⟨c, hc, ex⟩ := hr
  have hEq : patchLo h ρ σ = ρ := by
    funext j; dsimp [patchLo]; split
    · next hj => exact (hρ ⟨j.val, hj⟩).symm
    · rfl
  have ex' := exec_liftStmt h ex ρ hρ
  rw [hEq] at ex'
  exact ⟨c, hc, ex'⟩

/-- Lift a `Stmt 25` emitter into `Stmt 49` shifted by 12 (reading regs `12..25`, scratch `26..37`). -/
private def call25On49 (s : Stmt 25) : Stmt 49 :=
  shiftStmt 12 (liftStmt (by decide : 25 ≤ 37) s)

private theorem runs_call25On49 {w : List OutSym} {s : Stmt 25}
    {σ : Regs 25} {p0 B : Nat} {o : List OutSym}
    (hr : Runs w s σ p0 σ p0 B o) (ρ : Regs 49)
    (hρ : ∀ i : Fin 26, ρ (shiftReg 12 37 (liftReg (by decide : 25 ≤ 37) i)) = σ i) :
    Runs w (call25On49 s) ρ p0 ρ p0 B o := by
  let τ : Regs 37 := fun j => ρ (shiftReg 12 37 j)
  have h1 : Runs w (liftStmt (by decide : 25 ≤ 37) s) τ p0 τ p0 B o :=
    runs_liftStmt_self (by decide : 25 ≤ 37) hr τ hρ
  exact runs_shiftStmt_self h1 ρ (fun _ => rfl)


/-! ## 3. Stmt 49 emitters: `cappedPowLeG` -/

/-- Setup registers 12..23 for `emitCappedPowLeAt`. -/
private def cpSetup49 (rTb rNb rOut rW rE rP : Fin 50) : Stmt 49 :=
  .seq
    (.seq (addCopies rTb 12 26 1)
    (.seq (addCopies rNb 13 26 1)
    (.seq (addCopies rOut 14 26 1)
    (.seq (addCopies rW 15 26 1)
    (.seq (addCopies rP 16 26 1)
    (.seq (addCopies rE 24 26 1)
    (.seq (.inc 24)
    (.seq (addCopies rW 25 26 1)
    (.seq (addIncs 25 2)
    (.seq (addMul 24 25 16 26 27)
    (.seq (zeroReg 24)
          (zeroReg 25))))))))))))
  (.seq
    (.seq (addCopies rP 17 26 1)
    (.seq (addCopies rP 18 26 1)
    (.seq (addCopies rW 18 26 1)
    (.seq (addIncs 18 2)
    (.seq (addCopies rP 19 26 1)
    (.seq (addCopies rW 19 26 2)
    (.seq (addIncs 19 2)
    (.seq (addCopies rP 20 26 1)
    (.seq (addCopies rW 20 26 1)
    (.seq (.inc 20)
    (.seq (addCopies rP 21 26 1)
    (.seq (addCopies rW 21 26 2)
    (.seq (addIncs 21 3)
          (addCopies rE 22 26 1))))))))))))))
    (.seq (addCopies 16 23 26 1)
    (.seq (addCopies 15 23 26 1)
    (.seq (.inc 23)
    (.seq (addCopies 15 24 26 4)
    (.seq (addIncs 24 7)
    (.seq (addMul 15 24 23 26 27)
          (zeroReg 24))))))))

/-- Zero registers 12..23 after `emitCappedPowLeAt`. -/
private def cpTear49 : Stmt 49 :=
  .seq (zeroReg 12)
  (.seq (zeroReg 13)
  (.seq (zeroReg 14)
  (.seq (zeroReg 15)
  (.seq (zeroReg 16)
  (.seq (zeroReg 17)
  (.seq (zeroReg 18)
  (.seq (zeroReg 19)
  (.seq (zeroReg 20)
  (.seq (zeroReg 21)
  (.seq (zeroReg 22)
        (zeroReg 23)))))))))))


private theorem cpSetup49_spec {m : Nat} {w : List OutSym}
    (rTb rNb rOut rW rE rP : Fin 50)
    (hTb : rTb.val < 12) (hNb : rNb.val < 12) (hOut : rOut.val < 12)
    (hW : rW.val < 12) (hE : rE.val < 12) (hP : rP.val < 12)
    (ρ : Regs 49) (pos : Nat) (hz : ZeroFrom 12 ρ)
    (hTbm : ρ rTb ≤ m) (hNbm : ρ rNb ≤ m) (hOutm : ρ rOut ≤ m)
    (hWm : ρ rW ≤ m) (hEm : ρ rE ≤ m) (hPm : ρ rP ≤ m)
    (hPmulm : ρ rP + (ρ rE + 1) * (ρ rW + 2) ≤ m) :
    ∃ ρS : Regs 49,
      ZeroFrom 24 ρS ∧
      (∀ j : Fin 50, j.val < 12 → ρS j = ρ j) ∧
      ρS 12 = ρ rTb ∧
      ρS 13 = ρ rNb ∧
      ρS 14 = ρ rOut ∧
      ρS 15 = ρ rW ∧
      ρS 16 = ρ rP + (ρ rE + 1) * (ρ rW + 2) ∧
      ρS 17 = ρ rP + cpAcc (ρ rW) 0 ∧
      ρS 18 = ρ rP + cpAcc (ρ rW) 1 ∧
      ρS 19 = ρ rP + cpOvLoc (ρ rW) 1 ∧
      ρS 20 = ρ rP + cpOv (ρ rW) 0 ∧
      ρS 21 = ρ rP + cpOv (ρ rW) 1 ∧
      ρS 22 = ρ rE ∧
      ρS 23 = ρ rP + cpLeOffGeq (ρ rW) (ρ rE) ∧
      Runs w (cpSetup49 rTb rNb rOut rW rE rP) ρ pos ρS pos
        ((ρ rE + 1) * (16 * ρ rW + 60) + ρ rW * (64 * ρ rW + 140) + 500 * m + 500) [] := by
  have stepAdd1 : ∀ (rSrc rDst : Fin 50) (σ : Regs 49),
      rSrc.val < 12 → 12 ≤ rDst.val → rDst.val < 26 → σ 26 = 0 →
      Runs w (addCopies rSrc rDst 26 1) σ pos (setR σ rDst (σ rDst + σ rSrc)) pos (16 * σ rSrc + 11) [] := by
    intro rSrc rDst σ hS hD1 hD2 h26
    have h := addCopies_spec (w := w) rSrc rDst 26 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega))
      (fin_ne_of_lt (by omega)) 1 σ pos h26
    simpa [Nat.one_mul] using h
  -- Part A: regs 12..16 (16 = p + (e + 1) * (W + 2)), 17+ zero
  have a1 := stepAdd1 rTb 12 ρ hTb (by decide) (by decide) (hz 26 (by decide))
  set σ1 := setR ρ 12 (ρ 12 + ρ rTb)
  have h1lo : ∀ j : Fin 50, j.val < 12 → σ1 j = ρ j := fun j hj => setR_ne (by omega : j.val ≠ (12 : Fin 50).val)
  have h1z : ∀ j : Fin 50, 13 ≤ j.val → σ1 j = 0 := fun j hj => by
    rw [show σ1 j = ρ j from setR_ne (by omega : j.val ≠ (12 : Fin 50).val)]; exact hz j (by omega)
  have a2 := stepAdd1 rNb 13 σ1 hNb (by decide) (by decide) (h1z 26 (by decide))
  set σ2 := setR σ1 13 (σ1 13 + σ1 rNb)
  have h2lo : ∀ j : Fin 50, j.val < 12 → σ2 j = ρ j := fun j hj => by
    rw [show σ2 j = σ1 j from setR_ne (by omega : j.val ≠ (13 : Fin 50).val)]; exact h1lo j hj
  have h2z : ∀ j : Fin 50, 14 ≤ j.val → σ2 j = 0 := fun j hj => by
    rw [show σ2 j = σ1 j from setR_ne (by omega : j.val ≠ (13 : Fin 50).val)]; exact h1z j (by omega)
  have a3 := stepAdd1 rOut 14 σ2 hOut (by decide) (by decide) (h2z 26 (by decide))
  set σ3 := setR σ2 14 (σ2 14 + σ2 rOut)
  have h3lo : ∀ j : Fin 50, j.val < 12 → σ3 j = ρ j := fun j hj => by
    rw [show σ3 j = σ2 j from setR_ne (by omega : j.val ≠ (14 : Fin 50).val)]; exact h2lo j hj
  have h3z : ∀ j : Fin 50, 15 ≤ j.val → σ3 j = 0 := fun j hj => by
    rw [show σ3 j = σ2 j from setR_ne (by omega : j.val ≠ (14 : Fin 50).val)]; exact h2z j (by omega)
  have a4 := stepAdd1 rW 15 σ3 hW (by decide) (by decide) (h3z 26 (by decide))
  set σ4 := setR σ3 15 (σ3 15 + σ3 rW)
  have h4lo : ∀ j : Fin 50, j.val < 12 → σ4 j = ρ j := fun j hj => by
    rw [show σ4 j = σ3 j from setR_ne (by omega : j.val ≠ (15 : Fin 50).val)]; exact h3lo j hj
  have h4z : ∀ j : Fin 50, 16 ≤ j.val → σ4 j = 0 := fun j hj => by
    rw [show σ4 j = σ3 j from setR_ne (by omega : j.val ≠ (15 : Fin 50).val)]; exact h3z j (by omega)
  have a5 := stepAdd1 rP 16 σ4 hP (by decide) (by decide) (h4z 26 (by decide))
  set σ5 := setR σ4 16 (σ4 16 + σ4 rP)
  have h5lo : ∀ j : Fin 50, j.val < 12 → σ5 j = ρ j := fun j hj => by
    rw [show σ5 j = σ4 j from setR_ne (by omega : j.val ≠ (16 : Fin 50).val)]; exact h4lo j hj
  have h5z : ∀ j : Fin 50, 17 ≤ j.val → σ5 j = 0 := fun j hj => by
    rw [show σ5 j = σ4 j from setR_ne (by omega : j.val ≠ (16 : Fin 50).val)]; exact h4z j (by omega)
  have a6 := stepAdd1 rE 24 σ5 hE (by decide) (by decide) (h5z 26 (by decide))
  set σ6 := setR σ5 24 (σ5 24 + σ5 rE)
  have a7 : Runs w (.inc 24) σ6 pos (setR σ6 24 (σ6 24 + 1)) pos 1 [] := ⟨1, Nat.le_refl _, Exec.inc 24 σ6 pos⟩
  set σ7 := setR σ6 24 (σ6 24 + 1)
  have h7lo : ∀ j : Fin 50, j.val < 12 → σ7 j = ρ j := fun j hj => by
    rw [show σ7 j = σ6 j from setR_ne (by omega : j.val ≠ (24 : Fin 50).val),
        show σ6 j = σ5 j from setR_ne (by omega : j.val ≠ (24 : Fin 50).val)]; exact h5lo j hj
  have h7_25 : σ7 25 = 0 := by simp [σ7, σ6, setR_other, h5z 25 (by decide)]
  have h7_26 : σ7 26 = 0 := by simp [σ7, σ6, setR_other, h5z 26 (by decide)]
  have h7_27 : σ7 27 = 0 := by simp [σ7, σ6, setR_other, h5z 27 (by decide)]
  have a8 := stepAdd1 rW 25 σ7 hW (by decide) (by decide) h7_26
  set σ8 := setR σ7 25 (σ7 25 + σ7 rW)
  have a9 := addIncs_spec (w := w) (25 : Fin 50) 2 σ8 pos
  set σ9 := setR σ8 25 (σ8 25 + 2)
  have h9_24 : σ9 24 = ρ rE + 1 := by
    simp [σ9, σ8, σ7, σ6, setR_other, setR_same, h5z 24 (by decide), h5lo rE hE]
  have h9_25 : σ9 25 = ρ rW + 2 := by
    simp [σ9, σ8, setR_same, h7_25, h7lo rW hW]
  have h9_16 : σ9 16 = ρ rP := by
    simp [σ9, σ8, σ7, σ6, σ5, setR_other, setR_same, h4z 16 (by decide), h4lo rP hP]
  have a10 := addMul_spec (w := w) (24 : Fin 50) 25 16 26 27
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    σ9 pos (by simp [σ9, σ8, setR_other, h7_26]) (by simp [σ9, σ8, setR_other, h7_27])
  set σ10 := setR σ9 16 (σ9 16 + σ9 24 * σ9 25)
  have a11 := zeroReg_run (w := w) (24 : Fin 50) σ10 pos
  set σ11 := setR σ10 24 0
  have a12 := zeroReg_run (w := w) (25 : Fin 50) σ11 pos
  set ρA := setR σ11 25 0
  have hPartA := runs_seq a1 (runs_seq a2 (runs_seq a3 (runs_seq a4 (runs_seq a5
    (runs_seq a6 (runs_seq a7 (runs_seq a8 (runs_seq a9 (runs_seq a10 (runs_seq a11 a12))))))))))
  simp only [List.nil_append] at hPartA
  have h10_24 : σ10 24 = ρ rE + 1 := by simp [σ10, setR_other, h9_24]
  have h11_25 : σ11 25 = ρ rW + 2 := by simp [σ11, σ10, setR_other, h9_25]
  rw [h1lo rNb hNb, h2lo rOut hOut, h3lo rW hW, h4lo rP hP, h5lo rE hE, h7lo rW hW,
      h9_24, h9_25, h10_24, h11_25] at hPartA
  have hAlo : ∀ j : Fin 50, j.val < 12 → ρA j = ρ j := fun j hj => by
    simp only [ρA, σ11, σ10, σ9, σ8,
      setR_ne (by omega : j.val ≠ (25 : Fin 50).val),
      setR_ne (by omega : j.val ≠ (24 : Fin 50).val),
      setR_ne (by omega : j.val ≠ (16 : Fin 50).val)]
    exact h7lo j hj
  have hAz : ZeroFrom 17 ρA := fun j hj => by
    by_cases h25 : j = 25
    · subst h25; simp [ρA, setR_same]
    by_cases h24 : j = 24
    · subst h24; simp [ρA, σ11, setR_other, setR_same]
    have hj25 : j.val ≠ (25 : Fin 50).val := fun e => h25 (Fin.ext e)
    have hj24 : j.val ≠ (24 : Fin 50).val := fun e => h24 (Fin.ext e)
    have hj16 : j.val ≠ (16 : Fin 50).val := by omega
    simp only [ρA, σ11, σ10, σ9, σ8, σ7, σ6, setR_ne hj25, setR_ne hj24, setR_ne hj16]
    exact h5z j hj
  have hA12 : ρA 12 = ρ rTb := by
    simp [ρA, σ11, σ10, σ9, σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, setR_other, setR_same, hz 12 (by decide)]
  have hA13 : ρA 13 = ρ rNb := by
    simp [ρA, σ11, σ10, σ9, σ8, σ7, σ6, σ5, σ4, σ3, σ2, setR_other, setR_same, h1z 13 (by decide), h1lo rNb hNb]
  have hA14 : ρA 14 = ρ rOut := by
    simp [ρA, σ11, σ10, σ9, σ8, σ7, σ6, σ5, σ4, σ3, setR_other, setR_same, h2z 14 (by decide), h2lo rOut hOut]
  have hA15 : ρA 15 = ρ rW := by
    simp [ρA, σ11, σ10, σ9, σ8, σ7, σ6, σ5, σ4, setR_other, setR_same, h3z 15 (by decide), h3lo rW hW]
  have hA16 : ρA 16 = ρ rP + (ρ rE + 1) * (ρ rW + 2) := by
    simp [ρA, σ11, σ10, setR_other, setR_same, h9_16, h9_24, h9_25]
  -- Part B: regs 17..22
  have b1 := stepAdd1 rP 17 ρA hP (by decide) (by decide) (hAz 26 (by decide))
  set τ1 := setR ρA 17 (ρA 17 + ρA rP)
  have hτ1lo : ∀ j : Fin 50, j.val < 12 → τ1 j = ρ j := fun j hj => by
    rw [show τ1 j = ρA j from setR_ne (by omega : j.val ≠ (17 : Fin 50).val)]; exact hAlo j hj
  have hτ1z : ZeroFrom 18 τ1 := fun j hj => by
    rw [show τ1 j = ρA j from setR_ne (by omega : j.val ≠ (17 : Fin 50).val)]; exact hAz j (by omega)
  have b2 := stepAdd1 rP 18 τ1 hP (by decide) (by decide) (hτ1z 26 (by decide))
  set τ2 := setR τ1 18 (τ1 18 + τ1 rP)
  have b3 := stepAdd1 rW 18 τ2 hW (by decide) (by decide) (by simp [τ2, setR_other, hτ1z 26 (by decide)])
  set τ3 := setR τ2 18 (τ2 18 + τ2 rW)
  have b4 := addIncs_spec (w := w) (18 : Fin 50) 2 τ3 pos
  set τ4 := setR τ3 18 (τ3 18 + 2)
  have hτ4lo : ∀ j : Fin 50, j.val < 12 → τ4 j = ρ j := fun j hj => by
    simp only [τ4, τ3, τ2, setR_ne (by omega : j.val ≠ (18 : Fin 50).val)]; exact hτ1lo j hj
  have hτ4z : ZeroFrom 19 τ4 := fun j hj => by
    simp only [τ4, τ3, τ2, setR_ne (by omega : j.val ≠ (18 : Fin 50).val)]; exact hτ1z j (by omega)
  have b5 := stepAdd1 rP 19 τ4 hP (by decide) (by decide) (hτ4z 26 (by decide))
  set τ5 := setR τ4 19 (τ4 19 + τ4 rP)
  have b6 := addCopies_spec (w := w) rW 19 26 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega))
    (fin_ne_of_lt (by decide)) 2 τ5 pos (by simp [τ5, setR_other, hτ4z 26 (by decide)])
  set τ6 := setR τ5 19 (τ5 19 + 2 * τ5 rW)
  have b7 := addIncs_spec (w := w) (19 : Fin 50) 2 τ6 pos
  set τ7 := setR τ6 19 (τ6 19 + 2)
  have hτ7lo : ∀ j : Fin 50, j.val < 12 → τ7 j = ρ j := fun j hj => by
    simp only [τ7, τ6, τ5, setR_ne (by omega : j.val ≠ (19 : Fin 50).val)]; exact hτ4lo j hj
  have hτ7z : ZeroFrom 20 τ7 := fun j hj => by
    simp only [τ7, τ6, τ5, setR_ne (by omega : j.val ≠ (19 : Fin 50).val)]; exact hτ4z j (by omega)
  have b8 := stepAdd1 rP 20 τ7 hP (by decide) (by decide) (hτ7z 26 (by decide))
  set τ8 := setR τ7 20 (τ7 20 + τ7 rP)
  have b9 := stepAdd1 rW 20 τ8 hW (by decide) (by decide) (by simp [τ8, setR_other, hτ7z 26 (by decide)])
  set τ9 := setR τ8 20 (τ8 20 + τ8 rW)
  have b10 : Runs w (.inc 20) τ9 pos (setR τ9 20 (τ9 20 + 1)) pos 1 [] := ⟨1, Nat.le_refl _, Exec.inc 20 τ9 pos⟩
  set τ10 := setR τ9 20 (τ9 20 + 1)
  have hτ10lo : ∀ j : Fin 50, j.val < 12 → τ10 j = ρ j := fun j hj => by
    simp only [τ10, τ9, τ8, setR_ne (by omega : j.val ≠ (20 : Fin 50).val)]; exact hτ7lo j hj
  have hτ10z : ZeroFrom 21 τ10 := fun j hj => by
    simp only [τ10, τ9, τ8, setR_ne (by omega : j.val ≠ (20 : Fin 50).val)]; exact hτ7z j (by omega)
  have b11 := stepAdd1 rP 21 τ10 hP (by decide) (by decide) (hτ10z 26 (by decide))
  set τ11 := setR τ10 21 (τ10 21 + τ10 rP)
  have b12 := addCopies_spec (w := w) rW 21 26 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega))
    (fin_ne_of_lt (by decide)) 2 τ11 pos (by simp [τ11, setR_other, hτ10z 26 (by decide)])
  set τ12 := setR τ11 21 (τ11 21 + 2 * τ11 rW)
  have b13 := addIncs_spec (w := w) (21 : Fin 50) 3 τ12 pos
  set τ13 := setR τ12 21 (τ12 21 + 3)
  have hτ13lo : ∀ j : Fin 50, j.val < 12 → τ13 j = ρ j := fun j hj => by
    simp only [τ13, τ12, τ11, setR_ne (by omega : j.val ≠ (21 : Fin 50).val)]; exact hτ10lo j hj
  have hτ13z : ZeroFrom 22 τ13 := fun j hj => by
    simp only [τ13, τ12, τ11, setR_ne (by omega : j.val ≠ (21 : Fin 50).val)]; exact hτ10z j (by omega)
  have b14 := stepAdd1 rE 22 τ13 hE (by decide) (by decide) (hτ13z 26 (by decide))
  set ρB := setR τ13 22 (τ13 22 + τ13 rE)
  have hPartB := runs_seq b1 (runs_seq b2 (runs_seq b3 (runs_seq b4 (runs_seq b5
    (runs_seq b6 (runs_seq b7 (runs_seq b8 (runs_seq b9 (runs_seq b10
      (runs_seq b11 (runs_seq b12 (runs_seq b13 b14))))))))))))
  simp only [List.nil_append] at hPartB
  have hτ2rW : τ2 rW = ρ rW := by rw [show τ2 rW = τ1 rW from setR_ne (by omega : rW.val ≠ (18 : Fin 50).val)]; exact hτ1lo rW hW
  have hτ5rW : τ5 rW = ρ rW := by rw [show τ5 rW = τ4 rW from setR_ne (by omega : rW.val ≠ (19 : Fin 50).val)]; exact hτ4lo rW hW
  have hτ8rW : τ8 rW = ρ rW := by rw [show τ8 rW = τ7 rW from setR_ne (by omega : rW.val ≠ (20 : Fin 50).val)]; exact hτ7lo rW hW
  have hτ11rW : τ11 rW = ρ rW := by rw [show τ11 rW = τ10 rW from setR_ne (by omega : rW.val ≠ (21 : Fin 50).val)]; exact hτ10lo rW hW
  rw [hAlo rP hP, hτ1lo rP hP, hτ2rW, hτ4lo rP hP, hτ5rW, hτ7lo rP hP, hτ8rW, hτ10lo rP hP, hτ11rW, hτ13lo rE hE] at hPartB
  have hBlo : ∀ j : Fin 50, j.val < 12 → ρB j = ρ j := fun j hj => by
    rw [show ρB j = τ13 j from setR_ne (by omega : j.val ≠ (22 : Fin 50).val)]; exact hτ13lo j hj
  have hBz : ZeroFrom 23 ρB := fun j hj => by
    rw [show ρB j = τ13 j from setR_ne (by omega : j.val ≠ (22 : Fin 50).val)]; exact hτ13z j (by omega)
  have hB_lt17 : ∀ j : Fin 50, j.val < 17 → ρB j = ρA j := fun j hj => by
    simp only [ρB, τ13, τ12, τ11, τ10, τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, τ1,
      setR_ne (by omega : j.val ≠ (22 : Fin 50).val),
      setR_ne (by omega : j.val ≠ (21 : Fin 50).val),
      setR_ne (by omega : j.val ≠ (20 : Fin 50).val),
      setR_ne (by omega : j.val ≠ (19 : Fin 50).val),
      setR_ne (by omega : j.val ≠ (18 : Fin 50).val),
      setR_ne (by omega : j.val ≠ (17 : Fin 50).val)]
  have hB17 : ρB 17 = ρ rP + cpAcc (ρ rW) 0 := by
    have h1 : τ1 17 = ρ rP := by simp [τ1, setR_same, hAz 17 (by decide), hAlo rP hP]
    have h2 : ρB 17 = τ1 17 := by
      simp [ρB, τ13, τ12, τ11, τ10, τ9, τ8, τ7, τ6, τ5, τ4, τ3, τ2, setR_other]
    rw [h2, h1]; simp [cpAcc]
  have hB18 : ρB 18 = ρ rP + cpAcc (ρ rW) 1 := by
    have h1 : τ4 18 = ρ rP + ρ rW + 2 := by
      simp only [τ4, τ3, setR_same, hτ2rW]; simp [τ2, setR_same, hτ1z 18 (by decide), hτ1lo rP hP]
    have h2 : ρB 18 = τ4 18 := by
      simp [ρB, τ13, τ12, τ11, τ10, τ9, τ8, τ7, τ6, τ5, setR_other]
    rw [h2, h1]; simp [cpAcc]; omega
  have hB19 : ρB 19 = ρ rP + cpOvLoc (ρ rW) 1 := by
    have h1 : τ7 19 = ρ rP + 2 * ρ rW + 2 := by
      simp only [τ7, τ6, setR_same, hτ5rW]; simp [τ5, setR_same, hτ4z 19 (by decide), hτ4lo rP hP]
    have h2 : ρB 19 = τ7 19 := by
      simp [ρB, τ13, τ12, τ11, τ10, τ9, τ8, setR_other]
    rw [h2, h1]; simp [cpOvLoc]; omega
  have hB20 : ρB 20 = ρ rP + cpOv (ρ rW) 0 := by
    have h1 : τ10 20 = ρ rP + ρ rW + 1 := by
      simp only [τ10, τ9, setR_same, hτ8rW]; simp [τ8, setR_same, hτ7z 20 (by decide), hτ7lo rP hP]
    have h2 : ρB 20 = τ10 20 := by
      simp [ρB, τ13, τ12, τ11, setR_other]
    rw [h2, h1]; simp [cpOv]; omega
  have hB21 : ρB 21 = ρ rP + cpOv (ρ rW) 1 := by
    have h1 : τ13 21 = ρ rP + 2 * ρ rW + 3 := by
      simp only [τ13, τ12, setR_same, hτ11rW]; simp [τ11, setR_same, hτ10z 21 (by decide), hτ10lo rP hP]
    have h2 : ρB 21 = τ13 21 := by
      simp [ρB, setR_other]
    rw [h2, h1]; simp [cpOv]; omega
  have hB22 : ρB 22 = ρ rE := by
    simp [ρB, setR_same, hτ13z 22 (by decide), hτ13lo rE hE]
  -- Part C: reg 23 = p + cpLeOffGeq W e
  have hB15 : ρB 15 = ρ rW := by rw [hB_lt17 15 (by decide)]; exact hA15
  have hB16 : ρB 16 = ρ rP + (ρ rE + 1) * (ρ rW + 2) := by rw [hB_lt17 16 (by decide)]; exact hA16
  have c1 := addCopies_spec (w := w) (16 : Fin 50) 23 26 (by decide) (by decide) (by decide) 1 ρB pos (hBz 26 (by decide))
  set γ1 := setR ρB 23 (ρB 23 + 1 * ρB 16)
  have c2 := addCopies_spec (w := w) (15 : Fin 50) 23 26 (by decide) (by decide) (by decide) 1 γ1 pos
    (by simp [γ1, setR_other, hBz 26 (by decide)])
  set γ2 := setR γ1 23 (γ1 23 + 1 * γ1 15)
  have c3 : Runs w (.inc 23) γ2 pos (setR γ2 23 (γ2 23 + 1)) pos 1 [] := ⟨1, Nat.le_refl _, Exec.inc 23 γ2 pos⟩
  set γ3 := setR γ2 23 (γ2 23 + 1)
  have c4 := addCopies_spec (w := w) (15 : Fin 50) 24 26 (by decide) (by decide) (by decide) 4 γ3 pos
    (by simp [γ3, γ2, γ1, setR_other, hBz 26 (by decide)])
  set γ4 := setR γ3 24 (γ3 24 + 4 * γ3 15)
  have c5 := addIncs_spec (w := w) (24 : Fin 50) 7 γ4 pos
  set γ5 := setR γ4 24 (γ4 24 + 7)
  have hγ5_15 : γ5 15 = ρ rW := by simp [γ5, γ4, γ3, γ2, γ1, setR_other, hB15]
  have hγ5_24 : γ5 24 = 4 * ρ rW + 7 := by
    simp [γ5, γ4, γ3, γ2, γ1, setR_same, setR_other, hBz 24 (by decide), hB15]
  have hγ5_23 : γ5 23 = ρ rP + (ρ rE + 1) * (ρ rW + 2) + ρ rW + 1 := by
    simp [γ5, γ4, γ3, γ2, γ1, setR_other, setR_same, hBz 23 (by decide), hB16, hB15]
  have c6 := addMul_spec (w := w) (15 : Fin 50) 24 23 26 27
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    γ5 pos (by simp [γ5, γ4, γ3, γ2, γ1, setR_other, hBz 26 (by decide)])
    (by simp [γ5, γ4, γ3, γ2, γ1, setR_other, hBz 27 (by decide)])
  set γ6 := setR γ5 23 (γ5 23 + γ5 15 * γ5 24)
  have c7 := zeroReg_run (w := w) (24 : Fin 50) γ6 pos
  set ρS := setR γ6 24 0
  have hPartC := runs_seq c1 (runs_seq c2 (runs_seq c3 (runs_seq c4 (runs_seq c5 (runs_seq c6 c7)))))
  simp only [List.nil_append] at hPartC
  have hγ1_15 : γ1 15 = ρ rW := by simp [γ1, setR_other, hB15]
  have hγ3_15 : γ3 15 = ρ rW := by simp [γ3, γ2, γ1, setR_other, hB15]
  have hγ6_24 : γ6 24 = 4 * ρ rW + 7 := by simp [γ6, setR_other, hγ5_24]
  rw [hB16, hγ1_15, hγ3_15, hγ5_15, hγ5_24, hγ6_24] at hPartC
  have hAll := runs_seq hPartA (runs_seq hPartB hPartC)
  simp only [List.nil_append] at hAll
  have hS_lt23 : ∀ j : Fin 50, j.val < 23 → ρS j = ρB j := fun j hj => by
    simp only [ρS, γ6, γ5, γ4, γ3, γ2, γ1,
      setR_ne (by omega : j.val ≠ (24 : Fin 50).val),
      setR_ne (by omega : j.val ≠ (23 : Fin 50).val)]
  have hSlo : ∀ j : Fin 50, j.val < 12 → ρS j = ρ j := fun j hj => by
    rw [hS_lt23 j (by omega)]; exact hBlo j hj
  have hSz : ZeroFrom 24 ρS := fun j hj => by
    by_cases h24 : j = 24
    · subst h24; simp [ρS, setR_same]
    have hj24 : j.val ≠ (24 : Fin 50).val := fun e => h24 (Fin.ext e)
    have hj23 : j.val ≠ (23 : Fin 50).val := by omega
    simp only [ρS, γ6, γ5, γ4, γ3, γ2, γ1, setR_ne hj24, setR_ne hj23]
    exact hBz j (by omega)
  have hS23 : ρS 23 = ρ rP + cpLeOffGeq (ρ rW) (ρ rE) := by
    have h1 : ρS 23 = ρ rP + (ρ rE + 1) * (ρ rW + 2) + ρ rW + 1 + ρ rW * (4 * ρ rW + 7) := by
      simp [ρS, γ6, setR_other, setR_same, hγ5_23, hγ5_15, hγ5_24]
    rw [h1]
    simp only [cpLeOffGeq, cpChainSize, cappedMulSize, cmStepSize]
    omega
  refine ⟨ρS, hSz, hSlo,
    by rw [hS_lt23 12 (by decide), hB_lt17 12 (by decide)]; exact hA12,
    by rw [hS_lt23 13 (by decide), hB_lt17 13 (by decide)]; exact hA13,
    by rw [hS_lt23 14 (by decide), hB_lt17 14 (by decide)]; exact hA14,
    by rw [hS_lt23 15 (by decide)]; exact hB15,
    by rw [hS_lt23 16 (by decide)]; exact hB16,
    by rw [hS_lt23 17 (by decide)]; exact hB17,
    by rw [hS_lt23 18 (by decide)]; exact hB18,
    by rw [hS_lt23 19 (by decide)]; exact hB19,
    by rw [hS_lt23 20 (by decide)]; exact hB20,
    by rw [hS_lt23 21 (by decide)]; exact hB21,
    by rw [hS_lt23 22 (by decide)]; exact hB22,
    hS23, runs_mono ?_ hAll⟩
  have hmul1 : (ρ rE + 1) * (16 * (ρ rW + 2) + 25) ≤ (ρ rE + 1) * (16 * ρ rW + 60) :=
    Nat.mul_le_mul_left _ (by omega)
  have hmul2 : ρ rW * (16 * (4 * ρ rW + 7) + 25) ≤ ρ rW * (64 * ρ rW + 140) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

private theorem cpTear49_spec {m : Nat} {w : List OutSym} (ρ ρ0 : Regs 49) (pos : Nat)
    (hz0 : ZeroFrom 12 ρ0) (hz : ZeroFrom 24 ρ)
    (hlo : ∀ j : Fin 50, j.val < 12 → ρ j = ρ0 j)
    (h12 : ρ 12 ≤ m) (h13 : ρ 13 ≤ m) (h14 : ρ 14 ≤ m) (h15 : ρ 15 ≤ m)
    (h16 : ρ 16 ≤ m) (h17 : ρ 17 ≤ m) (h18 : ρ 18 ≤ m) (h19 : ρ 19 ≤ m)
    (h20 : ρ 20 ≤ m) (h21 : ρ 21 ≤ m) (h22 : ρ 22 ≤ m) (h23 : ρ 23 ≤ m) :
    Runs w cpTear49 ρ pos ρ0 pos (72 * m + 30) [] := by
  have t12 := zeroReg_run (w := w) (12 : Fin 50) ρ pos; set σ12 := setR ρ 12 0
  have t13 := zeroReg_run (w := w) (13 : Fin 50) σ12 pos; set σ13 := setR σ12 13 0
  have t14 := zeroReg_run (w := w) (14 : Fin 50) σ13 pos; set σ14 := setR σ13 14 0
  have t15 := zeroReg_run (w := w) (15 : Fin 50) σ14 pos; set σ15 := setR σ14 15 0
  have t16 := zeroReg_run (w := w) (16 : Fin 50) σ15 pos; set σ16 := setR σ15 16 0
  have t17 := zeroReg_run (w := w) (17 : Fin 50) σ16 pos; set σ17 := setR σ16 17 0
  have t18 := zeroReg_run (w := w) (18 : Fin 50) σ17 pos; set σ18 := setR σ17 18 0
  have t19 := zeroReg_run (w := w) (19 : Fin 50) σ18 pos; set σ19 := setR σ18 19 0
  have t20 := zeroReg_run (w := w) (20 : Fin 50) σ19 pos; set σ20 := setR σ19 20 0
  have t21 := zeroReg_run (w := w) (21 : Fin 50) σ20 pos; set σ21 := setR σ20 21 0
  have t22 := zeroReg_run (w := w) (22 : Fin 50) σ21 pos; set σ22 := setR σ21 22 0
  have t23 := zeroReg_run (w := w) (23 : Fin 50) σ22 pos; set σ23 := setR σ22 23 0
  have hSeq := runs_seq t12 (runs_seq t13 (runs_seq t14 (runs_seq t15 (runs_seq t16
    (runs_seq t17 (runs_seq t18 (runs_seq t19 (runs_seq t20 (runs_seq t21 (runs_seq t22 t23))))))))))
  simp only [List.nil_append] at hSeq
  have hEq : σ23 = ρ0 := by
    funext j
    by_cases hj : j.val < 12
    · simp only [σ23, σ22, σ21, σ20, σ19, σ18, σ17, σ16, σ15, σ14, σ13, σ12,
        setR_ne (by omega : j.val ≠ (23 : Fin 50).val), setR_ne (by omega : j.val ≠ (22 : Fin 50).val),
        setR_ne (by omega : j.val ≠ (21 : Fin 50).val), setR_ne (by omega : j.val ≠ (20 : Fin 50).val),
        setR_ne (by omega : j.val ≠ (19 : Fin 50).val), setR_ne (by omega : j.val ≠ (18 : Fin 50).val),
        setR_ne (by omega : j.val ≠ (17 : Fin 50).val), setR_ne (by omega : j.val ≠ (16 : Fin 50).val),
        setR_ne (by omega : j.val ≠ (15 : Fin 50).val), setR_ne (by omega : j.val ≠ (14 : Fin 50).val),
        setR_ne (by omega : j.val ≠ (13 : Fin 50).val), setR_ne (by omega : j.val ≠ (12 : Fin 50).val)]
      exact hlo j hj
    · rw [hz0 j (by omega)]
      by_cases j23 : j = 23; · subst j23; simp [σ23, setR_same]
      by_cases j22 : j = 22; · subst j22; simp [σ23, σ22, setR_other, setR_same]
      by_cases j21 : j = 21; · subst j21; simp [σ23, σ22, σ21, setR_other, setR_same]
      by_cases j20 : j = 20; · subst j20; simp [σ23, σ22, σ21, σ20, setR_other, setR_same]
      by_cases j19 : j = 19; · subst j19; simp [σ23, σ22, σ21, σ20, σ19, setR_other, setR_same]
      by_cases j18 : j = 18; · subst j18; simp [σ23, σ22, σ21, σ20, σ19, σ18, setR_other, setR_same]
      by_cases j17 : j = 17; · subst j17; simp [σ23, σ22, σ21, σ20, σ19, σ18, σ17, setR_other, setR_same]
      by_cases j16 : j = 16; · subst j16; simp [σ23, σ22, σ21, σ20, σ19, σ18, σ17, σ16, setR_other, setR_same]
      by_cases j15 : j = 15; · subst j15; simp [σ23, σ22, σ21, σ20, σ19, σ18, σ17, σ16, σ15, setR_other, setR_same]
      by_cases j14 : j = 14; · subst j14; simp [σ23, σ22, σ21, σ20, σ19, σ18, σ17, σ16, σ15, σ14, setR_other, setR_same]
      by_cases j13 : j = 13; · subst j13; simp [σ23, σ22, σ21, σ20, σ19, σ18, σ17, σ16, σ15, σ14, σ13, setR_other, setR_same]
      by_cases j12 : j = 12; · subst j12; simp [σ23, σ22, σ21, σ20, σ19, σ18, σ17, σ16, σ15, σ14, σ13, σ12, setR_other, setR_same]
      have hj24 : 24 ≤ j.val := by
        have hne : ∀ (a : Fin 50), j ≠ a → j.val ≠ a.val := fun a h e => h (Fin.ext e)
        have := hne 23 j23; have := hne 22 j22; have := hne 21 j21; have := hne 20 j20
        have := hne 19 j19; have := hne 18 j18; have := hne 17 j17; have := hne 16 j16
        have := hne 15 j15; have := hne 14 j14; have := hne 13 j13; have := hne 12 j12
        omega
      simp only [σ23, σ22, σ21, σ20, σ19, σ18, σ17, σ16, σ15, σ14, σ13, σ12,
        setR_ne (by omega : j.val ≠ (23 : Fin 50).val), setR_ne (by omega : j.val ≠ (22 : Fin 50).val),
        setR_ne (by omega : j.val ≠ (21 : Fin 50).val), setR_ne (by omega : j.val ≠ (20 : Fin 50).val),
        setR_ne (by omega : j.val ≠ (19 : Fin 50).val), setR_ne (by omega : j.val ≠ (18 : Fin 50).val),
        setR_ne (by omega : j.val ≠ (17 : Fin 50).val), setR_ne (by omega : j.val ≠ (16 : Fin 50).val),
        setR_ne (by omega : j.val ≠ (15 : Fin 50).val), setR_ne (by omega : j.val ≠ (14 : Fin 50).val),
        setR_ne (by omega : j.val ≠ (13 : Fin 50).val), setR_ne (by omega : j.val ≠ (12 : Fin 50).val)]
      exact hz j hj24
  rw [hEq] at hSeq
  have hr13 : σ12 13 = ρ 13 := by simp [σ12, setR_other]
  have hr14 : σ13 14 = ρ 14 := by simp [σ13, σ12, setR_other]
  have hr15 : σ14 15 = ρ 15 := by simp [σ14, σ13, σ12, setR_other]
  have hr16 : σ15 16 = ρ 16 := by simp [σ15, σ14, σ13, σ12, setR_other]
  have hr17 : σ16 17 = ρ 17 := by simp [σ16, σ15, σ14, σ13, σ12, setR_other]
  have hr18 : σ17 18 = ρ 18 := by simp [σ17, σ16, σ15, σ14, σ13, σ12, setR_other]
  have hr19 : σ18 19 = ρ 19 := by simp [σ18, σ17, σ16, σ15, σ14, σ13, σ12, setR_other]
  have hr20 : σ19 20 = ρ 20 := by simp [σ19, σ18, σ17, σ16, σ15, σ14, σ13, σ12, setR_other]
  have hr21 : σ20 21 = ρ 21 := by simp [σ20, σ19, σ18, σ17, σ16, σ15, σ14, σ13, σ12, setR_other]
  have hr22 : σ21 22 = ρ 22 := by simp [σ21, σ20, σ19, σ18, σ17, σ16, σ15, σ14, σ13, σ12, setR_other]
  have hr23 : σ22 23 = ρ 23 := by simp [σ22, σ21, σ20, σ19, σ18, σ17, σ16, σ15, σ14, σ13, σ12, setR_other]
  rw [hr13, hr14, hr15, hr16, hr17, hr18, hr19, hr20, hr21, hr22, hr23] at hSeq
  exact runs_mono (by omega) hSeq

/-- Advance live cpAcc/cpOv pointers by `W+2` (scratch 24 must be 0). -/
private def cpAdvancePtrs49 : Stmt 49 :=
  .seq (addCopies 15 17 24 1) (.seq (addIncs 17 2)
  (.seq (addCopies 15 18 24 1) (.seq (addIncs 18 2)
  (.seq (addCopies 15 19 24 1) (.seq (addIncs 19 2)
  (.seq (addCopies 15 20 24 1) (.seq (addIncs 20 2)
  (.seq (addCopies 15 21 24 1) (addIncs 21 2)))))))))

private theorem cpAdvancePtrs49_spec {w : List OutSym} (W : Nat) (ρ : Regs 49) (pos : Nat)
    (h15 : ρ 15 = W) (h24 : ρ 24 = 0) :
    Runs w cpAdvancePtrs49 ρ pos
      (setR (setR (setR (setR (setR ρ 17 (ρ 17 + (W + 2)))
        18 (ρ 18 + (W + 2))) 19 (ρ 19 + (W + 2))) 20 (ρ 20 + (W + 2))) 21 (ρ 21 + (W + 2)))
      pos (80 * W + 80) [] := by
  have a1 := addCopies_spec (w := w) (15 : Fin 50) 17 24 (by decide) (by decide) (by decide) 1 ρ pos h24
  set σ1 := setR ρ 17 (ρ 17 + 1 * ρ 15)
  have b1 := addIncs_spec (w := w) (17 : Fin 50) 2 σ1 pos
  set τ1 := setR σ1 17 (σ1 17 + 2)
  have hτ1 : τ1 = setR ρ 17 (ρ 17 + (W + 2)) := by
    funext j; by_cases hj : j = 17
    · subst hj; simp [τ1, σ1, setR_same, h15]; omega
    · simp [τ1, σ1, setR_other _ _ hj]
  rw [hτ1] at b1
  set ρ1 := setR ρ 17 (ρ 17 + (W + 2))
  have a2 := addCopies_spec (w := w) (15 : Fin 50) 18 24 (by decide) (by decide) (by decide) 1 ρ1 pos (by simp [ρ1, setR_other, h24])
  set σ2 := setR ρ1 18 (ρ1 18 + 1 * ρ1 15)
  have b2 := addIncs_spec (w := w) (18 : Fin 50) 2 σ2 pos
  set τ2 := setR σ2 18 (σ2 18 + 2)
  have hτ2 : τ2 = setR ρ1 18 (ρ 18 + (W + 2)) := by
    funext j; by_cases hj : j = 18
    · subst hj; simp [τ2, σ2, ρ1, setR_same, setR_other, h15]; omega
    · simp [τ2, σ2, setR_other _ _ hj]
  rw [hτ2] at b2
  set ρ2 := setR ρ1 18 (ρ 18 + (W + 2))
  have a3 := addCopies_spec (w := w) (15 : Fin 50) 19 24 (by decide) (by decide) (by decide) 1 ρ2 pos (by simp [ρ2, ρ1, setR_other, h24])
  set σ3 := setR ρ2 19 (ρ2 19 + 1 * ρ2 15)
  have b3 := addIncs_spec (w := w) (19 : Fin 50) 2 σ3 pos
  set τ3 := setR σ3 19 (σ3 19 + 2)
  have hτ3 : τ3 = setR ρ2 19 (ρ 19 + (W + 2)) := by
    funext j; by_cases hj : j = 19
    · subst hj; simp [τ3, σ3, ρ2, ρ1, setR_same, setR_other, h15]; omega
    · simp [τ3, σ3, setR_other _ _ hj]
  rw [hτ3] at b3
  set ρ3 := setR ρ2 19 (ρ 19 + (W + 2))
  have a4 := addCopies_spec (w := w) (15 : Fin 50) 20 24 (by decide) (by decide) (by decide) 1 ρ3 pos (by simp [ρ3, ρ2, ρ1, setR_other, h24])
  set σ4 := setR ρ3 20 (ρ3 20 + 1 * ρ3 15)
  have b4 := addIncs_spec (w := w) (20 : Fin 50) 2 σ4 pos
  set τ4 := setR σ4 20 (σ4 20 + 2)
  have hτ4 : τ4 = setR ρ3 20 (ρ 20 + (W + 2)) := by
    funext j; by_cases hj : j = 20
    · subst hj; simp [τ4, σ4, ρ3, ρ2, ρ1, setR_same, setR_other, h15]; omega
    · simp [τ4, σ4, setR_other _ _ hj]
  rw [hτ4] at b4
  set ρ4 := setR ρ3 20 (ρ 20 + (W + 2))
  have a5 := addCopies_spec (w := w) (15 : Fin 50) 21 24 (by decide) (by decide) (by decide) 1 ρ4 pos (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, h24])
  set σ5 := setR ρ4 21 (ρ4 21 + 1 * ρ4 15)
  have b5 := addIncs_spec (w := w) (21 : Fin 50) 2 σ5 pos
  set τ5 := setR σ5 21 (σ5 21 + 2)
  have hτ5 : τ5 = setR ρ4 21 (ρ 21 + (W + 2)) := by
    funext j; by_cases hj : j = 21
    · subst hj; simp [τ5, σ5, ρ4, ρ3, ρ2, ρ1, setR_same, setR_other, h15]; omega
    · simp [τ5, σ5, setR_other _ _ hj]
  rw [hτ5] at b5
  have hseq := runs_seq a1 (runs_seq b1 (runs_seq a2 (runs_seq b2 (runs_seq a3 (runs_seq b3
    (runs_seq a4 (runs_seq b4 (runs_seq a5 b5))))))))
  simp only [List.nil_append] at hseq
  have h15_1 : ρ1 15 = W := by simp [ρ1, setR_other, h15]
  have h15_2 : ρ2 15 = W := by simp [ρ2, ρ1, setR_other, h15]
  have h15_3 : ρ3 15 = W := by simp [ρ3, ρ2, ρ1, setR_other, h15]
  have h15_4 : ρ4 15 = W := by simp [ρ4, ρ3, ρ2, ρ1, setR_other, h15]
  rw [h15, h15_1, h15_2, h15_3, h15_4] at hseq
  exact runs_mono (by omega) hseq

/-- One forward power-chain step: mul + ov-OR + advance pointers. -/
private def cpFwdStep49 : Stmt 49 :=
  .seq (shiftStmt 12 (emitCappedMulCleanAt false 5 0 6 7 3 4))
  (.seq (call25On49 (emitOr2At 8 7 9))
        cpAdvancePtrs49)

private theorem cpFwdStep49_spec {m : Nat} {w : List OutSym}
    (Tb W p e j : Nat) (ρ : Regs 49) (pos : Nat)
    (hz : ZeroFrom 24 ρ)
    (h12 : ρ 12 = Tb) (h15 : ρ 15 = W) (h16 : ρ 16 = p + (e + 1) * (W + 2))
    (h17 : ρ 17 = p + cpAcc W j) (h18 : ρ 18 = p + cpAcc W (j + 1))
    (h19 : ρ 19 = p + cpOvLoc W (j + 1)) (h20 : ρ 20 = p + cpOv W j)
    (h21 : ρ 21 = p + cpOv W (j + 1))
    (hje : j < e) (hWpos : 1 ≤ W) (hTbm : Tb + W ≤ m)
    (hPm : p + cpLeSize W e ≤ m) (hTbP : Out Tb W p (cpLeSize W e)) :
    Runs w cpFwdStep49 ρ pos
      (setR (setR (setR (setR (setR ρ 17 (p + cpAcc W (j + 1)))
        18 (p + cpAcc W (j + 2))) 19 (p + cpOvLoc W (j + 2)))
        20 (p + cpOv W (j + 1))) 21 (p + cpOv W (j + 2)))
      pos (W * (W * (5184 * m + 1500) + 12350 * m + 6380) + 2400 * m + 920)
      (encodeQuantumGates (compile m
        (cappedMulCleanG (p + cpAcc W j) Tb (p + cpAcc W (j + 1)) (p + cpOvLoc W (j + 1)) W
          (p + (e + 1) * (W + 2)) ++
         or2G (p + cpOv W j) (p + cpOvLoc W (j + 1)) (p + cpOv W (j + 1))))) := by
  have hleSz : cpLeSize W e = (e + 1) * (W + 2) + cappedMulSize W + geqSize W + 1 := rfl
  have hmul1 : (j + 1) * (W + 2) ≤ e * (W + 2) := Nat.mul_le_mul_right _ (by omega)
  have hmul2 : (e + 1) * (W + 2) = e * (W + 2) + (W + 2) := Nat.succ_mul e (W + 2)
  have hmul0 : j * (W + 2) ≤ (j + 1) * (W + 2) := Nat.mul_le_mul_right _ (by omega)
  let τ37 : Regs 37 := fun i => ρ (shiftReg 12 37 i)
  have hτ37z : ZeroFrom 12 τ37 := fun i hi => hz (shiftReg 12 37 i) (by simp [shiftReg]; omega)
  have hτ37_5 : τ37 5 = p + cpAcc W j := h17
  have hτ37_0 : τ37 0 = Tb := h12
  have hτ37_6 : τ37 6 = p + cpAcc W (j + 1) := h18
  have hτ37_7 : τ37 7 = p + cpOvLoc W (j + 1) := h19
  have hτ37_3 : τ37 3 = W := h15
  have hτ37_4 : τ37 4 = p + (e + 1) * (W + 2) := h16
  have s1_37 := emitCappedMulCleanAt_spec (m := m) (w := w) false 5 0 6 7 3 4
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    τ37 pos hτ37z
    (by rw [hτ37_3]; exact hWpos)
    (by rw [hτ37_5, hτ37_3]; unfold cpAcc; omega)
    (by rw [hτ37_0, hτ37_3]; exact hTbm)
    (by rw [hτ37_6, hτ37_3]; unfold cpAcc; omega)
    (by rw [hτ37_7]; unfold cpOvLoc; omega)
    (by rw [hτ37_4, hτ37_3]; omega)
    (by rw [hτ37_5, hτ37_3, hτ37_4]; left; unfold cpAcc; omega)
    (by rw [hτ37_0, hτ37_3, hτ37_4]; unfold Out at hTbP ⊢
        rcases hTbP with h | h
        · left; omega
        · right; omega)
    (by rw [hτ37_6, hτ37_3, hτ37_4]; left; unfold cpAcc; omega)
    (by rw [hτ37_7, hτ37_4]; left; unfold cpOvLoc; omega)
  simp only [hτ37_5, hτ37_0, hτ37_6, hτ37_7, hτ37_3, hτ37_4, Bool.false_eq_true, ↓reduceIte] at s1_37
  have s1 := runs_shiftStmt_self s1_37 ρ (fun _ => rfl)
  let σ25 : Regs 25 := fun i => ρ (shiftReg 12 37 (liftReg (by decide : 25 ≤ 37) i))
  have hσ25z : ZeroFrom 14 σ25 := fun i hi => hz _ (by simp [shiftReg, liftReg]; omega)
  have hσ25_8 : σ25 8 = p + cpOv W j := h20
  have hσ25_7 : σ25 7 = p + cpOvLoc W (j + 1) := h19
  have hσ25_9 : σ25 9 = p + cpOv W (j + 1) := h21
  have s2_25 := emitOr2At_spec (m := m) (w := w) 8 7 9
    (by decide) (by decide) (by decide) σ25 pos hσ25z
    (by rw [hσ25_8]; unfold cpOv; omega)
    (by rw [hσ25_7]; unfold cpOvLoc; omega)
    (by rw [hσ25_9]; unfold cpOv; omega)
    (by rw [hσ25_8, hσ25_9]; unfold cpOv; rw [Nat.succ_mul]; omega)
    (by rw [hσ25_7, hσ25_9]; unfold cpOvLoc cpOv; omega)
  simp only [hσ25_8, hσ25_7, hσ25_9] at s2_25
  have s2 := runs_call25On49 s2_25 ρ (fun _ => rfl)
  have s3 := cpAdvancePtrs49_spec (w := w) W ρ pos h15 (hz 24 (by decide))
  have hEq : setR (setR (setR (setR (setR ρ 17 (ρ 17 + (W + 2)))
        18 (ρ 18 + (W + 2))) 19 (ρ 19 + (W + 2))) 20 (ρ 20 + (W + 2))) 21 (ρ 21 + (W + 2)) =
      setR (setR (setR (setR (setR ρ 17 (p + cpAcc W (j + 1)))
        18 (p + cpAcc W (j + 2))) 19 (p + cpOvLoc W (j + 2)))
        20 (p + cpOv W (j + 1))) 21 (p + cpOv W (j + 2)) := by
    rw [h17, h18, h19, h20, h21]
    have hsm1 : (j + 1) * (W + 2) = j * (W + 2) + (W + 2) := Nat.succ_mul j (W + 2)
    have hsm2 : (j + 2) * (W + 2) = (j + 1) * (W + 2) + (W + 2) := Nat.succ_mul (j + 1) (W + 2)
    have c1 : p + cpAcc W j + (W + 2) = p + cpAcc W (j + 1) := by unfold cpAcc; omega
    have c2 : p + cpAcc W (j + 1) + (W + 2) = p + cpAcc W (j + 2) := by unfold cpAcc; omega
    have c3 : p + cpOvLoc W (j + 1) + (W + 2) = p + cpOvLoc W (j + 2) := by unfold cpOvLoc; omega
    have c4 : p + cpOv W j + (W + 2) = p + cpOv W (j + 1) := by unfold cpOv; omega
    have c5 : p + cpOv W (j + 1) + (W + 2) = p + cpOv W (j + 2) := by unfold cpOv; omega
    rw [c1, c2, c3, c4, c5]
  rw [hEq] at s3
  have hseq := runs_seq s1 (runs_seq s2 s3)
  simp only [List.append_nil, ← encodeQuantumGates_compile_append] at hseq
  have hcost : (W * (W * (5184 * m + 1500) + 12350 * m + 6300) + 1200 * m + 500) +
      ((1200 * m + 340) + (80 * W + 80)) ≤
      W * (W * (5184 * m + 1500) + 12350 * m + 6380) + 2400 * m + 920 := by
    have hW : W * (W * (5184 * m + 1500) + 12350 * m + 6300) + 80 * W =
        W * (W * (5184 * m + 1500) + 12350 * m + 6380) := by
      rw [Nat.mul_comm 80 W, ← Nat.mul_add]
    omega
  exact runs_mono hcost hseq

private def cpStepsG (Tb W p pMul : Nat) (j : Nat) : Nat → List AG
  | 0 => []
  | k + 1 =>
      (cappedMulCleanG (p + cpAcc W j) Tb (p + cpAcc W (j + 1)) (p + cpOvLoc W (j + 1)) W pMul ++
       or2G (p + cpOv W j) (p + cpOvLoc W (j + 1)) (p + cpOv W (j + 1))) ++
      cpStepsG Tb W p pMul (j + 1) k

private theorem cpLoopG_append_cpStepsG (Tb W p pMul : Nat) :
    ∀ k j, cpLoopG Tb W p pMul j ++ cpStepsG Tb W p pMul j k = cpLoopG Tb W p pMul (j + k)
  | 0, j => by simp [cpStepsG]
  | k + 1, j => by
    unfold cpStepsG
    rw [← List.append_assoc, ← List.append_assoc]
    have h1 : cpLoopG Tb W p pMul j ++
        cappedMulCleanG (p + cpAcc W j) Tb (p + cpAcc W (j + 1)) (p + cpOvLoc W (j + 1)) W pMul ++
        or2G (p + cpOv W j) (p + cpOvLoc W (j + 1)) (p + cpOv W (j + 1)) =
        cpLoopG Tb W p pMul (j + 1) := rfl
    rw [h1, cpLoopG_append_cpStepsG Tb W p pMul k (j + 1)]
    congr 1; omega

private theorem cpFwdWhile49_spec {m : Nat} {w : List OutSym}
    (Tb W p e : Nat) : ∀ (k j : Nat) (ρ : Regs 49) (pos : Nat),
    j + k = e →
    ZeroFrom 24 ρ →
    ρ 12 = Tb → ρ 15 = W → ρ 16 = p + (e + 1) * (W + 2) →
    ρ 17 = p + cpAcc W j → ρ 18 = p + cpAcc W (j + 1) →
    ρ 19 = p + cpOvLoc W (j + 1) → ρ 20 = p + cpOv W j →
    ρ 21 = p + cpOv W (j + 1) → ρ 22 = k →
    1 ≤ W → Tb + W ≤ m → p + cpLeSize W e ≤ m → Out Tb W p (cpLeSize W e) →
    Runs w (.whileNZ 22 (.seq cpFwdStep49 (.dec 22))) ρ pos
      (setR (setR (setR (setR (setR (setR ρ 17 (p + cpAcc W e))
        18 (p + cpAcc W (e + 1))) 19 (p + cpOvLoc W (e + 1)))
        20 (p + cpOv W e)) 21 (p + cpOv W (e + 1))) 22 0)
      pos (k * (W * (W * (5184 * m + 1500) + 12350 * m + 6380) + 2400 * m + 930) + 2)
      (encodeQuantumGates (compile m (cpStepsG Tb W p (p + (e + 1) * (W + 2)) j k)))
  | 0, j, ρ, pos, hjke, _, _, _, _, h17, h18, h19, h20, h21, h22, _, _, _, _ => by
    have hje : j = e := by omega
    subst hje
    have hEq : setR (setR (setR (setR (setR (setR ρ 17 (p + cpAcc W j))
        18 (p + cpAcc W (j + 1))) 19 (p + cpOvLoc W (j + 1)))
        20 (p + cpOv W j)) 21 (p + cpOv W (j + 1))) 22 0 = ρ := by
      funext r
      by_cases h : r = 22; · subst h; simp [setR_same, h22]
      rw [setR_other _ _ h]
      by_cases h : r = 21; · subst h; simp [setR_same, h21]
      rw [setR_other _ _ h]
      by_cases h : r = 20; · subst h; simp [setR_same, h20]
      rw [setR_other _ _ h]
      by_cases h : r = 19; · subst h; simp [setR_same, h19]
      rw [setR_other _ _ h]
      by_cases h : r = 18; · subst h; simp [setR_same, h18]
      rw [setR_other _ _ h]
      by_cases h : r = 17; · subst h; simp [setR_same, h17]
      rw [setR_other _ _ h]
    rw [hEq]
    have hnil : encodeQuantumGates (compile m (cpStepsG Tb W p (p + (j + 1) * (W + 2)) j 0)) = [] := rfl
    rw [hnil, Nat.zero_mul, Nat.zero_add]
    exact ⟨2, Nat.le_refl _, Exec.whileZ h22⟩
  | k + 1, j, ρ, pos, hjke, hz, h12, h15, h16, h17, h18, h19, h20, h21, h22, hWpos, hTbm, hPm, hTbP => by
    have s1 := cpFwdStep49_spec (m := m) (w := w) Tb W p e j ρ pos hz h12 h15 h16 h17 h18 h19 h20 h21
      (by omega) hWpos hTbm hPm hTbP
    set ρ1 := setR (setR (setR (setR (setR ρ 17 (p + cpAcc W (j + 1)))
      18 (p + cpAcc W (j + 2))) 19 (p + cpOvLoc W (j + 2)))
      20 (p + cpOv W (j + 1))) 21 (p + cpOv W (j + 2))
    have s2 : Runs w (.dec 22) ρ1 pos (setR ρ1 22 (ρ1 22 - 1)) pos 2 [] :=
      ⟨2, Nat.le_refl _, Exec.dec 22 ρ1 pos⟩
    have hbody := runs_seq s1 s2
    simp only [List.append_nil] at hbody
    set ρ2 := setR ρ1 22 (ρ1 22 - 1)
    have h2z : ZeroFrom 24 ρ2 := fun r hr => by
      simp only [ρ2, ρ1,
        setR_ne (by omega : r.val ≠ (22 : Fin 50).val),
        setR_ne (by omega : r.val ≠ (21 : Fin 50).val),
        setR_ne (by omega : r.val ≠ (20 : Fin 50).val),
        setR_ne (by omega : r.val ≠ (19 : Fin 50).val),
        setR_ne (by omega : r.val ≠ (18 : Fin 50).val),
        setR_ne (by omega : r.val ≠ (17 : Fin 50).val)]
      exact hz r hr
    have hrec := cpFwdWhile49_spec (m := m) (w := w) Tb W p e k (j + 1) ρ2 pos (by omega) h2z
      (by simp [ρ2, ρ1, setR_other, h12])
      (by simp [ρ2, ρ1, setR_other, h15])
      (by simp [ρ2, ρ1, setR_other, h16])
      (by simp [ρ2, ρ1, setR_other, setR_same])
      (by simp [ρ2, ρ1, setR_other, setR_same])
      (by simp [ρ2, ρ1, setR_other, setR_same])
      (by simp [ρ2, ρ1, setR_other, setR_same])
      (by simp [ρ2, ρ1, setR_other, setR_same])
      (by simp [ρ2, ρ1, setR_other, setR_same, h22])
      hWpos hTbm hPm hTbP
    have hfin : setR (setR (setR (setR (setR (setR ρ2 17 (p + cpAcc W e))
        18 (p + cpAcc W (e + 1))) 19 (p + cpOvLoc W (e + 1)))
        20 (p + cpOv W e)) 21 (p + cpOv W (e + 1))) 22 0 =
      setR (setR (setR (setR (setR (setR ρ 17 (p + cpAcc W e))
        18 (p + cpAcc W (e + 1))) 19 (p + cpOvLoc W (e + 1)))
        20 (p + cpOv W e)) 21 (p + cpOv W (e + 1))) 22 0 := by
      funext r
      by_cases h : r = 22; · subst h; simp [setR_same]
      rw [setR_other _ _ h, setR_other _ _ h]
      by_cases h : r = 21; · subst h; simp [setR_same]
      rw [setR_other _ _ h, setR_other _ _ h]
      by_cases h : r = 20; · subst h; simp [setR_same]
      rw [setR_other _ _ h, setR_other _ _ h]
      by_cases h : r = 19; · subst h; simp [setR_same]
      rw [setR_other _ _ h, setR_other _ _ h]
      by_cases h : r = 18; · subst h; simp [setR_same]
      rw [setR_other _ _ h, setR_other _ _ h]
      by_cases h : r = 17; · subst h; simp [setR_same]
      rw [setR_other _ _ h, setR_other _ _ h]
      simp [ρ2, ρ1, setR_other, *]
    rw [hfin] at hrec
    rcases hbody with ⟨c1, hc1, e1⟩
    rcases hrec with ⟨c2, hc2, e2⟩
    have hout : encodeQuantumGates (compile m
        (cappedMulCleanG (p + cpAcc W j) Tb (p + cpAcc W (j + 1)) (p + cpOvLoc W (j + 1)) W
          (p + (e + 1) * (W + 2)) ++
         or2G (p + cpOv W j) (p + cpOvLoc W (j + 1)) (p + cpOv W (j + 1)))) ++
      encodeQuantumGates (compile m (cpStepsG Tb W p (p + (e + 1) * (W + 2)) (j + 1) k)) =
      encodeQuantumGates (compile m (cpStepsG Tb W p (p + (e + 1) * (W + 2)) j (k + 1))) := by
      rw [← encodeQuantumGates_compile_append]; rfl
    rw [← hout]
    refine ⟨c1 + c2 + 4, ?_, Exec.whileS (by omega) e1 e2⟩
    rw [Nat.add_mul, Nat.one_mul]; omega

/-- Forward `cpLoopG` emitter: seed `.x p`, then while e≠0 do step and dec e. -/
private def cpFwdLoop49 : Stmt 49 :=
  .seq (call25On49 (emitXOff 5 0))
  (.whileNZ 22 (.seq cpFwdStep49 (.dec 22)))

private theorem cpFwdLoop49_spec {m : Nat} {w : List OutSym}
    (Tb W p e : Nat) (ρ : Regs 49) (pos : Nat)
    (hz : ZeroFrom 24 ρ)
    (h12 : ρ 12 = Tb) (h15 : ρ 15 = W) (h16 : ρ 16 = p + (e + 1) * (W + 2))
    (h17 : ρ 17 = p + cpAcc W 0) (h18 : ρ 18 = p + cpAcc W 1)
    (h19 : ρ 19 = p + cpOvLoc W 1) (h20 : ρ 20 = p + cpOv W 0)
    (h21 : ρ 21 = p + cpOv W 1) (h22 : ρ 22 = e)
    (hWpos : 1 ≤ W) (hTbm : Tb + W ≤ m) (hPm : p + cpLeSize W e ≤ m)
    (hTbP : Out Tb W p (cpLeSize W e)) :
    Runs w cpFwdLoop49 ρ pos
      (setR (setR (setR (setR (setR (setR ρ 17 (p + cpAcc W e))
        18 (p + cpAcc W (e + 1))) 19 (p + cpOvLoc W (e + 1)))
        20 (p + cpOv W e)) 21 (p + cpOv W (e + 1))) 22 0)
      pos (e * (W * (W * (5184 * m + 1500) + 12350 * m + 6380) + 2400 * m + 930) + 162 * m + 52)
      (encodeQuantumGates (compile m (cpLoopG Tb W p (p + (e + 1) * (W + 2)) e))) := by
  have hleSz : cpLeSize W e = (e + 1) * (W + 2) + cappedMulSize W + geqSize W + 1 := rfl
  let σ25 : Regs 25 := fun i => ρ (shiftReg 12 37 (liftReg (by decide : 25 ≤ 37) i))
  have hσ25z : ZeroFrom 14 σ25 := fun i hi => hz _ (by simp [shiftReg, liftReg]; omega)
  have hσ25_5 : σ25 5 = p := by
    change ρ 17 = p; rw [h17]; simp [cpAcc]
  have s1_25 := emitXOff_spec (m := m) (w := w) 5 (by decide) 0 σ25 pos hσ25z (by rw [hσ25_5]; omega)
  simp only [hσ25_5, Nat.add_zero] at s1_25
  have s1 := runs_call25On49 s1_25 ρ (fun _ => rfl)
  have s2 := cpFwdWhile49_spec (m := m) (w := w) Tb W p e e 0 ρ pos (by omega) hz
    h12 h15 h16 h17 h18 h19 h20 h21 h22 hWpos hTbm hPm hTbP
  have hseq := runs_seq s1 s2
  rw [← encodeQuantumGates_compile_append] at hseq
  have hout : [AG.x p] ++ cpStepsG Tb W p (p + (e + 1) * (W + 2)) 0 e =
      cpLoopG Tb W p (p + (e + 1) * (W + 2)) e := by
    have h := cpLoopG_append_cpStepsG Tb W p (p + (e + 1) * (W + 2)) e 0
    simpa [cpLoopG] using h
  rw [hout] at hseq
  exact runs_mono (by omega) hseq

/-- Retreat live cpAcc/cpOv pointers by `W+2` (scratch 24 must be 0). -/
private def cpRetreatPtrs49 : Stmt 49 :=
  .seq (subIncs 21 2) (.seq (subCopies 15 21 24 1)
  (.seq (subIncs 20 2) (.seq (subCopies 15 20 24 1)
  (.seq (subIncs 19 2) (.seq (subCopies 15 19 24 1)
  (.seq (subIncs 18 2) (.seq (subCopies 15 18 24 1)
  (.seq (subIncs 17 2) (subCopies 15 17 24 1)))))))))

private theorem cpRetreatPtrs49_spec {w : List OutSym} (W : Nat) (ρ : Regs 49) (pos : Nat)
    (h15 : ρ 15 = W) (h24 : ρ 24 = 0) :
    Runs w cpRetreatPtrs49 ρ pos
      (setR (setR (setR (setR (setR ρ 21 (ρ 21 - (W + 2)))
        20 (ρ 20 - (W + 2))) 19 (ρ 19 - (W + 2))) 18 (ρ 18 - (W + 2))) 17 (ρ 17 - (W + 2)))
      pos (80 * W + 40) [] := by
  have a1 := subIncs_spec (w := w) (21 : Fin 50) 2 ρ pos
  set σ1 := setR ρ 21 (ρ 21 - 2)
  have b1 := subCopies_spec (w := w) (15 : Fin 50) 21 24 (by decide) (by decide) (by decide) 1 σ1 pos (by simp [σ1, setR_other, h24])
  set τ1 := setR σ1 21 (σ1 21 - 1 * σ1 15)
  have hτ1 : τ1 = setR ρ 21 (ρ 21 - (W + 2)) := by
    funext j; by_cases hj : j = 21
    · subst hj; simp [τ1, σ1, setR_same, setR_other, h15]; omega
    · simp [τ1, σ1, setR_other _ _ hj]
  rw [hτ1] at b1
  set ρ1 := setR ρ 21 (ρ 21 - (W + 2))
  have a2 := subIncs_spec (w := w) (20 : Fin 50) 2 ρ1 pos
  set σ2 := setR ρ1 20 (ρ1 20 - 2)
  have b2 := subCopies_spec (w := w) (15 : Fin 50) 20 24 (by decide) (by decide) (by decide) 1 σ2 pos (by simp [σ2, ρ1, setR_other, h24])
  set τ2 := setR σ2 20 (σ2 20 - 1 * σ2 15)
  have hτ2 : τ2 = setR ρ1 20 (ρ 20 - (W + 2)) := by
    funext j; by_cases hj : j = 20
    · subst hj; simp [τ2, σ2, ρ1, setR_same, setR_other, h15]; omega
    · simp [τ2, σ2, setR_other _ _ hj]
  rw [hτ2] at b2
  set ρ2 := setR ρ1 20 (ρ 20 - (W + 2))
  have a3 := subIncs_spec (w := w) (19 : Fin 50) 2 ρ2 pos
  set σ3 := setR ρ2 19 (ρ2 19 - 2)
  have b3 := subCopies_spec (w := w) (15 : Fin 50) 19 24 (by decide) (by decide) (by decide) 1 σ3 pos (by simp [σ3, ρ2, ρ1, setR_other, h24])
  set τ3 := setR σ3 19 (σ3 19 - 1 * σ3 15)
  have hτ3 : τ3 = setR ρ2 19 (ρ 19 - (W + 2)) := by
    funext j; by_cases hj : j = 19
    · subst hj; simp [τ3, σ3, ρ2, ρ1, setR_same, setR_other, h15]; omega
    · simp [τ3, σ3, setR_other _ _ hj]
  rw [hτ3] at b3
  set ρ3 := setR ρ2 19 (ρ 19 - (W + 2))
  have a4 := subIncs_spec (w := w) (18 : Fin 50) 2 ρ3 pos
  set σ4 := setR ρ3 18 (ρ3 18 - 2)
  have b4 := subCopies_spec (w := w) (15 : Fin 50) 18 24 (by decide) (by decide) (by decide) 1 σ4 pos (by simp [σ4, ρ3, ρ2, ρ1, setR_other, h24])
  set τ4 := setR σ4 18 (σ4 18 - 1 * σ4 15)
  have hτ4 : τ4 = setR ρ3 18 (ρ 18 - (W + 2)) := by
    funext j; by_cases hj : j = 18
    · subst hj; simp [τ4, σ4, ρ3, ρ2, ρ1, setR_same, setR_other, h15]; omega
    · simp [τ4, σ4, setR_other _ _ hj]
  rw [hτ4] at b4
  set ρ4 := setR ρ3 18 (ρ 18 - (W + 2))
  have a5 := subIncs_spec (w := w) (17 : Fin 50) 2 ρ4 pos
  set σ5 := setR ρ4 17 (ρ4 17 - 2)
  have b5 := subCopies_spec (w := w) (15 : Fin 50) 17 24 (by decide) (by decide) (by decide) 1 σ5 pos (by simp [σ5, ρ4, ρ3, ρ2, ρ1, setR_other, h24])
  set τ5 := setR σ5 17 (σ5 17 - 1 * σ5 15)
  have hτ5 : τ5 = setR ρ4 17 (ρ 17 - (W + 2)) := by
    funext j; by_cases hj : j = 17
    · subst hj; simp [τ5, σ5, ρ4, ρ3, ρ2, ρ1, setR_same, setR_other, h15]; omega
    · simp [τ5, σ5, setR_other _ _ hj]
  rw [hτ5] at b5
  have hseq := runs_seq a1 (runs_seq b1 (runs_seq a2 (runs_seq b2 (runs_seq a3 (runs_seq b3
    (runs_seq a4 (runs_seq b4 (runs_seq a5 b5))))))))
  simp only [List.nil_append] at hseq
  have h15_1 : σ1 15 = W := by simp [σ1, setR_other, h15]
  have h15_2 : σ2 15 = W := by simp [σ2, ρ1, setR_other, h15]
  have h15_3 : σ3 15 = W := by simp [σ3, ρ2, ρ1, setR_other, h15]
  have h15_4 : σ4 15 = W := by simp [σ4, ρ3, ρ2, ρ1, setR_other, h15]
  have h15_5 : σ5 15 = W := by simp [σ5, ρ4, ρ3, ρ2, ρ1, setR_other, h15]
  rw [h15_1, h15_2, h15_3, h15_4, h15_5] at hseq
  exact runs_mono (by omega) hseq

/-- One reverse power-chain step: retreat pointers + ov-OR rev + mul rev. -/
private def cpRevStep49 : Stmt 49 :=
  .seq cpRetreatPtrs49
  (.seq (call25On49 (emitOr2RevAt 8 7 9))
        (shiftStmt 12 (emitCappedMulCleanAt true 5 0 6 7 3 4)))

private theorem cpRevStep49_spec {m : Nat} {w : List OutSym}
    (Tb W p e k : Nat) (ρ : Regs 49) (pos : Nat)
    (hz : ZeroFrom 24 ρ)
    (h12 : ρ 12 = Tb) (h15 : ρ 15 = W) (h16 : ρ 16 = p + (e + 1) * (W + 2))
    (h17 : ρ 17 = p + cpAcc W (k + 1)) (h18 : ρ 18 = p + cpAcc W (k + 2))
    (h19 : ρ 19 = p + cpOvLoc W (k + 2)) (h20 : ρ 20 = p + cpOv W (k + 1))
    (h21 : ρ 21 = p + cpOv W (k + 2))
    (hke : k < e) (hWpos : 1 ≤ W) (hTbm : Tb + W ≤ m)
    (hPm : p + cpLeSize W e ≤ m) (hTbP : Out Tb W p (cpLeSize W e)) :
    Runs w cpRevStep49 ρ pos
      (setR (setR (setR (setR (setR ρ 21 (p + cpOv W (k + 1)))
        20 (p + cpOv W k)) 19 (p + cpOvLoc W (k + 1)))
        18 (p + cpAcc W (k + 1))) 17 (p + cpAcc W k))
      pos (W * (W * (5184 * m + 1500) + 12350 * m + 6380) + 2400 * m + 880)
      (encodeQuantumGates (compile m
        ((or2G (p + cpOv W k) (p + cpOvLoc W (k + 1)) (p + cpOv W (k + 1))).reverse ++
         (cappedMulCleanG (p + cpAcc W k) Tb (p + cpAcc W (k + 1)) (p + cpOvLoc W (k + 1)) W
          (p + (e + 1) * (W + 2))).reverse))) := by
  have hleSz : cpLeSize W e = (e + 1) * (W + 2) + cappedMulSize W + geqSize W + 1 := rfl
  have hmul1 : (k + 1) * (W + 2) ≤ e * (W + 2) := Nat.mul_le_mul_right _ (by omega)
  have hmul2 : (e + 1) * (W + 2) = e * (W + 2) + (W + 2) := Nat.succ_mul e (W + 2)
  have hmul0 : k * (W + 2) ≤ (k + 1) * (W + 2) := Nat.mul_le_mul_right _ (by omega)
  have s1 := cpRetreatPtrs49_spec (w := w) W ρ pos h15 (hz 24 (by decide))
  have hEq : setR (setR (setR (setR (setR ρ 21 (ρ 21 - (W + 2)))
        20 (ρ 20 - (W + 2))) 19 (ρ 19 - (W + 2))) 18 (ρ 18 - (W + 2))) 17 (ρ 17 - (W + 2)) =
      setR (setR (setR (setR (setR ρ 21 (p + cpOv W (k + 1)))
        20 (p + cpOv W k)) 19 (p + cpOvLoc W (k + 1)))
        18 (p + cpAcc W (k + 1))) 17 (p + cpAcc W k) := by
    rw [h17, h18, h19, h20, h21]
    have hsm1 : (k + 1) * (W + 2) = k * (W + 2) + (W + 2) := Nat.succ_mul k (W + 2)
    have hsm2 : (k + 2) * (W + 2) = (k + 1) * (W + 2) + (W + 2) := Nat.succ_mul (k + 1) (W + 2)
    have c1 : p + cpAcc W (k + 1) - (W + 2) = p + cpAcc W k := by unfold cpAcc; omega
    have c2 : p + cpAcc W (k + 2) - (W + 2) = p + cpAcc W (k + 1) := by unfold cpAcc; omega
    have c3 : p + cpOvLoc W (k + 2) - (W + 2) = p + cpOvLoc W (k + 1) := by unfold cpOvLoc; omega
    have c4 : p + cpOv W (k + 1) - (W + 2) = p + cpOv W k := by unfold cpOv; omega
    have c5 : p + cpOv W (k + 2) - (W + 2) = p + cpOv W (k + 1) := by unfold cpOv; omega
    rw [c1, c2, c3, c4, c5]
  rw [hEq] at s1
  set ρ1 := setR (setR (setR (setR (setR ρ 21 (p + cpOv W (k + 1)))
    20 (p + cpOv W k)) 19 (p + cpOvLoc W (k + 1)))
    18 (p + cpAcc W (k + 1))) 17 (p + cpAcc W k)
  have h1z : ZeroFrom 24 ρ1 := fun r hr => by
    simp only [ρ1,
      setR_ne (by omega : r.val ≠ (17 : Fin 50).val),
      setR_ne (by omega : r.val ≠ (18 : Fin 50).val),
      setR_ne (by omega : r.val ≠ (19 : Fin 50).val),
      setR_ne (by omega : r.val ≠ (20 : Fin 50).val),
      setR_ne (by omega : r.val ≠ (21 : Fin 50).val)]
    exact hz r hr
  let σ25 : Regs 25 := fun i => ρ1 (shiftReg 12 37 (liftReg (by decide : 25 ≤ 37) i))
  have hσ25z : ZeroFrom 14 σ25 := fun i hi => h1z _ (by simp [shiftReg, liftReg]; omega)
  have hσ25_8 : σ25 8 = p + cpOv W k := by change ρ1 20 = _; simp [ρ1, setR_other, setR_same]
  have hσ25_7 : σ25 7 = p + cpOvLoc W (k + 1) := by change ρ1 19 = _; simp [ρ1, setR_other, setR_same]
  have hσ25_9 : σ25 9 = p + cpOv W (k + 1) := by change ρ1 21 = _; simp [ρ1, setR_other, setR_same]
  have s2_25 := emitOr2RevAt_spec (m := m) (w := w) 8 7 9
    (by decide) (by decide) (by decide) σ25 pos hσ25z
    (by rw [hσ25_8]; unfold cpOv; omega)
    (by rw [hσ25_7]; unfold cpOvLoc; omega)
    (by rw [hσ25_9]; unfold cpOv; omega)
    (by rw [hσ25_8, hσ25_9]; unfold cpOv; rw [Nat.succ_mul]; omega)
    (by rw [hσ25_7, hσ25_9]; unfold cpOvLoc cpOv; omega)
  simp only [hσ25_8, hσ25_7, hσ25_9] at s2_25
  have s2 := runs_call25On49 s2_25 ρ1 (fun _ => rfl)
  let τ37 : Regs 37 := fun i => ρ1 (shiftReg 12 37 i)
  have hτ37z : ZeroFrom 12 τ37 := fun i hi => h1z (shiftReg 12 37 i) (by simp [shiftReg]; omega)
  have hτ37_5 : τ37 5 = p + cpAcc W k := by change ρ1 17 = _; simp [ρ1, setR_same]
  have hτ37_0 : τ37 0 = Tb := by change ρ1 12 = _; simp [ρ1, setR_other, h12]
  have hτ37_6 : τ37 6 = p + cpAcc W (k + 1) := by change ρ1 18 = _; simp [ρ1, setR_other, setR_same]
  have hτ37_7 : τ37 7 = p + cpOvLoc W (k + 1) := by change ρ1 19 = _; simp [ρ1, setR_other, setR_same]
  have hτ37_3 : τ37 3 = W := by change ρ1 15 = _; simp [ρ1, setR_other, h15]
  have hτ37_4 : τ37 4 = p + (e + 1) * (W + 2) := by change ρ1 16 = _; simp [ρ1, setR_other, h16]
  have s3_37 := emitCappedMulCleanAt_spec (m := m) (w := w) true 5 0 6 7 3 4
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    τ37 pos hτ37z
    (by rw [hτ37_3]; exact hWpos)
    (by rw [hτ37_5, hτ37_3]; unfold cpAcc; omega)
    (by rw [hτ37_0, hτ37_3]; exact hTbm)
    (by rw [hτ37_6, hτ37_3]; unfold cpAcc; omega)
    (by rw [hτ37_7]; unfold cpOvLoc; omega)
    (by rw [hτ37_4, hτ37_3]; omega)
    (by rw [hτ37_5, hτ37_3, hτ37_4]; left; unfold cpAcc; omega)
    (by rw [hτ37_0, hτ37_3, hτ37_4]; unfold Out at hTbP ⊢
        rcases hTbP with h | h
        · left; omega
        · right; omega)
    (by rw [hτ37_6, hτ37_3, hτ37_4]; left; unfold cpAcc; omega)
    (by rw [hτ37_7, hτ37_4]; left; unfold cpOvLoc; omega)
  simp only [hτ37_5, hτ37_0, hτ37_6, hτ37_7, hτ37_3, hτ37_4, ↓reduceIte] at s3_37
  have s3 := runs_shiftStmt_self s3_37 ρ1 (fun _ => rfl)
  have hseq := runs_seq s1 (runs_seq s2 s3)
  simp only [List.nil_append, ← encodeQuantumGates_compile_append] at hseq
  have hcost : (80 * W + 40) + ((1200 * m + 340) +
      (W * (W * (5184 * m + 1500) + 12350 * m + 6300) + 1200 * m + 500)) ≤
      W * (W * (5184 * m + 1500) + 12350 * m + 6380) + 2400 * m + 880 := by
    have hW : W * (W * (5184 * m + 1500) + 12350 * m + 6300) + 80 * W =
        W * (W * (5184 * m + 1500) + 12350 * m + 6380) := by
      rw [Nat.mul_comm 80 W, ← Nat.mul_add]
    omega
  exact runs_mono hcost hseq

private def cpStepsRevG (Tb W p pMul : Nat) : Nat → List AG
  | 0 => []
  | k + 1 =>
      ((or2G (p + cpOv W k) (p + cpOvLoc W (k + 1)) (p + cpOv W (k + 1))).reverse ++
       (cappedMulCleanG (p + cpAcc W k) Tb (p + cpAcc W (k + 1)) (p + cpOvLoc W (k + 1)) W pMul).reverse) ++
      cpStepsRevG Tb W p pMul k

private theorem cpStepsRevG_append_x (Tb W p pMul : Nat) :
    ∀ k, cpStepsRevG Tb W p pMul k ++ [.x p] = (cpLoopG Tb W p pMul k).reverse
  | 0 => by simp [cpStepsRevG, cpLoopG]
  | k + 1 => by
    unfold cpStepsRevG cpLoopG
    rw [List.append_assoc, cpStepsRevG_append_x Tb W p pMul k]
    simp only [List.reverse_append, List.append_assoc]

private theorem cpRevWhile49_spec {m : Nat} {w : List OutSym}
    (Tb W p e : Nat) : ∀ (k : Nat) (ρ : Regs 49) (pos : Nat),
    k ≤ e →
    ZeroFrom 24 ρ →
    ρ 12 = Tb → ρ 15 = W → ρ 16 = p + (e + 1) * (W + 2) →
    ρ 17 = p + cpAcc W k → ρ 18 = p + cpAcc W (k + 1) →
    ρ 19 = p + cpOvLoc W (k + 1) → ρ 20 = p + cpOv W k →
    ρ 21 = p + cpOv W (k + 1) → ρ 22 = k →
    1 ≤ W → Tb + W ≤ m → p + cpLeSize W e ≤ m → Out Tb W p (cpLeSize W e) →
    Runs w (.whileNZ 22 (.seq cpRevStep49 (.dec 22))) ρ pos
      (setR (setR (setR (setR (setR (setR ρ 21 (p + cpOv W 1))
        20 (p + cpOv W 0)) 19 (p + cpOvLoc W 1))
        18 (p + cpAcc W 1)) 17 (p + cpAcc W 0)) 22 0)
      pos (k * (W * (W * (5184 * m + 1500) + 12350 * m + 6380) + 2400 * m + 890) + 2)
      (encodeQuantumGates (compile m (cpStepsRevG Tb W p (p + (e + 1) * (W + 2)) k)))
  | 0, ρ, pos, _, _, _, _, _, h17, h18, h19, h20, h21, h22, _, _, _, _ => by
    have hEq : setR (setR (setR (setR (setR (setR ρ 21 (p + cpOv W 1))
        20 (p + cpOv W 0)) 19 (p + cpOvLoc W 1))
        18 (p + cpAcc W 1)) 17 (p + cpAcc W 0)) 22 0 = ρ := by
      funext r
      by_cases h : r = 22; · subst h; simp [setR_same, h22]
      rw [setR_other _ _ h]
      by_cases h : r = 17; · subst h; simp [setR_same, h17]
      rw [setR_other _ _ h]
      by_cases h : r = 18; · subst h; simp [setR_same, h18]
      rw [setR_other _ _ h]
      by_cases h : r = 19; · subst h; simp [setR_same, h19]
      rw [setR_other _ _ h]
      by_cases h : r = 20; · subst h; simp [setR_same, h20]
      rw [setR_other _ _ h]
      by_cases h : r = 21; · subst h; simp [setR_same, h21]
      rw [setR_other _ _ h]
    rw [hEq]
    have hnil : encodeQuantumGates (compile m (cpStepsRevG Tb W p (p + (e + 1) * (W + 2)) 0)) = [] := rfl
    rw [hnil, Nat.zero_mul, Nat.zero_add]
    exact ⟨2, Nat.le_refl _, Exec.whileZ h22⟩
  | k + 1, ρ, pos, hke, hz, h12, h15, h16, h17, h18, h19, h20, h21, h22, hWpos, hTbm, hPm, hTbP => by
    have s1 := cpRevStep49_spec (m := m) (w := w) Tb W p e k ρ pos hz h12 h15 h16 h17 h18 h19 h20 h21
      (by omega) hWpos hTbm hPm hTbP
    set ρ1 := setR (setR (setR (setR (setR ρ 21 (p + cpOv W (k + 1)))
      20 (p + cpOv W k)) 19 (p + cpOvLoc W (k + 1)))
      18 (p + cpAcc W (k + 1))) 17 (p + cpAcc W k)
    have s2 : Runs w (.dec 22) ρ1 pos (setR ρ1 22 (ρ1 22 - 1)) pos 2 [] :=
      ⟨2, Nat.le_refl _, Exec.dec 22 ρ1 pos⟩
    have hbody := runs_seq s1 s2
    simp only [List.append_nil] at hbody
    set ρ2 := setR ρ1 22 (ρ1 22 - 1)
    have h2z : ZeroFrom 24 ρ2 := fun r hr => by
      simp only [ρ2, ρ1,
        setR_ne (by omega : r.val ≠ (22 : Fin 50).val),
        setR_ne (by omega : r.val ≠ (17 : Fin 50).val),
        setR_ne (by omega : r.val ≠ (18 : Fin 50).val),
        setR_ne (by omega : r.val ≠ (19 : Fin 50).val),
        setR_ne (by omega : r.val ≠ (20 : Fin 50).val),
        setR_ne (by omega : r.val ≠ (21 : Fin 50).val)]
      exact hz r hr
    have hrec := cpRevWhile49_spec (m := m) (w := w) Tb W p e k ρ2 pos (by omega) h2z
      (by simp [ρ2, ρ1, setR_other, h12])
      (by simp [ρ2, ρ1, setR_other, h15])
      (by simp [ρ2, ρ1, setR_other, h16])
      (by simp [ρ2, ρ1, setR_other, setR_same])
      (by simp [ρ2, ρ1, setR_other, setR_same])
      (by simp [ρ2, ρ1, setR_other, setR_same])
      (by simp [ρ2, ρ1, setR_other, setR_same])
      (by simp [ρ2, ρ1, setR_other, setR_same])
      (by simp [ρ2, ρ1, setR_other, setR_same, h22])
      hWpos hTbm hPm hTbP
    have hfin : setR (setR (setR (setR (setR (setR ρ2 21 (p + cpOv W 1))
        20 (p + cpOv W 0)) 19 (p + cpOvLoc W 1))
        18 (p + cpAcc W 1)) 17 (p + cpAcc W 0)) 22 0 =
      setR (setR (setR (setR (setR (setR ρ 21 (p + cpOv W 1))
        20 (p + cpOv W 0)) 19 (p + cpOvLoc W 1))
        18 (p + cpAcc W 1)) 17 (p + cpAcc W 0)) 22 0 := by
      funext r
      by_cases h : r = 22; · subst h; simp [setR_same]
      rw [setR_other _ _ h, setR_other _ _ h]
      by_cases h : r = 17; · subst h; simp [setR_same]
      rw [setR_other _ _ h, setR_other _ _ h]
      by_cases h : r = 18; · subst h; simp [setR_same]
      rw [setR_other _ _ h, setR_other _ _ h]
      by_cases h : r = 19; · subst h; simp [setR_same]
      rw [setR_other _ _ h, setR_other _ _ h]
      by_cases h : r = 20; · subst h; simp [setR_same]
      rw [setR_other _ _ h, setR_other _ _ h]
      by_cases h : r = 21; · subst h; simp [setR_same]
      rw [setR_other _ _ h, setR_other _ _ h]
      simp [ρ2, ρ1, setR_other, *]
    rw [hfin] at hrec
    rcases hbody with ⟨c1, hc1, e1⟩
    rcases hrec with ⟨c2, hc2, e2⟩
    have hout : encodeQuantumGates (compile m
        ((or2G (p + cpOv W k) (p + cpOvLoc W (k + 1)) (p + cpOv W (k + 1))).reverse ++
         (cappedMulCleanG (p + cpAcc W k) Tb (p + cpAcc W (k + 1)) (p + cpOvLoc W (k + 1)) W
          (p + (e + 1) * (W + 2))).reverse)) ++
      encodeQuantumGates (compile m (cpStepsRevG Tb W p (p + (e + 1) * (W + 2)) k)) =
      encodeQuantumGates (compile m (cpStepsRevG Tb W p (p + (e + 1) * (W + 2)) (k + 1))) := by
      rw [← encodeQuantumGates_compile_append]; rfl
    rw [← hout]
    refine ⟨c1 + c2 + 4, ?_, Exec.whileS (by omega) e1 e2⟩
    rw [Nat.add_mul, Nat.one_mul]; omega

/-- Reverse `cpLoopG` emitter: while e≠0 do rev-step and dec e, then unseed `.x p`. -/
private def cpRevLoop49 : Stmt 49 :=
  .seq (.whileNZ 22 (.seq cpRevStep49 (.dec 22)))
       (call25On49 (emitXOff 5 0))

private theorem cpRevLoop49_spec {m : Nat} {w : List OutSym}
    (Tb W p e : Nat) (ρ : Regs 49) (pos : Nat)
    (hz : ZeroFrom 24 ρ)
    (h12 : ρ 12 = Tb) (h15 : ρ 15 = W) (h16 : ρ 16 = p + (e + 1) * (W + 2))
    (h17 : ρ 17 = p + cpAcc W e) (h18 : ρ 18 = p + cpAcc W (e + 1))
    (h19 : ρ 19 = p + cpOvLoc W (e + 1)) (h20 : ρ 20 = p + cpOv W e)
    (h21 : ρ 21 = p + cpOv W (e + 1)) (h22 : ρ 22 = e)
    (hWpos : 1 ≤ W) (hTbm : Tb + W ≤ m) (hPm : p + cpLeSize W e ≤ m)
    (hTbP : Out Tb W p (cpLeSize W e)) :
    Runs w cpRevLoop49 ρ pos
      (setR (setR (setR (setR (setR (setR ρ 21 (p + cpOv W 1))
        20 (p + cpOv W 0)) 19 (p + cpOvLoc W 1))
        18 (p + cpAcc W 1)) 17 (p + cpAcc W 0)) 22 0)
      pos (e * (W * (W * (5184 * m + 1500) + 12350 * m + 6380) + 2400 * m + 890) + 162 * m + 52)
      (encodeQuantumGates (compile m (cpLoopG Tb W p (p + (e + 1) * (W + 2)) e).reverse)) := by
  have hleSz : cpLeSize W e = (e + 1) * (W + 2) + cappedMulSize W + geqSize W + 1 := rfl
  have s1 := cpRevWhile49_spec (m := m) (w := w) Tb W p e e ρ pos (Nat.le_refl e) hz
    h12 h15 h16 h17 h18 h19 h20 h21 h22 hWpos hTbm hPm hTbP
  set ρ1 := setR (setR (setR (setR (setR (setR ρ 21 (p + cpOv W 1))
    20 (p + cpOv W 0)) 19 (p + cpOvLoc W 1))
    18 (p + cpAcc W 1)) 17 (p + cpAcc W 0)) 22 0
  have h1z : ZeroFrom 24 ρ1 := fun r hr => by
    simp only [ρ1,
      setR_ne (by omega : r.val ≠ (22 : Fin 50).val),
      setR_ne (by omega : r.val ≠ (17 : Fin 50).val),
      setR_ne (by omega : r.val ≠ (18 : Fin 50).val),
      setR_ne (by omega : r.val ≠ (19 : Fin 50).val),
      setR_ne (by omega : r.val ≠ (20 : Fin 50).val),
      setR_ne (by omega : r.val ≠ (21 : Fin 50).val)]
    exact hz r hr
  let σ25 : Regs 25 := fun i => ρ1 (shiftReg 12 37 (liftReg (by decide : 25 ≤ 37) i))
  have hσ25z : ZeroFrom 14 σ25 := fun i hi => h1z _ (by simp [shiftReg, liftReg]; omega)
  have hσ25_5 : σ25 5 = p := by change ρ1 17 = p; simp [ρ1, setR_other, setR_same, cpAcc]
  have s2_25 := emitXOff_spec (m := m) (w := w) 5 (by decide) 0 σ25 pos hσ25z (by rw [hσ25_5]; omega)
  simp only [hσ25_5, Nat.add_zero] at s2_25
  have s2 := runs_call25On49 s2_25 ρ1 (fun _ => rfl)
  have hseq := runs_seq s1 s2
  rw [← encodeQuantumGates_compile_append, cpStepsRevG_append_x] at hseq
  exact runs_mono (by omega) hseq

/-- Setup regs 24..25 for `cpMid49`: 24 := p + cpLeOffNotOv W e, 25 := p + cpLeOffGeq W e + 2*W. -/
private def cpMidSetup49 : Stmt 49 :=
  .seq (addCopies 23 24 26 1)
  (.seq (addCopies 15 24 26 3)
  (.seq (.inc 24)
  (.seq (addCopies 23 25 26 1)
        (addCopies 15 25 26 2))))

private theorem cpMidSetup49_spec {m : Nat} {w : List OutSym}
    (W p e : Nat) (ρ : Regs 49) (pos : Nat)
    (hz : ZeroFrom 24 ρ) (h15 : ρ 15 = W) (h23 : ρ 23 = p + cpLeOffGeq W e)
    (hPm : p + cpLeSize W e ≤ m) :
    Runs w cpMidSetup49 ρ pos
      (setR (setR ρ 24 (p + cpLeOffNotOv W e)) 25 (p + cpLeOffGeq W e + 2 * W))
      pos (80 * W + 32 * m + 80) [] := by
  have hleSz : cpLeSize W e = cpLeOffGeq W e + geqSize W + 1 := rfl
  have hgeqSz : geqSize W = 3 * W + 1 := rfl
  have hoffNotOv : cpLeOffNotOv W e = cpLeOffGeq W e + (3 * W + 1) := rfl
  have a1 := addCopies_spec (w := w) (23 : Fin 50) 24 26 (by decide) (by decide) (by decide) 1 ρ pos (hz 26 (by decide))
  set σ1 := setR ρ 24 (ρ 24 + 1 * ρ 23)
  have a2 := addCopies_spec (w := w) (15 : Fin 50) 24 26 (by decide) (by decide) (by decide) 3 σ1 pos (by simp [σ1, setR_other, hz 26 (by decide)])
  set σ2 := setR σ1 24 (σ1 24 + 3 * σ1 15)
  have a3 : Runs w (.inc 24) σ2 pos (setR σ2 24 (σ2 24 + 1)) pos 1 [] := ⟨1, Nat.le_refl _, Exec.inc 24 σ2 pos⟩
  set σ3 := setR σ2 24 (σ2 24 + 1)
  have a4 := addCopies_spec (w := w) (23 : Fin 50) 25 26 (by decide) (by decide) (by decide) 1 σ3 pos (by simp [σ3, σ2, σ1, setR_other, hz 26 (by decide)])
  set σ4 := setR σ3 25 (σ3 25 + 1 * σ3 23)
  have a5 := addCopies_spec (w := w) (15 : Fin 50) 25 26 (by decide) (by decide) (by decide) 2 σ4 pos (by simp [σ4, σ3, σ2, σ1, setR_other, hz 26 (by decide)])
  set σ5 := setR σ4 25 (σ4 25 + 2 * σ4 15)
  have h5_eq : σ5 = setR (setR ρ 24 (p + cpLeOffNotOv W e)) 25 (p + cpLeOffGeq W e + 2 * W) := by
    funext r
    by_cases h25 : r = 25
    · subst h25; simp [σ5, σ4, σ3, σ2, σ1, setR_other, setR_same, h23, h15, hz 25 (by decide)]
    rw [setR_other _ _ h25]
    by_cases h24 : r = 24
    · subst h24; simp [σ5, σ4, σ3, σ2, σ1, setR_other, setR_same, h23, h15, hz 24 (by decide), hoffNotOv]; omega
    rw [setR_other _ _ h24]
    simp only [σ5, σ4, σ3, σ2, σ1, setR_other _ _ h25, setR_other _ _ h24]
  rw [h5_eq] at a5
  have hseq := runs_seq a1 (runs_seq a2 (runs_seq a3 (runs_seq a4 a5)))
  simp only [List.nil_append] at hseq
  have hσ1_15 : σ1 15 = W := by simp [σ1, setR_other, h15]
  have hσ3_23 : σ3 23 = p + cpLeOffGeq W e := by simp [σ3, σ2, σ1, setR_other, h23]
  have hσ4_15 : σ4 15 = W := by simp [σ4, σ3, σ2, σ1, setR_other, h15]
  rw [h23, hσ1_15, hσ3_23, hσ4_15] at hseq
  exact runs_mono (by omega) hseq

/-- Gate-emission body of `cpMid49`: geq + cx + x + ccx + x + cx + geq.reverse. -/
private def cpMidBody49 : Stmt 49 :=
  .seq (call25On49 (emitGeqAt 1 5 3 11))
  (.seq (call25On49 (emitCXOff 8 12 0 0))
  (.seq (call25On49 (emitXOff 12 0))
  (.seq (call25On49 (emitCCXOff 12 13 2 0 0 0))
  (.seq (call25On49 (emitXOff 12 0))
  (.seq (call25On49 (emitCXOff 8 12 0 0))
        (call25On49 (emitGeqRevAt 1 5 3 11)))))))

private theorem cpMidBody49_spec {m : Nat} {w : List OutSym}
    (Nb out W p e : Nat) (σ : Regs 49) (pos : Nat)
    (hz : ZeroFrom 26 σ)
    (h13 : σ 13 = Nb) (h14 : σ 14 = out) (h15 : σ 15 = W)
    (h17 : σ 17 = p + cpAcc W e) (h20 : σ 20 = p + cpOv W e)
    (h23 : σ 23 = p + cpLeOffGeq W e)
    (h24 : σ 24 = p + cpLeOffNotOv W e) (h25 : σ 25 = p + cpLeOffGeq W e + 2 * W)
    (hWpos : 1 ≤ W) (hNbm : Nb + W ≤ m) (hOutm : out < m)
    (hPm : p + cpLeSize W e ≤ m)
    (hNbP : Out Nb W p (cpLeSize W e))
    (hOutP : out < p ∨ p + cpLeSize W e ≤ out) :
    Runs w cpMidBody49 σ pos σ pos (W * (4224 * m + 750) + 2566 * m + 1330)
      (encodeQuantumGates (compile m
        (geqG Nb (p + cpAcc W e) W (p + cpLeOffGeq W e) ++
         [.cx (p + cpOv W e) (p + cpLeOffNotOv W e),
          .x (p + cpLeOffNotOv W e),
          .ccx (p + cpLeOffNotOv W e) (p + cpLeOffGeq W e + 2 * W) out,
          .x (p + cpLeOffNotOv W e),
          .cx (p + cpOv W e) (p + cpLeOffNotOv W e)] ++
         (geqG Nb (p + cpAcc W e) W (p + cpLeOffGeq W e)).reverse))) := by
  have hleSz : cpLeSize W e = cpLeOffGeq W e + geqSize W + 1 := rfl
  have hgeqSz : geqSize W = 3 * W + 1 := rfl
  have hoffGeq : cpLeOffGeq W e = (e + 1) * (W + 2) + cappedMulSize W := rfl
  have hoffNotOv : cpLeOffNotOv W e = cpLeOffGeq W e + (3 * W + 1) := rfl
  have hmulE : (e + 1) * (W + 2) = e * (W + 2) + (W + 2) := Nat.succ_mul e (W + 2)
  let τ25 : Regs 25 := fun i => σ (shiftReg 12 37 (liftReg (by decide : 25 ≤ 37) i))
  have hτz : ZeroFrom 14 τ25 := fun i hi => hz _ (by simp [shiftReg, liftReg]; omega)
  have g1_25 := emitGeqAt_spec (m := m) (w := w) 1 5 3 11
    (by decide) (by decide) (by decide) (by decide) τ25 pos hτz
    (by change σ 13 + σ 15 ≤ m; rw [h13, h15]; exact hNbm)
    (by change σ 17 + σ 15 ≤ m; rw [h17, h15]; unfold cpAcc; omega)
    (by change σ 23 + geqSize (σ 15) ≤ m; rw [h23, h15]; omega)
    (by change 1 ≤ σ 15; rw [h15]; exact hWpos)
    (by change σ 17 ≠ σ 23; rw [h17, h23]; unfold cpAcc; omega)
    (by change σ 13 + σ 15 ≤ σ 23 ∨ σ 23 + geqSize (σ 15) ≤ σ 13; rw [h13, h15, h23]
        unfold Out at hNbP
        rcases hNbP with h | h
        · left; omega
        · right; omega)
  have h1 : τ25 1 = Nb := h13; have h2 : τ25 2 = out := h14; have h3 : τ25 3 = W := h15
  have h5 : τ25 5 = p + cpAcc W e := h17; have h8 : τ25 8 = p + cpOv W e := h20
  have h11 : τ25 11 = p + cpLeOffGeq W e := h23; have h12 : τ25 12 = p + cpLeOffNotOv W e := h24
  have h13' : τ25 13 = p + cpLeOffGeq W e + 2 * W := h25
  simp only [h1, h5, h3, h11] at g1_25
  have g1 := runs_call25On49 g1_25 σ (fun _ => rfl)
  have g2_25 := emitCXOff_spec (m := m) (w := w) 8 12 (by decide) (by decide) 0 0 τ25 pos hτz
    (by rw [h8]; unfold cpOv; omega) (by rw [h12]; omega) (by rw [h8, h12]; unfold cpOv; omega)
  simp only [h8, h12, Nat.add_zero] at g2_25
  have g2 := runs_call25On49 g2_25 σ (fun _ => rfl)
  have g3_25 := emitXOff_spec (m := m) (w := w) 12 (by decide) 0 τ25 pos hτz (by rw [h12]; omega)
  simp only [h12, Nat.add_zero] at g3_25
  have g3 := runs_call25On49 g3_25 σ (fun _ => rfl)
  have g4_25 := emitCCXOff_spec (m := m) (w := w) 12 13 2 (by decide) (by decide) (by decide) 0 0 0 τ25 pos hτz
    (by rw [h12]; omega) (by rw [h13']; omega) (by rw [h2]; omega)
    (by rw [h12, h2]; rcases hOutP with h | h <;> omega)
    (by rw [h13', h2]; rcases hOutP with h | h <;> omega)
  simp only [h12, h13', h2, Nat.add_zero] at g4_25
  have g4 := runs_call25On49 g4_25 σ (fun _ => rfl)
  have g7_25 := emitGeqRevAt_spec (m := m) (w := w) 1 5 3 11
    (by decide) (by decide) (by decide) (by decide) τ25 pos hτz
    (by rw [h1, h3]; exact hNbm)
    (by rw [h5, h3]; unfold cpAcc; omega)
    (by rw [h11, h3]; omega)
    (by rw [h3]; exact hWpos)
    (by rw [h5, h11]; unfold cpAcc; omega)
    (by rw [h1, h3, h11]; unfold Out at hNbP
        rcases hNbP with h | h
        · left; omega
        · right; omega)
  simp only [h1, h5, h3, h11] at g7_25
  have g7 := runs_call25On49 g7_25 σ (fun _ => rfl)
  have hseq := runs_seq g1 (runs_seq g2 (runs_seq g3 (runs_seq g4 (runs_seq g3 (runs_seq g2 g7)))))
  simp only [← encodeQuantumGates_compile_append, List.singleton_append] at hseq
  have hout :
      geqG Nb (p + cpAcc W e) W (p + cpLeOffGeq W e) ++
      (AG.cx (p + cpOv W e) (p + cpLeOffNotOv W e) ::
        AG.x (p + cpLeOffNotOv W e) ::
        AG.ccx (p + cpLeOffNotOv W e) (p + cpLeOffGeq W e + 2 * W) out ::
        AG.x (p + cpLeOffNotOv W e) ::
        AG.cx (p + cpOv W e) (p + cpLeOffNotOv W e) ::
        (geqG Nb (p + cpAcc W e) W (p + cpLeOffGeq W e)).reverse) =
      geqG Nb (p + cpAcc W e) W (p + cpLeOffGeq W e) ++
      [.cx (p + cpOv W e) (p + cpLeOffNotOv W e),
       .x (p + cpLeOffNotOv W e),
       .ccx (p + cpLeOffNotOv W e) (p + cpLeOffGeq W e + 2 * W) out,
       .x (p + cpLeOffNotOv W e),
       .cx (p + cpOv W e) (p + cpLeOffNotOv W e)] ++
      (geqG Nb (p + cpAcc W e) W (p + cpLeOffGeq W e)).reverse := by
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [hout] at hseq
  have hW : W * (2112 * m + 370) + W * (2112 * m + 380) = W * (4224 * m + 750) := by
    rw [← Nat.mul_add]; exact congrArg (W * ·) (by omega)
  exact runs_mono (by omega) hseq

/-- Midpiece after fwd loop: setup 24..25; geq + cx + x + ccx + x + cx + geq.reverse; zero 24..25. -/
private def cpMid49 : Stmt 49 :=
  .seq cpMidSetup49
  (.seq cpMidBody49
  (.seq (zeroReg 24)
        (zeroReg 25)))

private theorem cpMid49_spec {m : Nat} {w : List OutSym}
    (Nb out W p e : Nat) (ρ : Regs 49) (pos : Nat)
    (hz : ZeroFrom 24 ρ)
    (h13 : ρ 13 = Nb) (h14 : ρ 14 = out) (h15 : ρ 15 = W)
    (h17 : ρ 17 = p + cpAcc W e) (h20 : ρ 20 = p + cpOv W e)
    (h23 : ρ 23 = p + cpLeOffGeq W e)
    (hWpos : 1 ≤ W) (hNbm : Nb + W ≤ m) (hOutm : out < m)
    (hPm : p + cpLeSize W e ≤ m)
    (hNbP : Out Nb W p (cpLeSize W e))
    (hOutP : out < p ∨ p + cpLeSize W e ≤ out) :
    Runs w cpMid49 ρ pos ρ pos (W * (4224 * m + 830) + 2610 * m + 1500)
      (encodeQuantumGates (compile m
        (geqG Nb (p + cpAcc W e) W (p + cpLeOffGeq W e) ++
         [.cx (p + cpOv W e) (p + cpLeOffNotOv W e),
          .x (p + cpLeOffNotOv W e),
          .ccx (p + cpLeOffNotOv W e) (p + cpLeOffGeq W e + 2 * W) out,
          .x (p + cpLeOffNotOv W e),
          .cx (p + cpOv W e) (p + cpLeOffNotOv W e)] ++
         (geqG Nb (p + cpAcc W e) W (p + cpLeOffGeq W e)).reverse))) := by
  have hleSz : cpLeSize W e = cpLeOffGeq W e + geqSize W + 1 := rfl
  have hgeqSz : geqSize W = 3 * W + 1 := rfl
  have hoffNotOv : cpLeOffNotOv W e = cpLeOffGeq W e + (3 * W + 1) := rfl
  have s1 := cpMidSetup49_spec (m := m) (w := w) W p e ρ pos hz h15 h23 hPm
  set σ := setR (setR ρ 24 (p + cpLeOffNotOv W e)) 25 (p + cpLeOffGeq W e + 2 * W)
  have hσz : ZeroFrom 26 σ := fun r hr => by
    simp only [σ, setR_ne (by omega : r.val ≠ (25 : Fin 50).val),
      setR_ne (by omega : r.val ≠ (24 : Fin 50).val)]
    exact hz r (by omega)
  have s2 := cpMidBody49_spec (m := m) (w := w) Nb out W p e σ pos hσz
    (by simp [σ, setR_other, h13]) (by simp [σ, setR_other, h14]) (by simp [σ, setR_other, h15])
    (by simp [σ, setR_other, h17]) (by simp [σ, setR_other, h20]) (by simp [σ, setR_other, h23])
    (by simp [σ, setR_other, setR_same]) (by simp [σ, setR_same])
    hWpos hNbm hOutm hPm hNbP hOutP
  have z1 := zeroReg_run (w := w) (24 : Fin 50) σ pos
  set σ1 := setR σ 24 0
  have z2 := zeroReg_run (w := w) (25 : Fin 50) σ1 pos
  have hfin : setR σ1 25 0 = ρ := by
    funext r
    by_cases h25 : r = 25; · subst h25; simp [setR_same, hz 25 (by decide)]
    rw [setR_other _ _ h25]
    by_cases h24 : r = 24; · subst h24; simp [σ1, setR_same, hz 24 (by decide)]
    simp [σ1, σ, setR_other, h25, h24]
  rw [hfin] at z2
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq z1 z2))
  simp only [List.nil_append, List.append_nil] at hseq
  have hσ24 : σ 24 = p + cpLeOffNotOv W e := by simp [σ, setR_other, setR_same]
  have hσ1_25 : σ1 25 = p + cpLeOffGeq W e + 2 * W := by simp [σ1, σ, setR_other, setR_same]
  rw [hσ24, hσ1_25] at hseq
  have hW : W * (4224 * m + 750) + 80 * W = W * (4224 * m + 830) := by
    rw [Nat.mul_comm 80 W, ← Nat.mul_add]
  exact runs_mono (by omega) hseq

/-- Full `cappedPowLeG` emitter (palindrome): setup; fwd; mid; restore e; rev; tear. -/
def emitCappedPowLeAt (rTb rNb rOut rW rE rP : Fin 50) : Stmt 49 :=
  .seq (cpSetup49 rTb rNb rOut rW rE rP)
  (.seq cpFwdLoop49
  (.seq cpMid49
  (.seq (addCopies rE 22 26 1)
  (.seq cpRevLoop49
        cpTear49))))

private theorem cpFull_cost_le (e W m : Nat) (he : e ≤ m) :
    ((e + 1) * (16 * W + 60) + W * (64 * W + 140) + 500 * m + 500) +
    ((e * (W * (W * (5184 * m + 1500) + 12350 * m + 6380) + 2400 * m + 930) + 162 * m + 52) +
    ((W * (4224 * m + 830) + 2610 * m + 1500) +
    ((1 * (16 * e + 10) + 1) +
    ((e * (W * (W * (5184 * m + 1500) + 12350 * m + 6380) + 2400 * m + 890) + 162 * m + 52) +
    (72 * m + 30))))) ≤
    (e + 1) * (W * (W * (10368 * m + 3100) + 24700 * m + 13800) + 4800 * m + 2000) +
      3600 * m + 2200 := by
  have hE1 : (e + 1) * (W * (W * (10368 * m + 3100) + 24700 * m + 13800) + 4800 * m + 2000) =
      e * (W * (W * (10368 * m + 3100) + 24700 * m + 13800) + 4800 * m + 2000) +
      (W * (W * (10368 * m + 3100) + 24700 * m + 13800) + 4800 * m + 2000) := Nat.succ_mul e _
  have hEsum : e * (W * (W * (5184 * m + 1500) + 12350 * m + 6380) + 2400 * m + 930) +
      e * (W * (W * (5184 * m + 1500) + 12350 * m + 6380) + 2400 * m + 890) +
      e * (16 * W + 60) ≤
      e * (W * (W * (10368 * m + 3100) + 24700 * m + 13800) + 4800 * m + 2000) := by
    rw [← Nat.mul_add, ← Nat.mul_add]
    refine Nat.mul_le_mul_left e ?_
    have hW2 : W * (W * (5184 * m + 1500) + 12350 * m + 6380) +
        W * (W * (5184 * m + 1500) + 12350 * m + 6380) + 16 * W ≤
        W * (W * (10368 * m + 3100) + 24700 * m + 13800) := by
      rw [← Nat.mul_add, Nat.mul_comm 16 W, ← Nat.mul_add]
      refine Nat.mul_le_mul_left W ?_
      have hW3 : W * (5184 * m + 1500) + W * (5184 * m + 1500) ≤ W * (10368 * m + 3100) := by
        rw [← Nat.mul_add]; exact Nat.mul_le_mul_left W (by omega)
      have hlin : ∀ a b : Nat, a + a ≤ b →
          a + 12350 * m + 6380 + (a + 12350 * m + 6380) + 16 ≤ b + 24700 * m + 13800 := by
        intro a b h; omega
      exact hlin _ _ hW3
    have hlin2 : ∀ a b c : Nat, a + a + b ≤ c →
        a + 2400 * m + 930 + (a + 2400 * m + 890) + (b + 60) ≤ c + 4800 * m + 2000 := by
      intro a b c h; omega
    exact hlin2 _ _ _ hW2
  have hW1 : W * (64 * W + 140) + W * (4224 * m + 830) + (16 * W + 60) ≤
      W * (W * (10368 * m + 3100) + 24700 * m + 13800) + 60 := by
    have hW2 : W * (64 * W + 140) + W * (4224 * m + 830) + 16 * W ≤
        W * (W * (10368 * m + 3100) + 24700 * m + 13800) := by
      rw [← Nat.mul_add, Nat.mul_comm 16 W, ← Nat.mul_add]
      refine Nat.mul_le_mul_left W ?_
      have hW3 : 64 * W ≤ W * (10368 * m + 3100) := by
        rw [Nat.mul_comm 64 W]; exact Nat.mul_le_mul_left W (by omega)
      have hlin : ∀ a b : Nat, a ≤ b →
          a + 140 + (4224 * m + 830) + 16 ≤ b + 24700 * m + 13800 := by
        intro a b h; omega
      exact hlin _ _ hW3
    omega
  have he16 : (e + 1) * (16 * W + 60) = e * (16 * W + 60) + (16 * W + 60) := Nat.succ_mul e _
  rw [hE1, he16]
  have hfin : ∀ a b c d x y z : Nat, a + b + c ≤ d → x + y + (16 * W + 60) ≤ z + 60 →
      (c + (16 * W + 60) + x + 500 * m + 500) +
      ((a + 162 * m + 52) + ((y + 2610 * m + 1500) + ((1 * (16 * e + 10) + 1) +
      ((b + 162 * m + 52) + (72 * m + 30))))) ≤
      d + (z + 4800 * m + 2000) + 3600 * m + 2200 := by
    intro a b c d x y z h1 h2; omega
  exact hfin _ _ _ _ _ _ _ hEsum hW1

theorem emitCappedPowLeAt_spec {m : Nat} {w : List OutSym}
    (rTb rNb rOut rW rE rP : Fin 50)
    (hTb : rTb.val < 12) (hNb : rNb.val < 12) (hOut : rOut.val < 12)
    (hW : rW.val < 12) (hE : rE.val < 12) (hP : rP.val < 12)
    (ρ : Regs 49) (pos : Nat) (hz : ZeroFrom 12 ρ)
    (hWpos : 1 ≤ ρ rW)
    (hTbm : ρ rTb + ρ rW ≤ m) (hNbm : ρ rNb + ρ rW ≤ m) (hOutm : ρ rOut < m)
    (hPm : ρ rP + cpLeSize (ρ rW) (ρ rE) ≤ m)
    (hTbP : Out (ρ rTb) (ρ rW) (ρ rP) (cpLeSize (ρ rW) (ρ rE)))
    (hNbP : Out (ρ rNb) (ρ rW) (ρ rP) (cpLeSize (ρ rW) (ρ rE)))
    (hOutP : ρ rOut < ρ rP ∨ ρ rP + cpLeSize (ρ rW) (ρ rE) ≤ ρ rOut) :
    Runs w (emitCappedPowLeAt rTb rNb rOut rW rE rP) ρ pos ρ pos
      ((ρ rE + 1) * (ρ rW * (ρ rW * (10368 * m + 3100) + 24700 * m + 13800) + 4800 * m + 2000) +
        3600 * m + 2200)
      (encodeQuantumGates (compile m (cappedPowLeG (ρ rTb) (ρ rNb) (ρ rOut) (ρ rW) (ρ rE) (ρ rP)))) := by
  generalize hTbeq : ρ rTb = Tb
  generalize hNbeq : ρ rNb = Nb
  generalize hOuteq : ρ rOut = out
  generalize hWeq : ρ rW = W
  generalize hEeq : ρ rE = e
  generalize hPeq : ρ rP = p
  simp only [hTbeq, hNbeq, hOuteq, hWeq, hEeq, hPeq] at hWpos hTbm hNbm hOutm hPm hTbP hNbP hOutP
  have hleSz : cpLeSize W e = (e + 1) * (W + 2) + cappedMulSize W + geqSize W + 1 := rfl
  have hcmSz : cappedMulSize W = W + 1 + W * (4 * W + 7) := rfl
  have hgeqSz : geqSize W = 3 * W + 1 := rfl
  have heLe : e + 1 ≤ (e + 1) * (W + 2) := Nat.le_mul_of_pos_right _ (by omega)
  obtain ⟨ρS, hSz, hSlo, hS12, hS13, hS14, hS15, hS16, hS17, hS18, hS19, hS20, hS21, hS22, hS23, hSetup⟩ :=
    cpSetup49_spec (m := m) (w := w) rTb rNb rOut rW rE rP hTb hNb hOut hW hE hP ρ pos hz
      (by rw [hTbeq]; omega) (by rw [hNbeq]; omega) (by rw [hOuteq]; omega)
      (by rw [hWeq]; omega) (by rw [hEeq]; omega) (by rw [hPeq]; omega)
      (by rw [hPeq, hEeq, hWeq]; omega)
  simp only [hTbeq, hNbeq, hOuteq, hWeq, hEeq, hPeq] at hS12 hS13 hS14 hS15 hS16 hS17 hS18 hS19 hS20 hS21 hS22 hS23 hSetup
  have hFwd := cpFwdLoop49_spec (m := m) (w := w) Tb W p e ρS pos hSz
    hS12 hS15 hS16 hS17 hS18 hS19 hS20 hS21 hS22 hWpos hTbm hPm hTbP
  set ρF := setR (setR (setR (setR (setR (setR ρS 17 (p + cpAcc W e))
    18 (p + cpAcc W (e + 1))) 19 (p + cpOvLoc W (e + 1)))
    20 (p + cpOv W e)) 21 (p + cpOv W (e + 1))) 22 0
  have hFz : ZeroFrom 24 ρF := fun r hr => by
    simp only [ρF,
      setR_ne (by omega : r.val ≠ (22 : Fin 50).val),
      setR_ne (by omega : r.val ≠ (21 : Fin 50).val),
      setR_ne (by omega : r.val ≠ (20 : Fin 50).val),
      setR_ne (by omega : r.val ≠ (19 : Fin 50).val),
      setR_ne (by omega : r.val ≠ (18 : Fin 50).val),
      setR_ne (by omega : r.val ≠ (17 : Fin 50).val)]
    exact hSz r hr
  have hFlo : ∀ r : Fin 50, r.val < 12 → ρF r = ρ r := fun r hr => by
    simp only [ρF,
      setR_ne (by omega : r.val ≠ (22 : Fin 50).val),
      setR_ne (by omega : r.val ≠ (21 : Fin 50).val),
      setR_ne (by omega : r.val ≠ (20 : Fin 50).val),
      setR_ne (by omega : r.val ≠ (19 : Fin 50).val),
      setR_ne (by omega : r.val ≠ (18 : Fin 50).val),
      setR_ne (by omega : r.val ≠ (17 : Fin 50).val)]
    exact hSlo r hr
  have hMid := cpMid49_spec (m := m) (w := w) Nb out W p e ρF pos hFz
    (by simp [ρF, setR_other, hS13])
    (by simp [ρF, setR_other, hS14])
    (by simp [ρF, setR_other, hS15])
    (by simp [ρF, setR_other, setR_same])
    (by simp [ρF, setR_other, setR_same])
    (by simp [ρF, setR_other, hS23])
    hWpos hNbm hOutm hPm hNbP hOutP
  have hRestE := addCopies_spec (w := w) rE 22 26 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega))
    (by decide) 1 ρF pos (hFz 26 (by decide))
  set ρR := setR ρF 22 (ρF 22 + 1 * ρF rE)
  have hR22 : ρR 22 = e := by simp [ρR, ρF, setR_same, hFlo rE hE, hEeq]
  have hRz : ZeroFrom 24 ρR := fun r hr => by
    rw [show ρR r = ρF r from setR_ne (by omega : r.val ≠ (22 : Fin 50).val)]; exact hFz r hr
  have hRlo : ∀ r : Fin 50, r.val < 12 → ρR r = ρ r := fun r hr => by
    rw [show ρR r = ρF r from setR_ne (by omega : r.val ≠ (22 : Fin 50).val)]; exact hFlo r hr
  have hRev := cpRevLoop49_spec (m := m) (w := w) Tb W p e ρR pos hRz
    (by simp [ρR, ρF, setR_other, hS12])
    (by simp [ρR, ρF, setR_other, hS15])
    (by simp [ρR, ρF, setR_other, hS16])
    (by simp [ρR, ρF, setR_other, setR_same])
    (by simp [ρR, ρF, setR_other, setR_same])
    (by simp [ρR, ρF, setR_other, setR_same])
    (by simp [ρR, ρF, setR_other, setR_same])
    (by simp [ρR, ρF, setR_other, setR_same])
    hR22 hWpos hTbm hPm hTbP
  set ρT := setR (setR (setR (setR (setR (setR ρR 21 (p + cpOv W 1))
    20 (p + cpOv W 0)) 19 (p + cpOvLoc W 1))
    18 (p + cpAcc W 1)) 17 (p + cpAcc W 0)) 22 0
  have hTz : ZeroFrom 24 ρT := fun r hr => by
    simp only [ρT,
      setR_ne (by omega : r.val ≠ (22 : Fin 50).val),
      setR_ne (by omega : r.val ≠ (17 : Fin 50).val),
      setR_ne (by omega : r.val ≠ (18 : Fin 50).val),
      setR_ne (by omega : r.val ≠ (19 : Fin 50).val),
      setR_ne (by omega : r.val ≠ (20 : Fin 50).val),
      setR_ne (by omega : r.val ≠ (21 : Fin 50).val)]
    exact hRz r hr
  have hTlo : ∀ r : Fin 50, r.val < 12 → ρT r = ρ r := fun r hr => by
    simp only [ρT,
      setR_ne (by omega : r.val ≠ (22 : Fin 50).val),
      setR_ne (by omega : r.val ≠ (17 : Fin 50).val),
      setR_ne (by omega : r.val ≠ (18 : Fin 50).val),
      setR_ne (by omega : r.val ≠ (19 : Fin 50).val),
      setR_ne (by omega : r.val ≠ (20 : Fin 50).val),
      setR_ne (by omega : r.val ≠ (21 : Fin 50).val)]
    exact hRlo r hr
  have hmul1e : 1 * (W + 2) ≤ (e + 1) * (W + 2) := Nat.mul_le_mul_right _ (by omega)
  have hTear := cpTear49_spec (m := m) (w := w) ρT ρ pos hz hTz hTlo
    (by simp [ρT, ρR, ρF, setR_other, hS12]; omega)
    (by simp [ρT, ρR, ρF, setR_other, hS13]; omega)
    (by simp [ρT, ρR, ρF, setR_other, hS14]; omega)
    (by simp [ρT, ρR, ρF, setR_other, hS15]; omega)
    (by simp [ρT, ρR, ρF, setR_other, hS16]; omega)
    (by simp [ρT, setR_other, setR_same, cpAcc]; omega)
    (by simp [ρT, setR_other, setR_same, cpAcc]; omega)
    (by simp [ρT, setR_other, setR_same, cpOvLoc]; omega)
    (by simp [ρT, setR_other, setR_same, cpOv]; omega)
    (by simp [ρT, setR_other, setR_same, cpOv]; omega)
    (by simp [ρT, setR_same])
    (by simp [ρT, ρR, ρF, setR_other, hS23]; unfold cpLeOffGeq cpChainSize; omega)
  have hAll := runs_seq hSetup (runs_seq hFwd (runs_seq hMid (runs_seq hRestE (runs_seq hRev hTear))))
  simp only [List.nil_append, List.append_nil, ← encodeQuantumGates_compile_append] at hAll
  have hout :
      cpLoopG Tb W p (p + (e + 1) * (W + 2)) e ++
      ((geqG Nb (p + cpAcc W e) W (p + cpLeOffGeq W e) ++
        [.cx (p + cpOv W e) (p + cpLeOffNotOv W e),
         .x (p + cpLeOffNotOv W e),
         .ccx (p + cpLeOffNotOv W e) (p + cpLeOffGeq W e + 2 * W) out,
         .x (p + cpLeOffNotOv W e),
         .cx (p + cpOv W e) (p + cpLeOffNotOv W e)] ++
        (geqG Nb (p + cpAcc W e) W (p + cpLeOffGeq W e)).reverse) ++
       (cpLoopG Tb W p (p + (e + 1) * (W + 2)) e).reverse) =
      cappedPowLeG Tb Nb out W e p := by
    unfold cappedPowLeG
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.append_assoc, List.cons_append]
  rw [hout] at hAll
  have hFrE : ρF rE = e := by rw [hFlo rE hE, hEeq]
  rw [hFrE] at hAll
  exact runs_mono (cpFull_cost_le e W m (by omega)) hAll

/-! ## 3b. Stmt 61 emitter: `nthRootCleanG` (`ZeroFrom 12`, shifting `emitCappedPowLeAt` by 12) -/

private def call25On61 (s : Stmt 25) : Stmt 61 :=
  shiftStmt 12 (liftStmt (by decide : 25 ≤ 49) s)

private theorem runs_call25On61 {w : List OutSym} {s : Stmt 25}
    {σ : Regs 25} {p0 B : Nat} {o : List OutSym}
    (hr : Runs w s σ p0 σ p0 B o) (ρ : Regs 61)
    (hρ : ∀ i : Fin 26, ρ (shiftReg 12 49 (liftReg (by decide : 25 ≤ 49) i)) = σ i) :
    Runs w (call25On61 s) ρ p0 ρ p0 B o := by
  let τ : Regs 49 := fun j => ρ (shiftReg 12 49 j)
  have h1 : Runs w (liftStmt (by decide : 25 ≤ 49) s) τ p0 τ p0 B o :=
    runs_liftStmt_self (by decide : 25 ≤ 49) hr τ hρ
  exact runs_shiftStmt_self h1 ρ (fun _ => rfl)

/-- Cost bound for one `emitCappedPowLeAt` call. -/
def cpAtCost (W e m : Nat) : Nat :=
  (e + 1) * (W * (W * (10368 * m + 3100) + 24700 * m + 13800) + 4800 * m + 2000) +
    3600 * m + 2200

/-- Setup working registers 12..19 for `emitNthRootCleanAt61`:
    12 = Nb, 13 = Rb, 14 = W, 15 = e, 16 = p, 17 = p + W, 18 = p + 2*W, 19 = W. -/
private def nrSetup61 (rNb rRb rW rE rP : Fin 62) : Stmt 61 :=
  .seq (addCopies rNb 12 24 1)
  (.seq (addCopies rRb 13 24 1)
  (.seq (addCopies rW 14 24 1)
  (.seq (addCopies rE 15 24 1)
  (.seq (addCopies rP 16 24 1)
  (.seq (addCopies 16 17 24 1)
  (.seq (addCopies 14 17 24 1)
  (.seq (addCopies 16 18 24 1)
  (.seq (addCopies 14 18 24 2)
        (addCopies 14 19 24 1)))))))))

private theorem nrSetup61_spec {m : Nat} {w : List OutSym}
    (rNb rRb rW rE rP : Fin 62)
    (hNb : rNb.val < 12) (hRb : rRb.val < 12) (hW : rW.val < 12)
    (hE : rE.val < 12) (hP : rP.val < 12)
    (ρ : Regs 61) (pos : Nat) (hz : ZeroFrom 12 ρ)
    (hNbm : ρ rNb ≤ m) (hRbm : ρ rRb ≤ m) (hWm : ρ rW ≤ m)
    (hEm : ρ rE ≤ m) (hPm : ρ rP ≤ m) :
    ∃ ρS : Regs 61,
      ZeroFrom 20 ρS ∧
      (∀ j : Fin 62, j.val < 12 → ρS j = ρ j) ∧
      ρS 12 = ρ rNb ∧ ρS 13 = ρ rRb ∧ ρS 14 = ρ rW ∧ ρS 15 = ρ rE ∧
      ρS 16 = ρ rP ∧ ρS 17 = ρ rP + ρ rW ∧ ρS 18 = ρ rP + 2 * ρ rW ∧ ρS 19 = ρ rW ∧
      Runs w (nrSetup61 rNb rRb rW rE rP) ρ pos ρS pos (176 * m + 120) [] := by
  have a1 := addCopies_spec (w := w) rNb 12 24 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega))
    (by decide) 1 ρ pos (hz 24 (by decide))
  set σ1 := setR ρ 12 (ρ 12 + 1 * ρ rNb)
  have h1lo : ∀ j : Fin 62, j.val < 12 → σ1 j = ρ j := fun j hj => setR_ne (by omega : j.val ≠ (12 : Fin 62).val)
  have h1z : ZeroFrom 13 σ1 := fun j hj => by rw [show σ1 j = ρ j from setR_ne (by omega : j.val ≠ (12 : Fin 62).val)]; exact hz j (by omega)
  have a2 := addCopies_spec (w := w) rRb 13 24 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega))
    (by decide) 1 σ1 pos (h1z 24 (by decide))
  set σ2 := setR σ1 13 (σ1 13 + 1 * σ1 rRb)
  have h2lo : ∀ j : Fin 62, j.val < 12 → σ2 j = ρ j := fun j hj => by rw [show σ2 j = σ1 j from setR_ne (by omega : j.val ≠ (13 : Fin 62).val)]; exact h1lo j hj
  have h2z : ZeroFrom 14 σ2 := fun j hj => by rw [show σ2 j = σ1 j from setR_ne (by omega : j.val ≠ (13 : Fin 62).val)]; exact h1z j (by omega)
  have a3 := addCopies_spec (w := w) rW 14 24 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega))
    (by decide) 1 σ2 pos (h2z 24 (by decide))
  set σ3 := setR σ2 14 (σ2 14 + 1 * σ2 rW)
  have h3lo : ∀ j : Fin 62, j.val < 12 → σ3 j = ρ j := fun j hj => by rw [show σ3 j = σ2 j from setR_ne (by omega : j.val ≠ (14 : Fin 62).val)]; exact h2lo j hj
  have h3z : ZeroFrom 15 σ3 := fun j hj => by rw [show σ3 j = σ2 j from setR_ne (by omega : j.val ≠ (14 : Fin 62).val)]; exact h2z j (by omega)
  have a4 := addCopies_spec (w := w) rE 15 24 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega))
    (by decide) 1 σ3 pos (h3z 24 (by decide))
  set σ4 := setR σ3 15 (σ3 15 + 1 * σ3 rE)
  have h4lo : ∀ j : Fin 62, j.val < 12 → σ4 j = ρ j := fun j hj => by rw [show σ4 j = σ3 j from setR_ne (by omega : j.val ≠ (15 : Fin 62).val)]; exact h3lo j hj
  have h4z : ZeroFrom 16 σ4 := fun j hj => by rw [show σ4 j = σ3 j from setR_ne (by omega : j.val ≠ (15 : Fin 62).val)]; exact h3z j (by omega)
  have a5 := addCopies_spec (w := w) rP 16 24 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega))
    (by decide) 1 σ4 pos (h4z 24 (by decide))
  set σ5 := setR σ4 16 (σ4 16 + 1 * σ4 rP)
  have h5lo : ∀ j : Fin 62, j.val < 12 → σ5 j = ρ j := fun j hj => by rw [show σ5 j = σ4 j from setR_ne (by omega : j.val ≠ (16 : Fin 62).val)]; exact h4lo j hj
  have h5z : ZeroFrom 17 σ5 := fun j hj => by rw [show σ5 j = σ4 j from setR_ne (by omega : j.val ≠ (16 : Fin 62).val)]; exact h4z j (by omega)
  have h5_12 : σ5 12 = ρ rNb := by simp [σ5, σ4, σ3, σ2, σ1, setR_other, setR_same, hz 12 (by decide)]
  have h5_13 : σ5 13 = ρ rRb := by simp [σ5, σ4, σ3, σ2, setR_other, setR_same, h1z 13 (by decide), h1lo rRb hRb]
  have h5_14 : σ5 14 = ρ rW := by simp [σ5, σ4, σ3, setR_other, setR_same, h2z 14 (by decide), h2lo rW hW]
  have h5_15 : σ5 15 = ρ rE := by simp [σ5, σ4, setR_other, setR_same, h3z 15 (by decide), h3lo rE hE]
  have h5_16 : σ5 16 = ρ rP := by simp [σ5, setR_same, h4z 16 (by decide), h4lo rP hP]
  have a6 := addCopies_spec (w := w) (16 : Fin 62) 17 24 (by decide) (by decide) (by decide) 1 σ5 pos (h5z 24 (by decide))
  set σ6 := setR σ5 17 (σ5 17 + 1 * σ5 16)
  have a7 := addCopies_spec (w := w) (14 : Fin 62) 17 24 (by decide) (by decide) (by decide) 1 σ6 pos (by simp [σ6, setR_other, h5z 24 (by decide)])
  set σ7 := setR σ6 17 (σ6 17 + 1 * σ6 14)
  have a8 := addCopies_spec (w := w) (16 : Fin 62) 18 24 (by decide) (by decide) (by decide) 1 σ7 pos (by simp [σ7, σ6, setR_other, h5z 24 (by decide)])
  set σ8 := setR σ7 18 (σ7 18 + 1 * σ7 16)
  have a9 := addCopies_spec (w := w) (14 : Fin 62) 18 24 (by decide) (by decide) (by decide) 2 σ8 pos (by simp [σ8, σ7, σ6, setR_other, h5z 24 (by decide)])
  set σ9 := setR σ8 18 (σ8 18 + 2 * σ8 14)
  have a10 := addCopies_spec (w := w) (14 : Fin 62) 19 24 (by decide) (by decide) (by decide) 1 σ9 pos (by simp [σ9, σ8, σ7, σ6, setR_other, h5z 24 (by decide)])
  set σ10 := setR σ9 19 (σ9 19 + 1 * σ9 14)
  have h10z : ZeroFrom 20 σ10 := fun j hj => by
    simp only [σ10, σ9, σ8, σ7, σ6,
      setR_ne (by omega : j.val ≠ (19 : Fin 62).val),
      setR_ne (by omega : j.val ≠ (18 : Fin 62).val),
      setR_ne (by omega : j.val ≠ (17 : Fin 62).val)]
    exact h5z j (by omega)
  have h10lo : ∀ j : Fin 62, j.val < 12 → σ10 j = ρ j := fun j hj => by
    simp only [σ10, σ9, σ8, σ7, σ6,
      setR_ne (by omega : j.val ≠ (19 : Fin 62).val),
      setR_ne (by omega : j.val ≠ (18 : Fin 62).val),
      setR_ne (by omega : j.val ≠ (17 : Fin 62).val)]
    exact h5lo j hj
  have hseq1 := runs_seq a6 (runs_seq a7 (runs_seq a8 (runs_seq a9 a10)))
  have hseq := runs_seq a1 (runs_seq a2 (runs_seq a3 (runs_seq a4 (runs_seq a5 hseq1))))
  simp only [List.nil_append] at hseq
  have r1 : σ1 rRb = ρ rRb := h1lo rRb hRb
  have r2 : σ2 rW = ρ rW := h2lo rW hW
  have r3 : σ3 rE = ρ rE := h3lo rE hE
  have r4 : σ4 rP = ρ rP := h4lo rP hP
  have r6 : σ6 14 = ρ rW := by simp [σ6, setR_other, h5_14]
  have r7 : σ7 16 = ρ rP := by simp [σ7, σ6, setR_other, h5_16]
  have r8 : σ8 14 = ρ rW := by simp [σ8, σ7, σ6, setR_other, h5_14]
  have r9 : σ9 14 = ρ rW := by simp [σ9, σ8, σ7, σ6, setR_other, h5_14]
  rw [r1, r2, r3, r4, h5_16, r6, r7, r8, r9] at hseq
  refine ⟨σ10, h10z, h10lo, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, runs_mono (by omega) hseq⟩
  · simp [σ10, σ9, σ8, σ7, σ6, setR_other, h5_12]
  · simp [σ10, σ9, σ8, σ7, σ6, setR_other, h5_13]
  · simp [σ10, σ9, σ8, σ7, σ6, setR_other, h5_14]
  · simp [σ10, σ9, σ8, σ7, σ6, setR_other, h5_15]
  · simp [σ10, σ9, σ8, σ7, σ6, setR_other, h5_16]
  · simp [σ10, σ9, σ8, σ7, σ6, setR_other, setR_same, h5z 17 (by decide), h5_16, h5_14]
  · simp [σ10, σ9, σ8, σ7, σ6, setR_other, setR_same, h5z 18 (by decide), h5_16, h5_14]
  · simp [σ10, σ9, σ8, σ7, σ6, setR_other, setR_same, h5z 19 (by decide), h5_14]

/-- Compute live wires for bit index `k = ρ 19`: `20 := p + k`, `21 := p + W + k`. -/
private def nrLivePtrs61 : Stmt 61 :=
  .seq (addCopies 16 20 24 1)
  (.seq (addCopies 19 20 24 1)
  (.seq (addCopies 17 21 24 1)
        (addCopies 19 21 24 1)))

private theorem nrLivePtrs61_spec {m : Nat} {w : List OutSym}
    (p W k : Nat) (ρ : Regs 61) (pos : Nat)
    (h16 : ρ 16 = p) (h17 : ρ 17 = p + W) (h19 : ρ 19 = k)
    (h20 : ρ 20 = 0) (h21 : ρ 21 = 0) (h24 : ρ 24 = 0)
    (hpW : p + W ≤ m) (hk : k ≤ m) :
    Runs w nrLivePtrs61 ρ pos
      (setR (setR ρ 20 (p + k)) 21 (p + W + k)) pos (64 * m + 44) [] := by
  have a1 := addCopies_spec (w := w) (16 : Fin 62) 20 24 (by decide) (by decide) (by decide) 1 ρ pos h24
  set σ1 := setR ρ 20 (ρ 20 + 1 * ρ 16)
  have a2 := addCopies_spec (w := w) (19 : Fin 62) 20 24 (by decide) (by decide) (by decide) 1 σ1 pos (by simp [σ1, setR_other, h24])
  set σ2 := setR σ1 20 (σ1 20 + 1 * σ1 19)
  have a3 := addCopies_spec (w := w) (17 : Fin 62) 21 24 (by decide) (by decide) (by decide) 1 σ2 pos (by simp [σ2, σ1, setR_other, h24])
  set σ3 := setR σ2 21 (σ2 21 + 1 * σ2 17)
  have a4 := addCopies_spec (w := w) (19 : Fin 62) 21 24 (by decide) (by decide) (by decide) 1 σ3 pos (by simp [σ3, σ2, σ1, setR_other, h24])
  set σ4 := setR σ3 21 (σ3 21 + 1 * σ3 19)
  have h4eq : σ4 = setR (setR ρ 20 (p + k)) 21 (p + W + k) := by
    funext r
    by_cases r21 : r = 21
    · subst r21; simp [σ4, σ3, σ2, σ1, setR_other, setR_same, h21, h17, h19]
    rw [setR_other _ _ r21]
    by_cases r20 : r = 20
    · subst r20; simp [σ4, σ3, σ2, σ1, setR_other, setR_same, h20, h16, h19]
    rw [setR_other _ _ r20]
    simp only [σ4, σ3, σ2, σ1, setR_other _ _ r21, setR_other _ _ r20]
  rw [h4eq] at a4
  have hseq := runs_seq a1 (runs_seq a2 (runs_seq a3 a4))
  simp only [List.nil_append] at hseq
  have r1 : σ1 19 = k := by simp [σ1, setR_other, h19]
  have r2 : σ2 17 = p + W := by simp [σ2, σ1, setR_other, h17]
  have r3 : σ3 19 = k := by simp [σ3, σ2, σ1, setR_other, h19]
  rw [h16, r1, r2, r3] at hseq
  exact runs_mono (by omega) hseq

/-- Gate-emission body for one forward `nrFwdG` step at live wires `20 = p + k`, `21 = p + W + k`. -/
private def nrFwdBody61 : Stmt 61 :=
  .seq (call25On61 (emitXOff 8 0))
  (.seq (shiftStmt 12 (emitCappedPowLeAt 4 0 9 2 3 6))
  (.seq (call25On61 (emitXOff 9 0))
  (.seq (call25On61 (emitCXOff 9 8 0 0))
        (call25On61 (emitXOff 9 0)))))

private theorem nrFwdBody61_spec {m : Nat} {w : List OutSym}
    (Nb W e p k : Nat) (σ : Regs 61) (pos : Nat)
    (hz : ZeroFrom 24 σ)
    (h12 : σ 12 = Nb) (h14 : σ 14 = W) (h15 : σ 15 = e)
    (h16 : σ 16 = p) (h18 : σ 18 = p + 2 * W)
    (h20 : σ 20 = p + k) (h21 : σ 21 = p + W + k)
    (hkW : k < W) (hWpos : 1 ≤ W) (hNbm : Nb + W ≤ m)
    (hPm : p + nrSize W e ≤ m) (hNbP : Out Nb W p (nrSize W e)) :
    Runs w nrFwdBody61 σ pos σ pos (cpAtCost W e m + 762 * m + 220)
      (encodeQuantumGates (compile m
        ([.x (p + k)] ++
         cappedPowLeG p Nb (p + W + k) W e (p + 2 * W) ++
         [.x (p + W + k), .cx (p + W + k) (p + k), .x (p + W + k)]))) := by
  have hnrSz : nrSize W e = 2 * W + cpLeSize W e := rfl
  let τ25 : Regs 25 := fun i => σ (shiftReg 12 49 (liftReg (by decide : 25 ≤ 49) i))
  have hτ25z : ZeroFrom 14 τ25 := fun i hi => hz _ (by simp [shiftReg, liftReg]; omega)
  have hτ8 : τ25 8 = p + k := h20
  have hτ9 : τ25 9 = p + W + k := h21
  have s1_25 := emitXOff_spec (m := m) (w := w) 8 (by decide) 0 τ25 pos hτ25z (by rw [hτ8]; omega)
  simp only [hτ8, Nat.add_zero] at s1_25
  have s1 := runs_call25On61 s1_25 σ (fun _ => rfl)
  let τ49 : Regs 49 := fun i => σ (shiftReg 12 49 i)
  have hτ49z : ZeroFrom 12 τ49 := fun i hi => hz _ (by simp [shiftReg]; omega)
  have h49_4 : τ49 4 = p := h16; have h49_0 : τ49 0 = Nb := h12; have h49_9 : τ49 9 = p + W + k := h21
  have h49_2 : τ49 2 = W := h14; have h49_3 : τ49 3 = e := h15; have h49_6 : τ49 6 = p + 2 * W := h18
  have s2_49 := emitCappedPowLeAt_spec (m := m) (w := w) 4 0 9 2 3 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    τ49 pos hτ49z
    (by rw [h49_2]; exact hWpos)
    (by rw [h49_4, h49_2]; omega)
    (by rw [h49_0, h49_2]; exact hNbm)
    (by rw [h49_9]; omega)
    (by rw [h49_6, h49_2, h49_3]; omega)
    (by rw [h49_4, h49_2, h49_6]; left; omega)
    (by rw [h49_0, h49_2, h49_6, h49_3]; unfold Out at hNbP ⊢
        rcases hNbP with h | h
        · left; omega
        · right; omega)
    (by rw [h49_9, h49_6]; left; omega)
  simp only [h49_4, h49_0, h49_9, h49_2, h49_3, h49_6] at s2_49
  have s2 := runs_shiftStmt_self s2_49 σ (fun _ => rfl)
  have s3_25 := emitXOff_spec (m := m) (w := w) 9 (by decide) 0 τ25 pos hτ25z (by rw [hτ9]; omega)
  simp only [hτ9, Nat.add_zero] at s3_25
  have s3 := runs_call25On61 s3_25 σ (fun _ => rfl)
  have s4_25 := emitCXOff_spec (m := m) (w := w) 9 8 (by decide) (by decide) 0 0 τ25 pos hτ25z
    (by rw [hτ9]; omega) (by rw [hτ8]; omega) (by rw [hτ9, hτ8]; omega)
  simp only [hτ9, hτ8, Nat.add_zero] at s4_25
  have s4 := runs_call25On61 s4_25 σ (fun _ => rfl)
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 s3)))
  simp only [← encodeQuantumGates_compile_append, List.singleton_append] at hseq
  have hout :
      AG.x (p + k) :: (cappedPowLeG p Nb (p + W + k) W e (p + 2 * W) ++
        [AG.x (p + W + k), AG.cx (p + W + k) (p + k), AG.x (p + W + k)]) =
      [.x (p + k)] ++ cappedPowLeG p Nb (p + W + k) W e (p + 2 * W) ++
        [.x (p + W + k), .cx (p + W + k) (p + k), .x (p + W + k)] := by
    simp only [List.cons_append, List.nil_append]
  rw [hout] at hseq
  exact runs_mono (by unfold cpAtCost; omega) hseq

/-- One forward step of `nrFwdG`: dec k; compute live wires; emit body; zero live wires. -/
private def nrFwdStep61 : Stmt 61 :=
  .seq (.dec 19)
  (.seq nrLivePtrs61
  (.seq nrFwdBody61
  (.seq (zeroReg 20)
        (zeroReg 21))))

private theorem nrFwdStep61_spec {m : Nat} {w : List OutSym}
    (Nb W e p k : Nat) (ρ : Regs 61) (pos : Nat)
    (hz : ZeroFrom 20 ρ)
    (h12 : ρ 12 = Nb) (h14 : ρ 14 = W) (h15 : ρ 15 = e)
    (h16 : ρ 16 = p) (h17 : ρ 17 = p + W) (h18 : ρ 18 = p + 2 * W)
    (h19 : ρ 19 = k + 1)
    (hkW : k < W) (hWpos : 1 ≤ W) (hNbm : Nb + W ≤ m)
    (hPm : p + nrSize W e ≤ m) (hNbP : Out Nb W p (nrSize W e)) :
    Runs w nrFwdStep61 ρ pos (setR ρ 19 k) pos (cpAtCost W e m + 840 * m + 270)
      (encodeQuantumGates (compile m
        ([.x (p + k)] ++
         cappedPowLeG p Nb (p + W + k) W e (p + 2 * W) ++
         [.x (p + W + k), .cx (p + W + k) (p + k), .x (p + W + k)]))) := by
  have hnrSz : nrSize W e = 2 * W + cpLeSize W e := rfl
  have s0 : Runs w (.dec 19) ρ pos (setR ρ 19 (ρ 19 - 1)) pos 2 [] := ⟨2, Nat.le_refl _, Exec.dec 19 ρ pos⟩
  have hd : setR ρ 19 (ρ 19 - 1) = setR ρ 19 k := by rw [h19]; rfl
  rw [hd] at s0
  set ρ1 := setR ρ 19 k
  have s1 := nrLivePtrs61_spec (m := m) (w := w) p W k ρ1 pos
    (by simp [ρ1, setR_other, h16]) (by simp [ρ1, setR_other, h17]) (by simp [ρ1, setR_same])
    (by simp [ρ1, setR_other, hz 20 (by decide)]) (by simp [ρ1, setR_other, hz 21 (by decide)])
    (by simp [ρ1, setR_other, hz 24 (by decide)]) (by omega) (by omega)
  set σ := setR (setR ρ1 20 (p + k)) 21 (p + W + k)
  have hσz : ZeroFrom 24 σ := fun r hr => by
    simp only [σ, ρ1,
      setR_ne (by omega : r.val ≠ (21 : Fin 62).val),
      setR_ne (by omega : r.val ≠ (20 : Fin 62).val),
      setR_ne (by omega : r.val ≠ (19 : Fin 62).val)]
    exact hz r (by omega)
  have s2 := nrFwdBody61_spec (m := m) (w := w) Nb W e p k σ pos hσz
    (by simp [σ, ρ1, setR_other, h12]) (by simp [σ, ρ1, setR_other, h14])
    (by simp [σ, ρ1, setR_other, h15]) (by simp [σ, ρ1, setR_other, h16])
    (by simp [σ, ρ1, setR_other, h18]) (by simp [σ, setR_other, setR_same]) (by simp [σ, setR_same])
    hkW hWpos hNbm hPm hNbP
  have z1 := zeroReg_run (w := w) (20 : Fin 62) σ pos
  set σ1 := setR σ 20 0
  have z2 := zeroReg_run (w := w) (21 : Fin 62) σ1 pos
  have hfin : setR σ1 21 0 = ρ1 := by
    funext r
    by_cases r21 : r = 21; · subst r21; simp [setR_same, ρ1, setR_other, hz 21 (by decide)]
    rw [setR_other _ _ r21]
    by_cases r20 : r = 20; · subst r20; simp [σ1, setR_same, ρ1, setR_other, hz 20 (by decide)]
    simp [σ1, σ, setR_other, r21, r20]
  rw [hfin] at z2
  have hseq := runs_seq s0 (runs_seq s1 (runs_seq s2 (runs_seq z1 z2)))
  simp only [List.nil_append, List.append_nil] at hseq
  have hσ20 : σ 20 = p + k := by simp [σ, setR_other, setR_same]
  have hσ1_21 : σ1 21 = p + W + k := by simp [σ1, σ, setR_other, setR_same]
  rw [hσ20, hσ1_21] at hseq
  exact runs_mono (by omega) hseq

/-- Forward `nrFwdG` loop: while `19 ≠ 0` do `nrFwdStep61`. -/
private def nrFwdLoop61 : Stmt 61 :=
  .whileNZ 19 nrFwdStep61

private theorem nrFwdLoop61_spec {m : Nat} {w : List OutSym}
    (Nb W e p : Nat) : ∀ (k : Nat) (ρ : Regs 61) (pos : Nat),
    k ≤ W → ZeroFrom 20 ρ →
    ρ 12 = Nb → ρ 14 = W → ρ 15 = e →
    ρ 16 = p → ρ 17 = p + W → ρ 18 = p + 2 * W → ρ 19 = k →
    1 ≤ W → Nb + W ≤ m → p + nrSize W e ≤ m → Out Nb W p (nrSize W e) →
    Runs w nrFwdLoop61 ρ pos (setR ρ 19 0) pos (k * (cpAtCost W e m + 840 * m + 280) + 2)
      (encodeQuantumGates (compile m (nrFwdG Nb W e p k)))
  | 0, ρ, pos, _, _, _, _, _, _, _, _, h19, _, _, _, _ => by
    have hEq : setR ρ 19 0 = ρ := by
      funext r; by_cases h : r = 19
      · subst h; simp [setR_same, h19]
      · rw [setR_other _ _ h]
    rw [hEq]
    have hnil : encodeQuantumGates (compile m (nrFwdG Nb W e p 0)) = [] := rfl
    rw [hnil, Nat.zero_mul, Nat.zero_add]
    exact ⟨2, Nat.le_refl _, Exec.whileZ h19⟩
  | k + 1, ρ, pos, hkW, hz, h12, h14, h15, h16, h17, h18, h19, hWpos, hNbm, hPm, hNbP => by
    have s1 := nrFwdStep61_spec (m := m) (w := w) Nb W e p k ρ pos hz
      h12 h14 h15 h16 h17 h18 h19 (by omega) hWpos hNbm hPm hNbP
    set ρ1 := setR ρ 19 k
    have h1z : ZeroFrom 20 ρ1 := fun r hr => by
      rw [show ρ1 r = ρ r from setR_ne (by omega : r.val ≠ (19 : Fin 62).val)]; exact hz r hr
    have hrec := nrFwdLoop61_spec (m := m) (w := w) Nb W e p k ρ1 pos (by omega) h1z
      (by simp [ρ1, setR_other, h12]) (by simp [ρ1, setR_other, h14])
      (by simp [ρ1, setR_other, h15]) (by simp [ρ1, setR_other, h16])
      (by simp [ρ1, setR_other, h17]) (by simp [ρ1, setR_other, h18])
      (by simp [ρ1, setR_same]) hWpos hNbm hPm hNbP
    have hfin : setR ρ1 19 0 = setR ρ 19 0 := by
      funext r; by_cases h : r = 19
      · subst h; simp [setR_same]
      · simp [ρ1, setR_other, h]
    rw [hfin] at hrec
    rcases s1 with ⟨c1, hc1, e1⟩
    rcases hrec with ⟨c2, hc2, e2⟩
    have hout : encodeQuantumGates (compile m
        ([.x (p + k)] ++ cappedPowLeG p Nb (p + W + k) W e (p + 2 * W) ++
         [.x (p + W + k), .cx (p + W + k) (p + k), .x (p + W + k)])) ++
      encodeQuantumGates (compile m (nrFwdG Nb W e p k)) =
      encodeQuantumGates (compile m (nrFwdG Nb W e p (k + 1))) := by
      rw [← encodeQuantumGates_compile_append]; rfl
    rw [← hout]
    refine ⟨c1 + c2 + 4, ?_, Exec.whileS (by omega) e1 e2⟩
    rw [Nat.succ_mul]; omega

/-- Gate-emission body for one reverse `nrFwdG` step at live wires `20 = p + j`, `21 = p + W + j`. -/
private def nrRevBody61 : Stmt 61 :=
  .seq (call25On61 (emitXOff 9 0))
  (.seq (call25On61 (emitCXOff 9 8 0 0))
  (.seq (call25On61 (emitXOff 9 0))
  (.seq (shiftStmt 12 (emitCappedPowLeAt 4 0 9 2 3 6))
        (call25On61 (emitXOff 8 0)))))

private theorem nrRevBody61_spec {m : Nat} {w : List OutSym}
    (Nb W e p j : Nat) (σ : Regs 61) (pos : Nat)
    (hz : ZeroFrom 24 σ)
    (h12 : σ 12 = Nb) (h14 : σ 14 = W) (h15 : σ 15 = e)
    (h16 : σ 16 = p) (h18 : σ 18 = p + 2 * W)
    (h20 : σ 20 = p + j) (h21 : σ 21 = p + W + j)
    (hjW : j < W) (hWpos : 1 ≤ W) (hNbm : Nb + W ≤ m)
    (hPm : p + nrSize W e ≤ m) (hNbP : Out Nb W p (nrSize W e)) :
    Runs w nrRevBody61 σ pos σ pos (cpAtCost W e m + 762 * m + 220)
      (encodeQuantumGates (compile m
        ([.x (p + W + j), .cx (p + W + j) (p + j), .x (p + W + j)] ++
         (cappedPowLeG p Nb (p + W + j) W e (p + 2 * W)).reverse ++
         [.x (p + j)]))) := by
  have hnrSz : nrSize W e = 2 * W + cpLeSize W e := rfl
  let τ25 : Regs 25 := fun i => σ (shiftReg 12 49 (liftReg (by decide : 25 ≤ 49) i))
  have hτ25z : ZeroFrom 14 τ25 := fun i hi => hz _ (by simp [shiftReg, liftReg]; omega)
  have hτ8 : τ25 8 = p + j := h20
  have hτ9 : τ25 9 = p + W + j := h21
  have s1_25 := emitXOff_spec (m := m) (w := w) 9 (by decide) 0 τ25 pos hτ25z (by rw [hτ9]; omega)
  simp only [hτ9, Nat.add_zero] at s1_25
  have s1 := runs_call25On61 s1_25 σ (fun _ => rfl)
  have s2_25 := emitCXOff_spec (m := m) (w := w) 9 8 (by decide) (by decide) 0 0 τ25 pos hτ25z
    (by rw [hτ9]; omega) (by rw [hτ8]; omega) (by rw [hτ9, hτ8]; omega)
  simp only [hτ9, hτ8, Nat.add_zero] at s2_25
  have s2 := runs_call25On61 s2_25 σ (fun _ => rfl)
  let τ49 : Regs 49 := fun i => σ (shiftReg 12 49 i)
  have hτ49z : ZeroFrom 12 τ49 := fun i hi => hz _ (by simp [shiftReg]; omega)
  have h49_4 : τ49 4 = p := h16; have h49_0 : τ49 0 = Nb := h12; have h49_9 : τ49 9 = p + W + j := h21
  have h49_2 : τ49 2 = W := h14; have h49_3 : τ49 3 = e := h15; have h49_6 : τ49 6 = p + 2 * W := h18
  have s4_49 := emitCappedPowLeAt_spec (m := m) (w := w) 4 0 9 2 3 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    τ49 pos hτ49z
    (by rw [h49_2]; exact hWpos)
    (by rw [h49_4, h49_2]; omega)
    (by rw [h49_0, h49_2]; exact hNbm)
    (by rw [h49_9]; omega)
    (by rw [h49_6, h49_2, h49_3]; omega)
    (by rw [h49_4, h49_2, h49_6]; left; omega)
    (by rw [h49_0, h49_2, h49_6, h49_3]; unfold Out at hNbP ⊢
        rcases hNbP with h | h
        · left; omega
        · right; omega)
    (by rw [h49_9, h49_6]; left; omega)
  simp only [h49_4, h49_0, h49_9, h49_2, h49_3, h49_6] at s4_49
  have s4 := runs_shiftStmt_self s4_49 σ (fun _ => rfl)
  have s5_25 := emitXOff_spec (m := m) (w := w) 8 (by decide) 0 τ25 pos hτ25z (by rw [hτ8]; omega)
  simp only [hτ8, Nat.add_zero] at s5_25
  have s5 := runs_call25On61 s5_25 σ (fun _ => rfl)
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s1 (runs_seq s4 s5)))
  simp only [← encodeQuantumGates_compile_append, List.singleton_append] at hseq
  have hout :
      AG.x (p + W + j) :: AG.cx (p + W + j) (p + j) :: AG.x (p + W + j) ::
        (cappedPowLeG p Nb (p + W + j) W e (p + 2 * W) ++ [AG.x (p + j)]) =
      [.x (p + W + j), .cx (p + W + j) (p + j), .x (p + W + j)] ++
        (cappedPowLeG p Nb (p + W + j) W e (p + 2 * W)).reverse ++ [.x (p + j)] := by
    rw [cappedPowLeG_reverse]; simp only [List.cons_append, List.nil_append]
  rw [hout] at hseq
  exact runs_mono (by unfold cpAtCost; omega) hseq

/-- One reverse step of `nrFwdG`: compute live wires; emit rev body; zero live wires; inc j (19); dec rem (22). -/
private def nrRevStep61 : Stmt 61 :=
  .seq nrLivePtrs61
  (.seq nrRevBody61
  (.seq (zeroReg 20)
  (.seq (zeroReg 21)
  (.seq (.inc 19)
        (.dec 22)))))

private theorem nrRevStep61_spec {m : Nat} {w : List OutSym}
    (Nb W e p j c : Nat) (ρ : Regs 61) (pos : Nat)
    (hz : ZeroFrom 23 ρ) (h20 : ρ 20 = 0) (h21 : ρ 21 = 0)
    (h12 : ρ 12 = Nb) (h14 : ρ 14 = W) (h15 : ρ 15 = e)
    (h16 : ρ 16 = p) (h17 : ρ 17 = p + W) (h18 : ρ 18 = p + 2 * W)
    (h19 : ρ 19 = j) (h22 : ρ 22 = c + 1)
    (hjW : j < W) (hWpos : 1 ≤ W) (hNbm : Nb + W ≤ m)
    (hPm : p + nrSize W e ≤ m) (hNbP : Out Nb W p (nrSize W e)) :
    Runs w nrRevStep61 ρ pos (setR (setR ρ 19 (j + 1)) 22 c) pos (cpAtCost W e m + 840 * m + 275)
      (encodeQuantumGates (compile m
        ([.x (p + W + j), .cx (p + W + j) (p + j), .x (p + W + j)] ++
         (cappedPowLeG p Nb (p + W + j) W e (p + 2 * W)).reverse ++
         [.x (p + j)]))) := by
  have hnrSz : nrSize W e = 2 * W + cpLeSize W e := rfl
  have s1 := nrLivePtrs61_spec (m := m) (w := w) p W j ρ pos
    h16 h17 h19 h20 h21 (hz 24 (by decide)) (by omega) (by omega)
  set σ := setR (setR ρ 20 (p + j)) 21 (p + W + j)
  have hσz : ZeroFrom 24 σ := fun r hr => by
    simp only [σ,
      setR_ne (by omega : r.val ≠ (21 : Fin 62).val),
      setR_ne (by omega : r.val ≠ (20 : Fin 62).val)]
    exact hz r (by omega)
  have s2 := nrRevBody61_spec (m := m) (w := w) Nb W e p j σ pos hσz
    (by simp [σ, setR_other, h12]) (by simp [σ, setR_other, h14])
    (by simp [σ, setR_other, h15]) (by simp [σ, setR_other, h16])
    (by simp [σ, setR_other, h18]) (by simp [σ, setR_other, setR_same]) (by simp [σ, setR_same])
    hjW hWpos hNbm hPm hNbP
  have z1 := zeroReg_run (w := w) (20 : Fin 62) σ pos
  set σ1 := setR σ 20 0
  have z2 := zeroReg_run (w := w) (21 : Fin 62) σ1 pos
  have hrest : setR σ1 21 0 = ρ := by
    funext r
    by_cases r21 : r = 21; · subst r21; simp [setR_same, h21]
    rw [setR_other _ _ r21]
    by_cases r20 : r = 20; · subst r20; simp [σ1, setR_same, h20]
    simp [σ1, σ, setR_other, r21, r20]
  rw [hrest] at z2
  have s3 : Runs w (.inc 19) ρ pos (setR ρ 19 (ρ 19 + 1)) pos 1 [] := ⟨1, Nat.le_refl _, Exec.inc 19 ρ pos⟩
  have hinc : setR ρ 19 (ρ 19 + 1) = setR ρ 19 (j + 1) := by rw [h19]
  rw [hinc] at s3
  set ρ1 := setR ρ 19 (j + 1)
  have s4 : Runs w (.dec 22) ρ1 pos (setR ρ1 22 (ρ1 22 - 1)) pos 2 [] := ⟨2, Nat.le_refl _, Exec.dec 22 ρ1 pos⟩
  have hdec : setR ρ1 22 (ρ1 22 - 1) = setR ρ1 22 c := by
    have : ρ1 22 = c + 1 := by simp [ρ1, setR_other, h22]
    rw [this]; rfl
  rw [hdec] at s4
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq z1 (runs_seq z2 (runs_seq s3 s4))))
  simp only [List.nil_append, List.append_nil] at hseq
  have hσ20 : σ 20 = p + j := by simp [σ, setR_other, setR_same]
  have hσ1_21 : σ1 21 = p + W + j := by simp [σ1, σ, setR_other, setR_same]
  rw [hσ20, hσ1_21] at hseq
  exact runs_mono (by omega) hseq

private def nrRevStepsG (Nb W e p : Nat) (j : Nat) : Nat → List AG
  | 0 => []
  | c + 1 =>
      ([.x (p + W + j), .cx (p + W + j) (p + j), .x (p + W + j)] ++
       (cappedPowLeG p Nb (p + W + j) W e (p + 2 * W)).reverse ++
       [.x (p + j)]) ++
      nrRevStepsG Nb W e p (j + 1) c

private theorem nrFwdG_rev_append_nrRevStepsG (Nb W e p : Nat) :
    ∀ c j, (nrFwdG Nb W e p j).reverse ++ nrRevStepsG Nb W e p j c =
      (nrFwdG Nb W e p (j + c)).reverse
  | 0, j => by simp [nrRevStepsG]
  | c + 1, j => by
    unfold nrRevStepsG
    rw [← List.append_assoc]
    have hstep : (nrFwdG Nb W e p j).reverse ++
        ([.x (p + W + j), .cx (p + W + j) (p + j), .x (p + W + j)] ++
         (cappedPowLeG p Nb (p + W + j) W e (p + 2 * W)).reverse ++ [.x (p + j)]) =
        (nrFwdG Nb W e p (j + 1)).reverse := by
      have hunf : nrFwdG Nb W e p (j + 1) =
          [.x (p + j)] ++ cappedPowLeG p Nb (p + W + j) W e (p + 2 * W) ++
          [.x (p + W + j), .cx (p + W + j) (p + j), .x (p + W + j)] ++ nrFwdG Nb W e p j := rfl
      rw [hunf]
      simp only [List.reverse_append, List.reverse_cons, List.nil_append,
        List.append_assoc, List.cons_append]
    rw [hstep, nrFwdG_rev_append_nrRevStepsG Nb W e p c (j + 1)]
    exact congrArg (fun x => (nrFwdG Nb W e p x).reverse) (by omega)

/-- Reverse `nrFwdG` loop: while `22 ≠ 0` do `nrRevStep61`. -/
private def nrRevLoop61 : Stmt 61 :=
  .whileNZ 22 nrRevStep61

private theorem nrRevLoop61_spec {m : Nat} {w : List OutSym}
    (Nb W e p : Nat) : ∀ (c j : Nat) (ρ : Regs 61) (pos : Nat),
    j + c = W → ZeroFrom 23 ρ → ρ 20 = 0 → ρ 21 = 0 →
    ρ 12 = Nb → ρ 14 = W → ρ 15 = e →
    ρ 16 = p → ρ 17 = p + W → ρ 18 = p + 2 * W → ρ 19 = j → ρ 22 = c →
    1 ≤ W → Nb + W ≤ m → p + nrSize W e ≤ m → Out Nb W p (nrSize W e) →
    Runs w nrRevLoop61 ρ pos (setR (setR ρ 19 W) 22 0) pos
      (c * (cpAtCost W e m + 840 * m + 285) + 2)
      (encodeQuantumGates (compile m (nrRevStepsG Nb W e p j c)))
  | 0, j, ρ, pos, hjc, _, _, _, _, _, _, _, _, _, h19, h22, _, _, _, _ => by
    have hjW : j = W := by omega
    subst hjW
    have hEq : setR (setR ρ 19 j) 22 0 = ρ := by
      funext r
      by_cases h : r = 22; · subst h; simp [setR_same, h22]
      rw [setR_other _ _ h]
      by_cases h : r = 19; · subst h; simp [setR_same, h19]
      rw [setR_other _ _ h]
    rw [hEq]
    have hnil : encodeQuantumGates (compile m (nrRevStepsG Nb j e p j 0)) = [] := rfl
    rw [hnil, Nat.zero_mul, Nat.zero_add]
    exact ⟨2, Nat.le_refl _, Exec.whileZ h22⟩
  | c + 1, j, ρ, pos, hjc, hz, h20, h21, h12, h14, h15, h16, h17, h18, h19, h22, hWpos, hNbm, hPm, hNbP => by
    have s1 := nrRevStep61_spec (m := m) (w := w) Nb W e p j c ρ pos hz h20 h21
      h12 h14 h15 h16 h17 h18 h19 h22 (by omega) hWpos hNbm hPm hNbP
    set ρ1 := setR (setR ρ 19 (j + 1)) 22 c
    have h1z : ZeroFrom 23 ρ1 := fun r hr => by
      simp only [ρ1, setR_ne (by omega : r.val ≠ (22 : Fin 62).val),
        setR_ne (by omega : r.val ≠ (19 : Fin 62).val)]
      exact hz r hr
    have hrec := nrRevLoop61_spec (m := m) (w := w) Nb W e p c (j + 1) ρ1 pos (by omega) h1z
      (by simp [ρ1, setR_other, h20]) (by simp [ρ1, setR_other, h21])
      (by simp [ρ1, setR_other, h12]) (by simp [ρ1, setR_other, h14])
      (by simp [ρ1, setR_other, h15]) (by simp [ρ1, setR_other, h16])
      (by simp [ρ1, setR_other, h17]) (by simp [ρ1, setR_other, h18])
      (by simp [ρ1, setR_other, setR_same]) (by simp [ρ1, setR_same])
      hWpos hNbm hPm hNbP
    have hfin : setR (setR ρ1 19 W) 22 0 = setR (setR ρ 19 W) 22 0 := by
      funext r
      by_cases h : r = 22; · subst h; simp [setR_same]
      rw [setR_other _ _ h, setR_other _ _ h]
      by_cases h : r = 19; · subst h; simp [setR_same]
      rw [setR_other _ _ h, setR_other _ _ h]
      simp [ρ1, setR_other, *]
    rw [hfin] at hrec
    rcases s1 with ⟨c1, hc1, e1⟩
    rcases hrec with ⟨c2, hc2, e2⟩
    have hout : encodeQuantumGates (compile m
        ([.x (p + W + j), .cx (p + W + j) (p + j), .x (p + W + j)] ++
         (cappedPowLeG p Nb (p + W + j) W e (p + 2 * W)).reverse ++ [.x (p + j)])) ++
      encodeQuantumGates (compile m (nrRevStepsG Nb W e p (j + 1) c)) =
      encodeQuantumGates (compile m (nrRevStepsG Nb W e p j (c + 1))) := by
      rw [← encodeQuantumGates_compile_append]; rfl
    rw [← hout]
    refine ⟨c1 + c2 + 4, ?_, Exec.whileS (by omega) e1 e2⟩
    rw [Nat.succ_mul]; omega

/-- Zero working registers 12..19 after `emitNthRootCleanAt61`. -/
private def nrTear61 : Stmt 61 :=
  .seq (zeroReg 12)
  (.seq (zeroReg 13)
  (.seq (zeroReg 14)
  (.seq (zeroReg 15)
  (.seq (zeroReg 16)
  (.seq (zeroReg 17)
  (.seq (zeroReg 18)
        (zeroReg 19)))))))

private theorem nrTear61_spec {m : Nat} {w : List OutSym} (ρ ρ0 : Regs 61) (pos : Nat)
    (hz0 : ZeroFrom 12 ρ0) (hz : ZeroFrom 20 ρ)
    (hlo : ∀ j : Fin 62, j.val < 12 → ρ j = ρ0 j)
    (h12 : ρ 12 ≤ m) (h13 : ρ 13 ≤ m) (h14 : ρ 14 ≤ m) (h15 : ρ 15 ≤ m)
    (h16 : ρ 16 ≤ m) (h17 : ρ 17 ≤ m) (h18 : ρ 18 ≤ m) (h19 : ρ 19 ≤ m) :
    Runs w nrTear61 ρ pos ρ0 pos (48 * m + 20) [] := by
  have t12 := zeroReg_run (w := w) (12 : Fin 62) ρ pos; set σ12 := setR ρ 12 0
  have t13 := zeroReg_run (w := w) (13 : Fin 62) σ12 pos; set σ13 := setR σ12 13 0
  have t14 := zeroReg_run (w := w) (14 : Fin 62) σ13 pos; set σ14 := setR σ13 14 0
  have t15 := zeroReg_run (w := w) (15 : Fin 62) σ14 pos; set σ15 := setR σ14 15 0
  have t16 := zeroReg_run (w := w) (16 : Fin 62) σ15 pos; set σ16 := setR σ15 16 0
  have t17 := zeroReg_run (w := w) (17 : Fin 62) σ16 pos; set σ17 := setR σ16 17 0
  have t18 := zeroReg_run (w := w) (18 : Fin 62) σ17 pos; set σ18 := setR σ17 18 0
  have t19 := zeroReg_run (w := w) (19 : Fin 62) σ18 pos; set σ19 := setR σ18 19 0
  have hSeq := runs_seq t12 (runs_seq t13 (runs_seq t14 (runs_seq t15
    (runs_seq t16 (runs_seq t17 (runs_seq t18 t19))))))
  simp only [List.nil_append] at hSeq
  have hEq : σ19 = ρ0 := by
    funext j
    by_cases hj : j.val < 12
    · simp only [σ19, σ18, σ17, σ16, σ15, σ14, σ13, σ12,
        setR_ne (by omega : j.val ≠ (19 : Fin 62).val), setR_ne (by omega : j.val ≠ (18 : Fin 62).val),
        setR_ne (by omega : j.val ≠ (17 : Fin 62).val), setR_ne (by omega : j.val ≠ (16 : Fin 62).val),
        setR_ne (by omega : j.val ≠ (15 : Fin 62).val), setR_ne (by omega : j.val ≠ (14 : Fin 62).val),
        setR_ne (by omega : j.val ≠ (13 : Fin 62).val), setR_ne (by omega : j.val ≠ (12 : Fin 62).val)]
      exact hlo j hj
    · rw [hz0 j (by omega)]
      by_cases j19 : j = 19; · subst j19; simp [σ19, setR_same]
      by_cases j18 : j = 18; · subst j18; simp [σ19, σ18, setR_other, setR_same]
      by_cases j17 : j = 17; · subst j17; simp [σ19, σ18, σ17, setR_other, setR_same]
      by_cases j16 : j = 16; · subst j16; simp [σ19, σ18, σ17, σ16, setR_other, setR_same]
      by_cases j15 : j = 15; · subst j15; simp [σ19, σ18, σ17, σ16, σ15, setR_other, setR_same]
      by_cases j14 : j = 14; · subst j14; simp [σ19, σ18, σ17, σ16, σ15, σ14, setR_other, setR_same]
      by_cases j13 : j = 13; · subst j13; simp [σ19, σ18, σ17, σ16, σ15, σ14, σ13, setR_other, setR_same]
      by_cases j12 : j = 12; · subst j12; simp [σ19, σ18, σ17, σ16, σ15, σ14, σ13, σ12, setR_other, setR_same]
      have hj20 : 20 ≤ j.val := by
        have hne : ∀ (a : Fin 62), j ≠ a → j.val ≠ a.val := fun a h e => h (Fin.ext e)
        have := hne 19 j19; have := hne 18 j18; have := hne 17 j17; have := hne 16 j16
        have := hne 15 j15; have := hne 14 j14; have := hne 13 j13; have := hne 12 j12
        omega
      simp only [σ19, σ18, σ17, σ16, σ15, σ14, σ13, σ12,
        setR_ne (by omega : j.val ≠ (19 : Fin 62).val), setR_ne (by omega : j.val ≠ (18 : Fin 62).val),
        setR_ne (by omega : j.val ≠ (17 : Fin 62).val), setR_ne (by omega : j.val ≠ (16 : Fin 62).val),
        setR_ne (by omega : j.val ≠ (15 : Fin 62).val), setR_ne (by omega : j.val ≠ (14 : Fin 62).val),
        setR_ne (by omega : j.val ≠ (13 : Fin 62).val), setR_ne (by omega : j.val ≠ (12 : Fin 62).val)]
      exact hz j hj20
  rw [hEq] at hSeq
  have r13 : σ12 13 = ρ 13 := by simp [σ12, setR_other]
  have r14 : σ13 14 = ρ 14 := by simp [σ13, σ12, setR_other]
  have r15 : σ14 15 = ρ 15 := by simp [σ14, σ13, σ12, setR_other]
  have r16 : σ15 16 = ρ 16 := by simp [σ15, σ14, σ13, σ12, setR_other]
  have r17 : σ16 17 = ρ 17 := by simp [σ16, σ15, σ14, σ13, σ12, setR_other]
  have r18 : σ17 18 = ρ 18 := by simp [σ17, σ16, σ15, σ14, σ13, σ12, setR_other]
  have r19 : σ18 19 = ρ 19 := by simp [σ18, σ17, σ16, σ15, σ14, σ13, σ12, setR_other]
  rw [r13, r14, r15, r16, r17, r18, r19] at hSeq
  exact runs_mono (by omega) hSeq

/-- Full verified `nthRootCleanG` emitter on `Stmt 61` (`ZeroFrom 12`). -/
def emitNthRootCleanAt61 (rNb rRb rW rE rP : Fin 62) : Stmt 61 :=
  .seq (nrSetup61 rNb rRb rW rE rP)
  (.seq nrFwdLoop61
  (.seq (call25On61 (emitCopyAt 4 1 2))
  (.seq (addCopies 14 22 24 1)
  (.seq nrRevLoop61
        nrTear61))))

private theorem nrFull_cost_le (W C m : Nat) :
    (176 * m + 120) + ((W * (C + 840 * m + 280) + 2) +
    ((W * (192 * m + 27) + 96 * m + 60) + ((1 * (16 * W + 10) + 1) +
    ((W * (C + 840 * m + 285) + 2) + (48 * m + 20))))) ≤
    2 * W * (C + 1000 * m + 350) + 400 * m + 250 := by
  have hWsum : W * (C + 840 * m + 280) + W * (192 * m + 27) +
      16 * W + W * (C + 840 * m + 285) ≤
      2 * W * (C + 1000 * m + 350) := by
    rw [Nat.mul_comm 16 W, ← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add,
      Nat.mul_comm 2 W, Nat.mul_assoc W 2]
    exact Nat.mul_le_mul_left W (by omega)
  omega

theorem emitNthRootCleanAt61_spec {m : Nat} {w : List OutSym}
    (rNb rRb rW rE rP : Fin 62)
    (hNb : rNb.val < 12) (hRb : rRb.val < 12) (hW : rW.val < 12)
    (hE : rE.val < 12) (hP : rP.val < 12)
    (ρ : Regs 61) (pos : Nat) (hz : ZeroFrom 12 ρ)
    (hWpos : 1 ≤ ρ rW)
    (hNbm : ρ rNb + ρ rW ≤ m) (hRbm : ρ rRb + ρ rW ≤ m)
    (hPm : ρ rP + nrSize (ρ rW) (ρ rE) ≤ m)
    (hNbP : Out (ρ rNb) (ρ rW) (ρ rP) (nrSize (ρ rW) (ρ rE)))
    (hRbP : Out (ρ rRb) (ρ rW) (ρ rP) (nrSize (ρ rW) (ρ rE))) :
    Runs w (emitNthRootCleanAt61 rNb rRb rW rE rP) ρ pos ρ pos
      (2 * ρ rW * (cpAtCost (ρ rW) (ρ rE) m + 1000 * m + 350) + 400 * m + 250)
      (encodeQuantumGates (compile m (nthRootCleanG (ρ rNb) (ρ rRb) (ρ rW) (ρ rE) (ρ rP)))) := by
  generalize hNbeq : ρ rNb = Nb
  generalize hRbeq : ρ rRb = Rb
  generalize hWeq : ρ rW = W
  generalize hEeq : ρ rE = e
  generalize hPeq : ρ rP = p
  simp only [hNbeq, hRbeq, hWeq, hEeq, hPeq] at hWpos hNbm hRbm hPm hNbP hRbP
  have hnrSz : nrSize W e = 2 * W + cpLeSize W e := rfl
  have hleSz : cpLeSize W e = (e + 1) * (W + 2) + cappedMulSize W + geqSize W + 1 := rfl
  have heLe : e + 1 ≤ (e + 1) * (W + 2) := Nat.le_mul_of_pos_right _ (by omega)
  obtain ⟨ρS, hSz, hSlo, hS12, hS13, hS14, hS15, hS16, hS17, hS18, hS19, hSetup⟩ :=
    nrSetup61_spec (m := m) (w := w) rNb rRb rW rE rP hNb hRb hW hE hP ρ pos hz
      (by rw [hNbeq]; omega) (by rw [hRbeq]; omega) (by rw [hWeq]; omega)
      (by rw [hEeq]; omega) (by rw [hPeq]; omega)
  simp only [hNbeq, hRbeq, hWeq, hEeq, hPeq] at hS12 hS13 hS14 hS15 hS16 hS17 hS18 hS19 hSetup
  have hFwd := nrFwdLoop61_spec (m := m) (w := w) Nb W e p W ρS pos (Nat.le_refl W) hSz
    hS12 hS14 hS15 hS16 hS17 hS18 hS19 hWpos hNbm hPm hNbP
  set ρF := setR ρS 19 0
  have hFz : ZeroFrom 20 ρF := fun r hr => by
    rw [show ρF r = ρS r from setR_ne (by omega : r.val ≠ (19 : Fin 62).val)]; exact hSz r hr
  have hFlo : ∀ r : Fin 62, r.val < 12 → ρF r = ρ r := fun r hr => by
    rw [show ρF r = ρS r from setR_ne (by omega : r.val ≠ (19 : Fin 62).val)]; exact hSlo r hr
  let τ25 : Regs 25 := fun i => ρF (shiftReg 12 49 (liftReg (by decide : 25 ≤ 49) i))
  have hτ25z : ZeroFrom 14 τ25 := fun i hi => hFz _ (by simp [shiftReg, liftReg]; omega)
  have hτ4 : τ25 4 = p := by change ρF 16 = _; simp [ρF, setR_other, hS16]
  have hτ1 : τ25 1 = Rb := by change ρF 13 = _; simp [ρF, setR_other, hS13]
  have hτ2 : τ25 2 = W := by change ρF 14 = _; simp [ρF, setR_other, hS14]
  have hMid_25 := emitCopyAt_spec (m := m) (w := w) 4 1 2 (by decide) (by decide) (by decide)
    τ25 pos hτ25z
    (by rw [hτ4, hτ2]; omega)
    (by rw [hτ1, hτ2]; exact hRbm)
    (by rw [hτ4, hτ1]; unfold Out at hRbP; rcases hRbP with h | h <;> omega)
  simp only [hτ4, hτ1, hτ2] at hMid_25
  have hMid := runs_call25On61 hMid_25 ρF (fun _ => rfl)
  have hInit := addCopies_spec (w := w) (14 : Fin 62) 22 24 (by decide) (by decide) (by decide)
    1 ρF pos (hFz 24 (by decide))
  set ρR := setR ρF 22 (ρF 22 + 1 * ρF 14)
  have hF14 : ρF 14 = W := by simp [ρF, setR_other, hS14]
  have hR22 : ρR 22 = W := by simp [ρR, setR_same, hFz 22 (by decide), hF14]
  have hRz : ZeroFrom 23 ρR := fun r hr => by
    rw [show ρR r = ρF r from setR_ne (by omega : r.val ≠ (22 : Fin 62).val)]; exact hFz r (by omega)
  have hRlo : ∀ r : Fin 62, r.val < 12 → ρR r = ρ r := fun r hr => by
    rw [show ρR r = ρF r from setR_ne (by omega : r.val ≠ (22 : Fin 62).val)]; exact hFlo r hr
  have hRev := nrRevLoop61_spec (m := m) (w := w) Nb W e p W 0 ρR pos (by omega) hRz
    (by simp [ρR, setR_other, hFz 20 (by decide)])
    (by simp [ρR, setR_other, hFz 21 (by decide)])
    (by simp [ρR, ρF, setR_other, hS12]) (by simp [ρR, ρF, setR_other, hS14])
    (by simp [ρR, ρF, setR_other, hS15]) (by simp [ρR, ρF, setR_other, hS16])
    (by simp [ρR, ρF, setR_other, hS17]) (by simp [ρR, ρF, setR_other, hS18])
    (by simp [ρR, ρF, setR_other, setR_same]) hR22
    hWpos hNbm hPm hNbP
  set ρT := setR (setR ρR 19 W) 22 0
  have hTz : ZeroFrom 20 ρT := fun r hr => by
    by_cases r22 : r = 22; · subst r22; simp [ρT, setR_same]
    rw [show ρT r = ρR r from by simp only [ρT, setR_other _ _ r22, setR_ne (by omega : r.val ≠ (19 : Fin 62).val)]]
    rw [show ρR r = ρF r from setR_other _ _ r22]
    exact hFz r hr
  have hTlo : ∀ r : Fin 62, r.val < 12 → ρT r = ρ r := fun r hr => by
    simp only [ρT, setR_ne (by omega : r.val ≠ (22 : Fin 62).val),
      setR_ne (by omega : r.val ≠ (19 : Fin 62).val)]
    exact hRlo r hr
  have hTear := nrTear61_spec (m := m) (w := w) ρT ρ pos hz hTz hTlo
    (by simp [ρT, ρR, ρF, setR_other, hS12]; omega)
    (by simp [ρT, ρR, ρF, setR_other, hS13]; omega)
    (by simp [ρT, ρR, ρF, setR_other, hS14]; omega)
    (by simp [ρT, ρR, ρF, setR_other, hS15]; omega)
    (by simp [ρT, ρR, ρF, setR_other, hS16]; omega)
    (by simp [ρT, ρR, ρF, setR_other, hS17]; omega)
    (by simp [ρT, ρR, ρF, setR_other, hS18]; omega)
    (by simp [ρT, setR_other, setR_same]; omega)
  have hAll := runs_seq hSetup (runs_seq hFwd (runs_seq hMid (runs_seq hInit (runs_seq hRev hTear))))
  simp only [List.nil_append, List.append_nil, ← encodeQuantumGates_compile_append] at hAll
  have hout : nrFwdG Nb W e p W ++ (copyG p Rb W ++ nrRevStepsG Nb W e p 0 W) =
      nthRootCleanG Nb Rb W e p := by
    have hrev : nrRevStepsG Nb W e p 0 W = (nrFwdG Nb W e p W).reverse := by
      have h := nrFwdG_rev_append_nrRevStepsG Nb W e p W 0
      simpa [nrFwdG] using h
    rw [hrev]; unfold nthRootCleanG; simp [List.append_assoc]
  rw [hout, hF14] at hAll
  exact runs_mono (nrFull_cost_le W (cpAtCost W e m) m) hAll

/-! ## 4. Stmt 49 emitters: `nthRootCleanG` -/

/- Register bank for `nthRootCleanG` (stub layout; nested `emitCappedPowLeAt` uses 12..37
   internally, so a later correctness pass may lift to a wider machine):
   38 = Nb, 39 = Rb, 40 = W, 41 = e, 42 = p (cur base), 43 = flag base p+W,
   44 = cappedPowLe scratch base p+2W, 45 = loop counter k, 46 = cur bit p+k,
   47 = flag wire fl = p+W+k, 48 = tmp, 49 = tmp. -/

/-- Copy Nb, Rb, W, e, p into working regs 38..42 and compute flag base, cp scratch, k := W. -/
private def nrSetup49 (rNb rRb rW rE rP : Fin 50) : Stmt 49 :=
  .seq (addCopies rNb 38 48 1)
  (.seq (addCopies rRb 39 48 1)
  (.seq (addCopies rW 40 48 1)
  (.seq (addCopies rE 41 48 1)
  (.seq (addCopies rP 42 48 1)
  (.seq (addCopies 42 43 48 1)
  (.seq (addCopies 40 43 48 1)
  (.seq (addCopies 42 44 48 1)
  (.seq (addCopies 40 44 48 2)
        (addCopies 40 45 48 1)))))))))

/-- Compute live wires for step k+1: cur bit 46 := p + k = 42 + (45 - 1),
    flag 47 := fl = p + W + k = 43 + (45 - 1). -/
private def nrLivePtrs49 : Stmt 49 :=
  .seq (addCopies 42 46 48 1)
  (.seq (addCopies 45 46 48 1)
  (.seq (.dec 46)
  (.seq (addCopies 43 47 48 1)
  (.seq (addCopies 45 47 48 1)
        (.dec 47)))))

/-- One forward binary-search step: `.x (p+k)`; `cappedPowLeG` with Tb = cur base,
    out = fl; then `.x fl`, `.cx fl (p+k)`, `.x fl`; dec k. -/
private def nrFwdStep49 : Stmt 49 :=
  .seq nrLivePtrs49
  (.seq (call25On49 (emitXOff 46 0))
  (.seq (emitCappedPowLeAt 42 38 47 40 41 44)
  (.seq (call25On49 (emitXOff 47 0))
  (.seq (call25On49 (emitCXOff 47 46 0 0))
  (.seq (call25On49 (emitXOff 47 0))
  (.seq (.dec 45)
        (.seq (zeroReg 46) (zeroReg 47))))))))

/-- Forward `nrFwdG` emitter: while k ≠ 0 do fwd step. -/
private def nrFwdLoop49 : Stmt 49 :=
  .whileNZ 45 (.seq nrFwdStep49 .skip)

/-- Midpiece: `copyG p Rb W`; counter 45 := W. -/
private def nrMid49 : Stmt 49 :=
  .seq (addCopies 40 45 48 1)
  (.seq (emitCopyG 45 42 39 46 47 48 49)
        (addCopies 40 45 48 1))

/-- One reverse binary-search step (Bennett reverse of `nrFwdStep49`): inc k to k+1,
    then `.x fl`, `.cx fl (p+k)`, `.x fl`; `(cappedPowLeG).reverse`; `.x (p+k)`. -/
private def nrRevStep49 : Stmt 49 :=
  .seq (.inc 45)
  (.seq nrLivePtrs49
  (.seq (call25On49 (emitXOff 47 0))
  (.seq (call25On49 (emitCXOff 47 46 0 0))
  (.seq (call25On49 (emitXOff 47 0))
  (.seq (emitCappedPowLeAt 42 38 47 40 41 44)
  (.seq (call25On49 (emitXOff 46 0))
        (.seq (zeroReg 46) (zeroReg 47))))))))

/-- Reverse `nrFwdG` emitter: while k ≠ W do reverse step. -/
private def nrRevLoop49 : Stmt 49 :=
  .whileNZ 45 (.seq nrRevStep49 .skip)

/-- Zero working registers 38..49 after `emitNthRootCleanAt`. -/
private def nrTear49 : Stmt 49 :=
  .seq (zeroReg 38)
  (.seq (zeroReg 39)
  (.seq (zeroReg 40)
  (.seq (zeroReg 41)
  (.seq (zeroReg 42)
  (.seq (zeroReg 43)
  (.seq (zeroReg 44)
  (.seq (zeroReg 45)
  (.seq (zeroReg 46)
  (.seq (zeroReg 47)
  (.seq (zeroReg 48)
        (zeroReg 49)))))))))))

/-- Full `nthRootCleanG` emitter (Bennett palindrome): setup; fwd; copy; rev; tear. -/
private def emitNthRootCleanAt (rNb rRb rW rE rP : Fin 50) : Stmt 49 :=
  .seq (nrSetup49 rNb rRb rW rE rP)
  (.seq nrFwdLoop49
  (.seq nrMid49
  (.seq nrRevLoop49
        nrTear49)))


/-! ## 5. Stmt 49 emitters: `ppStepWitnessG` -/

/- Stub layout for `emitPpStepWitnessAt` (nested `emitNthRootCleanAt` uses 38..49;
   `emitDivCheckAt` is lifted from Stmt 37; a later correctness pass may widen):
   0 = Nb, 1 = Kb, 2 = out, 3 = w, 4 = e, 5 = p (root / Gb),
   6 = W = w+1, 7 = nrScratch = p+(w+1), 8 = spare,
   9 = W1 = w+1 for divCheck, 10 = dcScratch (stub; full nrSize offset later),
   48/49 = temps. -/

/-- Lift a `Stmt 37` emitter into `Stmt 49`. -/
private def call37On49 (s : Stmt 37) : Stmt 49 :=
  liftStmt (by decide : 37 ≤ 49) s

/-- Copy Nb, Kb, out, w, e, p and compute W := w+1, nrScratch := p+(w+1), W1 := w+1. -/
private def ppSetup49 (rNb rKb rOut rW rE rP : Fin 50) : Stmt 49 :=
  .seq (addCopies rNb 0 48 1)
  (.seq (addCopies rKb 1 48 1)
  (.seq (addCopies rOut 2 48 1)
  (.seq (addCopies rW 3 48 1)
  (.seq (addCopies rE 4 48 1)
  (.seq (addCopies rP 5 48 1)
  (.seq (addCopies 3 6 48 1)
  (.seq (.inc 6)
  (.seq (addCopies 5 7 48 1)
  (.seq (addCopies 6 7 48 1)
  (.seq (addCopies 3 9 48 1)
  (.seq (.inc 9)
        (addCopies 7 10 48 1))))))))))))

/-- Forward prep: `nthRootCleanG Nb p (w+1) e (p+(w+1))`. -/
private def ppPrep49 : Stmt 49 :=
  emitNthRootCleanAt 0 5 6 4 7

/-- Midpiece: `divCheckG Nb Kb p out w dcScratch` via lifted `emitDivCheckAt`. -/
private def ppMid49 : Stmt 49 :=
  call37On49 (emitDivCheckAt 0 1 5 2 3 9 10)

/-- Reverse prep (Bennett): call the same nthRoot emitter again. -/
private def ppRev49 : Stmt 49 :=
  emitNthRootCleanAt 0 5 6 4 7

/-- Zero working registers 0..10 and temps after `emitPpStepWitnessAt`. -/
private def ppTear49 : Stmt 49 :=
  .seq (zeroReg 0)
  (.seq (zeroReg 1)
  (.seq (zeroReg 2)
  (.seq (zeroReg 3)
  (.seq (zeroReg 4)
  (.seq (zeroReg 5)
  (.seq (zeroReg 6)
  (.seq (zeroReg 7)
  (.seq (zeroReg 8)
  (.seq (zeroReg 9)
  (.seq (zeroReg 10)
  (.seq (zeroReg 48)
        (zeroReg 49))))))))))))

/-- Full `ppStepWitnessG` emitter (Bennett): setup; prep; divCheck; prep'; tear. -/
private def emitPpStepWitnessAt (rNb rKb rOut rW rE rP : Fin 50) : Stmt 49 :=
  .seq (ppSetup49 rNb rKb rOut rW rE rP)
  (.seq ppPrep49
  (.seq ppMid49
  (.seq ppRev49
        ppTear49)))


/-! ## 6. Stmt 49 emitters: primePowerWitnessG -/

/- Stub layout for emitPrimePowerWitnessAt (nested emitPpStepWitnessAt uses 0..10 and,
   through nthRootCleanG, 38..49; a later correctness pass may widen / relocate):
   12 = Nb, 13 = Kb, 14 = out, 15 = w, 16 = p (flag base p), 17 = scratch base p+w,
   18 = N = w-1 (sweep length and isZero width), 19 = j (sweep index), 20 = counter,
   21 = live flag wire p+j, 22 = live exponent e = j+2, 48 = tmp.
   Stmt 25 leaf emitters are lifted by call25On49 (shift +12), so leaf register
   index = Stmt 49 index - 12. -/

/-- Copy Nb, Kb, out, w, p into 12..16; scratch 17 := p+w; N 18 := w-1; counter 20 := N; j 19 := 0. -/
private def ppwSetup49 (rNb rKb rOut rW rP : Fin 50) : Stmt 49 :=
  .seq (addCopies rNb 12 48 1)
  (.seq (addCopies rKb 13 48 1)
  (.seq (addCopies rOut 14 48 1)
  (.seq (addCopies rW 15 48 1)
  (.seq (addCopies rP 16 48 1)
  (.seq (addCopies 16 17 48 1)
  (.seq (addCopies 15 17 48 1)
  (.seq (addCopies 15 18 48 1)
  (.seq (.dec 18)
        (addCopies 18 20 48 1)))))))))

/-- Live wires for sweep index j: flag 21 := p + j = 16 + 19; exponent 22 := j + 2. -/
private def ppwLivePtrs49 : Stmt 49 :=
  .seq (zeroReg 21)
  (.seq (addCopies 16 21 48 1)
  (.seq (addCopies 19 21 48 1)
  (.seq (zeroReg 22)
  (.seq (addCopies 19 22 48 1)
  (.seq (.inc 22)
        (.inc 22))))))

/-- One forward sweep step j: ppStepWitnessG Nb Kb (p+j) w (j+2) (p+w); inc j; dec counter. -/
private def ppwFwdStep49 : Stmt 49 :=
  .seq ppwLivePtrs49
  (.seq (emitPpStepWitnessAt 12 13 21 15 22 17)
  (.seq (.inc 19)
  (.seq (.dec 20)
        (.seq (zeroReg 21) (zeroReg 22)))))

/-- Forward ppSweepFwd emitter: while counter ≠ 0 do fwd step. -/
private def ppwFwdLoop49 : Stmt 49 :=
  .whileNZ 20 (.seq ppwFwdStep49 .skip)

/-- Midpiece: .x out; isZeroG p out (w-1) (p+w); reset counter 20 := N = w-1 for the reverse sweep. -/
private def ppwMid49 : Stmt 49 :=
  .seq (call25On49 (emitXOff 2 0))
  (.seq (call25On49 (emitIsZeroAt 4 2 6 5))
        (addCopies 18 20 48 1))

/-- One reverse sweep step (Bennett reverse of ppwFwdStep49): dec j, recompute live wires,
    call the ppStep emitter again (stub: reverse emitter later), dec counter. -/
private def ppwRevStep49 : Stmt 49 :=
  .seq (.dec 19)
  (.seq ppwLivePtrs49
  (.seq (emitPpStepWitnessAt 12 13 21 15 22 17)
  (.seq (.dec 20)
        (.seq (zeroReg 21) (zeroReg 22)))))

/-- Reverse ppSweepFwd emitter: while counter ≠ 0 do reverse step. -/
private def ppwRevLoop49 : Stmt 49 :=
  .whileNZ 20 (.seq ppwRevStep49 .skip)

/-- Zero working registers 12..22 after emitPrimePowerWitnessAt. -/
private def ppwTear49 : Stmt 49 :=
  .seq (zeroReg 12)
  (.seq (zeroReg 13)
  (.seq (zeroReg 14)
  (.seq (zeroReg 15)
  (.seq (zeroReg 16)
  (.seq (zeroReg 17)
  (.seq (zeroReg 18)
  (.seq (zeroReg 19)
  (.seq (zeroReg 20)
  (.seq (zeroReg 21)
        (zeroReg 22))))))))))

/-- Full primePowerWitnessG emitter (Bennett palindrome): setup; fwd sweep; mid; rev sweep; tear. -/
def emitPrimePowerWitnessAt (rNb rKb rOut rW rP : Fin 50) : Stmt 49 :=
  .seq (ppwSetup49 rNb rKb rOut rW rP)
  (.seq ppwFwdLoop49
  (.seq ppwMid49
  (.seq ppwRevLoop49
        ppwTear49)))


/-! ## 3c. Verified reverse `nthRootCleanG` emitter on `Stmt 61` (`ZeroFrom 12`) -/

/-- Full verified `(nthRootCleanG ...).reverse` emitter on `Stmt 61` (`ZeroFrom 12`). -/
def emitNthRootCleanRevAt61 (rNb rRb rW rE rP : Fin 62) : Stmt 61 :=
  .seq (nrSetup61 rNb rRb rW rE rP)
  (.seq nrFwdLoop61
  (.seq (call25On61 (emitCopyRevAt 4 1 2))
  (.seq (addCopies 14 22 24 1)
  (.seq nrRevLoop61
        nrTear61))))

private theorem nrFullRev_cost_le (W C m : Nat) :
    (176 * m + 120) + ((W * (C + 840 * m + 280) + 2) +
    ((W * (192 * m + 40) + 128 * m + 80) + ((1 * (16 * W + 10) + 1) +
    ((W * (C + 840 * m + 285) + 2) + (48 * m + 20))))) ≤
    2 * W * (C + 1000 * m + 350) + 400 * m + 250 := by
  have hWsum : W * (C + 840 * m + 280) + W * (192 * m + 40) +
      16 * W + W * (C + 840 * m + 285) ≤
      2 * W * (C + 1000 * m + 350) := by
    rw [Nat.mul_comm 16 W, ← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add,
      Nat.mul_comm 2 W, Nat.mul_assoc W 2]
    exact Nat.mul_le_mul_left W (by omega)
  omega

theorem emitNthRootCleanRevAt61_spec {m : Nat} {w : List OutSym}
    (rNb rRb rW rE rP : Fin 62)
    (hNb : rNb.val < 12) (hRb : rRb.val < 12) (hW : rW.val < 12)
    (hE : rE.val < 12) (hP : rP.val < 12)
    (ρ : Regs 61) (pos : Nat) (hz : ZeroFrom 12 ρ)
    (hWpos : 1 ≤ ρ rW)
    (hNbm : ρ rNb + ρ rW ≤ m) (hRbm : ρ rRb + ρ rW ≤ m)
    (hPm : ρ rP + nrSize (ρ rW) (ρ rE) ≤ m)
    (hNbP : Out (ρ rNb) (ρ rW) (ρ rP) (nrSize (ρ rW) (ρ rE)))
    (hRbP : Out (ρ rRb) (ρ rW) (ρ rP) (nrSize (ρ rW) (ρ rE))) :
    Runs w (emitNthRootCleanRevAt61 rNb rRb rW rE rP) ρ pos ρ pos
      (2 * ρ rW * (cpAtCost (ρ rW) (ρ rE) m + 1000 * m + 350) + 400 * m + 250)
      (encodeQuantumGates (compile m (nthRootCleanG (ρ rNb) (ρ rRb) (ρ rW) (ρ rE) (ρ rP)).reverse)) := by
  generalize hNbeq : ρ rNb = Nb
  generalize hRbeq : ρ rRb = Rb
  generalize hWeq : ρ rW = W
  generalize hEeq : ρ rE = e
  generalize hPeq : ρ rP = p
  simp only [hNbeq, hRbeq, hWeq, hEeq, hPeq] at hWpos hNbm hRbm hPm hNbP hRbP
  have hnrSz : nrSize W e = 2 * W + cpLeSize W e := rfl
  have hleSz : cpLeSize W e = (e + 1) * (W + 2) + cappedMulSize W + geqSize W + 1 := rfl
  have heLe : e + 1 ≤ (e + 1) * (W + 2) := Nat.le_mul_of_pos_right _ (by omega)
  obtain ⟨ρS, hSz, hSlo, hS12, hS13, hS14, hS15, hS16, hS17, hS18, hS19, hSetup⟩ :=
    nrSetup61_spec (m := m) (w := w) rNb rRb rW rE rP hNb hRb hW hE hP ρ pos hz
      (by rw [hNbeq]; omega) (by rw [hRbeq]; omega) (by rw [hWeq]; omega)
      (by rw [hEeq]; omega) (by rw [hPeq]; omega)
  simp only [hNbeq, hRbeq, hWeq, hEeq, hPeq] at hS12 hS13 hS14 hS15 hS16 hS17 hS18 hS19 hSetup
  have hFwd := nrFwdLoop61_spec (m := m) (w := w) Nb W e p W ρS pos (Nat.le_refl W) hSz
    hS12 hS14 hS15 hS16 hS17 hS18 hS19 hWpos hNbm hPm hNbP
  set ρF := setR ρS 19 0
  have hFz : ZeroFrom 20 ρF := fun r hr => by
    rw [show ρF r = ρS r from setR_ne (by omega : r.val ≠ (19 : Fin 62).val)]; exact hSz r hr
  have hFlo : ∀ r : Fin 62, r.val < 12 → ρF r = ρ r := fun r hr => by
    rw [show ρF r = ρS r from setR_ne (by omega : r.val ≠ (19 : Fin 62).val)]; exact hSlo r hr
  let τ25 : Regs 25 := fun i => ρF (shiftReg 12 49 (liftReg (by decide : 25 ≤ 49) i))
  have hτ25z : ZeroFrom 14 τ25 := fun i hi => hFz _ (by simp [shiftReg, liftReg]; omega)
  have hτ4 : τ25 4 = p := by change ρF 16 = _; simp [ρF, setR_other, hS16]
  have hτ1 : τ25 1 = Rb := by change ρF 13 = _; simp [ρF, setR_other, hS13]
  have hτ2 : τ25 2 = W := by change ρF 14 = _; simp [ρF, setR_other, hS14]
  have hMid_25 := emitCopyRevAt_spec (m := m) (w := w) 4 1 2 (by decide) (by decide) (by decide)
    τ25 pos hτ25z
    (by rw [hτ4, hτ2]; omega)
    (by rw [hτ1, hτ2]; exact hRbm)
    (by rw [hτ4, hτ1]; unfold Out at hRbP; rcases hRbP with h | h <;> omega)
  simp only [hτ4, hτ1, hτ2] at hMid_25
  have hMid := runs_call25On61 hMid_25 ρF (fun _ => rfl)
  have hInit := addCopies_spec (w := w) (14 : Fin 62) 22 24 (by decide) (by decide) (by decide)
    1 ρF pos (hFz 24 (by decide))
  set ρR := setR ρF 22 (ρF 22 + 1 * ρF 14)
  have hF14 : ρF 14 = W := by simp [ρF, setR_other, hS14]
  have hR22 : ρR 22 = W := by simp [ρR, setR_same, hFz 22 (by decide), hF14]
  have hRz : ZeroFrom 23 ρR := fun r hr => by
    rw [show ρR r = ρF r from setR_ne (by omega : r.val ≠ (22 : Fin 62).val)]; exact hFz r (by omega)
  have hRlo : ∀ r : Fin 62, r.val < 12 → ρR r = ρ r := fun r hr => by
    rw [show ρR r = ρF r from setR_ne (by omega : r.val ≠ (22 : Fin 62).val)]; exact hFlo r hr
  have hRev := nrRevLoop61_spec (m := m) (w := w) Nb W e p W 0 ρR pos (by omega) hRz
    (by simp [ρR, setR_other, hFz 20 (by decide)])
    (by simp [ρR, setR_other, hFz 21 (by decide)])
    (by simp [ρR, ρF, setR_other, hS12]) (by simp [ρR, ρF, setR_other, hS14])
    (by simp [ρR, ρF, setR_other, hS15]) (by simp [ρR, ρF, setR_other, hS16])
    (by simp [ρR, ρF, setR_other, hS17]) (by simp [ρR, ρF, setR_other, hS18])
    (by simp [ρR, ρF, setR_other, setR_same]) hR22
    hWpos hNbm hPm hNbP
  set ρT := setR (setR ρR 19 W) 22 0
  have hTz : ZeroFrom 20 ρT := fun r hr => by
    by_cases r22 : r = 22; · subst r22; simp [ρT, setR_same]
    rw [show ρT r = ρR r from by simp only [ρT, setR_other _ _ r22, setR_ne (by omega : r.val ≠ (19 : Fin 62).val)]]
    rw [show ρR r = ρF r from setR_other _ _ r22]
    exact hFz r hr
  have hTlo : ∀ r : Fin 62, r.val < 12 → ρT r = ρ r := fun r hr => by
    simp only [ρT, setR_ne (by omega : r.val ≠ (22 : Fin 62).val),
      setR_ne (by omega : r.val ≠ (19 : Fin 62).val)]
    exact hRlo r hr
  have hTear := nrTear61_spec (m := m) (w := w) ρT ρ pos hz hTz hTlo
    (by simp [ρT, ρR, ρF, setR_other, hS12]; omega)
    (by simp [ρT, ρR, ρF, setR_other, hS13]; omega)
    (by simp [ρT, ρR, ρF, setR_other, hS14]; omega)
    (by simp [ρT, ρR, ρF, setR_other, hS15]; omega)
    (by simp [ρT, ρR, ρF, setR_other, hS16]; omega)
    (by simp [ρT, ρR, ρF, setR_other, hS17]; omega)
    (by simp [ρT, ρR, ρF, setR_other, hS18]; omega)
    (by simp [ρT, setR_other, setR_same]; omega)
  have hAll := runs_seq hSetup (runs_seq hFwd (runs_seq hMid (runs_seq hInit (runs_seq hRev hTear))))
  simp only [List.nil_append, List.append_nil, ← encodeQuantumGates_compile_append] at hAll
  have hout : nrFwdG Nb W e p W ++ ((copyG p Rb W).reverse ++ nrRevStepsG Nb W e p 0 W) =
      (nthRootCleanG Nb Rb W e p).reverse := by
    have hrev : nrRevStepsG Nb W e p 0 W = (nrFwdG Nb W e p W).reverse := by
      have h := nrFwdG_rev_append_nrRevStepsG Nb W e p W 0
      simpa [nrFwdG] using h
    rw [hrev]; unfold nthRootCleanG
    simp [List.reverse_append, List.reverse_reverse, List.append_assoc]
  rw [hout, hF14] at hAll
  exact runs_mono (nrFullRev_cost_le W (cpAtCost W e m) m) hAll


/-! ## 5b. Verified `ppStepWitnessG` emitter on `Stmt 73` (`ZeroFrom 12`) -/

private def call61On73 (s : Stmt 61) : Stmt 73 :=
  shiftStmt 12 s

private theorem runs_call61On73 {w : List OutSym} {s : Stmt 61}
    {σ : Regs 61} {p0 B : Nat} {o : List OutSym}
    (hr : Runs w s σ p0 σ p0 B o) (ρ : Regs 73)
    (hρ : ∀ i : Fin 62, ρ (shiftReg 12 61 i) = σ i) :
    Runs w (call61On73 s) ρ p0 ρ p0 B o :=
  runs_shiftStmt_self hr ρ hρ

private def call37On73 (s : Stmt 37) : Stmt 73 :=
  shiftStmt 12 (liftStmt (by decide : 37 ≤ 61) s)

private theorem runs_call37On73 {w : List OutSym} {s : Stmt 37}
    {σ : Regs 37} {p0 B : Nat} {o : List OutSym}
    (hr : Runs w s σ p0 σ p0 B o) (ρ : Regs 73)
    (hρ : ∀ i : Fin 38, ρ (shiftReg 12 61 (liftReg (by decide : 37 ≤ 61) i)) = σ i) :
    Runs w (call37On73 s) ρ p0 ρ p0 B o := by
  let τ : Regs 61 := fun j => ρ (shiftReg 12 61 j)
  have h1 : Runs w (liftStmt (by decide : 37 ≤ 61) s) τ p0 τ p0 B o :=
    runs_liftStmt_self (by decide : 37 ≤ 61) hr τ hρ
  exact runs_shiftStmt_self h1 ρ (fun _ => rfl)

/-- Cost bound for one `emitPpStepWitnessAt73` call. -/
def ppStepAtCost (w e m : Nat) : Nat :=
  4 * (w + 1) * (cpAtCost (w + 1) e m + 1000 * m + 350) +
  (w + 1) * ((w + 1) * (5760 * m + 990) + 21900 * m + 7760) +
  25000 * m + 13000

/-- Copy `rNb..rP` into `12..17`, set `18 := w + 1`, `19 := p + (w + 1)`, `20 := p + (w + 1)`. -/
private def ppSetupBase73 (rNb rKb rOut rW rE rP : Fin 74) : Stmt 73 :=
  .seq (addCopies rNb 12 26 1)
  (.seq (addCopies rKb 13 26 1)
  (.seq (addCopies rOut 14 26 1)
  (.seq (addCopies rW 15 26 1)
  (.seq (addCopies rE 16 26 1)
  (.seq (addCopies rP 17 26 1)
  (.seq (addCopies 15 18 26 1)
  (.seq (.inc 18)
  (.seq (addCopies 17 19 26 1)
  (.seq (addCopies 18 19 26 1)
        (addCopies 19 20 26 1))))))))))

private theorem ppSetupBase73_spec {m : Nat} {w : List OutSym}
    (rNb rKb rOut rW rE rP : Fin 74)
    (hNb : rNb.val < 12) (hKb : rKb.val < 12) (hOut : rOut.val < 12)
    (hW : rW.val < 12) (hE : rE.val < 12) (hP : rP.val < 12)
    (ρ : Regs 73) (pos : Nat) (hz : ZeroFrom 12 ρ)
    (hNbm : ρ rNb ≤ m) (hKbm : ρ rKb ≤ m) (hOutm : ρ rOut ≤ m)
    (hWm : ρ rW + 1 ≤ m) (hEm : ρ rE ≤ m) (hPm : ρ rP + (ρ rW + 1) ≤ m) :
    ∃ ρ1 : Regs 73,
      ZeroFrom 21 ρ1 ∧
      (∀ r : Fin 74, r.val < 12 → ρ1 r = ρ r) ∧
      ρ1 12 = ρ rNb ∧ ρ1 13 = ρ rKb ∧ ρ1 14 = ρ rOut ∧
      ρ1 15 = ρ rW ∧ ρ1 16 = ρ rE ∧ ρ1 17 = ρ rP ∧
      ρ1 18 = ρ rW + 1 ∧ ρ1 19 = ρ rP + (ρ rW + 1) ∧ ρ1 20 = ρ rP + (ρ rW + 1) ∧
      Runs w (ppSetupBase73 rNb rKb rOut rW rE rP) ρ pos ρ1 pos (160 * m + 120) [] := by
  have a1 := addCopies_spec (w := w) rNb 12 26 (fin_ne_of_lt hNb) (fin_ne_of_lt (by omega)) (by decide) 1 ρ pos (hz 26 (by decide))
  set σ1 := setR ρ 12 (ρ 12 + 1 * ρ rNb)
  have h1z : ZeroFrom 13 σ1 := fun j hj => by simp only [σ1, setR_ne (by omega : j.val ≠ (12 : Fin 74).val)]; exact hz j (by omega)
  have h1lo : ∀ j : Fin 74, j.val < 12 → σ1 j = ρ j := fun j hj => setR_ne (by omega : j.val ≠ (12 : Fin 74).val)
  have a2 := addCopies_spec (w := w) rKb 13 26 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (by decide) 1 σ1 pos (h1z 26 (by decide))
  set σ2 := setR σ1 13 (σ1 13 + 1 * σ1 rKb)
  have h2z : ZeroFrom 14 σ2 := fun j hj => by simp only [σ2, setR_ne (by omega : j.val ≠ (13 : Fin 74).val)]; exact h1z j (by omega)
  have h2lo : ∀ j : Fin 74, j.val < 12 → σ2 j = ρ j := fun j hj => by simp only [σ2, setR_ne (by omega : j.val ≠ (13 : Fin 74).val)]; exact h1lo j hj
  have a3 := addCopies_spec (w := w) rOut 14 26 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (by decide) 1 σ2 pos (h2z 26 (by decide))
  set σ3 := setR σ2 14 (σ2 14 + 1 * σ2 rOut)
  have h3z : ZeroFrom 15 σ3 := fun j hj => by simp only [σ3, setR_ne (by omega : j.val ≠ (14 : Fin 74).val)]; exact h2z j (by omega)
  have h3lo : ∀ j : Fin 74, j.val < 12 → σ3 j = ρ j := fun j hj => by simp only [σ3, setR_ne (by omega : j.val ≠ (14 : Fin 74).val)]; exact h2lo j hj
  have a4 := addCopies_spec (w := w) rW 15 26 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (by decide) 1 σ3 pos (h3z 26 (by decide))
  set σ4 := setR σ3 15 (σ3 15 + 1 * σ3 rW)
  have h4z : ZeroFrom 16 σ4 := fun j hj => by simp only [σ4, setR_ne (by omega : j.val ≠ (15 : Fin 74).val)]; exact h3z j (by omega)
  have h4lo : ∀ j : Fin 74, j.val < 12 → σ4 j = ρ j := fun j hj => by simp only [σ4, setR_ne (by omega : j.val ≠ (15 : Fin 74).val)]; exact h3lo j hj
  have a5 := addCopies_spec (w := w) rE 16 26 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (by decide) 1 σ4 pos (h4z 26 (by decide))
  set σ5 := setR σ4 16 (σ4 16 + 1 * σ4 rE)
  have h5z : ZeroFrom 17 σ5 := fun j hj => by simp only [σ5, setR_ne (by omega : j.val ≠ (16 : Fin 74).val)]; exact h4z j (by omega)
  have h5lo : ∀ j : Fin 74, j.val < 12 → σ5 j = ρ j := fun j hj => by simp only [σ5, setR_ne (by omega : j.val ≠ (16 : Fin 74).val)]; exact h4lo j hj
  have a6 := addCopies_spec (w := w) rP 17 26 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (by decide) 1 σ5 pos (h5z 26 (by decide))
  set σ6 := setR σ5 17 (σ5 17 + 1 * σ5 rP)
  have h6z : ZeroFrom 18 σ6 := fun j hj => by simp only [σ6, setR_ne (by omega : j.val ≠ (17 : Fin 74).val)]; exact h5z j (by omega)
  have h6lo : ∀ j : Fin 74, j.val < 12 → σ6 j = ρ j := fun j hj => by simp only [σ6, setR_ne (by omega : j.val ≠ (17 : Fin 74).val)]; exact h5lo j hj
  have h6_12 : σ6 12 = ρ rNb := by simp [σ6, σ5, σ4, σ3, σ2, σ1, setR_other, setR_same, hz 12 (by decide)]
  have h6_13 : σ6 13 = ρ rKb := by simp [σ6, σ5, σ4, σ3, σ2, setR_other, setR_same, h1z 13 (by decide), h1lo rKb hKb]
  have h6_14 : σ6 14 = ρ rOut := by simp [σ6, σ5, σ4, σ3, setR_other, setR_same, h2z 14 (by decide), h2lo rOut hOut]
  have h6_15 : σ6 15 = ρ rW := by simp [σ6, σ5, σ4, setR_other, setR_same, h3z 15 (by decide), h3lo rW hW]
  have h6_16 : σ6 16 = ρ rE := by simp [σ6, σ5, setR_other, setR_same, h4z 16 (by decide), h4lo rE hE]
  have h6_17 : σ6 17 = ρ rP := by simp [σ6, setR_same, h5z 17 (by decide), h5lo rP hP]
  have a7 := addCopies_spec (w := w) (15 : Fin 74) 18 26 (by decide) (by decide) (by decide) 1 σ6 pos (h6z 26 (by decide))
  set σ7 := setR σ6 18 (σ6 18 + 1 * σ6 15)
  have a8 : Runs w (.inc (18 : Fin 74)) σ7 pos (setR σ7 18 (σ7 18 + 1)) pos 1 [] := ⟨1, Nat.le_refl _, Exec.inc 18 σ7 pos⟩
  set σ8 := setR σ7 18 (σ7 18 + 1)
  have h8_18 : σ8 18 = ρ rW + 1 := by simp [σ8, σ7, setR_same, h6z 18 (by decide), h6_15]
  have a9 := addCopies_spec (w := w) (17 : Fin 74) 19 26 (by decide) (by decide) (by decide) 1 σ8 pos (by simp [σ8, σ7, setR_other, h6z 26 (by decide)])
  set σ9 := setR σ8 19 (σ8 19 + 1 * σ8 17)
  have a10 := addCopies_spec (w := w) (18 : Fin 74) 19 26 (by decide) (by decide) (by decide) 1 σ9 pos (by simp [σ9, σ8, σ7, setR_other, h6z 26 (by decide)])
  set σ10 := setR σ9 19 (σ9 19 + 1 * σ9 18)
  have h10_19 : σ10 19 = ρ rP + (ρ rW + 1) := by
    simp [σ10, σ9, σ8, σ7, setR_same, setR_other, h6z 19 (by decide), h6_17, h6z 18 (by decide), h6_15]
  have h10_20 : σ10 20 = 0 := by simp [σ10, σ9, σ8, σ7, setR_other, h6z 20 (by decide)]
  have a11 := addCopies_spec (w := w) (19 : Fin 74) 20 26 (by decide) (by decide) (by decide) 1 σ10 pos (by simp [σ10, σ9, σ8, σ7, setR_other, h6z 26 (by decide)])
  set σ11 := setR σ10 20 (σ10 20 + 1 * σ10 19)
  have h11z : ZeroFrom 21 σ11 := fun j hj => by
    simp only [σ11, σ10, σ9, σ8, σ7,
      setR_ne (by omega : j.val ≠ (20 : Fin 74).val),
      setR_ne (by omega : j.val ≠ (19 : Fin 74).val),
      setR_ne (by omega : j.val ≠ (18 : Fin 74).val)]
    exact h6z j (by omega)
  have h11lo : ∀ j : Fin 74, j.val < 12 → σ11 j = ρ j := fun j hj => by
    simp only [σ11, σ10, σ9, σ8, σ7,
      setR_ne (by omega : j.val ≠ (20 : Fin 74).val),
      setR_ne (by omega : j.val ≠ (19 : Fin 74).val),
      setR_ne (by omega : j.val ≠ (18 : Fin 74).val)]
    exact h6lo j hj
  have hseq := runs_seq a1 (runs_seq a2 (runs_seq a3 (runs_seq a4 (runs_seq a5
    (runs_seq a6 (runs_seq a7 (runs_seq a8 (runs_seq a9 (runs_seq a10 a11)))))))))
  simp only [List.nil_append] at hseq
  rw [h1lo rKb hKb, h2lo rOut hOut, h3lo rW hW, h4lo rE hE, h5lo rP hP, h6_15, h10_19] at hseq
  have h8_17 : σ8 17 = ρ rP := by simp [σ8, σ7, setR_other, h6_17]
  have h9_18 : σ9 18 = ρ rW + 1 := by simp [σ9, setR_other, h8_18]
  rw [h8_17, h9_18] at hseq
  refine ⟨σ11, h11z, h11lo,
    by simp [σ11, σ10, σ9, σ8, σ7, setR_other, h6_12],
    by simp [σ11, σ10, σ9, σ8, σ7, setR_other, h6_13],
    by simp [σ11, σ10, σ9, σ8, σ7, setR_other, h6_14],
    by simp [σ11, σ10, σ9, σ8, σ7, setR_other, h6_15],
    by simp [σ11, σ10, σ9, σ8, σ7, setR_other, h6_16],
    by simp [σ11, σ10, σ9, σ8, σ7, setR_other, h6_17],
    by simp [σ11, σ10, σ9, setR_other, h8_18],
    by simp [σ11, setR_other, h10_19],
    by simp [σ11, setR_same, h10_19, h10_20],
    runs_mono (by omega) hseq⟩

/-- Add `(ρ 16 + 1) * (ρ 18 + 2)` to register `20` using zeroed scratch `24..27`. -/
private def ppAddTerm1_73 : Stmt 73 :=
  .seq (addCopies 16 24 26 1)
  (.seq (.inc 24)
  (.seq (addCopies 18 25 26 1)
  (.seq (.inc 25)
  (.seq (.inc 25)
  (.seq (addMul 24 25 20 26 27)
  (.seq (zeroReg 24)
        (zeroReg 25)))))))

private theorem ppAddTerm1_73_spec {m : Nat} {w : List OutSym}
    (ρ : Regs 73) (pos : Nat) (hz : ZeroFrom 21 ρ)
    (hProd : (ρ 16 + 1) * (ρ 18 + 2) ≤ m) :
    Runs w ppAddTerm1_73 ρ pos (setR ρ 20 (ρ 20 + (ρ 16 + 1) * (ρ 18 + 2))) pos (90 * m + 40) [] := by
  have he1 : ρ 16 + 1 ≤ m := Nat.le_trans (Nat.le_mul_of_pos_right _ (by omega)) hProd
  have hW2 : ρ 18 + 2 ≤ m := Nat.le_trans (Nat.le_mul_of_pos_left _ (by omega)) hProd
  have s1 := addCopies_spec (w := w) (16 : Fin 74) 24 26 (by decide) (by decide) (by decide) 1 ρ pos (hz 26 (by decide))
  set σ1 := setR ρ 24 (ρ 24 + 1 * ρ 16)
  have s2 : Runs w (.inc (24 : Fin 74)) σ1 pos (setR σ1 24 (σ1 24 + 1)) pos 1 [] := ⟨1, Nat.le_refl _, Exec.inc 24 σ1 pos⟩
  set σ2 := setR σ1 24 (σ1 24 + 1)
  have h2_24 : σ2 24 = ρ 16 + 1 := by simp [σ2, σ1, setR_same, hz 24 (by decide)]
  have s3 := addCopies_spec (w := w) (18 : Fin 74) 25 26 (by decide) (by decide) (by decide) 1 σ2 pos (by simp [σ2, σ1, setR_other, hz 26 (by decide)])
  set σ3 := setR σ2 25 (σ2 25 + 1 * σ2 18)
  have s4 : Runs w (.inc (25 : Fin 74)) σ3 pos (setR σ3 25 (σ3 25 + 1)) pos 1 [] := ⟨1, Nat.le_refl _, Exec.inc 25 σ3 pos⟩
  set σ4 := setR σ3 25 (σ3 25 + 1)
  have s5 : Runs w (.inc (25 : Fin 74)) σ4 pos (setR σ4 25 (σ4 25 + 1)) pos 1 [] := ⟨1, Nat.le_refl _, Exec.inc 25 σ4 pos⟩
  set σ5 := setR σ4 25 (σ4 25 + 1)
  have h5_24 : σ5 24 = ρ 16 + 1 := by simp [σ5, σ4, σ3, setR_other, h2_24]
  have h5_25 : σ5 25 = ρ 18 + 2 := by
    have : σ2 18 = ρ 18 := by simp [σ2, σ1, setR_other]
    have : σ2 25 = 0 := by simp [σ2, σ1, setR_other, hz 25 (by decide)]
    simp [σ5, σ4, σ3, setR_same, *]
  have s6 := addMul_spec (w := w) (24 : Fin 74) 25 20 26 27
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    σ5 pos (by simp [σ5, σ4, σ3, σ2, σ1, setR_other, hz 26 (by decide)])
    (by simp [σ5, σ4, σ3, σ2, σ1, setR_other, hz 27 (by decide)])
  set σ6 := setR σ5 20 (σ5 20 + σ5 24 * σ5 25)
  have s7 := zeroReg_run (w := w) (24 : Fin 74) σ6 pos
  set σ7 := setR σ6 24 0
  have s8 := zeroReg_run (w := w) (25 : Fin 74) σ7 pos
  have hEq : setR σ7 25 0 = setR ρ 20 (ρ 20 + (ρ 16 + 1) * (ρ 18 + 2)) := by
    funext j
    by_cases j25 : j = 25; · subst j25; simp [setR_same, setR_other, hz 25 (by decide)]
    by_cases j24 : j = 24; · subst j24; simp [σ7, setR_same, setR_other, hz 24 (by decide)]
    by_cases j20 : j = 20
    · subst j20
      have h5_20 : σ5 20 = ρ 20 := by simp [σ5, σ4, σ3, σ2, σ1, setR_other]
      simp [σ7, σ6, setR_other, setR_same, h5_20, h5_24, h5_25]
    simp [σ7, σ6, σ5, σ4, σ3, σ2, σ1, setR_other, j25, j24, j20]
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6 (runs_seq s7 s8))))))
  simp only [List.nil_append] at hseq
  rw [hEq] at hseq
  have h2_18 : σ2 18 = ρ 18 := by simp [σ2, σ1, setR_other]
  have h6_24 : σ6 24 = ρ 16 + 1 := by simp [σ6, setR_other, h5_24]
  have h7_25 : σ7 25 = ρ 18 + 2 := by simp [σ7, σ6, setR_other, h5_25]
  rw [h2_18, h5_24, h5_25, h6_24, h7_25] at hseq
  have hMul : (ρ 16 + 1) * (16 * (ρ 18 + 2) + 25) = 16 * ((ρ 16 + 1) * (ρ 18 + 2)) + 25 * (ρ 16 + 1) := by
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (ρ 16 + 1) 16, Nat.mul_assoc, Nat.mul_comm (ρ 16 + 1) 25]
  rw [hMul] at hseq
  exact runs_mono (by omega) hseq

/-- Add `ρ 18 * (4 * ρ 18 + 7) + 6 * ρ 18 + 3` to register `20` using zeroed scratch `24..27`. -/
private def ppAddTerm2_73 : Stmt 73 :=
  .seq (addCopies 18 24 26 4)
  (.seq (.inc 24) (.seq (.inc 24) (.seq (.inc 24) (.seq (.inc 24)
  (.seq (.inc 24) (.seq (.inc 24) (.seq (.inc 24)
  (.seq (addMul 18 24 20 26 27)
  (.seq (zeroReg 24)
  (.seq (addCopies 18 20 26 6)
  (.seq (.inc 20) (.seq (.inc 20) (.inc 20)))))))))))))

private theorem ppAddTerm2_73_spec {m : Nat} {w : List OutSym}
    (ρ : Regs 73) (pos : Nat) (hz : ZeroFrom 21 ρ)
    (hWpos : 1 ≤ ρ 18) (hProd : ρ 18 * (4 * ρ 18 + 7) ≤ m) :
    Runs w ppAddTerm2_73 ρ pos (setR ρ 20 (ρ 20 + (ρ 18 * (4 * ρ 18 + 7) + 6 * ρ 18 + 3))) pos (220 * m + 130) [] := by
  have hWm : ρ 18 ≤ m := Nat.le_trans (Nat.le_mul_of_pos_right _ (by omega)) hProd
  have h4W : 4 * ρ 18 + 7 ≤ m := Nat.le_trans (Nat.le_mul_of_pos_left _ (by omega)) hProd
  have s1 := addCopies_spec (w := w) (18 : Fin 74) 24 26 (by decide) (by decide) (by decide) 4 ρ pos (hz 26 (by decide))
  set σ1 := setR ρ 24 (ρ 24 + 4 * ρ 18)
  have i1 : Runs w (.inc (24 : Fin 74)) σ1 pos (setR σ1 24 (σ1 24 + 1)) pos 1 [] := ⟨1, Nat.le_refl _, Exec.inc 24 σ1 pos⟩
  set σ2 := setR σ1 24 (σ1 24 + 1)
  have i2 : Runs w (.inc (24 : Fin 74)) σ2 pos (setR σ2 24 (σ2 24 + 1)) pos 1 [] := ⟨1, Nat.le_refl _, Exec.inc 24 σ2 pos⟩
  set σ3 := setR σ2 24 (σ2 24 + 1)
  have i3 : Runs w (.inc (24 : Fin 74)) σ3 pos (setR σ3 24 (σ3 24 + 1)) pos 1 [] := ⟨1, Nat.le_refl _, Exec.inc 24 σ3 pos⟩
  set σ4 := setR σ3 24 (σ3 24 + 1)
  have i4 : Runs w (.inc (24 : Fin 74)) σ4 pos (setR σ4 24 (σ4 24 + 1)) pos 1 [] := ⟨1, Nat.le_refl _, Exec.inc 24 σ4 pos⟩
  set σ5 := setR σ4 24 (σ4 24 + 1)
  have i5 : Runs w (.inc (24 : Fin 74)) σ5 pos (setR σ5 24 (σ5 24 + 1)) pos 1 [] := ⟨1, Nat.le_refl _, Exec.inc 24 σ5 pos⟩
  set σ6 := setR σ5 24 (σ5 24 + 1)
  have i6 : Runs w (.inc (24 : Fin 74)) σ6 pos (setR σ6 24 (σ6 24 + 1)) pos 1 [] := ⟨1, Nat.le_refl _, Exec.inc 24 σ6 pos⟩
  set σ7 := setR σ6 24 (σ6 24 + 1)
  have i7 : Runs w (.inc (24 : Fin 74)) σ7 pos (setR σ7 24 (σ7 24 + 1)) pos 1 [] := ⟨1, Nat.le_refl _, Exec.inc 24 σ7 pos⟩
  set σ8 := setR σ7 24 (σ7 24 + 1)
  have h8_24 : σ8 24 = 4 * ρ 18 + 7 := by
    simp [σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, setR_same, hz 24 (by decide)]
  have h8_18 : σ8 18 = ρ 18 := by simp [σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, setR_other]
  have h8_20 : σ8 20 = ρ 20 := by simp [σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, setR_other]
  have s2 := addMul_spec (w := w) (18 : Fin 74) 24 20 26 27
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    σ8 pos (by simp [σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, setR_other, hz 26 (by decide)])
    (by simp [σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, setR_other, hz 27 (by decide)])
  set σ9 := setR σ8 20 (σ8 20 + σ8 18 * σ8 24)
  have s3 := zeroReg_run (w := w) (24 : Fin 74) σ9 pos
  set σ10 := setR σ9 24 0
  have s4 := addCopies_spec (w := w) (18 : Fin 74) 20 26 (by decide) (by decide) (by decide) 6 σ10 pos
    (by simp [σ10, σ9, σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, setR_other, hz 26 (by decide)])
  set σ11 := setR σ10 20 (σ10 20 + 6 * σ10 18)
  have j1 : Runs w (.inc (20 : Fin 74)) σ11 pos (setR σ11 20 (σ11 20 + 1)) pos 1 [] := ⟨1, Nat.le_refl _, Exec.inc 20 σ11 pos⟩
  set σ12 := setR σ11 20 (σ11 20 + 1)
  have j2 : Runs w (.inc (20 : Fin 74)) σ12 pos (setR σ12 20 (σ12 20 + 1)) pos 1 [] := ⟨1, Nat.le_refl _, Exec.inc 20 σ12 pos⟩
  set σ13 := setR σ12 20 (σ12 20 + 1)
  have j3 : Runs w (.inc (20 : Fin 74)) σ13 pos (setR σ13 20 (σ13 20 + 1)) pos 1 [] := ⟨1, Nat.le_refl _, Exec.inc 20 σ13 pos⟩
  have hEq : setR σ13 20 (σ13 20 + 1) = setR ρ 20 (ρ 20 + (ρ 18 * (4 * ρ 18 + 7) + 6 * ρ 18 + 3)) := by
    funext j
    by_cases j20 : j = 20
    · subst j20
      have h10_18 : σ10 18 = ρ 18 := by simp [σ10, σ9, setR_other, h8_18]
      have h10_20 : σ10 20 = ρ 20 + ρ 18 * (4 * ρ 18 + 7) := by
        simp [σ10, σ9, setR_other, setR_same, h8_20, h8_18, h8_24]
      simp [σ13, σ12, σ11, setR_same, h10_20, h10_18]; omega
    by_cases j24 : j = 24
    · subst j24; simp [σ13, σ12, σ11, σ10, setR_other, setR_same, hz 24 (by decide)]
    simp [σ13, σ12, σ11, σ10, σ9, σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, setR_other, j20, j24]
  have hseq := runs_seq s1 (runs_seq i1 (runs_seq i2 (runs_seq i3 (runs_seq i4
    (runs_seq i5 (runs_seq i6 (runs_seq i7 (runs_seq s2 (runs_seq s3
    (runs_seq s4 (runs_seq j1 (runs_seq j2 j3))))))))))))
  simp only [List.nil_append] at hseq
  rw [hEq] at hseq
  have h9_24 : σ9 24 = 4 * ρ 18 + 7 := by simp [σ9, setR_other, h8_24]
  have h10_18 : σ10 18 = ρ 18 := by simp [σ10, σ9, setR_other, h8_18]
  rw [h8_18, h8_24, h9_24, h10_18] at hseq
  have hMul : ρ 18 * (16 * (4 * ρ 18 + 7) + 25) = 16 * (ρ 18 * (4 * ρ 18 + 7)) + 25 * ρ 18 := by
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (ρ 18) 16, Nat.mul_assoc, Nat.mul_comm (ρ 18) 25]
  rw [hMul] at hseq
  exact runs_mono (by omega) hseq

/-- Full setup for `emitPpStepWitnessAt73`: sets `12..20` with exact `dcScratch` in `20`. -/
private def ppSetup73 (rNb rKb rOut rW rE rP : Fin 74) : Stmt 73 :=
  .seq (ppSetupBase73 rNb rKb rOut rW rE rP)
  (.seq ppAddTerm1_73
        ppAddTerm2_73)

private theorem ppSetup73_spec {m : Nat} {w : List OutSym}
    (rNb rKb rOut rW rE rP : Fin 74)
    (hNb : rNb.val < 12) (hKb : rKb.val < 12) (hOut : rOut.val < 12)
    (hW : rW.val < 12) (hE : rE.val < 12) (hP : rP.val < 12)
    (ρ : Regs 73) (pos : Nat) (hz : ZeroFrom 12 ρ)
    (hNbm : ρ rNb ≤ m) (hKbm : ρ rKb ≤ m) (hOutm : ρ rOut ≤ m)
    (hPm : ρ rP + ppStepSize (ρ rW) (ρ rE) ≤ m) :
    ∃ ρ1 : Regs 73,
      ZeroFrom 21 ρ1 ∧
      (∀ r : Fin 74, r.val < 12 → ρ1 r = ρ r) ∧
      ρ1 12 = ρ rNb ∧ ρ1 13 = ρ rKb ∧ ρ1 14 = ρ rOut ∧
      ρ1 15 = ρ rW ∧ ρ1 16 = ρ rE ∧ ρ1 17 = ρ rP ∧
      ρ1 18 = ρ rW + 1 ∧ ρ1 19 = ρ rP + (ρ rW + 1) ∧
      ρ1 20 = ρ rP + (ρ rW + 1) + nrSize (ρ rW + 1) (ρ rE) ∧
      Runs w (ppSetup73 rNb rKb rOut rW rE rP) ρ pos ρ1 pos (500 * m + 300) [] := by
  have hnr := nrSize_closed (ρ rW + 1) (ρ rE)
  have hStep : ppStepSize (ρ rW) (ρ rE) = (ρ rW + 1) + nrSize (ρ rW + 1) (ρ rE) + divCheckSize (ρ rW) := rfl
  have hProd1 : (ρ rE + 1) * (ρ rW + 1 + 2) ≤ m := by omega
  have hProd2 : (ρ rW + 1) * (4 * (ρ rW + 1) + 7) ≤ m := by omega
  have hEm : ρ rE ≤ m := by
    have : ρ rE + 1 ≤ (ρ rE + 1) * (ρ rW + 1 + 2) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  obtain ⟨ρ0, hz0, hlo0, h12, h13, h14, h15, h16, h17, h18, h19, h20, s0⟩ :=
    ppSetupBase73_spec (m := m) (w := w) rNb rKb rOut rW rE rP hNb hKb hOut hW hE hP ρ pos hz
      hNbm hKbm hOutm (by omega) hEm (by omega)
  have s1 := ppAddTerm1_73_spec (m := m) (w := w) ρ0 pos hz0 (by rw [h16, h18]; exact hProd1)
  set ρ1 := setR ρ0 20 (ρ0 20 + (ρ0 16 + 1) * (ρ0 18 + 2))
  have hz1 : ZeroFrom 21 ρ1 := fun j hj => by simp only [ρ1, setR_ne (by omega : j.val ≠ (20 : Fin 74).val)]; exact hz0 j hj
  have h1_18 : ρ1 18 = ρ rW + 1 := by simp [ρ1, setR_other, h18]
  have s2 := ppAddTerm2_73_spec (m := m) (w := w) ρ1 pos hz1 (by omega) (by rw [h1_18]; exact hProd2)
  set ρ2 := setR ρ1 20 (ρ1 20 + (ρ1 18 * (4 * ρ1 18 + 7) + 6 * ρ1 18 + 3))
  have hz2 : ZeroFrom 21 ρ2 := fun j hj => by simp only [ρ2, setR_ne (by omega : j.val ≠ (20 : Fin 74).val)]; exact hz1 j hj
  have hlo2 : ∀ j : Fin 74, j.val < 12 → ρ2 j = ρ j := fun j hj => by
    simp only [ρ2, ρ1, setR_ne (by omega : j.val ≠ (20 : Fin 74).val)]; exact hlo0 j hj
  have h2_20 : ρ2 20 = ρ rP + (ρ rW + 1) + nrSize (ρ rW + 1) (ρ rE) := by
    have h1_20 : ρ1 20 = ρ rP + (ρ rW + 1) + (ρ rE + 1) * (ρ rW + 1 + 2) := by
      simp [ρ1, setR_same, h20, h16, h18]
    simp only [ρ2, setR_same, h1_20, h1_18, hnr]; omega
  have hseq := runs_seq s0 (runs_seq s1 s2)
  simp only [List.nil_append] at hseq
  refine ⟨ρ2, hz2, hlo2,
    by simp [ρ2, ρ1, setR_other, h12],
    by simp [ρ2, ρ1, setR_other, h13],
    by simp [ρ2, ρ1, setR_other, h14],
    by simp [ρ2, ρ1, setR_other, h15],
    by simp [ρ2, ρ1, setR_other, h16],
    by simp [ρ2, ρ1, setR_other, h17],
    by simp [ρ2, ρ1, setR_other, h18],
    by simp [ρ2, ρ1, setR_other, h19],
    h2_20, runs_mono (by omega) hseq⟩

/-- Zero working registers `12..20` after `emitPpStepWitnessAt73`. -/
private def ppTear73 : Stmt 73 :=
  .seq (zeroReg 12) (.seq (zeroReg 13) (.seq (zeroReg 14) (.seq (zeroReg 15)
  (.seq (zeroReg 16) (.seq (zeroReg 17) (.seq (zeroReg 18) (.seq (zeroReg 19)
        (zeroReg 20))))))))

private theorem ppTear73_spec {m : Nat} {w : List OutSym}
    (ρ ρ0 : Regs 73) (pos : Nat) (hz0 : ZeroFrom 12 ρ0) (hz : ZeroFrom 21 ρ)
    (hlo : ∀ r : Fin 74, r.val < 12 → ρ r = ρ0 r)
    (h12 : ρ 12 ≤ m) (h13 : ρ 13 ≤ m) (h14 : ρ 14 ≤ m) (h15 : ρ 15 ≤ m)
    (h16 : ρ 16 ≤ m) (h17 : ρ 17 ≤ m) (h18 : ρ 18 ≤ m) (h19 : ρ 19 ≤ m) (h20 : ρ 20 ≤ m) :
    Runs w ppTear73 ρ pos ρ0 pos (60 * m + 30) [] := by
  have z12 := zeroReg_run (w := w) (12 : Fin 74) ρ pos; set σ12 := setR ρ 12 0
  have z13 := zeroReg_run (w := w) (13 : Fin 74) σ12 pos; set σ13 := setR σ12 13 0
  have z14 := zeroReg_run (w := w) (14 : Fin 74) σ13 pos; set σ14 := setR σ13 14 0
  have z15 := zeroReg_run (w := w) (15 : Fin 74) σ14 pos; set σ15 := setR σ14 15 0
  have z16 := zeroReg_run (w := w) (16 : Fin 74) σ15 pos; set σ16 := setR σ15 16 0
  have z17 := zeroReg_run (w := w) (17 : Fin 74) σ16 pos; set σ17 := setR σ16 17 0
  have z18 := zeroReg_run (w := w) (18 : Fin 74) σ17 pos; set σ18 := setR σ17 18 0
  have z19 := zeroReg_run (w := w) (19 : Fin 74) σ18 pos; set σ19 := setR σ18 19 0
  have z20 := zeroReg_run (w := w) (20 : Fin 74) σ19 pos
  have hEq : setR σ19 20 0 = ρ0 := by
    funext j
    by_cases hlt : j.val < 12
    · simp only [σ19, σ18, σ17, σ16, σ15, σ14, σ13, σ12,
        setR_ne (by omega : j.val ≠ (20 : Fin 74).val), setR_ne (by omega : j.val ≠ (19 : Fin 74).val),
        setR_ne (by omega : j.val ≠ (18 : Fin 74).val), setR_ne (by omega : j.val ≠ (17 : Fin 74).val),
        setR_ne (by omega : j.val ≠ (16 : Fin 74).val), setR_ne (by omega : j.val ≠ (15 : Fin 74).val),
        setR_ne (by omega : j.val ≠ (14 : Fin 74).val), setR_ne (by omega : j.val ≠ (13 : Fin 74).val),
        setR_ne (by omega : j.val ≠ (12 : Fin 74).val)]
      exact hlo j hlt
    · rw [hz0 j (by omega)]
      by_cases j20 : j = 20; · subst j20; simp [setR_same]
      by_cases j19 : j = 19; · subst j19; simp [σ19, setR_other, setR_same]
      by_cases j18 : j = 18; · subst j18; simp [σ19, σ18, setR_other, setR_same]
      by_cases j17 : j = 17; · subst j17; simp [σ19, σ18, σ17, setR_other, setR_same]
      by_cases j16 : j = 16; · subst j16; simp [σ19, σ18, σ17, σ16, setR_other, setR_same]
      by_cases j15 : j = 15; · subst j15; simp [σ19, σ18, σ17, σ16, σ15, setR_other, setR_same]
      by_cases j14 : j = 14; · subst j14; simp [σ19, σ18, σ17, σ16, σ15, σ14, setR_other, setR_same]
      by_cases j13 : j = 13; · subst j13; simp [σ19, σ18, σ17, σ16, σ15, σ14, σ13, setR_other, setR_same]
      by_cases j12 : j = 12; · subst j12; simp [σ19, σ18, σ17, σ16, σ15, σ14, σ13, σ12, setR_other, setR_same]
      have hj21 : 21 ≤ j.val := by
        have hne : ∀ (a : Fin 74), j ≠ a → j.val ≠ a.val := fun a h e => h (Fin.ext e)
        have := hne 20 j20; have := hne 19 j19; have := hne 18 j18; have := hne 17 j17
        have := hne 16 j16; have := hne 15 j15; have := hne 14 j14; have := hne 13 j13; have := hne 12 j12
        omega
      simp only [σ19, σ18, σ17, σ16, σ15, σ14, σ13, σ12,
        setR_ne (by omega : j.val ≠ (20 : Fin 74).val), setR_ne (by omega : j.val ≠ (19 : Fin 74).val),
        setR_ne (by omega : j.val ≠ (18 : Fin 74).val), setR_ne (by omega : j.val ≠ (17 : Fin 74).val),
        setR_ne (by omega : j.val ≠ (16 : Fin 74).val), setR_ne (by omega : j.val ≠ (15 : Fin 74).val),
        setR_ne (by omega : j.val ≠ (14 : Fin 74).val), setR_ne (by omega : j.val ≠ (13 : Fin 74).val),
        setR_ne (by omega : j.val ≠ (12 : Fin 74).val)]
      exact hz j hj21
  have hseq := runs_seq z12 (runs_seq z13 (runs_seq z14 (runs_seq z15
    (runs_seq z16 (runs_seq z17 (runs_seq z18 (runs_seq z19 z20)))))))
  simp only [List.nil_append] at hseq
  rw [hEq] at hseq
  have r13 : σ12 13 = ρ 13 := by simp [σ12, setR_other]
  have r14 : σ13 14 = ρ 14 := by simp [σ13, σ12, setR_other]
  have r15 : σ14 15 = ρ 15 := by simp [σ14, σ13, σ12, setR_other]
  have r16 : σ15 16 = ρ 16 := by simp [σ15, σ14, σ13, σ12, setR_other]
  have r17 : σ16 17 = ρ 17 := by simp [σ16, σ15, σ14, σ13, σ12, setR_other]
  have r18 : σ17 18 = ρ 18 := by simp [σ17, σ16, σ15, σ14, σ13, σ12, setR_other]
  have r19 : σ18 19 = ρ 19 := by simp [σ18, σ17, σ16, σ15, σ14, σ13, σ12, setR_other]
  have r20 : σ19 20 = ρ 20 := by simp [σ19, σ18, σ17, σ16, σ15, σ14, σ13, σ12, setR_other]
  rw [r13, r14, r15, r16, r17, r18, r19, r20] at hseq
  exact runs_mono (by omega) hseq

/-- Full verified `ppStepWitnessG` emitter on `Stmt 73` (`ZeroFrom 12`).
    Also emits `(ppStepWitnessG ...).reverse` via `ppStepWitnessG_reverse`. -/
def emitPpStepWitnessAt73 (rNb rKb rOut rW rE rP : Fin 74) : Stmt 73 :=
  .seq (ppSetup73 rNb rKb rOut rW rE rP)
  (.seq (call61On73 (emitNthRootCleanAt61 0 5 6 4 7))
  (.seq (call37On73 (emitDivCheckAt 0 1 5 2 3 6 8))
  (.seq (call61On73 (emitNthRootCleanRevAt61 0 5 6 4 7))
        ppTear73)))

private theorem ppStepFull_cost_le (ww C D m : Nat) :
    (500 * m + 300) + ((2 * (ww + 1) * (C + 1000 * m + 350) + 400 * m + 250) +
    ((D + 23500 * m + 12000) +
    ((2 * (ww + 1) * (C + 1000 * m + 350) + 400 * m + 250) + (60 * m + 30)))) ≤
    4 * (ww + 1) * (C + 1000 * m + 350) + D + 25000 * m + 13000 := by
  have h4 : 2 * (ww + 1) * (C + 1000 * m + 350) + 2 * (ww + 1) * (C + 1000 * m + 350) =
      4 * (ww + 1) * (C + 1000 * m + 350) := by
    rw [← Nat.add_mul, ← Nat.add_mul]
  omega

theorem emitPpStepWitnessAt73_spec {m : Nat} {w : List OutSym}
    (rNb rKb rOut rW rE rP : Fin 74)
    (hNb : rNb.val < 12) (hKb : rKb.val < 12) (hOut : rOut.val < 12)
    (hW : rW.val < 12) (hE : rE.val < 12) (hP : rP.val < 12)
    (ρ : Regs 73) (pos : Nat) (hz : ZeroFrom 12 ρ)
    (hWpos : 1 ≤ ρ rW)
    (hNm : ρ rNb + (ρ rW + 1) ≤ m) (hKm : ρ rKb + (ρ rW + 1) ≤ m)
    (hPm : ρ rP + ppStepSize (ρ rW) (ρ rE) ≤ m) (hOm : ρ rOut < m)
    (hNP : Out (ρ rNb) (ρ rW + 1) (ρ rP) (ppStepSize (ρ rW) (ρ rE)))
    (hKP : Out (ρ rKb) (ρ rW + 1) (ρ rP) (ppStepSize (ρ rW) (ρ rE)))
    (hOP : ρ rOut < ρ rP ∨ ρ rP + ppStepSize (ρ rW) (ρ rE) ≤ ρ rOut) :
    Runs w (emitPpStepWitnessAt73 rNb rKb rOut rW rE rP) ρ pos ρ pos
      (ppStepAtCost (ρ rW) (ρ rE) m)
      (encodeQuantumGates (compile m (ppStepWitnessG (ρ rNb) (ρ rKb) (ρ rOut) (ρ rW) (ρ rE) (ρ rP)))) := by
  generalize hNbeq : ρ rNb = Nb
  generalize hKbeq : ρ rKb = Kb
  generalize hOeq : ρ rOut = out
  generalize hWeq : ρ rW = ww
  generalize hEeq : ρ rE = e
  generalize hPeq : ρ rP = p
  simp only [hNbeq, hKbeq, hOeq, hWeq, hEeq, hPeq] at hWpos hNm hKm hPm hOm hNP hKP hOP
  have hStep : ppStepSize ww e = (ww + 1) + nrSize (ww + 1) e + divCheckSize ww := rfl
  obtain ⟨ρS, hSz, hSlo, hS12, hS13, hS14, hS15, hS16, hS17, hS18, hS19, hS20, hSetup⟩ :=
    ppSetup73_spec (m := m) (w := w) rNb rKb rOut rW rE rP hNb hKb hOut hW hE hP ρ pos hz
      (by rw [hNbeq]; omega) (by rw [hKbeq]; omega) (by rw [hOeq]; omega)
      (by rw [hPeq, hWeq, hEeq]; exact hPm)
  simp only [hNbeq, hKbeq, hOeq, hWeq, hEeq, hPeq] at hS12 hS13 hS14 hS15 hS16 hS17 hS18 hS19 hS20 hSetup
  have hpW : p + (ww + 1) ≤ m := by omega
  have hnrM : p + (ww + 1) + nrSize (ww + 1) e ≤ m := by omega
  have hdcM : p + (ww + 1) + nrSize (ww + 1) e + divCheckSize ww ≤ m := by omega
  have hNbNr : Out Nb (ww + 1) (p + (ww + 1)) (nrSize (ww + 1) e) := by unfold Out at hNP ⊢; omega
  have hpNr : Out p (ww + 1) (p + (ww + 1)) (nrSize (ww + 1) e) := Or.inl (Nat.le_refl _)
  have hNbDc : Out Nb (ww + 1) (p + (ww + 1) + nrSize (ww + 1) e) (divCheckSize ww) := by unfold Out at hNP ⊢; omega
  have hKbDc : Out Kb (ww + 1) (p + (ww + 1) + nrSize (ww + 1) e) (divCheckSize ww) := by unfold Out at hKP ⊢; omega
  have hpDc : Out p (ww + 1) (p + (ww + 1) + nrSize (ww + 1) e) (divCheckSize ww) := Or.inl (Nat.le_add_right _ _)
  have hOutDc : out < p + (ww + 1) + nrSize (ww + 1) e ∨ p + (ww + 1) + nrSize (ww + 1) e + divCheckSize ww ≤ out := by omega
  let τ61 : Regs 61 := fun i => ρS (shiftReg 12 61 i)
  have hτ61z : ZeroFrom 12 τ61 := fun i hi => hSz _ (by simp [shiftReg]; omega)
  have h61_0 : τ61 0 = Nb := by change ρS 12 = _; exact hS12
  have h61_5 : τ61 5 = p := by change ρS 17 = _; exact hS17
  have h61_6 : τ61 6 = ww + 1 := by change ρS 18 = _; exact hS18
  have h61_4 : τ61 4 = e := by change ρS 16 = _; exact hS16
  have h61_7 : τ61 7 = p + (ww + 1) := by change ρS 19 = _; exact hS19
  have hPrep61 := emitNthRootCleanAt61_spec (m := m) (w := w) 0 5 6 4 7
    (by decide) (by decide) (by decide) (by decide) (by decide)
    τ61 pos hτ61z
    (by rw [h61_6]; exact Nat.succ_pos ww)
    (by rw [h61_0, h61_6]; exact hNm)
    (by rw [h61_5, h61_6]; exact hpW)
    (by rw [h61_7, h61_6, h61_4]; exact hnrM)
    (by rw [h61_0, h61_6, h61_7, h61_4]; exact hNbNr)
    (by rw [h61_5, h61_6, h61_7, h61_4]; exact hpNr)
  simp only [h61_0, h61_5, h61_6, h61_4, h61_7] at hPrep61
  have hPrep := runs_call61On73 hPrep61 ρS (fun _ => rfl)
  let τ37 : Regs 37 := fun i => ρS (shiftReg 12 61 (liftReg (by decide : 37 ≤ 61) i))
  have hτ37z : ZeroFrom 12 τ37 := fun i hi => hSz _ (by simp [shiftReg, liftReg]; omega)
  have h37_0 : τ37 0 = Nb := by change ρS 12 = _; exact hS12
  have h37_1 : τ37 1 = Kb := by change ρS 13 = _; exact hS13
  have h37_5 : τ37 5 = p := by change ρS 17 = _; exact hS17
  have h37_2 : τ37 2 = out := by change ρS 14 = _; exact hS14
  have h37_3 : τ37 3 = ww := by change ρS 15 = _; exact hS15
  have h37_6 : τ37 6 = ww + 1 := by change ρS 18 = _; exact hS18
  have h37_8 : τ37 8 = p + (ww + 1) + nrSize (ww + 1) e := by change ρS 20 = _; exact hS20
  have hMid37 := emitDivCheckAt_spec (m := m) (w := w) 0 1 5 2 3 6 8
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    τ37 pos hτ37z
    (by rw [h37_6, h37_3])
    (by rw [h37_3]; exact hWpos)
    (by rw [h37_0, h37_3]; exact hNm)
    (by rw [h37_1, h37_3]; exact hKm)
    (by rw [h37_5, h37_3]; exact hpW)
    (by rw [h37_8, h37_3]; exact hdcM)
    (by rw [h37_2]; exact hOm)
    (by rw [h37_0, h37_3, h37_8]; exact hNbDc)
    (by rw [h37_1, h37_3, h37_8]; exact hKbDc)
    (by rw [h37_5, h37_3, h37_8]; exact hpDc)
    (by rw [h37_2, h37_8, h37_3]; exact hOutDc)
  simp only [h37_0, h37_1, h37_5, h37_2, h37_3, h37_8] at hMid37
  have hMid := runs_call37On73 hMid37 ρS (fun _ => rfl)
  have hRev61 := emitNthRootCleanRevAt61_spec (m := m) (w := w) 0 5 6 4 7
    (by decide) (by decide) (by decide) (by decide) (by decide)
    τ61 pos hτ61z
    (by rw [h61_6]; exact Nat.succ_pos ww)
    (by rw [h61_0, h61_6]; exact hNm)
    (by rw [h61_5, h61_6]; exact hpW)
    (by rw [h61_7, h61_6, h61_4]; exact hnrM)
    (by rw [h61_0, h61_6, h61_7, h61_4]; exact hNbNr)
    (by rw [h61_5, h61_6, h61_7, h61_4]; exact hpNr)
  simp only [h61_0, h61_5, h61_6, h61_4, h61_7] at hRev61
  have hRev := runs_call61On73 hRev61 ρS (fun _ => rfl)
  have hEm : e ≤ m := by
    have hnr := nrSize_closed (ww + 1) e
    have : e + 1 ≤ (e + 1) * (ww + 1 + 2) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hTear := ppTear73_spec (m := m) (w := w) ρS ρ pos hz hSz hSlo
    (by rw [hS12]; exact Nat.le_trans (Nat.le_add_right _ _) hNm)
    (by rw [hS13]; exact Nat.le_trans (Nat.le_add_right _ _) hKm)
    (by rw [hS14]; exact Nat.le_of_lt hOm)
    (by rw [hS15]; exact Nat.le_trans (Nat.le_succ _) (Nat.le_trans (Nat.le_add_left _ _) hNm))
    (by rw [hS16]; exact hEm)
    (by rw [hS17]; exact Nat.le_trans (Nat.le_add_right _ _) hpW)
    (by rw [hS18]; exact Nat.le_trans (Nat.le_add_left _ _) hNm)
    (by rw [hS19]; exact hpW)
    (by rw [hS20]; exact hnrM)
  have hAll := runs_seq hSetup (runs_seq hPrep (runs_seq hMid (runs_seq hRev hTear)))
  simp only [List.nil_append, List.append_nil, ← encodeQuantumGates_compile_append] at hAll
  have hout : nthRootCleanG Nb p (ww + 1) e (p + (ww + 1)) ++
      (divCheckG Nb Kb p out ww (p + (ww + 1) + nrSize (ww + 1) e) ++
       (nthRootCleanG Nb p (ww + 1) e (p + (ww + 1))).reverse) =
      ppStepWitnessG Nb Kb out ww e p := by
    unfold ppStepWitnessG; simp [List.append_assoc]
  rw [hout] at hAll
  unfold emitPpStepWitnessAt73 ppStepAtCost
  exact runs_mono (ppStepFull_cost_le ww (cpAtCost (ww + 1) e m)
    ((ww + 1) * ((ww + 1) * (5760 * m + 990) + 21900 * m + 7760)) m) hAll


/-! ## 6b. Verified `primePowerWitnessG` and reverse emitters on `Stmt 85` (`ZeroFrom 12`) -/

private def call73On85 (s : Stmt 73) : Stmt 85 :=
  shiftStmt 12 s

private theorem runs_call73On85 {w : List OutSym} {s : Stmt 73}
    {σ : Regs 73} {p0 B : Nat} {o : List OutSym}
    (hr : Runs w s σ p0 σ p0 B o) (ρ : Regs 85)
    (hρ : ∀ i : Fin 74, ρ (shiftReg 12 73 i) = σ i) :
    Runs w (call73On85 s) ρ p0 ρ p0 B o :=
  runs_shiftStmt_self hr ρ hρ

private def call25On85 (s : Stmt 25) : Stmt 85 :=
  shiftStmt 12 (liftStmt (by decide : 25 ≤ 73) s)

private theorem runs_call25On85 {w : List OutSym} {s : Stmt 25}
    {σ : Regs 25} {p0 B : Nat} {o : List OutSym}
    (hr : Runs w s σ p0 σ p0 B o) (ρ : Regs 85)
    (hρ : ∀ i : Fin 26, ρ (shiftReg 12 73 (liftReg (by decide : 25 ≤ 73) i)) = σ i) :
    Runs w (call25On85 s) ρ p0 ρ p0 B o := by
  let τ : Regs 73 := fun j => ρ (shiftReg 12 73 j)
  have h1 : Runs w (liftStmt (by decide : 25 ≤ 73) s) τ p0 τ p0 B o :=
    runs_liftStmt_self (by decide : 25 ≤ 73) hr τ hρ
  exact runs_shiftStmt_self h1 ρ (fun _ => rfl)

private theorem ppStepAtCost_mono (w e1 e2 m : Nat) (h : e1 ≤ e2) :
    ppStepAtCost w e1 m ≤ ppStepAtCost w e2 m := by
  unfold ppStepAtCost cpAtCost
  have h1 : (e1 + 1) * ((w + 1) * ((w + 1) * (10368 * m + 3100) + 24700 * m + 13800) + 4800 * m + 2000) ≤
      (e2 + 1) * ((w + 1) * ((w + 1) * (10368 * m + 3100) + 24700 * m + 13800) + 4800 * m + 2000) :=
    Nat.mul_le_mul_right _ (Nat.add_le_add_right h 1)
  have h2 := Nat.mul_le_mul_left (4 * (w + 1)) (show
      ((e1 + 1) * ((w + 1) * ((w + 1) * (10368 * m + 3100) + 24700 * m + 13800) + 4800 * m + 2000) +
        3600 * m + 2200) + 1000 * m + 350 ≤
      ((e2 + 1) * ((w + 1) * ((w + 1) * (10368 * m + 3100) + 24700 * m + 13800) + 4800 * m + 2000) +
        3600 * m + 2200) + 1000 * m + 350 by omega)
  omega

/-- Cost bound for one `emitPrimePowerWitnessAt85` or `emitPrimePowerWitnessRevAt85` call. -/
def ppSweepAtCost (w m : Nat) : Nat :=
  (w - 1) * (2 * ppStepAtCost w w m + 900 * m + 300) + 1900 * m + 950

/-- Forward sweep suffix helper for loop induction. -/
private def ppSweepFwdFrom (Nb Kb w p : Nat) : Nat → Nat → List AG
  | _, 0 => []
  | j, k + 1 =>
      ppStepWitnessG Nb Kb (p + j) w (j + 2) (p + w) ++
      ppSweepFwdFrom Nb Kb w p (j + 1) k

private theorem ppSweepFwd_append_from (Nb Kb w p : Nat) :
    ∀ (k j : Nat),
      ppSweepFwd Nb Kb w p j ++ ppSweepFwdFrom Nb Kb w p j k =
      ppSweepFwd Nb Kb w p (j + k)
  | 0, j => by simp [ppSweepFwdFrom]
  | k + 1, j => by
    simp only [ppSweepFwdFrom, ← List.append_assoc]
    have h1 : ppSweepFwd Nb Kb w p j ++ ppStepWitnessG Nb Kb (p + j) w (j + 2) (p + w) =
        ppSweepFwd Nb Kb w p (j + 1) := rfl
    rw [h1, ppSweepFwd_append_from Nb Kb w p k (j + 1)]
    congr 1; omega

/-- Setup working registers `12..18, 20` for `emitPrimePowerWitnessAt85`:
    12 = Nb, 13 = Kb, 14 = out, 15 = w, 16 = p, 17 = p + w, 18 = w - 1, 19 = 0, 20 = w - 1. -/
private def ppwSetup85 (rNb rKb rOut rW rP : Fin 86) : Stmt 85 :=
  .seq (addCopies rNb 12 24 1)
  (.seq (addCopies rKb 13 24 1)
  (.seq (addCopies rOut 14 24 1)
  (.seq (addCopies rW 15 24 1)
  (.seq (addCopies rP 16 24 1)
  (.seq (addCopies 16 17 24 1)
  (.seq (addCopies 15 17 24 1)
  (.seq (addCopies 15 18 24 1)
  (.seq (.dec 18)
        (addCopies 18 20 24 1)))))))))

private theorem ppwSetup85_spec {m : Nat} {w : List OutSym}
    (rNb rKb rOut rW rP : Fin 86)
    (hNb : rNb.val < 12) (hKb : rKb.val < 12) (hOut : rOut.val < 12)
    (hW : rW.val < 12) (hP : rP.val < 12)
    (ρ : Regs 85) (pos : Nat) (hz : ZeroFrom 12 ρ)
    (hNbm : ρ rNb ≤ m) (hKbm : ρ rKb ≤ m) (hOutm : ρ rOut ≤ m)
    (hWm : ρ rW ≤ m) (hPm : ρ rP ≤ m) :
    ∃ ρ1 : Regs 85,
      ZeroFrom 21 ρ1 ∧
      (∀ r : Fin 86, r.val < 12 → ρ1 r = ρ r) ∧
      ρ1 12 = ρ rNb ∧ ρ1 13 = ρ rKb ∧ ρ1 14 = ρ rOut ∧
      ρ1 15 = ρ rW ∧ ρ1 16 = ρ rP ∧ ρ1 17 = ρ rP + ρ rW ∧
      ρ1 18 = ρ rW - 1 ∧ ρ1 19 = 0 ∧ ρ1 20 = ρ rW - 1 ∧
      Runs w (ppwSetup85 rNb rKb rOut rW rP) ρ pos ρ1 pos (160 * m + 110) [] := by
  have a1 := addCopies_spec (w := w) rNb 12 24 (fin_ne_of_lt hNb) (fin_ne_of_lt (by omega)) (by decide) 1 ρ pos (hz 24 (by decide))
  set σ1 := setR ρ 12 (ρ 12 + 1 * ρ rNb)
  have h1z : ZeroFrom 13 σ1 := fun j hj => by simp only [σ1, setR_ne (by omega : j.val ≠ (12 : Fin 86).val)]; exact hz j (by omega)
  have h1lo : ∀ j : Fin 86, j.val < 12 → σ1 j = ρ j := fun j hj => setR_ne (by omega : j.val ≠ (12 : Fin 86).val)
  have a2 := addCopies_spec (w := w) rKb 13 24 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (by decide) 1 σ1 pos (h1z 24 (by decide))
  set σ2 := setR σ1 13 (σ1 13 + 1 * σ1 rKb)
  have h2z : ZeroFrom 14 σ2 := fun j hj => by simp only [σ2, setR_ne (by omega : j.val ≠ (13 : Fin 86).val)]; exact h1z j (by omega)
  have h2lo : ∀ j : Fin 86, j.val < 12 → σ2 j = ρ j := fun j hj => by simp only [σ2, setR_ne (by omega : j.val ≠ (13 : Fin 86).val)]; exact h1lo j hj
  have a3 := addCopies_spec (w := w) rOut 14 24 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (by decide) 1 σ2 pos (h2z 24 (by decide))
  set σ3 := setR σ2 14 (σ2 14 + 1 * σ2 rOut)
  have h3z : ZeroFrom 15 σ3 := fun j hj => by simp only [σ3, setR_ne (by omega : j.val ≠ (14 : Fin 86).val)]; exact h2z j (by omega)
  have h3lo : ∀ j : Fin 86, j.val < 12 → σ3 j = ρ j := fun j hj => by simp only [σ3, setR_ne (by omega : j.val ≠ (14 : Fin 86).val)]; exact h2lo j hj
  have a4 := addCopies_spec (w := w) rW 15 24 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (by decide) 1 σ3 pos (h3z 24 (by decide))
  set σ4 := setR σ3 15 (σ3 15 + 1 * σ3 rW)
  have h4z : ZeroFrom 16 σ4 := fun j hj => by simp only [σ4, setR_ne (by omega : j.val ≠ (15 : Fin 86).val)]; exact h3z j (by omega)
  have h4lo : ∀ j : Fin 86, j.val < 12 → σ4 j = ρ j := fun j hj => by simp only [σ4, setR_ne (by omega : j.val ≠ (15 : Fin 86).val)]; exact h3lo j hj
  have a5 := addCopies_spec (w := w) rP 16 24 (fin_ne_of_lt (by omega)) (fin_ne_of_lt (by omega)) (by decide) 1 σ4 pos (h4z 24 (by decide))
  set σ5 := setR σ4 16 (σ4 16 + 1 * σ4 rP)
  have h5z : ZeroFrom 17 σ5 := fun j hj => by simp only [σ5, setR_ne (by omega : j.val ≠ (16 : Fin 86).val)]; exact h4z j (by omega)
  have h5lo : ∀ j : Fin 86, j.val < 12 → σ5 j = ρ j := fun j hj => by simp only [σ5, setR_ne (by omega : j.val ≠ (16 : Fin 86).val)]; exact h4lo j hj
  have h5_12 : σ5 12 = ρ rNb := by simp [σ5, σ4, σ3, σ2, σ1, setR_other, setR_same, hz 12 (by decide)]
  have h5_13 : σ5 13 = ρ rKb := by simp [σ5, σ4, σ3, σ2, setR_other, setR_same, h1z 13 (by decide), h1lo rKb hKb]
  have h5_14 : σ5 14 = ρ rOut := by simp [σ5, σ4, σ3, setR_other, setR_same, h2z 14 (by decide), h2lo rOut hOut]
  have h5_15 : σ5 15 = ρ rW := by simp [σ5, σ4, setR_other, setR_same, h3z 15 (by decide), h3lo rW hW]
  have h5_16 : σ5 16 = ρ rP := by simp [σ5, setR_same, h4z 16 (by decide), h4lo rP hP]
  have a6 := addCopies_spec (w := w) (16 : Fin 86) 17 24 (by decide) (by decide) (by decide) 1 σ5 pos (h5z 24 (by decide))
  set σ6 := setR σ5 17 (σ5 17 + 1 * σ5 16)
  have a7 := addCopies_spec (w := w) (15 : Fin 86) 17 24 (by decide) (by decide) (by decide) 1 σ6 pos (by simp [σ6, setR_other, h5z 24 (by decide)])
  set σ7 := setR σ6 17 (σ6 17 + 1 * σ6 15)
  have h7_17 : σ7 17 = ρ rP + ρ rW := by simp [σ7, σ6, setR_same, setR_other, h5z 17 (by decide), h5_16, h5_15]
  have a8 := addCopies_spec (w := w) (15 : Fin 86) 18 24 (by decide) (by decide) (by decide) 1 σ7 pos (by simp [σ7, σ6, setR_other, h5z 24 (by decide)])
  set σ8 := setR σ7 18 (σ7 18 + 1 * σ7 15)
  have a9 : Runs w (.dec (18 : Fin 86)) σ8 pos (setR σ8 18 (σ8 18 - 1)) pos 2 [] := ⟨2, Nat.le_refl _, Exec.dec 18 σ8 pos⟩
  set σ9 := setR σ8 18 (σ8 18 - 1)
  have h9_18 : σ9 18 = ρ rW - 1 := by simp [σ9, σ8, σ7, σ6, setR_same, setR_other, h5z 18 (by decide), h5_15]
  have h9_20 : σ9 20 = 0 := by simp [σ9, σ8, σ7, σ6, setR_other, h5z 20 (by decide)]
  have a10 := addCopies_spec (w := w) (18 : Fin 86) 20 24 (by decide) (by decide) (by decide) 1 σ9 pos
    (by simp [σ9, σ8, σ7, σ6, setR_other, h5z 24 (by decide)])
  set σ10 := setR σ9 20 (σ9 20 + 1 * σ9 18)
  have h10z : ZeroFrom 21 σ10 := fun j hj => by
    simp only [σ10, σ9, σ8, σ7, σ6,
      setR_ne (by omega : j.val ≠ (20 : Fin 86).val),
      setR_ne (by omega : j.val ≠ (18 : Fin 86).val),
      setR_ne (by omega : j.val ≠ (17 : Fin 86).val)]
    exact h5z j (by omega)
  have h10lo : ∀ j : Fin 86, j.val < 12 → σ10 j = ρ j := fun j hj => by
    simp only [σ10, σ9, σ8, σ7, σ6,
      setR_ne (by omega : j.val ≠ (20 : Fin 86).val),
      setR_ne (by omega : j.val ≠ (18 : Fin 86).val),
      setR_ne (by omega : j.val ≠ (17 : Fin 86).val)]
    exact h5lo j hj
  have hseq := runs_seq a1 (runs_seq a2 (runs_seq a3 (runs_seq a4 (runs_seq a5
    (runs_seq a6 (runs_seq a7 (runs_seq a8 (runs_seq a9 a10))))))))
  simp only [List.nil_append] at hseq
  have h6_15 : σ6 15 = ρ rW := by simp [σ6, setR_other, h5_15]
  have h7_15 : σ7 15 = ρ rW := by simp [σ7, setR_other, h6_15]
  rw [h1lo rKb hKb, h2lo rOut hOut, h3lo rW hW, h4lo rP hP, h5_16, h6_15, h7_15, h9_18] at hseq
  refine ⟨σ10, h10z, h10lo,
    by simp [σ10, σ9, σ8, σ7, σ6, setR_other, h5_12],
    by simp [σ10, σ9, σ8, σ7, σ6, setR_other, h5_13],
    by simp [σ10, σ9, σ8, σ7, σ6, setR_other, h5_14],
    by simp [σ10, σ9, σ8, σ7, σ6, setR_other, h5_15],
    by simp [σ10, σ9, σ8, σ7, σ6, setR_other, h5_16],
    by simp [σ10, σ9, σ8, setR_other, h7_17],
    by simp [σ10, setR_other, h9_18],
    by simp [σ10, σ9, σ8, σ7, σ6, setR_other, h5z 19 (by decide)],
    by simp [σ10, setR_same, h9_18, h9_20],
    runs_mono (by omega) hseq⟩

/-- Compute live pointers `21 := p + j` and `22 := j + 2` from `16 = p` and `19 = j`. -/
private def ppwLivePtrs85 : Stmt 85 :=
  .seq (addCopies 16 21 24 1)
  (.seq (addCopies 19 21 24 1)
  (.seq (addCopies 19 22 24 1)
  (.seq (.inc 22)
        (.inc 22))))

private theorem ppwLivePtrs85_spec {m : Nat} {w : List OutSym}
    (ρ : Regs 85) (pos : Nat) (hz : ZeroFrom 21 ρ)
    (h16 : ρ 16 ≤ m) (h19 : ρ 19 ≤ m) :
    Runs w ppwLivePtrs85 ρ pos (setR (setR ρ 21 (ρ 16 + ρ 19)) 22 (ρ 19 + 2)) pos (48 * m + 40) [] := by
  have a1 := addCopies_spec (w := w) (16 : Fin 86) 21 24 (by decide) (by decide) (by decide) 1 ρ pos (hz 24 (by decide))
  set σ1 := setR ρ 21 (ρ 21 + 1 * ρ 16)
  have a2 := addCopies_spec (w := w) (19 : Fin 86) 21 24 (by decide) (by decide) (by decide) 1 σ1 pos (by simp [σ1, setR_other, hz 24 (by decide)])
  set σ2 := setR σ1 21 (σ1 21 + 1 * σ1 19)
  have a3 := addCopies_spec (w := w) (19 : Fin 86) 22 24 (by decide) (by decide) (by decide) 1 σ2 pos (by simp [σ2, σ1, setR_other, hz 24 (by decide)])
  set σ3 := setR σ2 22 (σ2 22 + 1 * σ2 19)
  have a4 : Runs w (.inc (22 : Fin 86)) σ3 pos (setR σ3 22 (σ3 22 + 1)) pos 1 [] := ⟨1, Nat.le_refl _, Exec.inc 22 σ3 pos⟩
  set σ4 := setR σ3 22 (σ3 22 + 1)
  have a5 : Runs w (.inc (22 : Fin 86)) σ4 pos (setR σ4 22 (σ4 22 + 1)) pos 1 [] := ⟨1, Nat.le_refl _, Exec.inc 22 σ4 pos⟩
  have hEq : setR σ4 22 (σ4 22 + 1) = setR (setR ρ 21 (ρ 16 + ρ 19)) 22 (ρ 19 + 2) := by
    funext j
    by_cases j22 : j = 22
    · subst j22
      have h2_19 : σ2 19 = ρ 19 := by simp [σ2, σ1, setR_other]
      have h2_22 : σ2 22 = 0 := by simp [σ2, σ1, setR_other, hz 22 (by decide)]
      simp [σ4, σ3, setR_same, h2_19, h2_22]
    by_cases j21 : j = 21
    · subst j21
      have h1_19 : σ1 19 = ρ 19 := by simp [σ1, setR_other]
      simp [σ4, σ3, σ2, σ1, setR_other, setR_same, hz 21 (by decide)]
    simp [σ4, σ3, σ2, σ1, setR_other, j22, j21]
  have hseq := runs_seq a1 (runs_seq a2 (runs_seq a3 (runs_seq a4 a5)))
  simp only [List.nil_append] at hseq
  rw [hEq] at hseq
  have h1_19 : σ1 19 = ρ 19 := by simp [σ1, setR_other]
  have h2_19 : σ2 19 = ρ 19 := by simp [σ2, setR_other, h1_19]
  rw [h1_19, h2_19] at hseq
  exact runs_mono (by omega) hseq

/-- One forward sweep step on `Stmt 85`: emit `ppStepWitnessG`, `inc 19`, `dec 20`, zero `21, 22`. -/
private def ppwFwdStep85 : Stmt 85 :=
  .seq ppwLivePtrs85
  (.seq (call73On85 (emitPpStepWitnessAt73 0 1 9 3 10 5))
  (.seq (.inc 19)
  (.seq (.dec 20)
  (.seq (zeroReg 21)
        (zeroReg 22)))))

private theorem ppwFwdStep85_spec {m : Nat} {w : List OutSym}
    (Nb Kb ww p j cnt : Nat) (ρ : Regs 85) (pos : Nat)
    (hz : ZeroFrom 21 ρ)
    (h12 : ρ 12 = Nb) (h13 : ρ 13 = Kb) (h15 : ρ 15 = ww)
    (h16 : ρ 16 = p) (h17 : ρ 17 = p + ww)
    (h19 : ρ 19 = j) (h20 : ρ 20 = cnt + 1)
    (hWpos : 2 ≤ ww) (hj : j + 1 ≤ ww - 1)
    (hNm : Nb + (ww + 1) ≤ m) (hKm : Kb + (ww + 1) ≤ m)
    (hPm : p + ppSweepSize ww ≤ m)
    (hNP : Out Nb (ww + 1) p (ppSweepSize ww))
    (hKP : Out Kb (ww + 1) p (ppSweepSize ww)) :
    Runs w ppwFwdStep85 ρ pos (setR (setR ρ 19 (j + 1)) 20 cnt) pos
      (ppStepAtCost ww ww m + 60 * m + 50)
      (encodeQuantumGates (compile m (ppStepWitnessG Nb Kb (p + j) ww (j + 2) (p + ww)))) := by
  have hSw : ppSweepSize ww = ww + ww + ppStepSize ww ww := rfl
  have hStepMono : ppStepSize ww (j + 2) ≤ ppStepSize ww ww := ppStepSize_mono ww (j + 2) ww (by omega)
  have hCostMono : ppStepAtCost ww (j + 2) m ≤ ppStepAtCost ww ww m := ppStepAtCost_mono ww (j + 2) ww m (by omega)
  have s1 := ppwLivePtrs85_spec (m := m) (w := w) ρ pos hz (by omega) (by omega)
  set ρ1 := setR (setR ρ 21 (ρ 16 + ρ 19)) 22 (ρ 19 + 2)
  let τ73 : Regs 73 := fun i => ρ1 (shiftReg 12 73 i)
  have hτ73z : ZeroFrom 12 τ73 := fun i hi => by
    change ρ1 (shiftReg 12 73 i) = 0
    simp only [ρ1, setR_ne (by simp [shiftReg]; omega : (shiftReg 12 73 i).val ≠ (22 : Fin 86).val),
      setR_ne (by simp [shiftReg]; omega : (shiftReg 12 73 i).val ≠ (21 : Fin 86).val)]
    exact hz _ (by simp [shiftReg]; omega)
  have h73_0 : τ73 0 = Nb := by change ρ1 12 = _; simp [ρ1, setR_other, h12]
  have h73_1 : τ73 1 = Kb := by change ρ1 13 = _; simp [ρ1, setR_other, h13]
  have h73_9 : τ73 9 = p + j := by change ρ1 21 = _; simp [ρ1, setR_other, setR_same, h16, h19]
  have h73_3 : τ73 3 = ww := by change ρ1 15 = _; simp [ρ1, setR_other, h15]
  have h73_10 : τ73 10 = j + 2 := by change ρ1 22 = _; simp [ρ1, setR_same, h19]
  have h73_5 : τ73 5 = p + ww := by change ρ1 17 = _; simp [ρ1, setR_other, h17]
  have s2_73 := emitPpStepWitnessAt73_spec (m := m) (w := w) 0 1 9 3 10 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    τ73 pos hτ73z
    (by rw [h73_3]; omega)
    (by rw [h73_0, h73_3]; exact hNm)
    (by rw [h73_1, h73_3]; exact hKm)
    (by rw [h73_5, h73_3, h73_10]; omega)
    (by rw [h73_9]; omega)
    (by rw [h73_0, h73_3, h73_5, h73_10]; unfold Out at hNP ⊢; omega)
    (by rw [h73_1, h73_3, h73_5, h73_10]; unfold Out at hKP ⊢; omega)
    (by rw [h73_9, h73_5]; exact Or.inl (by omega))
  simp only [h73_0, h73_1, h73_9, h73_3, h73_10, h73_5] at s2_73
  have s2 := runs_call73On85 s2_73 ρ1 (fun _ => rfl)
  have s3 : Runs w (.inc (19 : Fin 86)) ρ1 pos (setR ρ1 19 (ρ1 19 + 1)) pos 1 [] := ⟨1, Nat.le_refl _, Exec.inc 19 ρ1 pos⟩
  set ρ2 := setR ρ1 19 (ρ1 19 + 1)
  have s4 : Runs w (.dec (20 : Fin 86)) ρ2 pos (setR ρ2 20 (ρ2 20 - 1)) pos 2 [] := ⟨2, Nat.le_refl _, Exec.dec 20 ρ2 pos⟩
  set ρ3 := setR ρ2 20 (ρ2 20 - 1)
  have s5 := zeroReg_run (w := w) (21 : Fin 86) ρ3 pos
  set ρ4 := setR ρ3 21 0
  have s6 := zeroReg_run (w := w) (22 : Fin 86) ρ4 pos
  have hEq : setR ρ4 22 0 = setR (setR ρ 19 (j + 1)) 20 cnt := by
    funext r
    by_cases r22 : r = 22; · subst r22; simp [setR_same, setR_other, hz 22 (by decide)]
    by_cases r21 : r = 21; · subst r21; simp [ρ4, setR_same, setR_other, hz 21 (by decide)]
    by_cases r20 : r = 20
    · subst r20; simp [ρ4, ρ3, ρ2, ρ1, setR_other, setR_same, h20]
    by_cases r19 : r = 19
    · subst r19; simp [ρ4, ρ3, ρ2, ρ1, setR_other, setR_same, h19]
    simp [ρ4, ρ3, ρ2, ρ1, setR_other, r22, r21, r20, r19]
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 s6))))
  simp only [List.nil_append, List.append_nil] at hseq
  rw [hEq] at hseq
  have h3_21 : ρ3 21 = p + j := by simp [ρ3, ρ2, ρ1, setR_other, setR_same, h16, h19]
  have h4_22 : ρ4 22 = j + 2 := by simp [ρ4, ρ3, ρ2, ρ1, setR_other, setR_same, h19]
  rw [h3_21, h4_22] at hseq
  exact runs_mono (by omega) hseq

/-- Forward sweep loop: `whileNZ 20 ppwFwdStep85`. -/
private def ppwFwdLoop85 : Stmt 85 :=
  .whileNZ 20 ppwFwdStep85

private theorem ppwFwdLoop85_spec {m : Nat} {w : List OutSym}
    (Nb Kb ww p : Nat) :
    ∀ (rem j : Nat) (ρ : Regs 85) (pos : Nat),
      j + rem ≤ ww - 1 → ZeroFrom 21 ρ →
      ρ 12 = Nb → ρ 13 = Kb → ρ 15 = ww → ρ 16 = p → ρ 17 = p + ww →
      ρ 19 = j → ρ 20 = rem →
      2 ≤ ww → Nb + (ww + 1) ≤ m → Kb + (ww + 1) ≤ m →
      p + ppSweepSize ww ≤ m →
      Out Nb (ww + 1) p (ppSweepSize ww) →
      Out Kb (ww + 1) p (ppSweepSize ww) →
      Runs w ppwFwdLoop85 ρ pos (setR (setR ρ 19 (j + rem)) 20 0) pos
        (rem * (ppStepAtCost ww ww m + 60 * m + 55) + 2)
        (encodeQuantumGates (compile m (ppSweepFwdFrom Nb Kb ww p j rem)))
  | 0, j, ρ, pos, _, _, _, _, _, _, _, h19, h20, _, _, _, _, _, _ => by
    have hEq : setR (setR ρ 19 (j + 0)) 20 0 = ρ := by
      funext r
      by_cases r20 : r = 20; · subst r20; simp [setR_same, h20]
      by_cases r19 : r = 19; · subst r19; simp [setR_other, setR_same, h19]
      simp [setR_other, r20, r19]
    rw [hEq]
    exact ⟨2, by omega, Exec.whileZ h20⟩
  | rem + 1, j, ρ, pos, hjr, hz, h12, h13, h15, h16, h17, h19, h20, hWpos, hNm, hKm, hPm, hNP, hKP => by
    have hstep := ppwFwdStep85_spec (m := m) (w := w) Nb Kb ww p j rem ρ pos hz
      h12 h13 h15 h16 h17 h19 h20 hWpos (by omega) hNm hKm hPm hNP hKP
    set ρ1 := setR (setR ρ 19 (j + 1)) 20 rem
    have h1z : ZeroFrom 21 ρ1 := fun r hr => by
      simp only [ρ1, setR_ne (by omega : r.val ≠ (20 : Fin 86).val),
        setR_ne (by omega : r.val ≠ (19 : Fin 86).val)]
      exact hz r hr
    have hrec := ppwFwdLoop85_spec (m := m) (w := w) Nb Kb ww p rem (j + 1) ρ1 pos
      (by omega) h1z
      (by simp [ρ1, setR_other, h12]) (by simp [ρ1, setR_other, h13])
      (by simp [ρ1, setR_other, h15]) (by simp [ρ1, setR_other, h16])
      (by simp [ρ1, setR_other, h17])
      (by simp [ρ1, setR_other, setR_same]) (by simp [ρ1, setR_same])
      hWpos hNm hKm hPm hNP hKP
    have hEq : setR (setR ρ1 19 (j + 1 + rem)) 20 0 = setR (setR ρ 19 (j + (rem + 1))) 20 0 := by
      funext r
      by_cases r20 : r = 20; · subst r20; simp [setR_same]
      by_cases r19 : r = 19; · subst r19; simp [setR_other, setR_same]; omega
      simp [ρ1, setR_other, r20, r19]
    rw [hEq] at hrec
    rcases hstep with ⟨c1, hc1, e1⟩
    rcases hrec with ⟨c2, hc2, e2⟩
    refine ⟨c1 + c2 + 4, ?_, ?_⟩
    · rw [Nat.succ_mul]; omega
    · have hout : encodeQuantumGates (compile m (ppStepWitnessG Nb Kb (p + j) ww (j + 2) (p + ww))) ++
          encodeQuantumGates (compile m (ppSweepFwdFrom Nb Kb ww p (j + 1) rem)) =
          encodeQuantumGates (compile m (ppSweepFwdFrom Nb Kb ww p j (rem + 1))) := by
        simp [ppSweepFwdFrom, encodeQuantumGates_compile_append]
      rw [← hout]
      exact Exec.whileS (by omega) e1 e2

/-- One reverse sweep step on `Stmt 85`: `dec 19`, live ptrs, emit `ppStepWitnessG` (palindrome), zero `21, 22`. -/
private def ppwRevStep85 : Stmt 85 :=
  .seq (.dec 19)
  (.seq ppwLivePtrs85
  (.seq (call73On85 (emitPpStepWitnessAt73 0 1 9 3 10 5))
  (.seq (zeroReg 21)
        (zeroReg 22))))

private theorem ppwRevStep85_spec {m : Nat} {w : List OutSym}
    (Nb Kb ww p j : Nat) (ρ : Regs 85) (pos : Nat)
    (hz : ZeroFrom 20 ρ)
    (h12 : ρ 12 = Nb) (h13 : ρ 13 = Kb) (h15 : ρ 15 = ww)
    (h16 : ρ 16 = p) (h17 : ρ 17 = p + ww)
    (h19 : ρ 19 = j + 1)
    (hWpos : 2 ≤ ww) (hj : j + 1 ≤ ww - 1)
    (hNm : Nb + (ww + 1) ≤ m) (hKm : Kb + (ww + 1) ≤ m)
    (hPm : p + ppSweepSize ww ≤ m)
    (hNP : Out Nb (ww + 1) p (ppSweepSize ww))
    (hKP : Out Kb (ww + 1) p (ppSweepSize ww)) :
    Runs w ppwRevStep85 ρ pos (setR ρ 19 j) pos
      (ppStepAtCost ww ww m + 60 * m + 50)
      (encodeQuantumGates (compile m (ppStepWitnessG Nb Kb (p + j) ww (j + 2) (p + ww)).reverse)) := by
  have hSw : ppSweepSize ww = ww + ww + ppStepSize ww ww := rfl
  have hStepMono : ppStepSize ww (j + 2) ≤ ppStepSize ww ww := ppStepSize_mono ww (j + 2) ww (by omega)
  have hCostMono : ppStepAtCost ww (j + 2) m ≤ ppStepAtCost ww ww m := ppStepAtCost_mono ww (j + 2) ww m (by omega)
  have s0 : Runs w (.dec (19 : Fin 86)) ρ pos (setR ρ 19 (ρ 19 - 1)) pos 2 [] := ⟨2, Nat.le_refl _, Exec.dec 19 ρ pos⟩
  set ρ0 := setR ρ 19 (ρ 19 - 1)
  have h0_19 : ρ0 19 = j := by simp [ρ0, setR_same, h19]
  have h0_16 : ρ0 16 = p := by simp [ρ0, setR_other, h16]
  have h0z : ZeroFrom 21 ρ0 := fun r hr => by simp only [ρ0, setR_ne (by omega : r.val ≠ (19 : Fin 86).val)]; exact hz r (by omega)
  have s1 := ppwLivePtrs85_spec (m := m) (w := w) ρ0 pos h0z (by omega) (by omega)
  set ρ1 := setR (setR ρ0 21 (ρ0 16 + ρ0 19)) 22 (ρ0 19 + 2)
  let τ73 : Regs 73 := fun i => ρ1 (shiftReg 12 73 i)
  have hτ73z : ZeroFrom 12 τ73 := fun i hi => by
    change ρ1 (shiftReg 12 73 i) = 0
    simp only [ρ1, setR_ne (by simp [shiftReg]; omega : (shiftReg 12 73 i).val ≠ (22 : Fin 86).val),
      setR_ne (by simp [shiftReg]; omega : (shiftReg 12 73 i).val ≠ (21 : Fin 86).val)]
    exact h0z _ (by simp [shiftReg]; omega)
  have h73_0 : τ73 0 = Nb := by change ρ1 12 = _; simp [ρ1, ρ0, setR_other, h12]
  have h73_1 : τ73 1 = Kb := by change ρ1 13 = _; simp [ρ1, ρ0, setR_other, h13]
  have h73_9 : τ73 9 = p + j := by change ρ1 21 = _; simp [ρ1, setR_other, setR_same, h0_16, h0_19]
  have h73_3 : τ73 3 = ww := by change ρ1 15 = _; simp [ρ1, ρ0, setR_other, h15]
  have h73_10 : τ73 10 = j + 2 := by change ρ1 22 = _; simp [ρ1, setR_same, h0_19]
  have h73_5 : τ73 5 = p + ww := by change ρ1 17 = _; simp [ρ1, ρ0, setR_other, h17]
  have s2_73 := emitPpStepWitnessAt73_spec (m := m) (w := w) 0 1 9 3 10 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    τ73 pos hτ73z
    (by rw [h73_3]; omega)
    (by rw [h73_0, h73_3]; exact hNm)
    (by rw [h73_1, h73_3]; exact hKm)
    (by rw [h73_5, h73_3, h73_10]; omega)
    (by rw [h73_9]; omega)
    (by rw [h73_0, h73_3, h73_5, h73_10]; unfold Out at hNP ⊢; omega)
    (by rw [h73_1, h73_3, h73_5, h73_10]; unfold Out at hKP ⊢; omega)
    (by rw [h73_9, h73_5]; exact Or.inl (by omega))
  simp only [h73_0, h73_1, h73_9, h73_3, h73_10, h73_5] at s2_73
  have s2 := runs_call73On85 s2_73 ρ1 (fun _ => rfl)
  have s3 := zeroReg_run (w := w) (21 : Fin 86) ρ1 pos
  set ρ2 := setR ρ1 21 0
  have s4 := zeroReg_run (w := w) (22 : Fin 86) ρ2 pos
  have hEq : setR ρ2 22 0 = setR ρ 19 j := by
    funext r
    by_cases r22 : r = 22; · subst r22; simp [setR_same, setR_other, hz 22 (by decide)]
    by_cases r21 : r = 21; · subst r21; simp [ρ2, setR_same, setR_other, hz 21 (by decide)]
    by_cases r19 : r = 19; · subst r19; simp [ρ2, ρ1, setR_other, setR_same, h0_19]
    simp [ρ2, ρ1, ρ0, setR_other, r22, r21, r19]
  have hseq := runs_seq s0 (runs_seq s1 (runs_seq s2 (runs_seq s3 s4)))
  simp only [List.nil_append, List.append_nil] at hseq
  rw [hEq, ← ppStepWitnessG_reverse Nb Kb (p + j) ww (j + 2) (p + ww)] at hseq
  have h1_21 : ρ1 21 = p + j := by simp [ρ1, setR_other, setR_same, h0_16, h0_19]
  have h2_22 : ρ2 22 = j + 2 := by simp [ρ2, ρ1, setR_other, setR_same, h0_19]
  rw [h1_21, h2_22] at hseq
  exact runs_mono (by omega) hseq

/-- Reverse sweep loop: `whileNZ 19 ppwRevStep85`. -/
private def ppwRevLoop85 : Stmt 85 :=
  .whileNZ 19 ppwRevStep85

private theorem ppwRevLoop85_spec {m : Nat} {w : List OutSym}
    (Nb Kb ww p : Nat) :
    ∀ (j : Nat) (ρ : Regs 85) (pos : Nat),
      j ≤ ww - 1 → ZeroFrom 20 ρ →
      ρ 12 = Nb → ρ 13 = Kb → ρ 15 = ww → ρ 16 = p → ρ 17 = p + ww →
      ρ 19 = j →
      2 ≤ ww → Nb + (ww + 1) ≤ m → Kb + (ww + 1) ≤ m →
      p + ppSweepSize ww ≤ m →
      Out Nb (ww + 1) p (ppSweepSize ww) →
      Out Kb (ww + 1) p (ppSweepSize ww) →
      Runs w ppwRevLoop85 ρ pos (setR ρ 19 0) pos
        (j * (ppStepAtCost ww ww m + 60 * m + 55) + 2)
        (encodeQuantumGates (compile m (ppSweepFwd Nb Kb ww p j).reverse))
  | 0, ρ, pos, _, _, _, _, _, _, _, h19, _, _, _, _, _, _ => by
    have hEq : setR ρ 19 0 = ρ := by
      funext r
      by_cases r19 : r = 19; · subst r19; simp [setR_same, h19]
      simp [setR_other, r19]
    rw [hEq]
    exact ⟨2, by omega, Exec.whileZ h19⟩
  | j + 1, ρ, pos, hj, hz, h12, h13, h15, h16, h17, h19, hWpos, hNm, hKm, hPm, hNP, hKP => by
    have hstep := ppwRevStep85_spec (m := m) (w := w) Nb Kb ww p j ρ pos hz
      h12 h13 h15 h16 h17 h19 hWpos hj hNm hKm hPm hNP hKP
    set ρ1 := setR ρ 19 j
    have h1z : ZeroFrom 20 ρ1 := fun r hr => by
      simp only [ρ1, setR_ne (by omega : r.val ≠ (19 : Fin 86).val)]; exact hz r hr
    have hrec := ppwRevLoop85_spec (m := m) (w := w) Nb Kb ww p j ρ1 pos
      (by omega) h1z
      (by simp [ρ1, setR_other, h12]) (by simp [ρ1, setR_other, h13])
      (by simp [ρ1, setR_other, h15]) (by simp [ρ1, setR_other, h16])
      (by simp [ρ1, setR_other, h17]) (by simp [ρ1, setR_same])
      hWpos hNm hKm hPm hNP hKP
    have hEq : setR ρ1 19 0 = setR ρ 19 0 := by
      funext r
      by_cases r19 : r = 19; · subst r19; simp [setR_same]
      simp [ρ1, setR_other, r19]
    rw [hEq] at hrec
    rcases hstep with ⟨c1, hc1, e1⟩
    rcases hrec with ⟨c2, hc2, e2⟩
    refine ⟨c1 + c2 + 4, ?_, ?_⟩
    · rw [Nat.succ_mul]; omega
    · have hout : encodeQuantumGates (compile m (ppStepWitnessG Nb Kb (p + j) ww (j + 2) (p + ww)).reverse) ++
          encodeQuantumGates (compile m (ppSweepFwd Nb Kb ww p j).reverse) =
          encodeQuantumGates (compile m (ppSweepFwd Nb Kb ww p (j + 1)).reverse) := by
        simp [ppSweepFwd, List.reverse_append, encodeQuantumGates_compile_append]
      rw [← hout]
      exact Exec.whileS (by omega) e1 e2

/-- Zero working registers `12..18` after `emitPrimePowerWitnessAt85`. -/
private def ppwTear85 : Stmt 85 :=
  .seq (zeroReg 12) (.seq (zeroReg 13) (.seq (zeroReg 14) (.seq (zeroReg 15)
  (.seq (zeroReg 16) (.seq (zeroReg 17) (zeroReg 18))))))

private theorem ppwTear85_spec {m : Nat} {w : List OutSym}
    (ρ ρ0 : Regs 85) (pos : Nat) (hz0 : ZeroFrom 12 ρ0) (hz : ZeroFrom 19 ρ)
    (hlo : ∀ r : Fin 86, r.val < 12 → ρ r = ρ0 r)
    (h12 : ρ 12 ≤ m) (h13 : ρ 13 ≤ m) (h14 : ρ 14 ≤ m) (h15 : ρ 15 ≤ m)
    (h16 : ρ 16 ≤ m) (h17 : ρ 17 ≤ m) (h18 : ρ 18 ≤ m) :
    Runs w ppwTear85 ρ pos ρ0 pos (45 * m + 20) [] := by
  have z12 := zeroReg_run (w := w) (12 : Fin 86) ρ pos; set σ12 := setR ρ 12 0
  have z13 := zeroReg_run (w := w) (13 : Fin 86) σ12 pos; set σ13 := setR σ12 13 0
  have z14 := zeroReg_run (w := w) (14 : Fin 86) σ13 pos; set σ14 := setR σ13 14 0
  have z15 := zeroReg_run (w := w) (15 : Fin 86) σ14 pos; set σ15 := setR σ14 15 0
  have z16 := zeroReg_run (w := w) (16 : Fin 86) σ15 pos; set σ16 := setR σ15 16 0
  have z17 := zeroReg_run (w := w) (17 : Fin 86) σ16 pos; set σ17 := setR σ16 17 0
  have z18 := zeroReg_run (w := w) (18 : Fin 86) σ17 pos
  have hEq : setR σ17 18 0 = ρ0 := by
    funext j
    by_cases hlt : j.val < 12
    · simp only [σ17, σ16, σ15, σ14, σ13, σ12,
        setR_ne (by omega : j.val ≠ (18 : Fin 86).val), setR_ne (by omega : j.val ≠ (17 : Fin 86).val),
        setR_ne (by omega : j.val ≠ (16 : Fin 86).val), setR_ne (by omega : j.val ≠ (15 : Fin 86).val),
        setR_ne (by omega : j.val ≠ (14 : Fin 86).val), setR_ne (by omega : j.val ≠ (13 : Fin 86).val),
        setR_ne (by omega : j.val ≠ (12 : Fin 86).val)]
      exact hlo j hlt
    · rw [hz0 j (by omega)]
      by_cases j18 : j = 18; · subst j18; simp [setR_same]
      by_cases j17 : j = 17; · subst j17; simp [σ17, setR_other, setR_same]
      by_cases j16 : j = 16; · subst j16; simp [σ17, σ16, setR_other, setR_same]
      by_cases j15 : j = 15; · subst j15; simp [σ17, σ16, σ15, setR_other, setR_same]
      by_cases j14 : j = 14; · subst j14; simp [σ17, σ16, σ15, σ14, setR_other, setR_same]
      by_cases j13 : j = 13; · subst j13; simp [σ17, σ16, σ15, σ14, σ13, setR_other, setR_same]
      by_cases j12 : j = 12; · subst j12; simp [σ17, σ16, σ15, σ14, σ13, σ12, setR_other, setR_same]
      have hj19 : 19 ≤ j.val := by
        have hne : ∀ (a : Fin 86), j ≠ a → j.val ≠ a.val := fun a h e => h (Fin.ext e)
        have := hne 18 j18; have := hne 17 j17; have := hne 16 j16; have := hne 15 j15
        have := hne 14 j14; have := hne 13 j13; have := hne 12 j12
        omega
      simp only [σ17, σ16, σ15, σ14, σ13, σ12,
        setR_ne (by omega : j.val ≠ (18 : Fin 86).val), setR_ne (by omega : j.val ≠ (17 : Fin 86).val),
        setR_ne (by omega : j.val ≠ (16 : Fin 86).val), setR_ne (by omega : j.val ≠ (15 : Fin 86).val),
        setR_ne (by omega : j.val ≠ (14 : Fin 86).val), setR_ne (by omega : j.val ≠ (13 : Fin 86).val),
        setR_ne (by omega : j.val ≠ (12 : Fin 86).val)]
      exact hz j hj19
  have hseq := runs_seq z12 (runs_seq z13 (runs_seq z14 (runs_seq z15 (runs_seq z16 (runs_seq z17 z18)))))
  simp only [List.nil_append] at hseq
  rw [hEq] at hseq
  have r13 : σ12 13 = ρ 13 := by simp [σ12, setR_other]
  have r14 : σ13 14 = ρ 14 := by simp [σ13, σ12, setR_other]
  have r15 : σ14 15 = ρ 15 := by simp [σ14, σ13, σ12, setR_other]
  have r16 : σ15 16 = ρ 16 := by simp [σ15, σ14, σ13, σ12, setR_other]
  have r17 : σ16 17 = ρ 17 := by simp [σ16, σ15, σ14, σ13, σ12, setR_other]
  have r18 : σ17 18 = ρ 18 := by simp [σ17, σ16, σ15, σ14, σ13, σ12, setR_other]
  rw [r13, r14, r15, r16, r17, r18] at hseq
  exact runs_mono (by omega) hseq

private theorem ppwFullFwd_cost_le (N C m : Nat) :
    (160 * m + 110) + ((N * (C + 60 * m + 55) + 2) +
    (((162 * m + 50) + (N * (768 * m + 120) + 1500 * m + 600)) +
    ((N * (C + 60 * m + 55) + 2) + (45 * m + 20)))) ≤
    N * (2 * C + 900 * m + 300) + 1900 * m + 950 := by
  have hN : N * (C + 60 * m + 55) + N * (768 * m + 120) + N * (C + 60 * m + 55) ≤
      N * (2 * C + 900 * m + 300) := by
    rw [← Nat.mul_add, ← Nat.mul_add]
    exact Nat.mul_le_mul_left N (by omega)
  omega

private theorem ppwFullRev_cost_le (N C m : Nat) :
    (160 * m + 110) + ((N * (C + 60 * m + 55) + 2) +
    (((N * (768 * m + 150) + 1500 * m + 650) + (162 * m + 50)) +
    ((N * (C + 60 * m + 55) + 2) + (45 * m + 20)))) ≤
    N * (2 * C + 900 * m + 300) + 1900 * m + 950 := by
  have hN : N * (C + 60 * m + 55) + N * (768 * m + 150) + N * (C + 60 * m + 55) ≤
      N * (2 * C + 900 * m + 300) := by
    rw [← Nat.mul_add, ← Nat.mul_add]
    exact Nat.mul_le_mul_left N (by omega)
  omega

/-- Full verified `primePowerWitnessG` emitter on `Stmt 85` (`ZeroFrom 12`). -/
def emitPrimePowerWitnessAt85 (rNb rKb rOut rW rP : Fin 86) : Stmt 85 :=
  .seq (ppwSetup85 rNb rKb rOut rW rP)
  (.seq ppwFwdLoop85
  (.seq (.seq (call25On85 (emitXOff 2 0)) (call25On85 (emitIsZeroAt 4 2 6 5)))
  (.seq ppwRevLoop85
        ppwTear85)))

theorem emitPrimePowerWitnessAt85_spec {m : Nat} {w : List OutSym}
    (rNb rKb rOut rW rP : Fin 86)
    (hNb : rNb.val < 12) (hKb : rKb.val < 12) (hOut : rOut.val < 12)
    (hW : rW.val < 12) (hP : rP.val < 12)
    (ρ : Regs 85) (pos : Nat) (hz : ZeroFrom 12 ρ)
    (hWpos : 2 ≤ ρ rW)
    (hNm : ρ rNb + (ρ rW + 1) ≤ m) (hKm : ρ rKb + (ρ rW + 1) ≤ m)
    (hPm : ρ rP + ppSweepSize (ρ rW) ≤ m) (hOm : ρ rOut < m)
    (hNP : Out (ρ rNb) (ρ rW + 1) (ρ rP) (ppSweepSize (ρ rW)))
    (hKP : Out (ρ rKb) (ρ rW + 1) (ρ rP) (ppSweepSize (ρ rW)))
    (hOP : ρ rOut < ρ rP ∨ ρ rP + ppSweepSize (ρ rW) ≤ ρ rOut) :
    Runs w (emitPrimePowerWitnessAt85 rNb rKb rOut rW rP) ρ pos ρ pos
      (ppSweepAtCost (ρ rW) m)
      (encodeQuantumGates (compile m (primePowerWitnessG (ρ rNb) (ρ rKb) (ρ rOut) (ρ rW) (ρ rP)))) := by
  generalize hNbeq : ρ rNb = Nb
  generalize hKbeq : ρ rKb = Kb
  generalize hOeq : ρ rOut = out
  generalize hWeq : ρ rW = ww
  generalize hPeq : ρ rP = p
  simp only [hNbeq, hKbeq, hOeq, hWeq, hPeq] at hWpos hNm hKm hPm hOm hNP hKP hOP
  have hSw : ppSweepSize ww = ww + ww + ppStepSize ww ww := rfl
  obtain ⟨ρS, hSz, hSlo, hS12, hS13, hS14, hS15, hS16, hS17, hS18, hS19, hS20, hSetup⟩ :=
    ppwSetup85_spec (m := m) (w := w) rNb rKb rOut rW rP hNb hKb hOut hW hP ρ pos hz
      (by rw [hNbeq]; omega) (by rw [hKbeq]; omega) (by rw [hOeq]; omega)
      (by rw [hWeq]; omega) (by rw [hPeq]; omega)
  simp only [hNbeq, hKbeq, hOeq, hWeq, hPeq] at hS12 hS13 hS14 hS15 hS16 hS17 hS18 hS19 hS20 hSetup
  have hFwd := ppwFwdLoop85_spec (m := m) (w := w) Nb Kb ww p (ww - 1) 0 ρS pos
    (by omega) hSz hS12 hS13 hS15 hS16 hS17 hS19 hS20 hWpos hNm hKm hPm hNP hKP
  set ρF := setR (setR ρS 19 (0 + (ww - 1))) 20 0
  have hFz : ZeroFrom 20 ρF := fun r hr => by
    by_cases r20 : r = 20; · subst r20; simp [ρF, setR_same]
    have hr20 : r.val ≠ 20 := fun e => r20 (Fin.ext e)
    simp only [ρF, setR_other _ _ r20, setR_ne (by omega : r.val ≠ (19 : Fin 86).val)]
    exact hSz r (by omega)
  have hFlo : ∀ r : Fin 86, r.val < 12 → ρF r = ρ r := fun r hr => by
    simp only [ρF, setR_ne (by omega : r.val ≠ (20 : Fin 86).val),
      setR_ne (by omega : r.val ≠ (19 : Fin 86).val)]
    exact hSlo r hr
  let τ25 : Regs 25 := fun i => ρF (shiftReg 12 73 (liftReg (by decide : 25 ≤ 73) i))
  have hτ25z : ZeroFrom 14 τ25 := fun i hi => hFz _ (by simp [shiftReg, liftReg]; omega)
  have h25_2 : τ25 2 = out := by change ρF 14 = _; simp [ρF, setR_other, hS14]
  have h25_4 : τ25 4 = p := by change ρF 16 = _; simp [ρF, setR_other, hS16]
  have h25_5 : τ25 5 = p + ww := by change ρF 17 = _; simp [ρF, setR_other, hS17]
  have h25_6 : τ25 6 = ww - 1 := by change ρF 18 = _; simp [ρF, setR_other, hS18]
  have hX25 := emitXOff_spec (m := m) (w := w) 2 (by decide) 0 τ25 pos hτ25z (by rw [h25_2]; omega)
  simp only [h25_2, Nat.add_zero] at hX25
  have hX := runs_call25On85 hX25 ρF (fun _ => rfl)
  have hIz25 := emitIsZeroAt_spec (m := m) (w := w) 4 2 6 5
    (by decide) (by decide) (by decide) (by decide) τ25 pos hτ25z
    (by rw [h25_6]; omega)
    (by rw [h25_4, h25_6]; omega)
    (by rw [h25_5, h25_6]; omega)
    (by rw [h25_2]; exact hOm)
    (by rw [h25_4, h25_5, h25_6]; exact Or.inl (by omega))
    (by rw [h25_5, h25_6, h25_2]; omega)
  simp only [h25_4, h25_2, h25_6, h25_5] at hIz25
  have hIz := runs_call25On85 hIz25 ρF (fun _ => rfl)
  have hMid := runs_seq hX hIz
  have hRev := ppwRevLoop85_spec (m := m) (w := w) Nb Kb ww p (ww - 1) ρF pos
    (Nat.le_refl _) hFz
    (by simp [ρF, setR_other, hS12]) (by simp [ρF, setR_other, hS13])
    (by simp [ρF, setR_other, hS15]) (by simp [ρF, setR_other, hS16])
    (by simp [ρF, setR_other, hS17]) (by simp [ρF, setR_other, setR_same])
    hWpos hNm hKm hPm hNP hKP
  set ρT := setR ρF 19 0
  have hTz : ZeroFrom 19 ρT := fun r hr => by
    by_cases r19 : r = 19; · subst r19; simp [ρT, setR_same]
    have hr19 : r.val ≠ 19 := fun e => r19 (Fin.ext e)
    simp only [ρT, setR_other _ _ r19]
    exact hFz r (by omega)
  have hTlo : ∀ r : Fin 86, r.val < 12 → ρT r = ρ r := fun r hr => by
    simp only [ρT, setR_ne (by omega : r.val ≠ (19 : Fin 86).val)]; exact hFlo r hr
  have hTear := ppwTear85_spec (m := m) (w := w) ρT ρ pos hz hTz hTlo
    (by simp [ρT, ρF, setR_other, hS12]; omega)
    (by simp [ρT, ρF, setR_other, hS13]; omega)
    (by simp [ρT, ρF, setR_other, hS14]; omega)
    (by simp [ρT, ρF, setR_other, hS15]; omega)
    (by simp [ρT, ρF, setR_other, hS16]; omega)
    (by simp [ρT, ρF, setR_other, hS17]; omega)
    (by simp [ρT, ρF, setR_other, hS18]; omega)
  have hAll := runs_seq hSetup (runs_seq hFwd (runs_seq hMid (runs_seq hRev hTear)))
  simp only [List.nil_append, List.append_nil, ← encodeQuantumGates_compile_append] at hAll
  have hout : ppSweepFwdFrom Nb Kb ww p 0 (ww - 1) ++
      (([AG.x out] ++ isZeroG p out (ww - 1) (p + ww)) ++
       (ppSweepFwd Nb Kb ww p (ww - 1)).reverse) =
      primePowerWitnessG Nb Kb out ww p := by
    have hf : ppSweepFwdFrom Nb Kb ww p 0 (ww - 1) = ppSweepFwd Nb Kb ww p (ww - 1) := by
      have h := ppSweepFwd_append_from Nb Kb ww p (ww - 1) 0
      simpa [ppSweepFwd] using h
    rw [hf]; unfold primePowerWitnessG; simp [List.append_assoc]
  rw [hout] at hAll
  unfold emitPrimePowerWitnessAt85 ppSweepAtCost
  exact runs_mono (ppwFullFwd_cost_le (ww - 1) (ppStepAtCost ww ww m) m) hAll

/-- Full verified `(primePowerWitnessG ...).reverse` emitter on `Stmt 85` (`ZeroFrom 12`). -/
def emitPrimePowerWitnessRevAt85 (rNb rKb rOut rW rP : Fin 86) : Stmt 85 :=
  .seq (ppwSetup85 rNb rKb rOut rW rP)
  (.seq ppwFwdLoop85
  (.seq (.seq (call25On85 (emitIsZeroRevAt 4 2 6 5)) (call25On85 (emitXOff 2 0)))
  (.seq ppwRevLoop85
        ppwTear85)))

theorem emitPrimePowerWitnessRevAt85_spec {m : Nat} {w : List OutSym}
    (rNb rKb rOut rW rP : Fin 86)
    (hNb : rNb.val < 12) (hKb : rKb.val < 12) (hOut : rOut.val < 12)
    (hW : rW.val < 12) (hP : rP.val < 12)
    (ρ : Regs 85) (pos : Nat) (hz : ZeroFrom 12 ρ)
    (hWpos : 2 ≤ ρ rW)
    (hNm : ρ rNb + (ρ rW + 1) ≤ m) (hKm : ρ rKb + (ρ rW + 1) ≤ m)
    (hPm : ρ rP + ppSweepSize (ρ rW) ≤ m) (hOm : ρ rOut < m)
    (hNP : Out (ρ rNb) (ρ rW + 1) (ρ rP) (ppSweepSize (ρ rW)))
    (hKP : Out (ρ rKb) (ρ rW + 1) (ρ rP) (ppSweepSize (ρ rW)))
    (hOP : ρ rOut < ρ rP ∨ ρ rP + ppSweepSize (ρ rW) ≤ ρ rOut) :
    Runs w (emitPrimePowerWitnessRevAt85 rNb rKb rOut rW rP) ρ pos ρ pos
      (ppSweepAtCost (ρ rW) m)
      (encodeQuantumGates (compile m (primePowerWitnessG (ρ rNb) (ρ rKb) (ρ rOut) (ρ rW) (ρ rP)).reverse)) := by
  generalize hNbeq : ρ rNb = Nb
  generalize hKbeq : ρ rKb = Kb
  generalize hOeq : ρ rOut = out
  generalize hWeq : ρ rW = ww
  generalize hPeq : ρ rP = p
  simp only [hNbeq, hKbeq, hOeq, hWeq, hPeq] at hWpos hNm hKm hPm hOm hNP hKP hOP
  have hSw : ppSweepSize ww = ww + ww + ppStepSize ww ww := rfl
  obtain ⟨ρS, hSz, hSlo, hS12, hS13, hS14, hS15, hS16, hS17, hS18, hS19, hS20, hSetup⟩ :=
    ppwSetup85_spec (m := m) (w := w) rNb rKb rOut rW rP hNb hKb hOut hW hP ρ pos hz
      (by rw [hNbeq]; omega) (by rw [hKbeq]; omega) (by rw [hOeq]; omega)
      (by rw [hWeq]; omega) (by rw [hPeq]; omega)
  simp only [hNbeq, hKbeq, hOeq, hWeq, hPeq] at hS12 hS13 hS14 hS15 hS16 hS17 hS18 hS19 hS20 hSetup
  have hFwd := ppwFwdLoop85_spec (m := m) (w := w) Nb Kb ww p (ww - 1) 0 ρS pos
    (by omega) hSz hS12 hS13 hS15 hS16 hS17 hS19 hS20 hWpos hNm hKm hPm hNP hKP
  set ρF := setR (setR ρS 19 (0 + (ww - 1))) 20 0
  have hFz : ZeroFrom 20 ρF := fun r hr => by
    by_cases r20 : r = 20; · subst r20; simp [ρF, setR_same]
    have hr20 : r.val ≠ 20 := fun e => r20 (Fin.ext e)
    simp only [ρF, setR_other _ _ r20, setR_ne (by omega : r.val ≠ (19 : Fin 86).val)]
    exact hSz r (by omega)
  have hFlo : ∀ r : Fin 86, r.val < 12 → ρF r = ρ r := fun r hr => by
    simp only [ρF, setR_ne (by omega : r.val ≠ (20 : Fin 86).val),
      setR_ne (by omega : r.val ≠ (19 : Fin 86).val)]
    exact hSlo r hr
  let τ25 : Regs 25 := fun i => ρF (shiftReg 12 73 (liftReg (by decide : 25 ≤ 73) i))
  have hτ25z : ZeroFrom 14 τ25 := fun i hi => hFz _ (by simp [shiftReg, liftReg]; omega)
  have h25_2 : τ25 2 = out := by change ρF 14 = _; simp [ρF, setR_other, hS14]
  have h25_4 : τ25 4 = p := by change ρF 16 = _; simp [ρF, setR_other, hS16]
  have h25_5 : τ25 5 = p + ww := by change ρF 17 = _; simp [ρF, setR_other, hS17]
  have h25_6 : τ25 6 = ww - 1 := by change ρF 18 = _; simp [ρF, setR_other, hS18]
  have hIz25 := emitIsZeroRevAt_spec (m := m) (w := w) 4 2 6 5
    (by decide) (by decide) (by decide) (by decide) τ25 pos hτ25z
    (by rw [h25_6]; omega)
    (by rw [h25_4, h25_6]; omega)
    (by rw [h25_5, h25_6]; omega)
    (by rw [h25_2]; exact hOm)
    (by rw [h25_4, h25_5, h25_6]; exact Or.inl (by omega))
    (by rw [h25_5, h25_6, h25_2]; omega)
  simp only [h25_4, h25_2, h25_6, h25_5] at hIz25
  have hIz := runs_call25On85 hIz25 ρF (fun _ => rfl)
  have hX25 := emitXOff_spec (m := m) (w := w) 2 (by decide) 0 τ25 pos hτ25z (by rw [h25_2]; omega)
  simp only [h25_2, Nat.add_zero] at hX25
  have hX := runs_call25On85 hX25 ρF (fun _ => rfl)
  have hMid := runs_seq hIz hX
  have hRev := ppwRevLoop85_spec (m := m) (w := w) Nb Kb ww p (ww - 1) ρF pos
    (Nat.le_refl _) hFz
    (by simp [ρF, setR_other, hS12]) (by simp [ρF, setR_other, hS13])
    (by simp [ρF, setR_other, hS15]) (by simp [ρF, setR_other, hS16])
    (by simp [ρF, setR_other, hS17]) (by simp [ρF, setR_other, setR_same])
    hWpos hNm hKm hPm hNP hKP
  set ρT := setR ρF 19 0
  have hTz : ZeroFrom 19 ρT := fun r hr => by
    by_cases r19 : r = 19; · subst r19; simp [ρT, setR_same]
    have hr19 : r.val ≠ 19 := fun e => r19 (Fin.ext e)
    simp only [ρT, setR_other _ _ r19]
    exact hFz r (by omega)
  have hTlo : ∀ r : Fin 86, r.val < 12 → ρT r = ρ r := fun r hr => by
    simp only [ρT, setR_ne (by omega : r.val ≠ (19 : Fin 86).val)]; exact hFlo r hr
  have hTear := ppwTear85_spec (m := m) (w := w) ρT ρ pos hz hTz hTlo
    (by simp [ρT, ρF, setR_other, hS12]; omega)
    (by simp [ρT, ρF, setR_other, hS13]; omega)
    (by simp [ρT, ρF, setR_other, hS14]; omega)
    (by simp [ρT, ρF, setR_other, hS15]; omega)
    (by simp [ρT, ρF, setR_other, hS16]; omega)
    (by simp [ρT, ρF, setR_other, hS17]; omega)
    (by simp [ρT, ρF, setR_other, hS18]; omega)
  have hAll := runs_seq hSetup (runs_seq hFwd (runs_seq hMid (runs_seq hRev hTear)))
  simp only [List.nil_append, List.append_nil, ← encodeQuantumGates_compile_append] at hAll
  have hout : ppSweepFwdFrom Nb Kb ww p 0 (ww - 1) ++
      (((isZeroG p out (ww - 1) (p + ww)).reverse ++ [AG.x out]) ++
       (ppSweepFwd Nb Kb ww p (ww - 1)).reverse) =
      (primePowerWitnessG Nb Kb out ww p).reverse := by
    have hf : ppSweepFwdFrom Nb Kb ww p 0 (ww - 1) = ppSweepFwd Nb Kb ww p (ww - 1) := by
      have h := ppSweepFwd_append_from Nb Kb ww p (ww - 1) 0
      simpa [ppSweepFwd] using h
    rw [hf]; unfold primePowerWitnessG
    simp [List.reverse_append, List.reverse_reverse, List.append_assoc]
  rw [hout] at hAll
  unfold emitPrimePowerWitnessRevAt85 ppSweepAtCost
  exact runs_mono (ppwFullRev_cost_le (ww - 1) (ppStepAtCost ww ww m) m) hAll

end PvsBQP.Stage4.RMEmitPrimePower
