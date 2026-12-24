/-
  Stage4RMEmitRecSplit.lean — State-Preserving RM Emitters for `Stage4RecSplitAG` & BFS/FinalCheck

  Provides:
  - `emitClampPair25` (fwd & rev, `Stmt 25`)
  - `emitTryCandStep49` (fwd & rev, `Stmt 49`)
  - `emitShorHalfGcd49` (fwd & rev, `Stmt 49`)
  - `emitCfCand61` (fwd & rev, `Stmt 61`)
  - `emitFindSplitDivisor77` (fwd & rev, `Stmt 77`)
  - `emitDivQuotClean49` (`Stmt 49`), `emitBfsStepDiv61` (`Stmt 61`), `emitFinalCheck61` (`Stmt 61`)

  Zero `sorry`, zero `admit`, zero `native_decide`.
-/
import Stage4RecSplitAG
import Stage4FactoringFamily
import Stage4RMEmitGcdWitness
import Stage4RMEmitGcdClean
import Stage4RMEmitCF
import Stage4RMEmitModPowFull
import Stage4RMEmitPrimePower

namespace PvsBQP.Stage4.RMEmitRecSplit

open PvsBQP
open PvsBQP.RM
open PvsBQP.Stage4
open PvsBQP.Stage4.Arith
open PvsBQP.Stage4.DivVerify
open PvsBQP.Stage4.RecSplitAG
open PvsBQP.Stage4.FactoringFamily
open PvsBQP.Stage4.OrderAG
open PvsBQP.Stage4.GcdAG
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
open PvsBQP.Stage4.RMEmitGcdClean
open PvsBQP.Stage4.RMEmitGcdWitness
open PvsBQP.Stage4.RMEmitCF
open PvsBQP.Stage4.RMEmitModPowFull
open PvsBQP.Stage4.RMEmitPrimePower

/-! ## 1. Local `Runs` helpers, polymorphic `liftStmt`, and palindromic identities -/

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

private theorem runs_inc {k : Nat} {w : List OutSym} (r : Fin (k + 1)) (ρ : Regs k) (p : Nat) :
    Runs w (.inc r) ρ p (setR ρ r (ρ r + 1)) p 1 [] :=
  ⟨1, Nat.le_refl _, Exec.inc r ρ p⟩

private theorem runs_dec {k : Nat} {w : List OutSym} (r : Fin (k + 1)) (ρ : Regs k) (p : Nat) :
    Runs w (.dec r) ρ p (setR ρ r (ρ r - 1)) p 2 [] :=
  ⟨2, Nat.le_refl _, Exec.dec r ρ p⟩

private theorem runs_whileNZ_zero {k : Nat} {w : List OutSym} {r : Fin (k + 1)} {body : Stmt k}
    {ρ : Regs k} {p : Nat} (hz : ρ r = 0) :
    Runs w (.whileNZ r body) ρ p ρ p 2 [] :=
  ⟨2, Nat.le_refl _, Exec.whileZ hz⟩

private theorem runs_whileNZ_nz {k : Nat} {w : List OutSym} {r : Fin (k + 1)} {body : Stmt k}
    {ρ0 ρ1 ρ2 : Regs k} {p0 p1 p2 b1 b2 : Nat} {o1 o2 : List OutSym}
    (hnz : ρ0 r ≠ 0)
    (hb : Runs w body ρ0 p0 ρ1 p1 b1 o1)
    (hrest : Runs w (.whileNZ r body) ρ1 p1 ρ2 p2 b2 o2) :
    Runs w (.whileNZ r body) ρ0 p0 ρ2 p2 (b1 + b2 + 4) (o1 ++ o2) := by
  obtain ⟨c1, hc1, e1⟩ := hb; obtain ⟨c2, hc2, e2⟩ := hrest
  exact ⟨c1 + c2 + 4, by omega, Exec.whileS hnz e1 e2⟩

private theorem enc_app {m : Nat} (g1 g2 : List AG) :
    encodeQuantumGates (compile m (g1 ++ g2)) =
      encodeQuantumGates (compile m g1) ++ encodeQuantumGates (compile m g2) := by
  rw [compile_append, encodeQuantumGates_append]

private theorem enc_nil {m : Nat} : encodeQuantumGates (compile m []) = [] := rfl

private theorem enc_triple {m : Nat} (a b c : AG) :
    encodeQuantumGates (compile m [a, b, c]) =
      encodeQuantumGates (compile m [a]) ++
      (encodeQuantumGates (compile m [b]) ++ encodeQuantumGates (compile m [c])) := by
  rw [show [a, b, c] = [a] ++ ([b] ++ [c]) from rfl, enc_app, enc_app]

theorem divCheckG_reverse (Nb Kb Gb out w p : Nat) :
    (divCheckG Nb Kb Gb out w p).reverse = divCheckG Nb Kb Gb out w p := by
  unfold divCheckG
  simp [List.reverse_append, List.append_assoc]

/-- Lift a register index from `Fin (k1 + 1)` to `Fin (k2 + 1)`. -/
def liftRegRS {k1 k2 : Nat} (h : k1 ≤ k2) (r : Fin (k1 + 1)) : Fin (k2 + 1) :=
  ⟨r.val, by omega⟩

/-- Lift a `Stmt k1` into the lower `k1 + 1` registers of `Stmt k2`. -/
def liftStmtRS {k1 k2 : Nat} (h : k1 ≤ k2) : Stmt k1 → Stmt k2
  | .skip => .skip
  | .inc r => .inc (liftRegRS h r)
  | .dec r => .dec (liftRegRS h r)
  | .emit b => .emit b
  | .adv => .adv
  | .rewind => .rewind
  | .ifSym b t e => .ifSym b (liftStmtRS h t) (liftStmtRS h e)
  | .seq s1 s2 => .seq (liftStmtRS h s1) (liftStmtRS h s2)
  | .ifZ r t e => .ifZ (liftRegRS h r) (liftStmtRS h t) (liftStmtRS h e)
  | .whileNZ r body => .whileNZ (liftRegRS h r) (liftStmtRS h body)

private def patchLoRS {k1 k2 : Nat} (_h : k1 ≤ k2) (ρ : Regs k2) (σ : Regs k1) : Regs k2 :=
  fun j => if hj : j.val < k1 + 1 then σ ⟨j.val, hj⟩ else ρ j

private theorem patchLoRS_lo {k1 k2 : Nat} (h : k1 ≤ k2) (ρ : Regs k2) (σ : Regs k1) (i : Fin (k1 + 1)) :
    patchLoRS h ρ σ (liftRegRS h i) = σ i := by
  unfold patchLoRS liftRegRS; exact dite_eq_left i.isLt

private theorem patchLoRS_patch {k1 k2 : Nat} (h : k1 ≤ k2) (ρ : Regs k2) (σ1 σ2 : Regs k1) :
    patchLoRS h (patchLoRS h ρ σ1) σ2 = patchLoRS h ρ σ2 := by
  funext j; unfold patchLoRS; split <;> rfl

private theorem exec_liftStmtRS {k1 k2 : Nat} (h : k1 ≤ k2) {w : List OutSym} {s : Stmt k1}
    {σ0 σ1 : Regs k1} {p0 p1 c : Nat} {o : List OutSym}
    (ex : Exec w s σ0 p0 σ1 p1 c o) :
    ∀ (ρ : Regs k2), (∀ i : Fin (k1 + 1), ρ (liftRegRS h i) = σ0 i) →
      Exec w (liftStmtRS h s) ρ p0 (patchLoRS h ρ σ1) p1 c o := by
  induction ex with
  | skip σ p =>
    intro ρ hρ
    have hEq : patchLoRS h ρ σ = ρ := by
      funext j; dsimp [patchLoRS]; split
      · next hj => exact (hρ ⟨j.val, hj⟩).symm
      · rfl
    rw [hEq]; exact Exec.skip ρ p
  | inc r σ p =>
    intro ρ hρ
    have hEq : patchLoRS h ρ (setR σ r (σ r + 1)) = setR ρ (liftRegRS h r) (ρ (liftRegRS h r) + 1) := by
      funext j; dsimp only [patchLoRS]; split
      · next hj =>
        by_cases h1 : (⟨j.val, hj⟩ : Fin (k1 + 1)) = r
        · have h2 : j = liftRegRS h r := Fin.ext (by simpa [liftRegRS] using congrArg Fin.val h1)
          rw [h1, h2, setR_same, setR_same, hρ r]
        · have h2 : j ≠ liftRegRS h r := fun heq => h1 (Fin.ext (by simpa [liftRegRS] using congrArg Fin.val heq))
          rw [setR_other _ _ h1, setR_other _ _ h2]; exact (hρ ⟨j.val, hj⟩).symm
      · next hj =>
        have h2 : j ≠ liftRegRS h r := Fin.ne_of_val_ne (by dsimp [liftRegRS]; omega)
        rw [setR_other _ _ h2]
    rw [hEq]; exact Exec.inc (liftRegRS h r) ρ p
  | dec r σ p =>
    intro ρ hρ
    have hEq : patchLoRS h ρ (setR σ r (σ r - 1)) = setR ρ (liftRegRS h r) (ρ (liftRegRS h r) - 1) := by
      funext j; dsimp only [patchLoRS]; split
      · next hj =>
        by_cases h1 : (⟨j.val, hj⟩ : Fin (k1 + 1)) = r
        · have h2 : j = liftRegRS h r := Fin.ext (by simpa [liftRegRS] using congrArg Fin.val h1)
          rw [h1, h2, setR_same, setR_same, hρ r]
        · have h2 : j ≠ liftRegRS h r := fun heq => h1 (Fin.ext (by simpa [liftRegRS] using congrArg Fin.val heq))
          rw [setR_other _ _ h1, setR_other _ _ h2]; exact (hρ ⟨j.val, hj⟩).symm
      · next hj =>
        have h2 : j ≠ liftRegRS h r := Fin.ne_of_val_ne (by dsimp [liftRegRS]; omega)
        rw [setR_other _ _ h2]
    rw [hEq]; exact Exec.dec (liftRegRS h r) ρ p
  | emit b σ p =>
    intro ρ hρ
    have hEq : patchLoRS h ρ σ = ρ := by
      funext j; dsimp [patchLoRS]; split
      · next hj => exact (hρ ⟨j.val, hj⟩).symm
      · rfl
    rw [hEq]; exact Exec.emit b ρ p
  | adv σ p =>
    intro ρ hρ
    have hEq : patchLoRS h ρ σ = ρ := by
      funext j; dsimp [patchLoRS]; split
      · next hj => exact (hρ ⟨j.val, hj⟩).symm
      · rfl
    rw [hEq]; exact Exec.adv ρ p
  | rewind σ p =>
    intro ρ hρ
    have hEq : patchLoRS h ρ σ = ρ := by
      funext j; dsimp [patchLoRS]; split
      · next hj => exact (hρ ⟨j.val, hj⟩).symm
      · rfl
    rw [hEq]; exact Exec.rewind ρ p
  | ifZT hz _ ih => intro ρ hρ; exact Exec.ifZT (by rw [hρ]; exact hz) (ih ρ hρ)
  | ifZF hnz _ ih => intro ρ hρ; exact Exec.ifZF (by rw [hρ]; exact hnz) (ih ρ hρ)
  | ifSymT hsym _ ih => intro ρ hρ; exact Exec.ifSymT hsym (ih ρ hρ)
  | ifSymF hsym _ ih => intro ρ hρ; exact Exec.ifSymF hsym (ih ρ hρ)
  | seq _ _ ih1 ih2 =>
    intro ρ hρ
    have e1 := ih1 ρ hρ
    have e2 := ih2 (patchLoRS h ρ _) (patchLoRS_lo h ρ _)
    rw [patchLoRS_patch] at e2
    exact Exec.seq e1 e2
  | @whileZ _ _ σ _ hz =>
    intro ρ hρ
    have hEq : patchLoRS h ρ σ = ρ := by
      funext j; dsimp [patchLoRS]; split
      · next hj => exact (hρ ⟨j.val, hj⟩).symm
      · rfl
    rw [hEq]; exact Exec.whileZ (by rw [hρ]; exact hz)
  | whileS hnz _ _ ih1 ih2 =>
    intro ρ hρ
    have e1 := ih1 ρ hρ
    have e2 := ih2 (patchLoRS h ρ _) (patchLoRS_lo h ρ _)
    rw [patchLoRS_patch] at e2
    exact Exec.whileS (by rw [hρ]; exact hnz) e1 e2

private theorem runs_liftStmtRS_preserve {k1 k2 : Nat} (h : k1 ≤ k2) {w : List OutSym}
    {s : Stmt k1} {ρ : Regs k2} {p0 p1 b : Nat} {o : List OutSym}
    (hr : Runs w s (fun i => ρ (liftRegRS h i)) p0 (fun i => ρ (liftRegRS h i)) p1 b o) :
    Runs w (liftStmtRS h s) ρ p0 ρ p1 b o := by
  obtain ⟨c, hc, he⟩ := hr
  have e' := exec_liftStmtRS h he ρ (fun _ => rfl)
  have hEq : patchLoRS h ρ (fun i => ρ (liftRegRS h i)) = ρ := by
    funext j; dsimp [patchLoRS, liftRegRS]; split <;> rfl
  rw [hEq] at e'
  exact ⟨c, hc, e'⟩

/-! ## 2. `clampPairG` (fwd & rev) on `Stmt 25` -/

def emitClampPairFwd25 (rN rA rW1 rP : Fin 26) : Stmt 25 :=
  .seq (emitXLin rP rW1 0 1)
  (.seq (emitGeqLin rN rP rW1 rP 0 0 0 0 1 0)
  (.seq (emitCCopyLin rP rN rP rW1 3 0 0 0 4 1)
  (.seq (emitXLin rP rW1 3 0)
  (.seq (emitCXLin rP rP rW1 3 0 4 2)
  (.seq (emitXLin rP rW1 3 0)
  (.seq (emitGeqLin rA rP rW1 rP 0 0 4 1 5 1)
  (.seq (emitXLin rP rW1 7 1)
  (.seq (emitCCopyLin rP rA rP rW1 7 1 0 0 8 2)
        (emitXLin rP rW1 7 1)))))))))

def emitClampPairFwdRev25 (rN rA rW1 rP : Fin 26) : Stmt 25 :=
  .seq (emitXLin rP rW1 7 1)
  (.seq (emitCCopyLinRev rP rA rP rW1 7 1 0 0 8 2)
  (.seq (emitXLin rP rW1 7 1)
  (.seq (emitGeqLinRev rA rP rW1 rP 0 0 4 1 5 1)
  (.seq (emitXLin rP rW1 3 0)
  (.seq (emitCXLin rP rP rW1 3 0 4 2)
  (.seq (emitXLin rP rW1 3 0)
  (.seq (emitCCopyLinRev rP rN rP rW1 3 0 0 0 4 1)
  (.seq (emitGeqLinRev rN rP rW1 rP 0 0 0 0 1 0)
        (emitXLin rP rW1 0 1)))))))))

def emitClampPair25 (rev : Bool) (rN rA rON rOA rW1 rP : Fin 26) : Stmt 25 :=
  if rev then
    .seq (emitClampPairFwd25 rN rA rW1 rP)
    (.seq (emitCopyLinRev rP rOA rW1 8 2 0 0)
    (.seq (emitCopyLinRev rP rON rW1 4 1 0 0)
          (emitClampPairFwdRev25 rN rA rW1 rP)))
  else
    .seq (emitClampPairFwd25 rN rA rW1 rP)
    (.seq (emitCopyLin rP rON rW1 4 1 0 0)
    (.seq (emitCopyLin rP rOA rW1 8 2 0 0)
          (emitClampPairFwdRev25 rN rA rW1 rP)))

private theorem clampPair_offsets (w : Nat) :
    clampOffC2 w = 0 ∧
    clampOffG1 w = w + 1 ∧
    clampOffG1 w + 2 * (w + 1) = 3 * (w + 1) ∧
    clampOffSn w = 4 * (w + 1) + 1 ∧
    clampOffG2 w = 5 * (w + 1) + 1 ∧
    clampOffG2 w + 2 * (w + 1) = 7 * (w + 1) + 1 ∧
    clampOffSa w = 8 * (w + 1) + 2 ∧
    clampPairSize w = 9 * (w + 1) + 2 := by
  unfold clampOffC2 clampOffG1 clampOffSn clampOffG2 clampOffSa clampPairSize geqSize
  omega

theorem emitClampPairFwd25_spec {m : Nat} {w : List OutSym} (rN rA rW1 rP : Fin 26)
    (hN : rN.val < 14) (hA : rA.val < 14) (hW1 : rW1.val < 14) (hP : rP.val < 14)
    (ww : Nat) (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ)
    (hW1eq : ρ rW1 = ww + 1)
    (hNm : ρ rN + (ww + 1) ≤ m) (hAm : ρ rA + (ww + 1) ≤ m)
    (hPm : ρ rP + clampPairSize ww ≤ m)
    (hNP : Out (ρ rN) (ww + 1) (ρ rP) (clampPairSize ww))
    (hAP : Out (ρ rA) (ww + 1) (ρ rP) (clampPairSize ww)) :
    Runs w (emitClampPairFwd25 rN rA rW1 rP) ρ pos ρ pos
      ((ww + 1) * (4900 * m + 900) + 4600 * m + 2500)
      (encodeQuantumGates (compile m (clampPairFwdG (ρ rN) (ρ rA) ww (ρ rP)))) := by
  have hoff := clampPair_offsets ww
  have hgs : geqSize (ww + 1) = 3 * (ww + 1) + 1 := rfl
  unfold Out at hNP hAP
  have s1 := emitXLin_spec (m := m) (w := w) rP rW1 hP hW1 0 1 ρ pos hz (by rw [hW1eq]; omega)
  have s2 := emitGeqLin_spec (m := m) (w := w) rN rP rW1 rP hN hP hW1 hP 0 0 0 0 1 0 ρ pos hz
    (by omega) (by rw [hW1eq]; omega) (by rw [hW1eq]; omega) (by rw [hW1eq]; omega)
    (by unfold Out; rw [hW1eq]; omega) (by unfold Out; rw [hW1eq]; omega)
  have s3 := emitCCopyLin_spec (m := m) (w := w) rP rN rP rW1 hP hN hP hW1 3 0 0 0 4 1 ρ pos hz
    (by rw [hW1eq]; omega) (by rw [hW1eq]; omega) (by rw [hW1eq]; omega)
    (by rw [hW1eq]; omega) (by rw [hW1eq]; omega)
  have s4 := emitXLin_spec (m := m) (w := w) rP rW1 hP hW1 3 0 ρ pos hz (by rw [hW1eq]; omega)
  have s5 := emitCXLin_spec (m := m) (w := w) rP rP rW1 hP hP hW1 3 0 4 2 ρ pos hz
    (by rw [hW1eq]; omega) (by rw [hW1eq]; omega) (by rw [hW1eq]; omega)
  have s6 := emitXLin_spec (m := m) (w := w) rP rW1 hP hW1 3 0 ρ pos hz (by rw [hW1eq]; omega)
  have s7 := emitGeqLin_spec (m := m) (w := w) rA rP rW1 rP hA hP hW1 hP 0 0 4 1 5 1 ρ pos hz
    (by omega) (by rw [hW1eq]; omega) (by rw [hW1eq]; omega) (by rw [hW1eq]; omega)
    (by unfold Out; rw [hW1eq]; omega) (by unfold Out; rw [hW1eq]; omega)
  have s8 := emitXLin_spec (m := m) (w := w) rP rW1 hP hW1 7 1 ρ pos hz (by rw [hW1eq]; omega)
  have s9 := emitCCopyLin_spec (m := m) (w := w) rP rA rP rW1 hP hA hP hW1 7 1 0 0 8 2 ρ pos hz
    (by rw [hW1eq]; omega) (by rw [hW1eq]; omega) (by rw [hW1eq]; omega)
    (by rw [hW1eq]; omega) (by rw [hW1eq]; omega)
  have s10 := emitXLin_spec (m := m) (w := w) rP rW1 hP hW1 7 1 ρ pos hz (by rw [hW1eq]; omega)
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5
    (runs_seq s6 (runs_seq s7 (runs_seq s8 (runs_seq s9 s10))))))))
  rw [hW1eq] at hseq
  have hout :
      encodeQuantumGates (compile m [AG.x (ρ rP + 0 * (ww + 1) + 1)]) ++
      (encodeQuantumGates (compile m (geqG (ρ rN + 0 * (ww + 1) + 0) (ρ rP + 0 * (ww + 1) + 0) (ww + 1) (ρ rP + 1 * (ww + 1) + 0))) ++
      (encodeQuantumGates (compile m (ccopyG (ρ rP + 3 * (ww + 1) + 0) (ρ rN + 0 * (ww + 1) + 0) (ρ rP + 4 * (ww + 1) + 1) (ww + 1))) ++
      (encodeQuantumGates (compile m [AG.x (ρ rP + 3 * (ww + 1) + 0)]) ++
      (encodeQuantumGates (compile m [AG.cx (ρ rP + 3 * (ww + 1) + 0) (ρ rP + 4 * (ww + 1) + 2)]) ++
      (encodeQuantumGates (compile m [AG.x (ρ rP + 3 * (ww + 1) + 0)]) ++
      (encodeQuantumGates (compile m (geqG (ρ rA + 0 * (ww + 1) + 0) (ρ rP + 4 * (ww + 1) + 1) (ww + 1) (ρ rP + 5 * (ww + 1) + 1))) ++
      (encodeQuantumGates (compile m [AG.x (ρ rP + 7 * (ww + 1) + 1)]) ++
      (encodeQuantumGates (compile m (ccopyG (ρ rP + 7 * (ww + 1) + 1) (ρ rA + 0 * (ww + 1) + 0) (ρ rP + 8 * (ww + 1) + 2) (ww + 1))) ++
       encodeQuantumGates (compile m [AG.x (ρ rP + 7 * (ww + 1) + 1)]))))))))) =
      encodeQuantumGates (compile m (clampPairFwdG (ρ rN) (ρ rA) ww (ρ rP))) := by
    unfold clampPairFwdG
    have hfM : ρ rP + clampOffG1 ww + 2 * (ww + 1) = ρ rP + 3 * (ww + 1) := by omega
    have hfGE : ρ rP + clampOffG2 ww + 2 * (ww + 1) = ρ rP + (7 * (ww + 1) + 1) := by omega
    have hsn1 : ρ rP + clampOffSn ww + 1 = ρ rP + (4 * (ww + 1) + 2) := by omega
    dsimp only []
    rw [hfM, hfGE, hsn1, hoff.1, hoff.2.1, hoff.2.2.2.1, hoff.2.2.2.2.1, hoff.2.2.2.2.2.2.1]
    simp only [Nat.zero_mul, Nat.one_mul, Nat.add_zero, Nat.add_assoc, enc_app, enc_triple,
      List.append_assoc]
  rw [hout] at hseq
  refine runs_mono ?_ hseq
  have hmul :
      (ww + 1) * (2112 * m + 370) + (ww + 1) * (288 * m + 36) +
      (ww + 1) * (2112 * m + 370) + (ww + 1) * (288 * m + 36) ≤
      (ww + 1) * (4900 * m + 900) := by
    rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  omega

theorem emitClampPairFwdRev25_spec {m : Nat} {w : List OutSym} (rN rA rW1 rP : Fin 26)
    (hN : rN.val < 14) (hA : rA.val < 14) (hW1 : rW1.val < 14) (hP : rP.val < 14)
    (ww : Nat) (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ)
    (hW1eq : ρ rW1 = ww + 1)
    (hNm : ρ rN + (ww + 1) ≤ m) (hAm : ρ rA + (ww + 1) ≤ m)
    (hPm : ρ rP + clampPairSize ww ≤ m)
    (hNP : Out (ρ rN) (ww + 1) (ρ rP) (clampPairSize ww))
    (hAP : Out (ρ rA) (ww + 1) (ρ rP) (clampPairSize ww)) :
    Runs w (emitClampPairFwdRev25 rN rA rW1 rP) ρ pos ρ pos
      ((ww + 1) * (4900 * m + 900) + 4600 * m + 2500)
      (encodeQuantumGates (compile m (clampPairFwdG (ρ rN) (ρ rA) ww (ρ rP)).reverse)) := by
  have hoff := clampPair_offsets ww
  have hgs : geqSize (ww + 1) = 3 * (ww + 1) + 1 := rfl
  unfold Out at hNP hAP
  have s1 := emitXLin_spec (m := m) (w := w) rP rW1 hP hW1 7 1 ρ pos hz (by rw [hW1eq]; omega)
  have s2 := emitCCopyLinRev_spec (m := m) (w := w) rP rA rP rW1 hP hA hP hW1 7 1 0 0 8 2 ρ pos hz
    (by rw [hW1eq]; omega) (by rw [hW1eq]; omega) (by rw [hW1eq]; omega)
    (by rw [hW1eq]; omega) (by rw [hW1eq]; omega)
  have s3 := emitXLin_spec (m := m) (w := w) rP rW1 hP hW1 7 1 ρ pos hz (by rw [hW1eq]; omega)
  have s4 := emitGeqLinRev_spec (m := m) (w := w) rA rP rW1 rP hA hP hW1 hP 0 0 4 1 5 1 ρ pos hz
    (by omega) (by rw [hW1eq]; omega) (by rw [hW1eq]; omega) (by rw [hW1eq]; omega)
    (by unfold Out; rw [hW1eq]; omega) (by unfold Out; rw [hW1eq]; omega)
  have s5 := emitXLin_spec (m := m) (w := w) rP rW1 hP hW1 3 0 ρ pos hz (by rw [hW1eq]; omega)
  have s6 := emitCXLin_spec (m := m) (w := w) rP rP rW1 hP hP hW1 3 0 4 2 ρ pos hz
    (by rw [hW1eq]; omega) (by rw [hW1eq]; omega) (by rw [hW1eq]; omega)
  have s7 := emitXLin_spec (m := m) (w := w) rP rW1 hP hW1 3 0 ρ pos hz (by rw [hW1eq]; omega)
  have s8 := emitCCopyLinRev_spec (m := m) (w := w) rP rN rP rW1 hP hN hP hW1 3 0 0 0 4 1 ρ pos hz
    (by rw [hW1eq]; omega) (by rw [hW1eq]; omega) (by rw [hW1eq]; omega)
    (by rw [hW1eq]; omega) (by rw [hW1eq]; omega)
  have s9 := emitGeqLinRev_spec (m := m) (w := w) rN rP rW1 rP hN hP hW1 hP 0 0 0 0 1 0 ρ pos hz
    (by omega) (by rw [hW1eq]; omega) (by rw [hW1eq]; omega) (by rw [hW1eq]; omega)
    (by unfold Out; rw [hW1eq]; omega) (by unfold Out; rw [hW1eq]; omega)
  have s10 := emitXLin_spec (m := m) (w := w) rP rW1 hP hW1 0 1 ρ pos hz (by rw [hW1eq]; omega)
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5
    (runs_seq s6 (runs_seq s7 (runs_seq s8 (runs_seq s9 s10))))))))
  rw [hW1eq] at hseq
  have hout :
      encodeQuantumGates (compile m [AG.x (ρ rP + 7 * (ww + 1) + 1)]) ++
      (encodeQuantumGates (compile m (ccopyG (ρ rP + 7 * (ww + 1) + 1) (ρ rA + 0 * (ww + 1) + 0) (ρ rP + 8 * (ww + 1) + 2) (ww + 1)).reverse) ++
      (encodeQuantumGates (compile m [AG.x (ρ rP + 7 * (ww + 1) + 1)]) ++
      (encodeQuantumGates (compile m (geqG (ρ rA + 0 * (ww + 1) + 0) (ρ rP + 4 * (ww + 1) + 1) (ww + 1) (ρ rP + 5 * (ww + 1) + 1)).reverse) ++
      (encodeQuantumGates (compile m [AG.x (ρ rP + 3 * (ww + 1) + 0)]) ++
      (encodeQuantumGates (compile m [AG.cx (ρ rP + 3 * (ww + 1) + 0) (ρ rP + 4 * (ww + 1) + 2)]) ++
      (encodeQuantumGates (compile m [AG.x (ρ rP + 3 * (ww + 1) + 0)]) ++
      (encodeQuantumGates (compile m (ccopyG (ρ rP + 3 * (ww + 1) + 0) (ρ rN + 0 * (ww + 1) + 0) (ρ rP + 4 * (ww + 1) + 1) (ww + 1)).reverse) ++
      (encodeQuantumGates (compile m (geqG (ρ rN + 0 * (ww + 1) + 0) (ρ rP + 0 * (ww + 1) + 0) (ww + 1) (ρ rP + 1 * (ww + 1) + 0)).reverse) ++
       encodeQuantumGates (compile m [AG.x (ρ rP + 0 * (ww + 1) + 1)]))))))))) =
      encodeQuantumGates (compile m (clampPairFwdG (ρ rN) (ρ rA) ww (ρ rP)).reverse) := by
    unfold clampPairFwdG
    have hfM : ρ rP + clampOffG1 ww + 2 * (ww + 1) = ρ rP + 3 * (ww + 1) := by omega
    have hfGE : ρ rP + clampOffG2 ww + 2 * (ww + 1) = ρ rP + (7 * (ww + 1) + 1) := by omega
    have hsn1 : ρ rP + clampOffSn ww + 1 = ρ rP + (4 * (ww + 1) + 2) := by omega
    dsimp only []
    rw [hfM, hfGE, hsn1, hoff.1, hoff.2.1, hoff.2.2.2.1, hoff.2.2.2.2.1, hoff.2.2.2.2.2.2.1]
    simp only [Nat.zero_mul, Nat.one_mul, Nat.add_zero, Nat.add_assoc,
      List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      enc_app, List.append_assoc]
  rw [hout] at hseq
  refine runs_mono ?_ hseq
  have hmul :
      (ww + 1) * (288 * m + 50) + (ww + 1) * (2112 * m + 380) +
      (ww + 1) * (288 * m + 50) + (ww + 1) * (2112 * m + 380) ≤
      (ww + 1) * (4900 * m + 900) := by
    rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  omega

def clampPairCost (ww m : Nat) : Nat :=
  (ww + 1) * (10200 * m + 1900) + 10000 * m + 5600



private theorem add4_le {a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 : Nat}
    (h1 : a1 + a2 + a3 + a4 ≤ c1) (h2 : b1 + b2 + b3 + b4 ≤ c2) :
    (a1 + b1) + ((a2 + b2) + ((a3 + b3) + (a4 + b4))) ≤ c1 + c2 := by omega

private theorem add3_le {a1 a2 a3 b1 b2 b3 c1 c2 : Nat}
    (h1 : a1 + a2 + a3 ≤ c1) (h2 : b1 + b2 + b3 ≤ c2) :
    (a1 + b1) + (a2 + b2) + (a3 + b3) ≤ c1 + c2 := by omega

private theorem clampPairCost_arith_fwd (ww m : Nat) :
    (ww + 1) * (4900 * m + 900) + 4600 * m + 2500 +
    ((ww + 1) * (192 * m + 27) + (16 * 4 + 96) * m + 10 * 4 + 2 * 1 + 70 +
      ((ww + 1) * (192 * m + 27) + (16 * 8 + 96) * m + 10 * 8 + 2 * 2 + 70 +
        ((ww + 1) * (4900 * m + 900) + 4600 * m + 2500))) ≤
    clampPairCost ww m := by
  unfold clampPairCost
  have h1 : (ww + 1) * (4900 * m + 900) + (ww + 1) * (192 * m + 27) +
      (ww + 1) * (192 * m + 27) + (ww + 1) * (4900 * m + 900) ≤
      (ww + 1) * (10200 * m + 1900) := by
    rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add]
    exact Nat.mul_le_mul_left (ww + 1) (by omega)
  have h2 : (4600 * m + 2500) + ((16 * 4 + 96) * m + 10 * 4 + 2 * 1 + 70) +
      ((16 * 8 + 96) * m + 10 * 8 + 2 * 2 + 70) + (4600 * m + 2500) ≤ 10000 * m + 5600 := by omega
  have h3 := add4_le h1 h2
  simp only [Nat.add_assoc] at h3 ⊢
  exact h3

private theorem clampPairCost_arith_rev (ww m : Nat) :
    (ww + 1) * (4900 * m + 900) + 4600 * m + 2500 +
    ((ww + 1) * (192 * m + 40) + (16 * 8 + 128) * m + 10 * 8 + 2 * 2 + 90 +
      ((ww + 1) * (192 * m + 40) + (16 * 4 + 128) * m + 10 * 4 + 2 * 1 + 90 +
        ((ww + 1) * (4900 * m + 900) + 4600 * m + 2500))) ≤
    clampPairCost ww m := by
  unfold clampPairCost
  have h1 : (ww + 1) * (4900 * m + 900) + (ww + 1) * (192 * m + 40) +
      (ww + 1) * (192 * m + 40) + (ww + 1) * (4900 * m + 900) ≤
      (ww + 1) * (10200 * m + 1900) := by
    rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add]
    exact Nat.mul_le_mul_left (ww + 1) (by omega)
  have h2 : (4600 * m + 2500) + ((16 * 8 + 128) * m + 10 * 8 + 2 * 2 + 90) +
      ((16 * 4 + 128) * m + 10 * 4 + 2 * 1 + 90) + (4600 * m + 2500) ≤ 10000 * m + 5600 := by omega
  have h3 := add4_le h1 h2
  simp only [Nat.add_assoc] at h3 ⊢
  exact h3

theorem emitClampPair25_spec {m : Nat} {w : List OutSym} (rev : Bool)
    (rN rA rON rOA rW1 rP : Fin 26)
    (hN : rN.val < 14) (hA : rA.val < 14) (hON : rON.val < 14) (hOA : rOA.val < 14)
    (hW1 : rW1.val < 14) (hP : rP.val < 14)
    (ww : Nat) (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ)
    (hW1eq : ρ rW1 = ww + 1)
    (hNm : ρ rN + (ww + 1) ≤ m) (hAm : ρ rA + (ww + 1) ≤ m)
    (hONm : ρ rON + (ww + 1) ≤ m) (hOAm : ρ rOA + (ww + 1) ≤ m)
    (hPm : ρ rP + clampPairSize ww ≤ m)
    (hNP : Out (ρ rN) (ww + 1) (ρ rP) (clampPairSize ww))
    (hAP : Out (ρ rA) (ww + 1) (ρ rP) (clampPairSize ww))
    (hONP : Out (ρ rON) (ww + 1) (ρ rP) (clampPairSize ww))
    (hOAP : Out (ρ rOA) (ww + 1) (ρ rP) (clampPairSize ww)) :
    Runs w (emitClampPair25 rev rN rA rON rOA rW1 rP) ρ pos ρ pos (clampPairCost ww m)
      (encodeQuantumGates (compile m
        (if rev then (clampPairG (ρ rN) (ρ rA) (ρ rON) (ρ rOA) ww (ρ rP)).reverse
         else clampPairG (ρ rN) (ρ rA) (ρ rON) (ρ rOA) ww (ρ rP)))) := by
  have hoff := clampPair_offsets ww
  unfold Out at hONP hOAP
  have s1 := emitClampPairFwd25_spec (m := m) (w := w) rN rA rW1 rP hN hA hW1 hP ww ρ pos hz
    hW1eq hNm hAm hPm hNP hAP
  have s3 := emitClampPairFwdRev25_spec (m := m) (w := w) rN rA rW1 rP hN hA hW1 hP ww ρ pos hz
    hW1eq hNm hAm hPm hNP hAP
  unfold emitClampPair25
  cases rev
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have s2a := emitCopyLin_spec (m := m) (w := w) rP rON rW1 hP hON hW1 4 1 0 0 ρ pos hz
      (by rw [hW1eq]; omega) (by rw [hW1eq]; omega) (by rw [hW1eq]; omega)
    have s2b := emitCopyLin_spec (m := m) (w := w) rP rOA rW1 hP hOA hW1 8 2 0 0 ρ pos hz
      (by rw [hW1eq]; omega) (by rw [hW1eq]; omega) (by rw [hW1eq]; omega)
    have hseq := runs_seq s1 (runs_seq s2a (runs_seq s2b s3))
    rw [hW1eq] at hseq
    have hgate :
        encodeQuantumGates (compile m (clampPairG (ρ rN) (ρ rA) (ρ rON) (ρ rOA) ww (ρ rP))) =
        encodeQuantumGates (compile m (clampPairFwdG (ρ rN) (ρ rA) ww (ρ rP))) ++
        (encodeQuantumGates (compile m (copyG (ρ rP + 4 * (ww + 1) + 1) (ρ rON) (ww + 1))) ++
         (encodeQuantumGates (compile m (copyG (ρ rP + 8 * (ww + 1) + 2) (ρ rOA) (ww + 1))) ++
          encodeQuantumGates (compile m (clampPairFwdG (ρ rN) (ρ rA) ww (ρ rP)).reverse))) := by
      unfold clampPairG
      simp only [enc_app, List.append_assoc, hoff.2.2.2.1, hoff.2.2.2.2.2.2.1, Nat.add_assoc]
    simp only [Nat.zero_mul, Nat.add_zero] at hseq
    rw [hgate]
    exact runs_mono (clampPairCost_arith_fwd ww m) hseq
  · simp only [↓reduceIte]
    have s2a := emitCopyLinRev_spec (m := m) (w := w) rP rOA rW1 hP hOA hW1 8 2 0 0 ρ pos hz
      (by rw [hW1eq]; omega) (by rw [hW1eq]; omega) (by rw [hW1eq]; omega)
    have s2b := emitCopyLinRev_spec (m := m) (w := w) rP rON rW1 hP hON hW1 4 1 0 0 ρ pos hz
      (by rw [hW1eq]; omega) (by rw [hW1eq]; omega) (by rw [hW1eq]; omega)
    have hseq := runs_seq s1 (runs_seq s2a (runs_seq s2b s3))
    rw [hW1eq] at hseq
    have hgate :
        encodeQuantumGates (compile m (clampPairG (ρ rN) (ρ rA) (ρ rON) (ρ rOA) ww (ρ rP)).reverse) =
        encodeQuantumGates (compile m (clampPairFwdG (ρ rN) (ρ rA) ww (ρ rP))) ++
        (encodeQuantumGates (compile m (copyG (ρ rP + 8 * (ww + 1) + 2) (ρ rOA) (ww + 1)).reverse) ++
         (encodeQuantumGates (compile m (copyG (ρ rP + 4 * (ww + 1) + 1) (ρ rON) (ww + 1)).reverse) ++
          encodeQuantumGates (compile m (clampPairFwdG (ρ rN) (ρ rA) ww (ρ rP)).reverse))) := by
      unfold clampPairG
      simp only [List.reverse_append, List.reverse_reverse, enc_app, List.append_assoc,
        hoff.2.2.2.1, hoff.2.2.2.2.2.2.1, Nat.add_assoc]
    simp only [Nat.zero_mul, Nat.add_zero] at hseq
    rw [hgate]
    exact runs_mono (clampPairCost_arith_rev ww m) hseq

/-! ## 3. `tryCandStepG` (fwd & rev) on `Stmt 49` -/

/-- Entry/exit invariant for 6-argument `Stmt 49` emitters (args in `38..43`). -/
def TopZero49_6 (ρ : Regs 49) : Prop :=
  ∀ i : Fin 50, (i.val < 38 ∨ 44 ≤ i.val) → ρ i = 0

private def loadTryFrame49 : Stmt 49 :=
  .seq (addCopies 38 0 48 1)
  (.seq (addCopies 39 1 48 1)
  (.seq (addCopies 40 2 48 1)
  (.seq (addCopies 41 3 48 1)
  (.seq (addCopies 42 4 48 1)
  (.seq (addCopies 42 5 48 1)
  (.seq (.inc 5)
  (.seq (addCopies 43 6 48 1)  (.seq (addCopies 43 7 48 1)
  (.seq (.inc 7)
  (.seq (addCopies 43 8 48 1)
        (addIncs 8 2)))))))))))

private def zeroTryFrame49 : Stmt 49 :=
  .seq (zeroReg 0) (.seq (zeroReg 1) (.seq (zeroReg 2) (.seq (zeroReg 3)
  (.seq (zeroReg 4) (.seq (zeroReg 5) (.seq (zeroReg 6) (.seq (zeroReg 7) (zeroReg 8))))))))

private def tryFrameRegs (ρ : Regs 49) : Regs 49 :=
  setR (setR (setR (setR (setR (setR (setR (setR (setR ρ
    0 (ρ 38)) 1 (ρ 39)) 2 (ρ 40)) 3 (ρ 41)) 4 (ρ 42)) 5 (ρ 42 + 1)) 6 (ρ 43)) 7 (ρ 43 + 1)) 8 (ρ 43 + 2)

private theorem tryFrameRegs_ge9 (ρ : Regs 49) (i : Fin 50) (hi : 9 ≤ i.val) :
    tryFrameRegs ρ i = ρ i := by
  unfold tryFrameRegs
  rw [setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 8 by omega)),
      setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 7 by omega)),
      setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 6 by omega)),
      setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 5 by omega)),
      setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 4 by omega)),
      setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 3 by omega)),
      setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 2 by omega)),
      setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 1 by omega)),
      setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 0 by omega))]

private theorem loadTryFrame49_spec {m : Nat} {w : List OutSym} (ρ : Regs 49) (pos : Nat)
    (hz : TopZero49_6 ρ)
    (h38 : ρ 38 ≤ m) (h39 : ρ 39 ≤ m) (h40 : ρ 40 ≤ m) (h41 : ρ 41 ≤ m)
    (h42 : ρ 42 ≤ m) (h43 : ρ 43 ≤ m) :
    Runs w loadTryFrame49 ρ pos (tryFrameRegs ρ) pos (150 * m + 120) [] := by
  have hz48 : ρ 48 = 0 := hz 48 (Or.inr (by decide))
  have s0 := addCopies_spec (w := w) (38 : Fin 50) 0 48 (by decide) (by decide) (by decide) 1 ρ pos hz48
  set ρ0 := setR ρ 0 (ρ 0 + 1 * ρ 38)
  have s1 := addCopies_spec (w := w) (39 : Fin 50) 1 48 (by decide) (by decide) (by decide) 1 ρ0 pos (by simp [ρ0, setR_other, hz48])
  set ρ1 := setR ρ0 1 (ρ0 1 + 1 * ρ0 39)
  have s2 := addCopies_spec (w := w) (40 : Fin 50) 2 48 (by decide) (by decide) (by decide) 1 ρ1 pos (by simp [ρ1, ρ0, setR_other, hz48])
  set ρ2 := setR ρ1 2 (ρ1 2 + 1 * ρ1 40)
  have s3 := addCopies_spec (w := w) (41 : Fin 50) 3 48 (by decide) (by decide) (by decide) 1 ρ2 pos (by simp [ρ2, ρ1, ρ0, setR_other, hz48])
  set ρ3 := setR ρ2 3 (ρ2 3 + 1 * ρ2 41)
  have s4 := addCopies_spec (w := w) (42 : Fin 50) 4 48 (by decide) (by decide) (by decide) 1 ρ3 pos (by simp [ρ3, ρ2, ρ1, ρ0, setR_other, hz48])
  set ρ4 := setR ρ3 4 (ρ3 4 + 1 * ρ3 42)
  have s5 := addCopies_spec (w := w) (42 : Fin 50) 5 48 (by decide) (by decide) (by decide) 1 ρ4 pos (by simp [ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz48])
  set ρ5 := setR ρ4 5 (ρ4 5 + 1 * ρ4 42)
  have s6 := runs_inc (w := w) (5 : Fin 50) ρ5 pos
  set ρ6 := setR ρ5 5 (ρ5 5 + 1)
  have s7 := addCopies_spec (w := w) (43 : Fin 50) 6 48 (by decide) (by decide) (by decide) 1 ρ6 pos (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz48])
  set ρ7 := setR ρ6 6 (ρ6 6 + 1 * ρ6 43)
  have s8 := addCopies_spec (w := w) (43 : Fin 50) 7 48 (by decide) (by decide) (by decide) 1 ρ7 pos (by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz48])
  set ρ8 := setR ρ7 7 (ρ7 7 + 1 * ρ7 43)
  have s9 := runs_inc (w := w) (7 : Fin 50) ρ8 pos
  set ρ9 := setR ρ8 7 (ρ8 7 + 1)
  have s10 := addCopies_spec (w := w) (43 : Fin 50) 8 48 (by decide) (by decide) (by decide) 1 ρ9 pos (by simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz48])
  set ρ10 := setR ρ9 8 (ρ9 8 + 1 * ρ9 43)
  have s11 := addIncs_spec (w := w) (8 : Fin 50) 2 ρ10 pos
  set ρ11 := setR ρ10 8 (ρ10 8 + 2)
  have hseq := runs_seq s0 (runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5
    (runs_seq s6 (runs_seq s7 (runs_seq s8 (runs_seq s9 (runs_seq s10 s11))))))))))
  simp only [List.nil_append] at hseq
  have hEq : ρ11 = tryFrameRegs ρ := by
    funext i; unfold tryFrameRegs
    rcases i with ⟨v, hv⟩
    have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8 ∨ 9 ≤ v := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hge
    · change ρ11 0 = _; simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 0 (Or.inl (by decide))]
    · change ρ11 1 = _; simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 1 (Or.inl (by decide))]
    · change ρ11 2 = _; simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 2 (Or.inl (by decide))]
    · change ρ11 3 = _; simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 3 (Or.inl (by decide))]
    · change ρ11 4 = _; simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 4 (Or.inl (by decide))]
    · change ρ11 5 = _; simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 5 (Or.inl (by decide))]
    · change ρ11 6 = _; simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 6 (Or.inl (by decide))]
    · change ρ11 7 = _; simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 7 (Or.inl (by decide))]
    · change ρ11 8 = _; simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 8 (Or.inl (by decide))]
    · have h0 : (⟨v, hv⟩ : Fin 50) ≠ 0 := Fin.ne_of_val_ne (show v ≠ 0 by omega)
      have h1 : (⟨v, hv⟩ : Fin 50) ≠ 1 := Fin.ne_of_val_ne (show v ≠ 1 by omega)
      have h2 : (⟨v, hv⟩ : Fin 50) ≠ 2 := Fin.ne_of_val_ne (show v ≠ 2 by omega)
      have h3 : (⟨v, hv⟩ : Fin 50) ≠ 3 := Fin.ne_of_val_ne (show v ≠ 3 by omega)
      have h4 : (⟨v, hv⟩ : Fin 50) ≠ 4 := Fin.ne_of_val_ne (show v ≠ 4 by omega)
      have h5 : (⟨v, hv⟩ : Fin 50) ≠ 5 := Fin.ne_of_val_ne (show v ≠ 5 by omega)
      have h6 : (⟨v, hv⟩ : Fin 50) ≠ 6 := Fin.ne_of_val_ne (show v ≠ 6 by omega)
      have h7 : (⟨v, hv⟩ : Fin 50) ≠ 7 := Fin.ne_of_val_ne (show v ≠ 7 by omega)
      have h8 : (⟨v, hv⟩ : Fin 50) ≠ 8 := Fin.ne_of_val_ne (show v ≠ 8 by omega)
      simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0,
        setR_other _ _ h0, setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3,
        setR_other _ _ h4, setR_other _ _ h5, setR_other _ _ h6, setR_other _ _ h7, setR_other _ _ h8]
  rw [hEq] at hseq
  have r0 : ρ0 39 = ρ 39 := by simp [ρ0, setR_other]
  have r1 : ρ1 40 = ρ 40 := by simp [ρ1, ρ0, setR_other]
  have r2 : ρ2 41 = ρ 41 := by simp [ρ2, ρ1, ρ0, setR_other]
  have r3 : ρ3 42 = ρ 42 := by simp [ρ3, ρ2, ρ1, ρ0, setR_other]
  have r4 : ρ4 42 = ρ 42 := by simp [ρ4, ρ3, ρ2, ρ1, ρ0, setR_other]
  have r6 : ρ6 43 = ρ 43 := by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other]
  have r7 : ρ7 43 = ρ 43 := by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other]
  have r9 : ρ9 43 = ρ 43 := by simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other]
  rw [r0, r1, r2, r3, r4, r6, r7, r9] at hseq
  exact runs_mono (by omega) hseq

private theorem zeroTryFrame49_spec {m : Nat} {w : List OutSym} (ρ : Regs 49) (pos : Nat)
    (hz : TopZero49_6 ρ)
    (h38 : ρ 38 ≤ m) (h39 : ρ 39 ≤ m) (h40 : ρ 40 ≤ m) (h41 : ρ 41 ≤ m)
    (h42 : ρ 42 + 1 ≤ m) (h43 : ρ 43 + 2 ≤ m) :
    Runs w zeroTryFrame49 (tryFrameRegs ρ) pos ρ pos (60 * m + 30) [] := by
  set σ0 := tryFrameRegs ρ
  have s0 := zeroReg_spec (w := w) (0 : Fin 50) (ρ 38) σ0 pos (by simp [σ0, tryFrameRegs, setR_other, setR_same])
  set σ1 := setR σ0 0 0
  have s1 := zeroReg_spec (w := w) (1 : Fin 50) (ρ 39) σ1 pos (by simp [σ1, σ0, tryFrameRegs, setR_other, setR_same])
  set σ2 := setR σ1 1 0
  have s2 := zeroReg_spec (w := w) (2 : Fin 50) (ρ 40) σ2 pos (by simp [σ2, σ1, σ0, tryFrameRegs, setR_other, setR_same])
  set σ3 := setR σ2 2 0
  have s3 := zeroReg_spec (w := w) (3 : Fin 50) (ρ 41) σ3 pos (by simp [σ3, σ2, σ1, σ0, tryFrameRegs, setR_other, setR_same])
  set σ4 := setR σ3 3 0
  have s4 := zeroReg_spec (w := w) (4 : Fin 50) (ρ 42) σ4 pos (by simp [σ4, σ3, σ2, σ1, σ0, tryFrameRegs, setR_other, setR_same])
  set σ5 := setR σ4 4 0
  have s5 := zeroReg_spec (w := w) (5 : Fin 50) (ρ 42 + 1) σ5 pos (by simp [σ5, σ4, σ3, σ2, σ1, σ0, tryFrameRegs, setR_other, setR_same])
  set σ6 := setR σ5 5 0
  have s6 := zeroReg_spec (w := w) (6 : Fin 50) (ρ 43) σ6 pos (by simp [σ6, σ5, σ4, σ3, σ2, σ1, σ0, tryFrameRegs, setR_other, setR_same])
  set σ7 := setR σ6 6 0
  have s7 := zeroReg_spec (w := w) (7 : Fin 50) (ρ 43 + 1) σ7 pos (by simp [σ7, σ6, σ5, σ4, σ3, σ2, σ1, σ0, tryFrameRegs, setR_other, setR_same])
  set σ8 := setR σ7 7 0
  have s8 := zeroReg_spec (w := w) (8 : Fin 50) (ρ 43 + 2) σ8 pos (by simp [σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, σ0, tryFrameRegs, setR_other, setR_same])
  set σ9 := setR σ8 8 0
  have hseq := runs_seq s0 (runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6 (runs_seq s7 s8)))))))
  simp only [List.nil_append] at hseq
  have hEq : σ9 = ρ := by
    funext i; rcases i with ⟨v, hv⟩
    have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8 ∨ 9 ≤ v := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hge
    · change σ9 0 = ρ 0; simp [σ9, σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, setR_other, setR_same, hz 0 (Or.inl (by decide))]
    · change σ9 1 = ρ 1; simp [σ9, σ8, σ7, σ6, σ5, σ4, σ3, σ2, setR_other, setR_same, hz 1 (Or.inl (by decide))]
    · change σ9 2 = ρ 2; simp [σ9, σ8, σ7, σ6, σ5, σ4, σ3, setR_other, setR_same, hz 2 (Or.inl (by decide))]
    · change σ9 3 = ρ 3; simp [σ9, σ8, σ7, σ6, σ5, σ4, setR_other, setR_same, hz 3 (Or.inl (by decide))]
    · change σ9 4 = ρ 4; simp [σ9, σ8, σ7, σ6, σ5, setR_other, setR_same, hz 4 (Or.inl (by decide))]
    · change σ9 5 = ρ 5; simp [σ9, σ8, σ7, σ6, setR_other, setR_same, hz 5 (Or.inl (by decide))]
    · change σ9 6 = ρ 6; simp [σ9, σ8, σ7, setR_other, setR_same, hz 6 (Or.inl (by decide))]
    · change σ9 7 = ρ 7; simp [σ9, σ8, setR_other, setR_same, hz 7 (Or.inl (by decide))]
    · change σ9 8 = ρ 8; simp [σ9, setR_same, hz 8 (Or.inl (by decide))]
    · have h0 : (⟨v, hv⟩ : Fin 50) ≠ 0 := Fin.ne_of_val_ne (show v ≠ 0 by omega)
      have h1 : (⟨v, hv⟩ : Fin 50) ≠ 1 := Fin.ne_of_val_ne (show v ≠ 1 by omega)
      have h2 : (⟨v, hv⟩ : Fin 50) ≠ 2 := Fin.ne_of_val_ne (show v ≠ 2 by omega)
      have h3 : (⟨v, hv⟩ : Fin 50) ≠ 3 := Fin.ne_of_val_ne (show v ≠ 3 by omega)
      have h4 : (⟨v, hv⟩ : Fin 50) ≠ 4 := Fin.ne_of_val_ne (show v ≠ 4 by omega)
      have h5 : (⟨v, hv⟩ : Fin 50) ≠ 5 := Fin.ne_of_val_ne (show v ≠ 5 by omega)
      have h6 : (⟨v, hv⟩ : Fin 50) ≠ 6 := Fin.ne_of_val_ne (show v ≠ 6 by omega)
      have h7 : (⟨v, hv⟩ : Fin 50) ≠ 7 := Fin.ne_of_val_ne (show v ≠ 7 by omega)
      have h8 : (⟨v, hv⟩ : Fin 50) ≠ 8 := Fin.ne_of_val_ne (show v ≠ 8 by omega)
      simp [σ9, σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, σ0, tryFrameRegs,
        setR_other _ _ h0, setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3,
        setR_other _ _ h4, setR_other _ _ h5, setR_other _ _ h6, setR_other _ _ h7, setR_other _ _ h8]
  rw [hEq] at hseq
  exact runs_mono (by omega) hseq

private def emitTryCandBody49 (rev : Bool) : Stmt 49 :=
  let l37 := liftStmtRS (by decide : 37 ≤ 49)
  let l25 := liftStmtRS (by decide : 25 ≤ 49)
  if rev then
    .seq (l25 (emitCCopyRevAt 3 2 1 5))
    (.seq (l37 (emitDivCheckAt 0 0 2 6 4 5 8))
    (.seq (l25 (emitIsZeroRevAt 1 7 5 8))
    (.seq (l25 (emitCCXLin 7 6 3 5 0 0 0 0 0 0))
    (.seq (l25 (emitIsZeroRevAt 1 7 5 8))
          (l37 (emitDivCheckAt 0 0 2 6 4 5 8))))))
  else
    .seq (l37 (emitDivCheckAt 0 0 2 6 4 5 8))
    (.seq (l25 (emitIsZeroAt 1 7 5 8))
    (.seq (l25 (emitCCXLin 7 6 3 5 0 0 0 0 0 0))
    (.seq (l25 (emitIsZeroAt 1 7 5 8))
    (.seq (l37 (emitDivCheckAt 0 0 2 6 4 5 8))
          (l25 (emitCCopyAt 3 2 1 5))))))

/-- State-preserving emitter for `tryCandStepG` (fwd & rev) on `Stmt 49` (args in `38..43`). -/
def emitTryCandStep49 (rev : Bool) : Stmt 49 :=
  .seq loadTryFrame49 (.seq (emitTryCandBody49 rev) zeroTryFrame49)

def tryCandCost (ww m : Nat) : Nat :=
  (ww + 1) * ((ww + 1) * (11600 * m + 2000) + 46000 * m + 16000) + 52000 * m + 26000

theorem emitTryCandStep49_spec {m : Nat} {w : List OutSym} (rev : Bool)
    (ρ : Regs 49) (pos : Nat) (hz : TopZero49_6 ρ)
    (hWpos : 1 ≤ ρ 42)
    (hMm : ρ 38 + (ρ 42 + 1) ≤ m) (hDm : ρ 39 + (ρ 42 + 1) ≤ m)
    (hGm : ρ 40 + (ρ 42 + 1) ≤ m) (hTm : ρ 41 < m)
    (hPm : ρ 43 + tryCandSize (ρ 42) ≤ m)
    (hMP : Out (ρ 38) (ρ 42 + 1) (ρ 43) (tryCandSize (ρ 42)))
    (hDP : Out (ρ 39) (ρ 42 + 1) (ρ 43) (tryCandSize (ρ 42)))
    (hGP : Out (ρ 40) (ρ 42 + 1) (ρ 43) (tryCandSize (ρ 42)))
    (hTP : ρ 41 < ρ 43 ∨ ρ 43 + tryCandSize (ρ 42) ≤ ρ 41)
    (hDG : ρ 39 + (ρ 42 + 1) ≤ ρ 40 ∨ ρ 40 + (ρ 42 + 1) ≤ ρ 39)
    (hTD : ρ 41 < ρ 39 ∨ ρ 39 + (ρ 42 + 1) ≤ ρ 41) :
    Runs w (emitTryCandStep49 rev) ρ pos ρ pos (tryCandCost (ρ 42) m)
      (encodeQuantumGates (compile m
        (if rev then (tryCandStepG (ρ 38) (ρ 39) (ρ 40) (ρ 41) (ρ 42) (ρ 43)).reverse
         else tryCandStepG (ρ 38) (ρ 39) (ρ 40) (ρ 41) (ρ 42) (ρ 43)))) := by
  have hts : tryCandSize (ρ 42) = 2 + (divCheckSize (ρ 42) + (ρ 42 + 1)) := rfl
  unfold Out at hMP hDP hGP
  have hpre := loadTryFrame49_spec (m := m) (w := w) ρ pos hz
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hpost := zeroTryFrame49_spec (m := m) (w := w) ρ pos hz
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  set σ := tryFrameRegs ρ
  have h0 : σ 0 = ρ 38 := by simp [σ, tryFrameRegs, setR_other, setR_same]
  have h1 : σ 1 = ρ 39 := by simp [σ, tryFrameRegs, setR_other, setR_same]
  have h2 : σ 2 = ρ 40 := by simp [σ, tryFrameRegs, setR_other, setR_same]
  have h3 : σ 3 = ρ 41 := by simp [σ, tryFrameRegs, setR_other, setR_same]
  have h4 : σ 4 = ρ 42 := by simp [σ, tryFrameRegs, setR_other, setR_same]
  have h5 : σ 5 = ρ 42 + 1 := by simp [σ, tryFrameRegs, setR_other, setR_same]
  have h6 : σ 6 = ρ 43 := by simp [σ, tryFrameRegs, setR_other, setR_same]
  have h7 : σ 7 = ρ 43 + 1 := by simp [σ, tryFrameRegs, setR_other, setR_same]
  have h8 : σ 8 = ρ 43 + 2 := by simp [σ, tryFrameRegs, setR_same]
  have hz37 : ZeroFrom 12 (fun i : Fin 38 => σ (liftRegRS (by decide : 37 ≤ 49) i)) := fun i hi => by
    dsimp only [σ]; rw [tryFrameRegs_ge9 _ _ (by dsimp [liftRegRS]; omega)]
    exact hz (liftRegRS (by decide : 37 ≤ 49) i) (Or.inl (by dsimp [liftRegRS]; omega))
  have hz25 : ZeroFrom 14 (fun i : Fin 26 => σ (liftRegRS (by decide : 25 ≤ 49) i)) := fun i hi => by
    dsimp only [σ]; rw [tryFrameRegs_ge9 _ _ (by dsimp [liftRegRS]; omega)]
    exact hz (liftRegRS (by decide : 25 ≤ 49) i) (Or.inl (by dsimp [liftRegRS]; omega))
  have hDC : Runs w (liftStmtRS (by decide : 37 ≤ 49) (emitDivCheckAt 0 0 2 6 4 5 8)) σ pos σ pos
      ((ρ 42 + 1) * ((ρ 42 + 1) * (5760 * m + 990) + 21900 * m + 7760) + 23500 * m + 12000)
      (encodeQuantumGates (compile m (divCheckG (ρ 38) (ρ 38) (ρ 40) (ρ 43) (ρ 42) (ρ 43 + 2)))) := by
    have hr := emitDivCheckAt_spec (m := m) (w := w) 0 0 2 6 4 5 8
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun i => σ (liftRegRS (by decide : 37 ≤ 49) i)) pos hz37
      (by change σ 5 = σ 4 + 1; omega) (by change 1 ≤ σ 4; omega)
      (by change σ 0 + (σ 4 + 1) ≤ m; omega) (by change σ 0 + (σ 4 + 1) ≤ m; omega)
      (by change σ 2 + (σ 4 + 1) ≤ m; omega) (by change σ 8 + divCheckSize (σ 4) ≤ m; rw [h4]; omega)
      (by change σ 6 < m; omega)
      (by unfold Out; change σ 0 + (σ 4 + 1) ≤ σ 8 ∨ σ 8 + divCheckSize (σ 4) ≤ σ 0; rw [h4]; omega)
      (by unfold Out; change σ 0 + (σ 4 + 1) ≤ σ 8 ∨ σ 8 + divCheckSize (σ 4) ≤ σ 0; rw [h4]; omega)
      (by unfold Out; change σ 2 + (σ 4 + 1) ≤ σ 8 ∨ σ 8 + divCheckSize (σ 4) ≤ σ 2; rw [h4]; omega)
      (by change σ 6 < σ 8 ∨ σ 8 + divCheckSize (σ 4) ≤ σ 6; rw [h4]; omega)
    change Runs w (emitDivCheckAt 0 0 2 6 4 5 8) _ pos _ pos
      ((σ 4 + 1) * ((σ 4 + 1) * (5760 * m + 990) + 21900 * m + 7760) + 23500 * m + 12000)
      (encodeQuantumGates (compile m (divCheckG (σ 0) (σ 0) (σ 2) (σ 6) (σ 4) (σ 8)))) at hr
    rw [h0, h2, h4, h6, h8] at hr
    exact runs_liftStmtRS_preserve (by decide : 37 ≤ 49) hr
  have hCCX : Runs w (liftStmtRS (by decide : 25 ≤ 49) (emitCCXLin 7 6 3 5 0 0 0 0 0 0)) σ pos σ pos
      (500 * m + 250)
      (encodeQuantumGates (compile m [AG.ccx (ρ 43 + 1) (ρ 43) (ρ 41)])) := by
    have hr := emitCCXLin_spec (m := m) (w := w) 7 6 3 5
      (by decide) (by decide) (by decide) (by decide) 0 0 0 0 0 0
      (fun i => σ (liftRegRS (by decide : 25 ≤ 49) i)) pos hz25
      (by change σ 7 + 0 * σ 5 + 0 < m; omega) (by change σ 6 + 0 * σ 5 + 0 < m; omega)
      (by change σ 3 + 0 * σ 5 + 0 < m; omega) (by change σ 7 + 0 * σ 5 + 0 ≠ σ 3 + 0 * σ 5 + 0; omega)
      (by change σ 6 + 0 * σ 5 + 0 ≠ σ 3 + 0 * σ 5 + 0; omega)
    change Runs w (emitCCXLin 7 6 3 5 0 0 0 0 0 0) _ pos _ pos _
      (encodeQuantumGates (compile m [AG.ccx (σ 7 + 0 * σ 5 + 0) (σ 6 + 0 * σ 5 + 0) (σ 3 + 0 * σ 5 + 0)])) at hr
    rw [h7, h6, h3] at hr
    simp only [Nat.zero_mul, Nat.add_zero] at hr
    exact runs_liftStmtRS_preserve (by decide : 25 ≤ 49) (runs_mono (by omega) hr)
  unfold emitTryCandStep49 emitTryCandBody49
  dsimp only
  cases rev
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hIZ : Runs w (liftStmtRS (by decide : 25 ≤ 49) (emitIsZeroAt 1 7 5 8)) σ pos σ pos
        ((ρ 42 + 1) * (768 * m + 120) + 1500 * m + 600)
        (encodeQuantumGates (compile m (isZeroG (ρ 39) (ρ 43 + 1) (ρ 42 + 1) (ρ 43 + 2)))) := by
      have hr := emitIsZeroAt_spec (m := m) (w := w) 1 7 5 8
        (by decide) (by decide) (by decide) (by decide)
        (fun i => σ (liftRegRS (by decide : 25 ≤ 49) i)) pos hz25
        (by change 1 ≤ σ 5; omega) (by change σ 1 + σ 5 ≤ m; omega)
        (by change σ 8 + σ 5 ≤ m; omega) (by change σ 7 < m; omega)
        (by change σ 1 + σ 5 ≤ σ 8 ∨ σ 8 + σ 5 ≤ σ 1; omega)
        (by change σ 8 + (σ 5 - 1) ≠ σ 7; omega)
      change Runs w (emitIsZeroAt 1 7 5 8) _ pos _ pos
        (σ 5 * (768 * m + 120) + 1500 * m + 600)
        (encodeQuantumGates (compile m (isZeroG (σ 1) (σ 7) (σ 5) (σ 8)))) at hr
      rw [h1, h7, h5, h8] at hr
      exact runs_liftStmtRS_preserve (by decide : 25 ≤ 49) hr
    have hCC : Runs w (liftStmtRS (by decide : 25 ≤ 49) (emitCCopyAt 3 2 1 5)) σ pos σ pos
        ((ρ 42 + 1) * (288 * m + 36) + 112 * m + 70)
        (encodeQuantumGates (compile m (ccopyG (ρ 41) (ρ 40) (ρ 39) (ρ 42 + 1)))) := by
      have hr := emitCCopyAt_spec (m := m) (w := w) 3 2 1 5
        (by decide) (by decide) (by decide) (by decide)
        (fun i => σ (liftRegRS (by decide : 25 ≤ 49) i)) pos hz25
        (by change σ 3 < m; omega) (by change σ 2 + σ 5 ≤ m; omega) (by change σ 1 + σ 5 ≤ m; omega)
        (by change σ 3 < σ 1 ∨ σ 1 + σ 5 ≤ σ 3; omega) (by change σ 2 ≠ σ 1; omega)
      change Runs w (emitCCopyAt 3 2 1 5) _ pos _ pos
        (σ 5 * (288 * m + 36) + 112 * m + 70)
        (encodeQuantumGates (compile m (ccopyG (σ 3) (σ 2) (σ 1) (σ 5)))) at hr
      rw [h3, h2, h1, h5] at hr
      exact runs_liftStmtRS_preserve (by decide : 25 ≤ 49) hr
    have hbody := runs_seq hDC (runs_seq hIZ (runs_seq hCCX (runs_seq hIZ (runs_seq hDC hCC))))
    have hfull := runs_seq hpre (runs_seq hbody hpost)
    simp only [List.nil_append, List.append_nil] at hfull
    have hgate :
        encodeQuantumGates (compile m (tryCandStepG (ρ 38) (ρ 39) (ρ 40) (ρ 41) (ρ 42) (ρ 43))) =
        encodeQuantumGates (compile m (divCheckG (ρ 38) (ρ 38) (ρ 40) (ρ 43) (ρ 42) (ρ 43 + 2))) ++
        (encodeQuantumGates (compile m (isZeroG (ρ 39) (ρ 43 + 1) (ρ 42 + 1) (ρ 43 + 2))) ++
        (encodeQuantumGates (compile m [AG.ccx (ρ 43 + 1) (ρ 43) (ρ 41)]) ++
        (encodeQuantumGates (compile m (isZeroG (ρ 39) (ρ 43 + 1) (ρ 42 + 1) (ρ 43 + 2))) ++
        (encodeQuantumGates (compile m (divCheckG (ρ 38) (ρ 38) (ρ 40) (ρ 43) (ρ 42) (ρ 43 + 2))) ++
         encodeQuantumGates (compile m (ccopyG (ρ 41) (ρ 40) (ρ 39) (ρ 42 + 1))))))) := by
      unfold tryCandStepG
      simp only [enc_app, List.append_assoc]
    rw [hgate]
    refine runs_mono ?_ hfull
    clear hpre hpost hbody hfull hDC hIZ hCC hCCX hgate
    unfold tryCandCost
    set W := ρ 42 + 1
    have h1 : W * (W * (5760 * m + 990) + 21900 * m + 7760) +
              W * (W * (5760 * m + 990) + 21900 * m + 7760) +
              W * (768 * m + 120) + W * (768 * m + 120) + W * (288 * m + 36) ≤
              W * (W * (11600 * m + 2000) + 46000 * m + 16000) := by
      rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add]
      refine Nat.mul_le_mul_left W ?_
      have hsq : W * (5760 * m + 990) + W * (5760 * m + 990) ≤ W * (11600 * m + 2000) := by
        rw [← Nat.mul_add]; exact Nat.mul_le_mul_left W (by omega)
      omega
    omega
  · simp only [↓reduceIte]
    have hIZ : Runs w (liftStmtRS (by decide : 25 ≤ 49) (emitIsZeroRevAt 1 7 5 8)) σ pos σ pos
        ((ρ 42 + 1) * (768 * m + 150) + 1500 * m + 650)
        (encodeQuantumGates (compile m (isZeroG (ρ 39) (ρ 43 + 1) (ρ 42 + 1) (ρ 43 + 2)).reverse)) := by
      have hr := emitIsZeroRevAt_spec (m := m) (w := w) 1 7 5 8
        (by decide) (by decide) (by decide) (by decide)
        (fun i => σ (liftRegRS (by decide : 25 ≤ 49) i)) pos hz25
        (by change 1 ≤ σ 5; omega) (by change σ 1 + σ 5 ≤ m; omega)
        (by change σ 8 + σ 5 ≤ m; omega) (by change σ 7 < m; omega)
        (by change σ 1 + σ 5 ≤ σ 8 ∨ σ 8 + σ 5 ≤ σ 1; omega)
        (by change σ 8 + (σ 5 - 1) ≠ σ 7; omega)
      change Runs w (emitIsZeroRevAt 1 7 5 8) _ pos _ pos
        (σ 5 * (768 * m + 150) + 1500 * m + 650)
        (encodeQuantumGates (compile m (isZeroG (σ 1) (σ 7) (σ 5) (σ 8)).reverse)) at hr
      rw [h1, h7, h5, h8] at hr
      exact runs_liftStmtRS_preserve (by decide : 25 ≤ 49) hr
    have hCC : Runs w (liftStmtRS (by decide : 25 ≤ 49) (emitCCopyRevAt 3 2 1 5)) σ pos σ pos
        ((ρ 42 + 1) * (288 * m + 50) + 144 * m + 90)
        (encodeQuantumGates (compile m (ccopyG (ρ 41) (ρ 40) (ρ 39) (ρ 42 + 1)).reverse)) := by
      have hr := emitCCopyRevAt_spec (m := m) (w := w) 3 2 1 5
        (by decide) (by decide) (by decide) (by decide)
        (fun i => σ (liftRegRS (by decide : 25 ≤ 49) i)) pos hz25
        (by change σ 3 < m; omega) (by change σ 2 + σ 5 ≤ m; omega) (by change σ 1 + σ 5 ≤ m; omega)
        (by change σ 3 < σ 1 ∨ σ 1 + σ 5 ≤ σ 3; omega) (by change σ 2 ≠ σ 1; omega)
      change Runs w (emitCCopyRevAt 3 2 1 5) _ pos _ pos
        (σ 5 * (288 * m + 50) + 144 * m + 90)
        (encodeQuantumGates (compile m (ccopyG (σ 3) (σ 2) (σ 1) (σ 5)).reverse)) at hr
      rw [h3, h2, h1, h5] at hr
      exact runs_liftStmtRS_preserve (by decide : 25 ≤ 49) hr
    have hbody := runs_seq hCC (runs_seq hDC (runs_seq hIZ (runs_seq hCCX (runs_seq hIZ hDC))))
    have hfull := runs_seq hpre (runs_seq hbody hpost)
    simp only [List.nil_append, List.append_nil] at hfull
    have hgate :
        encodeQuantumGates (compile m (tryCandStepG (ρ 38) (ρ 39) (ρ 40) (ρ 41) (ρ 42) (ρ 43)).reverse) =
        encodeQuantumGates (compile m (ccopyG (ρ 41) (ρ 40) (ρ 39) (ρ 42 + 1)).reverse) ++
        (encodeQuantumGates (compile m (divCheckG (ρ 38) (ρ 38) (ρ 40) (ρ 43) (ρ 42) (ρ 43 + 2))) ++
        (encodeQuantumGates (compile m (isZeroG (ρ 39) (ρ 43 + 1) (ρ 42 + 1) (ρ 43 + 2)).reverse) ++
        (encodeQuantumGates (compile m [AG.ccx (ρ 43 + 1) (ρ 43) (ρ 41)]) ++
        (encodeQuantumGates (compile m (isZeroG (ρ 39) (ρ 43 + 1) (ρ 42 + 1) (ρ 43 + 2)).reverse) ++
         encodeQuantumGates (compile m (divCheckG (ρ 38) (ρ 38) (ρ 40) (ρ 43) (ρ 42) (ρ 43 + 2))))))) := by
      unfold tryCandStepG
      simp only [List.reverse_append, List.reverse_singleton, divCheckG_reverse,
        enc_app, List.append_assoc]
    rw [hgate]
    refine runs_mono ?_ hfull
    clear hpre hpost hbody hfull hDC hIZ hCC hCCX hgate
    unfold tryCandCost
    set W := ρ 42 + 1
    have h1 : W * (W * (5760 * m + 990) + 21900 * m + 7760) +
              W * (W * (5760 * m + 990) + 21900 * m + 7760) +
              W * (768 * m + 150) + W * (768 * m + 150) + W * (288 * m + 50) ≤
              W * (W * (11600 * m + 2000) + 46000 * m + 16000) := by
      rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add]
      refine Nat.mul_le_mul_left W ?_
      have hsq : W * (5760 * m + 990) + W * (5760 * m + 990) ≤ W * (11600 * m + 2000) := by
        rw [← Nat.mul_add]; exact Nat.mul_le_mul_left W (by omega)
      omega
    omega

/-! ## 4. `shorHalfGcdCleanG` (fwd & rev) on `Stmt 49` -/

private def loadShgFrame49 : Stmt 49 :=
  .seq (addCopies 38 0 48 1)
  (.seq (addCopies 39 1 48 1)
  (.seq (addCopies 40 2 48 1)
  (.seq (.inc 2)
  (.seq (addCopies 41 3 48 1)
  (.seq (addCopies 42 4 48 1)
  (.seq (addCopies 42 5 48 1)
  (.seq (.inc 5)
  (.seq (addCopies 43 6 48 1)
  (.seq (addCopies 43 7 48 1)
  (.seq (addCopies 5 7 48 1)
  (.seq (addCopies 43 8 48 1)
        (addCopies 5 8 48 2))))))))))))

private def shgFrameRegs (ρ : Regs 49) : Regs 49 :=
  setR (setR (setR (setR (setR (setR (setR (setR (setR ρ
    0 (ρ 38)) 1 (ρ 39)) 2 (ρ 40 + 1)) 3 (ρ 41)) 4 (ρ 42)) 5 (ρ 42 + 1))
    6 (ρ 43)) 7 (ρ 43 + (ρ 42 + 1))) 8 (ρ 43 + 2 * (ρ 42 + 1))

private theorem shgFrameRegs_ge9 (ρ : Regs 49) (i : Fin 50) (hi : 9 ≤ i.val) :
    shgFrameRegs ρ i = ρ i := by
  unfold shgFrameRegs
  rw [setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 8 by omega)),
      setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 7 by omega)),
      setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 6 by omega)),
      setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 5 by omega)),
      setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 4 by omega)),
      setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 3 by omega)),
      setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 2 by omega)),
      setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 1 by omega)),
      setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 0 by omega))]

private theorem loadShgFrame49_spec {m : Nat} {w : List OutSym} (ρ : Regs 49) (pos : Nat)
    (hz : TopZero49_6 ρ)
    (h38 : ρ 38 ≤ m) (h39 : ρ 39 ≤ m) (h40 : ρ 40 ≤ m) (h41 : ρ 41 ≤ m)
    (h42 : ρ 42 + 1 ≤ m) (h43 : ρ 43 ≤ m) :
    Runs w loadShgFrame49 ρ pos (shgFrameRegs ρ) pos (220 * m + 160) [] := by
  have hz48 : ρ 48 = 0 := hz 48 (Or.inr (by decide))
  have s0 := addCopies_spec (w := w) (38 : Fin 50) 0 48 (by decide) (by decide) (by decide) 1 ρ pos hz48
  set ρ0 := setR ρ 0 (ρ 0 + 1 * ρ 38)
  have s1 := addCopies_spec (w := w) (39 : Fin 50) 1 48 (by decide) (by decide) (by decide) 1 ρ0 pos (by simp [ρ0, setR_other, hz48])
  set ρ1 := setR ρ0 1 (ρ0 1 + 1 * ρ0 39)
  have s2 := addCopies_spec (w := w) (40 : Fin 50) 2 48 (by decide) (by decide) (by decide) 1 ρ1 pos (by simp [ρ1, ρ0, setR_other, hz48])
  set ρ2 := setR ρ1 2 (ρ1 2 + 1 * ρ1 40)
  have s3 := runs_inc (w := w) (2 : Fin 50) ρ2 pos
  set ρ3 := setR ρ2 2 (ρ2 2 + 1)
  have s4 := addCopies_spec (w := w) (41 : Fin 50) 3 48 (by decide) (by decide) (by decide) 1 ρ3 pos (by simp [ρ3, ρ2, ρ1, ρ0, setR_other, hz48])
  set ρ4 := setR ρ3 3 (ρ3 3 + 1 * ρ3 41)
  have s5 := addCopies_spec (w := w) (42 : Fin 50) 4 48 (by decide) (by decide) (by decide) 1 ρ4 pos (by simp [ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz48])
  set ρ5 := setR ρ4 4 (ρ4 4 + 1 * ρ4 42)
  have s6 := addCopies_spec (w := w) (42 : Fin 50) 5 48 (by decide) (by decide) (by decide) 1 ρ5 pos (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz48])
  set ρ6 := setR ρ5 5 (ρ5 5 + 1 * ρ5 42)
  have s7 := runs_inc (w := w) (5 : Fin 50) ρ6 pos
  set ρ7 := setR ρ6 5 (ρ6 5 + 1)
  have h7_5 : ρ7 5 = ρ 42 + 1 := by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_same, setR_other, hz 5 (Or.inl (by decide))]
  have s8 := addCopies_spec (w := w) (43 : Fin 50) 6 48 (by decide) (by decide) (by decide) 1 ρ7 pos (by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz48])
  set ρ8 := setR ρ7 6 (ρ7 6 + 1 * ρ7 43)
  have s9 := addCopies_spec (w := w) (43 : Fin 50) 7 48 (by decide) (by decide) (by decide) 1 ρ8 pos (by simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz48])
  set ρ9 := setR ρ8 7 (ρ8 7 + 1 * ρ8 43)
  have s10 := addCopies_spec (w := w) (5 : Fin 50) 7 48 (by decide) (by decide) (by decide) 1 ρ9 pos (by simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz48])
  set ρ10 := setR ρ9 7 (ρ9 7 + 1 * ρ9 5)
  have s11 := addCopies_spec (w := w) (43 : Fin 50) 8 48 (by decide) (by decide) (by decide) 1 ρ10 pos (by simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz48])
  set ρ11 := setR ρ10 8 (ρ10 8 + 1 * ρ10 43)
  have s12 := addCopies_spec (w := w) (5 : Fin 50) 8 48 (by decide) (by decide) (by decide) 2 ρ11 pos (by simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz48])
  set ρ12 := setR ρ11 8 (ρ11 8 + 2 * ρ11 5)
  have hseq := runs_seq s0 (runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5
    (runs_seq s6 (runs_seq s7 (runs_seq s8 (runs_seq s9 (runs_seq s10 (runs_seq s11 s12)))))))))))
  simp only [List.nil_append] at hseq
  have h9_5 : ρ9 5 = ρ 42 + 1 := by simp [ρ9, ρ8, setR_other, h7_5]
  have h11_5 : ρ11 5 = ρ 42 + 1 := by simp [ρ11, ρ10, setR_other, h9_5]
  have hEq : ρ12 = shgFrameRegs ρ := by
    funext i; unfold shgFrameRegs
    rcases i with ⟨v, hv⟩
    have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8 ∨ 9 ≤ v := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hge
    · change ρ12 0 = _; simp [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 0 (Or.inl (by decide))]
    · change ρ12 1 = _; simp [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 1 (Or.inl (by decide))]
    · change ρ12 2 = _; simp [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 2 (Or.inl (by decide))]
    · change ρ12 3 = _; simp [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 3 (Or.inl (by decide))]
    · change ρ12 4 = _; simp [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 4 (Or.inl (by decide))]
    · change ρ12 5 = _; simp [ρ12, ρ11, ρ10, ρ9, ρ8, setR_other, setR_same, h7_5]
    · change ρ12 6 = _; simp [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 6 (Or.inl (by decide))]
    · change ρ12 7 = _; simp [ρ12, ρ11, ρ10, setR_other, setR_same, h9_5]; simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 7 (Or.inl (by decide))]
    · change ρ12 8 = _; simp [ρ12, setR_same, h11_5]; simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 8 (Or.inl (by decide))]
    · have h0 : (⟨v, hv⟩ : Fin 50) ≠ 0 := Fin.ne_of_val_ne (show v ≠ 0 by omega)
      have h1 : (⟨v, hv⟩ : Fin 50) ≠ 1 := Fin.ne_of_val_ne (show v ≠ 1 by omega)
      have h2 : (⟨v, hv⟩ : Fin 50) ≠ 2 := Fin.ne_of_val_ne (show v ≠ 2 by omega)
      have h3 : (⟨v, hv⟩ : Fin 50) ≠ 3 := Fin.ne_of_val_ne (show v ≠ 3 by omega)
      have h4 : (⟨v, hv⟩ : Fin 50) ≠ 4 := Fin.ne_of_val_ne (show v ≠ 4 by omega)
      have h5 : (⟨v, hv⟩ : Fin 50) ≠ 5 := Fin.ne_of_val_ne (show v ≠ 5 by omega)
      have h6 : (⟨v, hv⟩ : Fin 50) ≠ 6 := Fin.ne_of_val_ne (show v ≠ 6 by omega)
      have h7 : (⟨v, hv⟩ : Fin 50) ≠ 7 := Fin.ne_of_val_ne (show v ≠ 7 by omega)
      have h8 : (⟨v, hv⟩ : Fin 50) ≠ 8 := Fin.ne_of_val_ne (show v ≠ 8 by omega)
      simp [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0,
        setR_other _ _ h0, setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3,
        setR_other _ _ h4, setR_other _ _ h5, setR_other _ _ h6, setR_other _ _ h7, setR_other _ _ h8]
  rw [hEq] at hseq
  have r0 : ρ0 39 = ρ 39 := by simp [ρ0, setR_other]
  have r1 : ρ1 40 = ρ 40 := by simp [ρ1, ρ0, setR_other]
  have r3 : ρ3 41 = ρ 41 := by simp [ρ3, ρ2, ρ1, ρ0, setR_other]
  have r4 : ρ4 42 = ρ 42 := by simp [ρ4, ρ3, ρ2, ρ1, ρ0, setR_other]
  have r5 : ρ5 42 = ρ 42 := by simp [ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other]
  have r7 : ρ7 43 = ρ 43 := by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other]
  have r8 : ρ8 43 = ρ 43 := by simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other]
  have r10 : ρ10 43 = ρ 43 := by simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other]
  rw [r0, r1, r3, r4, r5, r7, r8, h9_5, r10, h11_5] at hseq
  exact runs_mono (by omega) hseq

private theorem zeroShgFrame49_spec {m : Nat} {w : List OutSym} (ρ : Regs 49) (pos : Nat)
    (hz : TopZero49_6 ρ)
    (h38 : ρ 38 ≤ m) (h39 : ρ 39 ≤ m) (h40 : ρ 40 + 1 ≤ m) (h41 : ρ 41 ≤ m)
    (_h42 : ρ 42 + 1 ≤ m) (h43 : ρ 43 + 2 * (ρ 42 + 1) ≤ m) :
    Runs w zeroTryFrame49 (shgFrameRegs ρ) pos ρ pos (60 * m + 30) [] := by
  set σ0 := shgFrameRegs ρ
  have s0 := zeroReg_spec (w := w) (0 : Fin 50) (ρ 38) σ0 pos (by simp [σ0, shgFrameRegs, setR_other, setR_same])
  set σ1 := setR σ0 0 0
  have s1 := zeroReg_spec (w := w) (1 : Fin 50) (ρ 39) σ1 pos (by simp [σ1, σ0, shgFrameRegs, setR_other, setR_same])
  set σ2 := setR σ1 1 0
  have s2 := zeroReg_spec (w := w) (2 : Fin 50) (ρ 40 + 1) σ2 pos (by simp [σ2, σ1, σ0, shgFrameRegs, setR_other, setR_same])
  set σ3 := setR σ2 2 0
  have s3 := zeroReg_spec (w := w) (3 : Fin 50) (ρ 41) σ3 pos (by simp [σ3, σ2, σ1, σ0, shgFrameRegs, setR_other, setR_same])
  set σ4 := setR σ3 3 0
  have s4 := zeroReg_spec (w := w) (4 : Fin 50) (ρ 42) σ4 pos (by simp [σ4, σ3, σ2, σ1, σ0, shgFrameRegs, setR_other, setR_same])
  set σ5 := setR σ4 4 0
  have s5 := zeroReg_spec (w := w) (5 : Fin 50) (ρ 42 + 1) σ5 pos (by simp [σ5, σ4, σ3, σ2, σ1, σ0, shgFrameRegs, setR_other, setR_same])
  set σ6 := setR σ5 5 0
  have s6 := zeroReg_spec (w := w) (6 : Fin 50) (ρ 43) σ6 pos (by simp [σ6, σ5, σ4, σ3, σ2, σ1, σ0, shgFrameRegs, setR_other, setR_same])
  set σ7 := setR σ6 6 0
  have s7 := zeroReg_spec (w := w) (7 : Fin 50) (ρ 43 + (ρ 42 + 1)) σ7 pos (by simp [σ7, σ6, σ5, σ4, σ3, σ2, σ1, σ0, shgFrameRegs, setR_other, setR_same])
  set σ8 := setR σ7 7 0
  have s8 := zeroReg_spec (w := w) (8 : Fin 50) (ρ 43 + 2 * (ρ 42 + 1)) σ8 pos (by simp [σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, σ0, shgFrameRegs, setR_other, setR_same])
  set σ9 := setR σ8 8 0
  have hseq := runs_seq s0 (runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6 (runs_seq s7 s8)))))))
  simp only [List.nil_append] at hseq
  have hEq : σ9 = ρ := by
    funext i; rcases i with ⟨v, hv⟩
    have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8 ∨ 9 ≤ v := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hge
    · change σ9 0 = ρ 0; simp [σ9, σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, setR_other, setR_same, hz 0 (Or.inl (by decide))]
    · change σ9 1 = ρ 1; simp [σ9, σ8, σ7, σ6, σ5, σ4, σ3, σ2, setR_other, setR_same, hz 1 (Or.inl (by decide))]
    · change σ9 2 = ρ 2; simp [σ9, σ8, σ7, σ6, σ5, σ4, σ3, setR_other, setR_same, hz 2 (Or.inl (by decide))]
    · change σ9 3 = ρ 3; simp [σ9, σ8, σ7, σ6, σ5, σ4, setR_other, setR_same, hz 3 (Or.inl (by decide))]
    · change σ9 4 = ρ 4; simp [σ9, σ8, σ7, σ6, σ5, setR_other, setR_same, hz 4 (Or.inl (by decide))]
    · change σ9 5 = ρ 5; simp [σ9, σ8, σ7, σ6, setR_other, setR_same, hz 5 (Or.inl (by decide))]
    · change σ9 6 = ρ 6; simp [σ9, σ8, σ7, setR_other, setR_same, hz 6 (Or.inl (by decide))]
    · change σ9 7 = ρ 7; simp [σ9, σ8, setR_other, setR_same, hz 7 (Or.inl (by decide))]
    · change σ9 8 = ρ 8; simp [σ9, setR_same, hz 8 (Or.inl (by decide))]
    · have h0 : (⟨v, hv⟩ : Fin 50) ≠ 0 := Fin.ne_of_val_ne (show v ≠ 0 by omega)
      have h1 : (⟨v, hv⟩ : Fin 50) ≠ 1 := Fin.ne_of_val_ne (show v ≠ 1 by omega)
      have h2 : (⟨v, hv⟩ : Fin 50) ≠ 2 := Fin.ne_of_val_ne (show v ≠ 2 by omega)
      have h3 : (⟨v, hv⟩ : Fin 50) ≠ 3 := Fin.ne_of_val_ne (show v ≠ 3 by omega)
      have h4 : (⟨v, hv⟩ : Fin 50) ≠ 4 := Fin.ne_of_val_ne (show v ≠ 4 by omega)
      have h5 : (⟨v, hv⟩ : Fin 50) ≠ 5 := Fin.ne_of_val_ne (show v ≠ 5 by omega)
      have h6 : (⟨v, hv⟩ : Fin 50) ≠ 6 := Fin.ne_of_val_ne (show v ≠ 6 by omega)
      have h7 : (⟨v, hv⟩ : Fin 50) ≠ 7 := Fin.ne_of_val_ne (show v ≠ 7 by omega)
      have h8 : (⟨v, hv⟩ : Fin 50) ≠ 8 := Fin.ne_of_val_ne (show v ≠ 8 by omega)
      simp [σ9, σ8, σ7, σ6, σ5, σ4, σ3, σ2, σ1, σ0, shgFrameRegs,
        setR_other _ _ h0, setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3,
        setR_other _ _ h4, setR_other _ _ h5, setR_other _ _ h6, setR_other _ _ h7, setR_other _ _ h8]
  rw [hEq] at hseq
  exact runs_mono (by omega) hseq

private def emitShorHalfGcdBody49 (rev : Bool) : Stmt 49 :=
  let l37 := liftStmtRS (by decide : 37 ≤ 49)
  let l25 := liftStmtRS (by decide : 25 ≤ 49)
  let mp := if rev then l37 (emitModPowCleanRevAt 1 2 0 6 5 4 8) else l37 (emitModPowCleanAt 1 2 0 6 5 4 8)
  let dc := if rev then l25 (emitDec1CleanRevAt 6 7 5 8) else l25 (emitDec1CleanAt 6 7 5 8)
  let gc := if rev then l37 (emitGcdCleanRevAt 7 0 3 4 5 8) else l37 (emitGcdCleanAt 7 0 3 4 5 8)
  .seq mp (.seq dc (.seq gc (.seq dc mp)))

/-- State-preserving emitter for `shorHalfGcdCleanG` (fwd & rev) on `Stmt 49` (args in `38..43`). -/
def emitShorHalfGcd49 (rev : Bool) : Stmt 49 :=
  .seq loadShgFrame49 (.seq (emitShorHalfGcdBody49 rev) zeroTryFrame49)

def shorHalfGcdCost (ww m : Nat) : Nat :=
  (ww + 1) * ((ww + 1) * ((ww + 1) * (124000 * m + 22000) + 132000 * m + 71000) +
    82000 * m + 46000) + 22000 * m + 12000


private theorem shg_top_le {z0 z1 z2 z3 z4 z5 b0 b0' b1 b2 b3 c : Nat}
    (h0 : z0 ≤ z1) (h1 : z1 + z1 + z2 + z3 + z3 + z4 + z4 ≤ z5)
    (h2 : b0 + (b1 + (b2 + (b3 + (b2 + b1))) + b0') ≤ c) :
    b0 + ((z0 + z3 + b1 + (z4 + b2 + (z2 + b3 + (z4 + b2 + (z0 + z3 + b1))))) + b0') ≤ z5 + c := by
  omega

private theorem shg_mid_le {y1 y2 y3 d1 d2 d3 d4 c : Nat}
    (h1 : y1 + y1 + y2 ≤ y3) (h2 : d1 + d1 + d2 + d3 + d3 + d4 + d4 ≤ c) :
    (y1 + d1) + (y1 + d1) + (y2 + d2) + d3 + d3 + d4 + d4 ≤ y3 + c := by
  omega

private theorem shg_cost_arith (ww m : Nat) :
    let W := ww + 1
    (220 * m + 160) +
    (((ww * (W * (W * (37248 * m + 6332) + 33352 * m + 18772) + 3950 * m + 2350) +
       W * (876 * m + 307) + 1320 * m + 800) +
     ((W * (6720 * m + 1220) + 7300 * m + 3700) +
     ((W * (W * (W * (48768 * m + 8412) + 64400 * m + 32600) + 57800 * m + 37000) + 3400 * m + 2100) +
     ((W * (6720 * m + 1220) + 7300 * m + 3700) +
      (ww * (W * (W * (37248 * m + 6332) + 33352 * m + 18772) + 3950 * m + 2350) +
       W * (876 * m + 307) + 1320 * m + 800))))) +
     (60 * m + 30)) ≤
    shorHalfGcdCost ww m := by
  intro W
  unfold shorHalfGcdCost
  dsimp only [W]
  set u := ww + 1
  have hmp_le : ww * (u * (u * (37248 * m + 6332) + 33352 * m + 18772) + 3950 * m + 2350) ≤
      u * (u * (u * (37248 * m + 6332) + 33352 * m + 18772) + 3950 * m + 2350) :=
    Nat.mul_le_mul_right _ (by omega)
  have hinner :
      (u * (37248 * m + 6332) + (33352 * m + 18772)) +
      (u * (37248 * m + 6332) + (33352 * m + 18772)) +
      (u * (48768 * m + 8412) + (64400 * m + 32600)) ≤
      u * (124000 * m + 22000) + (132000 * m + 71000) := by
    have h1 : u * (37248 * m + 6332) + u * (37248 * m + 6332) + u * (48768 * m + 8412) ≤
        u * (124000 * m + 22000) := by
      rw [← Nat.mul_add, ← Nat.mul_add]
      exact Nat.mul_le_mul_left u (by omega)
    have h2 : (33352 * m + 18772) + (33352 * m + 18772) + (64400 * m + 32600) ≤
        132000 * m + 71000 := by omega
    exact add3_le h1 h2
  have hinner' :
      (u * (37248 * m + 6332) + 33352 * m + 18772) +
      (u * (37248 * m + 6332) + 33352 * m + 18772) +
      (u * (48768 * m + 8412) + 64400 * m + 32600) ≤
      u * (124000 * m + 22000) + 132000 * m + 71000 := by
    simpa only [Nat.add_assoc] using hinner
  have hmid :
      (u * (u * (37248 * m + 6332) + 33352 * m + 18772) + (3950 * m + 2350)) +
      (u * (u * (37248 * m + 6332) + 33352 * m + 18772) + (3950 * m + 2350)) +
      (u * (u * (48768 * m + 8412) + 64400 * m + 32600) + (57800 * m + 37000)) +
      (876 * m + 307) + (876 * m + 307) + (6720 * m + 1220) + (6720 * m + 1220) ≤
      u * (u * (124000 * m + 22000) + 132000 * m + 71000) + (82000 * m + 46000) := by
    have h1 :
        u * (u * (37248 * m + 6332) + 33352 * m + 18772) +
        u * (u * (37248 * m + 6332) + 33352 * m + 18772) +
        u * (u * (48768 * m + 8412) + 64400 * m + 32600) ≤
        u * (u * (124000 * m + 22000) + 132000 * m + 71000) := by
      rw [← Nat.mul_add, ← Nat.mul_add]
      exact Nat.mul_le_mul_left u hinner'
    have h2 : (3950 * m + 2350) + (3950 * m + 2350) + (57800 * m + 37000) +
        (876 * m + 307) + (876 * m + 307) + (6720 * m + 1220) + (6720 * m + 1220) ≤
        82000 * m + 46000 := by clear hinner hinner' hmp_le h1; omega
    exact shg_mid_le h1 h2
  have hmid' :
      (u * (u * (37248 * m + 6332) + 33352 * m + 18772) + 3950 * m + 2350) +
      (u * (u * (37248 * m + 6332) + 33352 * m + 18772) + 3950 * m + 2350) +
      (u * (u * (48768 * m + 8412) + 64400 * m + 32600) + 57800 * m + 37000) +
      (876 * m + 307) + (876 * m + 307) + (6720 * m + 1220) + (6720 * m + 1220) ≤
      u * (u * (124000 * m + 22000) + 132000 * m + 71000) + 82000 * m + 46000 := by
    simpa only [Nat.add_assoc] using hmid
  have htop :
      u * (u * (u * (37248 * m + 6332) + 33352 * m + 18772) + 3950 * m + 2350) +
      u * (u * (u * (37248 * m + 6332) + 33352 * m + 18772) + 3950 * m + 2350) +
      u * (u * (u * (48768 * m + 8412) + 64400 * m + 32600) + 57800 * m + 37000) +
      u * (876 * m + 307) + u * (876 * m + 307) + u * (6720 * m + 1220) + u * (6720 * m + 1220) ≤
      u * (u * (u * (124000 * m + 22000) + 132000 * m + 71000) + 82000 * m + 46000) := by
    rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add]
    exact Nat.mul_le_mul_left u hmid'
  have hconst :
      (220 * m + 160) + ((1320 * m + 800) + ((7300 * m + 3700) + ((3400 * m + 2100) +
        ((7300 * m + 3700) + (1320 * m + 800)))) + (60 * m + 30)) ≤
      22000 * m + 12000 := by clear hinner hinner' hmid hmid' htop hmp_le; omega
  have hfin := shg_top_le hmp_le htop hconst
  simpa only [Nat.add_assoc] using hfin

theorem emitShorHalfGcd49_spec {m : Nat} {w : List OutSym} (rev : Bool)
    (ρ : Regs 49) (pos : Nat) (hz : TopZero49_6 ρ)
    (hMm : ρ 38 + (ρ 42 + 1) ≤ m) (hAm : ρ 39 + (ρ 42 + 1) ≤ m)
    (hRm : ρ 40 + (ρ 42 + 1) ≤ m) (hGm : ρ 41 + (ρ 42 + 1) ≤ m)
    (hPm : ρ 43 + shorHalfGcdSize (ρ 42) ≤ m)
    (hMP : Out (ρ 38) (ρ 42 + 1) (ρ 43) (shorHalfGcdSize (ρ 42)))
    (hAP : Out (ρ 39) (ρ 42 + 1) (ρ 43) (shorHalfGcdSize (ρ 42)))
    (hRP : Out (ρ 40) (ρ 42 + 1) (ρ 43) (shorHalfGcdSize (ρ 42)))
    (hGP : Out (ρ 41) (ρ 42 + 1) (ρ 43) (shorHalfGcdSize (ρ 42))) :
    Runs w (emitShorHalfGcd49 rev) ρ pos ρ pos (shorHalfGcdCost (ρ 42) m)
      (encodeQuantumGates (compile m
        (if rev then (shorHalfGcdCleanG (ρ 38) (ρ 39) (ρ 40) (ρ 41) (ρ 42) (ρ 43)).reverse
         else shorHalfGcdCleanG (ρ 38) (ρ 39) (ρ 40) (ρ 41) (ρ 42) (ρ 43)))) := by
  have hss : shorHalfGcdSize (ρ 42) = 2 * (ρ 42 + 1) + (mpSize (ρ 42) (ρ 42) + dec1Size (ρ 42) + gcdSize (ρ 42)) := rfl
  unfold Out at hMP hAP hRP hGP
  have hpre := loadShgFrame49_spec (m := m) (w := w) ρ pos hz
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hpost := zeroShgFrame49_spec (m := m) (w := w) ρ pos hz
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  set σ := shgFrameRegs ρ
  have h0 : σ 0 = ρ 38 := by simp [σ, shgFrameRegs, setR_other, setR_same]
  have h1 : σ 1 = ρ 39 := by simp [σ, shgFrameRegs, setR_other, setR_same]
  have h2 : σ 2 = ρ 40 + 1 := by simp [σ, shgFrameRegs, setR_other, setR_same]
  have h3 : σ 3 = ρ 41 := by simp [σ, shgFrameRegs, setR_other, setR_same]
  have h4 : σ 4 = ρ 42 := by simp [σ, shgFrameRegs, setR_other, setR_same]
  have h5 : σ 5 = ρ 42 + 1 := by simp [σ, shgFrameRegs, setR_other, setR_same]
  have h6 : σ 6 = ρ 43 := by simp [σ, shgFrameRegs, setR_other, setR_same]
  have h7 : σ 7 = ρ 43 + (ρ 42 + 1) := by simp [σ, shgFrameRegs, setR_other, setR_same]
  have h8 : σ 8 = ρ 43 + 2 * (ρ 42 + 1) := by simp [σ, shgFrameRegs, setR_same]
  have hz37_11 : ZeroFrom 11 (fun i : Fin 38 => σ (liftRegRS (by decide : 37 ≤ 49) i)) := fun i hi => by
    dsimp only [σ]; rw [shgFrameRegs_ge9 _ _ (by dsimp [liftRegRS]; omega)]
    exact hz (liftRegRS (by decide : 37 ≤ 49) i) (Or.inl (by dsimp [liftRegRS]; omega))
  have hz37_12 : ZeroFrom 12 (fun i : Fin 38 => σ (liftRegRS (by decide : 37 ≤ 49) i)) := fun i hi =>
    hz37_11 i (by omega)
  have hz25_13 : ZeroFrom 13 (fun i : Fin 26 => σ (liftRegRS (by decide : 25 ≤ 49) i)) := fun i hi => by
    dsimp only [σ]; rw [shgFrameRegs_ge9 _ _ (by dsimp [liftRegRS]; omega)]
    exact hz (liftRegRS (by decide : 25 ≤ 49) i) (Or.inl (by dsimp [liftRegRS]; omega))
  have hMP_run : Runs w
      (if rev then liftStmtRS (by decide : 37 ≤ 49) (emitModPowCleanRevAt 1 2 0 6 5 4 8)
       else liftStmtRS (by decide : 37 ≤ 49) (emitModPowCleanAt 1 2 0 6 5 4 8))
      σ pos σ pos
      (ρ 42 * ((ρ 42 + 1) * ((ρ 42 + 1) * (37248 * m + 6332) + 33352 * m + 18772) + 3950 * m + 2350) +
        (ρ 42 + 1) * (876 * m + 307) + 1320 * m + 800)
      (encodeQuantumGates (compile m
        (if rev then (modPowCleanG (ρ 39) (ρ 40 + 1) (ρ 38) (ρ 43) (ρ 42) (ρ 42) (ρ 43 + 2 * (ρ 42 + 1))).reverse
         else modPowCleanG (ρ 39) (ρ 40 + 1) (ρ 38) (ρ 43) (ρ 42) (ρ 42) (ρ 43 + 2 * (ρ 42 + 1))))) := by
    cases rev
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hr := emitModPowCleanAt_spec (m := m) (w := w) 1 2 0 6 5 4 8
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (ρ 42) (fun i => σ (liftRegRS (by decide : 37 ≤ 49) i)) pos hz37_11
        (by change σ 5 = ρ 42 + 1; exact h5)
        (by change σ 1 + (ρ 42 + 1) ≤ m; omega) (by change σ 2 + σ 4 ≤ m; omega)
        (by change σ 0 + (ρ 42 + 1) ≤ m; omega) (by change σ 6 + (ρ 42 + 1) ≤ m; omega)
        (by change σ 8 + mpSize (ρ 42) (σ 4) ≤ m; rw [h8, h4]; omega) (by change σ 4 ≤ m; omega)
        (by unfold Out; change σ 1 + (ρ 42 + 1) ≤ σ 8 ∨ σ 8 + mpSize (ρ 42) (σ 4) ≤ σ 1; rw [h1, h8, h4]; omega)
        (by unfold Out; change σ 2 + σ 4 ≤ σ 8 ∨ σ 8 + mpSize (ρ 42) (σ 4) ≤ σ 2; rw [h2, h8, h4]; omega)
        (by unfold Out; change σ 0 + (ρ 42 + 1) ≤ σ 8 ∨ σ 8 + mpSize (ρ 42) (σ 4) ≤ σ 0; rw [h0, h8, h4]; omega)
        (by unfold Out; change σ 6 + (ρ 42 + 1) ≤ σ 8 ∨ σ 8 + mpSize (ρ 42) (σ 4) ≤ σ 6; rw [h6, h8, h4]; omega)
      change Runs w (emitModPowCleanAt 1 2 0 6 5 4 8) _ pos _ pos
        (σ 4 * ((ρ 42 + 1) * ((ρ 42 + 1) * (37248 * m + 6332) + 33352 * m + 18772) + 3950 * m + 2350) +
          (ρ 42 + 1) * (876 * m + 307) + 1320 * m + 800)
        (encodeQuantumGates (compile m (modPowCleanG (σ 1) (σ 2) (σ 0) (σ 6) (ρ 42) (σ 4) (σ 8)))) at hr
      rw [h1, h2, h0, h6, h4, h8] at hr
      exact runs_liftStmtRS_preserve (by decide : 37 ≤ 49) hr
    · simp only [↓reduceIte]
      have hr := emitModPowCleanRevAt_spec (m := m) (w := w) 1 2 0 6 5 4 8
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (ρ 42) (fun i => σ (liftRegRS (by decide : 37 ≤ 49) i)) pos hz37_11
        (by change σ 5 = ρ 42 + 1; exact h5)
        (by change σ 1 + (ρ 42 + 1) ≤ m; omega) (by change σ 2 + σ 4 ≤ m; omega)
        (by change σ 0 + (ρ 42 + 1) ≤ m; omega) (by change σ 6 + (ρ 42 + 1) ≤ m; omega)
        (by change σ 8 + mpSize (ρ 42) (σ 4) ≤ m; rw [h8, h4]; omega) (by change σ 4 ≤ m; omega)
        (by unfold Out; change σ 1 + (ρ 42 + 1) ≤ σ 8 ∨ σ 8 + mpSize (ρ 42) (σ 4) ≤ σ 1; rw [h1, h8, h4]; omega)
        (by unfold Out; change σ 2 + σ 4 ≤ σ 8 ∨ σ 8 + mpSize (ρ 42) (σ 4) ≤ σ 2; rw [h2, h8, h4]; omega)
        (by unfold Out; change σ 0 + (ρ 42 + 1) ≤ σ 8 ∨ σ 8 + mpSize (ρ 42) (σ 4) ≤ σ 0; rw [h0, h8, h4]; omega)
        (by unfold Out; change σ 6 + (ρ 42 + 1) ≤ σ 8 ∨ σ 8 + mpSize (ρ 42) (σ 4) ≤ σ 6; rw [h6, h8, h4]; omega)
      change Runs w (emitModPowCleanRevAt 1 2 0 6 5 4 8) _ pos _ pos
        (σ 4 * ((ρ 42 + 1) * ((ρ 42 + 1) * (37248 * m + 6332) + 33352 * m + 18772) + 3950 * m + 2350) +
          (ρ 42 + 1) * (876 * m + 307) + 1320 * m + 800)
        (encodeQuantumGates (compile m (modPowCleanG (σ 1) (σ 2) (σ 0) (σ 6) (ρ 42) (σ 4) (σ 8)).reverse)) at hr
      rw [h1, h2, h0, h6, h4, h8] at hr
      exact runs_liftStmtRS_preserve (by decide : 37 ≤ 49) hr
  have hDec_run : Runs w
      (if rev then liftStmtRS (by decide : 25 ≤ 49) (emitDec1CleanRevAt 6 7 5 8)
       else liftStmtRS (by decide : 25 ≤ 49) (emitDec1CleanAt 6 7 5 8))
      σ pos σ pos
      ((ρ 42 + 1) * (6720 * m + 1220) + 7300 * m + 3700)
      (encodeQuantumGates (compile m
        (if rev then (dec1CleanG (ρ 43) (ρ 43 + (ρ 42 + 1)) (ρ 42) (ρ 43 + 2 * (ρ 42 + 1))).reverse
         else dec1CleanG (ρ 43) (ρ 43 + (ρ 42 + 1)) (ρ 42) (ρ 43 + 2 * (ρ 42 + 1))))) := by
    cases rev
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hr := emitDec1CleanAt_spec (m := m) (w := w) 6 7 5 8
        (by decide) (by decide) (by decide) (by decide)
        (fun i => σ (liftRegRS (by decide : 25 ≤ 49) i)) pos hz25_13
        (by change 1 ≤ σ 5; omega) (by change σ 6 + σ 5 ≤ m; omega)
        (by change σ 7 + σ 5 ≤ m; omega)
        (by change σ 8 + dec1Size (σ 5 - 1) ≤ m; rw [h8, h5]; simp only [Nat.add_sub_cancel]; omega)
        (by unfold Out; change σ 6 + σ 5 ≤ σ 8 ∨ σ 8 + dec1Size (σ 5 - 1) ≤ σ 6; rw [h6, h5, h8]; simp only [Nat.add_sub_cancel]; omega)
        (by unfold Out; change σ 7 + σ 5 ≤ σ 8 ∨ σ 8 + dec1Size (σ 5 - 1) ≤ σ 7; rw [h7, h5, h8]; simp only [Nat.add_sub_cancel]; omega)
      change Runs w (emitDec1CleanAt 6 7 5 8) _ pos _ pos
        (σ 5 * (6720 * m + 1220) + 7300 * m + 3700)
        (encodeQuantumGates (compile m (dec1CleanG (σ 6) (σ 7) (σ 5 - 1) (σ 8)))) at hr
      rw [h6, h7, h5, h8] at hr; simp only [Nat.add_sub_cancel] at hr
      exact runs_liftStmtRS_preserve (by decide : 25 ≤ 49) hr
    · simp only [↓reduceIte]
      have hr := emitDec1CleanRevAt_spec (m := m) (w := w) 6 7 5 8
        (by decide) (by decide) (by decide) (by decide)
        (fun i => σ (liftRegRS (by decide : 25 ≤ 49) i)) pos hz25_13
        (by change 1 ≤ σ 5; omega) (by change σ 6 + σ 5 ≤ m; omega)
        (by change σ 7 + σ 5 ≤ m; omega)
        (by change σ 8 + dec1Size (σ 5 - 1) ≤ m; rw [h8, h5]; simp only [Nat.add_sub_cancel]; omega)
        (by unfold Out; change σ 6 + σ 5 ≤ σ 8 ∨ σ 8 + dec1Size (σ 5 - 1) ≤ σ 6; rw [h6, h5, h8]; simp only [Nat.add_sub_cancel]; omega)
        (by unfold Out; change σ 7 + σ 5 ≤ σ 8 ∨ σ 8 + dec1Size (σ 5 - 1) ≤ σ 7; rw [h7, h5, h8]; simp only [Nat.add_sub_cancel]; omega)
      change Runs w (emitDec1CleanRevAt 6 7 5 8) _ pos _ pos
        (σ 5 * (6720 * m + 1220) + 7300 * m + 3700)
        (encodeQuantumGates (compile m (dec1CleanG (σ 6) (σ 7) (σ 5 - 1) (σ 8)).reverse)) at hr
      rw [h6, h7, h5, h8] at hr; simp only [Nat.add_sub_cancel] at hr
      exact runs_liftStmtRS_preserve (by decide : 25 ≤ 49) hr
  have hGcd_run : Runs w
      (if rev then liftStmtRS (by decide : 37 ≤ 49) (emitGcdCleanRevAt 7 0 3 4 5 8)
       else liftStmtRS (by decide : 37 ≤ 49) (emitGcdCleanAt 7 0 3 4 5 8))
      σ pos σ pos
      ((ρ 42 + 1) * ((ρ 42 + 1) * ((ρ 42 + 1) * (48768 * m + 8412) + 64400 * m + 32600) +
        57800 * m + 37000) + 3400 * m + 2100)
      (encodeQuantumGates (compile m
        (if rev then (gcdCleanG (ρ 43 + (ρ 42 + 1)) (ρ 38) (ρ 41) (ρ 42) (ρ 43 + 2 * (ρ 42 + 1))).reverse
         else gcdCleanG (ρ 43 + (ρ 42 + 1)) (ρ 38) (ρ 41) (ρ 42) (ρ 43 + 2 * (ρ 42 + 1))))) := by
    cases rev
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hr := emitGcdCleanAt_spec (m := m) (w := w) 7 0 3 4 5 8
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (fun i => σ (liftRegRS (by decide : 37 ≤ 49) i)) pos hz37_12
        (by change σ 5 = σ 4 + 1; omega)
        (by change σ 7 + (σ 4 + 1) ≤ m; omega) (by change σ 0 + (σ 4 + 1) ≤ m; omega)
        (by change σ 3 + (σ 4 + 1) ≤ m; omega) (by change σ 8 + gcdSize (σ 4) ≤ m; rw [h8, h4]; omega)
        (by unfold Out; change σ 7 + (σ 4 + 1) ≤ σ 8 ∨ σ 8 + gcdSize (σ 4) ≤ σ 7; rw [h7, h4, h8]; omega)
        (by unfold Out; change σ 0 + (σ 4 + 1) ≤ σ 8 ∨ σ 8 + gcdSize (σ 4) ≤ σ 0; rw [h0, h4, h8]; omega)
        (by unfold Out; change σ 3 + (σ 4 + 1) ≤ σ 8 ∨ σ 8 + gcdSize (σ 4) ≤ σ 3; rw [h3, h4, h8]; omega)
      change Runs w (emitGcdCleanAt 7 0 3 4 5 8) _ pos _ pos
        ((σ 4 + 1) * ((σ 4 + 1) * ((σ 4 + 1) * (48768 * m + 8412) + 64400 * m + 32600) +
          57800 * m + 37000) + 3400 * m + 2100)
        (encodeQuantumGates (compile m (gcdCleanG (σ 7) (σ 0) (σ 3) (σ 4) (σ 8)))) at hr
      rw [h7, h0, h3, h4, h8] at hr
      exact runs_liftStmtRS_preserve (by decide : 37 ≤ 49) hr
    · simp only [↓reduceIte]
      have hr := emitGcdCleanRevAt_spec (m := m) (w := w) 7 0 3 4 5 8
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (fun i => σ (liftRegRS (by decide : 37 ≤ 49) i)) pos hz37_12
        (by change σ 5 = σ 4 + 1; omega)
        (by change σ 7 + (σ 4 + 1) ≤ m; omega) (by change σ 0 + (σ 4 + 1) ≤ m; omega)
        (by change σ 3 + (σ 4 + 1) ≤ m; omega) (by change σ 8 + gcdSize (σ 4) ≤ m; rw [h8, h4]; omega)
        (by unfold Out; change σ 7 + (σ 4 + 1) ≤ σ 8 ∨ σ 8 + gcdSize (σ 4) ≤ σ 7; rw [h7, h4, h8]; omega)
        (by unfold Out; change σ 0 + (σ 4 + 1) ≤ σ 8 ∨ σ 8 + gcdSize (σ 4) ≤ σ 0; rw [h0, h4, h8]; omega)
        (by unfold Out; change σ 3 + (σ 4 + 1) ≤ σ 8 ∨ σ 8 + gcdSize (σ 4) ≤ σ 3; rw [h3, h4, h8]; omega)
      change Runs w (emitGcdCleanRevAt 7 0 3 4 5 8) _ pos _ pos
        ((σ 4 + 1) * ((σ 4 + 1) * ((σ 4 + 1) * (48768 * m + 8412) + 64400 * m + 32600) +
          57800 * m + 37000) + 3400 * m + 2100)
        (encodeQuantumGates (compile m (gcdCleanG (σ 7) (σ 0) (σ 3) (σ 4) (σ 8)).reverse)) at hr
      rw [h7, h0, h3, h4, h8] at hr
      exact runs_liftStmtRS_preserve (by decide : 37 ≤ 49) hr
  have hbody : Runs w (emitShorHalfGcdBody49 rev) σ pos σ pos _ _ :=
    runs_seq hMP_run (runs_seq hDec_run (runs_seq hGcd_run (runs_seq hDec_run hMP_run)))
  have hfull := runs_seq hpre (runs_seq hbody hpost)
  simp only [List.nil_append, List.append_nil] at hfull
  have hout :
      encodeQuantumGates (compile m
        (if rev then (modPowCleanG (ρ 39) (ρ 40 + 1) (ρ 38) (ρ 43) (ρ 42) (ρ 42) (ρ 43 + 2 * (ρ 42 + 1))).reverse
         else modPowCleanG (ρ 39) (ρ 40 + 1) (ρ 38) (ρ 43) (ρ 42) (ρ 42) (ρ 43 + 2 * (ρ 42 + 1)))) ++
      (encodeQuantumGates (compile m
        (if rev then (dec1CleanG (ρ 43) (ρ 43 + (ρ 42 + 1)) (ρ 42) (ρ 43 + 2 * (ρ 42 + 1))).reverse
         else dec1CleanG (ρ 43) (ρ 43 + (ρ 42 + 1)) (ρ 42) (ρ 43 + 2 * (ρ 42 + 1)))) ++
      (encodeQuantumGates (compile m
        (if rev then (gcdCleanG (ρ 43 + (ρ 42 + 1)) (ρ 38) (ρ 41) (ρ 42) (ρ 43 + 2 * (ρ 42 + 1))).reverse
         else gcdCleanG (ρ 43 + (ρ 42 + 1)) (ρ 38) (ρ 41) (ρ 42) (ρ 43 + 2 * (ρ 42 + 1)))) ++
      (encodeQuantumGates (compile m
        (if rev then (dec1CleanG (ρ 43) (ρ 43 + (ρ 42 + 1)) (ρ 42) (ρ 43 + 2 * (ρ 42 + 1))).reverse
         else dec1CleanG (ρ 43) (ρ 43 + (ρ 42 + 1)) (ρ 42) (ρ 43 + 2 * (ρ 42 + 1)))) ++
       encodeQuantumGates (compile m
        (if rev then (modPowCleanG (ρ 39) (ρ 40 + 1) (ρ 38) (ρ 43) (ρ 42) (ρ 42) (ρ 43 + 2 * (ρ 42 + 1))).reverse
         else modPowCleanG (ρ 39) (ρ 40 + 1) (ρ 38) (ρ 43) (ρ 42) (ρ 42) (ρ 43 + 2 * (ρ 42 + 1))))))) =
      encodeQuantumGates (compile m
        (if rev then (shorHalfGcdCleanG (ρ 38) (ρ 39) (ρ 40) (ρ 41) (ρ 42) (ρ 43)).reverse
         else shorHalfGcdCleanG (ρ 38) (ρ 39) (ρ 40) (ρ 41) (ρ 42) (ρ 43))) := by
    cases rev <;> simp [shorHalfGcdCleanG, shgOffY, shgOffYm1, shgOffSub, List.reverse_append, enc_app, List.append_assoc]
  rw [hout] at hfull
  unfold emitShorHalfGcd49
  exact runs_mono (shg_cost_arith (ρ 42) m) hfull


/-! ## 5. `emitCfCand61` (fwd & rev, `Stmt 61`) -/

/-- Entry/exit invariant for 8-argument `Stmt 61` emitters (args in `50..57`). -/
def TopZero61_8 (ρ : Regs 61) : Prop :=
  ∀ i : Fin 62, (i.val < 50 ∨ 58 ≤ i.val) → ρ i = 0

private def loadCfFrame61 : Stmt 61 :=
  .seq (addCopies 52 0 58 1)
  (.seq (addCopies 53 1 58 1)
  (.seq (addCopies 57 2 58 1)
  (.seq (addCopies 55 3 58 1)
  (.seq (addCopies 55 4 58 1)
  (.seq (.inc 4)
  (.seq (addCopies 56 5 58 1)
  (.seq (addCopies 57 6 58 1)
  (.seq (addCopies 55 6 58 1)
        (.inc 6)))))))))

private def zeroCfFrame61 : Stmt 61 :=
  .seq (zeroReg 0) (.seq (zeroReg 1) (.seq (zeroReg 2) (.seq (zeroReg 3)
  (.seq (zeroReg 4) (.seq (zeroReg 5) (zeroReg 6))))))

private def cfFrameRegs61 (ρ : Regs 61) : Regs 61 :=
  setR (setR (setR (setR (setR (setR (setR ρ
    0 (ρ 52)) 1 (ρ 53)) 2 (ρ 57)) 3 (ρ 55)) 4 (ρ 55 + 1)) 5 (ρ 56)) 6 (ρ 57 + (ρ 55 + 1))

private theorem cfFrameRegs61_ge7 (ρ : Regs 61) (i : Fin 62) (hi : 7 ≤ i.val) :
    cfFrameRegs61 ρ i = ρ i := by
  unfold cfFrameRegs61
  rw [setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 6 by omega)),
      setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 5 by omega)),
      setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 4 by omega)),
      setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 3 by omega)),
      setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 2 by omega)),
      setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 1 by omega)),
      setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 0 by omega))]

private theorem loadCfFrame61_spec {m : Nat} {w : List OutSym} (ρ : Regs 61) (pos : Nat)
    (hz : TopZero61_8 ρ)
    (h52 : ρ 52 ≤ m) (h53 : ρ 53 ≤ m) (h55 : ρ 55 ≤ m) (h56 : ρ 56 ≤ m) (h57 : ρ 57 ≤ m) :
    Runs w loadCfFrame61 ρ pos (cfFrameRegs61 ρ) pos (150 * m + 120) [] := by
  have hz58 : ρ 58 = 0 := hz 58 (Or.inr (by decide))
  have s0 := addCopies_spec (w := w) (52 : Fin 62) 0 58 (by decide) (by decide) (by decide) 1 ρ pos hz58
  set ρ0 := setR ρ 0 (ρ 0 + 1 * ρ 52)
  have s1 := addCopies_spec (w := w) (53 : Fin 62) 1 58 (by decide) (by decide) (by decide) 1 ρ0 pos (by simp [ρ0, setR_other, hz58])
  set ρ1 := setR ρ0 1 (ρ0 1 + 1 * ρ0 53)
  have s2 := addCopies_spec (w := w) (57 : Fin 62) 2 58 (by decide) (by decide) (by decide) 1 ρ1 pos (by simp [ρ1, ρ0, setR_other, hz58])
  set ρ2 := setR ρ1 2 (ρ1 2 + 1 * ρ1 57)
  have s3 := addCopies_spec (w := w) (55 : Fin 62) 3 58 (by decide) (by decide) (by decide) 1 ρ2 pos (by simp [ρ2, ρ1, ρ0, setR_other, hz58])
  set ρ3 := setR ρ2 3 (ρ2 3 + 1 * ρ2 55)
  have s4 := addCopies_spec (w := w) (55 : Fin 62) 4 58 (by decide) (by decide) (by decide) 1 ρ3 pos (by simp [ρ3, ρ2, ρ1, ρ0, setR_other, hz58])
  set ρ4 := setR ρ3 4 (ρ3 4 + 1 * ρ3 55)
  have s5 := runs_inc (w := w) (4 : Fin 62) ρ4 pos
  set ρ5 := setR ρ4 4 (ρ4 4 + 1)
  have s6 := addCopies_spec (w := w) (56 : Fin 62) 5 58 (by decide) (by decide) (by decide) 1 ρ5 pos (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz58])
  set ρ6 := setR ρ5 5 (ρ5 5 + 1 * ρ5 56)
  have s7 := addCopies_spec (w := w) (57 : Fin 62) 6 58 (by decide) (by decide) (by decide) 1 ρ6 pos (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz58])
  set ρ7 := setR ρ6 6 (ρ6 6 + 1 * ρ6 57)
  have s8 := addCopies_spec (w := w) (55 : Fin 62) 6 58 (by decide) (by decide) (by decide) 1 ρ7 pos (by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz58])
  set ρ8 := setR ρ7 6 (ρ7 6 + 1 * ρ7 55)
  have s9 := runs_inc (w := w) (6 : Fin 62) ρ8 pos
  set ρ9 := setR ρ8 6 (ρ8 6 + 1)
  have hseq := runs_seq s0 (runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4
    (runs_seq s5 (runs_seq s6 (runs_seq s7 (runs_seq s8 s9))))))))
  simp only [List.nil_append] at hseq
  have hEq : ρ9 = cfFrameRegs61 ρ := by
    funext i
    have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ 7 ≤ i.val := by omega
    rcases i with ⟨v, hv⟩
    dsimp only at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hge
    · change ρ9 0 = cfFrameRegs61 ρ 0; simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, cfFrameRegs61, setR_other, setR_same, hz 0 (Or.inl (by decide))]
    · change ρ9 1 = cfFrameRegs61 ρ 1; simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, cfFrameRegs61, setR_other, setR_same, hz 1 (Or.inl (by decide))]
    · change ρ9 2 = cfFrameRegs61 ρ 2; simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, cfFrameRegs61, setR_other, setR_same, hz 2 (Or.inl (by decide))]
    · change ρ9 3 = cfFrameRegs61 ρ 3; simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, cfFrameRegs61, setR_other, setR_same, hz 3 (Or.inl (by decide))]
    · change ρ9 4 = cfFrameRegs61 ρ 4; simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, cfFrameRegs61, setR_other, setR_same, hz 4 (Or.inl (by decide))]
    · change ρ9 5 = cfFrameRegs61 ρ 5; simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, cfFrameRegs61, setR_other, setR_same, hz 5 (Or.inl (by decide))]
    · change ρ9 6 = cfFrameRegs61 ρ 6; simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, cfFrameRegs61, setR_other, setR_same, hz 6 (Or.inl (by decide))]; omega
    · rw [cfFrameRegs61_ge7 ρ ⟨v, hv⟩ hge]
      dsimp only [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0]
      rw [setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 6 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 6 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 6 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 5 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 4 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 4 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 3 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 2 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 1 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 0 by omega))]
  rw [hEq] at hseq
  refine runs_mono ?_ hseq
  have hρ0 : ρ0 53 = ρ 53 := by simp [ρ0, setR_other]
  have hρ1 : ρ1 57 = ρ 57 := by simp [ρ1, ρ0, setR_other]
  have hρ2 : ρ2 55 = ρ 55 := by simp [ρ2, ρ1, ρ0, setR_other]
  have hρ3 : ρ3 55 = ρ 55 := by simp [ρ3, ρ2, ρ1, ρ0, setR_other]
  have hρ5 : ρ5 56 = ρ 56 := by simp [ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other]
  have hρ6 : ρ6 57 = ρ 57 := by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other]
  have hρ7 : ρ7 55 = ρ 55 := by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other]
  rw [hρ0, hρ1, hρ2, hρ3, hρ5, hρ6, hρ7]
  omega

private theorem zeroCfFrame61_spec {m : Nat} {w : List OutSym} (ρ : Regs 61) (pos : Nat)
    (hz : TopZero61_8 ρ)
    (h52 : ρ 52 ≤ m) (h53 : ρ 53 ≤ m) (h55 : ρ 55 + 1 ≤ m) (h56 : ρ 56 ≤ m)
    (h57 : ρ 57 + (ρ 55 + 1) ≤ m) :
    Runs w zeroCfFrame61 (cfFrameRegs61 ρ) pos ρ pos (40 * m + 40) [] := by
  set σ := cfFrameRegs61 ρ
  have s0 := zeroReg_spec (w := w) (0 : Fin 62) (ρ 52) σ pos (by simp [σ, cfFrameRegs61, setR_other, setR_same])
  set ρ0 := setR σ 0 0
  have s1 := zeroReg_spec (w := w) (1 : Fin 62) (ρ 53) ρ0 pos (by simp [ρ0, σ, cfFrameRegs61, setR_other, setR_same])
  set ρ1 := setR ρ0 1 0
  have s2 := zeroReg_spec (w := w) (2 : Fin 62) (ρ 57) ρ1 pos (by simp [ρ1, ρ0, σ, cfFrameRegs61, setR_other, setR_same])
  set ρ2 := setR ρ1 2 0
  have s3 := zeroReg_spec (w := w) (3 : Fin 62) (ρ 55) ρ2 pos (by simp [ρ2, ρ1, ρ0, σ, cfFrameRegs61, setR_other, setR_same])
  set ρ3 := setR ρ2 3 0
  have s4 := zeroReg_spec (w := w) (4 : Fin 62) (ρ 55 + 1) ρ3 pos (by simp [ρ3, ρ2, ρ1, ρ0, σ, cfFrameRegs61, setR_other, setR_same])
  set ρ4 := setR ρ3 4 0
  have s5 := zeroReg_spec (w := w) (5 : Fin 62) (ρ 56) ρ4 pos (by simp [ρ4, ρ3, ρ2, ρ1, ρ0, σ, cfFrameRegs61, setR_other, setR_same])
  set ρ5 := setR ρ4 5 0
  have s6 := zeroReg_spec (w := w) (6 : Fin 62) (ρ 57 + (ρ 55 + 1)) ρ5 pos (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, σ, cfFrameRegs61, setR_other, setR_same])
  set ρ6 := setR ρ5 6 0
  have hseq := runs_seq s0 (runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 s6)))))
  simp only [List.nil_append] at hseq
  have hEq : ρ6 = ρ := by
    funext i
    rcases i with ⟨v, hv⟩
    have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ 7 ≤ v := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hge
    · change ρ6 0 = ρ 0; simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 0 (Or.inl (by decide))]
    · change ρ6 1 = ρ 1; simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 1 (Or.inl (by decide))]
    · change ρ6 2 = ρ 2; simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 2 (Or.inl (by decide))]
    · change ρ6 3 = ρ 3; simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 3 (Or.inl (by decide))]
    · change ρ6 4 = ρ 4; simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 4 (Or.inl (by decide))]
    · change ρ6 5 = ρ 5; simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 5 (Or.inl (by decide))]
    · change ρ6 6 = ρ 6; simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_same, hz 6 (Or.inl (by decide))]
    · dsimp only [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0]
      rw [setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 6 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 5 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 4 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 3 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 2 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 1 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 0 by omega))]
      exact cfFrameRegs61_ge7 ρ ⟨v, hv⟩ hge
  rw [hEq] at hseq
  exact runs_mono (by omega) hseq

private def loadShgCall61 : Stmt 61 :=
  .seq (addCopies 50 38 58 1)
  (.seq (addCopies 51 39 58 1)
  (.seq (addCopies 57 40 58 1)
  (.seq (addCopies 54 41 58 1)
  (.seq (addCopies 55 42 58 1)
  (.seq (addCopies 57 43 58 1)
  (.seq (addCopies 55 43 58 1)
        (.inc 43)))))))

private def zeroShgCall61 : Stmt 61 :=
  .seq (zeroReg 38) (.seq (zeroReg 39) (.seq (zeroReg 40)
  (.seq (zeroReg 41) (.seq (zeroReg 42) (zeroReg 43)))))

private def shgCallRegs61 (ρ : Regs 61) : Regs 61 :=
  setR (setR (setR (setR (setR (setR ρ
    38 (ρ 50)) 39 (ρ 51)) 40 (ρ 57)) 41 (ρ 54)) 42 (ρ 55)) 43 (ρ 57 + (ρ 55 + 1))

private theorem shgCallRegs61_other (ρ : Regs 61) (i : Fin 62) (hi : i.val < 38 ∨ 44 ≤ i.val) :
    shgCallRegs61 ρ i = ρ i := by
  unfold shgCallRegs61
  rw [setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 43 by omega)),
      setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 42 by omega)),
      setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 41 by omega)),
      setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 40 by omega)),
      setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 39 by omega)),
      setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 38 by omega))]

private theorem loadShgCall61_spec {m : Nat} {w : List OutSym} (ρ : Regs 61) (pos : Nat)
    (hz : TopZero61_8 ρ)
    (h50 : ρ 50 ≤ m) (h51 : ρ 51 ≤ m) (h54 : ρ 54 ≤ m) (h55 : ρ 55 ≤ m) (h57 : ρ 57 ≤ m) :
    Runs w loadShgCall61 ρ pos (shgCallRegs61 ρ) pos (130 * m + 100) [] := by
  have hz58 : ρ 58 = 0 := hz 58 (Or.inr (by decide))
  have s0 := addCopies_spec (w := w) (50 : Fin 62) 38 58 (by decide) (by decide) (by decide) 1 ρ pos hz58
  set ρ0 := setR ρ 38 (ρ 38 + 1 * ρ 50)
  have s1 := addCopies_spec (w := w) (51 : Fin 62) 39 58 (by decide) (by decide) (by decide) 1 ρ0 pos (by simp [ρ0, setR_other, hz58])
  set ρ1 := setR ρ0 39 (ρ0 39 + 1 * ρ0 51)
  have s2 := addCopies_spec (w := w) (57 : Fin 62) 40 58 (by decide) (by decide) (by decide) 1 ρ1 pos (by simp [ρ1, ρ0, setR_other, hz58])
  set ρ2 := setR ρ1 40 (ρ1 40 + 1 * ρ1 57)
  have s3 := addCopies_spec (w := w) (54 : Fin 62) 41 58 (by decide) (by decide) (by decide) 1 ρ2 pos (by simp [ρ2, ρ1, ρ0, setR_other, hz58])
  set ρ3 := setR ρ2 41 (ρ2 41 + 1 * ρ2 54)
  have s4 := addCopies_spec (w := w) (55 : Fin 62) 42 58 (by decide) (by decide) (by decide) 1 ρ3 pos (by simp [ρ3, ρ2, ρ1, ρ0, setR_other, hz58])
  set ρ4 := setR ρ3 42 (ρ3 42 + 1 * ρ3 55)
  have s5 := addCopies_spec (w := w) (57 : Fin 62) 43 58 (by decide) (by decide) (by decide) 1 ρ4 pos (by simp [ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz58])
  set ρ5 := setR ρ4 43 (ρ4 43 + 1 * ρ4 57)
  have s6 := addCopies_spec (w := w) (55 : Fin 62) 43 58 (by decide) (by decide) (by decide) 1 ρ5 pos (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz58])
  set ρ6 := setR ρ5 43 (ρ5 43 + 1 * ρ5 55)
  have s7 := runs_inc (w := w) (43 : Fin 62) ρ6 pos
  set ρ7 := setR ρ6 43 (ρ6 43 + 1)
  have hseq := runs_seq s0 (runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6 s7))))))
  simp only [List.nil_append] at hseq
  have hEq : ρ7 = shgCallRegs61 ρ := by
    funext i
    rcases i with ⟨v, hv⟩
    have : v = 38 ∨ v = 39 ∨ v = 40 ∨ v = 41 ∨ v = 42 ∨ v = 43 ∨ (v < 38 ∨ 44 ≤ v) := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | hoth
    · change ρ7 38 = shgCallRegs61 ρ 38; simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, shgCallRegs61, setR_other, setR_same, hz 38 (Or.inl (by decide))]
    · change ρ7 39 = shgCallRegs61 ρ 39; simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, shgCallRegs61, setR_other, setR_same, hz 39 (Or.inl (by decide))]
    · change ρ7 40 = shgCallRegs61 ρ 40; simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, shgCallRegs61, setR_other, setR_same, hz 40 (Or.inl (by decide))]
    · change ρ7 41 = shgCallRegs61 ρ 41; simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, shgCallRegs61, setR_other, setR_same, hz 41 (Or.inl (by decide))]
    · change ρ7 42 = shgCallRegs61 ρ 42; simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, shgCallRegs61, setR_other, setR_same, hz 42 (Or.inl (by decide))]
    · change ρ7 43 = shgCallRegs61 ρ 43; simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, shgCallRegs61, setR_other, setR_same, hz 43 (Or.inl (by decide))]; omega
    · rw [shgCallRegs61_other ρ ⟨v, hv⟩ hoth]
      dsimp only [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0]
      rw [setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 43 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 43 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 43 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 42 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 41 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 40 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 39 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 38 by omega))]
  rw [hEq] at hseq
  refine runs_mono ?_ hseq
  have hρ0 : ρ0 51 = ρ 51 := by simp [ρ0, setR_other]
  have hρ1 : ρ1 57 = ρ 57 := by simp [ρ1, ρ0, setR_other]
  have hρ2 : ρ2 54 = ρ 54 := by simp [ρ2, ρ1, ρ0, setR_other]
  have hρ3 : ρ3 55 = ρ 55 := by simp [ρ3, ρ2, ρ1, ρ0, setR_other]
  have hρ4 : ρ4 57 = ρ 57 := by simp [ρ4, ρ3, ρ2, ρ1, ρ0, setR_other]
  have hρ5 : ρ5 55 = ρ 55 := by simp [ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other]
  rw [hρ0, hρ1, hρ2, hρ3, hρ4, hρ5]
  omega

private theorem zeroShgCall61_spec {m : Nat} {w : List OutSym} (ρ : Regs 61) (pos : Nat)
    (hz : TopZero61_8 ρ)
    (h50 : ρ 50 ≤ m) (h51 : ρ 51 ≤ m) (h54 : ρ 54 ≤ m)
    (h57 : ρ 57 + (ρ 55 + 1) ≤ m) :
    Runs w zeroShgCall61 (shgCallRegs61 ρ) pos ρ pos (30 * m + 30) [] := by
  set σ := shgCallRegs61 ρ
  have s0 := zeroReg_spec (w := w) (38 : Fin 62) (ρ 50) σ pos (by simp [σ, shgCallRegs61, setR_other, setR_same])
  set ρ0 := setR σ 38 0
  have s1 := zeroReg_spec (w := w) (39 : Fin 62) (ρ 51) ρ0 pos (by simp [ρ0, σ, shgCallRegs61, setR_other, setR_same])
  set ρ1 := setR ρ0 39 0
  have s2 := zeroReg_spec (w := w) (40 : Fin 62) (ρ 57) ρ1 pos (by simp [ρ1, ρ0, σ, shgCallRegs61, setR_other, setR_same])
  set ρ2 := setR ρ1 40 0
  have s3 := zeroReg_spec (w := w) (41 : Fin 62) (ρ 54) ρ2 pos (by simp [ρ2, ρ1, ρ0, σ, shgCallRegs61, setR_other, setR_same])
  set ρ3 := setR ρ2 41 0
  have s4 := zeroReg_spec (w := w) (42 : Fin 62) (ρ 55) ρ3 pos (by simp [ρ3, ρ2, ρ1, ρ0, σ, shgCallRegs61, setR_other, setR_same])
  set ρ4 := setR ρ3 42 0
  have s5 := zeroReg_spec (w := w) (43 : Fin 62) (ρ 57 + (ρ 55 + 1)) ρ4 pos (by simp [ρ4, ρ3, ρ2, ρ1, ρ0, σ, shgCallRegs61, setR_other, setR_same])
  set ρ5 := setR ρ4 43 0
  have hseq := runs_seq s0 (runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 s5))))
  simp only [List.nil_append] at hseq
  have hEq : ρ5 = ρ := by
    funext i
    rcases i with ⟨v, hv⟩
    have : v = 38 ∨ v = 39 ∨ v = 40 ∨ v = 41 ∨ v = 42 ∨ v = 43 ∨ (v < 38 ∨ 44 ≤ v) := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | hoth
    · change ρ5 38 = ρ 38; simp [ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 38 (Or.inl (by decide))]
    · change ρ5 39 = ρ 39; simp [ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 39 (Or.inl (by decide))]
    · change ρ5 40 = ρ 40; simp [ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 40 (Or.inl (by decide))]
    · change ρ5 41 = ρ 41; simp [ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 41 (Or.inl (by decide))]
    · change ρ5 42 = ρ 42; simp [ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 42 (Or.inl (by decide))]
    · change ρ5 43 = ρ 43; simp [ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_same, hz 43 (Or.inl (by decide))]
    · dsimp only [ρ5, ρ4, ρ3, ρ2, ρ1, ρ0]
      rw [setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 43 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 42 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 41 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 40 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 39 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 38 by omega))]
      exact shgCallRegs61_other ρ ⟨v, hv⟩ hoth
  rw [hEq] at hseq
  exact runs_mono (by omega) hseq

/-- State-preserving `cfCandCleanG` emitter (`Stmt 61`, args in `50..57`: `Mb Ab Cb Qb Gb w t p`). -/
def emitCfCand61 (rev : Bool) : Stmt 61 :=
  let cfCall : Stmt 61 :=
    .seq loadCfFrame61
    (.seq (liftStmtRS (by decide : 37 ≤ 61)
      (if rev then emitCfDenomCleanRevAt 0 1 2 3 4 5 6 else emitCfDenomCleanAt 0 1 2 3 4 5 6))
      zeroCfFrame61)
  let shgCall : Stmt 61 :=
    .seq loadShgCall61
    (.seq (liftStmtRS (by decide : 49 ≤ 61) (emitShorHalfGcd49 rev))
      zeroShgCall61)
  .seq cfCall (.seq shgCall cfCall)

def cfCandCost (t ww m : Nat) : Nat :=
  2 * (t * ((ww + 1) * ((ww + 1) * (24384 * m + 4206) + 32200 * m + 16300) + 28000 * m + 18160) +
    (ww + 1) * (1604 * m + 504) + 3500 * m + 2200) +
  shorHalfGcdCost ww m + 600 * m + 500

theorem cfCandCost_mono {t1 t2 ww m : Nat} (h : t1 ≤ t2) :
    cfCandCost t1 ww m ≤ cfCandCost t2 ww m := by
  unfold cfCandCost
  have hm := Nat.mul_le_mul_right
    ((ww + 1) * ((ww + 1) * (24384 * m + 4206) + 32200 * m + 16300) + 28000 * m + 18160) h
  refine Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right ?_ _) _) _
  exact Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hm _) _) _)

theorem emitCfCand61_spec {m : Nat} {w : List OutSym} (rev : Bool)
    (ρ : Regs 61) (pos : Nat) (hz : TopZero61_8 ρ)
    (hMm : ρ 50 + (ρ 55 + 1) ≤ m) (hAm : ρ 51 + (ρ 55 + 1) ≤ m)
    (hCm : ρ 52 + (ρ 55 + 1) ≤ m) (hQm : ρ 53 + (ρ 55 + 1) ≤ m)
    (hGm : ρ 54 + (ρ 55 + 1) ≤ m) (hTm : ρ 56 ≤ m)
    (hPm : ρ 57 + cfCandSize (ρ 55) (ρ 56) ≤ m)
    (hMP : Out (ρ 50) (ρ 55 + 1) (ρ 57) (cfCandSize (ρ 55) (ρ 56)))
    (hAP : Out (ρ 51) (ρ 55 + 1) (ρ 57) (cfCandSize (ρ 55) (ρ 56)))
    (hCP : Out (ρ 52) (ρ 55 + 1) (ρ 57) (cfCandSize (ρ 55) (ρ 56)))
    (hQP : Out (ρ 53) (ρ 55 + 1) (ρ 57) (cfCandSize (ρ 55) (ρ 56)))
    (hGP : Out (ρ 54) (ρ 55 + 1) (ρ 57) (cfCandSize (ρ 55) (ρ 56))) :
    Runs w (emitCfCand61 rev) ρ pos ρ pos (cfCandCost (ρ 56) (ρ 55) m)
      (encodeQuantumGates (compile m
        (if rev then (cfCandCleanG (ρ 50) (ρ 51) (ρ 52) (ρ 53) (ρ 54) (ρ 55) (ρ 56) (ρ 57)).reverse
         else cfCandCleanG (ρ 50) (ρ 51) (ρ 52) (ρ 53) (ρ 54) (ρ 55) (ρ 56) (ρ 57)))) := by
  have hsz : cfCandSize (ρ 55) (ρ 56) = (ρ 55 + 1) + (CFAG.cfSize (ρ 55) (ρ 56) + shorHalfGcdSize (ρ 55)) := rfl
  -- Helper for cfDenomCleanG call
  have hCfCall : Runs w
      (.seq loadCfFrame61
        (.seq (liftStmtRS (by decide : 37 ≤ 61)
          (if rev then emitCfDenomCleanRevAt 0 1 2 3 4 5 6 else emitCfDenomCleanAt 0 1 2 3 4 5 6))
          zeroCfFrame61))
      ρ pos ρ pos
      ((150 * m + 120) +
        ((ρ 56 * ((ρ 55 + 1) * ((ρ 55 + 1) * (24384 * m + 4206) + 32200 * m + 16300) +
          28000 * m + 18160) + (ρ 55 + 1) * (1604 * m + 504) + 3500 * m + 2200) + (40 * m + 40)))
      (encodeQuantumGates (compile m
        (if rev then (CFAG.cfDenomCleanG (ρ 52) (ρ 53) (ρ 57) (ρ 55) (ρ 56) (ρ 57 + (ρ 55 + 1))).reverse
         else CFAG.cfDenomCleanG (ρ 52) (ρ 53) (ρ 57) (ρ 55) (ρ 56) (ρ 57 + (ρ 55 + 1))))) := by
    have hL := loadCfFrame61_spec (m := m) (w := w) ρ pos hz
      (by omega) (by omega) (by omega) hTm (by omega)
    set σ := cfFrameRegs61 ρ
    have h0 : σ 0 = ρ 52 := by simp [σ, cfFrameRegs61, setR_other, setR_same]
    have h1 : σ 1 = ρ 53 := by simp [σ, cfFrameRegs61, setR_other, setR_same]
    have h2 : σ 2 = ρ 57 := by simp [σ, cfFrameRegs61, setR_other, setR_same]
    have h3 : σ 3 = ρ 55 := by simp [σ, cfFrameRegs61, setR_other, setR_same]
    have h4 : σ 4 = ρ 55 + 1 := by simp [σ, cfFrameRegs61, setR_other, setR_same]
    have h5 : σ 5 = ρ 56 := by simp [σ, cfFrameRegs61, setR_other, setR_same]
    have h6 : σ 6 = ρ 57 + (ρ 55 + 1) := by simp [σ, cfFrameRegs61, setR_same]
    have hz12 : ZeroFrom 12 (fun i : Fin 38 => σ (liftRegRS (by decide : 37 ≤ 61) i)) := by
      intro i hi; change σ ⟨i.val, by omega⟩ = 0
      dsimp only [σ]; rw [cfFrameRegs61_ge7 ρ ⟨i.val, by omega⟩ (by dsimp; omega)]
      exact hz ⟨i.val, by omega⟩ (Or.inl (by dsimp; omega))
    have hBody : Runs w
        (liftStmtRS (by decide : 37 ≤ 61)
          (if rev then emitCfDenomCleanRevAt 0 1 2 3 4 5 6 else emitCfDenomCleanAt 0 1 2 3 4 5 6))
        σ pos σ pos
        (ρ 56 * ((ρ 55 + 1) * ((ρ 55 + 1) * (24384 * m + 4206) + 32200 * m + 16300) +
          28000 * m + 18160) + (ρ 55 + 1) * (1604 * m + 504) + 3500 * m + 2200)
        (encodeQuantumGates (compile m
          (if rev then (CFAG.cfDenomCleanG (ρ 52) (ρ 53) (ρ 57) (ρ 55) (ρ 56) (ρ 57 + (ρ 55 + 1))).reverse
           else CFAG.cfDenomCleanG (ρ 52) (ρ 53) (ρ 57) (ρ 55) (ρ 56) (ρ 57 + (ρ 55 + 1))))) := by
      cases rev
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hr := emitCfDenomCleanAt_spec (m := m) (w := w) 0 1 2 3 4 5 6
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (fun i => σ (liftRegRS (by decide : 37 ≤ 61) i)) pos hz12
          (by change σ 4 = σ 3 + 1; omega)
          (by change σ 0 + (σ 3 + 1) ≤ m; omega) (by change σ 1 + (σ 3 + 1) ≤ m; omega)
          (by change σ 2 + (σ 3 + 1) ≤ m; omega)
          (by change σ 6 + CFAG.cfSize (σ 3) (σ 5) ≤ m; rw [h6, h3, h5]; omega)
          (by change σ 5 ≤ m; omega)
          (by unfold Out at hCP ⊢; change σ 0 + (σ 3 + 1) ≤ σ 6 ∨ σ 6 + CFAG.cfSize (σ 3) (σ 5) ≤ σ 0; rw [h0, h3, h5, h6]; omega)
          (by unfold Out at hQP ⊢; change σ 1 + (σ 3 + 1) ≤ σ 6 ∨ σ 6 + CFAG.cfSize (σ 3) (σ 5) ≤ σ 1; rw [h1, h3, h5, h6]; omega)
          (by unfold Out; change σ 2 + (σ 3 + 1) ≤ σ 6 ∨ σ 6 + CFAG.cfSize (σ 3) (σ 5) ≤ σ 2; rw [h2, h3, h6]; omega)
        change Runs w (emitCfDenomCleanAt 0 1 2 3 4 5 6) _ pos _ pos
          (σ 5 * ((σ 3 + 1) * ((σ 3 + 1) * (24384 * m + 4206) + 32200 * m + 16300) +
            28000 * m + 18160) + (σ 3 + 1) * (1604 * m + 504) + 3500 * m + 2200)
          (encodeQuantumGates (compile m (CFAG.cfDenomCleanG (σ 0) (σ 1) (σ 2) (σ 3) (σ 5) (σ 6)))) at hr
        rw [h0, h1, h2, h3, h5, h6] at hr
        exact runs_liftStmtRS_preserve (by decide : 37 ≤ 61) hr
      · simp only [↓reduceIte]
        have hr := emitCfDenomCleanRevAt_spec (m := m) (w := w) 0 1 2 3 4 5 6
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (fun i => σ (liftRegRS (by decide : 37 ≤ 61) i)) pos hz12
          (by change σ 4 = σ 3 + 1; omega)
          (by change σ 0 + (σ 3 + 1) ≤ m; omega) (by change σ 1 + (σ 3 + 1) ≤ m; omega)
          (by change σ 2 + (σ 3 + 1) ≤ m; omega)
          (by change σ 6 + CFAG.cfSize (σ 3) (σ 5) ≤ m; rw [h6, h3, h5]; omega)
          (by change σ 5 ≤ m; omega)
          (by unfold Out at hCP ⊢; change σ 0 + (σ 3 + 1) ≤ σ 6 ∨ σ 6 + CFAG.cfSize (σ 3) (σ 5) ≤ σ 0; rw [h0, h3, h5, h6]; omega)
          (by unfold Out at hQP ⊢; change σ 1 + (σ 3 + 1) ≤ σ 6 ∨ σ 6 + CFAG.cfSize (σ 3) (σ 5) ≤ σ 1; rw [h1, h3, h5, h6]; omega)
          (by unfold Out; change σ 2 + (σ 3 + 1) ≤ σ 6 ∨ σ 6 + CFAG.cfSize (σ 3) (σ 5) ≤ σ 2; rw [h2, h3, h6]; omega)
        change Runs w (emitCfDenomCleanRevAt 0 1 2 3 4 5 6) _ pos _ pos
          (σ 5 * ((σ 3 + 1) * ((σ 3 + 1) * (24384 * m + 4206) + 32200 * m + 16300) +
            28000 * m + 18160) + (σ 3 + 1) * (1604 * m + 504) + 3500 * m + 2200)
          (encodeQuantumGates (compile m (CFAG.cfDenomCleanG (σ 0) (σ 1) (σ 2) (σ 3) (σ 5) (σ 6)).reverse)) at hr
        rw [h0, h1, h2, h3, h5, h6] at hr
        exact runs_liftStmtRS_preserve (by decide : 37 ≤ 61) hr
    have hZ := zeroCfFrame61_spec (m := m) (w := w) ρ pos hz
      (by omega) (by omega) (by omega) hTm (by omega)
    have hseq := runs_seq hL (runs_seq hBody hZ)
    simpa only [List.nil_append, List.append_nil] using hseq
  -- Helper for shorHalfGcdCleanG call
  have hShgCall : Runs w
      (.seq loadShgCall61
        (.seq (liftStmtRS (by decide : 49 ≤ 61) (emitShorHalfGcd49 rev))
          zeroShgCall61))
      ρ pos ρ pos
      ((130 * m + 100) + (shorHalfGcdCost (ρ 55) m + (30 * m + 30)))
      (encodeQuantumGates (compile m
        (if rev then (shorHalfGcdCleanG (ρ 50) (ρ 51) (ρ 57) (ρ 54) (ρ 55) (ρ 57 + (ρ 55 + 1))).reverse
         else shorHalfGcdCleanG (ρ 50) (ρ 51) (ρ 57) (ρ 54) (ρ 55) (ρ 57 + (ρ 55 + 1))))) := by
    have hL := loadShgCall61_spec (m := m) (w := w) ρ pos hz
      (by omega) (by omega) (by omega) (by omega) (by omega)
    set σ := shgCallRegs61 ρ
    have h38 : σ 38 = ρ 50 := by simp [σ, shgCallRegs61, setR_other, setR_same]
    have h39 : σ 39 = ρ 51 := by simp [σ, shgCallRegs61, setR_other, setR_same]
    have h40 : σ 40 = ρ 57 := by simp [σ, shgCallRegs61, setR_other, setR_same]
    have h41 : σ 41 = ρ 54 := by simp [σ, shgCallRegs61, setR_other, setR_same]
    have h42 : σ 42 = ρ 55 := by simp [σ, shgCallRegs61, setR_other, setR_same]
    have h43 : σ 43 = ρ 57 + (ρ 55 + 1) := by simp [σ, shgCallRegs61, setR_same]
    have hz49 : TopZero49_6 (fun i : Fin 50 => σ (liftRegRS (by decide : 49 ≤ 61) i)) := by
      intro i hi; change σ ⟨i.val, by omega⟩ = 0
      dsimp only [σ]; rw [shgCallRegs61_other ρ ⟨i.val, by omega⟩ hi]
      exact hz ⟨i.val, by omega⟩ (Or.inl (by dsimp; omega))
    have hBody' := emitShorHalfGcd49_spec (m := m) (w := w) rev
      (fun i : Fin 50 => σ (liftRegRS (by decide : 49 ≤ 61) i)) pos hz49
      (by change σ 38 + (σ 42 + 1) ≤ m; omega)
      (by change σ 39 + (σ 42 + 1) ≤ m; omega)
      (by change σ 40 + (σ 42 + 1) ≤ m; omega)
      (by change σ 41 + (σ 42 + 1) ≤ m; omega)
      (by change σ 43 + shorHalfGcdSize (σ 42) ≤ m; rw [h43, h42]; omega)
      (by unfold Out at hMP ⊢; change σ 38 + (σ 42 + 1) ≤ σ 43 ∨ σ 43 + shorHalfGcdSize (σ 42) ≤ σ 38; rw [h38, h42, h43]; omega)
      (by unfold Out at hAP ⊢; change σ 39 + (σ 42 + 1) ≤ σ 43 ∨ σ 43 + shorHalfGcdSize (σ 42) ≤ σ 39; rw [h39, h42, h43]; omega)
      (by unfold Out; change σ 40 + (σ 42 + 1) ≤ σ 43 ∨ σ 43 + shorHalfGcdSize (σ 42) ≤ σ 40; rw [h40, h42, h43]; omega)
      (by unfold Out at hGP ⊢; change σ 41 + (σ 42 + 1) ≤ σ 43 ∨ σ 43 + shorHalfGcdSize (σ 42) ≤ σ 41; rw [h41, h42, h43]; omega)
    change Runs w (emitShorHalfGcd49 rev) _ pos _ pos (shorHalfGcdCost (σ 42) m)
      (encodeQuantumGates (compile m
        (if rev then (shorHalfGcdCleanG (σ 38) (σ 39) (σ 40) (σ 41) (σ 42) (σ 43)).reverse
         else shorHalfGcdCleanG (σ 38) (σ 39) (σ 40) (σ 41) (σ 42) (σ 43)))) at hBody'
    rw [h38, h39, h40, h41, h42, h43] at hBody'
    have hBody := runs_liftStmtRS_preserve (by decide : 49 ≤ 61) hBody'
    have hZ := zeroShgCall61_spec (m := m) (w := w) ρ pos hz
      (by omega) (by omega) (by omega) (by omega)
    have hseq := runs_seq hL (runs_seq hBody hZ)
    simpa only [List.nil_append, List.append_nil] using hseq
  have hAll := runs_seq hCfCall (runs_seq hShgCall hCfCall)
  have hOut :
      encodeQuantumGates (compile m
        (if rev then (CFAG.cfDenomCleanG (ρ 52) (ρ 53) (ρ 57) (ρ 55) (ρ 56) (ρ 57 + (ρ 55 + 1))).reverse
         else CFAG.cfDenomCleanG (ρ 52) (ρ 53) (ρ 57) (ρ 55) (ρ 56) (ρ 57 + (ρ 55 + 1)))) ++
      (encodeQuantumGates (compile m
        (if rev then (shorHalfGcdCleanG (ρ 50) (ρ 51) (ρ 57) (ρ 54) (ρ 55) (ρ 57 + (ρ 55 + 1))).reverse
         else shorHalfGcdCleanG (ρ 50) (ρ 51) (ρ 57) (ρ 54) (ρ 55) (ρ 57 + (ρ 55 + 1)))) ++
      encodeQuantumGates (compile m
        (if rev then (CFAG.cfDenomCleanG (ρ 52) (ρ 53) (ρ 57) (ρ 55) (ρ 56) (ρ 57 + (ρ 55 + 1))).reverse
         else CFAG.cfDenomCleanG (ρ 52) (ρ 53) (ρ 57) (ρ 55) (ρ 56) (ρ 57 + (ρ 55 + 1))))) =
      encodeQuantumGates (compile m
        (if rev then (cfCandCleanG (ρ 50) (ρ 51) (ρ 52) (ρ 53) (ρ 54) (ρ 55) (ρ 56) (ρ 57)).reverse
         else cfCandCleanG (ρ 50) (ρ 51) (ρ 52) (ρ 53) (ρ 54) (ρ 55) (ρ 56) (ρ 57))) := by
    cases rev <;> simp only [Bool.false_eq_true, ↓reduceIte, cfCandCleanG, List.reverse_append,
      List.append_assoc, enc_app]
  rw [hOut] at hAll
  refine runs_mono ?_ hAll
  unfold cfCandCost
  omega


/-! ## 6. `emitScanNthRoots77`, `emitScanCFCands77`, `emitFindSplitDivisor77` (`Stmt 77`) -/

/-- Entry/exit invariant for 8-argument `Stmt 77` emitters (args in `62..69`: `Mb Ab Qb Cb OutD w T p`). -/
def TopZero77_8 (ρ : Regs 77) : Prop :=
  ∀ i : Fin 78, (i.val < 62 ∨ 70 ≤ i.val) → ρ i = 0

/-- Loop invariant during `emitScanNthRoots77` / `emitScanCFCands77` (args `62..69`, loop regs `70, 71`). -/
private def LoopZero77 (ρ : Regs 77) : Prop :=
  ∀ i : Fin 78, (i.val < 62 ∨ 72 ≤ i.val) → ρ i = 0

private theorem nrSize_mono (W : Nat) {e1 e2 : Nat} (h : e1 ≤ e2) :
    PrimePowerAG.nrSize W e1 ≤ PrimePowerAG.nrSize W e2 := by
  unfold PrimePowerAG.nrSize PrimePowerAG.cpLeSize PrimePowerAG.cpChainSize
  have hm := Nat.mul_le_mul_right (W + 2) (Nat.add_le_add_right h 1)
  omega

private theorem cpAtCost_mono (W : Nat) {e1 e2 m : Nat} (h : e1 ≤ e2) :
    cpAtCost W e1 m ≤ cpAtCost W e2 m := by
  unfold cpAtCost
  have hm := Nat.mul_le_mul_right
    (W * (W * (10368 * m + 3100) + 24700 * m + 13800) + 4800 * m + 2000)
    (Nat.add_le_add_right h 1)
  omega

private theorem fsd_sub_eq (w T p : Nat) :
    p + fsdOffSub w T = p + 7 * w + T + 9 := by
  unfold fsdOffSub fsdFlagsSize; omega

private theorem fsd_db_eq (w p : Nat) : p + fsdOffDb w = p + 4 * w + 4 := by
  unfold fsdOffDb; omega

private theorem fsd_gb_eq (w p : Nat) : p + fsdOffGb w = p + 5 * w + 5 := by
  unfold fsdOffGb; omega

private theorem fsd_fl_eq (w p : Nat) : p + fsdOffFlags w = p + 6 * w + 6 := by
  unfold fsdOffFlags; omega

/-- Helper: load `0..4` = `(Mb, gb, w+1, k, sub)` from `62, 67, 68, 69, 71` using scratch `72`. -/
private def loadNrCall77 : Stmt 77 :=
  .seq (addCopies 62 0 72 1)
  (.seq (addCopies 69 1 72 1)
  (.seq (addCopies 67 1 72 5)
  (.seq (addIncs 1 5)
  (.seq (addCopies 67 2 72 1)
  (.seq (.inc 2)
  (.seq (addCopies 71 3 72 1)
  (.seq (addCopies 69 4 72 1)
  (.seq (addCopies 67 4 72 7)
  (.seq (addCopies 68 4 72 1)
        (addIncs 4 9))))))))))

private def zeroNrCall77 : Stmt 77 :=
  .seq (zeroReg 0) (.seq (zeroReg 1) (.seq (zeroReg 2) (.seq (zeroReg 3) (zeroReg 4))))

private def nrCallRegs77 (ρ : Regs 77) : Regs 77 :=
  setR (setR (setR (setR (setR ρ
    0 (ρ 62))
    1 (ρ 69 + fsdOffGb (ρ 67)))
    2 (ρ 67 + 1))
    3 (ρ 71))
    4 (ρ 69 + fsdOffSub (ρ 67) (ρ 68))

private theorem nrCallRegs77_ge5 (ρ : Regs 77) (i : Fin 78) (hi : 5 ≤ i.val) :
    nrCallRegs77 ρ i = ρ i := by
  unfold nrCallRegs77
  rw [setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 4 by omega)),
      setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 3 by omega)),
      setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 2 by omega)),
      setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 1 by omega)),
      setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 0 by omega))]

private theorem loadNrCall77_spec {m : Nat} {w : List OutSym} (ρ : Regs 77) (pos : Nat)
    (hz : LoopZero77 ρ)
    (h62 : ρ 62 ≤ m) (h67 : ρ 67 ≤ m) (h68 : ρ 68 ≤ m) (h69 : ρ 69 ≤ m) (h71 : ρ 71 ≤ m) :
    Runs w loadNrCall77 ρ pos (nrCallRegs77 ρ) pos (340 * m + 250) [] := by
  have hz72 : ρ 72 = 0 := hz 72 (Or.inr (by decide))
  have s0 := addCopies_spec (w := w) (62 : Fin 78) 0 72 (by decide) (by decide) (by decide) 1 ρ pos hz72
  set ρ0 := setR ρ 0 (ρ 0 + 1 * ρ 62)
  have s1 := addCopies_spec (w := w) (69 : Fin 78) 1 72 (by decide) (by decide) (by decide) 1 ρ0 pos (by simp [ρ0, setR_other, hz72])
  set ρ1 := setR ρ0 1 (ρ0 1 + 1 * ρ0 69)
  have s2 := addCopies_spec (w := w) (67 : Fin 78) 1 72 (by decide) (by decide) (by decide) 5 ρ1 pos (by simp [ρ1, ρ0, setR_other, hz72])
  set ρ2 := setR ρ1 1 (ρ1 1 + 5 * ρ1 67)
  have s3 := addIncs_spec (w := w) (1 : Fin 78) 5 ρ2 pos
  set ρ3 := setR ρ2 1 (ρ2 1 + 5)
  have s4 := addCopies_spec (w := w) (67 : Fin 78) 2 72 (by decide) (by decide) (by decide) 1 ρ3 pos (by simp [ρ3, ρ2, ρ1, ρ0, setR_other, hz72])
  set ρ4 := setR ρ3 2 (ρ3 2 + 1 * ρ3 67)
  have s5 := runs_inc (w := w) (2 : Fin 78) ρ4 pos
  set ρ5 := setR ρ4 2 (ρ4 2 + 1)
  have s6 := addCopies_spec (w := w) (71 : Fin 78) 3 72 (by decide) (by decide) (by decide) 1 ρ5 pos (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz72])
  set ρ6 := setR ρ5 3 (ρ5 3 + 1 * ρ5 71)
  have s7 := addCopies_spec (w := w) (69 : Fin 78) 4 72 (by decide) (by decide) (by decide) 1 ρ6 pos (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz72])
  set ρ7 := setR ρ6 4 (ρ6 4 + 1 * ρ6 69)
  have s8 := addCopies_spec (w := w) (67 : Fin 78) 4 72 (by decide) (by decide) (by decide) 7 ρ7 pos (by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz72])
  set ρ8 := setR ρ7 4 (ρ7 4 + 7 * ρ7 67)
  have s9 := addCopies_spec (w := w) (68 : Fin 78) 4 72 (by decide) (by decide) (by decide) 1 ρ8 pos (by simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz72])
  set ρ9 := setR ρ8 4 (ρ8 4 + 1 * ρ8 68)
  have s10 := addIncs_spec (w := w) (4 : Fin 78) 9 ρ9 pos
  set ρ10 := setR ρ9 4 (ρ9 4 + 9)
  have hseq := runs_seq s0 (runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4
    (runs_seq s5 (runs_seq s6 (runs_seq s7 (runs_seq s8 (runs_seq s9 s10)))))))))
  simp only [List.nil_append] at hseq
  have hEq : ρ10 = nrCallRegs77 ρ := by
    funext i; rcases i with ⟨v, hv⟩
    have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ 5 ≤ v := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | hge
    · change ρ10 0 = nrCallRegs77 ρ 0; simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, nrCallRegs77, setR_other, setR_same, hz 0 (Or.inl (by decide))]
    · change ρ10 1 = nrCallRegs77 ρ 1; simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, nrCallRegs77, setR_other, setR_same, hz 1 (Or.inl (by decide)), fsd_gb_eq]
    · change ρ10 2 = nrCallRegs77 ρ 2; simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, nrCallRegs77, setR_other, setR_same, hz 2 (Or.inl (by decide))]
    · change ρ10 3 = nrCallRegs77 ρ 3; simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, nrCallRegs77, setR_other, setR_same, hz 3 (Or.inl (by decide))]
    · change ρ10 4 = nrCallRegs77 ρ 4; simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, nrCallRegs77, setR_other, setR_same, hz 4 (Or.inl (by decide)), fsd_sub_eq]
    · rw [nrCallRegs77_ge5 ρ ⟨v, hv⟩ hge]
      dsimp only [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0]
      rw [setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 4 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 4 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 4 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 4 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 3 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 2 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 2 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 1 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 1 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 1 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 0 by omega))]
  rw [hEq] at hseq
  refine runs_mono ?_ hseq
  have h1 : ρ0 69 = ρ 69 := by simp [ρ0, setR_other]
  have h2 : ρ1 67 = ρ 67 := by simp [ρ1, ρ0, setR_other]
  have h3 : ρ3 67 = ρ 67 := by simp [ρ3, ρ2, ρ1, ρ0, setR_other]
  have h4 : ρ5 71 = ρ 71 := by simp [ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other]
  have h5 : ρ6 69 = ρ 69 := by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other]
  have h6 : ρ7 67 = ρ 67 := by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other]
  have h7 : ρ8 68 = ρ 68 := by simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other]
  rw [h1, h2, h3, h4, h5, h6, h7]; omega

private theorem zeroNrCall77_spec {m : Nat} {w : List OutSym} (ρ : Regs 77) (pos : Nat)
    (hz : LoopZero77 ρ)
    (h62 : ρ 62 ≤ m) (hgb : ρ 69 + fsdOffGb (ρ 67) ≤ m) (hw1 : ρ 67 + 1 ≤ m)
    (h71 : ρ 71 ≤ m) (hsub : ρ 69 + fsdOffSub (ρ 67) (ρ 68) ≤ m) :
    Runs w zeroNrCall77 (nrCallRegs77 ρ) pos ρ pos (30 * m + 30) [] := by
  set σ := nrCallRegs77 ρ
  have s0 := zeroReg_spec (w := w) (0 : Fin 78) (ρ 62) σ pos (by simp [σ, nrCallRegs77, setR_other, setR_same])
  set ρ0 := setR σ 0 0
  have s1 := zeroReg_spec (w := w) (1 : Fin 78) (ρ 69 + fsdOffGb (ρ 67)) ρ0 pos (by simp [ρ0, σ, nrCallRegs77, setR_other, setR_same])
  set ρ1 := setR ρ0 1 0
  have s2 := zeroReg_spec (w := w) (2 : Fin 78) (ρ 67 + 1) ρ1 pos (by simp [ρ1, ρ0, σ, nrCallRegs77, setR_other, setR_same])
  set ρ2 := setR ρ1 2 0
  have s3 := zeroReg_spec (w := w) (3 : Fin 78) (ρ 71) ρ2 pos (by simp [ρ2, ρ1, ρ0, σ, nrCallRegs77, setR_other, setR_same])
  set ρ3 := setR ρ2 3 0
  have s4 := zeroReg_spec (w := w) (4 : Fin 78) (ρ 69 + fsdOffSub (ρ 67) (ρ 68)) ρ3 pos (by simp [ρ3, ρ2, ρ1, ρ0, σ, nrCallRegs77, setR_other, setR_same])
  set ρ4 := setR ρ3 4 0
  have hseq := runs_seq s0 (runs_seq s1 (runs_seq s2 (runs_seq s3 s4)))
  simp only [List.nil_append] at hseq
  have hEq : ρ4 = ρ := by
    funext i; rcases i with ⟨v, hv⟩
    have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ 5 ≤ v := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | hge
    · change ρ4 0 = ρ 0; simp [ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 0 (Or.inl (by decide))]
    · change ρ4 1 = ρ 1; simp [ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 1 (Or.inl (by decide))]
    · change ρ4 2 = ρ 2; simp [ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 2 (Or.inl (by decide))]
    · change ρ4 3 = ρ 3; simp [ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 3 (Or.inl (by decide))]
    · change ρ4 4 = ρ 4; simp [ρ4, ρ3, ρ2, ρ1, ρ0, setR_same, hz 4 (Or.inl (by decide))]
    · dsimp only [ρ4, ρ3, ρ2, ρ1, ρ0]
      rw [setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 4 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 3 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 2 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 1 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 0 by omega))]
      exact nrCallRegs77_ge5 ρ ⟨v, hv⟩ hge
  rw [hEq] at hseq
  exact runs_mono (by omega) hseq

/-- Helper: load `38..43` = `(Mb, db, gb, fl + addFl + (if addW then w else 0) + (if addIdx then ρ 71 else 0), w, sub)`. -/
private def loadTryCall77 (addFl : Nat) (addW addIdx : Bool) : Stmt 77 :=
  .seq (addCopies 62 38 72 1)
  (.seq (addCopies 69 39 72 1)
  (.seq (addCopies 67 39 72 4)
  (.seq (addIncs 39 4)
  (.seq (addCopies 69 40 72 1)
  (.seq (addCopies 67 40 72 5)
  (.seq (addIncs 40 5)
  (.seq (addCopies 69 41 72 1)
  (.seq (addCopies 67 41 72 (if addW then 7 else 6))
  (.seq (addIncs 41 (6 + addFl))
  (.seq (if addIdx then addCopies 71 41 72 1 else .skip)
  (.seq (addCopies 67 42 72 1)
  (.seq (addCopies 69 43 72 1)
  (.seq (addCopies 67 43 72 7)
  (.seq (addCopies 68 43 72 1)
        (addIncs 43 9)))))))))))))))

private def zeroTryCall77 : Stmt 77 :=
  .seq (zeroReg 38) (.seq (zeroReg 39) (.seq (zeroReg 40)
  (.seq (zeroReg 41) (.seq (zeroReg 42) (zeroReg 43)))))

private def tryCallRegs77 (addFl : Nat) (addW addIdx : Bool) (ρ : Regs 77) : Regs 77 :=
  setR (setR (setR (setR (setR (setR ρ
    38 (ρ 62))
    39 (ρ 69 + fsdOffDb (ρ 67)))
    40 (ρ 69 + fsdOffGb (ρ 67)))
    41 (ρ 69 + fsdOffFlags (ρ 67) + addFl + (if addW then ρ 67 else 0) + (if addIdx then ρ 71 else 0)))
    42 (ρ 67))
    43 (ρ 69 + fsdOffSub (ρ 67) (ρ 68))

private theorem tryCallRegs77_other (addFl : Nat) (addW addIdx : Bool) (ρ : Regs 77)
    (i : Fin 78) (hi : i.val < 38 ∨ 44 ≤ i.val) :
    tryCallRegs77 addFl addW addIdx ρ i = ρ i := by
  unfold tryCallRegs77
  rw [setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 43 by omega)),
      setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 42 by omega)),
      setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 41 by omega)),
      setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 40 by omega)),
      setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 39 by omega)),
      setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 38 by omega))]

private theorem loadTryCall77_spec {m : Nat} {w : List OutSym}
    (addFl : Nat) (addW addIdx : Bool) (hfl : addFl ≤ 4)
    (ρ : Regs 77) (pos : Nat) (hz : LoopZero77 ρ)
    (h62 : ρ 62 ≤ m) (h67 : ρ 67 ≤ m) (h68 : ρ 68 ≤ m) (h69 : ρ 69 ≤ m) (h71 : ρ 71 ≤ m) :
    Runs w (loadTryCall77 addFl addW addIdx) ρ pos (tryCallRegs77 addFl addW addIdx ρ) pos
      (640 * m + 450) [] := by
  have hz72 : ρ 72 = 0 := hz 72 (Or.inr (by decide))
  have s0 := addCopies_spec (w := w) (62 : Fin 78) 38 72 (by decide) (by decide) (by decide) 1 ρ pos hz72
  set ρ0 := setR ρ 38 (ρ 38 + 1 * ρ 62)
  have s1 := addCopies_spec (w := w) (69 : Fin 78) 39 72 (by decide) (by decide) (by decide) 1 ρ0 pos (by simp [ρ0, setR_other, hz72])
  set ρ1 := setR ρ0 39 (ρ0 39 + 1 * ρ0 69)
  have s2 := addCopies_spec (w := w) (67 : Fin 78) 39 72 (by decide) (by decide) (by decide) 4 ρ1 pos (by simp [ρ1, ρ0, setR_other, hz72])
  set ρ2 := setR ρ1 39 (ρ1 39 + 4 * ρ1 67)
  have s3 := addIncs_spec (w := w) (39 : Fin 78) 4 ρ2 pos
  set ρ3 := setR ρ2 39 (ρ2 39 + 4)
  have s4 := addCopies_spec (w := w) (69 : Fin 78) 40 72 (by decide) (by decide) (by decide) 1 ρ3 pos (by simp [ρ3, ρ2, ρ1, ρ0, setR_other, hz72])
  set ρ4 := setR ρ3 40 (ρ3 40 + 1 * ρ3 69)
  have s5 := addCopies_spec (w := w) (67 : Fin 78) 40 72 (by decide) (by decide) (by decide) 5 ρ4 pos (by simp [ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz72])
  set ρ5 := setR ρ4 40 (ρ4 40 + 5 * ρ4 67)
  have s6 := addIncs_spec (w := w) (40 : Fin 78) 5 ρ5 pos
  set ρ6 := setR ρ5 40 (ρ5 40 + 5)
  have s7 := addCopies_spec (w := w) (69 : Fin 78) 41 72 (by decide) (by decide) (by decide) 1 ρ6 pos (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz72])
  set ρ7 := setR ρ6 41 (ρ6 41 + 1 * ρ6 69)
  have s8 := addCopies_spec (w := w) (67 : Fin 78) 41 72 (by decide) (by decide) (by decide) (if addW then 7 else 6) ρ7 pos (by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz72])
  set ρ8 := setR ρ7 41 (ρ7 41 + (if addW then 7 else 6) * ρ7 67)
  have s9 := addIncs_spec (w := w) (41 : Fin 78) (6 + addFl) ρ8 pos
  set ρ9 := setR ρ8 41 (ρ8 41 + (6 + addFl))
  set ρ10 := setR ρ9 41 (ρ9 41 + (if addIdx then ρ9 71 else 0))
  have s10 : Runs w (if addIdx then addCopies 71 41 72 1 else .skip) ρ9 pos ρ10 pos (16 * m + 12) [] := by
    cases addIdx
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have heq : ρ10 = ρ9 := by
        funext i; dsimp only [ρ10]; by_cases h : i = 41
        · subst h; simp [setR_same]
        · simp [setR_other _ _ h]
      rw [heq]; exact ⟨0, by omega, Exec.skip ρ9 pos⟩
    · simp only [↓reduceIte]
      have h72 : ρ9 72 = 0 := by simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz72]
      have h71' : ρ9 71 = ρ 71 := by simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other]
      have ha := addCopies_spec (w := w) (71 : Fin 78) 41 72 (by decide) (by decide) (by decide) 1 ρ9 pos h72
      simp only [Nat.one_mul] at ha
      exact runs_mono (by rw [h71']; omega) ha
  have h10_72 : ρ10 72 = 0 := by simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz72]
  have s11 := addCopies_spec (w := w) (67 : Fin 78) 42 72 (by decide) (by decide) (by decide) 1 ρ10 pos h10_72
  set ρ11 := setR ρ10 42 (ρ10 42 + 1 * ρ10 67)
  have s12 := addCopies_spec (w := w) (69 : Fin 78) 43 72 (by decide) (by decide) (by decide) 1 ρ11 pos (by simp [ρ11, setR_other, h10_72])
  set ρ12 := setR ρ11 43 (ρ11 43 + 1 * ρ11 69)
  have s13 := addCopies_spec (w := w) (67 : Fin 78) 43 72 (by decide) (by decide) (by decide) 7 ρ12 pos (by simp [ρ12, ρ11, setR_other, h10_72])
  set ρ13 := setR ρ12 43 (ρ12 43 + 7 * ρ12 67)
  have s14 := addCopies_spec (w := w) (68 : Fin 78) 43 72 (by decide) (by decide) (by decide) 1 ρ13 pos (by simp [ρ13, ρ12, ρ11, setR_other, h10_72])
  set ρ14 := setR ρ13 43 (ρ13 43 + 1 * ρ13 68)
  have s15 := addIncs_spec (w := w) (43 : Fin 78) 9 ρ14 pos
  set ρ15 := setR ρ14 43 (ρ14 43 + 9)
  have hseq := runs_seq s0 (runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5
    (runs_seq s6 (runs_seq s7 (runs_seq s8 (runs_seq s9 (runs_seq s10 (runs_seq s11
    (runs_seq s12 (runs_seq s13 (runs_seq s14 s15))))))))))))))
  simp only [List.nil_append] at hseq
  have hEq : ρ15 = tryCallRegs77 addFl addW addIdx ρ := by
    funext i; rcases i with ⟨v, hv⟩
    have : v = 38 ∨ v = 39 ∨ v = 40 ∨ v = 41 ∨ v = 42 ∨ v = 43 ∨ (v < 38 ∨ 44 ≤ v) := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | hoth
    · change ρ15 38 = tryCallRegs77 addFl addW addIdx ρ 38
      simp [ρ15, ρ14, ρ13, ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, tryCallRegs77, setR_other, setR_same, hz 38 (Or.inl (by decide))]
    · change ρ15 39 = tryCallRegs77 addFl addW addIdx ρ 39
      simp [ρ15, ρ14, ρ13, ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, tryCallRegs77, setR_other, setR_same, hz 39 (Or.inl (by decide)), fsd_db_eq]
    · change ρ15 40 = tryCallRegs77 addFl addW addIdx ρ 40
      simp [ρ15, ρ14, ρ13, ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, tryCallRegs77, setR_other, setR_same, hz 40 (Or.inl (by decide)), fsd_gb_eq]
    · change ρ15 41 = tryCallRegs77 addFl addW addIdx ρ 41
      simp [ρ15, ρ14, ρ13, ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, tryCallRegs77, setR_other, setR_same, hz 41 (Or.inl (by decide)), fsd_fl_eq]
      cases addW <;> cases addIdx <;> simp <;> omega
    · change ρ15 42 = tryCallRegs77 addFl addW addIdx ρ 42
      simp [ρ15, ρ14, ρ13, ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, tryCallRegs77, setR_other, setR_same, hz 42 (Or.inl (by decide))]
    · change ρ15 43 = tryCallRegs77 addFl addW addIdx ρ 43
      simp [ρ15, ρ14, ρ13, ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, tryCallRegs77, setR_other, setR_same, hz 43 (Or.inl (by decide)), fsd_sub_eq]
    · rw [tryCallRegs77_other addFl addW addIdx ρ ⟨v, hv⟩ hoth]
      dsimp only [ρ15, ρ14, ρ13, ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0]
      rw [setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 43 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 43 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 43 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 43 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 42 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 41 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 41 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 41 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 41 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 40 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 40 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 40 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 39 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 39 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 39 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 38 by omega))]
  rw [hEq] at hseq
  refine runs_mono ?_ hseq
  have ha : ρ0 69 = ρ 69 := by simp [ρ0, setR_other]
  have hb : ρ1 67 = ρ 67 := by simp [ρ1, ρ0, setR_other]
  have hc : ρ3 69 = ρ 69 := by simp [ρ3, ρ2, ρ1, ρ0, setR_other]
  have hd : ρ4 67 = ρ 67 := by simp [ρ4, ρ3, ρ2, ρ1, ρ0, setR_other]
  have he : ρ6 69 = ρ 69 := by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other]
  have hf : ρ7 67 = ρ 67 := by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other]
  have hg : ρ10 67 = ρ 67 := by simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other]
  have hh : ρ11 69 = ρ 69 := by simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other]
  have hi : ρ12 67 = ρ 67 := by simp [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other]
  have hj : ρ13 68 = ρ 68 := by simp [ρ13, ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other]
  rw [ha, hb, hc, hd, he, hf, hg, hh, hi, hj]
  cases addW <;> simp <;> omega

private theorem zeroTryCall77_spec {m : Nat} {w : List OutSym}
    (addFl : Nat) (addW addIdx : Bool) (ρ : Regs 77) (pos : Nat) (hz : LoopZero77 ρ)
    (h62 : ρ 62 ≤ m) (hdb : ρ 69 + fsdOffDb (ρ 67) ≤ m) (hgb : ρ 69 + fsdOffGb (ρ 67) ≤ m)
    (hfl : ρ 69 + fsdOffFlags (ρ 67) + addFl + (if addW then ρ 67 else 0) + (if addIdx then ρ 71 else 0) ≤ m)
    (h67 : ρ 67 ≤ m) (hsub : ρ 69 + fsdOffSub (ρ 67) (ρ 68) ≤ m) :
    Runs w zeroTryCall77 (tryCallRegs77 addFl addW addIdx ρ) pos ρ pos (40 * m + 30) [] := by
  set σ := tryCallRegs77 addFl addW addIdx ρ
  have s0 := zeroReg_spec (w := w) (38 : Fin 78) (ρ 62) σ pos (by simp [σ, tryCallRegs77, setR_other, setR_same])
  set ρ0 := setR σ 38 0
  have s1 := zeroReg_spec (w := w) (39 : Fin 78) (ρ 69 + fsdOffDb (ρ 67)) ρ0 pos (by simp [ρ0, σ, tryCallRegs77, setR_other, setR_same])
  set ρ1 := setR ρ0 39 0
  have s2 := zeroReg_spec (w := w) (40 : Fin 78) (ρ 69 + fsdOffGb (ρ 67)) ρ1 pos (by simp [ρ1, ρ0, σ, tryCallRegs77, setR_other, setR_same])
  set ρ2 := setR ρ1 40 0
  have s3 := zeroReg_spec (w := w) (41 : Fin 78) (ρ 69 + fsdOffFlags (ρ 67) + addFl + (if addW then ρ 67 else 0) + (if addIdx then ρ 71 else 0)) ρ2 pos (by simp [ρ2, ρ1, ρ0, σ, tryCallRegs77, setR_other, setR_same])
  set ρ3 := setR ρ2 41 0
  have s4 := zeroReg_spec (w := w) (42 : Fin 78) (ρ 67) ρ3 pos (by simp [ρ3, ρ2, ρ1, ρ0, σ, tryCallRegs77, setR_other, setR_same])
  set ρ4 := setR ρ3 42 0
  have s5 := zeroReg_spec (w := w) (43 : Fin 78) (ρ 69 + fsdOffSub (ρ 67) (ρ 68)) ρ4 pos (by simp [ρ4, ρ3, ρ2, ρ1, ρ0, σ, tryCallRegs77, setR_other, setR_same])
  set ρ5 := setR ρ4 43 0
  have hseq := runs_seq s0 (runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 s5))))
  simp only [List.nil_append] at hseq
  have hEq : ρ5 = ρ := by
    funext i; rcases i with ⟨v, hv⟩
    have : v = 38 ∨ v = 39 ∨ v = 40 ∨ v = 41 ∨ v = 42 ∨ v = 43 ∨ (v < 38 ∨ 44 ≤ v) := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | hoth
    · change ρ5 38 = ρ 38; simp [ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 38 (Or.inl (by decide))]
    · change ρ5 39 = ρ 39; simp [ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 39 (Or.inl (by decide))]
    · change ρ5 40 = ρ 40; simp [ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 40 (Or.inl (by decide))]
    · change ρ5 41 = ρ 41; simp [ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 41 (Or.inl (by decide))]
    · change ρ5 42 = ρ 42; simp [ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 42 (Or.inl (by decide))]
    · change ρ5 43 = ρ 43; simp [ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_same, hz 43 (Or.inl (by decide))]
    · dsimp only [ρ5, ρ4, ρ3, ρ2, ρ1, ρ0]
      rw [setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 43 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 42 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 41 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 40 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 39 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 38 by omega))]
      exact tryCallRegs77_other addFl addW addIdx ρ ⟨v, hv⟩ hoth
  rw [hEq] at hseq
  exact runs_mono (by omega) hseq

/-- One `scanNthRootsG` iteration for `k = ρ 71` (`Stmt 77`). -/
private def emitNrStep77 (rev : Bool) : Stmt 77 :=
  .seq (.seq loadNrCall77 (.seq (liftStmtRS (by decide : 61 ≤ 77) (emitNthRootCleanAt61 0 1 2 3 4)) zeroNrCall77))
  (.seq (.seq (loadTryCall77 2 false true) (.seq (liftStmtRS (by decide : 49 ≤ 77) (emitTryCandStep49 rev)) zeroTryCall77))
        (.seq loadNrCall77 (.seq (liftStmtRS (by decide : 61 ≤ 77) (emitNthRootCleanRevAt61 0 1 2 3 4)) zeroNrCall77)))

def nrStepCost (ww m : Nat) : Nat :=
  2 * (2 * (ww + 1) * (cpAtCost (ww + 1) ww m + 1000 * m + 350) + 400 * m + 250) +
  tryCandCost ww m + 1500 * m + 1100

private theorem emitNrStep77_spec {m : Nat} {w : List OutSym} (rev : Bool)
    (ρ : Regs 77) (pos : Nat) (hz : LoopZero77 ρ) (hw : 1 ≤ ρ 67)
    (hk : ρ 71 ≤ ρ 67)
    (hMm : ρ 62 + (ρ 67 + 1) ≤ m)
    (hPm : ρ 69 + findSplitDivisorSize (ρ 67) (ρ 68) ≤ m)
    (hMP : Out (ρ 62) (ρ 67 + 1) (ρ 69) (findSplitDivisorSize (ρ 67) (ρ 68))) :
    Runs w (emitNrStep77 rev) ρ pos ρ pos (nrStepCost (ρ 67) m)
      (encodeQuantumGates (compile m
        (let db := ρ 69 + fsdOffDb (ρ 67)
         let gb := ρ 69 + fsdOffGb (ρ 67)
         let fl := ρ 69 + fsdOffFlags (ρ 67)
         let sub := ρ 69 + fsdOffSub (ρ 67) (ρ 68)
         PrimePowerAG.nthRootCleanG (ρ 62) gb (ρ 67 + 1) (ρ 71) sub ++
         (if rev then (tryCandStepG (ρ 62) db gb (fl + 2 + ρ 71) (ρ 67) sub).reverse
          else tryCandStepG (ρ 62) db gb (fl + 2 + ρ 71) (ρ 67) sub) ++
         (PrimePowerAG.nthRootCleanG (ρ 62) gb (ρ 67 + 1) (ρ 71) sub).reverse))) := by
  have hfsd : findSplitDivisorSize (ρ 67) (ρ 68) =
      fsdOffSub (ρ 67) (ρ 68) + (clampPairSize (ρ 67) + gcdSize (ρ 67) +
      PrimePowerAG.nrSize (ρ 67 + 1) (ρ 67) + cfCandSize (ρ 67) (ρ 68) + tryCandSize (ρ 67)) := rfl
  have hnr_le : PrimePowerAG.nrSize (ρ 67 + 1) (ρ 71) ≤ PrimePowerAG.nrSize (ρ 67 + 1) (ρ 67) :=
    nrSize_mono (ρ 67 + 1) hk
  have hcp_le : cpAtCost (ρ 67 + 1) (ρ 71) m ≤ cpAtCost (ρ 67 + 1) (ρ 67) m :=
    cpAtCost_mono (ρ 67 + 1) hk
  have hsub_eq := fsd_sub_eq (ρ 67) (ρ 68) (ρ 69)
  have hdb_eq := fsd_db_eq (ρ 67) (ρ 69)
  have hgb_eq := fsd_gb_eq (ρ 67) (ρ 69)
  have hfl_eq := fsd_fl_eq (ρ 67) (ρ 69)
  have hNrCall : ∀ (isRev : Bool),
      Runs w (.seq loadNrCall77 (.seq (liftStmtRS (by decide : 61 ≤ 77)
          (if isRev then emitNthRootCleanRevAt61 0 1 2 3 4 else emitNthRootCleanAt61 0 1 2 3 4)) zeroNrCall77))
        ρ pos ρ pos
        ((340 * m + 250) + ((2 * (ρ 67 + 1) * (cpAtCost (ρ 67 + 1) (ρ 67) m + 1000 * m + 350) + 400 * m + 250) + (30 * m + 30)))
        (encodeQuantumGates (compile m
          (if isRev then (PrimePowerAG.nthRootCleanG (ρ 62) (ρ 69 + fsdOffGb (ρ 67)) (ρ 67 + 1) (ρ 71) (ρ 69 + fsdOffSub (ρ 67) (ρ 68))).reverse
           else PrimePowerAG.nthRootCleanG (ρ 62) (ρ 69 + fsdOffGb (ρ 67)) (ρ 67 + 1) (ρ 71) (ρ 69 + fsdOffSub (ρ 67) (ρ 68))))) := by
    intro isRev
    have hL := loadNrCall77_spec (m := m) (w := w) ρ pos hz (by omega) (by omega) (by omega) (by omega) (by omega)
    set σ := nrCallRegs77 ρ
    have h0 : σ 0 = ρ 62 := by simp [σ, nrCallRegs77, setR_other, setR_same]
    have h1 : σ 1 = ρ 69 + fsdOffGb (ρ 67) := by simp [σ, nrCallRegs77, setR_other, setR_same]
    have h2 : σ 2 = ρ 67 + 1 := by simp [σ, nrCallRegs77, setR_other, setR_same]
    have h3 : σ 3 = ρ 71 := by simp [σ, nrCallRegs77, setR_other, setR_same]
    have h4 : σ 4 = ρ 69 + fsdOffSub (ρ 67) (ρ 68) := by simp [σ, nrCallRegs77, setR_same]
    have hz12 : ZeroFrom 12 (fun i : Fin 62 => σ (liftRegRS (by decide : 61 ≤ 77) i)) := by
      intro i hi; change σ ⟨i.val, by omega⟩ = 0
      dsimp only [σ]; rw [nrCallRegs77_ge5 ρ ⟨i.val, by omega⟩ (by dsimp; omega)]
      exact hz ⟨i.val, by omega⟩ (Or.inl (by dsimp; omega))
    have hB : Runs w (liftStmtRS (by decide : 61 ≤ 77)
          (if isRev then emitNthRootCleanRevAt61 0 1 2 3 4 else emitNthRootCleanAt61 0 1 2 3 4))
        σ pos σ pos
        (2 * (ρ 67 + 1) * (cpAtCost (ρ 67 + 1) (ρ 67) m + 1000 * m + 350) + 400 * m + 250)
        (encodeQuantumGates (compile m
          (if isRev then (PrimePowerAG.nthRootCleanG (ρ 62) (ρ 69 + fsdOffGb (ρ 67)) (ρ 67 + 1) (ρ 71) (ρ 69 + fsdOffSub (ρ 67) (ρ 68))).reverse
           else PrimePowerAG.nthRootCleanG (ρ 62) (ρ 69 + fsdOffGb (ρ 67)) (ρ 67 + 1) (ρ 71) (ρ 69 + fsdOffSub (ρ 67) (ρ 68))))) := by
      have hcost : 2 * (ρ 67 + 1) * (cpAtCost (ρ 67 + 1) (ρ 71) m + 1000 * m + 350) + 400 * m + 250 ≤
          2 * (ρ 67 + 1) * (cpAtCost (ρ 67 + 1) (ρ 67) m + 1000 * m + 350) + 400 * m + 250 := by
        refine Nat.add_le_add_right (Nat.add_le_add_right ?_ _) _
        exact Nat.mul_le_mul_left (2 * (ρ 67 + 1)) (Nat.add_le_add_right (Nat.add_le_add_right hcp_le _) _)
      cases isRev
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hr := emitNthRootCleanAt61_spec (m := m) (w := w) 0 1 2 3 4
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (fun i => σ (liftRegRS (by decide : 61 ≤ 77) i)) pos hz12
          (by change 1 ≤ σ 2; omega)
          (by change σ 0 + σ 2 ≤ m; omega) (by change σ 1 + σ 2 ≤ m; omega)
          (by change σ 4 + PrimePowerAG.nrSize (σ 2) (σ 3) ≤ m; rw [h4, h2, h3]; omega)
          (by unfold Out at hMP ⊢; change σ 0 + σ 2 ≤ σ 4 ∨ σ 4 + PrimePowerAG.nrSize (σ 2) (σ 3) ≤ σ 0; rw [h0, h2, h3, h4]; omega)
          (by unfold Out; change σ 1 + σ 2 ≤ σ 4 ∨ σ 4 + PrimePowerAG.nrSize (σ 2) (σ 3) ≤ σ 1; rw [h1, h2, h4]; omega)
        change Runs w (emitNthRootCleanAt61 0 1 2 3 4) _ pos _ pos
          (2 * σ 2 * (cpAtCost (σ 2) (σ 3) m + 1000 * m + 350) + 400 * m + 250)
          (encodeQuantumGates (compile m (PrimePowerAG.nthRootCleanG (σ 0) (σ 1) (σ 2) (σ 3) (σ 4)))) at hr
        rw [h0, h1, h2, h3, h4] at hr
        exact runs_mono hcost (runs_liftStmtRS_preserve (by decide : 61 ≤ 77) hr)
      · simp only [↓reduceIte]
        have hr := emitNthRootCleanRevAt61_spec (m := m) (w := w) 0 1 2 3 4
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (fun i => σ (liftRegRS (by decide : 61 ≤ 77) i)) pos hz12
          (by change 1 ≤ σ 2; omega)
          (by change σ 0 + σ 2 ≤ m; omega) (by change σ 1 + σ 2 ≤ m; omega)
          (by change σ 4 + PrimePowerAG.nrSize (σ 2) (σ 3) ≤ m; rw [h4, h2, h3]; omega)
          (by unfold Out at hMP ⊢; change σ 0 + σ 2 ≤ σ 4 ∨ σ 4 + PrimePowerAG.nrSize (σ 2) (σ 3) ≤ σ 0; rw [h0, h2, h3, h4]; omega)
          (by unfold Out; change σ 1 + σ 2 ≤ σ 4 ∨ σ 4 + PrimePowerAG.nrSize (σ 2) (σ 3) ≤ σ 1; rw [h1, h2, h4]; omega)
        change Runs w (emitNthRootCleanRevAt61 0 1 2 3 4) _ pos _ pos
          (2 * σ 2 * (cpAtCost (σ 2) (σ 3) m + 1000 * m + 350) + 400 * m + 250)
          (encodeQuantumGates (compile m (PrimePowerAG.nthRootCleanG (σ 0) (σ 1) (σ 2) (σ 3) (σ 4)).reverse)) at hr
        rw [h0, h1, h2, h3, h4] at hr
        exact runs_mono hcost (runs_liftStmtRS_preserve (by decide : 61 ≤ 77) hr)
    have hZ := zeroNrCall77_spec (m := m) (w := w) ρ pos hz (by omega) (by omega) (by omega) (by omega) (by omega)
    simpa only [List.nil_append, List.append_nil] using runs_seq hL (runs_seq hB hZ)
  have hTry : Runs w
      (.seq (loadTryCall77 2 false true) (.seq (liftStmtRS (by decide : 49 ≤ 77) (emitTryCandStep49 rev)) zeroTryCall77))
      ρ pos ρ pos
      ((640 * m + 450) + (tryCandCost (ρ 67) m + (40 * m + 30)))
      (encodeQuantumGates (compile m
        (if rev then (tryCandStepG (ρ 62) (ρ 69 + fsdOffDb (ρ 67)) (ρ 69 + fsdOffGb (ρ 67))
            (ρ 69 + fsdOffFlags (ρ 67) + 2 + ρ 71) (ρ 67) (ρ 69 + fsdOffSub (ρ 67) (ρ 68))).reverse
         else tryCandStepG (ρ 62) (ρ 69 + fsdOffDb (ρ 67)) (ρ 69 + fsdOffGb (ρ 67))
            (ρ 69 + fsdOffFlags (ρ 67) + 2 + ρ 71) (ρ 67) (ρ 69 + fsdOffSub (ρ 67) (ρ 68))))) := by
    have hL := loadTryCall77_spec (m := m) (w := w) 2 false true (by decide) ρ pos hz
      (by omega) (by omega) (by omega) (by omega) (by omega)
    set σ := tryCallRegs77 2 false true ρ
    have h38 : σ 38 = ρ 62 := by simp [σ, tryCallRegs77, setR_other, setR_same]
    have h39 : σ 39 = ρ 69 + fsdOffDb (ρ 67) := by simp [σ, tryCallRegs77, setR_other, setR_same]
    have h40 : σ 40 = ρ 69 + fsdOffGb (ρ 67) := by simp [σ, tryCallRegs77, setR_other, setR_same]
    have h41 : σ 41 = ρ 69 + fsdOffFlags (ρ 67) + 2 + ρ 71 := by simp [σ, tryCallRegs77, setR_other, setR_same]
    have h42 : σ 42 = ρ 67 := by simp [σ, tryCallRegs77, setR_other, setR_same]
    have h43 : σ 43 = ρ 69 + fsdOffSub (ρ 67) (ρ 68) := by simp [σ, tryCallRegs77, setR_same]
    have hz49 : TopZero49_6 (fun i : Fin 50 => σ (liftRegRS (by decide : 49 ≤ 77) i)) := by
      intro i hi; change σ ⟨i.val, by omega⟩ = 0
      dsimp only [σ]; rw [tryCallRegs77_other 2 false true ρ ⟨i.val, by omega⟩ hi]
      exact hz ⟨i.val, by omega⟩ (Or.inl (by dsimp; omega))
    have hB' := emitTryCandStep49_spec (m := m) (w := w) rev
      (fun i : Fin 50 => σ (liftRegRS (by decide : 49 ≤ 77) i)) pos hz49
      (by change 1 ≤ σ 42; omega)
      (by change σ 38 + (σ 42 + 1) ≤ m; omega)
      (by change σ 39 + (σ 42 + 1) ≤ m; omega)
      (by change σ 40 + (σ 42 + 1) ≤ m; omega)
      (by change σ 41 < m; omega)
      (by change σ 43 + tryCandSize (σ 42) ≤ m; rw [h43, h42]; omega)
      (by unfold Out at hMP ⊢; change σ 38 + (σ 42 + 1) ≤ σ 43 ∨ σ 43 + tryCandSize (σ 42) ≤ σ 38; rw [h38, h42, h43]; omega)
      (by unfold Out; change σ 39 + (σ 42 + 1) ≤ σ 43 ∨ σ 43 + tryCandSize (σ 42) ≤ σ 39; rw [h39, h42, h43]; omega)
      (by unfold Out; change σ 40 + (σ 42 + 1) ≤ σ 43 ∨ σ 43 + tryCandSize (σ 42) ≤ σ 40; rw [h40, h42, h43]; omega)
      (by change σ 41 < σ 43 ∨ σ 43 + tryCandSize (σ 42) ≤ σ 41; rw [h41, h43]; omega)
      (by change σ 39 + (σ 42 + 1) ≤ σ 40 ∨ σ 40 + (σ 42 + 1) ≤ σ 39; rw [h39, h40, h42]; omega)
      (by change σ 41 < σ 39 ∨ σ 39 + (σ 42 + 1) ≤ σ 41; rw [h39, h41, h42]; omega)
    change Runs w (emitTryCandStep49 rev) _ pos _ pos (tryCandCost (σ 42) m)
      (encodeQuantumGates (compile m
        (if rev then (tryCandStepG (σ 38) (σ 39) (σ 40) (σ 41) (σ 42) (σ 43)).reverse
         else tryCandStepG (σ 38) (σ 39) (σ 40) (σ 41) (σ 42) (σ 43)))) at hB'
    rw [h38, h39, h40, h41, h42, h43] at hB'
    have hB := runs_liftStmtRS_preserve (by decide : 49 ≤ 77) hB'
    have hZ := zeroTryCall77_spec (m := m) (w := w) 2 false true ρ pos hz
      (by omega) (by omega) (by omega) (by simp; omega) (by omega) (by omega)
    simpa only [List.nil_append, List.append_nil] using runs_seq hL (runs_seq hB hZ)
  have h1 := hNrCall false
  have h3 := hNrCall true
  simp only [Bool.false_eq_true, ↓reduceIte] at h1
  simp only [↓reduceIte] at h3
  have hAll := runs_seq h1 (runs_seq hTry h3)
  rw [← enc_app, ← enc_app, ← List.append_assoc] at hAll
  refine runs_mono ?_ hAll
  unfold nrStepCost; omega

/-- Helper: split `loadCfCandCall77` into two fast halves (`50..53` and `54..57`). -/
private def loadCfCandCall77A : Stmt 77 :=
  .seq (addCopies 69 50 72 1)
  (.seq (addCopies 69 51 72 1)
  (.seq (addCopies 67 51 72 1)
  (.seq (.inc 51)
  (.seq (addCopies 69 52 72 1)
  (.seq (addCopies 67 52 72 3)
  (.seq (addIncs 52 3)
  (.seq (addCopies 69 53 72 1)
  (.seq (addCopies 67 53 72 2)
        (addIncs 53 2)))))))))

private def loadCfCandCall77B : Stmt 77 :=
  .seq (addCopies 69 54 72 1)
  (.seq (addCopies 67 54 72 5)
  (.seq (addIncs 54 5)
  (.seq (addCopies 67 55 72 1)
  (.seq (addCopies 71 56 72 1)
  (.seq (addCopies 69 57 72 1)
  (.seq (addCopies 67 57 72 7)
  (.seq (addCopies 68 57 72 1)
        (addIncs 57 9))))))))

private def loadCfCandCall77 : Stmt 77 := .seq loadCfCandCall77A loadCfCandCall77B

private def zeroCfCandCall77 : Stmt 77 :=
  .seq (zeroReg 50) (.seq (zeroReg 51) (.seq (zeroReg 52) (.seq (zeroReg 53)
  (.seq (zeroReg 54) (.seq (zeroReg 55) (.seq (zeroReg 56) (zeroReg 57)))))))

private def cfCandCallRegs77A (ρ : Regs 77) : Regs 77 :=
  setR (setR (setR (setR ρ
    50 (ρ 69 + fsdOffSm (ρ 67)))
    51 (ρ 69 + fsdOffSa (ρ 67)))
    52 (ρ 69 + fsdOffSc (ρ 67)))
    53 (ρ 69 + fsdOffSq (ρ 67))

private def cfCandCallRegs77 (ρ : Regs 77) : Regs 77 :=
  setR (setR (setR (setR (cfCandCallRegs77A ρ)
    54 (ρ 69 + fsdOffGb (ρ 67)))
    55 (ρ 67))
    56 (ρ 71))
    57 (ρ 69 + fsdOffSub (ρ 67) (ρ 68))

private theorem cfCandCallRegs77A_other (ρ : Regs 77) (i : Fin 78) (hi : i.val < 50 ∨ 54 ≤ i.val) :
    cfCandCallRegs77A ρ i = ρ i := by
  unfold cfCandCallRegs77A
  rw [setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 53 by omega)),
      setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 52 by omega)),
      setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 51 by omega)),
      setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 50 by omega))]

private theorem cfCandCallRegs77_other (ρ : Regs 77) (i : Fin 78) (hi : i.val < 50 ∨ 58 ≤ i.val) :
    cfCandCallRegs77 ρ i = ρ i := by
  unfold cfCandCallRegs77
  rw [setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 57 by omega)),
      setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 56 by omega)),
      setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 55 by omega)),
      setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 54 by omega))]
  exact cfCandCallRegs77A_other ρ i (by omega)

private theorem loadCfCandCall77A_spec {m : Nat} {w : List OutSym} (ρ : Regs 77) (pos : Nat)
    (hz : LoopZero77 ρ) (h67 : ρ 67 ≤ m) (h69 : ρ 69 ≤ m) :
    Runs w loadCfCandCall77A ρ pos (cfCandCallRegs77A ρ) pos (200 * m + 160) [] := by
  have hz72 : ρ 72 = 0 := hz 72 (Or.inr (by decide))
  have s0 := addCopies_spec (w := w) (69 : Fin 78) 50 72 (by decide) (by decide) (by decide) 1 ρ pos hz72
  set ρ0 := setR ρ 50 (ρ 50 + 1 * ρ 69)
  have s1 := addCopies_spec (w := w) (69 : Fin 78) 51 72 (by decide) (by decide) (by decide) 1 ρ0 pos (by simp [ρ0, setR_other, hz72])
  set ρ1 := setR ρ0 51 (ρ0 51 + 1 * ρ0 69)
  have s2 := addCopies_spec (w := w) (67 : Fin 78) 51 72 (by decide) (by decide) (by decide) 1 ρ1 pos (by simp [ρ1, ρ0, setR_other, hz72])
  set ρ2 := setR ρ1 51 (ρ1 51 + 1 * ρ1 67)
  have s3 := runs_inc (w := w) (51 : Fin 78) ρ2 pos
  set ρ3 := setR ρ2 51 (ρ2 51 + 1)
  have s4 := addCopies_spec (w := w) (69 : Fin 78) 52 72 (by decide) (by decide) (by decide) 1 ρ3 pos (by simp [ρ3, ρ2, ρ1, ρ0, setR_other, hz72])
  set ρ4 := setR ρ3 52 (ρ3 52 + 1 * ρ3 69)
  have s5 := addCopies_spec (w := w) (67 : Fin 78) 52 72 (by decide) (by decide) (by decide) 3 ρ4 pos (by simp [ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz72])
  set ρ5 := setR ρ4 52 (ρ4 52 + 3 * ρ4 67)
  have s6 := addIncs_spec (w := w) (52 : Fin 78) 3 ρ5 pos
  set ρ6 := setR ρ5 52 (ρ5 52 + 3)
  have s7 := addCopies_spec (w := w) (69 : Fin 78) 53 72 (by decide) (by decide) (by decide) 1 ρ6 pos (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz72])
  set ρ7 := setR ρ6 53 (ρ6 53 + 1 * ρ6 69)
  have s8 := addCopies_spec (w := w) (67 : Fin 78) 53 72 (by decide) (by decide) (by decide) 2 ρ7 pos (by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz72])
  set ρ8 := setR ρ7 53 (ρ7 53 + 2 * ρ7 67)
  have s9 := addIncs_spec (w := w) (53 : Fin 78) 2 ρ8 pos
  set ρ9 := setR ρ8 53 (ρ8 53 + 2)
  have hseq := runs_seq s0 (runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4
    (runs_seq s5 (runs_seq s6 (runs_seq s7 (runs_seq s8 s9))))))))
  simp only [List.nil_append] at hseq
  have hEq : ρ9 = cfCandCallRegs77A ρ := by
    funext i; rcases i with ⟨v, hv⟩
    have : v = 50 ∨ v = 51 ∨ v = 52 ∨ v = 53 ∨ (v < 50 ∨ 54 ≤ v) := by omega
    rcases this with rfl | rfl | rfl | rfl | hoth
    · change ρ9 50 = cfCandCallRegs77A ρ 50; simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, cfCandCallRegs77A, fsdOffSm, setR_other, setR_same, hz 50 (Or.inl (by decide))]
    · change ρ9 51 = cfCandCallRegs77A ρ 51; simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, cfCandCallRegs77A, fsdOffSa, setR_other, setR_same, hz 51 (Or.inl (by decide))]; omega
    · change ρ9 52 = cfCandCallRegs77A ρ 52; simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, cfCandCallRegs77A, fsdOffSc, setR_other, setR_same, hz 52 (Or.inl (by decide))]; omega
    · change ρ9 53 = cfCandCallRegs77A ρ 53; simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, cfCandCallRegs77A, fsdOffSq, setR_other, setR_same, hz 53 (Or.inl (by decide))]; omega
    · rw [cfCandCallRegs77A_other ρ ⟨v, hv⟩ hoth]
      dsimp only [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0]
      rw [setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 53 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 53 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 53 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 52 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 52 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 52 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 51 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 51 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 51 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 50 by omega))]
  rw [hEq] at hseq
  refine runs_mono ?_ hseq
  have h1 : ρ0 69 = ρ 69 := by simp [ρ0, setR_other]
  have h2 : ρ1 67 = ρ 67 := by simp [ρ1, ρ0, setR_other]
  have h3 : ρ3 69 = ρ 69 := by simp [ρ3, ρ2, ρ1, ρ0, setR_other]
  have h4 : ρ4 67 = ρ 67 := by simp [ρ4, ρ3, ρ2, ρ1, ρ0, setR_other]
  have h5 : ρ6 69 = ρ 69 := by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other]
  have h6 : ρ7 67 = ρ 67 := by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other]
  rw [h1, h2, h3, h4, h5, h6]; omega

private theorem loadCfCandCall77B_spec {m : Nat} {w : List OutSym} (ρ : Regs 77) (pos : Nat)
    (hz : LoopZero77 ρ) (h67 : ρ 67 ≤ m) (h68 : ρ 68 ≤ m) (h69 : ρ 69 ≤ m) (h71 : ρ 71 ≤ m) :
    Runs w loadCfCandCall77B (cfCandCallRegs77A ρ) pos (cfCandCallRegs77 ρ) pos (360 * m + 250) [] := by
  set τ := cfCandCallRegs77A ρ
  have hτ_other : ∀ i : Fin 78, 54 ≤ i.val → τ i = ρ i := fun i hi => cfCandCallRegs77A_other ρ i (Or.inr hi)
  have hz72 : τ 72 = 0 := by rw [hτ_other 72 (by decide)]; exact hz 72 (Or.inr (by decide))
  have s0 := addCopies_spec (w := w) (69 : Fin 78) 54 72 (by decide) (by decide) (by decide) 1 τ pos hz72
  set ρ0 := setR τ 54 (τ 54 + 1 * τ 69)
  have s1 := addCopies_spec (w := w) (67 : Fin 78) 54 72 (by decide) (by decide) (by decide) 5 ρ0 pos (by simp [ρ0, setR_other, hz72])
  set ρ1 := setR ρ0 54 (ρ0 54 + 5 * ρ0 67)
  have s2 := addIncs_spec (w := w) (54 : Fin 78) 5 ρ1 pos
  set ρ2 := setR ρ1 54 (ρ1 54 + 5)
  have s3 := addCopies_spec (w := w) (67 : Fin 78) 55 72 (by decide) (by decide) (by decide) 1 ρ2 pos (by simp [ρ2, ρ1, ρ0, setR_other, hz72])
  set ρ3 := setR ρ2 55 (ρ2 55 + 1 * ρ2 67)
  have s4 := addCopies_spec (w := w) (71 : Fin 78) 56 72 (by decide) (by decide) (by decide) 1 ρ3 pos (by simp [ρ3, ρ2, ρ1, ρ0, setR_other, hz72])
  set ρ4 := setR ρ3 56 (ρ3 56 + 1 * ρ3 71)
  have s5 := addCopies_spec (w := w) (69 : Fin 78) 57 72 (by decide) (by decide) (by decide) 1 ρ4 pos (by simp [ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz72])
  set ρ5 := setR ρ4 57 (ρ4 57 + 1 * ρ4 69)
  have s6 := addCopies_spec (w := w) (67 : Fin 78) 57 72 (by decide) (by decide) (by decide) 7 ρ5 pos (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz72])
  set ρ6 := setR ρ5 57 (ρ5 57 + 7 * ρ5 67)
  have s7 := addCopies_spec (w := w) (68 : Fin 78) 57 72 (by decide) (by decide) (by decide) 1 ρ6 pos (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz72])
  set ρ7 := setR ρ6 57 (ρ6 57 + 1 * ρ6 68)
  have s8 := addIncs_spec (w := w) (57 : Fin 78) 9 ρ7 pos
  set ρ8 := setR ρ7 57 (ρ7 57 + 9)
  have hseq := runs_seq s0 (runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6 (runs_seq s7 s8)))))))
  simp only [List.nil_append] at hseq
  have hEq : ρ8 = cfCandCallRegs77 ρ := by
    funext i; rcases i with ⟨v, hv⟩
    have : v = 54 ∨ v = 55 ∨ v = 56 ∨ v = 57 ∨ (v < 54 ∨ 58 ≤ v) := by omega
    rcases this with rfl | rfl | rfl | rfl | hoth
    · change ρ8 54 = cfCandCallRegs77 ρ 54
      simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, cfCandCallRegs77, setR_other, setR_same,
        hτ_other 54 (by decide), hτ_other 69 (by decide), hτ_other 67 (by decide), hz 54 (Or.inl (by decide)), fsd_gb_eq]
    · change ρ8 55 = cfCandCallRegs77 ρ 55
      simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, cfCandCallRegs77, setR_other, setR_same,
        hτ_other 55 (by decide), hτ_other 67 (by decide), hz 55 (Or.inl (by decide))]
    · change ρ8 56 = cfCandCallRegs77 ρ 56
      simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, cfCandCallRegs77, setR_other, setR_same,
        hτ_other 56 (by decide), hτ_other 71 (by decide), hz 56 (Or.inl (by decide))]
    · change ρ8 57 = cfCandCallRegs77 ρ 57
      simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, cfCandCallRegs77, setR_other, setR_same,
        hτ_other 57 (by decide), hτ_other 69 (by decide), hτ_other 67 (by decide), hτ_other 68 (by decide), hz 57 (Or.inl (by decide)), fsd_sub_eq]
    · unfold cfCandCallRegs77
      dsimp only [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0]
      rw [setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 57 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 57 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 57 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 57 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 56 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 55 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 54 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 54 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 54 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 57 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 56 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 55 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 54 by omega))]
  rw [hEq] at hseq
  refine runs_mono ?_ hseq
  have h0 : τ 69 = ρ 69 := hτ_other 69 (by decide)
  have h1 : ρ0 67 = ρ 67 := by simp [ρ0, setR_other, hτ_other 67 (by decide)]
  have h2 : ρ2 67 = ρ 67 := by simp [ρ2, ρ1, ρ0, setR_other, hτ_other 67 (by decide)]
  have h3 : ρ3 71 = ρ 71 := by simp [ρ3, ρ2, ρ1, ρ0, setR_other, hτ_other 71 (by decide)]
  have h4 : ρ4 69 = ρ 69 := by simp [ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hτ_other 69 (by decide)]
  have h5 : ρ5 67 = ρ 67 := by simp [ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hτ_other 67 (by decide)]
  have h6 : ρ6 68 = ρ 68 := by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hτ_other 68 (by decide)]
  rw [h0, h1, h2, h3, h4, h5, h6]; omega

private theorem loadCfCandCall77_spec {m : Nat} {w : List OutSym} (ρ : Regs 77) (pos : Nat)
    (hz : LoopZero77 ρ)
    (h67 : ρ 67 ≤ m) (h68 : ρ 68 ≤ m) (h69 : ρ 69 ≤ m) (h71 : ρ 71 ≤ m) :
    Runs w loadCfCandCall77 ρ pos (cfCandCallRegs77 ρ) pos (560 * m + 410) [] := by
  have hA := loadCfCandCall77A_spec (m := m) (w := w) ρ pos hz h67 h69
  have hB := loadCfCandCall77B_spec (m := m) (w := w) ρ pos hz h67 h68 h69 h71
  have hseq := runs_seq hA hB
  simp only [List.nil_append] at hseq
  exact runs_mono (by omega) hseq

private theorem zeroCfCandCall77_spec {m : Nat} {w : List OutSym} (ρ : Regs 77) (pos : Nat)
    (hz : LoopZero77 ρ)
    (hsm : ρ 69 + fsdOffSm (ρ 67) ≤ m) (hsa : ρ 69 + fsdOffSa (ρ 67) ≤ m)
    (hsc : ρ 69 + fsdOffSc (ρ 67) ≤ m) (hsq : ρ 69 + fsdOffSq (ρ 67) ≤ m)
    (hgb : ρ 69 + fsdOffGb (ρ 67) ≤ m) (h67 : ρ 67 ≤ m) (h71 : ρ 71 ≤ m)
    (hsub : ρ 69 + fsdOffSub (ρ 67) (ρ 68) ≤ m) :
    Runs w zeroCfCandCall77 (cfCandCallRegs77 ρ) pos ρ pos (50 * m + 40) [] := by
  set σ := cfCandCallRegs77 ρ
  have s0 := zeroReg_spec (w := w) (50 : Fin 78) (ρ 69 + fsdOffSm (ρ 67)) σ pos (by simp [σ, cfCandCallRegs77, cfCandCallRegs77A, setR_other, setR_same])
  set ρ0 := setR σ 50 0
  have s1 := zeroReg_spec (w := w) (51 : Fin 78) (ρ 69 + fsdOffSa (ρ 67)) ρ0 pos (by simp [ρ0, σ, cfCandCallRegs77, cfCandCallRegs77A, setR_other, setR_same])
  set ρ1 := setR ρ0 51 0
  have s2 := zeroReg_spec (w := w) (52 : Fin 78) (ρ 69 + fsdOffSc (ρ 67)) ρ1 pos (by simp [ρ1, ρ0, σ, cfCandCallRegs77, cfCandCallRegs77A, setR_other, setR_same])
  set ρ2 := setR ρ1 52 0
  have s3 := zeroReg_spec (w := w) (53 : Fin 78) (ρ 69 + fsdOffSq (ρ 67)) ρ2 pos (by simp [ρ2, ρ1, ρ0, σ, cfCandCallRegs77, cfCandCallRegs77A, setR_other, setR_same])
  set ρ3 := setR ρ2 53 0
  have s4 := zeroReg_spec (w := w) (54 : Fin 78) (ρ 69 + fsdOffGb (ρ 67)) ρ3 pos (by simp [ρ3, ρ2, ρ1, ρ0, σ, cfCandCallRegs77, setR_other, setR_same])
  set ρ4 := setR ρ3 54 0
  have s5 := zeroReg_spec (w := w) (55 : Fin 78) (ρ 67) ρ4 pos (by simp [ρ4, ρ3, ρ2, ρ1, ρ0, σ, cfCandCallRegs77, setR_other, setR_same])
  set ρ5 := setR ρ4 55 0
  have s6 := zeroReg_spec (w := w) (56 : Fin 78) (ρ 71) ρ5 pos (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, σ, cfCandCallRegs77, setR_other, setR_same])
  set ρ6 := setR ρ5 56 0
  have s7 := zeroReg_spec (w := w) (57 : Fin 78) (ρ 69 + fsdOffSub (ρ 67) (ρ 68)) ρ6 pos (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, σ, cfCandCallRegs77, setR_other, setR_same])
  set ρ7 := setR ρ6 57 0
  have hseq := runs_seq s0 (runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6 s7))))))
  simp only [List.nil_append] at hseq
  have hEq : ρ7 = ρ := by
    funext i; rcases i with ⟨v, hv⟩
    have : v = 50 ∨ v = 51 ∨ v = 52 ∨ v = 53 ∨ v = 54 ∨ v = 55 ∨ v = 56 ∨ v = 57 ∨ (v < 50 ∨ 58 ≤ v) := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hoth
    · change ρ7 50 = ρ 50; simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 50 (Or.inl (by decide))]
    · change ρ7 51 = ρ 51; simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 51 (Or.inl (by decide))]
    · change ρ7 52 = ρ 52; simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 52 (Or.inl (by decide))]
    · change ρ7 53 = ρ 53; simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 53 (Or.inl (by decide))]
    · change ρ7 54 = ρ 54; simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 54 (Or.inl (by decide))]
    · change ρ7 55 = ρ 55; simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 55 (Or.inl (by decide))]
    · change ρ7 56 = ρ 56; simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 56 (Or.inl (by decide))]
    · change ρ7 57 = ρ 57; simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_same, hz 57 (Or.inl (by decide))]
    · dsimp only [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0]
      rw [setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 57 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 56 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 55 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 54 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 53 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 52 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 51 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 50 by omega))]
      exact cfCandCallRegs77_other ρ ⟨v, hv⟩ hoth
  rw [hEq] at hseq
  exact runs_mono (by omega) hseq

/-- One `scanCFCandsG` iteration for `t = ρ 71` (`Stmt 77`). -/
private def emitCfStep77 (rev : Bool) : Stmt 77 :=
  let cfCall : Stmt 77 :=
    .seq loadCfCandCall77 (.seq (liftStmtRS (by decide : 61 ≤ 77) (emitCfCand61 rev)) zeroCfCandCall77)
  .seq cfCall
  (.seq (.seq (loadTryCall77 3 true true) (.seq (liftStmtRS (by decide : 49 ≤ 77) (emitTryCandStep49 rev)) zeroTryCall77))
        cfCall)

def cfStepCost (T ww m : Nat) : Nat :=
  2 * cfCandCost T ww m + tryCandCost ww m + 2000 * m + 1500

private theorem emitCfStep77_spec {m : Nat} {w : List OutSym} (rev : Bool)
    (ρ : Regs 77) (pos : Nat) (hz : LoopZero77 ρ) (hw : 1 ≤ ρ 67)
    (ht : ρ 71 < ρ 68)
    (hMm : ρ 62 + (ρ 67 + 1) ≤ m)
    (hPm : ρ 69 + findSplitDivisorSize (ρ 67) (ρ 68) ≤ m)
    (hMP : Out (ρ 62) (ρ 67 + 1) (ρ 69) (findSplitDivisorSize (ρ 67) (ρ 68))) :
    Runs w (emitCfStep77 rev) ρ pos ρ pos (cfStepCost (ρ 68) (ρ 67) m)
      (encodeQuantumGates (compile m
        (let sm := ρ 69 + fsdOffSm (ρ 67)
         let sa := ρ 69 + fsdOffSa (ρ 67)
         let sq := ρ 69 + fsdOffSq (ρ 67)
         let sc := ρ 69 + fsdOffSc (ρ 67)
         let db := ρ 69 + fsdOffDb (ρ 67)
         let gb := ρ 69 + fsdOffGb (ρ 67)
         let fl := ρ 69 + fsdOffFlags (ρ 67)
         let sub := ρ 69 + fsdOffSub (ρ 67) (ρ 68)
         (if rev then (cfCandCleanG sm sa sc sq gb (ρ 67) (ρ 71) sub).reverse
          else cfCandCleanG sm sa sc sq gb (ρ 67) (ρ 71) sub) ++
         (if rev then (tryCandStepG (ρ 62) db gb (fl + 3 + ρ 67 + ρ 71) (ρ 67) sub).reverse
          else tryCandStepG (ρ 62) db gb (fl + 3 + ρ 67 + ρ 71) (ρ 67) sub) ++
         (if rev then (cfCandCleanG sm sa sc sq gb (ρ 67) (ρ 71) sub).reverse
          else cfCandCleanG sm sa sc sq gb (ρ 67) (ρ 71) sub)))) := by
  have hfsd : findSplitDivisorSize (ρ 67) (ρ 68) =
      fsdOffSub (ρ 67) (ρ 68) + (clampPairSize (ρ 67) + gcdSize (ρ 67) +
      PrimePowerAG.nrSize (ρ 67 + 1) (ρ 67) + cfCandSize (ρ 67) (ρ 68) + tryCandSize (ρ 67)) := rfl
  have hcf_sz : cfCandSize (ρ 67) (ρ 71) ≤ cfCandSize (ρ 67) (ρ 68) := cfCandSize_mono (ρ 67) (ρ 71) (ρ 68) (by omega)
  have hcf_cost : cfCandCost (ρ 71) (ρ 67) m ≤ cfCandCost (ρ 68) (ρ 67) m := cfCandCost_mono (by omega)
  have hsub_eq := fsd_sub_eq (ρ 67) (ρ 68) (ρ 69)
  have hdb_eq := fsd_db_eq (ρ 67) (ρ 69)
  have hgb_eq := fsd_gb_eq (ρ 67) (ρ 69)
  have hfl_eq := fsd_fl_eq (ρ 67) (ρ 69)
  have hCfCall : Runs w
      (.seq loadCfCandCall77 (.seq (liftStmtRS (by decide : 61 ≤ 77) (emitCfCand61 rev)) zeroCfCandCall77))
      ρ pos ρ pos
      ((560 * m + 410) + (cfCandCost (ρ 68) (ρ 67) m + (50 * m + 40)))
      (encodeQuantumGates (compile m
        (if rev then (cfCandCleanG (ρ 69 + fsdOffSm (ρ 67)) (ρ 69 + fsdOffSa (ρ 67))
            (ρ 69 + fsdOffSc (ρ 67)) (ρ 69 + fsdOffSq (ρ 67)) (ρ 69 + fsdOffGb (ρ 67))
            (ρ 67) (ρ 71) (ρ 69 + fsdOffSub (ρ 67) (ρ 68))).reverse
         else cfCandCleanG (ρ 69 + fsdOffSm (ρ 67)) (ρ 69 + fsdOffSa (ρ 67))
            (ρ 69 + fsdOffSc (ρ 67)) (ρ 69 + fsdOffSq (ρ 67)) (ρ 69 + fsdOffGb (ρ 67))
            (ρ 67) (ρ 71) (ρ 69 + fsdOffSub (ρ 67) (ρ 68))))) := by
    have hL := loadCfCandCall77_spec (m := m) (w := w) ρ pos hz (by omega) (by omega) (by omega) (by omega)
    set σ := cfCandCallRegs77 ρ
    have h50 : σ 50 = ρ 69 + fsdOffSm (ρ 67) := by simp [σ, cfCandCallRegs77, cfCandCallRegs77A, setR_other, setR_same]
    have h51 : σ 51 = ρ 69 + fsdOffSa (ρ 67) := by simp [σ, cfCandCallRegs77, cfCandCallRegs77A, setR_other, setR_same]
    have h52 : σ 52 = ρ 69 + fsdOffSc (ρ 67) := by simp [σ, cfCandCallRegs77, cfCandCallRegs77A, setR_other, setR_same]
    have h53 : σ 53 = ρ 69 + fsdOffSq (ρ 67) := by simp [σ, cfCandCallRegs77, cfCandCallRegs77A, setR_other, setR_same]
    have h54 : σ 54 = ρ 69 + fsdOffGb (ρ 67) := by simp [σ, cfCandCallRegs77, setR_other, setR_same]
    have h55 : σ 55 = ρ 67 := by simp [σ, cfCandCallRegs77, setR_other, setR_same]
    have h56 : σ 56 = ρ 71 := by simp [σ, cfCandCallRegs77, setR_other, setR_same]
    have h57 : σ 57 = ρ 69 + fsdOffSub (ρ 67) (ρ 68) := by simp [σ, cfCandCallRegs77, setR_same]
    have hz61 : TopZero61_8 (fun i : Fin 62 => σ (liftRegRS (by decide : 61 ≤ 77) i)) := by
      intro i hi; change σ ⟨i.val, by omega⟩ = 0
      dsimp only [σ]; rw [cfCandCallRegs77_other ρ ⟨i.val, by omega⟩ hi]
      exact hz ⟨i.val, by omega⟩ (Or.inl (by dsimp; omega))
    have hB' := emitCfCand61_spec (m := m) (w := w) rev
      (fun i : Fin 62 => σ (liftRegRS (by decide : 61 ≤ 77) i)) pos hz61
      (by change σ 50 + (σ 55 + 1) ≤ m; unfold fsdOffSm at h50; omega)
      (by change σ 51 + (σ 55 + 1) ≤ m; unfold fsdOffSa at h51; omega)
      (by change σ 52 + (σ 55 + 1) ≤ m; unfold fsdOffSc at h52; omega)
      (by change σ 53 + (σ 55 + 1) ≤ m; unfold fsdOffSq at h53; omega)
      (by change σ 54 + (σ 55 + 1) ≤ m; omega)
      (by change σ 56 ≤ m; omega)
      (by change σ 57 + cfCandSize (σ 55) (σ 56) ≤ m; rw [h57, h55, h56]; omega)
      (by unfold Out; change σ 50 + (σ 55 + 1) ≤ σ 57 ∨ σ 57 + cfCandSize (σ 55) (σ 56) ≤ σ 50; unfold fsdOffSm at h50; rw [h50, h55, h57]; omega)
      (by unfold Out; change σ 51 + (σ 55 + 1) ≤ σ 57 ∨ σ 57 + cfCandSize (σ 55) (σ 56) ≤ σ 51; unfold fsdOffSa at h51; rw [h51, h55, h57]; omega)
      (by unfold Out; change σ 52 + (σ 55 + 1) ≤ σ 57 ∨ σ 57 + cfCandSize (σ 55) (σ 56) ≤ σ 52; unfold fsdOffSc at h52; rw [h52, h55, h57]; omega)
      (by unfold Out; change σ 53 + (σ 55 + 1) ≤ σ 57 ∨ σ 57 + cfCandSize (σ 55) (σ 56) ≤ σ 53; unfold fsdOffSq at h53; rw [h53, h55, h57]; omega)
      (by unfold Out; change σ 54 + (σ 55 + 1) ≤ σ 57 ∨ σ 57 + cfCandSize (σ 55) (σ 56) ≤ σ 54; rw [h54, h55, h57]; omega)
    change Runs w (emitCfCand61 rev) _ pos _ pos (cfCandCost (σ 56) (σ 55) m)
      (encodeQuantumGates (compile m
        (if rev then (cfCandCleanG (σ 50) (σ 51) (σ 52) (σ 53) (σ 54) (σ 55) (σ 56) (σ 57)).reverse
         else cfCandCleanG (σ 50) (σ 51) (σ 52) (σ 53) (σ 54) (σ 55) (σ 56) (σ 57)))) at hB'
    rw [h50, h51, h52, h53, h54, h55, h56, h57] at hB'
    have hB := runs_mono hcf_cost (runs_liftStmtRS_preserve (by decide : 61 ≤ 77) hB')
    have hZ := zeroCfCandCall77_spec (m := m) (w := w) ρ pos hz
      (by unfold fsdOffSm; omega) (by unfold fsdOffSa; omega) (by unfold fsdOffSc; omega)
      (by unfold fsdOffSq; omega) (by omega) (by omega) (by omega) (by omega)
    simpa only [List.nil_append, List.append_nil] using runs_seq hL (runs_seq hB hZ)
  have hTry : Runs w
      (.seq (loadTryCall77 3 true true) (.seq (liftStmtRS (by decide : 49 ≤ 77) (emitTryCandStep49 rev)) zeroTryCall77))
      ρ pos ρ pos
      ((640 * m + 450) + (tryCandCost (ρ 67) m + (40 * m + 30)))
      (encodeQuantumGates (compile m
        (if rev then (tryCandStepG (ρ 62) (ρ 69 + fsdOffDb (ρ 67)) (ρ 69 + fsdOffGb (ρ 67))
            (ρ 69 + fsdOffFlags (ρ 67) + 3 + ρ 67 + ρ 71) (ρ 67) (ρ 69 + fsdOffSub (ρ 67) (ρ 68))).reverse
         else tryCandStepG (ρ 62) (ρ 69 + fsdOffDb (ρ 67)) (ρ 69 + fsdOffGb (ρ 67))
            (ρ 69 + fsdOffFlags (ρ 67) + 3 + ρ 67 + ρ 71) (ρ 67) (ρ 69 + fsdOffSub (ρ 67) (ρ 68))))) := by
    have hL := loadTryCall77_spec (m := m) (w := w) 3 true true (by decide) ρ pos hz
      (by omega) (by omega) (by omega) (by omega) (by omega)
    set σ := tryCallRegs77 3 true true ρ
    have h38 : σ 38 = ρ 62 := by simp [σ, tryCallRegs77, setR_other, setR_same]
    have h39 : σ 39 = ρ 69 + fsdOffDb (ρ 67) := by simp [σ, tryCallRegs77, setR_other, setR_same]
    have h40 : σ 40 = ρ 69 + fsdOffGb (ρ 67) := by simp [σ, tryCallRegs77, setR_other, setR_same]
    have h41 : σ 41 = ρ 69 + fsdOffFlags (ρ 67) + 3 + ρ 67 + ρ 71 := by simp [σ, tryCallRegs77, setR_other, setR_same]
    have h42 : σ 42 = ρ 67 := by simp [σ, tryCallRegs77, setR_other, setR_same]
    have h43 : σ 43 = ρ 69 + fsdOffSub (ρ 67) (ρ 68) := by simp [σ, tryCallRegs77, setR_same]
    have hz49 : TopZero49_6 (fun i : Fin 50 => σ (liftRegRS (by decide : 49 ≤ 77) i)) := by
      intro i hi; change σ ⟨i.val, by omega⟩ = 0
      dsimp only [σ]; rw [tryCallRegs77_other 3 true true ρ ⟨i.val, by omega⟩ hi]
      exact hz ⟨i.val, by omega⟩ (Or.inl (by dsimp; omega))
    have hB' := emitTryCandStep49_spec (m := m) (w := w) rev
      (fun i : Fin 50 => σ (liftRegRS (by decide : 49 ≤ 77) i)) pos hz49
      (by change 1 ≤ σ 42; omega)
      (by change σ 38 + (σ 42 + 1) ≤ m; omega)
      (by change σ 39 + (σ 42 + 1) ≤ m; omega)
      (by change σ 40 + (σ 42 + 1) ≤ m; omega)
      (by change σ 41 < m; omega)
      (by change σ 43 + tryCandSize (σ 42) ≤ m; rw [h43, h42]; omega)
      (by unfold Out at hMP ⊢; change σ 38 + (σ 42 + 1) ≤ σ 43 ∨ σ 43 + tryCandSize (σ 42) ≤ σ 38; rw [h38, h42, h43]; omega)
      (by unfold Out; change σ 39 + (σ 42 + 1) ≤ σ 43 ∨ σ 43 + tryCandSize (σ 42) ≤ σ 39; rw [h39, h42, h43]; omega)
      (by unfold Out; change σ 40 + (σ 42 + 1) ≤ σ 43 ∨ σ 43 + tryCandSize (σ 42) ≤ σ 40; rw [h40, h42, h43]; omega)
      (by change σ 41 < σ 43 ∨ σ 43 + tryCandSize (σ 42) ≤ σ 41; rw [h41, h43]; omega)
      (by change σ 39 + (σ 42 + 1) ≤ σ 40 ∨ σ 40 + (σ 42 + 1) ≤ σ 39; rw [h39, h40, h42]; omega)
      (by change σ 41 < σ 39 ∨ σ 39 + (σ 42 + 1) ≤ σ 41; rw [h39, h41, h42]; omega)
    change Runs w (emitTryCandStep49 rev) _ pos _ pos (tryCandCost (σ 42) m)
      (encodeQuantumGates (compile m
        (if rev then (tryCandStepG (σ 38) (σ 39) (σ 40) (σ 41) (σ 42) (σ 43)).reverse
         else tryCandStepG (σ 38) (σ 39) (σ 40) (σ 41) (σ 42) (σ 43)))) at hB'
    rw [h38, h39, h40, h41, h42, h43] at hB'
    have hB := runs_liftStmtRS_preserve (by decide : 49 ≤ 77) hB'
    have hZ := zeroTryCall77_spec (m := m) (w := w) 3 true true ρ pos hz
      (by omega) (by omega) (by omega) (by simp; omega) (by omega) (by omega)
    simpa only [List.nil_append, List.append_nil] using runs_seq hL (runs_seq hB hZ)
  have hAll := runs_seq hCfCall (runs_seq hTry hCfCall)
  rw [← enc_app, ← enc_app, ← List.append_assoc] at hAll
  refine runs_mono ?_ hAll
  unfold cfStepCost; omega

private def nrSlice (Mb db gb fl sub w : Nat) : Nat → Nat → List AG
  | _, 0 => []
  | k, c + 1 =>
    (PrimePowerAG.nthRootCleanG Mb gb (w + 1) k sub ++
     tryCandStepG Mb db gb (fl + 2 + k) w sub ++
     (PrimePowerAG.nthRootCleanG Mb gb (w + 1) k sub).reverse) ++
    nrSlice Mb db gb fl sub w (k + 1) c

private theorem nrSlice_append (Mb db gb fl sub w : Nat) :
    ∀ c k, nrSlice Mb db gb fl sub w k (c + 1) =
      nrSlice Mb db gb fl sub w k c ++
      (PrimePowerAG.nthRootCleanG Mb gb (w + 1) (k + c) sub ++
       tryCandStepG Mb db gb (fl + 2 + (k + c)) w sub ++
       (PrimePowerAG.nthRootCleanG Mb gb (w + 1) (k + c) sub).reverse)
  | 0, k => by simp [nrSlice]
  | c + 1, k => by
    unfold nrSlice
    rw [nrSlice_append Mb db gb fl sub w c (k + 1), show k + 1 + c = k + (c + 1) by omega]; simp only [List.append_assoc]

private theorem nrSlice_eq_scanNthRootsG (Mb db gb fl sub w : Nat) :
    ∀ c, nrSlice Mb db gb fl sub w 2 c = scanNthRootsG Mb db gb fl sub w (c + 1)
  | 0 => rfl
  | c + 1 => by
    rw [nrSlice_append, nrSlice_eq_scanNthRootsG Mb db gb fl sub w c]
    simp [scanNthRootsG, show 2 + c = c + 2 by omega, List.append_assoc]

/-- State-preserving `scanNthRootsG` emitter (`Stmt 77`, `TopZero77_8`). -/
def emitScanNthRoots77 (rev : Bool) : Stmt 77 :=
  .seq (addCopies 67 70 72 1)
  (.seq (.dec 70)
  (.seq (if rev then addCopies 67 71 72 1 else addIncs 71 2)
  (.seq (.whileNZ 70 (.seq (emitNrStep77 rev) (.seq (if rev then .dec 71 else .inc 71) (.dec 70))))
        (zeroReg 71))))

def scanNthRootsCost (ww m : Nat) : Nat :=
  ww * (nrStepCost ww m + 8) + 40 * m + 40

private theorem emitScanNthRoots77_loop_fwd {m : Nat} {w : List OutSym} :
    ∀ (c : Nat) (ρ : Regs 77) (pos : Nat),
      LoopZero77 ρ → 1 ≤ ρ 67 → ρ 70 = c → ρ 71 + c ≤ ρ 67 + 1 →
      ρ 62 + (ρ 67 + 1) ≤ m →
      ρ 69 + findSplitDivisorSize (ρ 67) (ρ 68) ≤ m →
      Out (ρ 62) (ρ 67 + 1) (ρ 69) (findSplitDivisorSize (ρ 67) (ρ 68)) →
      Runs w (.whileNZ 70 (.seq (emitNrStep77 false) (.seq (.inc 71) (.dec 70))))
        ρ pos (setR (setR ρ 70 0) 71 (ρ 71 + c)) pos (c * (nrStepCost (ρ 67) m + 8) + 2)
        (encodeQuantumGates (compile m
          (nrSlice (ρ 62) (ρ 69 + fsdOffDb (ρ 67)) (ρ 69 + fsdOffGb (ρ 67))
            (ρ 69 + fsdOffFlags (ρ 67)) (ρ 69 + fsdOffSub (ρ 67) (ρ 68)) (ρ 67) (ρ 71) c)))
  | 0, ρ, pos, _, _, h70, _, _, _, _ => by
    have heq : setR (setR ρ 70 0) 71 (ρ 71 + 0) = ρ := by
      funext i; by_cases h1 : i = 71
      · subst h1; simp [setR_same]
      · by_cases h0 : i = 70
        · subst h0; simp [setR_other, setR_same, h70]
        · simp [setR_other _ _ h1, setR_other _ _ h0]
    rw [heq]; simpa [nrSlice, enc_nil] using runs_whileNZ_zero (w := w) (r := (70 : Fin 78)) (p := pos) (body := .seq (emitNrStep77 false) (.seq (.inc 71) (.dec 70))) h70
  | c + 1, ρ, pos, hz, hw, h70, hkc, hMm, hPm, hMP => by
    have hstep := emitNrStep77_spec (m := m) (w := w) false ρ pos hz hw (by omega) hMm hPm hMP
    simp only [Bool.false_eq_true, ↓reduceIte] at hstep
    have hinc := runs_inc (w := w) (71 : Fin 78) ρ pos
    set ρ1 := setR ρ 71 (ρ 71 + 1)
    have hdec := runs_dec (w := w) (70 : Fin 78) ρ1 pos
    set ρ2 := setR ρ1 70 (ρ1 70 - 1)
    have hbody := runs_seq hstep (runs_seq hinc hdec)
    simp only [List.append_nil] at hbody
    have hρ2_other : ∀ i : Fin 78, i ≠ 70 → i ≠ 71 → ρ2 i = ρ i := fun i h0 h1 => by
      simp [ρ2, ρ1, setR_other _ _ h0, setR_other _ _ h1]
    have hρ2_70 : ρ2 70 = c := by simp [ρ2, ρ1, setR_same, setR_other, h70]
    have hρ2_71 : ρ2 71 = ρ 71 + 1 := by simp [ρ2, ρ1, setR_same, setR_other]
    have hz2 : LoopZero77 ρ2 := fun i hi => by
      rw [hρ2_other i (Fin.ne_of_val_ne (by omega)) (Fin.ne_of_val_ne (by omega))]; exact hz i hi
    have hih := emitScanNthRoots77_loop_fwd (m := m) (w := w) c ρ2 pos hz2 (by rw [hρ2_other 67 (by decide) (by decide)]; exact hw) hρ2_70
      (by rw [hρ2_71, hρ2_other 67 (by decide) (by decide)]; omega)
      (by rw [hρ2_other 62 (by decide) (by decide), hρ2_other 67 (by decide) (by decide)]; exact hMm)
      (by rw [hρ2_other 69 (by decide) (by decide), hρ2_other 67 (by decide) (by decide), hρ2_other 68 (by decide) (by decide)]; exact hPm)
      (by rw [hρ2_other 62 (by decide) (by decide), hρ2_other 67 (by decide) (by decide), hρ2_other 69 (by decide) (by decide), hρ2_other 68 (by decide) (by decide)]; exact hMP)
    rw [hρ2_71, hρ2_other 62 (by decide) (by decide), hρ2_other 67 (by decide) (by decide),
        hρ2_other 68 (by decide) (by decide), hρ2_other 69 (by decide) (by decide)] at hih
    have hloop := runs_whileNZ_nz (by omega : ρ 70 ≠ 0) hbody hih
    have hfin : setR (setR ρ2 70 0) 71 (ρ 71 + 1 + c) = setR (setR ρ 70 0) 71 (ρ 71 + (c + 1)) := by
      funext i; by_cases h1 : i = 71
      · subst h1; simp [setR_same]; omega
      · by_cases h0 : i = 70
        · subst h0; simp [setR_other, setR_same]
        · simp [setR_other _ _ h1, setR_other _ _ h0, hρ2_other i h0 h1]
    rw [hfin, ← enc_app] at hloop
    have hcost : nrStepCost (ρ 67) m + (1 + 2) + (c * (nrStepCost (ρ 67) m + 8) + 2) + 4 ≤
        (c + 1) * (nrStepCost (ρ 67) m + 8) + 2 := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    exact runs_mono hcost hloop

private theorem emitScanNthRoots77_loop_rev {m : Nat} {w : List OutSym} :
    ∀ (c : Nat) (ρ : Regs 77) (pos : Nat),
      LoopZero77 ρ → 1 ≤ ρ 67 → ρ 70 = c → c ≤ ρ 71 → ρ 71 ≤ ρ 67 →
      ρ 62 + (ρ 67 + 1) ≤ m →
      ρ 69 + findSplitDivisorSize (ρ 67) (ρ 68) ≤ m →
      Out (ρ 62) (ρ 67 + 1) (ρ 69) (findSplitDivisorSize (ρ 67) (ρ 68)) →
      Runs w (.whileNZ 70 (.seq (emitNrStep77 true) (.seq (.dec 71) (.dec 70))))
        ρ pos (setR (setR ρ 70 0) 71 (ρ 71 - c)) pos (c * (nrStepCost (ρ 67) m + 8) + 2)
        (encodeQuantumGates (compile m
          (nrSlice (ρ 62) (ρ 69 + fsdOffDb (ρ 67)) (ρ 69 + fsdOffGb (ρ 67))
            (ρ 69 + fsdOffFlags (ρ 67)) (ρ 69 + fsdOffSub (ρ 67) (ρ 68)) (ρ 67) (ρ 71 + 1 - c) c).reverse))
  | 0, ρ, pos, _, _, h70, _, _, _, _, _ => by
    have heq : setR (setR ρ 70 0) 71 (ρ 71 - 0) = ρ := by
      funext i; by_cases h1 : i = 71
      · subst h1; simp [setR_same]
      · by_cases h0 : i = 70
        · subst h0; simp [setR_other, setR_same, h70]
        · simp [setR_other _ _ h1, setR_other _ _ h0]
    rw [heq]; simpa [nrSlice, enc_nil] using runs_whileNZ_zero (w := w) (r := (70 : Fin 78)) (p := pos) (body := .seq (emitNrStep77 true) (.seq (.dec 71) (.dec 70))) h70
  | c + 1, ρ, pos, hz, hw, h70, hc71, h71w, hMm, hPm, hMP => by
    have hstep := emitNrStep77_spec (m := m) (w := w) true ρ pos hz hw h71w hMm hPm hMP
    simp only [↓reduceIte] at hstep
    have hdec1 := runs_dec (w := w) (71 : Fin 78) ρ pos
    set ρ1 := setR ρ 71 (ρ 71 - 1)
    have hdec0 := runs_dec (w := w) (70 : Fin 78) ρ1 pos
    set ρ2 := setR ρ1 70 (ρ1 70 - 1)
    have hbody := runs_seq hstep (runs_seq hdec1 hdec0)
    simp only [List.append_nil] at hbody
    have hρ2_other : ∀ i : Fin 78, i ≠ 70 → i ≠ 71 → ρ2 i = ρ i := fun i h0 h1 => by
      simp [ρ2, ρ1, setR_other _ _ h0, setR_other _ _ h1]
    have hρ2_70 : ρ2 70 = c := by simp [ρ2, ρ1, setR_same, setR_other, h70]
    have hρ2_71 : ρ2 71 = ρ 71 - 1 := by simp [ρ2, ρ1, setR_same, setR_other]
    have hz2 : LoopZero77 ρ2 := fun i hi => by
      rw [hρ2_other i (Fin.ne_of_val_ne (by omega)) (Fin.ne_of_val_ne (by omega))]; exact hz i hi
    have hih := emitScanNthRoots77_loop_rev (m := m) (w := w) c ρ2 pos hz2 (by rw [hρ2_other 67 (by decide) (by decide)]; exact hw) hρ2_70
      (by rw [hρ2_71]; omega)
      (by rw [hρ2_71, hρ2_other 67 (by decide) (by decide)]; omega)
      (by rw [hρ2_other 62 (by decide) (by decide), hρ2_other 67 (by decide) (by decide)]; exact hMm)
      (by rw [hρ2_other 69 (by decide) (by decide), hρ2_other 67 (by decide) (by decide), hρ2_other 68 (by decide) (by decide)]; exact hPm)
      (by rw [hρ2_other 62 (by decide) (by decide), hρ2_other 67 (by decide) (by decide), hρ2_other 69 (by decide) (by decide), hρ2_other 68 (by decide) (by decide)]; exact hMP)
    rw [hρ2_71, hρ2_other 62 (by decide) (by decide), hρ2_other 67 (by decide) (by decide),
        hρ2_other 68 (by decide) (by decide), hρ2_other 69 (by decide) (by decide)] at hih
    have hloop := runs_whileNZ_nz (by omega : ρ 70 ≠ 0) hbody hih
    have hfin : setR (setR ρ2 70 0) 71 (ρ 71 - 1 - c) = setR (setR ρ 70 0) 71 (ρ 71 - (c + 1)) := by
      funext i; by_cases h1 : i = 71
      · subst h1; simp [setR_same]; omega
      · by_cases h0 : i = 70
        · subst h0; simp [setR_other, setR_same]
        · simp [setR_other _ _ h1, setR_other _ _ h0, hρ2_other i h0 h1]
    rw [hfin, ← enc_app] at hloop
    have hrev_eq :
        (PrimePowerAG.nthRootCleanG (ρ 62) (ρ 69 + fsdOffGb (ρ 67)) (ρ 67 + 1) (ρ 71) (ρ 69 + fsdOffSub (ρ 67) (ρ 68)) ++
         (tryCandStepG (ρ 62) (ρ 69 + fsdOffDb (ρ 67)) (ρ 69 + fsdOffGb (ρ 67))
            (ρ 69 + fsdOffFlags (ρ 67) + 2 + ρ 71) (ρ 67) (ρ 69 + fsdOffSub (ρ 67) (ρ 68))).reverse ++
         (PrimePowerAG.nthRootCleanG (ρ 62) (ρ 69 + fsdOffGb (ρ 67)) (ρ 67 + 1) (ρ 71) (ρ 69 + fsdOffSub (ρ 67) (ρ 68))).reverse) ++
        (nrSlice (ρ 62) (ρ 69 + fsdOffDb (ρ 67)) (ρ 69 + fsdOffGb (ρ 67))
          (ρ 69 + fsdOffFlags (ρ 67)) (ρ 69 + fsdOffSub (ρ 67) (ρ 68)) (ρ 67) (ρ 71 - 1 + 1 - c) c).reverse =
        (nrSlice (ρ 62) (ρ 69 + fsdOffDb (ρ 67)) (ρ 69 + fsdOffGb (ρ 67))
          (ρ 69 + fsdOffFlags (ρ 67)) (ρ 69 + fsdOffSub (ρ 67) (ρ 68)) (ρ 67) (ρ 71 + 1 - (c + 1)) (c + 1)).reverse := by
      have hidx : ρ 71 - 1 + 1 - c = ρ 71 + 1 - (c + 1) := by omega
      have hidx2 : ρ 71 + 1 - (c + 1) + c = ρ 71 := by omega
      rw [hidx, nrSlice_append, hidx2, List.reverse_append, List.reverse_append, List.reverse_append,
          List.reverse_reverse]; simp only [List.append_assoc]
    rw [hrev_eq] at hloop
    have hcost : nrStepCost (ρ 67) m + (2 + 2) + (c * (nrStepCost (ρ 67) m + 8) + 2) + 4 ≤
        (c + 1) * (nrStepCost (ρ 67) m + 8) + 2 := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    exact runs_mono hcost hloop

theorem emitScanNthRoots77_spec {m : Nat} {w : List OutSym} (rev : Bool)
    (ρ : Regs 77) (pos : Nat) (hz : TopZero77_8 ρ) (hw : 1 ≤ ρ 67)
    (hMm : ρ 62 + (ρ 67 + 1) ≤ m)
    (hPm : ρ 69 + findSplitDivisorSize (ρ 67) (ρ 68) ≤ m)
    (hMP : Out (ρ 62) (ρ 67 + 1) (ρ 69) (findSplitDivisorSize (ρ 67) (ρ 68))) :
    Runs w (emitScanNthRoots77 rev) ρ pos ρ pos (scanNthRootsCost (ρ 67) m)
      (encodeQuantumGates (compile m
        (let db := ρ 69 + fsdOffDb (ρ 67)
         let gb := ρ 69 + fsdOffGb (ρ 67)
         let fl := ρ 69 + fsdOffFlags (ρ 67)
         let sub := ρ 69 + fsdOffSub (ρ 67) (ρ 68)
         if rev then (scanNthRootsG (ρ 62) db gb fl sub (ρ 67) (ρ 67)).reverse
         else scanNthRootsG (ρ 62) db gb fl sub (ρ 67) (ρ 67)))) := by
  have hfsd : findSplitDivisorSize (ρ 67) (ρ 68) =
      fsdOffSub (ρ 67) (ρ 68) + (clampPairSize (ρ 67) + gcdSize (ρ 67) +
      PrimePowerAG.nrSize (ρ 67 + 1) (ρ 67) + cfCandSize (ρ 67) (ρ 68) + tryCandSize (ρ 67)) := rfl
  have hsub_eq := fsd_sub_eq (ρ 67) (ρ 68) (ρ 69)
  have hz72 : ρ 72 = 0 := hz 72 (Or.inr (by decide))
  have hz70 : ρ 70 = 0 := hz 70 (Or.inr (by decide))
  have hz71 : ρ 71 = 0 := hz 71 (Or.inr (by decide))
  have s0 := addCopies_spec (w := w) (67 : Fin 78) 70 72 (by decide) (by decide) (by decide) 1 ρ pos hz72
  set ρ0 := setR ρ 70 (ρ 70 + 1 * ρ 67)
  have s1 := runs_dec (w := w) (70 : Fin 78) ρ0 pos
  set ρ1 := setR ρ0 70 (ρ0 70 - 1)
  have hρ1_70 : ρ1 70 = ρ 67 - 1 := by simp [ρ1, ρ0, setR_same, hz70]
  have hρ1_other : ∀ i : Fin 78, i ≠ 70 → ρ1 i = ρ i := fun i h => by simp [ρ1, ρ0, setR_other _ _ h]
  have hwm : ρ 67 ≤ m := by omega
  cases rev
  · simp only [emitScanNthRoots77, Bool.false_eq_true, ↓reduceIte]
    have s2 := addIncs_spec (w := w) (71 : Fin 78) 2 ρ1 pos
    set ρ2 := setR ρ1 71 (ρ1 71 + 2)
    have hρ2_other : ∀ i : Fin 78, i ≠ 70 → i ≠ 71 → ρ2 i = ρ i := fun i h0 h1 => by
      simp [ρ2, setR_other _ _ h1, hρ1_other i h0]
    have hρ2_70 : ρ2 70 = ρ 67 - 1 := by simp [ρ2, setR_other, hρ1_70]
    have hρ2_71 : ρ2 71 = 2 := by simp [ρ2, setR_same, hρ1_other 71 (by decide), hz71]
    have hz2 : LoopZero77 ρ2 := fun i hi => by
      rw [hρ2_other i (Fin.ne_of_val_ne (by omega)) (Fin.ne_of_val_ne (by omega))]
      exact hz i (by omega)
    have s3 := emitScanNthRoots77_loop_fwd (m := m) (w := w) (ρ 67 - 1) ρ2 pos hz2 (by rw [hρ2_other 67 (by decide) (by decide)]; exact hw) hρ2_70
      (by rw [hρ2_71, hρ2_other 67 (by decide) (by decide)]; omega)
      (by rw [hρ2_other 62 (by decide) (by decide), hρ2_other 67 (by decide) (by decide)]; exact hMm)
      (by rw [hρ2_other 69 (by decide) (by decide), hρ2_other 67 (by decide) (by decide), hρ2_other 68 (by decide) (by decide)]; exact hPm)
      (by rw [hρ2_other 62 (by decide) (by decide), hρ2_other 67 (by decide) (by decide), hρ2_other 69 (by decide) (by decide), hρ2_other 68 (by decide) (by decide)]; exact hMP)
    rw [hρ2_71, hρ2_other 62 (by decide) (by decide), hρ2_other 67 (by decide) (by decide),
        hρ2_other 68 (by decide) (by decide), hρ2_other 69 (by decide) (by decide)] at s3
    set ρ3 := setR (setR ρ2 70 0) 71 (2 + (ρ 67 - 1))
    have s4 := zeroReg_spec (w := w) (71 : Fin 78) (2 + (ρ 67 - 1)) ρ3 pos (by simp [ρ3, setR_same])
    have hfin : setR ρ3 71 0 = ρ := by
      funext i; by_cases h1 : i = 71
      · subst h1; simp [setR_same, hz71]
      · by_cases h0 : i = 70
        · subst h0; simp [ρ3, setR_other, setR_same, hz70]
        · simp [ρ3, setR_other _ _ h1, setR_other _ _ h0, hρ2_other i h0 h1]
    rw [hfin] at s4
    have hAll := runs_seq s0 (runs_seq s1 (runs_seq s2 (runs_seq s3 s4)))
    simp only [List.nil_append, List.append_nil] at hAll
    rw [nrSlice_eq_scanNthRootsG, show ρ 67 - 1 + 1 = ρ 67 by omega] at hAll
    have hmul : (ρ 67 - 1) * (nrStepCost (ρ 67) m + 8) ≤ ρ 67 * (nrStepCost (ρ 67) m + 8) :=
      Nat.mul_le_mul_right _ (by omega)
    refine runs_mono ?_ hAll
    unfold scanNthRootsCost; omega
  · simp only [emitScanNthRoots77, ↓reduceIte]
    have s2 := addCopies_spec (w := w) (67 : Fin 78) 71 72 (by decide) (by decide) (by decide) 1 ρ1 pos (by rw [hρ1_other 72 (by decide)]; exact hz72)
    set ρ2 := setR ρ1 71 (ρ1 71 + 1 * ρ1 67)
    have hρ2_other : ∀ i : Fin 78, i ≠ 70 → i ≠ 71 → ρ2 i = ρ i := fun i h0 h1 => by
      simp [ρ2, setR_other _ _ h1, hρ1_other i h0]
    have hρ2_70 : ρ2 70 = ρ 67 - 1 := by simp [ρ2, setR_other, hρ1_70]
    have hρ2_71 : ρ2 71 = ρ 67 := by simp [ρ2, setR_same, hρ1_other 71 (by decide), hρ1_other 67 (by decide), hz71]
    have hz2 : LoopZero77 ρ2 := fun i hi => by
      rw [hρ2_other i (Fin.ne_of_val_ne (by omega)) (Fin.ne_of_val_ne (by omega))]
      exact hz i (by omega)
    have s3 := emitScanNthRoots77_loop_rev (m := m) (w := w) (ρ 67 - 1) ρ2 pos hz2 (by rw [hρ2_other 67 (by decide) (by decide)]; exact hw) hρ2_70
      (by rw [hρ2_71]; omega)
      (by rw [hρ2_71, hρ2_other 67 (by decide) (by decide)]; omega)
      (by rw [hρ2_other 62 (by decide) (by decide), hρ2_other 67 (by decide) (by decide)]; exact hMm)
      (by rw [hρ2_other 69 (by decide) (by decide), hρ2_other 67 (by decide) (by decide), hρ2_other 68 (by decide) (by decide)]; exact hPm)
      (by rw [hρ2_other 62 (by decide) (by decide), hρ2_other 67 (by decide) (by decide), hρ2_other 69 (by decide) (by decide), hρ2_other 68 (by decide) (by decide)]; exact hMP)
    rw [hρ2_71, hρ2_other 62 (by decide) (by decide), hρ2_other 67 (by decide) (by decide),
        hρ2_other 68 (by decide) (by decide), hρ2_other 69 (by decide) (by decide)] at s3
    set ρ3 := setR (setR ρ2 70 0) 71 (ρ 67 - (ρ 67 - 1))
    have s4 := zeroReg_spec (w := w) (71 : Fin 78) (ρ 67 - (ρ 67 - 1)) ρ3 pos (by simp [ρ3, setR_same])
    have hfin : setR ρ3 71 0 = ρ := by
      funext i; by_cases h1 : i = 71
      · subst h1; simp [setR_same, hz71]
      · by_cases h0 : i = 70
        · subst h0; simp [ρ3, setR_other, setR_same, hz70]
        · simp [ρ3, setR_other _ _ h1, setR_other _ _ h0, hρ2_other i h0 h1]
    rw [hfin] at s4
    have hAll := runs_seq s0 (runs_seq s1 (runs_seq s2 (runs_seq s3 s4)))
    simp only [List.nil_append, List.append_nil] at hAll
    rw [show ρ 67 + 1 - (ρ 67 - 1) = 2 by omega, nrSlice_eq_scanNthRootsG, show ρ 67 - 1 + 1 = ρ 67 by omega] at hAll
    have hmul : (ρ 67 - 1) * (nrStepCost (ρ 67) m + 8) ≤ ρ 67 * (nrStepCost (ρ 67) m + 8) :=
      Nat.mul_le_mul_right _ (by omega)
    have h1_67 : ρ1 67 = ρ 67 := hρ1_other 67 (by decide)
    rw [h1_67] at hAll
    refine runs_mono ?_ hAll
    unfold scanNthRootsCost; omega

private def cfSlice (Mb sm sa sq sc db gb fl sub w : Nat) : Nat → Nat → List AG
  | _, 0 => []
  | t, c + 1 =>
    (cfCandCleanG sm sa sc sq gb w t sub ++
     tryCandStepG Mb db gb (fl + 3 + w + t) w sub ++
     cfCandCleanG sm sa sc sq gb w t sub) ++
    cfSlice Mb sm sa sq sc db gb fl sub w (t + 1) c

private theorem cfSlice_append (Mb sm sa sq sc db gb fl sub w : Nat) :
    ∀ c t, cfSlice Mb sm sa sq sc db gb fl sub w t (c + 1) =
      cfSlice Mb sm sa sq sc db gb fl sub w t c ++
      (cfCandCleanG sm sa sc sq gb w (t + c) sub ++
       tryCandStepG Mb db gb (fl + 3 + w + (t + c)) w sub ++
       cfCandCleanG sm sa sc sq gb w (t + c) sub)
  | 0, t => by simp [cfSlice]
  | c + 1, t => by
    unfold cfSlice
    rw [cfSlice_append Mb sm sa sq sc db gb fl sub w c (t + 1), show t + 1 + c = t + (c + 1) by omega]; simp only [List.append_assoc]

private theorem cfSlice_eq_scanCFCandsG (Mb sm sa sq sc db gb fl sub w : Nat) :
    ∀ T, cfSlice Mb sm sa sq sc db gb fl sub w 0 T = scanCFCandsG Mb sm sa sq sc db gb fl sub w T
  | 0 => rfl
  | T + 1 => by
    rw [cfSlice_append, cfSlice_eq_scanCFCandsG Mb sm sa sq sc db gb fl sub w T]
    simp [scanCFCandsG, List.append_assoc]

/-- State-preserving `scanCFCandsG` emitter (`Stmt 77`, `TopZero77_8`). -/
def emitScanCFCands77 (rev : Bool) : Stmt 77 :=
  if rev then
    .seq (addCopies 68 70 72 1)
    (.seq (addCopies 68 71 72 1)
          (.whileNZ 70 (.seq (.dec 71) (.seq (emitCfStep77 true) (.dec 70)))))
  else
    .seq (addCopies 68 70 72 1)
    (.seq (.whileNZ 70 (.seq (emitCfStep77 false) (.seq (.inc 71) (.dec 70))))
          (zeroReg 71))

def scanCFCandsCost (T ww m : Nat) : Nat :=
  T * (cfStepCost T ww m + 8) + 40 * m + 40

private theorem emitScanCFCands77_loop_fwd {m : Nat} {w : List OutSym} :
    ∀ (c : Nat) (ρ : Regs 77) (pos : Nat),
      LoopZero77 ρ → 1 ≤ ρ 67 → ρ 70 = c → ρ 71 + c ≤ ρ 68 →
      ρ 62 + (ρ 67 + 1) ≤ m →
      ρ 69 + findSplitDivisorSize (ρ 67) (ρ 68) ≤ m →
      Out (ρ 62) (ρ 67 + 1) (ρ 69) (findSplitDivisorSize (ρ 67) (ρ 68)) →
      Runs w (.whileNZ 70 (.seq (emitCfStep77 false) (.seq (.inc 71) (.dec 70))))
        ρ pos (setR (setR ρ 70 0) 71 (ρ 71 + c)) pos (c * (cfStepCost (ρ 68) (ρ 67) m + 8) + 2)
        (encodeQuantumGates (compile m
          (cfSlice (ρ 62) (ρ 69 + fsdOffSm (ρ 67)) (ρ 69 + fsdOffSa (ρ 67))
            (ρ 69 + fsdOffSq (ρ 67)) (ρ 69 + fsdOffSc (ρ 67))
            (ρ 69 + fsdOffDb (ρ 67)) (ρ 69 + fsdOffGb (ρ 67))
            (ρ 69 + fsdOffFlags (ρ 67)) (ρ 69 + fsdOffSub (ρ 67) (ρ 68)) (ρ 67) (ρ 71) c)))
  | 0, ρ, pos, _, _, h70, _, _, _, _ => by
    have heq : setR (setR ρ 70 0) 71 (ρ 71 + 0) = ρ := by
      funext i; by_cases h1 : i = 71
      · subst h1; simp [setR_same]
      · by_cases h0 : i = 70
        · subst h0; simp [setR_other, setR_same, h70]
        · simp [setR_other _ _ h1, setR_other _ _ h0]
    rw [heq]; simpa [cfSlice, enc_nil] using runs_whileNZ_zero (w := w) (r := (70 : Fin 78)) (p := pos) (body := .seq (emitCfStep77 false) (.seq (.inc 71) (.dec 70))) h70
  | c + 1, ρ, pos, hz, hw, h70, htc, hMm, hPm, hMP => by
    have hstep := emitCfStep77_spec (m := m) (w := w) false ρ pos hz hw (by omega) hMm hPm hMP
    simp only [Bool.false_eq_true, ↓reduceIte] at hstep
    have hinc := runs_inc (w := w) (71 : Fin 78) ρ pos
    set ρ1 := setR ρ 71 (ρ 71 + 1)
    have hdec := runs_dec (w := w) (70 : Fin 78) ρ1 pos
    set ρ2 := setR ρ1 70 (ρ1 70 - 1)
    have hbody := runs_seq hstep (runs_seq hinc hdec)
    simp only [List.append_nil] at hbody
    have hρ2_other : ∀ i : Fin 78, i ≠ 70 → i ≠ 71 → ρ2 i = ρ i := fun i h0 h1 => by
      simp [ρ2, ρ1, setR_other _ _ h0, setR_other _ _ h1]
    have hρ2_70 : ρ2 70 = c := by simp [ρ2, ρ1, setR_same, setR_other, h70]
    have hρ2_71 : ρ2 71 = ρ 71 + 1 := by simp [ρ2, ρ1, setR_same, setR_other]
    have hz2 : LoopZero77 ρ2 := fun i hi => by
      rw [hρ2_other i (Fin.ne_of_val_ne (by omega)) (Fin.ne_of_val_ne (by omega))]; exact hz i hi
    have hih := emitScanCFCands77_loop_fwd (m := m) (w := w) c ρ2 pos hz2 (by rw [hρ2_other 67 (by decide) (by decide)]; exact hw) hρ2_70
      (by rw [hρ2_71, hρ2_other 68 (by decide) (by decide)]; omega)
      (by rw [hρ2_other 62 (by decide) (by decide), hρ2_other 67 (by decide) (by decide)]; exact hMm)
      (by rw [hρ2_other 69 (by decide) (by decide), hρ2_other 67 (by decide) (by decide), hρ2_other 68 (by decide) (by decide)]; exact hPm)
      (by rw [hρ2_other 62 (by decide) (by decide), hρ2_other 67 (by decide) (by decide), hρ2_other 69 (by decide) (by decide), hρ2_other 68 (by decide) (by decide)]; exact hMP)
    rw [hρ2_71, hρ2_other 62 (by decide) (by decide), hρ2_other 67 (by decide) (by decide),
        hρ2_other 68 (by decide) (by decide), hρ2_other 69 (by decide) (by decide)] at hih
    have hloop := runs_whileNZ_nz (by omega : ρ 70 ≠ 0) hbody hih
    have hfin : setR (setR ρ2 70 0) 71 (ρ 71 + 1 + c) = setR (setR ρ 70 0) 71 (ρ 71 + (c + 1)) := by
      funext i; by_cases h1 : i = 71
      · subst h1; simp [setR_same]; omega
      · by_cases h0 : i = 70
        · subst h0; simp [setR_other, setR_same]
        · simp [setR_other _ _ h1, setR_other _ _ h0, hρ2_other i h0 h1]
    rw [hfin, ← enc_app] at hloop
    have hcost : cfStepCost (ρ 68) (ρ 67) m + (1 + 2) + (c * (cfStepCost (ρ 68) (ρ 67) m + 8) + 2) + 4 ≤
        (c + 1) * (cfStepCost (ρ 68) (ρ 67) m + 8) + 2 := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    exact runs_mono hcost hloop

private theorem emitScanCFCands77_loop_rev {m : Nat} {w : List OutSym} :
    ∀ (c : Nat) (ρ : Regs 77) (pos : Nat),
      LoopZero77 ρ → 1 ≤ ρ 67 → ρ 70 = c → ρ 71 = c → c ≤ ρ 68 →
      ρ 62 + (ρ 67 + 1) ≤ m →
      ρ 69 + findSplitDivisorSize (ρ 67) (ρ 68) ≤ m →
      Out (ρ 62) (ρ 67 + 1) (ρ 69) (findSplitDivisorSize (ρ 67) (ρ 68)) →
      Runs w (.whileNZ 70 (.seq (.dec 71) (.seq (emitCfStep77 true) (.dec 70))))
        ρ pos (setR (setR ρ 70 0) 71 0) pos (c * (cfStepCost (ρ 68) (ρ 67) m + 8) + 2)
        (encodeQuantumGates (compile m
          (cfSlice (ρ 62) (ρ 69 + fsdOffSm (ρ 67)) (ρ 69 + fsdOffSa (ρ 67))
            (ρ 69 + fsdOffSq (ρ 67)) (ρ 69 + fsdOffSc (ρ 67))
            (ρ 69 + fsdOffDb (ρ 67)) (ρ 69 + fsdOffGb (ρ 67))
            (ρ 69 + fsdOffFlags (ρ 67)) (ρ 69 + fsdOffSub (ρ 67) (ρ 68)) (ρ 67) 0 c).reverse))
  | 0, ρ, pos, _, _, h70, h71, _, _, _, _ => by
    have heq : setR (setR ρ 70 0) 71 0 = ρ := by
      funext i; by_cases h1 : i = 71
      · subst h1; simp [setR_same, h71]
      · by_cases h0 : i = 70
        · subst h0; simp [setR_other, setR_same, h70]
        · simp [setR_other _ _ h1, setR_other _ _ h0]
    rw [heq]; simpa [cfSlice, enc_nil] using runs_whileNZ_zero (w := w) (r := (70 : Fin 78)) (p := pos) (body := .seq (.dec 71) (.seq (emitCfStep77 true) (.dec 70))) h70
  | c + 1, ρ, pos, hz, hw, h70, h71, hcT, hMm, hPm, hMP => by
    have hdec1 := runs_dec (w := w) (71 : Fin 78) ρ pos
    set ρ1 := setR ρ 71 (ρ 71 - 1)
    have hρ1_other : ∀ i : Fin 78, i ≠ 71 → ρ1 i = ρ i := fun i h => by simp [ρ1, setR_other _ _ h]
    have hρ1_71 : ρ1 71 = c := by simp [ρ1, setR_same, h71]
    have hz1 : LoopZero77 ρ1 := fun i hi => by rw [hρ1_other i (Fin.ne_of_val_ne (by omega))]; exact hz i hi
    have hstep := emitCfStep77_spec (m := m) (w := w) true ρ1 pos hz1 (by rw [hρ1_other 67 (by decide)]; exact hw)
      (by rw [hρ1_71, hρ1_other 68 (by decide)]; omega)
      (by rw [hρ1_other 62 (by decide), hρ1_other 67 (by decide)]; exact hMm)
      (by rw [hρ1_other 69 (by decide), hρ1_other 67 (by decide), hρ1_other 68 (by decide)]; exact hPm)
      (by rw [hρ1_other 62 (by decide), hρ1_other 67 (by decide), hρ1_other 69 (by decide), hρ1_other 68 (by decide)]; exact hMP)
    simp only [↓reduceIte] at hstep
    rw [hρ1_71, hρ1_other 62 (by decide), hρ1_other 67 (by decide), hρ1_other 68 (by decide), hρ1_other 69 (by decide)] at hstep
    have hdec0 := runs_dec (w := w) (70 : Fin 78) ρ1 pos
    set ρ2 := setR ρ1 70 (ρ1 70 - 1)
    have hbody := runs_seq hdec1 (runs_seq hstep hdec0)
    simp only [List.nil_append, List.append_nil] at hbody
    have hρ2_other : ∀ i : Fin 78, i ≠ 70 → i ≠ 71 → ρ2 i = ρ i := fun i h0 h1 => by
      simp [ρ2, setR_other _ _ h0, hρ1_other i h1]
    have hρ2_70 : ρ2 70 = c := by simp [ρ2, setR_same, hρ1_other 70 (by decide), h70]
    have hρ2_71 : ρ2 71 = c := by simp [ρ2, setR_other, hρ1_71]
    have hz2 : LoopZero77 ρ2 := fun i hi => by
      rw [hρ2_other i (Fin.ne_of_val_ne (by omega)) (Fin.ne_of_val_ne (by omega))]; exact hz i hi
    have hih := emitScanCFCands77_loop_rev (m := m) (w := w) c ρ2 pos hz2 (by rw [hρ2_other 67 (by decide) (by decide)]; exact hw) hρ2_70 hρ2_71
      (by rw [hρ2_other 68 (by decide) (by decide)]; omega)
      (by rw [hρ2_other 62 (by decide) (by decide), hρ2_other 67 (by decide) (by decide)]; exact hMm)
      (by rw [hρ2_other 69 (by decide) (by decide), hρ2_other 67 (by decide) (by decide), hρ2_other 68 (by decide) (by decide)]; exact hPm)
      (by rw [hρ2_other 62 (by decide) (by decide), hρ2_other 67 (by decide) (by decide), hρ2_other 69 (by decide) (by decide), hρ2_other 68 (by decide) (by decide)]; exact hMP)
    rw [hρ2_other 62 (by decide) (by decide), hρ2_other 67 (by decide) (by decide),
        hρ2_other 68 (by decide) (by decide), hρ2_other 69 (by decide) (by decide)] at hih
    have hloop := runs_whileNZ_nz (by omega : ρ 70 ≠ 0) hbody hih
    have hfin : setR (setR ρ2 70 0) 71 0 = setR (setR ρ 70 0) 71 0 := by
      funext i; by_cases h1 : i = 71
      · subst h1; simp [setR_same]
      · by_cases h0 : i = 70
        · subst h0; simp [setR_other, setR_same]
        · simp [setR_other _ _ h1, setR_other _ _ h0, hρ2_other i h0 h1]
    rw [hfin, ← enc_app] at hloop
    have hrev_eq :
        ((cfCandCleanG (ρ 69 + fsdOffSm (ρ 67)) (ρ 69 + fsdOffSa (ρ 67)) (ρ 69 + fsdOffSc (ρ 67))
            (ρ 69 + fsdOffSq (ρ 67)) (ρ 69 + fsdOffGb (ρ 67)) (ρ 67) c (ρ 69 + fsdOffSub (ρ 67) (ρ 68))).reverse ++
         (tryCandStepG (ρ 62) (ρ 69 + fsdOffDb (ρ 67)) (ρ 69 + fsdOffGb (ρ 67))
            (ρ 69 + fsdOffFlags (ρ 67) + 3 + ρ 67 + c) (ρ 67) (ρ 69 + fsdOffSub (ρ 67) (ρ 68))).reverse ++
         (cfCandCleanG (ρ 69 + fsdOffSm (ρ 67)) (ρ 69 + fsdOffSa (ρ 67)) (ρ 69 + fsdOffSc (ρ 67))
            (ρ 69 + fsdOffSq (ρ 67)) (ρ 69 + fsdOffGb (ρ 67)) (ρ 67) c (ρ 69 + fsdOffSub (ρ 67) (ρ 68))).reverse) ++
        (cfSlice (ρ 62) (ρ 69 + fsdOffSm (ρ 67)) (ρ 69 + fsdOffSa (ρ 67)) (ρ 69 + fsdOffSq (ρ 67))
          (ρ 69 + fsdOffSc (ρ 67)) (ρ 69 + fsdOffDb (ρ 67)) (ρ 69 + fsdOffGb (ρ 67))
          (ρ 69 + fsdOffFlags (ρ 67)) (ρ 69 + fsdOffSub (ρ 67) (ρ 68)) (ρ 67) 0 c).reverse =
        (cfSlice (ρ 62) (ρ 69 + fsdOffSm (ρ 67)) (ρ 69 + fsdOffSa (ρ 67)) (ρ 69 + fsdOffSq (ρ 67))
          (ρ 69 + fsdOffSc (ρ 67)) (ρ 69 + fsdOffDb (ρ 67)) (ρ 69 + fsdOffGb (ρ 67))
          (ρ 69 + fsdOffFlags (ρ 67)) (ρ 69 + fsdOffSub (ρ 67) (ρ 68)) (ρ 67) 0 (c + 1)).reverse := by
      rw [cfSlice_append, Nat.zero_add, List.reverse_append, List.reverse_append, List.reverse_append]; simp only [List.append_assoc]
    rw [hrev_eq] at hloop
    have hcost : 2 + (cfStepCost (ρ 68) (ρ 67) m + 2) + (c * (cfStepCost (ρ 68) (ρ 67) m + 8) + 2) + 4 ≤
        (c + 1) * (cfStepCost (ρ 68) (ρ 67) m + 8) + 2 := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    exact runs_mono hcost hloop

theorem emitScanCFCands77_spec {m : Nat} {w : List OutSym} (rev : Bool)
    (ρ : Regs 77) (pos : Nat) (hz : TopZero77_8 ρ) (hw : 1 ≤ ρ 67)
    (hMm : ρ 62 + (ρ 67 + 1) ≤ m)
    (hPm : ρ 69 + findSplitDivisorSize (ρ 67) (ρ 68) ≤ m)
    (hMP : Out (ρ 62) (ρ 67 + 1) (ρ 69) (findSplitDivisorSize (ρ 67) (ρ 68))) :
    Runs w (emitScanCFCands77 rev) ρ pos ρ pos (scanCFCandsCost (ρ 68) (ρ 67) m)
      (encodeQuantumGates (compile m
        (let sm := ρ 69 + fsdOffSm (ρ 67)
         let sa := ρ 69 + fsdOffSa (ρ 67)
         let sq := ρ 69 + fsdOffSq (ρ 67)
         let sc := ρ 69 + fsdOffSc (ρ 67)
         let db := ρ 69 + fsdOffDb (ρ 67)
         let gb := ρ 69 + fsdOffGb (ρ 67)
         let fl := ρ 69 + fsdOffFlags (ρ 67)
         let sub := ρ 69 + fsdOffSub (ρ 67) (ρ 68)
         if rev then (scanCFCandsG (ρ 62) sm sa sq sc db gb fl sub (ρ 67) (ρ 68)).reverse
         else scanCFCandsG (ρ 62) sm sa sq sc db gb fl sub (ρ 67) (ρ 68)))) := by
  have hfsd : findSplitDivisorSize (ρ 67) (ρ 68) =
      fsdOffSub (ρ 67) (ρ 68) + (clampPairSize (ρ 67) + gcdSize (ρ 67) +
      PrimePowerAG.nrSize (ρ 67 + 1) (ρ 67) + cfCandSize (ρ 67) (ρ 68) + tryCandSize (ρ 67)) := rfl
  have hsub_eq := fsd_sub_eq (ρ 67) (ρ 68) (ρ 69)
  have hTm : ρ 68 ≤ m := by omega
  have hz72 : ρ 72 = 0 := hz 72 (Or.inr (by decide))
  have hz70 : ρ 70 = 0 := hz 70 (Or.inr (by decide))
  have hz71 : ρ 71 = 0 := hz 71 (Or.inr (by decide))
  cases rev
  · simp only [emitScanCFCands77, Bool.false_eq_true, ↓reduceIte]
    have s0 := addCopies_spec (w := w) (68 : Fin 78) 70 72 (by decide) (by decide) (by decide) 1 ρ pos hz72
    set ρ0 := setR ρ 70 (ρ 70 + 1 * ρ 68)
    have hρ0_70 : ρ0 70 = ρ 68 := by simp [ρ0, setR_same, hz70]
    have hρ0_other : ∀ i : Fin 78, i ≠ 70 → ρ0 i = ρ i := fun i h => by simp [ρ0, setR_other _ _ h]
    have hz0 : LoopZero77 ρ0 := fun i hi => by rw [hρ0_other i (Fin.ne_of_val_ne (by omega))]; exact hz i (by omega)
    have s1 := emitScanCFCands77_loop_fwd (m := m) (w := w) (ρ 68) ρ0 pos hz0 (by rw [hρ0_other 67 (by decide)]; exact hw) hρ0_70
      (by rw [hρ0_other 71 (by decide), hρ0_other 68 (by decide), hz71]; omega)
      (by rw [hρ0_other 62 (by decide), hρ0_other 67 (by decide)]; exact hMm)
      (by rw [hρ0_other 69 (by decide), hρ0_other 67 (by decide), hρ0_other 68 (by decide)]; exact hPm)
      (by rw [hρ0_other 62 (by decide), hρ0_other 67 (by decide), hρ0_other 69 (by decide), hρ0_other 68 (by decide)]; exact hMP)
    rw [hρ0_other 71 (by decide), hz71, Nat.zero_add, hρ0_other 62 (by decide), hρ0_other 67 (by decide),
        hρ0_other 68 (by decide), hρ0_other 69 (by decide)] at s1
    set ρ1 := setR (setR ρ0 70 0) 71 (ρ 68)
    have s2 := zeroReg_spec (w := w) (71 : Fin 78) (ρ 68) ρ1 pos (by simp [ρ1, setR_same])
    have hfin : setR ρ1 71 0 = ρ := by
      funext i; by_cases h1 : i = 71
      · subst h1; simp [setR_same, hz71]
      · by_cases h0 : i = 70
        · subst h0; simp [ρ1, setR_other, setR_same, hz70]
        · simp [ρ1, setR_other _ _ h1, setR_other _ _ h0, hρ0_other i h0]
    rw [hfin] at s2
    have hAll := runs_seq s0 (runs_seq s1 s2)
    simp only [List.nil_append, List.append_nil] at hAll
    rw [cfSlice_eq_scanCFCandsG] at hAll
    refine runs_mono ?_ hAll
    unfold scanCFCandsCost; omega
  · simp only [emitScanCFCands77, ↓reduceIte]
    have s0 := addCopies_spec (w := w) (68 : Fin 78) 70 72 (by decide) (by decide) (by decide) 1 ρ pos hz72
    set ρ0 := setR ρ 70 (ρ 70 + 1 * ρ 68)
    have s1 := addCopies_spec (w := w) (68 : Fin 78) 71 72 (by decide) (by decide) (by decide) 1 ρ0 pos (by simp [ρ0, setR_other, hz72])
    set ρ1 := setR ρ0 71 (ρ0 71 + 1 * ρ0 68)
    have hρ1_other : ∀ i : Fin 78, i ≠ 70 → i ≠ 71 → ρ1 i = ρ i := fun i h0 h1 => by
      simp [ρ1, ρ0, setR_other _ _ h0, setR_other _ _ h1]
    have hρ1_70 : ρ1 70 = ρ 68 := by simp [ρ1, ρ0, setR_other, setR_same, hz70]
    have hρ1_71 : ρ1 71 = ρ 68 := by simp [ρ1, ρ0, setR_other, setR_same, hz71]
    have hz1 : LoopZero77 ρ1 := fun i hi => by
      rw [hρ1_other i (Fin.ne_of_val_ne (by omega)) (Fin.ne_of_val_ne (by omega))]; exact hz i (by omega)
    have s2 := emitScanCFCands77_loop_rev (m := m) (w := w) (ρ 68) ρ1 pos hz1 (by rw [hρ1_other 67 (by decide) (by decide)]; exact hw) hρ1_70 hρ1_71
      (by rw [hρ1_other 68 (by decide) (by decide)]; omega)
      (by rw [hρ1_other 62 (by decide) (by decide), hρ1_other 67 (by decide) (by decide)]; exact hMm)
      (by rw [hρ1_other 69 (by decide) (by decide), hρ1_other 67 (by decide) (by decide), hρ1_other 68 (by decide) (by decide)]; exact hPm)
      (by rw [hρ1_other 62 (by decide) (by decide), hρ1_other 67 (by decide) (by decide), hρ1_other 69 (by decide) (by decide), hρ1_other 68 (by decide) (by decide)]; exact hMP)
    rw [hρ1_other 62 (by decide) (by decide), hρ1_other 67 (by decide) (by decide),
        hρ1_other 68 (by decide) (by decide), hρ1_other 69 (by decide) (by decide)] at s2
    have hfin : setR (setR ρ1 70 0) 71 0 = ρ := by
      funext i; by_cases h1 : i = 71
      · subst h1; simp [setR_same, hz71]
      · by_cases h0 : i = 70
        · subst h0; simp [setR_other, setR_same, hz70]
        · simp [setR_other _ _ h1, setR_other _ _ h0, hρ1_other i h0 h1]
    rw [hfin] at s2
    have hAll := runs_seq s0 (runs_seq s1 s2)
    simp only [List.nil_append] at hAll
    rw [cfSlice_eq_scanCFCandsG] at hAll
    have h0_68 : ρ0 68 = ρ 68 := by simp [ρ0, setR_other]
    rw [h0_68] at hAll
    refine runs_mono ?_ hAll
    unfold scanCFCandsCost; omega


private theorem topZero77_to_loopZero77 {ρ : Regs 77} (hz : TopZero77_8 ρ) : LoopZero77 ρ :=
  fun i hi => hz i (by omega)

/-- Load `0..5` = `(rN, rA, on, oa, w+1, sub)` for `emitClampPair25` (`isQC = false`: `Mb Ab sm sa`, `isQC = true`: `Qb Cb sq sc`). -/
private def loadClampCall77 (isQC : Bool) : Stmt 77 :=
  .seq (addCopies (if isQC then 64 else 62) 0 72 1)
  (.seq (addCopies (if isQC then 65 else 63) 1 72 1)
  (.seq (addCopies 69 2 72 1)
  (.seq (if isQC then .seq (addCopies 67 2 72 2) (addIncs 2 2) else .skip)
  (.seq (addCopies 69 3 72 1)
  (.seq (addCopies 67 3 72 (if isQC then 3 else 1))
  (.seq (addIncs 3 (if isQC then 3 else 1))
  (.seq (addCopies 67 4 72 1)
  (.seq (.inc 4)
  (.seq (addCopies 69 5 72 1)
  (.seq (addCopies 67 5 72 7)
  (.seq (addCopies 68 5 72 1)
        (addIncs 5 9))))))))))))

private def zeroClampCall77 : Stmt 77 :=
  .seq (zeroReg 0) (.seq (zeroReg 1) (.seq (zeroReg 2) (.seq (zeroReg 3) (.seq (zeroReg 4) (zeroReg 5)))))

private def clampCallRegs77 (isQC : Bool) (ρ : Regs 77) : Regs 77 :=
  setR (setR (setR (setR (setR (setR ρ
    0 (if isQC then ρ 64 else ρ 62))
    1 (if isQC then ρ 65 else ρ 63))
    2 (if isQC then ρ 69 + fsdOffSq (ρ 67) else ρ 69 + fsdOffSm (ρ 67)))
    3 (if isQC then ρ 69 + fsdOffSc (ρ 67) else ρ 69 + fsdOffSa (ρ 67)))
    4 (ρ 67 + 1))
    5 (ρ 69 + fsdOffSub (ρ 67) (ρ 68))

private theorem clampCallRegs77_ge6 (isQC : Bool) (ρ : Regs 77) (i : Fin 78) (hi : 6 ≤ i.val) :
    clampCallRegs77 isQC ρ i = ρ i := by
  unfold clampCallRegs77
  rw [setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 5 by omega)),
      setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 4 by omega)),
      setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 3 by omega)),
      setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 2 by omega)),
      setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 1 by omega)),
      setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 0 by omega))]

private theorem loadClampCall77_spec {m : Nat} {w : List OutSym} (isQC : Bool)
    (ρ : Regs 77) (pos : Nat) (hz : TopZero77_8 ρ)
    (hN : (if isQC then ρ 64 else ρ 62) ≤ m)
    (hA : (if isQC then ρ 65 else ρ 63) ≤ m)
    (h67 : ρ 67 ≤ m) (h68 : ρ 68 ≤ m) (h69 : ρ 69 ≤ m) :
    Runs w (loadClampCall77 isQC) ρ pos (clampCallRegs77 isQC ρ) pos (360 * m + 280) [] := by
  have hz72 : ρ 72 = 0 := hz 72 (Or.inr (by decide))
  have hneN : (if isQC then (64 : Fin 78) else 62) ≠ 0 := by cases isQC <;> decide
  have hneN72 : (if isQC then (64 : Fin 78) else 62) ≠ 72 := by cases isQC <;> decide
  have hneA : (if isQC then (65 : Fin 78) else 63) ≠ 1 := by cases isQC <;> decide
  have hneA72 : (if isQC then (65 : Fin 78) else 63) ≠ 72 := by cases isQC <;> decide
  have hneA0 : (if isQC then (65 : Fin 78) else 63) ≠ 0 := by cases isQC <;> decide
  have s0 := addCopies_spec (w := w) (if isQC then (64 : Fin 78) else 62) 0 72 hneN hneN72 (by decide) 1 ρ pos hz72
  set ρ0 := setR ρ 0 (ρ 0 + 1 * ρ (if isQC then 64 else 62))
  have s1 := addCopies_spec (w := w) (if isQC then (65 : Fin 78) else 63) 1 72 hneA hneA72 (by decide) 1 ρ0 pos (by simp [ρ0, setR_other, hz72])
  set ρ1 := setR ρ0 1 (ρ0 1 + 1 * ρ0 (if isQC then 65 else 63))
  have s2 := addCopies_spec (w := w) (69 : Fin 78) 2 72 (by decide) (by decide) (by decide) 1 ρ1 pos (by simp [ρ1, ρ0, setR_other, hz72])
  set ρ2 := setR ρ1 2 (ρ1 2 + 1 * ρ1 69)
  set ρ3 := setR ρ2 2 (ρ2 2 + (if isQC then 2 * ρ2 67 + 2 else 0))
  have s3 : Runs w (if isQC then .seq (addCopies 67 2 72 2) (addIncs 2 2) else .skip) ρ2 pos ρ3 pos (40 * m + 30) [] := by
    cases isQC
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have heq : ρ3 = ρ2 := by funext i; dsimp only [ρ3]; by_cases h : i = 2 <;> simp [h, setR_same, setR_other]
      rw [heq]; exact ⟨0, by omega, Exec.skip ρ2 pos⟩
    · simp only [↓reduceIte]
      have ha := addCopies_spec (w := w) (67 : Fin 78) 2 72 (by decide) (by decide) (by decide) 2 ρ2 pos (by simp [ρ2, ρ1, ρ0, setR_other, hz72])
      set τ := setR ρ2 2 (ρ2 2 + 2 * ρ2 67)
      have hb := addIncs_spec (w := w) (2 : Fin 78) 2 τ pos
      have hseq := runs_seq ha hb; simp only [List.nil_append] at hseq
      have heq : setR τ 2 (τ 2 + 2) = ρ3 := by
        funext i; by_cases h : i = 2
        · subst h; simp [ρ3, τ, setR_same]; omega
        · simp [ρ3, τ, setR_other _ _ h]
      rw [heq] at hseq
      have h2_67 : ρ2 67 = ρ 67 := by simp [ρ2, ρ1, ρ0, setR_other]
      exact runs_mono (by rw [h2_67]; omega) hseq
  have h3_72 : ρ3 72 = 0 := by simp [ρ3, ρ2, ρ1, ρ0, setR_other, hz72]
  have s4 := addCopies_spec (w := w) (69 : Fin 78) 3 72 (by decide) (by decide) (by decide) 1 ρ3 pos h3_72
  set ρ4 := setR ρ3 3 (ρ3 3 + 1 * ρ3 69)
  have s5 := addCopies_spec (w := w) (67 : Fin 78) 3 72 (by decide) (by decide) (by decide) (if isQC then 3 else 1) ρ4 pos (by simp [ρ4, setR_other, h3_72])
  set ρ5 := setR ρ4 3 (ρ4 3 + (if isQC then 3 else 1) * ρ4 67)
  have s6 := addIncs_spec (w := w) (3 : Fin 78) (if isQC then 3 else 1) ρ5 pos
  set ρ6 := setR ρ5 3 (ρ5 3 + (if isQC then 3 else 1))
  have s7 := addCopies_spec (w := w) (67 : Fin 78) 4 72 (by decide) (by decide) (by decide) 1 ρ6 pos (by simp [ρ6, ρ5, ρ4, setR_other, h3_72])
  set ρ7 := setR ρ6 4 (ρ6 4 + 1 * ρ6 67)
  have s8 := runs_inc (w := w) (4 : Fin 78) ρ7 pos
  set ρ8 := setR ρ7 4 (ρ7 4 + 1)
  have s9 := addCopies_spec (w := w) (69 : Fin 78) 5 72 (by decide) (by decide) (by decide) 1 ρ8 pos (by simp [ρ8, ρ7, ρ6, ρ5, ρ4, setR_other, h3_72])
  set ρ9 := setR ρ8 5 (ρ8 5 + 1 * ρ8 69)
  have s10 := addCopies_spec (w := w) (67 : Fin 78) 5 72 (by decide) (by decide) (by decide) 7 ρ9 pos (by simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, setR_other, h3_72])
  set ρ10 := setR ρ9 5 (ρ9 5 + 7 * ρ9 67)
  have s11 := addCopies_spec (w := w) (68 : Fin 78) 5 72 (by decide) (by decide) (by decide) 1 ρ10 pos (by simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, setR_other, h3_72])
  set ρ11 := setR ρ10 5 (ρ10 5 + 1 * ρ10 68)
  have s12 := addIncs_spec (w := w) (5 : Fin 78) 9 ρ11 pos
  set ρ12 := setR ρ11 5 (ρ11 5 + 9)
  have hseq := runs_seq s0 (runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5
    (runs_seq s6 (runs_seq s7 (runs_seq s8 (runs_seq s9 (runs_seq s10 (runs_seq s11 s12)))))))))))
  simp only [List.nil_append] at hseq
  have hEq : ρ12 = clampCallRegs77 isQC ρ := by
    funext i; rcases i with ⟨v, hv⟩
    have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ 6 ≤ v := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | hge
    · change ρ12 0 = clampCallRegs77 isQC ρ 0
      cases isQC <;> simp [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, clampCallRegs77, setR_other, setR_same, hz 0 (Or.inl (by decide))]
    · change ρ12 1 = clampCallRegs77 isQC ρ 1
      cases isQC <;> simp [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, clampCallRegs77, setR_other, setR_same, hz 1 (Or.inl (by decide))]
    · change ρ12 2 = clampCallRegs77 isQC ρ 2
      cases isQC <;> simp [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, clampCallRegs77, fsdOffSm, fsdOffSq, setR_other, setR_same, hz 2 (Or.inl (by decide))] <;> omega
    · change ρ12 3 = clampCallRegs77 isQC ρ 3
      cases isQC <;> simp [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, clampCallRegs77, fsdOffSa, fsdOffSc, setR_other, setR_same, hz 3 (Or.inl (by decide))] <;> omega
    · change ρ12 4 = clampCallRegs77 isQC ρ 4
      simp [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, clampCallRegs77, setR_other, setR_same, hz 4 (Or.inl (by decide))]
    · change ρ12 5 = clampCallRegs77 isQC ρ 5
      simp [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, clampCallRegs77, fsd_sub_eq, setR_other, setR_same, hz 5 (Or.inl (by decide))]
    · rw [clampCallRegs77_ge6 isQC ρ ⟨v, hv⟩ hge]
      dsimp only [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0]
      rw [setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 5 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 5 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 5 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 5 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 4 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 4 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 3 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 3 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 3 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 2 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 2 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 1 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 0 by omega))]
  rw [hEq] at hseq
  refine runs_mono ?_ hseq
  have h0_A : ρ0 (if isQC then 65 else 63) = ρ (if isQC then 65 else 63) := by simp [ρ0, setR_other _ _ hneA0]
  have h1_69 : ρ1 69 = ρ 69 := by simp [ρ1, ρ0, setR_other]
  have h3_69 : ρ3 69 = ρ 69 := by simp [ρ3, ρ2, ρ1, ρ0, setR_other]
  have h4_67 : ρ4 67 = ρ 67 := by simp [ρ4, ρ3, ρ2, ρ1, ρ0, setR_other]
  have h6_67 : ρ6 67 = ρ 67 := by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other]
  have h8_69 : ρ8 69 = ρ 69 := by simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other]
  have h9_67 : ρ9 67 = ρ 67 := by simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other]
  have h10_68 : ρ10 68 = ρ 68 := by simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other]
  rw [h0_A, h1_69, h3_69, h4_67, h6_67, h8_69, h9_67, h10_68]
  cases isQC <;> simp at hN hA ⊢ <;> omega

private theorem zeroClampCall77_spec {m : Nat} {w : List OutSym} (isQC : Bool)
    (ρ : Regs 77) (pos : Nat) (hz : TopZero77_8 ρ)
    (hN : (if isQC then ρ 64 else ρ 62) ≤ m)
    (hA : (if isQC then ρ 65 else ρ 63) ≤ m)
    (hON : (if isQC then ρ 69 + fsdOffSq (ρ 67) else ρ 69 + fsdOffSm (ρ 67)) ≤ m)
    (hOA : (if isQC then ρ 69 + fsdOffSc (ρ 67) else ρ 69 + fsdOffSa (ρ 67)) ≤ m)
    (hw1 : ρ 67 + 1 ≤ m) (hsub : ρ 69 + fsdOffSub (ρ 67) (ρ 68) ≤ m) :
    Runs w zeroClampCall77 (clampCallRegs77 isQC ρ) pos ρ pos (40 * m + 30) [] := by
  set σ := clampCallRegs77 isQC ρ
  have s0 := zeroReg_spec (w := w) (0 : Fin 78) (if isQC then ρ 64 else ρ 62) σ pos (by simp [σ, clampCallRegs77, setR_other, setR_same])
  set ρ0 := setR σ 0 0
  have s1 := zeroReg_spec (w := w) (1 : Fin 78) (if isQC then ρ 65 else ρ 63) ρ0 pos (by simp [ρ0, σ, clampCallRegs77, setR_other, setR_same])
  set ρ1 := setR ρ0 1 0
  have s2 := zeroReg_spec (w := w) (2 : Fin 78) (if isQC then ρ 69 + fsdOffSq (ρ 67) else ρ 69 + fsdOffSm (ρ 67)) ρ1 pos (by simp [ρ1, ρ0, σ, clampCallRegs77, setR_other, setR_same])
  set ρ2 := setR ρ1 2 0
  have s3 := zeroReg_spec (w := w) (3 : Fin 78) (if isQC then ρ 69 + fsdOffSc (ρ 67) else ρ 69 + fsdOffSa (ρ 67)) ρ2 pos (by simp [ρ2, ρ1, ρ0, σ, clampCallRegs77, setR_other, setR_same])
  set ρ3 := setR ρ2 3 0
  have s4 := zeroReg_spec (w := w) (4 : Fin 78) (ρ 67 + 1) ρ3 pos (by simp [ρ3, ρ2, ρ1, ρ0, σ, clampCallRegs77, setR_other, setR_same])
  set ρ4 := setR ρ3 4 0
  have s5 := zeroReg_spec (w := w) (5 : Fin 78) (ρ 69 + fsdOffSub (ρ 67) (ρ 68)) ρ4 pos (by simp [ρ4, ρ3, ρ2, ρ1, ρ0, σ, clampCallRegs77, setR_other, setR_same])
  set ρ5 := setR ρ4 5 0
  have hseq := runs_seq s0 (runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 s5))))
  simp only [List.nil_append] at hseq
  have hEq : ρ5 = ρ := by
    funext i; rcases i with ⟨v, hv⟩
    have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ 6 ≤ v := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | hge
    · change ρ5 0 = ρ 0; simp [ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 0 (Or.inl (by decide))]
    · change ρ5 1 = ρ 1; simp [ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 1 (Or.inl (by decide))]
    · change ρ5 2 = ρ 2; simp [ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 2 (Or.inl (by decide))]
    · change ρ5 3 = ρ 3; simp [ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 3 (Or.inl (by decide))]
    · change ρ5 4 = ρ 4; simp [ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 4 (Or.inl (by decide))]
    · change ρ5 5 = ρ 5; simp [ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_same, hz 5 (Or.inl (by decide))]
    · dsimp only [ρ5, ρ4, ρ3, ρ2, ρ1, ρ0]
      rw [setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 5 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 4 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 3 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 2 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 1 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 0 by omega))]
      exact clampCallRegs77_ge6 isQC ρ ⟨v, hv⟩ hge
  rw [hEq] at hseq
  exact runs_mono (by omega) hseq

/-- Emit `[AG.x (gb + 1)]` on `Stmt 77`. -/
private def emitXGb1_77 : Stmt 77 :=
  .seq (addCopies 69 0 72 1)
  (.seq (addCopies 67 0 72 5)
  (.seq (addIncs 0 5)
  (.seq (liftStmtRS (by decide : 25 ≤ 77) (emitXOff 0 1))
        (zeroReg 0))))

private theorem emitXGb1_77_spec {m : Nat} {w : List OutSym} (ρ : Regs 77) (pos : Nat)
    (hz : TopZero77_8 ρ) (hgb1 : ρ 69 + fsdOffGb (ρ 67) + 1 < m) :
    Runs w emitXGb1_77 ρ pos ρ pos (300 * m + 160)
      (encodeQuantumGates (compile m [AG.x (ρ 69 + fsdOffGb (ρ 67) + 1)])) := by
  have hgb_eq := fsd_gb_eq (ρ 67) (ρ 69)
  have hz72 : ρ 72 = 0 := hz 72 (Or.inr (by decide))
  have s0 := addCopies_spec (w := w) (69 : Fin 78) 0 72 (by decide) (by decide) (by decide) 1 ρ pos hz72
  set ρ0 := setR ρ 0 (ρ 0 + 1 * ρ 69)
  have s1 := addCopies_spec (w := w) (67 : Fin 78) 0 72 (by decide) (by decide) (by decide) 5 ρ0 pos (by simp [ρ0, setR_other, hz72])
  set ρ1 := setR ρ0 0 (ρ0 0 + 5 * ρ0 67)
  have s2 := addIncs_spec (w := w) (0 : Fin 78) 5 ρ1 pos
  set ρ2 := setR ρ1 0 (ρ1 0 + 5)
  have hρ2_0 : ρ2 0 = ρ 69 + fsdOffGb (ρ 67) := by
    simp [ρ2, ρ1, ρ0, setR_same, setR_other, hz 0 (Or.inl (by decide)), hgb_eq]
  have hz14 : ZeroFrom 14 (fun i : Fin 26 => ρ2 (liftRegRS (by decide : 25 ≤ 77) i)) := by
    intro i hi; change ρ2 ⟨i.val, by omega⟩ = 0
    dsimp only [ρ2, ρ1, ρ0]
    rw [setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 0 by omega)),
        setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 0 by omega)),
        setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 0 by omega))]
    exact hz ⟨i.val, by omega⟩ (Or.inl (by dsimp; omega))
  have s3' := emitXOff_spec (m := m) (w := w) 0 (by decide) 1
    (fun i : Fin 26 => ρ2 (liftRegRS (by decide : 25 ≤ 77) i)) pos hz14 (by change ρ2 0 + 1 < m; omega)
  change Runs w (emitXOff 0 1) _ pos _ pos (162 * m + 50) (encodeQuantumGates (compile m [AG.x (ρ2 0 + 1)])) at s3'
  rw [hρ2_0] at s3'
  have s3 := runs_liftStmtRS_preserve (by decide : 25 ≤ 77) s3'
  have s4 := zeroReg_spec (w := w) (0 : Fin 78) (ρ 69 + fsdOffGb (ρ 67)) ρ2 pos hρ2_0
  have hfin : setR ρ2 0 0 = ρ := by
    funext i; by_cases h : i = 0
    · subst h; simp [setR_same, hz 0 (Or.inl (by decide))]
    · simp [ρ2, ρ1, ρ0, setR_other _ _ h]
  rw [hfin] at s4
  have hseq := runs_seq s0 (runs_seq s1 (runs_seq s2 (runs_seq s3 s4)))
  simp only [List.nil_append, List.append_nil] at hseq
  have h0_67 : ρ0 67 = ρ 67 := by simp [ρ0, setR_other]
  rw [h0_67] at hseq
  exact runs_mono (by omega) hseq

/-- Load `0..5` = `(sa, sm, gb, w, w+1, sub)` for `emitGcdCleanAt` / `Rev`. -/
private def loadGcdCall77 : Stmt 77 :=
  .seq (addCopies 69 0 72 1)
  (.seq (addCopies 67 0 72 1)
  (.seq (.inc 0)
  (.seq (addCopies 69 1 72 1)
  (.seq (addCopies 69 2 72 1)
  (.seq (addCopies 67 2 72 5)
  (.seq (addIncs 2 5)
  (.seq (addCopies 67 3 72 1)
  (.seq (addCopies 67 4 72 1)
  (.seq (.inc 4)
  (.seq (addCopies 69 5 72 1)
  (.seq (addCopies 67 5 72 7)
  (.seq (addCopies 68 5 72 1)
        (addIncs 5 9)))))))))))))

private def gcdCallRegs77 (ρ : Regs 77) : Regs 77 :=
  setR (setR (setR (setR (setR (setR ρ
    0 (ρ 69 + fsdOffSa (ρ 67)))
    1 (ρ 69 + fsdOffSm (ρ 67)))
    2 (ρ 69 + fsdOffGb (ρ 67)))
    3 (ρ 67))
    4 (ρ 67 + 1))
    5 (ρ 69 + fsdOffSub (ρ 67) (ρ 68))

private theorem gcdCallRegs77_ge6 (ρ : Regs 77) (i : Fin 78) (hi : 6 ≤ i.val) :
    gcdCallRegs77 ρ i = ρ i := by
  unfold gcdCallRegs77
  rw [setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 5 by omega)),
      setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 4 by omega)),
      setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 3 by omega)),
      setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 2 by omega)),
      setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 1 by omega)),
      setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 0 by omega))]

private theorem loadGcdCall77_spec {m : Nat} {w : List OutSym} (ρ : Regs 77) (pos : Nat)
    (hz : TopZero77_8 ρ) (h67 : ρ 67 ≤ m) (h68 : ρ 68 ≤ m) (h69 : ρ 69 ≤ m) :
    Runs w loadGcdCall77 ρ pos (gcdCallRegs77 ρ) pos (360 * m + 280) [] := by
  have hz72 : ρ 72 = 0 := hz 72 (Or.inr (by decide))
  have s0 := addCopies_spec (w := w) (69 : Fin 78) 0 72 (by decide) (by decide) (by decide) 1 ρ pos hz72
  set ρ0 := setR ρ 0 (ρ 0 + 1 * ρ 69)
  have s1 := addCopies_spec (w := w) (67 : Fin 78) 0 72 (by decide) (by decide) (by decide) 1 ρ0 pos (by simp [ρ0, setR_other, hz72])
  set ρ1 := setR ρ0 0 (ρ0 0 + 1 * ρ0 67)
  have s2 := runs_inc (w := w) (0 : Fin 78) ρ1 pos
  set ρ2 := setR ρ1 0 (ρ1 0 + 1)
  have s3 := addCopies_spec (w := w) (69 : Fin 78) 1 72 (by decide) (by decide) (by decide) 1 ρ2 pos (by simp [ρ2, ρ1, ρ0, setR_other, hz72])
  set ρ3 := setR ρ2 1 (ρ2 1 + 1 * ρ2 69)
  have s4 := addCopies_spec (w := w) (69 : Fin 78) 2 72 (by decide) (by decide) (by decide) 1 ρ3 pos (by simp [ρ3, ρ2, ρ1, ρ0, setR_other, hz72])
  set ρ4 := setR ρ3 2 (ρ3 2 + 1 * ρ3 69)
  have s5 := addCopies_spec (w := w) (67 : Fin 78) 2 72 (by decide) (by decide) (by decide) 5 ρ4 pos (by simp [ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz72])
  set ρ5 := setR ρ4 2 (ρ4 2 + 5 * ρ4 67)
  have s6 := addIncs_spec (w := w) (2 : Fin 78) 5 ρ5 pos
  set ρ6 := setR ρ5 2 (ρ5 2 + 5)
  have s7 := addCopies_spec (w := w) (67 : Fin 78) 3 72 (by decide) (by decide) (by decide) 1 ρ6 pos (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz72])
  set ρ7 := setR ρ6 3 (ρ6 3 + 1 * ρ6 67)
  have s8 := addCopies_spec (w := w) (67 : Fin 78) 4 72 (by decide) (by decide) (by decide) 1 ρ7 pos (by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz72])
  set ρ8 := setR ρ7 4 (ρ7 4 + 1 * ρ7 67)
  have s9 := runs_inc (w := w) (4 : Fin 78) ρ8 pos
  set ρ9 := setR ρ8 4 (ρ8 4 + 1)
  have s10 := addCopies_spec (w := w) (69 : Fin 78) 5 72 (by decide) (by decide) (by decide) 1 ρ9 pos (by simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz72])
  set ρ10 := setR ρ9 5 (ρ9 5 + 1 * ρ9 69)
  have s11 := addCopies_spec (w := w) (67 : Fin 78) 5 72 (by decide) (by decide) (by decide) 7 ρ10 pos (by simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz72])
  set ρ11 := setR ρ10 5 (ρ10 5 + 7 * ρ10 67)
  have s12 := addCopies_spec (w := w) (68 : Fin 78) 5 72 (by decide) (by decide) (by decide) 1 ρ11 pos (by simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz72])
  set ρ12 := setR ρ11 5 (ρ11 5 + 1 * ρ11 68)
  have s13 := addIncs_spec (w := w) (5 : Fin 78) 9 ρ12 pos
  set ρ13 := setR ρ12 5 (ρ12 5 + 9)
  have hseq := runs_seq s0 (runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5
    (runs_seq s6 (runs_seq s7 (runs_seq s8 (runs_seq s9 (runs_seq s10 (runs_seq s11 (runs_seq s12 s13))))))))))))
  simp only [List.nil_append] at hseq
  have hEq : ρ13 = gcdCallRegs77 ρ := by
    funext i; rcases i with ⟨v, hv⟩
    have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ 6 ≤ v := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | hge
    · change ρ13 0 = gcdCallRegs77 ρ 0; simp [ρ13, ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, gcdCallRegs77, fsdOffSa, setR_other, setR_same, hz 0 (Or.inl (by decide))]; omega
    · change ρ13 1 = gcdCallRegs77 ρ 1; simp [ρ13, ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, gcdCallRegs77, fsdOffSm, setR_other, setR_same, hz 1 (Or.inl (by decide))]
    · change ρ13 2 = gcdCallRegs77 ρ 2; simp [ρ13, ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, gcdCallRegs77, fsd_gb_eq, setR_other, setR_same, hz 2 (Or.inl (by decide))]
    · change ρ13 3 = gcdCallRegs77 ρ 3; simp [ρ13, ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, gcdCallRegs77, setR_other, setR_same, hz 3 (Or.inl (by decide))]
    · change ρ13 4 = gcdCallRegs77 ρ 4; simp [ρ13, ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, gcdCallRegs77, setR_other, setR_same, hz 4 (Or.inl (by decide))]
    · change ρ13 5 = gcdCallRegs77 ρ 5; simp [ρ13, ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, gcdCallRegs77, fsd_sub_eq, setR_other, setR_same, hz 5 (Or.inl (by decide))]
    · rw [gcdCallRegs77_ge6 ρ ⟨v, hv⟩ hge]
      dsimp only [ρ13, ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0]
      rw [setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 5 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 5 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 5 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 5 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 4 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 4 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 3 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 2 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 2 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 2 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 1 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 0 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 0 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 0 by omega))]
  rw [hEq] at hseq
  refine runs_mono ?_ hseq
  have h1 : ρ0 67 = ρ 67 := by simp [ρ0, setR_other]
  have h2 : ρ2 69 = ρ 69 := by simp [ρ2, ρ1, ρ0, setR_other]
  have h3 : ρ3 69 = ρ 69 := by simp [ρ3, ρ2, ρ1, ρ0, setR_other]
  have h4 : ρ4 67 = ρ 67 := by simp [ρ4, ρ3, ρ2, ρ1, ρ0, setR_other]
  have h5 : ρ6 67 = ρ 67 := by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other]
  have h6 : ρ7 67 = ρ 67 := by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other]
  have h7 : ρ9 69 = ρ 69 := by simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other]
  have h8 : ρ10 67 = ρ 67 := by simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other]
  have h9 : ρ11 68 = ρ 68 := by simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other]
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]; omega

private theorem zeroGcdCall77_spec {m : Nat} {w : List OutSym} (ρ : Regs 77) (pos : Nat)
    (hz : TopZero77_8 ρ)
    (hsa : ρ 69 + fsdOffSa (ρ 67) ≤ m) (hsm : ρ 69 + fsdOffSm (ρ 67) ≤ m)
    (hgb : ρ 69 + fsdOffGb (ρ 67) ≤ m) (hw1 : ρ 67 + 1 ≤ m)
    (hsub : ρ 69 + fsdOffSub (ρ 67) (ρ 68) ≤ m) :
    Runs w zeroClampCall77 (gcdCallRegs77 ρ) pos ρ pos (40 * m + 30) [] := by
  set σ := gcdCallRegs77 ρ
  have s0 := zeroReg_spec (w := w) (0 : Fin 78) (ρ 69 + fsdOffSa (ρ 67)) σ pos (by simp [σ, gcdCallRegs77, setR_other, setR_same])
  set ρ0 := setR σ 0 0
  have s1 := zeroReg_spec (w := w) (1 : Fin 78) (ρ 69 + fsdOffSm (ρ 67)) ρ0 pos (by simp [ρ0, σ, gcdCallRegs77, setR_other, setR_same])
  set ρ1 := setR ρ0 1 0
  have s2 := zeroReg_spec (w := w) (2 : Fin 78) (ρ 69 + fsdOffGb (ρ 67)) ρ1 pos (by simp [ρ1, ρ0, σ, gcdCallRegs77, setR_other, setR_same])
  set ρ2 := setR ρ1 2 0
  have s3 := zeroReg_spec (w := w) (3 : Fin 78) (ρ 67) ρ2 pos (by simp [ρ2, ρ1, ρ0, σ, gcdCallRegs77, setR_other, setR_same])
  set ρ3 := setR ρ2 3 0
  have s4 := zeroReg_spec (w := w) (4 : Fin 78) (ρ 67 + 1) ρ3 pos (by simp [ρ3, ρ2, ρ1, ρ0, σ, gcdCallRegs77, setR_other, setR_same])
  set ρ4 := setR ρ3 4 0
  have s5 := zeroReg_spec (w := w) (5 : Fin 78) (ρ 69 + fsdOffSub (ρ 67) (ρ 68)) ρ4 pos (by simp [ρ4, ρ3, ρ2, ρ1, ρ0, σ, gcdCallRegs77, setR_other, setR_same])
  set ρ5 := setR ρ4 5 0
  have hseq := runs_seq s0 (runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 s5))))
  simp only [List.nil_append] at hseq
  have hEq : ρ5 = ρ := by
    funext i; rcases i with ⟨v, hv⟩
    have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ 6 ≤ v := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | hge
    · change ρ5 0 = ρ 0; simp [ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 0 (Or.inl (by decide))]
    · change ρ5 1 = ρ 1; simp [ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 1 (Or.inl (by decide))]
    · change ρ5 2 = ρ 2; simp [ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 2 (Or.inl (by decide))]
    · change ρ5 3 = ρ 3; simp [ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 3 (Or.inl (by decide))]
    · change ρ5 4 = ρ 4; simp [ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 4 (Or.inl (by decide))]
    · change ρ5 5 = ρ 5; simp [ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_same, hz 5 (Or.inl (by decide))]
    · dsimp only [ρ5, ρ4, ρ3, ρ2, ρ1, ρ0]
      rw [setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 5 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 4 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 3 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 2 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 1 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 0 by omega))]
      exact gcdCallRegs77_ge6 ρ ⟨v, hv⟩ hge
  rw [hEq] at hseq
  exact runs_mono (by omega) hseq

/-- State-preserving `findSplitDivisorFwdG` emitter (`Stmt 77`, `TopZero77_8`). -/
def emitFindSplitDivisorFwd77 (rev : Bool) : Stmt 77 :=
  let p1 : Stmt 77 := .seq (loadClampCall77 false) (.seq (liftStmtRS (by decide : 25 ≤ 77) (emitClampPair25 rev 0 1 2 3 4 5)) zeroClampCall77)
  let p2 : Stmt 77 := .seq (loadClampCall77 true) (.seq (liftStmtRS (by decide : 25 ≤ 77) (emitClampPair25 rev 0 1 2 3 4 5)) zeroClampCall77)
  let p3 : Stmt 77 := .seq emitXGb1_77 (.seq (.seq (loadTryCall77 0 false false) (.seq (liftStmtRS (by decide : 49 ≤ 77) (emitTryCandStep49 rev)) zeroTryCall77)) emitXGb1_77)
  let gcdCall : Stmt 77 := .seq loadGcdCall77 (.seq (liftStmtRS (by decide : 37 ≤ 77) (if rev then emitGcdCleanRevAt 0 1 2 3 4 5 else emitGcdCleanAt 0 1 2 3 4 5)) zeroClampCall77)
  let p4 : Stmt 77 := .seq gcdCall (.seq (.seq (loadTryCall77 1 false false) (.seq (liftStmtRS (by decide : 49 ≤ 77) (emitTryCandStep49 rev)) zeroTryCall77)) gcdCall)
  let p5 : Stmt 77 := emitScanNthRoots77 rev
  let p6 : Stmt 77 := emitScanCFCands77 rev
  if rev then .seq p6 (.seq p5 (.seq p4 (.seq p3 (.seq p2 p1))))
  else .seq p1 (.seq p2 (.seq p3 (.seq p4 (.seq p5 p6))))

def findSplitDivisorFwdCost (T ww m : Nat) : Nat :=
  2 * clampPairCost ww m +
  2 * tryCandCost ww m +
  2 * ((ww + 1) * ((ww + 1) * ((ww + 1) * (48768 * m + 8412) + 64400 * m + 32600) + 57800 * m + 37000) + 3400 * m + 2100) +
  scanNthRootsCost ww m +
  scanCFCandsCost T ww m +
  4000 * m + 3000

theorem emitFindSplitDivisorFwd77_spec {m : Nat} {w : List OutSym} (rev : Bool)
    (ρ : Regs 77) (pos : Nat) (hz : TopZero77_8 ρ) (hw : 1 ≤ ρ 67)
    (hMm : ρ 62 + (ρ 67 + 1) ≤ m) (hAm : ρ 63 + (ρ 67 + 1) ≤ m)
    (hQm : ρ 64 + (ρ 67 + 1) ≤ m) (hCm : ρ 65 + (ρ 67 + 1) ≤ m)
    (hPm : ρ 69 + findSplitDivisorSize (ρ 67) (ρ 68) ≤ m)
    (hMP : Out (ρ 62) (ρ 67 + 1) (ρ 69) (findSplitDivisorSize (ρ 67) (ρ 68)))
    (hAP : Out (ρ 63) (ρ 67 + 1) (ρ 69) (findSplitDivisorSize (ρ 67) (ρ 68)))
    (hQP : Out (ρ 64) (ρ 67 + 1) (ρ 69) (findSplitDivisorSize (ρ 67) (ρ 68)))
    (hCP : Out (ρ 65) (ρ 67 + 1) (ρ 69) (findSplitDivisorSize (ρ 67) (ρ 68))) :
    Runs w (emitFindSplitDivisorFwd77 rev) ρ pos ρ pos (findSplitDivisorFwdCost (ρ 68) (ρ 67) m)
      (encodeQuantumGates (compile m
        (if rev then (findSplitDivisorFwdG (ρ 62) (ρ 63) (ρ 64) (ρ 65) (ρ 67) (ρ 68) (ρ 69)).reverse
         else findSplitDivisorFwdG (ρ 62) (ρ 63) (ρ 64) (ρ 65) (ρ 67) (ρ 68) (ρ 69)))) := by
  have hfsd : findSplitDivisorSize (ρ 67) (ρ 68) =
      fsdOffSub (ρ 67) (ρ 68) + (clampPairSize (ρ 67) + gcdSize (ρ 67) +
      PrimePowerAG.nrSize (ρ 67 + 1) (ρ 67) + cfCandSize (ρ 67) (ρ 68) + tryCandSize (ρ 67)) := rfl
  have hsub_eq := fsd_sub_eq (ρ 67) (ρ 68) (ρ 69)
  have hdb_eq := fsd_db_eq (ρ 67) (ρ 69)
  have hgb_eq := fsd_gb_eq (ρ 67) (ρ 69)
  have hfl_eq := fsd_fl_eq (ρ 67) (ρ 69)
  have hClamp : ∀ (isQC : Bool),
      Runs w (.seq (loadClampCall77 isQC) (.seq (liftStmtRS (by decide : 25 ≤ 77) (emitClampPair25 rev 0 1 2 3 4 5)) zeroClampCall77))
        ρ pos ρ pos ((360 * m + 280) + (clampPairCost (ρ 67) m + (40 * m + 30)))
        (encodeQuantumGates (compile m
          (let rN := if isQC then ρ 64 else ρ 62
           let rA := if isQC then ρ 65 else ρ 63
           let on := if isQC then ρ 69 + fsdOffSq (ρ 67) else ρ 69 + fsdOffSm (ρ 67)
           let oa := if isQC then ρ 69 + fsdOffSc (ρ 67) else ρ 69 + fsdOffSa (ρ 67)
           if rev then (clampPairG rN rA on oa (ρ 67) (ρ 69 + fsdOffSub (ρ 67) (ρ 68))).reverse
           else clampPairG rN rA on oa (ρ 67) (ρ 69 + fsdOffSub (ρ 67) (ρ 68))))) := by
    intro isQC
    have hL := loadClampCall77_spec (m := m) (w := w) isQC ρ pos hz
      (by cases isQC <;> simp <;> omega) (by cases isQC <;> simp <;> omega) (by omega) (by omega) (by omega)
    set σ := clampCallRegs77 isQC ρ
    have h0 : σ 0 = if isQC then ρ 64 else ρ 62 := by simp [σ, clampCallRegs77, setR_other, setR_same]
    have h1 : σ 1 = if isQC then ρ 65 else ρ 63 := by simp [σ, clampCallRegs77, setR_other, setR_same]
    have h2 : σ 2 = if isQC then ρ 69 + fsdOffSq (ρ 67) else ρ 69 + fsdOffSm (ρ 67) := by simp [σ, clampCallRegs77, setR_other, setR_same]
    have h3 : σ 3 = if isQC then ρ 69 + fsdOffSc (ρ 67) else ρ 69 + fsdOffSa (ρ 67) := by simp [σ, clampCallRegs77, setR_other, setR_same]
    have h4 : σ 4 = ρ 67 + 1 := by simp [σ, clampCallRegs77, setR_other, setR_same]
    have h5 : σ 5 = ρ 69 + fsdOffSub (ρ 67) (ρ 68) := by simp [σ, clampCallRegs77, setR_same]
    have hz14 : ZeroFrom 14 (fun i : Fin 26 => σ (liftRegRS (by decide : 25 ≤ 77) i)) := by
      intro i hi; change σ ⟨i.val, by omega⟩ = 0
      dsimp only [σ]; rw [clampCallRegs77_ge6 isQC ρ ⟨i.val, by omega⟩ (by dsimp; omega)]
      exact hz ⟨i.val, by omega⟩ (Or.inl (by dsimp; omega))
    have hB' := emitClampPair25_spec (m := m) (w := w) rev 0 1 2 3 4 5
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (ρ 67)
      (fun i : Fin 26 => σ (liftRegRS (by decide : 25 ≤ 77) i)) pos hz14
      (by change σ 4 = ρ 67 + 1; exact h4)
      (by change σ 0 + (ρ 67 + 1) ≤ m; rw [h0]; cases isQC <;> simp <;> omega)
      (by change σ 1 + (ρ 67 + 1) ≤ m; rw [h1]; cases isQC <;> simp <;> omega)
      (by change σ 2 + (ρ 67 + 1) ≤ m; rw [h2]; cases isQC <;> simp [fsdOffSm, fsdOffSq] <;> omega)
      (by change σ 3 + (ρ 67 + 1) ≤ m; rw [h3]; cases isQC <;> simp [fsdOffSa, fsdOffSc] <;> omega)
      (by change σ 5 + clampPairSize (ρ 67) ≤ m; rw [h5]; omega)
      (by unfold Out at hMP hQP ⊢; change σ 0 + (ρ 67 + 1) ≤ σ 5 ∨ σ 5 + clampPairSize (ρ 67) ≤ σ 0; rw [h0, h5]; cases isQC <;> simp <;> omega)
      (by unfold Out at hAP hCP ⊢; change σ 1 + (ρ 67 + 1) ≤ σ 5 ∨ σ 5 + clampPairSize (ρ 67) ≤ σ 1; rw [h1, h5]; cases isQC <;> simp <;> omega)
      (by unfold Out; change σ 2 + (ρ 67 + 1) ≤ σ 5 ∨ σ 5 + clampPairSize (ρ 67) ≤ σ 2; rw [h2, h5]; cases isQC <;> simp [fsdOffSm, fsdOffSq] <;> omega)
      (by unfold Out; change σ 3 + (ρ 67 + 1) ≤ σ 5 ∨ σ 5 + clampPairSize (ρ 67) ≤ σ 3; rw [h3, h5]; cases isQC <;> simp [fsdOffSa, fsdOffSc] <;> omega)
    change Runs w (emitClampPair25 rev 0 1 2 3 4 5) _ pos _ pos (clampPairCost (ρ 67) m)
      (encodeQuantumGates (compile m
        (if rev then (clampPairG (σ 0) (σ 1) (σ 2) (σ 3) (ρ 67) (σ 5)).reverse
         else clampPairG (σ 0) (σ 1) (σ 2) (σ 3) (ρ 67) (σ 5)))) at hB'
    rw [h0, h1, h2, h3, h5] at hB'
    have hB := runs_liftStmtRS_preserve (by decide : 25 ≤ 77) hB'
    have hZ := zeroClampCall77_spec (m := m) (w := w) isQC ρ pos hz
      (by cases isQC <;> simp <;> omega) (by cases isQC <;> simp <;> omega)
      (by cases isQC <;> simp [fsdOffSm, fsdOffSq] <;> omega)
      (by cases isQC <;> simp [fsdOffSa, fsdOffSc] <;> omega) (by omega) (by omega)
    simpa only [List.nil_append, List.append_nil] using runs_seq hL (runs_seq hB hZ)
  have hp1 := hClamp false; simp only [Bool.false_eq_true, ↓reduceIte] at hp1
  have hp2 := hClamp true; simp only [↓reduceIte] at hp2
  have hTryConst : ∀ (addFl : Nat), addFl ≤ 1 →
      Runs w (.seq (loadTryCall77 addFl false false) (.seq (liftStmtRS (by decide : 49 ≤ 77) (emitTryCandStep49 rev)) zeroTryCall77))
        ρ pos ρ pos ((640 * m + 450) + (tryCandCost (ρ 67) m + (40 * m + 30)))
        (encodeQuantumGates (compile m
          (if rev then (tryCandStepG (ρ 62) (ρ 69 + fsdOffDb (ρ 67)) (ρ 69 + fsdOffGb (ρ 67))
              (ρ 69 + fsdOffFlags (ρ 67) + addFl) (ρ 67) (ρ 69 + fsdOffSub (ρ 67) (ρ 68))).reverse
           else tryCandStepG (ρ 62) (ρ 69 + fsdOffDb (ρ 67)) (ρ 69 + fsdOffGb (ρ 67))
              (ρ 69 + fsdOffFlags (ρ 67) + addFl) (ρ 67) (ρ 69 + fsdOffSub (ρ 67) (ρ 68))))) := by
    intro addFl hfl
    have hzL := topZero77_to_loopZero77 hz
    have hL := loadTryCall77_spec (m := m) (w := w) addFl false false (by omega) ρ pos hzL
      (by omega) (by omega) (by omega) (by omega) (by rw [hz 71 (Or.inr (by decide))]; omega)
    set σ := tryCallRegs77 addFl false false ρ
    have h38 : σ 38 = ρ 62 := by simp [σ, tryCallRegs77, setR_other, setR_same]
    have h39 : σ 39 = ρ 69 + fsdOffDb (ρ 67) := by simp [σ, tryCallRegs77, setR_other, setR_same]
    have h40 : σ 40 = ρ 69 + fsdOffGb (ρ 67) := by simp [σ, tryCallRegs77, setR_other, setR_same]
    have h41 : σ 41 = ρ 69 + fsdOffFlags (ρ 67) + addFl := by simp [σ, tryCallRegs77, setR_other, setR_same]
    have h42 : σ 42 = ρ 67 := by simp [σ, tryCallRegs77, setR_other, setR_same]
    have h43 : σ 43 = ρ 69 + fsdOffSub (ρ 67) (ρ 68) := by simp [σ, tryCallRegs77, setR_same]
    have hz49 : TopZero49_6 (fun i : Fin 50 => σ (liftRegRS (by decide : 49 ≤ 77) i)) := by
      intro i hi; change σ ⟨i.val, by omega⟩ = 0
      dsimp only [σ]; rw [tryCallRegs77_other addFl false false ρ ⟨i.val, by omega⟩ hi]
      exact hz ⟨i.val, by omega⟩ (Or.inl (by dsimp; omega))
    have hB' := emitTryCandStep49_spec (m := m) (w := w) rev
      (fun i : Fin 50 => σ (liftRegRS (by decide : 49 ≤ 77) i)) pos hz49
      (by change 1 ≤ σ 42; omega)
      (by change σ 38 + (σ 42 + 1) ≤ m; omega)
      (by change σ 39 + (σ 42 + 1) ≤ m; omega)
      (by change σ 40 + (σ 42 + 1) ≤ m; omega)
      (by change σ 41 < m; omega)
      (by change σ 43 + tryCandSize (σ 42) ≤ m; rw [h43, h42]; omega)
      (by unfold Out at hMP ⊢; change σ 38 + (σ 42 + 1) ≤ σ 43 ∨ σ 43 + tryCandSize (σ 42) ≤ σ 38; rw [h38, h42, h43]; omega)
      (by unfold Out; change σ 39 + (σ 42 + 1) ≤ σ 43 ∨ σ 43 + tryCandSize (σ 42) ≤ σ 39; rw [h39, h42, h43]; omega)
      (by unfold Out; change σ 40 + (σ 42 + 1) ≤ σ 43 ∨ σ 43 + tryCandSize (σ 42) ≤ σ 40; rw [h40, h42, h43]; omega)
      (by change σ 41 < σ 43 ∨ σ 43 + tryCandSize (σ 42) ≤ σ 41; rw [h41, h43]; omega)
      (by change σ 39 + (σ 42 + 1) ≤ σ 40 ∨ σ 40 + (σ 42 + 1) ≤ σ 39; rw [h39, h40, h42]; omega)
      (by change σ 41 < σ 39 ∨ σ 39 + (σ 42 + 1) ≤ σ 41; rw [h39, h41, h42]; omega)
    change Runs w (emitTryCandStep49 rev) _ pos _ pos (tryCandCost (σ 42) m)
      (encodeQuantumGates (compile m
        (if rev then (tryCandStepG (σ 38) (σ 39) (σ 40) (σ 41) (σ 42) (σ 43)).reverse
         else tryCandStepG (σ 38) (σ 39) (σ 40) (σ 41) (σ 42) (σ 43)))) at hB'
    rw [h38, h39, h40, h41, h42, h43] at hB'
    have hB := runs_liftStmtRS_preserve (by decide : 49 ≤ 77) hB'
    have hZ := zeroTryCall77_spec (m := m) (w := w) addFl false false ρ pos hzL
      (by omega) (by omega) (by omega) (by simp; omega) (by omega) (by omega)
    simpa only [List.nil_append, List.append_nil] using runs_seq hL (runs_seq hB hZ)
  have hX := emitXGb1_77_spec (m := m) (w := w) ρ pos hz (by omega)
  have hp3 := runs_seq hX (runs_seq (hTryConst 0 (by decide)) hX)
  have hGcd : Runs w
      (.seq loadGcdCall77 (.seq (liftStmtRS (by decide : 37 ≤ 77) (if rev then emitGcdCleanRevAt 0 1 2 3 4 5 else emitGcdCleanAt 0 1 2 3 4 5)) zeroClampCall77))
      ρ pos ρ pos
      ((360 * m + 280) + (((ρ 67 + 1) * ((ρ 67 + 1) * ((ρ 67 + 1) * (48768 * m + 8412) + 64400 * m + 32600) + 57800 * m + 37000) + 3400 * m + 2100) + (40 * m + 30)))
      (encodeQuantumGates (compile m
        (if rev then (gcdCleanG (ρ 69 + fsdOffSa (ρ 67)) (ρ 69 + fsdOffSm (ρ 67)) (ρ 69 + fsdOffGb (ρ 67)) (ρ 67) (ρ 69 + fsdOffSub (ρ 67) (ρ 68))).reverse
         else gcdCleanG (ρ 69 + fsdOffSa (ρ 67)) (ρ 69 + fsdOffSm (ρ 67)) (ρ 69 + fsdOffGb (ρ 67)) (ρ 67) (ρ 69 + fsdOffSub (ρ 67) (ρ 68))))) := by
    have hL := loadGcdCall77_spec (m := m) (w := w) ρ pos hz (by omega) (by omega) (by omega)
    set σ := gcdCallRegs77 ρ
    have h0 : σ 0 = ρ 69 + fsdOffSa (ρ 67) := by simp [σ, gcdCallRegs77, setR_other, setR_same]
    have h1 : σ 1 = ρ 69 + fsdOffSm (ρ 67) := by simp [σ, gcdCallRegs77, setR_other, setR_same]
    have h2 : σ 2 = ρ 69 + fsdOffGb (ρ 67) := by simp [σ, gcdCallRegs77, setR_other, setR_same]
    have h3 : σ 3 = ρ 67 := by simp [σ, gcdCallRegs77, setR_other, setR_same]
    have h4 : σ 4 = ρ 67 + 1 := by simp [σ, gcdCallRegs77, setR_other, setR_same]
    have h5 : σ 5 = ρ 69 + fsdOffSub (ρ 67) (ρ 68) := by simp [σ, gcdCallRegs77, setR_same]
    have hz12 : ZeroFrom 12 (fun i : Fin 38 => σ (liftRegRS (by decide : 37 ≤ 77) i)) := by
      intro i hi; change σ ⟨i.val, by omega⟩ = 0
      dsimp only [σ]; rw [gcdCallRegs77_ge6 ρ ⟨i.val, by omega⟩ (by dsimp; omega)]
      exact hz ⟨i.val, by omega⟩ (Or.inl (by dsimp; omega))
    have hB : Runs w (liftStmtRS (by decide : 37 ≤ 77) (if rev then emitGcdCleanRevAt 0 1 2 3 4 5 else emitGcdCleanAt 0 1 2 3 4 5))
        σ pos σ pos
        ((ρ 67 + 1) * ((ρ 67 + 1) * ((ρ 67 + 1) * (48768 * m + 8412) + 64400 * m + 32600) + 57800 * m + 37000) + 3400 * m + 2100)
        (encodeQuantumGates (compile m
          (if rev then (gcdCleanG (ρ 69 + fsdOffSa (ρ 67)) (ρ 69 + fsdOffSm (ρ 67)) (ρ 69 + fsdOffGb (ρ 67)) (ρ 67) (ρ 69 + fsdOffSub (ρ 67) (ρ 68))).reverse
           else gcdCleanG (ρ 69 + fsdOffSa (ρ 67)) (ρ 69 + fsdOffSm (ρ 67)) (ρ 69 + fsdOffGb (ρ 67)) (ρ 67) (ρ 69 + fsdOffSub (ρ 67) (ρ 68))))) := by
      cases rev
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hr := emitGcdCleanAt_spec (m := m) (w := w) 0 1 2 3 4 5
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (fun i => σ (liftRegRS (by decide : 37 ≤ 77) i)) pos hz12
          (by change σ 4 = σ 3 + 1; omega)
          (by change σ 0 + (σ 3 + 1) ≤ m; unfold fsdOffSa at h0; omega)
          (by change σ 1 + (σ 3 + 1) ≤ m; unfold fsdOffSm at h1; omega)
          (by change σ 2 + (σ 3 + 1) ≤ m; omega)
          (by change σ 5 + gcdSize (σ 3) ≤ m; rw [h5, h3]; omega)
          (by unfold Out; change σ 0 + (σ 3 + 1) ≤ σ 5 ∨ σ 5 + gcdSize (σ 3) ≤ σ 0; unfold fsdOffSa at h0; rw [h0, h3, h5]; omega)
          (by unfold Out; change σ 1 + (σ 3 + 1) ≤ σ 5 ∨ σ 5 + gcdSize (σ 3) ≤ σ 1; unfold fsdOffSm at h1; rw [h1, h3, h5]; omega)
          (by unfold Out; change σ 2 + (σ 3 + 1) ≤ σ 5 ∨ σ 5 + gcdSize (σ 3) ≤ σ 2; rw [h2, h3, h5]; omega)
        change Runs w (emitGcdCleanAt 0 1 2 3 4 5) _ pos _ pos
          ((σ 3 + 1) * ((σ 3 + 1) * ((σ 3 + 1) * (48768 * m + 8412) + 64400 * m + 32600) + 57800 * m + 37000) + 3400 * m + 2100)
          (encodeQuantumGates (compile m (gcdCleanG (σ 0) (σ 1) (σ 2) (σ 3) (σ 5)))) at hr
        rw [h0, h1, h2, h3, h5] at hr
        exact runs_liftStmtRS_preserve (by decide : 37 ≤ 77) hr
      · simp only [↓reduceIte]
        have hr := emitGcdCleanRevAt_spec (m := m) (w := w) 0 1 2 3 4 5
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (fun i => σ (liftRegRS (by decide : 37 ≤ 77) i)) pos hz12
          (by change σ 4 = σ 3 + 1; omega)
          (by change σ 0 + (σ 3 + 1) ≤ m; unfold fsdOffSa at h0; omega)
          (by change σ 1 + (σ 3 + 1) ≤ m; unfold fsdOffSm at h1; omega)
          (by change σ 2 + (σ 3 + 1) ≤ m; omega)
          (by change σ 5 + gcdSize (σ 3) ≤ m; rw [h5, h3]; omega)
          (by unfold Out; change σ 0 + (σ 3 + 1) ≤ σ 5 ∨ σ 5 + gcdSize (σ 3) ≤ σ 0; unfold fsdOffSa at h0; rw [h0, h3, h5]; omega)
          (by unfold Out; change σ 1 + (σ 3 + 1) ≤ σ 5 ∨ σ 5 + gcdSize (σ 3) ≤ σ 1; unfold fsdOffSm at h1; rw [h1, h3, h5]; omega)
          (by unfold Out; change σ 2 + (σ 3 + 1) ≤ σ 5 ∨ σ 5 + gcdSize (σ 3) ≤ σ 2; rw [h2, h3, h5]; omega)
        change Runs w (emitGcdCleanRevAt 0 1 2 3 4 5) _ pos _ pos
          ((σ 3 + 1) * ((σ 3 + 1) * ((σ 3 + 1) * (48768 * m + 8412) + 64400 * m + 32600) + 57800 * m + 37000) + 3400 * m + 2100)
          (encodeQuantumGates (compile m (gcdCleanG (σ 0) (σ 1) (σ 2) (σ 3) (σ 5)).reverse)) at hr
        rw [h0, h1, h2, h3, h5] at hr
        exact runs_liftStmtRS_preserve (by decide : 37 ≤ 77) hr
    have hZ := zeroGcdCall77_spec (m := m) (w := w) ρ pos hz
      (by unfold fsdOffSa; omega) (by unfold fsdOffSm; omega) (by omega) (by omega) (by omega)
    simpa only [List.nil_append, List.append_nil] using runs_seq hL (runs_seq hB hZ)
  have hp4 := runs_seq hGcd (runs_seq (hTryConst 1 (by decide)) hGcd)
  have hp5 := emitScanNthRoots77_spec (m := m) (w := w) rev ρ pos hz hw hMm hPm hMP
  have hp6 := emitScanCFCands77_spec (m := m) (w := w) rev ρ pos hz hw hMm hPm hMP
  cases rev
  · simp only [emitFindSplitDivisorFwd77, Bool.false_eq_true, ↓reduceIte] at hp1 hp2 hp3 hp4 hp5 hp6 ⊢
    have hAll := runs_seq hp1 (runs_seq hp2 (runs_seq hp3 (runs_seq hp4 (runs_seq hp5 hp6))))
    simp only [Nat.add_zero, ← enc_app] at hAll
    have hOut :
        clampPairG (ρ 62) (ρ 63) (ρ 69 + fsdOffSm (ρ 67)) (ρ 69 + fsdOffSa (ρ 67)) (ρ 67) (ρ 69 + fsdOffSub (ρ 67) (ρ 68)) ++
        (clampPairG (ρ 64) (ρ 65) (ρ 69 + fsdOffSq (ρ 67)) (ρ 69 + fsdOffSc (ρ 67)) (ρ 67) (ρ 69 + fsdOffSub (ρ 67) (ρ 68)) ++
        (([AG.x (ρ 69 + fsdOffGb (ρ 67) + 1)] ++ (tryCandStepG (ρ 62) (ρ 69 + fsdOffDb (ρ 67)) (ρ 69 + fsdOffGb (ρ 67))
            (ρ 69 + fsdOffFlags (ρ 67)) (ρ 67) (ρ 69 + fsdOffSub (ρ 67) (ρ 68)) ++ [AG.x (ρ 69 + fsdOffGb (ρ 67) + 1)])) ++
        ((gcdCleanG (ρ 69 + fsdOffSa (ρ 67)) (ρ 69 + fsdOffSm (ρ 67)) (ρ 69 + fsdOffGb (ρ 67)) (ρ 67) (ρ 69 + fsdOffSub (ρ 67) (ρ 68)) ++
          (tryCandStepG (ρ 62) (ρ 69 + fsdOffDb (ρ 67)) (ρ 69 + fsdOffGb (ρ 67)) (ρ 69 + fsdOffFlags (ρ 67) + 1) (ρ 67) (ρ 69 + fsdOffSub (ρ 67) (ρ 68)) ++
           gcdCleanG (ρ 69 + fsdOffSa (ρ 67)) (ρ 69 + fsdOffSm (ρ 67)) (ρ 69 + fsdOffGb (ρ 67)) (ρ 67) (ρ 69 + fsdOffSub (ρ 67) (ρ 68)))) ++
        (scanNthRootsG (ρ 62) (ρ 69 + fsdOffDb (ρ 67)) (ρ 69 + fsdOffGb (ρ 67)) (ρ 69 + fsdOffFlags (ρ 67)) (ρ 69 + fsdOffSub (ρ 67) (ρ 68)) (ρ 67) (ρ 67) ++
         scanCFCandsG (ρ 62) (ρ 69 + fsdOffSm (ρ 67)) (ρ 69 + fsdOffSa (ρ 67)) (ρ 69 + fsdOffSq (ρ 67)) (ρ 69 + fsdOffSc (ρ 67))
           (ρ 69 + fsdOffDb (ρ 67)) (ρ 69 + fsdOffGb (ρ 67)) (ρ 69 + fsdOffFlags (ρ 67)) (ρ 69 + fsdOffSub (ρ 67) (ρ 68)) (ρ 67) (ρ 68))))) =
        findSplitDivisorFwdG (ρ 62) (ρ 63) (ρ 64) (ρ 65) (ρ 67) (ρ 68) (ρ 69) := by
      unfold findSplitDivisorFwdG; simp only [List.append_assoc]
    rw [hOut] at hAll
    refine runs_mono ?_ hAll
    unfold findSplitDivisorFwdCost; omega
  · simp only [emitFindSplitDivisorFwd77, ↓reduceIte] at hp1 hp2 hp3 hp4 hp5 hp6 ⊢
    have hAll := runs_seq hp6 (runs_seq hp5 (runs_seq hp4 (runs_seq hp3 (runs_seq hp2 hp1))))
    simp only [Nat.add_zero, ← enc_app] at hAll
    have hOut :
        (scanCFCandsG (ρ 62) (ρ 69 + fsdOffSm (ρ 67)) (ρ 69 + fsdOffSa (ρ 67)) (ρ 69 + fsdOffSq (ρ 67)) (ρ 69 + fsdOffSc (ρ 67))
           (ρ 69 + fsdOffDb (ρ 67)) (ρ 69 + fsdOffGb (ρ 67)) (ρ 69 + fsdOffFlags (ρ 67)) (ρ 69 + fsdOffSub (ρ 67) (ρ 68)) (ρ 67) (ρ 68)).reverse ++
        ((scanNthRootsG (ρ 62) (ρ 69 + fsdOffDb (ρ 67)) (ρ 69 + fsdOffGb (ρ 67)) (ρ 69 + fsdOffFlags (ρ 67)) (ρ 69 + fsdOffSub (ρ 67) (ρ 68)) (ρ 67) (ρ 67)).reverse ++
        (((gcdCleanG (ρ 69 + fsdOffSa (ρ 67)) (ρ 69 + fsdOffSm (ρ 67)) (ρ 69 + fsdOffGb (ρ 67)) (ρ 67) (ρ 69 + fsdOffSub (ρ 67) (ρ 68))).reverse ++
          ((tryCandStepG (ρ 62) (ρ 69 + fsdOffDb (ρ 67)) (ρ 69 + fsdOffGb (ρ 67)) (ρ 69 + fsdOffFlags (ρ 67) + 1) (ρ 67) (ρ 69 + fsdOffSub (ρ 67) (ρ 68))).reverse ++
           (gcdCleanG (ρ 69 + fsdOffSa (ρ 67)) (ρ 69 + fsdOffSm (ρ 67)) (ρ 69 + fsdOffGb (ρ 67)) (ρ 67) (ρ 69 + fsdOffSub (ρ 67) (ρ 68))).reverse)) ++
        (([AG.x (ρ 69 + fsdOffGb (ρ 67) + 1)] ++ ((tryCandStepG (ρ 62) (ρ 69 + fsdOffDb (ρ 67)) (ρ 69 + fsdOffGb (ρ 67))
            (ρ 69 + fsdOffFlags (ρ 67)) (ρ 67) (ρ 69 + fsdOffSub (ρ 67) (ρ 68))).reverse ++ [AG.x (ρ 69 + fsdOffGb (ρ 67) + 1)])) ++
        ((clampPairG (ρ 64) (ρ 65) (ρ 69 + fsdOffSq (ρ 67)) (ρ 69 + fsdOffSc (ρ 67)) (ρ 67) (ρ 69 + fsdOffSub (ρ 67) (ρ 68))).reverse ++
         (clampPairG (ρ 62) (ρ 63) (ρ 69 + fsdOffSm (ρ 67)) (ρ 69 + fsdOffSa (ρ 67)) (ρ 67) (ρ 69 + fsdOffSub (ρ 67) (ρ 68))).reverse)))) =
        (findSplitDivisorFwdG (ρ 62) (ρ 63) (ρ 64) (ρ 65) (ρ 67) (ρ 68) (ρ 69)).reverse := by
      unfold findSplitDivisorFwdG
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.append_assoc]
    rw [hOut] at hAll
    refine runs_mono ?_ hAll
    unfold findSplitDivisorFwdCost; omega

/-- Emit `copyG db OutD (w + 1)` (or its reverse) on `Stmt 77`. -/
private def emitCopyDbOutD77 (rev : Bool) : Stmt 77 :=
  .seq (addCopies 69 0 72 1)
  (.seq (addCopies 67 0 72 4)
  (.seq (addIncs 0 4)
  (.seq (addCopies 66 1 72 1)
  (.seq (addCopies 67 2 72 1)
  (.seq (.inc 2)
  (.seq (liftStmtRS (by decide : 25 ≤ 77) (if rev then emitCopyRevAt 0 1 2 else emitCopyAt 0 1 2))
  (.seq (zeroReg 0) (.seq (zeroReg 1) (zeroReg 2)))))))))

/-- State-preserving `findSplitDivisorG` emitter (`Stmt 77`, `TopZero77_8`, args `62..69`: `Mb Ab Qb Cb OutD w T p`). -/
def emitFindSplitDivisor77 (rev : Bool) : Stmt 77 :=
  .seq (emitFindSplitDivisorFwd77 false)
  (.seq (emitCopyDbOutD77 rev)
        (emitFindSplitDivisorFwd77 true))

def findSplitDivisorCost (T ww m : Nat) : Nat :=
  2 * findSplitDivisorFwdCost T ww m + (ww + 1) * (192 * m + 40) + 320 * m + 250

theorem emitFindSplitDivisor77_spec {m : Nat} {w : List OutSym} (rev : Bool)
    (ρ : Regs 77) (pos : Nat) (hz : TopZero77_8 ρ) (hw : 1 ≤ ρ 67)
    (hMm : ρ 62 + (ρ 67 + 1) ≤ m) (hAm : ρ 63 + (ρ 67 + 1) ≤ m)
    (hQm : ρ 64 + (ρ 67 + 1) ≤ m) (hCm : ρ 65 + (ρ 67 + 1) ≤ m)
    (hOm : ρ 66 + (ρ 67 + 1) ≤ m)
    (hPm : ρ 69 + findSplitDivisorSize (ρ 67) (ρ 68) ≤ m)
    (hMP : Out (ρ 62) (ρ 67 + 1) (ρ 69) (findSplitDivisorSize (ρ 67) (ρ 68)))
    (hAP : Out (ρ 63) (ρ 67 + 1) (ρ 69) (findSplitDivisorSize (ρ 67) (ρ 68)))
    (hQP : Out (ρ 64) (ρ 67 + 1) (ρ 69) (findSplitDivisorSize (ρ 67) (ρ 68)))
    (hCP : Out (ρ 65) (ρ 67 + 1) (ρ 69) (findSplitDivisorSize (ρ 67) (ρ 68)))
    (hOP : Out (ρ 66) (ρ 67 + 1) (ρ 69) (findSplitDivisorSize (ρ 67) (ρ 68))) :
    Runs w (emitFindSplitDivisor77 rev) ρ pos ρ pos (findSplitDivisorCost (ρ 68) (ρ 67) m)
      (encodeQuantumGates (compile m
        (if rev then (findSplitDivisorG (ρ 62) (ρ 63) (ρ 64) (ρ 65) (ρ 66) (ρ 67) (ρ 68) (ρ 69)).reverse
         else findSplitDivisorG (ρ 62) (ρ 63) (ρ 64) (ρ 65) (ρ 66) (ρ 67) (ρ 68) (ρ 69)))) := by
  have hfsd : findSplitDivisorSize (ρ 67) (ρ 68) =
      fsdOffSub (ρ 67) (ρ 68) + (clampPairSize (ρ 67) + gcdSize (ρ 67) +
      PrimePowerAG.nrSize (ρ 67 + 1) (ρ 67) + cfCandSize (ρ 67) (ρ 68) + tryCandSize (ρ 67)) := rfl
  have hsub_eq := fsd_sub_eq (ρ 67) (ρ 68) (ρ 69)
  have hdb_eq := fsd_db_eq (ρ 67) (ρ 69)
  have hf := emitFindSplitDivisorFwd77_spec (m := m) (w := w) false ρ pos hz hw hMm hAm hQm hCm hPm hMP hAP hQP hCP
  simp only [Bool.false_eq_true, ↓reduceIte] at hf
  have hr := emitFindSplitDivisorFwd77_spec (m := m) (w := w) true ρ pos hz hw hMm hAm hQm hCm hPm hMP hAP hQP hCP
  simp only [↓reduceIte] at hr
  have hCopy : Runs w (emitCopyDbOutD77 rev) ρ pos ρ pos ((ρ 67 + 1) * (192 * m + 40) + 320 * m + 250)
      (encodeQuantumGates (compile m
        (if rev then (copyG (ρ 69 + fsdOffDb (ρ 67)) (ρ 66) (ρ 67 + 1)).reverse
         else copyG (ρ 69 + fsdOffDb (ρ 67)) (ρ 66) (ρ 67 + 1)))) := by
    have hz72 : ρ 72 = 0 := hz 72 (Or.inr (by decide))
    have s0 := addCopies_spec (w := w) (69 : Fin 78) 0 72 (by decide) (by decide) (by decide) 1 ρ pos hz72
    set ρ0 := setR ρ 0 (ρ 0 + 1 * ρ 69)
    have s1 := addCopies_spec (w := w) (67 : Fin 78) 0 72 (by decide) (by decide) (by decide) 4 ρ0 pos (by simp [ρ0, setR_other, hz72])
    set ρ1 := setR ρ0 0 (ρ0 0 + 4 * ρ0 67)
    have s2 := addIncs_spec (w := w) (0 : Fin 78) 4 ρ1 pos
    set ρ2 := setR ρ1 0 (ρ1 0 + 4)
    have s3 := addCopies_spec (w := w) (66 : Fin 78) 1 72 (by decide) (by decide) (by decide) 1 ρ2 pos (by simp [ρ2, ρ1, ρ0, setR_other, hz72])
    set ρ3 := setR ρ2 1 (ρ2 1 + 1 * ρ2 66)
    have s4 := addCopies_spec (w := w) (67 : Fin 78) 2 72 (by decide) (by decide) (by decide) 1 ρ3 pos (by simp [ρ3, ρ2, ρ1, ρ0, setR_other, hz72])
    set ρ4 := setR ρ3 2 (ρ3 2 + 1 * ρ3 67)
    have s5 := runs_inc (w := w) (2 : Fin 78) ρ4 pos
    set ρ5 := setR ρ4 2 (ρ4 2 + 1)
    have h0 : ρ5 0 = ρ 69 + fsdOffDb (ρ 67) := by simp [ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 0 (Or.inl (by decide)), hdb_eq]
    have h1 : ρ5 1 = ρ 66 := by simp [ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 1 (Or.inl (by decide))]
    have h2 : ρ5 2 = ρ 67 + 1 := by simp [ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 2 (Or.inl (by decide))]
    have hz14 : ZeroFrom 14 (fun i : Fin 26 => ρ5 (liftRegRS (by decide : 25 ≤ 77) i)) := by
      intro i hi; change ρ5 ⟨i.val, by omega⟩ = 0
      dsimp only [ρ5, ρ4, ρ3, ρ2, ρ1, ρ0]
      rw [setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 2 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 2 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 1 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 0 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 0 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 0 by omega))]
      exact hz ⟨i.val, by omega⟩ (Or.inl (by dsimp; omega))
    have hne : ρ 69 + fsdOffDb (ρ 67) ≠ ρ 66 := by unfold Out at hOP; omega
    have s6 : Runs w (liftStmtRS (by decide : 25 ≤ 77) (if rev then emitCopyRevAt 0 1 2 else emitCopyAt 0 1 2))
        ρ5 pos ρ5 pos ((ρ 67 + 1) * (192 * m + 40) + 128 * m + 80)
        (encodeQuantumGates (compile m
          (if rev then (copyG (ρ 69 + fsdOffDb (ρ 67)) (ρ 66) (ρ 67 + 1)).reverse
           else copyG (ρ 69 + fsdOffDb (ρ 67)) (ρ 66) (ρ 67 + 1)))) := by
      cases rev
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hc := emitCopyAt_spec (m := m) (w := w) 0 1 2 (by decide) (by decide) (by decide)
          (fun i => ρ5 (liftRegRS (by decide : 25 ≤ 77) i)) pos hz14
          (by change ρ5 0 + ρ5 2 ≤ m; omega) (by change ρ5 1 + ρ5 2 ≤ m; omega) (by change ρ5 0 ≠ ρ5 1; omega)
        change Runs w (emitCopyAt 0 1 2) _ pos _ pos (ρ5 2 * (192 * m + 27) + 96 * m + 60)
          (encodeQuantumGates (compile m (copyG (ρ5 0) (ρ5 1) (ρ5 2)))) at hc
        rw [h0, h1, h2] at hc
        have hle : (ρ 67 + 1) * (192 * m + 27) + 96 * m + 60 ≤ (ρ 67 + 1) * (192 * m + 40) + 128 * m + 80 := by
          have := Nat.mul_le_mul_left (ρ 67 + 1) (show 192 * m + 27 ≤ 192 * m + 40 by omega); omega
        exact runs_mono hle (runs_liftStmtRS_preserve (by decide : 25 ≤ 77) hc)
      · simp only [↓reduceIte]
        have hc := emitCopyRevAt_spec (m := m) (w := w) 0 1 2 (by decide) (by decide) (by decide)
          (fun i => ρ5 (liftRegRS (by decide : 25 ≤ 77) i)) pos hz14
          (by change ρ5 0 + ρ5 2 ≤ m; omega) (by change ρ5 1 + ρ5 2 ≤ m; omega) (by change ρ5 0 ≠ ρ5 1; omega)
        change Runs w (emitCopyRevAt 0 1 2) _ pos _ pos (ρ5 2 * (192 * m + 40) + 128 * m + 80)
          (encodeQuantumGates (compile m (copyG (ρ5 0) (ρ5 1) (ρ5 2)).reverse)) at hc
        rw [h0, h1, h2] at hc
        exact runs_liftStmtRS_preserve (by decide : 25 ≤ 77) hc
    have s7 := zeroReg_spec (w := w) (0 : Fin 78) (ρ 69 + fsdOffDb (ρ 67)) ρ5 pos h0
    set ρ6 := setR ρ5 0 0
    have s8 := zeroReg_spec (w := w) (1 : Fin 78) (ρ 66) ρ6 pos (by simp [ρ6, setR_other, h1])
    set ρ7 := setR ρ6 1 0
    have s9 := zeroReg_spec (w := w) (2 : Fin 78) (ρ 67 + 1) ρ7 pos (by simp [ρ7, ρ6, setR_other, h2])
    set ρ8 := setR ρ7 2 0
    have hfin : ρ8 = ρ := by
      funext i; rcases i with ⟨v, hv⟩
      have : v = 0 ∨ v = 1 ∨ v = 2 ∨ 3 ≤ v := by omega
      rcases this with rfl | rfl | rfl | hge
      · change ρ8 0 = ρ 0; simp [ρ8, ρ7, ρ6, setR_other, setR_same, hz 0 (Or.inl (by decide))]
      · change ρ8 1 = ρ 1; simp [ρ8, ρ7, ρ6, setR_other, setR_same, hz 1 (Or.inl (by decide))]
      · change ρ8 2 = ρ 2; simp [ρ8, ρ7, ρ6, setR_same, hz 2 (Or.inl (by decide))]
      · dsimp only [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0]
        rw [setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 2 by omega)),
            setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 1 by omega)),
            setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 0 by omega)),
            setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 2 by omega)),
            setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 2 by omega)),
            setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 1 by omega)),
            setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 0 by omega)),
            setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 0 by omega)),
            setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 0 by omega))]
    rw [hfin] at s9
    have hseq := runs_seq s0 (runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6 (runs_seq s7 (runs_seq s8 s9))))))))
    simp only [List.nil_append, List.append_nil] at hseq
    have ha : ρ0 67 = ρ 67 := by simp [ρ0, setR_other]
    have hb : ρ2 66 = ρ 66 := by simp [ρ2, ρ1, ρ0, setR_other]
    have hc : ρ3 67 = ρ 67 := by simp [ρ3, ρ2, ρ1, ρ0, setR_other]
    rw [ha, hb, hc] at hseq
    exact runs_mono (by omega) hseq
  have hAll := runs_seq hf (runs_seq hCopy hr)
  rw [← enc_app, ← enc_app] at hAll
  have hOut :
      findSplitDivisorFwdG (ρ 62) (ρ 63) (ρ 64) (ρ 65) (ρ 67) (ρ 68) (ρ 69) ++
      ((if rev then (copyG (ρ 69 + fsdOffDb (ρ 67)) (ρ 66) (ρ 67 + 1)).reverse
        else copyG (ρ 69 + fsdOffDb (ρ 67)) (ρ 66) (ρ 67 + 1)) ++
       (findSplitDivisorFwdG (ρ 62) (ρ 63) (ρ 64) (ρ 65) (ρ 67) (ρ 68) (ρ 69)).reverse) =
      if rev then (findSplitDivisorG (ρ 62) (ρ 63) (ρ 64) (ρ 65) (ρ 66) (ρ 67) (ρ 68) (ρ 69)).reverse
      else findSplitDivisorG (ρ 62) (ρ 63) (ρ 64) (ρ 65) (ρ 66) (ρ 67) (ρ 68) (ρ 69) := by
    cases rev <;> simp only [Bool.false_eq_true, ↓reduceIte, findSplitDivisorG,
      List.reverse_append, List.reverse_reverse, List.append_assoc]
  rw [hOut] at hAll
  refine runs_mono ?_ hAll
  unfold findSplitDivisorCost; omega


/-! ## 7. Forward-only emitters: `emitDivQuotClean49`, `emitRsWriteChildren49`, `emitRsOhUpdate49`, `emitBfsStepDiv61`, `emitFinalCheck61` -/

/-- Entry/exit invariant for 5-argument `Stmt 49` emitters (args in `38..42`). -/
def TopZero49_5 (ρ : Regs 49) : Prop :=
  ∀ i : Fin 50, (i.val < 38 ∨ 43 ≤ i.val) → ρ i = 0

/-- Load `0..6` = `(Mb, ds=p+1, w, w+1, sub=p+w+2, Db, zf=p)` from `38..42` = `(Mb, Db, OutQ, w, p)`. -/
private def loadDqFrame49 : Stmt 49 :=
  .seq (addCopies 38 0 48 1)
  (.seq (addCopies 42 1 48 1)
  (.seq (.inc 1)
  (.seq (addCopies 41 2 48 1)
  (.seq (addCopies 41 3 48 1)
  (.seq (.inc 3)
  (.seq (addCopies 42 4 48 1)
  (.seq (addCopies 41 4 48 1)
  (.seq (addIncs 4 2)
  (.seq (addCopies 39 5 48 1)
        (addCopies 42 6 48 1))))))))))

private def zeroDqFrame49 : Stmt 49 :=
  .seq (zeroReg 0) (.seq (zeroReg 1) (.seq (zeroReg 2) (.seq (zeroReg 3)
  (.seq (zeroReg 4) (.seq (zeroReg 5) (zeroReg 6))))))

private def dqFrameRegs49 (ρ : Regs 49) : Regs 49 :=
  setR (setR (setR (setR (setR (setR (setR ρ
    0 (ρ 38))
    1 (ρ 42 + 1))
    2 (ρ 41))
    3 (ρ 41 + 1))
    4 (ρ 42 + (1 + (ρ 41 + 1))))
    5 (ρ 39))
    6 (ρ 42)

private theorem dqFrameRegs49_ge7 (ρ : Regs 49) (i : Fin 50) (hi : 7 ≤ i.val) :
    dqFrameRegs49 ρ i = ρ i := by
  unfold dqFrameRegs49
  rw [setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 6 by omega)),
      setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 5 by omega)),
      setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 4 by omega)),
      setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 3 by omega)),
      setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 2 by omega)),
      setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 1 by omega)),
      setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 0 by omega))]

private theorem loadDqFrame49_spec {m : Nat} {w : List OutSym} (ρ : Regs 49) (pos : Nat)
    (hz : TopZero49_5 ρ)
    (h38 : ρ 38 ≤ m) (h39 : ρ 39 ≤ m) (h41 : ρ 41 ≤ m) (h42 : ρ 42 ≤ m) :
    Runs w loadDqFrame49 ρ pos (dqFrameRegs49 ρ) pos (180 * m + 140) [] := by
  have hz48 : ρ 48 = 0 := hz 48 (Or.inr (by decide))
  have s0 := addCopies_spec (w := w) (38 : Fin 50) 0 48 (by decide) (by decide) (by decide) 1 ρ pos hz48
  set ρ0 := setR ρ 0 (ρ 0 + 1 * ρ 38)
  have s1 := addCopies_spec (w := w) (42 : Fin 50) 1 48 (by decide) (by decide) (by decide) 1 ρ0 pos (by simp [ρ0, setR_other, hz48])
  set ρ1 := setR ρ0 1 (ρ0 1 + 1 * ρ0 42)
  have s2 := runs_inc (w := w) (1 : Fin 50) ρ1 pos
  set ρ2 := setR ρ1 1 (ρ1 1 + 1)
  have s3 := addCopies_spec (w := w) (41 : Fin 50) 2 48 (by decide) (by decide) (by decide) 1 ρ2 pos (by simp [ρ2, ρ1, ρ0, setR_other, hz48])
  set ρ3 := setR ρ2 2 (ρ2 2 + 1 * ρ2 41)
  have s4 := addCopies_spec (w := w) (41 : Fin 50) 3 48 (by decide) (by decide) (by decide) 1 ρ3 pos (by simp [ρ3, ρ2, ρ1, ρ0, setR_other, hz48])
  set ρ4 := setR ρ3 3 (ρ3 3 + 1 * ρ3 41)
  have s5 := runs_inc (w := w) (3 : Fin 50) ρ4 pos
  set ρ5 := setR ρ4 3 (ρ4 3 + 1)
  have s6 := addCopies_spec (w := w) (42 : Fin 50) 4 48 (by decide) (by decide) (by decide) 1 ρ5 pos (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz48])
  set ρ6 := setR ρ5 4 (ρ5 4 + 1 * ρ5 42)
  have s7 := addCopies_spec (w := w) (41 : Fin 50) 4 48 (by decide) (by decide) (by decide) 1 ρ6 pos (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz48])
  set ρ7 := setR ρ6 4 (ρ6 4 + 1 * ρ6 41)
  have s8 := addIncs_spec (w := w) (4 : Fin 50) 2 ρ7 pos
  set ρ8 := setR ρ7 4 (ρ7 4 + 2)
  have s9 := addCopies_spec (w := w) (39 : Fin 50) 5 48 (by decide) (by decide) (by decide) 1 ρ8 pos (by simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz48])
  set ρ9 := setR ρ8 5 (ρ8 5 + 1 * ρ8 39)
  have s10 := addCopies_spec (w := w) (42 : Fin 50) 6 48 (by decide) (by decide) (by decide) 1 ρ9 pos (by simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz48])
  set ρ10 := setR ρ9 6 (ρ9 6 + 1 * ρ9 42)
  have hseq := runs_seq s0 (runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4
    (runs_seq s5 (runs_seq s6 (runs_seq s7 (runs_seq s8 (runs_seq s9 s10)))))))))
  simp only [List.nil_append] at hseq
  have hEq : ρ10 = dqFrameRegs49 ρ := by
    funext i; rcases i with ⟨v, hv⟩
    have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ 7 ≤ v := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hge
    · change ρ10 0 = dqFrameRegs49 ρ 0; simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, dqFrameRegs49, setR_other, setR_same, hz 0 (Or.inl (by decide))]
    · change ρ10 1 = dqFrameRegs49 ρ 1; simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, dqFrameRegs49, setR_other, setR_same, hz 1 (Or.inl (by decide))]
    · change ρ10 2 = dqFrameRegs49 ρ 2; simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, dqFrameRegs49, setR_other, setR_same, hz 2 (Or.inl (by decide))]
    · change ρ10 3 = dqFrameRegs49 ρ 3; simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, dqFrameRegs49, setR_other, setR_same, hz 3 (Or.inl (by decide))]
    · change ρ10 4 = dqFrameRegs49 ρ 4; simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, dqFrameRegs49, setR_other, setR_same, hz 4 (Or.inl (by decide))]; omega
    · change ρ10 5 = dqFrameRegs49 ρ 5; simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, dqFrameRegs49, setR_other, setR_same, hz 5 (Or.inl (by decide))]
    · change ρ10 6 = dqFrameRegs49 ρ 6; simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, dqFrameRegs49, setR_other, setR_same, hz 6 (Or.inl (by decide))]
    · rw [dqFrameRegs49_ge7 ρ ⟨v, hv⟩ hge]
      dsimp only [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0]
      rw [setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 6 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 5 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 4 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 4 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 4 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 3 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 3 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 2 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 1 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 1 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 0 by omega))]
  rw [hEq] at hseq
  refine runs_mono ?_ hseq
  have h1 : ρ0 42 = ρ 42 := by simp [ρ0, setR_other]
  have h2 : ρ2 41 = ρ 41 := by simp [ρ2, ρ1, ρ0, setR_other]
  have h3 : ρ3 41 = ρ 41 := by simp [ρ3, ρ2, ρ1, ρ0, setR_other]
  have h4 : ρ5 42 = ρ 42 := by simp [ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other]
  have h5 : ρ6 41 = ρ 41 := by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other]
  have h6 : ρ8 39 = ρ 39 := by simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other]
  have h7 : ρ9 42 = ρ 42 := by simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other]
  rw [h1, h2, h3, h4, h5, h6, h7]; omega

private theorem zeroDqFrame49_spec {m : Nat} {w : List OutSym} (ρ : Regs 49) (pos : Nat)
    (hz : TopZero49_5 ρ)
    (h38 : ρ 38 ≤ m) (h39 : ρ 39 ≤ m)
    (hsub : ρ 42 + (1 + (ρ 41 + 1)) ≤ m) :
    Runs w zeroDqFrame49 (dqFrameRegs49 ρ) pos ρ pos (45 * m + 40) [] := by
  set σ := dqFrameRegs49 ρ
  have s0 := zeroReg_spec (w := w) (0 : Fin 50) (ρ 38) σ pos (by simp [σ, dqFrameRegs49, setR_other, setR_same])
  set ρ0 := setR σ 0 0
  have s1 := zeroReg_spec (w := w) (1 : Fin 50) (ρ 42 + 1) ρ0 pos (by simp [ρ0, σ, dqFrameRegs49, setR_other, setR_same])
  set ρ1 := setR ρ0 1 0
  have s2 := zeroReg_spec (w := w) (2 : Fin 50) (ρ 41) ρ1 pos (by simp [ρ1, ρ0, σ, dqFrameRegs49, setR_other, setR_same])
  set ρ2 := setR ρ1 2 0
  have s3 := zeroReg_spec (w := w) (3 : Fin 50) (ρ 41 + 1) ρ2 pos (by simp [ρ2, ρ1, ρ0, σ, dqFrameRegs49, setR_other, setR_same])
  set ρ3 := setR ρ2 3 0
  have s4 := zeroReg_spec (w := w) (4 : Fin 50) (ρ 42 + (1 + (ρ 41 + 1))) ρ3 pos (by simp [ρ3, ρ2, ρ1, ρ0, σ, dqFrameRegs49, setR_other, setR_same])
  set ρ4 := setR ρ3 4 0
  have s5 := zeroReg_spec (w := w) (5 : Fin 50) (ρ 39) ρ4 pos (by simp [ρ4, ρ3, ρ2, ρ1, ρ0, σ, dqFrameRegs49, setR_other, setR_same])
  set ρ5 := setR ρ4 5 0
  have s6 := zeroReg_spec (w := w) (6 : Fin 50) (ρ 42) ρ5 pos (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, σ, dqFrameRegs49, setR_other, setR_same])
  set ρ6 := setR ρ5 6 0
  have hseq := runs_seq s0 (runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 s6)))))
  simp only [List.nil_append] at hseq
  have hEq : ρ6 = ρ := by
    funext i; rcases i with ⟨v, hv⟩
    have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ 7 ≤ v := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hge
    · change ρ6 0 = ρ 0; simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 0 (Or.inl (by decide))]
    · change ρ6 1 = ρ 1; simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 1 (Or.inl (by decide))]
    · change ρ6 2 = ρ 2; simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 2 (Or.inl (by decide))]
    · change ρ6 3 = ρ 3; simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 3 (Or.inl (by decide))]
    · change ρ6 4 = ρ 4; simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 4 (Or.inl (by decide))]
    · change ρ6 5 = ρ 5; simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 5 (Or.inl (by decide))]
    · change ρ6 6 = ρ 6; simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_same, hz 6 (Or.inl (by decide))]
    · dsimp only [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0]
      rw [setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 6 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 5 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 4 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 3 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 2 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 1 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 0 by omega))]
      exact dqFrameRegs49_ge7 ρ ⟨v, hv⟩ hge
  rw [hEq] at hseq
  exact runs_mono (by omega) hseq

/-- Forward-only `divQuotCleanG` emitter (`Stmt 49`, args `38..42`: `Mb Db OutQ w p`). -/
def emitDivQuotClean49 : Stmt 49 :=
  let fwd : Stmt 25 :=
    .seq (emitIsZeroAt 5 6 3 4)
    (.seq (emitCopyAt 5 1 3)
    (.seq (emitCXOff 6 1 0 0)
          (emitDivAt 0 1 2 3 4)))
  let rev : Stmt 25 :=
    .seq (emitDivRevAt 0 1 2 3 4)
    (.seq (emitCXOff 6 1 0 0)
    (.seq (emitCopyRevAt 5 1 3)
          (emitIsZeroRevAt 5 6 3 4)))
  let mid : Stmt 49 :=
    .seq (addCopies 40 7 48 1)
    (.seq (addCopies 4 8 48 1)
    (.seq (addCopies 3 8 48 1)
    (.seq (liftStmtRS (by decide : 25 ≤ 49) (.seq (emitXOff 6 0) (.seq (emitCCopyAt 6 8 7 3) (emitXOff 6 0))))
    (.seq (zeroReg 7) (zeroReg 8)))))
  .seq loadDqFrame49
  (.seq (liftStmtRS (by decide : 25 ≤ 49) fwd)
  (.seq mid
  (.seq (liftStmtRS (by decide : 25 ≤ 49) rev)
        zeroDqFrame49)))

def divQuotCost (ww m : Nat) : Nat :=
  (ww + 1) * ((ww + 1) * (5760 * m + 1000) + 8800 * m + 4600) + 8200 * m + 5200

theorem emitDivQuotClean49_spec {m : Nat} {w : List OutSym}
    (ρ : Regs 49) (pos : Nat) (hz : TopZero49_5 ρ)
    (hMm : ρ 38 + (ρ 41 + 1) ≤ m) (hDm : ρ 39 + (ρ 41 + 1) ≤ m)
    (hOm : ρ 40 + (ρ 41 + 1) ≤ m) (hPm : ρ 42 + divQuotSize (ρ 41) ≤ m)
    (hMP : Out (ρ 38) (ρ 41 + 1) (ρ 42) (divQuotSize (ρ 41)))
    (hDP : Out (ρ 39) (ρ 41 + 1) (ρ 42) (divQuotSize (ρ 41)))
    (hOP : Out (ρ 40) (ρ 41 + 1) (ρ 42) (divQuotSize (ρ 41))) :
    Runs w emitDivQuotClean49 ρ pos ρ pos (divQuotCost (ρ 41) m)
      (encodeQuantumGates (compile m (divQuotCleanG (ρ 38) (ρ 39) (ρ 40) (ρ 41) (ρ 42)))) := by
  have hdqs : divQuotSize (ρ 41) = 1 + (ρ 41 + 1) + ((ρ 41 + 1) + divSize (ρ 41) (ρ 41 + 1)) := rfl
  have hdz : divSize (ρ 41) (ρ 41 + 1) = (ρ 41 + 1) + (ρ 41 + 1) + (ρ 41 + 1) * divStepSize (ρ 41) := rfl
  have hL := loadDqFrame49_spec (m := m) (w := w) ρ pos hz (by omega) (by omega) (by omega) (by omega)
  set σ := dqFrameRegs49 ρ
  have h0 : σ 0 = ρ 38 := by simp [σ, dqFrameRegs49, setR_other, setR_same]
  have h1 : σ 1 = ρ 42 + 1 := by simp [σ, dqFrameRegs49, setR_other, setR_same]
  have h2 : σ 2 = ρ 41 := by simp [σ, dqFrameRegs49, setR_other, setR_same]
  have h3 : σ 3 = ρ 41 + 1 := by simp [σ, dqFrameRegs49, setR_other, setR_same]
  have h4 : σ 4 = ρ 42 + (1 + (ρ 41 + 1)) := by simp [σ, dqFrameRegs49, setR_other, setR_same]
  have h5 : σ 5 = ρ 39 := by simp [σ, dqFrameRegs49, setR_other, setR_same]
  have h6 : σ 6 = ρ 42 := by simp [σ, dqFrameRegs49, setR_same]
  let σ25 : Regs 25 := fun i => σ (liftRegRS (by decide : 25 ≤ 49) i)
  have hz7 : ZeroFrom 7 σ25 := by
    intro i hi; change σ ⟨i.val, by omega⟩ = 0
    dsimp only [σ]; rw [dqFrameRegs49_ge7 ρ ⟨i.val, by omega⟩ (by dsimp; omega)]
    exact hz ⟨i.val, by omega⟩ (Or.inl (by dsimp; omega))
  have hz14 : ZeroFrom 14 σ25 := fun i hi => hz7 i (by omega)
  -- Forward pass
  have hf1 := emitIsZeroAt_spec (m := m) (w := w) 5 6 3 4 (by decide) (by decide) (by decide) (by decide)
    σ25 pos hz14 (by change 1 ≤ σ 3; omega) (by change σ 5 + σ 3 ≤ m; omega)
    (by change σ 4 + σ 3 ≤ m; omega) (by change σ 6 < m; omega)
    (by unfold Out at hDP; change σ 5 + σ 3 ≤ σ 4 ∨ σ 4 + σ 3 ≤ σ 5; rw [h5, h3, h4]; omega)
    (by change σ 4 + (σ 3 - 1) ≠ σ 6; omega)
  have hf2 := emitCopyAt_spec (m := m) (w := w) 5 1 3 (by decide) (by decide) (by decide)
    σ25 pos hz14 (by change σ 5 + σ 3 ≤ m; omega) (by change σ 1 + σ 3 ≤ m; omega)
    (by unfold Out at hDP; change σ 5 ≠ σ 1; rw [h5, h1]; omega)
  have hf3 := emitCXOff_spec (m := m) (w := w) 6 1 (by decide) (by decide) 0 0
    σ25 pos hz14 (by change σ 6 + 0 < m; omega) (by change σ 1 + 0 < m; omega)
    (by change σ 6 + 0 ≠ σ 1 + 0; omega)
  have hf4 := emitDivAt_spec (m := m) (w := w) 0 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    σ25 pos hz7 (by change σ 3 = σ 2 + 1; omega)
    (by change σ 0 + (σ 2 + 1) ≤ m; omega) (by change σ 1 + (σ 2 + 1) ≤ m; omega)
    (by change σ 4 + divSize (σ 2) (σ 2 + 1) ≤ m; rw [h4, h2]; omega)
    (by unfold Out at hMP ⊢; change σ 0 + (σ 2 + 1) ≤ σ 4 ∨ σ 4 + divSize (σ 2) (σ 2 + 1) ≤ σ 0; rw [h0, h2, h4]; omega)
    (by unfold Out; change σ 1 + (σ 2 + 1) ≤ σ 4 ∨ σ 4 + divSize (σ 2) (σ 2 + 1) ≤ σ 1; rw [h1, h2, h4]; omega)
  have hFwd25 := runs_seq hf1 (runs_seq hf2 (runs_seq hf3 hf4))
  have hFwd := runs_liftStmtRS_preserve (by decide : 25 ≤ 49) hFwd25
  -- Reverse pass
  have hr1 := emitDivRevAt_spec (m := m) (w := w) 0 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    σ25 pos hz7 (by change σ 3 = σ 2 + 1; omega)
    (by change σ 0 + (σ 2 + 1) ≤ m; omega) (by change σ 1 + (σ 2 + 1) ≤ m; omega)
    (by change σ 4 + divSize (σ 2) (σ 2 + 1) ≤ m; rw [h4, h2]; omega)
    (by unfold Out at hMP ⊢; change σ 0 + (σ 2 + 1) ≤ σ 4 ∨ σ 4 + divSize (σ 2) (σ 2 + 1) ≤ σ 0; rw [h0, h2, h4]; omega)
    (by unfold Out; change σ 1 + (σ 2 + 1) ≤ σ 4 ∨ σ 4 + divSize (σ 2) (σ 2 + 1) ≤ σ 1; rw [h1, h2, h4]; omega)
  have hr2 := emitCXOff_spec (m := m) (w := w) 6 1 (by decide) (by decide) 0 0
    σ25 pos hz14 (by change σ 6 + 0 < m; omega) (by change σ 1 + 0 < m; omega)
    (by change σ 6 + 0 ≠ σ 1 + 0; omega)
  have hr3 := emitCopyRevAt_spec (m := m) (w := w) 5 1 3 (by decide) (by decide) (by decide)
    σ25 pos hz14 (by change σ 5 + σ 3 ≤ m; omega) (by change σ 1 + σ 3 ≤ m; omega)
    (by unfold Out at hDP; change σ 5 ≠ σ 1; rw [h5, h1]; omega)
  have hr4 := emitIsZeroRevAt_spec (m := m) (w := w) 5 6 3 4 (by decide) (by decide) (by decide) (by decide)
    σ25 pos hz14 (by change 1 ≤ σ 3; omega) (by change σ 5 + σ 3 ≤ m; omega)
    (by change σ 4 + σ 3 ≤ m; omega) (by change σ 6 < m; omega)
    (by unfold Out at hDP; change σ 5 + σ 3 ≤ σ 4 ∨ σ 4 + σ 3 ≤ σ 5; rw [h5, h3, h4]; omega)
    (by change σ 4 + (σ 3 - 1) ≠ σ 6; omega)
  have hRev25 := runs_seq hr1 (runs_seq hr2 (runs_seq hr3 hr4))
  have hRev := runs_liftStmtRS_preserve (by decide : 25 ≤ 49) hRev25
  -- Mid pass (load 7 := OutQ, 8 := divQ w sub, emit X, ccopy, X, zero 7, 8)
  have hσ48 : σ 48 = 0 := by dsimp only [σ]; rw [dqFrameRegs49_ge7 ρ 48 (by decide)]; exact hz 48 (Or.inr (by decide))
  have hσ40 : σ 40 = ρ 40 := dqFrameRegs49_ge7 ρ 40 (by decide)
  have hσ7 : σ 7 = 0 := by dsimp only [σ]; rw [dqFrameRegs49_ge7 ρ 7 (by decide)]; exact hz 7 (Or.inl (by decide))
  have hσ8 : σ 8 = 0 := by dsimp only [σ]; rw [dqFrameRegs49_ge7 ρ 8 (by decide)]; exact hz 8 (Or.inl (by decide))
  have m0 := addCopies_spec (w := w) (40 : Fin 50) 7 48 (by decide) (by decide) (by decide) 1 σ pos hσ48
  set τ0 := setR σ 7 (σ 7 + 1 * σ 40)
  have m1 := addCopies_spec (w := w) (4 : Fin 50) 8 48 (by decide) (by decide) (by decide) 1 τ0 pos (by simp [τ0, setR_other, hσ48])
  set τ1 := setR τ0 8 (τ0 8 + 1 * τ0 4)
  have m2 := addCopies_spec (w := w) (3 : Fin 50) 8 48 (by decide) (by decide) (by decide) 1 τ1 pos (by simp [τ1, τ0, setR_other, hσ48])
  set τ2 := setR τ1 8 (τ1 8 + 1 * τ1 3)
  have hτ2_6 : τ2 (liftRegRS (by decide : 25 ≤ 49) 6) = ρ 42 := by
    change τ2 6 = ρ 42; simp [τ2, τ1, τ0, setR_other, h6]
  have hτ2_3 : τ2 (liftRegRS (by decide : 25 ≤ 49) 3) = ρ 41 + 1 := by
    change τ2 3 = ρ 41 + 1; simp [τ2, τ1, τ0, setR_other, h3]
  have hτ2_7 : τ2 (liftRegRS (by decide : 25 ≤ 49) 7) = ρ 40 := by
    change τ2 7 = ρ 40; simp [τ2, τ1, τ0, setR_other, setR_same, hσ7, hσ40]
  have hτ2_8 : τ2 (liftRegRS (by decide : 25 ≤ 49) 8) = divQ (ρ 41) (ρ 42 + dqOffSub (ρ 41)) := by
    change τ2 8 = _; simp [τ2, τ1, τ0, setR_other, setR_same, hσ8, h4, h3, divQ, dqOffSub]
  have hτ2_14 : ZeroFrom 14 (fun i : Fin 26 => τ2 (liftRegRS (by decide : 25 ≤ 49) i)) := fun i hi => by
    change τ2 ⟨i.val, by omega⟩ = 0
    dsimp only [τ2, τ1, τ0]
    rw [setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 8 by omega)),
        setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 8 by omega)),
        setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 7 by omega))]
    dsimp only [σ]; rw [dqFrameRegs49_ge7 ρ ⟨i.val, by omega⟩ (by dsimp; omega)]
    exact hz _ (Or.inl (by dsimp; omega))
  have hm1 := emitXOff_spec (m := m) (w := w) 6 (by decide) 0 (fun i => τ2 (liftRegRS (by decide : 25 ≤ 49) i)) pos hτ2_14
    (by rw [hτ2_6]; omega)
  have hm2 := emitCCopyAt_spec (m := m) (w := w) 6 8 7 3 (by decide) (by decide) (by decide) (by decide)
    (fun i => τ2 (liftRegRS (by decide : 25 ≤ 49) i)) pos hτ2_14
    (by rw [hτ2_6]; omega) (by rw [hτ2_8, hτ2_3]; unfold divQ dqOffSub; omega)
    (by rw [hτ2_7, hτ2_3]; omega)
    (by rw [hτ2_6, hτ2_7, hτ2_3]; rcases hOP with h | h <;> omega)
    (by rw [hτ2_8, hτ2_7]; unfold divQ dqOffSub; rcases hOP with h | h <;> omega)
  have hm3 := emitXOff_spec (m := m) (w := w) 6 (by decide) 0 (fun i => τ2 (liftRegRS (by decide : 25 ≤ 49) i)) pos hτ2_14
    (by rw [hτ2_6]; omega)
  have hMidG := runs_liftStmtRS_preserve (by decide : 25 ≤ 49) (runs_seq hm1 (runs_seq hm2 hm3))
  have mz0 := zeroReg_spec (w := w) (7 : Fin 50) (ρ 40) τ2 pos (by exact hτ2_7)
  set τ3 := setR τ2 7 0
  have mz1 := zeroReg_spec (w := w) (8 : Fin 50) (divQ (ρ 41) (ρ 42 + dqOffSub (ρ 41))) τ3 pos
    (by rw [show τ3 8 = τ2 8 from setR_other _ _ (by decide)]; exact hτ2_8)
  have hτ_back : setR τ3 8 0 = σ := by
    funext i; by_cases h8 : i = 8
    · subst h8; simp [setR_same, hσ8]
    · by_cases h7 : i = 7
      · subst h7; simp [τ3, setR_other, setR_same, hσ7]
      · simp [τ3, τ2, τ1, τ0, setR_other _ _ h8, setR_other _ _ h7]
  rw [hτ_back] at mz1
  have hMid := runs_seq m0 (runs_seq m1 (runs_seq m2 (runs_seq hMidG (runs_seq mz0 mz1))))
  have hZ := zeroDqFrame49_spec (m := m) (w := w) ρ pos hz (by omega) (by omega) (by omega)
  have hAll := runs_seq hL (runs_seq hFwd (runs_seq hMid (runs_seq hRev hZ)))
  simp only [List.nil_append, List.append_nil, ← enc_app, Nat.add_zero] at hAll
  have hσ25_eq : σ25 0 = ρ 38 ∧ σ25 1 = ρ 42 + 1 ∧ σ25 2 = ρ 41 ∧ σ25 3 = ρ 41 + 1 ∧
      σ25 4 = ρ 42 + (1 + (ρ 41 + 1)) ∧ σ25 5 = ρ 39 ∧ σ25 6 = ρ 42 :=
    ⟨h0, h1, h2, h3, h4, h5, h6⟩
  have hτ0_4 : τ0 4 = ρ 42 + (1 + (ρ 41 + 1)) := by simp [τ0, setR_other, h4]
  have hτ1_3 : τ1 3 = ρ 41 + 1 := by simp [τ1, τ0, setR_other, h3]
  change Runs w emitDivQuotClean49 ρ pos ρ pos _ _ at hAll
  rw [hσ25_eq.1, hσ25_eq.2.1, hσ25_eq.2.2.1, hσ25_eq.2.2.2.1, hσ25_eq.2.2.2.2.1, hσ25_eq.2.2.2.2.2.1, hσ25_eq.2.2.2.2.2.2,
      hσ40, hτ0_4, hτ1_3, hτ2_6, hτ2_3, hτ2_7, hτ2_8] at hAll
  have hOut :
      (isZeroG (ρ 39) (ρ 42) (ρ 41 + 1) (ρ 42 + (1 + (ρ 41 + 1))) ++
        (copyG (ρ 39) (ρ 42 + 1) (ρ 41 + 1) ++
          ([AG.cx (ρ 42) (ρ 42 + 1)] ++ divG (ρ 38) (ρ 42 + 1) (ρ 41) (ρ 41 + 1) (ρ 42 + (1 + (ρ 41 + 1)))))) ++
      (([AG.x (ρ 42)] ++ (ccopyG (ρ 42) (divQ (ρ 41) (ρ 42 + dqOffSub (ρ 41))) (ρ 40) (ρ 41 + 1) ++ [AG.x (ρ 42)])) ++
       ((divG (ρ 38) (ρ 42 + 1) (ρ 41) (ρ 41 + 1) (ρ 42 + (1 + (ρ 41 + 1)))).reverse ++
        ([AG.cx (ρ 42) (ρ 42 + 1)] ++
          ((copyG (ρ 39) (ρ 42 + 1) (ρ 41 + 1)).reverse ++
           (isZeroG (ρ 39) (ρ 42) (ρ 41 + 1) (ρ 42 + (1 + (ρ 41 + 1)))).reverse)))) =
      divQuotCleanG (ρ 38) (ρ 39) (ρ 40) (ρ 41) (ρ 42) := by
    unfold divQuotCleanG divQuotFwdG dqOffZ dqOffDsafe dqOffSub
    simp only [Nat.add_zero, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.append_assoc]
  rw [hOut] at hAll
  refine runs_mono ?_ hAll
  -- Cost bound: quadratic in u = ρ 41 + 1
  have hdivQ_le : divQ (ρ 41) (ρ 42 + dqOffSub (ρ 41)) ≤ m := by unfold divQ dqOffSub; omega
  set u := ρ 41 + 1
  have hsq : u * (2880 * m + 470) + u * (2880 * m + 520) ≤ u * (5760 * m + 1000) := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left u (by omega)
  have hlin : (u * (2880 * m + 470) + 3100 * m + 1800) + (u * (2880 * m + 520) + 3400 * m + 2400) +
      (768 * m + 120) + (192 * m + 27) + (288 * m + 36) + (192 * m + 40) + (768 * m + 150) ≤
      u * (5760 * m + 1000) + 8800 * m + 4600 := by omega
  have htop :
      u * (u * (2880 * m + 470) + 3100 * m + 1800) +
      u * (u * (2880 * m + 520) + 3400 * m + 2400) +
      u * (768 * m + 120) + u * (192 * m + 27) + u * (288 * m + 36) +
      u * (192 * m + 40) + u * (768 * m + 150) ≤
      u * (u * (5760 * m + 1000) + 8800 * m + 4600) := by
    rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add]
    exact Nat.mul_le_mul_left u hlin
  unfold divQuotCost
  change _ ≤ u * (u * (5760 * m + 1000) + 8800 * m + 4600) + 8200 * m + 5200
  omega

/-- Entry/exit invariant for 8-argument `Stmt 49` emitters (args in `38..45`). -/
def TopZero49_8 (ρ : Regs 49) : Prop :=
  ∀ i : Fin 50, (i.val < 38 ∨ 46 ≤ i.val) → ρ i = 0

private def wcSlice (nodesBase dReg qReg doSplit ohRow fireBit w : Nat) : Nat → Nat → List AG
  | _, 0 => []
  | s, c + 1 =>
    ([AG.ccx doSplit (ohRow + s) fireBit] ++
     ccopyG fireBit dReg (nodesBase + (2 * s + 1) * (w + 1)) (w + 1) ++
     ccopyG fireBit qReg (nodesBase + (2 * s + 2) * (w + 1)) (w + 1) ++
     [AG.ccx doSplit (ohRow + s) fireBit]) ++
    wcSlice nodesBase dReg qReg doSplit ohRow fireBit w (s + 1) c

private theorem wcSlice_append (nodesBase dReg qReg doSplit ohRow fireBit w : Nat) :
    ∀ c s, wcSlice nodesBase dReg qReg doSplit ohRow fireBit w s (c + 1) =
      wcSlice nodesBase dReg qReg doSplit ohRow fireBit w s c ++
      ([AG.ccx doSplit (ohRow + (s + c)) fireBit] ++
       ccopyG fireBit dReg (nodesBase + (2 * (s + c) + 1) * (w + 1)) (w + 1) ++
       ccopyG fireBit qReg (nodesBase + (2 * (s + c) + 2) * (w + 1)) (w + 1) ++
       [AG.ccx doSplit (ohRow + (s + c)) fireBit])
  | 0, s => by simp [wcSlice]
  | c + 1, s => by
    unfold wcSlice
    rw [wcSlice_append nodesBase dReg qReg doSplit ohRow fireBit w c (s + 1), show s + 1 + c = s + (c + 1) by omega]
    simp only [List.append_assoc]

private theorem wcSlice_eq_rsWriteChildrenG (nodesBase dReg qReg doSplit ohRow fireBit w : Nat) :
    ∀ k, wcSlice nodesBase dReg qReg doSplit ohRow fireBit w 0 k =
      rsWriteChildrenG nodesBase dReg qReg doSplit ohRow fireBit w k
  | 0 => rfl
  | k + 1 => by
    rw [wcSlice_append, wcSlice_eq_rsWriteChildrenG nodesBase dReg qReg doSplit ohRow fireBit w k]
    simp [rsWriteChildrenG, List.append_assoc]

/-- Forward-only `rsWriteChildrenG` emitter (`Stmt 49`, args `38..45`: `nodesBase dReg qReg doSplit ohRow fireBit w k`). -/
def emitRsWriteChildren49 : Stmt 49 :=
  .seq
    (.seq (addCopies 41 0 48 1) (.seq (addCopies 42 1 48 1) (.seq (addCopies 43 2 48 1)
      (.seq (addCopies 39 3 48 1) (.seq (addCopies 40 4 48 1) (.seq (addCopies 44 7 48 1)
      (.seq (.inc 7) (.seq (addCopies 38 5 48 1) (.seq (addCopies 7 5 48 1)
      (.seq (addCopies 38 6 48 1) (.seq (addCopies 7 6 48 2) (addCopies 45 46 48 1))))))))))))
  (.seq
    (.whileNZ 46
      (.seq (liftStmtRS (by decide : 25 ≤ 49)
        (.seq (emitCCXOff 0 1 2 0 0 0)
        (.seq (emitCCopyAt 2 3 5 7)
        (.seq (emitCCopyAt 2 4 6 7)
              (emitCCXOff 0 1 2 0 0 0)))))
      (.seq (.inc 1)
      (.seq (addCopies 7 5 48 2)
      (.seq (addCopies 7 6 48 2)
            (.dec 46))))))
    (.seq (zeroReg 0) (.seq (zeroReg 1) (.seq (zeroReg 2) (.seq (zeroReg 3)
      (.seq (zeroReg 4) (.seq (zeroReg 5) (.seq (zeroReg 6) (zeroReg 7)))))))))

def rsWriteChildrenCost (k ww m : Nat) : Nat :=
  k * ((ww + 1) * (576 * m + 72) + 1150 * m + 420) + 320 * m + 250

private theorem emitRsWriteChildren49_loop {m : Nat} {w : List OutSym}
    (nodesBase dReg qReg doSplit ohRow fireBit ww : Nat) :
    ∀ (c s : Nat) (ρ : Regs 49) (pos : Nat),
      (∀ i : Fin 50, (8 ≤ i.val ∧ i.val < 38) ∨ 47 ≤ i.val → ρ i = 0) →
      ρ 0 = doSplit → ρ 1 = ohRow + s → ρ 2 = fireBit → ρ 3 = dReg → ρ 4 = qReg →
      ρ 5 = nodesBase + (2 * s + 1) * (ww + 1) →
      ρ 6 = nodesBase + (2 * s + 2) * (ww + 1) →
      ρ 7 = ww + 1 → ρ 46 = c →
      nodesBase + (2 * (s + c) + 1) * (ww + 1) ≤ m →
      dReg + (ww + 1) ≤ m → qReg + (ww + 1) ≤ m →
      doSplit < m → ohRow + (s + c) ≤ m → fireBit < m →
      nodesBase + (2 * (s + c) + 1) * (ww + 1) ≤ dReg →
      nodesBase + (2 * (s + c) + 1) * (ww + 1) ≤ qReg →
      nodesBase + (2 * (s + c) + 1) * (ww + 1) ≤ fireBit →
      doSplit ≠ fireBit → (∀ j, j < s + c → ohRow + j ≠ fireBit) →
      Runs w (.whileNZ 46
        (.seq (liftStmtRS (by decide : 25 ≤ 49)
          (.seq (emitCCXOff 0 1 2 0 0 0)
          (.seq (emitCCopyAt 2 3 5 7)
          (.seq (emitCCopyAt 2 4 6 7)
                (emitCCXOff 0 1 2 0 0 0)))))
        (.seq (.inc 1) (.seq (addCopies 7 5 48 2) (.seq (addCopies 7 6 48 2) (.dec 46))))))
        ρ pos
        (setR (setR (setR (setR ρ 1 (ohRow + (s + c)))
          5 (nodesBase + (2 * (s + c) + 1) * (ww + 1)))
          6 (nodesBase + (2 * (s + c) + 2) * (ww + 1))) 46 0)
        pos (c * ((ww + 1) * (576 * m + 72) + 1150 * m + 420) + 2)
        (encodeQuantumGates (compile m (wcSlice nodesBase dReg qReg doSplit ohRow fireBit ww s c)))
  | 0, s, ρ, pos, _, _, h1, _, _, _, h5, h6, _, h46, _, _, _, _, _, _, _, _, _, _, _ => by
    have heq : setR (setR (setR (setR ρ 1 (ohRow + (s + 0)))
        5 (nodesBase + (2 * (s + 0) + 1) * (ww + 1)))
        6 (nodesBase + (2 * (s + 0) + 2) * (ww + 1))) 46 0 = ρ := by
      funext i; by_cases h46i : i = 46
      · subst h46i; simp [setR_same, h46]
      · by_cases h6i : i = 6
        · subst h6i; simp [setR_other, setR_same, h6]
        · by_cases h5i : i = 5
          · subst h5i; simp [setR_other, setR_same, h5]
          · by_cases h1i : i = 1
            · subst h1i; simp [setR_other, setR_same, h1]
            · simp [setR_other _ _ h46i, setR_other _ _ h6i, setR_other _ _ h5i, setR_other _ _ h1i]
    rw [heq]; simp only [Nat.zero_mul, Nat.zero_add, wcSlice, enc_nil]
    exact runs_whileNZ_zero h46
  | c + 1, s, ρ, pos, hz, h0, h1, h2, h3, h4, h5, h6, h7, h46,
      hNm, hDm, hQm, hDsm, hOhm, hFm, hNd, hNq, hNf, hDsf, hOhf => by
    have hmul_le : (2 * s + 2) * (ww + 1) + (ww + 1) ≤ (2 * (s + (c + 1)) + 1) * (ww + 1) := by
      have h1 : (2 * s + 2) * (ww + 1) + (ww + 1) = (2 * s + 3) * (ww + 1) := by
        calc (2 * s + 2) * (ww + 1) + (ww + 1) = (2 * s + 2) * (ww + 1) + 1 * (ww + 1) := by simp
          _ = ((2 * s + 2) + 1) * (ww + 1) := (Nat.add_mul _ _ _).symm
      rw [h1]; exact Nat.mul_le_mul_right _ (by omega)
    have hmul_le1 : (2 * s + 1) * (ww + 1) + (ww + 1) = (2 * s + 2) * (ww + 1) := by
      calc (2 * s + 1) * (ww + 1) + (ww + 1) = (2 * s + 1) * (ww + 1) + 1 * (ww + 1) := by simp
        _ = ((2 * s + 1) + 1) * (ww + 1) := (Nat.add_mul _ _ _).symm
    let ρ25 : Regs 25 := fun i => ρ (liftRegRS (by decide : 25 ≤ 49) i)
    have hz14 : ZeroFrom 14 ρ25 := fun i hi => hz ⟨i.val, by omega⟩ (Or.inl (by dsimp; omega))
    have hc1 := emitCCXOff_spec (m := m) (w := w) 0 1 2 (by decide) (by decide) (by decide) 0 0 0
      ρ25 pos hz14 (by change ρ 0 + 0 < m; omega) (by change ρ 1 + 0 < m; omega) (by change ρ 2 + 0 < m; omega)
      (by change ρ 0 + 0 ≠ ρ 2 + 0; omega) (by change ρ 1 + 0 ≠ ρ 2 + 0; rw [h1, h2]; exact hOhf s (by omega))
    have hc2 := emitCCopyAt_spec (m := m) (w := w) 2 3 5 7 (by decide) (by decide) (by decide) (by decide)
      ρ25 pos hz14 (by change ρ 2 < m; omega) (by change ρ 3 + ρ 7 ≤ m; omega)
      (by change ρ 5 + ρ 7 ≤ m; omega)
      (by change ρ 2 < ρ 5 ∨ ρ 5 + ρ 7 ≤ ρ 2; omega) (by change ρ 3 ≠ ρ 5; omega)
    have hc3 := emitCCopyAt_spec (m := m) (w := w) 2 4 6 7 (by decide) (by decide) (by decide) (by decide)
      ρ25 pos hz14 (by change ρ 2 < m; omega) (by change ρ 4 + ρ 7 ≤ m; omega)
      (by change ρ 6 + ρ 7 ≤ m; omega)
      (by change ρ 2 < ρ 6 ∨ ρ 6 + ρ 7 ≤ ρ 2; omega) (by change ρ 4 ≠ ρ 6; omega)
    have hg := runs_liftStmtRS_preserve (by decide : 25 ≤ 49) (runs_seq hc1 (runs_seq hc2 (runs_seq hc3 hc1)))
    have h48 : ρ 48 = 0 := hz 48 (Or.inr (by decide))
    have ha1 := runs_inc (w := w) (1 : Fin 50) ρ pos
    set ρ1 := setR ρ 1 (ρ 1 + 1)
    have ha2 := addCopies_spec (w := w) (7 : Fin 50) 5 48 (by decide) (by decide) (by decide) 2 ρ1 pos (by simp [ρ1, setR_other, h48])
    set ρ2 := setR ρ1 5 (ρ1 5 + 2 * ρ1 7)
    have ha3 := addCopies_spec (w := w) (7 : Fin 50) 6 48 (by decide) (by decide) (by decide) 2 ρ2 pos (by simp [ρ2, ρ1, setR_other, h48])
    set ρ3 := setR ρ2 6 (ρ2 6 + 2 * ρ2 7)
    have ha4 := runs_dec (w := w) (46 : Fin 50) ρ3 pos
    set ρ4 := setR ρ3 46 (ρ3 46 - 1)
    have hbody := runs_seq hg (runs_seq ha1 (runs_seq ha2 (runs_seq ha3 ha4)))
    simp only [List.append_nil, ← enc_app, Nat.add_zero] at hbody
    have hρ4_oth : ∀ i : Fin 50, i ≠ 1 → i ≠ 5 → i ≠ 6 → i ≠ 46 → ρ4 i = ρ i := fun i a b c d => by
      simp [ρ4, ρ3, ρ2, ρ1, setR_other _ _ a, setR_other _ _ b, setR_other _ _ c, setR_other _ _ d]
    have hρ4_1 : ρ4 1 = ohRow + (s + 1) := by simp [ρ4, ρ3, ρ2, ρ1, setR_other, setR_same, h1]; omega
    have hρ4_5 : ρ4 5 = nodesBase + (2 * (s + 1) + 1) * (ww + 1) := by
      simp [ρ4, ρ3, ρ2, ρ1, setR_other, setR_same, h5, h7, Nat.add_mul, Nat.mul_add]; omega
    have hρ4_6 : ρ4 6 = nodesBase + (2 * (s + 1) + 2) * (ww + 1) := by
      simp [ρ4, ρ3, ρ2, ρ1, setR_other, setR_same, h6, h7, Nat.add_mul, Nat.mul_add]; omega
    have hρ4_46 : ρ4 46 = c := by simp [ρ4, ρ3, ρ2, ρ1, setR_other, setR_same, h46]
    have hih := emitRsWriteChildren49_loop (m := m) (w := w) nodesBase dReg qReg doSplit ohRow fireBit ww c (s + 1) ρ4 pos
      (fun i hi => by rw [hρ4_oth i (Fin.ne_of_val_ne (by omega)) (Fin.ne_of_val_ne (by omega)) (Fin.ne_of_val_ne (by omega)) (Fin.ne_of_val_ne (by omega))]; exact hz i hi)
      (by rw [hρ4_oth 0 (by decide) (by decide) (by decide) (by decide)]; exact h0) hρ4_1
      (by rw [hρ4_oth 2 (by decide) (by decide) (by decide) (by decide)]; exact h2)
      (by rw [hρ4_oth 3 (by decide) (by decide) (by decide) (by decide)]; exact h3)
      (by rw [hρ4_oth 4 (by decide) (by decide) (by decide) (by decide)]; exact h4)
      hρ4_5 hρ4_6
      (by rw [hρ4_oth 7 (by decide) (by decide) (by decide) (by decide)]; exact h7) hρ4_46
      (by rw [show s + 1 + c = s + (c + 1) by omega]; exact hNm) hDm hQm hDsm
      (by rw [show s + 1 + c = s + (c + 1) by omega]; exact hOhm) hFm
      (by rw [show s + 1 + c = s + (c + 1) by omega]; exact hNd)
      (by rw [show s + 1 + c = s + (c + 1) by omega]; exact hNq)
      (by rw [show s + 1 + c = s + (c + 1) by omega]; exact hNf) hDsf
      (fun j hj => hOhf j (by omega))
    have hloop := runs_whileNZ_nz (by omega : ρ 46 ≠ 0) hbody hih
    have hfin : setR (setR (setR (setR ρ4 1 (ohRow + (s + 1 + c)))
        5 (nodesBase + (2 * (s + 1 + c) + 1) * (ww + 1)))
        6 (nodesBase + (2 * (s + 1 + c) + 2) * (ww + 1))) 46 0 =
        setR (setR (setR (setR ρ 1 (ohRow + (s + (c + 1))))
        5 (nodesBase + (2 * (s + (c + 1)) + 1) * (ww + 1)))
        6 (nodesBase + (2 * (s + (c + 1)) + 2) * (ww + 1))) 46 0 := by
      funext i; by_cases h46i : i = 46
      · subst h46i; simp [setR_same]
      · by_cases h6i : i = 6
        · subst h6i; simp [setR_other, setR_same, show s + 1 + c = s + (c + 1) by omega]
        · by_cases h5i : i = 5
          · subst h5i; simp [setR_other, setR_same, show s + 1 + c = s + (c + 1) by omega]
          · by_cases h1i : i = 1
            · subst h1i; simp [setR_other, setR_same, show s + 1 + c = s + (c + 1) by omega]
            · simp [setR_other _ _ h46i, setR_other _ _ h6i, setR_other _ _ h5i, setR_other _ _ h1i, hρ4_oth i h1i h5i h6i h46i]
    rw [hfin, ← enc_app] at hloop
    have hρ25_eq : ρ25 0 = doSplit ∧ ρ25 1 = ohRow + s ∧ ρ25 2 = fireBit ∧ ρ25 3 = dReg ∧
        ρ25 4 = qReg ∧ ρ25 5 = nodesBase + (2 * s + 1) * (ww + 1) ∧
        ρ25 6 = nodesBase + (2 * s + 2) * (ww + 1) ∧ ρ25 7 = ww + 1 :=
      ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
    have hρ1_7 : ρ1 7 = ww + 1 := by simp [ρ1, setR_other, h7]
    have hρ2_7 : ρ2 7 = ww + 1 := by simp [ρ2, ρ1, setR_other, h7]
    rw [hρ25_eq.1, hρ25_eq.2.1, hρ25_eq.2.2.1, hρ25_eq.2.2.2.1, hρ25_eq.2.2.2.2.1,
        hρ25_eq.2.2.2.2.2.1, hρ25_eq.2.2.2.2.2.2.1, hρ25_eq.2.2.2.2.2.2.2, hρ1_7, hρ2_7] at hloop
    have hOut :
        ([AG.ccx doSplit (ohRow + s) fireBit] ++
         (ccopyG fireBit dReg (nodesBase + (2 * s + 1) * (ww + 1)) (ww + 1) ++
          (ccopyG fireBit qReg (nodesBase + (2 * s + 2) * (ww + 1)) (ww + 1) ++
           [AG.ccx doSplit (ohRow + s) fireBit]))) ++
        wcSlice nodesBase dReg qReg doSplit ohRow fireBit ww (s + 1) c =
        wcSlice nodesBase dReg qReg doSplit ohRow fireBit ww s (c + 1) := by
      conv => rhs; unfold wcSlice
      simp only [List.append_assoc]
    rw [hOut] at hloop
    refine runs_mono ?_ hloop
    have hstep_cost : (ww + 1) * (288 * m + 36) + (ww + 1) * (288 * m + 36) = (ww + 1) * (576 * m + 72) := by
      rw [← Nat.mul_add]; congr 1; omega
    have hw1m : ww + 1 ≤ m := by omega
    have hmul_eq : (c + 1) * ((ww + 1) * (576 * m + 72) + 1150 * m + 420) =
        c * ((ww + 1) * (576 * m + 72) + 1150 * m + 420) + ((ww + 1) * (576 * m + 72) + 1150 * m + 420) := by
      rw [Nat.add_mul, Nat.one_mul]
    omega


private def wcFrameRegs49 (ρ : Regs 49) : Regs 49 := fun i =>
  if i = 0 then ρ 41
  else if i = 1 then ρ 42
  else if i = 2 then ρ 43
  else if i = 3 then ρ 39
  else if i = 4 then ρ 40
  else if i = 5 then ρ 38 + (ρ 44 + 1)
  else if i = 6 then ρ 38 + 2 * (ρ 44 + 1)
  else if i = 7 then ρ 44 + 1
  else if i = 46 then ρ 45
  else ρ i

private theorem loadWcFrame49_spec {m : Nat} {w : List OutSym} (ρ : Regs 49) (pos : Nat) (hz : TopZero49_8 ρ)
    (h38 : ρ 38 ≤ m) (h39 : ρ 39 ≤ m) (h40 : ρ 40 ≤ m) (h41 : ρ 41 ≤ m)
    (h42 : ρ 42 ≤ m) (h43 : ρ 43 ≤ m) (h44 : ρ 44 + 1 ≤ m) (h45 : ρ 45 ≤ m) :
    Runs w (.seq (addCopies 41 0 48 1) (.seq (addCopies 42 1 48 1) (.seq (addCopies 43 2 48 1)
      (.seq (addCopies 39 3 48 1) (.seq (addCopies 40 4 48 1) (.seq (addCopies 44 7 48 1)
      (.seq (.inc 7) (.seq (addCopies 38 5 48 1) (.seq (addCopies 7 5 48 1)
      (.seq (addCopies 38 6 48 1) (.seq (addCopies 7 6 48 2) (addCopies 45 46 48 1))))))))))))
      ρ pos (wcFrameRegs49 ρ) pos (220 * m + 160) [] := by
  have hz48 : ρ 48 = 0 := hz 48 (Or.inr (by decide))
  have s0 := addCopies_spec (w := w) (41 : Fin 50) 0 48 (by decide) (by decide) (by decide) 1 ρ pos hz48
  set ρ0 := setR ρ 0 (ρ 0 + 1 * ρ 41)
  have s1 := addCopies_spec (w := w) (42 : Fin 50) 1 48 (by decide) (by decide) (by decide) 1 ρ0 pos (by simp [ρ0, setR_other, hz48])
  set ρ1 := setR ρ0 1 (ρ0 1 + 1 * ρ0 42)
  have s2 := addCopies_spec (w := w) (43 : Fin 50) 2 48 (by decide) (by decide) (by decide) 1 ρ1 pos (by simp [ρ1, ρ0, setR_other, hz48])
  set ρ2 := setR ρ1 2 (ρ1 2 + 1 * ρ1 43)
  have s3 := addCopies_spec (w := w) (39 : Fin 50) 3 48 (by decide) (by decide) (by decide) 1 ρ2 pos (by simp [ρ2, ρ1, ρ0, setR_other, hz48])
  set ρ3 := setR ρ2 3 (ρ2 3 + 1 * ρ2 39)
  have s4 := addCopies_spec (w := w) (40 : Fin 50) 4 48 (by decide) (by decide) (by decide) 1 ρ3 pos (by simp [ρ3, ρ2, ρ1, ρ0, setR_other, hz48])
  set ρ4 := setR ρ3 4 (ρ3 4 + 1 * ρ3 40)
  have s5 := addCopies_spec (w := w) (44 : Fin 50) 7 48 (by decide) (by decide) (by decide) 1 ρ4 pos (by simp [ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz48])
  set ρ5 := setR ρ4 7 (ρ4 7 + 1 * ρ4 44)
  have s6 := runs_inc (w := w) (7 : Fin 50) ρ5 pos
  set ρ6 := setR ρ5 7 (ρ5 7 + 1)
  have s7 := addCopies_spec (w := w) (38 : Fin 50) 5 48 (by decide) (by decide) (by decide) 1 ρ6 pos (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz48])
  set ρ7 := setR ρ6 5 (ρ6 5 + 1 * ρ6 38)
  have s8 := addCopies_spec (w := w) (7 : Fin 50) 5 48 (by decide) (by decide) (by decide) 1 ρ7 pos (by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz48])
  set ρ8 := setR ρ7 5 (ρ7 5 + 1 * ρ7 7)
  have s9 := addCopies_spec (w := w) (38 : Fin 50) 6 48 (by decide) (by decide) (by decide) 1 ρ8 pos (by simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz48])
  set ρ9 := setR ρ8 6 (ρ8 6 + 1 * ρ8 38)
  have s10 := addCopies_spec (w := w) (7 : Fin 50) 6 48 (by decide) (by decide) (by decide) 2 ρ9 pos (by simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz48])
  set ρ10 := setR ρ9 6 (ρ9 6 + 2 * ρ9 7)
  have s11 := addCopies_spec (w := w) (45 : Fin 50) 46 48 (by decide) (by decide) (by decide) 1 ρ10 pos (by simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz48])
  have heq : setR ρ10 46 (ρ10 46 + 1 * ρ10 45) = wcFrameRegs49 ρ := by
    funext i; rcases i with ⟨v, hv⟩
    have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 46 ∨ (8 ≤ v ∧ v ≠ 46) := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨hge, h46⟩
    · change setR ρ10 46 _ 0 = wcFrameRegs49 ρ 0; simp [wcFrameRegs49, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 0 (Or.inl (by decide))]
    · change setR ρ10 46 _ 1 = wcFrameRegs49 ρ 1; simp [wcFrameRegs49, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 1 (Or.inl (by decide))]
    · change setR ρ10 46 _ 2 = wcFrameRegs49 ρ 2; simp [wcFrameRegs49, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 2 (Or.inl (by decide))]
    · change setR ρ10 46 _ 3 = wcFrameRegs49 ρ 3; simp [wcFrameRegs49, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 3 (Or.inl (by decide))]
    · change setR ρ10 46 _ 4 = wcFrameRegs49 ρ 4; simp [wcFrameRegs49, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 4 (Or.inl (by decide))]
    · change setR ρ10 46 _ 5 = wcFrameRegs49 ρ 5; simp [wcFrameRegs49, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 5 (Or.inl (by decide)), hz 7 (Or.inl (by decide))]
    · change setR ρ10 46 _ 6 = wcFrameRegs49 ρ 6; simp [wcFrameRegs49, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 6 (Or.inl (by decide)), hz 7 (Or.inl (by decide))]
    · change setR ρ10 46 _ 7 = wcFrameRegs49 ρ 7; simp [wcFrameRegs49, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 7 (Or.inl (by decide))]
    · change setR ρ10 46 _ 46 = wcFrameRegs49 ρ 46; simp [wcFrameRegs49, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 46 (Or.inr (by decide))]
    · dsimp only [wcFrameRegs49, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0]
      have hn0 : (⟨v, hv⟩ : Fin 50) ≠ 0 := Fin.ne_of_val_ne (show v ≠ 0 by omega)
      have hn1 : (⟨v, hv⟩ : Fin 50) ≠ 1 := Fin.ne_of_val_ne (show v ≠ 1 by omega)
      have hn2 : (⟨v, hv⟩ : Fin 50) ≠ 2 := Fin.ne_of_val_ne (show v ≠ 2 by omega)
      have hn3 : (⟨v, hv⟩ : Fin 50) ≠ 3 := Fin.ne_of_val_ne (show v ≠ 3 by omega)
      have hn4 : (⟨v, hv⟩ : Fin 50) ≠ 4 := Fin.ne_of_val_ne (show v ≠ 4 by omega)
      have hn5 : (⟨v, hv⟩ : Fin 50) ≠ 5 := Fin.ne_of_val_ne (show v ≠ 5 by omega)
      have hn6 : (⟨v, hv⟩ : Fin 50) ≠ 6 := Fin.ne_of_val_ne (show v ≠ 6 by omega)
      have hn7 : (⟨v, hv⟩ : Fin 50) ≠ 7 := Fin.ne_of_val_ne (show v ≠ 7 by omega)
      have hn46 : (⟨v, hv⟩ : Fin 50) ≠ 46 := Fin.ne_of_val_ne (show v ≠ 46 by omega)
      simp only [setR_other _ _ hn0, setR_other _ _ hn1, setR_other _ _ hn2, setR_other _ _ hn3,
                 setR_other _ _ hn4, setR_other _ _ hn5, setR_other _ _ hn6, setR_other _ _ hn7, setR_other _ _ hn46,
                 hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn46, ↓reduceIte]
  rw [heq] at s11
  have hAll := runs_seq s0 (runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5
    (runs_seq s6 (runs_seq s7 (runs_seq s8 (runs_seq s9 (runs_seq s10 s11))))))))))
  simp only [List.nil_append] at hAll
  have ha : ρ0 42 = ρ 42 := by simp [ρ0, setR_other]
  have hb : ρ1 43 = ρ 43 := by simp [ρ1, ρ0, setR_other]
  have hc : ρ2 39 = ρ 39 := by simp [ρ2, ρ1, ρ0, setR_other]
  have hd : ρ3 40 = ρ 40 := by simp [ρ3, ρ2, ρ1, ρ0, setR_other]
  have he : ρ4 44 = ρ 44 := by simp [ρ4, ρ3, ρ2, ρ1, ρ0, setR_other]
  have hf : ρ6 38 = ρ 38 := by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other]
  have hg : ρ7 7 = ρ 44 + 1 := by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 7 (Or.inl (by decide))]
  have hh : ρ8 38 = ρ 38 := by simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other]
  have hi : ρ9 7 = ρ 44 + 1 := by simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 7 (Or.inl (by decide))]
  have hj : ρ10 45 = ρ 45 := by simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other]
  rw [ha, hb, hc, hd, he, hf, hg, hh, hi, hj] at hAll
  refine runs_mono ?_ hAll; omega

private theorem zeroWcFrame49_spec {m : Nat} {w : List OutSym} (ρ : Regs 49) (pos : Nat) (hz : TopZero49_8 ρ)
    (h39 : ρ 39 ≤ m) (h40 : ρ 40 ≤ m) (h41 : ρ 41 ≤ m) (h43 : ρ 43 ≤ m)
    (h42_45 : ρ 42 + ρ 45 ≤ m) (h44 : ρ 44 + 1 ≤ m)
    (hN1 : ρ 38 + (2 * ρ 45 + 1) * (ρ 44 + 1) ≤ m) :
    Runs w (.seq (zeroReg 0) (.seq (zeroReg 1) (.seq (zeroReg 2) (.seq (zeroReg 3)
      (.seq (zeroReg 4) (.seq (zeroReg 5) (.seq (zeroReg 6) (zeroReg 7))))))))
      (setR (setR (setR (setR (wcFrameRegs49 ρ) 1 (ρ 42 + (0 + ρ 45)))
        5 (ρ 38 + (2 * (0 + ρ 45) + 1) * (ρ 44 + 1)))
        6 (ρ 38 + (2 * (0 + ρ 45) + 2) * (ρ 44 + 1))) 46 0)
      pos ρ pos (60 * m + 40) [] := by
  set τ := setR (setR (setR (setR (wcFrameRegs49 ρ) 1 (ρ 42 + (0 + ρ 45)))
    5 (ρ 38 + (2 * (0 + ρ 45) + 1) * (ρ 44 + 1)))
    6 (ρ 38 + (2 * (0 + ρ 45) + 2) * (ρ 44 + 1))) 46 0
  have z0 := zeroReg_spec (w := w) (0 : Fin 50) (ρ 41) τ pos (by simp [τ, wcFrameRegs49, setR_other])
  set τ0 := setR τ 0 0
  have z1 := zeroReg_spec (w := w) (1 : Fin 50) (ρ 42 + ρ 45) τ0 pos (by simp [τ0, τ, setR_other, setR_same])
  set τ1 := setR τ0 1 0
  have z2 := zeroReg_spec (w := w) (2 : Fin 50) (ρ 43) τ1 pos (by simp [τ1, τ0, τ, wcFrameRegs49, setR_other])
  set τ2 := setR τ1 2 0
  have z3 := zeroReg_spec (w := w) (3 : Fin 50) (ρ 39) τ2 pos (by simp [τ2, τ1, τ0, τ, wcFrameRegs49, setR_other])
  set τ3 := setR τ2 3 0
  have z4 := zeroReg_spec (w := w) (4 : Fin 50) (ρ 40) τ3 pos (by simp [τ3, τ2, τ1, τ0, τ, wcFrameRegs49, setR_other])
  set τ4 := setR τ3 4 0
  have z5 := zeroReg_spec (w := w) (5 : Fin 50) (ρ 38 + (2 * ρ 45 + 1) * (ρ 44 + 1)) τ4 pos (by simp [τ4, τ3, τ2, τ1, τ0, τ, setR_other, setR_same])
  set τ5 := setR τ4 5 0
  have z6 := zeroReg_spec (w := w) (6 : Fin 50) (ρ 38 + (2 * ρ 45 + 2) * (ρ 44 + 1)) τ5 pos (by simp [τ5, τ4, τ3, τ2, τ1, τ0, τ, setR_other, setR_same])
  set τ6 := setR τ5 6 0
  have z7 := zeroReg_spec (w := w) (7 : Fin 50) (ρ 44 + 1) τ6 pos (by simp [τ6, τ5, τ4, τ3, τ2, τ1, τ0, τ, wcFrameRegs49, setR_other])
  have hfin : setR τ6 7 0 = ρ := by
    funext i; rcases i with ⟨v, hv⟩
    have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 46 ∨ (8 ≤ v ∧ v ≠ 46) := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨hge, h46⟩
    · change setR τ6 7 0 0 = ρ 0; simp [τ6, τ5, τ4, τ3, τ2, τ1, τ0, setR_other, setR_same, hz 0 (Or.inl (by decide))]
    · change setR τ6 7 0 1 = ρ 1; simp [τ6, τ5, τ4, τ3, τ2, τ1, τ0, setR_other, setR_same, hz 1 (Or.inl (by decide))]
    · change setR τ6 7 0 2 = ρ 2; simp [τ6, τ5, τ4, τ3, τ2, τ1, τ0, setR_other, setR_same, hz 2 (Or.inl (by decide))]
    · change setR τ6 7 0 3 = ρ 3; simp [τ6, τ5, τ4, τ3, τ2, τ1, τ0, setR_other, setR_same, hz 3 (Or.inl (by decide))]
    · change setR τ6 7 0 4 = ρ 4; simp [τ6, τ5, τ4, τ3, τ2, τ1, τ0, setR_other, setR_same, hz 4 (Or.inl (by decide))]
    · change setR τ6 7 0 5 = ρ 5; simp [τ6, τ5, τ4, τ3, τ2, τ1, τ0, setR_other, setR_same, hz 5 (Or.inl (by decide))]
    · change setR τ6 7 0 6 = ρ 6; simp [τ6, τ5, τ4, τ3, τ2, τ1, τ0, setR_other, setR_same, hz 6 (Or.inl (by decide))]
    · change setR τ6 7 0 7 = ρ 7; simp [setR_same, hz 7 (Or.inl (by decide))]
    · change setR τ6 7 0 46 = ρ 46; simp [τ6, τ5, τ4, τ3, τ2, τ1, τ0, τ, setR_other, setR_same, hz 46 (Or.inr (by decide))]
    · dsimp only [τ6, τ5, τ4, τ3, τ2, τ1, τ0, τ, wcFrameRegs49]
      have hn0 : (⟨v, hv⟩ : Fin 50) ≠ 0 := Fin.ne_of_val_ne (show v ≠ 0 by omega)
      have hn1 : (⟨v, hv⟩ : Fin 50) ≠ 1 := Fin.ne_of_val_ne (show v ≠ 1 by omega)
      have hn2 : (⟨v, hv⟩ : Fin 50) ≠ 2 := Fin.ne_of_val_ne (show v ≠ 2 by omega)
      have hn3 : (⟨v, hv⟩ : Fin 50) ≠ 3 := Fin.ne_of_val_ne (show v ≠ 3 by omega)
      have hn4 : (⟨v, hv⟩ : Fin 50) ≠ 4 := Fin.ne_of_val_ne (show v ≠ 4 by omega)
      have hn5 : (⟨v, hv⟩ : Fin 50) ≠ 5 := Fin.ne_of_val_ne (show v ≠ 5 by omega)
      have hn6 : (⟨v, hv⟩ : Fin 50) ≠ 6 := Fin.ne_of_val_ne (show v ≠ 6 by omega)
      have hn7 : (⟨v, hv⟩ : Fin 50) ≠ 7 := Fin.ne_of_val_ne (show v ≠ 7 by omega)
      have hn46 : (⟨v, hv⟩ : Fin 50) ≠ 46 := Fin.ne_of_val_ne (show v ≠ 46 by omega)
      rw [setR_other _ _ hn7, setR_other _ _ hn6, setR_other _ _ hn5, setR_other _ _ hn4,
          setR_other _ _ hn3, setR_other _ _ hn2, setR_other _ _ hn1, setR_other _ _ hn0,
          setR_other _ _ hn46, setR_other _ _ hn6, setR_other _ _ hn5, setR_other _ _ hn1]
      unfold wcFrameRegs49
      simp only [hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn46, ↓reduceIte]
  rw [hfin] at z7
  have hAll := runs_seq z0 (runs_seq z1 (runs_seq z2 (runs_seq z3 (runs_seq z4 (runs_seq z5 (runs_seq z6 z7))))))
  simp only [List.nil_append] at hAll
  have hN2 : ρ 38 + (2 * ρ 45 + 2) * (ρ 44 + 1) ≤ 2 * m := by
    have : (2 * ρ 45 + 2) * (ρ 44 + 1) = (2 * ρ 45 + 1) * (ρ 44 + 1) + (ρ 44 + 1) := by
      calc (2 * ρ 45 + 2) * (ρ 44 + 1) = ((2 * ρ 45 + 1) + 1) * (ρ 44 + 1) := by congr 1
        _ = (2 * ρ 45 + 1) * (ρ 44 + 1) + (ρ 44 + 1) := by rw [Nat.add_mul, Nat.one_mul]
    omega
  refine runs_mono ?_ hAll; omega

theorem emitRsWriteChildren49_spec {m : Nat} {w : List OutSym}
    (ρ : Regs 49) (pos : Nat) (hz : TopZero49_8 ρ)
    (hNm : ρ 38 + (2 * ρ 45 + 1) * (ρ 44 + 1) ≤ m)
    (hDm : ρ 39 + (ρ 44 + 1) ≤ m) (hQm : ρ 40 + (ρ 44 + 1) ≤ m)
    (hDsm : ρ 41 < m) (hOhm : ρ 42 + ρ 45 ≤ m) (hFm : ρ 43 < m)
    (hNd : ρ 38 + (2 * ρ 45 + 1) * (ρ 44 + 1) ≤ ρ 39)
    (hNq : ρ 38 + (2 * ρ 45 + 1) * (ρ 44 + 1) ≤ ρ 40)
    (hNf : ρ 38 + (2 * ρ 45 + 1) * (ρ 44 + 1) ≤ ρ 43)
    (hDsf : ρ 41 ≠ ρ 43) (hOhf : ∀ j, j < ρ 45 → ρ 42 + j ≠ ρ 43) :
    Runs w emitRsWriteChildren49 ρ pos ρ pos (rsWriteChildrenCost (ρ 45) (ρ 44) m)
      (encodeQuantumGates (compile m (rsWriteChildrenG (ρ 38) (ρ 39) (ρ 40) (ρ 41) (ρ 42) (ρ 43) (ρ 44) (ρ 45)))) := by
  have hL := loadWcFrame49_spec (m := m) (w := w) ρ pos hz
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hLoop := emitRsWriteChildren49_loop (m := m) (w := w) (ρ 38) (ρ 39) (ρ 40) (ρ 41) (ρ 42) (ρ 43) (ρ 44) (ρ 45) 0 (wcFrameRegs49 ρ) pos
    (fun i hi => by
      dsimp only [wcFrameRegs49]
      have hn : ∀ k : Fin 50, k.val < 8 → i ≠ k := fun k hk => Fin.ne_of_val_ne (by omega)
      have hn46 : i ≠ 46 := Fin.ne_of_val_ne (by omega)
      simp only [hn 0 (by decide), hn 1 (by decide), hn 2 (by decide), hn 3 (by decide),
                 hn 4 (by decide), hn 5 (by decide), hn 6 (by decide), hn 7 (by decide), hn46, ↓reduceIte]
      exact hz i (by omega))
    (by simp [wcFrameRegs49]) (by simp [wcFrameRegs49]) (by simp [wcFrameRegs49])
    (by simp [wcFrameRegs49]) (by simp [wcFrameRegs49])
    (by simp [wcFrameRegs49]) (by simp [wcFrameRegs49])
    (by simp [wcFrameRegs49]) (by simp [wcFrameRegs49])
    (by simpa using hNm) hDm hQm hDsm (by simpa using hOhm) hFm
    (by simpa using hNd) (by simpa using hNq) (by simpa using hNf) hDsf (by simpa using hOhf)
  have hZ := zeroWcFrame49_spec (m := m) (w := w) ρ pos hz
    (by omega) (by omega) (by omega) (by omega) hOhm (by omega) hNm
  have hAll := runs_seq hL (runs_seq hLoop hZ)
  simp only [List.nil_append, List.append_nil, wcSlice_eq_rsWriteChildrenG] at hAll
  change Runs w emitRsWriteChildren49 ρ pos ρ pos _ _ at hAll
  refine runs_mono ?_ hAll
  unfold rsWriteChildrenCost; omega

/-- Entry/exit invariant for 4-argument `Stmt 49` emitters (args in `38..41`). -/
def TopZero49_4 (ρ : Regs 49) : Prop :=
  ∀ i : Fin 50, (i.val < 38 ∨ 42 ≤ i.val) → ρ i = 0

private def ohCcxSlice (doSplit ohCur ohNext : Nat) : Nat → Nat → List AG
  | _, 0 => []
  | s, c + 1 => [AG.ccx doSplit (ohCur + s) (ohNext + s)] ++ ohCcxSlice doSplit ohCur ohNext (s + 1) c

private theorem ohCcxSlice_append (doSplit ohCur ohNext : Nat) :
    ∀ c s, ohCcxSlice doSplit ohCur ohNext s (c + 1) =
      ohCcxSlice doSplit ohCur ohNext s c ++ [AG.ccx doSplit (ohCur + (s + c)) (ohNext + (s + c))]
  | 0, s => by simp [ohCcxSlice]
  | c + 1, s => by
    unfold ohCcxSlice
    rw [ohCcxSlice_append doSplit ohCur ohNext c (s + 1), show s + 1 + c = s + (c + 1) by omega]
    simp only [List.append_assoc]

private theorem ohCcxSlice_eq_stay (doSplit ohCur ohNext : Nat) :
    ∀ k, ohCcxSlice doSplit ohCur ohNext 0 k = rsOhStayG doSplit ohCur ohNext k
  | 0 => rfl
  | k + 1 => by
    rw [ohCcxSlice_append, ohCcxSlice_eq_stay doSplit ohCur ohNext k]
    simp [rsOhStayG]

private theorem ohCcxSlice_eq_inc (doSplit ohCur ohNext : Nat) :
    ∀ k, ohCcxSlice doSplit ohCur (ohNext + 1) 0 k = rsOhIncG doSplit ohCur ohNext k
  | 0 => rfl
  | k + 1 => by
    rw [ohCcxSlice_append, ohCcxSlice_eq_inc doSplit ohCur ohNext k]
    simp [rsOhIncG, show ohNext + 1 + k = ohNext + k + 1 by omega]

private theorem emitOhCcxLoop49 {m : Nat} {w : List OutSym} (doSplit ohCur ohNext : Nat) :
    ∀ (c s : Nat) (ρ : Regs 49) (pos : Nat),
      (∀ i : Fin 50, (3 ≤ i.val ∧ i.val < 38) ∨ 47 ≤ i.val → ρ i = 0) →
      ρ 0 = doSplit → ρ 1 = ohCur + s → ρ 2 = ohNext + s → ρ 46 = c →
      doSplit < m → ohCur + (s + c) ≤ m → ohNext + (s + c) ≤ m →
      (∀ j, j < s + c → doSplit ≠ ohNext + j) →
      (∀ j, j < s + c → ohCur + j ≠ ohNext + j) →
      Runs w (.whileNZ 46 (.seq (liftStmtRS (by decide : 25 ≤ 49) (emitCCXOff 0 1 2 0 0 0)) (.seq (.inc 1) (.seq (.inc 2) (.dec 46)))))
        ρ pos (setR (setR (setR ρ 1 (ohCur + (s + c))) 2 (ohNext + (s + c))) 46 0) pos
        (c * (390 * m + 100) + 2)
        (encodeQuantumGates (compile m (ohCcxSlice doSplit ohCur ohNext s c)))
  | 0, s, ρ, pos, _, _, h1, h2, h46, _, _, _, _, _ => by
    have heq : setR (setR (setR ρ 1 (ohCur + (s + 0))) 2 (ohNext + (s + 0))) 46 0 = ρ := by
      funext i; by_cases h46i : i = 46
      · subst h46i; simp [setR_same, h46]
      · by_cases h2i : i = 2
        · subst h2i; simp [setR_other, setR_same, h2]
        · by_cases h1i : i = 1
          · subst h1i; simp [setR_other, setR_same, h1]
          · simp [setR_other _ _ h46i, setR_other _ _ h2i, setR_other _ _ h1i]
    rw [heq]
    simpa [ohCcxSlice, enc_nil] using runs_whileNZ_zero (w := w) (r := (46 : Fin 50)) (p := pos)
      (body := .seq (liftStmtRS (by decide : 25 ≤ 49) (emitCCXOff 0 1 2 0 0 0)) (.seq (.inc 1) (.seq (.inc 2) (.dec 46)))) h46
  | c + 1, s, ρ, pos, hz, h0, h1, h2, h46, hDsm, hCm, hNm, hDn, hCn => by
    let ρ25 : Regs 25 := fun i => ρ (liftRegRS (by decide : 25 ≤ 49) i)
    have hz14 : ZeroFrom 14 ρ25 := fun i hi => hz ⟨i.val, by omega⟩ (Or.inl (by dsimp; omega))
    have hc' := emitCCXOff_spec (m := m) (w := w) 0 1 2 (by decide) (by decide) (by decide) 0 0 0
      ρ25 pos hz14 (by change ρ 0 + 0 < m; omega) (by change ρ 1 + 0 < m; omega) (by change ρ 2 + 0 < m; omega)
      (by change ρ 0 + 0 ≠ ρ 2 + 0; rw [h0, h2]; simpa using hDn s (by omega))
      (by change ρ 1 + 0 ≠ ρ 2 + 0; rw [h1, h2]; simpa using hCn s (by omega))
    have hc := runs_liftStmtRS_preserve (by decide : 25 ≤ 49) hc'
    have hi1 := runs_inc (w := w) (1 : Fin 50) ρ pos
    set ρ1 := setR ρ 1 (ρ 1 + 1)
    have hi2 := runs_inc (w := w) (2 : Fin 50) ρ1 pos
    set ρ2 := setR ρ1 2 (ρ1 2 + 1)
    have hd := runs_dec (w := w) (46 : Fin 50) ρ2 pos
    set ρ3 := setR ρ2 46 (ρ2 46 - 1)
    have hbody := runs_seq hc (runs_seq hi1 (runs_seq hi2 hd))
    simp only [List.append_nil, Nat.add_zero] at hbody
    have hρ3_oth : ∀ i : Fin 50, i ≠ 1 → i ≠ 2 → i ≠ 46 → ρ3 i = ρ i := fun i a b d => by
      simp [ρ3, ρ2, ρ1, setR_other _ _ a, setR_other _ _ b, setR_other _ _ d]
    have hih := emitOhCcxLoop49 (m := m) (w := w) doSplit ohCur ohNext c (s + 1) ρ3 pos
      (fun i hi => by rw [hρ3_oth i (Fin.ne_of_val_ne (by omega)) (Fin.ne_of_val_ne (by omega)) (Fin.ne_of_val_ne (by omega))]; exact hz i hi)
      (by rw [hρ3_oth 0 (by decide) (by decide) (by decide)]; exact h0)
      (by simp [ρ3, ρ2, ρ1, setR_other, setR_same, h1]; omega)
      (by simp [ρ3, ρ2, ρ1, setR_other, setR_same, h2]; omega)
      (by simp [ρ3, ρ2, ρ1, setR_other, setR_same, h46])
      hDsm (by rw [show s + 1 + c = s + (c + 1) by omega]; exact hCm)
      (by rw [show s + 1 + c = s + (c + 1) by omega]; exact hNm)
      (fun j hj => hDn j (by omega)) (fun j hj => hCn j (by omega))
    have hloop := runs_whileNZ_nz (by omega : ρ 46 ≠ 0) hbody hih
    have hfin : setR (setR (setR ρ3 1 (ohCur + (s + 1 + c))) 2 (ohNext + (s + 1 + c))) 46 0 =
        setR (setR (setR ρ 1 (ohCur + (s + (c + 1)))) 2 (ohNext + (s + (c + 1)))) 46 0 := by
      funext i; by_cases h46i : i = 46
      · subst h46i; simp [setR_same]
      · by_cases h2i : i = 2
        · subst h2i; simp [setR_other, setR_same, show s + 1 + c = s + (c + 1) by omega]
        · by_cases h1i : i = 1
          · subst h1i; simp [setR_other, setR_same, show s + 1 + c = s + (c + 1) by omega]
          · simp [setR_other _ _ h46i, setR_other _ _ h2i, setR_other _ _ h1i, hρ3_oth i h1i h2i h46i]
    rw [hfin, ← enc_app] at hloop
    have hρ25 : ρ25 0 = doSplit ∧ ρ25 1 = ohCur + s ∧ ρ25 2 = ohNext + s := ⟨h0, h1, h2⟩
    rw [hρ25.1, hρ25.2.1, hρ25.2.2] at hloop
    refine runs_mono ?_ hloop
    rw [Nat.add_mul, Nat.one_mul]; omega

/-- Forward-only `rsOhUpdateG` emitter (`Stmt 49`, args `38..41`: `doSplit ohCur ohNext w`). -/
def emitRsOhStay49 : Stmt 49 :=
  .seq (addCopies 38 0 48 1)
  (.seq (addCopies 39 1 48 1)
  (.seq (addCopies 40 2 48 1)
  (.seq (liftStmtRS (by decide : 25 ≤ 49) (emitXOff 0 0))
  (.seq (addCopies 41 46 48 1)
  (.seq (.whileNZ 46 (.seq (liftStmtRS (by decide : 25 ≤ 49) (emitCCXOff 0 1 2 0 0 0)) (.seq (.inc 1) (.seq (.inc 2) (.dec 46)))))
  (.seq (liftStmtRS (by decide : 25 ≤ 49) (emitXOff 0 0))
  (.seq (zeroReg 0) (.seq (zeroReg 1) (zeroReg 2)))))))))

def emitRsOhInc49 : Stmt 49 :=
  .seq (addCopies 38 0 48 1)
  (.seq (addCopies 39 1 48 1)
  (.seq (addCopies 40 2 48 1)
  (.seq (.inc 2)
  (.seq (addCopies 41 46 48 1)
  (.seq (.dec 46)
  (.seq (.whileNZ 46 (.seq (liftStmtRS (by decide : 25 ≤ 49) (emitCCXOff 0 1 2 0 0 0)) (.seq (.inc 1) (.seq (.inc 2) (.dec 46)))))
  (.seq (zeroReg 0) (.seq (zeroReg 1) (zeroReg 2)))))))))

def emitRsOhUpdate49 : Stmt 49 :=
  .seq emitRsOhStay49 emitRsOhInc49

def rsOhUpdateCost (ww m : Nat) : Nat :=
  2 * (ww * (390 * m + 100)) + 500 * m + 300

private theorem emitRsOhStay49_spec {m : Nat} {w : List OutSym}
    (ρ : Regs 49) (pos : Nat) (hz : TopZero49_4 ρ)
    (hDsm : ρ 38 < m) (hCm : ρ 39 + ρ 41 ≤ m) (hNm : ρ 40 + ρ 41 ≤ m)
    (hDN : ρ 38 < ρ 40 ∨ ρ 40 + ρ 41 ≤ ρ 38)
    (hCN : ρ 39 + ρ 41 ≤ ρ 40 ∨ ρ 40 + ρ 41 ≤ ρ 39) :
    Runs w emitRsOhStay49 ρ pos ρ pos (ρ 41 * (390 * m + 100) + 420 * m + 180)
      (encodeQuantumGates (compile m ([AG.x (ρ 38)] ++ rsOhStayG (ρ 38) (ρ 39) (ρ 40) (ρ 41) ++ [AG.x (ρ 38)]))) := by
  have hz48 : ρ 48 = 0 := hz 48 (Or.inr (by decide))
  have s0 := addCopies_spec (w := w) (38 : Fin 50) 0 48 (by decide) (by decide) (by decide) 1 ρ pos hz48
  set ρ0 := setR ρ 0 (ρ 0 + 1 * ρ 38)
  have s1 := addCopies_spec (w := w) (39 : Fin 50) 1 48 (by decide) (by decide) (by decide) 1 ρ0 pos (by simp [ρ0, setR_other, hz48])
  set ρ1 := setR ρ0 1 (ρ0 1 + 1 * ρ0 39)
  have s2 := addCopies_spec (w := w) (40 : Fin 50) 2 48 (by decide) (by decide) (by decide) 1 ρ1 pos (by simp [ρ1, ρ0, setR_other, hz48])
  set ρ2 := setR ρ1 2 (ρ1 2 + 1 * ρ1 40)
  have hρ2_oth : ∀ i : Fin 50, 3 ≤ i.val → ρ2 i = ρ i := fun i hi => by
    dsimp only [ρ2, ρ1, ρ0]
    rw [setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 2 by omega)),
        setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 1 by omega)),
        setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 0 by omega))]
  have hρ2_0 : ρ2 0 = ρ 38 := by simp [ρ2, ρ1, ρ0, setR_other, setR_same, hz 0 (Or.inl (by decide))]
  have hρ2_1 : ρ2 1 = ρ 39 + 0 := by simp [ρ2, ρ1, ρ0, setR_other, setR_same, hz 1 (Or.inl (by decide))]
  have hρ2_2 : ρ2 2 = ρ 40 + 0 := by simp [ρ2, ρ1, ρ0, setR_other, setR_same, hz 2 (Or.inl (by decide))]
  have hz2_14 : ZeroFrom 14 (fun i : Fin 26 => ρ2 (liftRegRS (by decide : 25 ≤ 49) i)) := fun i hi => by
    change ρ2 ⟨i.val, by omega⟩ = 0; rw [hρ2_oth _ (by dsimp; omega)]; exact hz _ (Or.inl (by dsimp; omega))
  have s3' := emitXOff_spec (m := m) (w := w) 0 (by decide) 0 (fun i => ρ2 (liftRegRS (by decide : 25 ≤ 49) i)) pos hz2_14 (by change ρ2 0 + 0 < m; omega)
  change Runs w (emitXOff 0 0) _ pos _ pos (162 * m + 50) (encodeQuantumGates (compile m [AG.x (ρ2 0 + 0)])) at s3'
  rw [hρ2_0] at s3'; simp only [Nat.add_zero] at s3'
  have s3 := runs_liftStmtRS_preserve (by decide : 25 ≤ 49) s3'
  have s4 := addCopies_spec (w := w) (41 : Fin 50) 46 48 (by decide) (by decide) (by decide) 1 ρ2 pos (by rw [hρ2_oth 48 (by decide)]; exact hz48)
  set ρ3 := setR ρ2 46 (ρ2 46 + 1 * ρ2 41)
  have s5 := emitOhCcxLoop49 (m := m) (w := w) (ρ 38) (ρ 39) (ρ 40) (ρ 41) 0 ρ3 pos
    (fun i hi => by
      dsimp only [ρ3]; rw [setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 46 by omega)), hρ2_oth i (by omega)]
      exact hz i (by omega))
    (by simp [ρ3, setR_other, hρ2_0]) (by simp [ρ3, setR_other, hρ2_1]) (by simp [ρ3, setR_other, hρ2_2])
    (by simp [ρ3, setR_same, hρ2_oth 46 (by decide), hρ2_oth 41 (by decide), hz 46 (Or.inr (by decide))])
    hDsm (by omega) (by omega) (fun j hj => by omega) (fun j hj => by omega)
  set ρ4 := setR (setR (setR ρ3 1 (ρ 39 + (0 + ρ 41))) 2 (ρ 40 + (0 + ρ 41))) 46 0
  have hρ4_oth : ∀ i : Fin 50, 3 ≤ i.val → ρ4 i = ρ i := fun i hi => by
    by_cases h46 : i = 46
    · subst h46; simp [ρ4, setR_same, hz 46 (Or.inr (by decide))]
    · dsimp only [ρ4, ρ3]
      rw [setR_other _ _ h46, setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 2 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 1 by omega)), setR_other _ _ h46, hρ2_oth i hi]
  have hρ4_0 : ρ4 0 = ρ 38 := by simp [ρ4, ρ3, setR_other, hρ2_0]
  have hz4_14 : ZeroFrom 14 (fun i : Fin 26 => ρ4 (liftRegRS (by decide : 25 ≤ 49) i)) := fun i hi => by
    change ρ4 ⟨i.val, by omega⟩ = 0; rw [hρ4_oth _ (by dsimp; omega)]; exact hz _ (Or.inl (by dsimp; omega))
  have s6' := emitXOff_spec (m := m) (w := w) 0 (by decide) 0 (fun i => ρ4 (liftRegRS (by decide : 25 ≤ 49) i)) pos hz4_14 (by change ρ4 0 + 0 < m; omega)
  change Runs w (emitXOff 0 0) _ pos _ pos (162 * m + 50) (encodeQuantumGates (compile m [AG.x (ρ4 0 + 0)])) at s6'
  rw [hρ4_0] at s6'; simp only [Nat.add_zero] at s6'
  have s6 := runs_liftStmtRS_preserve (by decide : 25 ≤ 49) s6'
  have z0 := zeroReg_spec (w := w) (0 : Fin 50) (ρ 38) ρ4 pos hρ4_0
  set ρ5 := setR ρ4 0 0
  have z1 := zeroReg_spec (w := w) (1 : Fin 50) (ρ 39 + ρ 41) ρ5 pos (by simp [ρ5, ρ4, setR_other, setR_same])
  set ρ6 := setR ρ5 1 0
  have z2 := zeroReg_spec (w := w) (2 : Fin 50) (ρ 40 + ρ 41) ρ6 pos (by simp [ρ6, ρ5, ρ4, setR_other, setR_same])
  have hfin : setR ρ6 2 0 = ρ := by
    funext i; rcases i with ⟨v, hv⟩
    have : v = 0 ∨ v = 1 ∨ v = 2 ∨ 3 ≤ v := by omega
    rcases this with rfl | rfl | rfl | hge
    · change setR ρ6 2 0 0 = ρ 0; simp [ρ6, ρ5, setR_other, setR_same, hz 0 (Or.inl (by decide))]
    · change setR ρ6 2 0 1 = ρ 1; simp [ρ6, setR_other, setR_same, hz 1 (Or.inl (by decide))]
    · change setR ρ6 2 0 2 = ρ 2; simp [setR_same, hz 2 (Or.inl (by decide))]
    · dsimp only [ρ6, ρ5]
      rw [setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 2 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 1 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 0 by omega))]
      exact hρ4_oth ⟨v, hv⟩ hge
  rw [hfin] at z2
  have hAll := runs_seq s0 (runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6 (runs_seq z0 (runs_seq z1 z2))))))))
  simp only [List.nil_append, List.append_nil, ← enc_app, ohCcxSlice_eq_stay] at hAll
  have ha : ρ0 39 = ρ 39 := by simp [ρ0, setR_other]
  have hb : ρ1 40 = ρ 40 := by simp [ρ1, ρ0, setR_other]
  have hc : ρ2 41 = ρ 41 := hρ2_oth 41 (by decide)
  rw [ha, hb, hc] at hAll
  refine runs_mono ?_ hAll; omega

private theorem emitRsOhInc49_spec {m : Nat} {w : List OutSym}
    (ρ : Regs 49) (pos : Nat) (hz : TopZero49_4 ρ) (hw : 1 ≤ ρ 41)
    (hDsm : ρ 38 < m) (hCm : ρ 39 + ρ 41 ≤ m) (hNm : ρ 40 + ρ 41 ≤ m)
    (hDN : ρ 38 < ρ 40 ∨ ρ 40 + ρ 41 ≤ ρ 38)
    (hCN : ρ 39 + ρ 41 ≤ ρ 40 ∨ ρ 40 + ρ 41 ≤ ρ 39) :
    Runs w emitRsOhInc49 ρ pos ρ pos ((ρ 41 - 1) * (390 * m + 100) + 80 * m + 120)
      (encodeQuantumGates (compile m (rsOhIncG (ρ 38) (ρ 39) (ρ 40) (ρ 41 - 1)))) := by
  have hz48 : ρ 48 = 0 := hz 48 (Or.inr (by decide))
  have s0 := addCopies_spec (w := w) (38 : Fin 50) 0 48 (by decide) (by decide) (by decide) 1 ρ pos hz48
  set ρ0 := setR ρ 0 (ρ 0 + 1 * ρ 38)
  have s1 := addCopies_spec (w := w) (39 : Fin 50) 1 48 (by decide) (by decide) (by decide) 1 ρ0 pos (by simp [ρ0, setR_other, hz48])
  set ρ1 := setR ρ0 1 (ρ0 1 + 1 * ρ0 39)
  have s2 := addCopies_spec (w := w) (40 : Fin 50) 2 48 (by decide) (by decide) (by decide) 1 ρ1 pos (by simp [ρ1, ρ0, setR_other, hz48])
  set ρ2 := setR ρ1 2 (ρ1 2 + 1 * ρ1 40)
  have s3 := runs_inc (w := w) (2 : Fin 50) ρ2 pos
  set ρ3 := setR ρ2 2 (ρ2 2 + 1)
  have s4 := addCopies_spec (w := w) (41 : Fin 50) 46 48 (by decide) (by decide) (by decide) 1 ρ3 pos (by simp [ρ3, ρ2, ρ1, ρ0, setR_other, hz48])
  set ρ4 := setR ρ3 46 (ρ3 46 + 1 * ρ3 41)
  have s5 := runs_dec (w := w) (46 : Fin 50) ρ4 pos
  set ρ5 := setR ρ4 46 (ρ4 46 - 1)
  have hρ5_oth : ∀ i : Fin 50, 3 ≤ i.val → i ≠ 46 → ρ5 i = ρ i := fun i hi h46 => by
    dsimp only [ρ5, ρ4, ρ3, ρ2, ρ1, ρ0]
    rw [setR_other _ _ h46, setR_other _ _ h46,
        setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 2 by omega)),
        setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 2 by omega)),
        setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 1 by omega)),
        setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 0 by omega))]
  have s6 := emitOhCcxLoop49 (m := m) (w := w) (ρ 38) (ρ 39) (ρ 40 + 1) (ρ 41 - 1) 0 ρ5 pos
    (fun i hi => by rw [hρ5_oth i (by omega) (Fin.ne_of_val_ne (by omega))]; exact hz i (by omega))
    (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 0 (Or.inl (by decide))])
    (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 1 (Or.inl (by decide))])
    (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 2 (Or.inl (by decide))])
    (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 46 (Or.inr (by decide))])
    hDsm (by omega) (by omega) (fun j hj => by omega) (fun j hj => by omega)
  set ρ6 := setR (setR (setR ρ5 1 (ρ 39 + (0 + (ρ 41 - 1)))) 2 (ρ 40 + 1 + (0 + (ρ 41 - 1)))) 46 0
  have z0 := zeroReg_spec (w := w) (0 : Fin 50) (ρ 38) ρ6 pos
    (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 0 (Or.inl (by decide))])
  set ρ7 := setR ρ6 0 0
  have z1 := zeroReg_spec (w := w) (1 : Fin 50) (ρ 39 + (ρ 41 - 1)) ρ7 pos (by simp [ρ7, ρ6, setR_other, setR_same])
  set ρ8 := setR ρ7 1 0
  have z2 := zeroReg_spec (w := w) (2 : Fin 50) (ρ 40 + 1 + (ρ 41 - 1)) ρ8 pos (by simp [ρ8, ρ7, ρ6, setR_other, setR_same])
  have hfin : setR ρ8 2 0 = ρ := by
    funext i; rcases i with ⟨v, hv⟩
    have : v = 0 ∨ v = 1 ∨ v = 2 ∨ 3 ≤ v := by omega
    rcases this with rfl | rfl | rfl | hge
    · change setR ρ8 2 0 0 = ρ 0; simp [ρ8, ρ7, setR_other, setR_same, hz 0 (Or.inl (by decide))]
    · change setR ρ8 2 0 1 = ρ 1; simp [ρ8, setR_other, setR_same, hz 1 (Or.inl (by decide))]
    · change setR ρ8 2 0 2 = ρ 2; simp [setR_same, hz 2 (Or.inl (by decide))]
    · by_cases h46 : (⟨v, hv⟩ : Fin 50) = 46
      · rw [h46]; simp [ρ8, ρ7, ρ6, setR_other, setR_same, hz 46 (Or.inr (by decide))]
      · dsimp only [ρ8, ρ7, ρ6]
        rw [setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 2 by omega)),
            setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 1 by omega)),
            setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 0 by omega)),
            setR_other _ _ h46,
            setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 2 by omega)),
            setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 1 by omega))]
        exact hρ5_oth ⟨v, hv⟩ hge h46
  rw [hfin] at z2
  have hAll := runs_seq s0 (runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6 (runs_seq z0 (runs_seq z1 z2))))))))
  simp only [List.nil_append, List.append_nil, ohCcxSlice_eq_inc] at hAll
  have ha : ρ0 39 = ρ 39 := by simp [ρ0, setR_other]
  have hb : ρ1 40 = ρ 40 := by simp [ρ1, ρ0, setR_other]
  have hc : ρ3 41 = ρ 41 := by simp [ρ3, ρ2, ρ1, ρ0, setR_other]
  rw [ha, hb, hc] at hAll
  refine runs_mono ?_ hAll; omega

theorem emitRsOhUpdate49_spec {m : Nat} {w : List OutSym}
    (ρ : Regs 49) (pos : Nat) (hz : TopZero49_4 ρ) (hw : 1 ≤ ρ 41)
    (hDsm : ρ 38 < m) (hCm : ρ 39 + ρ 41 ≤ m) (hNm : ρ 40 + ρ 41 ≤ m)
    (hDN : ρ 38 < ρ 40 ∨ ρ 40 + ρ 41 ≤ ρ 38)
    (hCN : ρ 39 + ρ 41 ≤ ρ 40 ∨ ρ 40 + ρ 41 ≤ ρ 39) :
    Runs w emitRsOhUpdate49 ρ pos ρ pos (rsOhUpdateCost (ρ 41) m)
      (encodeQuantumGates (compile m (rsOhUpdateG (ρ 38) (ρ 39) (ρ 40) (ρ 41)))) := by
  have h1 := emitRsOhStay49_spec (m := m) (w := w) ρ pos hz hDsm hCm hNm hDN hCN
  have h2 := emitRsOhInc49_spec (m := m) (w := w) ρ pos hz hw hDsm hCm hNm hDN hCN
  have hAll := runs_seq h1 h2
  rw [← enc_app] at hAll
  have hOut : ([AG.x (ρ 38)] ++ rsOhStayG (ρ 38) (ρ 39) (ρ 40) (ρ 41) ++ [AG.x (ρ 38)]) ++
      rsOhIncG (ρ 38) (ρ 39) (ρ 40) (ρ 41 - 1) = rsOhUpdateG (ρ 38) (ρ 39) (ρ 40) (ρ 41) := by
    unfold rsOhUpdateG; simp only [List.append_assoc]
  rw [hOut] at hAll
  refine runs_mono ?_ hAll
  have hle : (ρ 41 - 1) * (390 * m + 100) ≤ ρ 41 * (390 * m + 100) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  unfold rsOhUpdateCost; omega

/-! ### 7b. `emitBfsStepDiv61` and `emitFinalCheck61` (`Stmt 61`) -/

/-- Entry/exit invariant for 11-argument `Stmt 61` emitters (args in `50..60`, scratch `61`). -/
def TopZero61_11 (ρ : Regs 61) : Prop :=
  ∀ i : Fin 62, (i.val < 50 ∨ 61 ≤ i.val) → ρ i = 0

/-- Entry/exit invariant for 9-argument `Stmt 61` emitters (args in `50..58`, scratch `59..61`). -/
def TopZero61_9 (ρ : Regs 61) : Prop :=
  ∀ i : Fin 62, (i.val < 50 ∨ 59 ≤ i.val) → ρ i = 0

private theorem mulAddLoop61 {w : List OutSym} (a b : Nat) :
    ∀ (k acc : Nat) (ρ : Regs 61) (pos : Nat),
      ρ 38 = acc → ρ 48 = b → ρ 49 = k → ρ 61 = 0 →
      Runs w (.whileNZ 49 (.seq (addCopies 48 38 61 1) (.dec 49)))
        ρ pos (setR (setR ρ 38 (acc + k * b)) 49 0) pos (k * (16 * b + 20) + 2) []
  | 0, acc, ρ, pos, h38, _, h49, _ => by
    have hz := runs_whileNZ_zero (w := w) (r := (49 : Fin 62))
      (body := .seq (addCopies 48 38 61 1) (.dec 49)) (p := pos) h49
    have hfin : setR (setR ρ 38 (acc + 0 * b)) 49 0 = ρ := by
      funext i; by_cases h49i : i = 49
      · subst h49i; simp [setR_same, h49]
      · by_cases h38i : i = 38
        · subst h38i; simp [setR_other, setR_same, h38]
        · simp [setR_other _ _ h49i, setR_other _ _ h38i]
    rw [hfin]; exact runs_mono (by simp) hz
  | k + 1, acc, ρ, pos, h38, h48, h49, h61 => by
    have s1 := addCopies_spec (w := w) (48 : Fin 62) 38 61 (by decide) (by decide) (by decide) 1 ρ pos h61
    set ρ1 := setR ρ 38 (ρ 38 + 1 * ρ 48)
    have s2 := runs_dec (w := w) (49 : Fin 62) ρ1 pos
    set ρ2 := setR ρ1 49 (ρ1 49 - 1)
    have hstep := runs_seq s1 s2
    simp only [List.nil_append] at hstep
    have hrec := mulAddLoop61 (w := w) a b k (acc + b) ρ2 pos
      (by simp [ρ2, ρ1, setR_other, setR_same, h38, h48])
      (by simp [ρ2, ρ1, setR_other, h48])
      (by simp [ρ2, ρ1, setR_other, setR_same, h49])
      (by simp [ρ2, ρ1, setR_other, h61])
    have hloop := runs_whileNZ_nz (show ρ 49 ≠ 0 by omega) hstep hrec
    simp only [List.nil_append] at hloop
    have hfin : setR (setR ρ2 38 (acc + b + k * b)) 49 0 = setR (setR ρ 38 (acc + (k + 1) * b)) 49 0 := by
      funext i; by_cases h49i : i = 49
      · subst h49i; simp [setR_same]
      · by_cases h38i : i = 38
        · subst h38i
          have hmul : acc + b + k * b = acc + (k + 1) * b := by rw [Nat.add_mul, Nat.one_mul]; omega
          simp [setR_other, setR_same, hmul]
        · simp [ρ2, ρ1, setR_other _ _ h49i, setR_other _ _ h38i]
    rw [hfin] at hloop
    refine runs_mono ?_ hloop
    rw [h48, Nat.add_mul, Nat.one_mul]; omega

/-- Helper for `divQuotCleanG (nodesBase + step * (w + 1)) dReg qReg w sub` in `Stmt 61`. -/
private def emitBfsDivQuot61 : Stmt 61 :=
  .seq (addCopies 50 38 61 1)
  (.seq (addCopies 59 48 61 1)
  (.seq (.inc 48)
  (.seq (addCopies 60 49 61 1)
  (.seq (.whileNZ 49 (.seq (addCopies 48 38 61 1) (.dec 49)))
  (.seq (zeroReg 48)
  (.seq (addCopies 51 39 61 1)
  (.seq (addCopies 52 40 61 1)
  (.seq (addCopies 59 41 61 1)
  (.seq (addCopies 58 42 61 1)
  (.seq (liftStmtRS (by decide : 49 ≤ 61) emitDivQuotClean49)
  (.seq (zeroReg 38) (.seq (zeroReg 39) (.seq (zeroReg 40) (.seq (zeroReg 41) (zeroReg 42)))))))))))))))

private theorem emitBfsDivQuot61_spec {m : Nat} {w : List OutSym}
    (ρ : Regs 61) (pos : Nat) (hz : TopZero61_11 ρ)
    (hMm : ρ 50 + ρ 60 * (ρ 59 + 1) + (ρ 59 + 1) ≤ m)
    (hDm : ρ 51 + (ρ 59 + 1) ≤ m) (hQm : ρ 52 + (ρ 59 + 1) ≤ m)
    (hSubm : ρ 58 + divQuotSize (ρ 59) ≤ m)
    (hMP : Out (ρ 50 + ρ 60 * (ρ 59 + 1)) (ρ 59 + 1) (ρ 58) (divQuotSize (ρ 59)))
    (hDP : Out (ρ 51) (ρ 59 + 1) (ρ 58) (divQuotSize (ρ 59)))
    (hQP : Out (ρ 52) (ρ 59 + 1) (ρ 58) (divQuotSize (ρ 59))) :
    Runs w emitBfsDivQuot61 ρ pos ρ pos
      (divQuotCost (ρ 59) m + ρ 60 * (16 * (ρ 59 + 1) + 20) + 140 * m + 160)
      (encodeQuantumGates (compile m (divQuotCleanG (ρ 50 + ρ 60 * (ρ 59 + 1)) (ρ 51) (ρ 52) (ρ 59) (ρ 58)))) := by
  have hz61 : ρ 61 = 0 := hz 61 (Or.inr (by decide))
  have s0 := addCopies_spec (w := w) (50 : Fin 62) 38 61 (by decide) (by decide) (by decide) 1 ρ pos hz61
  set ρ0 := setR ρ 38 (ρ 38 + 1 * ρ 50)
  have s1 := addCopies_spec (w := w) (59 : Fin 62) 48 61 (by decide) (by decide) (by decide) 1 ρ0 pos (by simp [ρ0, setR_other, hz61])
  set ρ1 := setR ρ0 48 (ρ0 48 + 1 * ρ0 59)
  have s2 := runs_inc (w := w) (48 : Fin 62) ρ1 pos
  set ρ2 := setR ρ1 48 (ρ1 48 + 1)
  have s3 := addCopies_spec (w := w) (60 : Fin 62) 49 61 (by decide) (by decide) (by decide) 1 ρ2 pos (by simp [ρ2, ρ1, ρ0, setR_other, hz61])
  set ρ3 := setR ρ2 49 (ρ2 49 + 1 * ρ2 60)
  have s4 := mulAddLoop61 (w := w) (ρ 50) (ρ 59 + 1) (ρ 60) (ρ 50) ρ3 pos
    (by simp [ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 38 (Or.inl (by decide))])
    (by simp [ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 48 (Or.inl (by decide))])
    (by simp [ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 49 (Or.inl (by decide))])
    (by simp [ρ3, ρ2, ρ1, ρ0, setR_other, hz61])
  set ρ4 := setR (setR ρ3 38 (ρ 50 + ρ 60 * (ρ 59 + 1))) 49 0
  have s5 := zeroReg_spec (w := w) (48 : Fin 62) (ρ 59 + 1) ρ4 pos
    (by simp [ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 48 (Or.inl (by decide))])
  set ρ5 := setR ρ4 48 0
  have hρ5_oth : ∀ i : Fin 62, i ≠ 38 → ρ5 i = ρ i := fun i hi => by
    by_cases h48 : i = 48
    · subst h48; simp [ρ5, setR_same, hz 48 (Or.inl (by decide))]
    · by_cases h49 : i = 49
      · subst h49; simp [ρ5, ρ4, setR_other, setR_same, hz 49 (Or.inl (by decide))]
      · simp [ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other _ _ h48, setR_other _ _ h49, setR_other _ _ hi]
  have s6 := addCopies_spec (w := w) (51 : Fin 62) 39 61 (by decide) (by decide) (by decide) 1 ρ5 pos (by rw [hρ5_oth 61 (by decide)]; exact hz61)
  set ρ6 := setR ρ5 39 (ρ5 39 + 1 * ρ5 51)
  have s7 := addCopies_spec (w := w) (52 : Fin 62) 40 61 (by decide) (by decide) (by decide) 1 ρ6 pos (by simp [ρ6, setR_other, hρ5_oth 61 (by decide), hz61])
  set ρ7 := setR ρ6 40 (ρ6 40 + 1 * ρ6 52)
  have s8 := addCopies_spec (w := w) (59 : Fin 62) 41 61 (by decide) (by decide) (by decide) 1 ρ7 pos (by simp [ρ7, ρ6, setR_other, hρ5_oth 61 (by decide), hz61])
  set ρ8 := setR ρ7 41 (ρ7 41 + 1 * ρ7 59)
  have s9 := addCopies_spec (w := w) (58 : Fin 62) 42 61 (by decide) (by decide) (by decide) 1 ρ8 pos (by simp [ρ8, ρ7, ρ6, setR_other, hρ5_oth 61 (by decide), hz61])
  set ρ9 := setR ρ8 42 (ρ8 42 + 1 * ρ8 58)
  have hρ9_38 : ρ9 38 = ρ 50 + ρ 60 * (ρ 59 + 1) := by simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, setR_other, setR_same]
  have hρ9_39 : ρ9 39 = ρ 51 := by simp [ρ9, ρ8, ρ7, ρ6, setR_other, setR_same, hρ5_oth 39 (by decide), hρ5_oth 51 (by decide), hz 39 (Or.inl (by decide))]
  have hρ9_40 : ρ9 40 = ρ 52 := by simp [ρ9, ρ8, ρ7, ρ6, setR_other, setR_same, hρ5_oth 40 (by decide), hρ5_oth 52 (by decide), hz 40 (Or.inl (by decide))]
  have hρ9_41 : ρ9 41 = ρ 59 := by simp [ρ9, ρ8, ρ7, ρ6, setR_other, setR_same, hρ5_oth 41 (by decide), hρ5_oth 59 (by decide), hz 41 (Or.inl (by decide))]
  have hρ9_42 : ρ9 42 = ρ 58 := by simp [ρ9, ρ8, ρ7, ρ6, setR_other, setR_same, hρ5_oth 42 (by decide), hρ5_oth 58 (by decide), hz 42 (Or.inl (by decide))]
  have hρ9_oth : ∀ i : Fin 62, (i.val < 38 ∨ 43 ≤ i.val) → ρ9 i = ρ i := fun i hi => by
    dsimp only [ρ9, ρ8, ρ7, ρ6]
    rw [setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 42 by omega)),
        setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 41 by omega)),
        setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 40 by omega)),
        setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 39 by omega))]
    exact hρ5_oth i (Fin.ne_of_val_ne (show i.val ≠ 38 by omega))
  have hz49 : TopZero49_5 (fun i : Fin 50 => ρ9 (liftRegRS (by decide : 49 ≤ 61) i)) := fun i hi => by
    change ρ9 ⟨i.val, by omega⟩ = 0; rw [hρ9_oth _ (by dsimp; omega)]; exact hz _ (Or.inl (by dsimp; omega))
  have s10' := emitDivQuotClean49_spec (m := m) (w := w) (fun i => ρ9 (liftRegRS (by decide : 49 ≤ 61) i)) pos hz49
    (by change ρ9 38 + (ρ9 41 + 1) ≤ m; rw [hρ9_38, hρ9_41]; exact hMm)
    (by change ρ9 39 + (ρ9 41 + 1) ≤ m; rw [hρ9_39, hρ9_41]; exact hDm)
    (by change ρ9 40 + (ρ9 41 + 1) ≤ m; rw [hρ9_40, hρ9_41]; exact hQm)
    (by change ρ9 42 + divQuotSize (ρ9 41) ≤ m; rw [hρ9_42, hρ9_41]; exact hSubm)
    (by change Out (ρ9 38) (ρ9 41 + 1) (ρ9 42) (divQuotSize (ρ9 41)); rw [hρ9_38, hρ9_41, hρ9_42]; exact hMP)
    (by change Out (ρ9 39) (ρ9 41 + 1) (ρ9 42) (divQuotSize (ρ9 41)); rw [hρ9_39, hρ9_41, hρ9_42]; exact hDP)
    (by change Out (ρ9 40) (ρ9 41 + 1) (ρ9 42) (divQuotSize (ρ9 41)); rw [hρ9_40, hρ9_41, hρ9_42]; exact hQP)
  change Runs w emitDivQuotClean49 _ pos _ pos (divQuotCost (ρ9 41) m)
    (encodeQuantumGates (compile m (divQuotCleanG (ρ9 38) (ρ9 39) (ρ9 40) (ρ9 41) (ρ9 42)))) at s10'
  rw [hρ9_38, hρ9_39, hρ9_40, hρ9_41, hρ9_42] at s10'
  have s10 := runs_liftStmtRS_preserve (by decide : 49 ≤ 61) s10'
  have z0 := zeroReg_spec (w := w) (38 : Fin 62) (ρ 50 + ρ 60 * (ρ 59 + 1)) ρ9 pos hρ9_38
  set σ0 := setR ρ9 38 0
  have z1 := zeroReg_spec (w := w) (39 : Fin 62) (ρ 51) σ0 pos (by simp [σ0, setR_other, hρ9_39])
  set σ1 := setR σ0 39 0
  have z2 := zeroReg_spec (w := w) (40 : Fin 62) (ρ 52) σ1 pos (by simp [σ1, σ0, setR_other, hρ9_40])
  set σ2 := setR σ1 40 0
  have z3 := zeroReg_spec (w := w) (41 : Fin 62) (ρ 59) σ2 pos (by simp [σ2, σ1, σ0, setR_other, hρ9_41])
  set σ3 := setR σ2 41 0
  have z4 := zeroReg_spec (w := w) (42 : Fin 62) (ρ 58) σ3 pos (by simp [σ3, σ2, σ1, σ0, setR_other, hρ9_42])
  have hfin : setR σ3 42 0 = ρ := by
    funext i; rcases i with ⟨v, hv⟩
    have : v = 38 ∨ v = 39 ∨ v = 40 ∨ v = 41 ∨ v = 42 ∨ (v < 38 ∨ 43 ≤ v) := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | hoth
    · change setR σ3 42 0 38 = ρ 38; simp [σ3, σ2, σ1, σ0, setR_other, setR_same, hz 38 (Or.inl (by decide))]
    · change setR σ3 42 0 39 = ρ 39; simp [σ3, σ2, σ1, setR_other, setR_same, hz 39 (Or.inl (by decide))]
    · change setR σ3 42 0 40 = ρ 40; simp [σ3, σ2, setR_other, setR_same, hz 40 (Or.inl (by decide))]
    · change setR σ3 42 0 41 = ρ 41; simp [σ3, setR_other, setR_same, hz 41 (Or.inl (by decide))]
    · change setR σ3 42 0 42 = ρ 42; simp [setR_same, hz 42 (Or.inl (by decide))]
    · dsimp only [σ3, σ2, σ1, σ0]
      rw [setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 42 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 41 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 40 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 39 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 38 by omega))]
      exact hρ9_oth ⟨v, hv⟩ hoth
  rw [hfin] at z4
  have hAll := runs_seq s0 (runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5
    (runs_seq s6 (runs_seq s7 (runs_seq s8 (runs_seq s9 (runs_seq s10 (runs_seq z0 (runs_seq z1 (runs_seq z2 (runs_seq z3 z4))))))))))))))
  simp only [List.nil_append, List.append_nil] at hAll
  have h60 : ρ 60 ≤ m := by
    have : ρ 60 * 1 ≤ ρ 60 * (ρ 59 + 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  have ha : ρ0 59 = ρ 59 := by simp [ρ0, setR_other]
  have hb : ρ2 60 = ρ 60 := by simp [ρ2, ρ1, ρ0, setR_other]
  have hc : ρ5 51 = ρ 51 := hρ5_oth 51 (by decide)
  have hd : ρ6 52 = ρ 52 := by simp [ρ6, setR_other, hρ5_oth 52 (by decide)]
  have he : ρ7 59 = ρ 59 := by simp [ρ7, ρ6, setR_other, hρ5_oth 59 (by decide)]
  have hf : ρ8 58 = ρ 58 := by simp [ρ8, ρ7, ρ6, setR_other, hρ5_oth 58 (by decide)]
  rw [ha, hb, hc, hd, he, hf] at hAll
  refine runs_mono ?_ hAll; omega

/-- Helper for `isZeroG dReg zBit (w + 1) sub` in `Stmt 61`. -/
private def emitBfsIsZero61 : Stmt 61 :=
  .seq (addCopies 51 0 61 1)
  (.seq (addCopies 53 1 61 1)
  (.seq (addCopies 59 2 61 1)
  (.seq (.inc 2)
  (.seq (addCopies 58 3 61 1)
  (.seq (liftStmtRS (by decide : 25 ≤ 61) (emitIsZeroAt 0 1 2 3))
  (.seq (zeroReg 0) (.seq (zeroReg 1) (.seq (zeroReg 2) (zeroReg 3)))))))))

private theorem emitBfsIsZero61_spec {m : Nat} {w : List OutSym}
    (ρ : Regs 61) (pos : Nat) (hz : TopZero61_11 ρ)
    (hDm : ρ 51 + (ρ 59 + 1) ≤ m) (hZm : ρ 53 < m) (hSubm : ρ 58 + (ρ 59 + 1) ≤ m)
    (hDS : ρ 51 + (ρ 59 + 1) ≤ ρ 58 ∨ ρ 58 + (ρ 59 + 1) ≤ ρ 51)
    (hZS : ρ 58 + ρ 59 ≠ ρ 53) :
    Runs w emitBfsIsZero61 ρ pos ρ pos
      ((ρ 59 + 1) * (768 * m + 120) + 1600 * m + 720)
      (encodeQuantumGates (compile m (isZeroG (ρ 51) (ρ 53) (ρ 59 + 1) (ρ 58)))) := by
  have hz61 : ρ 61 = 0 := hz 61 (Or.inr (by decide))
  have s0 := addCopies_spec (w := w) (51 : Fin 62) 0 61 (by decide) (by decide) (by decide) 1 ρ pos hz61
  set ρ0 := setR ρ 0 (ρ 0 + 1 * ρ 51)
  have s1 := addCopies_spec (w := w) (53 : Fin 62) 1 61 (by decide) (by decide) (by decide) 1 ρ0 pos (by simp [ρ0, setR_other, hz61])
  set ρ1 := setR ρ0 1 (ρ0 1 + 1 * ρ0 53)
  have s2 := addCopies_spec (w := w) (59 : Fin 62) 2 61 (by decide) (by decide) (by decide) 1 ρ1 pos (by simp [ρ1, ρ0, setR_other, hz61])
  set ρ2 := setR ρ1 2 (ρ1 2 + 1 * ρ1 59)
  have s3 := runs_inc (w := w) (2 : Fin 62) ρ2 pos
  set ρ3 := setR ρ2 2 (ρ2 2 + 1)
  have s4 := addCopies_spec (w := w) (58 : Fin 62) 3 61 (by decide) (by decide) (by decide) 1 ρ3 pos (by simp [ρ3, ρ2, ρ1, ρ0, setR_other, hz61])
  set ρ4 := setR ρ3 3 (ρ3 3 + 1 * ρ3 58)
  have h0 : ρ4 0 = ρ 51 := by simp [ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 0 (Or.inl (by decide))]
  have h1 : ρ4 1 = ρ 53 := by simp [ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 1 (Or.inl (by decide))]
  have h2 : ρ4 2 = ρ 59 + 1 := by simp [ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 2 (Or.inl (by decide))]
  have h3 : ρ4 3 = ρ 58 := by simp [ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 3 (Or.inl (by decide))]
  have hoth : ∀ i : Fin 62, 4 ≤ i.val → ρ4 i = ρ i := fun i hi => by
    dsimp only [ρ4, ρ3, ρ2, ρ1, ρ0]
    rw [setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 3 by omega)),
        setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 2 by omega)),
        setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 2 by omega)),
        setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 1 by omega)),
        setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 0 by omega))]
  have hz25 : ZeroFrom 14 (fun i : Fin 26 => ρ4 (liftRegRS (by decide : 25 ≤ 61) i)) := fun i hi => by
    change ρ4 ⟨i.val, by omega⟩ = 0; rw [hoth _ (by dsimp; omega)]; exact hz _ (Or.inl (by dsimp; omega))
  have s5' := emitIsZeroAt_spec (m := m) (w := w) 0 1 2 3 (by decide) (by decide) (by decide) (by decide)
    (fun i => ρ4 (liftRegRS (by decide : 25 ≤ 61) i)) pos hz25
    (by change 1 ≤ ρ4 2; rw [h2]; omega) (by change ρ4 0 + ρ4 2 ≤ m; rw [h0, h2]; exact hDm)
    (by change ρ4 3 + ρ4 2 ≤ m; rw [h3, h2]; exact hSubm) (by change ρ4 1 < m; rw [h1]; exact hZm)
    (by change ρ4 0 + ρ4 2 ≤ ρ4 3 ∨ ρ4 3 + ρ4 2 ≤ ρ4 0; rw [h0, h2, h3]; exact hDS)
    (by change ρ4 3 + (ρ4 2 - 1) ≠ ρ4 1; rw [h3, h2, h1]; simpa using hZS)
  change Runs w (emitIsZeroAt 0 1 2 3) _ pos _ pos (ρ4 2 * (768 * m + 120) + 1500 * m + 600)
    (encodeQuantumGates (compile m (isZeroG (ρ4 0) (ρ4 1) (ρ4 2) (ρ4 3)))) at s5'
  rw [h0, h1, h2, h3] at s5'
  have s5 := runs_liftStmtRS_preserve (by decide : 25 ≤ 61) s5'
  have z0 := zeroReg_spec (w := w) (0 : Fin 62) (ρ 51) ρ4 pos h0
  set σ0 := setR ρ4 0 0
  have z1 := zeroReg_spec (w := w) (1 : Fin 62) (ρ 53) σ0 pos (by simp [σ0, setR_other, h1])
  set σ1 := setR σ0 1 0
  have z2 := zeroReg_spec (w := w) (2 : Fin 62) (ρ 59 + 1) σ1 pos (by simp [σ1, σ0, setR_other, h2])
  set σ2 := setR σ1 2 0
  have z3 := zeroReg_spec (w := w) (3 : Fin 62) (ρ 58) σ2 pos (by simp [σ2, σ1, σ0, setR_other, h3])
  have hfin : setR σ2 3 0 = ρ := by
    funext i; rcases i with ⟨v, hv⟩
    have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ 4 ≤ v := by omega
    rcases this with rfl | rfl | rfl | rfl | hge
    · change setR σ2 3 0 0 = ρ 0; simp [σ2, σ1, σ0, setR_other, setR_same, hz 0 (Or.inl (by decide))]
    · change setR σ2 3 0 1 = ρ 1; simp [σ2, σ1, setR_other, setR_same, hz 1 (Or.inl (by decide))]
    · change setR σ2 3 0 2 = ρ 2; simp [σ2, setR_other, setR_same, hz 2 (Or.inl (by decide))]
    · change setR σ2 3 0 3 = ρ 3; simp [setR_same, hz 3 (Or.inl (by decide))]
    · dsimp only [σ2, σ1, σ0]
      rw [setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 3 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 2 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 1 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 0 by omega))]
      exact hoth ⟨v, hv⟩ hge
  rw [hfin] at z3
  have hAll := runs_seq s0 (runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq z0 (runs_seq z1 (runs_seq z2 z3))))))))
  simp only [List.nil_append, List.append_nil] at hAll
  have ha : ρ0 53 = ρ 53 := by simp [ρ0, setR_other]
  have hb : ρ1 59 = ρ 59 := by simp [ρ1, ρ0, setR_other]
  have hc : ρ3 58 = ρ 58 := by simp [ρ3, ρ2, ρ1, ρ0, setR_other]
  rw [ha, hb, hc] at hAll
  refine runs_mono ?_ hAll; omega

/-- Helper for the 5-gate middle block of `bfsStepDivG` in `Stmt 61`. -/
private def emitBfsMid61 : Stmt 61 :=
  .seq (addCopies 53 0 61 1)
  (.seq (addCopies 56 1 61 1)
  (.seq (addCopies 59 1 61 1)
  (.seq (.dec 1)
  (.seq (addCopies 55 2 61 1)
  (.seq (liftStmtRS (by decide : 25 ≤ 61)
    (.seq (emitXOff 0 0) (.seq (emitXOff 1 0) (.seq (emitCCXOff 0 1 2 0 0 0) (.seq (emitXOff 1 0) (emitXOff 0 0))))))
  (.seq (zeroReg 0) (.seq (zeroReg 1) (zeroReg 2))))))))

private theorem emitBfsMid61_spec {m : Nat} {w : List OutSym}
    (ρ : Regs 61) (pos : Nat) (hz : TopZero61_11 ρ) (hw : 1 ≤ ρ 59)
    (hZm : ρ 53 < m) (hOhm : ρ 56 + ρ 59 ≤ m) (hDsm : ρ 55 < m)
    (hZDs : ρ 53 ≠ ρ 55) (hOhDs : ρ 56 + (ρ 59 - 1) ≠ ρ 55) :
    Runs w emitBfsMid61 ρ pos ρ pos (1300 * m + 500)
      (encodeQuantumGates (compile m
        [AG.x (ρ 53), AG.x (ρ 56 + (ρ 59 - 1)), AG.ccx (ρ 53) (ρ 56 + (ρ 59 - 1)) (ρ 55),
         AG.x (ρ 56 + (ρ 59 - 1)), AG.x (ρ 53)])) := by
  have hz61 : ρ 61 = 0 := hz 61 (Or.inr (by decide))
  have s0 := addCopies_spec (w := w) (53 : Fin 62) 0 61 (by decide) (by decide) (by decide) 1 ρ pos hz61
  set ρ0 := setR ρ 0 (ρ 0 + 1 * ρ 53)
  have s1 := addCopies_spec (w := w) (56 : Fin 62) 1 61 (by decide) (by decide) (by decide) 1 ρ0 pos (by simp [ρ0, setR_other, hz61])
  set ρ1 := setR ρ0 1 (ρ0 1 + 1 * ρ0 56)
  have s2 := addCopies_spec (w := w) (59 : Fin 62) 1 61 (by decide) (by decide) (by decide) 1 ρ1 pos (by simp [ρ1, ρ0, setR_other, hz61])
  set ρ2 := setR ρ1 1 (ρ1 1 + 1 * ρ1 59)
  have s3 := runs_dec (w := w) (1 : Fin 62) ρ2 pos
  set ρ3 := setR ρ2 1 (ρ2 1 - 1)
  have s4 := addCopies_spec (w := w) (55 : Fin 62) 2 61 (by decide) (by decide) (by decide) 1 ρ3 pos (by simp [ρ3, ρ2, ρ1, ρ0, setR_other, hz61])
  set ρ4 := setR ρ3 2 (ρ3 2 + 1 * ρ3 55)
  have h0 : ρ4 0 = ρ 53 := by simp [ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 0 (Or.inl (by decide))]
  have h1 : ρ4 1 = ρ 56 + (ρ 59 - 1) := by
    have : ρ4 1 = ρ 56 + ρ 59 - 1 := by simp [ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 1 (Or.inl (by decide))]
    omega
  have h2 : ρ4 2 = ρ 55 := by simp [ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 2 (Or.inl (by decide))]
  have hoth : ∀ i : Fin 62, 3 ≤ i.val → ρ4 i = ρ i := fun i hi => by
    dsimp only [ρ4, ρ3, ρ2, ρ1, ρ0]
    rw [setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 2 by omega)),
        setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 1 by omega)),
        setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 1 by omega)),
        setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 1 by omega)),
        setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 0 by omega))]
  have hz25 : ZeroFrom 14 (fun i : Fin 26 => ρ4 (liftRegRS (by decide : 25 ≤ 61) i)) := fun i hi => by
    change ρ4 ⟨i.val, by omega⟩ = 0; rw [hoth _ (by dsimp; omega)]; exact hz _ (Or.inl (by dsimp; omega))
  let ρ25 : Regs 25 := fun i => ρ4 (liftRegRS (by decide : 25 ≤ 61) i)
  have gx0 := emitXOff_spec (m := m) (w := w) 0 (by decide) 0 ρ25 pos hz25 (by change ρ4 0 + 0 < m; omega)
  have gx1 := emitXOff_spec (m := m) (w := w) 1 (by decide) 0 ρ25 pos hz25 (by change ρ4 1 + 0 < m; omega)
  have gcc := emitCCXOff_spec (m := m) (w := w) 0 1 2 (by decide) (by decide) (by decide) 0 0 0 ρ25 pos hz25
    (by change ρ4 0 + 0 < m; omega) (by change ρ4 1 + 0 < m; omega) (by change ρ4 2 + 0 < m; omega)
    (by change ρ4 0 + 0 ≠ ρ4 2 + 0; omega) (by change ρ4 1 + 0 ≠ ρ4 2 + 0; omega)
  have gmid := runs_seq gx0 (runs_seq gx1 (runs_seq gcc (runs_seq gx1 gx0)))
  change Runs w _ ρ25 pos ρ25 pos _ _ at gmid
  have hρ25 : ρ25 0 = ρ 53 ∧ ρ25 1 = ρ 56 + (ρ 59 - 1) ∧ ρ25 2 = ρ 55 := ⟨h0, h1, h2⟩
  rw [hρ25.1, hρ25.2.1, hρ25.2.2] at gmid
  simp only [Nat.add_zero] at gmid
  rw [← enc_app, ← enc_app, ← enc_app, ← enc_app] at gmid
  have s5 := runs_liftStmtRS_preserve (by decide : 25 ≤ 61) gmid
  have z0 := zeroReg_spec (w := w) (0 : Fin 62) (ρ 53) ρ4 pos h0
  set σ0 := setR ρ4 0 0
  have z1 := zeroReg_spec (w := w) (1 : Fin 62) (ρ 56 + (ρ 59 - 1)) σ0 pos (by simp [σ0, setR_other, h1])
  set σ1 := setR σ0 1 0
  have z2 := zeroReg_spec (w := w) (2 : Fin 62) (ρ 55) σ1 pos (by simp [σ1, σ0, setR_other, h2])
  have hfin : setR σ1 2 0 = ρ := by
    funext i; rcases i with ⟨v, hv⟩
    have : v = 0 ∨ v = 1 ∨ v = 2 ∨ 3 ≤ v := by omega
    rcases this with rfl | rfl | rfl | hge
    · change setR σ1 2 0 0 = ρ 0; simp [σ1, σ0, setR_other, setR_same, hz 0 (Or.inl (by decide))]
    · change setR σ1 2 0 1 = ρ 1; simp [σ1, setR_other, setR_same, hz 1 (Or.inl (by decide))]
    · change setR σ1 2 0 2 = ρ 2; simp [setR_same, hz 2 (Or.inl (by decide))]
    · dsimp only [σ1, σ0]
      rw [setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 2 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 1 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 0 by omega))]
      exact hoth ⟨v, hv⟩ hge
  rw [hfin] at z2
  have hAll := runs_seq s0 (runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq z0 (runs_seq z1 z2)))))))
  simp only [List.nil_append, List.append_nil, List.cons_append] at hAll
  have ha : ρ0 56 = ρ 56 := by simp [ρ0, setR_other]
  have hb : ρ1 59 = ρ 59 := by simp [ρ1, ρ0, setR_other]
  have hc : ρ3 55 = ρ 55 := by simp [ρ3, ρ2, ρ1, ρ0, setR_other]
  rw [ha, hb, hc] at hAll
  refine runs_mono ?_ hAll; omega

/-- Helper for `rsWriteChildrenG nodesBase dReg qReg doSplit ohCur fireBit w (w - 1)` in `Stmt 61`. -/
private def loadBfsWc61 : Stmt 61 :=
  .seq (addCopies 50 38 61 1)
  (.seq (addCopies 51 39 61 1)
  (.seq (addCopies 52 40 61 1)
  (.seq (addCopies 55 41 61 1)
  (.seq (addCopies 56 42 61 1)
  (.seq (addCopies 54 43 61 1)
  (.seq (addCopies 59 44 61 1)
  (.seq (addCopies 59 45 61 1) (.dec 45))))))))

private def zeroBfsWc61 : Stmt 61 :=
  .seq (zeroReg 38) (.seq (zeroReg 39) (.seq (zeroReg 40) (.seq (zeroReg 41)
  (.seq (zeroReg 42) (.seq (zeroReg 43) (.seq (zeroReg 44) (zeroReg 45)))))))

private def bfsWcRegs61 (ρ : Regs 61) : Regs 61 :=
  fun i =>
    if i = 38 then ρ 50 else if i = 39 then ρ 51 else if i = 40 then ρ 52
    else if i = 41 then ρ 55 else if i = 42 then ρ 56 else if i = 43 then ρ 54
    else if i = 44 then ρ 59 else if i = 45 then ρ 59 - 1 else ρ i

private theorem loadBfsWc61_spec {m : Nat} {w : List OutSym}
    (ρ : Regs 61) (pos : Nat) (hz : TopZero61_11 ρ)
    (h50 : ρ 50 ≤ m) (h51 : ρ 51 ≤ m) (h52 : ρ 52 ≤ m)
    (h54 : ρ 54 ≤ m) (h55 : ρ 55 ≤ m) (h56 : ρ 56 ≤ m) (h59 : ρ 59 ≤ m) :
    Runs w loadBfsWc61 ρ pos (bfsWcRegs61 ρ) pos (140 * m + 120) [] := by
  have hz61 : ρ 61 = 0 := hz 61 (Or.inr (by decide))
  have s0 := addCopies_spec (w := w) (50 : Fin 62) 38 61 (by decide) (by decide) (by decide) 1 ρ pos hz61
  set ρ0 := setR ρ 38 (ρ 38 + 1 * ρ 50)
  have s1 := addCopies_spec (w := w) (51 : Fin 62) 39 61 (by decide) (by decide) (by decide) 1 ρ0 pos (by simp [ρ0, setR_other, hz61])
  set ρ1 := setR ρ0 39 (ρ0 39 + 1 * ρ0 51)
  have s2 := addCopies_spec (w := w) (52 : Fin 62) 40 61 (by decide) (by decide) (by decide) 1 ρ1 pos (by simp [ρ1, ρ0, setR_other, hz61])
  set ρ2 := setR ρ1 40 (ρ1 40 + 1 * ρ1 52)
  have s3 := addCopies_spec (w := w) (55 : Fin 62) 41 61 (by decide) (by decide) (by decide) 1 ρ2 pos (by simp [ρ2, ρ1, ρ0, setR_other, hz61])
  set ρ3 := setR ρ2 41 (ρ2 41 + 1 * ρ2 55)
  have s4 := addCopies_spec (w := w) (56 : Fin 62) 42 61 (by decide) (by decide) (by decide) 1 ρ3 pos (by simp [ρ3, ρ2, ρ1, ρ0, setR_other, hz61])
  set ρ4 := setR ρ3 42 (ρ3 42 + 1 * ρ3 56)
  have s5 := addCopies_spec (w := w) (54 : Fin 62) 43 61 (by decide) (by decide) (by decide) 1 ρ4 pos (by simp [ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz61])
  set ρ5 := setR ρ4 43 (ρ4 43 + 1 * ρ4 54)
  have s6 := addCopies_spec (w := w) (59 : Fin 62) 44 61 (by decide) (by decide) (by decide) 1 ρ5 pos (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz61])
  set ρ6 := setR ρ5 44 (ρ5 44 + 1 * ρ5 59)
  have s7 := addCopies_spec (w := w) (59 : Fin 62) 45 61 (by decide) (by decide) (by decide) 1 ρ6 pos (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz61])
  set ρ7 := setR ρ6 45 (ρ6 45 + 1 * ρ6 59)
  have s8 := runs_dec (w := w) (45 : Fin 62) ρ7 pos
  have hEq : setR ρ7 45 (ρ7 45 - 1) = bfsWcRegs61 ρ := by
    funext i; rcases i with ⟨v, hv⟩
    have : v = 38 ∨ v = 39 ∨ v = 40 ∨ v = 41 ∨ v = 42 ∨ v = 43 ∨ v = 44 ∨ v = 45 ∨ (v < 38 ∨ 46 ≤ v) := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hoth
    · change setR ρ7 45 _ 38 = bfsWcRegs61 ρ 38; simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, bfsWcRegs61, setR_other, setR_same, hz 38 (Or.inl (by decide))]
    · change setR ρ7 45 _ 39 = bfsWcRegs61 ρ 39; simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, bfsWcRegs61, setR_other, setR_same, hz 39 (Or.inl (by decide))]
    · change setR ρ7 45 _ 40 = bfsWcRegs61 ρ 40; simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, bfsWcRegs61, setR_other, setR_same, hz 40 (Or.inl (by decide))]
    · change setR ρ7 45 _ 41 = bfsWcRegs61 ρ 41; simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, bfsWcRegs61, setR_other, setR_same, hz 41 (Or.inl (by decide))]
    · change setR ρ7 45 _ 42 = bfsWcRegs61 ρ 42; simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, bfsWcRegs61, setR_other, setR_same, hz 42 (Or.inl (by decide))]
    · change setR ρ7 45 _ 43 = bfsWcRegs61 ρ 43; simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, bfsWcRegs61, setR_other, setR_same, hz 43 (Or.inl (by decide))]
    · change setR ρ7 45 _ 44 = bfsWcRegs61 ρ 44; simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, bfsWcRegs61, setR_other, setR_same, hz 44 (Or.inl (by decide))]
    · change setR ρ7 45 _ 45 = bfsWcRegs61 ρ 45; simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, bfsWcRegs61, setR_other, setR_same, hz 45 (Or.inl (by decide))]
    · dsimp only [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, bfsWcRegs61]
      have hn : ∀ k : Fin 62, 38 ≤ k.val ∧ k.val ≤ 45 → (⟨v, hv⟩ : Fin 62) ≠ k := fun k hk => Fin.ne_of_val_ne (by dsimp; omega)
      simp only [hn 38 (by decide), hn 39 (by decide), hn 40 (by decide), hn 41 (by decide),
                 hn 42 (by decide), hn 43 (by decide), hn 44 (by decide), hn 45 (by decide), ↓reduceIte]
      rw [setR_other _ _ (hn 45 (by decide)), setR_other _ _ (hn 45 (by decide)),
          setR_other _ _ (hn 44 (by decide)), setR_other _ _ (hn 43 (by decide)),
          setR_other _ _ (hn 42 (by decide)), setR_other _ _ (hn 41 (by decide)),
          setR_other _ _ (hn 40 (by decide)), setR_other _ _ (hn 39 (by decide)),
          setR_other _ _ (hn 38 (by decide))]
  rw [hEq] at s8
  have hAll := runs_seq s0 (runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6 (runs_seq s7 s8)))))))
  simp only [List.nil_append] at hAll
  have ha : ρ0 51 = ρ 51 := by simp [ρ0, setR_other]
  have hb : ρ1 52 = ρ 52 := by simp [ρ1, ρ0, setR_other]
  have hc : ρ2 55 = ρ 55 := by simp [ρ2, ρ1, ρ0, setR_other]
  have hd : ρ3 56 = ρ 56 := by simp [ρ3, ρ2, ρ1, ρ0, setR_other]
  have he : ρ4 54 = ρ 54 := by simp [ρ4, ρ3, ρ2, ρ1, ρ0, setR_other]
  have hf : ρ5 59 = ρ 59 := by simp [ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other]
  have hg : ρ6 59 = ρ 59 := by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other]
  rw [ha, hb, hc, hd, he, hf, hg] at hAll
  refine runs_mono ?_ hAll; omega

private theorem zeroBfsWc61_spec {m : Nat} {w : List OutSym}
    (ρ : Regs 61) (pos : Nat) (hz : TopZero61_11 ρ)
    (h50 : ρ 50 ≤ m) (h51 : ρ 51 ≤ m) (h52 : ρ 52 ≤ m)
    (h54 : ρ 54 ≤ m) (h55 : ρ 55 ≤ m) (h56 : ρ 56 ≤ m) (h59 : ρ 59 ≤ m) :
    Runs w zeroBfsWc61 (bfsWcRegs61 ρ) pos ρ pos (60 * m + 60) [] := by
  have z0 := zeroReg_spec (w := w) (38 : Fin 62) (ρ 50) (bfsWcRegs61 ρ) pos (by simp [bfsWcRegs61])
  set σ0 := setR (bfsWcRegs61 ρ) 38 0
  have z1 := zeroReg_spec (w := w) (39 : Fin 62) (ρ 51) σ0 pos (by simp [σ0, bfsWcRegs61, setR_other])
  set σ1 := setR σ0 39 0
  have z2 := zeroReg_spec (w := w) (40 : Fin 62) (ρ 52) σ1 pos (by simp [σ1, σ0, bfsWcRegs61, setR_other])
  set σ2 := setR σ1 40 0
  have z3 := zeroReg_spec (w := w) (41 : Fin 62) (ρ 55) σ2 pos (by simp [σ2, σ1, σ0, bfsWcRegs61, setR_other])
  set σ3 := setR σ2 41 0
  have z4 := zeroReg_spec (w := w) (42 : Fin 62) (ρ 56) σ3 pos (by simp [σ3, σ2, σ1, σ0, bfsWcRegs61, setR_other])
  set σ4 := setR σ3 42 0
  have z5 := zeroReg_spec (w := w) (43 : Fin 62) (ρ 54) σ4 pos (by simp [σ4, σ3, σ2, σ1, σ0, bfsWcRegs61, setR_other])
  set σ5 := setR σ4 43 0
  have z6 := zeroReg_spec (w := w) (44 : Fin 62) (ρ 59) σ5 pos (by simp [σ5, σ4, σ3, σ2, σ1, σ0, bfsWcRegs61, setR_other])
  set σ6 := setR σ5 44 0
  have z7 := zeroReg_spec (w := w) (45 : Fin 62) (ρ 59 - 1) σ6 pos (by simp [σ6, σ5, σ4, σ3, σ2, σ1, σ0, bfsWcRegs61, setR_other])
  have hfin : setR σ6 45 0 = ρ := by
    funext i; rcases i with ⟨v, hv⟩
    have : v = 38 ∨ v = 39 ∨ v = 40 ∨ v = 41 ∨ v = 42 ∨ v = 43 ∨ v = 44 ∨ v = 45 ∨ (v < 38 ∨ 46 ≤ v) := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hoth
    · change setR σ6 45 0 38 = ρ 38; simp [σ6, σ5, σ4, σ3, σ2, σ1, σ0, setR_other, setR_same, hz 38 (Or.inl (by decide))]
    · change setR σ6 45 0 39 = ρ 39; simp [σ6, σ5, σ4, σ3, σ2, σ1, setR_other, setR_same, hz 39 (Or.inl (by decide))]
    · change setR σ6 45 0 40 = ρ 40; simp [σ6, σ5, σ4, σ3, σ2, setR_other, setR_same, hz 40 (Or.inl (by decide))]
    · change setR σ6 45 0 41 = ρ 41; simp [σ6, σ5, σ4, σ3, setR_other, setR_same, hz 41 (Or.inl (by decide))]
    · change setR σ6 45 0 42 = ρ 42; simp [σ6, σ5, σ4, setR_other, setR_same, hz 42 (Or.inl (by decide))]
    · change setR σ6 45 0 43 = ρ 43; simp [σ6, σ5, setR_other, setR_same, hz 43 (Or.inl (by decide))]
    · change setR σ6 45 0 44 = ρ 44; simp [σ6, setR_other, setR_same, hz 44 (Or.inl (by decide))]
    · change setR σ6 45 0 45 = ρ 45; simp [setR_same, hz 45 (Or.inl (by decide))]
    · dsimp only [σ6, σ5, σ4, σ3, σ2, σ1, σ0]
      have hn : ∀ k : Fin 62, 38 ≤ k.val ∧ k.val ≤ 45 → (⟨v, hv⟩ : Fin 62) ≠ k := fun k hk => Fin.ne_of_val_ne (by dsimp; omega)
      rw [setR_other _ _ (hn 45 (by decide)), setR_other _ _ (hn 44 (by decide)),
          setR_other _ _ (hn 43 (by decide)), setR_other _ _ (hn 42 (by decide)),
          setR_other _ _ (hn 41 (by decide)), setR_other _ _ (hn 40 (by decide)),
          setR_other _ _ (hn 39 (by decide)), setR_other _ _ (hn 38 (by decide))]
      dsimp only [bfsWcRegs61]
      simp only [hn 38 (by decide), hn 39 (by decide), hn 40 (by decide), hn 41 (by decide),
                 hn 42 (by decide), hn 43 (by decide), hn 44 (by decide), hn 45 (by decide), ↓reduceIte]
  rw [hfin] at z7
  have hAll := runs_seq z0 (runs_seq z1 (runs_seq z2 (runs_seq z3 (runs_seq z4 (runs_seq z5 (runs_seq z6 z7))))))
  simp only [List.nil_append] at hAll
  refine runs_mono ?_ hAll; omega

private def emitBfsWriteChildren61 : Stmt 61 :=
  .seq loadBfsWc61 (.seq (liftStmtRS (by decide : 49 ≤ 61) emitRsWriteChildren49) zeroBfsWc61)

private theorem emitBfsWriteChildren61_spec {m : Nat} {w : List OutSym}
    (ρ : Regs 61) (pos : Nat) (hz : TopZero61_11 ρ) (hw : 1 ≤ ρ 59)
    (hNm : ρ 50 + (2 * ρ 59 - 1) * (ρ 59 + 1) ≤ m)
    (hDm : ρ 51 + (ρ 59 + 1) ≤ m) (hQm : ρ 52 + (ρ 59 + 1) ≤ m)
    (hDsm : ρ 55 < m) (hOhm : ρ 56 + ρ 59 ≤ m) (hFm : ρ 54 < m)
    (hNd : ρ 50 + (2 * ρ 59 - 1) * (ρ 59 + 1) ≤ ρ 51)
    (hNq : ρ 50 + (2 * ρ 59 - 1) * (ρ 59 + 1) ≤ ρ 52)
    (hNf : ρ 50 + (2 * ρ 59 - 1) * (ρ 59 + 1) ≤ ρ 54)
    (hDsf : ρ 55 ≠ ρ 54) (hOhf : ∀ j, j < ρ 59 - 1 → ρ 56 + j ≠ ρ 54) :
    Runs w emitBfsWriteChildren61 ρ pos ρ pos
      (rsWriteChildrenCost (ρ 59 - 1) (ρ 59) m + 200 * m + 240)
      (encodeQuantumGates (compile m
        (rsWriteChildrenG (ρ 50) (ρ 51) (ρ 52) (ρ 55) (ρ 56) (ρ 54) (ρ 59) (ρ 59 - 1)))) := by
  have h2m : 2 * (ρ 59 - 1) + 1 = 2 * ρ 59 - 1 := by omega
  have hL := loadBfsWc61_spec (m := m) (w := w) ρ pos hz
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hz49 : TopZero49_8 (fun i : Fin 50 => bfsWcRegs61 ρ (liftRegRS (by decide : 49 ≤ 61) i)) := fun i hi => by
    dsimp only [bfsWcRegs61, liftRegRS]
    have hn : ∀ k : Fin 62, 38 ≤ k.val ∧ k.val ≤ 45 → (⟨i.val, by omega⟩ : Fin 62) ≠ k := fun k hk => Fin.ne_of_val_ne (by dsimp; omega)
    simp only [hn 38 (by decide), hn 39 (by decide), hn 40 (by decide), hn 41 (by decide),
               hn 42 (by decide), hn 43 (by decide), hn 44 (by decide), hn 45 (by decide), ↓reduceIte]
    exact hz ⟨i.val, by omega⟩ (Or.inl (by dsimp; omega))
  have s9' := emitRsWriteChildren49_spec (m := m) (w := w) (fun i => bfsWcRegs61 ρ (liftRegRS (by decide : 49 ≤ 61) i)) pos hz49
    (by change bfsWcRegs61 ρ 38 + (2 * bfsWcRegs61 ρ 45 + 1) * (bfsWcRegs61 ρ 44 + 1) ≤ m; simpa [bfsWcRegs61, h2m] using hNm)
    (by change bfsWcRegs61 ρ 39 + (bfsWcRegs61 ρ 44 + 1) ≤ m; simpa [bfsWcRegs61] using hDm)
    (by change bfsWcRegs61 ρ 40 + (bfsWcRegs61 ρ 44 + 1) ≤ m; simpa [bfsWcRegs61] using hQm)
    (by change bfsWcRegs61 ρ 41 < m; simpa [bfsWcRegs61] using hDsm)
    (by change bfsWcRegs61 ρ 42 + bfsWcRegs61 ρ 45 ≤ m; simp [bfsWcRegs61]; omega)
    (by change bfsWcRegs61 ρ 43 < m; simpa [bfsWcRegs61] using hFm)
    (by change bfsWcRegs61 ρ 38 + (2 * bfsWcRegs61 ρ 45 + 1) * (bfsWcRegs61 ρ 44 + 1) ≤ bfsWcRegs61 ρ 39; simpa [bfsWcRegs61, h2m] using hNd)
    (by change bfsWcRegs61 ρ 38 + (2 * bfsWcRegs61 ρ 45 + 1) * (bfsWcRegs61 ρ 44 + 1) ≤ bfsWcRegs61 ρ 40; simpa [bfsWcRegs61, h2m] using hNq)
    (by change bfsWcRegs61 ρ 38 + (2 * bfsWcRegs61 ρ 45 + 1) * (bfsWcRegs61 ρ 44 + 1) ≤ bfsWcRegs61 ρ 43; simpa [bfsWcRegs61, h2m] using hNf)
    (by change bfsWcRegs61 ρ 41 ≠ bfsWcRegs61 ρ 43; simpa [bfsWcRegs61] using hDsf)
    (by intro j hj; change bfsWcRegs61 ρ 42 + j ≠ bfsWcRegs61 ρ 43; simp [bfsWcRegs61]; exact hOhf j (by change j < bfsWcRegs61 ρ 45 at hj; simpa [bfsWcRegs61] using hj))
  change Runs w emitRsWriteChildren49 _ pos _ pos (rsWriteChildrenCost (bfsWcRegs61 ρ 45) (bfsWcRegs61 ρ 44) m)
    (encodeQuantumGates (compile m (rsWriteChildrenG (bfsWcRegs61 ρ 38) (bfsWcRegs61 ρ 39) (bfsWcRegs61 ρ 40)
      (bfsWcRegs61 ρ 41) (bfsWcRegs61 ρ 42) (bfsWcRegs61 ρ 43) (bfsWcRegs61 ρ 44) (bfsWcRegs61 ρ 45)))) at s9'
  have s9 := runs_liftStmtRS_preserve (by decide : 49 ≤ 61) s9'
  simp [bfsWcRegs61] at s9
  have hZ := zeroBfsWc61_spec (m := m) (w := w) ρ pos hz
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hAll := runs_seq hL (runs_seq s9 hZ)
  simp only [List.nil_append, List.append_nil] at hAll
  refine runs_mono ?_ hAll; omega

/-- Helper for `rsOhUpdateG doSplit ohCur ohNext w` in `Stmt 61`. -/
private def emitBfsOhUpdate61 : Stmt 61 :=
  .seq (addCopies 55 38 61 1)
  (.seq (addCopies 56 39 61 1)
  (.seq (addCopies 57 40 61 1)
  (.seq (addCopies 59 41 61 1)
  (.seq (liftStmtRS (by decide : 49 ≤ 61) emitRsOhUpdate49)
  (.seq (zeroReg 38) (.seq (zeroReg 39) (.seq (zeroReg 40) (zeroReg 41))))))))

private theorem emitBfsOhUpdate61_spec {m : Nat} {w : List OutSym}
    (ρ : Regs 61) (pos : Nat) (hz : TopZero61_11 ρ) (hw : 1 ≤ ρ 59)
    (hDsm : ρ 55 < m) (hCm : ρ 56 + ρ 59 ≤ m) (hNm : ρ 57 + ρ 59 ≤ m)
    (hDN : ρ 55 < ρ 57 ∨ ρ 57 + ρ 59 ≤ ρ 55)
    (hCN : ρ 56 + ρ 59 ≤ ρ 57 ∨ ρ 57 + ρ 59 ≤ ρ 56) :
    Runs w emitBfsOhUpdate61 ρ pos ρ pos (rsOhUpdateCost (ρ 59) m + 100 * m + 120)
      (encodeQuantumGates (compile m (rsOhUpdateG (ρ 55) (ρ 56) (ρ 57) (ρ 59)))) := by
  have hz61 : ρ 61 = 0 := hz 61 (Or.inr (by decide))
  have s0 := addCopies_spec (w := w) (55 : Fin 62) 38 61 (by decide) (by decide) (by decide) 1 ρ pos hz61
  set ρ0 := setR ρ 38 (ρ 38 + 1 * ρ 55)
  have s1 := addCopies_spec (w := w) (56 : Fin 62) 39 61 (by decide) (by decide) (by decide) 1 ρ0 pos (by simp [ρ0, setR_other, hz61])
  set ρ1 := setR ρ0 39 (ρ0 39 + 1 * ρ0 56)
  have s2 := addCopies_spec (w := w) (57 : Fin 62) 40 61 (by decide) (by decide) (by decide) 1 ρ1 pos (by simp [ρ1, ρ0, setR_other, hz61])
  set ρ2 := setR ρ1 40 (ρ1 40 + 1 * ρ1 57)
  have s3 := addCopies_spec (w := w) (59 : Fin 62) 41 61 (by decide) (by decide) (by decide) 1 ρ2 pos (by simp [ρ2, ρ1, ρ0, setR_other, hz61])
  set ρ3 := setR ρ2 41 (ρ2 41 + 1 * ρ2 59)
  have h38 : ρ3 38 = ρ 55 := by simp [ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 38 (Or.inl (by decide))]
  have h39 : ρ3 39 = ρ 56 := by simp [ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 39 (Or.inl (by decide))]
  have h40 : ρ3 40 = ρ 57 := by simp [ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 40 (Or.inl (by decide))]
  have h41 : ρ3 41 = ρ 59 := by simp [ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 41 (Or.inl (by decide))]
  have hoth : ∀ i : Fin 62, (i.val < 38 ∨ 42 ≤ i.val) → ρ3 i = ρ i := fun i hi => by
    dsimp only [ρ3, ρ2, ρ1, ρ0]
    rw [setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 41 by omega)),
        setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 40 by omega)),
        setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 39 by omega)),
        setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 38 by omega))]
  have hz49 : TopZero49_4 (fun i : Fin 50 => ρ3 (liftRegRS (by decide : 49 ≤ 61) i)) := fun i hi => by
    change ρ3 ⟨i.val, by omega⟩ = 0; rw [hoth _ (by dsimp; omega)]; exact hz _ (Or.inl (by dsimp; omega))
  have s4' := emitRsOhUpdate49_spec (m := m) (w := w) (fun i => ρ3 (liftRegRS (by decide : 49 ≤ 61) i)) pos hz49
    (by change 1 ≤ ρ3 41; rw [h41]; exact hw)
    (by change ρ3 38 < m; rw [h38]; exact hDsm)
    (by change ρ3 39 + ρ3 41 ≤ m; rw [h39, h41]; exact hCm)
    (by change ρ3 40 + ρ3 41 ≤ m; rw [h40, h41]; exact hNm)
    (by change ρ3 38 < ρ3 40 ∨ ρ3 40 + ρ3 41 ≤ ρ3 38; rw [h38, h40, h41]; exact hDN)
    (by change ρ3 39 + ρ3 41 ≤ ρ3 40 ∨ ρ3 40 + ρ3 41 ≤ ρ3 39; rw [h39, h40, h41]; exact hCN)
  change Runs w emitRsOhUpdate49 _ pos _ pos (rsOhUpdateCost (ρ3 41) m)
    (encodeQuantumGates (compile m (rsOhUpdateG (ρ3 38) (ρ3 39) (ρ3 40) (ρ3 41)))) at s4'
  rw [h38, h39, h40, h41] at s4'
  have s4 := runs_liftStmtRS_preserve (by decide : 49 ≤ 61) s4'
  have z0 := zeroReg_spec (w := w) (38 : Fin 62) (ρ 55) ρ3 pos h38
  set σ0 := setR ρ3 38 0
  have z1 := zeroReg_spec (w := w) (39 : Fin 62) (ρ 56) σ0 pos (by simp [σ0, setR_other, h39])
  set σ1 := setR σ0 39 0
  have z2 := zeroReg_spec (w := w) (40 : Fin 62) (ρ 57) σ1 pos (by simp [σ1, σ0, setR_other, h40])
  set σ2 := setR σ1 40 0
  have z3 := zeroReg_spec (w := w) (41 : Fin 62) (ρ 59) σ2 pos (by simp [σ2, σ1, σ0, setR_other, h41])
  have hfin : setR σ2 41 0 = ρ := by
    funext i; rcases i with ⟨v, hv⟩
    have : v = 38 ∨ v = 39 ∨ v = 40 ∨ v = 41 ∨ (v < 38 ∨ 42 ≤ v) := by omega
    rcases this with rfl | rfl | rfl | rfl | hoth'
    · change setR σ2 41 0 38 = ρ 38; simp [σ2, σ1, σ0, setR_other, setR_same, hz 38 (Or.inl (by decide))]
    · change setR σ2 41 0 39 = ρ 39; simp [σ2, σ1, setR_other, setR_same, hz 39 (Or.inl (by decide))]
    · change setR σ2 41 0 40 = ρ 40; simp [σ2, setR_other, setR_same, hz 40 (Or.inl (by decide))]
    · change setR σ2 41 0 41 = ρ 41; simp [setR_same, hz 41 (Or.inl (by decide))]
    · dsimp only [σ2, σ1, σ0]
      rw [setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 41 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 40 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 39 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 38 by omega))]
      exact hoth ⟨v, hv⟩ hoth'
  rw [hfin] at z3
  have hAll := runs_seq s0 (runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq z0 (runs_seq z1 (runs_seq z2 z3)))))))
  simp only [List.nil_append, List.append_nil] at hAll
  have ha : ρ0 56 = ρ 56 := by simp [ρ0, setR_other]
  have hb : ρ1 57 = ρ 57 := by simp [ρ1, ρ0, setR_other]
  have hc : ρ2 59 = ρ 59 := by simp [ρ2, ρ1, ρ0, setR_other]
  rw [ha, hb, hc] at hAll
  refine runs_mono ?_ hAll; omega

/-- Forward-only `bfsStepDivG` emitter (`Stmt 61`, `TopZero61_11`, args `50..60`:
    `nodesBase dReg qReg zBit fireBit doSplit ohCur ohNext sub w step`). -/
def emitBfsStepDiv61 : Stmt 61 :=
  .seq emitBfsDivQuot61
  (.seq emitBfsIsZero61
  (.seq emitBfsMid61
  (.seq emitBfsIsZero61
  (.seq emitBfsWriteChildren61
  (.seq emitBfsOhUpdate61
        emitBfsDivQuot61)))))

def bfsStepDivCost (ww step m : Nat) : Nat :=
  2 * divQuotCost ww m + 2 * (step * (16 * (ww + 1) + 20)) +
    2 * ((ww + 1) * (768 * m + 120)) +
    rsWriteChildrenCost (ww - 1) ww m + rsOhUpdateCost ww m + 5200 * m + 2600

theorem emitBfsStepDiv61_spec {m : Nat} {w : List OutSym}
    (ρ : Regs 61) (pos : Nat) (hz : TopZero61_11 ρ)
    (hw : 1 ≤ ρ 59) (hstep : ρ 60 < 2 * ρ 59 - 1)
    (hNodesOh : ρ 50 + (2 * ρ 59 - 1) * (ρ 59 + 1) ≤ ρ 56)
    (hOhNext : ρ 56 + ρ 59 ≤ ρ 57)
    (hNextDo : ρ 57 + ρ 59 ≤ ρ 55)
    (hDoD : ρ 55 + 1 ≤ ρ 51)
    (hDQ : ρ 51 + (ρ 59 + 1) ≤ ρ 52)
    (hQZ : ρ 52 + (ρ 59 + 1) ≤ ρ 53)
    (hZF : ρ 53 + 1 ≤ ρ 54)
    (hFSub : ρ 54 + 1 ≤ ρ 58)
    (hSubm : ρ 58 + divQuotSize (ρ 59) ≤ m) :
    Runs w emitBfsStepDiv61 ρ pos ρ pos (bfsStepDivCost (ρ 59) (ρ 60) m)
      (encodeQuantumGates (compile m
        (bfsStepDivG (ρ 50) (ρ 51) (ρ 52) (ρ 53) (ρ 54) (ρ 55) (ρ 56) (ρ 57) (ρ 58) (ρ 59) (ρ 60)))) := by
  have hdqs : ρ 59 + 1 ≤ divQuotSize (ρ 59) := by unfold divQuotSize; omega
  have hstep_le : ρ 60 * (ρ 59 + 1) + (ρ 59 + 1) ≤ (2 * ρ 59 - 1) * (ρ 59 + 1) := by
    have : (ρ 60 + 1) * (ρ 59 + 1) ≤ (2 * ρ 59 - 1) * (ρ 59 + 1) := Nat.mul_le_mul_right _ (by omega)
    simpa [Nat.add_mul, Nat.one_mul] using this
  have s0 := emitBfsDivQuot61_spec (m := m) (w := w) ρ pos hz
    (by omega) (by omega) (by omega) hSubm (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
  have s1 := emitBfsIsZero61_spec (m := m) (w := w) ρ pos hz
    (by omega) (by omega) (by omega) (Or.inl (by omega)) (by omega)
  have s2 := emitBfsMid61_spec (m := m) (w := w) ρ pos hz hw
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have s4 := emitBfsWriteChildren61_spec (m := m) (w := w) ρ pos hz hw
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (fun j hj => by omega)
  have s5 := emitBfsOhUpdate61_spec (m := m) (w := w) ρ pos hz hw
    (by omega) (by omega) (by omega) (Or.inr (by omega)) (Or.inl (by omega))
  have hAll := runs_seq s0 (runs_seq s1 (runs_seq s2 (runs_seq s1 (runs_seq s4 (runs_seq s5 s0)))))
  rw [← enc_app, ← enc_app, ← enc_app, ← enc_app, ← enc_app, ← enc_app] at hAll
  have hOut :
      divQuotCleanG (ρ 50 + ρ 60 * (ρ 59 + 1)) (ρ 51) (ρ 52) (ρ 59) (ρ 58) ++
      (isZeroG (ρ 51) (ρ 53) (ρ 59 + 1) (ρ 58) ++
      ([AG.x (ρ 53), AG.x (ρ 56 + (ρ 59 - 1)), AG.ccx (ρ 53) (ρ 56 + (ρ 59 - 1)) (ρ 55),
        AG.x (ρ 56 + (ρ 59 - 1)), AG.x (ρ 53)] ++
      (isZeroG (ρ 51) (ρ 53) (ρ 59 + 1) (ρ 58) ++
      (rsWriteChildrenG (ρ 50) (ρ 51) (ρ 52) (ρ 55) (ρ 56) (ρ 54) (ρ 59) (ρ 59 - 1) ++
      (rsOhUpdateG (ρ 55) (ρ 56) (ρ 57) (ρ 59) ++
      divQuotCleanG (ρ 50 + ρ 60 * (ρ 59 + 1)) (ρ 51) (ρ 52) (ρ 59) (ρ 58)))))) =
      bfsStepDivG (ρ 50) (ρ 51) (ρ 52) (ρ 53) (ρ 54) (ρ 55) (ρ 56) (ρ 57) (ρ 58) (ρ 59) (ρ 60) := by
    unfold bfsStepDivG; simp only [List.append_assoc]
  rw [hOut] at hAll
  refine runs_mono ?_ hAll
  unfold bfsStepDivCost; omega

/-- Slice helper for `finalCheckLoopG`. -/
private def fcLoopSlice (Nb Kb nodesBase accBase sub w : Nat) : Nat → Nat → List AG
  | _, 0 => []
  | s, c + 1 =>
    divCheckG Nb Kb (nodesBase + s * (w + 1)) (accBase + s) w sub ++
      fcLoopSlice Nb Kb nodesBase accBase sub w (s + 1) c

private theorem fcLoopSlice_append (Nb Kb nodesBase accBase sub w : Nat) :
    ∀ s c, fcLoopSlice Nb Kb nodesBase accBase sub w s (c + 1) =
      fcLoopSlice Nb Kb nodesBase accBase sub w s c ++
        divCheckG Nb Kb (nodesBase + (s + c) * (w + 1)) (accBase + (s + c)) w sub
  | _, 0 => by simp [fcLoopSlice]
  | s, c + 1 => by
    unfold fcLoopSlice
    rw [fcLoopSlice_append Nb Kb nodesBase accBase sub w (s + 1) c]
    simp [Nat.add_comm, Nat.add_left_comm]

private theorem fcLoopSlice_eq_finalCheckLoopG (Nb Kb nodesBase accBase sub w : Nat) :
    ∀ c, fcLoopSlice Nb Kb nodesBase accBase sub w 0 c =
      finalCheckLoopG Nb Kb nodesBase accBase sub w c
  | 0 => rfl
  | c + 1 => by
    rw [fcLoopSlice_append, fcLoopSlice_eq_finalCheckLoopG Nb Kb nodesBase accBase sub w c]
    simp [finalCheckLoopG]

private def fcDivCheckCost (ww m : Nat) : Nat :=
  (ww + 1) * ((ww + 1) * (5760 * m + 990) + 21900 * m + 7760) + 23500 * m + 12000

private theorem emitFcLoop61 {m : Nat} {w : List OutSym}
    (Nb Kb nodesBase accBase sub ww : Nat) (hw : 1 ≤ ww) :
    ∀ (c s : Nat) (ρ : Regs 61) (pos : Nat),
      (∀ i : Fin 62, (7 ≤ i.val ∧ i.val < 50) ∨ i.val = 61 → ρ i = 0) →
      ρ 0 = Nb → ρ 1 = Kb → ρ 2 = nodesBase + s * (ww + 1) → ρ 3 = accBase + s →
      ρ 4 = ww → ρ 5 = ww + 1 → ρ 6 = sub → ρ 59 = c →
      Nb + (ww + 1) ≤ m → Kb + (ww + 1) ≤ m →
      nodesBase + (s + c) * (ww + 1) ≤ m → accBase + (s + c) ≤ m →
      sub + divCheckSize ww ≤ m →
      Out Nb (ww + 1) sub (divCheckSize ww) →
      Out Kb (ww + 1) sub (divCheckSize ww) →
      Out nodesBase ((s + c) * (ww + 1)) sub (divCheckSize ww) →
      (accBase + (s + c) ≤ sub ∨ sub + divCheckSize ww ≤ accBase) →
      Runs w
        (.whileNZ 59 (.seq (liftStmtRS (by decide : 37 ≤ 61) (emitDivCheckAt 0 1 2 3 4 5 6))
          (.seq (addCopies 5 2 61 1) (.seq (.inc 3) (.dec 59)))))
        ρ pos (setR (setR (setR ρ 2 (nodesBase + (s + c) * (ww + 1))) 3 (accBase + (s + c))) 59 0) pos
        (c * (fcDivCheckCost ww m + 16 * (ww + 1) + 24) + 2)
        (encodeQuantumGates (compile m (fcLoopSlice Nb Kb nodesBase accBase sub ww s c)))
  | 0, s, ρ, pos, _, _, _, h2, h3, _, _, _, h59, _, _, _, _, _, _, _, _, _ => by
    have hz := runs_whileNZ_zero (w := w) (r := (59 : Fin 62))
      (body := .seq (liftStmtRS (by decide : 37 ≤ 61) (emitDivCheckAt 0 1 2 3 4 5 6))
        (.seq (addCopies 5 2 61 1) (.seq (.inc 3) (.dec 59)))) (p := pos) h59
    have hfin : setR (setR (setR ρ 2 (nodesBase + (s + 0) * (ww + 1))) 3 (accBase + (s + 0))) 59 0 = ρ := by
      funext i; by_cases h59i : i = 59
      · subst h59i; simp [setR_same, h59]
      · by_cases h3i : i = 3
        · subst h3i; simp [setR_other, setR_same, h3]
        · by_cases h2i : i = 2
          · subst h2i; simp [setR_other, setR_same, h2]
          · simp [setR_other _ _ h59i, setR_other _ _ h3i, setR_other _ _ h2i]
    rw [hfin]; simpa [fcLoopSlice, enc_nil] using hz
  | c + 1, s, ρ, pos, hz, h0, h1, h2, h3, h4, h5, h6, h59, hNm, hKm, hNdm, hAccm, hSubm, hN, hK, hNd, hAcc => by
    have hs_le : (s + 1) * (ww + 1) ≤ (s + (c + 1)) * (ww + 1) := Nat.mul_le_mul_right _ (by omega)
    have hsmul : (s + 1) * (ww + 1) = s * (ww + 1) + (ww + 1) := by rw [Nat.add_mul, Nat.one_mul]
    have hz37 : ZeroFrom 12 (fun i : Fin 38 => ρ (liftRegRS (by decide : 37 ≤ 61) i)) := fun i hi =>
      hz ⟨i.val, by omega⟩ (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩)
    have s0' := emitDivCheckAt_spec (m := m) (w := w) 0 1 2 3 4 5 6
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun i => ρ (liftRegRS (by decide : 37 ≤ 61) i)) pos hz37
      (by change ρ 5 = ρ 4 + 1; omega) (by change 1 ≤ ρ 4; omega)
      (by change ρ 0 + (ρ 4 + 1) ≤ m; omega) (by change ρ 1 + (ρ 4 + 1) ≤ m; omega)
      (by change ρ 2 + (ρ 4 + 1) ≤ m; omega) (by change ρ 6 + divCheckSize (ρ 4) ≤ m; rw [h6, h4]; exact hSubm)
      (by change ρ 3 < m; omega)
      (by unfold Out; change ρ 0 + (ρ 4 + 1) ≤ ρ 6 ∨ ρ 6 + divCheckSize (ρ 4) ≤ ρ 0; rw [h0, h4, h6]; exact hN)
      (by unfold Out; change ρ 1 + (ρ 4 + 1) ≤ ρ 6 ∨ ρ 6 + divCheckSize (ρ 4) ≤ ρ 1; rw [h1, h4, h6]; exact hK)
      (by unfold Out at hNd ⊢; change ρ 2 + (ρ 4 + 1) ≤ ρ 6 ∨ ρ 6 + divCheckSize (ρ 4) ≤ ρ 2
          rw [h2, h4, h6]; rcases hNd with h | h <;> first | exact Or.inl (by omega) | exact Or.inr (by omega))
      (by change ρ 3 < ρ 6 ∨ ρ 6 + divCheckSize (ρ 4) ≤ ρ 3; rw [h3, h4, h6]; rcases hAcc with h | h <;> omega)
    change Runs w (emitDivCheckAt 0 1 2 3 4 5 6) _ pos _ pos (fcDivCheckCost (ρ 4) m)
      (encodeQuantumGates (compile m (divCheckG (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 6)))) at s0'
    rw [h0, h1, h2, h3, h4, h6] at s0'
    have s0 := runs_liftStmtRS_preserve (by decide : 37 ≤ 61) s0'
    have s1 := addCopies_spec (w := w) (5 : Fin 62) 2 61 (by decide) (by decide) (by decide) 1 ρ pos (hz 61 (Or.inr rfl))
    set ρ1 := setR ρ 2 (ρ 2 + 1 * ρ 5)
    have s2 := runs_inc (w := w) (3 : Fin 62) ρ1 pos
    set ρ2 := setR ρ1 3 (ρ1 3 + 1)
    have s3 := runs_dec (w := w) (59 : Fin 62) ρ2 pos
    set ρ3 := setR ρ2 59 (ρ2 59 - 1)
    have hbody := runs_seq s0 (runs_seq s1 (runs_seq s2 s3))
    simp only [List.append_nil] at hbody
    have hρ3_oth : ∀ i : Fin 62, i ≠ 2 → i ≠ 3 → i ≠ 59 → ρ3 i = ρ i := fun i h2i h3i h59i => by
      simp [ρ3, ρ2, ρ1, setR_other _ _ h59i, setR_other _ _ h3i, setR_other _ _ h2i]
    have hrec := emitFcLoop61 (m := m) (w := w) Nb Kb nodesBase accBase sub ww hw c (s + 1) ρ3 pos
      (fun i hi => by rw [hρ3_oth i (by rcases hi with ⟨h, _⟩ | h <;> exact Fin.ne_of_val_ne (show i.val ≠ 2 by omega))
        (by rcases hi with ⟨h, _⟩ | h <;> exact Fin.ne_of_val_ne (show i.val ≠ 3 by omega))
        (by rcases hi with ⟨_, h⟩ | h <;> exact Fin.ne_of_val_ne (show i.val ≠ 59 by omega))]; exact hz i hi)
      (by rw [hρ3_oth 0 (by decide) (by decide) (by decide)]; exact h0)
      (by rw [hρ3_oth 1 (by decide) (by decide) (by decide)]; exact h1)
      (by simp [ρ3, ρ2, ρ1, setR_other, setR_same, h2, h5, hsmul, Nat.add_assoc])
      (by simp [ρ3, ρ2, ρ1, setR_other, setR_same, h3, Nat.add_assoc])
      (by rw [hρ3_oth 4 (by decide) (by decide) (by decide)]; exact h4)
      (by rw [hρ3_oth 5 (by decide) (by decide) (by decide)]; exact h5)
      (by rw [hρ3_oth 6 (by decide) (by decide) (by decide)]; exact h6)
      (by simp [ρ3, ρ2, ρ1, setR_other, setR_same, h59])
      hNm hKm (by simpa [show s + 1 + c = s + (c + 1) by omega] using hNdm)
      (by simpa [show s + 1 + c = s + (c + 1) by omega] using hAccm)
      hSubm hN hK
      (by simpa [show s + 1 + c = s + (c + 1) by omega] using hNd)
      (by simpa [show s + 1 + c = s + (c + 1) by omega] using hAcc)
    have hloop := runs_whileNZ_nz (show ρ 59 ≠ 0 by omega) hbody hrec
    have hfin : setR (setR (setR ρ3 2 (nodesBase + (s + 1 + c) * (ww + 1))) 3 (accBase + (s + 1 + c))) 59 0 =
        setR (setR (setR ρ 2 (nodesBase + (s + (c + 1)) * (ww + 1))) 3 (accBase + (s + (c + 1)))) 59 0 := by
      funext i; by_cases h59i : i = 59
      · subst h59i; simp [setR_same]
      · by_cases h3i : i = 3
        · subst h3i; simp [setR_other, setR_same, show s + 1 + c = s + (c + 1) by omega]
        · by_cases h2i : i = 2
          · subst h2i; simp [setR_other, setR_same, show s + 1 + c = s + (c + 1) by omega]
          · simp [setR_other _ _ h59i, setR_other _ _ h3i, setR_other _ _ h2i, hρ3_oth i h2i h3i h59i]
    rw [hfin, ← enc_app] at hloop
    refine runs_mono ?_ hloop
    rw [h5, Nat.add_mul, Nat.one_mul]; omega

/-- Loop part of `emitFinalCheck61`. -/
private def loadFcLoop61 : Stmt 61 :=
  .seq (addCopies 50 0 61 1)
  (.seq (addCopies 51 1 61 1)
  (.seq (addCopies 53 2 61 1)
  (.seq (addCopies 54 3 61 1)
  (.seq (addCopies 58 4 61 1)
  (.seq (addCopies 58 5 61 1)
  (.seq (.inc 5)
  (.seq (addCopies 57 6 61 1)
  (.seq (addCopies 58 59 61 2) (.dec 59)))))))))

private def zeroFcLoop61 : Stmt 61 :=
  .seq (zeroReg 0) (.seq (zeroReg 1) (.seq (zeroReg 2) (.seq (zeroReg 3)
  (.seq (zeroReg 4) (.seq (zeroReg 5) (zeroReg 6))))))

private def fcLoopRegs61 (ρ : Regs 61) : Regs 61 :=
  fun i =>
    if i = 0 then ρ 50 else if i = 1 then ρ 51 else if i = 2 then ρ 53
    else if i = 3 then ρ 54 else if i = 4 then ρ 58 else if i = 5 then ρ 58 + 1
    else if i = 6 then ρ 57 else if i = 59 then 2 * ρ 58 - 1 else ρ i

private theorem loadFcLoop61_spec {m : Nat} {w : List OutSym}
    (ρ : Regs 61) (pos : Nat) (hz : TopZero61_9 ρ)
    (h50 : ρ 50 ≤ m) (h51 : ρ 51 ≤ m) (h53 : ρ 53 ≤ m)
    (h54 : ρ 54 ≤ m) (h57 : ρ 57 ≤ m) (h58 : ρ 58 ≤ m) :
    Runs w loadFcLoop61 ρ pos (fcLoopRegs61 ρ) pos (160 * m + 140) [] := by
  have hz61 : ρ 61 = 0 := hz 61 (Or.inr (by decide))
  have s0 := addCopies_spec (w := w) (50 : Fin 62) 0 61 (by decide) (by decide) (by decide) 1 ρ pos hz61
  set ρ0 := setR ρ 0 (ρ 0 + 1 * ρ 50)
  have s1 := addCopies_spec (w := w) (51 : Fin 62) 1 61 (by decide) (by decide) (by decide) 1 ρ0 pos (by simp [ρ0, setR_other, hz61])
  set ρ1 := setR ρ0 1 (ρ0 1 + 1 * ρ0 51)
  have s2 := addCopies_spec (w := w) (53 : Fin 62) 2 61 (by decide) (by decide) (by decide) 1 ρ1 pos (by simp [ρ1, ρ0, setR_other, hz61])
  set ρ2 := setR ρ1 2 (ρ1 2 + 1 * ρ1 53)
  have s3 := addCopies_spec (w := w) (54 : Fin 62) 3 61 (by decide) (by decide) (by decide) 1 ρ2 pos (by simp [ρ2, ρ1, ρ0, setR_other, hz61])
  set ρ3 := setR ρ2 3 (ρ2 3 + 1 * ρ2 54)
  have s4 := addCopies_spec (w := w) (58 : Fin 62) 4 61 (by decide) (by decide) (by decide) 1 ρ3 pos (by simp [ρ3, ρ2, ρ1, ρ0, setR_other, hz61])
  set ρ4 := setR ρ3 4 (ρ3 4 + 1 * ρ3 58)
  have s5 := addCopies_spec (w := w) (58 : Fin 62) 5 61 (by decide) (by decide) (by decide) 1 ρ4 pos (by simp [ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz61])
  set ρ5 := setR ρ4 5 (ρ4 5 + 1 * ρ4 58)
  have s6 := runs_inc (w := w) (5 : Fin 62) ρ5 pos
  set ρ6 := setR ρ5 5 (ρ5 5 + 1)
  have s7 := addCopies_spec (w := w) (57 : Fin 62) 6 61 (by decide) (by decide) (by decide) 1 ρ6 pos (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz61])
  set ρ7 := setR ρ6 6 (ρ6 6 + 1 * ρ6 57)
  have s8 := addCopies_spec (w := w) (58 : Fin 62) 59 61 (by decide) (by decide) (by decide) 2 ρ7 pos (by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz61])
  set ρ8 := setR ρ7 59 (ρ7 59 + 2 * ρ7 58)
  have s9 := runs_dec (w := w) (59 : Fin 62) ρ8 pos
  have hEq : setR ρ8 59 (ρ8 59 - 1) = fcLoopRegs61 ρ := by
    funext i; rcases i with ⟨v, hv⟩
    have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 59 ∨ (7 ≤ v ∧ v ≠ 59) := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hoth
    · change setR ρ8 59 _ 0 = fcLoopRegs61 ρ 0; simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, fcLoopRegs61, setR_other, setR_same, hz 0 (Or.inl (by decide))]
    · change setR ρ8 59 _ 1 = fcLoopRegs61 ρ 1; simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, fcLoopRegs61, setR_other, setR_same, hz 1 (Or.inl (by decide))]
    · change setR ρ8 59 _ 2 = fcLoopRegs61 ρ 2; simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, fcLoopRegs61, setR_other, setR_same, hz 2 (Or.inl (by decide))]
    · change setR ρ8 59 _ 3 = fcLoopRegs61 ρ 3; simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, fcLoopRegs61, setR_other, setR_same, hz 3 (Or.inl (by decide))]
    · change setR ρ8 59 _ 4 = fcLoopRegs61 ρ 4; simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, fcLoopRegs61, setR_other, setR_same, hz 4 (Or.inl (by decide))]
    · change setR ρ8 59 _ 5 = fcLoopRegs61 ρ 5; simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, fcLoopRegs61, setR_other, setR_same, hz 5 (Or.inl (by decide))]
    · change setR ρ8 59 _ 6 = fcLoopRegs61 ρ 6; simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, fcLoopRegs61, setR_other, setR_same, hz 6 (Or.inl (by decide))]
    · change setR ρ8 59 _ 59 = fcLoopRegs61 ρ 59; simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, fcLoopRegs61, setR_other, setR_same, hz 59 (Or.inr (by decide))]
    · dsimp only [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, fcLoopRegs61]
      have hn : ∀ k : Fin 62, k.val < 7 → (⟨v, hv⟩ : Fin 62) ≠ k := fun k hk => Fin.ne_of_val_ne (by dsimp; omega)
      have hn59 : (⟨v, hv⟩ : Fin 62) ≠ 59 := Fin.ne_of_val_ne (by dsimp; omega)
      simp only [hn 0 (by decide), hn 1 (by decide), hn 2 (by decide), hn 3 (by decide),
                 hn 4 (by decide), hn 5 (by decide), hn 6 (by decide), hn59, ↓reduceIte]
      rw [setR_other _ _ hn59, setR_other _ _ hn59, setR_other _ _ (hn 6 (by decide)),
          setR_other _ _ (hn 5 (by decide)), setR_other _ _ (hn 5 (by decide)),
          setR_other _ _ (hn 4 (by decide)), setR_other _ _ (hn 3 (by decide)),
          setR_other _ _ (hn 2 (by decide)), setR_other _ _ (hn 1 (by decide)),
          setR_other _ _ (hn 0 (by decide))]
  rw [hEq] at s9
  have hAll := runs_seq s0 (runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6 (runs_seq s7 (runs_seq s8 s9))))))))
  simp only [List.nil_append] at hAll
  have ha : ρ0 51 = ρ 51 := by simp [ρ0, setR_other]
  have hb : ρ1 53 = ρ 53 := by simp [ρ1, ρ0, setR_other]
  have hc : ρ2 54 = ρ 54 := by simp [ρ2, ρ1, ρ0, setR_other]
  have hd : ρ3 58 = ρ 58 := by simp [ρ3, ρ2, ρ1, ρ0, setR_other]
  have he : ρ4 58 = ρ 58 := by simp [ρ4, ρ3, ρ2, ρ1, ρ0, setR_other]
  have hf : ρ6 57 = ρ 57 := by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other]
  have hg : ρ7 58 = ρ 58 := by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other]
  rw [ha, hb, hc, hd, he, hf, hg] at hAll
  refine runs_mono ?_ hAll; omega

private theorem zeroFcLoop61_spec {m : Nat} {w : List OutSym}
    (ρ : Regs 61) (pos : Nat) (hz : TopZero61_9 ρ)
    (h50 : ρ 50 ≤ m) (h51 : ρ 51 ≤ m)
    (hNdm : ρ 53 + (2 * ρ 58 - 1) * (ρ 58 + 1) ≤ m)
    (hAccm : ρ 54 + (2 * ρ 58 - 1) ≤ m)
    (h57 : ρ 57 ≤ m) (h58 : ρ 58 + 1 ≤ m) :
    Runs w zeroFcLoop61
      (setR (setR (setR (fcLoopRegs61 ρ) 2 (ρ 53 + (0 + (2 * ρ 58 - 1)) * (ρ 58 + 1))) 3 (ρ 54 + (0 + (2 * ρ 58 - 1)))) 59 0)
      pos ρ pos (60 * m + 60) [] := by
  set ρ10 := setR (setR (setR (fcLoopRegs61 ρ) 2 (ρ 53 + (0 + (2 * ρ 58 - 1)) * (ρ 58 + 1))) 3 (ρ 54 + (0 + (2 * ρ 58 - 1)))) 59 0
  have z0 := zeroReg_spec (w := w) (0 : Fin 62) (ρ 50) ρ10 pos (by simp [ρ10, fcLoopRegs61, setR_other])
  set σ0 := setR ρ10 0 0
  have z1 := zeroReg_spec (w := w) (1 : Fin 62) (ρ 51) σ0 pos (by simp [σ0, ρ10, fcLoopRegs61, setR_other])
  set σ1 := setR σ0 1 0
  have z2 := zeroReg_spec (w := w) (2 : Fin 62) (ρ 53 + (2 * ρ 58 - 1) * (ρ 58 + 1)) σ1 pos (by simp [σ1, σ0, ρ10, setR_other, setR_same])
  set σ2 := setR σ1 2 0
  have z3 := zeroReg_spec (w := w) (3 : Fin 62) (ρ 54 + (2 * ρ 58 - 1)) σ2 pos (by simp [σ2, σ1, σ0, ρ10, setR_other, setR_same])
  set σ3 := setR σ2 3 0
  have z4 := zeroReg_spec (w := w) (4 : Fin 62) (ρ 58) σ3 pos (by simp [σ3, σ2, σ1, σ0, ρ10, fcLoopRegs61, setR_other])
  set σ4 := setR σ3 4 0
  have z5 := zeroReg_spec (w := w) (5 : Fin 62) (ρ 58 + 1) σ4 pos (by simp [σ4, σ3, σ2, σ1, σ0, ρ10, fcLoopRegs61, setR_other])
  set σ5 := setR σ4 5 0
  have z6 := zeroReg_spec (w := w) (6 : Fin 62) (ρ 57) σ5 pos (by simp [σ5, σ4, σ3, σ2, σ1, σ0, ρ10, fcLoopRegs61, setR_other])
  have hfin : setR σ5 6 0 = ρ := by
    funext i; rcases i with ⟨v, hv⟩
    have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 59 ∨ (7 ≤ v ∧ v ≠ 59) := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hoth
    · change setR σ5 6 0 0 = ρ 0; simp [σ5, σ4, σ3, σ2, σ1, σ0, setR_other, setR_same, hz 0 (Or.inl (by decide))]
    · change setR σ5 6 0 1 = ρ 1; simp [σ5, σ4, σ3, σ2, σ1, setR_other, setR_same, hz 1 (Or.inl (by decide))]
    · change setR σ5 6 0 2 = ρ 2; simp [σ5, σ4, σ3, σ2, setR_other, setR_same, hz 2 (Or.inl (by decide))]
    · change setR σ5 6 0 3 = ρ 3; simp [σ5, σ4, σ3, setR_other, setR_same, hz 3 (Or.inl (by decide))]
    · change setR σ5 6 0 4 = ρ 4; simp [σ5, σ4, setR_other, setR_same, hz 4 (Or.inl (by decide))]
    · change setR σ5 6 0 5 = ρ 5; simp [σ5, setR_other, setR_same, hz 5 (Or.inl (by decide))]
    · change setR σ5 6 0 6 = ρ 6; simp [setR_same, hz 6 (Or.inl (by decide))]
    · change setR σ5 6 0 59 = ρ 59; simp [σ5, σ4, σ3, σ2, σ1, σ0, ρ10, setR_other, setR_same, hz 59 (Or.inr (by decide))]
    · dsimp only [σ5, σ4, σ3, σ2, σ1, σ0, ρ10]
      have hn : ∀ k : Fin 62, k.val < 7 → (⟨v, hv⟩ : Fin 62) ≠ k := fun k hk => Fin.ne_of_val_ne (by dsimp; omega)
      have hn59 : (⟨v, hv⟩ : Fin 62) ≠ 59 := Fin.ne_of_val_ne (by dsimp; omega)
      rw [setR_other _ _ (hn 6 (by decide)), setR_other _ _ (hn 5 (by decide)),
          setR_other _ _ (hn 4 (by decide)), setR_other _ _ (hn 3 (by decide)),
          setR_other _ _ (hn 2 (by decide)), setR_other _ _ (hn 1 (by decide)),
          setR_other _ _ (hn 0 (by decide)), setR_other _ _ hn59,
          setR_other _ _ (hn 3 (by decide)), setR_other _ _ (hn 2 (by decide))]
      dsimp only [fcLoopRegs61]
      simp only [hn 0 (by decide), hn 1 (by decide), hn 2 (by decide), hn 3 (by decide),
                 hn 4 (by decide), hn 5 (by decide), hn 6 (by decide), hn59, ↓reduceIte]
  rw [hfin] at z6
  have hAll := runs_seq z0 (runs_seq z1 (runs_seq z2 (runs_seq z3 (runs_seq z4 (runs_seq z5 z6)))))
  simp only [List.nil_append] at hAll
  refine runs_mono ?_ hAll; omega

private def emitFcLoopPart61 : Stmt 61 :=
  .seq loadFcLoop61
  (.seq (.whileNZ 59 (.seq (liftStmtRS (by decide : 37 ≤ 61) (emitDivCheckAt 0 1 2 3 4 5 6))
          (.seq (addCopies 5 2 61 1) (.seq (.inc 3) (.dec 59)))))
        zeroFcLoop61)

private theorem emitFcLoopPart61_spec {m : Nat} {w : List OutSym}
    (ρ : Regs 61) (pos : Nat) (hz : TopZero61_9 ρ) (hw : 1 ≤ ρ 58)
    (hNm : ρ 50 + (ρ 58 + 1) ≤ m) (hKm : ρ 51 + (ρ 58 + 1) ≤ m)
    (hNdm : ρ 53 + (2 * ρ 58 - 1) * (ρ 58 + 1) ≤ m)
    (hAccm : ρ 54 + (2 * ρ 58 - 1) ≤ m)
    (hSubm : ρ 57 + divCheckSize (ρ 58) ≤ m)
    (hN : Out (ρ 50) (ρ 58 + 1) (ρ 57) (divCheckSize (ρ 58)))
    (hK : Out (ρ 51) (ρ 58 + 1) (ρ 57) (divCheckSize (ρ 58)))
    (hNd : Out (ρ 53) ((2 * ρ 58 - 1) * (ρ 58 + 1)) (ρ 57) (divCheckSize (ρ 58)))
    (hAcc : ρ 54 + (2 * ρ 58 - 1) ≤ ρ 57 ∨ ρ 57 + divCheckSize (ρ 58) ≤ ρ 54) :
    Runs w emitFcLoopPart61 ρ pos ρ pos
      ((2 * ρ 58 - 1) * (fcDivCheckCost (ρ 58) m + 16 * (ρ 58 + 1) + 24) + 220 * m + 240)
      (encodeQuantumGates (compile m (finalCheckLoopG (ρ 50) (ρ 51) (ρ 53) (ρ 54) (ρ 57) (ρ 58) (2 * ρ 58 - 1)))) := by
  have hL := loadFcLoop61_spec (m := m) (w := w) ρ pos hz
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have s10 := emitFcLoop61 (m := m) (w := w) (ρ 50) (ρ 51) (ρ 53) (ρ 54) (ρ 57) (ρ 58) hw (2 * ρ 58 - 1) 0 (fcLoopRegs61 ρ) pos
    (fun i hi => by
      dsimp only [fcLoopRegs61]
      have hn : ∀ k : Fin 62, k.val < 7 → i ≠ k := fun k hk => Fin.ne_of_val_ne (by rcases hi with ⟨h, _⟩ | h <;> omega)
      have hn59 : i ≠ 59 := Fin.ne_of_val_ne (by rcases hi with ⟨_, h⟩ | h <;> omega)
      simp only [hn 0 (by decide), hn 1 (by decide), hn 2 (by decide), hn 3 (by decide),
                 hn 4 (by decide), hn 5 (by decide), hn 6 (by decide), hn59, ↓reduceIte]
      rcases hi with ⟨_, hhi⟩ | h61
      · exact hz i (Or.inl hhi)
      · exact hz i (Or.inr (by omega)))
    (by simp [fcLoopRegs61]) (by simp [fcLoopRegs61]) (by simp [fcLoopRegs61])
    (by simp [fcLoopRegs61]) (by simp [fcLoopRegs61]) (by simp [fcLoopRegs61])
    (by simp [fcLoopRegs61]) (by simp [fcLoopRegs61])
    hNm hKm (by simpa using hNdm) (by simpa using hAccm) hSubm hN hK
    (by simpa using hNd) (by simpa using hAcc)
  have hZ := zeroFcLoop61_spec (m := m) (w := w) ρ pos hz
    (by omega) (by omega) hNdm hAccm (by omega) (by omega)
  have hAll := runs_seq hL (runs_seq s10 hZ)
  simp only [List.nil_append, List.append_nil, fcLoopSlice_eq_finalCheckLoopG] at hAll
  refine runs_mono ?_ hAll; omega

/-- Tail part of `emitFinalCheck61`: `isZeroG accBase finalZero (2*w-1) sub ++ [x, ccx, x]`. -/
private def emitFcTail61 : Stmt 61 :=
  .seq (addCopies 54 0 61 1)
  (.seq (addCopies 55 1 61 1)
  (.seq (addCopies 58 2 61 2)
  (.seq (.dec 2)
  (.seq (addCopies 57 3 61 1)
  (.seq (addCopies 52 4 61 1)
  (.seq (addCopies 56 5 61 1)
  (.seq (liftStmtRS (by decide : 25 ≤ 61)
    (.seq (emitIsZeroAt 0 1 2 3)
    (.seq (emitXOff 1 0) (.seq (emitCCXOff 4 1 5 0 0 0) (emitXOff 1 0)))))
  (.seq (zeroReg 0) (.seq (zeroReg 1) (.seq (zeroReg 2) (.seq (zeroReg 3) (.seq (zeroReg 4) (zeroReg 5)))))))))))))

private theorem emitFcTail61_spec {m : Nat} {w : List OutSym}
    (ρ : Regs 61) (pos : Nat) (hz : TopZero61_9 ρ) (hw : 1 ≤ ρ 58)
    (hVm : ρ 52 < m) (hAccm : ρ 54 + (2 * ρ 58 - 1) ≤ m) (hFzm : ρ 55 < m)
    (hOutm : ρ 56 < m) (hSubm : ρ 57 + (2 * ρ 58 - 1) ≤ m)
    (hAccSub : ρ 54 + (2 * ρ 58 - 1) ≤ ρ 57 ∨ ρ 57 + (2 * ρ 58 - 1) ≤ ρ 54)
    (hfzSub : ρ 55 < ρ 57 ∨ ρ 57 + (2 * ρ 58 - 1) ≤ ρ 55)
    (hvOut : ρ 52 ≠ ρ 56) (hfzOut : ρ 55 ≠ ρ 56) :
    Runs w emitFcTail61 ρ pos ρ pos
      ((2 * ρ 58 - 1) * (768 * m + 120) + 2600 * m + 1200)
      (encodeQuantumGates (compile m
        (isZeroG (ρ 54) (ρ 55) (2 * ρ 58 - 1) (ρ 57) ++
         [AG.x (ρ 55), AG.ccx (ρ 52) (ρ 55) (ρ 56), AG.x (ρ 55)]))) := by
  have hz61 : ρ 61 = 0 := hz 61 (Or.inr (by decide))
  have s0 := addCopies_spec (w := w) (54 : Fin 62) 0 61 (by decide) (by decide) (by decide) 1 ρ pos hz61
  set ρ0 := setR ρ 0 (ρ 0 + 1 * ρ 54)
  have s1 := addCopies_spec (w := w) (55 : Fin 62) 1 61 (by decide) (by decide) (by decide) 1 ρ0 pos (by simp [ρ0, setR_other, hz61])
  set ρ1 := setR ρ0 1 (ρ0 1 + 1 * ρ0 55)
  have s2 := addCopies_spec (w := w) (58 : Fin 62) 2 61 (by decide) (by decide) (by decide) 2 ρ1 pos (by simp [ρ1, ρ0, setR_other, hz61])
  set ρ2 := setR ρ1 2 (ρ1 2 + 2 * ρ1 58)
  have s3 := runs_dec (w := w) (2 : Fin 62) ρ2 pos
  set ρ3 := setR ρ2 2 (ρ2 2 - 1)
  have s4 := addCopies_spec (w := w) (57 : Fin 62) 3 61 (by decide) (by decide) (by decide) 1 ρ3 pos (by simp [ρ3, ρ2, ρ1, ρ0, setR_other, hz61])
  set ρ4 := setR ρ3 3 (ρ3 3 + 1 * ρ3 57)
  have s5 := addCopies_spec (w := w) (52 : Fin 62) 4 61 (by decide) (by decide) (by decide) 1 ρ4 pos (by simp [ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz61])
  set ρ5 := setR ρ4 4 (ρ4 4 + 1 * ρ4 52)
  have s6 := addCopies_spec (w := w) (56 : Fin 62) 5 61 (by decide) (by decide) (by decide) 1 ρ5 pos (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, hz61])
  set ρ6 := setR ρ5 5 (ρ5 5 + 1 * ρ5 56)
  have h0 : ρ6 0 = ρ 54 := by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 0 (Or.inl (by decide))]
  have h1 : ρ6 1 = ρ 55 := by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 1 (Or.inl (by decide))]
  have h2 : ρ6 2 = 2 * ρ 58 - 1 := by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 2 (Or.inl (by decide))]
  have h3 : ρ6 3 = ρ 57 := by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 3 (Or.inl (by decide))]
  have h4 : ρ6 4 = ρ 52 := by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 4 (Or.inl (by decide))]
  have h5 : ρ6 5 = ρ 56 := by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same, hz 5 (Or.inl (by decide))]
  have hoth : ∀ i : Fin 62, 6 ≤ i.val → ρ6 i = ρ i := fun i hi => by
    dsimp only [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0]
    rw [setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 5 by omega)),
        setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 4 by omega)),
        setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 3 by omega)),
        setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 2 by omega)),
        setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 2 by omega)),
        setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 1 by omega)),
        setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 0 by omega))]
  have hz25 : ZeroFrom 14 (fun i : Fin 26 => ρ6 (liftRegRS (by decide : 25 ≤ 61) i)) := fun i hi => by
    change ρ6 ⟨i.val, by omega⟩ = 0; rw [hoth _ (by dsimp; omega)]; exact hz _ (Or.inl (by dsimp; omega))
  let ρ25 : Regs 25 := fun i => ρ6 (liftRegRS (by decide : 25 ≤ 61) i)
  have giz := emitIsZeroAt_spec (m := m) (w := w) 0 1 2 3 (by decide) (by decide) (by decide) (by decide)
    ρ25 pos hz25 (by change 1 ≤ ρ6 2; omega) (by change ρ6 0 + ρ6 2 ≤ m; omega)
    (by change ρ6 3 + ρ6 2 ≤ m; omega) (by change ρ6 1 < m; omega)
    (by change ρ6 0 + ρ6 2 ≤ ρ6 3 ∨ ρ6 3 + ρ6 2 ≤ ρ6 0; rw [h0, h2, h3]; exact hAccSub)
    (by change ρ6 3 + (ρ6 2 - 1) ≠ ρ6 1; rw [h3, h2, h1]; rcases hfzSub with h | h <;> omega)
  have gx := emitXOff_spec (m := m) (w := w) 1 (by decide) 0 ρ25 pos hz25 (by change ρ6 1 + 0 < m; omega)
  have gcc := emitCCXOff_spec (m := m) (w := w) 4 1 5 (by decide) (by decide) (by decide) 0 0 0 ρ25 pos hz25
    (by change ρ6 4 + 0 < m; omega) (by change ρ6 1 + 0 < m; omega) (by change ρ6 5 + 0 < m; omega)
    (by change ρ6 4 + 0 ≠ ρ6 5 + 0; omega) (by change ρ6 1 + 0 ≠ ρ6 5 + 0; omega)
  have gtail := runs_seq giz (runs_seq gx (runs_seq gcc gx))
  change Runs w _ ρ25 pos ρ25 pos _ _ at gtail
  have hρ25 : ρ25 0 = ρ 54 ∧ ρ25 1 = ρ 55 ∧ ρ25 2 = 2 * ρ 58 - 1 ∧ ρ25 3 = ρ 57 ∧ ρ25 4 = ρ 52 ∧ ρ25 5 = ρ 56 :=
    ⟨h0, h1, h2, h3, h4, h5⟩
  rw [hρ25.1, hρ25.2.1, hρ25.2.2.1, hρ25.2.2.2.1, hρ25.2.2.2.2.1, hρ25.2.2.2.2.2] at gtail
  simp only [Nat.add_zero] at gtail
  rw [← enc_app, ← enc_app, ← enc_app] at gtail
  have s7 := runs_liftStmtRS_preserve (by decide : 25 ≤ 61) gtail
  have z0 := zeroReg_spec (w := w) (0 : Fin 62) (ρ 54) ρ6 pos h0
  set σ0 := setR ρ6 0 0
  have z1 := zeroReg_spec (w := w) (1 : Fin 62) (ρ 55) σ0 pos (by simp [σ0, setR_other, h1])
  set σ1 := setR σ0 1 0
  have z2 := zeroReg_spec (w := w) (2 : Fin 62) (2 * ρ 58 - 1) σ1 pos (by simp [σ1, σ0, setR_other, h2])
  set σ2 := setR σ1 2 0
  have z3 := zeroReg_spec (w := w) (3 : Fin 62) (ρ 57) σ2 pos (by simp [σ2, σ1, σ0, setR_other, h3])
  set σ3 := setR σ2 3 0
  have z4 := zeroReg_spec (w := w) (4 : Fin 62) (ρ 52) σ3 pos (by simp [σ3, σ2, σ1, σ0, setR_other, h4])
  set σ4 := setR σ3 4 0
  have z5 := zeroReg_spec (w := w) (5 : Fin 62) (ρ 56) σ4 pos (by simp [σ4, σ3, σ2, σ1, σ0, setR_other, h5])
  have hfin : setR σ4 5 0 = ρ := by
    funext i; rcases i with ⟨v, hv⟩
    have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ 6 ≤ v := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | hge
    · change setR σ4 5 0 0 = ρ 0; simp [σ4, σ3, σ2, σ1, σ0, setR_other, setR_same, hz 0 (Or.inl (by decide))]
    · change setR σ4 5 0 1 = ρ 1; simp [σ4, σ3, σ2, σ1, setR_other, setR_same, hz 1 (Or.inl (by decide))]
    · change setR σ4 5 0 2 = ρ 2; simp [σ4, σ3, σ2, setR_other, setR_same, hz 2 (Or.inl (by decide))]
    · change setR σ4 5 0 3 = ρ 3; simp [σ4, σ3, setR_other, setR_same, hz 3 (Or.inl (by decide))]
    · change setR σ4 5 0 4 = ρ 4; simp [σ4, setR_other, setR_same, hz 4 (Or.inl (by decide))]
    · change setR σ4 5 0 5 = ρ 5; simp [setR_same, hz 5 (Or.inl (by decide))]
    · dsimp only [σ4, σ3, σ2, σ1, σ0]
      rw [setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 5 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 4 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 3 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 2 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 1 by omega)),
          setR_other _ _ (Fin.ne_of_val_ne (show v ≠ 0 by omega))]
      exact hoth ⟨v, hv⟩ hge
  rw [hfin] at z5
  have hAll := runs_seq s0 (runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6
    (runs_seq s7 (runs_seq z0 (runs_seq z1 (runs_seq z2 (runs_seq z3 (runs_seq z4 z5))))))))))))
  simp only [List.nil_append, List.append_nil, List.cons_append] at hAll
  have ha : ρ0 55 = ρ 55 := by simp [ρ0, setR_other]
  have hb : ρ1 58 = ρ 58 := by simp [ρ1, ρ0, setR_other]
  have hc : ρ3 57 = ρ 57 := by simp [ρ3, ρ2, ρ1, ρ0, setR_other]
  have hd : ρ4 52 = ρ 52 := by simp [ρ4, ρ3, ρ2, ρ1, ρ0, setR_other]
  have he : ρ5 56 = ρ 56 := by simp [ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other]
  rw [ha, hb, hc, hd, he] at hAll
  refine runs_mono ?_ hAll; omega

/-- Forward-only `finalCheckG` emitter (`Stmt 61`, `TopZero61_9`, args `50..58`:
    `Nb Kb validFlag nodesBase accBase finalZero outWire sub w`). -/
def emitFinalCheck61 : Stmt 61 :=
  .seq emitFcLoopPart61 emitFcTail61

def finalCheckCost (ww m : Nat) : Nat :=
  (2 * ww - 1) * (fcDivCheckCost ww m + 790 * m + 160) + 2900 * m + 1500

theorem emitFinalCheck61_spec {m : Nat} {w : List OutSym}
    (ρ : Regs 61) (pos : Nat) (hz : TopZero61_9 ρ) (hw : 1 ≤ ρ 58)
    (hNm : ρ 50 + (ρ 58 + 1) ≤ m) (hKm : ρ 51 + (ρ 58 + 1) ≤ m)
    (hVm : ρ 52 < m) (hNdm : ρ 53 + (2 * ρ 58 - 1) * (ρ 58 + 1) ≤ m)
    (hAccm : ρ 54 + (2 * ρ 58 - 1) ≤ m) (hFzm : ρ 55 < m) (hOutm : ρ 56 < m)
    (hSubm : ρ 57 + max (divCheckSize (ρ 58)) (2 * ρ 58 - 1) ≤ m)
    (hN : Out (ρ 50) (ρ 58 + 1) (ρ 57) (divCheckSize (ρ 58)))
    (hK : Out (ρ 51) (ρ 58 + 1) (ρ 57) (divCheckSize (ρ 58)))
    (hNd : Out (ρ 53) ((2 * ρ 58 - 1) * (ρ 58 + 1)) (ρ 57) (divCheckSize (ρ 58)))
    (hAcc : Out (ρ 54) (2 * ρ 58 - 1) (ρ 57) (max (divCheckSize (ρ 58)) (2 * ρ 58 - 1)))
    (hfzSub : ρ 55 < ρ 57 ∨ ρ 57 + (2 * ρ 58 - 1) ≤ ρ 55)
    (hvOut : ρ 52 ≠ ρ 56) (hfzOut : ρ 55 ≠ ρ 56) :
    Runs w emitFinalCheck61 ρ pos ρ pos (finalCheckCost (ρ 58) m)
      (encodeQuantumGates (compile m
        (finalCheckG (ρ 50) (ρ 51) (ρ 52) (ρ 53) (ρ 54) (ρ 55) (ρ 56) (ρ 57) (ρ 58)))) := by
  have hle1 : divCheckSize (ρ 58) ≤ max (divCheckSize (ρ 58)) (2 * ρ 58 - 1) := Nat.le_max_left _ _
  have hle2 : 2 * ρ 58 - 1 ≤ max (divCheckSize (ρ 58)) (2 * ρ 58 - 1) := Nat.le_max_right _ _
  have s0 := emitFcLoopPart61_spec (m := m) (w := w) ρ pos hz hw hNm hKm hNdm hAccm
    (by omega) hN hK hNd (by unfold Out at hAcc; rcases hAcc with h | h <;> omega)
  have s1 := emitFcTail61_spec (m := m) (w := w) ρ pos hz hw hVm hAccm hFzm hOutm
    (by omega) (by unfold Out at hAcc; rcases hAcc with h | h <;> omega) hfzSub hvOut hfzOut
  have hAll := runs_seq s0 s1
  rw [← enc_app] at hAll
  have hOut :
      finalCheckLoopG (ρ 50) (ρ 51) (ρ 53) (ρ 54) (ρ 57) (ρ 58) (2 * ρ 58 - 1) ++
      (isZeroG (ρ 54) (ρ 55) (2 * ρ 58 - 1) (ρ 57) ++
       [AG.x (ρ 55), AG.ccx (ρ 52) (ρ 55) (ρ 56), AG.x (ρ 55)]) =
      finalCheckG (ρ 50) (ρ 51) (ρ 52) (ρ 53) (ρ 54) (ρ 55) (ρ 56) (ρ 57) (ρ 58) := by
    unfold finalCheckG; simp only [List.append_assoc]
  rw [hOut] at hAll
  refine runs_mono ?_ hAll
  have hmul : (2 * ρ 58 - 1) * (fcDivCheckCost (ρ 58) m + 16 * (ρ 58 + 1) + 24) +
      (2 * ρ 58 - 1) * (768 * m + 120) ≤
      (2 * ρ 58 - 1) * (fcDivCheckCost (ρ 58) m + 790 * m + 160) := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  unfold finalCheckCost; omega

end PvsBQP.Stage4.RMEmitRecSplit
