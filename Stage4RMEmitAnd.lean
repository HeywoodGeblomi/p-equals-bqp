import Stage4RMEmitAG
import Stage4DivVerify
import Stage4PolySize

/-!
# Stage 4 — Register-Machine Emitters for `andChainAux`, Bennett Uncomputation, and `isZeroG`

Extends `Stage4RMEmitAG` with proved `RM.Stmt` emitters for multi-wire Toffoli AND-chains
(`andChainAux`) and their **Bennett-uncomputation reverses** (`(andChainAux A p k).reverse`),
then composes them with `emitNotG` and `emitQCNOT` to prove `PUniformQuantum` end-to-end
for the full 5-stage Bennett compute–copy–uncompute `isZeroG` circuit family (`isZeroFamily_pUniform`).

Together with `Stage4RMEmit` (`emitQHeader`, `emitQX`, `emitQCNOT`, `emitQToffoli`) and
`Stage4RMEmitAG` (`emitNotG`, `emitCopyG`, `emitCCopyG`), this supplies the Bennett
compute–copy–uncompute `RM` emission layer needed by `divCheckG` and `parsePairG`.

Zero `sorry`, zero `admit`, zero `native_decide`; axioms ⊆ `{propext, Classical.choice, Quot.sound}`.
-/

namespace PvsBQP.Stage4.RMEmitAnd

open PvsBQP
open PvsBQP.RM
open PvsBQP.Stage4
open PvsBQP.Stage4.Arith
open PvsBQP.Stage4.PostProc
open PvsBQP.Stage4.DivVerify
open PvsBQP.Stage4.RMEmit
open PvsBQP.Stage4.RMEmitAG
open PvsBQP.Stage4.PolySize

private theorem runs_inc {k : Nat} {w : List OutSym} (r : Fin (k + 1)) (ρ : Regs k) (p : Nat) :
    Runs w (.inc r) ρ p (setR ρ r (ρ r + 1)) p 1 [] :=
  ⟨1, Nat.le_refl 1, Exec.inc r ρ p⟩

private theorem runs_rw {k : Nat} {w : List OutSym} {s : Stmt k} {ρ ρ' : Regs k} {p p' b b' : Nat}
    {o o' : List OutSym} (h : Runs w s ρ p ρ' p' b o) (hb : b ≤ b') (ho : o = o') :
    Runs w s ρ p ρ' p' b' o' := by
  obtain ⟨c, hc, he⟩ := h
  exact ⟨c, Nat.le_trans hc hb, ho ▸ he⟩

private theorem runs_dec {k : Nat} {w : List OutSym} (r : Fin (k + 1)) (ρ : Regs k) (p : Nat) :
    Runs w (.dec r) ρ p (setR ρ r (ρ r - 1)) p 2 [] :=
  ⟨2, Nat.le_refl 2, Exec.dec r ρ p⟩

/-! ## 1. Tail decomposition of `andChainAux` and `(andChainAux).reverse` -/

/-- Forward tail of `andChainAux A p (j + cnt + 1)` starting at index `j`:
    emits `.ccx (p + j) (A + (j + 1)) (p + (j + 1))`, ...,
    `.ccx (p + (j + cnt - 1)) (A + (j + cnt)) (p + (j + cnt))`. -/
def andChainTail (A p j : Nat) : Nat → List AG
  | 0 => []
  | cnt + 1 => [.ccx (p + j) (A + (j + 1)) (p + (j + 1))] ++ andChainTail A p (j + 1) cnt

/-- Reverse tail of `(andChainAux A p (j + cnt + 1)).reverse` starting from the top:
    emits `.ccx (p + (j + cnt - 1)) (A + (j + cnt)) (p + (j + cnt))` down to
    `.ccx (p + j) (A + (j + 1)) (p + (j + 1))`. -/
def andChainTailRev (A p j : Nat) : Nat → List AG
  | 0 => []
  | cnt + 1 =>
    [.ccx (p + (j + cnt)) (A + (j + cnt + 1)) (p + (j + cnt + 1))] ++ andChainTailRev A p j cnt

private theorem andChainTail_snoc (A p : Nat) : ∀ (cnt j : Nat),
    andChainTail A p j (cnt + 1) =
      andChainTail A p j cnt ++ [.ccx (p + (j + cnt)) (A + (j + cnt + 1)) (p + (j + cnt + 1))]
  | 0, j => by simp [andChainTail]
  | cnt + 1, j => by
    change [.ccx (p + j) (A + (j + 1)) (p + (j + 1))] ++ andChainTail A p (j + 1) (cnt + 1) = _
    rw [andChainTail_snoc A p cnt (j + 1)]
    simp [andChainTail, show j + 1 + cnt = j + (cnt + 1) by omega]

/-- `andChainAux A p (cnt + 1)` decomposes into `[.cx A p] ++ andChainTail A p 0 cnt`. -/
theorem andChainAux_eq_cx_append_tail (A p : Nat) : ∀ (cnt : Nat),
    andChainAux A p (cnt + 1) = [.cx A p] ++ andChainTail A p 0 cnt
  | 0 => by simp [andChainAux, andChainTail]
  | cnt + 1 => by
    change andChainAux A p (cnt + 1) ++ [.ccx (p + cnt) (A + (cnt + 1)) (p + (cnt + 1))] = _
    rw [andChainAux_eq_cx_append_tail A p cnt, List.append_assoc, andChainTail_snoc A p cnt 0]
    simp

/-- `(andChainAux A p (cnt + 1)).reverse` decomposes into `andChainTailRev A p 0 cnt ++ [.cx A p]`. -/
theorem andChainAux_reverse_eq (A p : Nat) : ∀ (cnt : Nat),
    (andChainAux A p (cnt + 1)).reverse = andChainTailRev A p 0 cnt ++ [.cx A p]
  | 0 => by simp [andChainAux, andChainTailRev]
  | cnt + 1 => by
    change (andChainAux A p (cnt + 1) ++ [AG.ccx (p + cnt) (A + (cnt + 1)) (p + (cnt + 1))]).reverse = _
    rw [List.reverse_append, List.reverse_singleton, andChainAux_reverse_eq A p cnt]
    simp [andChainTailRev]

/-! ## 2. `RM.Stmt` emitters for `andChainTail` and `andChainTailRev` -/

/-- `RM` loop emitting `encodeQuantumGates (compile m (andChainTail A p j cnt))`:
    on entry `rCnt = cnt`, `rPrev = p + j`, `rAi = A + (j + 1)`, `rCur = p + (j + 1)`.
    On exit `rCnt = 0`, `rPrev = p + j + cnt`, `rAi = A + (j + 1) + cnt`, `rCur = p + (j + 1) + cnt`. -/
def emitAndChainTail {k : Nat} (rCnt rPrev rAi rCur y q b t : Fin (k + 1)) : Stmt k :=
  .whileNZ rCnt
    (.seq (emitQToffoli rPrev rAi rCur y q b t)
      (.seq (.inc rPrev) (.seq (.inc rAi) (.seq (.inc rCur) (.dec rCnt)))))

/-- **PROVED.** Exact specification and polynomial step bound for `emitAndChainTail`. -/
theorem emitAndChainTail_spec {k m : Nat} {w : List OutSym}
    (rCnt rPrev rAi rCur y q b t : Fin (k + 1))
    (hCP : rCnt ≠ rPrev) (hCA : rCnt ≠ rAi) (hCC : rCnt ≠ rCur)
    (hCy : rCnt ≠ y) (hCq : rCnt ≠ q) (hCb : rCnt ≠ b) (hCt : rCnt ≠ t)
    (hPA : rPrev ≠ rAi) (hPC : rPrev ≠ rCur)
    (hPy : rPrev ≠ y) (hPq : rPrev ≠ q) (hPb : rPrev ≠ b) (hPt : rPrev ≠ t)
    (hAC : rAi ≠ rCur)
    (hAy : rAi ≠ y) (hAq : rAi ≠ q) (hAb : rAi ≠ b) (hAt : rAi ≠ t)
    (hCy' : rCur ≠ y) (hCq' : rCur ≠ q) (hCb' : rCur ≠ b) (hCt' : rCur ≠ t)
    (hyq : y ≠ q) (hyb : y ≠ b) (hyt : y ≠ t) (hqb : q ≠ b) :
    ∀ (cnt A p j : Nat)
      (_hPm : p + j + cnt ≤ m) (_hAm : A + (j + 1) + cnt ≤ m) (_hCm : p + (j + 1) + cnt ≤ m)
      (_hAp : A + (j + 1) + cnt ≤ p + (j + 1) ∨ p + (j + 1) + cnt ≤ A + (j + 1))
      (ρ : Regs k) (pos : Nat),
      ρ rCnt = cnt → ρ rPrev = p + j → ρ rAi = A + (j + 1) → ρ rCur = p + (j + 1) →
      ρ y = 0 → ρ q = 0 → ρ b = 0 → ρ t = 0 →
      Runs w (emitAndChainTail rCnt rPrev rAi rCur y q b t) ρ pos
        (setR (setR (setR (setR ρ rPrev (p + j + cnt)) rAi (A + (j + 1) + cnt))
          rCur (p + (j + 1) + cnt)) rCnt 0) pos
        (cnt * (96 * (p + j + cnt) + 96 * (A + (j + 1) + cnt) + 96 * (p + (j + 1) + cnt) + 50) + 2)
        (encodeQuantumGates (compile m (andChainTail A p j cnt)))
  | 0, A, p, j, _, _, _, _, ρ, pos, hrc, hrp, hra, hrcur, _, _, _, _ => by
    have hρ : setR (setR (setR (setR ρ rPrev (p + j + 0)) rAi (A + (j + 1) + 0))
        rCur (p + (j + 1) + 0)) rCnt 0 = ρ := by
      funext r
      by_cases h1 : r = rCnt
      · subst h1; simp [setR_same, hrc]
      · rw [setR_other _ _ h1]
        by_cases h2 : r = rCur
        · subst h2; simp [setR_same, hrcur]
        · rw [setR_other _ _ h2]
          by_cases h3 : r = rAi
          · subst h3; simp [setR_same, hra]
          · rw [setR_other _ _ h3]
            by_cases h4 : r = rPrev
            · subst h4; simp [setR_same, hrp]
            · rw [setR_other _ _ h4]
    rw [hρ]
    exact ⟨2, by omega, by
      simpa [emitAndChainTail, andChainTail, compile, encodeQuantumGates] using
        Exec.whileZ (w := w) hrc⟩
  | cnt + 1, A, p, j, hPm, hAm, hCm, hAp, ρ, pos, hrc, hrp, hra, hrcur, hry, hrq, hrb, hrt => by
    have hne1 : p + j ≠ p + (j + 1) := by omega
    have hne2 : A + (j + 1) ≠ p + (j + 1) := by omega
    have hstep1 := emitQToffoli_spec (m := m) (w := w) rPrev rAi rCur y q b t
      hPy hPt hAy hAt hCy' hCt' hyq hyb hyt hqb
      ρ pos hry hrq hrb hrt ⟨p + j, by omega⟩ ⟨A + (j + 1), by omega⟩ ⟨p + (j + 1), by omega⟩
      (fun e => hne1 (congrArg Fin.val e)) (fun e => hne2 (congrArg Fin.val e)) hrp hra hrcur
    have hstep2 := runs_inc (w := w) rPrev ρ pos
    let ρ2 := setR ρ rPrev (ρ rPrev + 1)
    have hstep3 := runs_inc (w := w) rAi ρ2 pos
    let ρ3 := setR ρ2 rAi (ρ2 rAi + 1)
    have hstep4 := runs_inc (w := w) rCur ρ3 pos
    let ρ4 := setR ρ3 rCur (ρ3 rCur + 1)
    have hstep5 := runs_dec (w := w) rCnt ρ4 pos
    let ρ5 := setR ρ4 rCnt (ρ4 rCnt - 1)
    have hbody := hstep1.seq (hstep2.seq (hstep3.seq (hstep4.seq hstep5)))
    have hρ5_c : ρ5 rCnt = cnt := by
      simp [ρ5, ρ4, ρ3, ρ2, setR_same, setR_other _ _ hCC, setR_other _ _ hCA, setR_other _ _ hCP, hrc]
    have hρ5_p : ρ5 rPrev = p + (j + 1) := by
      simp [ρ5, ρ4, ρ3, ρ2, setR_same, setR_other _ _ hCP.symm, setR_other _ _ hPC,
        setR_other _ _ hPA, hrp]; omega
    have hρ5_a : ρ5 rAi = A + ((j + 1) + 1) := by
      simp [ρ5, ρ4, ρ3, ρ2, setR_same, setR_other _ _ hCA.symm, setR_other _ _ hAC,
        setR_other _ _ hPA.symm, hra]; omega
    have hρ5_cur : ρ5 rCur = p + ((j + 1) + 1) := by
      simp [ρ5, ρ4, ρ3, ρ2, setR_same, setR_other _ _ hCC.symm, setR_other _ _ hAC.symm,
        setR_other _ _ hPC.symm, hrcur]; omega
    have hρ5_y : ρ5 y = 0 := by
      simp [ρ5, ρ4, ρ3, ρ2, setR_other _ _ hCy.symm, setR_other _ _ hCy'.symm,
        setR_other _ _ hAy.symm, setR_other _ _ hPy.symm, hry]
    have hρ5_q : ρ5 q = 0 := by
      simp [ρ5, ρ4, ρ3, ρ2, setR_other _ _ hCq.symm, setR_other _ _ hCq'.symm,
        setR_other _ _ hAq.symm, setR_other _ _ hPq.symm, hrq]
    have hρ5_b : ρ5 b = 0 := by
      simp [ρ5, ρ4, ρ3, ρ2, setR_other _ _ hCb.symm, setR_other _ _ hCb'.symm,
        setR_other _ _ hAb.symm, setR_other _ _ hPb.symm, hrb]
    have hρ5_t : ρ5 t = 0 := by
      simp [ρ5, ρ4, ρ3, ρ2, setR_other _ _ hCt.symm, setR_other _ _ hCt'.symm,
        setR_other _ _ hAt.symm, setR_other _ _ hPt.symm, hrt]
    have hrest := emitAndChainTail_spec (m := m) (w := w) rCnt rPrev rAi rCur y q b t
      hCP hCA hCC hCy hCq hCb hCt hPA hPC hPy hPq hPb hPt hAC hAy hAq hAb hAt
      hCy' hCq' hCb' hCt' hyq hyb hyt hqb
      cnt A p (j + 1) (by omega) (by omega) (by omega) (by omega) ρ5 pos
      hρ5_c hρ5_p hρ5_a hρ5_cur hρ5_y hρ5_q hρ5_b hρ5_t
    obtain ⟨c1, hc1, he1⟩ := hbody
    obtain ⟨c2, hc2, he2⟩ := hrest
    have hρfinal :
        setR (setR (setR (setR ρ5 rPrev (p + (j + 1) + cnt)) rAi (A + (j + 1 + 1) + cnt))
          rCur (p + (j + 1 + 1) + cnt)) rCnt 0 =
        setR (setR (setR (setR ρ rPrev (p + j + (cnt + 1))) rAi (A + (j + 1) + (cnt + 1)))
          rCur (p + (j + 1) + (cnt + 1))) rCnt 0 := by
      funext r
      by_cases h1 : r = rCnt
      · subst h1; simp [setR_same]
      · rw [setR_other _ _ h1, setR_other _ _ h1]
        by_cases h2 : r = rCur
        · subst h2; simp [setR_same]; omega
        · rw [setR_other _ _ h2, setR_other _ _ h2]
          by_cases h3 : r = rAi
          · subst h3; simp [setR_same]; omega
          · rw [setR_other _ _ h3, setR_other _ _ h3]
            by_cases h4 : r = rPrev
            · subst h4; simp [setR_same]; omega
            · rw [setR_other _ _ h4, setR_other _ _ h4]
              simp [ρ5, ρ4, ρ3, ρ2, setR_other _ _ h1, setR_other _ _ h2,
                setR_other _ _ h3, setR_other _ _ h4]
    rw [hρfinal] at he2
    refine ⟨c1 + c2 + 4, ?_, ?_⟩
    · have hmul : (cnt + 1) * (96 * (p + j + (cnt + 1)) + 96 * (A + (j + 1) + (cnt + 1)) +
          96 * (p + (j + 1) + (cnt + 1)) + 50) =
        cnt * (96 * (p + j + (cnt + 1)) + 96 * (A + (j + 1) + (cnt + 1)) +
          96 * (p + (j + 1) + (cnt + 1)) + 50) +
        (96 * (p + j + (cnt + 1)) + 96 * (A + (j + 1) + (cnt + 1)) +
          96 * (p + (j + 1) + (cnt + 1)) + 50) := by
        rw [Nat.add_mul, Nat.one_mul]
      have h1 : p + (j + 1) + cnt = p + j + (cnt + 1) := by omega
      have h2 : A + (j + 1 + 1) + cnt = A + (j + 1) + (cnt + 1) := by omega
      have h3 : p + (j + 1 + 1) + cnt = p + (j + 1) + (cnt + 1) := by omega
      rw [h1, h2, h3] at hc2
      dsimp only at hc1
      omega
    · have hnz : ρ rCnt ≠ 0 := by omega
      have he := Exec.whileS hnz he1 he2
      have hcomp := encodeQuantumGates_compile_ccx (m := m) (q := p + j) (s := A + (j + 1))
        (d := p + (j + 1)) (by omega) (by omega) (by omega) hne1 hne2
        (andChainTail A p (j + 1) cnt)
      simpa [emitAndChainTail, andChainTail, hcomp] using he

/-- `RM` loop emitting `encodeQuantumGates (compile m (andChainTailRev A p j cnt))`
    (the exact Bennett uncomputation reverse loop):
    on entry `rCnt = cnt`, `rPrev = p + j + cnt`, `rAi = A + (j + 1) + cnt`, `rCur = p + (j + 1) + cnt`
    (each starts 1 above the top gate's wire index and decrements before emitting each Toffoli so
    zero underflow occurs even when `j = 0`).
    On exit `rCnt = 0`, `rPrev = p + j`, `rAi = A + (j + 1)`, `rCur = p + (j + 1)`. -/
def emitAndChainTailRev {k : Nat} (rCnt rPrev rAi rCur y q b t : Fin (k + 1)) : Stmt k :=
  .whileNZ rCnt
    (.seq (.dec rPrev)
      (.seq (.dec rAi)
        (.seq (.dec rCur)
          (.seq (emitQToffoli rPrev rAi rCur y q b t)
            (.dec rCnt)))))

/-- **PROVED.** Exact specification and polynomial step bound for `emitAndChainTailRev`
    (Bennett reverse uncomputation of `andChainAux`). -/
theorem emitAndChainTailRev_spec {k m : Nat} {w : List OutSym}
    (rCnt rPrev rAi rCur y q b t : Fin (k + 1))
    (hCP : rCnt ≠ rPrev) (hCA : rCnt ≠ rAi) (hCC : rCnt ≠ rCur)
    (hCy : rCnt ≠ y) (hCq : rCnt ≠ q) (hCb : rCnt ≠ b) (hCt : rCnt ≠ t)
    (hPA : rPrev ≠ rAi) (hPC : rPrev ≠ rCur)
    (hPy : rPrev ≠ y) (hPq : rPrev ≠ q) (hPb : rPrev ≠ b) (hPt : rPrev ≠ t)
    (hAC : rAi ≠ rCur)
    (hAy : rAi ≠ y) (hAq : rAi ≠ q) (hAb : rAi ≠ b) (hAt : rAi ≠ t)
    (hCy' : rCur ≠ y) (hCq' : rCur ≠ q) (hCb' : rCur ≠ b) (hCt' : rCur ≠ t)
    (hyq : y ≠ q) (hyb : y ≠ b) (hyt : y ≠ t) (hqb : q ≠ b) :
    ∀ (cnt A p j : Nat)
      (_hPm : p + j + cnt ≤ m) (_hAm : A + (j + 1) + cnt ≤ m) (_hCm : p + (j + 1) + cnt ≤ m)
      (_hAp : A + (j + 1) + cnt ≤ p + (j + 1) ∨ p + (j + 1) + cnt ≤ A + (j + 1))
      (ρ : Regs k) (pos : Nat),
      ρ rCnt = cnt → ρ rPrev = p + j + cnt → ρ rAi = A + (j + 1) + cnt → ρ rCur = p + (j + 1) + cnt →
      ρ y = 0 → ρ q = 0 → ρ b = 0 → ρ t = 0 →
      Runs w (emitAndChainTailRev rCnt rPrev rAi rCur y q b t) ρ pos
        (setR (setR (setR (setR ρ rPrev (p + j)) rAi (A + (j + 1)))
          rCur (p + (j + 1))) rCnt 0) pos
        (cnt * (96 * (p + j + cnt) + 96 * (A + (j + 1) + cnt) + 96 * (p + (j + 1) + cnt) + 50) + 2)
        (encodeQuantumGates (compile m (andChainTailRev A p j cnt)))
  | 0, A, p, j, _, _, _, _, ρ, pos, hrc, hrp, hra, hrcur, _, _, _, _ => by
    have hρ : setR (setR (setR (setR ρ rPrev (p + j)) rAi (A + (j + 1)))
        rCur (p + (j + 1))) rCnt 0 = ρ := by
      funext r
      by_cases h1 : r = rCnt
      · subst h1; simp [setR_same, hrc]
      · rw [setR_other _ _ h1]
        by_cases h2 : r = rCur
        · subst h2; simp [setR_same, hrcur]
        · rw [setR_other _ _ h2]
          by_cases h3 : r = rAi
          · subst h3; simp [setR_same, hra]
          · rw [setR_other _ _ h3]
            by_cases h4 : r = rPrev
            · subst h4; simp [setR_same, hrp]
            · rw [setR_other _ _ h4]
    rw [hρ]
    exact ⟨2, by omega, by
      simpa [emitAndChainTailRev, andChainTailRev, compile, encodeQuantumGates] using
        Exec.whileZ (w := w) hrc⟩
  | cnt + 1, A, p, j, hPm, hAm, hCm, hAp, ρ, pos, hrc, hrp, hra, hrcur, hry, hrq, hrb, hrt => by
    have hstep1 := runs_dec (w := w) rPrev ρ pos
    let ρ1 := setR ρ rPrev (ρ rPrev - 1)
    have hstep2 := runs_dec (w := w) rAi ρ1 pos
    let ρ2 := setR ρ1 rAi (ρ1 rAi - 1)
    have hstep3 := runs_dec (w := w) rCur ρ2 pos
    let ρ3 := setR ρ2 rCur (ρ2 rCur - 1)
    have hρ3_p : ρ3 rPrev = p + (j + cnt) := by
      simp [ρ3, ρ2, ρ1, setR_same, setR_other _ _ hPC, setR_other _ _ hPA, hrp]; omega
    have hρ3_a : ρ3 rAi = A + (j + cnt + 1) := by
      simp [ρ3, ρ2, ρ1, setR_same, setR_other _ _ hAC, setR_other _ _ hPA.symm, hra]; omega
    have hρ3_cur : ρ3 rCur = p + (j + cnt + 1) := by
      simp [ρ3, ρ2, ρ1, setR_same, setR_other _ _ hAC.symm, setR_other _ _ hPC.symm, hrcur]; omega
    have hρ3_y : ρ3 y = 0 := by
      simp [ρ3, ρ2, ρ1, setR_other _ _ hCy'.symm, setR_other _ _ hAy.symm, setR_other _ _ hPy.symm, hry]
    have hρ3_q : ρ3 q = 0 := by
      simp [ρ3, ρ2, ρ1, setR_other _ _ hCq'.symm, setR_other _ _ hAq.symm, setR_other _ _ hPq.symm, hrq]
    have hρ3_b : ρ3 b = 0 := by
      simp [ρ3, ρ2, ρ1, setR_other _ _ hCb'.symm, setR_other _ _ hAb.symm, setR_other _ _ hPb.symm, hrb]
    have hρ3_t : ρ3 t = 0 := by
      simp [ρ3, ρ2, ρ1, setR_other _ _ hCt'.symm, setR_other _ _ hAt.symm, setR_other _ _ hPt.symm, hrt]
    have hne1 : p + (j + cnt) ≠ p + (j + cnt + 1) := by omega
    have hne2 : A + (j + cnt + 1) ≠ p + (j + cnt + 1) := by omega
    have hstep4 := emitQToffoli_spec (m := m) (w := w) rPrev rAi rCur y q b t
      hPy hPt hAy hAt hCy' hCt' hyq hyb hyt hqb
      ρ3 pos hρ3_y hρ3_q hρ3_b hρ3_t
      ⟨p + (j + cnt), by omega⟩ ⟨A + (j + cnt + 1), by omega⟩ ⟨p + (j + cnt + 1), by omega⟩
      (fun e => hne1 (congrArg Fin.val e)) (fun e => hne2 (congrArg Fin.val e)) hρ3_p hρ3_a hρ3_cur
    have hstep5 := runs_dec (w := w) rCnt ρ3 pos
    let ρ5 := setR ρ3 rCnt (ρ3 rCnt - 1)
    have hbody := hstep1.seq (hstep2.seq (hstep3.seq (hstep4.seq hstep5)))
    have hρ5_c : ρ5 rCnt = cnt := by
      simp [ρ5, ρ3, ρ2, ρ1, setR_same, setR_other _ _ hCC, setR_other _ _ hCA, setR_other _ _ hCP, hrc]
    have hρ5_p : ρ5 rPrev = p + j + cnt := by dsimp only [ρ5]; rw [setR_other _ _ hCP.symm, hρ3_p]; omega
    have hρ5_a : ρ5 rAi = A + (j + 1) + cnt := by dsimp only [ρ5]; rw [setR_other _ _ hCA.symm, hρ3_a]; omega
    have hρ5_cur : ρ5 rCur = p + (j + 1) + cnt := by dsimp only [ρ5]; rw [setR_other _ _ hCC.symm, hρ3_cur]; omega
    have hρ5_y : ρ5 y = 0 := by dsimp only [ρ5]; rw [setR_other _ _ hCy.symm, hρ3_y]
    have hρ5_q : ρ5 q = 0 := by dsimp only [ρ5]; rw [setR_other _ _ hCq.symm, hρ3_q]
    have hρ5_b : ρ5 b = 0 := by dsimp only [ρ5]; rw [setR_other _ _ hCb.symm, hρ3_b]
    have hρ5_t : ρ5 t = 0 := by dsimp only [ρ5]; rw [setR_other _ _ hCt.symm, hρ3_t]
    have hrest := emitAndChainTailRev_spec (m := m) (w := w) rCnt rPrev rAi rCur y q b t
      hCP hCA hCC hCy hCq hCb hCt hPA hPC hPy hPq hPb hPt hAC hAy hAq hAb hAt
      hCy' hCq' hCb' hCt' hyq hyb hyt hqb
      cnt A p j (by omega) (by omega) (by omega) (by omega) ρ5 pos
      hρ5_c hρ5_p hρ5_a hρ5_cur hρ5_y hρ5_q hρ5_b hρ5_t
    obtain ⟨c1, hc1, he1⟩ := hbody
    obtain ⟨c2, hc2, he2⟩ := hrest
    have hρfinal :
        setR (setR (setR (setR ρ5 rPrev (p + j)) rAi (A + (j + 1))) rCur (p + (j + 1))) rCnt 0 =
        setR (setR (setR (setR ρ rPrev (p + j)) rAi (A + (j + 1))) rCur (p + (j + 1))) rCnt 0 := by
      funext r
      by_cases h1 : r = rCnt
      · subst h1; simp [setR_same]
      · rw [setR_other _ _ h1, setR_other _ _ h1]
        by_cases h2 : r = rCur
        · subst h2; simp [setR_same]
        · rw [setR_other _ _ h2, setR_other _ _ h2]
          by_cases h3 : r = rAi
          · subst h3; simp [setR_same]
          · rw [setR_other _ _ h3, setR_other _ _ h3]
            by_cases h4 : r = rPrev
            · subst h4; simp [setR_same]
            · rw [setR_other _ _ h4, setR_other _ _ h4]
              simp [ρ5, ρ3, ρ2, ρ1, setR_other _ _ h1, setR_other _ _ h2,
                setR_other _ _ h3, setR_other _ _ h4]
    rw [hρfinal] at he2
    refine ⟨c1 + c2 + 4, ?_, ?_⟩
    · have hle : cnt * (96 * (p + j + cnt) + 96 * (A + (j + 1) + cnt) +
          96 * (p + (j + 1) + cnt) + 50) ≤
        cnt * (96 * (p + j + (cnt + 1)) + 96 * (A + (j + 1) + (cnt + 1)) +
          96 * (p + (j + 1) + (cnt + 1)) + 50) :=
        Nat.mul_le_mul_left cnt (by omega)
      have hmul : (cnt + 1) * (96 * (p + j + (cnt + 1)) + 96 * (A + (j + 1) + (cnt + 1)) +
          96 * (p + (j + 1) + (cnt + 1)) + 50) =
        cnt * (96 * (p + j + (cnt + 1)) + 96 * (A + (j + 1) + (cnt + 1)) +
          96 * (p + (j + 1) + (cnt + 1)) + 50) +
        (96 * (p + j + (cnt + 1)) + 96 * (A + (j + 1) + (cnt + 1)) +
          96 * (p + (j + 1) + (cnt + 1)) + 50) := by
        rw [Nat.add_mul, Nat.one_mul]
      dsimp only at hc1
      omega
    · have hnz : ρ rCnt ≠ 0 := by omega
      have he := Exec.whileS hnz he1 he2
      have hcomp := encodeQuantumGates_compile_ccx (m := m) (q := p + (j + cnt))
        (s := A + (j + cnt + 1)) (d := p + (j + cnt + 1)) (by omega) (by omega) (by omega)
        hne1 hne2 (andChainTailRev A p j cnt)
      simpa [emitAndChainTailRev, andChainTailRev, hcomp] using he

/-! ## 3. End-to-end `PUniformQuantum` for Bennett compute–copy–uncompute `isZeroG` -/

/-- The full 5-stage Bennett compute–copy–uncompute `isZeroG` circuit family:
    on `n` input wires `0 .. n - 1` plus 1 zero-initialized wire `n` (register `A = 0` of width `n + 1`),
    `n + 1` clean-ancilla AND-chain wires `n + 1 .. 2 * n + 1`, and output wire `2 * n + 2`
    (`ancillas := n + 3`, total wires `2 * n + 3`), executes
    `isZeroG 0 (2 * n + 2) (n + 1) (n + 1)`. -/
def isZeroFamily (n : Nat) : QuantumCircuit n :=
  { ancillas := n + 3
    gates := compile (n + (n + 3)) (isZeroG 0 (2 * n + 2) (n + 1) (n + 1))
    output := ⟨2 * n + 2, by omega⟩ }

/-- Helper: clear a register to 0 in `O(val)` steps. -/
private def zeroReg {k : Nat} (r : Fin (k + 1)) : Stmt k :=
  .whileNZ r (.dec r)

private theorem zeroReg_spec {k : Nat} {w : List OutSym} (r : Fin (k + 1)) :
    ∀ (v : Nat) (ρ : Regs k) (pos : Nat), ρ r = v →
      Runs w (zeroReg r) ρ pos (setR ρ r 0) pos (6 * v + 2) []
  | 0, ρ, pos, hv => by
    have hρ : setR ρ r 0 = ρ := by
      funext i; by_cases h : i = r
      · subst h; simp [setR_same, hv]
      · rw [setR_other _ _ h]
    rw [hρ]
    exact ⟨2, by omega, by simpa [zeroReg] using Exec.whileZ (w := w) hv⟩
  | v + 1, ρ, pos, hv => by
    have hdec := runs_dec (w := w) r ρ pos
    have hnext : setR ρ r (ρ r - 1) r = v := by simp [setR_same, hv]
    have ih := zeroReg_spec (w := w) r v (setR ρ r (ρ r - 1)) pos hnext
    obtain ⟨c1, hc1, he1⟩ := hdec
    obtain ⟨c2, hc2, he2⟩ := ih
    have hset : setR (setR ρ r (ρ r - 1)) r 0 = setR ρ r 0 := by
      funext i; by_cases h : i = r
      · subst h; simp [setR_same]
      · simp [setR_other _ _ h]
    rw [hset] at he2
    refine ⟨c1 + c2 + 4, by omega, ?_⟩
    simpa [zeroReg] using Exec.whileS (by omega : ρ r ≠ 0) he1 he2

/-- 12-register `RM` emitter for `isZeroFamily`:
    - r0 = input `n` (preserved throughout)
    - r1 = `ancillas = n + 3`
    - r2 = `output = 2 * n + 2`
    - r3 = `rCnt` (loop counter)
    - r4 = `rPrev` (AND-chain prev pointer / `notG` dest pointer)
    - r5 = `rAi` (AND-chain input pointer)
    - r6 = `rCur` (AND-chain current pointer)
    - r7 = `rZero` (constant `0`, wire `A = 0`)
    - r8, r9, r10, r11 = scratch `(y, q, b, t)`. -/
private def emitIsZeroA : Stmt 11 :=
  .seq (copy 0 1 8) (.seq (.inc 1) (.seq (.inc 1) (.seq (.inc 1)
    (.seq (copy 0 2 8) (.seq (copy 0 2 8) (.seq (.inc 2) (.seq (.inc 2)
      (emitQHeader 1 2 8 9 10 11))))))))

private def emitIsZeroB1 : Stmt 11 :=
  .seq (copy 0 3 8) (.seq (.inc 3) (emitNotG 3 4 8 9 10 11))

private def emitIsZeroB2 : Stmt 11 :=
  .seq (emitQCNOT 7 4 8 9 10 11) (.seq (copy 0 3 8) (.seq (.inc 5)
    (.seq (copy 0 6 8) (.seq (.inc 6) (.seq (.inc 6)
      (emitAndChainTail 3 4 5 6 8 9 10 11))))))

private def emitIsZeroB : Stmt 11 :=
  .seq emitIsZeroB1 emitIsZeroB2

private def emitIsZeroC : Stmt 11 :=
  .seq (emitQCNOT 4 2 8 9 10 11) (.seq (copy 0 3 8)
    (.seq (emitAndChainTailRev 3 4 5 6 8 9 10 11) (.seq (emitQCNOT 7 4 8 9 10 11)
      (.seq (zeroReg 4) (.seq (copy 0 3 8) (.seq (.inc 3)
        (emitNotG 3 4 8 9 10 11)))))))

private def emitIsZeroFamily : Stmt 11 :=
  .seq emitIsZeroA (.seq emitIsZeroB emitIsZeroC)

private theorem emitIsZeroA_spec (n : Nat) :
    ∃ ρ8 : Regs 11,
      (ρ8 0 = n ∧ ρ8 1 = n + 3 ∧ ρ8 2 = 2 * n + 2 ∧ ρ8 3 = 0 ∧ ρ8 4 = 0 ∧ ρ8 5 = 0 ∧
       ρ8 6 = 0 ∧ ρ8 7 = 0 ∧ ρ8 8 = 0 ∧ ρ8 9 = 0 ∧ ρ8 10 = 0 ∧ ρ8 11 = 0) ∧
      Runs [] emitIsZeroA (regs0 11 n) 0 ρ8 0 (400 * (n + 1) + 400)
        (encodeHeader (n + 3) (2 * n + 2)) := by
  have h1 := copy_spec (w := []) (0 : Fin 12) 1 8 (by decide) (by decide) (by decide) (regs0 11 n) 0 rfl
  generalize hρ1 : setR (regs0 11 n) 1 (regs0 11 n 1 + regs0 11 n 0) = ρ1 at h1
  have h2 := runs_inc (w := []) (1 : Fin 12) ρ1 0
  generalize hρ2 : setR ρ1 1 (ρ1 1 + 1) = ρ2 at h2
  have h3 := runs_inc (w := []) (1 : Fin 12) ρ2 0
  generalize hρ3 : setR ρ2 1 (ρ2 1 + 1) = ρ3 at h3
  have h4 := runs_inc (w := []) (1 : Fin 12) ρ3 0
  generalize hρ4 : setR ρ3 1 (ρ3 1 + 1) = ρ4 at h4
  have hρ4_eq : ρ4 0 = n ∧ ρ4 1 = n + 3 ∧ ρ4 2 = 0 ∧ ρ4 3 = 0 ∧ ρ4 4 = 0 ∧ ρ4 5 = 0 ∧
      ρ4 6 = 0 ∧ ρ4 7 = 0 ∧ ρ4 8 = 0 ∧ ρ4 9 = 0 ∧ ρ4 10 = 0 ∧ ρ4 11 = 0 := by
    rw [← hρ4, ← hρ3, ← hρ2, ← hρ1]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [regs0, setR_same, setR_other]
  rcases hρ4_eq with ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩
  have h5 := copy_spec (w := []) (0 : Fin 12) 2 8 (by decide) (by decide) (by decide) ρ4 0 a8
  generalize hρ5 : setR ρ4 2 (ρ4 2 + ρ4 0) = ρ5 at h5
  have hρ5_8 : ρ5 8 = 0 := by rw [← hρ5, setR_other _ _ (by decide), a8]
  have h6 := copy_spec (w := []) (0 : Fin 12) 2 8 (by decide) (by decide) (by decide) ρ5 0 hρ5_8
  generalize hρ6 : setR ρ5 2 (ρ5 2 + ρ5 0) = ρ6 at h6
  have h7 := runs_inc (w := []) (2 : Fin 12) ρ6 0
  generalize hρ7 : setR ρ6 2 (ρ6 2 + 1) = ρ7 at h7
  have h8 := runs_inc (w := []) (2 : Fin 12) ρ7 0
  generalize hρ8 : setR ρ7 2 (ρ7 2 + 1) = ρ8 at h8
  have hρ8_eq : ρ8 0 = n ∧ ρ8 1 = n + 3 ∧ ρ8 2 = 2 * n + 2 ∧ ρ8 3 = 0 ∧ ρ8 4 = 0 ∧ ρ8 5 = 0 ∧
      ρ8 6 = 0 ∧ ρ8 7 = 0 ∧ ρ8 8 = 0 ∧ ρ8 9 = 0 ∧ ρ8 10 = 0 ∧ ρ8 11 = 0 := by
    rw [← hρ8, ← hρ7, ← hρ6, ← hρ5]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [setR_same, setR_other, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11] <;> omega
  rcases hρ8_eq with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩
  have h9 := emitQHeader_spec (w := []) (1 : Fin 12) 2 8 9 10 11
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ8 0 b8 b9 b10 b11
  rw [b1, b2] at h9
  have h0_0 : regs0 11 n 0 = n := rfl
  have h5_0 : ρ5 0 = n := by rw [← hρ5, setR_other _ _ (by decide), a0]
  exact ⟨ρ8, ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩,
    runs_rw (h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq (h7.seq (h8.seq h9))))))))
      (by omega) (by simp)⟩

private theorem emitIsZeroB1_spec (n : Nat) (ρ8 : Regs 11)
    (b0 : ρ8 0 = n) (b2 : ρ8 2 = 2 * n + 2) (b3 : ρ8 3 = 0) (b4 : ρ8 4 = 0) (b5 : ρ8 5 = 0)
    (b6 : ρ8 6 = 0) (b7 : ρ8 7 = 0) (b8 : ρ8 8 = 0) (b9 : ρ8 9 = 0) (b10 : ρ8 10 = 0) (b11 : ρ8 11 = 0) :
    ∃ ρ12 : Regs 11,
      (ρ12 0 = n ∧ ρ12 2 = 2 * n + 2 ∧ ρ12 3 = 0 ∧ ρ12 4 = n + 1 ∧ ρ12 5 = 0 ∧
       ρ12 6 = 0 ∧ ρ12 7 = 0 ∧ ρ12 8 = 0 ∧ ρ12 9 = 0 ∧ ρ12 10 = 0 ∧ ρ12 11 = 0) ∧
      Runs [] emitIsZeroB1 ρ8 0 ρ12 0 (100 * (n + 1) ^ 2 + 100 * (n + 1) + 50)
        (encodeQuantumGates (compile (n + (n + 3)) (notG 0 (n + 1)))) := by
  have h10 := copy_spec (w := []) (0 : Fin 12) 3 8 (by decide) (by decide) (by decide) ρ8 0 b8
  generalize hρ10 : setR ρ8 3 (ρ8 3 + ρ8 0) = ρ10 at h10
  have h11 := runs_inc (w := []) (3 : Fin 12) ρ10 0
  generalize hρ11 : setR ρ10 3 (ρ10 3 + 1) = ρ11 at h11
  have hρ11_eq : ρ11 0 = n ∧ ρ11 2 = 2 * n + 2 ∧ ρ11 3 = n + 1 ∧ ρ11 4 = 0 ∧ ρ11 5 = 0 ∧
      ρ11 6 = 0 ∧ ρ11 7 = 0 ∧ ρ11 8 = 0 ∧ ρ11 9 = 0 ∧ ρ11 10 = 0 ∧ ρ11 11 = 0 := by
    rw [← hρ11, ← hρ10]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [setR_same, setR_other, b0, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11]
  rcases hρ11_eq with ⟨c0, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩
  have h12 := emitNotG_spec (m := n + (n + 3)) (w := []) (3 : Fin 12) 4 8 9 10 11
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (n + 1) 0 (by omega) ρ11 0 c3 c4 c8 c9 c10 c11
  generalize hρ12 : setR (setR ρ11 4 (0 + (n + 1))) 3 0 = ρ12 at h12
  have hρ12_eq : ρ12 0 = n ∧ ρ12 2 = 2 * n + 2 ∧ ρ12 3 = 0 ∧ ρ12 4 = n + 1 ∧ ρ12 5 = 0 ∧
      ρ12 6 = 0 ∧ ρ12 7 = 0 ∧ ρ12 8 = 0 ∧ ρ12 9 = 0 ∧ ρ12 10 = 0 ∧ ρ12 11 = 0 := by
    rw [← hρ12]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [setR_same, setR_other, c0, c2, c5, c6, c7, c8, c9, c10, c11]
  have hsq2 : (n + 1) * (96 * (0 + (n + 1)) + 17) ≤ 100 * (n + 1) ^ 2 + 20 * (n + 1) := by
    have ha : 96 * (0 + (n + 1)) + 17 ≤ 100 * (n + 1) + 20 := by omega
    have hb : (n + 1) * (96 * (0 + (n + 1)) + 17) ≤ (n + 1) * (100 * (n + 1) + 20) :=
      Nat.mul_le_mul_left _ ha
    have hc : (n + 1) * (100 * (n + 1) + 20) = 100 * (n + 1) ^ 2 + 20 * (n + 1) := by
      rw [Nat.mul_add, Nat.pow_two, Nat.mul_left_comm, Nat.mul_comm (n + 1) 20]
    omega
  exact ⟨ρ12, hρ12_eq,
    runs_rw (h10.seq (h11.seq h12)) (by omega) (by simp)⟩

private theorem emitIsZeroB2_spec (n : Nat) (ρ12 : Regs 11)
    (d0 : ρ12 0 = n) (d2 : ρ12 2 = 2 * n + 2) (d3 : ρ12 3 = 0) (d4 : ρ12 4 = n + 1)
    (d5 : ρ12 5 = 0) (d6 : ρ12 6 = 0) (d7 : ρ12 7 = 0) (d8 : ρ12 8 = 0)
    (d9 : ρ12 9 = 0) (d10 : ρ12 10 = 0) (d11 : ρ12 11 = 0) :
    ∃ ρ19 : Regs 11,
      (ρ19 0 = n ∧ ρ19 2 = 2 * n + 2 ∧ ρ19 3 = 0 ∧ ρ19 4 = 2 * n + 1 ∧ ρ19 5 = n + 1 ∧
       ρ19 6 = 2 * n + 2 ∧ ρ19 7 = 0 ∧ ρ19 8 = 0 ∧ ρ19 9 = 0 ∧ ρ19 10 = 0 ∧ ρ19 11 = 0) ∧
      Runs [] emitIsZeroB2 ρ12 0 ρ19 0 (600 * (n + 1) ^ 2 + 1000 * (n + 1) + 300)
        (encodeQuantumGates (compile (n + (n + 3)) (andChainAux 0 (n + 1) (n + 1)))) := by
  have h13 := emitQCNOT_spec (m := n + (n + 3)) (w := []) (7 : Fin 12) 4 8 9 10 11
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ12 0 d8 d9 d10 d11
    ⟨0, by omega⟩ ⟨n + 1, by omega⟩ (fun e => by have := congrArg Fin.val e; dsimp at this; omega)
    d7 d4
  have h14 := copy_spec (w := []) (0 : Fin 12) 3 8 (by decide) (by decide) (by decide) ρ12 0 d8
  generalize hρ14 : setR ρ12 3 (ρ12 3 + ρ12 0) = ρ14 at h14
  have h15 := runs_inc (w := []) (5 : Fin 12) ρ14 0
  generalize hρ15 : setR ρ14 5 (ρ14 5 + 1) = ρ15 at h15
  have hρ15_8 : ρ15 8 = 0 := by
    rw [← hρ15, setR_other _ _ (by decide), ← hρ14, setR_other _ _ (by decide), d8]
  have h16 := copy_spec (w := []) (0 : Fin 12) 6 8 (by decide) (by decide) (by decide) ρ15 0 hρ15_8
  generalize hρ16 : setR ρ15 6 (ρ15 6 + ρ15 0) = ρ16 at h16
  have h17 := runs_inc (w := []) (6 : Fin 12) ρ16 0
  generalize hρ17 : setR ρ16 6 (ρ16 6 + 1) = ρ17 at h17
  have h18 := runs_inc (w := []) (6 : Fin 12) ρ17 0
  generalize hρ18 : setR ρ17 6 (ρ17 6 + 1) = ρ18 at h18
  have hρ18_eq : ρ18 0 = n ∧ ρ18 2 = 2 * n + 2 ∧ ρ18 3 = n ∧ ρ18 4 = n + 1 ∧ ρ18 5 = 1 ∧
      ρ18 6 = n + 2 ∧ ρ18 7 = 0 ∧ ρ18 8 = 0 ∧ ρ18 9 = 0 ∧ ρ18 10 = 0 ∧ ρ18 11 = 0 := by
    rw [← hρ18, ← hρ17, ← hρ16, ← hρ15, ← hρ14]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [setR_same, setR_other, d0, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11]
  rcases hρ18_eq with ⟨e0, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩
  have h19 := emitAndChainTail_spec (m := n + (n + 3)) (w := []) (3 : Fin 12) 4 5 6 8 9 10 11
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    n 0 (n + 1) 0 (by omega) (by omega) (by omega) (by omega) ρ18 0
    e3 (by omega) (by omega) (by omega) e8 e9 e10 e11
  generalize hρ19 : setR (setR (setR (setR ρ18 4 (n + 1 + 0 + n)) 5 (0 + (0 + 1) + n))
    6 (n + 1 + (0 + 1) + n)) 3 0 = ρ19 at h19
  have hρ19_eq : ρ19 0 = n ∧ ρ19 2 = 2 * n + 2 ∧ ρ19 3 = 0 ∧ ρ19 4 = 2 * n + 1 ∧ ρ19 5 = n + 1 ∧
      ρ19 6 = 2 * n + 2 ∧ ρ19 7 = 0 ∧ ρ19 8 = 0 ∧ ρ19 9 = 0 ∧ ρ19 10 = 0 ∧ ρ19 11 = 0 := by
    rw [← hρ19]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [setR_same, setR_other, e0, e2, e7, e8, e9, e10, e11] <;> omega
  have hsq1 : n * (96 * (n + 1 + 0 + n) + 96 * (0 + (0 + 1) + n) +
      96 * (n + 1 + (0 + 1) + n) + 50) ≤ 600 * (n + 1) ^ 2 + 500 * (n + 1) := by
    have ha : 96 * (n + 1 + 0 + n) + 96 * (0 + (0 + 1) + n) +
        96 * (n + 1 + (0 + 1) + n) + 50 ≤ 600 * (n + 1) := by omega
    have hb : n * (96 * (n + 1 + 0 + n) + 96 * (0 + (0 + 1) + n) +
        96 * (n + 1 + (0 + 1) + n) + 50) ≤ (n + 1) * (600 * (n + 1)) :=
      Nat.mul_le_mul (Nat.le_succ n) ha
    have hc : (n + 1) * (600 * (n + 1)) = 600 * (n + 1) ^ 2 := by
      rw [Nat.pow_two, Nat.mul_left_comm]
    omega
  have h15_0 : ρ15 0 = n := by
    rw [← hρ15, setR_other _ _ (by decide), ← hρ14, setR_other _ _ (by decide), d0]
  have hcomp_cx := (encodeQuantumGates_compile_cx (m := n + (n + 3)) (s := 0) (d := n + 1)
    (by omega) (by omega) (by omega) (andChainTail 0 (n + 1) 0 n)).symm
  exact ⟨ρ19, hρ19_eq,
    runs_rw (h13.seq (h14.seq (h15.seq (h16.seq (h17.seq (h18.seq h19))))))
      (by dsimp only; omega)
      (by
        simp only [List.nil_append]
        rw [hcomp_cx]
        congr 2
        exact (andChainAux_eq_cx_append_tail 0 (n + 1) n).symm)⟩

private theorem emitIsZeroB_spec (n : Nat) (ρ8 : Regs 11)
    (b0 : ρ8 0 = n) (b2 : ρ8 2 = 2 * n + 2) (b3 : ρ8 3 = 0) (b4 : ρ8 4 = 0) (b5 : ρ8 5 = 0)
    (b6 : ρ8 6 = 0) (b7 : ρ8 7 = 0) (b8 : ρ8 8 = 0) (b9 : ρ8 9 = 0) (b10 : ρ8 10 = 0) (b11 : ρ8 11 = 0) :
    ∃ ρ19 : Regs 11,
      (ρ19 0 = n ∧ ρ19 2 = 2 * n + 2 ∧ ρ19 3 = 0 ∧ ρ19 4 = 2 * n + 1 ∧ ρ19 5 = n + 1 ∧
       ρ19 6 = 2 * n + 2 ∧ ρ19 7 = 0 ∧ ρ19 8 = 0 ∧ ρ19 9 = 0 ∧ ρ19 10 = 0 ∧ ρ19 11 = 0) ∧
      Runs [] emitIsZeroB ρ8 0 ρ19 0 (700 * (n + 1) ^ 2 + 1200 * (n + 1) + 400)
        (encodeQuantumGates (compile (n + (n + 3)) (notG 0 (n + 1) ++ andChainAux 0 (n + 1) (n + 1)))) := by
  obtain ⟨ρ12, ⟨d0, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11⟩, hB1⟩ :=
    emitIsZeroB1_spec n ρ8 b0 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
  obtain ⟨ρ19, hρ19, hB2⟩ := emitIsZeroB2_spec n ρ12 d0 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11
  exact ⟨ρ19, hρ19,
    runs_rw (hB1.seq hB2) (by omega) (by rw [← encodeQuantumGates_compile_append])⟩

private theorem emitIsZeroC_spec (n : Nat) (ρ19 : Regs 11)
    (e0 : ρ19 0 = n) (e2 : ρ19 2 = 2 * n + 2) (e3 : ρ19 3 = 0) (e4 : ρ19 4 = 2 * n + 1)
    (e5 : ρ19 5 = n + 1) (e6 : ρ19 6 = 2 * n + 2) (e7 : ρ19 7 = 0) (e8 : ρ19 8 = 0)
    (e9 : ρ19 9 = 0) (e10 : ρ19 10 = 0) (e11 : ρ19 11 = 0) :
    ∃ ρF : Regs 11,
      Runs [] emitIsZeroC ρ19 0 ρF 0 (700 * (n + 1) ^ 2 + 1200 * (n + 1) + 400)
        (encodeQuantumGates (compile (n + (n + 3)) ([.cx (2 * n + 1) (2 * n + 2)] ++
          (andChainAux 0 (n + 1) (n + 1)).reverse ++ notG 0 (n + 1)))) := by
  have h20 := emitQCNOT_spec (m := n + (n + 3)) (w := []) (4 : Fin 12) 2 8 9 10 11
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ19 0 e8 e9 e10 e11
    ⟨2 * n + 1, by omega⟩ ⟨2 * n + 2, by omega⟩
    (fun e => by have := congrArg Fin.val e; dsimp at this; omega) e4 e2
  have h21 := copy_spec (w := []) (0 : Fin 12) 3 8 (by decide) (by decide) (by decide) ρ19 0 e8
  generalize hρ21 : setR ρ19 3 (ρ19 3 + ρ19 0) = ρ21 at h21
  have hρ21_eq : ρ21 0 = n ∧ ρ21 3 = n ∧ ρ21 4 = 2 * n + 1 ∧ ρ21 5 = n + 1 ∧ ρ21 6 = 2 * n + 2 ∧
      ρ21 7 = 0 ∧ ρ21 8 = 0 ∧ ρ21 9 = 0 ∧ ρ21 10 = 0 ∧ ρ21 11 = 0 := by
    rw [← hρ21]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [setR_same, setR_other, e0, e3, e4, e5, e6, e7, e8, e9, e10, e11]
  rcases hρ21_eq with ⟨f0, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩
  have h22 := emitAndChainTailRev_spec (m := n + (n + 3)) (w := []) (3 : Fin 12) 4 5 6 8 9 10 11
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    n 0 (n + 1) 0 (by omega) (by omega) (by omega) (by omega) ρ21 0
    f3 (by omega) (by omega) (by omega) f8 f9 f10 f11
  generalize hρ22 : setR (setR (setR (setR ρ21 4 (n + 1 + 0)) 5 (0 + (0 + 1)))
    6 (n + 1 + (0 + 1))) 3 0 = ρ22 at h22
  have hρ22_eq : ρ22 0 = n ∧ ρ22 3 = 0 ∧ ρ22 4 = n + 1 ∧ ρ22 7 = 0 ∧
      ρ22 8 = 0 ∧ ρ22 9 = 0 ∧ ρ22 10 = 0 ∧ ρ22 11 = 0 := by
    rw [← hρ22]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [setR_same, setR_other, f0, f7, f8, f9, f10, f11]
  rcases hρ22_eq with ⟨g0, g3, g4, g7, g8, g9, g10, g11⟩
  have h23 := emitQCNOT_spec (m := n + (n + 3)) (w := []) (7 : Fin 12) 4 8 9 10 11
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ22 0 g8 g9 g10 g11
    ⟨0, by omega⟩ ⟨n + 1, by omega⟩ (fun e => by have := congrArg Fin.val e; dsimp at this; omega)
    g7 g4
  have h24 := zeroReg_spec (w := []) (4 : Fin 12) (n + 1) ρ22 0 g4
  generalize hρ24 : setR ρ22 4 0 = ρ24 at h24
  have hρ24_8 : ρ24 8 = 0 := by rw [← hρ24, setR_other _ _ (by decide), g8]
  have h25 := copy_spec (w := []) (0 : Fin 12) 3 8 (by decide) (by decide) (by decide) ρ24 0 hρ24_8
  generalize hρ25 : setR ρ24 3 (ρ24 3 + ρ24 0) = ρ25 at h25
  have h26 := runs_inc (w := []) (3 : Fin 12) ρ25 0
  generalize hρ26 : setR ρ25 3 (ρ25 3 + 1) = ρ26 at h26
  have hρ26_eq : ρ26 3 = n + 1 ∧ ρ26 4 = 0 ∧ ρ26 8 = 0 ∧ ρ26 9 = 0 ∧ ρ26 10 = 0 ∧ ρ26 11 = 0 := by
    rw [← hρ26, ← hρ25, ← hρ24]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [setR_same, setR_other, g0, g3, g8, g9, g10, g11]
  rcases hρ26_eq with ⟨k3, k4, k8, k9, k10, k11⟩
  have h27 := emitNotG_spec (m := n + (n + 3)) (w := []) (3 : Fin 12) 4 8 9 10 11
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (n + 1) 0 (by omega) ρ26 0 k3 k4 k8 k9 k10 k11
  have hsq1 : n * (96 * (n + 1 + 0 + n) + 96 * (0 + (0 + 1) + n) +
      96 * (n + 1 + (0 + 1) + n) + 50) ≤ 600 * (n + 1) ^ 2 + 500 * (n + 1) := by
    have ha : 96 * (n + 1 + 0 + n) + 96 * (0 + (0 + 1) + n) +
        96 * (n + 1 + (0 + 1) + n) + 50 ≤ 600 * (n + 1) := by omega
    have hb : n * (96 * (n + 1 + 0 + n) + 96 * (0 + (0 + 1) + n) +
        96 * (n + 1 + (0 + 1) + n) + 50) ≤ (n + 1) * (600 * (n + 1)) :=
      Nat.mul_le_mul (Nat.le_succ n) ha
    have hc : (n + 1) * (600 * (n + 1)) = 600 * (n + 1) ^ 2 := by
      rw [Nat.pow_two, Nat.mul_left_comm]
    omega
  have hsq2 : (n + 1) * (96 * (0 + (n + 1)) + 17) ≤ 100 * (n + 1) ^ 2 + 20 * (n + 1) := by
    have ha : 96 * (0 + (n + 1)) + 17 ≤ 100 * (n + 1) + 20 := by omega
    have hb : (n + 1) * (96 * (0 + (n + 1)) + 17) ≤ (n + 1) * (100 * (n + 1) + 20) :=
      Nat.mul_le_mul_left _ ha
    have hc : (n + 1) * (100 * (n + 1) + 20) = 100 * (n + 1) ^ 2 + 20 * (n + 1) := by
      rw [Nat.mul_add, Nat.pow_two, Nat.mul_left_comm, Nat.mul_comm (n + 1) 20]
    omega
  have h24_0 : ρ24 0 = n := by rw [← hρ24, setR_other _ _ (by decide), g0]
  have hcomp1 := encodeQuantumGates_compile_cx (m := n + (n + 3)) (s := 0) (d := n + 1)
    (by omega) (by omega) (by omega) (notG 0 (n + 1))
  have hcomp2 := encodeQuantumGates_compile_cx (m := n + (n + 3)) (s := 2 * n + 1) (d := 2 * n + 2)
    (by omega) (by omega) (by omega) ((andChainAux 0 (n + 1) (n + 1)).reverse ++ notG 0 (n + 1))
  exact ⟨_,
    runs_rw (h20.seq (h21.seq (h22.seq (h23.seq (h24.seq (h25.seq (h26.seq h27)))))))
      (by dsimp only; omega)
      (by
        simp only [List.nil_append, List.append_assoc]
        rw [← hcomp1, ← encodeQuantumGates_compile_append]
        have hrev : andChainTailRev 0 (n + 1) 0 n ++ (AG.cx 0 (n + 1) :: notG 0 (n + 1)) =
            (andChainAux 0 (n + 1) (n + 1)).reverse ++ notG 0 (n + 1) := by
          rw [andChainAux_reverse_eq]; simp [List.append_assoc]
        rw [hrev, ← hcomp2]; rfl)⟩

private theorem hbound_isZero (a b : Nat)
    (h : a ≤ 400 * (b + 1) + 400 +
      (700 * (b + 1) ^ 2 + 1200 * (b + 1) + 400 + (700 * (b + 1) ^ 2 + 1200 * (b + 1) + 400))) :
    a ≤ 2000 * (b + 1) ^ 2 + 3000 * (b + 1) + 1500 := by
  have h1 : 400 * (b + 1) + 400 +
      (700 * (b + 1) ^ 2 + 1200 * (b + 1) + 400 + (700 * (b + 1) ^ 2 + 1200 * (b + 1) + 400)) ≤
      2000 * (b + 1) ^ 2 + 3000 * (b + 1) + 1500 := by
    have hsq : 700 * (b + 1) ^ 2 + 700 * (b + 1) ^ 2 ≤ 2000 * (b + 1) ^ 2 := by
      rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by decide)
    omega
  exact Nat.le_trans h h1

/-- **PROVED.** `isZeroFamily` is P-uniform (`PUniformQuantum`), closing end-to-end `RM` emission
    of a full 5-stage Bennett compute–copy–uncompute `AG` circuit (`notG ++ andChainAux ++ cx ++
    andChainAux.reverse ++ notG`) through `Stage4PolySize.polyTime_of_rm`. -/
theorem isZeroFamily_pUniform : PUniformQuantum isZeroFamily := by
  unfold PUniformQuantum
  refine polyTime_of_rm emitIsZeroFamily
    (fun n => encodeQuantumCircuit (isZeroFamily n))
    (fun n => 2000 * (n + 1) ^ 2 + 3000 * (n + 1) + 1500)
    (by
      refine ⟨7000, 2, fun n => ?_⟩
      have h1 : n + 1 ≤ (n + 1) ^ 2 := by
        rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
      have h2 : 1 ≤ (n + 1) ^ 2 := Nat.le_trans (Nat.succ_pos n) h1
      dsimp only; omega)
    (fun n => ?_)
  obtain ⟨ρ8, ⟨b0, _, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩, hA⟩ := emitIsZeroA_spec n
  obtain ⟨ρ19, ⟨e0, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩, hB⟩ :=
    emitIsZeroB_spec n ρ8 b0 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
  obtain ⟨ρF, hC⟩ := emitIsZeroC_spec n ρ19 e0 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11
  have hAll := hA.seq (hB.seq hC)
  obtain ⟨steps, hsteps, hexec⟩ := hAll
  have hbound : steps ≤ 2000 * (n + 1) ^ 2 + 3000 * (n + 1) + 1500 :=
    hbound_isZero steps n hsteps
  refine ⟨ρF, 0, steps, hbound, ?_⟩
  have hword :
      encodeHeader (n + 3) (2 * n + 2) ++
      (encodeQuantumGates (compile (n + (n + 3)) (notG 0 (n + 1) ++ andChainAux 0 (n + 1) (n + 1))) ++
       encodeQuantumGates (compile (n + (n + 3)) ([.cx (2 * n + 1) (2 * n + 2)] ++
         (andChainAux 0 (n + 1) (n + 1)).reverse ++ notG 0 (n + 1)))) =
      encodeQuantumCircuit (isZeroFamily n) := by
    have hiz : (notG 0 (n + 1) ++ andChainAux 0 (n + 1) (n + 1)) ++
        ([.cx (2 * n + 1) (2 * n + 2)] ++ (andChainAux 0 (n + 1) (n + 1)).reverse ++
          notG 0 (n + 1)) = isZeroG 0 (2 * n + 2) (n + 1) (n + 1) := by
      unfold isZeroG
      simp [List.append_assoc, show n + 1 + n = 2 * n + 1 by omega]
    rw [← encodeQuantumGates_compile_append, hiz]
    rfl
  rw [← hword]
  exact hexec

end PvsBQP.Stage4.RMEmitAnd
