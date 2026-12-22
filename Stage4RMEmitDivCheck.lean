/-
  Stage4RMEmitDivCheck.lean — Full `RM.Stmt` Emitter and `PUniformQuantum` Proof for `divCheckG`

  Proves `divCheckFamily_pUniform : PUniformQuantum divCheckFamily`, emitting the complete
  clean-ancilla reversible divisor-witness verifier
    `Stage4.DivVerify.divCheckG 0 (n + 2) (2 * n + 4) (3 * n + 6) (n + 1) (3 * n + 7)`
  (`dcTotal n = 5 * n ^ 2 + 37 * n + 66` qubits, `dcAnc n = 5 * n ^ 2 + 36 * n + 66`,
  `dcOut n = 3 * n + 6`) in `O(n ^ 4)` register-machine steps.

  Reuses `Stage4RMEmitDivFull` (`zeroReg`, `addIncs`, `addCopies`, `addLin`, `addMulLoop`),
  `Stage4RMEmitAnd` (`emitAndChainTail`, `emitAndChainTailRev`),
  `Stage4RMEmitArith` (`emitAddG`), `Stage4RMEmitDiv` (`emitSelG`), and `Stage4RMEmitAG`.

  Zero `sorry`, zero `admit`, zero `native_decide`.
-/
import Stage4DivVerify
import Stage4RMEmitDivFull
import Stage4RMEmitAnd

namespace PvsBQP.Stage4.RMEmitDivCheck

open PvsBQP
open PvsBQP.RM
open PvsBQP.Stage4
open PvsBQP.Stage4.Arith
open PvsBQP.Stage4.PolySize
open PvsBQP.Stage4.DivVerify
open PvsBQP.Stage4.PostProc
open PvsBQP.Stage4.RMEmit
open PvsBQP.Stage4.RMEmitAG
open PvsBQP.Stage4.RMEmitAnd
open PvsBQP.Stage4.RMEmitArith
open PvsBQP.Stage4.RMEmitDiv
open PvsBQP.Stage4.RMEmitDivFull

/-! ## 1. Local `Runs` combinators and subtraction macros -/

private theorem runs_skip {k : Nat} {w : List OutSym} (ρ : Regs k) (p : Nat) :
    Runs w .skip ρ p ρ p 0 [] := ⟨0, Nat.le_refl _, Exec.skip ρ p⟩

private theorem runs_inc {k : Nat} {w : List OutSym} (r : Fin (k + 1)) (ρ : Regs k) (p : Nat) :
    Runs w (.inc r) ρ p (setR ρ r (ρ r + 1)) p 1 [] := ⟨1, Nat.le_refl _, Exec.inc r ρ p⟩

private theorem runs_dec {k : Nat} {w : List OutSym} (r : Fin (k + 1)) (ρ : Regs k) (p : Nat) :
    Runs w (.dec r) ρ p (setR ρ r (ρ r - 1)) p 2 [] := ⟨2, Nat.le_refl _, Exec.dec r ρ p⟩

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

/-- Decrement register `r` by constant `d` in `2 * d` steps. -/
def subIncs {k : Nat} (r : Fin (k + 1)) : Nat → Stmt k
  | 0 => .skip
  | d + 1 => .seq (subIncs r d) (.dec r)

theorem subIncs_spec {k : Nat} {w : List OutSym} (r : Fin (k + 1)) :
    ∀ (d : Nat) (ρ : Regs k) (pos : Nat),
      Runs w (subIncs r d) ρ pos (setR ρ r (ρ r - d)) pos (2 * d) []
  | 0, ρ, pos => by
    have hρ : setR ρ r (ρ r - 0) = ρ := by
      funext i; by_cases h : i = r
      · subst h; simp [setR_same]
      · rw [setR_other _ _ h]
    rw [hρ]; exact runs_skip ρ pos
  | d + 1, ρ, pos => by
    have h1 := subIncs_spec (w := w) r d ρ pos
    have h2 := runs_dec (w := w) r (setR ρ r (ρ r - d)) pos
    have hset : setR (setR ρ r (ρ r - d)) r (setR ρ r (ρ r - d) r - 1) = setR ρ r (ρ r - (d + 1)) := by
      funext i; by_cases h : i = r
      · subst h; simp [setR_same]; omega
      · simp [setR_other _ _ h]
    rw [hset] at h2
    simpa [subIncs] using runs_mono (by omega) (runs_seq h1 h2)

/-- Subtract `ρ src` from `dst`, preserving `src` and leaving `tmp = 0` (assuming `ρ tmp = 0`). -/
def subCopy {k : Nat} (src dst tmp : Fin (k + 1)) : Stmt k :=
  .seq (.whileNZ src (.seq (.dec src) (.seq (.dec dst) (.inc tmp))))
       (.whileNZ tmp (.seq (.dec tmp) (.inc src)))

private theorem subMoveLoop_spec {k : Nat} {w : List OutSym} (src dst tmp : Fin (k + 1))
    (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp) :
    ∀ (v : Nat) (ρ : Regs k) (pos : Nat), ρ src = v →
      Runs w (.whileNZ src (.seq (.dec src) (.seq (.dec dst) (.inc tmp)))) ρ pos
        (setR (setR (setR ρ src 0) dst (ρ dst - v)) tmp (ρ tmp + v)) pos (9 * v + 2) []
  | 0, ρ, pos, hv => by
    have hρ : setR (setR (setR ρ src 0) dst (ρ dst - 0)) tmp (ρ tmp + 0) = ρ := by
      funext i
      by_cases ht : i = tmp
      · subst ht; simp [setR_same]
      · rw [setR_other _ _ ht]
        by_cases hd : i = dst
        · subst hd; simp [setR_same]
        · rw [setR_other _ _ hd]
          by_cases hs : i = src
          · subst hs; simp [setR_same, hv]
          · rw [setR_other _ _ hs]
    rw [hρ]; exact ⟨2, by omega, Exec.whileZ hv⟩
  | v + 1, ρ, pos, hv => by
    have h1 := runs_dec (w := w) src ρ pos
    have h2 := runs_dec (w := w) dst (setR ρ src (ρ src - 1)) pos
    have h3 := runs_inc (w := w) tmp (setR (setR ρ src (ρ src - 1)) dst (setR ρ src (ρ src - 1) dst - 1)) pos
    have hbody := runs_seq h1 (runs_seq h2 h3)
    set ρ1 := setR (setR (setR ρ src (ρ src - 1)) dst (setR ρ src (ρ src - 1) dst - 1)) tmp
      (setR (setR ρ src (ρ src - 1)) dst (setR ρ src (ρ src - 1) dst - 1) tmp + 1)
    have hs1 : ρ1 src = v := by simp [ρ1, setR_other _ _ hst, setR_other _ _ hsd, setR_same, hv]
    have ih := subMoveLoop_spec (w := w) src dst tmp hsd hst hdt v ρ1 pos hs1
    obtain ⟨c1, hc1, he1⟩ := hbody
    obtain ⟨c2, hc2, he2⟩ := ih
    have hfin : setR (setR (setR ρ1 src 0) dst (ρ1 dst - v)) tmp (ρ1 tmp + v) =
        setR (setR (setR ρ src 0) dst (ρ dst - (v + 1))) tmp (ρ tmp + (v + 1)) := by
      funext i
      by_cases ht : i = tmp
      · subst ht
        simp [ρ1, setR_same, setR_other _ _ hdt.symm, setR_other _ _ hst.symm]; omega
      · rw [setR_other _ _ ht, setR_other _ _ ht]
        by_cases hd : i = dst
        · subst hd
          simp [ρ1, setR_other _ _ hdt, setR_same, setR_other _ _ hsd.symm]; omega
        · rw [setR_other _ _ hd, setR_other _ _ hd]
          by_cases hs : i = src
          · subst hs; simp [setR_same]
          · simp [ρ1, setR_other _ _ ht, setR_other _ _ hd, setR_other _ _ hs]
    rw [hfin] at he2
    exact ⟨c1 + c2 + 4, by omega, Exec.whileS (by omega : ρ src ≠ 0) he1 he2⟩

private theorem moveBackLoop_spec {k : Nat} {w : List OutSym} (tmp src : Fin (k + 1)) (hts : tmp ≠ src) :
    ∀ (v : Nat) (ρ : Regs k) (pos : Nat), ρ tmp = v →
      Runs w (.whileNZ tmp (.seq (.dec tmp) (.inc src))) ρ pos
        (setR (setR ρ tmp 0) src (ρ src + v)) pos (7 * v + 2) []
  | 0, ρ, pos, hv => by
    have hρ : setR (setR ρ tmp 0) src (ρ src + 0) = ρ := by
      funext i; by_cases hs : i = src
      · subst hs; simp [setR_same]
      · rw [setR_other _ _ hs]
        by_cases ht : i = tmp
        · subst ht; simp [setR_same, hv]
        · rw [setR_other _ _ ht]
    rw [hρ]; exact ⟨2, by omega, Exec.whileZ hv⟩
  | v + 1, ρ, pos, hv => by
    have h1 := runs_dec (w := w) tmp ρ pos
    have h2 := runs_inc (w := w) src (setR ρ tmp (ρ tmp - 1)) pos
    have hbody := runs_seq h1 h2
    set ρ1 := setR (setR ρ tmp (ρ tmp - 1)) src (setR ρ tmp (ρ tmp - 1) src + 1)
    have ht1 : ρ1 tmp = v := by simp [ρ1, setR_other _ _ hts, setR_same, hv]
    have ih := moveBackLoop_spec (w := w) tmp src hts v ρ1 pos ht1
    obtain ⟨c1, hc1, he1⟩ := hbody
    obtain ⟨c2, hc2, he2⟩ := ih
    have hfin : setR (setR ρ1 tmp 0) src (ρ1 src + v) = setR (setR ρ tmp 0) src (ρ src + (v + 1)) := by
      funext i
      by_cases hs : i = src
      · subst hs; simp [ρ1, setR_same, setR_other _ _ hts.symm]; omega
      · rw [setR_other _ _ hs, setR_other _ _ hs]
        by_cases ht : i = tmp
        · subst ht; simp [setR_same]
        · simp [ρ1, setR_other _ _ hs, setR_other _ _ ht]
    rw [hfin] at he2
    exact ⟨c1 + c2 + 4, by omega, Exec.whileS (by omega : ρ tmp ≠ 0) he1 he2⟩

theorem subCopy_spec {k : Nat} {w : List OutSym} (src dst tmp : Fin (k + 1))
    (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp)
    (ρ : Regs k) (pos : Nat) (ht0 : ρ tmp = 0) :
    Runs w (subCopy src dst tmp) ρ pos (setR ρ dst (ρ dst - ρ src)) pos (16 * ρ src + 4) [] := by
  have h1 := subMoveLoop_spec (w := w) src dst tmp hsd hst hdt (ρ src) ρ pos rfl
  set ρ1 := setR (setR (setR ρ src 0) dst (ρ dst - ρ src)) tmp (ρ tmp + ρ src)
  have ht1 : ρ1 tmp = ρ src := by simp [ρ1, setR_same, ht0]
  have h2 := moveBackLoop_spec (w := w) tmp src hst.symm (ρ src) ρ1 pos ht1
  have hfin : setR (setR ρ1 tmp 0) src (ρ1 src + ρ src) = setR ρ dst (ρ dst - ρ src) := by
    funext i
    by_cases hs : i = src
    · subst hs
      simp [ρ1, setR_same, setR_other _ _ hst, setR_other _ _ hsd]
    · rw [setR_other _ _ hs]
      by_cases ht : i = tmp
      · subst ht; simp [setR_same, setR_other _ _ hdt.symm, ht0]
      · rw [setR_other _ _ ht]
        by_cases hd : i = dst
        · subst hd; simp [ρ1, setR_other _ _ hdt, setR_same]
        · simp [ρ1, setR_other _ _ ht, setR_other _ _ hd, setR_other _ _ hs]
  rw [hfin] at h2
  simpa [subCopy] using runs_mono (by omega) (runs_seq h1 h2)

/-- Subtract `c` copies of `src` from `dst`, preserving `src` and `tmp = 0`. -/
def subCopies {k : Nat} (src dst tmp : Fin (k + 1)) : Nat → Stmt k
  | 0 => .skip
  | c + 1 => .seq (subCopies src dst tmp c) (subCopy src dst tmp)

theorem subCopies_spec {k : Nat} {w : List OutSym} (src dst tmp : Fin (k + 1))
    (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp) :
    ∀ (c : Nat) (ρ : Regs k) (pos : Nat), ρ tmp = 0 →
      Runs w (subCopies src dst tmp c) ρ pos (setR ρ dst (ρ dst - c * ρ src)) pos
        (c * (16 * ρ src + 4)) []
  | 0, ρ, pos, _ => by
    have hρ : setR ρ dst (ρ dst - 0 * ρ src) = ρ := by
      funext i; by_cases h : i = dst
      · subst h; simp [setR_same]
      · rw [setR_other _ _ h]
    rw [hρ]; simpa [subCopies] using runs_skip (w := w) ρ pos
  | c + 1, ρ, pos, ht0 => by
    have h1 := subCopies_spec (w := w) src dst tmp hsd hst hdt c ρ pos ht0
    set ρ1 := setR ρ dst (ρ dst - c * ρ src)
    have ht1 : ρ1 tmp = 0 := by simp [ρ1, setR_other _ _ hdt.symm, ht0]
    have hs1 : ρ1 src = ρ src := by simp [ρ1, setR_other _ _ hsd]
    have h2 := subCopy_spec (w := w) src dst tmp hsd hst hdt ρ1 pos ht1
    rw [hs1] at h2
    have hfin : setR ρ1 dst (ρ1 dst - ρ src) = setR ρ dst (ρ dst - (c + 1) * ρ src) := by
      funext i; by_cases h : i = dst
      · subst h; simp [ρ1, setR_same]; rw [Nat.add_mul, Nat.one_mul]; omega
      · simp [ρ1, setR_other _ _ h]
    rw [hfin] at h2
    have hmul : (c + 1) * (16 * ρ src + 4) = c * (16 * ρ src + 4) + (16 * ρ src + 4) := by
      rw [Nat.add_mul, Nat.one_mul]
    have hseq := runs_seq h1 h2
    simp only [List.nil_append] at hseq
    simpa [subCopies, hmul] using hseq

/-! ## 2. Reverse-direction primitive loop emitters -/

private theorem notG_snoc (d : Nat) : ∀ cnt, notG d (cnt + 1) = notG d cnt ++ [AG.x (d + cnt)]
  | 0 => rfl
  | c + 1 => by
      show AG.x d :: notG (d + 1) (c + 1) = AG.x d :: (notG (d + 1) c ++ [AG.x (d + (c + 1))])
      rw [notG_snoc (d + 1) c]
      have h : d + 1 + c = d + (c + 1) := by omega
      rw [h]

private theorem copyG_snoc (s d : Nat) :
    ∀ cnt, copyG s d (cnt + 1) = copyG s d cnt ++ [AG.cx (s + cnt) (d + cnt)]
  | 0 => rfl
  | c + 1 => by
      show AG.cx s d :: copyG (s + 1) (d + 1) (c + 1) =
           AG.cx s d :: (copyG (s + 1) (d + 1) c ++ [AG.cx (s + (c + 1)) (d + (c + 1))])
      rw [copyG_snoc (s + 1) (d + 1) c]
      have h1 : s + 1 + c = s + (c + 1) := by omega
      have h2 : d + 1 + c = d + (c + 1) := by omega
      rw [h1, h2]

private theorem ccopyG_snoc (z s d : Nat) :
    ∀ cnt, ccopyG z s d (cnt + 1) = ccopyG z s d cnt ++ [AG.ccx z (s + cnt) (d + cnt)]
  | 0 => rfl
  | c + 1 => by
      show AG.ccx z s d :: ccopyG z (s + 1) (d + 1) (c + 1) =
           AG.ccx z s d :: (ccopyG z (s + 1) (d + 1) c ++ [AG.ccx z (s + (c + 1)) (d + (c + 1))])
      rw [ccopyG_snoc z (s + 1) (d + 1) c]
      have h1 : s + 1 + c = s + (c + 1) := by omega
      have h2 : d + 1 + c = d + (c + 1) := by omega
      rw [h1, h2]

private theorem addG_snoc (a b0 c s : Nat) :
    ∀ cnt, addG a b0 c s (cnt + 1) =
      addG a b0 c s cnt ++
        [AG.cx (a + cnt) (s + cnt), AG.cx (b0 + cnt) (s + cnt), AG.cx (c + cnt) (s + cnt),
         AG.ccx (a + cnt) (b0 + cnt) (c + 1 + cnt), AG.ccx (a + cnt) (c + cnt) (c + 1 + cnt),
         AG.ccx (b0 + cnt) (c + cnt) (c + 1 + cnt)]
  | 0 => by simp [addG]
  | k + 1 => by
      show [AG.cx a s, AG.cx b0 s, AG.cx c s, AG.ccx a b0 (c + 1), AG.ccx a c (c + 1), AG.ccx b0 c (c + 1)] ++
           addG (a + 1) (b0 + 1) (c + 1) (s + 1) (k + 1) =
           ([AG.cx a s, AG.cx b0 s, AG.cx c s, AG.ccx a b0 (c + 1), AG.ccx a c (c + 1), AG.ccx b0 c (c + 1)] ++
            addG (a + 1) (b0 + 1) (c + 1) (s + 1) k) ++ _
      rw [addG_snoc (a + 1) (b0 + 1) (c + 1) (s + 1) k, List.append_assoc]
      have h1 : a + 1 + k = a + (k + 1) := by omega
      have h2 : b0 + 1 + k = b0 + (k + 1) := by omega
      have h3 : c + 1 + k = c + (k + 1) := by omega
      have h4 : c + 1 + 1 + k = c + 1 + (k + 1) := by omega
      have h5 : s + 1 + k = s + (k + 1) := by omega
      rw [h1, h2, h3, h4, h5]

/-- Emit `(notG d cnt).reverse`: starts with `ρ rCnt = cnt`, `ρ rD = d + cnt`,
    decrements `rD` before each `.x` gate, ends with `rCnt = 0, rD = d`. -/
def emitNotGRev {k : Nat} (rCnt rD y q b t : Fin (k + 1)) : Stmt k :=
  .whileNZ rCnt (.seq (.dec rD) (.seq (emitQX rD y q b t) (.dec rCnt)))

theorem emitNotGRev_spec {k m : Nat} {w : List OutSym} (rCnt rD y q b t : Fin (k + 1))
    (hCD : rCnt ≠ rD) (hCy : rCnt ≠ y) (hCq : rCnt ≠ q) (hCb : rCnt ≠ b) (hCt : rCnt ≠ t)
    (hDy : rD ≠ y) (hDq : rD ≠ q) (hDb : rD ≠ b) (hDt : rD ≠ t)
    (hyq : y ≠ q) (hyb : y ≠ b) (hyt : y ≠ t) (hqb : q ≠ b) :
    ∀ (cnt d : Nat) (_hdm : d + cnt ≤ m) (ρ : Regs k) (pos : Nat),
      ρ rCnt = cnt → ρ rD = d + cnt →
      ρ y = 0 → ρ q = 0 → ρ b = 0 → ρ t = 0 →
      Runs w (emitNotGRev rCnt rD y q b t) ρ pos
        (setR (setR ρ rCnt 0) rD d) pos
        (cnt * (96 * (d + cnt) + 30) + 2)
        (encodeQuantumGates (compile m (notG d cnt).reverse))
  | 0, d, _, ρ, pos, hC, hD, _, _, _, _ => by
    have hρ : setR (setR ρ rCnt 0) rD d = ρ := by
      funext i
      by_cases h1 : i = rD
      · subst h1; simp [setR_same, hD]
      · rw [setR_other _ _ h1]
        by_cases h2 : i = rCnt
        · subst h2; simp [setR_same, hC]
        · rw [setR_other _ _ h2]
    rw [hρ]
    exact ⟨2, by omega, by simpa [emitNotGRev, notG, compile, encodeQuantumGates] using Exec.whileZ (w := w) hC⟩
  | cnt + 1, d, hdm, ρ, pos, hC, hD, hy, hq, hb, ht => by
    have hrev_eq : (notG d (cnt + 1)).reverse = AG.x (d + cnt) :: (notG d cnt).reverse := by
      rw [notG_snoc d cnt, List.reverse_append]; rfl
    have hdecD := runs_dec (w := w) rD ρ pos
    set ρ1 := setR ρ rD (ρ rD - 1)
    have hD1 : ρ1 rD = d + cnt := by simp [ρ1, setR_same, hD]
    have hqx := emitQX_spec (m := m) (w := w) rD y q b t hDy hDt hyq hyb hyt hqb
      ρ1 pos (by simp [ρ1, setR_other _ _ hDy.symm, hy])
      (by simp [ρ1, setR_other _ _ hDq.symm, hq])
      (by simp [ρ1, setR_other _ _ hDb.symm, hb])
      (by simp [ρ1, setR_other _ _ hDt.symm, ht])
      ⟨d + cnt, by omega⟩ hD1
    have hdecC := runs_dec (w := w) rCnt ρ1 pos
    have hbody := runs_seq hdecD (runs_seq hqx hdecC)
    set ρ2 := setR ρ1 rCnt (ρ1 rCnt - 1)
    have hC2 : ρ2 rCnt = cnt := by simp [ρ2, ρ1, setR_same, setR_other _ _ hCD, hC]
    have hD2 : ρ2 rD = d + cnt := by simp [ρ2, setR_other _ _ hCD.symm, hD1]
    have ih := emitNotGRev_spec (m := m) (w := w) rCnt rD y q b t hCD hCy hCq hCb hCt hDy hDq hDb hDt hyq hyb hyt hqb
      cnt d (by omega) ρ2 pos hC2 hD2
      (by simp [ρ2, ρ1, setR_other _ _ hCy.symm, setR_other _ _ hDy.symm, hy])
      (by simp [ρ2, ρ1, setR_other _ _ hCq.symm, setR_other _ _ hDq.symm, hq])
      (by simp [ρ2, ρ1, setR_other _ _ hCb.symm, setR_other _ _ hDb.symm, hb])
      (by simp [ρ2, ρ1, setR_other _ _ hCt.symm, setR_other _ _ hDt.symm, ht])
    obtain ⟨c1, hc1, he1⟩ := hbody
    obtain ⟨c2, hc2, he2⟩ := ih
    have hfin : setR (setR ρ2 rCnt 0) rD d = setR (setR ρ rCnt 0) rD d := by
      funext i
      by_cases h1 : i = rD
      · subst h1; simp [setR_same]
      · rw [setR_other _ _ h1, setR_other _ _ h1]
        by_cases h2 : i = rCnt
        · subst h2; simp [setR_same]
        · simp [ρ2, ρ1, setR_other _ _ h1, setR_other _ _ h2]
    rw [hfin] at he2
    have hout : ([] ++ (encodeQuantumGate (QGate.x (m := m) ⟨d + cnt, by omega⟩) ++ [])) ++
        encodeQuantumGates (compile m (notG d cnt).reverse) =
        encodeQuantumGates (compile m (notG d (cnt + 1)).reverse) := by
      rw [hrev_eq]
      simp only [List.nil_append, List.append_nil]
      exact (encodeQuantumGates_compile_x (m := m) (d := d + cnt) (by omega) (notG d cnt).reverse).symm
    have hstep : c1 + c2 + 4 ≤ (cnt + 1) * (96 * (d + (cnt + 1)) + 30) + 2 := by
      have hle : cnt * (96 * (d + cnt) + 30) ≤ cnt * (96 * (d + (cnt + 1)) + 30) :=
        Nat.mul_le_mul_left cnt (by omega)
      rw [Nat.add_mul, Nat.one_mul]; omega
    refine ⟨c1 + c2 + 4, hstep, ?_⟩
    rw [← hout]
    exact Exec.whileS (by omega : ρ rCnt ≠ 0) he1 he2

/-- Emit `(copyG s d cnt).reverse`: starts with `ρ rCnt = cnt`, `ρ rS = s + cnt`, `ρ rD = d + cnt`,
    decrements `rS, rD` before each `.cx` gate, ends with `rCnt = 0, rS = s, rD = d`. -/
def emitCopyGRev {k : Nat} (rCnt rS rD y q b t : Fin (k + 1)) : Stmt k :=
  .whileNZ rCnt (.seq (.dec rS) (.seq (.dec rD) (.seq (emitQCNOT rS rD y q b t) (.dec rCnt))))

theorem emitCopyGRev_spec {k m : Nat} {w : List OutSym} (rCnt rS rD y q b t : Fin (k + 1))
    (hCS : rCnt ≠ rS) (hCD : rCnt ≠ rD) (hCy : rCnt ≠ y) (hCq : rCnt ≠ q) (hCb : rCnt ≠ b) (hCt : rCnt ≠ t)
    (hSD : rS ≠ rD) (hSy : rS ≠ y) (hSq : rS ≠ q) (hSb : rS ≠ b) (hSt : rS ≠ t)
    (hDy : rD ≠ y) (hDq : rD ≠ q) (hDb : rD ≠ b) (hDt : rD ≠ t)
    (hyq : y ≠ q) (hyb : y ≠ b) (hyt : y ≠ t) (hqb : q ≠ b) :
    ∀ (cnt s d : Nat) (_hsm : s + cnt ≤ m) (_hdm : d + cnt ≤ m) (_hsd : s ≠ d) (ρ : Regs k) (pos : Nat),
      ρ rCnt = cnt → ρ rS = s + cnt → ρ rD = d + cnt →
      ρ y = 0 → ρ q = 0 → ρ b = 0 → ρ t = 0 →
      Runs w (emitCopyGRev rCnt rS rD y q b t) ρ pos
        (setR (setR (setR ρ rCnt 0) rS s) rD d) pos
        (cnt * (96 * (s + cnt) + 96 * (d + cnt) + 40) + 2)
        (encodeQuantumGates (compile m (copyG s d cnt).reverse))
  | 0, s, d, _, _, _, ρ, pos, hC, hS, hD, _, _, _, _ => by
    have hρ : setR (setR (setR ρ rCnt 0) rS s) rD d = ρ := by
      funext i
      by_cases h1 : i = rD
      · subst h1; simp [setR_same, hD]
      · rw [setR_other _ _ h1]
        by_cases h2 : i = rS
        · subst h2; simp [setR_same, hS]
        · rw [setR_other _ _ h2]
          by_cases h3 : i = rCnt
          · subst h3; simp [setR_same, hC]
          · rw [setR_other _ _ h3]
    rw [hρ]
    exact ⟨2, by omega, by simpa [emitCopyGRev, copyG, compile, encodeQuantumGates] using Exec.whileZ (w := w) hC⟩
  | cnt + 1, s, d, hsm, hdm, hsd, ρ, pos, hC, hS, hD, hy, hq, hb, ht => by
    have hrev_eq : (copyG s d (cnt + 1)).reverse = AG.cx (s + cnt) (d + cnt) :: (copyG s d cnt).reverse := by
      rw [copyG_snoc s d cnt, List.reverse_append]; rfl
    have hdecS := runs_dec (w := w) rS ρ pos
    have hdecD := runs_dec (w := w) rD (setR ρ rS (ρ rS - 1)) pos
    set ρ1 := setR (setR ρ rS (ρ rS - 1)) rD (setR ρ rS (ρ rS - 1) rD - 1)
    have hS1 : ρ1 rS = s + cnt := by simp [ρ1, setR_other _ _ hSD, setR_same, hS]
    have hD1 : ρ1 rD = d + cnt := by simp [ρ1, setR_same, setR_other _ _ hSD.symm, hD]
    have hne : s + cnt ≠ d + cnt := by omega
    have hcx := emitQCNOT_spec (m := m) (w := w) rS rD y q b t hSy hSt hDy hDt hyq hyb hyt hqb
      ρ1 pos (by simp [ρ1, setR_other _ _ hDy.symm, setR_other _ _ hSy.symm, hy])
      (by simp [ρ1, setR_other _ _ hDq.symm, setR_other _ _ hSq.symm, hq])
      (by simp [ρ1, setR_other _ _ hDb.symm, setR_other _ _ hSb.symm, hb])
      (by simp [ρ1, setR_other _ _ hDt.symm, setR_other _ _ hSt.symm, ht])
      ⟨s + cnt, by omega⟩ ⟨d + cnt, by omega⟩ (fun e => hne (congrArg Fin.val e)) hS1 hD1
    have hdecC := runs_dec (w := w) rCnt ρ1 pos
    have hbody := runs_seq hdecS (runs_seq hdecD (runs_seq hcx hdecC))
    set ρ2 := setR ρ1 rCnt (ρ1 rCnt - 1)
    have hC2 : ρ2 rCnt = cnt := by simp [ρ2, ρ1, setR_same, setR_other _ _ hCD, setR_other _ _ hCS, hC]
    have hS2 : ρ2 rS = s + cnt := by simp [ρ2, setR_other _ _ hCS.symm, hS1]
    have hD2 : ρ2 rD = d + cnt := by simp [ρ2, setR_other _ _ hCD.symm, hD1]
    have ih := emitCopyGRev_spec (m := m) (w := w) rCnt rS rD y q b t hCS hCD hCy hCq hCb hCt hSD hSy hSq hSb hSt
      hDy hDq hDb hDt hyq hyb hyt hqb cnt s d (by omega) (by omega) hsd ρ2 pos hC2 hS2 hD2
      (by simp [ρ2, ρ1, setR_other _ _ hCy.symm, setR_other _ _ hDy.symm, setR_other _ _ hSy.symm, hy])
      (by simp [ρ2, ρ1, setR_other _ _ hCq.symm, setR_other _ _ hDq.symm, setR_other _ _ hSq.symm, hq])
      (by simp [ρ2, ρ1, setR_other _ _ hCb.symm, setR_other _ _ hDb.symm, setR_other _ _ hSb.symm, hb])
      (by simp [ρ2, ρ1, setR_other _ _ hCt.symm, setR_other _ _ hDt.symm, setR_other _ _ hSt.symm, ht])
    obtain ⟨c1, hc1, he1⟩ := hbody
    obtain ⟨c2, hc2, he2⟩ := ih
    have hfin : setR (setR (setR ρ2 rCnt 0) rS s) rD d = setR (setR (setR ρ rCnt 0) rS s) rD d := by
      funext i
      by_cases h1 : i = rD
      · subst h1; simp [setR_same]
      · rw [setR_other _ _ h1, setR_other _ _ h1]
        by_cases h2 : i = rS
        · subst h2; simp [setR_same]
        · rw [setR_other _ _ h2, setR_other _ _ h2]
          by_cases h3 : i = rCnt
          · subst h3; simp [setR_same]
          · simp [ρ2, ρ1, setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3]
    rw [hfin] at he2
    have hout : ([] ++ ([] ++ (encodeQuantumGate (QGate.cnot (m := m) ⟨s + cnt, by omega⟩ ⟨d + cnt, by omega⟩ (fun e => hne (congrArg Fin.val e))) ++ []))) ++
        encodeQuantumGates (compile m (copyG s d cnt).reverse) =
        encodeQuantumGates (compile m (copyG s d (cnt + 1)).reverse) := by
      rw [hrev_eq]
      simp only [List.nil_append, List.append_nil]
      exact (encodeQuantumGates_compile_cx (m := m) (s := s + cnt) (d := d + cnt)
        (by omega) (by omega) hne (copyG s d cnt).reverse).symm
    have hstep : c1 + c2 + 4 ≤ (cnt + 1) * (96 * (s + (cnt + 1)) + 96 * (d + (cnt + 1)) + 40) + 2 := by
      have hle : cnt * (96 * (s + cnt) + 96 * (d + cnt) + 40) ≤
          cnt * (96 * (s + (cnt + 1)) + 96 * (d + (cnt + 1)) + 40) :=
        Nat.mul_le_mul_left cnt (by omega)
      rw [Nat.add_mul, Nat.one_mul]; omega
    refine ⟨c1 + c2 + 4, hstep, ?_⟩
    rw [← hout]
    exact Exec.whileS (by omega : ρ rCnt ≠ 0) he1 he2

/-- Emit `(ccopyG z s d cnt).reverse`: starts with `ρ rCnt = cnt`, `ρ rQ = z`, `ρ rS = s + cnt`,
    `ρ rD = d + cnt`, ends with `rCnt = 0, rS = s, rD = d`. -/
def emitCCopyGRev {k : Nat} (rCnt rQ rS rD y q b t : Fin (k + 1)) : Stmt k :=
  .whileNZ rCnt (.seq (.dec rS) (.seq (.dec rD) (.seq (emitQToffoli rQ rS rD y q b t) (.dec rCnt))))

theorem emitCCopyGRev_spec {k m : Nat} {w : List OutSym} (rCnt rQ rS rD y q b t : Fin (k + 1))
    (hCQ : rCnt ≠ rQ) (hCS : rCnt ≠ rS) (hCD : rCnt ≠ rD) (hCy : rCnt ≠ y) (hCq : rCnt ≠ q) (hCb : rCnt ≠ b) (hCt : rCnt ≠ t)
    (hQS : rQ ≠ rS) (hQD : rQ ≠ rD) (hQy : rQ ≠ y) (hQq : rQ ≠ q) (hQb : rQ ≠ b) (hQt : rQ ≠ t)
    (hSD : rS ≠ rD) (hSy : rS ≠ y) (hSq : rS ≠ q) (hSb : rS ≠ b) (hSt : rS ≠ t)
    (hDy : rD ≠ y) (hDq : rD ≠ q) (hDb : rD ≠ b) (hDt : rD ≠ t)
    (hyq : y ≠ q) (hyb : y ≠ b) (hyt : y ≠ t) (hqb : q ≠ b) :
    ∀ (cnt z s d : Nat) (_hzm : z < m) (_hsm : s + cnt ≤ m) (_hdm : d + cnt ≤ m)
      (_hz : z < d ∨ d + cnt ≤ z) (_hsd : s ≠ d) (ρ : Regs k) (pos : Nat),
      ρ rCnt = cnt → ρ rQ = z → ρ rS = s + cnt → ρ rD = d + cnt →
      ρ y = 0 → ρ q = 0 → ρ b = 0 → ρ t = 0 →
      Runs w (emitCCopyGRev rCnt rQ rS rD y q b t) ρ pos
        (setR (setR (setR ρ rCnt 0) rS s) rD d) pos
        (cnt * (96 * z + 96 * (s + cnt) + 96 * (d + cnt) + 50) + 2)
        (encodeQuantumGates (compile m (ccopyG z s d cnt).reverse))
  | 0, z, s, d, _, _, _, _, _, ρ, pos, hC, _, hS, hD, _, _, _, _ => by
    have hρ : setR (setR (setR ρ rCnt 0) rS s) rD d = ρ := by
      funext i
      by_cases h1 : i = rD
      · subst h1; simp [setR_same, hD]
      · rw [setR_other _ _ h1]
        by_cases h2 : i = rS
        · subst h2; simp [setR_same, hS]
        · rw [setR_other _ _ h2]
          by_cases h3 : i = rCnt
          · subst h3; simp [setR_same, hC]
          · rw [setR_other _ _ h3]
    rw [hρ]
    exact ⟨2, by omega, by simpa [emitCCopyGRev, ccopyG, compile, encodeQuantumGates] using Exec.whileZ (w := w) hC⟩
  | cnt + 1, z, s, d, hzm, hsm, hdm, hz, hsd, ρ, pos, hC, hQ, hS, hD, hy, hq, hb, ht => by
    have hrev_eq : (ccopyG z s d (cnt + 1)).reverse = AG.ccx z (s + cnt) (d + cnt) :: (ccopyG z s d cnt).reverse := by
      rw [ccopyG_snoc z s d cnt, List.reverse_append]; rfl
    have hdecS := runs_dec (w := w) rS ρ pos
    have hdecD := runs_dec (w := w) rD (setR ρ rS (ρ rS - 1)) pos
    set ρ1 := setR (setR ρ rS (ρ rS - 1)) rD (setR ρ rS (ρ rS - 1) rD - 1)
    have hQ1 : ρ1 rQ = z := by simp [ρ1, setR_other _ _ hQD, setR_other _ _ hQS, hQ]
    have hS1 : ρ1 rS = s + cnt := by simp [ρ1, setR_other _ _ hSD, setR_same, hS]
    have hD1 : ρ1 rD = d + cnt := by simp [ρ1, setR_same, setR_other _ _ hSD.symm, hD]
    have hne1 : z ≠ d + cnt := by omega
    have hne2 : s + cnt ≠ d + cnt := by omega
    have htof := emitQToffoli_spec (m := m) (w := w) rQ rS rD y q b t
      hQy hQt hSy hSt hDy hDt hyq hyb hyt hqb
      ρ1 pos (by simp [ρ1, setR_other _ _ hDy.symm, setR_other _ _ hSy.symm, hy])
      (by simp [ρ1, setR_other _ _ hDq.symm, setR_other _ _ hSq.symm, hq])
      (by simp [ρ1, setR_other _ _ hDb.symm, setR_other _ _ hSb.symm, hb])
      (by simp [ρ1, setR_other _ _ hDt.symm, setR_other _ _ hSt.symm, ht])
      ⟨z, hzm⟩ ⟨s + cnt, by omega⟩ ⟨d + cnt, by omega⟩
      (fun e => hne1 (congrArg Fin.val e)) (fun e => hne2 (congrArg Fin.val e)) hQ1 hS1 hD1
    have hdecC := runs_dec (w := w) rCnt ρ1 pos
    have hbody := runs_seq hdecS (runs_seq hdecD (runs_seq htof hdecC))
    set ρ2 := setR ρ1 rCnt (ρ1 rCnt - 1)
    have hC2 : ρ2 rCnt = cnt := by simp [ρ2, ρ1, setR_same, setR_other _ _ hCD, setR_other _ _ hCS, hC]
    have hQ2 : ρ2 rQ = z := by simp [ρ2, setR_other _ _ hCQ.symm, hQ1]
    have hS2 : ρ2 rS = s + cnt := by simp [ρ2, setR_other _ _ hCS.symm, hS1]
    have hD2 : ρ2 rD = d + cnt := by simp [ρ2, setR_other _ _ hCD.symm, hD1]
    have ih := emitCCopyGRev_spec (m := m) (w := w) rCnt rQ rS rD y q b t
      hCQ hCS hCD hCy hCq hCb hCt hQS hQD hQy hQq hQb hQt hSD hSy hSq hSb hSt
      hDy hDq hDb hDt hyq hyb hyt hqb cnt z s d hzm (by omega) (by omega) (by omega) hsd ρ2 pos hC2 hQ2 hS2 hD2
      (by simp [ρ2, ρ1, setR_other _ _ hCy.symm, setR_other _ _ hDy.symm, setR_other _ _ hSy.symm, hy])
      (by simp [ρ2, ρ1, setR_other _ _ hCq.symm, setR_other _ _ hDq.symm, setR_other _ _ hSq.symm, hq])
      (by simp [ρ2, ρ1, setR_other _ _ hCb.symm, setR_other _ _ hDb.symm, setR_other _ _ hSb.symm, hb])
      (by simp [ρ2, ρ1, setR_other _ _ hCt.symm, setR_other _ _ hDt.symm, setR_other _ _ hSt.symm, ht])
    obtain ⟨c1, hc1, he1⟩ := hbody
    obtain ⟨c2, hc2, he2⟩ := ih
    have hfin : setR (setR (setR ρ2 rCnt 0) rS s) rD d = setR (setR (setR ρ rCnt 0) rS s) rD d := by
      funext i
      by_cases h1 : i = rD
      · subst h1; simp [setR_same]
      · rw [setR_other _ _ h1, setR_other _ _ h1]
        by_cases h2 : i = rS
        · subst h2; simp [setR_same]
        · rw [setR_other _ _ h2, setR_other _ _ h2]
          by_cases h3 : i = rCnt
          · subst h3; simp [setR_same]
          · simp [ρ2, ρ1, setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3]
    rw [hfin] at he2
    have hout : ([] ++ ([] ++ (encodeQuantumGate (QGate.toffoli (m := m) ⟨z, hzm⟩ ⟨s + cnt, by omega⟩ ⟨d + cnt, by omega⟩ (fun e => hne1 (congrArg Fin.val e)) (fun e => hne2 (congrArg Fin.val e))) ++ []))) ++
        encodeQuantumGates (compile m (ccopyG z s d cnt).reverse) =
        encodeQuantumGates (compile m (ccopyG z s d (cnt + 1)).reverse) := by
      rw [hrev_eq]
      simp only [List.nil_append, List.append_nil]
      exact (encodeQuantumGates_compile_ccx (m := m) (q := z) (s := s + cnt) (d := d + cnt)
        hzm (by omega) (by omega) hne1 hne2 (ccopyG z s d cnt).reverse).symm
    have hstep : c1 + c2 + 4 ≤ (cnt + 1) * (96 * z + 96 * (s + (cnt + 1)) + 96 * (d + (cnt + 1)) + 50) + 2 := by
      have hle : cnt * (96 * z + 96 * (s + cnt) + 96 * (d + cnt) + 50) ≤
          cnt * (96 * z + 96 * (s + (cnt + 1)) + 96 * (d + (cnt + 1)) + 50) :=
        Nat.mul_le_mul_left cnt (by omega)
      rw [Nat.add_mul, Nat.one_mul]; omega
    refine ⟨c1 + c2 + 4, hstep, ?_⟩
    rw [← hout]
    exact Exec.whileS (by omega : ρ rCnt ≠ 0) he1 he2

/-- Emit `(addG a b0 c s cnt).reverse`: starts with `ρ rCnt = cnt`, `ρ rA = a + cnt`,
    `ρ rB = b0 + cnt`, `ρ rC = c + cnt`, `ρ rC1 = c + 1 + cnt`, `ρ rS = s + cnt`,
    decrements all 5 pointers before each reversed 6-gate full-adder, ends at `(0, a, b0, c, c+1, s)`. -/
def emitAddGRev {k : Nat} (rCnt rA rB rC rC1 rS y q b t : Fin (k + 1)) : Stmt k :=
  .whileNZ rCnt
    (.seq (.dec rA) (.seq (.dec rB) (.seq (.dec rC) (.seq (.dec rC1) (.seq (.dec rS)
      (.seq (emitQToffoli rB rC rC1 y q b t)
        (.seq (emitQToffoli rA rC rC1 y q b t)
          (.seq (emitQToffoli rA rB rC1 y q b t)
            (.seq (emitQCNOT rC rS y q b t)
              (.seq (emitQCNOT rB rS y q b t)
                (.seq (emitQCNOT rA rS y q b t) (.dec rCnt))))))))))))

theorem emitAddGRev_spec {k m : Nat} {w : List OutSym}
    (rCnt rA rB rC rC1 rS y q b t : Fin (k + 1))
    (hCA : rCnt ≠ rA) (hCB : rCnt ≠ rB) (hCC : rCnt ≠ rC) (hCC1 : rCnt ≠ rC1) (hCS : rCnt ≠ rS)
    (hCy : rCnt ≠ y) (hCq : rCnt ≠ q) (hCb : rCnt ≠ b) (hCt : rCnt ≠ t)
    (hAB : rA ≠ rB) (hAC : rA ≠ rC) (hAC1 : rA ≠ rC1) (hAS : rA ≠ rS)
    (hAy : rA ≠ y) (hAq : rA ≠ q) (hAb : rA ≠ b) (hAt : rA ≠ t)
    (hBC : rB ≠ rC) (hBC1 : rB ≠ rC1) (hBS : rB ≠ rS)
    (hBy : rB ≠ y) (hBq : rB ≠ q) (hBb : rB ≠ b) (hBt : rB ≠ t)
    (hCC1' : rC ≠ rC1) (hCS' : rC ≠ rS)
    (hC'y : rC ≠ y) (hC'q : rC ≠ q) (hC'b : rC ≠ b) (hC't : rC ≠ t)
    (hC1S : rC1 ≠ rS) (hC1y : rC1 ≠ y) (hC1q : rC1 ≠ q) (hC1b : rC1 ≠ b) (hC1t : rC1 ≠ t)
    (hSy : rS ≠ y) (hSq : rS ≠ q) (hSb : rS ≠ b) (hSt : rS ≠ t)
    (hyq : y ≠ q) (hyb : y ≠ b) (hyt : y ≠ t) (hqb : q ≠ b) :
    ∀ (cnt a b0 c s : Nat)
      (_ham : a + cnt ≤ m) (_hbm : b0 + cnt ≤ m) (_hcm : c + 1 + cnt ≤ m) (_hsm : s + cnt ≤ m)
      (_has : a ≠ s) (_hbs : b0 ≠ s) (_hcs : c ≠ s)
      (_hac1 : a ≠ c + 1) (_hbc1 : b0 ≠ c + 1)
      (ρ : Regs k) (pos : Nat),
      ρ rCnt = cnt → ρ rA = a + cnt → ρ rB = b0 + cnt →
      ρ rC = c + cnt → ρ rC1 = c + 1 + cnt → ρ rS = s + cnt →
      ρ y = 0 → ρ q = 0 → ρ b = 0 → ρ t = 0 →
      Runs w (emitAddGRev rCnt rA rB rC rC1 rS y q b t) ρ pos
        (setR (setR (setR (setR (setR (setR ρ rCnt 0) rA a) rB b0) rC c) rC1 (c + 1)) rS s) pos
        (cnt * (384 * (a + cnt) + 384 * (b0 + cnt) + 672 * (c + 1 + cnt) + 384 * (s + cnt) + 300) + 2)
        (encodeQuantumGates (compile m (addG a b0 c s cnt).reverse))
  | 0, a, b0, c, s, _, _, _, _, _, _, _, _, _, ρ, pos, hCnt, hA, hB, hC, hC1, hS, _, _, _, _ => by
    have hρ : setR (setR (setR (setR (setR (setR ρ rCnt 0) rA a) rB b0) rC c) rC1 (c + 1)) rS s = ρ := by
      funext i
      by_cases h1 : i = rS; · subst h1; simp [setR_same, hS]
      rw [setR_other _ _ h1]
      by_cases h2 : i = rC1; · subst h2; simp [setR_same, hC1]
      rw [setR_other _ _ h2]
      by_cases h3 : i = rC; · subst h3; simp [setR_same, hC]
      rw [setR_other _ _ h3]
      by_cases h4 : i = rB; · subst h4; simp [setR_same, hB]
      rw [setR_other _ _ h4]
      by_cases h5 : i = rA; · subst h5; simp [setR_same, hA]
      rw [setR_other _ _ h5]
      by_cases h6 : i = rCnt; · subst h6; simp [setR_same, hCnt]
      rw [setR_other _ _ h6]
    rw [hρ]
    exact ⟨2, by omega, by simpa [emitAddGRev, addG, compile, encodeQuantumGates] using Exec.whileZ (w := w) hCnt⟩
  | cnt + 1, a, b0, c, s, ham, hbm, hcm, hsm, has, hbs, hcs, hac1, hbc1,
      ρ, pos, hCnt, hA, hB, hC, hC1, hS, hy, hq, hb, ht => by
    have hrev_eq : (addG a b0 c s (cnt + 1)).reverse =
        AG.ccx (b0 + cnt) (c + cnt) (c + 1 + cnt) ::
        AG.ccx (a + cnt) (c + cnt) (c + 1 + cnt) ::
        AG.ccx (a + cnt) (b0 + cnt) (c + 1 + cnt) ::
        AG.cx (c + cnt) (s + cnt) ::
        AG.cx (b0 + cnt) (s + cnt) ::
        AG.cx (a + cnt) (s + cnt) :: (addG a b0 c s cnt).reverse := by
      rw [addG_snoc a b0 c s cnt, List.reverse_append]; rfl
    have hd1 := runs_dec (w := w) rA ρ pos
    set ρa := setR ρ rA (ρ rA - 1)
    have hd2 := runs_dec (w := w) rB ρa pos
    set ρb := setR ρa rB (ρa rB - 1)
    have hd3 := runs_dec (w := w) rC ρb pos
    set ρc := setR ρb rC (ρb rC - 1)
    have hd4 := runs_dec (w := w) rC1 ρc pos
    set ρd := setR ρc rC1 (ρc rC1 - 1)
    have hd5 := runs_dec (w := w) rS ρd pos
    set ρ1 := setR ρd rS (ρd rS - 1)
    have hρ1_other : ∀ r, r ≠ rA → r ≠ rB → r ≠ rC → r ≠ rC1 → r ≠ rS → ρ1 r = ρ r := by
      intro r h1 h2 h3 h4 h5
      simp [ρ1, ρd, ρc, ρb, ρa, setR_other _ _ h5, setR_other _ _ h4, setR_other _ _ h3, setR_other _ _ h2, setR_other _ _ h1]
    have hA1 : ρ1 rA = a + cnt := by
      simp [ρ1, ρd, ρc, ρb, ρa, setR_other _ _ hAS, setR_other _ _ hAC1, setR_other _ _ hAC, setR_other _ _ hAB, setR_same, hA]
    have hB1 : ρ1 rB = b0 + cnt := by
      simp [ρ1, ρd, ρc, ρb, ρa, setR_other _ _ hBS, setR_other _ _ hBC1, setR_other _ _ hBC, setR_same, setR_other _ _ hAB.symm, hB]
    have hC1a : ρ1 rC = c + cnt := by
      simp [ρ1, ρd, ρc, ρb, ρa, setR_other _ _ hCS', setR_other _ _ hCC1', setR_same, setR_other _ _ hBC.symm, setR_other _ _ hAC.symm, hC]
    have hC1v : ρ1 rC1 = c + 1 + cnt := by
      simp [ρ1, ρd, ρc, ρb, ρa, setR_other _ _ hC1S, setR_same, setR_other _ _ hCC1'.symm, setR_other _ _ hBC1.symm, setR_other _ _ hAC1.symm, hC1]
    have hS1 : ρ1 rS = s + cnt := by
      simp [ρ1, ρd, ρc, ρb, ρa, setR_same, setR_other _ _ hC1S.symm, setR_other _ _ hCS'.symm, setR_other _ _ hBS.symm, setR_other _ _ hAS.symm, hS]
    have hy1 : ρ1 y = 0 := by rw [hρ1_other y hAy.symm hBy.symm hC'y.symm hC1y.symm hSy.symm, hy]
    have hq1 : ρ1 q = 0 := by rw [hρ1_other q hAq.symm hBq.symm hC'q.symm hC1q.symm hSq.symm, hq]
    have hb1 : ρ1 b = 0 := by rw [hρ1_other b hAb.symm hBb.symm hC'b.symm hC1b.symm hSb.symm, hb]
    have ht1 : ρ1 t = 0 := by rw [hρ1_other t hAt.symm hBt.symm hC't.symm hC1t.symm hSt.symm, ht]
    have hg1 := emitQToffoli_spec (m := m) (w := w) rB rC rC1 y q b t
      hBy hBt hC'y hC't hC1y hC1t hyq hyb hyt hqb ρ1 pos hy1 hq1 hb1 ht1
      ⟨b0 + cnt, by omega⟩ ⟨c + cnt, by omega⟩ ⟨c + 1 + cnt, by omega⟩
      (fun e => by have := congrArg Fin.val e; dsimp at this; omega) (fun e => by have := congrArg Fin.val e; dsimp at this; omega) hB1 hC1a hC1v
    have hg2 := emitQToffoli_spec (m := m) (w := w) rA rC rC1 y q b t
      hAy hAt hC'y hC't hC1y hC1t hyq hyb hyt hqb ρ1 pos hy1 hq1 hb1 ht1
      ⟨a + cnt, by omega⟩ ⟨c + cnt, by omega⟩ ⟨c + 1 + cnt, by omega⟩
      (fun e => by have := congrArg Fin.val e; dsimp at this; omega) (fun e => by have := congrArg Fin.val e; dsimp at this; omega) hA1 hC1a hC1v
    have hg3 := emitQToffoli_spec (m := m) (w := w) rA rB rC1 y q b t
      hAy hAt hBy hBt hC1y hC1t hyq hyb hyt hqb ρ1 pos hy1 hq1 hb1 ht1
      ⟨a + cnt, by omega⟩ ⟨b0 + cnt, by omega⟩ ⟨c + 1 + cnt, by omega⟩
      (fun e => by have := congrArg Fin.val e; dsimp at this; omega) (fun e => by have := congrArg Fin.val e; dsimp at this; omega) hA1 hB1 hC1v
    have hg4 := emitQCNOT_spec (m := m) (w := w) rC rS y q b t
      hC'y hC't hSy hSt hyq hyb hyt hqb ρ1 pos hy1 hq1 hb1 ht1
      ⟨c + cnt, by omega⟩ ⟨s + cnt, by omega⟩ (fun e => by have := congrArg Fin.val e; dsimp at this; omega) hC1a hS1
    have hg5 := emitQCNOT_spec (m := m) (w := w) rB rS y q b t
      hBy hBt hSy hSt hyq hyb hyt hqb ρ1 pos hy1 hq1 hb1 ht1
      ⟨b0 + cnt, by omega⟩ ⟨s + cnt, by omega⟩ (fun e => by have := congrArg Fin.val e; dsimp at this; omega) hB1 hS1
    have hg6 := emitQCNOT_spec (m := m) (w := w) rA rS y q b t
      hAy hAt hSy hSt hyq hyb hyt hqb ρ1 pos hy1 hq1 hb1 ht1
      ⟨a + cnt, by omega⟩ ⟨s + cnt, by omega⟩ (fun e => by have := congrArg Fin.val e; dsimp at this; omega) hA1 hS1
    have hdC := runs_dec (w := w) rCnt ρ1 pos
    have hbody := runs_seq hd1 (runs_seq hd2 (runs_seq hd3 (runs_seq hd4 (runs_seq hd5
      (runs_seq hg1 (runs_seq hg2 (runs_seq hg3 (runs_seq hg4 (runs_seq hg5 (runs_seq hg6 hdC))))))))))
    set ρ2 := setR ρ1 rCnt (ρ1 rCnt - 1)
    have hCnt2 : ρ2 rCnt = cnt := by
      simp [ρ2, setR_same, hρ1_other rCnt hCA hCB hCC hCC1 hCS, hCnt]
    have ih := emitAddGRev_spec (m := m) (w := w) rCnt rA rB rC rC1 rS y q b t
      hCA hCB hCC hCC1 hCS hCy hCq hCb hCt hAB hAC hAC1 hAS hAy hAq hAb hAt
      hBC hBC1 hBS hBy hBq hBb hBt hCC1' hCS' hC'y hC'q hC'b hC't hC1S hC1y hC1q hC1b hC1t
      hSy hSq hSb hSt hyq hyb hyt hqb cnt a b0 c s (by omega) (by omega) (by omega) (by omega)
      has hbs hcs hac1 hbc1 ρ2 pos hCnt2
      (by simp [ρ2, setR_other _ _ hCA.symm, hA1])
      (by simp [ρ2, setR_other _ _ hCB.symm, hB1])
      (by simp [ρ2, setR_other _ _ hCC.symm, hC1a])
      (by simp [ρ2, setR_other _ _ hCC1.symm, hC1v])
      (by simp [ρ2, setR_other _ _ hCS.symm, hS1])
      (by simp [ρ2, setR_other _ _ hCy.symm, hy1])
      (by simp [ρ2, setR_other _ _ hCq.symm, hq1])
      (by simp [ρ2, setR_other _ _ hCb.symm, hb1])
      (by simp [ρ2, setR_other _ _ hCt.symm, ht1])
    obtain ⟨c1, hc1, he1⟩ := hbody
    obtain ⟨c2, hc2, he2⟩ := ih
    have hfin : setR (setR (setR (setR (setR (setR ρ2 rCnt 0) rA a) rB b0) rC c) rC1 (c + 1)) rS s =
        setR (setR (setR (setR (setR (setR ρ rCnt 0) rA a) rB b0) rC c) rC1 (c + 1)) rS s := by
      funext i
      by_cases h1 : i = rS; · subst h1; simp [setR_same]
      rw [setR_other _ _ h1, setR_other _ _ h1]
      by_cases h2 : i = rC1; · subst h2; simp [setR_same]
      rw [setR_other _ _ h2, setR_other _ _ h2]
      by_cases h3 : i = rC; · subst h3; simp [setR_same]
      rw [setR_other _ _ h3, setR_other _ _ h3]
      by_cases h4 : i = rB; · subst h4; simp [setR_same]
      rw [setR_other _ _ h4, setR_other _ _ h4]
      by_cases h5 : i = rA; · subst h5; simp [setR_same]
      rw [setR_other _ _ h5, setR_other _ _ h5]
      by_cases h6 : i = rCnt; · subst h6; simp [setR_same]
      rw [setR_other _ _ h6, setR_other _ _ h6]
      simp [ρ2, setR_other _ _ h6, hρ1_other i h5 h4 h3 h2 h1]
    rw [hfin] at he2
    have hout :
        ([] ++ ([] ++ ([] ++ ([] ++ ([] ++
          (encodeQuantumGate (QGate.toffoli (m := m) ⟨b0 + cnt, by omega⟩ ⟨c + cnt, by omega⟩ ⟨c + 1 + cnt, by omega⟩ (fun e => by have := congrArg Fin.val e; dsimp at this; omega) (fun e => by have := congrArg Fin.val e; dsimp at this; omega)) ++
          (encodeQuantumGate (QGate.toffoli (m := m) ⟨a + cnt, by omega⟩ ⟨c + cnt, by omega⟩ ⟨c + 1 + cnt, by omega⟩ (fun e => by have := congrArg Fin.val e; dsimp at this; omega) (fun e => by have := congrArg Fin.val e; dsimp at this; omega)) ++
          (encodeQuantumGate (QGate.toffoli (m := m) ⟨a + cnt, by omega⟩ ⟨b0 + cnt, by omega⟩ ⟨c + 1 + cnt, by omega⟩ (fun e => by have := congrArg Fin.val e; dsimp at this; omega) (fun e => by have := congrArg Fin.val e; dsimp at this; omega)) ++
          (encodeQuantumGate (QGate.cnot (m := m) ⟨c + cnt, by omega⟩ ⟨s + cnt, by omega⟩ (fun e => by have := congrArg Fin.val e; dsimp at this; omega)) ++
          (encodeQuantumGate (QGate.cnot (m := m) ⟨b0 + cnt, by omega⟩ ⟨s + cnt, by omega⟩ (fun e => by have := congrArg Fin.val e; dsimp at this; omega)) ++
          (encodeQuantumGate (QGate.cnot (m := m) ⟨a + cnt, by omega⟩ ⟨s + cnt, by omega⟩ (fun e => by have := congrArg Fin.val e; dsimp at this; omega)) ++ []))))))))))) ++
        encodeQuantumGates (compile m (addG a b0 c s cnt).reverse) =
        encodeQuantumGates (compile m (addG a b0 c s (cnt + 1)).reverse) := by
      rw [hrev_eq]
      simp only [List.nil_append, List.append_nil, List.append_assoc]
      rw [encodeQuantumGates_compile_ccx (by omega) (by omega) (by omega) (by omega) (by omega)]
      rw [encodeQuantumGates_compile_ccx (by omega) (by omega) (by omega) (by omega) (by omega)]
      rw [encodeQuantumGates_compile_ccx (by omega) (by omega) (by omega) (by omega) (by omega)]
      rw [encodeQuantumGates_compile_cx (by omega) (by omega) (by omega)]
      rw [encodeQuantumGates_compile_cx (by omega) (by omega) (by omega)]
      rw [encodeQuantumGates_compile_cx (by omega) (by omega) (by omega)]
    have hstep : c1 + c2 + 4 ≤
        (cnt + 1) * (384 * (a + (cnt + 1)) + 384 * (b0 + (cnt + 1)) +
          672 * (c + 1 + (cnt + 1)) + 384 * (s + (cnt + 1)) + 300) + 2 := by
      have hle : cnt * (384 * (a + cnt) + 384 * (b0 + cnt) + 672 * (c + 1 + cnt) + 384 * (s + cnt) + 300) ≤
          cnt * (384 * (a + (cnt + 1)) + 384 * (b0 + (cnt + 1)) +
            672 * (c + 1 + (cnt + 1)) + 384 * (s + (cnt + 1)) + 300) :=
        Nat.mul_le_mul_left cnt (by omega)
      rw [Nat.add_mul, Nat.one_mul]; omega
    refine ⟨c1 + c2 + 4, hstep, ?_⟩
    rw [← hout]
    exact Exec.whileS (by omega : ρ rCnt ≠ 0) he1 he2

/-- Emit `(selG z u t0 d cnt).reverse = [.x z] ++ (ccopyG z t0 d cnt).reverse ++ [.x z] ++ (ccopyG z u d cnt).reverse`.
    Note: `selG z u t0 d cnt = ccopyG z u d cnt ++ [.x z] ++ ccopyG z t0 d cnt ++ [.x z]`. -/
def emitSelGRev {k : Nat} (rCnt1 rCnt2 rZ rU rT rD1 rD2 y q b t : Fin (k + 1)) : Stmt k :=
  .seq (emitQX rZ y q b t)
    (.seq (emitCCopyGRev rCnt2 rZ rT rD2 y q b t)
      (.seq (emitQX rZ y q b t)
        (emitCCopyGRev rCnt1 rZ rU rD1 y q b t)))

theorem emitSelGRev_spec {k m : Nat} {w : List OutSym}
    (rCnt1 rCnt2 rZ rU rT rD1 rD2 y q b t : Fin (k + 1))
    (hC1Z : rCnt1 ≠ rZ) (hC1U : rCnt1 ≠ rU) (hC1T : rCnt1 ≠ rT) (hC1D1 : rCnt1 ≠ rD1) (hC1D2 : rCnt1 ≠ rD2)
    (hC1y : rCnt1 ≠ y) (hC1q : rCnt1 ≠ q) (hC1b : rCnt1 ≠ b) (hC1t : rCnt1 ≠ t)
    (hC2C1 : rCnt2 ≠ rCnt1) (hC2Z : rCnt2 ≠ rZ) (hC2U : rCnt2 ≠ rU) (hC2T : rCnt2 ≠ rT)
    (hC2D1 : rCnt2 ≠ rD1) (hC2D2 : rCnt2 ≠ rD2)
    (hC2y : rCnt2 ≠ y) (hC2q : rCnt2 ≠ q) (hC2b : rCnt2 ≠ b) (hC2t : rCnt2 ≠ t)
    (hZU : rZ ≠ rU) (hZT : rZ ≠ rT) (hZD1 : rZ ≠ rD1) (hZD2 : rZ ≠ rD2)
    (hZy : rZ ≠ y) (hZq : rZ ≠ q) (hZb : rZ ≠ b) (hZt : rZ ≠ t)
    (hUD1 : rU ≠ rD1) (hUT : rU ≠ rT) (hUD2 : rU ≠ rD2)
    (hUy : rU ≠ y) (hUq : rU ≠ q) (hUb : rU ≠ b) (hUt : rU ≠ t)
    (hTD1 : rT ≠ rD1) (hTD2 : rT ≠ rD2)
    (hTy : rT ≠ y) (hTq : rT ≠ q) (hTb : rT ≠ b) (hTt : rT ≠ t)
    (hD1D2 : rD1 ≠ rD2) (hD1y : rD1 ≠ y) (hD1q : rD1 ≠ q) (hD1b : rD1 ≠ b) (hD1t : rD1 ≠ t)
    (hD2y : rD2 ≠ y) (hD2q : rD2 ≠ q) (hD2b : rD2 ≠ b) (hD2t : rD2 ≠ t)
    (hyq : y ≠ q) (hyb : y ≠ b) (hyt : y ≠ t) (hqb : q ≠ b)
    (cnt z u t0 d : Nat) (hzm : z < m) (hum : u + cnt ≤ m) (htm : t0 + cnt ≤ m) (hdm : d + cnt ≤ m)
    (hz : z < d ∨ d + cnt ≤ z) (hud : u ≠ d) (htd : t0 ≠ d)
    (ρ : Regs k) (pos : Nat)
    (hC1 : ρ rCnt1 = cnt) (hC2 : ρ rCnt2 = cnt) (hZ : ρ rZ = z)
    (hU : ρ rU = u + cnt) (hT : ρ rT = t0 + cnt) (hD1 : ρ rD1 = d + cnt) (hD2 : ρ rD2 = d + cnt)
    (hy : ρ y = 0) (hq : ρ q = 0) (hb : ρ b = 0) (ht : ρ t = 0) :
    Runs w (emitSelGRev rCnt1 rCnt2 rZ rU rT rD1 rD2 y q b t) ρ pos
      (setR (setR (setR (setR (setR (setR ρ rCnt2 0) rT t0) rD2 d) rCnt1 0) rU u) rD1 d) pos
      (2 * (96 * z + 17) +
       cnt * (96 * z + 96 * (t0 + cnt) + 96 * (d + cnt) + 50) + 2 +
       cnt * (96 * z + 96 * (u + cnt) + 96 * (d + cnt) + 50) + 2)
      (encodeQuantumGates (compile m (selG z u t0 d cnt).reverse)) := by
  have hsel_rev : (selG z u t0 d cnt).reverse =
      [AG.x z] ++ (ccopyG z t0 d cnt).reverse ++ [AG.x z] ++ (ccopyG z u d cnt).reverse := by
    unfold selG
    simp [List.reverse_append, List.append_assoc]
  have h1 := emitQX_spec (m := m) (w := w) rZ y q b t hZy hZt hyq hyb hyt hqb ρ pos hy hq hb ht ⟨z, hzm⟩ hZ
  have h2 := emitCCopyGRev_spec (m := m) (w := w) rCnt2 rZ rT rD2 y q b t
    hC2Z hC2T hC2D2 hC2y hC2q hC2b hC2t hZT hZD2 hZy hZq hZb hZt hTD2 hTy hTq hTb hTt
    hD2y hD2q hD2b hD2t hyq hyb hyt hqb cnt z t0 d hzm htm hdm hz htd ρ pos hC2 hZ hT hD2 hy hq hb ht
  set ρ1 := setR (setR (setR ρ rCnt2 0) rT t0) rD2 d
  have hZ1 : ρ1 rZ = z := by simp [ρ1, setR_other _ _ hZD2, setR_other _ _ hZT, setR_other _ _ hC2Z.symm, hZ]
  have hy1 : ρ1 y = 0 := by simp [ρ1, setR_other _ _ hD2y.symm, setR_other _ _ hTy.symm, setR_other _ _ hC2y.symm, hy]
  have hq1 : ρ1 q = 0 := by simp [ρ1, setR_other _ _ hD2q.symm, setR_other _ _ hTq.symm, setR_other _ _ hC2q.symm, hq]
  have hb1 : ρ1 b = 0 := by simp [ρ1, setR_other _ _ hD2b.symm, setR_other _ _ hTb.symm, setR_other _ _ hC2b.symm, hb]
  have ht1 : ρ1 t = 0 := by simp [ρ1, setR_other _ _ hD2t.symm, setR_other _ _ hTt.symm, setR_other _ _ hC2t.symm, ht]
  have h3 := emitQX_spec (m := m) (w := w) rZ y q b t hZy hZt hyq hyb hyt hqb ρ1 pos hy1 hq1 hb1 ht1 ⟨z, hzm⟩ hZ1
  have h4 := emitCCopyGRev_spec (m := m) (w := w) rCnt1 rZ rU rD1 y q b t
    hC1Z hC1U hC1D1 hC1y hC1q hC1b hC1t hZU hZD1 hZy hZq hZb hZt hUD1 hUy hUq hUb hUt
    hD1y hD1q hD1b hD1t hyq hyb hyt hqb cnt z u d hzm hum hdm hz hud ρ1 pos
    (by simp [ρ1, setR_other _ _ hC1D2, setR_other _ _ hC1T, setR_other _ _ hC2C1.symm, hC1])
    hZ1
    (by simp [ρ1, setR_other _ _ hUD2, setR_other _ _ hUT, setR_other _ _ hC2U.symm, hU])
    (by simp [ρ1, setR_other _ _ hD1D2, setR_other _ _ hTD1.symm, setR_other _ _ hC2D1.symm, hD1])
    hy1 hq1 hb1 ht1
  have hseq := runs_seq h1 (runs_seq h2 (runs_seq h3 h4))
  have hout :
      encodeQuantumGate (QGate.x (m := m) ⟨z, hzm⟩) ++
        (encodeQuantumGates (compile m (ccopyG z t0 d cnt).reverse) ++
          (encodeQuantumGate (QGate.x (m := m) ⟨z, hzm⟩) ++
            encodeQuantumGates (compile m (ccopyG z u d cnt).reverse))) =
      encodeQuantumGates (compile m (selG z u t0 d cnt).reverse) := by
    rw [hsel_rev]
    simp only [encodeQuantumGates_compile_append, List.append_assoc]
    rw [encodeQuantumGates_compile_x hzm []]
    simp [compile, encodeQuantumGates]
  rw [hout] at hseq
  exact runs_mono (by dsimp only; omega) hseq


/-! ## 3. `divCheckFamily` definition, `Clean16` invariant, and header emitter -/

/-- Total qubits for `divCheckFamily n`: `5 * n ^ 2 + 37 * n + 66`. -/
def dcTotal (n : Nat) : Nat := 5 * n ^ 2 + 37 * n + 66

/-- Ancilla count for `divCheckFamily n`: `5 * n ^ 2 + 36 * n + 66`. -/
def dcAnc (n : Nat) : Nat := 5 * n ^ 2 + 36 * n + 66

/-- Output qubit for `divCheckFamily n`: `3 * n + 6`. -/
def dcOut (n : Nat) : Nat := 3 * n + 6

theorem dcTotal_eq (n : Nat) : n + dcAnc n = dcTotal n := by
  unfold dcTotal dcAnc; omega

theorem divSize_dc (n : Nat) :
    divSize (n + 1) (n + 2) = 5 * n ^ 2 + 23 * n + 26 := by
  unfold divSize divStepSize
  have hnn : n * (5 * n) = 5 * n ^ 2 := by rw [Nat.pow_two]; ac_rfl
  have h1 : (n + 2) * (5 * (n + 1 + 1) + 1) = 5 * n ^ 2 + 21 * n + 22 := by
    rw [show 5 * (n + 1 + 1) + 1 = 5 * n + 11 by omega, Nat.add_mul, Nat.mul_add, Nat.mul_add, hnn]
    omega
  omega

theorem dcOffsets (n : Nat) :
    (3 * n + 7) + dcOffTwo (n + 1) = 3 * n + 7 ∧
    (3 * n + 7) + dcOffG1 (n + 1) = 4 * n + 9 ∧
    (3 * n + 7) + dcOffG2 (n + 1) = 7 * n + 16 ∧
    (3 * n + 7) + dcOffG3 (n + 1) = 10 * n + 23 ∧
    (3 * n + 7) + dcOffDiv (n + 1) = 13 * n + 30 ∧
    (3 * n + 7) + dcOffZ (n + 1) = 5 * n ^ 2 + 36 * n + 56 ∧
    (3 * n + 7) + dcOffFlags (n + 1) = 5 * n ^ 2 + 37 * n + 58 ∧
    (3 * n + 7) + dcOffAnd (n + 1) = 5 * n ^ 2 + 37 * n + 62 ∧
    (3 * n + 7) + divCheckSize (n + 1) = dcTotal n := by
  have hd : divSize (n + 1) (n + 1 + 1) = 5 * n ^ 2 + 23 * n + 26 := divSize_dc n
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold dcOffTwo; omega
  · unfold dcOffG1; omega
  · unfold dcOffG2 dcOffG1 geqSize; omega
  · unfold dcOffG3 dcOffG2 dcOffG1 geqSize; omega
  · unfold dcOffDiv dcOffG3 dcOffG2 dcOffG1 geqSize; omega
  · unfold dcOffZ dcOffDiv dcOffG3 dcOffG2 dcOffG1 geqSize; rw [hd]; omega
  · unfold dcOffFlags dcOffZ dcOffDiv dcOffG3 dcOffG2 dcOffG1 geqSize; rw [hd]; omega
  · unfold dcOffAnd dcOffFlags dcOffZ dcOffDiv dcOffG3 dcOffG2 dcOffG1 geqSize; rw [hd]; omega
  · unfold divCheckSize dcOffAnd dcOffFlags dcOffZ dcOffDiv dcOffG3 dcOffG2 dcOffG1 geqSize dcTotal; rw [hd]; omega

theorem loadG_two (b : Nat) : ∀ n, loadG b 2 (n + 2) = [AG.x (b + 1)]
  | 0 => by simp [loadG, natBit]
  | n + 1 => by
      have hzero : ∀ b0 k, loadG b0 0 k = [] := by
        intro b0 k; induction k generalizing b0 with
        | zero => rfl
        | succ k ih => simp [loadG, natBit, ih]
      simp [loadG, natBit, hzero]

theorem divRem_formula (w : Nat) :
    ∀ m Rb p, divRem w (m + 1) Rb p = p + m * divStepSize w + 4 * (w + 1) + 1
  | 0, _, p => by simp [divRem]
  | m + 1, _, p => by
      show divRem w (m + 1) (p + 4 * (w + 1) + 1) (p + divStepSize w) = _
      rw [divRem_formula w m (p + 4 * (w + 1) + 1) (p + divStepSize w)]
      rw [Nat.add_mul, Nat.one_mul]; omega

theorem divR_dc (n : Nat) :
    divR (n + 1) (n + 2) (13 * n + 30) = 5 * n ^ 2 + 35 * n + 54 := by
  unfold divR
  rw [divRem_formula (n + 1) (n + 1) (13 * n + 30) (13 * n + 30 + (n + 1 + 1) + (n + 2))]
  unfold divStepSize
  have h1 : (n + 1) * (5 * (n + 1 + 1) + 1) = 5 * n ^ 2 + 16 * n + 11 := by
    have hnn : n * (5 * n) = 5 * n ^ 2 := by rw [Nat.pow_two]; ac_rfl
    rw [show 5 * (n + 1 + 1) + 1 = 5 * n + 11 by omega, Nat.add_mul, Nat.mul_add, Nat.one_mul, hnn]
    omega
  omega

/-- Full `divCheckG` circuit family: `n ↦ divCheckG 0 (n+2) (2*n+4) (3*n+6) (n+1) (3*n+7)`. -/
def divCheckFamily : QuantumFamily := fun n =>
  { ancillas := dcAnc n
    gates := compile (n + dcAnc n) (divCheckG 0 (n + 2) (2 * n + 4) (3 * n + 6) (n + 1) (3 * n + 7))
    output := ⟨dcOut n, by unfold dcAnc dcOut; omega⟩ }

/-- Clean 17-register state invariant: `ρ 0 = n` and all other registers `1..16` are `0`. -/
def Clean16 (n : Nat) (ρ : Regs 16) : Prop :=
  ρ 0 = n ∧ ∀ i : Fin 17, i ≠ 0 → ρ i = 0

private theorem setR_le_bound {k : Nat} (ρ : Regs k) (r : Fin (k + 1)) (v B : Nat)
    (hv : v ≤ B) (hρ : ∀ i : Fin (k + 1), i ≠ 0 → ρ i ≤ B) :
    ∀ i : Fin (k + 1), i ≠ 0 → setR ρ r v i ≤ B := by
  intro i hi; by_cases h : i = r
  · subst h; rw [setR_same]; exact hv
  · rw [setR_other _ _ h]; exact hρ i hi

private theorem addLin_zero (dst tmp : Fin 17)
    (h0d : (0 : Fin 17) ≠ dst) (h0t : (0 : Fin 17) ≠ tmp) (hdt : dst ≠ tmp)
    (c d n : Nat) (ρ : Regs 16) (h0 : ρ 0 = n) (hd : ρ dst = 0) (ht : ρ tmp = 0) :
    Runs [] (addLin 0 dst tmp c d) ρ 0 (setR ρ dst (c * n + d)) 0 (c * (16 * n + 10) + 2 * d + 2) [] := by
  have h := addLin_spec (w := []) (0 : Fin 17) dst tmp h0d h0t hdt c d ρ 0 ht
  rw [h0, hd, Nat.zero_add] at h
  exact h

/-- Clear registers `1..12` (assuming `13..16` are already `0`). -/
def zeroWork12 : Stmt 16 :=
  .seq (zeroReg 1) (.seq (zeroReg 2) (.seq (zeroReg 3) (.seq (zeroReg 4)
  (.seq (zeroReg 5) (.seq (zeroReg 6) (.seq (zeroReg 7) (.seq (zeroReg 8)
  (.seq (zeroReg 9) (.seq (zeroReg 10) (.seq (zeroReg 11) (zeroReg 12)))))))))))

private theorem zeroWork12_spec (n : Nat) (ρ : Regs 16)
    (h0 : ρ 0 = n) (h13 : ρ 13 = 0) (h14 : ρ 14 = 0) (h15 : ρ 15 = 0) (h16 : ρ 16 = 0)
    (B : Nat) (hB : ∀ i : Fin 17, i ≠ 0 → ρ i ≤ B) :
    ∃ ρ', Clean16 n ρ' ∧ Runs [] zeroWork12 ρ 0 ρ' 0 (72 * B + 24) [] := by
  have h1 := zeroReg_spec (w := []) (1 : Fin 17) (ρ 1) ρ 0 rfl
  set ρ1 := setR ρ 1 0
  have h2 := zeroReg_spec (w := []) (2 : Fin 17) (ρ1 2) ρ1 0 rfl
  set ρ2 := setR ρ1 2 0
  have h3 := zeroReg_spec (w := []) (3 : Fin 17) (ρ2 3) ρ2 0 rfl
  set ρ3 := setR ρ2 3 0
  have h4 := zeroReg_spec (w := []) (4 : Fin 17) (ρ3 4) ρ3 0 rfl
  set ρ4 := setR ρ3 4 0
  have h5 := zeroReg_spec (w := []) (5 : Fin 17) (ρ4 5) ρ4 0 rfl
  set ρ5 := setR ρ4 5 0
  have h6 := zeroReg_spec (w := []) (6 : Fin 17) (ρ5 6) ρ5 0 rfl
  set ρ6 := setR ρ5 6 0
  have h7 := zeroReg_spec (w := []) (7 : Fin 17) (ρ6 7) ρ6 0 rfl
  set ρ7 := setR ρ6 7 0
  have h8 := zeroReg_spec (w := []) (8 : Fin 17) (ρ7 8) ρ7 0 rfl
  set ρ8 := setR ρ7 8 0
  have h9 := zeroReg_spec (w := []) (9 : Fin 17) (ρ8 9) ρ8 0 rfl
  set ρ9 := setR ρ8 9 0
  have h10 := zeroReg_spec (w := []) (10 : Fin 17) (ρ9 10) ρ9 0 rfl
  set ρ10 := setR ρ9 10 0
  have h11 := zeroReg_spec (w := []) (11 : Fin 17) (ρ10 11) ρ10 0 rfl
  set ρ11 := setR ρ10 11 0
  have h12 := zeroReg_spec (w := []) (12 : Fin 17) (ρ11 12) ρ11 0 rfl
  set ρ12 := setR ρ11 12 0
  have hseq := runs_seq h1 (runs_seq h2 (runs_seq h3 (runs_seq h4
    (runs_seq h5 (runs_seq h6 (runs_seq h7 (runs_seq h8
    (runs_seq h9 (runs_seq h10 (runs_seq h11 h12))))))))))
  simp only [List.nil_append] at hseq
  refine ⟨ρ12, ⟨?_, ?_⟩, runs_mono ?_ hseq⟩
  · simp [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h0]
  · intro i hi
    rcases i with ⟨v, hv⟩
    match v with
    | 0 => exact absurd rfl hi
    | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 =>
        simp [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_same, setR_other]
    | 13 => simp [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h13]
    | 14 => simp [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h14]
    | 15 => simp [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h15]
    | 16 => simp [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h16]
    | v + 17 => omega
  · have b1 : ρ 1 ≤ B := hB 1 (by decide)
    have b2 : ρ1 2 ≤ B := by simpa [ρ1, setR_other] using hB 2 (by decide)
    have b3 : ρ2 3 ≤ B := by simpa [ρ2, ρ1, setR_other] using hB 3 (by decide)
    have b4 : ρ3 4 ≤ B := by simpa [ρ3, ρ2, ρ1, setR_other] using hB 4 (by decide)
    have b5 : ρ4 5 ≤ B := by simpa [ρ4, ρ3, ρ2, ρ1, setR_other] using hB 5 (by decide)
    have b6 : ρ5 6 ≤ B := by simpa [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other] using hB 6 (by decide)
    have b7 : ρ6 7 ≤ B := by simpa [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other] using hB 7 (by decide)
    have b8 : ρ7 8 ≤ B := by simpa [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other] using hB 8 (by decide)
    have b9 : ρ8 9 ≤ B := by simpa [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other] using hB 9 (by decide)
    have b10 : ρ9 10 ≤ B := by simpa [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other] using hB 10 (by decide)
    have b11 : ρ10 11 ≤ B := by simpa [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other] using hB 11 (by decide)
    have b12 : ρ11 12 ≤ B := by simpa [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other] using hB 12 (by decide)
    omega

/-- Compute `a * n ^ 2 + b * n + c` into `dst` (initially `0`), using `tmp1, tmp2` (initially `0`). -/
def setQuad (dst tmp1 tmp2 : Fin 17) (a b c : Nat) : Stmt 16 :=
  .seq (addLin 0 tmp1 tmp2 1 0)
  (.seq (addMulLoop tmp1 0 dst tmp2 a)
        (addLin 0 dst tmp2 b c))

private theorem setQuad_spec (dst tmp1 tmp2 : Fin 17)
    (h0d : (0 : Fin 17) ≠ dst) (h01 : (0 : Fin 17) ≠ tmp1) (h02 : (0 : Fin 17) ≠ tmp2)
    (hd1 : dst ≠ tmp1) (hd2 : dst ≠ tmp2) (h12 : tmp1 ≠ tmp2)
    (a b c n : Nat) (ha : a ≤ 10) (hb : b ≤ 50) (hc0 : c ≤ 100)
    (ρ : Regs 16) (h0 : ρ 0 = n) (hd : ρ dst = 0) (h1 : ρ tmp1 = 0) (h2 : ρ tmp2 = 0) :
    Runs [] (setQuad dst tmp1 tmp2 a b c) ρ 0
      (setR ρ dst (a * n ^ 2 + b * n + c)) 0
      (1500 * (n + 1) ^ 2 + 1000) [] := by
  have s1 := addLin_zero tmp1 tmp2 h01 h02 h12 1 0 n ρ h0 h1 h2
  set ρ1 := setR ρ tmp1 (1 * n + 0)
  have h1_0 : ρ1 0 = n := by simp [ρ1, setR_other _ _ h01, h0]
  have h1_t1 : ρ1 tmp1 = n := by simp [ρ1, setR_same]
  have h1_t2 : ρ1 tmp2 = 0 := by simp [ρ1, setR_other _ _ h12.symm, h2]
  have h1_d : ρ1 dst = 0 := by simp [ρ1, setR_other _ _ hd1, hd]
  have s2 := addMulLoop_spec (w := []) tmp1 (0 : Fin 17) dst tmp2
    h01.symm hd1.symm h12 h0d h02 hd2 a n ρ1 0 h1_t1 h1_t2
  set ρ2 := setR (setR ρ1 tmp1 0) dst (ρ1 dst + a * n * ρ1 0)
  have h2_0 : ρ2 0 = n := by simp [ρ2, setR_other _ _ h0d, setR_other _ _ h01, h1_0]
  have h2_t2 : ρ2 tmp2 = 0 := by simp [ρ2, setR_other _ _ hd2.symm, setR_other _ _ h12.symm, h1_t2]
  have s3 := addLin_spec (w := []) (0 : Fin 17) dst tmp2 h0d h02 hd2 b c ρ2 0 h2_t2
  have hfin : setR ρ2 dst (ρ2 dst + b * ρ2 0 + c) = setR ρ dst (a * n ^ 2 + b * n + c) := by
    funext i
    by_cases hid : i = dst
    · subst hid
      rw [setR_same, h2_0]
      simp only [ρ2, setR_same, h1_d, h1_0]
      have hsq : a * n * n = a * n ^ 2 := by rw [Nat.pow_two, Nat.mul_assoc]
      omega
    · rw [setR_other _ _ hid, setR_other _ _ hid]
      by_cases hi1 : i = tmp1
      · subst hi1; simp [ρ2, setR_other _ _ hd1.symm, setR_same, h1]
      · simp [ρ2, ρ1, setR_other _ _ hid, setR_other _ _ hi1]
  rw [hfin] at s3
  have hseq := runs_seq s1 (runs_seq s2 s3)
  simp only [List.nil_append, h1_0, h2_0] at hseq
  refine runs_mono ?_ hseq
  have hsq : n ^ 2 ≤ (n + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ n) 2
  have hlin : n ≤ (n + 1) ^ 2 := by
    have : n + 1 ≤ (n + 1) ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
    omega
  have ha_le : a * (16 * n + 10) + 10 ≤ 160 * n + 110 := by
    have : a * (16 * n + 10) ≤ 10 * (16 * n + 10) := Nat.mul_le_mul_right _ ha
    omega
  have hmul : n * (a * (16 * n + 10) + 10) ≤ 160 * n ^ 2 + 110 * n := by
    have hnn : n * (160 * n) = 160 * n ^ 2 := by rw [Nat.pow_two]; ac_rfl
    calc n * (a * (16 * n + 10) + 10) ≤ n * (160 * n + 110) := Nat.mul_le_mul_left n ha_le
      _ = n * (160 * n) + n * 110 := Nat.mul_add _ _ _
      _ = 160 * n ^ 2 + 110 * n := by rw [hnn]; omega
  have hb_le : b * (16 * n + 10) ≤ 50 * (16 * n + 10) := Nat.mul_le_mul_right _ hb
  omega

/-- Emit `encodeHeader (dcAnc n) (dcOut n)` starting from initial regs, returning `Clean16 n ρ'`. -/
def emitDCHeader : Stmt 16 :=
  .seq (setQuad 1 3 4 5 36 66)
  (.seq (addLin 0 2 4 3 6)
  (.seq (emitQHeader 1 2 13 14 15 16) zeroWork12))

theorem emitDCHeader_spec (n : Nat) :
    ∃ ρ1, Clean16 n ρ1 ∧
      Runs [] emitDCHeader (fun i => if i = 0 then n else 0) 0 ρ1 0 (15000 * (n + 1) ^ 2 + 20000)
        (encodeHeader (dcAnc n) (dcOut n)) := by
  set ρ0 : Regs 16 := fun i => if i = 0 then n else 0
  have hc0 : Clean16 n ρ0 := ⟨rfl, fun i hi => by simp [ρ0, hi]⟩
  have h1 := setQuad_spec 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    5 36 66 n (by omega) (by omega) (by omega) ρ0 hc0.1 (hc0.2 1 (by decide)) (hc0.2 3 (by decide)) (hc0.2 4 (by decide))
  set ρ1 := setR ρ0 1 (5 * n ^ 2 + 36 * n + 66)
  have h2 := addLin_zero 2 4 (by decide) (by decide) (by decide) 3 6 n ρ1
    (by simp [ρ1, setR_other, hc0.1]) (by simp [ρ1, setR_other, hc0.2 2 (by decide)])
    (by simp [ρ1, setR_other, hc0.2 4 (by decide)])
  set ρ2 := setR ρ1 2 (3 * n + 6)
  have h2_1 : ρ2 1 = dcAnc n := by simp [ρ2, ρ1, setR_other, setR_same, dcAnc]
  have h2_2 : ρ2 2 = dcOut n := by simp [ρ2, setR_same, dcOut]
  have h3 := emitQHeader_spec (w := []) (1 : Fin 17) 2 13 14 15 16
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ2 0 (by simp [ρ2, ρ1, setR_other, hc0.2 13 (by decide)])
    (by simp [ρ2, ρ1, setR_other, hc0.2 14 (by decide)])
    (by simp [ρ2, ρ1, setR_other, hc0.2 15 (by decide)])
    (by simp [ρ2, ρ1, setR_other, hc0.2 16 (by decide)])
  rw [h2_1, h2_2] at h3
  have hB2 : ∀ i : Fin 17, i ≠ 0 → ρ2 i ≤ dcTotal n :=
    setR_le_bound _ 2 _ _ (by unfold dcTotal; omega)
      (setR_le_bound _ 1 _ _ (by unfold dcTotal; omega) (fun i hi => by rw [hc0.2 i hi]; omega))
  obtain ⟨ρF, hcF, h4⟩ := zeroWork12_spec n ρ2
    (by simp [ρ2, ρ1, setR_other, hc0.1])
    (by simp [ρ2, ρ1, setR_other, hc0.2 13 (by decide)])
    (by simp [ρ2, ρ1, setR_other, hc0.2 14 (by decide)])
    (by simp [ρ2, ρ1, setR_other, hc0.2 15 (by decide)])
    (by simp [ρ2, ρ1, setR_other, hc0.2 16 (by decide)])
    (dcTotal n) hB2
  have hseq := runs_seq h1 (runs_seq h2 (runs_seq h3 h4))
  simp only [List.nil_append, List.append_nil] at hseq
  refine ⟨ρF, hcF, runs_mono ?_ hseq⟩
  have hsq : n ^ 2 ≤ (n + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ n) 2
  have hlin : n ≤ (n + 1) ^ 2 := by
    have : n + 1 ≤ (n + 1) ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
    omega
  unfold dcAnc dcOut dcTotal at *; omega

/-! ## 4. Clean16-preserving blocks: single gates & `geqG` / `geqG.reverse` -/

/-- Emit a single `AG.x (a * n ^ 2 + b * n + c)` gate from `Clean16`, returning `Clean16`. -/
def emitXQuad (a b c : Nat) : Stmt 16 :=
  .seq (setQuad 1 3 4 a b c) (.seq (emitQX 1 13 14 15 16) zeroWork12)

private theorem emitXQuad_spec (a b c n : Nat) (ρ : Regs 16) (hc : Clean16 n ρ)
    (hlt : a * n ^ 2 + b * n + c < dcTotal n) (ha : a ≤ 10) (hb : b ≤ 50) (hc0 : c ≤ 100) :
    ∃ ρ', Clean16 n ρ' ∧
      Runs [] (emitXQuad a b c) ρ 0 ρ' 0 (15000 * (n + 1) ^ 2 + 20000)
        (encodeQuantumGates (compile (dcTotal n) [AG.x (a * n ^ 2 + b * n + c)])) := by
  have h1 := setQuad_spec 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    a b c n ha hb hc0 ρ hc.1 (hc.2 1 (by decide)) (hc.2 3 (by decide)) (hc.2 4 (by decide))
  set ρ1 := setR ρ 1 (a * n ^ 2 + b * n + c)
  have h2 := emitQX_spec (m := dcTotal n) (w := []) (1 : Fin 17) 13 14 15 16
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ1 0 (by simp [ρ1, setR_other, hc.2 13 (by decide)])
    (by simp [ρ1, setR_other, hc.2 14 (by decide)])
    (by simp [ρ1, setR_other, hc.2 15 (by decide)])
    (by simp [ρ1, setR_other, hc.2 16 (by decide)])
    ⟨a * n ^ 2 + b * n + c, hlt⟩ (by simp [ρ1, setR_same])
  have hB1 : ∀ i : Fin 17, i ≠ 0 → ρ1 i ≤ dcTotal n :=
    setR_le_bound _ 1 _ _ (by omega) (fun i hi => by rw [hc.2 i hi]; omega)
  obtain ⟨ρF, hcF, h3⟩ := zeroWork12_spec n ρ1
    (by simp [ρ1, setR_other, hc.1])
    (by simp [ρ1, setR_other, hc.2 13 (by decide)])
    (by simp [ρ1, setR_other, hc.2 14 (by decide)])
    (by simp [ρ1, setR_other, hc.2 15 (by decide)])
    (by simp [ρ1, setR_other, hc.2 16 (by decide)])
    (dcTotal n) hB1
  have hseq := runs_seq h1 (runs_seq h2 h3)
  simp only [List.nil_append, List.append_nil] at hseq
  have hout : encodeQuantumGate (QGate.x (m := dcTotal n) ⟨a * n ^ 2 + b * n + c, hlt⟩) =
      encodeQuantumGates (compile (dcTotal n) [AG.x (a * n ^ 2 + b * n + c)]) := by
    rw [encodeQuantumGates_compile_x hlt []]; simp [compile, encodeQuantumGates]
  rw [hout] at hseq
  refine ⟨ρF, hcF, runs_mono ?_ hseq⟩
  have hsq : n ^ 2 ≤ (n + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ n) 2
  have hlin : n ≤ (n + 1) ^ 2 := by
    have : n + 1 ≤ (n + 1) ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
    omega
  unfold dcTotal at hlt ⊢; omega

/-- Emit a single `AG.cx (a1*n^2+b1*n+c1) (a2*n^2+b2*n+c2)` gate from `Clean16`, returning `Clean16`. -/
def emitCXQuad (a1 b1 c1 a2 b2 c2 : Nat) : Stmt 16 :=
  .seq (setQuad 1 3 4 a1 b1 c1)
  (.seq (setQuad 2 3 4 a2 b2 c2)
  (.seq (emitQCNOT 1 2 13 14 15 16) zeroWork12))

private theorem emitCXQuad_spec (a1 b1 c1 a2 b2 c2 n : Nat) (ρ : Regs 16) (hc : Clean16 n ρ)
    (hlt1 : a1 * n ^ 2 + b1 * n + c1 < dcTotal n)
    (hlt2 : a2 * n ^ 2 + b2 * n + c2 < dcTotal n)
    (hne : a1 * n ^ 2 + b1 * n + c1 ≠ a2 * n ^ 2 + b2 * n + c2)
    (ha1 : a1 ≤ 10) (hb1 : b1 ≤ 50) (hc1 : c1 ≤ 100)
    (ha2 : a2 ≤ 10) (hb2 : b2 ≤ 50) (hc2 : c2 ≤ 100) :
    ∃ ρ', Clean16 n ρ' ∧
      Runs [] (emitCXQuad a1 b1 c1 a2 b2 c2) ρ 0 ρ' 0 (25000 * (n + 1) ^ 2 + 30000)
        (encodeQuantumGates (compile (dcTotal n)
          [AG.cx (a1 * n ^ 2 + b1 * n + c1) (a2 * n ^ 2 + b2 * n + c2)])) := by
  have h1 := setQuad_spec 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    a1 b1 c1 n ha1 hb1 hc1 ρ hc.1 (hc.2 1 (by decide)) (hc.2 3 (by decide)) (hc.2 4 (by decide))
  set ρ1 := setR ρ 1 (a1 * n ^ 2 + b1 * n + c1)
  have h2 := setQuad_spec 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    a2 b2 c2 n ha2 hb2 hc2 ρ1 (by simp [ρ1, setR_other, hc.1]) (by simp [ρ1, setR_other, hc.2 2 (by decide)])
    (by simp [ρ1, setR_other, hc.2 3 (by decide)]) (by simp [ρ1, setR_other, hc.2 4 (by decide)])
  set ρ2 := setR ρ1 2 (a2 * n ^ 2 + b2 * n + c2)
  have h3 := emitQCNOT_spec (m := dcTotal n) (w := []) (1 : Fin 17) 2 13 14 15 16
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ2 0 (by simp [ρ2, ρ1, setR_other, hc.2 13 (by decide)])
    (by simp [ρ2, ρ1, setR_other, hc.2 14 (by decide)])
    (by simp [ρ2, ρ1, setR_other, hc.2 15 (by decide)])
    (by simp [ρ2, ρ1, setR_other, hc.2 16 (by decide)])
    ⟨a1 * n ^ 2 + b1 * n + c1, hlt1⟩ ⟨a2 * n ^ 2 + b2 * n + c2, hlt2⟩
    (fun e => hne (congrArg Fin.val e))
    (by simp [ρ2, ρ1, setR_other, setR_same]) (by simp [ρ2, setR_same])
  have hB2 : ∀ i : Fin 17, i ≠ 0 → ρ2 i ≤ dcTotal n :=
    setR_le_bound _ 2 _ _ (by omega)
      (setR_le_bound _ 1 _ _ (by omega) (fun i hi => by rw [hc.2 i hi]; omega))
  obtain ⟨ρF, hcF, h4⟩ := zeroWork12_spec n ρ2
    (by simp [ρ2, ρ1, setR_other, hc.1])
    (by simp [ρ2, ρ1, setR_other, hc.2 13 (by decide)])
    (by simp [ρ2, ρ1, setR_other, hc.2 14 (by decide)])
    (by simp [ρ2, ρ1, setR_other, hc.2 15 (by decide)])
    (by simp [ρ2, ρ1, setR_other, hc.2 16 (by decide)])
    (dcTotal n) hB2
  have hseq := runs_seq h1 (runs_seq h2 (runs_seq h3 h4))
  simp only [List.nil_append, List.append_nil] at hseq
  have hout : encodeQuantumGate (QGate.cnot (m := dcTotal n)
      ⟨a1 * n ^ 2 + b1 * n + c1, hlt1⟩ ⟨a2 * n ^ 2 + b2 * n + c2, hlt2⟩
      (fun e => hne (congrArg Fin.val e))) =
      encodeQuantumGates (compile (dcTotal n)
        [AG.cx (a1 * n ^ 2 + b1 * n + c1) (a2 * n ^ 2 + b2 * n + c2)]) := by
    rw [encodeQuantumGates_compile_cx hlt1 hlt2 hne []]; simp [compile, encodeQuantumGates]
  rw [hout] at hseq
  refine ⟨ρF, hcF, runs_mono ?_ hseq⟩
  have hsq : n ^ 2 ≤ (n + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ n) 2
  have hlin : n ≤ (n + 1) ^ 2 := by
    have : n + 1 ≤ (n + 1) ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
    omega
  unfold dcTotal at hlt1 hlt2 ⊢; omega

/-- Emit a single `AG.ccx (a1*n^2+b1*n+c1) (a2*n^2+b2*n+c2) (a3*n^2+b3*n+c3)` gate from `Clean16`. -/
def emitCCXQuad (a1 b1 c1 a2 b2 c2 a3 b3 c3 : Nat) : Stmt 16 :=
  .seq (setQuad 1 4 5 a1 b1 c1)
  (.seq (setQuad 2 4 5 a2 b2 c2)
  (.seq (setQuad 3 4 5 a3 b3 c3)
  (.seq (emitQToffoli 1 2 3 13 14 15 16) zeroWork12)))

private theorem emitCCXQuad_spec (a1 b1 c1 a2 b2 c2 a3 b3 c3 n : Nat) (ρ : Regs 16) (hc : Clean16 n ρ)
    (hlt1 : a1 * n ^ 2 + b1 * n + c1 < dcTotal n)
    (hlt2 : a2 * n ^ 2 + b2 * n + c2 < dcTotal n)
    (hlt3 : a3 * n ^ 2 + b3 * n + c3 < dcTotal n)
    (hne13 : a1 * n ^ 2 + b1 * n + c1 ≠ a3 * n ^ 2 + b3 * n + c3)
    (hne23 : a2 * n ^ 2 + b2 * n + c2 ≠ a3 * n ^ 2 + b3 * n + c3)
    (ha1 : a1 ≤ 10) (hb1 : b1 ≤ 50) (hc1 : c1 ≤ 100)
    (ha2 : a2 ≤ 10) (hb2 : b2 ≤ 50) (hc2 : c2 ≤ 100)
    (ha3 : a3 ≤ 10) (hb3 : b3 ≤ 50) (hc3 : c3 ≤ 100) :
    ∃ ρ', Clean16 n ρ' ∧
      Runs [] (emitCCXQuad a1 b1 c1 a2 b2 c2 a3 b3 c3) ρ 0 ρ' 0 (35000 * (n + 1) ^ 2 + 40000)
        (encodeQuantumGates (compile (dcTotal n)
          [AG.ccx (a1 * n ^ 2 + b1 * n + c1) (a2 * n ^ 2 + b2 * n + c2) (a3 * n ^ 2 + b3 * n + c3)])) := by
  have h1 := setQuad_spec 1 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    a1 b1 c1 n ha1 hb1 hc1 ρ hc.1 (hc.2 1 (by decide)) (hc.2 4 (by decide)) (hc.2 5 (by decide))
  set ρ1 := setR ρ 1 (a1 * n ^ 2 + b1 * n + c1)
  have h2 := setQuad_spec 2 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    a2 b2 c2 n ha2 hb2 hc2 ρ1 (by simp [ρ1, setR_other, hc.1]) (by simp [ρ1, setR_other, hc.2 2 (by decide)])
    (by simp [ρ1, setR_other, hc.2 4 (by decide)]) (by simp [ρ1, setR_other, hc.2 5 (by decide)])
  set ρ2 := setR ρ1 2 (a2 * n ^ 2 + b2 * n + c2)
  have h3 := setQuad_spec 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    a3 b3 c3 n ha3 hb3 hc3 ρ2 (by simp [ρ2, ρ1, setR_other, hc.1]) (by simp [ρ2, ρ1, setR_other, hc.2 3 (by decide)])
    (by simp [ρ2, ρ1, setR_other, hc.2 4 (by decide)]) (by simp [ρ2, ρ1, setR_other, hc.2 5 (by decide)])
  set ρ3 := setR ρ2 3 (a3 * n ^ 2 + b3 * n + c3)
  have h4 := emitQToffoli_spec (m := dcTotal n) (w := []) (1 : Fin 17) 2 3 13 14 15 16
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ3 0 (by simp [ρ3, ρ2, ρ1, setR_other, hc.2 13 (by decide)])
    (by simp [ρ3, ρ2, ρ1, setR_other, hc.2 14 (by decide)])
    (by simp [ρ3, ρ2, ρ1, setR_other, hc.2 15 (by decide)])
    (by simp [ρ3, ρ2, ρ1, setR_other, hc.2 16 (by decide)])
    ⟨a1 * n ^ 2 + b1 * n + c1, hlt1⟩ ⟨a2 * n ^ 2 + b2 * n + c2, hlt2⟩ ⟨a3 * n ^ 2 + b3 * n + c3, hlt3⟩
    (fun e => hne13 (congrArg Fin.val e)) (fun e => hne23 (congrArg Fin.val e))
    (by simp [ρ3, ρ2, ρ1, setR_other, setR_same])
    (by simp [ρ3, ρ2, setR_other, setR_same])
    (by simp [ρ3, setR_same])
  have hB3 : ∀ i : Fin 17, i ≠ 0 → ρ3 i ≤ dcTotal n :=
    setR_le_bound _ 3 _ _ (by omega)
      (setR_le_bound _ 2 _ _ (by omega)
        (setR_le_bound _ 1 _ _ (by omega) (fun i hi => by rw [hc.2 i hi]; omega)))
  obtain ⟨ρF, hcF, h5⟩ := zeroWork12_spec n ρ3
    (by simp [ρ3, ρ2, ρ1, setR_other, hc.1])
    (by simp [ρ3, ρ2, ρ1, setR_other, hc.2 13 (by decide)])
    (by simp [ρ3, ρ2, ρ1, setR_other, hc.2 14 (by decide)])
    (by simp [ρ3, ρ2, ρ1, setR_other, hc.2 15 (by decide)])
    (by simp [ρ3, ρ2, ρ1, setR_other, hc.2 16 (by decide)])
    (dcTotal n) hB3
  have hseq := runs_seq h1 (runs_seq h2 (runs_seq h3 (runs_seq h4 h5)))
  simp only [List.nil_append, List.append_nil] at hseq
  have hout : encodeQuantumGate (QGate.toffoli (m := dcTotal n)
      ⟨a1 * n ^ 2 + b1 * n + c1, hlt1⟩ ⟨a2 * n ^ 2 + b2 * n + c2, hlt2⟩ ⟨a3 * n ^ 2 + b3 * n + c3, hlt3⟩
      (fun e => hne13 (congrArg Fin.val e)) (fun e => hne23 (congrArg Fin.val e))) =
      encodeQuantumGates (compile (dcTotal n)
        [AG.ccx (a1 * n ^ 2 + b1 * n + c1) (a2 * n ^ 2 + b2 * n + c2) (a3 * n ^ 2 + b3 * n + c3)]) := by
    rw [encodeQuantumGates_compile_ccx hlt1 hlt2 hlt3 hne13 hne23 []]; simp [compile, encodeQuantumGates]
  rw [hout] at hseq
  refine ⟨ρF, hcF, runs_mono ?_ hseq⟩
  have hsq : n ^ 2 ≤ (n + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ n) 2
  have hlin : n ≤ (n + 1) ^ 2 := by
    have : n + 1 ≤ (n + 1) ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
    omega
  unfold dcTotal at hlt1 hlt2 hlt3 ⊢; omega

/-- Part 1 of `emitGeqBlock`: emit `copyG B P (n + 2)`. -/
def emitGeqP1 (cb db cp dp : Nat) : Stmt 16 :=
  .seq (addLin 0 1 12 1 2)
  (.seq (addLin 0 2 12 cb db)
  (.seq (addLin 0 3 12 cp dp)
  (.seq (emitCopyG 1 2 3 13 14 15 16) zeroWork12)))

/-- Part 2 of `emitGeqBlock`: emit `notG P (n + 2) ++ [.x (P + n + 2)]`. -/
def emitGeqP2 (cp dp : Nat) : Stmt 16 :=
  .seq (addLin 0 1 12 1 2)
  (.seq (addLin 0 2 12 cp dp)
  (.seq (emitNotG 1 2 13 14 15 16)
  (.seq (emitQX 2 13 14 15 16) zeroWork12)))

/-- Part 3 of `emitGeqBlock`: emit `addG A P (P + n + 2) (P + 2*n + 5) (n + 2)`. -/
def emitGeqP3 (ca da cp dp : Nat) : Stmt 16 :=
  .seq (addLin 0 1 12 1 2)
  (.seq (addLin 0 2 12 ca da)
  (.seq (addLin 0 3 12 cp dp)
  (.seq (addLin 0 4 12 (cp + 1) (dp + 2))
  (.seq (addLin 0 5 12 (cp + 1) (dp + 3))
  (.seq (addLin 0 6 12 (cp + 2) (dp + 5))
  (.seq (emitAddG 1 2 3 4 5 6 13 14 15 16) zeroWork12))))))

/-- Emit `geqG (ca*n+da) (cb*n+db) (n+2) (cp*n+dp)` from `Clean16`, returning `Clean16`. -/
def emitGeqBlock (ca da cb db cp dp : Nat) : Stmt 16 :=
  .seq (emitGeqP1 cb db cp dp) (.seq (emitGeqP2 cp dp) (emitGeqP3 ca da cp dp))

private theorem hn2_bound (n : Nat) : (n + 2) * (n + 2) ≤ 4 * (n + 1) ^ 2 := by
  have : n + 2 ≤ 2 * (n + 1) := by omega
  calc (n + 2) * (n + 2) ≤ (2 * (n + 1)) * (2 * (n + 1)) := Nat.mul_le_mul this this
    _ = (2 * 2) * ((n + 1) * (n + 1)) := by ac_rfl
    _ = 4 * (n + 1) ^ 2 := by rw [Nat.pow_two]

private theorem hn_le_sq (n : Nat) : n ≤ (n + 1) ^ 2 := by
  have : n + 1 ≤ (n + 1) ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
  omega

private theorem emitGeqP1_spec (cb db cp dp n : Nat) (ρ : Regs 16) (hc : Clean16 n ρ)
    (hcb : cb ≤ 20) (hdb : db ≤ 40) (hcp : cp ≤ 20) (hdp : dp ≤ 40)
    (hBm : cb * n + db + (n + 2) ≤ dcTotal n) (hPm : cp * n + dp + (n + 2) ≤ dcTotal n)
    (hBP : cb * n + db ≠ cp * n + dp) :
    ∃ ρ', Clean16 n ρ' ∧
      Runs [] (emitGeqP1 cb db cp dp) ρ 0 ρ' 0 (30000 * (n + 1) ^ 2 + 10000)
        (encodeQuantumGates (compile (dcTotal n) (copyG (cb * n + db) (cp * n + dp) (n + 2)))) := by
  set B := cb * n + db
  set P := cp * n + dp
  have hB_le : B ≤ 20 * n + 40 := by have := Nat.mul_le_mul_right n hcb; omega
  have hP_le : P ≤ 20 * n + 40 := by have := Nat.mul_le_mul_right n hcp; omega
  have p1 := addLin_zero 1 12 (by decide) (by decide) (by decide) 1 2 n ρ hc.1 (hc.2 1 (by decide)) (hc.2 12 (by decide))
  set ρ1 := setR ρ 1 (1 * n + 2)
  have p2 := addLin_zero 2 12 (by decide) (by decide) (by decide) cb db n ρ1
    (by simp [ρ1, setR_other, hc.1]) (by simp [ρ1, setR_other, hc.2 2 (by decide)]) (by simp [ρ1, setR_other, hc.2 12 (by decide)])
  set ρ2 := setR ρ1 2 B
  have p3 := addLin_zero 3 12 (by decide) (by decide) (by decide) cp dp n ρ2
    (by simp [ρ2, ρ1, setR_other, hc.1]) (by simp [ρ2, ρ1, setR_other, hc.2 3 (by decide)]) (by simp [ρ2, ρ1, setR_other, hc.2 12 (by decide)])
  set ρ3 := setR ρ2 3 P
  have p4 := emitCopyG_spec (m := dcTotal n) (w := []) (1 : Fin 17) 2 3 13 14 15 16
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (n + 2) B P hBm hPm hBP ρ3 0
    (by simp [ρ3, ρ2, ρ1, setR_other, setR_same]) (by simp [ρ3, ρ2, setR_other, setR_same]) (by simp [ρ3, setR_same])
    (by simp [ρ3, ρ2, ρ1, setR_other, hc.2 13 (by decide)]) (by simp [ρ3, ρ2, ρ1, setR_other, hc.2 14 (by decide)])
    (by simp [ρ3, ρ2, ρ1, setR_other, hc.2 15 (by decide)]) (by simp [ρ3, ρ2, ρ1, setR_other, hc.2 16 (by decide)])
  set ρ4 := setR (setR (setR ρ3 2 (B + (n + 2))) 3 (P + (n + 2))) 1 0
  have hB4 : ∀ i : Fin 17, i ≠ 0 → ρ4 i ≤ 25 * n + 50 :=
    setR_le_bound _ 1 _ _ (by omega) (setR_le_bound _ 3 _ _ (by omega) (setR_le_bound _ 2 _ _ (by omega)
      (setR_le_bound _ 3 _ _ (by omega) (setR_le_bound _ 2 _ _ (by omega)
        (setR_le_bound _ 1 _ _ (by omega) (fun i hi => by rw [hc.2 i hi]; omega))))))
  obtain ⟨ρF, hcF, p5⟩ := zeroWork12_spec n ρ4
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hc.1])
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hc.2 13 (by decide)])
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hc.2 14 (by decide)])
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hc.2 15 (by decide)])
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hc.2 16 (by decide)]) (25 * n + 50) hB4
  have hseq := runs_seq p1 (runs_seq p2 (runs_seq p3 (runs_seq p4 p5)))
  simp only [List.nil_append, List.append_nil] at hseq
  refine ⟨ρF, hcF, runs_mono ?_ hseq⟩
  have hlin := hn_le_sq n
  have hn2 := hn2_bound n
  have hm1 : (n + 2) * (96 * (B + (n + 2)) + 96 * (P + (n + 2)) + 27) ≤ 17000 * (n + 1) ^ 2 := by
    calc (n + 2) * (96 * (B + (n + 2)) + 96 * (P + (n + 2)) + 27)
        ≤ (n + 2) * (4100 * (n + 2)) := Nat.mul_le_mul_left _ (by omega)
      _ = 4100 * ((n + 2) * (n + 2)) := by ac_rfl
      _ ≤ 4100 * (4 * (n + 1) ^ 2) := Nat.mul_le_mul_left _ hn2
      _ ≤ 17000 * (n + 1) ^ 2 := by omega
  have hcb_n : cb * (16 * n + 10) ≤ 20 * (16 * n + 10) := Nat.mul_le_mul_right _ hcb
  have hcp_n : cp * (16 * n + 10) ≤ 20 * (16 * n + 10) := Nat.mul_le_mul_right _ hcp
  omega

private theorem emitGeqP2_spec (cp dp n : Nat) (ρ : Regs 16) (hc : Clean16 n ρ)
    (hcp : cp ≤ 20) (hdp : dp ≤ 40) (hPm : cp * n + dp + (n + 2) + 1 ≤ dcTotal n) :
    ∃ ρ', Clean16 n ρ' ∧
      Runs [] (emitGeqP2 cp dp) ρ 0 ρ' 0 (20000 * (n + 1) ^ 2 + 10000)
        (encodeQuantumGates (compile (dcTotal n)
          (notG (cp * n + dp) (n + 2) ++ [AG.x (cp * n + dp + (n + 2))]))) := by
  set P := cp * n + dp
  have hP_le : P ≤ 20 * n + 40 := by have := Nat.mul_le_mul_right n hcp; omega
  have p1 := addLin_zero 1 12 (by decide) (by decide) (by decide) 1 2 n ρ hc.1 (hc.2 1 (by decide)) (hc.2 12 (by decide))
  set ρ1 := setR ρ 1 (1 * n + 2)
  have p2 := addLin_zero 2 12 (by decide) (by decide) (by decide) cp dp n ρ1
    (by simp [ρ1, setR_other, hc.1]) (by simp [ρ1, setR_other, hc.2 2 (by decide)]) (by simp [ρ1, setR_other, hc.2 12 (by decide)])
  set ρ2 := setR ρ1 2 P
  have p3 := emitNotG_spec (m := dcTotal n) (w := []) (1 : Fin 17) 2 13 14 15 16
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (n + 2) P (by omega) ρ2 0
    (by simp [ρ2, ρ1, setR_other, setR_same]) (by simp [ρ2, setR_same])
    (by simp [ρ2, ρ1, setR_other, hc.2 13 (by decide)]) (by simp [ρ2, ρ1, setR_other, hc.2 14 (by decide)])
    (by simp [ρ2, ρ1, setR_other, hc.2 15 (by decide)]) (by simp [ρ2, ρ1, setR_other, hc.2 16 (by decide)])
  set ρ3 := setR (setR ρ2 2 (P + (n + 2))) 1 0
  have p4 := emitQX_spec (m := dcTotal n) (w := []) (2 : Fin 17) 13 14 15 16
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ3 0 (by simp [ρ3, ρ2, ρ1, setR_other, hc.2 13 (by decide)])
    (by simp [ρ3, ρ2, ρ1, setR_other, hc.2 14 (by decide)])
    (by simp [ρ3, ρ2, ρ1, setR_other, hc.2 15 (by decide)])
    (by simp [ρ3, ρ2, ρ1, setR_other, hc.2 16 (by decide)])
    ⟨P + (n + 2), by omega⟩ (by simp [ρ3, setR_other, setR_same])
  have hB3 : ∀ i : Fin 17, i ≠ 0 → ρ3 i ≤ 25 * n + 50 :=
    setR_le_bound _ 1 _ _ (by omega) (setR_le_bound _ 2 _ _ (by omega)
      (setR_le_bound _ 2 _ _ (by omega) (setR_le_bound _ 1 _ _ (by omega) (fun i hi => by rw [hc.2 i hi]; omega))))
  obtain ⟨ρF, hcF, p5⟩ := zeroWork12_spec n ρ3
    (by simp [ρ3, ρ2, ρ1, setR_other, hc.1])
    (by simp [ρ3, ρ2, ρ1, setR_other, hc.2 13 (by decide)])
    (by simp [ρ3, ρ2, ρ1, setR_other, hc.2 14 (by decide)])
    (by simp [ρ3, ρ2, ρ1, setR_other, hc.2 15 (by decide)])
    (by simp [ρ3, ρ2, ρ1, setR_other, hc.2 16 (by decide)]) (25 * n + 50) hB3
  have hseq := runs_seq p1 (runs_seq p2 (runs_seq p3 (runs_seq p4 p5)))
  simp only [List.nil_append, List.append_nil] at hseq
  have hout :
      encodeQuantumGates (compile (dcTotal n) (notG P (n + 2))) ++
        encodeQuantumGate (QGate.x (m := dcTotal n) ⟨P + (n + 2), by omega⟩) =
      encodeQuantumGates (compile (dcTotal n) (notG P (n + 2) ++ [AG.x (P + (n + 2))])) := by
    rw [encodeQuantumGates_compile_append, encodeQuantumGates_compile_x (by omega) []]
    simp [compile, encodeQuantumGates]
  rw [hout] at hseq
  refine ⟨ρF, hcF, runs_mono ?_ hseq⟩
  have hlin := hn_le_sq n
  have hn2 := hn2_bound n
  have hm2 : (n + 2) * (96 * (P + (n + 2)) + 17) ≤ 9000 * (n + 1) ^ 2 := by
    calc (n + 2) * (96 * (P + (n + 2)) + 17)
        ≤ (n + 2) * (2100 * (n + 2)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2100 * ((n + 2) * (n + 2)) := by ac_rfl
      _ ≤ 2100 * (4 * (n + 1) ^ 2) := Nat.mul_le_mul_left _ hn2
      _ ≤ 9000 * (n + 1) ^ 2 := by omega
  have hcp_n : cp * (16 * n + 10) ≤ 20 * (16 * n + 10) := Nat.mul_le_mul_right _ hcp
  omega

private theorem emitGeqP3_spec (ca da cp dp n : Nat) (ρ : Regs 16) (hc : Clean16 n ρ)
    (hca : ca ≤ 20) (hda : da ≤ 40) (hcp : cp ≤ 20) (hdp : dp ≤ 40)
    (hAm : ca * n + da + (n + 2) ≤ dcTotal n)
    (hPm : cp * n + dp + geqSize (n + 2) ≤ dcTotal n)
    (hAP : ca * n + da ≠ cp * n + dp + 2 * (n + 2) + 1)
    (hAC : ca * n + da ≠ cp * n + dp + (n + 2) + 1) :
    ∃ ρ', Clean16 n ρ' ∧
      Runs [] (emitGeqP3 ca da cp dp) ρ 0 ρ' 0 (180000 * (n + 1) ^ 2 + 20000)
        (encodeQuantumGates (compile (dcTotal n)
          (addG (ca * n + da) (cp * n + dp) (cp * n + dp + (n + 2)) (cp * n + dp + 2 * (n + 2) + 1) (n + 2)))) := by
  set A := ca * n + da
  set P := cp * n + dp
  have hgs : geqSize (n + 2) = 3 * n + 7 := by unfold geqSize; omega
  have hA_le : A ≤ 20 * n + 40 := by have := Nat.mul_le_mul_right n hca; omega
  have hP_le : P ≤ 20 * n + 40 := by have := Nat.mul_le_mul_right n hcp; omega
  have p1 := addLin_zero 1 12 (by decide) (by decide) (by decide) 1 2 n ρ hc.1 (hc.2 1 (by decide)) (hc.2 12 (by decide))
  set ρ1 := setR ρ 1 (1 * n + 2)
  have p2 := addLin_zero 2 12 (by decide) (by decide) (by decide) ca da n ρ1
    (by simp [ρ1, setR_other, hc.1]) (by simp [ρ1, setR_other, hc.2 2 (by decide)]) (by simp [ρ1, setR_other, hc.2 12 (by decide)])
  set ρ2 := setR ρ1 2 A
  have p3 := addLin_zero 3 12 (by decide) (by decide) (by decide) cp dp n ρ2
    (by simp [ρ2, ρ1, setR_other, hc.1]) (by simp [ρ2, ρ1, setR_other, hc.2 3 (by decide)]) (by simp [ρ2, ρ1, setR_other, hc.2 12 (by decide)])
  set ρ3 := setR ρ2 3 P
  have p4 := addLin_zero 4 12 (by decide) (by decide) (by decide) (cp + 1) (dp + 2) n ρ3
    (by simp [ρ3, ρ2, ρ1, setR_other, hc.1]) (by simp [ρ3, ρ2, ρ1, setR_other, hc.2 4 (by decide)]) (by simp [ρ3, ρ2, ρ1, setR_other, hc.2 12 (by decide)])
  set ρ4 := setR ρ3 4 ((cp + 1) * n + (dp + 2))
  have p5 := addLin_zero 5 12 (by decide) (by decide) (by decide) (cp + 1) (dp + 3) n ρ4
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hc.1]) (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hc.2 5 (by decide)]) (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hc.2 12 (by decide)])
  set ρ5 := setR ρ4 5 ((cp + 1) * n + (dp + 3))
  have p6 := addLin_zero 6 12 (by decide) (by decide) (by decide) (cp + 2) (dp + 5) n ρ5
    (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.1]) (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2 6 (by decide)]) (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2 12 (by decide)])
  set ρ6 := setR ρ5 6 ((cp + 2) * n + (dp + 5))
  have p7 := emitAddG_spec (m := dcTotal n) (w := []) (1 : Fin 17) 2 3 4 5 6 13 14 15 16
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
    (n + 2) A P (P + (n + 2)) (P + 2 * (n + 2) + 1) hAm (by omega) (by omega) (by omega)
    hAP (by omega) (by omega) hAC (by omega) ρ6 0
    (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, setR_same])
    (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, setR_other, setR_same])
    (by simp [ρ6, ρ5, ρ4, ρ3, setR_other, setR_same])
    (by simp [ρ6, ρ5, ρ4, setR_other, setR_same, P]; rw [Nat.add_mul, Nat.one_mul]; omega)
    (by simp [ρ6, ρ5, setR_other, setR_same, P]; rw [Nat.add_mul, Nat.one_mul]; omega)
    (by simp [ρ6, setR_same, P]; rw [Nat.add_mul]; omega)
    (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2 13 (by decide)])
    (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2 14 (by decide)])
    (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2 15 (by decide)])
    (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2 16 (by decide)])
  set ρ7 := setR (setR (setR (setR (setR (setR ρ6 2 (A + (n + 2))) 3 (P + (n + 2))) 4 (P + (n + 2) + (n + 2)))
    5 (P + (n + 2) + 1 + (n + 2))) 6 (P + 2 * (n + 2) + 1 + (n + 2))) 1 0
  have hB7 : ∀ i : Fin 17, i ≠ 0 → ρ7 i ≤ 25 * n + 60 :=
    setR_le_bound _ 1 _ _ (by omega) (setR_le_bound _ 6 _ _ (by omega) (setR_le_bound _ 5 _ _ (by omega)
      (setR_le_bound _ 4 _ _ (by omega) (setR_le_bound _ 3 _ _ (by omega) (setR_le_bound _ 2 _ _ (by omega)
        (setR_le_bound _ 6 _ _ (by rw [Nat.add_mul]; have := Nat.mul_le_mul_right n hcp; omega)
          (setR_le_bound _ 5 _ _ (by rw [Nat.add_mul, Nat.one_mul]; have := Nat.mul_le_mul_right n hcp; omega)
            (setR_le_bound _ 4 _ _ (by rw [Nat.add_mul, Nat.one_mul]; have := Nat.mul_le_mul_right n hcp; omega)
              (setR_le_bound _ 3 _ _ (by omega) (setR_le_bound _ 2 _ _ (by omega)
                (setR_le_bound _ 1 _ _ (by omega) (fun i hi => by rw [hc.2 i hi]; omega))))))))))))
  obtain ⟨ρF, hcF, p8⟩ := zeroWork12_spec n ρ7
    (by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.1])
    (by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2 13 (by decide)])
    (by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2 14 (by decide)])
    (by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2 15 (by decide)])
    (by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2 16 (by decide)]) (25 * n + 60) hB7
  have hseq := runs_seq p1 (runs_seq p2 (runs_seq p3 (runs_seq p4 (runs_seq p5 (runs_seq p6 (runs_seq p7 p8))))))
  simp only [List.nil_append, List.append_nil] at hseq
  refine ⟨ρF, hcF, runs_mono ?_ hseq⟩
  have hlin := hn_le_sq n
  have hn2 := hn2_bound n
  have hm3 : (n + 2) * (384 * (A + (n + 2)) + 384 * (P + (n + 2)) +
      600 * (P + (n + 2) + 1 + (n + 2)) + 288 * (P + 2 * (n + 2) + 1 + (n + 2)) + 320) ≤
      160000 * (n + 1) ^ 2 := by
    calc (n + 2) * (384 * (A + (n + 2)) + 384 * (P + (n + 2)) +
          600 * (P + (n + 2) + 1 + (n + 2)) + 288 * (P + 2 * (n + 2) + 1 + (n + 2)) + 320)
        ≤ (n + 2) * (40000 * (n + 2)) := Nat.mul_le_mul_left _ (by omega)
      _ = 40000 * ((n + 2) * (n + 2)) := by ac_rfl
      _ ≤ 40000 * (4 * (n + 1) ^ 2) := Nat.mul_le_mul_left _ hn2
      _ ≤ 160000 * (n + 1) ^ 2 := by omega
  have hca_n : ca * (16 * n + 10) ≤ 20 * (16 * n + 10) := Nat.mul_le_mul_right _ hca
  have hcp_n : cp * (16 * n + 10) ≤ 20 * (16 * n + 10) := Nat.mul_le_mul_right _ hcp
  have hcp1_n : (cp + 1) * (16 * n + 10) ≤ 21 * (16 * n + 10) := Nat.mul_le_mul_right _ (by omega)
  have hcp2_n : (cp + 2) * (16 * n + 10) ≤ 22 * (16 * n + 10) := Nat.mul_le_mul_right _ (by omega)
  omega

private theorem emitGeqBlock_spec (ca da cb db cp dp n : Nat) (ρ : Regs 16) (hc : Clean16 n ρ)
    (hca : ca ≤ 20) (hda : da ≤ 40) (hcb : cb ≤ 20) (hdb : db ≤ 40) (hcp : cp ≤ 20) (hdp : dp ≤ 40)
    (hAm : ca * n + da + (n + 2) ≤ dcTotal n)
    (hBm : cb * n + db + (n + 2) ≤ dcTotal n)
    (hPm : cp * n + dp + geqSize (n + 2) ≤ dcTotal n)
    (hBP : cb * n + db ≠ cp * n + dp)
    (hAP : ca * n + da ≠ cp * n + dp + 2 * (n + 2) + 1)
    (hAC : ca * n + da ≠ cp * n + dp + (n + 2) + 1) :
    ∃ ρ', Clean16 n ρ' ∧
      Runs [] (emitGeqBlock ca da cb db cp dp) ρ 0 ρ' 0 (250000 * (n + 1) ^ 2 + 50000)
        (encodeQuantumGates (compile (dcTotal n)
          (geqG (ca * n + da) (cb * n + db) (n + 2) (cp * n + dp)))) := by
  have hgs : geqSize (n + 2) = 3 * n + 7 := by unfold geqSize; omega
  obtain ⟨ρ1, hc1, r1⟩ := emitGeqP1_spec cb db cp dp n ρ hc hcb hdb hcp hdp hBm (by omega) hBP
  obtain ⟨ρ2, hc2, r2⟩ := emitGeqP2_spec cp dp n ρ1 hc1 hcp hdp (by omega)
  obtain ⟨ρ3, hc3, r3⟩ := emitGeqP3_spec ca da cp dp n ρ2 hc2 hca hda hcp hdp hAm hPm hAP hAC
  have hseq := runs_seq r1 (runs_seq r2 r3)
  have hout :
      encodeQuantumGates (compile (dcTotal n) (copyG (cb * n + db) (cp * n + dp) (n + 2))) ++
      (encodeQuantumGates (compile (dcTotal n) (notG (cp * n + dp) (n + 2) ++ [AG.x (cp * n + dp + (n + 2))])) ++
       encodeQuantumGates (compile (dcTotal n) (addG (ca * n + da) (cp * n + dp) (cp * n + dp + (n + 2)) (cp * n + dp + 2 * (n + 2) + 1) (n + 2)))) =
      encodeQuantumGates (compile (dcTotal n) (geqG (ca * n + da) (cb * n + db) (n + 2) (cp * n + dp))) := by
    unfold geqG; simp only [encodeQuantumGates_compile_append, List.append_assoc]
  rw [hout] at hseq
  exact ⟨ρ3, hc3, runs_mono (by omega) hseq⟩

/-- Part 1 of `emitGeqRevBlock`: emit `(addG ...).reverse`. -/
def emitGeqRevP1 (ca da cp dp : Nat) : Stmt 16 :=
  .seq (addLin 0 1 12 1 2)
  (.seq (addLin 0 2 12 (ca + 1) (da + 2))
  (.seq (addLin 0 3 12 (cp + 1) (dp + 2))
  (.seq (addLin 0 4 12 (cp + 2) (dp + 4))
  (.seq (addLin 0 5 12 (cp + 2) (dp + 5))
  (.seq (addLin 0 6 12 (cp + 3) (dp + 7))
  (.seq (emitAddGRev 1 2 3 4 5 6 13 14 15 16) zeroWork12))))))

/-- Part 2 of `emitGeqRevBlock`: emit `[.x (P + n + 2)] ++ (notG P (n + 2)).reverse`. -/
def emitGeqRevP2 (cp dp : Nat) : Stmt 16 :=
  .seq (addLin 0 1 12 1 2)
  (.seq (addLin 0 2 12 (cp + 1) (dp + 2))
  (.seq (emitQX 2 13 14 15 16)
  (.seq (emitNotGRev 1 2 13 14 15 16) zeroWork12)))

/-- Part 3 of `emitGeqRevBlock`: emit `(copyG B P (n + 2)).reverse`. -/
def emitGeqRevP3 (cb db cp dp : Nat) : Stmt 16 :=
  .seq (addLin 0 1 12 1 2)
  (.seq (addLin 0 2 12 (cb + 1) (db + 2))
  (.seq (addLin 0 3 12 (cp + 1) (dp + 2))
  (.seq (emitCopyGRev 1 2 3 13 14 15 16) zeroWork12)))

/-- Emit `(geqG (ca*n+da) (cb*n+db) (n+2) (cp*n+dp)).reverse` from `Clean16`, returning `Clean16`. -/
def emitGeqRevBlock (ca da cb db cp dp : Nat) : Stmt 16 :=
  .seq (emitGeqRevP1 ca da cp dp) (.seq (emitGeqRevP2 cp dp) (emitGeqRevP3 cb db cp dp))

private theorem emitGeqRevP1_spec (ca da cp dp n : Nat) (ρ : Regs 16) (hc : Clean16 n ρ)
    (hca : ca ≤ 20) (hda : da ≤ 40) (hcp : cp ≤ 20) (hdp : dp ≤ 40)
    (hAm : ca * n + da + (n + 2) ≤ dcTotal n)
    (hPm : cp * n + dp + geqSize (n + 2) ≤ dcTotal n)
    (hAP : ca * n + da ≠ cp * n + dp + 2 * (n + 2) + 1)
    (hAC : ca * n + da ≠ cp * n + dp + (n + 2) + 1) :
    ∃ ρ', Clean16 n ρ' ∧
      Runs [] (emitGeqRevP1 ca da cp dp) ρ 0 ρ' 0 (220000 * (n + 1) ^ 2 + 20000)
        (encodeQuantumGates (compile (dcTotal n)
          (addG (ca * n + da) (cp * n + dp) (cp * n + dp + (n + 2)) (cp * n + dp + 2 * (n + 2) + 1) (n + 2)).reverse)) := by
  set A := ca * n + da
  set P := cp * n + dp
  have hgs : geqSize (n + 2) = 3 * n + 7 := by unfold geqSize; omega
  have hA_le : A ≤ 20 * n + 40 := by have := Nat.mul_le_mul_right n hca; omega
  have hP_le : P ≤ 20 * n + 40 := by have := Nat.mul_le_mul_right n hcp; omega
  have p1 := addLin_zero 1 12 (by decide) (by decide) (by decide) 1 2 n ρ hc.1 (hc.2 1 (by decide)) (hc.2 12 (by decide))
  set ρ1 := setR ρ 1 (1 * n + 2)
  have p2 := addLin_zero 2 12 (by decide) (by decide) (by decide) (ca + 1) (da + 2) n ρ1
    (by simp [ρ1, setR_other, hc.1]) (by simp [ρ1, setR_other, hc.2 2 (by decide)]) (by simp [ρ1, setR_other, hc.2 12 (by decide)])
  set ρ2 := setR ρ1 2 ((ca + 1) * n + (da + 2))
  have p3 := addLin_zero 3 12 (by decide) (by decide) (by decide) (cp + 1) (dp + 2) n ρ2
    (by simp [ρ2, ρ1, setR_other, hc.1]) (by simp [ρ2, ρ1, setR_other, hc.2 3 (by decide)]) (by simp [ρ2, ρ1, setR_other, hc.2 12 (by decide)])
  set ρ3 := setR ρ2 3 ((cp + 1) * n + (dp + 2))
  have p4 := addLin_zero 4 12 (by decide) (by decide) (by decide) (cp + 2) (dp + 4) n ρ3
    (by simp [ρ3, ρ2, ρ1, setR_other, hc.1]) (by simp [ρ3, ρ2, ρ1, setR_other, hc.2 4 (by decide)]) (by simp [ρ3, ρ2, ρ1, setR_other, hc.2 12 (by decide)])
  set ρ4 := setR ρ3 4 ((cp + 2) * n + (dp + 4))
  have p5 := addLin_zero 5 12 (by decide) (by decide) (by decide) (cp + 2) (dp + 5) n ρ4
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hc.1]) (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hc.2 5 (by decide)]) (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hc.2 12 (by decide)])
  set ρ5 := setR ρ4 5 ((cp + 2) * n + (dp + 5))
  have p6 := addLin_zero 6 12 (by decide) (by decide) (by decide) (cp + 3) (dp + 7) n ρ5
    (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.1]) (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2 6 (by decide)]) (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2 12 (by decide)])
  set ρ6 := setR ρ5 6 ((cp + 3) * n + (dp + 7))
  have p7 := emitAddGRev_spec (m := dcTotal n) (w := []) (1 : Fin 17) 2 3 4 5 6 13 14 15 16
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
    (n + 2) A P (P + (n + 2)) (P + 2 * (n + 2) + 1) hAm (by omega) (by omega) (by omega)
    hAP (by omega) (by omega) hAC (by omega) ρ6 0
    (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, setR_same])
    (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, setR_other, setR_same, A]; rw [Nat.add_mul, Nat.one_mul]; omega)
    (by simp [ρ6, ρ5, ρ4, ρ3, setR_other, setR_same, P]; rw [Nat.add_mul, Nat.one_mul]; omega)
    (by simp [ρ6, ρ5, ρ4, setR_other, setR_same, P]; rw [Nat.add_mul]; omega)
    (by simp [ρ6, ρ5, setR_other, setR_same, P]; rw [Nat.add_mul]; omega)
    (by simp [ρ6, setR_same, P]; rw [Nat.add_mul]; omega)
    (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2 13 (by decide)])
    (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2 14 (by decide)])
    (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2 15 (by decide)])
    (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2 16 (by decide)])
  set ρ7 := setR (setR (setR (setR (setR (setR ρ6 1 0) 2 A) 3 P) 4 (P + (n + 2))) 5 (P + (n + 2) + 1)) 6 (P + 2 * (n + 2) + 1)
  have hB7 : ∀ i : Fin 17, i ≠ 0 → ρ7 i ≤ 25 * n + 60 :=
    setR_le_bound _ 6 _ _ (by omega) (setR_le_bound _ 5 _ _ (by omega) (setR_le_bound _ 4 _ _ (by omega)
      (setR_le_bound _ 3 _ _ (by omega) (setR_le_bound _ 2 _ _ (by omega) (setR_le_bound _ 1 _ _ (by omega)
        (setR_le_bound _ 6 _ _ (by rw [Nat.add_mul]; have := Nat.mul_le_mul_right n hcp; omega)
          (setR_le_bound _ 5 _ _ (by rw [Nat.add_mul]; have := Nat.mul_le_mul_right n hcp; omega)
            (setR_le_bound _ 4 _ _ (by rw [Nat.add_mul]; have := Nat.mul_le_mul_right n hcp; omega)
              (setR_le_bound _ 3 _ _ (by rw [Nat.add_mul, Nat.one_mul]; have := Nat.mul_le_mul_right n hcp; omega)
                (setR_le_bound _ 2 _ _ (by rw [Nat.add_mul, Nat.one_mul]; have := Nat.mul_le_mul_right n hca; omega)
                  (setR_le_bound _ 1 _ _ (by omega) (fun i hi => by rw [hc.2 i hi]; omega))))))))))))
  obtain ⟨ρF, hcF, p8⟩ := zeroWork12_spec n ρ7
    (by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.1])
    (by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2 13 (by decide)])
    (by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2 14 (by decide)])
    (by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2 15 (by decide)])
    (by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2 16 (by decide)]) (25 * n + 60) hB7
  have hseq := runs_seq p1 (runs_seq p2 (runs_seq p3 (runs_seq p4 (runs_seq p5 (runs_seq p6 (runs_seq p7 p8))))))
  simp only [List.nil_append, List.append_nil] at hseq
  refine ⟨ρF, hcF, runs_mono ?_ hseq⟩
  have hlin := hn_le_sq n
  have hn2 := hn2_bound n
  have hm1 : (n + 2) * (384 * (A + (n + 2)) + 384 * (P + (n + 2)) +
      672 * (P + (n + 2) + 1 + (n + 2)) + 384 * (P + 2 * (n + 2) + 1 + (n + 2)) + 300) ≤
      200000 * (n + 1) ^ 2 := by
    calc (n + 2) * (384 * (A + (n + 2)) + 384 * (P + (n + 2)) +
          672 * (P + (n + 2) + 1 + (n + 2)) + 384 * (P + 2 * (n + 2) + 1 + (n + 2)) + 300)
        ≤ (n + 2) * (50000 * (n + 2)) := Nat.mul_le_mul_left _ (by omega)
      _ = 50000 * ((n + 2) * (n + 2)) := by ac_rfl
      _ ≤ 50000 * (4 * (n + 1) ^ 2) := Nat.mul_le_mul_left _ hn2
      _ ≤ 200000 * (n + 1) ^ 2 := by omega
  have hca1 : (ca + 1) * (16 * n + 10) ≤ 21 * (16 * n + 10) := Nat.mul_le_mul_right _ (by omega)
  have hcp1 : (cp + 1) * (16 * n + 10) ≤ 21 * (16 * n + 10) := Nat.mul_le_mul_right _ (by omega)
  have hcp2 : (cp + 2) * (16 * n + 10) ≤ 22 * (16 * n + 10) := Nat.mul_le_mul_right _ (by omega)
  have hcp3 : (cp + 3) * (16 * n + 10) ≤ 23 * (16 * n + 10) := Nat.mul_le_mul_right _ (by omega)
  omega

private theorem emitGeqRevP2_spec (cp dp n : Nat) (ρ : Regs 16) (hc : Clean16 n ρ)
    (hcp : cp ≤ 20) (hdp : dp ≤ 40) (hPm : cp * n + dp + (n + 2) + 1 ≤ dcTotal n) :
    ∃ ρ', Clean16 n ρ' ∧
      Runs [] (emitGeqRevP2 cp dp) ρ 0 ρ' 0 (20000 * (n + 1) ^ 2 + 10000)
        (encodeQuantumGates (compile (dcTotal n)
          ([AG.x (cp * n + dp + (n + 2))] ++ (notG (cp * n + dp) (n + 2)).reverse))) := by
  set P := cp * n + dp
  have hP_le : P ≤ 20 * n + 40 := by have := Nat.mul_le_mul_right n hcp; omega
  have p1 := addLin_zero 1 12 (by decide) (by decide) (by decide) 1 2 n ρ hc.1 (hc.2 1 (by decide)) (hc.2 12 (by decide))
  set ρ1 := setR ρ 1 (1 * n + 2)
  have p2 := addLin_zero 2 12 (by decide) (by decide) (by decide) (cp + 1) (dp + 2) n ρ1
    (by simp [ρ1, setR_other, hc.1]) (by simp [ρ1, setR_other, hc.2 2 (by decide)]) (by simp [ρ1, setR_other, hc.2 12 (by decide)])
  set ρ2 := setR ρ1 2 ((cp + 1) * n + (dp + 2))
  have hρ2_2 : ρ2 2 = P + (n + 2) := by simp [ρ2, setR_same, P]; rw [Nat.add_mul, Nat.one_mul]; omega
  have p3 := emitQX_spec (m := dcTotal n) (w := []) (2 : Fin 17) 13 14 15 16
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ2 0 (by simp [ρ2, ρ1, setR_other, hc.2 13 (by decide)])
    (by simp [ρ2, ρ1, setR_other, hc.2 14 (by decide)])
    (by simp [ρ2, ρ1, setR_other, hc.2 15 (by decide)])
    (by simp [ρ2, ρ1, setR_other, hc.2 16 (by decide)])
    ⟨P + (n + 2), by omega⟩ hρ2_2
  have p4 := emitNotGRev_spec (m := dcTotal n) (w := []) (1 : Fin 17) 2 13 14 15 16
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (n + 2) P (by omega) ρ2 0
    (by simp [ρ2, ρ1, setR_other, setR_same]) hρ2_2
    (by simp [ρ2, ρ1, setR_other, hc.2 13 (by decide)])
    (by simp [ρ2, ρ1, setR_other, hc.2 14 (by decide)])
    (by simp [ρ2, ρ1, setR_other, hc.2 15 (by decide)])
    (by simp [ρ2, ρ1, setR_other, hc.2 16 (by decide)])
  set ρ3 := setR (setR ρ2 1 0) 2 P
  have hB3 : ∀ i : Fin 17, i ≠ 0 → ρ3 i ≤ 25 * n + 60 :=
    setR_le_bound _ 2 _ _ (by omega) (setR_le_bound _ 1 _ _ (by omega)
      (setR_le_bound _ 2 _ _ (by rw [Nat.add_mul, Nat.one_mul]; have := Nat.mul_le_mul_right n hcp; omega)
        (setR_le_bound _ 1 _ _ (by omega) (fun i hi => by rw [hc.2 i hi]; omega))))
  obtain ⟨ρF, hcF, p5⟩ := zeroWork12_spec n ρ3
    (by simp [ρ3, ρ2, ρ1, setR_other, hc.1])
    (by simp [ρ3, ρ2, ρ1, setR_other, hc.2 13 (by decide)])
    (by simp [ρ3, ρ2, ρ1, setR_other, hc.2 14 (by decide)])
    (by simp [ρ3, ρ2, ρ1, setR_other, hc.2 15 (by decide)])
    (by simp [ρ3, ρ2, ρ1, setR_other, hc.2 16 (by decide)]) (25 * n + 60) hB3
  have hseq := runs_seq p1 (runs_seq p2 (runs_seq p3 (runs_seq p4 p5)))
  simp only [List.nil_append, List.append_nil] at hseq
  have hout :
      encodeQuantumGate (QGate.x (m := dcTotal n) ⟨P + (n + 2), by omega⟩) ++
        encodeQuantumGates (compile (dcTotal n) (notG P (n + 2)).reverse) =
      encodeQuantumGates (compile (dcTotal n) ([AG.x (P + (n + 2))] ++ (notG P (n + 2)).reverse)) := by
    rw [encodeQuantumGates_compile_append, encodeQuantumGates_compile_x (by omega) []]
    simp [compile, encodeQuantumGates]
  rw [hout] at hseq
  refine ⟨ρF, hcF, runs_mono ?_ hseq⟩
  have hlin := hn_le_sq n
  have hn2 := hn2_bound n
  have hm2 : (n + 2) * (96 * (P + (n + 2)) + 30) ≤ 10000 * (n + 1) ^ 2 := by
    calc (n + 2) * (96 * (P + (n + 2)) + 30)
        ≤ (n + 2) * (2500 * (n + 2)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2500 * ((n + 2) * (n + 2)) := by ac_rfl
      _ ≤ 2500 * (4 * (n + 1) ^ 2) := Nat.mul_le_mul_left _ hn2
      _ ≤ 10000 * (n + 1) ^ 2 := by omega
  have hcp1 : (cp + 1) * (16 * n + 10) ≤ 21 * (16 * n + 10) := Nat.mul_le_mul_right _ (by omega)
  omega

private theorem emitGeqRevP3_spec (cb db cp dp n : Nat) (ρ : Regs 16) (hc : Clean16 n ρ)
    (hcb : cb ≤ 20) (hdb : db ≤ 40) (hcp : cp ≤ 20) (hdp : dp ≤ 40)
    (hBm : cb * n + db + (n + 2) ≤ dcTotal n) (hPm : cp * n + dp + (n + 2) ≤ dcTotal n)
    (hBP : cb * n + db ≠ cp * n + dp) :
    ∃ ρ', Clean16 n ρ' ∧
      Runs [] (emitGeqRevP3 cb db cp dp) ρ 0 ρ' 0 (30000 * (n + 1) ^ 2 + 10000)
        (encodeQuantumGates (compile (dcTotal n) (copyG (cb * n + db) (cp * n + dp) (n + 2)).reverse)) := by
  set B := cb * n + db
  set P := cp * n + dp
  have hB_le : B ≤ 20 * n + 40 := by have := Nat.mul_le_mul_right n hcb; omega
  have hP_le : P ≤ 20 * n + 40 := by have := Nat.mul_le_mul_right n hcp; omega
  have p1 := addLin_zero 1 12 (by decide) (by decide) (by decide) 1 2 n ρ hc.1 (hc.2 1 (by decide)) (hc.2 12 (by decide))
  set ρ1 := setR ρ 1 (1 * n + 2)
  have p2 := addLin_zero 2 12 (by decide) (by decide) (by decide) (cb + 1) (db + 2) n ρ1
    (by simp [ρ1, setR_other, hc.1]) (by simp [ρ1, setR_other, hc.2 2 (by decide)]) (by simp [ρ1, setR_other, hc.2 12 (by decide)])
  set ρ2 := setR ρ1 2 ((cb + 1) * n + (db + 2))
  have p3 := addLin_zero 3 12 (by decide) (by decide) (by decide) (cp + 1) (dp + 2) n ρ2
    (by simp [ρ2, ρ1, setR_other, hc.1]) (by simp [ρ2, ρ1, setR_other, hc.2 3 (by decide)]) (by simp [ρ2, ρ1, setR_other, hc.2 12 (by decide)])
  set ρ3 := setR ρ2 3 ((cp + 1) * n + (dp + 2))
  have p4 := emitCopyGRev_spec (m := dcTotal n) (w := []) (1 : Fin 17) 2 3 13 14 15 16
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (n + 2) B P hBm hPm hBP ρ3 0
    (by simp [ρ3, ρ2, ρ1, setR_other, setR_same])
    (by simp [ρ3, ρ2, setR_other, setR_same, B]; rw [Nat.add_mul, Nat.one_mul]; omega)
    (by simp [ρ3, setR_same, P]; rw [Nat.add_mul, Nat.one_mul]; omega)
    (by simp [ρ3, ρ2, ρ1, setR_other, hc.2 13 (by decide)])
    (by simp [ρ3, ρ2, ρ1, setR_other, hc.2 14 (by decide)])
    (by simp [ρ3, ρ2, ρ1, setR_other, hc.2 15 (by decide)])
    (by simp [ρ3, ρ2, ρ1, setR_other, hc.2 16 (by decide)])
  set ρ4 := setR (setR (setR ρ3 1 0) 2 B) 3 P
  have hB4 : ∀ i : Fin 17, i ≠ 0 → ρ4 i ≤ 25 * n + 60 :=
    setR_le_bound _ 3 _ _ (by omega) (setR_le_bound _ 2 _ _ (by omega) (setR_le_bound _ 1 _ _ (by omega)
      (setR_le_bound _ 3 _ _ (by rw [Nat.add_mul, Nat.one_mul]; have := Nat.mul_le_mul_right n hcp; omega)
        (setR_le_bound _ 2 _ _ (by rw [Nat.add_mul, Nat.one_mul]; have := Nat.mul_le_mul_right n hcb; omega)
          (setR_le_bound _ 1 _ _ (by omega) (fun i hi => by rw [hc.2 i hi]; omega))))))
  obtain ⟨ρF, hcF, p5⟩ := zeroWork12_spec n ρ4
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hc.1])
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hc.2 13 (by decide)])
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hc.2 14 (by decide)])
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hc.2 15 (by decide)])
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hc.2 16 (by decide)]) (25 * n + 60) hB4
  have hseq := runs_seq p1 (runs_seq p2 (runs_seq p3 (runs_seq p4 p5)))
  simp only [List.nil_append, List.append_nil] at hseq
  refine ⟨ρF, hcF, runs_mono ?_ hseq⟩
  have hlin := hn_le_sq n
  have hn2 := hn2_bound n
  have hm3 : (n + 2) * (96 * (B + (n + 2)) + 96 * (P + (n + 2)) + 40) ≤ 20000 * (n + 1) ^ 2 := by
    calc (n + 2) * (96 * (B + (n + 2)) + 96 * (P + (n + 2)) + 40)
        ≤ (n + 2) * (5000 * (n + 2)) := Nat.mul_le_mul_left _ (by omega)
      _ = 5000 * ((n + 2) * (n + 2)) := by ac_rfl
      _ ≤ 5000 * (4 * (n + 1) ^ 2) := Nat.mul_le_mul_left _ hn2
      _ ≤ 20000 * (n + 1) ^ 2 := by omega
  have hcb1 : (cb + 1) * (16 * n + 10) ≤ 21 * (16 * n + 10) := Nat.mul_le_mul_right _ (by omega)
  have hcp1 : (cp + 1) * (16 * n + 10) ≤ 21 * (16 * n + 10) := Nat.mul_le_mul_right _ (by omega)
  omega

private theorem emitGeqRevBlock_spec (ca da cb db cp dp n : Nat) (ρ : Regs 16) (hc : Clean16 n ρ)
    (hca : ca ≤ 20) (hda : da ≤ 40) (hcb : cb ≤ 20) (hdb : db ≤ 40) (hcp : cp ≤ 20) (hdp : dp ≤ 40)
    (hAm : ca * n + da + (n + 2) ≤ dcTotal n)
    (hBm : cb * n + db + (n + 2) ≤ dcTotal n)
    (hPm : cp * n + dp + geqSize (n + 2) ≤ dcTotal n)
    (hBP : cb * n + db ≠ cp * n + dp)
    (hAP : ca * n + da ≠ cp * n + dp + 2 * (n + 2) + 1)
    (hAC : ca * n + da ≠ cp * n + dp + (n + 2) + 1) :
    ∃ ρ', Clean16 n ρ' ∧
      Runs [] (emitGeqRevBlock ca da cb db cp dp) ρ 0 ρ' 0 (300000 * (n + 1) ^ 2 + 50000)
        (encodeQuantumGates (compile (dcTotal n)
          (geqG (ca * n + da) (cb * n + db) (n + 2) (cp * n + dp)).reverse)) := by
  have hgs : geqSize (n + 2) = 3 * n + 7 := by unfold geqSize; omega
  obtain ⟨ρ1, hc1, r1⟩ := emitGeqRevP1_spec ca da cp dp n ρ hc hca hda hcp hdp hAm hPm hAP hAC
  obtain ⟨ρ2, hc2, r2⟩ := emitGeqRevP2_spec cp dp n ρ1 hc1 hcp hdp (by omega)
  obtain ⟨ρ3, hc3, r3⟩ := emitGeqRevP3_spec cb db cp dp n ρ2 hc2 hcb hdb hcp hdp hBm (by omega) hBP
  have hseq := runs_seq r1 (runs_seq r2 r3)
  have hout :
      encodeQuantumGates (compile (dcTotal n) (addG (ca * n + da) (cp * n + dp) (cp * n + dp + (n + 2)) (cp * n + dp + 2 * (n + 2) + 1) (n + 2)).reverse) ++
      (encodeQuantumGates (compile (dcTotal n) ([AG.x (cp * n + dp + (n + 2))] ++ (notG (cp * n + dp) (n + 2)).reverse)) ++
       encodeQuantumGates (compile (dcTotal n) (copyG (cb * n + db) (cp * n + dp) (n + 2)).reverse)) =
      encodeQuantumGates (compile (dcTotal n) (geqG (ca * n + da) (cb * n + db) (n + 2) (cp * n + dp)).reverse) := by
    unfold geqG; simp only [List.reverse_append, List.reverse_singleton, encodeQuantumGates_compile_append, List.append_assoc]
  rw [hout] at hseq
  exact ⟨ρ3, hc3, runs_mono (by omega) hseq⟩

/-- Modular sub-blocks for `emitDCIsZero` and `emitDCIsZeroRev`. -/
def emitDCNotA : Stmt 16 :=
  .seq (addLin 0 1 12 1 2)
  (.seq (setQuad 2 11 12 5 35 54)
  (.seq (emitNotG 1 2 13 14 15 16) zeroWork12))

def emitDCNotARev : Stmt 16 :=
  .seq (addLin 0 1 12 1 2)
  (.seq (setQuad 2 11 12 5 36 56)
  (.seq (emitNotGRev 1 2 13 14 15 16) zeroWork12))

def emitDCAndFwd : Stmt 16 :=
  .seq (emitCXQuad 5 35 54 5 36 56)
  (.seq (addLin 0 3 12 1 1)
  (.seq (setQuad 2 11 12 5 36 56)
  (.seq (setQuad 4 11 12 5 35 55)
  (.seq (setQuad 5 11 12 5 36 57)
  (.seq (emitAndChainTail 3 2 4 5 13 14 15 16) zeroWork12)))))

def emitDCAndRev : Stmt 16 :=
  .seq (addLin 0 1 12 1 1)
  (.seq (setQuad 2 11 12 5 37 57)
  (.seq (setQuad 3 11 12 5 36 56)
  (.seq (setQuad 4 11 12 5 37 58)
  (.seq (emitAndChainTailRev 1 2 3 4 13 14 15 16)
  (.seq zeroWork12 (emitCXQuad 5 35 54 5 36 56))))))

def emitDCIsZero : Stmt 16 :=
  .seq emitDCNotA
  (.seq emitDCAndFwd
  (.seq (emitCXQuad 5 37 57 5 37 61)
  (.seq emitDCAndRev emitDCNotA)))

def emitDCIsZeroRev : Stmt 16 :=
  .seq emitDCNotARev
  (.seq emitDCAndFwd
  (.seq (emitCXQuad 5 37 57 5 37 61)
  (.seq emitDCAndRev emitDCNotARev)))

private theorem dcTotal_le_quad (n : Nat) : dcTotal n ≤ 70 * (n + 1) ^ 2 := by
  unfold dcTotal
  have : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by
    rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.pow_two]; omega
  omega

private theorem emitDCNotA_spec (n : Nat) (ρ : Regs 16) (hc : Clean16 n ρ) :
    ∃ ρ', Clean16 n ρ' ∧
      Runs [] emitDCNotA ρ 0 ρ' 0 (20000 * (n + 1) ^ 3 + 20000 * (n + 1) ^ 2 + 5000)
        (encodeQuantumGates (compile (dcTotal n) (notG (5 * n ^ 2 + 35 * n + 54) (n + 2)))) := by
  set A := 5 * n ^ 2 + 35 * n + 54
  have hM : dcTotal n = 5 * n ^ 2 + 37 * n + 66 := rfl
  have p1 := addLin_zero 1 12 (by decide) (by decide) (by decide) 1 2 n ρ hc.1 (hc.2 1 (by decide)) (hc.2 12 (by decide))
  set ρ1 := setR ρ 1 (1 * n + 2)
  have p2 := setQuad_spec 2 11 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    5 35 54 n (by decide) (by decide) (by decide) ρ1 (by simp [ρ1, setR_other, hc.1])
    (by simp [ρ1, setR_other, hc.2 2 (by decide)]) (by simp [ρ1, setR_other, hc.2 11 (by decide)])
    (by simp [ρ1, setR_other, hc.2 12 (by decide)])
  set ρ2 := setR ρ1 2 A
  have p3 := emitNotG_spec (m := dcTotal n) (w := []) (1 : Fin 17) 2 13 14 15 16
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (n + 2) A (by omega) ρ2 0
    (by simp [ρ2, ρ1, setR_other, setR_same]) (by simp [ρ2, setR_same])
    (by simp [ρ2, ρ1, setR_other, hc.2 13 (by decide)]) (by simp [ρ2, ρ1, setR_other, hc.2 14 (by decide)])
    (by simp [ρ2, ρ1, setR_other, hc.2 15 (by decide)]) (by simp [ρ2, ρ1, setR_other, hc.2 16 (by decide)])
  set ρ3 := setR (setR ρ2 2 (A + (n + 2))) 1 0
  have hB3 : ∀ i : Fin 17, i ≠ 0 → ρ3 i ≤ dcTotal n :=
    setR_le_bound _ 1 _ _ (by omega) (setR_le_bound _ 2 _ _ (by omega)
      (setR_le_bound _ 2 _ _ (by omega) (setR_le_bound _ 1 _ _ (by omega) (fun i hi => by rw [hc.2 i hi]; omega))))
  obtain ⟨ρF, hcF, p4⟩ := zeroWork12_spec n ρ3
    (by simp [ρ3, ρ2, ρ1, setR_other, hc.1])
    (by simp [ρ3, ρ2, ρ1, setR_other, hc.2 13 (by decide)])
    (by simp [ρ3, ρ2, ρ1, setR_other, hc.2 14 (by decide)])
    (by simp [ρ3, ρ2, ρ1, setR_other, hc.2 15 (by decide)])
    (by simp [ρ3, ρ2, ρ1, setR_other, hc.2 16 (by decide)]) (dcTotal n) hB3
  have hseq := runs_seq p1 (runs_seq p2 (runs_seq p3 p4))
  simp only [List.nil_append, List.append_nil] at hseq
  refine ⟨ρF, hcF, runs_mono ?_ hseq⟩
  have hMle := dcTotal_le_quad n
  have hlin := hn_le_sq n
  have hmul : (n + 2) * (96 * (A + (n + 2)) + 17) ≤ 15000 * (n + 1) ^ 3 := by
    have h1 : 96 * (A + (n + 2)) + 17 ≤ 7000 * (n + 1) ^ 2 := by omega
    have h2 : n + 2 ≤ 2 * (n + 1) := by omega
    calc (n + 2) * (96 * (A + (n + 2)) + 17)
        ≤ (2 * (n + 1)) * (7000 * (n + 1) ^ 2) := Nat.mul_le_mul h2 h1
      _ = (2 * 7000) * ((n + 1) ^ 2 * (n + 1)) := by ac_rfl
      _ = 14000 * (n + 1) ^ 3 := by rw [← Nat.pow_succ]
      _ ≤ 15000 * (n + 1) ^ 3 := by omega
  omega

private theorem emitDCNotARev_spec (n : Nat) (ρ : Regs 16) (hc : Clean16 n ρ) :
    ∃ ρ', Clean16 n ρ' ∧
      Runs [] emitDCNotARev ρ 0 ρ' 0 (20000 * (n + 1) ^ 3 + 20000 * (n + 1) ^ 2 + 5000)
        (encodeQuantumGates (compile (dcTotal n) (notG (5 * n ^ 2 + 35 * n + 54) (n + 2)).reverse)) := by
  set A := 5 * n ^ 2 + 35 * n + 54
  have hM : dcTotal n = 5 * n ^ 2 + 37 * n + 66 := rfl
  have p1 := addLin_zero 1 12 (by decide) (by decide) (by decide) 1 2 n ρ hc.1 (hc.2 1 (by decide)) (hc.2 12 (by decide))
  set ρ1 := setR ρ 1 (1 * n + 2)
  have p2 := setQuad_spec 2 11 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    5 36 56 n (by decide) (by decide) (by decide) ρ1 (by simp [ρ1, setR_other, hc.1])
    (by simp [ρ1, setR_other, hc.2 2 (by decide)]) (by simp [ρ1, setR_other, hc.2 11 (by decide)])
    (by simp [ρ1, setR_other, hc.2 12 (by decide)])
  set ρ2 := setR ρ1 2 (5 * n ^ 2 + 36 * n + 56)
  have p3 := emitNotGRev_spec (m := dcTotal n) (w := []) (1 : Fin 17) 2 13 14 15 16
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (n + 2) A (by omega) ρ2 0
    (by simp [ρ2, ρ1, setR_other, setR_same]) (by simp [ρ2, setR_same, A]; omega)
    (by simp [ρ2, ρ1, setR_other, hc.2 13 (by decide)]) (by simp [ρ2, ρ1, setR_other, hc.2 14 (by decide)])
    (by simp [ρ2, ρ1, setR_other, hc.2 15 (by decide)]) (by simp [ρ2, ρ1, setR_other, hc.2 16 (by decide)])
  set ρ3 := setR (setR ρ2 1 0) 2 A
  have hB3 : ∀ i : Fin 17, i ≠ 0 → ρ3 i ≤ dcTotal n :=
    setR_le_bound _ 2 _ _ (by omega) (setR_le_bound _ 1 _ _ (by omega)
      (setR_le_bound _ 2 _ _ (by omega) (setR_le_bound _ 1 _ _ (by omega) (fun i hi => by rw [hc.2 i hi]; omega))))
  obtain ⟨ρF, hcF, p4⟩ := zeroWork12_spec n ρ3
    (by simp [ρ3, ρ2, ρ1, setR_other, hc.1])
    (by simp [ρ3, ρ2, ρ1, setR_other, hc.2 13 (by decide)])
    (by simp [ρ3, ρ2, ρ1, setR_other, hc.2 14 (by decide)])
    (by simp [ρ3, ρ2, ρ1, setR_other, hc.2 15 (by decide)])
    (by simp [ρ3, ρ2, ρ1, setR_other, hc.2 16 (by decide)]) (dcTotal n) hB3
  have hseq := runs_seq p1 (runs_seq p2 (runs_seq p3 p4))
  simp only [List.nil_append, List.append_nil] at hseq
  refine ⟨ρF, hcF, runs_mono ?_ hseq⟩
  have hMle := dcTotal_le_quad n
  have hlin := hn_le_sq n
  have hmul : (n + 2) * (96 * (A + (n + 2)) + 30) ≤ 15000 * (n + 1) ^ 3 := by
    have h1 : 96 * (A + (n + 2)) + 30 ≤ 7000 * (n + 1) ^ 2 := by omega
    have h2 : n + 2 ≤ 2 * (n + 1) := by omega
    calc (n + 2) * (96 * (A + (n + 2)) + 30)
        ≤ (2 * (n + 1)) * (7000 * (n + 1) ^ 2) := Nat.mul_le_mul h2 h1
      _ = (2 * 7000) * ((n + 1) ^ 2 * (n + 1)) := by ac_rfl
      _ = 14000 * (n + 1) ^ 3 := by rw [← Nat.pow_succ]
      _ ≤ 15000 * (n + 1) ^ 3 := by omega
  omega

private theorem emitDCAndFwd_spec (n : Nat) (ρ : Regs 16) (hc : Clean16 n ρ) :
    ∃ ρ', Clean16 n ρ' ∧
      Runs [] emitDCAndFwd ρ 0 ρ' 0 (30000 * (n + 1) ^ 3 + 120000 * (n + 1) ^ 2 + 50000)
        (encodeQuantumGates (compile (dcTotal n)
          (andChainAux (5 * n ^ 2 + 35 * n + 54) (5 * n ^ 2 + 36 * n + 56) (n + 2)))) := by
  set A := 5 * n ^ 2 + 35 * n + 54
  set pZ := 5 * n ^ 2 + 36 * n + 56
  have hM : dcTotal n = 5 * n ^ 2 + 37 * n + 66 := rfl
  obtain ⟨ρ0, hc0, p0⟩ := emitCXQuad_spec 5 35 54 5 36 56 n ρ hc
    (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have p1 := addLin_zero 3 12 (by decide) (by decide) (by decide) 1 1 n ρ0 hc0.1 (hc0.2 3 (by decide)) (hc0.2 12 (by decide))
  set ρ1 := setR ρ0 3 (1 * n + 1)
  have p2 := setQuad_spec 2 11 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    5 36 56 n (by decide) (by decide) (by decide) ρ1 (by simp [ρ1, setR_other, hc0.1])
    (by simp [ρ1, setR_other, hc0.2 2 (by decide)]) (by simp [ρ1, setR_other, hc0.2 11 (by decide)])
    (by simp [ρ1, setR_other, hc0.2 12 (by decide)])
  set ρ2 := setR ρ1 2 pZ
  have p3 := setQuad_spec 4 11 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    5 35 55 n (by decide) (by decide) (by decide) ρ2 (by simp [ρ2, ρ1, setR_other, hc0.1])
    (by simp [ρ2, ρ1, setR_other, hc0.2 4 (by decide)]) (by simp [ρ2, ρ1, setR_other, hc0.2 11 (by decide)])
    (by simp [ρ2, ρ1, setR_other, hc0.2 12 (by decide)])
  set ρ3 := setR ρ2 4 (5 * n ^ 2 + 35 * n + 55)
  have p4 := setQuad_spec 5 11 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    5 36 57 n (by decide) (by decide) (by decide) ρ3 (by simp [ρ3, ρ2, ρ1, setR_other, hc0.1])
    (by simp [ρ3, ρ2, ρ1, setR_other, hc0.2 5 (by decide)]) (by simp [ρ3, ρ2, ρ1, setR_other, hc0.2 11 (by decide)])
    (by simp [ρ3, ρ2, ρ1, setR_other, hc0.2 12 (by decide)])
  set ρ4 := setR ρ3 5 (5 * n ^ 2 + 36 * n + 57)
  have p5 := emitAndChainTail_spec (m := dcTotal n) (w := []) (3 : Fin 17) 2 4 5 13 14 15 16
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (n + 1) A pZ 0 (by omega) (by omega) (by omega) (Or.inl (by omega)) ρ4 0
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, setR_same])
    (by simp [ρ4, ρ3, ρ2, setR_other, setR_same])
    (by simp [ρ4, ρ3, setR_other, setR_same, A])
    (by simp [ρ4, setR_same, pZ])
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hc0.2 13 (by decide)])
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hc0.2 14 (by decide)])
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hc0.2 15 (by decide)])
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hc0.2 16 (by decide)])
  set ρ5 := setR (setR (setR (setR ρ4 2 (pZ + 0 + (n + 1))) 4 (A + (0 + 1) + (n + 1))) 5 (pZ + (0 + 1) + (n + 1))) 3 0
  have hB5 : ∀ i : Fin 17, i ≠ 0 → ρ5 i ≤ dcTotal n :=
    setR_le_bound _ 3 _ _ (by omega) (setR_le_bound _ 5 _ _ (by omega)
      (setR_le_bound _ 4 _ _ (by omega) (setR_le_bound _ 2 _ _ (by omega)
        (setR_le_bound _ 5 _ _ (by omega) (setR_le_bound _ 4 _ _ (by omega)
          (setR_le_bound _ 2 _ _ (by omega) (setR_le_bound _ 3 _ _ (by omega)
            (fun i hi => by rw [hc0.2 i hi]; omega))))))))
  obtain ⟨ρF, hcF, p6⟩ := zeroWork12_spec n ρ5
    (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc0.1])
    (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc0.2 13 (by decide)])
    (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc0.2 14 (by decide)])
    (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc0.2 15 (by decide)])
    (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc0.2 16 (by decide)]) (dcTotal n) hB5
  have hseq := runs_seq p0 (runs_seq p1 (runs_seq p2 (runs_seq p3 (runs_seq p4 (runs_seq p5 p6)))))
  simp only [List.nil_append, List.append_nil] at hseq
  have hout :
      encodeQuantumGates (compile (dcTotal n) [AG.cx A pZ]) ++
        encodeQuantumGates (compile (dcTotal n) (andChainTail A pZ 0 (n + 1))) =
      encodeQuantumGates (compile (dcTotal n) (andChainAux A pZ (n + 2))) := by
    rw [andChainAux_eq_cx_append_tail A pZ (n + 1), encodeQuantumGates_compile_append]
  rw [hout] at hseq
  refine ⟨ρF, hcF, runs_mono ?_ hseq⟩
  have hMle := dcTotal_le_quad n
  have hlin := hn_le_sq n
  have hmul : (n + 1) * (96 * (pZ + 0 + (n + 1)) + 96 * (A + (0 + 1) + (n + 1)) +
      96 * (pZ + (0 + 1) + (n + 1)) + 50) ≤ 25000 * (n + 1) ^ 3 := by
    have h1 : 96 * (pZ + 0 + (n + 1)) + 96 * (A + (0 + 1) + (n + 1)) +
        96 * (pZ + (0 + 1) + (n + 1)) + 50 ≤ 22000 * (n + 1) ^ 2 := by omega
    calc (n + 1) * (96 * (pZ + 0 + (n + 1)) + 96 * (A + (0 + 1) + (n + 1)) +
          96 * (pZ + (0 + 1) + (n + 1)) + 50)
        ≤ (n + 1) * (22000 * (n + 1) ^ 2) := Nat.mul_le_mul_left _ h1
      _ = 22000 * ((n + 1) ^ 2 * (n + 1)) := by ac_rfl
      _ = 22000 * (n + 1) ^ 3 := by rw [← Nat.pow_succ]
      _ ≤ 25000 * (n + 1) ^ 3 := by omega
  omega

private theorem emitDCAndRev_spec (n : Nat) (ρ : Regs 16) (hc : Clean16 n ρ) :
    ∃ ρ', Clean16 n ρ' ∧
      Runs [] emitDCAndRev ρ 0 ρ' 0 (30000 * (n + 1) ^ 3 + 120000 * (n + 1) ^ 2 + 50000)
        (encodeQuantumGates (compile (dcTotal n)
          (andChainAux (5 * n ^ 2 + 35 * n + 54) (5 * n ^ 2 + 36 * n + 56) (n + 2)).reverse)) := by
  set A := 5 * n ^ 2 + 35 * n + 54
  set pZ := 5 * n ^ 2 + 36 * n + 56
  have hM : dcTotal n = 5 * n ^ 2 + 37 * n + 66 := rfl
  have p1 := addLin_zero 1 12 (by decide) (by decide) (by decide) 1 1 n ρ hc.1 (hc.2 1 (by decide)) (hc.2 12 (by decide))
  set ρ1 := setR ρ 1 (1 * n + 1)
  have p2 := setQuad_spec 2 11 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    5 37 57 n (by decide) (by decide) (by decide) ρ1 (by simp [ρ1, setR_other, hc.1])
    (by simp [ρ1, setR_other, hc.2 2 (by decide)]) (by simp [ρ1, setR_other, hc.2 11 (by decide)])
    (by simp [ρ1, setR_other, hc.2 12 (by decide)])
  set ρ2 := setR ρ1 2 (5 * n ^ 2 + 37 * n + 57)
  have p3 := setQuad_spec 3 11 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    5 36 56 n (by decide) (by decide) (by decide) ρ2 (by simp [ρ2, ρ1, setR_other, hc.1])
    (by simp [ρ2, ρ1, setR_other, hc.2 3 (by decide)]) (by simp [ρ2, ρ1, setR_other, hc.2 11 (by decide)])
    (by simp [ρ2, ρ1, setR_other, hc.2 12 (by decide)])
  set ρ3 := setR ρ2 3 (5 * n ^ 2 + 36 * n + 56)
  have p4 := setQuad_spec 4 11 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    5 37 58 n (by decide) (by decide) (by decide) ρ3 (by simp [ρ3, ρ2, ρ1, setR_other, hc.1])
    (by simp [ρ3, ρ2, ρ1, setR_other, hc.2 4 (by decide)]) (by simp [ρ3, ρ2, ρ1, setR_other, hc.2 11 (by decide)])
    (by simp [ρ3, ρ2, ρ1, setR_other, hc.2 12 (by decide)])
  set ρ4 := setR ρ3 4 (5 * n ^ 2 + 37 * n + 58)
  have p5 := emitAndChainTailRev_spec (m := dcTotal n) (w := []) (1 : Fin 17) 2 3 4 13 14 15 16
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (n + 1) A pZ 0 (by omega) (by omega) (by omega) (Or.inl (by omega)) ρ4 0
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, setR_same])
    (by simp [ρ4, ρ3, ρ2, setR_other, setR_same, pZ]; omega)
    (by simp [ρ4, ρ3, setR_other, setR_same, A]; omega)
    (by simp [ρ4, setR_same, pZ]; omega)
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hc.2 13 (by decide)])
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hc.2 14 (by decide)])
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hc.2 15 (by decide)])
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hc.2 16 (by decide)])
  set ρ5 := setR (setR (setR (setR ρ4 2 (pZ + 0)) 3 (A + (0 + 1))) 4 (pZ + (0 + 1))) 1 0
  have hB5 : ∀ i : Fin 17, i ≠ 0 → ρ5 i ≤ dcTotal n :=
    setR_le_bound _ 1 _ _ (by omega) (setR_le_bound _ 4 _ _ (by omega)
      (setR_le_bound _ 3 _ _ (by omega) (setR_le_bound _ 2 _ _ (by omega)
        (setR_le_bound _ 4 _ _ (by omega) (setR_le_bound _ 3 _ _ (by omega)
          (setR_le_bound _ 2 _ _ (by omega) (setR_le_bound _ 1 _ _ (by omega)
            (fun i hi => by rw [hc.2 i hi]; omega))))))))
  obtain ⟨ρ6, hc6, p6⟩ := zeroWork12_spec n ρ5
    (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.1])
    (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2 13 (by decide)])
    (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2 14 (by decide)])
    (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2 15 (by decide)])
    (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2 16 (by decide)]) (dcTotal n) hB5
  obtain ⟨ρF, hcF, p7⟩ := emitCXQuad_spec 5 35 54 5 36 56 n ρ6 hc6
    (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hseq := runs_seq p1 (runs_seq p2 (runs_seq p3 (runs_seq p4 (runs_seq p5 (runs_seq p6 p7)))))
  simp only [List.nil_append] at hseq
  have hout :
      encodeQuantumGates (compile (dcTotal n) (andChainTailRev A pZ 0 (n + 1))) ++
        encodeQuantumGates (compile (dcTotal n) [AG.cx A pZ]) =
      encodeQuantumGates (compile (dcTotal n) (andChainAux A pZ (n + 2)).reverse) := by
    rw [andChainAux_reverse_eq A pZ (n + 1), encodeQuantumGates_compile_append]
  rw [hout] at hseq
  refine ⟨ρF, hcF, runs_mono ?_ hseq⟩
  have hMle := dcTotal_le_quad n
  have hlin := hn_le_sq n
  have hmul : (n + 1) * (96 * (pZ + 0 + (n + 1)) + 96 * (A + (0 + 1) + (n + 1)) +
      96 * (pZ + (0 + 1) + (n + 1)) + 50) ≤ 25000 * (n + 1) ^ 3 := by
    have h1 : 96 * (pZ + 0 + (n + 1)) + 96 * (A + (0 + 1) + (n + 1)) +
        96 * (pZ + (0 + 1) + (n + 1)) + 50 ≤ 22000 * (n + 1) ^ 2 := by omega
    calc (n + 1) * (96 * (pZ + 0 + (n + 1)) + 96 * (A + (0 + 1) + (n + 1)) +
          96 * (pZ + (0 + 1) + (n + 1)) + 50)
        ≤ (n + 1) * (22000 * (n + 1) ^ 2) := Nat.mul_le_mul_left _ h1
      _ = 22000 * ((n + 1) ^ 2 * (n + 1)) := by ac_rfl
      _ = 22000 * (n + 1) ^ 3 := by rw [← Nat.pow_succ]
      _ ≤ 25000 * (n + 1) ^ 3 := by omega
  omega

private theorem emitDCIsZero_spec (n : Nat) (ρ : Regs 16) (hc : Clean16 n ρ) :
    ∃ ρ', Clean16 n ρ' ∧
      Runs [] emitDCIsZero ρ 0 ρ' 0 (120000 * (n + 1) ^ 3 + 350000 * (n + 1) ^ 2 + 150000)
        (encodeQuantumGates (compile (dcTotal n)
          (isZeroG (5 * n ^ 2 + 35 * n + 54) (5 * n ^ 2 + 37 * n + 61) (n + 2) (5 * n ^ 2 + 36 * n + 56)))) := by
  obtain ⟨ρ1, hc1, r1⟩ := emitDCNotA_spec n ρ hc
  obtain ⟨ρ2, hc2, r2⟩ := emitDCAndFwd_spec n ρ1 hc1
  obtain ⟨ρ3, hc3, r3⟩ := emitCXQuad_spec 5 37 57 5 37 61 n ρ2 hc2
    (by unfold dcTotal; omega) (by unfold dcTotal; omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨ρ4, hc4, r4⟩ := emitDCAndRev_spec n ρ3 hc3
  obtain ⟨ρ5, hc5, r5⟩ := emitDCNotA_spec n ρ4 hc4
  have hseq := runs_seq r1 (runs_seq r2 (runs_seq r3 (runs_seq r4 r5)))
  have hout :
      encodeQuantumGates (compile (dcTotal n) (notG (5 * n ^ 2 + 35 * n + 54) (n + 2))) ++
      (encodeQuantumGates (compile (dcTotal n) (andChainAux (5 * n ^ 2 + 35 * n + 54) (5 * n ^ 2 + 36 * n + 56) (n + 2))) ++
      (encodeQuantumGates (compile (dcTotal n) [AG.cx (5 * n ^ 2 + 37 * n + 57) (5 * n ^ 2 + 37 * n + 61)]) ++
      (encodeQuantumGates (compile (dcTotal n) (andChainAux (5 * n ^ 2 + 35 * n + 54) (5 * n ^ 2 + 36 * n + 56) (n + 2)).reverse) ++
       encodeQuantumGates (compile (dcTotal n) (notG (5 * n ^ 2 + 35 * n + 54) (n + 2)))))) =
      encodeQuantumGates (compile (dcTotal n)
        (isZeroG (5 * n ^ 2 + 35 * n + 54) (5 * n ^ 2 + 37 * n + 61) (n + 2) (5 * n ^ 2 + 36 * n + 56))) := by
    unfold isZeroG
    rw [ite_eq_right (show ¬ (n + 2 = 0) by omega)]
    rw [show 5 * n ^ 2 + 36 * n + 56 + (n + 2 - 1) = 5 * n ^ 2 + 37 * n + 57 by omega]
    simp only [encodeQuantumGates_compile_append, List.append_assoc]
  rw [hout] at hseq
  exact ⟨ρ5, hc5, runs_mono (by omega) hseq⟩

private theorem emitDCIsZeroRev_spec (n : Nat) (ρ : Regs 16) (hc : Clean16 n ρ) :
    ∃ ρ', Clean16 n ρ' ∧
      Runs [] emitDCIsZeroRev ρ 0 ρ' 0 (120000 * (n + 1) ^ 3 + 350000 * (n + 1) ^ 2 + 150000)
        (encodeQuantumGates (compile (dcTotal n)
          (isZeroG (5 * n ^ 2 + 35 * n + 54) (5 * n ^ 2 + 37 * n + 61) (n + 2) (5 * n ^ 2 + 36 * n + 56)).reverse)) := by
  obtain ⟨ρ1, hc1, r1⟩ := emitDCNotARev_spec n ρ hc
  obtain ⟨ρ2, hc2, r2⟩ := emitDCAndFwd_spec n ρ1 hc1
  obtain ⟨ρ3, hc3, r3⟩ := emitCXQuad_spec 5 37 57 5 37 61 n ρ2 hc2
    (by unfold dcTotal; omega) (by unfold dcTotal; omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨ρ4, hc4, r4⟩ := emitDCAndRev_spec n ρ3 hc3
  obtain ⟨ρ5, hc5, r5⟩ := emitDCNotARev_spec n ρ4 hc4
  have hseq := runs_seq r1 (runs_seq r2 (runs_seq r3 (runs_seq r4 r5)))
  have hout :
      encodeQuantumGates (compile (dcTotal n) (notG (5 * n ^ 2 + 35 * n + 54) (n + 2)).reverse) ++
      (encodeQuantumGates (compile (dcTotal n) (andChainAux (5 * n ^ 2 + 35 * n + 54) (5 * n ^ 2 + 36 * n + 56) (n + 2))) ++
      (encodeQuantumGates (compile (dcTotal n) [AG.cx (5 * n ^ 2 + 37 * n + 57) (5 * n ^ 2 + 37 * n + 61)]) ++
      (encodeQuantumGates (compile (dcTotal n) (andChainAux (5 * n ^ 2 + 35 * n + 54) (5 * n ^ 2 + 36 * n + 56) (n + 2)).reverse) ++
       encodeQuantumGates (compile (dcTotal n) (notG (5 * n ^ 2 + 35 * n + 54) (n + 2)).reverse)))) =
      encodeQuantumGates (compile (dcTotal n)
        (isZeroG (5 * n ^ 2 + 35 * n + 54) (5 * n ^ 2 + 37 * n + 61) (n + 2) (5 * n ^ 2 + 36 * n + 56)).reverse) := by
    unfold isZeroG
    rw [ite_eq_right (show ¬ (n + 2 = 0) by omega)]
    rw [show 5 * n ^ 2 + 36 * n + 56 + (n + 2 - 1) = 5 * n ^ 2 + 37 * n + 57 by omega]
    simp only [List.reverse_append, List.reverse_reverse, List.reverse_singleton,
      encodeQuantumGates_compile_append, List.append_assoc]
  rw [hout] at hseq
  exact ⟨ρ5, hc5, runs_mono (by omega) hseq⟩


/-! ## 5. Forward and Reverse `divG` Loop Emitters (`emitDCDivFwd`, `emitDCDivRev`) -/

/-- Loop register invariant for `emitDCDivFwdLoop`:
    `r0 = n`, `r1 = m`, `r2 = Rb`, `r3 = p`, and `r4..r16 = 0`. -/
def LoopRegs16 (n m Rb p : Nat) (ρ : Regs 16) : Prop :=
  ρ 0 = n ∧ ρ 1 = m ∧ ρ 2 = Rb ∧ ρ 3 = p ∧
  ∀ i : Fin 17, 4 ≤ i.val → ρ i = 0

private theorem zeroWork4to12_spec (n m Rb p : Nat) (ρ : Regs 16)
    (h0 : ρ 0 = n) (h1 : ρ 1 = m) (h2 : ρ 2 = Rb) (h3 : ρ 3 = p)
    (h13 : ρ 13 = 0) (h14 : ρ 14 = 0) (h15 : ρ 15 = 0) (h16 : ρ 16 = 0)
    (B : Nat) (hB : ∀ i : Fin 17, 4 ≤ i.val → i.val ≤ 12 → ρ i ≤ B) :
    ∃ ρ', LoopRegs16 n m Rb p ρ' ∧
      Runs [] (.seq (zeroReg 4) (.seq (zeroReg 5) (.seq (zeroReg 6) (.seq (zeroReg 7)
        (.seq (zeroReg 8) (.seq (zeroReg 9) (.seq (zeroReg 10) (.seq (zeroReg 11) (zeroReg 12)))))))))
        ρ 0 ρ' 0 (54 * B + 18) [] := by
  have z4 := zeroReg_spec (w := []) (4 : Fin 17) (ρ 4) ρ 0 rfl
  set ρ4 := setR ρ 4 0
  have z5 := zeroReg_spec (w := []) (5 : Fin 17) (ρ4 5) ρ4 0 rfl
  set ρ5 := setR ρ4 5 0
  have z6 := zeroReg_spec (w := []) (6 : Fin 17) (ρ5 6) ρ5 0 rfl
  set ρ6 := setR ρ5 6 0
  have z7 := zeroReg_spec (w := []) (7 : Fin 17) (ρ6 7) ρ6 0 rfl
  set ρ7 := setR ρ6 7 0
  have z8 := zeroReg_spec (w := []) (8 : Fin 17) (ρ7 8) ρ7 0 rfl
  set ρ8 := setR ρ7 8 0
  have z9 := zeroReg_spec (w := []) (9 : Fin 17) (ρ8 9) ρ8 0 rfl
  set ρ9 := setR ρ8 9 0
  have z10 := zeroReg_spec (w := []) (10 : Fin 17) (ρ9 10) ρ9 0 rfl
  set ρ10 := setR ρ9 10 0
  have z11 := zeroReg_spec (w := []) (11 : Fin 17) (ρ10 11) ρ10 0 rfl
  set ρ11 := setR ρ10 11 0
  have z12 := zeroReg_spec (w := []) (12 : Fin 17) (ρ11 12) ρ11 0 rfl
  set ρ12 := setR ρ11 12 0
  have hseq := runs_seq z4 (runs_seq z5 (runs_seq z6 (runs_seq z7 (runs_seq z8
    (runs_seq z9 (runs_seq z10 (runs_seq z11 z12)))))))
  simp only [List.nil_append] at hseq
  refine ⟨ρ12, ⟨by simp [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, setR_other, h0],
    by simp [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, setR_other, h1],
    by simp [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, setR_other, h2],
    by simp [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, setR_other, h3],
    fun i hi => by
      rcases i with ⟨v, hv⟩
      dsimp at hi
      match v with
      | 4 => simp [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, setR_same, setR_other]
      | 5 => simp [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, setR_same, setR_other]
      | 6 => simp [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, setR_same, setR_other]
      | 7 => simp [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, setR_same, setR_other]
      | 8 => simp [ρ12, ρ11, ρ10, ρ9, ρ8, setR_same, setR_other]
      | 9 => simp [ρ12, ρ11, ρ10, ρ9, setR_same, setR_other]
      | 10 => simp [ρ12, ρ11, ρ10, setR_same, setR_other]
      | 11 => simp [ρ12, ρ11, setR_same, setR_other]
      | 12 => simp [ρ12, setR_same]
      | 13 => simp [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, setR_other, h13]
      | 14 => simp [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, setR_other, h14]
      | 15 => simp [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, setR_other, h15]
      | 16 => simp [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, setR_other, h16]
      | 0 | 1 | 2 | 3 => omega
      | v + 17 => omega⟩,
    runs_mono ?_ hseq⟩
  have b4 : ρ 4 ≤ B := hB 4 (by decide) (by decide)
  have b5 : ρ4 5 ≤ B := by simpa [ρ4, setR_other] using hB 5 (by decide) (by decide)
  have b6 : ρ5 6 ≤ B := by simpa [ρ5, ρ4, setR_other] using hB 6 (by decide) (by decide)
  have b7 : ρ6 7 ≤ B := by simpa [ρ6, ρ5, ρ4, setR_other] using hB 7 (by decide) (by decide)
  have b8 : ρ7 8 ≤ B := by simpa [ρ7, ρ6, ρ5, ρ4, setR_other] using hB 8 (by decide) (by decide)
  have b9 : ρ8 9 ≤ B := by simpa [ρ8, ρ7, ρ6, ρ5, ρ4, setR_other] using hB 9 (by decide) (by decide)
  have b10 : ρ9 10 ≤ B := by simpa [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, setR_other] using hB 10 (by decide) (by decide)
  have b11 : ρ10 11 ≤ B := by simpa [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, setR_other] using hB 11 (by decide) (by decide)
  have b12 : ρ11 12 ≤ B := by simpa [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, setR_other] using hB 12 (by decide) (by decide)
  omega

def zeroWork4to12 : Stmt 16 :=
  .seq (zeroReg 4) (.seq (zeroReg 5) (.seq (zeroReg 6) (.seq (zeroReg 7)
    (.seq (zeroReg 8) (.seq (zeroReg 9) (.seq (zeroReg 10) (.seq (zeroReg 11) (zeroReg 12))))))))

/-- Forward `divStepG` sub-block 1: `[.cx k p] ++ copyG Rb (p + 1) (n + 1)`. -/
def emitDCPre : Stmt 16 :=
  .seq (emitQCNOT 1 3 13 14 15 16)
  (.seq (addLin 0 4 12 1 1)
  (.seq (addCopies 2 5 12 1)
  (.seq (addCopies 3 6 12 1)
  (.seq (.inc 6)
  (.seq (emitCopyG 4 5 6 13 14 15 16) zeroWork4to12)))))

/-- Forward `divStepG` sub-block 2: `copyG (2*n + 4) (p + n + 2) (n + 2)`. -/
def emitDCGeqCopy : Stmt 16 :=
  .seq (addLin 0 4 12 1 2)
  (.seq (addLin 0 5 12 2 4)
  (.seq (addCopies 3 6 12 1)
  (.seq (addLin 0 6 12 1 2)
  (.seq (emitCopyG 4 5 6 13 14 15 16) zeroWork4to12))))

/-- Forward `divStepG` sub-block 3: `notG (p + n + 2) (n + 2) ++ [.x (p + 2*n + 4)]`. -/
def emitDCGeqNotX : Stmt 16 :=
  .seq (addLin 0 4 12 1 2)
  (.seq (addCopies 3 5 12 1)
  (.seq (addLin 0 5 12 1 2)
  (.seq (emitNotG 4 5 13 14 15 16)
  (.seq (emitQX 5 13 14 15 16) zeroWork4to12))))

/-- Forward `divStepG` sub-block 4: `addG p (p + n + 2) (p + 2*n + 4) (p + 3*n + 7) (n + 2)`. -/
def emitDCGeqAdd : Stmt 16 :=
  .seq (addLin 0 4 12 1 2)
  (.seq (addCopies 3 5 12 1)
  (.seq (addCopies 3 6 12 1)
  (.seq (addLin 0 6 12 1 2)
  (.seq (addCopies 3 7 12 1)
  (.seq (addLin 0 7 12 2 4)
  (.seq (addCopies 3 8 12 1)
  (.seq (addLin 0 8 12 2 5)
  (.seq (addCopies 3 9 12 1)
  (.seq (addLin 0 9 12 3 7)
  (.seq (emitAddG 4 5 6 7 8 9 13 14 15 16) zeroWork4to12))))))))))

/-- Forward `divStepG` sub-block 5: `selG (p + 3*n + 6) (p + 3*n + 7) p (p + 4*n + 9) (n + 2)`. -/
def emitDCSel : Stmt 16 :=
  .seq (addLin 0 4 12 1 2)
  (.seq (addLin 0 5 12 1 2)
  (.seq (addCopies 3 6 12 1)
  (.seq (addLin 0 6 12 3 6)
  (.seq (addCopies 3 7 12 1)
  (.seq (addLin 0 7 12 3 7)
  (.seq (addCopies 3 8 12 1)
  (.seq (addCopies 3 9 12 1)
  (.seq (addLin 0 9 12 4 9)
  (.seq (addCopies 3 10 12 1)
  (.seq (addLin 0 10 12 4 9)
  (.seq (emitSelG 4 5 6 7 8 9 10 13 14 15 16) zeroWork4to12)))))))))))

/-- Forward `divStepG` sub-block 6: `[.cx (p + 3*n + 6) (14*n + 32 + k)]`, then advance `Rb, p`. -/
def emitDCQbitAndAdvance : Stmt 16 :=
  .seq (addCopies 3 4 12 1)
  (.seq (addLin 0 4 12 3 6)
  (.seq (addLin 0 5 12 14 32)
  (.seq (addCopies 1 5 12 1)
  (.seq (emitQCNOT 4 5 13 14 15 16)
  (.seq (zeroReg 2)
  (.seq (addCopies 3 2 12 1)
  (.seq (addLin 0 2 12 4 9)
  (.seq (addLin 0 3 12 5 11) zeroWork4to12))))))))

/-- One full iteration of forward `divLoopG` for `divCheckFamily`. -/
def emitDCDivFwdBody : Stmt 16 :=
  .seq (.dec 1)
  (.seq emitDCPre
  (.seq emitDCGeqCopy
  (.seq emitDCGeqNotX
  (.seq emitDCGeqAdd
  (.seq emitDCSel emitDCQbitAndAdvance)))))

/-- Full forward `divG 0 (2*n + 4) (n + 1) (n + 2) (13*n + 30)` from `Clean16`. -/
def emitDCDivFwd : Stmt 16 :=
  .seq (addLin 0 1 12 1 2)
  (.seq (addLin 0 2 12 13 30)
  (.seq (addLin 0 3 12 15 34)
  (.seq (.whileNZ 1 emitDCDivFwdBody) zeroWork12)))

private theorem setR_le_4to12 {ρ : Regs 16} (j : Fin 17) (v B : Nat) (hv : v ≤ B)
    (h : ∀ i : Fin 17, 4 ≤ i.val → i.val ≤ 12 → ρ i ≤ B) :
    ∀ i : Fin 17, 4 ≤ i.val → i.val ≤ 12 → setR ρ j v i ≤ B := by
  intro i hi1 hi2
  by_cases hji : i = j
  · subst hji; rw [setR_same]; exact hv
  · rw [setR_other _ _ hji]; exact h i hi1 hi2

private theorem emitDCPre_spec (n k Rb p : Nat) (ρ : Regs 16) (hc : LoopRegs16 n k Rb p ρ)
    (hk : k ≤ n + 1) (hRb : Rb + (n + 2) ≤ p) (hp : p + divStepSize (n + 1) ≤ dcTotal n) :
    ∃ ρ', LoopRegs16 n k Rb p ρ' ∧
      Runs [] emitDCPre ρ 0 ρ' 0 (30000 * (n + 1) ^ 3 + 50000 * (n + 1) ^ 2 + 10000)
        (encodeQuantumGates (compile (dcTotal n)
          ([AG.cx k p] ++ copyG Rb (p + 1) (n + 1)))) := by
  have hMle := dcTotal_le_quad n
  have hstep : divStepSize (n + 1) = 5 * n + 11 := by unfold divStepSize; omega
  have hne : (⟨k, by omega⟩ : Fin (dcTotal n)) ≠ ⟨p, by omega⟩ := by
    intro e; have := congrArg Fin.val e; dsimp at this; omega
  have p1 := emitQCNOT_spec (m := dcTotal n) (w := []) (1 : Fin 17) 3 13 14 15 16
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ 0 (hc.2.2.2.2 13 (by decide)) (hc.2.2.2.2 14 (by decide))
    (hc.2.2.2.2 15 (by decide)) (hc.2.2.2.2 16 (by decide))
    ⟨k, by omega⟩ ⟨p, by omega⟩ hne hc.2.1 hc.2.2.2.1
  have p2 := addLin_zero 4 12 (by decide) (by decide) (by decide) 1 1 n ρ
    hc.1 (hc.2.2.2.2 4 (by decide)) (hc.2.2.2.2 12 (by decide))
  set ρ2 := setR ρ 4 (1 * n + 1)
  have p3 := addCopies_spec (w := []) (2 : Fin 17) 5 12 (by decide) (by decide) (by decide) 1 ρ2 0
    (by simp [ρ2, setR_other, hc.2.2.2.2 12 (by decide)])
  set ρ3 := setR ρ2 5 (ρ2 5 + 1 * ρ2 2)
  have hρ3_5 : ρ3 5 = Rb := by simp [ρ3, ρ2, setR_same, setR_other, hc.2.2.1, hc.2.2.2.2 5 (by decide)]
  have p4 := addCopies_spec (w := []) (3 : Fin 17) 6 12 (by decide) (by decide) (by decide) 1 ρ3 0
    (by simp [ρ3, ρ2, setR_other, hc.2.2.2.2 12 (by decide)])
  set ρ4 := setR ρ3 6 (ρ3 6 + 1 * ρ3 3)
  have hρ4_6 : ρ4 6 = p := by simp [ρ4, ρ3, ρ2, setR_same, setR_other, hc.2.2.2.1, hc.2.2.2.2 6 (by decide)]
  have p5 : Runs [] (.inc 6) ρ4 0 (setR ρ4 6 (ρ4 6 + 1)) 0 1 [] := ⟨1, by omega, by simpa using (Exec.inc (w := []) (ρ := ρ4) (r := (6 : Fin 17)) (p := 0))⟩
  set ρ5 := setR ρ4 6 (ρ4 6 + 1)
  have p6 := emitCopyG_spec (m := dcTotal n) (w := []) (4 : Fin 17) 5 6 13 14 15 16
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (n + 1) Rb (p + 1) (by omega) (by omega) (by omega) ρ5 0
    (by simp [ρ5, ρ4, ρ3, ρ2, setR_other, setR_same])
    (by simp [ρ5, ρ4, setR_other, hρ3_5])
    (by simp [ρ5, setR_same, hρ4_6])
    (by simp [ρ5, ρ4, ρ3, ρ2, setR_other, hc.2.2.2.2 13 (by decide)])
    (by simp [ρ5, ρ4, ρ3, ρ2, setR_other, hc.2.2.2.2 14 (by decide)])
    (by simp [ρ5, ρ4, ρ3, ρ2, setR_other, hc.2.2.2.2 15 (by decide)])
    (by simp [ρ5, ρ4, ρ3, ρ2, setR_other, hc.2.2.2.2 16 (by decide)])
  set ρ6 := setR (setR (setR ρ5 5 (Rb + (n + 1))) 6 (p + 1 + (n + 1))) 4 0
  have hB6 : ∀ i : Fin 17, 4 ≤ i.val → i.val ≤ 12 → ρ6 i ≤ dcTotal n :=
    setR_le_4to12 4 _ _ (by omega) (setR_le_4to12 6 _ _ (by omega) (setR_le_4to12 5 _ _ (by omega)
      (setR_le_4to12 6 _ _ (by rw [hρ4_6]; omega) (setR_le_4to12 6 _ _ (by simp [ρ4, setR_same] at hρ4_6; omega)
        (setR_le_4to12 5 _ _ (by simp [ρ3, setR_same] at hρ3_5; omega) (setR_le_4to12 4 _ _ (by omega)
          (fun i hi1 _ => by rw [hc.2.2.2.2 i hi1]; omega)))))))
  obtain ⟨ρF, hcF, p7⟩ := zeroWork4to12_spec n k Rb p ρ6
    (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, setR_other, hc.1])
    (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, setR_other, hc.2.1])
    (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, setR_other, hc.2.2.1])
    (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, setR_other, hc.2.2.2.1])
    (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, setR_other, hc.2.2.2.2 13 (by decide)])
    (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, setR_other, hc.2.2.2.2 14 (by decide)])
    (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, setR_other, hc.2.2.2.2 15 (by decide)])
    (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, setR_other, hc.2.2.2.2 16 (by decide)])
    (dcTotal n) hB6
  have hseq := runs_seq p1 (runs_seq p2 (runs_seq p3 (runs_seq p4 (runs_seq p5 (runs_seq p6 p7)))))
  simp only [List.nil_append, List.append_nil] at hseq
  have hout :
      encodeQuantumGate (QGate.cnot ⟨k, by omega⟩ ⟨p, by omega⟩ hne) ++
        encodeQuantumGates (compile (dcTotal n) (copyG Rb (p + 1) (n + 1))) =
      encodeQuantumGates (compile (dcTotal n) ([AG.cx k p] ++ copyG Rb (p + 1) (n + 1))) := by
    rw [encodeQuantumGates_compile_append, encodeQuantumGates_compile_cx (by omega) (by omega) (by omega) []]
    simp [compile, encodeQuantumGates]
  rw [hout] at hseq
  refine ⟨ρF, hcF, runs_mono ?_ hseq⟩
  have hlin := hn_le_sq n
  have hρ2_2 : ρ2 2 = Rb := by simp [ρ2, setR_other, hc.2.2.1]
  have hρ3_3 : ρ3 3 = p := by simp [ρ3, ρ2, setR_other, hc.2.2.2.1]
  rw [hρ2_2, hρ3_3]
  have hmul : (n + 1) * (96 * (Rb + (n + 1)) + 96 * (p + 1 + (n + 1)) + 27) ≤ 15000 * (n + 1) ^ 3 := by
    have h1 : 96 * (Rb + (n + 1)) + 96 * (p + 1 + (n + 1)) + 27 ≤ 15000 * (n + 1) ^ 2 := by omega
    calc (n + 1) * (96 * (Rb + (n + 1)) + 96 * (p + 1 + (n + 1)) + 27)
        ≤ (n + 1) * (15000 * (n + 1) ^ 2) := Nat.mul_le_mul_left _ h1
      _ = 15000 * ((n + 1) ^ 2 * (n + 1)) := by ac_rfl
      _ = 15000 * (n + 1) ^ 3 := by rw [← Nat.pow_succ]
  omega

private theorem emitDCGeqCopy_spec (n k Rb p : Nat) (ρ : Regs 16) (hc : LoopRegs16 n k Rb p ρ)
    (hp_lo : 15 * n + 34 ≤ p) (hp : p + divStepSize (n + 1) ≤ dcTotal n) :
    ∃ ρ', LoopRegs16 n k Rb p ρ' ∧
      Runs [] emitDCGeqCopy ρ 0 ρ' 0 (30000 * (n + 1) ^ 3 + 50000 * (n + 1) ^ 2 + 10000)
        (encodeQuantumGates (compile (dcTotal n) (copyG (2 * n + 4) (p + (n + 2)) (n + 2)))) := by
  have hMle := dcTotal_le_quad n
  have hstep : divStepSize (n + 1) = 5 * n + 11 := by unfold divStepSize; omega
  have p1 := addLin_zero 4 12 (by decide) (by decide) (by decide) 1 2 n ρ hc.1 (hc.2.2.2.2 4 (by decide)) (hc.2.2.2.2 12 (by decide))
  set ρ1 := setR ρ 4 (1 * n + 2)
  have p2 := addLin_zero 5 12 (by decide) (by decide) (by decide) 2 4 n ρ1
    (by simp [ρ1, setR_other, hc.1]) (by simp [ρ1, setR_other, hc.2.2.2.2 5 (by decide)]) (by simp [ρ1, setR_other, hc.2.2.2.2 12 (by decide)])
  set ρ2 := setR ρ1 5 (2 * n + 4)
  have p3 := addCopies_spec (w := []) (3 : Fin 17) 6 12 (by decide) (by decide) (by decide) 1 ρ2 0
    (by simp [ρ2, ρ1, setR_other, hc.2.2.2.2 12 (by decide)])
  set ρ3 := setR ρ2 6 (ρ2 6 + 1 * ρ2 3)
  have hρ3_6 : ρ3 6 = p := by simp [ρ3, ρ2, ρ1, setR_same, setR_other, hc.2.2.2.1, hc.2.2.2.2 6 (by decide)]
  have p4 := addLin_spec (w := []) (0 : Fin 17) 6 12 (by decide) (by decide) (by decide) 1 2 ρ3 0
    (by simp [ρ3, ρ2, ρ1, setR_other, hc.2.2.2.2 12 (by decide)])
  set ρ4 := setR ρ3 6 (ρ3 6 + 1 * ρ3 0 + 2)
  have hρ4_6 : ρ4 6 = p + (n + 2) := by simp only [ρ4, setR_same]; rw [hρ3_6]; simp [ρ3, ρ2, ρ1, setR_other, hc.1]; omega
  have p5 := emitCopyG_spec (m := dcTotal n) (w := []) (4 : Fin 17) 5 6 13 14 15 16
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (n + 2) (2 * n + 4) (p + (n + 2)) (by omega) (by omega) (by omega) ρ4 0
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, setR_same])
    (by simp [ρ4, ρ3, ρ2, setR_other, setR_same]) hρ4_6
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.2.2.2 13 (by decide)])
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.2.2.2 14 (by decide)])
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.2.2.2 15 (by decide)])
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.2.2.2 16 (by decide)])
  set ρ5 := setR (setR (setR ρ4 5 (2 * n + 4 + (n + 2))) 6 (p + (n + 2) + (n + 2))) 4 0
  have hB5 : ∀ i : Fin 17, 4 ≤ i.val → i.val ≤ 12 → ρ5 i ≤ dcTotal n :=
    setR_le_4to12 4 _ _ (by omega) (setR_le_4to12 6 _ _ (by omega) (setR_le_4to12 5 _ _ (by omega)
      (setR_le_4to12 6 _ _ (by simp [ρ4, setR_same] at hρ4_6; omega) (setR_le_4to12 6 _ _ (by simp [ρ3, setR_same] at hρ3_6; omega)
        (setR_le_4to12 5 _ _ (by omega) (setR_le_4to12 4 _ _ (by omega)
          (fun i hi1 _ => by rw [hc.2.2.2.2 i hi1]; omega)))))))
  obtain ⟨ρF, hcF, p6⟩ := zeroWork4to12_spec n k Rb p ρ5
    (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.1])
    (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.1])
    (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.2.1])
    (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.2.2.1])
    (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.2.2.2 13 (by decide)])
    (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.2.2.2 14 (by decide)])
    (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.2.2.2 15 (by decide)])
    (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.2.2.2 16 (by decide)])
    (dcTotal n) hB5
  have hseq := runs_seq p1 (runs_seq p2 (runs_seq p3 (runs_seq p4 (runs_seq p5 p6))))
  simp only [List.nil_append, List.append_nil] at hseq
  refine ⟨ρF, hcF, runs_mono ?_ hseq⟩
  have hlin := hn_le_sq n
  have hρ2_3 : ρ2 3 = p := by simp [ρ2, ρ1, setR_other, hc.2.2.2.1]
  have hρ3_0 : ρ3 0 = n := by simp [ρ3, ρ2, ρ1, setR_other, hc.1]
  rw [hρ2_3, hρ3_0]
  have hmul : (n + 2) * (96 * (2 * n + 4 + (n + 2)) + 96 * (p + (n + 2) + (n + 2)) + 27) ≤ 30000 * (n + 1) ^ 3 := by
    have h1 : 96 * (2 * n + 4 + (n + 2)) + 96 * (p + (n + 2) + (n + 2)) + 27 ≤ 15000 * (n + 1) ^ 2 := by omega
    have h2 : n + 2 ≤ 2 * (n + 1) := by omega
    calc (n + 2) * (96 * (2 * n + 4 + (n + 2)) + 96 * (p + (n + 2) + (n + 2)) + 27)
        ≤ (2 * (n + 1)) * (15000 * (n + 1) ^ 2) := Nat.mul_le_mul h2 h1
      _ = (2 * 15000) * ((n + 1) ^ 2 * (n + 1)) := by ac_rfl
      _ = 30000 * (n + 1) ^ 3 := by rw [← Nat.pow_succ]
  omega

private theorem emitDCGeqNotX_spec (n k Rb p : Nat) (ρ : Regs 16) (hc : LoopRegs16 n k Rb p ρ)
    (hp : p + divStepSize (n + 1) ≤ dcTotal n) :
    ∃ ρ', LoopRegs16 n k Rb p ρ' ∧
      Runs [] emitDCGeqNotX ρ 0 ρ' 0 (30000 * (n + 1) ^ 3 + 50000 * (n + 1) ^ 2 + 10000)
        (encodeQuantumGates (compile (dcTotal n)
          (notG (p + (n + 2)) (n + 2) ++ [AG.x (p + 2 * (n + 2))]))) := by
  have hMle := dcTotal_le_quad n
  have hstep : divStepSize (n + 1) = 5 * n + 11 := by unfold divStepSize; omega
  have p1 := addLin_zero 4 12 (by decide) (by decide) (by decide) 1 2 n ρ hc.1 (hc.2.2.2.2 4 (by decide)) (hc.2.2.2.2 12 (by decide))
  set ρ1 := setR ρ 4 (1 * n + 2)
  have p2 := addCopies_spec (w := []) (3 : Fin 17) 5 12 (by decide) (by decide) (by decide) 1 ρ1 0
    (by simp [ρ1, setR_other, hc.2.2.2.2 12 (by decide)])
  set ρ2 := setR ρ1 5 (ρ1 5 + 1 * ρ1 3)
  have hρ2_5 : ρ2 5 = p := by simp [ρ2, ρ1, setR_same, setR_other, hc.2.2.2.1, hc.2.2.2.2 5 (by decide)]
  have p3 := addLin_spec (w := []) (0 : Fin 17) 5 12 (by decide) (by decide) (by decide) 1 2 ρ2 0
    (by simp [ρ2, ρ1, setR_other, hc.2.2.2.2 12 (by decide)])
  set ρ3 := setR ρ2 5 (ρ2 5 + 1 * ρ2 0 + 2)
  have hρ3_5 : ρ3 5 = p + (n + 2) := by simp only [ρ3, setR_same]; rw [hρ2_5]; simp [ρ2, ρ1, setR_other, hc.1]; omega
  have p4 := emitNotG_spec (m := dcTotal n) (w := []) (4 : Fin 17) 5 13 14 15 16
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (n + 2) (p + (n + 2)) (by omega) ρ3 0
    (by simp [ρ3, ρ2, ρ1, setR_other, setR_same]) hρ3_5
    (by simp [ρ3, ρ2, ρ1, setR_other, hc.2.2.2.2 13 (by decide)])
    (by simp [ρ3, ρ2, ρ1, setR_other, hc.2.2.2.2 14 (by decide)])
    (by simp [ρ3, ρ2, ρ1, setR_other, hc.2.2.2.2 15 (by decide)])
    (by simp [ρ3, ρ2, ρ1, setR_other, hc.2.2.2.2 16 (by decide)])
  set ρ4 := setR (setR ρ3 5 (p + (n + 2) + (n + 2))) 4 0
  have p5 := emitQX_spec (m := dcTotal n) (w := []) (5 : Fin 17) 13 14 15 16
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ4 0 (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.2.2.2 13 (by decide)])
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.2.2.2 14 (by decide)])
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.2.2.2 15 (by decide)])
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.2.2.2 16 (by decide)])
    ⟨p + 2 * (n + 2), by omega⟩ (by simp [ρ4, setR_other, setR_same]; omega)
  have hB4 : ∀ i : Fin 17, 4 ≤ i.val → i.val ≤ 12 → ρ4 i ≤ dcTotal n :=
    setR_le_4to12 4 _ _ (by omega) (setR_le_4to12 5 _ _ (by omega)
      (setR_le_4to12 5 _ _ (by simp [ρ3, setR_same] at hρ3_5; omega) (setR_le_4to12 5 _ _ (by simp [ρ2, setR_same] at hρ2_5; omega)
        (setR_le_4to12 4 _ _ (by omega) (fun i hi1 _ => by rw [hc.2.2.2.2 i hi1]; omega)))))
  obtain ⟨ρF, hcF, p6⟩ := zeroWork4to12_spec n k Rb p ρ4
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hc.1])
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.1])
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.2.1])
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.2.2.1])
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.2.2.2 13 (by decide)])
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.2.2.2 14 (by decide)])
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.2.2.2 15 (by decide)])
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.2.2.2 16 (by decide)])
    (dcTotal n) hB4
  have hseq := runs_seq p1 (runs_seq p2 (runs_seq p3 (runs_seq p4 (runs_seq p5 p6))))
  simp only [List.nil_append, List.append_nil] at hseq
  have hout :
      encodeQuantumGates (compile (dcTotal n) (notG (p + (n + 2)) (n + 2))) ++
        encodeQuantumGate (QGate.x (m := dcTotal n) ⟨p + 2 * (n + 2), by omega⟩) =
      encodeQuantumGates (compile (dcTotal n) (notG (p + (n + 2)) (n + 2) ++ [AG.x (p + 2 * (n + 2))])) := by
    rw [encodeQuantumGates_compile_append, encodeQuantumGates_compile_x (by omega) []]
    simp [compile, encodeQuantumGates]
  rw [hout] at hseq
  refine ⟨ρF, hcF, runs_mono ?_ hseq⟩
  have hlin := hn_le_sq n
  have hρ1_3 : ρ1 3 = p := by simp [ρ1, setR_other, hc.2.2.2.1]
  have hρ2_0 : ρ2 0 = n := by simp [ρ2, ρ1, setR_other, hc.1]
  rw [hρ1_3, hρ2_0]
  have hmul : (n + 2) * (96 * (p + (n + 2) + (n + 2)) + 17) ≤ 16000 * (n + 1) ^ 3 := by
    have h1 : 96 * (p + (n + 2) + (n + 2)) + 17 ≤ 8000 * (n + 1) ^ 2 := by omega
    have h2 : n + 2 ≤ 2 * (n + 1) := by omega
    calc (n + 2) * (96 * (p + (n + 2) + (n + 2)) + 17)
        ≤ (2 * (n + 1)) * (8000 * (n + 1) ^ 2) := Nat.mul_le_mul h2 h1
      _ = (2 * 8000) * ((n + 1) ^ 2 * (n + 1)) := by ac_rfl
      _ = 16000 * (n + 1) ^ 3 := by rw [← Nat.pow_succ]
  omega

/-- Arithmetic helper for emitDCGeqAdd_spec (kept in a small context so omega stays cheap). -/
private theorem dcAuxAdd (n p : Nat) (hp : p + divStepSize (n + 1) ≤ dcTotal n) :
    384 * (p + (n + 2)) + 384 * (p + (n + 2) + (n + 2)) + 600 * (p + 2 * (n + 2) + 1 + (n + 2)) +
        288 * (p + 3 * (n + 2) + 1 + (n + 2)) + 320 ≤ 140000 * (n + 1) ^ 2 := by
  have hMle := dcTotal_le_quad n
  have hstep : divStepSize (n + 1) = 5 * n + 11 := by unfold divStepSize; omega
  have hn : n ≤ (n + 1) ^ 2 := hn_le_sq n
  omega


/-- Final budget bound for emitDCGeqAdd_spec (small context). -/
private theorem dcAuxAddFin (n p : Nat) (hp : p + divStepSize (n + 1) ≤ dcTotal n)
    (_hlin : n ≤ (n + 1) ^ 2)
    (hmul : (n + 2) *
      (384 * (p + (n + 2)) + 384 * (p + (n + 2) + (n + 2)) + 600 * (p + 2 * (n + 2) + 1 + (n + 2)) +
          288 * (p + 3 * (n + 2) + 1 + (n + 2)) +
        320) ≤
    280000 * (n + 1) ^ 3) :
    1 * (16 * n + 10) + 2 * 2 + 2 +
      (1 * (16 * p + 10) + 1 +
        (1 * (16 * p + 10) + 1 +
          (1 * (16 * n + 10) + 2 * 2 + 2 +
            (1 * (16 * p + 10) + 1 +
              (2 * (16 * n + 10) + 2 * 4 + 2 +
                (1 * (16 * p + 10) + 1 +
                  (2 * (16 * n + 10) + 2 * 5 + 2 +
                    (1 * (16 * p + 10) + 1 +
                      (3 * (16 * n + 10) + 2 * 7 + 2 +
                        ((n + 2) *
                              (384 * (p + (n + 2)) + 384 * (p + (n + 2) + (n + 2)) +
                                    600 * (p + 2 * (n + 2) + 1 + (n + 2)) +
                                  288 * (p + 3 * (n + 2) + 1 + (n + 2)) +
                                320) +
                            2 +
                          (54 * dcTotal n + 18))))))))))) ≤
    300000 * (n + 1) ^ 3 + 100000 * (n + 1) ^ 2 + 20000 := by
  have hMle := dcTotal_le_quad n
  have hstep : divStepSize (n + 1) = 5 * n + 11 := by unfold divStepSize; omega
  omega


private theorem emitDCGeqAdd_spec (n k Rb p : Nat) (ρ : Regs 16) (hc : LoopRegs16 n k Rb p ρ)
    (hp : p + divStepSize (n + 1) ≤ dcTotal n) :
    ∃ ρ', LoopRegs16 n k Rb p ρ' ∧
      Runs [] emitDCGeqAdd ρ 0 ρ' 0 (300000 * (n + 1) ^ 3 + 100000 * (n + 1) ^ 2 + 20000)
        (encodeQuantumGates (compile (dcTotal n)
          (addG p (p + (n + 2)) (p + 2 * (n + 2)) (p + 3 * (n + 2) + 1) (n + 2)))) := by
  have hMle := dcTotal_le_quad n
  have hstep : divStepSize (n + 1) = 5 * n + 11 := by unfold divStepSize; omega
  have p1 := addLin_zero 4 12 (by decide) (by decide) (by decide) 1 2 n ρ hc.1 (hc.2.2.2.2 4 (by decide)) (hc.2.2.2.2 12 (by decide))
  set ρ1 := setR ρ 4 (1 * n + 2)
  have p2 := addCopies_spec (w := []) (3 : Fin 17) 5 12 (by decide) (by decide) (by decide) 1 ρ1 0
    (by simp [ρ1, setR_other, hc.2.2.2.2 12 (by decide)])
  set ρ2 := setR ρ1 5 (ρ1 5 + 1 * ρ1 3)
  have hρ2_5 : ρ2 5 = p := by simp [ρ2, ρ1, setR_same, setR_other, hc.2.2.2.1, hc.2.2.2.2 5 (by decide)]
  have p3 := addCopies_spec (w := []) (3 : Fin 17) 6 12 (by decide) (by decide) (by decide) 1 ρ2 0
    (by simp [ρ2, ρ1, setR_other, hc.2.2.2.2 12 (by decide)])
  set ρ3 := setR ρ2 6 (ρ2 6 + 1 * ρ2 3)
  have hρ3_6 : ρ3 6 = p := by simp [ρ3, ρ2, ρ1, setR_same, setR_other, hc.2.2.2.1, hc.2.2.2.2 6 (by decide)]
  have p4 := addLin_spec (w := []) (0 : Fin 17) 6 12 (by decide) (by decide) (by decide) 1 2 ρ3 0
    (by simp [ρ3, ρ2, ρ1, setR_other, hc.2.2.2.2 12 (by decide)])
  set ρ4 := setR ρ3 6 (ρ3 6 + 1 * ρ3 0 + 2)
  have hρ4_6 : ρ4 6 = p + (n + 2) := by simp only [ρ4, setR_same]; rw [hρ3_6]; simp [ρ3, ρ2, ρ1, setR_other, hc.1]; omega
  have p5 := addCopies_spec (w := []) (3 : Fin 17) 7 12 (by decide) (by decide) (by decide) 1 ρ4 0
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.2.2.2 12 (by decide)])
  set ρ5 := setR ρ4 7 (ρ4 7 + 1 * ρ4 3)
  have hρ5_7 : ρ5 7 = p := by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_same, setR_other, hc.2.2.2.1, hc.2.2.2.2 7 (by decide)]
  have p6 := addLin_spec (w := []) (0 : Fin 17) 7 12 (by decide) (by decide) (by decide) 2 4 ρ5 0
    (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.2.2.2 12 (by decide)])
  set ρ6 := setR ρ5 7 (ρ5 7 + 2 * ρ5 0 + 4)
  have hρ6_7 : ρ6 7 = p + 2 * (n + 2) := by simp only [ρ6, setR_same]; rw [hρ5_7]; simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.1]; omega
  have p7 := addCopies_spec (w := []) (3 : Fin 17) 8 12 (by decide) (by decide) (by decide) 1 ρ6 0
    (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.2.2.2 12 (by decide)])
  set ρ7 := setR ρ6 8 (ρ6 8 + 1 * ρ6 3)
  have hρ7_8 : ρ7 8 = p := by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_same, setR_other, hc.2.2.2.1, hc.2.2.2.2 8 (by decide)]
  have p8 := addLin_spec (w := []) (0 : Fin 17) 8 12 (by decide) (by decide) (by decide) 2 5 ρ7 0
    (by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.2.2.2 12 (by decide)])
  set ρ8 := setR ρ7 8 (ρ7 8 + 2 * ρ7 0 + 5)
  have hρ8_8 : ρ8 8 = p + 2 * (n + 2) + 1 := by simp only [ρ8, setR_same]; rw [hρ7_8]; simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.1]; omega
  have p9 := addCopies_spec (w := []) (3 : Fin 17) 9 12 (by decide) (by decide) (by decide) 1 ρ8 0
    (by simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.2.2.2 12 (by decide)])
  set ρ9 := setR ρ8 9 (ρ8 9 + 1 * ρ8 3)
  have hρ9_9 : ρ9 9 = p := by simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_same, setR_other, hc.2.2.2.1, hc.2.2.2.2 9 (by decide)]
  have p10 := addLin_spec (w := []) (0 : Fin 17) 9 12 (by decide) (by decide) (by decide) 3 7 ρ9 0
    (by simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.2.2.2 12 (by decide)])
  set ρ10 := setR ρ9 9 (ρ9 9 + 3 * ρ9 0 + 7)
  have hρ10_9 : ρ10 9 = p + 3 * (n + 2) + 1 := by simp only [ρ10, setR_same]; rw [hρ9_9]; simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.1]; omega
  have p11 := emitAddG_spec (m := dcTotal n) (w := []) (4 : Fin 17) 5 6 7 8 9 13 14 15 16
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
    (n + 2) p (p + (n + 2)) (p + 2 * (n + 2)) (p + 3 * (n + 2) + 1)
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) ρ10 0
    (by simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, setR_same])
    (by simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, setR_other, hρ2_5])
    (by simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, setR_other, hρ4_6])
    (by simp [ρ10, ρ9, ρ8, ρ7, setR_other, hρ6_7])
    (by simp [ρ10, ρ9, setR_other, hρ8_8]) hρ10_9
    (by simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.2.2.2 13 (by decide)])
    (by simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.2.2.2 14 (by decide)])
    (by simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.2.2.2 15 (by decide)])
    (by simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.2.2.2 16 (by decide)])
  set ρ11 := setR (setR (setR (setR (setR (setR ρ10 5 (p + (n + 2))) 6 (p + (n + 2) + (n + 2)))
    7 (p + 2 * (n + 2) + (n + 2))) 8 (p + 2 * (n + 2) + 1 + (n + 2))) 9 (p + 3 * (n + 2) + 1 + (n + 2))) 4 0
  have hB11 : ∀ i : Fin 17, 4 ≤ i.val → i.val ≤ 12 → ρ11 i ≤ dcTotal n :=
    setR_le_4to12 4 _ _ (by omega) (setR_le_4to12 9 _ _ (by omega) (setR_le_4to12 8 _ _ (by omega)
      (setR_le_4to12 7 _ _ (by omega) (setR_le_4to12 6 _ _ (by omega) (setR_le_4to12 5 _ _ (by omega)
        (setR_le_4to12 9 _ _ (by simp [ρ10, setR_same] at hρ10_9; omega) (setR_le_4to12 9 _ _ (by simp [ρ9, setR_same] at hρ9_9; omega)
          (setR_le_4to12 8 _ _ (by simp [ρ8, setR_same] at hρ8_8; omega) (setR_le_4to12 8 _ _ (by simp [ρ7, setR_same] at hρ7_8; omega)
            (setR_le_4to12 7 _ _ (by simp [ρ6, setR_same] at hρ6_7; omega) (setR_le_4to12 7 _ _ (by simp [ρ5, setR_same] at hρ5_7; omega)
              (setR_le_4to12 6 _ _ (by simp [ρ4, setR_same] at hρ4_6; omega) (setR_le_4to12 6 _ _ (by simp [ρ3, setR_same] at hρ3_6; omega)
                (setR_le_4to12 5 _ _ (by simp [ρ2, setR_same] at hρ2_5; omega) (setR_le_4to12 4 _ _ (by omega)
                  (fun i hi1 _ => by rw [hc.2.2.2.2 i hi1]; omega))))))))))))))))
  obtain ⟨ρF, hcF, p12⟩ := zeroWork4to12_spec n k Rb p ρ11
    (by simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.1])
    (by simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.1])
    (by simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.2.1])
    (by simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.2.2.1])
    (by simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.2.2.2 13 (by decide)])
    (by simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.2.2.2 14 (by decide)])
    (by simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.2.2.2 15 (by decide)])
    (by simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.2.2.2 16 (by decide)])
    (dcTotal n) hB11
  have hseq := runs_seq p1 (runs_seq p2 (runs_seq p3 (runs_seq p4 (runs_seq p5 (runs_seq p6
    (runs_seq p7 (runs_seq p8 (runs_seq p9 (runs_seq p10 (runs_seq p11 p12))))))))))
  simp only [List.nil_append, List.append_nil] at hseq
  refine ⟨ρF, hcF, runs_mono ?_ hseq⟩
  have hlin := hn_le_sq n
  have h13 : ρ1 3 = p := by simp [ρ1, setR_other, hc.2.2.2.1]
  have h23 : ρ2 3 = p := by simp [ρ2, ρ1, setR_other, hc.2.2.2.1]
  have h43 : ρ4 3 = p := by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.2.2.1]
  have h63 : ρ6 3 = p := by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.2.2.1]
  have h83 : ρ8 3 = p := by simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.2.2.1]
  have h30 : ρ3 0 = n := by simp [ρ3, ρ2, ρ1, setR_other, hc.1]
  have h50 : ρ5 0 = n := by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.1]
  have h70 : ρ7 0 = n := by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.1]
  have h90 : ρ9 0 = n := by simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.1]
  rw [h13, h23, h43, h63, h83, h30, h50, h70, h90]
  have hmul : (n + 2) * (384 * (p + (n + 2)) + 384 * (p + (n + 2) + (n + 2)) +
      600 * (p + 2 * (n + 2) + 1 + (n + 2)) + 288 * (p + 3 * (n + 2) + 1 + (n + 2)) + 320) ≤
      280000 * (n + 1) ^ 3 := by
    have h1 : 384 * (p + (n + 2)) + 384 * (p + (n + 2) + (n + 2)) +
        600 * (p + 2 * (n + 2) + 1 + (n + 2)) + 288 * (p + 3 * (n + 2) + 1 + (n + 2)) + 320 ≤
        140000 * (n + 1) ^ 2 := dcAuxAdd n p hp
    have h2 : n + 2 ≤ 2 * (n + 1) :=
      calc n + 2 = (n + 1) + 1 := rfl
        _ ≤ (n + 1) + (n + 1) := Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le n)) (n + 1)
        _ = 2 * (n + 1) := (Nat.two_mul (n + 1)).symm
    calc (n + 2) * (384 * (p + (n + 2)) + 384 * (p + (n + 2) + (n + 2)) +
          600 * (p + 2 * (n + 2) + 1 + (n + 2)) + 288 * (p + 3 * (n + 2) + 1 + (n + 2)) + 320)
        ≤ (2 * (n + 1)) * (140000 * (n + 1) ^ 2) := Nat.mul_le_mul h2 h1
      _ = (2 * 140000) * ((n + 1) ^ 2 * (n + 1)) := by ac_rfl
      _ = 280000 * (n + 1) ^ 3 := by rw [← Nat.pow_succ]
  exact dcAuxAddFin n p hp hlin hmul

/-- Arithmetic helper for emitDCSel_spec (small context). -/
private theorem dcAuxSel (n p : Nat) (hp : p + divStepSize (n + 1) ≤ dcTotal n) :
    192 * (p + 3 * (n + 2)) + 96 * (p + 3 * (n + 2) + 1 + (n + 2)) +
        96 * (p + (n + 2)) + 192 * (p + 4 * (n + 2) + 1 + (n + 2)) + 74 ≤ 50000 * (n + 1) ^ 2 := by
  have hMle := dcTotal_le_quad n
  have hstep : divStepSize (n + 1) = 5 * n + 11 := by unfold divStepSize; omega
  have hn : n ≤ (n + 1) ^ 2 := hn_le_sq n
  omega


/-- Final budget bound for emitDCSel_spec (small context). -/
private theorem dcAuxSelFin (n p : Nat) (hp : p + divStepSize (n + 1) ≤ dcTotal n)
    (_hlin : n ≤ (n + 1) ^ 2)
    (hmul : (n + 2) *
      (192 * (p + 3 * (n + 2)) + 96 * (p + 3 * (n + 2) + 1 + (n + 2)) + 96 * (p + (n + 2)) +
          192 * (p + 4 * (n + 2) + 1 + (n + 2)) +
        74) ≤
    100000 * (n + 1) ^ 3) :
    1 * (16 * n + 10) + 2 * 2 + 2 +
      (1 * (16 * n + 10) + 2 * 2 + 2 +
        (1 * (16 * p + 10) + 1 +
          (3 * (16 * n + 10) + 2 * 6 + 2 +
            (1 * (16 * p + 10) + 1 +
              (3 * (16 * n + 10) + 2 * 7 + 2 +
                (1 * (16 * p + 10) + 1 +
                  (1 * (16 * p + 10) + 1 +
                    (4 * (16 * n + 10) + 2 * 9 + 2 +
                      (1 * (16 * p + 10) + 1 +
                        (4 * (16 * n + 10) + 2 * 9 + 2 +
                          ((n + 2) *
                                  (192 * (p + 3 * (n + 2)) + 96 * (p + 3 * (n + 2) + 1 + (n + 2)) + 96 * (p + (n + 2)) +
                                      192 * (p + 4 * (n + 2) + 1 + (n + 2)) +
                                    74) +
                                192 * (p + 3 * (n + 2)) +
                              50 +
                            (54 * dcTotal n + 18)))))))))))) ≤
    120000 * (n + 1) ^ 3 + 80000 * (n + 1) ^ 2 + 15000 := by
  have hMle := dcTotal_le_quad n
  have hstep : divStepSize (n + 1) = 5 * n + 11 := by unfold divStepSize; omega
  omega


private theorem emitDCSel_spec (n k Rb p : Nat) (ρ : Regs 16) (hc : LoopRegs16 n k Rb p ρ)
    (hp : p + divStepSize (n + 1) ≤ dcTotal n) :
    ∃ ρ', LoopRegs16 n k Rb p ρ' ∧
      Runs [] emitDCSel ρ 0 ρ' 0 (120000 * (n + 1) ^ 3 + 80000 * (n + 1) ^ 2 + 15000)
        (encodeQuantumGates (compile (dcTotal n)
          (selG (p + 3 * (n + 2)) (p + 3 * (n + 2) + 1) p (p + 4 * (n + 2) + 1) (n + 2)))) := by
  have hMle := dcTotal_le_quad n
  have hstep : divStepSize (n + 1) = 5 * n + 11 := by unfold divStepSize; omega
  have p1 := addLin_zero 4 12 (by decide) (by decide) (by decide) 1 2 n ρ hc.1 (hc.2.2.2.2 4 (by decide)) (hc.2.2.2.2 12 (by decide))
  set ρ1 := setR ρ 4 (1 * n + 2)
  have p2 := addLin_zero 5 12 (by decide) (by decide) (by decide) 1 2 n ρ1
    (by simp [ρ1, setR_other, hc.1]) (by simp [ρ1, setR_other, hc.2.2.2.2 5 (by decide)]) (by simp [ρ1, setR_other, hc.2.2.2.2 12 (by decide)])
  set ρ2 := setR ρ1 5 (1 * n + 2)
  have p3 := addCopies_spec (w := []) (3 : Fin 17) 6 12 (by decide) (by decide) (by decide) 1 ρ2 0
    (by simp [ρ2, ρ1, setR_other, hc.2.2.2.2 12 (by decide)])
  set ρ3 := setR ρ2 6 (ρ2 6 + 1 * ρ2 3)
  have hρ3_6 : ρ3 6 = p := by simp [ρ3, ρ2, ρ1, setR_same, setR_other, hc.2.2.2.1, hc.2.2.2.2 6 (by decide)]
  have p4 := addLin_spec (w := []) (0 : Fin 17) 6 12 (by decide) (by decide) (by decide) 3 6 ρ3 0
    (by simp [ρ3, ρ2, ρ1, setR_other, hc.2.2.2.2 12 (by decide)])
  set ρ4 := setR ρ3 6 (ρ3 6 + 3 * ρ3 0 + 6)
  have hρ4_6 : ρ4 6 = p + 3 * (n + 2) := by simp only [ρ4, setR_same]; rw [hρ3_6]; simp [ρ3, ρ2, ρ1, setR_other, hc.1]; omega
  have p5 := addCopies_spec (w := []) (3 : Fin 17) 7 12 (by decide) (by decide) (by decide) 1 ρ4 0
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.2.2.2 12 (by decide)])
  set ρ5 := setR ρ4 7 (ρ4 7 + 1 * ρ4 3)
  have hρ5_7 : ρ5 7 = p := by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_same, setR_other, hc.2.2.2.1, hc.2.2.2.2 7 (by decide)]
  have p6 := addLin_spec (w := []) (0 : Fin 17) 7 12 (by decide) (by decide) (by decide) 3 7 ρ5 0
    (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.2.2.2 12 (by decide)])
  set ρ6 := setR ρ5 7 (ρ5 7 + 3 * ρ5 0 + 7)
  have hρ6_7 : ρ6 7 = p + 3 * (n + 2) + 1 := by simp only [ρ6, setR_same]; rw [hρ5_7]; simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.1]; omega
  have p7 := addCopies_spec (w := []) (3 : Fin 17) 8 12 (by decide) (by decide) (by decide) 1 ρ6 0
    (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.2.2.2 12 (by decide)])
  set ρ7 := setR ρ6 8 (ρ6 8 + 1 * ρ6 3)
  have hρ7_8 : ρ7 8 = p := by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_same, setR_other, hc.2.2.2.1, hc.2.2.2.2 8 (by decide)]
  have p8 := addCopies_spec (w := []) (3 : Fin 17) 9 12 (by decide) (by decide) (by decide) 1 ρ7 0
    (by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.2.2.2 12 (by decide)])
  set ρ8 := setR ρ7 9 (ρ7 9 + 1 * ρ7 3)
  have hρ8_9 : ρ8 9 = p := by simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_same, setR_other, hc.2.2.2.1, hc.2.2.2.2 9 (by decide)]
  have p9 := addLin_spec (w := []) (0 : Fin 17) 9 12 (by decide) (by decide) (by decide) 4 9 ρ8 0
    (by simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.2.2.2 12 (by decide)])
  set ρ9 := setR ρ8 9 (ρ8 9 + 4 * ρ8 0 + 9)
  have hρ9_9 : ρ9 9 = p + 4 * (n + 2) + 1 := by simp only [ρ9, setR_same]; rw [hρ8_9]; simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.1]; omega
  have p10 := addCopies_spec (w := []) (3 : Fin 17) 10 12 (by decide) (by decide) (by decide) 1 ρ9 0
    (by simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.2.2.2 12 (by decide)])
  set ρ10 := setR ρ9 10 (ρ9 10 + 1 * ρ9 3)
  have hρ10_10 : ρ10 10 = p := by simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_same, setR_other, hc.2.2.2.1, hc.2.2.2.2 10 (by decide)]
  have p11 := addLin_spec (w := []) (0 : Fin 17) 10 12 (by decide) (by decide) (by decide) 4 9 ρ10 0
    (by simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.2.2.2 12 (by decide)])
  set ρ11 := setR ρ10 10 (ρ10 10 + 4 * ρ10 0 + 9)
  have hρ11_10 : ρ11 10 = p + 4 * (n + 2) + 1 := by simp only [ρ11, setR_same]; rw [hρ10_10]; simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.1]; omega
  have p12 := emitSelG_spec (m := dcTotal n) (w := []) (4 : Fin 17) 5 6 7 8 9 10 13 14 15 16
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (n + 2) (p + 3 * (n + 2)) (p + 3 * (n + 2) + 1) p (p + 4 * (n + 2) + 1)
    (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)) (by omega) (by omega) ρ11 0
    (by simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, setR_same])
    (by simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, setR_other, setR_same])
    (by simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, setR_other, hρ4_6])
    (by simp [ρ11, ρ10, ρ9, ρ8, ρ7, setR_other, hρ6_7])
    (by simp [ρ11, ρ10, ρ9, ρ8, setR_other, hρ7_8])
    (by simp [ρ11, ρ10, setR_other, hρ9_9]) hρ11_10
    (by simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.2.2.2 13 (by decide)])
    (by simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.2.2.2 14 (by decide)])
    (by simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.2.2.2 15 (by decide)])
    (by simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.2.2.2 16 (by decide)])
  set ρ12 := setR (setR (setR (setR (setR (setR ρ11 7 (p + 3 * (n + 2) + 1 + (n + 2)))
    9 (p + 4 * (n + 2) + 1 + (n + 2))) 4 0) 8 (p + (n + 2))) 10 (p + 4 * (n + 2) + 1 + (n + 2))) 5 0
  have hB12 : ∀ i : Fin 17, 4 ≤ i.val → i.val ≤ 12 → ρ12 i ≤ dcTotal n :=
    setR_le_4to12 5 _ _ (by omega) (setR_le_4to12 10 _ _ (by omega) (setR_le_4to12 8 _ _ (by omega)
      (setR_le_4to12 4 _ _ (by omega) (setR_le_4to12 9 _ _ (by omega) (setR_le_4to12 7 _ _ (by omega)
        (setR_le_4to12 10 _ _ (by simp [ρ11, setR_same] at hρ11_10; omega)
          (setR_le_4to12 10 _ _ (by simp [ρ10, setR_same] at hρ10_10; omega)
            (setR_le_4to12 9 _ _ (by simp [ρ9, setR_same] at hρ9_9; omega)
              (setR_le_4to12 9 _ _ (by simp [ρ8, setR_same] at hρ8_9; omega)
                (setR_le_4to12 8 _ _ (by simp [ρ7, setR_same] at hρ7_8; omega)
                  (setR_le_4to12 7 _ _ (by simp [ρ6, setR_same] at hρ6_7; omega)
                    (setR_le_4to12 7 _ _ (by simp [ρ5, setR_same] at hρ5_7; omega)
                      (setR_le_4to12 6 _ _ (by simp [ρ4, setR_same] at hρ4_6; omega)
                        (setR_le_4to12 6 _ _ (by simp [ρ3, setR_same] at hρ3_6; omega)
                          (setR_le_4to12 5 _ _ (by omega) (setR_le_4to12 4 _ _ (by omega)
                            (fun i hi1 _ => by rw [hc.2.2.2.2 i hi1]; omega)))))))))))))))))
  obtain ⟨ρF, hcF, p13⟩ := zeroWork4to12_spec n k Rb p ρ12
    (by simp [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.1])
    (by simp [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.1])
    (by simp [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.2.1])
    (by simp [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.2.2.1])
    (by simp [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.2.2.2 13 (by decide)])
    (by simp [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.2.2.2 14 (by decide)])
    (by simp [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.2.2.2 15 (by decide)])
    (by simp [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.2.2.2 16 (by decide)])
    (dcTotal n) hB12
  have hseq := runs_seq p1 (runs_seq p2 (runs_seq p3 (runs_seq p4 (runs_seq p5 (runs_seq p6
    (runs_seq p7 (runs_seq p8 (runs_seq p9 (runs_seq p10 (runs_seq p11 (runs_seq p12 p13)))))))))))
  simp only [List.nil_append, List.append_nil] at hseq
  refine ⟨ρF, hcF, runs_mono ?_ hseq⟩
  have hlin := hn_le_sq n
  have h23 : ρ2 3 = p := by simp [ρ2, ρ1, setR_other, hc.2.2.2.1]
  have h43 : ρ4 3 = p := by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.2.2.1]
  have h63 : ρ6 3 = p := by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.2.2.1]
  have h73 : ρ7 3 = p := by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.2.2.1]
  have h93 : ρ9 3 = p := by simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.2.2.1]
  have h30 : ρ3 0 = n := by simp [ρ3, ρ2, ρ1, setR_other, hc.1]
  have h50 : ρ5 0 = n := by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.1]
  have h80 : ρ8 0 = n := by simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.1]
  have h100 : ρ10 0 = n := by simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.1]
  rw [h23, h43, h63, h73, h93, h30, h50, h80, h100]
  have hmul : (n + 2) * (192 * (p + 3 * (n + 2)) + 96 * (p + 3 * (n + 2) + 1 + (n + 2)) +
      96 * (p + (n + 2)) + 192 * (p + 4 * (n + 2) + 1 + (n + 2)) + 74) ≤ 100000 * (n + 1) ^ 3 := by
    have h1 : 192 * (p + 3 * (n + 2)) + 96 * (p + 3 * (n + 2) + 1 + (n + 2)) +
        96 * (p + (n + 2)) + 192 * (p + 4 * (n + 2) + 1 + (n + 2)) + 74 ≤ 50000 * (n + 1) ^ 2 := dcAuxSel n p hp
    have h2 : n + 2 ≤ 2 * (n + 1) :=
      calc n + 2 = (n + 1) + 1 := rfl
        _ ≤ (n + 1) + (n + 1) := Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le n)) (n + 1)
        _ = 2 * (n + 1) := (Nat.two_mul (n + 1)).symm
    calc (n + 2) * (192 * (p + 3 * (n + 2)) + 96 * (p + 3 * (n + 2) + 1 + (n + 2)) +
          96 * (p + (n + 2)) + 192 * (p + 4 * (n + 2) + 1 + (n + 2)) + 74)
        ≤ (2 * (n + 1)) * (50000 * (n + 1) ^ 2) := Nat.mul_le_mul h2 h1
      _ = (2 * 50000) * ((n + 1) ^ 2 * (n + 1)) := by ac_rfl
      _ = 100000 * (n + 1) ^ 3 := by rw [← Nat.pow_succ]
  exact dcAuxSelFin n p hp hlin hmul

private theorem emitDCQbitAndAdvance_spec (n k Rb p : Nat) (ρ : Regs 16) (hc : LoopRegs16 n k Rb p ρ)
    (hk : k ≤ n + 1) (hRb : Rb ≤ dcTotal n) (hp_lo : 15 * n + 34 ≤ p) (hp : p + divStepSize (n + 1) ≤ dcTotal n) :
    ∃ ρ', LoopRegs16 n k (p + 4 * (n + 2) + 1) (p + divStepSize (n + 1)) ρ' ∧
      Runs [] emitDCQbitAndAdvance ρ 0 ρ' 0 (100000 * (n + 1) ^ 2 + 20000)
        (encodeQuantumGates (compile (dcTotal n)
          [AG.cx (p + 3 * (n + 2)) (14 * n + 32 + k)])) := by
  have hMle := dcTotal_le_quad n
  have hstep : divStepSize (n + 1) = 5 * n + 11 := by unfold divStepSize; omega
  have p1 := addCopies_spec (w := []) (3 : Fin 17) 4 12 (by decide) (by decide) (by decide) 1 ρ 0
    (hc.2.2.2.2 12 (by decide))
  set ρ1 := setR ρ 4 (ρ 4 + 1 * ρ 3)
  have hρ1_4 : ρ1 4 = p := by simp [ρ1, setR_same, hc.2.2.2.1, hc.2.2.2.2 4 (by decide)]
  have p2 := addLin_spec (w := []) (0 : Fin 17) 4 12 (by decide) (by decide) (by decide) 3 6 ρ1 0
    (by simp [ρ1, setR_other, hc.2.2.2.2 12 (by decide)])
  set ρ2 := setR ρ1 4 (ρ1 4 + 3 * ρ1 0 + 6)
  have hρ2_4 : ρ2 4 = p + 3 * (n + 2) := by simp only [ρ2, setR_same]; rw [hρ1_4]; simp [ρ1, setR_other, hc.1]; omega
  have p3 := addLin_zero 5 12 (by decide) (by decide) (by decide) 14 32 n ρ2
    (by simp [ρ2, ρ1, setR_other, hc.1]) (by simp [ρ2, ρ1, setR_other, hc.2.2.2.2 5 (by decide)])
    (by simp [ρ2, ρ1, setR_other, hc.2.2.2.2 12 (by decide)])
  set ρ3 := setR ρ2 5 (14 * n + 32)
  have p4 := addCopies_spec (w := []) (1 : Fin 17) 5 12 (by decide) (by decide) (by decide) 1 ρ3 0
    (by simp [ρ3, ρ2, ρ1, setR_other, hc.2.2.2.2 12 (by decide)])
  set ρ4 := setR ρ3 5 (ρ3 5 + 1 * ρ3 1)
  have hρ4_5 : ρ4 5 = 14 * n + 32 + k := by simp [ρ4, setR_same, ρ3, ρ2, ρ1, setR_other, hc.2.1]
  have hne : (⟨p + 3 * (n + 2), by omega⟩ : Fin (dcTotal n)) ≠ ⟨14 * n + 32 + k, by omega⟩ := by
    intro e; have := congrArg Fin.val e; dsimp at this; omega
  have p5 := emitQCNOT_spec (m := dcTotal n) (w := []) (4 : Fin 17) 5 13 14 15 16
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ4 0 (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.2.2.2 13 (by decide)])
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.2.2.2 14 (by decide)])
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.2.2.2 15 (by decide)])
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.2.2.2 16 (by decide)])
    ⟨p + 3 * (n + 2), by omega⟩ ⟨14 * n + 32 + k, by omega⟩ hne
    (by simp [ρ4, ρ3, setR_other, hρ2_4]) hρ4_5
  have p6 := zeroReg_spec (w := []) (2 : Fin 17) (ρ4 2) ρ4 0 rfl
  set ρ5 := setR ρ4 2 0
  have p7 := addCopies_spec (w := []) (3 : Fin 17) 2 12 (by decide) (by decide) (by decide) 1 ρ5 0
    (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.2.2.2 12 (by decide)])
  set ρ6 := setR ρ5 2 (ρ5 2 + 1 * ρ5 3)
  have hρ6_2 : ρ6 2 = p := by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_same, setR_other, hc.2.2.2.1]
  have p8 := addLin_spec (w := []) (0 : Fin 17) 2 12 (by decide) (by decide) (by decide) 4 9 ρ6 0
    (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.2.2.2 12 (by decide)])
  set ρ7 := setR ρ6 2 (ρ6 2 + 4 * ρ6 0 + 9)
  have hρ7_2 : ρ7 2 = p + 4 * (n + 2) + 1 := by simp only [ρ7, setR_same]; rw [hρ6_2]; simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.1]; omega
  have p9 := addLin_spec (w := []) (0 : Fin 17) 3 12 (by decide) (by decide) (by decide) 5 11 ρ7 0
    (by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.2.2.2 12 (by decide)])
  set ρ8 := setR ρ7 3 (ρ7 3 + 5 * ρ7 0 + 11)
  have hρ8_3 : ρ8 3 = p + divStepSize (n + 1) := by
    simp [ρ8, setR_same, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.1, hc.2.2.2.1]; omega
  have hB8 : ∀ i : Fin 17, 4 ≤ i.val → i.val ≤ 12 → ρ8 i ≤ dcTotal n :=
    setR_le_4to12 3 _ _ (by simp [ρ8, setR_same] at hρ8_3; omega) (setR_le_4to12 2 _ _ (by simp [ρ7, setR_same] at hρ7_2; omega)
      (setR_le_4to12 2 _ _ (by simp [ρ6, setR_same] at hρ6_2; omega) (setR_le_4to12 2 _ _ (by omega)
        (setR_le_4to12 5 _ _ (by simp [ρ4, setR_same] at hρ4_5; omega) (setR_le_4to12 5 _ _ (by omega)
          (setR_le_4to12 4 _ _ (by simp [ρ2, setR_same] at hρ2_4; omega) (setR_le_4to12 4 _ _ (by simp [ρ1, setR_same] at hρ1_4; omega)
            (fun i hi1 _ => by rw [hc.2.2.2.2 i hi1]; omega))))))))
  obtain ⟨ρF, hcF, p10⟩ := zeroWork4to12_spec n k (p + 4 * (n + 2) + 1) (p + divStepSize (n + 1)) ρ8
    (by simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.1])
    (by simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.1])
    (by simp [ρ8, setR_other, hρ7_2]) hρ8_3
    (by simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.2.2.2 13 (by decide)])
    (by simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.2.2.2 14 (by decide)])
    (by simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.2.2.2 15 (by decide)])
    (by simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.2.2.2 16 (by decide)])
    (dcTotal n) hB8
  have hseq := runs_seq p1 (runs_seq p2 (runs_seq p3 (runs_seq p4 (runs_seq p5
    (runs_seq p6 (runs_seq p7 (runs_seq p8 (runs_seq p9 p10))))))))
  simp only [List.nil_append, List.append_nil] at hseq
  have hout :
      encodeQuantumGate (QGate.cnot ⟨p + 3 * (n + 2), by omega⟩ ⟨14 * n + 32 + k, by omega⟩ hne) =
      encodeQuantumGates (compile (dcTotal n) [AG.cx (p + 3 * (n + 2)) (14 * n + 32 + k)]) := by
    rw [encodeQuantumGates_compile_cx (by omega) (by omega) (by omega) []]; simp [compile, encodeQuantumGates]
  rw [hout] at hseq
  refine ⟨ρF, hcF, runs_mono ?_ hseq⟩
  have hlin := hn_le_sq n
  have h03 : ρ 3 = p := hc.2.2.2.1
  have h10 : ρ1 0 = n := by simp [ρ1, setR_other, hc.1]
  have h31 : ρ3 1 = k := by simp [ρ3, ρ2, ρ1, setR_other, hc.2.1]
  have h42 : ρ4 2 = Rb := by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.2.1]
  have h53 : ρ5 3 = p := by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.2.2.2.1]
  have h60 : ρ6 0 = n := by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.1]
  have h70 : ρ7 0 = n := by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hc.1]
  rw [h03, h10, h31, h42, h53, h60, h70]
  omega

/-- Arithmetic helper for the loop budget in emitDCDivFwdLoop_spec (small context). -/
private theorem dcAuxLoopBud (n m c1 c2 : Nat)
    (h1 : c1 ≤ 2 + (30000 * (n + 1) ^ 3 + 50000 * (n + 1) ^ 2 + 10000 +
        (30000 * (n + 1) ^ 3 + 50000 * (n + 1) ^ 2 + 10000 +
          (30000 * (n + 1) ^ 3 + 50000 * (n + 1) ^ 2 + 10000 +
            (300000 * (n + 1) ^ 3 + 100000 * (n + 1) ^ 2 + 20000 +
              (120000 * (n + 1) ^ 3 + 80000 * (n + 1) ^ 2 + 15000 + (100000 * (n + 1) ^ 2 + 20000)))))))
    (h2 : c2 ≤ m * (520000 * (n + 1) ^ 3 + 450000 * (n + 1) ^ 2 + 100000) + 2) :
    c1 + c2 + 4 ≤ (m + 1) * (520000 * (n + 1) ^ 3 + 450000 * (n + 1) ^ 2 + 100000) + 2 := by
  rw [Nat.add_mul, Nat.one_mul]
  omega

private theorem emitDCDivFwdLoop_spec (n : Nat) :
    ∀ (m Rb p : Nat) (ρ0 : Regs 16),
      LoopRegs16 n m Rb p ρ0 →
      m ≤ n + 2 →
      Rb + (n + 2) ≤ p →
      15 * n + 34 ≤ p →
      p + m * divStepSize (n + 1) ≤ dcTotal n →
      ∃ ρF, LoopRegs16 n 0 (if m = 0 then Rb else p + (m - 1) * divStepSize (n + 1) + 4 * (n + 2) + 1)
          (p + m * divStepSize (n + 1)) ρF ∧
        Runs [] (.whileNZ 1 emitDCDivFwdBody) ρ0 0 ρF 0
          (m * (520000 * (n + 1) ^ 3 + 450000 * (n + 1) ^ 2 + 100000) + 2)
          (encodeQuantumGates (compile (dcTotal n)
            (divLoopG 0 (2 * n + 4) (14 * n + 32) (n + 1) m Rb p)))
  | 0, Rb, p, ρ0, hc, _, _, _, _ => by
    refine ⟨ρ0, by simpa using hc, ⟨2, by omega, ?_⟩⟩
    simpa [divLoopG, compile, encodeQuantumGates] using Exec.whileZ (w := []) hc.2.1
  | m + 1, Rb, p, ρ0, hc, hm, hRb_p, hp_lo, hp => by
    have hstep : divStepSize (n + 1) = 5 * n + 11 := by unfold divStepSize; omega
    have hmul : (m + 1) * divStepSize (n + 1) = m * divStepSize (n + 1) + divStepSize (n + 1) := by
      rw [Nat.add_mul, Nat.one_mul]
    have hp1 : p + divStepSize (n + 1) ≤ dcTotal n := by omega
    have hdec : Runs [] (.dec 1) ρ0 0 (setR ρ0 1 m) 0 2 [] := by
      have h := runs_dec (w := []) (1 : Fin 17) ρ0 0
      rw [hc.2.1, Nat.add_sub_cancel] at h
      exact h
    set ρd := setR ρ0 1 m
    have hcd : LoopRegs16 n m Rb p ρd :=
      ⟨by simp [ρd, setR_other, hc.1], by simp [ρd, setR_same],
       by simp [ρd, setR_other, hc.2.2.1], by simp [ρd, setR_other, hc.2.2.2.1],
       fun i hi => by simp [ρd, setR_other _ _ (show i ≠ 1 by intro e; subst e; omega), hc.2.2.2.2 i hi]⟩
    obtain ⟨ρ1, hc1, r1⟩ := emitDCPre_spec n m Rb p ρd hcd (by omega) hRb_p hp1
    obtain ⟨ρ2, hc2, r2⟩ := emitDCGeqCopy_spec n m Rb p ρ1 hc1 hp_lo hp1
    obtain ⟨ρ3, hc3, r3⟩ := emitDCGeqNotX_spec n m Rb p ρ2 hc2 hp1
    obtain ⟨ρ4, hc4, r4⟩ := emitDCGeqAdd_spec n m Rb p ρ3 hc3 hp1
    obtain ⟨ρ5, hc5, r5⟩ := emitDCSel_spec n m Rb p ρ4 hc4 hp1
    obtain ⟨ρ6, hc6, r6⟩ := emitDCQbitAndAdvance_spec n m Rb p ρ5 hc5 (by omega) (by omega) hp_lo hp1
    have hbody := runs_seq hdec (runs_seq r1 (runs_seq r2 (runs_seq r3 (runs_seq r4 (runs_seq r5 r6)))))
    simp only [List.nil_append] at hbody
    obtain ⟨c1, hc1b, he1⟩ := hbody
    obtain ⟨ρF, hcF, ⟨c2, hc2b, he2⟩⟩ := emitDCDivFwdLoop_spec n m (p + 4 * (n + 2) + 1)
      (p + divStepSize (n + 1)) ρ6 hc6 (by omega) (by omega) (by omega) (by omega)
    have hout :
        (encodeQuantumGates (compile (dcTotal n) ([AG.cx m p] ++ copyG Rb (p + 1) (n + 1))) ++
        (encodeQuantumGates (compile (dcTotal n) (copyG (2 * n + 4) (p + (n + 2)) (n + 2))) ++
        (encodeQuantumGates (compile (dcTotal n) (notG (p + (n + 2)) (n + 2) ++ [AG.x (p + 2 * (n + 2))])) ++
        (encodeQuantumGates (compile (dcTotal n) (addG p (p + (n + 2)) (p + 2 * (n + 2)) (p + 3 * (n + 2) + 1) (n + 2))) ++
        (encodeQuantumGates (compile (dcTotal n) (selG (p + 3 * (n + 2)) (p + 3 * (n + 2) + 1) p (p + 4 * (n + 2) + 1) (n + 2))) ++
         encodeQuantumGates (compile (dcTotal n) [AG.cx (p + 3 * (n + 2)) (14 * n + 32 + m)])))))) ++
        encodeQuantumGates (compile (dcTotal n)
          (divLoopG 0 (2 * n + 4) (14 * n + 32) (n + 1) m (p + 4 * (n + 2) + 1) (p + divStepSize (n + 1)))) =
        encodeQuantumGates (compile (dcTotal n)
          (divLoopG 0 (2 * n + 4) (14 * n + 32) (n + 1) (m + 1) Rb p)) := by
      simp only [divLoopG, divStepG, geqG, List.cons_append]
      have ha1 : p + (n + 1 + 1) = p + (n + 2) := by omega
      have ha2 : p + (n + 1 + 1) + (n + 1 + 1) = p + 2 * (n + 2) := by omega
      have ha3 : p + (n + 1 + 1) + 2 * (n + 1 + 1) + 1 = p + 3 * (n + 2) + 1 := by omega
      have ha4 : p + 3 * (n + 1 + 1) = p + 3 * (n + 2) := by omega
      have ha5 : p + 3 * (n + 1 + 1) + 1 = p + 3 * (n + 2) + 1 := by omega
      have ha6 : p + 4 * (n + 1 + 1) + 1 = p + 4 * (n + 2) + 1 := by omega
      have ha7 : n + 1 + 1 = n + 2 := by omega
      rw [ha1, ha2, ha3, ha4, ha5, ha6, ha7]
      simp only [List.nil_append, Nat.zero_add]
      repeat rw [← encodeQuantumGates_compile_append]
      simp only [List.cons_append]
      simp only [List.append_assoc]
    have hbud : (m + 1) * (520000 * (n + 1) ^ 3 + 450000 * (n + 1) ^ 2 + 100000) + 2 =
        m * (520000 * (n + 1) ^ 3 + 450000 * (n + 1) ^ 2 + 100000) + 2 +
        (520000 * (n + 1) ^ 3 + 450000 * (n + 1) ^ 2 + 100000) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hRbF : (if m = 0 then p + 4 * (n + 2) + 1
        else p + divStepSize (n + 1) + (m - 1) * divStepSize (n + 1) + 4 * (n + 2) + 1) =
        p + m * divStepSize (n + 1) + 4 * (n + 2) + 1 := by
      cases m with
      | zero => simp
      | succ m' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rw [Nat.add_mul, Nat.one_mul]; omega
    have hpF : p + divStepSize (n + 1) + m * divStepSize (n + 1) = p + (m + 1) * divStepSize (n + 1) := by omega
    rw [hRbF, hpF] at hcF
    refine ⟨ρF, by simpa using hcF, ⟨c1 + c2 + 4, dcAuxLoopBud n m c1 c2 hc1b hc2b, ?_⟩⟩
    have hw := Exec.whileS (by rw [hc.2.1]; omega : ρ0 1 ≠ 0) he1 he2
    rw [hout] at hw
    exact hw

/-- Final budget bound for emitDCDivFwd_spec (small context). -/
private theorem dcAuxFwdFin (n M t : Nat) (hlin : n ≤ (n + 1) ^ 2)
    (_hn23 : (n + 1) ^ 2 ≤ (n + 1) ^ 3) (_hn34 : (n + 1) ^ 3 ≤ (n + 1) ^ 4)
    (hmul : t ≤ 1100000 * (n + 1) ^ 4 + 900000 * (n + 1) ^ 3 + 200000 * (n + 1) ^ 2)
    (hdc : 72 * M ≤ 5040 * (n + 1) ^ 2) :
    1 * (16 * n + 10) + 2 * 2 + 2 +
      (13 * (16 * n + 10) + 2 * 30 + 2 +
        (15 * (16 * n + 10) + 2 * 34 + 2 + (t + 2 + (72 * M + 24)))) ≤
    1200000 * (n + 1) ^ 4 + 1000000 * (n + 1) ^ 3 + 300000 * (n + 1) ^ 2 + 100000 := by
  omega

private theorem emitDCDivFwd_spec (n : Nat) (ρ : Regs 16) (hc : Clean16 n ρ) :
    ∃ ρ', Clean16 n ρ' ∧
      Runs [] emitDCDivFwd ρ 0 ρ' 0 (1200000 * (n + 1) ^ 4 + 1000000 * (n + 1) ^ 3 + 300000 * (n + 1) ^ 2 + 100000)
        (encodeQuantumGates (compile (dcTotal n)
          (divG 0 (2 * n + 4) (n + 1) (n + 2) (13 * n + 30)))) := by
  have hMle := dcTotal_le_quad n
  have hstep : divStepSize (n + 1) = 5 * n + 11 := by unfold divStepSize; omega
  have hdiv_end : (15 * n + 34) + (n + 2) * divStepSize (n + 1) = 5 * n ^ 2 + 36 * n + 56 := by
    rw [hstep]
    have hnn : n * (5 * n) = 5 * n ^ 2 := by rw [Nat.pow_two]; ac_rfl
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, hnn]; omega
  have p1 := addLin_zero 1 12 (by decide) (by decide) (by decide) 1 2 n ρ hc.1 (hc.2 1 (by decide)) (hc.2 12 (by decide))
  set ρ1 := setR ρ 1 (1 * n + 2)
  have p2 := addLin_zero 2 12 (by decide) (by decide) (by decide) 13 30 n ρ1
    (by simp [ρ1, setR_other, hc.1]) (by simp [ρ1, setR_other, hc.2 2 (by decide)]) (by simp [ρ1, setR_other, hc.2 12 (by decide)])
  set ρ2 := setR ρ1 2 (13 * n + 30)
  have p3 := addLin_zero 3 12 (by decide) (by decide) (by decide) 15 34 n ρ2
    (by simp [ρ2, ρ1, setR_other, hc.1]) (by simp [ρ2, ρ1, setR_other, hc.2 3 (by decide)]) (by simp [ρ2, ρ1, setR_other, hc.2 12 (by decide)])
  set ρ3 := setR ρ2 3 (15 * n + 34)
  have hL3 : LoopRegs16 n (n + 2) (13 * n + 30) (15 * n + 34) ρ3 :=
    ⟨by simp [ρ3, ρ2, ρ1, setR_other, hc.1], by simp [ρ3, ρ2, ρ1, setR_other, setR_same],
     by simp [ρ3, ρ2, setR_other, setR_same], by simp [ρ3, setR_same],
     fun i hi => by
       have hi1 : i ≠ 1 := by intro e; subst e; omega
       have hi2 : i ≠ 2 := by intro e; subst e; omega
       have hi3 : i ≠ 3 := by intro e; subst e; omega
       have hi0 : i ≠ 0 := by intro e; subst e; omega
       simp [ρ3, ρ2, ρ1, setR_other _ _ hi3, setR_other _ _ hi2, setR_other _ _ hi1, hc.2 i hi0]⟩
  obtain ⟨ρ4, hc4, p4⟩ := emitDCDivFwdLoop_spec n (n + 2) (13 * n + 30) (15 * n + 34) ρ3 hL3
    (by omega) (by omega) (by omega) (by unfold dcTotal; omega)
  have hB4 : ∀ i : Fin 17, i ≠ 0 → ρ4 i ≤ dcTotal n := by
    intro i hi0
    by_cases h4 : 4 ≤ i.val
    · rw [hc4.2.2.2.2 i h4]; omega
    · rcases i with ⟨v, hv⟩
      dsimp at h4
      have hcases : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
      rcases hcases with h0 | h1 | h2 | h3
      · have hie : (⟨v, hv⟩ : Fin 17) = 0 := Fin.ext h0
        exact absurd hie hi0
      · have hie : (⟨v, hv⟩ : Fin 17) = 1 := Fin.ext h1
        rw [hie, hc4.2.1]; omega
      · have hie : (⟨v, hv⟩ : Fin 17) = 2 := Fin.ext h2
        rw [hie, hc4.2.2.1, ite_eq_right (show ¬ (n + 2 = 0) by omega)]
        rw [show n + 2 - 1 = n + 1 by omega, hstep]
        have hstep2 : (n + 2) * divStepSize (n + 1) = (n + 1) * (5 * n + 11) + (5 * n + 11) := by
          rw [hstep, show n + 2 = (n + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
        unfold dcTotal; omega
      · have hie : (⟨v, hv⟩ : Fin 17) = 3 := Fin.ext h3
        rw [hie, hc4.2.2.2.1, hdiv_end]; unfold dcTotal; omega
  obtain ⟨ρF, hcF, p5⟩ := zeroWork12_spec n ρ4 hc4.1
    (hc4.2.2.2.2 13 (by decide)) (hc4.2.2.2.2 14 (by decide))
    (hc4.2.2.2.2 15 (by decide)) (hc4.2.2.2.2 16 (by decide)) (dcTotal n) hB4
  have hseq := runs_seq p1 (runs_seq p2 (runs_seq p3 (runs_seq p4 p5)))
  simp only [List.nil_append, List.append_nil] at hseq
  have hout : divLoopG 0 (2 * n + 4) (14 * n + 32) (n + 1) (n + 2) (13 * n + 30) (15 * n + 34) =
      divG 0 (2 * n + 4) (n + 1) (n + 2) (13 * n + 30) := by
    unfold divG
    rw [show 13 * n + 30 + (n + 1 + 1) = 14 * n + 32 by omega,
        show 14 * n + 32 + (n + 2) = 15 * n + 34 by omega]
  rw [hout] at hseq
  refine ⟨ρF, hcF, runs_mono ?_ hseq⟩
  have hlin := hn_le_sq n
  have hn23 : (n + 1) ^ 2 ≤ (n + 1) ^ 3 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
  have hn34 : (n + 1) ^ 3 ≤ (n + 1) ^ 4 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
  have hmul : (n + 2) * (520000 * (n + 1) ^ 3 + 450000 * (n + 1) ^ 2 + 100000) ≤
      1100000 * (n + 1) ^ 4 + 900000 * (n + 1) ^ 3 + 200000 * (n + 1) ^ 2 := by
    have h2 : n + 2 ≤ 2 * (n + 1) := by omega
    calc (n + 2) * (520000 * (n + 1) ^ 3 + 450000 * (n + 1) ^ 2 + 100000)
        ≤ (2 * (n + 1)) * (520000 * (n + 1) ^ 3 + 450000 * (n + 1) ^ 2 + 100000) := Nat.mul_le_mul_right _ h2
      _ = 1040000 * ((n + 1) ^ 3 * (n + 1)) + 900000 * ((n + 1) ^ 2 * (n + 1)) + 200000 * (n + 1) := by
          rw [Nat.mul_add, Nat.mul_add]
          have a1 : 2 * (n + 1) * (520000 * (n + 1) ^ 3) = 1040000 * ((n + 1) ^ 3 * (n + 1)) := by
            have : 2 * 520000 = 1040000 := rfl; rw [← this]; ac_rfl
          have a2 : 2 * (n + 1) * (450000 * (n + 1) ^ 2) = 900000 * ((n + 1) ^ 2 * (n + 1)) := by
            have : 2 * 450000 = 900000 := rfl; rw [← this]; ac_rfl
          have a3 : 2 * (n + 1) * 100000 = 200000 * (n + 1) := by
            have : 2 * 100000 = 200000 := rfl; rw [← this]; ac_rfl
          rw [a1, a2, a3]
      _ = 1040000 * (n + 1) ^ 4 + 900000 * (n + 1) ^ 3 + 200000 * (n + 1) := by
          rw [← Nat.pow_succ, ← Nat.pow_succ]
      _ ≤ 1100000 * (n + 1) ^ 4 + 900000 * (n + 1) ^ 3 + 200000 * (n + 1) ^ 2 := by
          have hn12 : n + 1 ≤ (n + 1) ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
          omega
  have hdc : 72 * dcTotal n ≤ 5040 * (n + 1) ^ 2 :=
    Nat.le_trans (Nat.mul_le_mul_left 72 hMle) (Nat.le_of_eq (by rw [← Nat.mul_assoc]))
  exact dcAuxFwdFin n (dcTotal n) _ hlin hn23 hn34 hmul hdc

end PvsBQP.Stage4.RMEmitDivCheck
