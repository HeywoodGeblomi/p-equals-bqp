import Stage4RMEmitAnd
import Stage4ParseAG

/-!
# Stage 4 — Register-Machine Emitters for `Stage4ParseAG` Stride-2 Loops

Extends `Stage4RMEmitAG` + `Stage4RMEmitAnd` with proved `RM.Stmt` emitters for the
stride-2 `AG` loops used inside `Stage4ParseAG.parsePairG`:
1. `emitStride2CX` and `emitStride2CXRev`: forward and reverse stride-2 CNOT loops
   matching `evenCopyG s pFl` and `(evenCopyG s pFl).reverse`.
2. `emitStride2CCX`: stride-2 Toffoli loop matching `oddCCopyG ctrl Nb s`.
3. `parseStepCoreFamily_pUniform : PUniformQuantum parseStepCoreFamily`: end-to-end
   `PUniformQuantum` proof via `Stage4PolySize.polyTime_of_rm` for the full 5-stage
   Bennett stride-2 compute–controlled-copy–uncompute circuit
   `evenCopyG ++ andChainAux ++ oddCCopyG ++ (andChainAux).reverse ++ (evenCopyG).reverse`.

Zero `sorry`, zero `admit`, zero `native_decide`; axioms ⊆ `{propext, Classical.choice, Quot.sound}`.
-/

namespace PvsBQP.Stage4.RMEmitParse

open PvsBQP
open PvsBQP.RM
open PvsBQP.Stage4
open PvsBQP.Stage4.Arith
open PvsBQP.Stage4.PostProc
open PvsBQP.Stage4.ParseAG
open PvsBQP.Stage4.RMEmit
open PvsBQP.Stage4.RMEmitAG
open PvsBQP.Stage4.RMEmitAnd
open PvsBQP.Stage4.PolySize

private theorem runs_inc {k : Nat} {w : List OutSym} (r : Fin (k + 1)) (ρ : Regs k) (p : Nat) :
    Runs w (.inc r) ρ p (setR ρ r (ρ r + 1)) p 1 [] :=
  ⟨1, Nat.le_refl 1, Exec.inc r ρ p⟩

private theorem runs_dec {k : Nat} {w : List OutSym} (r : Fin (k + 1)) (ρ : Regs k) (p : Nat) :
    Runs w (.dec r) ρ p (setR ρ r (ρ r - 1)) p 2 [] :=
  ⟨2, Nat.le_refl 2, Exec.dec r ρ p⟩

private theorem runs_rw {k : Nat} {w : List OutSym} {s : Stmt k} {ρ ρ' : Regs k} {p p' b b' : Nat}
    {o o' : List OutSym} (h : Runs w s ρ p ρ' p' b o) (hb : b ≤ b') (ho : o = o') :
    Runs w s ρ p ρ' p' b' o' := by
  obtain ⟨c, hc, he⟩ := h
  exact ⟨c, Nat.le_trans hc hb, ho ▸ he⟩

private def zeroReg {k : Nat} (r : Fin (k + 1)) : Stmt k := .whileNZ r (.dec r)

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

private def addCopies {k : Nat} (src dst tmp : Fin (k + 1)) : Nat → Stmt k
  | 0 => .skip
  | a + 1 => .seq (copy src dst tmp) (addCopies src dst tmp a)

private theorem addCopies_spec {k : Nat} {w : List OutSym} (src dst tmp : Fin (k + 1))
    (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp) :
    ∀ (a : Nat) (ρ : Regs k) (pos : Nat), ρ tmp = 0 →
      Runs w (addCopies src dst tmp a) ρ pos
        (setR ρ dst (ρ dst + a * ρ src)) pos (a * (15 * ρ src + 4) + 1) []
  | 0, ρ, pos, _ => by
    have hρ : setR ρ dst (ρ dst + 0 * ρ src) = ρ := by
      funext i; by_cases h : i = dst
      · subst h; simp [setR_same]
      · rw [setR_other _ _ h]
    rw [hρ]
    exact ⟨0, by omega, Exec.skip ρ pos⟩
  | a + 1, ρ, pos, htmp => by
    have h1 := copy_spec (w := w) src dst tmp hsd hst hdt ρ pos htmp
    set ρ1 := setR ρ dst (ρ dst + ρ src)
    have h1_tmp : ρ1 tmp = 0 := by simp [ρ1, setR_other, hdt.symm, htmp]
    have h1_src : ρ1 src = ρ src := by simp [ρ1, setR_other, hsd]
    have h2 := addCopies_spec (w := w) src dst tmp hsd hst hdt a ρ1 pos h1_tmp
    have hset : setR ρ1 dst (ρ1 dst + a * ρ1 src) = setR ρ dst (ρ dst + (a + 1) * ρ src) := by
      funext i; by_cases h : i = dst
      · subst h; simp only [ρ1, setR_same, h1_src, Nat.add_mul, Nat.one_mul]; omega
      · simp [ρ1, setR_other _ _ h]
    rw [hset, h1_src] at h2
    have hseq := h1.seq h2
    refine runs_rw hseq ?_ (by simp)
    rw [Nat.add_mul, Nat.one_mul]; omega

private def addIncs {k : Nat} (r : Fin (k + 1)) : Nat → Stmt k
  | 0 => .skip
  | b + 1 => .seq (.inc r) (addIncs r b)

private theorem addIncs_spec {k : Nat} {w : List OutSym} (r : Fin (k + 1)) :
    ∀ (b : Nat) (ρ : Regs k) (pos : Nat),
      Runs w (addIncs r b) ρ pos (setR ρ r (ρ r + b)) pos (b + 1) []
  | 0, ρ, pos => by
    have hρ : setR ρ r (ρ r + 0) = ρ := by
      funext i; by_cases h : i = r
      · subst h; simp [setR_same]
      · rw [setR_other _ _ h]
    rw [hρ]
    exact ⟨0, by omega, Exec.skip ρ pos⟩
  | b + 1, ρ, pos => by
    have h1 := runs_inc (w := w) r ρ pos
    have h2 := addIncs_spec (w := w) r b (setR ρ r (ρ r + 1)) pos
    have hset : setR (setR ρ r (ρ r + 1)) r (setR ρ r (ρ r + 1) r + b) = setR ρ r (ρ r + (b + 1)) := by
      funext i; by_cases h : i = r
      · subst h; simp [setR_same]; omega
      · simp [setR_other _ _ h]
    rw [hset] at h2
    exact runs_rw (h1.seq h2) (by omega) (by simp)

private def setLin {k : Nat} (src dst tmp : Fin (k + 1)) (a b : Nat) : Stmt k :=
  .seq (addCopies src dst tmp a) (addIncs dst b)

private theorem setLin_spec {k : Nat} {w : List OutSym} (src dst tmp : Fin (k + 1))
    (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp)
    (a b : Nat) (ρ : Regs k) (pos : Nat) (hd0 : ρ dst = 0) (htmp : ρ tmp = 0) :
    Runs w (setLin src dst tmp a b) ρ pos
      (setR ρ dst (a * ρ src + b)) pos (a * (15 * ρ src + 4) + b + 2) [] := by
  have h1 := addCopies_spec (w := w) src dst tmp hsd hst hdt a ρ pos htmp
  have h2 := addIncs_spec (w := w) dst b (setR ρ dst (ρ dst + a * ρ src)) pos
  have hset : setR (setR ρ dst (ρ dst + a * ρ src)) dst
      (setR ρ dst (ρ dst + a * ρ src) dst + b) = setR ρ dst (a * ρ src + b) := by
    funext i; by_cases h : i = dst
    · subst h; simp [setR_same, hd0]
    · simp [setR_other _ _ h]
  rw [hset] at h2
  exact runs_rw (h1.seq h2) (by omega) (by simp)

/-! ## 1. Stride-2 `AG` loop decompositions for `evenCopyG` and `oddCCopyG` -/

/-- Forward stride-2 CNOT loop: `[.cx (s0 + 2*i) (d0 + i) | i ∈ 0..cnt-1]`. -/
def stride2CX (s0 d0 : Nat) : Nat → List AG
  | 0 => []
  | cnt + 1 => [.cx s0 d0] ++ stride2CX (s0 + 2) (d0 + 1) cnt

/-- Reverse stride-2 CNOT loop: `[.cx (s0 + 2*i) (d0 + i) | i ∈ cnt-1..0]`. -/
def stride2CXRev (s0 d0 : Nat) : Nat → List AG
  | 0 => []
  | cnt + 1 => [.cx (s0 + 2 * cnt) (d0 + cnt)] ++ stride2CXRev s0 d0 cnt

/-- Forward stride-2 Toffoli loop: `[.ccx ctrl (s0 + 2*i) (d0 + i) | i ∈ 0..cnt-1]`. -/
def stride2CCX (ctrl s0 d0 : Nat) : Nat → List AG
  | 0 => []
  | cnt + 1 => [.ccx ctrl s0 d0] ++ stride2CCX ctrl (s0 + 2) (d0 + 1) cnt

private theorem stride2CX_snoc : ∀ (cnt s0 d0 : Nat),
    stride2CX s0 d0 (cnt + 1) = stride2CX s0 d0 cnt ++ [.cx (s0 + 2 * cnt) (d0 + cnt)]
  | 0, s0, d0 => by simp [stride2CX]
  | cnt + 1, s0, d0 => by
    change [.cx s0 d0] ++ stride2CX (s0 + 2) (d0 + 1) (cnt + 1) = _
    rw [stride2CX_snoc cnt (s0 + 2) (d0 + 1)]
    simp [stride2CX, show s0 + 2 + 2 * cnt = s0 + 2 * (cnt + 1) by omega,
      show d0 + 1 + cnt = d0 + (cnt + 1) by omega]

theorem evenCopyG_eq_stride2CX (pFl : Nat) : ∀ (s : Nat),
    evenCopyG s pFl = stride2CX 0 pFl s
  | 0 => rfl
  | s + 1 => by
    change evenCopyG s pFl ++ [.cx (2 * s) (pFl + s)] = _
    rw [evenCopyG_eq_stride2CX pFl s, stride2CX_snoc s 0 pFl]
    simp

theorem evenCopyG_reverse_eq (pFl : Nat) : ∀ (s : Nat),
    (evenCopyG s pFl).reverse = stride2CXRev 0 pFl s
  | 0 => rfl
  | s + 1 => by
    change (evenCopyG s pFl ++ [AG.cx (2 * s) (pFl + s)]).reverse = _
    rw [List.reverse_append, List.reverse_singleton, evenCopyG_reverse_eq pFl s]
    simp [stride2CXRev]

private theorem stride2CCX_snoc (ctrl : Nat) : ∀ (cnt s0 d0 : Nat),
    stride2CCX ctrl s0 d0 (cnt + 1) =
      stride2CCX ctrl s0 d0 cnt ++ [.ccx ctrl (s0 + 2 * cnt) (d0 + cnt)]
  | 0, s0, d0 => by simp [stride2CCX]
  | cnt + 1, s0, d0 => by
    change [.ccx ctrl s0 d0] ++ stride2CCX ctrl (s0 + 2) (d0 + 1) (cnt + 1) = _
    rw [stride2CCX_snoc ctrl cnt (s0 + 2) (d0 + 1)]
    simp [stride2CCX, show s0 + 2 + 2 * cnt = s0 + 2 * (cnt + 1) by omega,
      show d0 + 1 + cnt = d0 + (cnt + 1) by omega]

theorem oddCCopyG_eq_stride2CCX (ctrl Nb : Nat) : ∀ (s : Nat),
    oddCCopyG ctrl Nb s = stride2CCX ctrl 1 Nb s
  | 0 => rfl
  | s + 1 => by
    change oddCCopyG ctrl Nb s ++ [.ccx ctrl (2 * s + 1) (Nb + s)] = _
    rw [oddCCopyG_eq_stride2CCX ctrl Nb s, stride2CCX_snoc ctrl s 1 Nb]
    simp [show 1 + 2 * s = 2 * s + 1 by omega]

/-! ## 2. `RM.Stmt` emitters for `stride2CX`, `stride2CXRev`, and `stride2CCX` -/

/-- `RM` loop emitting `encodeQuantumGates (compile m (stride2CX s0 d0 cnt))`.
    Entry: `rCnt = cnt`, `rS = s0`, `rD = d0`.
    Exit:  `rCnt = 0`, `rS = s0 + 2 * cnt`, `rD = d0 + cnt`. -/
def emitStride2CX {k : Nat} (rCnt rS rD y q b t : Fin (k + 1)) : Stmt k :=
  .whileNZ rCnt
    (.seq (emitQCNOT rS rD y q b t)
      (.seq (.inc rS) (.seq (.inc rS) (.seq (.inc rD) (.dec rCnt)))))

/-- `RM` loop emitting `encodeQuantumGates (compile m (stride2CXRev s0 d0 cnt))`.
    Entry: `rCnt = cnt`, `rS = s0 + 2 * cnt`, `rD = d0 + cnt`.
    Exit:  `rCnt = 0`, `rS = s0`, `rD = d0`. -/
def emitStride2CXRev {k : Nat} (rCnt rS rD y q b t : Fin (k + 1)) : Stmt k :=
  .whileNZ rCnt
    (.seq (.dec rS)
      (.seq (.dec rS)
        (.seq (.dec rD)
          (.seq (emitQCNOT rS rD y q b t) (.dec rCnt)))))

/-- `RM` loop emitting `encodeQuantumGates (compile m (stride2CCX ctrl s0 d0 cnt))`.
    Entry: `rCnt = cnt`, `rQ = ctrl`, `rS = s0`, `rD = d0`.
    Exit:  `rCnt = 0`, `rQ = ctrl`, `rS = s0 + 2 * cnt`, `rD = d0 + cnt`. -/
def emitStride2CCX {k : Nat} (rCnt rQ rS rD y q b t : Fin (k + 1)) : Stmt k :=
  .whileNZ rCnt
    (.seq (emitQToffoli rQ rS rD y q b t)
      (.seq (.inc rS) (.seq (.inc rS) (.seq (.inc rD) (.dec rCnt)))))

/-- **PROVED.** Exact specification and polynomial step bound for `emitStride2CX`. -/
theorem emitStride2CX_spec {k m : Nat} {w : List OutSym}
    (rCnt rS rD y q b t : Fin (k + 1))
    (hCS : rCnt ≠ rS) (hCD : rCnt ≠ rD)
    (hCy : rCnt ≠ y) (hCq : rCnt ≠ q) (hCb : rCnt ≠ b) (hCt : rCnt ≠ t)
    (hSD : rS ≠ rD)
    (hSy : rS ≠ y) (hSq : rS ≠ q) (hSb : rS ≠ b) (hSt : rS ≠ t)
    (hDy : rD ≠ y) (hDq : rD ≠ q) (hDb : rD ≠ b) (hDt : rD ≠ t)
    (hyq : y ≠ q) (hyb : y ≠ b) (hyt : y ≠ t) (hqb : q ≠ b) :
    ∀ (cnt s0 d0 : Nat)
      (_hSm : s0 + 2 * cnt ≤ m) (_hDm : d0 + cnt ≤ m)
      (_hDisj : ∀ i < cnt, s0 + 2 * i ≠ d0 + i)
      (ρ : Regs k) (pos : Nat),
      ρ rCnt = cnt → ρ rS = s0 → ρ rD = d0 →
      ρ y = 0 → ρ q = 0 → ρ b = 0 → ρ t = 0 →
      Runs w (emitStride2CX rCnt rS rD y q b t) ρ pos
        (setR (setR (setR ρ rS (s0 + 2 * cnt)) rD (d0 + cnt)) rCnt 0) pos
        (cnt * (96 * (s0 + 2 * cnt) + 96 * (d0 + cnt) + 40) + 2)
        (encodeQuantumGates (compile m (stride2CX s0 d0 cnt)))
  | 0, s0, d0, _, _, _, ρ, pos, hCnt, hS, hD, _, _, _, _ => by
    have hρ : setR (setR (setR ρ rS (s0 + 2 * 0)) rD (d0 + 0)) rCnt 0 = ρ := by
      funext r
      by_cases h1 : r = rCnt
      · subst h1; simp [setR_same, hCnt]
      · by_cases h2 : r = rD
        · subst h2; simp [setR_other _ _ h1, setR_same, hD]
        · by_cases h3 : r = rS
          · subst h3; simp [setR_other _ _ h1, setR_other _ _ h2, setR_same, hS]
          · simp [setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3]
    rw [hρ]
    exact ⟨2, by omega, by simpa [emitStride2CX, stride2CX, compile, encodeQuantumGates] using Exec.whileZ (w := w) hCnt⟩
  | cnt + 1, s0, d0, hSm, hDm, hDisj, ρ, pos, hCnt, hS, hD, hy0, hq0, hb0, ht0 => by
    have h0 : s0 < m := by omega
    have h1 : d0 < m := by omega
    have hne : s0 ≠ d0 := by simpa using hDisj 0 (Nat.succ_pos cnt)
    have hneFin : (⟨s0, h0⟩ : Fin m) ≠ ⟨d0, h1⟩ := fun h => hne (congrArg Fin.val h)
    have hstep_cnot := emitQCNOT_spec (m := m) (w := w) rS rD y q b t
      hSy hSt hDy hDt hyq hyb hyt hqb ρ pos hy0 hq0 hb0 ht0
      ⟨s0, h0⟩ ⟨d0, h1⟩ hneFin hS hD
    have hincS1 := runs_inc (w := w) rS ρ pos
    set ρ1 := setR ρ rS (ρ rS + 1)
    have hincS2 := runs_inc (w := w) rS ρ1 pos
    set ρ2 := setR ρ1 rS (ρ1 rS + 1)
    have hincD := runs_inc (w := w) rD ρ2 pos
    set ρ3 := setR ρ2 rD (ρ2 rD + 1)
    have hdecC := runs_dec (w := w) rCnt ρ3 pos
    set ρ4 := setR ρ3 rCnt (ρ3 rCnt - 1)
    have hρ4_cnt : ρ4 rCnt = cnt := by simp [ρ4, ρ3, ρ2, ρ1, setR_same, setR_other, hCS, hCD, hCnt]
    have hρ4_s : ρ4 rS = s0 + 2 := by simp [ρ4, ρ3, ρ2, ρ1, setR_same, setR_other, hCS.symm, hSD, hS]
    have hρ4_d : ρ4 rD = d0 + 1 := by simp [ρ4, ρ3, ρ2, ρ1, setR_same, setR_other, hCD.symm, hSD.symm, hD]
    have hρ4_y : ρ4 y = 0 := by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hCy.symm, hDy.symm, hSy.symm, hy0]
    have hρ4_q : ρ4 q = 0 := by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hCq.symm, hDq.symm, hSq.symm, hq0]
    have hρ4_b : ρ4 b = 0 := by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hCb.symm, hDb.symm, hSb.symm, hb0]
    have hρ4_t : ρ4 t = 0 := by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hCt.symm, hDt.symm, hSt.symm, ht0]
    have hrec := emitStride2CX_spec (m := m) (w := w) rCnt rS rD y q b t
      hCS hCD hCy hCq hCb hCt hSD hSy hSq hSb hSt hDy hDq hDb hDt hyq hyb hyt hqb
      cnt (s0 + 2) (d0 + 1) (by omega) (by omega)
      (fun i hi => by have h := hDisj (i + 1) (by omega); omega)
      ρ4 pos hρ4_cnt hρ4_s hρ4_d hρ4_y hρ4_q hρ4_b hρ4_t
    have hbody := hstep_cnot.seq (hincS1.seq (hincS2.seq (hincD.seq hdecC)))
    obtain ⟨c1, hc1, he1⟩ := hbody
    obtain ⟨c2, hc2, he2⟩ := hrec
    have hρF : setR (setR (setR ρ4 rS (s0 + 2 + 2 * cnt)) rD (d0 + 1 + cnt)) rCnt 0 =
        setR (setR (setR ρ rS (s0 + 2 * (cnt + 1))) rD (d0 + (cnt + 1))) rCnt 0 := by
      funext r
      by_cases h1 : r = rCnt
      · subst h1; simp [setR_same]
      · by_cases h2 : r = rD
        · subst h2; simp [setR_other _ _ h1, setR_same]; omega
        · by_cases h3 : r = rS
          · subst h3; simp [setR_other _ _ h1, setR_other _ _ h2, setR_same]; omega
          · simp [ρ4, ρ3, ρ2, ρ1, setR_other, h1, h2, h3]
    rw [hρF] at he2
    have hgate :
        (encodeQuantumGate (.cnot ⟨s0, h0⟩ ⟨d0, h1⟩ hneFin) ++ ([] ++ ([] ++ ([] ++ [])))) ++
          encodeQuantumGates (compile m (stride2CX (s0 + 2) (d0 + 1) cnt)) =
        encodeQuantumGates (compile m (stride2CX s0 d0 (cnt + 1))) := by
      simp only [List.append_nil]
      change encodeQuantumGate (.cnot ⟨s0, h0⟩ ⟨d0, h1⟩ hneFin) ++
          encodeQuantumGates (compile m (stride2CX (s0 + 2) (d0 + 1) cnt)) =
        encodeQuantumGates (compile m (.cx s0 d0 :: stride2CX (s0 + 2) (d0 + 1) cnt))
      rw [encodeQuantumGates_compile_cx h0 h1 hne]
    rw [← hgate]
    have hsteps : c1 + c2 + 4 ≤
        (cnt + 1) * (96 * (s0 + 2 * (cnt + 1)) + 96 * (d0 + (cnt + 1)) + 40) + 2 := by
      have hrec_le :
          cnt * (96 * (s0 + 2 + 2 * cnt) + 96 * (d0 + 1 + cnt) + 40) ≤
          cnt * (96 * (s0 + 2 * (cnt + 1)) + 96 * (d0 + (cnt + 1)) + 40) :=
        Nat.mul_le_mul_left cnt (by omega)
      have hmul :
          (cnt + 1) * (96 * (s0 + 2 * (cnt + 1)) + 96 * (d0 + (cnt + 1)) + 40) =
          cnt * (96 * (s0 + 2 * (cnt + 1)) + 96 * (d0 + (cnt + 1)) + 40) +
          (96 * (s0 + 2 * (cnt + 1)) + 96 * (d0 + (cnt + 1)) + 40) := by
        rw [Nat.add_mul, Nat.one_mul]
      omega
    refine ⟨c1 + c2 + 4, hsteps, ?_⟩
    simpa [emitStride2CX] using Exec.whileS (by omega : ρ rCnt ≠ 0) he1 he2

/-- **PROVED.** Exact specification and polynomial step bound for `emitStride2CXRev`. -/
theorem emitStride2CXRev_spec {k m : Nat} {w : List OutSym}
    (rCnt rS rD y q b t : Fin (k + 1))
    (hCS : rCnt ≠ rS) (hCD : rCnt ≠ rD)
    (hCy : rCnt ≠ y) (hCq : rCnt ≠ q) (hCb : rCnt ≠ b) (hCt : rCnt ≠ t)
    (hSD : rS ≠ rD)
    (hSy : rS ≠ y) (hSq : rS ≠ q) (hSb : rS ≠ b) (hSt : rS ≠ t)
    (hDy : rD ≠ y) (hDq : rD ≠ q) (hDb : rD ≠ b) (hDt : rD ≠ t)
    (hyq : y ≠ q) (hyb : y ≠ b) (hyt : y ≠ t) (hqb : q ≠ b) :
    ∀ (cnt s0 d0 : Nat)
      (_hSm : s0 + 2 * cnt ≤ m) (_hDm : d0 + cnt ≤ m)
      (_hDisj : ∀ i < cnt, s0 + 2 * i ≠ d0 + i)
      (ρ : Regs k) (pos : Nat),
      ρ rCnt = cnt → ρ rS = s0 + 2 * cnt → ρ rD = d0 + cnt →
      ρ y = 0 → ρ q = 0 → ρ b = 0 → ρ t = 0 →
      Runs w (emitStride2CXRev rCnt rS rD y q b t) ρ pos
        (setR (setR (setR ρ rS s0) rD d0) rCnt 0) pos
        (cnt * (96 * (s0 + 2 * cnt) + 96 * (d0 + cnt) + 40) + 2)
        (encodeQuantumGates (compile m (stride2CXRev s0 d0 cnt)))
  | 0, s0, d0, _, _, _, ρ, pos, hCnt, hS, hD, _, _, _, _ => by
    have hρ : setR (setR (setR ρ rS s0) rD d0) rCnt 0 = ρ := by
      funext r
      by_cases h1 : r = rCnt
      · subst h1; simp [setR_same, hCnt]
      · by_cases h2 : r = rD
        · subst h2; simp [setR_other _ _ h1, setR_same, hD]
        · by_cases h3 : r = rS
          · subst h3; simp [setR_other _ _ h1, setR_other _ _ h2, setR_same, hS]
          · simp [setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3]
    rw [hρ]
    exact ⟨2, by omega, by simpa [emitStride2CXRev, stride2CXRev, compile, encodeQuantumGates] using Exec.whileZ (w := w) hCnt⟩
  | cnt + 1, s0, d0, hSm, hDm, hDisj, ρ, pos, hCnt, hS, hD, hy0, hq0, hb0, ht0 => by
    have hdecS1 := runs_dec (w := w) rS ρ pos
    set ρ1 := setR ρ rS (ρ rS - 1)
    have hdecS2 := runs_dec (w := w) rS ρ1 pos
    set ρ2 := setR ρ1 rS (ρ1 rS - 1)
    have hdecD := runs_dec (w := w) rD ρ2 pos
    set ρ3 := setR ρ2 rD (ρ2 rD - 1)
    have hρ3_s : ρ3 rS = s0 + 2 * cnt := by simp [ρ3, ρ2, ρ1, setR_same, setR_other, hSD, hS]; omega
    have hρ3_d : ρ3 rD = d0 + cnt := by simp [ρ3, ρ2, ρ1, setR_same, setR_other, hSD.symm, hD]
    have hρ3_y : ρ3 y = 0 := by simp [ρ3, ρ2, ρ1, setR_other, hDy.symm, hSy.symm, hy0]
    have hρ3_q : ρ3 q = 0 := by simp [ρ3, ρ2, ρ1, setR_other, hDq.symm, hSq.symm, hq0]
    have hρ3_b : ρ3 b = 0 := by simp [ρ3, ρ2, ρ1, setR_other, hDb.symm, hSb.symm, hb0]
    have hρ3_t : ρ3 t = 0 := by simp [ρ3, ρ2, ρ1, setR_other, hDt.symm, hSt.symm, ht0]
    have h0 : s0 + 2 * cnt < m := by omega
    have h1 : d0 + cnt < m := by omega
    have hne : s0 + 2 * cnt ≠ d0 + cnt := hDisj cnt (by omega)
    have hneFin : (⟨s0 + 2 * cnt, h0⟩ : Fin m) ≠ ⟨d0 + cnt, h1⟩ := fun h => hne (congrArg Fin.val h)
    have hstep_cnot := emitQCNOT_spec (m := m) (w := w) rS rD y q b t
      hSy hSt hDy hDt hyq hyb hyt hqb ρ3 pos hρ3_y hρ3_q hρ3_b hρ3_t
      ⟨s0 + 2 * cnt, h0⟩ ⟨d0 + cnt, h1⟩ hneFin hρ3_s hρ3_d
    have hdecC := runs_dec (w := w) rCnt ρ3 pos
    set ρ4 := setR ρ3 rCnt (ρ3 rCnt - 1)
    have hρ4_cnt : ρ4 rCnt = cnt := by simp [ρ4, ρ3, ρ2, ρ1, setR_same, setR_other, hCS, hCD, hCnt]
    have hρ4_s : ρ4 rS = s0 + 2 * cnt := by simp [ρ4, setR_other, hCS.symm, hρ3_s]
    have hρ4_d : ρ4 rD = d0 + cnt := by simp [ρ4, setR_other, hCD.symm, hρ3_d]
    have hρ4_y : ρ4 y = 0 := by simp [ρ4, setR_other, hCy.symm, hρ3_y]
    have hρ4_q : ρ4 q = 0 := by simp [ρ4, setR_other, hCq.symm, hρ3_q]
    have hρ4_b : ρ4 b = 0 := by simp [ρ4, setR_other, hCb.symm, hρ3_b]
    have hρ4_t : ρ4 t = 0 := by simp [ρ4, setR_other, hCt.symm, hρ3_t]
    have hrec := emitStride2CXRev_spec (m := m) (w := w) rCnt rS rD y q b t
      hCS hCD hCy hCq hCb hCt hSD hSy hSq hSb hSt hDy hDq hDb hDt hyq hyb hyt hqb
      cnt s0 d0 (by omega) (by omega) (fun i hi => hDisj i (by omega))
      ρ4 pos hρ4_cnt hρ4_s hρ4_d hρ4_y hρ4_q hρ4_b hρ4_t
    have hbody := hdecS1.seq (hdecS2.seq (hdecD.seq (hstep_cnot.seq hdecC)))
    obtain ⟨c1, hc1, he1⟩ := hbody
    obtain ⟨c2, hc2, he2⟩ := hrec
    have hρF : setR (setR (setR ρ4 rS s0) rD d0) rCnt 0 =
        setR (setR (setR ρ rS s0) rD d0) rCnt 0 := by
      funext r
      by_cases h1 : r = rCnt
      · subst h1; simp [setR_same]
      · by_cases h2 : r = rD
        · subst h2; simp [setR_other _ _ h1, setR_same]
        · by_cases h3 : r = rS
          · subst h3; simp [setR_other _ _ h1, setR_other _ _ h2, setR_same]
          · simp [ρ4, ρ3, ρ2, ρ1, setR_other, h1, h2, h3]
    rw [hρF] at he2
    have hgate :
        ([] ++ ([] ++ ([] ++ (encodeQuantumGate (.cnot ⟨s0 + 2 * cnt, h0⟩ ⟨d0 + cnt, h1⟩ hneFin) ++ [])))) ++
          encodeQuantumGates (compile m (stride2CXRev s0 d0 cnt)) =
        encodeQuantumGates (compile m (stride2CXRev s0 d0 (cnt + 1))) := by
      simp only [List.nil_append, List.append_nil]
      change encodeQuantumGate (.cnot ⟨s0 + 2 * cnt, h0⟩ ⟨d0 + cnt, h1⟩ hneFin) ++
          encodeQuantumGates (compile m (stride2CXRev s0 d0 cnt)) =
        encodeQuantumGates (compile m (.cx (s0 + 2 * cnt) (d0 + cnt) :: stride2CXRev s0 d0 cnt))
      rw [encodeQuantumGates_compile_cx h0 h1 hne]
    rw [← hgate]
    have hsteps : c1 + c2 + 4 ≤
        (cnt + 1) * (96 * (s0 + 2 * (cnt + 1)) + 96 * (d0 + (cnt + 1)) + 40) + 2 := by
      have hrec_le :
          cnt * (96 * (s0 + 2 * cnt) + 96 * (d0 + cnt) + 40) ≤
          cnt * (96 * (s0 + 2 * (cnt + 1)) + 96 * (d0 + (cnt + 1)) + 40) :=
        Nat.mul_le_mul_left cnt (by omega)
      have hmul :
          (cnt + 1) * (96 * (s0 + 2 * (cnt + 1)) + 96 * (d0 + (cnt + 1)) + 40) =
          cnt * (96 * (s0 + 2 * (cnt + 1)) + 96 * (d0 + (cnt + 1)) + 40) +
          (96 * (s0 + 2 * (cnt + 1)) + 96 * (d0 + (cnt + 1)) + 40) := by
        rw [Nat.add_mul, Nat.one_mul]
      omega
    refine ⟨c1 + c2 + 4, hsteps, ?_⟩
    simpa [emitStride2CXRev] using Exec.whileS (by omega : ρ rCnt ≠ 0) he1 he2

/-- **PROVED.** Exact specification and polynomial step bound for `emitStride2CCX`. -/
theorem emitStride2CCX_spec {k m : Nat} {w : List OutSym}
    (rCnt rQ rS rD y q b t : Fin (k + 1))
    (hCQ : rCnt ≠ rQ) (hCS : rCnt ≠ rS) (hCD : rCnt ≠ rD)
    (hCy : rCnt ≠ y) (hCq : rCnt ≠ q) (hCb : rCnt ≠ b) (hCt : rCnt ≠ t)
    (hQS : rQ ≠ rS) (hQD : rQ ≠ rD)
    (hQy : rQ ≠ y) (hQq : rQ ≠ q) (hQb : rQ ≠ b) (hQt : rQ ≠ t)
    (hSD : rS ≠ rD)
    (hSy : rS ≠ y) (hSq : rS ≠ q) (hSb : rS ≠ b) (hSt : rS ≠ t)
    (hDy : rD ≠ y) (hDq : rD ≠ q) (hDb : rD ≠ b) (hDt : rD ≠ t)
    (hyq : y ≠ q) (hyb : y ≠ b) (hyt : y ≠ t) (hqb : q ≠ b) :
    ∀ (cnt ctrl s0 d0 : Nat)
      (_hQm : ctrl < m) (_hSm : s0 + 2 * cnt ≤ m) (_hDm : d0 + cnt ≤ m)
      (_hQS' : ∀ i < cnt, ctrl ≠ s0 + 2 * i)
      (_hQD' : ∀ i < cnt, ctrl ≠ d0 + i)
      (_hSD' : ∀ i < cnt, s0 + 2 * i ≠ d0 + i)
      (ρ : Regs k) (pos : Nat),
      ρ rCnt = cnt → ρ rQ = ctrl → ρ rS = s0 → ρ rD = d0 →
      ρ y = 0 → ρ q = 0 → ρ b = 0 → ρ t = 0 →
      Runs w (emitStride2CCX rCnt rQ rS rD y q b t) ρ pos
        (setR (setR (setR ρ rS (s0 + 2 * cnt)) rD (d0 + cnt)) rCnt 0) pos
        (cnt * (96 * ctrl + 96 * (s0 + 2 * cnt) + 96 * (d0 + cnt) + 50) + 2)
        (encodeQuantumGates (compile m (stride2CCX ctrl s0 d0 cnt)))
  | 0, ctrl, s0, d0, _, _, _, _, _, _, ρ, pos, hCnt, _, hS, hD, _, _, _, _ => by
    have hρ : setR (setR (setR ρ rS (s0 + 2 * 0)) rD (d0 + 0)) rCnt 0 = ρ := by
      funext r
      by_cases h1 : r = rCnt
      · subst h1; simp [setR_same, hCnt]
      · by_cases h2 : r = rD
        · subst h2; simp [setR_other _ _ h1, setR_same, hD]
        · by_cases h3 : r = rS
          · subst h3; simp [setR_other _ _ h1, setR_other _ _ h2, setR_same, hS]
          · simp [setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3]
    rw [hρ]
    exact ⟨2, by omega, by simpa [emitStride2CCX, stride2CCX, compile, encodeQuantumGates] using Exec.whileZ (w := w) hCnt⟩
  | cnt + 1, ctrl, s0, d0, hQm, hSm, hDm, hQS', hQD', hSD', ρ, pos,
      hCnt, hQ, hS, hD, hy0, hq0, hb0, ht0 => by
    have h0 : s0 < m := by omega
    have h1 : d0 < m := by omega
    have hqs : ctrl ≠ s0 := by simpa using hQS' 0 (Nat.succ_pos cnt)
    have hqd : ctrl ≠ d0 := by simpa using hQD' 0 (Nat.succ_pos cnt)
    have hsd : s0 ≠ d0 := by simpa using hSD' 0 (Nat.succ_pos cnt)
    have hn1 : (⟨ctrl, hQm⟩ : Fin m) ≠ ⟨d0, h1⟩ := fun h => hqd (congrArg Fin.val h)
    have hn2 : (⟨s0, h0⟩ : Fin m) ≠ ⟨d0, h1⟩ := fun h => hsd (congrArg Fin.val h)
    have hstep_ccx := emitQToffoli_spec (m := m) (w := w) rQ rS rD y q b t
      hQy hQt hSy hSt hDy hDt hyq hyb hyt hqb ρ pos hy0 hq0 hb0 ht0
      ⟨ctrl, hQm⟩ ⟨s0, h0⟩ ⟨d0, h1⟩ hn1 hn2 hQ hS hD
    have hincS1 := runs_inc (w := w) rS ρ pos
    set ρ1 := setR ρ rS (ρ rS + 1)
    have hincS2 := runs_inc (w := w) rS ρ1 pos
    set ρ2 := setR ρ1 rS (ρ1 rS + 1)
    have hincD := runs_inc (w := w) rD ρ2 pos
    set ρ3 := setR ρ2 rD (ρ2 rD + 1)
    have hdecC := runs_dec (w := w) rCnt ρ3 pos
    set ρ4 := setR ρ3 rCnt (ρ3 rCnt - 1)
    have hρ4_cnt : ρ4 rCnt = cnt := by simp [ρ4, ρ3, ρ2, ρ1, setR_same, setR_other, hCS, hCD, hCnt]
    have hρ4_q : ρ4 rQ = ctrl := by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hCQ.symm, hQD, hQS, hQ]
    have hρ4_s : ρ4 rS = s0 + 2 := by simp [ρ4, ρ3, ρ2, ρ1, setR_same, setR_other, hCS.symm, hSD, hS]
    have hρ4_d : ρ4 rD = d0 + 1 := by simp [ρ4, ρ3, ρ2, ρ1, setR_same, setR_other, hCD.symm, hSD.symm, hD]
    have hρ4_y : ρ4 y = 0 := by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hCy.symm, hDy.symm, hSy.symm, hy0]
    have hρ4_q0 : ρ4 q = 0 := by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hCq.symm, hDq.symm, hSq.symm, hq0]
    have hρ4_b : ρ4 b = 0 := by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hCb.symm, hDb.symm, hSb.symm, hb0]
    have hρ4_t : ρ4 t = 0 := by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hCt.symm, hDt.symm, hSt.symm, ht0]
    have hrec := emitStride2CCX_spec (m := m) (w := w) rCnt rQ rS rD y q b t
      hCQ hCS hCD hCy hCq hCb hCt hQS hQD hQy hQq hQb hQt hSD hSy hSq hSb hSt
      hDy hDq hDb hDt hyq hyb hyt hqb
      cnt ctrl (s0 + 2) (d0 + 1) hQm (by omega) (by omega)
      (fun i hi => by have h := hQS' (i + 1) (by omega); omega)
      (fun i hi => by have h := hQD' (i + 1) (by omega); omega)
      (fun i hi => by have h := hSD' (i + 1) (by omega); omega)
      ρ4 pos hρ4_cnt hρ4_q hρ4_s hρ4_d hρ4_y hρ4_q0 hρ4_b hρ4_t
    have hbody := hstep_ccx.seq (hincS1.seq (hincS2.seq (hincD.seq hdecC)))
    obtain ⟨c1, hc1, he1⟩ := hbody
    obtain ⟨c2, hc2, he2⟩ := hrec
    have hρF : setR (setR (setR ρ4 rS (s0 + 2 + 2 * cnt)) rD (d0 + 1 + cnt)) rCnt 0 =
        setR (setR (setR ρ rS (s0 + 2 * (cnt + 1))) rD (d0 + (cnt + 1))) rCnt 0 := by
      funext r
      by_cases h1 : r = rCnt
      · subst h1; simp [setR_same]
      · by_cases h2 : r = rD
        · subst h2; simp [setR_other _ _ h1, setR_same]; omega
        · by_cases h3 : r = rS
          · subst h3; simp [setR_other _ _ h1, setR_other _ _ h2, setR_same]; omega
          · simp [ρ4, ρ3, ρ2, ρ1, setR_other, h1, h2, h3]
    rw [hρF] at he2
    have hgate :
        (encodeQuantumGate (.toffoli ⟨ctrl, hQm⟩ ⟨s0, h0⟩ ⟨d0, h1⟩ hn1 hn2) ++ ([] ++ ([] ++ ([] ++ [])))) ++
          encodeQuantumGates (compile m (stride2CCX ctrl (s0 + 2) (d0 + 1) cnt)) =
        encodeQuantumGates (compile m (stride2CCX ctrl s0 d0 (cnt + 1))) := by
      simp only [List.append_nil]
      change encodeQuantumGate (.toffoli ⟨ctrl, hQm⟩ ⟨s0, h0⟩ ⟨d0, h1⟩ hn1 hn2) ++
          encodeQuantumGates (compile m (stride2CCX ctrl (s0 + 2) (d0 + 1) cnt)) =
        encodeQuantumGates (compile m (.ccx ctrl s0 d0 :: stride2CCX ctrl (s0 + 2) (d0 + 1) cnt))
      rw [encodeQuantumGates_compile_ccx hQm h0 h1 hqd hsd]
    rw [← hgate]
    have hsteps : c1 + c2 + 4 ≤
        (cnt + 1) * (96 * ctrl + 96 * (s0 + 2 * (cnt + 1)) + 96 * (d0 + (cnt + 1)) + 50) + 2 := by
      have hrec_le :
          cnt * (96 * ctrl + 96 * (s0 + 2 + 2 * cnt) + 96 * (d0 + 1 + cnt) + 50) ≤
          cnt * (96 * ctrl + 96 * (s0 + 2 * (cnt + 1)) + 96 * (d0 + (cnt + 1)) + 50) :=
        Nat.mul_le_mul_left cnt (by omega)
      have hmul :
          (cnt + 1) * (96 * ctrl + 96 * (s0 + 2 * (cnt + 1)) + 96 * (d0 + (cnt + 1)) + 50) =
          cnt * (96 * ctrl + 96 * (s0 + 2 * (cnt + 1)) + 96 * (d0 + (cnt + 1)) + 50) +
          (96 * ctrl + 96 * (s0 + 2 * (cnt + 1)) + 96 * (d0 + (cnt + 1)) + 50) := by
        rw [Nat.add_mul, Nat.one_mul]
      omega
    refine ⟨c1 + c2 + 4, hsteps, ?_⟩
    simpa [emitStride2CCX] using Exec.whileS (by omega : ρ rCnt ≠ 0) he1 he2

/-! ## 3. End-to-end `PUniformQuantum` for the 5-stage stride-2 `parsePairStep` core -/

/-- The 5-stage Bennett stride-2 core circuit on `n`-bit input (width `s = n + 1`):
    `evenCopyG ++ andChainAux ++ oddCCopyG ++ (andChainAux).reverse ++ (evenCopyG).reverse`.
    Total wires: `5 * n + 5 = n + (4 * n + 5)`. -/
def parseStepCoreAG (n : Nat) : List AG :=
  let s := n + 1
  let pFl := 2 * s
  let pAnd := 3 * s
  let Nb := 4 * s
  evenCopyG s pFl ++
  andChainAux pFl pAnd s ++
  oddCCopyG (pAnd + n) Nb s ++
  (andChainAux pFl pAnd s).reverse ++
  (evenCopyG s pFl).reverse

def parseStepCoreFamily : QuantumFamily := fun n =>
  { ancillas := 4 * n + 5
    gates := compile (n + (4 * n + 5)) (parseStepCoreAG n)
    output := ⟨4 * n + 4, by omega⟩ }

private abbrev CleanRegs (n : Nat) (ρ : Regs 11) : Prop :=
  ρ 0 = n ∧ ρ 1 = 0 ∧ ρ 2 = 0 ∧ ρ 3 = 0 ∧ ρ 4 = 0 ∧ ρ 5 = 0 ∧
  ρ 6 = 0 ∧ ρ 7 = 0 ∧ ρ 8 = 0 ∧ ρ 9 = 0 ∧ ρ 10 = 0 ∧ ρ 11 = 0

private def emitCoreHdr : Stmt 11 :=
  .seq (setLin 0 1 8 4 5)
  (.seq (setLin 0 2 8 4 4)
  (.seq (emitQHeader 1 2 8 9 10 11)
  (.seq (zeroReg 1) (zeroReg 2))))

private def emitCoreEven : Stmt 11 :=
  .seq (setLin 0 1 8 1 1)
  (.seq (setLin 0 3 8 2 2)
  (.seq (emitStride2CX 1 2 3 8 9 10 11)
  (.seq (zeroReg 2) (zeroReg 3))))

private def emitCoreAnd : Stmt 11 :=
  .seq (setLin 0 2 8 2 2)
  (.seq (setLin 0 3 8 3 3)
  (.seq (emitQCNOT 2 3 8 9 10 11)
  (.seq (setLin 0 1 8 1 0)
  (.seq (setLin 0 4 8 3 3)
  (.seq (setLin 0 5 8 2 3)
  (.seq (setLin 0 6 8 3 4)
  (.seq (emitAndChainTail 1 4 5 6 8 9 10 11)
  (.seq (zeroReg 2) (.seq (zeroReg 3) (.seq (zeroReg 4) (.seq (zeroReg 5) (zeroReg 6))))))))))))

private def emitCoreOdd : Stmt 11 :=
  .seq (setLin 0 1 8 1 1)
  (.seq (setLin 0 2 8 4 3)
  (.seq (setLin 0 3 8 0 1)
  (.seq (setLin 0 4 8 4 4)
  (.seq (emitStride2CCX 1 2 3 4 8 9 10 11)
  (.seq (zeroReg 2) (.seq (zeroReg 3) (zeroReg 4)))))))

private def emitCoreAndRev : Stmt 11 :=
  .seq (setLin 0 1 8 1 0)
  (.seq (setLin 0 4 8 4 3)
  (.seq (setLin 0 5 8 3 3)
  (.seq (setLin 0 6 8 4 4)
  (.seq (emitAndChainTailRev 1 4 5 6 8 9 10 11)
  (.seq (.dec 5)
  (.seq (emitQCNOT 5 4 8 9 10 11)
  (.seq (zeroReg 4) (.seq (zeroReg 5) (zeroReg 6)))))))))

private def emitCoreEvenRev : Stmt 11 :=
  .seq (setLin 0 1 8 1 1)
  (.seq (setLin 0 2 8 2 2)
  (.seq (setLin 0 3 8 3 3)
  (emitStride2CXRev 1 2 3 8 9 10 11)))

private def emitParseStepCore : Stmt 11 :=
  .seq emitCoreHdr (.seq emitCoreEven (.seq emitCoreAnd
    (.seq emitCoreOdd (.seq emitCoreAndRev emitCoreEvenRev))))

private theorem emitCoreHdr_spec (n : Nat) :
    ∃ ρF, CleanRegs n ρF ∧
      Runs [] emitCoreHdr (regs0 11 n) 0 ρF 0 (1200 * (n + 1) + 600)
        (encodeHeader (4 * n + 5) (4 * n + 4)) := by
  have h1 := setLin_spec (w := []) (0 : Fin 12) 1 8 (by decide) (by decide) (by decide) 4 5 (regs0 11 n) 0 rfl rfl
  set ρ1 := setR (regs0 11 n) 1 (4 * regs0 11 n 0 + 5)
  have h2 := setLin_spec (w := []) (0 : Fin 12) 2 8 (by decide) (by decide) (by decide) 4 4 ρ1 0
    (by simp [ρ1, regs0, setR_other]) (by simp [ρ1, regs0, setR_other])
  set ρ2 := setR ρ1 2 (4 * ρ1 0 + 4)
  have h2v : ρ2 0 = n ∧ ρ2 1 = 4 * n + 5 ∧ ρ2 2 = 4 * n + 4 ∧ ρ2 3 = 0 ∧ ρ2 4 = 0 ∧
      ρ2 5 = 0 ∧ ρ2 6 = 0 ∧ ρ2 7 = 0 ∧ ρ2 8 = 0 ∧ ρ2 9 = 0 ∧ ρ2 10 = 0 ∧ ρ2 11 = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [ρ2, ρ1, regs0, setR_same, setR_other]
  rcases h2v with ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩
  have hHdr := emitQHeader_spec (w := []) (1 : Fin 12) 2 8 9 10 11
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ2 0 a8 a9 a10 a11
  have z1 := zeroReg_spec (w := []) (1 : Fin 12) (4 * n + 5) ρ2 0 a1
  have z2 := zeroReg_spec (w := []) (2 : Fin 12) (4 * n + 4) (setR ρ2 1 0) 0 (by simp [setR_other, a2])
  refine ⟨_, ?_, runs_rw (h1.seq (h2.seq (hHdr.seq (z1.seq z2)))) ?_ ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [setR_same, setR_other, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11]
  · simp [ρ1, regs0, setR, a1, a2]; omega
  · simp [a1, a2]

private theorem emitCoreEven_spec (n : Nat) (ρ0 : Regs 11) (h0 : CleanRegs n ρ0) :
    ∃ ρF, CleanRegs n ρF ∧
      Runs [] emitCoreEven ρ0 0 ρF 0 (1000 * (n + 1) ^ 2 + 1000 * (n + 1) + 400)
        (encodeQuantumGates (compile (n + (4 * n + 5)) (evenCopyG (n + 1) (2 * (n + 1))))) := by
  rcases h0 with ⟨h00, h01, h02, h03, h04, h05, h06, h07, h08, h09, h010, h011⟩
  have h1 := setLin_spec (w := []) (0 : Fin 12) 1 8 (by decide) (by decide) (by decide) 1 1 ρ0 0 h01 h08
  set ρ1 := setR ρ0 1 (1 * ρ0 0 + 1)
  have h2 := setLin_spec (w := []) (0 : Fin 12) 3 8 (by decide) (by decide) (by decide) 2 2 ρ1 0
    (by simp [ρ1, setR_other, h03]) (by simp [ρ1, setR_other, h08])
  set ρ2 := setR ρ1 3 (2 * ρ1 0 + 2)
  have h2v : ρ2 0 = n ∧ ρ2 1 = n + 1 ∧ ρ2 2 = 0 ∧ ρ2 3 = 2 * n + 2 ∧ ρ2 4 = 0 ∧
      ρ2 5 = 0 ∧ ρ2 6 = 0 ∧ ρ2 7 = 0 ∧ ρ2 8 = 0 ∧ ρ2 9 = 0 ∧ ρ2 10 = 0 ∧ ρ2 11 = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [ρ2, ρ1, setR_same, setR_other, h00, h01, h02, h03, h04, h05, h06, h07, h08, h09, h010, h011] <;> omega
  rcases h2v with ⟨e0, e1v, e2v, e3v, e4v, e5v, e6v, e7v, e8v, e9v, e10v, e11v⟩
  have hLoop := emitStride2CX_spec (m := n + (4 * n + 5)) (w := []) (1 : Fin 12) 2 3 8 9 10 11
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (n + 1) 0 (2 * (n + 1)) (by omega) (by omega) (fun i hi => by omega)
    ρ2 0 e1v e2v (by omega) e8v e9v e10v e11v
  set ρ3 := setR (setR (setR ρ2 2 (0 + 2 * (n + 1))) 3 (2 * (n + 1) + (n + 1))) 1 0
  have z2 := zeroReg_spec (w := []) (2 : Fin 12) (2 * n + 2) ρ3 0 (by simp [ρ3, setR_same, setR_other]; omega)
  have z3 := zeroReg_spec (w := []) (3 : Fin 12) (3 * n + 3) (setR ρ3 2 0) 0 (by simp [ρ3, setR_same, setR_other]; omega)
  refine ⟨_, ?_, runs_rw (h1.seq (h2.seq (hLoop.seq (z2.seq z3)))) ?_ ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [ρ3, setR_same, setR_other, e0, e1v, e2v, e3v, e4v, e5v, e6v, e7v, e8v, e9v, e10v, e11v]
  · simp only [ρ1, setR, h00, Fin.reduceEq, ↓reduceIte]
    have hsq : (n + 1) * (96 * (0 + 2 * (n + 1)) + 96 * (2 * (n + 1) + (n + 1)) + 40) ≤
        600 * (n + 1) ^ 2 := by
      calc (n + 1) * (96 * (0 + 2 * (n + 1)) + 96 * (2 * (n + 1) + (n + 1)) + 40)
          ≤ (n + 1) * (600 * (n + 1)) := Nat.mul_le_mul_left _ (by omega)
        _ = 600 * (n + 1) ^ 2 := by rw [Nat.pow_two, Nat.mul_left_comm]
    omega
  · simp [evenCopyG_eq_stride2CX]

private theorem emitCoreAnd_spec (n : Nat) (ρ0 : Regs 11) (h0 : CleanRegs n ρ0) :
    ∃ ρF, CleanRegs n ρF ∧
      Runs [] emitCoreAnd ρ0 0 ρF 0 (1800 * (n + 1) ^ 2 + 1600 * (n + 1) + 600)
        (encodeQuantumGates (compile (n + (4 * n + 5))
          (andChainAux (2 * (n + 1)) (3 * (n + 1)) (n + 1)))) := by
  rcases h0 with ⟨h00, h01, h02, h03, h04, h05, h06, h07, h08, h09, h010, h011⟩
  have h1 := setLin_spec (w := []) (0 : Fin 12) 2 8 (by decide) (by decide) (by decide) 2 2 ρ0 0 h02 h08
  set ρ1 := setR ρ0 2 (2 * ρ0 0 + 2)
  have h2 := setLin_spec (w := []) (0 : Fin 12) 3 8 (by decide) (by decide) (by decide) 3 3 ρ1 0
    (by simp [ρ1, setR_other, h03]) (by simp [ρ1, setR_other, h08])
  set ρ2 := setR ρ1 3 (3 * ρ1 0 + 3)
  have hne : (⟨2 * (n + 1), by omega⟩ : Fin (n + (4 * n + 5))) ≠ ⟨3 * (n + 1), by omega⟩ := by
    intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
  have hCX := emitQCNOT_spec (m := n + (4 * n + 5)) (w := []) (2 : Fin 12) 3 8 9 10 11
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ2 0 (by simp [ρ2, ρ1, setR_other, h08]) (by simp [ρ2, ρ1, setR_other, h09])
    (by simp [ρ2, ρ1, setR_other, h010]) (by simp [ρ2, ρ1, setR_other, h011])
    ⟨2 * (n + 1), by omega⟩ ⟨3 * (n + 1), by omega⟩ hne
    (by simp [ρ2, ρ1, setR, h00]; omega)
    (by simp [ρ2, ρ1, setR, h00]; omega)
  have h3 := setLin_spec (w := []) (0 : Fin 12) 1 8 (by decide) (by decide) (by decide) 1 0 ρ2 0
    (by simp [ρ2, ρ1, setR_other, h01]) (by simp [ρ2, ρ1, setR_other, h08])
  set ρ3 := setR ρ2 1 (1 * ρ2 0 + 0)
  have h4 := setLin_spec (w := []) (0 : Fin 12) 4 8 (by decide) (by decide) (by decide) 3 3 ρ3 0
    (by simp [ρ3, ρ2, ρ1, setR_other, h04]) (by simp [ρ3, ρ2, ρ1, setR_other, h08])
  set ρ4 := setR ρ3 4 (3 * ρ3 0 + 3)
  have h5 := setLin_spec (w := []) (0 : Fin 12) 5 8 (by decide) (by decide) (by decide) 2 3 ρ4 0
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, h05]) (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, h08])
  set ρ5 := setR ρ4 5 (2 * ρ4 0 + 3)
  have h6 := setLin_spec (w := []) (0 : Fin 12) 6 8 (by decide) (by decide) (by decide) 3 4 ρ5 0
    (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h06]) (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h08])
  set ρ6 := setR ρ5 6 (3 * ρ5 0 + 4)
  have h6v : ρ6 0 = n ∧ ρ6 1 = n ∧ ρ6 2 = 2 * n + 2 ∧ ρ6 3 = 3 * n + 3 ∧ ρ6 4 = 3 * n + 3 ∧
      ρ6 5 = 2 * n + 3 ∧ ρ6 6 = 3 * n + 4 ∧ ρ6 7 = 0 ∧ ρ6 8 = 0 ∧ ρ6 9 = 0 ∧ ρ6 10 = 0 ∧ ρ6 11 = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_same, setR_other, h00, h01, h02, h03, h04, h05, h06, h07, h08, h09, h010, h011] <;> omega
  rcases h6v with ⟨t0v, t1v, t2v, t3v, t4v, t5v, t6v, t7v, t8v, t9v, t10v, t11v⟩
  have hTail := emitAndChainTail_spec (m := n + (4 * n + 5)) (w := []) (1 : Fin 12) 4 5 6 8 9 10 11
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    n (2 * (n + 1)) (3 * (n + 1)) 0 (by omega) (by omega) (by omega) (by omega)
    ρ6 0 t1v (by omega) (by omega) (by omega) t8v t9v t10v t11v
  set ρ7 := setR (setR (setR (setR ρ6 4 (3 * (n + 1) + 0 + n)) 5 (2 * (n + 1) + (0 + 1) + n))
    6 (3 * (n + 1) + (0 + 1) + n)) 1 0
  have z2 := zeroReg_spec (w := []) (2 : Fin 12) (2 * n + 2) ρ7 0 (by simp [ρ7, setR_other, t2v])
  have z3 := zeroReg_spec (w := []) (3 : Fin 12) (3 * n + 3) (setR ρ7 2 0) 0 (by simp [ρ7, setR_other, t3v])
  have z4 := zeroReg_spec (w := []) (4 : Fin 12) (4 * n + 3) (setR (setR ρ7 2 0) 3 0) 0
    (by simp [ρ7, setR_same, setR_other]; omega)
  have z5 := zeroReg_spec (w := []) (5 : Fin 12) (3 * n + 3) (setR (setR (setR ρ7 2 0) 3 0) 4 0) 0
    (by simp [ρ7, setR_same, setR_other]; omega)
  have z6 := zeroReg_spec (w := []) (6 : Fin 12) (4 * n + 4) (setR (setR (setR (setR ρ7 2 0) 3 0) 4 0) 5 0) 0
    (by simp [ρ7, setR_same, setR_other]; omega)
  have hAll := h1.seq (h2.seq (hCX.seq (h3.seq (h4.seq (h5.seq (h6.seq (hTail.seq
    (z2.seq (z3.seq (z4.seq (z5.seq z6)))))))))))
  refine ⟨_, ?_, runs_rw hAll ?_ ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [ρ7, setR_same, setR_other, t0v, t1v, t2v, t3v, t4v, t5v, t6v, t7v, t8v, t9v, t10v, t11v]
  · simp only [ρ5, ρ4, ρ3, ρ2, ρ1, setR, h00, Fin.reduceEq, ↓reduceIte]
    have hsq : n * (96 * (3 * (n + 1) + 0 + n) + 96 * (2 * (n + 1) + (0 + 1) + n) +
        96 * (3 * (n + 1) + (0 + 1) + n) + 50) ≤ 1200 * (n + 1) ^ 2 := by
      calc n * (96 * (3 * (n + 1) + 0 + n) + 96 * (2 * (n + 1) + (0 + 1) + n) +
              96 * (3 * (n + 1) + (0 + 1) + n) + 50)
          ≤ (n + 1) * (1200 * (n + 1)) := Nat.mul_le_mul (by omega) (by omega)
        _ = 1200 * (n + 1) ^ 2 := by rw [Nat.pow_two, Nat.mul_left_comm]
    omega
  · simp only [List.nil_append, List.append_nil]
    rw [andChainAux_eq_cx_append_tail (2 * (n + 1)) (3 * (n + 1)) n]
    exact (encodeQuantumGates_compile_cx (m := n + (4 * n + 5)) (by omega) (by omega) (by omega) _).symm

private theorem emitCoreOdd_spec (n : Nat) (ρ0 : Regs 11) (h0 : CleanRegs n ρ0) :
    ∃ ρF, CleanRegs n ρF ∧
      Runs [] emitCoreOdd ρ0 0 ρF 0 (1800 * (n + 1) ^ 2 + 1600 * (n + 1) + 600)
        (encodeQuantumGates (compile (n + (4 * n + 5))
          (oddCCopyG (3 * (n + 1) + n) (4 * (n + 1)) (n + 1)))) := by
  rcases h0 with ⟨h00, h01, h02, h03, h04, h05, h06, h07, h08, h09, h010, h011⟩
  have h1 := setLin_spec (w := []) (0 : Fin 12) 1 8 (by decide) (by decide) (by decide) 1 1 ρ0 0 h01 h08
  set ρ1 := setR ρ0 1 (1 * ρ0 0 + 1)
  have h2 := setLin_spec (w := []) (0 : Fin 12) 2 8 (by decide) (by decide) (by decide) 4 3 ρ1 0
    (by simp [ρ1, setR_other, h02]) (by simp [ρ1, setR_other, h08])
  set ρ2 := setR ρ1 2 (4 * ρ1 0 + 3)
  have h3 := setLin_spec (w := []) (0 : Fin 12) 3 8 (by decide) (by decide) (by decide) 0 1 ρ2 0
    (by simp [ρ2, ρ1, setR_other, h03]) (by simp [ρ2, ρ1, setR_other, h08])
  set ρ3 := setR ρ2 3 (0 * ρ2 0 + 1)
  have h4 := setLin_spec (w := []) (0 : Fin 12) 4 8 (by decide) (by decide) (by decide) 4 4 ρ3 0
    (by simp [ρ3, ρ2, ρ1, setR_other, h04]) (by simp [ρ3, ρ2, ρ1, setR_other, h08])
  set ρ4 := setR ρ3 4 (4 * ρ3 0 + 4)
  have h4v : ρ4 0 = n ∧ ρ4 1 = n + 1 ∧ ρ4 2 = 4 * n + 3 ∧ ρ4 3 = 1 ∧ ρ4 4 = 4 * n + 4 ∧
      ρ4 5 = 0 ∧ ρ4 6 = 0 ∧ ρ4 7 = 0 ∧ ρ4 8 = 0 ∧ ρ4 9 = 0 ∧ ρ4 10 = 0 ∧ ρ4 11 = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [ρ4, ρ3, ρ2, ρ1, setR_same, setR_other, h00, h01, h02, h03, h04, h05, h06, h07, h08, h09, h010, h011] <;> omega
  rcases h4v with ⟨o0v, o1v, o2v, o3v, o4v, o5v, o6v, o7v, o8v, o9v, o10v, o11v⟩
  have hLoop := emitStride2CCX_spec (m := n + (4 * n + 5)) (w := []) (1 : Fin 12) 2 3 4 8 9 10 11
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (n + 1) (3 * (n + 1) + n) 1 (4 * (n + 1)) (by omega) (by omega) (by omega)
    (fun i hi => by omega) (fun i hi => by omega) (fun i hi => by omega)
    ρ4 0 o1v (by omega) o3v (by omega) o8v o9v o10v o11v
  set ρ5 := setR (setR (setR ρ4 3 (1 + 2 * (n + 1))) 4 (4 * (n + 1) + (n + 1))) 1 0
  have z2 := zeroReg_spec (w := []) (2 : Fin 12) (4 * n + 3) ρ5 0 (by simp [ρ5, setR_other, o2v])
  have z3 := zeroReg_spec (w := []) (3 : Fin 12) (2 * n + 3) (setR ρ5 2 0) 0
    (by simp [ρ5, setR_same, setR_other]; omega)
  have z4 := zeroReg_spec (w := []) (4 : Fin 12) (5 * n + 5) (setR (setR ρ5 2 0) 3 0) 0
    (by simp [ρ5, setR_same, setR_other]; omega)
  refine ⟨_, ?_, runs_rw (h1.seq (h2.seq (h3.seq (h4.seq (hLoop.seq (z2.seq (z3.seq z4))))))) ?_ ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [ρ5, setR_same, setR_other, o0v, o1v, o2v, o3v, o4v, o5v, o6v, o7v, o8v, o9v, o10v, o11v]
  · simp only [ρ3, ρ2, ρ1, setR, h00, Fin.reduceEq, ↓reduceIte]
    have hsq : (n + 1) * (96 * (3 * (n + 1) + n) + 96 * (1 + 2 * (n + 1)) +
        96 * (4 * (n + 1) + (n + 1)) + 50) ≤ 1400 * (n + 1) ^ 2 := by
      calc (n + 1) * (96 * (3 * (n + 1) + n) + 96 * (1 + 2 * (n + 1)) +
              96 * (4 * (n + 1) + (n + 1)) + 50)
          ≤ (n + 1) * (1400 * (n + 1)) := Nat.mul_le_mul_left _ (by omega)
        _ = 1400 * (n + 1) ^ 2 := by rw [Nat.pow_two, Nat.mul_left_comm]
    omega
  · simp [oddCCopyG_eq_stride2CCX]

private theorem emitCoreAndRev_spec (n : Nat) (ρ0 : Regs 11) (h0 : CleanRegs n ρ0) :
    ∃ ρF, CleanRegs n ρF ∧
      Runs [] emitCoreAndRev ρ0 0 ρF 0 (1800 * (n + 1) ^ 2 + 1600 * (n + 1) + 600)
        (encodeQuantumGates (compile (n + (4 * n + 5))
          (andChainAux (2 * (n + 1)) (3 * (n + 1)) (n + 1)).reverse)) := by
  rcases h0 with ⟨h00, h01, h02, h03, h04, h05, h06, h07, h08, h09, h010, h011⟩
  have h1 := setLin_spec (w := []) (0 : Fin 12) 1 8 (by decide) (by decide) (by decide) 1 0 ρ0 0 h01 h08
  set ρ1 := setR ρ0 1 (1 * ρ0 0 + 0)
  have h2 := setLin_spec (w := []) (0 : Fin 12) 4 8 (by decide) (by decide) (by decide) 4 3 ρ1 0
    (by simp [ρ1, setR_other, h04]) (by simp [ρ1, setR_other, h08])
  set ρ2 := setR ρ1 4 (4 * ρ1 0 + 3)
  have h3 := setLin_spec (w := []) (0 : Fin 12) 5 8 (by decide) (by decide) (by decide) 3 3 ρ2 0
    (by simp [ρ2, ρ1, setR_other, h05]) (by simp [ρ2, ρ1, setR_other, h08])
  set ρ3 := setR ρ2 5 (3 * ρ2 0 + 3)
  have h4 := setLin_spec (w := []) (0 : Fin 12) 6 8 (by decide) (by decide) (by decide) 4 4 ρ3 0
    (by simp [ρ3, ρ2, ρ1, setR_other, h06]) (by simp [ρ3, ρ2, ρ1, setR_other, h08])
  set ρ4 := setR ρ3 6 (4 * ρ3 0 + 4)
  have h4v : ρ4 0 = n ∧ ρ4 1 = n ∧ ρ4 2 = 0 ∧ ρ4 3 = 0 ∧ ρ4 4 = 4 * n + 3 ∧
      ρ4 5 = 3 * n + 3 ∧ ρ4 6 = 4 * n + 4 ∧ ρ4 7 = 0 ∧ ρ4 8 = 0 ∧ ρ4 9 = 0 ∧ ρ4 10 = 0 ∧ ρ4 11 = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [ρ4, ρ3, ρ2, ρ1, setR_same, setR_other, h00, h01, h02, h03, h04, h05, h06, h07, h08, h09, h010, h011] <;> omega
  rcases h4v with ⟨r0v, r1v, r2v, r3v, r4v, r5v, r6v, r7v, r8v, r9v, r10v, r11v⟩
  have hTailRev := emitAndChainTailRev_spec (m := n + (4 * n + 5)) (w := []) (1 : Fin 12) 4 5 6 8 9 10 11
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    n (2 * (n + 1)) (3 * (n + 1)) 0 (by omega) (by omega) (by omega) (by omega)
    ρ4 0 r1v (by omega) (by omega) (by omega) r8v r9v r10v r11v
  set ρ5 := setR (setR (setR (setR ρ4 4 (3 * (n + 1) + 0)) 5 (2 * (n + 1) + (0 + 1)))
    6 (3 * (n + 1) + (0 + 1))) 1 0
  have hDec5 := runs_dec (w := []) (5 : Fin 12) ρ5 0
  set ρ6 := setR ρ5 5 (ρ5 5 - 1)
  have h6v : ρ6 0 = n ∧ ρ6 1 = 0 ∧ ρ6 2 = 0 ∧ ρ6 3 = 0 ∧ ρ6 4 = 3 * n + 3 ∧
      ρ6 5 = 2 * n + 2 ∧ ρ6 6 = 3 * n + 4 ∧ ρ6 7 = 0 ∧ ρ6 8 = 0 ∧ ρ6 9 = 0 ∧ ρ6 10 = 0 ∧ ρ6 11 = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [ρ6, ρ5, setR_same, setR_other, r0v, r1v, r2v, r3v, r4v, r5v, r6v, r7v, r8v, r9v, r10v, r11v] <;> omega
  rcases h6v with ⟨s0v, s1v, s2v, s3v, s4v, s5v, s6v, s7v, s8v, s9v, s10v, s11v⟩
  have hne : (⟨2 * (n + 1), by omega⟩ : Fin (n + (4 * n + 5))) ≠ ⟨3 * (n + 1), by omega⟩ := by
    intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
  have hCX := emitQCNOT_spec (m := n + (4 * n + 5)) (w := []) (5 : Fin 12) 4 8 9 10 11
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ6 0 s8v s9v s10v s11v ⟨2 * (n + 1), by omega⟩ ⟨3 * (n + 1), by omega⟩ hne (by omega) (by omega)
  have z4 := zeroReg_spec (w := []) (4 : Fin 12) (3 * n + 3) ρ6 0 s4v
  have z5 := zeroReg_spec (w := []) (5 : Fin 12) (2 * n + 2) (setR ρ6 4 0) 0 (by simp [setR_other, s5v])
  have z6 := zeroReg_spec (w := []) (6 : Fin 12) (3 * n + 4) (setR (setR ρ6 4 0) 5 0) 0 (by simp [setR_other, s6v])
  have hAll := h1.seq (h2.seq (h3.seq (h4.seq (hTailRev.seq (hDec5.seq (hCX.seq (z4.seq (z5.seq z6))))))))
  refine ⟨_, ?_, runs_rw hAll ?_ ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [setR_same, setR_other, s0v, s1v, s2v, s3v, s4v, s5v, s6v, s7v, s8v, s9v, s10v, s11v]
  · simp only [ρ3, ρ2, ρ1, setR, h00, Fin.reduceEq, ↓reduceIte]
    have hsq : n * (96 * (3 * (n + 1) + 0 + n) + 96 * (2 * (n + 1) + (0 + 1) + n) +
        96 * (3 * (n + 1) + (0 + 1) + n) + 50) ≤ 1200 * (n + 1) ^ 2 := by
      calc n * (96 * (3 * (n + 1) + 0 + n) + 96 * (2 * (n + 1) + (0 + 1) + n) +
              96 * (3 * (n + 1) + (0 + 1) + n) + 50)
          ≤ (n + 1) * (1200 * (n + 1)) := Nat.mul_le_mul (by omega) (by omega)
        _ = 1200 * (n + 1) ^ 2 := by rw [Nat.pow_two, Nat.mul_left_comm]
    omega
  · simp only [List.nil_append, List.append_nil]
    rw [andChainAux_reverse_eq (2 * (n + 1)) (3 * (n + 1)) n, encodeQuantumGates_compile_append]
    congr 1
    have hcx := encodeQuantumGates_compile_cx (m := n + (4 * n + 5))
      (s := 2 * (n + 1)) (d := 3 * (n + 1)) (by omega) (by omega) (by omega) []
    simpa [compile, encodeQuantumGates] using hcx.symm

private theorem emitCoreEvenRev_spec (n : Nat) (ρ0 : Regs 11) (h0 : CleanRegs n ρ0) :
    ∃ ρF,
      Runs [] emitCoreEvenRev ρ0 0 ρF 0 (1000 * (n + 1) ^ 2 + 1000 * (n + 1) + 400)
        (encodeQuantumGates (compile (n + (4 * n + 5))
          (evenCopyG (n + 1) (2 * (n + 1))).reverse)) := by
  rcases h0 with ⟨h00, h01, h02, h03, h04, h05, h06, h07, h08, h09, h010, h011⟩
  have h1 := setLin_spec (w := []) (0 : Fin 12) 1 8 (by decide) (by decide) (by decide) 1 1 ρ0 0 h01 h08
  set ρ1 := setR ρ0 1 (1 * ρ0 0 + 1)
  have h2 := setLin_spec (w := []) (0 : Fin 12) 2 8 (by decide) (by decide) (by decide) 2 2 ρ1 0
    (by simp [ρ1, setR_other, h02]) (by simp [ρ1, setR_other, h08])
  set ρ2 := setR ρ1 2 (2 * ρ1 0 + 2)
  have h3 := setLin_spec (w := []) (0 : Fin 12) 3 8 (by decide) (by decide) (by decide) 3 3 ρ2 0
    (by simp [ρ2, ρ1, setR_other, h03]) (by simp [ρ2, ρ1, setR_other, h08])
  set ρ3 := setR ρ2 3 (3 * ρ2 0 + 3)
  have h3v : ρ3 0 = n ∧ ρ3 1 = n + 1 ∧ ρ3 2 = 2 * n + 2 ∧ ρ3 3 = 3 * n + 3 ∧ ρ3 4 = 0 ∧
      ρ3 5 = 0 ∧ ρ3 6 = 0 ∧ ρ3 7 = 0 ∧ ρ3 8 = 0 ∧ ρ3 9 = 0 ∧ ρ3 10 = 0 ∧ ρ3 11 = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [ρ3, ρ2, ρ1, setR_same, setR_other, h00, h01, h02, h03, h04, h05, h06, h07, h08, h09, h010, h011] <;> omega
  rcases h3v with ⟨v0v, v1v, v2v, v3v, v4v, v5v, v6v, v7v, v8v, v9v, v10v, v11v⟩
  have hLoop := emitStride2CXRev_spec (m := n + (4 * n + 5)) (w := []) (1 : Fin 12) 2 3 8 9 10 11
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (n + 1) 0 (2 * (n + 1)) (by omega) (by omega) (fun i hi => by omega)
    ρ3 0 v1v (by omega) (by omega) v8v v9v v10v v11v
  refine ⟨_, runs_rw (h1.seq (h2.seq (h3.seq hLoop))) ?_ ?_⟩
  · simp only [ρ2, ρ1, setR, h00, Fin.reduceEq, ↓reduceIte]
    have hsq : (n + 1) * (96 * (0 + 2 * (n + 1)) + 96 * (2 * (n + 1) + (n + 1)) + 40) ≤
        600 * (n + 1) ^ 2 := by
      calc (n + 1) * (96 * (0 + 2 * (n + 1)) + 96 * (2 * (n + 1) + (n + 1)) + 40)
          ≤ (n + 1) * (600 * (n + 1)) := Nat.mul_le_mul_left _ (by omega)
        _ = 600 * (n + 1) ^ 2 := by rw [Nat.pow_two, Nat.mul_left_comm]
    omega
  · simp [evenCopyG_reverse_eq]

/-- **PROVED.** `parseStepCoreFamily` is P-uniform (`PUniformQuantum`), proving end-to-end
    polynomial-time `RM.Stmt` emission of the 5-stage stride-2 Bennett core of `parsePairStepG`
    (`evenCopyG ++ andChainAux ++ oddCCopyG ++ andChainAux.reverse ++ evenCopyG.reverse`)
    through `Stage4PolySize.polyTime_of_rm`. -/
private theorem hbound_core (steps n : Nat)
    (h : steps ≤ 1200 * (n + 1) + 600 +
      (1000 * (n + 1) ^ 2 + 1000 * (n + 1) + 400 +
      (1800 * (n + 1) ^ 2 + 1600 * (n + 1) + 600 +
      (1800 * (n + 1) ^ 2 + 1600 * (n + 1) + 600 +
      (1800 * (n + 1) ^ 2 + 1600 * (n + 1) + 600 +
      (1000 * (n + 1) ^ 2 + 1000 * (n + 1) + 400)))))) :
    steps ≤ 7400 * (n + 1) ^ 2 + 8000 * (n + 1) + 3200 := by
  have heq : 1200 * (n + 1) + 600 +
      (1000 * (n + 1) ^ 2 + 1000 * (n + 1) + 400 +
      (1800 * (n + 1) ^ 2 + 1600 * (n + 1) + 600 +
      (1800 * (n + 1) ^ 2 + 1600 * (n + 1) + 600 +
      (1800 * (n + 1) ^ 2 + 1600 * (n + 1) + 600 +
      (1000 * (n + 1) ^ 2 + 1000 * (n + 1) + 400))))) =
      7400 * (n + 1) ^ 2 + 8000 * (n + 1) + 3200 := by
    generalize (n + 1) ^ 2 = sq
    generalize (n + 1) = m
    omega
  rw [heq] at h
  exact h

theorem parseStepCoreFamily_pUniform : PUniformQuantum parseStepCoreFamily := by
  unfold PUniformQuantum
  refine polyTime_of_rm emitParseStepCore
    (fun n => encodeQuantumCircuit (parseStepCoreFamily n))
    (fun n => 7400 * (n + 1) ^ 2 + 8000 * (n + 1) + 3200)
    (by
      refine ⟨19000, 2, fun n => ?_⟩
      have h1 : n + 1 ≤ (n + 1) ^ 2 := by
        rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
      have h2 : 1 ≤ (n + 1) ^ 2 := Nat.le_trans (Nat.succ_pos n) h1
      dsimp only; omega)
    (fun n => ?_)
  obtain ⟨ρ1, hc1, h1⟩ := emitCoreHdr_spec n
  obtain ⟨ρ2, hc2, h2⟩ := emitCoreEven_spec n ρ1 hc1
  obtain ⟨ρ3, hc3, h3⟩ := emitCoreAnd_spec n ρ2 hc2
  obtain ⟨ρ4, hc4, h4⟩ := emitCoreOdd_spec n ρ3 hc3
  obtain ⟨ρ5, hc5, h5⟩ := emitCoreAndRev_spec n ρ4 hc4
  obtain ⟨ρ6, h6⟩ := emitCoreEvenRev_spec n ρ5 hc5
  obtain ⟨steps, hsteps, hexec⟩ := h1.seq (h2.seq (h3.seq (h4.seq (h5.seq h6))))
  refine ⟨ρ6, 0, steps, hbound_core steps n hsteps, ?_⟩
  have hword :
      encodeHeader (4 * n + 5) (4 * n + 4) ++
      (encodeQuantumGates (compile (n + (4 * n + 5)) (evenCopyG (n + 1) (2 * (n + 1)))) ++
       (encodeQuantumGates (compile (n + (4 * n + 5)) (andChainAux (2 * (n + 1)) (3 * (n + 1)) (n + 1))) ++
        (encodeQuantumGates (compile (n + (4 * n + 5)) (oddCCopyG (3 * (n + 1) + n) (4 * (n + 1)) (n + 1))) ++
         (encodeQuantumGates (compile (n + (4 * n + 5)) (andChainAux (2 * (n + 1)) (3 * (n + 1)) (n + 1)).reverse) ++
          encodeQuantumGates (compile (n + (4 * n + 5)) (evenCopyG (n + 1) (2 * (n + 1))).reverse))))) =
      encodeQuantumCircuit (parseStepCoreFamily n) := by
    rw [← encodeQuantumGates_compile_append, ← encodeQuantumGates_compile_append,
      ← encodeQuantumGates_compile_append, ← encodeQuantumGates_compile_append]
    unfold encodeQuantumCircuit parseStepCoreFamily parseStepCoreAG
    simp [List.append_assoc]
  rw [← hword]
  exact hexec

end PvsBQP.Stage4.RMEmitParse
