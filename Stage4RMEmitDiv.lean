import Stage4RMEmitArith

/-!
# Stage 4 — Register-Machine Emitters for `selG` and `Stage4Div.divStepG`

Extends `Stage4RMEmitArith` with proved `RM.Stmt` emitters for conditional register
selection and a full restoring division step:
1. `emitSelG` & `emitSelG_spec`: proved `RM.Stmt` emitter for `Stage4ModAdd.selG z u t r cnt`
   (`ccopyG z u r cnt ++ [.x z] ++ ccopyG z t r cnt ++ [.x z]`) with an explicit polynomial
   RM step bound.
2. `divStepFamily` & `divStepFamily_pUniform : PUniformQuantum divStepFamily`: end-to-end
   `PUniformQuantum` proof via `Stage4PolySize.polyTime_of_rm` for the full 6-stage
   `Stage4Div.divStepG` circuit (`[AG.cx] ++ copyG ++ geqG ++ selG`) outputting the exact
   quotient bit `p + 3 * (w + 1) = 5 * n + 10`.

Zero `sorry`, zero `admit`, zero `native_decide`; axioms ⊆ `{propext, Classical.choice, Quot.sound}`.
-/

namespace PvsBQP.Stage4.RMEmitDiv

open PvsBQP
open PvsBQP.RM
open PvsBQP.Stage4
open PvsBQP.Stage4.Arith
open PvsBQP.Stage4.RMEmit
open PvsBQP.Stage4.RMEmitAG
open PvsBQP.Stage4.RMEmitAnd
open PvsBQP.Stage4.RMEmitArith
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
    have ih := zeroReg_spec (w := w) r v (setR ρ r (ρ r - 1)) pos (by simp [setR_same, hv])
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
    refine runs_rw (h1.seq h2) ?_ (by simp)
    rw [Nat.add_mul, Nat.one_mul]; omega

private def addIncs {k : Nat} (r : Fin (k + 1)) : Nat → Stmt k
  | 0 => .skip
  | d + 1 => .seq (.inc r) (addIncs r d)

private theorem addIncs_spec {k : Nat} {w : List OutSym} (r : Fin (k + 1)) :
    ∀ (d : Nat) (ρ : Regs k) (pos : Nat),
      Runs w (addIncs r d) ρ pos (setR ρ r (ρ r + d)) pos (2 * d + 1) []
  | 0, ρ, pos => by
    have hρ : setR ρ r (ρ r + 0) = ρ := by
      funext i; by_cases h : i = r
      · subst h; simp [setR_same]
      · rw [setR_other _ _ h]
    rw [hρ]
    exact ⟨0, by omega, Exec.skip ρ pos⟩
  | d + 1, ρ, pos => by
    have h := (runs_inc (w := w) r ρ pos).seq (addIncs_spec (w := w) r d (setR ρ r (ρ r + 1)) pos)
    have hρ : setR (setR ρ r (ρ r + 1)) r (setR ρ r (ρ r + 1) r + d) =
        setR ρ r (ρ r + (d + 1)) := by
      funext i; by_cases h : i = r
      · subst h; simp [setR_same]; omega
      · simp [setR_other _ _ h]
    rw [hρ] at h
    exact runs_rw h (by omega) rfl

private def setLin {k : Nat} (src dst tmp : Fin (k + 1)) (c d : Nat) : Stmt k :=
  .seq (addCopies src dst tmp c) (addIncs dst d)

private theorem setLin_spec {k : Nat} {w : List OutSym} (src dst tmp : Fin (k + 1))
    (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp) (c d : Nat)
    (ρ : Regs k) (pos : Nat) (hd0 : ρ dst = 0) (ht : ρ tmp = 0) :
    Runs w (setLin src dst tmp c d) ρ pos (setR ρ dst (c * ρ src + d)) pos
      (c * (15 * ρ src + 4) + 2 * d + 3) [] := by
  have h1 := addCopies_spec (w := w) src dst tmp hsd hst hdt c ρ pos ht
  have h2 := addIncs_spec (w := w) dst d (setR ρ dst (ρ dst + c * ρ src)) pos
  have h := h1.seq h2
  have hρ : setR (setR ρ dst (ρ dst + c * ρ src)) dst
      (setR ρ dst (ρ dst + c * ρ src) dst + d) =
      setR ρ dst (c * ρ src + d) := by
    funext i; by_cases h : i = dst
    · subst h; simp [setR_same, hd0]
    · simp [setR_other _ _ h]
  rw [hρ] at h
  exact runs_rw h (by omega) rfl

/-! ## 1. Conditional Register-Selector Emitter (`emitSelG`) -/

/-- `RM` emitter for `selG z u t r cnt := ccopyG z u r cnt ++ [.x z] ++ ccopyG z t r cnt ++ [.x z]`.
    Uses two counter copies `rCnt1 = cnt`, `rCnt2 = cnt` and two destination copies `rD1 = r`, `rD2 = r`. -/
def emitSelG {k : Nat} (rCnt1 rCnt2 rZ rU rT rD1 rD2 y q b t : Fin (k + 1)) : Stmt k :=
  .seq (emitCCopyG rCnt1 rZ rU rD1 y q b t)
  (.seq (emitQX rZ y q b t)
  (.seq (emitCCopyG rCnt2 rZ rT rD2 y q b t)
        (emitQX rZ y q b t)))

theorem emitSelG_spec {k m : Nat} {w : List OutSym}
    (rCnt1 rCnt2 rZ rU rT rD1 rD2 y q b t : Fin (k + 1))
    (h1Z : rCnt1 ≠ rZ) (h1U : rCnt1 ≠ rU) (h1D1 : rCnt1 ≠ rD1)
    (h1y : rCnt1 ≠ y) (h1q : rCnt1 ≠ q) (h1b : rCnt1 ≠ b) (h1t : rCnt1 ≠ t)
    (h2Z : rCnt2 ≠ rZ) (h2T : rCnt2 ≠ rT) (h2D2 : rCnt2 ≠ rD2)
    (h2y : rCnt2 ≠ y) (h2q : rCnt2 ≠ q) (h2b : rCnt2 ≠ b) (h2t : rCnt2 ≠ t)
    (h12 : rCnt1 ≠ rCnt2) (h1T : rCnt1 ≠ rT) (h1D2 : rCnt1 ≠ rD2)
    (hU2 : rU ≠ rCnt2) (hUT : rU ≠ rT) (hUD2 : rU ≠ rD2)
    (hD12 : rD1 ≠ rCnt2) (hD1T : rD1 ≠ rT) (hD1D2 : rD1 ≠ rD2)
    (hZU : rZ ≠ rU) (hZD1 : rZ ≠ rD1) (hZT : rZ ≠ rT) (hZD2 : rZ ≠ rD2)
    (hZy : rZ ≠ y) (_hZq : rZ ≠ q) (_hZb : rZ ≠ b) (hZt : rZ ≠ t)
    (hUD1 : rU ≠ rD1) (hUy : rU ≠ y) (hUq : rU ≠ q) (hUb : rU ≠ b) (hUt : rU ≠ t)
    (hTD2 : rT ≠ rD2) (hTy : rT ≠ y) (hTq : rT ≠ q) (hTb : rT ≠ b) (hTt : rT ≠ t)
    (hD1y : rD1 ≠ y) (hD1q : rD1 ≠ q) (hD1b : rD1 ≠ b) (hD1t : rD1 ≠ t)
    (hD2y : rD2 ≠ y) (hD2q : rD2 ≠ q) (hD2b : rD2 ≠ b) (hD2t : rD2 ≠ t)
    (hyq : y ≠ q) (hyb : y ≠ b) (hyt : y ≠ t) (hqb : q ≠ b)
    (cnt zv uv tv dv : Nat)
    (hzm : zv < m) (hum : uv + cnt ≤ m) (htm : tv + cnt ≤ m) (hdm : dv + cnt ≤ m)
    (hzD : zv < dv ∨ dv + cnt ≤ zv) (huD : uv ≠ dv) (htD : tv ≠ dv)
    (ρ : Regs k) (pos : Nat)
    (hC1 : ρ rCnt1 = cnt) (hC2 : ρ rCnt2 = cnt) (hZ : ρ rZ = zv)
    (hU : ρ rU = uv) (hT : ρ rT = tv) (hD1 : ρ rD1 = dv) (hD2 : ρ rD2 = dv)
    (hy : ρ y = 0) (hq : ρ q = 0) (hb : ρ b = 0) (ht : ρ t = 0) :
    Runs w (emitSelG rCnt1 rCnt2 rZ rU rT rD1 rD2 y q b t) ρ pos
      (setR (setR (setR (setR (setR (setR ρ rU (uv + cnt)) rD1 (dv + cnt)) rCnt1 0)
        rT (tv + cnt)) rD2 (dv + cnt)) rCnt2 0) pos
      (cnt * (192 * zv + 96 * (uv + cnt) + 96 * (tv + cnt) + 192 * (dv + cnt) + 74) +
        192 * zv + 50)
      (encodeQuantumGates (compile m (selG zv uv tv dv cnt))) := by
  have s1 := emitCCopyG_spec (m := m) (w := w) rCnt1 rZ rU rD1 y q b t
    h1Z h1U h1D1 h1y h1q h1b h1t hZU hZD1 hZy hZt
    hUD1 hUy hUq hUb hUt hD1y hD1q hD1b hD1t hyq hyb hyt hqb
    cnt zv uv dv hzm hum hdm hzD huD ρ pos hC1 hZ hU hD1 hy hq hb ht
  set ρ1 := setR (setR (setR ρ rU (uv + cnt)) rD1 (dv + cnt)) rCnt1 0
  have s2 := emitQX_spec (m := m) (w := w) rZ y q b t hZy hZt hyq hyb hyt hqb ρ1 pos
    (by simp [ρ1, setR_other, h1y.symm, hD1y.symm, hUy.symm, hy])
    (by simp [ρ1, setR_other, h1q.symm, hD1q.symm, hUq.symm, hq])
    (by simp [ρ1, setR_other, h1b.symm, hD1b.symm, hUb.symm, hb])
    (by simp [ρ1, setR_other, h1t.symm, hD1t.symm, hUt.symm, ht])
    ⟨zv, hzm⟩ (by simp [ρ1, setR_other, h1Z.symm, hZD1, hZU, hZ])
  have s3 := emitCCopyG_spec (m := m) (w := w) rCnt2 rZ rT rD2 y q b t
    h2Z h2T h2D2 h2y h2q h2b h2t hZT hZD2 hZy hZt
    hTD2 hTy hTq hTb hTt hD2y hD2q hD2b hD2t hyq hyb hyt hqb
    cnt zv tv dv hzm htm hdm hzD htD ρ1 pos
    (by simp [ρ1, setR_other, h12.symm, hD12.symm, hU2.symm, hC2])
    (by simp [ρ1, setR_other, h1Z.symm, hZD1, hZU, hZ])
    (by simp [ρ1, setR_other, h1T.symm, hD1T.symm, hUT.symm, hT])
    (by simp [ρ1, setR_other, h1D2.symm, hD1D2.symm, hUD2.symm, hD2])
    (by simp [ρ1, setR_other, h1y.symm, hD1y.symm, hUy.symm, hy])
    (by simp [ρ1, setR_other, h1q.symm, hD1q.symm, hUq.symm, hq])
    (by simp [ρ1, setR_other, h1b.symm, hD1b.symm, hUb.symm, hb])
    (by simp [ρ1, setR_other, h1t.symm, hD1t.symm, hUt.symm, ht])
  set ρ2 := setR (setR (setR ρ1 rT (tv + cnt)) rD2 (dv + cnt)) rCnt2 0
  have s4 := emitQX_spec (m := m) (w := w) rZ y q b t hZy hZt hyq hyb hyt hqb ρ2 pos
    (by simp [ρ2, ρ1, setR_other, h2y.symm, hD2y.symm, hTy.symm, h1y.symm, hD1y.symm, hUy.symm, hy])
    (by simp [ρ2, ρ1, setR_other, h2q.symm, hD2q.symm, hTq.symm, h1q.symm, hD1q.symm, hUq.symm, hq])
    (by simp [ρ2, ρ1, setR_other, h2b.symm, hD2b.symm, hTb.symm, h1b.symm, hD1b.symm, hUb.symm, hb])
    (by simp [ρ2, ρ1, setR_other, h2t.symm, hD2t.symm, hTt.symm, h1t.symm, hD1t.symm, hUt.symm, ht])
    ⟨zv, hzm⟩ (by simp [ρ2, ρ1, setR_other, h2Z.symm, hZD2, hZT, h1Z.symm, hZD1, hZU, hZ])
  have hall := s1.seq (s2.seq (s3.seq s4))
  refine runs_rw hall ?_ ?_
  · have hmul : cnt * (96 * zv + 96 * (uv + cnt) + 96 * (dv + cnt) + 36) +
        cnt * (96 * zv + 96 * (tv + cnt) + 96 * (dv + cnt) + 36) ≤
        cnt * (192 * zv + 96 * (uv + cnt) + 96 * (tv + cnt) + 192 * (dv + cnt) + 74) := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left cnt (by omega)
    dsimp only; omega
  · unfold selG
    simp only [encodeQuantumGates_compile_append]
    rw [encodeQuantumGates_compile_x hzm]
    simp [compile, encodeQuantumGates, List.append_assoc]

/-! ## 2. End-to-End `PUniformQuantum` for `Stage4Div.divStepG` -/

/-- The full 6-stage `Stage4Div.divStepG` restoring-division step family on width `w = n + 1`:
    `Xbit = 0`, `Rb = 1` (width `n + 1`), `Db = n + 2` (width `n + 2`), `p = 2 * n + 4`,
    total qubits `7 * n + 15 = n + (6 * n + 15)`, outputting the quotient bit `5 * n + 10`. -/
def divStepFamily : QuantumFamily := fun n =>
  { ancillas := 6 * n + 15
    gates := compile (n + (6 * n + 15)) (divStepG 0 1 (n + 2) (n + 1) (2 * n + 4))
    output := ⟨5 * n + 10, by omega⟩ }

private abbrev CleanRegs12 (n : Nat) (ρ : Regs 12) : Prop :=
  ρ 0 = n ∧ ρ 1 = 0 ∧ ρ 2 = 0 ∧ ρ 3 = 0 ∧ ρ 4 = 0 ∧ ρ 5 = 0 ∧
  ρ 6 = 0 ∧ ρ 7 = 0 ∧ ρ 8 = 0 ∧ ρ 9 = 0 ∧ ρ 10 = 0 ∧ ρ 11 = 0 ∧ ρ 12 = 0

private def emitDivHdr : Stmt 12 :=
  .seq (setLin 0 1 8 6 15)
  (.seq (setLin 0 2 8 5 10)
  (.seq (emitQHeader 1 2 8 9 10 11)
  (.seq (zeroReg 1) (zeroReg 2))))

private theorem emitDivHdr_spec (n : Nat) :
    ∃ ρF, CleanRegs12 n ρF ∧
      Runs [] emitDivHdr (regs0 12 n) 0 ρF 0 (3000 * (n + 1) + 600)
        (encodeHeader (6 * n + 15) (5 * n + 10)) := by
  set ρ0 := regs0 12 n
  have h00 : ρ0 0 = n := by simp [ρ0, regs0]
  have h01 : ρ0 1 = 0 := by simp [ρ0, regs0]
  have h02 : ρ0 2 = 0 := by simp [ρ0, regs0]
  have h03 : ρ0 3 = 0 := by simp [ρ0, regs0]
  have h04 : ρ0 4 = 0 := by simp [ρ0, regs0]
  have h05 : ρ0 5 = 0 := by simp [ρ0, regs0]
  have h06 : ρ0 6 = 0 := by simp [ρ0, regs0]
  have h07 : ρ0 7 = 0 := by simp [ρ0, regs0]
  have h08 : ρ0 8 = 0 := by simp [ρ0, regs0]
  have h09 : ρ0 9 = 0 := by simp [ρ0, regs0]
  have h010 : ρ0 10 = 0 := by simp [ρ0, regs0]
  have h011 : ρ0 11 = 0 := by simp [ρ0, regs0]
  have h012 : ρ0 12 = 0 := by simp [ρ0, regs0]
  have s1 := setLin_spec (w := []) (0 : Fin 13) 1 8 (by decide) (by decide) (by decide) 6 15 ρ0 0 h01 h08
  set ρ1 := setR ρ0 1 (6 * ρ0 0 + 15)
  have s2 := setLin_spec (w := []) (0 : Fin 13) 2 8 (by decide) (by decide) (by decide) 5 10 ρ1 0
    (by simp [ρ1, setR_other, h02]) (by simp [ρ1, setR_other, h08])
  set ρ2 := setR ρ1 2 (5 * ρ1 0 + 10)
  have s3 := emitQHeader_spec (w := []) (1 : Fin 13) 2 8 9 10 11
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ2 0 (by simp [ρ2, ρ1, setR_other, h08]) (by simp [ρ2, ρ1, setR_other, h09])
    (by simp [ρ2, ρ1, setR_other, h010]) (by simp [ρ2, ρ1, setR_other, h011])
  have hρ2_1 : ρ2 1 = 6 * n + 15 := by simp [ρ2, ρ1, setR_same, setR_other, h00]
  have hρ2_2 : ρ2 2 = 5 * n + 10 := by simp [ρ2, ρ1, setR_same, setR_other, h00]
  rw [hρ2_1, hρ2_2] at s3
  have s4 := zeroReg_spec (w := []) (1 : Fin 13) (6 * n + 15) ρ2 0 hρ2_1
  have s5 := zeroReg_spec (w := []) (2 : Fin 13) (5 * n + 10) (setR ρ2 1 0) 0
    (by simp [setR_other, hρ2_2])
  have hall := s1.seq (s2.seq (s3.seq (s4.seq s5)))
  refine ⟨setR (setR ρ2 1 0) 2 0, ?_, runs_rw hall ?_ (by simp)⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [ρ2, ρ1, setR_same, setR_other, h00, h03, h04, h05, h06, h07, h08, h09, h010, h011, h012]
  · simp only [ρ1, setR, h00, Fin.reduceEq, ↓reduceIte]; omega

private def emitDivPre : Stmt 12 :=
  .seq (setLin 0 3 8 2 4)
  (.seq (emitQCNOT 2 3 8 9 10 11)
  (.seq (setLin 0 1 8 1 1)
  (.seq (.inc 2)
  (.seq (.inc 3)
  (.seq (emitCopyG 1 2 3 8 9 10 11)
  (.seq (zeroReg 2) (zeroReg 3)))))))

private theorem emitDivPre_spec (n : Nat) (ρ0 : Regs 12) (hc : CleanRegs12 n ρ0) :
    ∃ ρF, CleanRegs12 n ρF ∧
      Runs [] emitDivPre ρ0 0 ρF 0 (1500 * (n + 1) ^ 2 + 1200 * (n + 1) + 400)
        (encodeQuantumGates (compile (n + (6 * n + 15)) ([AG.cx 0 (2 * n + 4)] ++ copyG 1 (2 * n + 5) (n + 1)))) := by
  rcases hc with ⟨h00, h01, h02, h03, h04, h05, h06, h07, h08, h09, h010, h011, h012⟩
  have s1 := setLin_spec (w := []) (0 : Fin 13) 3 8 (by decide) (by decide) (by decide) 2 4 ρ0 0 h03 h08
  set ρ1 := setR ρ0 3 (2 * ρ0 0 + 4)
  have hlt0 : 0 < n + (6 * n + 15) := by omega
  have hltp : 2 * n + 4 < n + (6 * n + 15) := by omega
  have hne : (⟨0, hlt0⟩ : Fin (n + (6 * n + 15))) ≠ ⟨2 * n + 4, hltp⟩ := fun e => by
    have hval : 0 = 2 * n + 4 := congrArg Fin.val e; omega
  have s2 := emitQCNOT_spec (m := n + (6 * n + 15)) (w := []) (2 : Fin 13) 3 8 9 10 11
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ1 0 (by simp [ρ1, setR_other, h08]) (by simp [ρ1, setR_other, h09])
    (by simp [ρ1, setR_other, h010]) (by simp [ρ1, setR_other, h011])
    ⟨0, hlt0⟩ ⟨2 * n + 4, hltp⟩ hne
    (by simp [ρ1, setR_other, h02]) (by simp [ρ1, setR_same, h00])
  have s3 := setLin_spec (w := []) (0 : Fin 13) 1 8 (by decide) (by decide) (by decide) 1 1 ρ1 0
    (by simp [ρ1, setR_other, h01]) (by simp [ρ1, setR_other, h08])
  set ρ3 := setR ρ1 1 (1 * ρ1 0 + 1)
  have s4 := runs_inc (w := []) (2 : Fin 13) ρ3 0
  set ρ4 := setR ρ3 2 (ρ3 2 + 1)
  have s5 := runs_inc (w := []) (3 : Fin 13) ρ4 0
  set ρ5 := setR ρ4 3 (ρ4 3 + 1)
  have s6 := emitCopyG_spec (m := n + (6 * n + 15)) (w := []) (1 : Fin 13) 2 3 8 9 10 11
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (n + 1) 1 (2 * n + 5) (by omega) (by omega) (by omega) ρ5 0
    (by simp [ρ5, ρ4, ρ3, ρ1, setR_same, setR_other, h00])
    (by simp [ρ5, ρ4, ρ3, ρ1, setR_same, setR_other, h02])
    (by simp [ρ5, ρ4, ρ3, ρ1, setR_same, setR_other, h00])
    (by simp [ρ5, ρ4, ρ3, ρ1, setR_other, h08])
    (by simp [ρ5, ρ4, ρ3, ρ1, setR_other, h09])
    (by simp [ρ5, ρ4, ρ3, ρ1, setR_other, h010])
    (by simp [ρ5, ρ4, ρ3, ρ1, setR_other, h011])
  set ρ6 := setR (setR (setR ρ5 2 (1 + (n + 1))) 3 (2 * n + 5 + (n + 1))) 1 0
  have s7 := zeroReg_spec (w := []) (2 : Fin 13) (n + 2) ρ6 0 (by simp [ρ6, setR_same, setR_other]; omega)
  have s8 := zeroReg_spec (w := []) (3 : Fin 13) (3 * n + 6) (setR ρ6 2 0) 0
    (by simp [ρ6, setR_same, setR_other]; omega)
  have hall := s1.seq (s2.seq (s3.seq (s4.seq (s5.seq (s6.seq (s7.seq s8))))))
  refine ⟨setR (setR ρ6 2 0) 3 0, ?_, runs_rw hall ?_ ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [ρ6, ρ5, ρ4, ρ3, ρ1, setR_same, setR_other, h00, h04, h05, h06, h07, h08, h09, h010, h011, h012]
  · simp only [ρ1, setR, h00, Fin.reduceEq, ↓reduceIte]
    have hsq : (n + 1) * (96 * (1 + (n + 1)) + 96 * (2 * n + 5 + (n + 1)) + 27) ≤
        900 * (n + 1) ^ 2 := by
      calc (n + 1) * (96 * (1 + (n + 1)) + 96 * (2 * n + 5 + (n + 1)) + 27)
          ≤ (n + 1) * (900 * (n + 1)) := Nat.mul_le_mul_left (n + 1) (by omega)
        _ = 900 * (n + 1) ^ 2 := by rw [Nat.pow_two, Nat.mul_left_comm]
    omega
  · rw [encodeQuantumGates_compile_append, encodeQuantumGates_compile_cx hlt0 hltp (by omega)]
    simp [compile, encodeQuantumGates]

private def emitDivGeqCopy : Stmt 12 :=
  .seq (setLin 0 1 8 1 2)
  (.seq (setLin 0 2 8 1 2)
  (.seq (setLin 0 3 8 3 6)
  (.seq (emitCopyG 1 2 3 8 9 10 11)
  (.seq (zeroReg 2) (zeroReg 3)))))

private theorem emitDivGeqCopy_spec (n : Nat) (ρ0 : Regs 12) (hc : CleanRegs12 n ρ0) :
    ∃ ρF, CleanRegs12 n ρF ∧
      Runs [] emitDivGeqCopy ρ0 0 ρF 0 (3000 * (n + 1) ^ 2 + 1200 * (n + 1) + 400)
        (encodeQuantumGates (compile (n + (6 * n + 15)) (copyG (n + 2) (3 * n + 6) (n + 2)))) := by
  rcases hc with ⟨h00, h01, h02, h03, h04, h05, h06, h07, h08, h09, h010, h011, h012⟩
  have s1 := setLin_spec (w := []) (0 : Fin 13) 1 8 (by decide) (by decide) (by decide) 1 2 ρ0 0 h01 h08
  set ρ1 := setR ρ0 1 (1 * ρ0 0 + 2)
  have s2 := setLin_spec (w := []) (0 : Fin 13) 2 8 (by decide) (by decide) (by decide) 1 2 ρ1 0
    (by simp [ρ1, setR_other, h02]) (by simp [ρ1, setR_other, h08])
  set ρ2 := setR ρ1 2 (1 * ρ1 0 + 2)
  have s3 := setLin_spec (w := []) (0 : Fin 13) 3 8 (by decide) (by decide) (by decide) 3 6 ρ2 0
    (by simp [ρ2, ρ1, setR_other, h03]) (by simp [ρ2, ρ1, setR_other, h08])
  set ρ3 := setR ρ2 3 (3 * ρ2 0 + 6)
  have s4 := emitCopyG_spec (m := n + (6 * n + 15)) (w := []) (1 : Fin 13) 2 3 8 9 10 11
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (n + 2) (n + 2) (3 * n + 6) (by omega) (by omega) (by omega) ρ3 0
    (by simp [ρ3, ρ2, ρ1, setR_same, setR_other, h00])
    (by simp [ρ3, ρ2, ρ1, setR_same, setR_other, h00])
    (by simp [ρ3, ρ2, ρ1, setR_same, setR_other, h00])
    (by simp [ρ3, ρ2, ρ1, setR_other, h08])
    (by simp [ρ3, ρ2, ρ1, setR_other, h09])
    (by simp [ρ3, ρ2, ρ1, setR_other, h010])
    (by simp [ρ3, ρ2, ρ1, setR_other, h011])
  set ρ4 := setR (setR (setR ρ3 2 (n + 2 + (n + 2))) 3 (3 * n + 6 + (n + 2))) 1 0
  have s5 := zeroReg_spec (w := []) (2 : Fin 13) (2 * n + 4) ρ4 0 (by simp [ρ4, setR_same, setR_other]; omega)
  have s6 := zeroReg_spec (w := []) (3 : Fin 13) (4 * n + 8) (setR ρ4 2 0) 0
    (by simp [ρ4, setR_same, setR_other]; omega)
  have hall := s1.seq (s2.seq (s3.seq (s4.seq (s5.seq s6))))
  refine ⟨setR (setR ρ4 2 0) 3 0, ?_, runs_rw hall ?_ (by simp)⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [ρ4, ρ3, ρ2, ρ1, setR_same, setR_other, h00, h04, h05, h06, h07, h08, h09, h010, h011, h012]
  · simp only [ρ2, ρ1, setR, h00, Fin.reduceEq, ↓reduceIte]
    have hsq : (n + 2) * (96 * (n + 2 + (n + 2)) + 96 * (3 * n + 6 + (n + 2)) + 27) ≤
        3000 * (n + 1) ^ 2 := by
      calc (n + 2) * (96 * (n + 2 + (n + 2)) + 96 * (3 * n + 6 + (n + 2)) + 27)
          ≤ (2 * (n + 1)) * (1500 * (n + 1)) := Nat.mul_le_mul (by omega) (by omega)
        _ = 3000 * (n + 1) ^ 2 := by rw [Nat.pow_two, Nat.mul_assoc, Nat.mul_left_comm (n + 1) 1500, ← Nat.mul_assoc]
    omega

private def emitDivGeqNotX : Stmt 12 :=
  .seq (setLin 0 1 8 1 2)
  (.seq (setLin 0 2 8 3 6)
  (.seq (emitNotG 1 2 8 9 10 11)
  (.seq (emitQX 2 8 9 10 11)
        (zeroReg 2))))

private theorem emitDivGeqNotX_spec (n : Nat) (ρ0 : Regs 12) (hc : CleanRegs12 n ρ0) :
    ∃ ρF, CleanRegs12 n ρF ∧
      Runs [] emitDivGeqNotX ρ0 0 ρF 0 (1600 * (n + 1) ^ 2 + 1200 * (n + 1) + 400)
        (encodeQuantumGates (compile (n + (6 * n + 15)) (notG (3 * n + 6) (n + 2))) ++
         encodeQuantumGates (compile (n + (6 * n + 15)) [AG.x (4 * n + 8)])) := by
  rcases hc with ⟨h00, h01, h02, h03, h04, h05, h06, h07, h08, h09, h010, h011, h012⟩
  have s1 := setLin_spec (w := []) (0 : Fin 13) 1 8 (by decide) (by decide) (by decide) 1 2 ρ0 0 h01 h08
  set ρ1 := setR ρ0 1 (1 * ρ0 0 + 2)
  have s2 := setLin_spec (w := []) (0 : Fin 13) 2 8 (by decide) (by decide) (by decide) 3 6 ρ1 0
    (by simp [ρ1, setR_other, h02]) (by simp [ρ1, setR_other, h08])
  set ρ2 := setR ρ1 2 (3 * ρ1 0 + 6)
  have s3 := emitNotG_spec (m := n + (6 * n + 15)) (w := []) (1 : Fin 13) 2 8 9 10 11
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (n + 2) (3 * n + 6) (by omega) ρ2 0
    (by simp [ρ2, ρ1, setR_same, setR_other, h00])
    (by simp [ρ2, ρ1, setR_same, setR_other, h00])
    (by simp [ρ2, ρ1, setR_other, h08])
    (by simp [ρ2, ρ1, setR_other, h09])
    (by simp [ρ2, ρ1, setR_other, h010])
    (by simp [ρ2, ρ1, setR_other, h011])
  set ρ3 := setR (setR ρ2 2 (3 * n + 6 + (n + 2))) 1 0
  have hxlt : 4 * n + 8 < n + (6 * n + 15) := by omega
  have s4 := emitQX_spec (m := n + (6 * n + 15)) (w := []) (2 : Fin 13) 8 9 10 11
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ρ3 0
    (by simp [ρ3, ρ2, ρ1, setR_other, h08])
    (by simp [ρ3, ρ2, ρ1, setR_other, h09])
    (by simp [ρ3, ρ2, ρ1, setR_other, h010])
    (by simp [ρ3, ρ2, ρ1, setR_other, h011])
    ⟨4 * n + 8, hxlt⟩
    (by simp [ρ3, setR_same, setR_other]; omega)
  have s5 := zeroReg_spec (w := []) (2 : Fin 13) (4 * n + 8) ρ3 0
    (by simp [ρ3, setR_same, setR_other]; omega)
  have hall := s1.seq (s2.seq (s3.seq (s4.seq s5)))
  refine ⟨setR ρ3 2 0, ?_, runs_rw hall ?_ ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [ρ3, ρ2, ρ1, setR_same, setR_other, h00, h03, h04, h05, h06, h07, h08, h09, h010, h011, h012]
  · simp only [ρ1, setR, h00, Fin.reduceEq, ↓reduceIte]
    have hsq : (n + 2) * (96 * (3 * n + 6 + (n + 2)) + 17) ≤ 1600 * (n + 1) ^ 2 := by
      calc (n + 2) * (96 * (3 * n + 6 + (n + 2)) + 17)
          ≤ (2 * (n + 1)) * (800 * (n + 1)) := Nat.mul_le_mul (by omega) (by omega)
        _ = 1600 * (n + 1) ^ 2 := by rw [Nat.pow_two, Nat.mul_assoc, Nat.mul_left_comm (n + 1) 800, ← Nat.mul_assoc]
    omega
  · rw [encodeQuantumGates_compile_x hxlt]
    simp [compile, encodeQuantumGates]

private def emitDivGeqAdd : Stmt 12 :=
  .seq (setLin 0 1 8 1 2)
  (.seq (setLin 0 2 8 2 4)
  (.seq (setLin 0 3 8 3 6)
  (.seq (setLin 0 4 8 4 8)
  (.seq (setLin 0 5 8 4 9)
  (.seq (setLin 0 6 8 5 11)
  (.seq (emitAddG 1 2 3 4 5 6 8 9 10 11)
  (.seq (zeroReg 2)
  (.seq (zeroReg 3)
  (.seq (zeroReg 4)
  (.seq (zeroReg 5) (zeroReg 6)))))))))))

private theorem emitDivGeqAdd_spec (n : Nat) (ρ0 : Regs 12) (hc : CleanRegs12 n ρ0) :
    ∃ ρF, CleanRegs12 n ρF ∧
      Runs [] emitDivGeqAdd ρ0 0 ρF 0 (40000 * (n + 1) ^ 2 + 3000 * (n + 1) + 600)
        (encodeQuantumGates (compile (n + (6 * n + 15))
          (addG (2 * n + 4) (3 * n + 6) (4 * n + 8) (5 * n + 11) (n + 2)))) := by
  rcases hc with ⟨h00, h01, h02, h03, h04, h05, h06, h07, h08, h09, h010, h011, h012⟩
  have s1 := setLin_spec (w := []) (0 : Fin 13) 1 8 (by decide) (by decide) (by decide) 1 2 ρ0 0 h01 h08
  set ρ1 := setR ρ0 1 (1 * ρ0 0 + 2)
  have s2 := setLin_spec (w := []) (0 : Fin 13) 2 8 (by decide) (by decide) (by decide) 2 4 ρ1 0
    (by simp [ρ1, setR_other, h02]) (by simp [ρ1, setR_other, h08])
  set ρ2 := setR ρ1 2 (2 * ρ1 0 + 4)
  have s3 := setLin_spec (w := []) (0 : Fin 13) 3 8 (by decide) (by decide) (by decide) 3 6 ρ2 0
    (by simp [ρ2, ρ1, setR_other, h03]) (by simp [ρ2, ρ1, setR_other, h08])
  set ρ3 := setR ρ2 3 (3 * ρ2 0 + 6)
  have s4 := setLin_spec (w := []) (0 : Fin 13) 4 8 (by decide) (by decide) (by decide) 4 8 ρ3 0
    (by simp [ρ3, ρ2, ρ1, setR_other, h04]) (by simp [ρ3, ρ2, ρ1, setR_other, h08])
  set ρ4 := setR ρ3 4 (4 * ρ3 0 + 8)
  have s5 := setLin_spec (w := []) (0 : Fin 13) 5 8 (by decide) (by decide) (by decide) 4 9 ρ4 0
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, h05]) (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, h08])
  set ρ5 := setR ρ4 5 (4 * ρ4 0 + 9)
  have s6 := setLin_spec (w := []) (0 : Fin 13) 6 8 (by decide) (by decide) (by decide) 5 11 ρ5 0
    (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h06]) (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h08])
  set ρ6 := setR ρ5 6 (5 * ρ5 0 + 11)
  have s7 := emitAddG_spec (m := n + (6 * n + 15)) (w := []) (1 : Fin 13) 2 3 4 5 6 8 9 10 11
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (n + 2) (2 * n + 4) (3 * n + 6) (4 * n + 8) (5 * n + 11)
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    ρ6 0
    (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_same, setR_other, h00])
    (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_same, setR_other, h00])
    (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_same, setR_other, h00])
    (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_same, setR_other, h00])
    (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_same, setR_other, h00])
    (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_same, setR_other, h00])
    (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h08])
    (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h09])
    (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h010])
    (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h011])
  set ρ7 := setR (setR (setR (setR (setR (setR ρ6 2 (2 * n + 4 + (n + 2))) 3 (3 * n + 6 + (n + 2)))
    4 (4 * n + 8 + (n + 2))) 5 (4 * n + 8 + 1 + (n + 2))) 6 (5 * n + 11 + (n + 2))) 1 0
  have s8 := zeroReg_spec (w := []) (2 : Fin 13) (3 * n + 6) ρ7 0 (by simp [ρ7, setR_same, setR_other]; omega)
  have s9 := zeroReg_spec (w := []) (3 : Fin 13) (4 * n + 8) (setR ρ7 2 0) 0
    (by simp [ρ7, setR_same, setR_other]; omega)
  have s10 := zeroReg_spec (w := []) (4 : Fin 13) (5 * n + 10) (setR (setR ρ7 2 0) 3 0) 0
    (by simp [ρ7, setR_same, setR_other]; omega)
  have s11 := zeroReg_spec (w := []) (5 : Fin 13) (5 * n + 11) (setR (setR (setR ρ7 2 0) 3 0) 4 0) 0
    (by simp [ρ7, setR_same, setR_other]; omega)
  have s12 := zeroReg_spec (w := []) (6 : Fin 13) (6 * n + 13)
    (setR (setR (setR (setR ρ7 2 0) 3 0) 4 0) 5 0) 0
    (by simp [ρ7, setR_same, setR_other]; omega)
  have hall := s1.seq (s2.seq (s3.seq (s4.seq (s5.seq (s6.seq
    (s7.seq (s8.seq (s9.seq (s10.seq (s11.seq s12))))))))))
  refine ⟨setR (setR (setR (setR (setR ρ7 2 0) 3 0) 4 0) 5 0) 6 0, ?_, runs_rw hall ?_ (by simp)⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_same, setR_other, h00, h07, h08, h09, h010, h011, h012]
  · simp only [ρ5, ρ4, ρ3, ρ2, ρ1, setR, h00, Fin.reduceEq, ↓reduceIte]
    have hsq : (n + 2) * (384 * (2 * n + 4 + (n + 2)) + 384 * (3 * n + 6 + (n + 2)) +
        600 * (4 * n + 8 + 1 + (n + 2)) + 288 * (5 * n + 11 + (n + 2)) + 320) ≤
        40000 * (n + 1) ^ 2 := by
      calc (n + 2) * (384 * (2 * n + 4 + (n + 2)) + 384 * (3 * n + 6 + (n + 2)) +
            600 * (4 * n + 8 + 1 + (n + 2)) + 288 * (5 * n + 11 + (n + 2)) + 320)
          ≤ (2 * (n + 1)) * (20000 * (n + 1)) := Nat.mul_le_mul (by omega) (by omega)
        _ = 40000 * (n + 1) ^ 2 := by rw [Nat.pow_two, Nat.mul_assoc, Nat.mul_left_comm (n + 1) 20000, ← Nat.mul_assoc]
    omega

private def emitDivSel : Stmt 12 :=
  .seq (setLin 0 1 8 1 2)
  (.seq (setLin 0 2 8 1 2)
  (.seq (setLin 0 3 8 5 10)
  (.seq (setLin 0 4 8 5 11)
  (.seq (setLin 0 5 8 2 4)
  (.seq (setLin 0 6 8 6 13)
  (.seq (setLin 0 7 8 6 13)
        (emitSelG 1 2 3 4 5 6 7 8 9 10 11)))))))

private theorem emitDivSel_spec (n : Nat) (ρ0 : Regs 12) (hc : CleanRegs12 n ρ0) :
    ∃ ρF,
      Runs [] emitDivSel ρ0 0 ρF 0 (16000 * (n + 1) ^ 2 + 2400 * (n + 1) + 400)
        (encodeQuantumGates (compile (n + (6 * n + 15))
          (selG (5 * n + 10) (5 * n + 11) (2 * n + 4) (6 * n + 13) (n + 2)))) := by
  rcases hc with ⟨h00, h01, h02, h03, h04, h05, h06, h07, h08, h09, h010, h011, h012⟩
  have s1 := setLin_spec (w := []) (0 : Fin 13) 1 8 (by decide) (by decide) (by decide) 1 2 ρ0 0 h01 h08
  set ρ1 := setR ρ0 1 (1 * ρ0 0 + 2)
  have s2 := setLin_spec (w := []) (0 : Fin 13) 2 8 (by decide) (by decide) (by decide) 1 2 ρ1 0
    (by simp [ρ1, setR_other, h02]) (by simp [ρ1, setR_other, h08])
  set ρ2 := setR ρ1 2 (1 * ρ1 0 + 2)
  have s3 := setLin_spec (w := []) (0 : Fin 13) 3 8 (by decide) (by decide) (by decide) 5 10 ρ2 0
    (by simp [ρ2, ρ1, setR_other, h03]) (by simp [ρ2, ρ1, setR_other, h08])
  set ρ3 := setR ρ2 3 (5 * ρ2 0 + 10)
  have s4 := setLin_spec (w := []) (0 : Fin 13) 4 8 (by decide) (by decide) (by decide) 5 11 ρ3 0
    (by simp [ρ3, ρ2, ρ1, setR_other, h04]) (by simp [ρ3, ρ2, ρ1, setR_other, h08])
  set ρ4 := setR ρ3 4 (5 * ρ3 0 + 11)
  have s5 := setLin_spec (w := []) (0 : Fin 13) 5 8 (by decide) (by decide) (by decide) 2 4 ρ4 0
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, h05]) (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, h08])
  set ρ5 := setR ρ4 5 (2 * ρ4 0 + 4)
  have s6 := setLin_spec (w := []) (0 : Fin 13) 6 8 (by decide) (by decide) (by decide) 6 13 ρ5 0
    (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h06]) (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h08])
  set ρ6 := setR ρ5 6 (6 * ρ5 0 + 13)
  have s7 := setLin_spec (w := []) (0 : Fin 13) 7 8 (by decide) (by decide) (by decide) 6 13 ρ6 0
    (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h07]) (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h08])
  set ρ7 := setR ρ6 7 (6 * ρ6 0 + 13)
  have s8 := emitSelG_spec (m := n + (6 * n + 15)) (w := []) (1 : Fin 13) 2 3 4 5 6 7 8 9 10 11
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
    (n + 2) (5 * n + 10) (5 * n + 11) (2 * n + 4) (6 * n + 13)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ρ7 0
    (by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_same, setR_other, h00])
    (by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_same, setR_other, h00])
    (by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_same, setR_other, h00])
    (by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_same, setR_other, h00])
    (by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_same, setR_other, h00])
    (by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_same, setR_other, h00])
    (by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_same, setR_other, h00])
    (by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h08])
    (by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h09])
    (by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h010])
    (by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h011])
  have hall := s1.seq (s2.seq (s3.seq (s4.seq (s5.seq (s6.seq (s7.seq s8))))))
  refine ⟨_, runs_rw hall ?_ (by simp)⟩
  simp only [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, h00, Fin.reduceEq, ↓reduceIte]
  have hsq : (n + 2) * (192 * (5 * n + 10) + 96 * (5 * n + 11 + (n + 2)) +
      96 * (2 * n + 4 + (n + 2)) + 192 * (6 * n + 13 + (n + 2)) + 74) ≤
      16000 * (n + 1) ^ 2 := by
    calc (n + 2) * (192 * (5 * n + 10) + 96 * (5 * n + 11 + (n + 2)) +
          96 * (2 * n + 4 + (n + 2)) + 192 * (6 * n + 13 + (n + 2)) + 74)
        ≤ (2 * (n + 1)) * (8000 * (n + 1)) := Nat.mul_le_mul (by omega) (by omega)
      _ = 16000 * (n + 1) ^ 2 := by rw [Nat.pow_two, Nat.mul_assoc, Nat.mul_left_comm (n + 1) 8000, ← Nat.mul_assoc]
  omega

/-- Register-machine program emitting `encodeQuantumCircuit (divStepFamily n)`. -/
def emitDivStepFamily : Stmt 12 :=
  .seq emitDivHdr
  (.seq emitDivPre
  (.seq emitDivGeqCopy
  (.seq emitDivGeqNotX
  (.seq emitDivGeqAdd emitDivSel))))

private theorem hbound_divStep (steps n : Nat)
    (h : steps ≤ 3000 * (n + 1) + 600 +
      (1500 * (n + 1) ^ 2 + 1200 * (n + 1) + 400 +
      (3000 * (n + 1) ^ 2 + 1200 * (n + 1) + 400 +
      (1600 * (n + 1) ^ 2 + 1200 * (n + 1) + 400 +
      (40000 * (n + 1) ^ 2 + 3000 * (n + 1) + 600 +
      (16000 * (n + 1) ^ 2 + 2400 * (n + 1) + 400)))))) :
    steps ≤ 62100 * (n + 1) ^ 2 + 12000 * (n + 1) + 2800 := by
  have heq : 3000 * (n + 1) + 600 +
      (1500 * (n + 1) ^ 2 + 1200 * (n + 1) + 400 +
      (3000 * (n + 1) ^ 2 + 1200 * (n + 1) + 400 +
      (1600 * (n + 1) ^ 2 + 1200 * (n + 1) + 400 +
      (40000 * (n + 1) ^ 2 + 3000 * (n + 1) + 600 +
      (16000 * (n + 1) ^ 2 + 2400 * (n + 1) + 400))))) =
      62100 * (n + 1) ^ 2 + 12000 * (n + 1) + 2800 := by
    generalize (n + 1) ^ 2 = sq
    generalize (n + 1) = m
    omega
  rw [heq] at h
  exact h

/-- **PROVED.** `divStepFamily` (the full `Stage4Div.divStepG` restoring-division step family)
    is `PUniformQuantum`, proved end-to-end through `Stage4PolySize.polyTime_of_rm`. -/
theorem divStepFamily_pUniform : PUniformQuantum divStepFamily := by
  unfold PUniformQuantum
  refine polyTime_of_rm emitDivStepFamily
    (fun n => encodeQuantumCircuit (divStepFamily n))
    (fun n => 62100 * (n + 1) ^ 2 + 12000 * (n + 1) + 2800)
    (by
      refine ⟨80000, 2, fun n => ?_⟩
      have h1 : n + 1 ≤ (n + 1) ^ 2 := by
        rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
      have h2 : 1 ≤ (n + 1) ^ 2 := Nat.le_trans (Nat.succ_pos n) h1
      dsimp only; omega)
    (fun n => ?_)
  obtain ⟨ρ1, hc1, h1⟩ := emitDivHdr_spec n
  obtain ⟨ρ2, hc2, h2⟩ := emitDivPre_spec n ρ1 hc1
  obtain ⟨ρ3, hc3, h3⟩ := emitDivGeqCopy_spec n ρ2 hc2
  obtain ⟨ρ4, hc4, h4⟩ := emitDivGeqNotX_spec n ρ3 hc3
  obtain ⟨ρ5, hc5, h5⟩ := emitDivGeqAdd_spec n ρ4 hc4
  obtain ⟨ρ6, h6⟩ := emitDivSel_spec n ρ5 hc5
  obtain ⟨steps, hsteps, hexec⟩ := h1.seq (h2.seq (h3.seq (h4.seq (h5.seq h6))))
  refine ⟨ρ6, 0, steps, hbound_divStep steps n hsteps, ?_⟩
  have hword :
      encodeHeader (6 * n + 15) (5 * n + 10) ++
      (encodeQuantumGates (compile (n + (6 * n + 15))
          ([AG.cx 0 (2 * n + 4)] ++ copyG 1 (2 * n + 5) (n + 1))) ++
       (encodeQuantumGates (compile (n + (6 * n + 15)) (copyG (n + 2) (3 * n + 6) (n + 2))) ++
        ((encodeQuantumGates (compile (n + (6 * n + 15)) (notG (3 * n + 6) (n + 2))) ++
          encodeQuantumGates (compile (n + (6 * n + 15)) [AG.x (4 * n + 8)])) ++
         (encodeQuantumGates (compile (n + (6 * n + 15))
            (addG (2 * n + 4) (3 * n + 6) (4 * n + 8) (5 * n + 11) (n + 2))) ++
          encodeQuantumGates (compile (n + (6 * n + 15))
            (selG (5 * n + 10) (5 * n + 11) (2 * n + 4) (6 * n + 13) (n + 2))))))) =
      encodeQuantumCircuit (divStepFamily n) := by
    rw [← encodeQuantumGates_compile_append, ← encodeQuantumGates_compile_append,
      ← encodeQuantumGates_compile_append, ← encodeQuantumGates_compile_append,
      ← encodeQuantumGates_compile_append]
    unfold encodeQuantumCircuit divStepFamily divStepG geqG
    simp [show 2 * n + 4 + 1 = 2 * n + 5 by omega,
          show 2 * n + 4 + (n + 1 + 1) = 3 * n + 6 by omega,
          show 3 * n + 6 + (n + 1 + 1) = 4 * n + 8 by omega,
          show 3 * n + 6 + 2 * (n + 1 + 1) + 1 = 5 * n + 11 by omega,
          show 2 * n + 4 + 3 * (n + 1 + 1) = 5 * n + 10 by omega,
          show 2 * n + 4 + 4 * (n + 1 + 1) + 1 = 6 * n + 13 by omega,
          List.append_assoc]
  rw [← hword]
  exact hexec

end PvsBQP.Stage4.RMEmitDiv
