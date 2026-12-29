/-
  Stage4RMEmitDivFull.lean — Full-Loop `RM.Stmt` Emitter for `Stage4Div.divG`

  Proves `divFamily_pUniform : PUniformQuantum divFamily`, emitting the complete
  `m = n + 1`-step restoring-division circuit `Stage4Div.divG 0 (n + 1) (n + 1) (n + 1) (2 * n + 3)`
  (total qubits `5 * n ^ 2 + 20 * n + 17`, `anc(n) = 5 * n ^ 2 + 19 * n + 17`,
  `out(n) = 3 * n + 5`) inside a single `.whileNZ` loop over live registers
  `(r1 = m_rem, r2 = Rb, r3 = p)` in `O(n ^ 4)` register-machine steps.

  Zero `sorry`, zero `admit`, zero `native_decide`.
-/
import Stage4RMEmitDiv

namespace PvsBQP.Stage4.RMEmitDivFull

open PvsBQP
open PvsBQP.RM
open PvsBQP.Stage4
open PvsBQP.Stage4.Arith
open PvsBQP.Stage4.PolySize
open PvsBQP.Stage4.RMEmit
open PvsBQP.Stage4.RMEmitAG
open PvsBQP.Stage4.RMEmitArith
open PvsBQP.Stage4.RMEmitDiv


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

/-- Reassociate a left-nested `seq` into a right-nested `seq`. -/
private theorem runs_seq_reassoc {k : Nat} {w : List OutSym}
    {s1 s2 s3 : Stmt k} {ρ0 ρ3 : Regs k} {p0 p3 b : Nat} {o : List OutSym}
    (h : Runs w (.seq (.seq s1 s2) s3) ρ0 p0 ρ3 p3 b o) :
    Runs w (.seq s1 (.seq s2 s3)) ρ0 p0 ρ3 p3 b o := by
  obtain ⟨c, hc, he⟩ := h
  cases he with
  | seq he12 he3 =>
    cases he12 with
    | seq he1 he2 =>
      refine ⟨_, hc, ?_⟩
      simpa [Nat.add_assoc, List.append_assoc] using Exec.seq he1 (Exec.seq he2 he3)

/-- Reassociate a nested `seq` under a leading `seq`. -/
private theorem runs_seq_reassoc_right {k : Nat} {w : List OutSym}
    {s1 s2 s3 s4 : Stmt k} {ρ0 ρ4 : Regs k} {p0 p4 b : Nat} {o : List OutSym}
    (h : Runs w (.seq s1 (.seq (.seq s2 s3) s4)) ρ0 p0 ρ4 p4 b o) :
    Runs w (.seq s1 (.seq s2 (.seq s3 s4))) ρ0 p0 ρ4 p4 b o := by
  obtain ⟨c, hc, he⟩ := h
  cases he with
  | seq he1 he234 =>
    cases he234 with
    | seq he23 he4 =>
      cases he23 with
      | seq he2 he3 =>
        refine ⟨_, hc, ?_⟩
        simpa [Nat.add_assoc, List.append_assoc] using
          Exec.seq he1 (Exec.seq he2 (Exec.seq he3 he4))

/-! ## 1. Reusable Register-Arithmetic Macros (`zeroReg`, `addIncs`, `addCopies`, `addLin`, `addMulLoop`) -/

/-- Zero register `r` in `6 * ρ r + 2` steps. -/
def zeroReg {k : Nat} (r : Fin (k + 1)) : Stmt k := .whileNZ r (.dec r)

theorem zeroReg_spec {k : Nat} {w : List OutSym} (r : Fin (k + 1)) :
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

/-- Increment register `r` by constant `d` in `2 * d + 1` steps. -/
def addIncs {k : Nat} (r : Fin (k + 1)) : Nat → Stmt k
  | 0 => .skip
  | d + 1 => .seq (.inc r) (addIncs r d)

theorem addIncs_spec {k : Nat} {w : List OutSym} (r : Fin (k + 1)) :
    ∀ (d : Nat) (ρ : Regs k) (pos : Nat),
      Runs w (addIncs r d) ρ pos (setR ρ r (ρ r + d)) pos (2 * d + 1) []
  | 0, ρ, pos => by
    have h0 : setR ρ r (ρ r + 0) = ρ := by
      funext i; by_cases h : i = r
      · subst h; simp [setR_same]
      · rw [setR_other _ _ h]
    rw [h0]
    exact runs_mono (by omega) (runs_skip (w := w) ρ pos)
  | d + 1, ρ, pos => by
    have h1 := runs_inc (w := w) r ρ pos
    have h2 := addIncs_spec (w := w) r d (setR ρ r (ρ r + 1)) pos
    have hset : setR (setR ρ r (ρ r + 1)) r (setR ρ r (ρ r + 1) r + d) =
        setR ρ r (ρ r + (d + 1)) := by
      funext i; by_cases h : i = r
      · subst h; simp [setR_same]; omega
      · simp [setR_other _ _ h]
    rw [hset] at h2
    simpa [addIncs] using runs_mono (by omega) (runs_seq h1 h2)

/-- Add `c * ρ src` to `dst`, preserving `src` and restoring `tmp = 0`. -/
def addCopies {k : Nat} (src dst tmp : Fin (k + 1)) : Nat → Stmt k
  | 0 => .skip
  | c + 1 => .seq (copy src dst tmp) (addCopies src dst tmp c)

theorem addCopies_spec {k : Nat} {w : List OutSym} (src dst tmp : Fin (k + 1))
    (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp) :
    ∀ (c : Nat) (ρ : Regs k) (pos : Nat), ρ tmp = 0 →
      Runs w (addCopies src dst tmp c) ρ pos
        (setR ρ dst (ρ dst + c * ρ src)) pos (c * (16 * ρ src + 10) + 1) []
  | 0, ρ, pos, _ => by
    have h0 : setR ρ dst (ρ dst + 0 * ρ src) = ρ := by
      funext i; by_cases h : i = dst
      · subst h; simp [setR_same]
      · rw [setR_other _ _ h]
    rw [h0]
    exact runs_mono (by omega) (runs_skip (w := w) ρ pos)
  | c + 1, ρ, pos, htmp => by
    have h1 := copy_spec (w := w) src dst tmp hsd hst hdt ρ pos htmp
    set ρ1 := setR ρ dst (ρ dst + ρ src)
    have htmp1 : ρ1 tmp = 0 := by simp [ρ1, setR_other _ _ hdt.symm, htmp]
    have hsrc1 : ρ1 src = ρ src := by simp [ρ1, setR_other _ _ hsd]
    have h2 := addCopies_spec (w := w) src dst tmp hsd hst hdt c ρ1 pos htmp1
    rw [hsrc1] at h2
    have hset : setR ρ1 dst (ρ1 dst + c * ρ src) = setR ρ dst (ρ dst + (c + 1) * ρ src) := by
      funext i; by_cases h : i = dst
      · subst h; simp [ρ1, setR_same, Nat.add_mul, Nat.one_mul]; omega
      · simp [ρ1, setR_other _ _ h]
    rw [hset] at h2
    have hmul : (c + 1) * (16 * ρ src + 10) + 1 = c * (16 * ρ src + 10) + 1 + (16 * ρ src + 10) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    simpa [addCopies] using runs_mono (by omega) (runs_seq h1 h2)

/-- Add `c * ρ src + d` to `dst`, preserving `src` and restoring `tmp = 0`. -/
def addLin {k : Nat} (src dst tmp : Fin (k + 1)) (c d : Nat) : Stmt k :=
  .seq (addCopies src dst tmp c) (addIncs dst d)

theorem addLin_spec {k : Nat} {w : List OutSym} (src dst tmp : Fin (k + 1))
    (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp) (c d : Nat)
    (ρ : Regs k) (pos : Nat) (htmp : ρ tmp = 0) :
    Runs w (addLin src dst tmp c d) ρ pos
      (setR ρ dst (ρ dst + c * ρ src + d)) pos (c * (16 * ρ src + 10) + 2 * d + 2) [] := by
  have h1 := addCopies_spec (w := w) src dst tmp hsd hst hdt c ρ pos htmp
  set ρ1 := setR ρ dst (ρ dst + c * ρ src)
  have h2 := addIncs_spec (w := w) dst d ρ1 pos
  have hset : setR ρ1 dst (ρ1 dst + d) = setR ρ dst (ρ dst + c * ρ src + d) := by
    funext i; by_cases h : i = dst
    · subst h; simp [ρ1, setR_same]
    · simp [ρ1, setR_other _ _ h]
  rw [hset] at h2
  simpa [addLin] using runs_mono (by omega) (runs_seq h1 h2)

/-- Add `c * ρ cnt * ρ src` to `dst`, consuming `cnt` (leaving `cnt = 0`, preserving `src`, `tmp = 0`). -/
def addMulLoop {k : Nat} (cnt src dst tmp : Fin (k + 1)) (c : Nat) : Stmt k :=
  .whileNZ cnt (.seq (.dec cnt) (addCopies src dst tmp c))

theorem addMulLoop_spec {k : Nat} {w : List OutSym} (cnt src dst tmp : Fin (k + 1))
    (hcs : cnt ≠ src) (hcd : cnt ≠ dst) (hct : cnt ≠ tmp)
    (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp) (c : Nat) :
    ∀ (v : Nat) (ρ : Regs k) (pos : Nat), ρ cnt = v → ρ tmp = 0 →
      Runs w (addMulLoop cnt src dst tmp c) ρ pos
        (setR (setR ρ cnt 0) dst (ρ dst + c * v * ρ src)) pos
        (v * (c * (16 * ρ src + 10) + 10) + 2) []
  | 0, ρ, pos, hv, _ => by
    have h0 : setR (setR ρ cnt 0) dst (ρ dst + c * 0 * ρ src) = ρ := by
      funext i; by_cases h1 : i = dst
      · subst h1; simp [setR_same]
      · by_cases h2 : i = cnt
        · subst h2; simp [setR_other _ _ h1, setR_same, hv]
        · simp [setR_other _ _ h1, setR_other _ _ h2]
    rw [h0]
    exact ⟨2, by omega, by simpa [addMulLoop] using Exec.whileZ (w := w) hv⟩
  | v + 1, ρ, pos, hv, htmp => by
    have hdec := runs_dec (w := w) cnt ρ pos
    set ρ1 := setR ρ cnt (ρ cnt - 1)
    have htmp1 : ρ1 tmp = 0 := by simp [ρ1, setR_other _ _ hct.symm, htmp]
    have hsrc1 : ρ1 src = ρ src := by simp [ρ1, setR_other _ _ hcs.symm]
    have hadd := addCopies_spec (w := w) src dst tmp hsd hst hdt c ρ1 pos htmp1
    rw [hsrc1] at hadd
    set ρ2 := setR ρ1 dst (ρ1 dst + c * ρ src)
    have hcnt2 : ρ2 cnt = v := by simp [ρ2, ρ1, setR_other _ _ hcd, setR_same, hv]
    have htmp2 : ρ2 tmp = 0 := by simp [ρ2, setR_other _ _ hdt.symm, htmp1]
    have hsrc2 : ρ2 src = ρ src := by simp [ρ2, setR_other _ _ hsd, hsrc1]
    have ih := addMulLoop_spec (w := w) cnt src dst tmp hcs hcd hct hsd hst hdt c v ρ2 pos hcnt2 htmp2
    rw [hsrc2] at ih
    have hbody := runs_seq hdec hadd
    obtain ⟨c1, hc1, he1⟩ := hbody
    obtain ⟨c2, hc2, he2⟩ := ih
    have hset : setR (setR ρ2 cnt 0) dst (ρ2 dst + c * v * ρ src) =
        setR (setR ρ cnt 0) dst (ρ dst + c * (v + 1) * ρ src) := by
      funext i; by_cases h1 : i = dst
      · rw [h1]
        have hdst2 : ρ2 dst = ρ dst + c * ρ src := by
          simp [ρ2, ρ1, setR_same, setR_other _ _ hcd.symm]
        simp only [setR_same, hdst2]
        rw [Nat.mul_succ, Nat.add_mul]; omega
      · by_cases h2 : i = cnt
        · subst h2; simp [setR_other _ _ h1, setR_same]
        · simp [ρ2, ρ1, setR_other _ _ h1, setR_other _ _ h2]
    rw [hset] at he2
    have hstep : (v + 1) * (c * (16 * ρ src + 10) + 10) + 2 =
        v * (c * (16 * ρ src + 10) + 10) + 2 + (c * (16 * ρ src + 10) + 10) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    refine ⟨c1 + c2 + 4, by omega, ?_⟩
    simpa [addMulLoop] using Exec.whileS (by omega : ρ cnt ≠ 0) he1 he2

/-! ## 2. Full `divG` Quantum Circuit Family (`divFamily`) -/

/-- Total wires `M(n) = n + divAnc n = 5 * n ^ 2 + 20 * n + 17`. -/
def divTotal (n : Nat) : Nat := 5 * n ^ 2 + 20 * n + 17

/-- Ancilla count `anc(n) = 5 * n ^ 2 + 19 * n + 17`. -/
def divAnc (n : Nat) : Nat := 5 * n ^ 2 + 19 * n + 17

/-- Output qubit index `Qb = p0 + (w + 1) = (2 * n + 3) + (n + 2) = 3 * n + 5`. -/
def divOut (n : Nat) : Nat := 3 * n + 5

theorem divTotal_eq (n : Nat) : n + divAnc n = divTotal n := by
  unfold divAnc divTotal; omega

private theorem divTotal_le (n : Nat) : divTotal n ≤ 20 * (n + 1) ^ 2 := by
  unfold divTotal
  have hsq : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by
    rw [Nat.pow_two, Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
  omega

theorem divSize_inst (n : Nat) :
    (2 * n + 3) + divSize (n + 1) (n + 1) = divTotal n := by
  unfold divSize divStepSize divTotal
  have h1 : (n + 1) * (5 * (n + 1 + 1) + 1) = 5 * n ^ 2 + 16 * n + 11 := by
    rw [Nat.pow_two]
    have hmul : (n + 1) * (5 * (n + 1 + 1) + 1) = n * (5 * n + 11) + (5 * n + 11) := by
      rw [Nat.add_mul, Nat.one_mul]; congr 1 <;> omega
    rw [hmul, Nat.mul_add]
    have : n * (5 * n) = 5 * (n * n) := by ac_rfl
    omega
  omega

/-- The full `m = n + 1`-step restoring-division quantum circuit family. -/
def divFamily : QuantumFamily := fun n =>
  { ancillas := divAnc n
    gates := compile (n + divAnc n) (divG 0 (n + 1) (n + 1) (n + 1) (2 * n + 3))
    output := ⟨divOut n, by unfold divAnc divOut; omega⟩ }

/-! ## 3. Register Layout for `Stmt 15` (`Fin 16`) -/

/-- Invariant on registers `0..15` at the start/end of each loop iteration. -/
def LoopRegs (n m Rb p : Nat) (ρ : Regs 15) : Prop :=
  ρ 0 = n ∧ ρ 1 = m ∧ ρ 2 = Rb ∧ ρ 3 = p ∧
  ρ 4 = 0 ∧ ρ 5 = 0 ∧ ρ 6 = 0 ∧ ρ 7 = 0 ∧ ρ 8 = 0 ∧ ρ 9 = 0 ∧ ρ 10 = 0 ∧
  ρ 11 = 0 ∧ ρ 12 = 0 ∧ ρ 13 = 0 ∧ ρ 14 = 0 ∧ ρ 15 = 0

/-! ## 4. Header + Loop Initialization Emitter (`emitDivHeaderInit`) -/

/-- Emit `encodeHeader (divAnc n) (divOut n)` and initialize
    `r1 := n + 1`, `r2 := 2 * n + 3`, `r3 := 4 * n + 6`. -/
def emitDivHeaderInit : Stmt 15 :=
  .seq (addLin 0 4 15 1 0)                         -- r4 := n
  (.seq (addMulLoop 4 0 5 15 5)                    -- r5 := 5 * n * n, r4 := 0
  (.seq (addLin 0 5 15 19 17)                      -- r5 := divAnc n
  (.seq (addLin 0 6 15 3 5)                        -- r6 := divOut n
  (.seq (emitQHeader 5 6 11 12 13 14)              -- emit header
  (.seq (zeroReg 5)
  (.seq (zeroReg 6)
  (.seq (addLin 0 1 15 1 1)                        -- r1 := n + 1
  (.seq (addLin 0 2 15 2 3)                        -- r2 := 2 * n + 3
        (addLin 0 3 15 4 6)))))))))                -- r3 := 4 * n + 6

private theorem emitDivHeaderInit_spec (n : Nat) :
    ∃ ρF, LoopRegs n (n + 1) (2 * n + 3) (4 * n + 6) ρF ∧
      Runs [] emitDivHeaderInit (regs0 15 n) 0 ρF 0
        (3000 * (n + 1) ^ 2 + 6000 * (n + 1) + 1200)
        (encodeHeader (divAnc n) (divOut n)) := by
  set ρ0 := regs0 15 n
  have h00 : ρ0 0 = n := by simp [ρ0, regs0]
  have h0z : ∀ j : Fin 16, j ≠ 0 → ρ0 j = 0 := fun j hj => by
    simp [ρ0, regs0, hj]
  have s1 := addLin_spec (w := []) (0 : Fin 16) 4 15 (by decide) (by decide) (by decide) 1 0 ρ0 0 (h0z 15 (by decide))
  set ρ1 := setR ρ0 4 (ρ0 4 + 1 * ρ0 0 + 0)
  have h14 : ρ1 4 = n := by simp [ρ1, setR_same, h00, h0z 4 (by decide)]
  have h10 : ρ1 0 = n := by simp [ρ1, setR_other, h00]
  have h15 : ρ1 5 = 0 := by simp [ρ1, setR_other, h0z 5 (by decide)]
  have h115 : ρ1 15 = 0 := by simp [ρ1, setR_other, h0z 15 (by decide)]
  have s2 := addMulLoop_spec (w := []) (4 : Fin 16) 0 5 15
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 5 n ρ1 0 h14 h115
  set ρ2 := setR (setR ρ1 4 0) 5 (ρ1 5 + 5 * n * ρ1 0)
  have h25 : ρ2 5 = 5 * n ^ 2 := by
    simp only [ρ2, setR_same, h15, h10, Nat.zero_add, Nat.pow_two, Nat.mul_assoc]
  have s3 := addLin_spec (w := []) (0 : Fin 16) 5 15 (by decide) (by decide) (by decide) 19 17 ρ2 0
    (by simp [ρ2, ρ1, setR_other, h0z 15 (by decide)])
  set ρ3 := setR ρ2 5 (ρ2 5 + 19 * ρ2 0 + 17)
  have h35 : ρ3 5 = divAnc n := by
    unfold divAnc
    have : ρ2 0 = n := by simp [ρ2, ρ1, setR_other, h00]
    simp [ρ3, setR_same, h25, this]
  have s4 := addLin_spec (w := []) (0 : Fin 16) 6 15 (by decide) (by decide) (by decide) 3 5 ρ3 0
    (by simp [ρ3, ρ2, ρ1, setR_other, h0z 15 (by decide)])
  set ρ4 := setR ρ3 6 (ρ3 6 + 3 * ρ3 0 + 5)
  have h45 : ρ4 5 = divAnc n := by simp [ρ4, setR_other, h35]
  have h46 : ρ4 6 = divOut n := by
    unfold divOut
    have h30 : ρ3 0 = n := by simp [ρ3, ρ2, ρ1, setR_other, h00]
    have h36 : ρ3 6 = 0 := by simp [ρ3, ρ2, ρ1, setR_other, h0z 6 (by decide)]
    simp [ρ4, setR_same, h30, h36]
  have s5 := emitQHeader_spec (w := []) (5 : Fin 16) 6 11 12 13 14
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ4 0
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, h0z 11 (by decide)])
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, h0z 12 (by decide)])
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, h0z 13 (by decide)])
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, h0z 14 (by decide)])
  rw [h45, h46] at s5
  have s6 := zeroReg_spec (w := []) (5 : Fin 16) (divAnc n) ρ4 0 h45
  set ρ5 := setR ρ4 5 0
  have s7 := zeroReg_spec (w := []) (6 : Fin 16) (divOut n) ρ5 0 (by simp [ρ5, setR_other, h46])
  set ρ6 := setR ρ5 6 0
  have s8 := addLin_spec (w := []) (0 : Fin 16) 1 15 (by decide) (by decide) (by decide) 1 1 ρ6 0
    (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h0z 15 (by decide)])
  set ρ7 := setR ρ6 1 (ρ6 1 + 1 * ρ6 0 + 1)
  have s9 := addLin_spec (w := []) (0 : Fin 16) 2 15 (by decide) (by decide) (by decide) 2 3 ρ7 0
    (by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h0z 15 (by decide)])
  set ρ8 := setR ρ7 2 (ρ7 2 + 2 * ρ7 0 + 3)
  have s10 := addLin_spec (w := []) (0 : Fin 16) 3 15 (by decide) (by decide) (by decide) 4 6 ρ8 0
    (by simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h0z 15 (by decide)])
  set ρ9 := setR ρ8 3 (ρ8 3 + 4 * ρ8 0 + 6)
  have hrun := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4
    (runs_seq s5 (runs_seq s6 (runs_seq s7 (runs_seq s8 (runs_seq s9 s10))))))))
  have hclean : LoopRegs n (n + 1) (2 * n + 3) (4 * n + 6) ρ9 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_same, setR_other, h00, h0z] <;> omega
  refine ⟨ρ9, hclean, ?_⟩
  have hsq : n ^ 2 ≤ (n + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hmul : n * (5 * (16 * n + 10) + 10) ≤ 80 * (n + 1) ^ 2 + 60 * (n + 1) := by
    have h1 : n * (5 * (16 * n + 10) + 10) = 80 * n ^ 2 + 60 * n := by
      have hlin : 5 * (16 * n + 10) + 10 = 80 * n + 60 := by omega
      rw [hlin, Nat.mul_add, Nat.pow_two]
      have h80 : n * (80 * n) = 80 * (n * n) := by ac_rfl
      omega
    omega
  have hanc_eq : divAnc n = 5 * n ^ 2 + 19 * n + 17 := rfl
  have hout_eq : divOut n = 3 * n + 5 := rfl
  have h0_val : ρ0 0 = n ∧ ρ1 0 = n ∧ ρ2 0 = n ∧ ρ3 0 = n ∧ ρ6 0 = n ∧ ρ7 0 = n ∧ ρ8 0 = n := by
    refine ⟨h00, h10, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h00]
  rcases h0_val with ⟨_, _, h20, h30, h60, h70, h80⟩
  rw [h00, h10, h20, h30, h60, h70, h80] at hrun
  have hrun' := runs_mono (b' := 3000 * (n + 1) ^ 2 + 6000 * (n + 1) + 1200)
    (by simp only [hanc_eq, hout_eq]; omega) hrun
  simpa [emitDivHeaderInit] using hrun'

/-! ## 5. Modular Loop-Body Sub-Emitters (Preserving `LoopRegs n k Rb p`) -/

/-- Sub-step A: emit `[AG.cx k p] ++ copyG Rb (p + 1) (n + 1)`. -/
def emitBodyPre : Stmt 15 :=
  .seq (emitQCNOT 1 3 11 12 13 14)
  (.seq (addLin 0 4 15 1 1)            -- r4 := n + 1
  (.seq (addLin 2 5 15 1 0)            -- r5 := Rb
  (.seq (addLin 3 6 15 1 1)            -- r6 := p + 1
  (.seq (emitCopyG 4 5 6 11 12 13 14)
  (.seq (zeroReg 5) (zeroReg 6))))))

private theorem emitBodyPre_spec (n k Rb p : Nat) (ρ0 : Regs 15)
    (hc : LoopRegs n k Rb p ρ0)
    (hk : k ≤ n) (hRb : Rb + (n + 2) ≤ divTotal n) (hp : p + divStepSize (n + 1) ≤ divTotal n)
    (hkp : k < p) (hRb_p : Rb + (n + 1) ≤ p + 1 ∨ p + 1 + (n + 1) ≤ Rb) :
    ∃ ρF, LoopRegs n k Rb p ρF ∧
      Runs [] emitBodyPre ρ0 0 ρF 0 (12000 * (n + 1) ^ 3 + 20000 * (n + 1) ^ 2 + 4000)
        (encodeQuantumGates (compile (divTotal n) ([AG.cx k p] ++ copyG Rb (p + 1) (n + 1)))) := by
  rcases hc with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  have hM : divTotal n = 5 * n ^ 2 + 20 * n + 17 := rfl
  have hlt_k : k < divTotal n := by omega
  have hlt_p : p < divTotal n := by unfold divStepSize at hp; omega
  have s1 := emitQCNOT_spec (m := divTotal n) (w := []) (1 : Fin 16) 3 11 12 13 14
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ0 0 h11 h12 h13 h14 ⟨k, hlt_k⟩ ⟨p, hlt_p⟩ (by intro e; have := congrArg Fin.val e; dsimp at this; omega) h1 h3
  have s2 := addLin_spec (w := []) (0 : Fin 16) 4 15 (by decide) (by decide) (by decide) 1 1 ρ0 0 h15
  set ρ1 := setR ρ0 4 (ρ0 4 + 1 * ρ0 0 + 1)
  have s3 := addLin_spec (w := []) (2 : Fin 16) 5 15 (by decide) (by decide) (by decide) 1 0 ρ1 0
    (by simp [ρ1, setR_other, h15])
  set ρ2 := setR ρ1 5 (ρ1 5 + 1 * ρ1 2 + 0)
  have s4 := addLin_spec (w := []) (3 : Fin 16) 6 15 (by decide) (by decide) (by decide) 1 1 ρ2 0
    (by simp [ρ2, ρ1, setR_other, h15])
  set ρ3 := setR ρ2 6 (ρ2 6 + 1 * ρ2 3 + 1)
  have h34 : ρ3 4 = n + 1 := by simp [ρ3, ρ2, ρ1, setR_same, setR_other, h0, h4]
  have h35 : ρ3 5 = Rb := by simp [ρ3, ρ2, ρ1, setR_same, setR_other, h2, h5]
  have h36 : ρ3 6 = p + 1 := by simp [ρ3, ρ2, ρ1, setR_same, setR_other, h3, h6]
  have s5 := emitCopyG_spec (m := divTotal n) (w := []) (4 : Fin 16) 5 6 11 12 13 14
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (n + 1) Rb (p + 1) (by omega) (by unfold divStepSize at hp; omega) (by omega) ρ3 0
    h34 h35 h36
    (by simp [ρ3, ρ2, ρ1, setR_other, h11]) (by simp [ρ3, ρ2, ρ1, setR_other, h12])
    (by simp [ρ3, ρ2, ρ1, setR_other, h13]) (by simp [ρ3, ρ2, ρ1, setR_other, h14])
  set ρ4 := setR (setR (setR ρ3 5 (Rb + (n + 1))) 6 (p + 1 + (n + 1))) 4 0
  have s6 := zeroReg_spec (w := []) (5 : Fin 16) (Rb + (n + 1)) ρ4 0 (by simp [ρ4, setR_same, setR_other])
  set ρ5 := setR ρ4 5 0
  have s7 := zeroReg_spec (w := []) (6 : Fin 16) (p + 1 + (n + 1)) ρ5 0 (by simp [ρ5, ρ4, setR_same, setR_other])
  set ρ6 := setR ρ5 6 0
  have hrun := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6 s7)))))
  have hclean : LoopRegs n k Rb p ρ6 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_same, setR_other,
        h0, h1, h2, h3, h7, h8, h9, h10, h11, h12, h13, h14, h15]
  have hne_kp : (⟨k, hlt_k⟩ : Fin (divTotal n)) ≠ ⟨p, hlt_p⟩ := by intro e; have := congrArg Fin.val e; dsimp at this; omega
  have hout : encodeQuantumGate (QGate.cnot ⟨k, hlt_k⟩ ⟨p, hlt_p⟩ hne_kp) ++
      encodeQuantumGates (compile (divTotal n) (copyG Rb (p + 1) (n + 1))) =
      encodeQuantumGates (compile (divTotal n) ([AG.cx k p] ++ copyG Rb (p + 1) (n + 1))) := by
    rw [compile_append, encodeQuantumGates_append, encodeQuantumGates_compile_cx hlt_k hlt_p (by omega)]
    simp [compile, encodeQuantumGates]
  have h0v : ρ0 0 = n ∧ ρ1 2 = Rb ∧ ρ2 3 = p := by
    refine ⟨h0, by simp [ρ1, setR_other, h2], by simp [ρ2, ρ1, setR_other, h3]⟩
  rw [h0v.1, h0v.2.1, h0v.2.2] at hrun
  have hMle := divTotal_le n
  have hRble : Rb ≤ 20 * (n + 1) ^ 2 := by omega
  have hple : p ≤ 20 * (n + 1) ^ 2 := by unfold divStepSize at hp; omega
  have hnle : n + 1 ≤ (n + 1) ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
  have hsq : 1 ≤ (n + 1) ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos n)
  have hprod : (n + 1) * (96 * (Rb + (n + 1)) + 96 * (p + 1 + (n + 1)) + 27) ≤ 12000 * (n + 1) ^ 3 := by
    have hinner : 96 * (Rb + (n + 1)) + 96 * (p + 1 + (n + 1)) + 27 ≤ 12000 * (n + 1) ^ 2 := by omega
    calc (n + 1) * (96 * (Rb + (n + 1)) + 96 * (p + 1 + (n + 1)) + 27)
        ≤ (n + 1) * (12000 * (n + 1) ^ 2) := Nat.mul_le_mul_left _ hinner
      _ = 12000 * ((n + 1) ^ 2 * (n + 1)) := by ac_rfl
      _ = 12000 * (n + 1) ^ 3 := by rw [← Nat.pow_succ]
  have hrun' := runs_mono (b' := 12000 * (n + 1) ^ 3 + 20000 * (n + 1) ^ 2 + 4000) (by omega) hrun
  exact ⟨ρ6, hclean, by simpa [emitBodyPre, hout] using hrun'⟩

/-- Sub-step B: emit `copyG (n + 1) (p + (n + 2)) (n + 2)`. -/
def emitBodyGeqCopy : Stmt 15 :=
  .seq (addLin 0 4 15 1 2)            -- r4 := n + 2
  (.seq (addLin 0 5 15 1 1)           -- r5 := n + 1 (= Db)
  (.seq (addLin 3 6 15 1 0)           -- r6 := p
  (.seq (addLin 0 6 15 1 2)           -- r6 := p + n + 2
  (.seq (emitCopyG 4 5 6 11 12 13 14)
  (.seq (zeroReg 5) (zeroReg 6))))))

private theorem emitBodyGeqCopy_spec (n k Rb p : Nat) (ρ0 : Regs 15)
    (hc : LoopRegs n k Rb p ρ0)
    (hp : p + divStepSize (n + 1) ≤ divTotal n) (hp_lo : 2 * n + 3 ≤ p) :
    ∃ ρF, LoopRegs n k Rb p ρF ∧
      Runs [] emitBodyGeqCopy ρ0 0 ρF 0 (12000 * (n + 1) ^ 3 + 20000 * (n + 1) ^ 2 + 4000)
        (encodeQuantumGates (compile (divTotal n) (copyG (n + 1) (p + (n + 2)) (n + 2)))) := by
  rcases hc with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  have hM : divTotal n = 5 * n ^ 2 + 20 * n + 17 := rfl
  have s1 := addLin_spec (w := []) (0 : Fin 16) 4 15 (by decide) (by decide) (by decide) 1 2 ρ0 0 h15
  set ρ1 := setR ρ0 4 (ρ0 4 + 1 * ρ0 0 + 2)
  have s2 := addLin_spec (w := []) (0 : Fin 16) 5 15 (by decide) (by decide) (by decide) 1 1 ρ1 0 (by simp [ρ1, setR_other, h15])
  set ρ2 := setR ρ1 5 (ρ1 5 + 1 * ρ1 0 + 1)
  have s3 := addLin_spec (w := []) (3 : Fin 16) 6 15 (by decide) (by decide) (by decide) 1 0 ρ2 0 (by simp [ρ2, ρ1, setR_other, h15])
  set ρ3 := setR ρ2 6 (ρ2 6 + 1 * ρ2 3 + 0)
  have s4 := addLin_spec (w := []) (0 : Fin 16) 6 15 (by decide) (by decide) (by decide) 1 2 ρ3 0 (by simp [ρ3, ρ2, ρ1, setR_other, h15])
  set ρ4 := setR ρ3 6 (ρ3 6 + 1 * ρ3 0 + 2)
  have h44 : ρ4 4 = n + 2 := by simp [ρ4, ρ3, ρ2, ρ1, setR_same, setR_other, h0, h4]
  have h45 : ρ4 5 = n + 1 := by simp [ρ4, ρ3, ρ2, ρ1, setR_same, setR_other, h0, h5]
  have h46 : ρ4 6 = p + (n + 2) := by simp [ρ4, ρ3, ρ2, ρ1, setR_same, setR_other, h0, h3, h6]; omega
  have s5 := emitCopyG_spec (m := divTotal n) (w := []) (4 : Fin 16) 5 6 11 12 13 14
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (n + 2) (n + 1) (p + (n + 2)) (by omega) (by unfold divStepSize at hp; omega) (by omega) ρ4 0
    h44 h45 h46
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, h11]) (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, h12])
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, h13]) (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, h14])
  set ρ5 := setR (setR (setR ρ4 5 (n + 1 + (n + 2))) 6 (p + (n + 2) + (n + 2))) 4 0
  have s6 := zeroReg_spec (w := []) (5 : Fin 16) (n + 1 + (n + 2)) ρ5 0 (by simp [ρ5, setR_same, setR_other])
  set ρ6 := setR ρ5 5 0
  have s7 := zeroReg_spec (w := []) (6 : Fin 16) (p + (n + 2) + (n + 2)) ρ6 0 (by simp [ρ6, ρ5, setR_same, setR_other])
  set ρ7 := setR ρ6 6 0
  have hrun := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6 s7)))))
  have hclean : LoopRegs n k Rb p ρ7 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_same, setR_other,
        h0, h1, h2, h3, h7, h8, h9, h10, h11, h12, h13, h14, h15]
  have h0v : ρ0 0 = n ∧ ρ1 0 = n ∧ ρ2 3 = p ∧ ρ3 0 = n := by
    refine ⟨h0, by simp [ρ1, setR_other, h0], by simp [ρ2, ρ1, setR_other, h3], by simp [ρ3, ρ2, ρ1, setR_other, h0]⟩
  rw [h0v.1, h0v.2.1, h0v.2.2.1, h0v.2.2.2] at hrun
  have hMle := divTotal_le n
  have hple : p ≤ 20 * (n + 1) ^ 2 := by unfold divStepSize at hp; omega
  have hnle : n + 1 ≤ (n + 1) ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
  have hsq : 1 ≤ (n + 1) ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos n)
  have hprod : (n + 2) * (96 * (n + 1 + (n + 2)) + 96 * (p + (n + 2) + (n + 2)) + 27) ≤ 12000 * (n + 1) ^ 3 := by
    have hinner : 96 * (n + 1 + (n + 2)) + 96 * (p + (n + 2) + (n + 2)) + 27 ≤ 6000 * (n + 1) ^ 2 := by omega
    calc (n + 2) * (96 * (n + 1 + (n + 2)) + 96 * (p + (n + 2) + (n + 2)) + 27)
        ≤ (2 * (n + 1)) * (6000 * (n + 1) ^ 2) := Nat.mul_le_mul (by omega) hinner
      _ = (2 * 6000) * ((n + 1) ^ 2 * (n + 1)) := by ac_rfl
      _ = 12000 * (n + 1) ^ 3 := by rw [← Nat.pow_succ]
  have hrun' := runs_mono (b' := 12000 * (n + 1) ^ 3 + 20000 * (n + 1) ^ 2 + 4000) (by omega) hrun
  exact ⟨ρ7, hclean, by simpa [emitBodyGeqCopy] using hrun'⟩

/-- Sub-step C: emit `notG (p + (n + 2)) (n + 2) ++ [AG.x (p + 2 * (n + 2))]`. -/
def emitBodyGeqNotX : Stmt 15 :=
  .seq (addLin 0 4 15 1 2)            -- r4 := n + 2
  (.seq (addLin 3 5 15 1 0)           -- r5 := p
  (.seq (addLin 0 5 15 1 2)           -- r5 := p + n + 2
  (.seq (emitNotG 4 5 11 12 13 14)    -- now r4 = 0, r5 = p + 2 * (n + 2)
  (.seq (emitQX 5 11 12 13 14)        -- emit X (p + 2 * (n + 2))
        (zeroReg 5)))))

private theorem emitBodyGeqNotX_spec (n k Rb p : Nat) (ρ0 : Regs 15)
    (hc : LoopRegs n k Rb p ρ0)
    (hp : p + divStepSize (n + 1) ≤ divTotal n) :
    ∃ ρF, LoopRegs n k Rb p ρF ∧
      Runs [] emitBodyGeqNotX ρ0 0 ρF 0 (12000 * (n + 1) ^ 3 + 20000 * (n + 1) ^ 2 + 4000)
        (encodeQuantumGates (compile (divTotal n) (notG (p + (n + 2)) (n + 2) ++ [AG.x (p + 2 * (n + 2))]))) := by
  rcases hc with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  have hM : divTotal n = 5 * n ^ 2 + 20 * n + 17 := rfl
  have s1 := addLin_spec (w := []) (0 : Fin 16) 4 15 (by decide) (by decide) (by decide) 1 2 ρ0 0 h15
  set ρ1 := setR ρ0 4 (ρ0 4 + 1 * ρ0 0 + 2)
  have s2 := addLin_spec (w := []) (3 : Fin 16) 5 15 (by decide) (by decide) (by decide) 1 0 ρ1 0 (by simp [ρ1, setR_other, h15])
  set ρ2 := setR ρ1 5 (ρ1 5 + 1 * ρ1 3 + 0)
  have s3 := addLin_spec (w := []) (0 : Fin 16) 5 15 (by decide) (by decide) (by decide) 1 2 ρ2 0 (by simp [ρ2, ρ1, setR_other, h15])
  set ρ3 := setR ρ2 5 (ρ2 5 + 1 * ρ2 0 + 2)
  have h34 : ρ3 4 = n + 2 := by simp [ρ3, ρ2, ρ1, setR_same, setR_other, h0, h4]
  have h35 : ρ3 5 = p + (n + 2) := by simp [ρ3, ρ2, ρ1, setR_same, setR_other, h0, h3, h5]; omega
  have s4 := emitNotG_spec (m := divTotal n) (w := []) (4 : Fin 16) 5 11 12 13 14
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (n + 2) (p + (n + 2)) (by unfold divStepSize at hp; omega) ρ3 0 h34 h35
    (by simp [ρ3, ρ2, ρ1, setR_other, h11]) (by simp [ρ3, ρ2, ρ1, setR_other, h12])
    (by simp [ρ3, ρ2, ρ1, setR_other, h13]) (by simp [ρ3, ρ2, ρ1, setR_other, h14])
  set ρ4 := setR (setR ρ3 5 (p + (n + 2) + (n + 2))) 4 0
  have h45 : ρ4 5 = p + 2 * (n + 2) := by simp [ρ4, setR_same, setR_other]; omega
  have hltx : p + 2 * (n + 2) < divTotal n := by unfold divStepSize at hp; omega
  have s5 := emitQX_spec (m := divTotal n) (w := []) (5 : Fin 16) 11 12 13 14
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ρ4 0
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, h11]) (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, h12])
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, h13]) (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, h14])
    ⟨p + 2 * (n + 2), hltx⟩ h45
  have s6 := zeroReg_spec (w := []) (5 : Fin 16) (p + 2 * (n + 2)) ρ4 0 h45
  set ρ5 := setR ρ4 5 0
  have hrun := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 s6))))
  have hclean : LoopRegs n k Rb p ρ5 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_same, setR_other,
        h0, h1, h2, h3, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
  have hout : encodeQuantumGates (compile (divTotal n) (notG (p + (n + 2)) (n + 2))) ++
      encodeQuantumGate (QGate.x ⟨p + 2 * (n + 2), hltx⟩) =
      encodeQuantumGates (compile (divTotal n) (notG (p + (n + 2)) (n + 2) ++ [AG.x (p + 2 * (n + 2))])) := by
    rw [compile_append, encodeQuantumGates_append, encodeQuantumGates_compile_x hltx]
    simp [compile, encodeQuantumGates]
  have h0v : ρ0 0 = n ∧ ρ1 3 = p ∧ ρ2 0 = n := by
    refine ⟨h0, by simp [ρ1, setR_other, h3], by simp [ρ2, ρ1, setR_other, h0]⟩
  rw [h0v.1, h0v.2.1, h0v.2.2] at hrun
  have hMle := divTotal_le n
  have hple : p ≤ 20 * (n + 1) ^ 2 := by unfold divStepSize at hp; omega
  have hnle : n + 1 ≤ (n + 1) ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
  have hsq : 1 ≤ (n + 1) ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos n)
  have hprod : (n + 2) * (96 * (p + (n + 2) + (n + 2)) + 17) ≤ 12000 * (n + 1) ^ 3 := by
    have hinner : 96 * (p + (n + 2) + (n + 2)) + 17 ≤ 6000 * (n + 1) ^ 2 := by omega
    calc (n + 2) * (96 * (p + (n + 2) + (n + 2)) + 17)
        ≤ (2 * (n + 1)) * (6000 * (n + 1) ^ 2) := Nat.mul_le_mul (by omega) hinner
      _ = (2 * 6000) * ((n + 1) ^ 2 * (n + 1)) := by ac_rfl
      _ = 12000 * (n + 1) ^ 3 := by rw [← Nat.pow_succ]
  have hrun' := runs_mono (b' := 12000 * (n + 1) ^ 3 + 20000 * (n + 1) ^ 2 + 4000) (by omega) hrun
  exact ⟨ρ5, hclean, by simpa [emitBodyGeqNotX, hout] using hrun'⟩

/-- Load the six index registers used by `emitAddG`. -/
private def emitBodyGeqAddPrep : Stmt 15 :=
  .seq (addLin 0 4 15 1 2)
  (.seq (addLin 3 5 15 1 0)
  (.seq (addLin 3 6 15 1 0)
  (.seq (addLin 0 6 15 1 2)
  (.seq (addLin 3 7 15 1 0)
  (.seq (addLin 0 7 15 2 4)
  (.seq (addLin 3 8 15 1 0)
  (.seq (addLin 0 8 15 2 5)
  (.seq (addLin 3 9 15 1 0)
        (addLin 0 9 15 3 7)))))))))

/-- Zero the scratch index registers after `emitAddG`. -/
private def emitBodyGeqAddClear : Stmt 15 :=
  .seq (zeroReg 5) (.seq (zeroReg 6) (.seq (zeroReg 7) (.seq (zeroReg 8) (zeroReg 9))))

/-- Sub-step D: emit `addG p (p + (n + 2)) (p + 2 * (n + 2)) (p + 3 * (n + 2) + 1) (n + 2)`. -/
def emitBodyGeqAdd : Stmt 15 :=
  .seq emitBodyGeqAddPrep
    (.seq (emitAddG 4 5 6 7 8 9 11 12 13 14) emitBodyGeqAddClear)

set_option maxRecDepth 4000 in
private theorem geqAdd_budget (n p : Nat)
    (hp : p + divStepSize (n + 1) ≤ divTotal n) :
    (120000 * (n + 1) ^ 3 + 40000 * (n + 1) ^ 2 + 8000) ≥
      (2000 * (n + 1) ^ 2 + 2000) +
      (((n + 2) * (384 * (p + (n + 2)) + 384 * (p + (n + 2) + (n + 2)) +
        600 * (p + 2 * (n + 2) + 1 + (n + 2)) + 288 * (p + 3 * (n + 2) + 1 + (n + 2)) + 320) + 2) +
      (6 * (p + (n + 2)) + 2 +
        (6 * (p + (n + 2) + (n + 2)) + 2 +
          (6 * (p + 2 * (n + 2) + (n + 2)) + 2 +
            (6 * (p + 2 * (n + 2) + 1 + (n + 2)) + 2 +
              (6 * (p + 3 * (n + 2) + 1 + (n + 2)) + 2)))))) := by
  have hMle := divTotal_le n
  have hple : p ≤ 20 * (n + 1) ^ 2 := by unfold divStepSize at hp; omega
  have hnle : n + 1 ≤ (n + 1) ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
  have hsq : 1 ≤ (n + 1) ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos n)
  have hinner : 384 * (p + (n + 2)) + 384 * (p + (n + 2) + (n + 2)) +
      600 * (p + 2 * (n + 2) + 1 + (n + 2)) + 288 * (p + 3 * (n + 2) + 1 + (n + 2)) + 320 ≤
      60000 * (n + 1) ^ 2 := by omega
  have hprod : (n + 2) * (384 * (p + (n + 2)) + 384 * (p + (n + 2) + (n + 2)) +
      600 * (p + 2 * (n + 2) + 1 + (n + 2)) + 288 * (p + 3 * (n + 2) + 1 + (n + 2)) + 320) ≤
      120000 * (n + 1) ^ 3 := by
    calc _ ≤ (2 * (n + 1)) * (60000 * (n + 1) ^ 2) := Nat.mul_le_mul (by omega) hinner
      _ = (2 * 60000) * ((n + 1) ^ 2 * (n + 1)) := by ac_rfl
      _ = 120000 * (n + 1) ^ 3 := by rw [← Nat.pow_succ]
  omega

set_option maxRecDepth 4000 in
private theorem geqAddPrep_budget (n p : Nat)
    (hp : p + divStepSize (n + 1) ≤ divTotal n) :
    16 * n + 10 + 4 + 2 +
      (16 * p + 10 + 2 +
        (16 * p + 10 + 2 +
          (16 * n + 10 + 4 + 2 +
            (16 * p + 10 + 2 +
              (2 * (16 * n + 10) + 8 + 2 +
                (16 * p + 10 + 2 +
                  (2 * (16 * n + 10) + 10 + 2 + (16 * p + 10 + 2 + (3 * (16 * n + 10) + 14 + 2))))))))) ≤
      2000 * (n + 1) ^ 2 + 2000 := by
  have hMle := divTotal_le n
  have hple : p ≤ 20 * (n + 1) ^ 2 := by unfold divStepSize at hp; omega
  have hnle : n + 1 ≤ (n + 1) ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
  have hsq : 1 ≤ (n + 1) ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos n)
  omega

private theorem emitBodyGeqAddPrep_spec (n k Rb p : Nat) (ρ0 : Regs 15)
    (hc : LoopRegs n k Rb p ρ0)
    (hp : p + divStepSize (n + 1) ≤ divTotal n) :
    ∃ ρ10, ρ10 0 = n ∧ ρ10 1 = k ∧ ρ10 2 = Rb ∧ ρ10 3 = p ∧
      ρ10 4 = n + 2 ∧ ρ10 5 = p ∧ ρ10 6 = p + (n + 2) ∧
      ρ10 7 = p + 2 * (n + 2) ∧ ρ10 8 = p + 2 * (n + 2) + 1 ∧ ρ10 9 = p + 3 * (n + 2) + 1 ∧
      ρ10 10 = 0 ∧ ρ10 11 = 0 ∧ ρ10 12 = 0 ∧ ρ10 13 = 0 ∧ ρ10 14 = 0 ∧ ρ10 15 = 0 ∧
      Runs [] emitBodyGeqAddPrep ρ0 0 ρ10 0 (2000 * (n + 1) ^ 2 + 2000) [] := by
  rcases hc with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  have s1 := addLin_spec (w := []) (0 : Fin 16) 4 15 (by decide) (by decide) (by decide) 1 2 ρ0 0 h15
  set ρ1 := setR ρ0 4 (ρ0 4 + 1 * ρ0 0 + 2)
  have s2 := addLin_spec (w := []) (3 : Fin 16) 5 15 (by decide) (by decide) (by decide) 1 0 ρ1 0 (by simp [ρ1, setR_other, h15])
  set ρ2 := setR ρ1 5 (ρ1 5 + 1 * ρ1 3 + 0)
  have s3 := addLin_spec (w := []) (3 : Fin 16) 6 15 (by decide) (by decide) (by decide) 1 0 ρ2 0 (by simp [ρ2, ρ1, setR_other, h15])
  set ρ3 := setR ρ2 6 (ρ2 6 + 1 * ρ2 3 + 0)
  have s4 := addLin_spec (w := []) (0 : Fin 16) 6 15 (by decide) (by decide) (by decide) 1 2 ρ3 0 (by simp [ρ3, ρ2, ρ1, setR_other, h15])
  set ρ4 := setR ρ3 6 (ρ3 6 + 1 * ρ3 0 + 2)
  have s5 := addLin_spec (w := []) (3 : Fin 16) 7 15 (by decide) (by decide) (by decide) 1 0 ρ4 0 (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, h15])
  set ρ5 := setR ρ4 7 (ρ4 7 + 1 * ρ4 3 + 0)
  have s6 := addLin_spec (w := []) (0 : Fin 16) 7 15 (by decide) (by decide) (by decide) 2 4 ρ5 0 (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h15])
  set ρ6 := setR ρ5 7 (ρ5 7 + 2 * ρ5 0 + 4)
  have s7 := addLin_spec (w := []) (3 : Fin 16) 8 15 (by decide) (by decide) (by decide) 1 0 ρ6 0 (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h15])
  set ρ7 := setR ρ6 8 (ρ6 8 + 1 * ρ6 3 + 0)
  have s8 := addLin_spec (w := []) (0 : Fin 16) 8 15 (by decide) (by decide) (by decide) 2 5 ρ7 0 (by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h15])
  set ρ8 := setR ρ7 8 (ρ7 8 + 2 * ρ7 0 + 5)
  have s9 := addLin_spec (w := []) (3 : Fin 16) 9 15 (by decide) (by decide) (by decide) 1 0 ρ8 0 (by simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h15])
  set ρ9 := setR ρ8 9 (ρ8 9 + 1 * ρ8 3 + 0)
  have s10 := addLin_spec (w := []) (0 : Fin 16) 9 15 (by decide) (by decide) (by decide) 3 7 ρ9 0 (by simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h15])
  set ρ10 := setR ρ9 9 (ρ9 9 + 3 * ρ9 0 + 7)
  have h10_regs : ρ10 4 = n + 2 ∧ ρ10 5 = p ∧ ρ10 6 = p + (n + 2) ∧
      ρ10 7 = p + 2 * (n + 2) ∧ ρ10 8 = p + 2 * (n + 2) + 1 ∧ ρ10 9 = p + 3 * (n + 2) + 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_same, setR_other,
        h0, h3, h4, h5, h6, h7, h8, h9] <;> omega
  have hkeep : ρ10 0 = n ∧ ρ10 1 = k ∧ ρ10 2 = Rb ∧ ρ10 3 = p ∧
      ρ10 10 = 0 ∧ ρ10 11 = 0 ∧ ρ10 12 = 0 ∧ ρ10 13 = 0 ∧ ρ10 14 = 0 ∧ ρ10 15 = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h0, h1, h2, h3, h10, h11, h12, h13, h14, h15]
  have hv : ρ0 0 = n ∧ ρ1 3 = p ∧ ρ2 3 = p ∧ ρ3 0 = n ∧ ρ4 3 = p ∧ ρ5 0 = n ∧
      ρ6 3 = p ∧ ρ7 0 = n ∧ ρ8 3 = p ∧ ρ9 0 = n := by
    refine ⟨h0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h0, h3]
  rcases hv with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9⟩
  have hrun := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5
    (runs_seq s6 (runs_seq s7 (runs_seq s8 (runs_seq s9 s10))))))))
  rw [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] at hrun
  refine ⟨ρ10, hkeep.1, hkeep.2.1, hkeep.2.2.1, hkeep.2.2.2.1, h10_regs.1, h10_regs.2.1,
    h10_regs.2.2.1, h10_regs.2.2.2.1, h10_regs.2.2.2.2.1, h10_regs.2.2.2.2.2,
    hkeep.2.2.2.2.1, hkeep.2.2.2.2.2.1, hkeep.2.2.2.2.2.2.1, hkeep.2.2.2.2.2.2.2.1,
    hkeep.2.2.2.2.2.2.2.2.1, hkeep.2.2.2.2.2.2.2.2.2, ?_⟩
  refine runs_mono (b' := 2000 * (n + 1) ^ 2 + 2000) ?_
    (by simpa [emitBodyGeqAddPrep, List.nil_append] using hrun)
  exact geqAddPrep_budget n p hp

private theorem fin16_ne {a b : Nat} (ha : a < 16) (hb : b < 16) (h : a ≠ b) :
    (⟨a, ha⟩ : Fin 16) ≠ ⟨b, hb⟩ := fun e => h (congrArg Fin.val e)

set_option maxRecDepth 8000 in
private theorem emitBodyGeqAdd_add (n p : Nat)
    (hp : p + divStepSize (n + 1) ≤ divTotal n) (ρ10 : Regs 15)
    (h4 : ρ10 4 = n + 2) (h5 : ρ10 5 = p) (h6 : ρ10 6 = p + (n + 2))
    (h7 : ρ10 7 = p + 2 * (n + 2)) (h8 : ρ10 8 = p + 2 * (n + 2) + 1)
    (h9 : ρ10 9 = p + 3 * (n + 2) + 1)
    (h11 : ρ10 11 = 0) (h12 : ρ10 12 = 0) (h13 : ρ10 13 = 0) (h14 : ρ10 14 = 0) :
    Runs [] (emitAddG 4 5 6 7 8 9 11 12 13 14) ρ10 0
      (setR (setR (setR (setR (setR (setR ρ10 5 (p + (n + 2)))
        6 (p + (n + 2) + (n + 2))) 7 (p + 2 * (n + 2) + (n + 2)))
        8 (p + 2 * (n + 2) + 1 + (n + 2))) 9 (p + 3 * (n + 2) + 1 + (n + 2))) 4 0)
      0 ((n + 2) * (384 * (p + (n + 2)) + 384 * (p + (n + 2) + (n + 2)) +
        600 * (p + 2 * (n + 2) + 1 + (n + 2)) + 288 * (p + 3 * (n + 2) + 1 + (n + 2)) + 320) + 2)
      (encodeQuantumGates (compile (divTotal n)
        (addG p (p + (n + 2)) (p + 2 * (n + 2)) (p + 3 * (n + 2) + 1) (n + 2)))) :=
  emitAddG_spec (m := divTotal n) (w := []) (4 : Fin 16) 5 6 7 8 9 11 12 13 14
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
    (n + 2) p (p + (n + 2)) (p + 2 * (n + 2)) (p + 3 * (n + 2) + 1)
    (by unfold divStepSize at hp; omega) (by unfold divStepSize at hp; omega)
    (by unfold divStepSize at hp; omega) (by unfold divStepSize at hp; omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    ρ10 0 h4 h5 h6 h7 h8 h9 h11 h12 h13 h14

private theorem emitBodyGeqAdd_clear (n k Rb p : Nat) (ρ10 : Regs 15)
    (h0 : ρ10 0 = n) (h1 : ρ10 1 = k) (h2 : ρ10 2 = Rb) (h3 : ρ10 3 = p)
    (h10 : ρ10 10 = 0) (h11 : ρ10 11 = 0) (h12 : ρ10 12 = 0) (h13 : ρ10 13 = 0)
    (h14 : ρ10 14 = 0) (h15 : ρ10 15 = 0) :
    let ρ11 := setR (setR (setR (setR (setR (setR ρ10 5 (p + (n + 2)))
      6 (p + (n + 2) + (n + 2))) 7 (p + 2 * (n + 2) + (n + 2)))
      8 (p + 2 * (n + 2) + 1 + (n + 2))) 9 (p + 3 * (n + 2) + 1 + (n + 2))) 4 0
    ∃ ρF, LoopRegs n k Rb p ρF ∧
      Runs [] emitBodyGeqAddClear ρ11 0 ρF 0
        (6 * (p + (n + 2)) + 2 +
          (6 * (p + (n + 2) + (n + 2)) + 2 +
            (6 * (p + 2 * (n + 2) + (n + 2)) + 2 +
              (6 * (p + 2 * (n + 2) + 1 + (n + 2)) + 2 +
                (6 * (p + 3 * (n + 2) + 1 + (n + 2)) + 2))))) [] := by
  intro ρ11
  have s12 := zeroReg_spec (w := []) (5 : Fin 16) (p + (n + 2)) ρ11 0
    (by simp [ρ11, setR_same, setR_other])
  set ρ12 := setR ρ11 5 0
  have s13 := zeroReg_spec (w := []) (6 : Fin 16) (p + (n + 2) + (n + 2)) ρ12 0
    (by simp [ρ12, ρ11, setR_same, setR_other])
  set ρ13 := setR ρ12 6 0
  have s14 := zeroReg_spec (w := []) (7 : Fin 16) (p + 2 * (n + 2) + (n + 2)) ρ13 0
    (by simp [ρ13, ρ12, ρ11, setR_same, setR_other])
  set ρ14 := setR ρ13 7 0
  have s15 := zeroReg_spec (w := []) (8 : Fin 16) (p + 2 * (n + 2) + 1 + (n + 2)) ρ14 0
    (by simp [ρ14, ρ13, ρ12, ρ11, setR_same, setR_other])
  set ρ15 := setR ρ14 8 0
  have s16 := zeroReg_spec (w := []) (9 : Fin 16) (p + 3 * (n + 2) + 1 + (n + 2)) ρ15 0
    (by simp [ρ15, ρ14, ρ13, ρ12, ρ11, setR_same, setR_other])
  set ρ16 := setR ρ15 9 0
  have hclean : LoopRegs n k Rb p ρ16 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [ρ16, ρ15, ρ14, ρ13, ρ12, ρ11, setR_other, h0]
    · simp [ρ16, ρ15, ρ14, ρ13, ρ12, ρ11, setR_other, h1]
    · simp [ρ16, ρ15, ρ14, ρ13, ρ12, ρ11, setR_other, h2]
    · simp [ρ16, ρ15, ρ14, ρ13, ρ12, ρ11, setR_other, h3]
    · simp [ρ16, ρ15, ρ14, ρ13, ρ12, ρ11, setR_same, setR_other]
    · simp [ρ16, ρ15, ρ14, ρ13, ρ12, ρ11, setR_same, setR_other]
    · simp [ρ16, ρ15, ρ14, ρ13, ρ12, ρ11, setR_same, setR_other]
    · simp [ρ16, ρ15, ρ14, ρ13, ρ12, ρ11, setR_same, setR_other]
    · simp [ρ16, ρ15, ρ14, ρ13, ρ12, ρ11, setR_same, setR_other]
    · simp [ρ16, ρ15, ρ14, ρ13, ρ12, ρ11, setR_same, setR_other]
    · simp [ρ16, ρ15, ρ14, ρ13, ρ12, ρ11, setR_other, h10]
    · simp [ρ16, ρ15, ρ14, ρ13, ρ12, ρ11, setR_other, h11]
    · simp [ρ16, ρ15, ρ14, ρ13, ρ12, ρ11, setR_other, h12]
    · simp [ρ16, ρ15, ρ14, ρ13, ρ12, ρ11, setR_other, h13]
    · simp [ρ16, ρ15, ρ14, ρ13, ρ12, ρ11, setR_other, h14]
    · simp [ρ16, ρ15, ρ14, ρ13, ρ12, ρ11, setR_other, h15]
  have hrun := runs_seq s12 (runs_seq s13 (runs_seq s14 (runs_seq s15 s16)))
  exact ⟨ρ16, hclean, by simpa [emitBodyGeqAddClear, List.nil_append] using hrun⟩

set_option maxRecDepth 8000 in
private theorem emitBodyGeqAdd_spec (n k Rb p : Nat) (ρ0 : Regs 15)
    (hc : LoopRegs n k Rb p ρ0)
    (hp : p + divStepSize (n + 1) ≤ divTotal n) :
    ∃ ρF, LoopRegs n k Rb p ρF ∧
      Runs [] emitBodyGeqAdd ρ0 0 ρF 0 (120000 * (n + 1) ^ 3 + 40000 * (n + 1) ^ 2 + 8000)
        (encodeQuantumGates (compile (divTotal n)
          (addG p (p + (n + 2)) (p + 2 * (n + 2)) (p + 3 * (n + 2) + 1) (n + 2)))) := by
  obtain ⟨ρ10, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, hprep⟩ :=
    emitBodyGeqAddPrep_spec n k Rb p ρ0 hc hp
  have s11 := emitBodyGeqAdd_add n p hp ρ10 h4 h5 h6 h7 h8 h9 h11 h12 h13 h14
  obtain ⟨ρF, hclean, hclear⟩ :=
    emitBodyGeqAdd_clear n k Rb p ρ10 h0 h1 h2 h3 h10 h11 h12 h13 h14 h15
  have hrun := runs_seq hprep (runs_seq s11 hclear)
  have hrun' := runs_mono (b' := 120000 * (n + 1) ^ 3 + 40000 * (n + 1) ^ 2 + 8000)
    (geqAdd_budget n p hp) hrun
  refine ⟨ρF, hclean, ?_⟩
  simpa [emitBodyGeqAdd, List.nil_append, List.append_nil] using hrun'

/-- Sub-step E1: load the 7 index/counter registers for `emitSelG`. -/
def emitBodySelPrep : Stmt 15 :=
  .seq (addLin 0 4 15 1 2)
  (.seq (addLin 0 5 15 1 2)
  (.seq (addLin 3 6 15 1 0)
  (.seq (addLin 0 6 15 3 6)
  (.seq (addLin 3 7 15 1 0)
  (.seq (addLin 0 7 15 3 7)
  (.seq (addLin 3 8 15 1 0)
  (.seq (addLin 3 9 15 1 0)
  (.seq (addLin 0 9 15 4 9)
  (.seq (addLin 3 10 15 1 0)
        (addLin 0 10 15 4 9))))))))))

/-- Sub-step E2: run `emitSelG` and zero scratch registers `r6..r10`. -/
def emitBodySelExec : Stmt 15 :=
  .seq (emitSelG 4 5 6 7 8 9 10 11 12 13 14)
  (.seq (zeroReg 6)
  (.seq (zeroReg 7)
  (.seq (zeroReg 8)
  (.seq (zeroReg 9)
        (zeroReg 10)))))

/-- Sub-step E: emit `selG (p + 3 * (n + 2)) (p + 3 * (n + 2) + 1) p (p + 4 * (n + 2) + 1) (n + 2)`. -/
def emitBodySel : Stmt 15 :=
  .seq emitBodySelPrep emitBodySelExec

private def SelReady (n k Rb p : Nat) (ρ : Regs 15) : Prop :=
  ρ 0 = n ∧ ρ 1 = k ∧ ρ 2 = Rb ∧ ρ 3 = p ∧
  ρ 4 = n + 2 ∧ ρ 5 = n + 2 ∧ ρ 6 = p + 3 * (n + 2) ∧
  ρ 7 = p + 3 * (n + 2) + 1 ∧ ρ 8 = p ∧
  ρ 9 = p + 4 * (n + 2) + 1 ∧ ρ 10 = p + 4 * (n + 2) + 1 ∧
  ρ 11 = 0 ∧ ρ 12 = 0 ∧ ρ 13 = 0 ∧ ρ 14 = 0 ∧ ρ 15 = 0

private theorem emitBodySelPrep_spec (n k Rb p : Nat) (ρ0 : Regs 15)
    (hc : LoopRegs n k Rb p ρ0)
    (hp : p + divStepSize (n + 1) ≤ divTotal n) :
    ∃ ρM, SelReady n k Rb p ρM ∧
      Runs [] emitBodySelPrep ρ0 0 ρM 0 (16000 * (n + 1) ^ 2 + 3000) [] := by
  rcases hc with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  have s1 := addLin_spec (w := []) (0 : Fin 16) 4 15 (by decide) (by decide) (by decide) 1 2 ρ0 0 h15
  set ρ1 := setR ρ0 4 (ρ0 4 + 1 * ρ0 0 + 2)
  have s2 := addLin_spec (w := []) (0 : Fin 16) 5 15 (by decide) (by decide) (by decide) 1 2 ρ1 0 (by simp [ρ1, setR_other, h15])
  set ρ2 := setR ρ1 5 (ρ1 5 + 1 * ρ1 0 + 2)
  have s3 := addLin_spec (w := []) (3 : Fin 16) 6 15 (by decide) (by decide) (by decide) 1 0 ρ2 0 (by simp [ρ2, ρ1, setR_other, h15])
  set ρ3 := setR ρ2 6 (ρ2 6 + 1 * ρ2 3 + 0)
  have s4 := addLin_spec (w := []) (0 : Fin 16) 6 15 (by decide) (by decide) (by decide) 3 6 ρ3 0 (by simp [ρ3, ρ2, ρ1, setR_other, h15])
  set ρ4 := setR ρ3 6 (ρ3 6 + 3 * ρ3 0 + 6)
  have s5 := addLin_spec (w := []) (3 : Fin 16) 7 15 (by decide) (by decide) (by decide) 1 0 ρ4 0 (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, h15])
  set ρ5 := setR ρ4 7 (ρ4 7 + 1 * ρ4 3 + 0)
  have s6 := addLin_spec (w := []) (0 : Fin 16) 7 15 (by decide) (by decide) (by decide) 3 7 ρ5 0 (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h15])
  set ρ6 := setR ρ5 7 (ρ5 7 + 3 * ρ5 0 + 7)
  have s7 := addLin_spec (w := []) (3 : Fin 16) 8 15 (by decide) (by decide) (by decide) 1 0 ρ6 0 (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h15])
  set ρ7 := setR ρ6 8 (ρ6 8 + 1 * ρ6 3 + 0)
  have s8 := addLin_spec (w := []) (3 : Fin 16) 9 15 (by decide) (by decide) (by decide) 1 0 ρ7 0 (by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h15])
  set ρ8 := setR ρ7 9 (ρ7 9 + 1 * ρ7 3 + 0)
  have s9 := addLin_spec (w := []) (0 : Fin 16) 9 15 (by decide) (by decide) (by decide) 4 9 ρ8 0 (by simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h15])
  set ρ9 := setR ρ8 9 (ρ8 9 + 4 * ρ8 0 + 9)
  have s10 := addLin_spec (w := []) (3 : Fin 16) 10 15 (by decide) (by decide) (by decide) 1 0 ρ9 0 (by simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h15])
  set ρ10 := setR ρ9 10 (ρ9 10 + 1 * ρ9 3 + 0)
  have s11 := addLin_spec (w := []) (0 : Fin 16) 10 15 (by decide) (by decide) (by decide) 4 9 ρ10 0 (by simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h15])
  set ρ11 := setR ρ10 10 (ρ10 10 + 4 * ρ10 0 + 9)
  have hready : SelReady n k Rb p ρ11 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_same, setR_other,
        h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15] <;> omega
  have hv : ρ0 0 = n ∧ ρ1 0 = n ∧ ρ2 3 = p ∧ ρ3 0 = n ∧ ρ4 3 = p ∧ ρ5 0 = n ∧
      ρ6 3 = p ∧ ρ7 3 = p ∧ ρ8 0 = n ∧ ρ9 3 = p ∧ ρ10 0 = n := by
    refine ⟨h0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h0, h3]
  rcases hv with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10⟩
  rw [v0] at s1; rw [v1] at s2; rw [v2] at s3; rw [v3] at s4; rw [v4] at s5
  rw [v5] at s6; rw [v6] at s7; rw [v7] at s8; rw [v8] at s9; rw [v9] at s10; rw [v10] at s11
  have hMle := divTotal_le n
  have hple : p ≤ 20 * (n + 1) ^ 2 := by unfold divStepSize at hp; omega
  have hnle : n + 1 ≤ (n + 1) ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
  have hrun := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5
    (runs_seq s6 (runs_seq s7 (runs_seq s8 (runs_seq s9 (runs_seq s10 s11)))))))))
  have hrun' := runs_mono (b' := 16000 * (n + 1) ^ 2 + 3000) (by omega) hrun
  exact ⟨ρ11, hready, by simpa only [emitBodySelPrep, List.nil_append] using hrun'⟩

set_option maxRecDepth 8000 in
private theorem selExec_budget (n p : Nat)
    (hp : p + divStepSize (n + 1) ≤ divTotal n) :
    60000 * (n + 1) ^ 3 + 20000 * (n + 1) ^ 2 + 4000 ≥
      ((n + 2) * (192 * (p + 3 * (n + 2)) + 96 * (p + 3 * (n + 2) + 1 + (n + 2)) +
        96 * (p + (n + 2)) + 192 * (p + 4 * (n + 2) + 1 + (n + 2)) + 74) +
        192 * (p + 3 * (n + 2)) + 50) +
      (6 * (p + 3 * (n + 2)) + 2 +
        (6 * (p + 3 * (n + 2) + 1 + (n + 2)) + 2 +
          (6 * (p + (n + 2)) + 2 +
            (6 * (p + 4 * (n + 2) + 1 + (n + 2)) + 2 +
              (6 * (p + 4 * (n + 2) + 1 + (n + 2)) + 2))))) := by
  have hMle := divTotal_le n
  have hple : p ≤ 20 * (n + 1) ^ 2 := by unfold divStepSize at hp; omega
  have hnle : n + 1 ≤ (n + 1) ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
  have hsq : 1 ≤ (n + 1) ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos n)
  have ha : 192 * (p + 3 * (n + 2)) + 96 * (p + 3 * (n + 2) + 1 + (n + 2)) +
      96 * (p + (n + 2)) + 192 * (p + 4 * (n + 2) + 1 + (n + 2)) + 74 ≤ 30000 * (n + 1) ^ 2 := by omega
  have hprod : (n + 2) * (192 * (p + 3 * (n + 2)) + 96 * (p + 3 * (n + 2) + 1 + (n + 2)) +
      96 * (p + (n + 2)) + 192 * (p + 4 * (n + 2) + 1 + (n + 2)) + 74) ≤ 60000 * (n + 1) ^ 3 := by
    calc _ ≤ (2 * (n + 1)) * (30000 * (n + 1) ^ 2) := Nat.mul_le_mul (by omega) ha
      _ = (2 * 30000) * ((n + 1) ^ 2 * (n + 1)) := by ac_rfl
      _ = 60000 * (n + 1) ^ 3 := by rw [← Nat.pow_succ]
  have htail :
      (192 * (p + 3 * (n + 2)) + 50) +
        (6 * (p + 3 * (n + 2)) + 2 +
          (6 * (p + 3 * (n + 2) + 1 + (n + 2)) + 2 +
            (6 * (p + (n + 2)) + 2 +
              (6 * (p + 4 * (n + 2) + 1 + (n + 2)) + 2 +
                (6 * (p + 4 * (n + 2) + 1 + (n + 2)) + 2))))) ≤
        20000 * (n + 1) ^ 2 + 4000 := by omega
  have hsum := Nat.add_le_add hprod htail
  have hL :
      ((n + 2) * (192 * (p + 3 * (n + 2)) + 96 * (p + 3 * (n + 2) + 1 + (n + 2)) +
        96 * (p + (n + 2)) + 192 * (p + 4 * (n + 2) + 1 + (n + 2)) + 74) +
        192 * (p + 3 * (n + 2)) + 50) +
      (6 * (p + 3 * (n + 2)) + 2 +
        (6 * (p + 3 * (n + 2) + 1 + (n + 2)) + 2 +
          (6 * (p + (n + 2)) + 2 +
            (6 * (p + 4 * (n + 2) + 1 + (n + 2)) + 2 +
              (6 * (p + 4 * (n + 2) + 1 + (n + 2)) + 2))))) =
      (n + 2) * (192 * (p + 3 * (n + 2)) + 96 * (p + 3 * (n + 2) + 1 + (n + 2)) +
        96 * (p + (n + 2)) + 192 * (p + 4 * (n + 2) + 1 + (n + 2)) + 74) +
      ((192 * (p + 3 * (n + 2)) + 50) +
        (6 * (p + 3 * (n + 2)) + 2 +
          (6 * (p + 3 * (n + 2) + 1 + (n + 2)) + 2 +
            (6 * (p + (n + 2)) + 2 +
              (6 * (p + 4 * (n + 2) + 1 + (n + 2)) + 2 +
                (6 * (p + 4 * (n + 2) + 1 + (n + 2)) + 2)))))) := by
    simp only [Nat.add_assoc]
  have hR :
      60000 * (n + 1) ^ 3 + 20000 * (n + 1) ^ 2 + 4000 =
      60000 * (n + 1) ^ 3 + (20000 * (n + 1) ^ 2 + 4000) := by
    simp only [Nat.add_assoc]
  change _ ≤ _
  rw [hR, hL]
  exact hsum

set_option maxRecDepth 8000 in
private theorem emitBodySelExec_sel (n p : Nat)
    (hp : p + divStepSize (n + 1) ≤ divTotal n) (ρM : Regs 15)
    (h4 : ρM 4 = n + 2) (h5 : ρM 5 = n + 2) (h6 : ρM 6 = p + 3 * (n + 2))
    (h7 : ρM 7 = p + 3 * (n + 2) + 1) (h8 : ρM 8 = p)
    (h9 : ρM 9 = p + 4 * (n + 2) + 1) (h10 : ρM 10 = p + 4 * (n + 2) + 1)
    (h11 : ρM 11 = 0) (h12 : ρM 12 = 0) (h13 : ρM 13 = 0) (h14 : ρM 14 = 0) :
    Runs [] (emitSelG 4 5 6 7 8 9 10 11 12 13 14) ρM 0
      (setR (setR (setR (setR (setR (setR ρM 7 (p + 3 * (n + 2) + 1 + (n + 2)))
        9 (p + 4 * (n + 2) + 1 + (n + 2))) 4 0) 8 (p + (n + 2))) 10 (p + 4 * (n + 2) + 1 + (n + 2))) 5 0)
      0 ((n + 2) * (192 * (p + 3 * (n + 2)) + 96 * (p + 3 * (n + 2) + 1 + (n + 2)) +
        96 * (p + (n + 2)) + 192 * (p + 4 * (n + 2) + 1 + (n + 2)) + 74) +
        192 * (p + 3 * (n + 2)) + 50)
      (encodeQuantumGates (compile (divTotal n)
        (selG (p + 3 * (n + 2)) (p + 3 * (n + 2) + 1) p (p + 4 * (n + 2) + 1) (n + 2)))) :=
  emitSelG_spec (m := divTotal n) (w := []) (4 : Fin 16) 5 6 7 8 9 10 11 12 13 14
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (n + 2) (p + 3 * (n + 2)) (p + 3 * (n + 2) + 1) p (p + 4 * (n + 2) + 1)
    (by unfold divStepSize at hp; omega) (by unfold divStepSize at hp; omega)
    (by unfold divStepSize at hp; omega) (by unfold divStepSize at hp; omega)
    (by omega) (by omega) (by omega)
    ρM 0 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14

private def emitBodySelClear : Stmt 15 :=
  .seq (zeroReg 6) (.seq (zeroReg 7) (.seq (zeroReg 8) (.seq (zeroReg 9) (zeroReg 10))))

private theorem emitBodySelExec_clear (n k Rb p : Nat) (ρM : Regs 15)
    (h0 : ρM 0 = n) (h1 : ρM 1 = k) (h2 : ρM 2 = Rb) (h3 : ρM 3 = p)
    (h6 : ρM 6 = p + 3 * (n + 2))
    (h11 : ρM 11 = 0) (h12 : ρM 12 = 0) (h13 : ρM 13 = 0) (h14 : ρM 14 = 0) (h15 : ρM 15 = 0) :
    let ρ12 := setR (setR (setR (setR (setR (setR ρM 7 (p + 3 * (n + 2) + 1 + (n + 2)))
      9 (p + 4 * (n + 2) + 1 + (n + 2))) 4 0) 8 (p + (n + 2))) 10 (p + 4 * (n + 2) + 1 + (n + 2))) 5 0
    ∃ ρF, LoopRegs n k Rb p ρF ∧
      Runs [] emitBodySelClear ρ12 0 ρF 0
        (6 * (p + 3 * (n + 2)) + 2 +
          (6 * (p + 3 * (n + 2) + 1 + (n + 2)) + 2 +
            (6 * (p + (n + 2)) + 2 +
              (6 * (p + 4 * (n + 2) + 1 + (n + 2)) + 2 +
                (6 * (p + 4 * (n + 2) + 1 + (n + 2)) + 2))))) [] := by
  intro ρ12
  have s13 := zeroReg_spec (w := []) (6 : Fin 16) (p + 3 * (n + 2)) ρ12 0
    (by simp [ρ12, setR_other, h6])
  set ρ13 := setR ρ12 6 0
  have s14 := zeroReg_spec (w := []) (7 : Fin 16) (p + 3 * (n + 2) + 1 + (n + 2)) ρ13 0
    (by simp [ρ13, ρ12, setR_same, setR_other])
  set ρ14 := setR ρ13 7 0
  have s15 := zeroReg_spec (w := []) (8 : Fin 16) (p + (n + 2)) ρ14 0
    (by simp [ρ14, ρ13, ρ12, setR_same, setR_other])
  set ρ15 := setR ρ14 8 0
  have s16 := zeroReg_spec (w := []) (9 : Fin 16) (p + 4 * (n + 2) + 1 + (n + 2)) ρ15 0
    (by simp [ρ15, ρ14, ρ13, ρ12, setR_same, setR_other])
  set ρ17 := setR ρ15 9 0
  have s17 := zeroReg_spec (w := []) (10 : Fin 16) (p + 4 * (n + 2) + 1 + (n + 2)) ρ17 0
    (by simp [ρ17, ρ15, ρ14, ρ13, ρ12, setR_same, setR_other])
  set ρ18 := setR ρ17 10 0
  have hclean : LoopRegs n k Rb p ρ18 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [ρ18, ρ17, ρ15, ρ14, ρ13, ρ12, setR_same, setR_other,
        h0, h1, h2, h3, h11, h12, h13, h14, h15]
  have hrun := runs_seq s13 (runs_seq s14 (runs_seq s15 (runs_seq s16 s17)))
  exact ⟨ρ18, hclean, by simpa [emitBodySelClear, List.nil_append] using hrun⟩

private theorem emitBodySelExec_spec (n k Rb p : Nat) (ρM : Regs 15)
    (hr : SelReady n k Rb p ρM)
    (hp : p + divStepSize (n + 1) ≤ divTotal n) :
    ∃ ρF, LoopRegs n k Rb p ρF ∧
      Runs [] emitBodySelExec ρM 0 ρF 0 (60000 * (n + 1) ^ 3 + 20000 * (n + 1) ^ 2 + 4000)
        (encodeQuantumGates (compile (divTotal n)
          (selG (p + 3 * (n + 2)) (p + 3 * (n + 2) + 1) p (p + 4 * (n + 2) + 1) (n + 2)))) := by
  rcases hr with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  have s12 := emitBodySelExec_sel n p hp ρM h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  obtain ⟨ρF, hclean, hclear⟩ :=
    emitBodySelExec_clear n k Rb p ρM h0 h1 h2 h3 h6 h11 h12 h13 h14 h15
  have hrun := runs_seq s12 hclear
  have hrun' := runs_mono (b' := 60000 * (n + 1) ^ 3 + 20000 * (n + 1) ^ 2 + 4000)
    (selExec_budget n p hp) hrun
  exact ⟨ρF, hclean, by simpa only [emitBodySelExec, emitBodySelClear, List.append_nil] using hrun'⟩

private theorem emitBodySel_spec (n k Rb p : Nat) (ρ0 : Regs 15)
    (hc : LoopRegs n k Rb p ρ0)
    (hp : p + divStepSize (n + 1) ≤ divTotal n) :
    ∃ ρF, LoopRegs n k Rb p ρF ∧
      Runs [] emitBodySel ρ0 0 ρF 0 (60000 * (n + 1) ^ 3 + 40000 * (n + 1) ^ 2 + 8000)
        (encodeQuantumGates (compile (divTotal n)
          (selG (p + 3 * (n + 2)) (p + 3 * (n + 2) + 1) p (p + 4 * (n + 2) + 1) (n + 2)))) := by
  obtain ⟨ρM, hr, h1⟩ := emitBodySelPrep_spec n k Rb p ρ0 hc hp
  obtain ⟨ρF, hcF, h2⟩ := emitBodySelExec_spec n k Rb p ρM hr hp
  have hrun := runs_mono (b' := 60000 * (n + 1) ^ 3 + 40000 * (n + 1) ^ 2 + 8000) (by omega)
    (runs_seq h1 h2)
  exact ⟨ρF, hcF, by simpa only [emitBodySel, List.nil_append] using hrun⟩

/-- Sub-step F: emit `[AG.cx (p + 3 * (n + 2)) (3 * n + 5 + k)]` and advance
    `r2 := p + 4 * (n + 2) + 1` and `r3 := p + divStepSize (n + 1)`. -/
def emitBodyQbitAndAdvance : Stmt 15 :=
  .seq (addLin 3 4 15 1 0)
  (.seq (addLin 0 4 15 3 6)           -- r4 := p + 3 * (n + 2)
  (.seq (addLin 0 5 15 3 5)
  (.seq (addLin 1 5 15 1 0)           -- r5 := 3 * n + 5 + k = Qb + k
  (.seq (emitQCNOT 4 5 11 12 13 14)
  (.seq (zeroReg 4)
  (.seq (zeroReg 5)
  (.seq (zeroReg 2)
  (.seq (addLin 3 2 15 1 0)
  (.seq (addLin 0 2 15 4 9)           -- r2 := p + 4 * (n + 2) + 1
        (addLin 0 3 15 5 11)))))))))) -- r3 := p + divStepSize (n + 1)

private theorem emitBodyQbitAndAdvance_spec (n k Rb p : Nat) (ρ0 : Regs 15)
    (hc : LoopRegs n k Rb p ρ0)
    (hk : k ≤ n) (hRb : Rb + (n + 2) ≤ divTotal n) (hp : p + divStepSize (n + 1) ≤ divTotal n)
    (hp_lo : 4 * n + 6 ≤ p) :
    ∃ ρF, LoopRegs n k (p + 4 * (n + 2) + 1) (p + divStepSize (n + 1)) ρF ∧
      Runs [] emitBodyQbitAndAdvance ρ0 0 ρF 0 (20000 * (n + 1) ^ 2 + 4000)
        (encodeQuantumGates (compile (divTotal n) [AG.cx (p + 3 * (n + 2)) (3 * n + 5 + k)])) := by
  rcases hc with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  have hM : divTotal n = 5 * n ^ 2 + 20 * n + 17 := rfl
  have s1 := addLin_spec (w := []) (3 : Fin 16) 4 15 (by decide) (by decide) (by decide) 1 0 ρ0 0 h15
  set ρ1 := setR ρ0 4 (ρ0 4 + 1 * ρ0 3 + 0)
  have s2 := addLin_spec (w := []) (0 : Fin 16) 4 15 (by decide) (by decide) (by decide) 3 6 ρ1 0 (by simp [ρ1, setR_other, h15])
  set ρ2 := setR ρ1 4 (ρ1 4 + 3 * ρ1 0 + 6)
  have s3 := addLin_spec (w := []) (0 : Fin 16) 5 15 (by decide) (by decide) (by decide) 3 5 ρ2 0 (by simp [ρ2, ρ1, setR_other, h15])
  set ρ3 := setR ρ2 5 (ρ2 5 + 3 * ρ2 0 + 5)
  have s4 := addLin_spec (w := []) (1 : Fin 16) 5 15 (by decide) (by decide) (by decide) 1 0 ρ3 0 (by simp [ρ3, ρ2, ρ1, setR_other, h15])
  set ρ4 := setR ρ3 5 (ρ3 5 + 1 * ρ3 1 + 0)
  have h44 : ρ4 4 = p + 3 * (n + 2) := by simp [ρ4, ρ3, ρ2, ρ1, setR_same, setR_other, h0, h3, h4]; omega
  have h45 : ρ4 5 = 3 * n + 5 + k := by simp [ρ4, ρ3, ρ2, ρ1, setR_same, setR_other, h0, h1, h5]
  have hlt1 : p + 3 * (n + 2) < divTotal n := by unfold divStepSize at hp; omega
  have hlt2 : 3 * n + 5 + k < divTotal n := by omega
  have s5 := emitQCNOT_spec (m := divTotal n) (w := []) (4 : Fin 16) 5 11 12 13 14
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ4 0
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, h11]) (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, h12])
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, h13]) (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, h14])
    ⟨p + 3 * (n + 2), hlt1⟩ ⟨3 * n + 5 + k, hlt2⟩
    (by intro e; have := congrArg Fin.val e; dsimp at this; omega) h44 h45
  have s6 := zeroReg_spec (w := []) (4 : Fin 16) (p + 3 * (n + 2)) ρ4 0 h44
  set ρ5 := setR ρ4 4 0
  have s7 := zeroReg_spec (w := []) (5 : Fin 16) (3 * n + 5 + k) ρ5 0 (by simp [ρ5, setR_other, h45])
  set ρ6 := setR ρ5 5 0
  have s8 := zeroReg_spec (w := []) (2 : Fin 16) Rb ρ6 0 (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h2])
  set ρ7 := setR ρ6 2 0
  have s9 := addLin_spec (w := []) (3 : Fin 16) 2 15 (by decide) (by decide) (by decide) 1 0 ρ7 0
    (by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h15])
  set ρ8 := setR ρ7 2 (ρ7 2 + 1 * ρ7 3 + 0)
  have s10 := addLin_spec (w := []) (0 : Fin 16) 2 15 (by decide) (by decide) (by decide) 4 9 ρ8 0
    (by simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h15])
  set ρ9 := setR ρ8 2 (ρ8 2 + 4 * ρ8 0 + 9)
  have s11 := addLin_spec (w := []) (0 : Fin 16) 3 15 (by decide) (by decide) (by decide) 5 11 ρ9 0
    (by simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h15])
  set ρ10 := setR ρ9 3 (ρ9 3 + 5 * ρ9 0 + 11)
  have hrun := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5
    (runs_seq s6 (runs_seq s7 (runs_seq s8 (runs_seq s9 (runs_seq s10 s11)))))))))
  have hclean : LoopRegs n k (p + 4 * (n + 2) + 1) (p + divStepSize (n + 1)) ρ10 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_same, setR_other, divStepSize,
        h0, h1, h3, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15] <;> omega
  have hv : ρ0 3 = p ∧ ρ1 0 = n ∧ ρ2 0 = n ∧ ρ3 1 = k ∧ ρ7 3 = p ∧ ρ8 0 = n ∧ ρ9 0 = n := by
    refine ⟨h3, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h0, h1, h3]
  rcases hv with ⟨v0, v1, v2, v3, v4, v5, v6⟩
  rw [v0, v1, v2, v3, v4, v5, v6] at hrun
  have hMle := divTotal_le n
  have hple : p ≤ 20 * (n + 1) ^ 2 := by unfold divStepSize at hp; omega
  have hRble : Rb ≤ 20 * (n + 1) ^ 2 := by omega
  have hnle : n + 1 ≤ (n + 1) ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
  have hne12 : (⟨p + 3 * (n + 2), hlt1⟩ : Fin (divTotal n)) ≠ ⟨3 * n + 5 + k, hlt2⟩ := by intro e; have := congrArg Fin.val e; dsimp at this; omega
  have hout : encodeQuantumGate (QGate.cnot ⟨p + 3 * (n + 2), hlt1⟩ ⟨3 * n + 5 + k, hlt2⟩ hne12) =
      encodeQuantumGates (compile (divTotal n) [AG.cx (p + 3 * (n + 2)) (3 * n + 5 + k)]) := by
    rw [encodeQuantumGates_compile_cx hlt1 hlt2 (by omega)]
    simp [compile, encodeQuantumGates]
  have hrun' := runs_mono (b' := 20000 * (n + 1) ^ 2 + 4000) (by omega) hrun
  exact ⟨ρ10, hclean, by simpa [emitBodyQbitAndAdvance, hout] using hrun'⟩

/-! ## 6. Full `.whileNZ 1` Division Loop (`emitDivLoop`) and `divFamily_pUniform` -/

/-- One full iteration of `divLoopG`: decrement `r1`, emit `divStepG` + quotient CNOT, advance `Rb, p`. -/
def emitDivLoopBody : Stmt 15 :=
  .seq (.dec 1)
  (.seq emitBodyPre
  (.seq emitBodyGeqCopy
  (.seq emitBodyGeqNotX
  (.seq emitBodyGeqAdd
  (.seq emitBodySel emitBodyQbitAndAdvance)))))

/-- Full `divLoopG` emitter: `.whileNZ 1 emitDivLoopBody`. -/
def emitDivLoop : Stmt 15 := .whileNZ 1 emitDivLoopBody

/-- Per-iteration step budget for `emitDivLoopBody`. -/
def divIterBudget (n : Nat) : Nat :=
  220000 * (n + 1) ^ 3 + 170000 * (n + 1) ^ 2 + 40000

private theorem emitDivLoop_spec (n : Nat) :
    ∀ (m Rb p : Nat) (ρ0 : Regs 15),
      LoopRegs n m Rb p ρ0 →
      m ≤ n + 1 →
      Rb + (n + 2) ≤ p →
      4 * n + 6 ≤ p →
      p + m * divStepSize (n + 1) ≤ divTotal n →
      ∃ ρF,
        Runs [] emitDivLoop ρ0 0 ρF 0 (m * (divIterBudget n + 6) + 2)
          (encodeQuantumGates (compile (divTotal n)
            (divLoopG 0 (n + 1) (3 * n + 5) (n + 1) m Rb p)))
  | 0, Rb, p, ρ0, hc, _, _, _, _ => by
    refine ⟨ρ0, ⟨2, by omega, ?_⟩⟩
    simpa [emitDivLoop, divLoopG, compile, encodeQuantumGates] using Exec.whileZ (w := []) hc.2.1
  | m + 1, Rb, p, ρ0, hc, hm, hRb_p, hp_lo, hp => by
    have hmul : (m + 1) * divStepSize (n + 1) = m * divStepSize (n + 1) + divStepSize (n + 1) := by
      rw [Nat.add_mul, Nat.one_mul]
    have hp1 : p + divStepSize (n + 1) ≤ divTotal n := by omega
    have hRb : Rb + (n + 2) ≤ divTotal n := by unfold divStepSize at hp1; omega
    have hdec := runs_dec (w := []) (1 : Fin 16) ρ0 0
    set ρ1 := setR ρ0 1 (ρ0 1 - 1)
    have hc1 : LoopRegs n m Rb p ρ1 := by
      rcases hc with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [ρ1, setR_same, setR_other, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
    obtain ⟨ρ2, hc2, sPre⟩ := emitBodyPre_spec n m Rb p ρ1 hc1 (by omega) hRb hp1 (by omega) (Or.inl (by omega))
    obtain ⟨ρ3, hc3, sGeqC⟩ := emitBodyGeqCopy_spec n m Rb p ρ2 hc2 hp1 (by omega)
    obtain ⟨ρ4, hc4, sGeqNX⟩ := emitBodyGeqNotX_spec n m Rb p ρ3 hc3 hp1
    obtain ⟨ρ5, hc5, sGeqA⟩ := emitBodyGeqAdd_spec n m Rb p ρ4 hc4 hp1
    obtain ⟨ρ6, hc6, sSel⟩ := emitBodySel_spec n m Rb p ρ5 hc5 hp1
    obtain ⟨ρ7, hc7, sAdv⟩ := emitBodyQbitAndAdvance_spec n m Rb p ρ6 hc6 (by omega) hRb hp1 hp_lo
    have hbody := runs_seq hdec (runs_seq sPre (runs_seq sGeqC
      (runs_seq sGeqNX (runs_seq sGeqA (runs_seq sSel sAdv)))))
    have hRb_p' : p + 4 * (n + 2) + 1 + (n + 2) ≤ p + divStepSize (n + 1) := by
      unfold divStepSize; omega
    have hp_lo' : 4 * n + 6 ≤ p + divStepSize (n + 1) := by omega
    have hp' : p + divStepSize (n + 1) + m * divStepSize (n + 1) ≤ divTotal n := by omega
    obtain ⟨ρF, ih⟩ := emitDivLoop_spec n m (p + 4 * (n + 2) + 1) (p + divStepSize (n + 1)) ρ7
      hc7 (by omega) hRb_p' hp_lo' hp'
    obtain ⟨c1, hc1_le, he1⟩ := hbody
    obtain ⟨c2, hc2_le, he2⟩ := ih
    have hout :
        ([] ++ (encodeQuantumGates (compile (divTotal n) ([AG.cx m p] ++ copyG Rb (p + 1) (n + 1))) ++
          (encodeQuantumGates (compile (divTotal n) (copyG (n + 1) (p + (n + 2)) (n + 2))) ++
          (encodeQuantumGates (compile (divTotal n) (notG (p + (n + 2)) (n + 2) ++ [AG.x (p + 2 * (n + 2))])) ++
          (encodeQuantumGates (compile (divTotal n) (addG p (p + (n + 2)) (p + 2 * (n + 2)) (p + 3 * (n + 2) + 1) (n + 2))) ++
          (encodeQuantumGates (compile (divTotal n) (selG (p + 3 * (n + 2)) (p + 3 * (n + 2) + 1) p (p + 4 * (n + 2) + 1) (n + 2))) ++
           encodeQuantumGates (compile (divTotal n) [AG.cx (p + 3 * (n + 2)) (3 * n + 5 + m)]))))))) ++
        encodeQuantumGates (compile (divTotal n)
          (divLoopG 0 (n + 1) (3 * n + 5) (n + 1) m (p + 4 * (n + 2) + 1) (p + divStepSize (n + 1)))) =
        encodeQuantumGates (compile (divTotal n)
          (divLoopG 0 (n + 1) (3 * n + 5) (n + 1) (m + 1) Rb p)) := by
      simp only [List.nil_append, divLoopG, divStepG, geqG, Nat.zero_add]
      have ha1 : p + (n + 1 + 1) = p + (n + 2) := by omega
      have ha2 : p + (n + 1 + 1) + (n + 1 + 1) = p + 2 * (n + 2) := by omega
      have ha3 : p + (n + 1 + 1) + 2 * (n + 1 + 1) + 1 = p + 3 * (n + 2) + 1 := by omega
      have ha4 : p + 3 * (n + 1 + 1) = p + 3 * (n + 2) := by omega
      have ha5 : p + 3 * (n + 1 + 1) + 1 = p + 3 * (n + 2) + 1 := by omega
      have ha6 : p + 4 * (n + 1 + 1) + 1 = p + 4 * (n + 2) + 1 := by omega
      have ha7 : n + 1 + 1 = n + 2 := by omega
      rw [ha1, ha2, ha3, ha4, ha5, ha6, ha7]
      repeat rw [compile_append]
      repeat rw [encodeQuantumGates_append]
      simp only [List.append_assoc]
    have hbud : (m + 1) * (divIterBudget n + 6) + 2 =
        m * (divIterBudget n + 6) + 2 + (divIterBudget n + 6) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    refine ⟨ρF, ⟨c1 + c2 + 4, by unfold divIterBudget at *; omega, ?_⟩⟩
    have hw := Exec.whileS (by rw [hc.2.1]; omega : ρ0 1 ≠ 0) he1 he2
    rw [hout] at hw
    exact hw

/-- Complete `RM.Stmt 15` emitter for the full `divG` circuit family `divFamily`. -/
def emitDivFamily : Stmt 15 :=
  .seq emitDivHeaderInit emitDivLoop

/-- **PROVED (zero `sorry`).** The full `m = n + 1`-step restoring-division circuit family
    `divFamily` (`Stage4Div.divG 0 (n + 1) (n + 1) (n + 1) (2 * n + 3)`, `O(n ^ 2)` qubits)
    is polynomial-time uniform (`PUniformQuantum divFamily`) in `O(n ^ 4)` RM steps. -/
theorem divFamily_pUniform : PUniformQuantum divFamily := by
  unfold PUniformQuantum
  refine polyTime_of_rm emitDivFamily
    (fun n => encodeQuantumCircuit (divFamily n))
    (fun n => 250000 * (n + 1) ^ 4 + 200000 * (n + 1) ^ 3 + 50000 * (n + 1) ^ 2 + 60000 * (n + 1) + 2000)
    (by
      refine ⟨600000, 4, fun n => ?_⟩
      have h1 : n + 1 ≤ (n + 1) ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
      have h2 : (n + 1) ^ 2 ≤ (n + 1) ^ 3 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
      have h3 : (n + 1) ^ 3 ≤ (n + 1) ^ 4 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
      have h0 : 1 ≤ (n + 1) ^ 4 := Nat.one_le_pow _ _ (Nat.succ_pos n)
      dsimp only; omega)
    (fun n => by
      obtain ⟨ρ1, hc1, hHdr⟩ := emitDivHeaderInit_spec n
      have hRb_p0 : (2 * n + 3) + (n + 2) ≤ 4 * n + 6 := by omega
      have hp0 : (4 * n + 6) + (n + 1) * divStepSize (n + 1) ≤ divTotal n := by
        have hsz := divSize_inst n
        unfold divSize at hsz; omega
      obtain ⟨ρF, hLoop⟩ := emitDivLoop_spec n (n + 1) (2 * n + 3) (4 * n + 6) ρ1
        hc1 (Nat.le_refl _) hRb_p0 (Nat.le_refl _) hp0
      have htot := runs_seq hHdr hLoop
      have heq : encodeHeader (divAnc n) (divOut n) ++
          encodeQuantumGates (compile (divTotal n)
            (divLoopG 0 (n + 1) (3 * n + 5) (n + 1) (n + 1) (2 * n + 3) (4 * n + 6))) =
          encodeQuantumCircuit (divFamily n) := by
        have htot_eq : n + divAnc n = divTotal n := divTotal_eq n
        have hdiv : divG 0 (n + 1) (n + 1) (n + 1) (2 * n + 3) =
            divLoopG 0 (n + 1) (3 * n + 5) (n + 1) (n + 1) (2 * n + 3) (4 * n + 6) := by
          unfold divG
          have hq : 2 * n + 3 + (n + 1 + 1) = 3 * n + 5 := by omega
          have hp : 3 * n + 5 + (n + 1) = 4 * n + 6 := by omega
          rw [hq, hp]
        have hgates : encodeQuantumGates (compile (divTotal n)
            (divLoopG 0 (n + 1) (3 * n + 5) (n + 1) (n + 1) (2 * n + 3) (4 * n + 6))) =
            encodeQuantumGates (compile (n + divAnc n) (divG 0 (n + 1) (n + 1) (n + 1) (2 * n + 3))) := by
          rw [hdiv, htot_eq]
        unfold encodeQuantumCircuit divFamily
        dsimp only
        rw [hgates]
      have hstep_le : (n + 1) * (divIterBudget n + 6) ≤
          220000 * (n + 1) ^ 4 + 170000 * (n + 1) ^ 3 + 40006 * (n + 1) := by
        unfold divIterBudget
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
        have ha : (n + 1) * (220000 * (n + 1) ^ 3) = 220000 * (n + 1) ^ 4 := by
          calc (n + 1) * (220000 * (n + 1) ^ 3) = 220000 * ((n + 1) ^ 3 * (n + 1)) := by ac_rfl
            _ = 220000 * (n + 1) ^ 4 := by rw [← Nat.pow_succ]
        have hb : (n + 1) * (170000 * (n + 1) ^ 2) = 170000 * (n + 1) ^ 3 := by
          calc (n + 1) * (170000 * (n + 1) ^ 2) = 170000 * ((n + 1) ^ 2 * (n + 1)) := by ac_rfl
            _ = 170000 * (n + 1) ^ 3 := by rw [← Nat.pow_succ]
        rw [ha, hb]; omega
      refine ⟨ρF, 0, ?_⟩
      rw [heq] at htot
      exact runs_mono (by omega) htot)

end PvsBQP.Stage4.RMEmitDivFull
