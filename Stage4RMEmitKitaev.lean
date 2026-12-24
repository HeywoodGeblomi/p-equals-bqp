/-
  Stage4RMEmitKitaev.lean — State-Preserving RM Emitters for `kitaevDecodeG` (Forward & Reverse)

  Provides `emitKitaevDecodeAt37` and `emitKitaevDecodeRevAt37` on `Stmt 37` (38 registers):
  - Registers `0..25`: lifted `Stmt 25` block (zero on entry/exit of top-level `37`-emitters;
    within `0..25`, `0..13` hold local arguments and `14..25` are `ZeroFrom 14` scratch)
  - Registers `26..31`: outer parameters `(osBase, cBase, S, L, cw, p)` (read-only)
  - Registers `32..37`: outer loop / scratch (zero on entry/exit)

  Zero `sorry`, zero `admit`, zero `native_decide`.
-/
import Stage4KitaevDecodeAG
import Stage4RMEmitGcd

namespace PvsBQP.Stage4.RMEmitKitaev

open PvsBQP
open PvsBQP.RM
open PvsBQP.Stage4
open PvsBQP.Stage4.Arith
open PvsBQP.Stage4.KitaevDecodeAG
open PvsBQP.Stage4.RMEmit
open PvsBQP.Stage4.RMEmitAG
open PvsBQP.Stage4.RMEmitAnd
open PvsBQP.Stage4.RMEmitArith
open PvsBQP.Stage4.RMEmitDiv
open PvsBQP.Stage4.RMEmitDivFull
open PvsBQP.Stage4.RMEmitDivCheck
open PvsBQP.Stage4.RMEmitGcd

/-! ## 1. Local `Runs` helpers and `Stmt 25 → Stmt 37` lifting -/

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

private theorem runs_skip {k : Nat} {w : List OutSym} {ρ : Regs k} {p : Nat} :
    Runs w .skip ρ p ρ p 0 [] :=
  ⟨0, Nat.le_refl _, Exec.skip ρ p⟩

private theorem runs_inc {k : Nat} {w : List OutSym} (r : Fin (k + 1)) (ρ : Regs k) (p : Nat) :
    Runs w (.inc r) ρ p (setR ρ r (ρ r + 1)) p 1 [] :=
  ⟨1, Nat.le_refl _, Exec.inc r ρ p⟩

private theorem runs_dec {k : Nat} {w : List OutSym} (r : Fin (k + 1)) (ρ : Regs k) (p : Nat) :
    Runs w (.dec r) ρ p (setR ρ r (ρ r - 1)) p 2 [] :=
  ⟨2, Nat.le_refl _, Exec.dec r ρ p⟩

private theorem runs_dec_pos {k : Nat} {w : List OutSym} (r : Fin (k + 1)) (ρ : Regs k) (p : Nat)
    (_hpos : 0 < ρ r) :
    Runs w (.dec r) ρ p (setR ρ r (ρ r - 1)) p 2 [] :=
  runs_dec r ρ p

private theorem runs_ifZ_zero {k : Nat} {w : List OutSym} {r : Fin (k + 1)} {t e : Stmt k}
    {ρ ρ' : Regs k} {p p' b : Nat} {o : List OutSym}
    (hz : ρ r = 0) (ht : Runs w t ρ p ρ' p' b o) :
    Runs w (.ifZ r t e) ρ p ρ' p' (b + 2) o := by
  obtain ⟨c, hc, he⟩ := ht
  exact ⟨c + 2, Nat.add_le_add_right hc 2, Exec.ifZT hz he⟩

private theorem runs_ifZ_nz {k : Nat} {w : List OutSym} {r : Fin (k + 1)} {t e : Stmt k}
    {ρ ρ' : Regs k} {p p' b : Nat} {o : List OutSym}
    (hnz : ρ r ≠ 0) (he_r : Runs w e ρ p ρ' p' b o) :
    Runs w (.ifZ r t e) ρ p ρ' p' (b + 4) o := by
  obtain ⟨c, hc, he⟩ := he_r
  exact ⟨c + 4, Nat.add_le_add_right hc 4, Exec.ifZF hnz he⟩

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

private theorem fin_ne_of_lt {n : Nat} {a b : Fin n} (h : a.val < b.val) : a ≠ b :=
  Fin.ne_of_val_ne (Nat.ne_of_lt h)

private theorem setR_t3_lt14 (ρ : Regs 25) (r : Fin 26) (v : Nat)
    (hr : 14 ≤ r.val) (i : Fin 26) (hi : i.val < 14) : setR ρ r v i = ρ i :=
  setR_other ρ v (Fin.ne_of_val_ne (by omega))

private theorem setR_t3_ge22 (ρ : Regs 25) (r : Fin 26) (v : Nat)
    (hr : r.val < 22) (i : Fin 26) (hi : 22 ≤ i.val) : setR ρ r v i = ρ i :=
  setR_other ρ v (Fin.ne_of_val_ne (by omega))

/-- Compile/encode distribution helper for `AG` lists. -/
private theorem enc_app {m : Nat} (g1 g2 : List AG) :
    encodeQuantumGates (compile m (g1 ++ g2)) =
      encodeQuantumGates (compile m g1) ++ encodeQuantumGates (compile m g2) := by
  rw [compile_append, encodeQuantumGates_append]

private theorem enc_nil {m : Nat} : encodeQuantumGates (compile m []) = [] := rfl

/-! ## 2. Palindromic `AG` identities -/

theorem mctrl2G_reverse (c0 : Nat) (b0 : Bool) (c1 : Nat) (b1 : Bool) (tgt : Nat) :
    (mctrl2G c0 b0 c1 b1 tgt).reverse = mctrl2G c0 b0 c1 b1 tgt := by
  unfold mctrl2G; simp [List.reverse_append, List.append_assoc]

theorem mctrl3G_reverse (c0 : Nat) (b0 : Bool) (c1 : Nat) (b1 : Bool) (c2 : Nat) (b2 : Bool)
    (tgt p : Nat) :
    (mctrl3G c0 b0 c1 b1 c2 b2 tgt p).reverse = mctrl3G c0 b0 c1 b1 c2 b2 tgt p := by
  unfold mctrl3G; simp [List.reverse_append, List.append_assoc]

theorem mctrl4G_reverse (c0 : Nat) (b0 : Bool) (c1 : Nat) (b1 : Bool) (c2 : Nat) (b2 : Bool)
    (c3 : Nat) (b3 : Bool) (tgt p : Nat) :
    (mctrl4G c0 b0 c1 b1 c2 b2 c3 b3 tgt p).reverse = mctrl4G c0 b0 c1 b1 c2 b2 c3 b3 tgt p := by
  unfold mctrl4G; simp [List.reverse_append, List.append_assoc]

theorem geqFlagG_reverse (A B out cw p : Nat) :
    (geqFlagG A B out cw p).reverse = geqFlagG A B out cw p := by
  unfold geqFlagG; simp [List.reverse_append, List.append_assoc]

/-! ## 3. `divMod2` helper and `loadConstG` (fwd & rev) on `Stmt 25` -/

/-- Halve `rSrc` into `rQuo` (adding `ρ rSrc / 2`) and set `rRem := ρ rSrc % 2`
    (starting from `rRem = 0`), consuming `rSrc` to `0`. -/
private def divMod2Loop {k : Nat} (rSrc rQuo rRem : Fin (k + 1)) : Stmt k :=
  .whileNZ rSrc
    (.seq (.dec rSrc)
      (.ifZ rSrc
        (.inc rRem)
        (.seq (.dec rSrc) (.inc rQuo))))

private theorem divMod2Loop_spec {k : Nat} {w : List OutSym} (rSrc rQuo rRem : Fin (k + 1))
    (hSQ : rSrc ≠ rQuo) (hSR : rSrc ≠ rRem) (hQR : rQuo ≠ rRem) :
    ∀ v (ρ : Regs k) (pos : Nat), ρ rSrc = v → ρ rRem = 0 →
      Runs w (divMod2Loop rSrc rQuo rRem) ρ pos
        (setR (setR (setR ρ rSrc 0) rQuo (ρ rQuo + v / 2)) rRem (v % 2))
        pos (10 * v + 2) []
  | 0, ρ, pos, hv, hr => by
    have h0 : Runs w (divMod2Loop rSrc rQuo rRem) ρ pos ρ pos 2 [] :=
      runs_whileNZ_zero hv
    have heq : setR (setR (setR ρ rSrc 0) rQuo (ρ rQuo + 0 / 2)) rRem (0 % 2) = ρ := by
      funext i
      by_cases hiR : i = rRem
      · subst hiR; simp [setR_same, hr]
      · rw [setR_other _ _ hiR]
        by_cases hiQ : i = rQuo
        · subst hiQ; simp [setR_same]
        · rw [setR_other _ _ hiQ]
          by_cases hiS : i = rSrc
          · subst hiS; simp [setR_same, hv]
          · rw [setR_other _ _ hiS]
    rw [heq]; simpa [loadConstG, enc_nil] using h0
  | 1, ρ, pos, hv, hr => by
    have s1 := runs_dec_pos (w := w) rSrc ρ pos (by omega)
    set ρ1 := setR ρ rSrc (ρ rSrc - 1)
    have h1S : ρ1 rSrc = 0 := by simp [ρ1, setR_same, hv]
    have s2 := runs_ifZ_zero (w := w) (e := .seq (.dec rSrc) (.inc rQuo)) h1S (runs_inc (w := w) rRem ρ1 pos)
    set ρ2 := setR ρ1 rRem (ρ1 rRem + 1)
    have h2S : ρ2 rSrc = 0 := by simp [ρ2, setR_other _ _ hSR, h1S]
    have s3 := runs_whileNZ_zero (w := w) (p := pos) (body := .seq (.dec rSrc) (.ifZ rSrc (.inc rRem) (.seq (.dec rSrc) (.inc rQuo)))) h2S
    have hbody := runs_seq s1 s2
    have hloop := runs_whileNZ_nz (by omega) hbody s3
    simp only [List.nil_append] at hloop
    have heq : setR (setR (setR ρ rSrc 0) rQuo (ρ rQuo + 1 / 2)) rRem (1 % 2) = ρ2 := by
      funext i
      by_cases hiR : i = rRem
      · subst hiR; simp [ρ2, ρ1, setR_same, setR_other _ _ hSR.symm, hr]
      · rw [setR_other _ _ hiR]
        by_cases hiQ : i = rQuo
        · subst hiQ; simp [ρ2, ρ1, setR_same, setR_other _ _ hiR, setR_other _ _ hSQ.symm]
        · rw [setR_other _ _ hiQ]
          by_cases hiS : i = rSrc
          · subst hiS; simp [ρ2, ρ1, setR_same, setR_other _ _ hiR, hv]
          · simp [ρ2, ρ1, setR_other _ _ hiR, setR_other _ _ hiS]
    rw [heq]; exact runs_mono (by omega) hloop
  | v + 2, ρ, pos, hv, hr => by
    have s1 := runs_dec_pos (w := w) rSrc ρ pos (by omega)
    set ρ1 := setR ρ rSrc (ρ rSrc - 1)
    have h1S : ρ1 rSrc = v + 1 := by simp [ρ1, setR_same, hv]
    have s2a := runs_dec_pos (w := w) rSrc ρ1 pos (by omega)
    set ρ2 := setR ρ1 rSrc (ρ1 rSrc - 1)
    have s2b := runs_inc (w := w) rQuo ρ2 pos
    set ρ3 := setR ρ2 rQuo (ρ2 rQuo + 1)
    have s2 := runs_ifZ_nz (w := w) (t := .inc rRem) (by omega : ρ1 rSrc ≠ 0) (runs_seq s2a s2b)
    have h3S : ρ3 rSrc = v := by simp [ρ3, ρ2, setR_other _ _ hSQ, setR_same, h1S]
    have h3R : ρ3 rRem = 0 := by simp [ρ3, ρ2, ρ1, setR_other _ _ hQR.symm, setR_other _ _ hSR.symm, hr]
    have ih := divMod2Loop_spec (w := w) rSrc rQuo rRem hSQ hSR hQR v ρ3 pos h3S h3R
    have hloop := runs_whileNZ_nz (by omega) (runs_seq s1 s2) ih
    simp only [List.nil_append] at hloop
    have heq :
        setR (setR (setR ρ3 rSrc 0) rQuo (ρ3 rQuo + v / 2)) rRem (v % 2) =
        setR (setR (setR ρ rSrc 0) rQuo (ρ rQuo + (v + 2) / 2)) rRem ((v + 2) % 2) := by
      have hdiv : (v + 2) / 2 = v / 2 + 1 := by omega
      have hmod : (v + 2) % 2 = v % 2 := by omega
      rw [hdiv, hmod]
      funext i
      by_cases hiR : i = rRem
      · subst hiR; simp [setR_same]
      · rw [setR_other _ _ hiR, setR_other _ _ hiR]
        by_cases hiQ : i = rQuo
        · subst hiQ
          have h3Q : ρ3 i = ρ i + 1 := by
            simp only [ρ3, ρ2, ρ1]; rw [setR_same, setR_other _ _ hSQ.symm, setR_other _ _ hSQ.symm]
          simp only [setR_same]; omega
        · rw [setR_other _ _ hiQ, setR_other _ _ hiQ]
          by_cases hiS : i = rSrc
          · subst hiS; simp [setR_same]
          · simp [ρ3, ρ2, ρ1, setR_other _ _ hiQ, setR_other _ _ hiS]
    rw [heq] at hloop
    exact runs_mono (by omega) hloop

/-- Move `rSrc` into `rDst` (adding to `rDst`, zeroing `rSrc`). -/
private def moveReg {k : Nat} (rSrc rDst : Fin (k + 1)) : Stmt k :=
  .whileNZ rSrc (.seq (.dec rSrc) (.inc rDst))

private theorem moveReg_spec {k : Nat} {w : List OutSym} (rSrc rDst : Fin (k + 1))
    (hne : rSrc ≠ rDst) :
    ∀ v (ρ : Regs k) (pos : Nat), ρ rSrc = v →
      Runs w (moveReg rSrc rDst) ρ pos
        (setR (setR ρ rSrc 0) rDst (ρ rDst + v)) pos (8 * v + 2) []
  | 0, ρ, pos, hv => by
    have h0 : Runs w (moveReg rSrc rDst) ρ pos ρ pos 2 [] := runs_whileNZ_zero hv
    have heq : setR (setR ρ rSrc 0) rDst (ρ rDst + 0) = ρ := by
      funext i
      by_cases hiD : i = rDst
      · subst hiD; simp [setR_same]
      · rw [setR_other _ _ hiD]
        by_cases hiS : i = rSrc
        · subst hiS; simp [setR_same, hv]
        · rw [setR_other _ _ hiS]
    rw [heq]; simpa [loadConstG, enc_nil] using h0
  | v + 1, ρ, pos, hv => by
    have s1 := runs_dec_pos (w := w) rSrc ρ pos (by omega)
    set ρ1 := setR ρ rSrc (ρ rSrc - 1)
    have s2 := runs_inc (w := w) rDst ρ1 pos
    set ρ2 := setR ρ1 rDst (ρ1 rDst + 1)
    have h2S : ρ2 rSrc = v := by simp [ρ2, ρ1, setR_other _ _ hne, setR_same, hv]
    have ih := moveReg_spec (w := w) rSrc rDst hne v ρ2 pos h2S
    have hloop := runs_whileNZ_nz (by omega) (runs_seq s1 s2) ih
    simp only [List.nil_append] at hloop
    have heq : setR (setR ρ2 rSrc 0) rDst (ρ2 rDst + v) =
        setR (setR ρ rSrc 0) rDst (ρ rDst + (v + 1)) := by
      funext i
      by_cases hiD : i = rDst
      · subst hiD
        have h2D : ρ2 i = ρ i + 1 := by simp only [ρ2, ρ1]; rw [setR_same, setR_other _ _ hne.symm]
        simp only [setR_same]; omega
      · rw [setR_other _ _ hiD, setR_other _ _ hiD]
        by_cases hiS : i = rSrc
        · subst hiS; simp [setR_same]
        · simp [ρ2, ρ1, setR_other _ _ hiD, setR_other _ _ hiS]
    rw [heq] at hloop
    exact runs_mono (by omega) hloop

/-- `loadConstG` forward on `Stmt 25`: reads `rX, rDst, rCw < 14`, uses `14..25` scratch.
    `loadConstG x dst cw` emits `.x (dst + j)` for `j = 0 .. cw - 1` when `natBit x j = true`. -/
private def emitLoadConstStep : Stmt 25 :=
  -- Regs: 14 = curDst, 15 = curX, 16 = cnt, 17 = q, 18 = rem
  .seq (divMod2Loop 15 17 18)
  (.seq (moveReg 17 15)
  (.seq (.ifZ 18 .skip (.seq (emitQX 14 22 23 24 25) (.dec 18)))
  (.seq (.inc 14) (.dec 16))))

def emitLoadConstAt (rX rDst rCw : Fin 26) : Stmt 25 :=
  .seq (addCopies rDst 14 21 1)
  (.seq (addCopies rX 15 21 1)
  (.seq (addCopies rCw 16 21 1)
  (.seq (.whileNZ 16 emitLoadConstStep)
        zeroTier3)))

private theorem loadConstG_succ_shift (x dst : Nat) :
    ∀ k, loadConstG x dst (k + 1) =
      (if x % 2 == 1 then [AG.x dst] else []) ++ loadConstG (x / 2) (dst + 1) k
  | 0 => by
    simp [loadConstG, natBit]
  | k + 1 => by
    have ih := loadConstG_succ_shift x dst k
    unfold loadConstG
    rw [ih, List.append_assoc]
    congr 1
    have hbit : natBit x (k + 1) = natBit (x / 2) k := by
      simp only [natBit, Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, ← Nat.div_div_eq_div_mul]
    rw [hbit, show dst + (k + 1) = dst + 1 + k by omega]

private theorem emitLoadConstLoop_spec {m : Nat} {w : List OutSym} :
    ∀ k x dst (ρ : Regs 25) (pos : Nat),
      ρ 14 = dst → ρ 15 = x → ρ 16 = k → ρ 17 = 0 → ρ 18 = 0 →
      ρ 22 = 0 → ρ 23 = 0 → ρ 24 = 0 → ρ 25 = 0 →
      dst + k ≤ m →
      Runs w (.whileNZ 16 emitLoadConstStep) ρ pos
        (setR (setR (setR ρ 14 (dst + k)) 15 (x / 2 ^ k)) 16 0) pos
        (k * (20 * x + 130 * m + 80) + 2)
        (encodeQuantumGates (compile m (loadConstG x dst k)))
  | 0, x, dst, ρ, pos, h14, h15, h16, _, _, _, _, _, _, _ => by
    have h0 : Runs w (.whileNZ 16 emitLoadConstStep) ρ pos ρ pos 2 [] := runs_whileNZ_zero h16
    have heq : setR (setR (setR ρ 14 (dst + 0)) 15 (x / 2 ^ 0)) 16 0 = ρ := by
      funext i
      by_cases h6 : i = 16
      · subst h6; simp [setR_same, h16]
      · rw [setR_other _ _ h6]
        by_cases h5 : i = 15
        · subst h5; simp [setR_same, h15]
        · rw [setR_other _ _ h5]
          by_cases h4 : i = 14
          · subst h4; simp [setR_same, h14]
          · rw [setR_other _ _ h4]
    rw [heq]; simpa [loadConstG, enc_nil] using h0
  | k + 1, x, dst, ρ, pos, h14, h15, h16, h17, h18, h22, h23, h24, h25, hdm => by
    have s1 := divMod2Loop_spec (w := w) (15 : Fin 26) 17 18 (by decide) (by decide) (by decide)
      x ρ pos h15 h18
    set ρ1 := setR (setR (setR ρ 15 0) 17 (ρ 17 + x / 2)) 18 (x % 2)
    have h1_17 : ρ1 17 = x / 2 := by simp [ρ1, setR_other, setR_same, h17]
    have s2 := moveReg_spec (w := w) (17 : Fin 26) 15 (by decide) (x / 2) ρ1 pos h1_17
    set ρ2 := setR (setR ρ1 17 0) 15 (ρ1 15 + x / 2)
    have h2_14 : ρ2 14 = dst := by simp [ρ2, ρ1, setR_other, h14]
    have h2_15 : ρ2 15 = x / 2 := by simp [ρ2, ρ1, setR_other, setR_same]
    have h2_16 : ρ2 16 = k + 1 := by simp [ρ2, ρ1, setR_other, h16]
    have h2_17 : ρ2 17 = 0 := by simp [ρ2, setR_other, setR_same]
    have h2_18 : ρ2 18 = x % 2 := by simp [ρ2, ρ1, setR_other, setR_same]
    have h2_22 : ρ2 22 = 0 := by simp [ρ2, ρ1, setR_other, h22]
    have h2_23 : ρ2 23 = 0 := by simp [ρ2, ρ1, setR_other, h23]
    have h2_24 : ρ2 24 = 0 := by simp [ρ2, ρ1, setR_other, h24]
    have h2_25 : ρ2 25 = 0 := by simp [ρ2, ρ1, setR_other, h25]
    have s3 : Runs w (.ifZ 18 .skip (.seq (emitQX 14 22 23 24 25) (.dec 18))) ρ2 pos
        (setR ρ2 18 0) pos (114 * m + 35)
        (encodeQuantumGates (compile m (if x % 2 == 1 then [AG.x dst] else []))) := by
      by_cases hmod : x % 2 = 0
      · have heq : setR ρ2 18 0 = ρ2 := by
          funext i; by_cases hi : i = 18
          · subst hi; simp [setR_same, h2_18, hmod]
          · rw [setR_other _ _ hi]
        rw [heq, show (x % 2 == 1) = false by rw [hmod]; rfl]; simp only [Bool.false_eq_true, ↓reduceIte, enc_nil]
        exact runs_mono (by omega) (runs_ifZ_zero (w := w) (by rw [h2_18, hmod]) runs_skip)
      · have hmod1 : x % 2 = 1 := by omega
        have hx := emitQX_spec (m := m) (w := w) 14 22 23 24 25
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          ρ2 pos h2_22 h2_23 h2_24 h2_25 ⟨dst, by omega⟩ h2_14
        have hd := runs_dec_pos (w := w) (18 : Fin 26) ρ2 pos (by rw [h2_18]; omega)
        have hseq := runs_seq hx hd
        simp only [List.append_nil] at hseq
        have h18z : ρ2 18 - 1 = 0 := by rw [h2_18]; omega
        rw [h18z] at hseq
        rw [show (x % 2 == 1) = true by rw [hmod1]; rfl]; simp only [↓reduceIte]
        have hout : encodeQuantumGates (compile m [AG.x dst]) = encodeQuantumGate (.x (⟨dst, by omega⟩ : Fin m)) := by
          simp [compile, encodeQuantumGates, AG.toQ, show dst < m by omega]
        rw [hout]
        exact runs_mono (by omega) (runs_ifZ_nz (by rw [h2_18]; omega) hseq)
    set ρ3 := setR ρ2 18 0
    have s4 := runs_inc (w := w) (14 : Fin 26) ρ3 pos
    set ρ4 := setR ρ3 14 (ρ3 14 + 1)
    have s5 := runs_dec (w := w) (16 : Fin 26) ρ4 pos
    set ρ5 := setR ρ4 16 (ρ4 16 - 1)
    have hstep := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 s5)))
    simp only [List.nil_append, List.append_nil] at hstep
    have ih := emitLoadConstLoop_spec (m := m) (w := w) k (x / 2) (dst + 1) ρ5 pos
      (by simp [ρ5, ρ4, ρ3, setR_other, setR_same, h2_14])
      (by simp [ρ5, ρ4, ρ3, setR_other, h2_15])
      (by simp [ρ5, ρ4, ρ3, setR_other, setR_same, h2_16])
      (by simp [ρ5, ρ4, ρ3, setR_other, h2_17])
      (by simp [ρ5, ρ4, ρ3, setR_other, setR_same])
      (by simp [ρ5, ρ4, ρ3, setR_other, h2_22])
      (by simp [ρ5, ρ4, ρ3, setR_other, h2_23])
      (by simp [ρ5, ρ4, ρ3, setR_other, h2_24])
      (by simp [ρ5, ρ4, ρ3, setR_other, h2_25])
      (by omega)
    have hloop := runs_whileNZ_nz (by omega) hstep ih
    rw [loadConstG_succ_shift x dst k, enc_app]
    have hreg :
        setR (setR (setR ρ5 14 (dst + 1 + k)) 15 (x / 2 / 2 ^ k)) 16 0 =
        setR (setR (setR ρ 14 (dst + (k + 1))) 15 (x / 2 ^ (k + 1))) 16 0 := by
      have hpow : x / 2 / 2 ^ k = x / 2 ^ (k + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.div_div_eq_div_mul]
      rw [hpow, show dst + 1 + k = dst + (k + 1) by omega]
      funext i
      by_cases h6 : i = 16
      · subst h6; simp [setR_same]
      · rw [setR_other _ _ h6, setR_other _ _ h6]
        by_cases h5 : i = 15
        · subst h5; simp [setR_same]
        · rw [setR_other _ _ h5, setR_other _ _ h5]
          by_cases h4 : i = 14
          · subst h4; simp [setR_same]
          · rw [setR_other _ _ h4, setR_other _ _ h4]
            by_cases h7 : i = 17
            · subst h7; simp [ρ5, ρ4, ρ3, ρ2, setR_other, setR_same, h17]
            · by_cases h8 : i = 18
              · subst h8; simp [ρ5, ρ4, ρ3, setR_other, setR_same, h18]
              · simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other _ _ h6, setR_other _ _ h5,
                  setR_other _ _ h4, setR_other _ _ h7, setR_other _ _ h8]
    rw [hreg] at hloop
    have hcost :
        10 * x + 2 + (8 * (x / 2) + 2 + (114 * m + 35 + (1 + 2))) +
          (k * (20 * (x / 2) + 130 * m + 80) + 2) + 4 ≤
        (k + 1) * (20 * x + 130 * m + 80) + 2 := by
      have hx2 : 20 * (x / 2) ≤ 20 * x := by omega
      have hk : k * (20 * (x / 2) + 130 * m + 80) ≤ k * (20 * x + 130 * m + 80) :=
        Nat.mul_le_mul_left k (by omega)
      rw [Nat.add_mul, Nat.one_mul]; omega
    exact runs_mono hcost hloop

theorem emitLoadConstAt_spec {m : Nat} {w : List OutSym} (rX rDst rCw : Fin 26)
    (hX : rX.val < 14) (hD : rDst.val < 14) (hC : rCw.val < 14)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ)
    (hdm : ρ rDst + ρ rCw ≤ m) (hxm : ρ rX ≤ m) :
    Runs w (emitLoadConstAt rX rDst rCw) ρ pos ρ pos
      (ρ rCw * (20 * ρ rX + 130 * m + 80) + 120 * m + 80)
      (encodeQuantumGates (compile m (loadConstG (ρ rX) (ρ rDst) (ρ rCw)))) := by
  have s1 := addCopies_spec (w := w) rDst 14 21 (fin_ne_of_lt hD)
    (fin_ne_of_lt (Nat.lt_trans hD (by decide))) (by decide) 1 ρ pos (hz 21 (by decide))
  set ρ1 := setR ρ 14 (ρ 14 + 1 * ρ rDst)
  have s2 := addCopies_spec (w := w) rX 15 21 (fin_ne_of_lt (Nat.lt_trans hX (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hX (by decide))) (by decide) 1 ρ1 pos
    (by simp [ρ1, setR_other, hz 21 (by decide)])
  set ρ2 := setR ρ1 15 (ρ1 15 + 1 * ρ1 rX)
  have s3 := addCopies_spec (w := w) rCw 16 21 (fin_ne_of_lt (Nat.lt_trans hC (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hC (by decide))) (by decide) 1 ρ2 pos
    (by simp [ρ2, ρ1, setR_other, hz 21 (by decide)])
  set ρ3 := setR ρ2 16 (ρ2 16 + 1 * ρ2 rCw)
  have h3_14 : ρ3 14 = ρ rDst := by simp [ρ3, ρ2, ρ1, setR_other, setR_same, hz 14 (by decide)]
  have h3_15 : ρ3 15 = ρ rX := by
    have h1X : ρ1 rX = ρ rX := setR_t3_lt14 _ _ _ (by decide) _ (by omega)
    simp [ρ3, ρ2, setR_other, setR_same, h1X]; simp [ρ1, setR_other, hz 15 (by decide)]
  have h3_16 : ρ3 16 = ρ rCw := by
    have h2C : ρ2 rCw = ρ rCw := by simp only [ρ2, ρ1]; repeat rw [setR_t3_lt14 _ _ _ (by decide) _ (by omega)]
    simp [ρ3, setR_same, h2C]; simp [ρ2, ρ1, setR_other, hz 16 (by decide)]
  have s4 := emitLoadConstLoop_spec (m := m) (w := w) (ρ rCw) (ρ rX) (ρ rDst) ρ3 pos
    h3_14 h3_15 h3_16
    (by simp [ρ3, ρ2, ρ1, setR_other, hz 17 (by decide)])
    (by simp [ρ3, ρ2, ρ1, setR_other, hz 18 (by decide)])
    (by simp [ρ3, ρ2, ρ1, setR_other, hz 22 (by decide)])
    (by simp [ρ3, ρ2, ρ1, setR_other, hz 23 (by decide)])
    (by simp [ρ3, ρ2, ρ1, setR_other, hz 24 (by decide)])
    (by simp [ρ3, ρ2, ρ1, setR_other, hz 25 (by decide)])
    hdm
  set ρ4 := setR (setR (setR ρ3 14 (ρ rDst + ρ rCw)) 15 (ρ rX / 2 ^ ρ rCw)) 16 0
  have s5 := zeroTier3_spec (w := w) ρ ρ4 pos m hz
    (fun i hi => by
      simp only [ρ4, ρ3, ρ2, ρ1]
      repeat rw [setR_t3_lt14 _ _ _ (by decide) _ (by omega)])
    (fun i hi => by
      simp only [ρ4, ρ3, ρ2, ρ1]
      repeat rw [setR_t3_ge22 _ _ _ (by decide) i hi]
      exact hz i (by omega))
    (fun i hi1 hi2 => by
      rcases i with ⟨v, hv⟩; dsimp only at hi1 hi2
      have : v = 14 ∨ v = 15 ∨ v = 16 ∨ v = 17 ∨ v = 18 ∨ v = 19 ∨ v = 20 ∨ v = 21 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · change ρ4 14 ≤ m; simp [ρ4, setR_other, setR_same]; omega
      · change ρ4 15 ≤ m; simp [ρ4, setR_other, setR_same]
        exact Nat.le_trans (Nat.div_le_self _ _) hxm
      · change ρ4 16 ≤ m; simp [ρ4, setR_same]
      · simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 17 (by decide)]
      · simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 18 (by decide)]
      · simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 19 (by decide)]
      · simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 20 (by decide)]
      · simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 21 (by decide)])
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 s5)))
  simp only [List.nil_append, List.append_nil] at hseq
  have h1X : ρ1 rX = ρ rX := setR_t3_lt14 _ _ _ (by decide) _ (by omega)
  have h2C : ρ2 rCw = ρ rCw := by simp only [ρ2, ρ1]; repeat rw [setR_t3_lt14 _ _ _ (by decide) _ (by omega)]
  rw [h1X, h2C] at hseq
  exact runs_mono (by omega) hseq

/-- `(loadConstG x dst cw).reverse` on `Stmt 25`: loops `k = cw` down to `1`,
    checking `natBit x (k - 1)` by halving a copy of `x` `k - 1` times. -/
private def halveTimes : Stmt 25 :=
  -- 15 = curX, 17 = q, 18 = rem, 19 = jCnt
  .whileNZ 19
    (.seq (divMod2Loop 15 17 18)
    (.seq (moveReg 17 15)
    (.seq (.ifZ 18 .skip (.dec 18))
          (.dec 19))))

private theorem halveTimes_spec {w : List OutSym} :
    ∀ j x (ρ : Regs 25) (pos : Nat),
      ρ 15 = x → ρ 17 = 0 → ρ 18 = 0 → ρ 19 = j →
      Runs w halveTimes ρ pos
        (setR (setR ρ 15 (x / 2 ^ j)) 19 0) pos
        (j * (20 * x + 25) + 2) []
  | 0, x, ρ, pos, h15, _, _, h19 => by
    have h0 : Runs w halveTimes ρ pos ρ pos 2 [] := runs_whileNZ_zero h19
    have heq : setR (setR ρ 15 (x / 2 ^ 0)) 19 0 = ρ := by
      funext i
      by_cases h9 : i = 19
      · subst h9; simp [setR_same, h19]
      · rw [setR_other _ _ h9]
        by_cases h5 : i = 15
        · subst h5; simp [setR_same, h15]
        · rw [setR_other _ _ h5]
    rw [heq]; simpa [loadConstG, enc_nil] using h0
  | j + 1, x, ρ, pos, h15, h17, h18, h19 => by
    have s1 := divMod2Loop_spec (w := w) (15 : Fin 26) 17 18 (by decide) (by decide) (by decide)
      x ρ pos h15 h18
    set ρ1 := setR (setR (setR ρ 15 0) 17 (ρ 17 + x / 2)) 18 (x % 2)
    have h1_17 : ρ1 17 = x / 2 := by simp [ρ1, setR_other, setR_same, h17]
    have s2 := moveReg_spec (w := w) (17 : Fin 26) 15 (by decide) (x / 2) ρ1 pos h1_17
    set ρ2 := setR (setR ρ1 17 0) 15 (ρ1 15 + x / 2)
    have h2_18 : ρ2 18 = x % 2 := by simp [ρ2, ρ1, setR_other, setR_same]
    have s3 : Runs w (.ifZ 18 .skip (.dec 18)) ρ2 pos (setR ρ2 18 0) pos 8 [] := by
      by_cases hm : x % 2 = 0
      · have heq : setR ρ2 18 0 = ρ2 := by
          funext i; by_cases hi : i = 18
          · subst hi; simp [setR_same, h2_18, hm]
          · rw [setR_other _ _ hi]
        rw [heq]; exact runs_mono (by omega) (runs_ifZ_zero (w := w) (by rw [h2_18, hm]) runs_skip)
      · have hd := runs_dec_pos (w := w) (18 : Fin 26) ρ2 pos (by omega)
        have hz : ρ2 18 - 1 = 0 := by omega
        rw [hz] at hd
        exact runs_mono (by omega) (runs_ifZ_nz (by omega) hd)
    set ρ3 := setR ρ2 18 0
    have s4 := runs_dec (w := w) (19 : Fin 26) ρ3 pos
    set ρ4 := setR ρ3 19 (ρ3 19 - 1)
    have ih := halveTimes_spec (w := w) j (x / 2) ρ4 pos
      (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, setR_same])
      (by simp [ρ4, ρ3, ρ2, setR_other, setR_same])
      (by simp [ρ4, ρ3, setR_other, setR_same])
      (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, setR_same, h19])
    have hloop := runs_whileNZ_nz (by omega) (runs_seq s1 (runs_seq s2 (runs_seq s3 s4))) ih
    simp only [List.nil_append] at hloop
    have hreg : setR (setR ρ4 15 (x / 2 / 2 ^ j)) 19 0 = setR (setR ρ 15 (x / 2 ^ (j + 1))) 19 0 := by
      have hpow : x / 2 / 2 ^ j = x / 2 ^ (j + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, Nat.div_div_eq_div_mul]
      rw [hpow]
      funext i
      by_cases h9 : i = 19
      · subst h9; simp [setR_same]
      · rw [setR_other _ _ h9, setR_other _ _ h9]
        by_cases h5 : i = 15
        · subst h5; simp [setR_same]
        · rw [setR_other _ _ h5, setR_other _ _ h5]
          by_cases h7 : i = 17
          · subst h7; simp [ρ4, ρ3, ρ2, setR_other, setR_same, h17]
          · by_cases h8 : i = 18
            · subst h8; simp [ρ4, ρ3, setR_other, setR_same, h18]
            · simp [ρ4, ρ3, ρ2, ρ1, setR_other _ _ h9, setR_other _ _ h5,
                setR_other _ _ h7, setR_other _ _ h8]
    rw [hreg] at hloop
    have hcost :
        10 * x + 2 + (8 * (x / 2) + 2 + (8 + 2)) + (j * (20 * (x / 2) + 25) + 2) + 4 ≤
        (j + 1) * (20 * x + 25) + 2 := by
      have hj : j * (20 * (x / 2) + 25) ≤ j * (20 * x + 25) := Nat.mul_le_mul_left j (by omega)
      rw [Nat.add_mul, Nat.one_mul]; omega
    exact runs_mono hcost hloop

private def emitLoadConstRevStep (rX rDst : Fin 26) : Stmt 25 :=
  -- 16 = k (1..cw); decrements to j = k - 1; computes natBit x j and emits .x (dst + j) if 1
  .seq (.dec 16)
  (.seq (addCopies rX 15 21 1)
  (.seq (addCopies 16 19 21 1)
  (.seq halveTimes
  (.seq (divMod2Loop 15 17 18)
  (.seq (zeroReg 17)
  (.seq (addCopies rDst 14 21 1)
  (.seq (addCopies 16 14 21 1)
  (.seq (.ifZ 18 .skip (.seq (emitQX 14 22 23 24 25) (.dec 18)))
        (zeroReg 14)))))))))

def emitLoadConstRevAt (rX rDst rCw : Fin 26) : Stmt 25 :=
  .seq (addCopies rCw 16 21 1)
       (.whileNZ 16 (emitLoadConstRevStep rX rDst))

private theorem emitLoadConstRevLoop_spec {m : Nat} {w : List OutSym} (rX rDst : Fin 26)
    (hX : rX.val < 14) (hD : rDst.val < 14) :
    ∀ k (ρ : Regs 25) (pos : Nat),
      ρ 14 = 0 → ρ 15 = 0 → ρ 16 = k → ρ 17 = 0 → ρ 18 = 0 → ρ 19 = 0 → ρ 21 = 0 →
      ρ 22 = 0 → ρ 23 = 0 → ρ 24 = 0 → ρ 25 = 0 →
      ρ rDst + k ≤ m → ρ rX ≤ m →
      Runs w (.whileNZ 16 (emitLoadConstRevStep rX rDst)) ρ pos (setR ρ 16 0) pos
        (k * (k * (20 * ρ rX + 25) + 40 * ρ rX + 200 * m + 180) + 2)
        (encodeQuantumGates (compile m (loadConstG (ρ rX) (ρ rDst) k).reverse))
  | 0, ρ, pos, _, _, h16, _, _, _, _, _, _, _, _, _, _ => by
    have h0 : Runs w (.whileNZ 16 (emitLoadConstRevStep rX rDst)) ρ pos ρ pos 2 [] :=
      runs_whileNZ_zero h16
    have heq : setR ρ 16 0 = ρ := by
      funext i; by_cases hi : i = 16
      · subst hi; simp [setR_same, h16]
      · rw [setR_other _ _ hi]
    rw [heq]; simpa [loadConstG, enc_nil] using h0
  | k + 1, ρ, pos, h14, h15, h16, h17, h18, h19, h21, h22, h23, h24, h25, hdm, hxm => by
    have s1 := runs_dec_pos (w := w) (16 : Fin 26) ρ pos (by omega)
    set ρ1 := setR ρ 16 (ρ 16 - 1)
    have h1_16 : ρ1 16 = k := by simp [ρ1, setR_same, h16]
    have h1X : ρ1 rX = ρ rX := setR_t3_lt14 _ _ _ (by decide) _ (by omega)
    have h1D : ρ1 rDst = ρ rDst := setR_t3_lt14 _ _ _ (by decide) _ (by omega)
    have s2 := addCopies_spec (w := w) rX 15 21 (fin_ne_of_lt (Nat.lt_trans hX (by decide)))
      (fin_ne_of_lt (Nat.lt_trans hX (by decide))) (by decide) 1 ρ1 pos (by simp [ρ1, setR_other, h21])
    set ρ2 := setR ρ1 15 (ρ1 15 + 1 * ρ1 rX)
    have s3 := addCopies_spec (w := w) (16 : Fin 26) 19 21 (by decide) (by decide) (by decide) 1 ρ2 pos
      (by simp [ρ2, ρ1, setR_other, h21])
    set ρ3 := setR ρ2 19 (ρ2 19 + 1 * ρ2 16)
    have h3_15 : ρ3 15 = ρ rX := by simp [ρ3, ρ2, ρ1, setR_other, setR_same, h15, h1X]
    have h3_19 : ρ3 19 = k := by simp [ρ3, setR_same]; simp [ρ2, setR_other, h1_16]; simp [ρ1, setR_other, h19]
    have s4 := halveTimes_spec (w := w) k (ρ rX) ρ3 pos h3_15
      (by simp [ρ3, ρ2, ρ1, setR_other, h17])
      (by simp [ρ3, ρ2, ρ1, setR_other, h18]) h3_19
    set ρ4 := setR (setR ρ3 15 (ρ rX / 2 ^ k)) 19 0
    have s5 := divMod2Loop_spec (w := w) (15 : Fin 26) 17 18 (by decide) (by decide) (by decide)
      (ρ rX / 2 ^ k) ρ4 pos
      (by simp [ρ4, setR_other, setR_same])
      (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, h18])
    set ρ5 := setR (setR (setR ρ4 15 0) 17 (ρ4 17 + ρ rX / 2 ^ k / 2)) 18 (ρ rX / 2 ^ k % 2)
    have h5_17 : ρ5 17 = ρ rX / 2 ^ k / 2 := by
      simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, setR_same, h17]
    have s6 := zeroReg_spec (w := w) (17 : Fin 26) (ρ rX / 2 ^ k / 2) ρ5 pos h5_17
    set ρ6 := setR ρ5 17 0
    have h6D : ρ6 rDst = ρ rDst := by
      simp only [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; repeat rw [setR_t3_lt14 _ _ _ (by decide) _ (by omega)]
    have s7 := addCopies_spec (w := w) rDst 14 21 (fin_ne_of_lt hD)
      (fin_ne_of_lt (Nat.lt_trans hD (by decide))) (by decide) 1 ρ6 pos
      (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h21])
    set ρ7 := setR ρ6 14 (ρ6 14 + 1 * ρ6 rDst)
    have h7_16 : ρ7 16 = k := by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, setR_other, h1_16]
    have s8 := addCopies_spec (w := w) (16 : Fin 26) 14 21 (by decide) (by decide) (by decide) 1 ρ7 pos
      (by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h21])
    set ρ8 := setR ρ7 14 (ρ7 14 + 1 * ρ7 16)
    have h8_14 : ρ8 14 = ρ rDst + k := by
      simp [ρ8, setR_same, h7_16]; simp [ρ7, setR_same, h6D]; simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h14]
    have h8_18 : ρ8 18 = ρ rX / 2 ^ k % 2 := by
      simp [ρ8, ρ7, ρ6, ρ5, setR_other, setR_same]
    have s9 : Runs w (.ifZ 18 .skip (.seq (emitQX 14 22 23 24 25) (.dec 18))) ρ8 pos
        (setR ρ8 18 0) pos (114 * m + 35)
        (encodeQuantumGates (compile m (if natBit (ρ rX) k then [AG.x (ρ rDst + k)] else []))) := by
      unfold natBit
      by_cases hmod : ρ rX / 2 ^ k % 2 = 0
      · have heq : setR ρ8 18 0 = ρ8 := by
          funext i; by_cases hi : i = 18
          · subst hi; simp [setR_same, h8_18, hmod]
          · rw [setR_other _ _ hi]
        rw [heq, show (ρ rX / 2 ^ k % 2 == 1) = false by rw [hmod]; rfl]
        simp only [Bool.false_eq_true, ↓reduceIte, enc_nil]
        exact runs_mono (by omega) (runs_ifZ_zero (w := w) (by rw [h8_18, hmod]) runs_skip)
      · have hx := emitQX_spec (m := m) (w := w) 14 22 23 24 25
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          ρ8 pos
          (by simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h22])
          (by simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h23])
          (by simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h24])
          (by simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h25])
          ⟨ρ rDst + k, by omega⟩ h8_14
        have hd := runs_dec_pos (w := w) (18 : Fin 26) ρ8 pos (by rw [h8_18]; omega)
        have hseq := runs_seq hx hd; simp only [List.append_nil] at hseq
        have hz18 : ρ8 18 - 1 = 0 := by rw [h8_18]; omega
        rw [hz18] at hseq
        rw [show (ρ rX / 2 ^ k % 2 == 1) = true by rw [show ρ rX / 2 ^ k % 2 = 1 by omega]; rfl]; simp only [↓reduceIte]
        have hout : encodeQuantumGates (compile m [AG.x (ρ rDst + k)]) =
            encodeQuantumGate (.x (⟨ρ rDst + k, by omega⟩ : Fin m)) := by
          simp [compile, encodeQuantumGates, AG.toQ, show ρ rDst + k < m by omega]
        rw [hout]
        exact runs_mono (by omega) (runs_ifZ_nz (by rw [h8_18]; omega) hseq)
    set ρ9 := setR ρ8 18 0
    have s10 := zeroReg_spec (w := w) (14 : Fin 26) (ρ rDst + k) ρ9 pos
      (by simp [ρ9, setR_other, h8_14])
    set ρ10 := setR ρ9 14 0
    have hρ10_eq : ρ10 = setR ρ 16 k := by
      funext i
      by_cases h6 : i = 16
      · subst h6; simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, setR_other, setR_same, h1_16]
      · rw [setR_other _ _ h6]
        by_cases h4 : i = 14
        · subst h4; simp [ρ10, setR_same, h14]
        · by_cases h5 : i = 15
          · subst h5; simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, setR_other, setR_same, h15]
          · by_cases h7 : i = 17
            · subst h7; simp [ρ10, ρ9, ρ8, ρ7, ρ6, setR_other, setR_same, h17]
            · by_cases h8 : i = 18
              · subst h8; simp [ρ10, ρ9, setR_other, setR_same, h18]
              · by_cases h9 : i = 19
                · subst h9; simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, setR_other, setR_same, h19]
                · simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1,
                    setR_other _ _ h4, setR_other _ _ h5, setR_other _ _ h6,
                    setR_other _ _ h7, setR_other _ _ h8, setR_other _ _ h9]
    have hstep := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5
      (runs_seq s6 (runs_seq s7 (runs_seq s8 (runs_seq s9 s10))))))))
    simp only [List.nil_append, List.append_nil] at hstep
    rw [hρ10_eq] at hstep
    have ih := emitLoadConstRevLoop_spec (m := m) (w := w) rX rDst hX hD k (setR ρ 16 k) pos
      (by simp [setR_other, h14]) (by simp [setR_other, h15]) (by simp [setR_same])
      (by simp [setR_other, h17]) (by simp [setR_other, h18]) (by simp [setR_other, h19])
      (by simp [setR_other, h21]) (by simp [setR_other, h22]) (by simp [setR_other, h23])
      (by simp [setR_other, h24]) (by simp [setR_other, h25])
      (by rw [setR_t3_lt14 _ _ _ (by decide) rDst hD]; omega) (by rw [setR_t3_lt14 _ _ _ (by decide) rX hX]; omega)
    rw [show setR ρ 16 k rX = ρ rX from setR_t3_lt14 _ _ _ (by decide) _ (by omega),
        show setR ρ 16 k rDst = ρ rDst from setR_t3_lt14 _ _ _ (by decide) _ (by omega)] at ih
    have hset : setR (setR ρ 16 k) 16 0 = setR ρ 16 0 := by
      funext i; by_cases hi : i = 16
      · subst hi; simp [setR_same]
      · simp [setR_other _ _ hi]
    rw [hset] at ih
    have hloop := runs_whileNZ_nz (by omega) hstep ih
    have hout : (loadConstG (ρ rX) (ρ rDst) (k + 1)).reverse =
        (if natBit (ρ rX) k then [AG.x (ρ rDst + k)] else []) ++
        (loadConstG (ρ rX) (ρ rDst) k).reverse := by
      change (loadConstG (ρ rX) (ρ rDst) k ++ if natBit (ρ rX) k then [AG.x (ρ rDst + k)] else []).reverse = _
      rw [List.reverse_append]; cases natBit (ρ rX) k <;> simp
    rw [hout, enc_app]
    have hdiv_le : ρ rX / 2 ^ k ≤ ρ rX := Nat.div_le_self _ _
    have hdiv2_le : ρ rX / 2 ^ k / 2 ≤ ρ rX := Nat.le_trans (Nat.div_le_self _ _) hdiv_le
    have h2_16 : ρ2 16 = k := by simp [ρ2, setR_other, h1_16]
    rw [h1X, h2_16, h6D, h7_16] at hloop
    have hcost_step :
        2 + (1 * (16 * ρ rX + 10) + 1 + (1 * (16 * k + 10) + 1 + (k * (20 * ρ rX + 25) + 2 +
          (10 * (ρ rX / 2 ^ k) + 2 + (6 * (ρ rX / 2 ^ k / 2) + 2 +
            (1 * (16 * ρ rDst + 10) + 1 + (1 * (16 * k + 10) + 1 + (114 * m + 35 + (6 * (ρ rDst + k) + 2))))))))) + 4 ≤
        (k + 1) * (20 * ρ rX + 25) + 40 * ρ rX + 200 * m + 180 := by
      have hk1 : k * (20 * ρ rX + 25) ≤ (k + 1) * (20 * ρ rX + 25) :=
        Nat.mul_le_mul_right _ (Nat.le_succ k)
      have hkm : k ≤ m := by omega
      have hdm' : ρ rDst ≤ m := by omega
      omega
    have hcost_ih :
        k * (k * (20 * ρ rX + 25) + 40 * ρ rX + 200 * m + 180) ≤
        k * ((k + 1) * (20 * ρ rX + 25) + 40 * ρ rX + 200 * m + 180) :=
      Nat.mul_le_mul_left k (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.mul_le_mul_right _ (Nat.le_succ k)) _) _) _)
    have hcost :
        2 + (1 * (16 * ρ rX + 10) + 1 + (1 * (16 * k + 10) + 1 + (k * (20 * ρ rX + 25) + 2 +
          (10 * (ρ rX / 2 ^ k) + 2 + (6 * (ρ rX / 2 ^ k / 2) + 2 +
            (1 * (16 * ρ rDst + 10) + 1 + (1 * (16 * k + 10) + 1 + (114 * m + 35 + (6 * (ρ rDst + k) + 2))))))))) +
          (k * (k * (20 * ρ rX + 25) + 40 * ρ rX + 200 * m + 180) + 2) + 4 ≤
        (k + 1) * ((k + 1) * (20 * ρ rX + 25) + 40 * ρ rX + 200 * m + 180) + 2 := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    exact runs_mono hcost hloop

theorem emitLoadConstRevAt_spec {m : Nat} {w : List OutSym} (rX rDst rCw : Fin 26)
    (hX : rX.val < 14) (hD : rDst.val < 14) (hC : rCw.val < 14)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ)
    (hdm : ρ rDst + ρ rCw ≤ m) (hxm : ρ rX ≤ m) :
    Runs w (emitLoadConstRevAt rX rDst rCw) ρ pos ρ pos
      (ρ rCw * (ρ rCw * (20 * ρ rX + 25) + 40 * ρ rX + 200 * m + 180) + 16 * m + 20)
      (encodeQuantumGates (compile m (loadConstG (ρ rX) (ρ rDst) (ρ rCw)).reverse)) := by
  have s1 := addCopies_spec (w := w) rCw 16 21 (fin_ne_of_lt (Nat.lt_trans hC (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hC (by decide))) (by decide) 1 ρ pos (hz 21 (by decide))
  set ρ1 := setR ρ 16 (ρ 16 + 1 * ρ rCw)
  have h1_16 : ρ1 16 = ρ rCw := by simp [ρ1, setR_same, hz 16 (by decide)]
  have h1X : ρ1 rX = ρ rX := setR_t3_lt14 _ _ _ (by decide) _ (by omega)
  have h1D : ρ1 rDst = ρ rDst := setR_t3_lt14 _ _ _ (by decide) _ (by omega)
  have s2 := emitLoadConstRevLoop_spec (m := m) (w := w) rX rDst hX hD (ρ rCw) ρ1 pos
    (by simp [ρ1, setR_other, hz 14 (by decide)])
    (by simp [ρ1, setR_other, hz 15 (by decide)])
    h1_16
    (by simp [ρ1, setR_other, hz 17 (by decide)])
    (by simp [ρ1, setR_other, hz 18 (by decide)])
    (by simp [ρ1, setR_other, hz 19 (by decide)])
    (by simp [ρ1, setR_other, hz 21 (by decide)])
    (by simp [ρ1, setR_other, hz 22 (by decide)])
    (by simp [ρ1, setR_other, hz 23 (by decide)])
    (by simp [ρ1, setR_other, hz 24 (by decide)])
    (by simp [ρ1, setR_other, hz 25 (by decide)])
    (by rw [h1D]; exact hdm) (by rw [h1X]; exact hxm)
  rw [h1X, h1D] at s2
  have hset : setR ρ1 16 0 = ρ := by
    funext i; by_cases hi : i = 16
    · subst hi; simp [setR_same, hz 16 (by decide)]
    · simp [ρ1, setR_other _ _ hi]
  rw [hset] at s2
  have hseq := runs_seq s1 s2; simp only [List.nil_append] at hseq
  exact runs_mono (by omega) hseq

/-! ## 4. `cincG` (fwd & rev) and `tallyFalseG` (fwd & rev) on `Stmt 25` -/

private def cincPre (ctrl acc p : Nat) : Nat → List AG
  | 0 => []
  | k + 1 => [.ccx ctrl acc p] ++ cincPre p (acc + 1) (p + 1) k

private def cincPost (ctrl acc p : Nat) : Nat → List AG
  | 0 => []
  | k + 1 => cincPost p (acc + 1) (p + 1) k ++ [.ccx ctrl acc p, .cx ctrl acc]

private def cincMidCtrl (ctrl p : Nat) : Nat → Nat
  | 0 => ctrl
  | k + 1 => p + k

private theorem cincG_decomp : ∀ (k ctrl acc p : Nat),
    cincG ctrl acc (k + 1) p =
      cincPre ctrl acc p k ++ [.cx (cincMidCtrl ctrl p k) (acc + k)] ++ cincPost ctrl acc p k
  | 0, ctrl, acc, p => by simp [cincG, cincPre, cincPost, cincMidCtrl]
  | k + 1, ctrl, acc, p => by
    unfold cincG cincPre cincPost
    rw [cincG_decomp k p (acc + 1) (p + 1)]
    have hmid : cincMidCtrl p (p + 1) k = cincMidCtrl ctrl p (k + 1) := by
      cases k <;> simp [cincMidCtrl]; omega
    rw [hmid, show acc + 1 + k = acc + (k + 1) by omega]
    simp only [List.append_assoc]

private theorem cincPost_rev_eq : ∀ (k ctrl acc p : Nat),
    (cincPost ctrl acc p k).reverse =
      match k with
      | 0 => []
      | j + 1 => [.cx ctrl acc, .ccx ctrl acc p] ++ (cincPost p (acc + 1) (p + 1) j).reverse
  | 0, _, _, _ => rfl
  | j + 1, ctrl, acc, p => by
    simp [cincPost, List.reverse_append]

private theorem cincPre_snoc : ∀ (k ctrl acc p : Nat),
    cincPre ctrl acc p (k + 1) =
      cincPre ctrl acc p k ++ [.ccx (cincMidCtrl ctrl p k) (acc + k) (p + k)]
  | 0, ctrl, acc, p => by simp [cincPre, cincMidCtrl]
  | k + 1, ctrl, acc, p => by
    unfold cincPre
    rw [cincPre_snoc k p (acc + 1) (p + 1)]
    have hmid : cincMidCtrl p (p + 1) k = cincMidCtrl ctrl p (k + 1) := by
      cases k <;> simp [cincMidCtrl]; omega
    rw [hmid, show acc + 1 + k = acc + (k + 1) by omega, show p + 1 + k = p + (k + 1) by omega]
    simp only [List.append_assoc]

private theorem cincPost_cons : ∀ (k ctrl acc p : Nat),
    cincPost ctrl acc p (k + 1) =
      [.ccx (cincMidCtrl ctrl p k) (acc + k) (p + k), .cx (cincMidCtrl ctrl p k) (acc + k)] ++
      cincPost ctrl acc p k
  | 0, ctrl, acc, p => by simp [cincPost, cincMidCtrl]
  | k + 1, ctrl, acc, p => by
    unfold cincPost
    rw [cincPost_cons k p (acc + 1) (p + 1)]
    have hmid : cincMidCtrl p (p + 1) k = cincMidCtrl ctrl p (k + 1) := by
      cases k <;> simp [cincMidCtrl]; omega
    rw [hmid, show acc + 1 + k = acc + (k + 1) by omega, show p + 1 + k = p + (k + 1) by omega]
    simp only [List.append_assoc]

/-- Emit `cincPre ctrl acc p k` with regs: `14 = ctrl, 15 = acc, 16 = p, 17 = k`.
    Advances `14 := cincMidCtrl ctrl p k`, `15 := acc + k`, `16 := p + k`, `17 := 0`. -/
private def emitCincPreLoop : Stmt 25 :=
  .whileNZ 17
    (.seq (emitQToffoli 14 15 16 22 23 24 25)
    (.seq (zeroReg 14)
    (.seq (addCopies 16 14 21 1)
    (.seq (.inc 15)
    (.seq (.inc 16) (.dec 17))))))

private theorem emitCincPreLoop_spec {m : Nat} {w : List OutSym} :
    ∀ k ctrl acc p (ρ : Regs 25) (pos : Nat),
      ρ 14 = ctrl → ρ 15 = acc → ρ 16 = p → ρ 17 = k →
      ρ 21 = 0 → ρ 22 = 0 → ρ 23 = 0 → ρ 24 = 0 → ρ 25 = 0 →
      ctrl < m → acc + k ≤ m → p + k ≤ m →
      (ctrl < p ∨ p + k ≤ ctrl) → (acc + k ≤ p ∨ p + k ≤ acc) →
      Runs w emitCincPreLoop ρ pos
        (setR (setR (setR (setR ρ 14 (cincMidCtrl ctrl p k)) 15 (acc + k)) 16 (p + k)) 17 0) pos
        (k * (370 * m + 120) + 2)
        (encodeQuantumGates (compile m (cincPre ctrl acc p k)))
  | 0, ctrl, acc, p, ρ, pos, h14, h15, h16, h17, _, _, _, _, _, _, _, _, _, _ => by
    have h0 : Runs w emitCincPreLoop ρ pos ρ pos 2 [] := runs_whileNZ_zero h17
    have heq : setR (setR (setR (setR ρ 14 (cincMidCtrl ctrl p 0)) 15 (acc + 0)) 16 (p + 0)) 17 0 = ρ := by
      funext i
      by_cases h7 : i = 17
      · subst h7; simp [setR_same, h17]
      · rw [setR_other _ _ h7]
        by_cases h6 : i = 16
        · subst h6; simp [setR_same, h16]
        · rw [setR_other _ _ h6]
          by_cases h5 : i = 15
          · subst h5; simp [setR_same, h15]
          · rw [setR_other _ _ h5]
            by_cases h4 : i = 14
            · subst h4; simp [setR_same, cincMidCtrl, h14]
            · rw [setR_other _ _ h4]
    rw [heq]; simpa [cincPre, cincPost, enc_nil] using h0
  | k + 1, ctrl, acc, p, ρ, pos, h14, h15, h16, h17, h21, h22, h23, h24, h25, hcm, ham, hpm, hcp, hap => by
    have hcp0 : ctrl ≠ p := by omega
    have hap0 : acc ≠ p := by omega
    have s1 := emitQToffoli_spec (m := m) (w := w) 14 15 16 22 23 24 25
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      ρ pos h22 h23 h24 h25 ⟨ctrl, hcm⟩ ⟨acc, by omega⟩ ⟨p, by omega⟩
      (Fin.ne_of_val_ne hcp0) (Fin.ne_of_val_ne hap0) h14 h15 h16
    have s2 := zeroReg_spec (w := w) (14 : Fin 26) ctrl ρ pos h14
    set ρ2 := setR ρ 14 0
    have s3 := addCopies_spec (w := w) (16 : Fin 26) 14 21 (by decide) (by decide) (by decide) 1 ρ2 pos
      (by simp [ρ2, setR_other, h21])
    set ρ3 := setR ρ2 14 (ρ2 14 + 1 * ρ2 16)
    have s4 := runs_inc (w := w) (15 : Fin 26) ρ3 pos
    set ρ4 := setR ρ3 15 (ρ3 15 + 1)
    have s5 := runs_inc (w := w) (16 : Fin 26) ρ4 pos
    set ρ5 := setR ρ4 16 (ρ4 16 + 1)
    have s6 := runs_dec (w := w) (17 : Fin 26) ρ5 pos
    set ρ6 := setR ρ5 17 (ρ5 17 - 1)
    have hstep := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 s6))))
    simp only [List.append_nil] at hstep
    have ih := emitCincPreLoop_spec (m := m) (w := w) k p (acc + 1) (p + 1) ρ6 pos
      (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, setR_other, setR_same, h16])
      (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, setR_other, setR_same, h15])
      (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, setR_other, setR_same, h16])
      (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, setR_other, setR_same, h17])
      (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, setR_other, h21])
      (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, setR_other, h22])
      (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, setR_other, h23])
      (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, setR_other, h24])
      (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, setR_other, h25])
      (by omega) (by omega) (by omega) (Or.inl (by omega)) (by omega)
    have hloop := runs_whileNZ_nz (by omega) hstep ih
    have hout : encodeQuantumGates (compile m (cincPre ctrl acc p (k + 1))) =
        encodeQuantumGate (.toffoli ⟨ctrl, hcm⟩ ⟨acc, by omega⟩ ⟨p, by omega⟩
          (Fin.ne_of_val_ne hcp0) (Fin.ne_of_val_ne hap0)) ++
        encodeQuantumGates (compile m (cincPre p (acc + 1) (p + 1) k)) := by
      change encodeQuantumGates (compile m ([AG.ccx ctrl acc p] ++ cincPre p (acc + 1) (p + 1) k)) = _
      rw [enc_app, encodeQuantumGates_compile_ccx hcm (by omega) (by omega) hcp0 hap0 []]
      simp [compile, encodeQuantumGates]
    rw [hout]
    have hmid : cincMidCtrl p (p + 1) k = cincMidCtrl ctrl p (k + 1) := by
      cases k <;> simp [cincMidCtrl]; omega
    have hreg :
        setR (setR (setR (setR ρ6 14 (cincMidCtrl p (p + 1) k)) 15 (acc + 1 + k)) 16 (p + 1 + k)) 17 0 =
        setR (setR (setR (setR ρ 14 (cincMidCtrl ctrl p (k + 1))) 15 (acc + (k + 1))) 16 (p + (k + 1))) 17 0 := by
      rw [hmid, show acc + 1 + k = acc + (k + 1) by omega, show p + 1 + k = p + (k + 1) by omega]
      funext i
      by_cases h7 : i = 17
      · subst h7; simp [setR_same]
      · rw [setR_other _ _ h7, setR_other _ _ h7]
        by_cases h6 : i = 16
        · subst h6; simp [setR_same]
        · rw [setR_other _ _ h6, setR_other _ _ h6]
          by_cases h5 : i = 15
          · subst h5; simp [setR_same]
          · rw [setR_other _ _ h5, setR_other _ _ h5]
            by_cases h4 : i = 14
            · subst h4; simp [setR_same]
            · simp [ρ6, ρ5, ρ4, ρ3, ρ2, setR_other _ _ h7, setR_other _ _ h6,
                setR_other _ _ h5, setR_other _ _ h4]
    rw [hreg] at hloop
    have h2_16 : ρ2 16 = p := by simp [ρ2, setR_other, h16]
    rw [h2_16] at hloop
    exact runs_mono (by rw [Nat.add_mul, Nat.one_mul]; omega) hloop

/-- Emit `cincPost ctrl acc p k` with regs: `14 = cincMidCtrl ctrl p k, 15 = acc + k, 16 = p + k, 17 = k`.
    Uses `rCtrl < 14` to restore `ctrl` on the final step (`k = 1`). -/
private def emitCincPostLoop (rCtrl : Fin 26) : Stmt 25 :=
  .whileNZ 17
    (.seq (.dec 17)
    (.seq (.dec 15)
    (.seq (.dec 16)
    (.seq (zeroReg 14)
    (.seq (.ifZ 17 (addCopies rCtrl 14 21 1) (.seq (addCopies 16 14 21 1) (.dec 14)))
    (.seq (emitQToffoli 14 15 16 22 23 24 25)
          (emitQCNOT 14 15 22 23 24 25)))))))

private theorem emitCincPostLoop_spec {m : Nat} {w : List OutSym} (rCtrl : Fin 26) (hC : rCtrl.val < 14) :
    ∀ k acc p (ρ : Regs 25) (pos : Nat),
      ρ 14 = cincMidCtrl (ρ rCtrl) p k → ρ 15 = acc + k → ρ 16 = p + k → ρ 17 = k →
      ρ 21 = 0 → ρ 22 = 0 → ρ 23 = 0 → ρ 24 = 0 → ρ 25 = 0 →
      ρ rCtrl < m → acc + k ≤ m → p + k ≤ m →
      (ρ rCtrl < p ∨ p + k ≤ ρ rCtrl) → (ρ rCtrl < acc ∨ acc + k ≤ ρ rCtrl) →
      (acc + k ≤ p ∨ p + k ≤ acc) →
      Runs w (emitCincPostLoop rCtrl) ρ pos
        (setR (setR (setR (setR ρ 14 (ρ rCtrl)) 15 acc) 16 p) 17 0) pos
        (k * (600 * m + 180) + 2)
        (encodeQuantumGates (compile m (cincPost (ρ rCtrl) acc p k)))
  | 0, acc, p, ρ, pos, h14, h15, h16, h17, _, _, _, _, _, _, _, _, _, _, _ => by
    have h0 : Runs w (emitCincPostLoop rCtrl) ρ pos ρ pos 2 [] := runs_whileNZ_zero h17
    have heq : setR (setR (setR (setR ρ 14 (ρ rCtrl)) 15 acc) 16 p) 17 0 = ρ := by
      funext i
      by_cases h7 : i = 17
      · subst h7; simp [setR_same, h17]
      · rw [setR_other _ _ h7]
        by_cases h6 : i = 16
        · subst h6; simp [setR_same, h16]
        · rw [setR_other _ _ h6]
          by_cases h5 : i = 15
          · subst h5; simp [setR_same, h15]
          · rw [setR_other _ _ h5]
            by_cases h4 : i = 14
            · subst h4; simp [setR_same, cincMidCtrl] at h14 ⊢; exact h14.symm
            · rw [setR_other _ _ h4]
    rw [heq]; simpa [cincPre, cincPost, enc_nil] using h0
  | k + 1, acc, p, ρ, pos, h14, h15, h16, h17, h21, h22, h23, h24, h25, hcm, ham, hpm, hcp, hca, hap => by
    have s1 := runs_dec_pos (w := w) (17 : Fin 26) ρ pos (by omega)
    set ρ1 := setR ρ 17 (ρ 17 - 1)
    have s2 := runs_dec (w := w) (15 : Fin 26) ρ1 pos
    set ρ2 := setR ρ1 15 (ρ1 15 - 1)
    have s3 := runs_dec (w := w) (16 : Fin 26) ρ2 pos
    set ρ3 := setR ρ2 16 (ρ2 16 - 1)
    have h3_14 : ρ3 14 = cincMidCtrl (ρ rCtrl) p (k + 1) := by simp [ρ3, ρ2, ρ1, setR_other, h14]
    have s4 := zeroReg_spec (w := w) (14 : Fin 26) (cincMidCtrl (ρ rCtrl) p (k + 1)) ρ3 pos h3_14
    set ρ4 := setR ρ3 14 0
    have h4_15 : ρ4 15 = acc + k := by simp [ρ4, ρ3, ρ2, ρ1, setR_other, setR_same, h15]
    have h4_16 : ρ4 16 = p + k := by simp [ρ4, ρ3, ρ2, ρ1, setR_other, setR_same, h16]
    have h4_17 : ρ4 17 = k := by simp [ρ4, ρ3, ρ2, ρ1, setR_other, setR_same, h17]
    have h4C : ρ4 rCtrl = ρ rCtrl := by
      simp only [ρ4, ρ3, ρ2, ρ1]; repeat rw [setR_t3_lt14 _ _ _ (by decide) _ (by omega)]
    have s5 : Runs w (.ifZ 17 (addCopies rCtrl 14 21 1) (.seq (addCopies 16 14 21 1) (.dec 14)))
        ρ4 pos (setR ρ4 14 (cincMidCtrl (ρ rCtrl) p k)) pos (16 * m + 25) [] := by
      cases k with
      | zero =>
        have ha := addCopies_spec (w := w) rCtrl 14 21 (fin_ne_of_lt hC)
          (fin_ne_of_lt (Nat.lt_trans hC (by decide))) (by decide) 1 ρ4 pos
          (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, h21])
        simp only [ρ4, setR_same, Nat.zero_add, Nat.one_mul, h4C] at ha
        exact runs_mono (by omega) (runs_ifZ_zero h4_17 ha)
      | succ j =>
        have ha := addCopies_spec (w := w) (16 : Fin 26) 14 21 (by decide) (by decide) (by decide) 1 ρ4 pos
          (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, h21])
        set ρ4a := setR ρ4 14 (ρ4 14 + 1 * ρ4 16)
        have h4a_14 : ρ4a 14 = p + (j + 1) := by simp [ρ4a, ρ4, setR_same, h4_16]
        have hd := runs_dec_pos (w := w) (14 : Fin 26) ρ4a pos (by omega)
        have hseq := runs_seq ha hd; simp only [List.nil_append] at hseq
        have hset : setR ρ4a 14 (ρ4a 14 - 1) = setR ρ4 14 (cincMidCtrl (ρ rCtrl) p (j + 1)) := by
          funext i; by_cases hi : i = 14
          · subst hi; simp [setR_same, h4a_14, cincMidCtrl]
          · simp [ρ4a, setR_other _ _ hi]
        rw [hset, h4_16] at hseq
        exact runs_mono (by omega) (runs_ifZ_nz (by omega) hseq)
    set ρ5 := setR ρ4 14 (cincMidCtrl (ρ rCtrl) p k)
    have hmc_lt : cincMidCtrl (ρ rCtrl) p k < m := by
      cases k <;> simp [cincMidCtrl] <;> omega
    have hmc_ne_p : cincMidCtrl (ρ rCtrl) p k ≠ p + k := by
      cases k <;> simp [cincMidCtrl] <;> omega
    have hmc_ne_a : cincMidCtrl (ρ rCtrl) p k ≠ acc + k := by
      cases k <;> simp [cincMidCtrl] <;> omega
    have ha_ne_p : acc + k ≠ p + k := by omega
    have s6 := emitQToffoli_spec (m := m) (w := w) 14 15 16 22 23 24 25
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      ρ5 pos
      (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h22])
      (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h23])
      (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h24])
      (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h25])
      ⟨cincMidCtrl (ρ rCtrl) p k, hmc_lt⟩ ⟨acc + k, by omega⟩ ⟨p + k, by omega⟩
      (Fin.ne_of_val_ne hmc_ne_p) (Fin.ne_of_val_ne ha_ne_p)
      (by simp [ρ5, setR_same])
      (by simp [ρ5, setR_other, h4_15])
      (by simp [ρ5, setR_other, h4_16])
    have s7 := emitQCNOT_spec (m := m) (w := w) 14 15 22 23 24 25
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      ρ5 pos
      (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h22])
      (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h23])
      (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h24])
      (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h25])
      ⟨cincMidCtrl (ρ rCtrl) p k, hmc_lt⟩ ⟨acc + k, by omega⟩
      (Fin.ne_of_val_ne hmc_ne_a)
      (by simp [ρ5, setR_same])
      (by simp [ρ5, setR_other, h4_15])
    have hstep := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6 s7)))))
    simp only [List.nil_append] at hstep
    have h5C : ρ5 rCtrl = ρ rCtrl := by simp only [ρ5]; rw [setR_t3_lt14 _ _ _ (by decide) _ (by omega)]; exact h4C
    have ih := emitCincPostLoop_spec (m := m) (w := w) rCtrl hC k acc p ρ5 pos
      (by rw [h5C]; simp [ρ5, setR_same])
      (by simp [ρ5, setR_other, h4_15])
      (by simp [ρ5, setR_other, h4_16])
      (by simp [ρ5, setR_other, h4_17])
      (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h21])
      (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h22])
      (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h23])
      (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h24])
      (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h25])
      (by rw [h5C]; exact hcm) (by omega) (by omega)
      (by rw [h5C]; omega) (by rw [h5C]; omega) (by omega)
    rw [h5C] at ih
    have hloop := runs_whileNZ_nz (by omega) hstep ih
    rw [cincPost_cons k (ρ rCtrl) acc p, enc_app]
    have hout : encodeQuantumGates (compile m
        [AG.ccx (cincMidCtrl (ρ rCtrl) p k) (acc + k) (p + k),
         AG.cx (cincMidCtrl (ρ rCtrl) p k) (acc + k)]) =
        encodeQuantumGate (.toffoli ⟨cincMidCtrl (ρ rCtrl) p k, hmc_lt⟩ ⟨acc + k, by omega⟩ ⟨p + k, by omega⟩
          (Fin.ne_of_val_ne hmc_ne_p) (Fin.ne_of_val_ne ha_ne_p)) ++
        encodeQuantumGate (.cnot ⟨cincMidCtrl (ρ rCtrl) p k, hmc_lt⟩ ⟨acc + k, by omega⟩
          (Fin.ne_of_val_ne hmc_ne_a)) := by
      rw [encodeQuantumGates_compile_ccx hmc_lt (by omega) (by omega) hmc_ne_p ha_ne_p,
          encodeQuantumGates_compile_cx hmc_lt (by omega) hmc_ne_a []]
      simp [compile, encodeQuantumGates]
    rw [hout]
    have hreg :
        setR (setR (setR (setR ρ5 14 (ρ rCtrl)) 15 acc) 16 p) 17 0 =
        setR (setR (setR (setR ρ 14 (ρ rCtrl)) 15 acc) 16 p) 17 0 := by
      funext i
      by_cases h7 : i = 17
      · subst h7; simp [setR_same]
      · rw [setR_other _ _ h7, setR_other _ _ h7]
        by_cases h6 : i = 16
        · subst h6; simp [setR_same]
        · rw [setR_other _ _ h6, setR_other _ _ h6]
          by_cases h5 : i = 15
          · subst h5; simp [setR_same]
          · rw [setR_other _ _ h5, setR_other _ _ h5]
            by_cases h4 : i = 14
            · subst h4; simp [setR_same]
            · simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other _ _ h7, setR_other _ _ h6,
                setR_other _ _ h5, setR_other _ _ h4]
    rw [hreg] at hloop
    have hmc1 : cincMidCtrl (ρ rCtrl) p (k + 1) ≤ m := by simp [cincMidCtrl]; omega
    exact runs_mono (by rw [Nat.add_mul, Nat.one_mul]; omega) hloop

/-- State-preserving `cincG (ρ rCtrl) (ρ rAcc) (ρ rCw) (ρ rP)` on `Stmt 25`. -/
def emitCincAt (rCtrl rAcc rCw rP : Fin 26) : Stmt 25 :=
  .ifZ rCw .skip
    (.seq (addCopies rCtrl 14 21 1)
    (.seq (addCopies rAcc 15 21 1)
    (.seq (addCopies rP 16 21 1)
    (.seq (addCopies rCw 17 21 1)
    (.seq (.dec 17)
    (.seq emitCincPreLoop
    (.seq (emitQCNOT 14 15 22 23 24 25)
    (.seq (addCopies rCw 17 21 1)
    (.seq (.dec 17)
    (.seq (emitCincPostLoop rCtrl)
          zeroTier3))))))))))

theorem emitCincAt_spec {m : Nat} {w : List OutSym} (rCtrl rAcc rCw rP : Fin 26)
    (hC : rCtrl.val < 14) (hA : rAcc.val < 14) (hW : rCw.val < 14) (hP : rP.val < 14)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ)
    (hcm : ρ rCtrl < m) (ham : ρ rAcc + ρ rCw ≤ m) (hpm : ρ rP + ρ rCw ≤ m)
    (hcp : ρ rCtrl < ρ rP ∨ ρ rP + ρ rCw ≤ ρ rCtrl)
    (hca : ρ rCtrl < ρ rAcc ∨ ρ rAcc + ρ rCw ≤ ρ rCtrl)
    (hap : ρ rAcc + ρ rCw ≤ ρ rP ∨ ρ rP + ρ rCw ≤ ρ rAcc) :
    Runs w (emitCincAt rCtrl rAcc rCw rP) ρ pos ρ pos
      (ρ rCw * (970 * m + 320) + 650 * m + 450)
      (encodeQuantumGates (compile m (cincG (ρ rCtrl) (ρ rAcc) (ρ rCw) (ρ rP)))) := by
  cases hcw : ρ rCw with
  | zero =>
    simp only [cincG, enc_nil]
    exact runs_mono (by omega) (runs_ifZ_zero hcw runs_skip)
  | succ k =>
    have s1 := addCopies_spec (w := w) rCtrl 14 21 (fin_ne_of_lt hC)
      (fin_ne_of_lt (Nat.lt_trans hC (by decide))) (by decide) 1 ρ pos (hz 21 (by decide))
    set ρ1 := setR ρ 14 (ρ 14 + 1 * ρ rCtrl)
    have s2 := addCopies_spec (w := w) rAcc 15 21 (fin_ne_of_lt (Nat.lt_trans hA (by decide)))
      (fin_ne_of_lt (Nat.lt_trans hA (by decide))) (by decide) 1 ρ1 pos (by simp [ρ1, setR_other, hz 21 (by decide)])
    set ρ2 := setR ρ1 15 (ρ1 15 + 1 * ρ1 rAcc)
    have s3 := addCopies_spec (w := w) rP 16 21 (fin_ne_of_lt (Nat.lt_trans hP (by decide)))
      (fin_ne_of_lt (Nat.lt_trans hP (by decide))) (by decide) 1 ρ2 pos (by simp [ρ2, ρ1, setR_other, hz 21 (by decide)])
    set ρ3 := setR ρ2 16 (ρ2 16 + 1 * ρ2 rP)
    have s4 := addCopies_spec (w := w) rCw 17 21 (fin_ne_of_lt (Nat.lt_trans hW (by decide)))
      (fin_ne_of_lt (Nat.lt_trans hW (by decide))) (by decide) 1 ρ3 pos (by simp [ρ3, ρ2, ρ1, setR_other, hz 21 (by decide)])
    set ρ4 := setR ρ3 17 (ρ3 17 + 1 * ρ3 rCw)
    have h1A : ρ1 rAcc = ρ rAcc := setR_t3_lt14 _ _ _ (by decide) _ (by omega)
    have h2P : ρ2 rP = ρ rP := by simp only [ρ2, ρ1]; repeat rw [setR_t3_lt14 _ _ _ (by decide) _ (by omega)]
    have h3W : ρ3 rCw = k + 1 := by simp only [ρ3, ρ2, ρ1]; rw [setR_t3_lt14 _ 16 _ (by decide) rCw hW, setR_t3_lt14 _ 15 _ (by decide) rCw hW, setR_t3_lt14 _ 14 _ (by decide) rCw hW]; exact hcw
    have h4_17 : ρ4 17 = k + 1 := by simp [ρ4, setR_same, h3W]; simp [ρ3, ρ2, ρ1, setR_other, hz 17 (by decide)]
    have s5 := runs_dec_pos (w := w) (17 : Fin 26) ρ4 pos (by omega)
    set ρ5 := setR ρ4 17 (ρ4 17 - 1)
    have s6 := emitCincPreLoop_spec (m := m) (w := w) k (ρ rCtrl) (ρ rAcc) (ρ rP) ρ5 pos
      (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, setR_same, hz 14 (by decide)])
      (by simp [ρ5, ρ4, ρ3, setR_other]; simp [ρ2, setR_same, h1A]; simp [ρ1, setR_other, hz 15 (by decide)])
      (by simp [ρ5, ρ4, setR_other]; simp [ρ3, setR_same, h2P]; simp [ρ2, ρ1, setR_other, hz 16 (by decide)])
      (by simp [ρ5, setR_same, h4_17])
      (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 21 (by decide)])
      (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 22 (by decide)])
      (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 23 (by decide)])
      (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 24 (by decide)])
      (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 25 (by decide)])
      hcm (by omega) (by omega) (by omega) (by omega)
    set ρ6 := setR (setR (setR (setR ρ5 14 (cincMidCtrl (ρ rCtrl) (ρ rP) k)) 15 (ρ rAcc + k)) 16 (ρ rP + k)) 17 0
    have hmc_lt : cincMidCtrl (ρ rCtrl) (ρ rP) k < m := by cases k <;> simp [cincMidCtrl] <;> omega
    have hmc_ne_a : cincMidCtrl (ρ rCtrl) (ρ rP) k ≠ ρ rAcc + k := by cases k <;> simp [cincMidCtrl] <;> omega
    have s7 := emitQCNOT_spec (m := m) (w := w) 14 15 22 23 24 25
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      ρ6 pos
      (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 22 (by decide)])
      (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 23 (by decide)])
      (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 24 (by decide)])
      (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 25 (by decide)])
      ⟨cincMidCtrl (ρ rCtrl) (ρ rP) k, hmc_lt⟩ ⟨ρ rAcc + k, by omega⟩
      (Fin.ne_of_val_ne hmc_ne_a)
      (by simp [ρ6, setR_other, setR_same])
      (by simp [ρ6, setR_other, setR_same])
    have h6W : ρ6 rCw = k + 1 := by
      simp only [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; repeat rw [setR_t3_lt14 _ _ _ (by decide) _ (by omega)]
      exact hcw
    have s8 := addCopies_spec (w := w) rCw 17 21 (fin_ne_of_lt (Nat.lt_trans hW (by decide)))
      (fin_ne_of_lt (Nat.lt_trans hW (by decide))) (by decide) 1 ρ6 pos
      (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 21 (by decide)])
    set ρ7 := setR ρ6 17 (ρ6 17 + 1 * ρ6 rCw)
    have h7_17 : ρ7 17 = k + 1 := by simp [ρ7, ρ6, setR_same, h6W]
    have s9 := runs_dec_pos (w := w) (17 : Fin 26) ρ7 pos (by omega)
    set ρ8 := setR ρ7 17 (ρ7 17 - 1)
    have h8C : ρ8 rCtrl = ρ rCtrl := by
      simp only [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; repeat rw [setR_t3_lt14 _ _ _ (by decide) _ (by omega)]
    have s10 := emitCincPostLoop_spec (m := m) (w := w) rCtrl hC k (ρ rAcc) (ρ rP) ρ8 pos
      (by rw [h8C]; simp [ρ8, ρ7, ρ6, setR_other, setR_same])
      (by simp [ρ8, ρ7, ρ6, setR_other, setR_same])
      (by simp [ρ8, ρ7, ρ6, setR_other, setR_same])
      (by simp [ρ8, setR_same, h7_17])
      (by simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 21 (by decide)])
      (by simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 22 (by decide)])
      (by simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 23 (by decide)])
      (by simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 24 (by decide)])
      (by simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 25 (by decide)])
      (by rw [h8C]; exact hcm) (by omega) (by omega)
      (by rw [h8C]; omega) (by rw [h8C]; omega) (by omega)
    rw [h8C] at s10
    set ρ9 := setR (setR (setR (setR ρ8 14 (ρ rCtrl)) 15 (ρ rAcc)) 16 (ρ rP)) 17 0
    have s11 := zeroTier3_spec (w := w) ρ ρ9 pos m hz
      (fun i hi => by
        simp only [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; repeat rw [setR_t3_lt14 _ _ _ (by decide) _ (by omega)])
      (fun i hi => by
        simp only [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; repeat rw [setR_t3_ge22 _ _ _ (by decide) i hi]
        exact hz i (by omega))
      (fun i hi1 hi2 => by
        rcases i with ⟨v, hv⟩; dsimp only at hi1 hi2
        have : v = 14 ∨ v = 15 ∨ v = 16 ∨ v = 17 ∨ v = 18 ∨ v = 19 ∨ v = 20 ∨ v = 21 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · change ρ9 14 ≤ m; simp [ρ9, setR_other, setR_same]; omega
        · change ρ9 15 ≤ m; simp [ρ9, setR_other, setR_same]; omega
        · change ρ9 16 ≤ m; simp [ρ9, setR_other, setR_same]; omega
        · change ρ9 17 ≤ m; simp [ρ9, setR_same]
        · simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 18 (by decide)]
        · simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 19 (by decide)]
        · simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 20 (by decide)]
        · simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 21 (by decide)])
    have hbody := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5
      (runs_seq s6 (runs_seq s7 (runs_seq s8 (runs_seq s9 (runs_seq s10 s11)))))))))
    simp only [List.nil_append, List.append_nil] at hbody
    have hfull := runs_ifZ_nz (t := .skip) (by omega : ρ rCw ≠ 0) hbody
    rw [cincG_decomp k (ρ rCtrl) (ρ rAcc) (ρ rP), enc_app, enc_app]
    have hmid_out : encodeQuantumGates (compile m [AG.cx (cincMidCtrl (ρ rCtrl) (ρ rP) k) (ρ rAcc + k)]) =
        encodeQuantumGate (.cnot ⟨cincMidCtrl (ρ rCtrl) (ρ rP) k, hmc_lt⟩ ⟨ρ rAcc + k, by omega⟩
          (Fin.ne_of_val_ne hmc_ne_a)) := by
      rw [encodeQuantumGates_compile_cx hmc_lt (by omega) hmc_ne_a []]
      simp [compile, encodeQuantumGates]
    rw [hmid_out, List.append_assoc]
    rw [h1A, h2P, h3W, h6W] at hfull
    have hkl : k * (370 * m + 120) + k * (600 * m + 180) ≤ k * (970 * m + 320) := by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left k (by omega)
    exact runs_mono (by rw [Nat.add_mul, Nat.one_mul]; omega) hfull

/-- Emit `(cincPost ctrl acc p k).reverse` on `Stmt 25`: forward loop `j = 0 .. k - 1`
    emitting `.cx, .ccx`. -/
private def emitCincPostRevLoop : Stmt 25 :=
  .whileNZ 17
    (.seq (emitQCNOT 14 15 22 23 24 25)
    (.seq (emitQToffoli 14 15 16 22 23 24 25)
    (.seq (zeroReg 14)
    (.seq (addCopies 16 14 21 1)
    (.seq (.inc 15)
    (.seq (.inc 16) (.dec 17)))))))

private theorem emitCincPostRevLoop_spec {m : Nat} {w : List OutSym} :
    ∀ k ctrl acc p (ρ : Regs 25) (pos : Nat),
      ρ 14 = ctrl → ρ 15 = acc → ρ 16 = p → ρ 17 = k →
      ρ 21 = 0 → ρ 22 = 0 → ρ 23 = 0 → ρ 24 = 0 → ρ 25 = 0 →
      ctrl < m → acc + k ≤ m → p + k ≤ m →
      (ctrl < p ∨ p + k ≤ ctrl) → (ctrl < acc ∨ acc + k ≤ ctrl) →
      (acc + k ≤ p ∨ p + k ≤ acc) →
      Runs w emitCincPostRevLoop ρ pos
        (setR (setR (setR (setR ρ 14 (cincMidCtrl ctrl p k)) 15 (acc + k)) 16 (p + k)) 17 0) pos
        (k * (600 * m + 180) + 2)
        (encodeQuantumGates (compile m (cincPost ctrl acc p k).reverse))
  | 0, ctrl, acc, p, ρ, pos, h14, h15, h16, h17, _, _, _, _, _, _, _, _, _, _, _ => by
    have h0 : Runs w emitCincPostRevLoop ρ pos ρ pos 2 [] := runs_whileNZ_zero h17
    have heq : setR (setR (setR (setR ρ 14 (cincMidCtrl ctrl p 0)) 15 (acc + 0)) 16 (p + 0)) 17 0 = ρ := by
      funext i
      by_cases h7 : i = 17
      · subst h7; simp [setR_same, h17]
      · rw [setR_other _ _ h7]
        by_cases h6 : i = 16
        · subst h6; simp [setR_same, h16]
        · rw [setR_other _ _ h6]
          by_cases h5 : i = 15
          · subst h5; simp [setR_same, h15]
          · rw [setR_other _ _ h5]
            by_cases h4 : i = 14
            · subst h4; simp [setR_same, cincMidCtrl, h14]
            · rw [setR_other _ _ h4]
    rw [heq]; simpa [cincPre, cincPost, enc_nil] using h0
  | k + 1, ctrl, acc, p, ρ, pos, h14, h15, h16, h17, h21, h22, h23, h24, h25, hcm, ham, hpm, hcp, hca, hap => by
    have hcp0 : ctrl ≠ p := by omega
    have hca0 : ctrl ≠ acc := by omega
    have hap0 : acc ≠ p := by omega
    have s0 := emitQCNOT_spec (m := m) (w := w) 14 15 22 23 24 25
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      ρ pos h22 h23 h24 h25 ⟨ctrl, hcm⟩ ⟨acc, by omega⟩ (Fin.ne_of_val_ne hca0) h14 h15
    have s1 := emitQToffoli_spec (m := m) (w := w) 14 15 16 22 23 24 25
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      ρ pos h22 h23 h24 h25 ⟨ctrl, hcm⟩ ⟨acc, by omega⟩ ⟨p, by omega⟩
      (Fin.ne_of_val_ne hcp0) (Fin.ne_of_val_ne hap0) h14 h15 h16
    have s2 := zeroReg_spec (w := w) (14 : Fin 26) ctrl ρ pos h14
    set ρ2 := setR ρ 14 0
    have s3 := addCopies_spec (w := w) (16 : Fin 26) 14 21 (by decide) (by decide) (by decide) 1 ρ2 pos
      (by simp [ρ2, setR_other, h21])
    set ρ3 := setR ρ2 14 (ρ2 14 + 1 * ρ2 16)
    have s4 := runs_inc (w := w) (15 : Fin 26) ρ3 pos
    set ρ4 := setR ρ3 15 (ρ3 15 + 1)
    have s5 := runs_inc (w := w) (16 : Fin 26) ρ4 pos
    set ρ5 := setR ρ4 16 (ρ4 16 + 1)
    have s6 := runs_dec (w := w) (17 : Fin 26) ρ5 pos
    set ρ6 := setR ρ5 17 (ρ5 17 - 1)
    have hstep := runs_seq s0 (runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 s6)))))
    simp only [List.append_nil] at hstep
    have ih := emitCincPostRevLoop_spec (m := m) (w := w) k p (acc + 1) (p + 1) ρ6 pos
      (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, setR_other, setR_same, h16])
      (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, setR_other, setR_same, h15])
      (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, setR_other, setR_same, h16])
      (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, setR_other, setR_same, h17])
      (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, setR_other, h21])
      (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, setR_other, h22])
      (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, setR_other, h23])
      (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, setR_other, h24])
      (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, setR_other, h25])
      (by omega) (by omega) (by omega) (Or.inl (by omega)) (by omega) (by omega)
    have hloop := runs_whileNZ_nz (by omega) hstep ih
    rw [cincPost_rev_eq (k + 1) ctrl acc p]; dsimp only
    rw [enc_app]
    have hout : encodeQuantumGates (compile m [AG.cx ctrl acc, AG.ccx ctrl acc p]) =
        encodeQuantumGate (.cnot ⟨ctrl, hcm⟩ ⟨acc, by omega⟩ (Fin.ne_of_val_ne hca0)) ++
        encodeQuantumGate (.toffoli ⟨ctrl, hcm⟩ ⟨acc, by omega⟩ ⟨p, by omega⟩
          (Fin.ne_of_val_ne hcp0) (Fin.ne_of_val_ne hap0)) := by
      rw [encodeQuantumGates_compile_cx hcm (by omega) hca0,
          encodeQuantumGates_compile_ccx hcm (by omega) (by omega) hcp0 hap0 []]
      simp [compile, encodeQuantumGates]
    rw [hout]
    have hmid : cincMidCtrl p (p + 1) k = cincMidCtrl ctrl p (k + 1) := by
      cases k <;> simp [cincMidCtrl]; omega
    have hreg :
        setR (setR (setR (setR ρ6 14 (cincMidCtrl p (p + 1) k)) 15 (acc + 1 + k)) 16 (p + 1 + k)) 17 0 =
        setR (setR (setR (setR ρ 14 (cincMidCtrl ctrl p (k + 1))) 15 (acc + (k + 1))) 16 (p + (k + 1))) 17 0 := by
      rw [hmid, show acc + 1 + k = acc + (k + 1) by omega, show p + 1 + k = p + (k + 1) by omega]
      funext i
      by_cases h7 : i = 17
      · subst h7; simp [setR_same]
      · rw [setR_other _ _ h7, setR_other _ _ h7]
        by_cases h6 : i = 16
        · subst h6; simp [setR_same]
        · rw [setR_other _ _ h6, setR_other _ _ h6]
          by_cases h5 : i = 15
          · subst h5; simp [setR_same]
          · rw [setR_other _ _ h5, setR_other _ _ h5]
            by_cases h4 : i = 14
            · subst h4; simp [setR_same]
            · simp [ρ6, ρ5, ρ4, ρ3, ρ2, setR_other _ _ h7, setR_other _ _ h6,
                setR_other _ _ h5, setR_other _ _ h4]
    rw [hreg] at hloop
    have h2_16 : ρ2 16 = p := by simp [ρ2, setR_other, h16]
    rw [h2_16] at hloop
    exact runs_mono (by rw [Nat.add_mul, Nat.one_mul]; omega) hloop

/-- Emit `(cincPre ctrl acc p k).reverse` on `Stmt 25`: backward loop emitting `.ccx`. -/
private def emitCincPreRevLoop (rCtrl : Fin 26) : Stmt 25 :=
  .whileNZ 17
    (.seq (.dec 17)
    (.seq (.dec 15)
    (.seq (.dec 16)
    (.seq (zeroReg 14)
    (.seq (.ifZ 17 (addCopies rCtrl 14 21 1) (.seq (addCopies 16 14 21 1) (.dec 14)))
          (emitQToffoli 14 15 16 22 23 24 25))))))

private theorem emitCincPreRevLoop_spec {m : Nat} {w : List OutSym} (rCtrl : Fin 26) (hC : rCtrl.val < 14) :
    ∀ k acc p (ρ : Regs 25) (pos : Nat),
      ρ 14 = cincMidCtrl (ρ rCtrl) p k → ρ 15 = acc + k → ρ 16 = p + k → ρ 17 = k →
      ρ 21 = 0 → ρ 22 = 0 → ρ 23 = 0 → ρ 24 = 0 → ρ 25 = 0 →
      ρ rCtrl < m → acc + k ≤ m → p + k ≤ m →
      (ρ rCtrl < p ∨ p + k ≤ ρ rCtrl) → (acc + k ≤ p ∨ p + k ≤ acc) →
      Runs w (emitCincPreRevLoop rCtrl) ρ pos
        (setR (setR (setR (setR ρ 14 (ρ rCtrl)) 15 acc) 16 p) 17 0) pos
        (k * (370 * m + 120) + 2)
        (encodeQuantumGates (compile m (cincPre (ρ rCtrl) acc p k).reverse))
  | 0, acc, p, ρ, pos, h14, h15, h16, h17, _, _, _, _, _, _, _, _, _, _ => by
    have h0 : Runs w (emitCincPreRevLoop rCtrl) ρ pos ρ pos 2 [] := runs_whileNZ_zero h17
    have heq : setR (setR (setR (setR ρ 14 (ρ rCtrl)) 15 acc) 16 p) 17 0 = ρ := by
      funext i
      by_cases h7 : i = 17
      · subst h7; simp [setR_same, h17]
      · rw [setR_other _ _ h7]
        by_cases h6 : i = 16
        · subst h6; simp [setR_same, h16]
        · rw [setR_other _ _ h6]
          by_cases h5 : i = 15
          · subst h5; simp [setR_same, h15]
          · rw [setR_other _ _ h5]
            by_cases h4 : i = 14
            · subst h4; simp [setR_same, cincMidCtrl] at h14 ⊢; exact h14.symm
            · rw [setR_other _ _ h4]
    rw [heq]; simpa [cincPre, cincPost, enc_nil] using h0
  | k + 1, acc, p, ρ, pos, h14, h15, h16, h17, h21, h22, h23, h24, h25, hcm, ham, hpm, hcp, hap => by
    have s1 := runs_dec_pos (w := w) (17 : Fin 26) ρ pos (by omega)
    set ρ1 := setR ρ 17 (ρ 17 - 1)
    have s2 := runs_dec (w := w) (15 : Fin 26) ρ1 pos
    set ρ2 := setR ρ1 15 (ρ1 15 - 1)
    have s3 := runs_dec (w := w) (16 : Fin 26) ρ2 pos
    set ρ3 := setR ρ2 16 (ρ2 16 - 1)
    have h3_14 : ρ3 14 = cincMidCtrl (ρ rCtrl) p (k + 1) := by simp [ρ3, ρ2, ρ1, setR_other, h14]
    have s4 := zeroReg_spec (w := w) (14 : Fin 26) (cincMidCtrl (ρ rCtrl) p (k + 1)) ρ3 pos h3_14
    set ρ4 := setR ρ3 14 0
    have h4_15 : ρ4 15 = acc + k := by simp [ρ4, ρ3, ρ2, ρ1, setR_other, setR_same, h15]
    have h4_16 : ρ4 16 = p + k := by simp [ρ4, ρ3, ρ2, ρ1, setR_other, setR_same, h16]
    have h4_17 : ρ4 17 = k := by simp [ρ4, ρ3, ρ2, ρ1, setR_other, setR_same, h17]
    have h4C : ρ4 rCtrl = ρ rCtrl := by
      simp only [ρ4, ρ3, ρ2, ρ1]; repeat rw [setR_t3_lt14 _ _ _ (by decide) _ (by omega)]
    have s5 : Runs w (.ifZ 17 (addCopies rCtrl 14 21 1) (.seq (addCopies 16 14 21 1) (.dec 14)))
        ρ4 pos (setR ρ4 14 (cincMidCtrl (ρ rCtrl) p k)) pos (16 * m + 25) [] := by
      cases k with
      | zero =>
        have ha := addCopies_spec (w := w) rCtrl 14 21 (fin_ne_of_lt hC)
          (fin_ne_of_lt (Nat.lt_trans hC (by decide))) (by decide) 1 ρ4 pos
          (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, h21])
        simp only [ρ4, setR_same, Nat.zero_add, Nat.one_mul, h4C] at ha
        exact runs_mono (by omega) (runs_ifZ_zero h4_17 ha)
      | succ j =>
        have ha := addCopies_spec (w := w) (16 : Fin 26) 14 21 (by decide) (by decide) (by decide) 1 ρ4 pos
          (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, h21])
        set ρ4a := setR ρ4 14 (ρ4 14 + 1 * ρ4 16)
        have h4a_14 : ρ4a 14 = p + (j + 1) := by simp [ρ4a, ρ4, setR_same, h4_16]
        have hd := runs_dec_pos (w := w) (14 : Fin 26) ρ4a pos (by omega)
        have hseq := runs_seq ha hd; simp only [List.nil_append] at hseq
        have hset : setR ρ4a 14 (ρ4a 14 - 1) = setR ρ4 14 (cincMidCtrl (ρ rCtrl) p (j + 1)) := by
          funext i; by_cases hi : i = 14
          · subst hi; simp [setR_same, h4a_14, cincMidCtrl]
          · simp [ρ4a, setR_other _ _ hi]
        rw [hset, h4_16] at hseq
        exact runs_mono (by omega) (runs_ifZ_nz (by omega) hseq)
    set ρ5 := setR ρ4 14 (cincMidCtrl (ρ rCtrl) p k)
    have hmc_lt : cincMidCtrl (ρ rCtrl) p k < m := by cases k <;> simp [cincMidCtrl] <;> omega
    have hmc_ne_p : cincMidCtrl (ρ rCtrl) p k ≠ p + k := by cases k <;> simp [cincMidCtrl] <;> omega
    have ha_ne_p : acc + k ≠ p + k := by omega
    have s6 := emitQToffoli_spec (m := m) (w := w) 14 15 16 22 23 24 25
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      ρ5 pos
      (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h22])
      (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h23])
      (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h24])
      (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h25])
      ⟨cincMidCtrl (ρ rCtrl) p k, hmc_lt⟩ ⟨acc + k, by omega⟩ ⟨p + k, by omega⟩
      (Fin.ne_of_val_ne hmc_ne_p) (Fin.ne_of_val_ne ha_ne_p)
      (by simp [ρ5, setR_same])
      (by simp [ρ5, setR_other, h4_15])
      (by simp [ρ5, setR_other, h4_16])
    have hstep := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 s6))))
    simp only [List.nil_append] at hstep
    have h5C : ρ5 rCtrl = ρ rCtrl := by simp only [ρ5]; rw [setR_t3_lt14 _ _ _ (by decide) _ (by omega)]; exact h4C
    have ih := emitCincPreRevLoop_spec (m := m) (w := w) rCtrl hC k acc p ρ5 pos
      (by rw [h5C]; simp [ρ5, setR_same])
      (by simp [ρ5, setR_other, h4_15])
      (by simp [ρ5, setR_other, h4_16])
      (by simp [ρ5, setR_other, h4_17])
      (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h21])
      (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h22])
      (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h23])
      (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h24])
      (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, h25])
      (by rw [h5C]; exact hcm) (by omega) (by omega)
      (by rw [h5C]; omega) (by omega)
    rw [h5C] at ih
    have hloop := runs_whileNZ_nz (by omega) hstep ih
    rw [cincPre_snoc k (ρ rCtrl) acc p, List.reverse_append, List.reverse_singleton, enc_app]
    have hout : encodeQuantumGates (compile m [AG.ccx (cincMidCtrl (ρ rCtrl) p k) (acc + k) (p + k)]) =
        encodeQuantumGate (.toffoli ⟨cincMidCtrl (ρ rCtrl) p k, hmc_lt⟩ ⟨acc + k, by omega⟩ ⟨p + k, by omega⟩
          (Fin.ne_of_val_ne hmc_ne_p) (Fin.ne_of_val_ne ha_ne_p)) := by
      rw [encodeQuantumGates_compile_ccx hmc_lt (by omega) (by omega) hmc_ne_p ha_ne_p []]
      simp [compile, encodeQuantumGates]
    rw [hout]
    have hreg :
        setR (setR (setR (setR ρ5 14 (ρ rCtrl)) 15 acc) 16 p) 17 0 =
        setR (setR (setR (setR ρ 14 (ρ rCtrl)) 15 acc) 16 p) 17 0 := by
      funext i
      by_cases h7 : i = 17
      · subst h7; simp [setR_same]
      · rw [setR_other _ _ h7, setR_other _ _ h7]
        by_cases h6 : i = 16
        · subst h6; simp [setR_same]
        · rw [setR_other _ _ h6, setR_other _ _ h6]
          by_cases h5 : i = 15
          · subst h5; simp [setR_same]
          · rw [setR_other _ _ h5, setR_other _ _ h5]
            by_cases h4 : i = 14
            · subst h4; simp [setR_same]
            · simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other _ _ h7, setR_other _ _ h6,
                setR_other _ _ h5, setR_other _ _ h4]
    rw [hreg] at hloop
    have hmc1 : cincMidCtrl (ρ rCtrl) p (k + 1) ≤ m := by simp [cincMidCtrl]; omega
    exact runs_mono (by rw [Nat.add_mul, Nat.one_mul]; omega) hloop

/-- State-preserving `(cincG (ρ rCtrl) (ρ rAcc) (ρ rCw) (ρ rP)).reverse` on `Stmt 25`. -/
def emitCincRevAt (rCtrl rAcc rCw rP : Fin 26) : Stmt 25 :=
  .ifZ rCw .skip
    (.seq (addCopies rCtrl 14 21 1)
    (.seq (addCopies rAcc 15 21 1)
    (.seq (addCopies rP 16 21 1)
    (.seq (addCopies rCw 17 21 1)
    (.seq (.dec 17)
    (.seq emitCincPostRevLoop
    (.seq (emitQCNOT 14 15 22 23 24 25)
    (.seq (addCopies rCw 17 21 1)
    (.seq (.dec 17)
    (.seq (emitCincPreRevLoop rCtrl)
          zeroTier3))))))))))

theorem emitCincRevAt_spec {m : Nat} {w : List OutSym} (rCtrl rAcc rCw rP : Fin 26)
    (hC : rCtrl.val < 14) (hA : rAcc.val < 14) (hW : rCw.val < 14) (hP : rP.val < 14)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ)
    (hcm : ρ rCtrl < m) (ham : ρ rAcc + ρ rCw ≤ m) (hpm : ρ rP + ρ rCw ≤ m)
    (hcp : ρ rCtrl < ρ rP ∨ ρ rP + ρ rCw ≤ ρ rCtrl)
    (hca : ρ rCtrl < ρ rAcc ∨ ρ rAcc + ρ rCw ≤ ρ rCtrl)
    (hap : ρ rAcc + ρ rCw ≤ ρ rP ∨ ρ rP + ρ rCw ≤ ρ rAcc) :
    Runs w (emitCincRevAt rCtrl rAcc rCw rP) ρ pos ρ pos
      (ρ rCw * (970 * m + 320) + 650 * m + 450)
      (encodeQuantumGates (compile m (cincG (ρ rCtrl) (ρ rAcc) (ρ rCw) (ρ rP)).reverse)) := by
  cases hcw : ρ rCw with
  | zero =>
    simp only [cincG, List.reverse_nil, enc_nil]
    exact runs_mono (by omega) (runs_ifZ_zero hcw runs_skip)
  | succ k =>
    have s1 := addCopies_spec (w := w) rCtrl 14 21 (fin_ne_of_lt hC)
      (fin_ne_of_lt (Nat.lt_trans hC (by decide))) (by decide) 1 ρ pos (hz 21 (by decide))
    set ρ1 := setR ρ 14 (ρ 14 + 1 * ρ rCtrl)
    have s2 := addCopies_spec (w := w) rAcc 15 21 (fin_ne_of_lt (Nat.lt_trans hA (by decide)))
      (fin_ne_of_lt (Nat.lt_trans hA (by decide))) (by decide) 1 ρ1 pos (by simp [ρ1, setR_other, hz 21 (by decide)])
    set ρ2 := setR ρ1 15 (ρ1 15 + 1 * ρ1 rAcc)
    have s3 := addCopies_spec (w := w) rP 16 21 (fin_ne_of_lt (Nat.lt_trans hP (by decide)))
      (fin_ne_of_lt (Nat.lt_trans hP (by decide))) (by decide) 1 ρ2 pos (by simp [ρ2, ρ1, setR_other, hz 21 (by decide)])
    set ρ3 := setR ρ2 16 (ρ2 16 + 1 * ρ2 rP)
    have s4 := addCopies_spec (w := w) rCw 17 21 (fin_ne_of_lt (Nat.lt_trans hW (by decide)))
      (fin_ne_of_lt (Nat.lt_trans hW (by decide))) (by decide) 1 ρ3 pos (by simp [ρ3, ρ2, ρ1, setR_other, hz 21 (by decide)])
    set ρ4 := setR ρ3 17 (ρ3 17 + 1 * ρ3 rCw)
    have h1A : ρ1 rAcc = ρ rAcc := setR_t3_lt14 _ _ _ (by decide) _ (by omega)
    have h2P : ρ2 rP = ρ rP := by simp only [ρ2, ρ1]; repeat rw [setR_t3_lt14 _ _ _ (by decide) _ (by omega)]
    have h3W : ρ3 rCw = k + 1 := by simp only [ρ3, ρ2, ρ1]; rw [setR_t3_lt14 _ 16 _ (by decide) rCw hW, setR_t3_lt14 _ 15 _ (by decide) rCw hW, setR_t3_lt14 _ 14 _ (by decide) rCw hW]; exact hcw
    have h4_17 : ρ4 17 = k + 1 := by simp [ρ4, setR_same, h3W]; simp [ρ3, ρ2, ρ1, setR_other, hz 17 (by decide)]
    have s5 := runs_dec_pos (w := w) (17 : Fin 26) ρ4 pos (by omega)
    set ρ5 := setR ρ4 17 (ρ4 17 - 1)
    have s6 := emitCincPostRevLoop_spec (m := m) (w := w) k (ρ rCtrl) (ρ rAcc) (ρ rP) ρ5 pos
      (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, setR_same, hz 14 (by decide)])
      (by simp [ρ5, ρ4, ρ3, setR_other]; simp [ρ2, setR_same, h1A]; simp [ρ1, setR_other, hz 15 (by decide)])
      (by simp [ρ5, ρ4, setR_other]; simp [ρ3, setR_same, h2P]; simp [ρ2, ρ1, setR_other, hz 16 (by decide)])
      (by simp [ρ5, setR_same, h4_17])
      (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 21 (by decide)])
      (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 22 (by decide)])
      (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 23 (by decide)])
      (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 24 (by decide)])
      (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 25 (by decide)])
      hcm (by omega) (by omega) (by omega) (by omega) (by omega)
    set ρ6 := setR (setR (setR (setR ρ5 14 (cincMidCtrl (ρ rCtrl) (ρ rP) k)) 15 (ρ rAcc + k)) 16 (ρ rP + k)) 17 0
    have hmc_lt : cincMidCtrl (ρ rCtrl) (ρ rP) k < m := by cases k <;> simp [cincMidCtrl] <;> omega
    have hmc_ne_a : cincMidCtrl (ρ rCtrl) (ρ rP) k ≠ ρ rAcc + k := by cases k <;> simp [cincMidCtrl] <;> omega
    have s7 := emitQCNOT_spec (m := m) (w := w) 14 15 22 23 24 25
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      ρ6 pos
      (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 22 (by decide)])
      (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 23 (by decide)])
      (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 24 (by decide)])
      (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 25 (by decide)])
      ⟨cincMidCtrl (ρ rCtrl) (ρ rP) k, hmc_lt⟩ ⟨ρ rAcc + k, by omega⟩
      (Fin.ne_of_val_ne hmc_ne_a)
      (by simp [ρ6, setR_other, setR_same])
      (by simp [ρ6, setR_other, setR_same])
    have h6W : ρ6 rCw = k + 1 := by
      simp only [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; repeat rw [setR_t3_lt14 _ _ _ (by decide) _ (by omega)]
      exact hcw
    have s8 := addCopies_spec (w := w) rCw 17 21 (fin_ne_of_lt (Nat.lt_trans hW (by decide)))
      (fin_ne_of_lt (Nat.lt_trans hW (by decide))) (by decide) 1 ρ6 pos
      (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 21 (by decide)])
    set ρ7 := setR ρ6 17 (ρ6 17 + 1 * ρ6 rCw)
    have h7_17 : ρ7 17 = k + 1 := by simp [ρ7, ρ6, setR_same, h6W]
    have s9 := runs_dec_pos (w := w) (17 : Fin 26) ρ7 pos (by omega)
    set ρ8 := setR ρ7 17 (ρ7 17 - 1)
    have h8C : ρ8 rCtrl = ρ rCtrl := by
      simp only [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; repeat rw [setR_t3_lt14 _ _ _ (by decide) _ (by omega)]
    have s10 := emitCincPreRevLoop_spec (m := m) (w := w) rCtrl hC k (ρ rAcc) (ρ rP) ρ8 pos
      (by rw [h8C]; simp [ρ8, ρ7, ρ6, setR_other, setR_same])
      (by simp [ρ8, ρ7, ρ6, setR_other, setR_same])
      (by simp [ρ8, ρ7, ρ6, setR_other, setR_same])
      (by simp [ρ8, setR_same, h7_17])
      (by simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 21 (by decide)])
      (by simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 22 (by decide)])
      (by simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 23 (by decide)])
      (by simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 24 (by decide)])
      (by simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 25 (by decide)])
      (by rw [h8C]; exact hcm) (by omega) (by omega)
      (by rw [h8C]; omega) (by omega)
    rw [h8C] at s10
    set ρ9 := setR (setR (setR (setR ρ8 14 (ρ rCtrl)) 15 (ρ rAcc)) 16 (ρ rP)) 17 0
    have s11 := zeroTier3_spec (w := w) ρ ρ9 pos m hz
      (fun i hi => by
        simp only [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; repeat rw [setR_t3_lt14 _ _ _ (by decide) _ (by omega)])
      (fun i hi => by
        simp only [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; repeat rw [setR_t3_ge22 _ _ _ (by decide) i hi]
        exact hz i (by omega))
      (fun i hi1 hi2 => by
        rcases i with ⟨v, hv⟩; dsimp only at hi1 hi2
        have : v = 14 ∨ v = 15 ∨ v = 16 ∨ v = 17 ∨ v = 18 ∨ v = 19 ∨ v = 20 ∨ v = 21 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · change ρ9 14 ≤ m; simp [ρ9, setR_other, setR_same]; omega
        · change ρ9 15 ≤ m; simp [ρ9, setR_other, setR_same]; omega
        · change ρ9 16 ≤ m; simp [ρ9, setR_other, setR_same]; omega
        · change ρ9 17 ≤ m; simp [ρ9, setR_same]
        · simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 18 (by decide)]
        · simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 19 (by decide)]
        · simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 20 (by decide)]
        · simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 21 (by decide)])
    have hbody := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5
      (runs_seq s6 (runs_seq s7 (runs_seq s8 (runs_seq s9 (runs_seq s10 s11)))))))))
    simp only [List.nil_append, List.append_nil] at hbody
    have hfull := runs_ifZ_nz (t := .skip) (by omega : ρ rCw ≠ 0) hbody
    rw [cincG_decomp k (ρ rCtrl) (ρ rAcc) (ρ rP), List.reverse_append, List.reverse_append,
        List.reverse_singleton, enc_app, enc_app]
    have hmid_out : encodeQuantumGates (compile m [AG.cx (cincMidCtrl (ρ rCtrl) (ρ rP) k) (ρ rAcc + k)]) =
        encodeQuantumGate (.cnot ⟨cincMidCtrl (ρ rCtrl) (ρ rP) k, hmc_lt⟩ ⟨ρ rAcc + k, by omega⟩
          (Fin.ne_of_val_ne hmc_ne_a)) := by
      rw [encodeQuantumGates_compile_cx hmc_lt (by omega) hmc_ne_a []]
      simp [compile, encodeQuantumGates]
    rw [hmid_out]
    rw [h1A, h2P, h3W, h6W] at hfull
    have hkl : k * (370 * m + 120) + k * (600 * m + 180) ≤ k * (970 * m + 320) := by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left k (by omega)
    exact runs_mono (by rw [Nat.add_mul, Nat.one_mul]; omega) hfull


/-! ## 5. `tallyFalseG` (fwd & rev), `geqFlagG`, `addCleanG` (fwd & rev) on `Stmt 25` -/

private theorem setR_12 (ρ : Regs 25) (v : Nat) (i : Fin 26) (h : i.val ≠ 12) :
    setR ρ 12 v i = ρ i := setR_other _ _ (Fin.ne_of_val_ne h)

private theorem setR_13 (ρ : Regs 25) (v : Nat) (i : Fin 26) (h : i.val ≠ 13) :
    setR ρ 13 v i = ρ i := setR_other _ _ (Fin.ne_of_val_ne h)

private theorem tallyFalseG_snoc : ∀ (S src dst cw p : Nat),
    tallyFalseG src dst (S + 1) cw p =
      tallyFalseG src dst S cw p ++ ([.x (src + S)] ++ cincG (src + S) dst cw p ++ [.x (src + S)])
  | 0, src, dst, cw, p => by simp [tallyFalseG]
  | S + 1, src, dst, cw, p => by
    change ([.x src] ++ cincG src dst cw p ++ [.x src]) ++ tallyFalseG (src + 1) dst (S + 1) cw p = _
    rw [tallyFalseG_snoc S (src + 1) dst cw p]
    rw [show src + 1 + S = src + (S + 1) by omega]
    change ([.x src] ++ cincG src dst cw p ++ [.x src]) ++ _ = ([.x src] ++ cincG src dst cw p ++ [.x src]) ++ _ ++ _
    simp only [List.append_assoc]

private def emitTallyFalseLoop (rDst rCw rP : Fin 26) : Stmt 25 :=
  -- Reg 12 = curSrc, Reg 13 = cnt
  .whileNZ 13
    (.seq (emitXOff 12 0)
    (.seq (emitCincAt 12 rDst rCw rP)
    (.seq (emitXOff 12 0)
    (.seq (.inc 12) (.dec 13)))))

private theorem emitTallyFalseLoop_spec {m : Nat} {w : List OutSym} (rDst rCw rP : Fin 26)
    (hD : rDst.val < 12) (hW : rCw.val < 12) (hP : rP.val < 12) :
    ∀ S src (ρ : Regs 25) (pos : Nat),
      ρ 12 = src → ρ 13 = S → ZeroFrom 14 ρ →
      src + S ≤ m → ρ rDst + ρ rCw ≤ m → ρ rP + ρ rCw ≤ m →
      (src + S ≤ ρ rP ∨ ρ rP + ρ rCw ≤ src) →
      (src + S ≤ ρ rDst ∨ ρ rDst + ρ rCw ≤ src) →
      (ρ rDst + ρ rCw ≤ ρ rP ∨ ρ rP + ρ rCw ≤ ρ rDst) →
      Runs w (emitTallyFalseLoop rDst rCw rP) ρ pos
        (setR (setR ρ 12 (src + S)) 13 0) pos
        (S * (ρ rCw * (970 * m + 320) + 980 * m + 560) + 2)
        (encodeQuantumGates (compile m (tallyFalseG src (ρ rDst) S (ρ rCw) (ρ rP))))
  | 0, src, ρ, pos, h12, h13, _, _, _, _, _, _, _ => by
    have h0 : Runs w (emitTallyFalseLoop rDst rCw rP) ρ pos ρ pos 2 [] := runs_whileNZ_zero h13
    have heq : setR (setR ρ 12 (src + 0)) 13 0 = ρ := by
      funext i
      by_cases h3 : i = 13
      · subst h3; simp [setR_same, h13]
      · rw [setR_other _ _ h3]
        by_cases h2 : i = 12
        · subst h2; simp [setR_same, h12]
        · rw [setR_other _ _ h2]
    rw [heq]; simpa [tallyFalseG, enc_nil] using h0
  | S + 1, src, ρ, pos, h12, h13, hz, hsm, hdm, hpm, hsp, hsd, hdp => by
    have s1 := emitXOff_spec (m := m) (w := w) 12 (by decide) 0 ρ pos hz (by omega)
    have s2 := emitCincAt_spec (m := m) (w := w) 12 rDst rCw rP
      (by decide) (by omega) (by omega) (by omega) ρ pos hz
      (by omega) hdm hpm (by omega) (by omega) hdp
    have s3 := emitXOff_spec (m := m) (w := w) 12 (by decide) 0 ρ pos hz (by omega)
    have s4 := runs_inc (w := w) (12 : Fin 26) ρ pos
    set ρ1 := setR ρ 12 (ρ 12 + 1)
    have s5 := runs_dec (w := w) (13 : Fin 26) ρ1 pos
    set ρ2 := setR ρ1 13 (ρ1 13 - 1)
    have hstep := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 s5)))
    simp only [List.append_nil] at hstep
    have h2D : ρ2 rDst = ρ rDst := by simp only [ρ2, ρ1]; rw [setR_13 _ _ _ (by omega), setR_12 _ _ _ (by omega)]
    have h2W : ρ2 rCw = ρ rCw := by simp only [ρ2, ρ1]; rw [setR_13 _ _ _ (by omega), setR_12 _ _ _ (by omega)]
    have h2P : ρ2 rP = ρ rP := by simp only [ρ2, ρ1]; rw [setR_13 _ _ _ (by omega), setR_12 _ _ _ (by omega)]
    have ih := emitTallyFalseLoop_spec (m := m) (w := w) rDst rCw rP hD hW hP S (src + 1) ρ2 pos
      (by simp [ρ2, ρ1, setR_other, setR_same, h12])
      (by simp [ρ2, ρ1, setR_other, setR_same, h13])
      (fun i hi => by
        simp only [ρ2, ρ1]
        rw [setR_13 _ _ _ (by omega), setR_12 _ _ _ (by omega)]
        exact hz i hi)
      (by omega) (by rw [h2D, h2W]; exact hdm) (by rw [h2P, h2W]; exact hpm)
      (by rw [h2P, h2W]; omega) (by rw [h2D, h2W]; omega) (by rw [h2D, h2P, h2W]; exact hdp)
    rw [h2D, h2W, h2P] at ih
    have hloop := runs_whileNZ_nz (by omega) hstep ih
    simp only [h12, Nat.add_zero] at hloop
    have hout : tallyFalseG src (ρ rDst) (S + 1) (ρ rCw) (ρ rP) =
        ([AG.x src] ++ (cincG src (ρ rDst) (ρ rCw) (ρ rP) ++ [AG.x src])) ++
        tallyFalseG (src + 1) (ρ rDst) S (ρ rCw) (ρ rP) := by
      simp [tallyFalseG, List.append_assoc]
    rw [hout, enc_app, enc_app, enc_app]
    have hreg : setR (setR ρ2 12 (src + 1 + S)) 13 0 = setR (setR ρ 12 (src + (S + 1))) 13 0 := by
      rw [show src + 1 + S = src + (S + 1) by omega]
      funext i
      by_cases h3 : i = 13
      · subst h3; simp [setR_same]
      · rw [setR_other _ _ h3, setR_other _ _ h3]
        by_cases h2 : i = 12
        · subst h2; simp [setR_same]
        · simp [ρ2, ρ1, setR_other _ _ h3, setR_other _ _ h2]
    rw [hreg] at hloop
    exact runs_mono (by rw [Nat.add_mul, Nat.one_mul]; omega) hloop

/-- State-preserving `tallyFalseG (ρ rSrc) (ρ rDst) (ρ rS) (ρ rCw) (ρ rP)` on `Stmt 25`.
    Reads `rSrc, rDst, rS, rCw, rP < 12`; requires `ZeroFrom 12 ρ`. -/
def emitTallyFalseAt (rSrc rDst rS rCw rP : Fin 26) : Stmt 25 :=
  .seq (addCopies rSrc 12 21 1)
  (.seq (addCopies rS 13 21 1)
  (.seq (emitTallyFalseLoop rDst rCw rP)
        (zeroReg 12)))

theorem emitTallyFalseAt_spec {m : Nat} {w : List OutSym} (rSrc rDst rS rCw rP : Fin 26)
    (hSr : rSrc.val < 12) (hD : rDst.val < 12) (hS : rS.val < 12) (hW : rCw.val < 12) (hP : rP.val < 12)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 12 ρ)
    (hsm : ρ rSrc + ρ rS ≤ m) (hdm : ρ rDst + ρ rCw ≤ m) (hpm : ρ rP + ρ rCw ≤ m)
    (hsp : ρ rSrc + ρ rS ≤ ρ rP ∨ ρ rP + ρ rCw ≤ ρ rSrc)
    (hsd : ρ rSrc + ρ rS ≤ ρ rDst ∨ ρ rDst + ρ rCw ≤ ρ rSrc)
    (hdp : ρ rDst + ρ rCw ≤ ρ rP ∨ ρ rP + ρ rCw ≤ ρ rDst) :
    Runs w (emitTallyFalseAt rSrc rDst rS rCw rP) ρ pos ρ pos
      (ρ rS * (ρ rCw * (970 * m + 320) + 980 * m + 560) + 40 * m + 30)
      (encodeQuantumGates (compile m (tallyFalseG (ρ rSrc) (ρ rDst) (ρ rS) (ρ rCw) (ρ rP)))) := by
  have s1 := addCopies_spec (w := w) rSrc 12 21 (fin_ne_of_lt hSr)
    (fin_ne_of_lt (Nat.lt_trans hSr (by decide))) (by decide) 1 ρ pos (hz 21 (by decide))
  set ρ1 := setR ρ 12 (ρ 12 + 1 * ρ rSrc)
  have h1S : ρ1 rS = ρ rS := setR_12 _ _ _ (by omega)
  have s2 := addCopies_spec (w := w) rS 13 21 (fin_ne_of_lt (Nat.lt_trans hS (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hS (by decide))) (by decide) 1 ρ1 pos (by simp [ρ1, setR_other, hz 21 (by decide)])
  set ρ2 := setR ρ1 13 (ρ1 13 + 1 * ρ1 rS)
  have h2D : ρ2 rDst = ρ rDst := by simp only [ρ2, ρ1]; rw [setR_13 _ _ _ (by omega), setR_12 _ _ _ (by omega)]
  have h2W : ρ2 rCw = ρ rCw := by simp only [ρ2, ρ1]; rw [setR_13 _ _ _ (by omega), setR_12 _ _ _ (by omega)]
  have h2P : ρ2 rP = ρ rP := by simp only [ρ2, ρ1]; rw [setR_13 _ _ _ (by omega), setR_12 _ _ _ (by omega)]
  have s3 := emitTallyFalseLoop_spec (m := m) (w := w) rDst rCw rP hD hW hP (ρ rS) (ρ rSrc) ρ2 pos
    (by simp [ρ2, ρ1, setR_other, setR_same, hz 12 (by decide)])
    (by simp [ρ2, setR_same, h1S]; simp [ρ1, setR_other, hz 13 (by decide)])
    (fun i hi => by
      simp only [ρ2, ρ1]
      rw [setR_13 _ _ _ (by omega), setR_12 _ _ _ (by omega)]
      exact hz i (by omega))
    hsm (by rw [h2D, h2W]; exact hdm) (by rw [h2P, h2W]; exact hpm)
    (by rw [h2P, h2W]; exact hsp) (by rw [h2D, h2W]; exact hsd) (by rw [h2D, h2P, h2W]; exact hdp)
  rw [h2D, h2W, h2P] at s3
  set ρ3 := setR (setR ρ2 12 (ρ rSrc + ρ rS)) 13 0
  have s4 := zeroReg_spec (w := w) (12 : Fin 26) (ρ rSrc + ρ rS) ρ3 pos (by simp [ρ3, setR_other, setR_same])
  have hreg : setR ρ3 12 0 = ρ := by
    funext i
    by_cases h2 : i = 12
    · subst h2; simp [setR_same, hz 12 (by decide)]
    · rw [setR_other _ _ h2]
      by_cases h3 : i = 13
      · subst h3; simp [ρ3, setR_same, hz 13 (by decide)]
      · simp [ρ3, ρ2, ρ1, setR_other _ _ h3, setR_other _ _ h2]
  rw [hreg] at s4
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 s4))
  simp only [List.nil_append, List.append_nil] at hseq
  rw [h1S] at hseq
  exact runs_mono (by omega) hseq

private def emitTallyFalseRevLoop (rDst rCw rP : Fin 26) : Stmt 25 :=
  -- Reg 12 = curSrc + cnt (starts at src + S), Reg 13 = cnt (starts at S)
  .whileNZ 13
    (.seq (.dec 12)
    (.seq (.dec 13)
    (.seq (emitXOff 12 0)
    (.seq (emitCincRevAt 12 rDst rCw rP)
          (emitXOff 12 0)))))

private theorem emitTallyFalseRevLoop_spec {m : Nat} {w : List OutSym} (rDst rCw rP : Fin 26)
    (hD : rDst.val < 12) (hW : rCw.val < 12) (hP : rP.val < 12) :
    ∀ S src (ρ : Regs 25) (pos : Nat),
      ρ 12 = src + S → ρ 13 = S → ZeroFrom 14 ρ →
      src + S ≤ m → ρ rDst + ρ rCw ≤ m → ρ rP + ρ rCw ≤ m →
      (src + S ≤ ρ rP ∨ ρ rP + ρ rCw ≤ src) →
      (src + S ≤ ρ rDst ∨ ρ rDst + ρ rCw ≤ src) →
      (ρ rDst + ρ rCw ≤ ρ rP ∨ ρ rP + ρ rCw ≤ ρ rDst) →
      Runs w (emitTallyFalseRevLoop rDst rCw rP) ρ pos
        (setR (setR ρ 12 src) 13 0) pos
        (S * (ρ rCw * (970 * m + 320) + 980 * m + 560) + 2)
        (encodeQuantumGates (compile m (tallyFalseG src (ρ rDst) S (ρ rCw) (ρ rP)).reverse))
  | 0, src, ρ, pos, h12, h13, _, _, _, _, _, _, _ => by
    have h0 : Runs w (emitTallyFalseRevLoop rDst rCw rP) ρ pos ρ pos 2 [] := runs_whileNZ_zero h13
    have heq : setR (setR ρ 12 src) 13 0 = ρ := by
      funext i
      by_cases h3 : i = 13
      · subst h3; simp [setR_same, h13]
      · rw [setR_other _ _ h3]
        by_cases h2 : i = 12
        · subst h2; simp [setR_same, h12]
        · rw [setR_other _ _ h2]
    rw [heq]; simpa [tallyFalseG, enc_nil] using h0
  | S + 1, src, ρ, pos, h12, h13, hz, hsm, hdm, hpm, hsp, hsd, hdp => by
    have s1 := runs_dec (w := w) (12 : Fin 26) ρ pos
    set ρ1 := setR ρ 12 (ρ 12 - 1)
    have s2 := runs_dec (w := w) (13 : Fin 26) ρ1 pos
    set ρ2 := setR ρ1 13 (ρ1 13 - 1)
    have h2_12 : ρ2 12 = src + S := by simp [ρ2, ρ1, setR_other, setR_same, h12]
    have h2_13 : ρ2 13 = S := by simp [ρ2, ρ1, setR_other, setR_same, h13]
    have h2z : ZeroFrom 14 ρ2 := fun i hi => by
      simp only [ρ2, ρ1]
      rw [setR_13 _ _ _ (by omega), setR_12 _ _ _ (by omega)]
      exact hz i hi
    have h2D : ρ2 rDst = ρ rDst := by simp only [ρ2, ρ1]; rw [setR_13 _ _ _ (by omega), setR_12 _ _ _ (by omega)]
    have h2W : ρ2 rCw = ρ rCw := by simp only [ρ2, ρ1]; rw [setR_13 _ _ _ (by omega), setR_12 _ _ _ (by omega)]
    have h2P : ρ2 rP = ρ rP := by simp only [ρ2, ρ1]; rw [setR_13 _ _ _ (by omega), setR_12 _ _ _ (by omega)]
    have s3 := emitXOff_spec (m := m) (w := w) 12 (by decide) 0 ρ2 pos h2z (by omega)
    have s4 := emitCincRevAt_spec (m := m) (w := w) 12 rDst rCw rP
      (by decide) (by omega) (by omega) (by omega) ρ2 pos h2z
      (by omega) (by rw [h2D, h2W]; exact hdm) (by rw [h2P, h2W]; exact hpm)
      (by rw [h2P, h2W]; omega) (by rw [h2D, h2W]; omega) (by rw [h2D, h2P, h2W]; exact hdp)
    have s5 := emitXOff_spec (m := m) (w := w) 12 (by decide) 0 ρ2 pos h2z (by omega)
    have hstep := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 s5)))
    simp only [List.nil_append] at hstep
    simp only [h2_12, h2D, h2W, h2P, Nat.add_zero] at hstep
    have ih := emitTallyFalseRevLoop_spec (m := m) (w := w) rDst rCw rP hD hW hP S src ρ2 pos h2_12 h2_13 h2z
      (by omega) (by rw [h2D, h2W]; exact hdm) (by rw [h2P, h2W]; exact hpm)
      (by rw [h2P, h2W]; omega) (by rw [h2D, h2W]; omega) (by rw [h2D, h2P, h2W]; exact hdp)
    rw [h2D, h2W, h2P] at ih
    have hloop := runs_whileNZ_nz (by omega) hstep ih
    rw [tallyFalseG_snoc S src (ρ rDst) (ρ rCw) (ρ rP), List.reverse_append, List.reverse_append,
        List.reverse_append, List.reverse_singleton, enc_app, enc_app, enc_app]
    simp only [List.append_assoc] at hloop ⊢
    have hreg : setR (setR ρ2 12 src) 13 0 = setR (setR ρ 12 src) 13 0 := by
      funext i
      by_cases h3 : i = 13
      · subst h3; simp [setR_same]
      · rw [setR_other _ _ h3, setR_other _ _ h3]
        by_cases h2 : i = 12
        · subst h2; simp [setR_same]
        · simp [ρ2, ρ1, setR_other _ _ h3, setR_other _ _ h2]
    rw [hreg] at hloop
    exact runs_mono (by rw [Nat.add_mul, Nat.one_mul]; omega) hloop

/-- State-preserving `(tallyFalseG (ρ rSrc) (ρ rDst) (ρ rS) (ρ rCw) (ρ rP)).reverse` on `Stmt 25`. -/
def emitTallyFalseRevAt (rSrc rDst rS rCw rP : Fin 26) : Stmt 25 :=
  .seq (addCopies rSrc 12 21 1)
  (.seq (addCopies rS 12 21 1)
  (.seq (addCopies rS 13 21 1)
  (.seq (emitTallyFalseRevLoop rDst rCw rP)
        (zeroReg 12))))

theorem emitTallyFalseRevAt_spec {m : Nat} {w : List OutSym} (rSrc rDst rS rCw rP : Fin 26)
    (hSr : rSrc.val < 12) (hD : rDst.val < 12) (hS : rS.val < 12) (hW : rCw.val < 12) (hP : rP.val < 12)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 12 ρ)
    (hsm : ρ rSrc + ρ rS ≤ m) (hdm : ρ rDst + ρ rCw ≤ m) (hpm : ρ rP + ρ rCw ≤ m)
    (hsp : ρ rSrc + ρ rS ≤ ρ rP ∨ ρ rP + ρ rCw ≤ ρ rSrc)
    (hsd : ρ rSrc + ρ rS ≤ ρ rDst ∨ ρ rDst + ρ rCw ≤ ρ rSrc)
    (hdp : ρ rDst + ρ rCw ≤ ρ rP ∨ ρ rP + ρ rCw ≤ ρ rDst) :
    Runs w (emitTallyFalseRevAt rSrc rDst rS rCw rP) ρ pos ρ pos
      (ρ rS * (ρ rCw * (970 * m + 320) + 980 * m + 560) + 60 * m + 50)
      (encodeQuantumGates (compile m (tallyFalseG (ρ rSrc) (ρ rDst) (ρ rS) (ρ rCw) (ρ rP)).reverse)) := by
  have s1 := addCopies_spec (w := w) rSrc 12 21 (fin_ne_of_lt hSr)
    (fin_ne_of_lt (Nat.lt_trans hSr (by decide))) (by decide) 1 ρ pos (hz 21 (by decide))
  set ρ1 := setR ρ 12 (ρ 12 + 1 * ρ rSrc)
  have h1S : ρ1 rS = ρ rS := setR_12 _ _ _ (by omega)
  have s2 := addCopies_spec (w := w) rS 12 21 (fin_ne_of_lt hS)
    (fin_ne_of_lt (Nat.lt_trans hS (by decide))) (by decide) 1 ρ1 pos (by simp [ρ1, setR_other, hz 21 (by decide)])
  set ρ2 := setR ρ1 12 (ρ1 12 + 1 * ρ1 rS)
  have h2S : ρ2 rS = ρ rS := by simp only [ρ2]; rw [setR_12 _ _ _ (by omega), h1S]
  have s3 := addCopies_spec (w := w) rS 13 21 (fin_ne_of_lt (Nat.lt_trans hS (by decide)))
    (fin_ne_of_lt (Nat.lt_trans hS (by decide))) (by decide) 1 ρ2 pos (by simp [ρ2, ρ1, setR_other, hz 21 (by decide)])
  set ρ3 := setR ρ2 13 (ρ2 13 + 1 * ρ2 rS)
  have h3D : ρ3 rDst = ρ rDst := by simp only [ρ3, ρ2, ρ1]; rw [setR_13 _ _ _ (by omega), setR_12 _ _ _ (by omega), setR_12 _ _ _ (by omega)]
  have h3W : ρ3 rCw = ρ rCw := by simp only [ρ3, ρ2, ρ1]; rw [setR_13 _ _ _ (by omega), setR_12 _ _ _ (by omega), setR_12 _ _ _ (by omega)]
  have h3P : ρ3 rP = ρ rP := by simp only [ρ3, ρ2, ρ1]; rw [setR_13 _ _ _ (by omega), setR_12 _ _ _ (by omega), setR_12 _ _ _ (by omega)]
  have s4 := emitTallyFalseRevLoop_spec (m := m) (w := w) rDst rCw rP hD hW hP (ρ rS) (ρ rSrc) ρ3 pos
    (by simp [ρ3, setR_other]; simp [ρ2, setR_same, h1S]; simp [ρ1, setR_same, hz 12 (by decide)])
    (by simp [ρ3, setR_same, h2S]; simp [ρ2, ρ1, setR_other, hz 13 (by decide)])
    (fun i hi => by
      simp only [ρ3, ρ2, ρ1]
      rw [setR_13 _ _ _ (by omega), setR_12 _ _ _ (by omega), setR_12 _ _ _ (by omega)]
      exact hz i (by omega))
    hsm (by rw [h3D, h3W]; exact hdm) (by rw [h3P, h3W]; exact hpm)
    (by rw [h3P, h3W]; exact hsp) (by rw [h3D, h3W]; exact hsd) (by rw [h3D, h3P, h3W]; exact hdp)
  rw [h3D, h3W, h3P] at s4
  set ρ4 := setR (setR ρ3 12 (ρ rSrc)) 13 0
  have s5 := zeroReg_spec (w := w) (12 : Fin 26) (ρ rSrc) ρ4 pos (by simp [ρ4, setR_other, setR_same])
  have hreg : setR ρ4 12 0 = ρ := by
    funext i
    by_cases h2 : i = 12
    · subst h2; simp [setR_same, hz 12 (by decide)]
    · rw [setR_other _ _ h2]
      by_cases h3 : i = 13
      · subst h3; simp [ρ4, setR_same, hz 13 (by decide)]
      · simp [ρ4, ρ3, ρ2, ρ1, setR_other _ _ h3, setR_other _ _ h2]
  rw [hreg] at s5
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 s5)))
  simp only [List.nil_append, List.append_nil] at hseq
  rw [h1S, h2S] at hseq
  exact runs_mono (by omega) hseq

/-- State-preserving `geqFlagG (ρ rA) (ρ rB) (ρ rOut + dOut) (ρ rCw) (ρ rP)` on `Stmt 25`.
    Since `geqFlagG` is palindromic, this emits both forward and reverse! -/
def emitGeqFlagAt (rA rB rOut rCw rP : Fin 26) (dOut : Nat) : Stmt 25 :=
  .seq (emitGeqAt rA rB rCw rP)
  (.seq (emitCXLin rP rOut rCw 2 0 0 dOut)
        (emitGeqRevAt rA rB rCw rP))

theorem emitGeqFlagAt_spec {m : Nat} {w : List OutSym} (rA rB rOut rCw rP : Fin 26)
    (hA : rA.val < 14) (hB : rB.val < 14) (hO : rOut.val < 14) (hW : rCw.val < 14) (hP : rP.val < 14)
    (dOut : Nat) (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ)
    (ham : ρ rA + ρ rCw ≤ m) (hbm : ρ rB + ρ rCw ≤ m) (hpm : ρ rP + geqSize (ρ rCw) ≤ m)
    (hom : ρ rOut + dOut < m) (hWpos : 1 ≤ ρ rCw) (hbp : ρ rB ≠ ρ rP)
    (hAp : ρ rA + ρ rCw ≤ ρ rP ∨ ρ rP + geqSize (ρ rCw) ≤ ρ rA)
    (hne : ρ rP + 2 * ρ rCw ≠ ρ rOut + dOut) :
    Runs w (emitGeqFlagAt rA rB rOut rCw rP dOut) ρ pos ρ pos
      (ρ rCw * (4224 * m + 760) + 1700 * m + 2 * dOut + 1300)
      (encodeQuantumGates (compile m (geqFlagG (ρ rA) (ρ rB) (ρ rOut + dOut) (ρ rCw) (ρ rP)))) := by
  have hgs : geqSize (ρ rCw) = 3 * ρ rCw + 1 := rfl
  have s1 := emitGeqAt_spec (m := m) (w := w) rA rB rCw rP hA hB hW hP ρ pos hz ham hbm hpm hWpos hbp hAp
  have s2 := emitCXLin_spec (m := m) (w := w) rP rOut rCw hP hO hW 2 0 0 dOut ρ pos hz
    (by omega) (by simp only [Nat.zero_mul, Nat.add_zero]; exact hom)
    (by simp only [Nat.zero_mul, Nat.add_zero]; exact hne)
  have s3 := emitGeqRevAt_spec (m := m) (w := w) rA rB rCw rP hA hB hW hP ρ pos hz ham hbm hpm hWpos hbp hAp
  have hseq := runs_seq s1 (runs_seq s2 s3)
  simp only [Nat.zero_mul, Nat.add_zero, Nat.zero_add] at hseq
  unfold geqFlagG
  rw [enc_app, enc_app, List.append_assoc]
  have hmul : ρ rCw * (2112 * m + 370) + ρ rCw * (2112 * m + 380) ≤ ρ rCw * (4224 * m + 760) := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
  refine runs_mono ?_ hseq
  have h1 : ∀ x y z : Nat, x + y ≤ z → (x + 580 * m + 450) + (((16 * 2 + 276) * m + 10 * 2 + 2 * dOut + 80) + (y + 720 * m + 550)) ≤ z + 1700 * m + 2 * dOut + 1300 := fun x y z h => by omega
  exact h1 _ _ _ hmul

/-- State-preserving `addCleanG (ρ rA) (ρ rB) (ρ rWork) (ρ rWork + ρ rCw) (ρ rOut) (ρ rCw - 1)`
    using `rCw1` holding `ρ rCw - 1` and `rWork` holding `work`, `rS` holding `work + cw`. -/
def emitAddCleanAt (rA rB rC rS rO rN : Fin 26) : Stmt 25 :=
  .seq (emitAddLin rA rB rC rS rN 0 0 0 0 0 0 0 0)
  (.seq (emitCopyAt rS rO rN)
  (.seq (emitCXLin rC rO rN 1 0 1 0)
        (emitAddLinRev rA rB rC rS rN 0 0 0 0 0 0 0 0)))

theorem emitAddCleanAt_spec {m : Nat} {w : List OutSym} (rA rB rC rS rO rN : Fin 26)
    (hA : rA.val < 14) (hB : rB.val < 14) (hC : rC.val < 14) (hS : rS.val < 14)
    (hO : rO.val < 14) (hN : rN.val < 14)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ)
    (ham : ρ rA + ρ rN ≤ m) (hbm : ρ rB + ρ rN ≤ m)
    (hcm : ρ rC + 1 + ρ rN ≤ m) (hsm : ρ rS + ρ rN ≤ m) (hom : ρ rO + 1 + ρ rN ≤ m)
    (has : ρ rA ≠ ρ rS) (hbs : ρ rB ≠ ρ rS) (hcs : ρ rC ≠ ρ rS)
    (hac1 : ρ rA ≠ ρ rC + 1) (hbc1 : ρ rB ≠ ρ rC + 1)
    (hso : ρ rS ≠ ρ rO) (hco : ρ rC + ρ rN ≠ ρ rO + ρ rN) :
    Runs w (emitAddCleanAt rA rB rC rS rO rN) ρ pos ρ pos
      (ρ rN * (3936 * m + 700) + 1000 * m + 900)
      (encodeQuantumGates (compile m (addCleanG (ρ rA) (ρ rB) (ρ rC) (ρ rS) (ρ rO) (ρ rN)))) := by
  have s1 := emitAddLin_spec (m := m) (w := w) rA rB rC rS rN hA hB hC hS hN 0 0 0 0 0 0 0 0 ρ pos hz
    (by simp; exact ham) (by simp; exact hbm) (by simp; exact hcm) (by simp; exact hsm)
    (by simp; exact has) (by simp; exact hbs) (by simp; exact hcs) (by simp; exact hac1) (by simp; exact hbc1)
  have s2 := emitCopyAt_spec (m := m) (w := w) rS rO rN hS hO hN ρ pos hz hsm (by omega) hso
  have s3 := emitCXLin_spec (m := m) (w := w) rC rO rN hC hO hN 1 0 1 0 ρ pos hz
    (by simp only [Nat.one_mul, Nat.add_zero]; omega)
    (by simp only [Nat.one_mul, Nat.add_zero]; omega)
    (by simp only [Nat.one_mul, Nat.add_zero]; exact hco)
  have s4 := emitAddLinRev_spec (m := m) (w := w) rA rB rC rS rN hA hB hC hS hN 0 0 0 0 0 0 0 0 ρ pos hz
    (by simp; exact ham) (by simp; exact hbm) (by simp; exact hcm) (by simp; exact hsm)
    (by simp; exact has) (by simp; exact hbs) (by simp; exact hcs) (by simp; exact hac1) (by simp; exact hbc1)
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 s4))
  simp only [Nat.zero_mul, Nat.one_mul, Nat.add_zero, Nat.zero_add, Nat.mul_zero] at hseq
  unfold addCleanG
  rw [enc_app, enc_app, enc_app]
  simp only [List.append_assoc] at hseq ⊢
  have hmul : ρ rN * (1824 * m + 320) + ρ rN * (192 * m + 27) + ρ rN * (1824 * m + 300) ≤ ρ rN * (3936 * m + 700) := by
    rw [← Nat.mul_add, ← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
  refine runs_mono ?_ hseq
  have h1 : ∀ x y z w : Nat, x + y + z ≤ w → (x + 144 * m + 200) + ((y + 96 * m + 60) + (((16 * (1 + 1) + 276) * m + 10 * (1 + 1) + 80) + (z + 224 * m + 260))) ≤ w + 1000 * m + 900 := fun x y z w h => by omega
  exact h1 _ _ _ _ hmul

def emitAddCleanRevAt (rA rB rC rS rO rN : Fin 26) : Stmt 25 :=
  .seq (emitAddLin rA rB rC rS rN 0 0 0 0 0 0 0 0)
  (.seq (emitCXLin rC rO rN 1 0 1 0)
  (.seq (emitCopyRevAt rS rO rN)
        (emitAddLinRev rA rB rC rS rN 0 0 0 0 0 0 0 0)))

theorem emitAddCleanRevAt_spec {m : Nat} {w : List OutSym} (rA rB rC rS rO rN : Fin 26)
    (hA : rA.val < 14) (hB : rB.val < 14) (hC : rC.val < 14) (hS : rS.val < 14)
    (hO : rO.val < 14) (hN : rN.val < 14)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ)
    (ham : ρ rA + ρ rN ≤ m) (hbm : ρ rB + ρ rN ≤ m)
    (hcm : ρ rC + 1 + ρ rN ≤ m) (hsm : ρ rS + ρ rN ≤ m) (hom : ρ rO + 1 + ρ rN ≤ m)
    (has : ρ rA ≠ ρ rS) (hbs : ρ rB ≠ ρ rS) (hcs : ρ rC ≠ ρ rS)
    (hac1 : ρ rA ≠ ρ rC + 1) (hbc1 : ρ rB ≠ ρ rC + 1)
    (hso : ρ rS ≠ ρ rO) (hco : ρ rC + ρ rN ≠ ρ rO + ρ rN) :
    Runs w (emitAddCleanRevAt rA rB rC rS rO rN) ρ pos ρ pos
      (ρ rN * (3936 * m + 700) + 1000 * m + 900)
      (encodeQuantumGates (compile m (addCleanG (ρ rA) (ρ rB) (ρ rC) (ρ rS) (ρ rO) (ρ rN)).reverse)) := by
  have s1 := emitAddLin_spec (m := m) (w := w) rA rB rC rS rN hA hB hC hS hN 0 0 0 0 0 0 0 0 ρ pos hz
    (by simp; exact ham) (by simp; exact hbm) (by simp; exact hcm) (by simp; exact hsm)
    (by simp; exact has) (by simp; exact hbs) (by simp; exact hcs) (by simp; exact hac1) (by simp; exact hbc1)
  have s2 := emitCXLin_spec (m := m) (w := w) rC rO rN hC hO hN 1 0 1 0 ρ pos hz
    (by simp only [Nat.one_mul, Nat.add_zero]; omega)
    (by simp only [Nat.one_mul, Nat.add_zero]; omega)
    (by simp only [Nat.one_mul, Nat.add_zero]; exact hco)
  have s3 := emitCopyRevAt_spec (m := m) (w := w) rS rO rN hS hO hN ρ pos hz hsm (by omega) hso
  have s4 := emitAddLinRev_spec (m := m) (w := w) rA rB rC rS rN hA hB hC hS hN 0 0 0 0 0 0 0 0 ρ pos hz
    (by simp; exact ham) (by simp; exact hbm) (by simp; exact hcm) (by simp; exact hsm)
    (by simp; exact has) (by simp; exact hbs) (by simp; exact hcs) (by simp; exact hac1) (by simp; exact hbc1)
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 s4))
  simp only [Nat.zero_mul, Nat.one_mul, Nat.add_zero, Nat.zero_add, Nat.mul_zero] at hseq
  unfold addCleanG
  simp only [List.reverse_append, List.reverse_reverse, List.reverse_singleton]
  rw [enc_app, enc_app, enc_app]
  simp only [List.append_assoc] at hseq ⊢
  have hmul : ρ rN * (1824 * m + 320) + ρ rN * (192 * m + 40) + ρ rN * (1824 * m + 300) ≤ ρ rN * (3936 * m + 700) := by
    rw [← Nat.mul_add, ← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
  refine runs_mono ?_ hseq
  have h1 : ∀ x y z w : Nat, x + y + z ≤ w → (x + 144 * m + 200) + ((((16 * (1 + 1) + 276) * m + 10 * (1 + 1) + 80) + ((y + 128 * m + 80) + (z + 224 * m + 260)))) ≤ w + 1000 * m + 900 := fun x y z w h => by omega
  exact h1 _ _ _ _ hmul

/-! ## 6. `mctrl2G`, `mctrl3G`, `mctrl4G`, `baseSectorG`, `stepBitG` (fwd & rev) on `Stmt 25` -/

private def emitOptX (r : Fin 26) (d : Nat) (b : Bool) : Stmt 25 :=
  if b then .skip else emitXOff r d

private theorem emitOptX_spec {m : Nat} {w : List OutSym} (r : Fin 26) (hr : r.val < 14)
    (d : Nat) (b : Bool) (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ) (hm : ρ r + d < m) :
    Runs w (emitOptX r d b) ρ pos ρ pos (162 * m + 50)
      (encodeQuantumGates (compile m (if b then [] else [AG.x (ρ r + d)]))) := by
  cases b
  · exact emitXOff_spec r hr d ρ pos hz hm
  · exact runs_mono (by omega) runs_skip

/-- State-preserving `mctrl2G (ρ r0 + d0) b0 (ρ r1 + d1) b1 (ρ rT + dT)` (palindromic). -/
def emitMctrl2At (r0 : Fin 26) (d0 : Nat) (b0 : Bool) (r1 : Fin 26) (d1 : Nat) (b1 : Bool)
    (rT : Fin 26) (dT : Nat) : Stmt 25 :=
  .seq (emitOptX r0 d0 b0)
  (.seq (emitOptX r1 d1 b1)
  (.seq (emitCCXOff r0 r1 rT d0 d1 dT)
  (.seq (emitOptX r1 d1 b1)
        (emitOptX r0 d0 b0))))

theorem emitMctrl2At_spec {m : Nat} {w : List OutSym}
    (r0 : Fin 26) (h0 : r0.val < 14) (d0 : Nat) (b0 : Bool)
    (r1 : Fin 26) (h1 : r1.val < 14) (d1 : Nat) (b1 : Bool)
    (rT : Fin 26) (hT : rT.val < 14) (dT : Nat)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ)
    (hm0 : ρ r0 + d0 < m) (hm1 : ρ r1 + d1 < m) (hmT : ρ rT + dT < m)
    (hn0 : ρ r0 + d0 ≠ ρ rT + dT) (hn1 : ρ r1 + d1 ≠ ρ rT + dT) :
    Runs w (emitMctrl2At r0 d0 b0 r1 d1 b1 rT dT) ρ pos ρ pos (1100 * m + 300)
      (encodeQuantumGates (compile m (mctrl2G (ρ r0 + d0) b0 (ρ r1 + d1) b1 (ρ rT + dT)))) := by
  have s1 := emitOptX_spec (m := m) (w := w) r0 h0 d0 b0 ρ pos hz hm0
  have s2 := emitOptX_spec (m := m) (w := w) r1 h1 d1 b1 ρ pos hz hm1
  have s3 := emitCCXOff_spec (m := m) (w := w) r0 r1 rT h0 h1 hT d0 d1 dT ρ pos hz hm0 hm1 hmT hn0 hn1
  have s4 := emitOptX_spec (m := m) (w := w) r1 h1 d1 b1 ρ pos hz hm1
  have s5 := emitOptX_spec (m := m) (w := w) r0 h0 d0 b0 ρ pos hz hm0
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 s5)))
  unfold mctrl2G; dsimp only
  have hrev : ((if b0 then [] else [AG.x (ρ r0 + d0)]) ++ (if b1 then [] else [AG.x (ρ r1 + d1)])).reverse =
      (if b1 then [] else [AG.x (ρ r1 + d1)]) ++ (if b0 then [] else [AG.x (ρ r0 + d0)]) := by
    cases b0 <;> cases b1 <;> simp
  rw [hrev, enc_app, enc_app, enc_app, enc_app]
  simp only [List.append_assoc] at hseq ⊢
  exact runs_mono (by omega) hseq

/-- State-preserving `mctrl3G` (palindromic). -/
def emitMctrl3At (r0 : Fin 26) (d0 : Nat) (b0 : Bool) (r1 : Fin 26) (d1 : Nat) (b1 : Bool)
    (r2 : Fin 26) (d2 : Nat) (b2 : Bool) (rT : Fin 26) (dT : Nat) (rP : Fin 26) (dP : Nat) : Stmt 25 :=
  .seq (emitOptX r0 d0 b0)
  (.seq (emitOptX r1 d1 b1)
  (.seq (emitOptX r2 d2 b2)
  (.seq (emitCCXOff r0 r1 rP d0 d1 dP)
  (.seq (emitCCXOff rP r2 rT dP d2 dT)
  (.seq (emitCCXOff r0 r1 rP d0 d1 dP)
  (.seq (emitOptX r2 d2 b2)
  (.seq (emitOptX r1 d1 b1)
        (emitOptX r0 d0 b0))))))))

theorem emitMctrl3At_spec {m : Nat} {w : List OutSym}
    (r0 : Fin 26) (h0 : r0.val < 14) (d0 : Nat) (b0 : Bool)
    (r1 : Fin 26) (h1 : r1.val < 14) (d1 : Nat) (b1 : Bool)
    (r2 : Fin 26) (h2 : r2.val < 14) (d2 : Nat) (b2 : Bool)
    (rT : Fin 26) (hT : rT.val < 14) (dT : Nat)
    (rP : Fin 26) (hP : rP.val < 14) (dP : Nat)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ)
    (hm0 : ρ r0 + d0 < m) (hm1 : ρ r1 + d1 < m) (hm2 : ρ r2 + d2 < m)
    (hmT : ρ rT + dT < m) (hmP : ρ rP + dP < m)
    (hn0P : ρ r0 + d0 ≠ ρ rP + dP) (hn1P : ρ r1 + d1 ≠ ρ rP + dP)
    (hnPT : ρ rP + dP ≠ ρ rT + dT) (hn2T : ρ r2 + d2 ≠ ρ rT + dT) :
    Runs w (emitMctrl3At r0 d0 b0 r1 d1 b1 r2 d2 b2 rT dT rP dP) ρ pos ρ pos (2200 * m + 600)
      (encodeQuantumGates (compile m (mctrl3G (ρ r0 + d0) b0 (ρ r1 + d1) b1 (ρ r2 + d2) b2 (ρ rT + dT) (ρ rP + dP)))) := by
  have s1 := emitOptX_spec (m := m) (w := w) r0 h0 d0 b0 ρ pos hz hm0
  have s2 := emitOptX_spec (m := m) (w := w) r1 h1 d1 b1 ρ pos hz hm1
  have s3 := emitOptX_spec (m := m) (w := w) r2 h2 d2 b2 ρ pos hz hm2
  have s4 := emitCCXOff_spec (m := m) (w := w) r0 r1 rP h0 h1 hP d0 d1 dP ρ pos hz hm0 hm1 hmP hn0P hn1P
  have s5 := emitCCXOff_spec (m := m) (w := w) rP r2 rT hP h2 hT dP d2 dT ρ pos hz hmP hm2 hmT hnPT hn2T
  have s6 := emitCCXOff_spec (m := m) (w := w) r0 r1 rP h0 h1 hP d0 d1 dP ρ pos hz hm0 hm1 hmP hn0P hn1P
  have s7 := emitOptX_spec (m := m) (w := w) r2 h2 d2 b2 ρ pos hz hm2
  have s8 := emitOptX_spec (m := m) (w := w) r1 h1 d1 b1 ρ pos hz hm1
  have s9 := emitOptX_spec (m := m) (w := w) r0 h0 d0 b0 ρ pos hz hm0
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6 (runs_seq s7 (runs_seq s8 s9)))))))
  unfold mctrl3G; dsimp only
  have hrev : (((if b0 then [] else [AG.x (ρ r0 + d0)]) ++ (if b1 then [] else [AG.x (ρ r1 + d1)])) ++
      (if b2 then [] else [AG.x (ρ r2 + d2)])).reverse =
      (if b2 then [] else [AG.x (ρ r2 + d2)]) ++ (if b1 then [] else [AG.x (ρ r1 + d1)]) ++
      (if b0 then [] else [AG.x (ρ r0 + d0)]) := by
    cases b0 <;> cases b1 <;> cases b2 <;> simp
  have hmid : [AG.ccx (ρ r0 + d0) (ρ r1 + d1) (ρ rP + dP),
      AG.ccx (ρ rP + dP) (ρ r2 + d2) (ρ rT + dT),
      AG.ccx (ρ r0 + d0) (ρ r1 + d1) (ρ rP + dP)] =
      [AG.ccx (ρ r0 + d0) (ρ r1 + d1) (ρ rP + dP)] ++
      [AG.ccx (ρ rP + dP) (ρ r2 + d2) (ρ rT + dT)] ++
      [AG.ccx (ρ r0 + d0) (ρ r1 + d1) (ρ rP + dP)] := rfl
  rw [hrev, hmid]
  repeat rw [enc_app]
  simp only [List.append_assoc] at hseq ⊢
  exact runs_mono (by omega) hseq

/-- State-preserving `mctrl4G` (palindromic). -/
def emitMctrl4At (r0 : Fin 26) (d0 : Nat) (b0 : Bool) (r1 : Fin 26) (d1 : Nat) (b1 : Bool)
    (r2 : Fin 26) (d2 : Nat) (b2 : Bool) (r3 : Fin 26) (d3 : Nat) (b3 : Bool)
    (rT : Fin 26) (dT : Nat) (rP : Fin 26) (dP : Nat) : Stmt 25 :=
  .seq (emitOptX r0 d0 b0)
  (.seq (emitOptX r1 d1 b1)
  (.seq (emitOptX r2 d2 b2)
  (.seq (emitOptX r3 d3 b3)
  (.seq (emitCCXOff r0 r1 rP d0 d1 dP)
  (.seq (emitCCXOff rP r2 rP dP d2 (dP + 1))
  (.seq (emitCCXOff rP r3 rT (dP + 1) d3 dT)
  (.seq (emitCCXOff rP r2 rP dP d2 (dP + 1))
  (.seq (emitCCXOff r0 r1 rP d0 d1 dP)
  (.seq (emitOptX r3 d3 b3)
  (.seq (emitOptX r2 d2 b2)
  (.seq (emitOptX r1 d1 b1)
        (emitOptX r0 d0 b0))))))))))))

theorem emitMctrl4At_spec {m : Nat} {w : List OutSym}
    (r0 : Fin 26) (h0 : r0.val < 14) (d0 : Nat) (b0 : Bool)
    (r1 : Fin 26) (h1 : r1.val < 14) (d1 : Nat) (b1 : Bool)
    (r2 : Fin 26) (h2 : r2.val < 14) (d2 : Nat) (b2 : Bool)
    (r3 : Fin 26) (h3 : r3.val < 14) (d3 : Nat) (b3 : Bool)
    (rT : Fin 26) (hT : rT.val < 14) (dT : Nat)
    (rP : Fin 26) (hP : rP.val < 14) (dP : Nat)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ)
    (hm0 : ρ r0 + d0 < m) (hm1 : ρ r1 + d1 < m) (hm2 : ρ r2 + d2 < m) (hm3 : ρ r3 + d3 < m)
    (hmT : ρ rT + dT < m) (hmP1 : ρ rP + dP + 1 < m)
    (hn0P : ρ r0 + d0 ≠ ρ rP + dP) (hn1P : ρ r1 + d1 ≠ ρ rP + dP)
    (hn2P1 : ρ r2 + d2 ≠ ρ rP + dP + 1) (hnP1T : ρ rP + dP + 1 ≠ ρ rT + dT)
    (hn3T : ρ r3 + d3 ≠ ρ rT + dT) :
    Runs w (emitMctrl4At r0 d0 b0 r1 d1 b1 r2 d2 b2 r3 d3 b3 rT dT rP dP) ρ pos ρ pos (3300 * m + 900)
      (encodeQuantumGates (compile m (mctrl4G (ρ r0 + d0) b0 (ρ r1 + d1) b1 (ρ r2 + d2) b2 (ρ r3 + d3) b3 (ρ rT + dT) (ρ rP + dP)))) := by
  have s1 := emitOptX_spec (m := m) (w := w) r0 h0 d0 b0 ρ pos hz hm0
  have s2 := emitOptX_spec (m := m) (w := w) r1 h1 d1 b1 ρ pos hz hm1
  have s3 := emitOptX_spec (m := m) (w := w) r2 h2 d2 b2 ρ pos hz hm2
  have s4 := emitOptX_spec (m := m) (w := w) r3 h3 d3 b3 ρ pos hz hm3
  have s5 := emitCCXOff_spec (m := m) (w := w) r0 r1 rP h0 h1 hP d0 d1 dP ρ pos hz hm0 hm1 (by omega) hn0P hn1P
  have s6 := emitCCXOff_spec (m := m) (w := w) rP r2 rP hP h2 hP dP d2 (dP + 1) ρ pos hz (by omega) hm2 (by omega) (by omega) (by omega)
  have s7 := emitCCXOff_spec (m := m) (w := w) rP r3 rT hP h3 hT (dP + 1) d3 dT ρ pos hz (by omega) hm3 hmT (by omega) hn3T
  have s8 := emitCCXOff_spec (m := m) (w := w) rP r2 rP hP h2 hP dP d2 (dP + 1) ρ pos hz (by omega) hm2 (by omega) (by omega) (by omega)
  have s9 := emitCCXOff_spec (m := m) (w := w) r0 r1 rP h0 h1 hP d0 d1 dP ρ pos hz hm0 hm1 (by omega) hn0P hn1P
  have s10 := emitOptX_spec (m := m) (w := w) r3 h3 d3 b3 ρ pos hz hm3
  have s11 := emitOptX_spec (m := m) (w := w) r2 h2 d2 b2 ρ pos hz hm2
  have s12 := emitOptX_spec (m := m) (w := w) r1 h1 d1 b1 ρ pos hz hm1
  have s13 := emitOptX_spec (m := m) (w := w) r0 h0 d0 b0 ρ pos hz hm0
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6
    (runs_seq s7 (runs_seq s8 (runs_seq s9 (runs_seq s10 (runs_seq s11 (runs_seq s12 s13)))))))))))
  unfold mctrl4G; dsimp only
  have hrev : ((((if b0 then [] else [AG.x (ρ r0 + d0)]) ++ (if b1 then [] else [AG.x (ρ r1 + d1)])) ++
      (if b2 then [] else [AG.x (ρ r2 + d2)])) ++ (if b3 then [] else [AG.x (ρ r3 + d3)])).reverse =
      (if b3 then [] else [AG.x (ρ r3 + d3)]) ++ (if b2 then [] else [AG.x (ρ r2 + d2)]) ++
      (if b1 then [] else [AG.x (ρ r1 + d1)]) ++ (if b0 then [] else [AG.x (ρ r0 + d0)]) := by
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp
  have hmid : [AG.ccx (ρ r0 + d0) (ρ r1 + d1) (ρ rP + dP),
      AG.ccx (ρ rP + dP) (ρ r2 + d2) (ρ rP + dP + 1),
      AG.ccx (ρ rP + dP + 1) (ρ r3 + d3) (ρ rT + dT),
      AG.ccx (ρ rP + dP) (ρ r2 + d2) (ρ rP + dP + 1),
      AG.ccx (ρ r0 + d0) (ρ r1 + d1) (ρ rP + dP)] =
      [AG.ccx (ρ r0 + d0) (ρ r1 + d1) (ρ rP + dP)] ++
      [AG.ccx (ρ rP + dP) (ρ r2 + d2) (ρ rP + (dP + 1))] ++
      [AG.ccx (ρ rP + (dP + 1)) (ρ r3 + d3) (ρ rT + dT)] ++
      [AG.ccx (ρ rP + dP) (ρ r2 + d2) (ρ rP + (dP + 1))] ++
      [AG.ccx (ρ r0 + d0) (ρ r1 + d1) (ρ rP + dP)] := by
    simp only [Nat.add_assoc]; rfl
  rw [hrev, hmid]
  repeat rw [enc_app]
  simp only [List.append_assoc] at hseq ⊢
  exact runs_mono (by omega) hseq

/-- State-preserving `baseSectorG (ρ rP + 0) (ρ rP + 1) (ρ rP + 2) (ρ rP + 3) (ρ rC + 1) (ρ rC + 2) (ρ rC + 3) (ρ rW)`. -/
def emitBaseSectorAt (rP rC rW : Fin 26) : Stmt 25 :=
  .seq (emitMctrl4At rP 0 true  rP 1 true  rP 2 true  rP 3 true  rC 1 rW 0)
  (.seq (emitMctrl3At rP 0 true  rP 1 true  rP 2 false rC 1 rW 0)
  (.seq (emitMctrl3At rP 0 true  rP 1 true  rP 2 false rC 2 rW 0)
  (.seq (emitMctrl3At rP 0 true  rP 1 true  rP 2 false rC 3 rW 0)
  (.seq (emitMctrl2At rP 0 true  rP 1 false rC 2)
  (.seq (emitMctrl2At rP 0 true  rP 1 false rC 3)
  (.seq (emitMctrl2At rP 0 false rP 1 true  rC 2)
  (.seq (emitMctrl3At rP 0 false rP 1 false rP 2 true  rC 1 rW 0)
  (.seq (emitMctrl3At rP 0 false rP 1 false rP 2 true  rC 2 rW 0)
  (.seq (emitMctrl4At rP 0 false rP 1 false rP 2 false rP 3 true  rC 3 rW 0)
  (.seq (emitMctrl4At rP 0 false rP 1 false rP 2 false rP 3 false rC 1 rW 0)
        (emitMctrl4At rP 0 false rP 1 false rP 2 false rP 3 false rC 3 rW 0)))))))))))

def emitBaseSectorRevAt (rP rC rW : Fin 26) : Stmt 25 :=
  .seq (emitMctrl4At rP 0 false rP 1 false rP 2 false rP 3 false rC 3 rW 0)
  (.seq (emitMctrl4At rP 0 false rP 1 false rP 2 false rP 3 false rC 1 rW 0)
  (.seq (emitMctrl4At rP 0 false rP 1 false rP 2 false rP 3 true  rC 3 rW 0)
  (.seq (emitMctrl3At rP 0 false rP 1 false rP 2 true  rC 2 rW 0)
  (.seq (emitMctrl3At rP 0 false rP 1 false rP 2 true  rC 1 rW 0)
  (.seq (emitMctrl2At rP 0 false rP 1 true  rC 2)
  (.seq (emitMctrl2At rP 0 true  rP 1 false rC 3)
  (.seq (emitMctrl2At rP 0 true  rP 1 false rC 2)
  (.seq (emitMctrl3At rP 0 true  rP 1 true  rP 2 false rC 3 rW 0)
  (.seq (emitMctrl3At rP 0 true  rP 1 true  rP 2 false rC 2 rW 0)
  (.seq (emitMctrl3At rP 0 true  rP 1 true  rP 2 false rC 1 rW 0)
        (emitMctrl4At rP 0 true  rP 1 true  rP 2 true  rP 3 true  rC 1 rW 0)))))))))))

theorem emitBaseSectorAt_spec {m : Nat} {w : List OutSym} (rP rC rW : Fin 26)
    (hP : rP.val < 14) (hC : rC.val < 14) (hW : rW.val < 14)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ)
    (hpm : ρ rP + 4 ≤ m) (hcm : ρ rC + 4 ≤ m) (hwm : ρ rW + 2 ≤ m)
    (hPW : ρ rP + 4 ≤ ρ rW) (hCP : ρ rC + 4 ≤ ρ rP ∨ ρ rP + 4 ≤ ρ rC)
    (hCW : ρ rC + 4 ≤ ρ rW ∨ ρ rW + 2 ≤ ρ rC) :
    Runs w (emitBaseSectorAt rP rC rW) ρ pos ρ pos (30000 * m + 8000)
      (encodeQuantumGates (compile m
        (baseSectorG (ρ rP + 0) (ρ rP + 1) (ρ rP + 2) (ρ rP + 3)
          (ρ rC + 1) (ρ rC + 2) (ρ rC + 3) (ρ rW)))) := by
  have s1 := emitMctrl4At_spec (m := m) (w := w) rP hP 0 true rP hP 1 true rP hP 2 true rP hP 3 true rC hC 1 rW hW 0 ρ pos hz (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have s2 := emitMctrl3At_spec (m := m) (w := w) rP hP 0 true rP hP 1 true rP hP 2 false rC hC 1 rW hW 0 ρ pos hz (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have s3 := emitMctrl3At_spec (m := m) (w := w) rP hP 0 true rP hP 1 true rP hP 2 false rC hC 2 rW hW 0 ρ pos hz (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have s4 := emitMctrl3At_spec (m := m) (w := w) rP hP 0 true rP hP 1 true rP hP 2 false rC hC 3 rW hW 0 ρ pos hz (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have s5 := emitMctrl2At_spec (m := m) (w := w) rP hP 0 true rP hP 1 false rC hC 2 ρ pos hz (by omega) (by omega) (by omega) (by omega) (by omega)
  have s6 := emitMctrl2At_spec (m := m) (w := w) rP hP 0 true rP hP 1 false rC hC 3 ρ pos hz (by omega) (by omega) (by omega) (by omega) (by omega)
  have s7 := emitMctrl2At_spec (m := m) (w := w) rP hP 0 false rP hP 1 true rC hC 2 ρ pos hz (by omega) (by omega) (by omega) (by omega) (by omega)
  have s8 := emitMctrl3At_spec (m := m) (w := w) rP hP 0 false rP hP 1 false rP hP 2 true rC hC 1 rW hW 0 ρ pos hz (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have s9 := emitMctrl3At_spec (m := m) (w := w) rP hP 0 false rP hP 1 false rP hP 2 true rC hC 2 rW hW 0 ρ pos hz (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have s10 := emitMctrl4At_spec (m := m) (w := w) rP hP 0 false rP hP 1 false rP hP 2 false rP hP 3 true rC hC 3 rW hW 0 ρ pos hz (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have s11 := emitMctrl4At_spec (m := m) (w := w) rP hP 0 false rP hP 1 false rP hP 2 false rP hP 3 false rC hC 1 rW hW 0 ρ pos hz (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have s12 := emitMctrl4At_spec (m := m) (w := w) rP hP 0 false rP hP 1 false rP hP 2 false rP hP 3 false rC hC 3 rW hW 0 ρ pos hz (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6
    (runs_seq s7 (runs_seq s8 (runs_seq s9 (runs_seq s10 (runs_seq s11 s12))))))))))
  unfold baseSectorG
  repeat rw [enc_app]
  simp only [List.append_assoc] at hseq ⊢
  exact runs_mono (by omega) hseq

theorem emitBaseSectorRevAt_spec {m : Nat} {w : List OutSym} (rP rC rW : Fin 26)
    (hP : rP.val < 14) (hC : rC.val < 14) (hW : rW.val < 14)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ)
    (hpm : ρ rP + 4 ≤ m) (hcm : ρ rC + 4 ≤ m) (hwm : ρ rW + 2 ≤ m)
    (hPW : ρ rP + 4 ≤ ρ rW) (hCP : ρ rC + 4 ≤ ρ rP ∨ ρ rP + 4 ≤ ρ rC)
    (hCW : ρ rC + 4 ≤ ρ rW ∨ ρ rW + 2 ≤ ρ rC) :
    Runs w (emitBaseSectorRevAt rP rC rW) ρ pos ρ pos (30000 * m + 8000)
      (encodeQuantumGates (compile m
        (baseSectorG (ρ rP + 0) (ρ rP + 1) (ρ rP + 2) (ρ rP + 3)
          (ρ rC + 1) (ρ rC + 2) (ρ rC + 3) (ρ rW)).reverse)) := by
  have s12 := emitMctrl4At_spec (m := m) (w := w) rP hP 0 false rP hP 1 false rP hP 2 false rP hP 3 false rC hC 3 rW hW 0 ρ pos hz (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have s11 := emitMctrl4At_spec (m := m) (w := w) rP hP 0 false rP hP 1 false rP hP 2 false rP hP 3 false rC hC 1 rW hW 0 ρ pos hz (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have s10 := emitMctrl4At_spec (m := m) (w := w) rP hP 0 false rP hP 1 false rP hP 2 false rP hP 3 true rC hC 3 rW hW 0 ρ pos hz (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have s9 := emitMctrl3At_spec (m := m) (w := w) rP hP 0 false rP hP 1 false rP hP 2 true rC hC 2 rW hW 0 ρ pos hz (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have s8 := emitMctrl3At_spec (m := m) (w := w) rP hP 0 false rP hP 1 false rP hP 2 true rC hC 1 rW hW 0 ρ pos hz (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have s7 := emitMctrl2At_spec (m := m) (w := w) rP hP 0 false rP hP 1 true rC hC 2 ρ pos hz (by omega) (by omega) (by omega) (by omega) (by omega)
  have s6 := emitMctrl2At_spec (m := m) (w := w) rP hP 0 true rP hP 1 false rC hC 3 ρ pos hz (by omega) (by omega) (by omega) (by omega) (by omega)
  have s5 := emitMctrl2At_spec (m := m) (w := w) rP hP 0 true rP hP 1 false rC hC 2 ρ pos hz (by omega) (by omega) (by omega) (by omega) (by omega)
  have s4 := emitMctrl3At_spec (m := m) (w := w) rP hP 0 true rP hP 1 true rP hP 2 false rC hC 3 rW hW 0 ρ pos hz (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have s3 := emitMctrl3At_spec (m := m) (w := w) rP hP 0 true rP hP 1 true rP hP 2 false rC hC 2 rW hW 0 ρ pos hz (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have s2 := emitMctrl3At_spec (m := m) (w := w) rP hP 0 true rP hP 1 true rP hP 2 false rC hC 1 rW hW 0 ρ pos hz (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have s1 := emitMctrl4At_spec (m := m) (w := w) rP hP 0 true rP hP 1 true rP hP 2 true rP hP 3 true rC hC 1 rW hW 0 ρ pos hz (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hseq := runs_seq s12 (runs_seq s11 (runs_seq s10 (runs_seq s9 (runs_seq s8 (runs_seq s7
    (runs_seq s6 (runs_seq s5 (runs_seq s4 (runs_seq s3 (runs_seq s2 s1))))))))))
  unfold baseSectorG
  simp only [List.reverse_append, mctrl2G_reverse, mctrl3G_reverse, mctrl4G_reverse]
  repeat rw [enc_app]
  exact runs_mono (by omega) hseq

/-- State-preserving `stepBitG (ρ rT + 0) (ρ rT + 1) (ρ rT + 2) (ρ rP + 0)..(ρ rP + 4) (ρ rT + 3) (ρ rW)`. -/
def emitStepBitAt (rT rP rW : Fin 26) : Stmt 25 :=
  .seq (emitMctrl4At rT 0 false rT 1 false rT 2 false rP 0 false rT 3 rW 0)
  (.seq (emitMctrl4At rT 0 true  rT 1 false rT 2 false rP 1 false rT 3 rW 0)
  (.seq (emitMctrl4At rT 0 false rT 1 true  rT 2 false rP 1 false rT 3 rW 0)
  (.seq (emitMctrl4At rT 0 true  rT 1 true  rT 2 false rP 2 false rT 3 rW 0)
  (.seq (emitMctrl4At rT 0 false rT 1 false rT 2 true  rP 2 false rT 3 rW 0)
  (.seq (emitMctrl4At rT 0 true  rT 1 false rT 2 true  rP 3 false rT 3 rW 0)
  (.seq (emitMctrl4At rT 0 false rT 1 true  rT 2 true  rP 3 false rT 3 rW 0)
        (emitMctrl4At rT 0 true  rT 1 true  rT 2 true  rP 4 false rT 3 rW 0)))))))

def emitStepBitRevAt (rT rP rW : Fin 26) : Stmt 25 :=
  .seq (emitMctrl4At rT 0 true  rT 1 true  rT 2 true  rP 4 false rT 3 rW 0)
  (.seq (emitMctrl4At rT 0 false rT 1 true  rT 2 true  rP 3 false rT 3 rW 0)
  (.seq (emitMctrl4At rT 0 true  rT 1 false rT 2 true  rP 3 false rT 3 rW 0)
  (.seq (emitMctrl4At rT 0 false rT 1 false rT 2 true  rP 2 false rT 3 rW 0)
  (.seq (emitMctrl4At rT 0 true  rT 1 true  rT 2 false rP 2 false rT 3 rW 0)
  (.seq (emitMctrl4At rT 0 false rT 1 true  rT 2 false rP 1 false rT 3 rW 0)
  (.seq (emitMctrl4At rT 0 true  rT 1 false rT 2 false rP 1 false rT 3 rW 0)
        (emitMctrl4At rT 0 false rT 1 false rT 2 false rP 0 false rT 3 rW 0)))))))

theorem emitStepBitAt_spec {m : Nat} {w : List OutSym} (rT rP rW : Fin 26)
    (hT : rT.val < 14) (hP : rP.val < 14) (hW : rW.val < 14)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ)
    (htm : ρ rT + 4 ≤ m) (hpm : ρ rP + 5 ≤ m) (hwm : ρ rW + 2 ≤ m)
    (hTP : ρ rT + 4 ≤ ρ rP ∨ ρ rP + 5 ≤ ρ rT)
    (hTW : ρ rT + 4 ≤ ρ rW ∨ ρ rW + 2 ≤ ρ rT) :
    Runs w (emitStepBitAt rT rP rW) ρ pos ρ pos (27000 * m + 7500)
      (encodeQuantumGates (compile m
        (stepBitG (ρ rT) (ρ rT + 1) (ρ rT + 2)
          (ρ rP + 0) (ρ rP + 1) (ρ rP + 2) (ρ rP + 3) (ρ rP + 4) (ρ rT + 3) (ρ rW)))) := by
  have s1 := emitMctrl4At_spec (m := m) (w := w) rT hT 0 false rT hT 1 false rT hT 2 false rP hP 0 false rT hT 3 rW hW 0 ρ pos hz (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have s2 := emitMctrl4At_spec (m := m) (w := w) rT hT 0 true  rT hT 1 false rT hT 2 false rP hP 1 false rT hT 3 rW hW 0 ρ pos hz (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have s3 := emitMctrl4At_spec (m := m) (w := w) rT hT 0 false rT hT 1 true  rT hT 2 false rP hP 1 false rT hT 3 rW hW 0 ρ pos hz (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have s4 := emitMctrl4At_spec (m := m) (w := w) rT hT 0 true  rT hT 1 true  rT hT 2 false rP hP 2 false rT hT 3 rW hW 0 ρ pos hz (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have s5 := emitMctrl4At_spec (m := m) (w := w) rT hT 0 false rT hT 1 false rT hT 2 true  rP hP 2 false rT hT 3 rW hW 0 ρ pos hz (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have s6 := emitMctrl4At_spec (m := m) (w := w) rT hT 0 true  rT hT 1 false rT hT 2 true  rP hP 3 false rT hT 3 rW hW 0 ρ pos hz (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have s7 := emitMctrl4At_spec (m := m) (w := w) rT hT 0 false rT hT 1 true  rT hT 2 true  rP hP 3 false rT hT 3 rW hW 0 ρ pos hz (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have s8 := emitMctrl4At_spec (m := m) (w := w) rT hT 0 true  rT hT 1 true  rT hT 2 true  rP hP 4 false rT hT 3 rW hW 0 ρ pos hz (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6 (runs_seq s7 s8))))))
  unfold stepBitG
  repeat rw [enc_app]
  simp only [List.append_assoc] at hseq ⊢
  exact runs_mono (by omega) hseq

theorem emitStepBitRevAt_spec {m : Nat} {w : List OutSym} (rT rP rW : Fin 26)
    (hT : rT.val < 14) (hP : rP.val < 14) (hW : rW.val < 14)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ)
    (htm : ρ rT + 4 ≤ m) (hpm : ρ rP + 5 ≤ m) (hwm : ρ rW + 2 ≤ m)
    (hTP : ρ rT + 4 ≤ ρ rP ∨ ρ rP + 5 ≤ ρ rT)
    (hTW : ρ rT + 4 ≤ ρ rW ∨ ρ rW + 2 ≤ ρ rT) :
    Runs w (emitStepBitRevAt rT rP rW) ρ pos ρ pos (27000 * m + 7500)
      (encodeQuantumGates (compile m
        (stepBitG (ρ rT) (ρ rT + 1) (ρ rT + 2)
          (ρ rP + 0) (ρ rP + 1) (ρ rP + 2) (ρ rP + 3) (ρ rP + 4) (ρ rT + 3) (ρ rW)).reverse)) := by
  have s8 := emitMctrl4At_spec (m := m) (w := w) rT hT 0 true  rT hT 1 true  rT hT 2 true  rP hP 4 false rT hT 3 rW hW 0 ρ pos hz (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have s7 := emitMctrl4At_spec (m := m) (w := w) rT hT 0 false rT hT 1 true  rT hT 2 true  rP hP 3 false rT hT 3 rW hW 0 ρ pos hz (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have s6 := emitMctrl4At_spec (m := m) (w := w) rT hT 0 true  rT hT 1 false rT hT 2 true  rP hP 3 false rT hT 3 rW hW 0 ρ pos hz (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have s5 := emitMctrl4At_spec (m := m) (w := w) rT hT 0 false rT hT 1 false rT hT 2 true  rP hP 2 false rT hT 3 rW hW 0 ρ pos hz (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have s4 := emitMctrl4At_spec (m := m) (w := w) rT hT 0 true  rT hT 1 true  rT hT 2 false rP hP 2 false rT hT 3 rW hW 0 ρ pos hz (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have s3 := emitMctrl4At_spec (m := m) (w := w) rT hT 0 false rT hT 1 true  rT hT 2 false rP hP 1 false rT hT 3 rW hW 0 ρ pos hz (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have s2 := emitMctrl4At_spec (m := m) (w := w) rT hT 0 true  rT hT 1 false rT hT 2 false rP hP 1 false rT hT 3 rW hW 0 ρ pos hz (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have s1 := emitMctrl4At_spec (m := m) (w := w) rT hT 0 false rT hT 1 false rT hT 2 false rP hP 0 false rT hT 3 rW hW 0 ρ pos hz (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hseq := runs_seq s8 (runs_seq s7 (runs_seq s6 (runs_seq s5 (runs_seq s4 (runs_seq s3 (runs_seq s2 s1))))))
  unfold stepBitG
  simp only [List.reverse_append, mctrl4G_reverse]
  repeat rw [enc_app]
  exact runs_mono (by omega) hseq


/-! ## 7. `levelFlagsFwdG` (fwd & rev) on `Stmt 25` -/

-- Register layout for `emitLevelFlagsFwd25` / `emitLevelFlagsRev25`:
-- Inputs (read-only, 0..4): 0 = osCos, 1 = osSin, 2 = S, 3 = cw, 4 = p
-- Precomputed frame (5..10, zero on entry/exit):
--   5 = kc = p + 5, 6 = ks = p + 5 + cw, 7 = aux = p + 5 + 2*cw,
--   8 = cst = p + 5 + 3*cw, 9 = work = p + 5 + 4*cw, 10 = cw - 1
-- Scratch (11, zero on entry/exit; 12..25 zero on entry/exit):
--   11 = temporary (S + 1, aux + 1, or work + cw)

private theorem setR_11 (ρ : Regs 25) (v : Nat) (i : Fin 26) (h : i.val ≠ 11) :
    setR ρ 11 v i = ρ i := setR_other _ _ (Fin.ne_of_val_ne h)

private def loadKdFrame25 : Stmt 25 :=
  -- Assumes 5..25 = 0; loads 5..10 from 3 (cw) and 4 (p)
  .seq (addCopies 4 5 21 1) (.seq (addIncs 5 5)
  (.seq (addCopies 5 6 21 1) (.seq (addCopies 3 6 21 1)
  (.seq (addCopies 6 7 21 1) (.seq (addCopies 3 7 21 1)
  (.seq (addCopies 7 8 21 1) (.seq (addCopies 3 8 21 1)
  (.seq (addCopies 8 9 21 1) (.seq (addCopies 3 9 21 1)
  (.seq (addCopies 3 10 21 1) (.dec 10)))))))))))

private def zeroKdFrame25 : Stmt 25 :=
  .seq (zeroReg 5) (.seq (zeroReg 6) (.seq (zeroReg 7)
  (.seq (zeroReg 8) (.seq (zeroReg 9) (zeroReg 10)))))

private def kdFrameRegs (ρ : Regs 25) : Regs 25 :=
  setR (setR (setR (setR (setR (setR ρ
    5 (ρ 4 + kdOffKc))
    6 (ρ 4 + kdOffKs (ρ 3)))
    7 (ρ 4 + kdOffAux (ρ 3)))
    8 (ρ 4 + kdOffCst (ρ 3)))
    9 (ρ 4 + kdOffWork (ρ 3)))
    10 (ρ 3 - 1)

private theorem kdFrameRegs_ge11 (ρ : Regs 25) (i : Fin 26) (hi : 11 ≤ i.val) :
    kdFrameRegs ρ i = ρ i := by
  unfold kdFrameRegs
  rw [setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 10 by omega)),
      setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 9 by omega)),
      setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 8 by omega)),
      setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 7 by omega)),
      setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 6 by omega)),
      setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 5 by omega))]

private theorem loadKdFrame25_spec {m : Nat} {w : List OutSym}
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 5 ρ)
    (hpm : ρ 4 + kitaevDecodeSize (ρ 3) ≤ m) :
    Runs w loadKdFrame25 ρ pos (kdFrameRegs ρ) pos (200 * m + 160) [] := by
  have hkd : kitaevDecodeSize (ρ 3) = 7 * ρ 3 + 6 := rfl
  have s1 := addCopies_spec (w := w) (4 : Fin 26) 5 21 (by decide) (by decide) (by decide) 1 ρ pos (hz 21 (by decide))
  set ρ1 := setR ρ 5 (ρ 5 + 1 * ρ 4)
  have s2 := addIncs_spec (w := w) (5 : Fin 26) 5 ρ1 pos
  set ρ2 := setR ρ1 5 (ρ1 5 + 5)
  have h2_5 : ρ2 5 = ρ 4 + 5 := by simp [ρ2, ρ1, setR_same, hz 5 (by decide)]
  have s3 := addCopies_spec (w := w) (5 : Fin 26) 6 21 (by decide) (by decide) (by decide) 1 ρ2 pos (by simp [ρ2, ρ1, setR_other, hz 21 (by decide)])
  set ρ3 := setR ρ2 6 (ρ2 6 + 1 * ρ2 5)
  have s4 := addCopies_spec (w := w) (3 : Fin 26) 6 21 (by decide) (by decide) (by decide) 1 ρ3 pos (by simp [ρ3, ρ2, ρ1, setR_other, hz 21 (by decide)])
  set ρ4 := setR ρ3 6 (ρ3 6 + 1 * ρ3 3)
  have h4_6 : ρ4 6 = ρ 4 + 5 + ρ 3 := by
    simp [ρ4, setR_same]; simp [ρ3, setR_same, setR_other, h2_5]; simp [ρ2, ρ1, setR_other, hz 6 (by decide)]
  have s5 := addCopies_spec (w := w) (6 : Fin 26) 7 21 (by decide) (by decide) (by decide) 1 ρ4 pos (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 21 (by decide)])
  set ρ5 := setR ρ4 7 (ρ4 7 + 1 * ρ4 6)
  have s6 := addCopies_spec (w := w) (3 : Fin 26) 7 21 (by decide) (by decide) (by decide) 1 ρ5 pos (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 21 (by decide)])
  set ρ6 := setR ρ5 7 (ρ5 7 + 1 * ρ5 3)
  have h6_7 : ρ6 7 = ρ 4 + 5 + 2 * ρ 3 := by
    simp [ρ6, setR_same]; simp [ρ5, setR_same, setR_other, h4_6]; simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 7 (by decide)]; omega
  have s7 := addCopies_spec (w := w) (7 : Fin 26) 8 21 (by decide) (by decide) (by decide) 1 ρ6 pos (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 21 (by decide)])
  set ρ7 := setR ρ6 8 (ρ6 8 + 1 * ρ6 7)
  have s8 := addCopies_spec (w := w) (3 : Fin 26) 8 21 (by decide) (by decide) (by decide) 1 ρ7 pos (by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 21 (by decide)])
  set ρ8 := setR ρ7 8 (ρ7 8 + 1 * ρ7 3)
  have h8_8 : ρ8 8 = ρ 4 + 5 + 3 * ρ 3 := by
    simp [ρ8, setR_same]; simp [ρ7, setR_same, setR_other, h6_7]; simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 8 (by decide)]; omega
  have s9 := addCopies_spec (w := w) (8 : Fin 26) 9 21 (by decide) (by decide) (by decide) 1 ρ8 pos (by simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 21 (by decide)])
  set ρ9 := setR ρ8 9 (ρ8 9 + 1 * ρ8 8)
  have s10 := addCopies_spec (w := w) (3 : Fin 26) 9 21 (by decide) (by decide) (by decide) 1 ρ9 pos (by simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 21 (by decide)])
  set ρ10 := setR ρ9 9 (ρ9 9 + 1 * ρ9 3)
  have h10_9 : ρ10 9 = ρ 4 + 5 + 4 * ρ 3 := by
    simp [ρ10, setR_same]; simp [ρ9, setR_same, setR_other, h8_8]; simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 9 (by decide)]; omega
  have s11 := addCopies_spec (w := w) (3 : Fin 26) 10 21 (by decide) (by decide) (by decide) 1 ρ10 pos (by simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 21 (by decide)])
  set ρ11 := setR ρ10 10 (ρ10 10 + 1 * ρ10 3)
  have s12 := runs_dec (w := w) (10 : Fin 26) ρ11 pos
  set ρ12 := setR ρ11 10 (ρ11 10 - 1)
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6
    (runs_seq s7 (runs_seq s8 (runs_seq s9 (runs_seq s10 (runs_seq s11 s12))))))))))
  simp only [List.nil_append] at hseq
  have heq : ρ12 = kdFrameRegs ρ := by
    funext i; unfold kdFrameRegs kdOffKc kdOffKs kdOffAux kdOffCst kdOffWork
    rcases i with ⟨v, hv⟩
    have : v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8 ∨ v = 9 ∨ v = 10 ∨ (v ≠ 5 ∧ v ≠ 6 ∧ v ≠ 7 ∧ v ≠ 8 ∧ v ≠ 9 ∧ v ≠ 10) := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | hne
    · change ρ12 5 = _; simp [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, setR_other, setR_same, h2_5]
    · change ρ12 6 = _; simp [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, setR_other, setR_same, h4_6]; omega
    · change ρ12 7 = _; simp [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, setR_other, setR_same, h6_7]; omega
    · change ρ12 8 = _; simp [ρ12, ρ11, ρ10, ρ9, setR_other, setR_same, h8_8]; omega
    · change ρ12 9 = _; simp [ρ12, ρ11, setR_other, setR_same, h10_9]; omega
    · change ρ12 10 = _
      simp [ρ12, ρ11, setR_same]; simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 10 (by decide)]
    · have h5 : (⟨v, hv⟩ : Fin 26) ≠ 5 := Fin.ne_of_val_ne hne.1
      have h6 : (⟨v, hv⟩ : Fin 26) ≠ 6 := Fin.ne_of_val_ne hne.2.1
      have h7 : (⟨v, hv⟩ : Fin 26) ≠ 7 := Fin.ne_of_val_ne hne.2.2.1
      have h8 : (⟨v, hv⟩ : Fin 26) ≠ 8 := Fin.ne_of_val_ne hne.2.2.2.1
      have h9 : (⟨v, hv⟩ : Fin 26) ≠ 9 := Fin.ne_of_val_ne hne.2.2.2.2.1
      have h10 : (⟨v, hv⟩ : Fin 26) ≠ 10 := Fin.ne_of_val_ne hne.2.2.2.2.2
      simp [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1,
        setR_other _ _ h5, setR_other _ _ h6, setR_other _ _ h7,
        setR_other _ _ h8, setR_other _ _ h9, setR_other _ _ h10]
  rw [heq] at hseq
  have hr3 : ρ3 3 = ρ 3 := by simp [ρ3, ρ2, ρ1, setR_other]
  have hr5 : ρ5 3 = ρ 3 := by simp [ρ5, ρ4, setR_other, hr3]
  have hr7 : ρ7 3 = ρ 3 := by simp [ρ7, ρ6, setR_other, hr5]
  have hr9 : ρ9 3 = ρ 3 := by simp [ρ9, ρ8, setR_other, hr7]
  have hr10 : ρ10 3 = ρ 3 := by simp [ρ10, setR_other, hr9]
  rw [h2_5, h4_6, h6_7, h8_8, hr3, hr5, hr7, hr9, hr10] at hseq
  exact runs_mono (by omega) hseq

private theorem zeroKdFrame25_spec {m : Nat} {w : List OutSym}
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 5 ρ)
    (hpm : ρ 4 + kitaevDecodeSize (ρ 3) ≤ m) :
    Runs w zeroKdFrame25 (kdFrameRegs ρ) pos ρ pos (40 * m + 20) [] := by
  have hkd : kitaevDecodeSize (ρ 3) = 7 * ρ 3 + 6 := rfl
  set σ0 := kdFrameRegs ρ
  have s1 := zeroReg_spec (w := w) (5 : Fin 26) (ρ 4 + kdOffKc) σ0 pos (by simp [σ0, kdFrameRegs, setR_other, setR_same])
  set σ1 := setR σ0 5 0
  have s2 := zeroReg_spec (w := w) (6 : Fin 26) (ρ 4 + kdOffKs (ρ 3)) σ1 pos (by simp [σ1, σ0, kdFrameRegs, setR_other, setR_same])
  set σ2 := setR σ1 6 0
  have s3 := zeroReg_spec (w := w) (7 : Fin 26) (ρ 4 + kdOffAux (ρ 3)) σ2 pos (by simp [σ2, σ1, σ0, kdFrameRegs, setR_other, setR_same])
  set σ3 := setR σ2 7 0
  have s4 := zeroReg_spec (w := w) (8 : Fin 26) (ρ 4 + kdOffCst (ρ 3)) σ3 pos (by simp [σ3, σ2, σ1, σ0, kdFrameRegs, setR_other, setR_same])
  set σ4 := setR σ3 8 0
  have s5 := zeroReg_spec (w := w) (9 : Fin 26) (ρ 4 + kdOffWork (ρ 3)) σ4 pos (by simp [σ4, σ3, σ2, σ1, σ0, kdFrameRegs, setR_other, setR_same])
  set σ5 := setR σ4 9 0
  have s6 := zeroReg_spec (w := w) (10 : Fin 26) (ρ 3 - 1) σ5 pos (by simp [σ5, σ4, σ3, σ2, σ1, σ0, kdFrameRegs, setR_other, setR_same])
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 s6))))
  simp only [List.nil_append] at hseq
  have heq : setR σ5 10 0 = ρ := by
    funext i; rcases i with ⟨v, hv⟩
    have : v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8 ∨ v = 9 ∨ v = 10 ∨ (v ≠ 5 ∧ v ≠ 6 ∧ v ≠ 7 ∧ v ≠ 8 ∧ v ≠ 9 ∧ v ≠ 10) := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | hne
    · simp [σ5, σ4, σ3, σ2, σ1, setR_other, setR_same, hz 5 (by decide)]
    · simp [σ5, σ4, σ3, σ2, setR_other, setR_same, hz 6 (by decide)]
    · simp [σ5, σ4, σ3, setR_other, setR_same, hz 7 (by decide)]
    · simp [σ5, σ4, setR_other, setR_same, hz 8 (by decide)]
    · simp [σ5, setR_other, setR_same, hz 9 (by decide)]
    · simp [setR_same, hz 10 (by decide)]
    · have h5 : (⟨v, hv⟩ : Fin 26) ≠ 5 := Fin.ne_of_val_ne hne.1
      have h6 : (⟨v, hv⟩ : Fin 26) ≠ 6 := Fin.ne_of_val_ne hne.2.1
      have h7 : (⟨v, hv⟩ : Fin 26) ≠ 7 := Fin.ne_of_val_ne hne.2.2.1
      have h8 : (⟨v, hv⟩ : Fin 26) ≠ 8 := Fin.ne_of_val_ne hne.2.2.2.1
      have h9 : (⟨v, hv⟩ : Fin 26) ≠ 9 := Fin.ne_of_val_ne hne.2.2.2.2.1
      have h10 : (⟨v, hv⟩ : Fin 26) ≠ 10 := Fin.ne_of_val_ne hne.2.2.2.2.2
      simp [σ5, σ4, σ3, σ2, σ1, σ0, kdFrameRegs,
        setR_other _ _ h5, setR_other _ _ h6, setR_other _ _ h7,
        setR_other _ _ h8, setR_other _ _ h9, setR_other _ _ h10]
  rw [heq] at hseq
  unfold kdOffKc kdOffKs kdOffAux kdOffCst kdOffWork at hseq
  exact runs_mono (by omega) hseq

private def emitLoadS1 (rev : Bool) : Stmt 25 :=
  .seq (addCopies 2 11 21 1)
  (.seq (.inc 11)
  (.seq (if rev then emitLoadConstRevAt 11 8 3 else emitLoadConstAt 11 8 3)
        (zeroReg 11)))

private def emitCopyAux1 (rSrc : Fin 26) (rev : Bool) : Stmt 25 :=
  .seq (addCopies 7 11 21 1)
  (.seq (.inc 11)
  (.seq (if rev then emitCopyRevAt rSrc 11 10 else emitCopyAt rSrc 11 10)
        (zeroReg 11)))

private def emitAddCleanKd (rev : Bool) : Stmt 25 :=
  .seq (addCopies 9 11 21 1)
  (.seq (addCopies 3 11 21 1)
  (.seq (if rev then emitAddCleanRevAt 5 6 9 11 7 10 else emitAddCleanAt 5 6 9 11 7 10)
        (zeroReg 11)))

private theorem emitLoadS1_spec {m : Nat} {w : List OutSym} (rev : Bool)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 11 ρ)
    (h8m : ρ 8 + ρ 3 ≤ m) (hS1m : ρ 2 + 1 ≤ m) :
    Runs w (emitLoadS1 rev) ρ pos ρ pos
      (ρ 3 * (ρ 3 * (20 * (ρ 2 + 1) + 25) + 40 * (ρ 2 + 1) + 200 * m + 180) + 160 * m + 120)
      (encodeQuantumGates (compile m
        (if rev then (loadConstG (ρ 2 + 1) (ρ 8) (ρ 3)).reverse
         else loadConstG (ρ 2 + 1) (ρ 8) (ρ 3)))) := by
  have s1 := addCopies_spec (w := w) (2 : Fin 26) 11 21 (by decide) (by decide) (by decide) 1 ρ pos (hz 21 (by decide))
  set ρ1 := setR ρ 11 (ρ 11 + 1 * ρ 2)
  have s2 := runs_inc (w := w) (11 : Fin 26) ρ1 pos
  set ρ2 := setR ρ1 11 (ρ1 11 + 1)
  have h2_11 : ρ2 11 = ρ 2 + 1 := by simp [ρ2, ρ1, setR_same, hz 11 (by decide)]
  have h2_8 : ρ2 8 = ρ 8 := by simp [ρ2, ρ1, setR_other]
  have h2_3 : ρ2 3 = ρ 3 := by simp [ρ2, ρ1, setR_other]
  have h2z : ZeroFrom 14 ρ2 := fun i hi => by
    simp only [ρ2, ρ1]
    rw [setR_11 _ _ _ (by omega), setR_11 _ _ _ (by omega)]
    exact hz i (by omega)
  have s3 : Runs w (if rev then emitLoadConstRevAt 11 8 3 else emitLoadConstAt 11 8 3) ρ2 pos ρ2 pos
      (ρ 3 * (ρ 3 * (20 * (ρ 2 + 1) + 25) + 40 * (ρ 2 + 1) + 200 * m + 180) + 120 * m + 80)
      (encodeQuantumGates (compile m
        (if rev then (loadConstG (ρ 2 + 1) (ρ 8) (ρ 3)).reverse
         else loadConstG (ρ 2 + 1) (ρ 8) (ρ 3)))) := by
    cases rev
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h := emitLoadConstAt_spec (m := m) (w := w) 11 8 3 (by decide) (by decide) (by decide)
        ρ2 pos h2z (by rw [h2_8, h2_3]; exact h8m) (by rw [h2_11]; exact hS1m)
      rw [h2_11, h2_8, h2_3] at h
      have hle : ρ 3 * (20 * (ρ 2 + 1) + 130 * m + 80) ≤
          ρ 3 * (ρ 3 * (20 * (ρ 2 + 1) + 25) + 40 * (ρ 2 + 1) + 200 * m + 180) :=
        Nat.mul_le_mul_left _ (by omega)
      exact runs_mono (by omega) h
    · simp only [↓reduceIte]
      have h := emitLoadConstRevAt_spec (m := m) (w := w) 11 8 3 (by decide) (by decide) (by decide)
        ρ2 pos h2z (by rw [h2_8, h2_3]; exact h8m) (by rw [h2_11]; exact hS1m)
      rw [h2_11, h2_8, h2_3] at h
      exact runs_mono (by omega) h
  have s4 := zeroReg_spec (w := w) (11 : Fin 26) (ρ 2 + 1) ρ2 pos h2_11
  have hreg : setR ρ2 11 0 = ρ := by
    funext i; by_cases hi : i = 11
    · subst hi; simp [setR_same, hz 11 (by decide)]
    · simp [ρ2, ρ1, setR_other _ _ hi]
  rw [hreg] at s4
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 s4))
  simp only [List.nil_append, List.append_nil] at hseq
  exact runs_mono (by omega) hseq

private theorem emitCopyAux1_spec {m : Nat} {w : List OutSym} (rSrc : Fin 26) (hSr : rSrc.val < 11) (rev : Bool)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 11 ρ)
    (hsm : ρ rSrc + ρ 10 ≤ m) (ham : ρ 7 + 1 + ρ 10 ≤ m) (hne : ρ rSrc ≠ ρ 7 + 1) :
    Runs w (emitCopyAux1 rSrc rev) ρ pos ρ pos (ρ 10 * (192 * m + 40) + 170 * m + 120)
      (encodeQuantumGates (compile m
        (if rev then (copyG (ρ rSrc) (ρ 7 + 1) (ρ 10)).reverse
         else copyG (ρ rSrc) (ρ 7 + 1) (ρ 10)))) := by
  have s1 := addCopies_spec (w := w) (7 : Fin 26) 11 21 (by decide) (by decide) (by decide) 1 ρ pos (hz 21 (by decide))
  set ρ1 := setR ρ 11 (ρ 11 + 1 * ρ 7)
  have s2 := runs_inc (w := w) (11 : Fin 26) ρ1 pos
  set ρ2 := setR ρ1 11 (ρ1 11 + 1)
  have h2_11 : ρ2 11 = ρ 7 + 1 := by simp [ρ2, ρ1, setR_same, hz 11 (by decide)]
  have h2S : ρ2 rSrc = ρ rSrc := by
    simp only [ρ2, ρ1]; rw [setR_11 _ _ _ (by omega), setR_11 _ _ _ (by omega)]
  have h2_10 : ρ2 10 = ρ 10 := by simp [ρ2, ρ1, setR_other]
  have h2z : ZeroFrom 14 ρ2 := fun i hi => by
    simp only [ρ2, ρ1]
    rw [setR_11 _ _ _ (by omega), setR_11 _ _ _ (by omega)]
    exact hz i (by omega)
  have s3 : Runs w (if rev then emitCopyRevAt rSrc 11 10 else emitCopyAt rSrc 11 10) ρ2 pos ρ2 pos
      (ρ 10 * (192 * m + 40) + 128 * m + 80)
      (encodeQuantumGates (compile m
        (if rev then (copyG (ρ rSrc) (ρ 7 + 1) (ρ 10)).reverse
         else copyG (ρ rSrc) (ρ 7 + 1) (ρ 10)))) := by
    cases rev
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h := emitCopyAt_spec (m := m) (w := w) rSrc 11 10 (by omega) (by decide) (by decide)
        ρ2 pos h2z (by rw [h2S, h2_10]; exact hsm) (by rw [h2_11, h2_10]; exact ham) (by rw [h2S, h2_11]; exact hne)
      rw [h2S, h2_11, h2_10] at h
      have hle : ρ 10 * (192 * m + 27) ≤ ρ 10 * (192 * m + 40) := Nat.mul_le_mul_left _ (by omega)
      exact runs_mono (by omega) h
    · simp only [↓reduceIte]
      have h := emitCopyRevAt_spec (m := m) (w := w) rSrc 11 10 (by omega) (by decide) (by decide)
        ρ2 pos h2z (by rw [h2S, h2_10]; exact hsm) (by rw [h2_11, h2_10]; exact ham) (by rw [h2S, h2_11]; exact hne)
      rw [h2S, h2_11, h2_10] at h
      exact h
  have s4 := zeroReg_spec (w := w) (11 : Fin 26) (ρ 7 + 1) ρ2 pos h2_11
  have hreg : setR ρ2 11 0 = ρ := by
    funext i; by_cases hi : i = 11
    · subst hi; simp [setR_same, hz 11 (by decide)]
    · simp [ρ2, ρ1, setR_other _ _ hi]
  rw [hreg] at s4
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 s4))
  simp only [List.nil_append, List.append_nil] at hseq
  exact runs_mono (by omega) hseq

private theorem emitAddCleanKd_spec {m : Nat} {w : List OutSym} (rev : Bool)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 11 ρ)
    (h5m : ρ 5 + ρ 10 ≤ m) (h6m : ρ 6 + ρ 10 ≤ m) (h9m : ρ 9 + 1 + ρ 10 ≤ m)
    (hsm : ρ 9 + ρ 3 + ρ 10 ≤ m) (h7m : ρ 7 + 1 + ρ 10 ≤ m)
    (h5s : ρ 5 ≠ ρ 9 + ρ 3) (h6s : ρ 6 ≠ ρ 9 + ρ 3) (h9s : ρ 9 ≠ ρ 9 + ρ 3)
    (h59 : ρ 5 ≠ ρ 9 + 1) (h69 : ρ 6 ≠ ρ 9 + 1) (hs7 : ρ 9 + ρ 3 ≠ ρ 7)
    (h97 : ρ 9 + ρ 10 ≠ ρ 7 + ρ 10) :
    Runs w (emitAddCleanKd rev) ρ pos ρ pos (ρ 10 * (3936 * m + 700) + 1060 * m + 960)
      (encodeQuantumGates (compile m
        (if rev then (addCleanG (ρ 5) (ρ 6) (ρ 9) (ρ 9 + ρ 3) (ρ 7) (ρ 10)).reverse
         else addCleanG (ρ 5) (ρ 6) (ρ 9) (ρ 9 + ρ 3) (ρ 7) (ρ 10)))) := by
  have s1 := addCopies_spec (w := w) (9 : Fin 26) 11 21 (by decide) (by decide) (by decide) 1 ρ pos (hz 21 (by decide))
  set ρ1 := setR ρ 11 (ρ 11 + 1 * ρ 9)
  have s2 := addCopies_spec (w := w) (3 : Fin 26) 11 21 (by decide) (by decide) (by decide) 1 ρ1 pos (by simp [ρ1, setR_other, hz 21 (by decide)])
  set ρ2 := setR ρ1 11 (ρ1 11 + 1 * ρ1 3)
  have h2_11 : ρ2 11 = ρ 9 + ρ 3 := by simp [ρ2, ρ1, setR_same, setR_other, hz 11 (by decide)]
  have h2_5 : ρ2 5 = ρ 5 := by simp [ρ2, ρ1, setR_other]
  have h2_6 : ρ2 6 = ρ 6 := by simp [ρ2, ρ1, setR_other]
  have h2_7 : ρ2 7 = ρ 7 := by simp [ρ2, ρ1, setR_other]
  have h2_9 : ρ2 9 = ρ 9 := by simp [ρ2, ρ1, setR_other]
  have h2_10 : ρ2 10 = ρ 10 := by simp [ρ2, ρ1, setR_other]
  have h2z : ZeroFrom 14 ρ2 := fun i hi => by
    simp only [ρ2, ρ1]
    rw [setR_11 _ _ _ (by omega), setR_11 _ _ _ (by omega)]
    exact hz i (by omega)
  have s3 : Runs w (if rev then emitAddCleanRevAt 5 6 9 11 7 10 else emitAddCleanAt 5 6 9 11 7 10)
      ρ2 pos ρ2 pos (ρ 10 * (3936 * m + 700) + 1000 * m + 900)
      (encodeQuantumGates (compile m
        (if rev then (addCleanG (ρ 5) (ρ 6) (ρ 9) (ρ 9 + ρ 3) (ρ 7) (ρ 10)).reverse
         else addCleanG (ρ 5) (ρ 6) (ρ 9) (ρ 9 + ρ 3) (ρ 7) (ρ 10)))) := by
    cases rev
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h := emitAddCleanAt_spec (m := m) (w := w) 5 6 9 11 7 10
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ρ2 pos h2z
        (by rw [h2_5, h2_10]; exact h5m) (by rw [h2_6, h2_10]; exact h6m)
        (by rw [h2_9, h2_10]; exact h9m) (by rw [h2_11, h2_10]; exact hsm)
        (by rw [h2_7, h2_10]; exact h7m) (by rw [h2_5, h2_11]; exact h5s)
        (by rw [h2_6, h2_11]; exact h6s) (by rw [h2_9, h2_11]; exact h9s)
        (by rw [h2_5, h2_9]; exact h59) (by rw [h2_6, h2_9]; exact h69)
        (by rw [h2_11, h2_7]; exact hs7) (by rw [h2_9, h2_7, h2_10]; exact h97)
      rw [h2_5, h2_6, h2_7, h2_9, h2_10, h2_11] at h; exact h
    · simp only [↓reduceIte]
      have h := emitAddCleanRevAt_spec (m := m) (w := w) 5 6 9 11 7 10
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ρ2 pos h2z
        (by rw [h2_5, h2_10]; exact h5m) (by rw [h2_6, h2_10]; exact h6m)
        (by rw [h2_9, h2_10]; exact h9m) (by rw [h2_11, h2_10]; exact hsm)
        (by rw [h2_7, h2_10]; exact h7m) (by rw [h2_5, h2_11]; exact h5s)
        (by rw [h2_6, h2_11]; exact h6s) (by rw [h2_9, h2_11]; exact h9s)
        (by rw [h2_5, h2_9]; exact h59) (by rw [h2_6, h2_9]; exact h69)
        (by rw [h2_11, h2_7]; exact hs7) (by rw [h2_9, h2_7, h2_10]; exact h97)
      rw [h2_5, h2_6, h2_7, h2_9, h2_10, h2_11] at h; exact h
  have s4 := zeroReg_spec (w := w) (11 : Fin 26) (ρ 9 + ρ 3) ρ2 pos h2_11
  have hreg : setR ρ2 11 0 = ρ := by
    funext i; by_cases hi : i = 11
    · subst hi; simp [setR_same, hz 11 (by decide)]
    · simp [ρ2, ρ1, setR_other _ _ hi]
  rw [hreg] at s4
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 s4))
  simp only [List.nil_append, List.append_nil] at hseq
  have h1_3 : ρ1 3 = ρ 3 := by simp [ρ1, setR_other]
  rw [h1_3] at hseq
  exact runs_mono (by omega) hseq

/-- Body of `levelFlagsFwdG` on `Stmt 25` (after `loadKdFrame25`). -/
private def emitLevelFlagsBody25 : Stmt 25 :=
  .seq (emitTallyFalseAt 0 5 2 3 9)
  (.seq (emitTallyFalseAt 1 6 2 3 9)
  (.seq (emitLoadS1 false)
  (.seq (emitCopyAux1 5 false)
  (.seq (emitGeqFlagAt 7 8 4 3 9 0)
  (.seq (emitCopyAux1 5 false)
  (.seq (emitAddCleanKd false)
  (.seq (emitGeqFlagAt 7 8 4 3 9 1)
  (.seq (emitAddCleanKd true)
  (.seq (emitCopyAux1 6 false)
  (.seq (emitGeqFlagAt 7 8 4 3 9 2)
  (.seq (emitCopyAux1 6 false)
  (.seq (emitLoadS1 false)
  (.seq (emitXOff 4 3)
  (.seq (emitGeqFlagAt 5 6 4 3 9 3)
  (.seq (emitLoadConstAt 2 8 3)
  (.seq (emitCopyAux1 5 false)
  (.seq (emitXOff 4 4)
  (.seq (emitGeqFlagAt 7 8 4 3 9 4)
  (.seq (emitCopyAux1 5 false)
        (emitLoadConstAt 2 8 3))))))))))))))))))))

/-- Reverse body of `levelFlagsFwdG` split into two halves (for fast default-heartbeat checking). -/
private def emitLevelFlagsRevA1 : Stmt 25 :=
  .seq (emitLoadConstRevAt 2 8 3)
  (.seq (emitCopyAux1 5 true)
  (.seq (emitGeqFlagAt 7 8 4 3 9 4)
  (.seq (emitXOff 4 4)
        (emitCopyAux1 5 true))))

private def emitLevelFlagsRevA2 : Stmt 25 :=
  .seq (emitLoadConstRevAt 2 8 3)
  (.seq (emitGeqFlagAt 5 6 4 3 9 3)
  (.seq (emitXOff 4 3)
  (.seq (emitLoadS1 true)
  (.seq (emitCopyAux1 6 true)
        (emitGeqFlagAt 7 8 4 3 9 2)))))

private def emitLevelFlagsRevA25 : Stmt 25 :=
  .seq emitLevelFlagsRevA1 emitLevelFlagsRevA2

private def emitLevelFlagsRevB25 : Stmt 25 :=
  .seq (emitCopyAux1 6 true)
  (.seq (emitAddCleanKd false)
  (.seq (emitGeqFlagAt 7 8 4 3 9 1)
  (.seq (emitAddCleanKd true)
  (.seq (emitCopyAux1 5 true)
  (.seq (emitGeqFlagAt 7 8 4 3 9 0)
  (.seq (emitCopyAux1 5 true)
  (.seq (emitLoadS1 true)
  (.seq (emitTallyFalseRevAt 1 6 2 3 9)
        (emitTallyFalseRevAt 0 5 2 3 9)))))))))

def emitLevelFlagsFwd25 : Stmt 25 :=
  .seq loadKdFrame25 (.seq emitLevelFlagsBody25 zeroKdFrame25)

def emitLevelFlagsRev25 : Stmt 25 :=
  .seq loadKdFrame25 (.seq (.seq emitLevelFlagsRevA25 emitLevelFlagsRevB25) zeroKdFrame25)

/-- Uniform cost bound for one level-flags forward or reverse pass. -/
def levelFlagsCost (S cw m : Nat) : Nat :=
  2 * S * (cw * (970 * m + 320) + 980 * m + 560) +
  4 * (cw * (cw * (20 * (S + 1) + 25) + 40 * (S + 1) + 200 * m + 180)) +
  cw * (32000 * m + 6000) + 14000 * m + 12000

theorem emitLevelFlagsFwd25_spec {m : Nat} {w : List OutSym}
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 5 ρ)
    (hcw : 2 ≤ ρ 3) (hS1m : ρ 2 + 1 ≤ m)
    (hcos : ρ 0 + ρ 2 ≤ m) (hsin : ρ 1 + ρ 2 ≤ m)
    (hpm : ρ 4 + kitaevDecodeSize (ρ 3) ≤ m)
    (hcp : ρ 0 + ρ 2 ≤ ρ 4 ∨ ρ 4 + kitaevDecodeSize (ρ 3) ≤ ρ 0)
    (hsp : ρ 1 + ρ 2 ≤ ρ 4 ∨ ρ 4 + kitaevDecodeSize (ρ 3) ≤ ρ 1) :
    Runs w emitLevelFlagsFwd25 ρ pos ρ pos (levelFlagsCost (ρ 2) (ρ 3) m)
      (encodeQuantumGates (compile m (levelFlagsFwdG (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4)))) := by
  have hkd : kitaevDecodeSize (ρ 3) = 7 * ρ 3 + 6 := rfl
  have hgs : geqSize (ρ 3) = 3 * ρ 3 + 1 := rfl
  have hpre := loadKdFrame25_spec (m := m) (w := w) ρ pos hz hpm
  set σ := kdFrameRegs ρ
  have h0 : σ 0 = ρ 0 := by simp [σ, kdFrameRegs, setR_other]
  have h1 : σ 1 = ρ 1 := by simp [σ, kdFrameRegs, setR_other]
  have h2 : σ 2 = ρ 2 := by simp [σ, kdFrameRegs, setR_other]
  have h3 : σ 3 = ρ 3 := by simp [σ, kdFrameRegs, setR_other]
  have h4 : σ 4 = ρ 4 := by simp [σ, kdFrameRegs, setR_other]
  have h5 : σ 5 = ρ 4 + kdOffKc := by simp [σ, kdFrameRegs, setR_other, setR_same]
  have h6 : σ 6 = ρ 4 + kdOffKs (ρ 3) := by simp [σ, kdFrameRegs, setR_other, setR_same]
  have h7 : σ 7 = ρ 4 + kdOffAux (ρ 3) := by simp [σ, kdFrameRegs, setR_other, setR_same]
  have h8 : σ 8 = ρ 4 + kdOffCst (ρ 3) := by simp [σ, kdFrameRegs, setR_other, setR_same]
  have h9 : σ 9 = ρ 4 + kdOffWork (ρ 3) := by simp [σ, kdFrameRegs, setR_other, setR_same]
  have h10 : σ 10 = ρ 3 - 1 := by simp [σ, kdFrameRegs, setR_same]
  have hz11 : ZeroFrom 11 σ := fun i hi => by
    dsimp only [σ]; rw [kdFrameRegs_ge11 ρ i hi]; exact hz i (by omega)
  have hz12 : ZeroFrom 12 σ := fun i hi => hz11 i (by omega)
  have hz14 : ZeroFrom 14 σ := fun i hi => hz11 i (by omega)
  unfold kdOffKc at h5; unfold kdOffKs at h6; unfold kdOffAux at h7; unfold kdOffCst at h8; unfold kdOffWork at h9
  have hgs' : geqSize (σ 3) = 3 * σ 3 + 1 := by rw [h3]; exact hgs
  have s1 := emitTallyFalseAt_spec (m := m) (w := w) 0 5 2 3 9 (by decide) (by decide) (by decide) (by decide) (by decide) σ pos hz12 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have s2 := emitTallyFalseAt_spec (m := m) (w := w) 1 6 2 3 9 (by decide) (by decide) (by decide) (by decide) (by decide) σ pos hz12 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have s3 := emitLoadS1_spec (m := m) (w := w) false σ pos hz11 (by omega) (by omega)
  have s4 := emitCopyAux1_spec (m := m) (w := w) 5 (by decide) false σ pos hz11 (by omega) (by omega) (by omega)
  have s5 := emitGeqFlagAt_spec (m := m) (w := w) 7 8 4 3 9 (by decide) (by decide) (by decide) (by decide) (by decide) 0 σ pos hz14 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have s6 := emitCopyAux1_spec (m := m) (w := w) 5 (by decide) false σ pos hz11 (by omega) (by omega) (by omega)
  have s7 := emitAddCleanKd_spec (m := m) (w := w) false σ pos hz11 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have s8 := emitGeqFlagAt_spec (m := m) (w := w) 7 8 4 3 9 (by decide) (by decide) (by decide) (by decide) (by decide) 1 σ pos hz14 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have s9 := emitAddCleanKd_spec (m := m) (w := w) true σ pos hz11 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have s10 := emitCopyAux1_spec (m := m) (w := w) 6 (by decide) false σ pos hz11 (by omega) (by omega) (by omega)
  have s11 := emitGeqFlagAt_spec (m := m) (w := w) 7 8 4 3 9 (by decide) (by decide) (by decide) (by decide) (by decide) 2 σ pos hz14 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have s12 := emitCopyAux1_spec (m := m) (w := w) 6 (by decide) false σ pos hz11 (by omega) (by omega) (by omega)
  have s13 := emitLoadS1_spec (m := m) (w := w) false σ pos hz11 (by omega) (by omega)
  have s14 := emitXOff_spec (m := m) (w := w) 4 (by decide) 3 σ pos hz14 (by omega)
  have s15 := emitGeqFlagAt_spec (m := m) (w := w) 5 6 4 3 9 (by decide) (by decide) (by decide) (by decide) (by decide) 3 σ pos hz14 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have s16 := emitLoadConstAt_spec (m := m) (w := w) 2 8 3 (by decide) (by decide) (by decide) σ pos hz14 (by omega) (by omega)
  have s17 := emitCopyAux1_spec (m := m) (w := w) 5 (by decide) false σ pos hz11 (by omega) (by omega) (by omega)
  have s18 := emitXOff_spec (m := m) (w := w) 4 (by decide) 4 σ pos hz14 (by omega)
  have s19 := emitGeqFlagAt_spec (m := m) (w := w) 7 8 4 3 9 (by decide) (by decide) (by decide) (by decide) (by decide) 4 σ pos hz14 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have s20 := emitCopyAux1_spec (m := m) (w := w) 5 (by decide) false σ pos hz11 (by omega) (by omega) (by omega)
  have s21 := emitLoadConstAt_spec (m := m) (w := w) 2 8 3 (by decide) (by decide) (by decide) σ pos hz14 (by omega) (by omega)
  have hbody := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6
    (runs_seq s7 (runs_seq s8 (runs_seq s9 (runs_seq s10 (runs_seq s11 (runs_seq s12
    (runs_seq s13 (runs_seq s14 (runs_seq s15 (runs_seq s16 (runs_seq s17 (runs_seq s18
    (runs_seq s19 (runs_seq s20 s21)))))))))))))))))))
  have hpost := zeroKdFrame25_spec (m := m) (w := w) ρ pos hz hpm
  have hfull := runs_seq hpre (runs_seq hbody hpost)
  simp only [List.nil_append, List.append_nil, Bool.false_eq_true, ↓reduceIte, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10] at hfull
  unfold levelFlagsFwdG kdOffF0 kdOffF1 kdOffF2 kdOffF3 kdOffF4 kdOffKc kdOffKs kdOffAux kdOffCst kdOffWork
  repeat rw [enc_app]
  simp only [List.append_assoc] at hfull ⊢
  refine runs_mono ?_ hfull
  unfold levelFlagsCost
  have hlc : ρ 3 * (20 * ρ 2 + 130 * m + 80) ≤
      ρ 3 * (ρ 3 * (20 * (ρ 2 + 1) + 25) + 40 * (ρ 2 + 1) + 200 * m + 180) :=
    Nat.mul_le_mul_left _ (by omega)
  have hcw1 : (ρ 3 - 1) * (192 * m + 40) ≤ ρ 3 * (192 * m + 40) := Nat.mul_le_mul_right _ (by omega)
  have hcw2 : (ρ 3 - 1) * (3936 * m + 700) ≤ ρ 3 * (3936 * m + 700) := Nat.mul_le_mul_right _ (by omega)
  have hcw_sum : 6 * (ρ 3 * (192 * m + 40)) + 2 * (ρ 3 * (3936 * m + 700)) + 5 * (ρ 3 * (4224 * m + 760)) ≤
      ρ 3 * (32000 * m + 6000) := by
    have hmul : ∀ a b : Nat, a * (ρ 3 * b) = ρ 3 * (a * b) := fun a b => by rw [Nat.mul_left_comm]
    rw [hmul, hmul, hmul, ← Nat.mul_add, ← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  have h2S : ρ 2 * (ρ 3 * (970 * m + 320) + 980 * m + 560) + ρ 2 * (ρ 3 * (970 * m + 320) + 980 * m + 560) =
      2 * ρ 2 * (ρ 3 * (970 * m + 320) + 980 * m + 560) := by rw [Nat.two_mul, Nat.add_mul]
  omega

private theorem levelFlagsFwdG_reverse (osCos osSin S cw p : Nat) :
    (levelFlagsFwdG osCos osSin S cw p).reverse =
      ((loadConstG S (p + (5 + 3 * cw)) cw).reverse ++
       ((copyG (p + 5) (p + (5 + 2 * cw) + 1) (cw - 1)).reverse ++
       (geqFlagG (p + (5 + 2 * cw)) (p + (5 + 3 * cw)) (p + 4) cw (p + (5 + 4 * cw)) ++
       ([AG.x (p + 4)] ++
       ((copyG (p + 5) (p + (5 + 2 * cw) + 1) (cw - 1)).reverse ++
       ((loadConstG S (p + (5 + 3 * cw)) cw).reverse ++
       (geqFlagG (p + 5) (p + (5 + cw)) (p + 3) cw (p + (5 + 4 * cw)) ++
       ([AG.x (p + 3)] ++
       ((loadConstG (S + 1) (p + (5 + 3 * cw)) cw).reverse ++
       ((copyG (p + (5 + cw)) (p + (5 + 2 * cw) + 1) (cw - 1)).reverse ++
        geqFlagG (p + (5 + 2 * cw)) (p + (5 + 3 * cw)) (p + 2) cw (p + (5 + 4 * cw)))))))))))) ++
      ((copyG (p + (5 + cw)) (p + (5 + 2 * cw) + 1) (cw - 1)).reverse ++
       (addCleanG (p + 5) (p + (5 + cw)) (p + (5 + 4 * cw)) (p + (5 + 4 * cw) + cw) (p + (5 + 2 * cw)) (cw - 1) ++
       (geqFlagG (p + (5 + 2 * cw)) (p + (5 + 3 * cw)) (p + 1) cw (p + (5 + 4 * cw)) ++
       ((addCleanG (p + 5) (p + (5 + cw)) (p + (5 + 4 * cw)) (p + (5 + 4 * cw) + cw) (p + (5 + 2 * cw)) (cw - 1)).reverse ++
       ((copyG (p + 5) (p + (5 + 2 * cw) + 1) (cw - 1)).reverse ++
       (geqFlagG (p + (5 + 2 * cw)) (p + (5 + 3 * cw)) (p + 0) cw (p + (5 + 4 * cw)) ++
       ((copyG (p + 5) (p + (5 + 2 * cw) + 1) (cw - 1)).reverse ++
       ((loadConstG (S + 1) (p + (5 + 3 * cw)) cw).reverse ++
       ((tallyFalseG osSin (p + (5 + cw)) S cw (p + (5 + 4 * cw))).reverse ++
        (tallyFalseG osCos (p + 5) S cw (p + (5 + 4 * cw))).reverse))))))))) := by
  unfold levelFlagsFwdG kdOffF0 kdOffF1 kdOffF2 kdOffF3 kdOffF4 kdOffKc kdOffKs kdOffAux kdOffCst kdOffWork
  simp only [List.reverse_append, List.reverse_reverse, List.reverse_singleton, geqFlagG_reverse,
    List.append_assoc]

private theorem emitLevelFlagsRevA1_spec {m : Nat} {w : List OutSym}
    (σ : Regs 25) (pos : Nat) (hz11 : ZeroFrom 11 σ)
    (hcw : 2 ≤ σ 3) (hS1m : σ 2 + 1 ≤ m)
    (hpm : σ 4 + kitaevDecodeSize (σ 3) ≤ m)
    (h5 : σ 5 = σ 4 + 5) (h7 : σ 7 = σ 4 + (5 + 2 * σ 3))
    (h8 : σ 8 = σ 4 + (5 + 3 * σ 3)) (h9 : σ 9 = σ 4 + (5 + 4 * σ 3))
    (h10 : σ 10 = σ 3 - 1) :
    Runs w emitLevelFlagsRevA1 σ pos σ pos
      (σ 3 * (σ 3 * (20 * (σ 2 + 1) + 25) + 40 * (σ 2 + 1) + 200 * m + 180) +
       2 * (σ 3 * (192 * m + 40)) + σ 3 * (4224 * m + 760) + 2500 * m + 2000)
      (encodeQuantumGates (compile m
        ((loadConstG (σ 2) (σ 4 + (5 + 3 * σ 3)) (σ 3)).reverse ++
         ((copyG (σ 4 + 5) (σ 4 + (5 + 2 * σ 3) + 1) (σ 3 - 1)).reverse ++
         (geqFlagG (σ 4 + (5 + 2 * σ 3)) (σ 4 + (5 + 3 * σ 3)) (σ 4 + 4) (σ 3) (σ 4 + (5 + 4 * σ 3)) ++
         ([AG.x (σ 4 + 4)] ++
          (copyG (σ 4 + 5) (σ 4 + (5 + 2 * σ 3) + 1) (σ 3 - 1)).reverse)))))) := by
  have hkd : kitaevDecodeSize (σ 3) = 7 * σ 3 + 6 := rfl
  have hgs : geqSize (σ 3) = 3 * σ 3 + 1 := rfl
  have hz14 : ZeroFrom 14 σ := fun i hi => hz11 i (by omega)
  have s21 := emitLoadConstRevAt_spec (m := m) (w := w) 2 8 3 (by decide) (by decide) (by decide) σ pos hz14 (by omega) (by omega)
  have s20 := emitCopyAux1_spec (m := m) (w := w) 5 (by decide) true σ pos hz11 (by omega) (by omega) (by omega)
  have s19 := emitGeqFlagAt_spec (m := m) (w := w) 7 8 4 3 9 (by decide) (by decide) (by decide) (by decide) (by decide) 4 σ pos hz14 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have s18 := emitXOff_spec (m := m) (w := w) 4 (by decide) 4 σ pos hz14 (by omega)
  have s17 := emitCopyAux1_spec (m := m) (w := w) 5 (by decide) true σ pos hz11 (by omega) (by omega) (by omega)
  have h := runs_seq s21 (runs_seq s20 (runs_seq s19 (runs_seq s18 s17)))
  simp only [↓reduceIte, h5, h7, h8, h9, h10] at h
  repeat rw [enc_app]
  refine runs_mono ?_ h
  have hlc : σ 3 * (σ 3 * (20 * σ 2 + 25) + 40 * σ 2 + 200 * m + 180) ≤
      σ 3 * (σ 3 * (20 * (σ 2 + 1) + 25) + 40 * (σ 2 + 1) + 200 * m + 180) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (by omega)) _) _)
  have hcw1 : (σ 3 - 1) * (192 * m + 40) ≤ σ 3 * (192 * m + 40) := Nat.mul_le_mul_right _ (by omega)
  omega

private theorem emitLevelFlagsRevA2_spec {m : Nat} {w : List OutSym}
    (σ : Regs 25) (pos : Nat) (hz11 : ZeroFrom 11 σ)
    (hcw : 2 ≤ σ 3) (hS1m : σ 2 + 1 ≤ m)
    (hpm : σ 4 + kitaevDecodeSize (σ 3) ≤ m)
    (h5 : σ 5 = σ 4 + 5) (h6 : σ 6 = σ 4 + (5 + σ 3))
    (h7 : σ 7 = σ 4 + (5 + 2 * σ 3)) (h8 : σ 8 = σ 4 + (5 + 3 * σ 3))
    (h9 : σ 9 = σ 4 + (5 + 4 * σ 3)) (h10 : σ 10 = σ 3 - 1) :
    Runs w emitLevelFlagsRevA2 σ pos σ pos
      (2 * (σ 3 * (σ 3 * (20 * (σ 2 + 1) + 25) + 40 * (σ 2 + 1) + 200 * m + 180)) +
       σ 3 * (192 * m + 40) + 2 * (σ 3 * (4224 * m + 760)) + 4000 * m + 3500)
      (encodeQuantumGates (compile m
        ((loadConstG (σ 2) (σ 4 + (5 + 3 * σ 3)) (σ 3)).reverse ++
         (geqFlagG (σ 4 + 5) (σ 4 + (5 + σ 3)) (σ 4 + 3) (σ 3) (σ 4 + (5 + 4 * σ 3)) ++
         ([AG.x (σ 4 + 3)] ++
         ((loadConstG (σ 2 + 1) (σ 4 + (5 + 3 * σ 3)) (σ 3)).reverse ++
         ((copyG (σ 4 + (5 + σ 3)) (σ 4 + (5 + 2 * σ 3) + 1) (σ 3 - 1)).reverse ++
          geqFlagG (σ 4 + (5 + 2 * σ 3)) (σ 4 + (5 + 3 * σ 3)) (σ 4 + 2) (σ 3) (σ 4 + (5 + 4 * σ 3))))))))) := by
  have hkd : kitaevDecodeSize (σ 3) = 7 * σ 3 + 6 := rfl
  have hgs : geqSize (σ 3) = 3 * σ 3 + 1 := rfl
  have hz14 : ZeroFrom 14 σ := fun i hi => hz11 i (by omega)
  have s16 := emitLoadConstRevAt_spec (m := m) (w := w) 2 8 3 (by decide) (by decide) (by decide) σ pos hz14 (by omega) (by omega)
  have s15 := emitGeqFlagAt_spec (m := m) (w := w) 5 6 4 3 9 (by decide) (by decide) (by decide) (by decide) (by decide) 3 σ pos hz14 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have s14 := emitXOff_spec (m := m) (w := w) 4 (by decide) 3 σ pos hz14 (by omega)
  have s13 := emitLoadS1_spec (m := m) (w := w) true σ pos hz11 (by omega) (by omega)
  have s12 := emitCopyAux1_spec (m := m) (w := w) 6 (by decide) true σ pos hz11 (by omega) (by omega) (by omega)
  have s11 := emitGeqFlagAt_spec (m := m) (w := w) 7 8 4 3 9 (by decide) (by decide) (by decide) (by decide) (by decide) 2 σ pos hz14 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have h := runs_seq s16 (runs_seq s15 (runs_seq s14 (runs_seq s13 (runs_seq s12 s11))))
  simp only [↓reduceIte, h5, h6, h7, h8, h9, h10] at h
  repeat rw [enc_app]
  refine runs_mono ?_ h
  have hlc : σ 3 * (σ 3 * (20 * σ 2 + 25) + 40 * σ 2 + 200 * m + 180) ≤
      σ 3 * (σ 3 * (20 * (σ 2 + 1) + 25) + 40 * (σ 2 + 1) + 200 * m + 180) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (by omega)) _) _)
  have hcw1 : (σ 3 - 1) * (192 * m + 40) ≤ σ 3 * (192 * m + 40) := Nat.mul_le_mul_right _ (by omega)
  omega

private theorem emitLevelFlagsRevA25_spec {m : Nat} {w : List OutSym}
    (σ : Regs 25) (pos : Nat) (hz11 : ZeroFrom 11 σ)
    (hcw : 2 ≤ σ 3) (hS1m : σ 2 + 1 ≤ m)
    (hpm : σ 4 + kitaevDecodeSize (σ 3) ≤ m)
    (h5 : σ 5 = σ 4 + 5) (h6 : σ 6 = σ 4 + (5 + σ 3))
    (h7 : σ 7 = σ 4 + (5 + 2 * σ 3)) (h8 : σ 8 = σ 4 + (5 + 3 * σ 3))
    (h9 : σ 9 = σ 4 + (5 + 4 * σ 3)) (h10 : σ 10 = σ 3 - 1) :
    Runs w emitLevelFlagsRevA25 σ pos σ pos
      (3 * (σ 3 * (σ 3 * (20 * (σ 2 + 1) + 25) + 40 * (σ 2 + 1) + 200 * m + 180)) +
       3 * (σ 3 * (192 * m + 40)) + 3 * (σ 3 * (4224 * m + 760)) + 6500 * m + 5500)
      (encodeQuantumGates (compile m
        ((loadConstG (σ 2) (σ 4 + (5 + 3 * σ 3)) (σ 3)).reverse ++
         ((copyG (σ 4 + 5) (σ 4 + (5 + 2 * σ 3) + 1) (σ 3 - 1)).reverse ++
         (geqFlagG (σ 4 + (5 + 2 * σ 3)) (σ 4 + (5 + 3 * σ 3)) (σ 4 + 4) (σ 3) (σ 4 + (5 + 4 * σ 3)) ++
         ([AG.x (σ 4 + 4)] ++
         ((copyG (σ 4 + 5) (σ 4 + (5 + 2 * σ 3) + 1) (σ 3 - 1)).reverse ++
         ((loadConstG (σ 2) (σ 4 + (5 + 3 * σ 3)) (σ 3)).reverse ++
         (geqFlagG (σ 4 + 5) (σ 4 + (5 + σ 3)) (σ 4 + 3) (σ 3) (σ 4 + (5 + 4 * σ 3)) ++
         ([AG.x (σ 4 + 3)] ++
         ((loadConstG (σ 2 + 1) (σ 4 + (5 + 3 * σ 3)) (σ 3)).reverse ++
         ((copyG (σ 4 + (5 + σ 3)) (σ 4 + (5 + 2 * σ 3) + 1) (σ 3 - 1)).reverse ++
          geqFlagG (σ 4 + (5 + 2 * σ 3)) (σ 4 + (5 + 3 * σ 3)) (σ 4 + 2) (σ 3) (σ 4 + (5 + 4 * σ 3)))))))))))))) := by
  have h1 := emitLevelFlagsRevA1_spec (m := m) (w := w) σ pos hz11 hcw hS1m hpm h5 h7 h8 h9 h10
  have h2 := emitLevelFlagsRevA2_spec (m := m) (w := w) σ pos hz11 hcw hS1m hpm h5 h6 h7 h8 h9 h10
  have h := runs_seq h1 h2
  rw [← enc_app] at h
  simp only [List.append_assoc] at h
  refine runs_mono ?_ h
  omega

private theorem emitLevelFlagsRevB25_spec {m : Nat} {w : List OutSym}
    (σ : Regs 25) (pos : Nat) (hz11 : ZeroFrom 11 σ)
    (hcw : 2 ≤ σ 3) (hS1m : σ 2 + 1 ≤ m)
    (hcos : σ 0 + σ 2 ≤ m) (hsin : σ 1 + σ 2 ≤ m)
    (hpm : σ 4 + kitaevDecodeSize (σ 3) ≤ m)
    (hcp : σ 0 + σ 2 ≤ σ 4 ∨ σ 4 + kitaevDecodeSize (σ 3) ≤ σ 0)
    (hsp : σ 1 + σ 2 ≤ σ 4 ∨ σ 4 + kitaevDecodeSize (σ 3) ≤ σ 1)
    (h5 : σ 5 = σ 4 + 5) (h6 : σ 6 = σ 4 + (5 + σ 3))
    (h7 : σ 7 = σ 4 + (5 + 2 * σ 3)) (h8 : σ 8 = σ 4 + (5 + 3 * σ 3))
    (h9 : σ 9 = σ 4 + (5 + 4 * σ 3)) (h10 : σ 10 = σ 3 - 1) :
    Runs w emitLevelFlagsRevB25 σ pos σ pos
      (2 * σ 2 * (σ 3 * (970 * m + 320) + 980 * m + 560) +
       σ 3 * (σ 3 * (20 * (σ 2 + 1) + 25) + 40 * (σ 2 + 1) + 200 * m + 180) +
       3 * (σ 3 * (192 * m + 40)) + 2 * (σ 3 * (3936 * m + 700)) + 2 * (σ 3 * (4224 * m + 760)) +
       6500 * m + 5500)
      (encodeQuantumGates (compile m
        ((copyG (σ 4 + (5 + σ 3)) (σ 4 + (5 + 2 * σ 3) + 1) (σ 3 - 1)).reverse ++
         (addCleanG (σ 4 + 5) (σ 4 + (5 + σ 3)) (σ 4 + (5 + 4 * σ 3)) (σ 4 + (5 + 4 * σ 3) + σ 3) (σ 4 + (5 + 2 * σ 3)) (σ 3 - 1) ++
         (geqFlagG (σ 4 + (5 + 2 * σ 3)) (σ 4 + (5 + 3 * σ 3)) (σ 4 + 1) (σ 3) (σ 4 + (5 + 4 * σ 3)) ++
         ((addCleanG (σ 4 + 5) (σ 4 + (5 + σ 3)) (σ 4 + (5 + 4 * σ 3)) (σ 4 + (5 + 4 * σ 3) + σ 3) (σ 4 + (5 + 2 * σ 3)) (σ 3 - 1)).reverse ++
         ((copyG (σ 4 + 5) (σ 4 + (5 + 2 * σ 3) + 1) (σ 3 - 1)).reverse ++
         (geqFlagG (σ 4 + (5 + 2 * σ 3)) (σ 4 + (5 + 3 * σ 3)) (σ 4 + 0) (σ 3) (σ 4 + (5 + 4 * σ 3)) ++
         ((copyG (σ 4 + 5) (σ 4 + (5 + 2 * σ 3) + 1) (σ 3 - 1)).reverse ++
         ((loadConstG (σ 2 + 1) (σ 4 + (5 + 3 * σ 3)) (σ 3)).reverse ++
         ((tallyFalseG (σ 1) (σ 4 + (5 + σ 3)) (σ 2) (σ 3) (σ 4 + (5 + 4 * σ 3))).reverse ++
          (tallyFalseG (σ 0) (σ 4 + 5) (σ 2) (σ 3) (σ 4 + (5 + 4 * σ 3))).reverse))))))))))) := by
  have hkd : kitaevDecodeSize (σ 3) = 7 * σ 3 + 6 := rfl
  have hgs : geqSize (σ 3) = 3 * σ 3 + 1 := rfl
  have hz12 : ZeroFrom 12 σ := fun i hi => hz11 i (by omega)
  have hz14 : ZeroFrom 14 σ := fun i hi => hz11 i (by omega)
  have s10 := emitCopyAux1_spec (m := m) (w := w) 6 (by decide) true σ pos hz11 (by omega) (by omega) (by omega)
  have s9 := emitAddCleanKd_spec (m := m) (w := w) false σ pos hz11 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have s8 := emitGeqFlagAt_spec (m := m) (w := w) 7 8 4 3 9 (by decide) (by decide) (by decide) (by decide) (by decide) 1 σ pos hz14 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have s7 := emitAddCleanKd_spec (m := m) (w := w) true σ pos hz11 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have s6 := emitCopyAux1_spec (m := m) (w := w) 5 (by decide) true σ pos hz11 (by omega) (by omega) (by omega)
  have s5 := emitGeqFlagAt_spec (m := m) (w := w) 7 8 4 3 9 (by decide) (by decide) (by decide) (by decide) (by decide) 0 σ pos hz14 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have s4 := emitCopyAux1_spec (m := m) (w := w) 5 (by decide) true σ pos hz11 (by omega) (by omega) (by omega)
  have s3 := emitLoadS1_spec (m := m) (w := w) true σ pos hz11 (by omega) (by omega)
  have s2 := emitTallyFalseRevAt_spec (m := m) (w := w) 1 6 2 3 9 (by decide) (by decide) (by decide) (by decide) (by decide) σ pos hz12 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have s1 := emitTallyFalseRevAt_spec (m := m) (w := w) 0 5 2 3 9 (by decide) (by decide) (by decide) (by decide) (by decide) σ pos hz12 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hB := runs_seq s10 (runs_seq s9 (runs_seq s8 (runs_seq s7 (runs_seq s6
    (runs_seq s5 (runs_seq s4 (runs_seq s3 (runs_seq s2 s1))))))))
  simp only [Bool.false_eq_true, ↓reduceIte, h5, h6, h7, h8, h9, h10] at hB
  repeat rw [enc_app]
  refine runs_mono ?_ hB
  have hcw1 : (σ 3 - 1) * (192 * m + 40) ≤ σ 3 * (192 * m + 40) := Nat.mul_le_mul_right _ (by omega)
  have hcw2 : (σ 3 - 1) * (3936 * m + 700) ≤ σ 3 * (3936 * m + 700) := Nat.mul_le_mul_right _ (by omega)
  have h2S : σ 2 * (σ 3 * (970 * m + 320) + 980 * m + 560) + σ 2 * (σ 3 * (970 * m + 320) + 980 * m + 560) =
      2 * σ 2 * (σ 3 * (970 * m + 320) + 980 * m + 560) := by rw [Nat.two_mul, Nat.add_mul]
  omega

theorem emitLevelFlagsRev25_spec {m : Nat} {w : List OutSym}
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 5 ρ)
    (hcw : 2 ≤ ρ 3) (hS1m : ρ 2 + 1 ≤ m)
    (hcos : ρ 0 + ρ 2 ≤ m) (hsin : ρ 1 + ρ 2 ≤ m)
    (hpm : ρ 4 + kitaevDecodeSize (ρ 3) ≤ m)
    (hcp : ρ 0 + ρ 2 ≤ ρ 4 ∨ ρ 4 + kitaevDecodeSize (ρ 3) ≤ ρ 0)
    (hsp : ρ 1 + ρ 2 ≤ ρ 4 ∨ ρ 4 + kitaevDecodeSize (ρ 3) ≤ ρ 1) :
    Runs w emitLevelFlagsRev25 ρ pos ρ pos (levelFlagsCost (ρ 2) (ρ 3) m)
      (encodeQuantumGates (compile m (levelFlagsFwdG (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4)).reverse)) := by
  have hpre := loadKdFrame25_spec (m := m) (w := w) ρ pos hz hpm
  set σ := kdFrameRegs ρ
  have h0 : σ 0 = ρ 0 := by simp [σ, kdFrameRegs, setR_other]
  have h1 : σ 1 = ρ 1 := by simp [σ, kdFrameRegs, setR_other]
  have h2 : σ 2 = ρ 2 := by simp [σ, kdFrameRegs, setR_other]
  have h3 : σ 3 = ρ 3 := by simp [σ, kdFrameRegs, setR_other]
  have h4 : σ 4 = ρ 4 := by simp [σ, kdFrameRegs, setR_other]
  have h5 : σ 5 = σ 4 + 5 := by simp [σ, kdFrameRegs, setR_other, setR_same, kdOffKc]
  have h6 : σ 6 = σ 4 + (5 + σ 3) := by simp [σ, kdFrameRegs, setR_other, setR_same, kdOffKs]
  have h7 : σ 7 = σ 4 + (5 + 2 * σ 3) := by simp [σ, kdFrameRegs, setR_other, setR_same, kdOffAux]
  have h8 : σ 8 = σ 4 + (5 + 3 * σ 3) := by simp [σ, kdFrameRegs, setR_other, setR_same, kdOffCst]
  have h9 : σ 9 = σ 4 + (5 + 4 * σ 3) := by simp [σ, kdFrameRegs, setR_other, setR_same, kdOffWork]
  have h10 : σ 10 = σ 3 - 1 := by simp [σ, kdFrameRegs, setR_other, setR_same]
  have hz11 : ZeroFrom 11 σ := fun i hi => by
    dsimp only [σ]; rw [kdFrameRegs_ge11 ρ i hi]; exact hz i (by omega)
  have hA := emitLevelFlagsRevA25_spec (m := m) (w := w) σ pos hz11 (by omega) (by omega)
    (by rw [h4, h3]; exact hpm) h5 h6 h7 h8 h9 h10
  have hB := emitLevelFlagsRevB25_spec (m := m) (w := w) σ pos hz11 (by omega) (by omega)
    (by omega) (by omega) (by rw [h4, h3]; exact hpm)
    (by rw [h0, h2, h4, h3]; exact hcp) (by rw [h1, h2, h4, h3]; exact hsp) h5 h6 h7 h8 h9 h10
  have hpost := zeroKdFrame25_spec (m := m) (w := w) ρ pos hz hpm
  have hfull := runs_seq hpre (runs_seq (runs_seq hA hB) hpost)
  simp only [List.nil_append, List.append_nil, h0, h1, h2, h3, h4] at hfull
  rw [levelFlagsFwdG_reverse, enc_app]
  refine runs_mono ?_ hfull
  unfold levelFlagsCost
  have hcw_sum : 6 * (ρ 3 * (192 * m + 40)) + 2 * (ρ 3 * (3936 * m + 700)) + 5 * (ρ 3 * (4224 * m + 760)) ≤
      ρ 3 * (32000 * m + 6000) := by
    have hmul : ∀ a b : Nat, a * (ρ 3 * b) = ρ 3 * (a * b) := fun a b => by rw [Nat.mul_left_comm]
    rw [hmul, hmul, hmul, ← Nat.mul_add, ← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  omega

/-! ## 8. `Stmt 25 → Stmt 37` lifting and full `kitaevDecodeG` (fwd & rev) on `Stmt 37` -/

private def liftReg25 (r : Fin 26) : Fin 38 := ⟨r.val, by omega⟩

private theorem liftReg25_0 : liftReg25 0 = 0 := rfl
private theorem liftReg25_1 : liftReg25 1 = 1 := rfl
private theorem liftReg25_2 : liftReg25 2 = 2 := rfl
private theorem liftReg25_3 : liftReg25 3 = 3 := rfl
private theorem liftReg25_4 : liftReg25 4 = 4 := rfl
private theorem liftReg25_5 : liftReg25 5 = 5 := rfl
private theorem liftReg25_6 : liftReg25 6 = 6 := rfl

/-- Lift a `Stmt 25` program into registers `0..25` of `Stmt 37`. -/
def lift25 : Stmt 25 → Stmt 37
  | .skip => .skip
  | .inc r => .inc (liftReg25 r)
  | .dec r => .dec (liftReg25 r)
  | .emit b => .emit b
  | .adv => .adv
  | .rewind => .rewind
  | .ifSym b t e => .ifSym b (lift25 t) (lift25 e)
  | .seq s1 s2 => .seq (lift25 s1) (lift25 s2)
  | .ifZ r t e => .ifZ (liftReg25 r) (lift25 t) (lift25 e)
  | .whileNZ r body => .whileNZ (liftReg25 r) (lift25 body)

private def patchLo25 (ρ : Regs 37) (σ : Regs 25) : Regs 37 :=
  fun j => if hj : j.val < 26 then σ ⟨j.val, hj⟩ else ρ j

private theorem patchLo25_lo (ρ : Regs 37) (σ : Regs 25) (i : Fin 26) :
    patchLo25 ρ σ (liftReg25 i) = σ i := by
  unfold patchLo25 liftReg25
  exact dite_eq_left i.isLt

private theorem patchLo25_patchLo25 (ρ : Regs 37) (σ1 σ2 : Regs 25) :
    patchLo25 (patchLo25 ρ σ1) σ2 = patchLo25 ρ σ2 := by
  funext j; unfold patchLo25; split <;> rfl

private theorem exec_lift25 {w : List OutSym} {s : Stmt 25}
    {σ0 σ1 : Regs 25} {p0 p1 c : Nat} {o : List OutSym}
    (ex : Exec w s σ0 p0 σ1 p1 c o) :
    ∀ (ρ : Regs 37), (∀ i : Fin 26, ρ (liftReg25 i) = σ0 i) →
      Exec w (lift25 s) ρ p0 (patchLo25 ρ σ1) p1 c o := by
  induction ex with
  | skip σ p =>
    intro ρ hρ
    have hEq : patchLo25 ρ σ = ρ := by
      funext j; dsimp [patchLo25]; split
      · next hj => exact (hρ ⟨j.val, hj⟩).symm
      · rfl
    rw [hEq]; exact Exec.skip ρ p
  | inc r σ p =>
    intro ρ hρ
    have hEq : patchLo25 ρ (setR σ r (σ r + 1)) = setR ρ (liftReg25 r) (ρ (liftReg25 r) + 1) := by
      funext j; dsimp only [patchLo25]; split
      · next hj =>
        by_cases h1 : (⟨j.val, hj⟩ : Fin 26) = r
        · have h2 : j = liftReg25 r := Fin.ext (by simpa [liftReg25] using congrArg Fin.val h1)
          rw [h1, h2, setR_same, setR_same, hρ r]
        · have h2 : j ≠ liftReg25 r := fun heq => h1 (Fin.ext (by simpa [liftReg25] using congrArg Fin.val heq))
          rw [setR_other _ _ h1, setR_other _ _ h2]; exact (hρ ⟨j.val, hj⟩).symm
      · next hj =>
        have h2 : j ≠ liftReg25 r := Fin.ne_of_val_ne (by dsimp [liftReg25]; omega)
        rw [setR_other _ _ h2]
    rw [hEq]; exact Exec.inc (liftReg25 r) ρ p
  | dec r σ p =>
    intro ρ hρ
    have hEq : patchLo25 ρ (setR σ r (σ r - 1)) = setR ρ (liftReg25 r) (ρ (liftReg25 r) - 1) := by
      funext j; dsimp only [patchLo25]; split
      · next hj =>
        by_cases h1 : (⟨j.val, hj⟩ : Fin 26) = r
        · have h2 : j = liftReg25 r := Fin.ext (by simpa [liftReg25] using congrArg Fin.val h1)
          rw [h1, h2, setR_same, setR_same, hρ r]
        · have h2 : j ≠ liftReg25 r := fun heq => h1 (Fin.ext (by simpa [liftReg25] using congrArg Fin.val heq))
          rw [setR_other _ _ h1, setR_other _ _ h2]; exact (hρ ⟨j.val, hj⟩).symm
      · next hj =>
        have h2 : j ≠ liftReg25 r := Fin.ne_of_val_ne (by dsimp [liftReg25]; omega)
        rw [setR_other _ _ h2]
    rw [hEq]; exact Exec.dec (liftReg25 r) ρ p
  | emit b σ p =>
    intro ρ hρ
    have hEq : patchLo25 ρ σ = ρ := by
      funext j; dsimp [patchLo25]; split
      · next hj => exact (hρ ⟨j.val, hj⟩).symm
      · rfl
    rw [hEq]; exact Exec.emit b ρ p
  | adv σ p =>
    intro ρ hρ
    have hEq : patchLo25 ρ σ = ρ := by
      funext j; dsimp [patchLo25]; split
      · next hj => exact (hρ ⟨j.val, hj⟩).symm
      · rfl
    rw [hEq]; exact Exec.adv ρ p
  | rewind σ p =>
    intro ρ hρ
    have hEq : patchLo25 ρ σ = ρ := by
      funext j; dsimp [patchLo25]; split
      · next hj => exact (hρ ⟨j.val, hj⟩).symm
      · rfl
    rw [hEq]; exact Exec.rewind ρ p
  | ifZT hz _ ih =>
    intro ρ hρ
    exact Exec.ifZT (by rw [hρ]; exact hz) (ih ρ hρ)
  | ifZF hnz _ ih =>
    intro ρ hρ
    exact Exec.ifZF (by rw [hρ]; exact hnz) (ih ρ hρ)
  | ifSymT hsym _ ih =>
    intro ρ hρ
    exact Exec.ifSymT hsym (ih ρ hρ)
  | ifSymF hsym _ ih =>
    intro ρ hρ
    exact Exec.ifSymF hsym (ih ρ hρ)
  | seq _ _ ih1 ih2 =>
    intro ρ hρ
    have e1 := ih1 ρ hρ
    have e2 := ih2 (patchLo25 ρ _) (patchLo25_lo ρ _)
    rw [patchLo25_patchLo25] at e2
    exact Exec.seq e1 e2
  | @whileZ _ _ σ _ hz =>
    intro ρ hρ
    have hEq : patchLo25 ρ σ = ρ := by
      funext j; dsimp [patchLo25]; split
      · next hj => exact (hρ ⟨j.val, hj⟩).symm
      · rfl
    rw [hEq]
    exact Exec.whileZ (by rw [hρ]; exact hz)
  | whileS hnz _ _ ih1 ih2 =>
    intro ρ hρ
    have e1 := ih1 ρ hρ
    have e2 := ih2 (patchLo25 ρ _) (patchLo25_lo ρ _)
    rw [patchLo25_patchLo25] at e2
    exact Exec.whileS (by rw [hρ]; exact hnz) e1 e2

private theorem runs_lift25_preserve {w : List OutSym} {s : Stmt 25}
    {ρ : Regs 37} {p0 p1 b : Nat} {o : List OutSym}
    (hr : Runs w s (fun i => ρ (liftReg25 i)) p0 (fun i => ρ (liftReg25 i)) p1 b o) :
    Runs w (lift25 s) ρ p0 ρ p1 b o := by
  obtain ⟨c, hc, he⟩ := hr
  have e' := exec_lift25 he ρ (fun _ => rfl)
  have hEq : patchLo25 ρ (fun i => ρ (liftReg25 i)) = ρ := by
    funext j; dsimp [patchLo25, liftReg25]; split <;> rfl
  rw [hEq] at e'
  exact ⟨c, hc, e'⟩

/-- Add `(2 * ρ rCnt) * ρ rS` to `rDst`, zeroing `rCnt` and preserving `rS` and `rTmp = 0`. -/
private def mulAdd2Loop37 (rCnt rS rDst rTmp : Fin 38) : Stmt 37 :=
  .whileNZ rCnt (.seq (.dec rCnt) (addCopies rS rDst rTmp 2))

private theorem mulAdd2Loop37_spec {w : List OutSym} (rCnt rS rDst rTmp : Fin 38)
    (hCS : rCnt ≠ rS) (hCD : rCnt ≠ rDst) (hCT : rCnt ≠ rTmp)
    (hSD : rS ≠ rDst) (hST : rS ≠ rTmp) (hDT : rDst ≠ rTmp) :
    ∀ k (ρ : Regs 37) (pos : Nat), ρ rCnt = k → ρ rTmp = 0 →
      Runs w (mulAdd2Loop37 rCnt rS rDst rTmp) ρ pos
        (setR (setR ρ rCnt 0) rDst (ρ rDst + (2 * k) * ρ rS))
        pos (k * (32 * ρ rS + 30) + 2) []
  | 0, ρ, pos, hk, _ => by
    have h0 : Runs w (mulAdd2Loop37 rCnt rS rDst rTmp) ρ pos ρ pos 2 [] :=
      runs_whileNZ_zero hk
    have hEq : setR (setR ρ rCnt 0) rDst (ρ rDst + (2 * 0) * ρ rS) = ρ := by
      funext i
      by_cases hD : i = rDst
      · subst hD; simp [setR_same]
      · rw [setR_other _ _ hD]
        by_cases hC : i = rCnt
        · subst hC; simp [setR_same, hk]
        · rw [setR_other _ _ hC]
    rw [hEq]; simpa using h0
  | k + 1, ρ, pos, hk, ht => by
    have s1 := runs_dec_pos (w := w) rCnt ρ pos (by omega)
    set ρ1 := setR ρ rCnt (ρ rCnt - 1)
    have h1C : ρ1 rCnt = k := by simp [ρ1, setR_same, hk]
    have h1S : ρ1 rS = ρ rS := by simp [ρ1, setR_other _ _ hCS.symm]
    have h1D : ρ1 rDst = ρ rDst := by simp [ρ1, setR_other _ _ hCD.symm]
    have h1T : ρ1 rTmp = 0 := by simp [ρ1, setR_other _ _ hCT.symm, ht]
    have s2 := addCopies_spec (w := w) rS rDst rTmp hSD hST hDT 2 ρ1 pos h1T
    set ρ2 := setR ρ1 rDst (ρ1 rDst + 2 * ρ1 rS)
    have h2C : ρ2 rCnt = k := by simp [ρ2, setR_other _ _ hCD, h1C]
    have h2S : ρ2 rS = ρ rS := by simp [ρ2, setR_other _ _ hSD, h1S]
    have h2T : ρ2 rTmp = 0 := by simp [ρ2, setR_other _ _ hDT.symm, h1T]
    have ih := mulAdd2Loop37_spec (w := w) rCnt rS rDst rTmp hCS hCD hCT hSD hST hDT k ρ2 pos h2C h2T
    have hloop := runs_whileNZ_nz (by omega) (runs_seq s1 s2) ih
    simp only [List.nil_append, h1S, h2S] at hloop
    have hEq : setR (setR ρ2 rCnt 0) rDst (ρ2 rDst + (2 * k) * ρ rS) =
        setR (setR ρ rCnt 0) rDst (ρ rDst + (2 * (k + 1)) * ρ rS) := by
      funext i
      by_cases hD : i = rDst
      · subst hD
        simp only [setR_same, ρ2, h1D, h1S]
        have : 2 * ρ rS + 2 * k * ρ rS = 2 * (k + 1) * ρ rS := by
          rw [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.add_comm]
        omega
      · rw [setR_other _ _ hD, setR_other _ _ hD]
        by_cases hC : i = rCnt
        · subst hC; simp [setR_same]
        · rw [setR_other _ _ hC, setR_other _ _ hC]
          simp [ρ2, ρ1, setR_other _ _ hD, setR_other _ _ hC]
    rw [hEq] at hloop
    refine runs_mono ?_ hloop
    have : (k + 1) * (32 * ρ rS + 30) = k * (32 * ρ rS + 30) + (32 * ρ rS + 30) := by
      rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Entry/exit invariant for top-level `Stmt 37` Kitaev decoders:
    registers `0..25` and `32..37` are zero; `26..31` hold `(osBase, cBase, S, L, cw, p)`. -/
def KdTopZero (ρ : Regs 37) : Prop :=
  ∀ i : Fin 38, (i.val < 26 ∨ 32 ≤ i.val) → ρ i = 0

/-- Load level-flags arguments `(cosBase, sinBase, S, cw, p)` into regs `0..4` from `26..31`
    using level index `j` in `rJ`. -/
private def loadLevelArgs37 (rJ : Fin 38) : Stmt 37 :=
  .seq (addCopies 26 0 36 1)
  (.seq (addCopies rJ 35 36 1)
  (.seq (mulAdd2Loop37 35 28 0 36)
  (.seq (addCopies 0 1 36 1)
  (.seq (addCopies 28 1 36 1)
  (.seq (addCopies 28 2 36 1)
  (.seq (addCopies 30 3 36 1)
        (addCopies 31 4 36 1)))))))

private def zeroLevelArgs37 : Stmt 37 :=
  .seq (zeroReg 0) (.seq (zeroReg 1) (.seq (zeroReg 2) (.seq (zeroReg 3) (zeroReg 4))))

private def levelArgsRegs (ρ : Regs 37) (j : Nat) : Regs 37 :=
  setR (setR (setR (setR (setR ρ
    0 (ρ 26 + (2 * j) * ρ 28))
    1 (ρ 26 + (2 * j + 1) * ρ 28))
    2 (ρ 28))
    3 (ρ 30))
    4 (ρ 31)

private theorem levelArgsRegs_ge5 (ρ : Regs 37) (j : Nat) (i : Fin 38) (hi : 5 ≤ i.val) :
    levelArgsRegs ρ j i = ρ i := by
  unfold levelArgsRegs
  rw [setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 4 by omega)),
      setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 3 by omega)),
      setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 2 by omega)),
      setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 1 by omega)),
      setR_other _ _ (Fin.ne_of_val_ne (show i.val ≠ 0 by omega))]

private theorem loadLevelArgs37_spec {m : Nat} {w : List OutSym} (rJ : Fin 38)
    (hJ_lo : 32 ≤ rJ.val) (hJ_hi : rJ.val ≤ 34)
    (ρ : Regs 37) (pos : Nat)
    (hz_lo : ∀ i : Fin 38, i.val < 26 → ρ i = 0)
    (hz35 : ρ 35 = 0) (hz36 : ρ 36 = 0)
    (hjm : ρ rJ ≤ m) (hcos : ρ 26 + (2 * ρ rJ + 1) * ρ 28 ≤ m)
    (hSm : ρ 28 ≤ m) (hcwm : ρ 30 ≤ m) (hpm : ρ 31 ≤ m) :
    Runs w (loadLevelArgs37 rJ) ρ pos (levelArgsRegs ρ (ρ rJ)) pos (200 * m + 120) [] := by
  have hJ35 : rJ ≠ 35 := Fin.ne_of_val_ne (by omega)
  have hJ36 : rJ ≠ 36 := Fin.ne_of_val_ne (by omega)
  have hJ0 : rJ ≠ 0 := Fin.ne_of_val_ne (by omega)
  have h0z : ρ 0 = 0 := hz_lo 0 (by decide)
  have h1z : ρ 1 = 0 := hz_lo 1 (by decide)
  have h2z : ρ 2 = 0 := hz_lo 2 (by decide)
  have h3z : ρ 3 = 0 := hz_lo 3 (by decide)
  have h4z : ρ 4 = 0 := hz_lo 4 (by decide)
  have s1 := addCopies_spec (w := w) (26 : Fin 38) 0 36 (by decide) (by decide) (by decide) 1 ρ pos hz36
  set ρ1 := setR ρ 0 (ρ 0 + 1 * ρ 26)
  have s2 := addCopies_spec (w := w) rJ 35 36 hJ35 hJ36 (by decide) 1 ρ1 pos (by simp [ρ1, setR_other, hz36])
  set ρ2 := setR ρ1 35 (ρ1 35 + 1 * ρ1 rJ)
  have h2_35 : ρ2 35 = ρ rJ := by
    simp [ρ2, setR_same, ρ1, setR_other _ _ hJ0, setR_other, hz35]
  have s3 := mulAdd2Loop37_spec (w := w) (35 : Fin 38) 28 0 36
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (ρ rJ) ρ2 pos h2_35 (by simp [ρ2, ρ1, setR_other, hz36])
  set ρ3 := setR (setR ρ2 35 0) 0 (ρ2 0 + (2 * ρ rJ) * ρ2 28)
  have h3_0 : ρ3 0 = ρ 26 + (2 * ρ rJ) * ρ 28 := by
    simp [ρ3, setR_same, ρ2, setR_other, ρ1, h0z]
  have s4 := addCopies_spec (w := w) (0 : Fin 38) 1 36 (by decide) (by decide) (by decide) 1 ρ3 pos (by simp [ρ3, ρ2, ρ1, setR_other, hz36])
  set ρ4 := setR ρ3 1 (ρ3 1 + 1 * ρ3 0)
  have s5 := addCopies_spec (w := w) (28 : Fin 38) 1 36 (by decide) (by decide) (by decide) 1 ρ4 pos (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz36])
  set ρ5 := setR ρ4 1 (ρ4 1 + 1 * ρ4 28)
  have h5_1 : ρ5 1 = ρ 26 + (2 * ρ rJ + 1) * ρ 28 := by
    have h4_1 : ρ4 1 = ρ 26 + (2 * ρ rJ) * ρ 28 := by
      simp [ρ4, setR_same, ρ3, ρ2, ρ1, setR_other, h1z, h0z]
    have h4_28 : ρ4 28 = ρ 28 := by simp [ρ4, ρ3, ρ2, ρ1, setR_other]
    simp only [ρ5, setR_same, h4_1, h4_28, Nat.one_mul]
    have hmul1 : (2 * ρ rJ + 1) * ρ 28 = (2 * ρ rJ) * ρ 28 + ρ 28 := by rw [Nat.add_mul, Nat.one_mul]
    omega
  have s6 := addCopies_spec (w := w) (28 : Fin 38) 2 36 (by decide) (by decide) (by decide) 1 ρ5 pos (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz36])
  set ρ6 := setR ρ5 2 (ρ5 2 + 1 * ρ5 28)
  have s7 := addCopies_spec (w := w) (30 : Fin 38) 3 36 (by decide) (by decide) (by decide) 1 ρ6 pos (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz36])
  set ρ7 := setR ρ6 3 (ρ6 3 + 1 * ρ6 30)
  have s8 := addCopies_spec (w := w) (31 : Fin 38) 4 36 (by decide) (by decide) (by decide) 1 ρ7 pos (by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz36])
  set ρ8 := setR ρ7 4 (ρ7 4 + 1 * ρ7 31)
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6 (runs_seq s7 s8))))))
  simp only [List.nil_append] at hseq
  have hEq : ρ8 = levelArgsRegs ρ (ρ rJ) := by
    funext i; unfold levelArgsRegs
    rcases i with ⟨v, hv⟩
    have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 35 ∨
        (v ≠ 0 ∧ v ≠ 1 ∧ v ≠ 2 ∧ v ≠ 3 ∧ v ≠ 4 ∧ v ≠ 35) := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | hne
    · change ρ8 0 = _; simp [ρ8, ρ7, ρ6, ρ5, ρ4, setR_other, setR_same, h3_0]
    · change ρ8 1 = _; simp [ρ8, ρ7, ρ6, setR_other, setR_same, h5_1]
    · change ρ8 2 = _; simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, setR_same, h2z]
    · change ρ8 3 = _; simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, setR_same, h3z]
    · change ρ8 4 = _; simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, setR_same, h4z]
    · change ρ8 35 = _; simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, setR_other, setR_same, hz35]
    · have h0 : (⟨v, hv⟩ : Fin 38) ≠ 0 := Fin.ne_of_val_ne hne.1
      have h1 : (⟨v, hv⟩ : Fin 38) ≠ 1 := Fin.ne_of_val_ne hne.2.1
      have h2 : (⟨v, hv⟩ : Fin 38) ≠ 2 := Fin.ne_of_val_ne hne.2.2.1
      have h3 : (⟨v, hv⟩ : Fin 38) ≠ 3 := Fin.ne_of_val_ne hne.2.2.2.1
      have h4 : (⟨v, hv⟩ : Fin 38) ≠ 4 := Fin.ne_of_val_ne hne.2.2.2.2.1
      have h35 : (⟨v, hv⟩ : Fin 38) ≠ 35 := Fin.ne_of_val_ne hne.2.2.2.2.2
      simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1,
        setR_other _ _ h0, setR_other _ _ h1, setR_other _ _ h2,
        setR_other _ _ h3, setR_other _ _ h4, setR_other _ _ h35]
  rw [hEq] at hseq
  have hr1J : ρ1 rJ = ρ rJ := by simp [ρ1, setR_other _ _ hJ0]
  have hr2_28 : ρ2 28 = ρ 28 := by simp [ρ2, ρ1, setR_other]
  have hr4_28 : ρ4 28 = ρ 28 := by simp [ρ4, ρ3, ρ2, ρ1, setR_other]
  have hr5_28 : ρ5 28 = ρ 28 := by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other]
  have hr6_30 : ρ6 30 = ρ 30 := by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other]
  have hr7_31 : ρ7 31 = ρ 31 := by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other]
  rw [hr1J, hr2_28, h3_0, hr4_28, hr5_28, hr6_30, hr7_31] at hseq
  refine runs_mono ?_ hseq
  have h2jS : (2 * ρ rJ) * ρ 28 ≤ m := by
    have : (2 * ρ rJ) * ρ 28 ≤ (2 * ρ rJ + 1) * ρ 28 := Nat.mul_le_mul_right _ (by omega)
    omega
  have hmul : ρ rJ * (32 * ρ 28 + 30) ≤ 46 * m := by
    rw [Nat.mul_add]
    have h1 : ρ rJ * (32 * ρ 28) = 16 * ((2 * ρ rJ) * ρ 28) := by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc]
      congr 1; omega
    have h2 : ρ rJ * 30 ≤ 30 * m := by omega
    omega
  omega

private theorem zeroLevelArgs37_spec {m : Nat} {w : List OutSym} (ρ : Regs 37) (pos : Nat) (j : Nat)
    (hz_lo : ∀ i : Fin 38, i.val < 26 → ρ i = 0)
    (hcos : ρ 26 + (2 * j + 1) * ρ 28 ≤ m)
    (hSm : ρ 28 ≤ m) (hcwm : ρ 30 ≤ m) (hpm : ρ 31 ≤ m) :
    Runs w zeroLevelArgs37 (levelArgsRegs ρ j) pos ρ pos (32 * m + 12) [] := by
  set σ0 := levelArgsRegs ρ j
  have s0 := zeroReg_spec (w := w) (0 : Fin 38) (ρ 26 + (2 * j) * ρ 28) σ0 pos (by simp [σ0, levelArgsRegs, setR_other, setR_same])
  set σ1 := setR σ0 0 0
  have s1 := zeroReg_spec (w := w) (1 : Fin 38) (ρ 26 + (2 * j + 1) * ρ 28) σ1 pos (by simp [σ1, σ0, levelArgsRegs, setR_other, setR_same])
  set σ2 := setR σ1 1 0
  have s2 := zeroReg_spec (w := w) (2 : Fin 38) (ρ 28) σ2 pos (by simp [σ2, σ1, σ0, levelArgsRegs, setR_other, setR_same])
  set σ3 := setR σ2 2 0
  have s3 := zeroReg_spec (w := w) (3 : Fin 38) (ρ 30) σ3 pos (by simp [σ3, σ2, σ1, σ0, levelArgsRegs, setR_other, setR_same])
  set σ4 := setR σ3 3 0
  have s4 := zeroReg_spec (w := w) (4 : Fin 38) (ρ 31) σ4 pos (by simp [σ4, σ3, σ2, σ1, σ0, levelArgsRegs, setR_other, setR_same])
  set σ5 := setR σ4 4 0
  have hseq := runs_seq s0 (runs_seq s1 (runs_seq s2 (runs_seq s3 s4)))
  simp only [List.nil_append] at hseq
  have hEq : σ5 = ρ := by
    funext i
    rcases i with ⟨v, hv⟩
    have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ (v ≠ 0 ∧ v ≠ 1 ∧ v ≠ 2 ∧ v ≠ 3 ∧ v ≠ 4) := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | hne
    · change σ5 0 = ρ 0; simp [σ5, σ4, σ3, σ2, σ1, setR_other, setR_same, hz_lo 0 (by decide)]
    · change σ5 1 = ρ 1; simp [σ5, σ4, σ3, σ2, setR_other, setR_same, hz_lo 1 (by decide)]
    · change σ5 2 = ρ 2; simp [σ5, σ4, σ3, setR_other, setR_same, hz_lo 2 (by decide)]
    · change σ5 3 = ρ 3; simp [σ5, σ4, setR_other, setR_same, hz_lo 3 (by decide)]
    · change σ5 4 = ρ 4; simp [σ5, setR_same, hz_lo 4 (by decide)]
    · have h0 : (⟨v, hv⟩ : Fin 38) ≠ 0 := Fin.ne_of_val_ne hne.1
      have h1 : (⟨v, hv⟩ : Fin 38) ≠ 1 := Fin.ne_of_val_ne hne.2.1
      have h2 : (⟨v, hv⟩ : Fin 38) ≠ 2 := Fin.ne_of_val_ne hne.2.2.1
      have h3 : (⟨v, hv⟩ : Fin 38) ≠ 3 := Fin.ne_of_val_ne hne.2.2.2.1
      have h4 : (⟨v, hv⟩ : Fin 38) ≠ 4 := Fin.ne_of_val_ne hne.2.2.2.2
      simp [σ5, σ4, σ3, σ2, σ1, σ0, levelArgsRegs,
        setR_other _ _ h0, setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3, setR_other _ _ h4]
  rw [hEq] at hseq
  have h2j : (2 * j) * ρ 28 ≤ (2 * j + 1) * ρ 28 := Nat.mul_le_mul_right _ (by omega)
  exact runs_mono (by omega) hseq

/-- Emit `kitaevBaseLevelG` (forward if `rev = false`, reversed if `rev = true`). -/
def emitKitaevBaseLevelAt37 (rev : Bool) : Stmt 37 :=
  .seq (addCopies 29 33 36 1)
  (.seq (.dec 33)
  (.seq (loadLevelArgs37 33)
  (.seq (lift25 emitLevelFlagsFwd25)
  (.seq (addCopies 27 5 36 1)
  (.seq (addCopies 4 6 36 1)
  (.seq (addIncs 6 5)
  (.seq (addCopies 3 6 36 4)
  (.seq (if rev then lift25 (emitBaseSectorRevAt 4 5 6) else lift25 (emitBaseSectorAt 4 5 6))
  (.seq (zeroReg 5)
  (.seq (zeroReg 6)
  (.seq (lift25 emitLevelFlagsRev25)
  (.seq zeroLevelArgs37
        (zeroReg 33)))))))))))))

/-- Per-level cost bound for `kitaevBaseLevelG` or `kitaevStepLevelG` (fwd or rev). -/
def kitaevLevelCost (S cw m : Nat) : Nat :=
  2 * levelFlagsCost S cw m + 31000 * m + 9000

theorem emitKitaevBaseLevelAt37_spec {m : Nat} {w : List OutSym} (rev : Bool)
    (ρ : Regs 37) (pos : Nat) (hz : KdTopZero ρ)
    (hL : 1 ≤ ρ 29) (hcw : 2 ≤ ρ 30) (hS1m : ρ 28 + 1 ≤ m)
    (hos : ρ 26 + 2 * ρ 29 * ρ 28 ≤ m)
    (hcm : ρ 27 + (ρ 29 + 3) ≤ m)
    (hpm : ρ 31 + kitaevDecodeSize (ρ 30) ≤ m)
    (hosp : ρ 26 + 2 * ρ 29 * ρ 28 ≤ ρ 31 ∨ ρ 31 + kitaevDecodeSize (ρ 30) ≤ ρ 26)
    (hcp : ρ 27 + (ρ 29 + 3) ≤ ρ 31 ∨ ρ 31 + kitaevDecodeSize (ρ 30) ≤ ρ 27) :
    Runs w (emitKitaevBaseLevelAt37 rev) ρ pos ρ pos (kitaevLevelCost (ρ 28) (ρ 30) m)
      (encodeQuantumGates (compile m
        (if rev then (kitaevBaseLevelG (ρ 26) (ρ 27) (ρ 28) (ρ 29) (ρ 30) (ρ 31)).reverse
         else kitaevBaseLevelG (ρ 26) (ρ 27) (ρ 28) (ρ 29) (ρ 30) (ρ 31)))) := by
  have hkd : kitaevDecodeSize (ρ 30) = 7 * ρ 30 + 6 := rfl
  have h2L : (2 * (ρ 29 - 1) + 1) * ρ 28 + ρ 28 = 2 * ρ 29 * ρ 28 := by
    have h1 : (2 * (ρ 29 - 1) + 1 + 1) * ρ 28 = (2 * (ρ 29 - 1) + 1) * ρ 28 + ρ 28 := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [← h1]; congr 1; omega
  have h2L_le : (2 * (ρ 29 - 1) + 1) * ρ 28 ≤ 2 * ρ 29 * ρ 28 := by omega
  have h2L0_le : (2 * (ρ 29 - 1)) * ρ 28 + ρ 28 ≤ 2 * ρ 29 * ρ 28 := by
    have : (2 * (ρ 29 - 1) + 1) * ρ 28 = (2 * (ρ 29 - 1)) * ρ 28 + ρ 28 := by
      rw [Nat.add_mul, Nat.one_mul]
    omega
  have s1 := addCopies_spec (w := w) (29 : Fin 38) 33 36 (by decide) (by decide) (by decide) 1 ρ pos (hz 36 (Or.inr (by decide)))
  set ρ1 := setR ρ 33 (ρ 33 + 1 * ρ 29)
  have s2 := runs_dec (w := w) (33 : Fin 38) ρ1 pos
  set ρ2 := setR ρ1 33 (ρ1 33 - 1)
  have h2_33 : ρ2 33 = ρ 29 - 1 := by simp [ρ2, ρ1, setR_same, hz 33 (Or.inr (by decide))]
  have h2_lo : ∀ i : Fin 38, i.val < 26 → ρ2 i = 0 := fun i hi => by
    have hne : i ≠ 33 := Fin.ne_of_val_ne (show i.val ≠ 33 by omega)
    dsimp only [ρ2, ρ1]; rw [setR_other _ _ hne, setR_other _ _ hne]; exact hz i (Or.inl hi)
  have h2_26 : ρ2 26 = ρ 26 := by simp [ρ2, ρ1, setR_other]
  have h2_27 : ρ2 27 = ρ 27 := by simp [ρ2, ρ1, setR_other]
  have h2_28 : ρ2 28 = ρ 28 := by simp [ρ2, ρ1, setR_other]
  have h2_30 : ρ2 30 = ρ 30 := by simp [ρ2, ρ1, setR_other]
  have h2_31 : ρ2 31 = ρ 31 := by simp [ρ2, ρ1, setR_other]
  have h2_35 : ρ2 35 = 0 := by simp [ρ2, ρ1, setR_other, hz 35 (Or.inr (by decide))]
  have h2_36 : ρ2 36 = 0 := by simp [ρ2, ρ1, setR_other, hz 36 (Or.inr (by decide))]
  have s3 := loadLevelArgs37_spec (m := m) (w := w) 33 (by decide) (by decide) ρ2 pos h2_lo h2_35 h2_36
    (by omega) (by rw [h2_26, h2_33, h2_28]; omega) (by omega) (by omega) (by omega)
  set ρ3 := levelArgsRegs ρ2 (ρ2 33)
  have h3_0 : ρ3 0 = ρ 26 + (2 * (ρ 29 - 1)) * ρ 28 := by simp [ρ3, levelArgsRegs, setR_other, setR_same, h2_26, h2_33, h2_28]
  have h3_1 : ρ3 1 = ρ 26 + (2 * (ρ 29 - 1) + 1) * ρ 28 := by simp [ρ3, levelArgsRegs, setR_other, setR_same, h2_26, h2_33, h2_28]
  have h3_2 : ρ3 2 = ρ 28 := by simp [ρ3, levelArgsRegs, setR_other, setR_same, h2_28]
  have h3_3 : ρ3 3 = ρ 30 := by simp [ρ3, levelArgsRegs, setR_other, setR_same, h2_30]
  have h3_4 : ρ3 4 = ρ 31 := by simp [ρ3, levelArgsRegs, setR_same, h2_31]
  have h3_z5 : ZeroFrom 5 (fun i : Fin 26 => ρ3 (liftReg25 i)) := fun i hi => by
    dsimp only [ρ3]; rw [levelArgsRegs_ge5 _ _ (liftReg25 i) hi]; exact h2_lo (liftReg25 i) i.isLt
  have s4 : Runs w (lift25 emitLevelFlagsFwd25) ρ3 pos ρ3 pos (levelFlagsCost (ρ 28) (ρ 30) m)
      (encodeQuantumGates (compile m (levelFlagsFwdG (ρ 26 + (2 * (ρ 29 - 1)) * ρ 28)
        (ρ 26 + (2 * (ρ 29 - 1) + 1) * ρ 28) (ρ 28) (ρ 30) (ρ 31)))) := by
    have hr := emitLevelFlagsFwd25_spec (m := m) (w := w) (fun i => ρ3 (liftReg25 i)) pos h3_z5
      (by rw [liftReg25_3, h3_3]; exact hcw) (by rw [liftReg25_2, h3_2]; exact hS1m)
      (by rw [liftReg25_0, liftReg25_2, h3_0, h3_2]; omega)
      (by rw [liftReg25_1, liftReg25_2, h3_1, h3_2]; omega)
      (by rw [liftReg25_4, liftReg25_3, h3_4, h3_3]; exact hpm)
      (by rw [liftReg25_0, liftReg25_2, liftReg25_4, liftReg25_3, h3_0, h3_2, h3_4, h3_3]
          exact hosp.imp (fun h => by omega) (fun h => by omega))
      (by rw [liftReg25_1, liftReg25_2, liftReg25_4, liftReg25_3, h3_1, h3_2, h3_4, h3_3]
          exact hosp.imp (fun h => by omega) (fun h => by omega))
    rw [liftReg25_0, liftReg25_1, liftReg25_2, liftReg25_3, liftReg25_4, h3_0, h3_1, h3_2, h3_3, h3_4] at hr
    exact runs_lift25_preserve hr
  have h3_36 : ρ3 36 = 0 := by dsimp only [ρ3]; rw [levelArgsRegs_ge5 _ _ 36 (by decide)]; exact h2_36
  have h3_27 : ρ3 27 = ρ 27 := by dsimp only [ρ3]; rw [levelArgsRegs_ge5 _ _ 27 (by decide)]; exact h2_27
  have h3_5 : ρ3 5 = 0 := by dsimp only [ρ3]; rw [levelArgsRegs_ge5 _ _ 5 (by decide)]; exact h2_lo 5 (by decide)
  have h3_6 : ρ3 6 = 0 := by dsimp only [ρ3]; rw [levelArgsRegs_ge5 _ _ 6 (by decide)]; exact h2_lo 6 (by decide)
  have s5 := addCopies_spec (w := w) (27 : Fin 38) 5 36 (by decide) (by decide) (by decide) 1 ρ3 pos h3_36
  set ρ5 := setR ρ3 5 (ρ3 5 + 1 * ρ3 27)
  have h5_36 : ρ5 36 = 0 := by dsimp only [ρ5]; rw [setR_other _ _ (by decide)]; exact h3_36
  have h5_4 : ρ5 4 = ρ 31 := by dsimp only [ρ5]; rw [setR_other _ _ (by decide)]; exact h3_4
  have s6 := addCopies_spec (w := w) (4 : Fin 38) 6 36 (by decide) (by decide) (by decide) 1 ρ5 pos h5_36
  set ρ6 := setR ρ5 6 (ρ5 6 + 1 * ρ5 4)
  have s7 := addIncs_spec (w := w) (6 : Fin 38) 5 ρ6 pos
  set ρ7 := setR ρ6 6 (ρ6 6 + 5)
  have h7_36 : ρ7 36 = 0 := by dsimp only [ρ7, ρ6]; rw [setR_other _ _ (by decide), setR_other _ _ (by decide)]; exact h5_36
  have h7_3 : ρ7 3 = ρ 30 := by dsimp only [ρ7, ρ6, ρ5]; rw [setR_other _ _ (by decide), setR_other _ _ (by decide), setR_other _ _ (by decide)]; exact h3_3
  have s8 := addCopies_spec (w := w) (3 : Fin 38) 6 36 (by decide) (by decide) (by decide) 4 ρ7 pos h7_36
  set ρ8 := setR ρ7 6 (ρ7 6 + 4 * ρ7 3)
  have h8_4 : ρ8 4 = ρ 31 := by dsimp only [ρ8, ρ7, ρ6]; rw [setR_other _ _ (by decide), setR_other _ _ (by decide), setR_other _ _ (by decide)]; exact h5_4
  have h8_5 : ρ8 5 = ρ 27 := by
    dsimp only [ρ8, ρ7, ρ6]; rw [setR_other _ _ (by decide), setR_other _ _ (by decide), setR_other _ _ (by decide)]
    simp [ρ5, setR_same, h3_5, h3_27]
  have h8_6 : ρ8 6 = ρ 31 + kdOffWork (ρ 30) := by
    have h6_6 : ρ6 6 = ρ 31 := by
      dsimp only [ρ6]; rw [setR_same, h5_4]; dsimp only [ρ5]; rw [setR_other _ _ (by decide), h3_6]; omega
    have h7_6 : ρ7 6 = ρ 31 + 5 := by dsimp only [ρ7]; rw [setR_same, h6_6]
    dsimp only [ρ8]; rw [setR_same, h7_6, h7_3]; unfold kdOffWork; omega
  have h8_z14 : ZeroFrom 14 (fun i : Fin 26 => ρ8 (liftReg25 i)) := fun i hi => by
    dsimp only [ρ8, ρ7, ρ6, ρ5]
    rw [setR_other _ _ (Fin.ne_of_val_ne (by dsimp [liftReg25]; omega)),
        setR_other _ _ (Fin.ne_of_val_ne (by dsimp [liftReg25]; omega)),
        setR_other _ _ (Fin.ne_of_val_ne (by dsimp [liftReg25]; omega)),
        setR_other _ _ (Fin.ne_of_val_ne (by dsimp [liftReg25]; omega))]
    exact h3_z5 i (by omega)
  have s9 : Runs w (if rev then lift25 (emitBaseSectorRevAt 4 5 6) else lift25 (emitBaseSectorAt 4 5 6))
      ρ8 pos ρ8 pos (30000 * m + 8000)
      (encodeQuantumGates (compile m
        (if rev then (baseSectorG (ρ 31 + kdOffF0) (ρ 31 + kdOffF1) (ρ 31 + kdOffF2) (ρ 31 + kdOffF3)
          (ρ 27 + 1) (ρ 27 + 2) (ρ 27 + 3) (ρ 31 + kdOffWork (ρ 30))).reverse
         else baseSectorG (ρ 31 + kdOffF0) (ρ 31 + kdOffF1) (ρ 31 + kdOffF2) (ρ 31 + kdOffF3)
          (ρ 27 + 1) (ρ 27 + 2) (ρ 27 + 3) (ρ 31 + kdOffWork (ρ 30))))) := by
    have hkdW : kdOffWork (ρ 30) = 5 + 4 * ρ 30 := rfl
    cases rev
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hr := emitBaseSectorAt_spec (m := m) (w := w) 4 5 6 (by decide) (by decide) (by decide)
        (fun i => ρ8 (liftReg25 i)) pos h8_z14
        (by rw [liftReg25_4, h8_4]; omega) (by rw [liftReg25_5, h8_5]; omega)
        (by rw [liftReg25_6, h8_6]; omega) (by rw [liftReg25_4, liftReg25_6, h8_4, h8_6]; omega)
        (by rw [liftReg25_5, liftReg25_4, h8_5, h8_4]; exact hcp.imp (fun h => by omega) (fun h => by omega))
        (by rw [liftReg25_5, liftReg25_6, h8_5, h8_6]; exact hcp.imp (fun h => by omega) (fun h => by omega))
      rw [liftReg25_4, liftReg25_5, liftReg25_6, h8_4, h8_5, h8_6] at hr
      exact runs_lift25_preserve hr
    · simp only [↓reduceIte]
      have hr := emitBaseSectorRevAt_spec (m := m) (w := w) 4 5 6 (by decide) (by decide) (by decide)
        (fun i => ρ8 (liftReg25 i)) pos h8_z14
        (by rw [liftReg25_4, h8_4]; omega) (by rw [liftReg25_5, h8_5]; omega)
        (by rw [liftReg25_6, h8_6]; omega) (by rw [liftReg25_4, liftReg25_6, h8_4, h8_6]; omega)
        (by rw [liftReg25_5, liftReg25_4, h8_5, h8_4]; exact hcp.imp (fun h => by omega) (fun h => by omega))
        (by rw [liftReg25_5, liftReg25_6, h8_5, h8_6]; exact hcp.imp (fun h => by omega) (fun h => by omega))
      rw [liftReg25_4, liftReg25_5, liftReg25_6, h8_4, h8_5, h8_6] at hr
      exact runs_lift25_preserve hr
  have s10 := zeroReg_spec (w := w) (5 : Fin 38) (ρ 27) ρ8 pos h8_5
  set ρ10 := setR ρ8 5 0
  have s11 := zeroReg_spec (w := w) (6 : Fin 38) (ρ 31 + kdOffWork (ρ 30)) ρ10 pos (by dsimp only [ρ10]; rw [setR_other _ _ (by decide)]; exact h8_6)
  set ρ11 := setR ρ10 6 0
  have h11_eq : ρ11 = ρ3 := by
    funext i
    by_cases h6 : i = 6
    · subst h6; simp [ρ11, setR_same, h3_6]
    · rw [show ρ11 i = ρ10 i from setR_other _ _ h6]
      by_cases h5 : i = 5
      · subst h5; simp [ρ10, setR_same, h3_5]
      · simp [ρ10, ρ8, ρ7, ρ6, ρ5, setR_other _ _ h6, setR_other _ _ h5]
  rw [h11_eq] at s11
  have s12 : Runs w (lift25 emitLevelFlagsRev25) ρ3 pos ρ3 pos (levelFlagsCost (ρ 28) (ρ 30) m)
      (encodeQuantumGates (compile m (levelFlagsFwdG (ρ 26 + (2 * (ρ 29 - 1)) * ρ 28)
        (ρ 26 + (2 * (ρ 29 - 1) + 1) * ρ 28) (ρ 28) (ρ 30) (ρ 31)).reverse)) := by
    have hr := emitLevelFlagsRev25_spec (m := m) (w := w) (fun i => ρ3 (liftReg25 i)) pos h3_z5
      (by rw [liftReg25_3, h3_3]; exact hcw) (by rw [liftReg25_2, h3_2]; exact hS1m)
      (by rw [liftReg25_0, liftReg25_2, h3_0, h3_2]; omega)
      (by rw [liftReg25_1, liftReg25_2, h3_1, h3_2]; omega)
      (by rw [liftReg25_4, liftReg25_3, h3_4, h3_3]; exact hpm)
      (by rw [liftReg25_0, liftReg25_2, liftReg25_4, liftReg25_3, h3_0, h3_2, h3_4, h3_3]
          exact hosp.imp (fun h => by omega) (fun h => by omega))
      (by rw [liftReg25_1, liftReg25_2, liftReg25_4, liftReg25_3, h3_1, h3_2, h3_4, h3_3]
          exact hosp.imp (fun h => by omega) (fun h => by omega))
    rw [liftReg25_0, liftReg25_1, liftReg25_2, liftReg25_3, liftReg25_4, h3_0, h3_1, h3_2, h3_3, h3_4] at hr
    exact runs_lift25_preserve hr
  have s13 := zeroLevelArgs37_spec (m := m) (w := w) ρ2 pos (ρ2 33) h2_lo
    (by rw [h2_26, h2_33, h2_28]; omega) (by omega) (by omega) (by omega)
  have s14 := zeroReg_spec (w := w) (33 : Fin 38) (ρ 29 - 1) ρ2 pos h2_33
  have h14_eq : setR ρ2 33 0 = ρ := by
    funext i
    by_cases h33 : i = 33
    · subst h33; simp [setR_same, hz 33 (Or.inr (by decide))]
    · simp [ρ2, ρ1, setR_other _ _ h33]
  rw [h14_eq] at s14
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6
    (runs_seq s7 (runs_seq s8 (runs_seq s9 (runs_seq s10 (runs_seq s11 (runs_seq s12 (runs_seq s13 s14))))))))))))
  simp only [List.nil_append, List.append_nil] at hseq
  have hout :
      encodeQuantumGates (compile m (levelFlagsFwdG (ρ 26 + (2 * (ρ 29 - 1)) * ρ 28)
        (ρ 26 + (2 * (ρ 29 - 1) + 1) * ρ 28) (ρ 28) (ρ 30) (ρ 31))) ++
      (encodeQuantumGates (compile m
        (if rev then (baseSectorG (ρ 31 + kdOffF0) (ρ 31 + kdOffF1) (ρ 31 + kdOffF2) (ρ 31 + kdOffF3)
          (ρ 27 + 1) (ρ 27 + 2) (ρ 27 + 3) (ρ 31 + kdOffWork (ρ 30))).reverse
         else baseSectorG (ρ 31 + kdOffF0) (ρ 31 + kdOffF1) (ρ 31 + kdOffF2) (ρ 31 + kdOffF3)
          (ρ 27 + 1) (ρ 27 + 2) (ρ 27 + 3) (ρ 31 + kdOffWork (ρ 30)))) ++
      encodeQuantumGates (compile m (levelFlagsFwdG (ρ 26 + (2 * (ρ 29 - 1)) * ρ 28)
        (ρ 26 + (2 * (ρ 29 - 1) + 1) * ρ 28) (ρ 28) (ρ 30) (ρ 31)).reverse)) =
      encodeQuantumGates (compile m
        (if rev then (kitaevBaseLevelG (ρ 26) (ρ 27) (ρ 28) (ρ 29) (ρ 30) (ρ 31)).reverse
         else kitaevBaseLevelG (ρ 26) (ρ 27) (ρ 28) (ρ 29) (ρ 30) (ρ 31))) := by
    cases rev <;> simp [kitaevBaseLevelG, List.reverse_append, List.append_assoc, enc_app]
  rw [hout] at hseq
  rw [h3_27, h5_4, h7_3] at hseq
  refine runs_mono ?_ hseq
  unfold kitaevLevelCost kdOffWork
  omega

/-- Emit `kitaevStepLevelG` (forward if `rev = false`, reversed if `rev = true`) for
    `mStep = ρ 32` and `j = ρ 33 = L - 1 - mStep`, preserving `ρ 32` and `ρ 33`. -/
def emitKitaevStepLevelAt37 (rev : Bool) : Stmt 37 :=
  .seq (loadLevelArgs37 33)
  (.seq (lift25 emitLevelFlagsFwd25)
  (.seq (addCopies 27 5 36 1)
  (.seq (addCopies 32 5 36 1)
  (.seq (addCopies 4 6 36 1)
  (.seq (addIncs 6 5)
  (.seq (addCopies 3 6 36 4)
  (.seq (if rev then lift25 (emitStepBitRevAt 5 4 6) else lift25 (emitStepBitAt 5 4 6))
  (.seq (zeroReg 5)
  (.seq (zeroReg 6)
  (.seq (lift25 emitLevelFlagsRev25)
        zeroLevelArgs37))))))))))

theorem emitKitaevStepLevelAt37_spec {m : Nat} {w : List OutSym} (rev : Bool)
    (ρ : Regs 37) (pos : Nat)
    (hz_lo : ∀ i : Fin 38, i.val < 26 → ρ i = 0)
    (hz35 : ρ 35 = 0) (hz36 : ρ 36 = 0)
    (hmStep : 1 ≤ ρ 32) (hmStep_le : ρ 32 ≤ ρ 29 - 1) (hj_eq : ρ 33 = ρ 29 - 1 - ρ 32)
    (hL : 1 ≤ ρ 29) (hcw : 2 ≤ ρ 30) (hS1m : ρ 28 + 1 ≤ m)
    (hos : ρ 26 + 2 * ρ 29 * ρ 28 ≤ m)
    (hcm : ρ 27 + (ρ 29 + 3) ≤ m)
    (hpm : ρ 31 + kitaevDecodeSize (ρ 30) ≤ m)
    (hosp : ρ 26 + 2 * ρ 29 * ρ 28 ≤ ρ 31 ∨ ρ 31 + kitaevDecodeSize (ρ 30) ≤ ρ 26)
    (hcp : ρ 27 + (ρ 29 + 3) ≤ ρ 31 ∨ ρ 31 + kitaevDecodeSize (ρ 30) ≤ ρ 27) :
    Runs w (emitKitaevStepLevelAt37 rev) ρ pos ρ pos (kitaevLevelCost (ρ 28) (ρ 30) m)
      (encodeQuantumGates (compile m
        (if rev then (kitaevStepLevelG (ρ 26) (ρ 27) (ρ 28) (ρ 29) (ρ 30) (ρ 31) (ρ 32)).reverse
         else kitaevStepLevelG (ρ 26) (ρ 27) (ρ 28) (ρ 29) (ρ 30) (ρ 31) (ρ 32)))) := by
  have hkd : kitaevDecodeSize (ρ 30) = 7 * ρ 30 + 6 := rfl
  have h2j_le : (2 * ρ 33 + 1) * ρ 28 + ρ 28 ≤ 2 * ρ 29 * ρ 28 := by
    have : (2 * ρ 33 + 1 + 1) * ρ 28 = (2 * ρ 33 + 1) * ρ 28 + ρ 28 := by rw [Nat.add_mul, Nat.one_mul]
    rw [← this]; exact Nat.mul_le_mul_right _ (by omega)
  have h2j0_le : (2 * ρ 33) * ρ 28 + ρ 28 ≤ 2 * ρ 29 * ρ 28 := by
    have : (2 * ρ 33 + 1) * ρ 28 = (2 * ρ 33) * ρ 28 + ρ 28 := by rw [Nat.add_mul, Nat.one_mul]
    omega
  have s1 := loadLevelArgs37_spec (m := m) (w := w) 33 (by decide) (by decide) ρ pos hz_lo hz35 hz36
    (by omega) (by omega) (by omega) (by omega) (by omega)
  set ρ1 := levelArgsRegs ρ (ρ 33)
  have h1_0 : ρ1 0 = ρ 26 + (2 * ρ 33) * ρ 28 := by simp [ρ1, levelArgsRegs, setR_other, setR_same]
  have h1_1 : ρ1 1 = ρ 26 + (2 * ρ 33 + 1) * ρ 28 := by simp [ρ1, levelArgsRegs, setR_other, setR_same]
  have h1_2 : ρ1 2 = ρ 28 := by simp [ρ1, levelArgsRegs, setR_other, setR_same]
  have h1_3 : ρ1 3 = ρ 30 := by simp [ρ1, levelArgsRegs, setR_other, setR_same]
  have h1_4 : ρ1 4 = ρ 31 := by simp [ρ1, levelArgsRegs, setR_same]
  have h1_z5 : ZeroFrom 5 (fun i : Fin 26 => ρ1 (liftReg25 i)) := fun i hi => by
    dsimp only [ρ1]; rw [levelArgsRegs_ge5 _ _ (liftReg25 i) hi]; exact hz_lo (liftReg25 i) i.isLt
  have s2 : Runs w (lift25 emitLevelFlagsFwd25) ρ1 pos ρ1 pos (levelFlagsCost (ρ 28) (ρ 30) m)
      (encodeQuantumGates (compile m (levelFlagsFwdG (ρ 26 + (2 * ρ 33) * ρ 28)
        (ρ 26 + (2 * ρ 33 + 1) * ρ 28) (ρ 28) (ρ 30) (ρ 31)))) := by
    have hr := emitLevelFlagsFwd25_spec (m := m) (w := w) (fun i => ρ1 (liftReg25 i)) pos h1_z5
      (by rw [liftReg25_3, h1_3]; exact hcw) (by rw [liftReg25_2, h1_2]; exact hS1m)
      (by rw [liftReg25_0, liftReg25_2, h1_0, h1_2]; omega)
      (by rw [liftReg25_1, liftReg25_2, h1_1, h1_2]; omega)
      (by rw [liftReg25_4, liftReg25_3, h1_4, h1_3]; exact hpm)
      (by rw [liftReg25_0, liftReg25_2, liftReg25_4, liftReg25_3, h1_0, h1_2, h1_4, h1_3]
          exact hosp.imp (fun h => by omega) (fun h => by omega))
      (by rw [liftReg25_1, liftReg25_2, liftReg25_4, liftReg25_3, h1_1, h1_2, h1_4, h1_3]
          exact hosp.imp (fun h => by omega) (fun h => by omega))
    rw [liftReg25_0, liftReg25_1, liftReg25_2, liftReg25_3, liftReg25_4, h1_0, h1_1, h1_2, h1_3, h1_4] at hr
    exact runs_lift25_preserve hr
  have h1_36 : ρ1 36 = 0 := by dsimp only [ρ1]; rw [levelArgsRegs_ge5 _ _ 36 (by decide)]; exact hz36
  have h1_27 : ρ1 27 = ρ 27 := by dsimp only [ρ1]; rw [levelArgsRegs_ge5 _ _ 27 (by decide)]
  have h1_32 : ρ1 32 = ρ 32 := by dsimp only [ρ1]; rw [levelArgsRegs_ge5 _ _ 32 (by decide)]
  have h1_5 : ρ1 5 = 0 := by dsimp only [ρ1]; rw [levelArgsRegs_ge5 _ _ 5 (by decide)]; exact hz_lo 5 (by decide)
  have h1_6 : ρ1 6 = 0 := by dsimp only [ρ1]; rw [levelArgsRegs_ge5 _ _ 6 (by decide)]; exact hz_lo 6 (by decide)
  have s3 := addCopies_spec (w := w) (27 : Fin 38) 5 36 (by decide) (by decide) (by decide) 1 ρ1 pos h1_36
  set ρ3 := setR ρ1 5 (ρ1 5 + 1 * ρ1 27)
  have h3_36 : ρ3 36 = 0 := by dsimp only [ρ3]; rw [setR_other _ _ (by decide)]; exact h1_36
  have h3_32 : ρ3 32 = ρ 32 := by dsimp only [ρ3]; rw [setR_other _ _ (by decide)]; exact h1_32
  have s4 := addCopies_spec (w := w) (32 : Fin 38) 5 36 (by decide) (by decide) (by decide) 1 ρ3 pos h3_36
  set ρ4 := setR ρ3 5 (ρ3 5 + 1 * ρ3 32)
  have h4_36 : ρ4 36 = 0 := by dsimp only [ρ4]; rw [setR_other _ _ (by decide)]; exact h3_36
  have h4_4 : ρ4 4 = ρ 31 := by dsimp only [ρ4, ρ3]; rw [setR_other _ _ (by decide), setR_other _ _ (by decide)]; exact h1_4
  have s5 := addCopies_spec (w := w) (4 : Fin 38) 6 36 (by decide) (by decide) (by decide) 1 ρ4 pos h4_36
  set ρ5 := setR ρ4 6 (ρ4 6 + 1 * ρ4 4)
  have s6 := addIncs_spec (w := w) (6 : Fin 38) 5 ρ5 pos
  set ρ6 := setR ρ5 6 (ρ5 6 + 5)
  have h6_36 : ρ6 36 = 0 := by dsimp only [ρ6, ρ5]; rw [setR_other _ _ (by decide), setR_other _ _ (by decide)]; exact h4_36
  have h6_3 : ρ6 3 = ρ 30 := by
    dsimp only [ρ6, ρ5, ρ4, ρ3]
    rw [setR_other _ _ (by decide), setR_other _ _ (by decide), setR_other _ _ (by decide), setR_other _ _ (by decide)]
    exact h1_3
  have s7 := addCopies_spec (w := w) (3 : Fin 38) 6 36 (by decide) (by decide) (by decide) 4 ρ6 pos h6_36
  set ρ7 := setR ρ6 6 (ρ6 6 + 4 * ρ6 3)
  have h7_4 : ρ7 4 = ρ 31 := by dsimp only [ρ7, ρ6, ρ5]; rw [setR_other _ _ (by decide), setR_other _ _ (by decide), setR_other _ _ (by decide)]; exact h4_4
  have h7_5 : ρ7 5 = ρ 27 + ρ 32 := by
    dsimp only [ρ7, ρ6, ρ5]; rw [setR_other _ _ (by decide), setR_other _ _ (by decide), setR_other _ _ (by decide)]
    dsimp only [ρ4]; rw [setR_same, h3_32]; dsimp only [ρ3]; rw [setR_same, h1_5, h1_27]; omega
  have h7_6 : ρ7 6 = ρ 31 + kdOffWork (ρ 30) := by
    have h5_6 : ρ5 6 = ρ 31 := by
      dsimp only [ρ5]; rw [setR_same, h4_4]; dsimp only [ρ4, ρ3]
      rw [setR_other _ _ (by decide), setR_other _ _ (by decide), h1_6]; omega
    have h6_6 : ρ6 6 = ρ 31 + 5 := by dsimp only [ρ6]; rw [setR_same, h5_6]
    dsimp only [ρ7]; rw [setR_same, h6_6, h6_3]; unfold kdOffWork; omega
  have h7_z14 : ZeroFrom 14 (fun i : Fin 26 => ρ7 (liftReg25 i)) := fun i hi => by
    dsimp only [ρ7, ρ6, ρ5, ρ4, ρ3]
    rw [setR_other _ _ (Fin.ne_of_val_ne (by dsimp [liftReg25]; omega)),
        setR_other _ _ (Fin.ne_of_val_ne (by dsimp [liftReg25]; omega)),
        setR_other _ _ (Fin.ne_of_val_ne (by dsimp [liftReg25]; omega)),
        setR_other _ _ (Fin.ne_of_val_ne (by dsimp [liftReg25]; omega)),
        setR_other _ _ (Fin.ne_of_val_ne (by dsimp [liftReg25]; omega))]
    exact h1_z5 i (by omega)
  have s8 : Runs w (if rev then lift25 (emitStepBitRevAt 5 4 6) else lift25 (emitStepBitAt 5 4 6))
      ρ7 pos ρ7 pos (27000 * m + 7500)
      (encodeQuantumGates (compile m
        (if rev then (stepBitG (ρ 27 + ρ 32) (ρ 27 + ρ 32 + 1) (ρ 27 + ρ 32 + 2)
          (ρ 31 + kdOffF0) (ρ 31 + kdOffF1) (ρ 31 + kdOffF2) (ρ 31 + kdOffF3) (ρ 31 + kdOffF4)
          (ρ 27 + ρ 32 + 3) (ρ 31 + kdOffWork (ρ 30))).reverse
         else stepBitG (ρ 27 + ρ 32) (ρ 27 + ρ 32 + 1) (ρ 27 + ρ 32 + 2)
          (ρ 31 + kdOffF0) (ρ 31 + kdOffF1) (ρ 31 + kdOffF2) (ρ 31 + kdOffF3) (ρ 31 + kdOffF4)
          (ρ 27 + ρ 32 + 3) (ρ 31 + kdOffWork (ρ 30))))) := by
    have hkdW : kdOffWork (ρ 30) = 5 + 4 * ρ 30 := rfl
    cases rev
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hr := emitStepBitAt_spec (m := m) (w := w) 5 4 6 (by decide) (by decide) (by decide)
        (fun i => ρ7 (liftReg25 i)) pos h7_z14
        (by rw [liftReg25_5, h7_5]; omega) (by rw [liftReg25_4, h7_4]; omega)
        (by rw [liftReg25_6, h7_6]; omega)
        (by rw [liftReg25_5, liftReg25_4, h7_5, h7_4]; exact hcp.imp (fun h => by omega) (fun h => by omega))
        (by rw [liftReg25_5, liftReg25_6, h7_5, h7_6]; exact hcp.imp (fun h => by omega) (fun h => by omega))
      rw [liftReg25_4, liftReg25_5, liftReg25_6, h7_4, h7_5, h7_6] at hr
      exact runs_lift25_preserve hr
    · simp only [↓reduceIte]
      have hr := emitStepBitRevAt_spec (m := m) (w := w) 5 4 6 (by decide) (by decide) (by decide)
        (fun i => ρ7 (liftReg25 i)) pos h7_z14
        (by rw [liftReg25_5, h7_5]; omega) (by rw [liftReg25_4, h7_4]; omega)
        (by rw [liftReg25_6, h7_6]; omega)
        (by rw [liftReg25_5, liftReg25_4, h7_5, h7_4]; exact hcp.imp (fun h => by omega) (fun h => by omega))
        (by rw [liftReg25_5, liftReg25_6, h7_5, h7_6]; exact hcp.imp (fun h => by omega) (fun h => by omega))
      rw [liftReg25_4, liftReg25_5, liftReg25_6, h7_4, h7_5, h7_6] at hr
      exact runs_lift25_preserve hr
  have s9 := zeroReg_spec (w := w) (5 : Fin 38) (ρ 27 + ρ 32) ρ7 pos h7_5
  set ρ9 := setR ρ7 5 0
  have s10 := zeroReg_spec (w := w) (6 : Fin 38) (ρ 31 + kdOffWork (ρ 30)) ρ9 pos (by dsimp only [ρ9]; rw [setR_other _ _ (by decide)]; exact h7_6)
  set ρ10 := setR ρ9 6 0
  have h10_eq : ρ10 = ρ1 := by
    funext i
    by_cases h6 : i = 6
    · subst h6; simp [ρ10, setR_same, h1_6]
    · rw [show ρ10 i = ρ9 i from setR_other _ _ h6]
      by_cases h5 : i = 5
      · subst h5; simp [ρ9, setR_same, h1_5]
      · simp [ρ9, ρ7, ρ6, ρ5, ρ4, ρ3, setR_other _ _ h6, setR_other _ _ h5]
  rw [h10_eq] at s10
  have s11 : Runs w (lift25 emitLevelFlagsRev25) ρ1 pos ρ1 pos (levelFlagsCost (ρ 28) (ρ 30) m)
      (encodeQuantumGates (compile m (levelFlagsFwdG (ρ 26 + (2 * ρ 33) * ρ 28)
        (ρ 26 + (2 * ρ 33 + 1) * ρ 28) (ρ 28) (ρ 30) (ρ 31)).reverse)) := by
    have hr := emitLevelFlagsRev25_spec (m := m) (w := w) (fun i => ρ1 (liftReg25 i)) pos h1_z5
      (by rw [liftReg25_3, h1_3]; exact hcw) (by rw [liftReg25_2, h1_2]; exact hS1m)
      (by rw [liftReg25_0, liftReg25_2, h1_0, h1_2]; omega)
      (by rw [liftReg25_1, liftReg25_2, h1_1, h1_2]; omega)
      (by rw [liftReg25_4, liftReg25_3, h1_4, h1_3]; exact hpm)
      (by rw [liftReg25_0, liftReg25_2, liftReg25_4, liftReg25_3, h1_0, h1_2, h1_4, h1_3]
          exact hosp.imp (fun h => by omega) (fun h => by omega))
      (by rw [liftReg25_1, liftReg25_2, liftReg25_4, liftReg25_3, h1_1, h1_2, h1_4, h1_3]
          exact hosp.imp (fun h => by omega) (fun h => by omega))
    rw [liftReg25_0, liftReg25_1, liftReg25_2, liftReg25_3, liftReg25_4, h1_0, h1_1, h1_2, h1_3, h1_4] at hr
    exact runs_lift25_preserve hr
  have s12 := zeroLevelArgs37_spec (m := m) (w := w) ρ pos (ρ 33) hz_lo
    (by omega) (by omega) (by omega) (by omega)
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6
    (runs_seq s7 (runs_seq s8 (runs_seq s9 (runs_seq s10 (runs_seq s11 s12))))))))))
  simp only [List.nil_append, List.append_nil] at hseq
  have hout :
      encodeQuantumGates (compile m (levelFlagsFwdG (ρ 26 + (2 * ρ 33) * ρ 28)
        (ρ 26 + (2 * ρ 33 + 1) * ρ 28) (ρ 28) (ρ 30) (ρ 31))) ++
      (encodeQuantumGates (compile m
        (if rev then (stepBitG (ρ 27 + ρ 32) (ρ 27 + ρ 32 + 1) (ρ 27 + ρ 32 + 2)
          (ρ 31 + kdOffF0) (ρ 31 + kdOffF1) (ρ 31 + kdOffF2) (ρ 31 + kdOffF3) (ρ 31 + kdOffF4)
          (ρ 27 + ρ 32 + 3) (ρ 31 + kdOffWork (ρ 30))).reverse
         else stepBitG (ρ 27 + ρ 32) (ρ 27 + ρ 32 + 1) (ρ 27 + ρ 32 + 2)
          (ρ 31 + kdOffF0) (ρ 31 + kdOffF1) (ρ 31 + kdOffF2) (ρ 31 + kdOffF3) (ρ 31 + kdOffF4)
          (ρ 27 + ρ 32 + 3) (ρ 31 + kdOffWork (ρ 30)))) ++
      encodeQuantumGates (compile m (levelFlagsFwdG (ρ 26 + (2 * ρ 33) * ρ 28)
        (ρ 26 + (2 * ρ 33 + 1) * ρ 28) (ρ 28) (ρ 30) (ρ 31)).reverse)) =
      encodeQuantumGates (compile m
        (if rev then (kitaevStepLevelG (ρ 26) (ρ 27) (ρ 28) (ρ 29) (ρ 30) (ρ 31) (ρ 32)).reverse
         else kitaevStepLevelG (ρ 26) (ρ 27) (ρ 28) (ρ 29) (ρ 30) (ρ 31) (ρ 32))) := by
    rw [hj_eq]
    cases rev <;> simp [kitaevStepLevelG, List.reverse_append, List.append_assoc, enc_app]
  rw [hout] at hseq
  rw [h1_27, h3_32, h4_4, h6_3] at hseq
  refine runs_mono ?_ hseq
  unfold kitaevLevelCost kdOffWork
  omega

/-- Range helper for forward Kitaev loop induction. -/
private def kitaevDecodeLoopRangeG (osBase cBase S L cw p : Nat) (m0 : Nat) : Nat → List AG
  | 0 => []
  | k + 1 =>
    kitaevStepLevelG osBase cBase S L cw p (m0 + 1) ++
    kitaevDecodeLoopRangeG osBase cBase S L cw p (m0 + 1) k

private theorem kitaevDecodeLoopG_append_range (osBase cBase S L cw p : Nat) :
    ∀ k m0,
      kitaevDecodeLoopG osBase cBase S L cw p m0 ++
      kitaevDecodeLoopRangeG osBase cBase S L cw p m0 k =
      kitaevDecodeLoopG osBase cBase S L cw p (m0 + k)
  | 0, m0 => by simp [kitaevDecodeLoopRangeG]
  | k + 1, m0 => by
    unfold kitaevDecodeLoopRangeG
    rw [← List.append_assoc]
    change kitaevDecodeLoopG osBase cBase S L cw p (m0 + 1) ++
      kitaevDecodeLoopRangeG osBase cBase S L cw p (m0 + 1) k = _
    rw [kitaevDecodeLoopG_append_range osBase cBase S L cw p k (m0 + 1)]
    congr 1; omega

/-- Forward Kitaev decode loop over steps `m = 1 .. L - 1`. -/
def emitKitaevDecodeLoopFwd37 : Stmt 37 :=
  .seq (addCopies 29 33 36 1)
  (.seq (.dec 33)
  (.seq (.whileNZ 33 (.seq (.dec 33) (.seq (.inc 32) (emitKitaevStepLevelAt37 false))))
        (zeroReg 32)))

private theorem emitKitaevDecodeLoopFwd37_while {m : Nat} {w : List OutSym} :
    ∀ k (ρ : Regs 37) (pos : Nat),
      (∀ i : Fin 38, i.val < 26 → ρ i = 0) →
      ρ 35 = 0 → ρ 36 = 0 →
      ρ 33 = k → ρ 32 + k = ρ 29 - 1 →
      1 ≤ ρ 29 → 2 ≤ ρ 30 → ρ 28 + 1 ≤ m →
      ρ 26 + 2 * ρ 29 * ρ 28 ≤ m →
      ρ 27 + (ρ 29 + 3) ≤ m →
      ρ 31 + kitaevDecodeSize (ρ 30) ≤ m →
      (ρ 26 + 2 * ρ 29 * ρ 28 ≤ ρ 31 ∨ ρ 31 + kitaevDecodeSize (ρ 30) ≤ ρ 26) →
      (ρ 27 + (ρ 29 + 3) ≤ ρ 31 ∨ ρ 31 + kitaevDecodeSize (ρ 30) ≤ ρ 27) →
      Runs w (.whileNZ 33 (.seq (.dec 33) (.seq (.inc 32) (emitKitaevStepLevelAt37 false))))
        ρ pos (setR (setR ρ 33 0) 32 (ρ 32 + k)) pos
        (k * (kitaevLevelCost (ρ 28) (ρ 30) m + 10) + 2)
        (encodeQuantumGates (compile m
          (kitaevDecodeLoopRangeG (ρ 26) (ρ 27) (ρ 28) (ρ 29) (ρ 30) (ρ 31) (ρ 32) k)))
  | 0, ρ, pos, _, _, _, hk, _, _, _, _, _, _, _, _, _ => by
    have h0 : Runs w (.whileNZ 33 (.seq (.dec 33) (.seq (.inc 32) (emitKitaevStepLevelAt37 false))))
        ρ pos ρ pos 2 [] := runs_whileNZ_zero hk
    have hEq : setR (setR ρ 33 0) 32 (ρ 32 + 0) = ρ := by
      funext i
      by_cases h32 : i = 32
      · subst h32; simp [setR_same]
      · rw [setR_other _ _ h32]
        by_cases h33 : i = 33
        · subst h33; simp [setR_same, hk]
        · rw [setR_other _ _ h33]
    rw [hEq]; simpa [kitaevDecodeLoopRangeG, enc_nil] using h0
  | k + 1, ρ, pos, hz_lo, hz35, hz36, hk, hsum, hL, hcw, hS1m, hos, hcm, hpm, hosp, hcp => by
    have s1 := runs_dec_pos (w := w) (33 : Fin 38) ρ pos (by omega)
    set ρ1 := setR ρ 33 (ρ 33 - 1)
    have s2 := runs_inc (w := w) (32 : Fin 38) ρ1 pos
    set ρ2 := setR ρ1 32 (ρ1 32 + 1)
    have h2_lo : ∀ i : Fin 38, i.val < 26 → ρ2 i = 0 := fun i hi => by
      have h32 : i ≠ 32 := Fin.ne_of_val_ne (show i.val ≠ 32 by omega)
      have h33 : i ≠ 33 := Fin.ne_of_val_ne (show i.val ≠ 33 by omega)
      dsimp only [ρ2, ρ1]; rw [setR_other _ _ h32, setR_other _ _ h33]; exact hz_lo i hi
    have h2_32 : ρ2 32 = ρ 32 + 1 := by simp [ρ2, ρ1, setR_same, setR_other]
    have h2_33 : ρ2 33 = k := by simp [ρ2, ρ1, setR_other, setR_same, hk]
    have h2_26 : ρ2 26 = ρ 26 := by simp [ρ2, ρ1, setR_other]
    have h2_27 : ρ2 27 = ρ 27 := by simp [ρ2, ρ1, setR_other]
    have h2_28 : ρ2 28 = ρ 28 := by simp [ρ2, ρ1, setR_other]
    have h2_29 : ρ2 29 = ρ 29 := by simp [ρ2, ρ1, setR_other]
    have h2_30 : ρ2 30 = ρ 30 := by simp [ρ2, ρ1, setR_other]
    have h2_31 : ρ2 31 = ρ 31 := by simp [ρ2, ρ1, setR_other]
    have h2_35 : ρ2 35 = 0 := by simp [ρ2, ρ1, setR_other, hz35]
    have h2_36 : ρ2 36 = 0 := by simp [ρ2, ρ1, setR_other, hz36]
    have s3 := emitKitaevStepLevelAt37_spec (m := m) (w := w) false ρ2 pos h2_lo h2_35 h2_36
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by rw [h2_26, h2_29, h2_28]; exact hos) (by rw [h2_27, h2_29]; exact hcm)
      (by rw [h2_31, h2_30]; exact hpm) (by rw [h2_26, h2_29, h2_28, h2_31, h2_30]; exact hosp)
      (by rw [h2_27, h2_29, h2_31, h2_30]; exact hcp)
    have ih := emitKitaevDecodeLoopFwd37_while (m := m) (w := w) k ρ2 pos h2_lo h2_35 h2_36
      h2_33 (by omega) (by omega) (by omega) (by omega)
      (by rw [h2_26, h2_29, h2_28]; exact hos) (by rw [h2_27, h2_29]; exact hcm)
      (by rw [h2_31, h2_30]; exact hpm) (by rw [h2_26, h2_29, h2_28, h2_31, h2_30]; exact hosp)
      (by rw [h2_27, h2_29, h2_31, h2_30]; exact hcp)
    have hloop := runs_whileNZ_nz (by omega) (runs_seq s1 (runs_seq s2 s3)) ih
    simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append,
      h2_26, h2_27, h2_28, h2_29, h2_30, h2_31, h2_32] at hloop
    have hEq : setR (setR ρ2 33 0) 32 (ρ 32 + 1 + k) = setR (setR ρ 33 0) 32 (ρ 32 + (k + 1)) := by
      funext i
      by_cases h32 : i = 32
      · subst h32; simp [setR_same]; omega
      · rw [setR_other _ _ h32, setR_other _ _ h32]
        by_cases h33 : i = 33
        · subst h33; simp [setR_same]
        · simp [ρ2, ρ1, setR_other _ _ h32, setR_other _ _ h33]
    rw [hEq] at hloop
    unfold kitaevDecodeLoopRangeG
    rw [enc_app]
    refine runs_mono ?_ hloop
    have : (k + 1) * (kitaevLevelCost (ρ 28) (ρ 30) m + 10) =
        k * (kitaevLevelCost (ρ 28) (ρ 30) m + 10) + (kitaevLevelCost (ρ 28) (ρ 30) m + 10) := by
      rw [Nat.add_mul, Nat.one_mul]
    omega

theorem emitKitaevDecodeLoopFwd37_spec {m : Nat} {w : List OutSym}
    (ρ : Regs 37) (pos : Nat) (hz : KdTopZero ρ)
    (hL : 1 ≤ ρ 29) (hcw : 2 ≤ ρ 30) (hS1m : ρ 28 + 1 ≤ m)
    (hos : ρ 26 + 2 * ρ 29 * ρ 28 ≤ m)
    (hcm : ρ 27 + (ρ 29 + 3) ≤ m)
    (hpm : ρ 31 + kitaevDecodeSize (ρ 30) ≤ m)
    (hosp : ρ 26 + 2 * ρ 29 * ρ 28 ≤ ρ 31 ∨ ρ 31 + kitaevDecodeSize (ρ 30) ≤ ρ 26)
    (hcp : ρ 27 + (ρ 29 + 3) ≤ ρ 31 ∨ ρ 31 + kitaevDecodeSize (ρ 30) ≤ ρ 27) :
    Runs w emitKitaevDecodeLoopFwd37 ρ pos ρ pos
      ((ρ 29 - 1) * (kitaevLevelCost (ρ 28) (ρ 30) m + 10) + 24 * m + 30)
      (encodeQuantumGates (compile m
        (kitaevDecodeLoopG (ρ 26) (ρ 27) (ρ 28) (ρ 29) (ρ 30) (ρ 31) (ρ 29 - 1)))) := by
  have s1 := addCopies_spec (w := w) (29 : Fin 38) 33 36 (by decide) (by decide) (by decide) 1 ρ pos (hz 36 (Or.inr (by decide)))
  set ρ1 := setR ρ 33 (ρ 33 + 1 * ρ 29)
  have s2 := runs_dec (w := w) (33 : Fin 38) ρ1 pos
  set ρ2 := setR ρ1 33 (ρ1 33 - 1)
  have h2_33 : ρ2 33 = ρ 29 - 1 := by simp [ρ2, ρ1, setR_same, hz 33 (Or.inr (by decide))]
  have h2_32 : ρ2 32 = 0 := by simp [ρ2, ρ1, setR_other, hz 32 (Or.inr (by decide))]
  have h2_lo : ∀ i : Fin 38, i.val < 26 → ρ2 i = 0 := fun i hi => by
    have h33 : i ≠ 33 := Fin.ne_of_val_ne (show i.val ≠ 33 by omega)
    dsimp only [ρ2, ρ1]; rw [setR_other _ _ h33, setR_other _ _ h33]; exact hz i (Or.inl hi)
  have h2_26 : ρ2 26 = ρ 26 := by simp [ρ2, ρ1, setR_other]
  have h2_27 : ρ2 27 = ρ 27 := by simp [ρ2, ρ1, setR_other]
  have h2_28 : ρ2 28 = ρ 28 := by simp [ρ2, ρ1, setR_other]
  have h2_29 : ρ2 29 = ρ 29 := by simp [ρ2, ρ1, setR_other]
  have h2_30 : ρ2 30 = ρ 30 := by simp [ρ2, ρ1, setR_other]
  have h2_31 : ρ2 31 = ρ 31 := by simp [ρ2, ρ1, setR_other]
  have s3 := emitKitaevDecodeLoopFwd37_while (m := m) (w := w) (ρ 29 - 1) ρ2 pos h2_lo
    (by simp [ρ2, ρ1, setR_other, hz 35 (Or.inr (by decide))])
    (by simp [ρ2, ρ1, setR_other, hz 36 (Or.inr (by decide))])
    h2_33 (by omega) (by omega) (by omega) (by omega)
    (by rw [h2_26, h2_29, h2_28]; exact hos) (by rw [h2_27, h2_29]; exact hcm)
    (by rw [h2_31, h2_30]; exact hpm) (by rw [h2_26, h2_29, h2_28, h2_31, h2_30]; exact hosp)
    (by rw [h2_27, h2_29, h2_31, h2_30]; exact hcp)
  set ρ3 := setR (setR ρ2 33 0) 32 (ρ2 32 + (ρ 29 - 1))
  have h3_32 : ρ3 32 = ρ 29 - 1 := by simp [ρ3, setR_same, h2_32]
  have s4 := zeroReg_spec (w := w) (32 : Fin 38) (ρ 29 - 1) ρ3 pos h3_32
  have h4_eq : setR ρ3 32 0 = ρ := by
    funext i
    by_cases h32 : i = 32
    · subst h32; simp [setR_same, hz 32 (Or.inr (by decide))]
    · rw [setR_other _ _ h32]
      by_cases h33 : i = 33
      · subst h33; simp [ρ3, setR_other, setR_same, hz 33 (Or.inr (by decide))]
      · simp [ρ3, ρ2, ρ1, setR_other _ _ h32, setR_other _ _ h33]
  rw [h4_eq] at s4
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 s4))
  simp only [List.nil_append, List.append_nil, h2_26, h2_27, h2_28, h2_29, h2_30, h2_31, h2_32] at hseq
  have hrange : kitaevDecodeLoopRangeG (ρ 26) (ρ 27) (ρ 28) (ρ 29) (ρ 30) (ρ 31) 0 (ρ 29 - 1) =
      kitaevDecodeLoopG (ρ 26) (ρ 27) (ρ 28) (ρ 29) (ρ 30) (ρ 31) (ρ 29 - 1) := by
    have h := kitaevDecodeLoopG_append_range (ρ 26) (ρ 27) (ρ 28) (ρ 29) (ρ 30) (ρ 31) (ρ 29 - 1) 0
    simpa [kitaevDecodeLoopG] using h
  rw [hrange] at hseq
  exact runs_mono (by omega) hseq

/-- Reverse Kitaev decode loop over steps `m = L - 1 .. 1`. -/
def emitKitaevDecodeLoopRev37 : Stmt 37 :=
  .seq (addCopies 29 32 36 1)
  (.seq (.dec 32)
  (.seq (.whileNZ 32 (.seq (emitKitaevStepLevelAt37 true) (.seq (.dec 32) (.inc 33))))
        (zeroReg 33)))

private theorem emitKitaevDecodeLoopRev37_while {m : Nat} {w : List OutSym} :
    ∀ k (ρ : Regs 37) (pos : Nat),
      (∀ i : Fin 38, i.val < 26 → ρ i = 0) →
      ρ 35 = 0 → ρ 36 = 0 →
      ρ 32 = k → k + ρ 33 = ρ 29 - 1 →
      1 ≤ ρ 29 → 2 ≤ ρ 30 → ρ 28 + 1 ≤ m →
      ρ 26 + 2 * ρ 29 * ρ 28 ≤ m →
      ρ 27 + (ρ 29 + 3) ≤ m →
      ρ 31 + kitaevDecodeSize (ρ 30) ≤ m →
      (ρ 26 + 2 * ρ 29 * ρ 28 ≤ ρ 31 ∨ ρ 31 + kitaevDecodeSize (ρ 30) ≤ ρ 26) →
      (ρ 27 + (ρ 29 + 3) ≤ ρ 31 ∨ ρ 31 + kitaevDecodeSize (ρ 30) ≤ ρ 27) →
      Runs w (.whileNZ 32 (.seq (emitKitaevStepLevelAt37 true) (.seq (.dec 32) (.inc 33))))
        ρ pos (setR (setR ρ 32 0) 33 (ρ 33 + k)) pos
        (k * (kitaevLevelCost (ρ 28) (ρ 30) m + 10) + 2)
        (encodeQuantumGates (compile m
          (kitaevDecodeLoopG (ρ 26) (ρ 27) (ρ 28) (ρ 29) (ρ 30) (ρ 31) k).reverse))
  | 0, ρ, pos, _, _, _, hk, _, _, _, _, _, _, _, _, _ => by
    have h0 : Runs w (.whileNZ 32 (.seq (emitKitaevStepLevelAt37 true) (.seq (.dec 32) (.inc 33))))
        ρ pos ρ pos 2 [] := runs_whileNZ_zero hk
    have hEq : setR (setR ρ 32 0) 33 (ρ 33 + 0) = ρ := by
      funext i
      by_cases h33 : i = 33
      · subst h33; simp [setR_same]
      · rw [setR_other _ _ h33]
        by_cases h32 : i = 32
        · subst h32; simp [setR_same, hk]
        · rw [setR_other _ _ h32]
    rw [hEq]; simpa [kitaevDecodeLoopG, enc_nil] using h0
  | k + 1, ρ, pos, hz_lo, hz35, hz36, hk, hsum, hL, hcw, hS1m, hos, hcm, hpm, hosp, hcp => by
    have s1 := emitKitaevStepLevelAt37_spec (m := m) (w := w) true ρ pos hz_lo hz35 hz36
      (by omega) (by omega) (by omega) hL hcw hS1m hos hcm hpm hosp hcp
    have s2 := runs_dec_pos (w := w) (32 : Fin 38) ρ pos (by omega)
    set ρ1 := setR ρ 32 (ρ 32 - 1)
    have s3 := runs_inc (w := w) (33 : Fin 38) ρ1 pos
    set ρ2 := setR ρ1 33 (ρ1 33 + 1)
    have h2_lo : ∀ i : Fin 38, i.val < 26 → ρ2 i = 0 := fun i hi => by
      have h33 : i ≠ 33 := Fin.ne_of_val_ne (show i.val ≠ 33 by omega)
      have h32 : i ≠ 32 := Fin.ne_of_val_ne (show i.val ≠ 32 by omega)
      dsimp only [ρ2, ρ1]; rw [setR_other _ _ h33, setR_other _ _ h32]; exact hz_lo i hi
    have h2_32 : ρ2 32 = k := by simp [ρ2, ρ1, setR_other, setR_same, hk]
    have h2_33 : ρ2 33 = ρ 33 + 1 := by simp [ρ2, ρ1, setR_same, setR_other]
    have h2_26 : ρ2 26 = ρ 26 := by simp [ρ2, ρ1, setR_other]
    have h2_27 : ρ2 27 = ρ 27 := by simp [ρ2, ρ1, setR_other]
    have h2_28 : ρ2 28 = ρ 28 := by simp [ρ2, ρ1, setR_other]
    have h2_29 : ρ2 29 = ρ 29 := by simp [ρ2, ρ1, setR_other]
    have h2_30 : ρ2 30 = ρ 30 := by simp [ρ2, ρ1, setR_other]
    have h2_31 : ρ2 31 = ρ 31 := by simp [ρ2, ρ1, setR_other]
    have ih := emitKitaevDecodeLoopRev37_while (m := m) (w := w) k ρ2 pos h2_lo
      (by simp [ρ2, ρ1, setR_other, hz35]) (by simp [ρ2, ρ1, setR_other, hz36])
      h2_32 (by omega) (by omega) (by omega) (by omega)
      (by rw [h2_26, h2_29, h2_28]; exact hos) (by rw [h2_27, h2_29]; exact hcm)
      (by rw [h2_31, h2_30]; exact hpm) (by rw [h2_26, h2_29, h2_28, h2_31, h2_30]; exact hosp)
      (by rw [h2_27, h2_29, h2_31, h2_30]; exact hcp)
    have hloop := runs_whileNZ_nz (by omega) (runs_seq s1 (runs_seq s2 s3)) ih
    simp only [↓reduceIte, List.append_nil, hk,
      h2_26, h2_27, h2_28, h2_29, h2_30, h2_31, h2_33] at hloop
    have hEq : setR (setR ρ2 32 0) 33 (ρ 33 + 1 + k) = setR (setR ρ 32 0) 33 (ρ 33 + (k + 1)) := by
      funext i
      by_cases h33 : i = 33
      · subst h33; simp [setR_same]; omega
      · rw [setR_other _ _ h33, setR_other _ _ h33]
        by_cases h32 : i = 32
        · subst h32; simp [setR_same]
        · simp [ρ2, ρ1, setR_other _ _ h33, setR_other _ _ h32]
    rw [hEq] at hloop
    unfold kitaevDecodeLoopG
    rw [List.reverse_append, enc_app]
    refine runs_mono ?_ hloop
    have : (k + 1) * (kitaevLevelCost (ρ 28) (ρ 30) m + 10) =
        k * (kitaevLevelCost (ρ 28) (ρ 30) m + 10) + (kitaevLevelCost (ρ 28) (ρ 30) m + 10) := by
      rw [Nat.add_mul, Nat.one_mul]
    omega

theorem emitKitaevDecodeLoopRev37_spec {m : Nat} {w : List OutSym}
    (ρ : Regs 37) (pos : Nat) (hz : KdTopZero ρ)
    (hL : 1 ≤ ρ 29) (hcw : 2 ≤ ρ 30) (hS1m : ρ 28 + 1 ≤ m)
    (hos : ρ 26 + 2 * ρ 29 * ρ 28 ≤ m)
    (hcm : ρ 27 + (ρ 29 + 3) ≤ m)
    (hpm : ρ 31 + kitaevDecodeSize (ρ 30) ≤ m)
    (hosp : ρ 26 + 2 * ρ 29 * ρ 28 ≤ ρ 31 ∨ ρ 31 + kitaevDecodeSize (ρ 30) ≤ ρ 26)
    (hcp : ρ 27 + (ρ 29 + 3) ≤ ρ 31 ∨ ρ 31 + kitaevDecodeSize (ρ 30) ≤ ρ 27) :
    Runs w emitKitaevDecodeLoopRev37 ρ pos ρ pos
      ((ρ 29 - 1) * (kitaevLevelCost (ρ 28) (ρ 30) m + 10) + 24 * m + 30)
      (encodeQuantumGates (compile m
        (kitaevDecodeLoopG (ρ 26) (ρ 27) (ρ 28) (ρ 29) (ρ 30) (ρ 31) (ρ 29 - 1)).reverse)) := by
  have s1 := addCopies_spec (w := w) (29 : Fin 38) 32 36 (by decide) (by decide) (by decide) 1 ρ pos (hz 36 (Or.inr (by decide)))
  set ρ1 := setR ρ 32 (ρ 32 + 1 * ρ 29)
  have s2 := runs_dec (w := w) (32 : Fin 38) ρ1 pos
  set ρ2 := setR ρ1 32 (ρ1 32 - 1)
  have h2_32 : ρ2 32 = ρ 29 - 1 := by simp [ρ2, ρ1, setR_same, hz 32 (Or.inr (by decide))]
  have h2_33 : ρ2 33 = 0 := by simp [ρ2, ρ1, setR_other, hz 33 (Or.inr (by decide))]
  have h2_lo : ∀ i : Fin 38, i.val < 26 → ρ2 i = 0 := fun i hi => by
    have h32 : i ≠ 32 := Fin.ne_of_val_ne (show i.val ≠ 32 by omega)
    dsimp only [ρ2, ρ1]; rw [setR_other _ _ h32, setR_other _ _ h32]; exact hz i (Or.inl hi)
  have h2_26 : ρ2 26 = ρ 26 := by simp [ρ2, ρ1, setR_other]
  have h2_27 : ρ2 27 = ρ 27 := by simp [ρ2, ρ1, setR_other]
  have h2_28 : ρ2 28 = ρ 28 := by simp [ρ2, ρ1, setR_other]
  have h2_29 : ρ2 29 = ρ 29 := by simp [ρ2, ρ1, setR_other]
  have h2_30 : ρ2 30 = ρ 30 := by simp [ρ2, ρ1, setR_other]
  have h2_31 : ρ2 31 = ρ 31 := by simp [ρ2, ρ1, setR_other]
  have s3 := emitKitaevDecodeLoopRev37_while (m := m) (w := w) (ρ 29 - 1) ρ2 pos h2_lo
    (by simp [ρ2, ρ1, setR_other, hz 35 (Or.inr (by decide))])
    (by simp [ρ2, ρ1, setR_other, hz 36 (Or.inr (by decide))])
    h2_32 (by omega) (by omega) (by omega) (by omega)
    (by rw [h2_26, h2_29, h2_28]; exact hos) (by rw [h2_27, h2_29]; exact hcm)
    (by rw [h2_31, h2_30]; exact hpm) (by rw [h2_26, h2_29, h2_28, h2_31, h2_30]; exact hosp)
    (by rw [h2_27, h2_29, h2_31, h2_30]; exact hcp)
  set ρ3 := setR (setR ρ2 32 0) 33 (ρ2 33 + (ρ 29 - 1))
  have h3_33 : ρ3 33 = ρ 29 - 1 := by simp [ρ3, setR_same, h2_33]
  have s4 := zeroReg_spec (w := w) (33 : Fin 38) (ρ 29 - 1) ρ3 pos h3_33
  have h4_eq : setR ρ3 33 0 = ρ := by
    funext i
    by_cases h33 : i = 33
    · subst h33; simp [setR_same, hz 33 (Or.inr (by decide))]
    · rw [setR_other _ _ h33]
      by_cases h32 : i = 32
      · subst h32; simp [ρ3, setR_other, setR_same, hz 32 (Or.inr (by decide))]
      · simp [ρ3, ρ2, ρ1, setR_other _ _ h33, setR_other _ _ h32]
  rw [h4_eq] at s4
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 s4))
  simp only [List.nil_append, List.append_nil, h2_26, h2_27, h2_28, h2_29, h2_30, h2_31] at hseq
  exact runs_mono (by omega) hseq

/-- Emit `[.x cBase]` from register `27`. -/
private def emitXBase37 : Stmt 37 :=
  .seq (addCopies 27 0 36 1) (.seq (lift25 (emitXOff 0 0)) (zeroReg 0))

private theorem emitXBase37_spec {m : Nat} {w : List OutSym}
    (ρ : Regs 37) (pos : Nat) (hz : KdTopZero ρ) (hc : ρ 27 < m) :
    Runs w emitXBase37 ρ pos ρ pos (200 * m + 80)
      (encodeQuantumGates (compile m [.x (ρ 27)])) := by
  have s1 := addCopies_spec (w := w) (27 : Fin 38) 0 36 (by decide) (by decide) (by decide) 1 ρ pos (hz 36 (Or.inr (by decide)))
  set ρ1 := setR ρ 0 (ρ 0 + 1 * ρ 27)
  have h1_0 : ρ1 0 = ρ 27 := by simp [ρ1, setR_same, hz 0 (Or.inl (by decide))]
  have h1_z14 : ZeroFrom 14 (fun i : Fin 26 => ρ1 (liftReg25 i)) := fun i hi => by
    dsimp only [ρ1]
    rw [setR_other _ _ (Fin.ne_of_val_ne (by dsimp [liftReg25]; omega))]
    exact hz (liftReg25 i) (Or.inl i.isLt)
  have s2 : Runs w (lift25 (emitXOff 0 0)) ρ1 pos ρ1 pos (162 * m + 50)
      (encodeQuantumGates (compile m [.x (ρ 27)])) := by
    have hr := emitXOff_spec (m := m) (w := w) 0 (by decide) 0 (fun i => ρ1 (liftReg25 i)) pos h1_z14
      (by rw [liftReg25_0, h1_0]; omega)
    rw [liftReg25_0, h1_0] at hr
    simp only [Nat.add_zero] at hr
    exact runs_lift25_preserve hr
  have s3 := zeroReg_spec (w := w) (0 : Fin 38) (ρ 27) ρ1 pos h1_0
  have h3_eq : setR ρ1 0 0 = ρ := by
    funext i
    by_cases h0 : i = 0
    · subst h0; simp [setR_same, hz 0 (Or.inl (by decide))]
    · simp [ρ1, setR_other _ _ h0]
  rw [h3_eq] at s3
  have hseq := runs_seq s1 (runs_seq s2 s3)
  simp only [List.nil_append, List.append_nil] at hseq
  exact runs_mono (by omega) hseq

/-- Full cost bound for `emitKitaevDecodeAt37` and `emitKitaevDecodeRevAt37`. -/
def kitaevDecodeCost (S L cw m : Nat) : Nat :=
  L * (kitaevLevelCost S cw m + 10) + 230 * m + 120

/-- **Forward state-preserving RM emitter for `kitaevDecodeG`** on `Stmt 37`.
    Reads `(osBase, cBase, S, L, cw, p)` from registers `26..31` with `KdTopZero ρ`. -/
def emitKitaevDecodeAt37 : Stmt 37 :=
  .seq emitXBase37 (.seq (emitKitaevBaseLevelAt37 false) emitKitaevDecodeLoopFwd37)

/-- **Reverse state-preserving RM emitter for `(kitaevDecodeG ...).reverse`** on `Stmt 37`.
    Reads `(osBase, cBase, S, L, cw, p)` from registers `26..31` with `KdTopZero ρ`. -/
def emitKitaevDecodeRevAt37 : Stmt 37 :=
  .seq emitKitaevDecodeLoopRev37 (.seq (emitKitaevBaseLevelAt37 true) emitXBase37)

theorem emitKitaevDecodeAt37_spec {m : Nat} {w : List OutSym}
    (ρ : Regs 37) (pos : Nat) (hz : KdTopZero ρ)
    (hL : 1 ≤ ρ 29) (hcw : 2 ≤ ρ 30) (hS1m : ρ 28 + 1 ≤ m)
    (hos : ρ 26 + 2 * ρ 29 * ρ 28 ≤ m)
    (hcm : ρ 27 + (ρ 29 + 3) ≤ m)
    (hpm : ρ 31 + kitaevDecodeSize (ρ 30) ≤ m)
    (hosp : ρ 26 + 2 * ρ 29 * ρ 28 ≤ ρ 31 ∨ ρ 31 + kitaevDecodeSize (ρ 30) ≤ ρ 26)
    (hcp : ρ 27 + (ρ 29 + 3) ≤ ρ 31 ∨ ρ 31 + kitaevDecodeSize (ρ 30) ≤ ρ 27) :
    Runs w emitKitaevDecodeAt37 ρ pos ρ pos (kitaevDecodeCost (ρ 28) (ρ 29) (ρ 30) m)
      (encodeQuantumGates (compile m
        (kitaevDecodeG (ρ 26) (ρ 27) (ρ 28) (ρ 29) (ρ 30) (ρ 31)))) := by
  have s1 := emitXBase37_spec (m := m) (w := w) ρ pos hz (by omega)
  have s2 := emitKitaevBaseLevelAt37_spec (m := m) (w := w) false ρ pos hz hL hcw hS1m hos hcm hpm hosp hcp
  have s3 := emitKitaevDecodeLoopFwd37_spec (m := m) (w := w) ρ pos hz hL hcw hS1m hos hcm hpm hosp hcp
  have hseq := runs_seq s1 (runs_seq s2 s3)
  simp only [Bool.false_eq_true, ↓reduceIte] at hseq
  unfold kitaevDecodeG
  rw [enc_app, enc_app, List.append_assoc]
  refine runs_mono ?_ hseq
  unfold kitaevDecodeCost
  have : (ρ 29 - 1) * (kitaevLevelCost (ρ 28) (ρ 30) m + 10) + (kitaevLevelCost (ρ 28) (ρ 30) m + 10) =
      ρ 29 * (kitaevLevelCost (ρ 28) (ρ 30) m + 10) := by
    have h1 : (ρ 29 - 1 + 1) * (kitaevLevelCost (ρ 28) (ρ 30) m + 10) =
        (ρ 29 - 1) * (kitaevLevelCost (ρ 28) (ρ 30) m + 10) + (kitaevLevelCost (ρ 28) (ρ 30) m + 10) := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [← h1]; congr 1; omega
  omega

theorem emitKitaevDecodeRevAt37_spec {m : Nat} {w : List OutSym}
    (ρ : Regs 37) (pos : Nat) (hz : KdTopZero ρ)
    (hL : 1 ≤ ρ 29) (hcw : 2 ≤ ρ 30) (hS1m : ρ 28 + 1 ≤ m)
    (hos : ρ 26 + 2 * ρ 29 * ρ 28 ≤ m)
    (hcm : ρ 27 + (ρ 29 + 3) ≤ m)
    (hpm : ρ 31 + kitaevDecodeSize (ρ 30) ≤ m)
    (hosp : ρ 26 + 2 * ρ 29 * ρ 28 ≤ ρ 31 ∨ ρ 31 + kitaevDecodeSize (ρ 30) ≤ ρ 26)
    (hcp : ρ 27 + (ρ 29 + 3) ≤ ρ 31 ∨ ρ 31 + kitaevDecodeSize (ρ 30) ≤ ρ 27) :
    Runs w emitKitaevDecodeRevAt37 ρ pos ρ pos (kitaevDecodeCost (ρ 28) (ρ 29) (ρ 30) m)
      (encodeQuantumGates (compile m
        (kitaevDecodeG (ρ 26) (ρ 27) (ρ 28) (ρ 29) (ρ 30) (ρ 31)).reverse)) := by
  have s1 := emitKitaevDecodeLoopRev37_spec (m := m) (w := w) ρ pos hz hL hcw hS1m hos hcm hpm hosp hcp
  have s2 := emitKitaevBaseLevelAt37_spec (m := m) (w := w) true ρ pos hz hL hcw hS1m hos hcm hpm hosp hcp
  have s3 := emitXBase37_spec (m := m) (w := w) ρ pos hz (by omega)
  have hseq := runs_seq s1 (runs_seq s2 s3)
  simp only [↓reduceIte] at hseq
  unfold kitaevDecodeG
  simp only [List.reverse_append, List.reverse_singleton, enc_app, List.append_assoc]
  refine runs_mono ?_ hseq
  unfold kitaevDecodeCost
  have : (ρ 29 - 1) * (kitaevLevelCost (ρ 28) (ρ 30) m + 10) + (kitaevLevelCost (ρ 28) (ρ 30) m + 10) =
      ρ 29 * (kitaevLevelCost (ρ 28) (ρ 30) m + 10) := by
    have h1 : (ρ 29 - 1 + 1) * (kitaevLevelCost (ρ 28) (ρ 30) m + 10) =
        (ρ 29 - 1) * (kitaevLevelCost (ρ 28) (ρ 30) m + 10) + (kitaevLevelCost (ρ 28) (ρ 30) m + 10) := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [← h1]; congr 1; omega
  omega

end PvsBQP.Stage4.RMEmitKitaev
