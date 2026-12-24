import Stage4RMEmitModPow
import Stage4FactoringFamily

/-!
# Stage 4 Gap B1: Register-Machine Emitters for Controlled-`U^{2^j}` (`ctrlUICRegNA`)

Builds state-preserving register-machine (`RM.Stmt`) emitters for the entire in-circuit
controlled modular multiplication core `Stage4PolySize.ctrlUICRegNA j w` at an arbitrary
wire offset `off`, with exact `Runs` specifications, polynomial step bounds, and
`PUniformQuantum` uniformity.

Zero `sorry`, zero `admit`, zero `native_decide`, standard axioms only.
-/

namespace PvsBQP.Stage4.RMEmitCtrlU

open PvsBQP
open PvsBQP.RM
open PvsBQP.Stage4
open PvsBQP.Stage4.Arith
open PvsBQP.Stage4.PolySize
open PvsBQP.Stage4.RMEmit
open PvsBQP.Stage4.RMEmitAG
open PvsBQP.Stage4.RMEmitAnd
open PvsBQP.Stage4.RMEmitArith
open PvsBQP.Stage4.RMEmitDiv
open PvsBQP.Stage4.RMEmitDivFull
open PvsBQP.Stage4.RMEmitGcd
open PvsBQP.Stage4.RMEmitGcdFull
open PvsBQP.Stage4.RMEmitGcdEuclid
open PvsBQP.Stage4.RMEmitGcdClean
open PvsBQP.Stage4.RMEmitModPow
open PvsBQP.Stage4.FactoringFamily

/-! ## Part 0: Local `Runs`, `liftStmt`, and `shiftAG` helpers -/

private theorem runs_skip {k : Nat} {w : List OutSym} (ρ : Regs k) (pos : Nat) :
    Runs w .skip ρ pos ρ pos 0 [] :=
  ⟨0, Nat.le_refl _, Exec.skip ρ pos⟩

private theorem runs_inc {k : Nat} {w : List OutSym} (r : Fin (k + 1)) (ρ : Regs k) (pos : Nat) :
    Runs w (.inc r) ρ pos (setR ρ r (ρ r + 1)) pos 1 [] :=
  ⟨1, Nat.le_refl _, Exec.inc r ρ pos⟩

private theorem runs_dec {k : Nat} {w : List OutSym} (r : Fin (k + 1)) (ρ : Regs k) (pos : Nat) :
    Runs w (.dec r) ρ pos (setR ρ r (ρ r - 1)) pos 2 [] :=
  ⟨2, Nat.le_refl _, Exec.dec r ρ pos⟩

private theorem runs_seq {k : Nat} {w : List OutSym} {a b : Stmt k}
    {ρ0 ρ1 ρ2 : Regs k} {p0 p1 p2 c1 c2 : Nat} {o1 o2 : List OutSym}
    (h1 : Runs w a ρ0 p0 ρ1 p1 c1 o1) (h2 : Runs w b ρ1 p1 ρ2 p2 c2 o2) :
    Runs w (.seq a b) ρ0 p0 ρ2 p2 (c1 + c2) (o1 ++ o2) := by
  rcases h1 with ⟨n1, hn1, e1⟩
  rcases h2 with ⟨n2, hn2, e2⟩
  exact ⟨n1 + n2, Nat.add_le_add hn1 hn2, Exec.seq e1 e2⟩

private theorem runs_mono {k : Nat} {w : List OutSym} {s : Stmt k}
    {ρ ρ' : Regs k} {p p' c1 c2 : Nat} {o : List OutSym}
    (h : c1 ≤ c2) (hr : Runs w s ρ p ρ' p' c1 o) : Runs w s ρ p ρ' p' c2 o := by
  rcases hr with ⟨n, hn, ex⟩
  exact ⟨n, Nat.le_trans hn h, ex⟩

private theorem setR_ne {k : Nat} {ρ : Regs k} {r i : Fin (k + 1)} {v : Nat}
    (h : i.val ≠ r.val) : setR ρ r v i = ρ i :=
  setR_other ρ v (Fin.ne_of_val_ne h)

private theorem fin_ne_of_lt7 {k : Nat} {a : Fin (k + 1)} {b : Fin (k + 1)}
    (ha : a.val < 7) (hb : 7 ≤ b.val) : a ≠ b :=
  Fin.ne_of_val_ne (by omega)

/-! ### Register lifting `liftStmt` -/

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

private theorem patchLo_lo {k1 k2 : Nat} (h : k1 ≤ k2) (ρ : Regs k2) (σ : Regs k1)
    (i : Fin (k1 + 1)) : patchLo h ρ σ (liftReg h i) = σ i := by
  unfold patchLo liftReg
  exact dite_eq_left i.isLt

private theorem patchLo_hi {k1 k2 : Nat} (h : k1 ≤ k2) (ρ : Regs k2) (σ : Regs k1)
    (j : Fin (k2 + 1)) (hj : k1 + 1 ≤ j.val) : patchLo h ρ σ j = ρ j := by
  unfold patchLo
  exact dite_eq_right (by omega)

private theorem patchLo_patchLo {k1 k2 : Nat} (h : k1 ≤ k2) (ρ : Regs k2) (σ1 σ2 : Regs k1) :
    patchLo h (patchLo h ρ σ1) σ2 = patchLo h ρ σ2 := by
  funext j; unfold patchLo; split
  · rfl
  · rfl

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
    have e2 := ih2 (patchLo h ρ _) (patchLo_lo h ρ _)
    rw [patchLo_patchLo] at e2
    exact Exec.seq e1 e2
  | @whileZ _ _ σ _ hz =>
    intro ρ hρ
    have hEq : patchLo h ρ σ = ρ := by
      funext j; dsimp [patchLo]; split
      · next hj => exact (hρ ⟨j.val, hj⟩).symm
      · rfl
    rw [hEq]
    exact Exec.whileZ (by rw [hρ]; exact hz)
  | whileS hnz _ _ ih1 ih2 =>
    intro ρ hρ
    have e1 := ih1 ρ hρ
    have e2 := ih2 (patchLo h ρ _) (patchLo_lo h ρ _)
    rw [patchLo_patchLo] at e2
    exact Exec.whileS (by rw [hρ]; exact hnz) e1 e2

private theorem runs_liftStmt_preserve {k1 k2 : Nat} (h : k1 ≤ k2) {w : List OutSym}
    {s : Stmt k1} {ρ : Regs k2} {p0 p1 b : Nat} {o : List OutSym}
    (hr : Runs w s (fun i => ρ (liftReg h i)) p0 (fun i => ρ (liftReg h i)) p1 b o) :
    Runs w (liftStmt h s) ρ p0 ρ p1 b o := by
  rcases hr with ⟨c, hc, ex⟩
  have e := exec_liftStmt h ex ρ (fun _ => rfl)
  have hp : patchLo h ρ (fun i => ρ (liftReg h i)) = ρ := by
    funext j; dsimp [patchLo]; split
    · rfl
    · rfl
  rw [hp] at e
  exact ⟨c, hc, e⟩

private theorem runs_liftStmt {k1 k2 : Nat} (h : k1 ≤ k2) {w : List OutSym}
    {s : Stmt k1} {σ1 : Regs k1} {ρ : Regs k2} {p0 p1 b : Nat} {o : List OutSym}
    (hr : Runs w s (fun i => ρ (liftReg h i)) p0 σ1 p1 b o) :
    Runs w (liftStmt h s) ρ p0 (patchLo h ρ σ1) p1 b o := by
  rcases hr with ⟨c, hc, ex⟩
  exact ⟨c, hc, exec_liftStmt h ex ρ (fun _ => rfl)⟩

/-! ### Wire-shift `shiftAG` and `embedRange` commutation -/

/-- Shift every wire index of an `AG` gate by `+ off`. -/
def shiftAG (off : Nat) : AG → AG
  | .x t => .x (off + t)
  | .cx c t => .cx (off + c) (off + t)
  | .ccx c1 c2 t => .ccx (off + c1) (off + c2) (off + t)

theorem shiftAG_toQ (off m0 m : Nat) (h : off + m0 ≤ m) (g : AG)
    (ht : g.all (fun i => i < m0)) :
    (g.toQ m0).map (embedRange off m h) = (shiftAG off g).toQ m := by
  cases g with
  | x t =>
    have h0 : t < m0 := ht
    have h1 : off + t < m := by omega
    simp only [AG.toQ, shiftAG, dite_eq_left h0, dite_eq_left h1, List.map_cons, List.map_nil, embedRange]
  | cx c t =>
    have hc : c < m0 := ht.1
    have htm : t < m0 := ht.2
    simp only [AG.toQ, shiftAG]
    by_cases hne : c ≠ t
    · have h0 : c < m0 ∧ t < m0 ∧ c ≠ t := ⟨hc, htm, hne⟩
      have h1 : off + c < m ∧ off + t < m ∧ off + c ≠ off + t := ⟨by omega, by omega, by omega⟩
      simp only [dite_eq_left h0, dite_eq_left h1, List.map_cons, List.map_nil, embedRange]
    · have h0 : ¬ (c < m0 ∧ t < m0 ∧ c ≠ t) := by omega
      have h1 : ¬ (off + c < m ∧ off + t < m ∧ off + c ≠ off + t) := by omega
      simp only [dite_eq_right h0, dite_eq_right h1, List.map_nil]
  | ccx a b t =>
    have ha : a < m0 := ht.1
    have hb : b < m0 := ht.2.1
    have htm : t < m0 := ht.2.2
    simp only [AG.toQ, shiftAG]
    by_cases hne : a ≠ t ∧ b ≠ t
    · have h0 : a < m0 ∧ b < m0 ∧ t < m0 ∧ a ≠ t ∧ b ≠ t := ⟨ha, hb, htm, hne.1, hne.2⟩
      have h1 : off + a < m ∧ off + b < m ∧ off + t < m ∧ off + a ≠ off + t ∧ off + b ≠ off + t :=
        ⟨by omega, by omega, by omega, by omega, by omega⟩
      simp only [dite_eq_left h0, dite_eq_left h1, List.map_cons, List.map_nil, embedRange]
    · have h0 : ¬ (a < m0 ∧ b < m0 ∧ t < m0 ∧ a ≠ t ∧ b ≠ t) := by omega
      have h1 : ¬ (off + a < m ∧ off + b < m ∧ off + t < m ∧ off + a ≠ off + t ∧ off + b ≠ off + t) := by omega
      simp only [dite_eq_right h0, dite_eq_right h1, List.map_nil]

theorem shiftAG_compile (off m0 m : Nat) (h : off + m0 ≤ m) (L : List AG)
    (ht : Touch (fun i => i < m0) L) :
    (compile m0 L).map (embedRange off m h) = compile m (L.map (shiftAG off)) := by
  induction L with
  | nil => rfl
  | cons g gs ih =>
    have hg : g.all (fun i => i < m0) := ht g (List.mem_cons_self ..)
    have hgs : Touch (fun i => i < m0) gs := fun x hx => ht x (List.mem_cons_of_mem g hx)
    change ((g.toQ m0) ++ compile m0 gs).map (embedRange off m h) =
      (shiftAG off g).toQ m ++ compile m (gs.map (shiftAG off))
    rw [List.map_append, shiftAG_toQ off m0 m h g hg, ih hgs]

/-! ### Closed-form arithmetic for `mulOutSize (w + 1) w` and `powRes w j p` -/

def mulOutResOff (w : Nat) : Nat :=
  7 * (w + 1) + 2 + (w - 1) * (13 * (w + 1) + 4)

theorem mulOutSize_w_closed (w : Nat) :
    mulOutSize (w + 1) w = (w + 1) + w * (13 * (w + 1) + 4) := by
  unfold mulOutSize; rw [stepSize_closed]

theorem mulOutRes_w_closed (w p : Nat) (hw : 1 ≤ w) :
    mulOutRes (w + 1) w p = p + mulOutResOff w := by
  obtain ⟨u, rfl⟩ : ∃ u, w = u + 1 := ⟨w - 1, by omega⟩
  unfold mulOutRes mulOutResOff
  rw [mulRes_eq_succ, stepSize_closed, Nat.add_sub_cancel]
  omega

theorem sqRes_closed (w : Nat) (hw : 1 ≤ w) :
    ∀ (j Cb p : Nat), 1 ≤ j →
      sqRes w Cb j p = p + (j - 1) * mulOutSize (w + 1) w + mulOutResOff w
  | 0, _, _, hj => by omega
  | 1, Cb, p, _ => by
    simp only [sqRes, Nat.sub_self, Nat.zero_mul, Nat.add_zero]
    exact mulOutRes_w_closed w p hw
  | k + 2, Cb, p, _ => by
    show sqRes w (mulOutRes (w + 1) w p) (k + 1) (p + mulOutSize (w + 1) w) = _
    rw [sqRes_closed w hw (k + 1) _ _ (by omega)]
    have hsub : k + 2 - 1 = k + 1 := by omega
    rw [hsub]
    simp only [Nat.add_sub_cancel]
    have hk : (k + 1) * mulOutSize (w + 1) w = mulOutSize (w + 1) w + k * mulOutSize (w + 1) w := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    omega

theorem powRes_closed (w j p : Nat) (hw : 1 ≤ w) :
    powRes w j p = p + (w + 1) + j * mulOutSize (w + 1) w + mulOutResOff w := by
  cases j with
  | zero =>
    simp only [powRes, sqRes, Nat.zero_mul, Nat.add_zero]
    exact mulOutRes_w_closed w (p + (w + 1)) hw
  | succ k =>
    unfold powRes
    rw [sqRes_closed w hw (k + 1) _ _ (by omega)]
    simp only [Nat.add_sub_cancel]
    have hk : (k + 1) * mulOutSize (w + 1) w = mulOutSize (w + 1) w + k * mulOutSize (w + 1) w := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    omega

/-! ## Part 1: `emitMulOutWAt` and `emitMulOutWRevAt` (`mulOutG Mb xb w Nr (w + 1) p`, `Stmt 25`) -/

/-- State-preserving forward `mulOutG Mb xb w Nr (w + 1) p` emitter
    (`Stmt 25`, inputs in `0..6`, `ZeroFrom 7`). -/
def emitMulOutWAt (rMb rXb rNr rW rW1 rP : Fin 26) : Stmt 25 :=
  .seq (addCopies rW 7 14 1)
  (.seq (addCopies rMb 8 14 1)
  (.seq (addCopies rP 9 14 1)
  (.seq (addCopies rXb 10 14 1)
  (.seq (addCopies rP 11 14 1)
  (.seq (addCopies rW1 11 14 1)
  (.seq (emitMulLoopFwd rNr rW1)
  (.seq (zeroReg 8)
  (.seq (zeroReg 9)
  (.seq (zeroReg 10)
        (zeroReg 11))))))))))

theorem emitMulOutWAt_spec {m : Nat} {w : List OutSym}
    (rMb rXb rNr rW rW1 rP : Fin 26)
    (hMb : rMb.val < 7) (hXb : rXb.val < 7) (hNr : rNr.val < 7)
    (hW : rW.val < 7) (hW1 : rW1.val < 7) (hP : rP.val < 7)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 7 ρ)
    (hWpos : 1 ≤ ρ rW) (hW1eq : ρ rW1 = ρ rW + 1)
    (hMbm : ρ rMb + ρ rW1 ≤ m) (hXbm : ρ rXb + ρ rW ≤ m) (hNrm : ρ rNr + ρ rW1 ≤ m)
    (hPm : ρ rP + mulOutSize (ρ rW1) (ρ rW) ≤ m)
    (hMbP : Out (ρ rMb) (ρ rW1) (ρ rP) (mulOutSize (ρ rW1) (ρ rW)))
    (hXbP : Out (ρ rXb) (ρ rW) (ρ rP) (mulOutSize (ρ rW1) (ρ rW)))
    (hNrP : Out (ρ rNr) (ρ rW1) (ρ rP) (mulOutSize (ρ rW1) (ρ rW))) :
    Runs w (emitMulOutWAt rMb rXb rNr rW rW1 rP) ρ pos ρ pos
      (ρ rW * (ρ rW1 * (9312 * m + 1556) + 7100 * m + 4000) + 150 * m + 100)
      (encodeQuantumGates (compile m (mulOutG (ρ rMb) (ρ rXb) (ρ rW) (ρ rNr) (ρ rW1) (ρ rP)))) := by
  have hms : mulOutSize (ρ rW1) (ρ rW) = ρ rW1 + ρ rW * stepSize (ρ rW1) := rfl
  have s1 := addCopies_spec (w := w) rW 7 14 (fin_ne_of_lt7 (by omega) (by decide)) (fin_ne_of_lt7 (by omega) (by decide)) (by decide) 1 ρ pos (hz 14 (by decide))
  set ρ1 := setR ρ 7 (ρ 7 + 1 * ρ rW)
  have h1_lo : ∀ i : Fin 26, i.val < 7 → ρ1 i = ρ i := fun i hi => setR_ne (by show i.val ≠ 7; omega)
  have s2 := addCopies_spec (w := w) rMb 8 14 (fin_ne_of_lt7 (by omega) (by decide)) (fin_ne_of_lt7 (by omega) (by decide)) (by decide) 1 ρ1 pos
    (by simp [ρ1, setR_other, hz 14 (by decide)])
  set ρ2 := setR ρ1 8 (ρ1 8 + 1 * ρ1 rMb)
  have h2_lo : ∀ i : Fin 26, i.val < 7 → ρ2 i = ρ i := fun i hi => (setR_ne (by show i.val ≠ 8; omega)).trans (h1_lo i hi)
  have s3 := addCopies_spec (w := w) rP 9 14 (fin_ne_of_lt7 (by omega) (by decide)) (fin_ne_of_lt7 (by omega) (by decide)) (by decide) 1 ρ2 pos
    (by simp [ρ2, ρ1, setR_other, hz 14 (by decide)])
  set ρ3 := setR ρ2 9 (ρ2 9 + 1 * ρ2 rP)
  have h3_lo : ∀ i : Fin 26, i.val < 7 → ρ3 i = ρ i := fun i hi => (setR_ne (by show i.val ≠ 9; omega)).trans (h2_lo i hi)
  have s4 := addCopies_spec (w := w) rXb 10 14 (fin_ne_of_lt7 (by omega) (by decide)) (fin_ne_of_lt7 (by omega) (by decide)) (by decide) 1 ρ3 pos
    (by simp [ρ3, ρ2, ρ1, setR_other, hz 14 (by decide)])
  set ρ4 := setR ρ3 10 (ρ3 10 + 1 * ρ3 rXb)
  have h4_lo : ∀ i : Fin 26, i.val < 7 → ρ4 i = ρ i := fun i hi => (setR_ne (by show i.val ≠ 10; omega)).trans (h3_lo i hi)
  have s5 := addCopies_spec (w := w) rP 11 14 (fin_ne_of_lt7 (by omega) (by decide)) (fin_ne_of_lt7 (by omega) (by decide)) (by decide) 1 ρ4 pos
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 14 (by decide)])
  set ρ5 := setR ρ4 11 (ρ4 11 + 1 * ρ4 rP)
  have h5_lo : ∀ i : Fin 26, i.val < 7 → ρ5 i = ρ i := fun i hi => (setR_ne (by show i.val ≠ 11; omega)).trans (h4_lo i hi)
  have s6 := addCopies_spec (w := w) rW1 11 14 (fin_ne_of_lt7 (by omega) (by decide)) (fin_ne_of_lt7 (by omega) (by decide)) (by decide) 1 ρ5 pos
    (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 14 (by decide)])
  set ρ6 := setR ρ5 11 (ρ5 11 + 1 * ρ5 rW1)
  have h6_lo : ∀ i : Fin 26, i.val < 7 → ρ6 i = ρ i := fun i hi => (setR_ne (by show i.val ≠ 11; omega)).trans (h5_lo i hi)
  have h6_z14 : ZeroFrom 14 ρ6 := fun i hi => by
    simp only [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]
    rw [setR_ne (by show i.val ≠ 11; omega), setR_ne (by show i.val ≠ 11; omega), setR_ne (by show i.val ≠ 10; omega),
        setR_ne (by show i.val ≠ 9; omega), setR_ne (by show i.val ≠ 8; omega), setR_ne (by show i.val ≠ 7; omega)]
    exact hz i (by omega)
  have h6_7 : ρ6 7 = ρ rW := by
    simp only [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]
    rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide),
        setR_ne (by decide), setR_ne (by decide), setR_same, hz 7 (by decide)]; omega
  have h6_8 : ρ6 8 = ρ rMb := by
    simp only [ρ6, ρ5, ρ4, ρ3, ρ2]
    rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide),
        setR_ne (by decide), setR_same, h1_lo rMb hMb]
    simp only [ρ1]; rw [setR_ne (by decide), hz 8 (by decide)]; omega
  have h6_9 : ρ6 9 = ρ rP := by
    simp only [ρ6, ρ5, ρ4, ρ3]
    rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide),
        setR_same, h2_lo rP hP]
    simp only [ρ2, ρ1]; rw [setR_ne (by decide), setR_ne (by decide), hz 9 (by decide)]; omega
  have h6_10 : ρ6 10 = ρ rXb := by
    simp only [ρ6, ρ5, ρ4]
    rw [setR_ne (by decide), setR_ne (by decide), setR_same, h3_lo rXb hXb]
    simp only [ρ3, ρ2, ρ1]; rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), hz 10 (by decide)]; omega
  have h6_11 : ρ6 11 = ρ rP + ρ rW1 := by
    have h5_11 : ρ5 11 = ρ rP := by
      simp only [ρ5]; rw [setR_same, h4_lo rP hP]
      simp only [ρ4, ρ3, ρ2, ρ1]
      rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), hz 11 (by decide)]; omega
    simp only [ρ6]; rw [setR_same, h5_11, h5_lo rW1 hW1]; omega
  have h6_12 : ρ6 12 = 0 := by
    simp only [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]
    rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide),
        setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), hz 12 (by decide)]
  have h6_13 : ρ6 13 = 0 := by
    simp only [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]
    rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide),
        setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), hz 13 (by decide)]
  have hloop := emitMulLoopFwd_spec (m := m) (w := w) rNr rW1 hNr hW1
    (ρ rW) (ρ rMb) (ρ rP) (ρ rXb) (ρ rP + ρ rW1) ρ6 pos h6_z14
    (by rw [h6_lo rW1 hW1]; omega) h6_7 h6_8 h6_9 h6_10 h6_11 h6_12
    (by rw [h6_lo rW1 hW1]; exact hMbm) (by rw [h6_lo rW1 hW1]; omega)
    hXbm (by rw [h6_lo rNr hNr, h6_lo rW1 hW1]; exact hNrm)
    (by rw [h6_lo rW1 hW1]; omega)
    (by rw [h6_lo rW1 hW1]; unfold Out at hMbP ⊢; omega)
    (by rw [h6_lo rW1 hW1]; unfold Out; left; omega)
    (by rw [h6_lo rNr hNr, h6_lo rW1 hW1]; unfold Out at hNrP ⊢; omega)
    (by rw [h6_lo rW1 hW1]; unfold Out at hXbP; omega)
  obtain ⟨ρ7, h7_lo, h7_z14, h7_7, h7_8, h7_9, h7_10, h7_11, h7_12, h7_13, s7⟩ := hloop
  rw [h6_lo rNr hNr, h6_lo rW1 hW1] at s7
  have s8 := zeroReg_spec (w := w) 8 (ρ7 8) ρ7 pos rfl
  set ρ8 := setR ρ7 8 0
  have s9 := zeroReg_spec (w := w) 9 (ρ8 9) ρ8 pos rfl
  set ρ9' := setR ρ8 9 0
  have s10 := zeroReg_spec (w := w) 10 (ρ9' 10) ρ9' pos rfl
  set ρ10 := setR ρ9' 10 0
  have s11 := zeroReg_spec (w := w) 11 (ρ10 11) ρ10 pos rfl
  set ρ11 := setR ρ10 11 0
  have hfin : ρ11 = ρ := by
    funext i
    by_cases hi : i.val < 7
    · simp only [ρ11, ρ10, ρ9', ρ8]
      rw [setR_ne (by show i.val ≠ 11; omega), setR_ne (by show i.val ≠ 10; omega),
          setR_ne (by show i.val ≠ 9; omega), setR_ne (by show i.val ≠ 8; omega),
          h7_lo i hi, h6_lo i hi]
    · by_cases hi14 : 14 ≤ i.val
      · simp only [ρ11, ρ10, ρ9', ρ8]
        rw [setR_ne (by show i.val ≠ 11; omega), setR_ne (by show i.val ≠ 10; omega),
            setR_ne (by show i.val ≠ 9; omega), setR_ne (by show i.val ≠ 8; omega),
            h7_z14 i hi14, hz i (by omega)]
      · have : i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 ∨ i.val = 11 ∨ i.val = 12 ∨ i.val = 13 := by omega
        rcases this with h | h | h | h | h | h | h <;>
        · rw [hz i (by omega)]
          simp only [ρ11, ρ10, ρ9', ρ8]
          first
          | (have : i = 7 := Fin.ext h; subst this; rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), h7_7])
          | (have : i = 8 := Fin.ext h; subst this; rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_same])
          | (have : i = 9 := Fin.ext h; subst this; rw [setR_ne (by decide), setR_ne (by decide), setR_same])
          | (have : i = 10 := Fin.ext h; subst this; rw [setR_ne (by decide), setR_same])
          | (have : i = 11 := Fin.ext h; subst this; rw [setR_same])
          | (have : i = 12 := Fin.ext h; subst this; rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), h7_12])
          | (have : i = 13 := Fin.ext h; subst this; rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), h7_13, h6_13])
  have h8_9 : ρ8 9 ≤ m := by simp only [ρ8]; rw [setR_ne (by decide)]; exact h7_9
  have h9_10 : ρ9' 10 ≤ m := by simp only [ρ9', ρ8]; rw [setR_ne (by decide), setR_ne (by decide), h7_10]; omega
  have h10_11 : ρ10 11 ≤ m := by simp only [ρ10, ρ9', ρ8]; rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), h7_11, h6_lo rW1 hW1]; omega
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6
    (runs_seq s7 (runs_seq s8 (runs_seq s9 (runs_seq s10 s11)))))))))
  simp only [List.nil_append, List.append_nil] at hseq
  rw [hfin] at hseq
  have h1r : ρ1 rMb = ρ rMb := h1_lo rMb hMb
  have h2r : ρ2 rP = ρ rP := h2_lo rP hP
  have h3r : ρ3 rXb = ρ rXb := h3_lo rXb hXb
  have h4r : ρ4 rP = ρ rP := h4_lo rP hP
  have h5r : ρ5 rW1 = ρ rW1 := h5_lo rW1 hW1
  rw [h1r, h2r, h3r, h4r, h5r] at hseq
  exact runs_mono (by omega) hseq

/-- Setup for `emitMulOutWRevAt`: sets `r7 = w - 1`, `r10 = xb + (w - 1)`,
    `r11 = p + (w + 1) + (w - 1) * stepSize (w + 1)`. -/
def emitMulOutWRevSetup (rXb rW rW1 rP : Fin 26) : Stmt 25 :=
  .seq (addCopies rW 7 14 1)
  (.seq (.dec 7)
  (.seq (addCopies rXb 10 14 1)
  (.seq (addCopies 7 10 14 1)
  (.seq (addCopies rP 11 14 1)
  (.seq (addCopies rW1 11 14 1)
  (.seq (addCopies rW1 14 15 13)
  (.seq (addIncs 14 4)
  (.seq (addCopies 7 15 16 1)
  (.seq (addMulLoop 15 14 11 16 1)
        (zeroReg 14))))))))))

theorem emitMulOutWRevSetup_spec {m : Nat} {w : List OutSym}
    (rXb rW rW1 rP : Fin 26)
    (hXb : rXb.val < 7) (hW : rW.val < 7) (hW1 : rW1.val < 7) (hP : rP.val < 7)
    (u : Nat) (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 7 ρ)
    (hu : ρ rW = u + 1)
    (hXbm : ρ rXb + ρ rW ≤ m)
    (hPm : ρ rP + mulOutSize (ρ rW1) (ρ rW) ≤ m) :
    ∃ ρ', (∀ i : Fin 26, i.val < 7 → ρ' i = ρ i) ∧ ZeroFrom 14 ρ' ∧
      ρ' 7 = u ∧ ρ' 8 = 0 ∧ ρ' 9 = 0 ∧
      ρ' 10 = ρ rXb + u ∧
      ρ' 11 = (ρ rP + ρ rW1) + u * stepSize (ρ rW1) ∧
      ρ' 12 = 0 ∧ ρ' 13 = 0 ∧
      Runs w (emitMulOutWRevSetup rXb rW rW1 rP) ρ pos ρ' pos
        (u * (100 * m + 120) + 350 * m + 250) [] := by
  have hms : mulOutSize (ρ rW1) (ρ rW) = ρ rW1 + ρ rW * stepSize (ρ rW1) := rfl
  have hss : stepSize (ρ rW1) = 13 * ρ rW1 + 4 := stepSize_closed (ρ rW1)
  have hss_le : stepSize (ρ rW1) ≤ m := by
    have : 1 * stepSize (ρ rW1) ≤ ρ rW * stepSize (ρ rW1) := Nat.mul_le_mul_right _ (by omega)
    omega
  have s1 := addCopies_spec (w := w) rW 7 14 (fin_ne_of_lt7 (by omega) (by decide)) (fin_ne_of_lt7 (by omega) (by decide)) (by decide) 1 ρ pos (hz 14 (by decide))
  set ρ1 := setR ρ 7 (ρ 7 + 1 * ρ rW)
  have h1_lo : ∀ i : Fin 26, i.val < 7 → ρ1 i = ρ i := fun i hi => setR_ne (by show i.val ≠ 7; omega)
  have s2 := runs_dec (w := w) 7 ρ1 pos
  set ρ2 := setR ρ1 7 (ρ1 7 - 1)
  have h2_lo : ∀ i : Fin 26, i.val < 7 → ρ2 i = ρ i := fun i hi => (setR_ne (by show i.val ≠ 7; omega)).trans (h1_lo i hi)
  have h2_7 : ρ2 7 = u := by simp only [ρ2, ρ1, setR_same, hz 7 (by decide)]; omega
  have s3 := addCopies_spec (w := w) rXb 10 14 (fin_ne_of_lt7 (by omega) (by decide)) (fin_ne_of_lt7 (by omega) (by decide)) (by decide) 1 ρ2 pos
    (by simp [ρ2, ρ1, setR_other, hz 14 (by decide)])
  set ρ3 := setR ρ2 10 (ρ2 10 + 1 * ρ2 rXb)
  have h3_lo : ∀ i : Fin 26, i.val < 7 → ρ3 i = ρ i := fun i hi => (setR_ne (by show i.val ≠ 10; omega)).trans (h2_lo i hi)
  have s4 := addCopies_spec (w := w) 7 10 14 (by decide) (by decide) (by decide) 1 ρ3 pos
    (by simp [ρ3, ρ2, ρ1, setR_other, hz 14 (by decide)])
  set ρ4 := setR ρ3 10 (ρ3 10 + 1 * ρ3 7)
  have h4_lo : ∀ i : Fin 26, i.val < 7 → ρ4 i = ρ i := fun i hi => (setR_ne (by show i.val ≠ 10; omega)).trans (h3_lo i hi)
  have s5 := addCopies_spec (w := w) rP 11 14 (fin_ne_of_lt7 (by omega) (by decide)) (fin_ne_of_lt7 (by omega) (by decide)) (by decide) 1 ρ4 pos
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 14 (by decide)])
  set ρ5 := setR ρ4 11 (ρ4 11 + 1 * ρ4 rP)
  have h5_lo : ∀ i : Fin 26, i.val < 7 → ρ5 i = ρ i := fun i hi => (setR_ne (by show i.val ≠ 11; omega)).trans (h4_lo i hi)
  have s6 := addCopies_spec (w := w) rW1 11 14 (fin_ne_of_lt7 (by omega) (by decide)) (fin_ne_of_lt7 (by omega) (by decide)) (by decide) 1 ρ5 pos
    (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 14 (by decide)])
  set ρ6 := setR ρ5 11 (ρ5 11 + 1 * ρ5 rW1)
  have h6_lo : ∀ i : Fin 26, i.val < 7 → ρ6 i = ρ i := fun i hi => (setR_ne (by show i.val ≠ 11; omega)).trans (h5_lo i hi)
  have s7 := addCopies_spec (w := w) rW1 14 15 (fin_ne_of_lt7 (by omega) (by decide)) (fin_ne_of_lt7 (by omega) (by decide)) (by decide) 13 ρ6 pos
    (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 15 (by decide)])
  set ρ7 := setR ρ6 14 (ρ6 14 + 13 * ρ6 rW1)
  have h7_lo : ∀ i : Fin 26, i.val < 7 → ρ7 i = ρ i := fun i hi => (setR_ne (by show i.val ≠ 14; omega)).trans (h6_lo i hi)
  have s8 := addIncs_spec (w := w) 14 4 ρ7 pos
  set ρ8 := setR ρ7 14 (ρ7 14 + 4)
  have h8_lo : ∀ i : Fin 26, i.val < 7 → ρ8 i = ρ i := fun i hi => (setR_ne (by show i.val ≠ 14; omega)).trans (h7_lo i hi)
  have h8_7 : ρ8 7 = u := by
    simp only [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3]
    rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide),
        setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), h2_7]
  have h8_14 : ρ8 14 = stepSize (ρ rW1) := by
    have h7_14 : ρ7 14 = 13 * ρ rW1 := by
      simp only [ρ7]; rw [setR_same, h6_lo rW1 hW1]
      simp only [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]
      rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide),
          setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), hz 14 (by decide)]; omega
    simp only [ρ8]; rw [setR_same, h7_14]; omega
  have h8_15 : ρ8 15 = 0 := by
    simp only [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]
    rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide),
        setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), hz 15 (by decide)]
  have h8_16 : ρ8 16 = 0 := by
    simp only [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]
    rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide),
        setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), hz 16 (by decide)]
  have s8b := addCopies_spec (w := w) 7 15 16 (by decide) (by decide) (by decide) 1 ρ8 pos h8_16
  set ρ8b := setR ρ8 15 (ρ8 15 + 1 * ρ8 7)
  have h8b_15 : ρ8b 15 = u := by simp only [ρ8b, setR_same, h8_15, h8_7]; omega
  have h8b_16 : ρ8b 16 = 0 := by simp only [ρ8b]; rw [setR_ne (by decide), h8_16]
  have s9 := addMulLoop_spec (w := w) 15 14 11 16
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 1
    u ρ8b pos h8b_15 h8b_16
  set ρ9 := setR (setR ρ8b 15 0) 11 (ρ8b 11 + 1 * u * ρ8b 14)
  have h9_eq : ρ9 = setR ρ8 11 (ρ8 11 + u * ρ8 14) := by
    funext i
    by_cases h11 : i.val = 11
    · have : i = 11 := Fin.ext h11; subst this
      simp only [ρ9, ρ8b, setR_same]
      rw [setR_ne (by decide), setR_ne (by decide), Nat.one_mul]
    · by_cases h15 : i.val = 15
      · have : i = 15 := Fin.ext h15; subst this
        simp only [ρ9]
        rw [setR_ne (by decide), setR_same, setR_ne (by decide), h8_15]
      · simp only [ρ9, ρ8b]
        rw [setR_ne h11, setR_ne h15, setR_ne h15, setR_ne h11]
  rw [h9_eq] at s9
  set ρ9' := setR ρ8 11 (ρ8 11 + u * ρ8 14)
  have s10 := zeroReg_spec (w := w) 14 (ρ9' 14) ρ9' pos rfl
  set ρ10 := setR ρ9' 14 0
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5
    (runs_seq s6 (runs_seq s7 (runs_seq s8 (runs_seq s8b (runs_seq s9 s10)))))))))
  simp only [List.nil_append] at hseq
  refine ⟨ρ10,
    fun i hi => by simp only [ρ10, ρ9']; rw [setR_ne (by show i.val ≠ 14; omega), setR_ne (by show i.val ≠ 11; omega), h8_lo i hi],
    fun i hi => by
      by_cases h14 : i.val = 14
      · have : i = 14 := Fin.ext h14; subst this; simp [ρ10, setR_same]
      · simp only [ρ10, ρ9', ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]
        rw [setR_ne h14, setR_ne (by show i.val ≠ 11; omega), setR_ne h14, setR_ne h14,
            setR_ne (by show i.val ≠ 11; omega), setR_ne (by show i.val ≠ 11; omega),
            setR_ne (by show i.val ≠ 10; omega), setR_ne (by show i.val ≠ 10; omega),
            setR_ne (by show i.val ≠ 7; omega), setR_ne (by show i.val ≠ 7; omega), hz i (by omega)],
    by simp only [ρ10, ρ9']; rw [setR_ne (by decide), setR_ne (by decide), h8_7],
    by simp only [ρ10, ρ9', ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]
       rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide),
           setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide),
           setR_ne (by decide), setR_ne (by decide), hz 8 (by decide)],
    by simp only [ρ10, ρ9', ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]
       rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide),
           setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide),
           setR_ne (by decide), setR_ne (by decide), hz 9 (by decide)],
    by simp only [ρ10, ρ9', ρ8, ρ7, ρ6, ρ5, ρ4]
       rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide),
           setR_ne (by decide), setR_ne (by decide), setR_same]
       have h3_7 : ρ3 7 = u := by simp only [ρ3]; rw [setR_ne (by decide), h2_7]
       have h3_10 : ρ3 10 = ρ rXb := by
         simp only [ρ3]; rw [setR_same, h2_lo rXb hXb]
         simp only [ρ2, ρ1]; rw [setR_ne (by decide), setR_ne (by decide), hz 10 (by decide)]; omega
       rw [h3_10, h3_7]; omega,
    by simp only [ρ10, ρ9']
       rw [setR_ne (by decide), setR_same, h8_14]
       have h5_11 : ρ5 11 = ρ rP := by
         simp only [ρ5]; rw [setR_same, h4_lo rP hP]
         simp only [ρ4, ρ3, ρ2, ρ1]
         rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), hz 11 (by decide)]; omega
       have h8_11 : ρ8 11 = ρ rP + ρ rW1 := by
         simp only [ρ8, ρ7, ρ6]
         rw [setR_ne (by decide), setR_ne (by decide), setR_same, h5_11, h5_lo rW1 hW1]; omega
       rw [h8_11],
    by simp only [ρ10, ρ9', ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]
       rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide),
           setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide),
           setR_ne (by decide), setR_ne (by decide), hz 12 (by decide)],
    by simp only [ρ10, ρ9', ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]
       rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide),
           setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide),
           setR_ne (by decide), setR_ne (by decide), hz 13 (by decide)],
    ?_⟩
  have h2r : ρ2 rXb = ρ rXb := h2_lo rXb hXb
  have h3r : ρ3 7 = u := by simp only [ρ3]; rw [setR_ne (by decide), h2_7]
  have h4r : ρ4 rP = ρ rP := h4_lo rP hP
  have h5r : ρ5 rW1 = ρ rW1 := h5_lo rW1 hW1
  have h6r : ρ6 rW1 = ρ rW1 := h6_lo rW1 hW1
  have h8b_14 : ρ8b 14 = stepSize (ρ rW1) := by simp only [ρ8b]; rw [setR_ne (by decide), h8_14]
  have h9_14 : ρ9' 14 = stepSize (ρ rW1) := by simp only [ρ9']; rw [setR_ne (by decide), h8_14]
  rw [h2r, h3r, h4r, h5r, h6r, h8_7, h8b_14, h9_14] at hseq
  have hmul : u * (1 * (16 * stepSize (ρ rW1) + 10) + 10) ≤ u * (100 * m + 120) :=
    Nat.mul_le_mul_left u (by omega)
  exact runs_mono (by omega) hseq

/-- State-preserving reverse `(mulOutG Mb xb w Nr (w + 1) p).reverse` emitter
    (`Stmt 25`, inputs in `0..6`, `ZeroFrom 7`). -/
def emitMulOutWRevAt (rMb rXb rNr rW rW1 rP : Fin 26) : Stmt 25 :=
  .seq (emitMulOutWRevSetup rXb rW rW1 rP)
  (.seq (emitMulLoopRevTail rNr rW1)
  (.seq (addCopies rMb 8 14 1)
  (.seq (addCopies rP 9 14 1)
  (.seq (addCopies 11 13 14 1)
  (.seq (emitMulStepRevEmit rNr rW1)
  (.seq (zeroReg 8)
  (.seq (zeroReg 9)
  (.seq (zeroReg 10)
  (.seq (zeroReg 11)
        (zeroReg 13))))))))))

theorem emitMulOutWRevAt_spec {m : Nat} {w : List OutSym}
    (rMb rXb rNr rW rW1 rP : Fin 26)
    (hMb : rMb.val < 7) (hXb : rXb.val < 7) (hNr : rNr.val < 7)
    (hW : rW.val < 7) (hW1 : rW1.val < 7) (hP : rP.val < 7)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 7 ρ)
    (hWpos : 1 ≤ ρ rW) (hW1eq : ρ rW1 = ρ rW + 1)
    (hMbm : ρ rMb + ρ rW1 ≤ m) (hXbm : ρ rXb + ρ rW ≤ m) (hNrm : ρ rNr + ρ rW1 ≤ m)
    (hPm : ρ rP + mulOutSize (ρ rW1) (ρ rW) ≤ m)
    (hMbP : Out (ρ rMb) (ρ rW1) (ρ rP) (mulOutSize (ρ rW1) (ρ rW)))
    (hXbP : Out (ρ rXb) (ρ rW) (ρ rP) (mulOutSize (ρ rW1) (ρ rW)))
    (hNrP : Out (ρ rNr) (ρ rW1) (ρ rP) (mulOutSize (ρ rW1) (ρ rW))) :
    Runs w (emitMulOutWRevAt rMb rXb rNr rW rW1 rP) ρ pos ρ pos
      (ρ rW * (ρ rW1 * (9312 * m + 1610) + 7500 * m + 4300) + 450 * m + 350)
      (encodeQuantumGates (compile m (mulOutG (ρ rMb) (ρ rXb) (ρ rW) (ρ rNr) (ρ rW1) (ρ rP)).reverse)) := by
  obtain ⟨u, hu⟩ : ∃ u, ρ rW = u + 1 := ⟨ρ rW - 1, by omega⟩
  have hms : mulOutSize (ρ rW1) (u + 1) = ρ rW1 + (u + 1) * stepSize (ρ rW1) := rfl
  have hkmul : (u + 1) * stepSize (ρ rW1) = stepSize (ρ rW1) + u * stepSize (ρ rW1) := by
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
  rw [hu] at hXbm hPm hMbP hXbP hNrP
  obtain ⟨ρ8, h8_lo, h8_z14, h8_7, h8_8, h8_9, h8_10, h8_11, h8_12, h8_13, sSetup⟩ :=
    emitMulOutWRevSetup_spec (m := m) (w := w) rXb rW rW1 rP hXb hW hW1 hP u ρ pos hz hu
      (by rw [hu]; exact hXbm) (by rw [hu]; exact hPm)
  have s9_spec := emitMulLoopRevTail_spec (m := m) (w := w) rNr rW1 hNr hW1
    u (ρ rXb) (ρ rP + ρ rW1) ρ8 pos h8_z14
    (by rw [h8_lo rW1 hW1]; omega) h8_7 h8_8 h8_9 h8_10
    (by rw [h8_lo rW1 hW1]; exact h8_11) h8_12 h8_13
    (by omega) (by rw [h8_lo rNr hNr, h8_lo rW1 hW1]; exact hNrm)
    (by rw [h8_lo rW1 hW1]; omega)
    (by rw [h8_lo rNr hNr, h8_lo rW1 hW1]; unfold Out at hNrP ⊢; omega)
    (by rw [h8_lo rW1 hW1]; unfold Out at hXbP; omega)
  obtain ⟨ρ9, h9_lo, h9_z14, h9_7, h9_8, h9_9, h9_10, h9_11, h9_12, h9_13, s9⟩ := s9_spec
  rw [h8_lo rW1 hW1, h8_lo rNr hNr] at s9
  have h9_lo' : ∀ i : Fin 26, i.val < 7 → ρ9 i = ρ i := fun i hi => (h9_lo i hi).trans (h8_lo i hi)
  have s10 := addCopies_spec (w := w) rMb 8 14 (fin_ne_of_lt7 (by omega) (by decide)) (fin_ne_of_lt7 (by omega) (by decide)) (by decide) 1 ρ9 pos (h9_z14 14 (by decide))
  set ρ10 := setR ρ9 8 (ρ9 8 + 1 * ρ9 rMb)
  have h10_lo : ∀ i : Fin 26, i.val < 7 → ρ10 i = ρ i := fun i hi => (setR_ne (by show i.val ≠ 8; omega)).trans (h9_lo' i hi)
  have s11 := addCopies_spec (w := w) rP 9 14 (fin_ne_of_lt7 (by omega) (by decide)) (fin_ne_of_lt7 (by omega) (by decide)) (by decide) 1 ρ10 pos
    (by simp [ρ10, setR_other, h9_z14 14 (by decide)])
  set ρ11 := setR ρ10 9 (ρ10 9 + 1 * ρ10 rP)
  have h11_lo : ∀ i : Fin 26, i.val < 7 → ρ11 i = ρ i := fun i hi => (setR_ne (by show i.val ≠ 9; omega)).trans (h10_lo i hi)
  have s12 := addCopies_spec (w := w) 11 13 14 (by decide) (by decide) (by decide) 1 ρ11 pos
    (by simp [ρ11, ρ10, setR_other, h9_z14 14 (by decide)])
  set ρ12 := setR ρ11 13 (ρ11 13 + 1 * ρ11 11)
  have h12_lo : ∀ i : Fin 26, i.val < 7 → ρ12 i = ρ i := fun i hi => (setR_ne (by show i.val ≠ 13; omega)).trans (h11_lo i hi)
  have h12_z14 : ZeroFrom 14 ρ12 := fun i hi => by
    simp only [ρ12, ρ11, ρ10]
    rw [setR_ne (by show i.val ≠ 13; omega), setR_ne (by show i.val ≠ 9; omega), setR_ne (by show i.val ≠ 8; omega)]
    exact h9_z14 i hi
  have h12_8 : ρ12 8 = ρ rMb := by
    simp only [ρ12, ρ11, ρ10]
    rw [setR_ne (by decide), setR_ne (by decide), setR_same, h9_8, h9_lo' rMb hMb]; omega
  have h12_9 : ρ12 9 = ρ rP := by
    simp only [ρ12, ρ11]
    rw [setR_ne (by decide), setR_same, h10_lo rP hP]
    simp only [ρ10]; rw [setR_ne (by decide), h9_9]; omega
  have h12_10 : ρ12 10 = ρ rXb := by
    simp only [ρ12, ρ11, ρ10]
    rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), h9_10]
  have h12_11 : ρ12 11 = ρ rP + ρ rW1 := by
    simp only [ρ12, ρ11, ρ10]
    rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), h9_11]
  have h12_13 : ρ12 13 = ρ rP + ρ rW1 := by
    simp only [ρ12]
    rw [setR_same]
    have h11_13 : ρ11 13 = 0 := by simp only [ρ11, ρ10]; rw [setR_ne (by decide), setR_ne (by decide), h9_13]
    have h11_11 : ρ11 11 = ρ rP + ρ rW1 := by simp only [ρ11, ρ10]; rw [setR_ne (by decide), setR_ne (by decide), h9_11]
    rw [h11_13, h11_11]; omega
  have h12_12 : ρ12 12 = 0 := by
    simp only [ρ12, ρ11, ρ10]
    rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), h9_12]
  have s13 := emitMulStepRevEmit_spec (m := m) (w := w) rNr rW1 hNr hW1 ρ12 pos h12_z14 h12_12
    (by rw [h12_lo rW1 hW1]; omega)
    (by rw [h12_8, h12_lo rW1 hW1]; exact hMbm)
    (by rw [h12_9, h12_lo rW1 hW1]; omega)
    (by rw [h12_10]; omega)
    (by rw [h12_lo rNr hNr, h12_lo rW1 hW1]; exact hNrm)
    (by rw [h12_13, h12_lo rW1 hW1]; omega)
    (by rw [h12_8, h12_13, h12_lo rW1 hW1]; unfold Out at hMbP ⊢; omega)
    (by rw [h12_9, h12_13, h12_lo rW1 hW1]; unfold Out; left; omega)
    (by rw [h12_lo rNr hNr, h12_13, h12_lo rW1 hW1]; unfold Out at hNrP ⊢; omega)
    (by rw [h12_10, h12_13, h12_lo rW1 hW1]; have := stepSize_closed (ρ rW1); unfold Out at hXbP; exact hXbP.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
  rw [h12_lo rNr hNr, h12_lo rW1 hW1, h12_8, h12_9, h12_10, h12_13] at s13
  have s14 := zeroReg_spec (w := w) 8 (ρ12 8) ρ12 pos rfl
  set ρ14 := setR ρ12 8 0
  have s15 := zeroReg_spec (w := w) 9 (ρ14 9) ρ14 pos rfl
  set ρ15 := setR ρ14 9 0
  have s16 := zeroReg_spec (w := w) 10 (ρ15 10) ρ15 pos rfl
  set ρ16 := setR ρ15 10 0
  have s17 := zeroReg_spec (w := w) 11 (ρ16 11) ρ16 pos rfl
  set ρ17 := setR ρ16 11 0
  have s18 := zeroReg_spec (w := w) 13 (ρ17 13) ρ17 pos rfl
  set ρ18 := setR ρ17 13 0
  have hfin : ρ18 = ρ := by
    funext i
    by_cases hi : i.val < 7
    · simp only [ρ18, ρ17, ρ16, ρ15, ρ14]
      rw [setR_ne (by show i.val ≠ 13; omega), setR_ne (by show i.val ≠ 11; omega),
          setR_ne (by show i.val ≠ 10; omega), setR_ne (by show i.val ≠ 9; omega),
          setR_ne (by show i.val ≠ 8; omega), h12_lo i hi]
    · by_cases hi14 : 14 ≤ i.val
      · simp only [ρ18, ρ17, ρ16, ρ15, ρ14]
        rw [setR_ne (by show i.val ≠ 13; omega), setR_ne (by show i.val ≠ 11; omega),
            setR_ne (by show i.val ≠ 10; omega), setR_ne (by show i.val ≠ 9; omega),
            setR_ne (by show i.val ≠ 8; omega), h12_z14 i hi14, hz i (by omega)]
      · have : i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 ∨ i.val = 11 ∨ i.val = 12 ∨ i.val = 13 := by omega
        rcases this with h | h | h | h | h | h | h <;>
        · rw [hz i (by omega)]
          simp only [ρ18, ρ17, ρ16, ρ15, ρ14]
          first
          | (have : i = 7 := Fin.ext h; subst this
             simp only [ρ12, ρ11, ρ10]
             rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide),
                 setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), h9_7])
          | (have : i = 8 := Fin.ext h; subst this; rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_same])
          | (have : i = 9 := Fin.ext h; subst this; rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_same])
          | (have : i = 10 := Fin.ext h; subst this; rw [setR_ne (by decide), setR_ne (by decide), setR_same])
          | (have : i = 11 := Fin.ext h; subst this; rw [setR_ne (by decide), setR_same])
          | (have : i = 12 := Fin.ext h; subst this
             simp only [ρ12, ρ11, ρ10]
             rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide),
                 setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), h9_12])
          | (have : i = 13 := Fin.ext h; subst this; rw [setR_same])
  have hseq := runs_seq sSetup (runs_seq s9 (runs_seq s10 (runs_seq s11 (runs_seq s12
    (runs_seq s13 (runs_seq s14 (runs_seq s15 (runs_seq s16 (runs_seq s17 s18)))))))))
  simp only [List.nil_append, List.append_nil] at hseq
  rw [hfin] at hseq
  have hout :
      encodeQuantumGates (compile m (mulLoopG (ρ rNr) (ρ rW1)
        (ρ rP + ρ rW1 + 12 * ρ rW1 + 4)
        (ρ rP + ρ rW1 + 6 * ρ rW1 + 2) (ρ rXb + 1) u (ρ rP + ρ rW1 + stepSize (ρ rW1))).reverse) ++
      encodeQuantumGates (compile m (ccopyG (ρ rXb) (ρ rMb) (ρ rP + ρ rW1) (ρ rW1) ++
        modaddG (ρ rP) (ρ rP + ρ rW1) (ρ rNr) (ρ rW1) (ρ rP + ρ rW1 + ρ rW1) ++
        modaddG (ρ rMb) (ρ rMb) (ρ rNr) (ρ rW1) (ρ rP + ρ rW1 + ρ rW1 + modaddSize (ρ rW1))).reverse) =
      encodeQuantumGates (compile m (mulOutG (ρ rMb) (ρ rXb) (ρ rW) (ρ rNr) (ρ rW1) (ρ rP)).reverse) := by
    rw [hu]
    have hunf : mulOutG (ρ rMb) (ρ rXb) (u + 1) (ρ rNr) (ρ rW1) (ρ rP) =
        ccopyG (ρ rXb) (ρ rMb) (ρ rP + ρ rW1) (ρ rW1) ++
        modaddG (ρ rP) (ρ rP + ρ rW1) (ρ rNr) (ρ rW1) (ρ rP + ρ rW1 + ρ rW1) ++
        modaddG (ρ rMb) (ρ rMb) (ρ rNr) (ρ rW1) (ρ rP + ρ rW1 + ρ rW1 + modaddSize (ρ rW1)) ++
        mulLoopG (ρ rNr) (ρ rW1)
          (ρ rP + ρ rW1 + ρ rW1 + modaddSize (ρ rW1) + 5 * ρ rW1 + 2)
          (ρ rP + ρ rW1 + ρ rW1 + 5 * ρ rW1 + 2) (ρ rXb + 1) u (ρ rP + ρ rW1 + stepSize (ρ rW1)) := rfl
    rw [hunf]
    have h1 : ρ rP + ρ rW1 + 12 * ρ rW1 + 4 = ρ rP + ρ rW1 + ρ rW1 + modaddSize (ρ rW1) + 5 * ρ rW1 + 2 := by
      unfold modaddSize; omega
    have h2 : ρ rP + ρ rW1 + 6 * ρ rW1 + 2 = ρ rP + ρ rW1 + ρ rW1 + 5 * ρ rW1 + 2 := by omega
    rw [h1, h2]
    simp only [List.reverse_append, encodeQuantumGates_compile_append, List.append_assoc]
  rw [hout] at hseq
  have h9r : ρ9 rMb = ρ rMb := h9_lo' rMb hMb
  have h10r : ρ10 rP = ρ rP := h10_lo rP hP
  have h11r : ρ11 11 = ρ rP + ρ rW1 := by simp only [ρ11, ρ10]; rw [setR_ne (by decide), setR_ne (by decide), h9_11]
  have h14_9 : ρ14 9 = ρ rP := by simp only [ρ14]; rw [setR_ne (by decide), h12_9]
  have h15_10 : ρ15 10 = ρ rXb := by simp only [ρ15, ρ14]; rw [setR_ne (by decide), setR_ne (by decide), h12_10]
  have h16_11 : ρ16 11 = ρ rP + ρ rW1 := by simp only [ρ16, ρ15, ρ14]; rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), h12_11]
  have h17_13 : ρ17 13 = ρ rP + ρ rW1 := by simp only [ρ17, ρ16, ρ15, ρ14]; rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), h12_13]
  rw [h9r, h10r, h11r, h12_8, h14_9, h15_10, h16_11, h17_13] at hseq
  rw [hu] at hseq ⊢
  have hstep :
      u * (100 * m + 120) +
      u * (ρ rW1 * (9312 * m + 1610) + 7200 * m + 4100) +
      (ρ rW1 * (9312 * m + 1610) + 7200 * m + 4100) ≤
      (u + 1) * (ρ rW1 * (9312 * m + 1610) + 7500 * m + 4300) := by
    have h1 : u * (100 * m + 120) + u * (ρ rW1 * (9312 * m + 1610) + 7200 * m + 4100) =
        u * ((100 * m + 120) + (ρ rW1 * (9312 * m + 1610) + 7200 * m + 4100)) := by rw [← Nat.mul_add]
    have h2 : u * ((100 * m + 120) + (ρ rW1 * (9312 * m + 1610) + 7200 * m + 4100)) ≤
        u * (ρ rW1 * (9312 * m + 1610) + 7500 * m + 4300) :=
      Nat.mul_le_mul_left u (by omega)
    rw [Nat.add_mul, Nat.one_mul]; omega
  exact runs_mono (by omega) hseq

/-! ## Part 1b: `emitSelGAt/Rev`, `emitInvOutAt/Rev`, `emitSetMGAt/Rev` (`Stmt 25`) -/

/-- State-preserving forward `selG z u t r n` (`Stmt 25`, inputs `< 14`, `ZeroFrom 14`). -/
def emitSelGAt (rZ rU rT rR rN : Fin 26) : Stmt 25 :=
  .seq (emitCCopyAt rZ rU rR rN)
  (.seq (emitXOff rZ 0)
  (.seq (emitCCopyAt rZ rT rR rN)
        (emitXOff rZ 0)))

theorem emitSelGAt_spec {m : Nat} {w : List OutSym} (rZ rU rT rR rN : Fin 26)
    (hZ : rZ.val < 14) (hU : rU.val < 14) (hT : rT.val < 14) (hR : rR.val < 14) (hN : rN.val < 14)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ)
    (hzm : ρ rZ < m) (hum : ρ rU + ρ rN ≤ m) (htm : ρ rT + ρ rN ≤ m) (hrm : ρ rR + ρ rN ≤ m)
    (hzr : ρ rZ < ρ rR ∨ ρ rR + ρ rN ≤ ρ rZ) (hur : ρ rU ≠ ρ rR) (htr : ρ rT ≠ ρ rR) :
    Runs w (emitSelGAt rZ rU rT rR rN) ρ pos ρ pos
      (ρ rN * (576 * m + 72) + 600 * m + 400)
      (encodeQuantumGates (compile m (selG (ρ rZ) (ρ rU) (ρ rT) (ρ rR) (ρ rN)))) := by
  have s1 := emitCCopyAt_spec (m := m) (w := w) rZ rU rR rN hZ hU hR hN ρ pos hz hzm hum hrm hzr hur
  have s2 := emitXOff_spec (m := m) (w := w) rZ hZ 0 ρ pos hz (by omega)
  have s3 := emitCCopyAt_spec (m := m) (w := w) rZ rT rR rN hZ hT hR hN ρ pos hz hzm htm hrm hzr htr
  have s4 := emitXOff_spec (m := m) (w := w) rZ hZ 0 ρ pos hz (by omega)
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 s4))
  simp only [Nat.add_zero] at hseq
  have hout :
      encodeQuantumGates (compile m (ccopyG (ρ rZ) (ρ rU) (ρ rR) (ρ rN))) ++
      (encodeQuantumGates (compile m [AG.x (ρ rZ)]) ++
       (encodeQuantumGates (compile m (ccopyG (ρ rZ) (ρ rT) (ρ rR) (ρ rN))) ++
        encodeQuantumGates (compile m [AG.x (ρ rZ)]))) =
      encodeQuantumGates (compile m (selG (ρ rZ) (ρ rU) (ρ rT) (ρ rR) (ρ rN))) := by
    unfold selG
    simp only [encodeQuantumGates_compile_append, List.append_assoc]
  rw [hout] at hseq
  have hmul : ρ rN * (288 * m + 36) + ρ rN * (288 * m + 36) = ρ rN * (576 * m + 72) := by
    rw [← Nat.mul_add]; congr 1; omega
  exact runs_mono (by omega) hseq

/-- State-preserving reverse `(selG z u t r n).reverse` (`Stmt 25`, inputs `< 14`, `ZeroFrom 14`). -/
def emitSelGRevAt (rZ rU rT rR rN : Fin 26) : Stmt 25 :=
  .seq (emitXOff rZ 0)
  (.seq (emitCCopyRevAt rZ rT rR rN)
  (.seq (emitXOff rZ 0)
        (emitCCopyRevAt rZ rU rR rN)))

theorem emitSelGRevAt_spec {m : Nat} {w : List OutSym} (rZ rU rT rR rN : Fin 26)
    (hZ : rZ.val < 14) (hU : rU.val < 14) (hT : rT.val < 14) (hR : rR.val < 14) (hN : rN.val < 14)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ)
    (hzm : ρ rZ < m) (hum : ρ rU + ρ rN ≤ m) (htm : ρ rT + ρ rN ≤ m) (hrm : ρ rR + ρ rN ≤ m)
    (hzr : ρ rZ < ρ rR ∨ ρ rR + ρ rN ≤ ρ rZ) (hur : ρ rU ≠ ρ rR) (htr : ρ rT ≠ ρ rR) :
    Runs w (emitSelGRevAt rZ rU rT rR rN) ρ pos ρ pos
      (ρ rN * (576 * m + 120) + 700 * m + 500)
      (encodeQuantumGates (compile m (selG (ρ rZ) (ρ rU) (ρ rT) (ρ rR) (ρ rN)).reverse)) := by
  have s1 := emitXOff_spec (m := m) (w := w) rZ hZ 0 ρ pos hz (by omega)
  have s2 := emitCCopyRevAt_spec (m := m) (w := w) rZ rT rR rN hZ hT hR hN ρ pos hz hzm htm hrm hzr htr
  have s3 := emitXOff_spec (m := m) (w := w) rZ hZ 0 ρ pos hz (by omega)
  have s4 := emitCCopyRevAt_spec (m := m) (w := w) rZ rU rR rN hZ hU hR hN ρ pos hz hzm hum hrm hzr hur
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 s4))
  simp only [Nat.add_zero] at hseq
  have hout :
      encodeQuantumGates (compile m [AG.x (ρ rZ)]) ++
      (encodeQuantumGates (compile m (ccopyG (ρ rZ) (ρ rT) (ρ rR) (ρ rN)).reverse) ++
       (encodeQuantumGates (compile m [AG.x (ρ rZ)]) ++
        encodeQuantumGates (compile m (ccopyG (ρ rZ) (ρ rU) (ρ rR) (ρ rN)).reverse))) =
      encodeQuantumGates (compile m (selG (ρ rZ) (ρ rU) (ρ rT) (ρ rR) (ρ rN)).reverse) := by
    unfold selG
    simp only [List.reverse_append, List.reverse_singleton, encodeQuantumGates_compile_append, List.append_assoc]
  rw [hout] at hseq
  have hmul : ρ rN * (288 * m + 50) + ρ rN * (288 * m + 50) ≤ ρ rN * (576 * m + 120) := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
  exact runs_mono (by omega) hseq

/-- State-preserving forward `invOutG Nr Ub Pw Tb w p` (`Stmt 25`, inputs `< 7`, `ZeroFrom 7`,
    with `ρ rW1 = w + 1`). -/
def emitInvOutAt (rNr rUb rPw rTb rW1 rP : Fin 26) : Stmt 25 :=
  .seq (addCopies rP 7 14 1)
  (.seq (addCopies rW1 7 14 2)
  (.seq (.inc 7)
  (.seq (emitGeqAt rNr rUb rW1 rP)
  (.seq (emitSelGAt rPw 7 rUb rTb rW1)
        (zeroReg 7)))))

theorem emitInvOutAt_spec {m : Nat} {w : List OutSym}
    (rNr rUb rPw rTb rW1 rP : Fin 26)
    (hNr : rNr.val < 7) (hUb : rUb.val < 7) (hPw : rPw.val < 7)
    (hTb : rTb.val < 7) (hW1 : rW1.val < 7) (hP : rP.val < 7)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 7 ρ) (hW1pos : 1 ≤ ρ rW1)
    (hNrm : ρ rNr + ρ rW1 ≤ m) (hUbm : ρ rUb + ρ rW1 ≤ m)
    (hPwm : ρ rPw < m) (hTbm : ρ rTb + ρ rW1 ≤ m)
    (hPm : ρ rP + geqSize (ρ rW1) ≤ m)
    (hUbP : ρ rUb ≠ ρ rP)
    (hNrP : Out (ρ rNr) (ρ rW1) (ρ rP) (geqSize (ρ rW1)))
    (hPwTb : ρ rPw < ρ rTb ∨ ρ rTb + ρ rW1 ≤ ρ rPw)
    (hDiffTb : ρ rP + 2 * ρ rW1 + 1 ≠ ρ rTb) (hUbTb : ρ rUb ≠ ρ rTb) :
    Runs w (emitInvOutAt rNr rUb rPw rTb rW1 rP) ρ pos ρ pos
      (ρ rW1 * (2688 * m + 460) + 1350 * m + 1000)
      (encodeQuantumGates (compile m (invOutG (ρ rNr) (ρ rUb) (ρ rPw) (ρ rTb) (ρ rW1 - 1) (ρ rP)))) := by
  have hW1eq : ρ rW1 - 1 + 1 = ρ rW1 := by omega
  have hgs : geqSize (ρ rW1) = 3 * ρ rW1 + 1 := rfl
  have s1 := addCopies_spec (w := w) rP 7 14 (fin_ne_of_lt7 hP (by decide)) (fin_ne_of_lt7 hP (by decide)) (by decide) 1 ρ pos (hz 14 (by decide))
  set ρ1 := setR ρ 7 (ρ 7 + 1 * ρ rP)
  have h1_lo : ∀ i : Fin 26, i.val < 7 → ρ1 i = ρ i := fun i hi => setR_ne (by show i.val ≠ 7; omega)
  have s2 := addCopies_spec (w := w) rW1 7 14 (fin_ne_of_lt7 hW1 (by decide)) (fin_ne_of_lt7 hW1 (by decide)) (by decide) 2 ρ1 pos
    (by simp [ρ1, setR_other, hz 14 (by decide)])
  set ρ2 := setR ρ1 7 (ρ1 7 + 2 * ρ1 rW1)
  have h2_lo : ∀ i : Fin 26, i.val < 7 → ρ2 i = ρ i := fun i hi => (setR_ne (by show i.val ≠ 7; omega)).trans (h1_lo i hi)
  have s3 := runs_inc (w := w) 7 ρ2 pos
  set ρ3 := setR ρ2 7 (ρ2 7 + 1)
  have h3_lo : ∀ i : Fin 26, i.val < 7 → ρ3 i = ρ i := fun i hi => (setR_ne (by show i.val ≠ 7; omega)).trans (h2_lo i hi)
  have h3_7 : ρ3 7 = ρ rP + 2 * ρ rW1 + 1 := by
    have h1_7 : ρ1 7 = ρ rP := by simp only [ρ1, setR_same, hz 7 (by decide)]; omega
    have h2_7 : ρ2 7 = ρ rP + 2 * ρ rW1 := by simp only [ρ2, setR_same, h1_7, h1_lo rW1 hW1]
    simp only [ρ3, setR_same, h2_7]
  have h3_z14 : ZeroFrom 14 ρ3 := fun i hi => by
    simp only [ρ3, ρ2, ρ1]
    rw [setR_ne (by show i.val ≠ 7; omega), setR_ne (by show i.val ≠ 7; omega), setR_ne (by show i.val ≠ 7; omega)]
    exact hz i (by omega)
  have s4 := emitGeqAt_spec (m := m) (w := w) rNr rUb rW1 rP
    (by omega) (by omega) (by omega) (by omega) ρ3 pos h3_z14
    (by rw [h3_lo rNr hNr, h3_lo rW1 hW1]; exact hNrm)
    (by rw [h3_lo rUb hUb, h3_lo rW1 hW1]; exact hUbm)
    (by rw [h3_lo rP hP, h3_lo rW1 hW1]; exact hPm)
    (by rw [h3_lo rW1 hW1]; exact hW1pos)
    (by rw [h3_lo rUb hUb, h3_lo rP hP]; exact hUbP)
    (by rw [h3_lo rNr hNr, h3_lo rW1 hW1, h3_lo rP hP]; exact hNrP)
  rw [h3_lo rNr hNr, h3_lo rUb hUb, h3_lo rW1 hW1, h3_lo rP hP] at s4
  have s5 := emitSelGAt_spec (m := m) (w := w) rPw 7 rUb rTb rW1
    (by omega) (by decide) (by omega) (by omega) (by omega) ρ3 pos h3_z14
    (by rw [h3_lo rPw hPw]; exact hPwm)
    (by rw [h3_7, h3_lo rW1 hW1]; omega)
    (by rw [h3_lo rUb hUb, h3_lo rW1 hW1]; exact hUbm)
    (by rw [h3_lo rTb hTb, h3_lo rW1 hW1]; exact hTbm)
    (by rw [h3_lo rPw hPw, h3_lo rTb hTb, h3_lo rW1 hW1]; exact hPwTb)
    (by rw [h3_7, h3_lo rTb hTb]; exact hDiffTb)
    (by rw [h3_lo rUb hUb, h3_lo rTb hTb]; exact hUbTb)
  rw [h3_lo rPw hPw, h3_7, h3_lo rUb hUb, h3_lo rTb hTb, h3_lo rW1 hW1] at s5
  have s6 := zeroReg_spec (w := w) 7 (ρ3 7) ρ3 pos rfl
  set ρ6 := setR ρ3 7 0
  have hfin : ρ6 = ρ := by
    funext i
    by_cases h7 : i.val = 7
    · have : i = 7 := Fin.ext h7; subst this; simp [ρ6, setR_same, hz 7 (by decide)]
    · simp only [ρ6, ρ3, ρ2, ρ1]; rw [setR_ne h7, setR_ne h7, setR_ne h7, setR_ne h7]
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 s6))))
  simp only [List.nil_append, List.append_nil] at hseq
  rw [hfin, h1_lo rW1 hW1, h3_7] at hseq
  have hout :
      encodeQuantumGates (compile m (geqG (ρ rNr) (ρ rUb) (ρ rW1) (ρ rP))) ++
      encodeQuantumGates (compile m (selG (ρ rPw) (ρ rP + 2 * ρ rW1 + 1) (ρ rUb) (ρ rTb) (ρ rW1))) =
      encodeQuantumGates (compile m (invOutG (ρ rNr) (ρ rUb) (ρ rPw) (ρ rTb) (ρ rW1 - 1) (ρ rP))) := by
    unfold invOutG; rw [hW1eq, encodeQuantumGates_compile_append]
  rw [hout] at hseq
  have hmul : ρ rW1 * (2112 * m + 370) + ρ rW1 * (576 * m + 72) ≤ ρ rW1 * (2688 * m + 460) := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
  exact runs_mono (by omega) hseq

/-- State-preserving reverse `(invOutG Nr Ub Pw Tb w p).reverse` (`Stmt 25`, inputs `< 7`, `ZeroFrom 7`,
    with `ρ rW1 = w + 1`). -/
def emitInvOutRevAt (rNr rUb rPw rTb rW1 rP : Fin 26) : Stmt 25 :=
  .seq (addCopies rP 7 14 1)
  (.seq (addCopies rW1 7 14 2)
  (.seq (.inc 7)
  (.seq (emitSelGRevAt rPw 7 rUb rTb rW1)
  (.seq (emitGeqRevAt rNr rUb rW1 rP)
        (zeroReg 7)))))

theorem emitInvOutRevAt_spec {m : Nat} {w : List OutSym}
    (rNr rUb rPw rTb rW1 rP : Fin 26)
    (hNr : rNr.val < 7) (hUb : rUb.val < 7) (hPw : rPw.val < 7)
    (hTb : rTb.val < 7) (hW1 : rW1.val < 7) (hP : rP.val < 7)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 7 ρ) (hW1pos : 1 ≤ ρ rW1)
    (hNrm : ρ rNr + ρ rW1 ≤ m) (hUbm : ρ rUb + ρ rW1 ≤ m)
    (hPwm : ρ rPw < m) (hTbm : ρ rTb + ρ rW1 ≤ m)
    (hPm : ρ rP + geqSize (ρ rW1) ≤ m)
    (hUbP : ρ rUb ≠ ρ rP)
    (hNrP : Out (ρ rNr) (ρ rW1) (ρ rP) (geqSize (ρ rW1)))
    (hPwTb : ρ rPw < ρ rTb ∨ ρ rTb + ρ rW1 ≤ ρ rPw)
    (hDiffTb : ρ rP + 2 * ρ rW1 + 1 ≠ ρ rTb) (hUbTb : ρ rUb ≠ ρ rTb) :
    Runs w (emitInvOutRevAt rNr rUb rPw rTb rW1 rP) ρ pos ρ pos
      (ρ rW1 * (2688 * m + 520) + 1600 * m + 1200)
      (encodeQuantumGates (compile m (invOutG (ρ rNr) (ρ rUb) (ρ rPw) (ρ rTb) (ρ rW1 - 1) (ρ rP)).reverse)) := by
  have hW1eq : ρ rW1 - 1 + 1 = ρ rW1 := by omega
  have hgs : geqSize (ρ rW1) = 3 * ρ rW1 + 1 := rfl
  have s1 := addCopies_spec (w := w) rP 7 14 (fin_ne_of_lt7 hP (by decide)) (fin_ne_of_lt7 hP (by decide)) (by decide) 1 ρ pos (hz 14 (by decide))
  set ρ1 := setR ρ 7 (ρ 7 + 1 * ρ rP)
  have h1_lo : ∀ i : Fin 26, i.val < 7 → ρ1 i = ρ i := fun i hi => setR_ne (by show i.val ≠ 7; omega)
  have s2 := addCopies_spec (w := w) rW1 7 14 (fin_ne_of_lt7 hW1 (by decide)) (fin_ne_of_lt7 hW1 (by decide)) (by decide) 2 ρ1 pos
    (by simp [ρ1, setR_other, hz 14 (by decide)])
  set ρ2 := setR ρ1 7 (ρ1 7 + 2 * ρ1 rW1)
  have h2_lo : ∀ i : Fin 26, i.val < 7 → ρ2 i = ρ i := fun i hi => (setR_ne (by show i.val ≠ 7; omega)).trans (h1_lo i hi)
  have s3 := runs_inc (w := w) 7 ρ2 pos
  set ρ3 := setR ρ2 7 (ρ2 7 + 1)
  have h3_lo : ∀ i : Fin 26, i.val < 7 → ρ3 i = ρ i := fun i hi => (setR_ne (by show i.val ≠ 7; omega)).trans (h2_lo i hi)
  have h3_7 : ρ3 7 = ρ rP + 2 * ρ rW1 + 1 := by
    have h1_7 : ρ1 7 = ρ rP := by simp only [ρ1, setR_same, hz 7 (by decide)]; omega
    have h2_7 : ρ2 7 = ρ rP + 2 * ρ rW1 := by simp only [ρ2, setR_same, h1_7, h1_lo rW1 hW1]
    simp only [ρ3, setR_same, h2_7]
  have h3_z14 : ZeroFrom 14 ρ3 := fun i hi => by
    simp only [ρ3, ρ2, ρ1]
    rw [setR_ne (by show i.val ≠ 7; omega), setR_ne (by show i.val ≠ 7; omega), setR_ne (by show i.val ≠ 7; omega)]
    exact hz i (by omega)
  have s4 := emitSelGRevAt_spec (m := m) (w := w) rPw 7 rUb rTb rW1
    (by omega) (by decide) (by omega) (by omega) (by omega) ρ3 pos h3_z14
    (by rw [h3_lo rPw hPw]; exact hPwm)
    (by rw [h3_7, h3_lo rW1 hW1]; omega)
    (by rw [h3_lo rUb hUb, h3_lo rW1 hW1]; exact hUbm)
    (by rw [h3_lo rTb hTb, h3_lo rW1 hW1]; exact hTbm)
    (by rw [h3_lo rPw hPw, h3_lo rTb hTb, h3_lo rW1 hW1]; exact hPwTb)
    (by rw [h3_7, h3_lo rTb hTb]; exact hDiffTb)
    (by rw [h3_lo rUb hUb, h3_lo rTb hTb]; exact hUbTb)
  rw [h3_lo rPw hPw, h3_7, h3_lo rUb hUb, h3_lo rTb hTb, h3_lo rW1 hW1] at s4
  have s5 := emitGeqRevAt_spec (m := m) (w := w) rNr rUb rW1 rP
    (by omega) (by omega) (by omega) (by omega) ρ3 pos h3_z14
    (by rw [h3_lo rNr hNr, h3_lo rW1 hW1]; exact hNrm)
    (by rw [h3_lo rUb hUb, h3_lo rW1 hW1]; exact hUbm)
    (by rw [h3_lo rP hP, h3_lo rW1 hW1]; exact hPm)
    (by rw [h3_lo rW1 hW1]; exact hW1pos)
    (by rw [h3_lo rUb hUb, h3_lo rP hP]; exact hUbP)
    (by rw [h3_lo rNr hNr, h3_lo rW1 hW1, h3_lo rP hP]; exact hNrP)
  rw [h3_lo rNr hNr, h3_lo rUb hUb, h3_lo rW1 hW1, h3_lo rP hP] at s5
  have s6 := zeroReg_spec (w := w) 7 (ρ3 7) ρ3 pos rfl
  set ρ6 := setR ρ3 7 0
  have hfin : ρ6 = ρ := by
    funext i
    by_cases h7 : i.val = 7
    · have : i = 7 := Fin.ext h7; subst this; simp [ρ6, setR_same, hz 7 (by decide)]
    · simp only [ρ6, ρ3, ρ2, ρ1]; rw [setR_ne h7, setR_ne h7, setR_ne h7, setR_ne h7]
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 s6))))
  simp only [List.nil_append, List.append_nil] at hseq
  rw [hfin, h1_lo rW1 hW1, h3_7] at hseq
  have hout :
      encodeQuantumGates (compile m (selG (ρ rPw) (ρ rP + 2 * ρ rW1 + 1) (ρ rUb) (ρ rTb) (ρ rW1)).reverse) ++
      encodeQuantumGates (compile m (geqG (ρ rNr) (ρ rUb) (ρ rW1) (ρ rP)).reverse) =
      encodeQuantumGates (compile m (invOutG (ρ rNr) (ρ rUb) (ρ rPw) (ρ rTb) (ρ rW1 - 1) (ρ rP)).reverse) := by
    unfold invOutG; rw [hW1eq, List.reverse_append, encodeQuantumGates_compile_append]
  rw [hout] at hseq
  have hmul : ρ rW1 * (576 * m + 120) + ρ rW1 * (2112 * m + 380) ≤ ρ rW1 * (2688 * m + 520) := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
  exact runs_mono (by omega) hseq

/-- State-preserving forward `setMG q Cr Mb n` (`Stmt 25`, inputs `< 14`, `ZeroFrom 14`). -/
def emitSetMGAt (rQ rCr rMb rN : Fin 26) : Stmt 25 :=
  .seq (emitCCopyAt rQ rCr rMb rN)
  (.seq (emitXOff rQ 0)
  (.seq (emitCXOff rQ rMb 0 0)
        (emitXOff rQ 0)))

theorem emitSetMGAt_spec {m : Nat} {w : List OutSym} (rQ rCr rMb rN : Fin 26)
    (hQ : rQ.val < 14) (hCr : rCr.val < 14) (hMb : rMb.val < 14) (hN : rN.val < 14)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ)
    (hqm : ρ rQ < m) (hcrm : ρ rCr + ρ rN ≤ m) (hmbm : ρ rMb + ρ rN ≤ m) (hNpos : 1 ≤ ρ rN)
    (hqmb : ρ rQ < ρ rMb ∨ ρ rMb + ρ rN ≤ ρ rQ) (hcrmb : ρ rCr ≠ ρ rMb) :
    Runs w (emitSetMGAt rQ rCr rMb rN) ρ pos ρ pos
      (ρ rN * (288 * m + 36) + 900 * m + 500)
      (encodeQuantumGates (compile m (setMG (ρ rQ) (ρ rCr) (ρ rMb) (ρ rN)))) := by
  have s1 := emitCCopyAt_spec (m := m) (w := w) rQ rCr rMb rN hQ hCr hMb hN ρ pos hz hqm hcrm hmbm hqmb hcrmb
  have s2 := emitXOff_spec (m := m) (w := w) rQ hQ 0 ρ pos hz (by omega)
  have s3 := emitCXOff_spec (m := m) (w := w) rQ rMb hQ hMb 0 0 ρ pos hz (by omega) (by omega) (by omega)
  have s4 := emitXOff_spec (m := m) (w := w) rQ hQ 0 ρ pos hz (by omega)
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 s4))
  simp only [Nat.add_zero] at hseq
  have hout :
      encodeQuantumGates (compile m (ccopyG (ρ rQ) (ρ rCr) (ρ rMb) (ρ rN))) ++
      (encodeQuantumGates (compile m [AG.x (ρ rQ)]) ++
       (encodeQuantumGates (compile m [AG.cx (ρ rQ) (ρ rMb)]) ++
        encodeQuantumGates (compile m [AG.x (ρ rQ)]))) =
      encodeQuantumGates (compile m (setMG (ρ rQ) (ρ rCr) (ρ rMb) (ρ rN))) := by
    unfold setMG
    have h3 : [AG.x (ρ rQ), AG.cx (ρ rQ) (ρ rMb), AG.x (ρ rQ)] =
        [AG.x (ρ rQ)] ++ [AG.cx (ρ rQ) (ρ rMb)] ++ [AG.x (ρ rQ)] := rfl
    rw [h3]; simp only [encodeQuantumGates_compile_append, List.append_assoc]
  rw [hout] at hseq
  exact runs_mono (by omega) hseq

/-- State-preserving reverse `(setMG q Cr Mb n).reverse` (`Stmt 25`, inputs `< 14`, `ZeroFrom 14`). -/
def emitSetMGRevAt (rQ rCr rMb rN : Fin 26) : Stmt 25 :=
  .seq (emitXOff rQ 0)
  (.seq (emitCXOff rQ rMb 0 0)
  (.seq (emitXOff rQ 0)
        (emitCCopyRevAt rQ rCr rMb rN)))

theorem emitSetMGRevAt_spec {m : Nat} {w : List OutSym} (rQ rCr rMb rN : Fin 26)
    (hQ : rQ.val < 14) (hCr : rCr.val < 14) (hMb : rMb.val < 14) (hN : rN.val < 14)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 14 ρ)
    (hqm : ρ rQ < m) (hcrm : ρ rCr + ρ rN ≤ m) (hmbm : ρ rMb + ρ rN ≤ m) (hNpos : 1 ≤ ρ rN)
    (hqmb : ρ rQ < ρ rMb ∨ ρ rMb + ρ rN ≤ ρ rQ) (hcrmb : ρ rCr ≠ ρ rMb) :
    Runs w (emitSetMGRevAt rQ rCr rMb rN) ρ pos ρ pos
      (ρ rN * (288 * m + 60) + 900 * m + 550)
      (encodeQuantumGates (compile m (setMG (ρ rQ) (ρ rCr) (ρ rMb) (ρ rN)).reverse)) := by
  have s1 := emitXOff_spec (m := m) (w := w) rQ hQ 0 ρ pos hz (by omega)
  have s2 := emitCXOff_spec (m := m) (w := w) rQ rMb hQ hMb 0 0 ρ pos hz (by omega) (by omega) (by omega)
  have s3 := emitXOff_spec (m := m) (w := w) rQ hQ 0 ρ pos hz (by omega)
  have s4 := emitCCopyRevAt_spec (m := m) (w := w) rQ rCr rMb rN hQ hCr hMb hN ρ pos hz hqm hcrm hmbm hqmb hcrmb
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 s4))
  simp only [Nat.add_zero] at hseq
  have hout :
      encodeQuantumGates (compile m [AG.x (ρ rQ)]) ++
      (encodeQuantumGates (compile m [AG.cx (ρ rQ) (ρ rMb)]) ++
       (encodeQuantumGates (compile m [AG.x (ρ rQ)]) ++
        encodeQuantumGates (compile m (ccopyG (ρ rQ) (ρ rCr) (ρ rMb) (ρ rN)).reverse))) =
      encodeQuantumGates (compile m (setMG (ρ rQ) (ρ rCr) (ρ rMb) (ρ rN)).reverse) := by
    unfold setMG
    have h3 : [AG.x (ρ rQ), AG.cx (ρ rQ) (ρ rMb), AG.x (ρ rQ)] =
        [AG.x (ρ rQ)] ++ [AG.cx (ρ rQ) (ρ rMb)] ++ [AG.x (ρ rQ)] := rfl
    rw [h3]; simp only [List.reverse_append, List.reverse_singleton, encodeQuantumGates_compile_append, List.append_assoc]
  rw [hout] at hseq
  have hmul : ρ rN * (288 * m + 50) ≤ ρ rN * (288 * m + 60) := Nat.mul_le_mul_left _ (by omega)
  exact runs_mono (by omega) hseq

/-! ## Part 2: `sqG`, `powA`, `powCleanG` and reverses (`Stmt 37`) -/

def ZeroLt {k : Nat} (n : Nat) (ρ : Regs k) : Prop :=
  ∀ i : Fin (k + 1), i.val < n → ρ i = 0

def lift25_37 (s : Stmt 25) : Stmt 37 := liftStmt (by decide : 25 ≤ 37) s

private theorem liftReg_val {k1 k2 : Nat} (h : k1 ≤ k2) (r : Fin (k1 + 1)) :
    (liftReg h r).val = r.val := rfl

private theorem fin38_ne_of_lt_ge {a b : Fin 38} (h1 : a.val < 26) (h2 : 26 ≤ b.val) : a ≠ b :=
  Fin.ne_of_val_ne (by omega)

/-- Copy `(rMb, rXb, rNr, rW, rW1, rP)` (all `≥ 26`) into `0..5`, run `lift25_37 (emitMulOutWAt 0 1 2 3 4 5)`,
    and zero `0..5`. Preserves ALL registers `0..37` when `ZeroLt 26 ρ`. -/
def emitMulOutW37 (rMb rXb rNr rW rW1 rP : Fin 38) : Stmt 37 :=
  .seq (addCopies rMb 0 6 1)
  (.seq (addCopies rXb 1 6 1)
  (.seq (addCopies rNr 2 6 1)
  (.seq (addCopies rW 3 6 1)
  (.seq (addCopies rW1 4 6 1)
  (.seq (addCopies rP 5 6 1)
  (.seq (lift25_37 (emitMulOutWAt 0 1 2 3 4 5))
  (.seq (zeroReg 0)
  (.seq (zeroReg 1)
  (.seq (zeroReg 2)
  (.seq (zeroReg 3)
  (.seq (zeroReg 4)
        (zeroReg 5))))))))))))

theorem emitMulOutW37_spec {m : Nat} {w : List OutSym}
    (rMb rXb rNr rW rW1 rP : Fin 38)
    (hMb : 26 ≤ rMb.val) (hXb : 26 ≤ rXb.val) (hNr : 26 ≤ rNr.val)
    (hW : 26 ≤ rW.val) (hW1 : 26 ≤ rW1.val) (hP : 26 ≤ rP.val)
    (ρ : Regs 37) (pos : Nat) (hz : ZeroLt 26 ρ)
    (hWpos : 1 ≤ ρ rW) (hW1eq : ρ rW1 = ρ rW + 1)
    (hMbm : ρ rMb + ρ rW1 ≤ m) (hXbm : ρ rXb + ρ rW ≤ m) (hNrm : ρ rNr + ρ rW1 ≤ m)
    (hPm : ρ rP + mulOutSize (ρ rW1) (ρ rW) ≤ m)
    (hMbP : Out (ρ rMb) (ρ rW1) (ρ rP) (mulOutSize (ρ rW1) (ρ rW)))
    (hXbP : Out (ρ rXb) (ρ rW) (ρ rP) (mulOutSize (ρ rW1) (ρ rW)))
    (hNrP : Out (ρ rNr) (ρ rW1) (ρ rP) (mulOutSize (ρ rW1) (ρ rW))) :
    Runs w (emitMulOutW37 rMb rXb rNr rW rW1 rP) ρ pos ρ pos
      (ρ rW * (ρ rW1 * (9312 * m + 1556) + 7100 * m + 4000) + 300 * m + 200)
      (encodeQuantumGates (compile m (mulOutG (ρ rMb) (ρ rXb) (ρ rW) (ρ rNr) (ρ rW1) (ρ rP)))) := by
  have s1 := addCopies_spec (w := w) rMb 0 6 (Fin.ne_of_val_ne (by show rMb.val ≠ 0; omega))
    (Fin.ne_of_val_ne (by show rMb.val ≠ 6; omega)) (by decide) 1 ρ pos (hz 6 (by decide))
  set ρ1 := setR ρ 0 (ρ 0 + 1 * ρ rMb)
  have h1_hi : ∀ i : Fin 38, 26 ≤ i.val → ρ1 i = ρ i := fun i hi => setR_ne (by show i.val ≠ 0; omega)
  have s2 := addCopies_spec (w := w) rXb 1 6 (Fin.ne_of_val_ne (by show rXb.val ≠ 1; omega))
    (Fin.ne_of_val_ne (by show rXb.val ≠ 6; omega)) (by decide) 1 ρ1 pos
    (by simp only [ρ1]; rw [setR_ne (by decide), hz 6 (by decide)])
  set ρ2 := setR ρ1 1 (ρ1 1 + 1 * ρ1 rXb)
  have h2_hi : ∀ i : Fin 38, 26 ≤ i.val → ρ2 i = ρ i := fun i hi => (setR_ne (by show i.val ≠ 1; omega)).trans (h1_hi i hi)
  have s3 := addCopies_spec (w := w) rNr 2 6 (Fin.ne_of_val_ne (by show rNr.val ≠ 2; omega))
    (Fin.ne_of_val_ne (by show rNr.val ≠ 6; omega)) (by decide) 1 ρ2 pos
    (by simp only [ρ2, ρ1]; rw [setR_ne (by decide), setR_ne (by decide), hz 6 (by decide)])
  set ρ3 := setR ρ2 2 (ρ2 2 + 1 * ρ2 rNr)
  have h3_hi : ∀ i : Fin 38, 26 ≤ i.val → ρ3 i = ρ i := fun i hi => (setR_ne (by show i.val ≠ 2; omega)).trans (h2_hi i hi)
  have s4 := addCopies_spec (w := w) rW 3 6 (Fin.ne_of_val_ne (by show rW.val ≠ 3; omega))
    (Fin.ne_of_val_ne (by show rW.val ≠ 6; omega)) (by decide) 1 ρ3 pos
    (by simp only [ρ3, ρ2, ρ1]; rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), hz 6 (by decide)])
  set ρ4 := setR ρ3 3 (ρ3 3 + 1 * ρ3 rW)
  have h4_hi : ∀ i : Fin 38, 26 ≤ i.val → ρ4 i = ρ i := fun i hi => (setR_ne (by show i.val ≠ 3; omega)).trans (h3_hi i hi)
  have s5 := addCopies_spec (w := w) rW1 4 6 (Fin.ne_of_val_ne (by show rW1.val ≠ 4; omega))
    (Fin.ne_of_val_ne (by show rW1.val ≠ 6; omega)) (by decide) 1 ρ4 pos
    (by simp only [ρ4, ρ3, ρ2, ρ1]; rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), hz 6 (by decide)])
  set ρ5 := setR ρ4 4 (ρ4 4 + 1 * ρ4 rW1)
  have h5_hi : ∀ i : Fin 38, 26 ≤ i.val → ρ5 i = ρ i := fun i hi => (setR_ne (by show i.val ≠ 4; omega)).trans (h4_hi i hi)
  have s6 := addCopies_spec (w := w) rP 5 6 (Fin.ne_of_val_ne (by show rP.val ≠ 5; omega))
    (Fin.ne_of_val_ne (by show rP.val ≠ 6; omega)) (by decide) 1 ρ5 pos
    (by simp only [ρ5, ρ4, ρ3, ρ2, ρ1]; rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), hz 6 (by decide)])
  set ρ6 := setR ρ5 5 (ρ5 5 + 1 * ρ5 rP)
  have h6_0 : ρ6 0 = ρ rMb := by
    simp only [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]
    rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_same, hz 0 (by decide)]; omega
  have h6_1 : ρ6 1 = ρ rXb := by
    simp only [ρ6, ρ5, ρ4, ρ3, ρ2]
    rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_same, h1_hi rXb hXb]
    simp only [ρ1]; rw [setR_ne (by decide), hz 1 (by decide)]; omega
  have h6_2 : ρ6 2 = ρ rNr := by
    simp only [ρ6, ρ5, ρ4, ρ3]
    rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_same, h2_hi rNr hNr]
    simp only [ρ2, ρ1]; rw [setR_ne (by decide), setR_ne (by decide), hz 2 (by decide)]; omega
  have h6_3 : ρ6 3 = ρ rW := by
    simp only [ρ6, ρ5, ρ4]
    rw [setR_ne (by decide), setR_ne (by decide), setR_same, h3_hi rW hW]
    simp only [ρ3, ρ2, ρ1]; rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), hz 3 (by decide)]; omega
  have h6_4 : ρ6 4 = ρ rW1 := by
    simp only [ρ6, ρ5]
    rw [setR_ne (by decide), setR_same, h4_hi rW1 hW1]
    simp only [ρ4, ρ3, ρ2, ρ1]; rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), hz 4 (by decide)]; omega
  have h6_5 : ρ6 5 = ρ rP := by
    simp only [ρ6]; rw [setR_same, h5_hi rP hP]
    simp only [ρ5, ρ4, ρ3, ρ2, ρ1]
    rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), hz 5 (by decide)]; omega
  have h6_z7 : ZeroFrom 7 (fun i : Fin 26 => ρ6 (liftReg (by decide : 25 ≤ 37) i)) := fun i hi => by
    simp only [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]
    rw [setR_ne (by show i.val ≠ 5; omega), setR_ne (by show i.val ≠ 4; omega),
        setR_ne (by show i.val ≠ 3; omega), setR_ne (by show i.val ≠ 2; omega),
        setR_ne (by show i.val ≠ 1; omega), setR_ne (by show i.val ≠ 0; omega)]
    exact hz (liftReg (by decide : 25 ≤ 37) i) (by show i.val < 26; exact i.isLt)
  have s7_inner := emitMulOutWAt_spec (m := m) (w := w) 0 1 2 3 4 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun i : Fin 26 => ρ6 (liftReg (by decide : 25 ≤ 37) i)) pos h6_z7
    (by show 1 ≤ ρ6 3; rw [h6_3]; exact hWpos)
    (by show ρ6 4 = ρ6 3 + 1; rw [h6_4, h6_3]; exact hW1eq)
    (by show ρ6 0 + ρ6 4 ≤ m; rw [h6_0, h6_4]; exact hMbm)
    (by show ρ6 1 + ρ6 3 ≤ m; rw [h6_1, h6_3]; exact hXbm)
    (by show ρ6 2 + ρ6 4 ≤ m; rw [h6_2, h6_4]; exact hNrm)
    (by show ρ6 5 + mulOutSize (ρ6 4) (ρ6 3) ≤ m; rw [h6_5, h6_4, h6_3]; exact hPm)
    (by show Out (ρ6 0) (ρ6 4) (ρ6 5) (mulOutSize (ρ6 4) (ρ6 3)); rw [h6_0, h6_4, h6_5, h6_3]; exact hMbP)
    (by show Out (ρ6 1) (ρ6 3) (ρ6 5) (mulOutSize (ρ6 4) (ρ6 3)); rw [h6_1, h6_3, h6_5, h6_4]; exact hXbP)
    (by show Out (ρ6 2) (ρ6 4) (ρ6 5) (mulOutSize (ρ6 4) (ρ6 3)); rw [h6_2, h6_4, h6_5, h6_3]; exact hNrP)
  have s7 := runs_liftStmt_preserve (by decide : 25 ≤ 37) s7_inner
  change Runs w (lift25_37 (emitMulOutWAt 0 1 2 3 4 5)) ρ6 pos ρ6 pos
    (ρ6 3 * (ρ6 4 * (9312 * m + 1556) + 7100 * m + 4000) + 150 * m + 100)
    (encodeQuantumGates (compile m (mulOutG (ρ6 0) (ρ6 1) (ρ6 3) (ρ6 2) (ρ6 4) (ρ6 5)))) at s7
  rw [h6_0, h6_1, h6_2, h6_3, h6_4, h6_5] at s7
  have s8 := zeroReg_spec (w := w) 0 (ρ6 0) ρ6 pos rfl
  set ρ8 := setR ρ6 0 0
  have s9 := zeroReg_spec (w := w) 1 (ρ8 1) ρ8 pos rfl
  set ρ9 := setR ρ8 1 0
  have s10 := zeroReg_spec (w := w) 2 (ρ9 2) ρ9 pos rfl
  set ρ10 := setR ρ9 2 0
  have s11 := zeroReg_spec (w := w) 3 (ρ10 3) ρ10 pos rfl
  set ρ11 := setR ρ10 3 0
  have s12 := zeroReg_spec (w := w) 4 (ρ11 4) ρ11 pos rfl
  set ρ12 := setR ρ11 4 0
  have s13 := zeroReg_spec (w := w) 5 (ρ12 5) ρ12 pos rfl
  set ρ13 := setR ρ12 5 0
  have hfin : ρ13 = ρ := by
    funext i
    by_cases hi : i.val < 6
    · have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 := by omega
      rcases this with h | h | h | h | h | h <;>
      · rw [hz i (by omega)]; simp only [ρ13, ρ12, ρ11, ρ10, ρ9, ρ8]
        first
        | (have : i = 0 := Fin.ext h; subst this; rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_same])
        | (have : i = 1 := Fin.ext h; subst this; rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_same])
        | (have : i = 2 := Fin.ext h; subst this; rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_same])
        | (have : i = 3 := Fin.ext h; subst this; rw [setR_ne (by decide), setR_ne (by decide), setR_same])
        | (have : i = 4 := Fin.ext h; subst this; rw [setR_ne (by decide), setR_same])
        | (have : i = 5 := Fin.ext h; subst this; rw [setR_same])
    · simp only [ρ13, ρ12, ρ11, ρ10, ρ9, ρ8, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]
      rw [setR_ne (by show i.val ≠ 5; omega), setR_ne (by show i.val ≠ 4; omega),
          setR_ne (by show i.val ≠ 3; omega), setR_ne (by show i.val ≠ 2; omega),
          setR_ne (by show i.val ≠ 1; omega), setR_ne (by show i.val ≠ 0; omega),
          setR_ne (by show i.val ≠ 5; omega), setR_ne (by show i.val ≠ 4; omega),
          setR_ne (by show i.val ≠ 3; omega), setR_ne (by show i.val ≠ 2; omega),
          setR_ne (by show i.val ≠ 1; omega), setR_ne (by show i.val ≠ 0; omega)]
  have h8_1 : ρ8 1 = ρ rXb := by simp only [ρ8]; rw [setR_ne (by decide), h6_1]
  have h9_2 : ρ9 2 = ρ rNr := by simp only [ρ9, ρ8]; rw [setR_ne (by decide), setR_ne (by decide), h6_2]
  have h10_3 : ρ10 3 = ρ rW := by simp only [ρ10, ρ9, ρ8]; rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), h6_3]
  have h11_4 : ρ11 4 = ρ rW1 := by simp only [ρ11, ρ10, ρ9, ρ8]; rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), h6_4]
  have h12_5 : ρ12 5 = ρ rP := by simp only [ρ12, ρ11, ρ10, ρ9, ρ8]; rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), h6_5]
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6
    (runs_seq s7 (runs_seq s8 (runs_seq s9 (runs_seq s10 (runs_seq s11 (runs_seq s12 s13)))))))))))
  simp only [List.nil_append, List.append_nil] at hseq
  rw [hfin, h1_hi rXb hXb, h2_hi rNr hNr, h3_hi rW hW, h4_hi rW1 hW1, h5_hi rP hP,
      h6_0, h8_1, h9_2, h10_3, h11_4, h12_5] at hseq
  exact runs_mono (by omega) hseq

/-- Reverse counterpart of `emitMulOutW37`: emits `(mulOutG Mb xb w Nr (w + 1) p).reverse`. -/
def emitMulOutWRev37 (rMb rXb rNr rW rW1 rP : Fin 38) : Stmt 37 :=
  .seq (addCopies rMb 0 6 1)
  (.seq (addCopies rXb 1 6 1)
  (.seq (addCopies rNr 2 6 1)
  (.seq (addCopies rW 3 6 1)
  (.seq (addCopies rW1 4 6 1)
  (.seq (addCopies rP 5 6 1)
  (.seq (lift25_37 (emitMulOutWRevAt 0 1 2 3 4 5))
  (.seq (zeroReg 0)
  (.seq (zeroReg 1)
  (.seq (zeroReg 2)
  (.seq (zeroReg 3)
  (.seq (zeroReg 4)
        (zeroReg 5))))))))))))

theorem emitMulOutWRev37_spec {m : Nat} {w : List OutSym}
    (rMb rXb rNr rW rW1 rP : Fin 38)
    (hMb : 26 ≤ rMb.val) (hXb : 26 ≤ rXb.val) (hNr : 26 ≤ rNr.val)
    (hW : 26 ≤ rW.val) (hW1 : 26 ≤ rW1.val) (hP : 26 ≤ rP.val)
    (ρ : Regs 37) (pos : Nat) (hz : ZeroLt 26 ρ)
    (hWpos : 1 ≤ ρ rW) (hW1eq : ρ rW1 = ρ rW + 1)
    (hMbm : ρ rMb + ρ rW1 ≤ m) (hXbm : ρ rXb + ρ rW ≤ m) (hNrm : ρ rNr + ρ rW1 ≤ m)
    (hPm : ρ rP + mulOutSize (ρ rW1) (ρ rW) ≤ m)
    (hMbP : Out (ρ rMb) (ρ rW1) (ρ rP) (mulOutSize (ρ rW1) (ρ rW)))
    (hXbP : Out (ρ rXb) (ρ rW) (ρ rP) (mulOutSize (ρ rW1) (ρ rW)))
    (hNrP : Out (ρ rNr) (ρ rW1) (ρ rP) (mulOutSize (ρ rW1) (ρ rW))) :
    Runs w (emitMulOutWRev37 rMb rXb rNr rW rW1 rP) ρ pos ρ pos
      (ρ rW * (ρ rW1 * (9312 * m + 1610) + 7500 * m + 4300) + 600 * m + 450)
      (encodeQuantumGates (compile m (mulOutG (ρ rMb) (ρ rXb) (ρ rW) (ρ rNr) (ρ rW1) (ρ rP)).reverse)) := by
  have s1 := addCopies_spec (w := w) rMb 0 6 (Fin.ne_of_val_ne (by show rMb.val ≠ 0; omega))
    (Fin.ne_of_val_ne (by show rMb.val ≠ 6; omega)) (by decide) 1 ρ pos (hz 6 (by decide))
  set ρ1 := setR ρ 0 (ρ 0 + 1 * ρ rMb)
  have h1_hi : ∀ i : Fin 38, 26 ≤ i.val → ρ1 i = ρ i := fun i hi => setR_ne (by show i.val ≠ 0; omega)
  have s2 := addCopies_spec (w := w) rXb 1 6 (Fin.ne_of_val_ne (by show rXb.val ≠ 1; omega))
    (Fin.ne_of_val_ne (by show rXb.val ≠ 6; omega)) (by decide) 1 ρ1 pos
    (by simp only [ρ1]; rw [setR_ne (by decide), hz 6 (by decide)])
  set ρ2 := setR ρ1 1 (ρ1 1 + 1 * ρ1 rXb)
  have h2_hi : ∀ i : Fin 38, 26 ≤ i.val → ρ2 i = ρ i := fun i hi => (setR_ne (by show i.val ≠ 1; omega)).trans (h1_hi i hi)
  have s3 := addCopies_spec (w := w) rNr 2 6 (Fin.ne_of_val_ne (by show rNr.val ≠ 2; omega))
    (Fin.ne_of_val_ne (by show rNr.val ≠ 6; omega)) (by decide) 1 ρ2 pos
    (by simp only [ρ2, ρ1]; rw [setR_ne (by decide), setR_ne (by decide), hz 6 (by decide)])
  set ρ3 := setR ρ2 2 (ρ2 2 + 1 * ρ2 rNr)
  have h3_hi : ∀ i : Fin 38, 26 ≤ i.val → ρ3 i = ρ i := fun i hi => (setR_ne (by show i.val ≠ 2; omega)).trans (h2_hi i hi)
  have s4 := addCopies_spec (w := w) rW 3 6 (Fin.ne_of_val_ne (by show rW.val ≠ 3; omega))
    (Fin.ne_of_val_ne (by show rW.val ≠ 6; omega)) (by decide) 1 ρ3 pos
    (by simp only [ρ3, ρ2, ρ1]; rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), hz 6 (by decide)])
  set ρ4 := setR ρ3 3 (ρ3 3 + 1 * ρ3 rW)
  have h4_hi : ∀ i : Fin 38, 26 ≤ i.val → ρ4 i = ρ i := fun i hi => (setR_ne (by show i.val ≠ 3; omega)).trans (h3_hi i hi)
  have s5 := addCopies_spec (w := w) rW1 4 6 (Fin.ne_of_val_ne (by show rW1.val ≠ 4; omega))
    (Fin.ne_of_val_ne (by show rW1.val ≠ 6; omega)) (by decide) 1 ρ4 pos
    (by simp only [ρ4, ρ3, ρ2, ρ1]; rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), hz 6 (by decide)])
  set ρ5 := setR ρ4 4 (ρ4 4 + 1 * ρ4 rW1)
  have h5_hi : ∀ i : Fin 38, 26 ≤ i.val → ρ5 i = ρ i := fun i hi => (setR_ne (by show i.val ≠ 4; omega)).trans (h4_hi i hi)
  have s6 := addCopies_spec (w := w) rP 5 6 (Fin.ne_of_val_ne (by show rP.val ≠ 5; omega))
    (Fin.ne_of_val_ne (by show rP.val ≠ 6; omega)) (by decide) 1 ρ5 pos
    (by simp only [ρ5, ρ4, ρ3, ρ2, ρ1]; rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), hz 6 (by decide)])
  set ρ6 := setR ρ5 5 (ρ5 5 + 1 * ρ5 rP)
  have h6_0 : ρ6 0 = ρ rMb := by
    simp only [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]
    rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_same, hz 0 (by decide)]; omega
  have h6_1 : ρ6 1 = ρ rXb := by
    simp only [ρ6, ρ5, ρ4, ρ3, ρ2]
    rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_same, h1_hi rXb hXb]
    simp only [ρ1]; rw [setR_ne (by decide), hz 1 (by decide)]; omega
  have h6_2 : ρ6 2 = ρ rNr := by
    simp only [ρ6, ρ5, ρ4, ρ3]
    rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_same, h2_hi rNr hNr]
    simp only [ρ2, ρ1]; rw [setR_ne (by decide), setR_ne (by decide), hz 2 (by decide)]; omega
  have h6_3 : ρ6 3 = ρ rW := by
    simp only [ρ6, ρ5, ρ4]
    rw [setR_ne (by decide), setR_ne (by decide), setR_same, h3_hi rW hW]
    simp only [ρ3, ρ2, ρ1]; rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), hz 3 (by decide)]; omega
  have h6_4 : ρ6 4 = ρ rW1 := by
    simp only [ρ6, ρ5]
    rw [setR_ne (by decide), setR_same, h4_hi rW1 hW1]
    simp only [ρ4, ρ3, ρ2, ρ1]; rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), hz 4 (by decide)]; omega
  have h6_5 : ρ6 5 = ρ rP := by
    simp only [ρ6]; rw [setR_same, h5_hi rP hP]
    simp only [ρ5, ρ4, ρ3, ρ2, ρ1]
    rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), hz 5 (by decide)]; omega
  have h6_z7 : ZeroFrom 7 (fun i : Fin 26 => ρ6 (liftReg (by decide : 25 ≤ 37) i)) := fun i hi => by
    simp only [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]
    rw [setR_ne (by show i.val ≠ 5; omega), setR_ne (by show i.val ≠ 4; omega),
        setR_ne (by show i.val ≠ 3; omega), setR_ne (by show i.val ≠ 2; omega),
        setR_ne (by show i.val ≠ 1; omega), setR_ne (by show i.val ≠ 0; omega)]
    exact hz (liftReg (by decide : 25 ≤ 37) i) (by show i.val < 26; exact i.isLt)
  have s7_inner := emitMulOutWRevAt_spec (m := m) (w := w) 0 1 2 3 4 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun i : Fin 26 => ρ6 (liftReg (by decide : 25 ≤ 37) i)) pos h6_z7
    (by show 1 ≤ ρ6 3; rw [h6_3]; exact hWpos)
    (by show ρ6 4 = ρ6 3 + 1; rw [h6_4, h6_3]; exact hW1eq)
    (by show ρ6 0 + ρ6 4 ≤ m; rw [h6_0, h6_4]; exact hMbm)
    (by show ρ6 1 + ρ6 3 ≤ m; rw [h6_1, h6_3]; exact hXbm)
    (by show ρ6 2 + ρ6 4 ≤ m; rw [h6_2, h6_4]; exact hNrm)
    (by show ρ6 5 + mulOutSize (ρ6 4) (ρ6 3) ≤ m; rw [h6_5, h6_4, h6_3]; exact hPm)
    (by show Out (ρ6 0) (ρ6 4) (ρ6 5) (mulOutSize (ρ6 4) (ρ6 3)); rw [h6_0, h6_4, h6_5, h6_3]; exact hMbP)
    (by show Out (ρ6 1) (ρ6 3) (ρ6 5) (mulOutSize (ρ6 4) (ρ6 3)); rw [h6_1, h6_3, h6_5, h6_4]; exact hXbP)
    (by show Out (ρ6 2) (ρ6 4) (ρ6 5) (mulOutSize (ρ6 4) (ρ6 3)); rw [h6_2, h6_4, h6_5, h6_3]; exact hNrP)
  have s7 := runs_liftStmt_preserve (by decide : 25 ≤ 37) s7_inner
  change Runs w (lift25_37 (emitMulOutWRevAt 0 1 2 3 4 5)) ρ6 pos ρ6 pos
    (ρ6 3 * (ρ6 4 * (9312 * m + 1610) + 7500 * m + 4300) + 450 * m + 350)
    (encodeQuantumGates (compile m (mulOutG (ρ6 0) (ρ6 1) (ρ6 3) (ρ6 2) (ρ6 4) (ρ6 5)).reverse)) at s7
  rw [h6_0, h6_1, h6_2, h6_3, h6_4, h6_5] at s7
  have s8 := zeroReg_spec (w := w) 0 (ρ6 0) ρ6 pos rfl
  set ρ8 := setR ρ6 0 0
  have s9 := zeroReg_spec (w := w) 1 (ρ8 1) ρ8 pos rfl
  set ρ9 := setR ρ8 1 0
  have s10 := zeroReg_spec (w := w) 2 (ρ9 2) ρ9 pos rfl
  set ρ10 := setR ρ9 2 0
  have s11 := zeroReg_spec (w := w) 3 (ρ10 3) ρ10 pos rfl
  set ρ11 := setR ρ10 3 0
  have s12 := zeroReg_spec (w := w) 4 (ρ11 4) ρ11 pos rfl
  set ρ12 := setR ρ11 4 0
  have s13 := zeroReg_spec (w := w) 5 (ρ12 5) ρ12 pos rfl
  set ρ13 := setR ρ12 5 0
  have hfin : ρ13 = ρ := by
    funext i
    by_cases hi : i.val < 6
    · have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 := by omega
      rcases this with h | h | h | h | h | h <;>
      · rw [hz i (by omega)]; simp only [ρ13, ρ12, ρ11, ρ10, ρ9, ρ8]
        first
        | (have : i = 0 := Fin.ext h; subst this; rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_same])
        | (have : i = 1 := Fin.ext h; subst this; rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_same])
        | (have : i = 2 := Fin.ext h; subst this; rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_same])
        | (have : i = 3 := Fin.ext h; subst this; rw [setR_ne (by decide), setR_ne (by decide), setR_same])
        | (have : i = 4 := Fin.ext h; subst this; rw [setR_ne (by decide), setR_same])
        | (have : i = 5 := Fin.ext h; subst this; rw [setR_same])
    · simp only [ρ13, ρ12, ρ11, ρ10, ρ9, ρ8, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]
      rw [setR_ne (by show i.val ≠ 5; omega), setR_ne (by show i.val ≠ 4; omega),
          setR_ne (by show i.val ≠ 3; omega), setR_ne (by show i.val ≠ 2; omega),
          setR_ne (by show i.val ≠ 1; omega), setR_ne (by show i.val ≠ 0; omega),
          setR_ne (by show i.val ≠ 5; omega), setR_ne (by show i.val ≠ 4; omega),
          setR_ne (by show i.val ≠ 3; omega), setR_ne (by show i.val ≠ 2; omega),
          setR_ne (by show i.val ≠ 1; omega), setR_ne (by show i.val ≠ 0; omega)]
  have h8_1 : ρ8 1 = ρ rXb := by simp only [ρ8]; rw [setR_ne (by decide), h6_1]
  have h9_2 : ρ9 2 = ρ rNr := by simp only [ρ9, ρ8]; rw [setR_ne (by decide), setR_ne (by decide), h6_2]
  have h10_3 : ρ10 3 = ρ rW := by simp only [ρ10, ρ9, ρ8]; rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), h6_3]
  have h11_4 : ρ11 4 = ρ rW1 := by simp only [ρ11, ρ10, ρ9, ρ8]; rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), h6_4]
  have h12_5 : ρ12 5 = ρ rP := by simp only [ρ12, ρ11, ρ10, ρ9, ρ8]; rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), h6_5]
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6
    (runs_seq s7 (runs_seq s8 (runs_seq s9 (runs_seq s10 (runs_seq s11 (runs_seq s12 s13)))))))))))
  simp only [List.nil_append, List.append_nil] at hseq
  rw [hfin, h1_hi rXb hXb, h2_hi rNr hNr, h3_hi rW hW, h4_hi rW1 hW1, h5_hi rP hP,
      h6_0, h8_1, h9_2, h10_3, h11_4, h12_5] at hseq
  exact runs_mono (by omega) hseq

/-- State-preserving `[AG.x (ρ rT)]` in `Stmt 37` (`26 ≤ rT`, `ZeroLt 26 ρ`). -/
def emitX37 (rT : Fin 38) : Stmt 37 :=
  .seq (addCopies rT 0 1 1)
  (.seq (lift25_37 (emitXOff 0 0))
        (zeroReg 0))

theorem emitX37_spec {m : Nat} {w : List OutSym} (rT : Fin 38) (hT : 26 ≤ rT.val)
    (ρ : Regs 37) (pos : Nat) (hz : ZeroLt 26 ρ) (htm : ρ rT < m) :
    Runs w (emitX37 rT) ρ pos ρ pos (220 * m + 160)
      (encodeQuantumGates (compile m [AG.x (ρ rT)])) := by
  have s1 := addCopies_spec (w := w) rT 0 1 (Fin.ne_of_val_ne (by show rT.val ≠ 0; omega))
    (Fin.ne_of_val_ne (by show rT.val ≠ 1; omega)) (by decide) 1 ρ pos (hz 1 (by decide))
  set ρ1 := setR ρ 0 (ρ 0 + 1 * ρ rT)
  have h1_0 : ρ1 0 = ρ rT := by simp only [ρ1, setR_same, hz 0 (by decide)]; omega
  have h1_z14 : ZeroFrom 14 (fun i : Fin 26 => ρ1 (liftReg (by decide : 25 ≤ 37) i)) := fun i hi => by
    simp only [ρ1]; rw [setR_ne (by show i.val ≠ 0; omega)]
    exact hz (liftReg (by decide : 25 ≤ 37) i) (by show i.val < 26; exact i.isLt)
  have s2_in := emitXOff_spec (m := m) (w := w) 0 (by decide) 0
    (fun i : Fin 26 => ρ1 (liftReg (by decide : 25 ≤ 37) i)) pos h1_z14
    (by show ρ1 0 + 0 < m; rw [h1_0]; omega)
  have s2 := runs_liftStmt_preserve (by decide : 25 ≤ 37) s2_in
  change Runs w (lift25_37 (emitXOff 0 0)) ρ1 pos ρ1 pos _ (encodeQuantumGates (compile m [AG.x (ρ1 0 + 0)])) at s2
  rw [h1_0, Nat.add_zero] at s2
  have s3 := zeroReg_spec (w := w) 0 (ρ1 0) ρ1 pos rfl
  set ρ3 := setR ρ1 0 0
  have hfin : ρ3 = ρ := by
    funext i; by_cases h0 : i.val = 0
    · have : i = 0 := Fin.ext h0; subst this; simp [ρ3, setR_same, hz 0 (by decide)]
    · simp only [ρ3, ρ1]; rw [setR_ne h0, setR_ne h0]
  have hseq := runs_seq s1 (runs_seq s2 s3)
  simp only [List.nil_append, List.append_nil] at hseq
  rw [hfin, h1_0] at hseq
  exact runs_mono (by omega) hseq

/-- State-preserving `copyG (ρ rS) (ρ rD) (ρ rCnt)` in `Stmt 37` (`26 ≤ rS, rD, rCnt`, `ZeroLt 26 ρ`). -/
def emitCopy37 (rS rD rCnt : Fin 38) : Stmt 37 :=
  .seq (addCopies rS 0 3 1)
  (.seq (addCopies rD 1 3 1)
  (.seq (addCopies rCnt 2 3 1)
  (.seq (lift25_37 (emitCopyAt 0 1 2))
  (.seq (zeroReg 0)
  (.seq (zeroReg 1)
        (zeroReg 2))))))

theorem emitCopy37_spec {m : Nat} {w : List OutSym} (rS rD rCnt : Fin 38)
    (hS : 26 ≤ rS.val) (hD : 26 ≤ rD.val) (hC : 26 ≤ rCnt.val)
    (ρ : Regs 37) (pos : Nat) (hz : ZeroLt 26 ρ)
    (hsm : ρ rS + ρ rCnt ≤ m) (hdm : ρ rD + ρ rCnt ≤ m) (hsd : ρ rS ≠ ρ rD) :
    Runs w (emitCopy37 rS rD rCnt) ρ pos ρ pos (ρ rCnt * (192 * m + 27) + 180 * m + 120)
      (encodeQuantumGates (compile m (copyG (ρ rS) (ρ rD) (ρ rCnt)))) := by
  have s1 := addCopies_spec (w := w) rS 0 3 (Fin.ne_of_val_ne (by show rS.val ≠ 0; omega))
    (Fin.ne_of_val_ne (by show rS.val ≠ 3; omega)) (by decide) 1 ρ pos (hz 3 (by decide))
  set ρ1 := setR ρ 0 (ρ 0 + 1 * ρ rS)
  have h1_hi : ∀ i : Fin 38, 26 ≤ i.val → ρ1 i = ρ i := fun i hi => setR_ne (by show i.val ≠ 0; omega)
  have s2 := addCopies_spec (w := w) rD 1 3 (Fin.ne_of_val_ne (by show rD.val ≠ 1; omega))
    (Fin.ne_of_val_ne (by show rD.val ≠ 3; omega)) (by decide) 1 ρ1 pos
    (by simp only [ρ1]; rw [setR_ne (by decide), hz 3 (by decide)])
  set ρ2 := setR ρ1 1 (ρ1 1 + 1 * ρ1 rD)
  have h2_hi : ∀ i : Fin 38, 26 ≤ i.val → ρ2 i = ρ i := fun i hi => (setR_ne (by show i.val ≠ 1; omega)).trans (h1_hi i hi)
  have s3 := addCopies_spec (w := w) rCnt 2 3 (Fin.ne_of_val_ne (by show rCnt.val ≠ 2; omega))
    (Fin.ne_of_val_ne (by show rCnt.val ≠ 3; omega)) (by decide) 1 ρ2 pos
    (by simp only [ρ2, ρ1]; rw [setR_ne (by decide), setR_ne (by decide), hz 3 (by decide)])
  set ρ3 := setR ρ2 2 (ρ2 2 + 1 * ρ2 rCnt)
  have h3_0 : ρ3 0 = ρ rS := by simp only [ρ3, ρ2, ρ1]; rw [setR_ne (by decide), setR_ne (by decide), setR_same, hz 0 (by decide)]; omega
  have h3_1 : ρ3 1 = ρ rD := by simp only [ρ3, ρ2]; rw [setR_ne (by decide), setR_same, h1_hi rD hD]; simp only [ρ1]; rw [setR_ne (by decide), hz 1 (by decide)]; omega
  have h3_2 : ρ3 2 = ρ rCnt := by simp only [ρ3]; rw [setR_same, h2_hi rCnt hC]; simp only [ρ2, ρ1]; rw [setR_ne (by decide), setR_ne (by decide), hz 2 (by decide)]; omega
  have h3_z14 : ZeroFrom 14 (fun i : Fin 26 => ρ3 (liftReg (by decide : 25 ≤ 37) i)) := fun i hi => by
    simp only [ρ3, ρ2, ρ1]
    rw [setR_ne (by show i.val ≠ 2; omega), setR_ne (by show i.val ≠ 1; omega), setR_ne (by show i.val ≠ 0; omega)]
    exact hz (liftReg (by decide : 25 ≤ 37) i) (by show i.val < 26; exact i.isLt)
  have s4_in := emitCopyAt_spec (m := m) (w := w) 0 1 2 (by decide) (by decide) (by decide)
    (fun i : Fin 26 => ρ3 (liftReg (by decide : 25 ≤ 37) i)) pos h3_z14
    (by show ρ3 0 + ρ3 2 ≤ m; rw [h3_0, h3_2]; exact hsm)
    (by show ρ3 1 + ρ3 2 ≤ m; rw [h3_1, h3_2]; exact hdm)
    (by show ρ3 0 ≠ ρ3 1; rw [h3_0, h3_1]; exact hsd)
  have s4 := runs_liftStmt_preserve (by decide : 25 ≤ 37) s4_in
  have hl0 : liftReg (by decide : 25 ≤ 37) 0 = 0 := rfl
  have hl1 : liftReg (by decide : 25 ≤ 37) 1 = 1 := rfl
  have hl2 : liftReg (by decide : 25 ≤ 37) 2 = 2 := rfl
  rw [hl0, hl1, hl2] at s4
  rw [h3_0, h3_1, h3_2] at s4
  have s5 := zeroReg_spec (w := w) 0 (ρ3 0) ρ3 pos rfl
  set ρ5 := setR ρ3 0 0
  have s6 := zeroReg_spec (w := w) 1 (ρ5 1) ρ5 pos rfl
  set ρ6 := setR ρ5 1 0
  have s7 := zeroReg_spec (w := w) 2 (ρ6 2) ρ6 pos rfl
  set ρ7 := setR ρ6 2 0
  have hfin : ρ7 = ρ := by
    funext i
    by_cases hi : i.val < 3
    · have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
      rcases this with h | h | h <;>
      · rw [hz i (by omega)]; simp only [ρ7, ρ6, ρ5]
        first
        | (have : i = 0 := Fin.ext h; subst this; rw [setR_ne (by decide), setR_ne (by decide), setR_same])
        | (have : i = 1 := Fin.ext h; subst this; rw [setR_ne (by decide), setR_same])
        | (have : i = 2 := Fin.ext h; subst this; rw [setR_same])
    · simp only [ρ7, ρ6, ρ5, ρ3, ρ2, ρ1]
      rw [setR_ne (by show i.val ≠ 2; omega), setR_ne (by show i.val ≠ 1; omega), setR_ne (by show i.val ≠ 0; omega),
          setR_ne (by show i.val ≠ 2; omega), setR_ne (by show i.val ≠ 1; omega), setR_ne (by show i.val ≠ 0; omega)]
  have h5_1 : ρ5 1 = ρ rD := by simp only [ρ5]; rw [setR_ne (by decide), h3_1]
  have h6_2 : ρ6 2 = ρ rCnt := by simp only [ρ6, ρ5]; rw [setR_ne (by decide), setR_ne (by decide), h3_2]
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6 s7)))))
  simp only [List.nil_append, List.append_nil] at hseq
  rw [hfin, h1_hi rD hD, h2_hi rCnt hC, h3_0, h5_1, h6_2] at hseq
  exact runs_mono (by omega) hseq

/-- State-preserving `(copyG (ρ rS) (ρ rD) (ρ rCnt)).reverse` in `Stmt 37`. -/
def emitCopyRev37 (rS rD rCnt : Fin 38) : Stmt 37 :=
  .seq (addCopies rS 0 3 1)
  (.seq (addCopies rD 1 3 1)
  (.seq (addCopies rCnt 2 3 1)
  (.seq (lift25_37 (emitCopyRevAt 0 1 2))
  (.seq (zeroReg 0)
  (.seq (zeroReg 1)
        (zeroReg 2))))))

theorem emitCopyRev37_spec {m : Nat} {w : List OutSym} (rS rD rCnt : Fin 38)
    (hS : 26 ≤ rS.val) (hD : 26 ≤ rD.val) (hC : 26 ≤ rCnt.val)
    (ρ : Regs 37) (pos : Nat) (hz : ZeroLt 26 ρ)
    (hsm : ρ rS + ρ rCnt ≤ m) (hdm : ρ rD + ρ rCnt ≤ m) (hsd : ρ rS ≠ ρ rD) :
    Runs w (emitCopyRev37 rS rD rCnt) ρ pos ρ pos (ρ rCnt * (192 * m + 40) + 220 * m + 180)
      (encodeQuantumGates (compile m (copyG (ρ rS) (ρ rD) (ρ rCnt)).reverse)) := by
  have s1 := addCopies_spec (w := w) rS 0 3 (Fin.ne_of_val_ne (by show rS.val ≠ 0; omega))
    (Fin.ne_of_val_ne (by show rS.val ≠ 3; omega)) (by decide) 1 ρ pos (hz 3 (by decide))
  set ρ1 := setR ρ 0 (ρ 0 + 1 * ρ rS)
  have h1_hi : ∀ i : Fin 38, 26 ≤ i.val → ρ1 i = ρ i := fun i hi => setR_ne (by show i.val ≠ 0; omega)
  have s2 := addCopies_spec (w := w) rD 1 3 (Fin.ne_of_val_ne (by show rD.val ≠ 1; omega))
    (Fin.ne_of_val_ne (by show rD.val ≠ 3; omega)) (by decide) 1 ρ1 pos
    (by simp only [ρ1]; rw [setR_ne (by decide), hz 3 (by decide)])
  set ρ2 := setR ρ1 1 (ρ1 1 + 1 * ρ1 rD)
  have h2_hi : ∀ i : Fin 38, 26 ≤ i.val → ρ2 i = ρ i := fun i hi => (setR_ne (by show i.val ≠ 1; omega)).trans (h1_hi i hi)
  have s3 := addCopies_spec (w := w) rCnt 2 3 (Fin.ne_of_val_ne (by show rCnt.val ≠ 2; omega))
    (Fin.ne_of_val_ne (by show rCnt.val ≠ 3; omega)) (by decide) 1 ρ2 pos
    (by simp only [ρ2, ρ1]; rw [setR_ne (by decide), setR_ne (by decide), hz 3 (by decide)])
  set ρ3 := setR ρ2 2 (ρ2 2 + 1 * ρ2 rCnt)
  have h3_0 : ρ3 0 = ρ rS := by simp only [ρ3, ρ2, ρ1]; rw [setR_ne (by decide), setR_ne (by decide), setR_same, hz 0 (by decide)]; omega
  have h3_1 : ρ3 1 = ρ rD := by simp only [ρ3, ρ2]; rw [setR_ne (by decide), setR_same, h1_hi rD hD]; simp only [ρ1]; rw [setR_ne (by decide), hz 1 (by decide)]; omega
  have h3_2 : ρ3 2 = ρ rCnt := by simp only [ρ3]; rw [setR_same, h2_hi rCnt hC]; simp only [ρ2, ρ1]; rw [setR_ne (by decide), setR_ne (by decide), hz 2 (by decide)]; omega
  have h3_z14 : ZeroFrom 14 (fun i : Fin 26 => ρ3 (liftReg (by decide : 25 ≤ 37) i)) := fun i hi => by
    simp only [ρ3, ρ2, ρ1]
    rw [setR_ne (by show i.val ≠ 2; omega), setR_ne (by show i.val ≠ 1; omega), setR_ne (by show i.val ≠ 0; omega)]
    exact hz (liftReg (by decide : 25 ≤ 37) i) (by show i.val < 26; exact i.isLt)
  have s4_in := emitCopyRevAt_spec (m := m) (w := w) 0 1 2 (by decide) (by decide) (by decide)
    (fun i : Fin 26 => ρ3 (liftReg (by decide : 25 ≤ 37) i)) pos h3_z14
    (by show ρ3 0 + ρ3 2 ≤ m; rw [h3_0, h3_2]; exact hsm)
    (by show ρ3 1 + ρ3 2 ≤ m; rw [h3_1, h3_2]; exact hdm)
    (by show ρ3 0 ≠ ρ3 1; rw [h3_0, h3_1]; exact hsd)
  have s4 := runs_liftStmt_preserve (by decide : 25 ≤ 37) s4_in
  have hl0 : liftReg (by decide : 25 ≤ 37) 0 = 0 := rfl
  have hl1 : liftReg (by decide : 25 ≤ 37) 1 = 1 := rfl
  have hl2 : liftReg (by decide : 25 ≤ 37) 2 = 2 := rfl
  rw [hl0, hl1, hl2] at s4
  rw [h3_0, h3_1, h3_2] at s4
  have s5 := zeroReg_spec (w := w) 0 (ρ3 0) ρ3 pos rfl
  set ρ5 := setR ρ3 0 0
  have s6 := zeroReg_spec (w := w) 1 (ρ5 1) ρ5 pos rfl
  set ρ6 := setR ρ5 1 0
  have s7 := zeroReg_spec (w := w) 2 (ρ6 2) ρ6 pos rfl
  set ρ7 := setR ρ6 2 0
  have hfin : ρ7 = ρ := by
    funext i
    by_cases hi : i.val < 3
    · have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
      rcases this with h | h | h <;>
      · rw [hz i (by omega)]; simp only [ρ7, ρ6, ρ5]
        first
        | (have : i = 0 := Fin.ext h; subst this; rw [setR_ne (by decide), setR_ne (by decide), setR_same])
        | (have : i = 1 := Fin.ext h; subst this; rw [setR_ne (by decide), setR_same])
        | (have : i = 2 := Fin.ext h; subst this; rw [setR_same])
    · simp only [ρ7, ρ6, ρ5, ρ3, ρ2, ρ1]
      rw [setR_ne (by show i.val ≠ 2; omega), setR_ne (by show i.val ≠ 1; omega), setR_ne (by show i.val ≠ 0; omega),
          setR_ne (by show i.val ≠ 2; omega), setR_ne (by show i.val ≠ 1; omega), setR_ne (by show i.val ≠ 0; omega)]
  have h5_1 : ρ5 1 = ρ rD := by simp only [ρ5]; rw [setR_ne (by decide), h3_1]
  have h6_2 : ρ6 2 = ρ rCnt := by simp only [ρ6, ρ5]; rw [setR_ne (by decide), setR_ne (by decide), h3_2]
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6 s7)))))
  simp only [List.nil_append, List.append_nil] at hseq
  rw [hfin, h1_hi rD hD, h2_hi rCnt hC, h3_0, h5_1, h6_2] at hseq
  exact runs_mono (by omega) hseq

/-- Compute `r32 ← mulOutSize (w + 1) w` and `r33 ← mulOutResOff w` from `r30 = w, r31 = w + 1`
    (starting with `r32 = 0, r33 = 0, ZeroLt 26 ρ`). -/
def loadMulOutParams37 : Stmt 37 :=
  .seq (addCopies 31 32 0 1)
  (.seq (addCopies 31 0 1 13)
  (.seq (addIncs 0 4)
  (.seq (addCopies 30 1 2 1)
  (.seq (addMulLoop 1 0 32 2 1)
  (.seq (addCopies 31 33 1 7)
  (.seq (addIncs 33 2)
  (.seq (addCopies 30 1 2 1)
  (.seq (.dec 1)
  (.seq (addMulLoop 1 0 33 2 1)
        (zeroReg 0))))))))))

theorem loadMulOutParams37_spec {m : Nat} {w : List OutSym} (ρ : Regs 37) (pos : Nat)
    (hz : ZeroLt 26 ρ) (hWpos : 1 ≤ ρ 30) (hW1eq : ρ 31 = ρ 30 + 1)
    (h32 : ρ 32 = 0) (h33 : ρ 33 = 0)
    (hsz_le : mulOutSize (ρ 31) (ρ 30) ≤ m) :
    Runs w loadMulOutParams37 ρ pos
      (setR (setR ρ 32 (mulOutSize (ρ 31) (ρ 30))) 33 (mulOutResOff (ρ 30))) pos
      (ρ 30 * (60 * m + 60) + 450 * m + 300) [] := by
  have hss : stepSize (ρ 31) = 13 * ρ 31 + 4 := stepSize_closed (ρ 31)
  have hms : mulOutSize (ρ 31) (ρ 30) = ρ 31 + ρ 30 * (13 * ρ 31 + 4) := by
    rw [hW1eq]; exact mulOutSize_w_closed (ρ 30)
  have hss_le : 13 * ρ 31 + 4 ≤ m := by
    have : 1 * (13 * ρ 31 + 4) ≤ ρ 30 * (13 * ρ 31 + 4) := Nat.mul_le_mul_right _ hWpos
    omega
  have hW1_le : ρ 31 ≤ m := by omega
  have s1 := addCopies_spec (w := w) 31 32 0 (by decide) (by decide) (by decide) 1 ρ pos (hz 0 (by decide))
  set ρ1 := setR ρ 32 (ρ 32 + 1 * ρ 31)
  have s2 := addCopies_spec (w := w) 31 0 1 (by decide) (by decide) (by decide) 13 ρ1 pos
    (by simp only [ρ1]; rw [setR_ne (by decide), hz 1 (by decide)])
  set ρ2 := setR ρ1 0 (ρ1 0 + 13 * ρ1 31)
  have s3 := addIncs_spec (w := w) 0 4 ρ2 pos
  set ρ3 := setR ρ2 0 (ρ2 0 + 4)
  have s4 := addCopies_spec (w := w) 30 1 2 (by decide) (by decide) (by decide) 1 ρ3 pos
    (by simp only [ρ3, ρ2, ρ1]; rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), hz 2 (by decide)])
  set ρ4 := setR ρ3 1 (ρ3 1 + 1 * ρ3 30)
  have h4_0 : ρ4 0 = 13 * ρ 31 + 4 := by
    have h2_0 : ρ2 0 = 13 * ρ 31 := by
      simp only [ρ2, setR_same]; simp only [ρ1]; rw [setR_ne (by decide), setR_ne (by decide), hz 0 (by decide)]; omega
    simp only [ρ4]; rw [setR_ne (by decide)]; simp only [ρ3, setR_same, h2_0]
  have h4_1 : ρ4 1 = ρ 30 := by
    simp only [ρ4, setR_same]; simp only [ρ3, ρ2, ρ1]
    rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide),
        setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), hz 1 (by decide)]; omega
  have h4_2 : ρ4 2 = 0 := by
    simp only [ρ4, ρ3, ρ2, ρ1]
    rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), hz 2 (by decide)]
  have s5 := addMulLoop_spec (w := w) 1 0 32 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 1
    (ρ 30) ρ4 pos h4_1 h4_2
  set ρ5 := setR (setR ρ4 1 0) 32 (ρ4 32 + 1 * ρ 30 * ρ4 0)
  have s6 := addCopies_spec (w := w) 31 33 1 (by decide) (by decide) (by decide) 7 ρ5 pos
    (by simp only [ρ5]; rw [setR_ne (by decide), setR_same])
  set ρ6 := setR ρ5 33 (ρ5 33 + 7 * ρ5 31)
  have s7 := addIncs_spec (w := w) 33 2 ρ6 pos
  set ρ7 := setR ρ6 33 (ρ6 33 + 2)
  have s8 := addCopies_spec (w := w) 30 1 2 (by decide) (by decide) (by decide) 1 ρ7 pos
    (by simp only [ρ7, ρ6, ρ5]; rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), h4_2])
  set ρ8 := setR ρ7 1 (ρ7 1 + 1 * ρ7 30)
  have s9 := runs_dec (w := w) 1 ρ8 pos
  set ρ9 := setR ρ8 1 (ρ8 1 - 1)
  have h9_0 : ρ9 0 = 13 * ρ 31 + 4 := by
    simp only [ρ9, ρ8, ρ7, ρ6, ρ5]
    rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide),
        setR_ne (by decide), setR_ne (by decide), h4_0]
  have h9_1 : ρ9 1 = ρ 30 - 1 := by
    have h8_1 : ρ8 1 = ρ 30 := by
      simp only [ρ8, setR_same, ρ7, ρ6, ρ5]
      rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_same]
      rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide)]
      simp only [ρ4, ρ3, ρ2, ρ1]
      rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide)]; omega
    simp only [ρ9, setR_same, h8_1]
  have h9_2 : ρ9 2 = 0 := by
    simp only [ρ9, ρ8, ρ7, ρ6, ρ5]
    rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide),
        setR_ne (by decide), setR_ne (by decide), h4_2]
  have s10 := addMulLoop_spec (w := w) 1 0 33 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 1
    (ρ 30 - 1) ρ9 pos h9_1 h9_2
  set ρ10 := setR (setR ρ9 1 0) 33 (ρ9 33 + 1 * (ρ 30 - 1) * ρ9 0)
  have s11 := zeroReg_spec (w := w) 0 (ρ10 0) ρ10 pos rfl
  set ρ11 := setR ρ10 0 0
  have hfin : ρ11 = setR (setR ρ 32 (mulOutSize (ρ 31) (ρ 30))) 33 (mulOutResOff (ρ 30)) := by
    funext i
    by_cases h33i : i.val = 33
    · have : i = 33 := Fin.ext h33i; subst this
      simp only [ρ11, ρ10]; rw [setR_ne (by decide), setR_same, setR_same, h9_0]
      have h9_33 : ρ9 33 = 7 * ρ 31 + 2 := by
        simp only [ρ9, ρ8, ρ7, ρ6]; rw [setR_ne (by decide), setR_ne (by decide), setR_same, setR_same]
        simp only [ρ5, ρ4, ρ3, ρ2, ρ1]
        rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide),
            setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide),
            setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), h33]; omega
      rw [h9_33, hW1eq, Nat.one_mul]; unfold mulOutResOff; omega
    · by_cases h32i : i.val = 32
      · have : i = 32 := Fin.ext h32i; subst this
        simp only [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5]
        rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide),
            setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_same,
            setR_ne (by decide), setR_same, h4_0]
        have h4_32 : ρ4 32 = ρ 31 := by
          simp only [ρ4, ρ3, ρ2, ρ1]; rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_same, h32]; omega
        rw [h4_32, hms, Nat.one_mul]
      · by_cases h0i : i.val = 0
        · have : i = 0 := Fin.ext h0i; subst this
          simp only [ρ11]; rw [setR_same, setR_ne (by decide), setR_ne (by decide), hz 0 (by decide)]
        · by_cases h1i : i.val = 1
          · have : i = 1 := Fin.ext h1i; subst this
            simp only [ρ11, ρ10]
            rw [setR_ne (by decide), setR_ne (by decide), setR_same, setR_ne (by decide), setR_ne (by decide), hz 1 (by decide)]
          · simp only [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]
            rw [setR_ne h0i, setR_ne h33i, setR_ne h1i, setR_ne h1i, setR_ne h1i,
                setR_ne h33i, setR_ne h33i, setR_ne h32i, setR_ne h1i, setR_ne h1i,
                setR_ne h0i, setR_ne h0i, setR_ne h32i, setR_ne h33i, setR_ne h32i]
  have h1_31 : ρ1 31 = ρ 31 := by simp only [ρ1]; rw [setR_ne (by decide)]
  have h3_30 : ρ3 30 = ρ 30 := by simp only [ρ3, ρ2, ρ1]; rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide)]
  have h5_31 : ρ5 31 = ρ 31 := by simp only [ρ5, ρ4, ρ3, ρ2, ρ1]; rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide)]
  have h7_30 : ρ7 30 = ρ 30 := by simp only [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide)]
  have h10_0 : ρ10 0 = 13 * ρ 31 + 4 := by simp only [ρ10]; rw [setR_ne (by decide), setR_ne (by decide), h9_0]
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5
    (runs_seq s6 (runs_seq s7 (runs_seq s8 (runs_seq s9 (runs_seq s10 s11)))))))))
  simp only [List.nil_append] at hseq
  rw [hfin, h1_31, h3_30, h4_0, h5_31, h7_30, h9_0, h10_0] at hseq
  have hm1 : ρ 30 * (1 * (16 * (13 * ρ 31 + 4) + 10) + 10) + (ρ 30 - 1) * (1 * (16 * (13 * ρ 31 + 4) + 10) + 10) ≤
      ρ 30 * (60 * m + 60) := by
    have ha : (ρ 30 - 1) * (1 * (16 * (13 * ρ 31 + 4) + 10) + 10) ≤ ρ 30 * (1 * (16 * (13 * ρ 31 + 4) + 10) + 10) :=
      Nat.mul_le_mul_right _ (by omega)
    have hb : ρ 30 * (1 * (16 * (13 * ρ 31 + 4) + 10) + 10) + ρ 30 * (1 * (16 * (13 * ρ 31 + 4) + 10) + 10) =
        ρ 30 * ((1 * (16 * (13 * ρ 31 + 4) + 10) + 10) + (1 * (16 * (13 * ρ 31 + 4) + 10) + 10)) := by rw [← Nat.mul_add]
    have hc : ρ 30 * ((1 * (16 * (13 * ρ 31 + 4) + 10) + 10) + (1 * (16 * (13 * ρ 31 + 4) + 10) + 10)) ≤
        ρ 30 * (60 * m + 60) := Nat.mul_le_mul_left _ (by omega)
    omega
  exact runs_mono (by omega) hseq

theorem mulOutResOff_add_le (w : Nat) (hw : 1 ≤ w) :
    mulOutResOff w + (w + 1) ≤ mulOutSize (w + 1) w := by
  have h1 := mulOutSize_w_closed w
  unfold mulOutResOff
  obtain ⟨u, rfl⟩ : ∃ u, w = u + 1 := ⟨w - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hm : (u + 1) * (13 * (u + 1 + 1) + 4) = u * (13 * (u + 1 + 1) + 4) + (13 * (u + 1 + 1) + 4) := by
    rw [Nat.add_mul, Nat.one_mul]
  omega

/-- Forward `sqG Nr w Cb j p` loop in `Stmt 37`.
    Registers: `28 = Nr`, `30 = w`, `31 = w+1`, `33 = mulOutSize (w+1) w`, `34 = mulOutResOff w`,
    `35 = j` (decremented to 0), `36 = Cb` (updated to `sqRes w Cb j p`), `37 = p` (updated to `p + j * mulOutSize`). -/
def emitSqGFwd37 : Stmt 37 :=
  .whileNZ 35
    (.seq (emitMulOutW37 36 36 28 30 31 37)
    (.seq (zeroReg 36)
    (.seq (addCopies 37 36 0 1)
    (.seq (addCopies 34 36 0 1)
    (.seq (addCopies 33 37 0 1)
          (.dec 35))))))

theorem emitSqGFwd37_spec {m : Nat} {w : List OutSym} :
    ∀ (j Cb p : Nat) (ρ : Regs 37) (pos : Nat),
      ZeroLt 26 ρ → 1 ≤ ρ 30 → ρ 31 = ρ 30 + 1 →
      ρ 33 = mulOutSize (ρ 31) (ρ 30) → ρ 34 = mulOutResOff (ρ 30) →
      ρ 35 = j → ρ 36 = Cb → ρ 37 = p →
      Cb + ρ 31 ≤ m → ρ 28 + ρ 31 ≤ m → p + j * mulOutSize (ρ 31) (ρ 30) ≤ m →
      Out Cb (ρ 31) p (j * mulOutSize (ρ 31) (ρ 30)) →
      Out (ρ 28) (ρ 31) p (j * mulOutSize (ρ 31) (ρ 30)) →
      ∃ ρ', ZeroLt 26 ρ' ∧
        (∀ i : Fin 38, 26 ≤ i.val → i.val < 35 → ρ' i = ρ i) ∧
        ρ' 35 = 0 ∧ ρ' 36 = sqRes (ρ 30) Cb j p ∧
        ρ' 37 = p + j * mulOutSize (ρ 31) (ρ 30) ∧
        Runs w emitSqGFwd37 ρ pos ρ' pos
          (j * (ρ 30 * (ρ 31 * (9312 * m + 1556) + 7100 * m + 4000) + 400 * m + 300) + 2)
          (encodeQuantumGates (compile m (sqG (ρ 28) (ρ 30) Cb j p)))
  | 0, Cb, p, ρ, pos, hz, _, _, _, _, h35, h36, h37, _, _, _, _, _ => by
    refine ⟨ρ, hz, fun _ _ _ => rfl, h35, by simp [sqRes, h36], by simp [h37], ?_⟩
    simp only [sqG, compile, List.flatMap_nil, encodeQuantumGates, List.flatMap_nil]
    exact ⟨2, by omega, Exec.whileZ h35⟩
  | j + 1, Cb, p, ρ, pos, hz, hWpos, hW1eq, h33, h34, h35, h36, h37, hCbm, hNrm, hpm, hCbP, hNrP => by
    have hj1 : (j + 1) * mulOutSize (ρ 31) (ρ 30) = mulOutSize (ρ 31) (ρ 30) + j * mulOutSize (ρ 31) (ρ 30) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    have hms_ge : mulOutResOff (ρ 30) + ρ 31 ≤ mulOutSize (ρ 31) (ρ 30) := by
      rw [hW1eq]; exact mulOutResOff_add_le (ρ 30) hWpos
    have s1 := emitMulOutW37_spec (m := m) (w := w) 36 36 28 30 31 37
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      ρ pos hz hWpos hW1eq
      (by rw [h36]; exact hCbm) (by rw [h36]; omega) hNrm (by rw [h37]; omega)
      (by rw [h36, h37]; unfold Out at hCbP ⊢; omega)
      (by rw [h36, h37]; unfold Out at hCbP ⊢; omega)
      (by rw [h37]; unfold Out at hNrP ⊢; omega)
    rw [h36, h37] at s1
    have s2 := zeroReg_spec (w := w) 36 (ρ 36) ρ pos rfl
    set ρ2 := setR ρ 36 0
    have s3 := addCopies_spec (w := w) 37 36 0 (by decide) (by decide) (by decide) 1 ρ2 pos
      (by simp only [ρ2]; rw [setR_ne (by decide), hz 0 (by decide)])
    set ρ3 := setR ρ2 36 (ρ2 36 + 1 * ρ2 37)
    have s4 := addCopies_spec (w := w) 34 36 0 (by decide) (by decide) (by decide) 1 ρ3 pos
      (by simp only [ρ3, ρ2]; rw [setR_ne (by decide), setR_ne (by decide), hz 0 (by decide)])
    set ρ4 := setR ρ3 36 (ρ3 36 + 1 * ρ3 34)
    have s5 := addCopies_spec (w := w) 33 37 0 (by decide) (by decide) (by decide) 1 ρ4 pos
      (by simp only [ρ4, ρ3, ρ2]; rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), hz 0 (by decide)])
    set ρ5 := setR ρ4 37 (ρ4 37 + 1 * ρ4 33)
    have s6 := runs_dec (w := w) 35 ρ5 pos
    set ρ6 := setR ρ5 35 (ρ5 35 - 1)
    have h6_z : ZeroLt 26 ρ6 := fun i hi => by
      simp only [ρ6, ρ5, ρ4, ρ3, ρ2]
      rw [setR_ne (by show i.val ≠ 35; omega), setR_ne (by show i.val ≠ 37; omega),
          setR_ne (by show i.val ≠ 36; omega), setR_ne (by show i.val ≠ 36; omega),
          setR_ne (by show i.val ≠ 36; omega), hz i hi]
    have h6_mid : ∀ i : Fin 38, 26 ≤ i.val → i.val < 35 → ρ6 i = ρ i := fun i h1 h2 => by
      simp only [ρ6, ρ5, ρ4, ρ3, ρ2]
      rw [setR_ne (by show i.val ≠ 35; omega), setR_ne (by show i.val ≠ 37; omega),
          setR_ne (by show i.val ≠ 36; omega), setR_ne (by show i.val ≠ 36; omega),
          setR_ne (by show i.val ≠ 36; omega)]
    have h6_35 : ρ6 35 = j := by
      simp only [ρ6, setR_same, ρ5, ρ4, ρ3, ρ2]
      rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), h35]; omega
    have h6_36 : ρ6 36 = mulOutRes (ρ 31) (ρ 30) p := by
      simp only [ρ6, ρ5, ρ4]; rw [setR_ne (by decide), setR_ne (by decide), setR_same]
      have h3_36 : ρ3 36 = p := by
        simp only [ρ3, setR_same, ρ2, setR_same]; rw [setR_ne (by decide), h37]; omega
      have h3_34 : ρ3 34 = mulOutResOff (ρ 30) := by
        simp only [ρ3, ρ2]; rw [setR_ne (by decide), setR_ne (by decide), h34]
      rw [h3_36, h3_34, Nat.one_mul, hW1eq, mulOutRes_w_closed (ρ 30) p hWpos]
    have h6_37 : ρ6 37 = p + mulOutSize (ρ 31) (ρ 30) := by
      simp only [ρ6, ρ5]; rw [setR_ne (by decide), setR_same]
      have h4_37 : ρ4 37 = p := by simp only [ρ4, ρ3, ρ2]; rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), h37]
      have h4_33 : ρ4 33 = mulOutSize (ρ 31) (ρ 30) := by simp only [ρ4, ρ3, ρ2]; rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), h33]
      rw [h4_37, h4_33, Nat.one_mul]
    have hbody := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 s6))))
    simp only [List.append_nil] at hbody
    have hrec := emitSqGFwd37_spec (m := m) (w := w) j (mulOutRes (ρ 31) (ρ 30) p) (p + mulOutSize (ρ 31) (ρ 30)) ρ6 pos
      h6_z (by rw [h6_mid 30 (by decide) (by decide)]; exact hWpos)
      (by rw [h6_mid 31 (by decide) (by decide), h6_mid 30 (by decide) (by decide)]; exact hW1eq)
      (by rw [h6_mid 33 (by decide) (by decide), h6_mid 31 (by decide) (by decide), h6_mid 30 (by decide) (by decide)]; exact h33)
      (by rw [h6_mid 34 (by decide) (by decide), h6_mid 30 (by decide) (by decide)]; exact h34)
      h6_35 h6_36 h6_37
      (by rw [h6_mid 31 (by decide) (by decide), hW1eq, mulOutRes_w_closed (ρ 30) p hWpos]; omega)
      (by rw [h6_mid 28 (by decide) (by decide), h6_mid 31 (by decide) (by decide)]; exact hNrm)
      (by rw [h6_mid 31 (by decide) (by decide), h6_mid 30 (by decide) (by decide)]; omega)
      (by rw [h6_mid 31 (by decide) (by decide), h6_mid 30 (by decide) (by decide), hW1eq, mulOutRes_w_closed (ρ 30) p hWpos]; unfold Out; left; rw [← hW1eq]; omega)
      (by rw [h6_mid 28 (by decide) (by decide), h6_mid 31 (by decide) (by decide), h6_mid 30 (by decide) (by decide)]; unfold Out at hNrP ⊢; omega)
    obtain ⟨ρ', hz', hmid', h35', h36', h37', srec⟩ := hrec
    rw [h6_mid 28 (by decide) (by decide), h6_mid 30 (by decide) (by decide), h6_mid 31 (by decide) (by decide)] at srec
    rw [h6_mid 30 (by decide) (by decide)] at h36'
    rw [h6_mid 30 (by decide) (by decide), h6_mid 31 (by decide) (by decide)] at h37'
    obtain ⟨c1, hc1, e1⟩ := hbody
    obtain ⟨c2, hc2, e2⟩ := srec
    have efull : Exec w emitSqGFwd37 ρ pos ρ' pos (c1 + c2 + 4) _ :=
      Exec.whileS (by rw [h35]; exact Nat.succ_ne_zero j) e1 e2
    have h2_37 : ρ2 37 = p := by simp only [ρ2]; rw [setR_ne (by decide), h37]
    have h3_34 : ρ3 34 = mulOutResOff (ρ 30) := by simp only [ρ3, ρ2]; rw [setR_ne (by decide), setR_ne (by decide), h34]
    have h4_33 : ρ4 33 = mulOutSize (ρ 31) (ρ 30) := by simp only [ρ4, ρ3, ρ2]; rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), h33]
    rw [h36, h2_37, h3_34, h4_33] at hc1
    have hout :
        encodeQuantumGates (compile m (mulOutG Cb Cb (ρ 30) (ρ 28) (ρ 31) p)) ++
        encodeQuantumGates (compile m (sqG (ρ 28) (ρ 30) (mulOutRes (ρ 31) (ρ 30) p) j (p + mulOutSize (ρ 31) (ρ 30)))) =
        encodeQuantumGates (compile m (sqG (ρ 28) (ρ 30) Cb (j + 1) p)) := by
      rw [hW1eq]
      show _ = encodeQuantumGates (compile m (mulOutG Cb Cb (ρ 30) (ρ 28) (ρ 30 + 1) p ++
        sqG (ρ 28) (ρ 30) (mulOutRes (ρ 30 + 1) (ρ 30) p) j (p + mulOutSize (ρ 30 + 1) (ρ 30))))
      rw [encodeQuantumGates_compile_append]
    rw [hout] at efull
    refine ⟨ρ', hz', fun i h1 h2 => (hmid' i h1 h2).trans (h6_mid i h1 h2), h35', ?_, ?_, ⟨c1 + c2 + 4, ?_, efull⟩⟩
    · rw [hW1eq] at h36'; exact h36'
    · rw [h37']; omega
    · have hmul : (j + 1) * (ρ 30 * (ρ 31 * (9312 * m + 1556) + 7100 * m + 4000) + 400 * m + 300) =
          (ρ 30 * (ρ 31 * (9312 * m + 1556) + 7100 * m + 4000) + 400 * m + 300) +
          j * (ρ 30 * (ρ 31 * (9312 * m + 1556) + 7100 * m + 4000) + 400 * m + 300) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      omega


theorem sqG_succ_last (Nr w0 Cb0 p0 : Nat) (hw0 : 1 ≤ w0) :
    ∀ n : Nat,
      sqG Nr w0 Cb0 (n + 1) p0 =
        sqG Nr w0 Cb0 n p0 ++
        mulOutG (if n = 0 then Cb0 else p0 + (n - 1) * mulOutSize (w0 + 1) w0 + mulOutResOff w0)
                (if n = 0 then Cb0 else p0 + (n - 1) * mulOutSize (w0 + 1) w0 + mulOutResOff w0)
                w0 Nr (w0 + 1) (p0 + n * mulOutSize (w0 + 1) w0)
  | 0 => by simp [sqG]
  | n + 1 => by
    show mulOutG Cb0 Cb0 w0 Nr (w0 + 1) p0 ++
        sqG Nr w0 (mulOutRes (w0 + 1) w0 p0) (n + 1) (p0 + mulOutSize (w0 + 1) w0) = _
    rw [sqG_succ_last Nr w0 (mulOutRes (w0 + 1) w0 p0) (p0 + mulOutSize (w0 + 1) w0) hw0 n]
    show mulOutG Cb0 Cb0 w0 Nr (w0 + 1) p0 ++ (_ ++ _) =
        (mulOutG Cb0 Cb0 w0 Nr (w0 + 1) p0 ++ _) ++ _
    rw [← List.append_assoc]
    congr 1
    cases n with
    | zero =>
      simp only [↓reduceIte, Nat.succ_ne_zero, Nat.zero_add, Nat.sub_self, Nat.zero_mul,
        Nat.add_zero, Nat.one_mul, mulOutRes_w_closed w0 p0 hw0]
    | succ n' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have h1 : (n' + 1) * mulOutSize (w0 + 1) w0 = mulOutSize (w0 + 1) w0 + n' * mulOutSize (w0 + 1) w0 := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      have h2 : (n' + 2) * mulOutSize (w0 + 1) w0 = mulOutSize (w0 + 1) w0 + (n' + 1) * mulOutSize (w0 + 1) w0 := by
        rw [show n' + 2 = (n' + 1) + 1 from rfl, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      have ha : p0 + mulOutSize (w0 + 1) w0 + n' * mulOutSize (w0 + 1) w0 + mulOutResOff w0 =
          p0 + (n' + 1) * mulOutSize (w0 + 1) w0 + mulOutResOff w0 := by omega
      have hb : p0 + mulOutSize (w0 + 1) w0 + (n' + 1) * mulOutSize (w0 + 1) w0 =
          p0 + (n' + 2) * mulOutSize (w0 + 1) w0 := by omega
      rw [ha, hb]

/-- Reverse tail loop for `sqG` in `Stmt 37`:
    Runs `k = ρ 35` iterations emitting
    `(sqG Nr w (mulOutRes (w+1) w p) k (p + mulOutSize (w+1) w)).reverse`,
    starting with `ρ 37 = p + k * mulOutSize`, `ρ 36 = 0`, leaving `ρ' 35 = 0, ρ' 36 = 0, ρ' 37 = p`. -/
def emitSqGRevTail37 : Stmt 37 :=
  .whileNZ 35
    (.seq (subOne 33 37 0)
    (.seq (addCopies 37 36 0 1)
    (.seq (addCopies 34 36 0 1)
    (.seq (addCopies 33 37 0 1)
    (.seq (emitMulOutWRev37 36 36 28 30 31 37)
    (.seq (zeroReg 36)
    (.seq (subOne 33 37 0)
          (.dec 35))))))))

theorem emitSqGRevTail37_spec {m : Nat} {w : List OutSym} :
    ∀ (k p : Nat) (ρ : Regs 37) (pos : Nat),
      ZeroLt 26 ρ → 1 ≤ ρ 30 → ρ 31 = ρ 30 + 1 →
      ρ 33 = mulOutSize (ρ 31) (ρ 30) → ρ 34 = mulOutResOff (ρ 30) →
      ρ 35 = k → ρ 36 = 0 → ρ 37 = p + k * mulOutSize (ρ 31) (ρ 30) →
      ρ 28 + ρ 31 ≤ m → p + (k + 1) * mulOutSize (ρ 31) (ρ 30) ≤ m →
      Out (ρ 28) (ρ 31) (p + mulOutSize (ρ 31) (ρ 30)) (k * mulOutSize (ρ 31) (ρ 30)) →
      ∃ ρ', ZeroLt 26 ρ' ∧
        (∀ i : Fin 38, 26 ≤ i.val → i.val < 35 → ρ' i = ρ i) ∧
        ρ' 35 = 0 ∧ ρ' 36 = 0 ∧ ρ' 37 = p ∧
        Runs w emitSqGRevTail37 ρ pos ρ' pos
          (k * (ρ 30 * (ρ 31 * (9312 * m + 1610) + 7500 * m + 4300) + 800 * m + 600) + 2)
          (encodeQuantumGates (compile m (sqG (ρ 28) (ρ 30) (mulOutRes (ρ 31) (ρ 30) p) k (p + mulOutSize (ρ 31) (ρ 30))).reverse))
  | 0, p, ρ, pos, hz, _, _, _, _, h35, h36, h37, _, _, _ => by
    refine ⟨ρ, hz, fun _ _ _ => rfl, h35, h36, by simpa using h37, ?_⟩
    simp only [sqG, List.reverse_nil, compile, List.flatMap_nil, encodeQuantumGates, List.flatMap_nil]
    exact ⟨2, by omega, Exec.whileZ h35⟩
  | k + 1, p, ρ, pos, hz, hWpos, hW1eq, h33, h34, h35, h36, h37, hNrm, hpm, hNrP => by
    have hk1 : (k + 1) * mulOutSize (ρ 31) (ρ 30) = k * mulOutSize (ρ 31) (ρ 30) + mulOutSize (ρ 31) (ρ 30) := by
      rw [Nat.add_mul, Nat.one_mul]
    have hk2 : (k + 1 + 1) * mulOutSize (ρ 31) (ρ 30) = (k + 1) * mulOutSize (ρ 31) (ρ 30) + mulOutSize (ρ 31) (ρ 30) := by
      rw [Nat.add_mul, Nat.one_mul]
    have hms_ge : mulOutResOff (ρ 30) + ρ 31 ≤ mulOutSize (ρ 31) (ρ 30) := by
      rw [hW1eq]; exact mulOutResOff_add_le (ρ 30) hWpos
    let pPrev := p + k * mulOutSize (ρ 31) (ρ 30)
    have h37' : ρ 37 = pPrev + mulOutSize (ρ 31) (ρ 30) := by rw [h37, hk1, Nat.add_assoc]
    have s1 := subOne_spec (w := w) 33 37 0 (by decide) (by decide) (by decide)
      ρ pos (hz 0 (by decide))
    rw [h33] at s1
    set ρ1 := setR ρ 37 (ρ 37 - mulOutSize (ρ 31) (ρ 30))
    have h1_37 : ρ1 37 = pPrev := by simp only [ρ1, setR_same, h37']; omega
    have s2 := addCopies_spec (w := w) 37 36 0 (by decide) (by decide) (by decide) 1 ρ1 pos
      (by simp only [ρ1]; rw [setR_ne (by decide), hz 0 (by decide)])
    set ρ2 := setR ρ1 36 (ρ1 36 + 1 * ρ1 37)
    have s3 := addCopies_spec (w := w) 34 36 0 (by decide) (by decide) (by decide) 1 ρ2 pos
      (by simp only [ρ2, ρ1]; rw [setR_ne (by decide), setR_ne (by decide), hz 0 (by decide)])
    set ρ3 := setR ρ2 36 (ρ2 36 + 1 * ρ2 34)
    have s4 := addCopies_spec (w := w) 33 37 0 (by decide) (by decide) (by decide) 1 ρ3 pos
      (by simp only [ρ3, ρ2, ρ1]; rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), hz 0 (by decide)])
    set ρ4 := setR ρ3 37 (ρ3 37 + 1 * ρ3 33)
    have h4_z : ZeroLt 26 ρ4 := fun i hi => by
      simp only [ρ4, ρ3, ρ2, ρ1]
      rw [setR_ne (by show i.val ≠ 37; omega), setR_ne (by show i.val ≠ 36; omega),
          setR_ne (by show i.val ≠ 36; omega), setR_ne (by show i.val ≠ 37; omega), hz i hi]
    have h4_mid : ∀ i : Fin 38, 26 ≤ i.val → i.val < 36 → ρ4 i = ρ i := fun i h1 h2 => by
      simp only [ρ4, ρ3, ρ2, ρ1]
      rw [setR_ne (by show i.val ≠ 37; omega), setR_ne (by show i.val ≠ 36; omega),
          setR_ne (by show i.val ≠ 36; omega), setR_ne (by show i.val ≠ 37; omega)]
    have h4_36 : ρ4 36 = pPrev + mulOutResOff (ρ 30) := by
      simp only [ρ4, ρ3]; rw [setR_ne (by decide), setR_same]
      have h2_36 : ρ2 36 = pPrev := by
        simp only [ρ2, setR_same, h1_37]; simp only [ρ1]; rw [setR_ne (by decide), h36]; omega
      have h2_34 : ρ2 34 = mulOutResOff (ρ 30) := by simp only [ρ2, ρ1]; rw [setR_ne (by decide), setR_ne (by decide), h34]
      rw [h2_36, h2_34, Nat.one_mul]
    have h4_37 : ρ4 37 = pPrev + mulOutSize (ρ 31) (ρ 30) := by
      simp only [ρ4, setR_same]
      have h3_37 : ρ3 37 = pPrev := by simp only [ρ3, ρ2]; rw [setR_ne (by decide), setR_ne (by decide), h1_37]
      have h3_33 : ρ3 33 = mulOutSize (ρ 31) (ρ 30) := by simp only [ρ3, ρ2, ρ1]; rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), h33]
      rw [h3_37, h3_33, Nat.one_mul]
    have s5 := emitMulOutWRev37_spec (m := m) (w := w) 36 36 28 30 31 37
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      ρ4 pos h4_z
      (by rw [h4_mid 30 (by decide) (by decide)]; exact hWpos)
      (by rw [h4_mid 31 (by decide) (by decide), h4_mid 30 (by decide) (by decide)]; exact hW1eq)
      (by rw [h4_36, h4_mid 31 (by decide) (by decide)]; omega)
      (by rw [h4_36, h4_mid 30 (by decide) (by decide)]; omega)
      (by rw [h4_mid 28 (by decide) (by decide), h4_mid 31 (by decide) (by decide)]; exact hNrm)
      (by rw [h4_37, h4_mid 31 (by decide) (by decide), h4_mid 30 (by decide) (by decide)]; omega)
      (by rw [h4_36, h4_37, h4_mid 31 (by decide) (by decide)]; unfold Out; left; omega)
      (by rw [h4_36, h4_37, h4_mid 30 (by decide) (by decide)]; unfold Out; left; omega)
      (by rw [h4_mid 28 (by decide) (by decide), h4_mid 31 (by decide) (by decide), h4_mid 30 (by decide) (by decide), h4_37]; unfold Out at hNrP ⊢; omega)
    rw [h4_36, h4_37, h4_mid 28 (by decide) (by decide), h4_mid 30 (by decide) (by decide), h4_mid 31 (by decide) (by decide)] at s5
    have s6 := zeroReg_spec (w := w) 36 (ρ4 36) ρ4 pos rfl
    set ρ6 := setR ρ4 36 0
    have h6_33 : ρ6 33 = mulOutSize (ρ 31) (ρ 30) := by
      simp only [ρ6]; rw [setR_ne (by decide), h4_mid 33 (by decide) (by decide), h33]
    have s7 := subOne_spec (w := w) 33 37 0 (by decide) (by decide) (by decide)
      ρ6 pos (by simp only [ρ6]; rw [setR_ne (by decide), h4_z 0 (by decide)])
    rw [h6_33] at s7
    set ρ7 := setR ρ6 37 (ρ6 37 - mulOutSize (ρ 31) (ρ 30))
    have s8 := runs_dec (w := w) 35 ρ7 pos
    set ρ8 := setR ρ7 35 (ρ7 35 - 1)
    have h8_z : ZeroLt 26 ρ8 := fun i hi => by
      simp only [ρ8, ρ7, ρ6]
      rw [setR_ne (by show i.val ≠ 35; omega), setR_ne (by show i.val ≠ 37; omega),
          setR_ne (by show i.val ≠ 36; omega), h4_z i hi]
    have h8_mid : ∀ i : Fin 38, 26 ≤ i.val → i.val < 35 → ρ8 i = ρ i := fun i h1 h2 => by
      simp only [ρ8, ρ7, ρ6]
      rw [setR_ne (by show i.val ≠ 35; omega), setR_ne (by show i.val ≠ 37; omega),
          setR_ne (by show i.val ≠ 36; omega), h4_mid i h1 (by omega)]
    have h8_35 : ρ8 35 = k := by
      simp only [ρ8, setR_same, ρ7, ρ6]
      rw [setR_ne (by decide), setR_ne (by decide), h4_mid 35 (by decide) (by decide), h35]; omega
    have h8_36 : ρ8 36 = 0 := by
      simp only [ρ8, ρ7, ρ6]; rw [setR_ne (by decide), setR_ne (by decide), setR_same]
    have h8_37 : ρ8 37 = pPrev := by
      simp only [ρ8, ρ7]; rw [setR_ne (by decide), setR_same]
      have h6_37 : ρ6 37 = pPrev + mulOutSize (ρ 31) (ρ 30) := by simp only [ρ6]; rw [setR_ne (by decide), h4_37]
      rw [h6_37]; omega
    have hbody := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6 (runs_seq s7 s8))))))
    simp only [List.nil_append, List.append_nil] at hbody
    have hrec := emitSqGRevTail37_spec (m := m) (w := w) k p ρ8 pos
      h8_z (by rw [h8_mid 30 (by decide) (by decide)]; exact hWpos)
      (by rw [h8_mid 31 (by decide) (by decide), h8_mid 30 (by decide) (by decide)]; exact hW1eq)
      (by rw [h8_mid 33 (by decide) (by decide), h8_mid 31 (by decide) (by decide), h8_mid 30 (by decide) (by decide)]; exact h33)
      (by rw [h8_mid 34 (by decide) (by decide), h8_mid 30 (by decide) (by decide)]; exact h34)
      h8_35 h8_36 (by rw [h8_mid 31 (by decide) (by decide), h8_mid 30 (by decide) (by decide)]; exact h8_37)
      (by rw [h8_mid 28 (by decide) (by decide), h8_mid 31 (by decide) (by decide)]; exact hNrm)
      (by rw [h8_mid 31 (by decide) (by decide), h8_mid 30 (by decide) (by decide)]; omega)
      (by rw [h8_mid 28 (by decide) (by decide), h8_mid 31 (by decide) (by decide), h8_mid 30 (by decide) (by decide)]; unfold Out at hNrP ⊢; omega)
    obtain ⟨ρ', hz', hmid', h35', h36', h37', srec⟩ := hrec
    rw [h8_mid 28 (by decide) (by decide), h8_mid 30 (by decide) (by decide), h8_mid 31 (by decide) (by decide)] at srec
    obtain ⟨c1, hc1, e1⟩ := hbody
    obtain ⟨c2, hc2, e2⟩ := srec
    have efull : Exec w emitSqGRevTail37 ρ pos ρ' pos (c1 + c2 + 4) _ :=
      Exec.whileS (by rw [h35]; exact Nat.succ_ne_zero k) e1 e2
    have hout :
        encodeQuantumGates (compile m (mulOutG (pPrev + mulOutResOff (ρ 30)) (pPrev + mulOutResOff (ρ 30)) (ρ 30) (ρ 28) (ρ 31) (pPrev + mulOutSize (ρ 31) (ρ 30))).reverse) ++
        encodeQuantumGates (compile m (sqG (ρ 28) (ρ 30) (mulOutRes (ρ 31) (ρ 30) p) k (p + mulOutSize (ρ 31) (ρ 30))).reverse) =
        encodeQuantumGates (compile m (sqG (ρ 28) (ρ 30) (mulOutRes (ρ 31) (ρ 30) p) (k + 1) (p + mulOutSize (ρ 31) (ρ 30))).reverse) := by
      rw [hW1eq]
      rw [sqG_succ_last (ρ 28) (ρ 30) (mulOutRes (ρ 30 + 1) (ρ 30) p) (p + mulOutSize (ρ 30 + 1) (ρ 30)) hWpos k]
      rw [List.reverse_append, encodeQuantumGates_compile_append]
      congr 2
      have hp1 : pPrev + mulOutSize (ρ 30 + 1) (ρ 30) = p + mulOutSize (ρ 30 + 1) (ρ 30) + k * mulOutSize (ρ 30 + 1) (ρ 30) := by
        dsimp only [pPrev]; rw [hW1eq]; omega
      have hcb : pPrev + mulOutResOff (ρ 30) =
          if k = 0 then mulOutRes (ρ 30 + 1) (ρ 30) p
          else p + mulOutSize (ρ 30 + 1) (ρ 30) + (k - 1) * mulOutSize (ρ 30 + 1) (ρ 30) + mulOutResOff (ρ 30) := by
        cases k with
        | zero => simp [pPrev, mulOutRes_w_closed (ρ 30) p hWpos]
        | succ k' =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, pPrev]
          rw [hW1eq]
          have hkk : (k' + 1) * mulOutSize (ρ 30 + 1) (ρ 30) = mulOutSize (ρ 30 + 1) (ρ 30) + k' * mulOutSize (ρ 30 + 1) (ρ 30) := by
            rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
          omega
      rw [hp1, hcb]
    rw [hout] at efull
    have h2_34 : ρ2 34 = mulOutResOff (ρ 30) := by simp only [ρ2, ρ1]; rw [setR_ne (by decide), setR_ne (by decide), h34]
    have h3_33 : ρ3 33 = mulOutSize (ρ 31) (ρ 30) := by simp only [ρ3, ρ2, ρ1]; rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), h33]
    rw [h1_37, h2_34, h3_33, h4_36] at hc1
    refine ⟨ρ', hz', fun i h1 h2 => (hmid' i h1 h2).trans (h8_mid i h1 h2), h35', h36', h37', ⟨c1 + c2 + 4, ?_, efull⟩⟩
    have hmul : (k + 1) * (ρ 30 * (ρ 31 * (9312 * m + 1610) + 7500 * m + 4300) + 800 * m + 600) =
        (ρ 30 * (ρ 31 * (9312 * m + 1610) + 7500 * m + 4300) + 800 * m + 600) +
        k * (ρ 30 * (ρ 31 * (9312 * m + 1610) + 7500 * m + 4300) + 800 * m + 600) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    omega

/-- Load `r33 ← mulOutSize (w + 1) w` and `r34 ← mulOutResOff w` without disturbing `r32 = p`
    (starting with `r33 = r34 = r35 = 0, ZeroLt 26 ρ`). -/
def loadPowParams37 : Stmt 37 :=
  .seq (addCopies 32 35 0 1)
  (.seq (zeroReg 32)
  (.seq loadMulOutParams37
  (.seq (addCopies 33 34 0 1)
  (.seq (zeroReg 33)
  (.seq (addCopies 32 33 0 1)
  (.seq (zeroReg 32)
  (.seq (addCopies 35 32 0 1)
        (zeroReg 35))))))))

theorem loadPowParams37_spec {m : Nat} {w : List OutSym} (ρ : Regs 37) (pos : Nat)
    (hz : ZeroLt 26 ρ) (hWpos : 1 ≤ ρ 30) (hW1eq : ρ 31 = ρ 30 + 1)
    (h33 : ρ 33 = 0) (h34 : ρ 34 = 0) (h35 : ρ 35 = 0)
    (hpm : ρ 32 ≤ m) (hsz_le : mulOutSize (ρ 31) (ρ 30) ≤ m) :
    Runs w loadPowParams37 ρ pos
      (setR (setR ρ 33 (mulOutSize (ρ 31) (ρ 30))) 34 (mulOutResOff (ρ 30))) pos
      (ρ 30 * (60 * m + 60) + 600 * m + 400) [] := by
  have hoff_le : mulOutResOff (ρ 30) ≤ m := by
    have := mulOutResOff_add_le (ρ 30) hWpos; rw [← hW1eq] at this; omega
  have s1 := addCopies_spec (w := w) 32 35 0 (by decide) (by decide) (by decide) 1 ρ pos (hz 0 (by decide))
  set ρ1 := setR ρ 35 (ρ 35 + 1 * ρ 32)
  have s2 := zeroReg_spec (w := w) 32 (ρ1 32) ρ1 pos rfl
  set ρ2 := setR ρ1 32 0
  have h2_z : ZeroLt 26 ρ2 := fun i hi => by
    simp only [ρ2, ρ1]; rw [setR_ne (by show i.val ≠ 32; omega), setR_ne (by show i.val ≠ 35; omega), hz i hi]
  have h2_30 : ρ2 30 = ρ 30 := by simp only [ρ2, ρ1]; rw [setR_ne (by decide), setR_ne (by decide)]
  have h2_31 : ρ2 31 = ρ 31 := by simp only [ρ2, ρ1]; rw [setR_ne (by decide), setR_ne (by decide)]
  have h2_32 : ρ2 32 = 0 := by simp only [ρ2, setR_same]
  have h2_33 : ρ2 33 = 0 := by simp only [ρ2, ρ1]; rw [setR_ne (by decide), setR_ne (by decide), h33]
  have s3 := loadMulOutParams37_spec (m := m) (w := w) ρ2 pos h2_z
    (by rw [h2_30]; exact hWpos) (by rw [h2_31, h2_30]; exact hW1eq) h2_32 h2_33
    (by rw [h2_31, h2_30]; exact hsz_le)
  rw [h2_30, h2_31] at s3
  set ρ3 := setR (setR ρ2 32 (mulOutSize (ρ 31) (ρ 30))) 33 (mulOutResOff (ρ 30))
  have s4 := addCopies_spec (w := w) 33 34 0 (by decide) (by decide) (by decide) 1 ρ3 pos
    (by simp only [ρ3]; rw [setR_ne (by decide), setR_ne (by decide), h2_z 0 (by decide)])
  set ρ4 := setR ρ3 34 (ρ3 34 + 1 * ρ3 33)
  have s5 := zeroReg_spec (w := w) 33 (ρ4 33) ρ4 pos rfl
  set ρ5 := setR ρ4 33 0
  have s6 := addCopies_spec (w := w) 32 33 0 (by decide) (by decide) (by decide) 1 ρ5 pos
    (by simp only [ρ5, ρ4, ρ3]; rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), h2_z 0 (by decide)])
  set ρ6 := setR ρ5 33 (ρ5 33 + 1 * ρ5 32)
  have s7 := zeroReg_spec (w := w) 32 (ρ6 32) ρ6 pos rfl
  set ρ7 := setR ρ6 32 0
  have s8 := addCopies_spec (w := w) 35 32 0 (by decide) (by decide) (by decide) 1 ρ7 pos
    (by simp only [ρ7, ρ6, ρ5, ρ4, ρ3]; rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), h2_z 0 (by decide)])
  set ρ8 := setR ρ7 32 (ρ7 32 + 1 * ρ7 35)
  have s9 := zeroReg_spec (w := w) 35 (ρ8 35) ρ8 pos rfl
  set ρ9 := setR ρ8 35 0
  have hfin : ρ9 = setR (setR ρ 33 (mulOutSize (ρ 31) (ρ 30))) 34 (mulOutResOff (ρ 30)) := by
    funext i
    by_cases h35i : i.val = 35
    · have : i = 35 := Fin.ext h35i; subst this; simp only [ρ9]; rw [setR_same, setR_ne (by decide), setR_ne (by decide), h35]
    · by_cases h34i : i.val = 34
      · have : i = 34 := Fin.ext h34i; subst this
        simp only [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4]
        rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide),
            setR_ne (by decide), setR_same, setR_same]
        simp only [ρ3]; rw [setR_ne (by decide), setR_ne (by decide), setR_same]
        simp only [ρ2, ρ1]; rw [setR_ne (by decide), setR_ne (by decide), h34]; omega
      · by_cases h33i : i.val = 33
        · have : i = 33 := Fin.ext h33i; subst this
          simp only [ρ9, ρ8, ρ7, ρ6]
          rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_same,
              setR_ne (by decide), setR_same]
          simp only [ρ5, setR_same]; rw [setR_ne (by decide)]
          simp only [ρ4, ρ3]; rw [setR_ne (by decide), setR_ne (by decide), setR_same]; omega
        · by_cases h32i : i.val = 32
          · have : i = 32 := Fin.ext h32i; subst this
            simp only [ρ9, ρ8]; rw [setR_ne (by decide), setR_same, setR_ne (by decide), setR_ne (by decide)]
            simp only [ρ7, setR_same]; rw [setR_ne (by decide)]
            simp only [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]
            rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide),
                setR_ne (by decide), setR_ne (by decide), setR_same, h35]; omega
          · simp only [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]
            rw [setR_ne h35i, setR_ne h32i, setR_ne h32i, setR_ne h33i, setR_ne h33i,
                setR_ne h34i, setR_ne h33i, setR_ne h32i, setR_ne h32i, setR_ne h35i,
                setR_ne h34i, setR_ne h33i]
  have h1_32 : ρ1 32 = ρ 32 := by simp only [ρ1]; rw [setR_ne (by decide)]
  have h3_33 : ρ3 33 = mulOutResOff (ρ 30) := by simp only [ρ3, setR_same]
  have h4_33 : ρ4 33 = mulOutResOff (ρ 30) := by simp only [ρ4]; rw [setR_ne (by decide), h3_33]
  have h5_32 : ρ5 32 = mulOutSize (ρ 31) (ρ 30) := by simp only [ρ5, ρ4, ρ3]; rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_same]
  have h6_32 : ρ6 32 = mulOutSize (ρ 31) (ρ 30) := by simp only [ρ6]; rw [setR_ne (by decide), h5_32]
  have h7_35 : ρ7 35 = ρ 32 := by
    simp only [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]
    rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide),
        setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_same, h35]; omega
  have h8_35 : ρ8 35 = ρ 32 := by simp only [ρ8]; rw [setR_ne (by decide), h7_35]
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5
    (runs_seq s6 (runs_seq s7 (runs_seq s8 s9)))))))
  simp only [List.nil_append] at hseq
  rw [hfin, h1_32, h3_33, h4_33, h5_32, h6_32, h7_35, h8_35] at hseq
  exact runs_mono (by omega) hseq

/-- Emit `powA ++ copyG (powRes) Tb w` (or `powA ++ (copyG ...).reverse` if `revCopy = true`)
    in `Stmt 37`. Precondition: `33 = mulOutSize (w+1) w`, `34 = mulOutResOff w`, `35 = 36 = 37 = 0`. -/
def emitPowFwdCopy37 (revCopy : Bool) : Stmt 37 :=
  .seq (emitX37 32)
  (.seq (addCopies 32 37 0 1)
  (.seq (addCopies 31 37 0 1)
  (.seq (emitMulOutW37 32 27 28 30 31 37)
  (.seq (addCopies 37 36 0 1)
  (.seq (addCopies 34 36 0 1)
  (.seq (addCopies 33 37 0 1)
  (.seq (addCopies 26 35 0 1)
  (.seq emitSqGFwd37
  (.seq (if revCopy then emitCopyRev37 36 29 30 else emitCopy37 36 29 30)
  (.seq (zeroReg 36)
        (zeroReg 37)))))))))))

theorem emitPowFwdCopy37_spec {m : Nat} {w : List OutSym} (revCopy : Bool)
    (ρ : Regs 37) (pos : Nat) (hz : ZeroLt 26 ρ)
    (hWpos : 1 ≤ ρ 30) (hW1eq : ρ 31 = ρ 30 + 1)
    (h33 : ρ 33 = mulOutSize (ρ 31) (ρ 30)) (h34 : ρ 34 = mulOutResOff (ρ 30))
    (h35 : ρ 35 = 0) (h36 : ρ 36 = 0) (h37 : ρ 37 = 0)
    (hAbm : ρ 27 + ρ 30 ≤ m) (hNrm : ρ 28 + ρ 31 ≤ m) (hTbm : ρ 29 + ρ 30 ≤ m)
    (hPm : ρ 32 + powSize (ρ 30) (ρ 26) ≤ m)
    (hAbP : Out (ρ 27) (ρ 30) (ρ 32) (powSize (ρ 30) (ρ 26)))
    (hNrP : Out (ρ 28) (ρ 31) (ρ 32) (powSize (ρ 30) (ρ 26)))
    (hTbP : Out (ρ 29) (ρ 30) (ρ 32) (powSize (ρ 30) (ρ 26))) :
    Runs w (emitPowFwdCopy37 revCopy) ρ pos ρ pos
      ((ρ 26 + 1) * (ρ 30 * (ρ 31 * (9312 * m + 1556) + 7100 * m + 4000) + 400 * m + 300) +
       ρ 30 * (192 * m + 40) + 600 * m + 500)
      (encodeQuantumGates (compile m (powA (ρ 27) (ρ 28) (ρ 30) (ρ 26) (ρ 32) ++
        (if revCopy then (copyG (powRes (ρ 30) (ρ 26) (ρ 32)) (ρ 29) (ρ 30)).reverse
         else copyG (powRes (ρ 30) (ρ 26) (ρ 32)) (ρ 29) (ρ 30))))) := by
  have hps : powSize (ρ 30) (ρ 26) = ρ 31 + mulOutSize (ρ 31) (ρ 30) + ρ 26 * mulOutSize (ρ 31) (ρ 30) := by
    unfold powSize; rw [hW1eq]
  have hms_ge : mulOutResOff (ρ 30) + ρ 31 ≤ mulOutSize (ρ 31) (ρ 30) := by
    rw [hW1eq]; exact mulOutResOff_add_le (ρ 30) hWpos
  have hpres : powRes (ρ 30) (ρ 26) (ρ 32) =
      ρ 32 + ρ 31 + ρ 26 * mulOutSize (ρ 31) (ρ 30) + mulOutResOff (ρ 30) := by
    rw [hW1eq]; exact powRes_closed (ρ 30) (ρ 26) (ρ 32) hWpos
  have hpres_loc := powRes_loc (ρ 30) (ρ 26) (ρ 32)
  have s1 := emitX37_spec (m := m) (w := w) 32 (by decide) ρ pos hz (by omega)
  have s2 := addCopies_spec (w := w) 32 37 0 (by decide) (by decide) (by decide) 1 ρ pos (hz 0 (by decide))
  set ρ2 := setR ρ 37 (ρ 37 + 1 * ρ 32)
  have s3 := addCopies_spec (w := w) 31 37 0 (by decide) (by decide) (by decide) 1 ρ2 pos
    (by simp only [ρ2]; rw [setR_ne (by decide), hz 0 (by decide)])
  set ρ3 := setR ρ2 37 (ρ2 37 + 1 * ρ2 31)
  have h3_z : ZeroLt 26 ρ3 := fun i hi => by
    simp only [ρ3, ρ2]; rw [setR_ne (by show i.val ≠ 37; omega), setR_ne (by show i.val ≠ 37; omega), hz i hi]
  have h3_lo : ∀ i : Fin 38, i.val < 37 → ρ3 i = ρ i := fun i hi => by
    simp only [ρ3, ρ2]; rw [setR_ne (by show i.val ≠ 37; omega), setR_ne (by show i.val ≠ 37; omega)]
  have h3_37 : ρ3 37 = ρ 32 + ρ 31 := by
    have h2_37 : ρ2 37 = ρ 32 := by simp only [ρ2, setR_same, h37]; omega
    simp only [ρ3, setR_same, h2_37]; simp only [ρ2]; rw [setR_ne (by decide)]; omega
  have s4 := emitMulOutW37_spec (m := m) (w := w) 32 27 28 30 31 37
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ3 pos h3_z
    (by rw [h3_lo 30 (by decide)]; exact hWpos)
    (by rw [h3_lo 31 (by decide), h3_lo 30 (by decide)]; exact hW1eq)
    (by rw [h3_lo 32 (by decide), h3_lo 31 (by decide)]; omega)
    (by rw [h3_lo 27 (by decide), h3_lo 30 (by decide)]; exact hAbm)
    (by rw [h3_lo 28 (by decide), h3_lo 31 (by decide)]; exact hNrm)
    (by rw [h3_37, h3_lo 31 (by decide), h3_lo 30 (by decide)]; omega)
    (by rw [h3_lo 32 (by decide), h3_lo 31 (by decide), h3_37]; unfold Out; left; omega)
    (by rw [h3_lo 27 (by decide), h3_lo 30 (by decide), h3_37, h3_lo 31 (by decide)]; unfold Out at hAbP ⊢; omega)
    (by rw [h3_lo 28 (by decide), h3_lo 31 (by decide), h3_37, h3_lo 30 (by decide)]; unfold Out at hNrP ⊢; omega)
  rw [h3_lo 32 (by decide), h3_lo 27 (by decide), h3_lo 28 (by decide),
      h3_lo 30 (by decide), h3_lo 31 (by decide), h3_37] at s4
  have s5 := addCopies_spec (w := w) 37 36 0 (by decide) (by decide) (by decide) 1 ρ3 pos (h3_z 0 (by decide))
  set ρ5 := setR ρ3 36 (ρ3 36 + 1 * ρ3 37)
  have s6 := addCopies_spec (w := w) 34 36 0 (by decide) (by decide) (by decide) 1 ρ5 pos
    (by simp only [ρ5]; rw [setR_ne (by decide), h3_z 0 (by decide)])
  set ρ6 := setR ρ5 36 (ρ5 36 + 1 * ρ5 34)
  have s7 := addCopies_spec (w := w) 33 37 0 (by decide) (by decide) (by decide) 1 ρ6 pos
    (by simp only [ρ6, ρ5]; rw [setR_ne (by decide), setR_ne (by decide), h3_z 0 (by decide)])
  set ρ7 := setR ρ6 37 (ρ6 37 + 1 * ρ6 33)
  have s8 := addCopies_spec (w := w) 26 35 0 (by decide) (by decide) (by decide) 1 ρ7 pos
    (by simp only [ρ7, ρ6, ρ5]; rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), h3_z 0 (by decide)])
  set ρ8 := setR ρ7 35 (ρ7 35 + 1 * ρ7 26)
  have h8_z : ZeroLt 26 ρ8 := fun i hi => by
    simp only [ρ8, ρ7, ρ6, ρ5]
    rw [setR_ne (by show i.val ≠ 35; omega), setR_ne (by show i.val ≠ 37; omega),
        setR_ne (by show i.val ≠ 36; omega), setR_ne (by show i.val ≠ 36; omega), h3_z i hi]
  have h8_mid : ∀ i : Fin 38, i.val < 35 → ρ8 i = ρ i := fun i hi => by
    simp only [ρ8, ρ7, ρ6, ρ5]
    rw [setR_ne (by show i.val ≠ 35; omega), setR_ne (by show i.val ≠ 37; omega),
        setR_ne (by show i.val ≠ 36; omega), setR_ne (by show i.val ≠ 36; omega), h3_lo i (by omega)]
  have h8_35 : ρ8 35 = ρ 26 := by
    simp only [ρ8, setR_same, ρ7, ρ6, ρ5]
    rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide),
        setR_ne (by decide), setR_ne (by decide), setR_ne (by decide),
        h3_lo 35 (by decide), h3_lo 26 (by decide), h35]; omega
  have h8_36 : ρ8 36 = mulOutRes (ρ 31) (ρ 30) (ρ 32 + ρ 31) := by
    simp only [ρ8, ρ7, ρ6]; rw [setR_ne (by decide), setR_ne (by decide), setR_same]
    have h5_36 : ρ5 36 = ρ 32 + ρ 31 := by
      simp only [ρ5, setR_same, h3_lo 36 (by decide), h36, h3_37]; omega
    have h5_34 : ρ5 34 = mulOutResOff (ρ 30) := by simp only [ρ5]; rw [setR_ne (by decide), h3_lo 34 (by decide), h34]
    rw [h5_36, h5_34, Nat.one_mul, hW1eq, mulOutRes_w_closed (ρ 30) _ hWpos]
  have h8_37 : ρ8 37 = ρ 32 + ρ 31 + mulOutSize (ρ 31) (ρ 30) := by
    simp only [ρ8, ρ7]; rw [setR_ne (by decide), setR_same]
    have h6_37 : ρ6 37 = ρ 32 + ρ 31 := by simp only [ρ6, ρ5]; rw [setR_ne (by decide), setR_ne (by decide), h3_37]
    have h6_33 : ρ6 33 = mulOutSize (ρ 31) (ρ 30) := by simp only [ρ6, ρ5]; rw [setR_ne (by decide), setR_ne (by decide), h3_lo 33 (by decide), h33]
    rw [h6_37, h6_33, Nat.one_mul]
  have s9_spec := emitSqGFwd37_spec (m := m) (w := w) (ρ 26)
    (mulOutRes (ρ 31) (ρ 30) (ρ 32 + ρ 31)) (ρ 32 + ρ 31 + mulOutSize (ρ 31) (ρ 30)) ρ8 pos
    h8_z (by rw [h8_mid 30 (by decide)]; exact hWpos)
    (by rw [h8_mid 31 (by decide), h8_mid 30 (by decide)]; exact hW1eq)
    (by rw [h8_mid 33 (by decide), h8_mid 31 (by decide), h8_mid 30 (by decide)]; exact h33)
    (by rw [h8_mid 34 (by decide), h8_mid 30 (by decide)]; exact h34)
    h8_35 h8_36 h8_37
    (by rw [h8_mid 31 (by decide), hW1eq, mulOutRes_w_closed (ρ 30) _ hWpos]; rw [← hW1eq]; omega)
    (by rw [h8_mid 28 (by decide), h8_mid 31 (by decide)]; exact hNrm)
    (by rw [h8_mid 31 (by decide), h8_mid 30 (by decide)]; omega)
    (by rw [h8_mid 31 (by decide), h8_mid 30 (by decide), hW1eq, mulOutRes_w_closed (ρ 30) _ hWpos]; unfold Out; left; rw [← hW1eq]; omega)
    (by rw [h8_mid 28 (by decide), h8_mid 31 (by decide), h8_mid 30 (by decide)]; unfold Out at hNrP ⊢; omega)
  obtain ⟨ρ9, h9_z, h9_mid, h9_35, h9_36, h9_37, s9⟩ := s9_spec
  rw [h8_mid 28 (by decide), h8_mid 30 (by decide), h8_mid 31 (by decide)] at s9
  rw [h8_mid 30 (by decide)] at h9_36
  rw [h8_mid 30 (by decide), h8_mid 31 (by decide)] at h9_37
  have h9_mid' : ∀ i : Fin 38, 26 ≤ i.val → i.val < 35 → ρ9 i = ρ i := fun i h1 h2 => (h9_mid i h1 h2).trans (h8_mid i h2)
  have h9_36' : ρ9 36 = powRes (ρ 30) (ρ 26) (ρ 32) := by
    rw [h9_36, hW1eq]; rfl
  have s10 : Runs w (if revCopy then emitCopyRev37 36 29 30 else emitCopy37 36 29 30) ρ9 pos ρ9 pos
      (ρ 30 * (192 * m + 40) + 220 * m + 180)
      (encodeQuantumGates (compile m
        (if revCopy then (copyG (powRes (ρ 30) (ρ 26) (ρ 32)) (ρ 29) (ρ 30)).reverse
         else copyG (powRes (ρ 30) (ρ 26) (ρ 32)) (ρ 29) (ρ 30)))) := by
    cases revCopy with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h := emitCopy37_spec (m := m) (w := w) 36 29 30 (by decide) (by decide) (by decide) ρ9 pos h9_z
        (by rw [h9_36', h9_mid' 30 (by decide) (by decide)]; omega)
        (by rw [h9_mid' 29 (by decide) (by decide), h9_mid' 30 (by decide) (by decide)]; exact hTbm)
        (by rw [h9_36', h9_mid' 29 (by decide) (by decide)]; unfold Out at hTbP; omega)
      rw [h9_36', h9_mid' 29 (by decide) (by decide), h9_mid' 30 (by decide) (by decide)] at h
      have hm : ρ 30 * (192 * m + 27) ≤ ρ 30 * (192 * m + 40) := Nat.mul_le_mul_left _ (by omega)
      exact runs_mono (by omega) h
    | true =>
      simp only [↓reduceIte]
      have h := emitCopyRev37_spec (m := m) (w := w) 36 29 30 (by decide) (by decide) (by decide) ρ9 pos h9_z
        (by rw [h9_36', h9_mid' 30 (by decide) (by decide)]; omega)
        (by rw [h9_mid' 29 (by decide) (by decide), h9_mid' 30 (by decide) (by decide)]; exact hTbm)
        (by rw [h9_36', h9_mid' 29 (by decide) (by decide)]; unfold Out at hTbP; omega)
      rw [h9_36', h9_mid' 29 (by decide) (by decide), h9_mid' 30 (by decide) (by decide)] at h
      exact h
  have s11 := zeroReg_spec (w := w) 36 (ρ9 36) ρ9 pos rfl
  set ρ11 := setR ρ9 36 0
  have s12 := zeroReg_spec (w := w) 37 (ρ11 37) ρ11 pos rfl
  set ρ12 := setR ρ11 37 0
  have hfin : ρ12 = ρ := by
    funext i
    by_cases hi : i.val < 26
    · simp only [ρ12, ρ11]; rw [setR_ne (by show i.val ≠ 37; omega), setR_ne (by show i.val ≠ 36; omega), h9_z i hi, hz i hi]
    · by_cases hi35 : i.val < 35
      · simp only [ρ12, ρ11]; rw [setR_ne (by show i.val ≠ 37; omega), setR_ne (by show i.val ≠ 36; omega), h9_mid' i (by omega) hi35]
      · have : i.val = 35 ∨ i.val = 36 ∨ i.val = 37 := by omega
        rcases this with h | h | h
        · have : i = 35 := Fin.ext h; subst this; simp only [ρ12, ρ11]; rw [setR_ne (by decide), setR_ne (by decide), h9_35, h35]
        · have : i = 36 := Fin.ext h; subst this; simp only [ρ12, ρ11]; rw [setR_ne (by decide), setR_same, h36]
        · have : i = 37 := Fin.ext h; subst this; simp only [ρ12, setR_same, h37]
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6
    (runs_seq s7 (runs_seq s8 (runs_seq s9 (runs_seq s10 (runs_seq s11 s12))))))))))
  simp only [List.nil_append, List.append_nil] at hseq
  rw [hfin] at hseq
  have hout :
      encodeQuantumGates (compile m [AG.x (ρ 32)]) ++
      (encodeQuantumGates (compile m (mulOutG (ρ 32) (ρ 27) (ρ 30) (ρ 28) (ρ 31) (ρ 32 + ρ 31))) ++
       (encodeQuantumGates (compile m (sqG (ρ 28) (ρ 30) (mulOutRes (ρ 31) (ρ 30) (ρ 32 + ρ 31)) (ρ 26) (ρ 32 + ρ 31 + mulOutSize (ρ 31) (ρ 30)))) ++
        encodeQuantumGates (compile m
          (if revCopy then (copyG (powRes (ρ 30) (ρ 26) (ρ 32)) (ρ 29) (ρ 30)).reverse
           else copyG (powRes (ρ 30) (ρ 26) (ρ 32)) (ρ 29) (ρ 30))))) =
      encodeQuantumGates (compile m (powA (ρ 27) (ρ 28) (ρ 30) (ρ 26) (ρ 32) ++
        (if revCopy then (copyG (powRes (ρ 30) (ρ 26) (ρ 32)) (ρ 29) (ρ 30)).reverse
         else copyG (powRes (ρ 30) (ρ 26) (ρ 32)) (ρ 29) (ρ 30)))) := by
    unfold powA; rw [hW1eq]; simp only [encodeQuantumGates_compile_append, List.append_assoc]
  rw [hout] at hseq
  have h2_31 : ρ2 31 = ρ 31 := by simp only [ρ2]; rw [setR_ne (by decide)]
  have h5_34 : ρ5 34 = mulOutResOff (ρ 30) := by simp only [ρ5]; rw [setR_ne (by decide), h3_lo 34 (by decide), h34]
  have h6_33 : ρ6 33 = mulOutSize (ρ 31) (ρ 30) := by simp only [ρ6, ρ5]; rw [setR_ne (by decide), setR_ne (by decide), h3_lo 33 (by decide), h33]
  have h7_26 : ρ7 26 = ρ 26 := by simp only [ρ7, ρ6, ρ5]; rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), h3_lo 26 (by decide)]
  have h11_37 : ρ11 37 = ρ 32 + ρ 31 + mulOutSize (ρ 31) (ρ 30) + ρ 26 * mulOutSize (ρ 31) (ρ 30) := by
    simp only [ρ11]; rw [setR_ne (by decide), h9_37]
  rw [h2_31, h3_37, h5_34, h6_33, h7_26, h9_36', h11_37] at hseq
  have hmul : (ρ 26 + 1) * (ρ 30 * (ρ 31 * (9312 * m + 1556) + 7100 * m + 4000) + 400 * m + 300) =
      ρ 26 * (ρ 30 * (ρ 31 * (9312 * m + 1556) + 7100 * m + 4000) + 400 * m + 300) +
      (ρ 30 * (ρ 31 * (9312 * m + 1556) + 7100 * m + 4000) + 400 * m + 300) := by
    rw [Nat.add_mul, Nat.one_mul]
  have hj_le : ρ 26 ≤ m := by
    have hms1 : 1 ≤ mulOutSize (ρ 31) (ρ 30) := by rw [hW1eq, mulOutSize_w_closed]; omega
    have : ρ 26 * 1 ≤ ρ 26 * mulOutSize (ρ 31) (ρ 30) := Nat.mul_le_mul_left _ hms1
    omega
  exact runs_mono (by omega) hseq

/-- Emit `(powA Ab Nr w j p).reverse` in `Stmt 37`.
    Precondition: `33 = mulOutSize (w+1) w`, `34 = mulOutResOff w`, `35 = 36 = 37 = 0`. -/
def emitPowARev37 : Stmt 37 :=
  .seq (.ifZ 26 .skip
    (.seq (addCopies 26 35 0 1)
    (.seq (.dec 35)
    (.seq (addCopies 32 37 0 1)
    (.seq (addCopies 31 37 0 1)
    (.seq (addCopies 33 37 0 1)
    (.seq (addCopies 35 0 1 1)
    (.seq (addMulLoop 0 33 37 1 1)
    (.seq emitSqGRevTail37
    (.seq (addCopies 32 36 0 1)
    (.seq (addCopies 31 36 0 1)
    (.seq (addCopies 34 36 0 1)
    (.seq (emitMulOutWRev37 36 36 28 30 31 37)
    (.seq (zeroReg 36)
          (zeroReg 37)))))))))))))))
  (.seq (addCopies 32 37 0 1)
  (.seq (addCopies 31 37 0 1)
  (.seq (emitMulOutWRev37 32 27 28 30 31 37)
  (.seq (zeroReg 37)
        (emitX37 32)))))

theorem emitPowARev37_spec {m : Nat} {w : List OutSym}
    (ρ : Regs 37) (pos : Nat) (hz : ZeroLt 26 ρ)
    (hWpos : 1 ≤ ρ 30) (hW1eq : ρ 31 = ρ 30 + 1)
    (h33 : ρ 33 = mulOutSize (ρ 31) (ρ 30)) (h34 : ρ 34 = mulOutResOff (ρ 30))
    (h35 : ρ 35 = 0) (h36 : ρ 36 = 0) (h37 : ρ 37 = 0)
    (hAbm : ρ 27 + ρ 30 ≤ m) (hNrm : ρ 28 + ρ 31 ≤ m)
    (hPm : ρ 32 + powSize (ρ 30) (ρ 26) ≤ m)
    (hAbP : Out (ρ 27) (ρ 30) (ρ 32) (powSize (ρ 30) (ρ 26)))
    (hNrP : Out (ρ 28) (ρ 31) (ρ 32) (powSize (ρ 30) (ρ 26))) :
    Runs w emitPowARev37 ρ pos ρ pos
      ((ρ 26 + 1) * (ρ 30 * (ρ 31 * (9312 * m + 1610) + 7500 * m + 4300) + 900 * m + 700) + 500 * m + 400)
      (encodeQuantumGates (compile m (powA (ρ 27) (ρ 28) (ρ 30) (ρ 26) (ρ 32)).reverse)) := by
  have hps : powSize (ρ 30) (ρ 26) = ρ 31 + mulOutSize (ρ 31) (ρ 30) + ρ 26 * mulOutSize (ρ 31) (ρ 30) := by
    unfold powSize; rw [hW1eq]
  have hms_ge : mulOutResOff (ρ 30) + ρ 31 ≤ mulOutSize (ρ 31) (ρ 30) := by
    rw [hW1eq]; exact mulOutResOff_add_le (ρ 30) hWpos
  have sSq : Runs w
      (.ifZ 26 .skip
        (.seq (addCopies 26 35 0 1)
        (.seq (.dec 35)
        (.seq (addCopies 32 37 0 1)
        (.seq (addCopies 31 37 0 1)
        (.seq (addCopies 33 37 0 1)
        (.seq (addCopies 35 0 1 1)
        (.seq (addMulLoop 0 33 37 1 1)
        (.seq emitSqGRevTail37
        (.seq (addCopies 32 36 0 1)
        (.seq (addCopies 31 36 0 1)
        (.seq (addCopies 34 36 0 1)
        (.seq (emitMulOutWRev37 36 36 28 30 31 37)
        (.seq (zeroReg 36)
              (zeroReg 37)))))))))))))))
      ρ pos ρ pos
      (ρ 26 * (ρ 30 * (ρ 31 * (9312 * m + 1610) + 7500 * m + 4300) + 900 * m + 700) + 10)
      (encodeQuantumGates (compile m (sqG (ρ 28) (ρ 30) (mulOutRes (ρ 31) (ρ 30) (ρ 32 + ρ 31)) (ρ 26) (ρ 32 + ρ 31 + mulOutSize (ρ 31) (ρ 30))).reverse)) := by
    cases hj : ρ 26 with
    | zero =>
      simp only [sqG, List.reverse_nil, compile, List.flatMap_nil, encodeQuantumGates, List.flatMap_nil]
      exact ⟨2, by omega, Exec.ifZT hj (Exec.skip ρ pos)⟩
    | succ k =>
      have hk1 : (k + 1) * mulOutSize (ρ 31) (ρ 30) = mulOutSize (ρ 31) (ρ 30) + k * mulOutSize (ρ 31) (ρ 30) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      have h1 := addCopies_spec (w := w) 26 35 0 (by decide) (by decide) (by decide) 1 ρ pos (hz 0 (by decide))
      set ρ1 := setR ρ 35 (ρ 35 + 1 * ρ 26)
      have h2 := runs_dec (w := w) 35 ρ1 pos
      set ρ2 := setR ρ1 35 (ρ1 35 - 1)
      have h2_35 : ρ2 35 = k := by simp only [ρ2, ρ1, setR_same, h35, hj]; omega
      have h3 := addCopies_spec (w := w) 32 37 0 (by decide) (by decide) (by decide) 1 ρ2 pos
        (by simp only [ρ2, ρ1]; rw [setR_ne (by decide), setR_ne (by decide), hz 0 (by decide)])
      set ρ3 := setR ρ2 37 (ρ2 37 + 1 * ρ2 32)
      have h4 := addCopies_spec (w := w) 31 37 0 (by decide) (by decide) (by decide) 1 ρ3 pos
        (by simp only [ρ3, ρ2, ρ1]; rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), hz 0 (by decide)])
      set ρ4 := setR ρ3 37 (ρ3 37 + 1 * ρ3 31)
      have h5 := addCopies_spec (w := w) 33 37 0 (by decide) (by decide) (by decide) 1 ρ4 pos
        (by simp only [ρ4, ρ3, ρ2, ρ1]; rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), hz 0 (by decide)])
      set ρ5 := setR ρ4 37 (ρ4 37 + 1 * ρ4 33)
      have h6 := addCopies_spec (w := w) 35 0 1 (by decide) (by decide) (by decide) 1 ρ5 pos
        (by simp only [ρ5, ρ4, ρ3, ρ2, ρ1]; rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), hz 1 (by decide)])
      set ρ6 := setR ρ5 0 (ρ5 0 + 1 * ρ5 35)
      have h6_0 : ρ6 0 = k := by
        have h5_35 : ρ5 35 = k := by simp only [ρ5, ρ4, ρ3]; rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), h2_35]
        simp only [ρ6, setR_same, h5_35]
        simp only [ρ5, ρ4, ρ3, ρ2, ρ1]
        rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), hz 0 (by decide)]; omega
      have h6_1 : ρ6 1 = 0 := by
        simp only [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]
        rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), hz 1 (by decide)]
      have h7 := addMulLoop_spec (w := w) 0 33 37 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 1
        k ρ6 pos h6_0 h6_1
      set ρ7 := setR (setR ρ6 0 0) 37 (ρ6 37 + 1 * k * ρ6 33)
      have h7_z : ZeroLt 26 ρ7 := fun i hi => by
        by_cases h0 : i.val = 0
        · have : i = 0 := Fin.ext h0; subst this; simp only [ρ7]; rw [setR_ne (by decide), setR_same]
        · simp only [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]
          rw [setR_ne (by show i.val ≠ 37; omega), setR_ne h0, setR_ne h0,
              setR_ne (by show i.val ≠ 37; omega), setR_ne (by show i.val ≠ 37; omega),
              setR_ne (by show i.val ≠ 37; omega), setR_ne (by show i.val ≠ 35; omega),
              setR_ne (by show i.val ≠ 35; omega), hz i hi]
      have h7_mid : ∀ i : Fin 38, 26 ≤ i.val → i.val < 35 → ρ7 i = ρ i := fun i h1 h2 => by
        simp only [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]
        rw [setR_ne (by show i.val ≠ 37; omega), setR_ne (by show i.val ≠ 0; omega),
            setR_ne (by show i.val ≠ 0; omega), setR_ne (by show i.val ≠ 37; omega),
            setR_ne (by show i.val ≠ 37; omega), setR_ne (by show i.val ≠ 37; omega),
            setR_ne (by show i.val ≠ 35; omega), setR_ne (by show i.val ≠ 35; omega)]
      have h7_35 : ρ7 35 = k := by
        simp only [ρ7, ρ6, ρ5, ρ4, ρ3]
        rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide),
            setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), h2_35]
      have h7_36 : ρ7 36 = 0 := by
        simp only [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]
        rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide),
            setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), h36]
      have h7_37 : ρ7 37 = (ρ 32 + ρ 31 + mulOutSize (ρ 31) (ρ 30)) + k * mulOutSize (ρ 31) (ρ 30) := by
        simp only [ρ7, setR_same]
        have h6_33 : ρ6 33 = mulOutSize (ρ 31) (ρ 30) := by
          simp only [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]
          rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide),
              setR_ne (by decide), setR_ne (by decide), h33]
        have h6_37 : ρ6 37 = ρ 32 + ρ 31 + mulOutSize (ρ 31) (ρ 30) := by
          simp only [ρ6]; rw [setR_ne (by decide)]
          have h3_37 : ρ3 37 = ρ 32 := by
            simp only [ρ3, setR_same, ρ2, ρ1]; rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), h37]; omega
          have h4_37 : ρ4 37 = ρ 32 + ρ 31 := by
            have h3_31 : ρ3 31 = ρ 31 := by simp only [ρ3, ρ2, ρ1]; rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide)]
            simp only [ρ4, setR_same, h3_37, h3_31]; omega
          have h4_33 : ρ4 33 = mulOutSize (ρ 31) (ρ 30) := by
            simp only [ρ4, ρ3, ρ2, ρ1]; rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), h33]
          simp only [ρ5, setR_same, h4_37, h4_33]; omega
        rw [h6_37, h6_33, Nat.one_mul]
      have h8_spec := emitSqGRevTail37_spec (m := m) (w := w) k (ρ 32 + ρ 31 + mulOutSize (ρ 31) (ρ 30)) ρ7 pos
        h7_z (by rw [h7_mid 30 (by decide) (by decide)]; exact hWpos)
        (by rw [h7_mid 31 (by decide) (by decide), h7_mid 30 (by decide) (by decide)]; exact hW1eq)
        (by rw [h7_mid 33 (by decide) (by decide), h7_mid 31 (by decide) (by decide), h7_mid 30 (by decide) (by decide)]; exact h33)
        (by rw [h7_mid 34 (by decide) (by decide), h7_mid 30 (by decide) (by decide)]; exact h34)
        h7_35 h7_36
        (by rw [h7_mid 31 (by decide) (by decide), h7_mid 30 (by decide) (by decide)]; exact h7_37)
        (by rw [h7_mid 28 (by decide) (by decide), h7_mid 31 (by decide) (by decide)]; exact hNrm)
        (by rw [h7_mid 31 (by decide) (by decide), h7_mid 30 (by decide) (by decide)]; rw [hj] at hps hPm; omega)
        (by rw [h7_mid 28 (by decide) (by decide), h7_mid 31 (by decide) (by decide), h7_mid 30 (by decide) (by decide)]; rw [hj] at hps hNrP; unfold Out at hNrP ⊢; omega)
      obtain ⟨ρ8, h8_z, h8_mid, h8_35, h8_36, h8_37, h8⟩ := h8_spec
      rw [h7_mid 28 (by decide) (by decide), h7_mid 30 (by decide) (by decide), h7_mid 31 (by decide) (by decide)] at h8
      have h8_mid' : ∀ i : Fin 38, 26 ≤ i.val → i.val < 35 → ρ8 i = ρ i := fun i a b => (h8_mid i a b).trans (h7_mid i a b)
      have h9 := addCopies_spec (w := w) 32 36 0 (by decide) (by decide) (by decide) 1 ρ8 pos (h8_z 0 (by decide))
      set ρ9 := setR ρ8 36 (ρ8 36 + 1 * ρ8 32)
      have h10 := addCopies_spec (w := w) 31 36 0 (by decide) (by decide) (by decide) 1 ρ9 pos
        (by simp only [ρ9]; rw [setR_ne (by decide), h8_z 0 (by decide)])
      set ρ10 := setR ρ9 36 (ρ9 36 + 1 * ρ9 31)
      have h11 := addCopies_spec (w := w) 34 36 0 (by decide) (by decide) (by decide) 1 ρ10 pos
        (by simp only [ρ10, ρ9]; rw [setR_ne (by decide), setR_ne (by decide), h8_z 0 (by decide)])
      set ρ11 := setR ρ10 36 (ρ10 36 + 1 * ρ10 34)
      have h11_z : ZeroLt 26 ρ11 := fun i hi => by
        simp only [ρ11, ρ10, ρ9]; rw [setR_ne (by show i.val ≠ 36; omega), setR_ne (by show i.val ≠ 36; omega), setR_ne (by show i.val ≠ 36; omega), h8_z i hi]
      have h11_mid : ∀ i : Fin 38, 26 ≤ i.val → i.val < 35 → ρ11 i = ρ i := fun i a b => by
        simp only [ρ11, ρ10, ρ9]; rw [setR_ne (by show i.val ≠ 36; omega), setR_ne (by show i.val ≠ 36; omega), setR_ne (by show i.val ≠ 36; omega), h8_mid' i a b]
      have h11_36 : ρ11 36 = mulOutRes (ρ 31) (ρ 30) (ρ 32 + ρ 31) := by
        have h9_36 : ρ9 36 = ρ 32 := by simp only [ρ9, setR_same, h8_36, h8_mid' 32 (by decide) (by decide)]; omega
        have h9_31 : ρ9 31 = ρ 31 := by simp only [ρ9]; rw [setR_ne (by decide), h8_mid' 31 (by decide) (by decide)]
        have h10_36 : ρ10 36 = ρ 32 + ρ 31 := by simp only [ρ10, setR_same, h9_36, h9_31]; omega
        have h10_34 : ρ10 34 = mulOutResOff (ρ 30) := by
          simp only [ρ10, ρ9]; rw [setR_ne (by decide), setR_ne (by decide), h8_mid' 34 (by decide) (by decide), h34]
        simp only [ρ11, setR_same, h10_36, h10_34, Nat.one_mul, hW1eq, mulOutRes_w_closed (ρ 30) _ hWpos]
      have h11_37 : ρ11 37 = ρ 32 + ρ 31 + mulOutSize (ρ 31) (ρ 30) := by
        simp only [ρ11, ρ10, ρ9]; rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), h8_37]
      have h12 := emitMulOutWRev37_spec (m := m) (w := w) 36 36 28 30 31 37
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        ρ11 pos h11_z
        (by rw [h11_mid 30 (by decide) (by decide)]; exact hWpos)
        (by rw [h11_mid 31 (by decide) (by decide), h11_mid 30 (by decide) (by decide)]; exact hW1eq)
        (by rw [h11_36, h11_mid 31 (by decide) (by decide), hW1eq, mulOutRes_w_closed (ρ 30) _ hWpos]; rw [← hW1eq]; omega)
        (by rw [h11_36, h11_mid 30 (by decide) (by decide), hW1eq, mulOutRes_w_closed (ρ 30) _ hWpos]; rw [← hW1eq]; omega)
        (by rw [h11_mid 28 (by decide) (by decide), h11_mid 31 (by decide) (by decide)]; exact hNrm)
        (by rw [h11_37, h11_mid 31 (by decide) (by decide), h11_mid 30 (by decide) (by decide)]; rw [hj] at hps hPm; omega)
        (by rw [h11_36, h11_37, h11_mid 31 (by decide) (by decide), hW1eq, mulOutRes_w_closed (ρ 30) _ hWpos]; unfold Out; left; rw [← hW1eq]; omega)
        (by rw [h11_36, h11_37, h11_mid 30 (by decide) (by decide), hW1eq, mulOutRes_w_closed (ρ 30) _ hWpos]; unfold Out; left; rw [← hW1eq]; omega)
        (by rw [h11_mid 28 (by decide) (by decide), h11_mid 31 (by decide) (by decide), h11_mid 30 (by decide) (by decide), h11_37]; rw [hj] at hps hNrP; unfold Out at hNrP ⊢; omega)
      rw [h11_36, h11_37, h11_mid 28 (by decide) (by decide), h11_mid 30 (by decide) (by decide), h11_mid 31 (by decide) (by decide)] at h12
      have h13 := zeroReg_spec (w := w) 36 (ρ11 36) ρ11 pos rfl
      set ρ13 := setR ρ11 36 0
      have h14 := zeroReg_spec (w := w) 37 (ρ13 37) ρ13 pos rfl
      set ρ14 := setR ρ13 37 0
      have hfin : ρ14 = ρ := by
        funext i
        by_cases hi : i.val < 26
        · simp only [ρ14, ρ13]; rw [setR_ne (by show i.val ≠ 37; omega), setR_ne (by show i.val ≠ 36; omega), h11_z i hi, hz i hi]
        · by_cases hi35 : i.val < 35
          · simp only [ρ14, ρ13]; rw [setR_ne (by show i.val ≠ 37; omega), setR_ne (by show i.val ≠ 36; omega), h11_mid i (by omega) hi35]
          · have : i.val = 35 ∨ i.val = 36 ∨ i.val = 37 := by omega
            rcases this with h | h | h
            · have : i = 35 := Fin.ext h; subst this
              simp only [ρ14, ρ13, ρ11, ρ10, ρ9]
              rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), h8_35, h35]
            · have : i = 36 := Fin.ext h; subst this; simp only [ρ14, ρ13]; rw [setR_ne (by decide), setR_same, h36]
            · have : i = 37 := Fin.ext h; subst this; simp only [ρ14, setR_same, h37]
      have hseq := runs_seq h1 (runs_seq h2 (runs_seq h3 (runs_seq h4 (runs_seq h5 (runs_seq h6
        (runs_seq h7 (runs_seq h8 (runs_seq h9 (runs_seq h10 (runs_seq h11 (runs_seq h12 (runs_seq h13 h14))))))))))))
      simp only [List.nil_append, List.append_nil] at hseq
      rw [hfin] at hseq
      have hout :
          encodeQuantumGates (compile m (sqG (ρ 28) (ρ 30)
            (mulOutRes (ρ 31) (ρ 30) (ρ 32 + ρ 31 + mulOutSize (ρ 31) (ρ 30))) k
            (ρ 32 + ρ 31 + mulOutSize (ρ 31) (ρ 30) + mulOutSize (ρ 31) (ρ 30))).reverse) ++
          encodeQuantumGates (compile m (mulOutG
            (mulOutRes (ρ 31) (ρ 30) (ρ 32 + ρ 31)) (mulOutRes (ρ 31) (ρ 30) (ρ 32 + ρ 31))
            (ρ 30) (ρ 28) (ρ 31) (ρ 32 + ρ 31 + mulOutSize (ρ 31) (ρ 30))).reverse) =
          encodeQuantumGates (compile m (sqG (ρ 28) (ρ 30)
            (mulOutRes (ρ 31) (ρ 30) (ρ 32 + ρ 31)) (k + 1)
            (ρ 32 + ρ 31 + mulOutSize (ρ 31) (ρ 30))).reverse) := by
        rw [hW1eq]
        show _ = encodeQuantumGates (compile m (mulOutG
            (mulOutRes (ρ 30 + 1) (ρ 30) (ρ 32 + (ρ 30 + 1))) (mulOutRes (ρ 30 + 1) (ρ 30) (ρ 32 + (ρ 30 + 1)))
            (ρ 30) (ρ 28) (ρ 30 + 1) (ρ 32 + (ρ 30 + 1) + mulOutSize (ρ 30 + 1) (ρ 30)) ++
          sqG (ρ 28) (ρ 30) (mulOutRes (ρ 30 + 1) (ρ 30) (ρ 32 + (ρ 30 + 1) + mulOutSize (ρ 30 + 1) (ρ 30))) k
            (ρ 32 + (ρ 30 + 1) + mulOutSize (ρ 30 + 1) (ρ 30) + mulOutSize (ρ 30 + 1) (ρ 30))).reverse)
        rw [List.reverse_append, encodeQuantumGates_compile_append]
      rw [hout] at hseq
      obtain ⟨c, hc, ex⟩ := hseq
      have h2_32 : ρ2 32 = ρ 32 := by simp only [ρ2, ρ1]; rw [setR_ne (by decide), setR_ne (by decide)]
      have h3_31 : ρ3 31 = ρ 31 := by simp only [ρ3, ρ2, ρ1]; rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide)]
      have h4_33 : ρ4 33 = mulOutSize (ρ 31) (ρ 30) := by simp only [ρ4, ρ3, ρ2, ρ1]; rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), h33]
      have h5_35 : ρ5 35 = k := by simp only [ρ5, ρ4, ρ3]; rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), h2_35]
      have h6_33 : ρ6 33 = mulOutSize (ρ 31) (ρ 30) := by simp only [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; rw [setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), setR_ne (by decide), h33]
      have h8_32 : ρ8 32 = ρ 32 := h8_mid' 32 (by decide) (by decide)
      have h9_31 : ρ9 31 = ρ 31 := by simp only [ρ9]; rw [setR_ne (by decide), h8_mid' 31 (by decide) (by decide)]
      have h10_34 : ρ10 34 = mulOutResOff (ρ 30) := by simp only [ρ10, ρ9]; rw [setR_ne (by decide), setR_ne (by decide), h8_mid' 34 (by decide) (by decide), h34]
      have h13_37 : ρ13 37 = ρ 32 + ρ 31 + mulOutSize (ρ 31) (ρ 30) := by simp only [ρ13]; rw [setR_ne (by decide), h11_37]
      rw [hj, h2_32, h3_31, h4_33, h5_35, h6_33, h8_32, h9_31, h10_34, h11_36, h13_37] at hc
      have hmr_le : mulOutRes (ρ 31) (ρ 30) (ρ 32 + ρ 31) ≤ m := by
        rw [hW1eq, mulOutRes_w_closed (ρ 30) _ hWpos]; rw [← hW1eq]; omega
      have hms1 : 1 ≤ mulOutSize (ρ 31) (ρ 30) := by rw [hW1eq, mulOutSize_w_closed]; omega
      have hk_le : k + 1 ≤ m := by
        have : (k + 1) * 1 ≤ (k + 1) * mulOutSize (ρ 31) (ρ 30) := Nat.mul_le_mul_left _ hms1
        rw [hj] at hps hPm; omega
      have hkmul : k * (1 * (16 * mulOutSize (ρ 31) (ρ 30) + 10) + 10) +
          k * (ρ 30 * (ρ 31 * (9312 * m + 1610) + 7500 * m + 4300) + 800 * m + 600) ≤
          k * (ρ 30 * (ρ 31 * (9312 * m + 1610) + 7500 * m + 4300) + 900 * m + 700) := by
        rw [← Nat.mul_add]; exact Nat.mul_le_mul_left k (by rw [hj] at hps hPm; omega)
      have hsucc : (k + 1) * (ρ 30 * (ρ 31 * (9312 * m + 1610) + 7500 * m + 4300) + 900 * m + 700) =
          k * (ρ 30 * (ρ 31 * (9312 * m + 1610) + 7500 * m + 4300) + 900 * m + 700) +
          (ρ 30 * (ρ 31 * (9312 * m + 1610) + 7500 * m + 4300) + 900 * m + 700) := by
        rw [Nat.add_mul, Nat.one_mul]
      have hne : ρ 26 ≠ 0 := by rw [hj]; exact Nat.succ_ne_zero k
      have hstep : c + 4 ≤ (k + 1) * (ρ 30 * (ρ 31 * (9312 * m + 1610) + 7500 * m + 4300) + 900 * m + 700) + 10 := by
        clear h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 ex hout hfin
          h2_35 h6_0 h6_1 h7_z h7_mid h7_35 h7_36 h7_37 h8_z h8_mid h8_mid' h8_35 h8_36 h8_37
          h11_z h11_mid h11_36 h11_37 h2_32 h3_31 h4_33 h5_35 h6_33 h8_32 h9_31 h10_34 h13_37
          ρ1 ρ2 ρ3 ρ4 ρ5 ρ6 ρ7 ρ8 ρ9 ρ10 ρ11 ρ13 ρ14
        rw [hj] at hps hPm
        omega
      exact ⟨c + 4, hstep, Exec.ifZF hne ex⟩
  have s2 := addCopies_spec (w := w) 32 37 0 (by decide) (by decide) (by decide) 1 ρ pos (hz 0 (by decide))
  set ρ2 := setR ρ 37 (ρ 37 + 1 * ρ 32)
  have s3 := addCopies_spec (w := w) 31 37 0 (by decide) (by decide) (by decide) 1 ρ2 pos
    (by simp only [ρ2]; rw [setR_ne (by decide), hz 0 (by decide)])
  set ρ3 := setR ρ2 37 (ρ2 37 + 1 * ρ2 31)
  have h3_z : ZeroLt 26 ρ3 := fun i hi => by
    simp only [ρ3, ρ2]; rw [setR_ne (by show i.val ≠ 37; omega), setR_ne (by show i.val ≠ 37; omega), hz i hi]
  have h3_lo : ∀ i : Fin 38, i.val < 37 → ρ3 i = ρ i := fun i hi => by
    simp only [ρ3, ρ2]; rw [setR_ne (by show i.val ≠ 37; omega), setR_ne (by show i.val ≠ 37; omega)]
  have h3_37 : ρ3 37 = ρ 32 + ρ 31 := by
    have h2_37 : ρ2 37 = ρ 32 := by simp only [ρ2, setR_same, h37]; omega
    simp only [ρ3, setR_same, h2_37]; simp only [ρ2]; rw [setR_ne (by decide)]; omega
  have s4 := emitMulOutWRev37_spec (m := m) (w := w) 32 27 28 30 31 37
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ3 pos h3_z
    (by rw [h3_lo 30 (by decide)]; exact hWpos)
    (by rw [h3_lo 31 (by decide), h3_lo 30 (by decide)]; exact hW1eq)
    (by rw [h3_lo 32 (by decide), h3_lo 31 (by decide)]; omega)
    (by rw [h3_lo 27 (by decide), h3_lo 30 (by decide)]; exact hAbm)
    (by rw [h3_lo 28 (by decide), h3_lo 31 (by decide)]; exact hNrm)
    (by rw [h3_37, h3_lo 31 (by decide), h3_lo 30 (by decide)]; omega)
    (by rw [h3_lo 32 (by decide), h3_lo 31 (by decide), h3_37]; unfold Out; left; omega)
    (by rw [h3_lo 27 (by decide), h3_lo 30 (by decide), h3_37, h3_lo 31 (by decide)]; unfold Out at hAbP ⊢; omega)
    (by rw [h3_lo 28 (by decide), h3_lo 31 (by decide), h3_37, h3_lo 30 (by decide)]; unfold Out at hNrP ⊢; omega)
  rw [h3_lo 32 (by decide), h3_lo 27 (by decide), h3_lo 28 (by decide),
      h3_lo 30 (by decide), h3_lo 31 (by decide), h3_37] at s4
  have s5 := zeroReg_spec (w := w) 37 (ρ3 37) ρ3 pos rfl
  set ρ5 := setR ρ3 37 0
  have hfin5 : ρ5 = ρ := by
    funext i; by_cases h37i : i.val = 37
    · have : i = 37 := Fin.ext h37i; subst this; simp only [ρ5, setR_same, h37]
    · simp only [ρ5, ρ3, ρ2]; rw [setR_ne h37i, setR_ne h37i, setR_ne h37i]
  rw [hfin5] at s5
  have s6 := emitX37_spec (m := m) (w := w) 32 (by decide) ρ pos hz (by omega)
  have hseq := runs_seq sSq (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 s6))))
  simp only [List.nil_append] at hseq
  have hout :
      encodeQuantumGates (compile m (sqG (ρ 28) (ρ 30) (mulOutRes (ρ 31) (ρ 30) (ρ 32 + ρ 31)) (ρ 26) (ρ 32 + ρ 31 + mulOutSize (ρ 31) (ρ 30))).reverse) ++
      (encodeQuantumGates (compile m (mulOutG (ρ 32) (ρ 27) (ρ 30) (ρ 28) (ρ 31) (ρ 32 + ρ 31)).reverse) ++
       encodeQuantumGates (compile m [AG.x (ρ 32)])) =
      encodeQuantumGates (compile m (powA (ρ 27) (ρ 28) (ρ 30) (ρ 26) (ρ 32)).reverse) := by
    unfold powA; rw [hW1eq]
    simp only [List.reverse_append, List.reverse_singleton, encodeQuantumGates_compile_append, List.append_assoc]
  rw [hout] at hseq
  have h2_31 : ρ2 31 = ρ 31 := by simp only [ρ2]; rw [setR_ne (by decide)]
  rw [h2_31, h3_37] at hseq
  have hmul : (ρ 26 + 1) * (ρ 30 * (ρ 31 * (9312 * m + 1610) + 7500 * m + 4300) + 900 * m + 700) =
      ρ 26 * (ρ 30 * (ρ 31 * (9312 * m + 1610) + 7500 * m + 4300) + 900 * m + 700) +
      (ρ 30 * (ρ 31 * (9312 * m + 1610) + 7500 * m + 4300) + 900 * m + 700) := by
    rw [Nat.add_mul, Nat.one_mul]
  exact runs_mono (by omega) hseq

/-- Unified state-preserving emitter for `powCleanG` (`rev = false`) and `(powCleanG).reverse` (`rev = true`)
    in `Stmt 37`. Inputs: `26 = j, 27 = Ab, 28 = Nr, 29 = Tb, 30 = w, 31 = w+1, 32 = p`,
    with `ZeroLt 26 ρ` and `33..37 = 0`. -/
def emitPowClean37 (rev : Bool) : Stmt 37 :=
  .seq loadPowParams37
  (.seq (emitPowFwdCopy37 rev)
  (.seq emitPowARev37
  (.seq (zeroReg 33)
        (zeroReg 34))))

theorem emitPowClean37_spec {m : Nat} {w : List OutSym} (rev : Bool)
    (ρ : Regs 37) (pos : Nat) (hz : ZeroLt 26 ρ)
    (hWpos : 1 ≤ ρ 30) (hW1eq : ρ 31 = ρ 30 + 1)
    (h33 : ρ 33 = 0) (h34 : ρ 34 = 0) (h35 : ρ 35 = 0) (h36 : ρ 36 = 0) (h37 : ρ 37 = 0)
    (hAbm : ρ 27 + ρ 30 ≤ m) (hNrm : ρ 28 + ρ 31 ≤ m) (hTbm : ρ 29 + ρ 30 ≤ m)
    (hPm : ρ 32 + powSize (ρ 30) (ρ 26) ≤ m)
    (hAbP : Out (ρ 27) (ρ 30) (ρ 32) (powSize (ρ 30) (ρ 26)))
    (hNrP : Out (ρ 28) (ρ 31) (ρ 32) (powSize (ρ 30) (ρ 26)))
    (hTbP : Out (ρ 29) (ρ 30) (ρ 32) (powSize (ρ 30) (ρ 26))) :
    Runs w (emitPowClean37 rev) ρ pos ρ pos
      ((ρ 26 + 1) * (ρ 30 * (ρ 31 * (18624 * m + 3166) + 14600 * m + 8300) + 1300 * m + 1000) +
       ρ 30 * (252 * m + 100) + 1800 * m + 1400)
      (encodeQuantumGates (compile m
        (if rev then (powCleanG (ρ 27) (ρ 28) (ρ 29) (ρ 30) (ρ 26) (ρ 32)).reverse
         else powCleanG (ρ 27) (ρ 28) (ρ 29) (ρ 30) (ρ 26) (ρ 32)))) := by
  have hps : powSize (ρ 30) (ρ 26) = ρ 31 + mulOutSize (ρ 31) (ρ 30) + ρ 26 * mulOutSize (ρ 31) (ρ 30) := by
    unfold powSize; rw [hW1eq]
  have hms_le : mulOutSize (ρ 31) (ρ 30) ≤ m := by omega
  have hoff_le : mulOutResOff (ρ 30) ≤ m := by
    have := mulOutResOff_add_le (ρ 30) hWpos; rw [← hW1eq] at this; omega
  have s1 := loadPowParams37_spec (m := m) (w := w) ρ pos hz hWpos hW1eq h33 h34 h35 (by omega) hms_le
  set ρ1 := setR (setR ρ 33 (mulOutSize (ρ 31) (ρ 30))) 34 (mulOutResOff (ρ 30))
  have h1_z : ZeroLt 26 ρ1 := fun i hi => by
    simp only [ρ1]; rw [setR_ne (by show i.val ≠ 34; omega), setR_ne (by show i.val ≠ 33; omega), hz i hi]
  have h1_lo : ∀ i : Fin 38, i.val < 33 → ρ1 i = ρ i := fun i hi => by
    simp only [ρ1]; rw [setR_ne (by show i.val ≠ 34; omega), setR_ne (by show i.val ≠ 33; omega)]
  have h1_33 : ρ1 33 = mulOutSize (ρ 31) (ρ 30) := by simp only [ρ1]; rw [setR_ne (by decide), setR_same]
  have h1_34 : ρ1 34 = mulOutResOff (ρ 30) := by simp only [ρ1, setR_same]
  have h1_35 : ρ1 35 = 0 := by simp only [ρ1]; rw [setR_ne (by decide), setR_ne (by decide), h35]
  have h1_36 : ρ1 36 = 0 := by simp only [ρ1]; rw [setR_ne (by decide), setR_ne (by decide), h36]
  have h1_37 : ρ1 37 = 0 := by simp only [ρ1]; rw [setR_ne (by decide), setR_ne (by decide), h37]
  have s2 := emitPowFwdCopy37_spec (m := m) (w := w) rev ρ1 pos h1_z
    (by rw [h1_lo 30 (by decide)]; exact hWpos)
    (by rw [h1_lo 31 (by decide), h1_lo 30 (by decide)]; exact hW1eq)
    (by rw [h1_lo 31 (by decide), h1_lo 30 (by decide)]; exact h1_33)
    (by rw [h1_lo 30 (by decide)]; exact h1_34)
    h1_35 h1_36 h1_37
    (by rw [h1_lo 27 (by decide), h1_lo 30 (by decide)]; exact hAbm)
    (by rw [h1_lo 28 (by decide), h1_lo 31 (by decide)]; exact hNrm)
    (by rw [h1_lo 29 (by decide), h1_lo 30 (by decide)]; exact hTbm)
    (by rw [h1_lo 32 (by decide), h1_lo 30 (by decide), h1_lo 26 (by decide)]; exact hPm)
    (by rw [h1_lo 27 (by decide), h1_lo 30 (by decide), h1_lo 32 (by decide), h1_lo 26 (by decide)]; exact hAbP)
    (by rw [h1_lo 28 (by decide), h1_lo 31 (by decide), h1_lo 32 (by decide), h1_lo 30 (by decide), h1_lo 26 (by decide)]; exact hNrP)
    (by rw [h1_lo 29 (by decide), h1_lo 30 (by decide), h1_lo 32 (by decide), h1_lo 26 (by decide)]; exact hTbP)
  rw [h1_lo 26 (by decide), h1_lo 27 (by decide), h1_lo 28 (by decide), h1_lo 29 (by decide),
      h1_lo 30 (by decide), h1_lo 31 (by decide), h1_lo 32 (by decide)] at s2
  have s3 := emitPowARev37_spec (m := m) (w := w) ρ1 pos h1_z
    (by rw [h1_lo 30 (by decide)]; exact hWpos)
    (by rw [h1_lo 31 (by decide), h1_lo 30 (by decide)]; exact hW1eq)
    (by rw [h1_lo 31 (by decide), h1_lo 30 (by decide)]; exact h1_33)
    (by rw [h1_lo 30 (by decide)]; exact h1_34)
    h1_35 h1_36 h1_37
    (by rw [h1_lo 27 (by decide), h1_lo 30 (by decide)]; exact hAbm)
    (by rw [h1_lo 28 (by decide), h1_lo 31 (by decide)]; exact hNrm)
    (by rw [h1_lo 32 (by decide), h1_lo 30 (by decide), h1_lo 26 (by decide)]; exact hPm)
    (by rw [h1_lo 27 (by decide), h1_lo 30 (by decide), h1_lo 32 (by decide), h1_lo 26 (by decide)]; exact hAbP)
    (by rw [h1_lo 28 (by decide), h1_lo 31 (by decide), h1_lo 32 (by decide), h1_lo 30 (by decide), h1_lo 26 (by decide)]; exact hNrP)
  rw [h1_lo 26 (by decide), h1_lo 27 (by decide), h1_lo 28 (by decide),
      h1_lo 30 (by decide), h1_lo 31 (by decide), h1_lo 32 (by decide)] at s3
  have s4 := zeroReg_spec (w := w) 33 (ρ1 33) ρ1 pos rfl
  set ρ4 := setR ρ1 33 0
  have s5 := zeroReg_spec (w := w) 34 (ρ4 34) ρ4 pos rfl
  set ρ5 := setR ρ4 34 0
  have hfin : ρ5 = ρ := by
    funext i
    by_cases h34i : i.val = 34
    · have : i = 34 := Fin.ext h34i; subst this; simp only [ρ5, setR_same, h34]
    · by_cases h33i : i.val = 33
      · have : i = 33 := Fin.ext h33i; subst this; simp only [ρ5, ρ4]; rw [setR_ne (by decide), setR_same, h33]
      · simp only [ρ5, ρ4, ρ1]; rw [setR_ne h34i, setR_ne h33i, setR_ne h34i, setR_ne h33i]
  have h4_34 : ρ4 34 = mulOutResOff (ρ 30) := by simp only [ρ4]; rw [setR_ne (by decide), h1_34]
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 s5)))
  simp only [List.nil_append, List.append_nil] at hseq
  rw [hfin, h1_33, h4_34] at hseq
  have hout :
      encodeQuantumGates (compile m (powA (ρ 27) (ρ 28) (ρ 30) (ρ 26) (ρ 32) ++
        (if rev then (copyG (powRes (ρ 30) (ρ 26) (ρ 32)) (ρ 29) (ρ 30)).reverse
         else copyG (powRes (ρ 30) (ρ 26) (ρ 32)) (ρ 29) (ρ 30)))) ++
      encodeQuantumGates (compile m (powA (ρ 27) (ρ 28) (ρ 30) (ρ 26) (ρ 32)).reverse) =
      encodeQuantumGates (compile m
        (if rev then (powCleanG (ρ 27) (ρ 28) (ρ 29) (ρ 30) (ρ 26) (ρ 32)).reverse
         else powCleanG (ρ 27) (ρ 28) (ρ 29) (ρ 30) (ρ 26) (ρ 32))) := by
    cases rev with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, powCleanG, encodeQuantumGates_compile_append, List.append_assoc]
    | true =>
      simp only [↓reduceIte, powCleanG, List.reverse_append, List.reverse_reverse,
        encodeQuantumGates_compile_append, List.append_assoc]
  rw [hout] at hseq
  exact runs_mono (by
    clear s1 s2 s3 s4 s5 hseq hout hfin h1_z h1_lo h1_33 h1_34 h1_35 h1_36 h1_37 h4_34 ρ1 ρ4 ρ5
      hWpos hW1eq h33 h34 h35 h36 h37 hAbm hNrm hTbm hPm hAbP hNrP hTbP hps hz
    have hb : ρ 31 * (9312 * m + 1556) + ρ 31 * (9312 * m + 1610) = ρ 31 * (18624 * m + 3166) := by
      rw [← Nat.mul_add]; exact congrArg (Nat.mul (ρ 31)) (by omega)
    have ha : ρ 30 * (ρ 31 * (9312 * m + 1556) + 7100 * m + 4000) +
        ρ 30 * (ρ 31 * (9312 * m + 1610) + 7500 * m + 4300) =
        ρ 30 * (ρ 31 * (18624 * m + 3166) + 14600 * m + 8300) := by
      rw [← Nat.mul_add]; apply congrArg (Nat.mul (ρ 30))
      rw [← hb]; clear hb; omega
    have hmul1 :
        (ρ 26 + 1) * (ρ 30 * (ρ 31 * (9312 * m + 1556) + 7100 * m + 4000) + 400 * m + 300) +
        (ρ 26 + 1) * (ρ 30 * (ρ 31 * (9312 * m + 1610) + 7500 * m + 4300) + 900 * m + 700) =
        (ρ 26 + 1) * (ρ 30 * (ρ 31 * (18624 * m + 3166) + 14600 * m + 8300) + 1300 * m + 1000) := by
      rw [← Nat.mul_add]; apply congrArg (Nat.mul (ρ 26 + 1))
      rw [← ha]; clear ha hb; omega
    have hmul2 : ρ 30 * (60 * m + 60) + ρ 30 * (192 * m + 40) = ρ 30 * (252 * m + 100) := by
      rw [← Nat.mul_add]; exact congrArg (Nat.mul (ρ 30)) (by omega)
    omega) hseq

/-! ## Part 3: `emitInvClean37` (`invCleanG` and `invCleanG.reverse`, `Stmt 37`)

Tier 0 = `0..11` (inputs: `0 = Ab, 1 = Nr, 2 = Tb, 3 = w, 4 = w + 1, 5 = p`; `6..11` scratch),
Tier 1 = `12..37` via `RMEmitGcdClean.shiftStmt 12`. -/

private theorem setR38_ne' {ρ : Regs 37} {r i : Fin 38} {v : Nat}
    (h : i.val ≠ r.val) : setR ρ r v i = ρ i :=
  setR_other ρ v (Fin.ne_of_val_ne h)

private theorem patchHi_hi' {d k : Nat} (ρ : Regs (d + k)) (ρ1 : Regs k) (i : Fin (k + 1)) :
    RMEmitGcdClean.patchHi d k ρ ρ1 (RMEmitGcdClean.shiftReg d k i) = ρ1 i := by
  unfold RMEmitGcdClean.patchHi RMEmitGcdClean.shiftReg
  have h : d ≤ d + i.val := Nat.le_add_right d i.val
  rw [dite_eq_left h]; congr 1; apply Fin.ext; dsimp; omega

private theorem patchHi_lo' {d k : Nat} (ρ : Regs (d + k)) (ρ1 : Regs k) (j : Fin (d + k + 1))
    (h : j.val < d) : RMEmitGcdClean.patchHi d k ρ ρ1 j = ρ j := by
  unfold RMEmitGcdClean.patchHi
  exact dite_eq_right (Nat.not_le.mpr h)

/-- Subtract `euSize (ρ 13)` from register `17`, using `19, 25, 26` as zeroed scratch. -/
private def subEuSize37 : Stmt 37 :=
  .seq (addCopies 14 19 26 10)
  (.seq (.inc 19)
  (.seq (.inc 19)
  (.seq (addCopies 14 25 26 1)
  (.seq (RMEmitGcdClean.shiftStmt 12 (addMulLinLoop 2 13 7 18 5))
  (.seq (RMEmitGcdFull.subCopies 19 17 26 1)
        (zeroReg 19))))))

private theorem subEuSize37_spec {m : Nat} {w : List OutSym}
    (ρ : Regs 37) (pos : Nat) (hz : ZeroFrom 19 ρ)
    (h14 : ρ 14 = ρ 13 + 1) (h17 : euSize (ρ 13) ≤ ρ 17) (h17m : ρ 17 ≤ m) :
    Runs w subEuSize37 ρ pos (setR ρ 17 (ρ 17 - euSize (ρ 13))) pos
      ((ρ 13 + 1) * (350 * m + 250) + 220 * m + 200) [] := by
  have heu := RMEmitGcdClean.euSize_closed (ρ 13)
  have h14_le : ρ 14 ≤ m := by omega
  have s1 := addCopies_spec (w := w) 14 19 26 (by decide) (by decide) (by decide) 10 ρ pos (hz 26 (by decide))
  set ρ1 := setR ρ 19 (ρ 19 + 10 * ρ 14)
  have s2 := runs_inc (w := w) (19 : Fin 38) ρ1 pos
  set ρ2 := setR ρ1 19 (ρ1 19 + 1)
  have s3 := runs_inc (w := w) (19 : Fin 38) ρ2 pos
  set ρ3 := setR ρ2 19 (ρ2 19 + 1)
  have s4 := addCopies_spec (w := w) 14 25 26 (by decide) (by decide) (by decide) 1 ρ3 pos
    (by simp only [ρ3, ρ2, ρ1]; rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), hz 26 (by decide)])
  set ρ4 := setR ρ3 25 (ρ3 25 + 1 * ρ3 14)
  let σ4 : Regs 25 := fun i => ρ4 (RMEmitGcdClean.shiftReg 12 25 i)
  have hσ4_2 : σ4 2 = ρ 14 := by
    show ρ4 14 = ρ 14; simp only [ρ4, ρ3, ρ2, ρ1]
    rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide)]
  have hσ4_13 : σ4 13 = ρ 14 := by
    show ρ4 25 = ρ 14; simp only [ρ4, setR_same, ρ3, ρ2, ρ1]
    rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide),
        setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), hz 25 (by decide)]; omega
  have hσ4_14 : σ4 14 = 0 := by
    show ρ4 26 = 0; simp only [ρ4, ρ3, ρ2, ρ1]
    rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), hz 26 (by decide)]
  have hσ4_7 : σ4 7 = 10 * ρ 14 + 2 := by
    show ρ4 19 = 10 * ρ 14 + 2
    simp only [ρ4]; rw [setR38_ne' (by decide)]
    simp only [ρ3, ρ2, ρ1, setR_same, hz 19 (by decide)]; omega
  have hσ4_z : ZeroFrom 14 σ4 := fun i hi => by
    simp only [σ4, ρ4, ρ3, ρ2, ρ1, RMEmitGcdClean.shiftReg]
    rw [setR38_ne' (by dsimp; omega), setR38_ne' (by dsimp; omega),
        setR38_ne' (by dsimp; omega), setR38_ne' (by dsimp; omega), hz ⟨12 + i.val, by omega⟩ (by dsimp; omega)]
  have s5' := addMulLinLoop_spec (m := m) (w := w) 2 13 7
    (by decide) (by decide) (by decide) (by decide)
    18 5 (ρ 14) (10 * ρ 14 + 2) σ4 pos hσ4_z hσ4_13 hσ4_7 (by rw [hσ4_2]; exact h14_le)
  rw [hσ4_2] at s5'
  have s5 := RMEmitGcdClean.runs_shiftStmt (d := 12) s5' ρ4 (fun _ => rfl)
  set ρ5 := RMEmitGcdClean.patchHi 12 25 ρ4 (setR (setR σ4 7 (10 * ρ 14 + 2 + ρ 14 * (18 * ρ 14 + 5))) 13 0)
  have h5_19 : ρ5 19 = euSize (ρ 13) := by
    have h19 : (19 : Fin 38) = RMEmitGcdClean.shiftReg 12 25 7 := rfl
    rw [h19]; simp only [ρ5]; rw [patchHi_hi', setR_other _ _ (by decide), setR_same, h14, heu]
  have h5_17 : ρ5 17 = ρ 17 := by
    have h17' : (17 : Fin 38) = RMEmitGcdClean.shiftReg 12 25 5 := rfl
    rw [h17']; simp only [ρ5]; rw [patchHi_hi', setR_other _ _ (by decide), setR_other _ _ (by decide)]
    show ρ4 17 = ρ 17; simp only [ρ4, ρ3, ρ2, ρ1]
    rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide)]
  have h5_26 : ρ5 26 = 0 := by
    have h26' : (26 : Fin 38) = RMEmitGcdClean.shiftReg 12 25 14 := rfl
    rw [h26']; simp only [ρ5]; rw [patchHi_hi', setR_other _ _ (by decide), setR_other _ _ (by decide), hσ4_14]
  have s6 := RMEmitGcdFull.subCopies_spec (w := w) 19 17 26 (by decide) (by decide) (by decide) 1 ρ5 pos h5_26
  set ρ6 := setR ρ5 17 (ρ5 17 - 1 * ρ5 19)
  have s7 := zeroReg_spec (w := w) 19 (euSize (ρ 13)) ρ6 pos
    (by simp only [ρ6]; rw [setR38_ne' (by decide), h5_19])
  set ρ7 := setR ρ6 19 0
  have hfin : ρ7 = setR ρ 17 (ρ 17 - euSize (ρ 13)) := by
    funext i
    by_cases h19i : i.val = 19
    · have : i = 19 := Fin.ext h19i; subst this; simp only [ρ7, setR_same]; rw [setR38_ne' (by decide), hz 19 (by decide)]
    · by_cases h17i : i.val = 17
      · have : i = 17 := Fin.ext h17i; subst this
        simp only [ρ7, ρ6]; rw [setR38_ne' (by decide), setR_same, setR_same, h5_17, h5_19]; omega
      · simp only [ρ7, ρ6]; rw [setR38_ne' h19i, setR38_ne' h17i, setR38_ne' h17i]
        by_cases h12 : 12 ≤ i.val
        · have hi : i = RMEmitGcdClean.shiftReg 12 25 ⟨i.val - 12, by omega⟩ := by
            apply Fin.ext; dsimp [RMEmitGcdClean.shiftReg]; omega
          rw [hi]; simp only [ρ5]; rw [patchHi_hi']
          by_cases h25i : i.val = 25
          · have : (⟨i.val - 12, by omega⟩ : Fin 26) = 13 := by apply Fin.ext; dsimp; omega
            rw [this, setR_same]; exact (hz (RMEmitGcdClean.shiftReg 12 25 13) (by decide)).symm
          · rw [setR_other _ _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega),
                setR_other _ _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
            dsimp only [σ4]; rw [← hi]; simp only [ρ4, ρ3, ρ2, ρ1]
            rw [setR38_ne' h25i, setR38_ne' h19i, setR38_ne' h19i, setR38_ne' h19i]
        · simp only [ρ5]; rw [patchHi_lo' _ _ _ (by omega)]
          simp only [ρ4, ρ3, ρ2, ρ1]
          rw [setR38_ne' (by omega), setR38_ne' (by omega), setR38_ne' (by omega), setR38_ne' (by omega)]
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6 s7)))))
  simp only [List.nil_append] at hseq
  rw [hfin] at hseq
  have h3_14 : ρ3 14 = ρ 14 := by
    simp only [ρ3, ρ2, ρ1]; rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide)]
  rw [h3_14, h5_19] at hseq
  have hcmul : ρ 14 * (18 * (16 * m + 10) + 5 + 10) ≤ (ρ 13 + 1) * (350 * m + 250) := by
    rw [h14]; exact Nat.mul_le_mul_left _ (by omega)
  exact runs_mono (by omega) hseq

/-- Forward `invInitG ++ euLoopG` part of `invCleanG`, with inputs in `0..5`:
    `0 = Ab, 1 = Nr, 2 = Tb, 3 = w, 4 = w + 1, 5 = p`, `ZeroFrom 6 ρ`.
    Leaves `0..11` preserved, `12 = 0, 13 = w, 14 = w+1, 15 = Nr, 16 = euBase, 17 = p + invOutOff w, 18 = 0, ZeroFrom 19`. -/
private def invFwdPart37 : Stmt 37 :=
  .seq (addCopies 3 13 26 1)
  (.seq (addCopies 4 14 26 1)
  (.seq (addCopies 1 15 26 1)
  (.seq (addCopies 5 16 26 1)
  (.seq (addCopies 0 19 26 1)
  (.seq (RMEmitGcdClean.shiftStmt 12 (RMEmitGcdClean.emitInvInitAt 7 3 2 4))
  (.seq (zeroReg 19)
  (.seq (addCopies 4 12 26 2)
  (.seq (addCopies 5 17 26 1)
  (.seq (addCopies 4 17 26 4)
  (.seq (.inc 17)
        (RMEmitGcdClean.shiftStmt 12 RMEmitGcdClean.emitEuLoopFwd)))))))))))

private theorem invFwdPart37_spec {m : Nat} {w : List OutSym}
    (ρ : Regs 37) (pos : Nat) (hz : ZeroFrom 6 ρ)
    (hW1eq : ρ 4 = ρ 3 + 1)
    (hAbm : ρ 0 + (ρ 3 + 1) ≤ m) (hNrm : ρ 1 + (ρ 3 + 1) ≤ m)
    (hPm : ρ 5 + invSize (ρ 3) ≤ m)
    (hAbP : Out (ρ 0) (ρ 3 + 1) (ρ 5) (invSize (ρ 3)))
    (hNrP : Out (ρ 1) (ρ 3 + 1) (ρ 5) (invSize (ρ 3))) :
    ∃ ρ', ZeroFrom 19 ρ' ∧
      (∀ i : Fin 38, i.val < 12 → ρ' i = ρ i) ∧
      ρ' 12 = 0 ∧ ρ' 13 = ρ 3 ∧ ρ' 14 = ρ 3 + 1 ∧ ρ' 15 = ρ 1 ∧
      ρ' 16 = euBase (ρ 3) (ρ 5) (invSteps (ρ 3)) (ρ 5 + invLoopOff (ρ 3)) ∧
      ρ' 17 = ρ 5 + invOutOff (ρ 3) ∧ ρ' 18 = 0 ∧
      Runs w invFwdPart37 ρ pos ρ' pos
        (2 * (ρ 3 + 1) * ((ρ 3 + 1) * ((ρ 3 + 1) * (12192 * m + 2076) + 15900 * m + 7950) +
          10200 * m + 6760) + (ρ 3 + 1) * (512 * m + 64) + 1400 * m + 800)
        (encodeQuantumGates (compile m
          (invInitG (ρ 0) (ρ 1) (ρ 3) (ρ 5) ++
           euLoopG (ρ 1) (ρ 3) (ρ 5) (invSteps (ρ 3)) (ρ 5 + invLoopOff (ρ 3))))) := by
  have his : invStateSize (ρ 3) = 4 * (ρ 3 + 1) + 1 := rfl
  have hio : invLoopOff (ρ 3) = 4 * (ρ 3 + 1) + 1 := rfl
  have hist : invSteps (ρ 3) = 2 * (ρ 3 + 1) := rfl
  have hoo : invOutOff (ρ 3) = invLoopOff (ρ 3) + invSteps (ρ 3) * euSize (ρ 3) := rfl
  have hsz : invSize (ρ 3) = invOutOff (ρ 3) + geqSize (ρ 3 + 1) + (ρ 3 + 1) := rfl
  have heu_ge : 5 * (ρ 3 + 1) ≤ euSize (ρ 3) := by rw [RMEmitGcdClean.euSize_closed]; omega
  have h5w_le : 5 * (ρ 3 + 1) ≤ invOutOff (ρ 3) := by
    have h1 : 1 * euSize (ρ 3) ≤ 2 * (ρ 3 + 1) * euSize (ρ 3) := Nat.mul_le_mul_right _ (by omega)
    rw [hist] at hoo; omega
  have s1 := addCopies_spec (w := w) 3 13 26 (by decide) (by decide) (by decide) 1 ρ pos (hz 26 (by decide))
  set ρ1 := setR ρ 13 (ρ 13 + 1 * ρ 3)
  have s2 := addCopies_spec (w := w) 4 14 26 (by decide) (by decide) (by decide) 1 ρ1 pos
    (by simp only [ρ1]; rw [setR38_ne' (by decide), hz 26 (by decide)])
  set ρ2 := setR ρ1 14 (ρ1 14 + 1 * ρ1 4)
  have s3 := addCopies_spec (w := w) 1 15 26 (by decide) (by decide) (by decide) 1 ρ2 pos
    (by simp only [ρ2, ρ1]; rw [setR38_ne' (by decide), setR38_ne' (by decide), hz 26 (by decide)])
  set ρ3 := setR ρ2 15 (ρ2 15 + 1 * ρ2 1)
  have s4 := addCopies_spec (w := w) 5 16 26 (by decide) (by decide) (by decide) 1 ρ3 pos
    (by simp only [ρ3, ρ2, ρ1]; rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), hz 26 (by decide)])
  set ρ4 := setR ρ3 16 (ρ3 16 + 1 * ρ3 5)
  have s5 := addCopies_spec (w := w) 0 19 26 (by decide) (by decide) (by decide) 1 ρ4 pos
    (by simp only [ρ4, ρ3, ρ2, ρ1]; rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), hz 26 (by decide)])
  set ρ5 := setR ρ4 19 (ρ4 19 + 1 * ρ4 0)
  have h5_lo : ∀ i : Fin 38, i.val < 12 → ρ5 i = ρ i := fun i hi => by
    simp only [ρ5, ρ4, ρ3, ρ2, ρ1]
    rw [setR38_ne' (by omega), setR38_ne' (by omega), setR38_ne' (by omega), setR38_ne' (by omega), setR38_ne' (by omega)]
  have h5_13 : ρ5 13 = ρ 3 := by
    simp only [ρ5, ρ4, ρ3, ρ2, ρ1]
    rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR_same, hz 13 (by decide)]; omega
  have h5_14 : ρ5 14 = ρ 3 + 1 := by
    simp only [ρ5, ρ4, ρ3, ρ2, ρ1]
    rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR_same,
        setR38_ne' (by decide), setR38_ne' (by decide), hz 14 (by decide), hW1eq]; omega
  have h5_15 : ρ5 15 = ρ 1 := by
    simp only [ρ5, ρ4, ρ3, ρ2, ρ1]
    rw [setR38_ne' (by decide), setR38_ne' (by decide), setR_same,
        setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), hz 15 (by decide)]; omega
  have h5_16 : ρ5 16 = ρ 5 := by
    simp only [ρ5, ρ4, ρ3, ρ2, ρ1]
    rw [setR38_ne' (by decide), setR_same,
        setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide),
        setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), hz 16 (by decide)]; omega
  have h5_19 : ρ5 19 = ρ 0 := by
    simp only [ρ5, ρ4, ρ3, ρ2, ρ1]
    rw [setR_same, setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide),
        setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), hz 19 (by decide)]; omega
  let σ5 : Regs 25 := fun i => ρ5 (RMEmitGcdClean.shiftReg 12 25 i)
  have hσ5_z : ZeroFrom 14 σ5 := fun i hi => by
    simp only [σ5, ρ5, ρ4, ρ3, ρ2, ρ1, RMEmitGcdClean.shiftReg]
    rw [setR38_ne' (by dsimp; omega), setR38_ne' (by dsimp; omega), setR38_ne' (by dsimp; omega),
        setR38_ne' (by dsimp; omega), setR38_ne' (by dsimp; omega), hz ⟨12 + i.val, by omega⟩ (by dsimp; omega)]
  have s6' := RMEmitGcdClean.emitInvInitAt_spec (m := m) (w := w) 7 3 2 4
    (by decide) (by decide) (by decide) (by decide) σ5 pos hσ5_z
    (by change ρ5 19 + ρ5 14 ≤ m; rw [h5_19, h5_14]; exact hAbm)
    (by change ρ5 15 + ρ5 14 ≤ m; rw [h5_15, h5_14]; exact hNrm)
    (by change ρ5 16 + invStateSize (ρ5 14 - 1) ≤ m; rw [h5_16, h5_14]; simp only [Nat.add_sub_cancel]; omega)
    (by change 1 ≤ ρ5 14; rw [h5_14]; omega)
    (by change Out (ρ5 19) (ρ5 14) (ρ5 16) (invStateSize (ρ5 14 - 1)); rw [h5_19, h5_14, h5_16]; simp only [Nat.add_sub_cancel]; unfold Out at hAbP ⊢; omega)
    (by change Out (ρ5 15) (ρ5 14) (ρ5 16) (invStateSize (ρ5 14 - 1)); rw [h5_15, h5_14, h5_16]; simp only [Nat.add_sub_cancel]; unfold Out at hNrP ⊢; omega)
  have hσ5_7 : σ5 7 = ρ 0 := h5_19
  have hσ5_3 : σ5 3 = ρ 1 := h5_15
  have hσ5_2 : σ5 2 = ρ 3 + 1 := h5_14
  have hσ5_4 : σ5 4 = ρ 5 := h5_16
  rw [hσ5_7, hσ5_3, hσ5_2, hσ5_4, Nat.add_sub_cancel] at s6'
  have s6 := RMEmitGcdClean.runs_shiftStmt_self (d := 12) s6' ρ5 (fun _ => rfl)
  have s7 := zeroReg_spec (w := w) 19 (ρ 0) ρ5 pos h5_19
  set ρ7 := setR ρ5 19 0
  have s8 := addCopies_spec (w := w) 4 12 26 (by decide) (by decide) (by decide) 2 ρ7 pos
    (by simp only [ρ7, ρ5, ρ4, ρ3, ρ2, ρ1]; rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), hz 26 (by decide)])
  set ρ8 := setR ρ7 12 (ρ7 12 + 2 * ρ7 4)
  have s9 := addCopies_spec (w := w) 5 17 26 (by decide) (by decide) (by decide) 1 ρ8 pos
    (by simp only [ρ8, ρ7, ρ5, ρ4, ρ3, ρ2, ρ1]; rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), hz 26 (by decide)])
  set ρ9 := setR ρ8 17 (ρ8 17 + 1 * ρ8 5)
  have s10 := addCopies_spec (w := w) 4 17 26 (by decide) (by decide) (by decide) 4 ρ9 pos
    (by simp only [ρ9, ρ8, ρ7, ρ5, ρ4, ρ3, ρ2, ρ1]; rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), hz 26 (by decide)])
  set ρ10 := setR ρ9 17 (ρ9 17 + 4 * ρ9 4)
  have s11 := runs_inc (w := w) (17 : Fin 38) ρ10 pos
  set ρ11 := setR ρ10 17 (ρ10 17 + 1)
  have h11_lo : ∀ i : Fin 38, i.val < 12 → ρ11 i = ρ i := fun i hi => by
    simp only [ρ11, ρ10, ρ9, ρ8, ρ7]
    rw [setR38_ne' (by omega), setR38_ne' (by omega), setR38_ne' (by omega), setR38_ne' (by omega), setR38_ne' (by omega), h5_lo i hi]
  let σ11 : Regs 25 := fun i => ρ11 (RMEmitGcdClean.shiftReg 12 25 i)
  have hσ11_z : ZeroFrom 7 σ11 := fun i hi => by
    simp only [σ11, ρ11, ρ10, ρ9, ρ8, ρ7, RMEmitGcdClean.shiftReg]
    rw [setR38_ne' (by dsimp; omega), setR38_ne' (by dsimp; omega), setR38_ne' (by dsimp; omega), setR38_ne' (by dsimp; omega)]
    by_cases hi7 : i.val = 7
    · have : (⟨12 + i.val, by omega⟩ : Fin 38) = 19 := by apply Fin.ext; dsimp; omega
      rw [this, setR_same]
    · rw [setR38_ne' (by dsimp; omega)]
      simp only [ρ5, ρ4, ρ3, ρ2, ρ1]
      rw [setR38_ne' (by dsimp; omega), setR38_ne' (by dsimp; omega), setR38_ne' (by dsimp; omega),
          setR38_ne' (by dsimp; omega), setR38_ne' (by dsimp; omega), hz ⟨12 + i.val, by omega⟩ (by dsimp; omega)]
  have hσ11_0 : σ11 0 = invSteps (ρ 3) := by
    show ρ11 12 = 2 * (ρ 3 + 1)
    have h7_4 : ρ7 4 = ρ 3 + 1 := by simp only [ρ7]; rw [setR38_ne' (by decide), h5_lo 4 (by decide), hW1eq]
    have h7_12 : ρ7 12 = 0 := by
      simp only [ρ7, ρ5, ρ4, ρ3, ρ2, ρ1]
      rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), hz 12 (by decide)]
    simp only [ρ11, ρ10, ρ9, ρ8]
    rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR_same, h7_12, h7_4]; omega
  have hσ11_1 : σ11 1 = ρ 3 := by
    show ρ11 13 = ρ 3; simp only [ρ11, ρ10, ρ9, ρ8, ρ7]
    rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), h5_13]
  have hσ11_2 : σ11 2 = ρ 3 + 1 := by
    show ρ11 14 = ρ 3 + 1; simp only [ρ11, ρ10, ρ9, ρ8, ρ7]
    rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), h5_14]
  have hσ11_3 : σ11 3 = ρ 1 := by
    show ρ11 15 = ρ 1; simp only [ρ11, ρ10, ρ9, ρ8, ρ7]
    rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), h5_15]
  have hσ11_4 : σ11 4 = ρ 5 := by
    show ρ11 16 = ρ 5; simp only [ρ11, ρ10, ρ9, ρ8, ρ7]
    rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), h5_16]
  have hσ11_5 : σ11 5 = ρ 5 + invLoopOff (ρ 3) := by
    show ρ11 17 = ρ 5 + invLoopOff (ρ 3)
    have h8_17 : ρ8 17 = 0 := by
      simp only [ρ8, ρ7, ρ5, ρ4, ρ3, ρ2, ρ1]
      rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), hz 17 (by decide)]
    have h8_5 : ρ8 5 = ρ 5 := by simp only [ρ8, ρ7]; rw [setR38_ne' (by decide), setR38_ne' (by decide), h5_lo 5 (by decide)]
    have h9_17 : ρ9 17 = ρ 5 := by simp only [ρ9, setR_same, h8_17, h8_5]; omega
    have h9_4 : ρ9 4 = ρ 3 + 1 := by simp only [ρ9, ρ8, ρ7]; rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), h5_lo 4 (by decide), hW1eq]
    have h10_17 : ρ10 17 = ρ 5 + 4 * (ρ 3 + 1) := by simp only [ρ10, setR_same, h9_17, h9_4]
    simp only [ρ11, setR_same, h10_17, hio]; omega
  have hσ11_6 : σ11 6 = 0 := by
    show ρ11 18 = 0; simp only [ρ11, ρ10, ρ9, ρ8, ρ7, ρ5, ρ4, ρ3, ρ2, ρ1]
    rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide),
        setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), hz 18 (by decide)]
  have s12' := RMEmitGcdClean.emitEuLoopFwd_spec (m := m) (w := w) (invSteps (ρ 3)) (ρ 5) (ρ 5 + invLoopOff (ρ 3))
    σ11 pos hσ11_z hσ11_0 (by rw [hσ11_1, hσ11_2]) hσ11_4 hσ11_5 hσ11_6
    (by omega) (fun _ => by rw [hσ11_1]; omega) (by rw [hσ11_3, hσ11_1]; exact hNrm)
    (by rw [hσ11_1]; omega)
    (by rw [hσ11_1, hio]; unfold Out; left; omega)
    (by rw [hσ11_3, hσ11_1]; unfold Out at hNrP ⊢; omega)
  obtain ⟨σ12, hσ12_z, h12_0, h12_1, h12_2, h12_3, h12_4, h12_5, h12_6, hrun12'⟩ := s12'
  rw [hσ11_1] at h12_1 h12_4 h12_5 hrun12'
  rw [hσ11_3] at h12_3 hrun12'
  rw [hσ11_2] at h12_2
  have s12 := RMEmitGcdClean.runs_shiftStmt (d := 12) hrun12' ρ11 (fun _ => rfl)
  set ρ12 := RMEmitGcdClean.patchHi 12 25 ρ11 σ12
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6
    (runs_seq s7 (runs_seq s8 (runs_seq s9 (runs_seq s10 (runs_seq s11 s12))))))))))
  simp only [List.nil_append] at hseq
  rw [← encodeQuantumGates_compile_append] at hseq
  refine ⟨ρ12,
    fun i hi => by
      have hi' : i = RMEmitGcdClean.shiftReg 12 25 ⟨i.val - 12, by omega⟩ := by
        apply Fin.ext; dsimp [RMEmitGcdClean.shiftReg]; omega
      rw [hi']; simp only [ρ12]; rw [patchHi_hi']; exact hσ12_z ⟨i.val - 12, by omega⟩ (by dsimp; omega),
    fun i hi => by simp only [ρ12]; rw [patchHi_lo' _ _ _ hi, h11_lo i hi],
    by have : (12 : Fin 38) = RMEmitGcdClean.shiftReg 12 25 0 := rfl; rw [this]; simp only [ρ12]; rw [patchHi_hi', h12_0],
    by have : (13 : Fin 38) = RMEmitGcdClean.shiftReg 12 25 1 := rfl; rw [this]; simp only [ρ12]; rw [patchHi_hi', h12_1],
    by have : (14 : Fin 38) = RMEmitGcdClean.shiftReg 12 25 2 := rfl; rw [this]; simp only [ρ12]; rw [patchHi_hi', h12_2],
    by have : (15 : Fin 38) = RMEmitGcdClean.shiftReg 12 25 3 := rfl; rw [this]; simp only [ρ12]; rw [patchHi_hi', h12_3],
    by have : (16 : Fin 38) = RMEmitGcdClean.shiftReg 12 25 4 := rfl; rw [this]; simp only [ρ12]; rw [patchHi_hi', h12_4],
    by have : (17 : Fin 38) = RMEmitGcdClean.shiftReg 12 25 5 := rfl; rw [this]; simp only [ρ12]; rw [patchHi_hi', h12_5, hoo, Nat.add_assoc],
    by have : (18 : Fin 38) = RMEmitGcdClean.shiftReg 12 25 6 := rfl; rw [this]; simp only [ρ12]; rw [patchHi_hi', h12_6],
    ?_⟩
  have h1_4 : ρ1 4 = ρ 3 + 1 := by simp only [ρ1]; rw [setR38_ne' (by decide), hW1eq]
  have h2_1 : ρ2 1 = ρ 1 := by simp only [ρ2, ρ1]; rw [setR38_ne' (by decide), setR38_ne' (by decide)]
  have h3_5 : ρ3 5 = ρ 5 := by simp only [ρ3, ρ2, ρ1]; rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide)]
  have h4_0 : ρ4 0 = ρ 0 := by simp only [ρ4, ρ3, ρ2, ρ1]; rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide)]
  have h7_4 : ρ7 4 = ρ 3 + 1 := by simp only [ρ7]; rw [setR38_ne' (by decide), h5_lo 4 (by decide), hW1eq]
  have h8_5 : ρ8 5 = ρ 5 := by simp only [ρ8, ρ7]; rw [setR38_ne' (by decide), setR38_ne' (by decide), h5_lo 5 (by decide)]
  have h9_4 : ρ9 4 = ρ 3 + 1 := by simp only [ρ9, ρ8, ρ7]; rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), h5_lo 4 (by decide), hW1eq]
  rw [h1_4, h2_1, h3_5, h4_0, h7_4, h8_5, h9_4, hist] at hseq
  exact runs_mono (by
    clear s1 s2 s3 s4 s5 s6 s6' s7 s8 s9 s10 s11 s12 hrun12' hseq
      h5_lo h5_13 h5_14 h5_15 h5_16 h5_19 hσ5_z hσ5_7 hσ5_3 hσ5_2 hσ5_4
      h11_lo hσ11_z hσ11_0 hσ11_1 hσ11_2 hσ11_3 hσ11_4 hσ11_5 hσ11_6
      hσ12_z h12_0 h12_1 h12_2 h12_3 h12_4 h12_5 h12_6
      h1_4 h2_1 h3_5 h4_0 h7_4 h8_5 h9_4
      ρ1 ρ2 ρ3 ρ4 ρ5 ρ7 ρ8 ρ9 ρ10 ρ11 ρ12 σ5 σ11 σ12
    omega) hseq


private theorem invOutAndCopy_cost_le (w1 m : Nat) :
    w1 * (2688 * m + 460) + 1350 * m + 1000 +
      (w1 * (192 * m + 60) + 200 * m + 100 + (w1 * (2688 * m + 520) + 1600 * m + 1200)) ≤
    w1 * (5600 * m + 1040) + 3200 * m + 2500 := by
  have hmul : w1 * (2688 * m + 460) + (w1 * (192 * m + 60) + w1 * (2688 * m + 520)) ≤
      w1 * (5600 * m + 1040) := by
    rw [← Nat.mul_add, ← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
  have hcomb : ∀ a b c d : Nat, a + (b + c) ≤ d →
      a + 1350 * m + 1000 + (b + 200 * m + 100 + (c + 1600 * m + 1200)) ≤ d + 3200 * m + 2500 := by
    intros; omega
  exact hcomb _ _ _ _ hmul

/-- State-preserving `invOutG ++ (copyG | copyG.reverse) ++ invOutG.reverse` in `Stmt 25`.
    Inputs in `0..6`: `0 = Nr, 1 = Ub, 2 = Pw, 3 = invRes, 4 = w+1, 5 = po, 6 = Tb`, `ZeroFrom 7`. -/
private def invOutAndCopy25 (rev : Bool) : Stmt 25 :=
  .seq (emitInvOutAt 0 1 2 3 4 5)
  (.seq (if rev then RMEmitGcd.emitCopyRevAt 3 6 4 else RMEmitGcd.emitCopyAt 3 6 4)
        (emitInvOutRevAt 0 1 2 3 4 5))

private theorem invOutAndCopy25_spec {m : Nat} {w : List OutSym} (rev : Bool)
    (ρ : Regs 25) (pos : Nat) (hz : ZeroFrom 7 ρ)
    (hW1pos : 1 ≤ ρ 4)
    (hNrm : ρ 0 + ρ 4 ≤ m) (hUbm : ρ 1 + ρ 4 ≤ m) (hPwm : ρ 2 < m)
    (hResm : ρ 3 + ρ 4 ≤ m) (hTbm : ρ 6 + ρ 4 ≤ m) (hPm : ρ 5 + geqSize (ρ 4) ≤ m)
    (hUbP : ρ 1 ≠ ρ 5)
    (hNrP : Out (ρ 0) (ρ 4) (ρ 5) (geqSize (ρ 4)))
    (hPwRes : ρ 2 < ρ 3 ∨ ρ 3 + ρ 4 ≤ ρ 2)
    (hDiffRes : ρ 5 + 2 * ρ 4 + 1 ≠ ρ 3) (hUbRes : ρ 1 ≠ ρ 3)
    (hResTb : ρ 3 + ρ 4 ≤ ρ 6 ∨ ρ 6 + ρ 4 ≤ ρ 3) :
    Runs w (invOutAndCopy25 rev) ρ pos ρ pos
      (ρ 4 * (5600 * m + 1040) + 3200 * m + 2500)
      (encodeQuantumGates (compile m
        (invOutG (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4 - 1) (ρ 5) ++
         (if rev then (copyG (ρ 3) (ρ 6) (ρ 4)).reverse else copyG (ρ 3) (ρ 6) (ρ 4)) ++
         (invOutG (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4 - 1) (ρ 5)).reverse))) := by
  have hz14 : ZeroFrom 14 ρ := fun i hi => hz i (by omega)
  have s1 := emitInvOutAt_spec (m := m) (w := w) 0 1 2 3 4 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ pos hz hW1pos hNrm hUbm hPwm hResm hPm hUbP hNrP hPwRes hDiffRes hUbRes
  have s2 : Runs w (if rev then RMEmitGcd.emitCopyRevAt 3 6 4 else RMEmitGcd.emitCopyAt 3 6 4) ρ pos ρ pos
      (ρ 4 * (192 * m + 60) + 200 * m + 100)
      (encodeQuantumGates (compile m
        (if rev then (copyG (ρ 3) (ρ 6) (ρ 4)).reverse else copyG (ρ 3) (ρ 6) (ρ 4)))) := by
    cases rev with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hle : ρ 4 * (192 * m + 27) ≤ ρ 4 * (192 * m + 60) := Nat.mul_le_mul_left _ (by omega)
      exact runs_mono (by omega)
        (RMEmitGcd.emitCopyAt_spec (m := m) (w := w) 3 6 4 (by decide) (by decide) (by decide)
          ρ pos hz14 hResm hTbm (by omega))
    | true =>
      simp only [↓reduceIte]
      have hle : ρ 4 * (192 * m + 40) ≤ ρ 4 * (192 * m + 60) := Nat.mul_le_mul_left _ (by omega)
      exact runs_mono (by omega)
        (RMEmitGcd.emitCopyRevAt_spec (m := m) (w := w) 3 6 4 (by decide) (by decide) (by decide)
          ρ pos hz14 hResm hTbm (by omega))
  have s3 := emitInvOutRevAt_spec (m := m) (w := w) 0 1 2 3 4 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ pos hz hW1pos hNrm hUbm hPwm hResm hPm hUbP hNrP hPwRes hDiffRes hUbRes
  have hseq := runs_seq s1 (runs_seq s2 s3)
  simp only [← encodeQuantumGates_compile_append] at hseq
  rw [← List.append_assoc] at hseq
  exact runs_mono (invOutAndCopy_cost_le (ρ 4) m) hseq

/-! ### Modular sub-steps of `invMidPart37` (small proofs, fast elaboration) -/

/-- Phase A of `invMidPart37`: save `16, 17` into `6, 7` and zero `13..17`. -/
private def invMidSave37 : Stmt 37 :=
  .seq (addCopies 16 6 26 1)
  (.seq (addCopies 17 7 26 1)
  (.seq (zeroReg 13)
  (.seq (zeroReg 14)
  (.seq (zeroReg 15)
  (.seq (zeroReg 16)
        (zeroReg 17))))))

private theorem invMidSave37_spec {m : Nat} {w : List OutSym}
    (ρ : Regs 37) (pos : Nat) (hz19 : ZeroFrom 19 ρ)
    (h6 : ρ 6 = 0) (h7 : ρ 7 = 0)
    (h12 : ρ 12 = 0) (h18 : ρ 18 = 0)
    (h13m : ρ 13 ≤ m) (h14m : ρ 14 ≤ m) (h15m : ρ 15 ≤ m) (h16m : ρ 16 ≤ m) (h17m : ρ 17 ≤ m) :
    ∃ ρ1, (∀ i : Fin 38, i.val < 6 → ρ1 i = ρ i) ∧
      ρ1 6 = ρ 16 ∧ ρ1 7 = ρ 17 ∧
      (∀ i : Fin 38, 8 ≤ i.val → i.val < 12 → ρ1 i = ρ i) ∧
      ZeroFrom 12 ρ1 ∧
      Runs w invMidSave37 ρ pos ρ1 pos (100 * m + 60) [] := by
  have s1 := addCopies_spec (w := w) 16 6 26 (by decide) (by decide) (by decide) 1 ρ pos (hz19 26 (by decide))
  set ρ1 := setR ρ 6 (ρ 6 + 1 * ρ 16)
  have s2 := addCopies_spec (w := w) 17 7 26 (by decide) (by decide) (by decide) 1 ρ1 pos
    (by simp only [ρ1]; rw [setR38_ne' (by decide), hz19 26 (by decide)])
  set ρ2 := setR ρ1 7 (ρ1 7 + 1 * ρ1 17)
  have s3 := zeroReg_spec (w := w) 13 (ρ 13) ρ2 pos
    (by simp only [ρ2, ρ1]; rw [setR38_ne' (by decide), setR38_ne' (by decide)])
  set ρ3 := setR ρ2 13 0
  have s4 := zeroReg_spec (w := w) 14 (ρ 14) ρ3 pos
    (by simp only [ρ3, ρ2, ρ1]; rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide)])
  set ρ4 := setR ρ3 14 0
  have s5 := zeroReg_spec (w := w) 15 (ρ 15) ρ4 pos
    (by simp only [ρ4, ρ3, ρ2, ρ1]; rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide)])
  set ρ5 := setR ρ4 15 0
  have s6 := zeroReg_spec (w := w) 16 (ρ 16) ρ5 pos
    (by simp only [ρ5, ρ4, ρ3, ρ2, ρ1]; rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide)])
  set ρ6 := setR ρ5 16 0
  have s7 := zeroReg_spec (w := w) 17 (ρ 17) ρ6 pos
    (by simp only [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide)])
  set ρ7 := setR ρ6 17 0
  have h1_17 : ρ1 17 = ρ 17 := by simp only [ρ1]; rw [setR38_ne' (by decide)]
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6 s7)))))
  simp only [List.nil_append, h1_17] at hseq
  refine ⟨ρ7, ?_, ?_, ?_, ?_, ?_, runs_mono (by omega) hseq⟩
  · intro i hi; simp only [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]
    rw [setR38_ne' (by omega), setR38_ne' (by omega), setR38_ne' (by omega), setR38_ne' (by omega),
        setR38_ne' (by omega), setR38_ne' (by omega), setR38_ne' (by omega)]
  · simp only [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]
    rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide),
        setR38_ne' (by decide), setR38_ne' (by decide), setR_same, h6]; omega
  · simp only [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2]
    rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide),
        setR38_ne' (by decide), setR_same, h1_17]
    simp only [ρ1]; rw [setR38_ne' (by decide), h7]; omega
  · intro i h8 h12'; simp only [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]
    rw [setR38_ne' (by omega), setR38_ne' (by omega), setR38_ne' (by omega), setR38_ne' (by omega),
        setR38_ne' (by omega), setR38_ne' (by omega), setR38_ne' (by omega)]
  · intro i hi
    have hcases : i.val = 12 ∨ i.val = 13 ∨ i.val = 14 ∨ i.val = 15 ∨ i.val = 16 ∨ i.val = 17 ∨ i.val = 18 ∨ 19 ≤ i.val := by omega
    rcases hcases with h | h | h | h | h | h | h | h
    · have : i = 12 := Fin.ext h; subst this; simp only [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]
      rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), h12]
    · have : i = 13 := Fin.ext h; subst this; simp only [ρ7, ρ6, ρ5, ρ4, ρ3]
      rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR_same]
    · have : i = 14 := Fin.ext h; subst this; simp only [ρ7, ρ6, ρ5, ρ4]
      rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR_same]
    · have : i = 15 := Fin.ext h; subst this; simp only [ρ7, ρ6, ρ5]
      rw [setR38_ne' (by decide), setR38_ne' (by decide), setR_same]
    · have : i = 16 := Fin.ext h; subst this; simp only [ρ7, ρ6]
      rw [setR38_ne' (by decide), setR_same]
    · have : i = 17 := Fin.ext h; subst this; simp only [ρ7, setR_same]
    · have : i = 18 := Fin.ext h; subst this; simp only [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]
      rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), h18]
    · simp only [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]
      rw [setR38_ne' (by omega), setR38_ne' (by omega), setR38_ne' (by omega), setR38_ne' (by omega),
          setR38_ne' (by omega), setR38_ne' (by omega), setR38_ne' (by omega), hz19 i h]

/-- Phase B of `invMidPart37`: load `12..18 = (Nr, B + 2*(w+1), B + 4*(w+1), po + 3*(w+1) + 1, w+1, po, Tb)`. -/
private def invMidLoad37 : Stmt 37 :=
  .seq (addCopies 1 12 26 1)
  (.seq (addCopies 6 13 26 1)
  (.seq (addCopies 4 13 26 2)
  (.seq (addCopies 6 14 26 1)
  (.seq (addCopies 4 14 26 4)
  (.seq (addCopies 7 15 26 1)
  (.seq (addCopies 4 15 26 3)
  (.seq (.inc 15)
  (.seq (addCopies 4 16 26 1)
  (.seq (addCopies 7 17 26 1)
        (addCopies 2 18 26 1))))))))))

private theorem invMidLoad37_spec {m : Nat} {w : List OutSym}
    (ρ : Regs 37) (pos : Nat) (hz12 : ZeroFrom 12 ρ)
    (h1m : ρ 1 ≤ m) (h2m : ρ 2 ≤ m) (h4m : ρ 4 ≤ m) (h6m : ρ 6 ≤ m) (h7m : ρ 7 ≤ m) :
    ∃ ρ1, (∀ i : Fin 38, i.val < 12 → ρ1 i = ρ i) ∧
      ρ1 12 = ρ 1 ∧ ρ1 13 = ρ 6 + 2 * ρ 4 ∧ ρ1 14 = ρ 6 + 4 * ρ 4 ∧
      ρ1 15 = ρ 7 + 3 * ρ 4 + 1 ∧ ρ1 16 = ρ 4 ∧ ρ1 17 = ρ 7 ∧ ρ1 18 = ρ 2 ∧
      ZeroFrom 19 ρ1 ∧
      Runs w invMidLoad37 ρ pos ρ1 pos (350 * m + 200) [] := by
  have s1 := addCopies_spec (w := w) 1 12 26 (by decide) (by decide) (by decide) 1 ρ pos (hz12 26 (by decide))
  set ρ1 := setR ρ 12 (ρ 12 + 1 * ρ 1)
  have s2 := addCopies_spec (w := w) 6 13 26 (by decide) (by decide) (by decide) 1 ρ1 pos
    (by simp only [ρ1]; rw [setR38_ne' (by decide), hz12 26 (by decide)])
  set ρ2 := setR ρ1 13 (ρ1 13 + 1 * ρ1 6)
  have s3 := addCopies_spec (w := w) 4 13 26 (by decide) (by decide) (by decide) 2 ρ2 pos
    (by simp only [ρ2, ρ1]; rw [setR38_ne' (by decide), setR38_ne' (by decide), hz12 26 (by decide)])
  set ρ3 := setR ρ2 13 (ρ2 13 + 2 * ρ2 4)
  have s4 := addCopies_spec (w := w) 6 14 26 (by decide) (by decide) (by decide) 1 ρ3 pos
    (by simp only [ρ3, ρ2, ρ1]; rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), hz12 26 (by decide)])
  set ρ4 := setR ρ3 14 (ρ3 14 + 1 * ρ3 6)
  have s5 := addCopies_spec (w := w) 4 14 26 (by decide) (by decide) (by decide) 4 ρ4 pos
    (by simp only [ρ4, ρ3, ρ2, ρ1]; rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), hz12 26 (by decide)])
  set ρ5 := setR ρ4 14 (ρ4 14 + 4 * ρ4 4)
  have s6 := addCopies_spec (w := w) 7 15 26 (by decide) (by decide) (by decide) 1 ρ5 pos
    (by simp only [ρ5, ρ4, ρ3, ρ2, ρ1]; rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), hz12 26 (by decide)])
  set ρ6 := setR ρ5 15 (ρ5 15 + 1 * ρ5 7)
  have s7 := addCopies_spec (w := w) 4 15 26 (by decide) (by decide) (by decide) 3 ρ6 pos
    (by simp only [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), hz12 26 (by decide)])
  set ρ7 := setR ρ6 15 (ρ6 15 + 3 * ρ6 4)
  have s8 := runs_inc (w := w) (15 : Fin 38) ρ7 pos
  set ρ8 := setR ρ7 15 (ρ7 15 + 1)
  have s9 := addCopies_spec (w := w) 4 16 26 (by decide) (by decide) (by decide) 1 ρ8 pos
    (by simp only [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), hz12 26 (by decide)])
  set ρ9 := setR ρ8 16 (ρ8 16 + 1 * ρ8 4)
  have s10 := addCopies_spec (w := w) 7 17 26 (by decide) (by decide) (by decide) 1 ρ9 pos
    (by simp only [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), hz12 26 (by decide)])
  set ρ10 := setR ρ9 17 (ρ9 17 + 1 * ρ9 7)
  have s11 := addCopies_spec (w := w) 2 18 26 (by decide) (by decide) (by decide) 1 ρ10 pos
    (by simp only [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), hz12 26 (by decide)])
  set ρ11 := setR ρ10 18 (ρ10 18 + 1 * ρ10 2)
  have h1_lo : ∀ i : Fin 38, i.val < 12 → ρ1 i = ρ i := fun i hi => by simp only [ρ1]; rw [setR38_ne' (by omega)]
  have h2_lo : ∀ i : Fin 38, i.val < 12 → ρ2 i = ρ i := fun i hi => by simp only [ρ2]; rw [setR38_ne' (by omega), h1_lo i hi]
  have h3_lo : ∀ i : Fin 38, i.val < 12 → ρ3 i = ρ i := fun i hi => by simp only [ρ3]; rw [setR38_ne' (by omega), h2_lo i hi]
  have h4_lo : ∀ i : Fin 38, i.val < 12 → ρ4 i = ρ i := fun i hi => by simp only [ρ4]; rw [setR38_ne' (by omega), h3_lo i hi]
  have h5_lo : ∀ i : Fin 38, i.val < 12 → ρ5 i = ρ i := fun i hi => by simp only [ρ5]; rw [setR38_ne' (by omega), h4_lo i hi]
  have h6_lo : ∀ i : Fin 38, i.val < 12 → ρ6 i = ρ i := fun i hi => by simp only [ρ6]; rw [setR38_ne' (by omega), h5_lo i hi]
  have h7_lo : ∀ i : Fin 38, i.val < 12 → ρ7 i = ρ i := fun i hi => by simp only [ρ7]; rw [setR38_ne' (by omega), h6_lo i hi]
  have h8_lo : ∀ i : Fin 38, i.val < 12 → ρ8 i = ρ i := fun i hi => by simp only [ρ8]; rw [setR38_ne' (by omega), h7_lo i hi]
  have h9_lo : ∀ i : Fin 38, i.val < 12 → ρ9 i = ρ i := fun i hi => by simp only [ρ9]; rw [setR38_ne' (by omega), h8_lo i hi]
  have h10_lo : ∀ i : Fin 38, i.val < 12 → ρ10 i = ρ i := fun i hi => by simp only [ρ10]; rw [setR38_ne' (by omega), h9_lo i hi]
  have h11_lo : ∀ i : Fin 38, i.val < 12 → ρ11 i = ρ i := fun i hi => by simp only [ρ11]; rw [setR38_ne' (by omega), h10_lo i hi]
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6
    (runs_seq s7 (runs_seq s8 (runs_seq s9 (runs_seq s10 s11)))))))))
  simp only [List.nil_append, h1_lo 6 (by decide), h2_lo 4 (by decide), h3_lo 6 (by decide),
    h4_lo 4 (by decide), h5_lo 7 (by decide), h6_lo 4 (by decide), h8_lo 4 (by decide),
    h9_lo 7 (by decide), h10_lo 2 (by decide)] at hseq
  refine ⟨ρ11, h11_lo, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, runs_mono (by omega) hseq⟩
  · simp only [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]
    rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide),
        setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide),
        setR38_ne' (by decide), setR38_ne' (by decide), setR_same, hz12 12 (by decide)]; omega
  · simp only [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3]
    rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide),
        setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR_same, h2_lo 4 (by decide)]
    simp only [ρ2, setR_same, h1_lo 6 (by decide)]; simp only [ρ1]; rw [setR38_ne' (by decide), hz12 13 (by decide)]; omega
  · simp only [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5]
    rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide),
        setR38_ne' (by decide), setR38_ne' (by decide), setR_same, h4_lo 4 (by decide)]
    simp only [ρ4, setR_same, h3_lo 6 (by decide)]; simp only [ρ3, ρ2, ρ1]
    rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), hz12 14 (by decide)]; omega
  · simp only [ρ11, ρ10, ρ9, ρ8]
    rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR_same]
    simp only [ρ7, setR_same, h6_lo 4 (by decide)]; simp only [ρ6, setR_same, h5_lo 7 (by decide)]
    simp only [ρ5, ρ4, ρ3, ρ2, ρ1]
    rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), hz12 15 (by decide)]; omega
  · simp only [ρ11, ρ10, ρ9]
    rw [setR38_ne' (by decide), setR38_ne' (by decide), setR_same, h8_lo 4 (by decide)]
    simp only [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]
    rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide),
        setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), hz12 16 (by decide)]; omega
  · simp only [ρ11, ρ10]
    rw [setR38_ne' (by decide), setR_same, h9_lo 7 (by decide)]
    simp only [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]
    rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide),
        setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide),
        setR38_ne' (by decide), hz12 17 (by decide)]; omega
  · simp only [ρ11, setR_same, h10_lo 2 (by decide)]
    simp only [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]
    rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide),
        setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide),
        setR38_ne' (by decide), setR38_ne' (by decide), hz12 18 (by decide)]; omega
  · intro i hi; simp only [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]
    rw [setR38_ne' (by omega), setR38_ne' (by omega), setR38_ne' (by omega), setR38_ne' (by omega),
        setR38_ne' (by omega), setR38_ne' (by omega), setR38_ne' (by omega), setR38_ne' (by omega),
        setR38_ne' (by omega), setR38_ne' (by omega), setR38_ne' (by omega), hz12 i (by omega)]

/-- Phase C of `invMidPart37`: zero `12..18`. -/
private def invMidZero37 : Stmt 37 :=
  .seq (zeroReg 12)
  (.seq (zeroReg 13)
  (.seq (zeroReg 14)
  (.seq (zeroReg 15)
  (.seq (zeroReg 16)
  (.seq (zeroReg 17)
        (zeroReg 18))))))

private theorem invMidZero37_spec {m : Nat} {w : List OutSym}
    (ρ : Regs 37) (pos : Nat) (hz19 : ZeroFrom 19 ρ)
    (h12m : ρ 12 ≤ m) (h13m : ρ 13 ≤ m) (h14m : ρ 14 ≤ m) (h15m : ρ 15 ≤ m)
    (h16m : ρ 16 ≤ m) (h17m : ρ 17 ≤ m) (h18m : ρ 18 ≤ m) :
    ∃ ρ1, (∀ i : Fin 38, i.val < 12 → ρ1 i = ρ i) ∧ ZeroFrom 12 ρ1 ∧
      Runs w invMidZero37 ρ pos ρ1 pos (60 * m + 30) [] := by
  have s1 := zeroReg_spec (w := w) 12 (ρ 12) ρ pos rfl
  set ρ1 := setR ρ 12 0
  have s2 := zeroReg_spec (w := w) 13 (ρ 13) ρ1 pos (by simp only [ρ1]; rw [setR38_ne' (by decide)])
  set ρ2 := setR ρ1 13 0
  have s3 := zeroReg_spec (w := w) 14 (ρ 14) ρ2 pos (by simp only [ρ2, ρ1]; rw [setR38_ne' (by decide), setR38_ne' (by decide)])
  set ρ3 := setR ρ2 14 0
  have s4 := zeroReg_spec (w := w) 15 (ρ 15) ρ3 pos (by simp only [ρ3, ρ2, ρ1]; rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide)])
  set ρ4 := setR ρ3 15 0
  have s5 := zeroReg_spec (w := w) 16 (ρ 16) ρ4 pos (by simp only [ρ4, ρ3, ρ2, ρ1]; rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide)])
  set ρ5 := setR ρ4 16 0
  have s6 := zeroReg_spec (w := w) 17 (ρ 17) ρ5 pos (by simp only [ρ5, ρ4, ρ3, ρ2, ρ1]; rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide)])
  set ρ6 := setR ρ5 17 0
  have s7 := zeroReg_spec (w := w) 18 (ρ 18) ρ6 pos (by simp only [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide)])
  set ρ7 := setR ρ6 18 0
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6 s7)))))
  simp only [List.nil_append] at hseq
  refine ⟨ρ7, ?_, ?_, runs_mono (by omega) hseq⟩
  · intro i hi; simp only [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]
    rw [setR38_ne' (by omega), setR38_ne' (by omega), setR38_ne' (by omega), setR38_ne' (by omega),
        setR38_ne' (by omega), setR38_ne' (by omega), setR38_ne' (by omega)]
  · intro i hi
    have hcases : i.val = 12 ∨ i.val = 13 ∨ i.val = 14 ∨ i.val = 15 ∨ i.val = 16 ∨ i.val = 17 ∨ i.val = 18 ∨ 19 ≤ i.val := by omega
    rcases hcases with h | h | h | h | h | h | h | h
    · have : i = 12 := Fin.ext h; subst this; simp only [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]
      rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR_same]
    · have : i = 13 := Fin.ext h; subst this; simp only [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2]
      rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR_same]
    · have : i = 14 := Fin.ext h; subst this; simp only [ρ7, ρ6, ρ5, ρ4, ρ3]
      rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR_same]
    · have : i = 15 := Fin.ext h; subst this; simp only [ρ7, ρ6, ρ5, ρ4]
      rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR_same]
    · have : i = 16 := Fin.ext h; subst this; simp only [ρ7, ρ6, ρ5]
      rw [setR38_ne' (by decide), setR38_ne' (by decide), setR_same]
    · have : i = 17 := Fin.ext h; subst this; simp only [ρ7, ρ6]
      rw [setR38_ne' (by decide), setR_same]
    · have : i = 18 := Fin.ext h; subst this; simp only [ρ7, setR_same]
    · simp only [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]
      rw [setR38_ne' (by omega), setR38_ne' (by omega), setR38_ne' (by omega), setR38_ne' (by omega),
          setR38_ne' (by omega), setR38_ne' (by omega), setR38_ne' (by omega), hz19 i h]

/-- Phase D of `invMidPart37`: reload `13..17` from `3, 4, 1, 6, 7` and zero `6, 7`. -/
private def invMidRestore37 : Stmt 37 :=
  .seq (addCopies 3 13 26 1)
  (.seq (addCopies 4 14 26 1)
  (.seq (addCopies 1 15 26 1)
  (.seq (addCopies 6 16 26 1)
  (.seq (addCopies 7 17 26 1)
  (.seq (zeroReg 6)
        (zeroReg 7))))))

private theorem invMidRestore37_spec {m : Nat} {w : List OutSym}
    (ρ0 ρ : Regs 37) (pos : Nat) (hz12 : ZeroFrom 12 ρ) (hz0_19 : ZeroFrom 19 ρ0)
    (hlo : ∀ i : Fin 38, i.val < 6 → ρ i = ρ0 i)
    (hhi : ∀ i : Fin 38, 8 ≤ i.val → i.val < 12 → ρ i = ρ0 i)
    (h0_6 : ρ0 6 = 0) (h0_7 : ρ0 7 = 0)
    (h0_12 : ρ0 12 = 0) (h0_13 : ρ0 13 = ρ0 3) (h0_14 : ρ0 14 = ρ0 4) (h0_15 : ρ0 15 = ρ0 1)
    (h0_16 : ρ0 16 = ρ 6) (h0_17 : ρ0 17 = ρ 7) (h0_18 : ρ0 18 = 0)
    (h1m : ρ 1 ≤ m) (h3m : ρ 3 ≤ m) (h4m : ρ 4 ≤ m) (h6m : ρ 6 ≤ m) (h7m : ρ 7 ≤ m) :
    Runs w invMidRestore37 ρ pos ρ0 pos (120 * m + 70) [] := by
  have s1 := addCopies_spec (w := w) 3 13 26 (by decide) (by decide) (by decide) 1 ρ pos (hz12 26 (by decide))
  set ρ1 := setR ρ 13 (ρ 13 + 1 * ρ 3)
  have s2 := addCopies_spec (w := w) 4 14 26 (by decide) (by decide) (by decide) 1 ρ1 pos
    (by simp only [ρ1]; rw [setR38_ne' (by decide), hz12 26 (by decide)])
  set ρ2 := setR ρ1 14 (ρ1 14 + 1 * ρ1 4)
  have s3 := addCopies_spec (w := w) 1 15 26 (by decide) (by decide) (by decide) 1 ρ2 pos
    (by simp only [ρ2, ρ1]; rw [setR38_ne' (by decide), setR38_ne' (by decide), hz12 26 (by decide)])
  set ρ3 := setR ρ2 15 (ρ2 15 + 1 * ρ2 1)
  have s4 := addCopies_spec (w := w) 6 16 26 (by decide) (by decide) (by decide) 1 ρ3 pos
    (by simp only [ρ3, ρ2, ρ1]; rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), hz12 26 (by decide)])
  set ρ4 := setR ρ3 16 (ρ3 16 + 1 * ρ3 6)
  have s5 := addCopies_spec (w := w) 7 17 26 (by decide) (by decide) (by decide) 1 ρ4 pos
    (by simp only [ρ4, ρ3, ρ2, ρ1]; rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), hz12 26 (by decide)])
  set ρ5 := setR ρ4 17 (ρ4 17 + 1 * ρ4 7)
  have h1_4 : ρ1 4 = ρ 4 := by simp only [ρ1]; rw [setR38_ne' (by decide)]
  have h2_1 : ρ2 1 = ρ 1 := by simp only [ρ2, ρ1]; rw [setR38_ne' (by decide), setR38_ne' (by decide)]
  have h3_6 : ρ3 6 = ρ 6 := by simp only [ρ3, ρ2, ρ1]; rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide)]
  have h4_7 : ρ4 7 = ρ 7 := by simp only [ρ4, ρ3, ρ2, ρ1]; rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide)]
  have s6 := zeroReg_spec (w := w) 6 (ρ 6) ρ5 pos
    (by simp only [ρ5, ρ4, ρ3, ρ2, ρ1]; rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide)])
  set ρ6 := setR ρ5 6 0
  have s7 := zeroReg_spec (w := w) 7 (ρ 7) ρ6 pos
    (by simp only [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide)])
  set ρ7 := setR ρ6 7 0
  have hρ7 : ρ7 = ρ0 := by
    funext i
    have hcases : i.val < 6 ∨ i.val = 6 ∨ i.val = 7 ∨ (8 ≤ i.val ∧ i.val < 12) ∨
        i.val = 12 ∨ i.val = 13 ∨ i.val = 14 ∨ i.val = 15 ∨ i.val = 16 ∨ i.val = 17 ∨ i.val = 18 ∨ 19 ≤ i.val := by omega
    rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h
    · simp only [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]
      rw [setR38_ne' (by omega), setR38_ne' (by omega), setR38_ne' (by omega), setR38_ne' (by omega),
          setR38_ne' (by omega), setR38_ne' (by omega), setR38_ne' (by omega), hlo i h]
    · have : i = 6 := Fin.ext h; subst this; simp only [ρ7, ρ6]; rw [setR38_ne' (by decide), setR_same, h0_6]
    · have : i = 7 := Fin.ext h; subst this; simp only [ρ7, setR_same, h0_7]
    · simp only [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]
      rw [setR38_ne' (by omega), setR38_ne' (by omega), setR38_ne' (by omega), setR38_ne' (by omega),
          setR38_ne' (by omega), setR38_ne' (by omega), setR38_ne' (by omega), hhi i h.1 h.2]
    · have : i = 12 := Fin.ext h; subst this; simp only [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]
      rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide),
          setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), hz12 12 (by decide), h0_12]
    · have : i = 13 := Fin.ext h; subst this; simp only [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]
      rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide),
          setR38_ne' (by decide), setR38_ne' (by decide), setR_same, hz12 13 (by decide), hlo 3 (by decide), h0_13]; omega
    · have : i = 14 := Fin.ext h; subst this; simp only [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2]
      rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide),
          setR38_ne' (by decide), setR_same, h1_4]
      simp only [ρ1]; rw [setR38_ne' (by decide), hz12 14 (by decide), hlo 4 (by decide), h0_14]; omega
    · have : i = 15 := Fin.ext h; subst this; simp only [ρ7, ρ6, ρ5, ρ4, ρ3]
      rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR_same, h2_1]
      simp only [ρ2, ρ1]; rw [setR38_ne' (by decide), setR38_ne' (by decide), hz12 15 (by decide), hlo 1 (by decide), h0_15]; omega
    · have : i = 16 := Fin.ext h; subst this; simp only [ρ7, ρ6, ρ5, ρ4]
      rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR_same, h3_6]
      simp only [ρ3, ρ2, ρ1]; rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), hz12 16 (by decide), h0_16]; omega
    · have : i = 17 := Fin.ext h; subst this; simp only [ρ7, ρ6, ρ5]
      rw [setR38_ne' (by decide), setR38_ne' (by decide), setR_same, h4_7]
      simp only [ρ4, ρ3, ρ2, ρ1]; rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), hz12 17 (by decide), h0_17]; omega
    · have : i = 18 := Fin.ext h; subst this; simp only [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]
      rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide),
          setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), hz12 18 (by decide), h0_18]
    · simp only [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]
      rw [setR38_ne' (by omega), setR38_ne' (by omega), setR38_ne' (by omega), setR38_ne' (by omega),
          setR38_ne' (by omega), setR38_ne' (by omega), setR38_ne' (by omega), hz12 i (by omega), hz0_19 i h]
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6 s7)))))
  simp only [List.nil_append, h1_4, h2_1, h3_6, h4_7, hρ7] at hseq
  exact runs_mono (by omega) hseq

/-- Middle section of `invCleanG`: emits `invOutG ++ (copyG | copyG.reverse) ++ invOutG.reverse`,
    preserving the exact post-state of `invFwdPart37`. -/
private def invMidPart37 (rev : Bool) : Stmt 37 :=
  .seq invMidSave37
  (.seq invMidLoad37
  (.seq (RMEmitGcdClean.shiftStmt 12 (invOutAndCopy25 rev))
  (.seq invMidZero37
        invMidRestore37)))

private theorem invMidPart37_spec {m : Nat} {w : List OutSym} (rev : Bool)
    (ρ : Regs 37) (pos : Nat) (hz19 : ZeroFrom 19 ρ)
    (h6 : ρ 6 = 0) (h7 : ρ 7 = 0)
    (hW1eq : ρ 4 = ρ 3 + 1)
    (h12 : ρ 12 = 0) (h13 : ρ 13 = ρ 3) (h14 : ρ 14 = ρ 3 + 1) (h15 : ρ 15 = ρ 1)
    (h16 : ρ 16 = euBase (ρ 3) (ρ 5) (invSteps (ρ 3)) (ρ 5 + invLoopOff (ρ 3)))
    (h17 : ρ 17 = ρ 5 + invOutOff (ρ 3)) (h18 : ρ 18 = 0)
    (hNrm : ρ 1 + (ρ 3 + 1) ≤ m) (hTbm : ρ 2 + (ρ 3 + 1) ≤ m)
    (hPm : ρ 5 + invSize (ρ 3) ≤ m)
    (hNrP : Out (ρ 1) (ρ 3 + 1) (ρ 5) (invSize (ρ 3)))
    (hTbP : Out (ρ 2) (ρ 3 + 1) (ρ 5) (invSize (ρ 3))) :
    Runs w (invMidPart37 rev) ρ pos ρ pos
      ((ρ 3 + 1) * (5600 * m + 1040) + 4000 * m + 3000)
      (encodeQuantumGates (compile m
        (invOutG (ρ 1)
          (euBase (ρ 3) (ρ 5) (invSteps (ρ 3)) (ρ 5 + invLoopOff (ρ 3)) + 2 * (ρ 3 + 1))
          (euBase (ρ 3) (ρ 5) (invSteps (ρ 3)) (ρ 5 + invLoopOff (ρ 3)) + 4 * (ρ 3 + 1))
          (invRes (ρ 3) (ρ 5)) (ρ 3) (ρ 5 + invOutOff (ρ 3)) ++
         (if rev then (copyG (invRes (ρ 3) (ρ 5)) (ρ 2) (ρ 3 + 1)).reverse
          else copyG (invRes (ρ 3) (ρ 5)) (ρ 2) (ρ 3 + 1)) ++
         (invOutG (ρ 1)
          (euBase (ρ 3) (ρ 5) (invSteps (ρ 3)) (ρ 5 + invLoopOff (ρ 3)) + 2 * (ρ 3 + 1))
          (euBase (ρ 3) (ρ 5) (invSteps (ρ 3)) (ρ 5 + invLoopOff (ρ 3)) + 4 * (ρ 3 + 1))
          (invRes (ρ 3) (ρ 5)) (ρ 3) (ρ 5 + invOutOff (ρ 3))).reverse))) := by
  obtain ⟨B, hB⟩ : ∃ x, x = euBase (ρ 3) (ρ 5) (invSteps (ρ 3)) (ρ 5 + invLoopOff (ρ 3)) := ⟨_, rfl⟩
  rw [← hB] at h16 ⊢
  have hBb : ρ 5 ≤ B ∧ B + (4 * (ρ 3 + 1) + 1) ≤ ρ 5 + invOutOff (ρ 3) := by rw [hB]; exact euBase_bound (ρ 3) (ρ 5)
  have hsz : invSize (ρ 3) = invOutOff (ρ 3) + geqSize (ρ 3 + 1) + (ρ 3 + 1) := rfl
  have hgeq : geqSize (ρ 3 + 1) = 3 * (ρ 3 + 1) + 1 := rfl
  have hres : invRes (ρ 3) (ρ 5) = ρ 5 + invOutOff (ρ 3) + geqSize (ρ 3 + 1) := rfl
  -- Pre-prove all Nat bounds once while context is small
  have hb_1 : ρ 1 ≤ m := by omega
  have hb_2 : ρ 2 ≤ m := by omega
  have hb_3 : ρ 3 ≤ m := by omega
  have hb_w1 : ρ 3 + 1 ≤ m := by omega
  have hb_B : B ≤ m := by omega
  have hb_po : ρ 5 + invOutOff (ρ 3) ≤ m := by omega
  have hb_Ub : B + 2 * (ρ 3 + 1) + (ρ 3 + 1) ≤ m := by omega
  have hb_Ub0 : B + 2 * (ρ 3 + 1) ≤ m := by omega
  have hb_Pw : B + 4 * (ρ 3 + 1) < m := by omega
  have hb_Pw0 : B + 4 * (ρ 3 + 1) ≤ m := by omega
  have hb_Res : invRes (ρ 3) (ρ 5) + (ρ 3 + 1) ≤ m := by omega
  have hb_Res0 : invRes (ρ 3) (ρ 5) ≤ m := by omega
  have hb_Pm : ρ 5 + invOutOff (ρ 3) + geqSize (ρ 3 + 1) ≤ m := by omega
  have hb_UbP : B + 2 * (ρ 3 + 1) ≠ ρ 5 + invOutOff (ρ 3) := by omega
  have hb_NrP : Out (ρ 1) (ρ 3 + 1) (ρ 5 + invOutOff (ρ 3)) (geqSize (ρ 3 + 1)) := by
    unfold Out at hNrP ⊢; omega
  have hb_PwRes : B + 4 * (ρ 3 + 1) < invRes (ρ 3) (ρ 5) ∨ invRes (ρ 3) (ρ 5) + (ρ 3 + 1) ≤ B + 4 * (ρ 3 + 1) := by
    left; omega
  have hb_DiffRes : ρ 5 + invOutOff (ρ 3) + 2 * (ρ 3 + 1) + 1 ≠ invRes (ρ 3) (ρ 5) := by omega
  have hb_UbRes : B + 2 * (ρ 3 + 1) ≠ invRes (ρ 3) (ρ 5) := by omega
  have hb_ResTb : invRes (ρ 3) (ρ 5) + (ρ 3 + 1) ≤ ρ 2 ∨ ρ 2 + (ρ 3 + 1) ≤ invRes (ρ 3) (ρ 5) := by
    unfold Out at hTbP; omega
  obtain ⟨ρ1, h1_lo, h1_6, h1_7, h1_hi, h1_z12, s1⟩ :=
    invMidSave37_spec (m := m) (w := w) ρ pos hz19 h6 h7 h12 h18
      (by rw [h13]; exact hb_3) (by rw [h14]; exact hb_w1) (by rw [h15]; exact hb_1)
      (by rw [h16]; exact hb_B) (by rw [h17]; exact hb_po)
  rw [h16] at h1_6; rw [h17] at h1_7
  obtain ⟨ρ2, h2_lo, h2_12, h2_13, h2_14, h2_15, h2_16, h2_17, h2_18, h2_z19, s2⟩ :=
    invMidLoad37_spec (m := m) (w := w) ρ1 pos h1_z12
      (by rw [h1_lo 1 (by decide)]; exact hb_1) (by rw [h1_lo 2 (by decide)]; exact hb_2)
      (by rw [h1_lo 4 (by decide), hW1eq]; exact hb_w1) (by rw [h1_6]; exact hb_B) (by rw [h1_7]; exact hb_po)
  rw [h1_lo 1 (by decide)] at h2_12
  rw [h1_6, h1_lo 4 (by decide), hW1eq] at h2_13 h2_14
  rw [h1_7, h1_lo 4 (by decide), hW1eq] at h2_15
  rw [h1_lo 4 (by decide), hW1eq] at h2_16
  rw [h1_7] at h2_17
  rw [h1_lo 2 (by decide)] at h2_18
  have h2_15' : ρ2 15 = invRes (ρ 3) (ρ 5) := by rw [h2_15, hres, hgeq, Nat.add_assoc]
  obtain ⟨σ2, hσ2⟩ : ∃ f : Regs 25, ∀ i, f i = ρ2 (RMEmitGcdClean.shiftReg 12 25 i) := ⟨_, fun _ => rfl⟩
  have hσ2_z : ZeroFrom 7 σ2 := fun i hi => by
    rw [hσ2]; exact h2_z19 ⟨12 + i.val, by omega⟩ (by dsimp; omega)
  have hσ2_0 : σ2 0 = ρ 1 := by rw [hσ2]; exact h2_12
  have hσ2_1 : σ2 1 = B + 2 * (ρ 3 + 1) := by rw [hσ2]; exact h2_13
  have hσ2_2 : σ2 2 = B + 4 * (ρ 3 + 1) := by rw [hσ2]; exact h2_14
  have hσ2_3 : σ2 3 = invRes (ρ 3) (ρ 5) := by rw [hσ2]; exact h2_15'
  have hσ2_4 : σ2 4 = ρ 3 + 1 := by rw [hσ2]; exact h2_16
  have hσ2_5 : σ2 5 = ρ 5 + invOutOff (ρ 3) := by rw [hσ2]; exact h2_17
  have hσ2_6 : σ2 6 = ρ 2 := by rw [hσ2]; exact h2_18
  have s3' := invOutAndCopy25_spec (m := m) (w := w) rev σ2 pos hσ2_z
    (by rw [hσ2_4]; exact Nat.succ_le_succ (Nat.zero_le _))
    (by rw [hσ2_0, hσ2_4]; exact hNrm)
    (by rw [hσ2_1, hσ2_4]; exact hb_Ub)
    (by rw [hσ2_2]; exact hb_Pw)
    (by rw [hσ2_3, hσ2_4]; exact hb_Res)
    (by rw [hσ2_6, hσ2_4]; exact hTbm)
    (by rw [hσ2_5, hσ2_4]; exact hb_Pm)
    (by rw [hσ2_1, hσ2_5]; exact hb_UbP)
    (by rw [hσ2_0, hσ2_4, hσ2_5]; exact hb_NrP)
    (by rw [hσ2_2, hσ2_3, hσ2_4]; exact hb_PwRes)
    (by rw [hσ2_5, hσ2_4, hσ2_3]; exact hb_DiffRes)
    (by rw [hσ2_1, hσ2_3]; exact hb_UbRes)
    (by rw [hσ2_3, hσ2_4, hσ2_6]; exact hb_ResTb)
  rw [hσ2_0, hσ2_1, hσ2_2, hσ2_3, hσ2_4, hσ2_5, hσ2_6, Nat.add_sub_cancel] at s3'
  have s3 := RMEmitGcdClean.runs_shiftStmt_self (d := 12) s3' ρ2 (fun i => (hσ2 i).symm)
  obtain ⟨ρ3, h3_lo, h3_z12, s4⟩ :=
    invMidZero37_spec (m := m) (w := w) ρ2 pos h2_z19
      (by rw [h2_12]; exact hb_1) (by rw [h2_13]; exact hb_Ub0) (by rw [h2_14]; exact hb_Pw0)
      (by rw [h2_15']; exact hb_Res0) (by rw [h2_16]; exact hb_w1) (by rw [h2_17]; exact hb_po)
      (by rw [h2_18]; exact hb_2)
  have s5 := invMidRestore37_spec (m := m) (w := w) ρ ρ3 pos h3_z12 hz19
    (fun i hi => by rw [h3_lo i (Nat.lt_trans hi (by decide)), h2_lo i (Nat.lt_trans hi (by decide)), h1_lo i hi])
    (fun i h8 h12' => by rw [h3_lo i h12', h2_lo i h12', h1_hi i h8 h12'])
    h6 h7 h12 h13 (by rw [h14, hW1eq]) h15
    (by rw [h3_lo 6 (by decide), h2_lo 6 (by decide), h1_6, h16])
    (by rw [h3_lo 7 (by decide), h2_lo 7 (by decide), h1_7, h17]) h18
    (by rw [h3_lo 1 (by decide), h2_lo 1 (by decide), h1_lo 1 (by decide)]; exact hb_1)
    (by rw [h3_lo 3 (by decide), h2_lo 3 (by decide), h1_lo 3 (by decide)]; exact hb_3)
    (by rw [h3_lo 4 (by decide), h2_lo 4 (by decide), h1_lo 4 (by decide), hW1eq]; exact hb_w1)
    (by rw [h3_lo 6 (by decide), h2_lo 6 (by decide), h1_6]; exact hb_B)
    (by rw [h3_lo 7 (by decide), h2_lo 7 (by decide), h1_7]; exact hb_po)
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 s5)))
  simp only [List.nil_append, List.append_nil] at hseq
  unfold invMidPart37
  refine runs_mono ?_ hseq
  have hcomb : ∀ M : Nat,
      100 * m + 60 + (350 * m + 200 + (M + 3200 * m + 2500 + (60 * m + 30 + (120 * m + 70)))) ≤
      M + 4000 * m + 3000 := by intros; omega
  exact hcomb _

/-- Reverse Euclid-loop part of `invCleanG`, taking the post-state of `invFwdPart37`
    to `16 = p, 17 = p + invLoopOff w`. -/
private def invRevLoopPart37 : Stmt 37 :=
  .seq (zeroReg 16)
  (.seq subEuSize37
  (.seq (addCopies 3 12 26 2)
  (.seq (.inc 12)
  (.seq (RMEmitGcdClean.shiftStmt 12 RMEmitGcdClean.emitEuLoopRevTail)
  (.seq (addCopies 5 16 26 1)
        (RMEmitGcdClean.shiftStmt 12 (emitEuStepRevAt 1 2 3 4 5 6)))))))

private theorem invRevLoop_comb (W m : Nat) :
    (2 * W + 1) * ((W + 1) * ((W + 1) * (12192 * m + 2130) + 16300 * m + 8350) + 17800 * m + 11400) +
    ((W + 1) * ((W + 1) * (12192 * m + 2130) + 16000 * m + 8150) + 17400 * m + 11100) ≤
    2 * (W + 1) * ((W + 1) * ((W + 1) * (12192 * m + 2130) + 16300 * m + 8350) + 17800 * m + 11400) := by
  set B := (W + 1) * ((W + 1) * (12192 * m + 2130) + 16300 * m + 8350) + 17800 * m + 11400
  have hstep : (W + 1) * ((W + 1) * (12192 * m + 2130) + 16000 * m + 8150) + 17400 * m + 11100 ≤ B := by
    have h1 : (W + 1) * ((W + 1) * (12192 * m + 2130) + 16000 * m + 8150) ≤
        (W + 1) * ((W + 1) * (12192 * m + 2130) + 16300 * m + 8350) :=
      Nat.mul_le_mul_left _ (by omega)
    dsimp only [B]; omega
  calc (2 * W + 1) * B + ((W + 1) * ((W + 1) * (12192 * m + 2130) + 16000 * m + 8150) + 17400 * m + 11100)
      ≤ (2 * W + 1) * B + B := Nat.add_le_add_left hstep _
    _ = ((2 * W + 1) + 1) * B := by rw [Nat.add_mul (2 * W + 1) 1 B, Nat.one_mul]
    _ = 2 * (W + 1) * B := by rw [show (2 * W + 1) + 1 = 2 * (W + 1) by omega]

private theorem invRevLoop_wrap_le (m A B C D E F G : Nat)
    (h1 : A + B ≤ C) (hE : E ≤ m) (hF : F ≤ m) (hG : G ≤ m) :
    6 * E + 2 + (D + 220 * m + 200 + (2 * (16 * F + 10) + 1 + (1 + (A + 2 + (1 * (16 * G + 10) + 1 + B))))) ≤
    C + D + 320 * m + 300 := by
  omega

private theorem invRevLoopPart37_spec {m : Nat} {w : List OutSym}
    (ρ ρ' : Regs 37) (pos : Nat) (hz' : ZeroFrom 19 ρ')
    (hlo : ∀ i : Fin 38, i.val < 12 → ρ' i = ρ i)
    (h12 : ρ' 12 = 0) (h13 : ρ' 13 = ρ 3) (h14 : ρ' 14 = ρ 3 + 1)
    (h15 : ρ' 15 = ρ 1)
    (h16 : ρ' 16 = euBase (ρ 3) (ρ 5) (invSteps (ρ 3)) (ρ 5 + invLoopOff (ρ 3)))
    (h17 : ρ' 17 = ρ 5 + invOutOff (ρ 3)) (h18 : ρ' 18 = 0)
    (hNrm : ρ 1 + (ρ 3 + 1) ≤ m) (hPm : ρ 5 + invSize (ρ 3) ≤ m)
    (hNrP : Out (ρ 1) (ρ 3 + 1) (ρ 5) (invSize (ρ 3))) :
    ∃ ρ6, ZeroFrom 19 ρ6 ∧
      (∀ i : Fin 38, i.val < 12 → ρ6 i = ρ i) ∧
      ρ6 12 = 0 ∧ ρ6 13 = ρ 3 ∧ ρ6 14 = ρ 3 + 1 ∧ ρ6 15 = ρ 1 ∧
      ρ6 16 = ρ 5 ∧ ρ6 17 = ρ 5 + invLoopOff (ρ 3) ∧ ρ6 18 = 0 ∧
      Runs w invRevLoopPart37 ρ' pos ρ6 pos
        (2 * (ρ 3 + 1) * ((ρ 3 + 1) * ((ρ 3 + 1) * (12192 * m + 2130) + 16300 * m + 8350) +
          17800 * m + 11400) + (ρ 3 + 1) * (350 * m + 250) + 320 * m + 300)
        (encodeQuantumGates (compile m
          (euLoopG (ρ 1) (ρ 3) (ρ 5) (invSteps (ρ 3)) (ρ 5 + invLoopOff (ρ 3))).reverse)) := by
  have hoo : invOutOff (ρ 3) = invLoopOff (ρ 3) + (2 * (ρ 3 + 1)) * euSize (ρ 3) := rfl
  have hsz : invSize (ρ 3) = invOutOff (ρ 3) + geqSize (ρ 3 + 1) + (ρ 3 + 1) := rfl
  have hio : invLoopOff (ρ 3) = 4 * (ρ 3 + 1) + 1 := rfl
  have hk_eq : 2 * (ρ 3 + 1) = (2 * ρ 3 + 1) + 1 := by omega
  have hkmul : 2 * (ρ 3 + 1) * euSize (ρ 3) = (2 * ρ 3 + 1) * euSize (ρ 3) + euSize (ρ 3) := by
    rw [hk_eq, Nat.add_mul, Nat.one_mul]
  have heu_ge : 5 * (ρ 3 + 1) ≤ euSize (ρ 3) := by rw [RMEmitGcdClean.euSize_closed]; omega
  have h5w_le : 5 * (ρ 3 + 1) ≤ invOutOff (ρ 3) := by
    have h1 : 1 * euSize (ρ 3) ≤ 2 * (ρ 3 + 1) * euSize (ρ 3) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hBb := euBase_bound (ρ 3) (ρ 5)
  have hB_le : euBase (ρ 3) (ρ 5) (invSteps (ρ 3)) (ρ 5 + invLoopOff (ρ 3)) ≤ m := by omega
  -- Pre-prove all Nat bounds while context is tiny
  have hb_3 : ρ 3 ≤ m := by omega
  have hb_5 : ρ 5 ≤ m := by omega
  have hb_17m : ρ 5 + invLoopOff (ρ 3) + (2 * ρ 3 + 1) * euSize (ρ 3) + euSize (ρ 3) ≤ m := by omega
  have hb_tail_m : ρ 5 + invLoopOff (ρ 3) + (2 * ρ 3 + 1 + 1) * euSize (ρ 3) ≤ m := by
    rw [show 2 * ρ 3 + 1 + 1 = 2 * (ρ 3 + 1) by omega]; omega
  have hb_tail_NrP : Out (ρ 1) (ρ 3 + 1) (ρ 5 + invLoopOff (ρ 3) + euSize (ρ 3)) ((2 * ρ 3 + 1) * euSize (ρ 3)) := by
    unfold Out at hNrP ⊢; omega
  have hb_step_Ib : ρ 5 + 5 * (ρ 3 + 1) ≤ m := by omega
  have hb_step_P : ρ 5 + invLoopOff (ρ 3) + euSize (ρ 3) ≤ m := by omega
  have hb_step_IbP : Out (ρ 5) (4 * (ρ 3 + 1) + 1) (ρ 5 + invLoopOff (ρ 3)) (euSize (ρ 3)) := by
    unfold Out; left; omega
  have hb_step_NrP : Out (ρ 1) (ρ 3 + 1) (ρ 5 + invLoopOff (ρ 3)) (euSize (ρ 3)) := by
    unfold Out at hNrP ⊢; omega
  have s1 := zeroReg_spec (w := w) (16 : Fin 38) (euBase (ρ 3) (ρ 5) (invSteps (ρ 3)) (ρ 5 + invLoopOff (ρ 3))) ρ' pos h16
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ' 16 0 := ⟨_, rfl⟩
  rw [← hρ1] at s1
  have h1_z19 : ZeroFrom 19 ρ1 := fun i hi => by rw [hρ1, setR38_ne' (by omega)]; exact hz' i hi
  have h1_lo : ∀ i : Fin 38, i.val < 12 → ρ1 i = ρ i := fun i hi => by rw [hρ1, setR38_ne' (by omega)]; exact hlo i hi
  have h1_12 : ρ1 12 = 0 := by rw [hρ1, setR38_ne' (by decide), h12]
  have h1_13 : ρ1 13 = ρ 3 := by rw [hρ1, setR38_ne' (by decide), h13]
  have h1_14 : ρ1 14 = ρ 3 + 1 := by rw [hρ1, setR38_ne' (by decide), h14]
  have h1_15 : ρ1 15 = ρ 1 := by rw [hρ1, setR38_ne' (by decide), h15]
  have h1_16 : ρ1 16 = 0 := by rw [hρ1, setR_same]
  have h1_17 : ρ1 17 = ρ 5 + invLoopOff (ρ 3) + (2 * ρ 3 + 1) * euSize (ρ 3) + euSize (ρ 3) := by
    rw [hρ1, setR38_ne' (by decide), h17, hoo, hkmul, Nat.add_assoc, Nat.add_assoc]
  have h1_18 : ρ1 18 = 0 := by rw [hρ1, setR38_ne' (by decide), h18]
  have s2 := subEuSize37_spec (m := m) (w := w) ρ1 pos h1_z19
    (by rw [h1_14, h1_13]) (by rw [h1_17, h1_13]; exact Nat.le_add_left _ _) (by rw [h1_17]; exact hb_17m)
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 17 (ρ1 17 - euSize (ρ1 13)) := ⟨_, rfl⟩
  rw [← hρ2] at s2
  have h2_z19 : ZeroFrom 19 ρ2 := fun i hi => by rw [hρ2, setR38_ne' (by omega)]; exact h1_z19 i hi
  have h2_lo : ∀ i : Fin 38, i.val < 12 → ρ2 i = ρ i := fun i hi => by rw [hρ2, setR38_ne' (by omega)]; exact h1_lo i hi
  have h2_12 : ρ2 12 = 0 := by rw [hρ2, setR38_ne' (by decide), h1_12]
  have h2_13 : ρ2 13 = ρ 3 := by rw [hρ2, setR38_ne' (by decide), h1_13]
  have h2_14 : ρ2 14 = ρ 3 + 1 := by rw [hρ2, setR38_ne' (by decide), h1_14]
  have h2_15 : ρ2 15 = ρ 1 := by rw [hρ2, setR38_ne' (by decide), h1_15]
  have h2_16 : ρ2 16 = 0 := by rw [hρ2, setR38_ne' (by decide), h1_16]
  have h2_17 : ρ2 17 = ρ 5 + invLoopOff (ρ 3) + (2 * ρ 3 + 1) * euSize (ρ 3) := by
    rw [hρ2, setR_same, h1_13, h1_17, Nat.add_sub_cancel]
  have h2_18 : ρ2 18 = 0 := by rw [hρ2, setR38_ne' (by decide), h1_18]
  have s3 := addCopies_spec (w := w) 3 12 26 (by decide) (by decide) (by decide) 2 ρ2 pos (h2_z19 26 (by decide))
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 12 (ρ2 12 + 2 * ρ2 3) := ⟨_, rfl⟩
  rw [← hρ3] at s3
  have s4 := runs_inc (w := w) (12 : Fin 38) ρ3 pos
  obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 12 (ρ3 12 + 1) := ⟨_, rfl⟩
  rw [← hρ4] at s4
  have h4_lo : ∀ i : Fin 38, i.val < 12 → ρ4 i = ρ i := fun i hi => by
    rw [hρ4, setR38_ne' (by omega), hρ3, setR38_ne' (by omega)]; exact h2_lo i hi
  have h4_z19 : ZeroFrom 19 ρ4 := fun i hi => by
    rw [hρ4, setR38_ne' (by omega), hρ3, setR38_ne' (by omega)]; exact h2_z19 i hi
  have h4_12 : ρ4 12 = 2 * ρ 3 + 1 := by
    rw [hρ4, setR_same, hρ3, setR_same, h2_12, h2_lo 3 (by decide), Nat.zero_add]
  have h4_13 : ρ4 13 = ρ 3 := by rw [hρ4, setR38_ne' (by decide), hρ3, setR38_ne' (by decide), h2_13]
  have h4_14 : ρ4 14 = ρ 3 + 1 := by rw [hρ4, setR38_ne' (by decide), hρ3, setR38_ne' (by decide), h2_14]
  have h4_15 : ρ4 15 = ρ 1 := by rw [hρ4, setR38_ne' (by decide), hρ3, setR38_ne' (by decide), h2_15]
  have h4_16 : ρ4 16 = 0 := by rw [hρ4, setR38_ne' (by decide), hρ3, setR38_ne' (by decide), h2_16]
  have h4_17 : ρ4 17 = ρ 5 + invLoopOff (ρ 3) + (2 * ρ 3 + 1) * euSize (ρ 3) := by
    rw [hρ4, setR38_ne' (by decide), hρ3, setR38_ne' (by decide), h2_17]
  have h4_18 : ρ4 18 = 0 := by rw [hρ4, setR38_ne' (by decide), hρ3, setR38_ne' (by decide), h2_18]
  obtain ⟨σ4, hσ4⟩ : ∃ f : Regs 25, ∀ i, f i = ρ4 (RMEmitGcdClean.shiftReg 12 25 i) := ⟨_, fun _ => rfl⟩
  have hσ4_z : ZeroFrom 7 σ4 := fun i hi => by rw [hσ4]; exact h4_z19 ⟨12 + i.val, by omega⟩ (by dsimp; omega)
  have hσ4_0 : σ4 0 = 2 * ρ 3 + 1 := by rw [hσ4]; exact h4_12
  have hσ4_1 : σ4 1 = ρ 3 := by rw [hσ4]; exact h4_13
  have hσ4_2 : σ4 2 = ρ 3 + 1 := by rw [hσ4]; exact h4_14
  have hσ4_3 : σ4 3 = ρ 1 := by rw [hσ4]; exact h4_15
  have hσ4_4 : σ4 4 = 0 := by rw [hσ4]; exact h4_16
  have hσ4_5 : σ4 5 = ρ 5 + invLoopOff (ρ 3) + (2 * ρ 3 + 1) * euSize (ρ 3) := by rw [hσ4]; exact h4_17
  have hσ4_6 : σ4 6 = 0 := by rw [hσ4]; exact h4_18
  have htail := RMEmitGcdClean.emitEuLoopRevTail_spec (m := m) (w := w)
    (2 * ρ 3 + 1) (ρ 5 + invLoopOff (ρ 3)) σ4 pos hσ4_z hσ4_0
    (by rw [hσ4_2, hσ4_1]) hσ4_4 (by rw [hσ4_5, hσ4_1]) hσ4_6
    (by rw [hσ4_3, hσ4_1]; exact hNrm)
    (by rw [hσ4_1]; exact hb_tail_m)
    (by rw [hσ4_3, hσ4_1]; exact hb_tail_NrP)
  obtain ⟨σ5, hσ5_z, h5_0, h5_1, h5_2, h5_3, h5_4, h5_5, h5_6, s5'⟩ := htail
  rw [hσ4_1, hσ4_3] at s5'
  have s5 := RMEmitGcdClean.runs_shiftStmt (d := 12) s5' ρ4 (fun i => (hσ4 i).symm)
  obtain ⟨ρ5, hρ5⟩ : ∃ x, x = RMEmitGcdClean.patchHi 12 25 ρ4 σ5 := ⟨_, rfl⟩
  rw [← hρ5] at s5
  have h5_lo : ∀ i : Fin 38, i.val < 12 → ρ5 i = ρ i := fun i hi => by
    rw [hρ5, patchHi_lo' _ _ _ hi]; exact h4_lo i hi
  have h5_z19 : ZeroFrom 19 ρ5 := fun i hi => by
    have hi' : i = RMEmitGcdClean.shiftReg 12 25 ⟨i.val - 12, by omega⟩ := by
      apply Fin.ext; dsimp [RMEmitGcdClean.shiftReg]; omega
    rw [hi', hρ5, patchHi_hi']; exact hσ5_z ⟨i.val - 12, by omega⟩ (by dsimp; omega)
  have h5_12 : ρ5 12 = 0 := by
    have : (12 : Fin 38) = RMEmitGcdClean.shiftReg 12 25 0 := rfl; rw [this, hρ5, patchHi_hi', h5_0]
  have h5_13 : ρ5 13 = ρ 3 := by
    have : (13 : Fin 38) = RMEmitGcdClean.shiftReg 12 25 1 := rfl; rw [this, hρ5, patchHi_hi', h5_1, hσ4_1]
  have h5_14 : ρ5 14 = ρ 3 + 1 := by
    have : (14 : Fin 38) = RMEmitGcdClean.shiftReg 12 25 2 := rfl; rw [this, hρ5, patchHi_hi', h5_2, hσ4_2]
  have h5_15 : ρ5 15 = ρ 1 := by
    have : (15 : Fin 38) = RMEmitGcdClean.shiftReg 12 25 3 := rfl; rw [this, hρ5, patchHi_hi', h5_3, hσ4_3]
  have h5_16 : ρ5 16 = 0 := by
    have : (16 : Fin 38) = RMEmitGcdClean.shiftReg 12 25 4 := rfl; rw [this, hρ5, patchHi_hi', h5_4]
  have h5_17 : ρ5 17 = ρ 5 + invLoopOff (ρ 3) := by
    have : (17 : Fin 38) = RMEmitGcdClean.shiftReg 12 25 5 := rfl; rw [this, hρ5, patchHi_hi', h5_5]
  have h5_18 : ρ5 18 = 0 := by
    have : (18 : Fin 38) = RMEmitGcdClean.shiftReg 12 25 6 := rfl; rw [this, hρ5, patchHi_hi', h5_6]
  have s6 := addCopies_spec (w := w) 5 16 26 (by decide) (by decide) (by decide) 1 ρ5 pos (h5_z19 26 (by decide))
  obtain ⟨ρ6, hρ6⟩ : ∃ x, x = setR ρ5 16 (ρ5 16 + 1 * ρ5 5) := ⟨_, rfl⟩
  rw [← hρ6] at s6
  have h6_lo : ∀ i : Fin 38, i.val < 12 → ρ6 i = ρ i := fun i hi => by rw [hρ6, setR38_ne' (by omega)]; exact h5_lo i hi
  have h6_z19 : ZeroFrom 19 ρ6 := fun i hi => by rw [hρ6, setR38_ne' (by omega)]; exact h5_z19 i hi
  have h6_12 : ρ6 12 = 0 := by rw [hρ6, setR38_ne' (by decide), h5_12]
  have h6_13 : ρ6 13 = ρ 3 := by rw [hρ6, setR38_ne' (by decide), h5_13]
  have h6_14 : ρ6 14 = ρ 3 + 1 := by rw [hρ6, setR38_ne' (by decide), h5_14]
  have h6_15 : ρ6 15 = ρ 1 := by rw [hρ6, setR38_ne' (by decide), h5_15]
  have h6_16 : ρ6 16 = ρ 5 := by rw [hρ6, setR_same, h5_16, h5_lo 5 (by decide), Nat.zero_add, Nat.one_mul]
  have h6_17 : ρ6 17 = ρ 5 + invLoopOff (ρ 3) := by rw [hρ6, setR38_ne' (by decide), h5_17]
  have h6_18 : ρ6 18 = 0 := by rw [hρ6, setR38_ne' (by decide), h5_18]
  obtain ⟨σ6, hσ6⟩ : ∃ f : Regs 25, ∀ i, f i = ρ6 (RMEmitGcdClean.shiftReg 12 25 i) := ⟨_, fun _ => rfl⟩
  have hσ6_z : ZeroFrom 7 σ6 := fun i hi => by rw [hσ6]; exact h6_z19 ⟨12 + i.val, by omega⟩ (by dsimp; omega)
  have hσ6_1 : σ6 1 = ρ 3 := by rw [hσ6]; exact h6_13
  have hσ6_2 : σ6 2 = ρ 3 + 1 := by rw [hσ6]; exact h6_14
  have hσ6_3 : σ6 3 = ρ 1 := by rw [hσ6]; exact h6_15
  have hσ6_4 : σ6 4 = ρ 5 := by rw [hσ6]; exact h6_16
  have hσ6_5 : σ6 5 = ρ 5 + invLoopOff (ρ 3) := by rw [hσ6]; exact h6_17
  have hσ6_6 : σ6 6 = 0 := by rw [hσ6]; exact h6_18
  have s7' := emitEuStepRevAt_spec (m := m) (w := w) 1 2 3 4 5 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    σ6 pos hσ6_z hσ6_6 (by rw [hσ6_2, hσ6_1])
    (by rw [hσ6_4, hσ6_1]; exact hb_step_Ib)
    (by rw [hσ6_3, hσ6_1]; exact hNrm)
    (by rw [hσ6_5, hσ6_1]; exact hb_step_P)
    (by rw [hσ6_4, hσ6_1, hσ6_5]; exact hb_step_IbP)
    (by rw [hσ6_3, hσ6_1, hσ6_5]; exact hb_step_NrP)
  rw [hσ6_1, hσ6_3, hσ6_4, hσ6_5] at s7'
  have s7 := RMEmitGcdClean.runs_shiftStmt_self (d := 12) s7' ρ6 (fun i => (hσ6 i).symm)
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6 s7)))))
  simp only [List.nil_append] at hseq
  have hout :
      encodeQuantumGates (compile m
        (euLoopG (ρ 1) (ρ 3) (eS (ρ 3) (ρ 5 + invLoopOff (ρ 3))) (2 * ρ 3 + 1)
          (ρ 5 + invLoopOff (ρ 3) + euSize (ρ 3))).reverse) ++
      encodeQuantumGates (compile m
        (euStepG (ρ 5) (ρ 5 + (ρ 3 + 1)) (ρ 5 + 2 * (ρ 3 + 1))
          (ρ 5 + 3 * (ρ 3 + 1)) (ρ 5 + 4 * (ρ 3 + 1)) (ρ 1) (ρ 3) (ρ 5 + invLoopOff (ρ 3))).reverse) =
      encodeQuantumGates (compile m
        (euLoopG (ρ 1) (ρ 3) (ρ 5) (invSteps (ρ 3)) (ρ 5 + invLoopOff (ρ 3))).reverse) := by
    unfold invSteps; rw [hk_eq]
    change _ = encodeQuantumGates (compile m
      (euStepG (ρ 5) (ρ 5 + (ρ 3 + 1)) (ρ 5 + 2 * (ρ 3 + 1))
        (ρ 5 + 3 * (ρ 3 + 1)) (ρ 5 + 4 * (ρ 3 + 1)) (ρ 1) (ρ 3) (ρ 5 + invLoopOff (ρ 3)) ++
       euLoopG (ρ 1) (ρ 3) (eS (ρ 3) (ρ 5 + invLoopOff (ρ 3))) (2 * ρ 3 + 1)
         (ρ 5 + invLoopOff (ρ 3) + euSize (ρ 3))).reverse)
    rw [List.reverse_append, encodeQuantumGates_compile_append]; rfl
  rw [hout] at hseq
  refine ⟨ρ6, h6_z19, h6_lo, h6_12, h6_13, h6_14, h6_15, h6_16, h6_17, h6_18, runs_mono ?_ hseq⟩
  rw [h1_13, h2_lo 3 (by decide), h5_lo 5 (by decide)]
  exact invRevLoop_wrap_le m _ _ _ _ _ _ _ (invRevLoop_comb (ρ 3) m) hB_le hb_3 hb_5

/-- Reverse `invInitG` part of `invCleanG`, restoring `ZeroFrom 6` and exact original `ρ`. -/
private def invRevInitPart37 : Stmt 37 :=
  .seq (zeroReg 17)
  (.seq (addCopies 0 19 26 1)
  (.seq (RMEmitGcdClean.shiftStmt 12 (RMEmitGcdClean.emitInvInitRevAt 7 3 2 4))
  (.seq (zeroReg 19)
  (.seq (zeroReg 16)
  (.seq (zeroReg 15)
  (.seq (zeroReg 14)
        (zeroReg 13)))))))

private theorem invRevInitPart37_spec {m : Nat} {w : List OutSym}
    (ρ ρ6 : Regs 37) (pos : Nat) (hz0 : ZeroFrom 6 ρ) (hz6 : ZeroFrom 19 ρ6)
    (hlo6 : ∀ i : Fin 38, i.val < 12 → ρ6 i = ρ i)
    (h6_12 : ρ6 12 = 0) (h6_13 : ρ6 13 = ρ 3) (h6_14 : ρ6 14 = ρ 3 + 1)
    (h6_15 : ρ6 15 = ρ 1) (h6_16 : ρ6 16 = ρ 5)
    (h6_17 : ρ6 17 = ρ 5 + invLoopOff (ρ 3)) (h6_18 : ρ6 18 = 0)
    (hAbm : ρ 0 + (ρ 3 + 1) ≤ m) (hNrm : ρ 1 + (ρ 3 + 1) ≤ m)
    (hPm : ρ 5 + invSize (ρ 3) ≤ m)
    (hAbP : Out (ρ 0) (ρ 3 + 1) (ρ 5) (invSize (ρ 3)))
    (hNrP : Out (ρ 1) (ρ 3 + 1) (ρ 5) (invSize (ρ 3))) :
    Runs w invRevInitPart37 ρ6 pos ρ pos
      ((ρ 3 + 1) * (512 * m + 100) + 1300 * m + 700)
      (encodeQuantumGates (compile m (invInitG (ρ 0) (ρ 1) (ρ 3) (ρ 5)).reverse)) := by
  have hoo : invOutOff (ρ 3) = invStateSize (ρ 3) + 2 * (ρ 3 + 1) * euSize (ρ 3) := rfl
  have hsz : invSize (ρ 3) = invOutOff (ρ 3) + geqSize (ρ 3 + 1) + (ρ 3 + 1) := rfl
  have hio : invLoopOff (ρ 3) = invStateSize (ρ 3) := rfl
  have s8 := zeroReg_spec (w := w) (17 : Fin 38) (ρ 5 + invLoopOff (ρ 3)) ρ6 pos h6_17
  set ρ8 := setR ρ6 17 0
  have s9 := addCopies_spec (w := w) 0 19 26 (by decide) (by decide) (by decide) 1 ρ8 pos
    (by simp only [ρ8]; rw [setR38_ne' (by decide), hz6 26 (by decide)])
  set ρ9 := setR ρ8 19 (ρ8 19 + 1 * ρ8 0)
  let σ9 : Regs 25 := fun i => ρ9 (RMEmitGcdClean.shiftReg 12 25 i)
  have hσ9_z : ZeroFrom 14 σ9 := fun i hi => by
    simp only [σ9, RMEmitGcdClean.shiftReg, ρ9, ρ8]
    rw [setR38_ne' (by dsimp; omega), setR38_ne' (by dsimp; omega)]
    exact hz6 ⟨12 + i.val, by omega⟩ (by dsimp; omega)
  have h9_19 : ρ9 19 = ρ 0 := by
    simp only [ρ9, ρ8, setR_same]
    rw [setR38_ne' (by decide), setR38_ne' (by decide), hz6 19 (by decide), hlo6 0 (by decide)]; omega
  have h9_15 : ρ9 15 = ρ 1 := by simp only [ρ9, ρ8]; rw [setR38_ne' (by decide), setR38_ne' (by decide), h6_15]
  have h9_14 : ρ9 14 = ρ 3 + 1 := by simp only [ρ9, ρ8]; rw [setR38_ne' (by decide), setR38_ne' (by decide), h6_14]
  have h9_16 : ρ9 16 = ρ 5 := by simp only [ρ9, ρ8]; rw [setR38_ne' (by decide), setR38_ne' (by decide), h6_16]
  have s10' := RMEmitGcdClean.emitInvInitRevAt_spec (m := m) (w := w) 7 3 2 4
    (by decide) (by decide) (by decide) (by decide) σ9 pos hσ9_z
    (by change ρ9 19 + ρ9 14 ≤ m; rw [h9_19, h9_14]; exact hAbm)
    (by change ρ9 15 + ρ9 14 ≤ m; rw [h9_15, h9_14]; exact hNrm)
    (by change ρ9 16 + invStateSize (ρ9 14 - 1) ≤ m; rw [h9_16, h9_14, Nat.add_sub_cancel]; omega)
    (by change 1 ≤ ρ9 14; rw [h9_14]; omega)
    (by change Out (ρ9 19) (ρ9 14) (ρ9 16) (invStateSize (ρ9 14 - 1)); rw [h9_19, h9_14, h9_16, Nat.add_sub_cancel]; unfold Out at hAbP ⊢; omega)
    (by change Out (ρ9 15) (ρ9 14) (ρ9 16) (invStateSize (ρ9 14 - 1)); rw [h9_15, h9_14, h9_16, Nat.add_sub_cancel]; unfold Out at hNrP ⊢; omega)
  have s10 := RMEmitGcdClean.runs_shiftStmt_self (d := 12) s10' ρ9 (fun _ => rfl)
  have s11 := zeroReg_spec (w := w) 19 (ρ 0) ρ9 pos h9_19
  set ρ11 := setR ρ9 19 0
  have s12 := zeroReg_spec (w := w) 16 (ρ 5) ρ11 pos (by simp only [ρ11]; rw [setR38_ne' (by decide), h9_16])
  set ρ12 := setR ρ11 16 0
  have s13 := zeroReg_spec (w := w) 15 (ρ 1) ρ12 pos (by simp only [ρ12, ρ11]; rw [setR38_ne' (by decide), setR38_ne' (by decide), h9_15])
  set ρ13 := setR ρ12 15 0
  have s14 := zeroReg_spec (w := w) 14 (ρ 3 + 1) ρ13 pos (by simp only [ρ13, ρ12, ρ11]; rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), h9_14])
  set ρ14 := setR ρ13 14 0
  have s15 := zeroReg_spec (w := w) 13 (ρ 3) ρ14 pos
    (by simp only [ρ14, ρ13, ρ12, ρ11, ρ9, ρ8]
        rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide),
            setR38_ne' (by decide), setR38_ne' (by decide), h6_13])
  set ρ15 := setR ρ14 13 0
  have hρ15 : ρ15 = ρ := by
    funext i
    have hcases : i.val < 12 ∨ i.val = 12 ∨ i.val = 13 ∨ i.val = 14 ∨ i.val = 15 ∨ i.val = 16 ∨
        i.val = 17 ∨ i.val = 18 ∨ i.val = 19 ∨ 20 ≤ i.val := by omega
    rcases hcases with h | h | h | h | h | h | h | h | h | h
    · simp only [ρ15, ρ14, ρ13, ρ12, ρ11, ρ9, ρ8]
      rw [setR38_ne' (by omega), setR38_ne' (by omega), setR38_ne' (by omega), setR38_ne' (by omega),
          setR38_ne' (by omega), setR38_ne' (by omega), setR38_ne' (by omega), hlo6 i h]
    · have : i = 12 := Fin.ext h; subst this
      simp only [ρ15, ρ14, ρ13, ρ12, ρ11, ρ9, ρ8]
      rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide),
          setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), h6_12, hz0 12 (by decide)]
    · have : i = 13 := Fin.ext h; subst this; simp only [ρ15, setR_same, hz0 13 (by decide)]
    · have : i = 14 := Fin.ext h; subst this; simp only [ρ15, ρ14]; rw [setR38_ne' (by decide), setR_same, hz0 14 (by decide)]
    · have : i = 15 := Fin.ext h; subst this; simp only [ρ15, ρ14, ρ13]; rw [setR38_ne' (by decide), setR38_ne' (by decide), setR_same, hz0 15 (by decide)]
    · have : i = 16 := Fin.ext h; subst this; simp only [ρ15, ρ14, ρ13, ρ12]; rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR_same, hz0 16 (by decide)]
    · have : i = 17 := Fin.ext h; subst this
      simp only [ρ15, ρ14, ρ13, ρ12, ρ11, ρ9, ρ8]
      rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide),
          setR38_ne' (by decide), setR38_ne' (by decide), setR_same, hz0 17 (by decide)]
    · have : i = 18 := Fin.ext h; subst this
      simp only [ρ15, ρ14, ρ13, ρ12, ρ11, ρ9, ρ8]
      rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide),
          setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), h6_18, hz0 18 (by decide)]
    · have : i = 19 := Fin.ext h; subst this
      simp only [ρ15, ρ14, ρ13, ρ12, ρ11]
      rw [setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR38_ne' (by decide), setR_same, hz0 19 (by decide)]
    · simp only [ρ15, ρ14, ρ13, ρ12, ρ11, ρ9, ρ8]
      rw [setR38_ne' (by omega), setR38_ne' (by omega), setR38_ne' (by omega), setR38_ne' (by omega),
          setR38_ne' (by omega), setR38_ne' (by omega), setR38_ne' (by omega), hz6 i (by omega), hz0 i (by omega)]
  have hseq := runs_seq s8 (runs_seq s9 (runs_seq s10 (runs_seq s11 (runs_seq s12 (runs_seq s13 (runs_seq s14 s15))))))
  simp only [List.nil_append, List.append_nil] at hseq
  rw [hρ15] at hseq
  have hσ9_7 : σ9 7 = ρ 0 := h9_19
  have hσ9_3 : σ9 3 = ρ 1 := h9_15
  have hσ9_2 : σ9 2 = ρ 3 + 1 := h9_14
  have hσ9_4 : σ9 4 = ρ 5 := h9_16
  have h8_0 : ρ8 0 = ρ 0 := by simp only [ρ8]; rw [setR38_ne' (by decide), hlo6 0 (by decide)]
  rw [hσ9_7, hσ9_3, hσ9_2, hσ9_4, Nat.add_sub_cancel, h8_0] at hseq
  have hcost :
      6 * (ρ 5 + invLoopOff (ρ 3)) + 2 + (1 * (16 * ρ 0 + 10) + 1 +
      ((ρ 3 + 1) * (512 * m + 100) + 1200 * m + 600 +
      (6 * ρ 0 + 2 + (6 * ρ 5 + 2 + (6 * ρ 1 + 2 + (6 * (ρ 3 + 1) + 2 + (6 * ρ 3 + 2))))))) ≤
      (ρ 3 + 1) * (512 * m + 100) + 1300 * m + 700 := by
    generalize (ρ 3 + 1) * (512 * m + 100) = M
    omega
  exact runs_mono hcost hseq

private def invRevPart37 : Stmt 37 :=
  .seq invRevLoopPart37 invRevInitPart37

private theorem invRevPart_cost_le (M W m : Nat) :
    M + W * (350 * m + 250) + 320 * m + 300 + (W * (512 * m + 100) + 1300 * m + 700) ≤
    M + W * (900 * m + 400) + 1650 * m + 1000 := by
  have hlin : W * (350 * m + 250) + W * (512 * m + 100) ≤ W * (900 * m + 400) := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
  omega

private theorem invRevPart37_spec {m : Nat} {w : List OutSym}
    (ρ ρ' : Regs 37) (pos : Nat) (hz0 : ZeroFrom 6 ρ) (hz' : ZeroFrom 19 ρ')
    (hlo : ∀ i : Fin 38, i.val < 12 → ρ' i = ρ i)
    (h12 : ρ' 12 = 0) (h13 : ρ' 13 = ρ 3) (h14 : ρ' 14 = ρ 3 + 1)
    (h15 : ρ' 15 = ρ 1)
    (h16 : ρ' 16 = euBase (ρ 3) (ρ 5) (invSteps (ρ 3)) (ρ 5 + invLoopOff (ρ 3)))
    (h17 : ρ' 17 = ρ 5 + invOutOff (ρ 3)) (h18 : ρ' 18 = 0)
    (hAbm : ρ 0 + (ρ 3 + 1) ≤ m) (hNrm : ρ 1 + (ρ 3 + 1) ≤ m)
    (hPm : ρ 5 + invSize (ρ 3) ≤ m)
    (hAbP : Out (ρ 0) (ρ 3 + 1) (ρ 5) (invSize (ρ 3)))
    (hNrP : Out (ρ 1) (ρ 3 + 1) (ρ 5) (invSize (ρ 3))) :
    Runs w invRevPart37 ρ' pos ρ pos
      (2 * (ρ 3 + 1) * ((ρ 3 + 1) * ((ρ 3 + 1) * (12192 * m + 2130) + 16300 * m + 8350) +
        17800 * m + 11400) + (ρ 3 + 1) * (900 * m + 400) + 1650 * m + 1000)
      (encodeQuantumGates (compile m
        (invInitG (ρ 0) (ρ 1) (ρ 3) (ρ 5) ++
         euLoopG (ρ 1) (ρ 3) (ρ 5) (invSteps (ρ 3)) (ρ 5 + invLoopOff (ρ 3))).reverse)) := by
  obtain ⟨ρ6, hz6, hlo6, h6_12, h6_13, h6_14, h6_15, h6_16, h6_17, h6_18, s1⟩ :=
    invRevLoopPart37_spec (m := m) (w := w) ρ ρ' pos hz' hlo
      h12 h13 h14 h15 h16 h17 h18 hNrm hPm hNrP
  have s2 := invRevInitPart37_spec (m := m) (w := w) ρ ρ6 pos hz0 hz6 hlo6
    h6_12 h6_13 h6_14 h6_15 h6_16 h6_17 h6_18 hAbm hNrm hPm hAbP hNrP
  have hseq := runs_seq s1 s2
  rw [← encodeQuantumGates_compile_append, ← List.reverse_append] at hseq
  exact runs_mono (invRevPart_cost_le _ (ρ 3 + 1) m) hseq

private theorem invClean_cost_inner (W m : Nat) :
    2 * (W * (W * (12192 * m + 2076) + 15900 * m + 7950) + 10200 * m + 6760) +
    2 * (W * (W * (12192 * m + 2130) + 16300 * m + 8350) + 17800 * m + 11400) +
    (7100 * m + 1550) ≤
    W * (W * (48768 * m + 8412) + 64400 * m + 32600) + 64000 * m + 38000 := by
  have hstep1 : ∀ a b : Nat,
      2 * (a + 10200 * m + 6760) + 2 * (b + 17800 * m + 11400) + (7100 * m + 1550) ≤
      2 * (a + b) + 64000 * m + 38000 := by intros; omega
  have h2 : W * (W * (12192 * m + 2076) + 15900 * m + 7950) +
      W * (W * (12192 * m + 2130) + 16300 * m + 8350) =
      W * (W * (24384 * m + 4206) + 32200 * m + 16300) := by
    rw [← Nat.mul_add]
    apply congrArg (W * ·)
    have hinner : W * (12192 * m + 2076) + W * (12192 * m + 2130) = W * (24384 * m + 4206) := by
      rw [← Nat.mul_add]; exact congrArg (W * ·) (by omega)
    have hcomb : ∀ x y z : Nat, x + y = z → x + 15900 * m + 7950 + (y + 16300 * m + 8350) = z + 32200 * m + 16300 := by
      intros; omega
    exact hcomb _ _ _ hinner
  have h3 : 2 * (W * (W * (24384 * m + 4206) + 32200 * m + 16300)) =
      W * (W * (48768 * m + 8412) + 64400 * m + 32600) := by
    rw [← Nat.mul_assoc, Nat.mul_comm 2 W, Nat.mul_assoc]
    apply congrArg (W * ·)
    have hinner : 2 * (W * (24384 * m + 4206)) = W * (48768 * m + 8412) := by
      rw [← Nat.mul_assoc, Nat.mul_comm 2 W, Nat.mul_assoc]; exact congrArg (W * ·) (by omega)
    have hcomb : ∀ x y : Nat, 2 * x = y → 2 * (x + 32200 * m + 16300) = y + 64400 * m + 32600 := by
      intros; omega
    exact hcomb _ _ hinner
  have hfin := hstep1 (W * (W * (12192 * m + 2076) + 15900 * m + 7950))
    (W * (W * (12192 * m + 2130) + 16300 * m + 8350))
  rw [h2, h3] at hfin; exact hfin

private theorem invClean_cost_comb (W m : Nat) :
    2 * W * (W * (W * (12192 * m + 2076) + 15900 * m + 7950) + 10200 * m + 6760) +
      W * (512 * m + 64) + 1400 * m + 800 +
    (W * (5600 * m + 1040) + 4000 * m + 3000 +
      (2 * W * (W * (W * (12192 * m + 2130) + 16300 * m + 8350) + 17800 * m + 11400) +
        W * (900 * m + 400) + 1650 * m + 1000)) ≤
    W * (W * (W * (48768 * m + 8412) + 64400 * m + 32600) + 64000 * m + 38000) + 7200 * m + 5000 := by
  have hlin : W * (512 * m + 64) + W * (5600 * m + 1040) + W * (900 * m + 400) ≤
      W * (7100 * m + 1550) := by
    rw [← Nat.mul_add, ← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
  have hbig :
      2 * W * (W * (W * (12192 * m + 2076) + 15900 * m + 7950) + 10200 * m + 6760) +
      2 * W * (W * (W * (12192 * m + 2130) + 16300 * m + 8350) + 17800 * m + 11400) +
      W * (7100 * m + 1550) ≤
      W * (W * (W * (48768 * m + 8412) + 64400 * m + 32600) + 64000 * m + 38000) := by
    rw [Nat.mul_comm 2 W, Nat.mul_assoc, Nat.mul_assoc, ← Nat.mul_add, ← Nat.mul_add]
    exact Nat.mul_le_mul_left W (invClean_cost_inner W m)
  have hcomb : ∀ A1 A2 B1 B2 B3 L R : Nat, B1 + B2 + B3 ≤ L → A1 + A2 + L ≤ R →
      A1 + B1 + 1400 * m + 800 + (B2 + 4000 * m + 3000 + (A2 + B3 + 1650 * m + 1000)) ≤
      R + 7200 * m + 5000 := by intros; omega
  exact hcomb _ _ _ _ _ _ _ hlin hbig

/-- Unified state-preserving emitter for `invCleanG` (`rev = false`) and `(invCleanG).reverse` (`rev = true`)
    in `Stmt 37`. Inputs in `0..5`: `0 = Ab, 1 = Nr, 2 = Tb, 3 = w, 4 = w+1, 5 = p`, with `ZeroFrom 6 ρ`. -/
def emitInvClean37 (rev : Bool) : Stmt 37 :=
  .seq invFwdPart37
  (.seq (invMidPart37 rev)
        invRevPart37)

theorem emitInvClean37_spec {m : Nat} {w : List OutSym} (rev : Bool)
    (ρ : Regs 37) (pos : Nat) (hz : ZeroFrom 6 ρ)
    (hW1eq : ρ 4 = ρ 3 + 1)
    (hAbm : ρ 0 + (ρ 3 + 1) ≤ m) (hNrm : ρ 1 + (ρ 3 + 1) ≤ m)
    (hTbm : ρ 2 + (ρ 3 + 1) ≤ m) (hPm : ρ 5 + invSize (ρ 3) ≤ m)
    (hAbP : Out (ρ 0) (ρ 3 + 1) (ρ 5) (invSize (ρ 3)))
    (hNrP : Out (ρ 1) (ρ 3 + 1) (ρ 5) (invSize (ρ 3)))
    (hTbP : Out (ρ 2) (ρ 3 + 1) (ρ 5) (invSize (ρ 3))) :
    Runs w (emitInvClean37 rev) ρ pos ρ pos
      ((ρ 3 + 1) * ((ρ 3 + 1) * ((ρ 3 + 1) * (48768 * m + 8412) + 64400 * m + 32600) +
        64000 * m + 38000) + 7200 * m + 5000)
      (encodeQuantumGates (compile m
        (if rev then (invCleanG (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 5)).reverse
         else invCleanG (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 5)))) := by
  obtain ⟨ρ', hz', hlo, h12, h13, h14, h15, h16, h17, h18, s1⟩ :=
    invFwdPart37_spec (m := m) (w := w) ρ pos hz hW1eq hAbm hNrm hPm hAbP hNrP
  have s2 := invMidPart37_spec (m := m) (w := w) rev ρ' pos hz'
    (by rw [hlo 6 (by decide), hz 6 (by decide)])
    (by rw [hlo 7 (by decide), hz 7 (by decide)])
    (by rw [hlo 4 (by decide), hlo 3 (by decide)]; exact hW1eq)
    h12 (by rw [hlo 3 (by decide)]; exact h13) (by rw [hlo 3 (by decide)]; exact h14)
    (by rw [hlo 1 (by decide)]; exact h15)
    (by rw [hlo 3 (by decide), hlo 5 (by decide)]; exact h16)
    (by rw [hlo 5 (by decide), hlo 3 (by decide)]; exact h17) h18
    (by rw [hlo 1 (by decide), hlo 3 (by decide)]; exact hNrm)
    (by rw [hlo 2 (by decide), hlo 3 (by decide)]; exact hTbm)
    (by rw [hlo 5 (by decide), hlo 3 (by decide)]; exact hPm)
    (by rw [hlo 1 (by decide), hlo 3 (by decide), hlo 5 (by decide)]; exact hNrP)
    (by rw [hlo 2 (by decide), hlo 3 (by decide), hlo 5 (by decide)]; exact hTbP)
  rw [hlo 1 (by decide), hlo 2 (by decide), hlo 3 (by decide), hlo 5 (by decide)] at s2
  have s3 := invRevPart37_spec (m := m) (w := w) ρ ρ' pos hz hz' hlo
    h12 h13 h14 h15 h16 h17 h18 hAbm hNrm hPm hAbP hNrP
  have hseq := runs_seq s1 (runs_seq s2 s3)
  simp only [← encodeQuantumGates_compile_append] at hseq
  have hout :
      (invInitG (ρ 0) (ρ 1) (ρ 3) (ρ 5) ++
        euLoopG (ρ 1) (ρ 3) (ρ 5) (invSteps (ρ 3)) (ρ 5 + invLoopOff (ρ 3))) ++
      ((invOutG (ρ 1)
          (euBase (ρ 3) (ρ 5) (invSteps (ρ 3)) (ρ 5 + invLoopOff (ρ 3)) + 2 * (ρ 3 + 1))
          (euBase (ρ 3) (ρ 5) (invSteps (ρ 3)) (ρ 5 + invLoopOff (ρ 3)) + 4 * (ρ 3 + 1))
          (invRes (ρ 3) (ρ 5)) (ρ 3) (ρ 5 + invOutOff (ρ 3)) ++
        (if rev then (copyG (invRes (ρ 3) (ρ 5)) (ρ 2) (ρ 3 + 1)).reverse
         else copyG (invRes (ρ 3) (ρ 5)) (ρ 2) (ρ 3 + 1)) ++
        (invOutG (ρ 1)
          (euBase (ρ 3) (ρ 5) (invSteps (ρ 3)) (ρ 5 + invLoopOff (ρ 3)) + 2 * (ρ 3 + 1))
          (euBase (ρ 3) (ρ 5) (invSteps (ρ 3)) (ρ 5 + invLoopOff (ρ 3)) + 4 * (ρ 3 + 1))
          (invRes (ρ 3) (ρ 5)) (ρ 3) (ρ 5 + invOutOff (ρ 3))).reverse) ++
       (invInitG (ρ 0) (ρ 1) (ρ 3) (ρ 5) ++
        euLoopG (ρ 1) (ρ 3) (ρ 5) (invSteps (ρ 3)) (ρ 5 + invLoopOff (ρ 3))).reverse) =
      (if rev then (invCleanG (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 5)).reverse
       else invCleanG (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 5)) := by
    cases rev <;> simp only [invCleanG, invA, List.reverse_append, List.reverse_reverse, List.append_assoc,
      Bool.false_eq_true, ↓reduceIte]
  rw [hout] at hseq
  exact runs_mono (invClean_cost_comb (ρ 3 + 1) m) hseq


/-! ## Part 4: State-preserving `coreG` emitter (`emitCore37`) -/

/-- State-preserving `setMG` emitter in `Stmt 37` (inputs `≥ 26`, `ZeroLt 26 ρ`). -/
def emitSetMG37 (rQ rCr rMb rN : Fin 38) : Stmt 37 :=
  .seq (addCopies rQ 0 4 1)
  (.seq (addCopies rCr 1 4 1)
  (.seq (addCopies rMb 2 4 1)
  (.seq (addCopies rN 3 4 1)
  (.seq (lift25_37 (emitSetMGAt 0 1 2 3))
  (.seq (zeroReg 0)
  (.seq (zeroReg 1)
  (.seq (zeroReg 2)
        (zeroReg 3))))))))

theorem emitSetMG37_spec {m : Nat} {w : List OutSym} (rQ rCr rMb rN : Fin 38)
    (hQ : 26 ≤ rQ.val) (hCr : 26 ≤ rCr.val) (hMb : 26 ≤ rMb.val) (hN : 26 ≤ rN.val)
    (ρ : Regs 37) (pos : Nat) (hz : ZeroLt 26 ρ)
    (hqm : ρ rQ < m) (hcrm : ρ rCr + ρ rN ≤ m) (hmbm : ρ rMb + ρ rN ≤ m) (hNpos : 1 ≤ ρ rN)
    (hqmb : ρ rQ < ρ rMb ∨ ρ rMb + ρ rN ≤ ρ rQ) (hcrmb : ρ rCr ≠ ρ rMb) :
    Runs w (emitSetMG37 rQ rCr rMb rN) ρ pos ρ pos
      (ρ rN * (288 * m + 36) + 1000 * m + 600)
      (encodeQuantumGates (compile m (setMG (ρ rQ) (ρ rCr) (ρ rMb) (ρ rN)))) := by
  have hbQ : ρ rQ ≤ m := by omega
  have hbCr : ρ rCr ≤ m := by omega
  have hbMb : ρ rMb ≤ m := by omega
  have hbN : ρ rN ≤ m := by omega
  have s1 := addCopies_spec (w := w) rQ 0 4 (Fin.ne_of_val_ne (by show rQ.val ≠ 0; omega))
    (Fin.ne_of_val_ne (by show rQ.val ≠ 4; omega)) (by decide) 1 ρ pos (hz 4 (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 0 (ρ 0 + 1 * ρ rQ) := ⟨_, rfl⟩; rw [← hρ1] at s1
  have h1_hi : ∀ i : Fin 38, 26 ≤ i.val → ρ1 i = ρ i := fun i hi => by rw [hρ1, setR38_ne' (by omega)]
  have s2 := addCopies_spec (w := w) rCr 1 4 (Fin.ne_of_val_ne (by show rCr.val ≠ 1; omega))
    (Fin.ne_of_val_ne (by show rCr.val ≠ 4; omega)) (by decide) 1 ρ1 pos
    (by rw [hρ1, setR38_ne' (by decide)]; exact hz 4 (by decide))
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 1 (ρ1 1 + 1 * ρ1 rCr) := ⟨_, rfl⟩; rw [← hρ2] at s2
  have h2_hi : ∀ i : Fin 38, 26 ≤ i.val → ρ2 i = ρ i := fun i hi => by rw [hρ2, setR38_ne' (by omega)]; exact h1_hi i hi
  have s3 := addCopies_spec (w := w) rMb 2 4 (Fin.ne_of_val_ne (by show rMb.val ≠ 2; omega))
    (Fin.ne_of_val_ne (by show rMb.val ≠ 4; omega)) (by decide) 1 ρ2 pos
    (by rw [hρ2, setR38_ne' (by decide), hρ1, setR38_ne' (by decide)]; exact hz 4 (by decide))
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 2 (ρ2 2 + 1 * ρ2 rMb) := ⟨_, rfl⟩; rw [← hρ3] at s3
  have h3_hi : ∀ i : Fin 38, 26 ≤ i.val → ρ3 i = ρ i := fun i hi => by rw [hρ3, setR38_ne' (by omega)]; exact h2_hi i hi
  have s4 := addCopies_spec (w := w) rN 3 4 (Fin.ne_of_val_ne (by show rN.val ≠ 3; omega))
    (Fin.ne_of_val_ne (by show rN.val ≠ 4; omega)) (by decide) 1 ρ3 pos
    (by rw [hρ3, setR38_ne' (by decide), hρ2, setR38_ne' (by decide), hρ1, setR38_ne' (by decide)]; exact hz 4 (by decide))
  obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 3 (ρ3 3 + 1 * ρ3 rN) := ⟨_, rfl⟩; rw [← hρ4] at s4
  have h4_0 : ρ4 0 = ρ rQ := by
    rw [hρ4, setR38_ne' (by decide), hρ3, setR38_ne' (by decide), hρ2, setR38_ne' (by decide), hρ1, setR_same, hz 0 (by decide), Nat.zero_add, Nat.one_mul]
  have h4_1 : ρ4 1 = ρ rCr := by
    rw [hρ4, setR38_ne' (by decide), hρ3, setR38_ne' (by decide), hρ2, setR_same, h1_hi rCr hCr, hρ1, setR38_ne' (by decide), hz 1 (by decide), Nat.zero_add, Nat.one_mul]
  have h4_2 : ρ4 2 = ρ rMb := by
    rw [hρ4, setR38_ne' (by decide), hρ3, setR_same, h2_hi rMb hMb, hρ2, setR38_ne' (by decide), hρ1, setR38_ne' (by decide), hz 2 (by decide), Nat.zero_add, Nat.one_mul]
  have h4_3 : ρ4 3 = ρ rN := by
    rw [hρ4, setR_same, h3_hi rN hN, hρ3, setR38_ne' (by decide), hρ2, setR38_ne' (by decide), hρ1, setR38_ne' (by decide), hz 3 (by decide), Nat.zero_add, Nat.one_mul]
  have h4_z14 : ZeroFrom 14 (fun i : Fin 26 => ρ4 (liftReg (by decide : 25 ≤ 37) i)) := fun i hi => by
    dsimp only
    rw [hρ4, setR38_ne' (by dsimp [liftReg]; omega), hρ3, setR38_ne' (by dsimp [liftReg]; omega),
        hρ2, setR38_ne' (by dsimp [liftReg]; omega), hρ1, setR38_ne' (by dsimp [liftReg]; omega)]
    exact hz (liftReg (by decide : 25 ≤ 37) i) (by show i.val < 26; exact i.isLt)
  have s5' := emitSetMGAt_spec (m := m) (w := w) 0 1 2 3 (by decide) (by decide) (by decide) (by decide)
    (fun i : Fin 26 => ρ4 (liftReg (by decide : 25 ≤ 37) i)) pos h4_z14
    (by show ρ4 0 < m; rw [h4_0]; exact hqm)
    (by show ρ4 1 + ρ4 3 ≤ m; rw [h4_1, h4_3]; exact hcrm)
    (by show ρ4 2 + ρ4 3 ≤ m; rw [h4_2, h4_3]; exact hmbm)
    (by show 1 ≤ ρ4 3; rw [h4_3]; exact hNpos)
    (by show ρ4 0 < ρ4 2 ∨ ρ4 2 + ρ4 3 ≤ ρ4 0; rw [h4_0, h4_2, h4_3]; exact hqmb)
    (by show ρ4 1 ≠ ρ4 2; rw [h4_1, h4_2]; exact hcrmb)
  have s5 := runs_liftStmt_preserve (by decide : 25 ≤ 37) s5'
  have s6 := zeroReg_spec (w := w) 0 (ρ rQ) ρ4 pos h4_0
  obtain ⟨ρ6, hρ6⟩ : ∃ x, x = setR ρ4 0 0 := ⟨_, rfl⟩; rw [← hρ6] at s6
  have s7 := zeroReg_spec (w := w) 1 (ρ rCr) ρ6 pos (by rw [hρ6, setR38_ne' (by decide), h4_1])
  obtain ⟨ρ7, hρ7⟩ : ∃ x, x = setR ρ6 1 0 := ⟨_, rfl⟩; rw [← hρ7] at s7
  have s8 := zeroReg_spec (w := w) 2 (ρ rMb) ρ7 pos (by rw [hρ7, setR38_ne' (by decide), hρ6, setR38_ne' (by decide), h4_2])
  obtain ⟨ρ8, hρ8⟩ : ∃ x, x = setR ρ7 2 0 := ⟨_, rfl⟩; rw [← hρ8] at s8
  have s9 := zeroReg_spec (w := w) 3 (ρ rN) ρ8 pos
    (by rw [hρ8, setR38_ne' (by decide), hρ7, setR38_ne' (by decide), hρ6, setR38_ne' (by decide), h4_3])
  obtain ⟨ρ9, hρ9⟩ : ∃ x, x = setR ρ8 3 0 := ⟨_, rfl⟩; rw [← hρ9] at s9
  have hρ9_eq : ρ9 = ρ := by
    funext i
    have hcases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ 4 ≤ i.val := by omega
    rcases hcases with h | h | h | h | h
    · have : i = 0 := Fin.ext h; subst this
      rw [hρ9, setR38_ne' (by decide), hρ8, setR38_ne' (by decide), hρ7, setR38_ne' (by decide), hρ6, setR_same, hz 0 (by decide)]
    · have : i = 1 := Fin.ext h; subst this
      rw [hρ9, setR38_ne' (by decide), hρ8, setR38_ne' (by decide), hρ7, setR_same, hz 1 (by decide)]
    · have : i = 2 := Fin.ext h; subst this
      rw [hρ9, setR38_ne' (by decide), hρ8, setR_same, hz 2 (by decide)]
    · have : i = 3 := Fin.ext h; subst this
      rw [hρ9, setR_same, hz 3 (by decide)]
    · rw [hρ9, setR38_ne' (by omega), hρ8, setR38_ne' (by omega), hρ7, setR38_ne' (by omega), hρ6, setR38_ne' (by omega),
          hρ4, setR38_ne' (by omega), hρ3, setR38_ne' (by omega), hρ2, setR38_ne' (by omega), hρ1, setR38_ne' (by omega)]
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6 (runs_seq s7 (runs_seq s8 s9)))))))
  simp only [List.nil_append, List.append_nil, hρ9_eq] at hseq
  have hL0 : ρ4 (liftReg (by decide : 25 ≤ 37) 0) = ρ rQ := h4_0
  have hL1 : ρ4 (liftReg (by decide : 25 ≤ 37) 1) = ρ rCr := h4_1
  have hL2 : ρ4 (liftReg (by decide : 25 ≤ 37) 2) = ρ rMb := h4_2
  have hL3 : ρ4 (liftReg (by decide : 25 ≤ 37) 3) = ρ rN := h4_3
  rw [hL0, hL1, hL2, hL3] at hseq
  refine runs_mono ?_ hseq
  rw [h1_hi rCr hCr, h2_hi rMb hMb, h3_hi rN hN]
  have hcomb : ∀ M : Nat,
      1 * (16 * ρ rQ + 10) + 1 + (1 * (16 * ρ rCr + 10) + 1 + (1 * (16 * ρ rMb + 10) + 1 +
      (1 * (16 * ρ rN + 10) + 1 + (M + 900 * m + 500 + (6 * ρ rQ + 2 + (6 * ρ rCr + 2 + (6 * ρ rMb + 2 + (6 * ρ rN + 2)))))))) ≤
      M + 1000 * m + 600 := by
    intro M; clear s1 s2 s3 s4 s5' s5 s6 s7 s8 s9 hseq; omega
  exact hcomb _

/-- State-preserving reverse `(setMG).reverse` emitter in `Stmt 37` (inputs `≥ 26`, `ZeroLt 26 ρ`). -/
def emitSetMGRev37 (rQ rCr rMb rN : Fin 38) : Stmt 37 :=
  .seq (addCopies rQ 0 4 1)
  (.seq (addCopies rCr 1 4 1)
  (.seq (addCopies rMb 2 4 1)
  (.seq (addCopies rN 3 4 1)
  (.seq (lift25_37 (emitSetMGRevAt 0 1 2 3))
  (.seq (zeroReg 0)
  (.seq (zeroReg 1)
  (.seq (zeroReg 2)
        (zeroReg 3))))))))

theorem emitSetMGRev37_spec {m : Nat} {w : List OutSym} (rQ rCr rMb rN : Fin 38)
    (hQ : 26 ≤ rQ.val) (hCr : 26 ≤ rCr.val) (hMb : 26 ≤ rMb.val) (hN : 26 ≤ rN.val)
    (ρ : Regs 37) (pos : Nat) (hz : ZeroLt 26 ρ)
    (hqm : ρ rQ < m) (hcrm : ρ rCr + ρ rN ≤ m) (hmbm : ρ rMb + ρ rN ≤ m) (hNpos : 1 ≤ ρ rN)
    (hqmb : ρ rQ < ρ rMb ∨ ρ rMb + ρ rN ≤ ρ rQ) (hcrmb : ρ rCr ≠ ρ rMb) :
    Runs w (emitSetMGRev37 rQ rCr rMb rN) ρ pos ρ pos
      (ρ rN * (288 * m + 60) + 1000 * m + 650)
      (encodeQuantumGates (compile m (setMG (ρ rQ) (ρ rCr) (ρ rMb) (ρ rN)).reverse)) := by
  have hbQ : ρ rQ ≤ m := by omega
  have hbCr : ρ rCr ≤ m := by omega
  have hbMb : ρ rMb ≤ m := by omega
  have hbN : ρ rN ≤ m := by omega
  have s1 := addCopies_spec (w := w) rQ 0 4 (Fin.ne_of_val_ne (by show rQ.val ≠ 0; omega))
    (Fin.ne_of_val_ne (by show rQ.val ≠ 4; omega)) (by decide) 1 ρ pos (hz 4 (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 0 (ρ 0 + 1 * ρ rQ) := ⟨_, rfl⟩; rw [← hρ1] at s1
  have h1_hi : ∀ i : Fin 38, 26 ≤ i.val → ρ1 i = ρ i := fun i hi => by rw [hρ1, setR38_ne' (by omega)]
  have s2 := addCopies_spec (w := w) rCr 1 4 (Fin.ne_of_val_ne (by show rCr.val ≠ 1; omega))
    (Fin.ne_of_val_ne (by show rCr.val ≠ 4; omega)) (by decide) 1 ρ1 pos
    (by rw [hρ1, setR38_ne' (by decide)]; exact hz 4 (by decide))
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 1 (ρ1 1 + 1 * ρ1 rCr) := ⟨_, rfl⟩; rw [← hρ2] at s2
  have h2_hi : ∀ i : Fin 38, 26 ≤ i.val → ρ2 i = ρ i := fun i hi => by rw [hρ2, setR38_ne' (by omega)]; exact h1_hi i hi
  have s3 := addCopies_spec (w := w) rMb 2 4 (Fin.ne_of_val_ne (by show rMb.val ≠ 2; omega))
    (Fin.ne_of_val_ne (by show rMb.val ≠ 4; omega)) (by decide) 1 ρ2 pos
    (by rw [hρ2, setR38_ne' (by decide), hρ1, setR38_ne' (by decide)]; exact hz 4 (by decide))
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 2 (ρ2 2 + 1 * ρ2 rMb) := ⟨_, rfl⟩; rw [← hρ3] at s3
  have h3_hi : ∀ i : Fin 38, 26 ≤ i.val → ρ3 i = ρ i := fun i hi => by rw [hρ3, setR38_ne' (by omega)]; exact h2_hi i hi
  have s4 := addCopies_spec (w := w) rN 3 4 (Fin.ne_of_val_ne (by show rN.val ≠ 3; omega))
    (Fin.ne_of_val_ne (by show rN.val ≠ 4; omega)) (by decide) 1 ρ3 pos
    (by rw [hρ3, setR38_ne' (by decide), hρ2, setR38_ne' (by decide), hρ1, setR38_ne' (by decide)]; exact hz 4 (by decide))
  obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 3 (ρ3 3 + 1 * ρ3 rN) := ⟨_, rfl⟩; rw [← hρ4] at s4
  have h4_0 : ρ4 0 = ρ rQ := by
    rw [hρ4, setR38_ne' (by decide), hρ3, setR38_ne' (by decide), hρ2, setR38_ne' (by decide), hρ1, setR_same, hz 0 (by decide), Nat.zero_add, Nat.one_mul]
  have h4_1 : ρ4 1 = ρ rCr := by
    rw [hρ4, setR38_ne' (by decide), hρ3, setR38_ne' (by decide), hρ2, setR_same, h1_hi rCr hCr, hρ1, setR38_ne' (by decide), hz 1 (by decide), Nat.zero_add, Nat.one_mul]
  have h4_2 : ρ4 2 = ρ rMb := by
    rw [hρ4, setR38_ne' (by decide), hρ3, setR_same, h2_hi rMb hMb, hρ2, setR38_ne' (by decide), hρ1, setR38_ne' (by decide), hz 2 (by decide), Nat.zero_add, Nat.one_mul]
  have h4_3 : ρ4 3 = ρ rN := by
    rw [hρ4, setR_same, h3_hi rN hN, hρ3, setR38_ne' (by decide), hρ2, setR38_ne' (by decide), hρ1, setR38_ne' (by decide), hz 3 (by decide), Nat.zero_add, Nat.one_mul]
  have h4_z14 : ZeroFrom 14 (fun i : Fin 26 => ρ4 (liftReg (by decide : 25 ≤ 37) i)) := fun i hi => by
    dsimp only
    rw [hρ4, setR38_ne' (by dsimp [liftReg]; omega), hρ3, setR38_ne' (by dsimp [liftReg]; omega),
        hρ2, setR38_ne' (by dsimp [liftReg]; omega), hρ1, setR38_ne' (by dsimp [liftReg]; omega)]
    exact hz (liftReg (by decide : 25 ≤ 37) i) (by show i.val < 26; exact i.isLt)
  have s5' := emitSetMGRevAt_spec (m := m) (w := w) 0 1 2 3 (by decide) (by decide) (by decide) (by decide)
    (fun i : Fin 26 => ρ4 (liftReg (by decide : 25 ≤ 37) i)) pos h4_z14
    (by show ρ4 0 < m; rw [h4_0]; exact hqm)
    (by show ρ4 1 + ρ4 3 ≤ m; rw [h4_1, h4_3]; exact hcrm)
    (by show ρ4 2 + ρ4 3 ≤ m; rw [h4_2, h4_3]; exact hmbm)
    (by show 1 ≤ ρ4 3; rw [h4_3]; exact hNpos)
    (by show ρ4 0 < ρ4 2 ∨ ρ4 2 + ρ4 3 ≤ ρ4 0; rw [h4_0, h4_2, h4_3]; exact hqmb)
    (by show ρ4 1 ≠ ρ4 2; rw [h4_1, h4_2]; exact hcrmb)
  have s5 := runs_liftStmt_preserve (by decide : 25 ≤ 37) s5'
  have s6 := zeroReg_spec (w := w) 0 (ρ rQ) ρ4 pos h4_0
  obtain ⟨ρ6, hρ6⟩ : ∃ x, x = setR ρ4 0 0 := ⟨_, rfl⟩; rw [← hρ6] at s6
  have s7 := zeroReg_spec (w := w) 1 (ρ rCr) ρ6 pos (by rw [hρ6, setR38_ne' (by decide), h4_1])
  obtain ⟨ρ7, hρ7⟩ : ∃ x, x = setR ρ6 1 0 := ⟨_, rfl⟩; rw [← hρ7] at s7
  have s8 := zeroReg_spec (w := w) 2 (ρ rMb) ρ7 pos (by rw [hρ7, setR38_ne' (by decide), hρ6, setR38_ne' (by decide), h4_2])
  obtain ⟨ρ8, hρ8⟩ : ∃ x, x = setR ρ7 2 0 := ⟨_, rfl⟩; rw [← hρ8] at s8
  have s9 := zeroReg_spec (w := w) 3 (ρ rN) ρ8 pos
    (by rw [hρ8, setR38_ne' (by decide), hρ7, setR38_ne' (by decide), hρ6, setR38_ne' (by decide), h4_3])
  obtain ⟨ρ9, hρ9⟩ : ∃ x, x = setR ρ8 3 0 := ⟨_, rfl⟩; rw [← hρ9] at s9
  have hρ9_eq : ρ9 = ρ := by
    funext i
    have hcases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ 4 ≤ i.val := by omega
    rcases hcases with h | h | h | h | h
    · have : i = 0 := Fin.ext h; subst this
      rw [hρ9, setR38_ne' (by decide), hρ8, setR38_ne' (by decide), hρ7, setR38_ne' (by decide), hρ6, setR_same, hz 0 (by decide)]
    · have : i = 1 := Fin.ext h; subst this
      rw [hρ9, setR38_ne' (by decide), hρ8, setR38_ne' (by decide), hρ7, setR_same, hz 1 (by decide)]
    · have : i = 2 := Fin.ext h; subst this
      rw [hρ9, setR38_ne' (by decide), hρ8, setR_same, hz 2 (by decide)]
    · have : i = 3 := Fin.ext h; subst this
      rw [hρ9, setR_same, hz 3 (by decide)]
    · rw [hρ9, setR38_ne' (by omega), hρ8, setR38_ne' (by omega), hρ7, setR38_ne' (by omega), hρ6, setR38_ne' (by omega),
          hρ4, setR38_ne' (by omega), hρ3, setR38_ne' (by omega), hρ2, setR38_ne' (by omega), hρ1, setR38_ne' (by omega)]
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6 (runs_seq s7 (runs_seq s8 s9)))))))
  simp only [List.nil_append, List.append_nil, hρ9_eq] at hseq
  have hL0 : ρ4 (liftReg (by decide : 25 ≤ 37) 0) = ρ rQ := h4_0
  have hL1 : ρ4 (liftReg (by decide : 25 ≤ 37) 1) = ρ rCr := h4_1
  have hL2 : ρ4 (liftReg (by decide : 25 ≤ 37) 2) = ρ rMb := h4_2
  have hL3 : ρ4 (liftReg (by decide : 25 ≤ 37) 3) = ρ rN := h4_3
  rw [hL0, hL1, hL2, hL3] at hseq
  refine runs_mono ?_ hseq
  rw [h1_hi rCr hCr, h2_hi rMb hMb, h3_hi rN hN]
  have hcomb : ∀ M : Nat,
      1 * (16 * ρ rQ + 10) + 1 + (1 * (16 * ρ rCr + 10) + 1 + (1 * (16 * ρ rMb + 10) + 1 +
      (1 * (16 * ρ rN + 10) + 1 + (M + 900 * m + 550 + (6 * ρ rQ + 2 + (6 * ρ rCr + 2 + (6 * ρ rMb + 2 + (6 * ρ rN + 2)))))))) ≤
      M + 1000 * m + 650 := by
    intro M; clear s1 s2 s3 s4 s5' s5 s6 s7 s8 s9 hseq; omega
  exact hcomb _

/-- Load `34 = o + (w+1)`, `35 = o + 2*(w+1)`, `36 = o + 2*(w+1) + w` from `30 = w, 31 = w+1, 33 = o`. -/
private def loadCoreBase37 : Stmt 37 :=
  .seq (addCopies 33 34 0 1)
  (.seq (addCopies 31 34 0 1)
  (.seq (addCopies 34 35 0 1)
  (.seq (addCopies 31 35 0 1)
  (.seq (addCopies 35 36 0 1)
        (addCopies 30 36 0 1)))))

private theorem loadCoreBase37_spec {m : Nat} {w : List OutSym}
    (ρ : Regs 37) (pos : Nat) (hz : ZeroLt 26 ρ)
    (h34 : ρ 34 = 0) (h35 : ρ 35 = 0) (h36 : ρ 36 = 0)
    (hm : ρ 33 + 2 * ρ 31 + ρ 30 ≤ m) :
    ∃ ρ1, ZeroLt 26 ρ1 ∧
      (∀ i : Fin 38, 26 ≤ i.val → i.val < 34 → ρ1 i = ρ i) ∧
      ρ1 34 = ρ 33 + ρ 31 ∧
      ρ1 35 = ρ 33 + 2 * ρ 31 ∧
      ρ1 36 = ρ 33 + 2 * ρ 31 + ρ 30 ∧
      ρ1 37 = ρ 37 ∧
      Runs w loadCoreBase37 ρ pos ρ1 pos (100 * m + 70) [] := by
  have s1 := addCopies_spec (w := w) 33 34 0 (by decide) (by decide) (by decide) 1 ρ pos (hz 0 (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 34 (ρ 34 + 1 * ρ 33) := ⟨_, rfl⟩; rw [← hρ1] at s1
  have s2 := addCopies_spec (w := w) 31 34 0 (by decide) (by decide) (by decide) 1 ρ1 pos
    (by rw [hρ1, setR38_ne' (by decide)]; exact hz 0 (by decide))
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 34 (ρ1 34 + 1 * ρ1 31) := ⟨_, rfl⟩; rw [← hρ2] at s2
  have h2_34 : ρ2 34 = ρ 33 + ρ 31 := by
    rw [hρ2, setR_same, hρ1, setR_same, setR38_ne' (by decide), h34]; omega
  have s3 := addCopies_spec (w := w) 34 35 0 (by decide) (by decide) (by decide) 1 ρ2 pos
    (by rw [hρ2, setR38_ne' (by decide), hρ1, setR38_ne' (by decide)]; exact hz 0 (by decide))
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 35 (ρ2 35 + 1 * ρ2 34) := ⟨_, rfl⟩; rw [← hρ3] at s3
  have s4 := addCopies_spec (w := w) 31 35 0 (by decide) (by decide) (by decide) 1 ρ3 pos
    (by rw [hρ3, setR38_ne' (by decide), hρ2, setR38_ne' (by decide), hρ1, setR38_ne' (by decide)]; exact hz 0 (by decide))
  obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 35 (ρ3 35 + 1 * ρ3 31) := ⟨_, rfl⟩; rw [← hρ4] at s4
  have h4_35 : ρ4 35 = ρ 33 + 2 * ρ 31 := by
    rw [hρ4, setR_same, hρ3, setR_same, setR38_ne' (by decide), h2_34, hρ2, setR38_ne' (by decide),
        setR38_ne' (by decide), hρ1, setR38_ne' (by decide), setR38_ne' (by decide), h35]; omega
  have s5 := addCopies_spec (w := w) 35 36 0 (by decide) (by decide) (by decide) 1 ρ4 pos
    (by rw [hρ4, setR38_ne' (by decide), hρ3, setR38_ne' (by decide), hρ2, setR38_ne' (by decide), hρ1, setR38_ne' (by decide)]; exact hz 0 (by decide))
  obtain ⟨ρ5, hρ5⟩ : ∃ x, x = setR ρ4 36 (ρ4 36 + 1 * ρ4 35) := ⟨_, rfl⟩; rw [← hρ5] at s5
  have s6 := addCopies_spec (w := w) 30 36 0 (by decide) (by decide) (by decide) 1 ρ5 pos
    (by rw [hρ5, setR38_ne' (by decide), hρ4, setR38_ne' (by decide), hρ3, setR38_ne' (by decide), hρ2, setR38_ne' (by decide), hρ1, setR38_ne' (by decide)]; exact hz 0 (by decide))
  obtain ⟨ρ6, hρ6⟩ : ∃ x, x = setR ρ5 36 (ρ5 36 + 1 * ρ5 30) := ⟨_, rfl⟩; rw [← hρ6] at s6
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 s6))))
  simp only [List.nil_append] at hseq
  have hv1 : ρ1 31 = ρ 31 := by rw [hρ1, setR38_ne' (by decide)]
  have hv3 : ρ3 31 = ρ 31 := by rw [hρ3, setR38_ne' (by decide), hρ2, setR38_ne' (by decide), hv1]
  have hv5 : ρ5 30 = ρ 30 := by rw [hρ5, setR38_ne' (by decide), hρ4, setR38_ne' (by decide), hρ3, setR38_ne' (by decide), hρ2, setR38_ne' (by decide), hρ1, setR38_ne' (by decide)]
  refine ⟨ρ6, ?_, ?_, ?_, ?_, ?_, ?_, runs_mono ?_ hseq⟩
  · intro i hi; rw [hρ6, setR38_ne' (by omega), hρ5, setR38_ne' (by omega), hρ4, setR38_ne' (by omega), hρ3, setR38_ne' (by omega), hρ2, setR38_ne' (by omega), hρ1, setR38_ne' (by omega)]; exact hz i hi
  · intro i hlo hhi; rw [hρ6, setR38_ne' (by omega), hρ5, setR38_ne' (by omega), hρ4, setR38_ne' (by omega), hρ3, setR38_ne' (by omega), hρ2, setR38_ne' (by omega), hρ1, setR38_ne' (by omega)]
  · rw [hρ6, setR38_ne' (by decide), hρ5, setR38_ne' (by decide), hρ4, setR38_ne' (by decide), hρ3, setR38_ne' (by decide), h2_34]
  · rw [hρ6, setR38_ne' (by decide), hρ5, setR38_ne' (by decide), h4_35]
  · rw [hρ6, setR_same, hv5, hρ5, setR_same, h4_35, hρ4, setR38_ne' (by decide), hρ3, setR38_ne' (by decide), hρ2, setR38_ne' (by decide), hρ1, setR38_ne' (by decide), h36]; omega
  · rw [hρ6, setR38_ne' (by decide), hρ5, setR38_ne' (by decide), hρ4, setR38_ne' (by decide), hρ3, setR38_ne' (by decide), hρ2, setR38_ne' (by decide), hρ1, setR38_ne' (by decide)]
  · rw [hv1, h2_34, hv3, h4_35, hv5]; clear s1 s2 s3 s4 s5 s6 hseq; omega

/-- Load `37 = ρ 36 + mulOutResOff (ρ 30)` from `30 = w, 31 = w+1, 36 = p`, leaving `ZeroLt 26` and `26..36` intact. -/
private def loadCoreRes37 : Stmt 37 :=
  .seq (addCopies 36 37 0 1)
  (.seq (addCopies 31 37 0 7)
  (.seq (addIncs 37 2)
  (.seq (addCopies 31 0 1 13)
  (.seq (addIncs 0 4)
  (.seq (addCopies 30 1 2 1)
  (.seq (.dec 1)
  (.seq (addMulLoop 1 0 37 2 1)
        (zeroReg 0))))))))

private theorem loadCoreRes_cost_le (m A B x y z : Nat)
    (hAB : A ≤ B) (hx : x ≤ m) (hy : y ≤ m) (hz : z ≤ m) (hs : 13 * y + 4 ≤ m) :
    1 * (16 * x + 10) + 1 + (7 * (16 * y + 10) + 1 + (2 * 2 + 1 + (13 * (16 * y + 10) + 1 +
    (2 * 4 + 1 + (1 * (16 * z + 10) + 1 + (2 + (A + 2 + (6 * (13 * y + 4) + 2)))))))) ≤
    B + 400 * m + 300 := by omega

private theorem add4_assoc (a b c d : Nat) : a + b + c + d = a + (b + c + d) := by omega

private theorem loadCoreRes37_spec {m : Nat} {w : List OutSym}
    (ρ : Regs 37) (pos : Nat) (hz : ZeroLt 26 ρ)
    (hWpos : 1 ≤ ρ 30) (hW1eq : ρ 31 = ρ 30 + 1) (h37 : ρ 37 = 0)
    (hpm : ρ 36 + mulOutSize (ρ 31) (ρ 30) ≤ m) :
    Runs w loadCoreRes37 ρ pos (setR ρ 37 (mulOutRes (ρ 31) (ρ 30) (ρ 36))) pos
      (ρ 30 * (30 * m + 30) + 400 * m + 300) [] := by
  have hms : mulOutSize (ρ 31) (ρ 30) = ρ 31 + ρ 30 * (13 * ρ 31 + 4) := by
    rw [hW1eq]; exact mulOutSize_w_closed (ρ 30)
  have hss_le : 13 * ρ 31 + 4 ≤ m := by
    have : 1 * (13 * ρ 31 + 4) ≤ ρ 30 * (13 * ρ 31 + 4) := Nat.mul_le_mul_right _ hWpos
    omega
  have hb36 : ρ 36 ≤ m := by omega
  have hb31 : ρ 31 ≤ m := by omega
  have hb30 : ρ 30 ≤ m := by omega
  have hres_eq : mulOutRes (ρ 31) (ρ 30) (ρ 36) = ρ 36 + mulOutResOff (ρ 30) := by
    rw [hW1eq]; exact mulOutRes_w_closed (ρ 30) (ρ 36) hWpos
  have s1 := addCopies_spec (w := w) 36 37 0 (by decide) (by decide) (by decide) 1 ρ pos (hz 0 (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 37 (ρ 37 + 1 * ρ 36) := ⟨_, rfl⟩; rw [← hρ1] at s1
  have s2 := addCopies_spec (w := w) 31 37 0 (by decide) (by decide) (by decide) 7 ρ1 pos
    (by rw [hρ1, setR38_ne' (by decide)]; exact hz 0 (by decide))
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 37 (ρ1 37 + 7 * ρ1 31) := ⟨_, rfl⟩; rw [← hρ2] at s2
  have s3 := addIncs_spec (w := w) (37 : Fin 38) 2 ρ2 pos
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 37 (ρ2 37 + 2) := ⟨_, rfl⟩; rw [← hρ3] at s3
  have h3_37 : ρ3 37 = ρ 36 + 7 * ρ 31 + 2 := by
    rw [hρ3, setR_same, hρ2, setR_same, hρ1, setR_same, setR38_ne' (by decide), h37, Nat.zero_add, Nat.one_mul]
  have s4 := addCopies_spec (w := w) 31 0 1 (by decide) (by decide) (by decide) 13 ρ3 pos
    (by rw [hρ3, setR38_ne' (by decide), hρ2, setR38_ne' (by decide), hρ1, setR38_ne' (by decide)]; exact hz 1 (by decide))
  obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 0 (ρ3 0 + 13 * ρ3 31) := ⟨_, rfl⟩; rw [← hρ4] at s4
  have s5 := addIncs_spec (w := w) (0 : Fin 38) 4 ρ4 pos
  obtain ⟨ρ5, hρ5⟩ : ∃ x, x = setR ρ4 0 (ρ4 0 + 4) := ⟨_, rfl⟩; rw [← hρ5] at s5
  have h5_0 : ρ5 0 = 13 * ρ 31 + 4 := by
    rw [hρ5, setR_same, hρ4, setR_same, hρ3, setR38_ne' (by decide), setR38_ne' (by decide),
        hρ2, setR38_ne' (by decide), setR38_ne' (by decide), hρ1, setR38_ne' (by decide), setR38_ne' (by decide), hz 0 (by decide), Nat.zero_add]
  have s6 := addCopies_spec (w := w) 30 1 2 (by decide) (by decide) (by decide) 1 ρ5 pos
    (by rw [hρ5, setR38_ne' (by decide), hρ4, setR38_ne' (by decide), hρ3, setR38_ne' (by decide), hρ2, setR38_ne' (by decide), hρ1, setR38_ne' (by decide)]; exact hz 2 (by decide))
  obtain ⟨ρ6, hρ6⟩ : ∃ x, x = setR ρ5 1 (ρ5 1 + 1 * ρ5 30) := ⟨_, rfl⟩; rw [← hρ6] at s6
  have s7 := runs_dec (w := w) (1 : Fin 38) ρ6 pos
  obtain ⟨ρ7, hρ7⟩ : ∃ x, x = setR ρ6 1 (ρ6 1 - 1) := ⟨_, rfl⟩; rw [← hρ7] at s7
  have h7_0 : ρ7 0 = 13 * ρ 31 + 4 := by rw [hρ7, setR38_ne' (by decide), hρ6, setR38_ne' (by decide), h5_0]
  have h7_1 : ρ7 1 = ρ 30 - 1 := by
    rw [hρ7, setR_same, hρ6, setR_same, hρ5, setR38_ne' (by decide), setR38_ne' (by decide),
        hρ4, setR38_ne' (by decide), setR38_ne' (by decide), hρ3, setR38_ne' (by decide), setR38_ne' (by decide),
        hρ2, setR38_ne' (by decide), setR38_ne' (by decide), hρ1, setR38_ne' (by decide), setR38_ne' (by decide), hz 1 (by decide), Nat.zero_add, Nat.one_mul]
  have h7_2 : ρ7 2 = 0 := by
    rw [hρ7, setR38_ne' (by decide), hρ6, setR38_ne' (by decide), hρ5, setR38_ne' (by decide), hρ4, setR38_ne' (by decide),
        hρ3, setR38_ne' (by decide), hρ2, setR38_ne' (by decide), hρ1, setR38_ne' (by decide), hz 2 (by decide)]
  have h7_37 : ρ7 37 = ρ 36 + 7 * ρ 31 + 2 := by
    rw [hρ7, setR38_ne' (by decide), hρ6, setR38_ne' (by decide), hρ5, setR38_ne' (by decide), hρ4, setR38_ne' (by decide), h3_37]
  have s8 := addMulLoop_spec (w := w) 1 0 37 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 1 (ρ 30 - 1) ρ7 pos h7_1 h7_2
  obtain ⟨ρ8, hρ8⟩ : ∃ x, x = setR (setR ρ7 1 0) 37 (ρ7 37 + 1 * (ρ 30 - 1) * ρ7 0) := ⟨_, rfl⟩; rw [← hρ8] at s8
  have s9 := zeroReg_spec (w := w) 0 (13 * ρ 31 + 4) ρ8 pos
    (by rw [hρ8, setR38_ne' (by decide), setR38_ne' (by decide), h7_0])
  obtain ⟨ρ9, hρ9⟩ : ∃ x, x = setR ρ8 0 0 := ⟨_, rfl⟩; rw [← hρ9] at s9
  have hρ9_eq : ρ9 = setR ρ 37 (mulOutRes (ρ 31) (ρ 30) (ρ 36)) := by
    clear s1 s2 s3 s4 s5 s6 s7 s8 s9
    funext i
    have hcases : i.val = 0 ∨ i.val = 1 ∨ i.val = 37 ∨ (i.val ≠ 0 ∧ i.val ≠ 1 ∧ i.val ≠ 37) := by
      clear hρ1 hρ2 hρ3 hρ4 hρ5 hρ6 hρ7 hρ8 hρ9 h3_37 h5_0 h7_0 h7_1 h7_2 h7_37 hres_eq hms hss_le; omega
    rcases hcases with h | h | h | ⟨h0, h1, h37'⟩
    · have : i = 0 := Fin.ext h; subst this; rw [hρ9, setR_same, setR38_ne' (by decide), hz 0 (by decide)]
    · have : i = 1 := Fin.ext h; subst this; rw [hρ9, setR38_ne' (by decide), hρ8, setR38_ne' (by decide), setR_same, setR38_ne' (by decide), hz 1 (by decide)]
    · have : i = 37 := Fin.ext h; subst this
      rw [hρ9, setR38_ne' (by decide), hρ8, setR_same, setR_same, h7_37, h7_0, hres_eq, Nat.one_mul]
      unfold mulOutResOff; rw [hW1eq]
      exact add4_assoc _ _ _ _
    · rw [hρ9, setR38_ne' h0, hρ8, setR38_ne' h37', setR38_ne' h1,
          hρ7, setR38_ne' h1, hρ6, setR38_ne' h1, hρ5, setR38_ne' h0,
          hρ4, setR38_ne' h0, hρ3, setR38_ne' h37', hρ2, setR38_ne' h37',
          hρ1, setR38_ne' h37', setR38_ne' h37']
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6 (runs_seq s7 (runs_seq s8 s9)))))))
  simp only [List.nil_append, hρ9_eq] at hseq
  refine runs_mono ?_ hseq
  have hv1 : ρ1 31 = ρ 31 := by rw [hρ1, setR38_ne' (by decide)]
  have hv3 : ρ3 31 = ρ 31 := by rw [hρ3, setR38_ne' (by decide), hρ2, setR38_ne' (by decide), hv1]
  have hv5 : ρ5 30 = ρ 30 := by rw [hρ5, setR38_ne' (by decide), hρ4, setR38_ne' (by decide), hρ3, setR38_ne' (by decide), hρ2, setR38_ne' (by decide), hρ1, setR38_ne' (by decide)]
  rw [hv1, hv3, hv5, h7_0]
  have hmul : (ρ 30 - 1) * (1 * (16 * (13 * ρ 31 + 4) + 10) + 10) ≤ ρ 30 * (30 * m + 30) :=
    Nat.mul_le_mul (Nat.sub_le _ _) (by clear s1 s2 s3 s4 s5 s6 s7 s8 s9 hseq hρ1 hρ2 hρ3 hρ4 hρ5 hρ6 hρ7 hρ8 hρ9; omega)
  exact loadCoreRes_cost_le m ((ρ 30 - 1) * (1 * (16 * (13 * ρ 31 + 4) + 10) + 10)) (ρ 30 * (30 * m + 30)) (ρ 36) (ρ 31) (ρ 30) hmul hb36 hb31 hb30 hss_le

/-- State-preserving `midG xb Nr o w (w + 1)` emitter in `Stmt 37`.
    Inputs: `27 = Nr, 30 = w, 31 = w+1, 32 = xb, 33 = o, 34 = o+(w+1), 35 = o+2*(w+1),
    36 = o+2*(w+1)+w, 37 = mulOutRes (w+1) w (o+2*(w+1)+w)`, `ZeroLt 26 ρ`. -/
private def emitMid37 : Stmt 37 :=
  .seq (emitMulOutW37 33 32 27 30 31 36)
  (.seq (emitCopy37 37 35 30)
  (.seq (emitMulOutWRev37 33 32 27 30 31 36)
  (.seq (emitMulOutW37 34 35 27 30 31 36)
  (.seq (emitCopy37 37 32 30)
  (.seq (emitMulOutWRev37 34 35 27 30 31 36)
  (.seq (emitCopy37 35 32 30)
        (emitCopy37 32 35 30)))))))

private theorem emitMid37_cost_le (W W1 m : Nat) :
    W * (W1 * (9312 * m + 1556) + 7100 * m + 4000) + 300 * m + 200 +
    (W * (192 * m + 27) + 180 * m + 120 +
    (W * (W1 * (9312 * m + 1610) + 7500 * m + 4300) + 600 * m + 450 +
    (W * (W1 * (9312 * m + 1556) + 7100 * m + 4000) + 300 * m + 200 +
    (W * (192 * m + 27) + 180 * m + 120 +
    (W * (W1 * (9312 * m + 1610) + 7500 * m + 4300) + 600 * m + 450 +
    (W * (192 * m + 27) + 180 * m + 120 +
    (W * (192 * m + 27) + 180 * m + 120))))))) ≤
    W * (W1 * (37248 * m + 6332) + 30000 * m + 16800) + 2600 * m + 1800 := by
  have h1 :
      W * (W1 * (9312 * m + 1556) + 7100 * m + 4000) + W * (192 * m + 27) +
      W * (W1 * (9312 * m + 1610) + 7500 * m + 4300) +
      W * (W1 * (9312 * m + 1556) + 7100 * m + 4000) + W * (192 * m + 27) +
      W * (W1 * (9312 * m + 1610) + 7500 * m + 4300) +
      W * (192 * m + 27) + W * (192 * m + 27) ≤
      W * (W1 * (37248 * m + 6332) + 30000 * m + 16800) := by
    rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add]
    apply Nat.mul_le_mul_left W
    have hm1 : W1 * (9312 * m + 1556) + W1 * (9312 * m + 1610) +
        W1 * (9312 * m + 1556) + W1 * (9312 * m + 1610) = W1 * (37248 * m + 6332) := by
      rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add]
      exact congrArg (W1 * ·) (by omega)
    have hcomb : ∀ a b c d R : Nat, a + b + c + d = R →
        a + 7100 * m + 4000 + (192 * m + 27) + (b + 7500 * m + 4300) +
        (c + 7100 * m + 4000) + (192 * m + 27) + (d + 7500 * m + 4300) +
        (192 * m + 27) + (192 * m + 27) ≤ R + 30000 * m + 16800 := by intros; omega
    exact hcomb _ _ _ _ _ hm1
  have hcomb2 : ∀ a1 a2 a3 a4 a5 a6 a7 a8 R : Nat,
      a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 ≤ R →
      a1 + 300 * m + 200 + (a2 + 180 * m + 120 + (a3 + 600 * m + 450 + (a4 + 300 * m + 200 +
      (a5 + 180 * m + 120 + (a6 + 600 * m + 450 + (a7 + 180 * m + 120 + (a8 + 180 * m + 120))))))) ≤
      R + 2600 * m + 1800 := by intros; omega
  exact hcomb2 _ _ _ _ _ _ _ _ _ h1

private theorem emitMid37_spec {m : Nat} {w : List OutSym}
    (ρ : Regs 37) (pos : Nat) (hz : ZeroLt 26 ρ)
    (hWpos : 1 ≤ ρ 30) (hW1eq : ρ 31 = ρ 30 + 1)
    (h34 : ρ 34 = ρ 33 + ρ 31) (h35 : ρ 35 = ρ 33 + 2 * ρ 31)
    (h36 : ρ 36 = ρ 33 + 2 * ρ 31 + ρ 30)
    (h37 : ρ 37 = mulOutRes (ρ 31) (ρ 30) (ρ 33 + 2 * ρ 31 + ρ 30))
    (hNrm : ρ 27 + ρ 31 ≤ m) (hXbm : ρ 32 + ρ 30 ≤ m)
    (hOm : ρ 33 + coreWork (ρ 30) (ρ 31) ≤ m)
    (hXbO : Out (ρ 32) (ρ 30) (ρ 33) (coreWork (ρ 30) (ρ 31)))
    (hNrO : Out (ρ 27) (ρ 31) (ρ 33) (coreWork (ρ 30) (ρ 31))) :
    Runs w emitMid37 ρ pos ρ pos
      (ρ 30 * (ρ 31 * (37248 * m + 6332) + 30000 * m + 16800) + 2600 * m + 1800)
      (encodeQuantumGates (compile m (midG (ρ 32) (ρ 27) (ρ 33) (ρ 30) (ρ 31)))) := by
  have hcw : coreWork (ρ 30) (ρ 31) = 2 * ρ 31 + ρ 30 + mulOutSize (ρ 31) (ρ 30) := rfl
  have hrl := mulOutRes_loc (ρ 31) (ρ 30) (ρ 33 + 2 * ρ 31 + ρ 30)
  have h33m : ρ 33 + ρ 31 ≤ m := by omega
  have h34m : ρ 34 + ρ 31 ≤ m := by rw [h34]; omega
  have h35m : ρ 35 + ρ 30 ≤ m := by rw [h35]; omega
  have h36m : ρ 36 + mulOutSize (ρ 31) (ρ 30) ≤ m := by rw [h36]; omega
  have h37m : ρ 37 + ρ 30 ≤ m := by rw [h37]; omega
  have h33P : Out (ρ 33) (ρ 31) (ρ 36) (mulOutSize (ρ 31) (ρ 30)) := by rw [h36]; unfold Out; left; omega
  have h34P : Out (ρ 34) (ρ 31) (ρ 36) (mulOutSize (ρ 31) (ρ 30)) := by rw [h34, h36]; unfold Out; left; omega
  have h35P : Out (ρ 35) (ρ 30) (ρ 36) (mulOutSize (ρ 31) (ρ 30)) := by rw [h35, h36]; unfold Out; left; omega
  have hXbP : Out (ρ 32) (ρ 30) (ρ 36) (mulOutSize (ρ 31) (ρ 30)) := by rw [h36]; unfold Out at hXbO ⊢; omega
  have hNrP : Out (ρ 27) (ρ 31) (ρ 36) (mulOutSize (ρ 31) (ρ 30)) := by rw [h36]; unfold Out at hNrO ⊢; omega
  have h37_35 : ρ 37 ≠ ρ 35 := by rw [h37, h35]; omega
  have h37_32 : ρ 37 ≠ ρ 32 := by rw [h37]; unfold Out at hXbO; omega
  have h35_32 : ρ 35 ≠ ρ 32 := by rw [h35]; unfold Out at hXbO; omega
  have s1 := emitMulOutW37_spec (m := m) (w := w) 33 32 27 30 31 36
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ pos hz hWpos hW1eq h33m hXbm hNrm h36m h33P hXbP hNrP
  have s2 := emitCopy37_spec (m := m) (w := w) 37 35 30
    (by decide) (by decide) (by decide) ρ pos hz h37m h35m h37_35
  have s3 := emitMulOutWRev37_spec (m := m) (w := w) 33 32 27 30 31 36
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ pos hz hWpos hW1eq h33m hXbm hNrm h36m h33P hXbP hNrP
  have s4 := emitMulOutW37_spec (m := m) (w := w) 34 35 27 30 31 36
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ pos hz hWpos hW1eq h34m h35m hNrm h36m h34P h35P hNrP
  have s5 := emitCopy37_spec (m := m) (w := w) 37 32 30
    (by decide) (by decide) (by decide) ρ pos hz h37m hXbm h37_32
  have s6 := emitMulOutWRev37_spec (m := m) (w := w) 34 35 27 30 31 36
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ pos hz hWpos hW1eq h34m h35m hNrm h36m h34P h35P hNrP
  have s7 := emitCopy37_spec (m := m) (w := w) 35 32 30
    (by decide) (by decide) (by decide) ρ pos hz h35m hXbm h35_32
  have s8 := emitCopy37_spec (m := m) (w := w) 32 35 30
    (by decide) (by decide) (by decide) ρ pos hz hXbm h35m h35_32.symm
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6 (runs_seq s7 s8))))))
  simp only [← encodeQuantumGates_compile_append, h34, h35, h36, h37] at hseq
  have hout :
      mulOutG (ρ 33) (ρ 32) (ρ 30) (ρ 27) (ρ 31) (ρ 33 + 2 * ρ 31 + ρ 30) ++
      (copyG (mulOutRes (ρ 31) (ρ 30) (ρ 33 + 2 * ρ 31 + ρ 30)) (ρ 33 + 2 * ρ 31) (ρ 30) ++
      ((mulOutG (ρ 33) (ρ 32) (ρ 30) (ρ 27) (ρ 31) (ρ 33 + 2 * ρ 31 + ρ 30)).reverse ++
      (mulOutG (ρ 33 + ρ 31) (ρ 33 + 2 * ρ 31) (ρ 30) (ρ 27) (ρ 31) (ρ 33 + 2 * ρ 31 + ρ 30) ++
      (copyG (mulOutRes (ρ 31) (ρ 30) (ρ 33 + 2 * ρ 31 + ρ 30)) (ρ 32) (ρ 30) ++
      ((mulOutG (ρ 33 + ρ 31) (ρ 33 + 2 * ρ 31) (ρ 30) (ρ 27) (ρ 31) (ρ 33 + 2 * ρ 31 + ρ 30)).reverse ++
      (copyG (ρ 33 + 2 * ρ 31) (ρ 32) (ρ 30) ++ copyG (ρ 32) (ρ 33 + 2 * ρ 31) (ρ 30))))))) =
      midG (ρ 32) (ρ 27) (ρ 33) (ρ 30) (ρ 31) := by
    unfold midG; simp only [List.append_assoc]
  rw [hout] at hseq
  exact runs_mono (emitMid37_cost_le (ρ 30) (ρ 31) m) hseq

/-- Full state-preserving `coreG q Nr Cr Ir xb o w (w + 1)` emitter in `Stmt 37`.
    Inputs: `26 = q, 27 = Nr, 28 = Cr, 29 = Ir, 30 = w, 31 = w+1, 32 = xb, 33 = o`,
    with `ZeroLt 26 ρ` and `34..37 = 0`. -/
def emitCore37 : Stmt 37 :=
  .seq loadCoreBase37
  (.seq loadCoreRes37
  (.seq (emitSetMG37 26 28 33 31)
  (.seq (emitSetMG37 26 29 34 31)
  (.seq emitMid37
  (.seq (emitSetMGRev37 26 29 34 31)
  (.seq (emitSetMGRev37 26 28 33 31)
  (.seq (zeroReg 34)
  (.seq (zeroReg 35)
  (.seq (zeroReg 36)
        (zeroReg 37))))))))))

private theorem emitCore37_cost_le (W W1 m c34 c35 c36 c37 : Nat)
    (h34 : c34 ≤ m) (h35 : c35 ≤ m) (h36 : c36 ≤ m) (h37 : c37 ≤ m) :
    100 * m + 70 + (W * (30 * m + 30) + 400 * m + 300 +
    (W1 * (288 * m + 36) + 1000 * m + 600 +
    (W1 * (288 * m + 36) + 1000 * m + 600 +
    (W * (W1 * (37248 * m + 6332) + 30000 * m + 16800) + 2600 * m + 1800 +
    (W1 * (288 * m + 60) + 1000 * m + 650 +
    (W1 * (288 * m + 60) + 1000 * m + 650 +
    (6 * c34 + 2 + (6 * c35 + 2 + (6 * c36 + 2 + (6 * c37 + 2)))))))))) ≤
    W * (W1 * (37248 * m + 6332) + 30100 * m + 16900) + W1 * (1200 * m + 200) + 7200 * m + 4800 := by
  have hW : W * (30 * m + 30) + W * (W1 * (37248 * m + 6332) + 30000 * m + 16800) ≤
      W * (W1 * (37248 * m + 6332) + 30100 * m + 16900) := by
    rw [← Nat.mul_add]
    apply Nat.mul_le_mul_left W
    have hcomb : ∀ x : Nat, 30 * m + 30 + (x + 30000 * m + 16800) ≤ x + 30100 * m + 16900 := by intros; omega
    exact hcomb _
  have hW1 : W1 * (288 * m + 36) + W1 * (288 * m + 36) + W1 * (288 * m + 60) + W1 * (288 * m + 60) ≤
      W1 * (1200 * m + 200) := by
    rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add]
    exact Nat.mul_le_mul_left W1 (by omega)
  have hcomb : ∀ a b c1 c2 c3 c4 RW RW1 : Nat, a + b ≤ RW → c1 + c2 + c3 + c4 ≤ RW1 →
      100 * m + 70 + (a + 400 * m + 300 + (c1 + 1000 * m + 600 + (c2 + 1000 * m + 600 +
      (b + 2600 * m + 1800 + (c3 + 1000 * m + 650 + (c4 + 1000 * m + 650 +
      (6 * c34 + 2 + (6 * c35 + 2 + (6 * c36 + 2 + (6 * c37 + 2)))))))))) ≤
      RW + RW1 + 7200 * m + 4800 := by intros; omega
  exact hcomb _ _ _ _ _ _ _ _ hW hW1

theorem emitCore37_spec {m : Nat} {w : List OutSym}
    (ρ : Regs 37) (pos : Nat) (hz : ZeroLt 26 ρ)
    (hWpos : 1 ≤ ρ 30) (hW1eq : ρ 31 = ρ 30 + 1)
    (h34 : ρ 34 = 0) (h35 : ρ 35 = 0) (h36 : ρ 36 = 0) (h37 : ρ 37 = 0)
    (hQm : ρ 26 < m) (hNrm : ρ 27 + ρ 31 ≤ m) (hCrm : ρ 28 + ρ 31 ≤ m) (hIrm : ρ 29 + ρ 31 ≤ m)
    (hXbm : ρ 32 + ρ 30 ≤ m) (hOm : ρ 33 + coreWork (ρ 30) (ρ 31) ≤ m)
    (hLay : CoreLayout (ρ 26) (ρ 27) (ρ 28) (ρ 29) (ρ 32) (ρ 33) (ρ 30) (ρ 31)) :
    Runs w emitCore37 ρ pos ρ pos
      (ρ 30 * (ρ 31 * (37248 * m + 6332) + 30100 * m + 16900) + ρ 31 * (1200 * m + 200) + 7200 * m + 4800)
      (encodeQuantumGates (compile m (coreG (ρ 26) (ρ 27) (ρ 28) (ρ 29) (ρ 32) (ρ 33) (ρ 30) (ρ 31)))) := by
  have hcw : coreWork (ρ 30) (ρ 31) = 2 * ρ 31 + ρ 30 + mulOutSize (ρ 31) (ρ 30) := rfl
  rcases hLay with ⟨hXbO, hNrO, hCrO, hIrO, hQO, _, _, _, _⟩
  have hrl := mulOutRes_loc (ρ 31) (ρ 30) (ρ 33 + 2 * ρ 31 + ρ 30)
  have hbBase : ρ 33 + 2 * ρ 31 + ρ 30 ≤ m := by omega
  have hb33m : ρ 33 + ρ 31 ≤ m := by omega
  have hb34m : ρ 33 + ρ 31 + ρ 31 ≤ m := by omega
  have hb34 : ρ 33 + ρ 31 ≤ m := by omega
  have hb35 : ρ 33 + 2 * ρ 31 ≤ m := by omega
  have hb36 : ρ 33 + 2 * ρ 31 + ρ 30 ≤ m := by omega
  have hb37 : mulOutRes (ρ 31) (ρ 30) (ρ 33 + 2 * ρ 31 + ρ 30) ≤ m := by omega
  have hW1pos : 1 ≤ ρ 31 := by omega
  have hq33 : ρ 26 < ρ 33 ∨ ρ 33 + ρ 31 ≤ ρ 26 := by omega
  have hq34 : ρ 26 < ρ 33 + ρ 31 ∨ ρ 33 + ρ 31 + ρ 31 ≤ ρ 26 := by omega
  have hCr33 : ρ 28 ≠ ρ 33 := by unfold Out at hCrO; omega
  have hIr34 : ρ 29 ≠ ρ 33 + ρ 31 := by unfold Out at hIrO; omega
  obtain ⟨ρ1, h1_z, h1_hi, h1_34, h1_35, h1_36, h1_37, s1⟩ :=
    loadCoreBase37_spec (m := m) (w := w) ρ pos hz h34 h35 h36 hbBase
  have s2 := loadCoreRes37_spec (m := m) (w := w) ρ1 pos h1_z
    (by rw [h1_hi 30 (by decide) (by decide)]; exact hWpos)
    (by rw [h1_hi 31 (by decide) (by decide), h1_hi 30 (by decide) (by decide)]; exact hW1eq)
    (by rw [h1_37, h37])
    (by rw [h1_36, h1_hi 31 (by decide) (by decide), h1_hi 30 (by decide) (by decide)]; omega)
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 37 (mulOutRes (ρ1 31) (ρ1 30) (ρ1 36)) := ⟨_, rfl⟩; rw [← hρ2] at s2
  have h2_z : ZeroLt 26 ρ2 := fun i hi => by rw [hρ2, setR38_ne' (by omega)]; exact h1_z i hi
  have h2_hi : ∀ i : Fin 38, 26 ≤ i.val → i.val < 34 → ρ2 i = ρ i := fun i hlo hhi => by
    rw [hρ2, setR38_ne' (by omega)]; exact h1_hi i hlo hhi
  have h2_34 : ρ2 34 = ρ 33 + ρ 31 := by rw [hρ2, setR38_ne' (by decide), h1_34]
  have h2_35 : ρ2 35 = ρ 33 + 2 * ρ 31 := by rw [hρ2, setR38_ne' (by decide), h1_35]
  have h2_36 : ρ2 36 = ρ 33 + 2 * ρ 31 + ρ 30 := by rw [hρ2, setR38_ne' (by decide), h1_36]
  have h2_37 : ρ2 37 = mulOutRes (ρ 31) (ρ 30) (ρ 33 + 2 * ρ 31 + ρ 30) := by
    rw [hρ2, setR_same, h1_hi 31 (by decide) (by decide), h1_hi 30 (by decide) (by decide), h1_36]
  have s3 := emitSetMG37_spec (m := m) (w := w) 26 28 33 31 (by decide) (by decide) (by decide) (by decide)
    ρ2 pos h2_z
    (by rw [h2_hi 26 (by decide) (by decide)]; exact hQm)
    (by rw [h2_hi 28 (by decide) (by decide), h2_hi 31 (by decide) (by decide)]; exact hCrm)
    (by rw [h2_hi 33 (by decide) (by decide), h2_hi 31 (by decide) (by decide)]; exact hb33m)
    (by rw [h2_hi 31 (by decide) (by decide)]; exact hW1pos)
    (by rw [h2_hi 26 (by decide) (by decide), h2_hi 33 (by decide) (by decide), h2_hi 31 (by decide) (by decide)]; exact hq33)
    (by rw [h2_hi 28 (by decide) (by decide), h2_hi 33 (by decide) (by decide)]; exact hCr33)
  have s4 := emitSetMG37_spec (m := m) (w := w) 26 29 34 31 (by decide) (by decide) (by decide) (by decide)
    ρ2 pos h2_z
    (by rw [h2_hi 26 (by decide) (by decide)]; exact hQm)
    (by rw [h2_hi 29 (by decide) (by decide), h2_hi 31 (by decide) (by decide)]; exact hIrm)
    (by rw [h2_34, h2_hi 31 (by decide) (by decide)]; exact hb34m)
    (by rw [h2_hi 31 (by decide) (by decide)]; exact hW1pos)
    (by rw [h2_hi 26 (by decide) (by decide), h2_34, h2_hi 31 (by decide) (by decide)]; exact hq34)
    (by rw [h2_hi 29 (by decide) (by decide), h2_34]; exact hIr34)
  have s5 := emitMid37_spec (m := m) (w := w) ρ2 pos h2_z
    (by rw [h2_hi 30 (by decide) (by decide)]; exact hWpos)
    (by rw [h2_hi 31 (by decide) (by decide), h2_hi 30 (by decide) (by decide)]; exact hW1eq)
    (by rw [h2_34, h2_hi 33 (by decide) (by decide), h2_hi 31 (by decide) (by decide)])
    (by rw [h2_35, h2_hi 33 (by decide) (by decide), h2_hi 31 (by decide) (by decide)])
    (by rw [h2_36, h2_hi 33 (by decide) (by decide), h2_hi 31 (by decide) (by decide), h2_hi 30 (by decide) (by decide)])
    (by rw [h2_37, h2_hi 33 (by decide) (by decide), h2_hi 31 (by decide) (by decide), h2_hi 30 (by decide) (by decide)])
    (by rw [h2_hi 27 (by decide) (by decide), h2_hi 31 (by decide) (by decide)]; exact hNrm)
    (by rw [h2_hi 32 (by decide) (by decide), h2_hi 30 (by decide) (by decide)]; exact hXbm)
    (by rw [h2_hi 33 (by decide) (by decide), h2_hi 30 (by decide) (by decide), h2_hi 31 (by decide) (by decide)]; exact hOm)
    (by rw [h2_hi 32 (by decide) (by decide), h2_hi 30 (by decide) (by decide), h2_hi 33 (by decide) (by decide), h2_hi 31 (by decide) (by decide)]; exact hXbO)
    (by rw [h2_hi 27 (by decide) (by decide), h2_hi 31 (by decide) (by decide), h2_hi 33 (by decide) (by decide), h2_hi 30 (by decide) (by decide)]; exact hNrO)
  have s6 := emitSetMGRev37_spec (m := m) (w := w) 26 29 34 31 (by decide) (by decide) (by decide) (by decide)
    ρ2 pos h2_z
    (by rw [h2_hi 26 (by decide) (by decide)]; exact hQm)
    (by rw [h2_hi 29 (by decide) (by decide), h2_hi 31 (by decide) (by decide)]; exact hIrm)
    (by rw [h2_34, h2_hi 31 (by decide) (by decide)]; exact hb34m)
    (by rw [h2_hi 31 (by decide) (by decide)]; exact hW1pos)
    (by rw [h2_hi 26 (by decide) (by decide), h2_34, h2_hi 31 (by decide) (by decide)]; exact hq34)
    (by rw [h2_hi 29 (by decide) (by decide), h2_34]; exact hIr34)
  have s7 := emitSetMGRev37_spec (m := m) (w := w) 26 28 33 31 (by decide) (by decide) (by decide) (by decide)
    ρ2 pos h2_z
    (by rw [h2_hi 26 (by decide) (by decide)]; exact hQm)
    (by rw [h2_hi 28 (by decide) (by decide), h2_hi 31 (by decide) (by decide)]; exact hCrm)
    (by rw [h2_hi 33 (by decide) (by decide), h2_hi 31 (by decide) (by decide)]; exact hb33m)
    (by rw [h2_hi 31 (by decide) (by decide)]; exact hW1pos)
    (by rw [h2_hi 26 (by decide) (by decide), h2_hi 33 (by decide) (by decide), h2_hi 31 (by decide) (by decide)]; exact hq33)
    (by rw [h2_hi 28 (by decide) (by decide), h2_hi 33 (by decide) (by decide)]; exact hCr33)
  have s8 := zeroReg_spec (w := w) 34 (ρ 33 + ρ 31) ρ2 pos h2_34
  obtain ⟨ρ8, hρ8⟩ : ∃ x, x = setR ρ2 34 0 := ⟨_, rfl⟩; rw [← hρ8] at s8
  have s9 := zeroReg_spec (w := w) 35 (ρ 33 + 2 * ρ 31) ρ8 pos (by rw [hρ8, setR38_ne' (by decide), h2_35])
  obtain ⟨ρ9, hρ9⟩ : ∃ x, x = setR ρ8 35 0 := ⟨_, rfl⟩; rw [← hρ9] at s9
  have s10 := zeroReg_spec (w := w) 36 (ρ 33 + 2 * ρ 31 + ρ 30) ρ9 pos
    (by rw [hρ9, setR38_ne' (by decide), hρ8, setR38_ne' (by decide), h2_36])
  obtain ⟨ρ10, hρ10⟩ : ∃ x, x = setR ρ9 36 0 := ⟨_, rfl⟩; rw [← hρ10] at s10
  have s11 := zeroReg_spec (w := w) 37 (mulOutRes (ρ 31) (ρ 30) (ρ 33 + 2 * ρ 31 + ρ 30)) ρ10 pos
    (by rw [hρ10, setR38_ne' (by decide), hρ9, setR38_ne' (by decide), hρ8, setR38_ne' (by decide), h2_37])
  obtain ⟨ρ11, hρ11⟩ : ∃ x, x = setR ρ10 37 0 := ⟨_, rfl⟩; rw [← hρ11] at s11
  have hρ11_eq : ρ11 = ρ := by
    funext i
    have hcases : i.val < 26 ∨ (26 ≤ i.val ∧ i.val < 34) ∨ i.val = 34 ∨ i.val = 35 ∨ i.val = 36 ∨ i.val = 37 := by omega
    rcases hcases with h | ⟨hlo, hhi⟩ | h | h | h | h
    · rw [hρ11, setR38_ne' (by omega), hρ10, setR38_ne' (by omega), hρ9, setR38_ne' (by omega), hρ8, setR38_ne' (by omega), h2_z i h, hz i h]
    · rw [hρ11, setR38_ne' (by omega), hρ10, setR38_ne' (by omega), hρ9, setR38_ne' (by omega), hρ8, setR38_ne' (by omega), h2_hi i hlo hhi]
    · have : i = 34 := Fin.ext h; subst this
      rw [hρ11, setR38_ne' (by decide), hρ10, setR38_ne' (by decide), hρ9, setR38_ne' (by decide), hρ8, setR_same, h34]
    · have : i = 35 := Fin.ext h; subst this
      rw [hρ11, setR38_ne' (by decide), hρ10, setR38_ne' (by decide), hρ9, setR_same, h35]
    · have : i = 36 := Fin.ext h; subst this
      rw [hρ11, setR38_ne' (by decide), hρ10, setR_same, h36]
    · have : i = 37 := Fin.ext h; subst this
      rw [hρ11, setR_same, h37]
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6
    (runs_seq s7 (runs_seq s8 (runs_seq s9 (runs_seq s10 s11)))))))))
  simp only [List.nil_append, List.append_nil, hρ11_eq, ← encodeQuantumGates_compile_append] at hseq
  rw [h2_hi 26 (by decide) (by decide), h2_hi 27 (by decide) (by decide), h2_hi 28 (by decide) (by decide),
      h2_hi 29 (by decide) (by decide), h2_hi 30 (by decide) (by decide), h2_hi 31 (by decide) (by decide),
      h2_hi 32 (by decide) (by decide), h2_hi 33 (by decide) (by decide), h2_34] at hseq
  have hout :
      setMG (ρ 26) (ρ 28) (ρ 33) (ρ 31) ++
      (setMG (ρ 26) (ρ 29) (ρ 33 + ρ 31) (ρ 31) ++
      (midG (ρ 32) (ρ 27) (ρ 33) (ρ 30) (ρ 31) ++
      ((setMG (ρ 26) (ρ 29) (ρ 33 + ρ 31) (ρ 31)).reverse ++
       (setMG (ρ 26) (ρ 28) (ρ 33) (ρ 31)).reverse))) =
      coreG (ρ 26) (ρ 27) (ρ 28) (ρ 29) (ρ 32) (ρ 33) (ρ 30) (ρ 31) := by
    unfold coreG setMsG; simp only [List.reverse_append, List.append_assoc]
  rw [hout] at hseq
  refine runs_mono ?_ hseq
  rw [h1_hi 30 (by decide) (by decide)]
  exact emitCore37_cost_le (ρ 30) (ρ 31) m _ _ _ _ hb34 hb35 hb36 hb37


/-! ## Part 5: `shiftAG` distribution and `setupICRegNA` / `mulLICRegNA` / `ctrlUICRegNA` emitters -/

private theorem shiftAG_copyG (off S D n : Nat) :
    (copyG S D n).map (shiftAG off) = copyG (off + S) (off + D) n := by
  induction n generalizing S D with
  | zero => rfl
  | succ k ih =>
    simp only [copyG, List.map_cons, shiftAG]
    rw [ih (S + 1) (D + 1), Nat.add_assoc, Nat.add_assoc]

private theorem shiftAG_ccopyG (off q S D n : Nat) :
    (ccopyG q S D n).map (shiftAG off) = ccopyG (off + q) (off + S) (off + D) n := by
  induction n generalizing S D with
  | zero => rfl
  | succ k ih =>
    simp only [ccopyG, List.map_cons, shiftAG]
    rw [ih (S + 1) (D + 1), Nat.add_assoc, Nat.add_assoc]

private theorem shiftAG_selG (off z u t r n : Nat) :
    (selG z u t r n).map (shiftAG off) = selG (off + z) (off + u) (off + t) (off + r) n := by
  unfold selG
  simp only [List.map_append, List.map_cons, List.map_nil, shiftAG, shiftAG_ccopyG]

private theorem shiftAG_setMG (off q Cr Mb n : Nat) :
    (setMG q Cr Mb n).map (shiftAG off) = setMG (off + q) (off + Cr) (off + Mb) n := by
  unfold setMG
  simp only [List.map_append, List.map_cons, List.map_nil, shiftAG, shiftAG_ccopyG]

private theorem shiftAG_addG (off a b c s n : Nat) :
    (addG a b c s n).map (shiftAG off) = addG (off + a) (off + b) (off + c) (off + s) n := by
  induction n generalizing a b c s with
  | zero => rfl
  | succ k ih =>
    unfold addG
    simp only [List.map_append, List.map_cons, List.map_nil, shiftAG]
    rw [ih (a + 1) (b + 1) (c + 1) (s + 1), Nat.add_assoc, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc]

private theorem shiftAG_notG (off a n : Nat) :
    (notG a n).map (shiftAG off) = notG (off + a) n := by
  induction n generalizing a with
  | zero => rfl
  | succ k ih =>
    simp only [notG, List.map_cons, shiftAG]
    rw [ih (a + 1), Nat.add_assoc]

private theorem shiftAG_geqG (off a b n p : Nat) :
    (geqG a b n p).map (shiftAG off) = geqG (off + a) (off + b) n (off + p) := by
  unfold geqG
  simp only [List.map_append, List.map_cons, List.map_nil, shiftAG,
    shiftAG_copyG, shiftAG_notG, shiftAG_addG, Nat.add_assoc]

private theorem shiftAG_modaddG (off P Q Nr n p : Nat) :
    (modaddG P Q Nr n p).map (shiftAG off) = modaddG (off + P) (off + Q) (off + Nr) n (off + p) := by
  unfold modaddG
  simp only [List.map_append, List.map_cons, List.map_nil, shiftAG,
    shiftAG_copyG, shiftAG_notG, shiftAG_addG, shiftAG_selG, Nat.add_assoc]

private theorem shiftAG_mulRes (off n : Nat) :
    ∀ m Ab p, off + mulRes n Ab m p = mulRes n (off + Ab) m (off + p)
  | 0, _, _ => rfl
  | m + 1, _, p => by
    unfold mulRes
    rw [shiftAG_mulRes off n m _ _]
    simp only [Nat.add_assoc]

private theorem shiftAG_mulOutRes (off n m p : Nat) :
    off + mulOutRes n m p = mulOutRes n m (off + p) := by
  unfold mulOutRes
  rw [shiftAG_mulRes off n m p (p + n), Nat.add_assoc]

private theorem shiftAG_mulLoopG (off Nr n : Nat) :
    ∀ m Db Ab xb p, (mulLoopG Nr n Db Ab xb m p).map (shiftAG off) =
      mulLoopG (off + Nr) n (off + Db) (off + Ab) (off + xb) m (off + p)
  | 0, _, _, _, _ => rfl
  | m + 1, Db, Ab, xb, p => by
    unfold mulLoopG
    simp only [List.map_append, shiftAG_ccopyG, shiftAG_modaddG]
    rw [shiftAG_mulLoopG off Nr n m _ _ _ _]
    simp only [Nat.add_assoc]

private theorem shiftAG_mulOutG (off Mb Xb w Nr n p : Nat) :
    (mulOutG Mb Xb w Nr n p).map (shiftAG off) =
      mulOutG (off + Mb) (off + Xb) w (off + Nr) n (off + p) := by
  unfold mulOutG
  simp only [shiftAG_mulLoopG, Nat.add_assoc]

private theorem shiftAG_sqG (off Nr w : Nat) :
    ∀ k Cb p, (sqG Nr w Cb k p).map (shiftAG off) = sqG (off + Nr) w (off + Cb) k (off + p)
  | 0, _, _ => rfl
  | k + 1, Cb, p => by
    unfold sqG
    simp only [List.map_append, shiftAG_mulOutG]
    rw [shiftAG_sqG off Nr w k _ _, shiftAG_mulOutRes, ← Nat.add_assoc]

private theorem shiftAG_sqRes (off w : Nat) :
    ∀ k Cb p, off + sqRes w Cb k p = sqRes w (off + Cb) k (off + p)
  | 0, _, _ => rfl
  | k + 1, _, p => by
    unfold sqRes
    rw [shiftAG_sqRes off w k _ _, shiftAG_mulOutRes, Nat.add_assoc]

private theorem shiftAG_powA (off Ab Nr w j p : Nat) :
    (powA Ab Nr w j p).map (shiftAG off) = powA (off + Ab) (off + Nr) w j (off + p) := by
  unfold powA
  simp only [List.map_append, List.map_cons, List.map_nil, shiftAG, shiftAG_mulOutG, shiftAG_sqG,
    shiftAG_mulOutRes, ← Nat.add_assoc]

private theorem shiftAG_powCleanG (off Ab Nr Tb w j p : Nat) :
    (powCleanG Ab Nr Tb w j p).map (shiftAG off) =
      powCleanG (off + Ab) (off + Nr) (off + Tb) w j (off + p) := by
  unfold powCleanG
  have hres : off + powRes w j p = powRes w j (off + p) := by
    unfold powRes
    rw [shiftAG_sqRes, shiftAG_mulOutRes]
    simp only [← Nat.add_assoc]
  simp only [List.map_append, List.map_reverse, shiftAG_powA, shiftAG_copyG, hres]

private theorem shiftAG_divStepG (off Xbit Rb Db w p : Nat) :
    (divStepG Xbit Rb Db w p).map (shiftAG off) =
      divStepG (off + Xbit) (off + Rb) (off + Db) w (off + p) := by
  unfold divStepG
  simp only [List.map_append, List.map_cons, List.map_nil, shiftAG,
    shiftAG_copyG, shiftAG_geqG, shiftAG_selG, Nat.add_assoc]

private theorem shiftAG_divLoopG (off Xb Db Qb w : Nat) :
    ∀ m Rb p, (divLoopG Xb Db Qb w m Rb p).map (shiftAG off) =
      divLoopG (off + Xb) (off + Db) (off + Qb) w m (off + Rb) (off + p)
  | 0, _, _ => rfl
  | m + 1, Rb, p => by
    unfold divLoopG
    simp only [List.map_append, List.map_cons, List.map_nil, shiftAG, shiftAG_divStepG]
    rw [shiftAG_divLoopG off Xb Db Qb w m _ _]
    simp only [Nat.add_assoc]

private theorem shiftAG_divRem (off w : Nat) :
    ∀ m Rb p, off + divRem w m Rb p = divRem w m (off + Rb) (off + p)
  | 0, _, _ => rfl
  | m + 1, _, p => by
    unfold divRem
    rw [shiftAG_divRem off w m _ _]
    simp only [Nat.add_assoc]

private theorem shiftAG_divG (off Xb Db w m p : Nat) :
    (divG Xb Db w m p).map (shiftAG off) = divG (off + Xb) (off + Db) w m (off + p) := by
  unfold divG
  simp only [shiftAG_divLoopG, Nat.add_assoc]

private theorem shiftAG_divR (off w m p : Nat) :
    off + divR w m p = divR w m (off + p) := by
  unfold divR
  rw [shiftAG_divRem]
  simp only [Nat.add_assoc]

private theorem shiftAG_eD (off w p : Nat) : off + eD w p = eD w (off + p) := by unfold eD; omega
private theorem shiftAG_eM (off w p : Nat) : off + eM w p = eM w (off + p) := by unfold eM; rw [← shiftAG_eD]; omega
private theorem shiftAG_eS (off w p : Nat) : off + eS w p = eS w (off + p) := by unfold eS; rw [← shiftAG_eM]; omega

private theorem shiftAG_invInitG (off Ab Nr w p : Nat) :
    (invInitG Ab Nr w p).map (shiftAG off) = invInitG (off + Ab) (off + Nr) w (off + p) := by
  unfold invInitG
  simp only [List.map_append, List.map_cons, List.map_nil, shiftAG, shiftAG_copyG, Nat.add_assoc]

private theorem shiftAG_invOutG (off Nr Ub Pw Tb w p : Nat) :
    (invOutG Nr Ub Pw Tb w p).map (shiftAG off) =
      invOutG (off + Nr) (off + Ub) (off + Pw) (off + Tb) w (off + p) := by
  unfold invOutG
  simp only [List.map_append, shiftAG_geqG, shiftAG_selG, Nat.add_assoc]

private theorem shiftAG_euStepG (off r0 r1 u0 u1 pb Nr w p : Nat) :
    (euStepG r0 r1 u0 u1 pb Nr w p).map (shiftAG off) =
      euStepG (off + r0) (off + r1) (off + u0) (off + u1) (off + pb) (off + Nr) w (off + p) := by
  unfold euStepG
  have hq : off + divQ w (eD w p) = divQ w (eD w (off + p)) := by unfold divQ; rw [← shiftAG_eD]; omega
  simp only [List.map_append, List.map_cons, List.map_nil, shiftAG,
    shiftAG_geqG, shiftAG_divG, shiftAG_mulLoopG, shiftAG_selG,
    shiftAG_eD, shiftAG_eM, shiftAG_eS, shiftAG_divR, shiftAG_mulRes, hq, ← Nat.add_assoc]

private theorem shiftAG_euLoopG (off Nr w : Nat) :
    ∀ k ib p, (euLoopG Nr w ib k p).map (shiftAG off) =
      euLoopG (off + Nr) w (off + ib) k (off + p)
  | 0, _, _ => rfl
  | k + 1, ib, p => by
    unfold euLoopG
    simp only [List.map_append, shiftAG_euStepG, ← Nat.add_assoc]
    rw [shiftAG_euLoopG off Nr w k _ _, shiftAG_eS, ← Nat.add_assoc]

private theorem shiftAG_euBase (off w : Nat) :
    ∀ k ib p, off + euBase w ib k p = euBase w (off + ib) k (off + p)
  | 0, _, _ => rfl
  | k + 1, _, p => by
    unfold euBase
    rw [shiftAG_euBase off w k _ _, shiftAG_eS, Nat.add_assoc]

private theorem shiftAG_invA (off Ab Nr w p : Nat) :
    (invA Ab Nr w p).map (shiftAG off) = invA (off + Ab) (off + Nr) w (off + p) := by
  unfold invA
  have hres : off + invRes w p = invRes w (off + p) := by unfold invRes; omega
  have heb := shiftAG_euBase off w (invSteps w) p (p + invLoopOff w)
  simp only [List.map_append, shiftAG_invInitG, shiftAG_euLoopG, shiftAG_invOutG, hres]
  rw [← Nat.add_assoc off p (invLoopOff w), ← Nat.add_assoc off p (invOutOff w),
      ← Nat.add_assoc off (euBase _ _ _ _) (2 * (w + 1)),
      ← Nat.add_assoc off (euBase _ _ _ _) (4 * (w + 1)), heb, Nat.add_assoc]

private theorem shiftAG_invCleanG (off Ab Nr Tb w p : Nat) :
    (invCleanG Ab Nr Tb w p).map (shiftAG off) =
      invCleanG (off + Ab) (off + Nr) (off + Tb) w (off + p) := by
  unfold invCleanG
  have hres : off + invRes w p = invRes w (off + p) := by unfold invRes; omega
  simp only [List.map_append, List.map_reverse, shiftAG_invA, shiftAG_copyG, hres]

private theorem shiftAG_coreG (off q Nr Cr Ir xb o w n : Nat) :
    (coreG q Nr Cr Ir xb o w n).map (shiftAG off) =
      coreG (off + q) (off + Nr) (off + Cr) (off + Ir) (off + xb) (off + o) w n := by
  unfold coreG setMsG midG
  simp only [List.map_append, List.map_reverse, shiftAG_setMG, shiftAG_mulOutG, shiftAG_copyG,
    shiftAG_mulOutRes, ← Nat.add_assoc]

theorem shiftAG_setupICRegNA (off j w : Nat) :
    (setupICRegNA j w).map (shiftAG off) =
      powCleanG (off + icAb w) (off + icNr w) (off + icCr w) w j (off + icPow w) ++
      invCleanG (off + icCr w) (off + icNr w) (off + icIr w) w (off + icInv w) := by
  unfold setupICRegNA
  simp only [List.map_append, shiftAG_powCleanG, shiftAG_invCleanG]

theorem shiftAG_mulLICRegNA (off j w : Nat) :
    (mulLICRegNA j w).map (shiftAG off) =
      (setupICRegNA j w).map (shiftAG off) ++
      coreG (off + 0) (off + icNr w) (off + icCr w) (off + icIr w) (off + icData w) (off + icO w) w (w + 1) ++
      ((setupICRegNA j w).map (shiftAG off)).reverse := by
  unfold mulLICRegNA
  simp only [List.map_append, List.map_reverse, shiftAG_coreG]


/-! ### `Stmt 49` (`12 + 37`) shifted emitters for `setupICRegNA` and `mulLICRegNA` -/

private theorem setR50_ne' {ρ : Regs 49} {r i : Fin 50} {v : Nat}
    (h : i.val ≠ r.val) : setR ρ r v i = ρ i :=
  setR_other ρ v (Fin.ne_of_val_ne h)

/-- Bundle of the 12 outer-frame register invariants for `Stmt 49` (`0..11`). -/
def ICFrame (j w off : Nat) (ρ : Regs 49) : Prop :=
  ρ 0 = j ∧ ρ 1 = w ∧ ρ 2 = w + 1 ∧ ρ 3 = off ∧
  ρ 4 = off + icNr w ∧ ρ 5 = off + icCr w ∧ ρ 6 = off + icIr w ∧ ρ 7 = off + icO w ∧
  ρ 8 = off + icAb w ∧ ρ 9 = off + icPow w ∧ ρ 10 = off + icInv w ∧ ρ 11 = off + icData w

private theorem ic_layout_bounds (j w off m : Nat) (_hw : 1 ≤ w) (hj : j ≤ jBudget w)
    (hm : off + (w + kIC w + 1) ≤ m) :
    powSize w j ≤ powSize w (jBudget w) ∧
    off + icNr w + (w + 1) ≤ m ∧
    off + icCr w + (w + 1) ≤ m ∧
    off + icIr w + (w + 1) ≤ m ∧
    off + icO w + coreWork w (w + 1) ≤ m ∧
    off + icAb w + w ≤ m ∧
    off + icPow w + powSize w j ≤ m ∧
    off + icInv w + invSize w ≤ m ∧
    off + icData w + w ≤ m ∧
    off < m := by
  have hps_le : powSize w j ≤ powSize w (jBudget w) := by
    unfold powSize
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _
  unfold icNr icCr icIr icO icAb icPow icInv icData
  unfold kIC kW coreWork at hm ⊢
  refine ⟨hps_le, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

private theorem ic_core_layout (w off : Nat) :
    CoreLayout (off + 0) (off + icNr w) (off + icCr w) (off + icIr w)
      (off + icData w) (off + icO w) w (w + 1) := by
  unfold CoreLayout Out icNr icCr icIr icO icData kIC kW coreWork
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Emit `powCleanG` (or its reverse) from `ICFrame j w off ρ` in `Stmt 49`. -/
private def emitSetupPow49 (rev : Bool) : Stmt 49 :=
  .seq (addCopies 0 38 12 1)
  (.seq (addCopies 8 39 12 1)
  (.seq (addCopies 4 40 12 1)
  (.seq (addCopies 5 41 12 1)
  (.seq (addCopies 1 42 12 1)
  (.seq (addCopies 2 43 12 1)
  (.seq (addCopies 9 44 12 1)
  (.seq (RMEmitGcdClean.shiftStmt 12 (emitPowClean37 rev))
  (.seq (zeroReg 38)
  (.seq (zeroReg 39)
  (.seq (zeroReg 40)
  (.seq (zeroReg 41)
  (.seq (zeroReg 42)
  (.seq (zeroReg 43)
        (zeroReg 44))))))))))))))

private theorem emitSetupPow49_cost_le (m j w off Ab Nr Cr Pow M : Nat)
    (hj : j ≤ m) (_hw : w ≤ m) (hw1 : w + 1 ≤ m) (hAb : Ab ≤ m) (hNr : Nr ≤ m) (hCr : Cr ≤ m) (hPow : Pow ≤ m) :
    1 * (16 * j + 10) + 1 + (1 * (16 * Ab + 10) + 1 + (1 * (16 * Nr + 10) + 1 +
    (1 * (16 * Cr + 10) + 1 + (1 * (16 * w + 10) + 1 + (1 * (16 * (w + 1) + 10) + 1 +
    (1 * (16 * Pow + 10) + 1 + (M + (6 * j + 2 + (6 * Ab + 2 + (6 * Nr + 2 +
    (6 * Cr + 2 + (6 * w + 2 + (6 * (w + 1) + 2 + (6 * Pow + 2)))))))))))))) ≤
    M + 200 * m + 120 := by
  have _ := off; omega

private theorem emitSetupPow49_spec {m : Nat} {w : List OutSym} (rev : Bool)
    (j W off : Nat) (ρ : Regs 49) (pos : Nat)
    (hF : ICFrame j W off ρ) (hz : ZeroFrom 12 ρ)
    (hWpos : 1 ≤ W) (hj : j ≤ jBudget W) (hm : off + (W + kIC W + 1) ≤ m) :
    Runs w (emitSetupPow49 rev) ρ pos ρ pos
      ((j + 1) * (W * ((W + 1) * (18624 * m + 3166) + 14600 * m + 8300) + 1300 * m + 1000) +
       W * (252 * m + 100) + 2000 * m + 1600)
      (encodeQuantumGates (compile m
        (if rev then (powCleanG (off + icAb W) (off + icNr W) (off + icCr W) W j (off + icPow W)).reverse
         else powCleanG (off + icAb W) (off + icNr W) (off + icCr W) W j (off + icPow W)))) := by
  rcases hF with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  have hlay := ic_layout_bounds j W off m hWpos hj hm
  rcases hlay with ⟨hps_le, hNrm, hCrm, _, _, hAbm, hPowm, _, _, _⟩
  have hj_le : j ≤ m := by
    have hmo : 1 ≤ mulOutSize (W + 1) W := by rw [mulOutSize_w_closed]; omega
    have hps : jBudget W ≤ powSize W (jBudget W) := by
      unfold powSize
      have := Nat.mul_le_mul_left (jBudget W) hmo
      rw [Nat.mul_one] at this; omega
    unfold kIC kW coreWork at hm; omega
  have hW_le : W ≤ m := by omega
  have hW1_le : W + 1 ≤ m := by omega
  have hAb_le : off + icAb W ≤ m := by omega
  have hNr_le : off + icNr W ≤ m := by omega
  have hCr_le : off + icCr W ≤ m := by omega
  have hPow_le : off + icPow W ≤ m := by omega
  have hAbP : Out (off + icAb W) W (off + icPow W) (powSize W j) := by
    unfold Out icAb icPow; left; omega
  have hNrP : Out (off + icNr W) (W + 1) (off + icPow W) (powSize W j) := by
    unfold Out icNr icPow kW coreWork; left; omega
  have hCrP : Out (off + icCr W) W (off + icPow W) (powSize W j) := by
    unfold Out icCr icPow kW coreWork; left; omega
  have hCrmW : off + icCr W + W ≤ m := by omega
  have s1 := addCopies_spec (w := w) 0 38 12 (by decide) (by decide) (by decide) 1 ρ pos (hz 12 (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 38 (ρ 38 + 1 * ρ 0) := ⟨_, rfl⟩; rw [← hρ1] at s1
  have s2 := addCopies_spec (w := w) 8 39 12 (by decide) (by decide) (by decide) 1 ρ1 pos
    (by rw [hρ1, setR50_ne' (by decide)]; exact hz 12 (by decide))
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 39 (ρ1 39 + 1 * ρ1 8) := ⟨_, rfl⟩; rw [← hρ2] at s2
  have s3 := addCopies_spec (w := w) 4 40 12 (by decide) (by decide) (by decide) 1 ρ2 pos
    (by rw [hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide)]; exact hz 12 (by decide))
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 40 (ρ2 40 + 1 * ρ2 4) := ⟨_, rfl⟩; rw [← hρ3] at s3
  have s4 := addCopies_spec (w := w) 5 41 12 (by decide) (by decide) (by decide) 1 ρ3 pos
    (by rw [hρ3, setR50_ne' (by decide), hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide)]; exact hz 12 (by decide))
  obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 41 (ρ3 41 + 1 * ρ3 5) := ⟨_, rfl⟩; rw [← hρ4] at s4
  have s5 := addCopies_spec (w := w) 1 42 12 (by decide) (by decide) (by decide) 1 ρ4 pos
    (by rw [hρ4, setR50_ne' (by decide), hρ3, setR50_ne' (by decide), hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide)]; exact hz 12 (by decide))
  obtain ⟨ρ5, hρ5⟩ : ∃ x, x = setR ρ4 42 (ρ4 42 + 1 * ρ4 1) := ⟨_, rfl⟩; rw [← hρ5] at s5
  have s6 := addCopies_spec (w := w) 2 43 12 (by decide) (by decide) (by decide) 1 ρ5 pos
    (by rw [hρ5, setR50_ne' (by decide), hρ4, setR50_ne' (by decide), hρ3, setR50_ne' (by decide), hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide)]; exact hz 12 (by decide))
  obtain ⟨ρ6, hρ6⟩ : ∃ x, x = setR ρ5 43 (ρ5 43 + 1 * ρ5 2) := ⟨_, rfl⟩; rw [← hρ6] at s6
  have s7 := addCopies_spec (w := w) 9 44 12 (by decide) (by decide) (by decide) 1 ρ6 pos
    (by rw [hρ6, setR50_ne' (by decide), hρ5, setR50_ne' (by decide), hρ4, setR50_ne' (by decide), hρ3, setR50_ne' (by decide), hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide)]; exact hz 12 (by decide))
  obtain ⟨ρ7, hρ7⟩ : ∃ x, x = setR ρ6 44 (ρ6 44 + 1 * ρ6 9) := ⟨_, rfl⟩; rw [← hρ7] at s7
  have h1_8 : ρ1 8 = off + icAb W := by rw [hρ1, setR50_ne' (by decide), h8]
  have h2_4 : ρ2 4 = off + icNr W := by rw [hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide), h4]
  have h3_5 : ρ3 5 = off + icCr W := by rw [hρ3, setR50_ne' (by decide), hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide), h5]
  have h4_1 : ρ4 1 = W := by rw [hρ4, setR50_ne' (by decide), hρ3, setR50_ne' (by decide), hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide), h1]
  have h5_2 : ρ5 2 = W + 1 := by rw [hρ5, setR50_ne' (by decide), hρ4, setR50_ne' (by decide), hρ3, setR50_ne' (by decide), hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide), h2]
  have h6_9 : ρ6 9 = off + icPow W := by rw [hρ6, setR50_ne' (by decide), hρ5, setR50_ne' (by decide), hρ4, setR50_ne' (by decide), hρ3, setR50_ne' (by decide), hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide), h9]
  have h7_38 : ρ7 38 = j := by
    rw [hρ7, setR50_ne' (by decide), hρ6, setR50_ne' (by decide), hρ5, setR50_ne' (by decide), hρ4, setR50_ne' (by decide),
        hρ3, setR50_ne' (by decide), hρ2, setR50_ne' (by decide), hρ1, setR_same, hz 38 (by decide), h0, Nat.zero_add, Nat.one_mul]
  have h7_39 : ρ7 39 = off + icAb W := by
    rw [hρ7, setR50_ne' (by decide), hρ6, setR50_ne' (by decide), hρ5, setR50_ne' (by decide), hρ4, setR50_ne' (by decide),
        hρ3, setR50_ne' (by decide), hρ2, setR_same, h1_8, hρ1, setR50_ne' (by decide), hz 39 (by decide), Nat.zero_add, Nat.one_mul]
  have h7_40 : ρ7 40 = off + icNr W := by
    rw [hρ7, setR50_ne' (by decide), hρ6, setR50_ne' (by decide), hρ5, setR50_ne' (by decide), hρ4, setR50_ne' (by decide),
        hρ3, setR_same, h2_4, hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide), hz 40 (by decide), Nat.zero_add, Nat.one_mul]
  have h7_41 : ρ7 41 = off + icCr W := by
    rw [hρ7, setR50_ne' (by decide), hρ6, setR50_ne' (by decide), hρ5, setR50_ne' (by decide), hρ4, setR_same, h3_5,
        hρ3, setR50_ne' (by decide), hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide), hz 41 (by decide), Nat.zero_add, Nat.one_mul]
  have h7_42 : ρ7 42 = W := by
    rw [hρ7, setR50_ne' (by decide), hρ6, setR50_ne' (by decide), hρ5, setR_same, h4_1,
        hρ4, setR50_ne' (by decide), hρ3, setR50_ne' (by decide), hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide), hz 42 (by decide), Nat.zero_add, Nat.one_mul]
  have h7_43 : ρ7 43 = W + 1 := by
    rw [hρ7, setR50_ne' (by decide), hρ6, setR_same, h5_2,
        hρ5, setR50_ne' (by decide), hρ4, setR50_ne' (by decide), hρ3, setR50_ne' (by decide), hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide), hz 43 (by decide), Nat.zero_add, Nat.one_mul]
  have h7_44 : ρ7 44 = off + icPow W := by
    rw [hρ7, setR_same, h6_9, hρ6, setR50_ne' (by decide), hρ5, setR50_ne' (by decide), hρ4, setR50_ne' (by decide),
        hρ3, setR50_ne' (by decide), hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide), hz 44 (by decide), Nat.zero_add, Nat.one_mul]
  obtain ⟨σ7, hσ7⟩ : ∃ f : Regs 37, ∀ i, f i = ρ7 (RMEmitGcdClean.shiftReg 12 37 i) := ⟨_, fun _ => rfl⟩
  have hσ7_z : ZeroLt 26 σ7 := fun i hi => by
    rw [hσ7]; dsimp [RMEmitGcdClean.shiftReg]
    rw [hρ7, setR50_ne' (by dsimp; omega), hρ6, setR50_ne' (by dsimp; omega), hρ5, setR50_ne' (by dsimp; omega),
        hρ4, setR50_ne' (by dsimp; omega), hρ3, setR50_ne' (by dsimp; omega), hρ2, setR50_ne' (by dsimp; omega),
        hρ1, setR50_ne' (by dsimp; omega)]
    exact hz ⟨12 + i.val, by omega⟩ (by dsimp; omega)
  have hσ7_hi : ∀ i : Fin 38, 33 ≤ i.val → σ7 i = 0 := fun i hi => by
    rw [hσ7]; dsimp [RMEmitGcdClean.shiftReg]
    rw [hρ7, setR50_ne' (by dsimp; omega), hρ6, setR50_ne' (by dsimp; omega), hρ5, setR50_ne' (by dsimp; omega),
        hρ4, setR50_ne' (by dsimp; omega), hρ3, setR50_ne' (by dsimp; omega), hρ2, setR50_ne' (by dsimp; omega),
        hρ1, setR50_ne' (by dsimp; omega)]
    exact hz ⟨12 + i.val, by omega⟩ (by dsimp; omega)
  have hσ7_26 : σ7 26 = j := by rw [hσ7]; exact h7_38
  have hσ7_27 : σ7 27 = off + icAb W := by rw [hσ7]; exact h7_39
  have hσ7_28 : σ7 28 = off + icNr W := by rw [hσ7]; exact h7_40
  have hσ7_29 : σ7 29 = off + icCr W := by rw [hσ7]; exact h7_41
  have hσ7_30 : σ7 30 = W := by rw [hσ7]; exact h7_42
  have hσ7_31 : σ7 31 = W + 1 := by rw [hσ7]; exact h7_43
  have hσ7_32 : σ7 32 = off + icPow W := by rw [hσ7]; exact h7_44
  have s8' := emitPowClean37_spec (m := m) (w := w) rev σ7 pos hσ7_z
    (by rw [hσ7_30]; exact hWpos) (by rw [hσ7_31, hσ7_30])
    (hσ7_hi 33 (by decide)) (hσ7_hi 34 (by decide)) (hσ7_hi 35 (by decide))
    (hσ7_hi 36 (by decide)) (hσ7_hi 37 (by decide))
    (by rw [hσ7_27, hσ7_30]; exact hAbm)
    (by rw [hσ7_28, hσ7_31]; exact hNrm)
    (by rw [hσ7_29, hσ7_30]; exact hCrmW)
    (by rw [hσ7_32, hσ7_30, hσ7_26]; exact hPowm)
    (by rw [hσ7_27, hσ7_30, hσ7_32, hσ7_26]; exact hAbP)
    (by rw [hσ7_28, hσ7_31, hσ7_32, hσ7_30, hσ7_26]; exact hNrP)
    (by rw [hσ7_29, hσ7_30, hσ7_32, hσ7_26]; exact hCrP)
  rw [hσ7_26, hσ7_27, hσ7_28, hσ7_29, hσ7_30, hσ7_31, hσ7_32] at s8'
  have s8 := RMEmitGcdClean.runs_shiftStmt_self (d := 12) s8' ρ7 (fun i => (hσ7 i).symm)
  have s9 := zeroReg_spec (w := w) 38 j ρ7 pos h7_38
  obtain ⟨ρ9, hρ9⟩ : ∃ x, x = setR ρ7 38 0 := ⟨_, rfl⟩; rw [← hρ9] at s9
  have s10 := zeroReg_spec (w := w) 39 (off + icAb W) ρ9 pos (by rw [hρ9, setR50_ne' (by decide), h7_39])
  obtain ⟨ρ10, hρ10⟩ : ∃ x, x = setR ρ9 39 0 := ⟨_, rfl⟩; rw [← hρ10] at s10
  have s11 := zeroReg_spec (w := w) 40 (off + icNr W) ρ10 pos (by rw [hρ10, setR50_ne' (by decide), hρ9, setR50_ne' (by decide), h7_40])
  obtain ⟨ρ11, hρ11⟩ : ∃ x, x = setR ρ10 40 0 := ⟨_, rfl⟩; rw [← hρ11] at s11
  have s12 := zeroReg_spec (w := w) 41 (off + icCr W) ρ11 pos (by rw [hρ11, setR50_ne' (by decide), hρ10, setR50_ne' (by decide), hρ9, setR50_ne' (by decide), h7_41])
  obtain ⟨ρ12, hρ12⟩ : ∃ x, x = setR ρ11 41 0 := ⟨_, rfl⟩; rw [← hρ12] at s12
  have s13 := zeroReg_spec (w := w) 42 W ρ12 pos (by rw [hρ12, setR50_ne' (by decide), hρ11, setR50_ne' (by decide), hρ10, setR50_ne' (by decide), hρ9, setR50_ne' (by decide), h7_42])
  obtain ⟨ρ13, hρ13⟩ : ∃ x, x = setR ρ12 42 0 := ⟨_, rfl⟩; rw [← hρ13] at s13
  have s14 := zeroReg_spec (w := w) 43 (W + 1) ρ13 pos (by rw [hρ13, setR50_ne' (by decide), hρ12, setR50_ne' (by decide), hρ11, setR50_ne' (by decide), hρ10, setR50_ne' (by decide), hρ9, setR50_ne' (by decide), h7_43])
  obtain ⟨ρ14, hρ14⟩ : ∃ x, x = setR ρ13 43 0 := ⟨_, rfl⟩; rw [← hρ14] at s14
  have s15 := zeroReg_spec (w := w) 44 (off + icPow W) ρ14 pos
    (by rw [hρ14, setR50_ne' (by decide), hρ13, setR50_ne' (by decide), hρ12, setR50_ne' (by decide), hρ11, setR50_ne' (by decide), hρ10, setR50_ne' (by decide), hρ9, setR50_ne' (by decide), h7_44])
  obtain ⟨ρ15, hρ15⟩ : ∃ x, x = setR ρ14 44 0 := ⟨_, rfl⟩; rw [← hρ15] at s15
  have hρ15_eq : ρ15 = ρ := by
    clear s1 s2 s3 s4 s5 s6 s7 s8' s8 s9 s10 s11 s12 s13 s14 s15
    funext i
    have hcases : i.val = 38 ∨ i.val = 39 ∨ i.val = 40 ∨ i.val = 41 ∨ i.val = 42 ∨ i.val = 43 ∨ i.val = 44 ∨
        (i.val ≠ 38 ∧ i.val ≠ 39 ∧ i.val ≠ 40 ∧ i.val ≠ 41 ∧ i.val ≠ 42 ∧ i.val ≠ 43 ∧ i.val ≠ 44) := by
      clear hρ1 hρ2 hρ3 hρ4 hρ5 hρ6 hρ7 hρ9 hρ10 hρ11 hρ12 hρ13 hρ14 hρ15
      omega
    rcases hcases with h | h | h | h | h | h | h | ⟨a, b, c, d, e, f, g⟩
    · have : i = 38 := Fin.ext h; subst this
      rw [hρ15, setR50_ne' (by decide), hρ14, setR50_ne' (by decide), hρ13, setR50_ne' (by decide), hρ12, setR50_ne' (by decide), hρ11, setR50_ne' (by decide), hρ10, setR50_ne' (by decide), hρ9, setR_same, hz 38 (by decide)]
    · have : i = 39 := Fin.ext h; subst this
      rw [hρ15, setR50_ne' (by decide), hρ14, setR50_ne' (by decide), hρ13, setR50_ne' (by decide), hρ12, setR50_ne' (by decide), hρ11, setR50_ne' (by decide), hρ10, setR_same, hz 39 (by decide)]
    · have : i = 40 := Fin.ext h; subst this
      rw [hρ15, setR50_ne' (by decide), hρ14, setR50_ne' (by decide), hρ13, setR50_ne' (by decide), hρ12, setR50_ne' (by decide), hρ11, setR_same, hz 40 (by decide)]
    · have : i = 41 := Fin.ext h; subst this
      rw [hρ15, setR50_ne' (by decide), hρ14, setR50_ne' (by decide), hρ13, setR50_ne' (by decide), hρ12, setR_same, hz 41 (by decide)]
    · have : i = 42 := Fin.ext h; subst this
      rw [hρ15, setR50_ne' (by decide), hρ14, setR50_ne' (by decide), hρ13, setR_same, hz 42 (by decide)]
    · have : i = 43 := Fin.ext h; subst this
      rw [hρ15, setR50_ne' (by decide), hρ14, setR_same, hz 43 (by decide)]
    · have : i = 44 := Fin.ext h; subst this
      rw [hρ15, setR_same, hz 44 (by decide)]
    · rw [hρ15, setR50_ne' g, hρ14, setR50_ne' f, hρ13, setR50_ne' e, hρ12, setR50_ne' d,
          hρ11, setR50_ne' c, hρ10, setR50_ne' b, hρ9, setR50_ne' a,
          hρ7, setR50_ne' g, hρ6, setR50_ne' f, hρ5, setR50_ne' e, hρ4, setR50_ne' d,
          hρ3, setR50_ne' c, hρ2, setR50_ne' b, hρ1, setR50_ne' a]
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6
    (runs_seq s7 (runs_seq s8 (runs_seq s9 (runs_seq s10 (runs_seq s11 (runs_seq s12
    (runs_seq s13 (runs_seq s14 s15)))))))))))))
  simp only [List.nil_append, List.append_nil, hρ15_eq] at hseq
  refine runs_mono ?_ hseq
  rw [h0, h1_8, h2_4, h3_5, h4_1, h5_2, h6_9]
  have h1 := emitSetupPow49_cost_le m j W off (off + icAb W) (off + icNr W) (off + icCr W) (off + icPow W)
    ((j + 1) * (W * ((W + 1) * (18624 * m + 3166) + 14600 * m + 8300) + 1300 * m + 1000) +
       W * (252 * m + 100) + 1800 * m + 1400)
    hj_le hW_le hW1_le hAb_le hNr_le hCr_le hPow_le
  have hfin : ∀ X : Nat, X + 1800 * m + 1400 + 200 * m + 120 ≤ X + 2000 * m + 1600 := fun _ => by omega
  exact Nat.le_trans h1 (by
    have := hfin ((j + 1) * (W * ((W + 1) * (18624 * m + 3166) + 14600 * m + 8300) + 1300 * m + 1000) + W * (252 * m + 100))
    simpa only [Nat.add_assoc] using this)

/-- Emit `invCleanG` (or its reverse) from `ICFrame j w off ρ` in `Stmt 49`. -/
private def emitSetupInv49 (rev : Bool) : Stmt 49 :=
  .seq (addCopies 5 12 18 1)
  (.seq (addCopies 4 13 18 1)
  (.seq (addCopies 6 14 18 1)
  (.seq (addCopies 1 15 18 1)
  (.seq (addCopies 2 16 18 1)
  (.seq (addCopies 10 17 18 1)
  (.seq (RMEmitGcdClean.shiftStmt 12 (emitInvClean37 rev))
  (.seq (zeroReg 12)
  (.seq (zeroReg 13)
  (.seq (zeroReg 14)
  (.seq (zeroReg 15)
  (.seq (zeroReg 16)
        (zeroReg 17))))))))))))

private theorem emitSetupInv49_cost_le (m w Cr Nr Ir Inv M : Nat)
    (_hw : w ≤ m) (hw1 : w + 1 ≤ m) (hCr : Cr ≤ m) (hNr : Nr ≤ m) (hIr : Ir ≤ m) (hInv : Inv ≤ m) :
    1 * (16 * Cr + 10) + 1 + (1 * (16 * Nr + 10) + 1 + (1 * (16 * Ir + 10) + 1 +
    (1 * (16 * w + 10) + 1 + (1 * (16 * (w + 1) + 10) + 1 + (1 * (16 * Inv + 10) + 1 +
    (M + (6 * Cr + 2 + (6 * Nr + 2 + (6 * Ir + 2 + (6 * w + 2 + (6 * (w + 1) + 2 + (6 * Inv + 2)))))))))))) ≤
    M + 180 * m + 100 := by omega

private theorem emitSetupInv49_spec {m : Nat} {w : List OutSym} (rev : Bool)
    (j W off : Nat) (ρ : Regs 49) (pos : Nat)
    (hF : ICFrame j W off ρ) (hz : ZeroFrom 12 ρ)
    (hWpos : 1 ≤ W) (hj : j ≤ jBudget W) (hm : off + (W + kIC W + 1) ≤ m) :
    Runs w (emitSetupInv49 rev) ρ pos ρ pos
      ((W + 1) * ((W + 1) * ((W + 1) * (48768 * m + 8412) + 64400 * m + 32600) +
        64000 * m + 38000) + 7400 * m + 5200)
      (encodeQuantumGates (compile m
        (if rev then (invCleanG (off + icCr W) (off + icNr W) (off + icIr W) W (off + icInv W)).reverse
         else invCleanG (off + icCr W) (off + icNr W) (off + icIr W) W (off + icInv W)))) := by
  rcases hF with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  have hlay := ic_layout_bounds j W off m hWpos hj hm
  rcases hlay with ⟨_, hNrm, hCrm, hIrm, _, _, _, hInvm, _, _⟩
  have hW_le : W ≤ m := by omega
  have hW1_le : W + 1 ≤ m := by omega
  have hCr_le : off + icCr W ≤ m := by omega
  have hNr_le : off + icNr W ≤ m := by omega
  have hIr_le : off + icIr W ≤ m := by omega
  have hInv_le : off + icInv W ≤ m := by omega
  have hCrP : Out (off + icCr W) (W + 1) (off + icInv W) (invSize W) := by
    unfold Out icCr icInv kW coreWork; left; omega
  have hNrP : Out (off + icNr W) (W + 1) (off + icInv W) (invSize W) := by
    unfold Out icNr icInv kW coreWork; left; omega
  have hIrP : Out (off + icIr W) (W + 1) (off + icInv W) (invSize W) := by
    unfold Out icIr icInv kW coreWork; left; omega
  have s1 := addCopies_spec (w := w) 5 12 18 (by decide) (by decide) (by decide) 1 ρ pos (hz 18 (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 12 (ρ 12 + 1 * ρ 5) := ⟨_, rfl⟩; rw [← hρ1] at s1
  have s2 := addCopies_spec (w := w) 4 13 18 (by decide) (by decide) (by decide) 1 ρ1 pos
    (by rw [hρ1, setR50_ne' (by decide)]; exact hz 18 (by decide))
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 13 (ρ1 13 + 1 * ρ1 4) := ⟨_, rfl⟩; rw [← hρ2] at s2
  have s3 := addCopies_spec (w := w) 6 14 18 (by decide) (by decide) (by decide) 1 ρ2 pos
    (by rw [hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide)]; exact hz 18 (by decide))
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 14 (ρ2 14 + 1 * ρ2 6) := ⟨_, rfl⟩; rw [← hρ3] at s3
  have s4 := addCopies_spec (w := w) 1 15 18 (by decide) (by decide) (by decide) 1 ρ3 pos
    (by rw [hρ3, setR50_ne' (by decide), hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide)]; exact hz 18 (by decide))
  obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 15 (ρ3 15 + 1 * ρ3 1) := ⟨_, rfl⟩; rw [← hρ4] at s4
  have s5 := addCopies_spec (w := w) 2 16 18 (by decide) (by decide) (by decide) 1 ρ4 pos
    (by rw [hρ4, setR50_ne' (by decide), hρ3, setR50_ne' (by decide), hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide)]; exact hz 18 (by decide))
  obtain ⟨ρ5, hρ5⟩ : ∃ x, x = setR ρ4 16 (ρ4 16 + 1 * ρ4 2) := ⟨_, rfl⟩; rw [← hρ5] at s5
  have s6 := addCopies_spec (w := w) 10 17 18 (by decide) (by decide) (by decide) 1 ρ5 pos
    (by rw [hρ5, setR50_ne' (by decide), hρ4, setR50_ne' (by decide), hρ3, setR50_ne' (by decide), hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide)]; exact hz 18 (by decide))
  obtain ⟨ρ6, hρ6⟩ : ∃ x, x = setR ρ5 17 (ρ5 17 + 1 * ρ5 10) := ⟨_, rfl⟩; rw [← hρ6] at s6
  have h1_4 : ρ1 4 = off + icNr W := by rw [hρ1, setR50_ne' (by decide), h4]
  have h2_6 : ρ2 6 = off + icIr W := by rw [hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide), h6]
  have h3_1 : ρ3 1 = W := by rw [hρ3, setR50_ne' (by decide), hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide), h1]
  have h4_2 : ρ4 2 = W + 1 := by rw [hρ4, setR50_ne' (by decide), hρ3, setR50_ne' (by decide), hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide), h2]
  have h5_10 : ρ5 10 = off + icInv W := by rw [hρ5, setR50_ne' (by decide), hρ4, setR50_ne' (by decide), hρ3, setR50_ne' (by decide), hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide), h10]
  have h6_12 : ρ6 12 = off + icCr W := by
    rw [hρ6, setR50_ne' (by decide), hρ5, setR50_ne' (by decide), hρ4, setR50_ne' (by decide), hρ3, setR50_ne' (by decide), hρ2, setR50_ne' (by decide), hρ1, setR_same, hz 12 (by decide), h5, Nat.zero_add, Nat.one_mul]
  have h6_13 : ρ6 13 = off + icNr W := by
    rw [hρ6, setR50_ne' (by decide), hρ5, setR50_ne' (by decide), hρ4, setR50_ne' (by decide), hρ3, setR50_ne' (by decide), hρ2, setR_same, h1_4, hρ1, setR50_ne' (by decide), hz 13 (by decide), Nat.zero_add, Nat.one_mul]
  have h6_14 : ρ6 14 = off + icIr W := by
    rw [hρ6, setR50_ne' (by decide), hρ5, setR50_ne' (by decide), hρ4, setR50_ne' (by decide), hρ3, setR_same, h2_6, hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide), hz 14 (by decide), Nat.zero_add, Nat.one_mul]
  have h6_15 : ρ6 15 = W := by
    rw [hρ6, setR50_ne' (by decide), hρ5, setR50_ne' (by decide), hρ4, setR_same, h3_1, hρ3, setR50_ne' (by decide), hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide), hz 15 (by decide), Nat.zero_add, Nat.one_mul]
  have h6_16 : ρ6 16 = W + 1 := by
    rw [hρ6, setR50_ne' (by decide), hρ5, setR_same, h4_2, hρ4, setR50_ne' (by decide), hρ3, setR50_ne' (by decide), hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide), hz 16 (by decide), Nat.zero_add, Nat.one_mul]
  have h6_17 : ρ6 17 = off + icInv W := by
    rw [hρ6, setR_same, h5_10, hρ5, setR50_ne' (by decide), hρ4, setR50_ne' (by decide), hρ3, setR50_ne' (by decide), hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide), hz 17 (by decide), Nat.zero_add, Nat.one_mul]
  obtain ⟨σ6, hσ6⟩ : ∃ f : Regs 37, ∀ i, f i = ρ6 (RMEmitGcdClean.shiftReg 12 37 i) := ⟨_, fun _ => rfl⟩
  have hσ6_z : ZeroFrom 6 σ6 := fun i hi => by
    rw [hσ6]; dsimp [RMEmitGcdClean.shiftReg]
    rw [hρ6, setR50_ne' (by dsimp; omega), hρ5, setR50_ne' (by dsimp; omega), hρ4, setR50_ne' (by dsimp; omega),
        hρ3, setR50_ne' (by dsimp; omega), hρ2, setR50_ne' (by dsimp; omega), hρ1, setR50_ne' (by dsimp; omega)]
    exact hz ⟨12 + i.val, by omega⟩ (by dsimp; omega)
  have hσ6_0 : σ6 0 = off + icCr W := by rw [hσ6]; exact h6_12
  have hσ6_1 : σ6 1 = off + icNr W := by rw [hσ6]; exact h6_13
  have hσ6_2 : σ6 2 = off + icIr W := by rw [hσ6]; exact h6_14
  have hσ6_3 : σ6 3 = W := by rw [hσ6]; exact h6_15
  have hσ6_4 : σ6 4 = W + 1 := by rw [hσ6]; exact h6_16
  have hσ6_5 : σ6 5 = off + icInv W := by rw [hσ6]; exact h6_17
  have s7' := emitInvClean37_spec (m := m) (w := w) rev σ6 pos hσ6_z
    (by rw [hσ6_4, hσ6_3])
    (by rw [hσ6_0, hσ6_3]; exact hCrm)
    (by rw [hσ6_1, hσ6_3]; exact hNrm)
    (by rw [hσ6_2, hσ6_3]; exact hIrm)
    (by rw [hσ6_5, hσ6_3]; exact hInvm)
    (by rw [hσ6_0, hσ6_3, hσ6_5]; exact hCrP)
    (by rw [hσ6_1, hσ6_3, hσ6_5]; exact hNrP)
    (by rw [hσ6_2, hσ6_3, hσ6_5]; exact hIrP)
  rw [hσ6_0, hσ6_1, hσ6_2, hσ6_3, hσ6_5] at s7'
  have s7 := RMEmitGcdClean.runs_shiftStmt_self (d := 12) s7' ρ6 (fun i => (hσ6 i).symm)
  have s8 := zeroReg_spec (w := w) 12 (off + icCr W) ρ6 pos h6_12
  obtain ⟨ρ8, hρ8⟩ : ∃ x, x = setR ρ6 12 0 := ⟨_, rfl⟩; rw [← hρ8] at s8
  have s9 := zeroReg_spec (w := w) 13 (off + icNr W) ρ8 pos (by rw [hρ8, setR50_ne' (by decide), h6_13])
  obtain ⟨ρ9, hρ9⟩ : ∃ x, x = setR ρ8 13 0 := ⟨_, rfl⟩; rw [← hρ9] at s9
  have s10 := zeroReg_spec (w := w) 14 (off + icIr W) ρ9 pos (by rw [hρ9, setR50_ne' (by decide), hρ8, setR50_ne' (by decide), h6_14])
  obtain ⟨ρ10, hρ10⟩ : ∃ x, x = setR ρ9 14 0 := ⟨_, rfl⟩; rw [← hρ10] at s10
  have s11 := zeroReg_spec (w := w) 15 W ρ10 pos (by rw [hρ10, setR50_ne' (by decide), hρ9, setR50_ne' (by decide), hρ8, setR50_ne' (by decide), h6_15])
  obtain ⟨ρ11, hρ11⟩ : ∃ x, x = setR ρ10 15 0 := ⟨_, rfl⟩; rw [← hρ11] at s11
  have s12 := zeroReg_spec (w := w) 16 (W + 1) ρ11 pos (by rw [hρ11, setR50_ne' (by decide), hρ10, setR50_ne' (by decide), hρ9, setR50_ne' (by decide), hρ8, setR50_ne' (by decide), h6_16])
  obtain ⟨ρ12, hρ12⟩ : ∃ x, x = setR ρ11 16 0 := ⟨_, rfl⟩; rw [← hρ12] at s12
  have s13 := zeroReg_spec (w := w) 17 (off + icInv W) ρ12 pos (by rw [hρ12, setR50_ne' (by decide), hρ11, setR50_ne' (by decide), hρ10, setR50_ne' (by decide), hρ9, setR50_ne' (by decide), hρ8, setR50_ne' (by decide), h6_17])
  obtain ⟨ρ13, hρ13⟩ : ∃ x, x = setR ρ12 17 0 := ⟨_, rfl⟩; rw [← hρ13] at s13
  have hρ13_eq : ρ13 = ρ := by
    clear s1 s2 s3 s4 s5 s6 s7' s7 s8 s9 s10 s11 s12 s13
    funext i
    have hcases : i.val = 12 ∨ i.val = 13 ∨ i.val = 14 ∨ i.val = 15 ∨ i.val = 16 ∨ i.val = 17 ∨
        (i.val ≠ 12 ∧ i.val ≠ 13 ∧ i.val ≠ 14 ∧ i.val ≠ 15 ∧ i.val ≠ 16 ∧ i.val ≠ 17) := by
      clear hρ1 hρ2 hρ3 hρ4 hρ5 hρ6 hρ8 hρ9 hρ10 hρ11 hρ12 hρ13
      omega
    rcases hcases with h | h | h | h | h | h | ⟨a, b, c, d, e, f⟩
    · have : i = 12 := Fin.ext h; subst this
      rw [hρ13, setR50_ne' (by decide), hρ12, setR50_ne' (by decide), hρ11, setR50_ne' (by decide), hρ10, setR50_ne' (by decide), hρ9, setR50_ne' (by decide), hρ8, setR_same, hz 12 (by decide)]
    · have : i = 13 := Fin.ext h; subst this
      rw [hρ13, setR50_ne' (by decide), hρ12, setR50_ne' (by decide), hρ11, setR50_ne' (by decide), hρ10, setR50_ne' (by decide), hρ9, setR_same, hz 13 (by decide)]
    · have : i = 14 := Fin.ext h; subst this
      rw [hρ13, setR50_ne' (by decide), hρ12, setR50_ne' (by decide), hρ11, setR50_ne' (by decide), hρ10, setR_same, hz 14 (by decide)]
    · have : i = 15 := Fin.ext h; subst this
      rw [hρ13, setR50_ne' (by decide), hρ12, setR50_ne' (by decide), hρ11, setR_same, hz 15 (by decide)]
    · have : i = 16 := Fin.ext h; subst this
      rw [hρ13, setR50_ne' (by decide), hρ12, setR_same, hz 16 (by decide)]
    · have : i = 17 := Fin.ext h; subst this
      rw [hρ13, setR_same, hz 17 (by decide)]
    · rw [hρ13, setR50_ne' f, hρ12, setR50_ne' e, hρ11, setR50_ne' d, hρ10, setR50_ne' c, hρ9, setR50_ne' b, hρ8, setR50_ne' a,
          hρ6, setR50_ne' f, hρ5, setR50_ne' e, hρ4, setR50_ne' d, hρ3, setR50_ne' c, hρ2, setR50_ne' b, hρ1, setR50_ne' a]
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6
    (runs_seq s7 (runs_seq s8 (runs_seq s9 (runs_seq s10 (runs_seq s11 (runs_seq s12 s13)))))))))))
  simp only [List.nil_append, List.append_nil, hρ13_eq] at hseq
  refine runs_mono ?_ hseq
  rw [h5, h1_4, h2_6, h3_1, h4_2, h5_10]
  have h1 := emitSetupInv49_cost_le m W (off + icCr W) (off + icNr W) (off + icIr W) (off + icInv W)
    ((W + 1) * ((W + 1) * ((W + 1) * (48768 * m + 8412) + 64400 * m + 32600) +
      64000 * m + 38000) + 7200 * m + 5000)
    hW_le hW1_le hCr_le hNr_le hIr_le hInv_le
  have hfin : ∀ X : Nat, X + 7200 * m + 5000 + 180 * m + 100 ≤ X + 7400 * m + 5200 := fun _ => by omega
  exact Nat.le_trans h1 (by
    have := hfin ((W + 1) * ((W + 1) * ((W + 1) * (48768 * m + 8412) + 64400 * m + 32600) + 64000 * m + 38000))
    simpa only [Nat.add_assoc] using this)

/-- State-preserving emitter for `(setupICRegNA j w).map (shiftAG off)` (`rev = false`)
    and its reverse (`rev = true`) in `Stmt 49`. -/
def emitSetupICRegNA49 (rev : Bool) : Stmt 49 :=
  if rev then .seq (emitSetupInv49 true) (emitSetupPow49 true)
  else .seq (emitSetupPow49 false) (emitSetupInv49 false)

private theorem powCost_le_cubic (j W m : Nat) (hj : j ≤ jBudget W) :
    (j + 1) * (W * ((W + 1) * (18624 * m + 3166) + 14600 * m + 8300) + 1300 * m + 1000) +
      W * (252 * m + 100) + 2000 * m + 1600 ≤
    (W + 1) * ((W + 1) * ((W + 1) * (150000 * m + 56000))) + 2000 * m + 1600 := by
  have hj1 : j + 1 ≤ 4 * (W + 1) := by unfold jBudget at hj; omega
  have h1 : (W + 1) * (18624 * m + 3166) + 14600 * m + 8300 ≤ (W + 1) * (33224 * m + 11466) := by
    have ha : 14600 * m + 8300 ≤ (W + 1) * (14600 * m + 8300) := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right (14600 * m + 8300) (Nat.succ_pos W)
    have hb : (W + 1) * (18624 * m + 3166) + (W + 1) * (14600 * m + 8300) = (W + 1) * (33224 * m + 11466) := by
      rw [← Nat.mul_add]; exact congrArg ((W + 1) * ·) (by omega)
    rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left ha _) (Nat.le_of_eq hb)
  have h2 : W * ((W + 1) * (18624 * m + 3166) + 14600 * m + 8300) + 1300 * m + 1000 ≤
      (W + 1) * ((W + 1) * (35000 * m + 13000)) := by
    have ha : W * ((W + 1) * (18624 * m + 3166) + 14600 * m + 8300) ≤ (W + 1) * ((W + 1) * (33224 * m + 11466)) :=
      Nat.mul_le_mul (Nat.le_succ W) h1
    have hb : 1300 * m + 1000 ≤ (W + 1) * ((W + 1) * (1776 * m + 1534)) := by
      have hsq : 1 ≤ (W + 1) * (W + 1) := Nat.mul_pos (Nat.succ_pos W) (Nat.succ_pos W)
      calc 1300 * m + 1000 ≤ 1 * (1776 * m + 1534) := by omega
        _ ≤ ((W + 1) * (W + 1)) * (1776 * m + 1534) := Nat.mul_le_mul_right _ hsq
        _ = (W + 1) * ((W + 1) * (1776 * m + 1534)) := Nat.mul_assoc _ _ _
    have hc : (W + 1) * ((W + 1) * (33224 * m + 11466)) + (W + 1) * ((W + 1) * (1776 * m + 1534)) =
        (W + 1) * ((W + 1) * (35000 * m + 13000)) := by
      rw [← Nat.mul_add, ← Nat.mul_add]
      exact congrArg ((W + 1) * ·) (congrArg ((W + 1) * ·) (by omega))
    rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add ha hb) (Nat.le_of_eq hc)
  have hmain : (j + 1) * (W * ((W + 1) * (18624 * m + 3166) + 14600 * m + 8300) + 1300 * m + 1000) ≤
      (W + 1) * ((W + 1) * ((W + 1) * (140000 * m + 52000))) := by
    calc _ ≤ (4 * (W + 1)) * ((W + 1) * ((W + 1) * (35000 * m + 13000))) := Nat.mul_le_mul hj1 h2
      _ = (W + 1) * ((W + 1) * ((W + 1) * (4 * (35000 * m + 13000)))) := by
          rw [Nat.mul_comm 4 (W + 1), Nat.mul_assoc, Nat.mul_left_comm 4 (W + 1), Nat.mul_left_comm 4 (W + 1)]
      _ = (W + 1) * ((W + 1) * ((W + 1) * (140000 * m + 52000))) :=
          congrArg ((W + 1) * ·) (congrArg ((W + 1) * ·) (congrArg ((W + 1) * ·) (by omega)))
  have hlin : W * (252 * m + 100) ≤ (W + 1) * ((W + 1) * ((W + 1) * (10000 * m + 4000))) := by
    have hsq : 1 ≤ (W + 1) * (W + 1) := Nat.mul_pos (Nat.succ_pos W) (Nat.succ_pos W)
    calc W * (252 * m + 100) ≤ (W + 1) * (1 * (10000 * m + 4000)) := Nat.mul_le_mul (Nat.le_succ W) (by omega)
      _ ≤ (W + 1) * (((W + 1) * (W + 1)) * (10000 * m + 4000)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hsq)
      _ = (W + 1) * ((W + 1) * ((W + 1) * (10000 * m + 4000))) := by rw [Nat.mul_assoc (W + 1)]
  have hsum : (W + 1) * ((W + 1) * ((W + 1) * (140000 * m + 52000))) +
      (W + 1) * ((W + 1) * ((W + 1) * (10000 * m + 4000))) =
      (W + 1) * ((W + 1) * ((W + 1) * (150000 * m + 56000))) := by
    rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add]
    exact congrArg ((W + 1) * ·) (congrArg ((W + 1) * ·) (congrArg ((W + 1) * ·) (by omega)))
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_trans (Nat.add_le_add hmain hlin) (Nat.le_of_eq hsum)) _) _

private theorem invCost_le_cubic (W m : Nat) :
    (W + 1) * ((W + 1) * ((W + 1) * (48768 * m + 8412) + 64400 * m + 32600) +
      64000 * m + 38000) + 7400 * m + 5200 ≤
    (W + 1) * ((W + 1) * ((W + 1) * (180000 * m + 80000))) + 7400 * m + 5200 := by
  have h1 : (W + 1) * (48768 * m + 8412) + 64400 * m + 32600 ≤ (W + 1) * (113168 * m + 41012) := by
    have ha : 64400 * m + 32600 ≤ (W + 1) * (64400 * m + 32600) := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right (64400 * m + 32600) (Nat.succ_pos W)
    have hb : (W + 1) * (48768 * m + 8412) + (W + 1) * (64400 * m + 32600) = (W + 1) * (113168 * m + 41012) := by
      rw [← Nat.mul_add]; exact congrArg ((W + 1) * ·) (by omega)
    rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left ha _) (Nat.le_of_eq hb)
  have h2 : (W + 1) * ((W + 1) * (48768 * m + 8412) + 64400 * m + 32600) + 64000 * m + 38000 ≤
      (W + 1) * ((W + 1) * (180000 * m + 80000)) := by
    have ha : (W + 1) * ((W + 1) * (48768 * m + 8412) + 64400 * m + 32600) ≤ (W + 1) * ((W + 1) * (113168 * m + 41012)) :=
      Nat.mul_le_mul_left _ h1
    have hb : 64000 * m + 38000 ≤ (W + 1) * ((W + 1) * (66832 * m + 38988)) := by
      have hsq : 1 ≤ (W + 1) * (W + 1) := Nat.mul_pos (Nat.succ_pos W) (Nat.succ_pos W)
      calc 64000 * m + 38000 ≤ 1 * (66832 * m + 38988) := by omega
        _ ≤ ((W + 1) * (W + 1)) * (66832 * m + 38988) := Nat.mul_le_mul_right _ hsq
        _ = (W + 1) * ((W + 1) * (66832 * m + 38988)) := Nat.mul_assoc _ _ _
    have hc : (W + 1) * ((W + 1) * (113168 * m + 41012)) + (W + 1) * ((W + 1) * (66832 * m + 38988)) =
        (W + 1) * ((W + 1) * (180000 * m + 80000)) := by
      rw [← Nat.mul_add, ← Nat.mul_add]
      exact congrArg ((W + 1) * ·) (congrArg ((W + 1) * ·) (by omega))
    rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add ha hb) (Nat.le_of_eq hc)
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left (W + 1) h2) _) _

theorem emitSetupICRegNA49_spec {m : Nat} {w : List OutSym} (rev : Bool)
    (j W off : Nat) (ρ : Regs 49) (pos : Nat)
    (hF : ICFrame j W off ρ) (hz : ZeroFrom 12 ρ)
    (hWpos : 1 ≤ W) (hj : j ≤ jBudget W) (hm : off + (W + kIC W + 1) ≤ m) :
    Runs w (emitSetupICRegNA49 rev) ρ pos ρ pos
      ((W + 1) * ((W + 1) * ((W + 1) * (330000 * m + 136000))) + 9400 * m + 6800)
      (encodeQuantumGates (compile m
        (if rev then ((setupICRegNA j W).map (shiftAG off)).reverse
         else (setupICRegNA j W).map (shiftAG off)))) := by
  have hp := emitSetupPow49_spec (m := m) (w := w) rev j W off ρ pos hF hz hWpos hj hm
  have hi := emitSetupInv49_spec (m := m) (w := w) rev j W off ρ pos hF hz hWpos hj hm
  have hpc := powCost_le_cubic j W m hj
  have hic := invCost_le_cubic W m
  have hsum : (W + 1) * ((W + 1) * ((W + 1) * (150000 * m + 56000))) +
      (W + 1) * ((W + 1) * ((W + 1) * (180000 * m + 80000))) =
      (W + 1) * ((W + 1) * ((W + 1) * (330000 * m + 136000))) := by
    rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add]
    exact congrArg ((W + 1) * ·) (congrArg ((W + 1) * ·) (congrArg ((W + 1) * ·) (by omega)))
  cases rev with
  | false =>
    simp only [emitSetupICRegNA49, Bool.false_eq_true, ↓reduceIte] at hp hi ⊢
    have hseq := runs_seq hp hi
    rw [← encodeQuantumGates_compile_append, ← shiftAG_setupICRegNA] at hseq
    have hcost : ∀ a b c d : Nat, a ≤ c + 2000 * m + 1600 → b ≤ d + 7400 * m + 5200 →
        c + d = (W + 1) * ((W + 1) * ((W + 1) * (330000 * m + 136000))) →
        a + b ≤ (W + 1) * ((W + 1) * ((W + 1) * (330000 * m + 136000))) + 9400 * m + 6800 := by intros; omega
    exact runs_mono (hcost _ _ _ _ hpc hic hsum) hseq
  | true =>
    simp only [emitSetupICRegNA49, ↓reduceIte] at hp hi ⊢
    have hseq := runs_seq hi hp
    rw [← encodeQuantumGates_compile_append, ← List.reverse_append, ← shiftAG_setupICRegNA] at hseq
    have hcost : ∀ a b c d : Nat, a ≤ c + 2000 * m + 1600 → b ≤ d + 7400 * m + 5200 →
        c + d = (W + 1) * ((W + 1) * ((W + 1) * (330000 * m + 136000))) →
        b + a ≤ (W + 1) * ((W + 1) * ((W + 1) * (330000 * m + 136000))) + 9400 * m + 6800 := by intros; omega
    exact runs_mono (hcost _ _ _ _ hpc hic hsum) hseq

/-- Emit `coreG (off + 0) (off + icNr W) (off + icCr W) (off + icIr W) (off + icData W) (off + icO W) W (W + 1)`
    from `ICFrame j W off ρ` in `Stmt 49`. -/
private def emitCoreIC49 : Stmt 49 :=
  .seq (addCopies 3 38 12 1)
  (.seq (addCopies 4 39 12 1)
  (.seq (addCopies 5 40 12 1)
  (.seq (addCopies 6 41 12 1)
  (.seq (addCopies 1 42 12 1)
  (.seq (addCopies 2 43 12 1)
  (.seq (addCopies 11 44 12 1)
  (.seq (addCopies 7 45 12 1)
  (.seq (RMEmitGcdClean.shiftStmt 12 emitCore37)
  (.seq (zeroReg 38)
  (.seq (zeroReg 39)
  (.seq (zeroReg 40)
  (.seq (zeroReg 41)
  (.seq (zeroReg 42)
  (.seq (zeroReg 43)
  (.seq (zeroReg 44)
        (zeroReg 45))))))))))))))))

private theorem emitCoreIC49_cost_le (m W off Nr Cr Ir Xb O M : Nat)
    (hoff : off ≤ m) (hNr : Nr ≤ m) (hCr : Cr ≤ m) (hIr : Ir ≤ m)
    (hW : W ≤ m) (hW1 : W + 1 ≤ m) (hXb : Xb ≤ m) (hO : O ≤ m) :
    1 * (16 * off + 10) + 1 + (1 * (16 * Nr + 10) + 1 + (1 * (16 * Cr + 10) + 1 +
    (1 * (16 * Ir + 10) + 1 + (1 * (16 * W + 10) + 1 + (1 * (16 * (W + 1) + 10) + 1 +
    (1 * (16 * Xb + 10) + 1 + (1 * (16 * O + 10) + 1 + (M +
    (6 * off + 2 + (6 * Nr + 2 + (6 * Cr + 2 + (6 * Ir + 2 +
    (6 * W + 2 + (6 * (W + 1) + 2 + (6 * Xb + 2 + (6 * O + 2)))))))))))))))) ≤
    M + 220 * m + 120 := by
  have step : ∀ a b : Nat, a ≤ 16 * m + 11 → b ≤ M + 220 * m + 120 → ∀ k : Nat, a + k ≤ 220 * m + 120 → True := fun _ _ _ _ _ _ => trivial
  clear step
  have f1 : ∀ x, x ≤ m → 1 * (16 * x + 10) + 1 ≤ 16 * m + 11 := fun x hx => by omega
  have f2 : ∀ x, x ≤ m → 6 * x + 2 ≤ 6 * m + 2 := fun x hx => by omega
  have ha := f1 off hoff; have hb := f1 Nr hNr; have hc := f1 Cr hCr; have hd := f1 Ir hIr
  have he := f1 W hW; have hf := f1 (W + 1) hW1; have hg := f1 Xb hXb; have hh := f1 O hO
  have za := f2 off hoff; have zb := f2 Nr hNr; have zc := f2 Cr hCr; have zd := f2 Ir hIr
  have ze := f2 W hW; have zf := f2 (W + 1) hW1; have zg := f2 Xb hXb; have zh := f2 O hO
  have hz : 6 * off + 2 + (6 * Nr + 2 + (6 * Cr + 2 + (6 * Ir + 2 +
      (6 * W + 2 + (6 * (W + 1) + 2 + (6 * Xb + 2 + (6 * O + 2))))))) ≤
      6 * m + 2 + (6 * m + 2 + (6 * m + 2 + (6 * m + 2 +
      (6 * m + 2 + (6 * m + 2 + (6 * m + 2 + (6 * m + 2))))))) :=
    Nat.add_le_add za (Nat.add_le_add zb (Nat.add_le_add zc (Nat.add_le_add zd
      (Nat.add_le_add ze (Nat.add_le_add zf (Nat.add_le_add zg zh))))))
  have htot := Nat.add_le_add ha (Nat.add_le_add hb (Nat.add_le_add hc (Nat.add_le_add hd
    (Nat.add_le_add he (Nat.add_le_add hf (Nat.add_le_add hg (Nat.add_le_add hh
      (Nat.add_le_add_left hz M))))))))
  refine Nat.le_trans htot ?_
  clear f1 f2 ha hb hc hd he hf hg hh za zb zc zd ze zf zg zh hz htot hoff hNr hCr hIr hW hW1 hXb hO
  omega

private theorem coreCost_le_cubic (W m : Nat) :
    W * ((W + 1) * (37248 * m + 6332) + 30100 * m + 16900) + (W + 1) * (1200 * m + 200) + 7420 * m + 4920 ≤
    (W + 1) * ((W + 1) * ((W + 1) * (70000 * m + 24000))) + 7500 * m + 5000 := by
  have h1 : (W + 1) * (37248 * m + 6332) + 30100 * m + 16900 ≤ (W + 1) * (67348 * m + 23232) := by
    have ha : 30100 * m + 16900 ≤ (W + 1) * (30100 * m + 16900) := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right (30100 * m + 16900) (Nat.succ_pos W)
    have hb : (W + 1) * (37248 * m + 6332) + (W + 1) * (30100 * m + 16900) = (W + 1) * (67348 * m + 23232) := by
      rw [← Nat.mul_add]; exact congrArg ((W + 1) * ·) (by omega)
    rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left ha _) (Nat.le_of_eq hb)
  have h2 : W * ((W + 1) * (37248 * m + 6332) + 30100 * m + 16900) ≤
      (W + 1) * ((W + 1) * ((W + 1) * (67348 * m + 23232))) := by
    have ha : W * ((W + 1) * (37248 * m + 6332) + 30100 * m + 16900) ≤ (W + 1) * ((W + 1) * (67348 * m + 23232)) :=
      Nat.mul_le_mul (Nat.le_succ W) h1
    have hb : (W + 1) * ((W + 1) * (67348 * m + 23232)) ≤ (W + 1) * ((W + 1) * ((W + 1) * (67348 * m + 23232))) := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right ((W + 1) * ((W + 1) * (67348 * m + 23232))) (Nat.succ_pos W)
    exact Nat.le_trans ha hb
  have h3 : (W + 1) * (1200 * m + 200) ≤ (W + 1) * ((W + 1) * ((W + 1) * (2652 * m + 768))) := by
    have hsq : 1 ≤ (W + 1) * (W + 1) := Nat.mul_pos (Nat.succ_pos W) (Nat.succ_pos W)
    calc (W + 1) * (1200 * m + 200) ≤ (W + 1) * (1 * (2652 * m + 768)) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ (W + 1) * (((W + 1) * (W + 1)) * (2652 * m + 768)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hsq)
      _ = (W + 1) * ((W + 1) * ((W + 1) * (2652 * m + 768))) := by rw [Nat.mul_assoc (W + 1)]
  have hsum : (W + 1) * ((W + 1) * ((W + 1) * (67348 * m + 23232))) +
      (W + 1) * ((W + 1) * ((W + 1) * (2652 * m + 768))) =
      (W + 1) * ((W + 1) * ((W + 1) * (70000 * m + 24000))) := by
    rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add]
    exact congrArg ((W + 1) * ·) (congrArg ((W + 1) * ·) (congrArg ((W + 1) * ·) (by omega)))
  have htail : 7420 * m + 4920 ≤ 7500 * m + 5000 := by omega
  have hmain := Nat.le_trans (Nat.add_le_add h2 h3) (Nat.le_of_eq hsum)
  rw [Nat.add_assoc _ (7420 * m), Nat.add_assoc _ (7500 * m)]
  exact Nat.add_le_add hmain htail

private theorem emitCoreIC49_spec {m : Nat} {w : List OutSym}
    (j W off : Nat) (ρ : Regs 49) (pos : Nat)
    (hF : ICFrame j W off ρ) (hz : ZeroFrom 12 ρ)
    (hWpos : 1 ≤ W) (hj : j ≤ jBudget W) (hm : off + (W + kIC W + 1) ≤ m) :
    Runs w emitCoreIC49 ρ pos ρ pos
      ((W + 1) * ((W + 1) * ((W + 1) * (70000 * m + 24000))) + 7500 * m + 5000)
      (encodeQuantumGates (compile m
        (coreG (off + 0) (off + icNr W) (off + icCr W) (off + icIr W)
          (off + icData W) (off + icO W) W (W + 1)))) := by
  rcases hF with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  have hlay := ic_layout_bounds j W off m hWpos hj hm
  rcases hlay with ⟨_, hNrm, hCrm, hIrm, hOm, _, _, _, hDatam, hofflt⟩
  have hCoreLay := ic_core_layout W off
  have hoff_le : off ≤ m := by omega
  have hNr_le : off + icNr W ≤ m := by omega
  have hCr_le : off + icCr W ≤ m := by omega
  have hIr_le : off + icIr W ≤ m := by omega
  have hW_le : W ≤ m := by omega
  have hW1_le : W + 1 ≤ m := by omega
  have hXb_le : off + icData W ≤ m := by omega
  have hO_le : off + icO W ≤ m := by omega
  have s1 := addCopies_spec (w := w) 3 38 12 (by decide) (by decide) (by decide) 1 ρ pos (hz 12 (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 38 (ρ 38 + 1 * ρ 3) := ⟨_, rfl⟩; rw [← hρ1] at s1
  have s2 := addCopies_spec (w := w) 4 39 12 (by decide) (by decide) (by decide) 1 ρ1 pos
    (by rw [hρ1, setR50_ne' (by decide)]; exact hz 12 (by decide))
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 39 (ρ1 39 + 1 * ρ1 4) := ⟨_, rfl⟩; rw [← hρ2] at s2
  have s3 := addCopies_spec (w := w) 5 40 12 (by decide) (by decide) (by decide) 1 ρ2 pos
    (by rw [hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide)]; exact hz 12 (by decide))
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 40 (ρ2 40 + 1 * ρ2 5) := ⟨_, rfl⟩; rw [← hρ3] at s3
  have s4 := addCopies_spec (w := w) 6 41 12 (by decide) (by decide) (by decide) 1 ρ3 pos
    (by rw [hρ3, setR50_ne' (by decide), hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide)]; exact hz 12 (by decide))
  obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 41 (ρ3 41 + 1 * ρ3 6) := ⟨_, rfl⟩; rw [← hρ4] at s4
  have s5 := addCopies_spec (w := w) 1 42 12 (by decide) (by decide) (by decide) 1 ρ4 pos
    (by rw [hρ4, setR50_ne' (by decide), hρ3, setR50_ne' (by decide), hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide)]; exact hz 12 (by decide))
  obtain ⟨ρ5, hρ5⟩ : ∃ x, x = setR ρ4 42 (ρ4 42 + 1 * ρ4 1) := ⟨_, rfl⟩; rw [← hρ5] at s5
  have s6 := addCopies_spec (w := w) 2 43 12 (by decide) (by decide) (by decide) 1 ρ5 pos
    (by rw [hρ5, setR50_ne' (by decide), hρ4, setR50_ne' (by decide), hρ3, setR50_ne' (by decide), hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide)]; exact hz 12 (by decide))
  obtain ⟨ρ6, hρ6⟩ : ∃ x, x = setR ρ5 43 (ρ5 43 + 1 * ρ5 2) := ⟨_, rfl⟩; rw [← hρ6] at s6
  have s7 := addCopies_spec (w := w) 11 44 12 (by decide) (by decide) (by decide) 1 ρ6 pos
    (by rw [hρ6, setR50_ne' (by decide), hρ5, setR50_ne' (by decide), hρ4, setR50_ne' (by decide), hρ3, setR50_ne' (by decide), hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide)]; exact hz 12 (by decide))
  obtain ⟨ρ7, hρ7⟩ : ∃ x, x = setR ρ6 44 (ρ6 44 + 1 * ρ6 11) := ⟨_, rfl⟩; rw [← hρ7] at s7
  have s8 := addCopies_spec (w := w) 7 45 12 (by decide) (by decide) (by decide) 1 ρ7 pos
    (by rw [hρ7, setR50_ne' (by decide), hρ6, setR50_ne' (by decide), hρ5, setR50_ne' (by decide), hρ4, setR50_ne' (by decide), hρ3, setR50_ne' (by decide), hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide)]; exact hz 12 (by decide))
  obtain ⟨ρ8, hρ8⟩ : ∃ x, x = setR ρ7 45 (ρ7 45 + 1 * ρ7 7) := ⟨_, rfl⟩; rw [← hρ8] at s8
  have h1_4 : ρ1 4 = off + icNr W := by rw [hρ1, setR50_ne' (by decide), h4]
  have h2_5 : ρ2 5 = off + icCr W := by rw [hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide), h5]
  have h3_6 : ρ3 6 = off + icIr W := by rw [hρ3, setR50_ne' (by decide), hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide), h6]
  have h4_1 : ρ4 1 = W := by rw [hρ4, setR50_ne' (by decide), hρ3, setR50_ne' (by decide), hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide), h1]
  have h5_2 : ρ5 2 = W + 1 := by rw [hρ5, setR50_ne' (by decide), hρ4, setR50_ne' (by decide), hρ3, setR50_ne' (by decide), hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide), h2]
  have h6_11 : ρ6 11 = off + icData W := by rw [hρ6, setR50_ne' (by decide), hρ5, setR50_ne' (by decide), hρ4, setR50_ne' (by decide), hρ3, setR50_ne' (by decide), hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide), h11]
  have h7_7 : ρ7 7 = off + icO W := by rw [hρ7, setR50_ne' (by decide), hρ6, setR50_ne' (by decide), hρ5, setR50_ne' (by decide), hρ4, setR50_ne' (by decide), hρ3, setR50_ne' (by decide), hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide), h7]
  have h8_38 : ρ8 38 = off := by
    rw [hρ8, setR50_ne' (by decide), hρ7, setR50_ne' (by decide), hρ6, setR50_ne' (by decide), hρ5, setR50_ne' (by decide), hρ4, setR50_ne' (by decide), hρ3, setR50_ne' (by decide), hρ2, setR50_ne' (by decide), hρ1, setR_same, hz 38 (by decide), h3, Nat.zero_add, Nat.one_mul]
  have h8_39 : ρ8 39 = off + icNr W := by
    rw [hρ8, setR50_ne' (by decide), hρ7, setR50_ne' (by decide), hρ6, setR50_ne' (by decide), hρ5, setR50_ne' (by decide), hρ4, setR50_ne' (by decide), hρ3, setR50_ne' (by decide), hρ2, setR_same, h1_4, hρ1, setR50_ne' (by decide), hz 39 (by decide), Nat.zero_add, Nat.one_mul]
  have h8_40 : ρ8 40 = off + icCr W := by
    rw [hρ8, setR50_ne' (by decide), hρ7, setR50_ne' (by decide), hρ6, setR50_ne' (by decide), hρ5, setR50_ne' (by decide), hρ4, setR50_ne' (by decide), hρ3, setR_same, h2_5, hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide), hz 40 (by decide), Nat.zero_add, Nat.one_mul]
  have h8_41 : ρ8 41 = off + icIr W := by
    rw [hρ8, setR50_ne' (by decide), hρ7, setR50_ne' (by decide), hρ6, setR50_ne' (by decide), hρ5, setR50_ne' (by decide), hρ4, setR_same, h3_6, hρ3, setR50_ne' (by decide), hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide), hz 41 (by decide), Nat.zero_add, Nat.one_mul]
  have h8_42 : ρ8 42 = W := by
    rw [hρ8, setR50_ne' (by decide), hρ7, setR50_ne' (by decide), hρ6, setR50_ne' (by decide), hρ5, setR_same, h4_1, hρ4, setR50_ne' (by decide), hρ3, setR50_ne' (by decide), hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide), hz 42 (by decide), Nat.zero_add, Nat.one_mul]
  have h8_43 : ρ8 43 = W + 1 := by
    rw [hρ8, setR50_ne' (by decide), hρ7, setR50_ne' (by decide), hρ6, setR_same, h5_2, hρ5, setR50_ne' (by decide), hρ4, setR50_ne' (by decide), hρ3, setR50_ne' (by decide), hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide), hz 43 (by decide), Nat.zero_add, Nat.one_mul]
  have h8_44 : ρ8 44 = off + icData W := by
    rw [hρ8, setR50_ne' (by decide), hρ7, setR_same, h6_11, hρ6, setR50_ne' (by decide), hρ5, setR50_ne' (by decide), hρ4, setR50_ne' (by decide), hρ3, setR50_ne' (by decide), hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide), hz 44 (by decide), Nat.zero_add, Nat.one_mul]
  have h8_45 : ρ8 45 = off + icO W := by
    rw [hρ8, setR_same, h7_7, hρ7, setR50_ne' (by decide), hρ6, setR50_ne' (by decide), hρ5, setR50_ne' (by decide), hρ4, setR50_ne' (by decide), hρ3, setR50_ne' (by decide), hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide), hz 45 (by decide), Nat.zero_add, Nat.one_mul]
  obtain ⟨σ8, hσ8⟩ : ∃ f : Regs 37, ∀ i, f i = ρ8 (RMEmitGcdClean.shiftReg 12 37 i) := ⟨_, fun _ => rfl⟩
  have hσ8_z : ZeroLt 26 σ8 := fun i hi => by
    rw [hσ8]; dsimp [RMEmitGcdClean.shiftReg]
    rw [hρ8, setR50_ne' (by dsimp; omega), hρ7, setR50_ne' (by dsimp; omega), hρ6, setR50_ne' (by dsimp; omega),
        hρ5, setR50_ne' (by dsimp; omega), hρ4, setR50_ne' (by dsimp; omega), hρ3, setR50_ne' (by dsimp; omega),
        hρ2, setR50_ne' (by dsimp; omega), hρ1, setR50_ne' (by dsimp; omega)]
    exact hz ⟨12 + i.val, by omega⟩ (by dsimp; omega)
  have hσ8_hi : ∀ i : Fin 38, 34 ≤ i.val → σ8 i = 0 := fun i hi => by
    rw [hσ8]; dsimp [RMEmitGcdClean.shiftReg]
    rw [hρ8, setR50_ne' (by dsimp; omega), hρ7, setR50_ne' (by dsimp; omega), hρ6, setR50_ne' (by dsimp; omega),
        hρ5, setR50_ne' (by dsimp; omega), hρ4, setR50_ne' (by dsimp; omega), hρ3, setR50_ne' (by dsimp; omega),
        hρ2, setR50_ne' (by dsimp; omega), hρ1, setR50_ne' (by dsimp; omega)]
    exact hz ⟨12 + i.val, by omega⟩ (by dsimp; omega)
  have hσ8_26 : σ8 26 = off := by rw [hσ8]; exact h8_38
  have hσ8_27 : σ8 27 = off + icNr W := by rw [hσ8]; exact h8_39
  have hσ8_28 : σ8 28 = off + icCr W := by rw [hσ8]; exact h8_40
  have hσ8_29 : σ8 29 = off + icIr W := by rw [hσ8]; exact h8_41
  have hσ8_30 : σ8 30 = W := by rw [hσ8]; exact h8_42
  have hσ8_31 : σ8 31 = W + 1 := by rw [hσ8]; exact h8_43
  have hσ8_32 : σ8 32 = off + icData W := by rw [hσ8]; exact h8_44
  have hσ8_33 : σ8 33 = off + icO W := by rw [hσ8]; exact h8_45
  have s9' := emitCore37_spec (m := m) (w := w) σ8 pos hσ8_z
    (by rw [hσ8_30]; exact hWpos) (by rw [hσ8_31, hσ8_30])
    (hσ8_hi 34 (by decide)) (hσ8_hi 35 (by decide)) (hσ8_hi 36 (by decide)) (hσ8_hi 37 (by decide))
    (by rw [hσ8_26]; exact hofflt)
    (by rw [hσ8_27, hσ8_31]; exact hNrm)
    (by rw [hσ8_28, hσ8_31]; exact hCrm)
    (by rw [hσ8_29, hσ8_31]; exact hIrm)
    (by rw [hσ8_32, hσ8_30]; exact hDatam)
    (by rw [hσ8_33, hσ8_30, hσ8_31]; exact hOm)
    (by rw [hσ8_26, hσ8_27, hσ8_28, hσ8_29, hσ8_32, hσ8_33, hσ8_30, hσ8_31]; exact hCoreLay)
  rw [hσ8_26, hσ8_27, hσ8_28, hσ8_29, hσ8_30, hσ8_31, hσ8_32, hσ8_33] at s9'
  have s9 := RMEmitGcdClean.runs_shiftStmt_self (d := 12) s9' ρ8 (fun i => (hσ8 i).symm)
  have s10 := zeroReg_spec (w := w) 38 off ρ8 pos h8_38
  obtain ⟨ρ10, hρ10⟩ : ∃ x, x = setR ρ8 38 0 := ⟨_, rfl⟩; rw [← hρ10] at s10
  have s11 := zeroReg_spec (w := w) 39 (off + icNr W) ρ10 pos (by rw [hρ10, setR50_ne' (by decide), h8_39])
  obtain ⟨ρ11, hρ11⟩ : ∃ x, x = setR ρ10 39 0 := ⟨_, rfl⟩; rw [← hρ11] at s11
  have s12 := zeroReg_spec (w := w) 40 (off + icCr W) ρ11 pos (by rw [hρ11, setR50_ne' (by decide), hρ10, setR50_ne' (by decide), h8_40])
  obtain ⟨ρ12, hρ12⟩ : ∃ x, x = setR ρ11 40 0 := ⟨_, rfl⟩; rw [← hρ12] at s12
  have s13 := zeroReg_spec (w := w) 41 (off + icIr W) ρ12 pos (by rw [hρ12, setR50_ne' (by decide), hρ11, setR50_ne' (by decide), hρ10, setR50_ne' (by decide), h8_41])
  obtain ⟨ρ13, hρ13⟩ : ∃ x, x = setR ρ12 41 0 := ⟨_, rfl⟩; rw [← hρ13] at s13
  have s14 := zeroReg_spec (w := w) 42 W ρ13 pos (by rw [hρ13, setR50_ne' (by decide), hρ12, setR50_ne' (by decide), hρ11, setR50_ne' (by decide), hρ10, setR50_ne' (by decide), h8_42])
  obtain ⟨ρ14, hρ14⟩ : ∃ x, x = setR ρ13 42 0 := ⟨_, rfl⟩; rw [← hρ14] at s14
  have s15 := zeroReg_spec (w := w) 43 (W + 1) ρ14 pos (by rw [hρ14, setR50_ne' (by decide), hρ13, setR50_ne' (by decide), hρ12, setR50_ne' (by decide), hρ11, setR50_ne' (by decide), hρ10, setR50_ne' (by decide), h8_43])
  obtain ⟨ρ15, hρ15⟩ : ∃ x, x = setR ρ14 43 0 := ⟨_, rfl⟩; rw [← hρ15] at s15
  have s16 := zeroReg_spec (w := w) 44 (off + icData W) ρ15 pos (by rw [hρ15, setR50_ne' (by decide), hρ14, setR50_ne' (by decide), hρ13, setR50_ne' (by decide), hρ12, setR50_ne' (by decide), hρ11, setR50_ne' (by decide), hρ10, setR50_ne' (by decide), h8_44])
  obtain ⟨ρ16, hρ16⟩ : ∃ x, x = setR ρ15 44 0 := ⟨_, rfl⟩; rw [← hρ16] at s16
  have s17 := zeroReg_spec (w := w) 45 (off + icO W) ρ16 pos (by rw [hρ16, setR50_ne' (by decide), hρ15, setR50_ne' (by decide), hρ14, setR50_ne' (by decide), hρ13, setR50_ne' (by decide), hρ12, setR50_ne' (by decide), hρ11, setR50_ne' (by decide), hρ10, setR50_ne' (by decide), h8_45])
  obtain ⟨ρ17, hρ17⟩ : ∃ x, x = setR ρ16 45 0 := ⟨_, rfl⟩; rw [← hρ17] at s17
  have hρ17_eq : ρ17 = ρ := by
    clear s1 s2 s3 s4 s5 s6 s7 s8 s9' s9 s10 s11 s12 s13 s14 s15 s16 s17
    funext i
    have hcases : i.val = 38 ∨ i.val = 39 ∨ i.val = 40 ∨ i.val = 41 ∨ i.val = 42 ∨ i.val = 43 ∨ i.val = 44 ∨ i.val = 45 ∨
        (i.val ≠ 38 ∧ i.val ≠ 39 ∧ i.val ≠ 40 ∧ i.val ≠ 41 ∧ i.val ≠ 42 ∧ i.val ≠ 43 ∧ i.val ≠ 44 ∧ i.val ≠ 45) := by
      clear hρ1 hρ2 hρ3 hρ4 hρ5 hρ6 hρ7 hρ8 hρ10 hρ11 hρ12 hρ13 hρ14 hρ15 hρ16 hρ17
      omega
    rcases hcases with h | h | h | h | h | h | h | h | ⟨a, b, c, d, e, f, g, k⟩
    · have : i = 38 := Fin.ext h; subst this
      rw [hρ17, setR50_ne' (by decide), hρ16, setR50_ne' (by decide), hρ15, setR50_ne' (by decide), hρ14, setR50_ne' (by decide), hρ13, setR50_ne' (by decide), hρ12, setR50_ne' (by decide), hρ11, setR50_ne' (by decide), hρ10, setR_same, hz 38 (by decide)]
    · have : i = 39 := Fin.ext h; subst this
      rw [hρ17, setR50_ne' (by decide), hρ16, setR50_ne' (by decide), hρ15, setR50_ne' (by decide), hρ14, setR50_ne' (by decide), hρ13, setR50_ne' (by decide), hρ12, setR50_ne' (by decide), hρ11, setR_same, hz 39 (by decide)]
    · have : i = 40 := Fin.ext h; subst this
      rw [hρ17, setR50_ne' (by decide), hρ16, setR50_ne' (by decide), hρ15, setR50_ne' (by decide), hρ14, setR50_ne' (by decide), hρ13, setR50_ne' (by decide), hρ12, setR_same, hz 40 (by decide)]
    · have : i = 41 := Fin.ext h; subst this
      rw [hρ17, setR50_ne' (by decide), hρ16, setR50_ne' (by decide), hρ15, setR50_ne' (by decide), hρ14, setR50_ne' (by decide), hρ13, setR_same, hz 41 (by decide)]
    · have : i = 42 := Fin.ext h; subst this
      rw [hρ17, setR50_ne' (by decide), hρ16, setR50_ne' (by decide), hρ15, setR50_ne' (by decide), hρ14, setR_same, hz 42 (by decide)]
    · have : i = 43 := Fin.ext h; subst this
      rw [hρ17, setR50_ne' (by decide), hρ16, setR50_ne' (by decide), hρ15, setR_same, hz 43 (by decide)]
    · have : i = 44 := Fin.ext h; subst this
      rw [hρ17, setR50_ne' (by decide), hρ16, setR_same, hz 44 (by decide)]
    · have : i = 45 := Fin.ext h; subst this
      rw [hρ17, setR_same, hz 45 (by decide)]
    · rw [hρ17, setR50_ne' k, hρ16, setR50_ne' g, hρ15, setR50_ne' f, hρ14, setR50_ne' e,
          hρ13, setR50_ne' d, hρ12, setR50_ne' c, hρ11, setR50_ne' b, hρ10, setR50_ne' a,
          hρ8, setR50_ne' k, hρ7, setR50_ne' g, hρ6, setR50_ne' f, hρ5, setR50_ne' e,
          hρ4, setR50_ne' d, hρ3, setR50_ne' c, hρ2, setR50_ne' b, hρ1, setR50_ne' a]
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6
    (runs_seq s7 (runs_seq s8 (runs_seq s9 (runs_seq s10 (runs_seq s11 (runs_seq s12
    (runs_seq s13 (runs_seq s14 (runs_seq s15 (runs_seq s16 s17)))))))))))))))
  simp only [List.nil_append, List.append_nil, hρ17_eq] at hseq
  rw [show off = off + 0 from (Nat.add_zero off).symm] at hseq
  refine runs_mono ?_ hseq
  rw [h3, h1_4, h2_5, h3_6, h4_1, h5_2, h6_11, h7_7]
  have h1 := emitCoreIC49_cost_le m W off (off + icNr W) (off + icCr W) (off + icIr W) (off + icData W) (off + icO W)
    (W * ((W + 1) * (37248 * m + 6332) + 30100 * m + 16900) + (W + 1) * (1200 * m + 200) + 7200 * m + 4800)
    hoff_le hNr_le hCr_le hIr_le hW_le hW1_le hXb_le hO_le
  have h2 := coreCost_le_cubic W m
  have hfin : ∀ X : Nat, X + 7200 * m + 4800 + 220 * m + 120 = X + 7420 * m + 4920 := fun _ => by omega
  exact Nat.le_trans h1 (Nat.le_trans (by
    have := hfin (W * ((W + 1) * (37248 * m + 6332) + 30100 * m + 16900) + (W + 1) * (1200 * m + 200))
    simpa only [Nat.add_assoc] using Nat.le_of_eq this) h2)

/-- Full state-preserving emitter for `(mulLICRegNA j W).map (shiftAG off)` (and hence
    `(ctrlUICRegNA j W).map (embedRange off m h)`) from `ICFrame j W off ρ` in `Stmt 49`. -/
def emitMulLICRegNA49 : Stmt 49 :=
  .seq (emitSetupICRegNA49 false)
  (.seq emitCoreIC49
        (emitSetupICRegNA49 true))

theorem emitMulLICRegNA49_spec {m : Nat} {w : List OutSym}
    (j W off : Nat) (ρ : Regs 49) (pos : Nat)
    (hF : ICFrame j W off ρ) (hz : ZeroFrom 12 ρ)
    (hWpos : 1 ≤ W) (hj : j ≤ jBudget W) (hm : off + (W + kIC W + 1) ≤ m) :
    Runs w emitMulLICRegNA49 ρ pos ρ pos
      ((W + 1) * ((W + 1) * ((W + 1) * (730000 * m + 296000))) + 27000 * m + 19000)
      (encodeQuantumGates ((ctrlUICRegNA j W).map (embedRange off m hm))) := by
  have s1 := emitSetupICRegNA49_spec (m := m) (w := w) false j W off ρ pos hF hz hWpos hj hm
  have s2 := emitCoreIC49_spec (m := m) (w := w) j W off ρ pos hF hz hWpos hj hm
  have s3 := emitSetupICRegNA49_spec (m := m) (w := w) true j W off ρ pos hF hz hWpos hj hm
  simp only [Bool.false_eq_true, ↓reduceIte] at s1 s3
  have hseq := runs_seq s1 (runs_seq s2 s3)
  simp only [← encodeQuantumGates_compile_append, ← List.append_assoc] at hseq
  rw [← shiftAG_mulLICRegNA, ← shiftAG_compile off (W + kIC W + 1) m hm (mulLICRegNA j W) (mulLICRegNA_touch j W hj)] at hseq
  have hsum : (W + 1) * ((W + 1) * ((W + 1) * (330000 * m + 136000))) +
      (W + 1) * ((W + 1) * ((W + 1) * (70000 * m + 24000))) +
      (W + 1) * ((W + 1) * ((W + 1) * (330000 * m + 136000))) =
      (W + 1) * ((W + 1) * ((W + 1) * (730000 * m + 296000))) := by
    rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add]
    exact congrArg ((W + 1) * ·) (congrArg ((W + 1) * ·) (congrArg ((W + 1) * ·) (by omega)))
  have hcomb : ∀ a b c R : Nat, a + b + c = R →
      a + 9400 * m + 6800 + (b + 7500 * m + 5000 + (c + 9400 * m + 6800)) ≤ R + 27000 * m + 19000 := by
    intros; omega
  exact runs_mono (hcomb _ _ _ _ hsum) hseq

/-! ## Part 5b: Address loader `loadICAddrs49`, cleanup `zeroICAddrs49`, and `emitCtrlUICRegNA49` -/

private theorem mulOutSize_closed_w (W : Nat) :
    mulOutSize (W + 1) W = (W + 1) + W * (13 * (W + 1) + 4) := by
  unfold mulOutSize stepSize modaddSize
  congr 1; congr 1; omega

private theorem icAb_closed (W : Nat) :
    icAb W = 1 + 5 * (W + 1) + W + mulOutSize (W + 1) W := by
  unfold icAb kW coreWork; omega

private theorem icPow_closed (W : Nat) :
    icPow W = icAb W + W := by
  unfold icPow icAb; omega

private theorem icInv_closed (W : Nat) :
    icInv W = icPow W + (W + 1) + (2 * (W + 1) + 2) * mulOutSize (W + 1) W := by
  unfold icInv icPow powSize jBudget
  have h1 : mulOutSize (W + 1) W + (2 * (W + 1) + 1) * mulOutSize (W + 1) W =
      (2 * (W + 1) + 2) * mulOutSize (W + 1) W := by
    rw [show 2 * (W + 1) + 2 = 1 + (2 * (W + 1) + 1) by omega, Nat.add_mul 1, Nat.one_mul]
  rw [Nat.add_assoc (W + 1), h1]; omega

private theorem invSize_closed (W : Nat) :
    invSize W = 8 * (W + 1) + 2 + 2 * (W + 1) * euSize W := by
  unfold invSize invOutOff invLoopOff invStateSize invSteps geqSize; omega

private theorem icData_closed (W : Nat) :
    icData W = icInv W + invSize W := by
  unfold icData icInv kIC; omega

private theorem ic_aux_le_m (W off m : Nat) (hWpos : 1 ≤ W) (hm : off + (W + kIC W + 1) ≤ m) :
    W + 1 ≤ m ∧
    mulOutSize (W + 1) W ≤ m ∧
    euSize W ≤ m ∧
    off + icNr W ≤ m ∧
    off + icCr W ≤ m ∧
    off + icIr W ≤ m ∧
    off + icO W ≤ m ∧
    off + icAb W ≤ m ∧
    off + icPow W ≤ m ∧
    off + icInv W ≤ m ∧
    off + icData W ≤ m := by
  have h1 : mulOutSize (W + 1) W ≤ kW W := by unfold kW coreWork; omega
  have h2 : euSize W ≤ invSize W := by
    rw [invSize_closed]
    have : 1 * euSize W ≤ 2 * (W + 1) * euSize W := Nat.mul_le_mul_right _ (by omega)
    omega
  have h3 : kW W ≤ kIC W := by unfold kIC; omega
  have h4 : invSize W ≤ kIC W := by unfold kIC; omega
  unfold icNr icCr icIr icO icAb icPow icInv icData
  unfold kIC kW coreWork at hm ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Part 1 of `loadICAddrs49`: load `2 = W+1`, `4 = off+icNr W`, `5 = off+icCr W`,
    `6 = off+icIr W`, `7 = off+icO W`. -/
private def loadICPart1_49 : Stmt 49 :=
  .seq (addLin 1 2 16 1 1)
  (.seq (addLin 3 4 16 1 1)
  (.seq (addCopies 4 5 16 1)
  (.seq (addCopies 2 5 16 1)
  (.seq (addCopies 5 6 16 1)
  (.seq (addCopies 2 6 16 1)
  (.seq (addCopies 6 7 16 1)
        (addCopies 2 7 16 1)))))))

private theorem loadICPart1_49_spec {m : Nat} {w : List OutSym}
    (j W off : Nat) (ρ : Regs 49) (pos : Nat)
    (h0 : ρ 0 = j) (h1 : ρ 1 = W) (h2 : ρ 2 = 0) (h3 : ρ 3 = off) (hz : ZeroFrom 4 ρ)
    (hWpos : 1 ≤ W) (hm : off + (W + kIC W + 1) ≤ m) :
    ∃ ρ1 : Regs 49,
      ρ1 0 = j ∧ ρ1 1 = W ∧ ρ1 2 = W + 1 ∧ ρ1 3 = off ∧
      ρ1 4 = off + icNr W ∧ ρ1 5 = off + icCr W ∧ ρ1 6 = off + icIr W ∧ ρ1 7 = off + icO W ∧
      ZeroFrom 8 ρ1 ∧
      Runs w loadICPart1_49 ρ pos ρ1 pos (200 * m + 120) [] := by
  have ⟨hW1_le, _, _, hNr_le, hCr_le, hIr_le, _, _, _, _, _⟩ := ic_aux_le_m W off m hWpos hm
  have hoff_le : off ≤ m := by omega
  have hW_le : W ≤ m := by omega
  have s1 := addLin_spec (w := w) (k := 49) 1 2 16 (by decide) (by decide) (by decide) 1 1 ρ pos (hz 16 (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 2 (ρ 2 + 1 * ρ 1 + 1) := ⟨_, rfl⟩; rw [← hρ1] at s1
  have s2 := addLin_spec (w := w) (k := 49) 3 4 16 (by decide) (by decide) (by decide) 1 1 ρ1 pos
    (by rw [hρ1, setR50_ne' (by decide), hz 16 (by decide)])
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 4 (ρ1 4 + 1 * ρ1 3 + 1) := ⟨_, rfl⟩; rw [← hρ2] at s2
  have s3 := addCopies_spec (w := w) (k := 49) 4 5 16 (by decide) (by decide) (by decide) 1 ρ2 pos
    (by rw [hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide), hz 16 (by decide)])
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 5 (ρ2 5 + 1 * ρ2 4) := ⟨_, rfl⟩; rw [← hρ3] at s3
  have s4 := addCopies_spec (w := w) (k := 49) 2 5 16 (by decide) (by decide) (by decide) 1 ρ3 pos
    (by rw [hρ3, setR50_ne' (by decide), hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide), hz 16 (by decide)])
  obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 5 (ρ3 5 + 1 * ρ3 2) := ⟨_, rfl⟩; rw [← hρ4] at s4
  have s5 := addCopies_spec (w := w) (k := 49) 5 6 16 (by decide) (by decide) (by decide) 1 ρ4 pos
    (by rw [hρ4, setR50_ne' (by decide), hρ3, setR50_ne' (by decide), hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide), hz 16 (by decide)])
  obtain ⟨ρ5, hρ5⟩ : ∃ x, x = setR ρ4 6 (ρ4 6 + 1 * ρ4 5) := ⟨_, rfl⟩; rw [← hρ5] at s5
  have s6 := addCopies_spec (w := w) (k := 49) 2 6 16 (by decide) (by decide) (by decide) 1 ρ5 pos
    (by rw [hρ5, setR50_ne' (by decide), hρ4, setR50_ne' (by decide), hρ3, setR50_ne' (by decide), hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide), hz 16 (by decide)])
  obtain ⟨ρ6, hρ6⟩ : ∃ x, x = setR ρ5 6 (ρ5 6 + 1 * ρ5 2) := ⟨_, rfl⟩; rw [← hρ6] at s6
  have s7 := addCopies_spec (w := w) (k := 49) 6 7 16 (by decide) (by decide) (by decide) 1 ρ6 pos
    (by rw [hρ6, setR50_ne' (by decide), hρ5, setR50_ne' (by decide), hρ4, setR50_ne' (by decide), hρ3, setR50_ne' (by decide), hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide), hz 16 (by decide)])
  obtain ⟨ρ7, hρ7⟩ : ∃ x, x = setR ρ6 7 (ρ6 7 + 1 * ρ6 6) := ⟨_, rfl⟩; rw [← hρ7] at s7
  have s8 := addCopies_spec (w := w) (k := 49) 2 7 16 (by decide) (by decide) (by decide) 1 ρ7 pos
    (by rw [hρ7, setR50_ne' (by decide), hρ6, setR50_ne' (by decide), hρ5, setR50_ne' (by decide), hρ4, setR50_ne' (by decide), hρ3, setR50_ne' (by decide), hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide), hz 16 (by decide)])
  obtain ⟨ρ8, hρ8⟩ : ∃ x, x = setR ρ7 7 (ρ7 7 + 1 * ρ7 2) := ⟨_, rfl⟩; rw [← hρ8] at s8
  have h1_2 : ρ1 2 = W + 1 := by rw [hρ1, setR_same, h2, h1]; omega
  have h1_3 : ρ1 3 = off := by rw [hρ1, setR50_ne' (by decide), h3]
  have h2_2 : ρ2 2 = W + 1 := by rw [hρ2, setR50_ne' (by decide), h1_2]
  have h2_4 : ρ2 4 = off + icNr W := by rw [hρ2, setR_same, h1_3, hρ1, setR50_ne' (by decide), hz 4 (by decide)]; unfold icNr; omega
  have h3_2 : ρ3 2 = W + 1 := by rw [hρ3, setR50_ne' (by decide), h2_2]
  have h3_5 : ρ3 5 = off + 1 := by rw [hρ3, setR_same, h2_4, hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide), hz 5 (by decide)]; unfold icNr; omega
  have h4_2 : ρ4 2 = W + 1 := by rw [hρ4, setR50_ne' (by decide), h3_2]
  have h4_5 : ρ4 5 = off + icCr W := by rw [hρ4, setR_same, h3_5, h3_2]; unfold icCr; omega
  have h5_2 : ρ5 2 = W + 1 := by rw [hρ5, setR50_ne' (by decide), h4_2]
  have h5_6 : ρ5 6 = off + icCr W := by rw [hρ5, setR_same, h4_5, hρ4, setR50_ne' (by decide), hρ3, setR50_ne' (by decide), hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide), hz 6 (by decide)]; omega
  have h6_2 : ρ6 2 = W + 1 := by rw [hρ6, setR50_ne' (by decide), h5_2]
  have h6_6 : ρ6 6 = off + icIr W := by rw [hρ6, setR_same, h5_6, h5_2]; unfold icIr icCr; omega
  have h7_2 : ρ7 2 = W + 1 := by rw [hρ7, setR50_ne' (by decide), h6_2]
  have h7_7 : ρ7 7 = off + icIr W := by rw [hρ7, setR_same, h6_6, hρ6, setR50_ne' (by decide), hρ5, setR50_ne' (by decide), hρ4, setR50_ne' (by decide), hρ3, setR50_ne' (by decide), hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide), hz 7 (by decide)]; omega
  have h8_0 : ρ8 0 = j := by rw [hρ8, setR50_ne' (by decide), hρ7, setR50_ne' (by decide), hρ6, setR50_ne' (by decide), hρ5, setR50_ne' (by decide), hρ4, setR50_ne' (by decide), hρ3, setR50_ne' (by decide), hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide), h0]
  have h8_1 : ρ8 1 = W := by rw [hρ8, setR50_ne' (by decide), hρ7, setR50_ne' (by decide), hρ6, setR50_ne' (by decide), hρ5, setR50_ne' (by decide), hρ4, setR50_ne' (by decide), hρ3, setR50_ne' (by decide), hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide), h1]
  have h8_2 : ρ8 2 = W + 1 := by rw [hρ8, setR50_ne' (by decide), h7_2]
  have h8_3 : ρ8 3 = off := by rw [hρ8, setR50_ne' (by decide), hρ7, setR50_ne' (by decide), hρ6, setR50_ne' (by decide), hρ5, setR50_ne' (by decide), hρ4, setR50_ne' (by decide), hρ3, setR50_ne' (by decide), hρ2, setR50_ne' (by decide), h1_3]
  have h8_4 : ρ8 4 = off + icNr W := by rw [hρ8, setR50_ne' (by decide), hρ7, setR50_ne' (by decide), hρ6, setR50_ne' (by decide), hρ5, setR50_ne' (by decide), hρ4, setR50_ne' (by decide), hρ3, setR50_ne' (by decide), h2_4]
  have h8_5 : ρ8 5 = off + icCr W := by rw [hρ8, setR50_ne' (by decide), hρ7, setR50_ne' (by decide), hρ6, setR50_ne' (by decide), hρ5, setR50_ne' (by decide), h4_5]
  have h8_6 : ρ8 6 = off + icIr W := by rw [hρ8, setR50_ne' (by decide), hρ7, setR50_ne' (by decide), h6_6]
  have h8_7 : ρ8 7 = off + icO W := by rw [hρ8, setR_same, h7_7, h7_2]; unfold icO icIr; omega
  have h8_z : ZeroFrom 8 ρ8 := fun i hi => by
    rw [hρ8, setR50_ne' (by omega), hρ7, setR50_ne' (by omega), hρ6, setR50_ne' (by omega),
        hρ5, setR50_ne' (by omega), hρ4, setR50_ne' (by omega), hρ3, setR50_ne' (by omega),
        hρ2, setR50_ne' (by omega), hρ1, setR50_ne' (by omega)]
    exact hz i (by omega)
  refine ⟨ρ8, h8_0, h8_1, h8_2, h8_3, h8_4, h8_5, h8_6, h8_7, h8_z, ?_⟩
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6 (runs_seq s7 s8))))))
  simp only [List.nil_append] at hseq
  refine runs_mono ?_ hseq
  rw [h1, h1_3, h2_4, h3_2, h4_5, h5_2, h6_6, h7_2]
  omega

/-- Part 2 of `loadICAddrs49`: load `8 = off+icAb W`, `9 = off+icPow W`, `10 = off+icInv W`. -/
private def loadICPart2_49 : Stmt 49 :=
  .seq (addLin 2 14 16 13 4)
  (.seq (addCopies 2 12 16 1)
  (.seq (addCopies 1 13 16 1)
  (.seq (addMulLoop 13 14 12 16 1)
  (.seq (zeroReg 14)
  (.seq (addCopies 4 8 16 1)
  (.seq (addCopies 2 8 16 5)
  (.seq (addCopies 1 8 16 1)
  (.seq (addCopies 12 8 16 1)
  (.seq (addCopies 8 9 16 1)
  (.seq (addCopies 1 9 16 1)
  (.seq (addCopies 9 10 16 1)
  (.seq (addCopies 2 10 16 1)
  (.seq (addLin 2 13 16 2 2)
  (.seq (addMulLoop 13 12 10 16 1)
        (zeroReg 12)))))))))))))))

private theorem loadICPart2_49_cost_le (m W Nr Ab Pow M : Nat)
    (hW1 : W + 1 ≤ m) (hNr : Nr ≤ m) (hAb : Ab ≤ m) (hPow : Pow ≤ m) (hM : M ≤ m) :
    13 * (16 * (W + 1) + 10) + 2 * 4 + 2 +
    (1 * (16 * (W + 1) + 10) + 1 +
    (1 * (16 * W + 10) + 1 +
    (W * (1 * (16 * (13 * (W + 1) + 4) + 10) + 10) + 2 +
    (6 * (13 * (W + 1) + 4) + 2 +
    (1 * (16 * Nr + 10) + 1 +
    (5 * (16 * (W + 1) + 10) + 1 +
    (1 * (16 * W + 10) + 1 +
    (1 * (16 * M + 10) + 1 +
    (1 * (16 * Ab + 10) + 1 +
    (1 * (16 * W + 10) + 1 +
    (1 * (16 * Pow + 10) + 1 +
    (1 * (16 * (W + 1) + 10) + 1 +
    (2 * (16 * (W + 1) + 10) + 2 * 2 + 2 +
    ((2 * (W + 1) + 2) * (1 * (16 * M + 10) + 10) + 2 +
    (6 * M + 2))))))))))))))) ≤
    (W + 1) * (208 * (W + 1) + 64 * m + 164) + 600 * m + 350 := by
  have hmul1 : W * (1 * (16 * (13 * (W + 1) + 4) + 10) + 10) ≤ (W + 1) * (208 * (W + 1) + 84) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hmul2 : (2 * (W + 1) + 2) * (1 * (16 * M + 10) + 10) ≤ (W + 1) * (64 * m + 80) := by
    have h1 : 2 * (W + 1) + 2 ≤ 4 * (W + 1) := by omega
    have h2 : 1 * (16 * M + 10) + 10 ≤ 16 * m + 20 := by omega
    calc (2 * (W + 1) + 2) * (1 * (16 * M + 10) + 10)
      _ ≤ (4 * (W + 1)) * (16 * m + 20) := Nat.mul_le_mul h1 h2
      _ = (W + 1) * (64 * m + 80) := by
          rw [Nat.mul_comm 4 (W + 1), Nat.mul_assoc]; congr 1; omega
  have hsum : (W + 1) * (208 * (W + 1) + 84) + (W + 1) * (64 * m + 80) =
      (W + 1) * (208 * (W + 1) + 64 * m + 164) := by
    rw [← Nat.mul_add]; congr 1; omega
  have hlin : ∀ A B R1 R2 R : Nat, A ≤ R1 → B ≤ R2 → R1 + R2 = R →
      13 * (16 * (W + 1) + 10) + 2 * 4 + 2 +
      (1 * (16 * (W + 1) + 10) + 1 +
      (1 * (16 * W + 10) + 1 +
      (A + 2 +
      (6 * (13 * (W + 1) + 4) + 2 +
      (1 * (16 * Nr + 10) + 1 +
      (5 * (16 * (W + 1) + 10) + 1 +
      (1 * (16 * W + 10) + 1 +
      (1 * (16 * M + 10) + 1 +
      (1 * (16 * Ab + 10) + 1 +
      (1 * (16 * W + 10) + 1 +
      (1 * (16 * Pow + 10) + 1 +
      (1 * (16 * (W + 1) + 10) + 1 +
      (2 * (16 * (W + 1) + 10) + 2 * 2 + 2 +
      (B + 2 + (6 * M + 2))))))))))))))) ≤ R + 600 * m + 350 := fun _ _ _ _ _ _ _ _ => by clear hmul1 hmul2 hsum; omega
  exact hlin _ _ _ _ _ hmul1 hmul2 hsum

private theorem loadICPart2_49_spec {m : Nat} {w : List OutSym}
    (j W off : Nat) (ρ : Regs 49) (pos : Nat)
    (h0 : ρ 0 = j) (h1 : ρ 1 = W) (h2 : ρ 2 = W + 1) (h3 : ρ 3 = off)
    (h4 : ρ 4 = off + icNr W) (h5 : ρ 5 = off + icCr W)
    (h6 : ρ 6 = off + icIr W) (h7 : ρ 7 = off + icO W) (hz : ZeroFrom 8 ρ)
    (hWpos : 1 ≤ W) (hm : off + (W + kIC W + 1) ≤ m) :
    ∃ ρ1 : Regs 49,
      ρ1 0 = j ∧ ρ1 1 = W ∧ ρ1 2 = W + 1 ∧ ρ1 3 = off ∧
      ρ1 4 = off + icNr W ∧ ρ1 5 = off + icCr W ∧ ρ1 6 = off + icIr W ∧ ρ1 7 = off + icO W ∧
      ρ1 8 = off + icAb W ∧ ρ1 9 = off + icPow W ∧ ρ1 10 = off + icInv W ∧
      ZeroFrom 11 ρ1 ∧
      Runs w loadICPart2_49 ρ pos ρ1 pos
        ((W + 1) * (208 * (W + 1) + 64 * m + 164) + 600 * m + 350) [] := by
  have ⟨hW1_le, hM_le, _, hNr_le, _, _, _, hAb_le, hPow_le, _, _⟩ := ic_aux_le_m W off m hWpos hm
  have s1 := addLin_spec (w := w) (k := 49) 2 14 16 (by decide) (by decide) (by decide) 13 4 ρ pos (hz 16 (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 14 (ρ 14 + 13 * ρ 2 + 4) := ⟨_, rfl⟩; rw [← hρ1] at s1
  have s2 := addCopies_spec (w := w) (k := 49) 2 12 16 (by decide) (by decide) (by decide) 1 ρ1 pos
    (by rw [hρ1, setR50_ne' (by decide), hz 16 (by decide)])
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 12 (ρ1 12 + 1 * ρ1 2) := ⟨_, rfl⟩; rw [← hρ2] at s2
  have s3 := addCopies_spec (w := w) (k := 49) 1 13 16 (by decide) (by decide) (by decide) 1 ρ2 pos
    (by rw [hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide), hz 16 (by decide)])
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 13 (ρ2 13 + 1 * ρ2 1) := ⟨_, rfl⟩; rw [← hρ3] at s3
  have h1_2 : ρ1 2 = W + 1 := by rw [hρ1, setR50_ne' (by decide), h2]
  have h2_1 : ρ2 1 = W := by rw [hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide), h1]
  have h3_13 : ρ3 13 = W := by rw [hρ3, setR_same, h2_1, hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide), hz 13 (by decide)]; omega
  have h3_14 : ρ3 14 = 13 * (W + 1) + 4 := by rw [hρ3, setR50_ne' (by decide), hρ2, setR50_ne' (by decide), hρ1, setR_same, hz 14 (by decide), h2]; omega
  have h3_12 : ρ3 12 = W + 1 := by rw [hρ3, setR50_ne' (by decide), hρ2, setR_same, h1_2, hρ1, setR50_ne' (by decide), hz 12 (by decide)]; omega
  have s4 := addMulLoop_spec (w := w) (k := 49) 13 14 12 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 1 W ρ3 pos h3_13
    (by rw [hρ3, setR50_ne' (by decide), hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide), hz 16 (by decide)])
  obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR (setR ρ3 13 0) 12 (ρ3 12 + 1 * W * ρ3 14) := ⟨_, rfl⟩; rw [← hρ4] at s4
  have h4_12 : ρ4 12 = mulOutSize (W + 1) W := by
    rw [hρ4, setR_same, h3_12, h3_14, mulOutSize_closed_w, Nat.one_mul]
  have h4_14 : ρ4 14 = 13 * (W + 1) + 4 := by rw [hρ4, setR50_ne' (by decide), setR50_ne' (by decide), h3_14]
  have s5 := zeroReg_spec (w := w) 14 (13 * (W + 1) + 4) ρ4 pos h4_14
  obtain ⟨ρ5, hρ5⟩ : ∃ x, x = setR ρ4 14 0 := ⟨_, rfl⟩; rw [← hρ5] at s5
  have h5_0 : ρ5 0 = j := by rw [hρ5, setR50_ne' (by decide), hρ4, setR50_ne' (by decide), setR50_ne' (by decide), hρ3, setR50_ne' (by decide), hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide), h0]
  have h5_1 : ρ5 1 = W := by rw [hρ5, setR50_ne' (by decide), hρ4, setR50_ne' (by decide), setR50_ne' (by decide), hρ3, setR50_ne' (by decide), hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide), h1]
  have h5_2 : ρ5 2 = W + 1 := by rw [hρ5, setR50_ne' (by decide), hρ4, setR50_ne' (by decide), setR50_ne' (by decide), hρ3, setR50_ne' (by decide), hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide), h2]
  have h5_3 : ρ5 3 = off := by rw [hρ5, setR50_ne' (by decide), hρ4, setR50_ne' (by decide), setR50_ne' (by decide), hρ3, setR50_ne' (by decide), hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide), h3]
  have h5_4 : ρ5 4 = off + icNr W := by rw [hρ5, setR50_ne' (by decide), hρ4, setR50_ne' (by decide), setR50_ne' (by decide), hρ3, setR50_ne' (by decide), hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide), h4]
  have h5_5 : ρ5 5 = off + icCr W := by rw [hρ5, setR50_ne' (by decide), hρ4, setR50_ne' (by decide), setR50_ne' (by decide), hρ3, setR50_ne' (by decide), hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide), h5]
  have h5_6 : ρ5 6 = off + icIr W := by rw [hρ5, setR50_ne' (by decide), hρ4, setR50_ne' (by decide), setR50_ne' (by decide), hρ3, setR50_ne' (by decide), hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide), h6]
  have h5_7 : ρ5 7 = off + icO W := by rw [hρ5, setR50_ne' (by decide), hρ4, setR50_ne' (by decide), setR50_ne' (by decide), hρ3, setR50_ne' (by decide), hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide), h7]
  have h5_12 : ρ5 12 = mulOutSize (W + 1) W := by rw [hρ5, setR50_ne' (by decide), h4_12]
  have h5_z : ∀ i : Fin 50, 8 ≤ i.val → i.val ≠ 12 → ρ5 i = 0 := fun i hi h12 => by
    by_cases h14 : i.val = 14
    · have : i = 14 := Fin.ext h14; subst this; rw [hρ5, setR_same]
    · by_cases h13 : i.val = 13
      · have : i = 13 := Fin.ext h13; subst this; rw [hρ5, setR50_ne' (by decide), hρ4, setR50_ne' (by decide), setR_same]
      · rw [hρ5, setR50_ne' h14, hρ4, setR50_ne' h12, setR50_ne' h13,
            hρ3, setR50_ne' h13, hρ2, setR50_ne' h12, hρ1, setR50_ne' h14]
        exact hz i hi
  have s6 := addCopies_spec (w := w) (k := 49) 4 8 16 (by decide) (by decide) (by decide) 1 ρ5 pos (h5_z 16 (by decide) (by decide))
  obtain ⟨ρ6, hρ6⟩ : ∃ x, x = setR ρ5 8 (ρ5 8 + 1 * ρ5 4) := ⟨_, rfl⟩; rw [← hρ6] at s6
  have s7 := addCopies_spec (w := w) (k := 49) 2 8 16 (by decide) (by decide) (by decide) 5 ρ6 pos
    (by rw [hρ6, setR50_ne' (by decide), h5_z 16 (by decide) (by decide)])
  obtain ⟨ρ7, hρ7⟩ : ∃ x, x = setR ρ6 8 (ρ6 8 + 5 * ρ6 2) := ⟨_, rfl⟩; rw [← hρ7] at s7
  have s8 := addCopies_spec (w := w) (k := 49) 1 8 16 (by decide) (by decide) (by decide) 1 ρ7 pos
    (by rw [hρ7, setR50_ne' (by decide), hρ6, setR50_ne' (by decide), h5_z 16 (by decide) (by decide)])
  obtain ⟨ρ8, hρ8⟩ : ∃ x, x = setR ρ7 8 (ρ7 8 + 1 * ρ7 1) := ⟨_, rfl⟩; rw [← hρ8] at s8
  have s9 := addCopies_spec (w := w) (k := 49) 12 8 16 (by decide) (by decide) (by decide) 1 ρ8 pos
    (by rw [hρ8, setR50_ne' (by decide), hρ7, setR50_ne' (by decide), hρ6, setR50_ne' (by decide), h5_z 16 (by decide) (by decide)])
  obtain ⟨ρ9, hρ9⟩ : ∃ x, x = setR ρ8 8 (ρ8 8 + 1 * ρ8 12) := ⟨_, rfl⟩; rw [← hρ9] at s9
  have h6_2 : ρ6 2 = W + 1 := by rw [hρ6, setR50_ne' (by decide), h5_2]
  have h7_1 : ρ7 1 = W := by rw [hρ7, setR50_ne' (by decide), hρ6, setR50_ne' (by decide), h5_1]
  have h8_12 : ρ8 12 = mulOutSize (W + 1) W := by rw [hρ8, setR50_ne' (by decide), hρ7, setR50_ne' (by decide), hρ6, setR50_ne' (by decide), h5_12]
  have h9_8 : ρ9 8 = off + icAb W := by
    rw [hρ9, setR_same, h8_12, hρ8, setR_same, h7_1, hρ7, setR_same, h6_2, hρ6, setR_same,
        h5_z 8 (by decide) (by decide), h5_4, icAb_closed]
    unfold icNr; omega
  have s10 := addCopies_spec (w := w) (k := 49) 8 9 16 (by decide) (by decide) (by decide) 1 ρ9 pos
    (by rw [hρ9, setR50_ne' (by decide), hρ8, setR50_ne' (by decide), hρ7, setR50_ne' (by decide), hρ6, setR50_ne' (by decide), h5_z 16 (by decide) (by decide)])
  obtain ⟨ρ10, hρ10⟩ : ∃ x, x = setR ρ9 9 (ρ9 9 + 1 * ρ9 8) := ⟨_, rfl⟩; rw [← hρ10] at s10
  have s11 := addCopies_spec (w := w) (k := 49) 1 9 16 (by decide) (by decide) (by decide) 1 ρ10 pos
    (by rw [hρ10, setR50_ne' (by decide), hρ9, setR50_ne' (by decide), hρ8, setR50_ne' (by decide), hρ7, setR50_ne' (by decide), hρ6, setR50_ne' (by decide), h5_z 16 (by decide) (by decide)])
  obtain ⟨ρ11, hρ11⟩ : ∃ x, x = setR ρ10 9 (ρ10 9 + 1 * ρ10 1) := ⟨_, rfl⟩; rw [← hρ11] at s11
  have h10_1 : ρ10 1 = W := by rw [hρ10, setR50_ne' (by decide), hρ9, setR50_ne' (by decide), hρ8, setR50_ne' (by decide), h7_1]
  have h11_9 : ρ11 9 = off + icPow W := by
    rw [hρ11, setR_same, h10_1, hρ10, setR_same, h9_8, hρ9, setR50_ne' (by decide), hρ8, setR50_ne' (by decide),
        hρ7, setR50_ne' (by decide), hρ6, setR50_ne' (by decide), h5_z 9 (by decide) (by decide), icPow_closed]
    omega
  have s12 := addCopies_spec (w := w) (k := 49) 9 10 16 (by decide) (by decide) (by decide) 1 ρ11 pos
    (by rw [hρ11, setR50_ne' (by decide), hρ10, setR50_ne' (by decide), hρ9, setR50_ne' (by decide), hρ8, setR50_ne' (by decide), hρ7, setR50_ne' (by decide), hρ6, setR50_ne' (by decide), h5_z 16 (by decide) (by decide)])
  obtain ⟨ρ12, hρ12⟩ : ∃ x, x = setR ρ11 10 (ρ11 10 + 1 * ρ11 9) := ⟨_, rfl⟩; rw [← hρ12] at s12
  have s13 := addCopies_spec (w := w) (k := 49) 2 10 16 (by decide) (by decide) (by decide) 1 ρ12 pos
    (by rw [hρ12, setR50_ne' (by decide), hρ11, setR50_ne' (by decide), hρ10, setR50_ne' (by decide), hρ9, setR50_ne' (by decide), hρ8, setR50_ne' (by decide), hρ7, setR50_ne' (by decide), hρ6, setR50_ne' (by decide), h5_z 16 (by decide) (by decide)])
  obtain ⟨ρ13, hρ13⟩ : ∃ x, x = setR ρ12 10 (ρ12 10 + 1 * ρ12 2) := ⟨_, rfl⟩; rw [← hρ13] at s13
  have s14 := addLin_spec (w := w) (k := 49) 2 13 16 (by decide) (by decide) (by decide) 2 2 ρ13 pos
    (by rw [hρ13, setR50_ne' (by decide), hρ12, setR50_ne' (by decide), hρ11, setR50_ne' (by decide), hρ10, setR50_ne' (by decide), hρ9, setR50_ne' (by decide), hρ8, setR50_ne' (by decide), hρ7, setR50_ne' (by decide), hρ6, setR50_ne' (by decide), h5_z 16 (by decide) (by decide)])
  obtain ⟨ρ14, hρ14⟩ : ∃ x, x = setR ρ13 13 (ρ13 13 + 2 * ρ13 2 + 2) := ⟨_, rfl⟩; rw [← hρ14] at s14
  have h12_2 : ρ12 2 = W + 1 := by rw [hρ12, setR50_ne' (by decide), hρ11, setR50_ne' (by decide), hρ10, setR50_ne' (by decide), hρ9, setR50_ne' (by decide), hρ8, setR50_ne' (by decide), hρ7, setR50_ne' (by decide), h6_2]
  have h13_2 : ρ13 2 = W + 1 := by rw [hρ13, setR50_ne' (by decide), h12_2]
  have h14_13 : ρ14 13 = 2 * (W + 1) + 2 := by
    rw [hρ14, setR_same, h13_2, hρ13, setR50_ne' (by decide), hρ12, setR50_ne' (by decide),
        hρ11, setR50_ne' (by decide), hρ10, setR50_ne' (by decide), hρ9, setR50_ne' (by decide),
        hρ8, setR50_ne' (by decide), hρ7, setR50_ne' (by decide), hρ6, setR50_ne' (by decide),
        h5_z 13 (by decide) (by decide)]; omega
  have h14_12 : ρ14 12 = mulOutSize (W + 1) W := by
    rw [hρ14, setR50_ne' (by decide), hρ13, setR50_ne' (by decide), hρ12, setR50_ne' (by decide),
        hρ11, setR50_ne' (by decide), hρ10, setR50_ne' (by decide), hρ9, setR50_ne' (by decide), h8_12]
  have h14_10 : ρ14 10 = off + icPow W + (W + 1) := by
    rw [hρ14, setR50_ne' (by decide), hρ13, setR_same, h12_2, hρ12, setR_same, h11_9, hρ11, setR50_ne' (by decide),
        hρ10, setR50_ne' (by decide), hρ9, setR50_ne' (by decide), hρ8, setR50_ne' (by decide),
        hρ7, setR50_ne' (by decide), hρ6, setR50_ne' (by decide), h5_z 10 (by decide) (by decide)]; omega
  have s15 := addMulLoop_spec (w := w) (k := 49) 13 12 10 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 1 (2 * (W + 1) + 2) ρ14 pos h14_13
    (by rw [hρ14, setR50_ne' (by decide), hρ13, setR50_ne' (by decide), hρ12, setR50_ne' (by decide), hρ11, setR50_ne' (by decide), hρ10, setR50_ne' (by decide), hρ9, setR50_ne' (by decide), hρ8, setR50_ne' (by decide), hρ7, setR50_ne' (by decide), hρ6, setR50_ne' (by decide), h5_z 16 (by decide) (by decide)])
  obtain ⟨ρ15, hρ15⟩ : ∃ x, x = setR (setR ρ14 13 0) 10 (ρ14 10 + 1 * (2 * (W + 1) + 2) * ρ14 12) := ⟨_, rfl⟩; rw [← hρ15] at s15
  have h15_12 : ρ15 12 = mulOutSize (W + 1) W := by rw [hρ15, setR50_ne' (by decide), setR50_ne' (by decide), h14_12]
  have s16 := zeroReg_spec (w := w) 12 (mulOutSize (W + 1) W) ρ15 pos h15_12
  obtain ⟨ρ16, hρ16⟩ : ∃ x, x = setR ρ15 12 0 := ⟨_, rfl⟩; rw [← hρ16] at s16
  have hpres : ∀ i : Fin 50, i.val < 8 → ρ16 i = ρ5 i := fun i hi => by
    rw [hρ16, setR50_ne' (by omega), hρ15, setR50_ne' (by omega), setR50_ne' (by omega),
        hρ14, setR50_ne' (by omega), hρ13, setR50_ne' (by omega), hρ12, setR50_ne' (by omega),
        hρ11, setR50_ne' (by omega), hρ10, setR50_ne' (by omega), hρ9, setR50_ne' (by omega),
        hρ8, setR50_ne' (by omega), hρ7, setR50_ne' (by omega), hρ6, setR50_ne' (by omega)]
  have h16_8 : ρ16 8 = off + icAb W := by
    rw [hρ16, setR50_ne' (by decide), hρ15, setR50_ne' (by decide), setR50_ne' (by decide),
        hρ14, setR50_ne' (by decide), hρ13, setR50_ne' (by decide), hρ12, setR50_ne' (by decide),
        hρ11, setR50_ne' (by decide), hρ10, setR50_ne' (by decide), h9_8]
  have h16_9 : ρ16 9 = off + icPow W := by
    rw [hρ16, setR50_ne' (by decide), hρ15, setR50_ne' (by decide), setR50_ne' (by decide),
        hρ14, setR50_ne' (by decide), hρ13, setR50_ne' (by decide), hρ12, setR50_ne' (by decide), h11_9]
  have h16_10 : ρ16 10 = off + icInv W := by
    rw [hρ16, setR50_ne' (by decide), hρ15, setR_same, h14_10, h14_12, Nat.one_mul, icInv_closed]; omega
  have h16_z : ZeroFrom 11 ρ16 := fun i hi => by
    by_cases h12 : i.val = 12
    · have : i = 12 := Fin.ext h12; subst this; rw [hρ16, setR_same]
    · by_cases h13 : i.val = 13
      · have : i = 13 := Fin.ext h13; subst this; rw [hρ16, setR50_ne' (by decide), hρ15, setR50_ne' (by decide), setR_same]
      · rw [hρ16, setR50_ne' h12, hρ15, setR50_ne' (by omega), setR50_ne' h13,
            hρ14, setR50_ne' h13, hρ13, setR50_ne' (by omega), hρ12, setR50_ne' (by omega),
            hρ11, setR50_ne' (by omega), hρ10, setR50_ne' (by omega), hρ9, setR50_ne' (by omega),
            hρ8, setR50_ne' (by omega), hρ7, setR50_ne' (by omega), hρ6, setR50_ne' (by omega)]
        exact h5_z i (by omega) h12
  refine ⟨ρ16,
    by rw [hpres 0 (by decide), h5_0], by rw [hpres 1 (by decide), h5_1],
    by rw [hpres 2 (by decide), h5_2], by rw [hpres 3 (by decide), h5_3],
    by rw [hpres 4 (by decide), h5_4], by rw [hpres 5 (by decide), h5_5],
    by rw [hpres 6 (by decide), h5_6], by rw [hpres 7 (by decide), h5_7],
    h16_8, h16_9, h16_10, h16_z, ?_⟩
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6
    (runs_seq s7 (runs_seq s8 (runs_seq s9 (runs_seq s10 (runs_seq s11 (runs_seq s12
    (runs_seq s13 (runs_seq s14 (runs_seq s15 s16))))))))))))))
  simp only [List.nil_append] at hseq
  refine runs_mono ?_ hseq
  rw [h2, h1_2, h2_1, h3_14, h5_4, h6_2, h7_1, h8_12, h9_8, h10_1, h11_9, h12_2, h13_2, h14_12]
  exact loadICPart2_49_cost_le m W (off + icNr W) (off + icAb W) (off + icPow W) (mulOutSize (W + 1) W)
    hW1_le hNr_le hAb_le hPow_le hM_le

/-- Part 3 of `loadICAddrs49`: load `11 = off+icData W`. -/
private def loadICPart3_49 : Stmt 49 :=
  .seq (addLin 2 14 16 18 5)
  (.seq (addLin 2 12 16 10 2)
  (.seq (addCopies 2 13 16 1)
  (.seq (addMulLoop 13 14 12 16 1)
  (.seq (zeroReg 14)
  (.seq (addCopies 10 11 16 1)
  (.seq (addLin 2 11 16 8 2)
  (.seq (addCopies 2 13 16 2)
  (.seq (addMulLoop 13 12 11 16 1)
        (zeroReg 12)))))))))

private theorem loadICPart3_49_cost_le (m W Inv E : Nat)
    (hW1 : W + 1 ≤ m) (hInv : Inv ≤ m) (hE : E ≤ m) :
    18 * (16 * (W + 1) + 10) + 2 * 5 + 2 +
    (10 * (16 * (W + 1) + 10) + 2 * 2 + 2 +
    (1 * (16 * (W + 1) + 10) + 1 +
    ((W + 1) * (1 * (16 * (18 * (W + 1) + 5) + 10) + 10) + 2 +
    (6 * (18 * (W + 1) + 5) + 2 +
    (1 * (16 * Inv + 10) + 1 +
    (8 * (16 * (W + 1) + 10) + 2 * 2 + 2 +
    (2 * (16 * (W + 1) + 10) + 1 +
    ((2 * (W + 1)) * (1 * (16 * E + 10) + 10) + 2 +
    (6 * E + 2))))))))) ≤
    (W + 1) * (288 * (W + 1) + 32 * m + 140) + 800 * m + 500 := by
  have hmul1 : (W + 1) * (1 * (16 * (18 * (W + 1) + 5) + 10) + 10) ≤ (W + 1) * (288 * (W + 1) + 100) :=
    Nat.mul_le_mul_left _ (by omega)
  have hmul2 : (2 * (W + 1)) * (1 * (16 * E + 10) + 10) ≤ (W + 1) * (32 * m + 40) := by
    calc (2 * (W + 1)) * (1 * (16 * E + 10) + 10)
      _ ≤ (2 * (W + 1)) * (16 * m + 20) := Nat.mul_le_mul_left _ (by omega)
      _ = (W + 1) * (32 * m + 40) := by
          rw [Nat.mul_comm 2 (W + 1), Nat.mul_assoc]; congr 1; omega
  have hsum : (W + 1) * (288 * (W + 1) + 100) + (W + 1) * (32 * m + 40) =
      (W + 1) * (288 * (W + 1) + 32 * m + 140) := by
    rw [← Nat.mul_add]; congr 1; omega
  have hlin : ∀ A B R1 R2 R : Nat, A ≤ R1 → B ≤ R2 → R1 + R2 = R →
      18 * (16 * (W + 1) + 10) + 2 * 5 + 2 +
      (10 * (16 * (W + 1) + 10) + 2 * 2 + 2 +
      (1 * (16 * (W + 1) + 10) + 1 +
      (A + 2 +
      (6 * (18 * (W + 1) + 5) + 2 +
      (1 * (16 * Inv + 10) + 1 +
      (8 * (16 * (W + 1) + 10) + 2 * 2 + 2 +
      (2 * (16 * (W + 1) + 10) + 1 +
      (B + 2 + (6 * E + 2))))))))) ≤ R + 800 * m + 500 := fun _ _ _ _ _ _ _ _ => by clear hmul1 hmul2 hsum; omega
  exact hlin _ _ _ _ _ hmul1 hmul2 hsum

private theorem loadICPart3_49_spec {m : Nat} {w : List OutSym}
    (j W off : Nat) (ρ : Regs 49) (pos : Nat)
    (h0 : ρ 0 = j) (h1 : ρ 1 = W) (h2 : ρ 2 = W + 1) (h3 : ρ 3 = off)
    (h4 : ρ 4 = off + icNr W) (h5 : ρ 5 = off + icCr W)
    (h6 : ρ 6 = off + icIr W) (h7 : ρ 7 = off + icO W)
    (h8 : ρ 8 = off + icAb W) (h9 : ρ 9 = off + icPow W)
    (h10 : ρ 10 = off + icInv W) (hz : ZeroFrom 11 ρ)
    (hWpos : 1 ≤ W) (hm : off + (W + kIC W + 1) ≤ m) :
    ∃ ρ1 : Regs 49,
      ICFrame j W off ρ1 ∧ ZeroFrom 12 ρ1 ∧
      Runs w loadICPart3_49 ρ pos ρ1 pos
        ((W + 1) * (288 * (W + 1) + 32 * m + 140) + 800 * m + 500) [] := by
  have ⟨hW1_le, _, hE_le, _, _, _, _, _, _, hInv_le, _⟩ := ic_aux_le_m W off m hWpos hm
  have s1 := addLin_spec (w := w) (k := 49) 2 14 16 (by decide) (by decide) (by decide) 18 5 ρ pos (hz 16 (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 14 (ρ 14 + 18 * ρ 2 + 5) := ⟨_, rfl⟩; rw [← hρ1] at s1
  have s2 := addLin_spec (w := w) (k := 49) 2 12 16 (by decide) (by decide) (by decide) 10 2 ρ1 pos
    (by rw [hρ1, setR50_ne' (by decide), hz 16 (by decide)])
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 12 (ρ1 12 + 10 * ρ1 2 + 2) := ⟨_, rfl⟩; rw [← hρ2] at s2
  have s3 := addCopies_spec (w := w) (k := 49) 2 13 16 (by decide) (by decide) (by decide) 1 ρ2 pos
    (by rw [hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide), hz 16 (by decide)])
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 13 (ρ2 13 + 1 * ρ2 2) := ⟨_, rfl⟩; rw [← hρ3] at s3
  have h1_2 : ρ1 2 = W + 1 := by rw [hρ1, setR50_ne' (by decide), h2]
  have h2_2 : ρ2 2 = W + 1 := by rw [hρ2, setR50_ne' (by decide), h1_2]
  have h3_13 : ρ3 13 = W + 1 := by
    rw [hρ3, setR_same, h2_2, hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide), hz 13 (by decide)]; omega
  have h3_14 : ρ3 14 = 18 * (W + 1) + 5 := by
    rw [hρ3, setR50_ne' (by decide), hρ2, setR50_ne' (by decide), hρ1, setR_same, hz 14 (by decide), h2]; omega
  have h3_12 : ρ3 12 = 10 * (W + 1) + 2 := by
    rw [hρ3, setR50_ne' (by decide), hρ2, setR_same, h1_2, hρ1, setR50_ne' (by decide), hz 12 (by decide)]; omega
  have s4 := addMulLoop_spec (w := w) (k := 49) 13 14 12 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 1 (W + 1) ρ3 pos h3_13
    (by rw [hρ3, setR50_ne' (by decide), hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide), hz 16 (by decide)])
  obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR (setR ρ3 13 0) 12 (ρ3 12 + 1 * (W + 1) * ρ3 14) := ⟨_, rfl⟩; rw [← hρ4] at s4
  have h4_12 : ρ4 12 = euSize W := by
    rw [hρ4, setR_same, h3_12, h3_14, RMEmitGcdClean.euSize_closed, Nat.one_mul]
  have h4_14 : ρ4 14 = 18 * (W + 1) + 5 := by rw [hρ4, setR50_ne' (by decide), setR50_ne' (by decide), h3_14]
  have s5 := zeroReg_spec (w := w) 14 (18 * (W + 1) + 5) ρ4 pos h4_14
  obtain ⟨ρ5, hρ5⟩ : ∃ x, x = setR ρ4 14 0 := ⟨_, rfl⟩; rw [← hρ5] at s5
  have h5_2 : ρ5 2 = W + 1 := by rw [hρ5, setR50_ne' (by decide), hρ4, setR50_ne' (by decide), setR50_ne' (by decide), hρ3, setR50_ne' (by decide), h2_2]
  have h5_10 : ρ5 10 = off + icInv W := by rw [hρ5, setR50_ne' (by decide), hρ4, setR50_ne' (by decide), setR50_ne' (by decide), hρ3, setR50_ne' (by decide), hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide), h10]
  have h5_12 : ρ5 12 = euSize W := by rw [hρ5, setR50_ne' (by decide), h4_12]
  have h5_z : ∀ i : Fin 50, 11 ≤ i.val → i.val ≠ 12 → ρ5 i = 0 := fun i hi h12 => by
    by_cases h14 : i.val = 14
    · have : i = 14 := Fin.ext h14; subst this; rw [hρ5, setR_same]
    · by_cases h13 : i.val = 13
      · have : i = 13 := Fin.ext h13; subst this; rw [hρ5, setR50_ne' (by decide), hρ4, setR50_ne' (by decide), setR_same]
      · rw [hρ5, setR50_ne' h14, hρ4, setR50_ne' h12, setR50_ne' h13,
            hρ3, setR50_ne' h13, hρ2, setR50_ne' h12, hρ1, setR50_ne' h14]
        exact hz i hi
  have s6 := addCopies_spec (w := w) (k := 49) 10 11 16 (by decide) (by decide) (by decide) 1 ρ5 pos (h5_z 16 (by decide) (by decide))
  obtain ⟨ρ6, hρ6⟩ : ∃ x, x = setR ρ5 11 (ρ5 11 + 1 * ρ5 10) := ⟨_, rfl⟩; rw [← hρ6] at s6
  have s7 := addLin_spec (w := w) (k := 49) 2 11 16 (by decide) (by decide) (by decide) 8 2 ρ6 pos
    (by rw [hρ6, setR50_ne' (by decide), h5_z 16 (by decide) (by decide)])
  obtain ⟨ρ7, hρ7⟩ : ∃ x, x = setR ρ6 11 (ρ6 11 + 8 * ρ6 2 + 2) := ⟨_, rfl⟩; rw [← hρ7] at s7
  have s8 := addCopies_spec (w := w) (k := 49) 2 13 16 (by decide) (by decide) (by decide) 2 ρ7 pos
    (by rw [hρ7, setR50_ne' (by decide), hρ6, setR50_ne' (by decide), h5_z 16 (by decide) (by decide)])
  obtain ⟨ρ8, hρ8⟩ : ∃ x, x = setR ρ7 13 (ρ7 13 + 2 * ρ7 2) := ⟨_, rfl⟩; rw [← hρ8] at s8
  have h6_2 : ρ6 2 = W + 1 := by rw [hρ6, setR50_ne' (by decide), h5_2]
  have h7_2 : ρ7 2 = W + 1 := by rw [hρ7, setR50_ne' (by decide), h6_2]
  have h8_13 : ρ8 13 = 2 * (W + 1) := by
    rw [hρ8, setR_same, h7_2, hρ7, setR50_ne' (by decide), hρ6, setR50_ne' (by decide),
        h5_z 13 (by decide) (by decide)]; omega
  have h8_12 : ρ8 12 = euSize W := by
    rw [hρ8, setR50_ne' (by decide), hρ7, setR50_ne' (by decide), hρ6, setR50_ne' (by decide), h5_12]
  have h8_11 : ρ8 11 = off + icInv W + (8 * (W + 1) + 2) := by
    rw [hρ8, setR50_ne' (by decide), hρ7, setR_same, h6_2, hρ6, setR_same,
        h5_z 11 (by decide) (by decide), h5_10]; omega
  have s9 := addMulLoop_spec (w := w) (k := 49) 13 12 11 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 1 (2 * (W + 1)) ρ8 pos h8_13
    (by rw [hρ8, setR50_ne' (by decide), hρ7, setR50_ne' (by decide), hρ6, setR50_ne' (by decide), h5_z 16 (by decide) (by decide)])
  obtain ⟨ρ9, hρ9⟩ : ∃ x, x = setR (setR ρ8 13 0) 11 (ρ8 11 + 1 * (2 * (W + 1)) * ρ8 12) := ⟨_, rfl⟩; rw [← hρ9] at s9
  have h9_12 : ρ9 12 = euSize W := by rw [hρ9, setR50_ne' (by decide), setR50_ne' (by decide), h8_12]
  have s10 := zeroReg_spec (w := w) 12 (euSize W) ρ9 pos h9_12
  obtain ⟨ρ10, hρ10⟩ : ∃ x, x = setR ρ9 12 0 := ⟨_, rfl⟩; rw [← hρ10] at s10
  have hpres : ∀ i : Fin 50, i.val < 11 → ρ10 i = ρ i := fun i hi => by
    rw [hρ10, setR50_ne' (by omega), hρ9, setR50_ne' (by omega), setR50_ne' (by omega),
        hρ8, setR50_ne' (by omega), hρ7, setR50_ne' (by omega), hρ6, setR50_ne' (by omega),
        hρ5, setR50_ne' (by omega), hρ4, setR50_ne' (by omega), setR50_ne' (by omega),
        hρ3, setR50_ne' (by omega), hρ2, setR50_ne' (by omega), hρ1, setR50_ne' (by omega)]
  have h10_11 : ρ10 11 = off + icData W := by
    rw [hρ10, setR50_ne' (by decide), hρ9, setR_same, h8_11, h8_12, Nat.one_mul, icData_closed, invSize_closed]; omega
  have h10_z : ZeroFrom 12 ρ10 := fun i hi => by
    by_cases h12 : i.val = 12
    · have : i = 12 := Fin.ext h12; subst this; rw [hρ10, setR_same]
    · by_cases h13 : i.val = 13
      · have : i = 13 := Fin.ext h13; subst this; rw [hρ10, setR50_ne' (by decide), hρ9, setR50_ne' (by decide), setR_same]
      · rw [hρ10, setR50_ne' h12, hρ9, setR50_ne' (by omega), setR50_ne' h13,
            hρ8, setR50_ne' h13, hρ7, setR50_ne' (by omega), hρ6, setR50_ne' (by omega)]
        exact h5_z i (by omega) h12
  refine ⟨ρ10,
    ⟨by rw [hpres 0 (by decide), h0], by rw [hpres 1 (by decide), h1],
     by rw [hpres 2 (by decide), h2], by rw [hpres 3 (by decide), h3],
     by rw [hpres 4 (by decide), h4], by rw [hpres 5 (by decide), h5],
     by rw [hpres 6 (by decide), h6], by rw [hpres 7 (by decide), h7],
     by rw [hpres 8 (by decide), h8], by rw [hpres 9 (by decide), h9],
     by rw [hpres 10 (by decide), h10], h10_11⟩,
    h10_z, ?_⟩
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6
    (runs_seq s7 (runs_seq s8 (runs_seq s9 s10))))))))
  simp only [List.nil_append] at hseq
  refine runs_mono ?_ hseq
  rw [h2, h1_2, h2_2, h3_14, h5_10, h6_2, h7_2, h8_12]
  exact loadICPart3_49_cost_le m W (off + icInv W) (euSize W) hW1_le hInv_le hE_le

/-- Load all 12 registers of `ICFrame j W off ρ'` from `(ρ 0 = j, ρ 1 = W, ρ 3 = off, ρ 2 = 0, ZeroFrom 4 ρ)`. -/
def loadICAddrs49 : Stmt 49 :=
  .seq loadICPart1_49 (.seq loadICPart2_49 loadICPart3_49)

theorem loadICAddrs49_spec {m : Nat} {w : List OutSym}
    (j W off : Nat) (ρ : Regs 49) (pos : Nat)
    (h0 : ρ 0 = j) (h1 : ρ 1 = W) (h2 : ρ 2 = 0) (h3 : ρ 3 = off) (hz : ZeroFrom 4 ρ)
    (hWpos : 1 ≤ W) (hm : off + (W + kIC W + 1) ≤ m) :
    ∃ ρ' : Regs 49,
      ICFrame j W off ρ' ∧ ZeroFrom 12 ρ' ∧
      Runs w loadICAddrs49 ρ pos ρ' pos
        ((W + 1) * (496 * (W + 1) + 96 * m + 304) + 1600 * m + 970) [] := by
  obtain ⟨ρ1, h1_0, h1_1, h1_2, h1_3, h1_4, h1_5, h1_6, h1_7, h1_z, s1⟩ :=
    loadICPart1_49_spec (m := m) (w := w) j W off ρ pos h0 h1 h2 h3 hz hWpos hm
  obtain ⟨ρ2, h2_0, h2_1, h2_2, h2_3, h2_4, h2_5, h2_6, h2_7, h2_8, h2_9, h2_10, h2_z, s2⟩ :=
    loadICPart2_49_spec (m := m) (w := w) j W off ρ1 pos h1_0 h1_1 h1_2 h1_3 h1_4 h1_5 h1_6 h1_7 h1_z hWpos hm
  obtain ⟨ρ3, h3_F, h3_z, s3⟩ :=
    loadICPart3_49_spec (m := m) (w := w) j W off ρ2 pos h2_0 h2_1 h2_2 h2_3 h2_4 h2_5 h2_6 h2_7 h2_8 h2_9 h2_10 h2_z hWpos hm
  refine ⟨ρ3, h3_F, h3_z, ?_⟩
  have hseq := runs_seq s1 (runs_seq s2 s3)
  simp only [List.nil_append] at hseq
  refine runs_mono ?_ hseq
  have hsum : (W + 1) * (208 * (W + 1) + 64 * m + 164) + (W + 1) * (288 * (W + 1) + 32 * m + 140) =
      (W + 1) * (496 * (W + 1) + 96 * m + 304) := by
    rw [← Nat.mul_add]; congr 1; omega
  omega

/-- Zero registers `2` and `4..11` to restore `(ρ 0 = j, ρ 1 = W, ρ 3 = off, ρ 2 = 0, ZeroFrom 4)` from `ICFrame`. -/
def zeroICAddrs49 : Stmt 49 :=
  .seq (zeroReg 2)
  (.seq (zeroReg 4)
  (.seq (zeroReg 5)
  (.seq (zeroReg 6)
  (.seq (zeroReg 7)
  (.seq (zeroReg 8)
  (.seq (zeroReg 9)
  (.seq (zeroReg 10)
        (zeroReg 11))))))))

theorem zeroICAddrs49_spec {m : Nat} {w : List OutSym}
    (j W off : Nat) (ρ ρ0 : Regs 49) (pos : Nat)
    (hF : ICFrame j W off ρ) (hz : ZeroFrom 12 ρ)
    (h0 : ρ0 0 = j) (h1 : ρ0 1 = W) (h2 : ρ0 2 = 0) (h3 : ρ0 3 = off) (hz0 : ZeroFrom 4 ρ0)
    (hWpos : 1 ≤ W) (hm : off + (W + kIC W + 1) ≤ m) :
    Runs w zeroICAddrs49 ρ pos ρ0 pos (54 * m + 18) [] := by
  rcases hF with ⟨hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9, hf10, hf11⟩
  have ⟨hW1_le, _, _, hNr_le, hCr_le, hIr_le, hO_le, hAb_le, hPow_le, hInv_le, hData_le⟩ :=
    ic_aux_le_m W off m hWpos hm
  have s1 := zeroReg_spec (w := w) 2 (W + 1) ρ pos hf2
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 2 0 := ⟨_, rfl⟩; rw [← hρ1] at s1
  have s2 := zeroReg_spec (w := w) 4 (off + icNr W) ρ1 pos (by rw [hρ1, setR50_ne' (by decide), hf4])
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 4 0 := ⟨_, rfl⟩; rw [← hρ2] at s2
  have s3 := zeroReg_spec (w := w) 5 (off + icCr W) ρ2 pos (by rw [hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide), hf5])
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 5 0 := ⟨_, rfl⟩; rw [← hρ3] at s3
  have s4 := zeroReg_spec (w := w) 6 (off + icIr W) ρ3 pos (by rw [hρ3, setR50_ne' (by decide), hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide), hf6])
  obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 6 0 := ⟨_, rfl⟩; rw [← hρ4] at s4
  have s5 := zeroReg_spec (w := w) 7 (off + icO W) ρ4 pos (by rw [hρ4, setR50_ne' (by decide), hρ3, setR50_ne' (by decide), hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide), hf7])
  obtain ⟨ρ5, hρ5⟩ : ∃ x, x = setR ρ4 7 0 := ⟨_, rfl⟩; rw [← hρ5] at s5
  have s6 := zeroReg_spec (w := w) 8 (off + icAb W) ρ5 pos (by rw [hρ5, setR50_ne' (by decide), hρ4, setR50_ne' (by decide), hρ3, setR50_ne' (by decide), hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide), hf8])
  obtain ⟨ρ6, hρ6⟩ : ∃ x, x = setR ρ5 8 0 := ⟨_, rfl⟩; rw [← hρ6] at s6
  have s7 := zeroReg_spec (w := w) 9 (off + icPow W) ρ6 pos (by rw [hρ6, setR50_ne' (by decide), hρ5, setR50_ne' (by decide), hρ4, setR50_ne' (by decide), hρ3, setR50_ne' (by decide), hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide), hf9])
  obtain ⟨ρ7, hρ7⟩ : ∃ x, x = setR ρ6 9 0 := ⟨_, rfl⟩; rw [← hρ7] at s7
  have s8 := zeroReg_spec (w := w) 10 (off + icInv W) ρ7 pos (by rw [hρ7, setR50_ne' (by decide), hρ6, setR50_ne' (by decide), hρ5, setR50_ne' (by decide), hρ4, setR50_ne' (by decide), hρ3, setR50_ne' (by decide), hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide), hf10])
  obtain ⟨ρ8, hρ8⟩ : ∃ x, x = setR ρ7 10 0 := ⟨_, rfl⟩; rw [← hρ8] at s8
  have s9 := zeroReg_spec (w := w) 11 (off + icData W) ρ8 pos (by rw [hρ8, setR50_ne' (by decide), hρ7, setR50_ne' (by decide), hρ6, setR50_ne' (by decide), hρ5, setR50_ne' (by decide), hρ4, setR50_ne' (by decide), hρ3, setR50_ne' (by decide), hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide), hf11])
  obtain ⟨ρ9, hρ9⟩ : ∃ x, x = setR ρ8 11 0 := ⟨_, rfl⟩; rw [← hρ9] at s9
  have hρ9_eq : ρ9 = ρ0 := by
    clear s1 s2 s3 s4 s5 s6 s7 s8 s9
    funext i
    by_cases hi0 : i.val = 0
    · have : i = 0 := Fin.ext hi0; subst this
      rw [hρ9, setR50_ne' (by decide), hρ8, setR50_ne' (by decide), hρ7, setR50_ne' (by decide),
          hρ6, setR50_ne' (by decide), hρ5, setR50_ne' (by decide), hρ4, setR50_ne' (by decide),
          hρ3, setR50_ne' (by decide), hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide), hf0, h0]
    · by_cases hi1 : i.val = 1
      · have : i = 1 := Fin.ext hi1; subst this
        rw [hρ9, setR50_ne' (by decide), hρ8, setR50_ne' (by decide), hρ7, setR50_ne' (by decide),
            hρ6, setR50_ne' (by decide), hρ5, setR50_ne' (by decide), hρ4, setR50_ne' (by decide),
            hρ3, setR50_ne' (by decide), hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide), hf1, h1]
      · by_cases hi2 : i.val = 2
        · have : i = 2 := Fin.ext hi2; subst this
          rw [hρ9, setR50_ne' (by decide), hρ8, setR50_ne' (by decide), hρ7, setR50_ne' (by decide),
              hρ6, setR50_ne' (by decide), hρ5, setR50_ne' (by decide), hρ4, setR50_ne' (by decide),
              hρ3, setR50_ne' (by decide), hρ2, setR50_ne' (by decide), hρ1, setR_same, h2]
        · by_cases hi3 : i.val = 3
          · have : i = 3 := Fin.ext hi3; subst this
            rw [hρ9, setR50_ne' (by decide), hρ8, setR50_ne' (by decide), hρ7, setR50_ne' (by decide),
                hρ6, setR50_ne' (by decide), hρ5, setR50_ne' (by decide), hρ4, setR50_ne' (by decide),
                hρ3, setR50_ne' (by decide), hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide), hf3, h3]
          · rw [hz0 i (by omega)]
            by_cases hi12 : 12 ≤ i.val
            · rw [hρ9, setR50_ne' (by omega), hρ8, setR50_ne' (by omega), hρ7, setR50_ne' (by omega),
                  hρ6, setR50_ne' (by omega), hρ5, setR50_ne' (by omega), hρ4, setR50_ne' (by omega),
                  hρ3, setR50_ne' (by omega), hρ2, setR50_ne' (by omega), hρ1, setR50_ne' (by omega), hz i hi12]
            · have h411 : i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 ∨ i.val = 11 := by omega
              rcases h411 with h | h | h | h | h | h | h | h
              · have : i = 4 := Fin.ext h; subst this; rw [hρ9, setR50_ne' (by decide), hρ8, setR50_ne' (by decide), hρ7, setR50_ne' (by decide), hρ6, setR50_ne' (by decide), hρ5, setR50_ne' (by decide), hρ4, setR50_ne' (by decide), hρ3, setR50_ne' (by decide), hρ2, setR_same]
              · have : i = 5 := Fin.ext h; subst this; rw [hρ9, setR50_ne' (by decide), hρ8, setR50_ne' (by decide), hρ7, setR50_ne' (by decide), hρ6, setR50_ne' (by decide), hρ5, setR50_ne' (by decide), hρ4, setR50_ne' (by decide), hρ3, setR_same]
              · have : i = 6 := Fin.ext h; subst this; rw [hρ9, setR50_ne' (by decide), hρ8, setR50_ne' (by decide), hρ7, setR50_ne' (by decide), hρ6, setR50_ne' (by decide), hρ5, setR50_ne' (by decide), hρ4, setR_same]
              · have : i = 7 := Fin.ext h; subst this; rw [hρ9, setR50_ne' (by decide), hρ8, setR50_ne' (by decide), hρ7, setR50_ne' (by decide), hρ6, setR50_ne' (by decide), hρ5, setR_same]
              · have : i = 8 := Fin.ext h; subst this; rw [hρ9, setR50_ne' (by decide), hρ8, setR50_ne' (by decide), hρ7, setR50_ne' (by decide), hρ6, setR_same]
              · have : i = 9 := Fin.ext h; subst this; rw [hρ9, setR50_ne' (by decide), hρ8, setR50_ne' (by decide), hρ7, setR_same]
              · have : i = 10 := Fin.ext h; subst this; rw [hρ9, setR50_ne' (by decide), hρ8, setR_same]
              · have : i = 11 := Fin.ext h; subst this; rw [hρ9, setR_same]
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6 (runs_seq s7 (runs_seq s8 s9)))))))
  simp only [List.nil_append, hρ9_eq] at hseq
  exact runs_mono (by omega) hseq

/-- Closed-form polynomial step bound for `emitCtrlUICRegNA49` / `emitCtrlUICRegNAAt49`. -/
def ctrlUICRegNACost (W m : Nat) : Nat :=
  (W + 1) * ((W + 1) * ((W + 1) * (731000 * m + 297000))) + 30000 * m + 21000

/-- Full state-preserving emitter for `(ctrlUICRegNA j W).map (embedRange off m hm)`
    starting from `(ρ 0 = j, ρ 1 = W, ρ 3 = off, ρ 2 = 0, ZeroFrom 4 ρ)`. -/
def emitCtrlUICRegNA49 : Stmt 49 :=
  .seq loadICAddrs49 (.seq emitMulLICRegNA49 zeroICAddrs49)

theorem emitCtrlUICRegNA49_spec {m : Nat} {w : List OutSym}
    (j W off : Nat) (ρ : Regs 49) (pos : Nat)
    (h0 : ρ 0 = j) (h1 : ρ 1 = W) (h2 : ρ 2 = 0) (h3 : ρ 3 = off) (hz : ZeroFrom 4 ρ)
    (hWpos : 1 ≤ W) (hj : j ≤ jBudget W) (hm : off + (W + kIC W + 1) ≤ m) :
    Runs w emitCtrlUICRegNA49 ρ pos ρ pos
      (ctrlUICRegNACost W m)
      (encodeQuantumGates ((ctrlUICRegNA j W).map (embedRange off m hm))) := by
  have hW1_le : W + 1 ≤ m := (ic_aux_le_m W off m hWpos hm).1
  obtain ⟨ρ1, hF1, hz1, s1⟩ := loadICAddrs49_spec (m := m) (w := w) j W off ρ pos h0 h1 h2 h3 hz hWpos hm
  have s2 := emitMulLICRegNA49_spec (m := m) (w := w) j W off ρ1 pos hF1 hz1 hWpos hj hm
  have s3 := zeroICAddrs49_spec (m := m) (w := w) j W off ρ1 ρ pos hF1 hz1 h0 h1 h2 h3 hz hWpos hm
  have hseq := runs_seq s1 (runs_seq s2 s3)
  simp only [List.nil_append, List.append_nil] at hseq
  refine runs_mono ?_ hseq
  unfold ctrlUICRegNACost
  have hload : (W + 1) * (496 * (W + 1) + 96 * m + 304) ≤
      (W + 1) * ((W + 1) * ((W + 1) * (1000 * m + 1000))) := by
    have h1 : 496 * (W + 1) + 96 * m + 304 ≤ 1000 * m + 1000 := by omega
    have h2 : 1000 * m + 1000 ≤ (W + 1) * (1000 * m + 1000) := Nat.le_mul_of_pos_left _ (Nat.succ_pos W)
    have h3 : (W + 1) * (1000 * m + 1000) ≤ (W + 1) * ((W + 1) * (1000 * m + 1000)) :=
      Nat.mul_le_mul_left _ h2
    exact Nat.mul_le_mul_left _ (Nat.le_trans h1 (Nat.le_trans h2 h3))
  have hsum : (W + 1) * ((W + 1) * ((W + 1) * (1000 * m + 1000))) +
      (W + 1) * ((W + 1) * ((W + 1) * (730000 * m + 296000))) =
      (W + 1) * ((W + 1) * ((W + 1) * (731000 * m + 297000))) := by
    rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add]
    exact congrArg ((W + 1) * ·) (congrArg ((W + 1) * ·) (congrArg ((W + 1) * ·) (by omega)))
  omega

/-- 3-register entry point: state-preserving emitter for `(ctrlUICRegNA j W).map (embedRange off m hm)`
    starting from `(ρ 0 = j, ρ 1 = W, ρ 2 = off, ZeroFrom 3 ρ)`. -/
def emitCtrlUICRegNAAt49 : Stmt 49 :=
  .seq (addCopies 2 3 16 1)
  (.seq (zeroReg 2)
  (.seq emitCtrlUICRegNA49
  (.seq (addCopies 3 2 16 1)
        (zeroReg 3))))

theorem emitCtrlUICRegNAAt49_spec {m : Nat} {w : List OutSym}
    (j W off : Nat) (ρ : Regs 49) (pos : Nat)
    (h0 : ρ 0 = j) (h1 : ρ 1 = W) (h2 : ρ 2 = off) (hz : ZeroFrom 3 ρ)
    (hWpos : 1 ≤ W) (hj : j ≤ jBudget W) (hm : off + (W + kIC W + 1) ≤ m) :
    Runs w emitCtrlUICRegNAAt49 ρ pos ρ pos
      (ctrlUICRegNACost W m + 50 * m + 30)
      (encodeQuantumGates ((ctrlUICRegNA j W).map (embedRange off m hm))) := by
  have hoff_le : off ≤ m := by omega
  have s1 := addCopies_spec (w := w) (k := 49) 2 3 16 (by decide) (by decide) (by decide) 1 ρ pos (hz 16 (by decide))
  obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR ρ 3 (ρ 3 + 1 * ρ 2) := ⟨_, rfl⟩; rw [← hρ1] at s1
  have h1_2 : ρ1 2 = off := by rw [hρ1, setR50_ne' (by decide), h2]
  have s2 := zeroReg_spec (w := w) 2 off ρ1 pos h1_2
  obtain ⟨ρ2, hρ2⟩ : ∃ x, x = setR ρ1 2 0 := ⟨_, rfl⟩; rw [← hρ2] at s2
  have h2_0 : ρ2 0 = j := by rw [hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide), h0]
  have h2_1 : ρ2 1 = W := by rw [hρ2, setR50_ne' (by decide), hρ1, setR50_ne' (by decide), h1]
  have h2_2 : ρ2 2 = 0 := by rw [hρ2, setR_same]
  have h2_3 : ρ2 3 = off := by rw [hρ2, setR50_ne' (by decide), hρ1, setR_same, hz 3 (by decide), h2]; omega
  have h2_z : ZeroFrom 4 ρ2 := fun i hi => by
    rw [hρ2, setR50_ne' (by omega), hρ1, setR50_ne' (by omega)]; exact hz i (by omega)
  have s3 := emitCtrlUICRegNA49_spec (m := m) (w := w) j W off ρ2 pos h2_0 h2_1 h2_2 h2_3 h2_z hWpos hj hm
  have s4 := addCopies_spec (w := w) (k := 49) 3 2 16 (by decide) (by decide) (by decide) 1 ρ2 pos (h2_z 16 (by decide))
  obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 2 (ρ2 2 + 1 * ρ2 3) := ⟨_, rfl⟩; rw [← hρ3] at s4
  have h3_3 : ρ3 3 = off := by rw [hρ3, setR50_ne' (by decide), h2_3]
  have s5 := zeroReg_spec (w := w) 3 off ρ3 pos h3_3
  obtain ⟨ρ4, hρ4⟩ : ∃ x, x = setR ρ3 3 0 := ⟨_, rfl⟩; rw [← hρ4] at s5
  have hρ4_eq : ρ4 = ρ := by
    funext i
    by_cases hi2 : i.val = 2
    · have : i = 2 := Fin.ext hi2; subst this
      rw [hρ4, setR50_ne' (by decide), hρ3, setR_same, h2_2, h2_3, h2]; omega
    · by_cases hi3 : i.val = 3
      · have : i = 3 := Fin.ext hi3; subst this
        rw [hρ4, setR_same, hz 3 (by decide)]
      · rw [hρ4, setR50_ne' hi3, hρ3, setR50_ne' hi2, hρ2, setR50_ne' hi2, hρ1, setR50_ne' hi3]
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 s5)))
  simp only [List.nil_append, List.append_nil, hρ4_eq] at hseq
  refine runs_mono ?_ hseq
  rw [h2, h2_3]; omega

/-! ## Part 6: Top-Level `PUniformQuantum` Theorem for `ctrlUICRegNAFamily` -/

/-- Standalone `QuantumFamily` instantiating `ctrlUICRegNA n (n + 1)` on `n` input wires
    and `kIC (n + 1) + 2` ancilla wires (total wires `(n + 1) + kIC (n + 1) + 1`). -/
def ctrlUICRegNAFamily (n : Nat) : QuantumCircuit n where
  ancillas := kIC (n + 1) + 2
  gates := (ctrlUICRegNA n (n + 1)).map
    (embedRange 0 (n + (kIC (n + 1) + 2)) (by omega))
  output := ⟨0, by omega⟩

/-- Complete `Stmt 49` RM emitter for `ctrlUICRegNAFamily`:
    from `regs0 49 n` (`ρ 0 = n`, rest 0), sets `ρ 1 := n + 1`, loads `ICFrame n (n + 1) 0`,
    emits `encodeHeader (kIC (n + 1) + 2) 0`, and runs `emitMulLICRegNA49`. -/
def emitCtrlUICRegNAFamily : Stmt 49 :=
  .seq (addLin 0 1 16 1 1)
  (.seq loadICAddrs49
  (.seq (addLin 11 12 16 1 1)
  (.seq (emitQHeader 12 13 14 15 16 17)
  (.seq (zeroReg 12)
        emitMulLICRegNA49))))

private theorem kIC_poly_bound (W : Nat) :
    W + kIC W + 1 ≤ 200 * (W + 1) ^ 3 := by
  set P := W + 1
  have hP : 1 ≤ P := Nat.succ_pos W
  have hP12 : P ≤ P ^ 2 := by
    calc P = P * 1 := (Nat.mul_one P).symm
      _ ≤ P * P := Nat.mul_le_mul_left P hP
      _ = P ^ 2 := by rw [Nat.pow_two]
  have hP23 : P ^ 2 ≤ P ^ 3 := by
    rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ hP
  have hP13 : P ≤ P ^ 3 := Nat.le_trans hP12 hP23
  have h1_P3 : 1 ≤ P ^ 3 := Nat.le_trans hP hP13
  have hM : mulOutSize (W + 1) W ≤ 18 * P ^ 2 := by
    rw [mulOutSize_closed_w]
    have h1 : W * (13 * (W + 1) + 4) ≤ P * (17 * P) := Nat.mul_le_mul (by omega) (by omega)
    have h2 : P * (17 * P) = 17 * P ^ 2 := by rw [Nat.mul_left_comm, Nat.pow_two]
    omega
  have hPow : powSize W (jBudget W) ≤ 73 * P ^ 3 := by
    have h1 : powSize W (jBudget W) = (W + 1) + (2 * (W + 1) + 2) * mulOutSize (W + 1) W := by
      unfold powSize jBudget
      have ha : mulOutSize (W + 1) W + (2 * (W + 1) + 1) * mulOutSize (W + 1) W =
          (2 * (W + 1) + 2) * mulOutSize (W + 1) W := by
        rw [show 2 * (W + 1) + 2 = 1 + (2 * (W + 1) + 1) by omega, Nat.add_mul 1, Nat.one_mul]
      rw [Nat.add_assoc (W + 1), ha]
    have h2 : (2 * (W + 1) + 2) * mulOutSize (W + 1) W ≤ (4 * P) * (18 * P ^ 2) :=
      Nat.mul_le_mul (by omega) hM
    have h3 : (4 * P) * (18 * P ^ 2) = 72 * P ^ 3 := by
      rw [Nat.mul_assoc 4 P, Nat.mul_left_comm P 18 (P ^ 2), ← Nat.mul_assoc 4 18,
          Nat.mul_comm P (P ^ 2), ← Nat.pow_succ]
    omega
  have hEu : euSize W ≤ 35 * P ^ 2 := by
    rw [RMEmitGcdClean.euSize_closed]
    have h1 : (W + 1) * (18 * (W + 1) + 5) ≤ P * (23 * P) := Nat.mul_le_mul (by omega) (by omega)
    have h2 : P * (23 * P) = 23 * P ^ 2 := by rw [Nat.mul_left_comm, Nat.pow_two]
    omega
  have hInv : invSize W ≤ 80 * P ^ 3 := by
    rw [invSize_closed]
    have h1 : 2 * (W + 1) * euSize W ≤ (2 * P) * (35 * P ^ 2) := Nat.mul_le_mul (by omega) hEu
    have h2 : (2 * P) * (35 * P ^ 2) = 70 * P ^ 3 := by
      rw [Nat.mul_assoc 2 P, Nat.mul_left_comm P 35 (P ^ 2), ← Nat.mul_assoc 2 35,
          Nat.mul_comm P (P ^ 2), ← Nat.pow_succ]
    omega
  have hKW : kW W ≤ 24 * P ^ 2 := by
    unfold kW coreWork; omega
  unfold kIC
  omega

/-- **PROVED (zero `sorry`).** The in-circuit controlled modular multiplication circuit family
    `ctrlUICRegNAFamily` (`Stage4PolySize.ctrlUICRegNA n (n + 1)`) is polynomial-time uniform
    (`PUniformQuantum ctrlUICRegNAFamily`) in `O((n + 1) ^ 6)` register-machine steps
    (`≤ 15000000000 * (n + 1) ^ 6`). -/
theorem ctrlUICRegNAFamily_pUniform : PUniformQuantum ctrlUICRegNAFamily := by
  unfold PUniformQuantum
  refine polyTime_of_rm emitCtrlUICRegNAFamily
    (fun n => encodeQuantumCircuit (ctrlUICRegNAFamily n))
    (fun n => 15000000000 * (n + 1) ^ 6)
    (⟨15000000000, 6, fun _ => Nat.le_refl _⟩)
    (fun n => by
      set W := n + 1
      set m := n + (kIC W + 2)
      have hm_eq : m = W + kIC W + 1 := by omega
      have hWpos : 1 ≤ W := Nat.succ_pos n
      have hj : n ≤ jBudget W := by unfold jBudget; omega
      have hm : 0 + (W + kIC W + 1) ≤ m := by omega
      have s1 := addLin_spec (w := []) (k := 49) 0 1 16 (by decide) (by decide) (by decide) 1 1 (regs0 49 n) 0
        (by unfold regs0; simp)
      obtain ⟨ρ1, hρ1⟩ : ∃ x, x = setR (regs0 49 n) 1 (regs0 49 n 1 + 1 * regs0 49 n 0 + 1) := ⟨_, rfl⟩
      rw [← hρ1] at s1
      have h1_0 : ρ1 0 = n := by rw [hρ1, setR50_ne' (by decide)]; unfold regs0; simp
      have h1_1 : ρ1 1 = W := by rw [hρ1, setR_same]; unfold regs0; simp [W]
      have h1_2 : ρ1 2 = 0 := by rw [hρ1, setR50_ne' (by decide)]; unfold regs0; simp
      have h1_3 : ρ1 3 = 0 := by rw [hρ1, setR50_ne' (by decide)]; unfold regs0; simp
      have h1_z : ZeroFrom 4 ρ1 := fun i hi => by
        rw [hρ1, setR50_ne' (by omega)]; unfold regs0; simp [show i.val ≠ 0 by omega]
      obtain ⟨ρ2, hF2, hz2, s2⟩ := loadICAddrs49_spec (m := m) (w := []) n W 0 ρ1 0 h1_0 h1_1 h1_2 h1_3 h1_z hWpos hm
      have s3 := addLin_spec (w := []) (k := 49) 11 12 16 (by decide) (by decide) (by decide) 1 1 ρ2 0 (hz2 16 (by decide))
      obtain ⟨ρ3, hρ3⟩ : ∃ x, x = setR ρ2 12 (ρ2 12 + 1 * ρ2 11 + 1) := ⟨_, rfl⟩; rw [← hρ3] at s3
      have h2_11 : ρ2 11 = kIC W + 1 := by
        have := hF2.2.2.2.2.2.2.2.2.2.2.2
        unfold icData at this; omega
      have h3_12 : ρ3 12 = kIC W + 2 := by rw [hρ3, setR_same, hz2 12 (by decide), h2_11]; omega
      have h3_13 : ρ3 13 = 0 := by rw [hρ3, setR50_ne' (by decide), hz2 13 (by decide)]
      have s4 := emitQHeader_spec (w := []) (k := 49) 12 13 14 15 16 17
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        ρ3 0
        (by rw [hρ3, setR50_ne' (by decide), hz2 14 (by decide)])
        (by rw [hρ3, setR50_ne' (by decide), hz2 15 (by decide)])
        (by rw [hρ3, setR50_ne' (by decide), hz2 16 (by decide)])
        (by rw [hρ3, setR50_ne' (by decide), hz2 17 (by decide)])
      rw [h3_12, h3_13] at s4
      have s5 := zeroReg_spec (w := []) 12 (kIC W + 2) ρ3 0 h3_12
      have hρ3_zero : setR ρ3 12 0 = ρ2 := by
        funext i; by_cases h12 : i.val = 12
        · have : i = 12 := Fin.ext h12; subst this; rw [setR_same, hz2 12 (by decide)]
        · rw [setR50_ne' h12, hρ3, setR50_ne' h12]
      rw [hρ3_zero] at s5
      have s6 := emitMulLICRegNA49_spec (m := m) (w := []) n W 0 ρ2 0 hF2 hz2 hWpos hj hm
      have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 s6))))
      simp only [List.nil_append] at hseq
      have hout :
          encodeHeader (kIC W + 2) 0 ++
          encodeQuantumGates ((ctrlUICRegNA n W).map (embedRange 0 m hm)) =
          encodeQuantumCircuit (ctrlUICRegNAFamily n) := by
        unfold encodeQuantumCircuit ctrlUICRegNAFamily; rfl
      rw [hout] at hseq
      refine ⟨ρ2, 0, runs_mono ?_ hseq⟩
      clear s1 s2 s3 s4 s5 s6 hseq hout hρ1 hρ3 hρ3_zero hF2 hz2 h1_0 h1_1 h1_2 h1_3 h1_z h3_12 h3_13
      have hP : 1 ≤ n + 1 := Nat.succ_pos n
      have hW1_le : W + 1 ≤ 2 * (n + 1) := by omega
      have hW1_cu : (W + 1) ^ 3 ≤ 8 * (n + 1) ^ 3 := by
        have hsq : (W + 1) * (W + 1) ≤ 4 * (n + 1) ^ 2 := by
          calc (W + 1) * (W + 1) ≤ (2 * (n + 1)) * (2 * (n + 1)) := Nat.mul_le_mul hW1_le hW1_le
            _ = 4 * (n + 1) ^ 2 := by
                rw [Nat.mul_assoc 2, Nat.mul_left_comm (n + 1) 2 (n + 1), ← Nat.mul_assoc 2 2, Nat.pow_two]
        calc (W + 1) ^ 3 = (W + 1) * ((W + 1) * (W + 1)) := by rw [Nat.pow_succ, Nat.pow_two, Nat.mul_comm]
          _ ≤ (2 * (n + 1)) * (4 * (n + 1) ^ 2) := Nat.mul_le_mul hW1_le hsq
          _ = 8 * (n + 1) ^ 3 := by
              rw [Nat.mul_assoc 2, Nat.mul_left_comm (n + 1) 4 ((n + 1) ^ 2), ← Nat.mul_assoc 2 4,
                  Nat.mul_comm (n + 1) ((n + 1) ^ 2), ← Nat.pow_succ]
      have hm_le : m ≤ 1600 * (n + 1) ^ 3 := by
        have hk := kIC_poly_bound W
        have hm1 : m ≤ 200 * (W + 1) ^ 3 := by omega
        calc m ≤ 200 * (W + 1) ^ 3 := hm1
          _ ≤ 200 * (8 * (n + 1) ^ 3) := Nat.mul_le_mul_left 200 hW1_cu
          _ = 1600 * (n + 1) ^ 3 := by rw [← Nat.mul_assoc]
      have hP13 : n + 1 ≤ (n + 1) ^ 3 := by
        have h12 : n + 1 ≤ (n + 1) ^ 2 := by
          calc n + 1 = (n + 1) * 1 := (Nat.mul_one _).symm
            _ ≤ (n + 1) * (n + 1) := Nat.mul_le_mul_left _ hP
            _ = (n + 1) ^ 2 := by rw [Nat.pow_two]
        exact Nat.le_trans h12 (by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ hP)
      have hP36 : (n + 1) ^ 3 ≤ (n + 1) ^ 6 := by
        have h1 : 1 ≤ (n + 1) ^ 3 := Nat.le_trans hP hP13
        calc (n + 1) ^ 3 = (n + 1) ^ 3 * 1 := (Nat.mul_one _).symm
          _ ≤ (n + 1) ^ 3 * (n + 1) ^ 3 := Nat.mul_le_mul_left _ h1
          _ = (n + 1) ^ 6 := by rw [← Nat.pow_add]
      have hm1 : 1 ≤ m := by omega
      have hbody : (W + 1) * ((W + 1) * ((W + 1) * (730000 * m + 296000))) ≤ 13200000000 * (n + 1) ^ 6 := by
        have ha : 730000 * m + 296000 ≤ 1026000 * m := by omega
        have hb : 1026000 * m ≤ 1641600000 * (n + 1) ^ 3 := by
          calc 1026000 * m ≤ 1026000 * (1600 * (n + 1) ^ 3) := Nat.mul_le_mul_left _ hm_le
            _ = 1641600000 * (n + 1) ^ 3 := by rw [← Nat.mul_assoc]
        have hc : (W + 1) * ((W + 1) * ((W + 1) * (730000 * m + 296000))) =
            (W + 1) ^ 3 * (730000 * m + 296000) := by
          rw [Nat.pow_succ, Nat.pow_two, Nat.mul_assoc, Nat.mul_assoc]
        rw [hc]
        calc (W + 1) ^ 3 * (730000 * m + 296000)
          _ ≤ (8 * (n + 1) ^ 3) * (1641600000 * (n + 1) ^ 3) := Nat.mul_le_mul hW1_cu (Nat.le_trans ha hb)
          _ = 13132800000 * ((n + 1) ^ 3 * (n + 1) ^ 3) := by
              rw [Nat.mul_assoc 8, Nat.mul_left_comm ((n + 1) ^ 3) 1641600000 ((n + 1) ^ 3), ← Nat.mul_assoc 8]
          _ = 13132800000 * (n + 1) ^ 6 := by rw [← Nat.pow_add]
          _ ≤ 13200000000 * (n + 1) ^ 6 := Nat.mul_le_mul_right _ (by decide)
      have hload : (W + 1) * (496 * (W + 1) + 96 * m + 304) ≤ 1000000000 * (n + 1) ^ 6 := by
        have h1 : 496 * (W + 1) + 96 * m + 304 ≤ 1000 * m := by omega
        calc (W + 1) * (496 * (W + 1) + 96 * m + 304)
          _ ≤ (2 * (n + 1)) * (1000 * (1600 * (n + 1) ^ 3)) :=
              Nat.mul_le_mul hW1_le (Nat.le_trans h1 (Nat.mul_le_mul_left 1000 hm_le))
          _ = 3200000 * ((n + 1) * (n + 1) ^ 3) := by
              rw [Nat.mul_assoc 2, ← Nat.mul_assoc 1000 1600, Nat.mul_left_comm (n + 1) (1000 * 1600), ← Nat.mul_assoc 2]
          _ ≤ 1000000000 * ((n + 1) ^ 3 * (n + 1) ^ 3) :=
              Nat.mul_le_mul (by decide) (Nat.mul_le_mul_right _ hP13)
          _ = 1000000000 * (n + 1) ^ 6 := by rw [← Nat.pow_add]
      have h0_eq : regs0 49 n 0 = n := by unfold regs0; simp
      rw [h0_eq, h2_11]
      have hrest : 1 * (16 * n + 10) + 2 * 1 + 2 +
          (1600 * m + 970 +
          (1 * (16 * (kIC W + 1) + 10) + 2 * 1 + 2 +
          (96 * (kIC W + 2) + 96 * 0 + 18 +
          (6 * (kIC W + 2) + 2 +
          (27000 * m + 19000))))) ≤ 800000000 * (n + 1) ^ 6 := by
        have hlin : 1 * (16 * n + 10) + 2 * 1 + 2 +
            (1600 * m + 970 +
            (1 * (16 * (kIC W + 1) + 10) + 2 * 1 + 2 +
            (96 * (kIC W + 2) + 96 * 0 + 18 +
            (6 * (kIC W + 2) + 2 +
            (27000 * m + 19000))))) ≤ 100000 * m := by omega
        calc _ ≤ 100000 * m := hlin
          _ ≤ 100000 * (1600 * (n + 1) ^ 3) := Nat.mul_le_mul_left _ hm_le
          _ = 160000000 * (n + 1) ^ 3 := by rw [← Nat.mul_assoc]
          _ ≤ 800000000 * (n + 1) ^ 6 := Nat.mul_le_mul (by decide) hP36
      have hcomb : ∀ A B1 B2 B3 C D E F1 F2 F3 R : Nat,
          B1 ≤ 1000000000 * R → F1 ≤ 13200000000 * R →
          A + (B2 + B3 + (C + (D + (E + (F2 + F3))))) ≤ 800000000 * R →
          A + (B1 + B2 + B3 + (C + (D + (E + (F1 + F2 + F3))))) ≤ 15000000000 * R :=
        fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by clear hload hbody hrest hm_le hW1_cu hP13 hP36; omega
      exact hcomb _ _ _ _ _ _ _ _ _ _ _ hload hbody hrest)

end PvsBQP.Stage4.RMEmitCtrlU
