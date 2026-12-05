import RMStage

/-!
# The branch stage of `compileNG` as a counter-machine program
-/

namespace PvsBQP
namespace RM

open LHC Ex

/-- Branch bits read off from a counter `kk` and a power `pw` (most significant first). -/
def dec (kk pw : Nat) : List Bool :=
  if h : pw = 0 then [] else
    decide (pw ≤ kk) :: dec (if pw ≤ kk then kk - pw else kk) (pw / 2)
termination_by pw
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

theorem dec_zero (kk : Nat) : dec kk 0 = [] := by rw [dec]; simp

theorem dec_pos (kk pw : Nat) (h : pw ≠ 0) :
    dec kk pw = decide (pw ≤ kk) :: dec (if pw ≤ kk then kk - pw else kk) (pw / 2) := by
  rw [dec]; simp [h]

theorem dec_head (kk pw : Nat) : (dec kk pw).headD false = decide (pw ≠ 0 ∧ pw ≤ kk) := by
  by_cases h : pw = 0
  · rw [h, dec_zero]; simp
  · rw [dec_pos kk pw h]; simp [h]

theorem dec_tail (kk pw : Nat) :
    (dec kk pw).tail = dec (if pw ≠ 0 ∧ pw ≤ kk then kk - pw else kk) (pw / 2) := by
  by_cases h : pw = 0
  · rw [h, dec_zero]; simp [dec_zero]
  · rw [dec_pos kk pw h]; simp [h]

theorem bitsOf_eq_dec : ∀ h k, bitsOf h k = dec k (if h = 0 then 0 else 2 ^ (h - 1))
  | 0, k => by simp [bitsOf, dec_zero]
  | h + 1, k => by
    have hp : 2 ^ h ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos h)
    simp only [bitsOf, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [dec_pos k _ hp]
    have hd : 2 ^ h / 2 = if h = 0 then 0 else 2 ^ (h - 1) := by
      cases h with
      | zero => rfl
      | succ h => simp [Nat.pow_succ]
    rw [hd]
    by_cases hk : k < 2 ^ h
    · have : ¬ 2 ^ h ≤ k := by omega
      simp only [hk, this, ↓reduceIte, decide_false]
      rw [bitsOf_eq_dec h k]
    · have : 2 ^ h ≤ k := by omega
      simp only [hk, this, ↓reduceIte, decide_true]
      rw [bitsOf_eq_dec h (k - 2 ^ h)]

/-- Branch-scan state: `(kk, pw, j)`. -/
def nxB {m : Nat} : QGate m → Nat × Nat × Nat → Nat × Nat × Nat
  | .h _, (kk, pw, j) => (if pw ≠ 0 ∧ pw ≤ kk then kk - pw else kk, pw / 2, j + 1)
  | .x _, a => a
  | .cnot _ _ _, a => a
  | .toffoli _ _ _ _ _, a => a

def OB {m : Nat} (Y W : Nat) (g : QGate m) (a : Nat × Nat × Nat) : List OutSym :=
  E W (simGates m Y [g] (dec a.1 a.2.1) a.2.2)

theorem scanOut_OB {m : Nat} (Y W : Nat) :
    ∀ (gs : List (QGate m)) (a : Nat × Nat × Nat),
      scanOut (OB Y W) nxB gs a = E W (simGates m Y gs (dec a.1 a.2.1) a.2.2)
  | [], a => by simp [scanOut, simGates, E, encodeClassicalGates]
  | g :: gs, (kk, pw, j) => by
    rw [scanOut, scanOut_OB Y W gs]
    cases g with
    | x t => simp only [OB, nxB, simGates, List.append_nil, E_append]
    | cnot c t h => simp only [OB, nxB, simGates, List.append_nil, E_append]
    | toffoli c1 c2 t h1 h2 => simp only [OB, nxB, simGates, List.append_nil, E_append]
    | h t =>
      simp only [OB, nxB, simGates, List.append_nil, E_append, List.append_assoc]
      rw [dec_tail]

abbrev rY : Rg := 15
abbrev rT1 : Rg := 16
abbrev rT2 : Rg := 17

/-- Decide an equality of explicit register-update chains pointwise. -/
macro "regs_eq" : tactic => `(tactic| (funext r; simp only [setR]; repeat' split) <;>
  first | rfl | omega | (subst_vars; simp_all (config := {decide := true})) |
    simp_all (config := {decide := true}))

section Act
variable {w : List OutSym}

def halvePW : Stmt NR := .seq (halve rPW rT1 rT2) (.seq (move rT1 rPW) (clear rT2))

theorem halvePW_spec (ρ : Regs NR) (p : Nat) (h1 : ρ rT1 = 0) (h2 : ρ rT2 = 0) :
    Runs w halvePW ρ p (setR ρ rPW (ρ rPW / 2)) p (30 * ρ rPW + 10) [] := by
  have a := halve_spec (w := w) rPW rT1 rT2 (by decide) (by decide) (by decide) ρ p h1 h2
  have b := move_spec (w := w) rT1 rPW (by decide)
    (setR (setR (setR ρ rPW 0) rT1 (ρ rPW / 2)) rT2 (ρ rPW % 2)) p
  simp (disch := decide) only [setR_other, setR_same] at b
  have c := clear_spec (w := w) rT2
    (setR (setR (setR (setR (setR ρ rPW 0) rT1 (ρ rPW / 2)) rT2 (ρ rPW % 2)) rT1 0) rPW (0 + ρ rPW / 2)) p
  simp (disch := decide) only [setR_other, setR_same] at c
  have e : setR (setR (setR (setR (setR (setR ρ rPW 0) rT1 (ρ rPW / 2)) rT2 (ρ rPW % 2)) rT1 0) rPW
      (0 + ρ rPW / 2)) rT2 0 = setR ρ rPW (ρ rPW / 2) := by
    regs_eq
  rw [e] at c
  refine Runs.out (Runs.mono (a.seq (b.seq c)) ?_) (by simp)
  have : ρ rPW % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have : ρ rPW / 2 ≤ ρ rPW := Nat.div_le_self _ _
  omega

end Act

def eYt : Ex NR := .add (.reg rY) (.reg rG3)
def eYc : Ex NR := .add (.reg rY) (.reg rG1)
def eYc2 : Ex NR := .add (.reg rY) (.reg rG2)
def eYM : Ex NR := .add (.reg rY) (.reg rM)
def eYMJ : Ex NR := .add (.add (.add (.reg rY) (.reg rM)) (.const 1)) (.reg rJ)
def eBit : Ex NR := .add (.sub (.reg rPW) (.reg rKK)) (.sub (.const 1) (.reg rPW))
def eKP : Ex NR := .sub (.reg rKK) (.reg rPW)

def aXs : Stmt NR := notM eYt
def aCs : Stmt NR := copyM eYc eYt
def aTs : Stmt NR := andM eYc eYc2 eYt
def hitS : Stmt NR :=
  .seq (copyM eYt eYM) (.seq (copyM eYt eYMJ) (.seq (copyM eYMJ eYt) (.seq (notM eYt) (setE rKK eKP))))
def missS : Stmt NR := .seq (copyM eYt eYMJ) (copyM eYMJ eYt)
def aHs : Stmt NR := .seq (ifE eBit hitS missS) (.seq halvePW (.inc rJ))

/-- Scan state registers. -/
def StB (ρ0 : Regs NR) (a : Nat × Nat × Nat) : Regs NR :=
  setR (setR (setR ρ0 rKK a.1) rPW a.2.1) rJ a.2.2

def okB {m : Nat} (K H : Nat) (gs : List (QGate m)) (a : Nat × Nat × Nat) : Prop :=
  a.1 ≤ K ∧ a.2.1 ≤ K ∧ a.2.2 + hCount gs ≤ H

theorem okB_nx {m : Nat} (K H : Nat) (g : QGate m) (gs : List (QGate m)) (a : Nat × Nat × Nat)
    (h : okB K H (g :: gs) a) : okB K H gs (nxB g a) := by
  obtain ⟨kk, pw, j⟩ := a
  obtain ⟨h1, h2, h3⟩ := h
  cases g with
  | x t => exact ⟨h1, h2, by simpa [hCount, nxB] using h3⟩
  | cnot c t hh => exact ⟨h1, h2, by simpa [hCount, nxB] using h3⟩
  | toffoli c1 c2 t hh1 hh2 => exact ⟨h1, h2, by simpa [hCount, nxB] using h3⟩
  | h t =>
    simp only [hCount] at h3
    refine ⟨?_, Nat.le_trans (Nat.div_le_self _ _) h2, by simp only [nxB]; omega⟩
    simp only [nxB]
    split <;> omega

set_option hygiene false in
macro "sv" : tactic => `(tactic| try simp (disch := decide) only [setR_other, setR_same, Ex.eval, Ex.AllLe,
  StB, eYt, eYc, eYc2, eYM, eYMJ, eBit, eKP, hY, hM, hW])

section Acts
variable {w : List OutSym} {m : Nat} (ρ0 : Regs NR) (Y W K H B : Nat)
  (hc : Clean ρ0) (hY : ρ0 rY = Y) (hM : ρ0 rM = m) (hW : ρ0 rW = W)
  (hT1 : ρ0 rT1 = 0) (hT2 : ρ0 rT2 = 0)
  (hbd : 4 * (Y + m + H + K + 2) + W ≤ B)
include hc hY hM hW hT1 hT2 hbd

theorem cleanS (a : Nat × Nat × Nat) (f c1 c2 t : Nat) :
    Clean (setR (setR (setR (setR (StB ρ0 a) rFL f) rG1 c1) rG2 c2) rG3 t) ∧
    Clean (setR (setR (setR (StB ρ0 a) rFL f) rG1 c1) rG3 t) ∧
    Clean (setR (setR (StB ρ0 a) rFL f) rG3 t) := by
  have h0 : Clean (StB ρ0 a) := ((hc.setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _
  have h1 := h0.setR rFL (by decide) f
  exact ⟨(((h1.setR rG1 (by decide) _).setR rG2 (by decide) _).setR rG3 (by decide) _),
    ((h1.setR rG1 (by decide) _).setR rG3 (by decide) _), h1.setR rG3 (by decide) _⟩

theorem aX_ok (gs : List (QGate m)) (a : Nat × Nat × Nat) (t : Fin m) (p : Nat)
    (hok : okB K H (.x t :: gs) a) :
    Runs w aXs (setR (setR (StB ρ0 a) rFL 1) rG3 t) p
      (setR (setR (StB ρ0 (nxB (.x t) a)) rFL 1) rG3 t) p (cb B 30000 2) (OB Y W (.x t) a) := by
  have ht := t.isLt
  have e := notM_spec (w := w) B eYt (by decide) _ p (cleanS ρ0 Y W K H B hc hY hM hW hT1 hT2 hbd a 1 0 0 t).2.2
    (by sv; omega) (by sv; omega)
  refine Runs.out (Runs.mono e (cb_c (by omega))) ?_
  sv
  simp [OB, simGates]

theorem aC_ok (gs : List (QGate m)) (a : Nat × Nat × Nat) (c t : Fin m) (hct : c ≠ t) (p : Nat)
    (hok : okB K H (.cnot c t hct :: gs) a) :
    Runs w aCs (setR (setR (setR (StB ρ0 a) rFL 1) rG1 c) rG3 t) p
      (setR (setR (setR (StB ρ0 (nxB (.cnot c t hct) a)) rFL 1) rG1 c) rG3 t) p (cb B 30000 2)
      (OB Y W (.cnot c t hct) a) := by
  have ht := t.isLt
  have hcc := c.isLt
  have e := copyM_spec (w := w) B eYc eYt (by decide) (by decide) _ p
    (cleanS ρ0 Y W K H B hc hY hM hW hT1 hT2 hbd a 1 c 0 t).2.1 (by sv; omega) (by sv; omega) (by sv; omega)
  refine Runs.out (Runs.mono e (cb_c (by omega))) ?_
  sv
  simp [OB, simGates]

theorem aT_ok (gs : List (QGate m)) (a : Nat × Nat × Nat) (c1 c2 t : Fin m) (h1 : c1 ≠ t) (h2 : c2 ≠ t)
    (p : Nat) (hok : okB K H (.toffoli c1 c2 t h1 h2 :: gs) a) :
    Runs w aTs (setR (setR (setR (setR (StB ρ0 a) rFL 1) rG1 c1) rG2 c2) rG3 t) p
      (setR (setR (setR (setR (StB ρ0 (nxB (.toffoli c1 c2 t h1 h2) a)) rFL 1) rG1 c1) rG2 c2) rG3 t) p
      (cb B 30000 2) (OB Y W (.toffoli c1 c2 t h1 h2) a) := by
  have ht := t.isLt
  have hc1 := c1.isLt
  have hc2 := c2.isLt
  have e := andM_spec (w := w) B eYc eYc2 eYt (by decide) (by decide) (by decide) _ p
    (cleanS ρ0 Y W K H B hc hY hM hW hT1 hT2 hbd a 1 c1 c2 t).1 (by sv; omega) (by sv; omega) (by sv; omega)
    (by sv; omega)
  refine Runs.out (Runs.mono e (cb_c (by omega))) ?_
  sv
  simp [OB, simGates]

theorem aH_ok (gs : List (QGate m)) (a : Nat × Nat × Nat) (t : Fin m) (p : Nat)
    (hok : okB K H (.h t :: gs) a) :
    Runs w aHs (setR (setR (StB ρ0 a) rFL 1) rG3 t) p
      (setR (setR (StB ρ0 (nxB (.h t) a)) rFL 1) rG3 t) p (cb B 30000 2) (OB Y W (.h t) a) := by
  obtain ⟨kk, pw, j⟩ := a
  obtain ⟨o1, o2, o3⟩ := hok
  dsimp only at o1 o2 o3
  simp only [hCount] at o3
  have ht := t.isLt
  have hS := (cleanS ρ0 Y W K H B hc hY hM hW hT1 hT2 hbd (kk, pw, j) 1 0 0 t).2.2
  generalize hSdef : setR (setR (StB ρ0 (kk, pw, j)) rFL 1) rG3 t = S at hS
  have vKK : S rKK = kk := by rw [← hSdef]; sv
  have vPW : S rPW = pw := by rw [← hSdef]; sv
  have vJ : S rJ = j := by rw [← hSdef]; sv
  have vY : S rY = Y := by rw [← hSdef]; sv
  have vM : S rM = m := by rw [← hSdef]; sv
  have vW : S rW = W := by rw [← hSdef]; sv
  have vG3 : S rG3 = t := by rw [← hSdef]; sv
  have vT1 : S rT1 = 0 := by rw [← hSdef]; sv; exact hT1
  have vT2 : S rT2 = 0 := by rw [← hSdef]; sv; exact hT2
  have z := hS rCF (by decide)
  have hB6 : 6 * B + 6 ≤ cb B 12 2 := Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (cb_d (by omega))
  have hBit : cb B eBit.cc eBit.dd ≤ cb B 100 2 := by
    simp only [eBit, Ex.cc, Ex.dd]; exact Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
  have hPWc : 30 * pw + 10 + 1 ≤ cb B 41 2 :=
    Nat.le_trans (Nat.le_trans (by omega) (cb_lin (B := B) 30 11 (show pw ≤ B by omega))) (cb_d (by omega))
  by_cases hbit : pw ≠ 0 ∧ pw ≤ kk
  · -- hit
    have c1 := copyM_spec (w := w) B eYt eYM (by decide) (by decide) S p hS
      (by simp only [eYt, AllLe, Ex.eval, vY, vG3]; omega) (by simp only [eYM, AllLe, Ex.eval, vY, vM]; omega)
      (by simp only [eYt, eYM, Ex.eval, vY, vG3, vM, vW]; omega)
    have c2 := copyM_spec (w := w) B eYt eYMJ (by decide) (by decide) S p hS
      (by simp only [eYt, AllLe, Ex.eval, vY, vG3]; omega)
      (by simp only [eYMJ, AllLe, Ex.eval, vY, vM, vJ]; omega)
      (by simp only [eYt, eYMJ, Ex.eval, vY, vG3, vM, vW, vJ]; omega)
    have c3 := copyM_spec (w := w) B eYMJ eYt (by decide) (by decide) S p hS
      (by simp only [eYMJ, AllLe, Ex.eval, vY, vM, vJ]; omega)
      (by simp only [eYt, AllLe, Ex.eval, vY, vG3]; omega)
      (by simp only [eYt, eYMJ, Ex.eval, vY, vG3, vM, vW, vJ]; omega)
    have c4 := notM_spec (w := w) B eYt (by decide) S p hS
      (by simp only [eYt, AllLe, Ex.eval, vY, vG3]; omega) (by simp only [eYt, Ex.eval, vY, vG3, vW]; omega)
    have c5 := setE_spec (w := w) B rKK (by decide) eKP (by decide) S p hS
      (by simp only [eKP, AllLe, vKK, vPW]; omega) (by rw [vKK]; omega)
    simp only [eYt, eYM, eYMJ, eKP, Ex.eval, vY, vG3, vM, vW, vJ, vKK, vPW] at c1 c2 c3 c4 c5
    have hit := c1.seq (c2.seq (c3.seq (c4.seq c5)))
    have hk5 : cb B (((Ex.reg rKK).sub (Ex.reg rPW) : Ex NR).cc + 20)
        (max ((Ex.reg rKK).sub (Ex.reg rPW) : Ex NR).dd 1) ≤ cb B 100 2 := by
      simp only [Ex.cc, Ex.dd]; exact Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
    have i1 := ifE_spec (w := w) B eBit hitS missS S (setR S rKK (kk - pw)) p p (cb B 25000 2) _ z hS.tz
      (by decide) (by decide) (by simp only [eBit, AllLe, Ex.eval, vKK, vPW]; omega)
      (fun _ => Runs.mono hit (by simp only [cb] at hk5 ⊢; omega))
      (fun h => absurd h (by simp only [eBit, Ex.eval, vKK, vPW]; omega))
    have i2 := halvePW_spec (w := w) (setR S rKK (kk - pw)) p
      (by simp (disch := decide) only [setR_other, vT1]) (by simp (disch := decide) only [setR_other, vT2])
    simp (disch := decide) only [setR_other, vPW] at i2
    have i3 := Runs.inc (w := w) rJ (setR (setR S rKK (kk - pw)) rPW (pw / 2)) p
    simp (disch := decide) only [setR_other, vJ] at i3
    have fin : setR (setR (setR S rKK (kk - pw)) rPW (pw / 2)) rJ (j + 1) =
        setR (setR (StB ρ0 (nxB (.h t) (kk, pw, j))) rFL 1) rG3 t := by
      rw [← hSdef]
      simp only [nxB, StB, hbit, and_self, ↓reduceIte, ne_eq]
      regs_eq
    rw [fin] at i3
    refine Runs.out (Runs.mono (i1.seq (i2.seq i3)) ?_) ?_
    · simp only [cb] at *; omega
    · simp only [OB, simGates, dec_head, decide_eq_true hbit, ↓reduceIte, E_append, List.append_nil,
        List.nil_append, List.append_assoc]
  · -- miss
    have c2 := copyM_spec (w := w) B eYt eYMJ (by decide) (by decide) S p hS
      (by simp only [eYt, AllLe, Ex.eval, vY, vG3]; omega)
      (by simp only [eYMJ, AllLe, Ex.eval, vY, vM, vJ]; omega)
      (by simp only [eYt, eYMJ, Ex.eval, vY, vG3, vM, vW, vJ]; omega)
    have c3 := copyM_spec (w := w) B eYMJ eYt (by decide) (by decide) S p hS
      (by simp only [eYMJ, AllLe, Ex.eval, vY, vM, vJ]; omega)
      (by simp only [eYt, AllLe, Ex.eval, vY, vG3]; omega)
      (by simp only [eYt, eYMJ, Ex.eval, vY, vG3, vM, vW, vJ]; omega)
    simp only [eYt, eYMJ, Ex.eval, vY, vG3, vM, vW, vJ] at c2 c3
    have miss := c2.seq c3
    have e0 : setR S rKK kk = S := setR_of_eq _ _ _ vKK
    have i1 := ifE_spec (w := w) B eBit hitS missS S (setR S rKK kk) p p (cb B 25000 2) _ z hS.tz
      (by decide) (by decide) (by simp only [eBit, AllLe, Ex.eval, vKK, vPW]; omega)
      (fun h => absurd h (by simp only [eBit, Ex.eval, vKK, vPW]; omega))
      (fun _ => by rw [e0]; exact Runs.mono miss (by simp only [cb]; omega))
    rw [e0] at i1
    have i2 := halvePW_spec (w := w) S p vT1 vT2
    rw [vPW] at i2
    have i3 := Runs.inc (w := w) rJ (setR S rPW (pw / 2)) p
    simp (disch := decide) only [setR_other, vJ] at i3
    have fin : setR (setR S rPW (pw / 2)) rJ (j + 1) =
        setR (setR (StB ρ0 (nxB (.h t) (kk, pw, j))) rFL 1) rG3 t := by
      rw [← hSdef]
      simp only [nxB, StB, hbit, ↓reduceIte, ne_eq]
      regs_eq
    rw [fin] at i3
    refine Runs.out (Runs.mono (i1.seq (i2.seq i3)) ?_) ?_
    · simp only [cb] at *; omega
    · simp only [OB, simGates, dec_head, decide_eq_false hbit, Bool.false_eq_true, ↓reduceIte, E_append,
        List.append_nil, List.nil_append, List.append_assoc]

theorem scanB (hFL : ρ0 rFL = 0) (hG1 : ρ0 rG1 = 0) (hG2 : ρ0 rG2 = 0) (hG3 : ρ0 rG3 = 0)
    (hmB : m ≤ B) (gs : List (QGate m)) (a : Nat × Nat × Nat) (hok : okB K H gs a)
    (pre : List OutSym) (hw : w = pre ++ encodeQuantumGates gs) (hlen : gs.length + 1 ≤ B) :
    Runs w (scan aXs aCs aTs aHs) (StB ρ0 a) pre.length (StB ρ0 (scanFold nxB gs a)) w.length
      (cb B 30900 3) (E W (simGates m Y gs (dec a.1 a.2.1) a.2.2)) := by
  have h := scan_spec (w := w) B 30000 2 (by decide) aXs aCs aTs aHs (StB ρ0) nxB (OB Y W)
    (fun a => ((hc.setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _)
    (fun a => by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp (disch := decide) only [StB, setR_other] <;> assumption)
    hmB (okB K H) (fun g gs a h => okB_nx K H g gs a h)
    (fun gs a t p hok => aX_ok ρ0 Y W K H B hc hY hM hW hT1 hT2 hbd gs a t p hok)
    (fun gs a c t hct p hok => aC_ok ρ0 Y W K H B hc hY hM hW hT1 hT2 hbd gs a c t hct p hok)
    (fun gs a c1 c2 t h1 h2 p hok => aT_ok ρ0 Y W K H B hc hY hM hW hT1 hT2 hbd gs a c1 c2 t h1 h2 p hok)
    (fun gs a t p hok => aH_ok ρ0 Y W K H B hc hY hM hW hT1 hT2 hbd gs a t p hok)
    gs a pre hw hlen hok
  rw [scanOut_OB] at h
  exact h

end Acts

theorem okB_fold {m : Nat} (K H : Nat) :
    ∀ (gs : List (QGate m)) (a : Nat × Nat × Nat), okB K H gs a → okB K H ([] : List (QGate m)) (scanFold nxB gs a)
  | [], a, h => h
  | g :: gs, a, h => okB_fold K H gs (nxB g a) (okB_nx K H g gs a h)

theorem length_le_encode {m : Nat} : ∀ gs : List (QGate m), gs.length ≤ (encodeQuantumGates gs).length
  | [] => by simp
  | g :: gs => by
    have := length_le_encode gs
    cases g <;> simp [encodeQuantumGates, encodeQuantumGate] <;> omega


section Body
variable {n : Nat} (c : QuantumCircuit n)

def skipHdr : Stmt NR := .seq .rewind (.seq (readN rG1) (.seq (clear rG1) (.seq (readN rG1) (clear rG1))))

theorem skipHdr_spec (B : Nat) (ρ : Regs NR) (hc : Clean ρ) (hG1 : ρ rG1 = 0) (p : Nat)
    (ha : c.ancillas ≤ B) (ho : c.output.val ≤ B) :
    Runs (encodeQuantumCircuit c) skipHdr ρ p ρ (encodeHeader c.ancillas c.output.val).length
      (p + 2 + 2 * cb B 200 2 + 6 * c.ancillas + 6 * c.output.val + 4) [] := by
  have r0 := Runs.rewind (w := encodeQuantumCircuit c) ρ p
  have r1 := readN_spec (w := encodeQuantumCircuit c) B rG1 (by decide) ρ hc hG1 []
    (encodeNat c.output.val ++ OutSym.sep :: encodeQuantumGates c.gates) c.ancillas
    (by simp [encodeQuantumCircuit, encodeHeader]) ha
  have r2 := clear_spec (w := encodeQuantumCircuit c) rG1 (setR ρ rG1 c.ancillas)
    (([] : List OutSym).length + (encodeNat c.ancillas).length + 1)
  rw [setR_setR, setR_of_eq _ _ _ hG1, setR_same] at r2
  have r3 := readN_spec (w := encodeQuantumCircuit c) B rG1 (by decide) ρ hc hG1
    (encodeNat c.ancillas ++ [OutSym.sep]) (encodeQuantumGates c.gates) c.output.val
    (by simp [encodeQuantumCircuit, encodeHeader]) ho
  have r4 := clear_spec (w := encodeQuantumCircuit c) rG1 (setR ρ rG1 c.output.val)
    ((encodeNat c.ancillas ++ [OutSym.sep]).length + (encodeNat c.output.val).length + 1)
  rw [setR_setR, setR_of_eq _ _ _ hG1, setR_same] at r4
  have hp : ([] : List OutSym).length + (encodeNat c.ancillas).length + 1 =
      (encodeNat c.ancillas ++ [OutSym.sep]).length := by simp
  rw [hp] at r2
  have hp2 : (encodeNat c.ancillas ++ [OutSym.sep]).length + (encodeNat c.output.val).length + 1 =
      (encodeHeader c.ancillas c.output.val).length := by simp [encodeHeader]; omega
  rw [hp2] at r4 r3
  have r1' : Runs (encodeQuantumCircuit c) (readN rG1) ρ 0 (setR ρ rG1 c.ancillas)
      (encodeNat c.ancillas ++ [OutSym.sep]).length (cb B 200 2) [] := by rw [← hp]; exact r1
  refine Runs.out (Runs.mono (r0.seq (r1'.seq (r2.seq (r3.seq r4)))) ?_) ?_
  · omega
  · simp

def eY1 : Ex NR := .add (.const 1) (.mul (.reg rI1) (.reg rR))
def eAI2 : Ex NR := .add (.reg rA) (.reg rI2)
def eYAI2 : Ex NR := .add (.add (.reg rY) (.reg rANC)) (.reg rI2)
def copyIn : Stmt NR := loopE rI2 rC2 (.reg rN) (copyM eAI2 eYAI2)
def branchBody : Stmt NR :=
  .seq (setE rY eY1) (.seq copyIn (.seq skipHdr (.seq (setE rKK (.reg rI1)) (.seq (setE rPW (.reg rK))
    (.seq halvePW (.seq (scan aXs aCs aTs aHs) (.seq (clear rKK) (.seq (clear rPW) (.seq (clear rJ)
      (clear rY))))))))))
def branchStageM : Stmt NR := loopE rI1 rC1 (.reg rK) branchBody

theorem K_half : Kc c / 2 = if Hc c = 0 then 0 else 2 ^ (Hc c - 1) := by
  unfold Kc
  cases Hc c with
  | zero => rfl
  | succ h => simp [Nat.pow_succ]

theorem branchBody_spec (B : Nat) (hB : 100 * (n + Ac c) + 100 + (encodeQuantumCircuit c).length ≤ B)
    (k : Nat) (hk : k < Kc c) :
    Runs (encodeQuantumCircuit c) branchBody (setR (setR (G c) rI1 k) rC1 (Kc c - k))
      (encodeQuantumCircuit c).length (setR (setR (G c) rI1 k) rC1 (Kc c - k))
      (encodeQuantumCircuit c).length (cb B 40000 3)
      (E (n + Ac c) (branchGates n c.ancillas (Ac c) (1 + k * Rc c) c.gates (bitsOf (Hc c) k))) := by
  obtain ⟨L1, L2, L3, L4, L5, L6, L7, L8, L9, L10, L11, L12, L13, L14⟩ := lay c
  have LP := lay_prod c
  have f3 : k * Rc c + Rc c ≤ Kc c * Rc c := mul_add_le_mul hk
  have hKA : Kc c ≤ Ac c := by
    have := Nat.le_mul_of_pos_right (Kc c) (show 0 < Rc c by omega); omega
  have hgl := length_le_encode c.gates
  have hwl : (encodeQuantumCircuit c).length = (encodeHeader c.ancillas c.output.val).length +
      (encodeQuantumGates c.gates).length := by simp [encodeQuantumCircuit]
  generalize hL : (encodeQuantumCircuit c).length = L at *
  have hz : ∀ r : Rg, 15 ≤ r.val → r ≠ rI1 → r ≠ rC1 → setR (setR (G c) rI1 k) rC1 (Kc c - k) r = 0 :=
    fun r h a b => by rw [setR_other _ _ b, setR_other _ _ a]; exact G_hi c r h
  have hσc : Clean (setR (setR (G c) rI1 k) rC1 (Kc c - k)) :=
    ((G_clean c).setR _ (by decide) _).setR _ (by decide) _
  generalize hσ : setR (setR (G c) rI1 k) rC1 (Kc c - k) = σ at hz hσc
  have zY : σ rY = 0 := hz rY (by decide) (by decide) (by decide)
  have zT1 : σ rT1 = 0 := hz rT1 (by decide) (by decide) (by decide)
  have zT2 : σ rT2 = 0 := hz rT2 (by decide) (by decide) (by decide)
  have zFL : σ rFL = 0 := hz rFL (by decide) (by decide) (by decide)
  have zG1 : σ rG1 = 0 := hz rG1 (by decide) (by decide) (by decide)
  have zG2 : σ rG2 = 0 := hz rG2 (by decide) (by decide) (by decide)
  have zG3 : σ rG3 = 0 := hz rG3 (by decide) (by decide) (by decide)
  have zKK : σ rKK = 0 := hz rKK (by decide) (by decide) (by decide)
  have zPW : σ rPW = 0 := hz rPW (by decide) (by decide) (by decide)
  have zJ : σ rJ = 0 := hz rJ (by decide) (by decide) (by decide)
  have zI2 : σ rI2 = 0 := hz rI2 (by decide) (by decide) (by decide)
  have zC2 : σ rC2 = 0 := hz rC2 (by decide) (by decide) (by decide)
  have vI1 : σ rI1 = k := by rw [← hσ]; simp (disch := decide) only [setR_other, setR_same]
  have vR : σ rR = Rc c := by rw [← hσ]; simp (disch := decide) only [setR_other, G_R]
  have vA : σ rA = Ac c := by rw [← hσ]; simp (disch := decide) only [setR_other, G_A]
  have vANC : σ rANC = c.ancillas := by rw [← hσ]; simp (disch := decide) only [setR_other, G_ANC]
  have vN : σ rN = n := by rw [← hσ]; simp (disch := decide) only [setR_other, G_N]
  have vK : σ rK = Kc c := by rw [← hσ]; simp (disch := decide) only [setR_other, G_K]
  have vM : σ rM = Mc c := by rw [← hσ]; simp (disch := decide) only [setR_other, G_M]
  have vW : σ rW = n + Ac c := by rw [← hσ]; simp (disch := decide) only [setR_other, G_W]
  clear hσ hz
  -- 1. Y := 1 + k R
  have s1 := setE_spec (w := encodeQuantumCircuit c) B rY (by decide) eY1 (by decide) σ L hσc
    (by simp only [eY1, AllLe, Ex.eval, vI1, vR]; omega) (by omega)
  simp only [eY1, Ex.eval, vI1, vR] at s1
  generalize hYd : 1 + k * Rc c = Y at s1
  generalize hσ1 : setR σ rY Y = σ1 at s1
  have c1 : Clean σ1 := by rw [← hσ1]; exact hσc.setR _ (by decide) _
  have u : ∀ r : Rg, r ≠ rY → σ1 r = σ r := fun r h => by rw [← hσ1, setR_other _ _ h]
  have wY : σ1 rY = Y := by rw [← hσ1, setR_same]
  have wA : σ1 rA = Ac c := by rw [u _ (by decide), vA]
  have wANC : σ1 rANC = c.ancillas := by rw [u _ (by decide), vANC]
  have wN : σ1 rN = n := by rw [u _ (by decide), vN]
  have wW : σ1 rW = n + Ac c := by rw [u _ (by decide), vW]
  have wI2 : σ1 rI2 = 0 := by rw [u _ (by decide), zI2]
  have wC2 : σ1 rC2 = 0 := by rw [u _ (by decide), zC2]
  -- 2. copy the input
  have s2 := loopE_spec (w := encodeQuantumCircuit c) B rI2 rC2 (by decide) (by decide) (by decide)
    (.reg rN) (by decide) (copyM eAI2 eYAI2) σ1 L c1 wI2 wC2
    (by simp only [AllLe, wN]; omega) 6000 2 (by decide)
    (fun i => E (n + Ac c) (copyG (Ac c + i) (Y + c.ancillas + i)))
    (by
      intro i hi
      simp only [Ex.eval, wN] at hi ⊢
      have cc := (c1.setR rI2 (by decide) i).setR rC2 (by decide) (n - i)
      have e := copyM_spec (w := encodeQuantumCircuit c) B eAI2 eYAI2 (by decide) (by decide) _ L cc
        (by simp (disch := decide) only [eAI2, AllLe, Ex.eval, setR_other, setR_same, wA]; omega)
        (by simp (disch := decide) only [eYAI2, AllLe, Ex.eval, setR_other, setR_same, wY, wANC]; omega)
        (by simp (disch := decide) only [eAI2, eYAI2, Ex.eval, setR_other, setR_same, wY, wANC, wA, wW]
            omega)
      simp (disch := decide) only [eAI2, eYAI2, Ex.eval, setR_other, setR_same, wY, wANC, wA, wW] at e
      exact e)
  simp only [Ex.eval, wN] at s2
  -- 3. skip the header
  have s3 := skipHdr_spec c B σ1 c1 (by rw [u _ (by decide), zG1]) L (by omega)
    (by have := c.output.isLt; omega)
  -- 4. KK := k, PW := K, halve
  have s4 := setE_spec (w := encodeQuantumCircuit c) B rKK (by decide) (.reg rI1) (by decide) σ1
    (encodeHeader c.ancillas c.output.val).length c1
    (by simp only [AllLe]; rw [u _ (by decide), vI1]; omega) (by rw [u _ (by decide), zKK]; omega)
  simp only [Ex.eval] at s4
  rw [u _ (by decide), vI1] at s4
  have c2 := c1.setR rKK (by decide) k
  have s5 := setE_spec (w := encodeQuantumCircuit c) B rPW (by decide) (.reg rK) (by decide) _
    (encodeHeader c.ancillas c.output.val).length c2
    (by simp (disch := decide) only [AllLe, setR_other]; rw [u _ (by decide), vK]; omega)
    (by simp (disch := decide) only [setR_other]; rw [u _ (by decide), zPW]; omega)
  simp (disch := decide) only [Ex.eval, setR_other] at s5
  rw [u _ (by decide), vK] at s5
  have s6 := halvePW_spec (w := encodeQuantumCircuit c) (setR (setR σ1 rKK k) rPW (Kc c))
    (encodeHeader c.ancillas c.output.val).length
    (by simp (disch := decide) only [setR_other]; rw [u _ (by decide), zT1])
    (by simp (disch := decide) only [setR_other]; rw [u _ (by decide), zT2])
  simp only [setR_same, setR_setR] at s6
  have eSt : setR (setR σ1 rKK k) rPW (Kc c / 2) = StB σ1 (k, Kc c / 2, 0) := by
    unfold StB; symm; exact setR_of_eq _ _ _ (by
      simp (disch := decide) only [setR_other]; rw [u _ (by decide), zJ])
  rw [eSt] at s6
  -- 5. scan
  have hok : okB (Kc c) (Hc c) c.gates (k, Kc c / 2, 0) :=
    ⟨by dsimp only; omega, by dsimp only; exact Nat.div_le_self _ _, by dsimp only; unfold Hc; omega⟩
  have s7 := scanB (w := encodeQuantumCircuit c) σ1 Y (n + Ac c) (Kc c) (Hc c) B c1 wY
    (by rw [u _ (by decide), vM]; rfl) (by rw [u _ (by decide), vW]) (by rw [u _ (by decide), zT1])
    (by rw [u _ (by decide), zT2]) (by unfold Mc at *; omega)
    (by rw [u _ (by decide), zFL]) (by rw [u _ (by decide), zG1]) (by rw [u _ (by decide), zG2])
    (by rw [u _ (by decide), zG3]) (by unfold Mc at *; omega) c.gates (k, Kc c / 2, 0) hok
    (encodeHeader c.ancillas c.output.val) (by simp [encodeQuantumCircuit]) (by omega)
  rw [hL] at s7
  have hfold := okB_fold (Kc c) (Hc c) c.gates _ hok
  generalize hF : scanFold nxB c.gates (k, Kc c / 2, 0) = F at s7 hfold
  obtain ⟨g1, g2, g3⟩ := hfold
  simp only [hCount] at g3
  -- 6. clears
  have s8 := clear_spec (w := encodeQuantumCircuit c) rKK (StB σ1 F) L
  have s9 := clear_spec (w := encodeQuantumCircuit c) rPW (setR (StB σ1 F) rKK 0) L
  have s10 := clear_spec (w := encodeQuantumCircuit c) rJ (setR (setR (StB σ1 F) rKK 0) rPW 0) L
  have s11 := clear_spec (w := encodeQuantumCircuit c) rY (setR (setR (setR (StB σ1 F) rKK 0) rPW 0) rJ 0) L
  have fin : setR (setR (setR (setR (StB σ1 F) rKK 0) rPW 0) rJ 0) rY 0 = σ := by
    rw [← hσ1]; unfold StB
    funext r; simp only [setR]
    by_cases a1 : r = rY
    · subst a1; simp (config := {decide := true}) [zY]
    · by_cases a2 : r = rJ
      · subst a2; simp (config := {decide := true}) [zJ]
      · by_cases a3 : r = rPW
        · subst a3; simp (config := {decide := true}) [zPW]
        · by_cases a4 : r = rKK
          · subst a4; simp (config := {decide := true}) [zKK]
          · simp [a1, a2, a3, a4]
  rw [fin] at s11
  simp (disch := decide) only [StB, setR_other, setR_same] at s8 s9 s10 s11
  rw [wY] at s11
  have all := s1.seq (s2.seq (s3.seq (s4.seq (s5.seq (s6.seq (s7.seq (s8.seq (s9.seq (s10.seq s11)))))))))
  refine Runs.out (Runs.mono all ?_) ?_
  · have hp2 : (B + 1) ^ 2 ≤ (B + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
    have hp1 : B + 1 ≤ (B + 1) ^ 2 := by
      have := Nat.pow_le_pow_right (show 0 < B + 1 by omega) (show 1 ≤ 2 by omega); simpa using this
    have hKB : Kc c / 2 ≤ B := Nat.le_trans (Nat.div_le_self _ _) (by omega)
    simp (config := {decide := true}) only [cb, Ex.cc, Ex.dd, Nat.max_def, Nat.reduceAdd, ↓reduceIte,
      Nat.pow_one]
    have := c.output.isLt
    have hY : Y ≤ B := by omega
    omega
  · simp only [branchGates, E_append, E_flatMap, List.append_nil, List.nil_append, List.append_assoc]
    rw [bitsOf_eq_dec, ← K_half]

theorem branchStage_spec (B : Nat) (hB : 100 * (n + Ac c) + 100 + (encodeQuantumCircuit c).length ≤ B) :
    Runs (encodeQuantumCircuit c) branchStageM (G c) (encodeQuantumCircuit c).length (G c)
      (encodeQuantumCircuit c).length (cb B 40100 4)
      (E (n + Ac c) (branchStage n c.ancillas (Ac c) (Rc c) (Kc c) c.gates (bitsOf (Hc c)))) := by
  have hKA : Kc c ≤ Ac c := by
    have := (lay c).2.2.2.2.1; have := lay_prod c
    have := Nat.le_mul_of_pos_right (Kc c) (show 0 < Rc c by unfold Rc; omega); omega
  unfold branchStage
  rw [E_flatMap]
  have h := loopE_spec (w := encodeQuantumCircuit c) B rI1 rC1 (by decide) (by decide) (by decide)
    (.reg rK) (by decide) branchBody (G c) _ (G_clean c) (G_hi c _ (by decide)) (G_hi c _ (by decide))
    (by simp only [AllLe, G_K]; omega) 40000 3 (by decide)
    (fun k => E (n + Ac c) (branchGates n c.ancillas (Ac c) (1 + k * Rc c) c.gates (bitsOf (Hc c) k)))
    (by
      intro k hk
      simp only [Ex.eval, G_K] at hk ⊢
      exact branchBody_spec c B hB k hk)
  simp only [Ex.eval, G_K] at h
  exact h.mono (cb_c (by simp [Ex.cc]))

end Body

end RM
end PvsBQP
