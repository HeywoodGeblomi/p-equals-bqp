import RMGate

/-!
# Reading numerals, register assignment, and the gate scanner

`scan aX aC aT aH` walks over `encodeQuantumGates gs` in the buffer, parses each gate's
fields into `rG1 rG2 rG3`, and runs the matching action.
-/

namespace PvsBQP
namespace RM

abbrev rFL : Rg := 55
abbrev rG1 : Rg := 56
abbrev rG2 : Rg := 57
abbrev rG3 : Rg := 58

section Read
variable {w : List OutSym}

def readN (x : Rg) : Stmt NR := readNat x rRp rRt rRf

theorem readcost (B v : Nat) (hv : v ≤ B) :
    6 * (0 + 0 + 0) + 12 + ((encodeNatBits v).length + 1) * (31 * 2 ^ (encodeNatBits v).length + 15) +
      6 * 2 ^ (encodeNatBits v).length ≤ cb B 200 2 := by
  have hL := encodeNatBits_len_le v
  have hP := encodeNatBits_len_pow v
  generalize (encodeNatBits v).length = L at *
  generalize 2 ^ L = P at *
  have h1 : (L + 1) * (31 * P + 15) ≤ (B + 1) * (62 * (B + 1)) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : (B + 1) * (62 * (B + 1)) = 62 * ((B + 1) * (B + 1)) := by
    rw [Nat.mul_left_comm]
  unfold cb
  rw [Nat.pow_two]
  have h3 : B + 1 ≤ (B + 1) * (B + 1) := Nat.le_mul_of_pos_right _ (by omega)
  generalize (B + 1) * (B + 1) = Z at *
  omega

theorem readN_spec (B : Nat) (x : Rg) (hx : x ∉ scratch) (ρ : Regs NR) (hc : Clean ρ) (hx0 : ρ x = 0)
    (pre rest : List OutSym) (v : Nat) (hw : w = pre ++ (encodeNat v ++ OutSym.sep :: rest))
    (hv : v ≤ B) :
    Runs w (readN x) ρ pre.length (setR ρ x v) (pre.length + (encodeNat v).length + 1) (cb B 200 2) [] := by
  have sub : ∀ r ∈ [rRp, rRt, rRf], r ∈ scratch := by decide
  have ne : ∀ r ∈ [rRp, rRt, rRf], x ≠ r := fun r hr e => hx (by rw [e]; exact sub r hr)
  have h := readNat_spec (w := w) x rRp rRt rRf (ne _ (by simp)) (ne _ (by simp)) (ne _ (by simp))
    (by decide) (by decide) (by decide) pre rest v hw ρ (hc _ (by decide))
  have zp : ρ rRp = 0 := hc _ (by decide)
  have zf : ρ rRf = 0 := hc _ (by decide)
  rw [hx0, zp, zf] at h
  rw [setR_of_eq _ rRp 0 (by rw [setR_other _ _ (Ne.symm (ne _ (by simp)))]; exact zp),
    setR_of_eq _ rRf 0 (by rw [setR_other _ _ (Ne.symm (ne _ (by simp)))]; exact zf)] at h
  have hl : (encodeNat v).length = (encodeNatBits v).length := by simp [encodeNat]
  rw [hl]
  exact h.mono (readcost B v hv)

/-- `r := e` for a non-scratch register `r`. -/
def setE (r : Rg) (e : Ex NR) : Stmt NR := .seq (e.into rAT tmps) (.seq (clear r) (move rAT r))

theorem setE_spec (B : Nat) (r : Rg) (hr : r ∉ scratch) (e : Ex NR) (hg : Good e) (ρ : Regs NR)
    (p : Nat) (hc : Clean ρ) (hl : e.AllLe ρ B) (hrB : ρ r ≤ B) :
    Runs w (setE r e) ρ p (setR ρ r (e.eval ρ)) p (cb B (e.cc + 20) (max e.dd 1)) [] := by
  have hrA : r ≠ rAT := fun h => hr (by rw [h]; decide)
  have zA : ρ rAT = 0 := hc _ (by decide)
  have h1 := intoT (w := w) B e rAT ρ p (by decide) hg.2 (hg.out _ (by decide) _ tmps_sub) zA hc.tz hl
  have h2 := clear_spec (w := w) r (setR ρ rAT (e.eval ρ)) p
  have h3 := move_spec (w := w) rAT r (Ne.symm hrA) (setR (setR ρ rAT (e.eval ρ)) r 0) p
  rw [setR_other _ _ hrA] at h2
  have v1 : setR (setR ρ rAT (e.eval ρ)) r 0 rAT = e.eval ρ := by
    rw [setR_other _ _ (Ne.symm hrA), setR_same]
  rw [v1, setR_same, Nat.zero_add] at h3
  have fin : setR (setR (setR (setR ρ rAT (e.eval ρ)) r 0) rAT 0) r (e.eval ρ) = setR ρ r (e.eval ρ) := by
    rw [setR_comm _ hrA, setR_setR, setR_setR, setR_of_eq _ rAT 0 zA]
  rw [fin] at h3
  refine ((h1.seq (h2.seq h3)).mono ?_).out (by simp)
  have hv := Ex.eval_le e hl
  have a1 : cb B e.cc e.dd ≤ cb B e.cc (max e.dd 1) := cb_d (by omega)
  have a2 : 6 * ρ r + 2 + (7 * e.eval ρ + 2) ≤ cb B 20 (max e.dd 1) :=
    Nat.le_trans (show 6 * ρ r + 2 + (7 * e.eval ρ + 2) ≤ cb B 20 1 by
      unfold cb; rw [Nat.pow_one]; omega) (cb_d (by omega))
  rw [← cb_add]; omega

end Read

section Scan
variable {w : List OutSym}

def scanBody (aX aC aT aH : Stmt NR) : Stmt NR :=
  .ifSym none (.dec rFL)
   (.ifSym (some .gX) (.seq .adv (.seq (readN rG3) (.seq aX (clear rG3))))
    (.ifSym (some .gCNOT) (.seq .adv (.seq (readN rG1) (.seq (readN rG3) (.seq aC (.seq (clear rG1) (clear rG3))))))
     (.ifSym (some .gToffoli) (.seq .adv (.seq (readN rG1) (.seq (readN rG2) (.seq (readN rG3)
        (.seq aT (.seq (clear rG1) (.seq (clear rG2) (clear rG3))))))))
      (.seq .adv (.seq (readN rG3) (.seq aH (clear rG3)))))))

def scan (aX aC aT aH : Stmt NR) : Stmt NR := .seq (.inc rFL) (.whileNZ rFL (scanBody aX aC aT aH))

def scanOut {m : Nat} {α : Type} (O : QGate m → α → List OutSym) (nx : QGate m → α → α) :
    List (QGate m) → α → List OutSym
  | [], _ => []
  | g :: gs, a => O g a ++ scanOut O nx gs (nx g a)

def scanFold {m : Nat} {α : Type} (nx : QGate m → α → α) : List (QGate m) → α → α
  | [], a => a
  | g :: gs, a => scanFold nx gs (nx g a)

theorem restore3 (ρ0 : Regs NR) (t : Nat) (h3 : ρ0 rG3 = 0) : setR (setR ρ0 rG3 t) rG3 0 = ρ0 := by
  rw [setR_setR, setR_of_eq _ _ _ h3]

theorem restore13 (ρ0 : Regs NR) (c t : Nat) (h1 : ρ0 rG1 = 0) (h3 : ρ0 rG3 = 0) :
    setR (setR (setR (setR ρ0 rG1 c) rG3 t) rG1 0) rG3 0 = ρ0 := by
  funext j
  simp only [setR]
  by_cases j3 : j = rG3
  · rw [j3]; simp (config := {decide := true}) [h3]
  · by_cases j1 : j = rG1
    · rw [j1]; simp (config := {decide := true}) [h1]
    · simp [j1, j3]

theorem restore123 (ρ0 : Regs NR) (c1 c2 t : Nat) (h1 : ρ0 rG1 = 0) (h2 : ρ0 rG2 = 0) (h3 : ρ0 rG3 = 0) :
    setR (setR (setR (setR (setR (setR ρ0 rG1 c1) rG2 c2) rG3 t) rG1 0) rG2 0) rG3 0 = ρ0 := by
  funext j
  simp only [setR]
  by_cases j3 : j = rG3
  · rw [j3]; simp (config := {decide := true}) [h3]
  · by_cases j2 : j = rG2
    · rw [j2]; simp (config := {decide := true}) [h2]
    · by_cases j1 : j = rG1
      · rw [j1]; simp (config := {decide := true}) [h1]
      · simp [j1, j2, j3]

theorem buf_at (pre rest : List OutSym) (s : OutSym) : (pre ++ s :: rest)[pre.length]? = some s := by simp

theorem buf_adv (pre rest : List OutSym) (s : OutSym) :
    min (pre.length + 1) (pre ++ s :: rest).length = (pre ++ [s]).length := by simp

theorem scan_spec {m : Nat} {α : Type} (B ca d : Nat) (hd : 2 ≤ d) (aX aC aT aH : Stmt NR)
    (St : α → Regs NR) (nx : QGate m → α → α) (O : QGate m → α → List OutSym)
    (hStc : ∀ a, Clean (St a)) (hSt0 : ∀ a, St a rFL = 0 ∧ St a rG1 = 0 ∧ St a rG2 = 0 ∧ St a rG3 = 0)
    (hm : m ≤ B) (ok : List (QGate m) → α → Prop)
    (hnx : ∀ g gs a, ok (g :: gs) a → ok gs (nx g a))
    (hX : ∀ gs a (t : Fin m) p, ok (.x t :: gs) a → Runs w aX (setR (setR (St a) rFL 1) rG3 t) p
      (setR (setR (St (nx (.x t) a)) rFL 1) rG3 t) p (cb B ca d) (O (.x t) a))
    (hC : ∀ gs a (c t : Fin m) (h : c ≠ t) p, ok (.cnot c t h :: gs) a → Runs w aC (setR (setR (setR (St a) rFL 1) rG1 c) rG3 t) p
      (setR (setR (setR (St (nx (.cnot c t h) a)) rFL 1) rG1 c) rG3 t) p (cb B ca d) (O (.cnot c t h) a))
    (hT : ∀ gs a (c1 c2 t : Fin m) (h1 : c1 ≠ t) (h2 : c2 ≠ t) p,
      ok (.toffoli c1 c2 t h1 h2 :: gs) a → Runs w aT (setR (setR (setR (setR (St a) rFL 1) rG1 c1) rG2 c2) rG3 t) p
        (setR (setR (setR (setR (St (nx (.toffoli c1 c2 t h1 h2) a)) rFL 1) rG1 c1) rG2 c2) rG3 t) p
        (cb B ca d) (O (.toffoli c1 c2 t h1 h2) a))
    (hH : ∀ gs a (t : Fin m) p, ok (.h t :: gs) a → Runs w aH (setR (setR (St a) rFL 1) rG3 t) p
      (setR (setR (St (nx (.h t) a)) rFL 1) rG3 t) p (cb B ca d) (O (.h t) a))
    (gs : List (QGate m)) (a : α) (pre : List OutSym) (hw : w = pre ++ encodeQuantumGates gs)
    (hlen : gs.length + 1 ≤ B) (hok : ok gs a) :
    Runs w (scan aX aC aT aH) (St a) pre.length (St (scanFold nx gs a)) w.length
      (cb B (ca + 900) (d + 1)) (scanOut O nx gs a) := by
  let F := scanFold nx gs a
  let C := cb B (ca + 800) d
  have hC800 : cb B ca d + cb B 800 2 ≤ C := by
    simp only [C]; rw [← cb_add]; exact Nat.add_le_add (Nat.le_refl _) (cb_d hd)
  have hcB : 6 * B + 2 ≤ cb B 8 1 := cb_lin (B := B) 6 2 (Nat.le_refl B)
  have hcB2 : cb B 8 1 ≤ cb B 8 2 := cb_d (by omega)
  have big : 3 * cb B 200 2 + 3 * cb B 8 2 + 30 ≤ cb B 800 2 := by
    unfold cb; have := one_le_pw B 2; omega
  have hS : ∀ a, Clean (setR (St a) rFL 1) := fun a => (hStc a).setR rFL (by decide) 1
  let Inv : Nat → List (QGate m) × α → Regs NR → Nat → Prop := fun n ga ρ p =>
    scanFold nx ga.1 ga.2 = F ∧ ok ga.1 ga.2 ∧
    ((n = ga.1.length + 1 ∧ ρ = setR (St ga.2) rFL 1 ∧ ∃ pre, w = pre ++ encodeQuantumGates ga.1 ∧ p = pre.length) ∨
     (n = 0 ∧ ga.1 = [] ∧ ρ = St ga.2 ∧ p = w.length))
  have hz : ∀ ga ρ p, Inv 0 ga ρ p → ρ rFL = 0 ∧ scanOut O nx ga.1 ga.2 = [] := by
    intro ga ρ p ⟨_, _, h⟩
    rcases h with ⟨h, _⟩ | ⟨_, h1, h2, _⟩
    · omega
    · rw [h2, h1]; exact ⟨(hSt0 _).1, rfl⟩
  have hs : ∀ n ga ρ p, Inv (n + 1) ga ρ p → ρ rFL ≠ 0 ∧ ∃ ga' ρ' p' o, Inv n ga' ρ' p' ∧
      Runs w (scanBody aX aC aT aH) ρ p ρ' p' C o ∧ scanOut O nx ga.1 ga.2 = o ++ scanOut O nx ga'.1 ga'.2 := by
    intro n ⟨gs, a⟩ ρ p ⟨hF, hO, h⟩
    rcases h with ⟨hn, hρ, pre, hw, hp⟩ | ⟨h, _⟩
    case inr => omega
    subst hρ hp
    refine ⟨by rw [setR_same]; omega, ?_⟩
    have z0 := hSt0 a
    cases gs with
    | nil =>
      simp only [encodeQuantumGates, List.append_nil] at hw
      have hnone : w[pre.length]? = none := by rw [hw]; simp
      refine ⟨([], a), St a, pre.length, [], ⟨hF, hO, Or.inr ⟨by simp at hn; omega, rfl, rfl, by rw [hw]⟩⟩,
        ?_, rfl⟩
      have h := Runs.dec (w := w) rFL (setR (St a) rFL 1) pre.length
      rw [setR_same, setR_setR, setR_of_eq _ _ _ z0.1] at h
      exact (Runs.ifSymT hnone h).mono (Nat.le_trans (by omega) (Nat.le_trans (le_cb B 4 d) (cb_c (by omega))))
    | cons g gs' =>
      have hn' : n = gs'.length + 1 := by simp at hn; omega
      have hpos : ∀ pre', w = pre' ++ encodeQuantumGates gs' → pre'.length = pre.length + (encodeQuantumGate g).length →
          Inv n (gs', nx g a) (setR (St (nx g a)) rFL 1) pre'.length :=
        fun pre' h1 _ => ⟨hF, hnx _ _ _ hO, Or.inl ⟨hn', rfl, pre', h1, rfl⟩⟩
      cases g with
      | x t =>
        have hw' : w = pre ++ (OutSym.gX :: (encodeNat t.val ++ OutSym.sep :: encodeQuantumGates gs')) := by
          rw [hw]; simp [encodeQuantumGates, encodeQuantumGate]
        have r1 := readN_spec (w := w) B rG3 (by decide) (setR (St a) rFL 1) (hS a)
          (by rw [setR_other _ _ (by decide)]; exact z0.2.2.2) (pre ++ [.gX]) (encodeQuantumGates gs') t.val
          (by rw [hw']; simp) (by omega)
        have r2 := hX gs' a t ((pre ++ [OutSym.gX]).length + (encodeNat t.val).length + 1) hO
        have r3 := clear_spec (w := w) rG3 (setR (setR (St (nx (.x t) a)) rFL 1) rG3 t)
          ((pre ++ [OutSym.gX]).length + (encodeNat t.val).length + 1)
        rw [setR_same, restore3 _ _ (by rw [setR_other _ _ (by decide)]; exact (hSt0 _).2.2.2)] at r3
        have hadv := Runs.adv (w := w) (setR (St a) rFL 1) pre.length
        rw [hw', buf_adv, ← hw'] at hadv
        have body := hadv.seq (r1.seq (r2.seq r3))
        have hp : (pre ++ [OutSym.gX]).length + (encodeNat t.val).length + 1 =
            (pre ++ encodeQuantumGate (QGate.x t)).length := by simp [encodeQuantumGate]; omega
        rw [hp] at body
        refine ⟨(gs', nx (.x t) a), setR (St (nx (.x t) a)) rFL 1, (pre ++ encodeQuantumGate (QGate.x t)).length,
          O (.x t) a, hpos _ (by rw [hw]; simp [encodeQuantumGates]) (by simp), ?_, by simp [scanOut]⟩
        unfold scanBody
        refine (Runs.ifSymF (by rw [hw', buf_at]; simp) (Runs.ifSymT (by rw [hw', buf_at])
          (body.out (by simp)))).mono ?_
        have : t.val ≤ B := by omega
        have := hcB; have := hcB2
        omega
      | cnot c t hct =>
        have hw' : w = pre ++ (OutSym.gCNOT :: (encodeNat c.val ++ OutSym.sep ::
            (encodeNat t.val ++ OutSym.sep :: encodeQuantumGates gs'))) := by
          rw [hw]; simp [encodeQuantumGates, encodeQuantumGate]
        have r1 := readN_spec (w := w) B rG1 (by decide) (setR (St a) rFL 1) (hS a)
          (by rw [setR_other _ _ (by decide)]; exact z0.2.1) (pre ++ [.gCNOT])
          (encodeNat t.val ++ OutSym.sep :: encodeQuantumGates gs') c.val (by rw [hw']; simp) (by omega)
        have q1 : (pre ++ [OutSym.gCNOT]).length + (encodeNat c.val).length + 1 =
            (pre ++ [OutSym.gCNOT] ++ encodeNat c.val ++ [OutSym.sep]).length := by simp; omega
        rw [q1] at r1
        have r2 := readN_spec (w := w) B rG3 (by decide) (setR (setR (St a) rFL 1) rG1 c.val)
          ((hS a).setR _ (by decide) _)
          (by rw [setR_other _ _ (by decide), setR_other _ _ (by decide)]; exact z0.2.2.2)
          (pre ++ [OutSym.gCNOT] ++ encodeNat c.val ++ [OutSym.sep]) (encodeQuantumGates gs') t.val
          (by rw [hw']; simp) (by omega)
        let P := (pre ++ [OutSym.gCNOT] ++ encodeNat c.val ++ [OutSym.sep]).length + (encodeNat t.val).length + 1
        have r3 := hC gs' a c t hct P hO
        have z' := hStc (nx (.cnot c t hct) a)
        have z0' := hSt0 (nx (.cnot c t hct) a)
        have r4 := clear_spec (w := w) rG1 (setR (setR (setR (St (nx (.cnot c t hct) a)) rFL 1) rG1 c) rG3 t) P
        have r5 := clear_spec (w := w) rG3 (setR (setR (setR (setR (St (nx (.cnot c t hct) a)) rFL 1) rG1 c) rG3 t) rG1 0) P
        have v4 : setR (setR (setR (St (nx (.cnot c t hct) a)) rFL 1) rG1 c) rG3 t rG1 = c := by
          rw [setR_other _ _ (by decide), setR_same]
        have v5 : setR (setR (setR (setR (St (nx (.cnot c t hct) a)) rFL 1) rG1 c) rG3 t) rG1 0 rG3 = t := by
          rw [setR_other _ _ (by decide), setR_same]
        rw [v4] at r4
        rw [v5, restore13 _ _ _ (by rw [setR_other _ _ (by decide)]; exact z0'.2.1)
          (by rw [setR_other _ _ (by decide)]; exact z0'.2.2.2)] at r5
        have hadv := Runs.adv (w := w) (setR (St a) rFL 1) pre.length
        rw [hw', buf_adv, ← hw'] at hadv
        have body := hadv.seq (r1.seq (r2.seq (r3.seq (r4.seq r5))))
        have hp : P = (pre ++ encodeQuantumGate (QGate.cnot c t hct)).length := by
          simp [P, encodeQuantumGate]; omega
        rw [hp] at body
        refine ⟨(gs', nx (.cnot c t hct) a), setR (St (nx (.cnot c t hct) a)) rFL 1,
          (pre ++ encodeQuantumGate (QGate.cnot c t hct)).length,
          O (.cnot c t hct) a, hpos _ (by rw [hw]; simp [encodeQuantumGates]) (by simp), ?_, by simp [scanOut]⟩
        unfold scanBody
        refine (Runs.ifSymF (by rw [hw', buf_at]; simp) (Runs.ifSymF (by rw [hw', buf_at]; simp)
          (Runs.ifSymT (by rw [hw', buf_at]) (body.out (by simp))))).mono ?_
        have : c.val ≤ B := by omega
        have : t.val ≤ B := by omega
        omega
      | toffoli c1 c2 t h1 h2 =>
        have hw' : w = pre ++ (OutSym.gToffoli :: (encodeNat c1.val ++ OutSym.sep ::
            (encodeNat c2.val ++ OutSym.sep :: (encodeNat t.val ++ OutSym.sep :: encodeQuantumGates gs')))) := by
          rw [hw]; simp [encodeQuantumGates, encodeQuantumGate]
        have r1 := readN_spec (w := w) B rG1 (by decide) (setR (St a) rFL 1) (hS a)
          (by rw [setR_other _ _ (by decide)]; exact z0.2.1) (pre ++ [.gToffoli])
          (encodeNat c2.val ++ OutSym.sep :: (encodeNat t.val ++ OutSym.sep :: encodeQuantumGates gs'))
          c1.val (by rw [hw']; simp) (by omega)
        let pre2 := pre ++ [OutSym.gToffoli] ++ encodeNat c1.val ++ [OutSym.sep]
        have q1 : (pre ++ [OutSym.gToffoli]).length + (encodeNat c1.val).length + 1 = pre2.length := by
          simp [pre2]; omega
        rw [q1] at r1
        have r2 := readN_spec (w := w) B rG2 (by decide) (setR (setR (St a) rFL 1) rG1 c1.val)
          ((hS a).setR _ (by decide) _)
          (by rw [setR_other _ _ (by decide), setR_other _ _ (by decide)]; exact z0.2.2.1)
          pre2 (encodeNat t.val ++ OutSym.sep :: encodeQuantumGates gs') c2.val
          (by rw [hw']; simp [pre2]) (by omega)
        let pre3 := pre2 ++ encodeNat c2.val ++ [OutSym.sep]
        have q2 : pre2.length + (encodeNat c2.val).length + 1 = pre3.length := by simp [pre3]; omega
        rw [q2] at r2
        have r3 := readN_spec (w := w) B rG3 (by decide) (setR (setR (setR (St a) rFL 1) rG1 c1.val) rG2 c2.val)
          (((hS a).setR _ (by decide) _).setR _ (by decide) _)
          (by rw [setR_other _ _ (by decide), setR_other _ _ (by decide), setR_other _ _ (by decide)]
              exact z0.2.2.2)
          pre3 (encodeQuantumGates gs') t.val (by rw [hw']; simp [pre3, pre2]) (by omega)
        let P := pre3.length + (encodeNat t.val).length + 1
        have r4 := hT gs' a c1 c2 t h1 h2 P hO
        let ρ0 := setR (St (nx (.toffoli c1 c2 t h1 h2) a)) rFL 1
        have z0' := hSt0 (nx (.toffoli c1 c2 t h1 h2) a)
        have r5 := clear_spec (w := w) rG1 (setR (setR (setR ρ0 rG1 c1) rG2 c2) rG3 t) P
        have r6 := clear_spec (w := w) rG2 (setR (setR (setR (setR ρ0 rG1 c1) rG2 c2) rG3 t) rG1 0) P
        have r7 := clear_spec (w := w) rG3
          (setR (setR (setR (setR (setR ρ0 rG1 c1) rG2 c2) rG3 t) rG1 0) rG2 0) P
        have v5 : setR (setR (setR ρ0 rG1 c1) rG2 c2) rG3 t rG1 = c1 := by
          rw [setR_other _ _ (by decide), setR_other _ _ (by decide), setR_same]
        have v6 : setR (setR (setR (setR ρ0 rG1 c1) rG2 c2) rG3 t) rG1 0 rG2 = c2 := by
          rw [setR_other _ _ (by decide), setR_other _ _ (by decide), setR_same]
        have v7 : setR (setR (setR (setR (setR ρ0 rG1 c1) rG2 c2) rG3 t) rG1 0) rG2 0 rG3 = t := by
          rw [setR_other _ _ (by decide), setR_other _ _ (by decide), setR_same]
        rw [v5] at r5; rw [v6] at r6
        rw [v7, restore123 _ _ _ _ (by simp only [ρ0]; rw [setR_other _ _ (by decide)]; exact z0'.2.1)
          (by simp only [ρ0]; rw [setR_other _ _ (by decide)]; exact z0'.2.2.1)
          (by simp only [ρ0]; rw [setR_other _ _ (by decide)]; exact z0'.2.2.2)] at r7
        have hadv := Runs.adv (w := w) (setR (St a) rFL 1) pre.length
        rw [hw', buf_adv, ← hw'] at hadv
        have body := hadv.seq (r1.seq (r2.seq (r3.seq (r4.seq (r5.seq (r6.seq r7))))))
        have hp : P = (pre ++ encodeQuantumGate (QGate.toffoli c1 c2 t h1 h2)).length := by
          simp [P, pre3, pre2, encodeQuantumGate]; omega
        rw [hp] at body
        refine ⟨(gs', nx (.toffoli c1 c2 t h1 h2) a), ρ0,
          (pre ++ encodeQuantumGate (QGate.toffoli c1 c2 t h1 h2)).length,
          O (.toffoli c1 c2 t h1 h2) a, hpos _ (by rw [hw]; simp [encodeQuantumGates]) (by simp), ?_,
          by simp [scanOut]⟩
        unfold scanBody
        refine (Runs.ifSymF (by rw [hw', buf_at]; simp) (Runs.ifSymF (by rw [hw', buf_at]; simp)
          (Runs.ifSymF (by rw [hw', buf_at]; simp)
          (Runs.ifSymT (by rw [hw', buf_at]) (body.out (by simp)))))).mono ?_
        have : c1.val ≤ B := by omega
        have : c2.val ≤ B := by omega
        have : t.val ≤ B := by omega
        omega
      | h t =>
        have hw' : w = pre ++ (OutSym.gH :: (encodeNat t.val ++ OutSym.sep :: encodeQuantumGates gs')) := by
          rw [hw]; simp [encodeQuantumGates, encodeQuantumGate]
        have r1 := readN_spec (w := w) B rG3 (by decide) (setR (St a) rFL 1) (hS a)
          (by rw [setR_other _ _ (by decide)]; exact z0.2.2.2) (pre ++ [.gH]) (encodeQuantumGates gs') t.val
          (by rw [hw']; simp) (by omega)
        have r2 := hH gs' a t ((pre ++ [OutSym.gH]).length + (encodeNat t.val).length + 1) hO
        have r3 := clear_spec (w := w) rG3 (setR (setR (St (nx (.h t) a)) rFL 1) rG3 t)
          ((pre ++ [OutSym.gH]).length + (encodeNat t.val).length + 1)
        rw [setR_same, restore3 _ _ (by rw [setR_other _ _ (by decide)]; exact (hSt0 _).2.2.2)] at r3
        have hadv := Runs.adv (w := w) (setR (St a) rFL 1) pre.length
        rw [hw', buf_adv, ← hw'] at hadv
        have body := hadv.seq (r1.seq (r2.seq r3))
        have hp : (pre ++ [OutSym.gH]).length + (encodeNat t.val).length + 1 =
            (pre ++ encodeQuantumGate (QGate.h t)).length := by simp [encodeQuantumGate]; omega
        rw [hp] at body
        refine ⟨(gs', nx (.h t) a), setR (St (nx (.h t) a)) rFL 1, (pre ++ encodeQuantumGate (QGate.h t)).length,
          O (.h t) a, hpos _ (by rw [hw]; simp [encodeQuantumGates]) (by simp), ?_, by simp [scanOut]⟩
        unfold scanBody
        refine (Runs.ifSymF (by rw [hw', buf_at]; simp) (Runs.ifSymF (by rw [hw', buf_at]; simp)
          (Runs.ifSymF (by rw [hw', buf_at]; simp) (Runs.ifSymF (by rw [hw', buf_at]; simp)
          (body.out (by simp)))))).mono ?_
        have : t.val ≤ B := by omega
        omega
  have z0 := hSt0 a
  obtain ⟨ga', ρ', p', ⟨hF, _, hI⟩, hrun⟩ := Runs.whileG (w := w) rFL (scanBody aX aC aT aH) C Inv
    (fun ga => scanOut O nx ga.1 ga.2) hz hs (gs.length + 1) (gs, a) (setR (St a) rFL 1) pre.length
    ⟨rfl, hok, Or.inl ⟨rfl, rfl, pre, hw, rfl⟩⟩
  rcases hI with ⟨h, _⟩ | ⟨_, h1, h2, h3⟩
  · omega
  rw [h1] at hF
  simp only [scanFold] at hF
  rw [h2, h3, hF] at hrun
  have hinc := Runs.inc (w := w) rFL (St a) pre.length
  rw [z0.1] at hinc
  refine ((hinc.seq hrun).mono ?_).out (by simp)
  have l := cb_loop (B := B) (ca + 800) d hlen
  have l2 : cb B (ca + 800 + 6) (d + 1) + 1 ≤ cb B (ca + 900) (d + 1) := by
    unfold cb
    have := one_le_pw B (d + 1)
    simp only [Nat.add_mul]
    omega
  simp only [C] at *
  omega

end Scan

end RM
end PvsBQP
