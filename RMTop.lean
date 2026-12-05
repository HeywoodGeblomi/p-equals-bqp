import RMBranch

/-!
# The full emitter: setup, header, and the four stages of `compileNG`
-/

namespace PvsBQP
namespace RM

open LHC Ex

/-! ## Counting Hadamards -/

def nxH {m : Nat} : QGate m → Nat → Nat
  | .h _, h => h + 1
  | .x _, h => h
  | .cnot _ _ _, h => h
  | .toffoli _ _ _ _ _, h => h

theorem scanFold_nxH {m : Nat} : ∀ (gs : List (QGate m)) (a : Nat), scanFold nxH gs a = a + hCount gs
  | [], a => by simp [scanFold, hCount]
  | g :: gs, a => by
    rw [scanFold, scanFold_nxH gs]
    cases g <;> simp [nxH, hCount] <;> omega

theorem scanOut_nilO {m : Nat} : ∀ (gs : List (QGate m)) (a : Nat),
    scanOut (fun (_ : QGate m) (_ : Nat) => ([] : List OutSym)) nxH gs a = []
  | [], a => rfl
  | g :: gs, a => by rw [scanOut, scanOut_nilO gs]; rfl

def countH : Stmt NR := scan .skip .skip .skip (.inc rH)

theorem countH_spec {w : List OutSym} {m : Nat} (B : Nat) (σ : Regs NR) (hc : Clean σ)
    (hFL : σ rFL = 0) (hG1 : σ rG1 = 0) (hG2 : σ rG2 = 0) (hG3 : σ rG3 = 0) (hH : σ rH = 0)
    (hm : m ≤ B) (gs : List (QGate m)) (pre : List OutSym) (hw : w = pre ++ encodeQuantumGates gs)
    (hlen : gs.length + 1 ≤ B) :
    Runs w countH σ pre.length (setR σ rH (hCount gs)) w.length (cb B 901 3) [] := by
  have h := scan_spec (w := w) B 1 2 (by decide) .skip .skip .skip (.inc rH) (fun h => setR σ rH h) nxH
    (fun _ _ => []) (fun a => hc.setR _ (by decide) _)
    (fun a => by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp (disch := decide) only [setR_other] <;> assumption)
    hm (fun _ _ => True) (fun _ _ _ _ => trivial)
    (fun gs a t p _ => (Runs.skip _ p).mono (Nat.zero_le _))
    (fun gs a c t h p _ => (Runs.skip _ p).mono (Nat.zero_le _))
    (fun gs a c1 c2 t h1 h2 p _ => (Runs.skip _ p).mono (Nat.zero_le _))
    (fun gs a t p _ => by
      have e := Runs.inc (w := w) rH (setR (setR (setR σ rH a) rFL 1) rG3 t) p
      simp (disch := decide) only [setR_other, setR_same] at e
      have fin : setR (setR (setR (setR σ rH a) rFL 1) rG3 t) rH (a + 1) =
          setR (setR (setR σ rH (nxH (.h t) a)) rFL 1) rG3 t := by
        simp only [nxH]; regs_eq
      rw [fin] at e
      exact e.mono (le_cb B 1 2))
    gs 0 pre hw hlen trivial
  rw [scanFold_nxH, scanOut_nilO, Nat.zero_add, setR_of_eq _ _ _ hH] at h
  exact h

/-! ## Computing `2 ^ H` -/

def pow2 : Stmt NR :=
  .seq (setE rK (.const 1)) (.seq (setE rC1 (.reg rH))
    (.whileNZ rC1 (.seq (.dec rC1) (setE rK (.add (.reg rK) (.reg rK))))))

theorem pow2_spec {w : List OutSym} (B : Nat) (σ : Regs NR) (p : Nat) (hc : Clean σ) (hK : σ rK = 0)
    (hC : σ rC1 = 0) (H : Nat) (hH : σ rH = H) (hB : 2 ^ H ≤ B) (hHB : H ≤ B) :
    Runs w pow2 σ p (setR σ rK (2 ^ H)) p (cb B 300 2) [] := by
  have hP := Nat.one_le_two_pow (n := H)
  have s1 := setE_spec (w := w) B rK (by decide) (.const 1) (by decide) σ p hc
    (by simp only [AllLe]; omega) (by omega)
  simp only [Ex.eval] at s1
  have c1 := hc.setR rK (by decide) 1
  have s2 := setE_spec (w := w) B rC1 (by decide) (.reg rH) (by decide) _ p c1
    (by simp (disch := decide) only [AllLe, setR_other]; omega)
    (by simp (disch := decide) only [setR_other]; omega)
  simp (disch := decide) only [Ex.eval, setR_other, hH] at s2
  have body : ∀ i < H, Runs w (.seq (.dec rC1) (setE rK (.add (.reg rK) (.reg rK))))
      (setR (setR σ rK (2 ^ i)) rC1 (H - i)) p (setR (setR σ rK (2 ^ (i + 1))) rC1 (H - (i + 1))) p
      (cb B 100 1) [] := by
    intro i hi
    have hi2 : 2 ^ (i + 1) ≤ 2 ^ H := Nat.pow_le_pow_right (by decide) hi
    have d := Runs.dec (w := w) rC1 (setR (setR σ rK (2 ^ i)) rC1 (H - i)) p
    simp only [setR_same, setR_setR] at d
    have cc : Clean (setR (setR σ rK (2 ^ i)) rC1 (H - i - 1)) :=
      (hc.setR _ (by decide) _).setR _ (by decide) _
    have e := setE_spec (w := w) B rK (by decide) (.add (.reg rK) (.reg rK)) (by decide) _ p cc
      (by simp (disch := decide) only [AllLe, Ex.eval, setR_other, setR_same]; rw [Nat.pow_succ] at hi2; omega)
      (by simp (disch := decide) only [setR_other, setR_same]; rw [Nat.pow_succ] at hi2; omega)
    simp (disch := decide) only [Ex.eval, setR_other, setR_same] at e
    have fin : setR (setR (setR σ rK (2 ^ i)) rC1 (H - i - 1)) rK (2 ^ i + 2 ^ i) =
        setR (setR σ rK (2 ^ (i + 1))) rC1 (H - (i + 1)) := by
      rw [setR_comm _ (show rC1 ≠ rK by decide), setR_setR, Nat.pow_succ, Nat.mul_two]
      congr 1
    rw [fin] at e
    refine Runs.out (Runs.mono (d.seq e) ?_) ?_
    · simp only [Ex.cc, Ex.dd, Nat.reduceAdd, Nat.max_self]
      have := le_cb B 33 1
      have := cb_add B 67 33 1
      simp only [Nat.reduceAdd] at this
      omega
    · simp
  obtain ⟨ρ', p', ⟨h1, h2⟩, hl⟩ := Runs.loop (w := w) rC1 _ (cb B 100 1) H
    (fun i ρ q => ρ = setR (setR σ rK (2 ^ i)) rC1 (H - i) ∧ q = p) (fun _ => [])
    (fun i hi ρ q ⟨e, _⟩ => by rw [e, setR_same]; omega)
    (fun ρ q ⟨e, _⟩ => by rw [e, setR_same]; omega)
    (fun i hi ρ q ⟨e1, e2⟩ => ⟨_, _, ⟨rfl, rfl⟩, by rw [e1, e2]; exact body i hi⟩)
    (setR (setR σ rK 1) rC1 H) p ⟨by rw [Nat.pow_zero, Nat.sub_zero], rfl⟩
  subst h1 h2
  have e : setR (setR σ rK (2 ^ H)) rC1 0 = setR σ rK (2 ^ H) :=
    setR_of_eq _ _ _ (by simp (disch := decide) only [setR_other]; exact hC)
  rw [Nat.sub_self, e] at hl
  refine Runs.out (Runs.mono (s1.seq (s2.seq hl)) ?_) ?_
  rotate_left
  · simp
  have a1 : H * (cb B 100 1 + 4) + 2 ≤ cb B 200 2 := by
    have h1 := cb_loop7 (B := B) (m := H) 100 1 hHB
    simp only [Nat.reduceAdd] at h1
    have := cb_c (B := B) (d := 2) (show 109 ≤ 200 by omega)
    have := Nat.mul_le_mul_left H (show cb B 100 1 + 4 ≤ cb B 100 1 + 7 by omega)
    omega
  simp (config := {decide := true}) only [Ex.cc, Ex.dd, Nat.max_def, Nat.reduceAdd, ↓reduceIte]
  have b1 : cb B 21 1 ≤ cb B 21 2 := cb_d (by omega)
  have b2 : cb B 39 1 ≤ cb B 39 2 := cb_d (by omega)
  generalize cb B 100 1 = X at a1
  unfold cb at b1 b2 a1 ⊢
  omega

/-! ## Layout setup -/

theorem setE_to {w : List OutSym} (B : Nat) (r : Rg) (hr : r ∉ scratch) (e : Ex NR) (hg : Good e)
    (ρ : Regs NR) (p : Nat) (hc : Clean ρ) (hl : e.AllLe ρ B) (hr0 : ρ r = 0) (v : Nat) (hv : e.eval ρ = v)
    (hcost : e.cc + 20 ≤ 600 ∧ e.dd ≤ 2) :
    Runs w (setE r e) ρ p (setR ρ r v) p (cb B 620 2) [] := by
  have h := setE_spec (w := w) B r hr e hg ρ p hc hl (by omega)
  rw [hv] at h
  exact h.mono (Nat.le_trans (cb_c (by omega)) (cb_d (by omega)))

def eMl : Ex NR := .add (.reg rN) (.reg rANC)
def eRl : Ex NR := .add (.add (.reg rM) (.const 1)) (.reg rH)
def eVl : Ex NR := .mul (.reg rK) (.reg rK)
def eNl : Ex NR := .add (.add (.reg rV) (.reg rV)) (.const 1)
def eQl' : Ex NR := .add (.add (.reg rNN) (.mul (.const 2) (.reg rM))) (.const 5)
def eX0l : Ex NR := .add (.const 1) (.mul (.reg rK) (.reg rR))
def eXEl : Ex NR := .add (.reg rX0) (.mul (.reg rV) (.reg rQ))
def eOCl : Ex NR := .add (.reg rXE) (.reg rNN)
def eAl : Ex NR := .add (.reg rOC) (.const 1)
def eWl : Ex NR := .add (.reg rN) (.reg rA)

def layout : Stmt NR :=
  .seq (setE rM eMl) (.seq pow2 (.seq (setE rR eRl) (.seq (setE rV eVl) (.seq (setE rNN eNl)
    (.seq (setE rQ eQl') (.seq (setE rX0 eX0l) (.seq (setE rXE eXEl) (.seq (setE rOC eOCl)
      (.seq (setE rA eAl) (setE rW eWl))))))))))

theorem init0_N (n : Nat) : init0 n rN = n := rfl
theorem init0_hi (n : Nat) (r : Rg) (h : r ≠ rN) : init0 n r = 0 := by
  unfold init0; have : r.val ≠ 0 := fun e => h (Fin.ext e); simp [this]
theorem init0_clean (n : Nat) : Clean (init0 n) := fun s hs => init0_hi n s (by
  intro e; rw [e] at hs; revert hs; decide)

set_option hygiene false in
macro "lv" : tactic => `(tactic| simp (disch := decide) only [Ex.eval, Ex.AllLe, setR_other, setR_same,
  init0_N, eMl, eRl, eVl, eNl, eQl', eX0l, eXEl, eOCl, eAl, eWl])

set_option hygiene false in
macro "lz" : tactic => `(tactic| first | exact init0_hi _ _ (by decide) |
  (simp (disch := decide) only [setR_other]; exact init0_hi _ _ (by decide)))

section Layout
variable {w : List OutSym} {n : Nat} (c : QuantumCircuit n)

theorem layout_spec (B : Nat) (hB : 100 * (n + Ac c) + 100 ≤ B) (p : Nat) :
    Runs w layout (setR (setR (setR (init0 n) rANC c.ancillas) rOQ c.output.val) rH (Hc c)) p (G c) p
      (cb B 7000 2) [] := by
  obtain ⟨L1, L2, L3, L4, L5, L6, L7, L8, L9, L10, L11, L12, L13, L14⟩ := lay c
  have LP := lay_prod c
  have hKR : Kc c * Rc c ≤ Ac c := by omega
  have hVQ : Vc c * Qc c ≤ Ac c := by omega
  have hKA : Kc c ≤ Ac c := by
    have := Nat.le_mul_of_pos_right (Kc c) (show 0 < Rc c by omega); omega
  have hVA : Vc c ≤ Ac c := by
    have := Nat.le_mul_of_pos_right (Vc c) (show 0 < Qc c by omega); omega
  have hRA : Rc c ≤ Ac c := by
    have := Nat.le_mul_of_pos_left (Rc c) (show 0 < Kc c by omega); omega
  have hQA : Qc c ≤ Ac c := by
    have := Nat.le_mul_of_pos_left (Qc c) (show 0 < Vc c by omega); omega
  have hc0 := init0_clean n
  have hH : Hc c ≤ B := by omega
  have c0 : Clean (setR (setR (setR (init0 n) rANC c.ancillas) rOQ c.output.val) rH (Hc c)) := ((hc0.setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _
  have s1 := setE_to (w := w) B rM (by decide) eMl (by decide) (setR (setR (setR (init0 n) rANC c.ancillas) rOQ c.output.val) rH (Hc c)) p c0 (by lv <;> omega) (by lz)
    (Mc c) (by lv <;> omega) (by decide)
  have c1 : Clean (setR (setR (setR (setR (init0 n) rANC c.ancillas) rOQ c.output.val) rH (Hc c)) rM (Mc c)) := c0.setR _ (by decide) _
  have s2 := pow2_spec (w := w) B (setR (setR (setR (setR (init0 n) rANC c.ancillas) rOQ c.output.val) rH (Hc c)) rM (Mc c)) p c1 (by lz) (by lz) (Hc c) (by lv) (by rw [← L14]; omega) hH
  rw [← L14] at s2
  have c2 : Clean (setR (setR (setR (setR (setR (init0 n) rANC c.ancillas) rOQ c.output.val) rH (Hc c)) rM (Mc c)) rK (Kc c)) := c1.setR _ (by decide) _
  have s3 := setE_to (w := w) B rR (by decide) eRl (by decide) (setR (setR (setR (setR (setR (init0 n) rANC c.ancillas) rOQ c.output.val) rH (Hc c)) rM (Mc c)) rK (Kc c)) p c2 (by lv <;> omega) (by lz)
    (Rc c) (by lv <;> omega) (by decide)
  have c3 : Clean (setR (setR (setR (setR (setR (setR (init0 n) rANC c.ancillas) rOQ c.output.val) rH (Hc c)) rM (Mc c)) rK (Kc c)) rR (Rc c)) := c2.setR _ (by decide) _
  have s4 := setE_to (w := w) B rV (by decide) eVl (by decide) (setR (setR (setR (setR (setR (setR (init0 n) rANC c.ancillas) rOQ c.output.val) rH (Hc c)) rM (Mc c)) rK (Kc c)) rR (Rc c)) p c3 (by lv <;> omega) (by lz)
    (Vc c) (by lv <;> omega) (by decide)
  have c4 : Clean (setR (setR (setR (setR (setR (setR (setR (init0 n) rANC c.ancillas) rOQ c.output.val) rH (Hc c)) rM (Mc c)) rK (Kc c)) rR (Rc c)) rV (Vc c)) := c3.setR _ (by decide) _
  have s5 := setE_to (w := w) B rNN (by decide) eNl (by decide) (setR (setR (setR (setR (setR (setR (setR (init0 n) rANC c.ancillas) rOQ c.output.val) rH (Hc c)) rM (Mc c)) rK (Kc c)) rR (Rc c)) rV (Vc c)) p c4 (by lv <;> omega) (by lz)
    (Nc c) (by lv <;> omega) (by decide)
  have c5 : Clean (setR (setR (setR (setR (setR (setR (setR (setR (init0 n) rANC c.ancillas) rOQ c.output.val) rH (Hc c)) rM (Mc c)) rK (Kc c)) rR (Rc c)) rV (Vc c)) rNN (Nc c)) := c4.setR _ (by decide) _
  have s6 := setE_to (w := w) B rQ (by decide) eQl' (by decide) (setR (setR (setR (setR (setR (setR (setR (setR (init0 n) rANC c.ancillas) rOQ c.output.val) rH (Hc c)) rM (Mc c)) rK (Kc c)) rR (Rc c)) rV (Vc c)) rNN (Nc c)) p c5 (by lv <;> omega) (by lz)
    (Qc c) (by lv <;> omega) (by decide)
  have c6 : Clean (setR (setR (setR (setR (setR (setR (setR (setR (setR (init0 n) rANC c.ancillas) rOQ c.output.val) rH (Hc c)) rM (Mc c)) rK (Kc c)) rR (Rc c)) rV (Vc c)) rNN (Nc c)) rQ (Qc c)) := c5.setR _ (by decide) _
  have s7 := setE_to (w := w) B rX0 (by decide) eX0l (by decide) (setR (setR (setR (setR (setR (setR (setR (setR (setR (init0 n) rANC c.ancillas) rOQ c.output.val) rH (Hc c)) rM (Mc c)) rK (Kc c)) rR (Rc c)) rV (Vc c)) rNN (Nc c)) rQ (Qc c)) p c6 (by lv <;> omega) (by lz)
    (X0c c) (by lv <;> omega) (by decide)
  have c7 : Clean (setR (setR (setR (setR (setR (setR (setR (setR (setR (setR (init0 n) rANC c.ancillas) rOQ c.output.val) rH (Hc c)) rM (Mc c)) rK (Kc c)) rR (Rc c)) rV (Vc c)) rNN (Nc c)) rQ (Qc c)) rX0 (X0c c)) := c6.setR _ (by decide) _
  have s8 := setE_to (w := w) B rXE (by decide) eXEl (by decide) (setR (setR (setR (setR (setR (setR (setR (setR (setR (setR (init0 n) rANC c.ancillas) rOQ c.output.val) rH (Hc c)) rM (Mc c)) rK (Kc c)) rR (Rc c)) rV (Vc c)) rNN (Nc c)) rQ (Qc c)) rX0 (X0c c)) p c7 (by lv <;> omega) (by lz)
    (XEc c) (by lv <;> omega) (by decide)
  have c8 : Clean (setR (setR (setR (setR (setR (setR (setR (setR (setR (setR (setR (init0 n) rANC c.ancillas) rOQ c.output.val) rH (Hc c)) rM (Mc c)) rK (Kc c)) rR (Rc c)) rV (Vc c)) rNN (Nc c)) rQ (Qc c)) rX0 (X0c c)) rXE (XEc c)) := c7.setR _ (by decide) _
  have s9 := setE_to (w := w) B rOC (by decide) eOCl (by decide) (setR (setR (setR (setR (setR (setR (setR (setR (setR (setR (setR (init0 n) rANC c.ancillas) rOQ c.output.val) rH (Hc c)) rM (Mc c)) rK (Kc c)) rR (Rc c)) rV (Vc c)) rNN (Nc c)) rQ (Qc c)) rX0 (X0c c)) rXE (XEc c)) p c8 (by lv <;> omega) (by lz)
    (OUTc c) (by lv <;> omega) (by decide)
  have c9 : Clean (setR (setR (setR (setR (setR (setR (setR (setR (setR (setR (setR (setR (init0 n) rANC c.ancillas) rOQ c.output.val) rH (Hc c)) rM (Mc c)) rK (Kc c)) rR (Rc c)) rV (Vc c)) rNN (Nc c)) rQ (Qc c)) rX0 (X0c c)) rXE (XEc c)) rOC (OUTc c)) := c8.setR _ (by decide) _
  have s10 := setE_to (w := w) B rA (by decide) eAl (by decide) (setR (setR (setR (setR (setR (setR (setR (setR (setR (setR (setR (setR (init0 n) rANC c.ancillas) rOQ c.output.val) rH (Hc c)) rM (Mc c)) rK (Kc c)) rR (Rc c)) rV (Vc c)) rNN (Nc c)) rQ (Qc c)) rX0 (X0c c)) rXE (XEc c)) rOC (OUTc c)) p c9 (by lv <;> omega) (by lz)
    (Ac c) (by lv <;> omega) (by decide)
  have c10 : Clean (setR (setR (setR (setR (setR (setR (setR (setR (setR (setR (setR (setR (setR (init0 n) rANC c.ancillas) rOQ c.output.val) rH (Hc c)) rM (Mc c)) rK (Kc c)) rR (Rc c)) rV (Vc c)) rNN (Nc c)) rQ (Qc c)) rX0 (X0c c)) rXE (XEc c)) rOC (OUTc c)) rA (Ac c)) := c9.setR _ (by decide) _
  have s11 := setE_to (w := w) B rW (by decide) eWl (by decide) (setR (setR (setR (setR (setR (setR (setR (setR (setR (setR (setR (setR (setR (init0 n) rANC c.ancillas) rOQ c.output.val) rH (Hc c)) rM (Mc c)) rK (Kc c)) rR (Rc c)) rV (Vc c)) rNN (Nc c)) rQ (Qc c)) rX0 (X0c c)) rXE (XEc c)) rOC (OUTc c)) rA (Ac c)) p c10 (by lv <;> omega) (by lz)
    (n + Ac c) (by lv <;> omega) (by decide)
  have c11 : Clean (setR (setR (setR (setR (setR (setR (setR (setR (setR (setR (setR (setR (setR (setR (init0 n) rANC c.ancillas) rOQ c.output.val) rH (Hc c)) rM (Mc c)) rK (Kc c)) rR (Rc c)) rV (Vc c)) rNN (Nc c)) rQ (Qc c)) rX0 (X0c c)) rXE (XEc c)) rOC (OUTc c)) rA (Ac c)) rW (n + Ac c)) := c10.setR _ (by decide) _
  refine Runs.out (Runs.mono (s1.seq (s2.seq (s3.seq (s4.seq (s5.seq (s6.seq (s7.seq (s8.seq (s9.seq (s10.seq (s11))))))))))) ?_) ?_
  · have := cb_add B 620 620 2
    unfold cb at *; omega
  · rfl

def setup : Stmt NR := .seq .rewind (.seq (readN rANC) (.seq (readN rOQ) (.seq countH layout)))

theorem setup_spec (B : Nat) (hB : 100 * (n + Ac c) + 100 + (encodeQuantumCircuit c).length ≤ B) :
    Runs (encodeQuantumCircuit c) setup (init0 n) (encodeQuantumCircuit c).length (G c)
      (encodeQuantumCircuit c).length (cb B 9000 3) [] := by
  obtain ⟨L1, L2, L3, L4, L5, L6, L7, L8, L9, L10, L11, L12, L13, L14⟩ := lay c
  have hgl := length_le_encode c.gates
  have hwl : (encodeQuantumCircuit c).length = (encodeHeader c.ancillas c.output.val).length +
      (encodeQuantumGates c.gates).length := by simp [encodeQuantumCircuit]
  have LP := lay_prod c
  have hRA : Rc c ≤ Ac c := by
    have := Nat.le_mul_of_pos_left (Rc c) (show 0 < Kc c by omega); omega
  have hc0 := init0_clean n
  have r0 := Runs.rewind (w := encodeQuantumCircuit c) (init0 n) (encodeQuantumCircuit c).length
  have r1 := readN_spec (w := encodeQuantumCircuit c) B rANC (by decide) (init0 n) hc0 (by lz) []
    (encodeNat c.output.val ++ OutSym.sep :: encodeQuantumGates c.gates) c.ancillas
    (by simp [encodeQuantumCircuit, encodeHeader]) (by omega)
  have hp : ([] : List OutSym).length + (encodeNat c.ancillas).length + 1 =
      (encodeNat c.ancillas ++ [OutSym.sep]).length := by simp
  rw [hp] at r1
  have c1 := hc0.setR rANC (by decide) c.ancillas
  have r2 := readN_spec (w := encodeQuantumCircuit c) B rOQ (by decide) _ c1 (by lz)
    (encodeNat c.ancillas ++ [OutSym.sep]) (encodeQuantumGates c.gates) c.output.val
    (by simp [encodeQuantumCircuit, encodeHeader]) (by have := c.output.isLt; unfold Mc at L13; omega)
  have hp2 : (encodeNat c.ancillas ++ [OutSym.sep]).length + (encodeNat c.output.val).length + 1 =
      (encodeHeader c.ancillas c.output.val).length := by simp [encodeHeader]; omega
  rw [hp2] at r2
  have c2 := c1.setR rOQ (by decide) c.output.val
  have r3 := countH_spec (w := encodeQuantumCircuit c) (m := n + c.ancillas) B _ c2 (by lz) (by lz) (by lz)
    (by lz) (by lz) (by omega) c.gates (encodeHeader c.ancillas c.output.val)
    (by simp [encodeQuantumCircuit]) (by omega)
  have r4 := layout_spec (w := encodeQuantumCircuit c) c B (by omega) (encodeQuantumCircuit c).length
  have r1' : Runs (encodeQuantumCircuit c) (readN rANC) (init0 n) 0 (setR (init0 n) rANC c.ancillas)
      (encodeNat c.ancillas ++ [OutSym.sep]).length (cb B 200 2) [] := r1
  refine Runs.out (Runs.mono (r0.seq (r1'.seq (r2.seq (r3.seq r4)))) ?_) ?_
  · have h1 : cb B 200 2 ≤ cb B 200 3 := cb_d (by omega)
    have h2 : cb B 7000 2 ≤ cb B 7000 3 := cb_d (by omega)
    have h3 : (encodeQuantumCircuit c).length + 2 ≤ cb B 3 3 :=
      Nat.le_trans (by omega) (Nat.le_trans (cb_lin (B := B) 1 2 (show (encodeQuantumCircuit c).length ≤ B by omega))
        (cb_d (by omega)))
    unfold cb at *; omega
  · rfl

def eX0V : Ex NR := .add (.reg rX0) (.reg rV)
def hdr : Stmt NR := .seq (emitN rA) (.seq (.emit .sep) (.seq (emitN rOC) (.emit .sep)))

/-- **The emitter.** -/
def emitter : Stmt NR :=
  .seq setup (.seq hdr (.seq branchStageM (.seq (notM eX0V) (.seq pairStageM outStage))))

-- NOTE (bound is loose; deliberately not tightened). `300000 * (B + 1) ^ 5` is a valid but
-- generous polynomial bound, not a tight one. Degree: `pairStage_spec` runs `pairBody`
-- (`cb B 201000 3`) once per index pair, and there are `Kc c * Kc c ≤ (B + 1) ^ 2` pairs, and
-- the other stages (branch `cb B 40100 4`, etc.) are dominated by it. Both factors are probably loose
-- because every register value is only bounded by `B`, unary registers make each arithmetic
-- macro cost a power of `B`, and each stage's cost shape is rounded up to a common `cb B c d`.
-- Constant: `300000` is a sum of per-stage constants (`201200`, `40100`, `21000`, ...) which
-- are themselves sums of per-macro constants, rounded up in each spec lemma. Getting degree 4
-- or a small constant needs re-deriving the cost shapes of `pairBody` / `gate` macros with
-- value-dependent (not `B`-dependent) bounds, i.e. restructuring the spec lemmas in RMExpr,
-- RMGate, RMStage and RMBranch, not a local re-count. Polynomiality, which is all
-- `LogHUniform.compile_pUniform` needs, is unaffected.
theorem emitter_spec (B : Nat) (hB : 100 * (n + Ac c) + 100 + (encodeQuantumCircuit c).length ≤ B) :
    Runs (encodeQuantumCircuit c) emitter (init0 n) (encodeQuantumCircuit c).length (G c)
      (encodeQuantumCircuit c).length (cb B 300000 5) (encodeClassicalCircuit (compile c)) := by
  obtain ⟨L1, L2, L3, L4, L5, L6, L7, L8, L9, L10, L11, L12, L13, L14⟩ := lay c
  have LP := lay_prod c
  have hVA : Vc c ≤ Ac c := by
    have := Nat.le_mul_of_pos_right (Vc c) (show 0 < Qc c by omega); omega
  generalize hL : (encodeQuantumCircuit c).length = L at hB
  have s1 := setup_spec c B (by omega)
  rw [hL] at s1
  have hz : ∀ r : Rg, 15 ≤ r.val → G c r = 0 := G_hi c
  have e1 := emitN_spec (w := encodeQuantumCircuit c) B rA (by decide) (by decide) (G c) L
    (hz _ (by decide)) (hz _ (by decide)) (hz _ (by decide)) (hz _ (by decide)) (by rw [G_A]; omega)
  have e2 := Runs.emit (w := encodeQuantumCircuit c) OutSym.sep (G c) L
  have e3 := emitN_spec (w := encodeQuantumCircuit c) B rOC (by decide) (by decide) (G c) L
    (hz _ (by decide)) (hz _ (by decide)) (hz _ (by decide)) (hz _ (by decide)) (by rw [G_OC]; omega)
  have e4 := Runs.emit (w := encodeQuantumCircuit c) OutSym.sep (G c) L
  have s3 := branchStage_spec c B (by rw [hL]; omega)
  rw [hL] at s3
  have s4 := notM_spec (w := encodeQuantumCircuit c) B eX0V (by decide) (G c) L (G_clean c)
    (by simp only [eX0V, AllLe, Ex.eval, G_X0, G_V]; omega) (by simp only [eX0V, Ex.eval, G_X0, G_V, G_W]; omega)
  have s5 := pairStage_spec (w := encodeQuantumCircuit c) c B (by omega) L
  have s6 := outStage_spec (w := encodeQuantumCircuit c) c B (by omega) L
  refine Runs.out (Runs.mono (s1.seq ((e1.seq (e2.seq (e3.seq e4))).seq (s3.seq (s4.seq (s5.seq s6))))) ?_) ?_
  · have a1 : cb B 9000 3 ≤ cb B 9000 5 := cb_d (by omega)
    have a2 : cb B 104 1 ≤ cb B 104 5 := cb_d (by omega)
    have a3 : cb B 40100 4 ≤ cb B 40100 5 := cb_d (by omega)
    have a4 : cb B 3000 2 ≤ cb B 3000 5 := cb_d (by omega)
    have a6 : cb B 21000 3 ≤ cb B 21000 5 := cb_d (by omega)
    have a7 : 1 ≤ cb B 1 5 := le_cb B 1 5
    unfold cb at *; omega
  · show _ = encodeHeader (Ac c) (OUTc c) ++ E (n + Ac c) (compileNG c)
    simp only [compileNG, encodeHeader, G_A, G_OC, G_W, eX0V, Ex.eval, G_X0, G_V, E_append,
      List.append_assoc, List.nil_append, List.cons_append, List.singleton_append]

end Layout

end RM
end PvsBQP
