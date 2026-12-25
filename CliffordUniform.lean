import CliffordUniformCore
import RMEmit
import RegisterMachine

/-!
# P-Uniform Classical Simulation of Toffoli-free `{X, CNOT, H}` Circuits (`UniformP`)

We build a verified structured register-machine emitter `cliffordEmitter : RM.Stmt RM.NR`
that transforms `encodeQuantumCircuit c` into `encodeClassicalCircuit (compileClifford c)`
in polynomial time `cb B 200000 5`, where
`B = 100 * (n + Ac c) + 100 + (encodeQuantumCircuit c).length`.

Via `RM.polyTime_compose`, `compileClifford` preserves `PUniformQuantum → PUniformClassical`.
Combining this with `compileClifford_size_poly`, `compileClifford_correct`, and
`heisenbergAccept_iff` yields:

* `compileClifford_pUniform`: `PUniformQuantum f → PUniformClassical (fun n => compileClifford (f n))`
* `toffoliFree_in_uniformP`: every language decided by a P-uniform polynomial-size Toffoli-free
  quantum circuit family is in `UniformP`.
-/

namespace PvsBQP
namespace CliffordUniform

open LHC RM

/-! ## 1. Extra registers and global register state -/

/-- Register holding the gate count / reverse-pass index. -/
abbrev rNG : Rg := 15
/-- Register holding the forward gate index during each scan pass. -/
abbrev rCur : Rg := 16

/-- Global register state after header parsing and layout setup. -/
def CG {n : Nat} (c : QuantumCircuit n) : Regs NR :=
  setR (setR (setR (setR (setR (setR (init0 n)
    rANC c.ancillas) rOQ c.output.val) rM (n + c.ancillas)) rOC 2) rA (Ac c)) rW (Wc c)

theorem CG_N {n : Nat} (c : QuantumCircuit n) : CG c rN = n := by
  unfold CG; simp (disch := decide) only [setR_other]; rfl
theorem CG_ANC {n : Nat} (c : QuantumCircuit n) : CG c rANC = c.ancillas := by
  unfold CG; simp (disch := decide) only [setR_other, setR_same]
theorem CG_OQ {n : Nat} (c : QuantumCircuit n) : CG c rOQ = c.output.val := by
  unfold CG; simp (disch := decide) only [setR_other, setR_same]
theorem CG_M {n : Nat} (c : QuantumCircuit n) : CG c rM = n + c.ancillas := by
  unfold CG; simp (disch := decide) only [setR_other, setR_same]
theorem CG_OC {n : Nat} (c : QuantumCircuit n) : CG c rOC = 2 := by
  unfold CG; simp (disch := decide) only [setR_other, setR_same]
theorem CG_A {n : Nat} (c : QuantumCircuit n) : CG c rA = Ac c := by
  unfold CG; simp (disch := decide) only [setR_other, setR_same]
theorem CG_W {n : Nat} (c : QuantumCircuit n) : CG c rW = Wc c := by
  unfold CG; simp (disch := decide) only [setR_same]

theorem CG_other {n : Nat} (c : QuantumCircuit n) (r : Rg)
    (hN : r ≠ rN) (hANC : r ≠ rANC) (hOQ : r ≠ rOQ) (hM : r ≠ rM)
    (hOC : r ≠ rOC) (hA : r ≠ rA) (hW : r ≠ rW) : CG c r = 0 := by
  unfold CG
  rw [setR_other _ _ hW, setR_other _ _ hA, setR_other _ _ hOC, setR_other _ _ hM,
      setR_other _ _ hOQ, setR_other _ _ hANC]
  unfold init0
  have hval : r.val ≠ 0 := fun e => hN (Fin.ext e)
  simp [hval]

theorem CG_clean {n : Nat} (c : QuantumCircuit n) : Clean (CG c) := fun s hs => by
  apply CG_other c s <;> (intro e; rw [e] at hs; revert hs; decide)

/-! ## 2. Arithmetic expressions (all `Small`) -/

def eC_M : Ex NR := .add (.reg rN) (.reg rANC)
def eC_A : Ex NR := .add (.mul (.const 3) (.reg rM)) (.const 4)
def eC_W : Ex NR := .add (.reg rN) (.reg rA)

def eC_init : Ex NR := .add (.add (.const 3) (.reg rM)) (.reg rOQ)
def eC_one : Ex NR := .const 1
def eC_two : Ex NR := .const 2
def eC_Xt : Ex NR := .add (.const 3) (.reg rG3)
def eC_Zt : Ex NR := .add (.add (.const 3) (.reg rM)) (.reg rG3)
def eC_Xc : Ex NR := .add (.const 3) (.reg rG1)
def eC_Zc : Ex NR := .add (.add (.const 3) (.reg rM)) (.reg rG1)
def eC_diff : Ex NR := .add (.sub (.reg rCur) (.reg rNG)) (.sub (.reg rNG) (.reg rCur))

def eC_dotZ : Ex NR := .add (.add (.add (.const 3) (.reg rM)) (.reg rANC)) (.reg rI1)
def eC_dotX : Ex NR := .add (.reg rA) (.reg rI1)

def eC_nox0 : Ex NR := .add (.const 3) (.mul (.const 2) (.reg rM))
def eC_noxA : Ex NR := .add (.add (.const 3) (.mul (.const 2) (.reg rM))) (.reg rI1)
def eC_noxB : Ex NR := .add (.add (.add (.const 3) (.mul (.const 2) (.reg rM))) (.reg rI1)) (.const 1)
def eC_noxX : Ex NR := .add (.const 3) (.reg rI1)
def eC_outA : Ex NR := .add (.const 3) (.mul (.const 3) (.reg rM))

theorem small_eC_init : Small eC_init := by decide
theorem small_eC_one : Small eC_one := by decide
theorem small_eC_two : Small eC_two := by decide
theorem small_eC_Xt : Small eC_Xt := by decide
theorem small_eC_Zt : Small eC_Zt := by decide
theorem small_eC_Xc : Small eC_Xc := by decide
theorem small_eC_Zc : Small eC_Zc := by decide
theorem small_eC_dotZ : Small eC_dotZ := by decide
theorem small_eC_dotX : Small eC_dotX := by decide
theorem small_eC_nox0 : Small eC_nox0 := by decide
theorem small_eC_noxA : Small eC_noxA := by decide
theorem small_eC_noxB : Small eC_noxB := by decide
theorem small_eC_noxX : Small eC_noxX := by decide
theorem small_eC_outA : Small eC_outA := by decide

/-! ## 3. Helper lemmas on gate counts and reverse indexing -/

theorem length_le_encodeQuantumGates {m : Nat} (gs : List (QGate m)) :
    gs.length ≤ (encodeQuantumGates gs).length := by
  induction gs with
  | nil => simp [encodeQuantumGates]
  | cons g gs ih =>
    simp only [encodeQuantumGates, List.length_cons, List.length_append]
    have hg : 1 ≤ (encodeQuantumGate g).length := by
      cases g <;> simp [encodeQuantumGate]
    omega

theorem length_le_encodeQuantumCircuit {n : Nat} (c : QuantumCircuit n) :
    c.gates.length ≤ (encodeQuantumCircuit c).length := by
  unfold encodeQuantumCircuit
  rw [List.length_append]
  have := length_le_encodeQuantumGates c.gates
  omega

theorem scanFold_count {m : Nat} :
    ∀ (gs : List (QGate m)) (a : Nat), scanFold (fun (_ : QGate m) j => j + 1) gs a = a + gs.length
  | [], a => by simp [scanFold]
  | _ :: gs, a => by
    rw [scanFold, scanFold_count gs]
    simp; omega

theorem scanOut_nil {m : Nat} :
    ∀ (gs : List (QGate m)) (a : Nat),
      scanOut (fun (_ : QGate m) (_ : Nat) => ([] : List OutSym)) (fun _ j => j + 1) gs a = []
  | [], _ => rfl
  | _ :: gs, a => by rw [scanOut, scanOut_nil gs]; rfl

theorem scanOut_at {m : Nat} (F : QGate m → List OutSym) :
    ∀ (gs : List (QGate m)) (a k : Nat),
      scanOut (fun g j => if j = k then F g else []) (fun _ j => j + 1) gs a =
      if h : a ≤ k ∧ k < a + gs.length then F gs[k - a] else []
  | [], a, k => by
    simp only [scanOut, List.length_nil]
    have h : ¬ (a ≤ k ∧ k < a + 0) := by omega
    rw [dite_eq_right h]
  | g :: gs, a, k => by
    rw [scanOut, scanOut_at F gs (a + 1) k]
    by_cases hak : a = k
    · subst hak
      have h1 : ¬ (a + 1 ≤ a ∧ a < a + 1 + gs.length) := by omega
      have h2 : a ≤ a ∧ a < a + (g :: gs).length := by simp
      rw [ite_eq_left rfl, dite_eq_right h1, dite_eq_left h2, List.append_nil]
      simp
    · rw [ite_eq_right hak]
      by_cases h1 : a + 1 ≤ k ∧ k < a + 1 + gs.length
      · have h2 : a ≤ k ∧ k < a + (g :: gs).length := by simp; omega
        rw [dite_eq_left h1, dite_eq_left h2, List.nil_append]
        have hidx : k - a = (k - (a + 1)) + 1 := by omega
        simp [hidx]
      · have h2 : ¬ (a ≤ k ∧ k < a + (g :: gs).length) := by simp; omega
        rw [dite_eq_right h1, dite_eq_right h2, List.nil_append]

theorem take_reverse_flatMap_succ {α β : Type} (F : α → List β) (l : List α)
    (k : Nat) (hk : k < l.length) :
    (l.take (k + 1)).reverse.flatMap F = F l[k] ++ (l.take k).reverse.flatMap F := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
      List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append, List.nil_append, List.flatMap_cons]

/-! ## 4. Stage 1: Setup & Header -/

def cSetup : Stmt NR :=
  .seq .rewind (.seq (readN rANC) (.seq (readN rOQ)
    (.seq (setE rM eC_M) (.seq (setE rOC (.const 2))
      (.seq (setE rA eC_A) (setE rW eC_W))))))

theorem setE_to' {w : List OutSym} (B : Nat) (r : Rg) (hr : r ∉ scratch) (e : Ex NR) (hg : Good e)
    (ρ : Regs NR) (p : Nat) (hc : Clean ρ) (hl : e.AllLe ρ B) (hr0 : ρ r = 0) (v : Nat) (hv : e.eval ρ = v)
    (hcost : e.cc + 20 ≤ 600 ∧ e.dd ≤ 2) :
    Runs w (setE r e) ρ p (setR ρ r v) p (cb B 620 2) [] := by
  have h := setE_spec (w := w) B r hr e hg ρ p hc hl (by omega)
  rw [hv] at h
  exact h.mono (Nat.le_trans (cb_c (by omega)) (cb_d (by omega)))

theorem cSetup_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (hB : 100 * (n + Ac c) + 100 + (encodeQuantumCircuit c).length ≤ B) :
    Runs (encodeQuantumCircuit c) cSetup (init0 n) (encodeQuantumCircuit c).length
      (CG c) (encodeHeader c.ancillas c.output.val).length (cb B 4000 2) [] := by
  let w := encodeQuantumCircuit c
  have hclean0 : Clean (init0 n) := fun s hs => by
    unfold init0; have : s.val ≠ 0 := by intro e; have : s = rN := Fin.ext e; rw [this] at hs; revert hs; decide
    simp [this]
  have hinit0 : ∀ r : Rg, r ≠ rN → init0 n r = 0 := fun r hr => by
    unfold init0; have : r.val ≠ 0 := fun e => hr (Fin.ext e); simp [this]
  have hrew := Runs.rewind (w := w) (init0 n) w.length
  have hw1 : w = [] ++ encodeNat c.ancillas ++ .sep :: (encodeNat c.output.val ++ .sep :: encodeQuantumGates c.gates) := by
    simp [w, encodeQuantumCircuit, encodeHeader, List.append_assoc]
  have r1 := readN_spec (w := w) B rANC (by decide) (init0 n) hclean0 (hinit0 rANC (by decide))
    [] (encodeNat c.output.val ++ .sep :: encodeQuantumGates c.gates) c.ancillas hw1
    (by unfold Ac at hB; omega)
  let ρ1 := setR (init0 n) rANC c.ancillas
  have hc1 : Clean ρ1 := hclean0.setR rANC (by decide) _
  let p1 := (encodeNat c.ancillas ++ [OutSym.sep]).length
  have hp1 : ([] : List OutSym).length + (encodeNat c.ancillas).length + 1 = p1 := by simp [p1]
  rw [hp1] at r1
  have hw2 : w = (encodeNat c.ancillas ++ [OutSym.sep]) ++ (encodeNat c.output.val ++ .sep :: encodeQuantumGates c.gates) := by
    simp [w, encodeQuantumCircuit, encodeHeader, List.append_assoc]
  have r2 := readN_spec (w := w) B rOQ (by decide) ρ1 hc1
    (by simp only [ρ1]; rw [setR_other _ _ (by decide)]; exact hinit0 rOQ (by decide))
    (encodeNat c.ancillas ++ [OutSym.sep]) (encodeQuantumGates c.gates) c.output.val hw2
    (by unfold Ac at hB; omega)
  let ρ2 := setR ρ1 rOQ c.output.val
  have hc2 : Clean ρ2 := hc1.setR rOQ (by decide) _
  let ph := (encodeHeader c.ancillas c.output.val).length
  have hph : p1 + (encodeNat c.output.val).length + 1 = ph := by
    simp [ph, p1, encodeHeader]; omega
  rw [hph] at r2
  have sM := setE_to' (w := w) B rM (by decide) eC_M (by decide) ρ2 ph hc2
    (by simp (disch := decide) only [eC_M, Ex.AllLe, Ex.eval, ρ2, ρ1, setR_other, setR_same]; unfold init0; simp; unfold Ac at hB; omega)
    (by simp (disch := decide) only [ρ2, ρ1, setR_other]; exact hinit0 rM (by decide))
    (n + c.ancillas)
    (by simp (disch := decide) only [eC_M, Ex.eval, ρ2, ρ1, setR_other, setR_same]; rfl) (by decide)
  let ρ3 := setR ρ2 rM (n + c.ancillas)
  have hc3 : Clean ρ3 := hc2.setR rM (by decide) _
  have sOC := setE_to' (w := w) B rOC (by decide) (.const 2) (by decide) ρ3 ph hc3
    (by simp only [Ex.AllLe]; omega)
    (by simp (disch := decide) only [ρ3, ρ2, ρ1, setR_other]; exact hinit0 rOC (by decide))
    2 rfl (by decide)
  let ρ4 := setR ρ3 rOC 2
  have hc4 : Clean ρ4 := hc3.setR rOC (by decide) _
  have sA := setE_to' (w := w) B rA (by decide) eC_A (by decide) ρ4 ph hc4
    (by simp (disch := decide) only [eC_A, Ex.AllLe, Ex.eval, ρ4, ρ3, setR_other, setR_same]; unfold Ac at hB; omega)
    (by simp (disch := decide) only [ρ4, ρ3, ρ2, ρ1, setR_other]; exact hinit0 rA (by decide))
    (Ac c)
    (by simp (disch := decide) only [eC_A, Ex.eval, ρ4, ρ3, setR_other, setR_same]; rfl) (by decide)
  let ρ5 := setR ρ4 rA (Ac c)
  have hc5 : Clean ρ5 := hc4.setR rA (by decide) _
  have sW := setE_to' (w := w) B rW (by decide) eC_W (by decide) ρ5 ph hc5
    (by simp (disch := decide) only [eC_W, Ex.AllLe, Ex.eval, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, setR_same]; unfold init0; simp; omega)
    (by simp (disch := decide) only [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other]; exact hinit0 rW (by decide))
    (Wc c)
    (by simp (disch := decide) only [eC_W, Ex.eval, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, setR_same]; rfl) (by decide)
  have hall := hrew.seq (r1.seq (r2.seq (sM.seq (sOC.seq (sA.seq sW)))))
  refine (hall.mono ?_).out (by simp)
  have hrewB : w.length + 2 ≤ cb B 3 2 := by
    have h1 := cb_lin (B := B) 1 2 (show w.length ≤ B by unfold w; omega)
    exact Nat.le_trans (by omega) (Nat.le_trans h1 (cb_d (by omega)))
  unfold cb at hrewB ⊢
  omega

def cHeader : Stmt NR :=
  .seq (emitN rA) (.seq (.emit .sep) (.seq (emitN rOC) (.emit .sep)))

theorem cHeader_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (hB : 100 * (n + Ac c) + 100 + (encodeQuantumCircuit c).length ≤ B) (p : Nat) :
    Runs (encodeQuantumCircuit c) cHeader (CG c) p (CG c) p (cb B 300 2)
      (encodeHeader (Ac c) 2) := by
  let w := encodeQuantumCircuit c
  have hz : ∀ r ∈ scratch, CG c r = 0 := CG_clean c
  have e1 := emitN_spec (w := w) B rA (by decide) (by decide) (CG c) p
    (hz _ (by decide)) (hz _ (by decide)) (hz _ (by decide)) (hz _ (by decide))
    (by rw [CG_A]; omega)
  have e2 := Runs.emit (w := w) OutSym.sep (CG c) p
  have e3 := emitN_spec (w := w) B rOC (by decide) (by decide) (CG c) p
    (hz _ (by decide)) (hz _ (by decide)) (hz _ (by decide)) (hz _ (by decide))
    (by rw [CG_OC]; omega)
  have e4 := Runs.emit (w := w) OutSym.sep (CG c) p
  refine ((e1.seq (e2.seq (e3.seq e4))).mono ?_).out ?_
  · have h1 : cb B 104 1 ≤ cb B 104 2 := cb_d (by omega)
    have h2 : 1 ≤ cb B 1 2 := le_cb B 1 2
    unfold cb at h1 h2 ⊢; omega
  · simp [encodeHeader, CG_A, CG_OC]

/-! ## 5. Stage 2: Init `pauliZ c.output` -/

def cInit : Stmt NR := notM eC_init

theorem cInit_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (hB : 100 * (n + Ac c) + 100 + (encodeQuantumCircuit c).length ≤ B) (p : Nat) :
    Runs (encodeQuantumCircuit c) cInit (CG c) p (CG c) p (cb B 3000 2)
      (E (Wc c) (initNG c)) := by
  have h := notM_spec (w := encodeQuantumCircuit c) B eC_init small_eC_init (CG c) p (CG_clean c)
    (by simp only [eC_init, Ex.AllLe, Ex.eval, CG_M, CG_OQ]; unfold Ac at hB; omega)
    (by simp only [eC_init, Ex.eval, CG_M, CG_OQ, CG_W]; unfold Ac at hB; unfold Wc Ac; omega)
  rw [CG_W] at h
  exact h.out (by simp [initNG, eC_init, Ex.eval, CG_M, CG_OQ])

/-! ## 6. Stage 3: Backward Conjugation (`backNG`) -/

def countGates : Stmt NR := scan (.inc rNG) (.inc rNG) (.inc rNG) (.inc rNG)

theorem countGates_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (hB : 100 * (n + Ac c) + 100 + (encodeQuantumCircuit c).length ≤ B) :
    Runs (encodeQuantumCircuit c) countGates (CG c) (encodeHeader c.ancillas c.output.val).length
      (setR (CG c) rNG c.gates.length) (encodeQuantumCircuit c).length (cb B 901 3) [] := by
  let w := encodeQuantumCircuit c
  have hlen : c.gates.length + 1 ≤ B := by
    have := length_le_encodeQuantumCircuit c; omega
  have h0 : ∀ r, r ∈ [rFL, rG1, rG2, rG3, rNG] → CG c r = 0 := fun r hr => by
    apply CG_other c r <;> (intro e; rw [e] at hr; revert hr; decide)
  have hstep : ∀ (a : Nat) (ρ : Regs NR) (p : Nat) (hr : ρ rNG = a),
      Runs w (.inc rNG) ρ p (setR ρ rNG (a + 1)) p (cb B 1 2) [] := fun a ρ p hr => by
    have e := Runs.inc (w := w) rNG ρ p
    rw [hr] at e
    exact e.mono (le_cb B 1 2)
  have h := scan_spec (w := w) B 1 2 (by decide) (.inc rNG) (.inc rNG) (.inc rNG) (.inc rNG)
    (fun j => setR (CG c) rNG j) (fun _ j => j + 1) (fun _ _ => [])
    (fun j => (CG_clean c).setR rNG (by decide) j)
    (fun j => by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> (rw [setR_other _ _ (by decide)]; exact h0 _ (by decide)))
    (by unfold Ac at hB; omega) (fun _ _ => True) (fun _ _ _ _ => trivial)
    (fun _ a t p _ => by
      have e := hstep a (setR (setR (setR (CG c) rNG a) rFL 1) rG3 t) p
        (by simp (disch := decide) only [setR_other, setR_same])
      have fin : setR (setR (setR (setR (CG c) rNG a) rFL 1) rG3 t) rNG (a + 1) =
          setR (setR (setR (CG c) rNG (a + 1)) rFL 1) rG3 t := by
        rw [setR_comm _ (show rG3 ≠ rNG by decide), setR_comm _ (show rFL ≠ rNG by decide), setR_setR]
      rwa [fin] at e)
    (fun _ a ct tt _ p _ => by
      have e := hstep a (setR (setR (setR (setR (CG c) rNG a) rFL 1) rG1 ct) rG3 tt) p
        (by simp (disch := decide) only [setR_other, setR_same])
      have fin : setR (setR (setR (setR (setR (CG c) rNG a) rFL 1) rG1 ct) rG3 tt) rNG (a + 1) =
          setR (setR (setR (setR (CG c) rNG (a + 1)) rFL 1) rG1 ct) rG3 tt := by
        rw [setR_comm _ (show rG3 ≠ rNG by decide), setR_comm _ (show rG1 ≠ rNG by decide), setR_comm _ (show rFL ≠ rNG by decide), setR_setR]
      rwa [fin] at e)
    (fun _ a c1 c2 tt _ _ p _ => by
      have e := hstep a (setR (setR (setR (setR (setR (CG c) rNG a) rFL 1) rG1 c1) rG2 c2) rG3 tt) p
        (by simp (disch := decide) only [setR_other, setR_same])
      have fin : setR (setR (setR (setR (setR (setR (CG c) rNG a) rFL 1) rG1 c1) rG2 c2) rG3 tt) rNG (a + 1) =
          setR (setR (setR (setR (setR (CG c) rNG (a + 1)) rFL 1) rG1 c1) rG2 c2) rG3 tt := by
        rw [setR_comm _ (show rG3 ≠ rNG by decide), setR_comm _ (show rG2 ≠ rNG by decide), setR_comm _ (show rG1 ≠ rNG by decide), setR_comm _ (show rFL ≠ rNG by decide), setR_setR]
      rwa [fin] at e)
    (fun _ a t p _ => by
      have e := hstep a (setR (setR (setR (CG c) rNG a) rFL 1) rG3 t) p
        (by simp (disch := decide) only [setR_other, setR_same])
      have fin : setR (setR (setR (setR (CG c) rNG a) rFL 1) rG3 t) rNG (a + 1) =
          setR (setR (setR (CG c) rNG (a + 1)) rFL 1) rG3 t := by
        rw [setR_comm _ (show rG3 ≠ rNG by decide), setR_comm _ (show rFL ≠ rNG by decide), setR_setR]
      rwa [fin] at e)
    c.gates 0 (encodeHeader c.ancillas c.output.val) rfl hlen trivial
  rw [scanFold_count, scanOut_nil, Nat.zero_add,
      setR_of_eq _ _ _ (h0 rNG (by decide))] at h
  exact h

def aStepX : Stmt NR := copyM eC_Zt eC_one
def aStepC : Stmt NR := .seq (copyM eC_Xc eC_Xt) (copyM eC_Zt eC_Zc)
def aStepH : Stmt NR :=
  .seq (andM eC_Xt eC_Zt eC_one)
    (.seq (copyM eC_Xt eC_Zt) (.seq (copyM eC_Zt eC_Xt) (copyM eC_Xt eC_Zt)))

def ifEqEmit (body : Stmt NR) : Stmt NR :=
  .seq (ifE eC_diff body .skip) (.inc rCur)

def skipHdr : Stmt NR :=
  .seq (readN rC1) (.seq (clear rC1) (.seq (readN rC1) (clear rC1)))

def backBody : Stmt NR :=
  .seq (.dec rNG) (.seq .rewind (.seq skipHdr
    (.seq (scan (ifEqEmit aStepX) (ifEqEmit aStepC) (ifEqEmit .skip) (ifEqEmit aStepH))
      (clear rCur))))

def cBack : Stmt NR := .seq countGates (.whileNZ rNG backBody)

theorem skipHdr_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (hB : 100 * (n + Ac c) + 100 + (encodeQuantumCircuit c).length ≤ B)
    (ρ : Regs NR) (hc : Clean ρ) (hC1 : ρ rC1 = 0) :
    Runs (encodeQuantumCircuit c) skipHdr ρ 0 ρ (encodeHeader c.ancillas c.output.val).length
      (cb B 500 2) [] := by
  let w := encodeQuantumCircuit c
  have hw1 : w = [] ++ encodeNat c.ancillas ++ .sep :: (encodeNat c.output.val ++ .sep :: encodeQuantumGates c.gates) := by
    simp [w, encodeQuantumCircuit, encodeHeader, List.append_assoc]
  have r1 := readN_spec (w := w) B rC1 (by decide) ρ hc hC1
    [] (encodeNat c.output.val ++ .sep :: encodeQuantumGates c.gates) c.ancillas hw1
    (by unfold Ac at hB; omega)
  let p1 := (encodeNat c.ancillas ++ [OutSym.sep]).length
  have hp1 : ([] : List OutSym).length + (encodeNat c.ancillas).length + 1 = p1 := by simp [p1]
  rw [hp1] at r1
  have cl1 := clear_spec (w := w) rC1 (setR ρ rC1 c.ancillas) p1
  rw [setR_same, setR_setR, setR_of_eq _ _ _ hC1] at cl1
  have hw2 : w = (encodeNat c.ancillas ++ [OutSym.sep]) ++ (encodeNat c.output.val ++ .sep :: encodeQuantumGates c.gates) := by
    simp [w, encodeQuantumCircuit, encodeHeader, List.append_assoc]
  have r2 := readN_spec (w := w) B rC1 (by decide) ρ hc hC1
    (encodeNat c.ancillas ++ [OutSym.sep]) (encodeQuantumGates c.gates) c.output.val hw2
    (by unfold Ac at hB; omega)
  let ph := (encodeHeader c.ancillas c.output.val).length
  have hph : p1 + (encodeNat c.output.val).length + 1 = ph := by
    simp [ph, p1, encodeHeader]; omega
  rw [hph] at r2
  have cl2 := clear_spec (w := w) rC1 (setR ρ rC1 c.output.val) ph
  rw [setR_same, setR_setR, setR_of_eq _ _ _ hC1] at cl2
  refine ((r1.seq (cl1.seq (r2.seq cl2))).mono ?_).out (by simp)
  have ha : 6 * c.ancillas + 2 ≤ cb B 8 2 := Nat.le_trans (cb_lin (B := B) 6 2 (by unfold Ac at hB; omega)) (cb_d (by omega))
  have ho : 6 * c.output.val + 2 ≤ cb B 8 2 := Nat.le_trans (cb_lin (B := B) 6 2 (by unfold Ac at hB; omega)) (cb_d (by omega))
  unfold cb at ha ho ⊢; omega

theorem ifEqEmit_spec {w : List OutSym} (B : Nat) (body : Stmt NR) (ρ : Regs NR) (p : Nat)
    (k j : Nat) (hc : Clean ρ) (hNG : ρ rNG = k) (hCur : ρ rCur = j) (hk : k ≤ B) (hj : j ≤ B)
    (o : List OutSym) (hb : j = k → Runs w body ρ p ρ p (cb B 24000 2) o) :
    Runs w (ifEqEmit body) ρ p (setR ρ rCur (j + 1)) p (cb B 25000 2) (if j = k then o else []) := by
  have hev : eC_diff.eval ρ = (j - k) + (k - j) := by
    simp only [eC_diff, Ex.eval, hCur, hNG]
  have hall : eC_diff.AllLe ρ B := by
    simp only [eC_diff, Ex.AllLe, Ex.eval, hCur, hNG]; omega
  have hif := ifE_spec (w := w) B eC_diff body .skip ρ ρ p p (cb B 24000 2)
    (if j = k then o else []) (hc rCF (by decide)) hc.tz (by decide) (by decide) hall
    (fun hz => by
      rw [hev] at hz
      have hjk : j = k := by omega
      rw [ite_eq_left hjk]
      exact hb hjk)
    (fun hnz => by
      rw [hev] at hnz
      have hjk : j ≠ k := by omega
      rw [ite_eq_right hjk]
      exact (Runs.skip ρ p).mono (Nat.zero_le _))
  have hinc := Runs.inc (w := w) rCur ρ p
  rw [hCur] at hinc
  refine ((hif.seq hinc).mono ?_).out (by simp)
  have h1 : cb B eC_diff.cc eC_diff.dd ≤ cb B 200 2 := by
    have hc' : eC_diff.cc ≤ 200 := by decide
    have hd' : eC_diff.dd ≤ 2 := by decide
    exact Nat.le_trans (cb_c hc') (cb_d hd')
  have h2 : 6 * B + 7 ≤ cb B 13 2 :=
    Nat.le_trans (cb_lin (B := B) 6 7 (Nat.le_refl B)) (cb_d (by omega))
  unfold cb at h1 h2 ⊢; omega

theorem backScan_spec {n : Nat} (c : QuantumCircuit n) (B k : Nat)
    (hB : 100 * (n + Ac c) + 100 + (encodeQuantumCircuit c).length ≤ B)
    (hk : k < c.gates.length) :
    Runs (encodeQuantumCircuit c)
      (scan (ifEqEmit aStepX) (ifEqEmit aStepC) (ifEqEmit .skip) (ifEqEmit aStepH))
      (setR (CG c) rNG k) (encodeHeader c.ancillas c.output.val).length
      (setR (setR (CG c) rNG k) rCur c.gates.length) (encodeQuantumCircuit c).length
      (cb B 26000 3) (E (Wc c) (stepNG (n + c.ancillas) c.gates[k])) := by
  let w := encodeQuantumCircuit c
  let m := n + c.ancillas
  have hlen : c.gates.length + 1 ≤ B := by
    have := length_le_encodeQuantumCircuit c; omega
  have h0 : ∀ r, r ∈ [rFL, rG1, rG2, rG3, rCur] → CG c r = 0 := fun r hr => by
    apply CG_other c r <;> (intro e; rw [e] at hr; revert hr; decide)
  let St : Nat → Regs NR := fun j => setR (setR (CG c) rNG k) rCur j
  have hStC : ∀ j, Clean (St j) := fun j =>
    ((CG_clean c).setR rNG (by decide) k).setR rCur (by decide) j
  have hSt0 : ∀ j, St j rFL = 0 ∧ St j rG1 = 0 ∧ St j rG2 = 0 ∧ St j rG3 = 0 := fun j => by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (simp (disch := decide) only [St, setR_other]; exact h0 _ (by decide))
  have hStM : ∀ j, St j rM = m := fun j => by
    simp (disch := decide) only [St, setR_other, CG_M]; rfl
  have hStW : ∀ j, St j rW = Wc c := fun j => by
    simp (disch := decide) only [St, setR_other, CG_W]
  have hscan := scan_spec (w := w) B 25000 2 (by decide)
    (ifEqEmit aStepX) (ifEqEmit aStepC) (ifEqEmit .skip) (ifEqEmit aStepH)
    St (fun _ j => j + 1) (fun g j => if j = k then E (Wc c) (stepNG m g) else [])
    hStC hSt0 (by unfold Ac at hB; unfold m; omega)
    (fun gs j => j + gs.length = c.gates.length) (fun _ _ _ h => by simp at h ⊢; omega)
    -- X case
    (fun gs j t p hok => by
      let ρ := setR (setR (St j) rFL 1) rG3 t.val
      have hρc : Clean ρ := ((hStC j).setR rFL (by decide) 1).setR rG3 (by decide) t.val
      have hrun := ifEqEmit_spec (w := w) B aStepX ρ p k j hρc
        (by simp (disch := decide) only [ρ, St, setR_other, setR_same])
        (by simp (disch := decide) only [ρ, St, setR_other, setR_same])
        (by omega) (by simp at hok; omega) (E (Wc c) (stepNG m (.x t)))
        (fun _ => by
          have hm := copyM_spec (w := w) B eC_Zt eC_one small_eC_Zt small_eC_one ρ p hρc
            (by simp (disch := decide) only [eC_Zt, Ex.AllLe, Ex.eval, ρ, setR_other, setR_same, hStM]; unfold Ac at hB; unfold m; omega)
            (by simp only [eC_one, Ex.AllLe]; omega)
            (by simp (disch := decide) only [eC_Zt, eC_one, Ex.eval, ρ, setR_other, setR_same, hStM, hStW]; unfold Ac at hB; unfold Wc m Ac; omega)
          rw [show ρ rW = Wc c by simp (disch := decide) only [ρ, setR_other, hStW]] at hm
          exact (hm.mono (cb_c (by omega))).out (by
            simp (disch := decide) only [stepNG, eC_Zt, eC_one, Ex.eval, ρ, setR_other, setR_same, hStM]))
      have fin : setR ρ rCur (j + 1) = setR (setR (St (j + 1)) rFL 1) rG3 t.val := by
        simp only [ρ, St]
        rw [setR_comm _ (show rG3 ≠ rCur by decide), setR_comm _ (show rFL ≠ rCur by decide), setR_setR]
      rwa [fin] at hrun)
    -- CNOT case
    (fun gs j ct tt hct p hok => by
      let ρ := setR (setR (setR (St j) rFL 1) rG1 ct.val) rG3 tt.val
      have hρc : Clean ρ := (((hStC j).setR rFL (by decide) 1).setR rG1 (by decide) ct.val).setR rG3 (by decide) tt.val
      have hrun := ifEqEmit_spec (w := w) B aStepC ρ p k j hρc
        (by simp (disch := decide) only [ρ, St, setR_other, setR_same])
        (by simp (disch := decide) only [ρ, St, setR_other, setR_same])
        (by omega) (by simp at hok; omega) (E (Wc c) (stepNG m (.cnot ct tt hct)))
        (fun _ => by
          have hm1 := copyM_spec (w := w) B eC_Xc eC_Xt small_eC_Xc small_eC_Xt ρ p hρc
            (by simp (disch := decide) only [eC_Xc, Ex.AllLe, Ex.eval, ρ, setR_other, setR_same]; unfold Ac at hB; unfold m; omega)
            (by simp (disch := decide) only [eC_Xt, Ex.AllLe, Ex.eval, ρ, setR_same]; unfold Ac at hB; unfold m; omega)
            (by simp (disch := decide) only [eC_Xc, eC_Xt, Ex.eval, ρ, setR_other, setR_same, hStW]; unfold Ac at hB; unfold Wc m Ac; omega)
          have hm2 := copyM_spec (w := w) B eC_Zt eC_Zc small_eC_Zt small_eC_Zc ρ p hρc
            (by simp (disch := decide) only [eC_Zt, Ex.AllLe, Ex.eval, ρ, setR_other, setR_same, hStM]; unfold Ac at hB; unfold m; omega)
            (by simp (disch := decide) only [eC_Zc, Ex.AllLe, Ex.eval, ρ, setR_other, setR_same, hStM]; unfold Ac at hB; unfold m; omega)
            (by simp (disch := decide) only [eC_Zt, eC_Zc, Ex.eval, ρ, setR_other, setR_same, hStM, hStW]; unfold Ac at hB; unfold Wc m Ac; omega)
          have hρW : ρ rW = Wc c := by simp (disch := decide) only [ρ, setR_other, hStW]
          rw [hρW] at hm1 hm2
          refine ((hm1.seq hm2).mono (by unfold cb; omega)).out ?_
          rw [← E_append]
          simp (disch := decide) only [stepNG, eC_Xc, eC_Xt, eC_Zt, eC_Zc, Ex.eval, ρ, setR_other, setR_same, hStM])
      have fin : setR ρ rCur (j + 1) = setR (setR (setR (St (j + 1)) rFL 1) rG1 ct.val) rG3 tt.val := by
        simp only [ρ, St]
        rw [setR_comm _ (show rG3 ≠ rCur by decide), setR_comm _ (show rG1 ≠ rCur by decide), setR_comm _ (show rFL ≠ rCur by decide), setR_setR]
      rwa [fin] at hrun)
    -- Toffoli case
    (fun gs j c1 c2 tt h1 h2 p hok => by
      let ρ := setR (setR (setR (setR (St j) rFL 1) rG1 c1.val) rG2 c2.val) rG3 tt.val
      have hρc : Clean ρ := ((((hStC j).setR rFL (by decide) 1).setR rG1 (by decide) c1.val).setR rG2 (by decide) c2.val).setR rG3 (by decide) tt.val
      have hrun := ifEqEmit_spec (w := w) B .skip ρ p k j hρc
        (by simp (disch := decide) only [ρ, St, setR_other, setR_same])
        (by simp (disch := decide) only [ρ, St, setR_other, setR_same])
        (by omega) (by simp at hok; omega) (E (Wc c) (stepNG m (.toffoli c1 c2 tt h1 h2)))
        (fun _ => (Runs.skip ρ p).mono (Nat.zero_le _))
      have fin : setR ρ rCur (j + 1) = setR (setR (setR (setR (St (j + 1)) rFL 1) rG1 c1.val) rG2 c2.val) rG3 tt.val := by
        simp only [ρ, St]
        rw [setR_comm _ (show rG3 ≠ rCur by decide), setR_comm _ (show rG2 ≠ rCur by decide), setR_comm _ (show rG1 ≠ rCur by decide), setR_comm _ (show rFL ≠ rCur by decide), setR_setR]
      rwa [fin] at hrun)
    -- H case
    (fun gs j t p hok => by
      let ρ := setR (setR (St j) rFL 1) rG3 t.val
      have hρc : Clean ρ := ((hStC j).setR rFL (by decide) 1).setR rG3 (by decide) t.val
      have hrun := ifEqEmit_spec (w := w) B aStepH ρ p k j hρc
        (by simp (disch := decide) only [ρ, St, setR_other, setR_same])
        (by simp (disch := decide) only [ρ, St, setR_other, setR_same])
        (by omega) (by simp at hok; omega) (E (Wc c) (stepNG m (.h t)))
        (fun _ => by
          have hallXt : eC_Xt.AllLe ρ B := by
            simp (disch := decide) only [eC_Xt, Ex.AllLe, Ex.eval, ρ, setR_same]; unfold Ac at hB; unfold m; omega
          have hallZt : eC_Zt.AllLe ρ B := by
            simp (disch := decide) only [eC_Zt, Ex.AllLe, Ex.eval, ρ, setR_other, setR_same, hStM]; unfold Ac at hB; unfold m; omega
          have hm1 := andM_spec (w := w) B eC_Xt eC_Zt eC_one small_eC_Xt small_eC_Zt small_eC_one ρ p hρc
            hallXt hallZt (by simp only [eC_one, Ex.AllLe]; omega)
            (by simp (disch := decide) only [eC_Xt, eC_Zt, eC_one, Ex.eval, ρ, setR_other, setR_same, hStM, hStW]; unfold Ac at hB; unfold Wc m Ac; omega)
          have hm2 := copyM_spec (w := w) B eC_Xt eC_Zt small_eC_Xt small_eC_Zt ρ p hρc hallXt hallZt
            (by simp (disch := decide) only [eC_Xt, eC_Zt, Ex.eval, ρ, setR_other, setR_same, hStM, hStW]; unfold Ac at hB; unfold Wc m Ac; omega)
          have hm3 := copyM_spec (w := w) B eC_Zt eC_Xt small_eC_Zt small_eC_Xt ρ p hρc hallZt hallXt
            (by simp (disch := decide) only [eC_Xt, eC_Zt, Ex.eval, ρ, setR_other, setR_same, hStM, hStW]; unfold Ac at hB; unfold Wc m Ac; omega)
          have hρW : ρ rW = Wc c := by simp (disch := decide) only [ρ, setR_other, hStW]
          rw [hρW] at hm1 hm2 hm3
          refine ((hm1.seq (hm2.seq (hm3.seq hm2))).mono (by unfold cb; omega)).out ?_
          rw [← E_append, ← E_append, ← E_append]
          simp (disch := decide) only [stepNG, eC_Xt, eC_Zt, eC_one, Ex.eval, ρ, setR_other, setR_same, hStM, List.append_assoc])
      have fin : setR ρ rCur (j + 1) = setR (setR (St (j + 1)) rFL 1) rG3 t.val := by
        simp only [ρ, St]
        rw [setR_comm _ (show rG3 ≠ rCur by decide), setR_comm _ (show rFL ≠ rCur by decide), setR_setR]
      rwa [fin] at hrun)
    c.gates 0 (encodeHeader c.ancillas c.output.val) rfl hlen (by simp)
  rw [scanFold_count, Nat.zero_add, scanOut_at] at hscan
  have hcond : 0 ≤ k ∧ k < 0 + c.gates.length := ⟨Nat.zero_le k, by omega⟩
  rw [dite_eq_left hcond] at hscan
  have hSt0eq : St 0 = setR (CG c) rNG k := by
    simp only [St]
    exact setR_of_eq _ _ _ (by rw [setR_other _ _ (by decide)]; exact h0 rCur (by decide))
  rw [hSt0eq] at hscan
  exact (hscan.mono (cb_c (by omega))).out (by simp [m])

theorem cBack_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (hB : 100 * (n + Ac c) + 100 + (encodeQuantumCircuit c).length ≤ B) :
    Runs (encodeQuantumCircuit c) cBack (CG c) (encodeHeader c.ancillas c.output.val).length
      (CG c) (encodeQuantumCircuit c).length (cb B 30000 4) (E (Wc c) (backNG c)) := by
  let w := encodeQuantumCircuit c
  let m := n + c.ancillas
  have hG : c.gates.length ≤ B := by
    have := length_le_encodeQuantumCircuit c; omega
  have h0 : ∀ r, r ∈ [rNG, rCur, rC1] → CG c r = 0 := fun r hr => by
    apply CG_other c r <;> (intro e; rw [e] at hr; revert hr; decide)
  have s1 := countGates_spec c B hB
  -- While loop: Inv k ρ p := ρ = setR (CG c) rNG k ∧ p = w.length
  let Inv : Nat → Nat → Regs NR → Nat → Prop := fun rem k ρ p =>
    rem = k ∧ k ≤ c.gates.length ∧ ρ = setR (CG c) rNG k ∧ p = w.length
  let Out : Nat → List OutSym := fun k => E (Wc c) ((c.gates.take k).reverse.flatMap (stepNG m))
  obtain ⟨k', ρ', p', ⟨hk'0, _, hρ', hp'⟩, hloop⟩ :=
    Runs.whileG (w := w) rNG backBody (cb B 28000 3) Inv Out
      (fun a ρ p ⟨ha, _, hρ, _⟩ => by
        subst ha hρ
        exact ⟨by rw [setR_same], by simp [Out]⟩)
      (fun rem a ρ p ⟨ha, hle, hρ, hp⟩ => by
        subst ha hρ hp
        refine ⟨by rw [setR_same]; omega, rem, setR (CG c) rNG rem, w.length,
          E (Wc c) (stepNG m c.gates[rem]), ⟨rfl, by omega, rfl, rfl⟩, ?_, ?_⟩
        · have d1 := Runs.dec (w := w) rNG (setR (CG c) rNG (rem + 1)) w.length
          rw [setR_same, setR_setR, Nat.add_sub_cancel] at d1
          have d2 := Runs.rewind (w := w) (setR (CG c) rNG rem) w.length
          have hcRem : Clean (setR (CG c) rNG rem) := (CG_clean c).setR rNG (by decide) rem
          have d3 := skipHdr_spec c B hB (setR (CG c) rNG rem) hcRem
            (by rw [setR_other _ _ (by decide)]; exact h0 rC1 (by decide))
          have d4 := backScan_spec c B rem hB (by omega)
          have d5 := clear_spec (w := w) rCur (setR (setR (CG c) rNG rem) rCur c.gates.length) w.length
          rw [setR_same, setR_setR] at d5
          have hfin5 : setR (setR (CG c) rNG rem) rCur 0 = setR (CG c) rNG rem :=
            setR_of_eq _ _ _ (by rw [setR_other _ _ (by decide)]; exact h0 rCur (by decide))
          rw [hfin5] at d5
          refine ((d1.seq (d2.seq (d3.seq (d4.seq d5)))).mono ?_).out (by simp [m])
          have ha1 : w.length + 2 ≤ cb B 3 3 :=
            Nat.le_trans (by omega) (Nat.le_trans (cb_lin (B := B) (v := w.length) 1 2 (by unfold w; omega)) (cb_d (by omega)))
          have ha2 : 6 * c.gates.length + 2 ≤ cb B 8 3 :=
            Nat.le_trans (cb_lin (B := B) 6 2 hG) (cb_d (by omega))
          have ha3 : cb B 500 2 ≤ cb B 500 3 := cb_d (by omega)
          have ha4 : 2 ≤ cb B 2 3 := le_cb B 2 3
          unfold cb at ha1 ha2 ha3 ha4 ⊢; omega
        · simp only [Out]
          rw [take_reverse_flatMap_succ (stepNG m) c.gates rem (by omega), E_append])
      c.gates.length c.gates.length (setR (CG c) rNG c.gates.length) w.length
      ⟨rfl, Nat.le_refl _, rfl, rfl⟩
  subst hk'0 hρ' hp'
  rw [setR_of_eq _ _ _ (h0 rNG (by decide))] at hloop
  refine ((s1.seq hloop).mono ?_).out ?_
  · have hlp := cb_loop (B := B) (m := c.gates.length) 28000 3 hG
    simp only [Nat.reduceAdd] at hlp
    have h1 : cb B 901 3 ≤ cb B 901 4 := cb_d (by omega)
    unfold cb at hlp h1 ⊢; omega
  · simp [Out, backNG, m]

/-! ## 7. Stages 4–6: Dot Product, NoX Prefix-AND Chain, and Output Gate -/

def cDot : Stmt NR :=
  .seq (setE rC1 (.reg rN))
    (.seq (forN rI1 rC1 (andM eC_dotZ eC_dotX eC_one)) (clear rI1))

theorem cDot_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (hB : 100 * (n + Ac c) + 100 + (encodeQuantumCircuit c).length ≤ B) (p : Nat) :
    Runs (encodeQuantumCircuit c) cDot (CG c) p (CG c) p (cb B 8000 3)
      (E (Wc c) (dotNG c)) := by
  let w := encodeQuantumCircuit c
  have h0 : ∀ r, r ∈ [rI1, rC1] → CG c r = 0 := fun r hr => by
    apply CG_other c r <;> (intro e; rw [e] at hr; revert hr; decide)
  have s1 := setE_to' (w := w) B rC1 (by decide) (.reg rN) (by decide) (CG c) p (CG_clean c)
    (by simp only [Ex.AllLe, CG_N]; omega) (h0 rC1 (by decide)) n (by simp [Ex.eval, CG_N]) (by decide)
  have s2 := forN_spec (w := w) rI1 rC1 (by decide) (andM eC_dotZ eC_dotX eC_one)
    (cb B 6000 2) n (CG c) p
    (fun i => E (Wc c) (andG (3 + (n + c.ancillas) + c.ancillas + i) (Ac c + i) 1))
    (fun i hi => by
      let ρ := setR (setR (CG c) rI1 i) rC1 (n - i)
      have hρc : Clean ρ := ((CG_clean c).setR rI1 (by decide) i).setR rC1 (by decide) (n - i)
      have hm := andM_spec (w := w) B eC_dotZ eC_dotX eC_one small_eC_dotZ small_eC_dotX small_eC_one ρ p hρc
        (by simp (disch := decide) only [eC_dotZ, Ex.AllLe, Ex.eval, ρ, setR_other, setR_same, CG_M, CG_ANC]; unfold Ac at hB; omega)
        (by simp (disch := decide) only [eC_dotX, Ex.AllLe, Ex.eval, ρ, setR_other, setR_same, CG_A]; omega)
        (by simp only [eC_one, Ex.AllLe]; omega)
        (by simp (disch := decide) only [eC_dotZ, eC_dotX, eC_one, Ex.eval, ρ, setR_other, setR_same, CG_M, CG_ANC, CG_A, CG_W]; unfold Ac at hB; unfold Wc Ac; omega)
      rw [show ρ rW = Wc c by simp (disch := decide) only [ρ, setR_other, CG_W]] at hm
      exact hm.out (by simp (disch := decide) only [eC_dotZ, eC_dotX, eC_one, Ex.eval, ρ, setR_other, setR_same, CG_M, CG_ANC, CG_A]))
  rw [setR_of_eq _ _ _ (h0 rI1 (by decide))] at s2
  have s3 := clear_spec (w := w) rI1 (setR (setR (CG c) rI1 n) rC1 0) p
  rw [setR_other _ _ (by decide), setR_same] at s3
  have hfin : setR (setR (setR (CG c) rI1 n) rC1 0) rI1 0 = CG c := by
    rw [setR_comm _ (show rC1 ≠ rI1 by decide), setR_setR,
        setR_of_eq _ _ _ (h0 rI1 (by decide)), setR_of_eq _ _ _ (h0 rC1 (by decide))]
  rw [hfin] at s3
  refine ((s1.seq (s2.seq s3)).mono ?_).out ?_
  · have hlp := cb_loop7 (B := B) (m := n) 6000 2 (by omega)
    simp only [Nat.reduceAdd] at hlp
    have h1 : cb B 620 2 ≤ cb B 620 3 := cb_d (by omega)
    have h2 : 6 * n + 2 ≤ cb B 8 3 :=
      Nat.le_trans (cb_lin (B := B) 6 2 (by omega)) (cb_d (by omega))
    unfold cb at hlp h1 h2 ⊢; omega
  · simp [dotNG, E_flatMap]

def cNoxInit : Stmt NR := notM eC_nox0

theorem cNoxInit_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (hB : 100 * (n + Ac c) + 100 + (encodeQuantumCircuit c).length ≤ B) (p : Nat) :
    Runs (encodeQuantumCircuit c) cNoxInit (CG c) p (CG c) p (cb B 3000 2)
      (E (Wc c) (noxInitNG c)) := by
  have h := notM_spec (w := encodeQuantumCircuit c) B eC_nox0 small_eC_nox0 (CG c) p (CG_clean c)
    (by simp only [eC_nox0, Ex.AllLe, Ex.eval, CG_M]; unfold Ac at hB; omega)
    (by simp only [eC_nox0, Ex.eval, CG_M, CG_W]; unfold Ac at hB; unfold Wc Ac; omega)
  rw [CG_W] at h
  exact h.out (by simp [noxInitNG, eC_nox0, Ex.eval, CG_M])

def cNoxLoop : Stmt NR :=
  .seq (setE rC1 (.reg rM))
    (.seq (forN rI1 rC1 (.seq (copyM eC_noxA eC_noxB) (andM eC_noxA eC_noxX eC_noxB))) (clear rI1))

theorem cNoxLoop_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (hB : 100 * (n + Ac c) + 100 + (encodeQuantumCircuit c).length ≤ B) (p : Nat) :
    Runs (encodeQuantumCircuit c) cNoxLoop (CG c) p (CG c) p (cb B 14000 3)
      (E (Wc c) (noxLoopNG c)) := by
  let w := encodeQuantumCircuit c
  let m := n + c.ancillas
  have hmB : m ≤ B := by unfold Ac at hB; unfold m; omega
  have h0 : ∀ r, r ∈ [rI1, rC1] → CG c r = 0 := fun r hr => by
    apply CG_other c r <;> (intro e; rw [e] at hr; revert hr; decide)
  have s1 := setE_to' (w := w) B rC1 (by decide) (.reg rM) (by decide) (CG c) p (CG_clean c)
    (by simp only [Ex.AllLe, CG_M]; omega) (h0 rC1 (by decide)) m (by simp [Ex.eval, CG_M, m]) (by decide)
  have s2 := forN_spec (w := w) rI1 rC1 (by decide)
    (.seq (copyM eC_noxA eC_noxB) (andM eC_noxA eC_noxX eC_noxB))
    (cb B 12000 2) m (CG c) p
    (fun j => E (Wc c) (copyG (3 + 2 * m + j) (3 + 2 * m + j + 1) ++
                        andG (3 + 2 * m + j) (3 + j) (3 + 2 * m + j + 1)))
    (fun j hj => by
      let ρ := setR (setR (CG c) rI1 j) rC1 (m - j)
      have hρc : Clean ρ := ((CG_clean c).setR rI1 (by decide) j).setR rC1 (by decide) (m - j)
      have hallA : eC_noxA.AllLe ρ B := by
        simp (disch := decide) only [eC_noxA, Ex.AllLe, Ex.eval, ρ, setR_other, setR_same, CG_M]; unfold Ac at hB; unfold m at hj; omega
      have hallB : eC_noxB.AllLe ρ B := by
        simp (disch := decide) only [eC_noxB, Ex.AllLe, Ex.eval, ρ, setR_other, setR_same, CG_M]; unfold Ac at hB; unfold m at hj; omega
      have hallX : eC_noxX.AllLe ρ B := by
        simp (disch := decide) only [eC_noxX, Ex.AllLe, Ex.eval, ρ, setR_other, setR_same]; unfold Ac at hB; unfold m at hj; omega
      have hm1 := copyM_spec (w := w) B eC_noxA eC_noxB small_eC_noxA small_eC_noxB ρ p hρc hallA hallB
        (by simp (disch := decide) only [eC_noxA, eC_noxB, Ex.eval, ρ, setR_other, setR_same, CG_M, CG_W]; unfold Ac at hB; unfold m at hj; unfold Wc Ac; omega)
      have hm2 := andM_spec (w := w) B eC_noxA eC_noxX eC_noxB small_eC_noxA small_eC_noxX small_eC_noxB ρ p hρc hallA hallX hallB
        (by simp (disch := decide) only [eC_noxA, eC_noxX, eC_noxB, Ex.eval, ρ, setR_other, setR_same, CG_M, CG_W]; unfold Ac at hB; unfold m at hj; unfold Wc Ac; omega)
      have hρW : ρ rW = Wc c := by simp (disch := decide) only [ρ, setR_other, CG_W]
      rw [hρW] at hm1 hm2
      refine ((hm1.seq hm2).mono (by unfold cb; omega)).out ?_
      rw [← E_append]
      simp (disch := decide) only [eC_noxA, eC_noxX, eC_noxB, Ex.eval, ρ, setR_other, setR_same, CG_M, m])
  rw [setR_of_eq _ _ _ (h0 rI1 (by decide))] at s2
  have s3 := clear_spec (w := w) rI1 (setR (setR (CG c) rI1 m) rC1 0) p
  rw [setR_other _ _ (by decide), setR_same] at s3
  have hfin : setR (setR (setR (CG c) rI1 m) rC1 0) rI1 0 = CG c := by
    rw [setR_comm _ (show rC1 ≠ rI1 by decide), setR_setR,
        setR_of_eq _ _ _ (h0 rI1 (by decide)), setR_of_eq _ _ _ (h0 rC1 (by decide))]
  rw [hfin] at s3
  refine ((s1.seq (s2.seq s3)).mono ?_).out ?_
  · have hlp := cb_loop7 (B := B) (m := m) 12000 2 hmB
    simp only [Nat.reduceAdd] at hlp
    have h1 : cb B 620 2 ≤ cb B 620 3 := cb_d (by omega)
    have h2 : 6 * m + 2 ≤ cb B 8 3 :=
      Nat.le_trans (cb_lin (B := B) 6 2 hmB) (cb_d (by omega))
    unfold cb at hlp h1 h2 ⊢; omega
  · simp [noxLoopNG, E_flatMap, m]

def cOut : Stmt NR := andM eC_outA eC_one eC_two

theorem cOut_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (hB : 100 * (n + Ac c) + 100 + (encodeQuantumCircuit c).length ≤ B) (p : Nat) :
    Runs (encodeQuantumCircuit c) cOut (CG c) p (CG c) p (cb B 6000 2)
      (E (Wc c) (outNG c)) := by
  have h := andM_spec (w := encodeQuantumCircuit c) B eC_outA eC_one eC_two
    small_eC_outA small_eC_one small_eC_two (CG c) p (CG_clean c)
    (by simp only [eC_outA, Ex.AllLe, Ex.eval, CG_M]; unfold Ac at hB; omega)
    (by simp only [eC_one, Ex.AllLe]; omega)
    (by simp only [eC_two, Ex.AllLe]; omega)
    (by simp only [eC_outA, eC_one, eC_two, Ex.eval, CG_M, CG_W]; unfold Ac at hB; unfold Wc Ac; omega)
  rw [CG_W] at h
  exact h.out (by simp [outNG, eC_outA, eC_one, eC_two, Ex.eval, CG_M])

/-! ## 8. Full emitter and `toffoliFree_in_uniformP` -/

def cliffordEmitter : Stmt NR :=
  .seq cSetup (.seq cHeader (.seq cInit (.seq cBack
    (.seq cDot (.seq cNoxInit (.seq cNoxLoop cOut))))))

theorem cliffordEmitter_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (hB : 100 * (n + Ac c) + 100 + (encodeQuantumCircuit c).length ≤ B) :
    Runs (encodeQuantumCircuit c) cliffordEmitter (init0 n) (encodeQuantumCircuit c).length
      (CG c) (encodeQuantumCircuit c).length (cb B 100000 4)
      (encodeClassicalCircuit (compileClifford c)) := by
  let ph := (encodeHeader c.ancillas c.output.val).length
  let L := (encodeQuantumCircuit c).length
  have s1 := cSetup_spec c B hB
  have s2 := cHeader_spec c B hB ph
  have s3 := cInit_spec c B hB ph
  have s4 := cBack_spec c B hB
  have s5 := cDot_spec c B hB L
  have s6 := cNoxInit_spec c B hB L
  have s7 := cNoxLoop_spec c B hB L
  have s8 := cOut_spec c B hB L
  refine ((s1.seq (s2.seq (s3.seq (s4.seq (s5.seq (s6.seq (s7.seq s8))))))).mono ?_).out ?_
  · have a1 : cb B 4000 2 ≤ cb B 4000 4 := cb_d (by omega)
    have a2 : cb B 300 2 ≤ cb B 300 4 := cb_d (by omega)
    have a3 : cb B 3000 2 ≤ cb B 3000 4 := cb_d (by omega)
    have a5 : cb B 8000 3 ≤ cb B 8000 4 := cb_d (by omega)
    have a6 : cb B 3000 2 ≤ cb B 3000 4 := cb_d (by omega)
    have a7 : cb B 14000 3 ≤ cb B 14000 4 := cb_d (by omega)
    have a8 : cb B 6000 2 ≤ cb B 6000 4 := cb_d (by omega)
    unfold cb at a1 a2 a3 a5 a6 a7 a8 ⊢; omega
  · show [] ++ (encodeHeader (Ac c) 2 ++ (E (Wc c) (initNG c) ++ (E (Wc c) (backNG c) ++
        (E (Wc c) (dotNG c) ++ (E (Wc c) (noxInitNG c) ++ (E (Wc c) (noxLoopNG c) ++
          E (Wc c) (outNG c))))))) =
        encodeHeader (Ac c) 2 ++ E (Wc c) (compileCliffordNG c)
    simp only [compileCliffordNG, E_append, List.nil_append, List.append_assoc]

theorem PolyBounded.pow4 {f : Nat → Nat} (hf : PolyBounded f) :
    PolyBounded (fun n => f n ^ 4) := by
  have h2 : PolyBounded (fun n => f n * f n) := PolyBounded.mul hf hf
  have h4 : PolyBounded (fun n => (f n * f n) * (f n * f n)) := PolyBounded.mul h2 h2
  exact PolyBounded.mono (fun n => by
    show f n ^ 4 ≤ (f n * f n) * (f n * f n)
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]; exact Nat.le_refl _) h4

/-- **PROVED.** `compileClifford` preserves P-uniformity on every polynomial-size quantum family
    (regardless of Hadamard count). -/
theorem compileClifford_pUniform (f : QuantumFamily) (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas)) :
    PUniformClassical (fun n => compileClifford (f n)) := by
  obtain ⟨Lb, hLb, hlen⟩ := RM.PolyTimeComputable.length_bound hU
  have hn : PolyBounded (fun n => n) :=
    PolyBounded.mono (fun n => by rw [Nat.pow_one]; omega) (PolyBounded.succ_pow 1)
  have hA : PolyBounded (fun n => Ac (f n)) :=
    PolyBounded.add (PolyBounded.scale 3 (PolyBounded.add hn hAnc)) (PolyBounded.const 4)
  have hB : PolyBounded (fun n => 100 * (n + Ac (f n)) + 100 + Lb n + 1) :=
    PolyBounded.add (PolyBounded.add (PolyBounded.add
      (PolyBounded.scale 100 (PolyBounded.add hn hA)) (PolyBounded.const 100)) hLb) (PolyBounded.const 1)
  have hcost : PolyBounded (fun n => cb (100 * (n + Ac (f n)) + 100 + Lb n) 100000 4) :=
    PolyBounded.mono (fun n => Nat.le_refl _) (PolyBounded.scale 100000 (PolyBounded.pow4 hB))
  unfold PUniformClassical
  refine polyTime_compose hU cliffordEmitter
    (fun n => encodeClassicalCircuit (compileClifford (f n))) _ hcost ?_
  intro n
  obtain ⟨cost, hle, hexec⟩ :=
    cliffordEmitter_spec (f n) (100 * (n + Ac (f n)) + 100 + Lb n) (by have := hlen n; omega)
  exact ⟨CG (f n), _, cost, hle, hexec⟩

/-- **PROVED (unconditional).** Every language decided by a P-uniform polynomial-size
    Toffoli-free `{X, CNOT, H}` quantum circuit family (with arbitrary Hadamard count)
    belongs to `UniformP`. -/
theorem toffoliFree_in_uniformP {L : Language} {f : QuantumFamily}
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hDec : DecidesQuantum f L)
    (hT : ∀ n, toffoliCount (f n).gates = 0) :
    UniformP L := by
  have hSize := compileClifford_size_poly f hAnc hGates
  refine ⟨fun n => compileClifford (f n), compileClifford_pUniform f hU hAnc,
    hSize.1, hSize.2, ?_⟩
  intro x
  rw [compileClifford_correct, heisenbergAccept_iff (f x.length) (Bits.ofList x) (hT x.length)]
  constructor
  · exact (hDec x).1
  · intro ha
    apply Classical.byContradiction
    intro hn
    exact accepts_not_rejects _ _ ha ((hDec x).2 hn)

end CliffordUniform
end PvsBQP
