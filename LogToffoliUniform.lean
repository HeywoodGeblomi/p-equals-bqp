import LogToffoliUniformCore
import CliffordUniform
import RMTop
import RegisterMachine

/-!
# P-Uniform Classical Simulation of `O(log n)`-Toffoli Quantum Circuits (`UniformP`)

We build a verified structured register-machine emitter `ltEmitter : RM.Stmt RM.NR`
that transforms `encodeQuantumCircuit c` into `encodeClassicalCircuit (compileLogToffoli c)`
in polynomial time `cb B 350000 5`, where
`B = 100 * (n + Ac c) + 100 + (encodeQuantumCircuit c).length`.

Via `RM.polyTime_compose`, `compileLogToffoli` preserves `PUniformQuantum → PUniformClassical`
on polynomial-size `LogToffoli` families (with arbitrary Hadamard count). Combining this with
`compileLogToffoli_correct` and `compileLogToffoli_ancillas_poly` / `compileLogToffoli_gates_poly`
yields:

* `compileLogToffoli_pUniform`
* `logToffoli_in_uniformP`
* `logToffoliSimGap_closed : LogToffoliSimGap`
* `P_eq_BQP_of_logToffoliConjecture_direct`
-/

namespace PvsBQP
namespace LogToffoliUniform

open LHC RM

/-! ## 1. Registers and global layout state -/

/-- Work-block start `Y = X + Nc c`. -/
abbrev rY : Rg := 15
/-- Scratch start `S = Y + 3 + 3 * Mc c + Tc c`. -/
abbrev rS : Rg := 16
/-- Reverse-pass gate counter `rem`. -/
abbrev rNG : Rg := 17
/-- Forward scan gate index. -/
abbrev rCur : Rg := 18
/-- Low bit `s % 2` of Toffoli slot `s = kk % 4`. -/
abbrev rS0 : Rg := 19
/-- High bit `(s / 2) % 2` of Toffoli slot `s = kk % 4`. -/
abbrev rS1 : Rg := rB1
/-- Temporary quotient register for `halve`. -/
abbrev rTmp : Rg := rB2

/-- Global register state after header parsing, Toffoli counting, and layout setup. -/
def LTG {n : Nat} (c : QuantumCircuit n) : Regs NR :=
  setR (setR (setR (setR (setR (setR (setR (setR (setR (setR (setR (setR (setR (setR (init0 n)
    rANC c.ancillas) rOQ c.output.val) rH (Tc c)) rM (Mc c)) rK (Kc c)) rR (Rc c)) rV (Vc c))
    rNN (Nc c)) rQ (Qc c)) rX0 1) rXE (XEc c)) rOC (OUTc c)) rA (Ac c)) rW (Wc c)

theorem LTG_val {n : Nat} (c : QuantumCircuit n) (r : Rg) : LTG c r =
    if r = rW then Wc c else if r = rA then Ac c else if r = rOC then OUTc c else
    if r = rXE then XEc c else if r = rX0 then 1 else if r = rQ then Qc c else
    if r = rNN then Nc c else if r = rV then Vc c else if r = rR then Rc c else
    if r = rK then Kc c else if r = rM then Mc c else if r = rH then Tc c else
    if r = rOQ then c.output.val else if r = rANC then c.ancillas else init0 n r := rfl

@[simp] theorem LTG_N {n : Nat} (c : QuantumCircuit n) : LTG c rN = n := by
  simp (config := {decide := true}) [LTG_val, init0]
@[simp] theorem LTG_ANC {n : Nat} (c : QuantumCircuit n) : LTG c rANC = c.ancillas := by
  simp (config := {decide := true}) [LTG_val]
@[simp] theorem LTG_OQ {n : Nat} (c : QuantumCircuit n) : LTG c rOQ = c.output.val := by
  simp (config := {decide := true}) [LTG_val]
@[simp] theorem LTG_H {n : Nat} (c : QuantumCircuit n) : LTG c rH = Tc c := by
  simp (config := {decide := true}) [LTG_val]
@[simp] theorem LTG_M {n : Nat} (c : QuantumCircuit n) : LTG c rM = Mc c := by
  simp (config := {decide := true}) [LTG_val]
@[simp] theorem LTG_K {n : Nat} (c : QuantumCircuit n) : LTG c rK = Kc c := by
  simp (config := {decide := true}) [LTG_val]
@[simp] theorem LTG_R {n : Nat} (c : QuantumCircuit n) : LTG c rR = Rc c := by
  simp (config := {decide := true}) [LTG_val]
@[simp] theorem LTG_V {n : Nat} (c : QuantumCircuit n) : LTG c rV = Vc c := by
  simp (config := {decide := true}) [LTG_val]
@[simp] theorem LTG_NN {n : Nat} (c : QuantumCircuit n) : LTG c rNN = Nc c := by
  simp (config := {decide := true}) [LTG_val]
@[simp] theorem LTG_Q {n : Nat} (c : QuantumCircuit n) : LTG c rQ = Qc c := by
  simp (config := {decide := true}) [LTG_val]
@[simp] theorem LTG_X0 {n : Nat} (c : QuantumCircuit n) : LTG c rX0 = 1 := by
  simp (config := {decide := true}) [LTG_val]
@[simp] theorem LTG_XE {n : Nat} (c : QuantumCircuit n) : LTG c rXE = XEc c := by
  simp (config := {decide := true}) [LTG_val]
@[simp] theorem LTG_OC {n : Nat} (c : QuantumCircuit n) : LTG c rOC = OUTc c := by
  simp (config := {decide := true}) [LTG_val]
@[simp] theorem LTG_A {n : Nat} (c : QuantumCircuit n) : LTG c rA = Ac c := by
  simp (config := {decide := true}) [LTG_val]
@[simp] theorem LTG_W {n : Nat} (c : QuantumCircuit n) : LTG c rW = Wc c := by
  simp (config := {decide := true}) [LTG_val]

theorem LTG_hi {n : Nat} (c : QuantumCircuit n) (r : Rg) (h : 15 ≤ r.val) : LTG c r = 0 := by
  rw [LTG_val]
  have : ∀ s : Rg, s.val < 15 → r ≠ s := fun s hs e => by rw [e] at h; omega
  simp only [this rW (by decide), this rA (by decide), this rOC (by decide), this rXE (by decide),
    this rX0 (by decide), this rQ (by decide), this rNN (by decide), this rV (by decide),
    this rR (by decide), this rK (by decide), this rM (by decide), this rH (by decide),
    this rOQ (by decide), this rANC (by decide), ↓reduceIte, init0]
  have : r.val ≠ 0 := by omega
  simp [this]

theorem LTG_clean {n : Nat} (c : QuantumCircuit n) : Clean (LTG c) :=
  fun s hs => LTG_hi c s (by revert s; decide)

/-! ## 2. Layout bounds -/

theorem lt_bounds {n : Nat} (c : QuantumCircuit n) :
    1 ≤ Kc c ∧ 1 ≤ Vc c ∧ Mc c ≤ Ac c ∧ Kc c ≤ Vc c ∧ Vc c ≤ Ac c ∧
    Tc c ≤ Kc c ∧ Rc c ≤ Ac c ∧ Nc c ≤ Ac c ∧ Qc c ≤ Ac c ∧
    XEc c ≤ Ac c ∧ OUTc c ≤ Ac c ∧ Tc c ≤ c.gates.length := by
  have hK : 1 ≤ Kc c := Nat.two_pow_pos _
  have hV : 1 ≤ Vc c := by unfold Vc; exact Nat.mul_pos hK hK
  have hKV : Kc c ≤ Vc c := by unfold Vc; exact Nat.le_mul_of_pos_right _ hK
  have hTK : Tc c ≤ Kc c := Nat.le_of_lt Nat.lt_two_pow_self
  have hQA : Qc c ≤ Ac c := by
    have h1 : Qc c ≤ Vc c * Qc c := Nat.le_mul_of_pos_left _ hV
    unfold Ac OUTc XEc; omega
  have hRA : Rc c ≤ Ac c := by unfold Qc at hQA; omega
  have hNA : Nc c ≤ Ac c := by unfold Qc at hQA; omega
  have hMA : Mc c ≤ Ac c := by unfold Rc at hRA; omega
  have hTlen : Tc c ≤ c.gates.length := by
    unfold Tc
    induction c.gates with
    | nil => simp [toffoliCount]
    | cons g gs ih => cases g <;> simp [toffoliCount] <;> omega
  refine ⟨hK, hV, hMA, hKV, ?_, hTK, hRA, hNA, hQA, ?_, ?_, hTlen⟩
  · unfold Ac OUTc XEc Nc; omega
  · unfold Ac OUTc; omega
  · unfold Ac; omega

/-! ## 3. Counting Toffolis and layout setup -/

def nxT {m : Nat} : QGate m → Nat → Nat
  | .toffoli _ _ _ _ _, t => t + 1
  | .x _, t => t
  | .cnot _ _ _, t => t
  | .h _, t => t

theorem scanFold_nxT {m : Nat} : ∀ (gs : List (QGate m)) (a : Nat),
    scanFold nxT gs a = a + toffoliCount gs
  | [], a => by simp [scanFold, toffoliCount]
  | g :: gs, a => by
    rw [scanFold, scanFold_nxT gs]
    cases g <;> simp [nxT, toffoliCount] <;> omega

theorem scanOut_nilT {m : Nat} : ∀ (gs : List (QGate m)) (a : Nat),
    scanOut (fun (_ : QGate m) (_ : Nat) => ([] : List OutSym)) nxT gs a = []
  | [], a => rfl
  | g :: gs, a => by rw [scanOut, scanOut_nilT gs]; rfl

def countT : Stmt NR := scan .skip .skip (.inc rH) .skip

theorem countT_spec {w : List OutSym} {m : Nat} (B : Nat) (σ : Regs NR) (hc : Clean σ)
    (hFL : σ rFL = 0) (hG1 : σ rG1 = 0) (hG2 : σ rG2 = 0) (hG3 : σ rG3 = 0) (hH : σ rH = 0)
    (hm : m ≤ B) (gs : List (QGate m)) (pre : List OutSym) (hw : w = pre ++ encodeQuantumGates gs)
    (hlen : gs.length + 1 ≤ B) :
    Runs w countT σ pre.length (setR σ rH (toffoliCount gs)) w.length (cb B 901 3) [] := by
  have h := scan_spec (w := w) B 1 2 (by decide) .skip .skip (.inc rH) .skip
    (fun t => setR σ rH t) nxT (fun _ _ => []) (fun a => hc.setR _ (by decide) _)
    (fun a => by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp (disch := decide) only [setR_other] <;> assumption)
    hm (fun _ _ => True) (fun _ _ _ _ => trivial)
    (fun _ _ _ p _ => (Runs.skip _ p).mono (Nat.zero_le _))
    (fun _ _ _ _ _ p _ => (Runs.skip _ p).mono (Nat.zero_le _))
    (fun _ a c1 c2 t _ _ p _ => by
      have e := Runs.inc (w := w) rH
        (setR (setR (setR (setR (setR σ rH a) rFL 1) rG1 c1) rG2 c2) rG3 t) p
      simp (disch := decide) only [setR_other, setR_same] at e
      have fin : setR (setR (setR (setR (setR (setR σ rH a) rFL 1) rG1 c1) rG2 c2) rG3 t) rH (a + 1) =
          setR (setR (setR (setR (setR σ rH (nxT (.toffoli c1 c2 t ‹_› ‹_›) a)) rFL 1) rG1 c1) rG2 c2) rG3 t := by
        simp only [nxT]; regs_eq
      rw [fin] at e
      exact e.mono (le_cb B 1 2))
    (fun _ _ _ p _ => (Runs.skip _ p).mono (Nat.zero_le _))
    gs 0 pre hw hlen trivial
  rw [scanFold_nxT, scanOut_nilT, Nat.zero_add, setR_of_eq _ _ _ hH] at h
  exact h

def eLT_M : Ex NR := .add (.reg rN) (.reg rANC)
def eLT_R : Ex NR := .add (.add (.mul (.const 3) (.reg rM)) (.reg rH)) (.const 14)
def eLT_V : Ex NR := .mul (.reg rK) (.reg rK)
def eLT_N : Ex NR := .add (.add (.reg rV) (.reg rV)) (.const 1)
def eLT_Q : Ex NR := .add (.reg rNN) (.reg rR)
def eLT_XE : Ex NR := .add (.const 1) (.mul (.reg rV) (.reg rQ))
def eLT_OC : Ex NR := .add (.reg rXE) (.reg rNN)
def eLT_A : Ex NR := .add (.reg rOC) (.const 1)
def eLT_W : Ex NR := .add (.reg rN) (.reg rA)

def ltLayout : Stmt NR :=
  .seq (setE rM eLT_M) (.seq pow2 (.seq (setE rR eLT_R) (.seq (setE rV eLT_V)
    (.seq (setE rNN eLT_N) (.seq (setE rQ eLT_Q) (.seq (setE rX0 (.const 1))
      (.seq (setE rXE eLT_XE) (.seq (setE rOC eLT_OC) (.seq (setE rA eLT_A) (setE rW eLT_W))))))))))

def ltSetup : Stmt NR :=
  .seq .rewind (.seq (readN rANC) (.seq (readN rOQ) (.seq countT ltLayout)))

theorem ltLayout_spec {w : List OutSym} {n : Nat} (c : QuantumCircuit n) (B p : Nat)
    (hB : 100 * (n + Ac c) + 100 ≤ B) :
    Runs w ltLayout (setR (setR (setR (init0 n) rANC c.ancillas) rOQ c.output.val) rH (Tc c)) p
      (LTG c) p (cb B 7000 2) [] := by
  obtain ⟨hK, hV, hMA, hKV, hVA, hTK, hRA, hNA, hQA, hXEA, hOCA, _⟩ := lt_bounds c
  have hc0 : Clean (init0 n) := fun s hs => by
    unfold init0
    have : s.val ≠ 0 := by intro e; have : s = rN := Fin.ext e; rw [this] at hs; revert hs; decide
    simp [this]
  have hz0 : ∀ r : Rg, r ≠ rN → init0 n r = 0 := fun r hr => by
    unfold init0; have : r.val ≠ 0 := fun e => hr (Fin.ext e); simp [this]
  have hN0 : init0 n rN = n := rfl
  let ρ3 := setR (setR (setR (init0 n) rANC c.ancillas) rOQ c.output.val) rH (Tc c)
  have hc3 : Clean ρ3 := ((hc0.setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _
  have h3_N : ρ3 rN = n := by simp (disch := decide) only [ρ3, setR_other, hN0]
  have h3_ANC : ρ3 rANC = c.ancillas := by simp (disch := decide) only [ρ3, setR_other, setR_same]
  have h3_H : ρ3 rH = Tc c := by simp only [ρ3, setR_same]
  have h3_hi : ∀ r : Rg, 4 ≤ r.val → ρ3 r = 0 := fun r hr => by
    have h1 : r ≠ rH := fun e => by rw [e] at hr; revert hr; decide
    have h2 : r ≠ rOQ := fun e => by rw [e] at hr; revert hr; decide
    have h3 : r ≠ rANC := fun e => by rw [e] at hr; revert hr; decide
    have h4 : r ≠ rN := fun e => by rw [e] at hr; revert hr; decide
    simp only [ρ3, setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3, hz0 r h4]
  have s1 := setE_to (w := w) B rM (by decide) eLT_M (by decide) ρ3 p hc3
    (by simp only [eLT_M, Ex.AllLe, Ex.eval, h3_N, h3_ANC]; unfold Mc at hMA; omega)
    (h3_hi rM (by decide)) (Mc c) (by simp only [eLT_M, Ex.eval, h3_N, h3_ANC]; rfl) (by decide)
  let ρ4 := setR ρ3 rM (Mc c)
  have hc4 : Clean ρ4 := hc3.setR _ (by decide) _
  have s2 := pow2_spec (w := w) B ρ4 p hc4
    (by simp (disch := decide) only [ρ4, setR_other]; exact h3_hi rK (by decide))
    (by simp (disch := decide) only [ρ4, setR_other]; exact h3_hi rC1 (by decide))
    (Tc c) (by simp (disch := decide) only [ρ4, setR_other, h3_H]) (by unfold Kc at hKV; omega) (by omega)
  let ρ5 := setR ρ4 rK (Kc c)
  have hc5 : Clean ρ5 := hc4.setR _ (by decide) _
  have s3 := setE_to (w := w) B rR (by decide) eLT_R (by decide) ρ5 p hc5
    (by simp (disch := decide) only [eLT_R, Ex.AllLe, Ex.eval, ρ5, ρ4, setR_other, setR_same, h3_H]; unfold Rc at hRA; omega)
    (by simp (disch := decide) only [ρ5, ρ4, setR_other]; exact h3_hi rR (by decide))
    (Rc c) (by simp (disch := decide) only [eLT_R, Ex.eval, ρ5, ρ4, setR_other, setR_same, h3_H]; rfl) (by decide)
  let ρ6 := setR ρ5 rR (Rc c)
  have hc6 : Clean ρ6 := hc5.setR _ (by decide) _
  have s4 := setE_to (w := w) B rV (by decide) eLT_V (by decide) ρ6 p hc6
    (by simp (disch := decide) only [eLT_V, Ex.AllLe, Ex.eval, ρ6, ρ5, setR_other, setR_same]; exact ⟨by unfold Vc at hVA; omega, by omega, by omega⟩)
    (by simp (disch := decide) only [ρ6, ρ5, ρ4, setR_other]; exact h3_hi rV (by decide))
    (Vc c) (by simp (disch := decide) only [eLT_V, Ex.eval, ρ6, ρ5, setR_other, setR_same]; rfl) (by decide)
  let ρ7 := setR ρ6 rV (Vc c)
  have hc7 : Clean ρ7 := hc6.setR _ (by decide) _
  have s5 := setE_to (w := w) B rNN (by decide) eLT_N (by decide) ρ7 p hc7
    (by simp only [eLT_N, Ex.AllLe, Ex.eval, ρ7, setR_same]; unfold Nc at hNA; omega)
    (by simp (disch := decide) only [ρ7, ρ6, ρ5, ρ4, setR_other]; exact h3_hi rNN (by decide))
    (Nc c) (by simp only [eLT_N, Ex.eval, ρ7, setR_same]; unfold Nc; omega) (by decide)
  let ρ8 := setR ρ7 rNN (Nc c)
  have hc8 : Clean ρ8 := hc7.setR _ (by decide) _
  have s6 := setE_to (w := w) B rQ (by decide) eLT_Q (by decide) ρ8 p hc8
    (by simp (disch := decide) only [eLT_Q, Ex.AllLe, Ex.eval, ρ8, ρ7, ρ6, setR_other, setR_same]; unfold Qc at hQA; omega)
    (by simp (disch := decide) only [ρ8, ρ7, ρ6, ρ5, ρ4, setR_other]; exact h3_hi rQ (by decide))
    (Qc c) (by simp (disch := decide) only [eLT_Q, Ex.eval, ρ8, ρ7, ρ6, setR_other, setR_same]; rfl) (by decide)
  let ρ9 := setR ρ8 rQ (Qc c)
  have hc9 : Clean ρ9 := hc8.setR _ (by decide) _
  have s7 := setE_to (w := w) B rX0 (by decide) (.const 1) (by decide) ρ9 p hc9
    (by simp only [Ex.AllLe]; omega)
    (by simp (disch := decide) only [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, setR_other]; exact h3_hi rX0 (by decide))
    1 rfl (by decide)
  let ρ10 := setR ρ9 rX0 1
  have hc10 : Clean ρ10 := hc9.setR _ (by decide) _
  have s8 := setE_to (w := w) B rXE (by decide) eLT_XE (by decide) ρ10 p hc10
    (by simp (disch := decide) only [eLT_XE, Ex.AllLe, Ex.eval, ρ10, ρ9, ρ8, ρ7, setR_other, setR_same]; unfold XEc at hXEA; omega)
    (by simp (disch := decide) only [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, setR_other]; exact h3_hi rXE (by decide))
    (XEc c) (by simp (disch := decide) only [eLT_XE, Ex.eval, ρ10, ρ9, ρ8, ρ7, setR_other, setR_same]; rfl) (by decide)
  let ρ11 := setR ρ10 rXE (XEc c)
  have hc11 : Clean ρ11 := hc10.setR _ (by decide) _
  have s9 := setE_to (w := w) B rOC (by decide) eLT_OC (by decide) ρ11 p hc11
    (by simp (disch := decide) only [eLT_OC, Ex.AllLe, Ex.eval, ρ11, ρ10, ρ9, ρ8, setR_other, setR_same]; unfold OUTc at hOCA; omega)
    (by simp (disch := decide) only [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, setR_other]; exact h3_hi rOC (by decide))
    (OUTc c) (by simp (disch := decide) only [eLT_OC, Ex.eval, ρ11, ρ10, ρ9, ρ8, setR_other, setR_same]; rfl) (by decide)
  let ρ12 := setR ρ11 rOC (OUTc c)
  have hc12 : Clean ρ12 := hc11.setR _ (by decide) _
  have s10 := setE_to (w := w) B rA (by decide) eLT_A (by decide) ρ12 p hc12
    (by simp only [eLT_A, Ex.AllLe, Ex.eval, ρ12, setR_same]; omega)
    (by simp (disch := decide) only [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, setR_other]; exact h3_hi rA (by decide))
    (Ac c) (by simp only [eLT_A, Ex.eval, ρ12, setR_same]; rfl) (by decide)
  let ρ13 := setR ρ12 rA (Ac c)
  have hc13 : Clean ρ13 := hc12.setR _ (by decide) _
  have h13_N : ρ13 rN = n := by
    simp (disch := decide) only [ρ13, ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, setR_other, h3_N]
  have s11 := setE_to (w := w) B rW (by decide) eLT_W (by decide) ρ13 p hc13
    (by simp only [eLT_W, Ex.AllLe, Ex.eval, h13_N, ρ13, setR_same]; omega)
    (by simp (disch := decide) only [ρ13, ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, setR_other]; exact h3_hi rW (by decide))
    (Wc c) (by simp only [eLT_W, Ex.eval, h13_N, ρ13, setR_same]; rfl) (by decide)
  have hall := s1.seq (s2.seq (s3.seq (s4.seq (s5.seq (s6.seq (s7.seq (s8.seq (s9.seq (s10.seq s11)))))))))
  refine (hall.mono ?_).out (by simp)
  unfold cb; omega

theorem ltSetup_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (hB : 100 * (n + Ac c) + 100 + (encodeQuantumCircuit c).length ≤ B) :
    Runs (encodeQuantumCircuit c) ltSetup (init0 n) (encodeQuantumCircuit c).length
      (LTG c) (encodeQuantumCircuit c).length (cb B 10000 3) [] := by
  let w := encodeQuantumCircuit c
  obtain ⟨_, _, hMA, _⟩ := lt_bounds c
  have hG : c.gates.length + 1 ≤ B := by
    have := CliffordUniform.length_le_encodeQuantumCircuit c; omega
  have hc0 : Clean (init0 n) := fun s hs => by
    unfold init0
    have : s.val ≠ 0 := by intro e; have : s = rN := Fin.ext e; rw [this] at hs; revert hs; decide
    simp [this]
  have hz0 : ∀ r : Rg, r ≠ rN → init0 n r = 0 := fun r hr => by
    unfold init0; have : r.val ≠ 0 := fun e => hr (Fin.ext e); simp [this]
  have r0 := Runs.rewind (w := w) (init0 n) w.length
  have r1 := readN_spec (w := w) B rANC (by decide) (init0 n) hc0 (hz0 rANC (by decide)) []
    (encodeNat c.output.val ++ .sep :: encodeQuantumGates c.gates) c.ancillas
    (by simp [w, encodeQuantumCircuit, encodeHeader]) (by unfold Mc at hMA; omega)
  let p1 := (encodeNat c.ancillas ++ [OutSym.sep]).length
  rw [show ([] : List OutSym).length + (encodeNat c.ancillas).length + 1 = p1 by simp [p1]] at r1
  let ρ1 := setR (init0 n) rANC c.ancillas
  have hc1 : Clean ρ1 := hc0.setR rANC (by decide) _
  have r2 := readN_spec (w := w) B rOQ (by decide) ρ1 hc1
    (by simp (disch := decide) only [ρ1, setR_other]; exact hz0 rOQ (by decide))
    (encodeNat c.ancillas ++ [OutSym.sep]) (encodeQuantumGates c.gates) c.output.val
    (by simp [w, encodeQuantumCircuit, encodeHeader]) (by have := c.output.isLt; unfold Mc at hMA; omega)
  let ph := (encodeHeader c.ancillas c.output.val).length
  rw [show p1 + (encodeNat c.output.val).length + 1 = ph by simp [ph, p1, encodeHeader]; omega] at r2
  let ρ2 := setR ρ1 rOQ c.output.val
  have hc2 : Clean ρ2 := hc1.setR rOQ (by decide) _
  have r3 := countT_spec (w := w) (m := n + c.ancillas) B ρ2 hc2
    (by simp (disch := decide) only [ρ2, ρ1, setR_other]; exact hz0 rFL (by decide))
    (by simp (disch := decide) only [ρ2, ρ1, setR_other]; exact hz0 rG1 (by decide))
    (by simp (disch := decide) only [ρ2, ρ1, setR_other]; exact hz0 rG2 (by decide))
    (by simp (disch := decide) only [ρ2, ρ1, setR_other]; exact hz0 rG3 (by decide))
    (by simp (disch := decide) only [ρ2, ρ1, setR_other]; exact hz0 rH (by decide))
    (by unfold Mc at hMA; omega) c.gates (encodeHeader c.ancillas c.output.val)
    (by simp [w, encodeQuantumCircuit]) hG
  have r4 := ltLayout_spec (w := w) c B w.length (by omega)
  refine ((r0.seq (r1.seq (r2.seq (r3.seq r4)))).mono ?_).out (by simp)
  have hrew : w.length + 2 ≤ cb B 3 3 :=
    Nat.le_trans (by omega) (Nat.le_trans (cb_lin (B := B) 1 2 (show w.length ≤ B by unfold w; omega)) (cb_d (by omega)))
  have h200 : cb B 200 2 ≤ cb B 200 3 := cb_d (by omega)
  have h7000 : cb B 7000 2 ≤ cb B 7000 3 := cb_d (by omega)
  unfold cb at hrew h200 h7000 ⊢; omega

/-! ## 4. Header and initial one-hot `notM (1 + Vc c)` -/

def ltHeader : Stmt NR :=
  .seq (emitN rA) (.seq (.emit .sep) (.seq (emitN rOC) (.emit .sep)))

def eInitOH : Ex NR := .add (.const 1) (.reg rV)
theorem small_eInitOH : Small eInitOH := by decide

theorem ltHeader_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (hB : 100 * (n + Ac c) + 100 + (encodeQuantumCircuit c).length ≤ B) (p : Nat) :
    Runs (encodeQuantumCircuit c) ltHeader (LTG c) p (LTG c) p (cb B 1000 2)
      (encodeHeader (Ac c) (OUTc c)) := by
  let w := encodeQuantumCircuit c
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hOCA, _⟩ := lt_bounds c
  have hz : ∀ r ∈ scratch, LTG c r = 0 := LTG_clean c
  have e1 := emitN_spec (w := w) B rA (by decide) (by decide) (LTG c) p
    (hz _ (by decide)) (hz _ (by decide)) (hz _ (by decide)) (hz _ (by decide)) (by rw [LTG_A]; omega)
  have e2 := Runs.emit (w := w) .sep (LTG c) p
  have e3 := emitN_spec (w := w) B rOC (by decide) (by decide) (LTG c) p
    (hz _ (by decide)) (hz _ (by decide)) (hz _ (by decide)) (hz _ (by decide)) (by rw [LTG_OC]; omega)
  have e4 := Runs.emit (w := w) .sep (LTG c) p
  refine ((e1.seq (e2.seq (e3.seq e4))).mono ?_).out ?_
  · have h1 : cb B 104 1 ≤ cb B 104 2 := cb_d (by omega)
    have h2 : 1 ≤ cb B 1 2 := le_cb B 1 2
    unfold cb at h1 h2 ⊢; omega
  · simp [encodeHeader, LTG_A, LTG_OC]

theorem ltInitOH_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (hB : 100 * (n + Ac c) + 100 + (encodeQuantumCircuit c).length ≤ B) (p : Nat) :
    Runs (encodeQuantumCircuit c) (notM eInitOH) (LTG c) p (LTG c) p (cb B 3000 2)
      (E (Wc c) (notG (1 + Vc c))) := by
  obtain ⟨_, _, _, _, hVA, _⟩ := lt_bounds c
  have h := notM_spec (w := encodeQuantumCircuit c) B eInitOH small_eInitOH (LTG c) p (LTG_clean c)
    (by simp only [eInitOH, Ex.AllLe, Ex.eval, LTG_V]; omega)
    (by simp only [eInitOH, Ex.eval, LTG_V, LTG_W]; unfold Wc; omega)
  rw [LTG_W] at h
  exact h.out (by simp [eInitOH, Ex.eval, LTG_V])

/-! ## 5. Expressions for per-branch gadgets (all `Small`) -/

def eBrX : Ex NR := .add (.const 1) (.mul (.reg rI2) (.reg rQ))
def eBrY : Ex NR := .add (.reg rX) (.reg rNN)
def eBrS : Ex NR := .add (.add (.add (.reg rY) (.const 3)) (.mul (.const 3) (.reg rM))) (.reg rH)

def eY : Ex NR := .reg rY
def eS0 : Ex NR := .reg rS
def eS1 : Ex NR := .add (.reg rS) (.const 1)
def eS2 : Ex NR := .add (.reg rS) (.const 2)
def eS3 : Ex NR := .add (.reg rS) (.const 3)
def eS4 : Ex NR := .add (.reg rS) (.const 4)
def eS5 : Ex NR := .add (.reg rS) (.const 5)
def eS6 : Ex NR := .add (.reg rS) (.const 6)
def eS7 : Ex NR := .add (.reg rS) (.const 7)
def eS8 : Ex NR := .add (.reg rS) (.const 8)
def eS9 : Ex NR := .add (.reg rS) (.const 9)
def eS10 : Ex NR := .add (.reg rS) (.const 10)

def eXa : Ex NR := .add (.add (.reg rY) (.const 1)) (.reg rG1)
def eXb : Ex NR := .add (.add (.reg rY) (.const 1)) (.reg rG2)
def eXt : Ex NR := .add (.add (.reg rY) (.const 1)) (.reg rG3)
def eZa : Ex NR := .add (.add (.add (.reg rY) (.const 1)) (.reg rM)) (.reg rG1)
def eZb : Ex NR := .add (.add (.add (.reg rY) (.const 1)) (.reg rM)) (.reg rG2)
def eZt : Ex NR := .add (.add (.add (.reg rY) (.const 1)) (.reg rM)) (.reg rG3)
def eActJ : Ex NR := .add (.add (.add (.reg rY) (.const 2)) (.mul (.const 3) (.reg rM))) (.reg rJ)
def eActJ1 : Ex NR := .add eActJ (.const 1)

def eInitZ : Ex NR := .add (.add (.add (.reg rY) (.const 1)) (.reg rM)) (.reg rOQ)
def eInitAct : Ex NR := .add (.add (.reg rY) (.const 2)) (.mul (.const 3) (.reg rM))
def eActT : Ex NR := .add (.add (.add (.reg rY) (.const 2)) (.mul (.const 3) (.reg rM))) (.reg rH)
def eNox0 : Ex NR := .add (.add (.reg rY) (.const 1)) (.mul (.const 2) (.reg rM))
def eNoxM : Ex NR := .add (.add (.reg rY) (.const 1)) (.mul (.const 3) (.reg rM))
def eXi : Ex NR := .add (.add (.reg rY) (.const 1)) (.reg rI3)
def eNoxI : Ex NR := .add eNox0 (.reg rI3)
def eNoxI1 : Ex NR := .add eNoxI (.const 1)
def eDotZ : Ex NR := .add (.add (.add (.add (.reg rY) (.const 1)) (.reg rM)) (.reg rANC)) (.reg rI3)
def eDotX : Ex NR := .add (.reg rA) (.reg rI3)

def eCellXQ : Ex NR := .add (.add (.reg rX) (.reg rQ)) (.reg rI3)
def eCellXm1 : Ex NR := .sub (.add (.reg rX) (.reg rI3)) (.const 1)
def eCellXp1 : Ex NR := .add (.add (.reg rX) (.reg rI3)) (.const 1)
def eCellX : Ex NR := .add (.reg rX) (.reg rI3)
def eCellNi1 : Ex NR := .sub (.reg rNN) (.add (.reg rI3) (.const 1))

def eDiffCur : Ex NR := .add (.sub (.reg rCur) (.reg rNG)) (.sub (.reg rNG) (.reg rCur))
def eDiffAB : Ex NR := .add (.sub (.reg rG1) (.reg rG2)) (.sub (.reg rG2) (.reg rG1))

def eXEI : Ex NR := .add (.reg rXE) (.reg rI1)
def eOC : Ex NR := .reg rOC
def eGoodT : Ex NR := .sub (.add (.mul (.const 3) (.reg rI1)) (.reg rK)) (.mul (.const 3) (.reg rV))

theorem sm_eY : Small eY := by decide
theorem sm_eS0 : Small eS0 := by decide
theorem sm_eS1 : Small eS1 := by decide
theorem sm_eS2 : Small eS2 := by decide
theorem sm_eS3 : Small eS3 := by decide
theorem sm_eS4 : Small eS4 := by decide
theorem sm_eS5 : Small eS5 := by decide
theorem sm_eS6 : Small eS6 := by decide
theorem sm_eS7 : Small eS7 := by decide
theorem sm_eS8 : Small eS8 := by decide
theorem sm_eS9 : Small eS9 := by decide
theorem sm_eS10 : Small eS10 := by decide
theorem sm_eXa : Small eXa := by decide
theorem sm_eXb : Small eXb := by decide
theorem sm_eXt : Small eXt := by decide
theorem sm_eZa : Small eZa := by decide
theorem sm_eZb : Small eZb := by decide
theorem sm_eZt : Small eZt := by decide
theorem sm_eActJ : Small eActJ := by decide
theorem sm_eActJ1 : Small eActJ1 := by decide
theorem sm_eInitZ : Small eInitZ := by decide
theorem sm_eInitAct : Small eInitAct := by decide
theorem sm_eActT : Small eActT := by decide
theorem sm_eNox0 : Small eNox0 := by decide
theorem sm_eNoxM : Small eNoxM := by decide
theorem sm_eXi : Small eXi := by decide
theorem sm_eNoxI : Small eNoxI := by decide
theorem sm_eNoxI1 : Small eNoxI1 := by decide
theorem sm_eDotZ : Small eDotZ := by decide
theorem sm_eDotX : Small eDotX := by decide
theorem sm_eCellXQ : Small eCellXQ := by decide
theorem sm_eCellXm1 : Small eCellXm1 := by decide
theorem sm_eCellXp1 : Small eCellXp1 := by decide
theorem sm_eCellX : Small eCellX := by decide
theorem sm_eXEI : Small eXEI := by decide
theorem sm_eOC : Small eOC := by decide

/-! ## 6. Reverse-pass backward conjugation macros (`stepBNG`) -/

def prepUVWM : Stmt NR :=
  .seq (notM eS0) (.seq (copyM eXa eS0) (.seq (notM eS1) (.seq (copyM eXb eS1) (andM eS0 eS1 eS2))))

def unprepUVWM : Stmt NR :=
  .seq (andM eS0 eS1 eS2) (.seq (copyM eXb eS1) (.seq (notM eS1) (.seq (copyM eXa eS0) (notM eS0))))

def prepZQM : Stmt NR :=
  .seq (notM eS3) (.seq (copyM eZt eS3) (andM eS2 eS3 eS4))

def unprepZQM : Stmt NR :=
  .seq (andM eS2 eS3 eS4) (.seq (copyM eZt eS3) (notM eS3))

def ltStepX : Stmt NR := copyM eZt eY
def ltStepC : Stmt NR := .seq (copyM eXa eXt) (copyM eZt eZa)
def ltStepH : Stmt NR :=
  .seq (andM eXt eZt eY) (.seq (copyM eXt eZt) (.seq (copyM eZt eXt) (copyM eXt eZt)))

def ltTofEq : Stmt NR :=
  ifE (.reg rS1)
    (.seq (copyM eActJ eActJ1) (.seq (copyM eXa eXt) (copyM eZt eZa)))
    .skip

def ltTofSlot0 : Stmt NR := copyM eActJ eActJ1

def ltTofSlot1 : Stmt NR :=
  .seq (copyM eActJ eActJ1)
    (.seq prepUVWM
      (.seq (andM eXa eXb eY)
        (.seq (copyM eXb eZa)
          (.seq (andM eS2 eZt eZa)
            (.seq (copyM eXa eZb) unprepUVWM)))))

def ltTofSlot2 : Stmt NR :=
  .seq prepUVWM
    (.seq prepZQM
      (.seq (copyM eActJ eActJ1)
        (.seq (andM eActJ eS4 eActJ1)
          (.seq (notM eXt)
            (.seq (copyM eS2 eXt)
              (.seq (andM eXa eZt eZa)
                (.seq (andM eS0 eZt eZb)
                  (.seq unprepZQM unprepUVWM))))))))

def ltTofSlot3 : Stmt NR :=
  .seq prepUVWM
    (.seq prepZQM
      (.seq (copyM eActJ eActJ1)
        (.seq (andM eActJ eS4 eActJ1)
          (.seq (notM eY)
            (.seq (andM eXa eXb eY)
              (.seq (copyM eS4 eY)
                (.seq (notM eXt)
                  (.seq (copyM eS2 eXt)
                    (.seq (copyM eXb eZa)
                      (.seq (copyM eZt eZa)
                        (.seq (andM eXb eZt eS5)
                          (.seq (andM eS0 eS5 eZa)
                            (.seq (andM eXb eZt eS5)
                              (.seq (copyM eXa eZb)
                                (.seq (andM eS0 eZt eZb)
                                  (.seq unprepZQM unprepUVWM))))))))))))))))

def ltStepT : Stmt NR :=
  .seq (halve rKK rTmp rS0)
    (.seq (halve rTmp rKK rS1)
      (.seq (ifE eDiffAB ltTofEq
              (ifE (.reg rS1) (ifE (.reg rS0) ltTofSlot0 ltTofSlot1)
                              (ifE (.reg rS0) ltTofSlot2 ltTofSlot3)))
        (.seq (clear rS0) (.seq (clear rS1) (.inc rJ)))))

def ltIfEq (body : Stmt NR) : Stmt NR :=
  .seq (ifE eDiffCur body .skip) (.inc rCur)

def ltCountGates : Stmt NR := scan (.inc rNG) (.inc rNG) (.inc rNG) (.inc rNG)

def ltBackBody : Stmt NR :=
  .seq (.dec rNG) (.seq .rewind (.seq CliffordUniform.skipHdr
    (.seq (scan (ltIfEq ltStepX) (ltIfEq ltStepC) (ltIfEq ltStepT) (ltIfEq ltStepH))
      (clear rCur))))

def ltBack : Stmt NR :=
  .seq .rewind (.seq CliffordUniform.skipHdr (.seq ltCountGates (.whileNZ rNG ltBackBody)))

/-! ## 7. Per-branch body, branch loop, out stage, and full emitter -/

def ltDot : Stmt NR := loopE rI3 rC3 (.reg rN) (andM eDotZ eDotX eY)

def ltNox : Stmt NR :=
  .seq (notM eNox0)
    (loopE rI3 rC3 (.reg rM) (.seq (notM eXi) (.seq (andM eNoxI eXi eNoxI1) (notM eXi))))

def ltCtrl : Stmt NR :=
  .seq (andM eActT eNoxM eS6)
    (.seq (copyM eY eS7)
      (.seq (notM eS7)
        (.seq (andM eS6 eS7 eS8)
          (.seq (copyM eS6 eS9)
            (.seq (copyM eS8 eS9)
              (.seq (copyM eS6 eS10) (notM eS10)))))))

def ltSegC : Stmt NR :=
  .seq (ifE (.reg rI3) .skip (andM eS8 eCellXm1 eCellXQ))
    (.seq (ifE eCellNi1 .skip (andM eS9 eCellXp1 eCellXQ))
      (andM eS10 eCellX eCellXQ))

def ltCells : Stmt NR := loopE rI3 rC3 (.reg rNN) ltSegC

def ltBranchBody : Stmt NR :=
  .seq (setE rX eBrX)
    (.seq (setE rY eBrY)
      (.seq (setE rS eBrS)
        (.seq (setE rKK (.reg rI2))
          (.seq (notM eInitZ)
            (.seq (notM eInitAct)
              (.seq ltBack
                (.seq (clear rJ)
                  (.seq ltDot
                    (.seq ltNox
                      (.seq ltCtrl
                        (.seq ltCells
                          (.seq (clear rS) (.seq (clear rY) (clear rX))))))))))))))

def ltBranchStage : Stmt NR := loopE rI2 rC2 (.reg rV) ltBranchBody

def ltOutStage : Stmt NR :=
  loopE rI1 rC1 (.reg rNN) (ifE eGoodT (copyM eXEI eOC) .skip)

/-- **The full P-uniform emitter for `compileLogToffoli`.** -/
def ltEmitter : Stmt NR :=
  .seq ltSetup (.seq ltHeader (.seq (notM eInitOH) (.seq ltBranchStage ltOutStage)))

/-! ## 8. Specifications for `stepBNG` macros -/

private theorem prepUVWM_spec {w : List OutSym} (B Y S a b W : Nat) (ρ : Regs NR) (p : Nat)
    (hc : Clean ρ) (hY : ρ rY = Y) (hS : ρ rS = S) (ha : ρ rG1 = a) (hb : ρ rG2 = b) (hW : ρ rW = W)
    (hB : 4 * W + 10 ≤ B) (hY1a : Y + 1 + a < S) (hY1b : Y + 1 + b < S) (hSW : S + 11 ≤ W) :
    Runs w prepUVWM ρ p ρ p (cb B 24000 2) (E W (prepUVW Y S a b)) := by
  have hS0 : eS0.AllLe ρ B := by simp [eS0, Ex.AllLe, hS]; omega
  have hS1 : eS1.AllLe ρ B := by simp [eS1, Ex.AllLe, Ex.eval, hS]; omega
  have hS2 : eS2.AllLe ρ B := by simp [eS2, Ex.AllLe, Ex.eval, hS]; omega
  have hXa : eXa.AllLe ρ B := by simp [eXa, Ex.AllLe, Ex.eval, hY, ha]; omega
  have hXb : eXb.AllLe ρ B := by simp [eXb, Ex.AllLe, Ex.eval, hY, hb]; omega
  have m1 := notM_spec (w := w) B eS0 sm_eS0 ρ p hc hS0 (by simp [eS0, Ex.eval, hS, hW]; omega)
  have m2 := copyM_spec (w := w) B eXa eS0 sm_eXa sm_eS0 ρ p hc hXa hS0 (by simp [eXa, eS0, Ex.eval, hY, ha, hS, hW]; omega)
  have m3 := notM_spec (w := w) B eS1 sm_eS1 ρ p hc hS1 (by simp [eS1, Ex.eval, hS, hW]; omega)
  have m4 := copyM_spec (w := w) B eXb eS1 sm_eXb sm_eS1 ρ p hc hXb hS1 (by simp [eXb, eS1, Ex.eval, hY, hb, hS, hW]; omega)
  have m5 := andM_spec (w := w) B eS0 eS1 eS2 sm_eS0 sm_eS1 sm_eS2 ρ p hc hS0 hS1 hS2 (by simp [eS0, eS1, eS2, Ex.eval, hS, hW]; omega)
  rw [hW] at m1 m2 m3 m4 m5
  refine ((m1.seq (m2.seq (m3.seq (m4.seq m5)))).mono (by unfold cb; omega)).out ?_
  simp only [← E_append, prepUVW, eS0, eS1, eS2, eXa, eXb, Ex.eval, hY, hS, ha, hb, List.append_assoc]

private theorem unprepUVWM_spec {w : List OutSym} (B Y S a b W : Nat) (ρ : Regs NR) (p : Nat)
    (hc : Clean ρ) (hY : ρ rY = Y) (hS : ρ rS = S) (ha : ρ rG1 = a) (hb : ρ rG2 = b) (hW : ρ rW = W)
    (hB : 4 * W + 10 ≤ B) (hY1a : Y + 1 + a < S) (hY1b : Y + 1 + b < S) (hSW : S + 11 ≤ W) :
    Runs w unprepUVWM ρ p ρ p (cb B 24000 2) (E W (unprepUVW Y S a b)) := by
  have hS0 : eS0.AllLe ρ B := by simp [eS0, Ex.AllLe, hS]; omega
  have hS1 : eS1.AllLe ρ B := by simp [eS1, Ex.AllLe, Ex.eval, hS]; omega
  have hS2 : eS2.AllLe ρ B := by simp [eS2, Ex.AllLe, Ex.eval, hS]; omega
  have hXa : eXa.AllLe ρ B := by simp [eXa, Ex.AllLe, Ex.eval, hY, ha]; omega
  have hXb : eXb.AllLe ρ B := by simp [eXb, Ex.AllLe, Ex.eval, hY, hb]; omega
  have m1 := andM_spec (w := w) B eS0 eS1 eS2 sm_eS0 sm_eS1 sm_eS2 ρ p hc hS0 hS1 hS2 (by simp [eS0, eS1, eS2, Ex.eval, hS, hW]; omega)
  have m2 := copyM_spec (w := w) B eXb eS1 sm_eXb sm_eS1 ρ p hc hXb hS1 (by simp [eXb, eS1, Ex.eval, hY, hb, hS, hW]; omega)
  have m3 := notM_spec (w := w) B eS1 sm_eS1 ρ p hc hS1 (by simp [eS1, Ex.eval, hS, hW]; omega)
  have m4 := copyM_spec (w := w) B eXa eS0 sm_eXa sm_eS0 ρ p hc hXa hS0 (by simp [eXa, eS0, Ex.eval, hY, ha, hS, hW]; omega)
  have m5 := notM_spec (w := w) B eS0 sm_eS0 ρ p hc hS0 (by simp [eS0, Ex.eval, hS, hW]; omega)
  rw [hW] at m1 m2 m3 m4 m5
  refine ((m1.seq (m2.seq (m3.seq (m4.seq m5)))).mono (by unfold cb; omega)).out ?_
  simp only [← E_append, unprepUVW, eS0, eS1, eS2, eXa, eXb, Ex.eval, hY, hS, ha, hb, List.append_assoc]

private theorem prepZQM_spec {w : List OutSym} (B M Y S t W : Nat) (ρ : Regs NR) (p : Nat)
    (hc : Clean ρ) (hM : ρ rM = M) (hY : ρ rY = Y) (hS : ρ rS = S) (ht : ρ rG3 = t) (hW : ρ rW = W)
    (hB : 4 * W + 10 ≤ B) (hZt : Y + 1 + M + t < S) (hSW : S + 11 ≤ W) :
    Runs w prepZQM ρ p ρ p (cb B 15000 2) (E W (prepZQ M Y S t)) := by
  have hS2 : eS2.AllLe ρ B := by simp [eS2, Ex.AllLe, Ex.eval, hS]; omega
  have hS3 : eS3.AllLe ρ B := by simp [eS3, Ex.AllLe, Ex.eval, hS]; omega
  have hS4 : eS4.AllLe ρ B := by simp [eS4, Ex.AllLe, Ex.eval, hS]; omega
  have hZt' : eZt.AllLe ρ B := by simp [eZt, Ex.AllLe, Ex.eval, hY, hM, ht]; omega
  have m1 := notM_spec (w := w) B eS3 sm_eS3 ρ p hc hS3 (by simp [eS3, Ex.eval, hS, hW]; omega)
  have m2 := copyM_spec (w := w) B eZt eS3 sm_eZt sm_eS3 ρ p hc hZt' hS3 (by simp [eZt, eS3, Ex.eval, hY, hM, ht, hS, hW]; omega)
  have m3 := andM_spec (w := w) B eS2 eS3 eS4 sm_eS2 sm_eS3 sm_eS4 ρ p hc hS2 hS3 hS4 (by simp [eS2, eS3, eS4, Ex.eval, hS, hW]; omega)
  rw [hW] at m1 m2 m3
  refine ((m1.seq (m2.seq m3)).mono (by unfold cb; omega)).out ?_
  simp only [← E_append, prepZQ, eS2, eS3, eS4, eZt, Ex.eval, hM, hY, hS, ht, List.append_assoc]

private theorem unprepZQM_spec {w : List OutSym} (B M Y S t W : Nat) (ρ : Regs NR) (p : Nat)
    (hc : Clean ρ) (hM : ρ rM = M) (hY : ρ rY = Y) (hS : ρ rS = S) (ht : ρ rG3 = t) (hW : ρ rW = W)
    (hB : 4 * W + 10 ≤ B) (hZt : Y + 1 + M + t < S) (hSW : S + 11 ≤ W) :
    Runs w unprepZQM ρ p ρ p (cb B 15000 2) (E W (unprepZQ M Y S t)) := by
  have hS2 : eS2.AllLe ρ B := by simp [eS2, Ex.AllLe, Ex.eval, hS]; omega
  have hS3 : eS3.AllLe ρ B := by simp [eS3, Ex.AllLe, Ex.eval, hS]; omega
  have hS4 : eS4.AllLe ρ B := by simp [eS4, Ex.AllLe, Ex.eval, hS]; omega
  have hZt' : eZt.AllLe ρ B := by simp [eZt, Ex.AllLe, Ex.eval, hY, hM, ht]; omega
  have m1 := andM_spec (w := w) B eS2 eS3 eS4 sm_eS2 sm_eS3 sm_eS4 ρ p hc hS2 hS3 hS4 (by simp [eS2, eS3, eS4, Ex.eval, hS, hW]; omega)
  have m2 := copyM_spec (w := w) B eZt eS3 sm_eZt sm_eS3 ρ p hc hZt' hS3 (by simp [eZt, eS3, Ex.eval, hY, hM, ht, hS, hW]; omega)
  have m3 := notM_spec (w := w) B eS3 sm_eS3 ρ p hc hS3 (by simp [eS3, Ex.eval, hS, hW]; omega)
  rw [hW] at m1 m2 m3
  refine ((m1.seq (m2.seq m3)).mono (by unfold cb; omega)).out ?_
  simp only [← E_append, unprepZQ, eS2, eS3, eS4, eZt, Ex.eval, hM, hY, hS, ht, List.append_assoc]

private theorem ltTofSlot1_spec {w : List OutSym} (B M Y S j a b t W : Nat) (ρ : Regs NR) (p : Nat)
    (hc : Clean ρ) (hM : ρ rM = M) (hY : ρ rY = Y) (hS : ρ rS = S) (hJ : ρ rJ = j)
    (ha : ρ rG1 = a) (hb : ρ rG2 = b) (ht : ρ rG3 = t) (hW : ρ rW = W)
    (hB : 4 * W + 10 ≤ B) (haM : a < M) (hbM : b < M) (htM : t < M)
    (hAct : Y + 2 + 3 * M + j + 1 < S) (hSW : S + 11 ≤ W) :
    Runs w ltTofSlot1 ρ p ρ p (cb B 80000 2)
      (E W (copyG (Y + 2 + 3 * M + j) (Y + 2 + 3 * M + j + 1) ++
            prepUVW Y S a b ++
            andG (Y + 1 + a) (Y + 1 + b) Y ++
            copyG (Y + 1 + b) (Y + 1 + M + a) ++
            andG (S + 2) (Y + 1 + M + t) (Y + 1 + M + a) ++
            copyG (Y + 1 + a) (Y + 1 + M + b) ++
            unprepUVW Y S a b)) := by
  have hYa : eXa.AllLe ρ B := by simp [eXa, Ex.AllLe, Ex.eval, hY, ha]; omega
  have hYb : eXb.AllLe ρ B := by simp [eXb, Ex.AllLe, Ex.eval, hY, hb]; omega
  have hZa' : eZa.AllLe ρ B := by simp [eZa, Ex.AllLe, Ex.eval, hY, hM, ha]; omega
  have hZb' : eZb.AllLe ρ B := by simp [eZb, Ex.AllLe, Ex.eval, hY, hM, hb]; omega
  have hZt' : eZt.AllLe ρ B := by simp [eZt, Ex.AllLe, Ex.eval, hY, hM, ht]; omega
  have hAJ : eActJ.AllLe ρ B := by simp [eActJ, Ex.AllLe, Ex.eval, hY, hM, hJ]; omega
  have hAJ1 : eActJ1.AllLe ρ B := by simp [eActJ1, eActJ, Ex.AllLe, Ex.eval, hY, hM, hJ]; omega
  have hY' : eY.AllLe ρ B := by simp [eY, Ex.AllLe, hY]; omega
  have hS2' : eS2.AllLe ρ B := by simp [eS2, Ex.AllLe, Ex.eval, hS]; omega
  have m1 := copyM_spec (w := w) B eActJ eActJ1 sm_eActJ sm_eActJ1 ρ p hc hAJ hAJ1 (by simp [eActJ, eActJ1, Ex.eval, hY, hM, hJ, hW]; omega)
  have m2 := prepUVWM_spec (w := w) B Y S a b W ρ p hc hY hS ha hb hW hB (by omega) (by omega) hSW
  have m3 := andM_spec (w := w) B eXa eXb eY sm_eXa sm_eXb sm_eY ρ p hc hYa hYb hY' (by simp [eXa, eXb, eY, Ex.eval, hY, ha, hb, hW]; omega)
  have m4 := copyM_spec (w := w) B eXb eZa sm_eXb sm_eZa ρ p hc hYb hZa' (by simp [eXb, eZa, Ex.eval, hY, hM, ha, hb, hW]; omega)
  have m5 := andM_spec (w := w) B eS2 eZt eZa sm_eS2 sm_eZt sm_eZa ρ p hc hS2' hZt' hZa' (by simp [eS2, eZt, eZa, Ex.eval, hS, hY, hM, ha, ht, hW]; omega)
  have m6 := copyM_spec (w := w) B eXa eZb sm_eXa sm_eZb ρ p hc hYa hZb' (by simp [eXa, eZb, Ex.eval, hY, hM, ha, hb, hW]; omega)
  have m7 := unprepUVWM_spec (w := w) B Y S a b W ρ p hc hY hS ha hb hW hB (by omega) (by omega) hSW
  rw [hW] at m1 m3 m4 m5 m6
  refine ((m1.seq (m2.seq (m3.seq (m4.seq (m5.seq (m6.seq m7)))))).mono (by unfold cb; omega)).out ?_
  simp only [← E_append, eActJ, eActJ1, eXa, eXb, eZa, eZb, eZt, eY, eS2, Ex.eval, hY, hM, hS, hJ, ha, hb, ht, List.append_assoc]

private theorem ltTofSlot2_spec {w : List OutSym} (B M Y S j a b t W : Nat) (ρ : Regs NR) (p : Nat)
    (hc : Clean ρ) (hM : ρ rM = M) (hY : ρ rY = Y) (hS : ρ rS = S) (hJ : ρ rJ = j)
    (ha : ρ rG1 = a) (hb : ρ rG2 = b) (ht : ρ rG3 = t) (hW : ρ rW = W)
    (hB : 4 * W + 10 ≤ B) (haM : a < M) (hbM : b < M) (htM : t < M)
    (hAct : Y + 2 + 3 * M + j + 1 < S) (hSW : S + 11 ≤ W) :
    Runs w ltTofSlot2 ρ p ρ p (cb B 130000 2)
      (E W (prepUVW Y S a b ++
            prepZQ M Y S t ++
            copyG (Y + 2 + 3 * M + j) (Y + 2 + 3 * M + j + 1) ++
            andG (Y + 2 + 3 * M + j) (S + 4) (Y + 2 + 3 * M + j + 1) ++
            notG (Y + 1 + t) ++ copyG (S + 2) (Y + 1 + t) ++
            andG (Y + 1 + a) (Y + 1 + M + t) (Y + 1 + M + a) ++
            andG S (Y + 1 + M + t) (Y + 1 + M + b) ++
            unprepZQ M Y S t ++
            unprepUVW Y S a b)) := by
  have hYa : eXa.AllLe ρ B := by simp [eXa, Ex.AllLe, Ex.eval, hY, ha]; omega
  have hYt : eXt.AllLe ρ B := by simp [eXt, Ex.AllLe, Ex.eval, hY, ht]; omega
  have hZa' : eZa.AllLe ρ B := by simp [eZa, Ex.AllLe, Ex.eval, hY, hM, ha]; omega
  have hZb' : eZb.AllLe ρ B := by simp [eZb, Ex.AllLe, Ex.eval, hY, hM, hb]; omega
  have hZt' : eZt.AllLe ρ B := by simp [eZt, Ex.AllLe, Ex.eval, hY, hM, ht]; omega
  have hAJ : eActJ.AllLe ρ B := by simp [eActJ, Ex.AllLe, Ex.eval, hY, hM, hJ]; omega
  have hAJ1 : eActJ1.AllLe ρ B := by simp [eActJ1, eActJ, Ex.AllLe, Ex.eval, hY, hM, hJ]; omega
  have hS0' : eS0.AllLe ρ B := by simp [eS0, Ex.AllLe, hS]; omega
  have hS2' : eS2.AllLe ρ B := by simp [eS2, Ex.AllLe, Ex.eval, hS]; omega
  have hS4' : eS4.AllLe ρ B := by simp [eS4, Ex.AllLe, Ex.eval, hS]; omega
  have m1 := prepUVWM_spec (w := w) B Y S a b W ρ p hc hY hS ha hb hW hB (by omega) (by omega) hSW
  have m2 := prepZQM_spec (w := w) B M Y S t W ρ p hc hM hY hS ht hW hB (by omega) hSW
  have m3 := copyM_spec (w := w) B eActJ eActJ1 sm_eActJ sm_eActJ1 ρ p hc hAJ hAJ1 (by simp [eActJ, eActJ1, Ex.eval, hY, hM, hJ, hW]; omega)
  have m4 := andM_spec (w := w) B eActJ eS4 eActJ1 sm_eActJ sm_eS4 sm_eActJ1 ρ p hc hAJ hS4' hAJ1 (by simp [eActJ, eS4, eActJ1, Ex.eval, hY, hM, hJ, hS, hW]; omega)
  have m5 := notM_spec (w := w) B eXt sm_eXt ρ p hc hYt (by simp [eXt, Ex.eval, hY, ht, hW]; omega)
  have m6 := copyM_spec (w := w) B eS2 eXt sm_eS2 sm_eXt ρ p hc hS2' hYt (by simp [eS2, eXt, Ex.eval, hS, hY, ht, hW]; omega)
  have m7 := andM_spec (w := w) B eXa eZt eZa sm_eXa sm_eZt sm_eZa ρ p hc hYa hZt' hZa' (by simp [eXa, eZt, eZa, Ex.eval, hY, hM, ha, ht, hW]; omega)
  have m8 := andM_spec (w := w) B eS0 eZt eZb sm_eS0 sm_eZt sm_eZb ρ p hc hS0' hZt' hZb' (by simp [eS0, eZt, eZb, Ex.eval, hS, hY, hM, hb, ht, hW]; omega)
  have m9 := unprepZQM_spec (w := w) B M Y S t W ρ p hc hM hY hS ht hW hB (by omega) hSW
  have m10 := unprepUVWM_spec (w := w) B Y S a b W ρ p hc hY hS ha hb hW hB (by omega) (by omega) hSW
  rw [hW] at m3 m4 m5 m6 m7 m8
  refine ((m1.seq (m2.seq (m3.seq (m4.seq (m5.seq (m6.seq (m7.seq (m8.seq (m9.seq m10))))))))).mono (by unfold cb; omega)).out ?_
  simp only [← E_append, eActJ, eActJ1, eXa, eXt, eZa, eZb, eZt, eS0, eS2, eS4, Ex.eval, hY, hM, hS, hJ, ha, hb, ht, List.append_assoc]

private theorem ltTofSlot3_spec {w : List OutSym} (B M Y S j a b t W : Nat) (ρ : Regs NR) (p : Nat)
    (hc : Clean ρ) (hM : ρ rM = M) (hY : ρ rY = Y) (hS : ρ rS = S) (hJ : ρ rJ = j)
    (ha : ρ rG1 = a) (hb : ρ rG2 = b) (ht : ρ rG3 = t) (hW : ρ rW = W)
    (hB : 4 * W + 10 ≤ B) (haM : a < M) (hbM : b < M) (htM : t < M)
    (hAct : Y + 2 + 3 * M + j + 1 < S) (hSW : S + 11 ≤ W) :
    Runs w ltTofSlot3 ρ p ρ p (cb B 180000 2)
      (E W (prepUVW Y S a b ++
            prepZQ M Y S t ++
            copyG (Y + 2 + 3 * M + j) (Y + 2 + 3 * M + j + 1) ++
            andG (Y + 2 + 3 * M + j) (S + 4) (Y + 2 + 3 * M + j + 1) ++
            notG Y ++ andG (Y + 1 + a) (Y + 1 + b) Y ++ copyG (S + 4) Y ++
            notG (Y + 1 + t) ++ copyG (S + 2) (Y + 1 + t) ++
            copyG (Y + 1 + b) (Y + 1 + M + a) ++
            copyG (Y + 1 + M + t) (Y + 1 + M + a) ++
            andG (Y + 1 + b) (Y + 1 + M + t) (S + 5) ++
            andG S (S + 5) (Y + 1 + M + a) ++
            andG (Y + 1 + b) (Y + 1 + M + t) (S + 5) ++
            copyG (Y + 1 + a) (Y + 1 + M + b) ++
            andG S (Y + 1 + M + t) (Y + 1 + M + b) ++
            unprepZQ M Y S t ++
            unprepUVW Y S a b)) := by
  have hY' : eY.AllLe ρ B := by simp [eY, Ex.AllLe, hY]; omega
  have hYa : eXa.AllLe ρ B := by simp [eXa, Ex.AllLe, Ex.eval, hY, ha]; omega
  have hYb : eXb.AllLe ρ B := by simp [eXb, Ex.AllLe, Ex.eval, hY, hb]; omega
  have hYt : eXt.AllLe ρ B := by simp [eXt, Ex.AllLe, Ex.eval, hY, ht]; omega
  have hZa' : eZa.AllLe ρ B := by simp [eZa, Ex.AllLe, Ex.eval, hY, hM, ha]; omega
  have hZb' : eZb.AllLe ρ B := by simp [eZb, Ex.AllLe, Ex.eval, hY, hM, hb]; omega
  have hZt' : eZt.AllLe ρ B := by simp [eZt, Ex.AllLe, Ex.eval, hY, hM, ht]; omega
  have hAJ : eActJ.AllLe ρ B := by simp [eActJ, Ex.AllLe, Ex.eval, hY, hM, hJ]; omega
  have hAJ1 : eActJ1.AllLe ρ B := by simp [eActJ1, eActJ, Ex.AllLe, Ex.eval, hY, hM, hJ]; omega
  have hS0' : eS0.AllLe ρ B := by simp [eS0, Ex.AllLe, hS]; omega
  have hS2' : eS2.AllLe ρ B := by simp [eS2, Ex.AllLe, Ex.eval, hS]; omega
  have hS4' : eS4.AllLe ρ B := by simp [eS4, Ex.AllLe, Ex.eval, hS]; omega
  have hS5' : eS5.AllLe ρ B := by simp [eS5, Ex.AllLe, Ex.eval, hS]; omega
  have m1 := prepUVWM_spec (w := w) B Y S a b W ρ p hc hY hS ha hb hW hB (by omega) (by omega) hSW
  have m2 := prepZQM_spec (w := w) B M Y S t W ρ p hc hM hY hS ht hW hB (by omega) hSW
  have m3 := copyM_spec (w := w) B eActJ eActJ1 sm_eActJ sm_eActJ1 ρ p hc hAJ hAJ1 (by simp [eActJ, eActJ1, Ex.eval, hY, hM, hJ, hW]; omega)
  have m4 := andM_spec (w := w) B eActJ eS4 eActJ1 sm_eActJ sm_eS4 sm_eActJ1 ρ p hc hAJ hS4' hAJ1 (by simp [eActJ, eS4, eActJ1, Ex.eval, hY, hM, hJ, hS, hW]; omega)
  have m5 := notM_spec (w := w) B eY sm_eY ρ p hc hY' (by simp [eY, Ex.eval, hY, hW]; omega)
  have m6 := andM_spec (w := w) B eXa eXb eY sm_eXa sm_eXb sm_eY ρ p hc hYa hYb hY' (by simp [eXa, eXb, eY, Ex.eval, hY, ha, hb, hW]; omega)
  have m7 := copyM_spec (w := w) B eS4 eY sm_eS4 sm_eY ρ p hc hS4' hY' (by simp [eS4, eY, Ex.eval, hS, hY, hW]; omega)
  have m8 := notM_spec (w := w) B eXt sm_eXt ρ p hc hYt (by simp [eXt, Ex.eval, hY, ht, hW]; omega)
  have m9 := copyM_spec (w := w) B eS2 eXt sm_eS2 sm_eXt ρ p hc hS2' hYt (by simp [eS2, eXt, Ex.eval, hS, hY, ht, hW]; omega)
  have m10 := copyM_spec (w := w) B eXb eZa sm_eXb sm_eZa ρ p hc hYb hZa' (by simp [eXb, eZa, Ex.eval, hY, hM, ha, hb, hW]; omega)
  have m11 := copyM_spec (w := w) B eZt eZa sm_eZt sm_eZa ρ p hc hZt' hZa' (by simp [eZt, eZa, Ex.eval, hY, hM, ha, ht, hW]; omega)
  have m12 := andM_spec (w := w) B eXb eZt eS5 sm_eXb sm_eZt sm_eS5 ρ p hc hYb hZt' hS5' (by simp [eXb, eZt, eS5, Ex.eval, hY, hM, hb, ht, hS, hW]; omega)
  have m13 := andM_spec (w := w) B eS0 eS5 eZa sm_eS0 sm_eS5 sm_eZa ρ p hc hS0' hS5' hZa' (by simp [eS0, eS5, eZa, Ex.eval, hS, hY, hM, ha, hW]; omega)
  have m14 := andM_spec (w := w) B eXb eZt eS5 sm_eXb sm_eZt sm_eS5 ρ p hc hYb hZt' hS5' (by simp [eXb, eZt, eS5, Ex.eval, hY, hM, hb, ht, hS, hW]; omega)
  have m15 := copyM_spec (w := w) B eXa eZb sm_eXa sm_eZb ρ p hc hYa hZb' (by simp [eXa, eZb, Ex.eval, hY, hM, ha, hb, hW]; omega)
  have m16 := andM_spec (w := w) B eS0 eZt eZb sm_eS0 sm_eZt sm_eZb ρ p hc hS0' hZt' hZb' (by simp [eS0, eZt, eZb, Ex.eval, hS, hY, hM, hb, ht, hW]; omega)
  have m17 := unprepZQM_spec (w := w) B M Y S t W ρ p hc hM hY hS ht hW hB (by omega) hSW
  have m18 := unprepUVWM_spec (w := w) B Y S a b W ρ p hc hY hS ha hb hW hB (by omega) (by omega) hSW
  rw [hW] at m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m16
  have a2 := (m10.seq (m11.seq (m12.seq (m13.seq (m14.seq (m15.seq (m16.seq (m17.seq m18)))))))).mono
    (by unfold cb; omega : _ ≤ cb B 90000 2)
  have a1 := (m1.seq (m2.seq (m3.seq (m4.seq (m5.seq (m6.seq (m7.seq (m8.seq (m9.seq a2))))))))).mono
    (by unfold cb; omega : _ ≤ cb B 180000 2)
  refine a1.out ?_
  simp only [← E_append, eActJ, eActJ1, eY, eXa, eXb, eXt, eZa, eZb, eZt, eS0, eS2, eS4, eS5, Ex.eval, hY, hM, hS, hJ, ha, hb, ht, List.append_assoc]


private theorem ifE_clean {w : List OutSym} (B : Nat) (e : Ex NR) (hg : Good e)
    (hcc : e.cc ≤ 500) (hdd : e.dd ≤ 2) (A B' : Stmt NR) (ρ ρ' : Regs NR) (p p' C : Nat)
    (o : List OutSym) (hc : Clean ρ) (hl : e.AllLe ρ B)
    (hA : e.eval ρ = 0 → Runs w A ρ p ρ' p' C o)
    (hB : e.eval ρ ≠ 0 → Runs w B' ρ p ρ' p' C o) :
    Runs w (ifE e A B') ρ p ρ' p' (cb B 600 2 + C) o := by
  have h := ifE_spec (w := w) B e A B' ρ ρ' p p' C o
    (hc rCF (by decide)) (fun t ht => hc t (by revert t ht; decide))
    (fun r hr hmem => hg.1 r hr ((by decide : ∀ r : Rg, r ∈ rCF :: tmps → r ∈ scratch) r hmem))
    hg.2 hl hA hB
  refine h.mono ?_
  have h1 : cb B e.cc e.dd ≤ cb B 500 2 := Nat.le_trans (cb_c hcc) (cb_d hdd)
  have h2 : 6 * B + 6 ≤ cb B 12 2 := Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (cb_d (by omega))
  unfold cb at h1 h2 ⊢; omega

theorem ltStepT_spec {w : List OutSym} {M : Nat} (B Y S j kk W : Nat) (a b t : Fin M)
    (ha : a ≠ t) (hb : b ≠ t) (ρ : Regs NR) (p : Nat)
    (hc : Clean ρ) (hM : ρ rM = M) (hY : ρ rY = Y) (hS : ρ rS = S) (hJ : ρ rJ = j)
    (hKK : ρ rKK = kk) (hTmp : ρ rTmp = 0) (hS0z : ρ rS0 = 0) (hS1z : ρ rS1 = 0)
    (hG1 : ρ rG1 = a.val) (hG2 : ρ rG2 = b.val) (hG3 : ρ rG3 = t.val) (hW : ρ rW = W)
    (hB : 4 * W + 10 ≤ B) (hkkB : kk ≤ B) (hAct : Y + 2 + 3 * M + j + 1 < S) (hSW : S + 11 ≤ W) :
    Runs w ltStepT ρ p (setR (setR ρ rKK (kk / 4)) rJ (j + 1)) p (cb B 200000 2)
      (E W (stepBNG M Y S (.toffoli a b t ha hb) j (kk % 4))) := by
  have h1 := halve_spec (w := w) rKK rTmp rS0 (by decide) (by decide) (by decide) ρ p hTmp hS0z
  rw [hKK] at h1
  let ρ1 := setR (setR (setR ρ rKK 0) rTmp (kk / 2)) rS0 (kk % 2)
  have h2 := halve_spec (w := w) rTmp rKK rS1 (by decide) (by decide) (by decide) ρ1 p
    (by simp (disch := decide) only [ρ1, setR_other, setR_same])
    (by simp (disch := decide) only [ρ1, setR_other, hS1z])
  simp (disch := decide) only [ρ1, setR_other, setR_same] at h2
  let ρ2 := setR (setR (setR ρ rKK (kk / 4)) rS0 (kk % 2)) rS1 ((kk / 2) % 2)
  have hρ2_eq : setR (setR (setR ρ1 rTmp 0) rKK (kk / 2 / 2)) rS1 (kk / 2 % 2) = ρ2 := by
    apply funext; intro r
    by_cases hA : r = rS1
    · subst hA; simp (disch := decide) only [ρ2, setR_same]
    by_cases hB' : r = rKK
    · subst hB'; simp (disch := decide) only [ρ2, setR_other, setR_same]; omega
    by_cases hC : r = rTmp
    · subst hC; simp (disch := decide) only [ρ2, setR_other, setR_same, hTmp]
    by_cases hD : r = rS0
    · subst hD; simp (disch := decide) only [ρ2, ρ1, setR_other, setR_same]
    simp only [ρ2, ρ1, setR_other _ _ hA, setR_other _ _ hB', setR_other _ _ hC, setR_other _ _ hD]
  rw [hρ2_eq] at h2
  have hc2 : Clean ρ2 := ((hc.setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _
  have h2_M : ρ2 rM = M := by simp (disch := decide) only [ρ2, setR_other, hM]
  have h2_Y : ρ2 rY = Y := by simp (disch := decide) only [ρ2, setR_other, hY]
  have h2_S : ρ2 rS = S := by simp (disch := decide) only [ρ2, setR_other, hS]
  have h2_J : ρ2 rJ = j := by simp (disch := decide) only [ρ2, setR_other, hJ]
  have h2_G1 : ρ2 rG1 = a.val := by simp (disch := decide) only [ρ2, setR_other, hG1]
  have h2_G2 : ρ2 rG2 = b.val := by simp (disch := decide) only [ρ2, setR_other, hG2]
  have h2_G3 : ρ2 rG3 = t.val := by simp (disch := decide) only [ρ2, setR_other, hG3]
  have h2_W : ρ2 rW = W := by simp (disch := decide) only [ρ2, setR_other, hW]
  have h2_S0 : ρ2 rS0 = kk % 2 := by simp (disch := decide) only [ρ2, setR_other, setR_same]
  have h2_S1 : ρ2 rS1 = (kk / 2) % 2 := by simp only [ρ2, setR_same]
  have haM : a.val < M := a.isLt
  have hbM : b.val < M := b.isLt
  have htM : t.val < M := t.isLt
  have hBranch : Runs w (ifE eDiffAB ltTofEq
      (ifE (.reg rS1) (ifE (.reg rS0) ltTofSlot0 ltTofSlot1)
                      (ifE (.reg rS0) ltTofSlot2 ltTofSlot3)))
      ρ2 p ρ2 p (cb B 190000 2) (E W (stepBNG M Y S (.toffoli a b t ha hb) j (kk % 4))) := by
    have hDall : eDiffAB.AllLe ρ2 B := by
      simp [eDiffAB, Ex.AllLe, Ex.eval, h2_G1, h2_G2]; omega
    have hS1all : (Ex.reg (k := NR) rS1).AllLe ρ2 B := by simp [Ex.AllLe, h2_S1]; omega
    have hS0all : (Ex.reg (k := NR) rS0).AllLe ρ2 B := by simp [Ex.AllLe, h2_S0]; omega
    by_cases hab : a = b
    · have hD0 : eDiffAB.eval ρ2 = 0 := by simp [eDiffAB, Ex.eval, h2_G1, h2_G2, hab]
      have hEq : Runs w ltTofEq ρ2 p ρ2 p (cb B 20000 2)
          (E W (stepBNG M Y S (.toffoli a b t ha hb) j (kk % 4))) := by
        by_cases hlt2 : kk % 4 < 2
        · have hs1z : (Ex.reg (k := NR) rS1).eval ρ2 = 0 := by simp [Ex.eval, h2_S1]; omega
          have hAJ : eActJ.AllLe ρ2 B := by simp [eActJ, Ex.AllLe, Ex.eval, h2_Y, h2_M, h2_J]; omega
          have hAJ1 : eActJ1.AllLe ρ2 B := by simp [eActJ1, eActJ, Ex.AllLe, Ex.eval, h2_Y, h2_M, h2_J]; omega
          have hXa' : eXa.AllLe ρ2 B := by simp [eXa, Ex.AllLe, Ex.eval, h2_Y, h2_G1]; omega
          have hXt' : eXt.AllLe ρ2 B := by simp [eXt, Ex.AllLe, Ex.eval, h2_Y, h2_G3]; omega
          have hZa' : eZa.AllLe ρ2 B := by simp [eZa, Ex.AllLe, Ex.eval, h2_Y, h2_M, h2_G1]; omega
          have hZt' : eZt.AllLe ρ2 B := by simp [eZt, Ex.AllLe, Ex.eval, h2_Y, h2_M, h2_G3]; omega
          have m1 := copyM_spec (w := w) B eActJ eActJ1 sm_eActJ sm_eActJ1 ρ2 p hc2 hAJ hAJ1 (by simp [eActJ, eActJ1, Ex.eval, h2_Y, h2_M, h2_J, h2_W]; omega)
          have m2 := copyM_spec (w := w) B eXa eXt sm_eXa sm_eXt ρ2 p hc2 hXa' hXt' (by simp [eXa, eXt, Ex.eval, h2_Y, h2_G1, h2_G3, h2_W]; omega)
          have m3 := copyM_spec (w := w) B eZt eZa sm_eZt sm_eZa ρ2 p hc2 hZt' hZa' (by simp [eZt, eZa, Ex.eval, h2_Y, h2_M, h2_G1, h2_G3, h2_W]; omega)
          rw [h2_W] at m1 m2 m3
          have hbody : Runs w (.seq (copyM eActJ eActJ1) (.seq (copyM eXa eXt) (copyM eZt eZa)))
              ρ2 p ρ2 p (cb B 18000 2) (E W (stepBNG M Y S (.toffoli a b t ha hb) j (kk % 4))) := by
            refine ((m1.seq (m2.seq m3)).mono (by unfold cb; omega)).out ?_
            have hlt2' : kk % 4 % 4 < 2 := by omega
            simp only [stepBNG, hab, ↓reduceIte, hlt2', ← E_append, eActJ, eActJ1, eXa, eXt, eZa, eZt, Ex.eval, h2_Y, h2_M, h2_J, h2_G1, h2_G3, List.append_assoc]
          exact (ifE_clean (w := w) B (.reg rS1) (by decide) (by decide) (by decide) _ .skip ρ2 ρ2 p p
            (cb B 18000 2) _ hc2 hS1all (fun _ => hbody) (fun h => absurd hs1z h)).mono (by unfold cb; omega)
        · have hs1nz : (Ex.reg (k := NR) rS1).eval ρ2 ≠ 0 := by simp [Ex.eval, h2_S1]; omega
          have hskip : Runs w .skip ρ2 p ρ2 p (cb B 18000 2) (E W (stepBNG M Y S (.toffoli a b t ha hb) j (kk % 4))) := by
            refine ((Runs.skip ρ2 p).mono (Nat.zero_le _)).out ?_
            simp [stepBNG, hab, hlt2, E, encodeClassicalGates]
          exact (ifE_clean (w := w) B (.reg rS1) (by decide) (by decide) (by decide) _ .skip ρ2 ρ2 p p
            (cb B 18000 2) _ hc2 hS1all (fun h => absurd h hs1nz) (fun _ => hskip)).mono (by unfold cb; omega)
      exact (ifE_clean (w := w) B eDiffAB (by decide) (by decide) (by decide) ltTofEq _ ρ2 ρ2 p p
        (cb B 185000 2) _ hc2 hDall
        (fun _ => hEq.mono (cb_c (by omega))) (fun h => absurd hD0 h)).mono (by unfold cb; omega)
    · have hDnz : eDiffAB.eval ρ2 ≠ 0 := by
        simp only [eDiffAB, Ex.eval, h2_G1, h2_G2]
        have : a.val ≠ b.val := fun e => hab (Fin.ext e)
        omega
      have hInner : Runs w (ifE (.reg rS1) (ifE (.reg rS0) ltTofSlot0 ltTofSlot1)
          (ifE (.reg rS0) ltTofSlot2 ltTofSlot3)) ρ2 p ρ2 p (cb B 185000 2)
          (E W (stepBNG M Y S (.toffoli a b t ha hb) j (kk % 4))) := by
        have hMod : kk % 4 = 0 ∨ kk % 4 = 1 ∨ kk % 4 = 2 ∨ kk % 4 = 3 := by omega
        rcases hMod with hm0 | hm1 | hm2 | hm3
        · have hs1z : (Ex.reg (k := NR) rS1).eval ρ2 = 0 := by simp [Ex.eval, h2_S1]; omega
          have hs0z : (Ex.reg (k := NR) rS0).eval ρ2 = 0 := by simp [Ex.eval, h2_S0]; omega
          have hAJ : eActJ.AllLe ρ2 B := by simp [eActJ, Ex.AllLe, Ex.eval, h2_Y, h2_M, h2_J]; omega
          have hAJ1 : eActJ1.AllLe ρ2 B := by simp [eActJ1, eActJ, Ex.AllLe, Ex.eval, h2_Y, h2_M, h2_J]; omega
          have m0 := copyM_spec (w := w) B eActJ eActJ1 sm_eActJ sm_eActJ1 ρ2 p hc2 hAJ hAJ1 (by simp [eActJ, eActJ1, Ex.eval, h2_Y, h2_M, h2_J, h2_W]; omega)
          rw [h2_W] at m0
          have m0' : Runs w ltTofSlot0 ρ2 p ρ2 p (cb B 180000 2) (E W (stepBNG M Y S (.toffoli a b t ha hb) j (kk % 4))) :=
            (m0.mono (cb_c (by omega))).out (by simp [stepBNG, hab, hm0, eActJ, eActJ1, Ex.eval, h2_Y, h2_M, h2_J])
          have hi0 := ifE_clean (w := w) B (.reg rS0) (by decide) (by decide) (by decide) ltTofSlot0 ltTofSlot1
            ρ2 ρ2 p p (cb B 180000 2) _ hc2 hS0all (fun _ => m0') (fun h => absurd hs0z h)
          exact (ifE_clean (w := w) B (.reg rS1) (by decide) (by decide) (by decide) _ _
            ρ2 ρ2 p p _ _ hc2 hS1all (fun _ => hi0) (fun h => absurd hs1z h)).mono (by unfold cb; omega)
        · have hs1z : (Ex.reg (k := NR) rS1).eval ρ2 = 0 := by simp [Ex.eval, h2_S1]; omega
          have hs0nz : (Ex.reg (k := NR) rS0).eval ρ2 ≠ 0 := by simp [Ex.eval, h2_S0]; omega
          have m1 := ltTofSlot1_spec (w := w) B M Y S j a.val b.val t.val W ρ2 p hc2 h2_M h2_Y h2_S h2_J h2_G1 h2_G2 h2_G3 h2_W hB haM hbM htM hAct hSW
          have m1' : Runs w ltTofSlot1 ρ2 p ρ2 p (cb B 180000 2) (E W (stepBNG M Y S (.toffoli a b t ha hb) j (kk % 4))) :=
            (m1.mono (cb_c (by omega))).out (by simp [stepBNG, hab, hm1])
          have hi0 := ifE_clean (w := w) B (.reg rS0) (by decide) (by decide) (by decide) ltTofSlot0 ltTofSlot1
            ρ2 ρ2 p p (cb B 180000 2) _ hc2 hS0all (fun h => absurd h hs0nz) (fun _ => m1')
          exact (ifE_clean (w := w) B (.reg rS1) (by decide) (by decide) (by decide) _ _
            ρ2 ρ2 p p _ _ hc2 hS1all (fun _ => hi0) (fun h => absurd hs1z h)).mono (by unfold cb; omega)
        · have hs1nz : (Ex.reg (k := NR) rS1).eval ρ2 ≠ 0 := by simp [Ex.eval, h2_S1]; omega
          have hs0z : (Ex.reg (k := NR) rS0).eval ρ2 = 0 := by simp [Ex.eval, h2_S0]; omega
          have m2 := ltTofSlot2_spec (w := w) B M Y S j a.val b.val t.val W ρ2 p hc2 h2_M h2_Y h2_S h2_J h2_G1 h2_G2 h2_G3 h2_W hB haM hbM htM hAct hSW
          have m2' : Runs w ltTofSlot2 ρ2 p ρ2 p (cb B 180000 2) (E W (stepBNG M Y S (.toffoli a b t ha hb) j (kk % 4))) :=
            (m2.mono (cb_c (by omega))).out (by simp [stepBNG, hab, hm2])
          have hi0 := ifE_clean (w := w) B (.reg rS0) (by decide) (by decide) (by decide) ltTofSlot2 ltTofSlot3
            ρ2 ρ2 p p (cb B 180000 2) _ hc2 hS0all (fun _ => m2') (fun h => absurd hs0z h)
          exact (ifE_clean (w := w) B (.reg rS1) (by decide) (by decide) (by decide) _ _
            ρ2 ρ2 p p _ _ hc2 hS1all (fun h => absurd h hs1nz) (fun _ => hi0)).mono (by unfold cb; omega)
        · have hs1nz : (Ex.reg (k := NR) rS1).eval ρ2 ≠ 0 := by simp [Ex.eval, h2_S1]; omega
          have hs0nz : (Ex.reg (k := NR) rS0).eval ρ2 ≠ 0 := by simp [Ex.eval, h2_S0]; omega
          have m3 := ltTofSlot3_spec (w := w) B M Y S j a.val b.val t.val W ρ2 p hc2 h2_M h2_Y h2_S h2_J h2_G1 h2_G2 h2_G3 h2_W hB haM hbM htM hAct hSW
          have m3' : Runs w ltTofSlot3 ρ2 p ρ2 p (cb B 180000 2) (E W (stepBNG M Y S (.toffoli a b t ha hb) j (kk % 4))) :=
            m3.out (by simp [stepBNG, hab, hm3])
          have hi0 := ifE_clean (w := w) B (.reg rS0) (by decide) (by decide) (by decide) ltTofSlot2 ltTofSlot3
            ρ2 ρ2 p p (cb B 180000 2) _ hc2 hS0all (fun h => absurd h hs0nz) (fun _ => m3')
          exact (ifE_clean (w := w) B (.reg rS1) (by decide) (by decide) (by decide) _ _
            ρ2 ρ2 p p _ _ hc2 hS1all (fun h => absurd h hs1nz) (fun _ => hi0)).mono (by unfold cb; omega)
      exact (ifE_clean (w := w) B eDiffAB (by decide) (by decide) (by decide) ltTofEq _ ρ2 ρ2 p p
        (cb B 185000 2) _ hc2 hDall
        (fun h => absurd h hDnz) (fun _ => hInner)).mono (by unfold cb; omega)
  have c0 := clear_spec (w := w) rS0 ρ2 p
  have c1 := clear_spec (w := w) rS1 (setR ρ2 rS0 0) p
  have incJ := Runs.inc (w := w) rJ (setR (setR ρ2 rS0 0) rS1 0) p
  have hfin : setR (setR (setR ρ2 rS0 0) rS1 0) rJ (setR (setR ρ2 rS0 0) rS1 0 rJ + 1) =
      setR (setR ρ rKK (kk / 4)) rJ (j + 1) := by
    apply funext; intro r
    by_cases hJ' : r = rJ
    · subst hJ'; simp (disch := decide) only [ρ2, setR_other, setR_same, hJ]
    by_cases hS1' : r = rS1
    · subst hS1'; simp (disch := decide) only [setR_other, setR_same, hS1z]
    by_cases hS0' : r = rS0
    · subst hS0'; simp (disch := decide) only [setR_other, setR_same, hS0z]
    by_cases hKK' : r = rKK
    · subst hKK'; simp (disch := decide) only [ρ2, setR_other, setR_same]
    simp only [ρ2, setR_other _ _ hJ', setR_other _ _ hS1', setR_other _ _ hS0', setR_other _ _ hKK']
  rw [hfin] at incJ
  refine ((h1.seq (h2.seq (hBranch.seq (c0.seq (c1.seq incJ))))).mono ?_).out (by simp)
  have hb1 : 13 * kk + 2 ≤ cb B 15 2 :=
    Nat.le_trans (cb_lin (B := B) 13 2 hkkB) (cb_d (by omega))
  have hb2 : 13 * (kk / 2) + 2 ≤ cb B 15 2 :=
    Nat.le_trans (cb_lin (B := B) 13 2 (by omega)) (cb_d (by omega))
  have hb3 : 6 * ρ2 rS0 + 2 ≤ cb B 8 2 := by
    rw [h2_S0]; exact Nat.le_trans (cb_lin (B := B) 6 2 (by omega)) (cb_d (by omega))
  have hb4 : 6 * setR ρ2 rS0 0 rS1 + 2 ≤ cb B 8 2 := by
    rw [setR_other _ _ (by decide), h2_S1]; exact Nat.le_trans (cb_lin (B := B) 6 2 (by omega)) (cb_d (by omega))
  have hb5 : 1 ≤ cb B 1 2 := le_cb B 1 2
  unfold cb at hb1 hb2 hb3 hb4 hb5 ⊢; omega

/-! ## 9. Reverse-pass `ltBack_spec` -/

private theorem ltIfEq_spec {w : List OutSym} (B : Nat) (body : Stmt NR)
    (ρ ρ' : Regs NR) (p target cur C : Nat) (o : List OutSym) (hc : Clean ρ)
    (hNG : ρ rNG = target) (hCur : ρ rCur = cur)
    (htB : target ≤ B) (hcB : cur ≤ B)
    (hEq : cur = target → Runs w body ρ p ρ' p C o)
    (hNe : cur ≠ target → ρ' = ρ)
    (hCur' : ρ' rCur = cur) :
    Runs w (ltIfEq body) ρ p (setR ρ' rCur (cur + 1)) p (cb B 601 2 + C)
      (if cur = target then o else []) := by
  have hall : eDiffCur.AllLe ρ B := by simp [eDiffCur, Ex.AllLe, Ex.eval, hCur, hNG]; omega
  by_cases hct : cur = target
  · have hd0 : eDiffCur.eval ρ = 0 := by simp [eDiffCur, Ex.eval, hCur, hNG, hct]
    have hif := ifE_clean (w := w) B eDiffCur (by decide) (by decide) (by decide) body .skip
      ρ ρ' p p C o hc hall (fun _ => hEq hct) (fun h => absurd hd0 h)
    have hinc := Runs.inc (w := w) rCur ρ' p
    rw [hCur'] at hinc
    rw [ite_eq_left_iff.mpr (fun h => absurd hct h)]
    refine ((hif.seq hinc).mono ?_).out (by simp)
    have h1 : 1 ≤ cb B 1 2 := le_cb B 1 2
    unfold cb at h1 ⊢; omega
  · have hdnz : eDiffCur.eval ρ ≠ 0 := by simp [eDiffCur, Ex.eval, hCur, hNG]; omega
    have hρ' : ρ' = ρ := hNe hct
    subst ρ'
    have hif := ifE_clean (w := w) B eDiffCur (by decide) (by decide) (by decide) body .skip
      ρ ρ p p C [] hc hall (fun h => absurd h hdnz) (fun _ => (Runs.skip ρ p).mono (Nat.zero_le C))
    have hinc := Runs.inc (w := w) rCur ρ p
    rw [hCur'] at hinc
    rw [ite_eq_right_iff.mpr (fun h => absurd h hct)]
    refine ((hif.seq hinc).mono ?_).out (by simp)
    have h1 : 1 ≤ cb B 1 2 := le_cb B 1 2
    unfold cb at h1 ⊢; omega

/-- State helper during branch `k`: `LTG c` plus `rI2, rC2, rX, rY, rS`. -/
def BrBase {n : Nat} (c : QuantumCircuit n) (k : Nat) : Regs NR :=
  let X := 1 + k * Qc c
  let Y := X + Nc c
  let S := Y + 3 + 3 * Mc c + Tc c
  setR (setR (setR (setR (setR (LTG c) rI2 k) rC2 (Vc c - k)) rX X) rY Y) rS S

theorem BrBase_clean {n : Nat} (c : QuantumCircuit n) (k : Nat) : Clean (BrBase c k) :=
  ((((LTG_clean c).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _
    |>.setR _ (by decide) _

theorem BrBase_val_lt {n : Nat} (c : QuantumCircuit n) (k : Nat) (r : Rg) (hr : r.val < 15) :
    BrBase c k r = LTG c r := by
  have h1 : r ≠ rS := fun e => by rw [e] at hr; revert hr; decide
  have h2 : r ≠ rY := fun e => by rw [e] at hr; revert hr; decide
  have h3 : r ≠ rX := fun e => by rw [e] at hr; revert hr; decide
  have h4 : r ≠ rC2 := fun e => by rw [e] at hr; revert hr; decide
  have h5 : r ≠ rI2 := fun e => by rw [e] at hr; revert hr; decide
  simp only [BrBase, setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3, setR_other _ _ h4, setR_other _ _ h5]

theorem BrBase_hi0 {n : Nat} (c : QuantumCircuit n) (k : Nat) (r : Rg)
    (hr : 15 ≤ r.val) (h1 : r ≠ rS) (h2 : r ≠ rY) (h3 : r ≠ rX) (h4 : r ≠ rC2) (h5 : r ≠ rI2) :
    BrBase c k r = 0 := by
  simp only [BrBase, setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3, setR_other _ _ h4, setR_other _ _ h5]
  exact LTG_hi c r hr

private theorem ltCountGates_spec {n : Nat} (c : QuantumCircuit n) (B : Nat) (ρ : Regs NR)
    (hB : 100 * (n + Ac c) + 100 + (encodeQuantumCircuit c).length ≤ B)
    (hc : Clean ρ) (hFL : ρ rFL = 0) (hG1 : ρ rG1 = 0) (hG2 : ρ rG2 = 0) (hG3 : ρ rG3 = 0) (hNG : ρ rNG = 0) :
    Runs (encodeQuantumCircuit c) ltCountGates ρ (encodeHeader c.ancillas c.output.val).length
      (setR ρ rNG c.gates.length) (encodeQuantumCircuit c).length (cb B 901 3) [] := by
  let w := encodeQuantumCircuit c
  obtain ⟨_, _, hMA, _⟩ := lt_bounds c
  have hlen : c.gates.length + 1 ≤ B := by
    have := CliffordUniform.length_le_encodeQuantumCircuit c; omega
  have hstep : ∀ (a : Nat) (σ : Regs NR) (p : Nat), σ rNG = a →
      Runs w (.inc rNG) σ p (setR σ rNG (a + 1)) p (cb B 1 2) [] := fun a σ p hr => by
    have e := Runs.inc (w := w) rNG σ p; rw [hr] at e; exact e.mono (le_cb B 1 2)
  have h := scan_spec (w := w) B 1 2 (by decide) (.inc rNG) (.inc rNG) (.inc rNG) (.inc rNG)
    (fun j => setR ρ rNG j) (fun _ j => j + 1) (fun _ _ => [])
    (fun j => hc.setR rNG (by decide) j)
    (fun j => by refine ⟨?_, ?_, ?_, ?_⟩ <;> (rw [setR_other _ _ (by decide)]; assumption))
    (by unfold Mc at hMA; omega) (fun _ _ => True) (fun _ _ _ _ => trivial)
    (fun _ a t p _ => by
      have e := hstep a (setR (setR (setR ρ rNG a) rFL 1) rG3 t.val) p (by simp (disch := decide) only [setR_other, setR_same])
      have fin : setR (setR (setR (setR ρ rNG a) rFL 1) rG3 t.val) rNG (a + 1) =
          setR (setR (setR ρ rNG (a + 1)) rFL 1) rG3 t.val := by regs_eq
      rwa [fin] at e)
    (fun _ a ct tt _ p _ => by
      have e := hstep a (setR (setR (setR (setR ρ rNG a) rFL 1) rG1 ct.val) rG3 tt.val) p (by simp (disch := decide) only [setR_other, setR_same])
      have fin : setR (setR (setR (setR (setR ρ rNG a) rFL 1) rG1 ct.val) rG3 tt.val) rNG (a + 1) =
          setR (setR (setR (setR ρ rNG (a + 1)) rFL 1) rG1 ct.val) rG3 tt.val := by regs_eq
      rwa [fin] at e)
    (fun _ a c1 c2 tt _ _ p _ => by
      have e := hstep a (setR (setR (setR (setR (setR ρ rNG a) rFL 1) rG1 c1.val) rG2 c2.val) rG3 tt.val) p (by simp (disch := decide) only [setR_other, setR_same])
      have fin : setR (setR (setR (setR (setR (setR ρ rNG a) rFL 1) rG1 c1.val) rG2 c2.val) rG3 tt.val) rNG (a + 1) =
          setR (setR (setR (setR (setR ρ rNG (a + 1)) rFL 1) rG1 c1.val) rG2 c2.val) rG3 tt.val := by regs_eq
      rwa [fin] at e)
    (fun _ a t p _ => by
      have e := hstep a (setR (setR (setR ρ rNG a) rFL 1) rG3 t.val) p (by simp (disch := decide) only [setR_other, setR_same])
      have fin : setR (setR (setR (setR ρ rNG a) rFL 1) rG3 t.val) rNG (a + 1) =
          setR (setR (setR ρ rNG (a + 1)) rFL 1) rG3 t.val := by regs_eq
      rwa [fin] at e)
    c.gates 0 (encodeHeader c.ancillas c.output.val) rfl hlen trivial
  rw [CliffordUniform.scanFold_count, CliffordUniform.scanOut_nil, Nat.zero_add,
      setR_of_eq _ _ _ hNG] at h
  exact h

private def isTof {m : Nat} : QGate m → Bool
  | .toffoli _ _ _ _ _ => true
  | _ => false

private def nextBackSt {m : Nat} (g : QGate m) (st : Nat × Nat × Nat) : Nat × Nat × Nat :=
  let (cur, j, kk) := st
  if isTof g then (cur + 1, j + 1, kk / 4) else (cur + 1, j, kk)

private theorem scanFold_ltBack {m : Nat} (target : Nat) :
    ∀ (gs : List (QGate m)) (cur j kk : Nat),
      scanFold (fun g (st : Nat × Nat × Nat) =>
        if st.1 = target then nextBackSt g st else (st.1 + 1, st.2.1, st.2.2)) gs (cur, j, kk) =
      if h : cur ≤ target ∧ target < cur + gs.length then
        let g := gs[target - cur]'(by omega)
        if isTof g then (cur + gs.length, j + 1, kk / 4) else (cur + gs.length, j, kk)
      else (cur + gs.length, j, kk)
  | [], cur, j, kk => by simp [scanFold, show ¬(cur ≤ target ∧ target < cur) by omega]
  | g :: gs, cur, j, kk => by
    rw [scanFold]
    by_cases hct : cur = target
    · subst hct
      have h1 : ∀ (ls : List (QGate m)) (c' j' k' : Nat), cur < c' →
          scanFold (fun g (st : Nat × Nat × Nat) =>
            if st.1 = cur then nextBackSt g st else (st.1 + 1, st.2.1, st.2.2)) ls (c', j', k') =
          (c' + ls.length, j', k') := by
        intro ls; induction ls with
        | nil => intro c' j' k' _; simp [scanFold]
        | cons x xs ih =>
          intro c' j' k' hc'
          simp only [scanFold, show c' ≠ cur by omega, ↓reduceIte, ih (c' + 1) j' k' (by omega), List.length_cons]
          congr 1; omega
      simp only [↓reduceIte]
      have hnb : nextBackSt g (cur, j, kk) = if isTof g then (cur + 1, j + 1, kk / 4) else (cur + 1, j, kk) := rfl
      rw [hnb]
      have hcond : cur ≤ cur ∧ cur < cur + (g :: gs).length := ⟨Nat.le_refl _, by simp⟩
      rw [dite_eq_left_of_eq_true (eq_true hcond)]
      cases htg : isTof g with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, h1 gs (cur + 1) j kk (by omega), Nat.sub_self, List.getElem_cons_zero, htg, List.length_cons]
        exact Prod.ext (by omega) rfl
      | true =>
        simp only [↓reduceIte, h1 gs (cur + 1) (j + 1) (kk / 4) (by omega), Nat.sub_self, List.getElem_cons_zero, htg, List.length_cons]
        exact Prod.ext (by omega) rfl
    · simp only [hct, ↓reduceIte, scanFold_ltBack target gs (cur + 1) j kk, List.length_cons]
      by_cases h2 : cur + 1 ≤ target ∧ target < cur + 1 + gs.length
      · have h3 : cur ≤ target ∧ target < cur + (gs.length + 1) := ⟨by omega, by omega⟩
        rw [dite_eq_left_of_eq_true (eq_true h2), dite_eq_left_of_eq_true (eq_true h3)]
        have hidx : (g :: gs)[target - cur]'(by simp only [List.length_cons]; omega) = gs[target - (cur + 1)]'(by omega) := by
          have hsub : target - cur = (target - (cur + 1)) + 1 := by omega
          simp only [hsub, List.getElem_cons_succ]
        rw [hidx]
        cases isTof (gs[target - (cur + 1)]'(by omega)) <;> simp [Nat.add_assoc, Nat.add_comm]
      · have h3 : ¬ (cur ≤ target ∧ target < cur + (gs.length + 1)) := by omega
        rw [dite_eq_right_of_eq_false (eq_false h2), dite_eq_right_of_eq_false (eq_false h3)]
        simp; omega

private theorem scanOut_ltBack {m : Nat} (target : Nat) (f : QGate m → Nat → Nat → List OutSym) :
    ∀ (gs : List (QGate m)) (cur j kk : Nat),
      scanOut (fun g (st : Nat × Nat × Nat) => if st.1 = target then f g st.2.1 st.2.2 else [])
        (fun g (st : Nat × Nat × Nat) =>
          if st.1 = target then nextBackSt g st else (st.1 + 1, st.2.1, st.2.2))
        gs (cur, j, kk) =
      if h : cur ≤ target ∧ target < cur + gs.length then
        f (gs[target - cur]'(by omega)) j kk
      else []
  | [], cur, j, kk => by simp [scanOut, show ¬(cur ≤ target ∧ target < cur) by omega]
  | g :: gs, cur, j, kk => by
    rw [scanOut]
    by_cases hct : cur = target
    · subst hct
      have h1 : ∀ (ls : List (QGate m)) (c' j' k' : Nat), cur < c' →
          scanOut (fun g (st : Nat × Nat × Nat) => if st.1 = cur then f g st.2.1 st.2.2 else [])
            (fun g (st : Nat × Nat × Nat) =>
              if st.1 = cur then nextBackSt g st else (st.1 + 1, st.2.1, st.2.2))
            ls (c', j', k') = [] := by
        intro ls; induction ls with
        | nil => intro c' j' k' _; rfl
        | cons x xs ih =>
          intro c' j' k' hc'
          simp only [scanOut, show c' ≠ cur by omega, ↓reduceIte, List.nil_append]
          exact ih (c' + 1) j' k' (by omega)
      have hcond : cur ≤ cur ∧ cur < cur + (g :: gs).length := ⟨Nat.le_refl _, by simp⟩
      rw [dite_eq_left_of_eq_true (eq_true hcond)]
      simp only [↓reduceIte, Nat.sub_self, List.getElem_cons_zero]
      have hnb : nextBackSt g (cur, j, kk) = if isTof g then (cur + 1, j + 1, kk / 4) else (cur + 1, j, kk) := rfl
      rw [hnb]
      cases isTof g <;> simp [h1 gs (cur + 1) _ _ (by omega)]
    · simp only [hct, ↓reduceIte, List.nil_append, scanOut_ltBack target f gs (cur + 1) j kk, List.length_cons]
      by_cases h2 : cur + 1 ≤ target ∧ target < cur + 1 + gs.length
      · have h3 : cur ≤ target ∧ target < cur + (gs.length + 1) := ⟨by omega, by omega⟩
        rw [dite_eq_left_of_eq_true (eq_true h2), dite_eq_left_of_eq_true (eq_true h3)]
        have hidx : (g :: gs)[target - cur]'(by simp only [List.length_cons]; omega) = gs[target - (cur + 1)]'(by omega) := by
          have hsub : target - cur = (target - (cur + 1)) + 1 := by omega
          simp only [hsub, List.getElem_cons_succ]
        rw [hidx]
      · have h3 : ¬ (cur ≤ target ∧ target < cur + (gs.length + 1)) := by omega
        rw [dite_eq_right_of_eq_false (eq_false h2), dite_eq_right_of_eq_false (eq_false h3)]

theorem ltBackScan_spec {n : Nat} (c : QuantumCircuit n) (B k rem j kk : Nat)
    (hB : 100 * (n + Ac c) + 100 + (encodeQuantumCircuit c).length ≤ B)
    (hk : k < Vc c) (hrem : rem < c.gates.length)
    (hj : j + (if isTof c.gates[rem] then 1 else 0) ≤ Tc c) (hkk : kk ≤ Vc c) :
    let base := setR (setR (setR (BrBase c k) rNG rem) rJ j) rKK kk
    let g := c.gates[rem]
    let j' := if isTof g then j + 1 else j
    let kk' := if isTof g then kk / 4 else kk
    let s := if isTof g then kk % 4 else 0
    Runs (encodeQuantumCircuit c)
      (scan (ltIfEq ltStepX) (ltIfEq ltStepC) (ltIfEq ltStepT) (ltIfEq ltStepH))
      base (encodeHeader c.ancillas c.output.val).length
      (setR (setR (setR (setR (BrBase c k) rNG rem) rJ j') rKK kk') rCur c.gates.length)
      (encodeQuantumCircuit c).length (cb B 205000 3)
      (E (Wc c) (stepBNG (Mc c) (1 + k * Qc c + Nc c)
        (1 + k * Qc c + Nc c + 3 + 3 * Mc c + Tc c) g j s)) := by
  intro base g j' kk' s
  let w := encodeQuantumCircuit c
  let M := Mc c
  let X := 1 + k * Qc c
  let Y := X + Nc c
  let S := Y + 3 + 3 * M + Tc c
  obtain ⟨_, _, hMA, _, hVA, _, _, _, _, _, _, _⟩ := lt_bounds c
  have hlen : c.gates.length + 1 ≤ B := by
    have := CliffordUniform.length_le_encodeQuantumCircuit c; omega
  have hSW : S + 11 ≤ Wc c := by
    have h1 : (k + 1) * Qc c ≤ Vc c * Qc c := Nat.mul_le_mul_right (Qc c) hk
    simp only [S, Y, X, M, Wc, Ac, OUTc, XEc, Qc, Rc, Nat.succ_mul] at h1 ⊢; omega
  have h4W : 4 * Wc c + 10 ≤ B := by unfold Wc; omega
  let St : Nat × Nat × Nat → Regs NR := fun st =>
    setR (setR (setR (setR (BrBase c k) rNG rem) rJ st.2.1) rKK st.2.2) rCur st.1
  have hStC : ∀ st, Clean (St st) := fun st =>
    ((((BrBase_clean c k).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _
  have hSt0 : ∀ st, St st rFL = 0 ∧ St st rG1 = 0 ∧ St st rG2 = 0 ∧ St st rG3 = 0 := fun st => by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (simp (disch := decide) only [St, setR_other]; exact BrBase_hi0 c k _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have hY_lt_S : Y + 1 + M + M < S := by simp only [S]; omega
  have hS_lt_W : S ≤ Wc c := by omega
  have hW_lt_B : Wc c ≤ B := by omega
  have hremB : rem ≤ B := by omega
  have hcglen : c.gates.length ≤ B := by omega
  have hStM : ∀ st, St st rM = M := fun st => by
    simp (disch := decide) only [St, setR_other]; rw [BrBase_val_lt c k rM (by decide), LTG_M]
  have hStW : ∀ st, St st rW = Wc c := fun st => by
    simp (disch := decide) only [St, setR_other]; rw [BrBase_val_lt c k rW (by decide), LTG_W]
  have hStY : ∀ st, St st rY = Y := fun st => by
    dsimp only [St, BrBase, Y, X]; simp (disch := decide) only [setR_other, setR_same]
  have hStS : ∀ st, St st rS = S := fun st => by
    dsimp only [St, BrBase, S, Y, X, M]; simp (disch := decide) only [setR_other, setR_same]
  let ok : List (QGate (n + c.ancillas)) → Nat × Nat × Nat → Prop := fun gs st =>
    gs = c.gates.drop st.1 ∧
    (st.1 ≤ rem → st.2.1 = j ∧ st.2.2 = kk)
  have hok_step : ∀ (a : QGate (n + c.ancillas)) (gs : List (QGate (n + c.ancillas))) (st : Nat × Nat × Nat),
      ok (a :: gs) st → ok gs (if st.1 = rem then nextBackSt a st else (st.1 + 1, st.2.1, st.2.2)) := by
    intro a gs st ⟨h1, h2⟩
    have hdrop_next : gs = c.gates.drop (st.1 + 1) := by
      rw [← List.tail_cons (a := a) (as := gs), h1, List.tail_drop]
    by_cases hsr : st.1 = rem
    · simp only [hsr, ↓reduceIte, nextBackSt]
      cases isTof a
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨by rw [← hsr]; exact hdrop_next, fun h => by dsimp only at h; omega⟩
      · simp only [↓reduceIte]; exact ⟨by rw [← hsr]; exact hdrop_next, fun h => by dsimp only at h; omega⟩
    · simp only [hsr, ↓reduceIte]
      exact ⟨hdrop_next, fun h => h2 (by dsimp only at h; omega)⟩
  have hscan := scan_spec (w := w) B 204000 2 (by decide)
    (ltIfEq ltStepX) (ltIfEq ltStepC) (ltIfEq ltStepT) (ltIfEq ltStepH)
    St (fun a st => if st.1 = rem then nextBackSt a st else (st.1 + 1, st.2.1, st.2.2))
    (fun a st => if st.1 = rem then E (Wc c) (stepBNG M Y S a st.2.1 (if isTof a then st.2.2 % 4 else 0)) else [])
    hStC hSt0 (by unfold Mc at hMA; omega) ok hok_step
    -- X case
    (fun gs st t p hok => by
      let ρ := setR (setR (St st) rFL 1) rG3 t.val
      have hρc : Clean ρ := ((hStC st).setR _ (by decide) _).setR _ (by decide) _
      have hrun := ltIfEq_spec (w := w) B ltStepX ρ ρ p rem st.1 (cb B 200000 2)
        (E (Wc c) (stepBNG M Y S (.x t) st.2.1 0)) hρc
        (by simp (disch := decide) only [ρ, St, setR_other, setR_same])
        (by simp (disch := decide) only [ρ, St, setR_other, setR_same])
        (by omega) (by have hst_lt : st.1 < c.gates.length := Nat.lt_of_not_le (fun h => nomatch (hok.1.trans (List.drop_eq_nil_of_le h))); omega)
        (fun _ => by
          have hZt' : eZt.AllLe ρ B := by simp (disch := decide) only [eZt, Ex.AllLe, Ex.eval, ρ, setR_other, setR_same, hStY, hStM]; have := t.isLt; unfold M Mc at *; omega
          have hY' : eY.AllLe ρ B := by simp (disch := decide) only [eY, Ex.AllLe, ρ, setR_other, hStY]; omega
          have hm := copyM_spec (w := w) B eZt eY sm_eZt sm_eY ρ p hρc hZt' hY'
            (by simp (disch := decide) only [eZt, eY, Ex.eval, ρ, setR_other, setR_same, hStY, hStM, hStW]; have := t.isLt; unfold M Mc at *; omega)
          rw [show ρ rW = Wc c by simp (disch := decide) only [ρ, setR_other, hStW]] at hm
          exact (hm.mono (cb_c (by omega))).out (by simp (disch := decide) only [stepBNG, eZt, eY, Ex.eval, ρ, setR_other, setR_same, hStY, hStM]))
        (fun _ => rfl) (by simp (disch := decide) only [ρ, St, setR_other, setR_same])
      have fin : setR ρ rCur (st.1 + 1) =
          setR (setR (St (if st.1 = rem then nextBackSt (.x t) st else (st.1 + 1, st.2.1, st.2.2))) rFL 1) rG3 t.val := by
        have hst : (if st.1 = rem then nextBackSt (.x t) st else (st.1 + 1, st.2.1, st.2.2)) = (st.1 + 1, st.2.1, st.2.2) := by
          simp [nextBackSt, isTof]
        rw [hst]; funext r; by_cases hr : r = rCur
        · subst hr; simp (disch := decide) only [ρ, St, setR_same, setR_other]
        · simp only [ρ, St, setR_other _ _ hr]
          by_cases h1 : r = rG3; · subst h1; simp only [setR_same]
          simp only [setR_other _ _ h1]
          by_cases h2 : r = rFL; · subst h2; simp only [setR_same]
          simp only [setR_other _ _ h2, setR_other _ _ hr]
      rw [fin] at hrun
      exact (hrun.mono (by unfold cb; omega)).out (by simp [isTof]))
    -- CNOT case
    (fun gs st ct tt hct p hok => by
      let ρ := setR (setR (setR (St st) rFL 1) rG1 ct.val) rG3 tt.val
      have hρc : Clean ρ := (((hStC st).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _
      have hrun := ltIfEq_spec (w := w) B ltStepC ρ ρ p rem st.1 (cb B 200000 2)
        (E (Wc c) (stepBNG M Y S (.cnot ct tt hct) st.2.1 0)) hρc
        (by simp (disch := decide) only [ρ, St, setR_other, setR_same])
        (by simp (disch := decide) only [ρ, St, setR_other, setR_same])
        (by omega) (by have hst_lt : st.1 < c.gates.length := Nat.lt_of_not_le (fun h => nomatch (hok.1.trans (List.drop_eq_nil_of_le h))); omega)
        (fun _ => by
          have hXa' : eXa.AllLe ρ B := by simp (disch := decide) only [eXa, Ex.AllLe, Ex.eval, ρ, setR_other, setR_same, hStY]; have := ct.isLt; unfold M Mc at *; omega
          have hXt' : eXt.AllLe ρ B := by simp (disch := decide) only [eXt, Ex.AllLe, Ex.eval, ρ, setR_other, setR_same, hStY]; have := tt.isLt; unfold M Mc at *; omega
          have hZa' : eZa.AllLe ρ B := by simp (disch := decide) only [eZa, Ex.AllLe, Ex.eval, ρ, setR_other, setR_same, hStY, hStM]; have := ct.isLt; unfold M Mc at *; omega
          have hZt' : eZt.AllLe ρ B := by simp (disch := decide) only [eZt, Ex.AllLe, Ex.eval, ρ, setR_other, setR_same, hStY, hStM]; have := tt.isLt; unfold M Mc at *; omega
          have m1 := copyM_spec (w := w) B eXa eXt sm_eXa sm_eXt ρ p hρc hXa' hXt'
            (by simp (disch := decide) only [eXa, eXt, Ex.eval, ρ, setR_other, setR_same, hStY, hStW]; have := ct.isLt; have := tt.isLt; unfold M Mc at *; omega)
          have m2 := copyM_spec (w := w) B eZt eZa sm_eZt sm_eZa ρ p hρc hZt' hZa'
            (by simp (disch := decide) only [eZt, eZa, Ex.eval, ρ, setR_other, setR_same, hStY, hStM, hStW]; have := ct.isLt; have := tt.isLt; unfold M Mc at *; omega)
          rw [show ρ rW = Wc c by simp (disch := decide) only [ρ, setR_other, hStW]] at m1 m2
          refine ((m1.seq m2).mono (by unfold cb; omega)).out ?_
          simp (disch := decide) only [← E_append, stepBNG, eXa, eXt, eZa, eZt, Ex.eval, ρ, setR_other, setR_same, hStY, hStM])
        (fun _ => rfl) (by simp (disch := decide) only [ρ, St, setR_other, setR_same])
      have fin : setR ρ rCur (st.1 + 1) =
          setR (setR (setR (St (if st.1 = rem then nextBackSt (.cnot ct tt hct) st else (st.1 + 1, st.2.1, st.2.2))) rFL 1) rG1 ct.val) rG3 tt.val := by
        have hst : (if st.1 = rem then nextBackSt (.cnot ct tt hct) st else (st.1 + 1, st.2.1, st.2.2)) = (st.1 + 1, st.2.1, st.2.2) := by
          simp [nextBackSt, isTof]
        rw [hst]; funext r
        by_cases h0 : r = rCur
        · subst h0; simp (disch := decide) only [ρ, St, setR_same, setR_other]
        · simp only [ρ, St, setR_other _ _ h0]; by_cases h1 : r = rG3
          · subst h1; simp only [setR_same]
          · simp only [setR_other _ _ h1]; by_cases h2 : r = rG1
            · subst h2; simp only [setR_same]
            · simp only [setR_other _ _ h2]; by_cases h3 : r = rFL
              · subst h3; simp only [setR_same]
              · simp only [setR_other _ _ h3, setR_other _ _ h0]
      rw [fin] at hrun
      exact (hrun.mono (by unfold cb; omega)).out (by simp [isTof]))
    -- Toffoli case
    (fun gs st a b t ha hb p hok => by
      let ρ := setR (setR (setR (setR (St st) rFL 1) rG1 a.val) rG2 b.val) rG3 t.val
      have hρc : Clean ρ := ((((hStC st).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _
      let ρ' := if st.1 = rem then setR (setR ρ rKK (st.2.2 / 4)) rJ (st.2.1 + 1) else ρ
      have hrun := ltIfEq_spec (w := w) B ltStepT ρ ρ' p rem st.1 (cb B 200000 2)
        (E (Wc c) (stepBNG M Y S (.toffoli a b t ha hb) st.2.1 (st.2.2 % 4))) hρc
        (by simp (disch := decide) only [ρ, St, setR_other, setR_same])
        (by simp (disch := decide) only [ρ, St, setR_other, setR_same])
        (by omega) (by have hst_lt : st.1 < c.gates.length := Nat.lt_of_not_le (fun h => nomatch (hok.1.trans (List.drop_eq_nil_of_le h))); omega)
        (fun hEq => by
          have ⟨hj_eq, hkk_eq⟩ := hok.2 (by omega)
          have hgt : c.gates[rem] = .toffoli a b t ha hb := by
            have h1 := hok.1; rw [hEq] at h1
            have h2 := List.drop_eq_getElem_cons hrem
            rw [h2] at h1; exact (List.cons.inj h1).1.symm
          have hj_lt : j < Tc c := by rw [hgt] at hj; simp [isTof] at hj; omega
          have hρ' : ρ' = setR (setR ρ rKK (st.2.2 / 4)) rJ (st.2.1 + 1) := by simp [ρ', hEq]
          rw [hρ']
          have hstep := ltStepT_spec (w := w) (M := M) B Y S st.2.1 st.2.2 (Wc c) a b t ha hb ρ p hρc
            (by simp (disch := decide) only [ρ, setR_other, hStM])
            (by simp (disch := decide) only [ρ, setR_other, hStY])
            (by simp (disch := decide) only [ρ, setR_other, hStS])
            (by simp (disch := decide) only [ρ, St, setR_other, setR_same])
            (by simp (disch := decide) only [ρ, St, setR_other, setR_same])
            (by simp (disch := decide) only [ρ, St, setR_other]; exact BrBase_hi0 c k rTmp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            (by simp (disch := decide) only [ρ, St, setR_other]; exact BrBase_hi0 c k rS0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            (by simp (disch := decide) only [ρ, St, setR_other]; exact BrBase_hi0 c k rS1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            (by simp (disch := decide) only [ρ, setR_other, setR_same])
            (by simp (disch := decide) only [ρ, setR_other, setR_same])
            (by simp (disch := decide) only [ρ, setR_same])
            (by simp (disch := decide) only [ρ, setR_other, hStW])
            h4W (by rw [hkk_eq]; omega) (by rw [hj_eq]; omega) hSW
          exact hstep)
        (fun hNe => by simp [ρ', hNe])
        (by by_cases h : st.1 = rem <;> simp (disch := decide) only [ρ', h, ↓reduceIte, ρ, St, setR_other, setR_same])
      have fin : setR ρ' rCur (st.1 + 1) =
          setR (setR (setR (setR (St (if st.1 = rem then nextBackSt (.toffoli a b t ha hb) st else (st.1 + 1, st.2.1, st.2.2))) rFL 1) rG1 a.val) rG2 b.val) rG3 t.val := by
        funext r
        by_cases h : st.1 = rem
        · simp only [ρ', h, ↓reduceIte, nextBackSt, isTof, ρ, St]
          by_cases h0 : r = rCur; · subst h0; simp (disch := decide) only [setR_same, setR_other]
          simp only [setR_other _ _ h0]
          by_cases h1 : r = rJ; · subst h1; simp (disch := decide) only [setR_same, setR_other]
          simp only [setR_other _ _ h1]
          by_cases h2 : r = rKK; · subst h2; simp (disch := decide) only [setR_same, setR_other]
          simp only [setR_other _ _ h2]
          by_cases h3 : r = rG3; · subst h3; simp only [setR_same]
          simp only [setR_other _ _ h3]
          by_cases h4 : r = rG2; · subst h4; simp only [setR_same]
          simp only [setR_other _ _ h4]
          by_cases h5 : r = rG1; · subst h5; simp only [setR_same]
          simp only [setR_other _ _ h5]
          by_cases h6 : r = rFL; · subst h6; simp only [setR_same]
          simp only [setR_other _ _ h6, setR_other _ _ h0, setR_other _ _ h2, setR_other _ _ h1]
        · simp only [ρ', h, ↓reduceIte, ρ, St]
          by_cases h0 : r = rCur; · subst h0; simp (disch := decide) only [setR_same, setR_other]
          simp only [setR_other _ _ h0]
          by_cases h3 : r = rG3; · subst h3; simp only [setR_same]
          simp only [setR_other _ _ h3]
          by_cases h4 : r = rG2; · subst h4; simp only [setR_same]
          simp only [setR_other _ _ h4]
          by_cases h5 : r = rG1; · subst h5; simp only [setR_same]
          simp only [setR_other _ _ h5]
          by_cases h6 : r = rFL; · subst h6; simp only [setR_same]
          simp only [setR_other _ _ h6, setR_other _ _ h0]
      rw [fin] at hrun
      exact (hrun.mono (by unfold cb; omega)).out (by simp [isTof]))
    -- H case
    (fun gs st t p hok => by
      let ρ := setR (setR (St st) rFL 1) rG3 t.val
      have hρc : Clean ρ := ((hStC st).setR _ (by decide) _).setR _ (by decide) _
      have hrun := ltIfEq_spec (w := w) B ltStepH ρ ρ p rem st.1 (cb B 200000 2)
        (E (Wc c) (stepBNG M Y S (.h t) st.2.1 0)) hρc
        (by simp (disch := decide) only [ρ, St, setR_other, setR_same])
        (by simp (disch := decide) only [ρ, St, setR_other, setR_same])
        (by omega) (by have hst_lt : st.1 < c.gates.length := Nat.lt_of_not_le (fun h => nomatch (hok.1.trans (List.drop_eq_nil_of_le h))); omega)
        (fun _ => by
          have hXt' : eXt.AllLe ρ B := by simp (disch := decide) only [eXt, Ex.AllLe, Ex.eval, ρ, setR_other, setR_same, hStY]; have := t.isLt; unfold M Mc at *; omega
          have hZt' : eZt.AllLe ρ B := by simp (disch := decide) only [eZt, Ex.AllLe, Ex.eval, ρ, setR_other, setR_same, hStY, hStM]; have := t.isLt; unfold M Mc at *; omega
          have hY' : eY.AllLe ρ B := by simp (disch := decide) only [eY, Ex.AllLe, ρ, setR_other, hStY]; omega
          have m1 := andM_spec (w := w) B eXt eZt eY sm_eXt sm_eZt sm_eY ρ p hρc hXt' hZt' hY'
            (by simp (disch := decide) only [eXt, eZt, eY, Ex.eval, ρ, setR_other, setR_same, hStY, hStM, hStW]; have := t.isLt; unfold M Mc at *; omega)
          have m2 := copyM_spec (w := w) B eXt eZt sm_eXt sm_eZt ρ p hρc hXt' hZt'
            (by simp (disch := decide) only [eXt, eZt, Ex.eval, ρ, setR_other, setR_same, hStY, hStM, hStW]; have := t.isLt; unfold M Mc at *; omega)
          have m3 := copyM_spec (w := w) B eZt eXt sm_eZt sm_eXt ρ p hρc hZt' hXt'
            (by simp (disch := decide) only [eXt, eZt, Ex.eval, ρ, setR_other, setR_same, hStY, hStM, hStW]; have := t.isLt; unfold M Mc at *; omega)
          rw [show ρ rW = Wc c by simp (disch := decide) only [ρ, setR_other, hStW]] at m1 m2 m3
          refine ((m1.seq (m2.seq (m3.seq m2))).mono (by unfold cb; omega)).out ?_
          simp (disch := decide) only [← E_append, stepBNG, eXt, eZt, eY, Ex.eval, ρ, setR_other, setR_same, hStY, hStM, List.append_assoc])
        (fun _ => rfl) (by simp (disch := decide) only [ρ, St, setR_other, setR_same])
      have fin : setR ρ rCur (st.1 + 1) =
          setR (setR (St (if st.1 = rem then nextBackSt (.h t) st else (st.1 + 1, st.2.1, st.2.2))) rFL 1) rG3 t.val := by
        have hst : (if st.1 = rem then nextBackSt (.h t) st else (st.1 + 1, st.2.1, st.2.2)) = (st.1 + 1, st.2.1, st.2.2) := by
          simp [nextBackSt, isTof]
        rw [hst]; funext r; by_cases hr : r = rCur
        · subst hr; simp (disch := decide) only [ρ, St, setR_same, setR_other]
        · simp only [ρ, St, setR_other _ _ hr]
          by_cases h1 : r = rG3; · subst h1; simp only [setR_same]
          simp only [setR_other _ _ h1]
          by_cases h2 : r = rFL; · subst h2; simp only [setR_same]
          simp only [setR_other _ _ h2, setR_other _ _ hr]
      rw [fin] at hrun
      exact (hrun.mono (by unfold cb; omega)).out (by simp [isTof]))
    c.gates (0, j, kk) (encodeHeader c.ancillas c.output.val) rfl hlen ⟨by simp, fun _ => ⟨rfl, rfl⟩⟩
  have hsf : scanFold (fun (a : QGate M) st => if st.1 = rem then nextBackSt a st else (st.1 + 1, st.2.1, st.2.2)) c.gates (0, j, kk) =
      if isTof c.gates[rem] then (c.gates.length, j + 1, kk / 4) else (c.gates.length, j, kk) := by
    have h := scanFold_ltBack (m := n + c.ancillas) rem c.gates 0 j kk
    simp only [Nat.zero_le, Nat.zero_add, true_and, hrem, ↓reduceDIte, Nat.sub_zero] at h
    exact h
  have hso : scanOut (fun (a : QGate M) st => if st.1 = rem then E (Wc c) (stepBNG M Y S a st.2.1 (if isTof a then st.2.2 % 4 else 0)) else [])
      (fun (a : QGate M) st => if st.1 = rem then nextBackSt a st else (st.1 + 1, st.2.1, st.2.2)) c.gates (0, j, kk) =
      E (Wc c) (stepBNG M Y S c.gates[rem] j (if isTof c.gates[rem] then kk % 4 else 0)) := by
    have h := scanOut_ltBack (m := n + c.ancillas) rem (fun a j0 k0 => E (Wc c) (stepBNG M Y S a j0 (if isTof a then k0 % 4 else 0))) c.gates 0 j kk
    simp only [Nat.zero_le, Nat.zero_add, true_and, hrem, ↓reduceDIte, Nat.sub_zero] at h
    exact h
  rw [hsf, hso] at hscan
  have hSt0eq : St (0, j, kk) = base := by
    simp only [St, base]
    exact setR_of_eq _ _ _ (by simp (disch := decide) only [setR_other]; exact BrBase_hi0 c k rCur (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  rw [hSt0eq] at hscan
  have hStFin : St (if isTof c.gates[rem] then (c.gates.length, j + 1, kk / 4) else (c.gates.length, j, kk)) =
      setR (setR (setR (setR (BrBase c k) rNG rem) rJ j') rKK kk') rCur c.gates.length := by
    cases htg : isTof c.gates[rem] <;> simp [St, j', kk', g, htg]
  rw [hStFin] at hscan
  exact (hscan.mono (cb_c (by omega))).out (by simp [g, s, M, Y, S, X])

private theorem toffoliCount_drop_succ {m : Nat} (gs : List (QGate m)) (i : Nat) (hi : i < gs.length) :
    toffoliCount (gs.drop i) = toffoliCount (gs.drop (i + 1)) + (if isTof gs[i] then 1 else 0) := by
  rw [List.drop_eq_getElem_cons hi]
  cases gs[i] <;> simp [toffoliCount, isTof]

private theorem backBNG_take_reverse_succ {M Y S : Nat} (gs : List (QGate M)) (rem j kk : Nat)
    (hrem : rem < gs.length) :
    backBNG M Y S (gs.take (rem + 1)).reverse j kk =
      stepBNG M Y S gs[rem] j (if isTof gs[rem] then kk % 4 else 0) ++
      backBNG M Y S (gs.take rem).reverse
        (if isTof gs[rem] then j + 1 else j)
        (if isTof gs[rem] then kk / 4 else kk) := by
  rw [List.take_succ_eq_append_getElem hrem, List.reverse_append, List.reverse_singleton,
      List.singleton_append]
  cases gs[rem] <;> simp [backBNG, isTof]

private theorem clifford_Ac_le_Ac {n : Nat} (c : QuantumCircuit n) :
    CliffordUniform.Ac c ≤ Ac c := by
  obtain ⟨_, hV, _, _, _, _, _, _, _, _, _, _⟩ := lt_bounds c
  have h1 : Qc c ≤ Vc c * Qc c := Nat.le_mul_of_pos_left _ hV
  unfold CliffordUniform.Ac Ac OUTc XEc Qc Rc Mc Nc
  unfold Qc Rc Mc Nc at h1
  omega

theorem ltBack_spec {n : Nat} (c : QuantumCircuit n) (B k : Nat)
    (hB : 100 * (n + Ac c) + 100 + (encodeQuantumCircuit c).length ≤ B)
    (hk : k < Vc c) (p : Nat) (hp : p ≤ (encodeQuantumCircuit c).length) :
    Runs (encodeQuantumCircuit c) ltBack (setR (BrBase c k) rKK k) p
      (setR (BrBase c k) rJ (Tc c)) (encodeQuantumCircuit c).length (cb B 210000 4)
      (E (Wc c) (backBNG (Mc c) (1 + k * Qc c + Nc c)
        (1 + k * Qc c + Nc c + 3 + 3 * Mc c + Tc c) c.gates.reverse 0 k)) := by
  let w := encodeQuantumCircuit c
  let M := Mc c
  let X := 1 + k * Qc c
  let Y := X + Nc c
  let S := Y + 3 + 3 * M + Tc c
  have hG : c.gates.length ≤ B := by
    have := CliffordUniform.length_le_encodeQuantumCircuit c; omega
  have hBc : 100 * (n + CliffordUniform.Ac c) + 100 + (encodeQuantumCircuit c).length ≤ B := by
    have := clifford_Ac_le_Ac c; omega
  have h0 : ∀ r : Rg, 15 ≤ r.val → r ≠ rS → r ≠ rY → r ≠ rX → r ≠ rC2 → r ≠ rI2 → BrBase c k r = 0 :=
    fun r hr h1 h2 h3 h4 h5 => BrBase_hi0 c k r hr h1 h2 h3 h4 h5
  let σ0 := setR (BrBase c k) rKK k
  have hc0 : Clean σ0 := (BrBase_clean c k).setR rKK (by decide) k
  have s0 := Runs.rewind (w := w) σ0 p
  have s1 := CliffordUniform.skipHdr_spec c B hBc σ0 hc0
    (by simp (disch := decide) only [σ0, setR_other]; exact h0 rC1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have s2 := ltCountGates_spec c B σ0 hB hc0
    (by simp (disch := decide) only [σ0, setR_other]; exact h0 rFL (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (by simp (disch := decide) only [σ0, setR_other]; exact h0 rG1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (by simp (disch := decide) only [σ0, setR_other]; exact h0 rG2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (by simp (disch := decide) only [σ0, setR_other]; exact h0 rG3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (by simp (disch := decide) only [σ0, setR_other]; exact h0 rNG (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  let Inv : Nat → Nat → Regs NR → Nat → Prop := fun rem a ρ q =>
    rem = a ∧ a ≤ c.gates.length ∧
    ρ = setR (setR (setR (BrBase c k) rNG a) rJ (toffoliCount (c.gates.drop a)))
          rKK (k / 4 ^ toffoliCount (c.gates.drop a)) ∧
    q = w.length
  let Out : Nat → List OutSym := fun a =>
    E (Wc c) (backBNG M Y S (c.gates.take a).reverse
      (toffoliCount (c.gates.drop a)) (k / 4 ^ toffoliCount (c.gates.drop a)))
  obtain ⟨a', ρ', q', ⟨ha'0, _, hρ', hq'⟩, hloop⟩ :=
    Runs.whileG (w := w) rNG ltBackBody (cb B 207000 3) Inv Out
      (fun a ρ q ⟨ha, _, hρ, _⟩ => by
        subst ha hρ
        exact ⟨by simp (disch := decide) only [setR_other, setR_same], by simp [Out, backBNG, E, encodeClassicalGates]⟩)
      (fun rem a ρ q ⟨ha, hle, hρ, hq⟩ => by
        subst ha hρ hq
        let j := toffoliCount (c.gates.drop (rem + 1))
        let kk := k / 4 ^ j
        let g := c.gates[rem]
        let j' := if isTof g then j + 1 else j
        let kk' := if isTof g then kk / 4 else kk
        have hj'_eq : j' = toffoliCount (c.gates.drop rem) := by
          have := toffoliCount_drop_succ c.gates rem (by omega)
          cases htg : isTof g <;> simp [j', j, g, htg, this]
        have hkk'_eq : kk' = k / 4 ^ toffoliCount (c.gates.drop rem) := by
          rw [← hj'_eq]
          cases htg : isTof g with
          | false => simp [kk', j', htg, kk]
          | true =>
            simp only [kk', j', htg, ↓reduceIte, kk]
            rw [Nat.div_div_eq_div_mul, Nat.pow_succ]
        have hTrem : toffoliCount (c.gates.drop rem) ≤ Tc c := by
          unfold Tc
          have htc : ∀ (l1 l2 : List (QGate (n + c.ancillas))),
              toffoliCount (l1 ++ l2) = toffoliCount l1 + toffoliCount l2 := by
            intro l1 l2; induction l1 with
            | nil => simp [toffoliCount]
            | cons x xs ih => cases x <;> simp [toffoliCount, ih] <;> omega
          have htot : toffoliCount c.gates = toffoliCount (c.gates.take rem) + toffoliCount (c.gates.drop rem) := by
            rw [← htc, List.take_append_drop]
          omega
        have hj_bound : j + (if isTof c.gates[rem] then 1 else 0) ≤ Tc c := by
          have := toffoliCount_drop_succ c.gates rem (by omega); omega
        have hkk_bound : kk ≤ Vc c := Nat.le_trans (Nat.div_le_self _ _) (Nat.le_of_lt hk)
        refine ⟨by simp (disch := decide) only [setR_other, setR_same]; omega,
          rem, setR (setR (setR (BrBase c k) rNG rem) rJ j') rKK kk', w.length,
          E (Wc c) (stepBNG M Y S g j (if isTof g then kk % 4 else 0)),
          ⟨rfl, by omega, by rw [hj'_eq, hkk'_eq], rfl⟩, ?_, ?_⟩
        · have d1 := Runs.dec (w := w) rNG
            (setR (setR (setR (BrBase c k) rNG (rem + 1)) rJ j) rKK kk) w.length
          have hdec_eq : setR (setR (setR (setR (BrBase c k) rNG (rem + 1)) rJ j) rKK kk) rNG
              (setR (setR (setR (BrBase c k) rNG (rem + 1)) rJ j) rKK kk rNG - 1) =
              setR (setR (setR (BrBase c k) rNG rem) rJ j) rKK kk := by
            simp (disch := decide) only [setR_other, setR_same, Nat.add_sub_cancel]
            funext r
            by_cases h1 : r = rNG; · subst h1; simp (disch := decide) only [setR_same, setR_other]
            by_cases h2 : r = rKK; · subst h2; simp (disch := decide) only [setR_same, setR_other]
            by_cases h3 : r = rJ; · subst h3; simp (disch := decide) only [setR_same, setR_other]
            simp only [setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3]
          rw [hdec_eq] at d1
          let ρ1 := setR (setR (setR (BrBase c k) rNG rem) rJ j) rKK kk
          have hc1 : Clean ρ1 := (((BrBase_clean c k).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _
          have d2 := Runs.rewind (w := w) ρ1 w.length
          have d3 := CliffordUniform.skipHdr_spec c B hBc ρ1 hc1
            (by simp (disch := decide) only [ρ1, setR_other]; exact h0 rC1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          have d4 := ltBackScan_spec c B k rem j kk hB hk (by omega) hj_bound hkk_bound
          have d5 := clear_spec (w := w) rCur
            (setR (setR (setR (setR (BrBase c k) rNG rem) rJ j') rKK kk') rCur c.gates.length) w.length
          rw [setR_same, setR_setR] at d5
          have hfin5 : setR (setR (setR (setR (BrBase c k) rNG rem) rJ j') rKK kk') rCur 0 =
              setR (setR (setR (BrBase c k) rNG rem) rJ j') rKK kk' :=
            setR_of_eq _ _ _ (by simp (disch := decide) only [setR_other]; exact h0 rCur (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          rw [hfin5] at d5
          refine ((d1.seq (d2.seq (d3.seq (d4.seq d5)))).mono ?_).out (by simp [M, Y, S, X, g])
          have ha1 : w.length + 2 ≤ cb B 3 3 :=
            Nat.le_trans (by omega) (Nat.le_trans (cb_lin (B := B) (v := w.length) 1 2 (by unfold w; omega)) (cb_d (by omega)))
          have ha2 : 6 * c.gates.length + 2 ≤ cb B 8 3 :=
            Nat.le_trans (cb_lin (B := B) 6 2 hG) (cb_d (by omega))
          have ha3 : cb B 500 2 ≤ cb B 500 3 := cb_d (by omega)
          have ha4 : 2 ≤ cb B 2 3 := le_cb B 2 3
          unfold cb at ha1 ha2 ha3 ha4 ⊢; omega
        · simp only [Out]
          rw [← E_append, ← hkk'_eq, ← hj'_eq]
          have hstep := backBNG_take_reverse_succ (M := n + c.ancillas) (Y := Y) (S := S) c.gates rem j kk (by omega)
          exact congrArg (E (Wc c)) hstep)
      c.gates.length c.gates.length
      (setR (setR (setR (BrBase c k) rNG c.gates.length) rJ (toffoliCount (c.gates.drop c.gates.length)))
        rKK (k / 4 ^ toffoliCount (c.gates.drop c.gates.length)))
      w.length ⟨rfl, Nat.le_refl _, rfl, rfl⟩
  subst ha'0 hρ' hq'
  have hinit_eq : setR (setR (setR (BrBase c k) rNG c.gates.length) rJ (toffoliCount (c.gates.drop c.gates.length)))
      rKK (k / 4 ^ toffoliCount (c.gates.drop c.gates.length)) = setR σ0 rNG c.gates.length := by
    simp only [List.drop_length, toffoliCount, Nat.pow_zero, Nat.div_one, σ0]
    funext r
    by_cases h1 : r = rNG; · subst h1; simp (disch := decide) only [setR_same, setR_other]
    by_cases h2 : r = rKK; · subst h2; simp (disch := decide) only [setR_same, setR_other]
    by_cases h3 : r = rJ
    · subst h3; simp (disch := decide) only [setR_same, setR_other]
      exact (h0 rJ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).symm
    simp only [setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3]
  rw [hinit_eq] at hloop
  have hfin_eq : setR (setR (setR (BrBase c k) rNG 0) rJ (toffoliCount (c.gates.drop 0)))
      rKK (k / 4 ^ toffoliCount (c.gates.drop 0)) = setR (BrBase c k) rJ (Tc c) := by
    simp only [List.drop_zero]
    have hdiv0 : k / 4 ^ toffoliCount c.gates = 0 := by
      have hv : 4 ^ toffoliCount c.gates = Vc c := (Vc_eq c).symm
      rw [hv]; exact Nat.div_eq_of_lt hk
    rw [hdiv0]
    funext r
    by_cases h1 : r = rJ; · subst h1; simp (disch := decide) only [setR_same, setR_other]; rfl
    by_cases h2 : r = rKK
    · subst h2; simp (disch := decide) only [setR_same, setR_other]
      exact (h0 rKK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).symm
    by_cases h3 : r = rNG
    · subst h3; simp (disch := decide) only [setR_same, setR_other]
      exact (h0 rNG (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).symm
    simp only [setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3]
  rw [hfin_eq] at hloop
  refine ((s0.seq (s1.seq (s2.seq hloop))).mono ?_).out ?_
  · have hlp := cb_loop (B := B) (m := c.gates.length) 207000 3 hG
    simp only [Nat.reduceAdd] at hlp
    have hrew : p + 2 ≤ cb B 3 4 :=
      Nat.le_trans (show p + 2 ≤ 1 * w.length + 2 by unfold w; omega) (Nat.le_trans (cb_lin (B := B) (v := w.length) 1 2 (by unfold w; omega)) (cb_d (by omega)))
    have ha1 : cb B 500 2 ≤ cb B 500 4 := cb_d (by omega)
    have ha2 : cb B 901 3 ≤ cb B 901 4 := cb_d (by omega)
    unfold cb at hlp hrew ha1 ha2 ⊢; omega
  · simp only [Out, List.take_length, List.drop_length, toffoliCount, Nat.pow_zero, Nat.div_one,
      List.nil_append, M, Y, S, X]

/-! ## 10. Per-branch stages (ltDot, ltNox, ltCtrl, ltCells), ltBranchStage, ltOutStage -/

theorem ltDot_spec {n : Nat} (c : QuantumCircuit n) (B k : Nat)
    (hB : 100 * (n + Ac c) + 100 + (encodeQuantumCircuit c).length ≤ B)
    (hk : k < Vc c) (p : Nat) :
    Runs (encodeQuantumCircuit c) ltDot (BrBase c k) p (BrBase c k) p (cb B 6500 3)
      (E (Wc c) ((List.range n).flatMap (fun i =>
        andG (1 + k * Qc c + Nc c + 1 + Mc c + c.ancillas + i) (Ac c + i) (1 + k * Qc c + Nc c)))) := by
  let w := encodeQuantumCircuit c
  let X := 1 + k * Qc c
  let Y := X + Nc c
  obtain ⟨_, _, hMA, _, _, _, _, _, _, _, _, _⟩ := lt_bounds c
  have hYW : Y + 1 + 3 * Mc c + Tc c + 14 ≤ Wc c := by
    have h1 : (k + 1) * Qc c ≤ Vc c * Qc c := Nat.mul_le_mul_right (Qc c) hk
    simp only [Y, X, Wc, Ac, OUTc, XEc, Qc, Rc, Mc, Nat.succ_mul] at h1 ⊢; omega
  have h := loopE_spec (w := w) B rI3 rC3 (by decide) (by decide) (by decide)
    (.reg rN) (by decide) (andM eDotZ eDotX eY) (BrBase c k) p (BrBase_clean c k)
    (BrBase_hi0 c k rI3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (BrBase_hi0 c k rC3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (by simp only [Ex.AllLe, BrBase_val_lt c k rN (by decide), LTG_N]; omega)
    6000 2 (by decide)
    (fun i => E (Wc c) (andG (Y + 1 + Mc c + c.ancillas + i) (Ac c + i) Y))
    (fun i hi => by
      simp only [Ex.eval, BrBase_val_lt c k rN (by decide), LTG_N] at hi
      let ρ := setR (setR (BrBase c k) rI3 i) rC3 (n - i)
      have hρc : Clean ρ := ((BrBase_clean c k).setR _ (by decide) _).setR _ (by decide) _
      have hY' : ρ rY = Y := by dsimp only [ρ, BrBase, Y, X]; simp (disch := decide) only [setR_other, setR_same]
      have hM' : ρ rM = Mc c := by simp (disch := decide) only [ρ, setR_other, BrBase_val_lt c k rM (by decide), LTG_M]
      have hANC' : ρ rANC = c.ancillas := by simp (disch := decide) only [ρ, setR_other, BrBase_val_lt c k rANC (by decide), LTG_ANC]
      have hA' : ρ rA = Ac c := by simp (disch := decide) only [ρ, setR_other, BrBase_val_lt c k rA (by decide), LTG_A]
      have hW' : ρ rW = Wc c := by simp (disch := decide) only [ρ, setR_other, BrBase_val_lt c k rW (by decide), LTG_W]
      have hI3' : ρ rI3 = i := by simp (disch := decide) only [ρ, setR_other, setR_same]
      have hm := andM_spec (w := w) B eDotZ eDotX eY sm_eDotZ sm_eDotX sm_eY ρ p hρc
        (by simp only [eDotZ, Ex.AllLe, Ex.eval, hY', hM', hANC', hI3']; unfold Wc Mc at *; omega)
        (by simp only [eDotX, Ex.AllLe, Ex.eval, hA', hI3']; omega)
        (by simp only [eY, Ex.AllLe, hY']; unfold Wc at *; omega)
        (by simp only [eDotZ, eDotX, eY, Ex.eval, hY', hM', hANC', hA', hI3', hW']; unfold Wc Mc at *; omega)
      rw [hW'] at hm
      exact hm.out (by simp only [eDotZ, eDotX, eY, Ex.eval, hY', hM', hANC', hA', hI3']))
  simp only [Ex.eval, BrBase_val_lt c k rN (by decide), LTG_N] at h
  exact (h.mono (cb_c (by decide))).out (by simp [E_flatMap, Y, X])

theorem ltNox_spec {n : Nat} (c : QuantumCircuit n) (B k : Nat)
    (hB : 100 * (n + Ac c) + 100 + (encodeQuantumCircuit c).length ≤ B)
    (hk : k < Vc c) (p : Nat) :
    Runs (encodeQuantumCircuit c) ltNox (BrBase c k) p (BrBase c k) p (cb B 16000 3)
      (E (Wc c) (notG (1 + k * Qc c + Nc c + 1 + 2 * Mc c) ++
        (List.range (Mc c)).flatMap (fun i =>
          notG (1 + k * Qc c + Nc c + 1 + i) ++
          andG (1 + k * Qc c + Nc c + 1 + 2 * Mc c + i) (1 + k * Qc c + Nc c + 1 + i)
            (1 + k * Qc c + Nc c + 1 + 2 * Mc c + i + 1) ++
          notG (1 + k * Qc c + Nc c + 1 + i)))) := by
  let w := encodeQuantumCircuit c
  let M := Mc c
  let X := 1 + k * Qc c
  let Y := X + Nc c
  obtain ⟨_, _, hMA, _, _, _, _, _, _, _, _, _⟩ := lt_bounds c
  have hYW : Y + 1 + 3 * M + Tc c + 14 ≤ Wc c := by
    have h1 : (k + 1) * Qc c ≤ Vc c * Qc c := Nat.mul_le_mul_right (Qc c) hk
    simp only [Y, X, M, Wc, Ac, OUTc, XEc, Qc, Rc, Nat.succ_mul] at h1 ⊢; omega
  have h4W : 4 * Wc c + 10 ≤ B := by unfold Wc; omega
  have hY0 : BrBase c k rY = Y := by dsimp only [BrBase, Y, X]; simp (disch := decide) only [setR_other, setR_same]
  have hM0 : BrBase c k rM = M := by rw [BrBase_val_lt c k rM (by decide), LTG_M]
  have hW0 : BrBase c k rW = Wc c := by rw [BrBase_val_lt c k rW (by decide), LTG_W]
  have s0 := notM_spec (w := w) B eNox0 sm_eNox0 (BrBase c k) p (BrBase_clean c k)
    (by simp only [eNox0, Ex.AllLe, Ex.eval, hY0, hM0]; unfold Wc at *; omega)
    (by simp only [eNox0, Ex.eval, hY0, hM0, hW0]; omega)
  rw [hW0] at s0
  have s1 := loopE_spec (w := w) B rI3 rC3 (by decide) (by decide) (by decide)
    (.reg rM) (by decide) (.seq (notM eXi) (.seq (andM eNoxI eXi eNoxI1) (notM eXi)))
    (BrBase c k) p (BrBase_clean c k)
    (BrBase_hi0 c k rI3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (BrBase_hi0 c k rC3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (by simp only [Ex.AllLe, hM0]; omega)
    12000 2 (by decide)
    (fun i => E (Wc c) (notG (Y + 1 + i) ++
      andG (Y + 1 + 2 * M + i) (Y + 1 + i) (Y + 1 + 2 * M + i + 1) ++ notG (Y + 1 + i)))
    (fun i hi => by
      simp only [Ex.eval, hM0] at hi
      let ρ := setR (setR (BrBase c k) rI3 i) rC3 (M - i)
      have hρc : Clean ρ := ((BrBase_clean c k).setR _ (by decide) _).setR _ (by decide) _
      have hY' : ρ rY = Y := by simp (disch := decide) only [ρ, setR_other, hY0]
      have hM' : ρ rM = M := by simp (disch := decide) only [ρ, setR_other, hM0]
      have hW' : ρ rW = Wc c := by simp (disch := decide) only [ρ, setR_other, hW0]
      have hI3' : ρ rI3 = i := by simp (disch := decide) only [ρ, setR_other, setR_same]
      have hXi' : eXi.AllLe ρ B := by simp only [eXi, Ex.AllLe, Ex.eval, hY', hI3']; unfold Wc at *; omega
      have hNoxI' : eNoxI.AllLe ρ B := by simp only [eNoxI, eNox0, Ex.AllLe, Ex.eval, hY', hM', hI3']; unfold Wc at *; omega
      have hNoxI1' : eNoxI1.AllLe ρ B := by simp only [eNoxI1, eNoxI, eNox0, Ex.AllLe, Ex.eval, hY', hM', hI3']; unfold Wc at *; omega
      have m1 := notM_spec (w := w) B eXi sm_eXi ρ p hρc hXi'
        (by simp only [eXi, Ex.eval, hY', hI3', hW']; omega)
      have m2 := andM_spec (w := w) B eNoxI eXi eNoxI1 sm_eNoxI sm_eXi sm_eNoxI1 ρ p hρc hNoxI' hXi' hNoxI1'
        (by simp only [eNoxI, eNoxI1, eNox0, eXi, Ex.eval, hY', hM', hI3', hW']; omega)
      rw [hW'] at m1 m2
      refine ((m1.seq (m2.seq m1)).mono (by unfold cb; omega)).out ?_
      simp only [← E_append, eXi, eNoxI, eNoxI1, eNox0, Ex.eval, hY', hM', hI3', List.append_assoc])
  simp only [Ex.eval, hM0] at s1
  refine ((s0.seq s1).mono ?_).out ?_
  · have h1 : cb B 3000 2 ≤ cb B 3000 3 := cb_d (by omega)
    have h2 : cb B (12000 + (Ex.reg (k := NR) rM).cc + 40) (2 + 1) ≤ cb B 12100 3 := cb_c (by decide)
    unfold cb at h1 h2 ⊢; omega
  · rw [← E_flatMap, ← E_append]; simp only [eNox0, Ex.eval, hY0, hM0, M, Y, X]

theorem ltCtrl_spec {n : Nat} (c : QuantumCircuit n) (B k : Nat)
    (hB : 100 * (n + Ac c) + 100 + (encodeQuantumCircuit c).length ≤ B)
    (hk : k < Vc c) (p : Nat) :
    let X := 1 + k * Qc c
    let Y := X + Nc c
    let S := Y + 3 + 3 * Mc c + Tc c
    Runs (encodeQuantumCircuit c) ltCtrl (BrBase c k) p (BrBase c k) p (cb B 45000 2)
      (E (Wc c) (andG (Y + 2 + 3 * Mc c + Tc c) (Y + 1 + 3 * Mc c) (S + 6) ++
        copyG Y (S + 7) ++ notG (S + 7) ++
        andG (S + 6) (S + 7) (S + 8) ++
        copyG (S + 6) (S + 9) ++ copyG (S + 8) (S + 9) ++
        copyG (S + 6) (S + 10) ++ notG (S + 10))) := by
  intro X Y S
  let w := encodeQuantumCircuit c
  let M := Mc c
  have hSW : S + 11 ≤ Wc c := by
    have h1 : (k + 1) * Qc c ≤ Vc c * Qc c := Nat.mul_le_mul_right (Qc c) hk
    simp only [S, Y, X, Wc, Ac, OUTc, XEc, Qc, Rc, Nat.succ_mul] at h1 ⊢; omega
  have h4W : 4 * Wc c + 10 ≤ B := by unfold Wc; omega
  have hY0 : BrBase c k rY = Y := by dsimp only [BrBase, Y, X]; simp (disch := decide) only [setR_other, setR_same]
  have hS0 : BrBase c k rS = S := by dsimp only [BrBase, S, Y, X, M]; simp only [setR_same]
  have hM0 : BrBase c k rM = M := by rw [BrBase_val_lt c k rM (by decide), LTG_M]
  have hH0 : BrBase c k rH = Tc c := by rw [BrBase_val_lt c k rH (by decide), LTG_H]
  have hW0 : BrBase c k rW = Wc c := by rw [BrBase_val_lt c k rW (by decide), LTG_W]
  have hc0 : Clean (BrBase c k) := BrBase_clean c k
  have hActT : eActT.AllLe (BrBase c k) B := by simp only [eActT, Ex.AllLe, Ex.eval, hY0, hM0, hH0]; unfold S Wc at *; omega
  have hNoxM : eNoxM.AllLe (BrBase c k) B := by simp only [eNoxM, Ex.AllLe, Ex.eval, hY0, hM0]; unfold S Wc at *; omega
  have hY' : eY.AllLe (BrBase c k) B := by simp only [eY, Ex.AllLe, hY0]; unfold S Wc at *; omega
  have hS6 : eS6.AllLe (BrBase c k) B := by simp only [eS6, Ex.AllLe, Ex.eval, hS0]; unfold Wc at *; omega
  have hS7 : eS7.AllLe (BrBase c k) B := by simp only [eS7, Ex.AllLe, Ex.eval, hS0]; unfold Wc at *; omega
  have hS8 : eS8.AllLe (BrBase c k) B := by simp only [eS8, Ex.AllLe, Ex.eval, hS0]; unfold Wc at *; omega
  have hS9 : eS9.AllLe (BrBase c k) B := by simp only [eS9, Ex.AllLe, Ex.eval, hS0]; unfold Wc at *; omega
  have hS10 : eS10.AllLe (BrBase c k) B := by simp only [eS10, Ex.AllLe, Ex.eval, hS0]; unfold Wc at *; omega
  have m1 := andM_spec (w := w) B eActT eNoxM eS6 sm_eActT sm_eNoxM sm_eS6 (BrBase c k) p hc0 hActT hNoxM hS6
    (by simp only [eActT, eNoxM, eS6, Ex.eval, hY0, hM0, hH0, hS0, hW0]; unfold S at *; omega)
  have m2 := copyM_spec (w := w) B eY eS7 sm_eY sm_eS7 (BrBase c k) p hc0 hY' hS7
    (by simp only [eY, eS7, Ex.eval, hY0, hS0, hW0]; unfold S at *; omega)
  have m3 := notM_spec (w := w) B eS7 sm_eS7 (BrBase c k) p hc0 hS7
    (by simp only [eS7, Ex.eval, hS0, hW0]; omega)
  have m4 := andM_spec (w := w) B eS6 eS7 eS8 sm_eS6 sm_eS7 sm_eS8 (BrBase c k) p hc0 hS6 hS7 hS8
    (by simp only [eS6, eS7, eS8, Ex.eval, hS0, hW0]; omega)
  have m5 := copyM_spec (w := w) B eS6 eS9 sm_eS6 sm_eS9 (BrBase c k) p hc0 hS6 hS9
    (by simp only [eS6, eS9, Ex.eval, hS0, hW0]; omega)
  have m6 := copyM_spec (w := w) B eS8 eS9 sm_eS8 sm_eS9 (BrBase c k) p hc0 hS8 hS9
    (by simp only [eS8, eS9, Ex.eval, hS0, hW0]; omega)
  have m7 := copyM_spec (w := w) B eS6 eS10 sm_eS6 sm_eS10 (BrBase c k) p hc0 hS6 hS10
    (by simp only [eS6, eS10, Ex.eval, hS0, hW0]; omega)
  have m8 := notM_spec (w := w) B eS10 sm_eS10 (BrBase c k) p hc0 hS10
    (by simp only [eS10, Ex.eval, hS0, hW0]; omega)
  rw [hW0] at m1 m2 m3 m4 m5 m6 m7 m8
  refine ((m1.seq (m2.seq (m3.seq (m4.seq (m5.seq (m6.seq (m7.seq m8))))))).mono (by unfold cb; omega)).out ?_
  simp only [← E_append, eActT, eNoxM, eY, eS6, eS7, eS8, eS9, eS10, Ex.eval, hY0, hS0, hM0, hH0, M, List.append_assoc]

theorem ltCells_spec {n : Nat} (c : QuantumCircuit n) (B k : Nat)
    (hB : 100 * (n + Ac c) + 100 + (encodeQuantumCircuit c).length ≤ B)
    (hk : k < Vc c) (p : Nat) :
    let X := 1 + k * Qc c
    let Y := X + Nc c
    let S := Y + 3 + 3 * Mc c + Tc c
    Runs (encodeQuantumCircuit c) ltCells (BrBase c k) p (BrBase c k) p (cb B 22000 3)
      (E (Wc c) ((List.range (Nc c)).flatMap (cellGates (Nc c) X (Qc c) (S + 7)))) := by
  intro X Y S
  let w := encodeQuantumCircuit c
  obtain ⟨_, _, _, _, _, _, _, hNA, _, _, _, _⟩ := lt_bounds c
  have hSW : S + 11 ≤ Wc c := by
    have h1 : (k + 1) * Qc c ≤ Vc c * Qc c := Nat.mul_le_mul_right (Qc c) hk
    simp only [S, Y, X, Wc, Ac, OUTc, XEc, Qc, Rc, Nat.succ_mul] at h1 ⊢; omega
  have hXQW : X + Qc c + Nc c ≤ Wc c := by
    have h1 : (k + 1) * Qc c ≤ Vc c * Qc c := Nat.mul_le_mul_right (Qc c) hk
    simp only [X, Wc, Ac, OUTc, XEc, Nat.succ_mul] at h1 ⊢; omega
  have h4W : 4 * Wc c + 10 ≤ B := by unfold Wc; omega
  have hX0 : BrBase c k rX = X := by dsimp only [BrBase, X]; simp (disch := decide) only [setR_other, setR_same]
  have hS0 : BrBase c k rS = S := by dsimp only [BrBase, S, Y, X]; simp only [setR_same]
  have hQ0 : BrBase c k rQ = Qc c := by rw [BrBase_val_lt c k rQ (by decide), LTG_Q]
  have hNN0 : BrBase c k rNN = Nc c := by rw [BrBase_val_lt c k rNN (by decide), LTG_NN]
  have hW0 : BrBase c k rW = Wc c := by rw [BrBase_val_lt c k rW (by decide), LTG_W]
  have h := loopE_spec (w := w) B rI3 rC3 (by decide) (by decide) (by decide)
    (.reg rNN) (by decide) ltSegC (BrBase c k) p (BrBase_clean c k)
    (BrBase_hi0 c k rI3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (BrBase_hi0 c k rC3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (by simp only [Ex.AllLe, hNN0]; omega)
    21000 2 (by decide)
    (fun i => E (Wc c) (cellGates (Nc c) X (Qc c) (S + 7) i))
    (fun i hi => by
      simp only [Ex.eval, hNN0] at hi
      let ρ := setR (setR (BrBase c k) rI3 i) rC3 (Nc c - i)
      have hρc : Clean ρ := ((BrBase_clean c k).setR _ (by decide) _).setR _ (by decide) _
      have hX' : ρ rX = X := by simp (disch := decide) only [ρ, setR_other, hX0]
      have hS' : ρ rS = S := by simp (disch := decide) only [ρ, setR_other, hS0]
      have hQ' : ρ rQ = Qc c := by simp (disch := decide) only [ρ, setR_other, hQ0]
      have hNN' : ρ rNN = Nc c := by simp (disch := decide) only [ρ, setR_other, hNN0]
      have hW' : ρ rW = Wc c := by simp (disch := decide) only [ρ, setR_other, hW0]
      have hI3' : ρ rI3 = i := by simp (disch := decide) only [ρ, setR_other, setR_same]
      have hS8 : eS8.AllLe ρ B := by simp only [eS8, Ex.AllLe, Ex.eval, hS']; unfold Wc at *; omega
      have hS9 : eS9.AllLe ρ B := by simp only [eS9, Ex.AllLe, Ex.eval, hS']; unfold Wc at *; omega
      have hS10 : eS10.AllLe ρ B := by simp only [eS10, Ex.AllLe, Ex.eval, hS']; unfold Wc at *; omega
      have hXQ : eCellXQ.AllLe ρ B := by simp only [eCellXQ, Ex.AllLe, Ex.eval, hX', hQ', hI3']; unfold Wc at *; omega
      have hXm1 : eCellXm1.AllLe ρ B := by simp only [eCellXm1, Ex.AllLe, Ex.eval, hX', hI3']; unfold Wc at *; omega
      have hXp1 : eCellXp1.AllLe ρ B := by simp only [eCellXp1, Ex.AllLe, Ex.eval, hX', hI3']; unfold Wc at *; omega
      have hXc : eCellX.AllLe ρ B := by simp only [eCellX, Ex.AllLe, Ex.eval, hX', hI3']; unfold Wc at *; omega
      have m1 : Runs w (ifE (.reg rI3) .skip (andM eS8 eCellXm1 eCellXQ)) ρ p ρ p (cb B 6600 2)
          (E (Wc c) (if 0 < i then andG (S + 8) (X + i - 1) (X + Qc c + i) else [])) := by
        refine (ifE_clean (w := w) B (.reg rI3) (by decide) (by decide) (by decide)
          .skip (andM eS8 eCellXm1 eCellXQ) ρ ρ p p (cb B 6000 2) _ hρc
          (by simp only [Ex.AllLe, hI3']; omega)
          (fun h0 => by
            simp only [Ex.eval, hI3'] at h0
            exact ((Runs.skip ρ p).mono (Nat.zero_le _)).out (by simp [h0, E, encodeClassicalGates]))
          (fun hnz => by
            simp only [Ex.eval, hI3'] at hnz
            have hpos : 0 < i := Nat.pos_of_ne_zero hnz
            have hm := andM_spec (w := w) B eS8 eCellXm1 eCellXQ sm_eS8 sm_eCellXm1 sm_eCellXQ ρ p hρc hS8 hXm1 hXQ
              (by simp only [eS8, eCellXm1, eCellXQ, Ex.eval, hS', hX', hQ', hI3', hW']; omega)
            rw [hW'] at hm
            exact hm.out (by simp only [hpos, ↓reduceIte, eS8, eCellXm1, eCellXQ, Ex.eval, hS', hX', hQ', hI3']))).mono (by unfold cb; omega)
      have m2 : Runs w (ifE eCellNi1 .skip (andM eS9 eCellXp1 eCellXQ)) ρ p ρ p (cb B 6600 2)
          (E (Wc c) (if i + 1 < Nc c then andG (S + 9) (X + i + 1) (X + Qc c + i) else [])) := by
        refine (ifE_clean (w := w) B eCellNi1 (by decide) (by decide) (by decide)
          .skip (andM eS9 eCellXp1 eCellXQ) ρ ρ p p (cb B 6000 2) _ hρc
          (by simp only [eCellNi1, Ex.AllLe, Ex.eval, hNN', hI3']; omega)
          (fun h0 => by
            simp only [eCellNi1, Ex.eval, hNN', hI3'] at h0
            have hge : ¬ (i + 1 < Nc c) := by omega
            exact ((Runs.skip ρ p).mono (Nat.zero_le _)).out (by simp [hge, E, encodeClassicalGates]))
          (fun hnz => by
            simp only [eCellNi1, Ex.eval, hNN', hI3'] at hnz
            have hlt : i + 1 < Nc c := by omega
            have hm := andM_spec (w := w) B eS9 eCellXp1 eCellXQ sm_eS9 sm_eCellXp1 sm_eCellXQ ρ p hρc hS9 hXp1 hXQ
              (by simp only [eS9, eCellXp1, eCellXQ, Ex.eval, hS', hX', hQ', hI3', hW']; omega)
            rw [hW'] at hm
            exact hm.out (by simp only [hlt, ↓reduceIte, eS9, eCellXp1, eCellXQ, Ex.eval, hS', hX', hQ', hI3']))).mono (by unfold cb; omega)
      have m3 := andM_spec (w := w) B eS10 eCellX eCellXQ sm_eS10 sm_eCellX sm_eCellXQ ρ p hρc hS10 hXc hXQ
        (by simp only [eS10, eCellX, eCellXQ, Ex.eval, hS', hX', hQ', hI3', hW']; omega)
      rw [hW'] at m3
      refine ((m1.seq (m2.seq m3)).mono (by unfold cb; omega)).out ?_
      simp only [← E_append, cellGates, eS10, eCellX, eCellXQ, Ex.eval, hS', hX', hQ', hI3', List.append_assoc])
  simp only [Ex.eval, hNN0] at h
  exact (h.mono (cb_c (by decide))).out (by simp [E_flatMap])

private theorem ltBranchPost_spec {n : Nat} (c : QuantumCircuit n) (B k : Nat)
    (hB : 100 * (n + Ac c) + 100 + (encodeQuantumCircuit c).length ≤ B)
    (hk : k < Vc c) :
    let w := encodeQuantumCircuit c
    let σ0 := setR (setR (LTG c) rI2 k) rC2 (Vc c - k)
    let X := 1 + k * Qc c
    let Y := X + Nc c
    let S := Y + 3 + 3 * Mc c + Tc c
    Runs w (.seq (clear rJ) (.seq ltDot (.seq ltNox (.seq ltCtrl (.seq ltCells
      (.seq (clear rS) (.seq (clear rY) (clear rX))))))))
      (setR (BrBase c k) rJ (Tc c)) w.length σ0 w.length (cb B 95000 4)
      (E (Wc c) (
        (List.range n).flatMap (fun i => andG (Y + 1 + Mc c + c.ancillas + i) (Ac c + i) Y) ++
        notG (Y + 1 + 2 * Mc c) ++
        (List.range (Mc c)).flatMap (fun i =>
          notG (Y + 1 + i) ++
          andG (Y + 1 + 2 * Mc c + i) (Y + 1 + i) (Y + 1 + 2 * Mc c + i + 1) ++
          notG (Y + 1 + i)) ++
        andG (Y + 2 + 3 * Mc c + Tc c) (Y + 1 + 3 * Mc c) (S + 6) ++
        copyG Y (S + 7) ++ notG (S + 7) ++
        andG (S + 6) (S + 7) (S + 8) ++
        copyG (S + 6) (S + 9) ++ copyG (S + 8) (S + 9) ++
        copyG (S + 6) (S + 10) ++ notG (S + 10) ++
        (List.range (Nc c)).flatMap (cellGates (Nc c) X (Qc c) (S + 7)))) := by
  intro w σ0 X Y S
  have h4W : 4 * Wc c + 10 ≤ B := by unfold Wc; omega
  have hSW : S + 11 ≤ Wc c := by
    have h1 : (k + 1) * Qc c ≤ Vc c * Qc c := Nat.mul_le_mul_right (Qc c) hk
    simp only [S, Y, X, Wc, Ac, OUTc, XEc, Qc, Rc, Nat.succ_mul] at h1 ⊢; omega
  have hXleB : X ≤ B := by omega
  have hYleB : Y ≤ B := by omega
  have hSleB : S ≤ B := by omega
  let σ1 := setR σ0 rX X
  let σ2 := setR σ1 rY Y
  have s8 := clear_spec (w := w) rJ (setR (BrBase c k) rJ (Tc c)) w.length
  rw [setR_same, setR_setR, setR_of_eq _ _ _ (BrBase_hi0 c k rJ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))] at s8
  have s9 := ltDot_spec c B k hB hk w.length
  have s10 := ltNox_spec c B k hB hk w.length
  have s11 := ltCtrl_spec c B k hB hk w.length
  have s12 := ltCells_spec c B k hB hk w.length
  have s13 := clear_spec (w := w) rS (BrBase c k) w.length
  have hS_val : BrBase c k rS = S := by dsimp only [BrBase, S, Y, X]; simp only [setR_same]
  rw [hS_val] at s13
  have h13_eq : setR (BrBase c k) rS 0 = σ2 := by
    dsimp only [BrBase, σ2, σ1, σ0, S, Y, X]
    rw [setR_setR]
    exact setR_of_eq _ _ _ (by simp (disch := decide) only [setR_other]; exact LTG_hi c rS (by decide))
  rw [h13_eq] at s13
  have s14 := clear_spec (w := w) rY σ2 w.length
  have hY_val : σ2 rY = Y := by simp only [σ2, setR_same]
  rw [hY_val] at s14
  have h14_eq : setR σ2 rY 0 = σ1 := by
    dsimp only [σ2, σ1, σ0]
    rw [setR_setR]
    exact setR_of_eq _ _ _ (by simp (disch := decide) only [setR_other]; exact LTG_hi c rY (by decide))
  rw [h14_eq] at s14
  have s15 := clear_spec (w := w) rX σ1 w.length
  have hX_val : σ1 rX = X := by simp only [σ1, setR_same]
  rw [hX_val] at s15
  have h15_eq : setR σ1 rX 0 = σ0 := by
    dsimp only [σ1, σ0]
    rw [setR_setR]
    exact setR_of_eq _ _ _ (by simp (disch := decide) only [setR_other]; exact LTG_hi c rX (by decide))
  rw [h15_eq] at s15
  refine ((s8.seq (s9.seq (s10.seq (s11.seq (s12.seq (s13.seq (s14.seq s15))))))).mono ?_).out ?_
  · have hTleB : Tc c ≤ B := by
      have := CliffordUniform.length_le_encodeQuantumCircuit c
      have := (lt_bounds c).2.2.2.2.2.2.2.2.2.2.2; omega
    have c3 : cb B 6500 3 ≤ cb B 6500 4 := cb_d (by omega)
    have c4 : cb B 16000 3 ≤ cb B 16000 4 := cb_d (by omega)
    have c5 : cb B 45000 2 ≤ cb B 45000 4 := cb_d (by omega)
    have c6 : cb B 22000 3 ≤ cb B 22000 4 := cb_d (by omega)
    have c7 : 6 * Tc c + 2 ≤ cb B 8 4 := Nat.le_trans (cb_lin (B := B) 6 2 hTleB) (cb_d (by omega))
    have c8 : 6 * S + 2 ≤ cb B 8 4 := Nat.le_trans (cb_lin (B := B) 6 2 hSleB) (cb_d (by omega))
    have c9 : 6 * Y + 2 ≤ cb B 8 4 := Nat.le_trans (cb_lin (B := B) 6 2 hYleB) (cb_d (by omega))
    have c10 : 6 * X + 2 ≤ cb B 8 4 := Nat.le_trans (cb_lin (B := B) 6 2 hXleB) (cb_d (by omega))
    unfold cb at c3 c4 c5 c6 c7 c8 c9 c10 ⊢; omega
  · simp only [List.nil_append, List.append_nil, ← E_append, List.append_assoc, Y, S, X]

theorem ltBranchBody_spec {n : Nat} (c : QuantumCircuit n) (B k : Nat)
    (hB : 100 * (n + Ac c) + 100 + (encodeQuantumCircuit c).length ≤ B)
    (hk : k < Vc c) :
    let w := encodeQuantumCircuit c
    let σ0 := setR (setR (LTG c) rI2 k) rC2 (Vc c - k)
    Runs w ltBranchBody σ0 w.length σ0 w.length (cb B 320000 4)
      (E (Wc c) (branchStepNG c k)) := by
  intro w σ0
  let M := Mc c
  let X := 1 + k * Qc c
  let Y := X + Nc c
  let S := Y + 3 + 3 * M + Tc c
  obtain ⟨_, _, hMA, _, hVA, _, _, hNA, hQA, _, _, _⟩ := lt_bounds c
  have h4W : 4 * Wc c + 10 ≤ B := by unfold Wc; omega
  have hSW : S + 11 ≤ Wc c := by
    have h1 : (k + 1) * Qc c ≤ Vc c * Qc c := Nat.mul_le_mul_right (Qc c) hk
    simp only [S, Y, X, Wc, Ac, OUTc, XEc, Qc, Rc, Nat.succ_mul] at h1 ⊢; omega
  have hc0 : Clean σ0 := ((LTG_clean c).setR _ (by decide) _).setR _ (by decide) _
  have hσ0_hi : ∀ r : Rg, 15 ≤ r.val → r ≠ rI2 → r ≠ rC2 → σ0 r = 0 := fun r hr h1 h2 => by
    simp only [σ0, setR_other _ _ h2, setR_other _ _ h1]; exact LTG_hi c r hr
  have s1 := setE_to (w := w) B rX (by decide) eBrX (by decide) σ0 w.length hc0
    (by simp (disch := decide) only [eBrX, Ex.AllLe, Ex.eval, σ0, setR_other, setR_same, LTG_Q]; omega)
    (hσ0_hi rX (by decide) (by decide) (by decide))
    X (by simp (disch := decide) only [eBrX, Ex.eval, σ0, setR_other, setR_same, LTG_Q, X]) (by decide)
  let σ1 := setR σ0 rX X
  have hc1 : Clean σ1 := hc0.setR _ (by decide) _
  have s2 := setE_to (w := w) B rY (by decide) eBrY (by decide) σ1 w.length hc1
    (by simp (disch := decide) only [eBrY, Ex.AllLe, Ex.eval, σ1, σ0, setR_other, setR_same, LTG_NN]; omega)
    (by simp (disch := decide) only [σ1, setR_other]; exact hσ0_hi rY (by decide) (by decide) (by decide))
    Y (by simp (disch := decide) only [eBrY, Ex.eval, σ1, σ0, setR_other, setR_same, LTG_NN, Y]) (by decide)
  let σ2 := setR σ1 rY Y
  have hc2 : Clean σ2 := hc1.setR _ (by decide) _
  have s3 := setE_to (w := w) B rS (by decide) eBrS (by decide) σ2 w.length hc2
    (by simp (disch := decide) only [eBrS, Ex.AllLe, Ex.eval, σ2, σ1, σ0, setR_other, setR_same, LTG_M, LTG_H]; omega)
    (by simp (disch := decide) only [σ2, σ1, setR_other]; exact hσ0_hi rS (by decide) (by decide) (by decide))
    S (by simp (disch := decide) only [eBrS, Ex.eval, σ2, σ1, σ0, setR_other, setR_same, LTG_M, LTG_H, S, M]) (by decide)
  have hBr : setR σ2 rS S = BrBase c k := rfl
  rw [hBr] at s3
  have s4 := setE_to (w := w) B rKK (by decide) (.reg rI2) (by decide) (BrBase c k) w.length (BrBase_clean c k)
    (by simp (disch := decide) only [Ex.AllLe, BrBase, setR_other, setR_same]; omega)
    (BrBase_hi0 c k rKK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    k (by simp (disch := decide) only [Ex.eval, BrBase, setR_other, setR_same]) (by decide)
  let σ4 := setR (BrBase c k) rKK k
  have hc4 : Clean σ4 := (BrBase_clean c k).setR _ (by decide) _
  have h4Y : σ4 rY = Y := by dsimp only [σ4, BrBase, Y, X]; simp (disch := decide) only [setR_other, setR_same]
  have h4M : σ4 rM = M := by simp (disch := decide) only [σ4, setR_other, BrBase_val_lt c k rM (by decide), LTG_M]; rfl
  have h4OQ : σ4 rOQ = c.output.val := by simp (disch := decide) only [σ4, setR_other, BrBase_val_lt c k rOQ (by decide), LTG_OQ]
  have h4W : σ4 rW = Wc c := by simp (disch := decide) only [σ4, setR_other, BrBase_val_lt c k rW (by decide), LTG_W]
  have s5 := notM_spec (w := w) B eInitZ sm_eInitZ σ4 w.length hc4
    (by simp only [eInitZ, Ex.AllLe, Ex.eval, h4Y, h4M, h4OQ]; have := c.output.isLt; unfold S M Mc at *; omega)
    (by simp only [eInitZ, Ex.eval, h4Y, h4M, h4OQ, h4W]; have := c.output.isLt; unfold S M Mc at *; omega)
  rw [h4W] at s5
  have s6 := notM_spec (w := w) B eInitAct sm_eInitAct σ4 w.length hc4
    (by simp only [eInitAct, Ex.AllLe, Ex.eval, h4Y, h4M]; unfold S at *; omega)
    (by simp only [eInitAct, Ex.eval, h4Y, h4M, h4W]; unfold S at *; omega)
  rw [h4W] at s6
  have s7 := ltBack_spec c B k hB hk w.length (Nat.le_refl _)
  have s8 := ltBranchPost_spec c B k hB hk
  refine ((s1.seq (s2.seq (s3.seq (s4.seq (s5.seq (s6.seq (s7.seq s8))))))).mono ?_).out ?_
  · have c1 : cb B 620 2 ≤ cb B 620 4 := cb_d (by omega)
    have c2 : cb B 3000 2 ≤ cb B 3000 4 := cb_d (by omega)
    unfold cb at c1 c2 ⊢; omega
  · simp only [List.nil_append, ← E_append, branchStepNG, eInitZ, eInitAct, Ex.eval, h4Y, h4M, h4OQ,
      List.append_assoc, M, Y, X]

theorem ltBranchStage_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (hB : 100 * (n + Ac c) + 100 + (encodeQuantumCircuit c).length ≤ B) :
    let w := encodeQuantumCircuit c
    Runs w ltBranchStage (LTG c) w.length (LTG c) w.length (cb B 325000 5)
      (E (Wc c) ((List.range (Vc c)).flatMap (branchStepNG c))) := by
  intro w
  obtain ⟨_, _, _, _, hVA, _⟩ := lt_bounds c
  have h := loopE_spec (w := w) B rI2 rC2 (by decide) (by decide) (by decide)
    (.reg rV) (by decide) ltBranchBody (LTG c) w.length (LTG_clean c)
    (LTG_hi c rI2 (by decide)) (LTG_hi c rC2 (by decide))
    (by simp only [Ex.AllLe, LTG_V]; omega)
    320000 4 (by decide)
    (fun k => E (Wc c) (branchStepNG c k))
    (fun k hk => by
      simp only [Ex.eval, LTG_V] at hk
      exact ltBranchBody_spec c B k hB hk)
  simp only [Ex.eval, LTG_V] at h
  exact (h.mono (cb_c (by decide))).out (by simp [E_flatMap])

theorem ltOutStage_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (hB : 100 * (n + Ac c) + 100 + (encodeQuantumCircuit c).length ≤ B) (p : Nat) :
    Runs (encodeQuantumCircuit c) ltOutStage (LTG c) p (LTG c) p (cb B 8000 3)
      (E (Wc c) (outGates (XEc c) (Nc c) (OUTc c) (goodPosT (Vc c) (Tc c)))) := by
  let w := encodeQuantumCircuit c
  obtain ⟨_, _, _, hKV, hVA, _, _, hNA, _, hXEA, hOCA, _⟩ := lt_bounds c
  have h4W : 4 * Wc c + 10 ≤ B := by unfold Wc; omega
  have h := loopE_spec (w := w) B rI1 rC1 (by decide) (by decide) (by decide)
    (.reg rNN) (by decide) (ifE eGoodT (copyM eXEI eOC) .skip) (LTG c) p (LTG_clean c)
    (LTG_hi c rI1 (by decide)) (LTG_hi c rC1 (by decide))
    (by simp only [Ex.AllLe, LTG_NN]; omega)
    7000 2 (by decide)
    (fun i => E (Wc c) (if goodPosT (Vc c) (Tc c) i then copyG (XEc c + i) (OUTc c) else []))
    (fun i hi => by
      simp only [Ex.eval, LTG_NN] at hi
      let ρ := setR (setR (LTG c) rI1 i) rC1 (Nc c - i)
      have hρc : Clean ρ := ((LTG_clean c).setR _ (by decide) _).setR _ (by decide) _
      have hI1 : ρ rI1 = i := by simp (disch := decide) only [ρ, setR_other, setR_same]
      have hK : ρ rK = Kc c := by simp (disch := decide) only [ρ, setR_other, LTG_K]
      have hV : ρ rV = Vc c := by simp (disch := decide) only [ρ, setR_other, LTG_V]
      have hXE : ρ rXE = XEc c := by simp (disch := decide) only [ρ, setR_other, LTG_XE]
      have hOC : ρ rOC = OUTc c := by simp (disch := decide) only [ρ, setR_other, LTG_OC]
      have hW : ρ rW = Wc c := by simp (disch := decide) only [ρ, setR_other, LTG_W]
      have hG_all : eGoodT.AllLe ρ B := by
        simp only [eGoodT, Ex.AllLe, Ex.eval, hI1, hK, hV]; omega
      refine (ifE_clean (w := w) B eGoodT (by decide) (by decide) (by decide)
        (copyM eXEI eOC) .skip ρ ρ p p (cb B 6000 2) _ hρc hG_all
        (fun h0 => by
          simp only [eGoodT, Ex.eval, hI1, hK, hV] at h0
          have hgp : goodPosT (Vc c) (Tc c) i = true := by
            unfold goodPosT; simp only [decide_eq_true_eq]; unfold Kc at h0; omega
          have hm := copyM_spec (w := w) B eXEI eOC sm_eXEI sm_eOC ρ p hρc
            (by simp only [eXEI, Ex.AllLe, Ex.eval, hXE, hI1]; omega)
            (by simp only [eOC, Ex.AllLe, hOC]; omega)
            (by simp only [eXEI, eOC, Ex.eval, hXE, hI1, hOC, hW]; have h1 : OUTc c = XEc c + Nc c := rfl; have h2 : Ac c = OUTc c + 1 := rfl; have h3 : Wc c = n + Ac c := rfl; omega)
          rw [hW] at hm
          exact hm.out (by simp only [hgp, ↓reduceIte, eXEI, eOC, Ex.eval, hXE, hI1, hOC]))
        (fun hnz => by
          simp only [eGoodT, Ex.eval, hI1, hK, hV] at hnz
          have hgp : goodPosT (Vc c) (Tc c) i = false := by
            unfold goodPosT; simp only [decide_eq_false_iff_not]; unfold Kc at hnz; omega
          exact ((Runs.skip ρ p).mono (Nat.zero_le _)).out (by simp [hgp, E, encodeClassicalGates]))).mono (by unfold cb; omega))
  simp only [Ex.eval, LTG_NN] at h
  exact (h.mono (cb_c (by decide))).out (by simp [outGates, E_flatMap])

/-! ## 11. Full emitter, P-uniformity, and closing `LogToffoliSimGap` -/

theorem ltEmitter_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (hB : 100 * (n + Ac c) + 100 + (encodeQuantumCircuit c).length ≤ B) :
    Runs (encodeQuantumCircuit c) ltEmitter (init0 n) (encodeQuantumCircuit c).length
      (LTG c) (encodeQuantumCircuit c).length (cb B 350000 5)
      (encodeClassicalCircuit (compileLogToffoli c)) := by
  let L := (encodeQuantumCircuit c).length
  have s1 := ltSetup_spec c B hB
  have s2 := ltHeader_spec c B hB L
  have s3 := ltInitOH_spec c B hB L
  have s4 := ltBranchStage_spec c B hB
  have s5 := ltOutStage_spec c B hB L
  refine ((s1.seq (s2.seq (s3.seq (s4.seq s5)))).mono ?_).out ?_
  · have a1 : cb B 10000 3 ≤ cb B 10000 5 := cb_d (by omega)
    have a2 : cb B 1000 2 ≤ cb B 1000 5 := cb_d (by omega)
    have a3 : cb B 3000 2 ≤ cb B 3000 5 := cb_d (by omega)
    have a5 : cb B 8000 3 ≤ cb B 8000 5 := cb_d (by omega)
    unfold cb at a1 a2 a3 a5 ⊢; omega
  · show [] ++ (encodeHeader (Ac c) (OUTc c) ++ (E (Wc c) (notG (1 + Vc c)) ++
        (E (Wc c) ((List.range (Vc c)).flatMap (branchStepNG c)) ++
          E (Wc c) (outGates (XEc c) (Nc c) (OUTc c) (goodPosT (Vc c) (Tc c)))))) =
        encodeHeader (Ac c) (OUTc c) ++ E (Wc c) (compileLogToffoliNG c)
    simp only [compileLogToffoliNG, E_append, List.nil_append, List.append_assoc]

private theorem PolyBounded.pow5 {f : Nat → Nat} (hf : PolyBounded f) :
    PolyBounded (fun n => f n ^ 5) := by
  have h4 := CliffordUniform.PolyBounded.pow4 hf
  have h5 := PolyBounded.mul hf h4
  exact PolyBounded.mono (fun n => by
    show f n ^ 5 ≤ f n * f n ^ 4
    rw [Nat.pow_succ, Nat.mul_comm]; exact Nat.le_refl _) h5

/-- **PROVED.** `compileLogToffoli` preserves P-uniformity on every polynomial-size
    `O(log n)`-Toffoli quantum family (with arbitrary Hadamard count). -/
theorem compileLogToffoli_pUniform (f : QuantumFamily) (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hLog : LogToffoli f) :
    PUniformClassical (fun n => compileLogToffoli (f n)) := by
  obtain ⟨Lb, hLb, hlen⟩ := RM.PolyTimeComputable.length_bound hU
  have hn : PolyBounded (fun n => n) :=
    PolyBounded.mono (fun n => by rw [Nat.pow_one]; omega) (PolyBounded.succ_pow 1)
  have hA : PolyBounded (fun n => Ac (f n)) :=
    (compileLogToffoli_size_poly f hAnc hGates hLog).1
  have hB : PolyBounded (fun n => 100 * (n + Ac (f n)) + 100 + Lb n + 1) :=
    PolyBounded.add (PolyBounded.add (PolyBounded.add
      (PolyBounded.scale 100 (PolyBounded.add hn hA)) (PolyBounded.const 100)) hLb) (PolyBounded.const 1)
  have hcost : PolyBounded (fun n => cb (100 * (n + Ac (f n)) + 100 + Lb n) 350000 5) :=
    PolyBounded.mono (fun n => Nat.le_refl _) (PolyBounded.scale 350000 (PolyBounded.pow5 hB))
  unfold PUniformClassical
  refine polyTime_compose hU ltEmitter
    (fun n => encodeClassicalCircuit (compileLogToffoli (f n))) _ hcost ?_
  intro n
  obtain ⟨cost, hle, hexec⟩ :=
    ltEmitter_spec (f n) (100 * (n + Ac (f n)) + 100 + Lb n) (by have := hlen n; omega)
  exact ⟨LTG (f n), _, cost, hle, hexec⟩

/-- **PROVED (unconditional).** Every language decided by a P-uniform polynomial-size
    `O(log n)`-Toffoli quantum circuit family (with arbitrary Hadamard count)
    belongs to `UniformP`. -/
theorem logToffoli_in_uniformP {L : Language} {f : QuantumFamily}
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hDec : DecidesQuantum f L)
    (hLog : LogToffoli f) :
    UniformP L := by
  have hSize := compileLogToffoli_size_poly f hAnc hGates hLog
  refine ⟨fun n => compileLogToffoli (f n),
    compileLogToffoli_pUniform f hU hAnc hGates hLog,
    hSize.1, hSize.2, ?_⟩
  intro x
  rw [compileLogToffoli_correct]
  constructor
  · exact (hDec x).1
  · intro ha
    apply Classical.byContradiction
    intro hn
    exact accepts_not_rejects _ _ ha ((hDec x).2 hn)

/-- **PROVED.** Closes `LogToffoliSimGap` unconditionally via `ltEmitter`. -/
theorem logToffoliSimGap_closed : LogToffoliSimGap :=
  fun _ _ hU hA hG hD hT => logToffoli_in_uniformP hU hA hG hD hT

/-- **PROVED.** Direct conditional implication `LogToffoliConjecture → P_eq_BQP_uniform`
    with `LogToffoliSimGap` discharged. -/
theorem P_eq_BQP_of_logToffoliConjecture_direct (h : LogToffoliConjecture) :
    P_eq_BQP_uniform :=
  P_eq_BQP_of_logToffoliConjecture logToffoliSimGap_closed h

end LogToffoliUniform
end PvsBQP
