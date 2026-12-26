import FinalInterferenceAttackUniform

/-!
# Unconditional P-Uniformity of Dead-Ancilla `|0⟩`-Control Elimination (`elimZeroCtrl`)

Compiles `InterferenceAttack.elimZeroCtrl` into a single-pass polynomial-time
`BitArrayRM.ArrStmt NR` emitter, proving `elimZeroCtrl_pUniform` unconditionally
with zero `sorry` and standard axioms only.

Key idea: `BitArrayRM` bit-array `0` starts all-`false` (`arrs0`), so we store the
*negated* dirty mask `dirty : Nat → Bool` on array `0`. Then at every step
`z w = (w < c.ancillas) && !dirty w`, eliminating any initialization loop!
-/

namespace PvsBQP
namespace ElimZeroCtrlUniform

open RM ReduceHUniform BitArrayRM InterferenceAttack FinalInterferenceAttack

/-! ## 1. Circuit Wrapper & Bit-Array Invariant -/

/-- Circuit-level dead-ancilla `|0⟩`-control elimination pass. -/
def elimZeroCtrlCircuit {n : Nat} (c : QuantumCircuit n) : QuantumCircuit n :=
  { ancillas := c.ancillas
    gates := elimZeroCtrl (initZeroMask n c.ancillas) c.gates
    output := c.output }

/-- Logical zero-wire mask decoded from bit-array `0` (`dirty` bits). -/
def zOfArr {m : Nat} (anc : Nat) (A : Arrs) : Fin m → Bool :=
  fun i => decide (i.val < anc) && !(A 0 i.val)

theorem zOfArr_init (n anc : Nat) :
    zOfArr (m := n + anc) anc arrs0 = initZeroMask n anc := by
  funext i
  simp [zOfArr, arrs0, initZeroMask]

theorem zOfArr_setArr {m : Nat} (anc : Nat) (A : Arrs) (t : Fin m) :
    zOfArr (m := m) anc (setArr A 0 t.val) = clearMask (zOfArr (m := m) anc A) t := by
  funext i
  unfold zOfArr setArr clearMask
  by_cases h : i = t
  · subst h; simp
  · have hne : i.val ≠ t.val := fun e => h (Fin.ext e)
    simp [h, hne]

/-! ## 2. Register Layout & Helper Statements -/

abbrev rEKeep  : Rg := 59
abbrev rEDrop1 : Rg := 60
abbrev rEDrop2 : Rg := 61

private theorem setR_eq_ite {k : Nat} (ρ : Regs k) (r i : Fin (k + 1)) (v : Nat) :
    setR ρ r v i = if i.val = r.val then v else ρ i := by
  simp [setR, Fin.ext_iff]

@[simp] private theorem setR_setR {k : Nat} (ρ : Regs k) (r : Fin (k + 1)) (a b : Nat) :
    setR (setR ρ r a) r b = setR ρ r b := by
  funext x; by_cases hx : x = r <;> simp [setR, hx]

private theorem ofRuns {k : Nat} {w : List OutSym} {s : Stmt k} {ρ ρ' : Regs k}
    {p p' b : Nat} {out : List OutSym} {A : Arrs}
    (h : Runs w s ρ p ρ' p' b out) :
    ArrRuns w (.base s) ρ p A ρ' p' A b out :=
  let ⟨c, hc, he⟩ := h; ⟨c, hc, .base he⟩

@[simp] private theorem val_rCAnc : rCAnc.val = 44 := rfl
@[simp] private theorem val_rCOut : rCOut.val = 45 := rfl
@[simp] private theorem val_rCL : rCL.val = 46 := rfl
@[simp] private theorem val_rCL2 : rCL2.val = 47 := rfl
@[simp] private theorem val_rCPos : rCPos.val = 48 := rfl
@[simp] private theorem val_rCIdx : rCIdx.val = 49 := rfl
@[simp] private theorem val_rCKnd : rCKnd.val = 50 := rfl
@[simp] private theorem val_rCW1 : rCW1.val = 51 := rfl
@[simp] private theorem val_rCW2 : rCW2.val = 52 := rfl
@[simp] private theorem val_rCWT : rCWT.val = 53 := rfl
@[simp] private theorem val_rCTmp : rCTmp.val = 54 := rfl
@[simp] private theorem val_rFL : rFL.val = 55 := rfl
@[simp] private theorem val_rG1 : rG1.val = 56 := rfl
@[simp] private theorem val_rG2 : rG2.val = 57 := rfl
@[simp] private theorem val_rG3 : rG3.val = 58 := rfl
@[simp] private theorem val_rEKeep : rEKeep.val = 59 := rfl
@[simp] private theorem val_rEDrop1 : rEDrop1.val = 60 := rfl
@[simp] private theorem val_rEDrop2 : rEDrop2.val = 61 := rfl

/-- `r := if ρ a < ρ b then 1 else 0`. -/
def setLtFlag (r a b : Rg) : Stmt NR :=
  .seq (setE r (.sub (.add (.reg a) (.const 1)) (.reg b)))
    (.ifZ r (.inc r) (clear r))

theorem setLtFlag_spec {w : List OutSym} (B : Nat) (r a b : Rg)
    (hr : r ∉ scratch) (ha : a ∉ scratch) (hb : b ∉ scratch)
    (ρ : Regs NR) (p : Nat) (hc : Clean ρ)
    (hrB : ρ r ≤ B) (haB : ρ a + 1 ≤ B) (hbB : ρ b ≤ B) :
    Runs w (setLtFlag r a b) ρ p
      (setR ρ r (if ρ a < ρ b then 1 else 0)) p (cb B 200 1) [] := by
  let e : Ex NR := .sub (.add (.reg a) (.const 1)) (.reg b)
  have hg : Good e := by
    refine ⟨fun x hx => ?_, by simp [e, Ex.need]⟩
    simp only [e, Ex.regs, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> assumption
  have hall : e.AllLe ρ B := by
    simp only [e, Ex.AllLe, Ex.eval]
    omega
  have rSet := setE_spec (w := w) B r hr e hg ρ p hc hall hrB
  have hEval : e.eval ρ = (ρ a + 1) - ρ b := rfl
  rw [hEval] at rSet
  let ρ1 := setR ρ r ((ρ a + 1) - ρ b)
  by_cases hlt : ρ a < ρ b
  · have hz : ρ1 r = 0 := by simp [ρ1]; omega
    have rInc := Runs.inc (w := w) r ρ1 p
    have hEq : setR ρ1 r (ρ1 r + 1) = setR ρ r (if ρ a < ρ b then 1 else 0) := by
      rw [hz]; simp [ρ1, hlt]
    rw [hEq] at rInc
    have rIf : Runs w (.ifZ r (.inc r) (clear r)) ρ1 p
        (setR ρ r (if ρ a < ρ b then 1 else 0)) p 3 [] :=
      let ⟨c, hc', he⟩ := rInc; ⟨c + 2, by omega, .ifZT hz he⟩
    refine ((rSet.seq rIf).mono ?_).out (by simp)
    simp [e, Ex.cc, Ex.dd, cb]; omega
  · have hnz : ρ1 r ≠ 0 := by simp [ρ1]; omega
    have rClr := clear_spec (w := w) r ρ1 p
    have hEq : setR ρ1 r 0 = setR ρ r (if ρ a < ρ b then 1 else 0) := by
      simp [ρ1, hlt]
    rw [hEq] at rClr
    have hValLe : ρ1 r ≤ B := by simp [ρ1]; omega
    have rIf : Runs w (.ifZ r (.inc r) (clear r)) ρ1 p
        (setR ρ r (if ρ a < ρ b then 1 else 0)) p (6 * B + 6) [] :=
      let ⟨c, hc', he⟩ := rClr; ⟨c + 4, by omega, .ifZF hnz he⟩
    refine ((rSet.seq rIf).mono ?_).out (by simp)
    simp [e, Ex.cc, Ex.dd, cb]; omega

/-- `setBit01 r`: sets `r := 1`. -/
def setOne (r : Rg) : Stmt NR := .seq (clear r) (.inc r)

theorem setOne_spec {w : List OutSym} (B : Nat) (r : Rg) (ρ : Regs NR) (p : Nat) (hrB : ρ r ≤ B) :
    Runs w (setOne r) ρ p (setR ρ r 1) p (6 * B + 4) [] := by
  have r1 := clear_spec (w := w) r ρ p
  have r2 := Runs.inc (w := w) r (setR ρ r 0) p
  have heq : setR (setR ρ r 0) r ((setR ρ r 0) r + 1) = setR ρ r 1 := by simp
  rw [heq] at r2
  exact ((r1.seq r2).mono (by omega)).out (by simp)

/-- Compute `rEKeep ∈ {0, 1}` from `rCKnd ∈ {0,1,2,3}`, `rEDrop1 ∈ {0,1}`, `rEDrop2 ∈ {0,1}`. -/
def computeKeepStmt : Stmt NR :=
  .ifZ rCKnd (setOne rEKeep)
    (.seq (.dec rCKnd)
      (.ifZ rCKnd
        (.seq (.inc rCKnd) (.ifZ rEDrop1 (setOne rEKeep) (clear rEKeep)))
        (.seq (.dec rCKnd)
          (.ifZ rCKnd
            (.seq (.inc rCKnd) (.seq (.inc rCKnd)
              (.ifZ rEDrop1 (.ifZ rEDrop2 (setOne rEKeep) (clear rEKeep)) (clear rEKeep))))
            (.seq (.inc rCKnd) (.seq (.inc rCKnd) (setOne rEKeep)))))))

/-- Boolean predicate: does `elimZeroCtrl z` keep gate `g`? -/
def keepGate {m : Nat} (z : Fin m → Bool) : QGate m → Bool
  | .x _ => true
  | .h _ => true
  | .cnot c _ _ => !(z c)
  | .toffoli c1 c2 _ _ _ => !(z c1 || z c2)

theorem computeKeepStmt_spec {w : List OutSym} {m : Nat} (B : Nat)
    (g : QGate m) (z : Fin m → Bool)
    (ρ : Regs NR) (p : Nat)
    (hK : ρ rCKnd = gateKind g)
    (hD1 : ρ rEDrop1 = if z ⟨gateW1 g, gateW1_lt g⟩ then 1 else 0)
    (hD2 : ρ rEDrop2 = if z ⟨gateW2 g, gateW2_lt g⟩ then 1 else 0)
    (hKB : ρ rEKeep ≤ B) :
    Runs w computeKeepStmt ρ p
      (setR ρ rEKeep (if keepGate z g then 1 else 0)) p (6 * B + 40) [] := by
  cases g with
  | x t =>
    simp only [gateKind, keepGate, ↓reduceIte] at hK ⊢
    have r1 := setOne_spec (w := w) B rEKeep ρ p hKB
    exact let ⟨c, hc, he⟩ := r1; ⟨c + 2, by omega, .ifZT hK he⟩
  | cnot c t _ =>
    simp only [gateKind, gateW1, keepGate] at hK hD1 ⊢
    have rD1 := Runs.dec (w := w) rCKnd ρ p
    have hD1' : setR ρ rCKnd (ρ rCKnd - 1) = setR ρ rCKnd 0 := by rw [hK]
    rw [hD1'] at rD1
    have rI1 := Runs.inc (w := w) rCKnd (setR ρ rCKnd 0) p
    have hI1 : setR (setR ρ rCKnd 0) rCKnd ((setR ρ rCKnd 0) rCKnd + 1) = ρ := by
      funext x; by_cases hx : x = rCKnd
      · subst hx; simp [hK]
      · simp [setR, hx]
    rw [hI1] at rI1
    have rInner : Runs w (.ifZ rEDrop1 (setOne rEKeep) (clear rEKeep)) ρ p
        (setR ρ rEKeep (if !(z c) then 1 else 0)) p (6 * B + 10) [] := by
      cases hzc : z c with
      | false =>
        have hd : ρ rEDrop1 = 0 := by simpa [hzc] using hD1
        have r1 := setOne_spec (w := w) B rEKeep ρ p hKB
        exact let ⟨cx, hcx, hex⟩ := r1; ⟨cx + 2, by omega, .ifZT hd (by simpa using hex)⟩
      | true =>
        have hd : ρ rEDrop1 ≠ 0 := by rw [hD1]; simp [hzc]
        have r1 := clear_spec (w := w) rEKeep ρ p
        exact let ⟨cx, hcx, hex⟩ := r1; ⟨cx + 4, by omega, .ifZF hd (by simpa using hex)⟩
    have rB1 := rI1.seq rInner
    have rIf2 : Runs w (.ifZ rCKnd (.seq (.inc rCKnd) (.ifZ rEDrop1 (setOne rEKeep) (clear rEKeep)))
        (.seq (.dec rCKnd) (.ifZ rCKnd (.seq (.inc rCKnd) (.seq (.inc rCKnd)
          (.ifZ rEDrop1 (.ifZ rEDrop2 (setOne rEKeep) (clear rEKeep)) (clear rEKeep))))
          (.seq (.inc rCKnd) (.seq (.inc rCKnd) (setOne rEKeep))))))
        (setR ρ rCKnd 0) p (setR ρ rEKeep (if !(z c) then 1 else 0)) p (6 * B + 15) [] :=
      let ⟨cx, hcx, hex⟩ := rB1; ⟨cx + 2, by omega, .ifZT (by simp) hex⟩
    have rS1 := rD1.seq rIf2
    refine (let ⟨cx, hcx, hex⟩ := rS1; ⟨cx + 4, by omega, .ifZF (by omega) hex⟩ :
      Runs w computeKeepStmt ρ p _ p (6 * B + 40) ([] ++ [])).out (by simp)
  | toffoli c1 c2 t _ _ =>
    simp only [gateKind, gateW1, gateW2, keepGate] at hK hD1 hD2 ⊢
    have rD1 := Runs.dec (w := w) rCKnd ρ p
    have hD1' : setR ρ rCKnd (ρ rCKnd - 1) = setR ρ rCKnd 1 := by rw [hK]
    rw [hD1'] at rD1
    have rD2 := Runs.dec (w := w) rCKnd (setR ρ rCKnd 1) p
    have hD2' : setR (setR ρ rCKnd 1) rCKnd ((setR ρ rCKnd 1) rCKnd - 1) = setR ρ rCKnd 0 := by simp
    rw [hD2'] at rD2
    have rI1 := Runs.inc (w := w) rCKnd (setR ρ rCKnd 0) p
    have hI1' : setR (setR ρ rCKnd 0) rCKnd ((setR ρ rCKnd 0) rCKnd + 1) = setR ρ rCKnd 1 := by simp
    rw [hI1'] at rI1
    have rI2 := Runs.inc (w := w) rCKnd (setR ρ rCKnd 1) p
    have hI2' : setR (setR ρ rCKnd 1) rCKnd ((setR ρ rCKnd 1) rCKnd + 1) = ρ := by
      funext x; by_cases hx : x = rCKnd
      · subst hx; simp [hK]
      · simp [setR, hx]
    rw [hI2'] at rI2
    have rInner : Runs w (.ifZ rEDrop1 (.ifZ rEDrop2 (setOne rEKeep) (clear rEKeep)) (clear rEKeep)) ρ p
        (setR ρ rEKeep (if !(z c1 || z c2) then 1 else 0)) p (6 * B + 14) [] := by
      cases hz1 : z c1 with
      | true =>
        have hd1 : ρ rEDrop1 ≠ 0 := by rw [hD1]; simp [hz1]
        have r1 := clear_spec (w := w) rEKeep ρ p
        exact let ⟨cx, hcx, hex⟩ := r1; ⟨cx + 4, by omega, .ifZF hd1 (by simpa using hex)⟩
      | false =>
        have hd1 : ρ rEDrop1 = 0 := by simpa [hz1] using hD1
        cases hz2 : z c2 with
        | true =>
          have hd2 : ρ rEDrop2 ≠ 0 := by rw [hD2]; simp [hz2]
          have r1 := clear_spec (w := w) rEKeep ρ p
          have r2 : Runs w (.ifZ rEDrop2 (setOne rEKeep) (clear rEKeep)) ρ p (setR ρ rEKeep 0) p (6 * B + 8) [] :=
            let ⟨cx, hcx, hex⟩ := r1; ⟨cx + 4, by omega, .ifZF hd2 hex⟩
          exact let ⟨cx, hcx, hex⟩ := r2; ⟨cx + 2, by omega, .ifZT hd1 (by simpa using hex)⟩
        | false =>
          have hd2 : ρ rEDrop2 = 0 := by simpa [hz2] using hD2
          have r1 := setOne_spec (w := w) B rEKeep ρ p hKB
          have r2 : Runs w (.ifZ rEDrop2 (setOne rEKeep) (clear rEKeep)) ρ p (setR ρ rEKeep 1) p (6 * B + 8) [] :=
            let ⟨cx, hcx, hex⟩ := r1; ⟨cx + 2, by omega, .ifZT hd2 hex⟩
          exact let ⟨cx, hcx, hex⟩ := r2; ⟨cx + 2, by omega, .ifZT hd1 (by simpa using hex)⟩
    have rB2 := rI1.seq (rI2.seq rInner)
    have rIf3 : Runs w (.ifZ rCKnd (.seq (.inc rCKnd) (.seq (.inc rCKnd)
          (.ifZ rEDrop1 (.ifZ rEDrop2 (setOne rEKeep) (clear rEKeep)) (clear rEKeep))))
          (.seq (.inc rCKnd) (.seq (.inc rCKnd) (setOne rEKeep))))
        (setR ρ rCKnd 0) p (setR ρ rEKeep (if !(z c1 || z c2) then 1 else 0)) p (6 * B + 20) [] :=
      let ⟨cx, hcx, hex⟩ := rB2; ⟨cx + 2, by omega, .ifZT (by simp) hex⟩
    have rS2 := rD2.seq rIf3
    have rIf2 : Runs w (.ifZ rCKnd (.seq (.inc rCKnd) (.ifZ rEDrop1 (setOne rEKeep) (clear rEKeep)))
        (.seq (.dec rCKnd) (.ifZ rCKnd (.seq (.inc rCKnd) (.seq (.inc rCKnd)
          (.ifZ rEDrop1 (.ifZ rEDrop2 (setOne rEKeep) (clear rEKeep)) (clear rEKeep))))
          (.seq (.inc rCKnd) (.seq (.inc rCKnd) (setOne rEKeep))))))
        (setR ρ rCKnd 1) p (setR ρ rEKeep (if !(z c1 || z c2) then 1 else 0)) p (6 * B + 28) [] :=
      let ⟨cx, hcx, hex⟩ := rS2; ⟨cx + 4, by omega, .ifZF (by simp) hex⟩
    have rS1 := rD1.seq rIf2
    refine (let ⟨cx, hcx, hex⟩ := rS1; ⟨cx + 4, by omega, .ifZF (by omega) hex⟩ :
      Runs w computeKeepStmt ρ p _ p (6 * B + 40) ([] ++ [])).out (by simp)
  | h t =>
    simp only [gateKind, keepGate, ↓reduceIte] at hK ⊢
    have rD1 := Runs.dec (w := w) rCKnd ρ p
    have hD1' : setR ρ rCKnd (ρ rCKnd - 1) = setR ρ rCKnd 2 := by rw [hK]
    rw [hD1'] at rD1
    have rD2 := Runs.dec (w := w) rCKnd (setR ρ rCKnd 2) p
    have hD2' : setR (setR ρ rCKnd 2) rCKnd ((setR ρ rCKnd 2) rCKnd - 1) = setR ρ rCKnd 1 := by simp
    rw [hD2'] at rD2
    have rI1 := Runs.inc (w := w) rCKnd (setR ρ rCKnd 1) p
    have hI1' : setR (setR ρ rCKnd 1) rCKnd ((setR ρ rCKnd 1) rCKnd + 1) = setR ρ rCKnd 2 := by simp
    rw [hI1'] at rI1
    have rI2 := Runs.inc (w := w) rCKnd (setR ρ rCKnd 2) p
    have hI2' : setR (setR ρ rCKnd 2) rCKnd ((setR ρ rCKnd 2) rCKnd + 1) = ρ := by
      funext x; by_cases hx : x = rCKnd
      · subst hx; simp [hK]
      · simp [setR, hx]
    rw [hI2'] at rI2
    have rOne := setOne_spec (w := w) B rEKeep ρ p hKB
    have rB3 := rI1.seq (rI2.seq rOne)
    have rIf3 : Runs w (.ifZ rCKnd (.seq (.inc rCKnd) (.seq (.inc rCKnd)
          (.ifZ rEDrop1 (.ifZ rEDrop2 (setOne rEKeep) (clear rEKeep)) (clear rEKeep))))
          (.seq (.inc rCKnd) (.seq (.inc rCKnd) (setOne rEKeep))))
        (setR ρ rCKnd 1) p (setR ρ rEKeep 1) p (6 * B + 12) [] :=
      let ⟨cx, hcx, hex⟩ := rB3; ⟨cx + 4, by omega, .ifZF (by simp) hex⟩
    have rS2 := rD2.seq rIf3
    have rIf2 : Runs w (.ifZ rCKnd (.seq (.inc rCKnd) (.ifZ rEDrop1 (setOne rEKeep) (clear rEKeep)))
        (.seq (.dec rCKnd) (.ifZ rCKnd (.seq (.inc rCKnd) (.seq (.inc rCKnd)
          (.ifZ rEDrop1 (.ifZ rEDrop2 (setOne rEKeep) (clear rEKeep)) (clear rEKeep))))
          (.seq (.inc rCKnd) (.seq (.inc rCKnd) (setOne rEKeep))))))
        (setR ρ rCKnd 2) p (setR ρ rEKeep 1) p (6 * B + 20) [] :=
      let ⟨cx, hcx, hex⟩ := rS2; ⟨cx + 4, by omega, .ifZF (by simp) hex⟩
    have rS1 := rD1.seq rIf2
    refine (let ⟨cx, hcx, hex⟩ := rS1; ⟨cx + 4, by omega, .ifZF (by omega) hex⟩ :
      Runs w computeKeepStmt ρ p _ p (6 * B + 40) ([] ++ [])).out (by simp)

/-! ## 3. Single-Pass Bit-Array RM Emitter for `elimZeroCtrl` -/

/-- Single-pass `BitArrayRM` emitter for `elimZeroCtrlCircuit`. -/
def elimZeroCtrlEmitter : ArrStmt NR :=
  let stepBody : ArrStmt NR :=
    .seq (.base fetchGateStmt)
      (.seq (.ifBit 0 rCW1 (.base (clear rEDrop1)) (.base (setLtFlag rEDrop1 rCW1 rCAnc)))
        (.seq (.ifBit 0 rCW2 (.base (clear rEDrop2)) (.base (setLtFlag rEDrop2 rCW2 rCAnc)))
          (.seq (.base computeKeepStmt)
            (.seq (.whileDec rEKeep (.seq (.base emitFetchedGateClean) (.setBit 0 rCWT)))
              (.base (.inc rCIdx))))))
  .seq (.base (readHdr rCAnc rCOut))
    (.seq (.base (emitQHeader rCAnc rCOut))
      (.seq (.base countGatesStmt)
        (.seq (.base (clear rCIdx))
          (.whileDec rCL stepBody))))

private theorem elimZeroCtrl_step {m : Nat} (z : Fin m → Bool) (g : QGate m) (rest : List (QGate m)) :
    elimZeroCtrl z (g :: rest) =
      if keepGate z g then
        g :: elimZeroCtrl (clearMask z ⟨gateWT g, gateWT_lt g⟩) rest
      else
        elimZeroCtrl z rest := by
  cases g with
  | x t => simp [elimZeroCtrl, keepGate, gateWT]
  | h t => simp [elimZeroCtrl, keepGate, gateWT]
  | cnot c t h =>
    simp only [elimZeroCtrl, keepGate, gateWT]
    by_cases hzc : z c = true <;> simp [hzc]
  | toffoli c1 c2 t h1 h2 =>
    simp only [elimZeroCtrl, keepGate, gateWT]
    by_cases hz1 : (z c1 || z c2) = true <;> simp [hz1]

theorem elimZeroCtrlEmitter_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (hB : n + c.ancillas + c.gates.length + (encodeQuantumCircuit c).length + 10 ≤ B) :
    ∃ ρ p A', ArrRuns (encodeQuantumCircuit c) elimZeroCtrlEmitter
      (regs0 NR n) (encodeQuantumCircuit c).length arrs0 ρ p A' (cb B 12000 4)
      (encodeQuantumCircuit (elimZeroCtrlCircuit c)) := by
  have hAncB : c.ancillas ≤ B := by omega
  have hOutB : c.output.val ≤ B := by have := c.output.isLt; omega
  have hLenB : (encodeQuantumCircuit c).length ≤ B := by omega
  -- 1. Read header
  have rHdr := readHdr_spec c B rCAnc rCOut (by decide) (by decide) (by decide)
    (regs0 NR n) (encodeQuantumCircuit c).length (regs0_clean n)
    (regs0_ne_zero n rCAnc (by decide)) (regs0_ne_zero n rCOut (by decide))
    hLenB hAncB hOutB
  let ρ1 := setR (setR (regs0 NR n) rCAnc c.ancillas) rCOut c.output.val
  have hc1 : Clean ρ1 := ((regs0_clean n).setR rCAnc (by decide) c.ancillas).setR rCOut (by decide) c.output.val
  -- 2. Emit header
  have rEmitHdr := emitQHeader_spec (w := encodeQuantumCircuit c) B rCAnc rCOut (by decide) (by decide)
    ρ1 (encodeHeader c.ancillas c.output.val).length hc1
    (by dsimp [ρ1]; simp [setR_eq_ite]; omega) (by dsimp [ρ1]; simp; omega)
  have hHdrEq : encodeHeader (ρ1 rCAnc) (ρ1 rCOut) = encodeHeader c.ancillas c.output.val := by
    dsimp [ρ1]; congr 1 <;> simp [setR_eq_ite]
  rw [hHdrEq] at rEmitHdr
  -- 3. Count gates
  have rCnt := countGatesStmt_spec c B ρ1 hc1
    (by dsimp [ρ1]; simp [setR_eq_ite]; exact regs0_ne_zero n rFL (by decide))
    (by dsimp [ρ1]; simp [setR_eq_ite]; exact regs0_ne_zero n rG1 (by decide))
    (by dsimp [ρ1]; simp [setR_eq_ite]; exact regs0_ne_zero n rG2 (by decide))
    (by dsimp [ρ1]; simp [setR_eq_ite]; exact regs0_ne_zero n rG3 (by decide))
    (by dsimp [ρ1]; simp [setR_eq_ite]; exact regs0_ne_zero n rCL (by decide))
    (by dsimp [ρ1]; simp [setR_eq_ite]; exact regs0_ne_zero n rCL2 (by decide)) hB
  let ρ2 := setR (setR ρ1 rCL c.gates.length) rCL2 c.gates.length
  have hc2 : Clean ρ2 := (hc1.setR rCL (by decide) c.gates.length).setR rCL2 (by decide) c.gates.length
  -- 4. Clear rCIdx
  have rClrIdx := clear_spec (w := encodeQuantumCircuit c) rCIdx ρ2 (encodeQuantumCircuit c).length
  let ρ3 := setR ρ2 rCIdx 0
  have hc3 : Clean ρ3 := hc2.setR rCIdx (by decide) 0
  -- 5. Forward loop
  let stepBody : ArrStmt NR :=
    .seq (.base fetchGateStmt)
      (.seq (.ifBit 0 rCW1 (.base (clear rEDrop1)) (.base (setLtFlag rEDrop1 rCW1 rCAnc)))
        (.seq (.ifBit 0 rCW2 (.base (clear rEDrop2)) (.base (setLtFlag rEDrop2 rCW2 rCAnc)))
          (.seq (.base computeKeepStmt)
            (.seq (.whileDec rEKeep (.seq (.base emitFetchedGateClean) (.setBit 0 rCWT)))
              (.base (.inc rCIdx))))))
  have hLoop : ∀ (rem : Nat) (ρ : Regs NR) (p : Nat) (A : Arrs),
      rem ≤ c.gates.length → Clean ρ → p ≤ B →
      ρ rCL = rem → ρ rCIdx = c.gates.length - rem →
      ρ rCAnc = c.ancillas →
      ρ rFL = 0 → ρ rG1 = 0 → ρ rG2 = 0 → ρ rG3 = 0 →
      ρ rCPos = 0 → ρ rCTmp = 0 →
      ρ rCKnd ≤ B → ρ rCW1 ≤ B → ρ rCW2 ≤ B → ρ rCWT ≤ B →
      ρ rEKeep ≤ B → ρ rEDrop1 ≤ B → ρ rEDrop2 ≤ B →
      ∃ ρ' p' A',
        ArrRuns (encodeQuantumCircuit c) (.whileDec rCL stepBody) ρ p A ρ' p' A'
          (rem * cb B 8000 3 + 2)
          (encodeQuantumGates (elimZeroCtrl (zOfArr c.ancillas A) (c.gates.drop (c.gates.length - rem)))) := by
    intro rem
    induction rem with
    | zero =>
      intro ρ p A _ _ _ hL _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      have hdrop : c.gates.drop (c.gates.length - 0) = [] := by simp
      rw [hdrop, elimZeroCtrl, encodeQuantumGates]
      exact ⟨ρ, p, A, ⟨2, by omega, .whileDecZ hL⟩⟩
    | succ rem ih =>
      intro ρ p A hrem hc hp hL hIdx hAnc hFL hG1 hG2 hG3 hPos hTmp hK h1 h2 hT hEK hD1 hD2
      let idx := c.gates.length - (rem + 1)
      have hidxLt : idx < c.gates.length := by omega
      have hdrop : c.gates.drop idx = (c.gates[idx]'hidxLt) :: c.gates.drop (idx + 1) :=
        List.drop_eq_getElem_cons hidxLt
      let g := c.gates[idx]'hidxLt
      let ρd := setR ρ rCL rem
      have hcd : Clean ρd := hc.setR rCL (by decide) rem
      -- Fetch gate idx
      have hFetch := fetchGateStmt_spec c B ρd p hcd
        (by dsimp [ρd]; simp [setR_eq_ite]; exact hFL)
        (by dsimp [ρd]; simp [setR_eq_ite]; exact hG1)
        (by dsimp [ρd]; simp [setR_eq_ite]; exact hG2)
        (by dsimp [ρd]; simp [setR_eq_ite]; exact hG3)
        (by dsimp [ρd]; simp [setR_eq_ite]; exact hPos)
        (by dsimp [ρd]; simp [setR_eq_ite]; exact hTmp)
        (by dsimp [ρd]; simp [setR_eq_ite]; omega) hp
        (by dsimp [ρd]; simp [setR_eq_ite]; omega)
        (by dsimp [ρd]; simp [setR_eq_ite]; omega)
        (by dsimp [ρd]; simp [setR_eq_ite]; omega)
        (by dsimp [ρd]; simp [setR_eq_ite]; omega) hB
      have hIdxEq : ρd rCIdx = idx := by dsimp [ρd, idx]; simp [setR_eq_ite]; exact hIdx
      let ρf := setR (setR (setR (setR ρd rCKnd (gateKind g)) rCW1 (gateW1 g)) rCW2 (gateW2 g)) rCWT (gateWT g)
      have hcf : Clean ρf :=
        (((hcd.setR rCKnd (by decide) _).setR rCW1 (by decide) _).setR rCW2 (by decide) _).setR rCWT (by decide) _
      have hFetch' : Runs (encodeQuantumCircuit c) fetchGateStmt ρd p ρf (encodeQuantumCircuit c).length
          (cb B 6000 3) [] := by
        simpa only [ρf, g, hIdxEq] using hFetch
      let pEnd := (encodeQuantumCircuit c).length
      have hW1lt : gateW1 g < n + c.ancillas := gateW1_lt g
      have hW2lt : gateW2 g < n + c.ancillas := gateW2_lt g
      have hWTlt : gateWT g < n + c.ancillas := gateWT_lt g
      have hKle : gateKind g ≤ B := Nat.le_trans (gateKind_lt g) (by omega)
      -- Compute rEDrop1
      let d1 : Nat := if zOfArr (m := n + c.ancillas) c.ancillas A ⟨gateW1 g, hW1lt⟩ then 1 else 0
      let ρf1 := setR ρf rEDrop1 d1
      have hcf1 : Clean ρf1 := hcf.setR rEDrop1 (by decide) d1
      have hR1 : ArrRuns (encodeQuantumCircuit c)
          (.ifBit 0 rCW1 (.base (clear rEDrop1)) (.base (setLtFlag rEDrop1 rCW1 rCAnc)))
          ρf pEnd A ρf1 pEnd A (cb B 250 1) [] := by
        have hw1 : ρf rCW1 = gateW1 g := by dsimp [ρf]; simp [setR_eq_ite]
        have hanc1 : ρf rCAnc = c.ancillas := by dsimp [ρf, ρd]; simp [setR_eq_ite]; exact hAnc
        have hd1B : ρf rEDrop1 ≤ B := by dsimp [ρf, ρd]; simp [setR_eq_ite]; exact hD1
        cases hA1 : A 0 (gateW1 g) with
        | true =>
          have hd1z : d1 = 0 := by simp [d1, zOfArr, hA1]
          have rClr := clear_spec (w := encodeQuantumCircuit c) rEDrop1 ρf pEnd
          rw [← hd1z] at rClr
          obtain ⟨cx, hcx, hex⟩ := rClr
          refine ⟨2 * ρf rCW1 + 3 + cx, ?_, .ifBitT (by rw [hw1]; exact hA1) (.base hex)⟩
          unfold cb; rw [Nat.pow_one]; omega
        | false =>
          have rLt := setLtFlag_spec (w := encodeQuantumCircuit c) B rEDrop1 rCW1 rCAnc
            (by decide) (by decide) (by decide) ρf pEnd hcf hd1B (by omega) (by omega)
          have hEq1 : (if ρf rCW1 < ρf rCAnc then 1 else 0) = d1 := by
            simp [d1, zOfArr, hA1, hw1, hanc1]
          rw [hEq1] at rLt
          obtain ⟨cx, hcx, hex⟩ := rLt
          refine ⟨2 * ρf rCW1 + 3 + (cx + 1), ?_, .ifBitF (by rw [hw1]; exact hA1) (.base hex)⟩
          unfold cb at hcx ⊢; rw [Nat.pow_one] at hcx ⊢; omega
      -- Compute rEDrop2
      let d2 : Nat := if zOfArr (m := n + c.ancillas) c.ancillas A ⟨gateW2 g, hW2lt⟩ then 1 else 0
      let ρf2 := setR ρf1 rEDrop2 d2
      have hcf2 : Clean ρf2 := hcf1.setR rEDrop2 (by decide) d2
      have hR2 : ArrRuns (encodeQuantumCircuit c)
          (.ifBit 0 rCW2 (.base (clear rEDrop2)) (.base (setLtFlag rEDrop2 rCW2 rCAnc)))
          ρf1 pEnd A ρf2 pEnd A (cb B 250 1) [] := by
        have hw2 : ρf1 rCW2 = gateW2 g := by dsimp [ρf1, ρf]; simp [setR_eq_ite]
        have hanc2 : ρf1 rCAnc = c.ancillas := by dsimp [ρf1, ρf, ρd]; simp [setR_eq_ite]; exact hAnc
        have hd2B : ρf1 rEDrop2 ≤ B := by dsimp [ρf1, ρf, ρd]; simp [setR_eq_ite]; exact hD2
        cases hA2 : A 0 (gateW2 g) with
        | true =>
          have hd2z : d2 = 0 := by simp [d2, zOfArr, hA2]
          have rClr := clear_spec (w := encodeQuantumCircuit c) rEDrop2 ρf1 pEnd
          rw [← hd2z] at rClr
          obtain ⟨cx, hcx, hex⟩ := rClr
          refine ⟨2 * ρf1 rCW2 + 3 + cx, ?_, .ifBitT (by rw [hw2]; exact hA2) (.base hex)⟩
          unfold cb; rw [Nat.pow_one]; omega
        | false =>
          have rLt := setLtFlag_spec (w := encodeQuantumCircuit c) B rEDrop2 rCW2 rCAnc
            (by decide) (by decide) (by decide) ρf1 pEnd hcf1 hd2B (by omega) (by omega)
          have hEq2 : (if ρf1 rCW2 < ρf1 rCAnc then 1 else 0) = d2 := by
            simp [d2, zOfArr, hA2, hw2, hanc2]
          rw [hEq2] at rLt
          obtain ⟨cx, hcx, hex⟩ := rLt
          refine ⟨2 * ρf1 rCW2 + 3 + (cx + 1), ?_, .ifBitF (by rw [hw2]; exact hA2) (.base hex)⟩
          unfold cb at hcx ⊢; rw [Nat.pow_one] at hcx ⊢; omega
      -- Compute rEKeep
      let keepB : Bool := keepGate (zOfArr (m := n + c.ancillas) c.ancillas A) g
      let ρf3 := setR ρf2 rEKeep (if keepB then 1 else 0)
      have hcf3 : Clean ρf3 := hcf2.setR rEKeep (by decide) _
      have hRKeep := computeKeepStmt_spec (w := encodeQuantumCircuit c) B g
        (zOfArr (m := n + c.ancillas) c.ancillas A) ρf2 pEnd
        (by dsimp [ρf2, ρf1, ρf]; simp [setR_eq_ite])
        (by dsimp [ρf2, ρf1, d1]; simp [setR_eq_ite])
        (by dsimp [ρf2, d2]; simp)
        (by dsimp [ρf2, ρf1, ρf, ρd]; simp [setR_eq_ite]; exact hEK)
      -- Conditional emit + setBit 0 rCWT
      let ρf4 := setR ρf3 rEKeep 0
      have hcf4 : Clean ρf4 := hcf3.setR rEKeep (by decide) 0
      let A' : Arrs := if keepB then setArr A 0 (gateWT g) else A
      let outG : List OutSym := if keepB then encodeQuantumGate g else []
      have hREmit : ArrRuns (encodeQuantumCircuit c)
          (.whileDec rEKeep (.seq (.base emitFetchedGateClean) (.setBit 0 rCWT)))
          ρf3 pEnd A ρf4 pEnd A' (cb B 550 1) outG := by
        cases hkb : keepB with
        | false =>
          have hkz : ρf3 rEKeep = 0 := by simp [ρf3, hkb]
          have hEqρ : ρf4 = ρf3 := by
            funext x; by_cases hx : x = rEKeep
            · subst hx; simp [ρf4, hkz]
            · simp [ρf4, setR, hx]
          rw [hEqρ]
          have hAeq : A' = A := by simp [A', hkb]
          have hOeq : outG = [] := by simp [outG, hkb]
          rw [hAeq, hOeq]
          exact ⟨2, by unfold cb; rw [Nat.pow_one]; omega, .whileDecZ hkz⟩
        | true =>
          have hke : ρf3 rEKeep = 1 := by simp [ρf3, hkb]
          have hEqd : setR ρf3 rEKeep 0 = ρf4 := rfl
          have rEmit := emitFetchedGateClean_spec (w := encodeQuantumCircuit c) B g ρf4 pEnd hcf4
            (by dsimp [ρf4, ρf3, ρf2, ρf1, ρf]; simp [setR_eq_ite])
            (by dsimp [ρf4, ρf3, ρf2, ρf1, ρf]; simp [setR_eq_ite])
            (by dsimp [ρf4, ρf3, ρf2, ρf1, ρf]; simp [setR_eq_ite])
            (by dsimp [ρf4, ρf3, ρf2, ρf1, ρf]; simp [setR_eq_ite])
            (by omega)
          have rSetBit : ArrRuns (encodeQuantumCircuit c) (.setBit 0 rCWT)
              ρf4 pEnd A ρf4 pEnd (setArr A 0 (gateWT g)) (2 * B + 3) [] := by
            have hwt : ρf4 rCWT = gateWT g := by dsimp [ρf4, ρf3, ρf2, ρf1, ρf]; simp [setR_eq_ite]
            exact ⟨2 * ρf4 rCWT + 3, by omega, by rw [← hwt]; exact .setBit⟩
          have rBody := (ofRuns rEmit).seq rSetBit
          obtain ⟨cb1, hcb1, heb1⟩ := rBody
          have hExit : ArrExec (encodeQuantumCircuit c)
              (.whileDec rEKeep (.seq (.base emitFetchedGateClean) (.setBit 0 rCWT)))
              ρf4 pEnd (setArr A 0 (gateWT g)) ρf4 pEnd (setArr A 0 (gateWT g)) 2 [] :=
            .whileDecZ (by simp [ρf4])
          have hAll := ArrExec.whileDecS hke heb1 hExit
          have hAeq : A' = setArr A 0 (gateWT g) := by simp [A', hkb]
          have hOeq : outG = encodeQuantumGate g := by simp [outG, hkb]
          rw [hAeq, hOeq]
          refine ⟨2 + cb1 + 1 + 2, ?_, ?_⟩
          · unfold cb at hcb1 ⊢; rw [Nat.pow_one] at hcb1 ⊢; omega
          · simpa using hAll
      -- Increment rCIdx
      have rInc := Runs.inc (w := encodeQuantumCircuit c) rCIdx ρf4 pEnd
      let ρnext := setR ρf4 rCIdx (idx + 1)
      have hIncEq : setR ρf4 rCIdx (ρf4 rCIdx + 1) = ρnext := by
        have hi : ρf4 rCIdx = idx := by dsimp [ρf4, ρf3, ρf2, ρf1, ρf]; simp [setR_eq_ite]; exact hIdxEq
        rw [hi]
      rw [hIncEq] at rInc
      -- Chain body
      have rStep : ArrRuns (encodeQuantumCircuit c) stepBody ρd p A ρnext pEnd A'
          (cb B 6000 3 + (cb B 250 1 + (cb B 250 1 + ((6 * B + 40) + (cb B 550 1 + 1)))))
          ([] ++ ([] ++ ([] ++ ([] ++ (outG ++ []))))) :=
        (ofRuns hFetch').seq (hR1.seq (hR2.seq ((ofRuns hRKeep).seq (hREmit.seq (ofRuns rInc)))))
      -- IH on rem
      obtain ⟨ρ', p', A'', hIH⟩ := ih ρnext pEnd A' (by omega)
        (hcf4.setR rCIdx (by decide) (idx + 1)) (by omega)
        (by dsimp [ρnext, ρf4, ρf3, ρf2, ρf1, ρf, ρd]; simp [setR_eq_ite])
        (by dsimp [ρnext, idx]; simp; omega)
        (by dsimp [ρnext, ρf4, ρf3, ρf2, ρf1, ρf, ρd]; simp [setR_eq_ite]; exact hAnc)
        (by dsimp [ρnext, ρf4, ρf3, ρf2, ρf1, ρf, ρd]; simp [setR_eq_ite]; exact hFL)
        (by dsimp [ρnext, ρf4, ρf3, ρf2, ρf1, ρf, ρd]; simp [setR_eq_ite]; exact hG1)
        (by dsimp [ρnext, ρf4, ρf3, ρf2, ρf1, ρf, ρd]; simp [setR_eq_ite]; exact hG2)
        (by dsimp [ρnext, ρf4, ρf3, ρf2, ρf1, ρf, ρd]; simp [setR_eq_ite]; exact hG3)
        (by dsimp [ρnext, ρf4, ρf3, ρf2, ρf1, ρf, ρd]; simp [setR_eq_ite]; exact hPos)
        (by dsimp [ρnext, ρf4, ρf3, ρf2, ρf1, ρf, ρd]; simp [setR_eq_ite]; exact hTmp)
        (by dsimp [ρnext, ρf4, ρf3, ρf2, ρf1, ρf]; simp [setR_eq_ite]; exact hKle)
        (by dsimp [ρnext, ρf4, ρf3, ρf2, ρf1, ρf]; simp [setR_eq_ite]; omega)
        (by dsimp [ρnext, ρf4, ρf3, ρf2, ρf1, ρf]; simp [setR_eq_ite]; omega)
        (by dsimp [ρnext, ρf4, ρf3, ρf2, ρf1, ρf]; simp [setR_eq_ite]; omega)
        (by dsimp [ρnext, ρf4]; simp [setR_eq_ite])
        (by dsimp [ρnext, ρf4, ρf3, ρf2, ρf1]; simp [setR_eq_ite]; dsimp [d1]; split <;> omega)
        (by dsimp [ρnext, ρf4, ρf3, ρf2]; simp [setR_eq_ite]; dsimp [d2]; split <;> omega)
      -- Match output with elimZeroCtrl_step
      have hOutMatch : outG ++ encodeQuantumGates (elimZeroCtrl (zOfArr c.ancillas A') (c.gates.drop (c.gates.length - rem))) =
          encodeQuantumGates (elimZeroCtrl (zOfArr c.ancillas A) (c.gates.drop idx)) := by
        rw [hdrop, elimZeroCtrl_step]
        have hidx1 : c.gates.length - rem = idx + 1 := by omega
        rw [hidx1]
        change (if keepB then encodeQuantumGate g else []) ++
          encodeQuantumGates (elimZeroCtrl (zOfArr c.ancillas (if keepB then setArr A 0 (gateWT g) else A)) (c.gates.drop (idx + 1))) =
          encodeQuantumGates (if keepB then g :: elimZeroCtrl (clearMask (zOfArr c.ancillas A) ⟨gateWT g, gateWT_lt g⟩) (c.gates.drop (idx + 1))
            else elimZeroCtrl (zOfArr c.ancillas A) (c.gates.drop (idx + 1)))
        cases keepB with
        | true =>
          simp only [↓reduceIte, encodeQuantumGates]
          rw [zOfArr_setArr (t := ⟨gateWT g, gateWT_lt g⟩)]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
      obtain ⟨cs, hcs, hes⟩ := rStep
      obtain ⟨ci, hci, hei⟩ := hIH
      refine ⟨ρ', p', A'', ⟨2 + cs + 1 + ci, ?_, ?_⟩⟩
      · have h1 : cb B 250 1 ≤ cb B 250 3 := cb_d (by omega)
        have h2 : cb B 550 1 ≤ cb B 550 3 := cb_d (by omega)
        have h3 : 6 * B + 40 ≤ cb B 50 3 :=
          Nat.le_trans (by unfold cb; rw [Nat.pow_one]; omega : 6 * B + 40 ≤ cb B 50 1) (cb_d (d := 1) (d' := 3) (by omega))
        have hstep : 2 + cs + 1 ≤ cb B 8000 3 := by
          unfold cb at hcs h1 h2 h3 ⊢; have := one_le_pw B 3; omega
        rw [Nat.succ_mul]
        omega
      · have hComb := ArrExec.whileDecS hL hes hei
        have hOutEq2 : ([] ++ ([] ++ ([] ++ ([] ++ (outG ++ []))))) ++
            encodeQuantumGates (elimZeroCtrl (zOfArr c.ancillas A') (c.gates.drop (c.gates.length - rem))) =
            encodeQuantumGates (elimZeroCtrl (zOfArr c.ancillas A) (c.gates.drop idx)) := by
          simpa only [List.nil_append, List.append_nil] using hOutMatch
        rw [hOutEq2] at hComb
        exact hComb
  -- Instantiate hLoop at rem = c.gates.length
  obtain ⟨ρ4, p4, A4, hLoopRun⟩ := hLoop c.gates.length ρ3 (encodeQuantumCircuit c).length arrs0
    (Nat.le_refl _) hc3 hLenB
    (by dsimp [ρ3, ρ2]; simp [setR_eq_ite])
    (by dsimp [ρ3]; simp)
    (by dsimp [ρ3, ρ2, ρ1]; simp [setR_eq_ite])
    (by dsimp [ρ3, ρ2, ρ1]; simp [setR_eq_ite]; exact regs0_ne_zero n rFL (by decide))
    (by dsimp [ρ3, ρ2, ρ1]; simp [setR_eq_ite]; exact regs0_ne_zero n rG1 (by decide))
    (by dsimp [ρ3, ρ2, ρ1]; simp [setR_eq_ite]; exact regs0_ne_zero n rG2 (by decide))
    (by dsimp [ρ3, ρ2, ρ1]; simp [setR_eq_ite]; exact regs0_ne_zero n rG3 (by decide))
    (by dsimp [ρ3, ρ2, ρ1]; simp [setR_eq_ite]; exact regs0_ne_zero n rCPos (by decide))
    (by dsimp [ρ3, ρ2, ρ1]; simp [setR_eq_ite]; exact regs0_ne_zero n rCTmp (by decide))
    (by dsimp [ρ3, ρ2, ρ1]; simp [setR_eq_ite]; rw [regs0_ne_zero n rCKnd (by decide)]; omega)
    (by dsimp [ρ3, ρ2, ρ1]; simp [setR_eq_ite]; rw [regs0_ne_zero n rCW1 (by decide)]; omega)
    (by dsimp [ρ3, ρ2, ρ1]; simp [setR_eq_ite]; rw [regs0_ne_zero n rCW2 (by decide)]; omega)
    (by dsimp [ρ3, ρ2, ρ1]; simp [setR_eq_ite]; rw [regs0_ne_zero n rCWT (by decide)]; omega)
    (by dsimp [ρ3, ρ2, ρ1]; simp [setR_eq_ite]; rw [regs0_ne_zero n rEKeep (by decide)]; omega)
    (by dsimp [ρ3, ρ2, ρ1]; simp [setR_eq_ite]; rw [regs0_ne_zero n rEDrop1 (by decide)]; omega)
    (by dsimp [ρ3, ρ2, ρ1]; simp [setR_eq_ite]; rw [regs0_ne_zero n rEDrop2 (by decide)]; omega)
  rw [Nat.sub_self, List.drop_zero, zOfArr_init] at hLoopRun
  -- Combine all 5 phases
  have hAll := (ofRuns rHdr).seq ((ofRuns rEmitHdr).seq
    ((ofRuns rCnt).seq ((ofRuns rClrIdx).seq hLoopRun)))
  have hOutEq : [] ++ (encodeHeader c.ancillas c.output.val ++ ([] ++ ([] ++
      encodeQuantumGates (elimZeroCtrl (initZeroMask n c.ancillas) c.gates)))) =
      encodeQuantumCircuit (elimZeroCtrlCircuit c) := by
    simp [encodeQuantumCircuit, elimZeroCtrlCircuit]
  rw [hOutEq] at hAll
  refine ⟨ρ4, p4, A4, hAll.mono ?_⟩
  have h1 : cb B 410 2 ≤ cb B 410 4 := cb_d (by omega)
  have h2 : cb B 220 1 ≤ cb B 220 4 := cb_d (by omega)
  have h3 : cb B 1600 3 ≤ cb B 1600 4 := cb_d (by omega)
  have h4 : 6 * ρ2 rCIdx + 2 ≤ cb B 10 4 := by
    have hz : ρ2 rCIdx = 0 := by dsimp [ρ2, ρ1]; simp [setR_eq_ite]; exact regs0_ne_zero n rCIdx (by decide)
    rw [hz]; unfold cb; have := one_le_pw B 4; omega
  have h5 : c.gates.length * cb B 8000 3 ≤ cb B 8000 4 := by
    unfold cb
    calc c.gates.length * (8000 * (B + 1) ^ 3)
        ≤ (B + 1) * (8000 * (B + 1) ^ 3) := Nat.mul_le_mul_right _ (by omega)
      _ = 8000 * ((B + 1) ^ 3 * (B + 1)) := by rw [Nat.mul_left_comm, Nat.mul_comm (B + 1)]
      _ = 8000 * (B + 1) ^ 4 := by rw [← Nat.pow_succ]
  unfold cb at h1 h2 h3 h4 h5 ⊢
  have := one_le_pw B 4
  omega

/-- **HEADLINE P-UNIFORMITY THEOREM (PROVED, ZERO `sorry`).**
    `elimZeroCtrlCircuit` unconditionally preserves `PUniformQuantum` for every P-uniform,
    polynomial-size quantum circuit family. -/
theorem elimZeroCtrl_pUniform (f : QuantumFamily)
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length)) :
    PUniformQuantum (fun n => elimZeroCtrlCircuit (f n)) := by
  obtain ⟨Lb, hLb, hlen⟩ := RM.PolyTimeComputable.length_bound hU
  have hn : PolyBounded (fun n => n) :=
    PolyBounded.mono (fun n => by rw [Nat.pow_one]; omega) (PolyBounded.succ_pow 1)
  let B : Nat → Nat := fun n => n + (f n).ancillas + (f n).gates.length + Lb n + 10
  have hB1 : PolyBounded (fun n => B n + 1) :=
    PolyBounded.add
      (PolyBounded.add
        (PolyBounded.add (PolyBounded.add (PolyBounded.add hn hAnc) hGates) hLb)
        (PolyBounded.const 10))
      (PolyBounded.const 1)
  have hcost : PolyBounded (fun n => cb (B n) 12000 4) :=
    PolyBounded.mono (fun _ => Nat.le_refl _)
      (PolyBounded.scale 12000 (polyBounded_pow hB1 4))
  unfold PUniformQuantum
  refine arr_polyTime_compose hU elimZeroCtrlEmitter
    (fun n => encodeQuantumCircuit (elimZeroCtrlCircuit (f n)))
    (fun n => cb (B n) 12000 4) hcost ?_
  intro n
  obtain ⟨ρ, p, A', c, hc, he⟩ :=
    elimZeroCtrlEmitter_spec (f n) (B n) (by dsimp [B]; have := hlen n; omega)
  exact ⟨ρ, p, A', c, hc, he⟩

end ElimZeroCtrlUniform
end PvsBQP
