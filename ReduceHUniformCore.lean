import RMScan
import RegisterMachine
import SparseHadamardAttack

/-!
# Shared register-machine primitives for `reduceH` P-uniformity

Provides common quantum-gate emission macros (`emitQX`, `emitQCNOT`, `emitQToffoli`,
`emitQH`, `emitQHeader`), header-reading/skipping helpers (`readHdr`, `skipHdr`),
equality expressions (`eqE`), and the packaging lemma `polyTime_of_emitter` over the
`NR = 63` counter machine from `RMGate`/`RMScan`/`RegisterMachine`.
-/

namespace PvsBQP
namespace ReduceHUniform

open RM

/-! ## General circuit-encoding & polynomial-bound helpers -/

theorem encodeQuantumGates_append {m : Nat} (a b : List (QGate m)) :
    encodeQuantumGates (a ++ b) = encodeQuantumGates a ++ encodeQuantumGates b := by
  induction a with
  | nil => rfl
  | cons g a ih => simp [encodeQuantumGates, ih, List.append_assoc]

theorem polyBounded_pow {f : Nat → Nat} (hf : PolyBounded f) :
    ∀ k, PolyBounded (fun n => f n ^ k)
  | 0 => PolyBounded.mono (fun _ => by simp) (PolyBounded.const 1)
  | k + 1 => PolyBounded.mono (fun _ => by rw [Nat.pow_succ]; exact Nat.le_refl _)
      (PolyBounded.mul (polyBounded_pow hf k) hf)

/-- Package any `Stmt NR` emitter with `cb B C D` cost into `PUniformQuantum` preservation. -/
theorem polyTime_of_emitter
    (T : ∀ {n : Nat}, QuantumCircuit n → QuantumCircuit n)
    (em : Stmt NR) (C D : Nat)
    (hEm : ∀ {n : Nat} (c : QuantumCircuit n) (B : Nat),
      n + c.ancillas + c.gates.length + (encodeQuantumCircuit c).length + 10 ≤ B →
      ∃ ρ p, Runs (encodeQuantumCircuit c) em (regs0 NR n) (encodeQuantumCircuit c).length
        ρ p (cb B C D) (encodeQuantumCircuit (T c))) :
    ∀ (f : QuantumFamily),
      PUniformQuantum f →
      PolyBounded (fun n => (f n).ancillas) →
      PolyBounded (fun n => (f n).gates.length) →
      PUniformQuantum (fun n => T (f n)) := by
  intro f hU hAnc hGates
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
  have hcost : PolyBounded (fun n => cb (B n) C D) :=
    PolyBounded.mono (fun _ => Nat.le_refl _) (PolyBounded.scale C (polyBounded_pow hB1 D))
  unfold PUniformQuantum
  refine polyTime_compose hU em (fun n => encodeQuantumCircuit (T (f n)))
    (fun n => cb (B n) C D) hcost ?_
  intro n
  obtain ⟨ρ, p, c, hc, he⟩ := hEm (f n) (B n) (by dsimp [B]; have := hlen n; omega)
  exact ⟨ρ, p, c, hc, he⟩

theorem regs0_clean (n : Nat) : Clean (regs0 NR n) := by
  intro s hs
  have hne : s ≠ (0 : Rg) := by
    intro h
    rw [h] at hs
    exact absurd hs (by decide)
  simp [regs0, hne]

theorem regs0_ne_zero (n : Nat) (r : Rg) (hr : r ≠ (0 : Rg)) : regs0 NR n r = 0 := by
  simp [regs0, hr]

/-! ## Equality expression -/

def eqE (a b : Rg) : Ex NR :=
  .add (.sub (.reg a) (.reg b)) (.sub (.reg b) (.reg a))

theorem eqE_eval (a b : Rg) (ρ : Regs NR) :
    (eqE a b).eval ρ = (ρ a - ρ b) + (ρ b - ρ a) := rfl

theorem eqE_eq_zero_iff (a b : Rg) (ρ : Regs NR) :
    (eqE a b).eval ρ = 0 ↔ ρ a = ρ b := by
  simp only [eqE_eval]
  omega

theorem eqE_allLe (a b : Rg) (ρ : Regs NR) (B : Nat) (ha : ρ a ≤ B) (hb : ρ b ≤ B) :
    (eqE a b).AllLe ρ B := by
  simp only [eqE, Ex.AllLe, Ex.eval]
  omega

theorem eqE_good (a b : Rg) (ha : a ∉ scratch) (hb : b ∉ scratch) : Good (eqE a b) := by
  refine ⟨fun r hr => ?_, by simp [eqE, Ex.need]⟩
  simp only [eqE, Ex.regs, List.mem_append, List.mem_singleton] at hr
  rcases hr with (rfl | rfl) | (rfl | rfl) <;> assumption

/-! ## Quantum gate & header emission macros -/

section Emit
variable {w : List OutSym}

theorem emitN_clean (B : Nat) (x : Rg) (hx : x ∉ scratch) (ρ : Regs NR) (p : Nat)
    (hc : Clean ρ) (hxB : ρ x ≤ B) :
    Runs w (emitN x) ρ p ρ p (cb B 104 1) (encodeNat (ρ x)) :=
  emitN_spec B x
    (fun h => hx (by rw [h]; decide))
    (fun h => hx (by rw [h]; decide))
    ρ p (hc _ (by decide)) (hc _ (by decide)) (hc _ (by decide)) (hc _ (by decide)) hxB

def emitQHeader (rAnc rOut : Rg) : Stmt NR :=
  .seq (emitN rAnc) (.seq (.emit .sep) (.seq (emitN rOut) (.emit .sep)))

theorem emitQHeader_spec (B : Nat) (rAnc rOut : Rg)
    (hA : rAnc ∉ scratch) (hO : rOut ∉ scratch)
    (ρ : Regs NR) (p : Nat) (hc : Clean ρ)
    (hbA : ρ rAnc ≤ B) (hbO : ρ rOut ≤ B) :
    Runs w (emitQHeader rAnc rOut) ρ p ρ p (cb B 220 1) (encodeHeader (ρ rAnc) (ρ rOut)) := by
  have e1 := emitN_clean (w := w) B rAnc hA ρ p hc hbA
  have e2 := Runs.emit (w := w) OutSym.sep ρ p
  have e3 := emitN_clean (w := w) B rOut hO ρ p hc hbO
  have e4 := Runs.emit (w := w) OutSym.sep ρ p
  refine ((e1.seq (e2.seq (e3.seq e4))).mono ?_).out ?_
  · have := one_le_pw B 1
    unfold cb at *; omega
  · simp [encodeHeader]

def emitQX (rT : Rg) : Stmt NR :=
  .seq (.emit .gX) (.seq (emitN rT) (.emit .sep))

theorem emitQX_spec (B : Nat) (rT : Rg) (hT : rT ∉ scratch)
    (ρ : Regs NR) (p : Nat) (hc : Clean ρ) (hbT : ρ rT ≤ B) :
    Runs w (emitQX rT) ρ p ρ p (cb B 110 1)
      (OutSym.gX :: (encodeNat (ρ rT) ++ [OutSym.sep])) := by
  have e1 := Runs.emit (w := w) OutSym.gX ρ p
  have e2 := emitN_clean (w := w) B rT hT ρ p hc hbT
  have e3 := Runs.emit (w := w) OutSym.sep ρ p
  refine ((e1.seq (e2.seq e3)).mono ?_).out ?_
  · have := one_le_pw B 1
    unfold cb at *; omega
  · simp

def emitQH (rT : Rg) : Stmt NR :=
  .seq (.emit .gH) (.seq (emitN rT) (.emit .sep))

theorem emitQH_spec (B : Nat) (rT : Rg) (hT : rT ∉ scratch)
    (ρ : Regs NR) (p : Nat) (hc : Clean ρ) (hbT : ρ rT ≤ B) :
    Runs w (emitQH rT) ρ p ρ p (cb B 110 1)
      (OutSym.gH :: (encodeNat (ρ rT) ++ [OutSym.sep])) := by
  have e1 := Runs.emit (w := w) OutSym.gH ρ p
  have e2 := emitN_clean (w := w) B rT hT ρ p hc hbT
  have e3 := Runs.emit (w := w) OutSym.sep ρ p
  refine ((e1.seq (e2.seq e3)).mono ?_).out ?_
  · have := one_le_pw B 1
    unfold cb at *; omega
  · simp

def emitQCNOT (rC rT : Rg) : Stmt NR :=
  .seq (.emit .gCNOT) (.seq (emitN rC) (.seq (.emit .sep) (.seq (emitN rT) (.emit .sep))))

theorem emitQCNOT_spec (B : Nat) (rC rT : Rg) (hC : rC ∉ scratch) (hT : rT ∉ scratch)
    (ρ : Regs NR) (p : Nat) (hc : Clean ρ) (hbC : ρ rC ≤ B) (hbT : ρ rT ≤ B) :
    Runs w (emitQCNOT rC rT) ρ p ρ p (cb B 220 1)
      (OutSym.gCNOT :: (encodeNat (ρ rC) ++ OutSym.sep :: (encodeNat (ρ rT) ++ [OutSym.sep]))) := by
  have e1 := Runs.emit (w := w) OutSym.gCNOT ρ p
  have e2 := emitN_clean (w := w) B rC hC ρ p hc hbC
  have e3 := Runs.emit (w := w) OutSym.sep ρ p
  have e4 := emitN_clean (w := w) B rT hT ρ p hc hbT
  have e5 := Runs.emit (w := w) OutSym.sep ρ p
  refine ((e1.seq (e2.seq (e3.seq (e4.seq e5)))).mono ?_).out ?_
  · have := one_le_pw B 1
    unfold cb at *; omega
  · simp

def emitQToffoli (rC1 rC2 rT : Rg) : Stmt NR :=
  .seq (.emit .gToffoli)
    (.seq (emitN rC1) (.seq (.emit .sep)
      (.seq (emitN rC2) (.seq (.emit .sep)
        (.seq (emitN rT) (.emit .sep))))))

theorem emitQToffoli_spec (B : Nat) (rC1 rC2 rT : Rg)
    (h1 : rC1 ∉ scratch) (h2 : rC2 ∉ scratch) (hT : rT ∉ scratch)
    (ρ : Regs NR) (p : Nat) (hc : Clean ρ)
    (hb1 : ρ rC1 ≤ B) (hb2 : ρ rC2 ≤ B) (hbT : ρ rT ≤ B) :
    Runs w (emitQToffoli rC1 rC2 rT) ρ p ρ p (cb B 330 1)
      (OutSym.gToffoli :: (encodeNat (ρ rC1) ++ OutSym.sep ::
        (encodeNat (ρ rC2) ++ OutSym.sep :: (encodeNat (ρ rT) ++ [OutSym.sep])))) := by
  have e1 := Runs.emit (w := w) OutSym.gToffoli ρ p
  have e2 := emitN_clean (w := w) B rC1 h1 ρ p hc hb1
  have e3 := Runs.emit (w := w) OutSym.sep ρ p
  have e4 := emitN_clean (w := w) B rC2 h2 ρ p hc hb2
  have e5 := Runs.emit (w := w) OutSym.sep ρ p
  have e6 := emitN_clean (w := w) B rT hT ρ p hc hbT
  have e7 := Runs.emit (w := w) OutSym.sep ρ p
  refine ((e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq e7)))))).mono ?_).out ?_
  · have := one_le_pw B 1
    unfold cb at *; omega
  · simp

/-! ## Header reading and skipping -/

def readHdr (rAnc rOut : Rg) : Stmt NR :=
  .seq .rewind (.seq (readN rAnc) (readN rOut))

theorem readHdr_spec {n : Nat} (c : QuantumCircuit n) (B : Nat) (rAnc rOut : Rg)
    (hA : rAnc ∉ scratch) (hO : rOut ∉ scratch) (hAO : rAnc ≠ rOut)
    (ρ : Regs NR) (p : Nat) (hc : Clean ρ) (hA0 : ρ rAnc = 0) (hO0 : ρ rOut = 0)
    (hpB : p ≤ B) (hAncB : c.ancillas ≤ B) (hOutB : c.output.val ≤ B) :
    Runs (encodeQuantumCircuit c) (readHdr rAnc rOut) ρ p
      (setR (setR ρ rAnc c.ancillas) rOut c.output.val)
      (encodeHeader c.ancillas c.output.val).length (cb B 410 2) [] := by
  have r0 := Runs.rewind (w := encodeQuantumCircuit c) ρ p
  have hw1 : encodeQuantumCircuit c =
      [] ++ (encodeNat c.ancillas ++ OutSym.sep ::
        (encodeNat c.output.val ++ OutSym.sep :: encodeQuantumGates c.gates)) := by
    simp [encodeQuantumCircuit, encodeHeader, List.append_assoc]
  have r1 := readN_spec (w := encodeQuantumCircuit c) B rAnc hA ρ hc hA0
    [] (encodeNat c.output.val ++ OutSym.sep :: encodeQuantumGates c.gates) c.ancillas hw1 hAncB
  have hw2 : encodeQuantumCircuit c =
      (encodeNat c.ancillas ++ [OutSym.sep]) ++
        (encodeNat c.output.val ++ OutSym.sep :: encodeQuantumGates c.gates) := by
    simp [encodeQuantumCircuit, encodeHeader, List.append_assoc]
  have hlen1 : ([] : List OutSym).length + (encodeNat c.ancillas).length + 1 =
      (encodeNat c.ancillas ++ [OutSym.sep]).length := by simp
  rw [hlen1] at r1
  have r2 := readN_spec (w := encodeQuantumCircuit c) B rOut hO (setR ρ rAnc c.ancillas)
    (hc.setR rAnc hA c.ancillas) (by rw [setR_other _ _ hAO.symm]; exact hO0)
    (encodeNat c.ancillas ++ [OutSym.sep]) (encodeQuantumGates c.gates) c.output.val hw2 hOutB
  have hlen2 : (encodeNat c.ancillas ++ [OutSym.sep]).length + (encodeNat c.output.val).length + 1 =
      (encodeHeader c.ancillas c.output.val).length := by
    simp [encodeHeader]; omega
  rw [hlen2] at r2
  refine ((r0.seq (r1.seq r2)).mono ?_).out (by simp)
  have hlin : p + 2 ≤ cb B 3 2 :=
    Nat.le_trans (by have := cb_lin (B := B) 1 2 hpB; unfold cb at *; omega) (cb_d (d := 1) (d' := 2) (by omega))
  unfold cb at hlin ⊢
  omega

def skipHdr (rTmp : Rg) : Stmt NR :=
  .seq .rewind (.seq (readN rTmp) (.seq (clear rTmp) (.seq (readN rTmp) (clear rTmp))))

theorem skipHdr_spec {n : Nat} (c : QuantumCircuit n) (B : Nat) (rTmp : Rg)
    (hT : rTmp ∉ scratch) (ρ : Regs NR) (p : Nat) (hc : Clean ρ) (hT0 : ρ rTmp = 0)
    (hpB : p ≤ B) (hAncB : c.ancillas ≤ B) (hOutB : c.output.val ≤ B) :
    Runs (encodeQuantumCircuit c) (skipHdr rTmp) ρ p
      ρ (encodeHeader c.ancillas c.output.val).length (cb B 430 2) [] := by
  have r0 := Runs.rewind (w := encodeQuantumCircuit c) ρ p
  have hw1 : encodeQuantumCircuit c =
      [] ++ (encodeNat c.ancillas ++ OutSym.sep ::
        (encodeNat c.output.val ++ OutSym.sep :: encodeQuantumGates c.gates)) := by
    simp [encodeQuantumCircuit, encodeHeader, List.append_assoc]
  have r1 := readN_spec (w := encodeQuantumCircuit c) B rTmp hT ρ hc hT0
    [] (encodeNat c.output.val ++ OutSym.sep :: encodeQuantumGates c.gates) c.ancillas hw1 hAncB
  have hlen1 : ([] : List OutSym).length + (encodeNat c.ancillas).length + 1 =
      (encodeNat c.ancillas ++ [OutSym.sep]).length := by simp
  rw [hlen1] at r1
  have c1 := clear_spec (w := encodeQuantumCircuit c) rTmp (setR ρ rTmp c.ancillas)
    (encodeNat c.ancillas ++ [OutSym.sep]).length
  rw [setR_same, setR_setR, setR_of_eq _ _ _ hT0] at c1
  have hw2 : encodeQuantumCircuit c =
      (encodeNat c.ancillas ++ [OutSym.sep]) ++
        (encodeNat c.output.val ++ OutSym.sep :: encodeQuantumGates c.gates) := by
    simp [encodeQuantumCircuit, encodeHeader, List.append_assoc]
  have r2 := readN_spec (w := encodeQuantumCircuit c) B rTmp hT ρ hc hT0
    (encodeNat c.ancillas ++ [OutSym.sep]) (encodeQuantumGates c.gates) c.output.val hw2 hOutB
  have hlen2 : (encodeNat c.ancillas ++ [OutSym.sep]).length + (encodeNat c.output.val).length + 1 =
      (encodeHeader c.ancillas c.output.val).length := by
    simp [encodeHeader]; omega
  rw [hlen2] at r2
  have c2 := clear_spec (w := encodeQuantumCircuit c) rTmp (setR ρ rTmp c.output.val)
    (encodeHeader c.ancillas c.output.val).length
  rw [setR_same, setR_setR, setR_of_eq _ _ _ hT0] at c2
  refine ((r0.seq (r1.seq (c1.seq (r2.seq c2)))).mono ?_).out (by simp)
  have h1 : p + 2 ≤ cb B 3 2 :=
    Nat.le_trans (by have := cb_lin (B := B) 1 2 hpB; unfold cb at *; omega) (cb_d (d := 1) (d' := 2) (by omega))
  have h2 : 6 * c.ancillas + 2 ≤ cb B 8 2 :=
    Nat.le_trans (cb_lin (B := B) 6 2 hAncB) (cb_d (d := 1) (d' := 2) (by omega))
  have h3 : 6 * c.output.val + 2 ≤ cb B 8 2 :=
    Nat.le_trans (cb_lin (B := B) 6 2 hOutB) (cb_d (d := 1) (d' := 2) (by omega))
  unfold cb at h1 h2 h3 ⊢
  omega

end Emit

end ReduceHUniform
end PvsBQP