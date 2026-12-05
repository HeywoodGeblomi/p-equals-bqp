import RMPair

/-!
# The pair stage of `compileNG` as a counter-machine program
-/

namespace PvsBQP
namespace RM

open LHC Ex

theorem pairStage_append (M out N Q R : Nat) :
    ∀ (l1 l2 : List (Nat × Nat)) (X : Nat),
      pairStage M out N Q R (l1 ++ l2) X =
        pairStage M out N Q R l1 X ++ pairStage M out N Q R l2 (X + l1.length * Q)
  | [], l2, X => by simp [pairStage]
  | (k1, k2) :: l1, l2, X => by
    simp only [List.cons_append, pairStage, List.append_assoc, List.length_cons]
    rw [pairStage_append M out N Q R l1 l2 (X + Q)]
    congr 3
    rw [Nat.succ_mul]; omega

theorem pairStage_row (M out N Q R a : Nat) :
    ∀ (K X : Nat), pairStage M out N Q R ((List.range K).map (fun b => (a, b))) X =
      (List.range K).flatMap (fun b => pairGates M out N (X + b * Q) (1 + a * R) (1 + b * R))
  | 0, X => by simp [pairStage]
  | K + 1, X => by
    rw [List.range_succ, List.map_append, pairStage_append, pairStage_row M out N Q R a K X,
      List.flatMap_append]
    simp [pairStage]

theorem flatMap_row_length (K : Nat) :
    ∀ m, ((List.range m).flatMap (fun k1 => (List.range K).map (fun k2 => (k1, k2)))).length = m * K
  | 0 => by simp
  | m + 1 => by
    rw [List.range_succ, List.flatMap_append, List.length_append, flatMap_row_length K m]
    simp [Nat.succ_mul]

theorem pairStage_rows (M out N Q R K : Nat) :
    ∀ (m X : Nat),
      pairStage M out N Q R ((List.range m).flatMap (fun k1 => (List.range K).map (fun k2 => (k1, k2)))) X =
        (List.range m).flatMap (fun a => (List.range K).flatMap
          (fun b => pairGates M out N (X + (a * K + b) * Q) (1 + a * R) (1 + b * R)))
  | 0, X => by simp [pairStage]
  | m + 1, X => by
    rw [List.range_succ, List.flatMap_append, pairStage_append, pairStage_rows M out N Q R K m X,
      List.flatMap_append, flatMap_row_length]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [pairStage_row]
    congr 1
    congr 1
    funext b
    congr 1
    rw [Nat.add_mul]; omega

theorem pairStage_eq (M out N Q R K X : Nat) :
    pairStage M out N Q R (pairList K) X =
      (List.range K).flatMap (fun a => (List.range K).flatMap
        (fun b => pairGates M out N (X + (a * K + b) * Q) (1 + a * R) (1 + b * R))) :=
  pairStage_rows M out N Q R K K X


def eXp : Ex NR := .add (.reg rX0) (.mul (.add (.mul (.reg rI1) (.reg rK)) (.reg rI2)) (.reg rQ))
def eP1 : Ex NR := .add (.const 1) (.mul (.reg rI1) (.reg rR))
def eP2 : Ex NR := .add (.const 1) (.mul (.reg rI2) (.reg rR))

def pairBody : Stmt NR :=
  .seq (setE rX eXp) (.seq (setE rB1 eP1) (.seq (setE rB2 eP2) (.seq pairBlock
    (.seq (clear rB2) (.seq (clear rB1) (clear rX))))))

def pairInner : Stmt NR := loopE rI2 rC2 (.reg rK) pairBody
def pairStageM : Stmt NR := loopE rI1 rC1 (.reg rK) pairInner

set_option hygiene false in
macro "vs" : tactic => `(tactic| try simp (disch := decide) only [setR_other, setR_same, Ex.eval, Ex.AllLe,
  eXp, eP1, eP2, G_X0, G_K, G_Q, G_R, G_M, G_NN, G_OQ, G_W, gX, gB1, gB2, gI3, gC3, gI2, gC2])

set_option hygiene false in
macro "vsh" h:ident : tactic => `(tactic| simp (disch := decide) only [setR_other, setR_same, Ex.eval,
  Ex.AllLe, eXp, eP1, eP2, G_X0, G_K, G_Q, G_R, G_M, G_NN, G_OQ, G_W, gX, gB1, gB2, gI3, gC3, gI2, gC2]
  at $h:ident)

section Stage
variable {w : List OutSym} {n : Nat} (c : QuantumCircuit n)

theorem pairBody_spec (B : Nat) (hB : 100 * (n + Ac c) + 100 ≤ B) (a b : Nat) (ha : a < Kc c)
    (hb : b < Kc c) (p : Nat) :
    Runs w pairBody (setR (setR (setR (setR (G c) rI1 a) rC1 (Kc c - a)) rI2 b) rC2 (Kc c - b)) p
      (setR (setR (setR (setR (G c) rI1 a) rC1 (Kc c - a)) rI2 b) rC2 (Kc c - b)) p (cb B 201000 3)
      (E (n + Ac c) (pairGates (Mc c) c.output.val (Nc c) (X0c c + (a * Kc c + b) * Qc c)
        (1 + a * Rc c) (1 + b * Rc c))) := by
  obtain ⟨L1, L2, L3, L4, L5, L6, L7, L8, L9, L10, L11, L12, L13, L14⟩ := lay c
  have LP := lay_prod c
  have gX : G c rX = 0 := G_hi c _ (by decide)
  have gB1 : G c rB1 = 0 := G_hi c _ (by decide)
  have gB2 : G c rB2 = 0 := G_hi c _ (by decide)
  have gI3 : G c rI3 = 0 := G_hi c _ (by decide)
  have gC3 : G c rC3 = 0 := G_hi c _ (by decide)
  have gI2 : G c rI2 = 0 := G_hi c _ (by decide)
  have gC2 : G c rC2 = 0 := G_hi c _ (by decide)
  generalize hσ : setR (setR (setR (setR (G c) rI1 a) rC1 (Kc c - a)) rI2 b) rC2 (Kc c - b) = σ
  have hcσ : Clean σ := by
    rw [← hσ]
    exact (((((G_clean c).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _
      (by decide) _)
  -- arithmetic facts
  have f1 : a * Kc c + b + 1 ≤ Vc c := by
    have := mul_add_le_mul (R := Kc c) ha; rw [L5]; omega
  have f2 : (a * Kc c + b) * Qc c + Qc c ≤ Vc c * Qc c := by
    have := Nat.mul_le_mul_right (Qc c) f1; rw [Nat.add_mul, Nat.one_mul] at this; exact this
  have f3 : a * Rc c + Rc c ≤ Kc c * Rc c := mul_add_le_mul ha
  have f4 : b * Rc c + Rc c ≤ Kc c * Rc c := mul_add_le_mul hb
  have f5 : a * Kc c + Kc c ≤ Kc c * Kc c := mul_add_le_mul ha
  have vX0 : σ rX0 = X0c c := by rw [← hσ]; vs
  have vK : σ rK = Kc c := by rw [← hσ]; vs
  have vQ : σ rQ = Qc c := by rw [← hσ]; vs
  have vR : σ rR = Rc c := by rw [← hσ]; vs
  have vM : σ rM = Mc c := by rw [← hσ]; vs
  have vN : σ rNN = Nc c := by rw [← hσ]; vs
  have vO : σ rOQ = c.output.val := by rw [← hσ]; vs
  have vW : σ rW = n + Ac c := by rw [← hσ]; vs
  have vI1 : σ rI1 = a := by rw [← hσ]; vs
  have vI2 : σ rI2 = b := by rw [← hσ]; vs
  have vX : σ rX = 0 := by rw [← hσ]; vs
  have vB1 : σ rB1 = 0 := by rw [← hσ]; vs
  have vB2 : σ rB2 = 0 := by rw [← hσ]; vs
  have vI3 : σ rI3 = 0 := by rw [← hσ]; vs
  have vC3 : σ rC3 = 0 := by rw [← hσ]; vs
  clear hσ
  have s1 := setE_spec (w := w) B rX (by decide) eXp (by decide) σ p hcσ
    (by simp only [eXp, AllLe, Ex.eval, vX0, vK, vQ, vI1, vI2]; omega) (by omega)
  simp only [eXp, Ex.eval, vX0, vK, vQ, vI1, vI2] at s1
  generalize hx : X0c c + (a * Kc c + b) * Qc c = x at s1
  have hc1 : Clean (setR σ rX x) := hcσ.setR _ (by decide) _
  have s2 := setE_spec (w := w) B rB1 (by decide) eP1 (by decide) (setR σ rX x) p hc1
    (by simp (disch := decide) only [eP1, AllLe, Ex.eval, setR_other, vI1, vR]; omega)
    (by simp (disch := decide) only [setR_other, vB1]; omega)
  simp (disch := decide) only [eP1, Ex.eval, setR_other, vI1, vR] at s2
  have hc2 : Clean (setR (setR σ rX x) rB1 (1 + a * Rc c)) := hc1.setR _ (by decide) _
  have s3 := setE_spec (w := w) B rB2 (by decide) eP2 (by decide) _ p hc2
    (by simp (disch := decide) only [eP2, AllLe, Ex.eval, setR_other, vI2, vR]; omega)
    (by simp (disch := decide) only [setR_other, vB2]; omega)
  simp (disch := decide) only [eP2, Ex.eval, setR_other, vI2, vR] at s3
  generalize hρ : setR (setR (setR σ rX x) rB1 (1 + a * Rc c)) rB2 (1 + b * Rc c) = ρ at s3
  have hc3 : Clean ρ := by rw [← hρ]; exact hc2.setR _ (by decide) _
  have s4 := pairBlock_spec (w := w) (B := B) (ρ := ρ) (p := p) (x := x) (b1 := 1 + a * Rc c)
    (b2 := 1 + b * Rc c) (N := Nc c) (M := Mc c) (oq := c.output.val) (W := n + Ac c) (hc := hc3)
    (hX := by rw [← hρ]; simp (disch := decide) only [setR_other, setR_same])
    (hB1 := by rw [← hρ]; simp (disch := decide) only [setR_other, setR_same])
    (hB2 := by rw [← hρ]; simp (disch := decide) only [setR_same])
    (hN := by rw [← hρ]; simp (disch := decide) only [setR_other, vN])
    (hM := by rw [← hρ]; simp (disch := decide) only [setR_other, vM])
    (hO := by rw [← hρ]; simp (disch := decide) only [setR_other, vO])
    (hW := by rw [← hρ]; simp (disch := decide) only [setR_other, vW])
    (hI := by rw [← hρ]; simp (disch := decide) only [setR_other, vI3])
    (hC := by rw [← hρ]; simp (disch := decide) only [setR_other, vC3])
    (hbd := by omega)
  have s5 := clear_spec (w := w) rB2 ρ p
  have e5 : setR ρ rB2 0 = setR (setR σ rX x) rB1 (1 + a * Rc c) := by
    rw [← hρ, setR_setR]
    exact setR_of_eq _ _ _ (by simp (disch := decide) only [setR_other, vB2])
  have r5 : ρ rB2 = 1 + b * Rc c := by rw [← hρ]; simp only [setR_same]
  rw [e5, r5] at s5
  have s6 := clear_spec (w := w) rB1 (setR (setR σ rX x) rB1 (1 + a * Rc c)) p
  have e6 : setR (setR (setR σ rX x) rB1 (1 + a * Rc c)) rB1 0 = setR σ rX x := by
    rw [setR_setR]; exact setR_of_eq _ _ _ (by simp (disch := decide) only [setR_other, vB1])
  rw [e6, setR_same] at s6
  have s7 := clear_spec (w := w) rX (setR σ rX x) p
  have e7 : setR (setR σ rX x) rX 0 = σ := by rw [setR_setR]; exact setR_of_eq _ _ _ vX
  rw [e7, setR_same] at s7
  refine Runs.out (Runs.mono (s1.seq (s2.seq (s3.seq (s4.seq (s5.seq (s6.seq s7)))))) ?_) ?_
  · have hp1 : B + 1 ≤ (B + 1) ^ 3 := by
      have := Nat.pow_le_pow_right (show 0 < B + 1 by omega) (show 1 ≤ 3 by omega)
      simpa using this
    have hp2 : (B + 1) ^ 2 ≤ (B + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
    have hxB : x ≤ B := by omega
    have hr1 : a * Rc c ≤ B := by omega
    have hr2 : b * Rc c ≤ B := by omega
    simp (config := {decide := true}) only [cb, Ex.cc, Ex.dd, Nat.max_def, Nat.reduceAdd, ↓reduceIte]
    omega
  · simp only [List.append_nil, List.nil_append, ← hx]
theorem pairStage_spec (B : Nat) (hB : 100 * (n + Ac c) + 100 ≤ B) (p : Nat) :
    Runs w pairStageM (G c) p (G c) p (cb B 201200 5)
      (E (n + Ac c) (pairStage (Mc c) c.output.val (Nc c) (Qc c) (Rc c) (pairList (Kc c)) (X0c c))) := by
  have L4 := Kc_le_Vc c
  have LP := lay_prod c
  have hKA : Kc c ≤ Ac c := by have := (lay c).2.2.2.2.1; have := Nat.le_mul_of_pos_right (Kc c)
                                   (show 0 < Rc c by unfold Rc; omega); omega
  rw [pairStage_eq, E_flatMap]
  have h := loopE_spec (w := w) B rI1 rC1 (by decide) (by decide) (by decide) (.reg rK) (by decide)
    pairInner (G c) p (G_clean c) (G_hi c _ (by decide)) (G_hi c _ (by decide))
    (by simp only [AllLe, G_K]; omega) 201100 4 (by decide)
    (fun a => E (n + Ac c) ((List.range (Kc c)).flatMap (fun b => pairGates (Mc c) c.output.val (Nc c)
      (X0c c + (a * Kc c + b) * Qc c) (1 + a * Rc c) (1 + b * Rc c))))
    (by
      intro a ha
      simp only [Ex.eval, G_K] at ha ⊢
      rw [E_flatMap]
      have hc1 : Clean (setR (setR (G c) rI1 a) rC1 (Kc c - a)) :=
        ((G_clean c).setR _ (by decide) _).setR _ (by decide) _
      have hi := loopE_spec (w := w) B rI2 rC2 (by decide) (by decide) (by decide) (.reg rK) (by decide)
        pairBody _ p hc1
        (by simp (disch := decide) only [setR_other]; exact G_hi c _ (by decide))
        (by simp (disch := decide) only [setR_other]; exact G_hi c _ (by decide))
        (by simp (disch := decide) only [AllLe, setR_other, G_K]; omega) 201000 3 (by decide)
        (fun b => E (n + Ac c) (pairGates (Mc c) c.output.val (Nc c)
          (X0c c + (a * Kc c + b) * Qc c) (1 + a * Rc c) (1 + b * Rc c)))
        (by
          intro b hb
          simp (disch := decide) only [Ex.eval, setR_other, G_K] at hb ⊢
          exact pairBody_spec c B hB a b ha hb p)
      simp (disch := decide) only [Ex.eval, setR_other, G_K] at hi
      exact hi.mono (cb_c (by simp [Ex.cc])))
  simp only [Ex.eval, G_K] at h
  exact h.mono (cb_c (by simp [Ex.cc]))
end Stage

end RM
end PvsBQP
