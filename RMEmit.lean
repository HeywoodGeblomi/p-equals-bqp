import RMScan

/-!
# The emitter for `encodeClassicalCircuit (LHC.compile c)`

Stage by stage, a counter-machine program reads `encodeQuantumCircuit c` from the buffer and
emits the compiled NAND circuit, replicating every `NG.ok` check (`gate`).
-/

namespace PvsBQP
namespace RM

open LHC Ex

/-! ## Small gate expressions and gate-list macros -/

def Small (e : Ex NR) : Prop := e.cc ≤ 600 ∧ e.dd ≤ 2 ∧ Good e

instance (e : Ex NR) : Decidable (Small e) := by unfold Small; infer_instance

theorem cb_loop7 {B m : Nat} (c d : Nat) (hm : m ≤ B) : m * (cb B c d + 7) + 2 ≤ cb B (c + 9) (d + 1) := by
  rw [cb_succ, ← cb_add]
  generalize cb B c d = X
  generalize hY : cb B 9 d = Y
  have hY9 : 9 ≤ Y := by rw [← hY]; exact le_cb B 9 d
  have h1 : m * (X + 7) ≤ B * (X + 7) := Nat.mul_le_mul_right _ hm
  rw [Nat.add_mul, Nat.mul_add]
  simp only [Nat.mul_add] at h1
  have h5 : X * (B + 1) = X * B + X := by rw [Nat.mul_add, Nat.mul_one]
  have h4 : Y * (B + 1) = Y * B + Y := by rw [Nat.mul_add, Nat.mul_one]
  have h2 : B * 7 + 2 ≤ Y * B + Y := by
    have := Nat.mul_le_mul_right B hY9
    omega
  have h3 : B * X = X * B := Nat.mul_comm _ _
  omega

section Gates
variable {w : List OutSym}

theorem gate_small (B : Nat) (ea eb et : Ex NR) (ha : Small ea) (hb : Small eb) (ht : Small et)
    (ρ : Regs NR) (p : Nat) (hc : Clean ρ) (hla : ea.AllLe ρ B) (hlb : eb.AllLe ρ B)
    (hlt : et.AllLe ρ B) (hbd : ea.eval ρ + eb.eval ρ + et.eval ρ + ρ rW + 3 ≤ B) :
    Runs w (gate ea eb et) ρ p ρ p (cb B 3000 2)
      (E (ρ rW) [⟨ea.eval ρ, eb.eval ρ, et.eval ρ⟩]) := by
  refine (gate_spec B ea eb et ha.2.2 hb.2.2 ht.2.2 ρ p hc hla hlb hlt hbd).mono ?_
  unfold gcost
  have a1 : cb B ea.cc ea.dd ≤ cb B 600 2 := Nat.le_trans (cb_c ha.1) (cb_d ha.2.1)
  have a2 : cb B eb.cc eb.dd ≤ cb B 600 2 := Nat.le_trans (cb_c hb.1) (cb_d hb.2.1)
  have a3 : cb B et.cc et.dd ≤ cb B 600 2 := Nat.le_trans (cb_c ht.1) (cb_d ht.2.1)
  have a4 : cb B 1000 1 ≤ cb B 1000 2 := cb_d (by omega)
  unfold cb at *; omega

def z0 : Ex NR := .const 0

theorem small_z0 : Small z0 := by decide

def notM (et : Ex NR) : Stmt NR := gate z0 z0 et
def copyM (ea et : Ex NR) : Stmt NR := .seq (gate ea ea et) (gate z0 z0 et)
def andM (ea eb et : Ex NR) : Stmt NR := .seq (gate ea eb et) (gate z0 z0 et)

theorem notM_spec (B : Nat) (et : Ex NR) (ht : Small et) (ρ : Regs NR) (p : Nat) (hc : Clean ρ)
    (hlt : et.AllLe ρ B) (hbd : et.eval ρ + ρ rW + 3 ≤ B) :
    Runs w (notM et) ρ p ρ p (cb B 3000 2) (E (ρ rW) (notG (et.eval ρ))) :=
  gate_small B z0 z0 et small_z0 small_z0 ht ρ p hc (by simp [z0, AllLe] <;> omega)
    (by simp [z0, AllLe] <;> omega) hlt (by simp [z0, eval] <;> omega)

theorem copyM_spec (B : Nat) (ea et : Ex NR) (ha : Small ea) (ht : Small et) (ρ : Regs NR) (p : Nat)
    (hc : Clean ρ) (hla : ea.AllLe ρ B) (hlt : et.AllLe ρ B)
    (hbd : 2 * ea.eval ρ + et.eval ρ + ρ rW + 3 ≤ B) :
    Runs w (copyM ea et) ρ p ρ p (cb B 6000 2) (E (ρ rW) (copyG (ea.eval ρ) (et.eval ρ))) := by
  have h1 := gate_small (w := w) B ea ea et ha ha ht ρ p hc hla hla hlt (by omega)
  have h2 := gate_small (w := w) B z0 z0 et small_z0 small_z0 ht ρ p hc (by simp [z0, AllLe] <;> omega)
    (by simp [z0, AllLe] <;> omega) hlt (by simp [z0, eval] <;> omega)
  refine ((h1.seq h2).mono (by unfold cb; omega)).out ?_
  show _ = E _ ([_] ++ [_]); rw [E_append]; rfl

theorem andM_spec (B : Nat) (ea eb et : Ex NR) (ha : Small ea) (hb : Small eb) (ht : Small et)
    (ρ : Regs NR) (p : Nat) (hc : Clean ρ) (hla : ea.AllLe ρ B) (hlb : eb.AllLe ρ B)
    (hlt : et.AllLe ρ B) (hbd : ea.eval ρ + eb.eval ρ + et.eval ρ + ρ rW + 3 ≤ B) :
    Runs w (andM ea eb et) ρ p ρ p (cb B 6000 2) (E (ρ rW) (andG (ea.eval ρ) (eb.eval ρ) (et.eval ρ))) := by
  have h1 := gate_small (w := w) B ea eb et ha hb ht ρ p hc hla hlb hlt hbd
  have h2 := gate_small (w := w) B z0 z0 et small_z0 small_z0 ht ρ p hc (by simp [z0, AllLe] <;> omega)
    (by simp [z0, AllLe] <;> omega) hlt (by simp [z0, eval] <;> omega)
  refine ((h1.seq h2).mono (by unfold cb; omega)).out ?_
  show _ = E _ ([_] ++ [_]); rw [E_append]; rfl

end Gates

/-! ## Registers and the global state -/

abbrev rN : Rg := 0
abbrev rANC : Rg := 1
abbrev rOQ : Rg := 2
abbrev rH : Rg := 3
abbrev rM : Rg := 4
abbrev rK : Rg := 5
abbrev rR : Rg := 6
abbrev rV : Rg := 7
abbrev rNN : Rg := 8
abbrev rQ : Rg := 9
abbrev rX0 : Rg := 10
abbrev rXE : Rg := 11
abbrev rOC : Rg := 12
abbrev rA : Rg := 13
abbrev rI1 : Rg := 44
abbrev rC1 : Rg := 45
abbrev rI2 : Rg := 46
abbrev rC2 : Rg := 47
abbrev rI3 : Rg := 48
abbrev rC3 : Rg := 49
abbrev rX : Rg := 50
abbrev rB1 : Rg := 51
abbrev rKK : Rg := 52
abbrev rPW : Rg := 53
abbrev rJ : Rg := 54
abbrev rB2 : Rg := 59

def init0 (n : Nat) : Regs NR := fun r => if r.val = 0 then n else 0

section Ctx
variable {n : Nat} (c : QuantumCircuit n)

/-- The state after setup: every layout constant of `compile c` in its register. -/
def G : Regs NR :=
  setR (setR (setR (setR (setR (setR (setR (setR (setR (setR (setR (setR (setR (setR (init0 n)
    rANC c.ancillas) rOQ c.output.val) rH (Hc c)) rM (Mc c)) rK (Kc c)) rR (Rc c)) rV (Vc c))
    rNN (Nc c)) rQ (Qc c)) rX0 (X0c c)) rXE (XEc c)) rOC (OUTc c)) rA (Ac c)) rW (n + Ac c)

theorem G_val (r : Rg) : G c r =
    if r = rW then n + Ac c else if r = rA then Ac c else if r = rOC then OUTc c else
    if r = rXE then XEc c else if r = rX0 then X0c c else if r = rQ then Qc c else
    if r = rNN then Nc c else if r = rV then Vc c else if r = rR then Rc c else
    if r = rK then Kc c else if r = rM then Mc c else if r = rH then Hc c else
    if r = rOQ then c.output.val else if r = rANC then c.ancillas else init0 n r := rfl

@[simp] theorem G_N : G c rN = n := by simp (config := {decide := true}) [G_val, init0]
@[simp] theorem G_ANC : G c rANC = c.ancillas := by simp (config := {decide := true}) [G_val]
@[simp] theorem G_OQ : G c rOQ = c.output.val := by simp (config := {decide := true}) [G_val]
@[simp] theorem G_H : G c rH = Hc c := by simp (config := {decide := true}) [G_val]
@[simp] theorem G_M : G c rM = Mc c := by simp (config := {decide := true}) [G_val]
@[simp] theorem G_K : G c rK = Kc c := by simp (config := {decide := true}) [G_val]
@[simp] theorem G_R : G c rR = Rc c := by simp (config := {decide := true}) [G_val]
@[simp] theorem G_V : G c rV = Vc c := by simp (config := {decide := true}) [G_val]
@[simp] theorem G_NN : G c rNN = Nc c := by simp (config := {decide := true}) [G_val]
@[simp] theorem G_Q : G c rQ = Qc c := by simp (config := {decide := true}) [G_val]
@[simp] theorem G_X0 : G c rX0 = X0c c := by simp (config := {decide := true}) [G_val]
@[simp] theorem G_XE : G c rXE = XEc c := by simp (config := {decide := true}) [G_val]
@[simp] theorem G_OC : G c rOC = OUTc c := by simp (config := {decide := true}) [G_val]
@[simp] theorem G_A : G c rA = Ac c := by simp (config := {decide := true}) [G_val]
@[simp] theorem G_W : G c rW = n + Ac c := by simp (config := {decide := true}) [G_val]

/-- Registers `≥ 15` are `0` in `G c`. -/
theorem G_hi (r : Rg) (h : 15 ≤ r.val) : G c r = 0 := by
  rw [G_val]
  have : ∀ s : Rg, s.val < 15 → r ≠ s := fun s hs e => by rw [e] at h; omega
  simp only [this rW (by decide), this rA (by decide), this rOC (by decide), this rXE (by decide),
    this rX0 (by decide), this rQ (by decide), this rNN (by decide), this rV (by decide),
    this rR (by decide), this rK (by decide), this rM (by decide), this rH (by decide),
    this rOQ (by decide), this rANC (by decide), ↓reduceIte, init0]
  have : r.val ≠ 0 := by omega
  simp [this]

theorem G_clean : Clean (G c) := fun s hs => G_hi c s (by revert s; decide)

end Ctx

/-! ## Loops with a computed count -/

section LoopE
variable {w : List OutSym}

def loopE (I Cn : Rg) (em : Ex NR) (body : Stmt NR) : Stmt NR :=
  .seq (setE Cn em) (.seq (forN I Cn body) (clear I))

theorem loopE_spec (B : Nat) (I Cn : Rg) (hI : I ∉ scratch) (hCn : Cn ∉ scratch) (hIC : I ≠ Cn)
    (em : Ex NR) (hg : Good em) (body : Stmt NR) (σ : Regs NR) (p : Nat) (hc : Clean σ)
    (hI0 : σ I = 0) (hC0 : σ Cn = 0) (hl : em.AllLe σ B) (cc d : Nat) (hd : em.dd ≤ d + 1)
    (O : Nat → List OutSym)
    (hb : ∀ i < em.eval σ, Runs w body (setR (setR σ I i) Cn (em.eval σ - i)) p
      (setR (setR σ I i) Cn (em.eval σ - i)) p (cb B cc d) (O i)) :
    Runs w (loopE I Cn em body) σ p σ p (cb B (cc + em.cc + 40) (d + 1))
      ((List.range (em.eval σ)).flatMap O) := by
  have hm := Ex.eval_le em hl
  have h1 := setE_spec (w := w) B Cn hCn em hg σ p hc hl (by omega)
  have h2 := forN_spec (w := w) I Cn hIC body (cb B cc d) (em.eval σ) σ p O hb
  rw [setR_of_eq _ I 0 hI0] at h2
  have h3 := clear_spec (w := w) I (setR (setR σ I (em.eval σ)) Cn 0) p
  have fin : setR (setR (setR σ I (em.eval σ)) Cn 0) I 0 = σ := by
    rw [setR_comm (setR σ I _) (Ne.symm hIC), setR_setR, setR_of_eq _ _ _ hI0, setR_of_eq _ _ _ hC0]
  rw [setR_other _ _ hIC, setR_same, fin] at h3
  refine ((h1.seq (h2.seq h3)).mono ?_).out (by simp)
  have a1 : cb B (em.cc + 20) (max em.dd 1) ≤ cb B (em.cc + 20) (d + 1) := cb_d (by omega)
  have a2 := cb_loop7 (B := B) cc d hm
  have a3 : 6 * em.eval σ + 2 ≤ cb B 11 (d + 1) :=
    Nat.le_trans (Nat.le_trans (by omega) (cb_lin (B := B) 6 5 hm)) (cb_d (d' := d + 1) (by omega))
  have := cb_add B (em.cc + 20) (cc + 9) (d + 1)
  have := cb_add B (em.cc + 20 + (cc + 9)) 11 (d + 1)
  have := cb_c (B := B) (d := d + 1) (show em.cc + 20 + (cc + 9) + 11 ≤ cc + em.cc + 40 by omega)
  omega

end LoopE

/-! ## Layout facts -/

section Facts
variable {n : Nat} (c : QuantumCircuit n)

theorem lay :
    Mc c = n + c.ancillas ∧ 1 ≤ Kc c ∧ Hc c < Kc c ∧ Kc c ≤ Vc c ∧ Vc c = Kc c * Kc c ∧
    Rc c = Mc c + 1 + Hc c ∧ Nc c = 2 * Vc c + 1 ∧ Qc c = Nc c + 2 * Mc c + 5 ∧
    X0c c = 1 + Kc c * Rc c ∧ XEc c = X0c c + Vc c * Qc c ∧ OUTc c = XEc c + Nc c ∧
    Ac c = OUTc c + 1 ∧ c.output.val < Mc c ∧ Kc c = 2 ^ Hc c :=
  ⟨rfl, Nat.one_le_two_pow, Nat.lt_two_pow_self, Kc_le_Vc c, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    c.output.isLt, rfl⟩

theorem lay_prod : Kc c * Rc c + Vc c * Qc c ≤ Ac c := by
  have := lay c; omega

theorem goodPos_eq (V h i : Nat) :
    goodPos V h i = decide (V - i = 0 ∧ 2 * 2 ^ h - 3 * (i - V) = 0) := by
  unfold goodPos
  generalize 2 ^ h = P
  rw [decide_eq_decide]
  constructor
  · intro h; omega
  · intro h; omega

end Facts

/-! ## Output stage -/

section OutStage
variable {w : List OutSym}

def eVI : Ex NR := .sub (.reg rV) (.reg rI1)
def e2K3 : Ex NR := .sub (.add (.reg rK) (.reg rK)) (.mul (.const 3) (.sub (.reg rI1) (.reg rV)))
def eXEI : Ex NR := .add (.reg rXE) (.reg rI1)
def eOC : Ex NR := .reg rOC

def outBody : Stmt NR := ifE eVI (ifE e2K3 (copyM eXEI eOC) .skip) .skip
def outStage : Stmt NR := loopE rI1 rC1 (.reg rNN) outBody

theorem outStage_spec {n : Nat} (c : QuantumCircuit n) (B : Nat) (hB : 8 * (n + Ac c) + 8 ≤ B)
    (p : Nat) :
    Runs w outStage (G c) p (G c) p (cb B 21000 3)
      (E (n + Ac c) (outGates (XEc c) (Nc c) (OUTc c) (goodPos (Vc c) (Hc c)))) := by
  obtain ⟨L1, L2, L3, L4, L5, L6, L7, L8, L9, L10, L11, L12, L13, L14⟩ := lay c
  have LP := lay_prod c
  unfold outGates
  rw [E_flatMap]
  have h := loopE_spec (w := w) B rI1 rC1 (by decide) (by decide) (by decide) (.reg rNN) (by decide)
    outBody (G c) p (G_clean c) (G_hi c _ (by decide)) (G_hi c _ (by decide))
    (by simp [AllLe]; omega) 20800 2 (by decide)
    (fun i => E (n + Ac c) (if goodPos (Vc c) (Hc c) i = true then copyG (XEc c + i) (OUTc c) else []))
    (by
      intro i hi
      simp only [Ex.eval, G_NN] at hi
      let ρ := setR (setR (G c) rI1 i) rC1 (Nc c - i)
      have hc : Clean ρ := ((G_clean c).setR _ (by decide) _).setR _ (by decide) _
      have v : ∀ r : Rg, r.val < 15 → ρ r = G c r := fun r hr => by
        simp only [ρ]
        rw [setR_other _ _ (fun e => by rw [e] at hr; exact absurd hr (by decide)),
          setR_other _ _ (fun e => by rw [e] at hr; exact absurd hr (by decide))]
      have vI : ρ rI1 = i := by simp (config := {decide := true}) [ρ, setR]
      have vV : ρ rV = Vc c := by rw [v rV (by decide), G_V]
      have vK : ρ rK = Kc c := by rw [v rK (by decide), G_K]
      have vXE : ρ rXE = XEc c := by rw [v rXE (by decide), G_XE]
      have vOC : ρ rOC = OUTc c := by rw [v rOC (by decide), G_OC]
      have vW : ρ rW = n + Ac c := by rw [v rW (by decide), G_W]
      have z := hc rCF (by decide)
      show Runs w outBody ρ p ρ p _ _
      refine (ifE_spec B eVI _ _ ρ ρ p p (cb B 20000 2) _ z hc.tz (by decide) (by decide)
        (by simp only [eVI, AllLe, vV, vI]; omega) ?_ ?_).mono ?_
      · intro h1
        simp only [eVI, Ex.eval, vV, vI] at h1
        refine (ifE_spec B e2K3 _ _ ρ ρ p p (cb B 6000 2) _ z hc.tz (by decide) (by decide)
          (by simp only [e2K3, AllLe, Ex.eval, vV, vI, vK]; omega) ?_ ?_).mono ?_
        · intro h2
          simp only [e2K3, Ex.eval, vV, vI, vK] at h2
          have hg : goodPos (Vc c) (Hc c) i = true := by
            rw [goodPos_eq]; simp only [decide_eq_true_eq]; rw [← L14]; omega
          rw [hg]; simp only [↓reduceIte]
          have := copyM_spec (w := w) B eXEI eOC (by decide) (by decide) ρ p hc
            (by simp only [eXEI, AllLe, Ex.eval, vXE, vI]; omega) (by simp only [eOC, AllLe, vOC]; omega)
            (by simp only [eXEI, eOC, Ex.eval, vXE, vI, vOC, vW]; omega)
          simp only [eXEI, eOC, Ex.eval, vXE, vI, vOC, vW] at this
          exact this
        · intro h2
          simp only [e2K3, Ex.eval, vV, vI, vK] at h2
          have hg : goodPos (Vc c) (Hc c) i = false := by
            rw [goodPos_eq]; simp only [decide_eq_false_iff_not]; rw [← L14]; omega
          rw [hg]
          exact (Runs.skip ρ p).mono (Nat.zero_le _)
        · have := cb_add B 6000 6000 2
          have : 6 * B + 6 ≤ cb B 12 2 := Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (cb_d (by omega))
          have : cb B e2K3.cc e2K3.dd ≤ cb B 1000 2 := by
            simp [e2K3, Ex.cc, Ex.dd]; exact cb_c (by omega)
          unfold cb at *; omega
      · intro h1
        simp only [eVI, Ex.eval, vV, vI] at h1
        have hg : goodPos (Vc c) (Hc c) i = false := by
          rw [goodPos_eq]; simp only [decide_eq_false_iff_not]; omega
        rw [hg]
        exact (Runs.skip ρ p).mono (Nat.zero_le _)
      · have : 6 * B + 6 ≤ cb B 12 2 := Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (cb_d (by omega))
        have : cb B eVI.cc eVI.dd ≤ cb B 100 2 := by
          simp [eVI, Ex.cc, Ex.dd]; exact Nat.le_trans (cb_d (by omega)) (cb_c (by omega))
        unfold cb at *; omega)
  simp only [Ex.eval, G_NN] at h
  refine (h.mono (cb_c (by simp [Ex.cc]))).out ?_
  congr 1

end OutStage

end RM
end PvsBQP
