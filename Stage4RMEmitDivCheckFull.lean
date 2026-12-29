/-
  Stage4RMEmitDivCheckFull.lean — Stage 4: full register-machine emitter for
  `divCheckFamily`, closing `divCheckFamily_pUniform`.

  Section 1: reverse restoring-division emitter `emitDCDivRev` emitting
  `(divG 0 (2 * n + 4) (n + 1) (n + 2) (13 * n + 30)).reverse`.
  Section 2: forward-check assembly `emitDCFwdCheck` emitting `divCheckFwd`.
  Section 3: Bennett reverse `emitDCRevCheck`, full emitter `emitDivCheckFamily`,
  and `divCheckFamily_pUniform : PUniformQuantum divCheckFamily` via `polyTime_of_rm`.
-/
import Stage4RMEmitDivCheck

namespace PvsBQP.Stage4.RMEmitDivCheckFull

open PvsBQP
open PvsBQP.RM
open PvsBQP.Stage4
open PvsBQP.Stage4.Arith
open PvsBQP.Stage4.PolySize
open PvsBQP.Stage4.DivVerify
open PvsBQP.Stage4.PostProc
open PvsBQP.Stage4.RMEmit
open PvsBQP.Stage4.RMEmitAG
open PvsBQP.Stage4.RMEmitAnd
open PvsBQP.Stage4.RMEmitArith
open PvsBQP.Stage4.RMEmitDiv
open PvsBQP.Stage4.RMEmitDivFull
open PvsBQP.Stage4.RMEmitDivCheck

/-! ## 0. Local `Runs` combinators -/

private theorem runs_skip {w : List OutSym} (ρ : Regs 16) (p : Nat) : Runs w .skip ρ p ρ p 0 [] :=
  ⟨0, Nat.le_refl _, Exec.skip ρ p⟩

private theorem runs_inc {w : List OutSym} (r : Fin 17) (ρ : Regs 16) (p : Nat) :
    Runs w (.inc r) ρ p (setR ρ r (ρ r + 1)) p 1 [] := ⟨1, Nat.le_refl _, Exec.inc r ρ p⟩

private theorem runs_dec {w : List OutSym} (r : Fin 17) (ρ : Regs 16) (p : Nat) :
    Runs w (.dec r) ρ p (setR ρ r (ρ r - 1)) p 2 [] := ⟨2, Nat.le_refl _, Exec.dec r ρ p⟩

private theorem runs_seq {w : List OutSym} {s1 s2 : Stmt 16} {ρ0 ρ1 ρ2 : Regs 16} {p0 p1 p2 b1 b2 : Nat}
    {o1 o2 : List OutSym} (h1 : Runs w s1 ρ0 p0 ρ1 p1 b1 o1) (h2 : Runs w s2 ρ1 p1 ρ2 p2 b2 o2) :
    Runs w (.seq s1 s2) ρ0 p0 ρ2 p2 (b1 + b2) (o1 ++ o2) := by
  obtain ⟨c1, hc1, he1⟩ := h1
  obtain ⟨c2, hc2, he2⟩ := h2
  exact ⟨c1 + c2, Nat.add_le_add hc1 hc2, Exec.seq he1 he2⟩

private theorem runs_mono {w : List OutSym} {s : Stmt 16} {ρ0 ρ1 : Regs 16} {p0 p1 b b' : Nat}
    {o : List OutSym} (hle : b ≤ b') (h : Runs w s ρ0 p0 ρ1 p1 b o) : Runs w s ρ0 p0 ρ1 p1 b' o := by
  obtain ⟨c, hc, he⟩ := h
  exact ⟨c, Nat.le_trans hc hle, he⟩

/-! ## 1. Reverse restoring-division loop -/

/-- Loop invariant for the reverse division loop. `r4` holds the X-bit index. -/
def RevLoopRegs (n m Rb p kk : Nat) (ρ : Regs 16) : Prop :=
  ρ 0 = n ∧ ρ 1 = m ∧ ρ 2 = Rb ∧ ρ 3 = p ∧ ρ 4 = kk ∧
  ∀ i : Fin 17, 5 ≤ i.val → ρ i = 0

/-- Zero registers 5..12. -/
def zeroWork5to12 : Stmt 16 :=
  .seq (zeroReg 5) (.seq (zeroReg 6) (.seq (zeroReg 7) (.seq (zeroReg 8)
    (.seq (zeroReg 9) (.seq (zeroReg 10) (.seq (zeroReg 11) (zeroReg 12)))))))

private theorem setR_ne_le {ρ : Regs 16} {B : Nat} (h : ∀ i : Fin 17, 5 ≤ i.val → ρ i ≤ B)
    (j : Fin 17) {v : Nat} (hv : v ≤ B) : ∀ i : Fin 17, 5 ≤ i.val → setR ρ j v i ≤ B := by
  intro i hi
  by_cases hij : i = j
  · subst hij; rw [setR_same]; exact hv
  · rw [setR_other _ _ hij]; exact h i hi

theorem zeroWork5to12_spec (n m Rb p kk : Nat) (ρ : Regs 16)
    (h0 : ρ 0 = n) (h1 : ρ 1 = m) (h2 : ρ 2 = Rb) (h3 : ρ 3 = p) (h4 : ρ 4 = kk)
    (h13 : ρ 13 = 0) (h14 : ρ 14 = 0) (h15 : ρ 15 = 0) (h16 : ρ 16 = 0)
    (B : Nat) (hB : ∀ i : Fin 17, 5 ≤ i.val → ρ i ≤ B) :
    ∃ ρ', RevLoopRegs n m Rb p kk ρ' ∧ Runs [] zeroWork5to12 ρ 0 ρ' 0 (48 * B + 16) [] := by
  have z5 := zeroReg_spec (w := []) (5 : Fin 17) (ρ 5) ρ 0 rfl
  set ρ5 := setR ρ 5 0
  have z6 := zeroReg_spec (w := []) (6 : Fin 17) (ρ5 6) ρ5 0 rfl
  set ρ6 := setR ρ5 6 0
  have z7 := zeroReg_spec (w := []) (7 : Fin 17) (ρ6 7) ρ6 0 rfl
  set ρ7 := setR ρ6 7 0
  have z8 := zeroReg_spec (w := []) (8 : Fin 17) (ρ7 8) ρ7 0 rfl
  set ρ8 := setR ρ7 8 0
  have z9 := zeroReg_spec (w := []) (9 : Fin 17) (ρ8 9) ρ8 0 rfl
  set ρ9 := setR ρ8 9 0
  have z10 := zeroReg_spec (w := []) (10 : Fin 17) (ρ9 10) ρ9 0 rfl
  set ρ10 := setR ρ9 10 0
  have z11 := zeroReg_spec (w := []) (11 : Fin 17) (ρ10 11) ρ10 0 rfl
  set ρ11 := setR ρ10 11 0
  have z12 := zeroReg_spec (w := []) (12 : Fin 17) (ρ11 12) ρ11 0 rfl
  set ρ12 := setR ρ11 12 0
  have hseq := runs_seq z5 (runs_seq z6 (runs_seq z7 (runs_seq z8 (runs_seq z9 (runs_seq z10
    (runs_seq z11 z12))))))
  refine ⟨ρ12, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, setR, h0]
  · simp [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, setR, h1]
  · simp [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, setR, h2]
  · simp [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, setR, h3]
  · simp [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, setR, h4]
  · intro i hi
    rcases i with ⟨v, hv⟩
    dsimp at hi
    match v, hv, hi with
    | 5, _, _ => simp [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, setR]
    | 6, _, _ => simp [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, setR]
    | 7, _, _ => simp [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, setR]
    | 8, _, _ => simp [ρ12, ρ11, ρ10, ρ9, ρ8, setR]
    | 9, _, _ => simp [ρ12, ρ11, ρ10, ρ9, setR]
    | 10, _, _ => simp [ρ12, ρ11, ρ10, setR]
    | 11, _, _ => simp [ρ12, ρ11, setR]
    | 12, _, _ => simp [ρ12]
    | 13, _, _ => simpa [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, setR] using h13
    | 14, _, _ => simpa [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, setR] using h14
    | 15, _, _ => simpa [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, setR] using h15
    | 16, _, _ => simpa [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, setR] using h16
    | 0, _, hi => omega
    | 1, _, hi => omega
    | 2, _, hi => omega
    | 3, _, hi => omega
    | 4, _, hi => omega
    | v + 17, hv, _ => omega
  · refine runs_mono ?_ hseq
    have b5 := hB 5 (by decide)
    have b6 := hB 6 (by decide)
    have b7 := hB 7 (by decide)
    have b8 := hB 8 (by decide)
    have b9 := hB 9 (by decide)
    have b10 := hB 10 (by decide)
    have b11 := hB 11 (by decide)
    have b12 := hB 12 (by decide)
    have e6 : ρ5 6 = ρ 6 := by simp [ρ5, setR]
    have e7 : ρ6 7 = ρ 7 := by simp [ρ6, ρ5, setR]
    have e8 : ρ7 8 = ρ 8 := by simp [ρ7, ρ6, ρ5, setR]
    have e9 : ρ8 9 = ρ 9 := by simp [ρ8, ρ7, ρ6, ρ5, setR]
    have e10 : ρ9 10 = ρ 10 := by simp [ρ9, ρ8, ρ7, ρ6, ρ5, setR]
    have e11 : ρ10 11 = ρ 11 := by simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, setR]
    have e12 : ρ11 12 = ρ 12 := by simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, setR]
    rw [e6, e7, e8, e9, e10, e11, e12]
    omega



/-- Small-context arithmetic helper: combining two `mul_le_mul` bounds. -/
theorem twoMulBound (n A B X Y : Nat) (hm1 : A ≤ X) (hm2 : B ≤ Y)
    (he : X = 60000 * (n + 1) ^ 3) (he2 : Y = 60000 * (n + 1) ^ 3) :
    A + B ≤ 120000 * (n + 1) ^ 3 := by
  omega

/-- Small-context arithmetic helper: `2 * (n + 1) * (30000 * (n + 1) ^ 2) = 60000 * (n + 1) ^ 3`. -/
theorem two_mul_30000 (n : Nat) : (2 * (n + 1)) * (30000 * (n + 1) ^ 2) = 60000 * (n + 1) ^ 3 := by
  rw [Nat.pow_succ', Nat.mul_mul_mul_comm, ← Nat.mul_assoc, ← Nat.mul_assoc]
  simp [Nat.pow_succ, Nat.mul_assoc]

/-! ### 1.1 Reverse step sub-blocks -/

/-- Arithmetic helper: the reverse-loop pointer `p` never exceeds `dcTotal n`. -/
theorem p_add_lt_dcTotal {n p k : Nat} (hk : k < 5 * n + 11)
    (hp : p + divStepSize (n + 1) ≤ dcTotal n) : p + k < dcTotal n := by
  have : divStepSize (n + 1) = 5 * n + 11 := by unfold divStepSize; omega
  omega

theorem p_add_le_dcTotal {n p k : Nat} (hk : k ≤ 5 * n + 11)
    (hp : p + divStepSize (n + 1) ≤ dcTotal n) : p + k ≤ dcTotal n := by
  have : divStepSize (n + 1) = 5 * n + 11 := by unfold divStepSize; omega
  omega

theorem p_lt_dcTotal {n p : Nat} (hp : p + divStepSize (n + 1) ≤ dcTotal n) : p < dcTotal n := by
  have := p_add_le_dcTotal (k := 1) (by omega) hp
  omega

theorem p_le_dcTotal {n p : Nat} (hp : p + divStepSize (n + 1) ≤ dcTotal n) : p ≤ dcTotal n := by
  have : 1 ≤ divStepSize (n + 1) := by unfold divStepSize; omega
  omega

/-- Reverse of the quotient-bit gate: `[AG.cx (p + 3 * (n + 2)) (14 * n + 32 + kk)]`. -/
def emitRevQbit : Stmt 16 :=
  .seq (addCopies 3 5 12 1)
  (.seq (addLin 0 5 12 3 6)
  (.seq (addLin 0 6 12 14 32)
  (.seq (addCopies 4 6 12 1)
  (.seq (emitQCNOT 5 6 13 14 15 16) zeroWork5to12))))

theorem emitRevQbit_spec (n m Rb p kk : Nat) (ρ : Regs 16) (hc : RevLoopRegs n m Rb p kk ρ)
    (hp : p + divStepSize (n + 1) ≤ dcTotal n) (hplo : 15 * n + 34 ≤ p) (hk : kk ≤ n + 1) :
    ∃ ρ', RevLoopRegs n m Rb p kk ρ' ∧
      Runs [] emitRevQbit ρ 0 ρ' 0 (20000 * (n + 1) ^ 2 + 2000)
        (encodeQuantumGates (compile (dcTotal n) [AG.cx (p + 3 * (n + 2)) (14 * n + 32 + kk)])) := by
  have hM := dcTotal_le_quad n
  have hstep : divStepSize (n + 1) = 5 * n + 11 := by unfold divStepSize; omega
  obtain ⟨h0, h1, h2, h3, h4, hz⟩ := hc
  -- r5 := p
  have p1 := addCopies_spec (w := []) (3 : Fin 17) 5 12 (by decide) (by decide) (by decide) 1 ρ 0 (hz 12 (by decide))
  set ρ1 := setR ρ 5 (ρ 5 + 1 * ρ 3)
  have e1 : ρ1 5 = p := by simp [ρ1, hz 5 (by decide), h3]
  -- r5 := p + 3n + 6
  have p2 := addLin_spec (w := []) (0 : Fin 17) 5 12 (by decide) (by decide) (by decide) 3 6 ρ1 0
    (by simp [ρ1, setR, hz 12 (by decide)])
  set ρ2 := setR ρ1 5 (ρ1 5 + 3 * ρ1 0 + 6)
  have e2 : ρ2 5 = p + 3 * (n + 2) := by
    simp only [ρ2, setR_same]
    rw [e1]; simp [ρ1, setR, h0]; omega
  -- r6 := 14n + 32
  have p3 := addLin_spec (w := []) (0 : Fin 17) 6 12 (by decide) (by decide) (by decide) 14 32 ρ2 0
    (by simp [ρ2, ρ1, setR, hz 12 (by decide)])
  set ρ3 := setR ρ2 6 (ρ2 6 + 14 * ρ2 0 + 32)
  have e3 : ρ3 6 = 14 * n + 32 := by
    simp only [ρ3, setR_same]
    simp [ρ2, ρ1, setR, hz 6 (by decide), h0]
  -- r6 += kk
  have p4 := addCopies_spec (w := []) (4 : Fin 17) 6 12 (by decide) (by decide) (by decide) 1 ρ3 0
    (by simp [ρ3, ρ2, ρ1, setR, hz 12 (by decide)])
  set ρ4 := setR ρ3 6 (ρ3 6 + 1 * ρ3 4)
  have e4 : ρ4 6 = 14 * n + 32 + kk := by
    simp only [ρ4, setR_same]
    rw [e3]; simp [ρ3, ρ2, ρ1, setR, h4]
  have e4' : ρ4 5 = p + 3 * (n + 2) := by rw [show ρ4 5 = ρ2 5 by simp [ρ4, ρ3, setR]]; exact e2
  have hne : (⟨p + 3 * (n + 2), by omega⟩ : Fin (dcTotal n)) ≠ ⟨14 * n + 32 + kk, by omega⟩ := by
    intro e; have := congrArg Fin.val e; simp at this; omega
  have p5 := emitQCNOT_spec (w := []) (5 : Fin 17) 6 13 14 15 16 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) ρ4 0
    (by simp [ρ4, ρ3, ρ2, ρ1, setR, hz 13 (by decide)])
    (by simp [ρ4, ρ3, ρ2, ρ1, setR, hz 14 (by decide)])
    (by simp [ρ4, ρ3, ρ2, ρ1, setR, hz 15 (by decide)])
    (by simp [ρ4, ρ3, ρ2, ρ1, setR, hz 16 (by decide)])
    (cw := ⟨p + 3 * (n + 2), by omega⟩) (tw := ⟨14 * n + 32 + kk, by omega⟩) hne e4' e4
  -- bounds for zeroing
  have hpl := p_le_dcTotal hp
  have B0 : ∀ i : Fin 17, 5 ≤ i.val → ρ i ≤ dcTotal n := fun i hi => by rw [hz i hi]; omega
  have B1 := setR_ne_le B0 5 (v := ρ 5 + 1 * ρ 3) (by
    have a := hz 5 (by decide); omega)
  have B2 := setR_ne_le B1 5 (v := ρ1 5 + 3 * ρ1 0 + 6) (by
    have b : ρ1 0 = n := by simp [ρ1, setR, h0]
    rw [e1, b]; omega)
  have B3 := setR_ne_le B2 6 (v := ρ2 6 + 14 * ρ2 0 + 32) (by
    have a : ρ2 6 = 0 := by simp [ρ2, ρ1, setR, hz 6 (by decide)]
    have b : ρ2 0 = n := by simp [ρ2, ρ1, setR, h0]
    rw [a, b]; omega)
  have B4 := setR_ne_le B3 6 (v := ρ3 6 + 1 * ρ3 4) (by
    have b : ρ3 4 = kk := by simp [ρ3, ρ2, ρ1, setR, h4]
    rw [e3, b]; omega)
  obtain ⟨ρF, hF, pz⟩ := zeroWork5to12_spec n m Rb p kk ρ4
    (by simp [ρ4, ρ3, ρ2, ρ1, setR, h0]) (by simp [ρ4, ρ3, ρ2, ρ1, setR, h1])
    (by simp [ρ4, ρ3, ρ2, ρ1, setR, h2]) (by simp [ρ4, ρ3, ρ2, ρ1, setR, h3])
    (by simp [ρ4, ρ3, ρ2, ρ1, setR, h4])
    (by simp [ρ4, ρ3, ρ2, ρ1, setR, hz 13 (by decide)])
    (by simp [ρ4, ρ3, ρ2, ρ1, setR, hz 14 (by decide)])
    (by simp [ρ4, ρ3, ρ2, ρ1, setR, hz 15 (by decide)])
    (by simp [ρ4, ρ3, ρ2, ρ1, setR, hz 16 (by decide)])
    (dcTotal n) B4
  have hseq := runs_seq p1 (runs_seq p2 (runs_seq p3 (runs_seq p4 (runs_seq p5 pz))))
  simp only [List.nil_append, List.append_nil] at hseq
  have hout : encodeQuantumGate (QGate.cnot ⟨p + 3 * (n + 2), by omega⟩ ⟨14 * n + 32 + kk, by omega⟩ hne) =
      encodeQuantumGates (compile (dcTotal n) [AG.cx (p + 3 * (n + 2)) (14 * n + 32 + kk)]) := by
    rw [encodeQuantumGates_compile_cx (by omega) (by omega) (by intro e; exact hne (Fin.ext e))]
    simp [compile, encodeQuantumGates]
  rw [hout] at hseq
  refine ⟨ρF, hF, runs_mono ?_ hseq⟩
  have hlin := hn_le_sq n
  have c10 : ρ1 0 = n := by simp [ρ1, setR, h0]
  have c20 : ρ2 0 = n := by simp [ρ2, ρ1, setR, h0]
  have c34 : ρ3 4 = kk := by simp [ρ3, ρ2, ρ1, setR, h4]
  rw [h3, c10, c20, c34]
  omega


/-- Register-setup prefix of `emitRevSel`. -/
private def emitRevSelPrep : Stmt 16 :=
  .seq (addLin 0 5 12 1 2)
  (.seq (addLin 0 6 12 1 2)
  (.seq (addCopies 3 7 12 1)
  (.seq (addLin 0 7 12 3 6)
  (.seq (addCopies 3 8 12 1)
  (.seq (addLin 0 8 12 4 9)
  (.seq (addCopies 3 9 12 1)
  (.seq (addLin 0 9 12 1 2)
  (.seq (addCopies 3 10 12 1)
  (.seq (addLin 0 10 12 5 11)
  (.seq (addCopies 3 11 12 1)
  (addLin 0 11 12 5 11)))))))))))

/-- Reverse of `selG (p + 3*(n+2)) (p + 3*(n+2) + 1) p (p + 4*(n+2) + 1) (n + 2)`. -/
def emitRevSel : Stmt 16 :=
  .seq emitRevSelPrep (.seq (emitSelGRev 5 6 7 8 9 10 11 13 14 15 16) zeroWork5to12)

/-- Budget of the reverse-sel register setup. -/
private theorem emitRevSelPrep_budget (n p : Nat)
    (hp : p + divStepSize (n + 1) ≤ dcTotal n) :
    1 * (16 * n + 10) + 2 * 2 + 2 +
      (1 * (16 * n + 10) + 2 * 2 + 2 +
        (1 * (16 * p + 10) + 1 +
          (3 * (16 * n + 10) + 2 * 6 + 2 +
            (1 * (16 * p + 10) + 1 +
              (4 * (16 * n + 10) + 2 * 9 + 2 +
                (1 * (16 * p + 10) + 1 +
                  (1 * (16 * n + 10) + 2 * 2 + 2 +
                    (1 * (16 * p + 10) + 1 +
                      (5 * (16 * n + 10) + 2 * 11 + 2 +
                        (1 * (16 * p + 10) + 1 +
                          (5 * (16 * n + 10) + 2 * 11 + 2)))))))))))
      ≤ 20000 * (n + 1) ^ 2 := by
  have hM := dcTotal_le_quad n
  have hstep : divStepSize (n + 1) = 5 * n + 11 := by unfold divStepSize; omega
  have hpl := p_le_dcTotal hp
  have hlin := hn_le_sq n
  omega

/-- Setup of the reverse-sel address registers. -/
private theorem emitRevSelPrep_spec (n m Rb p kk : Nat) (ρ : Regs 16)
    (hc : RevLoopRegs n m Rb p kk ρ)
    (hp : p + divStepSize (n + 1) ≤ dcTotal n) :
    ∃ ρ',
      ρ' 0 = n ∧ ρ' 1 = m ∧ ρ' 2 = Rb ∧ ρ' 3 = p ∧ ρ' 4 = kk ∧
      ρ' 5 = n + 2 ∧ ρ' 6 = n + 2 ∧
      ρ' 7 = p + 3 * (n + 2) ∧
      ρ' 8 = p + 3 * (n + 2) + 1 + (n + 2) ∧
      ρ' 9 = p + (n + 2) ∧
      ρ' 10 = p + 4 * (n + 2) + 1 + (n + 2) ∧
      ρ' 11 = p + 4 * (n + 2) + 1 + (n + 2) ∧
      ρ' 12 = 0 ∧ ρ' 13 = 0 ∧ ρ' 14 = 0 ∧ ρ' 15 = 0 ∧ ρ' 16 = 0 ∧
      (∀ i : Fin 17, 5 ≤ i.val → ρ' i ≤ dcTotal n) ∧
      Runs [] emitRevSelPrep ρ 0 ρ' 0 (20000 * (n + 1) ^ 2) [] := by
  have hM := dcTotal_le_quad n
  have hstep : divStepSize (n + 1) = 5 * n + 11 := by unfold divStepSize; omega
  have hpl := p_le_dcTotal hp
  have hlin := hn_le_sq n
  obtain ⟨h0, h1, h2, h3, h4, hz⟩ := hc
  have s1 := addLin_zero 5 12 (by decide) (by decide) (by decide) 1 2 n ρ h0 (hz 5 (by decide)) (hz 12 (by decide))
  set ρ1 := setR ρ 5 (1 * n + 2)
  have s2 := addLin_zero 6 12 (by decide) (by decide) (by decide) 1 2 n ρ1
    (by simp [ρ1, setR_other, h0]) (by simp [ρ1, setR_other, hz 6 (by decide)]) (by simp [ρ1, setR_other, hz 12 (by decide)])
  set ρ2 := setR ρ1 6 (1 * n + 2)
  have s3 := addCopies_spec (w := []) (3 : Fin 17) 7 12 (by decide) (by decide) (by decide) 1 ρ2 0
    (by simp [ρ2, ρ1, setR_other, hz 12 (by decide)])
  set ρ3 := setR ρ2 7 (ρ2 7 + 1 * ρ2 3)
  have s4 := addLin_spec (w := []) (0 : Fin 17) 7 12 (by decide) (by decide) (by decide) 3 6 ρ3 0
    (by simp [ρ3, ρ2, ρ1, setR_other, hz 12 (by decide)])
  set ρ4 := setR ρ3 7 (ρ3 7 + 3 * ρ3 0 + 6)
  have s5 := addCopies_spec (w := []) (3 : Fin 17) 8 12 (by decide) (by decide) (by decide) 1 ρ4 0
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 12 (by decide)])
  set ρ5 := setR ρ4 8 (ρ4 8 + 1 * ρ4 3)
  have s6 := addLin_spec (w := []) (0 : Fin 17) 8 12 (by decide) (by decide) (by decide) 4 9 ρ5 0
    (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 12 (by decide)])
  set ρ6 := setR ρ5 8 (ρ5 8 + 4 * ρ5 0 + 9)
  have s7 := addCopies_spec (w := []) (3 : Fin 17) 9 12 (by decide) (by decide) (by decide) 1 ρ6 0
    (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 12 (by decide)])
  set ρ7 := setR ρ6 9 (ρ6 9 + 1 * ρ6 3)
  have s8 := addLin_spec (w := []) (0 : Fin 17) 9 12 (by decide) (by decide) (by decide) 1 2 ρ7 0
    (by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 12 (by decide)])
  set ρ8 := setR ρ7 9 (ρ7 9 + 1 * ρ7 0 + 2)
  have s9 := addCopies_spec (w := []) (3 : Fin 17) 10 12 (by decide) (by decide) (by decide) 1 ρ8 0
    (by simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 12 (by decide)])
  set ρ9 := setR ρ8 10 (ρ8 10 + 1 * ρ8 3)
  have s10 := addLin_spec (w := []) (0 : Fin 17) 10 12 (by decide) (by decide) (by decide) 5 11 ρ9 0
    (by simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 12 (by decide)])
  set ρ10 := setR ρ9 10 (ρ9 10 + 5 * ρ9 0 + 11)
  have s11 := addCopies_spec (w := []) (3 : Fin 17) 11 12 (by decide) (by decide) (by decide) 1 ρ10 0
    (by simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 12 (by decide)])
  set ρ11 := setR ρ10 11 (ρ10 11 + 1 * ρ10 3)
  have s12 := addLin_spec (w := []) (0 : Fin 17) 11 12 (by decide) (by decide) (by decide) 5 11 ρ11 0
    (by simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 12 (by decide)])
  set ρ12 := setR ρ11 11 (ρ11 11 + 5 * ρ11 0 + 11)
  have v5 : ρ12 5 = n + 2 := by simp [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, setR_same]
  have v6 : ρ12 6 = n + 2 := by simp [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, setR_other, setR_same]
  have v7 : ρ12 7 = p + 3 * (n + 2) := by
    dsimp only [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]
    simp [setR, hz 7 (by decide), h3, h0]
    omega
  have v8 : ρ12 8 = p + 3 * (n + 2) + 1 + (n + 2) := by
    dsimp only [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]
    simp [setR, hz 8 (by decide), h3, h0]
    omega
  have v9 : ρ12 9 = p + (n + 2) := by
    dsimp only [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]
    simp [setR, hz 9 (by decide), h3, h0]
    omega
  have v10 : ρ12 10 = p + 4 * (n + 2) + 1 + (n + 2) := by
    dsimp only [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]
    simp [setR, hz 10 (by decide), h3, h0]
    omega
  have v11 : ρ12 11 = p + 4 * (n + 2) + 1 + (n + 2) := by
    dsimp only [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]
    simp [setR, hz 11 (by decide), h3, h0]
    omega
  have B0 : ∀ i : Fin 17, 5 ≤ i.val → ρ i ≤ dcTotal n := fun i hi => by rw [hz i hi]; omega
  have B1 := setR_ne_le B0 5 (v := 1 * n + 2) (by omega)
  have B2 := setR_ne_le B1 6 (v := 1 * n + 2) (by omega)
  have B3 := setR_ne_le B2 7 (v := ρ2 7 + 1 * ρ2 3) (by
    have a : ρ2 7 = 0 := by simp [ρ2, ρ1, setR, hz 7 (by decide)]
    have b : ρ2 3 = p := by simp [ρ2, ρ1, setR, h3]
    omega)
  have B4 := setR_ne_le B3 7 (v := ρ3 7 + 3 * ρ3 0 + 6) (by
    have a : ρ3 7 = p := by
      dsimp only [ρ3, ρ2, ρ1]; simp [setR, hz 7 (by decide), h3]
    have b : ρ3 0 = n := by simp [ρ3, ρ2, ρ1, setR, h0]
    omega)
  have B5 := setR_ne_le B4 8 (v := ρ4 8 + 1 * ρ4 3) (by
    have a : ρ4 8 = 0 := by dsimp only [ρ4, ρ3, ρ2, ρ1]; simp [setR, hz 8 (by decide)]
    have b : ρ4 3 = p := by simp [ρ4, ρ3, ρ2, ρ1, setR, h3]
    omega)
  have B6 := setR_ne_le B5 8 (v := ρ5 8 + 4 * ρ5 0 + 9) (by
    have a : ρ5 8 = p := by dsimp only [ρ5, ρ4, ρ3, ρ2, ρ1]; simp [setR, hz 8 (by decide), h3]
    have b : ρ5 0 = n := by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR, h0]
    omega)
  have B7 := setR_ne_le B6 9 (v := ρ6 9 + 1 * ρ6 3) (by
    have a : ρ6 9 = 0 := by dsimp only [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; simp [setR, hz 9 (by decide)]
    have b : ρ6 3 = p := by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, h3]
    omega)
  have B8 := setR_ne_le B7 9 (v := ρ7 9 + 1 * ρ7 0 + 2) (by
    have a : ρ7 9 = p := by dsimp only [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; simp [setR, hz 9 (by decide), h3]
    have b : ρ7 0 = n := by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, h0]
    omega)
  have B9 := setR_ne_le B8 10 (v := ρ8 10 + 1 * ρ8 3) (by
    have a : ρ8 10 = 0 := by dsimp only [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; simp [setR, hz 10 (by decide)]
    have b : ρ8 3 = p := by simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, h3]
    omega)
  have B10 := setR_ne_le B9 10 (v := ρ9 10 + 5 * ρ9 0 + 11) (by
    have a : ρ9 10 = p := by dsimp only [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; simp [setR, hz 10 (by decide), h3]
    have b : ρ9 0 = n := by simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, h0]
    omega)
  have B11 := setR_ne_le B10 11 (v := ρ10 11 + 1 * ρ10 3) (by
    have a : ρ10 11 = 0 := by dsimp only [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; simp [setR, hz 11 (by decide)]
    have b : ρ10 3 = p := by simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, h3]
    omega)
  have B12 := setR_ne_le B11 11 (v := ρ11 11 + 5 * ρ11 0 + 11) (by
    have a : ρ11 11 = p := by dsimp only [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; simp [setR, hz 11 (by decide), h3]
    have b : ρ11 0 = n := by simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, h0]
    omega)
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6
    (runs_seq s7 (runs_seq s8 (runs_seq s9 (runs_seq s10 (runs_seq s11 s12))))))))))
  simp only [List.nil_append] at hseq
  refine ⟨ρ12, ?_, ?_, ?_, ?_, ?_, v5, v6, v7, v8, v9, v10, v11, ?_, ?_, ?_, ?_, ?_, B12, runs_mono ?_ hseq⟩
  · simp [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, h0]
  · simp [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, h1]
  · simp [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, h2]
  · simp [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, h3]
  · simp [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, h4]
  · simp [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, hz 12 (by decide)]
  · simp [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, hz 13 (by decide)]
  · simp [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, hz 14 (by decide)]
  · simp [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, hz 15 (by decide)]
  · simp [ρ12, ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, hz 16 (by decide)]
  · have e23 : ρ2 3 = p := by simp [ρ2, ρ1, setR, h3]
    have e43 : ρ4 3 = p := by simp [ρ4, ρ3, ρ2, ρ1, setR, h3]
    have e63 : ρ6 3 = p := by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, h3]
    have e83 : ρ8 3 = p := by simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, h3]
    have e103 : ρ10 3 = p := by simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, h3]
    have e30 : ρ3 0 = n := by simp [ρ3, ρ2, ρ1, setR, h0]
    have e50 : ρ5 0 = n := by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR, h0]
    have e70 : ρ7 0 = n := by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, h0]
    have e90 : ρ9 0 = n := by simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, h0]
    have e110 : ρ11 0 = n := by simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, h0]
    rw [e23, e43, e63, e83, e103, e30, e50, e70, e90, e110]
    exact emitRevSelPrep_budget n p hp

/-- Call of `emitSelGRev` after the reverse-sel setup. -/
private theorem emitRevSelCall_spec (n p : Nat) (ρ : Regs 16)
    (hp : p + divStepSize (n + 1) ≤ dcTotal n)
    (v5 : ρ 5 = n + 2) (v6 : ρ 6 = n + 2)
    (v7 : ρ 7 = p + 3 * (n + 2))
    (v8 : ρ 8 = p + 3 * (n + 2) + 1 + (n + 2))
    (v9 : ρ 9 = p + (n + 2))
    (v10 : ρ 10 = p + 4 * (n + 2) + 1 + (n + 2))
    (v11 : ρ 11 = p + 4 * (n + 2) + 1 + (n + 2))
    (h13 : ρ 13 = 0) (h14 : ρ 14 = 0) (h15 : ρ 15 = 0) (h16 : ρ 16 = 0) :
    Runs [] (emitSelGRev 5 6 7 8 9 10 11 13 14 15 16) ρ 0
      (setR (setR (setR (setR (setR (setR ρ 6 0) 9 p) 11 (p + 4 * (n + 2) + 1)) 5 0)
        8 (p + 3 * (n + 2) + 1)) 10 (p + 4 * (n + 2) + 1)) 0
      (2 * (96 * (p + 3 * (n + 2)) + 17) +
       (n + 2) * (96 * (p + 3 * (n + 2)) + 96 * (p + (n + 2)) +
           96 * (p + 4 * (n + 2) + 1 + (n + 2)) + 50) + 2 +
       (n + 2) * (96 * (p + 3 * (n + 2)) + 96 * (p + 3 * (n + 2) + 1 + (n + 2)) +
           96 * (p + 4 * (n + 2) + 1 + (n + 2)) + 50) + 2)
      (encodeQuantumGates (compile (dcTotal n)
        (selG (p + 3 * (n + 2)) (p + 3 * (n + 2) + 1) p (p + 4 * (n + 2) + 1) (n + 2)).reverse)) := by
  have hM := dcTotal_le_quad n
  have hstep : divStepSize (n + 1) = 5 * n + 11 := by unfold divStepSize; omega
  have hpl := p_le_dcTotal hp
  exact emitSelGRev_spec (m := dcTotal n) (w := []) (5 : Fin 17) 6 7 8 9 10 11 13 14 15 16
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (n + 2) (p + 3 * (n + 2)) (p + 3 * (n + 2) + 1) p (p + 4 * (n + 2) + 1)
    (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)) (by omega) (by omega) ρ 0
    v5 v6 v7 v8 v9 v10 v11 h13 h14 h15 h16

/-- Bound the work registers after the reverse-sel emitter. -/
private theorem emitRevSelPost_bound (n p : Nat) (ρ : Regs 16)
    (hp : p + divStepSize (n + 1) ≤ dcTotal n)
    (hB : ∀ i : Fin 17, 5 ≤ i.val → ρ i ≤ dcTotal n) :
    ∀ i : Fin 17, 5 ≤ i.val →
      setR (setR (setR (setR (setR (setR ρ 6 0) 9 p) 11 (p + 4 * (n + 2) + 1)) 5 0)
        8 (p + 3 * (n + 2) + 1)) 10 (p + 4 * (n + 2) + 1) i ≤ dcTotal n := by
  have hM := dcTotal_le_quad n
  have hstep : divStepSize (n + 1) = 5 * n + 11 := by unfold divStepSize; omega
  have hpl := p_le_dcTotal hp
  have C1 := setR_ne_le hB 6 (v := 0) (by omega)
  have C2 := setR_ne_le C1 9 (v := p) (by omega)
  have C3 := setR_ne_le C2 11 (v := p + 4 * (n + 2) + 1) (by omega)
  have C4 := setR_ne_le C3 5 (v := 0) (by omega)
  have C5 := setR_ne_le C4 8 (v := p + 3 * (n + 2) + 1) (by omega)
  exact setR_ne_le C5 10 (v := p + 4 * (n + 2) + 1) (by omega)

/-- Quadratic bound used by the reverse-sel budget. -/
private theorem emitRevSel_hmul (n p : Nat) (hp : p + divStepSize (n + 1) ≤ dcTotal n) :
    (n + 2) * (96 * (p + 3 * (n + 2)) + 96 * (p + (n + 2)) + 96 * (p + 4 * (n + 2) + 1 + (n + 2)) + 50) +
      (n + 2) * (96 * (p + 3 * (n + 2)) + 96 * (p + 3 * (n + 2) + 1 + (n + 2)) + 96 * (p + 4 * (n + 2) + 1 + (n + 2)) + 50)
      ≤ 120000 * (n + 1) ^ 3 := by
  have hM := dcTotal_le_quad n
  have hstep : divStepSize (n + 1) = 5 * n + 11 := by unfold divStepSize; omega
  have hpl := p_le_dcTotal hp
  have hlin := hn_le_sq n
  have h2 : n + 2 ≤ 2 * (n + 1) := by omega
  have b1 : 96 * (p + 3 * (n + 2)) + 96 * (p + (n + 2)) + 96 * (p + 4 * (n + 2) + 1 + (n + 2)) + 50 ≤ 30000 * (n + 1) ^ 2 := by omega
  have b2 : 96 * (p + 3 * (n + 2)) + 96 * (p + 3 * (n + 2) + 1 + (n + 2)) + 96 * (p + 4 * (n + 2) + 1 + (n + 2)) + 50 ≤ 30000 * (n + 1) ^ 2 := by omega
  have m1 := Nat.mul_le_mul h2 b1
  have m2 := Nat.mul_le_mul h2 b2
  have e1 := two_mul_30000 n
  exact twoMulBound n _ _ _ _ m1 m2 e1 e1

/-- Final budget bound for `emitRevSel_spec`. -/
private theorem emitRevSel_budget (n p : Nat) (hp : p + divStepSize (n + 1) ≤ dcTotal n)
    (hmul :
      (n + 2) * (96 * (p + 3 * (n + 2)) + 96 * (p + (n + 2)) + 96 * (p + 4 * (n + 2) + 1 + (n + 2)) + 50) +
        (n + 2) * (96 * (p + 3 * (n + 2)) + 96 * (p + 3 * (n + 2) + 1 + (n + 2)) + 96 * (p + 4 * (n + 2) + 1 + (n + 2)) + 50)
        ≤ 120000 * (n + 1) ^ 3) :
    20000 * (n + 1) ^ 2 +
      ((2 * (96 * (p + 3 * (n + 2)) + 17) +
        (n + 2) * (96 * (p + 3 * (n + 2)) + 96 * (p + (n + 2)) +
            96 * (p + 4 * (n + 2) + 1 + (n + 2)) + 50) + 2 +
        (n + 2) * (96 * (p + 3 * (n + 2)) + 96 * (p + 3 * (n + 2) + 1 + (n + 2)) +
            96 * (p + 4 * (n + 2) + 1 + (n + 2)) + 50) + 2) +
        (48 * dcTotal n + 16))
      ≤ 150000 * (n + 1) ^ 3 + 100000 * (n + 1) ^ 2 + 15000 := by
  have hM := dcTotal_le_quad n
  have hstep : divStepSize (n + 1) = 5 * n + 11 := by unfold divStepSize; omega
  have hpl := p_le_dcTotal hp
  have hlin := hn_le_sq n
  omega

theorem emitRevSel_spec (n m Rb p kk : Nat) (ρ : Regs 16) (hc : RevLoopRegs n m Rb p kk ρ)
    (hp : p + divStepSize (n + 1) ≤ dcTotal n) :
    ∃ ρ', RevLoopRegs n m Rb p kk ρ' ∧
      Runs [] emitRevSel ρ 0 ρ' 0 (150000 * (n + 1) ^ 3 + 100000 * (n + 1) ^ 2 + 15000)
        (encodeQuantumGates (compile (dcTotal n)
          (selG (p + 3 * (n + 2)) (p + 3 * (n + 2) + 1) p (p + 4 * (n + 2) + 1) (n + 2)).reverse)) := by
  obtain ⟨ρ12, r0, r1, r2, r3, r4, v5, v6, v7, v8, v9, v10, v11, z12, z13, z14, z15, z16, hB, sPrep⟩ :=
    emitRevSelPrep_spec n m Rb p kk ρ hc hp
  have sCall := emitRevSelCall_spec n p ρ12 hp v5 v6 v7 v8 v9 v10 v11 z13 z14 z15 z16
  set ρ13 := setR (setR (setR (setR (setR (setR ρ12 6 0) 9 p) 11 (p + 4 * (n + 2) + 1)) 5 0)
    8 (p + 3 * (n + 2) + 1)) 10 (p + 4 * (n + 2) + 1)
  have C6 := emitRevSelPost_bound n p ρ12 hp hB
  obtain ⟨ρF, hF, sz⟩ := zeroWork5to12_spec n m Rb p kk ρ13
    (by simp [ρ13, setR, r0]) (by simp [ρ13, setR, r1]) (by simp [ρ13, setR, r2])
    (by simp [ρ13, setR, r3]) (by simp [ρ13, setR, r4])
    (by simp [ρ13, setR, z13]) (by simp [ρ13, setR, z14])
    (by simp [ρ13, setR, z15]) (by simp [ρ13, setR, z16])
    (dcTotal n) C6
  have hseq := runs_seq sPrep (runs_seq sCall sz)
  simp only [List.nil_append, List.append_nil] at hseq
  refine ⟨ρF, hF, runs_mono ?_ hseq⟩
  exact emitRevSel_budget n p hp (emitRevSel_hmul n p hp)


/-- Register-setup prefix of `emitRevAdd`. -/
private def emitRevAddPrep : Stmt 16 :=
  .seq (addLin 0 5 12 1 2)
  (.seq (addCopies 3 6 12 1)
  (.seq (addLin 0 6 12 1 2)
  (.seq (addCopies 3 7 12 1)
  (.seq (addLin 0 7 12 2 4)
  (.seq (addCopies 3 8 12 1)
  (.seq (addLin 0 8 12 3 6)
  (.seq (addCopies 3 9 12 1)
  (.seq (addLin 0 9 12 3 7)
  (.seq (addCopies 3 10 12 1)
  (addLin 0 10 12 4 9))))))))))

/-- Reverse of `addG p (p + (n+2)) (p + 2*(n+2)) (p + 3*(n+2) + 1) (n + 2)`. -/
def emitRevAdd : Stmt 16 :=
  .seq emitRevAddPrep (.seq (emitAddGRev 5 6 7 8 9 10 13 14 15 16) zeroWork5to12)

/-- Budget of the reverse-add register setup. -/
private theorem emitRevAddPrep_budget (n p : Nat)
    (hp : p + divStepSize (n + 1) ≤ dcTotal n) :
    1 * (16 * n + 10) + 2 * 2 + 2 +
      (1 * (16 * p + 10) + 1 +
        (1 * (16 * n + 10) + 2 * 2 + 2 +
          (1 * (16 * p + 10) + 1 +
            (2 * (16 * n + 10) + 2 * 4 + 2 +
              (1 * (16 * p + 10) + 1 +
                (3 * (16 * n + 10) + 2 * 6 + 2 +
                  (1 * (16 * p + 10) + 1 +
                    (3 * (16 * n + 10) + 2 * 7 + 2 +
                      (1 * (16 * p + 10) + 1 +
                        (4 * (16 * n + 10) + 2 * 9 + 2))))))))))
      ≤ 20000 * (n + 1) ^ 2 := by
  have hM := dcTotal_le_quad n
  have hstep : divStepSize (n + 1) = 5 * n + 11 := by unfold divStepSize; omega
  have hpl := p_le_dcTotal hp
  have hlin := hn_le_sq n
  omega

/-- Setup of the reverse-add address registers. -/
private theorem emitRevAddPrep_spec (n m Rb p kk : Nat) (ρ : Regs 16)
    (hc : RevLoopRegs n m Rb p kk ρ)
    (hp : p + divStepSize (n + 1) ≤ dcTotal n) :
    ∃ ρ',
      ρ' 0 = n ∧ ρ' 1 = m ∧ ρ' 2 = Rb ∧ ρ' 3 = p ∧ ρ' 4 = kk ∧
      ρ' 5 = n + 2 ∧
      ρ' 6 = p + (n + 2) ∧
      ρ' 7 = p + (n + 2) + (n + 2) ∧
      ρ' 8 = p + 2 * (n + 2) + (n + 2) ∧
      ρ' 9 = p + 2 * (n + 2) + 1 + (n + 2) ∧
      ρ' 10 = p + 3 * (n + 2) + 1 + (n + 2) ∧
      ρ' 11 = 0 ∧ ρ' 12 = 0 ∧ ρ' 13 = 0 ∧ ρ' 14 = 0 ∧ ρ' 15 = 0 ∧ ρ' 16 = 0 ∧
      (∀ i : Fin 17, 5 ≤ i.val → ρ' i ≤ dcTotal n) ∧
      Runs [] emitRevAddPrep ρ 0 ρ' 0 (20000 * (n + 1) ^ 2) [] := by
  have hM := dcTotal_le_quad n
  have hstep : divStepSize (n + 1) = 5 * n + 11 := by unfold divStepSize; omega
  have hpl := p_le_dcTotal hp
  have hlin := hn_le_sq n
  obtain ⟨h0, h1, h2, h3, h4, hz⟩ := hc
  have s1 := addLin_zero 5 12 (by decide) (by decide) (by decide) 1 2 n ρ h0 (hz 5 (by decide)) (hz 12 (by decide))
  set ρ1 := setR ρ 5 (1 * n + 2)
  have s2 := addCopies_spec (w := []) (3 : Fin 17) 6 12 (by decide) (by decide) (by decide) 1 ρ1 0
    (by simp [ρ1, setR_other, hz 12 (by decide)])
  set ρ2 := setR ρ1 6 (ρ1 6 + 1 * ρ1 3)
  have s3 := addLin_spec (w := []) (0 : Fin 17) 6 12 (by decide) (by decide) (by decide) 1 2 ρ2 0
    (by simp [ρ2, ρ1, setR_other, hz 12 (by decide)])
  set ρ3 := setR ρ2 6 (ρ2 6 + 1 * ρ2 0 + 2)
  have s4 := addCopies_spec (w := []) (3 : Fin 17) 7 12 (by decide) (by decide) (by decide) 1 ρ3 0
    (by simp [ρ3, ρ2, ρ1, setR_other, hz 12 (by decide)])
  set ρ4 := setR ρ3 7 (ρ3 7 + 1 * ρ3 3)
  have s5 := addLin_spec (w := []) (0 : Fin 17) 7 12 (by decide) (by decide) (by decide) 2 4 ρ4 0
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 12 (by decide)])
  set ρ5 := setR ρ4 7 (ρ4 7 + 2 * ρ4 0 + 4)
  have s6 := addCopies_spec (w := []) (3 : Fin 17) 8 12 (by decide) (by decide) (by decide) 1 ρ5 0
    (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 12 (by decide)])
  set ρ6 := setR ρ5 8 (ρ5 8 + 1 * ρ5 3)
  have s7 := addLin_spec (w := []) (0 : Fin 17) 8 12 (by decide) (by decide) (by decide) 3 6 ρ6 0
    (by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 12 (by decide)])
  set ρ7 := setR ρ6 8 (ρ6 8 + 3 * ρ6 0 + 6)
  have s8 := addCopies_spec (w := []) (3 : Fin 17) 9 12 (by decide) (by decide) (by decide) 1 ρ7 0
    (by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 12 (by decide)])
  set ρ8 := setR ρ7 9 (ρ7 9 + 1 * ρ7 3)
  have s9 := addLin_spec (w := []) (0 : Fin 17) 9 12 (by decide) (by decide) (by decide) 3 7 ρ8 0
    (by simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 12 (by decide)])
  set ρ9 := setR ρ8 9 (ρ8 9 + 3 * ρ8 0 + 7)
  have s10 := addCopies_spec (w := []) (3 : Fin 17) 10 12 (by decide) (by decide) (by decide) 1 ρ9 0
    (by simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 12 (by decide)])
  set ρ10 := setR ρ9 10 (ρ9 10 + 1 * ρ9 3)
  have s11 := addLin_spec (w := []) (0 : Fin 17) 10 12 (by decide) (by decide) (by decide) 4 9 ρ10 0
    (by simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 12 (by decide)])
  set ρ11 := setR ρ10 10 (ρ10 10 + 4 * ρ10 0 + 9)
  have v5 : ρ11 5 = n + 2 := by simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, setR_same]
  have v6 : ρ11 6 = p + (n + 2) := by
    dsimp only [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; simp [setR, hz 6 (by decide), h3, h0]; omega
  have v7 : ρ11 7 = p + (n + 2) + (n + 2) := by
    dsimp only [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; simp [setR, hz 7 (by decide), h3, h0]; omega
  have v8 : ρ11 8 = p + 2 * (n + 2) + (n + 2) := by
    dsimp only [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; simp [setR, hz 8 (by decide), h3, h0]; omega
  have v9 : ρ11 9 = p + 2 * (n + 2) + 1 + (n + 2) := by
    dsimp only [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; simp [setR, hz 9 (by decide), h3, h0]; omega
  have v10 : ρ11 10 = p + 3 * (n + 2) + 1 + (n + 2) := by
    dsimp only [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; simp [setR, hz 10 (by decide), h3, h0]; omega
  have B0 : ∀ i : Fin 17, 5 ≤ i.val → ρ i ≤ dcTotal n := fun i hi => by rw [hz i hi]; omega
  have B1 := setR_ne_le B0 5 (v := 1 * n + 2) (by omega)
  have B2 := setR_ne_le B1 6 (v := ρ1 6 + 1 * ρ1 3) (by
    have a : ρ1 6 = 0 := by dsimp only [ρ1]; simp [setR, hz 6 (by decide)]
    have b : ρ1 3 = p := by simp [ρ1, setR, h3]
    omega)
  have B3 := setR_ne_le B2 6 (v := ρ2 6 + 1 * ρ2 0 + 2) (by
    have a : ρ2 6 = p := by dsimp only [ρ2, ρ1]; simp [setR, hz 6 (by decide), h3]
    have b : ρ2 0 = n := by simp [ρ2, ρ1, setR, h0]
    omega)
  have B4 := setR_ne_le B3 7 (v := ρ3 7 + 1 * ρ3 3) (by
    have a : ρ3 7 = 0 := by dsimp only [ρ3, ρ2, ρ1]; simp [setR, hz 7 (by decide)]
    have b : ρ3 3 = p := by simp [ρ3, ρ2, ρ1, setR, h3]
    omega)
  have B5 := setR_ne_le B4 7 (v := ρ4 7 + 2 * ρ4 0 + 4) (by
    have a : ρ4 7 = p := by dsimp only [ρ4, ρ3, ρ2, ρ1]; simp [setR, hz 7 (by decide), h3]
    have b : ρ4 0 = n := by simp [ρ4, ρ3, ρ2, ρ1, setR, h0]
    omega)
  have B6 := setR_ne_le B5 8 (v := ρ5 8 + 1 * ρ5 3) (by
    have a : ρ5 8 = 0 := by dsimp only [ρ5, ρ4, ρ3, ρ2, ρ1]; simp [setR, hz 8 (by decide)]
    have b : ρ5 3 = p := by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR, h3]
    omega)
  have B7 := setR_ne_le B6 8 (v := ρ6 8 + 3 * ρ6 0 + 6) (by
    have a : ρ6 8 = p := by dsimp only [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; simp [setR, hz 8 (by decide), h3]
    have b : ρ6 0 = n := by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, h0]
    omega)
  have B8 := setR_ne_le B7 9 (v := ρ7 9 + 1 * ρ7 3) (by
    have a : ρ7 9 = 0 := by dsimp only [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; simp [setR, hz 9 (by decide)]
    have b : ρ7 3 = p := by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, h3]
    omega)
  have B9 := setR_ne_le B8 9 (v := ρ8 9 + 3 * ρ8 0 + 7) (by
    have a : ρ8 9 = p := by dsimp only [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; simp [setR, hz 9 (by decide), h3]
    have b : ρ8 0 = n := by simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, h0]
    omega)
  have B10 := setR_ne_le B9 10 (v := ρ9 10 + 1 * ρ9 3) (by
    have a : ρ9 10 = 0 := by dsimp only [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; simp [setR, hz 10 (by decide)]
    have b : ρ9 3 = p := by simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, h3]
    omega)
  have B11 := setR_ne_le B10 10 (v := ρ10 10 + 4 * ρ10 0 + 9) (by
    have a : ρ10 10 = p := by dsimp only [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; simp [setR, hz 10 (by decide), h3]
    have b : ρ10 0 = n := by simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, h0]
    omega)
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6
    (runs_seq s7 (runs_seq s8 (runs_seq s9 (runs_seq s10 s11)))))))))
  simp only [List.nil_append] at hseq
  refine ⟨ρ11, ?_, ?_, ?_, ?_, ?_, v5, v6, v7, v8, v9, v10, ?_, ?_, ?_, ?_, ?_, ?_, B11, runs_mono ?_ hseq⟩
  · simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, h0]
  · simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, h1]
  · simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, h2]
  · simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, h3]
  · simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, h4]
  · simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, hz 11 (by decide)]
  · simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, hz 12 (by decide)]
  · simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, hz 13 (by decide)]
  · simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, hz 14 (by decide)]
  · simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, hz 15 (by decide)]
  · simp [ρ11, ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, hz 16 (by decide)]
  · have e13 : ρ1 3 = p := by simp [ρ1, setR, h3]
    have e33 : ρ3 3 = p := by simp [ρ3, ρ2, ρ1, setR, h3]
    have e53 : ρ5 3 = p := by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR, h3]
    have e73 : ρ7 3 = p := by simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, h3]
    have e93 : ρ9 3 = p := by simp [ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, h3]
    have e20 : ρ2 0 = n := by simp [ρ2, ρ1, setR, h0]
    have e40 : ρ4 0 = n := by simp [ρ4, ρ3, ρ2, ρ1, setR, h0]
    have e60 : ρ6 0 = n := by simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, h0]
    have e80 : ρ8 0 = n := by simp [ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, h0]
    have e100 : ρ10 0 = n := by simp [ρ10, ρ9, ρ8, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR, h0]
    rw [e13, e33, e53, e73, e93, e20, e40, e60, e80, e100]
    exact emitRevAddPrep_budget n p hp

/-- Call of `emitAddGRev` after the reverse-add setup. -/
private theorem emitRevAddCall_spec (n p : Nat) (ρ : Regs 16)
    (hp : p + divStepSize (n + 1) ≤ dcTotal n)
    (v5 : ρ 5 = n + 2)
    (v6 : ρ 6 = p + (n + 2))
    (v7 : ρ 7 = p + (n + 2) + (n + 2))
    (v8 : ρ 8 = p + 2 * (n + 2) + (n + 2))
    (v9 : ρ 9 = p + 2 * (n + 2) + 1 + (n + 2))
    (v10 : ρ 10 = p + 3 * (n + 2) + 1 + (n + 2))
    (h13 : ρ 13 = 0) (h14 : ρ 14 = 0) (h15 : ρ 15 = 0) (h16 : ρ 16 = 0) :
    Runs [] (emitAddGRev 5 6 7 8 9 10 13 14 15 16) ρ 0
      (setR (setR (setR (setR (setR (setR ρ 5 0) 6 p) 7 (p + (n + 2))) 8 (p + 2 * (n + 2)))
        9 (p + 2 * (n + 2) + 1)) 10 (p + 3 * (n + 2) + 1)) 0
      ((n + 2) * (384 * (p + (n + 2)) + 384 * (p + (n + 2) + (n + 2)) +
          672 * (p + 2 * (n + 2) + 1 + (n + 2)) + 384 * (p + 3 * (n + 2) + 1 + (n + 2)) + 300) + 2)
      (encodeQuantumGates (compile (dcTotal n)
        (addG p (p + (n + 2)) (p + 2 * (n + 2)) (p + 3 * (n + 2) + 1) (n + 2)).reverse)) := by
  have hM := dcTotal_le_quad n
  have hstep : divStepSize (n + 1) = 5 * n + 11 := by unfold divStepSize; omega
  have hpl := p_le_dcTotal hp
  exact emitAddGRev_spec (m := dcTotal n) (w := []) (5 : Fin 17) 6 7 8 9 10 13 14 15 16
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (n + 2) p (p + (n + 2)) (p + 2 * (n + 2)) (p + 3 * (n + 2) + 1)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ρ 0
    v5 v6 v7 v8 v9 v10 h13 h14 h15 h16

/-- Bound the work registers after the reverse-add emitter. -/
private theorem emitRevAddPost_bound (n p : Nat) (ρ : Regs 16)
    (hp : p + divStepSize (n + 1) ≤ dcTotal n)
    (hB : ∀ i : Fin 17, 5 ≤ i.val → ρ i ≤ dcTotal n) :
    ∀ i : Fin 17, 5 ≤ i.val →
      setR (setR (setR (setR (setR (setR ρ 5 0) 6 p) 7 (p + (n + 2))) 8 (p + 2 * (n + 2)))
        9 (p + 2 * (n + 2) + 1)) 10 (p + 3 * (n + 2) + 1) i ≤ dcTotal n := by
  have hM := dcTotal_le_quad n
  have hstep : divStepSize (n + 1) = 5 * n + 11 := by unfold divStepSize; omega
  have hpl := p_le_dcTotal hp
  have C1 := setR_ne_le hB 5 (v := 0) (by omega)
  have C2 := setR_ne_le C1 6 (v := p) (by omega)
  have C3 := setR_ne_le C2 7 (v := p + (n + 2)) (by omega)
  have C4 := setR_ne_le C3 8 (v := p + 2 * (n + 2)) (by omega)
  have C5 := setR_ne_le C4 9 (v := p + 2 * (n + 2) + 1) (by omega)
  exact setR_ne_le C5 10 (v := p + 3 * (n + 2) + 1) (by omega)

/-- Quadratic bound used by the reverse-add budget. -/
private theorem emitRevAdd_hmul (n p : Nat) (hp : p + divStepSize (n + 1) ≤ dcTotal n) :
    (n + 2) * (384 * (p + (n + 2)) + 384 * (p + (n + 2) + (n + 2)) +
      672 * (p + 2 * (n + 2) + 1 + (n + 2)) + 384 * (p + 3 * (n + 2) + 1 + (n + 2)) + 300) ≤
      300000 * (n + 1) ^ 3 := by
  have hM := dcTotal_le_quad n
  have hstep : divStepSize (n + 1) = 5 * n + 11 := by unfold divStepSize; omega
  have hpl := p_le_dcTotal hp
  have hlin := hn_le_sq n
  have h2 : n + 2 ≤ 2 * (n + 1) := by omega
  have b1 : 384 * (p + (n + 2)) + 384 * (p + (n + 2) + (n + 2)) +
      672 * (p + 2 * (n + 2) + 1 + (n + 2)) + 384 * (p + 3 * (n + 2) + 1 + (n + 2)) + 300 ≤
      150000 * (n + 1) ^ 2 := by omega
  have m1 := Nat.mul_le_mul h2 b1
  have e1 : (2 * (n + 1)) * (150000 * (n + 1) ^ 2) = 300000 * (n + 1) ^ 3 := by
    rw [Nat.pow_succ', Nat.mul_mul_mul_comm, ← Nat.mul_assoc, ← Nat.mul_assoc]
    simp [Nat.pow_succ, Nat.mul_assoc]
  omega

/-- Final budget bound for `emitRevAdd_spec`. -/
private theorem emitRevAdd_budget (n p : Nat) (hp : p + divStepSize (n + 1) ≤ dcTotal n)
    (hmul :
      (n + 2) * (384 * (p + (n + 2)) + 384 * (p + (n + 2) + (n + 2)) +
        672 * (p + 2 * (n + 2) + 1 + (n + 2)) + 384 * (p + 3 * (n + 2) + 1 + (n + 2)) + 300) ≤
        300000 * (n + 1) ^ 3) :
    20000 * (n + 1) ^ 2 +
      (((n + 2) * (384 * (p + (n + 2)) + 384 * (p + (n + 2) + (n + 2)) +
          672 * (p + 2 * (n + 2) + 1 + (n + 2)) + 384 * (p + 3 * (n + 2) + 1 + (n + 2)) + 300) + 2) +
        (48 * dcTotal n + 16))
      ≤ 350000 * (n + 1) ^ 3 + 100000 * (n + 1) ^ 2 + 20000 := by
  have hM := dcTotal_le_quad n
  have hstep : divStepSize (n + 1) = 5 * n + 11 := by unfold divStepSize; omega
  have hpl := p_le_dcTotal hp
  have hlin := hn_le_sq n
  omega

theorem emitRevAdd_spec (n m Rb p kk : Nat) (ρ : Regs 16) (hc : RevLoopRegs n m Rb p kk ρ)
    (hp : p + divStepSize (n + 1) ≤ dcTotal n) :
    ∃ ρ', RevLoopRegs n m Rb p kk ρ' ∧
      Runs [] emitRevAdd ρ 0 ρ' 0 (350000 * (n + 1) ^ 3 + 100000 * (n + 1) ^ 2 + 20000)
        (encodeQuantumGates (compile (dcTotal n)
          (addG p (p + (n + 2)) (p + 2 * (n + 2)) (p + 3 * (n + 2) + 1) (n + 2)).reverse)) := by
  obtain ⟨ρ11, r0, r1, r2, r3, r4, v5, v6, v7, v8, v9, v10, z11, z12, z13, z14, z15, z16, hB, sPrep⟩ :=
    emitRevAddPrep_spec n m Rb p kk ρ hc hp
  have sCall := emitRevAddCall_spec n p ρ11 hp v5 v6 v7 v8 v9 v10 z13 z14 z15 z16
  set ρ12 := setR (setR (setR (setR (setR (setR ρ11 5 0) 6 p) 7 (p + (n + 2))) 8 (p + 2 * (n + 2)))
    9 (p + 2 * (n + 2) + 1)) 10 (p + 3 * (n + 2) + 1)
  have C6 := emitRevAddPost_bound n p ρ11 hp hB
  obtain ⟨ρF, hF, sz⟩ := zeroWork5to12_spec n m Rb p kk ρ12
    (by simp [ρ12, setR, r0]) (by simp [ρ12, setR, r1]) (by simp [ρ12, setR, r2])
    (by simp [ρ12, setR, r3]) (by simp [ρ12, setR, r4])
    (by simp [ρ12, setR, z13]) (by simp [ρ12, setR, z14])
    (by simp [ρ12, setR, z15]) (by simp [ρ12, setR, z16])
    (dcTotal n) C6
  have hseq := runs_seq sPrep (runs_seq sCall sz)
  simp only [List.nil_append, List.append_nil] at hseq
  refine ⟨ρF, hF, runs_mono ?_ hseq⟩
  exact emitRevAdd_budget n p hp (emitRevAdd_hmul n p hp)


/-- Reverse of the `[.x (p + 2 * (n + 2))]` gate inside `geqG`. -/
def emitRevX : Stmt 16 :=
  .seq (addCopies 3 5 12 1)
  (.seq (addLin 0 5 12 2 4)
  (.seq (emitQX 5 13 14 15 16) zeroWork5to12))

theorem emitRevX_spec (n m Rb p kk : Nat) (ρ : Regs 16) (hc : RevLoopRegs n m Rb p kk ρ)
    (hp : p + divStepSize (n + 1) ≤ dcTotal n) :
    ∃ ρ', RevLoopRegs n m Rb p kk ρ' ∧
      Runs [] emitRevX ρ 0 ρ' 0 (20000 * (n + 1) ^ 2 + 2000)
        (encodeQuantumGates (compile (dcTotal n) [AG.x (p + 2 * (n + 2))])) := by
  have hM := dcTotal_le_quad n
  have hstep : divStepSize (n + 1) = 5 * n + 11 := by unfold divStepSize; omega
  have hpl := p_le_dcTotal hp
  obtain ⟨h0, h1, h2, h3, h4, hz⟩ := hc
  have s1 := addCopies_spec (w := []) (3 : Fin 17) 5 12 (by decide) (by decide) (by decide) 1 ρ 0 (hz 12 (by decide))
  set ρ1 := setR ρ 5 (ρ 5 + 1 * ρ 3)
  have s2 := addLin_spec (w := []) (0 : Fin 17) 5 12 (by decide) (by decide) (by decide) 2 4 ρ1 0
    (by simp [ρ1, setR_other, hz 12 (by decide)])
  set ρ2 := setR ρ1 5 (ρ1 5 + 2 * ρ1 0 + 4)
  have v5 : ρ2 5 = p + 2 * (n + 2) := by
    dsimp only [ρ2, ρ1]; simp [setR, hz 5 (by decide), h3, h0]; omega
  have s3 := emitQX_spec (m := dcTotal n) (w := []) (5 : Fin 17) 13 14 15 16 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ρ2 0
    (by simp [ρ2, ρ1, setR_other, hz 13 (by decide)])
    (by simp [ρ2, ρ1, setR_other, hz 14 (by decide)])
    (by simp [ρ2, ρ1, setR_other, hz 15 (by decide)])
    (by simp [ρ2, ρ1, setR_other, hz 16 (by decide)])
    (tw := ⟨p + 2 * (n + 2), p_add_lt_dcTotal (k := 2 * (n + 2)) (by omega) hp⟩) v5
  have B0 : ∀ i : Fin 17, 5 ≤ i.val → ρ i ≤ dcTotal n := fun i hi => by rw [hz i hi]; omega
  have B1 := setR_ne_le B0 5 (v := ρ 5 + 1 * ρ 3) (by have a := hz 5 (by decide); omega)
  have B2 := setR_ne_le B1 5 (v := ρ1 5 + 2 * ρ1 0 + 4) (by
    have a : ρ1 5 = p := by dsimp only [ρ1]; simp [setR, hz 5 (by decide), h3]
    have b : ρ1 0 = n := by simp [ρ1, setR, h0]
    omega)
  obtain ⟨ρF, hF, sz⟩ := zeroWork5to12_spec n m Rb p kk ρ2
    (by dsimp only [ρ2, ρ1]; simp [setR, h0]) (by dsimp only [ρ2, ρ1]; simp [setR, h1])
    (by dsimp only [ρ2, ρ1]; simp [setR, h2]) (by dsimp only [ρ2, ρ1]; simp [setR, h3])
    (by dsimp only [ρ2, ρ1]; simp [setR, h4])
    (by dsimp only [ρ2, ρ1]; simp [setR, hz 13 (by decide)])
    (by dsimp only [ρ2, ρ1]; simp [setR, hz 14 (by decide)])
    (by dsimp only [ρ2, ρ1]; simp [setR, hz 15 (by decide)])
    (by dsimp only [ρ2, ρ1]; simp [setR, hz 16 (by decide)])
    (dcTotal n) B2
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 sz))
  simp only [List.nil_append, List.append_nil] at hseq
  have hout : encodeQuantumGate (QGate.x ⟨p + 2 * (n + 2), p_add_lt_dcTotal (k := 2 * (n + 2)) (by omega) hp⟩) =
      encodeQuantumGates (compile (dcTotal n) [AG.x (p + 2 * (n + 2))]) := by
    rw [encodeQuantumGates_compile_x (m := dcTotal n) (L := []) (p_add_lt_dcTotal (k := 2 * (n + 2)) (by omega) hp)]
    simp [compile, encodeQuantumGates]
  rw [hout] at hseq
  refine ⟨ρF, hF, runs_mono ?_ hseq⟩
  have hlin := hn_le_sq n
  have c10 : ρ1 0 = n := by simp [ρ1, setR, h0]
  rw [h3, c10]
  omega

/-- Reverse of `notG (p + (n + 2)) (n + 2)`. -/
def emitRevNot : Stmt 16 :=
  .seq (addLin 0 5 12 1 2)
  (.seq (addCopies 3 6 12 1)
  (.seq (addLin 0 6 12 2 4)
  (.seq (emitNotGRev 5 6 13 14 15 16) zeroWork5to12)))

theorem emitRevNot_spec (n m Rb p kk : Nat) (ρ : Regs 16) (hc : RevLoopRegs n m Rb p kk ρ)
    (hp : p + divStepSize (n + 1) ≤ dcTotal n) :
    ∃ ρ', RevLoopRegs n m Rb p kk ρ' ∧
      Runs [] emitRevNot ρ 0 ρ' 0 (40000 * (n + 1) ^ 3 + 40000 * (n + 1) ^ 2 + 5000)
        (encodeQuantumGates (compile (dcTotal n) (notG (p + (n + 2)) (n + 2)).reverse)) := by
  have hM := dcTotal_le_quad n
  have hstep : divStepSize (n + 1) = 5 * n + 11 := by unfold divStepSize; omega
  have hpl := p_le_dcTotal hp
  obtain ⟨h0, h1, h2, h3, h4, hz⟩ := hc
  have s1 := addLin_zero 5 12 (by decide) (by decide) (by decide) 1 2 n ρ h0 (hz 5 (by decide)) (hz 12 (by decide))
  set ρ1 := setR ρ 5 (1 * n + 2)
  have s2 := addCopies_spec (w := []) (3 : Fin 17) 6 12 (by decide) (by decide) (by decide) 1 ρ1 0
    (by simp [ρ1, setR_other, hz 12 (by decide)])
  set ρ2 := setR ρ1 6 (ρ1 6 + 1 * ρ1 3)
  have s3 := addLin_spec (w := []) (0 : Fin 17) 6 12 (by decide) (by decide) (by decide) 2 4 ρ2 0
    (by simp [ρ2, ρ1, setR_other, hz 12 (by decide)])
  set ρ3 := setR ρ2 6 (ρ2 6 + 2 * ρ2 0 + 4)
  have v5 : ρ3 5 = n + 2 := by simp [ρ3, ρ2, ρ1, setR_other, setR_same]
  have v6 : ρ3 6 = p + (n + 2) + (n + 2) := by
    dsimp only [ρ3, ρ2, ρ1]; simp [setR, hz 6 (by decide), h3, h0]; omega
  have s4 := emitNotGRev_spec (m := dcTotal n) (w := []) (5 : Fin 17) 6 13 14 15 16
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (n + 2) (p + (n + 2)) (by omega) ρ3 0 v5 v6
    (by simp [ρ3, ρ2, ρ1, setR_other, hz 13 (by decide)])
    (by simp [ρ3, ρ2, ρ1, setR_other, hz 14 (by decide)])
    (by simp [ρ3, ρ2, ρ1, setR_other, hz 15 (by decide)])
    (by simp [ρ3, ρ2, ρ1, setR_other, hz 16 (by decide)])
  set ρ4 := setR (setR ρ3 5 0) 6 (p + (n + 2))
  have B0 : ∀ i : Fin 17, 5 ≤ i.val → ρ i ≤ dcTotal n := fun i hi => by rw [hz i hi]; omega
  have B1 := setR_ne_le B0 5 (v := 1 * n + 2) (by omega)
  have B2 := setR_ne_le B1 6 (v := ρ1 6 + 1 * ρ1 3) (by
    have a : ρ1 6 = 0 := by dsimp only [ρ1]; simp [setR, hz 6 (by decide)]
    have b : ρ1 3 = p := by simp [ρ1, setR, h3]
    omega)
  have B3 := setR_ne_le B2 6 (v := ρ2 6 + 2 * ρ2 0 + 4) (by
    have a : ρ2 6 = p := by dsimp only [ρ2, ρ1]; simp [setR, hz 6 (by decide), h3]
    have b : ρ2 0 = n := by simp [ρ2, ρ1, setR, h0]
    omega)
  have C1 := setR_ne_le B3 5 (v := 0) (by omega)
  have C2 := setR_ne_le C1 6 (v := p + (n + 2)) (by omega)
  obtain ⟨ρF, hF, sz⟩ := zeroWork5to12_spec n m Rb p kk ρ4
    (by dsimp only [ρ4, ρ3, ρ2, ρ1]; simp [setR, h0]) (by dsimp only [ρ4, ρ3, ρ2, ρ1]; simp [setR, h1])
    (by dsimp only [ρ4, ρ3, ρ2, ρ1]; simp [setR, h2]) (by dsimp only [ρ4, ρ3, ρ2, ρ1]; simp [setR, h3])
    (by dsimp only [ρ4, ρ3, ρ2, ρ1]; simp [setR, h4])
    (by dsimp only [ρ4, ρ3, ρ2, ρ1]; simp [setR, hz 13 (by decide)])
    (by dsimp only [ρ4, ρ3, ρ2, ρ1]; simp [setR, hz 14 (by decide)])
    (by dsimp only [ρ4, ρ3, ρ2, ρ1]; simp [setR, hz 15 (by decide)])
    (by dsimp only [ρ4, ρ3, ρ2, ρ1]; simp [setR, hz 16 (by decide)])
    (dcTotal n) C2
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 sz)))
  simp only [List.nil_append, List.append_nil] at hseq
  refine ⟨ρF, hF, runs_mono ?_ hseq⟩
  have hlin := hn_le_sq n
  have c13 : ρ1 3 = p := by simp [ρ1, setR, h3]
  have c20 : ρ2 0 = n := by simp [ρ2, ρ1, setR, h0]
  rw [c13, c20]
  have hmul : (n + 2) * (96 * (p + (n + 2) + (n + 2)) + 30) ≤ 30000 * (n + 1) ^ 3 := by
    have h2 : n + 2 ≤ 2 * (n + 1) := by omega
    have b1 : 96 * (p + (n + 2) + (n + 2)) + 30 ≤ 15000 * (n + 1) ^ 2 := by omega
    have m1 := Nat.mul_le_mul h2 b1
    have e1 : (2 * (n + 1)) * (15000 * (n + 1) ^ 2) = 30000 * (n + 1) ^ 3 := by
      rw [Nat.pow_succ', Nat.mul_mul_mul_comm, ← Nat.mul_assoc, ← Nat.mul_assoc]
      simp [Nat.pow_succ, Nat.mul_assoc]
    omega
  omega


/-- Reverse of `copyG (2 * n + 4) (p + (n + 2)) (n + 2)` (the geq copy). -/
def emitRevGeqCopy : Stmt 16 :=
  .seq (addLin 0 5 12 1 2)
  (.seq (addLin 0 6 12 3 6)
  (.seq (addCopies 3 7 12 1)
  (.seq (addLin 0 7 12 2 4)
  (.seq (emitCopyGRev 5 6 7 13 14 15 16) zeroWork5to12))))

theorem emitRevGeqCopy_spec (n m Rb p kk : Nat) (ρ : Regs 16) (hc : RevLoopRegs n m Rb p kk ρ)
    (hp : p + divStepSize (n + 1) ≤ dcTotal n) (hplo : 15 * n + 34 ≤ p) :
    ∃ ρ', RevLoopRegs n m Rb p kk ρ' ∧
      Runs [] emitRevGeqCopy ρ 0 ρ' 0 (40000 * (n + 1) ^ 3 + 40000 * (n + 1) ^ 2 + 5000)
        (encodeQuantumGates (compile (dcTotal n) (copyG (2 * n + 4) (p + (n + 2)) (n + 2)).reverse)) := by
  have hM := dcTotal_le_quad n
  have hstep : divStepSize (n + 1) = 5 * n + 11 := by unfold divStepSize; omega
  have hpl := p_le_dcTotal hp
  obtain ⟨h0, h1, h2, h3, h4, hz⟩ := hc
  have s1 := addLin_zero 5 12 (by decide) (by decide) (by decide) 1 2 n ρ h0 (hz 5 (by decide)) (hz 12 (by decide))
  set ρ1 := setR ρ 5 (1 * n + 2)
  have s2 := addLin_zero 6 12 (by decide) (by decide) (by decide) 3 6 n ρ1
    (by simp [ρ1, setR_other, h0]) (by simp [ρ1, setR_other, hz 6 (by decide)]) (by simp [ρ1, setR_other, hz 12 (by decide)])
  set ρ2 := setR ρ1 6 (3 * n + 6)
  have s3 := addCopies_spec (w := []) (3 : Fin 17) 7 12 (by decide) (by decide) (by decide) 1 ρ2 0
    (by simp [ρ2, ρ1, setR_other, hz 12 (by decide)])
  set ρ3 := setR ρ2 7 (ρ2 7 + 1 * ρ2 3)
  have s4 := addLin_spec (w := []) (0 : Fin 17) 7 12 (by decide) (by decide) (by decide) 2 4 ρ3 0
    (by simp [ρ3, ρ2, ρ1, setR_other, hz 12 (by decide)])
  set ρ4 := setR ρ3 7 (ρ3 7 + 2 * ρ3 0 + 4)
  have v5 : ρ4 5 = n + 2 := by simp [ρ4, ρ3, ρ2, ρ1, setR_other, setR_same]
  have v6 : ρ4 6 = 2 * n + 4 + (n + 2) := by simp [ρ4, ρ3, ρ2, setR_other, setR_same]; omega
  have v7 : ρ4 7 = p + (n + 2) + (n + 2) := by
    dsimp only [ρ4, ρ3, ρ2, ρ1]; simp [setR, hz 7 (by decide), h3, h0]; omega
  have s5 := emitCopyGRev_spec (m := dcTotal n) (w := []) (5 : Fin 17) 6 7 13 14 15 16
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (n + 2) (2 * n + 4) (p + (n + 2)) (by omega) (by have := p_add_le_dcTotal (k := 2 * (n + 2)) (by omega) hp; omega)
    (by omega) ρ4 0 v5 v6 v7
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 13 (by decide)])
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 14 (by decide)])
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 15 (by decide)])
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 16 (by decide)])
  set ρ5 := setR (setR (setR ρ4 5 0) 6 (2 * n + 4)) 7 (p + (n + 2))
  have B0 : ∀ i : Fin 17, 5 ≤ i.val → ρ i ≤ dcTotal n := fun i hi => by rw [hz i hi]; omega
  have B1 := setR_ne_le B0 5 (v := 1 * n + 2) (by omega)
  have B2 := setR_ne_le B1 6 (v := 3 * n + 6) (by omega)
  have B3 := setR_ne_le B2 7 (v := ρ2 7 + 1 * ρ2 3) (by
    have a : ρ2 7 = 0 := by dsimp only [ρ2, ρ1]; simp [setR, hz 7 (by decide)]
    have b : ρ2 3 = p := by simp [ρ2, ρ1, setR, h3]
    omega)
  have B4 := setR_ne_le B3 7 (v := ρ3 7 + 2 * ρ3 0 + 4) (by
    have a : ρ3 7 = p := by dsimp only [ρ3, ρ2, ρ1]; simp [setR, hz 7 (by decide), h3]
    have b : ρ3 0 = n := by simp [ρ3, ρ2, ρ1, setR, h0]
    omega)
  have C1 := setR_ne_le B4 5 (v := 0) (by omega)
  have C2 := setR_ne_le C1 6 (v := 2 * n + 4) (by omega)
  have C3 := setR_ne_le C2 7 (v := p + (n + 2)) (by omega)
  obtain ⟨ρF, hF, sz⟩ := zeroWork5to12_spec n m Rb p kk ρ5
    (by dsimp only [ρ5, ρ4, ρ3, ρ2, ρ1]; simp [setR, h0]) (by dsimp only [ρ5, ρ4, ρ3, ρ2, ρ1]; simp [setR, h1])
    (by dsimp only [ρ5, ρ4, ρ3, ρ2, ρ1]; simp [setR, h2]) (by dsimp only [ρ5, ρ4, ρ3, ρ2, ρ1]; simp [setR, h3])
    (by dsimp only [ρ5, ρ4, ρ3, ρ2, ρ1]; simp [setR, h4])
    (by dsimp only [ρ5, ρ4, ρ3, ρ2, ρ1]; simp [setR, hz 13 (by decide)])
    (by dsimp only [ρ5, ρ4, ρ3, ρ2, ρ1]; simp [setR, hz 14 (by decide)])
    (by dsimp only [ρ5, ρ4, ρ3, ρ2, ρ1]; simp [setR, hz 15 (by decide)])
    (by dsimp only [ρ5, ρ4, ρ3, ρ2, ρ1]; simp [setR, hz 16 (by decide)])
    (dcTotal n) C3
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 sz))))
  simp only [List.nil_append, List.append_nil] at hseq
  refine ⟨ρF, hF, runs_mono ?_ hseq⟩
  have hlin := hn_le_sq n
  have c23 : ρ2 3 = p := by simp [ρ2, ρ1, setR, h3]
  have c30 : ρ3 0 = n := by simp [ρ3, ρ2, ρ1, setR, h0]
  rw [c23, c30]
  have hmul : (n + 2) * (96 * (2 * n + 4 + (n + 2)) + 96 * (p + (n + 2) + (n + 2)) + 40) ≤ 30000 * (n + 1) ^ 3 := by
    have h2 : n + 2 ≤ 2 * (n + 1) := by omega
    have b1 : 96 * (2 * n + 4 + (n + 2)) + 96 * (p + (n + 2) + (n + 2)) + 40 ≤ 15000 * (n + 1) ^ 2 := by omega
    have m1 := Nat.mul_le_mul h2 b1
    have e1 : (2 * (n + 1)) * (15000 * (n + 1) ^ 2) = 30000 * (n + 1) ^ 3 := by
      rw [Nat.pow_succ', Nat.mul_mul_mul_comm, ← Nat.mul_assoc, ← Nat.mul_assoc]
      simp [Nat.pow_succ, Nat.mul_assoc]
    omega
  omega

/-- Reverse of `copyG Rb (p + 1) (n + 1)` and of `[.cx kk p]`. -/
def emitRevPre : Stmt 16 :=
  .seq (addLin 0 5 12 1 1)
  (.seq (addCopies 2 6 12 1)
  (.seq (addLin 0 6 12 1 1)
  (.seq (addCopies 3 7 12 1)
  (.seq (addLin 0 7 12 1 2)
  (.seq (emitCopyGRev 5 6 7 13 14 15 16)
  (.seq zeroWork5to12
  (.seq (emitQCNOT 4 3 13 14 15 16) zeroWork5to12)))))))

theorem emitRevPre_spec (n m Rb p kk : Nat) (ρ : Regs 16) (hc : RevLoopRegs n m Rb p kk ρ)
    (hp : p + divStepSize (n + 1) ≤ dcTotal n) (hplo : 15 * n + 34 ≤ p) (hRb : Rb + (n + 2) ≤ p)
    (hk : kk ≤ n + 1) :
    ∃ ρ', RevLoopRegs n m Rb p kk ρ' ∧
      Runs [] emitRevPre ρ 0 ρ' 0 (40000 * (n + 1) ^ 3 + 40000 * (n + 1) ^ 2 + 5000)
        (encodeQuantumGates (compile (dcTotal n) ((copyG Rb (p + 1) (n + 1)).reverse ++ [AG.cx kk p]))) := by
  have hM := dcTotal_le_quad n
  have hstep : divStepSize (n + 1) = 5 * n + 11 := by unfold divStepSize; omega
  have hpl := p_le_dcTotal hp
  obtain ⟨h0, h1, h2, h3, h4, hz⟩ := hc
  have s1 := addLin_zero 5 12 (by decide) (by decide) (by decide) 1 1 n ρ h0 (hz 5 (by decide)) (hz 12 (by decide))
  set ρ1 := setR ρ 5 (1 * n + 1)
  have s2 := addCopies_spec (w := []) (2 : Fin 17) 6 12 (by decide) (by decide) (by decide) 1 ρ1 0
    (by simp [ρ1, setR_other, hz 12 (by decide)])
  set ρ2 := setR ρ1 6 (ρ1 6 + 1 * ρ1 2)
  have s3 := addLin_spec (w := []) (0 : Fin 17) 6 12 (by decide) (by decide) (by decide) 1 1 ρ2 0
    (by simp [ρ2, ρ1, setR_other, hz 12 (by decide)])
  set ρ3 := setR ρ2 6 (ρ2 6 + 1 * ρ2 0 + 1)
  have s4 := addCopies_spec (w := []) (3 : Fin 17) 7 12 (by decide) (by decide) (by decide) 1 ρ3 0
    (by simp [ρ3, ρ2, ρ1, setR_other, hz 12 (by decide)])
  set ρ4 := setR ρ3 7 (ρ3 7 + 1 * ρ3 3)
  have s5 := addLin_spec (w := []) (0 : Fin 17) 7 12 (by decide) (by decide) (by decide) 1 2 ρ4 0
    (by simp [ρ4, ρ3, ρ2, ρ1, setR_other, hz 12 (by decide)])
  set ρ5 := setR ρ4 7 (ρ4 7 + 1 * ρ4 0 + 2)
  have v5 : ρ5 5 = n + 1 := by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, setR_same]
  have v6 : ρ5 6 = Rb + (n + 1) := by
    dsimp only [ρ5, ρ4, ρ3, ρ2, ρ1]; simp [setR, hz 6 (by decide), h2, h0]; omega
  have v7 : ρ5 7 = p + 1 + (n + 1) := by
    dsimp only [ρ5, ρ4, ρ3, ρ2, ρ1]; simp [setR, hz 7 (by decide), h3, h0]; omega
  have s6 := emitCopyGRev_spec (m := dcTotal n) (w := []) (5 : Fin 17) 6 7 13 14 15 16
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (n + 1) Rb (p + 1) (by omega) (by have := p_add_le_dcTotal (k := n + 2) (by omega) hp; omega)
    (by omega) ρ5 0 v5 v6 v7
    (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 13 (by decide)])
    (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 14 (by decide)])
    (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 15 (by decide)])
    (by simp [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, hz 16 (by decide)])
  set ρ6 := setR (setR (setR ρ5 5 0) 6 Rb) 7 (p + 1)
  obtain ⟨ρ7, h7, sz1⟩ := zeroWork5to12_spec n m Rb p kk ρ6
    (by dsimp only [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; simp [setR, h0]) (by dsimp only [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; simp [setR, h1])
    (by dsimp only [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; simp [setR, h2]) (by dsimp only [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; simp [setR, h3])
    (by dsimp only [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; simp [setR, h4])
    (by dsimp only [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; simp [setR, hz 13 (by decide)])
    (by dsimp only [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; simp [setR, hz 14 (by decide)])
    (by dsimp only [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; simp [setR, hz 15 (by decide)])
    (by dsimp only [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1]; simp [setR, hz 16 (by decide)])
    (dcTotal n) (by
      have B0 : ∀ i : Fin 17, 5 ≤ i.val → ρ i ≤ dcTotal n := fun i hi => by rw [hz i hi]; omega
      have B1 := setR_ne_le B0 5 (v := 1 * n + 1) (by omega)
      have B2 := setR_ne_le B1 6 (v := ρ1 6 + 1 * ρ1 2) (by
        have a : ρ1 6 = 0 := by dsimp only [ρ1]; simp [setR, hz 6 (by decide)]
        have b : ρ1 2 = Rb := by simp [ρ1, setR, h2]
        omega)
      have B3 := setR_ne_le B2 6 (v := ρ2 6 + 1 * ρ2 0 + 1) (by
        have a : ρ2 6 = Rb := by dsimp only [ρ2, ρ1]; simp [setR, hz 6 (by decide), h2]
        have b : ρ2 0 = n := by simp [ρ2, ρ1, setR, h0]
        omega)
      have B4 := setR_ne_le B3 7 (v := ρ3 7 + 1 * ρ3 3) (by
        have a : ρ3 7 = 0 := by dsimp only [ρ3, ρ2, ρ1]; simp [setR, hz 7 (by decide)]
        have b : ρ3 3 = p := by simp [ρ3, ρ2, ρ1, setR, h3]
        omega)
      have B5 := setR_ne_le B4 7 (v := ρ4 7 + 1 * ρ4 0 + 2) (by
        have a : ρ4 7 = p := by dsimp only [ρ4, ρ3, ρ2, ρ1]; simp [setR, hz 7 (by decide), h3]
        have b : ρ4 0 = n := by simp [ρ4, ρ3, ρ2, ρ1, setR, h0]
        omega)
      have C1 := setR_ne_le B5 5 (v := 0) (by omega)
      have C2 := setR_ne_le C1 6 (v := Rb) (by omega)
      exact setR_ne_le C2 7 (v := p + 1) (by omega))
  have hne : (⟨kk, by omega⟩ : Fin (dcTotal n)) ≠ ⟨p, by omega⟩ := by
    intro e; have := congrArg Fin.val e; simp at this; omega
  obtain ⟨g0, g1, g2, g3, g4, gz⟩ := h7
  have s8 := emitQCNOT_spec (w := []) (4 : Fin 17) 3 13 14 15 16 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) ρ7 0
    (gz 13 (by decide)) (gz 14 (by decide)) (gz 15 (by decide)) (gz 16 (by decide))
    (cw := ⟨kk, by omega⟩) (tw := ⟨p, by have := p_lt_dcTotal hp; omega⟩) hne g4 g3
  obtain ⟨ρF, hF, sz2⟩ := zeroWork5to12_spec n m Rb p kk ρ7 g0 g1 g2 g3 g4
    (gz 13 (by decide)) (gz 14 (by decide)) (gz 15 (by decide)) (gz 16 (by decide))
    (dcTotal n) (fun i hi => by rw [gz i hi]; omega)
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6
    (runs_seq sz1 (runs_seq s8 sz2)))))))
  simp only [List.nil_append, List.append_nil] at hseq
  have hout :
      encodeQuantumGates (compile (dcTotal n) (copyG Rb (p + 1) (n + 1)).reverse) ++
        encodeQuantumGate (QGate.cnot ⟨kk, by omega⟩ ⟨p, by have := p_lt_dcTotal hp; omega⟩ hne) =
      encodeQuantumGates (compile (dcTotal n) ((copyG Rb (p + 1) (n + 1)).reverse ++ [AG.cx kk p])) := by
    rw [encodeQuantumGates_compile_append]
    congr 1
    rw [encodeQuantumGates_compile_cx (m := dcTotal n) (L := []) (by omega) (p_lt_dcTotal hp) (by intro e; exact hne (Fin.ext e))]
    simp [compile, encodeQuantumGates]
  rw [hout] at hseq
  refine ⟨ρF, hF, runs_mono ?_ hseq⟩
  have hlin := hn_le_sq n
  have c12 : ρ1 2 = Rb := by simp [ρ1, setR, h2]
  have c33 : ρ3 3 = p := by simp [ρ3, ρ2, ρ1, setR, h3]
  have c20 : ρ2 0 = n := by simp [ρ2, ρ1, setR, h0]
  have c40 : ρ4 0 = n := by simp [ρ4, ρ3, ρ2, ρ1, setR, h0]
  rw [c12, c33, c20, c40]
  have hmul : (n + 1) * (96 * (Rb + (n + 1)) + 96 * (p + 1 + (n + 1)) + 40) ≤ 30000 * (n + 1) ^ 3 := by
    have b1 : 96 * (Rb + (n + 1)) + 96 * (p + 1 + (n + 1)) + 40 ≤ 15000 * (n + 1) ^ 2 := by omega
    have m1 := Nat.mul_le_mul_left (n + 1) b1
    have e1 : (n + 1) * (15000 * (n + 1) ^ 2) = 15000 * (n + 1) ^ 3 := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
    omega
  omega

/-! ### 1.2 Reverse division step, loop, and full reverse `divG` emitter -/

private theorem runs_ifZT {w : List OutSym} {r : Fin 17} {a b : Stmt 16} {ρ ρ' : Regs 16}
    {p p' bd : Nat} {o : List OutSym} (hr : ρ r = 0) (h : Runs w a ρ p ρ' p' bd o) :
    Runs w (.ifZ r a b) ρ p ρ' p' (bd + 2) o := by
  obtain ⟨c, hc, he⟩ := h
  exact ⟨c + 2, by omega, Exec.ifZT hr he⟩

private theorem runs_ifZF {w : List OutSym} {r : Fin 17} {a b : Stmt 16} {ρ ρ' : Regs 16}
    {p p' bd : Nat} {o : List OutSym} (hr : ρ r ≠ 0) (h : Runs w b ρ p ρ' p' bd o) :
    Runs w (.ifZ r a b) ρ p ρ' p' (bd + 4) o := by
  obtain ⟨c, hc, he⟩ := h
  exact ⟨c + 4, by omega, Exec.ifZF hr he⟩

/-- Snoc decomposition of `divLoopG`: the last step of an `(m+1)`-step loop is the
    `Xb`-indexed step, and the preceding `m` steps are the same loop with shifted labels. -/
theorem divLoopG_snoc (Xb Db Qb w : Nat) : ∀ (m Rb p : Nat),
    divLoopG Xb Db Qb w (m + 1) Rb p =
      divLoopG (Xb + 1) Db (Qb + 1) w m Rb p ++
        (divStepG Xb (divRem w m Rb p) Db w (p + m * divStepSize w) ++
          [AG.cx (p + m * divStepSize w + 3 * (w + 1)) Qb])
  | 0, Rb, p => by simp [divLoopG, divRem]
  | m + 1, Rb, p => by
    show divStepG (Xb + (m + 1)) Rb Db w p ++ [AG.cx (p + 3 * (w + 1)) (Qb + (m + 1))] ++
        divLoopG Xb Db Qb w (m + 1) (p + 4 * (w + 1) + 1) (p + divStepSize w) = _
    rw [divLoopG_snoc Xb Db Qb w m _ _]
    have e1 : Xb + 1 + m = Xb + (m + 1) := by omega
    have e2 : Qb + 1 + m = Qb + (m + 1) := by omega
    have e3 : p + divStepSize w + m * divStepSize w = p + (m + 1) * divStepSize w := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    simp only [divLoopG, e1, e2, e3, divRem, List.append_assoc]

/-- One reverse division step: reverse of `divStepG kk Rb (2n+4) (n+1) p ++ [qbit]`. -/
def emitDCDivRevStep : Stmt 16 :=
  .seq emitRevQbit
  (.seq emitRevSel
  (.seq emitRevAdd
  (.seq emitRevX
  (.seq emitRevNot
  (.seq emitRevGeqCopy emitRevPre)))))

/-- Budget of one reverse division step. -/
def revStepBudget (n : Nat) : Nat :=
  660000 * (n + 1) ^ 3 + 400000 * (n + 1) ^ 2 + 70000

/-- Reverse-list identity for one reverse division step. -/
private theorem divRevStep_rev_eq (n Rb p kk : Nat) :
    (divStepG kk Rb (2 * n + 4) (n + 1) p ++
          [AG.cx (p + 3 * (n + 2)) (14 * n + 32 + kk)]).reverse =
      [AG.cx (p + 3 * (n + 2)) (14 * n + 32 + kk)] ++
      ((selG (p + 3 * (n + 2)) (p + 3 * (n + 2) + 1) p (p + 4 * (n + 2) + 1) (n + 2)).reverse ++
      ((addG p (p + (n + 2)) (p + 2 * (n + 2)) (p + 3 * (n + 2) + 1) (n + 2)).reverse ++
      ([AG.x (p + 2 * (n + 2))] ++
      ((notG (p + (n + 2)) (n + 2)).reverse ++
      ((copyG (2 * n + 4) (p + (n + 2)) (n + 2)).reverse ++
      ((copyG Rb (p + 1) (n + 1)).reverse ++ [AG.cx kk p])))))) := by
  simp only [divStepG, geqG, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.append_assoc,
    show n + 1 + 1 = n + 2 by omega]
  all_goals (simp only [show p + (n + 2) + 2 * (n + 2) + 1 = p + 3 * (n + 2) + 1 by omega,
    show p + (n + 2) + (n + 2) = p + 2 * (n + 2) by omega])

/-- Encoding distributes over the reverse-step gate list. -/
private theorem divRevStep_encode_eq (n Rb p kk : Nat) :
    encodeQuantumGates (compile (dcTotal n)
      ([AG.cx (p + 3 * (n + 2)) (14 * n + 32 + kk)] ++
      ((selG (p + 3 * (n + 2)) (p + 3 * (n + 2) + 1) p (p + 4 * (n + 2) + 1) (n + 2)).reverse ++
      ((addG p (p + (n + 2)) (p + 2 * (n + 2)) (p + 3 * (n + 2) + 1) (n + 2)).reverse ++
      ([AG.x (p + 2 * (n + 2))] ++
      ((notG (p + (n + 2)) (n + 2)).reverse ++
      ((copyG (2 * n + 4) (p + (n + 2)) (n + 2)).reverse ++
      ((copyG Rb (p + 1) (n + 1)).reverse ++ [AG.cx kk p])))))))) =
    encodeQuantumGates (compile (dcTotal n) [AG.cx (p + 3 * (n + 2)) (14 * n + 32 + kk)]) ++
    (encodeQuantumGates (compile (dcTotal n)
        (selG (p + 3 * (n + 2)) (p + 3 * (n + 2) + 1) p (p + 4 * (n + 2) + 1) (n + 2)).reverse) ++
    (encodeQuantumGates (compile (dcTotal n)
        (addG p (p + (n + 2)) (p + 2 * (n + 2)) (p + 3 * (n + 2) + 1) (n + 2)).reverse) ++
    (encodeQuantumGates (compile (dcTotal n) [AG.x (p + 2 * (n + 2))]) ++
    (encodeQuantumGates (compile (dcTotal n) (notG (p + (n + 2)) (n + 2)).reverse) ++
    (encodeQuantumGates (compile (dcTotal n) (copyG (2 * n + 4) (p + (n + 2)) (n + 2)).reverse) ++
    (encodeQuantumGates (compile (dcTotal n) (copyG Rb (p + 1) (n + 1)).reverse) ++
      encodeQuantumGates (compile (dcTotal n) [AG.cx kk p]))))))) := by
  simp only [encodeQuantumGates_compile_append]

/-- Budget of one reverse division step, as a sum of the seven sub-budgets. -/
private theorem emitDCDivRevStep_budget (n : Nat) :
    (20000 * (n + 1) ^ 2 + 2000) +
      ((150000 * (n + 1) ^ 3 + 100000 * (n + 1) ^ 2 + 15000) +
      ((350000 * (n + 1) ^ 3 + 100000 * (n + 1) ^ 2 + 20000) +
      ((20000 * (n + 1) ^ 2 + 2000) +
      ((40000 * (n + 1) ^ 3 + 40000 * (n + 1) ^ 2 + 5000) +
      ((40000 * (n + 1) ^ 3 + 40000 * (n + 1) ^ 2 + 5000) +
        (40000 * (n + 1) ^ 3 + 40000 * (n + 1) ^ 2 + 5000))))))
    ≤ revStepBudget n := by
  unfold revStepBudget
  omega

theorem emitDCDivRevStep_spec (n m Rb p kk : Nat) (ρ : Regs 16) (hc : RevLoopRegs n m Rb p kk ρ)
    (hp : p + divStepSize (n + 1) ≤ dcTotal n) (hplo : 15 * n + 34 ≤ p) (hRb : Rb + (n + 2) ≤ p)
    (hk : kk ≤ n + 1) :
    ∃ ρ', RevLoopRegs n m Rb p kk ρ' ∧
      Runs [] emitDCDivRevStep ρ 0 ρ' 0 (revStepBudget n)
        (encodeQuantumGates (compile (dcTotal n)
          ((divStepG kk Rb (2 * n + 4) (n + 1) p ++
            [AG.cx (p + 3 * (n + 2)) (14 * n + 32 + kk)]).reverse))) := by
  obtain ⟨ρ1, hc1, s1⟩ := emitRevQbit_spec n m Rb p kk ρ hc hp hplo hk
  obtain ⟨ρ2, hc2, s2⟩ := emitRevSel_spec n m Rb p kk ρ1 hc1 hp
  obtain ⟨ρ3, hc3, s3⟩ := emitRevAdd_spec n m Rb p kk ρ2 hc2 hp
  obtain ⟨ρ4, hc4, s4⟩ := emitRevX_spec n m Rb p kk ρ3 hc3 hp
  obtain ⟨ρ5, hc5, s5⟩ := emitRevNot_spec n m Rb p kk ρ4 hc4 hp
  obtain ⟨ρ6, hc6, s6⟩ := emitRevGeqCopy_spec n m Rb p kk ρ5 hc5 hp hplo
  obtain ⟨ρ7, hc7, s7⟩ := emitRevPre_spec n m Rb p kk ρ6 hc6 hp hplo hRb hk
  have hseq := runs_seq s1 (runs_seq s2 (runs_seq s3 (runs_seq s4 (runs_seq s5 (runs_seq s6 s7)))))
  rw [divRevStep_rev_eq, divRevStep_encode_eq]
  simp only [emitDCDivRevStep]
  rw [encodeQuantumGates_compile_append (dcTotal n) (copyG Rb (p + 1) (n + 1)).reverse [AG.cx kk p]] at hseq
  refine ⟨ρ7, hc7, runs_mono (emitDCDivRevStep_budget n) hseq⟩


/-- Prefix of `emitRevBackup` that updates `kk`, `p`, `Rb`, and the test register. -/
private def emitRevBackupPrep : Stmt 16 :=
  .seq (.inc 4)
  (.seq (addLin 0 5 12 5 11)
  (.seq (subCopy 5 3 12)
  (.seq (subCopy 5 2 12)
  (.seq (zeroReg 5)
  (.seq (addLin 0 5 12 1 1)
  (subCopies 4 5 12 1))))))

/-- Move the reverse-loop registers back by one step: `kk += 1`, `p -= S`, `Rb -= S`,
    and reset `Rb := 13n+30` when the previous step is the first step (`kk = n+1`). -/
def emitRevBackup : Stmt 16 :=
  .seq emitRevBackupPrep
    (.seq (.ifZ 5 (.seq (zeroReg 2) (addLin 0 2 12 13 30)) .skip) (zeroReg 5))

/-- The reverse-loop pointer stays within `dcTotal n`. -/
private theorem revBackup_p_le (n r kk p : Nat) (_hr : 1 ≤ r) (hsum : r + kk = n + 1)
    (hp : p = 15 * n + 34 + r * divStepSize (n + 1)) : p ≤ dcTotal n := by
  have hstep : divStepSize (n + 1) = 5 * n + 11 := by unfold divStepSize; omega
  rw [hp, hstep]
  have hm : r * (5 * n + 11) ≤ (n + 1) * (5 * n + 11) := Nat.mul_le_mul_right _ (by omega)
  have h5 : n * (5 * n) = 5 * n ^ 2 := by rw [Nat.pow_two]; ac_rfl
  have hnn : (n + 1) * (5 * n + 11) = 5 * n ^ 2 + 16 * n + 11 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, h5]; omega
  unfold dcTotal; omega

/-- Budget of the reverse-backup prefix. -/
private theorem emitRevBackupPrep_budget (n kk : Nat) (hkle : kk ≤ n + 1) :
    1 +
      (5 * (16 * n + 10) + 2 * 11 + 2 +
        (16 * (5 * n + 11) + 4 +
          (16 * (5 * n + 11) + 4 +
            (6 * (5 * n + 11) + 2 + (1 * (16 * n + 10) + 2 * 1 + 2 + 1 * (16 * (kk + 1) + 4))))))
      ≤ 800 * (n + 1) ^ 2 + 800 := by
  have hlin := hn_le_sq n
  have hsq1 : n + 1 ≤ (n + 1) ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
  omega

/-- Run the reverse-backup prefix. -/
private theorem emitRevBackupPrep_spec (n r Rb p kk : Nat) (ρ : Regs 16)
    (hc : RevLoopRegs n r Rb p kk ρ)
    (hr : 1 ≤ r) (hsum : r + kk = n + 1)
    (hp : p = 15 * n + 34 + r * divStepSize (n + 1))
    (hRb : Rb + (n + 2) = p) :
    ∃ σ8,
      σ8 0 = n ∧ σ8 1 = r ∧ σ8 2 = Rb - (5 * n + 11) ∧ σ8 3 = p - (5 * n + 11) ∧
      σ8 4 = kk + 1 ∧ σ8 5 = n - kk ∧
      (∀ i : Fin 17, 6 ≤ i.val → σ8 i = 0) ∧
      Runs [] emitRevBackupPrep ρ 0 σ8 0 (800 * (n + 1) ^ 2 + 800) [] := by
  have hstep : divStepSize (n + 1) = 5 * n + 11 := by unfold divStepSize; omega
  have hM := dcTotal_le_quad n
  have hlin := hn_le_sq n
  have hsq1 : n + 1 ≤ (n + 1) ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
  obtain ⟨h0, h1, h2, h3, h4, hz⟩ := hc
  have hple := revBackup_p_le n r kk p hr hsum hp
  have t1 := runs_inc (w := []) (4 : Fin 17) ρ 0
  rw [h4] at t1
  set σ1 := setR ρ 4 (kk + 1)
  have t2 := addLin_zero 5 12 (by decide) (by decide) (by decide) 5 11 n σ1
    (by simp [setR_other, σ1, h0]) (by simp [setR_other, σ1, hz 5 (by decide)]) (by simp [setR_other, σ1, hz 12 (by decide)])
  set σ2 := setR σ1 5 (5 * n + 11)
  have t3 := subCopy_spec (w := []) (5 : Fin 17) 3 12 (by decide) (by decide) (by decide) σ2 0
    (by simp [setR_other, σ2, σ1, setR, hz 12 (by decide)])
  have c25 : σ2 5 = 5 * n + 11 := by simp [σ2]
  have c23 : σ2 3 = p := by simp [setR_other, σ2, σ1, setR, h3]
  rw [c25, c23] at t3
  set σ3 := setR σ2 3 (p - (5 * n + 11))
  have t4 := subCopy_spec (w := []) (5 : Fin 17) 2 12 (by decide) (by decide) (by decide) σ3 0
    (by simp [setR_other, σ3, σ2, σ1, setR, hz 12 (by decide)])
  have c35 : σ3 5 = 5 * n + 11 := by simp [setR_other, σ3, σ2]
  have c32 : σ3 2 = Rb := by simp [setR_other, σ3, σ2, σ1, setR, h2]
  rw [c35, c32] at t4
  set σ4 := setR σ3 2 (Rb - (5 * n + 11))
  have t5 := zeroReg_spec (w := []) (5 : Fin 17) (σ4 5) σ4 0 rfl
  set σ5 := setR σ4 5 0
  have t6 := addLin_zero 5 12 (by decide) (by decide) (by decide) 1 1 n σ5
    (by simp [setR_other, σ5, σ4, σ3, σ2, σ1, h0]) (by simp [σ5])
    (by simp [setR_other, σ5, σ4, σ3, σ2, σ1, hz 12 (by decide)])
  set σ6 := setR σ5 5 (1 * n + 1)
  have t7 := subCopies_spec (w := []) (4 : Fin 17) 5 12 (by decide) (by decide) (by decide) 1 σ6 0
    (by simp [setR_other, σ6, σ5, σ4, σ3, σ2, σ1, hz 12 (by decide)])
  set σ8 := setR σ6 5 (σ6 5 - 1 * σ6 4)
  have d84 : σ8 4 = kk + 1 := by simp [setR_other, σ8, σ6, σ5, σ4, σ3, σ2, σ1]
  have d54 : σ5 4 = kk + 1 := by simp [setR_other, σ5, σ4, σ3, σ2, σ1]
  have d85 : σ8 5 = n - kk := by
    have d50 : σ5 0 = n := by simp [setR_other, σ5, σ4, σ3, σ2, σ1, h0]
    simp [setR_other, σ8, σ6, d54]
  have d82 : σ8 2 = Rb - (5 * n + 11) := by simp [setR_other, σ8, σ6, σ5, σ4]
  have d83 : σ8 3 = p - (5 * n + 11) := by simp [setR_other, σ8, σ6, σ5, σ4, σ3]
  have d80 : σ8 0 = n := by simp [setR_other, σ8, σ6, σ5, σ4, σ3, σ2, σ1, setR, h0]
  have d81 : σ8 1 = r := by simp [setR_other, σ8, σ6, σ5, σ4, σ3, σ2, σ1, setR, h1]
  have hseq := runs_seq t1 (runs_seq t2 (runs_seq t3 (runs_seq t4 (runs_seq t5 (runs_seq t6 t7)))))
  simp only [List.nil_append] at hseq
  refine ⟨σ8, d80, d81, d82, d83, d84, d85, ?_, runs_mono ?_ hseq⟩
  · intro i hi
    have hne : ∀ j : Fin 17, j.val < 6 → i ≠ j := by
      intro j hj e; subst e; omega
    simp [σ8, σ6, σ5, σ4, σ3, σ2, σ1, setR_other _ _ (hne 2 (by decide)),
      setR_other _ _ (hne 5 (by decide)), setR_other _ _ (hne 3 (by decide)),
      setR_other _ _ (hne 4 (by decide)), hz i (by omega)]
  · have c45 : σ4 5 = 5 * n + 11 := by simp [setR_other, σ4, σ3, σ2]
    have c64 : σ6 4 = kk + 1 := by simp [setR_other, σ6, d54]
    have c60 : σ6 0 = n := by simp [setR_other, σ6, σ5, σ4, σ3, σ2, σ1, setR, h0]
    have hkle : kk ≤ n + 1 := by omega
    rw [c45, c64]
    exact emitRevBackupPrep_budget n kk hkle

/-- The `ifZ` branch of `emitRevBackup`. -/
private theorem emitRevBackupIf_spec (n r Rb p kk : Nat) (σ8 : Regs 16)
    (hr : 1 ≤ r) (hsum : r + kk = n + 1)
    (hp : p = 15 * n + 34 + r * divStepSize (n + 1))
    (hRb : Rb + (n + 2) = p)
    (d80 : σ8 0 = n) (d81 : σ8 1 = r) (d82 : σ8 2 = Rb - (5 * n + 11))
    (d83 : σ8 3 = p - (5 * n + 11)) (d84 : σ8 4 = kk + 1) (d85 : σ8 5 = n - kk)
    (hz : ∀ i : Fin 17, 6 ≤ i.val → σ8 i = 0) :
    ∃ σ9, (σ9 0 = n ∧ σ9 1 = r ∧
        σ9 2 = (if r = 1 then 13 * n + 30 else Rb - divStepSize (n + 1)) ∧
        σ9 3 = p - divStepSize (n + 1) ∧ σ9 4 = kk + 1 ∧ σ9 5 = n - kk ∧
        (∀ i : Fin 17, 6 ≤ i.val → σ9 i = 0)) ∧
      Runs [] (.ifZ 5 (.seq (zeroReg 2) (addLin 0 2 12 13 30)) .skip) σ8 0 σ9 0
        (1000 * (n + 1) ^ 2 + 1000) [] := by
  have hstep : divStepSize (n + 1) = 5 * n + 11 := by unfold divStepSize; omega
  have hM := dcTotal_le_quad n
  have hlin := hn_le_sq n
  have hsq1 : n + 1 ≤ (n + 1) ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
  have hple := revBackup_p_le n r kk p hr hsum hp
  by_cases hr2 : r = 1
  · have hz5 : σ8 5 = 0 := by rw [d85]; omega
    have z := zeroReg_spec (w := []) (2 : Fin 17) (σ8 2) σ8 0 rfl
    set τ1 := setR σ8 2 0
    have a := addLin_zero 2 12 (by decide) (by decide) (by decide) 13 30 n τ1
      (by simp [setR_other, τ1, d80]) (by simp [τ1]) (by simp [setR_other, τ1, hz 12 (by decide)])
    set τ2 := setR τ1 2 (13 * n + 30)
    have hseq := runs_seq z a
    simp only [List.nil_append] at hseq
    have hif := runs_ifZT (b := .skip) hz5 hseq
    refine ⟨τ2, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, runs_mono ?_ hif⟩
    · simp [setR_other, τ2, τ1, d80]
    · simp [setR_other, τ2, τ1, d81]
    · simp [τ2, hr2]
    · simp [setR_other, τ2, τ1, d83, hstep]
    · simp [setR_other, τ2, τ1, d84]
    · simp [setR_other, τ2, τ1, d85]
    · intro i hi
      have hne : ∀ j : Fin 17, j.val < 6 → i ≠ j := by
        intro j hj e; subst e; omega
      simp [τ2, τ1, setR_other _ _ (hne 2 (by decide)), hz i hi]
    · rw [d82]
      have hRle : Rb ≤ dcTotal n := by omega
      omega
  · have hnz : σ8 5 ≠ 0 := by rw [d85]; omega
    have hif := runs_ifZF (a := .seq (zeroReg 2) (addLin 0 2 12 13 30)) hnz (runs_skip (w := []) σ8 0)
    refine ⟨σ8, ⟨d80, d81, ?_, ?_, d84, d85, hz⟩, runs_mono (by have := hsq1; omega) hif⟩
    · rw [ite_eq_right hr2, hstep]; exact d82
    · rw [hstep]; exact d83

/-- Final budget bound for `emitRevBackup_spec`. -/
private theorem emitRevBackup_budget (n kk : Nat) (hkle : kk ≤ n + 1) :
    (800 * (n + 1) ^ 2 + 800) + ((1000 * (n + 1) ^ 2 + 1000) + (6 * (n - kk) + 2))
      ≤ 2000 * (n + 1) ^ 2 + 2000 := by
  have hlin := hn_le_sq n
  have hsq1 : n + 1 ≤ (n + 1) ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
  omega

theorem emitRevBackup_spec (n r Rb p kk : Nat) (ρ : Regs 16) (hc : RevLoopRegs n r Rb p kk ρ)
    (hr : 1 ≤ r) (hsum : r + kk = n + 1) (hp : p = 15 * n + 34 + r * divStepSize (n + 1))
    (hRb : Rb + (n + 2) = p) :
    ∃ ρ', RevLoopRegs n r (if r = 1 then 13 * n + 30 else Rb - divStepSize (n + 1))
        (p - divStepSize (n + 1)) (kk + 1) ρ' ∧
      Runs [] emitRevBackup ρ 0 ρ' 0 (2000 * (n + 1) ^ 2 + 2000) [] := by
  obtain ⟨σ8, d80, d81, d82, d83, d84, d85, ez8, tPrep⟩ :=
    emitRevBackupPrep_spec n r Rb p kk ρ hc hr hsum hp hRb
  obtain ⟨σ9, ⟨e0, e1, e2, e3, e4, e5, ez⟩, tif⟩ :=
    emitRevBackupIf_spec n r Rb p kk σ8 hr hsum hp hRb d80 d81 d82 d83 d84 d85 ez8
  have t9 := zeroReg_spec (w := []) (5 : Fin 17) (σ9 5) σ9 0 rfl
  set σF := setR σ9 5 0
  have hseq := runs_seq tPrep (runs_seq tif t9)
  simp only [List.nil_append] at hseq
  refine ⟨σF, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, runs_mono ?_ hseq⟩
  · simp [setR_other, σF, e0]
  · simp [setR_other, σF, e1]
  · simp [setR_other, σF, e2]
  · simp [setR_other, σF, e3]
  · simp [setR_other, σF, e4]
  · intro i hi
    by_cases h5 : i = 5
    · subst h5; simp [σF]
    · rw [show σF i = σ9 i from setR_other _ _ h5]
      by_cases h6 : 6 ≤ i.val
      · exact ez i h6
      · exfalso
        have : i.val = 5 := by
          rcases i with ⟨v, hv⟩; dsimp at hi h6 h5 ⊢
          omega
        exact h5 (Fin.ext this)
  · rw [e5]
    exact emitRevBackup_budget n kk (by omega)


/-- One iteration of the reverse division loop. -/
def emitDCDivRevBody : Stmt 16 :=
  .seq (.dec 1) (.seq emitDCDivRevStep (.ifZ 1 .skip emitRevBackup))

/-- The reverse division loop. -/
def emitDCDivRevLoop : Stmt 16 := .whileNZ 1 emitDCDivRevBody

/-- Budget of one reverse loop iteration. -/
def revIterBudget (n : Nat) : Nat := revStepBudget n + 2000 * (n + 1) ^ 2 + 2010

/-- The pointer of the last step of an `m`-step prefix (`1 ≤ m`) is within range. -/
theorem revPtr_bound (n m : Nat) (hm1 : 1 ≤ m) (hm : m ≤ n + 2) :
    (15 * n + 34 + (m - 1) * divStepSize (n + 1)) + divStepSize (n + 1) ≤ dcTotal n := by
  have hstep : divStepSize (n + 1) = 5 * n + 11 := by unfold divStepSize; omega
  rw [hstep]
  have hm' : m * (5 * n + 11) ≤ (n + 2) * (5 * n + 11) := Nat.mul_le_mul_right _ hm
  have h5 : n * (5 * n) = 5 * n ^ 2 := by rw [Nat.pow_two]; ac_rfl
  have hnn : (n + 2) * (5 * n + 11) = 5 * n ^ 2 + 21 * n + 22 := by
    rw [Nat.add_mul, Nat.mul_add, h5]; omega
  have hsplit : m * (5 * n + 11) = (m - 1) * (5 * n + 11) + (5 * n + 11) := by
    rcases m with _ | m'
    · omega
    · rw [Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul]
  unfold dcTotal; omega

theorem emitDCDivRevLoop_spec (n : Nat) :
    ∀ (m kk Rb p : Nat) (ρ : Regs 16),
      RevLoopRegs n m Rb p kk ρ →
      m + kk = n + 2 →
      Rb ≤ dcTotal n →
      p ≤ dcTotal n →
      (m = 0 ∨ p = 15 * n + 34 + (m - 1) * divStepSize (n + 1)) →
      (m = 0 ∨ (m = 1 ∧ Rb = 13 * n + 30) ∨ (2 ≤ m ∧ Rb + (n + 2) = p)) →
      ∃ ρ', RevLoopRegs n 0 (ρ' 2) (ρ' 3) (ρ' 4) ρ' ∧
        ρ' 2 ≤ dcTotal n ∧ ρ' 3 ≤ dcTotal n ∧ ρ' 4 ≤ n + 2 ∧
        Runs [] emitDCDivRevLoop ρ 0 ρ' 0 (m * (revIterBudget n + 6) + 2)
          (encodeQuantumGates (compile (dcTotal n)
            (divLoopG kk (2 * n + 4) (14 * n + 32 + kk) (n + 1) m (13 * n + 30) (15 * n + 34)).reverse))
  | 0, kk, Rb, p, ρ, hc, hsum, hRbB, hpB, _, _ => by
    refine ⟨ρ, ⟨hc.1, hc.2.1, rfl, rfl, rfl, hc.2.2.2.2.2⟩,
      by rw [hc.2.2.1]; exact hRbB, by rw [hc.2.2.2.1]; exact hpB, by rw [hc.2.2.2.2.1]; omega,
      ⟨2, by omega, ?_⟩⟩
    simp only [divLoopG, List.reverse_nil]
    exact Exec.whileZ (w := []) hc.2.1
  | m + 1, kk, Rb, p, ρ, hc, hsum, hRbB, hpB, hp, hRb => by
    have hstep : divStepSize (n + 1) = 5 * n + 11 := by unfold divStepSize; omega
    have hp' : p = 15 * n + 34 + m * divStepSize (n + 1) := by
      rcases hp with h | h
      · omega
      · rw [h, Nat.add_sub_cancel]
    have hpb : p + divStepSize (n + 1) ≤ dcTotal n := by
      rw [hp']; have := revPtr_bound n (m + 1) (by omega) (by omega); rwa [Nat.add_sub_cancel] at this
    have hplo : 15 * n + 34 ≤ p := by rw [hp']; omega
    have hRbeq : (m + 1 = 1 ∧ Rb = 13 * n + 30) ∨ (2 ≤ m + 1 ∧ Rb + (n + 2) = p) := by
      rcases hRb with h | h | h
      · omega
      · exact Or.inl h
      · exact Or.inr h
    have hRble : Rb + (n + 2) ≤ p := by
      rcases hRbeq with ⟨h1, h2⟩ | ⟨_, h2⟩
      · rw [h2, hp']; omega
      · omega
    have hdec : Runs [] (.dec 1) ρ 0 (setR ρ 1 m) 0 2 [] := by
      have h := runs_dec (w := []) (1 : Fin 17) ρ 0
      rw [hc.2.1, Nat.add_sub_cancel] at h
      exact h
    set ρd := setR ρ 1 m
    have hcd : RevLoopRegs n m Rb p kk ρd :=
      ⟨by simp [ρd, setR_other, hc.1], by simp [ρd],
       by simp [ρd, setR_other, hc.2.2.1], by simp [ρd, setR_other, hc.2.2.2.1],
       by simp [ρd, setR_other, hc.2.2.2.2.1],
       fun i hi => by simp [ρd, setR_other _ _ (show i ≠ 1 by intro e; subst e; omega), hc.2.2.2.2.2 i hi]⟩
    obtain ⟨ρ1, hc1, r1⟩ := emitDCDivRevStep_spec n m Rb p kk ρd hcd hpb hplo hRble (by omega)
    have hlast : divStepG kk Rb (2 * n + 4) (n + 1) p ++ [AG.cx (p + 3 * (n + 2)) (14 * n + 32 + kk)] =
        divStepG kk (divRem (n + 1) m (13 * n + 30) (15 * n + 34)) (2 * n + 4) (n + 1)
          (15 * n + 34 + m * divStepSize (n + 1)) ++
        [AG.cx (15 * n + 34 + m * divStepSize (n + 1) + 3 * (n + 1 + 1)) (14 * n + 32 + kk)] := by
      have hR : Rb = divRem (n + 1) m (13 * n + 30) (15 * n + 34) := by
        rcases m with _ | m'
        · rcases hRbeq with ⟨_, h2⟩ | ⟨h2, _⟩
          · rw [h2]; simp [divRem]
          · omega
        · have h2 : Rb + (n + 2) = p := by
            rcases hRbeq with ⟨h1, _⟩ | ⟨_, h2⟩
            · omega
            · exact h2
          rw [divRem_formula (n + 1) m' (13 * n + 30) (15 * n + 34)]
          rw [hp', hstep] at h2
          have : (m' + 1) * (5 * n + 11) = m' * (5 * n + 11) + (5 * n + 11) := by
            rw [Nat.add_mul, Nat.one_mul]
          rw [hstep]
          omega
      rw [hp', ← hR, show n + 1 + 1 = n + 2 by omega]
    have hsnoc := divLoopG_snoc kk (2 * n + 4) (14 * n + 32 + kk) (n + 1) m (13 * n + 30) (15 * n + 34)
    by_cases hm0 : m = 0
    · subst hm0
      have hif := runs_ifZT (b := emitRevBackup) (show ρ1 1 = 0 from hc1.2.1) (runs_skip (w := []) ρ1 0)
      have hbody := runs_seq hdec (runs_seq r1 hif)
      simp only [List.nil_append, List.append_nil] at hbody
      obtain ⟨c1, hc1b, he1⟩ := hbody
      have hw := Exec.whileS (by rw [hc.2.1]; omega : ρ 1 ≠ 0) he1 (Exec.whileZ (w := []) (show ρ1 1 = 0 from hc1.2.1))
      refine ⟨ρ1, ⟨hc1.1, hc1.2.1, rfl, rfl, rfl, hc1.2.2.2.2.2⟩,
        by rw [hc1.2.2.1]; exact hRbB, by rw [hc1.2.2.2.1]; exact hpB, by rw [hc1.2.2.2.2.1]; omega,
        ⟨c1 + 2 + 4, ?_, ?_⟩⟩
      · unfold revIterBudget; omega
      · have hout0 :
            encodeQuantumGates (compile (dcTotal n)
              (divStepG kk Rb (2 * n + 4) (n + 1) p ++ [AG.cx (p + 3 * (n + 2)) (14 * n + 32 + kk)]).reverse) ++ [] =
            encodeQuantumGates (compile (dcTotal n)
              (divLoopG kk (2 * n + 4) (14 * n + 32 + kk) (n + 1) (0 + 1) (13 * n + 30) (15 * n + 34)).reverse) := by
          rw [List.append_nil, hlast, hsnoc]
          simp [divLoopG, List.reverse_append]
        rw [hout0] at hw
        simpa only [emitDCDivRevLoop, emitDCDivRevBody] using hw
    · have hm1 : 1 ≤ m := by omega
      obtain ⟨ρ2, hc2, r2⟩ := emitRevBackup_spec n m Rb p kk ρ1 hc1 hm1 (by omega) hp' (by
          rcases hRbeq with ⟨h1, _⟩ | ⟨_, h2⟩
          · omega
          · exact h2)
      have hif := runs_ifZF (a := .skip) (show ρ1 1 ≠ 0 by rw [hc1.2.1]; omega) r2
      have hbody := runs_seq hdec (runs_seq r1 hif)
      simp only [List.nil_append, List.append_nil] at hbody
      obtain ⟨c1, hc1b, he1⟩ := hbody
      obtain ⟨ρF, hcF, hF2, hF3, hF4, ⟨c2, hc2b, he2⟩⟩ := emitDCDivRevLoop_spec n m (kk + 1)
        (if m = 1 then 13 * n + 30 else Rb - divStepSize (n + 1)) (p - divStepSize (n + 1)) ρ2 hc2
        (by omega)
        (by
          split
          · unfold dcTotal; omega
          · omega)
        (by omega)
        (by
          right
          have e : p - divStepSize (n + 1) = 15 * n + 34 + (m - 1) * divStepSize (n + 1) := by
            rw [hp']
            have : m * divStepSize (n + 1) = (m - 1) * divStepSize (n + 1) + divStepSize (n + 1) := by
              rcases m with _ | m'
              · omega
              · rw [Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul]
            omega
          exact e)
        (by
          right
          by_cases hm1' : m = 1
          · left; exact ⟨hm1', by rw [ite_eq_left hm1']⟩
          · right
            refine ⟨by omega, ?_⟩
            rw [ite_eq_right hm1']
            have h2 : Rb + (n + 2) = p := by
              rcases hRbeq with ⟨h1, _⟩ | ⟨_, h2⟩
              · omega
              · exact h2
            omega)
      have hw := Exec.whileS (by rw [hc.2.1]; omega : ρ 1 ≠ 0) he1 he2
      refine ⟨ρF, ⟨hcF.1, hcF.2.1, rfl, rfl, rfl, hcF.2.2.2.2.2⟩, hF2, hF3, hF4, ⟨c1 + c2 + 4, ?_, ?_⟩⟩
      · have hb : c1 ≤ 2 + (revStepBudget n + (2000 * (n + 1) ^ 2 + 2000 + 4)) := hc1b
        unfold revIterBudget
        rw [Nat.add_mul, Nat.one_mul]
        unfold revIterBudget at hc2b
        omega
      · have hout :
            encodeQuantumGates (compile (dcTotal n)
              (divStepG kk Rb (2 * n + 4) (n + 1) p ++ [AG.cx (p + 3 * (n + 2)) (14 * n + 32 + kk)]).reverse) ++
            encodeQuantumGates (compile (dcTotal n)
              (divLoopG (kk + 1) (2 * n + 4) (14 * n + 32 + (kk + 1)) (n + 1) m (13 * n + 30) (15 * n + 34)).reverse) =
            encodeQuantumGates (compile (dcTotal n)
              (divLoopG kk (2 * n + 4) (14 * n + 32 + kk) (n + 1) (m + 1) (13 * n + 30) (15 * n + 34)).reverse) := by
          rw [show 14 * n + 32 + kk + 1 = 14 * n + 32 + (kk + 1) by omega] at hsnoc
          rw [← encodeQuantumGates_compile_append, ← List.reverse_append, hlast, ← hsnoc]
        rw [hout] at hw
        simpa only [emitDCDivRevLoop, emitDCDivRevBody] using hw

/-- Full reverse `(divG 0 (2*n + 4) (n + 1) (n + 2) (13*n + 30)).reverse` from `Clean16`. -/
def emitDCDivRev : Stmt 16 :=
  .seq (addLin 0 1 12 1 2)
  (.seq (setQuad 2 11 12 5 30 43)
  (.seq (setQuad 3 11 12 5 31 45)
  (.seq emitDCDivRevLoop zeroWork12)))

private theorem dcAuxRevFin (n M t : Nat) (hlin : n ≤ (n + 1) ^ 2)
    (_hn23 : (n + 1) ^ 2 ≤ (n + 1) ^ 3) (_hn34 : (n + 1) ^ 3 ≤ (n + 1) ^ 4)
    (hmul : t ≤ 1350000 * (n + 1) ^ 4 + 850000 * (n + 1) ^ 3 + 150000 * (n + 1) ^ 2)
    (hdc : 72 * M ≤ 5040 * (n + 1) ^ 2) :
    1 * (16 * n + 10) + 2 * 2 + 2 +
      (1500 * (n + 1) ^ 2 + 1000 +
        (1500 * (n + 1) ^ 2 + 1000 + (t + 2 + (72 * M + 24)))) ≤
    1400000 * (n + 1) ^ 4 + 900000 * (n + 1) ^ 3 + 200000 * (n + 1) ^ 2 + 100000 := by
  omega

theorem emitDCDivRev_spec (n : Nat) (ρ : Regs 16) (hc : Clean16 n ρ) :
    ∃ ρ', Clean16 n ρ' ∧
      Runs [] emitDCDivRev ρ 0 ρ' 0
        (1400000 * (n + 1) ^ 4 + 900000 * (n + 1) ^ 3 + 200000 * (n + 1) ^ 2 + 100000)
        (encodeQuantumGates (compile (dcTotal n)
          (divG 0 (2 * n + 4) (n + 1) (n + 2) (13 * n + 30)).reverse)) := by
  have hMle := dcTotal_le_quad n
  have hstep : divStepSize (n + 1) = 5 * n + 11 := by unfold divStepSize; omega
  have hp_last : 15 * n + 34 + (n + 1) * divStepSize (n + 1) = 5 * n ^ 2 + 31 * n + 45 := by
    rw [hstep]
    have h5 : n * (5 * n) = 5 * n ^ 2 := by rw [Nat.pow_two]; ac_rfl
    rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, h5]; omega
  have p1 := addLin_zero 1 12 (by decide) (by decide) (by decide) 1 2 n ρ hc.1 (hc.2 1 (by decide)) (hc.2 12 (by decide))
  set ρ1 := setR ρ 1 (1 * n + 2)
  have p2 := setQuad_spec 2 11 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    5 30 43 n (by omega) (by omega) (by omega) ρ1
    (by simp [ρ1, setR_other, hc.1]) (by simp [ρ1, setR_other, hc.2 2 (by decide)])
    (by simp [ρ1, setR_other, hc.2 11 (by decide)]) (by simp [ρ1, setR_other, hc.2 12 (by decide)])
  set ρ2 := setR ρ1 2 (5 * n ^ 2 + 30 * n + 43)
  have p3 := setQuad_spec 3 11 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    5 31 45 n (by omega) (by omega) (by omega) ρ2
    (by simp [ρ2, ρ1, setR_other, hc.1]) (by simp [ρ2, ρ1, setR_other, hc.2 3 (by decide)])
    (by simp [ρ2, ρ1, setR_other, hc.2 11 (by decide)]) (by simp [ρ2, ρ1, setR_other, hc.2 12 (by decide)])
  set ρ3 := setR ρ2 3 (5 * n ^ 2 + 31 * n + 45)
  have hL3 : RevLoopRegs n (n + 2) (5 * n ^ 2 + 30 * n + 43) (5 * n ^ 2 + 31 * n + 45) 0 ρ3 :=
    ⟨by simp [ρ3, ρ2, ρ1, setR_other, hc.1],
     by simp [ρ3, ρ2, ρ1, setR_other],
     by simp [ρ3, ρ2, setR_other],
     by simp [ρ3],
     by simp [ρ3, ρ2, ρ1, setR_other, hc.2 4 (by decide)],
     fun i hi => by
       have hi0 : i ≠ 0 := by intro e; subst e; omega
       have hi1 : i ≠ 1 := by intro e; subst e; omega
       have hi2 : i ≠ 2 := by intro e; subst e; omega
       have hi3 : i ≠ 3 := by intro e; subst e; omega
       simp [ρ3, ρ2, ρ1, setR_other _ _ hi3, setR_other _ _ hi2, setR_other _ _ hi1, hc.2 i hi0]⟩
  obtain ⟨ρ4, hc4, h42, h43, h44, p4⟩ := emitDCDivRevLoop_spec n (n + 2) 0
    (5 * n ^ 2 + 30 * n + 43) (5 * n ^ 2 + 31 * n + 45) ρ3 hL3
    (by omega) (by unfold dcTotal; omega) (by unfold dcTotal; omega)
    (Or.inr (by rw [show n + 2 - 1 = n + 1 by omega]; exact hp_last.symm))
    (Or.inr (Or.inr ⟨by omega, by omega⟩))
  have hB4 : ∀ i : Fin 17, i ≠ 0 → ρ4 i ≤ dcTotal n := by
    intro i hi0
    by_cases h5 : 5 ≤ i.val
    · rw [hc4.2.2.2.2.2 i h5]; omega
    · rcases i with ⟨v, hv⟩
      dsimp at h5
      have hcases : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by omega
      rcases hcases with h0 | h1 | h2 | h3 | h4
      · exact absurd (Fin.ext h0) hi0
      · have hie : (⟨v, hv⟩ : Fin 17) = 1 := Fin.ext h1
        rw [hie, hc4.2.1]; omega
      · have hie : (⟨v, hv⟩ : Fin 17) = 2 := Fin.ext h2
        rw [hie]; exact h42
      · have hie : (⟨v, hv⟩ : Fin 17) = 3 := Fin.ext h3
        rw [hie]; exact h43
      · have hie : (⟨v, hv⟩ : Fin 17) = 4 := Fin.ext h4
        rw [hie]; unfold dcTotal; omega
  obtain ⟨ρF, hcF, p5⟩ := zeroWork12_spec n ρ4 hc4.1
    (hc4.2.2.2.2.2 13 (by decide)) (hc4.2.2.2.2.2 14 (by decide))
    (hc4.2.2.2.2.2 15 (by decide)) (hc4.2.2.2.2.2 16 (by decide)) (dcTotal n) hB4
  have hseq := runs_seq p1 (runs_seq p2 (runs_seq p3 (runs_seq p4 p5)))
  simp only [List.nil_append, List.append_nil] at hseq
  have hout : divLoopG 0 (2 * n + 4) (14 * n + 32 + 0) (n + 1) (n + 2) (13 * n + 30) (15 * n + 34) =
      divG 0 (2 * n + 4) (n + 1) (n + 2) (13 * n + 30) := by
    unfold divG
    rw [show 13 * n + 30 + (n + 1 + 1) = 14 * n + 32 + 0 by omega,
        show 14 * n + 32 + 0 + (n + 2) = 15 * n + 34 by omega]
  rw [hout] at hseq
  refine ⟨ρF, hcF, runs_mono ?_ hseq⟩
  have hlin := hn_le_sq n
  have hn23 : (n + 1) ^ 2 ≤ (n + 1) ^ 3 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
  have hn34 : (n + 1) ^ 3 ≤ (n + 1) ^ 4 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
  have hmul : (n + 2) * (revIterBudget n + 6) ≤
      1350000 * (n + 1) ^ 4 + 850000 * (n + 1) ^ 3 + 150000 * (n + 1) ^ 2 := by
    have h2 : n + 2 ≤ 2 * (n + 1) := by omega
    have hrb : revIterBudget n + 6 = 660000 * (n + 1) ^ 3 + 402000 * (n + 1) ^ 2 + 72016 := by
      unfold revIterBudget revStepBudget; omega
    rw [hrb]
    calc (n + 2) * (660000 * (n + 1) ^ 3 + 402000 * (n + 1) ^ 2 + 72016)
        ≤ (2 * (n + 1)) * (660000 * (n + 1) ^ 3 + 402000 * (n + 1) ^ 2 + 72016) := Nat.mul_le_mul_right _ h2
      _ = 1320000 * ((n + 1) ^ 3 * (n + 1)) + 804000 * ((n + 1) ^ 2 * (n + 1)) + 144032 * (n + 1) := by
          rw [Nat.mul_add, Nat.mul_add]
          have a1 : 2 * (n + 1) * (660000 * (n + 1) ^ 3) = 1320000 * ((n + 1) ^ 3 * (n + 1)) := by
            have : 2 * 660000 = 1320000 := rfl; rw [← this]; ac_rfl
          have a2 : 2 * (n + 1) * (402000 * (n + 1) ^ 2) = 804000 * ((n + 1) ^ 2 * (n + 1)) := by
            have : 2 * 402000 = 804000 := rfl; rw [← this]; ac_rfl
          have a3 : 2 * (n + 1) * 72016 = 144032 * (n + 1) := by
            have : 2 * 72016 = 144032 := rfl; rw [← this]; ac_rfl
          rw [a1, a2, a3]
      _ = 1320000 * (n + 1) ^ 4 + 804000 * (n + 1) ^ 3 + 144032 * (n + 1) := by
          rw [← Nat.pow_succ, ← Nat.pow_succ]
      _ ≤ 1350000 * (n + 1) ^ 4 + 850000 * (n + 1) ^ 3 + 150000 * (n + 1) ^ 2 := by
          have hn12 : n + 1 ≤ (n + 1) ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
          omega
  have hdc : 72 * dcTotal n ≤ 5040 * (n + 1) ^ 2 :=
    Nat.le_trans (Nat.mul_le_mul_left 72 hMle) (Nat.le_of_eq (by rw [← Nat.mul_assoc]))
  exact dcAuxRevFin n (dcTotal n) _ hlin hn23 hn34 hmul hdc

/-! ## 2. Forward-check assembly (`emitDCFwdCheck`) -/

/-- Emitter for `divCheckFwd 0 (n + 2) (2 * n + 4) (n + 1) (3 * n + 7)` from `Clean16`. -/
def emitDCFwdCheck : Stmt 16 :=
  .seq (emitXQuad 0 3 8)
  (.seq (emitGeqBlock 2 4 3 7 4 9)
  (.seq (emitGeqBlock 1 2 2 4 7 16)
  (.seq (emitGeqBlock 2 4 0 0 10 23)
  (.seq (emitXQuad 0 12 27)
  (.seq emitDCDivFwd
  (.seq (emitCXQuad 0 6 13 5 37 58)
  (.seq (emitCXQuad 0 9 20 5 37 59)
  (.seq (emitCXQuad 0 12 27 5 37 60)
  (.seq emitDCIsZero
  (.seq (emitCXQuad 5 37 58 5 37 62)
  (.seq (emitCCXQuad 5 37 62 5 37 59 5 37 63)
  (.seq (emitCCXQuad 5 37 63 5 37 60 5 37 64)
        (emitCCXQuad 5 37 64 5 37 61 5 37 65)))))))))))))

/-- Exact list expansion of `divCheckFwd 0 (n + 2) (2 * n + 4) (n + 1) (3 * n + 7)`. -/
theorem divCheckFwd_inst (n : Nat) :
    divCheckFwd 0 (n + 2) (2 * n + 4) (n + 1) (3 * n + 7) =
      [AG.x (0 * n ^ 2 + 3 * n + 8)] ++
      geqG (2 * n + 4) (3 * n + 7) (n + 2) (4 * n + 9) ++
      geqG (1 * n + 2) (2 * n + 4) (n + 2) (7 * n + 16) ++
      geqG (2 * n + 4) (0 * n + 0) (n + 2) (10 * n + 23) ++
      [AG.x (0 * n ^ 2 + 12 * n + 27)] ++
      divG 0 (2 * n + 4) (n + 1) (n + 2) (13 * n + 30) ++
      [AG.cx (0 * n ^ 2 + 6 * n + 13) (5 * n ^ 2 + 37 * n + 58)] ++
      [AG.cx (0 * n ^ 2 + 9 * n + 20) (5 * n ^ 2 + 37 * n + 59)] ++
      [AG.cx (0 * n ^ 2 + 12 * n + 27) (5 * n ^ 2 + 37 * n + 60)] ++
      isZeroG (5 * n ^ 2 + 35 * n + 54) (5 * n ^ 2 + 37 * n + 61) (n + 2) (5 * n ^ 2 + 36 * n + 56) ++
      [AG.cx (5 * n ^ 2 + 37 * n + 58) (5 * n ^ 2 + 37 * n + 62)] ++
      [AG.ccx (5 * n ^ 2 + 37 * n + 62) (5 * n ^ 2 + 37 * n + 59) (5 * n ^ 2 + 37 * n + 63)] ++
      [AG.ccx (5 * n ^ 2 + 37 * n + 63) (5 * n ^ 2 + 37 * n + 60) (5 * n ^ 2 + 37 * n + 64)] ++
      [AG.ccx (5 * n ^ 2 + 37 * n + 64) (5 * n ^ 2 + 37 * n + 61) (5 * n ^ 2 + 37 * n + 65)] := by
  obtain ⟨hTwo, hG1, hG2, hG3, hDiv, hZ, hFl, hAnd, _⟩ := dcOffsets n
  unfold divCheckFwd
  dsimp only
  rw [hTwo, hG1, hG2, hG3, hDiv, hZ, hFl, hAnd, show n + 1 + 1 = n + 2 by omega,
      loadG_two (3 * n + 7) n, divR_dc n]
  simp only [andChainAux, List.cons_append, List.nil_append, List.append_assoc,
    Nat.zero_mul, Nat.zero_add, Nat.one_mul, Nat.add_zero]
  have e1 : 3 * n + 7 + 1 = 3 * n + 8 := by omega
  have e2 : 10 * n + 23 + 2 * (n + 2) = 12 * n + 27 := by omega
  have e3 : 4 * n + 9 + 2 * (n + 2) = 6 * n + 13 := by omega
  have e4 : 7 * n + 16 + 2 * (n + 2) = 9 * n + 20 := by omega
  have e5 : 5 * n ^ 2 + 37 * n + 58 + 1 = 5 * n ^ 2 + 37 * n + 59 := by omega
  have e6 : 5 * n ^ 2 + 37 * n + 58 + 2 = 5 * n ^ 2 + 37 * n + 60 := by omega
  have e7 : 5 * n ^ 2 + 37 * n + 58 + 3 = 5 * n ^ 2 + 37 * n + 61 := by omega
  have e8 : 5 * n ^ 2 + 37 * n + 62 + 1 = 5 * n ^ 2 + 37 * n + 63 := by omega
  have e9 : 5 * n ^ 2 + 37 * n + 62 + 2 = 5 * n ^ 2 + 37 * n + 64 := by omega
  have e10 : 5 * n ^ 2 + 37 * n + 62 + 3 = 5 * n ^ 2 + 37 * n + 65 := by omega
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10]

theorem emitDCFwdCheck_spec (n : Nat) (ρ : Regs 16) (hc : Clean16 n ρ) :
    ∃ ρ', Clean16 n ρ' ∧
      Runs [] emitDCFwdCheck ρ 0 ρ' 0
        (1200000 * (n + 1) ^ 4 + 1200000 * (n + 1) ^ 3 + 1700000 * (n + 1) ^ 2 + 700000)
        (encodeQuantumGates (compile (dcTotal n)
          (divCheckFwd 0 (n + 2) (2 * n + 4) (n + 1) (3 * n + 7)))) := by
  have hgs : geqSize (n + 2) = 3 * n + 7 := by unfold geqSize; omega
  obtain ⟨ρ1, hc1, r1⟩ := emitXQuad_spec 0 3 8 n ρ hc (by unfold dcTotal; omega) (by omega) (by omega) (by omega)
  obtain ⟨ρ2, hc2, r2⟩ := emitGeqBlock_spec 2 4 3 7 4 9 n ρ1 hc1
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by unfold dcTotal; omega) (by unfold dcTotal; omega) (by unfold dcTotal; omega)
    (by omega) (by omega) (by omega)
  obtain ⟨ρ3, hc3, r3⟩ := emitGeqBlock_spec 1 2 2 4 7 16 n ρ2 hc2
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by unfold dcTotal; omega) (by unfold dcTotal; omega) (by unfold dcTotal; omega)
    (by omega) (by omega) (by omega)
  obtain ⟨ρ4, hc4, r4⟩ := emitGeqBlock_spec 2 4 0 0 10 23 n ρ3 hc3
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by unfold dcTotal; omega) (by unfold dcTotal; omega) (by unfold dcTotal; omega)
    (by omega) (by omega) (by omega)
  obtain ⟨ρ5, hc5, r5⟩ := emitXQuad_spec 0 12 27 n ρ4 hc4 (by unfold dcTotal; omega) (by omega) (by omega) (by omega)
  obtain ⟨ρ6, hc6, r6⟩ := emitDCDivFwd_spec n ρ5 hc5
  obtain ⟨ρ7, hc7, r7⟩ := emitCXQuad_spec 0 6 13 5 37 58 n ρ6 hc6
    (by unfold dcTotal; omega) (by unfold dcTotal; omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨ρ8, hc8, r8⟩ := emitCXQuad_spec 0 9 20 5 37 59 n ρ7 hc7
    (by unfold dcTotal; omega) (by unfold dcTotal; omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨ρ9, hc9, r9⟩ := emitCXQuad_spec 0 12 27 5 37 60 n ρ8 hc8
    (by unfold dcTotal; omega) (by unfold dcTotal; omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨ρ10, hc10, r10⟩ := emitDCIsZero_spec n ρ9 hc9
  obtain ⟨ρ11, hc11, r11⟩ := emitCXQuad_spec 5 37 58 5 37 62 n ρ10 hc10
    (by unfold dcTotal; omega) (by unfold dcTotal; omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨ρ12, hc12, r12⟩ := emitCCXQuad_spec 5 37 62 5 37 59 5 37 63 n ρ11 hc11
    (by unfold dcTotal; omega) (by unfold dcTotal; omega) (by unfold dcTotal; omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨ρ13, hc13, r13⟩ := emitCCXQuad_spec 5 37 63 5 37 60 5 37 64 n ρ12 hc12
    (by unfold dcTotal; omega) (by unfold dcTotal; omega) (by unfold dcTotal; omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨ρ14, hc14, r14⟩ := emitCCXQuad_spec 5 37 64 5 37 61 5 37 65 n ρ13 hc13
    (by unfold dcTotal; omega) (by unfold dcTotal; omega) (by unfold dcTotal; omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hseq := runs_seq r1 (runs_seq r2 (runs_seq r3 (runs_seq r4 (runs_seq r5 (runs_seq r6
    (runs_seq r7 (runs_seq r8 (runs_seq r9 (runs_seq r10 (runs_seq r11 (runs_seq r12
    (runs_seq r13 r14))))))))))))
  rw [divCheckFwd_inst n]
  simp only [emitDCFwdCheck, encodeQuantumGates_compile_append, List.append_assoc]
  exact ⟨ρ14, hc14, runs_mono (by omega) hseq⟩

/-! ## 3. Bennett reverse (`emitDCRevCheck`), full emitter, and `divCheckFamily_pUniform` -/

/-- Emitter for `(divCheckFwd 0 (n + 2) (2 * n + 4) (n + 1) (3 * n + 7)).reverse` from `Clean16`. -/
def emitDCRevCheck : Stmt 16 :=
  .seq (emitCCXQuad 5 37 64 5 37 61 5 37 65)
  (.seq (emitCCXQuad 5 37 63 5 37 60 5 37 64)
  (.seq (emitCCXQuad 5 37 62 5 37 59 5 37 63)
  (.seq (emitCXQuad 5 37 58 5 37 62)
  (.seq emitDCIsZeroRev
  (.seq (emitCXQuad 0 12 27 5 37 60)
  (.seq (emitCXQuad 0 9 20 5 37 59)
  (.seq (emitCXQuad 0 6 13 5 37 58)
  (.seq emitDCDivRev
  (.seq (emitXQuad 0 12 27)
  (.seq (emitGeqRevBlock 2 4 0 0 10 23)
  (.seq (emitGeqRevBlock 1 2 2 4 7 16)
  (.seq (emitGeqRevBlock 2 4 3 7 4 9)
        (emitXQuad 0 3 8)))))))))))))

theorem emitDCRevCheck_spec (n : Nat) (ρ : Regs 16) (hc : Clean16 n ρ) :
    ∃ ρ', Clean16 n ρ' ∧
      Runs [] emitDCRevCheck ρ 0 ρ' 0
        (1400000 * (n + 1) ^ 4 + 1100000 * (n + 1) ^ 3 + 1700000 * (n + 1) ^ 2 + 700000)
        (encodeQuantumGates (compile (dcTotal n)
          (divCheckFwd 0 (n + 2) (2 * n + 4) (n + 1) (3 * n + 7)).reverse)) := by
  have hgs : geqSize (n + 2) = 3 * n + 7 := by unfold geqSize; omega
  obtain ⟨ρ1, hc1, r1⟩ := emitCCXQuad_spec 5 37 64 5 37 61 5 37 65 n ρ hc
    (by unfold dcTotal; omega) (by unfold dcTotal; omega) (by unfold dcTotal; omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨ρ2, hc2, r2⟩ := emitCCXQuad_spec 5 37 63 5 37 60 5 37 64 n ρ1 hc1
    (by unfold dcTotal; omega) (by unfold dcTotal; omega) (by unfold dcTotal; omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨ρ3, hc3, r3⟩ := emitCCXQuad_spec 5 37 62 5 37 59 5 37 63 n ρ2 hc2
    (by unfold dcTotal; omega) (by unfold dcTotal; omega) (by unfold dcTotal; omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨ρ4, hc4, r4⟩ := emitCXQuad_spec 5 37 58 5 37 62 n ρ3 hc3
    (by unfold dcTotal; omega) (by unfold dcTotal; omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨ρ5, hc5, r5⟩ := emitDCIsZeroRev_spec n ρ4 hc4
  obtain ⟨ρ6, hc6, r6⟩ := emitCXQuad_spec 0 12 27 5 37 60 n ρ5 hc5
    (by unfold dcTotal; omega) (by unfold dcTotal; omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨ρ7, hc7, r7⟩ := emitCXQuad_spec 0 9 20 5 37 59 n ρ6 hc6
    (by unfold dcTotal; omega) (by unfold dcTotal; omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨ρ8, hc8, r8⟩ := emitCXQuad_spec 0 6 13 5 37 58 n ρ7 hc7
    (by unfold dcTotal; omega) (by unfold dcTotal; omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨ρ9, hc9, r9⟩ := emitDCDivRev_spec n ρ8 hc8
  obtain ⟨ρ10, hc10, r10⟩ := emitXQuad_spec 0 12 27 n ρ9 hc9 (by unfold dcTotal; omega) (by omega) (by omega) (by omega)
  obtain ⟨ρ11, hc11, r11⟩ := emitGeqRevBlock_spec 2 4 0 0 10 23 n ρ10 hc10
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by unfold dcTotal; omega) (by unfold dcTotal; omega) (by unfold dcTotal; omega)
    (by omega) (by omega) (by omega)
  obtain ⟨ρ12, hc12, r12⟩ := emitGeqRevBlock_spec 1 2 2 4 7 16 n ρ11 hc11
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by unfold dcTotal; omega) (by unfold dcTotal; omega) (by unfold dcTotal; omega)
    (by omega) (by omega) (by omega)
  obtain ⟨ρ13, hc13, r13⟩ := emitGeqRevBlock_spec 2 4 3 7 4 9 n ρ12 hc12
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by unfold dcTotal; omega) (by unfold dcTotal; omega) (by unfold dcTotal; omega)
    (by omega) (by omega) (by omega)
  obtain ⟨ρ14, hc14, r14⟩ := emitXQuad_spec 0 3 8 n ρ13 hc13 (by unfold dcTotal; omega) (by omega) (by omega) (by omega)
  have hseq := runs_seq r1 (runs_seq r2 (runs_seq r3 (runs_seq r4 (runs_seq r5 (runs_seq r6
    (runs_seq r7 (runs_seq r8 (runs_seq r9 (runs_seq r10 (runs_seq r11 (runs_seq r12
    (runs_seq r13 r14))))))))))))
  rw [divCheckFwd_inst n]
  simp only [emitDCRevCheck, List.reverse_append, List.reverse_singleton,
    encodeQuantumGates_compile_append, List.append_assoc]
  exact ⟨ρ14, hc14, runs_mono (by omega) hseq⟩

/-- Complete `RM.Stmt 16` emitter for `divCheckFamily`. -/
def emitDivCheckFamily : Stmt 16 :=
  .seq emitDCHeader
  (.seq emitDCFwdCheck
  (.seq (emitCXQuad 5 37 65 0 3 6)
        emitDCRevCheck))

/-- **PROVED (zero `sorry`).** The complete clean-ancilla reversible divisor-witness verifier
    family `divCheckFamily` (`Stage4.DivVerify.divCheckG 0 (n+2) (2*n+4) (3*n+6) (n+1) (3*n+7)`,
    `5*n^2 + 37*n + 66` qubits) is polynomial-time uniform (`PUniformQuantum divCheckFamily`)
    in `O(n ^ 4)` register-machine steps. -/
theorem divCheckFamily_pUniform : PUniformQuantum divCheckFamily := by
  unfold PUniformQuantum
  refine polyTime_of_rm emitDivCheckFamily
    (fun n => encodeQuantumCircuit (divCheckFamily n))
    (fun n => 2600000 * (n + 1) ^ 4 + 2300000 * (n + 1) ^ 3 + 3500000 * (n + 1) ^ 2 + 1500000)
    (by
      refine ⟨10000000, 4, fun n => ?_⟩
      have h1 : n + 1 ≤ (n + 1) ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
      have h2 : (n + 1) ^ 2 ≤ (n + 1) ^ 3 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
      have h3 : (n + 1) ^ 3 ≤ (n + 1) ^ 4 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
      have h0 : 1 ≤ (n + 1) ^ 4 := Nat.one_le_pow _ _ (Nat.succ_pos n)
      dsimp only; omega)
    (fun n => by
      obtain ⟨ρ1, hc1, rHdr⟩ := emitDCHeader_spec n
      obtain ⟨ρ2, hc2, rFwd⟩ := emitDCFwdCheck_spec n ρ1 hc1
      obtain ⟨ρ3, hc3, rOut⟩ := emitCXQuad_spec 5 37 65 0 3 6 n ρ2 hc2
        (by unfold dcTotal; omega) (by unfold dcTotal; omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      obtain ⟨ρ4, hc4, rRev⟩ := emitDCRevCheck_spec n ρ3 hc3
      have htot := runs_seq rHdr (runs_seq rFwd (runs_seq rOut rRev))
      have hout :
          encodeHeader (dcAnc n) (dcOut n) ++
            (encodeQuantumGates (compile (dcTotal n)
              (divCheckFwd 0 (n + 2) (2 * n + 4) (n + 1) (3 * n + 7))) ++
            (encodeQuantumGates (compile (dcTotal n)
              [AG.cx (5 * n ^ 2 + 37 * n + 65) (0 * n ^ 2 + 3 * n + 6)]) ++
             encodeQuantumGates (compile (dcTotal n)
              (divCheckFwd 0 (n + 2) (2 * n + 4) (n + 1) (3 * n + 7)).reverse))) =
          encodeQuantumCircuit (divCheckFamily n) := by
        obtain ⟨_, _, _, _, _, _, _, hAnd, _⟩ := dcOffsets n
        unfold encodeQuantumCircuit divCheckFamily
        dsimp only
        rw [dcTotal_eq n]
        unfold divCheckG
        rw [hAnd]
        have hcx : 5 * n ^ 2 + 37 * n + 62 + 3 = 5 * n ^ 2 + 37 * n + 65 := by omega
        have hout_w : 0 * n ^ 2 + 3 * n + 6 = 3 * n + 6 := by omega
        rw [hcx, hout_w]
        simp only [encodeQuantumGates_compile_append, List.append_assoc]
      rw [hout] at htot
      have hregs : (fun i : Fin 17 => if i = 0 then n else 0) = regs0 16 n := by
        funext i; rcases i with ⟨v, hv⟩; by_cases h : v = 0
        · subst h; rfl
        · simp [regs0, Fin.ext_iff, h]
      rw [hregs] at htot
      refine ⟨ρ4, 0, ?_⟩
      exact runs_mono (by omega) htot)

end PvsBQP.Stage4.RMEmitDivCheckFull

