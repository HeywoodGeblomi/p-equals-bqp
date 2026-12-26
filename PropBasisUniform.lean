import PropBasisCore
import NormalizeConeHTUniform

/-!
# Unconditional P-Uniformity of `propBasis` & `normalizeConeBasisHT`, Strict Separation & Tightened Residual

1. **Single-pass `BitArrayRM` emitter (`propBasisEmitter`)** proving `propBasis_pUniform`:
   - Bit-array `0` stores the monotone `dirty[w]` mask (starts all-`false`, so `w` is known
     iff `w < c.ancillas ∧ A 0 w = false`, with zero initialization loop).
   - Bit-array `1` stores a monotone unary flip-count log per wire at stride `G + 1`
     (`A 1 (w * (G + 1) + j) = decide (j < flips w)`), where `G = c.gates.length`.
     Scanning `G` slots computes both the parity `flips w % 2` (`|0⟩` vs `|1⟩`) and the
     next unset slot `w * (G + 1) + flips w` for flipping `w`.
2. **Composed P-uniformity & `UniformP` theorems** for `reduceBasisHT` and `normalizeConeBasisHT`.
3. **Strict-separation witness (`coneBasisWitnessFamily`)** proving `coneBasisWitnessFamily_strict_separation`:
   simultaneously defeats `LogHadamard`, `LogToffoli`, `SplitLogToffoli`, `normalizeConeH`,
   AND `normalizeConeHT`, yet collapses to `0` Toffolis under `normalizeConeBasisHT` and
   lands in `UniformP`.
4. **Tightened irreducible open residual (`NormalizedConeBasisHTCoreCompressionOpen`)** and
   its exact biconditionals with `NormalizedConeHTCoreCompressionOpen`,
   `InterleavedInterferenceCompressionOpen`, and `P_eq_BQP_uniform`.
-/

namespace PvsBQP
namespace PropBasisUniform

open RM ReduceHUniform BitArrayRM SparseHadamardAttack InterferenceAttack FinalInterferenceAttack
open ElimZeroCtrlUniform CancelAdjTUniform NormalizeConeHTUniform PropBasisCore

/-! ## 1. Bit-Array Invariant for Known-Basis Propagation -/

/-- Monotone two-array invariant:
    - Array `0` holds `dirty[w]` (true once wire `w` becomes `unknown`).
    - Array `1` holds unary flip-counts `flips w < stride` at `w * stride + j`. -/
def ArrInv {m : Nat} (stride : Nat) (flips : Fin m → Nat) (A : Arrs) : Prop :=
  (∀ w : Fin m, flips w < stride) ∧
  (∀ (w : Fin m) (j : Nat), j < stride → A 1 (w.val * stride + j) = decide (j < flips w))

def stateOfArr {m : Nat} (anc : Nat) (flips : Fin m → Nat) (A : Arrs) : Fin m → WireState :=
  fun w =>
    if w.val < anc ∧ A 0 w.val = false then
      if flips w % 2 = 0 then .zero else .one
    else .unknown

def incFlip {m : Nat} (flips : Fin m → Nat) (t : Fin m) : Fin m → Nat :=
  fun w => if w = t then flips w + 1 else flips w

def stateCode : WireState → Nat
  | .zero => 0
  | .one => 1
  | .unknown => 2

theorem arrInv_init {m : Nat} (G : Nat) :
    ArrInv (m := m) (G + 1) (fun _ => 0) arrs0 :=
  ⟨fun _ => Nat.zero_lt_succ G, fun _ _ _ => rfl⟩

theorem stateOfArr_init (n anc : Nat) :
    stateOfArr (m := n + anc) anc (fun _ => 0) arrs0 = initBasisMask n anc := by
  funext w
  simp [stateOfArr, arrs0, initBasisMask]

theorem arrInv_dirty {m : Nat} {stride : Nat} {flips : Fin m → Nat} {A : Arrs}
    (hInv : ArrInv stride flips A) (t : Fin m) :
    ArrInv stride flips (setArr A 0 t.val) :=
  ⟨hInv.1, fun w j hj => by simp only [setArr]; exact hInv.2 w j hj⟩

theorem stateOfArr_dirty {m : Nat} (anc : Nat) (flips : Fin m → Nat) (A : Arrs) (t : Fin m) :
    stateOfArr anc flips (setArr A 0 t.val) = dirtyState (stateOfArr anc flips A) t := by
  funext w
  unfold stateOfArr dirtyState updState setArr
  by_cases h : w = t
  · subst h; simp
  · have hne : w.val ≠ t.val := fun e => h (Fin.ext e)
    simp [h, hne]

private theorem mul_add_ne_of_ne {a b s j k : Nat} (hne : a ≠ b) (hj : j < s) (hk : k < s) :
    a * s + j ≠ b * s + k := by
  intro heq
  have h1 : (a * s + j) / s = (b * s + k) / s := congrArg (· / s) heq
  have hs : 0 < s := by omega
  rw [Nat.mul_comm a s, Nat.mul_comm b s, Nat.mul_add_div hs, Nat.mul_add_div hs, Nat.div_eq_of_lt hj, Nat.div_eq_of_lt hk] at h1
  omega

theorem arrInv_flip {m : Nat} {stride : Nat} {flips : Fin m → Nat} {A : Arrs}
    (hInv : ArrInv stride flips A) (t : Fin m) (hlt : flips t + 1 < stride) :
    ArrInv stride (incFlip flips t) (setArr A 1 (t.val * stride + flips t)) := by
  constructor
  · intro w
    unfold incFlip
    by_cases h : w = t
    · subst h; simp [hlt]
    · simp [h, hInv.1 w]
  · intro w j hj
    unfold incFlip setArr
    by_cases h : w = t
    · subst h
      simp only [↓reduceIte]
      by_cases hje : j = flips w
      · subst hje; simp
      · have hne : w.val * stride + j ≠ w.val * stride + flips w := by omega
        simp only [hne, and_false, ↓reduceIte]
        rw [hInv.2 w j hj]
        cases hlt1 : decide (j < flips w) <;> cases hlt2 : decide (j < flips w + 1)
        · rfl
        · simp only [decide_eq_false_iff_not, decide_eq_true_eq] at hlt1 hlt2; omega
        · simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hlt1 hlt2; omega
        · rfl
    · have hwne : w.val ≠ t.val := fun e => h (Fin.ext e)
      have hne : w.val * stride + j ≠ t.val * stride + flips t :=
        mul_add_ne_of_ne hwne hj (hInv.1 t)
      simp only [h, hne, and_false, ↓reduceIte]
      exact hInv.2 w j hj

theorem stateOfArr_flip {m : Nat} (anc stride : Nat) (flips : Fin m → Nat) (A : Arrs) (t : Fin m) :
    stateOfArr anc (incFlip flips t) (setArr A 1 (t.val * stride + flips t)) =
      flipState (stateOfArr anc flips A) t := by
  funext w
  unfold stateOfArr flipState updState incFlip setArr
  simp only [show (0 : Fin 2) ≠ 1 from by decide, false_and, ↓reduceIte]
  by_cases h : w = t
  · subst h
    simp only [↓reduceIte]
    by_cases hk : w.val < anc ∧ A 0 w.val = false
    · simp only [hk, and_self, ↓reduceIte]
      have hmod : flips w % 2 = 0 ∨ flips w % 2 = 1 := by omega
      rcases hmod with hm | hm
      · have hm' : (flips w + 1) % 2 ≠ 0 := by omega
        simp [hm, hm', WireState.flip]
      · have hm' : (flips w + 1) % 2 = 0 := by omega
        simp [hm, hm', WireState.flip]
    · simp [hk, WireState.flip]
  · simp [h]

/-! ## 2. Register Layout & Helper Statements -/

abbrev rPS1     : Rg := 40
abbrev rPS2     : Rg := 41
abbrev rPFlip   : Rg := 42
abbrev rPDirty  : Rg := 43
abbrev rPMax    : Rg := 59
abbrev rPStride : Rg := 60
abbrev rPPos    : Rg := 61
abbrev rPRem    : Rg := 62
abbrev rPPar    : Rg := 63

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

private theorem ArrRuns.out {k : Nat} {w : List OutSym} {s : ArrStmt k} {ρ ρ' : Regs k}
    {p p' b : Nat} {A A' : Arrs} {o o' : List OutSym}
    (h : ArrRuns w s ρ p A ρ' p' A' b o) (heq : o = o') :
    ArrRuns w s ρ p A ρ' p' A' b o' := heq ▸ h

@[simp] private theorem val_rPS1 : rPS1.val = 40 := rfl
@[simp] private theorem val_rPS2 : rPS2.val = 41 := rfl
@[simp] private theorem val_rPFlip : rPFlip.val = 42 := rfl
@[simp] private theorem val_rPDirty : rPDirty.val = 43 := rfl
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
@[simp] private theorem val_rPMax : rPMax.val = 59 := rfl
@[simp] private theorem val_rPStride : rPStride.val = 60 := rfl
@[simp] private theorem val_rPPos : rPPos.val = 61 := rfl
@[simp] private theorem val_rPRem : rPRem.val = 62 := rfl
@[simp] private theorem val_rPPar : rPPar.val = 63 := rfl

private theorem cb_mul_le (B : Nat) :
    cb ((B + 1) * (B + 1)) 100 2 ≤ cb B 400 4 := by
  unfold cb
  have h1 : (B + 1) * (B + 1) + 1 ≤ 2 * (B + 1) ^ 2 := by
    rw [← Nat.pow_two]; have := one_le_pw B 2; omega
  have h2 : ((B + 1) * (B + 1) + 1) ^ 2 ≤ (2 * (B + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h1 2
  have h3 : (2 * (B + 1) ^ 2) ^ 2 = 4 * (B + 1) ^ 4 := by
    rw [Nat.mul_pow, ← Nat.pow_mul]
  rw [h3] at h2
  omega

/-- Toggle `r ∈ {0, 1}`: `0 ↦ 1`, `1 ↦ 0`. -/
def toggleBit (r : Rg) : Stmt NR := .ifZ r (.inc r) (.dec r)

theorem toggleBit_spec {w : List OutSym} (r : Rg) (ρ : Regs NR) (p : Nat) (h01 : ρ r ≤ 1) :
    Runs w (toggleBit r) ρ p (setR ρ r (1 - ρ r)) p 6 [] := by
  by_cases hz : ρ r = 0
  · have rI := Runs.inc (w := w) r ρ p
    have heq : setR ρ r (ρ r + 1) = setR ρ r (1 - ρ r) := by rw [hz]
    rw [heq] at rI
    exact let ⟨c, hc, he⟩ := rI; ⟨c + 2, by omega, .ifZT hz he⟩
  · have h1 : ρ r = 1 := by omega
    have rD := Runs.dec (w := w) r ρ p
    have heq : setR ρ r (ρ r - 1) = setR ρ r (1 - ρ r) := by rw [h1]
    rw [heq] at rD
    exact let ⟨c, hc, he⟩ := rD; ⟨c + 4, by omega, .ifZF hz he⟩

/-- Set `r := 2`. -/
def setTwo (r : Rg) : Stmt NR := .seq (clear r) (.seq (.inc r) (.inc r))

theorem setTwo_spec {w : List OutSym} (B : Nat) (r : Rg) (ρ : Regs NR) (p : Nat) (hrB : ρ r ≤ B) :
    Runs w (setTwo r) ρ p (setR ρ r 2) p (6 * B + 6) [] := by
  have r1 := clear_spec (w := w) r ρ p
  have r2 := Runs.inc (w := w) r (setR ρ r 0) p
  have r3 := Runs.inc (w := w) r (setR ρ r 1) p
  have heq2 : setR (setR ρ r 0) r ((setR ρ r 0) r + 1) = setR ρ r 1 := by simp
  have heq3 : setR (setR ρ r 1) r ((setR ρ r 1) r + 1) = setR ρ r 2 := by simp
  rw [heq2] at r2; rw [heq3] at r3
  exact ((r1.seq (r2.seq r3)).mono (by omega)).out (by simp)

/-- Scan unary flip-count of wire `rWire` in bit-array 1:
    sets `rPPos := ρ rWire * ρ rPStride + flips w`, `rDst := flips w % 2`, and `rPRem := 0`. -/
def scanFlipsStmt (rWire rDst : Rg) : ArrStmt NR :=
  .seq (.base (setE rPPos (.mul (.reg rWire) (.reg rPStride))))
    (.seq (.base (clear rDst))
      (.seq (.base (setE rPRem (.reg rPMax)))
        (.whileDec rPRem
          (.ifBit 1 rPPos
            (.seq (.base (.inc rPPos)) (.base (toggleBit rDst)))
            (.base .skip)))))

theorem scanFlipsStmt_spec {w : List OutSym} {m : Nat} (B G : Nat) (flips : Fin m → Nat) (A : Arrs)
    (rWire rDst : Rg) (wi : Fin m)
    (hInv : ArrInv (G + 1) flips A)
    (hwS : rWire ∉ scratch) (hdS : rDst ∉ scratch)
    (hdp : rDst ≠ rPPos) (hdr : rDst ≠ rPRem) (hdm : rDst ≠ rPMax)
    (ρ : Regs NR) (p : Nat) (hc : Clean ρ)
    (hWire : ρ rWire = wi.val) (hMax : ρ rPMax = G) (hStr : ρ rPStride = G + 1)
    (hPosB : ρ rPPos ≤ (B + 1) * (B + 1)) (hDstB : ρ rDst ≤ B) (hRemB : ρ rPRem ≤ B)
    (hmB : m ≤ B) (hGB : G + 1 ≤ B) :
    ArrRuns w (scanFlipsStmt rWire rDst) ρ p A
      (setR (setR (setR ρ rPPos (wi.val * (G + 1) + flips wi)) rDst (flips wi % 2)) rPRem 0)
      p A (cb B 600 4) [] := by
  let B2 := (B + 1) * (B + 1)
  have hwLt : wi.val ≤ B := by have := wi.isLt; omega
  have hProdLe : wi.val * (G + 1) ≤ B2 := by
    dsimp [B2]; exact Nat.mul_le_mul (by omega) (by omega)
  have hB1LeB2 : B ≤ B2 := by
    dsimp [B2]
    have h1 : B + 1 ≤ (B + 1) * (B + 1) := Nat.le_mul_of_pos_right (B + 1) (by omega)
    omega
  -- 1. rPPos := rWire * rPStride
  let eMul : Ex NR := .mul (.reg rWire) (.reg rPStride)
  have hgMul : Good eMul := by
    refine ⟨fun x hx => ?_, by simp [eMul, Ex.need]⟩
    simp only [eMul, Ex.regs, List.mem_append, List.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hwS
    · decide
  have hallMul : eMul.AllLe ρ B2 := by
    simp only [eMul, Ex.AllLe, Ex.eval, hWire, hStr]
    exact ⟨hProdLe, by omega, by omega⟩
  have rMul := setE_spec (w := w) B2 rPPos (by decide) eMul hgMul ρ p hc hallMul hPosB
  have hMulEval : eMul.eval ρ = wi.val * (G + 1) := by simp [eMul, Ex.eval, hWire, hStr]
  rw [hMulEval] at rMul
  let ρ1 := setR ρ rPPos (wi.val * (G + 1))
  have hc1 : Clean ρ1 := hc.setR rPPos (by decide) _
  -- 2. clear rDst
  have rClr := clear_spec (w := w) rDst ρ1 p
  have hDst1 : ρ1 rDst = ρ rDst := setR_other _ _ hdp
  rw [hDst1] at rClr
  let ρ2 := setR ρ1 rDst 0
  have hc2 : Clean ρ2 := hc1.setR rDst hdS 0
  -- 3. rPRem := rPMax
  let eMax : Ex NR := .reg rPMax
  have hgMax : Good eMax := ⟨fun x hx => by simp [eMax, Ex.regs] at hx; subst hx; decide, by simp [eMax, Ex.need]⟩
  have hMax2 : ρ2 rPMax = G := by
    dsimp [ρ2, ρ1]; rw [setR_other _ _ hdm.symm, setR_other _ _ (by decide)]; exact hMax
  have hallMax : eMax.AllLe ρ2 B := by simp [eMax, Ex.AllLe, hMax2]; omega
  have hRem2 : ρ2 rPRem = ρ rPRem := by
    dsimp [ρ2, ρ1]; rw [setR_other _ _ hdr.symm, setR_other _ _ (by decide)]
  have rRem := setE_spec (w := w) B rPRem (by decide) eMax hgMax ρ2 p hc2 hallMax (by rw [hRem2]; exact hRemB)
  have hMaxEval : eMax.eval ρ2 = G := hMax2
  rw [hMaxEval] at rRem
  let ρ3 := setR ρ2 rPRem G
  -- 4. whileDec rPRem loop
  have hLoop : ∀ (d j : Nat) (ρL : Regs NR),
      j ≤ flips wi → flips wi ≤ j + d →
      ρL rPPos = wi.val * (G + 1) + j →
      ρL rDst = j % 2 →
      ρL rPRem = d →
      ArrRuns w (.whileDec rPRem
        (.ifBit 1 rPPos (.seq (.base (.inc rPPos)) (.base (toggleBit rDst))) (.base .skip)))
        ρL p A
        (setR (setR (setR ρL rPPos (wi.val * (G + 1) + flips wi)) rDst (flips wi % 2)) rPRem 0)
        p A (d * (2 * B2 + 20) + 2) [] := by
    intro d
    induction d with
    | zero =>
      intro j ρL hj1 hj2 hP hD hR
      have hje : j = flips wi := by omega
      subst hje
      have hEq : setR (setR (setR ρL rPPos (wi.val * (G + 1) + flips wi)) rDst (flips wi % 2)) rPRem 0 = ρL := by
        funext x
        by_cases h1 : x = rPRem; · subst h1; simp [setR, hR]
        by_cases h2 : x = rDst; · subst h2; rw [setR_other _ _ h1, setR_same]; exact hD.symm
        by_cases h3 : x = rPPos; · subst h3; rw [setR_other _ _ h1, setR_other _ _ h2, setR_same]; exact hP.symm
        simp [setR, h1, h2, h3]
      rw [hEq]
      exact ⟨2, by omega, .whileDecZ hR⟩
    | succ d ih =>
      intro j ρL hj1 hj2 hP hD hR
      let ρL1 := setR ρL rPRem d
      have hP1 : ρL1 rPPos = wi.val * (G + 1) + j := by dsimp [ρL1]; rw [setR_other _ _ (by decide)]; exact hP
      have hD1 : ρL1 rDst = j % 2 := by dsimp [ρL1]; rw [setR_other _ _ hdr]; exact hD
      have hR1 : ρL1 rPRem = d := by simp [ρL1]
      have hjLtS : j < G + 1 := Nat.lt_of_le_of_lt hj1 (hInv.1 wi)
      have hP1Le : ρL1 rPPos ≤ B2 := by
        rw [hP1]
        have h1 : (wi.val + 1) * (G + 1) ≤ B2 := by dsimp [B2]; exact Nat.mul_le_mul (by have := wi.isLt; omega) (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      have hBit := hInv.2 wi j hjLtS
      by_cases hlt : j < flips wi
      · have hA1 : A 1 (ρL1 rPPos) = true := by rw [hP1, hBit, decide_eq_true hlt]
        have rInc := ofRuns (A := A) (Runs.inc (w := w) rPPos ρL1 p)
        let ρL2 := setR ρL1 rPPos (wi.val * (G + 1) + (j + 1))
        have hIncEq : setR ρL1 rPPos (ρL1 rPPos + 1) = ρL2 := by rw [hP1]; simp [ρL2, Nat.add_assoc]
        rw [hIncEq] at rInc
        have hD2 : ρL2 rDst = j % 2 := by dsimp [ρL2]; rw [setR_other _ _ hdp]; exact hD1
        have rTog := ofRuns (A := A) (toggleBit_spec (w := w) rDst ρL2 p (by rw [hD2]; omega))
        let ρL3 := setR ρL2 rDst ((j + 1) % 2)
        have hTogEq : setR ρL2 rDst (1 - ρL2 rDst) = ρL3 := by
          dsimp [ρL3]; congr 1; rw [hD2]; omega
        rw [hTogEq] at rTog
        have rBody := rInc.seq rTog
        have rIf : ArrRuns w (.ifBit 1 rPPos (.seq (.base (.inc rPPos)) (.base (toggleBit rDst))) (.base .skip))
            ρL1 p A ρL3 p A (2 * B2 + 12) [] :=
          let ⟨cx, hcx, hex⟩ := rBody; ⟨2 * ρL1 rPPos + 3 + cx, by omega, by simpa using ArrExec.ifBitT hA1 hex⟩
        have rRest := ih (j + 1) ρL3 (by omega) (by omega)
          (by dsimp [ρL3, ρL2]; rw [setR_other _ _ hdp.symm, setR_same])
          (by simp [ρL3])
          (by dsimp [ρL3, ρL2, ρL1]; rw [setR_other _ _ hdr.symm, setR_other _ _ (by decide), setR_same])
        have hEndEq : setR (setR (setR ρL3 rPPos (wi.val * (G + 1) + flips wi)) rDst (flips wi % 2)) rPRem 0 =
            setR (setR (setR ρL rPPos (wi.val * (G + 1) + flips wi)) rDst (flips wi % 2)) rPRem 0 := by
          funext x
          by_cases h1 : x = rPRem; · subst h1; simp [setR]
          by_cases h2 : x = rDst; · subst h2; simp [setR, h1]
          by_cases h3 : x = rPPos; · subst h3; simp [setR, h1, h2]
          simp [ρL3, ρL2, ρL1, setR, h1, h2, h3]
        rw [hEndEq] at rRest
        obtain ⟨c1, hc1, he1⟩ := rIf
        obtain ⟨c2, hc2, he2⟩ := rRest
        refine ⟨2 + c1 + 1 + c2, ?_, ?_⟩
        · rw [Nat.succ_mul]; omega
        · simpa using ArrExec.whileDecS hR he1 he2
      · have hA0 : A 1 (ρL1 rPPos) = false := by rw [hP1, hBit, decide_eq_false hlt]
        have rSkip : ArrRuns w (.base .skip) ρL1 p A ρL1 p A 0 [] := ⟨0, Nat.le_refl 0, .base (.skip ρL1 p)⟩
        have rIf : ArrRuns w (.ifBit 1 rPPos (.seq (.base (.inc rPPos)) (.base (toggleBit rDst))) (.base .skip))
            ρL1 p A ρL1 p A (2 * B2 + 12) [] :=
          let ⟨cx, hcx, hex⟩ := rSkip; ⟨2 * ρL1 rPPos + 3 + (cx + 1), by omega, ArrExec.ifBitF hA0 hex⟩
        have rRest := ih j ρL1 hj1 (by omega) hP1 hD1 hR1
        have hEndEq : setR (setR (setR ρL1 rPPos (wi.val * (G + 1) + flips wi)) rDst (flips wi % 2)) rPRem 0 =
            setR (setR (setR ρL rPPos (wi.val * (G + 1) + flips wi)) rDst (flips wi % 2)) rPRem 0 := by
          funext x
          by_cases h1 : x = rPRem; · subst h1; simp [setR]
          by_cases h2 : x = rDst; · subst h2; simp [setR, h1]
          by_cases h3 : x = rPPos; · subst h3; simp [setR, h1, h2]
          simp [ρL1, setR, h1, h2, h3]
        rw [hEndEq] at rRest
        obtain ⟨c1, hc1, he1⟩ := rIf
        obtain ⟨c2, hc2, he2⟩ := rRest
        refine ⟨2 + c1 + 1 + c2, ?_, ?_⟩
        · rw [Nat.succ_mul]; omega
        · simpa using ArrExec.whileDecS hR he1 he2
  have rL := hLoop G 0 ρ3 (Nat.zero_le _) (by have := hInv.1 wi; omega)
    (by dsimp [ρ3, ρ2, ρ1]; rw [setR_other _ _ (by decide), setR_other _ _ hdp.symm, setR_same, Nat.add_zero])
    (by dsimp [ρ3, ρ2]; rw [setR_other _ _ hdr, setR_same])
    (by simp [ρ3])
  have hFinEq : setR (setR (setR ρ3 rPPos (wi.val * (G + 1) + flips wi)) rDst (flips wi % 2)) rPRem 0 =
      setR (setR (setR ρ rPPos (wi.val * (G + 1) + flips wi)) rDst (flips wi % 2)) rPRem 0 := by
    funext x
    by_cases h1 : x = rPRem; · subst h1; simp [setR]
    by_cases h2 : x = rDst; · subst h2; simp [setR, h1]
    by_cases h3 : x = rPPos; · subst h3; simp [setR, h1, h2]
    simp [ρ3, ρ2, ρ1, setR, h1, h2, h3]
  rw [hFinEq] at rL
  have hAll := (ofRuns rMul).seq ((ofRuns rClr).seq ((ofRuns rRem).seq rL))
  refine ArrRuns.out (hAll.mono ?_) (by simp)
  have hMulC : cb B2 (eMul.cc + 20) (max eMul.dd 1) ≤ cb B 400 4 := by
    have h1 : cb B2 (eMul.cc + 20) (max eMul.dd 1) ≤ cb B2 100 2 := by
      simp [eMul, Ex.cc, Ex.dd, cb]; omega
    exact Nat.le_trans h1 (cb_mul_le B)
  have hMaxC : cb B (eMax.cc + 20) (max eMax.dd 1) ≤ cb B 40 4 := by
    have h1 : cb B (eMax.cc + 20) (max eMax.dd 1) ≤ cb B 40 1 := by
      simp [eMax, Ex.cc, Ex.dd, cb]; omega
    exact Nat.le_trans h1 (cb_d (by omega))
  have hLoopC : G * (2 * B2 + 20) ≤ cb B 30 4 := by
    have hGLe : G ≤ B + 1 := by omega
    have hB2Le : 2 * B2 + 20 ≤ 22 * (B + 1) ^ 2 := by
      dsimp [B2]; rw [← Nat.pow_two]; have := one_le_pw B 2; omega
    have hP3 : (B + 1) * (22 * (B + 1) ^ 2) = 22 * (B + 1) ^ 3 := by
      rw [Nat.mul_left_comm, ← Nat.pow_succ']
    have h34 : cb B 22 3 ≤ cb B 30 4 := by
      have h := cb_d (B := B) (c := 22) (d := 3) (d' := 4) (by omega)
      unfold cb at h ⊢; omega
    unfold cb at h34 ⊢
    calc G * (2 * B2 + 20) ≤ (B + 1) * (22 * (B + 1) ^ 2) := Nat.mul_le_mul hGLe hB2Le
      _ = 22 * (B + 1) ^ 3 := hP3
      _ ≤ 30 * (B + 1) ^ 4 := h34
  unfold cb at hMulC hMaxC hLoopC ⊢
  have hp1 : B + 1 ≤ (B + 1) ^ 4 := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ B + 1) (by omega : 1 ≤ 4); simpa using this
  have := one_le_pw B 4
  omega

/-- Read `stateCode (stateOfArr anc flips A w)` into `rDst ∈ {0, 1, 2}`. -/
def readWireState (rWire rDst : Rg) : ArrStmt NR :=
  .ifBit 0 rWire
    (.base (setTwo rDst))
    (.seq (.base (setLtFlag rPPar rWire rCAnc))
      (.seq (.base (setTwo rDst))
        (.whileDec rPPar (scanFlipsStmt rWire rDst))))

theorem readWireState_spec {w : List OutSym} {m : Nat} (B G anc : Nat)
    (flips : Fin m → Nat) (A : Arrs) (rWire rDst : Rg) (wi : Fin m)
    (hInv : ArrInv (G + 1) flips A)
    (hwS : rWire ∉ scratch) (hdS : rDst ∉ scratch)
    (hwd : rWire ≠ rDst) (hwpar : rWire ≠ rPPar)
    (hdp : rDst ≠ rPPos) (hdr : rDst ≠ rPRem) (hdm : rDst ≠ rPMax)
    (hdstr : rDst ≠ rPStride) (hdpar : rDst ≠ rPPar)
    (ρ : Regs NR) (p : Nat) (hc : Clean ρ)
    (hWire : ρ rWire = wi.val) (hAnc : ρ rCAnc = anc)
    (hMax : ρ rPMax = G) (hStr : ρ rPStride = G + 1)
    (hPosB : ρ rPPos ≤ (B + 1) * (B + 1)) (hDstB : ρ rDst ≤ B)
    (hRemB : ρ rPRem ≤ B) (hParB : ρ rPPar ≤ B)
    (hmB : m ≤ B) (hAncB : anc ≤ B) (hGB : G + 1 ≤ B) (hB2 : 2 ≤ B) :
    ∃ pos' rem' par',
      pos' ≤ (B + 1) * (B + 1) ∧ rem' ≤ B ∧ par' ≤ B ∧
      ArrRuns w (readWireState rWire rDst) ρ p A
        (setR (setR (setR (setR ρ rPPos pos') rPRem rem') rPPar par') rDst
          (stateCode (stateOfArr anc flips A wi)))
        p A (cb B 1000 4) [] := by
  by_cases hdirty : A 0 wi.val = true
  · have hA : A 0 (ρ rWire) = true := by rw [hWire]; exact hdirty
    have hCode : stateCode (stateOfArr anc flips A wi) = 2 := by
      simp [stateOfArr, hdirty, stateCode]
    have r2 := ofRuns (A := A) (setTwo_spec (w := w) B rDst ρ p hDstB)
    have rIf : ArrRuns w (readWireState rWire rDst) ρ p A (setR ρ rDst 2) p A (8 * B + 10) [] :=
      let ⟨c, hc', he⟩ := r2; ⟨2 * ρ rWire + 3 + c, by rw [hWire]; have := wi.isLt; omega, .ifBitT hA he⟩
    refine ⟨ρ rPPos, ρ rPRem, ρ rPPar, hPosB, hRemB, hParB, ?_⟩
    have hEq : setR (setR (setR (setR ρ rPPos (ρ rPPos)) rPRem (ρ rPRem)) rPPar (ρ rPPar)) rDst
        (stateCode (stateOfArr anc flips A wi)) = setR ρ rDst 2 := by
      rw [hCode]
      funext x
      by_cases h1 : x = rDst; · subst h1; simp [setR]
      by_cases h2 : x = rPPar; · subst h2; simp [setR, h1]
      by_cases h3 : x = rPRem; · subst h3; simp [setR, h1, h2]
      by_cases h4 : x = rPPos; · subst h4; simp [setR, h1, h2, h3]
      simp [setR, h1, h2, h3, h4]
    rw [hEq]
    refine rIf.mono ?_
    unfold cb
    have hp1 : B + 1 ≤ (B + 1) ^ 4 := by
      have := Nat.pow_le_pow_right (by omega : 1 ≤ B + 1) (by omega : 1 ≤ 4); simpa using this
    omega
  · have hA0 : A 0 wi.val = false := by cases h : A 0 wi.val <;> simp_all
    have hA : A 0 (ρ rWire) = false := by rw [hWire]; exact hA0
    have hwLtB : ρ rWire + 1 ≤ B := by rw [hWire]; have := wi.isLt; omega
    have rLt := ofRuns (A := A) (setLtFlag_spec (w := w) B rPPar rWire rCAnc (by decide) hwS (by decide)
      ρ p hc hParB hwLtB (by rw [hAnc]; exact hAncB))
    let ρ1 := setR ρ rPPar (if wi.val < anc then 1 else 0)
    have hLtEq : setR ρ rPPar (if ρ rWire < ρ rCAnc then 1 else 0) = ρ1 := by rw [hWire, hAnc]
    rw [hLtEq] at rLt
    have hc1 : Clean ρ1 := hc.setR rPPar (by decide) _
    have hDst1 : ρ1 rDst ≤ B := by dsimp [ρ1]; rw [setR_other _ _ hdpar]; exact hDstB
    have rTwo := ofRuns (A := A) (setTwo_spec (w := w) B rDst ρ1 p hDst1)
    let ρ2 := setR ρ1 rDst 2
    have hc2 : Clean ρ2 := hc1.setR rDst hdS 2
    by_cases hlt : wi.val < anc
    · have hPar2 : ρ2 rPPar = 1 := by
        dsimp [ρ2, ρ1]; rw [setR_other _ _ hdpar.symm, setR_same]; simp [hlt]
      let ρ3 := setR ρ2 rPPar 0
      have hc3 : Clean ρ3 := hc2.setR rPPar (by decide) 0
      have rScan := scanFlipsStmt_spec (w := w) B G flips A rWire rDst wi hInv
        hwS hdS hdp hdr hdm ρ3 p hc3
        (by dsimp [ρ3, ρ2, ρ1]; rw [setR_other _ _ hwpar, setR_other _ _ hwd, setR_other _ _ hwpar]; exact hWire)
        (by dsimp [ρ3, ρ2, ρ1]; rw [setR_other _ _ (by decide), setR_other _ _ hdm.symm, setR_other _ _ (by decide)]; exact hMax)
        (by dsimp [ρ3, ρ2, ρ1]; rw [setR_other _ _ (by decide), setR_other _ _ hdstr.symm, setR_other _ _ (by decide)]; exact hStr)
        (by dsimp [ρ3, ρ2, ρ1]; rw [setR_other _ _ (by decide), setR_other _ _ hdp.symm, setR_other _ _ (by decide)]; exact hPosB)
        (by dsimp [ρ3, ρ2]; rw [setR_other _ _ hdpar, setR_same]; omega)
        (by dsimp [ρ3, ρ2, ρ1]; rw [setR_other _ _ (by decide), setR_other _ _ hdr.symm, setR_other _ _ (by decide)]; exact hRemB)
        hmB hGB
      let ρ4 := setR (setR (setR ρ3 rPPos (wi.val * (G + 1) + flips wi)) rDst (flips wi % 2)) rPRem 0
      have hPar4 : ρ4 rPPar = 0 := by
        dsimp [ρ4, ρ3]; rw [setR_other _ _ (by decide), setR_other _ _ hdpar.symm, setR_other _ _ (by decide), setR_same]
      have rWhile : ArrRuns w (.whileDec rPPar (scanFlipsStmt rWire rDst)) ρ2 p A ρ4 p A (cb B 600 4 + 5) [] :=
        let ⟨c1, hc1', he1⟩ := rScan
        ⟨2 + c1 + 1 + 2, by omega, by simpa using ArrExec.whileDecS hPar2 he1 (.whileDecZ hPar4)⟩
      have rBody := ArrRuns.out (o' := []) (rLt.seq (rTwo.seq rWhile)) (by simp)
      have rIf : ArrRuns w (readWireState rWire rDst) ρ p A ρ4 p A (2 * B + 4 + cb B 200 1 + (6 * B + 6) + (cb B 600 4 + 5)) [] :=
        let ⟨cx, hcx, hex⟩ := rBody; ⟨2 * ρ rWire + 3 + (cx + 1), by rw [hWire]; have := wi.isLt; omega, ArrExec.ifBitF hA hex⟩
      have hCode : stateCode (stateOfArr anc flips A wi) = flips wi % 2 := by
        unfold stateOfArr stateCode
        simp only [hlt, hA0, and_self, ↓reduceIte]
        have hm : flips wi % 2 = 0 ∨ flips wi % 2 = 1 := by omega
        rcases hm with h0 | h1
        · simp [h0]
        · simp [h1]
      have hPos' : wi.val * (G + 1) + flips wi ≤ (B + 1) * (B + 1) := by
        have h1 : wi.val < B := by have := wi.isLt; omega
        have h2 : flips wi < G + 1 := hInv.1 wi
        have h3 : (wi.val + 1) * (G + 1) ≤ (B + 1) * (B + 1) := Nat.mul_le_mul (by omega) (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h3
        omega
      refine ⟨wi.val * (G + 1) + flips wi, 0, 0, hPos', Nat.zero_le B, Nat.zero_le B, ?_⟩
      have hEq : setR (setR (setR (setR ρ rPPos (wi.val * (G + 1) + flips wi)) rPRem 0) rPPar 0) rDst
          (stateCode (stateOfArr anc flips A wi)) = ρ4 := by
        rw [hCode]
        funext x
        by_cases h1 : x = rDst; · subst h1; dsimp [ρ4]; rw [setR_same, setR_other _ _ hdr, setR_same]
        by_cases h2 : x = rPRem; · subst h2; dsimp [ρ4]; rw [setR_other _ _ hdr.symm, setR_other _ _ (by decide), setR_same, setR_same]
        by_cases h3 : x = rPPar; · subst h3; dsimp [ρ4, ρ3]; rw [setR_other _ _ hdpar.symm, setR_same, setR_other _ _ (by decide), setR_other _ _ hdpar.symm, setR_other _ _ (by decide), setR_same]
        by_cases h4 : x = rPPos; · subst h4; dsimp [ρ4]; rw [setR_other _ _ hdp.symm, setR_other _ _ (by decide), setR_other _ _ (by decide), setR_same, setR_other _ _ (by decide), setR_other _ _ hdp.symm, setR_same]
        simp [ρ4, ρ3, ρ2, ρ1, setR, h1, h2, h3, h4]
      rw [hEq]
      refine rIf.mono ?_
      have h1 : cb B 200 1 ≤ cb B 200 4 := cb_d (by omega)
      unfold cb at h1 ⊢
      have hp1 : B + 1 ≤ (B + 1) ^ 4 := by
        have := Nat.pow_le_pow_right (by omega : 1 ≤ B + 1) (by omega : 1 ≤ 4); simpa using this
      have := one_le_pw B 4
      omega
    · have hPar2 : ρ2 rPPar = 0 := by
        dsimp [ρ2, ρ1]; rw [setR_other _ _ hdpar.symm, setR_same]; simp [hlt]
      have rWhile : ArrRuns w (.whileDec rPPar (scanFlipsStmt rWire rDst)) ρ2 p A ρ2 p A 2 [] :=
        ⟨2, Nat.le_refl 2, .whileDecZ hPar2⟩
      have rBody := ArrRuns.out (o' := []) (rLt.seq (rTwo.seq rWhile)) (by simp)
      have rIf : ArrRuns w (readWireState rWire rDst) ρ p A ρ2 p A (2 * B + 4 + cb B 200 1 + (6 * B + 6) + 2) [] :=
        let ⟨cx, hcx, hex⟩ := rBody; ⟨2 * ρ rWire + 3 + (cx + 1), by rw [hWire]; have := wi.isLt; omega, ArrExec.ifBitF hA hex⟩
      have hCode : stateCode (stateOfArr anc flips A wi) = 2 := by
        simp [stateOfArr, hlt, stateCode]
      refine ⟨ρ rPPos, ρ rPRem, 0, hPosB, hRemB, Nat.zero_le B, ?_⟩
      have hEq : setR (setR (setR (setR ρ rPPos (ρ rPPos)) rPRem (ρ rPRem)) rPPar 0) rDst
          (stateCode (stateOfArr anc flips A wi)) = ρ2 := by
        rw [hCode]
        funext x
        by_cases h1 : x = rDst; · subst h1; dsimp [ρ2]; simp [setR]
        by_cases h2 : x = rPPar; · subst h2; dsimp [ρ2, ρ1]; simp [setR, h1, hlt]
        by_cases h3 : x = rPRem; · subst h3; dsimp [ρ2, ρ1]; simp [setR, h1, h2]
        by_cases h4 : x = rPPos; · subst h4; dsimp [ρ2, ρ1]; simp [setR, h1, h2, h3]
        simp [ρ2, ρ1, setR, h1, h2, h3, h4]
      rw [hEq]
      refine rIf.mono ?_
      have h1 : cb B 200 1 ≤ cb B 200 4 := cb_d (by omega)
      unfold cb at h1 ⊢
      have hp1 : B + 1 ≤ (B + 1) ^ 4 := by
        have := Nat.pow_le_pow_right (by omega : 1 ≤ B + 1) (by omega : 1 ≤ 4); simpa using this
      have := one_le_pw B 4
      omega

/-- Flip wire `rCWT` in bit-array 1: scans `rCWT`'s unary block to find the first unset slot,
    then sets bit 1 at `rPPos`. -/
def flipTargetStmt : ArrStmt NR :=
  .seq (scanFlipsStmt rCWT rPPar) (.setBit 1 rPPos)

/-- Compute rewrite action `(rPFlip, rPDirty, rCKnd, rCW1)` from `(rCKnd, rCW1, rCW2, rPS1, rPS2)`.
    - Drop: `rPFlip = 0, rPDirty = 0`.
    - Emit `X rCWT` + flip: `rPFlip = 1, rPDirty = 0`.
    - Emit rewritten gate + dirty: `rPFlip = 0, rPDirty = 1` with `rCKnd ∈ {1, 2, 3}` and
      `rCW1` updated to `rCW2` when `Toffoli` has `rPS1 = 1, rPS2 = 2`. -/
def computeRewriteStmt : Stmt NR :=
  .seq (clear rPFlip)
    (.seq (clear rPDirty)
      (.ifZ rCKnd
        -- X: emit X + flip
        (.inc rPFlip)
        (.seq (.dec rCKnd)
          (.ifZ rCKnd
            -- CNOT: restore rCKnd := 1, dispatch on rPS1 ∈ {0,1,2}
            (.seq (.inc rCKnd)
              (.ifZ rPS1 .skip
                (.seq (.dec rPS1)
                  (.ifZ rPS1 (.seq (.inc rPS1) (.inc rPFlip))
                    (.seq (.inc rPS1) (.inc rPDirty))))))
            (.seq (.dec rCKnd)
              (.ifZ rCKnd
                -- Toffoli: restore rCKnd := 2, dispatch on rPS1, rPS2 ∈ {0,1,2}
                (.seq (.inc rCKnd) (.seq (.inc rCKnd)
                  (.ifZ rPS1 .skip
                    (.ifZ rPS2 .skip
                      (.seq (.dec rPS1)
                        (.ifZ rPS1
                          -- rPS1 = 1
                          (.seq (.inc rPS1)
                            (.seq (.dec rPS2)
                              (.ifZ rPS2
                                -- rPS1 = 1, rPS2 = 1 → X + flip
                                (.seq (.inc rPS2) (.inc rPFlip))
                                -- rPS1 = 1, rPS2 = 2 → CNOT rCW2 rCWT + dirty
                                (.seq (.inc rPS2)
                                  (.seq (.dec rCKnd)
                                    (.seq (setE rCW1 (.reg rCW2)) (.inc rPDirty)))))))
                          -- rPS1 = 2
                          (.seq (.inc rPS1)
                            (.seq (.dec rPS2)
                              (.ifZ rPS2
                                -- rPS1 = 2, rPS2 = 1 → CNOT rCW1 rCWT + dirty
                                (.seq (.inc rPS2) (.seq (.dec rCKnd) (.inc rPDirty)))
                                -- rPS1 = 2, rPS2 = 2 → Toffoli + dirty
                                (.seq (.inc rPS2) (.inc rPDirty)))))))))))
                -- H: restore rCKnd := 3, emit H + dirty
                (.seq (.inc rCKnd) (.seq (.inc rCKnd) (.inc rPDirty)))))))))

/-- Pure spec of what `propBasisGates` emits for a single gate `g` under state `s`. -/
def stepOut {m : Nat} (s : Fin m → WireState) : QGate m → List (QGate m)
  | .x t => [.x t]
  | .h t => [.h t]
  | .cnot c t h =>
    match s c with
    | .zero => []
    | .one => [.x t]
    | .unknown => [.cnot c t h]
  | .toffoli a b t ha hb =>
    match s a, s b with
    | .zero, _ => []
    | _, .zero => []
    | .one, .one => [.x t]
    | .one, .unknown => [.cnot b t hb]
    | .unknown, .one => [.cnot a t ha]
    | .unknown, .unknown => [.toffoli a b t ha hb]

def stepFlip {m : Nat} (s : Fin m → WireState) : QGate m → Bool
  | .x _ => true
  | .h _ => false
  | .cnot c _ _ => s c == .one
  | .toffoli a b _ _ _ => (s a == .one) && (s b == .one)

def stepDirty {m : Nat} (s : Fin m → WireState) : QGate m → Bool
  | .x _ => false
  | .h _ => true
  | .cnot c _ _ => s c == .unknown
  | .toffoli a b _ _ _ =>
    match s a, s b with
    | .one, .unknown => true
    | .unknown, .one => true
    | .unknown, .unknown => true
    | _, _ => false

def stepNewKnd {m : Nat} (s : Fin m → WireState) : QGate m → Nat
  | .toffoli a b _ _ _ =>
    match s a, s b with
    | .one, .unknown => 1
    | .unknown, .one => 1
    | _, _ => 2
  | g => gateKind g

def stepNewW1 {m : Nat} (s : Fin m → WireState) : QGate m → Nat
  | .toffoli a b _ _ _ =>
    match s a, s b with
    | .one, .unknown => b.val
    | _, _ => a.val
  | g => gateW1 g

theorem propBasisGates_step {m : Nat} (s : Fin m → WireState) (g : QGate m) (rest : List (QGate m)) :
    propBasisGates s (g :: rest) =
      stepOut s g ++
      propBasisGates
        (if stepFlip s g then flipState s ⟨gateWT g, gateWT_lt g⟩
         else if stepDirty s g then dirtyState s ⟨gateWT g, gateWT_lt g⟩
         else s)
        rest := by
  cases g with
  | x t => simp [propBasisGates, stepOut, stepFlip, gateWT]
  | h t => simp [propBasisGates, stepOut, stepFlip, stepDirty, gateWT]
  | cnot c t h =>
    cases hsc : s c <;> simp [propBasisGates, stepOut, stepFlip, stepDirty, gateWT, hsc]
  | toffoli a b t ha hb =>
    cases hsa : s a <;> cases hsb : s b <;>
      simp [propBasisGates, stepOut, stepFlip, stepDirty, gateWT, hsa, hsb]

private theorem step_disj {m : Nat} (s : Fin m → WireState) (g : QGate m) :
    ¬ (stepFlip s g = true ∧ stepDirty s g = true) := by
  cases g with
  | x _ => simp [stepFlip, stepDirty]
  | h _ => simp [stepFlip, stepDirty]
  | cnot c _ _ => cases hsc : s c <;> simp [stepFlip, stepDirty, hsc]
  | toffoli a b _ _ _ => cases hsa : s a <;> cases hsb : s b <;> simp [stepFlip, stepDirty, hsa, hsb]

private theorem stepNewKnd_le {m : Nat} (s : Fin m → WireState) (g : QGate m) :
    stepNewKnd s g ≤ 3 := by
  cases g with
  | x _ => simp [stepNewKnd, gateKind]
  | h _ => simp [stepNewKnd, gateKind]
  | cnot _ _ _ => simp [stepNewKnd, gateKind]
  | toffoli a b _ _ _ => cases hsa : s a <;> cases hsb : s b <;> simp [stepNewKnd, hsa, hsb]

private theorem stepNewW1_lt {m : Nat} (s : Fin m → WireState) (g : QGate m) :
    stepNewW1 s g < m := by
  cases g with
  | x t => exact gateW1_lt (.x t)
  | h t => exact gateW1_lt (.h t)
  | cnot c _ _ => exact c.isLt
  | toffoli a b _ _ _ =>
    cases hsa : s a <;> cases hsb : s b <;> simp only [stepNewW1, hsa, hsb]
    all_goals first | exact a.isLt | exact b.isLt

private theorem stepOut_of_flip {m : Nat} (s : Fin m → WireState) (g : QGate m)
    (hFl : stepFlip s g = true) :
    stepOut s g = [.x ⟨gateWT g, gateWT_lt g⟩] := by
  cases g with
  | x t => simp [stepOut, gateWT]
  | h _ => simp [stepFlip] at hFl
  | cnot c t h =>
    cases hsc : s c
    · simp [stepFlip, hsc] at hFl
    · simp [stepOut, hsc, gateWT]
    · simp [stepFlip, hsc] at hFl
  | toffoli a b t ha hb =>
    cases hsa : s a <;> cases hsb : s b
    all_goals try (simp [stepFlip, hsa, hsb] at hFl)
    simp [stepOut, hsa, hsb, gateWT]

private theorem stepOut_of_drop {m : Nat} (s : Fin m → WireState) (g : QGate m)
    (hFl : stepFlip s g = false) (hDr : stepDirty s g = false) :
    stepOut s g = [] := by
  cases g with
  | x _ => simp [stepFlip] at hFl
  | h _ => simp [stepDirty] at hDr
  | cnot c _ _ =>
    cases hsc : s c
    · simp [stepOut, hsc]
    · simp [stepFlip, hsc] at hFl
    · simp [stepDirty, hsc] at hDr
  | toffoli a b _ _ _ =>
    cases hsa : s a <;> cases hsb : s b
    all_goals try (simp [stepFlip, hsa, hsb] at hFl)
    all_goals try (simp [stepDirty, hsa, hsb] at hDr)
    all_goals simp [stepOut, hsa, hsb]


/-- Variant of `emitFetchedGateClean_spec` that emits `stepOut s g` when `stepDirty s g = true`,
    without requiring unused `rCW2` to be `0`. -/
theorem emitDirtyGate_spec {w : List OutSym} {m : Nat} (B : Nat) (s : Fin m → WireState) (g : QGate m)
    (hd : stepDirty s g = true) (ρ : Regs NR) (p : Nat) (hc : Clean ρ)
    (hK : ρ rCKnd = stepNewKnd s g) (h1 : ρ rCW1 = stepNewW1 s g)
    (h2 : ρ rCW2 = gateW2 g) (hT : ρ rCWT = gateWT g) (hmB : m ≤ B) :
    Runs w emitFetchedGateClean ρ p ρ p (cb B 500 1) (encodeQuantumGates (stepOut s g)) := by
  cases g with
  | x t => simp [stepDirty] at hd
  | h t =>
    simp only [stepOut, encodeQuantumGates, List.append_nil]
    have hK' : ρ rCKnd = gateKind (.h t) := hK
    have h1' : ρ rCW1 = gateW1 (.h t) := h1
    exact emitFetchedGateClean_spec B (.h t) ρ p hc hK' h1' h2 hT hmB
  | cnot c t h =>
    cases hsc : s c with
    | zero => simp [stepDirty, hsc] at hd
    | one => simp [stepDirty, hsc] at hd
    | unknown =>
      simp only [stepOut, hsc, encodeQuantumGates, List.append_nil]
      exact emitFetchedGateClean_spec B (.cnot c t h) ρ p hc hK h1 h2 hT hmB
  | toffoli a b t ha hb =>
    cases hsa : s a <;> cases hsb : s b <;> simp [stepDirty, hsa, hsb] at hd
    · -- one, unknown → emit CNOT b t
      simp only [stepOut, hsa, hsb, encodeQuantumGates, List.append_nil]
      simp only [stepNewKnd, stepNewW1, hsa, hsb, gateWT] at hK h1 hT
      have rD1 := Runs.dec (w := w) rCKnd ρ p
      have hD1 : setR ρ rCKnd (ρ rCKnd - 1) = setR ρ rCKnd 0 := by rw [hK]
      rw [hD1] at rD1
      have rI1 := Runs.inc (w := w) rCKnd (setR ρ rCKnd 0) p
      have hI1 : setR (setR ρ rCKnd 0) rCKnd ((setR ρ rCKnd 0) rCKnd + 1) = ρ := by
        funext x; by_cases hx : x = rCKnd
        · subst hx; simp [setR, hK]
        · simp [setR, hx]
      rw [hI1] at rI1
      have rC := emitQCNOT_spec (w := w) B rCW1 rCWT (by decide) (by decide) ρ p hc
        (by rw [h1]; have := b.isLt; omega) (by rw [hT]; have := t.isLt; omega)
      rw [h1, hT] at rC
      have rIn := rI1.seq rC
      have rIf2 : Runs w (.ifZ rCKnd (.seq (.inc rCKnd) (emitQCNOT rCW1 rCWT))
          (.seq (.dec rCKnd) (.ifZ rCKnd (.seq (.inc rCKnd) (.seq (.inc rCKnd) (emitQToffoli rCW1 rCW2 rCWT)))
            (.seq (.inc rCKnd) (.seq (.inc rCKnd) (emitQH rCWT)))))) (setR ρ rCKnd 0) p ρ p
          (1 + cb B 220 1 + 2) ([] ++ encodeQuantumGate (.cnot b t hb)) :=
        let ⟨cx, hcx, hex⟩ := rIn; ⟨cx + 2, by omega, .ifZT (by simp [setR]) hex⟩
      have rElse := rD1.seq rIf2
      have rAll : Runs w emitFetchedGateClean ρ p ρ p (2 + (1 + cb B 220 1 + 2) + 4)
          ([] ++ ([] ++ encodeQuantumGate (.cnot b t hb))) :=
        let ⟨cx, hcx, hex⟩ := rElse; ⟨cx + 4, by omega, .ifZF (by omega) hex⟩
      exact (rAll.mono (by unfold cb; have := one_le_pw B 1; omega)).out (by simp)
    · -- unknown, one → emit CNOT a t
      simp only [stepOut, hsa, hsb, encodeQuantumGates, List.append_nil]
      simp only [stepNewKnd, stepNewW1, hsa, hsb, gateWT] at hK h1 hT
      have rD1 := Runs.dec (w := w) rCKnd ρ p
      have hD1 : setR ρ rCKnd (ρ rCKnd - 1) = setR ρ rCKnd 0 := by rw [hK]
      rw [hD1] at rD1
      have rI1 := Runs.inc (w := w) rCKnd (setR ρ rCKnd 0) p
      have hI1 : setR (setR ρ rCKnd 0) rCKnd ((setR ρ rCKnd 0) rCKnd + 1) = ρ := by
        funext x; by_cases hx : x = rCKnd
        · subst hx; simp [setR, hK]
        · simp [setR, hx]
      rw [hI1] at rI1
      have rC := emitQCNOT_spec (w := w) B rCW1 rCWT (by decide) (by decide) ρ p hc
        (by rw [h1]; have := a.isLt; omega) (by rw [hT]; have := t.isLt; omega)
      rw [h1, hT] at rC
      have rIn := rI1.seq rC
      have rIf2 : Runs w (.ifZ rCKnd (.seq (.inc rCKnd) (emitQCNOT rCW1 rCWT))
          (.seq (.dec rCKnd) (.ifZ rCKnd (.seq (.inc rCKnd) (.seq (.inc rCKnd) (emitQToffoli rCW1 rCW2 rCWT)))
            (.seq (.inc rCKnd) (.seq (.inc rCKnd) (emitQH rCWT)))))) (setR ρ rCKnd 0) p ρ p
          (1 + cb B 220 1 + 2) ([] ++ encodeQuantumGate (.cnot a t ha)) :=
        let ⟨cx, hcx, hex⟩ := rIn; ⟨cx + 2, by omega, .ifZT (by simp [setR]) hex⟩
      have rElse := rD1.seq rIf2
      have rAll : Runs w emitFetchedGateClean ρ p ρ p (2 + (1 + cb B 220 1 + 2) + 4)
          ([] ++ ([] ++ encodeQuantumGate (.cnot a t ha))) :=
        let ⟨cx, hcx, hex⟩ := rElse; ⟨cx + 4, by omega, .ifZF (by omega) hex⟩
      exact (rAll.mono (by unfold cb; have := one_le_pw B 1; omega)).out (by simp)
    · -- unknown, unknown → emit Toffoli a b t
      simp only [stepOut, hsa, hsb, encodeQuantumGates, List.append_nil]
      simp only [stepNewKnd, stepNewW1, hsa, hsb] at hK h1
      exact emitFetchedGateClean_spec B (.toffoli a b t ha hb) ρ p hc hK h1 h2 hT hmB

private theorem setR4_eq (ρ f : Regs NR) (a b c d : Nat)
    (h1 : f rCW1 = d) (h2 : f rCKnd = c) (h3 : f rPDirty = b) (h4 : f rPFlip = a)
    (hrest : ∀ x, x ≠ rCW1 → x ≠ rCKnd → x ≠ rPDirty → x ≠ rPFlip → f x = ρ x) :
    f = setR (setR (setR (setR ρ rPFlip a) rPDirty b) rCKnd c) rCW1 d := by
  funext x
  by_cases hx1 : x = rCW1; · subst hx1; rw [h1, setR_same]
  by_cases hx2 : x = rCKnd; · subst hx2; rw [h2, setR_other _ _ hx1, setR_same]
  by_cases hx3 : x = rPDirty; · subst hx3; rw [h3, setR_other _ _ hx1, setR_other _ _ hx2, setR_same]
  by_cases hx4 : x = rPFlip; · subst hx4; rw [h4, setR_other _ _ hx1, setR_other _ _ hx2, setR_other _ _ hx3, setR_same]
  rw [hrest x hx1 hx2 hx3 hx4, setR_other _ _ hx1, setR_other _ _ hx2, setR_other _ _ hx3, setR_other _ _ hx4]

private theorem setR_dec_inc (ρ : Regs NR) (r : Rg) (v : Nat) (hv : ρ r = v + 1) :
    setR (setR ρ r v) r ((setR ρ r v) r + 1) = ρ := by
  funext x; by_cases hx : x = r
  · subst hx; simp [setR, hv]
  · simp [setR, hx]

private theorem runs_ifZT {w : List OutSym} {r : Rg} {sT sE : Stmt NR} {ρ ρ' : Regs NR}
    {p p' b : Nat} {o : List OutSym} (hz : ρ r = 0) (h : Runs w sT ρ p ρ' p' b o) :
    Runs w (.ifZ r sT sE) ρ p ρ' p' (b + 2) o :=
  let ⟨c, hc, he⟩ := h; ⟨c + 2, by omega, .ifZT hz he⟩

private theorem runs_ifZF {w : List OutSym} {r : Rg} {sT sE : Stmt NR} {ρ ρ' : Regs NR}
    {p p' b : Nat} {o : List OutSym} (hnz : ρ r ≠ 0) (h : Runs w sE ρ p ρ' p' b o) :
    Runs w (.ifZ r sT sE) ρ p ρ' p' (b + 4) o :=
  let ⟨c, hc, he⟩ := h; ⟨c + 4, by omega, .ifZF hnz he⟩

theorem computeRewriteStmt_spec {w : List OutSym} {m : Nat} (B : Nat)
    (s : Fin m → WireState) (g : QGate m) (ρ : Regs NR) (p : Nat) (hc : Clean ρ)
    (hK : ρ rCKnd = gateKind g) (h1 : ρ rCW1 = gateW1 g) (h2 : ρ rCW2 = gateW2 g)
    (hS1 : ρ rPS1 = stateCode (s ⟨gateW1 g, gateW1_lt g⟩))
    (hS2 : ρ rPS2 = stateCode (s ⟨gateW2 g, gateW2_lt g⟩))
    (hFlB : ρ rPFlip ≤ B) (hDrB : ρ rPDirty ≤ B) (hmB : m ≤ B) (hB2 : 2 ≤ B) :
    Runs w computeRewriteStmt ρ p
      (setR (setR (setR (setR ρ rPFlip (if stepFlip s g then 1 else 0))
        rPDirty (if stepDirty s g then 1 else 0))
        rCKnd (stepNewKnd s g)) rCW1 (stepNewW1 s g))
      p (cb B 120 1) [] := by
  have rClrF := clear_spec (w := w) rPFlip ρ p
  let ρ1 := setR ρ rPFlip 0
  have rClrD := clear_spec (w := w) rPDirty ρ1 p
  have hDr1 : ρ1 rPDirty = ρ rPDirty := setR_other _ _ (by decide)
  rw [hDr1] at rClrD
  let ρ2 := setR ρ1 rPDirty 0
  have hc2 : Clean ρ2 := (hc.setR rPFlip (by decide) 0).setR rPDirty (by decide) 0
  have hK2 : ρ2 rCKnd = gateKind g := by dsimp [ρ2, ρ1]; simp [setR_eq_ite, hK]
  have h12 : ρ2 rCW1 = gateW1 g := by dsimp [ρ2, ρ1]; simp [setR_eq_ite, h1]
  have h22 : ρ2 rCW2 = gateW2 g := by dsimp [ρ2, ρ1]; simp [setR_eq_ite, h2]
  have hS12 : ρ2 rPS1 = stateCode (s ⟨gateW1 g, gateW1_lt g⟩) := by dsimp [ρ2, ρ1]; simp [setR_eq_ite, hS1]
  have hS22 : ρ2 rPS2 = stateCode (s ⟨gateW2 g, gateW2_lt g⟩) := by dsimp [ρ2, ρ1]; simp [setR_eq_ite, hS2]
  have hρ2Rest : ∀ x, x ≠ rCW1 → x ≠ rCKnd → x ≠ rPDirty → x ≠ rPFlip → ρ2 x = ρ x := by
    intro x _ _ h3 h4; dsimp [ρ2, ρ1]; rw [setR_other _ _ h3, setR_other _ _ h4]
  suffices hInner : Runs w
      (.ifZ rCKnd (.inc rPFlip)
        (.seq (.dec rCKnd)
          (.ifZ rCKnd
            (.seq (.inc rCKnd)
              (.ifZ rPS1 .skip
                (.seq (.dec rPS1)
                  (.ifZ rPS1 (.seq (.inc rPS1) (.inc rPFlip))
                    (.seq (.inc rPS1) (.inc rPDirty))))))
            (.seq (.dec rCKnd)
              (.ifZ rCKnd
                (.seq (.inc rCKnd) (.seq (.inc rCKnd)
                  (.ifZ rPS1 .skip
                    (.ifZ rPS2 .skip
                      (.seq (.dec rPS1)
                        (.ifZ rPS1
                          (.seq (.inc rPS1)
                            (.seq (.dec rPS2)
                              (.ifZ rPS2
                                (.seq (.inc rPS2) (.inc rPFlip))
                                (.seq (.inc rPS2)
                                  (.seq (.dec rCKnd)
                                    (.seq (setE rCW1 (.reg rCW2)) (.inc rPDirty)))))))
                          (.seq (.inc rPS1)
                            (.seq (.dec rPS2)
                              (.ifZ rPS2
                                (.seq (.inc rPS2) (.seq (.dec rCKnd) (.inc rPDirty)))
                                (.seq (.inc rPS2) (.inc rPDirty)))))))))))
                (.seq (.inc rCKnd) (.seq (.inc rCKnd) (.inc rPDirty))))))))
      ρ2 p
      (setR (setR (setR (setR ρ rPFlip (if stepFlip s g then 1 else 0))
        rPDirty (if stepDirty s g then 1 else 0))
        rCKnd (stepNewKnd s g)) rCW1 (stepNewW1 s g))
      p (cb B 90 1) [] by
    have hAll := rClrF.seq (rClrD.seq hInner)
    refine (hAll.mono ?_).out (by simp)
    unfold cb; rw [Nat.pow_one]; omega
  cases g with
  | x t =>
    simp only [gateKind, stepFlip, stepDirty, stepNewKnd, stepNewW1, ↓reduceIte, Bool.false_eq_true] at hK2 ⊢
    have rI := Runs.inc (w := w) rPFlip ρ2 p
    have hEq : setR ρ2 rPFlip (ρ2 rPFlip + 1) =
        setR (setR (setR (setR ρ rPFlip 1) rPDirty 0) rCKnd 0) rCW1 (gateW1 (.x t)) :=
      setR4_eq ρ _ 1 0 0 (gateW1 (.x t))
        (by rw [setR_other _ _ (by decide), h12])
        (by rw [setR_other _ _ (by decide), hK2])
        (by rw [setR_other _ _ (by decide)]; simp [ρ2])
        (by dsimp [ρ2, ρ1]; simp [setR_eq_ite])
        (fun x hx1 hx2 hx3 hx4 => by rw [setR_other _ _ hx4]; exact hρ2Rest x hx1 hx2 hx3 hx4)
    rw [hEq] at rI
    exact let ⟨c, hc', he⟩ := rI; ⟨c + 2, by unfold cb; have := one_le_pw B 1; omega, .ifZT hK2 he⟩
  | h t =>
    simp only [gateKind, stepFlip, stepDirty, stepNewKnd, stepNewW1, ↓reduceIte, Bool.false_eq_true] at hK2 ⊢
    have rD1 := Runs.dec (w := w) rCKnd ρ2 p
    rw [show setR ρ2 rCKnd (ρ2 rCKnd - 1) = setR ρ2 rCKnd 2 from by rw [hK2]] at rD1
    have rD2 := Runs.dec (w := w) rCKnd (setR ρ2 rCKnd 2) p
    rw [show setR (setR ρ2 rCKnd 2) rCKnd ((setR ρ2 rCKnd 2) rCKnd - 1) = setR ρ2 rCKnd 1 from by simp] at rD2
    have rI1 := Runs.inc (w := w) rCKnd (setR ρ2 rCKnd 1) p
    rw [show setR (setR ρ2 rCKnd 1) rCKnd ((setR ρ2 rCKnd 1) rCKnd + 1) = setR ρ2 rCKnd 2 from by simp] at rI1
    have rI2 := Runs.inc (w := w) rCKnd (setR ρ2 rCKnd 2) p
    rw [setR_dec_inc ρ2 rCKnd 2 hK2] at rI2
    have rDr := Runs.inc (w := w) rPDirty ρ2 p
    have hEq : setR ρ2 rPDirty (ρ2 rPDirty + 1) =
        setR (setR (setR (setR ρ rPFlip 0) rPDirty 1) rCKnd 3) rCW1 (gateW1 (.h t)) :=
      setR4_eq ρ _ 0 1 3 (gateW1 (.h t))
        (by rw [setR_other _ _ (by decide), h12])
        (by rw [setR_other _ _ (by decide), hK2])
        (by simp [ρ2])
        (by rw [setR_other _ _ (by decide)]; dsimp [ρ2, ρ1]; simp [setR_eq_ite])
        (fun x hx1 hx2 hx3 hx4 => by rw [setR_other _ _ hx3]; exact hρ2Rest x hx1 hx2 hx3 hx4)
    rw [hEq] at rDr
    exact ((runs_ifZF (by omega : ρ2 rCKnd ≠ 0) (rD1.seq
      (runs_ifZF (by rw [setR_same]; omega) (rD2.seq
        (runs_ifZF (by rw [setR_same]; omega) (rI1.seq (rI2.seq rDr))))))).mono (by unfold cb; have := one_le_pw B 1; omega)).out (by simp)
  | cnot c t h =>
    simp only [gateKind, gateW1] at hK2 h12 hS12
    have rD1 := Runs.dec (w := w) rCKnd ρ2 p
    rw [show setR ρ2 rCKnd (ρ2 rCKnd - 1) = setR ρ2 rCKnd 0 from by rw [hK2]] at rD1
    have rI1 := Runs.inc (w := w) rCKnd (setR ρ2 rCKnd 0) p
    rw [setR_dec_inc ρ2 rCKnd 0 hK2] at rI1
    have hBranch : Runs w
        (.ifZ rPS1 .skip
          (.seq (.dec rPS1)
            (.ifZ rPS1 (.seq (.inc rPS1) (.inc rPFlip))
              (.seq (.inc rPS1) (.inc rPDirty)))))
        ρ2 p
        (setR (setR (setR (setR ρ rPFlip (if stepFlip s (.cnot c t h) then 1 else 0))
          rPDirty (if stepDirty s (.cnot c t h) then 1 else 0))
          rCKnd (stepNewKnd s (.cnot c t h))) rCW1 (stepNewW1 s (.cnot c t h)))
        p 20 [] := by
      cases hsc : s c with
      | zero =>
        simp only [hsc, stateCode] at hS12
        simp only [stepFlip, stepDirty, stepNewKnd, stepNewW1, gateKind, gateW1, hsc]
        have hEq : ρ2 = setR (setR (setR (setR ρ rPFlip 0) rPDirty 0) rCKnd 1) rCW1 c.val :=
          setR4_eq ρ ρ2 0 0 1 c.val h12 hK2 (by simp [ρ2]) (by dsimp [ρ2, ρ1]; simp [setR_eq_ite]) hρ2Rest
        rw [show (if (WireState.zero == WireState.one) = true then 1 else 0) = 0 from rfl,
            show (if (WireState.zero == WireState.unknown) = true then 1 else 0) = 0 from rfl, ← hEq]
        exact ⟨2, by omega, .ifZT hS12 (.skip ρ2 p)⟩
      | one =>
        simp only [hsc, stateCode] at hS12
        simp only [stepFlip, stepDirty, stepNewKnd, stepNewW1, gateKind, gateW1, hsc]
        have rDs := Runs.dec (w := w) rPS1 ρ2 p
        rw [show setR ρ2 rPS1 (ρ2 rPS1 - 1) = setR ρ2 rPS1 0 from by rw [hS12]] at rDs
        have rIs := Runs.inc (w := w) rPS1 (setR ρ2 rPS1 0) p
        rw [setR_dec_inc ρ2 rPS1 0 hS12] at rIs
        have rFl := Runs.inc (w := w) rPFlip ρ2 p
        have hEq : setR ρ2 rPFlip (ρ2 rPFlip + 1) =
            setR (setR (setR (setR ρ rPFlip 1) rPDirty 0) rCKnd 1) rCW1 c.val :=
          setR4_eq ρ _ 1 0 1 c.val
            (by rw [setR_other _ _ (by decide), h12])
            (by rw [setR_other _ _ (by decide), hK2])
            (by rw [setR_other _ _ (by decide)]; simp [ρ2])
            (by dsimp [ρ2, ρ1]; simp [setR_eq_ite])
            (fun x hx1 hx2 hx3 hx4 => by rw [setR_other _ _ hx4]; exact hρ2Rest x hx1 hx2 hx3 hx4)
        rw [show (if (WireState.one == WireState.one) = true then 1 else 0) = 1 from rfl,
            show (if (WireState.one == WireState.unknown) = true then 1 else 0) = 0 from rfl]
        rw [hEq] at rFl
        exact ((runs_ifZF (by omega : ρ2 rPS1 ≠ 0) (rDs.seq (runs_ifZT (setR_same ..) (rIs.seq rFl)))).mono (by omega)).out (by simp)
      | unknown =>
        simp only [hsc, stateCode] at hS12
        simp only [stepFlip, stepDirty, stepNewKnd, stepNewW1, gateKind, gateW1, hsc]
        have rDs := Runs.dec (w := w) rPS1 ρ2 p
        rw [show setR ρ2 rPS1 (ρ2 rPS1 - 1) = setR ρ2 rPS1 1 from by rw [hS12]] at rDs
        have rIs := Runs.inc (w := w) rPS1 (setR ρ2 rPS1 1) p
        rw [setR_dec_inc ρ2 rPS1 1 hS12] at rIs
        have rDr := Runs.inc (w := w) rPDirty ρ2 p
        have hEq : setR ρ2 rPDirty (ρ2 rPDirty + 1) =
            setR (setR (setR (setR ρ rPFlip 0) rPDirty 1) rCKnd 1) rCW1 c.val :=
          setR4_eq ρ _ 0 1 1 c.val
            (by rw [setR_other _ _ (by decide), h12])
            (by rw [setR_other _ _ (by decide), hK2])
            (by simp [ρ2])
            (by rw [setR_other _ _ (by decide)]; dsimp [ρ2, ρ1]; simp [setR_eq_ite])
            (fun x hx1 hx2 hx3 hx4 => by rw [setR_other _ _ hx3]; exact hρ2Rest x hx1 hx2 hx3 hx4)
        rw [show (if (WireState.unknown == WireState.one) = true then 1 else 0) = 0 from rfl,
            show (if (WireState.unknown == WireState.unknown) = true then 1 else 0) = 1 from rfl]
        rw [hEq] at rDr
        exact ((runs_ifZF (by omega : ρ2 rPS1 ≠ 0) (rDs.seq (runs_ifZF (by rw [setR_same]; omega) (rIs.seq rDr)))).mono (by omega)).out (by simp)
    exact ((runs_ifZF (by omega : ρ2 rCKnd ≠ 0) (rD1.seq (runs_ifZT (setR_same ..) (rI1.seq hBranch)))).mono (by unfold cb; have := one_le_pw B 1; omega)).out (by simp)
  | toffoli a b t ha hb =>
    simp only [gateKind, gateW1, gateW2] at hK2 h12 h22 hS12 hS22
    have rD1 := Runs.dec (w := w) rCKnd ρ2 p
    rw [show setR ρ2 rCKnd (ρ2 rCKnd - 1) = setR ρ2 rCKnd 1 from by rw [hK2]] at rD1
    have rD2 := Runs.dec (w := w) rCKnd (setR ρ2 rCKnd 1) p
    rw [show setR (setR ρ2 rCKnd 1) rCKnd ((setR ρ2 rCKnd 1) rCKnd - 1) = setR ρ2 rCKnd 0 from by simp] at rD2
    have rI1 := Runs.inc (w := w) rCKnd (setR ρ2 rCKnd 0) p
    rw [show setR (setR ρ2 rCKnd 0) rCKnd ((setR ρ2 rCKnd 0) rCKnd + 1) = setR ρ2 rCKnd 1 from by simp] at rI1
    have rI2 := Runs.inc (w := w) rCKnd (setR ρ2 rCKnd 1) p
    rw [setR_dec_inc ρ2 rCKnd 1 hK2] at rI2
    have hBranch : Runs w
        (.ifZ rPS1 .skip
          (.ifZ rPS2 .skip
            (.seq (.dec rPS1)
              (.ifZ rPS1
                (.seq (.inc rPS1)
                  (.seq (.dec rPS2)
                    (.ifZ rPS2
                      (.seq (.inc rPS2) (.inc rPFlip))
                      (.seq (.inc rPS2)
                        (.seq (.dec rCKnd)
                          (.seq (setE rCW1 (.reg rCW2)) (.inc rPDirty)))))))
                (.seq (.inc rPS1)
                  (.seq (.dec rPS2)
                    (.ifZ rPS2
                      (.seq (.inc rPS2) (.seq (.dec rCKnd) (.inc rPDirty)))
                      (.seq (.inc rPS2) (.inc rPDirty)))))))))
        ρ2 p
        (setR (setR (setR (setR ρ rPFlip (if stepFlip s (.toffoli a b t ha hb) then 1 else 0))
          rPDirty (if stepDirty s (.toffoli a b t ha hb) then 1 else 0))
          rCKnd (stepNewKnd s (.toffoli a b t ha hb))) rCW1 (stepNewW1 s (.toffoli a b t ha hb)))
        p (cb B 65 1) [] := by
      have hDropEq : ρ2 = setR (setR (setR (setR ρ rPFlip 0) rPDirty 0) rCKnd 2) rCW1 a.val :=
        setR4_eq ρ ρ2 0 0 2 a.val h12 hK2 (by simp [ρ2]) (by dsimp [ρ2, ρ1]; simp [setR_eq_ite]) hρ2Rest
      cases hsa : s a with
      | zero =>
        simp only [hsa, stateCode] at hS12
        cases hsb : s b <;>
          (simp only [stepFlip, stepDirty, stepNewKnd, stepNewW1, hsa, hsb];
           rw [show (if ((WireState.zero == WireState.one) && _) = true then 1 else 0) = 0 from rfl];
           simp only [Bool.false_eq_true, ↓reduceIte]; rw [← hDropEq];
           exact ⟨2, by unfold cb; have := one_le_pw B 1; omega, .ifZT hS12 (.skip ρ2 p)⟩)
      | one =>
        simp only [hsa, stateCode] at hS12
        cases hsb : s b with
        | zero =>
          simp only [hsb, stateCode] at hS22
          simp only [stepFlip, stepDirty, stepNewKnd, stepNewW1, hsa, hsb]
          rw [show (if ((WireState.one == WireState.one) && (WireState.zero == WireState.one)) = true then 1 else 0) = 0 from rfl]
          simp only [Bool.false_eq_true, ↓reduceIte]; rw [← hDropEq]
          exact ⟨6, by unfold cb; have := one_le_pw B 1; omega, .ifZF (by omega) (.ifZT hS22 (.skip ρ2 p))⟩
        | one =>
          simp only [hsb, stateCode] at hS22
          simp only [stepFlip, stepDirty, stepNewKnd, stepNewW1, hsa, hsb]
          rw [show (if ((WireState.one == WireState.one) && (WireState.one == WireState.one)) = true then 1 else 0) = 1 from rfl]
          simp only [Bool.false_eq_true, ↓reduceIte]
          have rDs1 := Runs.dec (w := w) rPS1 ρ2 p
          rw [show setR ρ2 rPS1 (ρ2 rPS1 - 1) = setR ρ2 rPS1 0 from by rw [hS12]] at rDs1
          have rIs1 := Runs.inc (w := w) rPS1 (setR ρ2 rPS1 0) p
          rw [setR_dec_inc ρ2 rPS1 0 hS12] at rIs1
          have rDs2 := Runs.dec (w := w) rPS2 ρ2 p
          rw [show setR ρ2 rPS2 (ρ2 rPS2 - 1) = setR ρ2 rPS2 0 from by rw [hS22]] at rDs2
          have rIs2 := Runs.inc (w := w) rPS2 (setR ρ2 rPS2 0) p
          rw [setR_dec_inc ρ2 rPS2 0 hS22] at rIs2
          have rFl := Runs.inc (w := w) rPFlip ρ2 p
          have hEq : setR ρ2 rPFlip (ρ2 rPFlip + 1) =
              setR (setR (setR (setR ρ rPFlip 1) rPDirty 0) rCKnd 2) rCW1 a.val :=
            setR4_eq ρ _ 1 0 2 a.val
              (by rw [setR_other _ _ (by decide), h12])
              (by rw [setR_other _ _ (by decide), hK2])
              (by rw [setR_other _ _ (by decide)]; simp [ρ2])
              (by dsimp [ρ2, ρ1]; simp [setR_eq_ite])
              (fun x hx1 hx2 hx3 hx4 => by rw [setR_other _ _ hx4]; exact hρ2Rest x hx1 hx2 hx3 hx4)
          rw [hEq] at rFl
          exact ((runs_ifZF (by omega : ρ2 rPS1 ≠ 0) (runs_ifZF (by omega : ρ2 rPS2 ≠ 0)
            (rDs1.seq (runs_ifZT (setR_same ..) (rIs1.seq (rDs2.seq (runs_ifZT (setR_same ..) (rIs2.seq rFl)))))))).mono (by unfold cb; have := one_le_pw B 1; omega)).out (by simp)
        | unknown =>
          simp only [hsb, stateCode] at hS22
          simp only [stepFlip, stepDirty, stepNewKnd, stepNewW1, hsa, hsb]
          rw [show (if ((WireState.one == WireState.one) && (WireState.unknown == WireState.one)) = true then 1 else 0) = 0 from rfl]
          simp only [↓reduceIte]
          have rDs1 := Runs.dec (w := w) rPS1 ρ2 p
          rw [show setR ρ2 rPS1 (ρ2 rPS1 - 1) = setR ρ2 rPS1 0 from by rw [hS12]] at rDs1
          have rIs1 := Runs.inc (w := w) rPS1 (setR ρ2 rPS1 0) p
          rw [setR_dec_inc ρ2 rPS1 0 hS12] at rIs1
          have rDs2 := Runs.dec (w := w) rPS2 ρ2 p
          rw [show setR ρ2 rPS2 (ρ2 rPS2 - 1) = setR ρ2 rPS2 1 from by rw [hS22]] at rDs2
          have rIs2 := Runs.inc (w := w) rPS2 (setR ρ2 rPS2 1) p
          rw [setR_dec_inc ρ2 rPS2 1 hS22] at rIs2
          have rDk := Runs.dec (w := w) rCKnd ρ2 p
          let ρ3 := setR ρ2 rCKnd 1
          rw [show setR ρ2 rCKnd (ρ2 rCKnd - 1) = ρ3 from by rw [hK2]] at rDk
          have hc3 : Clean ρ3 := hc2.setR rCKnd (by decide) 1
          let eW2 : Ex NR := .reg rCW2
          have hgW2 : Good eW2 := ⟨fun x hx => by simp [eW2, Ex.regs] at hx; subst hx; decide, by simp [eW2, Ex.need]⟩
          have hW23 : ρ3 rCW2 = b.val := by dsimp [ρ3]; rw [setR_other _ _ (by decide)]; exact h22
          have hW13 : ρ3 rCW1 = a.val := by dsimp [ρ3]; rw [setR_other _ _ (by decide)]; exact h12
          have rSet := setE_spec (w := w) B rCW1 (by decide) eW2 hgW2 ρ3 p hc3
            (by simp [eW2, Ex.AllLe, hW23]; have := b.isLt; omega)
            (by rw [hW13]; have := a.isLt; omega)
          rw [show eW2.eval ρ3 = b.val from hW23] at rSet
          let ρ4 := setR ρ3 rCW1 b.val
          have rDr := Runs.inc (w := w) rPDirty ρ4 p
          have hEq : setR ρ4 rPDirty (ρ4 rPDirty + 1) =
              setR (setR (setR (setR ρ rPFlip 0) rPDirty 1) rCKnd 1) rCW1 b.val :=
            setR4_eq ρ _ 0 1 1 b.val
              (by rw [setR_other _ _ (by decide)]; simp [ρ4])
              (by rw [setR_other _ _ (by decide)]; dsimp [ρ4, ρ3]; simp [setR_eq_ite])
              (by dsimp [ρ4, ρ3, ρ2]; simp [setR_eq_ite])
              (by rw [setR_other _ _ (by decide)]; dsimp [ρ4, ρ3, ρ2, ρ1]; simp [setR_eq_ite])
              (fun x hx1 hx2 hx3 hx4 => by
                rw [setR_other _ _ hx3]; dsimp [ρ4, ρ3]
                rw [setR_other _ _ hx1, setR_other _ _ hx2]
                exact hρ2Rest x hx1 hx2 hx3 hx4)
          rw [hEq] at rDr
          exact ((runs_ifZF (by omega : ρ2 rPS1 ≠ 0) (runs_ifZF (by omega : ρ2 rPS2 ≠ 0)
            (rDs1.seq (runs_ifZT (setR_same ..) (rIs1.seq (rDs2.seq
              (runs_ifZF (by rw [setR_same]; omega) (rIs2.seq (rDk.seq (rSet.seq rDr)))))))))).mono (by simp [eW2, Ex.cc, Ex.dd, cb]; have := one_le_pw B 1; omega)).out (by simp)
      | unknown =>
        simp only [hsa, stateCode] at hS12
        cases hsb : s b with
        | zero =>
          simp only [hsb, stateCode] at hS22
          simp only [stepFlip, stepDirty, stepNewKnd, stepNewW1, hsa, hsb]
          rw [show (if ((WireState.unknown == WireState.one) && (WireState.zero == WireState.one)) = true then 1 else 0) = 0 from rfl]
          simp only [Bool.false_eq_true, ↓reduceIte]; rw [← hDropEq]
          exact ⟨6, by unfold cb; have := one_le_pw B 1; omega, .ifZF (by omega) (.ifZT hS22 (.skip ρ2 p))⟩
        | one =>
          simp only [hsb, stateCode] at hS22
          simp only [stepFlip, stepDirty, stepNewKnd, stepNewW1, hsa, hsb]
          rw [show (if ((WireState.unknown == WireState.one) && (WireState.one == WireState.one)) = true then 1 else 0) = 0 from rfl]
          simp only [↓reduceIte]
          have rDs1 := Runs.dec (w := w) rPS1 ρ2 p
          rw [show setR ρ2 rPS1 (ρ2 rPS1 - 1) = setR ρ2 rPS1 1 from by rw [hS12]] at rDs1
          have rIs1 := Runs.inc (w := w) rPS1 (setR ρ2 rPS1 1) p
          rw [setR_dec_inc ρ2 rPS1 1 hS12] at rIs1
          have rDs2 := Runs.dec (w := w) rPS2 ρ2 p
          rw [show setR ρ2 rPS2 (ρ2 rPS2 - 1) = setR ρ2 rPS2 0 from by rw [hS22]] at rDs2
          have rIs2 := Runs.inc (w := w) rPS2 (setR ρ2 rPS2 0) p
          rw [setR_dec_inc ρ2 rPS2 0 hS22] at rIs2
          have rDk := Runs.dec (w := w) rCKnd ρ2 p
          let ρ3 := setR ρ2 rCKnd 1
          rw [show setR ρ2 rCKnd (ρ2 rCKnd - 1) = ρ3 from by rw [hK2]] at rDk
          have rDr := Runs.inc (w := w) rPDirty ρ3 p
          have hEq : setR ρ3 rPDirty (ρ3 rPDirty + 1) =
              setR (setR (setR (setR ρ rPFlip 0) rPDirty 1) rCKnd 1) rCW1 a.val :=
            setR4_eq ρ _ 0 1 1 a.val
              (by rw [setR_other _ _ (by decide)]; dsimp [ρ3]; rw [setR_other _ _ (by decide)]; exact h12)
              (by rw [setR_other _ _ (by decide)]; simp [ρ3])
              (by dsimp [ρ3, ρ2]; simp [setR_eq_ite])
              (by rw [setR_other _ _ (by decide)]; dsimp [ρ3, ρ2, ρ1]; simp [setR_eq_ite])
              (fun x hx1 hx2 hx3 hx4 => by
                rw [setR_other _ _ hx3]; dsimp [ρ3]; rw [setR_other _ _ hx2]
                exact hρ2Rest x hx1 hx2 hx3 hx4)
          rw [hEq] at rDr
          exact ((runs_ifZF (by omega : ρ2 rPS1 ≠ 0) (runs_ifZF (by omega : ρ2 rPS2 ≠ 0)
            (rDs1.seq (runs_ifZF (by rw [setR_same]; omega) (rIs1.seq (rDs2.seq
              (runs_ifZT (setR_same ..) (rIs2.seq (rDk.seq rDr))))))))).mono (by unfold cb; have := one_le_pw B 1; omega)).out (by simp)
        | unknown =>
          simp only [hsb, stateCode] at hS22
          simp only [stepFlip, stepDirty, stepNewKnd, stepNewW1, hsa, hsb]
          rw [show (if ((WireState.unknown == WireState.one) && (WireState.unknown == WireState.one)) = true then 1 else 0) = 0 from rfl]
          simp only [↓reduceIte]
          have rDs1 := Runs.dec (w := w) rPS1 ρ2 p
          rw [show setR ρ2 rPS1 (ρ2 rPS1 - 1) = setR ρ2 rPS1 1 from by rw [hS12]] at rDs1
          have rIs1 := Runs.inc (w := w) rPS1 (setR ρ2 rPS1 1) p
          rw [setR_dec_inc ρ2 rPS1 1 hS12] at rIs1
          have rDs2 := Runs.dec (w := w) rPS2 ρ2 p
          rw [show setR ρ2 rPS2 (ρ2 rPS2 - 1) = setR ρ2 rPS2 1 from by rw [hS22]] at rDs2
          have rIs2 := Runs.inc (w := w) rPS2 (setR ρ2 rPS2 1) p
          rw [setR_dec_inc ρ2 rPS2 1 hS22] at rIs2
          have rDr := Runs.inc (w := w) rPDirty ρ2 p
          have hEq : setR ρ2 rPDirty (ρ2 rPDirty + 1) =
              setR (setR (setR (setR ρ rPFlip 0) rPDirty 1) rCKnd 2) rCW1 a.val :=
            setR4_eq ρ _ 0 1 2 a.val
              (by rw [setR_other _ _ (by decide), h12])
              (by rw [setR_other _ _ (by decide), hK2])
              (by simp [ρ2])
              (by rw [setR_other _ _ (by decide)]; dsimp [ρ2, ρ1]; simp [setR_eq_ite])
              (fun x hx1 hx2 hx3 hx4 => by rw [setR_other _ _ hx3]; exact hρ2Rest x hx1 hx2 hx3 hx4)
          rw [hEq] at rDr
          exact ((runs_ifZF (by omega : ρ2 rPS1 ≠ 0) (runs_ifZF (by omega : ρ2 rPS2 ≠ 0)
            (rDs1.seq (runs_ifZF (by rw [setR_same]; omega) (rIs1.seq (rDs2.seq
              (runs_ifZF (by rw [setR_same]; omega) (rIs2.seq rDr)))))))).mono (by unfold cb; have := one_le_pw B 1; omega)).out (by simp)
    exact ((runs_ifZF (by omega : ρ2 rCKnd ≠ 0) (rD1.seq
      (runs_ifZF (by rw [setR_same]; omega) (rD2.seq
        (runs_ifZT (setR_same ..) (rI1.seq (rI2.seq hBranch))))))).mono (by unfold cb; have := one_le_pw B 1; omega)).out (by simp)

/-! ## 3. Single-Pass `BitArrayRM` Emitter (`propBasisEmitter`) & `propBasis_pUniform` -/

def propBasisEmitter : ArrStmt NR :=
  let stepBody : ArrStmt NR :=
    .seq (.base fetchGateStmt)
      (.seq (readWireState rCW1 rPS1)
        (.seq (readWireState rCW2 rPS2)
          (.seq (.base computeRewriteStmt)
            (.seq (.seq (.whileDec rPFlip (.seq (.base (emitQX rCWT)) flipTargetStmt))
              (.whileDec rPDirty (.seq (.base emitFetchedGateClean) (.setBit 0 rCWT))))
                (.base (.inc rCIdx))))))
  .seq (.base (readHdr rCAnc rCOut))
    (.seq (.base (emitQHeader rCAnc rCOut))
      (.seq (.base countGatesStmt)
        (.seq (.base (setE rPMax (.reg rCL)))
          (.seq (.base (setE rPStride (.add (.reg rCL) (.const 1))))
            (.seq (.base (clear rCIdx))
              (.whileDec rCL stepBody))))))

theorem propBasisEmitter_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (hB : n + c.ancillas + c.gates.length + (encodeQuantumCircuit c).length + 10 ≤ B) :
    ∃ ρ p A', ArrRuns (encodeQuantumCircuit c) propBasisEmitter
      (regs0 NR n) (encodeQuantumCircuit c).length arrs0 ρ p A' (cb B 16000 5)
      (encodeQuantumCircuit (propBasis c)) := by
  let G := c.gates.length
  let m := n + c.ancillas
  have hmB : m ≤ B := by omega
  have hAncB : c.ancillas ≤ B := by omega
  have hOutB : c.output.val ≤ B := by have := c.output.isLt; omega
  have hLenB : (encodeQuantumCircuit c).length ≤ B := by omega
  have hGB : G + 1 ≤ B := by omega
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
  -- 3. Count gates into rCL
  have rCnt := countGatesStmt_spec c B ρ1 hc1
    (by dsimp [ρ1]; simp [setR_eq_ite]; exact regs0_ne_zero n rFL (by decide))
    (by dsimp [ρ1]; simp [setR_eq_ite]; exact regs0_ne_zero n rG1 (by decide))
    (by dsimp [ρ1]; simp [setR_eq_ite]; exact regs0_ne_zero n rG2 (by decide))
    (by dsimp [ρ1]; simp [setR_eq_ite]; exact regs0_ne_zero n rG3 (by decide))
    (by dsimp [ρ1]; simp [setR_eq_ite]; exact regs0_ne_zero n rCL (by decide))
    (by dsimp [ρ1]; simp [setR_eq_ite]; exact regs0_ne_zero n rCL2 (by decide)) hB
  let ρ2 := setR (setR ρ1 rCL G) rCL2 G
  have hc2 : Clean ρ2 := (hc1.setR rCL (by decide) G).setR rCL2 (by decide) G
  -- 4. rPMax := rCL
  let eCL : Ex NR := .reg rCL
  have hgCL : Good eCL := ⟨fun x hx => by simp [eCL, Ex.regs] at hx; subst hx; decide, by simp [eCL, Ex.need]⟩
  have rMax := setE_spec (w := encodeQuantumCircuit c) B rPMax (by decide) eCL hgCL
    ρ2 (encodeQuantumCircuit c).length hc2
    (by simp [eCL, Ex.AllLe, ρ2, setR_eq_ite]; omega)
    (by dsimp [ρ2, ρ1]; simp [setR_eq_ite]; rw [regs0_ne_zero n rPMax (by decide)]; omega)
  have hCLEval : eCL.eval ρ2 = G := by simp [eCL, Ex.eval, ρ2, setR_eq_ite]
  rw [hCLEval] at rMax
  let ρ2a := setR ρ2 rPMax G
  have hc2a : Clean ρ2a := hc2.setR rPMax (by decide) G
  -- 5. rPStride := rCL + 1
  let eStr : Ex NR := .add (.reg rCL) (.const 1)
  have hgStr : Good eStr := ⟨fun x hx => by simp [eStr, Ex.regs] at hx; subst hx; decide, by simp [eStr, Ex.need]⟩
  have rStr := setE_spec (w := encodeQuantumCircuit c) B rPStride (by decide) eStr hgStr
    ρ2a (encodeQuantumCircuit c).length hc2a
    (by simp [eStr, Ex.AllLe, Ex.eval, ρ2a, ρ2, setR_eq_ite]; omega)
    (by dsimp [ρ2a, ρ2, ρ1]; simp [setR_eq_ite]; rw [regs0_ne_zero n rPStride (by decide)]; omega)
  have hStrEval : eStr.eval ρ2a = G + 1 := by simp [eStr, Ex.eval, ρ2a, ρ2, setR_eq_ite]
  rw [hStrEval] at rStr
  let ρ2b := setR ρ2a rPStride (G + 1)
  have hc2b : Clean ρ2b := hc2a.setR rPStride (by decide) (G + 1)
  -- 6. clear rCIdx
  have rClrIdx := clear_spec (w := encodeQuantumCircuit c) rCIdx ρ2b (encodeQuantumCircuit c).length
  let ρ3 := setR ρ2b rCIdx 0
  have hc3 : Clean ρ3 := hc2b.setR rCIdx (by decide) 0
  -- 7. Main whileDec rCL loop
  let stepBody : ArrStmt NR :=
    .seq (.base fetchGateStmt)
      (.seq (readWireState rCW1 rPS1)
        (.seq (readWireState rCW2 rPS2)
          (.seq (.base computeRewriteStmt)
            (.seq (.seq (.whileDec rPFlip (.seq (.base (emitQX rCWT)) flipTargetStmt))
              (.whileDec rPDirty (.seq (.base emitFetchedGateClean) (.setBit 0 rCWT))))
                (.base (.inc rCIdx))))))
  have hLoop : ∀ (rem : Nat) (ρL : Regs NR) (pL : Nat) (A : Arrs) (flips : Fin m → Nat),
      rem ≤ G →
      (∀ w : Fin m, flips w + rem ≤ G) →
      ArrInv (G + 1) flips A →
      Clean ρL → pL ≤ B →
      ρL rCL = rem →
      ρL rCIdx = G - rem →
      ρL rCAnc = c.ancillas →
      ρL rPMax = G →
      ρL rPStride = G + 1 →
      ρL rFL = 0 → ρL rG1 = 0 → ρL rG2 = 0 → ρL rG3 = 0 →
      ρL rCPos = 0 → ρL rCTmp = 0 →
      ρL rCKnd ≤ B → ρL rCW1 ≤ B → ρL rCW2 ≤ B → ρL rCWT ≤ B →
      ρL rPS1 ≤ B → ρL rPS2 ≤ B → ρL rPFlip ≤ B → ρL rPDirty ≤ B →
      ρL rPPos ≤ (B + 1) * (B + 1) → ρL rPRem ≤ B → ρL rPPar ≤ B →
      ∃ ρ' p' A', ArrRuns (encodeQuantumCircuit c) (.whileDec rCL stepBody) ρL pL A ρ' p' A'
        (rem * cb B 10000 4 + 2)
        (encodeQuantumGates (propBasisGates (stateOfArr c.ancillas flips A) (c.gates.drop (G - rem)))) := by
    intro rem
    induction rem with
    | zero =>
      intro ρL pL A flips _ _ _ _ _ hCL hIdx _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      rw [Nat.sub_zero, List.drop_length]
      exact ⟨ρL, pL, A, 2, by omega, .whileDecZ hCL⟩
    | succ rem ih =>
      intro ρL pL A flips hRemLe hFlipsLe hInv hcL hpL hCL hIdx hAncL hMaxL hStrL
        hFL hG1 hG2 hG3 hPos hTmp hKndB hW1B hW2B hWTB hS1B hS2B hFlB hDrB hPPosB hPRemB hPParB
      let idx := G - (rem + 1)
      have hIdxLt : idx < c.gates.length := by dsimp [idx, G]; omega
      let g := c.gates[idx]'hIdxLt
      have hDropCons : c.gates.drop idx = g :: c.gates.drop (idx + 1) :=
        List.drop_eq_getElem_cons hIdxLt
      let ρa := setR ρL rCL rem
      have hca : Clean ρa := hcL.setR rCL (by decide) rem
      -- a) fetchGateStmt
      have rFetch := ofRuns (A := A) (fetchGateStmt_spec c B ρa pL hca
        (by dsimp [ρa]; rw [setR_other _ _ (by decide)]; exact hFL)
        (by dsimp [ρa]; rw [setR_other _ _ (by decide)]; exact hG1)
        (by dsimp [ρa]; rw [setR_other _ _ (by decide)]; exact hG2)
        (by dsimp [ρa]; rw [setR_other _ _ (by decide)]; exact hG3)
        (by dsimp [ρa]; rw [setR_other _ _ (by decide)]; exact hPos)
        (by dsimp [ρa]; rw [setR_other _ _ (by decide)]; exact hTmp)
        (by dsimp [ρa]; rw [setR_other _ _ (by decide), hIdx]; exact hIdxLt) hpL
        (by dsimp [ρa]; rw [setR_other _ _ (by decide)]; exact hKndB)
        (by dsimp [ρa]; rw [setR_other _ _ (by decide)]; exact hW1B)
        (by dsimp [ρa]; rw [setR_other _ _ (by decide)]; exact hW2B)
        (by dsimp [ρa]; rw [setR_other _ _ (by decide)]; exact hWTB) hB)
      have hIdxA : ρa rCIdx = idx := by dsimp [ρa, idx]; rw [setR_other _ _ (by decide)]; exact hIdx
      let ρb := setR (setR (setR (setR ρa rCKnd (gateKind g)) rCW1 (gateW1 g)) rCW2 (gateW2 g)) rCWT (gateWT g)
      have rFetch : ArrRuns (encodeQuantumCircuit c) (.base fetchGateStmt) ρa pL A ρb
          (encodeQuantumCircuit c).length A (cb B 6000 3) [] := by
        simpa only [ρb, g, hIdxA] using rFetch
      have hcb : Clean ρb := (((hca.setR rCKnd (by decide) _).setR rCW1 (by decide) _).setR rCW2 (by decide) _).setR rCWT (by decide) _
      -- b) readWireState rCW1 rPS1
      let w1 : Fin m := ⟨gateW1 g, gateW1_lt g⟩
      let w2 : Fin m := ⟨gateW2 g, gateW2_lt g⟩
      let wt : Fin m := ⟨gateWT g, gateWT_lt g⟩
      let s := stateOfArr c.ancillas flips A
      obtain ⟨pos1, rem1, par1, hpos1, hrem1, hpar1, rRd1⟩ :=
        readWireState_spec (w := encodeQuantumCircuit c) B G c.ancillas flips A rCW1 rPS1 w1 hInv
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          ρb (encodeQuantumCircuit c).length hcb
          (by dsimp [ρb, w1]; simp [setR_eq_ite])
          (by dsimp [ρb, ρa]; simp [setR_eq_ite]; exact hAncL)
          (by dsimp [ρb, ρa]; simp [setR_eq_ite]; exact hMaxL)
          (by dsimp [ρb, ρa]; simp [setR_eq_ite]; exact hStrL)
          (by dsimp [ρb, ρa]; simp [setR_eq_ite]; exact hPPosB)
          (by dsimp [ρb, ρa]; simp [setR_eq_ite]; exact hS1B)
          (by dsimp [ρb, ρa]; simp [setR_eq_ite]; exact hPRemB)
          (by dsimp [ρb, ρa]; simp [setR_eq_ite]; exact hPParB)
          hmB hAncB hGB (by omega)
      let ρc := setR (setR (setR (setR ρb rPPos pos1) rPRem rem1) rPPar par1) rPS1 (stateCode (s w1))
      have hcc : Clean ρc := (((hcb.setR rPPos (by decide) _).setR rPRem (by decide) _).setR rPPar (by decide) _).setR rPS1 (by decide) _
      -- c) readWireState rCW2 rPS2
      obtain ⟨pos2, rem2, par2, hpos2, hrem2, hpar2, rRd2⟩ :=
        readWireState_spec (w := encodeQuantumCircuit c) B G c.ancillas flips A rCW2 rPS2 w2 hInv
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          ρc (encodeQuantumCircuit c).length hcc
          (by dsimp [ρc, ρb, w2]; simp [setR_eq_ite])
          (by dsimp [ρc, ρb, ρa]; simp [setR_eq_ite]; exact hAncL)
          (by dsimp [ρc, ρb, ρa]; simp [setR_eq_ite]; exact hMaxL)
          (by dsimp [ρc, ρb, ρa]; simp [setR_eq_ite]; exact hStrL)
          (by dsimp [ρc]; simp [setR_eq_ite]; exact hpos1)
          (by dsimp [ρc, ρb, ρa]; simp [setR_eq_ite]; exact hS2B)
          (by dsimp [ρc]; simp [setR_eq_ite]; exact hrem1)
          (by dsimp [ρc]; simp [setR_eq_ite]; exact hpar1)
          hmB hAncB hGB (by omega)
      let ρd := setR (setR (setR (setR ρc rPPos pos2) rPRem rem2) rPPar par2) rPS2 (stateCode (s w2))
      have hcd : Clean ρd := (((hcc.setR rPPos (by decide) _).setR rPRem (by decide) _).setR rPPar (by decide) _).setR rPS2 (by decide) _
      -- d) computeRewriteStmt
      have rRew := ofRuns (A := A) (computeRewriteStmt_spec (w := encodeQuantumCircuit c) B s g
        ρd (encodeQuantumCircuit c).length hcd
        (by dsimp [ρd, ρc, ρb]; simp [setR_eq_ite])
        (by dsimp [ρd, ρc, ρb]; simp [setR_eq_ite])
        (by dsimp [ρd, ρc, ρb]; simp [setR_eq_ite])
        (by dsimp [ρd, ρc, w1]; simp [setR_eq_ite])
        (by simp [ρd, w2])
        (by dsimp [ρd, ρc, ρb, ρa]; simp [setR_eq_ite]; exact hFlB)
        (by dsimp [ρd, ρc, ρb, ρa]; simp [setR_eq_ite]; exact hDrB)
        hmB (by omega))
      let ρe := setR (setR (setR (setR ρd rPFlip (if stepFlip s g then 1 else 0))
        rPDirty (if stepDirty s g then 1 else 0))
        rCKnd (stepNewKnd s g)) rCW1 (stepNewW1 s g)
      have hce : Clean ρe := (((hcd.setR rPFlip (by decide) _).setR rPDirty (by decide) _).setR rCKnd (by decide) _).setR rCW1 (by decide) _
      -- e) Dispatch flip / dirty / drop
      have hDisj : ¬ (stepFlip s g = true ∧ stepDirty s g = true) := step_disj s g
      have hAction : ∃ ρf Af flips',
          (∀ w : Fin m, flips' w + rem ≤ G) ∧
          ArrInv (G + 1) flips' Af ∧
          stateOfArr c.ancillas flips' Af =
            (if stepFlip s g then flipState s wt else if stepDirty s g then dirtyState s wt else s) ∧
          Clean ρf ∧
          ρf rCL = rem ∧ ρf rCIdx = idx ∧ ρf rCAnc = c.ancillas ∧
          ρf rPMax = G ∧ ρf rPStride = G + 1 ∧
          ρf rFL = 0 ∧ ρf rG1 = 0 ∧ ρf rG2 = 0 ∧ ρf rG3 = 0 ∧
          ρf rCPos = 0 ∧ ρf rCTmp = 0 ∧
          ρf rCKnd ≤ B ∧ ρf rCW1 ≤ B ∧ ρf rCW2 ≤ B ∧ ρf rCWT ≤ B ∧
          ρf rPS1 ≤ B ∧ ρf rPS2 ≤ B ∧ ρf rPFlip ≤ B ∧ ρf rPDirty ≤ B ∧
          ρf rPPos ≤ (B + 1) * (B + 1) ∧ ρf rPRem ≤ B ∧ ρf rPPar ≤ B ∧
          ArrRuns (encodeQuantumCircuit c)
            (.seq (.whileDec rPFlip (.seq (.base (emitQX rCWT)) flipTargetStmt))
              (.whileDec rPDirty (.seq (.base emitFetchedGateClean) (.setBit 0 rCWT))))
            ρe (encodeQuantumCircuit c).length A ρf (encodeQuantumCircuit c).length Af
            (cb B 1500 4) (encodeQuantumGates (stepOut s g)) := by
        have hNewKndB : stepNewKnd s g ≤ B := by have := stepNewKnd_le s g; omega
        have hNewW1B : stepNewW1 s g ≤ B := by have := stepNewW1_lt s g; omega
        have hS1Le : stateCode (s w1) ≤ B := by cases s w1 <;> simp [stateCode] <;> omega
        have hS2Le : stateCode (s w2) ≤ B := by cases s w2 <;> simp [stateCode] <;> omega
        by_cases hFl : stepFlip s g = true
        · have hDr : stepDirty s g = false := by
            cases hd : stepDirty s g
            · rfl
            · exact False.elim (hDisj ⟨hFl, hd⟩)
          have hOutX : stepOut s g = [.x wt] := stepOut_of_flip s g hFl
          have hFlE : ρe rPFlip = 1 := by dsimp [ρe]; simp [setR_eq_ite, hFl]
          have hDrE : ρe rPDirty = 0 := by dsimp [ρe]; simp [setR_eq_ite, hDr]
          let ρe1 := setR ρe rPFlip 0
          have hce1 : Clean ρe1 := hce.setR rPFlip (by decide) 0
          have rEmitX := ofRuns (A := A) (emitQX_spec (w := encodeQuantumCircuit c) B rCWT (by decide)
            ρe1 (encodeQuantumCircuit c).length hce1
            (by dsimp [ρe1, ρe, ρd, ρc, ρb]; simp [setR_eq_ite]; have := gateWT_lt g; omega))
          have hWT1 : ρe1 rCWT = wt.val := by dsimp [ρe1, ρe, ρd, ρc, ρb, wt]; simp [setR_eq_ite]
          rw [hWT1] at rEmitX
          have rScanT := scanFlipsStmt_spec (w := encodeQuantumCircuit c) B G flips A rCWT rPPar wt hInv
            (by decide) (by decide) (by decide) (by decide) (by decide)
            ρe1 (encodeQuantumCircuit c).length hce1 hWT1
            (by dsimp [ρe1, ρe, ρd, ρc, ρb, ρa]; simp [setR_eq_ite]; exact hMaxL)
            (by dsimp [ρe1, ρe, ρd, ρc, ρb, ρa]; simp [setR_eq_ite]; exact hStrL)
            (by dsimp [ρe1, ρe, ρd]; simp [setR_eq_ite]; exact hpos2)
            (by dsimp [ρe1, ρe, ρd]; simp [setR_eq_ite]; exact hpar2)
            (by dsimp [ρe1, ρe, ρd]; simp [setR_eq_ite]; exact hrem2)
            hmB hGB
          let ρf := setR (setR (setR ρe1 rPPos (wt.val * (G + 1) + flips wt)) rPPar (flips wt % 2)) rPRem 0
          let Af := setArr A 1 (wt.val * (G + 1) + flips wt)
          have hPosF : ρf rPPos ≤ (B + 1) * (B + 1) := by
            have h1 : wt.val < B := by have := wt.isLt; omega
            have h2 : flips wt < G + 1 := hInv.1 wt
            have h3 : (wt.val + 1) * (G + 1) ≤ (B + 1) * (B + 1) := Nat.mul_le_mul (by omega) (by omega)
            rw [Nat.add_mul, Nat.one_mul] at h3
            dsimp [ρf]; simp [setR_eq_ite]; omega
          have rSetB : ArrRuns (encodeQuantumCircuit c) (.setBit 1 rPPos) ρf (encodeQuantumCircuit c).length A
              ρf (encodeQuantumCircuit c).length Af (2 * (B + 1) * (B + 1) + 3) [] := by
            have hP : ρf rPPos = wt.val * (G + 1) + flips wt := by dsimp [ρf]; simp [setR_eq_ite]
            rw [show Af = setArr A 1 (ρf rPPos) from by rw [hP]]
            exact ⟨2 * ρf rPPos + 3, by rw [Nat.mul_assoc]; omega, .setBit⟩
          have rBody : ArrRuns (encodeQuantumCircuit c) (.seq (.base (emitQX rCWT)) flipTargetStmt)
              ρe1 (encodeQuantumCircuit c).length A ρf (encodeQuantumCircuit c).length Af
              (cb B 110 1 + (cb B 600 4 + (2 * (B + 1) * (B + 1) + 3))) (encodeQuantumGate (.x wt)) :=
            ArrRuns.out (rEmitX.seq (rScanT.seq rSetB)) (by simp [encodeQuantumGate])
          have hFlF : ρf rPFlip = 0 := by dsimp [ρf, ρe1]; simp [setR_eq_ite]
          have hDrF : ρf rPDirty = 0 := by dsimp [ρf, ρe1]; simp [setR_eq_ite]; exact hDrE
          have rW1 : ArrRuns (encodeQuantumCircuit c) (.whileDec rPFlip (.seq (.base (emitQX rCWT)) flipTargetStmt))
              ρe (encodeQuantumCircuit c).length A ρf (encodeQuantumCircuit c).length Af
              (cb B 110 1 + (cb B 600 4 + (2 * (B + 1) * (B + 1) + 3)) + 5) (encodeQuantumGate (.x wt)) :=
            let ⟨cx, hcx, hex⟩ := rBody
            ⟨2 + cx + 1 + 2, by omega, by simpa using ArrExec.whileDecS hFlE hex (.whileDecZ hFlF)⟩
          have rW2 : ArrRuns (encodeQuantumCircuit c) (.whileDec rPDirty (.seq (.base emitFetchedGateClean) (.setBit 0 rCWT)))
              ρf (encodeQuantumCircuit c).length Af ρf (encodeQuantumCircuit c).length Af 2 [] :=
            ⟨2, Nat.le_refl 2, .whileDecZ hDrF⟩
          have hComb := rW1.seq rW2
          have hFlips' : ∀ w : Fin m, incFlip flips wt w + rem ≤ G := by
            intro w; unfold incFlip; by_cases hw : w = wt
            · subst hw; simp; have := hFlipsLe wt; omega
            · simp [hw]; have := hFlipsLe w; omega
          have hInv' : ArrInv (G + 1) (incFlip flips wt) Af :=
            arrInv_flip hInv wt (by have := hFlipsLe wt; omega)
          have hSt' : stateOfArr c.ancillas (incFlip flips wt) Af =
              (if stepFlip s g then flipState s wt else if stepDirty s g then dirtyState s wt else s) := by
            simp [hFl]; exact stateOfArr_flip c.ancillas (G + 1) flips A wt
          have hcf : Clean ρf := ((hce1.setR rPPos (by decide) _).setR rPPar (by decide) _).setR rPRem (by decide) _
          refine ⟨ρf, Af, incFlip flips wt, hFlips', hInv', hSt', hcf,
            by dsimp [ρf, ρe1, ρe, ρd, ρc, ρb, ρa]; simp [setR_eq_ite],
            by dsimp [ρf, ρe1, ρe, ρd, ρc, ρb, ρa]; simp [setR_eq_ite]; exact hIdx,
            by dsimp [ρf, ρe1, ρe, ρd, ρc, ρb, ρa]; simp [setR_eq_ite]; exact hAncL,
            by dsimp [ρf, ρe1, ρe, ρd, ρc, ρb, ρa]; simp [setR_eq_ite]; exact hMaxL,
            by dsimp [ρf, ρe1, ρe, ρd, ρc, ρb, ρa]; simp [setR_eq_ite]; exact hStrL,
            by dsimp [ρf, ρe1, ρe, ρd, ρc, ρb, ρa]; simp [setR_eq_ite]; exact hFL,
            by dsimp [ρf, ρe1, ρe, ρd, ρc, ρb, ρa]; simp [setR_eq_ite]; exact hG1,
            by dsimp [ρf, ρe1, ρe, ρd, ρc, ρb, ρa]; simp [setR_eq_ite]; exact hG2,
            by dsimp [ρf, ρe1, ρe, ρd, ρc, ρb, ρa]; simp [setR_eq_ite]; exact hG3,
            by dsimp [ρf, ρe1, ρe, ρd, ρc, ρb, ρa]; simp [setR_eq_ite]; exact hPos,
            by dsimp [ρf, ρe1, ρe, ρd, ρc, ρb, ρa]; simp [setR_eq_ite]; exact hTmp,
            by dsimp [ρf, ρe1, ρe]; simp [setR_eq_ite]; exact hNewKndB,
            by dsimp [ρf, ρe1, ρe]; simp [setR_eq_ite]; exact hNewW1B,
            by dsimp [ρf, ρe1, ρe, ρd, ρc, ρb]; simp [setR_eq_ite]; have := gateW2_lt g; omega,
            by dsimp [ρf, ρe1, ρe, ρd, ρc, ρb]; simp [setR_eq_ite]; have := gateWT_lt g; omega,
            by dsimp [ρf, ρe1, ρe, ρd, ρc]; simp [setR_eq_ite]; exact hS1Le,
            by dsimp [ρf, ρe1, ρe, ρd]; simp [setR_eq_ite]; exact hS2Le,
            by rw [hFlF]; omega,
            by rw [hDrF]; omega,
            hPosF,
            by simp [ρf],
            by dsimp [ρf]; simp [setR_eq_ite]; omega,
            ?_⟩
          refine ArrRuns.out (hComb.mono ?_) (by simp [hOutX, encodeQuantumGates])
          have h1 : cb B 110 1 ≤ cb B 110 4 := cb_d (by omega)
          have h2 : 2 * (B + 1) * (B + 1) ≤ cb B 2 4 := by
            have h := cb_d (B := B) (c := 2) (d := 2) (d' := 4) (by omega)
            unfold cb at h ⊢; rw [Nat.pow_two] at h; rw [Nat.mul_assoc]; omega
          unfold cb at h1 h2 ⊢; have := one_le_pw B 4; omega
        · by_cases hDr : stepDirty s g = true
          · have hFlE : ρe rPFlip = 0 := by dsimp [ρe]; simp [setR_eq_ite, hFl]
            have hDrE : ρe rPDirty = 1 := by dsimp [ρe]; simp [setR_eq_ite, hDr]
            have rW1 : ArrRuns (encodeQuantumCircuit c) (.whileDec rPFlip (.seq (.base (emitQX rCWT)) flipTargetStmt))
                ρe (encodeQuantumCircuit c).length A ρe (encodeQuantumCircuit c).length A 2 [] :=
              ⟨2, Nat.le_refl 2, .whileDecZ hFlE⟩
            let ρf := setR ρe rPDirty 0
            have hcf : Clean ρf := hce.setR rPDirty (by decide) 0
            have rEmit := ofRuns (A := A) (emitDirtyGate_spec (w := encodeQuantumCircuit c) B s g hDr
              ρf (encodeQuantumCircuit c).length hcf
              (by dsimp [ρf, ρe]; simp [setR_eq_ite])
              (by dsimp [ρf, ρe]; simp [setR_eq_ite])
              (by dsimp [ρf, ρe, ρd, ρc, ρb]; simp [setR_eq_ite])
              (by dsimp [ρf, ρe, ρd, ρc, ρb]; simp [setR_eq_ite]) hmB)
            let Af := setArr A 0 wt.val
            have rSet0 : ArrRuns (encodeQuantumCircuit c) (.setBit 0 rCWT) ρf (encodeQuantumCircuit c).length A
                ρf (encodeQuantumCircuit c).length Af (2 * B + 3) [] := by
              have hWT : ρf rCWT = wt.val := by dsimp [ρf, ρe, ρd, ρc, ρb, wt]; simp [setR_eq_ite]
              rw [show Af = setArr A 0 (ρf rCWT) from by rw [hWT]]
              exact ⟨2 * ρf rCWT + 3, by rw [hWT]; have := wt.isLt; omega, .setBit⟩
            have rBody := rEmit.seq rSet0
            have hDrF : ρf rPDirty = 0 := by simp [ρf]
            have rW2 : ArrRuns (encodeQuantumCircuit c) (.whileDec rPDirty (.seq (.base emitFetchedGateClean) (.setBit 0 rCWT)))
                ρe (encodeQuantumCircuit c).length A ρf (encodeQuantumCircuit c).length Af
                (cb B 500 1 + (2 * B + 3) + 5) (encodeQuantumGates (stepOut s g)) :=
              let ⟨cx, hcx, hex⟩ := rBody
              ⟨2 + cx + 1 + 2, by omega, by simpa using ArrExec.whileDecS hDrE hex (.whileDecZ hDrF)⟩
            have hComb := rW1.seq rW2
            have hFlips' : ∀ w : Fin m, flips w + rem ≤ G := fun w => by have := hFlipsLe w; omega
            have hInv' : ArrInv (G + 1) flips Af := arrInv_dirty hInv wt
            have hSt' : stateOfArr c.ancillas flips Af =
                (if stepFlip s g then flipState s wt else if stepDirty s g then dirtyState s wt else s) := by
              simp [hFl, hDr]; exact stateOfArr_dirty c.ancillas flips A wt
            refine ⟨ρf, Af, flips, hFlips', hInv', hSt', hcf,
              by dsimp [ρf, ρe, ρd, ρc, ρb, ρa]; simp [setR_eq_ite],
              by dsimp [ρf, ρe, ρd, ρc, ρb, ρa]; simp [setR_eq_ite]; exact hIdx,
              by dsimp [ρf, ρe, ρd, ρc, ρb, ρa]; simp [setR_eq_ite]; exact hAncL,
              by dsimp [ρf, ρe, ρd, ρc, ρb, ρa]; simp [setR_eq_ite]; exact hMaxL,
              by dsimp [ρf, ρe, ρd, ρc, ρb, ρa]; simp [setR_eq_ite]; exact hStrL,
              by dsimp [ρf, ρe, ρd, ρc, ρb, ρa]; simp [setR_eq_ite]; exact hFL,
              by dsimp [ρf, ρe, ρd, ρc, ρb, ρa]; simp [setR_eq_ite]; exact hG1,
              by dsimp [ρf, ρe, ρd, ρc, ρb, ρa]; simp [setR_eq_ite]; exact hG2,
              by dsimp [ρf, ρe, ρd, ρc, ρb, ρa]; simp [setR_eq_ite]; exact hG3,
              by dsimp [ρf, ρe, ρd, ρc, ρb, ρa]; simp [setR_eq_ite]; exact hPos,
              by dsimp [ρf, ρe, ρd, ρc, ρb, ρa]; simp [setR_eq_ite]; exact hTmp,
              by dsimp [ρf, ρe]; simp [setR_eq_ite]; exact hNewKndB,
              by dsimp [ρf, ρe]; simp [setR_eq_ite]; exact hNewW1B,
              by dsimp [ρf, ρe, ρd, ρc, ρb]; simp [setR_eq_ite]; have := gateW2_lt g; omega,
              by dsimp [ρf, ρe, ρd, ρc, ρb]; simp [setR_eq_ite]; have := gateWT_lt g; omega,
              by dsimp [ρf, ρe, ρd, ρc]; simp [setR_eq_ite]; exact hS1Le,
              by dsimp [ρf, ρe, ρd]; simp [setR_eq_ite]; exact hS2Le,
              by dsimp [ρf]; rw [setR_other _ _ (by decide), hFlE]; omega,
              by rw [hDrF]; omega,
              by dsimp [ρf, ρe, ρd]; simp [setR_eq_ite]; exact hpos2,
              by dsimp [ρf, ρe, ρd]; simp [setR_eq_ite]; exact hrem2,
              by dsimp [ρf, ρe, ρd]; simp [setR_eq_ite]; exact hpar2,
              ?_⟩
            refine ArrRuns.out (hComb.mono ?_) (by simp)
            have h1 : cb B 500 1 ≤ cb B 500 4 := cb_d (by omega)
            have hp1 : B + 1 ≤ (B + 1) ^ 4 := by
              have := Nat.pow_le_pow_right (by omega : 1 ≤ B + 1) (by omega : 1 ≤ 4); simpa using this
            unfold cb at h1 ⊢; have := one_le_pw B 4; omega
          · -- Drop: both rPFlip = 0 and rPDirty = 0
            have hFlF' : stepFlip s g = false := by cases h : stepFlip s g <;> simp_all
            have hDrF' : stepDirty s g = false := by cases h : stepDirty s g <;> simp_all
            have hOutNil : stepOut s g = [] := stepOut_of_drop s g hFlF' hDrF'
            have hFlE : ρe rPFlip = 0 := by dsimp [ρe]; simp [setR_eq_ite, hFl]
            have hDrE : ρe rPDirty = 0 := by dsimp [ρe]; simp [setR_eq_ite, hDr]
            have rW1 : ArrRuns (encodeQuantumCircuit c) (.whileDec rPFlip (.seq (.base (emitQX rCWT)) flipTargetStmt))
                ρe (encodeQuantumCircuit c).length A ρe (encodeQuantumCircuit c).length A 2 [] :=
              ⟨2, Nat.le_refl 2, .whileDecZ hFlE⟩
            have rW2 : ArrRuns (encodeQuantumCircuit c) (.whileDec rPDirty (.seq (.base emitFetchedGateClean) (.setBit 0 rCWT)))
                ρe (encodeQuantumCircuit c).length A ρe (encodeQuantumCircuit c).length A 2 [] :=
              ⟨2, Nat.le_refl 2, .whileDecZ hDrE⟩
            have hComb := rW1.seq rW2
            have hFlips' : ∀ w : Fin m, flips w + rem ≤ G := fun w => by have := hFlipsLe w; omega
            have hSt' : stateOfArr c.ancillas flips A =
                (if stepFlip s g then flipState s wt else if stepDirty s g then dirtyState s wt else s) := by
              simp [hFl, hDr]; rfl
            refine ⟨ρe, A, flips, hFlips', hInv, hSt', hce,
              by dsimp [ρe, ρd, ρc, ρb, ρa]; simp [setR_eq_ite],
              by dsimp [ρe, ρd, ρc, ρb, ρa]; simp [setR_eq_ite]; exact hIdx,
              by dsimp [ρe, ρd, ρc, ρb, ρa]; simp [setR_eq_ite]; exact hAncL,
              by dsimp [ρe, ρd, ρc, ρb, ρa]; simp [setR_eq_ite]; exact hMaxL,
              by dsimp [ρe, ρd, ρc, ρb, ρa]; simp [setR_eq_ite]; exact hStrL,
              by dsimp [ρe, ρd, ρc, ρb, ρa]; simp [setR_eq_ite]; exact hFL,
              by dsimp [ρe, ρd, ρc, ρb, ρa]; simp [setR_eq_ite]; exact hG1,
              by dsimp [ρe, ρd, ρc, ρb, ρa]; simp [setR_eq_ite]; exact hG2,
              by dsimp [ρe, ρd, ρc, ρb, ρa]; simp [setR_eq_ite]; exact hG3,
              by dsimp [ρe, ρd, ρc, ρb, ρa]; simp [setR_eq_ite]; exact hPos,
              by dsimp [ρe, ρd, ρc, ρb, ρa]; simp [setR_eq_ite]; exact hTmp,
              by dsimp [ρe]; simp [setR_eq_ite]; exact hNewKndB,
              by simp [ρe]; exact hNewW1B,
              by dsimp [ρe, ρd, ρc, ρb]; simp [setR_eq_ite]; have := gateW2_lt g; omega,
              by dsimp [ρe, ρd, ρc, ρb]; simp [setR_eq_ite]; have := gateWT_lt g; omega,
              by dsimp [ρe, ρd, ρc]; simp [setR_eq_ite]; exact hS1Le,
              by dsimp [ρe, ρd]; simp [setR_eq_ite]; exact hS2Le,
              by rw [hFlE]; omega,
              by rw [hDrE]; omega,
              by dsimp [ρe, ρd]; simp [setR_eq_ite]; exact hpos2,
              by dsimp [ρe, ρd]; simp [setR_eq_ite]; exact hrem2,
              by dsimp [ρe, ρd]; simp [setR_eq_ite]; exact hpar2,
              ?_⟩
            refine ArrRuns.out (hComb.mono ?_) (by simp [hOutNil, encodeQuantumGates])
            unfold cb; have := one_le_pw B 4; omega
      obtain ⟨ρf, Af, flips', hFlips', hInv', hSt', hcf,
        hCLf, hIdxf, hAncf, hMaxf, hStrf, hFLf, hG1f, hG2f, hG3f, hPosf, hTmpf,
        hKndBf, hW1Bf, hW2Bf, hWTBf, hS1Bf, hS2Bf, hFlBf, hDrBf, hPPosBf, hPRemBf, hPParBf, rAct⟩ := hAction
      -- f) inc rCIdx
      have rIncIdx := ofRuns (A := Af) (Runs.inc (w := encodeQuantumCircuit c) rCIdx ρf (encodeQuantumCircuit c).length)
      let ρg := setR ρf rCIdx (idx + 1)
      have hIncEq : setR ρf rCIdx (ρf rCIdx + 1) = ρg := by rw [hIdxf]
      rw [hIncEq] at rIncIdx
      have rBody := rFetch.seq (rRd1.seq (rRd2.seq (rRew.seq (rAct.seq rIncIdx))))
      -- g) Recursive call
      have hIdxNext : G - rem = idx + 1 := by dsimp [idx, G]; omega
      obtain ⟨ρEnd, pEnd, AEnd, rRest⟩ := ih ρg (encodeQuantumCircuit c).length Af flips'
        (by omega) hFlips' hInv' (hcf.setR rCIdx (by decide) _) hLenB
        (by dsimp [ρg]; rw [setR_other _ _ (by decide)]; exact hCLf)
        (by dsimp [ρg]; rw [setR_same, hIdxNext])
        (by dsimp [ρg]; rw [setR_other _ _ (by decide)]; exact hAncf)
        (by dsimp [ρg]; rw [setR_other _ _ (by decide)]; exact hMaxf)
        (by dsimp [ρg]; rw [setR_other _ _ (by decide)]; exact hStrf)
        (by dsimp [ρg]; rw [setR_other _ _ (by decide)]; exact hFLf)
        (by dsimp [ρg]; rw [setR_other _ _ (by decide)]; exact hG1f)
        (by dsimp [ρg]; rw [setR_other _ _ (by decide)]; exact hG2f)
        (by dsimp [ρg]; rw [setR_other _ _ (by decide)]; exact hG3f)
        (by dsimp [ρg]; rw [setR_other _ _ (by decide)]; exact hPosf)
        (by dsimp [ρg]; rw [setR_other _ _ (by decide)]; exact hTmpf)
        (by dsimp [ρg]; rw [setR_other _ _ (by decide)]; exact hKndBf)
        (by dsimp [ρg]; rw [setR_other _ _ (by decide)]; exact hW1Bf)
        (by dsimp [ρg]; rw [setR_other _ _ (by decide)]; exact hW2Bf)
        (by dsimp [ρg]; rw [setR_other _ _ (by decide)]; exact hWTBf)
        (by dsimp [ρg]; rw [setR_other _ _ (by decide)]; exact hS1Bf)
        (by dsimp [ρg]; rw [setR_other _ _ (by decide)]; exact hS2Bf)
        (by dsimp [ρg]; rw [setR_other _ _ (by decide)]; exact hFlBf)
        (by dsimp [ρg]; rw [setR_other _ _ (by decide)]; exact hDrBf)
        (by dsimp [ρg]; rw [setR_other _ _ (by decide)]; exact hPPosBf)
        (by dsimp [ρg]; rw [setR_other _ _ (by decide)]; exact hPRemBf)
        (by dsimp [ρg]; rw [setR_other _ _ (by decide)]; exact hPParBf)
      obtain ⟨c1, hc1', he1⟩ := rBody
      obtain ⟨c2, hc2', he2⟩ := rRest
      refine ⟨ρEnd, pEnd, AEnd, 2 + c1 + 1 + c2, ?_, ?_⟩
      · have h1 : cb B 6000 3 ≤ cb B 6000 4 := cb_d (by omega)
        have h2 : cb B 120 1 ≤ cb B 120 4 := cb_d (by omega)
        rw [Nat.succ_mul]
        unfold cb at h1 h2 hc1' hc2' ⊢; have := one_le_pw B 4; omega
      · have hComb := ArrExec.whileDecS hCL he1 he2
        have hOutEq : ([] ++ ([] ++ ([] ++ ([] ++ (encodeQuantumGates (stepOut s g) ++ []))))) ++
            encodeQuantumGates (propBasisGates (stateOfArr c.ancillas flips' Af) (c.gates.drop (G - rem))) =
            encodeQuantumGates (propBasisGates s (c.gates.drop idx)) := by
          simp only [List.nil_append, List.append_nil]
          rw [hDropCons, propBasisGates_step, encodeQuantumGates_append, hSt', hIdxNext]
        rw [hOutEq] at hComb
        exact hComb
  -- Instantiate hLoop at rem = G
  obtain ⟨ρ4, p4, A4, hLoopRun⟩ := hLoop G ρ3 (encodeQuantumCircuit c).length arrs0 (fun _ => 0)
    (Nat.le_refl _) (fun _ => by omega) (arrInv_init G) hc3 hLenB
    (by dsimp [ρ3, ρ2b, ρ2a, ρ2]; simp [setR_eq_ite])
    (by dsimp [ρ3]; simp)
    (by dsimp [ρ3, ρ2b, ρ2a, ρ2, ρ1]; simp [setR_eq_ite])
    (by dsimp [ρ3, ρ2b, ρ2a]; simp [setR_eq_ite])
    (by dsimp [ρ3, ρ2b]; simp [setR_eq_ite])
    (by dsimp [ρ3, ρ2b, ρ2a, ρ2, ρ1]; simp [setR_eq_ite]; exact regs0_ne_zero n rFL (by decide))
    (by dsimp [ρ3, ρ2b, ρ2a, ρ2, ρ1]; simp [setR_eq_ite]; exact regs0_ne_zero n rG1 (by decide))
    (by dsimp [ρ3, ρ2b, ρ2a, ρ2, ρ1]; simp [setR_eq_ite]; exact regs0_ne_zero n rG2 (by decide))
    (by dsimp [ρ3, ρ2b, ρ2a, ρ2, ρ1]; simp [setR_eq_ite]; exact regs0_ne_zero n rG3 (by decide))
    (by dsimp [ρ3, ρ2b, ρ2a, ρ2, ρ1]; simp [setR_eq_ite]; exact regs0_ne_zero n rCPos (by decide))
    (by dsimp [ρ3, ρ2b, ρ2a, ρ2, ρ1]; simp [setR_eq_ite]; exact regs0_ne_zero n rCTmp (by decide))
    (by dsimp [ρ3, ρ2b, ρ2a, ρ2, ρ1]; simp [setR_eq_ite]; rw [regs0_ne_zero n rCKnd (by decide)]; omega)
    (by dsimp [ρ3, ρ2b, ρ2a, ρ2, ρ1]; simp [setR_eq_ite]; rw [regs0_ne_zero n rCW1 (by decide)]; omega)
    (by dsimp [ρ3, ρ2b, ρ2a, ρ2, ρ1]; simp [setR_eq_ite]; rw [regs0_ne_zero n rCW2 (by decide)]; omega)
    (by dsimp [ρ3, ρ2b, ρ2a, ρ2, ρ1]; simp [setR_eq_ite]; rw [regs0_ne_zero n rCWT (by decide)]; omega)
    (by dsimp [ρ3, ρ2b, ρ2a, ρ2, ρ1]; simp [setR_eq_ite]; rw [regs0_ne_zero n rPS1 (by decide)]; omega)
    (by dsimp [ρ3, ρ2b, ρ2a, ρ2, ρ1]; simp [setR_eq_ite]; rw [regs0_ne_zero n rPS2 (by decide)]; omega)
    (by dsimp [ρ3, ρ2b, ρ2a, ρ2, ρ1]; simp [setR_eq_ite]; rw [regs0_ne_zero n rPFlip (by decide)]; omega)
    (by dsimp [ρ3, ρ2b, ρ2a, ρ2, ρ1]; simp [setR_eq_ite]; rw [regs0_ne_zero n rPDirty (by decide)]; omega)
    (by dsimp [ρ3, ρ2b, ρ2a, ρ2, ρ1]; simp [setR_eq_ite]; rw [regs0_ne_zero n rPPos (by decide)]; exact Nat.zero_le _)
    (by dsimp [ρ3, ρ2b, ρ2a, ρ2, ρ1]; simp [setR_eq_ite]; rw [regs0_ne_zero n rPRem (by decide)]; omega)
    (by dsimp [ρ3, ρ2b, ρ2a, ρ2, ρ1]; simp [setR_eq_ite]; rw [regs0_ne_zero n rPPar (by decide)]; omega)
  rw [Nat.sub_self, List.drop_zero, stateOfArr_init] at hLoopRun
  -- Combine all 7 phases
  have hAll := (ofRuns rHdr).seq ((ofRuns rEmitHdr).seq ((ofRuns rCnt).seq
    ((ofRuns rMax).seq ((ofRuns rStr).seq ((ofRuns rClrIdx).seq hLoopRun)))))
  have hOutEq : [] ++ (encodeHeader c.ancillas c.output.val ++ ([] ++ ([] ++ ([] ++ ([] ++
      encodeQuantumGates (propBasisGates (initBasisMask n c.ancillas) c.gates)))))) =
      encodeQuantumCircuit (propBasis c) := by
    simp [encodeQuantumCircuit, propBasis]
  rw [hOutEq] at hAll
  refine ⟨ρ4, p4, A4, hAll.mono ?_⟩
  have h1 : cb B 410 2 ≤ cb B 410 5 := cb_d (by omega)
  have h2 : cb B 220 1 ≤ cb B 220 5 := cb_d (by omega)
  have h3 : cb B 1600 3 ≤ cb B 1600 5 := cb_d (by omega)
  have h4 : cb B (eCL.cc + 20) (max eCL.dd 1) ≤ cb B 40 5 := by
    have h := cb_d (B := B) (c := 40) (d := 1) (d' := 5) (by omega)
    simp [eCL, Ex.cc, Ex.dd, cb] at h ⊢; omega
  have h5 : cb B (eStr.cc + 20) (max eStr.dd 1) ≤ cb B 60 5 := by
    have h := cb_d (B := B) (c := 60) (d := 1) (d' := 5) (by omega)
    simp [eStr, Ex.cc, Ex.dd, cb] at h ⊢; omega
  have h6 : 6 * ρ2b rCIdx + 2 ≤ cb B 10 5 := by
    have hz : ρ2b rCIdx = 0 := by
      dsimp [ρ2b, ρ2a, ρ2, ρ1]; simp [setR_eq_ite]; exact regs0_ne_zero n rCIdx (by decide)
    rw [hz]; unfold cb; have := one_le_pw B 5; omega
  have h7 : G * cb B 10000 4 ≤ cb B 10000 5 := by
    unfold cb
    calc G * (10000 * (B + 1) ^ 4)
        ≤ (B + 1) * (10000 * (B + 1) ^ 4) := Nat.mul_le_mul_right _ (by omega)
      _ = 10000 * (B + 1) ^ 5 := by rw [Nat.mul_left_comm, ← Nat.pow_succ']
  unfold cb at h1 h2 h3 h4 h5 h6 h7 ⊢
  have := one_le_pw B 5
  omega

/-- **HEADLINE P-UNIFORMITY THEOREM (PROVED, ZERO `sorry`).**
    `propBasis` unconditionally preserves `PUniformQuantum` for every P-uniform,
    polynomial-size quantum circuit family. -/
theorem propBasis_pUniform (f : QuantumFamily)
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length)) :
    PUniformQuantum (fun n => propBasis (f n)) := by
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
  have hcost : PolyBounded (fun n => cb (B n) 16000 5) :=
    PolyBounded.mono (fun _ => Nat.le_refl _)
      (PolyBounded.scale 16000 (polyBounded_pow hB1 5))
  unfold PUniformQuantum
  refine arr_polyTime_compose hU propBasisEmitter
    (fun n => encodeQuantumCircuit (propBasis (f n)))
    (fun n => cb (B n) 16000 5) hcost ?_
  intro n
  obtain ⟨ρ, p, A', c, hc, he⟩ :=
    propBasisEmitter_spec (f n) (B n) (by dsimp [B]; have := hlen n; omega)
  exact ⟨ρ, p, A', c, hc, he⟩

/-! ## 4. Composed P-Uniformity & Stronger `UniformP` Theorems -/

theorem reduceBasisHT_pUniform (f : QuantumFamily)
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length)) :
    PUniformQuantum (fun n => reduceBasisHT (f n)) := by
  have hU1 : PUniformQuantum (fun n => propBasis (f n)) := propBasis_pUniform f hU hAnc hGates
  have hG1 : PolyBounded (fun n => (propBasis (f n)).gates.length) :=
    PolyBounded.mono (fun n => propBasis_gates_le (f n)) hGates
  have hU2 : PUniformQuantum (fun n => cancelAdjTCircuit (propBasis (f n))) :=
    cancelAdjT_pUniform (fun n => propBasis (f n)) hU1 hAnc hG1
  have hG2 : PolyBounded (fun n => (cancelAdjTCircuit (propBasis (f n))).gates.length) :=
    PolyBounded.mono (fun n => cancelAdjTCircuit_gates_le (propBasis (f n))) hG1
  exact reduceH_pUniform (fun n => cancelAdjTCircuit (propBasis (f n))) hU2 hAnc hG2

theorem normalizeConeBasisHT_pUniform (f : QuantumFamily)
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length)) :
    PUniformQuantum (fun n => normalizeConeBasisHT (f n)) :=
  pruneBackwardCone_pUniform (fun n => reduceBasisHT (f n))
    (reduceBasisHT_pUniform f hU hAnc hGates)
    hAnc
    (PolyBounded.mono (fun n => reduceBasisHT_gates_le (f n)) hGates)

theorem reduceBasisHT_splitLogToffoli_in_uniformP {L : Language} {f : QuantumFamily}
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hDec : DecidesQuantum f L)
    (hSplit : SplitLogToffoli (fun n => reduceBasisHT (f n))) :
    UniformP L :=
  splitLogToffoli_in_uniformP
    (reduceBasisHT_pUniform f hU hAnc hGates)
    hAnc
    (PolyBounded.mono (fun n => reduceBasisHT_gates_le (f n)) hGates)
    (reduceBasisHT_decides hDec)
    hSplit

theorem reduceBasisHT_logH_in_uniformP {L : Language} {f : QuantumFamily}
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hDec : DecidesQuantum f L)
    (hLogH : LogHadamard (fun n => reduceBasisHT (f n))) :
    UniformP L :=
  LogHUniform.simAcceptTMGap (fun n => reduceBasisHT (f n)) L
    (reduceBasisHT_pUniform f hU hAnc hGates)
    hAnc
    (PolyBounded.mono (fun n => reduceBasisHT_gates_le (f n)) hGates)
    (reduceBasisHT_decides hDec)
    hLogH

theorem normalizeConeBasisHT_splitLogToffoli_in_uniformP {L : Language} {f : QuantumFamily}
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hDec : DecidesQuantum f L)
    (hSplit : SplitLogToffoli (fun n => normalizeConeBasisHT (f n))) :
    UniformP L :=
  splitLogToffoli_in_uniformP
    (normalizeConeBasisHT_pUniform f hU hAnc hGates)
    hAnc
    (PolyBounded.mono (fun n => normalizeConeBasisHT_gates_le (f n)) hGates)
    (normalizeConeBasisHT_decides hDec)
    hSplit

theorem normalizeConeBasisHT_logH_in_uniformP {L : Language} {f : QuantumFamily}
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hDec : DecidesQuantum f L)
    (hLogH : LogHadamard (fun n => normalizeConeBasisHT (f n))) :
    UniformP L :=
  LogHUniform.simAcceptTMGap (fun n => normalizeConeBasisHT (f n)) L
    (normalizeConeBasisHT_pUniform f hU hAnc hGates)
    hAnc
    (PolyBounded.mono (fun n => normalizeConeBasisHT_gates_le (f n)) hGates)
    (normalizeConeBasisHT_decides hDec)
    hLogH


/-! ## 5. Strict-Separation Witness (`coneBasisWitnessFamily`) -/

def repeatHX2 {m : Nat} (t : Fin m) : Nat → List (QGate m)
  | 0 => []
  | k + 1 => [.h t, .x t, .h t, .x t] ++ repeatHX2 t k

/-- Explicit P-uniform poly-size witness family separating `normalizeConeBasisHT` from
    `LogHadamard`, `LogToffoli`, `SplitLogToffoli`, `normalizeConeH`, AND
    `normalizeConeHT` simultaneously. -/
def coneBasisWitnessFamily : QuantumFamily := fun n =>
  let a0 : Fin (n + 3) := ⟨0, by omega⟩
  let a1 : Fin (n + 3) := ⟨1, by omega⟩
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  { ancillas := 3
    gates :=
      [.x a0, .x a1] ++
      repeatHT2 a0 a1 a2
        (fun h => by have := congrArg Fin.val h; dsimp [a0, a2] at this; omega)
        (fun h => by have := congrArg Fin.val h; dsimp [a1, a2] at this; omega) (2 * n) ++
      [.x a2]
    output := a2 }

def coneBasisWitnessLang : Language := fun _ => True

private theorem toffoliCount_append_local {m : Nat} (a b : List (QGate m)) :
    toffoliCount (a ++ b) = toffoliCount a + toffoliCount b := by
  induction a with
  | nil => simp [toffoliCount]
  | cons g rest ih => cases g <;> simp [toffoliCount, ih] <;> omega

private theorem toffoliCount_reverse_local {m : Nat} (gs : List (QGate m)) :
    toffoliCount gs.reverse = toffoliCount gs := by
  induction gs with
  | nil => rfl
  | cons g rest ih =>
    rw [List.reverse_cons, toffoliCount_append_local, ih]
    cases g <;> simp [toffoliCount] <;> omega

theorem coneBasisWitnessFamily_counts (n : Nat) :
    hCount (coneBasisWitnessFamily n).gates = 4 * n ∧
    toffoliCount (coneBasisWitnessFamily n).gates = 4 * n ∧
    postHToffoliCount (coneBasisWitnessFamily n) = 4 * n := by
  have h1 : hCount (coneBasisWitnessFamily n).gates = 4 * n := by
    simp only [coneBasisWitnessFamily, hCount_append']
    rw [repeatHT2_hCount]; simp [hCount]; omega
  have h2 : toffoliCount (coneBasisWitnessFamily n).gates = 4 * n := by
    simp only [coneBasisWitnessFamily, toffoliCount_append_local]
    rw [repeatHT2_toffoliCount]; simp [toffoliCount]; omega
  have h3 : postHToffoliCount (coneBasisWitnessFamily n) = 4 * n := by
    cases n with
    | zero => rfl
    | succ k =>
      unfold postHToffoliCount
      have h2k : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      simp only [coneBasisWitnessFamily, h2k, repeatHT2, List.cons_append, List.nil_append,
        splitAtFirstH, toffoliCount, toffoliCount_append_local, repeatHT2_toffoliCount]
      omega
  exact ⟨h1, h2, h3⟩

-- Show elimZeroCtrl, cancelAdjT, reduceH, and pruneBackwardCone leave coneBasisWitnessFamily unchanged (for n ≥ 1)
private theorem elimZeroCtrl_repeatHT2_dirty {m : Nat} (a b c : Fin m) (ha : a ≠ c) (hb : b ≠ c) :
    ∀ (k : Nat) (z : Fin m → Bool), z a = false → z b = false →
      elimZeroCtrl z (repeatHT2 a b c ha hb k ++ [.x c]) = repeatHT2 a b c ha hb k ++ [.x c]
  | 0, z, _, _ => by simp [repeatHT2, elimZeroCtrl]
  | k + 1, z, hza, hzb => by
    have hcl : ∀ (z' : Fin m → Bool) (q : Fin m), q ≠ c → z' q = false → clearMask z' c q = false := by
      intro z' q hqc hzq; simp [clearMask, hqc, hzq]
    have hza1 := hcl z a ha hza
    have hzb1 := hcl z b hb hzb
    have hza2 := hcl _ a ha hza1
    have hzb2 := hcl _ b hb hzb1
    have hza3 := hcl _ a ha hza2
    have hzb3 := hcl _ b hb hzb2
    have hza4 := hcl _ a ha hza3
    have hzb4 := hcl _ b hb hzb3
    have ih := elimZeroCtrl_repeatHT2_dirty a b c ha hb k _ hza4 hzb4
    simp only [repeatHT2, List.cons_append, List.nil_append, elimZeroCtrl, hza1, hzb1, hza3, hzb3,
      Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    exact congrArg (QGate.h c :: QGate.toffoli a b c ha hb :: QGate.h c :: QGate.toffoli a b c ha hb :: ·) ih

private theorem cancelAdjTAux_repeatHT2_tail {m : Nat} (a b c : Fin m) (ha : a ≠ c) (hb : b ≠ c) :
    ∀ (k : Nat) (acc : List (QGate m)),
      (∀ g0, acc.head? = some g0 → sameQGate g0 (.h c) = false) →
      (∀ g0, acc.head? = some g0 → sameQGate g0 (.x c) = false) →
      cancelAdjTAux acc (repeatHT2 a b c ha hb k ++ [.x c]) =
        acc.reverse ++ (repeatHT2 a b c ha hb k ++ [.x c])
  | 0, acc, _, hx => by
    cases acc with
    | nil => simp [repeatHT2, cancelAdjTAux]
    | cons g0 rest =>
      have hne : sameQGate g0 (.x c) = false := hx g0 rfl
      simp [repeatHT2, cancelAdjTAux, hne]
  | k + 1, acc, hh, _ => by
    have ih := cancelAdjTAux_repeatHT2_tail a b c ha hb k
      (.toffoli a b c ha hb :: .h c :: .toffoli a b c ha hb :: .h c :: acc)
      (fun g0 hg0 => by cases hg0; rfl)
      (fun g0 hg0 => by cases hg0; rfl)
    cases acc with
    | nil =>
      simp only [repeatHT2, List.cons_append, List.nil_append, cancelAdjTAux, sameQGate,
        Bool.false_eq_true, ↓reduceIte]
      rw [ih]; simp
    | cons g0 rest =>
      have hne : sameQGate g0 (.h c) = false := hh g0 rfl
      simp only [repeatHT2, List.cons_append, List.nil_append, cancelAdjTAux, hne,
        Bool.false_eq_true, ↓reduceIte]
      simp only [sameQGate, Bool.false_eq_true, ↓reduceIte]
      rw [ih]; simp [List.append_assoc]

private theorem elimHCNOTH_repeatHT2_x {m : Nat} (a b c : Fin m) (ha : a ≠ c) (hb : b ≠ c) :
    ∀ k, elimHCNOTH (repeatHT2 a b c ha hb k ++ [.x c]) = repeatHT2 a b c ha hb k ++ [.x c]
  | 0 => by simp [repeatHT2, elimHCNOTH]
  | 1 => by simp [repeatHT2, elimHCNOTH, matchHCNOTH]
  | k + 2 => by
    have ih := elimHCNOTH_repeatHT2_x a b c ha hb (k + 1)
    simp only [repeatHT2, List.cons_append, List.nil_append] at ih ⊢
    simp only [elimHCNOTH, matchHCNOTH]
    exact congrArg (QGate.h c :: QGate.toffoli a b c ha hb :: QGate.h c :: QGate.toffoli a b c ha hb :: ·) ih

private theorem slideCancelHOut_repeatHT2_x {m : Nat} (a b c : Fin m) (ha : a ≠ c) (hb : b ≠ c) :
    ∀ k, slideCancelHOut c (repeatHT2 a b c ha hb k ++ [.x c]) = repeatHT2 a b c ha hb k ++ [.x c]
  | 0 => by simp [repeatHT2, slideCancelHOut]
  | k + 1 => by
    have ih := slideCancelHOut_repeatHT2_x a b c ha hb k
    have hsp : ∀ rest : List (QGate m),
        splitFirstTouching c (QGate.toffoli a b c ha hb :: rest) =
          some ([], QGate.toffoli a b c ha hb, rest) := fun rest => by
      simp [splitFirstTouching, touchesGate]
    simp only [repeatHT2, List.cons_append, List.nil_append]
    rw [slideCancelHOut, hsp]
    rw [slideCancelHOut]
    rw [slideCancelHOut, hsp]
    rw [slideCancelHOut, ih]

private theorem stripTrailing_repeatHT2_x {m : Nat} (a b c : Fin m) (ha : a ≠ c) (hb : b ≠ c) (k : Nat) :
    stripTrailing c (.x a :: .x b :: (repeatHT2 a b c ha hb k ++ [.x c])) =
      .x a :: .x b :: (repeatHT2 a b c ha hb k ++ [.x c]) := by
  have h1 : (.x a :: .x b :: (repeatHT2 a b c ha hb k ++ [.x c])) =
      ([.x a, .x b] ++ repeatHT2 a b c ha hb k) ++ [.x c] := by simp
  rw [h1]
  simp [stripTrailing, List.reverse_append, dropLeadingNe, QGate.target]

private theorem pruneBackwardConeAux_live_mono' {m : Nat} (c : Fin m) (gs : List (QGate m))
    (live : Fin m → Bool) (hlc : live c = true) :
    (pruneBackwardConeAux gs live).2 c = true := by
  induction gs with
  | nil => exact hlc
  | cons g rest ih =>
    simp only [pruneBackwardConeAux]
    split
    · simp [addTouched, ih]
    · exact ih

private theorem pruneBackwardConeAux_cons_touch' {m : Nat} (c : Fin m) (g : QGate m)
    (rest : List (QGate m)) (live : Fin m → Bool)
    (hlc : live c = true) (ht : gateTouches g c = true) :
    pruneBackwardConeAux (g :: rest) live =
      (g :: (pruneBackwardConeAux rest live).1, addTouched g (pruneBackwardConeAux rest live).2) := by
  have h1 : (pruneBackwardConeAux rest live).2 c = true :=
    pruneBackwardConeAux_live_mono' c rest live hlc
  have htouch : gateTouchesLive g (pruneBackwardConeAux rest live).2 = true := by
    cases g with
    | x t => simp [gateTouches] at ht; subst ht; simp [gateTouchesLive, h1]
    | h t => simp [gateTouches] at ht; subst ht; simp [gateTouchesLive, h1]
    | cnot a t _ =>
      simp [gateTouches] at ht
      rcases ht with rfl | rfl <;> simp [gateTouchesLive, h1]
    | toffoli a b t _ _ =>
      simp [gateTouches] at ht
      rcases ht with (rfl | rfl) | rfl <;> simp [gateTouchesLive, h1]
  simp only [pruneBackwardConeAux, htouch, ↓reduceIte]

private theorem pruneBackwardConeAux_repeatHT2_x {m : Nat} (a b c : Fin m) (ha : a ≠ c) (hb : b ≠ c) :
    ∀ (k : Nat) (live : Fin m → Bool), live c = true →
      (pruneBackwardConeAux (repeatHT2 a b c ha hb (k + 1) ++ [.x c]) live).1 =
        repeatHT2 a b c ha hb (k + 1) ++ [.x c] ∧
      (pruneBackwardConeAux (repeatHT2 a b c ha hb (k + 1) ++ [.x c]) live).2 a = true ∧
      (pruneBackwardConeAux (repeatHT2 a b c ha hb (k + 1) ++ [.x c]) live).2 b = true
  | 0, live, hc => by
    simp only [repeatHT2, List.cons_append, List.nil_append]
    rw [pruneBackwardConeAux_cons_touch' c _ _ live hc (by simp [gateTouches]),
        pruneBackwardConeAux_cons_touch' c _ _ live hc (by simp [gateTouches]),
        pruneBackwardConeAux_cons_touch' c _ _ live hc (by simp [gateTouches]),
        pruneBackwardConeAux_cons_touch' c _ _ live hc (by simp [gateTouches]),
        pruneBackwardConeAux_cons_touch' c _ _ live hc (by simp [gateTouches])]
    simp [pruneBackwardConeAux, addTouched, gateTouches]
  | k + 1, live, hc => by
    have ih := pruneBackwardConeAux_repeatHT2_x a b c ha hb k live hc
    have hstep : repeatHT2 a b c ha hb (k + 1 + 1) ++ [.x c] =
        .h c :: .toffoli a b c ha hb :: .h c :: .toffoli a b c ha hb ::
          (repeatHT2 a b c ha hb (k + 1) ++ [.x c]) := rfl
    rw [hstep]
    rw [pruneBackwardConeAux_cons_touch' c _ _ live hc (by simp [gateTouches]),
        pruneBackwardConeAux_cons_touch' c _ _ live hc (by simp [gateTouches]),
        pruneBackwardConeAux_cons_touch' c _ _ live hc (by simp [gateTouches]),
        pruneBackwardConeAux_cons_touch' c _ _ live hc (by simp [gateTouches])]
    refine ⟨by simp [ih.1], by simp [addTouched, gateTouches], by simp [addTouched, gateTouches]⟩

theorem normalizeConeH_coneBasisWitnessFamily_succ (k : Nat) :
    normalizeConeH (coneBasisWitnessFamily (k + 1)) = coneBasisWitnessFamily (k + 1) := by
  let a0 : Fin (k + 1 + 3) := ⟨0, by omega⟩
  let a1 : Fin (k + 1 + 3) := ⟨1, by omega⟩
  let a2 : Fin (k + 1 + 3) := ⟨2, by omega⟩
  have h02 : a0 ≠ a2 := by simp [a0, a2, Fin.ext_iff]
  have h12 : a1 ≠ a2 := by simp [a1, a2, Fin.ext_iff]
  have h2k : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
  show { ancillas := 3
         gates := (pruneBackwardConeAux (stripTrailing a2
           (slideCancelHOut a2 (elimHCNOTH (.x a0 :: .x a1 :: (repeatHT2 a0 a1 a2 h02 h12 (2 * (k + 1)) ++ [.x a2])))))
           (fun q => decide (q = a2))).1
         output := a2 } = coneBasisWitnessFamily (k + 1)
  have he : elimHCNOTH (.x a0 :: .x a1 :: (repeatHT2 a0 a1 a2 h02 h12 (2 * (k + 1)) ++ [.x a2])) =
      .x a0 :: .x a1 :: (repeatHT2 a0 a1 a2 h02 h12 (2 * (k + 1)) ++ [.x a2]) := by
    rw [h2k]
    change elimHCNOTH (.x a0 :: .x a1 :: .h a2 :: .toffoli a0 a1 a2 h02 h12 ::
        .h a2 :: .toffoli a0 a1 a2 h02 h12 :: (repeatHT2 a0 a1 a2 h02 h12 (2 * k + 1) ++ [.x a2])) = _
    rw [elimHCNOTH]; simp only [matchHCNOTH]
    rw [elimHCNOTH]; simp only [matchHCNOTH]
    exact congrArg (QGate.x a0 :: QGate.x a1 :: ·)
      (elimHCNOTH_repeatHT2_x a0 a1 a2 h02 h12 ((2 * k + 1) + 1))
  have hsl : slideCancelHOut a2 (.x a0 :: .x a1 :: (repeatHT2 a0 a1 a2 h02 h12 (2 * (k + 1)) ++ [.x a2])) =
      .x a0 :: .x a1 :: (repeatHT2 a0 a1 a2 h02 h12 (2 * (k + 1)) ++ [.x a2]) := by
    rw [slideCancelHOut, slideCancelHOut, slideCancelHOut_repeatHT2_x a0 a1 a2 h02 h12 (2 * (k + 1))]
  rw [he, hsl, stripTrailing_repeatHT2_x]
  have hpr := pruneBackwardConeAux_repeatHT2_x a0 a1 a2 h02 h12 (2 * k + 1)
    (fun q => decide (q = a2)) (by simp)
  have hstep1 : pruneBackwardConeAux (.x a1 :: (repeatHT2 a0 a1 a2 h02 h12 ((2 * k + 1) + 1) ++ [.x a2]))
      (fun q => decide (q = a2)) =
      (.x a1 :: (repeatHT2 a0 a1 a2 h02 h12 ((2 * k + 1) + 1) ++ [.x a2]),
       addTouched (.x a1) (pruneBackwardConeAux (repeatHT2 a0 a1 a2 h02 h12 ((2 * k + 1) + 1) ++ [.x a2])
         (fun q => decide (q = a2))).2) := by
    simp only [pruneBackwardConeAux, gateTouchesLive, hpr.2.2, ↓reduceIte, hpr.1]
  have htouch0 : gateTouchesLive (.x a0)
      (addTouched (.x a1) (pruneBackwardConeAux (repeatHT2 a0 a1 a2 h02 h12 ((2 * k + 1) + 1) ++ [.x a2])
        (fun q => decide (q = a2))).2) = true := by
    simp [gateTouchesLive, addTouched, hpr.2.1]
  have hstep0 : (pruneBackwardConeAux (.x a0 :: .x a1 :: (repeatHT2 a0 a1 a2 h02 h12 ((2 * k + 1) + 1) ++ [.x a2]))
      (fun q => decide (q = a2))).1 =
      .x a0 :: .x a1 :: (repeatHT2 a0 a1 a2 h02 h12 ((2 * k + 1) + 1) ++ [.x a2]) := by
    rw [pruneBackwardConeAux, hstep1]
    simp only [htouch0, ↓reduceIte]
  rw [h2k, hstep0]
  simp [coneBasisWitnessFamily, a0, a1, a2, h2k]

theorem normalizeConeHT_coneBasisWitnessFamily_succ (k : Nat) :
    normalizeConeHT (coneBasisWitnessFamily (k + 1)) = coneBasisWitnessFamily (k + 1) := by
  let a0 : Fin (k + 1 + 3) := ⟨0, by omega⟩
  let a1 : Fin (k + 1 + 3) := ⟨1, by omega⟩
  let a2 : Fin (k + 1 + 3) := ⟨2, by omega⟩
  have h02 : a0 ≠ a2 := by simp [a0, a2, Fin.ext_iff]
  have h12 : a1 ≠ a2 := by simp [a1, a2, Fin.ext_iff]
  have h01 : a0 ≠ a1 := by simp [a0, a1, Fin.ext_iff]
  have hElim : elimZeroCtrl (initZeroMask (k + 1) (coneBasisWitnessFamily (k + 1)).ancillas)
      (coneBasisWitnessFamily (k + 1)).gates =
      (coneBasisWitnessFamily (k + 1)).gates := by
    show elimZeroCtrl (initZeroMask (k + 1) 3)
        (.x a0 :: .x a1 :: (repeatHT2 a0 a1 a2 h02 h12 (2 * (k + 1)) ++ [.x a2])) =
        .x a0 :: .x a1 :: (repeatHT2 a0 a1 a2 h02 h12 (2 * (k + 1)) ++ [.x a2])
    simp only [elimZeroCtrl]
    have hza : clearMask (clearMask (initZeroMask (k + 1) 3) a0) a1 a0 = false := by
      simp [clearMask, h01]
    have hzb : clearMask (clearMask (initZeroMask (k + 1) 3) a0) a1 a1 = false := by
      simp [clearMask]
    rw [elimZeroCtrl_repeatHT2_dirty a0 a1 a2 h02 h12 (2 * (k + 1)) _ hza hzb]
  have hCancel : cancelAdjT (coneBasisWitnessFamily (k + 1)).gates =
      (coneBasisWitnessFamily (k + 1)).gates := by
    show cancelAdjTAux [] (.x a0 :: .x a1 :: (repeatHT2 a0 a1 a2 h02 h12 (2 * (k + 1)) ++ [.x a2])) =
        .x a0 :: .x a1 :: (repeatHT2 a0 a1 a2 h02 h12 (2 * (k + 1)) ++ [.x a2])
    have h01f : sameQGate (.x a0) (.x a1) = false := by simp [sameQGate, h01]
    simp only [cancelAdjTAux, h01f, Bool.false_eq_true, ↓reduceIte]
    rw [cancelAdjTAux_repeatHT2_tail a0 a1 a2 h02 h12 (2 * (k + 1)) [.x a1, .x a0]
      (fun g0 hg0 => by cases hg0; rfl)
      (fun g0 hg0 => by cases hg0; simp [sameQGate, h12])]
    simp
  have hRedHT : reduceHT (coneBasisWitnessFamily (k + 1)) = reduceH (coneBasisWitnessFamily (k + 1)) := by
    unfold reduceHT
    rw [hElim, hCancel]
  unfold normalizeConeHT
  rw [hRedHT]
  exact normalizeConeH_coneBasisWitnessFamily_succ k

-- Show propBasis turns coneBasisWitnessFamily n into a Toffoli-free circuit
private theorem propBasisGates_repeatHT2_oneOne {m : Nat} (a b c : Fin m) (ha : a ≠ c) (hb : b ≠ c) :
    ∀ (k : Nat) (s : Fin m → WireState), s a = .one → s b = .one →
      propBasisGates s (repeatHT2 a b c ha hb k ++ [.x c]) = repeatHX2 c k ++ [.x c]
  | 0, s, _, _ => by simp [repeatHT2, repeatHX2, propBasisGates]
  | k + 1, s, hsa, hsb => by
    have hdir : ∀ (s' : Fin m → WireState) (q : Fin m), q ≠ c → s' q = .one → dirtyState s' c q = .one := by
      intro s' q hqc hsq; simp [dirtyState, updState, hqc, hsq]
    have hflp : ∀ (s' : Fin m → WireState) (q : Fin m), q ≠ c → s' q = .one → flipState s' c q = .one := by
      intro s' q hqc hsq; simp [flipState, updState, hqc, hsq]
    have hsa1 := hdir s a ha hsa
    have hsb1 := hdir s b hb hsb
    have hsa2 := hflp _ a ha hsa1
    have hsb2 := hflp _ b hb hsb1
    have hsa3 := hdir _ a ha hsa2
    have hsb3 := hdir _ b hb hsb2
    have hsa4 := hflp _ a ha hsa3
    have hsb4 := hflp _ b hb hsb3
    have ih := propBasisGates_repeatHT2_oneOne a b c ha hb k _ hsa4 hsb4
    simp only [repeatHT2, repeatHX2, List.cons_append, List.nil_append, propBasisGates,
      hsa1, hsb1, hsa3, hsb3]
    exact congrArg (QGate.h c :: QGate.x c :: QGate.h c :: QGate.x c :: ·) ih

theorem propBasis_coneBasisWitnessFamily (n : Nat) :
    propBasisGates (initBasisMask n 3) (coneBasisWitnessFamily n).gates =
      [.x ⟨0, by omega⟩, .x ⟨1, by omega⟩] ++ repeatHX2 ⟨2, by omega⟩ (2 * n) ++ [.x ⟨2, by omega⟩] := by
  let a0 : Fin (n + 3) := ⟨0, by omega⟩
  let a1 : Fin (n + 3) := ⟨1, by omega⟩
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  have h01 : a0 ≠ a1 := by simp [a0, a1, Fin.ext_iff]
  have h02 : a0 ≠ a2 := by simp [a0, a2, Fin.ext_iff]
  have h12 : a1 ≠ a2 := by simp [a1, a2, Fin.ext_iff]
  show propBasisGates (initBasisMask n 3)
      (.x a0 :: .x a1 :: (repeatHT2 a0 a1 a2 h02 h12 (2 * n) ++ [.x a2])) =
      .x a0 :: .x a1 :: (repeatHX2 a2 (2 * n) ++ [.x a2])
  simp only [propBasisGates]
  have hsa0 : flipState (initBasisMask n 3) a0 a0 = .one := by
    simp [flipState, updState, initBasisMask, a0, WireState.flip]
  have hsb0 : flipState (initBasisMask n 3) a0 a1 = .zero := by
    show (if a1 = a0 then (initBasisMask n 3 a0).flip else initBasisMask n 3 a1) = .zero
    simp only [h01.symm, ↓reduceIte, initBasisMask, a1]; rfl
  have hsa : flipState (flipState (initBasisMask n 3) a0) a1 a0 = .one := by
    show (if a0 = a1 then (flipState (initBasisMask n 3) a0 a0).flip else flipState (initBasisMask n 3) a0 a0) = .one
    simp only [h01, ↓reduceIte, hsa0]
  have hsb : flipState (flipState (initBasisMask n 3) a0) a1 a1 = .one := by
    show (if a1 = a1 then (flipState (initBasisMask n 3) a0 a1).flip else flipState (initBasisMask n 3) a0 a1) = .one
    simp only [↓reduceIte, hsb0, WireState.flip]
  rw [propBasisGates_repeatHT2_oneOne a0 a1 a2 h02 h12 (2 * n) _ hsa hsb]

private theorem repeatHX2_toffoliCount {m : Nat} (t : Fin m) :
    ∀ k, toffoliCount (repeatHX2 t k) = 0
  | 0 => rfl
  | k + 1 => by simp [repeatHX2, toffoliCount, repeatHX2_toffoliCount t k]

private theorem toffoliCount_cancelAdjTAux_zero {m : Nat} (acc gs : List (QGate m))
    (ha : toffoliCount acc = 0) (hg : toffoliCount gs = 0) :
    toffoliCount (cancelAdjTAux acc gs) = 0 := by
  induction gs generalizing acc with
  | nil =>
    simp only [cancelAdjTAux]
    rw [toffoliCount_reverse_local]; exact ha
  | cons g rest ih =>
    have hg0 : toffoliCount [g] = 0 ∧ toffoliCount rest = 0 := by
      cases g <;> simp [toffoliCount] at hg ⊢ <;> omega
    cases acc with
    | nil => exact ih [g] hg0.1 hg0.2
    | cons a acc' =>
      have ha0 : toffoliCount [a] = 0 ∧ toffoliCount acc' = 0 := by
        cases a <;> simp [toffoliCount] at ha ⊢ <;> omega
      unfold cancelAdjTAux
      split
      · exact ih acc' ha0.2 hg0.2
      · exact ih (g :: a :: acc') (by
          rw [show g :: a :: acc' = [g] ++ ([a] ++ acc') from rfl,
              toffoliCount_append_local, toffoliCount_append_local, hg0.1, ha0.1, ha0.2]) hg0.2

private theorem toffoliCount_matchHCNOTH_zero {m : Nat} (g1 g2 g3 g4 g5 g' : QGate m)
    (hm : matchHCNOTH g1 g2 g3 g4 g5 = some g') : toffoliCount [g'] = 0 := by
  cases g1 <;> cases g2 <;> cases g3 <;> cases g4 <;> cases g5 <;> simp [matchHCNOTH] at hm
  rcases hm with ⟨_, rfl⟩; rfl

private theorem toffoliCount_elimHCNOTH_zero {m : Nat} :
    ∀ (gs : List (QGate m)), toffoliCount gs = 0 → toffoliCount (elimHCNOTH gs) = 0
  | [] => fun _ => by simp [elimHCNOTH, toffoliCount]
  | [g] => fun h => by simpa [elimHCNOTH] using h
  | [g1, g2] => fun h => by simpa [elimHCNOTH] using h
  | [g1, g2, g3] => fun h => by simpa [elimHCNOTH] using h
  | [g1, g2, g3, g4] => fun h => by simpa [elimHCNOTH] using h
  | g1 :: g2 :: g3 :: g4 :: g5 :: rest => fun h => by
    have hsplit : toffoliCount [g1] = 0 ∧ toffoliCount [g2] = 0 ∧ toffoliCount [g3] = 0 ∧
        toffoliCount [g4] = 0 ∧ toffoliCount [g5] = 0 ∧ toffoliCount rest = 0 := by
      rw [show g1 :: g2 :: g3 :: g4 :: g5 :: rest =
            [g1] ++ ([g2] ++ ([g3] ++ ([g4] ++ ([g5] ++ rest)))) from rfl,
          toffoliCount_append_local, toffoliCount_append_local, toffoliCount_append_local,
          toffoliCount_append_local, toffoliCount_append_local] at h
      omega
    rw [elimHCNOTH]
    cases hm : matchHCNOTH g1 g2 g3 g4 g5 with
    | some g' =>
      dsimp only
      have hg' := toffoliCount_matchHCNOTH_zero g1 g2 g3 g4 g5 g' hm
      have hrest := toffoliCount_elimHCNOTH_zero rest hsplit.2.2.2.2.2
      rw [show g' :: elimHCNOTH rest = [g'] ++ elimHCNOTH rest from rfl,
          toffoliCount_append_local, hg', hrest]
    | none =>
      dsimp only
      have htail := toffoliCount_elimHCNOTH_zero (g2 :: g3 :: g4 :: g5 :: rest) (by
        rw [show g2 :: g3 :: g4 :: g5 :: rest = [g2] ++ ([g3] ++ ([g4] ++ ([g5] ++ rest))) from rfl,
            toffoliCount_append_local, toffoliCount_append_local, toffoliCount_append_local,
            toffoliCount_append_local, hsplit.2.1, hsplit.2.2.1, hsplit.2.2.2.1, hsplit.2.2.2.2.1,
            hsplit.2.2.2.2.2])
      rw [show g1 :: elimHCNOTH (g2 :: g3 :: g4 :: g5 :: rest) =
            [g1] ++ elimHCNOTH (g2 :: g3 :: g4 :: g5 :: rest) from rfl,
          toffoliCount_append_local, hsplit.1, htail]
termination_by gs => gs.length

private theorem splitFirstTouching_eq {m : Nat} (q : Fin m) :
    ∀ (gs : List (QGate m)) (pre : List (QGate m)) (g : QGate m) (suf : List (QGate m)),
      splitFirstTouching q gs = some (pre, g, suf) → gs = pre ++ g :: suf
  | [], _, _, _, h => by simp [splitFirstTouching] at h
  | x :: xs, pre, g, suf, h => by
    unfold splitFirstTouching at h
    split at h
    · cases h; rfl
    · cases hsp : splitFirstTouching q xs with
      | none => simp [hsp] at h
      | some triple =>
        rcases triple with ⟨p', g', s'⟩
        simp [hsp] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        have ih := splitFirstTouching_eq q xs p' g' s' hsp
        simp [ih]

private theorem toffoliCount_slideCancelHOut_zero {m : Nat} (out : Fin m) :
    ∀ (n : Nat) (gs : List (QGate m)), gs.length ≤ n → toffoliCount gs = 0 →
      toffoliCount (slideCancelHOut out gs) = 0
  | 0, gs, hlen, _ => by
    cases gs with
    | nil => simp [slideCancelHOut, toffoliCount]
    | cons _ _ => simp at hlen
  | n + 1, [], _, _ => by simp [slideCancelHOut, toffoliCount]
  | n + 1, g :: rest, hlen, h0 => by
    have hgs : toffoliCount [g] = 0 ∧ toffoliCount rest = 0 := by
      cases g <;> simp [toffoliCount] at h0 ⊢ <;> omega
    cases g with
    | x t =>
      rw [slideCancelHOut]; simp only [toffoliCount]
      exact toffoliCount_slideCancelHOut_zero out n rest (by simp at hlen; omega) hgs.2
    | cnot c t h =>
      rw [slideCancelHOut]; simp only [toffoliCount]
      exact toffoliCount_slideCancelHOut_zero out n rest (by simp at hlen; omega) hgs.2
    | toffoli a b t ha hb => simp [toffoliCount] at hgs
    | h q =>
      rw [slideCancelHOut]
      cases hsp : splitFirstTouching q rest with
      | none =>
        dsimp only
        split
        · simp only [toffoliCount]
          exact toffoliCount_slideCancelHOut_zero out n rest (by simp at hlen; omega) hgs.2
        · exact toffoliCount_slideCancelHOut_zero out n rest (by simp at hlen; omega) hgs.2
      | some triple =>
        rcases triple with ⟨pre, g', suf⟩
        have heq := splitFirstTouching_eq q rest pre g' suf hsp
        cases g' with
        | h q' =>
          have h0ps : toffoliCount (pre ++ suf) = 0 := by
            rw [heq, toffoliCount_append_local] at hgs
            have : toffoliCount (QGate.h q' :: suf) = toffoliCount suf := rfl
            rw [toffoliCount_append_local]; omega
          have hlenps : (pre ++ suf).length ≤ n := by
            have := congrArg List.length heq; simp at hlen this ⊢; omega
          exact toffoliCount_slideCancelHOut_zero out n (pre ++ suf) hlenps h0ps
        | x _ =>
          simp only [toffoliCount]
          exact toffoliCount_slideCancelHOut_zero out n rest (by simp at hlen; omega) hgs.2
        | cnot _ _ _ =>
          simp only [toffoliCount]
          exact toffoliCount_slideCancelHOut_zero out n rest (by simp at hlen; omega) hgs.2
        | toffoli _ _ _ _ _ =>
          simp only [toffoliCount]
          exact toffoliCount_slideCancelHOut_zero out n rest (by simp at hlen; omega) hgs.2

private theorem toffoliCount_dropLeadingNe_zero {m : Nat} (out : Fin m) :
    ∀ (gs : List (QGate m)), toffoliCount gs = 0 → toffoliCount (dropLeadingNe out gs) = 0
  | [] => fun _ => rfl
  | g :: rest => fun h => by
    have hgs : toffoliCount [g] = 0 ∧ toffoliCount rest = 0 := by
      cases g <;> simp [toffoliCount] at h ⊢ <;> omega
    unfold dropLeadingNe
    split
    · exact h
    · exact toffoliCount_dropLeadingNe_zero out rest hgs.2

private theorem toffoliCount_stripTrailing_zero {m : Nat} (out : Fin m) (gs : List (QGate m))
    (h : toffoliCount gs = 0) : toffoliCount (stripTrailing out gs) = 0 := by
  unfold stripTrailing
  rw [toffoliCount_reverse_local]
  exact toffoliCount_dropLeadingNe_zero out gs.reverse (by rw [toffoliCount_reverse_local]; exact h)

theorem normalizeConeBasisHT_coneBasisWitnessFamily_postHToffoli (n : Nat) :
    postHToffoliCount (normalizeConeBasisHT (coneBasisWitnessFamily n)) = 0 := by
  have h1 : toffoliCount (propBasis (coneBasisWitnessFamily n)).gates = 0 := by
    change toffoliCount (propBasisGates (initBasisMask n 3) (coneBasisWitnessFamily n).gates) = 0
    rw [propBasis_coneBasisWitnessFamily n, toffoliCount_append_local, toffoliCount_append_local,
        repeatHX2_toffoliCount]
    rfl
  have h2 : toffoliCount (cancelAdjT (propBasis (coneBasisWitnessFamily n)).gates) = 0 :=
    toffoliCount_cancelAdjTAux_zero [] _ rfl h1
  have h3 : toffoliCount (reduceBasisHT (coneBasisWitnessFamily n)).gates = 0 := by
    unfold reduceBasisHT reduceH
    exact toffoliCount_stripTrailing_zero _ _
      (toffoliCount_slideCancelHOut_zero _ _ _ (Nat.le_refl _)
        (toffoliCount_elimHCNOTH_zero _ h2))
  have h4 : toffoliCount (normalizeConeBasisHT (coneBasisWitnessFamily n)).gates = 0 := by
    have hle := pruneBackwardCone_toffoliCount_le (reduceBasisHT (coneBasisWitnessFamily n))
    unfold normalizeConeBasisHT; omega
  have h5 := postHToffoliCount_le_toffoliCount (normalizeConeBasisHT (coneBasisWitnessFamily n))
  omega

private theorem bits_get_set_eq {m : Nat} (bs : Bits m) (i : Fin m) (b : Bool) :
    (bs.set i b).get i = b := by
  induction bs with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact ih j

-- Exact 1-qubit semantics: (H; X)^4 multiplies every amplitude by (-4) and adds 4 Hadamards
private theorem evalQGates_hx4 {m : Nat} (t : Fin m) (st : QState m) :
    evalQGates [.h t, .x t, .h t, .x t, .h t, .x t, .h t, .x t] st =
      ⟨fun bs => (-4) * st.amp bs, st.hadamards + 4⟩ := by
  cases st with
  | mk amp had =>
    simp only [evalQGates, List.foldl_cons, List.foldl_nil, applyQGate]
    congr 1
    funext bs
    have hft : (bs.flip t).get t = !bs.get t := by simp [LHC.Bits.get_flip]
    have hsf0 : (bs.flip t).set t false = bs.set t false :=
      Bits.ext (fun i => by
        by_cases h : i = t
        · subst h; simp [bits_get_set_eq]
        · simp [Bits.get_set_ne _ (fun e => h e.symm), LHC.Bits.get_flip, h])
    have hsf1 : (bs.flip t).set t true = bs.set t true :=
      Bits.ext (fun i => by
        by_cases h : i = t
        · subst h; simp [bits_get_set_eq]
        · simp [Bits.get_set_ne _ (fun e => h e.symm), LHC.Bits.get_flip, h])
    have hs0f : (bs.set t false).flip t = bs.set t true :=
      Bits.ext (fun i => by
        by_cases h : i = t
        · subst h; simp [LHC.Bits.get_flip, bits_get_set_eq]
        · simp [LHC.Bits.get_flip, Bits.get_set_ne _ (fun e => h e.symm), h])
    have hs1f : (bs.set t true).flip t = bs.set t false :=
      Bits.ext (fun i => by
        by_cases h : i = t
        · subst h; simp [LHC.Bits.get_flip, bits_get_set_eq]
        · simp [LHC.Bits.get_flip, Bits.get_set_ne _ (fun e => h e.symm), h])
    have hs00 : (bs.set t false).set t false = bs.set t false :=
      Bits.ext (fun i => by
        by_cases h : i = t
        · subst h; simp [bits_get_set_eq]
        · simp [Bits.get_set_ne _ (fun e => h e.symm)])
    have hs01 : (bs.set t false).set t true = bs.set t true :=
      Bits.ext (fun i => by
        by_cases h : i = t
        · subst h; simp [bits_get_set_eq]
        · simp [Bits.get_set_ne _ (fun e => h e.symm)])
    have hs10 : (bs.set t true).set t false = bs.set t false :=
      Bits.ext (fun i => by
        by_cases h : i = t
        · subst h; simp [bits_get_set_eq]
        · simp [Bits.get_set_ne _ (fun e => h e.symm)])
    have hs11 : (bs.set t true).set t true = bs.set t true :=
      Bits.ext (fun i => by
        by_cases h : i = t
        · subst h; simp [bits_get_set_eq]
        · simp [Bits.get_set_ne _ (fun e => h e.symm)])
    have hset_self : ∀ b : Bool, bs.get t = b → bs.set t b = bs := fun b hb =>
      Bits.ext (fun i => by
        by_cases h : i = t
        · subst h; simp [bits_get_set_eq, hb]
        · simp [Bits.get_set_ne _ (fun e => h e.symm)])
    cases hbt : bs.get t
    · have hbs := hset_self false hbt
      simp [hft, hbt, hsf0, hsf1, hs1f, hbs]
      omega
    · have hbs := hset_self true hbt
      simp [hft, hbt, hsf0, hsf1, hs0f, hbs]
      omega

private theorem evalQGates_repeatHX2_even {m : Nat} (t : Fin m) :
    ∀ (k : Nat) (st : QState m),
      evalQGates (repeatHX2 t (2 * k)) st =
        ⟨fun bs => (-4 : Int) ^ k * st.amp bs, st.hadamards + 4 * k⟩
  | 0, st => by cases st; simp [repeatHX2, evalQGates]
  | k + 1, st => by
    have h2k : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2k]
    have hsplit : repeatHX2 t ((2 * k + 1) + 1) =
        [.h t, .x t, .h t, .x t, .h t, .x t, .h t, .x t] ++ repeatHX2 t (2 * k) := by
      simp [repeatHX2]
    rw [hsplit, evalQGates, List.foldl_append]
    change evalQGates (repeatHX2 t (2 * k)) (evalQGates [.h t, .x t, .h t, .x t, .h t, .x t, .h t, .x t] st) = _
    rw [evalQGates_hx4 t st, evalQGates_repeatHX2_even t k]
    cases st with
    | mk amp had =>
      simp only [QState.mk.injEq]
      refine ⟨?_, by omega⟩
      funext bs; rw [Int.pow_succ, Int.mul_assoc]

private theorem sumOver_scale {m : Nat} (c : Nat) (f : Bits m → Nat) :
    sumOver m (fun bs => c * f bs) = c * sumOver m f := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [sumOver, ih, Nat.mul_add]

private theorem sumOver_indicator {m : Nat} (s0 : Bits m) (p : Bits m → Bool) :
    sumOver m (fun bs => if p bs then (if bs = s0 then 1 else 0) else 0) =
      if p s0 then 1 else 0 := by
  induction m with
  | zero =>
    cases s0; simp [sumOver]
  | succ m ih =>
    cases s0 with
    | cons b0 r0 =>
      simp only [sumOver]
      cases b0
      · have h1 := ih r0 (fun bs => p (.cons false bs))
        have h2 : sumOver m (fun bs => if p (.cons true bs) then
            (if Bits.cons true bs = Bits.cons false r0 then 1 else 0) else 0) = 0 := by
          have : ∀ bs : Bits m, (if p (.cons true bs) then
              (if Bits.cons true bs = Bits.cons false r0 then 1 else 0) else 0) = 0 := by
            intro bs; split <;> simp
          rw [sumOver_congr this]; exact sumOver_zero
        have h1' : sumOver m (fun bs => if p (.cons false bs) then
            (if Bits.cons false bs = Bits.cons false r0 then 1 else 0) else 0) =
            if p (.cons false r0) then 1 else 0 := by
          simpa using h1
        rw [h1', h2, Nat.add_zero]
      · have h1 : sumOver m (fun bs => if p (.cons false bs) then
            (if Bits.cons false bs = Bits.cons true r0 then 1 else 0) else 0) = 0 := by
          have : ∀ bs : Bits m, (if p (.cons false bs) then
              (if Bits.cons false bs = Bits.cons true r0 then 1 else 0) else 0) = 0 := by
            intro bs; split <;> simp
          rw [sumOver_congr this]; exact sumOver_zero
        have h2 := ih r0 (fun bs => p (.cons true bs))
        have h2' : sumOver m (fun bs => if p (.cons true bs) then
            (if Bits.cons true bs = Bits.cons true r0 then 1 else 0) else 0) =
            if p (.cons true r0) then 1 else 0 := by
          simpa using h2
        rw [h1, h2', Nat.zero_add]

private theorem int_pow_neg4_natAbs_sq (k : Nat) :
    (((-4 : Int) ^ k).natAbs) ^ 2 = 2 ^ (4 * k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Int.pow_succ, Int.natAbs_mul, show (-4 : Int).natAbs = 4 from rfl, Nat.mul_pow, ih,
        show 4 ^ 2 = 2 ^ 4 from rfl, ← Nat.pow_add, show 4 * k + 4 = 4 * (k + 1) by omega]

theorem coneBasisWitnessFamily_decides :
    DecidesQuantum coneBasisWitnessFamily coneBasisWitnessLang := by
  intro x
  constructor
  · intro _
    let n := x.length
    let a0 : Fin (n + 3) := ⟨0, by omega⟩
    let a1 : Fin (n + 3) := ⟨1, by omega⟩
    let a2 : Fin (n + 3) := ⟨2, by omega⟩
    have hrun : runQuantum (coneBasisWitnessFamily n) (Bits.ofList x) =
        runQuantum (propBasis (coneBasisWitnessFamily n)) (Bits.ofList x) :=
      (propBasis_runQuantum (coneBasisWitnessFamily n) (Bits.ofList x)).symm
    change accepts (runQuantum (coneBasisWitnessFamily n) (Bits.ofList x)) a2
    rw [hrun]
    have hgs : (propBasis (coneBasisWitnessFamily n)).gates =
        [.x a0, .x a1] ++ repeatHX2 a2 (2 * n) ++ [.x a2] :=
      propBasis_coneBasisWitnessFamily n
    have heval : runQuantum (propBasis (coneBasisWitnessFamily n)) (Bits.ofList x) =
        applyQGate (.x a2) (evalQGates (repeatHX2 a2 (2 * n))
          (applyQGate (.x a1) (applyQGate (.x a0) (basisState ((Bits.ofList x).padZeros 3))))) := by
      show evalQGates (propBasis (coneBasisWitnessFamily n)).gates (basisState ((Bits.ofList x).padZeros 3)) = _
      rw [hgs]
      change evalQGates (([QGate.x a0, QGate.x a1] ++ repeatHX2 a2 (2 * n)) ++ [QGate.x a2])
        (basisState ((Bits.ofList x).padZeros 3)) = _
      rw [evalQGates_append, evalQGates_append]
      rfl
    rw [heval]
    let st0 := applyQGate (.x a1) (applyQGate (.x a0) (basisState ((Bits.ofList x).padZeros 3)))
    change accepts (applyQGate (.x a2) (evalQGates (repeatHX2 a2 (2 * n)) st0)) a2
    rw [evalQGates_repeatHX2_even a2 n st0]
    let s0 : Bits (n + 3) := (((Bits.ofList x).padZeros 3).flip a0).flip a1
    have hst0 : st0 = basisState s0 := by
      simp only [st0, s0, applyQGate, basisState]
      congr 1; funext bs
      by_cases h : bs = (((Bits.ofList x).padZeros 3).flip a0).flip a1
      · subst h; simp [Bits.flip_flip]
      · have hne : (bs.flip a1).flip a0 ≠ (Bits.ofList x).padZeros 3 := by
          intro heq; apply h
          have := congrArg (fun u => (u.flip a0).flip a1) heq
          simpa [Bits.flip_flip] using this
        simp [h, hne]
    rw [hst0]
    let s1 : Bits (n + 3) := s0.flip a2
    have hfinal : applyQGate (.x a2) ⟨fun bs => (-4 : Int) ^ n * (basisState s0).amp bs, (basisState s0).hadamards + 4 * n⟩ =
        ⟨fun bs => (-4 : Int) ^ n * (basisState s1).amp bs, 4 * n⟩ := by
      simp only [applyQGate, basisState, Nat.zero_add]
      congr 1; funext bs
      by_cases h : bs = s0.flip a2
      · subst h; simp [s1, Bits.flip_flip]
      · have hne : bs.flip a2 ≠ s0 := by
          intro heq; apply h
          have := congrArg (fun u => u.flip a2) heq
          simpa [Bits.flip_flip] using this
        simp [s1, h, hne]
    rw [hfinal]
    unfold accepts acceptWeight
    have hs1get : s1.get a2 = true := by
      have h02 : a2 ≠ a0 := by simp [a0, a2, Fin.ext_iff]
      have h12 : a2 ≠ a1 := by simp [a1, a2, Fin.ext_iff]
      have hp : ((Bits.ofList x).padZeros 3).get a2 = false := by
        rw [LHC.Bits.get_padZeros (Bits.ofList x) 3 2 (by omega)]; simp
      simp [s1, s0, LHC.Bits.get_flip, h02, h12, hp]
    have hterm : ∀ bs : Bits (n + 3),
        (if bs.get a2 then ((-4 : Int) ^ n * (basisState s1).amp bs).natAbs ^ 2 else 0) =
        (((-4 : Int) ^ n).natAbs ^ 2) * (if bs.get a2 then (if bs = s1 then 1 else 0) else 0) := by
      intro bs
      cases bs.get a2
      · simp
      · by_cases h : bs = s1
        · subst h; simp [basisState]
        · simp [basisState, h]
    rw [sumOver_congr hterm, sumOver_scale, sumOver_indicator s1 (fun bs => bs.get a2)]
    simp only [hs1get, ↓reduceIte, Nat.mul_one, int_pow_neg4_natAbs_sq]
    omega
  · intro h; exact False.elim (h trivial)

theorem coneBasisWitnessFamily_anc_poly :
    PolyBounded (fun n => (coneBasisWitnessFamily n).ancillas) :=
  PolyBounded.const 3

theorem coneBasisWitnessFamily_gates_poly :
    PolyBounded (fun n => (coneBasisWitnessFamily n).gates.length) := by
  have hn : PolyBounded (fun n => n) :=
    PolyBounded.mono (fun n => by rw [Nat.pow_one]; omega) (PolyBounded.succ_pow 1)
  refine PolyBounded.mono (fun n => ?_) (PolyBounded.add (PolyBounded.scale 8 hn) (PolyBounded.const 3))
  simp only [coneBasisWitnessFamily, List.length_append, List.length_cons, List.length_nil]
  rw [repeatHT2_length]; omega

/-- Polynomial-time RM emitter for `coneBasisWitnessFamily`. -/
def coneBasisWitnessEmitter : Stmt NR :=
  let emitConst (v : Nat) : Stmt NR :=
    .seq (setE rCTmp (.const v)) (.seq (emitN rCTmp) (clear rCTmp))
  let emitXConst (v : Nat) : Stmt NR :=
    .seq (.emit .gX) (.seq (emitConst v) (.emit .sep))
  let emitPair : Stmt NR :=
    .seq (.emit .gH) (.seq (emitConst 2) (.seq (.emit .sep)
      (.seq (.emit .gToffoli) (.seq (emitConst 0) (.seq (.emit .sep)
        (.seq (emitConst 1) (.seq (.emit .sep)
          (.seq (emitConst 2) (.emit .sep)))))))))
  let emitQuad : Stmt NR := .seq emitPair emitPair
  .seq (emitConst 3) (.seq (.emit .sep) (.seq (emitConst 2) (.seq (.emit .sep)
    (.seq (emitXConst 0) (.seq (emitXConst 1)
      (.seq (.whileNZ (0 : Rg) (.seq (.dec (0 : Rg)) (.seq emitQuad emitQuad)))
        (emitXConst 2)))))))

theorem coneBasisWitnessFamily_pUniform : PUniformQuantum coneBasisWitnessFamily := by
  let emitConst (v : Nat) : Stmt NR :=
    .seq (setE rCTmp (.const v)) (.seq (emitN rCTmp) (clear rCTmp))
  let emitXConst (v : Nat) : Stmt NR :=
    .seq (.emit .gX) (.seq (emitConst v) (.emit .sep))
  let emitPair : Stmt NR :=
    .seq (.emit .gH) (.seq (emitConst 2) (.seq (.emit .sep)
      (.seq (.emit .gToffoli) (.seq (emitConst 0) (.seq (.emit .sep)
        (.seq (emitConst 1) (.seq (.emit .sep)
          (.seq (emitConst 2) (.emit .sep)))))))))
  let emitQuad : Stmt NR := .seq emitPair emitPair
  have hEmitConst : ∀ (v : Nat) (ρ : Regs NR) (p : Nat), Clean ρ → ρ rCTmp = 0 → v ≤ 4 →
      Runs ([] : List OutSym) (emitConst v) ρ p ρ p (cb 10 300 2) (encodeNat v) := by
    intro v ρ p hc h0 hv
    have s1 := setE_spec (w := []) 10 rCTmp (by decide) (.const v)
      ⟨fun _ h => by simp [Ex.regs] at h, by simp [Ex.need]⟩ ρ p hc
      (by simp [Ex.AllLe]; omega) (by omega)
    have s2 := emitN_clean (w := []) 10 rCTmp (by decide) (setR ρ rCTmp v) p
      (hc.setR rCTmp (by decide) v) (by simp [setR]; omega)
    simp only [setR_same] at s2
    have s3 := clear_spec (w := []) rCTmp (setR ρ rCTmp v) p
    have hss : setR (setR ρ rCTmp v) rCTmp 0 = ρ := by
      funext x; by_cases hx : x = rCTmp
      · subst hx; simp [setR, h0]
      · simp [setR, hx]
    rw [setR_same, hss] at s3
    refine ((s1.seq (s2.seq s3)).mono ?_).out (by simp)
    have hlit : cb 10 ((Ex.const (k := NR) v).cc + 20) (max (Ex.const (k := NR) v).dd 1) ≤ cb 10 30 2 := by
      simp only [Ex.cc, Ex.dd]; exact Nat.le_trans (cb_c (by omega)) (cb_d (by omega))
    have hemit : cb 10 104 1 ≤ cb 10 104 2 := cb_d (by omega)
    unfold cb at hlit hemit ⊢; omega
  have hEmitX : ∀ (n v : Nat) (hv : v < n + 3) (hv4 : v ≤ 4) (ρ : Regs NR) (p : Nat),
      Clean ρ → ρ rCTmp = 0 →
      Runs ([] : List OutSym) (emitXConst v) ρ p ρ p (cb 10 400 2)
        (encodeQuantumGate (.x ⟨v, hv⟩ : QGate (n + 3))) := by
    intro n v hv hv4 ρ p hc h0
    have r1 : Runs (k := NR) [] (.emit .gX) ρ p ρ p 1 [.gX] := Runs.emit .gX ρ p
    have r2 := hEmitConst v ρ p hc h0 hv4
    have r3 : Runs (k := NR) [] (.emit .sep) ρ p ρ p 1 [.sep] := Runs.emit .sep ρ p
    refine ((r1.seq (r2.seq r3)).mono (by unfold cb; decide)).out ?_
    simp [encodeQuantumGate]
  have hPair : ∀ (n : Nat) (ρ : Regs NR) (p : Nat), Clean ρ → ρ rCTmp = 0 →
      Runs ([] : List OutSym) emitPair ρ p ρ p (cb 10 1500 2)
        (encodeQuantumGate (.h ⟨2, by omega⟩ : QGate (n + 3)) ++
         encodeQuantumGate (.toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
           (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) : QGate (n + 3))) := by
    intro n ρ p hc h0
    have r1 : Runs (k := NR) [] (.emit .gH) ρ p ρ p 1 [.gH] := Runs.emit .gH ρ p
    have r2 := hEmitConst 2 ρ p hc h0 (by omega)
    have r3 : Runs (k := NR) [] (.emit .sep) ρ p ρ p 1 [.sep] := Runs.emit .sep ρ p
    have r4 : Runs (k := NR) [] (.emit .gToffoli) ρ p ρ p 1 [.gToffoli] := Runs.emit .gToffoli ρ p
    have r5 := hEmitConst 0 ρ p hc h0 (by omega)
    have r6 : Runs (k := NR) [] (.emit .sep) ρ p ρ p 1 [.sep] := Runs.emit .sep ρ p
    have r7 := hEmitConst 1 ρ p hc h0 (by omega)
    have r8 : Runs (k := NR) [] (.emit .sep) ρ p ρ p 1 [.sep] := Runs.emit .sep ρ p
    have r9 := hEmitConst 2 ρ p hc h0 (by omega)
    have r10 : Runs (k := NR) [] (.emit .sep) ρ p ρ p 1 [.sep] := Runs.emit .sep ρ p
    have hall := r1.seq (r2.seq (r3.seq (r4.seq (r5.seq (r6.seq (r7.seq (r8.seq (r9.seq r10))))))))
    refine (hall.mono (by unfold cb; decide)).out ?_
    simp [encodeQuantumGate, List.append_assoc]
  have hLoop : ∀ (n k : Nat) (ρ : Regs NR) (p : Nat), Clean ρ → ρ rCTmp = 0 → ρ (0 : Rg) = k →
      Runs ([] : List OutSym) (.whileNZ (0 : Rg) (.seq (.dec (0 : Rg)) (.seq emitQuad emitQuad)))
        ρ p (setR ρ (0 : Rg) 0) p (k * (cb 10 6200 2 + 10) + 2)
        (encodeQuantumGates (repeatHT2 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (2 * k) : List (QGate (n + 3)))) := by
    intro n k
    induction k with
    | zero =>
      intro ρ p _ _ h0
      have heq : setR ρ (0 : Rg) 0 = ρ := by
        funext x; by_cases hx : x = (0 : Rg); · subst hx; simp [setR, h0]
        · simp [setR, hx]
      rw [heq]
      exact ⟨2, by omega, .whileZ h0⟩
    | succ k ih =>
      intro ρ p hc htmp hk
      have rDec := Runs.dec (w := []) (0 : Rg) ρ p
      let ρ1 := setR ρ (0 : Rg) k
      rw [show setR ρ (0 : Rg) (ρ (0 : Rg) - 1) = ρ1 from by rw [hk]; rfl] at rDec
      have hc1 : Clean ρ1 := hc.setR (0 : Rg) (by decide) k
      have htmp1 : ρ1 rCTmp = 0 := by dsimp [ρ1]; simp [setR_eq_ite]; exact htmp
      have rQ1 := (hPair n ρ1 p hc1 htmp1).seq (hPair n ρ1 p hc1 htmp1)
      have rQ2 := (hPair n ρ1 p hc1 htmp1).seq (hPair n ρ1 p hc1 htmp1)
      have rBody := rDec.seq (rQ1.seq rQ2)
      have rRest := ih ρ1 p hc1 htmp1 (by simp [ρ1])
      have hss : setR ρ1 (0 : Rg) 0 = setR ρ (0 : Rg) 0 := by
        funext x; by_cases hx : x = (0 : Rg) <;> simp [ρ1, setR, hx]
      rw [hss] at rRest
      obtain ⟨cb1, hcb1, heb1⟩ := rBody
      obtain ⟨cr, hcr, her⟩ := rRest
      refine ⟨cb1 + cr + 4, ?_, ?_⟩
      · have h1 : cb 10 1500 2 + cb 10 1500 2 + (cb 10 1500 2 + cb 10 1500 2) + 10 ≤ cb 10 6200 2 + 10 := by
          unfold cb; decide
        rw [Nat.succ_mul]; omega
      · have hcomb := Exec.whileS (by omega : ρ (0 : Rg) ≠ 0) heb1 her
        have h2k : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
        have hout : ([] ++ (((encodeQuantumGate (.h ⟨2, by omega⟩ : QGate (n + 3)) ++
            encodeQuantumGate (.toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
              (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) : QGate (n + 3))) ++
            (encodeQuantumGate (.h ⟨2, by omega⟩ : QGate (n + 3)) ++
            encodeQuantumGate (.toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
              (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) : QGate (n + 3)))) ++
            ((encodeQuantumGate (.h ⟨2, by omega⟩ : QGate (n + 3)) ++
            encodeQuantumGate (.toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
              (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) : QGate (n + 3))) ++
            (encodeQuantumGate (.h ⟨2, by omega⟩ : QGate (n + 3)) ++
            encodeQuantumGate (.toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
              (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) : QGate (n + 3)))))) ++
            encodeQuantumGates (repeatHT2 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
              (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (2 * k) : List (QGate (n + 3))) =
            encodeQuantumGates (repeatHT2 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
              (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (2 * (k + 1)) : List (QGate (n + 3))) := by
          rw [h2k]; simp [repeatHT2, encodeQuantumGates, List.append_assoc]
        rw [hout] at hcomb; exact hcomb
  have hn : PolyBounded (fun n => n) :=
    PolyBounded.mono (fun n => by rw [Nat.pow_one]; omega) (PolyBounded.succ_pow 1)
  have hcost : PolyBounded (fun n => n * (cb 10 6200 2 + 10) + cb 10 3000 2) :=
    PolyBounded.add
      (PolyBounded.mul hn (PolyBounded.const (cb 10 6200 2 + 10)))
      (PolyBounded.const (cb 10 3000 2))
  unfold PUniformQuantum
  refine polyTime_compose polyTimeComputable_nil coneBasisWitnessEmitter
    (fun n => encodeQuantumCircuit (coneBasisWitnessFamily n))
    (fun n => n * (cb 10 6200 2 + 10) + cb 10 3000 2) hcost ?_
  intro n
  have hc0 : Clean (regs0 NR n) := regs0_clean n
  have htmp0 : regs0 NR n rCTmp = 0 := regs0_ne_zero n rCTmp (by decide)
  have r1 := hEmitConst 3 (regs0 NR n) 0 hc0 htmp0 (by omega)
  have r2 : Runs (k := NR) [] (.emit .sep) (regs0 NR n) 0 (regs0 NR n) 0 1 [.sep] := Runs.emit .sep _ 0
  have r3 := hEmitConst 2 (regs0 NR n) 0 hc0 htmp0 (by omega)
  have r4 : Runs (k := NR) [] (.emit .sep) (regs0 NR n) 0 (regs0 NR n) 0 1 [.sep] := Runs.emit .sep _ 0
  have rX0 := hEmitX n 0 (by omega) (by omega) (regs0 NR n) 0 hc0 htmp0
  have rX1 := hEmitX n 1 (by omega) (by omega) (regs0 NR n) 0 hc0 htmp0
  have r5 := hLoop n n (regs0 NR n) 0 hc0 htmp0 (by simp [regs0])
  let ρe := setR (regs0 NR n) (0 : Rg) 0
  have hce : Clean ρe := hc0.setR (0 : Rg) (by decide) 0
  have htmpe : ρe rCTmp = 0 := by dsimp [ρe]; simp [setR_eq_ite]; exact htmp0
  have rX2 := hEmitX n 2 (by omega) (by omega) ρe 0 hce htmpe
  have hall := r1.seq (r2.seq (r3.seq (r4.seq (rX0.seq (rX1.seq (r5.seq rX2))))))
  obtain ⟨c, hc, he⟩ := hall
  refine ⟨ρe, 0, c, ?_, ?_⟩
  · have hconst : cb 10 300 2 + (1 + (cb 10 300 2 + (1 + (cb 10 400 2 + (cb 10 400 2 + (2 + cb 10 400 2)))))) ≤
        cb 10 3000 2 := by unfold cb; decide
    omega
  · have hout : encodeNat 3 ++ ([.sep] ++ (encodeNat 2 ++ ([.sep] ++
        (encodeQuantumGate (.x ⟨0, by omega⟩ : QGate (n + 3)) ++
         (encodeQuantumGate (.x ⟨1, by omega⟩ : QGate (n + 3)) ++
          (encodeQuantumGates (repeatHT2 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
            (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (2 * n) : List (QGate (n + 3))) ++
           encodeQuantumGate (.x ⟨2, by omega⟩ : QGate (n + 3)))))))) =
        encodeQuantumCircuit (coneBasisWitnessFamily n) := by
      simp [encodeQuantumCircuit, encodeHeader, coneBasisWitnessFamily, encodeQuantumGates_append,
        encodeQuantumGates, List.append_assoc]
    rw [hout] at he; exact he

/-- **HEADLINE STRICT SEPARATION THEOREM (PROVED, ZERO `sorry`).**
    `normalizeConeBasisHT` strictly beats every previous P-uniform compiler in the repo
    (`LogHadamard`, `LogToffoli`, `SplitLogToffoli`, `normalizeConeH`, AND `normalizeConeHT`)
    simultaneously on the explicit P-uniform poly-size family `coneBasisWitnessFamily`. -/
theorem coneBasisWitnessFamily_strict_separation :
    PUniformQuantum coneBasisWitnessFamily ∧
    PolyBounded (fun n => (coneBasisWitnessFamily n).ancillas) ∧
    PolyBounded (fun n => (coneBasisWitnessFamily n).gates.length) ∧
    DecidesQuantum coneBasisWitnessFamily coneBasisWitnessLang ∧
    ¬ LogHadamard coneBasisWitnessFamily ∧
    ¬ LogToffoli coneBasisWitnessFamily ∧
    ¬ SplitLogToffoli coneBasisWitnessFamily ∧
    ¬ LogHadamard (fun n => normalizeConeH (coneBasisWitnessFamily n)) ∧
    ¬ SplitLogToffoli (fun n => normalizeConeH (coneBasisWitnessFamily n)) ∧
    ¬ LogHadamard (fun n => normalizeConeHT (coneBasisWitnessFamily n)) ∧
    ¬ SplitLogToffoli (fun n => normalizeConeHT (coneBasisWitnessFamily n)) ∧
    SplitLogToffoli (fun n => normalizeConeBasisHT (coneBasisWitnessFamily n)) ∧
    UniformP coneBasisWitnessLang := by
  have hNoLog : ∀ (g : Nat → Nat), (∀ n, 1 ≤ n → g n = 4 * n) → ¬ ∃ c d, ∀ n, g n ≤ c * Nat.log2 n + d := by
    rintro g hg ⟨c, d, hbd⟩
    have hlin : ∀ t, 2 * t + 1 ≤ 2 ^ (t + 4) := by
      intro t; induction t with
      | zero => decide
      | succ t iht =>
        rw [show t + 1 + 4 = (t + 4) + 1 by omega, Nat.pow_succ]
        have h2 : 2 ≤ 2 ^ (t + 4) := by
          have h := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 1 ≤ t + 4)
          simpa using h
        omega
    have hquad : ∀ m, m * m < 2 ^ (m + 4) := by
      intro m; induction m with
      | zero => decide
      | succ m ih =>
        rw [show m + 1 + 4 = (m + 4) + 1 by omega, Nat.pow_succ]
        have hsq : (m + 1) * (m + 1) = m * m + (2 * m + 1) := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
        have := hlin m
        omega
    have hq2 : (c + d + 8) * (c + d + 8) < 2 ^ (c + d + 12) := hquad (c + d + 8)
    have hpos : 1 ≤ 2 ^ (c + d + 12) := Nat.one_le_pow _ _ (by omega)
    have hspec2 := hbd (2 ^ (c + d + 12))
    rw [hg _ hpos, Nat.log2_two_pow] at hspec2
    have hbd3 : c * (c + d + 12) + d ≤ (c + d + 8) * (c + d + 8) := by
      have h1 : c * (c + d + 12) = c * (c + d + 8) + c * 4 := Nat.mul_add c (c + d + 8) 4
      have h2 : (c + 5) * (c + d + 8) = c * (c + d + 8) + 5 * (c + d + 8) := Nat.add_mul c 5 (c + d + 8)
      have h3 : (c + 5) * (c + d + 8) ≤ (c + d + 8) * (c + d + 8) := Nat.mul_le_mul_right _ (by omega)
      omega
    omega
  have hNotLogH : ¬ LogHadamard coneBasisWitnessFamily :=
    hNoLog (fun n => hCount (coneBasisWitnessFamily n).gates) (fun n _ => (coneBasisWitnessFamily_counts n).1)
  have hNotLogT : ¬ LogToffoli coneBasisWitnessFamily :=
    hNoLog (fun n => toffoliCount (coneBasisWitnessFamily n).gates) (fun n _ => (coneBasisWitnessFamily_counts n).2.1)
  have hNotSplit : ¬ SplitLogToffoli coneBasisWitnessFamily :=
    hNoLog (fun n => postHToffoliCount (coneBasisWitnessFamily n)) (fun n _ => (coneBasisWitnessFamily_counts n).2.2)
  have hNotConeH_LogH : ¬ LogHadamard (fun n => normalizeConeH (coneBasisWitnessFamily n)) :=
    hNoLog (fun n => hCount (normalizeConeH (coneBasisWitnessFamily n)).gates) (fun n hn => by
      cases n with
      | zero => omega
      | succ k => rw [normalizeConeH_coneBasisWitnessFamily_succ k]; exact (coneBasisWitnessFamily_counts (k + 1)).1)
  have hNotConeH_Split : ¬ SplitLogToffoli (fun n => normalizeConeH (coneBasisWitnessFamily n)) :=
    hNoLog (fun n => postHToffoliCount (normalizeConeH (coneBasisWitnessFamily n))) (fun n hn => by
      cases n with
      | zero => omega
      | succ k => rw [normalizeConeH_coneBasisWitnessFamily_succ k]; exact (coneBasisWitnessFamily_counts (k + 1)).2.2)
  have hNotConeHT_LogH : ¬ LogHadamard (fun n => normalizeConeHT (coneBasisWitnessFamily n)) :=
    hNoLog (fun n => hCount (normalizeConeHT (coneBasisWitnessFamily n)).gates) (fun n hn => by
      cases n with
      | zero => omega
      | succ k => rw [normalizeConeHT_coneBasisWitnessFamily_succ k]; exact (coneBasisWitnessFamily_counts (k + 1)).1)
  have hNotConeHT_Split : ¬ SplitLogToffoli (fun n => normalizeConeHT (coneBasisWitnessFamily n)) :=
    hNoLog (fun n => postHToffoliCount (normalizeConeHT (coneBasisWitnessFamily n))) (fun n hn => by
      cases n with
      | zero => omega
      | succ k => rw [normalizeConeHT_coneBasisWitnessFamily_succ k]; exact (coneBasisWitnessFamily_counts (k + 1)).2.2)
  have hBasisHT_Split : SplitLogToffoli (fun n => normalizeConeBasisHT (coneBasisWitnessFamily n)) :=
    ⟨0, 0, fun n => by rw [normalizeConeBasisHT_coneBasisWitnessFamily_postHToffoli n]; omega⟩
  have hInP : UniformP coneBasisWitnessLang :=
    normalizeConeBasisHT_splitLogToffoli_in_uniformP
      coneBasisWitnessFamily_pUniform coneBasisWitnessFamily_anc_poly
      coneBasisWitnessFamily_gates_poly coneBasisWitnessFamily_decides hBasisHT_Split
  exact ⟨coneBasisWitnessFamily_pUniform, coneBasisWitnessFamily_anc_poly, coneBasisWitnessFamily_gates_poly,
    coneBasisWitnessFamily_decides, hNotLogH, hNotLogT, hNotSplit,
    hNotConeH_LogH, hNotConeH_Split, hNotConeHT_LogH, hNotConeHT_Split, hBasisHT_Split, hInP⟩

/-! ## 6. Tightened Irreducible Open Residual (`NormalizedConeBasisHTCoreCompressionOpen`) -/

/-- **TIGHTEST IRREDUCIBLE OPEN RESIDUAL (`NormalizedConeBasisHTCoreCompressionOpen`).**
    Every P-uniform poly-size quantum circuit family that *still* violates both
    `SplitLogToffoli` and `LogHadamard` *after* full `normalizeConeBasisHT`
    (`propBasis → cancelAdjT → reduceH → pruneBackwardCone`) admits a semantically
    equivalent P-uniform poly-size family with `SplitLogToffoli`. -/
def NormalizedConeBasisHTCoreCompressionOpen : Prop :=
  ∀ (L : Language) (f : QuantumFamily),
    PUniformQuantum f →
    PolyBounded (fun n => (f n).ancillas) →
    PolyBounded (fun n => (f n).gates.length) →
    DecidesQuantum f L →
    ¬ SplitLogToffoli (fun n => normalizeConeBasisHT (f n)) →
    ¬ LogHadamard (fun n => normalizeConeBasisHT (f n)) →
    ∃ f' : QuantumFamily,
      PUniformQuantum f' ∧
      PolyBounded (fun n => (f' n).ancillas) ∧
      PolyBounded (fun n => (f' n).gates.length) ∧
      DecidesQuantum f' L ∧
      SplitLogToffoli f'

private theorem splitAtFirstH_snd_nil_of_hCount_zero {m : Nat} (gs : List (QGate m))
    (h0 : hCount gs = 0) : (splitAtFirstH gs).2 = [] := by
  induction gs with
  | nil => rfl
  | cons g rest ih =>
    cases g with
    | h _ => simp [hCount] at h0
    | x _ => simp only [splitAtFirstH]; exact ih (by simpa [hCount] using h0)
    | cnot _ _ _ => simp only [splitAtFirstH]; exact ih (by simpa [hCount] using h0)
    | toffoli _ _ _ _ _ => simp only [splitAtFirstH]; exact ih (by simpa [hCount] using h0)

/-- **EXACT BICONDITIONAL (PROVED).**
    `NormalizedConeBasisHTCoreCompressionOpen ↔ InterleavedInterferenceCompressionOpen`. -/
theorem normalizedConeBasisHTCoreCompression_iff_interleavedInterference :
    NormalizedConeBasisHTCoreCompressionOpen ↔ InterleavedInterferenceCompressionOpen := by
  constructor
  · intro hCore L f hunif hanc hsz hdec
    by_cases hSplit : SplitLogToffoli (fun n => normalizeConeBasisHT (f n))
    · exact ⟨fun n => normalizeConeBasisHT (f n),
        normalizeConeBasisHT_pUniform f hunif hanc hsz,
        hanc,
        PolyBounded.mono (fun n => normalizeConeBasisHT_gates_le (f n)) hsz,
        normalizeConeBasisHT_decides hdec,
        hSplit⟩
    · by_cases hLogH : LogHadamard (fun n => normalizeConeBasisHT (f n))
      · have hP : UniformP L := normalizeConeBasisHT_logH_in_uniformP hunif hanc hsz hdec hLogH
        obtain ⟨cf, hcfU, hcfAnc, hcfSz, hcfDec⟩ := hP
        refine ⟨compileFamily cf,
          pUniform_compile cf hcfU,
          hcfAnc,
          PolyBounded.mono (fun n => by
            show (compileGates (cf n).gates).length ≤ 2 * (cf n).gates.length
            rw [compileGates_length]; exact Nat.le_refl _) (PolyBounded.scale 2 hcfSz),
          ?_,
          ⟨0, 0, fun n => by
            have h0 : hCount (compileGates (cf n).gates) = 0 := compileGates_hCount (cf n).gates
            have hnil := splitAtFirstH_snd_nil_of_hCount_zero _ h0
            show toffoliCount (splitAtFirstH (compileGates (cf n).gates)).2 ≤ 0 * Nat.log2 n + 0
            rw [hnil]; simp [toffoliCount]⟩⟩
        intro x
        have hd := hcfDec x
        have hw := acceptWeight_compile (cf x.length) (Bits.ofList x)
        have hh := hadamards_compile (cf x.length) (Bits.ofList x)
        constructor
        · intro hL
          have hev : evalClassical (cf x.length) (Bits.ofList x) = true := hd.mp hL
          show accepts (runQuantum (compileCircuit (cf x.length)) (Bits.ofList x)) (compileCircuit (cf x.length)).output
          unfold accepts; rw [hw, hh, hev]; decide
        · intro hNotL
          have hev : evalClassical (cf x.length) (Bits.ofList x) = false := by
            cases h : evalClassical (cf x.length) (Bits.ofList x)
            · rfl
            · exact False.elim (hNotL (hd.mpr h))
          show rejects (runQuantum (compileCircuit (cf x.length)) (Bits.ofList x)) (compileCircuit (cf x.length)).output
          unfold rejects; rw [hw, hh, hev]; decide
      · exact hCore L f hunif hanc hsz hdec hSplit hLogH
  · intro hInt L f hunif hanc hsz hdec _ _
    exact hInt L f hunif hanc hsz hdec

/-- **EXACT BICONDITIONAL (PROVED).**
    `NormalizedConeBasisHTCoreCompressionOpen ↔ NormalizedConeHTCoreCompressionOpen`. -/
theorem normalizedConeBasisHTCoreCompression_iff_normalizedConeHTCoreCompression :
    NormalizedConeBasisHTCoreCompressionOpen ↔ NormalizedConeHTCoreCompressionOpen :=
  normalizedConeBasisHTCoreCompression_iff_interleavedInterference.trans
    normalizedConeHTCoreCompression_iff_interleavedInterference.symm

/-- **EXACT BICONDITIONAL (PROVED).**
    `NormalizedConeBasisHTCoreCompressionOpen ↔ P_eq_BQP_uniform`. -/
theorem normalizedConeBasisHTCoreCompression_iff_P_eq_BQP :
    NormalizedConeBasisHTCoreCompressionOpen ↔ P_eq_BQP_uniform :=
  normalizedConeBasisHTCoreCompression_iff_interleavedInterference.trans
    interleavedInterferenceCompression_iff_P_eq_BQP

end PropBasisUniform
end PvsBQP
