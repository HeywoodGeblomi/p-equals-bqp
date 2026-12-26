import PropPlusCore
import CascadeUniform

/-!
# Unconditional P-Uniformity of `propPlus` & `normalizeConePlus`, Strict Separation & Tightened Residual

1. **Single-pass `BitArrayRM` emitter (`propPlusEmitter`)** proving `propPlus_pUniform`:
   - Bit-array `0` stores the monotone `dirty[w]` mask (`w` is known iff `w < c.ancillas ∧ A 0 w = false`).
   - Bit-array `1` stores two monotone unary counters per wire at stride `G + 1`:
     - slot `2 * w`: `flips w` (X-flip parity while in `{|0⟩, |1⟩}`)
     - slot `2 * w + 1`: `hads w` (H-toggle parity between `|0⟩` and `|+⟩`)
     maintaining the invariant `hads w % 2 = 1 → flips w % 2 = 0` on every known wire.
2. **Composed P-uniformity & `UniformP` theorems** for `reducePlusCascade` and `normalizeConePlus`.
3. **Strict-separation witness (`conePlusWitnessFamily`)** proving `conePlusWitnessFamily_strict_separation`:
   simultaneously defeats `LogHadamard`, `LogToffoli`, `SplitLogToffoli`, and all post-`normalizeConeH`,
   post-`normalizeConeHT`, post-`normalizeConeBasisHT`, post-`normalizeConeCommute`, AND
   post-`normalizeConeCascade` bounds, yet collapses to `[.x a2]` (`0` Toffolis and `0` Hadamards)
   under `normalizeConePlus` and lands in `UniformP`.
4. **Tightened irreducible open residual (`NormalizedConePlusCoreCompressionOpen`)** and its exact
   biconditionals with `NormalizedConeCascadeCoreCompressionOpen`,
   `InterleavedInterferenceCompressionOpen`, and `P_eq_BQP_uniform`.
-/

namespace PvsBQP
namespace PropPlusUniform

open RM ReduceHUniform BitArrayRM SparseHadamardAttack InterferenceAttack FinalInterferenceAttack
open ElimZeroCtrlUniform CancelAdjTUniform NormalizeConeHTUniform PropBasisCore PropBasisUniform
open CommuteCancelCore CommuteCancelUniform CascadeCore CascadeUniform PropPlusCore

/-! ## 1. Bit-Array Invariant for 4-State Z/X-Basis Propagation -/

/-- Monotone two-array invariant for 4-state propagation:
    - Array `0` holds `dirty[w]` (true once wire `w` becomes `unknown`).
    - Array `1` holds two unary counters per wire at stride `stride`:
      slot `2 * w` stores `flips w < stride`, slot `2 * w + 1` stores `hads w < stride`.
    - On every non-dirty ancilla wire, `hads w % 2 = 1 → flips w % 2 = 0`. -/
def ArrInv4 {m : Nat} (anc stride : Nat) (flips hads : Fin m → Nat) (A : Arrs) : Prop :=
  (∀ w : Fin m, flips w < stride) ∧
  (∀ w : Fin m, hads w < stride) ∧
  (∀ (w : Fin m) (j : Nat), j < stride → A 1 ((2 * w.val) * stride + j) = decide (j < flips w)) ∧
  (∀ (w : Fin m) (j : Nat), j < stride → A 1 ((2 * w.val + 1) * stride + j) = decide (j < hads w)) ∧
  (∀ w : Fin m, w.val < anc → A 0 w.val = false → hads w % 2 = 1 → flips w % 2 = 0)

def stateOfArr4 {m : Nat} (anc : Nat) (flips hads : Fin m → Nat) (A : Arrs) : Fin m → WireState4 :=
  fun w =>
    if w.val < anc ∧ A 0 w.val = false then
      if hads w % 2 = 1 then .plus
      else if flips w % 2 = 0 then .zero else .one
    else .unknown

def incCnt {m : Nat} (cnt : Fin m → Nat) (t : Fin m) : Fin m → Nat :=
  fun w => if w = t then cnt w + 1 else cnt w

def stateCode4 : WireState4 → Nat
  | .zero => 0
  | .one => 1
  | .plus => 2
  | .unknown => 3

theorem arrInv4_init {m : Nat} (anc G : Nat) :
    ArrInv4 (m := m) anc (G + 1) (fun _ => 0) (fun _ => 0) arrs0 :=
  ⟨fun _ => Nat.zero_lt_succ G, fun _ => Nat.zero_lt_succ G,
   fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ h => by simp at h⟩

theorem stateOfArr4_init (n anc : Nat) :
    stateOfArr4 (m := n + anc) anc (fun _ => 0) (fun _ => 0) arrs0 = initMask4 n anc := by
  funext w
  simp [stateOfArr4, arrs0, initMask4]

theorem arrInv4_dirty {m : Nat} {anc stride : Nat} {flips hads : Fin m → Nat} {A : Arrs}
    (hInv : ArrInv4 anc stride flips hads A) (t : Fin m) :
    ArrInv4 anc stride flips hads (setArr A 0 t.val) := by
  refine ⟨hInv.1, hInv.2.1, ?_, ?_, ?_⟩
  · intro w j hj; simp only [setArr]; exact hInv.2.2.1 w j hj
  · intro w j hj; simp only [setArr]; exact hInv.2.2.2.1 w j hj
  · intro w hwa h0 hhd
    unfold setArr at h0
    by_cases h : w.val = t.val
    · simp [h] at h0
    · simp only [h, and_false, ↓reduceIte] at h0
      exact hInv.2.2.2.2 w hwa h0 hhd

theorem stateOfArr4_dirty {m : Nat} (anc : Nat) (flips hads : Fin m → Nat) (A : Arrs) (t : Fin m) :
    stateOfArr4 anc flips hads (setArr A 0 t.val) = dirtyState4 (stateOfArr4 anc flips hads A) t := by
  funext w
  unfold stateOfArr4 dirtyState4 updState4 setArr
  by_cases h : w = t
  · subst h; simp
  · have hne : w.val ≠ t.val := fun e => h (Fin.ext e)
    simp [h, hne]

private theorem mul_add_ne_of_ne' {a b s j k : Nat} (hne : a ≠ b) (hj : j < s) (hk : k < s) :
    a * s + j ≠ b * s + k := by
  intro heq
  have h1 : (a * s + j) / s = (b * s + k) / s := congrArg (· / s) heq
  have hs : 0 < s := by omega
  rw [Nat.mul_comm a s, Nat.mul_comm b s, Nat.mul_add_div hs, Nat.mul_add_div hs,
      Nat.div_eq_of_lt hj, Nat.div_eq_of_lt hk] at h1
  omega

theorem arrInv4_flip {m : Nat} {anc stride : Nat} {flips hads : Fin m → Nat} {A : Arrs}
    (hInv : ArrInv4 anc stride flips hads A) (t : Fin m)
    (hlt : flips t + 1 < stride)
    (hNotPlus : stateOfArr4 anc flips hads A t ≠ .plus) :
    ArrInv4 anc stride (incCnt flips t) hads (setArr A 1 ((2 * t.val) * stride + flips t)) := by
  refine ⟨?_, hInv.2.1, ?_, ?_, ?_⟩
  · intro w; unfold incCnt; by_cases h : w = t
    · subst h; simp [hlt]
    · simp [h, hInv.1 w]
  · intro w j hj
    unfold incCnt setArr
    by_cases h : w = t
    · subst h
      simp only [↓reduceIte]
      by_cases hje : j = flips w
      · subst hje; simp
      · have hne : (2 * w.val) * stride + j ≠ (2 * w.val) * stride + flips w := by omega
        simp only [hne, and_false, ↓reduceIte]
        rw [hInv.2.2.1 w j hj]
        cases hlt1 : decide (j < flips w) <;> cases hlt2 : decide (j < flips w + 1)
        · rfl
        · simp only [decide_eq_false_iff_not, decide_eq_true_eq] at hlt1 hlt2; omega
        · simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hlt1 hlt2; omega
        · rfl
    · have hne : (2 * w.val) * stride + j ≠ (2 * t.val) * stride + flips t :=
        mul_add_ne_of_ne' (fun e => h (Fin.ext (by omega))) hj (hInv.1 t)
      simp only [h, hne, and_false, ↓reduceIte]
      exact hInv.2.2.1 w j hj
  · intro w j hj
    unfold setArr
    have hne : (2 * w.val + 1) * stride + j ≠ (2 * t.val) * stride + flips t :=
      mul_add_ne_of_ne' (by omega) hj (hInv.1 t)
    simp only [hne, and_false, ↓reduceIte]
    exact hInv.2.2.2.1 w j hj
  · intro w hwa h0 hhd
    unfold setArr at h0
    simp only [show (0 : Fin 2) ≠ 1 from by decide, false_and, ↓reduceIte] at h0
    unfold incCnt
    by_cases h : w = t
    · subst h
      exfalso
      apply hNotPlus
      unfold stateOfArr4
      simp [hwa, h0, hhd]
    · simp only [h, ↓reduceIte]
      exact hInv.2.2.2.2 w hwa h0 hhd

theorem stateOfArr4_flip {m : Nat} (anc stride : Nat) (flips hads : Fin m → Nat) (A : Arrs)
    (t : Fin m) (hNotPlus : stateOfArr4 anc flips hads A t ≠ .plus) :
    stateOfArr4 anc (incCnt flips t) hads (setArr A 1 ((2 * t.val) * stride + flips t)) =
      flipState4 (stateOfArr4 anc flips hads A) t := by
  funext w
  unfold stateOfArr4 flipState4 updState4 incCnt setArr
  simp only [show (0 : Fin 2) ≠ 1 from by decide, false_and, ↓reduceIte]
  by_cases h : w = t
  · subst h
    simp only [↓reduceIte]
    by_cases hk : w.val < anc ∧ A 0 w.val = false
    · simp only [hk, and_self, ↓reduceIte]
      have hH0 : hads w % 2 ≠ 1 := by
        intro h1; apply hNotPlus; unfold stateOfArr4; simp [hk, h1]
      simp only [hH0, ↓reduceIte]
      have hmod : flips w % 2 = 0 ∨ flips w % 2 = 1 := by omega
      rcases hmod with hm | hm
      · have hm' : (flips w + 1) % 2 ≠ 0 := by omega
        simp [hm, hm', WireState4.flip]
      · have hm' : (flips w + 1) % 2 = 0 := by omega
        simp [hm, hm', WireState4.flip]
    · simp [hk, WireState4.flip]
  · simp [h]

theorem arrInv4_had {m : Nat} {anc stride : Nat} {flips hads : Fin m → Nat} {A : Arrs}
    (hInv : ArrInv4 anc stride flips hads A) (t : Fin m)
    (hlt : hads t + 1 < stride)
    (hZP : stateOfArr4 anc flips hads A t = .zero ∨ stateOfArr4 anc flips hads A t = .plus) :
    ArrInv4 anc stride flips (incCnt hads t) (setArr A 1 ((2 * t.val + 1) * stride + hads t)) := by
  refine ⟨hInv.1, ?_, ?_, ?_, ?_⟩
  · intro w; unfold incCnt; by_cases h : w = t
    · subst h; simp [hlt]
    · simp [h, hInv.2.1 w]
  · intro w j hj
    unfold setArr
    have hne : (2 * w.val) * stride + j ≠ (2 * t.val + 1) * stride + hads t :=
      mul_add_ne_of_ne' (by omega) hj (hInv.2.1 t)
    simp only [hne, and_false, ↓reduceIte]
    exact hInv.2.2.1 w j hj
  · intro w j hj
    unfold incCnt setArr
    by_cases h : w = t
    · subst h
      simp only [↓reduceIte]
      by_cases hje : j = hads w
      · subst hje; simp
      · have hne : (2 * w.val + 1) * stride + j ≠ (2 * w.val + 1) * stride + hads w := by omega
        simp only [hne, and_false, ↓reduceIte]
        rw [hInv.2.2.2.1 w j hj]
        cases hlt1 : decide (j < hads w) <;> cases hlt2 : decide (j < hads w + 1)
        · rfl
        · simp only [decide_eq_false_iff_not, decide_eq_true_eq] at hlt1 hlt2; omega
        · simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hlt1 hlt2; omega
        · rfl
    · have hne : (2 * w.val + 1) * stride + j ≠ (2 * t.val + 1) * stride + hads t :=
        mul_add_ne_of_ne' (fun e => h (Fin.ext (by omega))) hj (hInv.2.1 t)
      simp only [h, hne, and_false, ↓reduceIte]
      exact hInv.2.2.2.1 w j hj
  · intro w hwa h0 hhd
    unfold setArr at h0
    simp only [show (0 : Fin 2) ≠ 1 from by decide, false_and, ↓reduceIte] at h0
    unfold incCnt at hhd
    by_cases h : w = t
    · subst h
      simp only [↓reduceIte] at hhd
      rcases hZP with hz | hp
      · unfold stateOfArr4 at hz
        simp only [hwa, h0, and_self, ↓reduceIte] at hz
        by_cases hh1 : hads w % 2 = 1
        · simp [hh1] at hz
        · simp only [hh1, ↓reduceIte] at hz
          by_cases hf0 : flips w % 2 = 0
          · exact hf0
          · simp [hf0] at hz
      · unfold stateOfArr4 at hp
        simp only [hwa, h0, and_self, ↓reduceIte] at hp
        by_cases hh1 : hads w % 2 = 1
        · omega
        · simp only [hh1, ↓reduceIte] at hp
          by_cases hf0 : flips w % 2 = 0 <;> simp [hf0] at hp
    · simp only [h, ↓reduceIte] at hhd
      exact hInv.2.2.2.2 w hwa h0 hhd

theorem stateOfArr4_had {m : Nat} {anc stride : Nat} {flips hads : Fin m → Nat} {A : Arrs}
    (hInv : ArrInv4 anc stride flips hads A) (t : Fin m)
    (hZP : stateOfArr4 anc flips hads A t = .zero ∨ stateOfArr4 anc flips hads A t = .plus) :
    stateOfArr4 anc flips (incCnt hads t) (setArr A 1 ((2 * t.val + 1) * stride + hads t)) =
      hadState4 (stateOfArr4 anc flips hads A) t := by
  funext w
  unfold stateOfArr4 hadState4 updState4 incCnt setArr
  simp only [show (0 : Fin 2) ≠ 1 from by decide, false_and, ↓reduceIte]
  by_cases h : w = t
  · subst h
    simp only [↓reduceIte]
    by_cases hk : w.val < anc ∧ A 0 w.val = false
    · simp only [hk, and_self, ↓reduceIte]
      rcases hZP with hz | hp
      · unfold stateOfArr4 at hz
        simp only [hk, and_self, ↓reduceIte] at hz
        have hH0 : hads w % 2 ≠ 1 := by intro h1; simp [h1] at hz
        simp only [hH0, ↓reduceIte] at hz ⊢
        have hF0 : flips w % 2 = 0 := by
          by_cases hf : flips w % 2 = 0
          · exact hf
          · simp [hf] at hz
        have hH1' : (hads w + 1) % 2 = 1 := by omega
        simp [hH1', hF0, WireState4.had]
      · unfold stateOfArr4 at hp
        simp only [hk, and_self, ↓reduceIte] at hp
        have hH1 : hads w % 2 = 1 := by
          by_cases hh : hads w % 2 = 1
          · exact hh
          · simp only [hh, ↓reduceIte] at hp
            by_cases hf : flips w % 2 = 0 <;> simp [hf] at hp
        have hF0 : flips w % 2 = 0 := hInv.2.2.2.2 w hk.1 hk.2 hH1
        have hH0' : (hads w + 1) % 2 ≠ 1 := by omega
        simp [hH1, hH0', hF0, WireState4.had]
    · simp [hk, WireState4.had]
  · simp [h]

/-! ## 2. Register Layout & Helper Statements -/

abbrev rPST   : Rg := 15
abbrev rPHad  : Rg := 16
abbrev rPD1   : Rg := 17
abbrev rPD2   : Rg := 18

@[simp] private theorem rPST_val : rPST.val = 15 := rfl
@[simp] private theorem rPHad_val : rPHad.val = 16 := rfl
@[simp] private theorem rPD1_val : rPD1.val = 17 := rfl
@[simp] private theorem rPD2_val : rPD2.val = 18 := rfl

private theorem setR_eq_ite {k : Nat} (ρ : Regs k) (r i : Fin (k + 1)) (v : Nat) :
    setR ρ r v i = if i.val = r.val then v else ρ i := by
  simp [setR, Fin.ext_iff]

@[simp] private theorem setR_setR {k : Nat} (ρ : Regs k) (r : Fin (k + 1)) (a b : Nat) :
    setR (setR ρ r a) r b = setR ρ r b := by
  funext i; by_cases h : i = r <;> simp [setR, h]

private theorem ofRuns {k : Nat} {w : List OutSym} {s : Stmt k} {ρ ρ' : Regs k}
    {p p' c : Nat} {o : List OutSym} {A : Arrs}
    (h : Runs w s ρ p ρ' p' c o) : ArrRuns w (.base s) ρ p A ρ' p' A c o :=
  let ⟨c', hc', he⟩ := h; ⟨c', hc', .base he⟩

private theorem ArrRuns.out {k : Nat} {w : List OutSym} {s : ArrStmt k} {ρ ρ' : Regs k}
    {p p' c : Nat} {A A' : Arrs} {o o' : List OutSym}
    (h : ArrRuns w s ρ p A ρ' p' A' c o) (ho : o = o') :
    ArrRuns w s ρ p A ρ' p' A' c o' := ho ▸ h

private theorem setR_other {k : Nat} (ρ : Regs k) {r i : Fin (k + 1)} (v : Nat) (h : i ≠ r) :
    setR ρ r v i = ρ i := by simp [setR, h]

private theorem setR_of_eq {k : Nat} (ρ : Regs k) (r : Fin (k + 1)) (v : Nat) (h : ρ r = v) :
    setR ρ r v = ρ := by
  funext i; by_cases hi : i = r
  · subst hi; simp [setR, h]
  · simp [setR, hi]

private theorem cb_d {B c d d' : Nat} (hd : d ≤ d') : cb B c d ≤ cb B c d' := by
  unfold cb; exact Nat.mul_le_mul_left c (Nat.pow_le_pow_right (by omega) hd)

private theorem one_le_pw (B d : Nat) : 1 ≤ (B + 1) ^ d := Nat.one_le_pow d (B + 1) (by omega)

/-- Set `r := 3`. -/
def setThree (r : Rg) : Stmt NR := .seq (clear r) (.seq (.inc r) (.seq (.inc r) (.inc r)))

theorem setThree_spec {w : List OutSym} (B : Nat) (r : Rg) (ρ : Regs NR) (p : Nat) (hrB : ρ r ≤ B) :
    Runs w (setThree r) ρ p (setR ρ r 3) p (6 * B + 8) [] := by
  have r1 := clear_spec (w := w) r ρ p
  have r2 := Runs.inc (w := w) r (setR ρ r 0) p
  have r3 := Runs.inc (w := w) r (setR ρ r 1) p
  have r4 := Runs.inc (w := w) r (setR ρ r 2) p
  have heq2 : setR (setR ρ r 0) r ((setR ρ r 0) r + 1) = setR ρ r 1 := by simp
  have heq3 : setR (setR ρ r 1) r ((setR ρ r 1) r + 1) = setR ρ r 2 := by simp
  have heq4 : setR (setR ρ r 2) r ((setR ρ r 2) r + 1) = setR ρ r 3 := by simp
  rw [heq2] at r2; rw [heq3] at r3; rw [heq4] at r4
  exact ((r1.seq (r2.seq (r3.seq r4))).mono (by omega)).out (by simp)

/-- Branch on `r = 1` without modifying `r`. -/
def ifEq1 (r : Rg) (sThen sElse : Stmt NR) : Stmt NR :=
  .ifZ r sElse (.seq (.dec r) (.ifZ r (.seq (.inc r) sThen) (.seq (.inc r) sElse)))

theorem ifEq1_spec {w : List OutSym} {r : Rg} {sThen sElse : Stmt NR} {ρ ρ' : Regs NR}
    {p p' c : Nat} {o : List OutSym}
    (h : if ρ r = 1 then Runs w sThen ρ p ρ' p' c o else Runs w sElse ρ p ρ' p' c o) :
    Runs w (ifEq1 r sThen sElse) ρ p ρ' p' (c + 12) o := by
  by_cases h0 : ρ r = 0
  · simp only [h0, show (0 : Nat) ≠ 1 by omega, ↓reduceIte] at h
    obtain ⟨cx, hcx, hex⟩ := h
    exact ⟨cx + 2, by omega, .ifZT h0 hex⟩
  · have rD := Runs.dec (w := w) r ρ p
    by_cases h1 : ρ r = 1
    · simp only [h1, ↓reduceIte] at h
      have hDZ : setR ρ r (ρ r - 1) r = 0 := by simp [setR, h1]
      have rI := Runs.inc (w := w) r (setR ρ r (ρ r - 1)) p
      have hRest : setR (setR ρ r (ρ r - 1)) r (setR ρ r (ρ r - 1) r + 1) = ρ := by
        simp only [setR_setR, hDZ]; exact setR_of_eq ρ r 1 h1
      rw [hRest] at rI
      obtain ⟨cx, hcx, hex⟩ := rI.seq h
      have rIf2 : Runs w (.ifZ r (.seq (.inc r) sThen) (.seq (.inc r) sElse))
          (setR ρ r (ρ r - 1)) p ρ' p' (1 + c + 2) ([] ++ o) :=
        ⟨cx + 2, by omega, .ifZT hDZ hex⟩
      obtain ⟨cy, hcy, hey⟩ := rD.seq rIf2
      exact Runs.out (⟨cy + 4, by omega, .ifZF h0 hey⟩ : Runs w _ _ _ _ _ (c + 12) _) (by simp)
    · simp only [h1, ↓reduceIte] at h
      have hDNZ : setR ρ r (ρ r - 1) r ≠ 0 := by simp [setR]; omega
      have rI := Runs.inc (w := w) r (setR ρ r (ρ r - 1)) p
      have hRest : setR (setR ρ r (ρ r - 1)) r (setR ρ r (ρ r - 1) r + 1) = ρ := by
        simp only [setR_setR, setR, ↓reduceIte]
        exact setR_of_eq ρ r (ρ r - 1 + 1) (by omega)
      rw [hRest] at rI
      obtain ⟨cx, hcx, hex⟩ := rI.seq h
      have rIf2 : Runs w (.ifZ r (.seq (.inc r) sThen) (.seq (.inc r) sElse))
          (setR ρ r (ρ r - 1)) p ρ' p' (1 + c + 4) ([] ++ o) :=
        ⟨cx + 4, by omega, .ifZF hDNZ hex⟩
      obtain ⟨cy, hcy, hey⟩ := rD.seq rIf2
      exact Runs.out (⟨cy + 4, by omega, .ifZF h0 hey⟩ : Runs w _ _ _ _ _ (c + 12) _) (by simp)

/-- Branch on `r = 2` without modifying `r`. -/
def ifEq2 (r : Rg) (sThen sElse : Stmt NR) : Stmt NR :=
  .ifZ r sElse
    (.seq (.dec r)
      (.ifZ r (.seq (.inc r) sElse)
        (.seq (.dec r)
          (.ifZ r (.seq (.inc r) (.seq (.inc r) sThen))
            (.seq (.inc r) (.seq (.inc r) sElse))))))

theorem ifEq2_spec {w : List OutSym} {r : Rg} {sThen sElse : Stmt NR} {ρ ρ' : Regs NR}
    {p p' c : Nat} {o : List OutSym}
    (h : if ρ r = 2 then Runs w sThen ρ p ρ' p' c o else Runs w sElse ρ p ρ' p' c o) :
    Runs w (ifEq2 r sThen sElse) ρ p ρ' p' (c + 24) o := by
  by_cases h0 : ρ r = 0
  · simp only [h0, show (0 : Nat) ≠ 2 by omega, ↓reduceIte] at h
    obtain ⟨cx, hcx, hex⟩ := h
    exact ⟨cx + 2, by omega, .ifZT h0 hex⟩
  · have rD1 := Runs.dec (w := w) r ρ p
    by_cases h1 : ρ r = 1
    · simp only [h1, show (1 : Nat) ≠ 2 by omega, ↓reduceIte] at h
      have hDZ : setR ρ r (ρ r - 1) r = 0 := by simp [setR, h1]
      have rI := Runs.inc (w := w) r (setR ρ r (ρ r - 1)) p
      have hRest : setR (setR ρ r (ρ r - 1)) r (setR ρ r (ρ r - 1) r + 1) = ρ := by
        simp only [setR_setR, hDZ]; exact setR_of_eq ρ r 1 h1
      rw [hRest] at rI
      obtain ⟨cx, hcx, hex⟩ := rI.seq h
      have rIf2 : Runs w (.ifZ r (.seq (.inc r) sElse)
          (.seq (.dec r) (.ifZ r (.seq (.inc r) (.seq (.inc r) sThen)) (.seq (.inc r) (.seq (.inc r) sElse)))))
          (setR ρ r (ρ r - 1)) p ρ' p' (1 + c + 2) ([] ++ o) :=
        ⟨cx + 2, by omega, .ifZT hDZ hex⟩
      obtain ⟨cy, hcy, hey⟩ := rD1.seq rIf2
      exact Runs.out (⟨cy + 4, by omega, .ifZF h0 hey⟩ : Runs w _ _ _ _ _ (c + 24) _) (by simp)
    · have hD1NZ : setR ρ r (ρ r - 1) r ≠ 0 := by simp [setR]; omega
      let ρ1 := setR ρ r (ρ r - 1)
      have rD2 := Runs.dec (w := w) r ρ1 p
      let ρ2 := setR ρ1 r (ρ1 r - 1)
      have hρ2 : ρ2 r = ρ r - 2 := by simp [ρ2, ρ1]; omega
      have rI2 := Runs.inc (w := w) r ρ2 p
      have hI2 : setR ρ2 r (ρ2 r + 1) = ρ1 := by
        simp only [ρ2, ρ1, setR_setR, setR, ↓reduceIte]; congr 1; omega
      rw [hI2] at rI2
      have rI1 := Runs.inc (w := w) r ρ1 p
      have hI1 : setR ρ1 r (ρ1 r + 1) = ρ := by
        simp only [ρ1, setR_setR, setR, ↓reduceIte]; exact setR_of_eq ρ r (ρ r - 1 + 1) (by omega)
      rw [hI1] at rI1
      by_cases h2 : ρ r = 2
      · simp only [h2, ↓reduceIte] at h
        have h2Z : ρ2 r = 0 := by omega
        obtain ⟨cx, hcx, hex⟩ := rI2.seq (rI1.seq h)
        have rIf3 : Runs w (.ifZ r (.seq (.inc r) (.seq (.inc r) sThen)) (.seq (.inc r) (.seq (.inc r) sElse)))
            ρ2 p ρ' p' (1 + (1 + c) + 2) ([] ++ ([] ++ o)) :=
          ⟨cx + 2, by omega, .ifZT h2Z hex⟩
        obtain ⟨cy, hcy, hey⟩ := rD2.seq rIf3
        have rIf2 : Runs w (.ifZ r (.seq (.inc r) sElse)
            (.seq (.dec r) (.ifZ r (.seq (.inc r) (.seq (.inc r) sThen)) (.seq (.inc r) (.seq (.inc r) sElse)))))
            ρ1 p ρ' p' (2 + (1 + (1 + c) + 2) + 4) ([] ++ ([] ++ ([] ++ o))) :=
          ⟨cy + 4, by omega, .ifZF hD1NZ hey⟩
        obtain ⟨cz, hcz, hez⟩ := rD1.seq rIf2
        exact Runs.out (⟨cz + 4, by omega, .ifZF h0 hez⟩ : Runs w _ _ _ _ _ (c + 24) _) (by simp)
      · simp only [h2, ↓reduceIte] at h
        have h2NZ : ρ2 r ≠ 0 := by omega
        obtain ⟨cx, hcx, hex⟩ := rI2.seq (rI1.seq h)
        have rIf3 : Runs w (.ifZ r (.seq (.inc r) (.seq (.inc r) sThen)) (.seq (.inc r) (.seq (.inc r) sElse)))
            ρ2 p ρ' p' (1 + (1 + c) + 4) ([] ++ ([] ++ o)) :=
          ⟨cx + 4, by omega, .ifZF h2NZ hex⟩
        obtain ⟨cy, hcy, hey⟩ := rD2.seq rIf3
        have rIf2 : Runs w (.ifZ r (.seq (.inc r) sElse)
            (.seq (.dec r) (.ifZ r (.seq (.inc r) (.seq (.inc r) sThen)) (.seq (.inc r) (.seq (.inc r) sElse)))))
            ρ1 p ρ' p' (2 + (1 + (1 + c) + 4) + 4) ([] ++ ([] ++ ([] ++ o))) :=
          ⟨cy + 4, by omega, .ifZF hD1NZ hey⟩
        obtain ⟨cz, hcz, hez⟩ := rD1.seq rIf2
        exact Runs.out (⟨cz + 4, by omega, .ifZF h0 hez⟩ : Runs w _ _ _ _ _ (c + 24) _) (by simp)

/-- Expression for bit-array 1 base offset of wire `rWire`:
    `(2 * rWire) * rPStride` if `isHad = false`, `(2 * rWire + 1) * rPStride` if `isHad = true`. -/
def slotExpr (isHad : Bool) (rWire : Rg) : Ex NR :=
  if isHad then
    .mul (.add (.add (.reg rWire) (.reg rWire)) (.const 1)) (.reg rPStride)
  else
    .mul (.add (.reg rWire) (.reg rWire)) (.reg rPStride)

/-- Scan unary counter (flips if `isHad = false`, hads if `isHad = true`) of wire `rWire`
    in bit-array 1 into `rDst := cnt % 2`, leaving `rPPos = base + cnt` and `rPRem = 0`. -/
def scanSlotStmt (isHad : Bool) (rWire rDst : Rg) : ArrStmt NR :=
  .seq (.base (setE rPPos (slotExpr isHad rWire)))
    (.seq (.base (clear rDst))
      (.seq (.base (setE rPRem (.reg rPMax)))
        (.whileDec rPRem
          (.ifBit 1 rPPos
            (.seq (.base (.inc rPPos)) (.base (toggleBit rDst)))
            (.base .skip)))))

abbrev pposBound (B : Nat) : Nat := (2 * B + 2) * (B + 1)

theorem scanSlotStmt_spec {w : List OutSym} {m : Nat} (B anc G : Nat) (isHad : Bool)
    (flips hads : Fin m → Nat) (A : Arrs)
    (rWire rDst : Rg) (wi : Fin m)
    (hInv : ArrInv4 anc (G + 1) flips hads A)
    (hwS : rWire ∉ scratch) (hdS : rDst ∉ scratch)
    (hdp : rDst ≠ rPPos) (hdr : rDst ≠ rPRem) (hdm : rDst ≠ rPMax)
    (ρ : Regs NR) (p : Nat) (hc : Clean ρ)
    (hWire : ρ rWire = wi.val) (hMax : ρ rPMax = G) (hStr : ρ rPStride = G + 1)
    (hPosB : ρ rPPos ≤ pposBound B) (hDstB : ρ rDst ≤ B) (hRemB : ρ rPRem ≤ B)
    (hmB : m ≤ B) (hGB : G + 1 ≤ B) :
    let cnt := if isHad then hads wi else flips wi
    let slot := if isHad then 2 * wi.val + 1 else 2 * wi.val
    ArrRuns w (scanSlotStmt isHad rWire rDst) ρ p A
      (setR (setR (setR ρ rPPos (slot * (G + 1) + cnt)) rDst (cnt % 2)) rPRem 0)
      p A (cb B 2000 4) [] := by
  intro cnt slot
  let B2 := pposBound B
  have hwLt : wi.val ≤ B := by have := wi.isLt; omega
  have hSlotLe : slot ≤ 2 * B + 1 := by cases isHad <;> dsimp [slot] <;> omega
  have hProdLe : slot * (G + 1) ≤ B2 := by
    dsimp [B2, pposBound]; exact Nat.mul_le_mul (by omega) (by omega)
  have hB1LeB2 : B ≤ B2 := by
    dsimp [B2, pposBound]
    have h1 : B + 1 ≤ (2 * B + 2) * (B + 1) := Nat.le_mul_of_pos_left (B + 1) (by omega)
    omega
  have hCntLt : cnt < G + 1 := by cases isHad <;> dsimp [cnt]; exact hInv.1 wi; exact hInv.2.1 wi
  have hAbit : ∀ j, j < G + 1 → A 1 (slot * (G + 1) + j) = decide (j < cnt) := by
    intro j hj
    cases isHad <;> dsimp [cnt, slot]
    · exact hInv.2.2.1 wi j hj
    · exact hInv.2.2.2.1 wi j hj
  -- Step 1: setE rPPos (slotExpr isHad rWire)
  let ePos := slotExpr isHad rWire
  have hEvalPos : ePos.eval ρ = slot * (G + 1) := by
    cases isHad <;> simp [ePos, slotExpr, slot, Ex.eval, hWire, hStr] <;> congr 1 <;> omega
  have hAllPos : ePos.AllLe ρ B2 := by
    have h2B : 2 * B + 2 ≤ B2 := by
      dsimp [B2, pposBound]; exact Nat.le_mul_of_pos_right _ (by omega)
    cases isHad
    · refine ⟨?_, ⟨by simp [Ex.eval, hWire]; omega, by simp [Ex.AllLe, hWire]; omega, by simp [Ex.AllLe, hWire]; omega⟩, by simp [Ex.AllLe, hStr]; omega⟩
      simp [Ex.eval, hWire, hStr]
      exact Nat.mul_le_mul (by omega) (by omega)
    · refine ⟨?_, ⟨by simp [Ex.eval, hWire]; omega,
                     ⟨by simp [Ex.eval, hWire]; omega, by simp [Ex.AllLe, hWire]; omega, by simp [Ex.AllLe, hWire]; omega⟩,
                     by simp [Ex.AllLe]; omega⟩, by simp [Ex.AllLe, hStr]; omega⟩
      simp [Ex.eval, hWire, hStr]
      exact Nat.mul_le_mul (by omega) (by omega)
  have r1 := ofRuns (A := A) (setE_spec (w := w) B2 rPPos (by decide) ePos
    (by cases isHad <;> exact ⟨fun r hr => by simp [ePos, slotExpr, Ex.regs] at hr; rcases hr with rfl | rfl; exact hwS; decide,
                               by simp [ePos, slotExpr, Ex.need]⟩)
    ρ p hc hAllPos hPosB)
  rw [hEvalPos] at r1
  let ρ1 := setR ρ rPPos (slot * (G + 1))
  have hc1 : Clean ρ1 := hc.setR rPPos (by decide) _
  -- Step 2: clear rDst
  have r2 := ofRuns (A := A) (clear_spec (w := w) rDst ρ1 p)
  have hDst1 : ρ1 rDst = ρ rDst := by simp [ρ1, setR, hdp]
  let ρ2 := setR ρ1 rDst 0
  have hc2 : Clean ρ2 := hc1.setR rDst hdS 0
  -- Step 3: setE rPRem (.reg rPMax)
  let eRem : Ex NR := .reg rPMax
  have hMax2 : ρ2 rPMax = G := by
    dsimp [ρ2, ρ1]; rw [setR_other _ _ hdm.symm, setR_other _ _ (by decide)]; exact hMax
  have hRem2 : ρ2 rPRem = ρ rPRem := by
    dsimp [ρ2, ρ1]; rw [setR_other _ _ hdr.symm, setR_other _ _ (by decide)]
  have r3 := ofRuns (A := A) (setE_spec (w := w) B rPRem (by decide) eRem
    ⟨fun r hr => by simp [eRem, Ex.regs] at hr; subst hr; decide, by simp [eRem, Ex.need]⟩ ρ2 p hc2
    (by simp [eRem, Ex.AllLe, hMax2]; omega) (by rw [hRem2]; exact hRemB))
  have hEvalRem : eRem.eval ρ2 = G := hMax2
  rw [hEvalRem] at r3
  let ρ3 := setR ρ2 rPRem G
  -- Step 4: whileDec rPRem loop
  let stepCost := 4 * B2 + 24
  let body : ArrStmt NR :=
    .ifBit 1 rPPos (.seq (.base (.inc rPPos)) (.base (toggleBit rDst))) (.base .skip)
  have hLoop : ∀ (rem : Nat) (j : Nat), j ≤ cnt → j + rem ≤ G → cnt ≤ j + rem →
      ArrRuns w (.whileDec rPRem body)
        (setR (setR (setR ρ rPPos (slot * (G + 1) + j)) rDst (j % 2)) rPRem rem)
        p A
        (setR (setR (setR ρ rPPos (slot * (G + 1) + cnt)) rDst (cnt % 2)) rPRem 0)
        p A (rem * stepCost + 2) [] := by
    intro rem
    induction rem with
    | zero =>
      intro j hj _ hle
      have hjeq : j = cnt := by omega
      subst hjeq
      exact ⟨2, by omega, .whileDecZ (by simp [setR])⟩
    | succ rem' ih =>
      intro j hj hsum hle
      let ρcur := setR (setR (setR ρ rPPos (slot * (G + 1) + j)) rDst (j % 2)) rPRem (rem' + 1)
      let ρdec := setR ρcur rPRem rem'
      have hdecEq : ρdec = setR (setR (setR ρ rPPos (slot * (G + 1) + j)) rDst (j % 2)) rPRem rem' := by
        simp [ρdec, ρcur]
      have hPosVal : ρdec rPPos = slot * (G + 1) + j := by
        rw [hdecEq, setR_other _ _ (by decide), setR_other _ _ hdp.symm]; simp [setR]
      have hDstVal : ρdec rDst = j % 2 := by
        rw [hdecEq, setR_other _ _ hdr]; simp [setR]
      have hPosLe : ρdec rPPos ≤ B2 := by
        rw [hPosVal]; dsimp [B2, pposBound]
        have h1 := Nat.mul_le_mul hSlotLe (show G + 1 ≤ B + 1 by omega)
        have h2 : (2 * B + 1) * (B + 1) + (B + 1) = (2 * B + 2) * (B + 1) := by
          rw [← Nat.succ_mul]
        omega
      by_cases hjlt : j < cnt
      · have hBitT : A 1 (ρdec rPPos) = true := by
          rw [hPosVal, hAbit j (by omega)]; simp [hjlt]
        have rInc := ofRuns (A := A) (Runs.inc (w := w) rPPos ρdec p)
        let ρinc := setR ρdec rPPos (ρdec rPPos + 1)
        have rTog := ofRuns (A := A) (toggleBit_spec (w := w) rDst ρinc p
          (by dsimp [ρinc]; rw [setR_other _ _ hdp, hDstVal]; omega))
        have rThen := rInc.seq rTog
        have hEndEq : setR ρinc rDst (1 - ρinc rDst) =
            setR (setR (setR ρ rPPos (slot * (G + 1) + (j + 1))) rDst ((j + 1) % 2)) rPRem rem' := by
          have hDinc : ρinc rDst = j % 2 := by dsimp [ρinc]; rw [setR_other _ _ hdp, hDstVal]
          rw [hDinc]
          funext x
          by_cases hxR : x = rPRem
          · subst hxR
            simp only [ρinc, hdecEq]
            rw [setR_other _ _ hdr.symm, setR_other _ _ (by decide)]; simp [setR]
          · by_cases hxD : x = rDst
            · subst hxD; simp only [setR, ↓reduceIte, hxR]; omega
            · by_cases hxP : x = rPPos
              · subst hxP
                simp only [ρinc, hPosVal, setR, ↓reduceIte, hxR, hxD]; omega
              · simp only [ρinc, hdecEq, setR, hxR, hxD, hxP, ↓reduceIte]
        rw [hEndEq] at rThen
        have rBody : ArrRuns w body ρdec p A
            (setR (setR (setR ρ rPPos (slot * (G + 1) + (j + 1))) rDst ((j + 1) % 2)) rPRem rem')
            p A (2 * B2 + 12) [] :=
          let ⟨cx, hcx, hex⟩ := rThen
          ⟨2 * ρdec rPPos + 3 + cx, by omega, .ifBitT hBitT hex⟩
        have rRest := ih (j + 1) (by omega) (by omega) (by omega)
        obtain ⟨c1, hc1', he1⟩ := rBody
        obtain ⟨c2, hc2', he2⟩ := rRest
        have hAll : ArrRuns w (.whileDec rPRem body) ρcur p A
            (setR (setR (setR ρ rPPos (slot * (G + 1) + cnt)) rDst (cnt % 2)) rPRem 0)
            p A ((rem' + 1) * stepCost + 2) ([] ++ []) :=
          ⟨2 + c1 + 1 + c2, by dsimp [stepCost] at hc2' ⊢; rw [Nat.succ_mul]; omega,
           .whileDecS (by simp [ρcur]) he1 he2⟩
        exact ArrRuns.out hAll (by simp)
      · have hjeq : j = cnt := by omega
        have hBitF : A 1 (ρdec rPPos) = false := by
          rw [hPosVal, hAbit j (by omega)]; simp [hjlt]
        have rSkip : ArrRuns w (.base .skip) ρdec p A
            (setR (setR (setR ρ rPPos (slot * (G + 1) + j)) rDst (j % 2)) rPRem rem') p A 1 [] := by
          rw [← hdecEq]; exact ⟨0, Nat.zero_le _, .base (.skip ρdec p)⟩
        have rBody : ArrRuns w body ρdec p A
            (setR (setR (setR ρ rPPos (slot * (G + 1) + j)) rDst (j % 2)) rPRem rem')
            p A (2 * B2 + 6) [] := by
          obtain ⟨cx, hcx, hex⟩ := rSkip
          exact ⟨2 * ρdec rPPos + 3 + (cx + 1), by omega, .ifBitF hBitF hex⟩
        have rRest := ih j (by omega) (by omega) (by omega)
        obtain ⟨c1, hc1', he1⟩ := rBody
        obtain ⟨c2, hc2', he2⟩ := rRest
        have hAll : ArrRuns w (.whileDec rPRem body) ρcur p A
            (setR (setR (setR ρ rPPos (slot * (G + 1) + cnt)) rDst (cnt % 2)) rPRem 0)
            p A ((rem' + 1) * stepCost + 2) ([] ++ []) :=
          ⟨2 + c1 + 1 + c2, by dsimp [stepCost] at hc2' ⊢; rw [Nat.succ_mul]; omega,
           .whileDecS (by simp [ρcur]) he1 he2⟩
        exact ArrRuns.out hAll (by simp)
  have hLoop0 := hLoop G 0 (Nat.zero_le _) (by omega) (by omega)
  have hρ3eq : ρ3 = setR (setR (setR ρ rPPos (slot * (G + 1) + 0)) rDst (0 % 2)) rPRem G := by
    simp [ρ3, ρ2, ρ1]
  rw [← hρ3eq] at hLoop0
  have hAll := r1.seq (r2.seq (r3.seq hLoop0))
  refine ArrRuns.out (hAll.mono ?_) (by simp)
  have hB2le : B2 + 1 ≤ 3 * (B + 1) ^ 2 := by
    dsimp [B2, pposBound]
    have hsq : (B + 1) ^ 2 = (B + 1) * (B + 1) := by rw [Nat.pow_succ, Nat.pow_one]
    have h2 : (2 * B + 2) * (B + 1) = 2 * ((B + 1) * (B + 1)) := by
      rw [show 2 * B + 2 = 2 * (B + 1) by omega, Nat.mul_assoc]
    have h1 : 1 ≤ (B + 1) * (B + 1) := Nat.mul_le_mul (show 1 ≤ B + 1 by omega) (show 1 ≤ B + 1 by omega)
    omega
  have hStep1 : cb B2 (ePos.cc + 20) (max ePos.dd 1) ≤ cb B 1400 4 := by
    have hcd : ePos.cc + 20 ≤ 140 ∧ max ePos.dd 1 ≤ 2 := by
      cases isHad <;> dsimp [ePos, slotExpr, Ex.cc, Ex.dd] <;> decide
    have hPowEq : (3 * (B + 1) ^ 2) ^ 2 = 9 * (B + 1) ^ 4 := by
      rw [Nat.mul_pow, ← Nat.pow_mul]
    calc cb B2 (ePos.cc + 20) (max ePos.dd 1)
        ≤ cb B2 140 2 := by
          unfold cb
          calc (ePos.cc + 20) * (B2 + 1) ^ max ePos.dd 1
              ≤ 140 * (B2 + 1) ^ max ePos.dd 1 := Nat.mul_le_mul_right _ hcd.1
            _ ≤ 140 * (B2 + 1) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hcd.2)
      _ ≤ 140 * (3 * (B + 1) ^ 2) ^ 2 := by
          unfold cb; exact Nat.mul_le_mul_left 140 (Nat.pow_le_pow_left hB2le 2)
      _ = 1260 * (B + 1) ^ 4 := by rw [hPowEq, ← Nat.mul_assoc]
      _ ≤ cb B 1400 4 := by unfold cb; exact Nat.mul_le_mul_right _ (by omega)
  have hStep2 : 6 * ρ1 rDst + 2 ≤ cb B 10 4 := by
    rw [hDst1]; unfold cb
    have h1 : B + 1 ≤ (B + 1) ^ 4 := by
      calc B + 1 = (B + 1) ^ 1 := (Nat.pow_one _).symm
        _ ≤ (B + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hStep3 : cb B (eRem.cc + 20) (max eRem.dd 1) ≤ cb B 40 4 := by
    have h := cb_d (B := B) (c := 40) (d := 1) (d' := 4) (by omega)
    simp [eRem, Ex.cc, Ex.dd, cb] at h ⊢; omega
  have hStep4 : G * stepCost + 2 ≤ cb B 200 4 := by
    have hsc : stepCost ≤ 36 * (B + 1) ^ 2 := by
      dsimp [stepCost]
      have h1 : 1 ≤ (B + 1) ^ 2 := one_le_pw B 2
      omega
    have hG : G * stepCost ≤ (B + 1) * (36 * (B + 1) ^ 2) :=
      Nat.mul_le_mul (by omega) hsc
    have h3 : (B + 1) * (36 * (B + 1) ^ 2) = 36 * (B + 1) ^ 3 := by
      rw [Nat.mul_left_comm, ← Nat.pow_succ']
    have h4 : 36 * (B + 1) ^ 3 ≤ 36 * (B + 1) ^ 4 :=
      Nat.mul_le_mul_left 36 (Nat.pow_le_pow_right (by omega) (by omega))
    have h5 : 1 ≤ (B + 1) ^ 4 := one_le_pw B 4
    unfold cb; omega
  unfold cb at hStep1 hStep2 hStep3 hStep4 ⊢
  have := one_le_pw B 4
  omega

/-- Read `stateCode4 (stateOfArr4 anc flips hads A w)` into `rDst ∈ {0, 1, 2, 3}`. -/
def readWireState4 (rWire rDst : Rg) : ArrStmt NR :=
  .ifBit 0 rWire
    (.base (setThree rDst))
    (.seq (.base (setLtFlag rPPar rWire rCAnc))
      (.seq (.base (setThree rDst))
        (.whileDec rPPar
          (.seq (scanSlotStmt false rWire rDst)
            (.seq (scanSlotStmt true rWire rPPar)
              (.base (.ifZ rPPar .skip (.seq (clear rPPar) (setTwo rDst)))))))))

theorem readWireState4_spec {w : List OutSym} {m : Nat} (B G anc : Nat)
    (flips hads : Fin m → Nat) (A : Arrs) (rWire rDst : Rg) (wi : Fin m)
    (hInv : ArrInv4 anc (G + 1) flips hads A)
    (hwS : rWire ∉ scratch) (hdS : rDst ∉ scratch)
    (hwd : rWire ≠ rDst) (hwpar : rWire ≠ rPPar) (hwp : rWire ≠ rPPos) (hwr : rWire ≠ rPRem)
    (hdp : rDst ≠ rPPos) (hdr : rDst ≠ rPRem) (hdm : rDst ≠ rPMax)
    (hdstr : rDst ≠ rPStride) (hdpar : rDst ≠ rPPar)
    (ρ : Regs NR) (p : Nat) (hc : Clean ρ)
    (hWire : ρ rWire = wi.val) (hAnc : ρ rCAnc = anc)
    (hMax : ρ rPMax = G) (hStr : ρ rPStride = G + 1)
    (hPosB : ρ rPPos ≤ pposBound B) (hDstB : ρ rDst ≤ B)
    (hRemB : ρ rPRem ≤ B) (hParB : ρ rPPar ≤ B)
    (hmB : m ≤ B) (hAncB : anc ≤ B) (hGB : G + 1 ≤ B) (hB3 : 3 ≤ B) :
    ∃ pos' rem' par',
      pos' ≤ pposBound B ∧ rem' ≤ B ∧ par' ≤ B ∧
      ArrRuns w (readWireState4 rWire rDst) ρ p A
        (setR (setR (setR (setR ρ rPPos pos') rPRem rem') rPPar par') rDst
          (stateCode4 (stateOfArr4 anc flips hads A wi)))
        p A (cb B 5000 4) [] := by
  by_cases hdirty : A 0 wi.val = true
  · have hA : A 0 (ρ rWire) = true := by rw [hWire]; exact hdirty
    have hCode : stateCode4 (stateOfArr4 anc flips hads A wi) = 3 := by
      simp [stateOfArr4, hdirty, stateCode4]
    have r3 := ofRuns (A := A) (setThree_spec (w := w) B rDst ρ p hDstB)
    have rIf : ArrRuns w (readWireState4 rWire rDst) ρ p A (setR ρ rDst 3) p A (8 * B + 12) [] :=
      let ⟨c, hc', he⟩ := r3
      ⟨2 * ρ rWire + 3 + c, by rw [hWire]; have := wi.isLt; omega, .ifBitT hA he⟩
    refine ⟨ρ rPPos, ρ rPRem, ρ rPPar, hPosB, hRemB, hParB, ?_⟩
    have hEq : setR (setR (setR (setR ρ rPPos (ρ rPPos)) rPRem (ρ rPRem)) rPPar (ρ rPPar)) rDst
        (stateCode4 (stateOfArr4 anc flips hads A wi)) = setR ρ rDst 3 := by
      rw [hCode]
      funext x
      by_cases h1 : x = rDst; · subst h1; simp [setR]
      by_cases h2 : x = rPPar; · subst h2; simp [setR, h1]
      by_cases h3 : x = rPRem; · subst h3; simp [setR, h1, h2]
      by_cases h4 : x = rPPos; · subst h4; simp [setR, h1, h2, h3]
      simp [setR, h1, h2, h3, h4]
    rw [hEq]
    exact rIf.mono (by
      unfold cb
      have h1 : B + 1 ≤ (B + 1) ^ 4 := by
        calc B + 1 = (B + 1) ^ 1 := (Nat.pow_one _).symm
          _ ≤ (B + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
      have h14 : (B + 1) ^ 1 ≤ (B + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
      omega)
  · have hdirtyF : A 0 wi.val = false := by cases h : A 0 wi.val <;> simp_all
    have hA : A 0 (ρ rWire) = false := by rw [hWire]; exact hdirtyF
    have rLt := ofRuns (A := A) (setLtFlag_spec (w := w) B rPPar rWire rCAnc
      (by decide) hwS (by decide)
      ρ p hc hParB (by rw [hWire]; have := wi.isLt; omega) (by rw [hAnc]; exact hAncB))
    let fl := if wi.val < anc then 1 else 0
    have hFlEq : (if ρ rWire < ρ rCAnc then 1 else 0) = fl := by rw [hWire, hAnc]
    rw [hFlEq] at rLt
    let ρ1 := setR ρ rPPar fl
    have hc1 : Clean ρ1 := hc.setR rPPar (by decide) fl
    have rS3 := ofRuns (A := A) (setThree_spec (w := w) B rDst ρ1 p
      (by dsimp [ρ1]; rw [setR_other _ _ hdpar]; exact hDstB))
    let ρ2 := setR ρ1 rDst 3
    have hc2 : Clean ρ2 := hc1.setR rDst hdS 3
    by_cases hlt : wi.val < anc
    · have hFl1 : fl = 1 := by simp [fl, hlt]
      have hPar2 : ρ2 rPPar = 1 := by dsimp [ρ2, ρ1]; rw [setR_other _ _ hdpar.symm]; simp [setR, hFl1]
      let ρ3 := setR ρ2 rPPar 0
      have hc3 : Clean ρ3 := hc2.setR rPPar (by decide) 0
      -- Scan flips into rDst
      have rScF := scanSlotStmt_spec (w := w) B anc G false flips hads A rWire rDst wi hInv
        hwS hdS hdp hdr hdm ρ3 p hc3
        (by dsimp [ρ3, ρ2, ρ1]; rw [setR_other _ _ hwpar, setR_other _ _ hwd, setR_other _ _ hwpar]; exact hWire)
        (by dsimp [ρ3, ρ2, ρ1]; rw [setR_other _ _ (by decide), setR_other _ _ hdm.symm, setR_other _ _ (by decide)]; exact hMax)
        (by dsimp [ρ3, ρ2, ρ1]; rw [setR_other _ _ (by decide), setR_other _ _ hdstr.symm, setR_other _ _ (by decide)]; exact hStr)
        (by dsimp [ρ3, ρ2, ρ1]; rw [setR_other _ _ (by decide), setR_other _ _ hdp.symm, setR_other _ _ (by decide)]; exact hPosB)
        (by dsimp [ρ3, ρ2, ρ1]; rw [setR_other _ _ hdpar]; simp [setR]; omega)
        (by dsimp [ρ3, ρ2, ρ1]; rw [setR_other _ _ (by decide), setR_other _ _ hdr.symm, setR_other _ _ (by decide)]; exact hRemB)
        hmB hGB
      let posF := (2 * wi.val) * (G + 1) + flips wi
      let ρ4 := setR (setR (setR ρ3 rPPos posF) rDst (flips wi % 2)) rPRem 0
      have hc4 : Clean ρ4 := ((hc3.setR rPPos (by decide) _).setR rDst hdS _).setR rPRem (by decide) _
      have hPosFLe : posF ≤ pposBound B := by
        dsimp [posF, pposBound]
        have h1 : 2 * wi.val ≤ 2 * B := by have := wi.isLt; omega
        have h2 : flips wi ≤ B := by have := hInv.1 wi; omega
        have h3 : (2 * wi.val) * (G + 1) ≤ (2 * B) * (B + 1) := Nat.mul_le_mul h1 (by omega)
        have h4 : (2 * B) * (B + 1) + (B + 1) ≤ (2 * B + 2) * (B + 1) := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
        omega
      -- Scan hads into rPPar
      have rScH := scanSlotStmt_spec (w := w) B anc G true flips hads A rWire rPPar wi hInv
        hwS (by decide) (by decide) (by decide) (by decide) ρ4 p hc4
        (by dsimp [ρ4, ρ3, ρ2, ρ1]; rw [setR_other _ _ hwr, setR_other _ _ hwd, setR_other _ _ hwp,
            setR_other _ _ hwpar, setR_other _ _ hwd, setR_other _ _ hwpar]; exact hWire)
        (by dsimp [ρ4, ρ3, ρ2, ρ1]; rw [setR_other _ _ (by decide), setR_other _ _ hdm.symm, setR_other _ _ (by decide),
            setR_other _ _ (by decide), setR_other _ _ hdm.symm, setR_other _ _ (by decide)]; exact hMax)
        (by dsimp [ρ4, ρ3, ρ2, ρ1]; rw [setR_other _ _ (by decide), setR_other _ _ hdstr.symm, setR_other _ _ (by decide),
            setR_other _ _ (by decide), setR_other _ _ hdstr.symm, setR_other _ _ (by decide)]; exact hStr)
        (by dsimp [ρ4]; rw [setR_other _ _ (by decide), setR_other _ _ hdp.symm]; simp [setR]; exact hPosFLe)
        (by dsimp [ρ4, ρ3]; rw [setR_other _ _ (by decide), setR_other _ _ hdpar.symm, setR_other _ _ (by decide)]; simp [setR])
        (by dsimp [ρ4]; simp [setR])
        hmB hGB
      let posH := (2 * wi.val + 1) * (G + 1) + hads wi
      let ρ5 := setR (setR (setR ρ4 rPPos posH) rPPar (hads wi % 2)) rPRem 0
      have hPosHLe : posH ≤ pposBound B := by
        dsimp [posH, pposBound]
        have h1 : 2 * wi.val + 1 ≤ 2 * B + 1 := by have := wi.isLt; omega
        have h2 : hads wi ≤ B := by have := hInv.2.1 wi; omega
        have h3 : (2 * wi.val + 1) * (G + 1) ≤ (2 * B + 1) * (B + 1) := Nat.mul_le_mul h1 (by omega)
        have h4 : (2 * B + 1) * (B + 1) + (B + 1) = (2 * B + 2) * (B + 1) := by
          rw [← Nat.succ_mul]
        omega
      -- Branch on rPPar = hads wi % 2
      have hPar5 : ρ5 rPPar = hads wi % 2 := by
        dsimp [ρ5]; rw [setR_other _ _ (by decide)]; simp [setR]
      have hDst5 : ρ5 rDst = flips wi % 2 := by
        dsimp [ρ5, ρ4]
        rw [setR_other _ _ hdr, setR_other _ _ hdpar, setR_other _ _ hdp, setR_other _ _ hdr]; simp [setR]
      let target := setR (setR (setR (setR ρ rPPos posH) rPRem 0) rPPar 0) rDst
        (stateCode4 (stateOfArr4 anc flips hads A wi))
      have rBranch : ArrRuns w (.base (.ifZ rPPar .skip (.seq (clear rPPar) (setTwo rDst))))
          ρ5 p A target p A (12 * B + 20) [] := by
        by_cases hh : hads wi % 2 = 0
        · have hParZ : ρ5 rPPar = 0 := by rw [hPar5, hh]
          have hCode : stateCode4 (stateOfArr4 anc flips hads A wi) = flips wi % 2 := by
            unfold stateOfArr4
            have hne1 : hads wi % 2 ≠ 1 := by omega
            simp only [hlt, hdirtyF, and_self, ↓reduceIte, hne1]
            have hm : flips wi % 2 = 0 ∨ flips wi % 2 = 1 := by omega
            rcases hm with h0 | h1
            · simp [h0, stateCode4]
            · simp [h1, stateCode4]
          have hEq : ρ5 = target := by
            dsimp [target, ρ5, ρ4, ρ3, ρ2, ρ1]
            rw [hh, hCode]
            funext x
            by_cases hxD : x = rDst; · subst hxD; simp [setR, hdr, hdpar, hdp]
            by_cases hxPar : x = rPPar; · subst hxPar; simp [setR, hxD]
            by_cases hxRem : x = rPRem; · subst hxRem; simp [setR, hxD, hxPar]
            by_cases hxPos : x = rPPos; · subst hxPos; simp [setR, hxD, hxPar, hxRem]
            simp [setR, hxD, hxPar, hxRem, hxPos]
          rw [← hEq]
          exact ofRuns ⟨2, by omega, .ifZT hParZ (.skip ρ5 p)⟩
        · have hh1 : hads wi % 2 = 1 := by omega
          have hParNZ : ρ5 rPPar ≠ 0 := by rw [hPar5]; omega
          have hCode : stateCode4 (stateOfArr4 anc flips hads A wi) = 2 := by
            unfold stateOfArr4; simp [hlt, hdirtyF, hh1, stateCode4]
          have rClr := clear_spec (w := w) rPPar ρ5 p
          have rS2 := setTwo_spec (w := w) B rDst (setR ρ5 rPPar 0) p
            (by rw [setR_other _ _ hdpar, hDst5]; omega)
          have hEq : setR (setR ρ5 rPPar 0) rDst 2 = target := by
            dsimp [target, ρ5, ρ4, ρ3, ρ2, ρ1]
            rw [hCode]
            funext x
            by_cases hxD : x = rDst; · subst hxD; simp [setR]
            by_cases hxPar : x = rPPar; · subst hxPar; simp [setR, hxD]
            by_cases hxRem : x = rPRem; · subst hxRem; simp [setR, hxD, hxPar]
            by_cases hxPos : x = rPPos; · subst hxPos; simp [setR, hxD, hxPar, hxRem]
            simp [setR, hxD, hxPar, hxRem, hxPos]
          rw [hEq] at rS2
          obtain ⟨cx, hcx, hex⟩ := rClr.seq rS2
          exact ArrRuns.out (ofRuns ⟨cx + 4, by rw [hPar5, hh1] at hcx; omega, .ifZF hParNZ hex⟩) (by simp)
      have rBody : ArrRuns w (.seq (scanSlotStmt false rWire rDst) (.seq (scanSlotStmt true rWire rPPar)
          (.base (.ifZ rPPar .skip (.seq (clear rPPar) (setTwo rDst))))))
          ρ3 p A target p A (cb B 2000 4 + (cb B 2000 4 + (12 * B + 20))) [] :=
        ArrRuns.out (rScF.seq (rScH.seq rBranch)) (by simp)
      have hTargetPar : target rPPar = 0 := by
        dsimp [target]; rw [setR_other _ _ hdpar.symm]; simp [setR]
      have rWhile : ArrRuns w (.whileDec rPPar (.seq (scanSlotStmt false rWire rDst)
          (.seq (scanSlotStmt true rWire rPPar)
            (.base (.ifZ rPPar .skip (.seq (clear rPPar) (setTwo rDst)))))))
          ρ2 p A target p A (cb B 4200 4) [] := by
        obtain ⟨cx, hcx, hex⟩ := rBody
        refine ⟨2 + cx + 1 + 2, ?_, .whileDecS hPar2 hex (.whileDecZ hTargetPar)⟩
        unfold cb at hcx ⊢
        have h1 : B + 1 ≤ (B + 1) ^ 4 := by
          calc B + 1 = (B + 1) ^ 1 := (Nat.pow_one _).symm
            _ ≤ (B + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have rElse := ArrRuns.out (o' := []) (rLt.seq (rS3.seq rWhile)) (by simp)
      refine ⟨posH, 0, 0, hPosHLe, Nat.zero_le _, Nat.zero_le _, ?_⟩
      obtain ⟨cx, hcx, hex⟩ := rElse
      refine ⟨2 * ρ rWire + 3 + (cx + 1), ?_, .ifBitF hA hex⟩
      have hWLe : ρ rWire ≤ B := by rw [hWire]; have := wi.isLt; omega
      unfold cb at hcx ⊢
      have h1 : B + 1 ≤ (B + 1) ^ 4 := by
        calc B + 1 = (B + 1) ^ 1 := (Nat.pow_one _).symm
          _ ≤ (B + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
      have h14 : (B + 1) ^ 1 ≤ (B + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    · have hFl0 : fl = 0 := by simp [fl, hlt]
      have hPar2 : ρ2 rPPar = 0 := by dsimp [ρ2, ρ1]; rw [setR_other _ _ hdpar.symm]; simp [setR, hFl0]
      have hCode : stateCode4 (stateOfArr4 anc flips hads A wi) = 3 := by
        unfold stateOfArr4; simp [hlt, stateCode4]
      have rWhile : ArrRuns w (.whileDec rPPar (.seq (scanSlotStmt false rWire rDst)
          (.seq (scanSlotStmt true rWire rPPar)
            (.base (.ifZ rPPar .skip (.seq (clear rPPar) (setTwo rDst)))))))
          ρ2 p A ρ2 p A 2 [] := ⟨2, Nat.le_refl _, .whileDecZ hPar2⟩
      have rElse := ArrRuns.out (o' := []) (rLt.seq (rS3.seq rWhile)) (by simp)
      refine ⟨ρ rPPos, ρ rPRem, 0, hPosB, hRemB, Nat.zero_le _, ?_⟩
      have hEq : setR (setR (setR (setR ρ rPPos (ρ rPPos)) rPRem (ρ rPRem)) rPPar 0) rDst
          (stateCode4 (stateOfArr4 anc flips hads A wi)) = ρ2 := by
        rw [hCode]
        dsimp [ρ2, ρ1]; rw [hFl0]
        funext x
        by_cases hxD : x = rDst; · subst hxD; simp [setR]
        by_cases hxPar : x = rPPar; · subst hxPar; simp [setR, hxD]
        by_cases hxRem : x = rPRem; · subst hxRem; simp [setR, hxD, hxPar]
        by_cases hxPos : x = rPPos; · subst hxPos; simp [setR, hxD, hxPar, hxRem]
        simp [setR, hxD, hxPar, hxRem, hxPos]
      rw [hEq]
      obtain ⟨cx, hcx, hex⟩ := rElse
      refine ⟨2 * ρ rWire + 3 + (cx + 1), ?_, .ifBitF hA hex⟩
      have hWLe : ρ rWire ≤ B := by rw [hWire]; have := wi.isLt; omega
      unfold cb at hcx ⊢
      have h1 : B + 1 ≤ (B + 1) ^ 4 := by
        calc B + 1 = (B + 1) ^ 1 := (Nat.pow_one _).symm
          _ ≤ (B + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
      have h14 : (B + 1) ^ 1 ≤ (B + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
      omega

/-- Increment `flips[rCWT]` in bit-array 1. -/
def flipTargetStmt4 : ArrStmt NR :=
  .seq (scanSlotStmt false rCWT rPPar) (.setBit 1 rPPos)

/-- Increment `hads[rCWT]` in bit-array 1. -/
def hadTargetStmt4 : ArrStmt NR :=
  .seq (scanSlotStmt true rCWT rPPar) (.setBit 1 rPPos)

/-- Compute 4-state rewrite action `(rPFlip, rPHad, rPDirty, rPD1, rPD2, rCKnd, rCW1)`
    from `(rCKnd, rCW1, rCW2, rPS1, rPS2, rPST)`. -/
def computeRewrite4Stmt : Stmt NR :=
  .seq (clear rPFlip)
    (.seq (clear rPHad)
      (.seq (clear rPDirty)
        (.seq (clear rPD1)
          (.seq (clear rPD2)
            (.ifZ rCKnd
              -- X: if rPST = 2 (plus) drop; else rPFlip := 1
              (ifEq2 rPST .skip (.inc rPFlip))
              (ifEq1 rCKnd
                -- CNOT
                (ifEq2 rPST .skip
                  (.ifZ rPS1 .skip
                    (ifEq1 rPS1 (.inc rPFlip) (.seq (.inc rPDirty) (.inc rPD1)))))
                (ifEq2 rCKnd
                  -- Toffoli
                  (ifEq2 rPST .skip
                    (.ifZ rPS1 .skip
                      (.ifZ rPS2 .skip
                        (ifEq1 rPS1
                          (ifEq1 rPS2
                            (.inc rPFlip)
                            (.seq (.dec rCKnd)
                              (.seq (setE rCW1 (.reg rCW2))
                                (.seq (.inc rPDirty) (.inc rPD1)))))
                          (ifEq1 rPS2
                            (.seq (.dec rCKnd) (.seq (.inc rPDirty) (.inc rPD1)))
                            (.seq (.inc rPDirty) (.seq (.inc rPD1) (.inc rPD2))))))))
                  -- H (rCKnd = 3)
                  (.ifZ rPST (.inc rPHad) (ifEq2 rPST (.inc rPHad) (.inc rPDirty))))))))))

/-! ### Pure Single-Step Specification Functions for `propPlusGates` -/

def stepOut4 {m : Nat} (s : Fin m → WireState4) : QGate m → List (QGate m)
  | .x t => match s t with | .plus => [] | _ => [.x t]
  | .h t => [.h t]
  | .cnot c t h =>
    match s t with
    | .plus => []
    | _ =>
      match s c with
      | .zero => []
      | .one => [.x t]
      | _ => [.cnot c t h]
  | .toffoli a b t ha hb =>
    match s t with
    | .plus => []
    | _ =>
      match s a, s b with
      | .zero, _ => []
      | _, .zero => []
      | .one, .one => [.x t]
      | .one, _ => [.cnot b t hb]
      | _, .one => [.cnot a t ha]
      | _, _ => [.toffoli a b t ha hb]

def stepFlip4 {m : Nat} (s : Fin m → WireState4) : QGate m → Bool
  | .x t => match s t with | .plus => false | _ => true
  | .h _ => false
  | .cnot c t _ => match s t, s c with | .plus, _ => false | _, .one => true | _, _ => false
  | .toffoli a b t _ _ =>
    match s t, s a, s b with
    | .plus, _, _ => false
    | _, .one, .one => true
    | _, _, _ => false

def stepHad4 {m : Nat} (s : Fin m → WireState4) : QGate m → Bool
  | .h t => match s t with | .zero => true | .plus => true | _ => false
  | _ => false

def stepDirty4 {m : Nat} (s : Fin m → WireState4) : QGate m → Bool
  | .x _ => false
  | .h t => match s t with | .one => true | .unknown => true | _ => false
  | .cnot c t _ =>
    match s t, s c with
    | .plus, _ => false
    | _, .plus => true
    | _, .unknown => true
    | _, _ => false
  | .toffoli a b t _ _ =>
    match s t, s a, s b with
    | .plus, _, _ => false
    | _, .zero, _ => false
    | _, _, .zero => false
    | _, .one, .one => false
    | _, _, _ => true

def stepD1_4 {m : Nat} (s : Fin m → WireState4) : QGate m → Bool
  | .x _ => false
  | .h _ => false
  | .cnot c t _ =>
    match s t, s c with
    | .plus, _ => false
    | _, .plus => true
    | _, .unknown => true
    | _, _ => false
  | .toffoli a b t _ _ =>
    match s t, s a, s b with
    | .plus, _, _ => false
    | _, .zero, _ => false
    | _, _, .zero => false
    | _, .one, .one => false
    | _, _, _ => true

def stepD2_4 {m : Nat} (s : Fin m → WireState4) : QGate m → Bool
  | .toffoli a b t _ _ =>
    match s t, s a, s b with
    | .plus, _, _ => false
    | _, .plus, .plus => true
    | _, .plus, .unknown => true
    | _, .unknown, .plus => true
    | _, .unknown, .unknown => true
    | _, _, _ => false
  | _ => false

def stepNewKnd4 {m : Nat} (s : Fin m → WireState4) : QGate m → Nat
  | .toffoli a b t _ _ =>
    match s t, s a, s b with
    | .plus, _, _ => 2
    | _, .one, .plus => 1
    | _, .one, .unknown => 1
    | _, .plus, .one => 1
    | _, .unknown, .one => 1
    | _, _, _ => 2
  | g => gateKind g

def stepNewW1_4 {m : Nat} (s : Fin m → WireState4) : QGate m → Nat
  | .toffoli a b t _ _ =>
    match s t, s a, s b with
    | .plus, _, _ => a.val
    | _, .one, .plus => b.val
    | _, .one, .unknown => b.val
    | _, _, _ => a.val
  | g => gateW1 g

def stepNextState4 {m : Nat} (s : Fin m → WireState4) : QGate m → Fin m → WireState4
  | .x t => match s t with | .plus => s | _ => flipState4 s t
  | .h t => hadState4 s t
  | .cnot c t _ =>
    match s t with
    | .plus => s
    | _ =>
      match s c with
      | .zero => s
      | .one => flipState4 s t
      | _ => dirtyState4 (dirtyState4 s c) t
  | .toffoli a b t _ _ =>
    match s t with
    | .plus => s
    | _ =>
      match s a, s b with
      | .zero, _ => s
      | _, .zero => s
      | .one, .one => flipState4 s t
      | .one, _ => dirtyState4 (dirtyState4 s b) t
      | _, .one => dirtyState4 (dirtyState4 s a) t
      | _, _ => dirtyState4 (dirtyState4 (dirtyState4 s a) b) t

theorem propPlusGates_step {m : Nat} (s : Fin m → WireState4) (g : QGate m) (rest : List (QGate m)) :
    propPlusGates s (g :: rest) = stepOut4 s g ++ propPlusGates (stepNextState4 s g) rest := by
  cases g with
  | x t => cases h : s t <;> simp [propPlusGates, stepOut4, stepNextState4, h]
  | h t => simp [propPlusGates, stepOut4, stepNextState4]
  | cnot c t h => cases ht : s t <;> cases hc : s c <;> simp [propPlusGates, stepOut4, stepNextState4, ht, hc]
  | toffoli a b t ha hb =>
    cases ht : s t <;> cases ha' : s a <;> cases hb' : s b <;>
      simp [propPlusGates, stepOut4, stepNextState4, ht, ha', hb']

private theorem step4_disj {m : Nat} (s : Fin m → WireState4) (g : QGate m) :
    ¬ (stepFlip4 s g = true ∧ stepHad4 s g = true) ∧
    ¬ (stepFlip4 s g = true ∧ stepDirty4 s g = true) ∧
    ¬ (stepHad4 s g = true ∧ stepDirty4 s g = true) := by
  cases g with
  | x t => cases h : s t <;> simp [stepFlip4, stepHad4, stepDirty4, h]
  | h t => cases h : s t <;> simp [stepFlip4, stepHad4, stepDirty4, h]
  | cnot c t _ => cases ht : s t <;> cases hc : s c <;> simp [stepFlip4, stepHad4, stepDirty4, ht, hc]
  | toffoli a b t _ _ =>
    cases ht : s t <;> cases ha : s a <;> cases hb : s b <;>
      simp [stepFlip4, stepHad4, stepDirty4, ht, ha, hb]

private theorem stepNewKnd4_le {m : Nat} (s : Fin m → WireState4) (g : QGate m) :
    stepNewKnd4 s g ≤ 3 := by
  cases g with
  | x _ => simp [stepNewKnd4, gateKind]
  | h _ => simp [stepNewKnd4, gateKind]
  | cnot _ _ _ => simp [stepNewKnd4, gateKind]
  | toffoli a b t _ _ =>
    cases ht : s t <;> cases ha : s a <;> cases hb : s b <;> simp [stepNewKnd4, ht, ha, hb]

private theorem stepNewW1_4_lt {m : Nat} (s : Fin m → WireState4) (g : QGate m) :
    stepNewW1_4 s g < m := by
  cases g with
  | x t => simp [stepNewW1_4, gateW1]
  | h t => simp [stepNewW1_4, gateW1]
  | cnot c _ _ => simp [stepNewW1_4, gateW1]
  | toffoli a b t _ _ =>
    cases ht : s t <;> cases ha : s a <;> cases hb : s b <;>
      simp [stepNewW1_4, ht, ha, hb, a.isLt, b.isLt]

theorem emitDirtyGate4_spec {w : List OutSym} {m : Nat} (B : Nat) (s : Fin m → WireState4) (g : QGate m)
    (hd : stepDirty4 s g = true) (ρ : Regs NR) (p : Nat) (hc : Clean ρ)
    (hK : ρ rCKnd = stepNewKnd4 s g) (h1 : ρ rCW1 = stepNewW1_4 s g)
    (h2 : ρ rCW2 = gateW2 g) (hT : ρ rCWT = gateWT g) (hmB : m ≤ B) :
    Runs w emitFetchedGateClean ρ p ρ p (cb B 500 1) (encodeQuantumGates (stepOut4 s g)) := by
  have emitCNOTHelper : ∀ (x y : Fin m) (hxy : x ≠ y),
      ρ rCKnd = 1 → ρ rCW1 = x.val → ρ rCWT = y.val →
      Runs w emitFetchedGateClean ρ p ρ p (cb B 500 1) (encodeQuantumGates [.cnot x y hxy]) := by
    intro x y hxy hKx h1x hTy
    simp only [encodeQuantumGates, List.append_nil]
    have rD1 := Runs.dec (w := w) rCKnd ρ p
    have hD1 : setR ρ rCKnd (ρ rCKnd - 1) = setR ρ rCKnd 0 := by rw [hKx]
    rw [hD1] at rD1
    have rI1 := Runs.inc (w := w) rCKnd (setR ρ rCKnd 0) p
    have hI1 : setR (setR ρ rCKnd 0) rCKnd ((setR ρ rCKnd 0) rCKnd + 1) = ρ := by
      funext z; by_cases hz : z = rCKnd
      · subst hz; simp [setR, hKx]
      · simp [setR, hz]
    rw [hI1] at rI1
    have rC := emitQCNOT_spec (w := w) B rCW1 rCWT (by decide) (by decide) ρ p hc
      (by rw [h1x]; have := x.isLt; omega) (by rw [hTy]; have := y.isLt; omega)
    rw [h1x, hTy] at rC
    have rIn := rI1.seq rC
    have rIf2 : Runs w (.ifZ rCKnd (.seq (.inc rCKnd) (emitQCNOT rCW1 rCWT))
        (.seq (.dec rCKnd) (.ifZ rCKnd (.seq (.inc rCKnd) (.seq (.inc rCKnd) (emitQToffoli rCW1 rCW2 rCWT)))
          (.seq (.inc rCKnd) (.seq (.inc rCKnd) (emitQH rCWT)))))) (setR ρ rCKnd 0) p ρ p
        (1 + cb B 220 1 + 2) ([] ++ encodeQuantumGate (.cnot x y hxy)) :=
      let ⟨cx, hcx, hex⟩ := rIn; ⟨cx + 2, by omega, .ifZT (by simp [setR]) hex⟩
    have rElse := rD1.seq rIf2
    have rAll : Runs w emitFetchedGateClean ρ p ρ p (2 + (1 + cb B 220 1 + 2) + 4)
        ([] ++ ([] ++ encodeQuantumGate (.cnot x y hxy))) :=
      let ⟨cx, hcx, hex⟩ := rElse; ⟨cx + 4, by omega, .ifZF (by omega) hex⟩
    exact (rAll.mono (by unfold cb; have := one_le_pw B 1; omega)).out (by simp)
  cases g with
  | x t => simp [stepDirty4] at hd
  | h t =>
    simp only [stepOut4, encodeQuantumGates, List.append_nil]
    exact emitFetchedGateClean_spec B (.h t) ρ p hc hK h1 h2 hT hmB
  | cnot c t h =>
    cases ht : s t <;> cases hc' : s c <;> simp [stepDirty4, ht, hc'] at hd
    all_goals
      simp only [stepOut4, ht, hc', encodeQuantumGates, List.append_nil]
      exact emitFetchedGateClean_spec B (.cnot c t h) ρ p hc hK h1 h2 hT hmB
  | toffoli a b t ha hb =>
    cases ht : s t <;> cases ha' : s a <;> cases hb' : s b <;> simp [stepDirty4, ht, ha', hb'] at hd
    all_goals
      simp only [stepOut4, stepNewKnd4, stepNewW1_4, ht, ha', hb', gateWT] at hK h1 hT ⊢
      first
        | exact emitCNOTHelper b t hb hK h1 hT
        | exact emitCNOTHelper a t ha hK h1 hT
        | (simp only [encodeQuantumGates, List.append_nil];
           exact emitFetchedGateClean_spec B (.toffoli a b t ha hb) ρ p hc hK h1 h2 hT hmB)

private theorem setR7_eq (ρ : Regs NR) (r1 r2 r3 r4 r5 r6 r7 : Rg) (v1 v2 v3 v4 v5 v6 v7 : Nat)
    (ρ' : Regs NR)
    (h1 : ρ' r1 = v1) (h2 : ρ' r2 = v2) (h3 : ρ' r3 = v3) (h4 : ρ' r4 = v4)
    (h5 : ρ' r5 = v5) (h6 : ρ' r6 = v6) (h7 : ρ' r7 = v7)
    (hrest : ∀ x, x ≠ r1 → x ≠ r2 → x ≠ r3 → x ≠ r4 → x ≠ r5 → x ≠ r6 → x ≠ r7 → ρ' x = ρ x) :
    ρ' = setR (setR (setR (setR (setR (setR (setR ρ r1 v1) r2 v2) r3 v3) r4 v4) r5 v5) r6 v6) r7 v7 := by
  funext x
  by_cases e7 : x = r7; · subst e7; simp [setR, h7]
  by_cases e6 : x = r6; · subst e6; simp [setR, h6, e7]
  by_cases e5 : x = r5; · subst e5; simp [setR, h5, e7, e6]
  by_cases e4 : x = r4; · subst e4; simp [setR, h4, e7, e6, e5]
  by_cases e3 : x = r3; · subst e3; simp [setR, h3, e7, e6, e5, e4]
  by_cases e2 : x = r2; · subst e2; simp [setR, h2, e7, e6, e5, e4, e3]
  by_cases e1 : x = r1; · subst e1; simp [setR, h1, e7, e6, e5, e4, e3, e2]
  simp [setR, e1, e2, e3, e4, e5, e6, e7, hrest x e1 e2 e3 e4 e5 e6 e7]

theorem computeRewrite4Stmt_spec {w : List OutSym} {m : Nat} (B : Nat)
    (s : Fin m → WireState4) (g : QGate m)
    (ρ : Regs NR) (p : Nat) (hc : Clean ρ)
    (hK : ρ rCKnd = gateKind g) (h1 : ρ rCW1 = gateW1 g) (h2 : ρ rCW2 = gateW2 g)
    (hS1 : ρ rPS1 = stateCode4 (s ⟨gateW1 g, gateW1_lt g⟩))
    (hS2 : ρ rPS2 = stateCode4 (s ⟨gateW2 g, gateW2_lt g⟩))
    (hST : ρ rPST = stateCode4 (s ⟨gateWT g, gateWT_lt g⟩))
    (hFlB : ρ rPFlip ≤ B) (hHdB : ρ rPHad ≤ B) (hDrB : ρ rPDirty ≤ B)
    (hD1B : ρ rPD1 ≤ B) (hD2B : ρ rPD2 ≤ B)
    (hmB : m ≤ B) (hB3 : 3 ≤ B) :
    Runs w computeRewrite4Stmt ρ p
      (setR (setR (setR (setR (setR (setR (setR ρ
        rPFlip (if stepFlip4 s g then 1 else 0))
        rPHad (if stepHad4 s g then 1 else 0))
        rPDirty (if stepDirty4 s g then 1 else 0))
        rPD1 (if stepD1_4 s g then 1 else 0))
        rPD2 (if stepD2_4 s g then 1 else 0))
        rCKnd (stepNewKnd4 s g))
        rCW1 (stepNewW1_4 s g))
      p (cb B 600 2) [] := by
  have rClr1 := clear_spec (w := w) rPFlip ρ p
  let ρ1 := setR ρ rPFlip 0
  have rClr2 := clear_spec (w := w) rPHad ρ1 p
  let ρ2 := setR ρ1 rPHad 0
  have rClr3 := clear_spec (w := w) rPDirty ρ2 p
  let ρ3 := setR ρ2 rPDirty 0
  have rClr4 := clear_spec (w := w) rPD1 ρ3 p
  let ρ4 := setR ρ3 rPD1 0
  have rClr5 := clear_spec (w := w) rPD2 ρ4 p
  let ρ0 := setR ρ4 rPD2 0
  have hc0 : Clean ρ0 :=
    ((((hc.setR rPFlip (by decide) 0).setR rPHad (by decide) 0).setR rPDirty (by decide) 0).setR
      rPD1 (by decide) 0).setR rPD2 (by decide) 0
  have hK0 : ρ0 rCKnd = gateKind g := by dsimp [ρ0, ρ4, ρ3, ρ2, ρ1]; simp [setR_eq_ite, hK]
  have h10 : ρ0 rCW1 = gateW1 g := by dsimp [ρ0, ρ4, ρ3, ρ2, ρ1]; simp [setR_eq_ite, h1]
  have h20 : ρ0 rCW2 = gateW2 g := by dsimp [ρ0, ρ4, ρ3, ρ2, ρ1]; simp [setR_eq_ite, h2]
  have hS10 : ρ0 rPS1 = stateCode4 (s ⟨gateW1 g, gateW1_lt g⟩) := by dsimp [ρ0, ρ4, ρ3, ρ2, ρ1]; simp [setR_eq_ite, hS1]
  have hS20 : ρ0 rPS2 = stateCode4 (s ⟨gateW2 g, gateW2_lt g⟩) := by dsimp [ρ0, ρ4, ρ3, ρ2, ρ1]; simp [setR_eq_ite, hS2]
  have hST0 : ρ0 rPST = stateCode4 (s ⟨gateWT g, gateWT_lt g⟩) := by dsimp [ρ0, ρ4, ρ3, ρ2, ρ1]; simp [setR_eq_ite, hST]
  have hFl0 : ρ0 rPFlip = 0 := by dsimp [ρ0, ρ4, ρ3, ρ2, ρ1]; simp [setR_eq_ite]
  have hHd0 : ρ0 rPHad = 0 := by dsimp [ρ0, ρ4, ρ3, ρ2, ρ1]; simp [setR_eq_ite]
  have hDr0 : ρ0 rPDirty = 0 := by dsimp [ρ0, ρ4, ρ3, ρ2, ρ1]; simp [setR_eq_ite]
  have hD10 : ρ0 rPD1 = 0 := by dsimp [ρ0, ρ4, ρ3, ρ2, ρ1]; simp [setR_eq_ite]
  have hD20 : ρ0 rPD2 = 0 := by dsimp [ρ0, ρ4, ρ3, ρ2, ρ1]; simp
  let tgt := setR (setR (setR (setR (setR (setR (setR ρ
    rPFlip (if stepFlip4 s g then 1 else 0))
    rPHad (if stepHad4 s g then 1 else 0))
    rPDirty (if stepDirty4 s g then 1 else 0))
    rPD1 (if stepD1_4 s g then 1 else 0))
    rPD2 (if stepD2_4 s g then 1 else 0))
    rCKnd (stepNewKnd4 s g))
    rCW1 (stepNewW1_4 s g)
  -- Helper lemmas for atomic actions starting from ρ0
  have mkSkip : stepFlip4 s g = false → stepHad4 s g = false → stepDirty4 s g = false →
      stepD1_4 s g = false → stepD2_4 s g = false →
      stepNewKnd4 s g = gateKind g → stepNewW1_4 s g = gateW1 g →
      Runs w .skip ρ0 p tgt p (cb B 200 2) [] := by
    intro h1' h2' h3' h4' h5' h6' h7'
    have hEq : ρ0 = tgt := by
      dsimp [tgt]
      rw [h1', h2', h3', h4', h5', h6', h7']
      exact setR7_eq ρ rPFlip rPHad rPDirty rPD1 rPD2 rCKnd rCW1 0 0 0 0 0 (gateKind g) (gateW1 g) ρ0
        hFl0 hHd0 hDr0 hD10 hD20 hK0 h10
        (fun x e1 e2 e3 e4 e5 _ _ => by dsimp [ρ0, ρ4, ρ3, ρ2, ρ1]; simp [setR, e1, e2, e3, e4, e5])
    rw [← hEq]; exact ⟨0, Nat.zero_le _, .skip ρ0 p⟩
  have mkFlip : stepFlip4 s g = true → stepHad4 s g = false → stepDirty4 s g = false →
      stepD1_4 s g = false → stepD2_4 s g = false →
      stepNewKnd4 s g = gateKind g → stepNewW1_4 s g = gateW1 g →
      Runs w (.inc rPFlip) ρ0 p tgt p (cb B 200 2) [] := by
    intro h1' h2' h3' h4' h5' h6' h7'
    have r := Runs.inc (w := w) rPFlip ρ0 p
    have hEq : setR ρ0 rPFlip (ρ0 rPFlip + 1) = tgt := by
      dsimp [tgt]; rw [h1', h2', h3', h4', h5', h6', h7']
      exact setR7_eq ρ rPFlip rPHad rPDirty rPD1 rPD2 rCKnd rCW1 1 0 0 0 0 (gateKind g) (gateW1 g) _
        (by simp [setR, hFl0]) (by simp [setR_eq_ite, hHd0]) (by simp [setR_eq_ite, hDr0])
        (by simp [setR_eq_ite, hD10]) (by simp [setR_eq_ite, hD20])
        (by simp [setR_eq_ite, hK0]) (by simp [setR_eq_ite, h10])
        (fun x e1 e2 e3 e4 e5 _ _ => by dsimp [ρ0, ρ4, ρ3, ρ2, ρ1]; simp [setR, e1, e2, e3, e4, e5])
    rw [hEq] at r; exact r.mono (by unfold cb; have := one_le_pw B 2; omega)
  have mkHad : stepFlip4 s g = false → stepHad4 s g = true → stepDirty4 s g = false →
      stepD1_4 s g = false → stepD2_4 s g = false →
      stepNewKnd4 s g = gateKind g → stepNewW1_4 s g = gateW1 g →
      Runs w (.inc rPHad) ρ0 p tgt p (cb B 200 2) [] := by
    intro h1' h2' h3' h4' h5' h6' h7'
    have r := Runs.inc (w := w) rPHad ρ0 p
    have hEq : setR ρ0 rPHad (ρ0 rPHad + 1) = tgt := by
      dsimp [tgt]; rw [h1', h2', h3', h4', h5', h6', h7']
      exact setR7_eq ρ rPFlip rPHad rPDirty rPD1 rPD2 rCKnd rCW1 0 1 0 0 0 (gateKind g) (gateW1 g) _
        (by simp [setR_eq_ite, hFl0]) (by simp [setR, hHd0]) (by simp [setR_eq_ite, hDr0])
        (by simp [setR_eq_ite, hD10]) (by simp [setR_eq_ite, hD20])
        (by simp [setR_eq_ite, hK0]) (by simp [setR_eq_ite, h10])
        (fun x e1 e2 e3 e4 e5 _ _ => by dsimp [ρ0, ρ4, ρ3, ρ2, ρ1]; simp [setR, e1, e2, e3, e4, e5])
    rw [hEq] at r; exact r.mono (by unfold cb; have := one_le_pw B 2; omega)
  have mkDirtyOnly : stepFlip4 s g = false → stepHad4 s g = false → stepDirty4 s g = true →
      stepD1_4 s g = false → stepD2_4 s g = false →
      stepNewKnd4 s g = gateKind g → stepNewW1_4 s g = gateW1 g →
      Runs w (.inc rPDirty) ρ0 p tgt p (cb B 200 2) [] := by
    intro h1' h2' h3' h4' h5' h6' h7'
    have r := Runs.inc (w := w) rPDirty ρ0 p
    have hEq : setR ρ0 rPDirty (ρ0 rPDirty + 1) = tgt := by
      dsimp [tgt]; rw [h1', h2', h3', h4', h5', h6', h7']
      exact setR7_eq ρ rPFlip rPHad rPDirty rPD1 rPD2 rCKnd rCW1 0 0 1 0 0 (gateKind g) (gateW1 g) _
        (by simp [setR_eq_ite, hFl0]) (by simp [setR_eq_ite, hHd0]) (by simp [setR, hDr0])
        (by simp [setR_eq_ite, hD10]) (by simp [setR_eq_ite, hD20])
        (by simp [setR_eq_ite, hK0]) (by simp [setR_eq_ite, h10])
        (fun x e1 e2 e3 e4 e5 _ _ => by dsimp [ρ0, ρ4, ρ3, ρ2, ρ1]; simp [setR, e1, e2, e3, e4, e5])
    rw [hEq] at r; exact r.mono (by unfold cb; have := one_le_pw B 2; omega)
  have mkDirtyD1 : stepFlip4 s g = false → stepHad4 s g = false → stepDirty4 s g = true →
      stepD1_4 s g = true → stepD2_4 s g = false →
      stepNewKnd4 s g = gateKind g → stepNewW1_4 s g = gateW1 g →
      Runs w (.seq (.inc rPDirty) (.inc rPD1)) ρ0 p tgt p (cb B 200 2) [] := by
    intro h1' h2' h3' h4' h5' h6' h7'
    have r := (Runs.inc (w := w) rPDirty ρ0 p).seq (Runs.inc (w := w) rPD1 _ p)
    have hEq : setR (setR ρ0 rPDirty (ρ0 rPDirty + 1)) rPD1 (setR ρ0 rPDirty (ρ0 rPDirty + 1) rPD1 + 1) = tgt := by
      dsimp [tgt]; rw [h1', h2', h3', h4', h5', h6', h7']
      exact setR7_eq ρ rPFlip rPHad rPDirty rPD1 rPD2 rCKnd rCW1 0 0 1 1 0 (gateKind g) (gateW1 g) _
        (by simp [setR_eq_ite, hFl0]) (by simp [setR_eq_ite, hHd0]) (by simp [setR_eq_ite, hDr0])
        (by simp [setR_eq_ite, hD10]) (by simp [setR_eq_ite, hD20])
        (by simp [setR_eq_ite, hK0]) (by simp [setR_eq_ite, h10])
        (fun x e1 e2 e3 e4 e5 _ _ => by dsimp [ρ0, ρ4, ρ3, ρ2, ρ1]; simp [setR, e1, e2, e3, e4, e5])
    rw [hEq] at r; exact (r.mono (by unfold cb; have := one_le_pw B 2; omega)).out (by simp)
  have mkDirtyD12 : stepFlip4 s g = false → stepHad4 s g = false → stepDirty4 s g = true →
      stepD1_4 s g = true → stepD2_4 s g = true →
      stepNewKnd4 s g = gateKind g → stepNewW1_4 s g = gateW1 g →
      Runs w (.seq (.inc rPDirty) (.seq (.inc rPD1) (.inc rPD2))) ρ0 p tgt p (cb B 200 2) [] := by
    intro h1' h2' h3' h4' h5' h6' h7'
    have r := (Runs.inc (w := w) rPDirty ρ0 p).seq
      ((Runs.inc (w := w) rPD1 _ p).seq (Runs.inc (w := w) rPD2 _ p))
    have hEq : setR (setR (setR ρ0 rPDirty (ρ0 rPDirty + 1)) rPD1
        (setR ρ0 rPDirty (ρ0 rPDirty + 1) rPD1 + 1)) rPD2
        (setR (setR ρ0 rPDirty (ρ0 rPDirty + 1)) rPD1
          (setR ρ0 rPDirty (ρ0 rPDirty + 1) rPD1 + 1) rPD2 + 1) = tgt := by
      dsimp [tgt]; rw [h1', h2', h3', h4', h5', h6', h7']
      exact setR7_eq ρ rPFlip rPHad rPDirty rPD1 rPD2 rCKnd rCW1 0 0 1 1 1 (gateKind g) (gateW1 g) _
        (by simp [setR_eq_ite, hFl0]) (by simp [setR_eq_ite, hHd0]) (by simp [setR_eq_ite, hDr0])
        (by simp [setR_eq_ite, hD10]) (by simp [setR_eq_ite, hD20])
        (by simp [setR_eq_ite, hK0]) (by simp [setR_eq_ite, h10])
        (fun x e1 e2 e3 e4 e5 _ _ => by dsimp [ρ0, ρ4, ρ3, ρ2, ρ1]; simp [setR, e1, e2, e3, e4, e5])
    rw [hEq] at r; exact (r.mono (by unfold cb; have := one_le_pw B 2; omega)).out (by simp)
  have mkDecDirtyD1 : gateKind g = 2 →
      stepFlip4 s g = false → stepHad4 s g = false → stepDirty4 s g = true →
      stepD1_4 s g = true → stepD2_4 s g = false →
      stepNewKnd4 s g = 1 → stepNewW1_4 s g = gateW1 g →
      Runs w (.seq (.dec rCKnd) (.seq (.inc rPDirty) (.inc rPD1))) ρ0 p tgt p (cb B 200 2) [] := by
    intro hKg h1' h2' h3' h4' h5' h6' h7'
    have r := (Runs.dec (w := w) rCKnd ρ0 p).seq
      ((Runs.inc (w := w) rPDirty _ p).seq (Runs.inc (w := w) rPD1 _ p))
    have hEq : setR (setR (setR ρ0 rCKnd (ρ0 rCKnd - 1)) rPDirty
        (setR ρ0 rCKnd (ρ0 rCKnd - 1) rPDirty + 1)) rPD1
        (setR (setR ρ0 rCKnd (ρ0 rCKnd - 1)) rPDirty
          (setR ρ0 rCKnd (ρ0 rCKnd - 1) rPDirty + 1) rPD1 + 1) = tgt := by
      dsimp [tgt]; rw [h1', h2', h3', h4', h5', h6', h7']
      exact setR7_eq ρ rPFlip rPHad rPDirty rPD1 rPD2 rCKnd rCW1 0 0 1 1 0 1 (gateW1 g) _
        (by simp [setR_eq_ite, hFl0]) (by simp [setR_eq_ite, hHd0]) (by simp [setR_eq_ite, hDr0])
        (by simp [setR_eq_ite, hD10]) (by simp [setR_eq_ite, hD20])
        (by simp [setR_eq_ite, hK0, hKg]) (by simp [setR_eq_ite, h10])
        (fun x e1 e2 e3 e4 e5 e6 _ => by dsimp [ρ0, ρ4, ρ3, ρ2, ρ1]; simp [setR, e1, e2, e3, e4, e5, e6])
    rw [hEq] at r; exact (r.mono (by unfold cb; have := one_le_pw B 2; omega)).out (by simp)
  have mkDecSwapDirtyD1 : gateKind g = 2 →
      stepFlip4 s g = false → stepHad4 s g = false → stepDirty4 s g = true →
      stepD1_4 s g = true → stepD2_4 s g = false →
      stepNewKnd4 s g = 1 → stepNewW1_4 s g = gateW2 g →
      Runs w (.seq (.dec rCKnd) (.seq (setE rCW1 (.reg rCW2)) (.seq (.inc rPDirty) (.inc rPD1))))
        ρ0 p tgt p (cb B 200 2) [] := by
    intro hKg h1' h2' h3' h4' h5' h6' h7'
    have rD := Runs.dec (w := w) rCKnd ρ0 p
    let ρa := setR ρ0 rCKnd (ρ0 rCKnd - 1)
    have hca : Clean ρa := hc0.setR rCKnd (by decide) _
    let eW2 : Ex NR := .reg rCW2
    have rSw := setE_spec (w := w) B rCW1 (by decide) eW2
      ⟨fun r hr => by simp [eW2, Ex.regs] at hr; subst hr; decide, by simp [eW2, Ex.need]⟩ ρa p hca
      (by simp [eW2, Ex.AllLe, ρa, setR_eq_ite, h20]; have := gateW2_lt g; omega)
      (by simp [ρa, setR_eq_ite, h10]; have := gateW1_lt g; omega)
    have hEv : eW2.eval ρa = gateW2 g := by simp [eW2, Ex.eval, ρa, setR_eq_ite, h20]
    rw [hEv] at rSw
    let ρb := setR ρa rCW1 (gateW2 g)
    have rI := (Runs.inc (w := w) rPDirty ρb p).seq (Runs.inc (w := w) rPD1 _ p)
    have hEq : setR (setR ρb rPDirty (ρb rPDirty + 1)) rPD1
        (setR ρb rPDirty (ρb rPDirty + 1) rPD1 + 1) = tgt := by
      dsimp [tgt]; rw [h1', h2', h3', h4', h5', h6', h7']
      exact setR7_eq ρ rPFlip rPHad rPDirty rPD1 rPD2 rCKnd rCW1 0 0 1 1 0 1 (gateW2 g) _
        (by dsimp [ρb, ρa]; simp [setR_eq_ite, hFl0])
        (by dsimp [ρb, ρa]; simp [setR_eq_ite, hHd0])
        (by dsimp [ρb, ρa]; simp [setR_eq_ite, hDr0])
        (by dsimp [ρb, ρa]; simp [setR_eq_ite, hD10])
        (by dsimp [ρb, ρa]; simp [setR_eq_ite, hD20])
        (by dsimp [ρb, ρa]; simp [setR_eq_ite, hK0, hKg])
        (by dsimp [ρb, ρa]; simp [setR_eq_ite])
        (fun x e1 e2 e3 e4 e5 e6 e7 => by dsimp [ρb, ρa, ρ0, ρ4, ρ3, ρ2, ρ1]; simp [setR, e1, e2, e3, e4, e5, e6, e7])
    rw [hEq] at rI
    have rAll := rD.seq (rSw.seq rI)
    refine (rAll.mono ?_).out (by simp)
    have hsw : cb B (eW2.cc + 20) (max eW2.dd 1) ≤ cb B 40 2 := by
      have h := cb_d (B := B) (c := 40) (d := 1) (d' := 2) (by omega)
      simp [eW2, Ex.cc, Ex.dd, cb] at h ⊢; omega
    unfold cb at hsw ⊢; have := one_le_pw B 2; omega
  -- Now dispatch on g
  let sCnot : Stmt NR := ifEq2 rPST .skip (.ifZ rPS1 .skip (ifEq1 rPS1 (.inc rPFlip) (.seq (.inc rPDirty) (.inc rPD1))))
  let sTof : Stmt NR := ifEq2 rPST .skip (.ifZ rPS1 .skip (.ifZ rPS2 .skip
    (ifEq1 rPS1
      (ifEq1 rPS2 (.inc rPFlip)
        (.seq (.dec rCKnd) (.seq (setE rCW1 (.reg rCW2)) (.seq (.inc rPDirty) (.inc rPD1)))))
      (ifEq1 rPS2 (.seq (.dec rCKnd) (.seq (.inc rPDirty) (.inc rPD1)))
        (.seq (.inc rPDirty) (.seq (.inc rPD1) (.inc rPD2)))))))
  let sHad : Stmt NR := .ifZ rPST (.inc rPHad) (ifEq2 rPST (.inc rPHad) (.inc rPDirty))
  have rMain : Runs w (.ifZ rCKnd (ifEq2 rPST .skip (.inc rPFlip)) (ifEq1 rCKnd sCnot (ifEq2 rCKnd sTof sHad)))
      ρ0 p tgt p (cb B 200 2 + 120) [] := by
    cases g with
    | x t =>
      have hKZ : ρ0 rCKnd = 0 := hK0
      have rB : Runs w (ifEq2 rPST .skip (.inc rPFlip)) ρ0 p tgt p (cb B 200 2 + 24) [] := by
        apply ifEq2_spec
        rw [hST0]; cases ht : s t <;> simp only [gateWT, Fin.eta, ht, stateCode4, ↓reduceIte, show (0 : Nat) ≠ 2 by omega,
          show (1 : Nat) ≠ 2 by omega, show (3 : Nat) ≠ 2 by omega]
        · exact mkFlip (by simp [stepFlip4, ht]) rfl rfl rfl rfl rfl rfl
        · exact mkFlip (by simp [stepFlip4, ht]) rfl rfl rfl rfl rfl rfl
        · exact mkSkip (by simp [stepFlip4, ht]) rfl rfl rfl rfl rfl rfl
        · exact mkFlip (by simp [stepFlip4, ht]) rfl rfl rfl rfl rfl rfl
      obtain ⟨cx, hcx, hex⟩ := rB
      exact ⟨cx + 2, by omega, .ifZT hKZ hex⟩
    | h t =>
      have hKNZ : ρ0 rCKnd ≠ 0 := by rw [hK0]; simp [gateKind]
      have hKNe1 : ρ0 rCKnd ≠ 1 := by rw [hK0]; simp [gateKind]
      have hKNe2 : ρ0 rCKnd ≠ 2 := by rw [hK0]; simp [gateKind]
      have rH : Runs w (.ifZ rPST (.inc rPHad) (ifEq2 rPST (.inc rPHad) (.inc rPDirty)))
          ρ0 p tgt p (cb B 200 2 + 28) [] := by
        cases ht : s t
        · have hZ : ρ0 rPST = 0 := by rw [hST0]; simp [gateWT, Fin.eta, ht, stateCode4]
          obtain ⟨cx, hcx, hex⟩ := mkHad rfl (by simp [stepHad4, ht]) (by simp [stepDirty4, ht]) rfl rfl rfl rfl
          exact ⟨cx + 2, by omega, .ifZT hZ hex⟩
        · have hNZ : ρ0 rPST ≠ 0 := by rw [hST0]; simp [gateWT, Fin.eta, ht, stateCode4]
          have r2 : Runs w (ifEq2 rPST (.inc rPHad) (.inc rPDirty)) ρ0 p tgt p (cb B 200 2 + 24) [] := by
            apply ifEq2_spec
            rw [hST0]; simp only [gateWT, Fin.eta, ht, stateCode4, show (1 : Nat) ≠ 2 by omega, ↓reduceIte]
            exact mkDirtyOnly rfl (by simp [stepHad4, ht]) (by simp [stepDirty4, ht]) rfl rfl rfl rfl
          obtain ⟨cx, hcx, hex⟩ := r2; exact ⟨cx + 4, by omega, .ifZF hNZ hex⟩
        · have hNZ : ρ0 rPST ≠ 0 := by rw [hST0]; simp [gateWT, Fin.eta, ht, stateCode4]
          have r2 : Runs w (ifEq2 rPST (.inc rPHad) (.inc rPDirty)) ρ0 p tgt p (cb B 200 2 + 24) [] := by
            apply ifEq2_spec
            rw [hST0]; simp only [gateWT, Fin.eta, ht, stateCode4, ↓reduceIte]
            exact mkHad rfl (by simp [stepHad4, ht]) (by simp [stepDirty4, ht]) rfl rfl rfl rfl
          obtain ⟨cx, hcx, hex⟩ := r2; exact ⟨cx + 4, by omega, .ifZF hNZ hex⟩
        · have hNZ : ρ0 rPST ≠ 0 := by rw [hST0]; simp [gateWT, Fin.eta, ht, stateCode4]
          have r2 : Runs w (ifEq2 rPST (.inc rPHad) (.inc rPDirty)) ρ0 p tgt p (cb B 200 2 + 24) [] := by
            apply ifEq2_spec
            rw [hST0]; simp only [gateWT, Fin.eta, ht, stateCode4, show (3 : Nat) ≠ 2 by omega, ↓reduceIte]
            exact mkDirtyOnly rfl (by simp [stepHad4, ht]) (by simp [stepDirty4, ht]) rfl rfl rfl rfl
          obtain ⟨cx, hcx, hex⟩ := r2; exact ⟨cx + 4, by omega, .ifZF hNZ hex⟩
      have rIf2 : Runs w (ifEq2 rCKnd sTof sHad) ρ0 p tgt p (cb B 200 2 + 52) [] :=
        (ifEq2_spec (by simp only [hKNe2, ↓reduceIte]; exact rH)).mono (by omega)
      have rIf1 : Runs w (ifEq1 rCKnd sCnot (ifEq2 rCKnd sTof sHad)) ρ0 p tgt p (cb B 200 2 + 64) [] :=
        (ifEq1_spec (by simp only [hKNe1, ↓reduceIte]; exact rIf2)).mono (by omega)
      obtain ⟨cx, hcx, hex⟩ := rIf1
      exact ⟨cx + 4, by omega, .ifZF hKNZ hex⟩
    | cnot c t h =>
      have hKNZ : ρ0 rCKnd ≠ 0 := by rw [hK0]; simp [gateKind]
      have hKEq1 : ρ0 rCKnd = 1 := hK0
      have rC : Runs w (ifEq2 rPST .skip (.ifZ rPS1 .skip (ifEq1 rPS1 (.inc rPFlip) (.seq (.inc rPDirty) (.inc rPD1)))))
          ρ0 p tgt p (cb B 200 2 + 44) [] := by
        apply (ifEq2_spec (c := cb B 200 2 + 16) ?_).mono (by omega)
        rw [hST0]; cases ht : s t <;> simp only [gateWT, Fin.eta, ht, stateCode4, ↓reduceIte,
          show (0 : Nat) ≠ 2 by omega, show (1 : Nat) ≠ 2 by omega, show (3 : Nat) ≠ 2 by omega]
        case plus =>
          exact (mkSkip (by simp [stepFlip4, ht]) rfl (by simp [stepDirty4, ht])
            (by simp [stepD1_4, ht]) rfl rfl rfl).mono (by omega)
        all_goals
          cases hc' : s c
          · have hZ : ρ0 rPS1 = 0 := by rw [hS10]; simp [gateW1, Fin.eta, hc', stateCode4]
            obtain ⟨cx, hcx, hex⟩ := mkSkip (by simp [stepFlip4, ht, hc']) rfl
              (by simp [stepDirty4, ht, hc']) (by simp [stepD1_4, ht, hc']) rfl rfl rfl
            exact ⟨cx + 2, by omega, .ifZT hZ hex⟩
          · have hNZ : ρ0 rPS1 ≠ 0 := by rw [hS10]; simp [gateW1, Fin.eta, hc', stateCode4]
            have r1 : Runs w (ifEq1 rPS1 (.inc rPFlip) (.seq (.inc rPDirty) (.inc rPD1)))
                ρ0 p tgt p (cb B 200 2 + 12) [] :=
              ifEq1_spec (by rw [hS10]; simp only [gateW1, Fin.eta, hc', stateCode4, ↓reduceIte]
                             exact mkFlip (by simp [stepFlip4, ht, hc']) rfl
                               (by simp [stepDirty4, ht, hc']) (by simp [stepD1_4, ht, hc']) rfl rfl rfl)
            obtain ⟨cx, hcx, hex⟩ := r1; exact ⟨cx + 4, by omega, .ifZF hNZ hex⟩
          · have hNZ : ρ0 rPS1 ≠ 0 := by rw [hS10]; simp [gateW1, Fin.eta, hc', stateCode4]
            have r1 : Runs w (ifEq1 rPS1 (.inc rPFlip) (.seq (.inc rPDirty) (.inc rPD1)))
                ρ0 p tgt p (cb B 200 2 + 12) [] :=
              ifEq1_spec (by rw [hS10]; simp only [gateW1, Fin.eta, hc', stateCode4, show (2 : Nat) ≠ 1 by omega, ↓reduceIte]
                             exact mkDirtyD1 (by simp [stepFlip4, ht, hc']) rfl
                               (by simp [stepDirty4, ht, hc']) (by simp [stepD1_4, ht, hc']) rfl rfl rfl)
            obtain ⟨cx, hcx, hex⟩ := r1; exact ⟨cx + 4, by omega, .ifZF hNZ hex⟩
          · have hNZ : ρ0 rPS1 ≠ 0 := by rw [hS10]; simp [gateW1, Fin.eta, hc', stateCode4]
            have r1 : Runs w (ifEq1 rPS1 (.inc rPFlip) (.seq (.inc rPDirty) (.inc rPD1)))
                ρ0 p tgt p (cb B 200 2 + 12) [] :=
              ifEq1_spec (by rw [hS10]; simp only [gateW1, Fin.eta, hc', stateCode4, show (3 : Nat) ≠ 1 by omega, ↓reduceIte]
                             exact mkDirtyD1 (by simp [stepFlip4, ht, hc']) rfl
                               (by simp [stepDirty4, ht, hc']) (by simp [stepD1_4, ht, hc']) rfl rfl rfl)
            obtain ⟨cx, hcx, hex⟩ := r1; exact ⟨cx + 4, by omega, .ifZF hNZ hex⟩
      have rIf1 : Runs w (ifEq1 rCKnd sCnot (ifEq2 rCKnd sTof sHad)) ρ0 p tgt p (cb B 200 2 + 56) [] :=
        (ifEq1_spec (by simp only [hKEq1, ↓reduceIte]; exact rC)).mono (by omega)
      obtain ⟨cx, hcx, hex⟩ := rIf1
      exact ⟨cx + 4, by omega, .ifZF hKNZ hex⟩
    | toffoli a b t ha hb =>
      have hKNZ : ρ0 rCKnd ≠ 0 := by rw [hK0]; simp [gateKind]
      have hKNe1 : ρ0 rCKnd ≠ 1 := by rw [hK0]; simp [gateKind]
      have hKEq2 : ρ0 rCKnd = 2 := hK0
      have rT : Runs w
          (ifEq2 rPST .skip (.ifZ rPS1 .skip (.ifZ rPS2 .skip
            (ifEq1 rPS1
              (ifEq1 rPS2 (.inc rPFlip)
                (.seq (.dec rCKnd) (.seq (setE rCW1 (.reg rCW2)) (.seq (.inc rPDirty) (.inc rPD1)))))
              (ifEq1 rPS2 (.seq (.dec rCKnd) (.seq (.inc rPDirty) (.inc rPD1)))
                (.seq (.inc rPDirty) (.seq (.inc rPD1) (.inc rPD2))))))))
          ρ0 p tgt p (cb B 200 2 + 64) [] := by
        apply (ifEq2_spec (c := cb B 200 2 + 36) ?_).mono (by omega)
        rw [hST0]; cases ht : s t <;> simp only [gateWT, Fin.eta, ht, stateCode4, ↓reduceIte,
          show (0 : Nat) ≠ 2 by omega, show (1 : Nat) ≠ 2 by omega, show (3 : Nat) ≠ 2 by omega]
        case plus =>
          exact (mkSkip (by simp [stepFlip4, ht]) rfl (by simp [stepDirty4, ht])
            (by simp [stepD1_4, ht]) (by simp [stepD2_4, ht])
            (by simp [stepNewKnd4, gateKind, ht]) (by simp [stepNewW1_4, gateW1, ht])).mono (by omega)
        all_goals
          cases ha' : s a
          · have hZ : ρ0 rPS1 = 0 := by rw [hS10]; simp [gateW1, Fin.eta, ha', stateCode4]
            obtain ⟨cx, hcx, hex⟩ := mkSkip (by simp [stepFlip4, ht, ha']) rfl
              (by simp [stepDirty4, ht, ha']) (by simp [stepD1_4, ht, ha']) (by simp [stepD2_4, ht, ha'])
              (by simp [stepNewKnd4, gateKind, ht, ha']) (by simp [stepNewW1_4, gateW1, ht, ha'])
            exact ⟨cx + 2, by omega, .ifZT hZ hex⟩
          all_goals
            have hNZ1 : ρ0 rPS1 ≠ 0 := by rw [hS10]; simp [gateW1, Fin.eta, ha', stateCode4]
            have rS2 : Runs w (.ifZ rPS2 .skip
                (ifEq1 rPS1
                  (ifEq1 rPS2 (.inc rPFlip)
                    (.seq (.dec rCKnd) (.seq (setE rCW1 (.reg rCW2)) (.seq (.inc rPDirty) (.inc rPD1)))))
                  (ifEq1 rPS2 (.seq (.dec rCKnd) (.seq (.inc rPDirty) (.inc rPD1)))
                    (.seq (.inc rPDirty) (.seq (.inc rPD1) (.inc rPD2))))))
                ρ0 p tgt p (cb B 200 2 + 32) [] := by
              cases hb' : s b
              · have hZ2 : ρ0 rPS2 = 0 := by rw [hS20]; simp [gateW2, Fin.eta, hb', stateCode4]
                obtain ⟨cx, hcx, hex⟩ := mkSkip (by simp [stepFlip4, ht, ha', hb']) rfl
                  (by simp [stepDirty4, ht, ha', hb']) (by simp [stepD1_4, ht, ha', hb'])
                  (by simp [stepD2_4, ht, ha', hb']) (by simp [stepNewKnd4, gateKind, ht, ha', hb'])
                  (by simp [stepNewW1_4, gateW1, ht, ha', hb'])
                exact ⟨cx + 2, by omega, .ifZT hZ2 hex⟩
              all_goals
                have hNZ2 : ρ0 rPS2 ≠ 0 := by rw [hS20]; simp [gateW2, Fin.eta, hb', stateCode4]
                have rIn : Runs w (ifEq1 rPS1
                    (ifEq1 rPS2 (.inc rPFlip)
                      (.seq (.dec rCKnd) (.seq (setE rCW1 (.reg rCW2)) (.seq (.inc rPDirty) (.inc rPD1)))))
                    (ifEq1 rPS2 (.seq (.dec rCKnd) (.seq (.inc rPDirty) (.inc rPD1)))
                      (.seq (.inc rPDirty) (.seq (.inc rPD1) (.inc rPD2)))))
                    ρ0 p tgt p (cb B 200 2 + 24) [] := by
                  apply ifEq1_spec
                  rw [hS10]; simp only [gateW1, Fin.eta, ha', stateCode4, ↓reduceIte,
                    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega]
                  apply ifEq1_spec
                  rw [hS20]; simp only [gateW2, Fin.eta, hb', stateCode4, ↓reduceIte,
                    show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega]
                  first
                    | exact mkFlip (by simp [stepFlip4, ht, ha', hb']) rfl
                        (by simp [stepDirty4, ht, ha', hb']) (by simp [stepD1_4, ht, ha', hb'])
                        (by simp [stepD2_4, ht, ha', hb']) (by simp [stepNewKnd4, gateKind, ht, ha', hb'])
                        (by simp [stepNewW1_4, gateW1, ht, ha', hb'])
                    | exact mkDecSwapDirtyD1 rfl (by simp [stepFlip4, ht, ha', hb']) rfl
                        (by simp [stepDirty4, ht, ha', hb']) (by simp [stepD1_4, ht, ha', hb'])
                        (by simp [stepD2_4, ht, ha', hb']) (by simp [stepNewKnd4, ht, ha', hb'])
                        (by simp [stepNewW1_4, gateW2, ht, ha', hb'])
                    | exact mkDecDirtyD1 rfl (by simp [stepFlip4, ht, ha', hb']) rfl
                        (by simp [stepDirty4, ht, ha', hb']) (by simp [stepD1_4, ht, ha', hb'])
                        (by simp [stepD2_4, ht, ha', hb']) (by simp [stepNewKnd4, ht, ha', hb'])
                        (by simp [stepNewW1_4, gateW1, ht, ha', hb'])
                    | exact mkDirtyD12 (by simp [stepFlip4, ht, ha', hb']) rfl
                        (by simp [stepDirty4, ht, ha', hb']) (by simp [stepD1_4, ht, ha', hb'])
                        (by simp [stepD2_4, ht, ha', hb']) (by simp [stepNewKnd4, gateKind, ht, ha', hb'])
                        (by simp [stepNewW1_4, gateW1, ht, ha', hb'])
                obtain ⟨cx, hcx, hex⟩ := rIn; exact ⟨cx + 4, by omega, .ifZF hNZ2 hex⟩
            obtain ⟨cx, hcx, hex⟩ := rS2; exact ⟨cx + 4, by omega, .ifZF hNZ1 hex⟩
      have rIf2 : Runs w (ifEq2 rCKnd sTof sHad) ρ0 p tgt p (cb B 200 2 + 88) [] :=
        (ifEq2_spec (by simp only [hKEq2, ↓reduceIte]; exact rT)).mono (by omega)
      have rIf1 : Runs w (ifEq1 rCKnd sCnot (ifEq2 rCKnd sTof sHad)) ρ0 p tgt p (cb B 200 2 + 100) [] :=
        (ifEq1_spec (by simp only [hKNe1, ↓reduceIte]; exact rIf2)).mono (by omega)
      obtain ⟨cx, hcx, hex⟩ := rIf1
      exact ⟨cx + 4, by omega, .ifZF hKNZ hex⟩
  have hAll := rClr1.seq (rClr2.seq (rClr3.seq (rClr4.seq (rClr5.seq rMain))))
  have h1B : ρ1 rPHad ≤ B := by dsimp [ρ1]; rw [setR_other _ _ (by decide)]; exact hHdB
  have h2B : ρ2 rPDirty ≤ B := by dsimp [ρ2, ρ1]; simp [setR_eq_ite]; exact hDrB
  have h3B : ρ3 rPD1 ≤ B := by dsimp [ρ3, ρ2, ρ1]; simp [setR_eq_ite]; exact hD1B
  have h4B : ρ4 rPD2 ≤ B := by dsimp [ρ4, ρ3, ρ2, ρ1]; simp [setR_eq_ite]; exact hD2B
  refine (hAll.mono ?_).out (by simp)
  unfold cb
  have hB1 : B + 1 ≤ (B + 1) ^ 2 := by
    calc B + 1 = (B + 1) ^ 1 := (Nat.pow_one _).symm
      _ ≤ (B + 1) ^ 2 := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-! ## 3. Single-Pass `BitArrayRM` Emitter (`propPlusEmitter`) & `propPlus_pUniform` -/

def propPlusEmitter : ArrStmt NR :=
  let stepBody : ArrStmt NR :=
    .seq (.base fetchGateStmt)
      (.seq (readWireState4 rCW1 rPS1)
        (.seq (readWireState4 rCW2 rPS2)
          (.seq (readWireState4 rCWT rPST)
            (.seq (.base computeRewrite4Stmt)
              (.seq
                (.seq (.whileDec rPFlip (.seq (.base (emitQX rCWT)) flipTargetStmt4))
                  (.seq (.whileDec rPHad (.seq (.base (emitQH rCWT)) hadTargetStmt4))
                    (.whileDec rPDirty
                      (.seq (.base emitFetchedGateClean)
                        (.seq (.setBit 0 rCWT)
                          (.seq (.whileDec rPD1 (.setBit 0 rCW1))
                                (.whileDec rPD2 (.setBit 0 rCW2))))))))
                (.base (.inc rCIdx)))))))
  .seq (.base (readHdr rCAnc rCOut))
    (.seq (.base (emitQHeader rCAnc rCOut))
      (.seq (.base countGatesStmt)
        (.seq (.base (setE rPMax (.reg rCL)))
          (.seq (.base (setE rPStride (.add (.reg rCL) (.const 1))))
            (.seq (.base (clear rCIdx))
              (.whileDec rCL stepBody))))))

private theorem stepOut4_of_flip {m : Nat} (s : Fin m → WireState4) (g : QGate m)
    (h : stepFlip4 s g = true) :
    stepOut4 s g = [.x ⟨gateWT g, gateWT_lt g⟩] ∧
    stepNextState4 s g = flipState4 s ⟨gateWT g, gateWT_lt g⟩ ∧
    s ⟨gateWT g, gateWT_lt g⟩ ≠ .plus := by
  cases g with
  | x t => cases ht : s t <;> simp [stepFlip4, stepOut4, stepNextState4, gateWT, ht] at h ⊢
  | h t => simp [stepFlip4] at h
  | cnot c t _ =>
    cases ht : s t <;> cases hc : s c <;> simp [stepFlip4, stepOut4, stepNextState4, gateWT, ht, hc] at h ⊢
  | toffoli a b t _ _ =>
    cases ht : s t <;> cases ha : s a <;> cases hb : s b <;>
      simp [stepFlip4, stepOut4, stepNextState4, gateWT, ht, ha, hb] at h ⊢

private theorem stepOut4_of_had {m : Nat} (s : Fin m → WireState4) (g : QGate m)
    (h : stepHad4 s g = true) :
    stepOut4 s g = [.h ⟨gateWT g, gateWT_lt g⟩] ∧
    stepNextState4 s g = hadState4 s ⟨gateWT g, gateWT_lt g⟩ ∧
    (s ⟨gateWT g, gateWT_lt g⟩ = .zero ∨ s ⟨gateWT g, gateWT_lt g⟩ = .plus) := by
  cases g with
  | x _ => simp [stepHad4] at h
  | h t => cases ht : s t <;> simp [stepHad4, stepOut4, stepNextState4, gateWT, ht] at h ⊢
  | cnot _ _ _ => simp [stepHad4] at h
  | toffoli _ _ _ _ _ => simp [stepHad4] at h

private theorem stepOut4_of_drop {m : Nat} (s : Fin m → WireState4) (g : QGate m)
    (hF : stepFlip4 s g = false) (hH : stepHad4 s g = false) (hD : stepDirty4 s g = false) :
    stepOut4 s g = [] ∧ stepNextState4 s g = s := by
  cases g with
  | x t => cases ht : s t <;> simp [stepFlip4, stepHad4, stepDirty4, stepOut4, stepNextState4, ht] at hF hH hD ⊢
  | h t => cases ht : s t <;> simp [stepFlip4, stepHad4, stepDirty4, ht] at hF hH hD
  | cnot c t _ =>
    cases ht : s t <;> cases hc : s c <;>
      simp [stepFlip4, stepHad4, stepDirty4, stepOut4, stepNextState4, ht, hc] at hF hH hD ⊢
  | toffoli a b t _ _ =>
    cases ht : s t <;> cases ha : s a <;> cases hb : s b <;>
      simp [stepFlip4, stepHad4, stepDirty4, stepOut4, stepNextState4, ht, ha, hb] at hF hH hD ⊢

private theorem dirtyState4_comm {m : Nat} (s : Fin m → WireState4) (u v : Fin m) :
    dirtyState4 (dirtyState4 s u) v = dirtyState4 (dirtyState4 s v) u := by
  funext x
  unfold dirtyState4 updState4
  by_cases h1 : x = v <;> by_cases h2 : x = u <;> simp [h1, h2]

private theorem dirtyState4_of_dirty {m : Nat} (anc : Nat) (flips hads : Fin m → Nat) (A : Arrs)
    (g : QGate m) (hD : stepDirty4 (stateOfArr4 anc flips hads A) g = true) :
    let s := stateOfArr4 anc flips hads A
    let wt : Fin m := ⟨gateWT g, gateWT_lt g⟩
    let w1 : Fin m := ⟨stepNewW1_4 s g, stepNewW1_4_lt s g⟩
    let w2 : Fin m := ⟨gateW2 g, gateW2_lt g⟩
    let A1 := setArr A 0 wt.val
    let A2 := if stepD1_4 s g then setArr A1 0 w1.val else A1
    let A3 := if stepD2_4 s g then setArr A2 0 w2.val else A2
    stateOfArr4 anc flips hads A3 = stepNextState4 s g := by
  intro s wt w1 w2 A1 A2 A3
  have hS1 : stateOfArr4 anc flips hads A1 = dirtyState4 s wt :=
    stateOfArr4_dirty anc flips hads A wt
  have hS2 : stateOfArr4 anc flips hads A2 =
      if stepD1_4 s g then dirtyState4 (dirtyState4 s wt) w1 else dirtyState4 s wt := by
    dsimp [A2]; split
    · rw [stateOfArr4_dirty, hS1]
    · exact hS1
  have hS3 : stateOfArr4 anc flips hads A3 =
      if stepD2_4 s g then
        dirtyState4 (if stepD1_4 s g then dirtyState4 (dirtyState4 s wt) w1 else dirtyState4 s wt) w2
      else (if stepD1_4 s g then dirtyState4 (dirtyState4 s wt) w1 else dirtyState4 s wt) := by
    dsimp [A3]; split
    · rw [stateOfArr4_dirty, hS2]
    · exact hS2
  rw [hS3]
  cases g with
  | x t => simp [stepDirty4] at hD
  | h t =>
    cases ht : s t <;> simp [stepDirty4, s, ht] at hD
    all_goals
      funext x
      by_cases hx : x = t <;> simp [stepD1_4, stepD2_4, stepNextState4, hadState4, dirtyState4, updState4, wt, gateWT, ht, WireState4.had, hx]
  | cnot c t h =>
    cases ht : s t <;> cases hc : s c <;> simp [stepDirty4, s, ht, hc] at hD
    all_goals
      simp only [stepD1_4, stepD2_4, stepNextState4, ht, hc, ↓reduceIte, Bool.false_eq_true]
      have hwt : wt = t := Fin.ext rfl
      have hw1 : w1 = c := Fin.ext rfl
      rw [hwt, hw1, dirtyState4_comm]
  | toffoli a b t ha hb =>
    cases ht : s t <;> cases ha' : s a <;> cases hb' : s b <;> simp [stepDirty4, s, ht, ha', hb'] at hD
    all_goals
      simp only [stepD1_4, stepD2_4, stepNextState4, ht, ha', hb', ↓reduceIte, Bool.false_eq_true]
      have hwt : wt = t := Fin.ext rfl
      have hw2 : w2 = b := Fin.ext rfl
      rw [hwt]
      first
        | (have hw1 : w1 = a := by apply Fin.ext; simp [w1, stepNewW1_4, ht, ha', hb'];
           rw [hw1, hw2, dirtyState4_comm s t a, dirtyState4_comm (dirtyState4 s a) t b])
        | (have hw1 : w1 = b := by apply Fin.ext; simp [w1, stepNewW1_4, ht, ha', hb'];
           rw [hw1, dirtyState4_comm])
        | (have hw1 : w1 = a := by apply Fin.ext; simp [w1, stepNewW1_4, ht, ha', hb'];
           rw [hw1, dirtyState4_comm])

abbrev propPlusActionStmt : ArrStmt NR :=
  .seq (.whileDec rPFlip (.seq (.base (emitQX rCWT)) flipTargetStmt4))
    (.seq (.whileDec rPHad (.seq (.base (emitQH rCWT)) hadTargetStmt4))
      (.whileDec rPDirty
        (.seq (.base emitFetchedGateClean)
          (.seq (.setBit 0 rCWT)
            (.seq (.whileDec rPD1 (.setBit 0 rCW1))
                  (.whileDec rPD2 (.setBit 0 rCW2)))))))

private theorem pposBound_le_2pow4 (B : Nat) : pposBound B ≤ 2 * (B + 1) ^ 4 := by
  dsimp [pposBound]
  have hsq : (B + 1) * (B + 1) = (B + 1) ^ 2 := by rw [Nat.pow_succ, Nat.pow_one]
  have h24 : (B + 1) ^ 2 ≤ (B + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  have hmul : (2 * B + 2) * (B + 1) = 2 * ((B + 1) * (B + 1)) := by
    rw [show 2 * B + 2 = 2 * (B + 1) by omega, Nat.mul_assoc]
  omega

/-- Standalone spec for `propPlusActionStmt`: executes the flip / had / dirty / drop branch
    and returns the updated register state, bit arrays, and unary counters. -/
private theorem propPlusAction_spec {w : List OutSym} {m : Nat} (B anc G rem : Nat)
    (flips hads : Fin m → Nat) (A : Arrs) (g : QGate m) (ρe : Regs NR) (p : Nat)
    (hFlipsLe : ∀ u : Fin m, flips u + (rem + 1) ≤ G)
    (hHadsLe : ∀ u : Fin m, hads u + (rem + 1) ≤ G)
    (hInv : ArrInv4 anc (G + 1) flips hads A)
    (hce : Clean ρe)
    (hMax : ρe rPMax = G) (hStr : ρe rPStride = G + 1)
    (hKnd : ρe rCKnd = stepNewKnd4 (stateOfArr4 anc flips hads A) g)
    (hW1 : ρe rCW1 = stepNewW1_4 (stateOfArr4 anc flips hads A) g)
    (hW2 : ρe rCW2 = gateW2 g) (hWT : ρe rCWT = gateWT g)
    (hFl : ρe rPFlip = if stepFlip4 (stateOfArr4 anc flips hads A) g then 1 else 0)
    (hHd : ρe rPHad = if stepHad4 (stateOfArr4 anc flips hads A) g then 1 else 0)
    (hDr : ρe rPDirty = if stepDirty4 (stateOfArr4 anc flips hads A) g then 1 else 0)
    (hD1 : ρe rPD1 = if stepD1_4 (stateOfArr4 anc flips hads A) g then 1 else 0)
    (hD2 : ρe rPD2 = if stepD2_4 (stateOfArr4 anc flips hads A) g then 1 else 0)
    (hPPosB : ρe rPPos ≤ pposBound B) (hPRemB : ρe rPRem ≤ B) (hPParB : ρe rPPar ≤ B)
    (hmB : m ≤ B) (hGB : G + 1 ≤ B) :
    let s := stateOfArr4 anc flips hads A
    ∃ ρf Af flips' hads',
      (∀ u : Fin m, flips' u + rem ≤ G) ∧
      (∀ u : Fin m, hads' u + rem ≤ G) ∧
      ArrInv4 anc (G + 1) flips' hads' Af ∧
      stateOfArr4 anc flips' hads' Af = stepNextState4 s g ∧
      Clean ρf ∧
      (∀ r : Rg, r ≠ rPFlip → r ≠ rPHad → r ≠ rPDirty → r ≠ rPD1 → r ≠ rPD2 →
        r ≠ rPPos → r ≠ rPRem → r ≠ rPPar → ρf r = ρe r) ∧
      ρf rPFlip ≤ B ∧ ρf rPHad ≤ B ∧ ρf rPDirty ≤ B ∧ ρf rPD1 ≤ B ∧ ρf rPD2 ≤ B ∧
      ρf rPPos ≤ pposBound B ∧ ρf rPRem ≤ B ∧ ρf rPPar ≤ B ∧
      ArrRuns w propPlusActionStmt ρe p A ρf p Af (cb B 4000 4) (encodeQuantumGates (stepOut4 s g)) := by
  intro s
  let wt : Fin m := ⟨gateWT g, gateWT_lt g⟩
  let w1' : Fin m := ⟨stepNewW1_4 s g, stepNewW1_4_lt s g⟩
  let w2 : Fin m := ⟨gateW2 g, gateW2_lt g⟩
  have hDisj := step4_disj s g
  by_cases hFlT : stepFlip4 s g = true
  · have hHdF : stepHad4 s g = false := by
      cases h' : stepHad4 s g
      · rfl
      · exact False.elim (hDisj.1 ⟨hFlT, h'⟩)
    have hDrF : stepDirty4 s g = false := by
      cases h' : stepDirty4 s g
      · rfl
      · exact False.elim (hDisj.2.1 ⟨hFlT, h'⟩)
    obtain ⟨hOutX, hNextX, hNotPlus⟩ := stepOut4_of_flip s g hFlT
    have hFlE : ρe rPFlip = 1 := by simp [hFl, s, hFlT]
    let ρe1 := setR ρe rPFlip 0
    have hce1 : Clean ρe1 := hce.setR rPFlip (by decide) 0
    have hWT1 : ρe1 rCWT = wt.val := by dsimp [ρe1, wt]; rw [setR_other _ _ (by decide)]; exact hWT
    have rEmitX := ofRuns (A := A) (emitQX_spec (w := w) B rCWT (by decide) ρe1 p hce1
      (by rw [hWT1]; have := wt.isLt; omega))
    rw [hWT1] at rEmitX
    have rScan := scanSlotStmt_spec (w := w) B anc G false flips hads A
      rCWT rPPar wt hInv (by decide) (by decide) (by decide) (by decide) (by decide)
      ρe1 p hce1 hWT1
      (by dsimp [ρe1]; rw [setR_other _ _ (by decide)]; exact hMax)
      (by dsimp [ρe1]; rw [setR_other _ _ (by decide)]; exact hStr)
      (by dsimp [ρe1]; rw [setR_other _ _ (by decide)]; exact hPPosB)
      (by dsimp [ρe1]; rw [setR_other _ _ (by decide)]; exact hPParB)
      (by dsimp [ρe1]; rw [setR_other _ _ (by decide)]; exact hPRemB)
      hmB hGB
    let pos' := (2 * wt.val) * (G + 1) + flips wt
    let ρf := setR (setR (setR ρe1 rPPos pos') rPPar (flips wt % 2)) rPRem 0
    have hcf : Clean ρf := ((hce1.setR rPPos (by decide) _).setR rPPar (by decide) _).setR rPRem (by decide) _
    have hPos'Le : pos' ≤ pposBound B := by
      dsimp [pos', pposBound]
      have h1 : 2 * wt.val ≤ 2 * B := by have := wt.isLt; omega
      have h2 : flips wt ≤ B := by have := hInv.1 wt; omega
      have h3 := Nat.mul_le_mul h1 (show G + 1 ≤ B + 1 by omega)
      have h4 : (2 * B) * (B + 1) + (B + 1) ≤ (2 * B + 2) * (B + 1) := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
      omega
    let Af := setArr A 1 pos'
    have hPosF : ρf rPPos = pos' := by dsimp [ρf]; simp [setR_eq_ite]
    have rSetBit : ArrRuns w (.setBit 1 rPPos) ρf p A ρf p Af (2 * pposBound B + 3) [] :=
      ⟨2 * ρf rPPos + 3, by rw [hPosF]; omega, by dsimp [Af]; rw [← hPosF]; exact .setBit⟩
    have rBody := rEmitX.seq (rScan.seq rSetBit)
    have hFlF : ρf rPFlip = 0 := by dsimp [ρf, ρe1]; simp [setR_eq_ite]
    have hHd0 : ρf rPHad = 0 := by dsimp [ρf, ρe1]; simp [setR_eq_ite, hHd, s, hHdF]
    have hDr0 : ρf rPDirty = 0 := by dsimp [ρf, ρe1]; simp [setR_eq_ite, hDr, s, hDrF]
    obtain ⟨cx, hcx, hex⟩ := rBody
    have hOutEq : (([.gX] ++ encodeNat wt.val ++ [.sep]) ++ ([] ++ [])) ++ [] = encodeQuantumGates (stepOut4 s g) := by
      rw [hOutX]; simp [encodeQuantumGates, encodeQuantumGate, wt]
    have rW1 : ArrRuns w (.whileDec rPFlip (.seq (.base (emitQX rCWT)) flipTargetStmt4))
        ρe p A ρf p Af (cb B 3500 4) (encodeQuantumGates (stepOut4 s g)) := by
      refine ArrRuns.out (⟨2 + cx + 1 + 2, ?_, .whileDecS hFlE hex (.whileDecZ hFlF)⟩ :
        ArrRuns _ _ _ _ _ _ _ _ (cb B 3500 4) _) hOutEq
      have h14 : (B + 1) ^ 1 ≤ (B + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
      have h24 := pposBound_le_2pow4 B
      unfold cb at hcx ⊢; have := one_le_pw B 4; omega
    have rW2 : ArrRuns w (.whileDec rPHad (.seq (.base (emitQH rCWT)) hadTargetStmt4)) ρf p Af ρf p Af 2 [] :=
      ⟨2, Nat.le_refl _, .whileDecZ hHd0⟩
    have rW3 : ArrRuns w (.whileDec rPDirty (.seq (.base emitFetchedGateClean)
        (.seq (.setBit 0 rCWT) (.seq (.whileDec rPD1 (.setBit 0 rCW1)) (.whileDec rPD2 (.setBit 0 rCW2))))))
        ρf p Af ρf p Af 2 [] :=
      ⟨2, Nat.le_refl _, .whileDecZ hDr0⟩
    refine ⟨ρf, Af, incCnt flips wt, hads, ?_, ?_, ?_, ?_, hcf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u; unfold incCnt; by_cases h : u = wt
      · subst h; simp; have := hFlipsLe wt; omega
      · simp [h]; have := hFlipsLe u; omega
    · intro u; have := hHadsLe u; omega
    · exact arrInv4_flip hInv wt (by have := hFlipsLe wt; omega) hNotPlus
    · rw [stateOfArr4_flip anc (G + 1) flips hads A wt hNotPlus, hNextX]
    · intro r hr1 _ _ _ _ hr6 hr7 hr8; dsimp [ρf, ρe1]; simp [setR, hr1, hr6, hr7, hr8]
    · rw [hFlF]; omega
    · rw [hHd0]; omega
    · rw [hDr0]; omega
    · dsimp [ρf, ρe1]; simp [setR_eq_ite, hD1]; split <;> omega
    · dsimp [ρf, ρe1]; simp [setR_eq_ite, hD2]; split <;> omega
    · rw [hPosF]; exact hPos'Le
    · dsimp [ρf]; simp
    · dsimp [ρf]; simp [setR_eq_ite]; omega
    · exact ArrRuns.out ((rW1.seq (rW2.seq rW3)).mono (by unfold cb; have := one_le_pw B 4; omega)) (by simp)
  · have hFlF : stepFlip4 s g = false := by cases h' : stepFlip4 s g <;> simp_all
    have hFlE : ρe rPFlip = 0 := by simp [hFl, s, hFlF]
    have rW1 : ArrRuns w (.whileDec rPFlip (.seq (.base (emitQX rCWT)) flipTargetStmt4)) ρe p A ρe p A 2 [] :=
      ⟨2, Nat.le_refl _, .whileDecZ hFlE⟩
    by_cases hHdT : stepHad4 s g = true
    · have hDrF : stepDirty4 s g = false := by
        cases h' : stepDirty4 s g
        · rfl
        · exact False.elim (hDisj.2.2 ⟨hHdT, h'⟩)
      obtain ⟨hOutH, hNextH, hZP⟩ := stepOut4_of_had s g hHdT
      have hHdE : ρe rPHad = 1 := by simp [hHd, s, hHdT]
      let ρe1 := setR ρe rPHad 0
      have hce1 : Clean ρe1 := hce.setR rPHad (by decide) 0
      have hWT1 : ρe1 rCWT = wt.val := by dsimp [ρe1, wt]; rw [setR_other _ _ (by decide)]; exact hWT
      have rEmitH := ofRuns (A := A) (emitQH_spec (w := w) B rCWT (by decide) ρe1 p hce1
        (by rw [hWT1]; have := wt.isLt; omega))
      rw [hWT1] at rEmitH
      have rScan := scanSlotStmt_spec (w := w) B anc G true flips hads A
        rCWT rPPar wt hInv (by decide) (by decide) (by decide) (by decide) (by decide)
        ρe1 p hce1 hWT1
        (by dsimp [ρe1]; rw [setR_other _ _ (by decide)]; exact hMax)
        (by dsimp [ρe1]; rw [setR_other _ _ (by decide)]; exact hStr)
        (by dsimp [ρe1]; rw [setR_other _ _ (by decide)]; exact hPPosB)
        (by dsimp [ρe1]; rw [setR_other _ _ (by decide)]; exact hPParB)
        (by dsimp [ρe1]; rw [setR_other _ _ (by decide)]; exact hPRemB)
        hmB hGB
      let pos' := (2 * wt.val + 1) * (G + 1) + hads wt
      let ρf := setR (setR (setR ρe1 rPPos pos') rPPar (hads wt % 2)) rPRem 0
      have hcf : Clean ρf := ((hce1.setR rPPos (by decide) _).setR rPPar (by decide) _).setR rPRem (by decide) _
      have hPos'Le : pos' ≤ pposBound B := by
        dsimp [pos', pposBound]
        have h1 : 2 * wt.val + 1 ≤ 2 * B + 1 := by have := wt.isLt; omega
        have h2 : hads wt ≤ B := by have := hInv.2.1 wt; omega
        have h3 := Nat.mul_le_mul h1 (show G + 1 ≤ B + 1 by omega)
        have h4 : (2 * B + 1) * (B + 1) + (B + 1) = (2 * B + 2) * (B + 1) := by rw [← Nat.succ_mul]
        omega
      let Af := setArr A 1 pos'
      have hPosF : ρf rPPos = pos' := by dsimp [ρf]; simp [setR_eq_ite]
      have rSetBit : ArrRuns w (.setBit 1 rPPos) ρf p A ρf p Af (2 * pposBound B + 3) [] :=
        ⟨2 * ρf rPPos + 3, by rw [hPosF]; omega, by dsimp [Af]; rw [← hPosF]; exact .setBit⟩
      have rBody := rEmitH.seq (rScan.seq rSetBit)
      have hHd0 : ρf rPHad = 0 := by dsimp [ρf, ρe1]; simp [setR_eq_ite]
      have hDr0 : ρf rPDirty = 0 := by dsimp [ρf, ρe1]; simp [setR_eq_ite, hDr, s, hDrF]
      obtain ⟨cx, hcx, hex⟩ := rBody
      have hOutEq : (([.gH] ++ encodeNat wt.val ++ [.sep]) ++ ([] ++ [])) ++ [] = encodeQuantumGates (stepOut4 s g) := by
        rw [hOutH]; simp [encodeQuantumGates, encodeQuantumGate, wt]
      have rW2 : ArrRuns w (.whileDec rPHad (.seq (.base (emitQH rCWT)) hadTargetStmt4))
          ρe p A ρf p Af (cb B 3500 4) (encodeQuantumGates (stepOut4 s g)) := by
        refine ArrRuns.out (⟨2 + cx + 1 + 2, ?_, .whileDecS hHdE hex (.whileDecZ hHd0)⟩ :
          ArrRuns _ _ _ _ _ _ _ _ (cb B 3500 4) _) hOutEq
        have h14 : (B + 1) ^ 1 ≤ (B + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
        have h24 := pposBound_le_2pow4 B
        unfold cb at hcx ⊢; have := one_le_pw B 4; omega
      have rW3 : ArrRuns w (.whileDec rPDirty (.seq (.base emitFetchedGateClean)
          (.seq (.setBit 0 rCWT) (.seq (.whileDec rPD1 (.setBit 0 rCW1)) (.whileDec rPD2 (.setBit 0 rCW2))))))
          ρf p Af ρf p Af 2 [] :=
        ⟨2, Nat.le_refl _, .whileDecZ hDr0⟩
      refine ⟨ρf, Af, flips, incCnt hads wt, ?_, ?_, ?_, ?_, hcf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro u; have := hFlipsLe u; omega
      · intro u; unfold incCnt; by_cases h : u = wt
        · subst h; simp; have := hHadsLe wt; omega
        · simp [h]; have := hHadsLe u; omega
      · exact arrInv4_had hInv wt (by have := hHadsLe wt; omega) hZP
      · rw [stateOfArr4_had hInv wt hZP, hNextH]
      · intro r _ hr2 _ _ _ hr6 hr7 hr8; dsimp [ρf, ρe1]; simp [setR, hr2, hr6, hr7, hr8]
      · dsimp [ρf, ρe1]; simp [setR_eq_ite, hFlE]
      · rw [hHd0]; omega
      · rw [hDr0]; omega
      · dsimp [ρf, ρe1]; simp [setR_eq_ite, hD1]; split <;> omega
      · dsimp [ρf, ρe1]; simp [setR_eq_ite, hD2]; split <;> omega
      · rw [hPosF]; exact hPos'Le
      · dsimp [ρf]; simp
      · dsimp [ρf]; simp [setR_eq_ite]; omega
      · exact ArrRuns.out ((rW1.seq (rW2.seq rW3)).mono (by unfold cb; have := one_le_pw B 4; omega)) (by simp)
    · have hHdF : stepHad4 s g = false := by cases h' : stepHad4 s g <;> simp_all
      have hHdE : ρe rPHad = 0 := by simp [hHd, s, hHdF]
      have rW2 : ArrRuns w (.whileDec rPHad (.seq (.base (emitQH rCWT)) hadTargetStmt4)) ρe p A ρe p A 2 [] :=
        ⟨2, Nat.le_refl _, .whileDecZ hHdE⟩
      by_cases hDrT : stepDirty4 s g = true
      · have hDrE : ρe rPDirty = 1 := by simp [hDr, s, hDrT]
        let ρe1 := setR ρe rPDirty 0
        have hce1 : Clean ρe1 := hce.setR rPDirty (by decide) 0
        have hWT1 : ρe1 rCWT = wt.val := by dsimp [ρe1, wt]; rw [setR_other _ _ (by decide)]; exact hWT
        have hW1_1 : ρe1 rCW1 = w1'.val := by dsimp [ρe1, w1']; rw [setR_other _ _ (by decide)]; exact hW1
        have hW2_1 : ρe1 rCW2 = w2.val := by dsimp [ρe1, w2]; rw [setR_other _ _ (by decide)]; exact hW2
        have rEmit := ofRuns (A := A) (emitDirtyGate4_spec (w := w) B s g hDrT ρe1 p hce1
          (by dsimp [ρe1]; rw [setR_other _ _ (by decide)]; exact hKnd)
          (by dsimp [ρe1]; rw [setR_other _ _ (by decide)]; exact hW1)
          (by dsimp [ρe1]; rw [setR_other _ _ (by decide)]; exact hW2)
          (by dsimp [ρe1]; rw [setR_other _ _ (by decide)]; exact hWT) hmB)
        let A1 := setArr A 0 wt.val
        have hInv1 : ArrInv4 anc (G + 1) flips hads A1 := arrInv4_dirty hInv wt
        have rBitT : ArrRuns w (.setBit 0 rCWT) ρe1 p A ρe1 p A1 (2 * B + 3) [] :=
          ⟨2 * ρe1 rCWT + 3, by rw [hWT1]; have := wt.isLt; omega, by dsimp [A1]; rw [← hWT1]; exact .setBit⟩
        let A2 := if stepD1_4 s g then setArr A1 0 w1'.val else A1
        have hInv2 : ArrInv4 anc (G + 1) flips hads A2 := by
          dsimp [A2]; split
          · exact arrInv4_dirty hInv1 w1'
          · exact hInv1
        let ρe2 := setR ρe1 rPD1 0
        have rBit1 : ArrRuns w (.whileDec rPD1 (.setBit 0 rCW1)) ρe1 p A1 ρe2 p A2 (2 * B + 12) [] := by
          cases hd1 : stepD1_4 s g
          · have hZ : ρe1 rPD1 = 0 := by dsimp [ρe1]; rw [setR_other _ _ (by decide)]; simp [hD1, s, hd1]
            have hEq : ρe2 = ρe1 := setR_of_eq ρe1 rPD1 0 hZ
            dsimp [A2]; simp only [hd1, Bool.false_eq_true, ↓reduceIte]; rw [hEq]
            exact ⟨2, by omega, .whileDecZ hZ⟩
          · have h1 : ρe1 rPD1 = 1 := by dsimp [ρe1]; rw [setR_other _ _ (by decide)]; simp [hD1, s, hd1]
            have hW1_2 : ρe2 rCW1 = w1'.val := by dsimp [ρe2]; rw [setR_other _ _ (by decide)]; exact hW1_1
            have hZ2 : ρe2 rPD1 = 0 := by dsimp [ρe2]; simp [setR]
            dsimp [A2]; simp only [hd1, ↓reduceIte]
            refine ⟨2 + (2 * ρe2 rCW1 + 3) + 1 + 2, by rw [hW1_2]; have := w1'.isLt; omega, ?_⟩
            have hSB : ArrExec w (.setBit 0 rCW1) ρe2 p A1 ρe2 p (setArr A1 0 w1'.val) (2 * ρe2 rCW1 + 3) [] := by
              rw [← hW1_2]; exact .setBit
            exact .whileDecS h1 hSB (.whileDecZ hZ2)
        let A3 := if stepD2_4 s g then setArr A2 0 w2.val else A2
        have hInv3 : ArrInv4 anc (G + 1) flips hads A3 := by
          dsimp [A3]; split
          · exact arrInv4_dirty hInv2 w2
          · exact hInv2
        let ρf := setR ρe2 rPD2 0
        have hcf : Clean ρf := (hce1.setR rPD1 (by decide) 0).setR rPD2 (by decide) 0
        have rBit2 : ArrRuns w (.whileDec rPD2 (.setBit 0 rCW2)) ρe2 p A2 ρf p A3 (2 * B + 12) [] := by
          cases hd2 : stepD2_4 s g
          · have hZ : ρe2 rPD2 = 0 := by
              dsimp [ρe2, ρe1]; rw [setR_other _ _ (by decide), setR_other _ _ (by decide)]; simp [hD2, s, hd2]
            have hEq : ρf = ρe2 := setR_of_eq ρe2 rPD2 0 hZ
            dsimp [A3]; simp only [hd2, Bool.false_eq_true, ↓reduceIte]; rw [hEq]
            exact ⟨2, by omega, .whileDecZ hZ⟩
          · have h1 : ρe2 rPD2 = 1 := by
              dsimp [ρe2, ρe1]; rw [setR_other _ _ (by decide), setR_other _ _ (by decide)]; simp [hD2, s, hd2]
            have hW2_f : ρf rCW2 = w2.val := by
              dsimp [ρf, ρe2]; rw [setR_other _ _ (by decide), setR_other _ _ (by decide)]; exact hW2_1
            have hZf : ρf rPD2 = 0 := by dsimp [ρf]; simp [setR]
            dsimp [A3]; simp only [hd2, ↓reduceIte]
            refine ⟨2 + (2 * ρf rCW2 + 3) + 1 + 2, by rw [hW2_f]; have := w2.isLt; omega, ?_⟩
            have hSB : ArrExec w (.setBit 0 rCW2) ρf p A2 ρf p (setArr A2 0 w2.val) (2 * ρf rCW2 + 3) [] := by
              rw [← hW2_f]; exact .setBit
            exact .whileDecS h1 hSB (.whileDecZ hZf)
        have rBody := rEmit.seq (rBitT.seq (rBit1.seq rBit2))
        have hDr0 : ρf rPDirty = 0 := by dsimp [ρf, ρe2, ρe1]; simp [setR_eq_ite]
        obtain ⟨cx, hcx, hex⟩ := rBody
        have rW3 : ArrRuns w (.whileDec rPDirty (.seq (.base emitFetchedGateClean)
            (.seq (.setBit 0 rCWT) (.seq (.whileDec rPD1 (.setBit 0 rCW1)) (.whileDec rPD2 (.setBit 0 rCW2))))))
            ρe p A ρf p A3 (cb B 3500 4) (encodeQuantumGates (stepOut4 s g)) := by
          refine ArrRuns.out (⟨2 + cx + 1 + 2, ?_, .whileDecS hDrE hex (.whileDecZ hDr0)⟩ :
            ArrRuns _ _ _ _ _ _ _ _ (cb B 3500 4) _) (by simp)
          have h1 : B + 1 ≤ (B + 1) ^ 4 := by
            calc B + 1 = (B + 1) ^ 1 := (Nat.pow_one _).symm
              _ ≤ (B + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
          have h14 : (B + 1) ^ 1 ≤ (B + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
          unfold cb at hcx ⊢; have := one_le_pw B 4; omega
        refine ⟨ρf, A3, flips, hads, ?_, ?_, hInv3, ?_, hcf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro u; have := hFlipsLe u; omega
        · intro u; have := hHadsLe u; omega
        · exact dirtyState4_of_dirty anc flips hads A g hDrT
        · intro r _ _ hr3 hr4 hr5 _ _ _; dsimp [ρf, ρe2, ρe1]; simp [setR, hr3, hr4, hr5]
        · dsimp [ρf, ρe2, ρe1]; simp [setR_eq_ite, hFlE]
        · dsimp [ρf, ρe2, ρe1]; simp [setR_eq_ite, hHdE]
        · rw [hDr0]; omega
        · dsimp [ρf, ρe2]; simp [setR_eq_ite]
        · dsimp [ρf]; simp
        · dsimp [ρf, ρe2, ρe1]; simp [setR_eq_ite]; exact hPPosB
        · dsimp [ρf, ρe2, ρe1]; simp [setR_eq_ite]; exact hPRemB
        · dsimp [ρf, ρe2, ρe1]; simp [setR_eq_ite]; exact hPParB
        · exact ArrRuns.out ((rW1.seq (rW2.seq rW3)).mono (by unfold cb; have := one_le_pw B 4; omega)) (by simp)
      · have hDrF : stepDirty4 s g = false := by cases h' : stepDirty4 s g <;> simp_all
        have hDrE : ρe rPDirty = 0 := by simp [hDr, s, hDrF]
        obtain ⟨hOutDrop, hNextDrop⟩ := stepOut4_of_drop s g hFlF hHdF hDrF
        have rW3 : ArrRuns w (.whileDec rPDirty (.seq (.base emitFetchedGateClean)
            (.seq (.setBit 0 rCWT) (.seq (.whileDec rPD1 (.setBit 0 rCW1)) (.whileDec rPD2 (.setBit 0 rCW2))))))
            ρe p A ρe p A 2 [] :=
          ⟨2, Nat.le_refl _, .whileDecZ hDrE⟩
        refine ⟨ρe, A, flips, hads, ?_, ?_, hInv, hNextDrop.symm, hce, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro u; have := hFlipsLe u; omega
        · intro u; have := hHadsLe u; omega
        · intro r _ _ _ _ _ _ _ _; rfl
        · rw [hFlE]; omega
        · rw [hHdE]; omega
        · rw [hDrE]; omega
        · rw [hD1]; split <;> omega
        · rw [hD2]; split <;> omega
        · exact hPPosB
        · exact hPRemB
        · exact hPParB
        · exact ArrRuns.out ((rW1.seq (rW2.seq rW3)).mono (by unfold cb; have := one_le_pw B 4; omega))
            (by rw [hOutDrop]; simp [encodeQuantumGates])

theorem propPlusEmitter_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (hB : n + c.ancillas + c.gates.length + (encodeQuantumCircuit c).length + 10 ≤ B) :
    ∃ ρ p A', ArrRuns (encodeQuantumCircuit c) propPlusEmitter
      (regs0 NR n) (encodeQuantumCircuit c).length arrs0 ρ p A' (cb B 45000 5)
      (encodeQuantumCircuit (propPlus c)) := by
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
    (by dsimp [ρ1]; simp [setR_eq_ite]; exact regs0_ne_zero n rCL2 (by decide))
    hB
  let ρ2 := setR (setR ρ1 rCL G) rCL2 G
  have hc2 : Clean ρ2 := (hc1.setR rCL (by decide) G).setR rCL2 (by decide) G
  -- 4. rPMax := rCL, rPStride := rCL + 1, clear rCIdx
  let eCL : Ex NR := .reg rCL
  have rMax := setE_spec (w := encodeQuantumCircuit c) B rPMax (by decide) eCL
    ⟨fun r hr => by simp [eCL, Ex.regs] at hr; subst hr; decide, by simp [eCL, Ex.need]⟩
    ρ2 (encodeQuantumCircuit c).length hc2
    (by simp [eCL, Ex.AllLe, ρ2, setR_eq_ite]; omega)
    (by dsimp [ρ2, ρ1]; simp [setR_eq_ite]; rw [regs0_ne_zero n rPMax (by decide)]; omega)
  have hEvCL : eCL.eval ρ2 = G := by simp [eCL, Ex.eval, ρ2, setR_eq_ite]
  rw [hEvCL] at rMax
  let ρ2a := setR ρ2 rPMax G
  have hc2a : Clean ρ2a := hc2.setR rPMax (by decide) G
  let eStr : Ex NR := .add (.reg rCL) (.const 1)
  have rStr := setE_spec (w := encodeQuantumCircuit c) B rPStride (by decide) eStr
    ⟨fun r hr => by simp [eStr, Ex.regs] at hr; subst hr; decide, by simp [eStr, Ex.need]⟩
    ρ2a (encodeQuantumCircuit c).length hc2a
    (by refine ⟨?_, ?_, ?_⟩ <;> simp [Ex.AllLe, Ex.eval, ρ2a, ρ2, setR_eq_ite] <;> omega)
    (by dsimp [ρ2a, ρ2, ρ1]; simp [setR_eq_ite]; rw [regs0_ne_zero n rPStride (by decide)]; omega)
  have hEvStr : eStr.eval ρ2a = G + 1 := by simp [eStr, Ex.eval, ρ2a, ρ2, setR_eq_ite]
  rw [hEvStr] at rStr
  let ρ2b := setR ρ2a rPStride (G + 1)
  have hc2b : Clean ρ2b := hc2a.setR rPStride (by decide) (G + 1)
  have rClrIdx := clear_spec (w := encodeQuantumCircuit c) rCIdx ρ2b (encodeQuantumCircuit c).length
  let ρ3 := setR ρ2b rCIdx 0
  have hc3 : Clean ρ3 := hc2b.setR rCIdx (by decide) 0
  -- 5. Loop invariant over remaining gates `rem`
  let stepBody : ArrStmt NR :=
    .seq (.base fetchGateStmt)
      (.seq (readWireState4 rCW1 rPS1)
        (.seq (readWireState4 rCW2 rPS2)
          (.seq (readWireState4 rCWT rPST)
            (.seq (.base computeRewrite4Stmt)
              (.seq propPlusActionStmt (.base (.inc rCIdx)))))))
  have hLoop : ∀ (rem : Nat) (ρL : Regs NR) (pL : Nat) (A : Arrs) (flips hads : Fin m → Nat),
      rem ≤ G →
      (∀ w : Fin m, flips w + rem ≤ G) →
      (∀ w : Fin m, hads w + rem ≤ G) →
      ArrInv4 c.ancillas (G + 1) flips hads A →
      Clean ρL →
      pL ≤ (encodeQuantumCircuit c).length →
      ρL rCL = rem →
      ρL rCIdx = G - rem →
      ρL rCAnc = c.ancillas →
      ρL rPMax = G →
      ρL rPStride = G + 1 →
      ρL rFL = 0 → ρL rG1 = 0 → ρL rG2 = 0 → ρL rG3 = 0 →
      ρL rCPos = 0 → ρL rCTmp = 0 →
      ρL rCKnd ≤ B → ρL rCW1 ≤ B → ρL rCW2 ≤ B → ρL rCWT ≤ B →
      ρL rPS1 ≤ B → ρL rPS2 ≤ B → ρL rPST ≤ B →
      ρL rPFlip ≤ B → ρL rPHad ≤ B → ρL rPDirty ≤ B → ρL rPD1 ≤ B → ρL rPD2 ≤ B →
      ρL rPPos ≤ pposBound B → ρL rPRem ≤ B → ρL rPPar ≤ B →
      ∃ ρ' p' A', ArrRuns (encodeQuantumCircuit c) (.whileDec rCL stepBody) ρL pL A ρ' p' A'
        (rem * cb B 35000 4 + 2)
        (encodeQuantumGates (propPlusGates (stateOfArr4 c.ancillas flips hads A) (c.gates.drop (G - rem)))) := by
    intro rem
    induction rem with
    | zero =>
      intro ρL pL A flips hads _ _ _ _ _ _ hCL _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      rw [Nat.sub_zero, List.drop_length]
      exact ⟨ρL, pL, A, 2, by omega, .whileDecZ hCL⟩
    | succ rem ih =>
      intro ρL pL A flips hads hRemLe hFlipsLe hHadsLe hInv hcL hpL hCL hIdx hAncL hMaxL hStrL
        hFL hG1 hG2 hG3 hPos hTmp hKndB hW1B hW2B hWTB hS1B hS2B hSTB hFlB hHdB hDrB hD1B hD2B
        hPPosB hPRemB hPParB
      let idx := G - (rem + 1)
      have hIdxLt : idx < c.gates.length := by dsimp [idx, G]; omega
      let g := c.gates[idx]'hIdxLt
      have hDropCons : c.gates.drop idx = g :: c.gates.drop (idx + 1) :=
        List.drop_eq_getElem_cons hIdxLt
      let ρa := setR ρL rCL rem
      have hca : Clean ρa := hcL.setR rCL (by decide) rem
      have hIdxA : ρa rCIdx = idx := by dsimp [ρa, idx]; rw [setR_other _ _ (by decide)]; exact hIdx
      have rFetch := ofRuns (A := A) (fetchGateStmt_spec c B ρa pL hca
        (by dsimp [ρa]; rw [setR_other _ _ (by decide)]; exact hFL)
        (by dsimp [ρa]; rw [setR_other _ _ (by decide)]; exact hG1)
        (by dsimp [ρa]; rw [setR_other _ _ (by decide)]; exact hG2)
        (by dsimp [ρa]; rw [setR_other _ _ (by decide)]; exact hG3)
        (by dsimp [ρa]; rw [setR_other _ _ (by decide)]; exact hPos)
        (by dsimp [ρa]; rw [setR_other _ _ (by decide)]; exact hTmp)
        (by rw [hIdxA]; exact hIdxLt) (by omega)
        (by dsimp [ρa]; rw [setR_other _ _ (by decide)]; exact hKndB)
        (by dsimp [ρa]; rw [setR_other _ _ (by decide)]; exact hW1B)
        (by dsimp [ρa]; rw [setR_other _ _ (by decide)]; exact hW2B)
        (by dsimp [ρa]; rw [setR_other _ _ (by decide)]; exact hWTB) hB)
      let ρb := setR (setR (setR (setR ρa rCKnd (gateKind g)) rCW1 (gateW1 g)) rCW2 (gateW2 g)) rCWT (gateWT g)
      have rFetch : ArrRuns (encodeQuantumCircuit c) (.base fetchGateStmt) ρa pL A ρb
          (encodeQuantumCircuit c).length A (cb B 6000 3) [] := by
        simpa only [ρb, g, hIdxA] using rFetch
      have hcb : Clean ρb := (((hca.setR rCKnd (by decide) _).setR rCW1 (by decide) _).setR rCW2 (by decide) _).setR rCWT (by decide) _
      let w1 : Fin m := ⟨gateW1 g, gateW1_lt g⟩
      let w2 : Fin m := ⟨gateW2 g, gateW2_lt g⟩
      let wt : Fin m := ⟨gateWT g, gateWT_lt g⟩
      let s := stateOfArr4 c.ancillas flips hads A
      obtain ⟨pos1, rem1, par1, hpos1, hrem1, hpar1, rRd1⟩ :=
        readWireState4_spec (w := encodeQuantumCircuit c) B G c.ancillas flips hads A rCW1 rPS1 w1 hInv
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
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
      let ρc := setR (setR (setR (setR ρb rPPos pos1) rPRem rem1) rPPar par1) rPS1 (stateCode4 (s w1))
      have hcc : Clean ρc := (((hcb.setR rPPos (by decide) _).setR rPRem (by decide) _).setR rPPar (by decide) _).setR rPS1 (by decide) _
      obtain ⟨pos2, rem2, par2, hpos2, hrem2, hpar2, rRd2⟩ :=
        readWireState4_spec (w := encodeQuantumCircuit c) B G c.ancillas flips hads A rCW2 rPS2 w2 hInv
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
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
      let ρd := setR (setR (setR (setR ρc rPPos pos2) rPRem rem2) rPPar par2) rPS2 (stateCode4 (s w2))
      have hcd : Clean ρd := (((hcc.setR rPPos (by decide) _).setR rPRem (by decide) _).setR rPPar (by decide) _).setR rPS2 (by decide) _
      obtain ⟨pos3, rem3, par3, hpos3, hrem3, hpar3, rRd3⟩ :=
        readWireState4_spec (w := encodeQuantumCircuit c) B G c.ancillas flips hads A rCWT rPST wt hInv
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          ρd (encodeQuantumCircuit c).length hcd
          (by dsimp [ρd, ρc, ρb, wt]; simp [setR_eq_ite])
          (by dsimp [ρd, ρc, ρb, ρa]; simp [setR_eq_ite]; exact hAncL)
          (by dsimp [ρd, ρc, ρb, ρa]; simp [setR_eq_ite]; exact hMaxL)
          (by dsimp [ρd, ρc, ρb, ρa]; simp [setR_eq_ite]; exact hStrL)
          (by dsimp [ρd]; simp [setR_eq_ite]; exact hpos2)
          (by dsimp [ρd, ρc, ρb, ρa]; simp [setR_eq_ite]; exact hSTB)
          (by dsimp [ρd]; simp [setR_eq_ite]; exact hrem2)
          (by dsimp [ρd]; simp [setR_eq_ite]; exact hpar2)
          hmB hAncB hGB (by omega)
      let ρd2 := setR (setR (setR (setR ρd rPPos pos3) rPRem rem3) rPPar par3) rPST (stateCode4 (s wt))
      have hcd2 : Clean ρd2 := (((hcd.setR rPPos (by decide) _).setR rPRem (by decide) _).setR rPPar (by decide) _).setR rPST (by decide) _
      have rRew := ofRuns (A := A) (computeRewrite4Stmt_spec (w := encodeQuantumCircuit c) B s g
        ρd2 (encodeQuantumCircuit c).length hcd2
        (by dsimp [ρd2, ρd, ρc, ρb]; simp [setR_eq_ite])
        (by dsimp [ρd2, ρd, ρc, ρb]; simp [setR_eq_ite])
        (by dsimp [ρd2, ρd, ρc, ρb]; simp [setR_eq_ite])
        (by dsimp [ρd2, ρd, ρc, w1]; simp [setR_eq_ite])
        (by dsimp [ρd2, ρd, w2]; simp [setR_eq_ite])
        (by simp [ρd2, wt])
        (by dsimp [ρd2, ρd, ρc, ρb, ρa]; simp [setR_eq_ite]; exact hFlB)
        (by dsimp [ρd2, ρd, ρc, ρb, ρa]; simp [setR_eq_ite]; exact hHdB)
        (by dsimp [ρd2, ρd, ρc, ρb, ρa]; simp [setR_eq_ite]; exact hDrB)
        (by dsimp [ρd2, ρd, ρc, ρb, ρa]; simp [setR_eq_ite]; exact hD1B)
        (by dsimp [ρd2, ρd, ρc, ρb, ρa]; simp [setR_eq_ite]; exact hD2B)
        hmB (by omega))
      let ρe := setR (setR (setR (setR (setR (setR (setR ρd2
        rPFlip (if stepFlip4 s g then 1 else 0))
        rPHad (if stepHad4 s g then 1 else 0))
        rPDirty (if stepDirty4 s g then 1 else 0))
        rPD1 (if stepD1_4 s g then 1 else 0))
        rPD2 (if stepD2_4 s g then 1 else 0))
        rCKnd (stepNewKnd4 s g))
        rCW1 (stepNewW1_4 s g)
      have hce : Clean ρe :=
        ((((((hcd2.setR rPFlip (by decide) _).setR rPHad (by decide) _).setR rPDirty (by decide) _).setR
          rPD1 (by decide) _).setR rPD2 (by decide) _).setR rCKnd (by decide) _).setR rCW1 (by decide) _
      obtain ⟨ρf, Af, flips', hads', hFl', hHd', hInv', hSt', hcf, hPres,
        hFlBf, hHdBf, hDrBf, hD1Bf, hD2Bf, hPPosf, hPRemf, hPParf, rAct⟩ :=
        propPlusAction_spec (w := encodeQuantumCircuit c) B c.ancillas G rem flips hads A g
          ρe (encodeQuantumCircuit c).length hFlipsLe hHadsLe hInv hce
          (by dsimp [ρe, ρd2, ρd, ρc, ρb, ρa]; simp [setR_eq_ite]; exact hMaxL)
          (by dsimp [ρe, ρd2, ρd, ρc, ρb, ρa]; simp [setR_eq_ite]; exact hStrL)
          (by dsimp [ρe]; simp [setR_eq_ite]; rfl)
          (by dsimp [ρe]; simp; rfl)
          (by dsimp [ρe, ρd2, ρd, ρc, ρb]; simp [setR_eq_ite])
          (by dsimp [ρe, ρd2, ρd, ρc, ρb]; simp [setR_eq_ite])
          (by dsimp [ρe]; simp [setR_eq_ite]; rfl)
          (by dsimp [ρe]; simp [setR_eq_ite]; rfl)
          (by dsimp [ρe]; simp [setR_eq_ite]; rfl)
          (by dsimp [ρe]; simp [setR_eq_ite]; rfl)
          (by dsimp [ρe]; simp [setR_eq_ite]; rfl)
          (by dsimp [ρe, ρd2]; simp [setR_eq_ite]; exact hpos3)
          (by dsimp [ρe, ρd2]; simp [setR_eq_ite]; exact hrem3)
          (by dsimp [ρe, ρd2]; simp [setR_eq_ite]; exact hpar3)
          hmB hGB
      have rInc := ofRuns (A := Af) (Runs.inc (w := encodeQuantumCircuit c) rCIdx ρf (encodeQuantumCircuit c).length)
      let ρg := setR ρf rCIdx (ρf rCIdx + 1)
      have hcg : Clean ρg := hcf.setR rCIdx (by decide) _
      have rStep := rFetch.seq (rRd1.seq (rRd2.seq (rRd3.seq (rRew.seq (rAct.seq rInc)))))
      have hIdxf : ρf rCIdx = idx := by
        rw [hPres rCIdx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        dsimp [ρe, ρd2, ρd, ρc, ρb, ρa]; simp [setR_eq_ite]; exact hIdx
      obtain ⟨ρend, pend, Aend, rRest⟩ := ih ρg (encodeQuantumCircuit c).length Af flips' hads'
        (by omega) hFl' hHd' hInv' hcg (Nat.le_refl _)
        (by dsimp [ρg]; rw [setR_other _ _ (by decide), hPres rCL (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; dsimp [ρe, ρd2, ρd, ρc, ρb, ρa]; simp [setR_eq_ite])
        (by dsimp [ρg]; simp [setR, hIdxf, idx]; omega)
        (by dsimp [ρg]; rw [setR_other _ _ (by decide), hPres rCAnc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; dsimp [ρe, ρd2, ρd, ρc, ρb, ρa]; simp [setR_eq_ite]; exact hAncL)
        (by dsimp [ρg]; rw [setR_other _ _ (by decide), hPres rPMax (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; dsimp [ρe, ρd2, ρd, ρc, ρb, ρa]; simp [setR_eq_ite]; exact hMaxL)
        (by dsimp [ρg]; rw [setR_other _ _ (by decide), hPres rPStride (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; dsimp [ρe, ρd2, ρd, ρc, ρb, ρa]; simp [setR_eq_ite]; exact hStrL)
        (by dsimp [ρg]; rw [setR_other _ _ (by decide), hPres rFL (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; dsimp [ρe, ρd2, ρd, ρc, ρb, ρa]; simp [setR_eq_ite]; exact hFL)
        (by dsimp [ρg]; rw [setR_other _ _ (by decide), hPres rG1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; dsimp [ρe, ρd2, ρd, ρc, ρb, ρa]; simp [setR_eq_ite]; exact hG1)
        (by dsimp [ρg]; rw [setR_other _ _ (by decide), hPres rG2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; dsimp [ρe, ρd2, ρd, ρc, ρb, ρa]; simp [setR_eq_ite]; exact hG2)
        (by dsimp [ρg]; rw [setR_other _ _ (by decide), hPres rG3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; dsimp [ρe, ρd2, ρd, ρc, ρb, ρa]; simp [setR_eq_ite]; exact hG3)
        (by dsimp [ρg]; rw [setR_other _ _ (by decide), hPres rCPos (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; dsimp [ρe, ρd2, ρd, ρc, ρb, ρa]; simp [setR_eq_ite]; exact hPos)
        (by dsimp [ρg]; rw [setR_other _ _ (by decide), hPres rCTmp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; dsimp [ρe, ρd2, ρd, ρc, ρb, ρa]; simp [setR_eq_ite]; exact hTmp)
        (by dsimp [ρg]; rw [setR_other _ _ (by decide), hPres rCKnd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; dsimp [ρe]; simp [setR_eq_ite]; have := stepNewKnd4_le s g; omega)
        (by dsimp [ρg]; rw [setR_other _ _ (by decide), hPres rCW1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; dsimp [ρe]; simp; have := stepNewW1_4_lt s g; omega)
        (by dsimp [ρg]; rw [setR_other _ _ (by decide), hPres rCW2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; dsimp [ρe, ρd2, ρd, ρc, ρb]; simp [setR_eq_ite]; have := gateW2_lt g; omega)
        (by dsimp [ρg]; rw [setR_other _ _ (by decide), hPres rCWT (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; dsimp [ρe, ρd2, ρd, ρc, ρb]; simp [setR_eq_ite]; have := gateWT_lt g; omega)
        (by dsimp [ρg]; rw [setR_other _ _ (by decide), hPres rPS1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; dsimp [ρe, ρd2, ρd, ρc]; simp [setR_eq_ite]; cases s w1 <;> simp [stateCode4] <;> omega)
        (by dsimp [ρg]; rw [setR_other _ _ (by decide), hPres rPS2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; dsimp [ρe, ρd2, ρd]; simp [setR_eq_ite]; cases s w2 <;> simp [stateCode4] <;> omega)
        (by dsimp [ρg]; rw [setR_other _ _ (by decide), hPres rPST (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; dsimp [ρe, ρd2]; simp [setR_eq_ite]; cases s wt <;> simp [stateCode4] <;> omega)
        (by dsimp [ρg]; rw [setR_other _ _ (by decide)]; exact hFlBf)
        (by dsimp [ρg]; rw [setR_other _ _ (by decide)]; exact hHdBf)
        (by dsimp [ρg]; rw [setR_other _ _ (by decide)]; exact hDrBf)
        (by dsimp [ρg]; rw [setR_other _ _ (by decide)]; exact hD1Bf)
        (by dsimp [ρg]; rw [setR_other _ _ (by decide)]; exact hD2Bf)
        (by dsimp [ρg]; rw [setR_other _ _ (by decide)]; exact hPPosf)
        (by dsimp [ρg]; rw [setR_other _ _ (by decide)]; exact hPRemf)
        (by dsimp [ρg]; rw [setR_other _ _ (by decide)]; exact hPParf)
      obtain ⟨c1, hc1', he1⟩ := rStep
      obtain ⟨c2, hc2', he2⟩ := rRest
      refine ⟨ρend, pend, Aend, ArrRuns.out (⟨2 + c1 + 1 + c2, ?_, .whileDecS hCL he1 he2⟩ :
        ArrRuns _ _ _ _ _ _ _ _ ((rem + 1) * cb B 35000 4 + 2) _) ?_⟩
      · have h34 : cb B 6000 3 ≤ cb B 6000 4 := cb_d (by omega)
        have h24 : cb B 600 2 ≤ cb B 600 4 := cb_d (by omega)
        rw [Nat.succ_mul]
        unfold cb at h34 h24 hc1' hc2' ⊢
        have := one_le_pw B 4
        omega
      · rw [hDropCons, propPlusGates_step, encodeQuantumGates_append, hSt',
            show idx + 1 = G - rem by dsimp [idx]; omega]
        simp
  -- Instantiate loop at rem = G
  obtain ⟨ρ4, p4, A4, hLoopRun⟩ := hLoop G ρ3 (encodeQuantumCircuit c).length arrs0 (fun _ => 0) (fun _ => 0)
    (Nat.le_refl _) (fun _ => by omega) (fun _ => by omega) (arrInv4_init c.ancillas G) hc3 (Nat.le_refl _)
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
    (by dsimp [ρ3, ρ2b, ρ2a, ρ2, ρ1]; simp [setR_eq_ite]; rw [regs0_ne_zero n rPST (by decide)]; omega)
    (by dsimp [ρ3, ρ2b, ρ2a, ρ2, ρ1]; simp [setR_eq_ite]; rw [regs0_ne_zero n rPFlip (by decide)]; omega)
    (by dsimp [ρ3, ρ2b, ρ2a, ρ2, ρ1]; simp [setR_eq_ite]; rw [regs0_ne_zero n rPHad (by decide)]; omega)
    (by dsimp [ρ3, ρ2b, ρ2a, ρ2, ρ1]; simp [setR_eq_ite]; rw [regs0_ne_zero n rPDirty (by decide)]; omega)
    (by dsimp [ρ3, ρ2b, ρ2a, ρ2, ρ1]; simp [setR_eq_ite]; rw [regs0_ne_zero n rPD1 (by decide)]; omega)
    (by dsimp [ρ3, ρ2b, ρ2a, ρ2, ρ1]; simp [setR_eq_ite]; rw [regs0_ne_zero n rPD2 (by decide)]; omega)
    (by dsimp [ρ3, ρ2b, ρ2a, ρ2, ρ1]; simp [setR_eq_ite]; rw [regs0_ne_zero n rPPos (by decide)]; omega)
    (by dsimp [ρ3, ρ2b, ρ2a, ρ2, ρ1]; simp [setR_eq_ite]; rw [regs0_ne_zero n rPRem (by decide)]; omega)
    (by dsimp [ρ3, ρ2b, ρ2a, ρ2, ρ1]; simp [setR_eq_ite]; rw [regs0_ne_zero n rPPar (by decide)]; omega)
  rw [Nat.sub_self, List.drop_zero, stateOfArr4_init] at hLoopRun
  have hAll := (ofRuns rHdr).seq ((ofRuns rEmitHdr).seq ((ofRuns rCnt).seq
    ((ofRuns rMax).seq ((ofRuns rStr).seq ((ofRuns rClrIdx).seq hLoopRun)))))
  have hOutEq : [] ++ (encodeHeader c.ancillas c.output.val ++ ([] ++ ([] ++ ([] ++ ([] ++
      encodeQuantumGates (propPlusGates (initMask4 n c.ancillas) c.gates)))))) =
      encodeQuantumCircuit (propPlus c) := by
    simp [encodeQuantumCircuit, propPlus]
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
  have h7 : G * cb B 35000 4 ≤ cb B 35000 5 := by
    unfold cb
    calc G * (35000 * (B + 1) ^ 4)
        ≤ (B + 1) * (35000 * (B + 1) ^ 4) := Nat.mul_le_mul_right _ (by omega)
      _ = 35000 * (B + 1) ^ 5 := by rw [Nat.mul_left_comm, ← Nat.pow_succ']
  unfold cb at h1 h2 h3 h4 h5 h6 h7 ⊢
  have := one_le_pw B 5
  omega

/-- **HEADLINE P-UNIFORMITY THEOREM (PROVED, ZERO `sorry`).**
    `propPlus` unconditionally preserves `PUniformQuantum` for every P-uniform,
    polynomial-size quantum circuit family. -/
theorem propPlus_pUniform (f : QuantumFamily)
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length)) :
    PUniformQuantum (fun n => propPlus (f n)) := by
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
  have hcost : PolyBounded (fun n => cb (B n) 45000 5) :=
    PolyBounded.mono (fun _ => Nat.le_refl _)
      (PolyBounded.scale 45000 (polyBounded_pow hB1 5))
  unfold PUniformQuantum
  refine arr_polyTime_compose hU propPlusEmitter
    (fun n => encodeQuantumCircuit (propPlus (f n)))
    (fun n => cb (B n) 45000 5) hcost ?_
  intro n
  obtain ⟨ρ, p, A', c, hc, he⟩ :=
    propPlusEmitter_spec (f n) (B n) (by dsimp [B]; have := hlen n; omega)
  exact ⟨ρ, p, A', c, hc, he⟩

/-! ## 4. Composed P-Uniformity & Stronger `UniformP` Theorems -/

theorem reducePlusCascade_pUniform (f : QuantumFamily)
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length)) :
    PUniformQuantum (fun n => reducePlusCascade (f n)) := by
  have h1 : PUniformQuantum (fun n => propPlus (f n)) :=
    propPlus_pUniform f hU hAnc hGates
  have hG1 : PolyBounded (fun n => (propPlus (f n)).gates.length) :=
    PolyBounded.mono (fun n => propPlus_gates_le (f n)) hGates
  have h2 : PUniformQuantum (fun n => cancelCommutingAll (propPlus (f n))) :=
    cancelCommutingAll_pUniform (fun n => propPlus (f n)) h1 hAnc hG1
  have hG2 : PolyBounded (fun n => (cancelCommutingAll (propPlus (f n))).gates.length) :=
    PolyBounded.mono (fun n => cancelCommutingAll_gates_le (propPlus (f n))) hG1
  have h3 : PUniformQuantum (fun n => propPlus (cancelCommutingAll (propPlus (f n)))) :=
    propPlus_pUniform (fun n => cancelCommutingAll (propPlus (f n))) h2 hAnc hG2
  have hG3 : PolyBounded (fun n => (propPlus (cancelCommutingAll (propPlus (f n)))).gates.length) :=
    PolyBounded.mono (fun n => propPlus_gates_le _) hG2
  have h4 : PUniformQuantum (fun n => cancelCommutingAll (propPlus (cancelCommutingAll (propPlus (f n))))) :=
    cancelCommutingAll_pUniform _ h3 hAnc hG3
  have hG4 : PolyBounded (fun n => (cancelCommutingAll (propPlus (cancelCommutingAll (propPlus (f n))))).gates.length) :=
    PolyBounded.mono (fun n => cancelCommutingAll_gates_le _) hG3
  exact reduceH_pUniform _ h4 hAnc hG4

theorem normalizeConePlus_pUniform (f : QuantumFamily)
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length)) :
    PUniformQuantum (fun n => normalizeConePlus (f n)) :=
  pruneBackwardCone_pUniform (fun n => reducePlusCascade (f n))
    (reducePlusCascade_pUniform f hU hAnc hGates)
    hAnc
    (PolyBounded.mono (fun n => reducePlusCascade_gates_le (f n)) hGates)

theorem reducePlusCascade_splitLogToffoli_in_uniformP {L : Language} {f : QuantumFamily}
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hDec : DecidesQuantum f L)
    (hSplit : SplitLogToffoli (fun n => reducePlusCascade (f n))) :
    UniformP L :=
  splitLogToffoli_in_uniformP
    (reducePlusCascade_pUniform f hU hAnc hGates)
    hAnc
    (PolyBounded.mono (fun n => reducePlusCascade_gates_le (f n)) hGates)
    (reducePlusCascade_decides hDec)
    hSplit

theorem reducePlusCascade_logH_in_uniformP {L : Language} {f : QuantumFamily}
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hDec : DecidesQuantum f L)
    (hLogH : LogHadamard (fun n => reducePlusCascade (f n))) :
    UniformP L :=
  LogHUniform.simAcceptTMGap (fun n => reducePlusCascade (f n)) L
    (reducePlusCascade_pUniform f hU hAnc hGates)
    hAnc
    (PolyBounded.mono (fun n => reducePlusCascade_gates_le (f n)) hGates)
    (reducePlusCascade_decides hDec)
    hLogH

theorem normalizeConePlus_splitLogToffoli_in_uniformP {L : Language} {f : QuantumFamily}
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hDec : DecidesQuantum f L)
    (hSplit : SplitLogToffoli (fun n => normalizeConePlus (f n))) :
    UniformP L :=
  splitLogToffoli_in_uniformP
    (normalizeConePlus_pUniform f hU hAnc hGates)
    hAnc
    (PolyBounded.mono (fun n => normalizeConePlus_gates_le (f n)) hGates)
    (normalizeConePlus_decides hDec)
    hSplit

theorem normalizeConePlus_logH_in_uniformP {L : Language} {f : QuantumFamily}
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hDec : DecidesQuantum f L)
    (hLogH : LogHadamard (fun n => normalizeConePlus (f n))) :
    UniformP L :=
  LogHUniform.simAcceptTMGap (fun n => normalizeConePlus (f n)) L
    (normalizeConePlus_pUniform f hU hAnc hGates)
    hAnc
    (PolyBounded.mono (fun n => normalizeConePlus_gates_le (f n)) hGates)
    (normalizeConePlus_decides hDec)
    hLogH

/-! ## 5. Strict-Separation Witness (`conePlusWitnessFamily`) -/

/-- One 4-gate Toffoli/Hadamard block: `[Toffoli a0 a1 a2, H a0, Toffoli a0 a1 a2, H a1]`. -/
def repeatPlusBlock {m : Nat} (a0 a1 a2 : Fin m) (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) :
    Nat → List (QGate m)
  | 0 => []
  | k + 1 =>
    [.toffoli a0 a1 a2 h02 h12, .h a0, .toffoli a0 a1 a2 h02 h12, .h a1] ++
      repeatPlusBlock a0 a1 a2 h02 h12 k

/-- One 2-gate Hadamard pair `[H a0, H a1]` remaining after `propPlus` deletes all Toffolis. -/
def repeatH01 {m : Nat} (a0 a1 : Fin m) : Nat → List (QGate m)
  | 0 => []
  | k + 1 => [.h a0, .h a1] ++ repeatH01 a0 a1 k

private theorem fin3_ne {n : Nat} {i j : Nat} (hi : i < n + 3) (hj : j < n + 3) (hij : i ≠ j) :
    (⟨i, hi⟩ : Fin (n + 3)) ≠ ⟨j, hj⟩ := by
  intro h; exact hij (congrArg Fin.val h)

/-- Explicit P-uniform poly-size strict-separation witness defeating `normalizeConeH`,
    `normalizeConeHT`, `normalizeConeBasisHT`, `normalizeConeCommute`, AND `normalizeConeCascade`
    simultaneously, while collapsing to `[.x a2]` under `normalizeConePlus`. -/
def conePlusWitnessFamily : QuantumFamily := fun n =>
  let a0 : Fin (n + 3) := ⟨0, by omega⟩
  let a1 : Fin (n + 3) := ⟨1, by omega⟩
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  let h02 : a0 ≠ a2 := fin3_ne (by omega) (by omega) (by omega)
  let h12 : a1 ≠ a2 := fin3_ne (by omega) (by omega) (by omega)
  { ancillas := 3
    gates := [.h a0, .h a1, .h a2] ++ repeatPlusBlock a0 a1 a2 h02 h12 (2 * n) ++
             [.toffoli a0 a1 a2 h02 h12, .h a2, .x a2]
    output := a2 }

def conePlusWitnessLang : Language := fun _ => True

private theorem toffoliCount_append_local {m : Nat} (a b : List (QGate m)) :
    toffoliCount (a ++ b) = toffoliCount a + toffoliCount b := by
  induction a with
  | nil => simp [toffoliCount]
  | cons g rest ih => cases g <;> simp [toffoliCount, ih] <;> omega

private theorem hCount_append_local {m : Nat} (a b : List (QGate m)) :
    hCount (a ++ b) = hCount a + hCount b := by
  induction a with
  | nil => simp [hCount]
  | cons g rest ih => cases g <;> simp [hCount, ih] <;> omega

private theorem repeatPlusBlock_counts {m : Nat} (a0 a1 a2 : Fin m) (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) :
    ∀ k, hCount (repeatPlusBlock a0 a1 a2 h02 h12 k) = 2 * k ∧
         toffoliCount (repeatPlusBlock a0 a1 a2 h02 h12 k) = 2 * k := by
  intro k
  induction k with
  | zero => simp [repeatPlusBlock, hCount, toffoliCount]
  | succ k ih =>
    simp only [repeatPlusBlock, hCount_append_local, toffoliCount_append_local, hCount, toffoliCount]
    omega

theorem conePlusWitnessFamily_counts (n : Nat) :
    hCount (conePlusWitnessFamily n).gates = 4 * n + 4 ∧
    toffoliCount (conePlusWitnessFamily n).gates = 4 * n + 1 ∧
    postHToffoliCount (conePlusWitnessFamily n) = 4 * n + 1 := by
  let a0 : Fin (n + 3) := ⟨0, by omega⟩
  let a1 : Fin (n + 3) := ⟨1, by omega⟩
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  have h02 : a0 ≠ a2 := fin3_ne (by omega) (by omega) (by omega)
  have h12 : a1 ≠ a2 := fin3_ne (by omega) (by omega) (by omega)
  have hrc := repeatPlusBlock_counts a0 a1 a2 h02 h12 (2 * n)
  refine ⟨?_, ?_, ?_⟩
  · show hCount ([.h a0, .h a1, .h a2] ++ repeatPlusBlock a0 a1 a2 h02 h12 (2 * n) ++
      [.toffoli a0 a1 a2 h02 h12, .h a2, .x a2]) = 4 * n + 4
    simp only [hCount_append_local, hCount, hrc.1]; omega
  · show toffoliCount ([.h a0, .h a1, .h a2] ++ repeatPlusBlock a0 a1 a2 h02 h12 (2 * n) ++
      [.toffoli a0 a1 a2 h02 h12, .h a2, .x a2]) = 4 * n + 1
    simp only [toffoliCount_append_local, toffoliCount, hrc.2]; omega
  · unfold postHToffoliCount
    show toffoliCount (splitAtFirstH ([.h a0, .h a1, .h a2] ++
      repeatPlusBlock a0 a1 a2 h02 h12 (2 * n) ++ [.toffoli a0 a1 a2 h02 h12, .h a2, .x a2])).2 = 4 * n + 1
    simp only [List.cons_append, splitAtFirstH, toffoliCount, toffoliCount_append_local, hrc.2]; omega

/-! ### Exact Invariance under `propBasis`, `elimZeroCtrl`, `cancelAdjT`, `cancelCommuting`, `cancelCommutingAll`, `reduceH`, `pruneBackwardCone` -/

private theorem repeatPlusBlock_last {m : Nat} (a0 a1 a2 : Fin m) (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) :
    ∀ k, ∃ pre, repeatPlusBlock a0 a1 a2 h02 h12 (k + 1) = pre ++ [.h a1] := by
  intro k
  induction k with
  | zero =>
    exact ⟨[.toffoli a0 a1 a2 h02 h12, .h a0, .toffoli a0 a1 a2 h02 h12], by simp [repeatPlusBlock]⟩
  | succ j ih =>
    obtain ⟨pre, hpre⟩ := ih
    refine ⟨[.toffoli a0 a1 a2 h02 h12, .h a0, .toffoli a0 a1 a2 h02 h12, .h a1] ++ pre, ?_⟩
    rw [repeatPlusBlock, hpre, List.append_assoc]

private theorem propBasisGates_repeatPlusBlock_unknown {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) (tail : List (QGate m)) :
    ∀ k (s : Fin m → WireState), s a0 = .unknown → s a1 = .unknown → s a2 = .unknown →
      propBasisGates s (repeatPlusBlock a0 a1 a2 h02 h12 k ++ tail) =
        repeatPlusBlock a0 a1 a2 h02 h12 k ++ propBasisGates s tail := by
  intro k
  induction k with
  | zero => intro s _ _ _; rfl
  | succ k ih =>
    intro s h0 h1 h2
    have hdu0 : dirtyState s a0 = s := by
      funext w; unfold dirtyState updState; by_cases h : w = a0 <;> simp [h, h0]
    have hdu1 : dirtyState s a1 = s := by
      funext w; unfold dirtyState updState; by_cases h : w = a1 <;> simp [h, h1]
    have hdu2 : dirtyState s a2 = s := by
      funext w; unfold dirtyState updState; by_cases h : w = a2 <;> simp [h, h2]
    simp only [repeatPlusBlock, List.cons_append, List.nil_append,
      propBasisGates, h0, h1, hdu0, hdu1, hdu2]
    rw [ih s h0 h1 h2]

theorem propBasis_conePlusWitnessFamily (n : Nat) :
    propBasis (conePlusWitnessFamily n) = conePlusWitnessFamily n := by
  let a0 : Fin (n + 3) := ⟨0, by omega⟩
  let a1 : Fin (n + 3) := ⟨1, by omega⟩
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  have h02 : a0 ≠ a2 := fin3_ne (by omega) (by omega) (by omega)
  have h12 : a1 ≠ a2 := fin3_ne (by omega) (by omega) (by omega)
  have h01 : a0 ≠ a1 := fin3_ne (by omega) (by omega) (by omega)
  unfold propBasis conePlusWitnessFamily
  congr 1
  dsimp only
  simp only [List.cons_append, List.nil_append, propBasisGates]
  let s3 := dirtyState (dirtyState (dirtyState (initBasisMask n 3) a0) a1) a2
  have hs0 : s3 a0 = .unknown := by simp [s3, dirtyState, updState, h01, h02]
  have hs1 : s3 a1 = .unknown := by simp [s3, dirtyState, updState, h12]
  have hs2 : s3 a2 = .unknown := by simp [s3, dirtyState, updState]
  have htail : propBasisGates s3 [.toffoli a0 a1 a2 h02 h12, .h a2, .x a2] =
      [.toffoli a0 a1 a2 h02 h12, .h a2, .x a2] := by
    simp [propBasisGates, hs0, hs1]
  have hstep := propBasisGates_repeatPlusBlock_unknown a0 a1 a2 h02 h12
    [.toffoli a0 a1 a2 h02 h12, .h a2, .x a2] (2 * n) s3 hs0 hs1 hs2
  rw [htail] at hstep
  change QGate.h a0 :: QGate.h a1 :: QGate.h a2 ::
    propBasisGates s3 (repeatPlusBlock a0 a1 a2 h02 h12 (2 * n) ++ [.toffoli a0 a1 a2 h02 h12, .h a2, .x a2]) = _
  rw [hstep]

private theorem elimZeroCtrl_repeatPlusBlock_dirty {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) (tail : List (QGate m)) :
    ∀ k (zero : Fin m → Bool), zero a0 = false → zero a1 = false → zero a2 = false →
      elimZeroCtrl zero (repeatPlusBlock a0 a1 a2 h02 h12 k ++ tail) =
        repeatPlusBlock a0 a1 a2 h02 h12 k ++ elimZeroCtrl zero tail := by
  intro k
  induction k with
  | zero => intro z _ _ _; rfl
  | succ k ih =>
    intro z h0 h1 h2
    have hdu0 : clearMask z a0 = z := by
      funext w; unfold clearMask; by_cases h : w = a0 <;> simp [h, h0]
    have hdu1 : clearMask z a1 = z := by
      funext w; unfold clearMask; by_cases h : w = a1 <;> simp [h, h1]
    have hdu2 : clearMask z a2 = z := by
      funext w; unfold clearMask; by_cases h : w = a2 <;> simp [h, h2]
    simp only [repeatPlusBlock, List.cons_append, List.nil_append,
      elimZeroCtrl, h0, h1, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hdu0, hdu1, hdu2]
    rw [ih z h0 h1 h2]

theorem elimZeroCtrl_conePlusWitnessFamily (n : Nat) :
    elimZeroCtrl (initZeroMask n 3) (conePlusWitnessFamily n).gates = (conePlusWitnessFamily n).gates := by
  let a0 : Fin (n + 3) := ⟨0, by omega⟩
  let a1 : Fin (n + 3) := ⟨1, by omega⟩
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  have h02 : a0 ≠ a2 := fin3_ne (by omega) (by omega) (by omega)
  have h12 : a1 ≠ a2 := fin3_ne (by omega) (by omega) (by omega)
  have h01 : a0 ≠ a1 := fin3_ne (by omega) (by omega) (by omega)
  unfold conePlusWitnessFamily
  dsimp only
  simp only [List.cons_append, List.nil_append, elimZeroCtrl]
  let z3 := clearMask (clearMask (clearMask (initZeroMask n 3) a0) a1) a2
  have hz0 : z3 a0 = false := by simp [z3, clearMask, h01, h02]
  have hz1 : z3 a1 = false := by simp [z3, clearMask, h12]
  have hz2 : z3 a2 = false := by simp [z3, clearMask]
  have htail : elimZeroCtrl z3 [.toffoli a0 a1 a2 h02 h12, .h a2, .x a2] =
      [.toffoli a0 a1 a2 h02 h12, .h a2, .x a2] := by
    simp [elimZeroCtrl, hz0, hz1]
  have hstep := elimZeroCtrl_repeatPlusBlock_dirty a0 a1 a2 h02 h12
    [.toffoli a0 a1 a2 h02 h12, .h a2, .x a2] (2 * n) z3 hz0 hz1 hz2
  rw [htail] at hstep
  change QGate.h a0 :: QGate.h a1 :: QGate.h a2 ::
    elimZeroCtrl z3 (repeatPlusBlock a0 a1 a2 h02 h12 (2 * n) ++ [.toffoli a0 a1 a2 h02 h12, .h a2, .x a2]) = _
  rw [hstep]

private theorem cancelAdjTAux_repeatPlusBlock {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) (tail : List (QGate m)) :
    ∀ k (acc : List (QGate m)),
      (∀ a' b' t' ha' hb', acc.head? ≠ some (.toffoli a' b' t' ha' hb')) →
      cancelAdjTAux acc (repeatPlusBlock a0 a1 a2 h02 h12 k ++ tail) =
        cancelAdjTAux ((repeatPlusBlock a0 a1 a2 h02 h12 k).reverse ++ acc) tail := by
  intro k
  induction k with
  | zero => intro acc _; simp [repeatPlusBlock]
  | succ k ih =>
    intro acc hhd
    have hstep1 : cancelAdjTAux acc (.toffoli a0 a1 a2 h02 h12 :: .h a0 :: .toffoli a0 a1 a2 h02 h12 :: .h a1 ::
        (repeatPlusBlock a0 a1 a2 h02 h12 k ++ tail)) =
        cancelAdjTAux (.h a1 :: .toffoli a0 a1 a2 h02 h12 :: .h a0 :: .toffoli a0 a1 a2 h02 h12 :: acc)
          (repeatPlusBlock a0 a1 a2 h02 h12 k ++ tail) := by
      cases acc with
      | nil => rfl
      | cons g rest =>
        cases g with
        | x _ => rfl
        | h _ => rfl
        | cnot _ _ _ => rfl
        | toffoli a' b' t' ha' hb' => exact absurd rfl (hhd a' b' t' ha' hb')
    simp only [repeatPlusBlock, List.cons_append, List.nil_append]
    rw [hstep1, ih _ (by intro _ _ _ _ _; simp)]
    simp

theorem cancelAdjT_conePlusWitnessFamily (n : Nat) :
    cancelAdjT (conePlusWitnessFamily n).gates = (conePlusWitnessFamily n).gates := by
  let a0 : Fin (n + 3) := ⟨0, by omega⟩
  let a1 : Fin (n + 3) := ⟨1, by omega⟩
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  have h02 : a0 ≠ a2 := fin3_ne (by omega) (by omega) (by omega)
  have h12 : a1 ≠ a2 := fin3_ne (by omega) (by omega) (by omega)
  unfold cancelAdjT conePlusWitnessFamily
  dsimp only
  simp only [List.cons_append, List.nil_append, cancelAdjTAux]
  rw [cancelAdjTAux_repeatPlusBlock a0 a1 a2 h02 h12 _ (2 * n) [QGate.h a2, QGate.h a1, QGate.h a0]
    (by intro _ _ _ _ _; simp)]
  have hhd : ∀ a' b' t' ha' hb',
      ((repeatPlusBlock a0 a1 a2 h02 h12 (2 * n)).reverse ++ [QGate.h a2, QGate.h a1, QGate.h a0]).head? ≠
      some (.toffoli a' b' t' ha' hb') := by
    cases hn : 2 * n with
    | zero => intro _ _ _ _ _; simp [repeatPlusBlock]
    | succ k' =>
      obtain ⟨pre, hpre⟩ := repeatPlusBlock_last a0 a1 a2 h02 h12 k'
      rw [hpre, List.reverse_append]; intro _ _ _ _ _; simp
  generalize hacc : (repeatPlusBlock a0 a1 a2 h02 h12 (2 * n)).reverse ++ [QGate.h a2, QGate.h a1, QGate.h a0] = acc at hhd ⊢
  cases acc with
  | nil => simp at hacc
  | cons g rest =>
    have hfin : cancelAdjTAux (g :: rest) [.toffoli a0 a1 a2 h02 h12, .h a2, .x a2] =
        (g :: rest).reverse ++ [.toffoli a0 a1 a2 h02 h12, .h a2, .x a2] := by
      cases g with
      | toffoli a' b' t' ha' hb' => exact absurd rfl (hhd a' b' t' ha' hb')
      | x _ | h _ | cnot _ _ _ => simp [cancelAdjTAux, sameQGate]
    rw [hfin, ← hacc]
    simp only [List.reverse_append, List.reverse_reverse, List.reverse_cons, List.reverse_nil, List.nil_append, List.append_assoc]; rfl

private theorem tryCancelCommAll_h_blocked_by_toffoli {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) (w : Fin m) (hw : w = a0 ∨ w = a1 ∨ w = a2) (rest : List (QGate m)) :
    tryCancelCommAll (.h w) (.toffoli a0 a1 a2 h02 h12 :: rest) = none := by
  have hnc : gatesCommute (.toffoli a0 a1 a2 h02 h12) (.h w) = false := by
    rcases hw with rfl | rfl | rfl <;> simp [gatesCommute, gateTouches]
  simp [tryCancelCommAll, sameQGateAll, hnc]

private theorem tryCancelCommAll_toffoli_blocked_by_h {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) (w : Fin m) (hw : w = a0 ∨ w = a1 ∨ w = a2) (rest : List (QGate m)) :
    tryCancelCommAll (.toffoli a0 a1 a2 h02 h12) (.h w :: rest) = none := by
  have hnc : gatesCommute (.h w) (.toffoli a0 a1 a2 h02 h12) = false := by
    rcases hw with rfl | rfl | rfl <;> simp [gatesCommute, gateTouches]
  simp [tryCancelCommAll, sameQGateAll, hnc]

private theorem tryCancelComm_toffoli_blocked_by_h {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) (w : Fin m) (hw : w = a0 ∨ w = a1 ∨ w = a2) (rest : List (QGate m)) :
    tryCancelComm (.toffoli a0 a1 a2 h02 h12) (.h w :: rest) = none := by
  have hnc : gatesCommute (.h w) (.toffoli a0 a1 a2 h02 h12) = false := by
    rcases hw with rfl | rfl | rfl <;> simp [gatesCommute, gateTouches]
  simp [tryCancelComm, sameQGate, hnc]

private theorem tryCancelComm_h_none {m : Nat} (w : Fin m) (acc : List (QGate m)) :
    tryCancelComm (.h w) acc = none := by
  induction acc with
  | nil => rfl
  | cons g rest ih =>
    simp only [tryCancelComm, sameQGate]
    cases gatesCommute g (.h w)
    · rfl
    · simp [ih]

private theorem cancelCommutingAllAux_repeatPlusBlock {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) (tail : List (QGate m)) :
    ∀ k (w : Fin m), (w = a0 ∨ w = a1 ∨ w = a2) → ∀ (acc : List (QGate m)),
      cancelCommutingAllAux (.h w :: acc) (repeatPlusBlock a0 a1 a2 h02 h12 k ++ tail) =
        cancelCommutingAllAux ((repeatPlusBlock a0 a1 a2 h02 h12 k).reverse ++ (.h w :: acc)) tail := by
  intro k
  induction k with
  | zero => intro w _ acc; simp [repeatPlusBlock]
  | succ k ih =>
    intro w hw acc
    simp only [repeatPlusBlock, List.cons_append, List.nil_append,
      cancelCommutingAllAux,
      tryCancelCommAll_toffoli_blocked_by_h a0 a1 a2 h02 h12 w hw,
      tryCancelCommAll_h_blocked_by_toffoli a0 a1 a2 h02 h12 a0 (Or.inl rfl),
      tryCancelCommAll_toffoli_blocked_by_h a0 a1 a2 h02 h12 a0 (Or.inl rfl),
      tryCancelCommAll_h_blocked_by_toffoli a0 a1 a2 h02 h12 a1 (Or.inr (Or.inl rfl))]
    rw [ih a1 (Or.inr (Or.inl rfl))]
    simp

theorem cancelCommutingAll_conePlusWitnessFamily (n : Nat) :
    cancelCommutingAll (conePlusWitnessFamily n) = conePlusWitnessFamily n := by
  let a0 : Fin (n + 3) := ⟨0, by omega⟩
  let a1 : Fin (n + 3) := ⟨1, by omega⟩
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  have h02 : a0 ≠ a2 := fin3_ne (by omega) (by omega) (by omega)
  have h12 : a1 ≠ a2 := fin3_ne (by omega) (by omega) (by omega)
  have h01 : a0 ≠ a1 := fin3_ne (by omega) (by omega) (by omega)
  unfold cancelCommutingAll cancelCommutingAllGates conePlusWitnessFamily
  congr 1
  dsimp only
  have hInit : cancelCommutingAllAux []
      ([QGate.h a0, QGate.h a1, QGate.h a2] ++ repeatPlusBlock a0 a1 a2 h02 h12 (2 * n) ++
        [QGate.toffoli a0 a1 a2 h02 h12, QGate.h a2, QGate.x a2]) =
      cancelCommutingAllAux [QGate.h a2, QGate.h a1, QGate.h a0]
        (repeatPlusBlock a0 a1 a2 h02 h12 (2 * n) ++
          [QGate.toffoli a0 a1 a2 h02 h12, QGate.h a2, QGate.x a2]) := by
    simp [cancelCommutingAllAux, tryCancelCommAll, sameQGateAll, gatesCommute, h01, h02, h12]
  change cancelCommutingAllAux []
      ([QGate.h a0, QGate.h a1, QGate.h a2] ++ repeatPlusBlock a0 a1 a2 h02 h12 (2 * n) ++
        [QGate.toffoli a0 a1 a2 h02 h12, QGate.h a2, QGate.x a2]) = _
  rw [hInit]
  rw [cancelCommutingAllAux_repeatPlusBlock a0 a1 a2 h02 h12 _ (2 * n) a2 (Or.inr (Or.inr rfl)) [QGate.h a1, QGate.h a0]]
  have hpre : ∃ w rest, (repeatPlusBlock a0 a1 a2 h02 h12 (2 * n)).reverse ++ [QGate.h a2, QGate.h a1, QGate.h a0] = .h w :: rest ∧
      (w = a0 ∨ w = a1 ∨ w = a2) := by
    cases hn : 2 * n with
    | zero => exact ⟨a2, [QGate.h a1, QGate.h a0], by simp [repeatPlusBlock], Or.inr (Or.inr rfl)⟩
    | succ k' =>
      obtain ⟨pre, hpre⟩ := repeatPlusBlock_last a0 a1 a2 h02 h12 k'
      exact ⟨a1, pre.reverse ++ [QGate.h a2, QGate.h a1, QGate.h a0], by rw [hpre, List.reverse_append]; simp, Or.inr (Or.inl rfl)⟩
  obtain ⟨w, rest, hacc, hw⟩ := hpre
  rw [hacc]
  have hxNone : tryCancelCommAll (.x a2) (.h a2 :: .toffoli a0 a1 a2 h02 h12 :: .h w :: rest) = none := by
    simp [tryCancelCommAll, sameQGateAll, gatesCommute, gateTouches]
  simp only [cancelCommutingAllAux,
    tryCancelCommAll_toffoli_blocked_by_h a0 a1 a2 h02 h12 w hw,
    tryCancelCommAll_h_blocked_by_toffoli a0 a1 a2 h02 h12 a2 (Or.inr (Or.inr rfl)),
    hxNone]
  have hfin : (QGate.x a2 :: QGate.h a2 :: QGate.toffoli a0 a1 a2 h02 h12 :: QGate.h w :: rest).reverse =
      (QGate.h w :: rest).reverse ++ [QGate.toffoli a0 a1 a2 h02 h12, QGate.h a2, QGate.x a2] := by
    simp
  rw [hfin, ← hacc]
  simp only [List.reverse_append, List.reverse_reverse, List.reverse_cons, List.reverse_nil, List.nil_append, List.append_assoc]; rfl

private theorem cancelCommutingAux_repeatPlusBlock {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) (tail : List (QGate m)) :
    ∀ k (w : Fin m), (w = a0 ∨ w = a1 ∨ w = a2) → ∀ (acc : List (QGate m)),
      cancelCommutingAux (.h w :: acc) (repeatPlusBlock a0 a1 a2 h02 h12 k ++ tail) =
        cancelCommutingAux ((repeatPlusBlock a0 a1 a2 h02 h12 k).reverse ++ (.h w :: acc)) tail := by
  intro k
  induction k with
  | zero => intro w _ acc; simp [repeatPlusBlock]
  | succ k ih =>
    intro w hw acc
    simp only [repeatPlusBlock, List.cons_append, List.nil_append,
      cancelCommutingAux,
      tryCancelComm_toffoli_blocked_by_h a0 a1 a2 h02 h12 w hw,
      tryCancelComm_h_none,
      tryCancelComm_toffoli_blocked_by_h a0 a1 a2 h02 h12 a0 (Or.inl rfl)]
    rw [ih a1 (Or.inr (Or.inl rfl))]
    simp

theorem cancelCommuting_conePlusWitnessFamily (n : Nat) :
    cancelCommuting (conePlusWitnessFamily n) = conePlusWitnessFamily n := by
  let a0 : Fin (n + 3) := ⟨0, by omega⟩
  let a1 : Fin (n + 3) := ⟨1, by omega⟩
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  have h02 : a0 ≠ a2 := fin3_ne (by omega) (by omega) (by omega)
  have h12 : a1 ≠ a2 := fin3_ne (by omega) (by omega) (by omega)
  unfold cancelCommuting cancelCommutingGates conePlusWitnessFamily
  congr 1
  dsimp only
  have hInit : cancelCommutingAux []
      ([QGate.h a0, QGate.h a1, QGate.h a2] ++ repeatPlusBlock a0 a1 a2 h02 h12 (2 * n) ++
        [QGate.toffoli a0 a1 a2 h02 h12, QGate.h a2, QGate.x a2]) =
      cancelCommutingAux [QGate.h a2, QGate.h a1, QGate.h a0]
        (repeatPlusBlock a0 a1 a2 h02 h12 (2 * n) ++
          [QGate.toffoli a0 a1 a2 h02 h12, QGate.h a2, QGate.x a2]) := by
    simp [cancelCommutingAux, tryCancelComm_h_none]
  change cancelCommutingAux []
      ([QGate.h a0, QGate.h a1, QGate.h a2] ++ repeatPlusBlock a0 a1 a2 h02 h12 (2 * n) ++
        [QGate.toffoli a0 a1 a2 h02 h12, QGate.h a2, QGate.x a2]) = _
  rw [hInit]
  rw [cancelCommutingAux_repeatPlusBlock a0 a1 a2 h02 h12 _ (2 * n) a2 (Or.inr (Or.inr rfl)) [QGate.h a1, QGate.h a0]]
  have hpre : ∃ w rest, (repeatPlusBlock a0 a1 a2 h02 h12 (2 * n)).reverse ++ [QGate.h a2, QGate.h a1, QGate.h a0] = .h w :: rest ∧
      (w = a0 ∨ w = a1 ∨ w = a2) := by
    cases hn : 2 * n with
    | zero => exact ⟨a2, [QGate.h a1, QGate.h a0], by simp [repeatPlusBlock], Or.inr (Or.inr rfl)⟩
    | succ k' =>
      obtain ⟨pre, hpre⟩ := repeatPlusBlock_last a0 a1 a2 h02 h12 k'
      exact ⟨a1, pre.reverse ++ [QGate.h a2, QGate.h a1, QGate.h a0], by rw [hpre, List.reverse_append]; simp, Or.inr (Or.inl rfl)⟩
  obtain ⟨w, rest, hacc, hw⟩ := hpre
  rw [hacc]
  have hxNone : tryCancelComm (.x a2) (.h a2 :: .toffoli a0 a1 a2 h02 h12 :: .h w :: rest) = none := by
    simp [tryCancelComm, sameQGate, gatesCommute, gateTouches]
  simp only [cancelCommutingAux,
    tryCancelComm_toffoli_blocked_by_h a0 a1 a2 h02 h12 w hw,
    tryCancelComm_h_none,
    hxNone]
  have hfin : (QGate.x a2 :: QGate.h a2 :: QGate.toffoli a0 a1 a2 h02 h12 :: QGate.h w :: rest).reverse =
      (QGate.h w :: rest).reverse ++ [QGate.toffoli a0 a1 a2 h02 h12, QGate.h a2, QGate.x a2] := by
    simp
  rw [hfin, ← hacc]
  simp only [List.reverse_append, List.reverse_reverse, List.reverse_cons, List.reverse_nil, List.nil_append, List.append_assoc]; rfl

private theorem elimHCNOTH_repeatPlusBlock {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) :
    ∀ k, elimHCNOTH (repeatPlusBlock a0 a1 a2 h02 h12 k ++ [.toffoli a0 a1 a2 h02 h12, .h a2, .x a2]) =
      repeatPlusBlock a0 a1 a2 h02 h12 k ++ [.toffoli a0 a1 a2 h02 h12, .h a2, .x a2] := by
  intro k
  induction k with
  | zero => simp [repeatPlusBlock, elimHCNOTH]
  | succ k ih =>
    simp only [repeatPlusBlock, List.cons_append, List.nil_append]
    cases k with
    | zero => simp [repeatPlusBlock, elimHCNOTH, matchHCNOTH]
    | succ j =>
      simp only [repeatPlusBlock, List.cons_append, List.nil_append] at ih ⊢
      simp only [elimHCNOTH, matchHCNOTH]; exact congrArg _ (congrArg _ (congrArg _ (congrArg _ ih)))

private theorem slideCancelHOut_repeatPlusBlock {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) :
    ∀ k, slideCancelHOut a2 (repeatPlusBlock a0 a1 a2 h02 h12 k ++ [.toffoli a0 a1 a2 h02 h12, .h a2, .x a2]) =
      repeatPlusBlock a0 a1 a2 h02 h12 k ++ [.toffoli a0 a1 a2 h02 h12, .h a2, .x a2] := by
  intro k
  induction k with
  | zero =>
    simp only [repeatPlusBlock, List.nil_append]
    rw [slideCancelHOut]; congr 1
    rw [slideCancelHOut]
    have hs : splitFirstTouching a2 [QGate.x a2] = some ([], QGate.x a2, []) := by
      simp [splitFirstTouching, touchesGate]
    rw [hs]; congr 1
    rw [slideCancelHOut]; congr 1
    rw [slideCancelHOut]
  | succ k ih =>
    simp only [repeatPlusBlock, List.cons_append, List.nil_append]
    rw [slideCancelHOut]; congr 1
    rw [slideCancelHOut]
    have hs0 : splitFirstTouching a0 (QGate.toffoli a0 a1 a2 h02 h12 :: QGate.h a1 ::
        (repeatPlusBlock a0 a1 a2 h02 h12 k ++ [QGate.toffoli a0 a1 a2 h02 h12, QGate.h a2, QGate.x a2])) =
        some ([], QGate.toffoli a0 a1 a2 h02 h12,
          QGate.h a1 :: (repeatPlusBlock a0 a1 a2 h02 h12 k ++ [QGate.toffoli a0 a1 a2 h02 h12, QGate.h a2, QGate.x a2])) := by
      simp [splitFirstTouching, touchesGate]
    rw [hs0]; congr 1
    rw [slideCancelHOut]; congr 1
    rw [slideCancelHOut]
    cases k with
    | zero =>
      simp only [repeatPlusBlock, List.nil_append] at ih ⊢
      have hs1 : splitFirstTouching a1 [QGate.toffoli a0 a1 a2 h02 h12, QGate.h a2, QGate.x a2] =
          some ([], QGate.toffoli a0 a1 a2 h02 h12, [QGate.h a2, QGate.x a2]) := by
        simp [splitFirstTouching, touchesGate]
      rw [hs1]; dsimp only; exact congrArg _ (congrArg _ (congrArg _ ih))
    | succ j =>
      simp only [repeatPlusBlock, List.cons_append, List.nil_append] at ih ⊢
      have hs1 : splitFirstTouching a1 (QGate.toffoli a0 a1 a2 h02 h12 :: QGate.h a0 ::
          QGate.toffoli a0 a1 a2 h02 h12 :: QGate.h a1 ::
          (repeatPlusBlock a0 a1 a2 h02 h12 j ++ [QGate.toffoli a0 a1 a2 h02 h12, QGate.h a2, QGate.x a2])) =
          some ([], QGate.toffoli a0 a1 a2 h02 h12, QGate.h a0 :: QGate.toffoli a0 a1 a2 h02 h12 :: QGate.h a1 ::
            (repeatPlusBlock a0 a1 a2 h02 h12 j ++ [QGate.toffoli a0 a1 a2 h02 h12, QGate.h a2, QGate.x a2])) := by
        simp [splitFirstTouching, touchesGate]
      rw [hs1]; dsimp only; exact congrArg _ (congrArg _ (congrArg _ ih))

theorem reduceH_conePlusWitnessFamily (n : Nat) :
    reduceH (conePlusWitnessFamily n) = conePlusWitnessFamily n := by
  let a0 : Fin (n + 3) := ⟨0, by omega⟩
  let a1 : Fin (n + 3) := ⟨1, by omega⟩
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  have h02 : a0 ≠ a2 := fin3_ne (by omega) (by omega) (by omega)
  have h12 : a1 ≠ a2 := fin3_ne (by omega) (by omega) (by omega)
  have h01 : a0 ≠ a1 := fin3_ne (by omega) (by omega) (by omega)
  unfold reduceH conePlusWitnessFamily
  congr 1
  dsimp only
  have helim : elimHCNOTH ([QGate.h a0, QGate.h a1, QGate.h a2] ++ repeatPlusBlock a0 a1 a2 h02 h12 (2 * n) ++
      [QGate.toffoli a0 a1 a2 h02 h12, QGate.h a2, QGate.x a2]) =
      [QGate.h a0, QGate.h a1, QGate.h a2] ++ repeatPlusBlock a0 a1 a2 h02 h12 (2 * n) ++
      [QGate.toffoli a0 a1 a2 h02 h12, QGate.h a2, QGate.x a2] := by
    simp only [List.cons_append, List.nil_append]
    cases hn : 2 * n with
    | zero => simp [repeatPlusBlock, elimHCNOTH, matchHCNOTH]
    | succ k' =>
      have h1 := elimHCNOTH_repeatPlusBlock a0 a1 a2 h02 h12 (k' + 1)
      simp only [repeatPlusBlock, List.cons_append, List.nil_append] at h1 ⊢
      simp only [elimHCNOTH, matchHCNOTH]; exact congrArg _ (congrArg _ (congrArg _ h1))
  have hslide : slideCancelHOut a2 ([QGate.h a0, QGate.h a1, QGate.h a2] ++ repeatPlusBlock a0 a1 a2 h02 h12 (2 * n) ++
      [QGate.toffoli a0 a1 a2 h02 h12, QGate.h a2, QGate.x a2]) =
      [QGate.h a0, QGate.h a1, QGate.h a2] ++ repeatPlusBlock a0 a1 a2 h02 h12 (2 * n) ++
      [QGate.toffoli a0 a1 a2 h02 h12, QGate.h a2, QGate.x a2] := by
    simp only [List.cons_append, List.nil_append]
    have hfirst : ∀ w : Fin (n + 3), (w = a0 ∨ w = a1 ∨ w = a2) →
        ∃ suf, splitFirstTouching w (repeatPlusBlock a0 a1 a2 h02 h12 (2 * n) ++
          [QGate.toffoli a0 a1 a2 h02 h12, QGate.h a2, QGate.x a2]) =
        some ([], QGate.toffoli a0 a1 a2 h02 h12, suf) := by
      intro w hw
      have ht : touchesGate (QGate.toffoli a0 a1 a2 h02 h12) w = true := by
        rcases hw with rfl | rfl | rfl <;> simp [touchesGate]
      cases 2 * n with
      | zero => exact ⟨[QGate.h a2, QGate.x a2], by simp [repeatPlusBlock, splitFirstTouching, ht]⟩
      | succ k' => exact ⟨QGate.h a0 :: QGate.toffoli a0 a1 a2 h02 h12 :: QGate.h a1 ::
          (repeatPlusBlock a0 a1 a2 h02 h12 k' ++ [QGate.toffoli a0 a1 a2 h02 h12, QGate.h a2, QGate.x a2]),
          by simp [repeatPlusBlock, splitFirstTouching, ht]⟩
    obtain ⟨suf0, hf0⟩ := hfirst a0 (Or.inl rfl)
    obtain ⟨suf1, hf1⟩ := hfirst a1 (Or.inr (Or.inl rfl))
    obtain ⟨suf2, hf2⟩ := hfirst a2 (Or.inr (Or.inr rfl))
    rw [slideCancelHOut]
    have hs0 : splitFirstTouching a0 (QGate.h a1 :: QGate.h a2 ::
        (repeatPlusBlock a0 a1 a2 h02 h12 (2 * n) ++ [QGate.toffoli a0 a1 a2 h02 h12, QGate.h a2, QGate.x a2])) =
        some ([QGate.h a1, QGate.h a2], QGate.toffoli a0 a1 a2 h02 h12, suf0) := by
      simp [splitFirstTouching, touchesGate, h01.symm, h02.symm, hf0]
    rw [hs0]; dsimp only; congr 1
    rw [slideCancelHOut]
    have hs1 : splitFirstTouching a1 (QGate.h a2 ::
        (repeatPlusBlock a0 a1 a2 h02 h12 (2 * n) ++ [QGate.toffoli a0 a1 a2 h02 h12, QGate.h a2, QGate.x a2])) =
        some ([QGate.h a2], QGate.toffoli a0 a1 a2 h02 h12, suf1) := by
      simp [splitFirstTouching, touchesGate, h12.symm, hf1]
    rw [hs1]; dsimp only; congr 1
    rw [slideCancelHOut]
    rw [hf2]; dsimp only; congr 1
    exact slideCancelHOut_repeatPlusBlock a0 a1 a2 h02 h12 (2 * n)
  have hstrip : stripTrailing a2 ([QGate.h a0, QGate.h a1, QGate.h a2] ++ repeatPlusBlock a0 a1 a2 h02 h12 (2 * n) ++
      [QGate.toffoli a0 a1 a2 h02 h12, QGate.h a2, QGate.x a2]) =
      [QGate.h a0, QGate.h a1, QGate.h a2] ++ repeatPlusBlock a0 a1 a2 h02 h12 (2 * n) ++
      [QGate.toffoli a0 a1 a2 h02 h12, QGate.h a2, QGate.x a2] := by
    unfold stripTrailing
    rw [List.reverse_append, List.reverse_cons, List.reverse_cons, List.reverse_singleton]
    simp [dropLeadingNe, QGate.target, List.reverse_append, List.append_assoc]
  change stripTrailing a2 (slideCancelHOut a2 (elimHCNOTH _)) = _
  rw [helim, hslide, hstrip]

private theorem pruneBackwardConeAux_all_live {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) (tail : List (QGate m)) (live : Fin m → Bool)
    (hTail : pruneBackwardConeAux tail (fun q => decide (q = a2)) = (tail, live))
    (hl0 : live a0 = true) (hl1 : live a1 = true) (hl2 : live a2 = true) :
    ∀ k, pruneBackwardConeAux (repeatPlusBlock a0 a1 a2 h02 h12 k ++ tail) (fun q => decide (q = a2)) =
      (repeatPlusBlock a0 a1 a2 h02 h12 k ++ tail, live) := by
  have hadd0 : addTouched (.h a0) live = live := by
    funext w; unfold addTouched; by_cases h : w = a0 <;> simp [h, gateTouches, hl0]
  have hadd1 : addTouched (.h a1) live = live := by
    funext w; unfold addTouched; by_cases h : w = a1 <;> simp [h, gateTouches, hl1]
  have haddT : addTouched (.toffoli a0 a1 a2 h02 h12) live = live := by
    funext w; unfold addTouched
    by_cases h0 : w = a0
    · subst h0; simp [gateTouches, hl0]
    · by_cases h1 : w = a1
      · subst h1; simp [gateTouches, hl1]
      · by_cases h2 : w = a2
        · subst h2; simp [gateTouches, hl2]
        · simp [gateTouches, h0, h1, h2]
  intro k
  induction k with
  | zero => exact hTail
  | succ k ih =>
    simp only [repeatPlusBlock, List.cons_append, List.nil_append, pruneBackwardConeAux, ih]
    simp only [gateTouchesLive, hl0, hl1, hl2, Bool.or_self, ↓reduceIte, hadd0, hadd1, haddT]

theorem pruneBackwardCone_conePlusWitnessFamily (n : Nat) :
    pruneBackwardCone (conePlusWitnessFamily n) = conePlusWitnessFamily n := by
  let a0 : Fin (n + 3) := ⟨0, by omega⟩
  let a1 : Fin (n + 3) := ⟨1, by omega⟩
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  have h02 : a0 ≠ a2 := fin3_ne (by omega) (by omega) (by omega)
  have h12 : a1 ≠ a2 := fin3_ne (by omega) (by omega) (by omega)
  unfold pruneBackwardCone pruneBackwardConeGates conePlusWitnessFamily
  congr 1
  dsimp only
  let live0 : Fin (n + 3) → Bool := fun q => decide (q = a2)
  have haddX : addTouched (QGate.x a2) live0 = live0 := by
    funext w; unfold addTouched live0; by_cases h : w = a2 <;> simp [h, gateTouches]
  have haddH : addTouched (QGate.h a2) live0 = live0 := by
    funext w; unfold addTouched live0; by_cases h : w = a2 <;> simp [h, gateTouches]
  let live3 := addTouched (QGate.toffoli a0 a1 a2 h02 h12) live0
  have hTail : pruneBackwardConeAux [QGate.toffoli a0 a1 a2 h02 h12, QGate.h a2, QGate.x a2] live0 =
      ([QGate.toffoli a0 a1 a2 h02 h12, QGate.h a2, QGate.x a2], live3) := by
    simp [pruneBackwardConeAux, gateTouchesLive, live0, haddX, haddH, live3]
  have hl0 : live3 a0 = true := by simp [live3, addTouched, gateTouches]
  have hl1 : live3 a1 = true := by simp [live3, addTouched, gateTouches]
  have hl2 : live3 a2 = true := by simp [live3, addTouched, gateTouches]
  have hadd0 : addTouched (QGate.h a0) live3 = live3 := by
    funext w; unfold addTouched; by_cases h : w = a0 <;> simp [h, gateTouches, hl0]
  have hadd1 : addTouched (QGate.h a1) live3 = live3 := by
    funext w; unfold addTouched; by_cases h : w = a1 <;> simp [h, gateTouches, hl1]
  have hadd2 : addTouched (QGate.h a2) live3 = live3 := by
    funext w; unfold addTouched; by_cases h : w = a2 <;> simp [h, gateTouches, hl2]
  have hBlock := pruneBackwardConeAux_all_live a0 a1 a2 h02 h12
    [QGate.toffoli a0 a1 a2 h02 h12, QGate.h a2, QGate.x a2] live3 hTail hl0 hl1 hl2 (2 * n)
  have hAll : pruneBackwardConeAux ([QGate.h a0, QGate.h a1, QGate.h a2] ++
      repeatPlusBlock a0 a1 a2 h02 h12 (2 * n) ++ [QGate.toffoli a0 a1 a2 h02 h12, QGate.h a2, QGate.x a2]) live0 =
      ([QGate.h a0, QGate.h a1, QGate.h a2] ++
      repeatPlusBlock a0 a1 a2 h02 h12 (2 * n) ++ [QGate.toffoli a0 a1 a2 h02 h12, QGate.h a2, QGate.x a2], live3) := by
    simp only [List.cons_append, List.nil_append]
    rw [pruneBackwardConeAux, pruneBackwardConeAux, pruneBackwardConeAux, hBlock]
    simp only [gateTouchesLive, hl0, hl1, hl2, ↓reduceIte, hadd0, hadd1, hadd2]
  exact congrArg Prod.fst hAll

theorem normalizeConeH_conePlusWitnessFamily (n : Nat) :
    normalizeConeH (conePlusWitnessFamily n) = conePlusWitnessFamily n := by
  unfold normalizeConeH
  rw [reduceH_conePlusWitnessFamily, pruneBackwardCone_conePlusWitnessFamily]

theorem normalizeConeHT_conePlusWitnessFamily (n : Nat) :
    normalizeConeHT (conePlusWitnessFamily n) = conePlusWitnessFamily n := by
  unfold normalizeConeHT reduceHT
  have h1 : ({ ancillas := (conePlusWitnessFamily n).ancillas
               gates := cancelAdjT (elimZeroCtrl (initZeroMask n (conePlusWitnessFamily n).ancillas)
                 (conePlusWitnessFamily n).gates)
               output := (conePlusWitnessFamily n).output } : QuantumCircuit n) = conePlusWitnessFamily n := by
    have he := elimZeroCtrl_conePlusWitnessFamily n
    have hc := cancelAdjT_conePlusWitnessFamily n
    change ({ ancillas := 3,
              gates := cancelAdjT (elimZeroCtrl (initZeroMask n 3) (conePlusWitnessFamily n).gates),
              output := ⟨2, by omega⟩ } : QuantumCircuit n) =
           { ancillas := 3, gates := (conePlusWitnessFamily n).gates, output := ⟨2, by omega⟩ }
    congr 1
    rw [he]; exact hc
  rw [h1, reduceH_conePlusWitnessFamily, pruneBackwardCone_conePlusWitnessFamily]

theorem normalizeConeBasisHT_conePlusWitnessFamily (n : Nat) :
    normalizeConeBasisHT (conePlusWitnessFamily n) = conePlusWitnessFamily n := by
  unfold normalizeConeBasisHT reduceBasisHT
  have hpb : (propBasis (conePlusWitnessFamily n)).gates = (conePlusWitnessFamily n).gates := by
    have h := propBasis_conePlusWitnessFamily n
    exact eq_of_heq (by
      have haux : ∀ (c1 c2 : QuantumCircuit n), c1 = c2 → c1.gates ≍ c2.gates := by
        intro c1 c2 heq; subst heq; exact HEq.rfl
      exact haux _ _ h)
  have h1 : ({ ancillas := (conePlusWitnessFamily n).ancillas
               gates := cancelAdjT (propBasis (conePlusWitnessFamily n)).gates
               output := (conePlusWitnessFamily n).output } : QuantumCircuit n) = conePlusWitnessFamily n := by
    change ({ ancillas := 3,
              gates := cancelAdjT (propBasis (conePlusWitnessFamily n)).gates,
              output := ⟨2, by omega⟩ } : QuantumCircuit n) =
           { ancillas := 3, gates := (conePlusWitnessFamily n).gates, output := ⟨2, by omega⟩ }
    congr 1
    rw [hpb]
    exact cancelAdjT_conePlusWitnessFamily n
  rw [h1, reduceH_conePlusWitnessFamily, pruneBackwardCone_conePlusWitnessFamily]

theorem normalizeConeCommute_conePlusWitnessFamily (n : Nat) :
    normalizeConeCommute (conePlusWitnessFamily n) = conePlusWitnessFamily n := by
  unfold normalizeConeCommute reduceCommuteBasisHT
  rw [propBasis_conePlusWitnessFamily, cancelCommuting_conePlusWitnessFamily,
      reduceH_conePlusWitnessFamily, pruneBackwardCone_conePlusWitnessFamily]

theorem normalizeConeCascade_conePlusWitnessFamily (n : Nat) :
    normalizeConeCascade (conePlusWitnessFamily n) = conePlusWitnessFamily n := by
  unfold normalizeConeCascade reduceCascade
  rw [propBasis_conePlusWitnessFamily, cancelCommutingAll_conePlusWitnessFamily,
      propBasis_conePlusWitnessFamily, cancelCommutingAll_conePlusWitnessFamily,
      reduceH_conePlusWitnessFamily, pruneBackwardCone_conePlusWitnessFamily]

/-! ### Complete Collapse of `conePlusWitnessFamily` to `[.x a2]` under `normalizeConePlus` -/

private theorem propPlusGates_repeatPlusBlock_plus {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) (tail : List (QGate m)) :
    ∀ k (s : Fin m → WireState4), s a2 = .plus →
      ∃ s', s' a2 = .plus ∧
        propPlusGates s (repeatPlusBlock a0 a1 a2 h02 h12 k ++ tail) =
          repeatH01 a0 a1 k ++ propPlusGates s' tail := by
  intro k
  induction k with
  | zero => intro s hs; exact ⟨s, hs, rfl⟩
  | succ k ih =>
    intro s hs
    have h0' : hadState4 s a0 a2 = .plus := by simp only [hadState4, updState4, h02.symm, ↓reduceIte]; exact hs
    have h1' : hadState4 (hadState4 s a0) a1 a2 = .plus := by simp only [hadState4, updState4, h12.symm, ↓reduceIte]; exact h0'
    obtain ⟨s', hs', hrec⟩ := ih (hadState4 (hadState4 s a0) a1) h1'
    refine ⟨s', hs', ?_⟩
    simp only [repeatPlusBlock, repeatH01, List.cons_append, List.nil_append,
      propPlusGates, hs, h0']
    rw [hrec]

theorem propPlus_conePlusWitnessFamily (n : Nat) :
    propPlus (conePlusWitnessFamily n) =
      let a0 : Fin (n + 3) := ⟨0, by omega⟩
      let a1 : Fin (n + 3) := ⟨1, by omega⟩
      let a2 : Fin (n + 3) := ⟨2, by omega⟩
      { ancillas := 3
        gates := [.h a0, .h a1, .h a2] ++ repeatH01 a0 a1 (2 * n) ++ [.h a2, .x a2]
        output := a2 } := by
  let a0 : Fin (n + 3) := ⟨0, by omega⟩
  let a1 : Fin (n + 3) := ⟨1, by omega⟩
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  have h02 : a0 ≠ a2 := fin3_ne (by omega) (by omega) (by omega)
  have h12 : a1 ≠ a2 := fin3_ne (by omega) (by omega) (by omega)
  unfold propPlus conePlusWitnessFamily
  congr 1
  dsimp only
  simp only [List.cons_append, List.nil_append, propPlusGates]
  let s3 := hadState4 (hadState4 (hadState4 (initMask4 n 3) a0) a1) a2
  have hs2 : s3 a2 = .plus := by
    have h0 : initMask4 n 3 a2 = .zero := by unfold initMask4; simp [a2]
    show (hadState4 (hadState4 (hadState4 (initMask4 n 3) a0) a1) a2) a2 = .plus
    simp only [hadState4, updState4, h02.symm, h12.symm, ↓reduceIte, h0]
    rfl
  obtain ⟨s', hs', hrec⟩ := propPlusGates_repeatPlusBlock_plus a0 a1 a2 h02 h12
    [.toffoli a0 a1 a2 h02 h12, .h a2, .x a2] (2 * n) s3 hs2
  have htail : propPlusGates s' [.toffoli a0 a1 a2 h02 h12, .h a2, .x a2] = [.h a2, .x a2] := by
    have hz : hadState4 s' a2 a2 = .zero := by simp [hadState4, updState4, hs', WireState4.had]
    simp [propPlusGates, hs', hz]
  change QGate.h a0 :: QGate.h a1 :: QGate.h a2 :: propPlusGates s3
      (repeatPlusBlock a0 a1 a2 h02 h12 (2 * n) ++ [.toffoli a0 a1 a2 h02 h12, .h a2, .x a2]) = _
  rw [hrec, htail]

private theorem cancelCommutingAllAux_repeatH01_even {m : Nat} (a0 a1 a2 : Fin m)
    (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) (tail : List (QGate m)) :
    ∀ k, cancelCommutingAllAux [.h a1, .h a0, .h a2] (repeatH01 a0 a1 (2 * k) ++ tail) =
      cancelCommutingAllAux [.h a1, .h a0, .h a2] tail := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
    have hstep : cancelCommutingAllAux [QGate.h a1, QGate.h a0, QGate.h a2]
        (QGate.h a0 :: QGate.h a1 :: QGate.h a0 :: QGate.h a1 :: (repeatH01 a0 a1 (2 * k) ++ tail)) =
        cancelCommutingAllAux [QGate.h a1, QGate.h a0, QGate.h a2] (repeatH01 a0 a1 (2 * k) ++ tail) := by
      simp [cancelCommutingAllAux, tryCancelCommAll, sameQGateAll, gatesCommute,
        h01, h01.symm, h02.symm, h12.symm]
    simpa [repeatH01, List.cons_append, List.nil_append] using hstep.trans ih

theorem normalizeConePlus_conePlusWitnessFamily (n : Nat) :
    normalizeConePlus (conePlusWitnessFamily n) =
      { ancillas := 3, gates := [.x ⟨2, by omega⟩], output := ⟨2, by omega⟩ } := by
  let a0 : Fin (n + 3) := ⟨0, by omega⟩
  let a1 : Fin (n + 3) := ⟨1, by omega⟩
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  have h01 : a0 ≠ a1 := fin3_ne (by omega) (by omega) (by omega)
  have h02 : a0 ≠ a2 := fin3_ne (by omega) (by omega) (by omega)
  have h12 : a1 ≠ a2 := fin3_ne (by omega) (by omega) (by omega)
  have hc1 : cancelCommutingAll (propPlus (conePlusWitnessFamily n)) =
      { ancillas := 3, gates := [.h a0, .h a1, .x a2], output := a2 } := by
    rw [propPlus_conePlusWitnessFamily n]
    unfold cancelCommutingAll cancelCommutingAllGates
    congr 1
    dsimp only
    have hInit : cancelCommutingAllAux []
        ([QGate.h a0, QGate.h a1, QGate.h a2] ++ repeatH01 a0 a1 (2 * n) ++ [QGate.h a2, QGate.x a2]) =
        cancelCommutingAllAux [QGate.h a2, QGate.h a1, QGate.h a0]
          (repeatH01 a0 a1 (2 * n) ++ [QGate.h a2, QGate.x a2]) := by
      simp [cancelCommutingAllAux, tryCancelCommAll, sameQGateAll, gatesCommute, h01, h02, h12]
    rw [hInit]
    cases n with
    | zero =>
      simp [repeatH01, cancelCommutingAllAux, tryCancelCommAll, sameQGateAll, gatesCommute, gateTouches,
        h02, h12]
    | succ k =>
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
      have hStep2 : cancelCommutingAllAux [QGate.h a2, QGate.h a1, QGate.h a0]
          (repeatH01 a0 a1 (2 * k + 1 + 1) ++ [QGate.h a2, QGate.x a2]) =
          cancelCommutingAllAux [QGate.h a1, QGate.h a0, QGate.h a2]
            (repeatH01 a0 a1 (2 * k) ++ [QGate.h a2, QGate.x a2]) := by
        simp [repeatH01, cancelCommutingAllAux, tryCancelCommAll, sameQGateAll, gatesCommute,
          h01, h01.symm, h02.symm, h12.symm]
      rw [hStep2, cancelCommutingAllAux_repeatH01_even a0 a1 a2 h01 h02 h12 [QGate.h a2, QGate.x a2] k]
      simp [cancelCommutingAllAux, tryCancelCommAll, sameQGateAll, gatesCommute, gateTouches,
        h02, h12]
  have hp2 : propPlus (cancelCommutingAll (propPlus (conePlusWitnessFamily n))) =
      { ancillas := 3, gates := [.h a0, .h a1, .x a2], output := a2 } := by
    rw [hc1]; unfold propPlus; congr 1
  have hc2 : cancelCommutingAll (propPlus (cancelCommutingAll (propPlus (conePlusWitnessFamily n)))) =
      { ancillas := 3, gates := [.h a0, .h a1, .x a2], output := a2 } := by
    rw [hp2]; unfold cancelCommutingAll cancelCommutingAllGates; congr 1
  have hr : reducePlusCascade (conePlusWitnessFamily n) =
      { ancillas := 3, gates := [.x a2], output := a2 } := by
    unfold reducePlusCascade
    rw [hc2]
    unfold reduceH
    congr 1
    have he : elimHCNOTH [QGate.h a0, QGate.h a1, QGate.x a2] = [QGate.h a0, QGate.h a1, QGate.x a2] := by
      simp [elimHCNOTH]
    have hs : slideCancelHOut a2 [QGate.h a0, QGate.h a1, QGate.x a2] = [QGate.x a2] := by
      rw [slideCancelHOut]
      have h0 : splitFirstTouching a0 [QGate.h a1, QGate.x a2] = none := by
        simp [splitFirstTouching, touchesGate, h01.symm, h02.symm]
      rw [h0]; simp only [beq_iff_eq, h02, ↓reduceIte]
      rw [slideCancelHOut]
      have h1 : splitFirstTouching a1 [QGate.x a2] = none := by
        simp [splitFirstTouching, touchesGate, h12.symm]
      rw [h1]; simp only [beq_iff_eq, h12, ↓reduceIte]
      rw [slideCancelHOut]; congr 1; rw [slideCancelHOut]
    change stripTrailing a2 (slideCancelHOut a2 (elimHCNOTH [QGate.h a0, QGate.h a1, QGate.x a2])) = _
    rw [he, hs]; simp [stripTrailing, dropLeadingNe, QGate.target]
  unfold normalizeConePlus
  rw [hr]
  unfold pruneBackwardCone pruneBackwardConeGates
  congr 1

theorem normalizeConePlus_conePlusWitnessFamily_postHToffoli (n : Nat) :
    postHToffoliCount (normalizeConePlus (conePlusWitnessFamily n)) = 0 := by
  unfold postHToffoliCount
  rw [normalizeConePlus_conePlusWitnessFamily n]
  simp [splitAtFirstH, toffoliCount]

theorem normalizeConePlus_conePlusWitnessFamily_hCount (n : Nat) :
    hCount (normalizeConePlus (conePlusWitnessFamily n)).gates = 0 := by
  rw [normalizeConePlus_conePlusWitnessFamily n]
  simp [hCount]

/-! ### Exact Semantics, Poly Bounds & P-Uniformity of `conePlusWitnessFamily` -/

private theorem sumOver_zero_local : ∀ m, sumOver m (fun _ : Bits m => (0 : Nat)) = 0
  | 0 => rfl
  | m + 1 => by simp [sumOver, sumOver_zero_local m]

private theorem sumOver_indicator_local {m : Nat} (s : Bits m) (P : Bits m → Bool) :
    sumOver m (fun bs => if bs = s then (if P bs then 1 else 0) else 0) = if P s then 1 else 0 := by
  induction m with
  | zero =>
    cases s
    simp [sumOver]
  | succ m ih =>
    cases s with
    | cons b rest =>
      simp only [sumOver]
      cases b
      · have htrue : sumOver m (fun bs =>
            if Bits.cons true bs = Bits.cons false rest then (if P (Bits.cons true bs) then 1 else 0) else 0) = 0 := by
          have hc : sumOver m (fun bs =>
              if Bits.cons true bs = Bits.cons false rest then (if P (Bits.cons true bs) then 1 else 0) else 0) =
              sumOver m (fun _ : Bits m => (0 : Nat)) := sumOver_congr (fun bs => by simp)
          rw [hc, sumOver_zero_local]
        rw [htrue, Nat.add_zero]
        have hfalse : sumOver m (fun bs =>
            if Bits.cons false bs = Bits.cons false rest then (if P (Bits.cons false bs) then 1 else 0) else 0) =
            sumOver m (fun bs => if bs = rest then (if P (Bits.cons false bs) then 1 else 0) else 0) := by
          apply sumOver_congr; intro bs; simp
        rw [hfalse, ih rest (fun bs => P (Bits.cons false bs))]
      · have hfalse : sumOver m (fun bs =>
            if Bits.cons false bs = Bits.cons true rest then (if P (Bits.cons false bs) then 1 else 0) else 0) = 0 := by
          have hc : sumOver m (fun bs =>
              if Bits.cons false bs = Bits.cons true rest then (if P (Bits.cons false bs) then 1 else 0) else 0) =
              sumOver m (fun _ : Bits m => (0 : Nat)) := sumOver_congr (fun bs => by simp)
          rw [hc, sumOver_zero_local]
        rw [hfalse, Nat.zero_add]
        have htrue : sumOver m (fun bs =>
            if Bits.cons true bs = Bits.cons true rest then (if P (Bits.cons true bs) then 1 else 0) else 0) =
            sumOver m (fun bs => if bs = rest then (if P (Bits.cons true bs) then 1 else 0) else 0) := by
          apply sumOver_congr; intro bs; simp
        rw [htrue, ih rest (fun bs => P (Bits.cons true bs))]

theorem conePlusWitnessFamily_decides :
    DecidesQuantum conePlusWitnessFamily conePlusWitnessLang := by
  intro x
  let n := x.length
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  have hiff := normalizeConePlus_accepts_iff (conePlusWitnessFamily n) (Bits.ofList x)
  constructor
  · intro _
    apply hiff.1.mp
    rw [normalizeConePlus_conePlusWitnessFamily n]
    show accepts (applyQGate (.x a2) (basisState ((Bits.ofList x).padZeros 3))) a2
    unfold accepts acceptWeight
    have hH : (applyQGate (.x a2) (basisState ((Bits.ofList x).padZeros 3))).hadamards = 0 := rfl
    rw [hH]
    let s0 : Bits (n + 3) := (Bits.ofList x).padZeros 3
    have hget0 : s0.get a2 = false := by
      have h := LHC.Bits.get_padZeros (Bits.ofList x) 3 2 (by omega)
      simpa [s0, a2] using h
    have hget1 : (s0.flip a2).get a2 = true := by
      rw [LHC.Bits.get_flip]; simp [hget0]
    have hsum : sumOver (n + 3) (fun bs =>
        if bs.get a2 then ((applyQGate (.x a2) (basisState s0)).amp bs).natAbs ^ 2 else 0) = 1 := by
      have hcongr : sumOver (n + 3) (fun bs =>
          if bs.get a2 then ((applyQGate (.x a2) (basisState s0)).amp bs).natAbs ^ 2 else 0) =
          sumOver (n + 3) (fun bs => if bs = s0.flip a2 then (if bs.get a2 then 1 else 0) else 0) := by
        apply sumOver_congr; intro bs
        simp only [applyQGate, basisState]
        have hflip : (bs.flip a2 = s0) ↔ (bs = s0.flip a2) := by
          constructor
          · intro h; rw [← h, Bits.flip_flip]
          · intro h; rw [h, Bits.flip_flip]
        by_cases hb : bs = s0.flip a2
        · subst hb; simp [Bits.flip_flip]
        · have hb' : bs.flip a2 ≠ s0 := fun h => hb (hflip.mp h)
          simp [hb, hb']
      rw [hcongr, sumOver_indicator_local (s0.flip a2) (fun bs => bs.get a2), hget1]
      rfl
    rw [hsum]
    decide
  · intro hNot; exact False.elim (hNot trivial)

theorem conePlusWitnessFamily_anc_poly :
    PolyBounded (fun n => (conePlusWitnessFamily n).ancillas) :=
  PolyBounded.const 3

theorem conePlusWitnessFamily_gates_poly :
    PolyBounded (fun n => (conePlusWitnessFamily n).gates.length) := by
  refine ⟨8, 1, fun n => ?_⟩
  let a0 : Fin (n + 3) := ⟨0, by omega⟩
  let a1 : Fin (n + 3) := ⟨1, by omega⟩
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  have h02 : a0 ≠ a2 := fin3_ne (by omega) (by omega) (by omega)
  have h12 : a1 ≠ a2 := fin3_ne (by omega) (by omega) (by omega)
  have hlen : ∀ k, (repeatPlusBlock a0 a1 a2 h02 h12 k).length = 4 * k := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => simp [repeatPlusBlock, ih]; omega
  have hl := hlen (2 * n)
  unfold conePlusWitnessFamily
  simp only [List.length_append, List.length_cons, List.length_nil]
  rw [Nat.pow_one]
  change 3 + (repeatPlusBlock a0 a1 a2 h02 h12 (2 * n)).length + 3 ≤ 8 * (n + 1)
  rw [hl]; omega

/-- Direct polynomial-time RM emitter for `conePlusWitnessFamily`. -/
def conePlusWitnessEmitter : Stmt NR :=
  let emitConst (v : Nat) : Stmt NR :=
    .seq (setE rCTmp (.const v)) (.seq (emitN rCTmp) (clear rCTmp))
  let emitH (w : Nat) : Stmt NR :=
    .seq (.emit .gH) (.seq (emitConst w) (.emit .sep))
  let emitX (w : Nat) : Stmt NR :=
    .seq (.emit .gX) (.seq (emitConst w) (.emit .sep))
  let emitT012 : Stmt NR :=
    .seq (.emit .gToffoli)
      (.seq (emitConst 0)
        (.seq (.emit .sep)
          (.seq (emitConst 1)
            (.seq (.emit .sep)
              (.seq (emitConst 2) (.emit .sep))))))
  let emitBlock : Stmt NR :=
    .seq emitT012 (.seq (emitH 0) (.seq emitT012 (emitH 1)))
  let emit2Blocks : Stmt NR :=
    .seq emitBlock emitBlock
  .seq (emitConst 3)
    (.seq (.emit .sep)
      (.seq (emitConst 2)
        (.seq (.emit .sep)
          (.seq (emitH 0)
            (.seq (emitH 1)
              (.seq (emitH 2)
                (.seq (.whileNZ (0 : Rg) (.seq (.dec (0 : Rg)) emit2Blocks))
                  (.seq emitT012 (.seq (emitH 2) (emitX 2))))))))))

theorem conePlusWitnessFamily_pUniform : PUniformQuantum conePlusWitnessFamily := by
  let emitConst (v : Nat) : Stmt NR :=
    .seq (setE rCTmp (.const v)) (.seq (emitN rCTmp) (clear rCTmp))
  let emitH (w : Nat) : Stmt NR :=
    .seq (.emit .gH) (.seq (emitConst w) (.emit .sep))
  let emitX (w : Nat) : Stmt NR :=
    .seq (.emit .gX) (.seq (emitConst w) (.emit .sep))
  let emitT012 : Stmt NR :=
    .seq (.emit .gToffoli)
      (.seq (emitConst 0)
        (.seq (.emit .sep)
          (.seq (emitConst 1)
            (.seq (.emit .sep)
              (.seq (emitConst 2) (.emit .sep))))))
  let emitBlock : Stmt NR :=
    .seq emitT012 (.seq (emitH 0) (.seq emitT012 (emitH 1)))
  let emit2Blocks : Stmt NR :=
    .seq emitBlock emitBlock
  have hEmitConst : ∀ (v : Nat) (ρ : Regs NR) (p : Nat),
      Clean ρ → ρ rCTmp = 0 → v ≤ 10 →
      Runs (k := NR) [] (emitConst v) ρ p ρ p (cb 10 300 2) (encodeNat v) := by
    intro v ρ p hc htmp hv
    have r1 := setE_spec (w := []) 10 rCTmp (by decide) (.const v)
      ⟨fun r hr => by simp [Ex.regs] at hr, by simp [Ex.need]⟩
      ρ p hc (by simp [Ex.AllLe, hv]) (by omega)
    let ρ1 := setR ρ rCTmp v
    have hc1 : Clean ρ1 := hc.setR rCTmp (by decide) v
    have r2 := emitN_spec (w := []) 10 rCTmp (by decide) (by decide) ρ1 p
      (hc1 rEy (by decide)) (hc1 rEq (by decide)) (hc1 rEb (by decide)) (hc1 rEt (by decide))
      (by simp [ρ1, hv])
    have r3 := clear_spec (w := []) rCTmp ρ1 p
    have hclr : setR ρ1 rCTmp 0 = ρ := by
      simp only [ρ1, setR_setR]; exact setR_of_eq ρ rCTmp 0 htmp
    rw [hclr] at r3
    have hall := r1.seq (r2.seq r3)
    have hOut : [] ++ (encodeNat (ρ1 rCTmp) ++ []) = encodeNat v := by simp [ρ1]
    rw [hOut] at hall
    exact hall.mono (by unfold cb; simp only [Ex.cc, Ex.dd, ρ1, setR_same, Nat.zero_max, Nat.pow_one]; omega)
  have hEmitH : ∀ (n w : Nat) (hw : w < n + 3) (hw10 : w ≤ 10) (ρ : Regs NR) (p : Nat),
      Clean ρ → ρ rCTmp = 0 →
      Runs (k := NR) [] (emitH w) ρ p ρ p (cb 10 400 2)
        (encodeQuantumGate (.h ⟨w, hw⟩ : QGate (n + 3))) := by
    intro n w hw hw10 ρ p hc htmp
    have r1 : Runs (k := NR) [] (.emit .gH) ρ p ρ p 1 [.gH] := Runs.emit .gH ρ p
    have r2 := hEmitConst w ρ p hc htmp hw10
    have r3 : Runs (k := NR) [] (.emit .sep) ρ p ρ p 1 [.sep] := Runs.emit .sep ρ p
    have hall := r1.seq (r2.seq r3)
    have hout : [.gH] ++ (encodeNat w ++ [.sep]) =
        encodeQuantumGate (.h ⟨w, hw⟩ : QGate (n + 3)) := by
      simp [encodeQuantumGate]
    rw [hout] at hall
    exact hall.mono (by unfold cb; omega)
  have hEmitX : ∀ (n w : Nat) (hw : w < n + 3) (hw10 : w ≤ 10) (ρ : Regs NR) (p : Nat),
      Clean ρ → ρ rCTmp = 0 →
      Runs (k := NR) [] (emitX w) ρ p ρ p (cb 10 400 2)
        (encodeQuantumGate (.x ⟨w, hw⟩ : QGate (n + 3))) := by
    intro n w hw hw10 ρ p hc htmp
    have r1 : Runs (k := NR) [] (.emit .gX) ρ p ρ p 1 [.gX] := Runs.emit .gX ρ p
    have r2 := hEmitConst w ρ p hc htmp hw10
    have r3 : Runs (k := NR) [] (.emit .sep) ρ p ρ p 1 [.sep] := Runs.emit .sep ρ p
    have hall := r1.seq (r2.seq r3)
    have hout : [.gX] ++ (encodeNat w ++ [.sep]) =
        encodeQuantumGate (.x ⟨w, hw⟩ : QGate (n + 3)) := by
      simp [encodeQuantumGate]
    rw [hout] at hall
    exact hall.mono (by unfold cb; omega)
  have hEmitT : ∀ (n : Nat) (ρ : Regs NR) (p : Nat), Clean ρ → ρ rCTmp = 0 →
      Runs (k := NR) [] emitT012 ρ p ρ p (cb 10 1000 2)
        (encodeQuantumGate (.toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (fin3_ne (by omega) (by omega) (by omega)) (fin3_ne (by omega) (by omega) (by omega)) : QGate (n + 3))) := by
    intro n ρ p hc htmp
    have r1 : Runs (k := NR) [] (.emit .gToffoli) ρ p ρ p 1 [.gToffoli] := Runs.emit .gToffoli ρ p
    have r2 := hEmitConst 0 ρ p hc htmp (by omega)
    have r3 : Runs (k := NR) [] (.emit .sep) ρ p ρ p 1 [.sep] := Runs.emit .sep ρ p
    have r4 := hEmitConst 1 ρ p hc htmp (by omega)
    have r5 : Runs (k := NR) [] (.emit .sep) ρ p ρ p 1 [.sep] := Runs.emit .sep ρ p
    have r6 := hEmitConst 2 ρ p hc htmp (by omega)
    have r7 : Runs (k := NR) [] (.emit .sep) ρ p ρ p 1 [.sep] := Runs.emit .sep ρ p
    have hall := r1.seq (r2.seq (r3.seq (r4.seq (r5.seq (r6.seq r7)))))
    have hout : [.gToffoli] ++ (encodeNat 0 ++ ([.sep] ++ (encodeNat 1 ++ ([.sep] ++ (encodeNat 2 ++ [.sep]))))) =
        encodeQuantumGate (.toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (fin3_ne (by omega) (by omega) (by omega)) (fin3_ne (by omega) (by omega) (by omega)) : QGate (n + 3)) := by
      simp [encodeQuantumGate]
    rw [hout] at hall
    exact hall.mono (by unfold cb; omega)
  have hEmitBlock : ∀ (n : Nat) (ρ : Regs NR) (p : Nat), Clean ρ → ρ rCTmp = 0 →
      Runs (k := NR) [] emitBlock ρ p ρ p (cb 10 3000 2)
        (encodeQuantumGates (m := n + 3) [.toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (fin3_ne (by omega) (by omega) (by omega)) (fin3_ne (by omega) (by omega) (by omega)),
          .h ⟨0, by omega⟩,
          .toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (fin3_ne (by omega) (by omega) (by omega)) (fin3_ne (by omega) (by omega) (by omega)),
          .h ⟨1, by omega⟩]) := by
    intro n ρ p hc htmp
    have r1 := hEmitT n ρ p hc htmp
    have r2 := hEmitH n 0 (by omega) (by omega) ρ p hc htmp
    have r3 := hEmitT n ρ p hc htmp
    have r4 := hEmitH n 1 (by omega) (by omega) ρ p hc htmp
    have hall := r1.seq (r2.seq (r3.seq r4))
    have hout : encodeQuantumGate (.toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (fin3_ne (by omega) (by omega) (by omega)) (fin3_ne (by omega) (by omega) (by omega)) : QGate (n + 3)) ++
        (encodeQuantumGate (.h ⟨0, by omega⟩ : QGate (n + 3)) ++
          (encodeQuantumGate (.toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (fin3_ne (by omega) (by omega) (by omega)) (fin3_ne (by omega) (by omega) (by omega)) : QGate (n + 3)) ++
            encodeQuantumGate (.h ⟨1, by omega⟩ : QGate (n + 3)))) =
        encodeQuantumGates (m := n + 3) [.toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (fin3_ne (by omega) (by omega) (by omega)) (fin3_ne (by omega) (by omega) (by omega)),
          .h ⟨0, by omega⟩,
          .toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (fin3_ne (by omega) (by omega) (by omega)) (fin3_ne (by omega) (by omega) (by omega)),
          .h ⟨1, by omega⟩] := by
      simp [encodeQuantumGates]
    rw [hout] at hall
    exact hall.mono (by unfold cb; omega)
  have hLoop : ∀ (n k : Nat) (ρ : Regs NR) (p : Nat),
      Clean ρ → ρ rCTmp = 0 → ρ (0 : Rg) = k →
      Runs (k := NR) [] (.whileNZ (0 : Rg) (.seq (.dec (0 : Rg)) emit2Blocks))
        ρ p (setR ρ (0 : Rg) 0) p (k * (cb 10 6100 2) + 2)
        (encodeQuantumGates (m := n + 3) (repeatPlusBlock ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
          (fin3_ne (by omega) (by omega) (by omega)) (fin3_ne (by omega) (by omega) (by omega)) (2 * k))) := by
    intro n k
    induction k with
    | zero =>
      intro ρ p _ _ h0
      have hEq : setR ρ (0 : Rg) 0 = ρ := setR_of_eq ρ (0 : Rg) 0 h0
      rw [hEq]; simp [repeatPlusBlock, encodeQuantumGates]
      exact ⟨2, Nat.le_refl _, .whileZ h0⟩
    | succ k ih =>
      intro ρ p hc htmp hk
      have hNZ : ρ (0 : Rg) ≠ 0 := by omega
      have rDec := Runs.dec (w := []) (0 : Rg) ρ p
      let ρ1 := setR ρ (0 : Rg) k
      have hDecEq : setR ρ (0 : Rg) (ρ (0 : Rg) - 1) = ρ1 := by simp [ρ1, hk]
      rw [hDecEq] at rDec
      have hc1 : Clean ρ1 := hc.setR (0 : Rg) (by decide) k
      have htmp1 : ρ1 rCTmp = 0 := by dsimp [ρ1]; rw [setR_other _ _ (by decide)]; exact htmp
      have rB1 := hEmitBlock n ρ1 p hc1 htmp1
      have rB2 := hEmitBlock n ρ1 p hc1 htmp1
      have rBody := rDec.seq (rB1.seq rB2)
      have rRest := ih ρ1 p hc1 htmp1 (by simp [ρ1])
      have hSet0 : setR ρ1 (0 : Rg) 0 = setR ρ (0 : Rg) 0 := by simp [ρ1]
      rw [hSet0] at rRest
      obtain ⟨c1, hc1', he1⟩ := rBody
      obtain ⟨c2, hc2', he2⟩ := rRest
      have hOut : ([] ++ (encodeQuantumGates (m := n + 3) [.toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (fin3_ne (by omega) (by omega) (by omega)) (fin3_ne (by omega) (by omega) (by omega)),
              .h ⟨0, by omega⟩,
              .toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (fin3_ne (by omega) (by omega) (by omega)) (fin3_ne (by omega) (by omega) (by omega)),
              .h ⟨1, by omega⟩] ++
            encodeQuantumGates (m := n + 3) [.toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (fin3_ne (by omega) (by omega) (by omega)) (fin3_ne (by omega) (by omega) (by omega)),
              .h ⟨0, by omega⟩,
              .toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (fin3_ne (by omega) (by omega) (by omega)) (fin3_ne (by omega) (by omega) (by omega)),
              .h ⟨1, by omega⟩])) ++
          encodeQuantumGates (m := n + 3) (repeatPlusBlock ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
            (fin3_ne (by omega) (by omega) (by omega)) (fin3_ne (by omega) (by omega) (by omega)) (2 * k)) =
          encodeQuantumGates (m := n + 3) (repeatPlusBlock ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
            (fin3_ne (by omega) (by omega) (by omega)) (fin3_ne (by omega) (by omega) (by omega)) (2 * (k + 1))) := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
        simp only [repeatPlusBlock, encodeQuantumGates_append, List.nil_append, List.append_assoc]
      refine Runs.out (⟨c1 + c2 + 4, ?_, .whileS hNZ he1 he2⟩ : Runs _ _ _ _ _ _ ((k + 1) * cb 10 6100 2 + 2) _) hOut
      rw [Nat.succ_mul]; unfold cb at hc1' hc2' ⊢; omega
  have hn : PolyBounded (fun n => n) :=
    PolyBounded.mono (fun n => by rw [Nat.pow_one]; omega) (PolyBounded.succ_pow 1)
  have hcost : PolyBounded (fun n => n * cb 10 6100 2 + cb 10 5000 2) :=
    PolyBounded.add
      (PolyBounded.mul hn (PolyBounded.const (cb 10 6100 2)))
      (PolyBounded.const (cb 10 5000 2))
  unfold PUniformQuantum
  refine polyTime_compose polyTimeComputable_nil conePlusWitnessEmitter
    (fun n => encodeQuantumCircuit (conePlusWitnessFamily n))
    (fun n => n * cb 10 6100 2 + cb 10 5000 2) hcost ?_
  intro n
  let ρ0 := regs0 NR n
  have hc0 : Clean ρ0 := regs0_clean n
  have htmp0 : ρ0 rCTmp = 0 := regs0_ne_zero n rCTmp (by decide)
  have h0 : ρ0 (0 : Rg) = n := rfl
  have r1 := hEmitConst 3 ρ0 0 hc0 htmp0 (by omega)
  have r2 : Runs (k := NR) [] (.emit .sep) ρ0 0 ρ0 0 1 [.sep] := Runs.emit .sep ρ0 0
  have r3 := hEmitConst 2 ρ0 0 hc0 htmp0 (by omega)
  have r4 : Runs (k := NR) [] (.emit .sep) ρ0 0 ρ0 0 1 [.sep] := Runs.emit .sep ρ0 0
  have r5 := hEmitH n 0 (by omega) (by omega) ρ0 0 hc0 htmp0
  have r6 := hEmitH n 1 (by omega) (by omega) ρ0 0 hc0 htmp0
  have r7 := hEmitH n 2 (by omega) (by omega) ρ0 0 hc0 htmp0
  have r8 := hLoop n n ρ0 0 hc0 htmp0 h0
  let ρ1 := setR ρ0 (0 : Rg) 0
  have hc1 : Clean ρ1 := hc0.setR (0 : Rg) (by decide) 0
  have htmp1 : ρ1 rCTmp = 0 := by dsimp [ρ1]; rw [setR_other _ _ (by decide)]; exact htmp0
  have r9 := hEmitT n ρ1 0 hc1 htmp1
  have r10 := hEmitH n 2 (by omega) (by omega) ρ1 0 hc1 htmp1
  have r11 := hEmitX n 2 (by omega) (by omega) ρ1 0 hc1 htmp1
  have hall := r1.seq (r2.seq (r3.seq (r4.seq (r5.seq (r6.seq (r7.seq (r8.seq (r9.seq (r10.seq r11)))))))))
  obtain ⟨c, hc, he⟩ := hall
  refine ⟨ρ1, 0, c, ?_, ?_⟩
  · have hconst : cb 10 300 2 + (1 + (cb 10 300 2 + (1 + (cb 10 400 2 + (cb 10 400 2 + (cb 10 400 2 +
        (2 + (cb 10 1000 2 + (cb 10 400 2 + cb 10 400 2))))))))) ≤ cb 10 5000 2 := by
      unfold cb; omega
    omega
  · have hOut : encodeNat 3 ++ ([.sep] ++ (encodeNat 2 ++ ([.sep] ++
        (encodeQuantumGate (.h ⟨0, by omega⟩ : QGate (n + 3)) ++
        (encodeQuantumGate (.h ⟨1, by omega⟩ : QGate (n + 3)) ++
        (encodeQuantumGate (.h ⟨2, by omega⟩ : QGate (n + 3)) ++
        (encodeQuantumGates (m := n + 3) (repeatPlusBlock ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (fin3_ne (by omega) (by omega) (by omega)) (fin3_ne (by omega) (by omega) (by omega)) (2 * n)) ++
        (encodeQuantumGate (.toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (fin3_ne (by omega) (by omega) (by omega)) (fin3_ne (by omega) (by omega) (by omega)) : QGate (n + 3)) ++
        (encodeQuantumGate (.h ⟨2, by omega⟩ : QGate (n + 3)) ++
         encodeQuantumGate (.x ⟨2, by omega⟩ : QGate (n + 3))))))))))) =
        encodeQuantumCircuit (conePlusWitnessFamily n) := by
      simp [encodeQuantumCircuit, conePlusWitnessFamily, encodeHeader, encodeQuantumGates_append,
        encodeQuantumGates, List.append_assoc]
    rw [hOut] at he; exact he

/-- **STRICT-SEPARATION WITNESS THEOREM (PROVED, ZERO `sorry`).**
    `normalizeConePlus` strictly beats `LogHadamard`, `LogToffoli`, `SplitLogToffoli`,
    `normalizeConeH`, `normalizeConeHT`, `normalizeConeBasisHT`, `normalizeConeCommute`,
    AND `normalizeConeCascade` simultaneously on the explicit P-uniform poly-size family
    `conePlusWitnessFamily`, collapsing it to `0` Toffolis and `0` Hadamards and
    placing its language in `UniformP`. -/
theorem conePlusWitnessFamily_strict_separation :
    PUniformQuantum conePlusWitnessFamily ∧
    PolyBounded (fun n => (conePlusWitnessFamily n).ancillas) ∧
    PolyBounded (fun n => (conePlusWitnessFamily n).gates.length) ∧
    DecidesQuantum conePlusWitnessFamily conePlusWitnessLang ∧
    ¬ LogHadamard conePlusWitnessFamily ∧
    ¬ LogToffoli conePlusWitnessFamily ∧
    ¬ SplitLogToffoli conePlusWitnessFamily ∧
    ¬ LogHadamard (fun n => normalizeConeH (conePlusWitnessFamily n)) ∧
    ¬ SplitLogToffoli (fun n => normalizeConeH (conePlusWitnessFamily n)) ∧
    ¬ LogHadamard (fun n => normalizeConeHT (conePlusWitnessFamily n)) ∧
    ¬ SplitLogToffoli (fun n => normalizeConeHT (conePlusWitnessFamily n)) ∧
    ¬ LogHadamard (fun n => normalizeConeBasisHT (conePlusWitnessFamily n)) ∧
    ¬ SplitLogToffoli (fun n => normalizeConeBasisHT (conePlusWitnessFamily n)) ∧
    ¬ LogHadamard (fun n => normalizeConeCommute (conePlusWitnessFamily n)) ∧
    ¬ SplitLogToffoli (fun n => normalizeConeCommute (conePlusWitnessFamily n)) ∧
    ¬ LogHadamard (fun n => normalizeConeCascade (conePlusWitnessFamily n)) ∧
    ¬ SplitLogToffoli (fun n => normalizeConeCascade (conePlusWitnessFamily n)) ∧
    SplitLogToffoli (fun n => normalizeConePlus (conePlusWitnessFamily n)) ∧
    LogHadamard (fun n => normalizeConePlus (conePlusWitnessFamily n)) ∧
    UniformP conePlusWitnessLang := by
  have hNoLog : ∀ (g : Nat → Nat), (∀ n, 1 ≤ n → 2 * n ≤ g n) →
      ¬ ∃ c d, ∀ n, g n ≤ c * Nat.log2 n + d := by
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
    have hge := hg (2 ^ (c + d + 12)) hpos
    rw [Nat.log2_two_pow] at hspec2
    have hbd3 : c * (c + d + 12) + d ≤ (c + d + 8) * (c + d + 8) := by
      have h1 : c * (c + d + 12) = c * (c + d + 8) + c * 4 := Nat.mul_add c (c + d + 8) 4
      have h2 : (c + 5) * (c + d + 8) = c * (c + d + 8) + 5 * (c + d + 8) := Nat.add_mul c 5 (c + d + 8)
      have h3 : (c + 5) * (c + d + 8) ≤ (c + d + 8) * (c + d + 8) := Nat.mul_le_mul_right _ (by omega)
      omega
    omega
  have hNotLogH : ¬ LogHadamard conePlusWitnessFamily :=
    hNoLog (fun n => hCount (conePlusWitnessFamily n).gates) (fun n _ => by
      have := (conePlusWitnessFamily_counts n).1; omega)
  have hNotLogT : ¬ LogToffoli conePlusWitnessFamily :=
    hNoLog (fun n => toffoliCount (conePlusWitnessFamily n).gates) (fun n _ => by
      have := (conePlusWitnessFamily_counts n).2.1; omega)
  have hNotSplit : ¬ SplitLogToffoli conePlusWitnessFamily :=
    hNoLog (fun n => postHToffoliCount (conePlusWitnessFamily n)) (fun n _ => by
      have := (conePlusWitnessFamily_counts n).2.2; omega)
  have hNotConeH_LogH : ¬ LogHadamard (fun n => normalizeConeH (conePlusWitnessFamily n)) :=
    hNoLog (fun n => hCount (normalizeConeH (conePlusWitnessFamily n)).gates) (fun n _ => by
      rw [normalizeConeH_conePlusWitnessFamily n]; have := (conePlusWitnessFamily_counts n).1; omega)
  have hNotConeH_Split : ¬ SplitLogToffoli (fun n => normalizeConeH (conePlusWitnessFamily n)) :=
    hNoLog (fun n => postHToffoliCount (normalizeConeH (conePlusWitnessFamily n))) (fun n _ => by
      rw [normalizeConeH_conePlusWitnessFamily n]; have := (conePlusWitnessFamily_counts n).2.2; omega)
  have hNotConeHT_LogH : ¬ LogHadamard (fun n => normalizeConeHT (conePlusWitnessFamily n)) :=
    hNoLog (fun n => hCount (normalizeConeHT (conePlusWitnessFamily n)).gates) (fun n _ => by
      rw [normalizeConeHT_conePlusWitnessFamily n]; have := (conePlusWitnessFamily_counts n).1; omega)
  have hNotConeHT_Split : ¬ SplitLogToffoli (fun n => normalizeConeHT (conePlusWitnessFamily n)) :=
    hNoLog (fun n => postHToffoliCount (normalizeConeHT (conePlusWitnessFamily n))) (fun n _ => by
      rw [normalizeConeHT_conePlusWitnessFamily n]; have := (conePlusWitnessFamily_counts n).2.2; omega)
  have hNotConeBasis_LogH : ¬ LogHadamard (fun n => normalizeConeBasisHT (conePlusWitnessFamily n)) :=
    hNoLog (fun n => hCount (normalizeConeBasisHT (conePlusWitnessFamily n)).gates) (fun n _ => by
      rw [normalizeConeBasisHT_conePlusWitnessFamily n]; have := (conePlusWitnessFamily_counts n).1; omega)
  have hNotConeBasis_Split : ¬ SplitLogToffoli (fun n => normalizeConeBasisHT (conePlusWitnessFamily n)) :=
    hNoLog (fun n => postHToffoliCount (normalizeConeBasisHT (conePlusWitnessFamily n))) (fun n _ => by
      rw [normalizeConeBasisHT_conePlusWitnessFamily n]; have := (conePlusWitnessFamily_counts n).2.2; omega)
  have hNotConeComm_LogH : ¬ LogHadamard (fun n => normalizeConeCommute (conePlusWitnessFamily n)) :=
    hNoLog (fun n => hCount (normalizeConeCommute (conePlusWitnessFamily n)).gates) (fun n _ => by
      rw [normalizeConeCommute_conePlusWitnessFamily n]; have := (conePlusWitnessFamily_counts n).1; omega)
  have hNotConeComm_Split : ¬ SplitLogToffoli (fun n => normalizeConeCommute (conePlusWitnessFamily n)) :=
    hNoLog (fun n => postHToffoliCount (normalizeConeCommute (conePlusWitnessFamily n))) (fun n _ => by
      rw [normalizeConeCommute_conePlusWitnessFamily n]; have := (conePlusWitnessFamily_counts n).2.2; omega)
  have hNotConeCasc_LogH : ¬ LogHadamard (fun n => normalizeConeCascade (conePlusWitnessFamily n)) :=
    hNoLog (fun n => hCount (normalizeConeCascade (conePlusWitnessFamily n)).gates) (fun n _ => by
      rw [normalizeConeCascade_conePlusWitnessFamily n]; have := (conePlusWitnessFamily_counts n).1; omega)
  have hNotConeCasc_Split : ¬ SplitLogToffoli (fun n => normalizeConeCascade (conePlusWitnessFamily n)) :=
    hNoLog (fun n => postHToffoliCount (normalizeConeCascade (conePlusWitnessFamily n))) (fun n _ => by
      rw [normalizeConeCascade_conePlusWitnessFamily n]; have := (conePlusWitnessFamily_counts n).2.2; omega)
  have hPlusSplit : SplitLogToffoli (fun n => normalizeConePlus (conePlusWitnessFamily n)) :=
    ⟨0, 0, fun n => by rw [normalizeConePlus_conePlusWitnessFamily_postHToffoli n]; omega⟩
  have hPlusLogH : LogHadamard (fun n => normalizeConePlus (conePlusWitnessFamily n)) :=
    ⟨0, 0, fun n => by rw [normalizeConePlus_conePlusWitnessFamily_hCount n]; omega⟩
  have hInP : UniformP conePlusWitnessLang :=
    normalizeConePlus_splitLogToffoli_in_uniformP
      conePlusWitnessFamily_pUniform
      conePlusWitnessFamily_anc_poly
      conePlusWitnessFamily_gates_poly
      conePlusWitnessFamily_decides
      hPlusSplit
  exact ⟨conePlusWitnessFamily_pUniform, conePlusWitnessFamily_anc_poly,
    conePlusWitnessFamily_gates_poly, conePlusWitnessFamily_decides,
    hNotLogH, hNotLogT, hNotSplit,
    hNotConeH_LogH, hNotConeH_Split,
    hNotConeHT_LogH, hNotConeHT_Split,
    hNotConeBasis_LogH, hNotConeBasis_Split,
    hNotConeComm_LogH, hNotConeComm_Split,
    hNotConeCasc_LogH, hNotConeCasc_Split,
    hPlusSplit, hPlusLogH, hInP⟩


/-! ## 6. Tightened Irreducible Open Residual: `NormalizedConePlusCoreCompressionOpen` -/

/-- **TIGHTEST IRREDUCIBLE OPEN RESIDUAL.**
    Every P-uniform poly-size quantum family whose `normalizeConePlus` normal form
    still fails BOTH `SplitLogToffoli` and `LogHadamard` can be compressed to a
    P-uniform poly-size `SplitLogToffoli` family deciding the same language. -/
def NormalizedConePlusCoreCompressionOpen : Prop :=
  ∀ (L : Language) (f : QuantumFamily),
    PUniformQuantum f →
    PolyBounded (fun n => (f n).ancillas) →
    PolyBounded (fun n => (f n).gates.length) →
    DecidesQuantum f L →
    ¬ SplitLogToffoli (fun n => normalizeConePlus (f n)) →
    ¬ LogHadamard (fun n => normalizeConePlus (f n)) →
    ∃ f' : QuantumFamily,
      PUniformQuantum f' ∧
      PolyBounded (fun n => (f' n).ancillas) ∧
      PolyBounded (fun n => (f' n).gates.length) ∧
      DecidesQuantum f' L ∧
      SplitLogToffoli f'

/-- **EXACT BICONDITIONAL (PROVED).**
    `NormalizedConePlusCoreCompressionOpen ↔ InterleavedInterferenceCompressionOpen`. -/
theorem normalizedConePlusCoreCompression_iff_interleavedInterference :
    NormalizedConePlusCoreCompressionOpen ↔ InterleavedInterferenceCompressionOpen := by
  constructor
  · intro hCore L f hunif hanc hsz hdec
    by_cases hSplit : SplitLogToffoli (fun n => normalizeConePlus (f n))
    · exact ⟨fun n => normalizeConePlus (f n),
        normalizeConePlus_pUniform f hunif hanc hsz,
        hanc,
        PolyBounded.mono (fun n => normalizeConePlus_gates_le (f n)) hsz,
        normalizeConePlus_decides hdec,
        hSplit⟩
    · by_cases hLogH : LogHadamard (fun n => normalizeConePlus (f n))
      · have hInP : UniformP L :=
          normalizeConePlus_logH_in_uniformP hunif hanc hsz hdec hLogH
        obtain ⟨cf, hcfU, hcfAnc, hcfSz, hcfDec⟩ := hInP
        refine ⟨compileFamily cf,
          pUniform_compile cf hcfU,
          hcfAnc,
          PolyBounded.mono (fun n => by
            show (compileGates (cf n).gates).length ≤ 2 * (cf n).gates.length
            rw [compileGates_length]; exact Nat.le_refl _) (PolyBounded.scale 2 hcfSz),
          ?_,
          ⟨0, 0, fun n => by
            have h0 : hCount (compileGates (cf n).gates) = 0 := compileGates_hCount (cf n).gates
            have hnil : (splitAtFirstH (compileGates (cf n).gates)).2 = [] := by
              have haux : ∀ gs : List (QGate (n + (cf n).ancillas)), hCount gs = 0 → (splitAtFirstH gs).2 = [] := by
                intro gs
                induction gs with
                | nil => intro _; rfl
                | cons g rest ih =>
                  intro h0'
                  cases g with
                  | h _ => simp [hCount] at h0'
                  | x _ => simp only [splitAtFirstH]; exact ih (by simpa [hCount] using h0')
                  | cnot _ _ _ => simp only [splitAtFirstH]; exact ih (by simpa [hCount] using h0')
                  | toffoli _ _ _ _ _ => simp only [splitAtFirstH]; exact ih (by simpa [hCount] using h0')
              exact haux (compileGates (cf n).gates) h0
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
    `NormalizedConePlusCoreCompressionOpen ↔ NormalizedConeCascadeCoreCompressionOpen`. -/
theorem normalizedConePlusCoreCompression_iff_normalizedConeCascadeCoreCompression :
    NormalizedConePlusCoreCompressionOpen ↔ NormalizedConeCascadeCoreCompressionOpen :=
  normalizedConePlusCoreCompression_iff_interleavedInterference.trans
    normalizedConeCascadeCoreCompression_iff_interleavedInterference.symm

/-- **EXACT BICONDITIONAL (PROVED).**
    `NormalizedConePlusCoreCompressionOpen ↔ P_eq_BQP_uniform`. -/
theorem normalizedConePlusCoreCompression_iff_P_eq_BQP :
    NormalizedConePlusCoreCompressionOpen ↔ P_eq_BQP_uniform :=
  normalizedConePlusCoreCompression_iff_interleavedInterference.trans
    interleavedInterferenceCompression_iff_P_eq_BQP

end PropPlusUniform
end PvsBQP
