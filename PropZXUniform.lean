import PropZXCore
import PropPlusUniform

/-!
# Unconditional P-Uniformity of `propZX` & `normalizeConeZX`, Strict Separation & Tightened Residual

1. **Single-pass `BitArrayRM` emitter (`propZXEmitter`)** proving `propZX_pUniform`:
   - Bit-array `0` stores the monotone `dirty[w]` mask (`w` is known iff `w < c.ancillas ∧ A 0 w = false`).
   - Bit-array `1` stores two monotone unary counters per wire at stride `G + 1`:
     - slot `2 * w`: `flips w` (X-flip parity)
     - slot `2 * w + 1`: `hads w` (H-toggle parity)
     encoding all four known Z/X basis states directly as `(hads w % 2, flips w % 2)`:
     `(0, 0) = |0⟩`, `(0, 1) = |1⟩`, `(1, 0) = |+⟩`, `(1, 1) = |-⟩`.
2. **Composed P-uniformity & `UniformP` theorems** for `reduceZXCascade` and `normalizeConeZX`.
3. **Strict-separation witness (`coneZXWitnessFamily`)** proving `coneZXWitnessFamily_strict_separation`:
   simultaneously defeats `LogHadamard`, `LogToffoli`, `SplitLogToffoli`, and all post-`normalizeConeH`,
   post-`normalizeConeHT`, post-`normalizeConeBasisHT`, post-`normalizeConeCommute`,
   post-`normalizeConeCascade`, AND post-`normalizeConePlus` bounds, yet collapses to `[.x a2]`
   (`0` post-H Toffolis and `0` Hadamards) under `normalizeConeZX` and lands in `UniformP`.
4. **Tightened irreducible open residual (`NormalizedConeZXCoreCompressionOpen`)** and its exact
   biconditionals with `NormalizedConePlusCoreCompressionOpen`,
   `InterleavedInterferenceCompressionOpen`, and `P_eq_BQP_uniform`.
-/

namespace PvsBQP
namespace PropZXUniform

open RM ReduceHUniform BitArrayRM SparseHadamardAttack InterferenceAttack FinalInterferenceAttack
open ElimZeroCtrlUniform CancelAdjTUniform NormalizeConeHTUniform PropBasisCore PropBasisUniform
open CommuteCancelCore CommuteCancelUniform CascadeCore CascadeUniform
open PropPlusCore PropPlusUniform PropZXCore

/-! ## 1. Bit-Array Invariant for 5-State Z/X-Basis Propagation -/

/-- Monotone two-array invariant for 5-state propagation:
    - Array `0` holds `dirty[w]` (true once wire `w` becomes `unknown`).
    - Array `1` holds two unary counters per wire at stride `stride`:
      slot `2 * w` stores `flips w < stride`, slot `2 * w + 1` stores `hads w < stride`. -/
def ArrInv5 {m : Nat} (stride : Nat) (flips hads : Fin m → Nat) (A : Arrs) : Prop :=
  (∀ w : Fin m, flips w < stride) ∧
  (∀ w : Fin m, hads w < stride) ∧
  (∀ (w : Fin m) (j : Nat), j < stride → A 1 ((2 * w.val) * stride + j) = decide (j < flips w)) ∧
  (∀ (w : Fin m) (j : Nat), j < stride → A 1 ((2 * w.val + 1) * stride + j) = decide (j < hads w))

def stateOfArr5 {m : Nat} (anc : Nat) (flips hads : Fin m → Nat) (A : Arrs) : Fin m → WireState5 :=
  fun w =>
    if w.val < anc ∧ A 0 w.val = false then
      if hads w % 2 = 0 then
        if flips w % 2 = 0 then .zero else .one
      else
        if flips w % 2 = 0 then .plus else .minus
    else .unknown

def stateCode5 : WireState5 → Nat
  | .zero => 0
  | .one => 1
  | .plus => 2
  | .minus => 3
  | .unknown => 4

theorem arrInv5_to_arrInv4_zero {m : Nat} {stride : Nat} {flips hads : Fin m → Nat} {A : Arrs}
    (h : ArrInv5 stride flips hads A) :
    ArrInv4 (m := m) 0 stride flips hads A :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, fun _ hlt => absurd hlt (Nat.not_lt_zero _)⟩

theorem arrInv5_init {m : Nat} (G : Nat) :
    ArrInv5 (m := m) (G + 1) (fun _ => 0) (fun _ => 0) arrs0 :=
  ⟨fun _ => Nat.zero_lt_succ G, fun _ => Nat.zero_lt_succ G,
   fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem stateOfArr5_init (n anc : Nat) :
    stateOfArr5 (m := n + anc) anc (fun _ => 0) (fun _ => 0) arrs0 = initMask5 n anc := by
  funext w
  simp [stateOfArr5, arrs0, initMask5]

theorem arrInv5_dirty {m : Nat} {stride : Nat} {flips hads : Fin m → Nat} {A : Arrs}
    (hInv : ArrInv5 stride flips hads A) (t : Fin m) :
    ArrInv5 stride flips hads (setArr A 0 t.val) := by
  refine ⟨hInv.1, hInv.2.1, ?_, ?_⟩
  · intro w j hj
    unfold setArr
    simp only [show (1 : Fin 2) ≠ 0 from by decide, false_and, ↓reduceIte]
    exact hInv.2.2.1 w j hj
  · intro w j hj
    unfold setArr
    simp only [show (1 : Fin 2) ≠ 0 from by decide, false_and, ↓reduceIte]
    exact hInv.2.2.2 w j hj

theorem stateOfArr5_dirty {m : Nat} (anc : Nat) (flips hads : Fin m → Nat) (A : Arrs) (t : Fin m) :
    stateOfArr5 anc flips hads (setArr A 0 t.val) =
      dirtyState5 (stateOfArr5 anc flips hads A) t := by
  funext w
  unfold stateOfArr5 dirtyState5 updState5 setArr
  by_cases h : w = t
  · subst h; simp
  · have hne : w.val ≠ t.val := fun e => h (Fin.ext e)
    simp [h, hne]

private theorem mul_add_ne_of_ne5 {s a b ja jb : Nat} (hab : a ≠ b) (ha : ja < s) (hb : jb < s) :
    a * s + ja ≠ b * s + jb := by
  intro heq
  rcases Nat.lt_or_gt_of_ne hab with hlt | hgt
  · have : (a + 1) * s ≤ b * s := Nat.mul_le_mul_right s hlt
    have : a * s + s ≤ b * s := by simpa [Nat.add_mul] using this
    omega
  · have : (b + 1) * s ≤ a * s := Nat.mul_le_mul_right s hgt
    have : b * s + s ≤ a * s := by simpa [Nat.add_mul] using this
    omega

theorem arrInv5_flip {m : Nat} {stride : Nat} {flips hads : Fin m → Nat} {A : Arrs}
    (hInv : ArrInv5 stride flips hads A) (t : Fin m)
    (hlt : flips t + 1 < stride) :
    ArrInv5 stride (incCnt flips t) hads (setArr A 1 ((2 * t.val) * stride + flips t)) := by
  refine ⟨?_, hInv.2.1, ?_, ?_⟩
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
        mul_add_ne_of_ne5 (fun e => h (Fin.ext (by omega))) hj (hInv.1 t)
      simp only [h, hne, and_false, ↓reduceIte]
      exact hInv.2.2.1 w j hj
  · intro w j hj
    unfold setArr
    have hne : (2 * w.val + 1) * stride + j ≠ (2 * t.val) * stride + flips t :=
      mul_add_ne_of_ne5 (by omega) hj (hInv.1 t)
    simp only [hne, and_false, ↓reduceIte]
    exact hInv.2.2.2 w j hj

theorem stateOfArr5_flip {m : Nat} (anc stride : Nat) (flips hads : Fin m → Nat) (A : Arrs)
    (t : Fin m)
    (hNotPM : stateOfArr5 anc flips hads A t ≠ .plus ∧ stateOfArr5 anc flips hads A t ≠ .minus) :
    stateOfArr5 anc (incCnt flips t) hads (setArr A 1 ((2 * t.val) * stride + flips t)) =
      flipState5 (stateOfArr5 anc flips hads A) t := by
  funext w
  unfold stateOfArr5 flipState5 updState5 incCnt setArr
  simp only [show (0 : Fin 2) ≠ 1 from by decide, false_and, ↓reduceIte]
  by_cases h : w = t
  · subst h
    simp only [↓reduceIte]
    by_cases hk : w.val < anc ∧ A 0 w.val = false
    · simp only [hk, and_self, ↓reduceIte]
      have hH0 : hads w % 2 = 0 := by
        by_contra hne
        have hf : flips w % 2 = 0 ∨ flips w % 2 = 1 := by omega
        rcases hf with hf0 | hf1
        · exact hNotPM.1 (by unfold stateOfArr5; simp [hk, hne, hf0])
        · exact hNotPM.2 (by unfold stateOfArr5; simp [hk, hne, hf1])
      simp only [hH0, ↓reduceIte]
      have hmod : flips w % 2 = 0 ∨ flips w % 2 = 1 := by omega
      rcases hmod with hm | hm
      · have hm' : (flips w + 1) % 2 ≠ 0 := by omega
        simp [hm, hm', WireState5.flip]
      · have hm' : (flips w + 1) % 2 = 0 := by omega
        simp [hm, hm', WireState5.flip]
    · simp [hk, WireState5.flip]
  · simp [h]

theorem arrInv5_had {m : Nat} {stride : Nat} {flips hads : Fin m → Nat} {A : Arrs}
    (hInv : ArrInv5 stride flips hads A) (t : Fin m)
    (hlt : hads t + 1 < stride) :
    ArrInv5 stride flips (incCnt hads t) (setArr A 1 ((2 * t.val + 1) * stride + hads t)) := by
  refine ⟨hInv.1, ?_, ?_, ?_⟩
  · intro w; unfold incCnt; by_cases h : w = t
    · subst h; simp [hlt]
    · simp [h, hInv.2.1 w]
  · intro w j hj
    unfold setArr
    have hne : (2 * w.val) * stride + j ≠ (2 * t.val + 1) * stride + hads t :=
      mul_add_ne_of_ne5 (by omega) hj (hInv.2.1 t)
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
        rw [hInv.2.2.2 w j hj]
        cases hlt1 : decide (j < hads w) <;> cases hlt2 : decide (j < hads w + 1)
        · rfl
        · simp only [decide_eq_false_iff_not, decide_eq_true_eq] at hlt1 hlt2; omega
        · simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hlt1 hlt2; omega
        · rfl
    · have hne : (2 * w.val + 1) * stride + j ≠ (2 * t.val + 1) * stride + hads t :=
        mul_add_ne_of_ne5 (fun e => h (Fin.ext (by omega))) hj (hInv.2.1 t)
      simp only [h, hne, and_false, ↓reduceIte]
      exact hInv.2.2.2 w j hj

theorem stateOfArr5_had {m : Nat} (anc stride : Nat) (flips hads : Fin m → Nat) (A : Arrs)
    (t : Fin m) :
    stateOfArr5 anc flips (incCnt hads t) (setArr A 1 ((2 * t.val + 1) * stride + hads t)) =
      hadState5 (stateOfArr5 anc flips hads A) t := by
  funext w
  unfold stateOfArr5 hadState5 updState5 incCnt setArr
  simp only [show (0 : Fin 2) ≠ 1 from by decide, false_and, ↓reduceIte]
  by_cases h : w = t
  · subst h
    simp only [↓reduceIte]
    by_cases hk : w.val < anc ∧ A 0 w.val = false
    · simp only [hk, and_self, ↓reduceIte]
      have hh : hads w % 2 = 0 ∨ hads w % 2 = 1 := by omega
      have hf : flips w % 2 = 0 ∨ flips w % 2 = 1 := by omega
      rcases hh with hh0 | hh1 <;> rcases hf with hf0 | hf1
      · have hh' : (hads w + 1) % 2 ≠ 0 := by omega
        simp [hh0, hh', hf0, WireState5.had]
      · have hh' : (hads w + 1) % 2 ≠ 0 := by omega
        have hf' : flips w % 2 ≠ 0 := by omega
        simp [hh0, hh', hf', WireState5.had]
      · have hh' : (hads w + 1) % 2 = 0 := by omega
        have hhne : hads w % 2 ≠ 0 := by omega
        simp [hhne, hh', hf0, WireState5.had]
      · have hh' : (hads w + 1) % 2 = 0 := by omega
        have hhne : hads w % 2 ≠ 0 := by omega
        have hf' : flips w % 2 ≠ 0 := by omega
        simp [hhne, hh', hf', WireState5.had]
    · simp [hk, WireState5.had]
  · simp [h]

/-! ## 2. Register Helpers & `readWireState5` -/

private theorem setR_other' {k : Nat} (ρ : Regs k) {r i : Fin (k + 1)} (v : Nat) (h : i ≠ r) :
    setR ρ r v i = ρ i := by simp [setR, h]

private theorem setR_of_eq' {k : Nat} (ρ : Regs k) (r : Fin (k + 1)) (v : Nat) (h : ρ r = v) :
    setR ρ r v = ρ := by
  funext i; by_cases hi : i = r
  · subst hi; simp [setR, h]
  · simp [setR, hi]

@[simp] private theorem setR_setR' {k : Nat} (ρ : Regs k) (r : Fin (k + 1)) (a b : Nat) :
    setR (setR ρ r a) r b = setR ρ r b := by
  funext i; by_cases h : i = r <;> simp [setR, h]

private theorem ofRuns' {k : Nat} {w : List OutSym} {s : Stmt k} {ρ ρ' : Regs k}
    {p p' c : Nat} {o : List OutSym} {A : Arrs}
    (h : Runs w s ρ p ρ' p' c o) : ArrRuns w (.base s) ρ p A ρ' p' A c o :=
  let ⟨c', hc', he⟩ := h; ⟨c', hc', .base he⟩

private theorem ArrRuns.out' {k : Nat} {w : List OutSym} {s : ArrStmt k} {ρ ρ' : Regs k}
    {p p' c : Nat} {A A' : Arrs} {o o' : List OutSym}
    (h : ArrRuns w s ρ p A ρ' p' A' c o) (ho : o = o') :
    ArrRuns w s ρ p A ρ' p' A' c o' := ho ▸ h

private theorem one_le_pw' (B d : Nat) : 1 ≤ (B + 1) ^ d := Nat.one_le_pow d (B + 1) (by omega)

/-- Set `r := 4`. -/
def setFour (r : Rg) : Stmt NR :=
  .seq (clear r) (.seq (.inc r) (.seq (.inc r) (.seq (.inc r) (.inc r))))

theorem setFour_spec {w : List OutSym} (B : Nat) (r : Rg) (ρ : Regs NR) (p : Nat) (hrB : ρ r ≤ B) :
    Runs w (setFour r) ρ p (setR ρ r 4) p (6 * B + 10) [] := by
  have r1 := clear_spec (w := w) r ρ p
  have r2 := Runs.inc (w := w) r (setR ρ r 0) p
  have r3 := Runs.inc (w := w) r (setR ρ r 1) p
  have r4 := Runs.inc (w := w) r (setR ρ r 2) p
  have r5 := Runs.inc (w := w) r (setR ρ r 3) p
  have heq2 : setR (setR ρ r 0) r ((setR ρ r 0) r + 1) = setR ρ r 1 := by simp
  have heq3 : setR (setR ρ r 1) r ((setR ρ r 1) r + 1) = setR ρ r 2 := by simp
  have heq4 : setR (setR ρ r 2) r ((setR ρ r 2) r + 1) = setR ρ r 3 := by simp
  have heq5 : setR (setR ρ r 3) r ((setR ρ r 3) r + 1) = setR ρ r 4 := by simp
  rw [heq2] at r2; rw [heq3] at r3; rw [heq4] at r4; rw [heq5] at r5
  exact ((r1.seq (r2.seq (r3.seq (r4.seq r5)))).mono (by omega)).out (by simp)

/-- Branch on `r = 3` without modifying `r`. -/
def ifEq3 (r : Rg) (sThen sElse : Stmt NR) : Stmt NR :=
  .ifZ r sElse (.seq (.dec r) (ifEq2 r (.seq (.inc r) sThen) (.seq (.inc r) sElse)))

theorem ifEq3_spec {w : List OutSym} {r : Rg} {sThen sElse : Stmt NR} {ρ ρ' : Regs NR}
    {p p' c : Nat} {o : List OutSym}
    (h : if ρ r = 3 then Runs w sThen ρ p ρ' p' c o else Runs w sElse ρ p ρ' p' c o) :
    Runs w (ifEq3 r sThen sElse) ρ p ρ' p' (c + 34) o := by
  by_cases h0 : ρ r = 0
  · have hne3 : ρ r ≠ 3 := by omega
    simp only [hne3, ↓reduceIte] at h
    rcases h with ⟨c', hc', he⟩
    exact ⟨c' + 2, by omega, .ifZT h0 he⟩
  · have hdec := Runs.dec (w := w) r ρ p
    let ρ1 := setR ρ r (ρ r - 1)
    have hρ1r : ρ1 r = ρ r - 1 := by simp [ρ1]
    have hinc : setR ρ1 r (ρ1 r + 1) = ρ := by
      rw [hρ1r]; dsimp [ρ1]; rw [setR_setR']; exact setR_of_eq' ρ r (ρ r - 1 + 1) (by omega)
    have rinc := Runs.inc (w := w) r ρ1 p
    rw [hinc] at rinc
    have hinner : if ρ1 r = 2 then Runs w (.seq (.inc r) sThen) ρ1 p ρ' p' (1 + c) o
                  else Runs w (.seq (.inc r) sElse) ρ1 p ρ' p' (1 + c) o := by
      by_cases h3 : ρ r = 3
      · have h2 : ρ1 r = 2 := by omega
        simp only [h3, ↓reduceIte] at h
        simp only [h2, ↓reduceIte]
        exact (rinc.seq h).out (by simp)
      · have hne2 : ρ1 r ≠ 2 := by omega
        simp only [h3, ↓reduceIte] at h
        simp only [hne2, ↓reduceIte]
        exact (rinc.seq h).out (by simp)
    have r2 := ifEq2_spec hinner
    have rseq : Runs w (.seq (.dec r) (ifEq2 r (.seq (.inc r) sThen) (.seq (.inc r) sElse)))
        ρ p ρ' p' (2 + (1 + c + 24)) o := (hdec.seq r2).out (by simp)
    rcases rseq with ⟨c', hc', he'⟩
    exact ⟨c' + 4, by omega, .ifZF h0 he'⟩

/-- Read `stateCode5 (stateOfArr5 anc flips hads A w)` into `rDst ∈ {0, 1, 2, 3, 4}`. -/
def readWireState5 (rWire rDst : Rg) : ArrStmt NR :=
  .ifBit 0 rWire
    (.base (setFour rDst))
    (.seq (.base (setLtFlag rPPar rWire rCAnc))
      (.seq (.base (setFour rDst))
        (.whileDec rPPar
          (.seq (scanSlotStmt false rWire rDst)
            (.seq (scanSlotStmt true rWire rPPar)
              (.base (.ifZ rPPar .skip (.seq (clear rPPar) (.seq (.inc rDst) (.inc rDst))))))))))

theorem readWireState5_spec {w : List OutSym} {m : Nat} (B G anc : Nat)
    (flips hads : Fin m → Nat) (A : Arrs) (rWire rDst : Rg) (wi : Fin m)
    (hInv : ArrInv5 (G + 1) flips hads A)
    (hwS : rWire ∉ scratch) (hdS : rDst ∉ scratch)
    (hwd : rWire ≠ rDst) (hwpar : rWire ≠ rPPar) (hwp : rWire ≠ rPPos) (hwr : rWire ≠ rPRem)
    (hdp : rDst ≠ rPPos) (hdr : rDst ≠ rPRem) (hdm : rDst ≠ rPMax)
    (hdstr : rDst ≠ rPStride) (hdpar : rDst ≠ rPPar)
    (ρ : Regs NR) (p : Nat) (hc : Clean ρ)
    (hWire : ρ rWire = wi.val) (hAnc : ρ rCAnc = anc)
    (hMax : ρ rPMax = G) (hStr : ρ rPStride = G + 1)
    (hPosB : ρ rPPos ≤ pposBound B) (hDstB : ρ rDst ≤ B)
    (hRemB : ρ rPRem ≤ B) (hParB : ρ rPPar ≤ B)
    (hmB : m ≤ B) (hAncB : anc ≤ B) (hGB : G + 1 ≤ B) (hB4 : 4 ≤ B) :
    ∃ pos' rem' par',
      pos' ≤ pposBound B ∧ rem' ≤ B ∧ par' ≤ B ∧
      ArrRuns w (readWireState5 rWire rDst) ρ p A
        (setR (setR (setR (setR ρ rPPos pos') rPRem rem') rPPar par') rDst
          (stateCode5 (stateOfArr5 anc flips hads A wi)))
        p A (cb B 5000 4) [] := by
  by_cases hdirty : A 0 wi.val = true
  · have hA : A 0 (ρ rWire) = true := by rw [hWire]; exact hdirty
    have hCode : stateCode5 (stateOfArr5 anc flips hads A wi) = 4 := by
      simp [stateOfArr5, hdirty, stateCode5]
    have r4 := ofRuns' (A := A) (setFour_spec (w := w) B rDst ρ p hDstB)
    have rIf : ArrRuns w (readWireState5 rWire rDst) ρ p A (setR ρ rDst 4) p A (8 * B + 14) [] :=
      let ⟨c, hc', he⟩ := r4
      ⟨2 * ρ rWire + 3 + c, by rw [hWire]; have := wi.isLt; omega, .ifBitT hA he⟩
    refine ⟨ρ rPPos, ρ rPRem, ρ rPPar, hPosB, hRemB, hParB, ?_⟩
    rw [setR_of_eq' _ rPPos _ rfl, setR_of_eq' _ rPRem _ rfl, setR_of_eq' _ rPPar _ rfl, hCode]
    exact rIf.mono (by
      unfold cb
      have h1 : B ≤ (B + 1) ^ 4 := Nat.le_trans (Nat.le_succ B) (Nat.le_self_pow (by decide : 4 ≠ 0) (B + 1))
      have h2 := one_le_pw' B 4; omega)
  · have hdirtyF : A 0 wi.val = false := by cases h : A 0 wi.val <;> simp_all
    have hAF : A 0 (ρ rWire) = false := by rw [hWire]; exact hdirtyF
    have rLt := ofRuns' (A := A) (setLtFlag_spec (w := w) B rPPar rWire rCAnc
      (by decide) hwS (by decide)
      ρ p hc hParB (by rw [hWire]; have := wi.isLt; omega) (by rw [hAnc]; exact hAncB))
    let fl := if wi.val < anc then 1 else 0
    let ρ1 := setR ρ rPPar fl
    have hρ1 : setR ρ rPPar (if ρ rWire < ρ rCAnc then 1 else 0) = ρ1 := by
      rw [hWire, hAnc]
    rw [hρ1] at rLt
    have hDst1 : ρ1 rDst ≤ B := by dsimp [ρ1]; rw [setR_other' _ _ hdpar]; exact hDstB
    have r4 := ofRuns' (A := A) (setFour_spec (w := w) B rDst ρ1 p hDst1)
    let ρ2 := setR ρ1 rDst 4
    by_cases hlt : wi.val < anc
    · have hfl : fl = 1 := by simp [fl, hlt]
      have hPar2 : ρ2 rPPar = 1 := by dsimp [ρ2, ρ1]; rw [setR_other' _ _ (Ne.symm hdpar)]; simp [setR, hfl]
      let ρ3 := setR ρ2 rPPar 0
      have hPar2' : setR ρ2 rPPar (ρ2 rPPar - 1) = ρ3 := by rw [hPar2]
      have hc3 : Clean ρ3 := ((hc.setR rPPar (by decide) fl).setR rDst hdS 4).setR rPPar (by decide) 0
      have hInv4 : ArrInv4 (m := m) 0 (G + 1) flips hads A := arrInv5_to_arrInv4_zero hInv
      have hScan1 := scanSlotStmt_spec (w := w) B 0 G false flips hads A rWire rDst wi hInv4
        hwS hdS hdp hdr hdm ρ3 p hc3
        (by dsimp [ρ3, ρ2, ρ1]; rw [setR_other' _ _ hwpar, setR_other' _ _ hwd, setR_other' _ _ hwpar]; exact hWire)
        (by dsimp [ρ3, ρ2, ρ1]; rw [setR_other' _ _ (by decide), setR_other' _ _ (Ne.symm hdm), setR_other' _ _ (by decide)]; exact hMax)
        (by dsimp [ρ3, ρ2, ρ1]; rw [setR_other' _ _ (by decide), setR_other' _ _ (Ne.symm hdstr), setR_other' _ _ (by decide)]; exact hStr)
        (by dsimp [ρ3, ρ2, ρ1]; rw [setR_other' _ _ (by decide), setR_other' _ _ (Ne.symm hdp), setR_other' _ _ (by decide)]; exact hPosB)
        (by dsimp [ρ3, ρ2, ρ1]; rw [setR_other' _ _ hdpar]; simp [setR]; omega)
        (by dsimp [ρ3, ρ2, ρ1]; rw [setR_other' _ _ (by decide), setR_other' _ _ (Ne.symm hdr), setR_other' _ _ (by decide)]; exact hRemB)
        hmB hGB
      dsimp only [Bool.false_eq_true, ↓reduceIte] at hScan1
      let posF := (2 * wi.val) * (G + 1) + flips wi
      let ρ4 := setR (setR (setR ρ3 rPPos posF) rDst (flips wi % 2)) rPRem 0
      have hc4 : Clean ρ4 := ((hc3.setR rPPos (by decide) posF).setR rDst hdS (flips wi % 2)).setR rPRem (by decide) 0
      have hPosFLe : posF ≤ pposBound B := by
        have h1 : 2 * wi.val ≤ 2 * B + 1 := by have := wi.isLt; omega
        have h2 : flips wi ≤ G := by have := hInv.1 wi; omega
        have h3 : (2 * wi.val) * (G + 1) + (G + 1) = (2 * wi.val + 1) * (G + 1) := (Nat.succ_mul (2 * wi.val) (G + 1)).symm
        have h4 : (2 * wi.val + 1) * (G + 1) ≤ (2 * B + 2) * (B + 1) :=
          Nat.mul_le_mul (by omega) (by omega)
        dsimp [posF, pposBound]; omega
      have hScan2 := scanSlotStmt_spec (w := w) B 0 G true flips hads A rWire rPPar wi hInv4
        hwS (by decide) (by decide) (by decide) (by decide) ρ4 p hc4
        (by dsimp [ρ4, ρ3, ρ2, ρ1]; rw [setR_other' _ _ hwr, setR_other' _ _ hwd, setR_other' _ _ hwp,
            setR_other' _ _ hwpar, setR_other' _ _ hwd, setR_other' _ _ hwpar]; exact hWire)
        (by dsimp [ρ4, ρ3, ρ2, ρ1]; rw [setR_other' _ _ (by decide), setR_other' _ _ (Ne.symm hdm),
            setR_other' _ _ (by decide), setR_other' _ _ (by decide), setR_other' _ _ (Ne.symm hdm),
            setR_other' _ _ (by decide)]; exact hMax)
        (by dsimp [ρ4, ρ3, ρ2, ρ1]; rw [setR_other' _ _ (by decide), setR_other' _ _ (Ne.symm hdstr),
            setR_other' _ _ (by decide), setR_other' _ _ (by decide), setR_other' _ _ (Ne.symm hdstr),
            setR_other' _ _ (by decide)]; exact hStr)
        (by dsimp [ρ4]; rw [setR_other' _ _ (by decide), setR_other' _ _ (Ne.symm hdp)]; simp [setR]; exact hPosFLe)
        (by dsimp [ρ4, ρ3]; rw [setR_other' _ _ (by decide), setR_other' _ _ (Ne.symm hdpar),
            setR_other' _ _ (by decide)]; simp [setR])
        (by dsimp [ρ4]; simp [setR])
        hmB hGB
      dsimp only [↓reduceIte] at hScan2
      let posH := (2 * wi.val + 1) * (G + 1) + hads wi
      have hPosHLe : posH ≤ pposBound B := by
        have h1 : 2 * wi.val + 1 ≤ 2 * B + 1 := by have := wi.isLt; omega
        have h2 : hads wi ≤ G := by have := hInv.2.1 wi; omega
        have h3 : (2 * wi.val + 1) * (G + 1) + (G + 1) = (2 * wi.val + 2) * (G + 1) := (Nat.succ_mul (2 * wi.val + 1) (G + 1)).symm
        have h4 : (2 * wi.val + 2) * (G + 1) ≤ (2 * B + 2) * (B + 1) :=
          Nat.mul_le_mul (by omega) (by omega)
        dsimp [posH, pposBound]; omega
      let ρ5 := setR (setR (setR ρ4 rPPos posH) rPPar (hads wi % 2)) rPRem 0
      have hPar5 : ρ5 rPPar = hads wi % 2 := by
        dsimp [ρ5]; rw [setR_other' _ _ (by decide)]; simp [setR]
      have hDst5 : ρ5 rDst = flips wi % 2 := by
        dsimp [ρ5, ρ4]
        rw [setR_other' _ _ hdr, setR_other' _ _ hdpar, setR_other' _ _ hdp, setR_other' _ _ hdr]; simp [setR]
      let target := setR (setR (setR (setR ρ rPPos posH) rPRem 0) rPPar 0) rDst
        (stateCode5 (stateOfArr5 anc flips hads A wi))
      have rBranch : ArrRuns w (.base (.ifZ rPPar .skip (.seq (clear rPPar) (.seq (.inc rDst) (.inc rDst)))))
          ρ5 p A target p A (12 * B + 20) [] := by
        by_cases hh : hads wi % 2 = 0
        · have hParZ : ρ5 rPPar = 0 := by rw [hPar5, hh]
          have hCode : stateCode5 (stateOfArr5 anc flips hads A wi) = flips wi % 2 := by
            unfold stateOfArr5
            simp only [hlt, hdirtyF, and_self, ↓reduceIte, hh]
            have hm : flips wi % 2 = 0 ∨ flips wi % 2 = 1 := by omega
            rcases hm with h0 | h1
            · simp [h0, stateCode5]
            · simp [h1, stateCode5]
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
          exact ofRuns' ⟨2, by omega, .ifZT hParZ (.skip ρ5 p)⟩
        · have hh1 : hads wi % 2 = 1 := by omega
          have hParNZ : ρ5 rPPar ≠ 0 := by rw [hPar5]; omega
          have hCode : stateCode5 (stateOfArr5 anc flips hads A wi) = flips wi % 2 + 2 := by
            unfold stateOfArr5
            simp only [hlt, hdirtyF, and_self, ↓reduceIte, hh]
            have hm : flips wi % 2 = 0 ∨ flips wi % 2 = 1 := by omega
            rcases hm with h0 | h1
            · simp [h0, stateCode5]
            · simp [h1, stateCode5]
          have rClr := clear_spec (w := w) rPPar ρ5 p
          let ρ6 := setR ρ5 rPPar 0
          have hDst6 : ρ6 rDst = flips wi % 2 := by
            dsimp [ρ6]; rw [setR_other' _ _ hdpar]; exact hDst5
          have rInc1 := Runs.inc (w := w) rDst ρ6 p
          let ρ7 := setR ρ6 rDst (flips wi % 2 + 1)
          have hInc1Eq : setR ρ6 rDst (ρ6 rDst + 1) = ρ7 := by rw [hDst6]
          rw [hInc1Eq] at rInc1
          have rInc2 := Runs.inc (w := w) rDst ρ7 p
          have hInc2Eq : setR ρ7 rDst (ρ7 rDst + 1) = target := by
            dsimp [ρ7, ρ6, target, ρ5, ρ4, ρ3, ρ2, ρ1]
            rw [hCode]
            funext x
            by_cases hxD : x = rDst; · subst hxD; simp [setR]
            by_cases hxPar : x = rPPar; · subst hxPar; simp [setR, hxD]
            by_cases hxRem : x = rPRem; · subst hxRem; simp [setR, hxD, hxPar]
            by_cases hxPos : x = rPPos; · subst hxPos; simp [setR, hxD, hxPar, hxRem]
            simp [setR, hxD, hxPar, hxRem, hxPos]
          rw [hInc2Eq] at rInc2
          have rSeq : Runs w (.seq (clear rPPar) (.seq (.inc rDst) (.inc rDst))) ρ5 p target p (6 * ρ5 rPPar + 2 + (1 + 1)) [] :=
            (rClr.seq (rInc1.seq rInc2)).out (by simp)
          rcases rSeq with ⟨c', hc', he'⟩
          exact ofRuns' ⟨c' + 4, by rw [hPar5, hh1] at hc'; omega, .ifZF hParNZ he'⟩
      have rBody := ArrRuns.out' (o' := []) (hScan1.seq (hScan2.seq rBranch)) (by simp)
      have hTargetPar : target rPPar = 0 := by
        dsimp [target]; rw [setR_other' _ _ (Ne.symm hdpar)]; simp [setR]
      have rWhile : ArrRuns w (.whileDec rPPar (.seq (scanSlotStmt false rWire rDst) (.seq (scanSlotStmt true rWire rPPar) (.base (.ifZ rPPar .skip (.seq (clear rPPar) (.seq (.inc rDst) (.inc rDst)))))))) ρ2 p A target p A
          (cb B 2000 4 + cb B 2000 4 + (12 * B + 20) + 10) [] := by
        rcases rBody with ⟨cB, hcB, heB⟩
        refine ⟨2 + cB + 1 + 2, by omega, ?_⟩
        exact .whileDecS hPar2 heB (.whileDecZ hTargetPar)
      have rAll := ArrRuns.out' (o' := []) (rLt.seq (r4.seq rWhile)) (by simp)
      have rIf : ArrRuns w (readWireState5 rWire rDst) ρ p A target p A (cb B 5000 4) [] := by
        rcases rAll with ⟨cA, hcA, heA⟩
        refine ⟨2 * ρ rWire + 3 + (cA + 1), ?_, .ifBitF hAF heA⟩
        rw [hWire]
        have hwi := wi.isLt
        unfold cb at hcA ⊢
        have h1 : B ≤ (B + 1) ^ 4 := Nat.le_trans (Nat.le_succ B) (Nat.le_self_pow (by decide : 4 ≠ 0) (B + 1))
        have h2 : (B + 1) ^ 1 ≤ (B + 1) ^ 4 :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have h3 := one_le_pw' B 4
        omega
      exact ⟨posH, 0, 0, hPosHLe, Nat.zero_le B, Nat.zero_le B, rIf⟩
    · have hfl : fl = 0 := by simp [fl, hlt]
      have hPar2 : ρ2 rPPar = 0 := by dsimp [ρ2, ρ1]; rw [setR_other' _ _ (Ne.symm hdpar)]; simp [setR, hfl]
      have hCode : stateCode5 (stateOfArr5 anc flips hads A wi) = 4 := by
        simp [stateOfArr5, hlt, stateCode5]
      have rWhile : ArrRuns w (.whileDec rPPar (.seq (scanSlotStmt false rWire rDst) (.seq (scanSlotStmt true rWire rPPar) (.base (.ifZ rPPar .skip (.seq (clear rPPar) (.seq (.inc rDst) (.inc rDst)))))))) ρ2 p A ρ2 p A 2 [] :=
        ⟨2, Nat.le_refl 2, .whileDecZ hPar2⟩
      have rAll := ArrRuns.out' (o' := []) (rLt.seq (r4.seq rWhile)) (by simp)
      have hEq : ρ2 = setR (setR (setR (setR ρ rPPos (ρ rPPos)) rPRem (ρ rPRem)) rPPar 0) rDst 4 := by
        rw [setR_of_eq' _ rPPos _ rfl, setR_of_eq' _ rPRem _ rfl]
        dsimp [ρ2, ρ1]; rw [hfl]
      rw [hEq] at rAll
      have rIf : ArrRuns w (readWireState5 rWire rDst) ρ p A
          (setR (setR (setR (setR ρ rPPos (ρ rPPos)) rPRem (ρ rPRem)) rPPar 0) rDst
            (stateCode5 (stateOfArr5 anc flips hads A wi)))
          p A (cb B 5000 4) [] := by
        rw [hCode]
        rcases rAll with ⟨cA, hcA, heA⟩
        refine ⟨2 * ρ rWire + 3 + (cA + 1), ?_, .ifBitF hAF heA⟩
        rw [hWire]
        have hwi := wi.isLt
        unfold cb at hcA ⊢
        have h1 : B ≤ (B + 1) ^ 4 := Nat.le_trans (Nat.le_succ B) (Nat.le_self_pow (by decide : 4 ≠ 0) (B + 1))
        have h2 : (B + 1) ^ 1 ≤ (B + 1) ^ 4 :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have h3 := one_le_pw' B 4
        omega
      exact ⟨ρ rPPos, ρ rPRem, 0, hPosB, hRemB, Nat.zero_le B, rIf⟩

/-! ### 2b. Single-Step Rewrite Statement & Specification (`computeRewrite5Stmt`) -/

/-- Compute 5-state rewrite action `(rPFlip, rPHad, rPDirty, rPD1, rPD2, rCKnd, rCW1)`
    from `(rCKnd, rCW1, rCW2, rPS1, rPS2, rPST)`. -/
def computeRewrite5Stmt : Stmt NR :=
  .seq (clear rPFlip)
    (.seq (clear rPHad)
      (.seq (clear rPDirty)
        (.seq (clear rPD1)
          (.seq (clear rPD2)
            (.ifZ rCKnd
              -- X: drop if rPST ∈ {2 (plus), 3 (minus)}; else rPFlip := 1
              (ifEq2 rPST .skip (ifEq3 rPST .skip (.inc rPFlip)))
              (ifEq1 rCKnd
                -- CNOT
                (ifEq2 rPST .skip
                  (.ifZ rPS1 .skip
                    (ifEq1 rPS1
                      (ifEq3 rPST .skip (.inc rPFlip))
                      (.seq (.inc rPDirty) (.inc rPD1)))))
                (ifEq2 rCKnd
                  -- Toffoli
                  (ifEq2 rPST .skip
                    (.ifZ rPS1 .skip
                      (.ifZ rPS2 .skip
                        (ifEq1 rPS1
                          (ifEq1 rPS2
                            (ifEq3 rPST .skip (.inc rPFlip))
                            (.seq (.dec rCKnd)
                              (.seq (setE rCW1 (.reg rCW2))
                                (.seq (.inc rPDirty) (.inc rPD1)))))
                          (ifEq1 rPS2
                            (.seq (.dec rCKnd) (.seq (.inc rPDirty) (.inc rPD1)))
                            (.seq (.inc rPDirty) (.seq (.inc rPD1) (.inc rPD2))))))))
                  -- H (rCKnd = 3): always rPHad := 1
                  (.inc rPHad))))))))

/-! ### Pure Single-Step Specification Functions for `propZXGates` -/

def stepOut5 {m : Nat} (s : Fin m → WireState5) : QGate m → List (QGate m)
  | .x t => match s t with | .plus | .minus => [] | _ => [.x t]
  | .h t => [.h t]
  | .cnot c t h =>
    match s c with
    | .zero => []
    | .one => match s t with | .plus | .minus => [] | _ => [.x t]
    | _ => match s t with | .plus => [] | _ => [.cnot c t h]
  | .toffoli a b t ha hb =>
    match s a, s b with
    | .zero, _ | _, .zero => []
    | .one, .one => match s t with | .plus | .minus => [] | _ => [.x t]
    | .one, _ => match s t with | .plus => [] | _ => [.cnot b t hb]
    | _, .one => match s t with | .plus => [] | _ => [.cnot a t ha]
    | _, _ => match s t with | .plus => [] | _ => [.toffoli a b t ha hb]

def stepFlip5 {m : Nat} (s : Fin m → WireState5) : QGate m → Bool
  | .x t => match s t with | .plus | .minus => false | _ => true
  | .h _ => false
  | .cnot c t _ =>
    match s c, s t with
    | .one, .plus | .one, .minus => false
    | .one, _ => true
    | _, _ => false
  | .toffoli a b t _ _ =>
    match s a, s b, s t with
    | .one, .one, .plus | .one, .one, .minus => false
    | .one, .one, _ => true
    | _, _, _ => false

def stepHad5 {m : Nat} (_s : Fin m → WireState5) : QGate m → Bool
  | .h _ => true
  | _ => false

def stepDirty5 {m : Nat} (s : Fin m → WireState5) : QGate m → Bool
  | .x _ => false
  | .h _ => false
  | .cnot c t _ =>
    match s c, s t with
    | .zero, _ | .one, _ | _, .plus => false
    | _, _ => true
  | .toffoli a b t _ _ =>
    match s a, s b, s t with
    | .zero, _, _ | _, .zero, _ | .one, .one, _ | _, _, .plus => false
    | _, _, _ => true

def stepD1_5 {m : Nat} (s : Fin m → WireState5) : QGate m → Bool
  | .cnot c t _ =>
    match s c, s t with
    | .zero, _ | .one, _ | _, .plus => false
    | _, _ => true
  | .toffoli a b t _ _ =>
    match s a, s b, s t with
    | .zero, _, _ | _, .zero, _ | .one, .one, _ | _, _, .plus => false
    | _, _, _ => true
  | _ => false

def stepD2_5 {m : Nat} (s : Fin m → WireState5) : QGate m → Bool
  | .toffoli a b t _ _ =>
    match s a, s b, s t with
    | .zero, _, _ | _, .zero, _ | .one, _, _ | _, .one, _ | _, _, .plus => false
    | _, _, _ => true
  | _ => false

def stepNewKnd5 {m : Nat} (s : Fin m → WireState5) : QGate m → Nat
  | .toffoli a b t _ _ =>
    match s a, s b, s t with
    | .one, .plus, .zero | .one, .plus, .one | .one, .plus, .minus | .one, .plus, .unknown
    | .one, .minus, .zero | .one, .minus, .one | .one, .minus, .minus | .one, .minus, .unknown
    | .one, .unknown, .zero | .one, .unknown, .one | .one, .unknown, .minus | .one, .unknown, .unknown
    | .plus, .one, .zero | .plus, .one, .one | .plus, .one, .minus | .plus, .one, .unknown
    | .minus, .one, .zero | .minus, .one, .one | .minus, .one, .minus | .minus, .one, .unknown
    | .unknown, .one, .zero | .unknown, .one, .one | .unknown, .one, .minus | .unknown, .one, .unknown => 1
    | _, _, _ => 2
  | g => gateKind g

def stepNewW1_5 {m : Nat} (s : Fin m → WireState5) : QGate m → Nat
  | .toffoli a b t _ _ =>
    match s a, s b, s t with
    | .one, .plus, .zero | .one, .plus, .one | .one, .plus, .minus | .one, .plus, .unknown
    | .one, .minus, .zero | .one, .minus, .one | .one, .minus, .minus | .one, .minus, .unknown
    | .one, .unknown, .zero | .one, .unknown, .one | .one, .unknown, .minus | .one, .unknown, .unknown => b.val
    | _, _, _ => a.val
  | g => gateW1 g

def stepNextState5 {m : Nat} (s : Fin m → WireState5) : QGate m → Fin m → WireState5
  | .x t => match s t with | .plus | .minus => s | _ => flipState5 s t
  | .h t => hadState5 s t
  | .cnot c t _ =>
    match s c with
    | .zero => s
    | .one => match s t with | .plus | .minus => s | _ => flipState5 s t
    | _ => match s t with | .plus => s | _ => keepMinusState5 (dirtyState5 s c) t
  | .toffoli a b t _ _ =>
    match s a, s b with
    | .zero, _ | _, .zero => s
    | .one, .one => match s t with | .plus | .minus => s | _ => flipState5 s t
    | .one, _ => match s t with | .plus => s | _ => keepMinusState5 (dirtyState5 s b) t
    | _, .one => match s t with | .plus => s | _ => keepMinusState5 (dirtyState5 s a) t
    | _, _ => match s t with | .plus => s | _ => keepMinusState5 (dirtyState5 (dirtyState5 s a) b) t

theorem propZXGates_step {m : Nat} (s : Fin m → WireState5) (g : QGate m) (rest : List (QGate m)) :
    propZXGates s (g :: rest) = stepOut5 s g ++ propZXGates (stepNextState5 s g) rest := by
  cases g with
  | x t => cases ht : s t <;> simp [propZXGates, stepOut5, stepNextState5, ht]
  | h t => simp [propZXGates, stepOut5, stepNextState5]
  | cnot c t h =>
    cases hc : s c <;> cases ht : s t <;> simp [propZXGates, stepOut5, stepNextState5, hc, ht]
  | toffoli a b t ha hb =>
    cases ha' : s a <;> cases hb' : s b <;> cases ht : s t <;>
      simp [propZXGates, stepOut5, stepNextState5, ha', hb', ht]

private theorem stepNewKnd5_le {m : Nat} (s : Fin m → WireState5) (g : QGate m) :
    stepNewKnd5 s g ≤ 3 := by
  cases g with
  | x _ => simp [stepNewKnd5, gateKind]
  | h _ => simp [stepNewKnd5, gateKind]
  | cnot _ _ _ => simp [stepNewKnd5, gateKind]
  | toffoli a b t _ _ =>
    cases ha : s a <;> cases hb : s b <;> cases ht : s t <;> simp [stepNewKnd5, ha, hb, ht]

private theorem stepNewW1_5_lt {m : Nat} (s : Fin m → WireState5) (g : QGate m) :
    stepNewW1_5 s g < m := by
  cases g with
  | x t => simp [stepNewW1_5, gateW1]
  | h t => simp [stepNewW1_5, gateW1]
  | cnot c _ _ => simp [stepNewW1_5, gateW1]
  | toffoli a b t _ _ =>
    cases ha : s a <;> cases hb : s b <;> cases ht : s t <;>
      simp [stepNewW1_5, ha, hb, ht, a.isLt, b.isLt]

theorem emitDirtyGate5_spec {w : List OutSym} {m : Nat} (B : Nat) (s : Fin m → WireState5) (g : QGate m)
    (hd : stepDirty5 s g = true) (ρ : Regs NR) (p : Nat) (hc : Clean ρ)
    (hK : ρ rCKnd = stepNewKnd5 s g) (h1 : ρ rCW1 = stepNewW1_5 s g)
    (h2 : ρ rCW2 = gateW2 g) (hT : ρ rCWT = gateWT g) (hmB : m ≤ B) :
    Runs w emitFetchedGateClean ρ p ρ p (cb B 500 1) (encodeQuantumGates (stepOut5 s g)) := by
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
    exact (rAll.mono (by unfold cb; have := one_le_pw' B 1; omega)).out (by simp)
  cases g with
  | x t => simp [stepDirty5] at hd
  | h t => simp [stepDirty5] at hd
  | cnot c t h =>
    cases hc' : s c <;> cases ht : s t <;> simp [stepDirty5, hc', ht] at hd
    all_goals
      simp only [stepOut5, hc', ht, encodeQuantumGates, List.append_nil]
      exact emitFetchedGateClean_spec B (.cnot c t h) ρ p hc hK h1 h2 hT hmB
  | toffoli a b t ha hb =>
    cases ha' : s a <;> cases hb' : s b <;> cases ht : s t <;> simp [stepDirty5, ha', hb', ht] at hd
    all_goals
      simp only [stepOut5, stepNewKnd5, stepNewW1_5, ha', hb', ht, gateWT] at hK h1 hT ⊢
      first
        | exact emitCNOTHelper b t hb hK h1 hT
        | exact emitCNOTHelper a t ha hK h1 hT
        | (simp only [encodeQuantumGates, List.append_nil];
           exact emitFetchedGateClean_spec B (.toffoli a b t ha hb) ρ p hc hK h1 h2 hT hmB)

private theorem setR7_eq' (ρ : Regs NR) (r1 r2 r3 r4 r5 r6 r7 : Rg) (v1 v2 v3 v4 v5 v6 v7 : Nat)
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

private theorem setR_eq_ite' {k : Nat} (ρ : Regs k) (r i : Fin (k + 1)) (v : Nat) :
    setR ρ r v i = if i.val = r.val then v else ρ i := by
  simp [setR, Fin.ext_iff]

theorem computeRewrite5Stmt_spec {w : List OutSym} {m : Nat} (B : Nat)
    (s : Fin m → WireState5) (g : QGate m)
    (ρ : Regs NR) (p : Nat) (hc : Clean ρ)
    (hK : ρ rCKnd = gateKind g) (h1 : ρ rCW1 = gateW1 g) (h2 : ρ rCW2 = gateW2 g)
    (hS1 : ρ rPS1 = stateCode5 (s ⟨gateW1 g, gateW1_lt g⟩))
    (hS2 : ρ rPS2 = stateCode5 (s ⟨gateW2 g, gateW2_lt g⟩))
    (hST : ρ rPST = stateCode5 (s ⟨gateWT g, gateWT_lt g⟩))
    (hFlB : ρ rPFlip ≤ B) (hHdB : ρ rPHad ≤ B) (hDrB : ρ rPDirty ≤ B)
    (hD1B : ρ rPD1 ≤ B) (hD2B : ρ rPD2 ≤ B)
    (hmB : m ≤ B) (hB4 : 4 ≤ B) :
    Runs w computeRewrite5Stmt ρ p
      (setR (setR (setR (setR (setR (setR (setR ρ
        rPFlip (if stepFlip5 s g then 1 else 0))
        rPHad (if stepHad5 s g then 1 else 0))
        rPDirty (if stepDirty5 s g then 1 else 0))
        rPD1 (if stepD1_5 s g then 1 else 0))
        rPD2 (if stepD2_5 s g then 1 else 0))
        rCKnd (stepNewKnd5 s g))
        rCW1 (stepNewW1_5 s g))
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
  have hK0 : ρ0 rCKnd = gateKind g := by dsimp [ρ0, ρ4, ρ3, ρ2, ρ1]; simp [setR_eq_ite', hK]
  have h10 : ρ0 rCW1 = gateW1 g := by dsimp [ρ0, ρ4, ρ3, ρ2, ρ1]; simp [setR_eq_ite', h1]
  have h20 : ρ0 rCW2 = gateW2 g := by dsimp [ρ0, ρ4, ρ3, ρ2, ρ1]; simp [setR_eq_ite', h2]
  have hS10 : ρ0 rPS1 = stateCode5 (s ⟨gateW1 g, gateW1_lt g⟩) := by dsimp [ρ0, ρ4, ρ3, ρ2, ρ1]; simp [setR_eq_ite', hS1]
  have hS20 : ρ0 rPS2 = stateCode5 (s ⟨gateW2 g, gateW2_lt g⟩) := by dsimp [ρ0, ρ4, ρ3, ρ2, ρ1]; simp [setR_eq_ite', hS2]
  have hST0 : ρ0 rPST = stateCode5 (s ⟨gateWT g, gateWT_lt g⟩) := by dsimp [ρ0, ρ4, ρ3, ρ2, ρ1]; simp [setR_eq_ite', hST]
  have hFl0 : ρ0 rPFlip = 0 := by dsimp [ρ0, ρ4, ρ3, ρ2, ρ1]; simp [setR_eq_ite']
  have hHd0 : ρ0 rPHad = 0 := by dsimp [ρ0, ρ4, ρ3, ρ2, ρ1]; simp [setR_eq_ite']
  have hDr0 : ρ0 rPDirty = 0 := by dsimp [ρ0, ρ4, ρ3, ρ2, ρ1]; simp [setR_eq_ite']
  have hD10 : ρ0 rPD1 = 0 := by dsimp [ρ0, ρ4, ρ3, ρ2, ρ1]; simp [setR_eq_ite']
  have hD20 : ρ0 rPD2 = 0 := by dsimp [ρ0, ρ4, ρ3, ρ2, ρ1]; simp
  let tgt := setR (setR (setR (setR (setR (setR (setR ρ
    rPFlip (if stepFlip5 s g then 1 else 0))
    rPHad (if stepHad5 s g then 1 else 0))
    rPDirty (if stepDirty5 s g then 1 else 0))
    rPD1 (if stepD1_5 s g then 1 else 0))
    rPD2 (if stepD2_5 s g then 1 else 0))
    rCKnd (stepNewKnd5 s g))
    rCW1 (stepNewW1_5 s g)
  have hOther0 : ∀ x, x ≠ rPFlip → x ≠ rPHad → x ≠ rPDirty → x ≠ rPD1 → x ≠ rPD2 → x ≠ rCKnd → x ≠ rCW1 → ρ0 x = ρ x := by
    intro x h1' h2' h3' h4' h5' _ _
    dsimp [ρ0, ρ4, ρ3, ρ2, ρ1]; simp [setR, h1', h2', h3', h4', h5']
  -- Reusable action helpers from ρ0
  have mkSkip :
      stepFlip5 s g = false → stepHad5 s g = false → stepDirty5 s g = false →
      stepD1_5 s g = false → stepD2_5 s g = false →
      stepNewKnd5 s g = gateKind g → stepNewW1_5 s g = gateW1 g →
      Runs w .skip ρ0 p tgt p 1 [] := by
    intro hf hh hd hd1 hd2 hk hw1
    have heq : ρ0 = tgt := by
      dsimp [tgt]; rw [hf, hh, hd, hd1, hd2, hk, hw1]
      exact setR7_eq' ρ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ρ0 hFl0 hHd0 hDr0 hD10 hD20 hK0 h10 hOther0
    rw [← heq]; exact (Runs.skip ρ0 p).mono (by omega)
  have mkFlip :
      stepFlip5 s g = true → stepHad5 s g = false → stepDirty5 s g = false →
      stepD1_5 s g = false → stepD2_5 s g = false →
      stepNewKnd5 s g = gateKind g → stepNewW1_5 s g = gateW1 g →
      Runs w (.inc rPFlip) ρ0 p tgt p 1 [] := by
    intro hf hh hd hd1 hd2 hk hw1
    have rI := Runs.inc (w := w) rPFlip ρ0 p
    have heq : setR ρ0 rPFlip (ρ0 rPFlip + 1) = tgt := by
      dsimp [tgt]; rw [hf, hh, hd, hd1, hd2, hk, hw1]
      exact setR7_eq' ρ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (by simp [setR, hFl0]) (by rw [setR_other' _ _ (by decide)]; exact hHd0)
        (by rw [setR_other' _ _ (by decide)]; exact hDr0) (by rw [setR_other' _ _ (by decide)]; exact hD10)
        (by rw [setR_other' _ _ (by decide)]; exact hD20) (by rw [setR_other' _ _ (by decide)]; exact hK0)
        (by rw [setR_other' _ _ (by decide)]; exact h10)
        (fun x hx1 hx2 hx3 hx4 hx5 hx6 hx7 => by rw [setR_other' _ _ hx1]; exact hOther0 x hx1 hx2 hx3 hx4 hx5 hx6 hx7)
    rw [heq] at rI; exact rI
  have mkHad :
      stepFlip5 s g = false → stepHad5 s g = true → stepDirty5 s g = false →
      stepD1_5 s g = false → stepD2_5 s g = false →
      stepNewKnd5 s g = gateKind g → stepNewW1_5 s g = gateW1 g →
      Runs w (.inc rPHad) ρ0 p tgt p 1 [] := by
    intro hf hh hd hd1 hd2 hk hw1
    have rI := Runs.inc (w := w) rPHad ρ0 p
    have heq : setR ρ0 rPHad (ρ0 rPHad + 1) = tgt := by
      dsimp [tgt]; rw [hf, hh, hd, hd1, hd2, hk, hw1]
      exact setR7_eq' ρ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (by rw [setR_other' _ _ (by decide)]; exact hFl0) (by simp [setR, hHd0])
        (by rw [setR_other' _ _ (by decide)]; exact hDr0) (by rw [setR_other' _ _ (by decide)]; exact hD10)
        (by rw [setR_other' _ _ (by decide)]; exact hD20) (by rw [setR_other' _ _ (by decide)]; exact hK0)
        (by rw [setR_other' _ _ (by decide)]; exact h10)
        (fun x hx1 hx2 hx3 hx4 hx5 hx6 hx7 => by rw [setR_other' _ _ hx2]; exact hOther0 x hx1 hx2 hx3 hx4 hx5 hx6 hx7)
    rw [heq] at rI; exact rI
  have mkDirty1 :
      stepFlip5 s g = false → stepHad5 s g = false → stepDirty5 s g = true →
      stepD1_5 s g = true → stepD2_5 s g = false →
      stepNewKnd5 s g = gateKind g → stepNewW1_5 s g = gateW1 g →
      Runs w (.seq (.inc rPDirty) (.inc rPD1)) ρ0 p tgt p 2 [] := by
    intro hf hh hd hd1 hd2 hk hw1
    have rA := Runs.inc (w := w) rPDirty ρ0 p
    let ρa := setR ρ0 rPDirty (ρ0 rPDirty + 1)
    have rB := Runs.inc (w := w) rPD1 ρa p
    have heq : setR ρa rPD1 (ρa rPD1 + 1) = tgt := by
      dsimp [tgt, ρa]; rw [hf, hh, hd, hd1, hd2, hk, hw1]
      exact setR7_eq' ρ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (by rw [setR_other' _ _ (by decide), setR_other' _ _ (by decide)]; exact hFl0)
        (by rw [setR_other' _ _ (by decide), setR_other' _ _ (by decide)]; exact hHd0)
        (by rw [setR_other' _ _ (by decide)]; simp [setR, hDr0])
        (by simp [setR_eq_ite', hD10])
        (by rw [setR_other' _ _ (by decide), setR_other' _ _ (by decide)]; exact hD20)
        (by rw [setR_other' _ _ (by decide), setR_other' _ _ (by decide)]; exact hK0)
        (by rw [setR_other' _ _ (by decide), setR_other' _ _ (by decide)]; exact h10)
        (fun x hx1 hx2 hx3 hx4 hx5 hx6 hx7 => by rw [setR_other' _ _ hx4, setR_other' _ _ hx3]; exact hOther0 x hx1 hx2 hx3 hx4 hx5 hx6 hx7)
    rw [heq] at rB; exact (rA.seq rB).out (by simp)
  have mkDirty12 :
      stepFlip5 s g = false → stepHad5 s g = false → stepDirty5 s g = true →
      stepD1_5 s g = true → stepD2_5 s g = true →
      stepNewKnd5 s g = gateKind g → stepNewW1_5 s g = gateW1 g →
      Runs w (.seq (.inc rPDirty) (.seq (.inc rPD1) (.inc rPD2))) ρ0 p tgt p 3 [] := by
    intro hf hh hd hd1 hd2 hk hw1
    have rA := Runs.inc (w := w) rPDirty ρ0 p
    let ρa := setR ρ0 rPDirty (ρ0 rPDirty + 1)
    have rB := Runs.inc (w := w) rPD1 ρa p
    let ρb := setR ρa rPD1 (ρa rPD1 + 1)
    have rC := Runs.inc (w := w) rPD2 ρb p
    have heq : setR ρb rPD2 (ρb rPD2 + 1) = tgt := by
      dsimp [tgt, ρb, ρa]; rw [hf, hh, hd, hd1, hd2, hk, hw1]
      exact setR7_eq' ρ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (by rw [setR_other' _ _ (by decide), setR_other' _ _ (by decide), setR_other' _ _ (by decide)]; exact hFl0)
        (by rw [setR_other' _ _ (by decide), setR_other' _ _ (by decide), setR_other' _ _ (by decide)]; exact hHd0)
        (by rw [setR_other' _ _ (by decide), setR_other' _ _ (by decide)]; simp [setR, hDr0])
        (by simp [setR_eq_ite', hD10])
        (by simp [setR_eq_ite', hD20])
        (by rw [setR_other' _ _ (by decide), setR_other' _ _ (by decide), setR_other' _ _ (by decide)]; exact hK0)
        (by rw [setR_other' _ _ (by decide), setR_other' _ _ (by decide), setR_other' _ _ (by decide)]; exact h10)
        (fun x hx1 hx2 hx3 hx4 hx5 hx6 hx7 => by
          rw [setR_other' _ _ hx5, setR_other' _ _ hx4, setR_other' _ _ hx3]
          exact hOther0 x hx1 hx2 hx3 hx4 hx5 hx6 hx7)
    rw [heq] at rC; exact (rA.seq (rB.seq rC)).out (by simp)
  have mkDecDirty1 :
      gateKind g = 2 →
      stepFlip5 s g = false → stepHad5 s g = false → stepDirty5 s g = true →
      stepD1_5 s g = true → stepD2_5 s g = false →
      stepNewKnd5 s g = 1 → stepNewW1_5 s g = gateW1 g →
      Runs w (.seq (.dec rCKnd) (.seq (.inc rPDirty) (.inc rPD1))) ρ0 p tgt p 4 [] := by
    intro hgk hf hh hd hd1 hd2 hk hw1
    have rDec := Runs.dec (w := w) rCKnd ρ0 p
    let ρa := setR ρ0 rCKnd (ρ0 rCKnd - 1)
    have rA := Runs.inc (w := w) rPDirty ρa p
    let ρb := setR ρa rPDirty (ρa rPDirty + 1)
    have rB := Runs.inc (w := w) rPD1 ρb p
    have heq : setR ρb rPD1 (ρb rPD1 + 1) = tgt := by
      dsimp [tgt, ρb, ρa]; rw [hf, hh, hd, hd1, hd2, hk, hw1]
      exact setR7_eq' ρ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (by rw [setR_other' _ _ (by decide), setR_other' _ _ (by decide), setR_other' _ _ (by decide)]; exact hFl0)
        (by rw [setR_other' _ _ (by decide), setR_other' _ _ (by decide), setR_other' _ _ (by decide)]; exact hHd0)
        (by simp [setR_eq_ite', hDr0])
        (by simp [setR_eq_ite', hD10])
        (by rw [setR_other' _ _ (by decide), setR_other' _ _ (by decide), setR_other' _ _ (by decide)]; exact hD20)
        (by rw [setR_other' _ _ (by decide), setR_other' _ _ (by decide)]; simp [setR, hK0, hgk])
        (by rw [setR_other' _ _ (by decide), setR_other' _ _ (by decide), setR_other' _ _ (by decide)]; exact h10)
        (fun x hx1 hx2 hx3 hx4 hx5 hx6 hx7 => by
          rw [setR_other' _ _ hx4, setR_other' _ _ hx3, setR_other' _ _ hx6]
          exact hOther0 x hx1 hx2 hx3 hx4 hx5 hx6 hx7)
    rw [heq] at rB; exact (rDec.seq (rA.seq rB)).out (by simp)
  have mkDecSwapDirty1 :
      gateKind g = 2 →
      stepFlip5 s g = false → stepHad5 s g = false → stepDirty5 s g = true →
      stepD1_5 s g = true → stepD2_5 s g = false →
      stepNewKnd5 s g = 1 → stepNewW1_5 s g = gateW2 g →
      Runs w (.seq (.dec rCKnd) (.seq (setE rCW1 (.reg rCW2)) (.seq (.inc rPDirty) (.inc rPD1))))
        ρ0 p tgt p (cb B 100 1 + 4) [] := by
    intro hgk hf hh hd hd1 hd2 hk hw1
    have rDec := Runs.dec (w := w) rCKnd ρ0 p
    let ρa := setR ρ0 rCKnd (ρ0 rCKnd - 1)
    have hca : Clean ρa := hc0.setR rCKnd (by decide) _
    have rSet := setE_spec (w := w) B rCW1 (by decide) (.reg rCW2)
      ⟨fun r hr => by simp [Ex.regs] at hr; subst hr; decide, by simp [Ex.need]⟩
      ρa p hca
      (by simp [Ex.AllLe, ρa, setR_eq_ite', h20]; have := gateW2_lt g; omega)
      (by dsimp [ρa]; simp [setR_eq_ite', h10]; have := gateW1_lt g; omega)
    have hEval : (Ex.reg rCW2).eval ρa = gateW2 g := by
      dsimp [Ex.eval, ρa]; rw [setR_other' _ _ (by decide)]; exact h20
    rw [hEval] at rSet
    let ρb := setR ρa rCW1 (gateW2 g)
    have rA := Runs.inc (w := w) rPDirty ρb p
    let ρc := setR ρb rPDirty (ρb rPDirty + 1)
    have rB := Runs.inc (w := w) rPD1 ρc p
    have heq : setR ρc rPD1 (ρc rPD1 + 1) = tgt := by
      dsimp [tgt, ρc, ρb, ρa]; rw [hf, hh, hd, hd1, hd2, hk, hw1]
      exact setR7_eq' ρ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (by rw [setR_other' _ _ (by decide), setR_other' _ _ (by decide), setR_other' _ _ (by decide), setR_other' _ _ (by decide)]; exact hFl0)
        (by rw [setR_other' _ _ (by decide), setR_other' _ _ (by decide), setR_other' _ _ (by decide), setR_other' _ _ (by decide)]; exact hHd0)
        (by simp [setR_eq_ite', hDr0])
        (by simp [setR_eq_ite', hD10])
        (by rw [setR_other' _ _ (by decide), setR_other' _ _ (by decide), setR_other' _ _ (by decide), setR_other' _ _ (by decide)]; exact hD20)
        (by rw [setR_other' _ _ (by decide), setR_other' _ _ (by decide), setR_other' _ _ (by decide)]; simp [setR, hK0, hgk])
        (by rw [setR_other' _ _ (by decide), setR_other' _ _ (by decide)]; simp [setR])
        (fun x hx1 hx2 hx3 hx4 hx5 hx6 hx7 => by
          rw [setR_other' _ _ hx4, setR_other' _ _ hx3, setR_other' _ _ hx7, setR_other' _ _ hx6]
          exact hOther0 x hx1 hx2 hx3 hx4 hx5 hx6 hx7)
    rw [heq] at rB
    exact ((rDec.seq (rSet.seq (rA.seq rB))).mono (by
      simp only [Ex.cc, Ex.dd, Nat.max_self]; unfold cb; have := one_le_pw' B 1; omega)).out (by simp)
  -- Dispatch by gate constructor
  let sX : Stmt NR := ifEq2 rPST .skip (ifEq3 rPST .skip (.inc rPFlip))
  let sCnot1 : Stmt NR := ifEq1 rPS1 (ifEq3 rPST .skip (.inc rPFlip)) (.seq (.inc rPDirty) (.inc rPD1))
  let sCnot : Stmt NR := ifEq2 rPST .skip (.ifZ rPS1 .skip sCnot1)
  let sTof1 : Stmt NR :=
    ifEq1 rPS1
      (ifEq1 rPS2
        (ifEq3 rPST .skip (.inc rPFlip))
        (.seq (.dec rCKnd)
          (.seq (setE rCW1 (.reg rCW2))
            (.seq (.inc rPDirty) (.inc rPD1)))))
      (ifEq1 rPS2
        (.seq (.dec rCKnd) (.seq (.inc rPDirty) (.inc rPD1)))
        (.seq (.inc rPDirty) (.seq (.inc rPD1) (.inc rPD2))))
  let sTof : Stmt NR := ifEq2 rPST .skip (.ifZ rPS1 .skip (.ifZ rPS2 .skip sTof1))
  have rBody : Runs w (.ifZ rCKnd sX (ifEq1 rCKnd sCnot (ifEq2 rCKnd sTof (.inc rPHad))))
      ρ0 p tgt p (cb B 200 1 + 200) [] := by
    cases g with
    | x t =>
      have hKZ : ρ0 rCKnd = 0 := by rw [hK0]; rfl
      have rInner : Runs w sX ρ0 p tgt p (1 + 34 + 24) [] := by
        dsimp [sX]; apply ifEq2_spec
        rw [hST0]; cases ht : s t <;> simp only [gateWT, ht, stateCode5]
        · simp only [show (0 : Nat) ≠ 2 by decide, ↓reduceIte]
          apply ifEq3_spec; rw [hST0]; simp only [gateWT, ht, stateCode5, show (0 : Nat) ≠ 3 by decide, ↓reduceIte]
          exact mkFlip (by simp [stepFlip5, ht]) rfl rfl rfl rfl rfl rfl
        · simp only [show (1 : Nat) ≠ 2 by decide, ↓reduceIte]
          apply ifEq3_spec; rw [hST0]; simp only [gateWT, ht, stateCode5, show (1 : Nat) ≠ 3 by decide, ↓reduceIte]
          exact mkFlip (by simp [stepFlip5, ht]) rfl rfl rfl rfl rfl rfl
        · simp only [↓reduceIte]
          exact (mkSkip (by simp [stepFlip5, ht]) rfl rfl rfl rfl rfl rfl).mono (by omega)
        · simp only [show (3 : Nat) ≠ 2 by decide, ↓reduceIte]
          apply ifEq3_spec; rw [hST0]; simp only [gateWT, ht, stateCode5, ↓reduceIte]
          exact mkSkip (by simp [stepFlip5, ht]) rfl rfl rfl rfl rfl rfl
        · simp only [show (4 : Nat) ≠ 2 by decide, ↓reduceIte]
          apply ifEq3_spec; rw [hST0]; simp only [gateWT, ht, stateCode5, show (4 : Nat) ≠ 3 by decide, ↓reduceIte]
          exact mkFlip (by simp [stepFlip5, ht]) rfl rfl rfl rfl rfl rfl
      rcases rInner with ⟨c', hc', he'⟩
      exact ⟨c' + 2, by unfold cb; omega, .ifZT hKZ he'⟩
    | h t =>
      have hKNZ : ρ0 rCKnd ≠ 0 := by rw [hK0]; simp [gateKind]
      have hK3 : ρ0 rCKnd = 3 := by rw [hK0]; rfl
      have rH : Runs w (.inc rPHad) ρ0 p tgt p 1 [] := mkHad rfl rfl rfl rfl rfl rfl rfl
      have r2 : Runs w (ifEq2 rCKnd sTof (.inc rPHad)) ρ0 p tgt p (1 + 24) [] := by
        apply ifEq2_spec; rw [hK3]; simp only [show (3 : Nat) ≠ 2 by decide, ↓reduceIte]; exact rH
      have r1 : Runs w (ifEq1 rCKnd sCnot (ifEq2 rCKnd sTof (.inc rPHad))) ρ0 p tgt p (1 + 24 + 12) [] := by
        apply ifEq1_spec; rw [hK3]; simp only [show (3 : Nat) ≠ 1 by decide, ↓reduceIte]; exact r2
      rcases r1 with ⟨c', hc', he'⟩
      exact ⟨c' + 4, by unfold cb; omega, .ifZF hKNZ he'⟩
    | cnot c t h =>
      have hKNZ : ρ0 rCKnd ≠ 0 := by rw [hK0]; simp [gateKind]
      have hK1 : ρ0 rCKnd = 1 := by rw [hK0]; rfl
      have rCnot : Runs w sCnot ρ0 p tgt p (2 + 34 + 14 + 4 + 24) [] := by
        dsimp [sCnot]; apply ifEq2_spec
        rw [hST0]; cases ht : s t <;> simp only [gateWT, ht, stateCode5]
        · simp only [show (0 : Nat) ≠ 2 by decide, ↓reduceIte]
          cases hc' : s c
          · have hZ : ρ0 rPS1 = 0 := by rw [hS10]; simp [gateW1, hc', stateCode5]
            rcases mkSkip (by simp [stepFlip5, hc', ht]) rfl (by simp [stepDirty5, hc', ht])
              (by simp [stepD1_5, hc', ht]) rfl rfl rfl with ⟨c', hc'', he'⟩
            exact ⟨c' + 2, by omega, .ifZT hZ he'⟩
          · have hNZ : ρ0 rPS1 ≠ 0 := by rw [hS10]; simp [gateW1, hc', stateCode5]
            have hE1 : ρ0 rPS1 = 1 := by rw [hS10]; simp [gateW1, hc', stateCode5]
            have r1' : Runs w sCnot1 ρ0 p tgt p (2 + 34 + 14) [] := by
              dsimp [sCnot1]; apply ifEq1_spec; rw [hE1]; simp only [↓reduceIte]
              apply ifEq3_spec; rw [hST0]; simp only [gateWT, ht, stateCode5, show (0 : Nat) ≠ 3 by decide, ↓reduceIte]
              exact (mkFlip (by simp [stepFlip5, hc', ht]) rfl (by simp [stepDirty5, hc', ht])
                (by simp [stepD1_5, hc', ht]) rfl rfl rfl).mono (by omega)
            rcases r1' with ⟨c', hc'', he'⟩
            exact ⟨c' + 4, by omega, .ifZF hNZ he'⟩
          all_goals
            have hNZ : ρ0 rPS1 ≠ 0 := by rw [hS10]; simp [gateW1, hc', stateCode5]
            have hNE1 : ρ0 rPS1 ≠ 1 := by rw [hS10]; simp [gateW1, hc', stateCode5]
            have r1' : Runs w sCnot1 ρ0 p tgt p (2 + 34 + 14) [] := by
              dsimp [sCnot1]; apply ifEq1_spec; simp only [hNE1, ↓reduceIte]
              exact (mkDirty1 (by simp [stepFlip5, hc', ht]) rfl (by simp [stepDirty5, hc', ht])
                (by simp [stepD1_5, hc', ht]) rfl rfl rfl).mono (by omega)
            rcases r1' with ⟨c', hc'', he'⟩
            exact ⟨c' + 4, by omega, .ifZF hNZ he'⟩
        · simp only [show (1 : Nat) ≠ 2 by decide, ↓reduceIte]
          cases hc' : s c
          · have hZ : ρ0 rPS1 = 0 := by rw [hS10]; simp [gateW1, hc', stateCode5]
            rcases mkSkip (by simp [stepFlip5, hc', ht]) rfl (by simp [stepDirty5, hc', ht])
              (by simp [stepD1_5, hc', ht]) rfl rfl rfl with ⟨c', hc'', he'⟩
            exact ⟨c' + 2, by omega, .ifZT hZ he'⟩
          · have hNZ : ρ0 rPS1 ≠ 0 := by rw [hS10]; simp [gateW1, hc', stateCode5]
            have hE1 : ρ0 rPS1 = 1 := by rw [hS10]; simp [gateW1, hc', stateCode5]
            have r1' : Runs w sCnot1 ρ0 p tgt p (2 + 34 + 14) [] := by
              dsimp [sCnot1]; apply ifEq1_spec; rw [hE1]; simp only [↓reduceIte]
              apply ifEq3_spec; rw [hST0]; simp only [gateWT, ht, stateCode5, show (1 : Nat) ≠ 3 by decide, ↓reduceIte]
              exact (mkFlip (by simp [stepFlip5, hc', ht]) rfl (by simp [stepDirty5, hc', ht])
                (by simp [stepD1_5, hc', ht]) rfl rfl rfl).mono (by omega)
            rcases r1' with ⟨c', hc'', he'⟩
            exact ⟨c' + 4, by omega, .ifZF hNZ he'⟩
          all_goals
            have hNZ : ρ0 rPS1 ≠ 0 := by rw [hS10]; simp [gateW1, hc', stateCode5]
            have hNE1 : ρ0 rPS1 ≠ 1 := by rw [hS10]; simp [gateW1, hc', stateCode5]
            have r1' : Runs w sCnot1 ρ0 p tgt p (2 + 34 + 14) [] := by
              dsimp [sCnot1]; apply ifEq1_spec; simp only [hNE1, ↓reduceIte]
              exact (mkDirty1 (by simp [stepFlip5, hc', ht]) rfl (by simp [stepDirty5, hc', ht])
                (by simp [stepD1_5, hc', ht]) rfl rfl rfl).mono (by omega)
            rcases r1' with ⟨c', hc'', he'⟩
            exact ⟨c' + 4, by omega, .ifZF hNZ he'⟩
        · simp only [↓reduceIte]
          exact (mkSkip (by cases hc' : s c <;> simp [stepFlip5, hc', ht]) rfl
            (by cases hc' : s c <;> simp [stepDirty5, hc', ht])
            (by cases hc' : s c <;> simp [stepD1_5, hc', ht]) rfl rfl rfl).mono (by omega)
        · simp only [show (3 : Nat) ≠ 2 by decide, ↓reduceIte]
          cases hc' : s c
          · have hZ : ρ0 rPS1 = 0 := by rw [hS10]; simp [gateW1, hc', stateCode5]
            rcases mkSkip (by simp [stepFlip5, hc', ht]) rfl (by simp [stepDirty5, hc', ht])
              (by simp [stepD1_5, hc', ht]) rfl rfl rfl with ⟨c', hc'', he'⟩
            exact ⟨c' + 2, by omega, .ifZT hZ he'⟩
          · have hNZ : ρ0 rPS1 ≠ 0 := by rw [hS10]; simp [gateW1, hc', stateCode5]
            have hE1 : ρ0 rPS1 = 1 := by rw [hS10]; simp [gateW1, hc', stateCode5]
            have r1' : Runs w sCnot1 ρ0 p tgt p (2 + 34 + 14) [] := by
              dsimp [sCnot1]; apply ifEq1_spec; rw [hE1]; simp only [↓reduceIte]
              apply ifEq3_spec; rw [hST0]; simp only [gateWT, ht, stateCode5, ↓reduceIte]
              exact (mkSkip (by simp [stepFlip5, hc', ht]) rfl (by simp [stepDirty5, hc', ht])
                (by simp [stepD1_5, hc', ht]) rfl rfl rfl).mono (by omega)
            rcases r1' with ⟨c', hc'', he'⟩
            exact ⟨c' + 4, by omega, .ifZF hNZ he'⟩
          all_goals
            have hNZ : ρ0 rPS1 ≠ 0 := by rw [hS10]; simp [gateW1, hc', stateCode5]
            have hNE1 : ρ0 rPS1 ≠ 1 := by rw [hS10]; simp [gateW1, hc', stateCode5]
            have r1' : Runs w sCnot1 ρ0 p tgt p (2 + 34 + 14) [] := by
              dsimp [sCnot1]; apply ifEq1_spec; simp only [hNE1, ↓reduceIte]
              exact (mkDirty1 (by simp [stepFlip5, hc', ht]) rfl (by simp [stepDirty5, hc', ht])
                (by simp [stepD1_5, hc', ht]) rfl rfl rfl).mono (by omega)
            rcases r1' with ⟨c', hc'', he'⟩
            exact ⟨c' + 4, by omega, .ifZF hNZ he'⟩
        · simp only [show (4 : Nat) ≠ 2 by decide, ↓reduceIte]
          cases hc' : s c
          · have hZ : ρ0 rPS1 = 0 := by rw [hS10]; simp [gateW1, hc', stateCode5]
            rcases mkSkip (by simp [stepFlip5, hc', ht]) rfl (by simp [stepDirty5, hc', ht])
              (by simp [stepD1_5, hc', ht]) rfl rfl rfl with ⟨c', hc'', he'⟩
            exact ⟨c' + 2, by omega, .ifZT hZ he'⟩
          · have hNZ : ρ0 rPS1 ≠ 0 := by rw [hS10]; simp [gateW1, hc', stateCode5]
            have hE1 : ρ0 rPS1 = 1 := by rw [hS10]; simp [gateW1, hc', stateCode5]
            have r1' : Runs w sCnot1 ρ0 p tgt p (2 + 34 + 14) [] := by
              dsimp [sCnot1]; apply ifEq1_spec; rw [hE1]; simp only [↓reduceIte]
              apply ifEq3_spec; rw [hST0]; simp only [gateWT, ht, stateCode5, show (4 : Nat) ≠ 3 by decide, ↓reduceIte]
              exact (mkFlip (by simp [stepFlip5, hc', ht]) rfl (by simp [stepDirty5, hc', ht])
                (by simp [stepD1_5, hc', ht]) rfl rfl rfl).mono (by omega)
            rcases r1' with ⟨c', hc'', he'⟩
            exact ⟨c' + 4, by omega, .ifZF hNZ he'⟩
          all_goals
            have hNZ : ρ0 rPS1 ≠ 0 := by rw [hS10]; simp [gateW1, hc', stateCode5]
            have hNE1 : ρ0 rPS1 ≠ 1 := by rw [hS10]; simp [gateW1, hc', stateCode5]
            have r1' : Runs w sCnot1 ρ0 p tgt p (2 + 34 + 14) [] := by
              dsimp [sCnot1]; apply ifEq1_spec; simp only [hNE1, ↓reduceIte]
              exact (mkDirty1 (by simp [stepFlip5, hc', ht]) rfl (by simp [stepDirty5, hc', ht])
                (by simp [stepD1_5, hc', ht]) rfl rfl rfl).mono (by omega)
            rcases r1' with ⟨c', hc'', he'⟩
            exact ⟨c' + 4, by omega, .ifZF hNZ he'⟩
      have r1 : Runs w (ifEq1 rCKnd sCnot (ifEq2 rCKnd sTof (.inc rPHad))) ρ0 p tgt p (2 + 34 + 14 + 4 + 24 + 12) [] := by
        apply ifEq1_spec; rw [hK1]; simp only [↓reduceIte]; exact rCnot
      rcases r1 with ⟨c', hc', he'⟩
      exact ⟨c' + 4, by unfold cb; omega, .ifZF hKNZ he'⟩
    | toffoli a b t ha hb =>
      have hKNZ : ρ0 rCKnd ≠ 0 := by rw [hK0]; simp [gateKind]
      have hK2 : ρ0 rCKnd = 2 := by rw [hK0]; rfl
      have rTof : Runs w sTof ρ0 p tgt p (cb B 100 1 + 100) [] := by
        dsimp [sTof]; apply ifEq2_spec
        cases ht : s t
        · rw [hST0]; simp only [gateWT, ht, stateCode5, show (0 : Nat) ≠ 2 by decide, ↓reduceIte]
          cases ha' : s a
          · have hZ1 : ρ0 rPS1 = 0 := by rw [hS10]; simp [gateW1, ha', stateCode5]
            rcases mkSkip (by cases hb' : s b <;> simp [stepFlip5, ha', hb', ht]) rfl
              (by cases hb' : s b <;> simp [stepDirty5, ha', hb', ht])
              (by cases hb' : s b <;> simp [stepD1_5, ha', hb', ht])
              (by cases hb' : s b <;> simp [stepD2_5, ha', hb', ht])
              (by cases hb' : s b <;> simp [stepNewKnd5, ha', hb', ht, gateKind])
              (by cases hb' : s b <;> simp [stepNewW1_5, ha', hb', ht, gateW1]) with ⟨c', hc', he'⟩
            exact ⟨c' + 2, by omega, .ifZT hZ1 he'⟩
          all_goals
            have hNZ1 : ρ0 rPS1 ≠ 0 := by rw [hS10]; simp [gateW1, ha', stateCode5]
            cases hb' : s b
            · have hZ2 : ρ0 rPS2 = 0 := by rw [hS20]; simp [gateW2, hb', stateCode5]
              rcases mkSkip (by simp [stepFlip5, ha', hb', ht]) rfl
                (by simp [stepDirty5, ha', hb', ht]) (by simp [stepD1_5, ha', hb', ht])
                (by simp [stepD2_5, ha', hb', ht]) (by simp [stepNewKnd5, ha', hb', ht, gateKind])
                (by simp [stepNewW1_5, ha', hb', ht, gateW1]) with ⟨c', hc', he'⟩
              exact ⟨c' + 2 + 4, by omega, .ifZF hNZ1 (.ifZT hZ2 he')⟩
            all_goals
              have hNZ2 : ρ0 rPS2 ≠ 0 := by rw [hS20]; simp [gateW2, hb', stateCode5]
              have rInner : Runs w sTof1 ρ0 p tgt p (cb B 100 1 + 60) [] := by
                dsimp [sTof1]; apply ifEq1_spec; rw [hS10]; simp only [gateW1, ha', stateCode5]
                first
                  | (simp only [↓reduceIte]
                     apply ifEq1_spec; rw [hS20]; simp only [gateW2, hb', stateCode5]
                     first
                       | (simp only [↓reduceIte]
                          have r3 : Runs w (ifEq3 rPST .skip (.inc rPFlip)) ρ0 p tgt p (1 + 34) [] := by
                            apply ifEq3_spec; rw [hST0]; simp only [gateWT, ht, stateCode5, show (0 : Nat) ≠ 3 by decide, ↓reduceIte]
                            exact mkFlip (by simp [stepFlip5, ha', hb', ht]) rfl
                              (by simp [stepDirty5, ha', hb', ht]) (by simp [stepD1_5, ha', hb', ht])
                              (by simp [stepD2_5, ha', hb', ht]) (by simp [stepNewKnd5, ha', hb', ht, gateKind])
                              (by simp [stepNewW1_5, ha', hb', ht, gateW1])
                          exact r3.mono (by omega))
                       | (simp only [show (2 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 1 by decide, show (4 : Nat) ≠ 1 by decide, ↓reduceIte]
                          exact (mkDecSwapDirty1 rfl (by simp [stepFlip5, ha', hb', ht]) rfl
                            (by simp [stepDirty5, ha', hb', ht]) (by simp [stepD1_5, ha', hb', ht])
                            (by simp [stepD2_5, ha', hb', ht]) (by simp [stepNewKnd5, ha', hb', ht])
                            (by simp [stepNewW1_5, ha', hb', ht, gateW2])).mono (by omega)))
                  | (simp only [show (2 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 1 by decide, show (4 : Nat) ≠ 1 by decide, ↓reduceIte]
                     apply ifEq1_spec; rw [hS20]; simp only [gateW2, hb', stateCode5]
                     first
                       | (simp only [↓reduceIte]
                          exact (mkDecDirty1 rfl (by simp [stepFlip5, ha', hb', ht]) rfl
                            (by simp [stepDirty5, ha', hb', ht]) (by simp [stepD1_5, ha', hb', ht])
                            (by simp [stepD2_5, ha', hb', ht]) (by simp [stepNewKnd5, ha', hb', ht])
                            (by simp [stepNewW1_5, ha', hb', ht, gateW1])).mono (by omega))
                       | (simp only [show (2 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 1 by decide, show (4 : Nat) ≠ 1 by decide, ↓reduceIte]
                          exact (mkDirty12 (by simp [stepFlip5, ha', hb', ht]) rfl
                            (by simp [stepDirty5, ha', hb', ht]) (by simp [stepD1_5, ha', hb', ht])
                            (by simp [stepD2_5, ha', hb', ht]) (by simp [stepNewKnd5, ha', hb', ht, gateKind])
                            (by simp [stepNewW1_5, ha', hb', ht, gateW1])).mono (by omega)))
              rcases rInner with ⟨c', hc', he'⟩
              exact ⟨c' + 4 + 4, by omega, .ifZF hNZ1 (.ifZF hNZ2 he')⟩
        · rw [hST0]; simp only [gateWT, ht, stateCode5, show (1 : Nat) ≠ 2 by decide, ↓reduceIte]
          cases ha' : s a
          · have hZ1 : ρ0 rPS1 = 0 := by rw [hS10]; simp [gateW1, ha', stateCode5]
            rcases mkSkip (by cases hb' : s b <;> simp [stepFlip5, ha', hb', ht]) rfl
              (by cases hb' : s b <;> simp [stepDirty5, ha', hb', ht])
              (by cases hb' : s b <;> simp [stepD1_5, ha', hb', ht])
              (by cases hb' : s b <;> simp [stepD2_5, ha', hb', ht])
              (by cases hb' : s b <;> simp [stepNewKnd5, ha', hb', ht, gateKind])
              (by cases hb' : s b <;> simp [stepNewW1_5, ha', hb', ht, gateW1]) with ⟨c', hc', he'⟩
            exact ⟨c' + 2, by omega, .ifZT hZ1 he'⟩
          all_goals
            have hNZ1 : ρ0 rPS1 ≠ 0 := by rw [hS10]; simp [gateW1, ha', stateCode5]
            cases hb' : s b
            · have hZ2 : ρ0 rPS2 = 0 := by rw [hS20]; simp [gateW2, hb', stateCode5]
              rcases mkSkip (by simp [stepFlip5, ha', hb', ht]) rfl
                (by simp [stepDirty5, ha', hb', ht]) (by simp [stepD1_5, ha', hb', ht])
                (by simp [stepD2_5, ha', hb', ht]) (by simp [stepNewKnd5, ha', hb', ht, gateKind])
                (by simp [stepNewW1_5, ha', hb', ht, gateW1]) with ⟨c', hc', he'⟩
              exact ⟨c' + 2 + 4, by omega, .ifZF hNZ1 (.ifZT hZ2 he')⟩
            all_goals
              have hNZ2 : ρ0 rPS2 ≠ 0 := by rw [hS20]; simp [gateW2, hb', stateCode5]
              have rInner : Runs w sTof1 ρ0 p tgt p (cb B 100 1 + 60) [] := by
                dsimp [sTof1]; apply ifEq1_spec; rw [hS10]; simp only [gateW1, ha', stateCode5]
                first
                  | (simp only [↓reduceIte]
                     apply ifEq1_spec; rw [hS20]; simp only [gateW2, hb', stateCode5]
                     first
                       | (simp only [↓reduceIte]
                          have r3 : Runs w (ifEq3 rPST .skip (.inc rPFlip)) ρ0 p tgt p (1 + 34) [] := by
                            apply ifEq3_spec; rw [hST0]; simp only [gateWT, ht, stateCode5, show (1 : Nat) ≠ 3 by decide, ↓reduceIte]
                            exact mkFlip (by simp [stepFlip5, ha', hb', ht]) rfl
                              (by simp [stepDirty5, ha', hb', ht]) (by simp [stepD1_5, ha', hb', ht])
                              (by simp [stepD2_5, ha', hb', ht]) (by simp [stepNewKnd5, ha', hb', ht, gateKind])
                              (by simp [stepNewW1_5, ha', hb', ht, gateW1])
                          exact r3.mono (by omega))
                       | (simp only [show (2 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 1 by decide, show (4 : Nat) ≠ 1 by decide, ↓reduceIte]
                          exact (mkDecSwapDirty1 rfl (by simp [stepFlip5, ha', hb', ht]) rfl
                            (by simp [stepDirty5, ha', hb', ht]) (by simp [stepD1_5, ha', hb', ht])
                            (by simp [stepD2_5, ha', hb', ht]) (by simp [stepNewKnd5, ha', hb', ht])
                            (by simp [stepNewW1_5, ha', hb', ht, gateW2])).mono (by omega)))
                  | (simp only [show (2 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 1 by decide, show (4 : Nat) ≠ 1 by decide, ↓reduceIte]
                     apply ifEq1_spec; rw [hS20]; simp only [gateW2, hb', stateCode5]
                     first
                       | (simp only [↓reduceIte]
                          exact (mkDecDirty1 rfl (by simp [stepFlip5, ha', hb', ht]) rfl
                            (by simp [stepDirty5, ha', hb', ht]) (by simp [stepD1_5, ha', hb', ht])
                            (by simp [stepD2_5, ha', hb', ht]) (by simp [stepNewKnd5, ha', hb', ht])
                            (by simp [stepNewW1_5, ha', hb', ht, gateW1])).mono (by omega))
                       | (simp only [show (2 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 1 by decide, show (4 : Nat) ≠ 1 by decide, ↓reduceIte]
                          exact (mkDirty12 (by simp [stepFlip5, ha', hb', ht]) rfl
                            (by simp [stepDirty5, ha', hb', ht]) (by simp [stepD1_5, ha', hb', ht])
                            (by simp [stepD2_5, ha', hb', ht]) (by simp [stepNewKnd5, ha', hb', ht, gateKind])
                            (by simp [stepNewW1_5, ha', hb', ht, gateW1])).mono (by omega)))
              rcases rInner with ⟨c', hc', he'⟩
              exact ⟨c' + 4 + 4, by omega, .ifZF hNZ1 (.ifZF hNZ2 he')⟩
        · rw [hST0]; simp only [gateWT, ht, stateCode5, ↓reduceIte]
          exact (mkSkip (by cases ha' : s a <;> cases hb' : s b <;> simp [stepFlip5, ha', hb', ht]) rfl
            (by cases ha' : s a <;> cases hb' : s b <;> simp [stepDirty5, ha', hb', ht])
            (by cases ha' : s a <;> cases hb' : s b <;> simp [stepD1_5, ha', hb', ht])
            (by cases ha' : s a <;> cases hb' : s b <;> simp [stepD2_5, ha', hb', ht])
            (by cases ha' : s a <;> cases hb' : s b <;> simp [stepNewKnd5, ha', hb', ht, gateKind])
            (by cases ha' : s a <;> cases hb' : s b <;> simp [stepNewW1_5, ha', hb', ht, gateW1])).mono (by omega)
        · rw [hST0]; simp only [gateWT, ht, stateCode5, show (3 : Nat) ≠ 2 by decide, ↓reduceIte]
          cases ha' : s a
          · have hZ1 : ρ0 rPS1 = 0 := by rw [hS10]; simp [gateW1, ha', stateCode5]
            rcases mkSkip (by cases hb' : s b <;> simp [stepFlip5, ha', hb', ht]) rfl
              (by cases hb' : s b <;> simp [stepDirty5, ha', hb', ht])
              (by cases hb' : s b <;> simp [stepD1_5, ha', hb', ht])
              (by cases hb' : s b <;> simp [stepD2_5, ha', hb', ht])
              (by cases hb' : s b <;> simp [stepNewKnd5, ha', hb', ht, gateKind])
              (by cases hb' : s b <;> simp [stepNewW1_5, ha', hb', ht, gateW1]) with ⟨c', hc', he'⟩
            exact ⟨c' + 2, by omega, .ifZT hZ1 he'⟩
          all_goals
            have hNZ1 : ρ0 rPS1 ≠ 0 := by rw [hS10]; simp [gateW1, ha', stateCode5]
            cases hb' : s b
            · have hZ2 : ρ0 rPS2 = 0 := by rw [hS20]; simp [gateW2, hb', stateCode5]
              rcases mkSkip (by simp [stepFlip5, ha', hb', ht]) rfl
                (by simp [stepDirty5, ha', hb', ht]) (by simp [stepD1_5, ha', hb', ht])
                (by simp [stepD2_5, ha', hb', ht]) (by simp [stepNewKnd5, ha', hb', ht, gateKind])
                (by simp [stepNewW1_5, ha', hb', ht, gateW1]) with ⟨c', hc', he'⟩
              exact ⟨c' + 2 + 4, by omega, .ifZF hNZ1 (.ifZT hZ2 he')⟩
            all_goals
              have hNZ2 : ρ0 rPS2 ≠ 0 := by rw [hS20]; simp [gateW2, hb', stateCode5]
              have rInner : Runs w sTof1 ρ0 p tgt p (cb B 100 1 + 60) [] := by
                dsimp [sTof1]; apply ifEq1_spec; rw [hS10]; simp only [gateW1, ha', stateCode5]
                first
                  | (simp only [↓reduceIte]
                     apply ifEq1_spec; rw [hS20]; simp only [gateW2, hb', stateCode5]
                     first
                       | (simp only [↓reduceIte]
                          have r3 : Runs w (ifEq3 rPST .skip (.inc rPFlip)) ρ0 p tgt p (1 + 34) [] := by
                            apply ifEq3_spec; rw [hST0]; simp only [gateWT, ht, stateCode5, ↓reduceIte]
                            exact mkSkip (by simp [stepFlip5, ha', hb', ht]) rfl
                              (by simp [stepDirty5, ha', hb', ht]) (by simp [stepD1_5, ha', hb', ht])
                              (by simp [stepD2_5, ha', hb', ht]) (by simp [stepNewKnd5, ha', hb', ht, gateKind])
                              (by simp [stepNewW1_5, ha', hb', ht, gateW1])
                          exact r3.mono (by omega))
                       | (simp only [show (2 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 1 by decide, show (4 : Nat) ≠ 1 by decide, ↓reduceIte]
                          exact (mkDecSwapDirty1 rfl (by simp [stepFlip5, ha', hb', ht]) rfl
                            (by simp [stepDirty5, ha', hb', ht]) (by simp [stepD1_5, ha', hb', ht])
                            (by simp [stepD2_5, ha', hb', ht]) (by simp [stepNewKnd5, ha', hb', ht])
                            (by simp [stepNewW1_5, ha', hb', ht, gateW2])).mono (by omega)))
                  | (simp only [show (2 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 1 by decide, show (4 : Nat) ≠ 1 by decide, ↓reduceIte]
                     apply ifEq1_spec; rw [hS20]; simp only [gateW2, hb', stateCode5]
                     first
                       | (simp only [↓reduceIte]
                          exact (mkDecDirty1 rfl (by simp [stepFlip5, ha', hb', ht]) rfl
                            (by simp [stepDirty5, ha', hb', ht]) (by simp [stepD1_5, ha', hb', ht])
                            (by simp [stepD2_5, ha', hb', ht]) (by simp [stepNewKnd5, ha', hb', ht])
                            (by simp [stepNewW1_5, ha', hb', ht, gateW1])).mono (by omega))
                       | (simp only [show (2 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 1 by decide, show (4 : Nat) ≠ 1 by decide, ↓reduceIte]
                          exact (mkDirty12 (by simp [stepFlip5, ha', hb', ht]) rfl
                            (by simp [stepDirty5, ha', hb', ht]) (by simp [stepD1_5, ha', hb', ht])
                            (by simp [stepD2_5, ha', hb', ht]) (by simp [stepNewKnd5, ha', hb', ht, gateKind])
                            (by simp [stepNewW1_5, ha', hb', ht, gateW1])).mono (by omega)))
              rcases rInner with ⟨c', hc', he'⟩
              exact ⟨c' + 4 + 4, by omega, .ifZF hNZ1 (.ifZF hNZ2 he')⟩
        · rw [hST0]; simp only [gateWT, ht, stateCode5, show (4 : Nat) ≠ 2 by decide, ↓reduceIte]
          cases ha' : s a
          · have hZ1 : ρ0 rPS1 = 0 := by rw [hS10]; simp [gateW1, ha', stateCode5]
            rcases mkSkip (by cases hb' : s b <;> simp [stepFlip5, ha', hb', ht]) rfl
              (by cases hb' : s b <;> simp [stepDirty5, ha', hb', ht])
              (by cases hb' : s b <;> simp [stepD1_5, ha', hb', ht])
              (by cases hb' : s b <;> simp [stepD2_5, ha', hb', ht])
              (by cases hb' : s b <;> simp [stepNewKnd5, ha', hb', ht, gateKind])
              (by cases hb' : s b <;> simp [stepNewW1_5, ha', hb', ht, gateW1]) with ⟨c', hc', he'⟩
            exact ⟨c' + 2, by omega, .ifZT hZ1 he'⟩
          all_goals
            have hNZ1 : ρ0 rPS1 ≠ 0 := by rw [hS10]; simp [gateW1, ha', stateCode5]
            cases hb' : s b
            · have hZ2 : ρ0 rPS2 = 0 := by rw [hS20]; simp [gateW2, hb', stateCode5]
              rcases mkSkip (by simp [stepFlip5, ha', hb', ht]) rfl
                (by simp [stepDirty5, ha', hb', ht]) (by simp [stepD1_5, ha', hb', ht])
                (by simp [stepD2_5, ha', hb', ht]) (by simp [stepNewKnd5, ha', hb', ht, gateKind])
                (by simp [stepNewW1_5, ha', hb', ht, gateW1]) with ⟨c', hc', he'⟩
              exact ⟨c' + 2 + 4, by omega, .ifZF hNZ1 (.ifZT hZ2 he')⟩
            all_goals
              have hNZ2 : ρ0 rPS2 ≠ 0 := by rw [hS20]; simp [gateW2, hb', stateCode5]
              have rInner : Runs w sTof1 ρ0 p tgt p (cb B 100 1 + 60) [] := by
                dsimp [sTof1]; apply ifEq1_spec; rw [hS10]; simp only [gateW1, ha', stateCode5]
                first
                  | (simp only [↓reduceIte]
                     apply ifEq1_spec; rw [hS20]; simp only [gateW2, hb', stateCode5]
                     first
                       | (simp only [↓reduceIte]
                          have r3 : Runs w (ifEq3 rPST .skip (.inc rPFlip)) ρ0 p tgt p (1 + 34) [] := by
                            apply ifEq3_spec; rw [hST0]; simp only [gateWT, ht, stateCode5, show (4 : Nat) ≠ 3 by decide, ↓reduceIte]
                            exact mkFlip (by simp [stepFlip5, ha', hb', ht]) rfl
                              (by simp [stepDirty5, ha', hb', ht]) (by simp [stepD1_5, ha', hb', ht])
                              (by simp [stepD2_5, ha', hb', ht]) (by simp [stepNewKnd5, ha', hb', ht, gateKind])
                              (by simp [stepNewW1_5, ha', hb', ht, gateW1])
                          exact r3.mono (by omega))
                       | (simp only [show (2 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 1 by decide, show (4 : Nat) ≠ 1 by decide, ↓reduceIte]
                          exact (mkDecSwapDirty1 rfl (by simp [stepFlip5, ha', hb', ht]) rfl
                            (by simp [stepDirty5, ha', hb', ht]) (by simp [stepD1_5, ha', hb', ht])
                            (by simp [stepD2_5, ha', hb', ht]) (by simp [stepNewKnd5, ha', hb', ht])
                            (by simp [stepNewW1_5, ha', hb', ht, gateW2])).mono (by omega)))
                  | (simp only [show (2 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 1 by decide, show (4 : Nat) ≠ 1 by decide, ↓reduceIte]
                     apply ifEq1_spec; rw [hS20]; simp only [gateW2, hb', stateCode5]
                     first
                       | (simp only [↓reduceIte]
                          exact (mkDecDirty1 rfl (by simp [stepFlip5, ha', hb', ht]) rfl
                            (by simp [stepDirty5, ha', hb', ht]) (by simp [stepD1_5, ha', hb', ht])
                            (by simp [stepD2_5, ha', hb', ht]) (by simp [stepNewKnd5, ha', hb', ht])
                            (by simp [stepNewW1_5, ha', hb', ht, gateW1])).mono (by omega))
                       | (simp only [show (2 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 1 by decide, show (4 : Nat) ≠ 1 by decide, ↓reduceIte]
                          exact (mkDirty12 (by simp [stepFlip5, ha', hb', ht]) rfl
                            (by simp [stepDirty5, ha', hb', ht]) (by simp [stepD1_5, ha', hb', ht])
                            (by simp [stepD2_5, ha', hb', ht]) (by simp [stepNewKnd5, ha', hb', ht, gateKind])
                            (by simp [stepNewW1_5, ha', hb', ht, gateW1])).mono (by omega)))
              rcases rInner with ⟨c', hc', he'⟩
              exact ⟨c' + 4 + 4, by omega, .ifZF hNZ1 (.ifZF hNZ2 he')⟩
      have r2 : Runs w (ifEq2 rCKnd sTof (.inc rPHad)) ρ0 p tgt p (cb B 100 1 + 100 + 24) [] := by
        apply ifEq2_spec; rw [hK2]; simp only [↓reduceIte]; exact rTof
      have r1 : Runs w (ifEq1 rCKnd sCnot (ifEq2 rCKnd sTof (.inc rPHad))) ρ0 p tgt p (cb B 100 1 + 100 + 24 + 12) [] := by
        apply ifEq1_spec; rw [hK2]; simp only [show (2 : Nat) ≠ 1 by decide, ↓reduceIte]; exact r2
      rcases r1 with ⟨c', hc', he'⟩
      exact ⟨c' + 4, by unfold cb at hc' ⊢; have := one_le_pw' B 1; omega, .ifZF hKNZ he'⟩
  have h1B : ρ1 rPHad ≤ B := by dsimp [ρ1]; rw [setR_other' _ _ (by decide)]; exact hHdB
  have h2B : ρ2 rPDirty ≤ B := by dsimp [ρ2, ρ1]; rw [setR_other' _ _ (by decide), setR_other' _ _ (by decide)]; exact hDrB
  have h3B : ρ3 rPD1 ≤ B := by dsimp [ρ3, ρ2, ρ1]; rw [setR_other' _ _ (by decide), setR_other' _ _ (by decide), setR_other' _ _ (by decide)]; exact hD1B
  have h4B : ρ4 rPD2 ≤ B := by dsimp [ρ4, ρ3, ρ2, ρ1]; rw [setR_other' _ _ (by decide), setR_other' _ _ (by decide), setR_other' _ _ (by decide), setR_other' _ _ (by decide)]; exact hD2B
  have rAll := rClr1.seq (rClr2.seq (rClr3.seq (rClr4.seq (rClr5.seq rBody))))
  exact (rAll.mono (by
    unfold cb
    have h1 : B ≤ (B + 1) ^ 2 := Nat.le_trans (Nat.le_succ B) (Nat.le_self_pow (by decide : 2 ≠ 0) (B + 1))
    have h2 : (B + 1) ^ 1 ≤ (B + 1) ^ 2 := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 := one_le_pw' B 2
    omega)).out (by simp)

/-! ## 3. Single-Pass `BitArrayRM` Emitter (`propZXEmitter`) & `propZX_pUniform` -/

/-- Action phase of one `propZX` step: emits the rewritten gate and updates bit-arrays 0 and 1. -/
def propZXActionStmt : ArrStmt NR :=
  .seq (.whileDec rPFlip (.seq (.base (emitQX rCWT)) flipTargetStmt4))
    (.seq (.whileDec rPHad (.seq (.base (emitQH rCWT)) hadTargetStmt4))
      (.whileDec rPDirty
        (.seq (.base emitFetchedGateClean)
          (.seq (.seq (.base (ifEq3 rPST (clear rPPar) (.seq (clear rPPar) (.inc rPPar))))
                      (.whileDec rPPar (.setBit 0 rCWT)))
            (.seq (.whileDec rPD1 (.setBit 0 rCW1))
                  (.whileDec rPD2 (.setBit 0 rCW2)))))))

def propZXEmitter : ArrStmt NR :=
  let stepBody : ArrStmt NR :=
    .seq (.base fetchGateStmt)
      (.seq (readWireState5 rCW1 rPS1)
        (.seq (readWireState5 rCW2 rPS2)
          (.seq (readWireState5 rCWT rPST)
            (.seq (.base computeRewrite5Stmt)
              (.seq propZXActionStmt (.base (.inc rCIdx)))))))
  .seq (.base (readHdr rCAnc rCOut))
    (.seq (.base (emitQHeader rCAnc rCOut))
      (.seq (.base countGatesStmt)
        (.seq (.base (setE rPMax (.reg rCL)))
          (.seq (.base (setE rPStride (.add (.reg rCL) (.const 1))))
            (.seq (.base (clear rCIdx))
              (.whileDec rCL stepBody))))))

private theorem stepOut5_of_flip {m : Nat} (s : Fin m → WireState5) (g : QGate m)
    (h : stepFlip5 s g = true) :
    stepOut5 s g = [.x ⟨gateWT g, gateWT_lt g⟩] ∧
    stepNextState5 s g = flipState5 s ⟨gateWT g, gateWT_lt g⟩ ∧
    s ⟨gateWT g, gateWT_lt g⟩ ≠ .plus ∧ s ⟨gateWT g, gateWT_lt g⟩ ≠ .minus := by
  cases g with
  | x t => cases ht : s t <;> simp [stepFlip5, stepOut5, stepNextState5, gateWT, ht] at h ⊢
  | h t => simp [stepFlip5] at h
  | cnot c t _ =>
    cases hc : s c <;> cases ht : s t <;> simp [stepFlip5, stepOut5, stepNextState5, gateWT, hc, ht] at h ⊢
  | toffoli a b t _ _ =>
    cases ha : s a <;> cases hb : s b <;> cases ht : s t <;>
      simp [stepFlip5, stepOut5, stepNextState5, gateWT, ha, hb, ht] at h ⊢

private theorem stepOut5_of_had {m : Nat} (s : Fin m → WireState5) (g : QGate m)
    (h : stepHad5 s g = true) :
    stepOut5 s g = [.h ⟨gateWT g, gateWT_lt g⟩] ∧
    stepNextState5 s g = hadState5 s ⟨gateWT g, gateWT_lt g⟩ := by
  cases g with
  | x _ => simp [stepHad5] at h
  | h t => simp [stepOut5, stepNextState5, gateWT]
  | cnot _ _ _ => simp [stepHad5] at h
  | toffoli _ _ _ _ _ => simp [stepHad5] at h

private theorem stepOut5_of_drop {m : Nat} (s : Fin m → WireState5) (g : QGate m)
    (hF : stepFlip5 s g = false) (hH : stepHad5 s g = false) (hD : stepDirty5 s g = false) :
    stepOut5 s g = [] ∧ stepNextState5 s g = s := by
  cases g with
  | x t => cases ht : s t <;> simp [stepFlip5, stepHad5, stepDirty5, stepOut5, stepNextState5, ht] at hF hH hD ⊢
  | h t => simp [stepHad5] at hH
  | cnot c t _ =>
    cases hc : s c <;> cases ht : s t <;>
      simp [stepFlip5, stepHad5, stepDirty5, stepOut5, stepNextState5, hc, ht] at hF hH hD ⊢
  | toffoli a b t _ _ =>
    cases ha : s a <;> cases hb : s b <;> cases ht : s t <;>
      simp [stepFlip5, stepHad5, stepDirty5, stepOut5, stepNextState5, ha, hb, ht] at hF hH hD ⊢

private theorem step5_disj {m : Nat} (s : Fin m → WireState5) (g : QGate m) :
    ¬ (stepFlip5 s g = true ∧ stepHad5 s g = true) ∧
    ¬ (stepFlip5 s g = true ∧ stepDirty5 s g = true) ∧
    ¬ (stepHad5 s g = true ∧ stepDirty5 s g = true) := by
  cases g with
  | x t => cases ht : s t <;> simp [stepFlip5, stepHad5, stepDirty5, ht]
  | h t => simp [stepFlip5, stepHad5, stepDirty5]
  | cnot c t _ => cases hc : s c <;> cases ht : s t <;> simp [stepFlip5, stepHad5, stepDirty5, hc, ht]
  | toffoli a b t _ _ =>
    cases ha : s a <;> cases hb : s b <;> cases ht : s t <;>
      simp [stepFlip5, stepHad5, stepDirty5, ha, hb, ht]

private theorem dirtyState5_comm {m : Nat} (s : Fin m → WireState5) (u v : Fin m) :
    dirtyState5 (dirtyState5 s u) v = dirtyState5 (dirtyState5 s v) u := by
  funext x; unfold dirtyState5 updState5
  by_cases h1 : x = v <;> by_cases h2 : x = u <;> simp [h1, h2]

private theorem keepMinusState5_dirty_comm {m : Nat} (s : Fin m → WireState5) (u t : Fin m) (hut : u ≠ t) :
    dirtyState5 (keepMinusState5 s t) u = keepMinusState5 (dirtyState5 s u) t := by
  funext x; unfold dirtyState5 keepMinusState5 updState5
  by_cases hxu : x = u
  · subst hxu; simp [hut]
  · by_cases hxt : x = t
    · subst hxt; simp [Ne.symm hut]
    · simp [hxu, hxt]

private theorem keepMinusState5_of_eq_minus {m : Nat} (s : Fin m → WireState5) (t : Fin m)
    (hm : s t = .minus) : keepMinusState5 s t = s := by
  funext x; unfold keepMinusState5 updState5
  by_cases h : x = t
  · subst h; simp [hm, WireState5.keepMinus]
  · simp [h]

private theorem keepMinusState5_of_ne_minus {m : Nat} (s : Fin m → WireState5) (t : Fin m)
    (hm : s t ≠ .minus) : keepMinusState5 s t = dirtyState5 s t := by
  funext x; unfold keepMinusState5 dirtyState5 updState5
  by_cases h : x = t
  · subst h; cases hst : s x <;> simp [hst, WireState5.keepMinus] at hm ⊢
  · simp [h]

private theorem dirtyState5_of_dirty {m : Nat} (anc : Nat) (flips hads : Fin m → Nat) (A : Arrs)
    (g : QGate m) (hD : stepDirty5 (stateOfArr5 anc flips hads A) g = true) :
    let s := stateOfArr5 anc flips hads A
    let wt : Fin m := ⟨gateWT g, gateWT_lt g⟩
    let w1 : Fin m := ⟨stepNewW1_5 s g, stepNewW1_5_lt s g⟩
    let w2 : Fin m := ⟨gateW2 g, gateW2_lt g⟩
    let A1 := if s wt = .minus then A else setArr A 0 wt.val
    let A2 := if stepD1_5 s g then setArr A1 0 w1.val else A1
    let A3 := if stepD2_5 s g then setArr A2 0 w2.val else A2
    stateOfArr5 anc flips hads A3 = stepNextState5 s g := by
  intro s wt w1 w2 A1 A2 A3
  change stepDirty5 s g = true at hD
  have hS1 : stateOfArr5 anc flips hads A1 = keepMinusState5 s wt := by
    dsimp [A1]; split
    · rename_i hm; exact (keepMinusState5_of_eq_minus s wt hm).symm
    · rename_i hm; rw [stateOfArr5_dirty, keepMinusState5_of_ne_minus s wt hm]
  have hS2 : stateOfArr5 anc flips hads A2 =
      if stepD1_5 s g then dirtyState5 (keepMinusState5 s wt) w1 else keepMinusState5 s wt := by
    dsimp [A2]; split
    · rw [stateOfArr5_dirty, hS1]
    · exact hS1
  have hS3 : stateOfArr5 anc flips hads A3 =
      if stepD2_5 s g then
        dirtyState5 (if stepD1_5 s g then dirtyState5 (keepMinusState5 s wt) w1 else keepMinusState5 s wt) w2
      else (if stepD1_5 s g then dirtyState5 (keepMinusState5 s wt) w1 else keepMinusState5 s wt) := by
    dsimp [A3]; split
    · rw [stateOfArr5_dirty, hS2]
    · exact hS2
  rw [hS3]
  cases g with
  | x _ => simp [stepDirty5] at hD
  | h _ => simp [stepDirty5] at hD
  | cnot c t h =>
    cases hc : s c <;> cases ht : s t <;> simp [stepDirty5, hc, ht] at hD
    all_goals
      simp only [stepD1_5, stepD2_5, stepNextState5, hc, ht, ↓reduceIte, Bool.false_eq_true]
      have hwt : wt = t := rfl
      have hw1 : w1 = c := Fin.ext (by simp [w1, stepNewW1_5, gateW1])
      rw [hwt, hw1, keepMinusState5_dirty_comm s c t h]
  | toffoli a b t ha hb =>
    cases ha' : s a <;> cases hb' : s b <;> cases ht : s t <;> simp [stepDirty5, ha', hb', ht] at hD
    all_goals
      simp only [stepD1_5, stepD2_5, stepNextState5, ha', hb', ht, ↓reduceIte, Bool.false_eq_true]
      have hwt : wt = t := rfl
      have hw2 : w2 = b := rfl
      first
        | (have hw1 : w1 = b := Fin.ext (by simp [w1, stepNewW1_5, ha', hb', ht]);
           rw [hwt, hw1, keepMinusState5_dirty_comm s b t hb]; done)
        | (have hw1 : w1 = a := Fin.ext (by simp [w1, stepNewW1_5, ha', hb', ht]);
           rw [hwt, hw1, hw2, keepMinusState5_dirty_comm s a t ha,
               keepMinusState5_dirty_comm (dirtyState5 s a) b t hb]; done)
        | (have hw1 : w1 = a := Fin.ext (by simp [w1, stepNewW1_5, ha', hb', ht]);
           rw [hwt, hw1, keepMinusState5_dirty_comm s a t ha]; done)

private theorem pposBound_le_2pow4' (B : Nat) : pposBound B ≤ 2 * (B + 1) ^ 4 := by
  dsimp [pposBound]
  have h1 : (2 * B + 2) * (B + 1) = 2 * (B + 1) ^ 2 := by
    have : 2 * B + 2 = 2 * (B + 1) := by omega
    rw [this, Nat.mul_assoc, Nat.pow_two]
  have h2 : (B + 1) ^ 2 ≤ (B + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  omega

private theorem propZXActionStmt_spec {w : List OutSym} {m : Nat} (B anc G rem : Nat)
    (flips hads : Fin m → Nat) (A : Arrs) (g : QGate m)
    (hFlipsLe : ∀ u : Fin m, flips u + (rem + 1) ≤ G)
    (hHadsLe : ∀ u : Fin m, hads u + (rem + 1) ≤ G)
    (hInv : ArrInv5 (G + 1) flips hads A)
    (ρe : Regs NR) (p : Nat) (hce : Clean ρe)
    (hMax : ρe rPMax = G) (hStr : ρe rPStride = G + 1)
    (hK : ρe rCKnd = stepNewKnd5 (stateOfArr5 anc flips hads A) g)
    (hW1 : ρe rCW1 = stepNewW1_5 (stateOfArr5 anc flips hads A) g)
    (hW2 : ρe rCW2 = gateW2 g) (hWT : ρe rCWT = gateWT g)
    (hST : ρe rPST = stateCode5 (stateOfArr5 anc flips hads A ⟨gateWT g, gateWT_lt g⟩))
    (hFl : ρe rPFlip = if stepFlip5 (stateOfArr5 anc flips hads A) g then 1 else 0)
    (hHd : ρe rPHad = if stepHad5 (stateOfArr5 anc flips hads A) g then 1 else 0)
    (hDr : ρe rPDirty = if stepDirty5 (stateOfArr5 anc flips hads A) g then 1 else 0)
    (hD1 : ρe rPD1 = if stepD1_5 (stateOfArr5 anc flips hads A) g then 1 else 0)
    (hD2 : ρe rPD2 = if stepD2_5 (stateOfArr5 anc flips hads A) g then 1 else 0)
    (hPPosB : ρe rPPos ≤ pposBound B) (hPRemB : ρe rPRem ≤ B) (hPParB : ρe rPPar ≤ B)
    (hmB : m ≤ B) (hGB : G + 1 ≤ B) :
    let s := stateOfArr5 anc flips hads A
    ∃ ρf Af flips' hads',
      (∀ u : Fin m, flips' u + rem ≤ G) ∧
      (∀ u : Fin m, hads' u + rem ≤ G) ∧
      ArrInv5 (G + 1) flips' hads' Af ∧
      stateOfArr5 anc flips' hads' Af = stepNextState5 s g ∧
      Clean ρf ∧
      (∀ r : Rg, r ≠ rPFlip → r ≠ rPHad → r ≠ rPDirty → r ≠ rPD1 → r ≠ rPD2 →
        r ≠ rPPos → r ≠ rPRem → r ≠ rPPar → ρf r = ρe r) ∧
      ρf rPFlip ≤ B ∧ ρf rPHad ≤ B ∧ ρf rPDirty ≤ B ∧ ρf rPD1 ≤ B ∧ ρf rPD2 ≤ B ∧
      ρf rPPos ≤ pposBound B ∧ ρf rPRem ≤ B ∧ ρf rPPar ≤ B ∧
      ArrRuns w propZXActionStmt ρe p A ρf p Af (cb B 4000 4) (encodeQuantumGates (stepOut5 s g)) := by
  intro s
  let wt : Fin m := ⟨gateWT g, gateWT_lt g⟩
  let w1' : Fin m := ⟨stepNewW1_5 s g, stepNewW1_5_lt s g⟩
  let w2 : Fin m := ⟨gateW2 g, gateW2_lt g⟩
  let dirtyBody : ArrStmt NR :=
    .seq (.base emitFetchedGateClean)
      (.seq (.seq (.base (ifEq3 rPST (clear rPPar) (.seq (clear rPPar) (.inc rPPar))))
                  (.whileDec rPPar (.setBit 0 rCWT)))
        (.seq (.whileDec rPD1 (.setBit 0 rCW1))
              (.whileDec rPD2 (.setBit 0 rCW2))))
  have hDisj := step5_disj s g
  have hInv4 : ArrInv4 (m := m) 0 (G + 1) flips hads A := arrInv5_to_arrInv4_zero hInv
  by_cases hFlT : stepFlip5 s g = true
  · have hHdF : stepHad5 s g = false := by
      cases h' : stepHad5 s g
      · rfl
      · exact False.elim (hDisj.1 ⟨hFlT, h'⟩)
    have hDrF : stepDirty5 s g = false := by
      cases h' : stepDirty5 s g
      · rfl
      · exact False.elim (hDisj.2.1 ⟨hFlT, h'⟩)
    obtain ⟨hOutX, hNextX, hNotPlus, hNotMinus⟩ := stepOut5_of_flip s g hFlT
    have hFlE : ρe rPFlip = 1 := by simp [hFl, s, hFlT]
    let ρe1 := setR ρe rPFlip 0
    have hce1 : Clean ρe1 := hce.setR rPFlip (by decide) 0
    have hWT1 : ρe1 rCWT = wt.val := by dsimp [ρe1, wt]; rw [setR_other' _ _ (by decide)]; exact hWT
    have rEmitX := ofRuns' (A := A) (emitQX_spec (w := w) B rCWT (by decide) ρe1 p hce1
      (by rw [hWT1]; have := wt.isLt; omega))
    rw [hWT1] at rEmitX
    have rScan := scanSlotStmt_spec (w := w) B 0 G false flips hads A
      rCWT rPPar wt hInv4 (by decide) (by decide) (by decide) (by decide) (by decide)
      ρe1 p hce1 hWT1
      (by dsimp [ρe1]; rw [setR_other' _ _ (by decide)]; exact hMax)
      (by dsimp [ρe1]; rw [setR_other' _ _ (by decide)]; exact hStr)
      (by dsimp [ρe1]; rw [setR_other' _ _ (by decide)]; exact hPPosB)
      (by dsimp [ρe1]; rw [setR_other' _ _ (by decide)]; exact hPParB)
      (by dsimp [ρe1]; rw [setR_other' _ _ (by decide)]; exact hPRemB)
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
    have hPosF : ρf rPPos = pos' := by dsimp [ρf]; simp [setR_eq_ite']
    have rSetBit : ArrRuns w (.setBit 1 rPPos) ρf p A ρf p Af (2 * pposBound B + 3) [] :=
      ⟨2 * ρf rPPos + 3, by rw [hPosF]; omega, by dsimp [Af]; rw [← hPosF]; exact .setBit⟩
    have rBody := rEmitX.seq (rScan.seq rSetBit)
    have hFlF : ρf rPFlip = 0 := by dsimp [ρf, ρe1]; simp [setR_eq_ite']
    have hHd0 : ρf rPHad = 0 := by dsimp [ρf, ρe1]; simp [setR_eq_ite', hHd, s, hHdF]
    have hDr0 : ρf rPDirty = 0 := by dsimp [ρf, ρe1]; simp [setR_eq_ite', hDr, s, hDrF]
    obtain ⟨cx, hcx, hex⟩ := rBody
    have hOutEq : (([.gX] ++ encodeNat wt.val ++ [.sep]) ++ ([] ++ [])) ++ [] = encodeQuantumGates (stepOut5 s g) := by
      rw [hOutX]; simp [encodeQuantumGates, encodeQuantumGate, wt]
    have rW1 : ArrRuns w (.whileDec rPFlip (.seq (.base (emitQX rCWT)) flipTargetStmt4))
        ρe p A ρf p Af (cb B 3500 4) (encodeQuantumGates (stepOut5 s g)) := by
      refine ArrRuns.out' (⟨2 + cx + 1 + 2, ?_, .whileDecS hFlE hex (.whileDecZ hFlF)⟩ :
        ArrRuns _ _ _ _ _ _ _ _ (cb B 3500 4) _) hOutEq
      have h14 : (B + 1) ^ 1 ≤ (B + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
      have h24 := pposBound_le_2pow4' B
      unfold cb at hcx ⊢; have := one_le_pw' B 4; omega
    have rW2 : ArrRuns w (.whileDec rPHad (.seq (.base (emitQH rCWT)) hadTargetStmt4)) ρf p Af ρf p Af 2 [] :=
      ⟨2, Nat.le_refl _, .whileDecZ hHd0⟩
    have rW3 : ArrRuns w (.whileDec rPDirty dirtyBody) ρf p Af ρf p Af 2 [] :=
      ⟨2, Nat.le_refl _, .whileDecZ hDr0⟩
    refine ⟨ρf, Af, incCnt flips wt, hads, ?_, ?_, ?_, ?_, hcf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u; unfold incCnt; by_cases h : u = wt
      · subst h; simp; have := hFlipsLe wt; omega
      · simp [h]; have := hFlipsLe u; omega
    · intro u; have := hHadsLe u; omega
    · exact arrInv5_flip hInv wt (by have := hFlipsLe wt; omega)
    · rw [stateOfArr5_flip anc (G + 1) flips hads A wt ⟨hNotPlus, hNotMinus⟩, hNextX]
    · intro r hr1 _ _ _ _ hr6 hr7 hr8; dsimp [ρf, ρe1]; simp [setR, hr1, hr6, hr7, hr8]
    · rw [hFlF]; omega
    · rw [hHd0]; omega
    · rw [hDr0]; omega
    · dsimp [ρf, ρe1]; simp [setR_eq_ite', hD1]; split <;> omega
    · dsimp [ρf, ρe1]; simp [setR_eq_ite', hD2]; split <;> omega
    · rw [hPosF]; exact hPos'Le
    · dsimp [ρf]; simp
    · dsimp [ρf]; simp [setR_eq_ite']; omega
    · exact ArrRuns.out' ((rW1.seq (rW2.seq rW3)).mono (by unfold cb; have := one_le_pw' B 4; omega)) (by simp)
  · have hFlF : stepFlip5 s g = false := by cases h' : stepFlip5 s g <;> simp_all
    have hFlE : ρe rPFlip = 0 := by simp [hFl, s, hFlF]
    have rW1 : ArrRuns w (.whileDec rPFlip (.seq (.base (emitQX rCWT)) flipTargetStmt4)) ρe p A ρe p A 2 [] :=
      ⟨2, Nat.le_refl _, .whileDecZ hFlE⟩
    by_cases hHdT : stepHad5 s g = true
    · have hDrF : stepDirty5 s g = false := by
        cases h' : stepDirty5 s g
        · rfl
        · exact False.elim (hDisj.2.2 ⟨hHdT, h'⟩)
      obtain ⟨hOutH, hNextH⟩ := stepOut5_of_had s g hHdT
      have hHdE : ρe rPHad = 1 := by simp [hHd, s, hHdT]
      let ρe1 := setR ρe rPHad 0
      have hce1 : Clean ρe1 := hce.setR rPHad (by decide) 0
      have hWT1 : ρe1 rCWT = wt.val := by dsimp [ρe1, wt]; rw [setR_other' _ _ (by decide)]; exact hWT
      have rEmitH := ofRuns' (A := A) (emitQH_spec (w := w) B rCWT (by decide) ρe1 p hce1
        (by rw [hWT1]; have := wt.isLt; omega))
      rw [hWT1] at rEmitH
      have rScan := scanSlotStmt_spec (w := w) B 0 G true flips hads A
        rCWT rPPar wt hInv4 (by decide) (by decide) (by decide) (by decide) (by decide)
        ρe1 p hce1 hWT1
        (by dsimp [ρe1]; rw [setR_other' _ _ (by decide)]; exact hMax)
        (by dsimp [ρe1]; rw [setR_other' _ _ (by decide)]; exact hStr)
        (by dsimp [ρe1]; rw [setR_other' _ _ (by decide)]; exact hPPosB)
        (by dsimp [ρe1]; rw [setR_other' _ _ (by decide)]; exact hPParB)
        (by dsimp [ρe1]; rw [setR_other' _ _ (by decide)]; exact hPRemB)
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
      have hPosF : ρf rPPos = pos' := by dsimp [ρf]; simp [setR_eq_ite']
      have rSetBit : ArrRuns w (.setBit 1 rPPos) ρf p A ρf p Af (2 * pposBound B + 3) [] :=
        ⟨2 * ρf rPPos + 3, by rw [hPosF]; omega, by dsimp [Af]; rw [← hPosF]; exact .setBit⟩
      have rBody := rEmitH.seq (rScan.seq rSetBit)
      have hHd0 : ρf rPHad = 0 := by dsimp [ρf, ρe1]; simp [setR_eq_ite']
      have hDr0 : ρf rPDirty = 0 := by dsimp [ρf, ρe1]; simp [setR_eq_ite', hDr, s, hDrF]
      obtain ⟨cx, hcx, hex⟩ := rBody
      have hOutEq : (([.gH] ++ encodeNat wt.val ++ [.sep]) ++ ([] ++ [])) ++ [] = encodeQuantumGates (stepOut5 s g) := by
        rw [hOutH]; simp [encodeQuantumGates, encodeQuantumGate, wt]
      have rW2 : ArrRuns w (.whileDec rPHad (.seq (.base (emitQH rCWT)) hadTargetStmt4))
          ρe p A ρf p Af (cb B 3500 4) (encodeQuantumGates (stepOut5 s g)) := by
        refine ArrRuns.out' (⟨2 + cx + 1 + 2, ?_, .whileDecS hHdE hex (.whileDecZ hHd0)⟩ :
          ArrRuns _ _ _ _ _ _ _ _ (cb B 3500 4) _) hOutEq
        have h14 : (B + 1) ^ 1 ≤ (B + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
        have h24 := pposBound_le_2pow4' B
        unfold cb at hcx ⊢; have := one_le_pw' B 4; omega
      have rW3 : ArrRuns w (.whileDec rPDirty dirtyBody) ρf p Af ρf p Af 2 [] :=
        ⟨2, Nat.le_refl _, .whileDecZ hDr0⟩
      refine ⟨ρf, Af, flips, incCnt hads wt, ?_, ?_, ?_, ?_, hcf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro u; have := hFlipsLe u; omega
      · intro u; unfold incCnt; by_cases h : u = wt
        · subst h; simp; have := hHadsLe wt; omega
        · simp [h]; have := hHadsLe u; omega
      · exact arrInv5_had hInv wt (by have := hHadsLe wt; omega)
      · rw [stateOfArr5_had anc (G + 1) flips hads A wt, hNextH]
      · intro r _ hr2 _ _ _ hr6 hr7 hr8; dsimp [ρf, ρe1]; simp [setR, hr2, hr6, hr7, hr8]
      · dsimp [ρf, ρe1]; simp [setR_eq_ite', hFlE]
      · rw [hHd0]; omega
      · rw [hDr0]; omega
      · dsimp [ρf, ρe1]; simp [setR_eq_ite', hD1]; split <;> omega
      · dsimp [ρf, ρe1]; simp [setR_eq_ite', hD2]; split <;> omega
      · rw [hPosF]; exact hPos'Le
      · dsimp [ρf]; simp
      · dsimp [ρf]; simp [setR_eq_ite']; omega
      · exact ArrRuns.out' ((rW1.seq (rW2.seq rW3)).mono (by unfold cb; have := one_le_pw' B 4; omega)) (by simp)
    · have hHdF : stepHad5 s g = false := by cases h' : stepHad5 s g <;> simp_all
      have hHdE : ρe rPHad = 0 := by simp [hHd, s, hHdF]
      have rW2 : ArrRuns w (.whileDec rPHad (.seq (.base (emitQH rCWT)) hadTargetStmt4)) ρe p A ρe p A 2 [] :=
        ⟨2, Nat.le_refl _, .whileDecZ hHdE⟩
      by_cases hDrT : stepDirty5 s g = true
      · have hDrE : ρe rPDirty = 1 := by simp [hDr, s, hDrT]
        let ρe1 := setR ρe rPDirty 0
        have hce1 : Clean ρe1 := hce.setR rPDirty (by decide) 0
        have rEmit := ofRuns' (A := A) (emitDirtyGate5_spec (w := w) B s g hDrT ρe1 p hce1
          (by dsimp [ρe1]; rw [setR_other' _ _ (by decide)]; exact hK)
          (by dsimp [ρe1]; rw [setR_other' _ _ (by decide)]; exact hW1)
          (by dsimp [ρe1]; rw [setR_other' _ _ (by decide)]; exact hW2)
          (by dsimp [ρe1]; rw [setR_other' _ _ (by decide)]; exact hWT)
          hmB)
        have hWT1 : ρe1 rCWT = wt.val := by dsimp [ρe1, wt]; rw [setR_other' _ _ (by decide)]; exact hWT
        have hST1 : ρe1 rPST = stateCode5 (s wt) := by dsimp [ρe1, wt]; rw [setR_other' _ _ (by decide)]; exact hST
        have hPar1B : ρe1 rPPar ≤ B := by dsimp [ρe1]; rw [setR_other' _ _ (by decide)]; exact hPParB
        -- keepMinus on target wt via ifEq3 rPST (clear rPPar) (clear rPPar; inc rPPar); whileDec rPPar (setBit 0 rCWT)
        let flagT := if s wt = .minus then 0 else 1
        let ρe2 := setR ρe1 rPPar flagT
        have rFlagT : Runs w (ifEq3 rPST (clear rPPar) (.seq (clear rPPar) (.inc rPPar))) ρe1 p ρe2 p (6 * B + 37) [] := by
          have rIf : Runs w (ifEq3 rPST (clear rPPar) (.seq (clear rPPar) (.inc rPPar))) ρe1 p ρe2 p ((6 * B + 3) + 34) [] := by
            apply ifEq3_spec
            by_cases hm : s wt = .minus
            · have h3 : ρe1 rPST = 3 := by rw [hST1, hm]; rfl
              have hfl0 : flagT = 0 := by simp [flagT, hm]
              simp only [h3, ↓reduceIte]; dsimp [ρe2]; rw [hfl0]
              exact (clear_spec (w := w) rPPar ρe1 p).mono (by omega)
            · have hne3 : ρe1 rPST ≠ 3 := by rw [hST1]; cases hst : s wt <;> simp [hst, stateCode5] at hm ⊢
              have hfl1 : flagT = 1 := by simp [flagT, hm]
              simp only [hne3, ↓reduceIte]; dsimp [ρe2]; rw [hfl1]
              have rC := clear_spec (w := w) rPPar ρe1 p
              have rI := Runs.inc (w := w) rPPar (setR ρe1 rPPar 0) p
              have heq : setR (setR ρe1 rPPar 0) rPPar ((setR ρe1 rPPar 0) rPPar + 1) = setR ρe1 rPPar 1 := by simp
              rw [heq] at rI
              exact ((rC.seq rI).mono (by omega)).out (by simp)
          exact rIf
        let ρe3 := setR ρe1 rPPar 0
        let A1 := if s wt = .minus then A else setArr A 0 wt.val
        have hInv1 : ArrInv5 (G + 1) flips hads A1 := by
          dsimp [A1]; split
          · exact hInv
          · exact arrInv5_dirty hInv wt
        have rWTBit : ArrRuns w (.whileDec rPPar (.setBit 0 rCWT)) ρe2 p A ρe3 p A1 (2 * B + 10) [] := by
          by_cases hm : s wt = .minus
          · have hfl0 : flagT = 0 := by simp [flagT, hm]
            have hA1 : A1 = A := by simp [A1, hm]
            have hρeq : ρe2 = ρe3 := by dsimp [ρe2, ρe3]; rw [hfl0]
            rw [hA1, ← hρeq]
            exact ⟨2, by omega, .whileDecZ (by dsimp [ρe2]; simp [setR, hfl0])⟩
          · have hfl1 : flagT = 1 := by simp [flagT, hm]
            have hA1 : A1 = setArr A 0 wt.val := by simp [A1, hm]
            have hPar2 : ρe2 rPPar = 1 := by dsimp [ρe2]; simp [setR, hfl1]
            have hDec : setR ρe2 rPPar 0 = ρe3 := by dsimp [ρe2, ρe3]; simp
            have hWT3 : ρe3 rCWT = wt.val := by dsimp [ρe3]; rw [setR_other' _ _ (by decide)]; exact hWT1
            have hPar3 : ρe3 rPPar = 0 := by dsimp [ρe3]; simp [setR]
            rw [hA1]
            refine ⟨2 + (2 * wt.val + 3) + 1 + 2, by have := wt.isLt; omega, ?_⟩
            have hSet : ArrExec w (.setBit 0 rCWT) ρe3 p A ρe3 p (setArr A 0 wt.val) (2 * wt.val + 3) [] := by
              rw [← hWT3]; exact .setBit
            exact .whileDecS hPar2 (by rw [hDec]; exact hSet) (.whileDecZ hPar3)
        have rKeepT := ArrRuns.out' (o' := []) ((ofRuns' (A := A) rFlagT).seq rWTBit) (by simp)
        -- D1
        let A2 := if stepD1_5 s g then setArr A1 0 w1'.val else A1
        have hInv2 : ArrInv5 (G + 1) flips hads A2 := by
          dsimp [A2]; split
          · exact arrInv5_dirty hInv1 w1'
          · exact hInv1
        let ρe4 := setR ρe3 rPD1 0
        have hD1_3 : ρe3 rPD1 = if stepD1_5 s g then 1 else 0 := by
          dsimp [ρe3, ρe1]; rw [setR_other' _ _ (by decide), setR_other' _ _ (by decide)]; exact hD1
        have hW1_4 : ρe4 rCW1 = w1'.val := by
          dsimp [ρe4, ρe3, ρe1, w1']
          rw [setR_other' _ _ (by decide), setR_other' _ _ (by decide), setR_other' _ _ (by decide)]
          exact hW1
        have rWD1 : ArrRuns w (.whileDec rPD1 (.setBit 0 rCW1)) ρe3 p A1 ρe4 p A2 (2 * B + 10) [] := by
          by_cases h1 : stepD1_5 s g = true
          · have hD1e : ρe3 rPD1 = 1 := by simp [hD1_3, h1]
            have hA2 : A2 = setArr A1 0 w1'.val := by simp [A2, h1]
            rw [hA2]
            refine ⟨2 + (2 * w1'.val + 3) + 1 + 2, by have := w1'.isLt; omega, ?_⟩
            have hSet : ArrExec w (.setBit 0 rCW1) ρe4 p A1 ρe4 p (setArr A1 0 w1'.val) (2 * w1'.val + 3) [] := by
              rw [← hW1_4]; exact .setBit
            exact .whileDecS hD1e hSet (.whileDecZ (by dsimp [ρe4]; simp [setR]))
          · have h1F : stepD1_5 s g = false := by cases h' : stepD1_5 s g <;> simp_all
            have hD1z : ρe3 rPD1 = 0 := by simp [hD1_3, h1F]
            have hA2 : A2 = A1 := by simp [A2, h1F]
            have hEq : ρe4 = ρe3 := setR_of_eq' ρe3 rPD1 0 hD1z
            rw [hA2, hEq]
            exact ⟨2, by omega, .whileDecZ hD1z⟩
        -- D2
        let A3 := if stepD2_5 s g then setArr A2 0 w2.val else A2
        have hInv3 : ArrInv5 (G + 1) flips hads A3 := by
          dsimp [A3]; split
          · exact arrInv5_dirty hInv2 w2
          · exact hInv2
        let ρf := setR ρe4 rPD2 0
        have hcf : Clean ρf := ((hce1.setR rPPar (by decide) 0).setR rPD1 (by decide) 0).setR rPD2 (by decide) 0
        have hD2_4 : ρe4 rPD2 = if stepD2_5 s g then 1 else 0 := by
          dsimp [ρe4, ρe3, ρe1]
          rw [setR_other' _ _ (by decide), setR_other' _ _ (by decide), setR_other' _ _ (by decide)]
          exact hD2
        have hW2_f : ρf rCW2 = w2.val := by
          dsimp [ρf, ρe4, ρe3, ρe1, w2]
          rw [setR_other' _ _ (by decide), setR_other' _ _ (by decide), setR_other' _ _ (by decide), setR_other' _ _ (by decide)]
          exact hW2
        have rWD2 : ArrRuns w (.whileDec rPD2 (.setBit 0 rCW2)) ρe4 p A2 ρf p A3 (2 * B + 10) [] := by
          by_cases h2 : stepD2_5 s g = true
          · have hD2e : ρe4 rPD2 = 1 := by simp [hD2_4, h2]
            have hA3 : A3 = setArr A2 0 w2.val := by simp [A3, h2]
            rw [hA3]
            refine ⟨2 + (2 * w2.val + 3) + 1 + 2, by have := w2.isLt; omega, ?_⟩
            have hSet : ArrExec w (.setBit 0 rCW2) ρf p A2 ρf p (setArr A2 0 w2.val) (2 * w2.val + 3) [] := by
              rw [← hW2_f]; exact .setBit
            exact .whileDecS hD2e hSet (.whileDecZ (by dsimp [ρf]; simp [setR]))
          · have h2F : stepD2_5 s g = false := by cases h' : stepD2_5 s g <;> simp_all
            have hD2z : ρe4 rPD2 = 0 := by simp [hD2_4, h2F]
            have hA3 : A3 = A2 := by simp [A3, h2F]
            have hEq : ρf = ρe4 := setR_of_eq' ρe4 rPD2 0 hD2z
            rw [hA3, hEq]
            exact ⟨2, by omega, .whileDecZ hD2z⟩
        have rBody := ArrRuns.out' (o' := encodeQuantumGates (stepOut5 s g))
          (rEmit.seq (rKeepT.seq (rWD1.seq rWD2))) (by simp)
        obtain ⟨cx, hcx, hex⟩ := rBody
        have hDr0 : ρf rPDirty = 0 := by dsimp [ρf, ρe4, ρe3, ρe1]; simp [setR_eq_ite']
        have rW3 : ArrRuns w (.whileDec rPDirty dirtyBody) ρe p A ρf p A3 (cb B 3500 4) (encodeQuantumGates (stepOut5 s g)) := by
          refine ArrRuns.out' (⟨2 + cx + 1 + 2, ?_, .whileDecS hDrE hex (.whileDecZ hDr0)⟩ :
            ArrRuns _ _ _ _ _ _ _ _ (cb B 3500 4) _) (by simp)
          have hB4 : B ≤ (B + 1) ^ 4 := Nat.le_trans (Nat.le_succ B) (Nat.le_self_pow (by decide : 4 ≠ 0) (B + 1))
          have h14 : (B + 1) ^ 1 ≤ (B + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
          unfold cb at hcx ⊢; have := one_le_pw' B 4; omega
        refine ⟨ρf, A3, flips, hads, ?_, ?_, hInv3, ?_, hcf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro u; have := hFlipsLe u; omega
        · intro u; have := hHadsLe u; omega
        · exact dirtyState5_of_dirty anc flips hads A g hDrT
        · intro r _ _ hr3 hr4 hr5 _ _ hr8; dsimp [ρf, ρe4, ρe3, ρe1]; simp [setR, hr3, hr4, hr5, hr8]
        · dsimp [ρf, ρe4, ρe3, ρe1]; simp [setR_eq_ite', hFlE]
        · dsimp [ρf, ρe4, ρe3, ρe1]; simp [setR_eq_ite', hHdE]
        · rw [hDr0]; omega
        · dsimp [ρf, ρe4]; simp [setR_eq_ite']
        · dsimp [ρf]; simp
        · dsimp [ρf, ρe4, ρe3, ρe1]; simp [setR_eq_ite']; exact hPPosB
        · dsimp [ρf, ρe4, ρe3, ρe1]; simp [setR_eq_ite']; exact hPRemB
        · dsimp [ρf, ρe4, ρe3]; simp [setR_eq_ite']
        · exact ArrRuns.out' ((rW1.seq (rW2.seq rW3)).mono (by unfold cb; have := one_le_pw' B 4; omega)) (by simp)
      · have hDrF : stepDirty5 s g = false := by cases h' : stepDirty5 s g <;> simp_all
        have hDrE : ρe rPDirty = 0 := by simp [hDr, s, hDrF]
        obtain ⟨hOutDrop, hNextDrop⟩ := stepOut5_of_drop s g hFlF hHdF hDrF
        have rW3 : ArrRuns w (.whileDec rPDirty dirtyBody) ρe p A ρe p A 2 [] :=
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
        · exact ArrRuns.out' ((rW1.seq (rW2.seq rW3)).mono (by unfold cb; have := one_le_pw' B 4; omega))
            (by rw [hOutDrop]; simp [encodeQuantumGates])

theorem propZXEmitter_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (hB : n + c.ancillas + c.gates.length + (encodeQuantumCircuit c).length + 10 ≤ B) :
    ∃ ρ p A', ArrRuns (encodeQuantumCircuit c) propZXEmitter
      (regs0 NR n) (encodeQuantumCircuit c).length arrs0 ρ p A' (cb B 45000 5)
      (encodeQuantumCircuit (propZX c)) := by
  let G := c.gates.length
  let m := n + c.ancillas
  have hmB : m ≤ B := by omega
  have hAncB : c.ancillas ≤ B := by omega
  have hOutB : c.output.val ≤ B := by have := c.output.isLt; omega
  have hLenB : (encodeQuantumCircuit c).length ≤ B := by omega
  have hGB : G + 1 ≤ B := by omega
  have rHdr := readHdr_spec c B rCAnc rCOut (by decide) (by decide) (by decide)
    (regs0 NR n) (encodeQuantumCircuit c).length (regs0_clean n)
    (regs0_ne_zero n rCAnc (by decide)) (regs0_ne_zero n rCOut (by decide))
    hLenB hAncB hOutB
  let ρ1 := setR (setR (regs0 NR n) rCAnc c.ancillas) rCOut c.output.val
  have hc1 : Clean ρ1 := ((regs0_clean n).setR rCAnc (by decide) c.ancillas).setR rCOut (by decide) c.output.val
  have rEmitHdr := emitQHeader_spec (w := encodeQuantumCircuit c) B rCAnc rCOut (by decide) (by decide)
    ρ1 (encodeHeader c.ancillas c.output.val).length hc1
    (by dsimp [ρ1]; simp [setR_eq_ite']; omega) (by dsimp [ρ1]; simp; omega)
  have hHdrEq : encodeHeader (ρ1 rCAnc) (ρ1 rCOut) = encodeHeader c.ancillas c.output.val := by
    dsimp [ρ1]; congr 1 <;> simp [setR_eq_ite']
  rw [hHdrEq] at rEmitHdr
  have rCnt := countGatesStmt_spec c B ρ1 hc1
    (by dsimp [ρ1]; simp [setR_eq_ite']; exact regs0_ne_zero n rFL (by decide))
    (by dsimp [ρ1]; simp [setR_eq_ite']; exact regs0_ne_zero n rG1 (by decide))
    (by dsimp [ρ1]; simp [setR_eq_ite']; exact regs0_ne_zero n rG2 (by decide))
    (by dsimp [ρ1]; simp [setR_eq_ite']; exact regs0_ne_zero n rG3 (by decide))
    (by dsimp [ρ1]; simp [setR_eq_ite']; exact regs0_ne_zero n rCL (by decide))
    (by dsimp [ρ1]; simp [setR_eq_ite']; exact regs0_ne_zero n rCL2 (by decide))
    hB
  let ρ2 := setR (setR ρ1 rCL G) rCL2 G
  have hc2 : Clean ρ2 := (hc1.setR rCL (by decide) G).setR rCL2 (by decide) G
  let eCL : Ex NR := .reg rCL
  have rMax := setE_spec (w := encodeQuantumCircuit c) B rPMax (by decide) eCL
    ⟨fun r hr => by simp [eCL, Ex.regs] at hr; subst hr; decide, by simp [eCL, Ex.need]⟩
    ρ2 (encodeQuantumCircuit c).length hc2
    (by simp [eCL, Ex.AllLe, ρ2, setR_eq_ite']; omega)
    (by dsimp [ρ2, ρ1]; simp [setR_eq_ite']; rw [regs0_ne_zero n rPMax (by decide)]; omega)
  have hEvCL : eCL.eval ρ2 = G := by simp [eCL, Ex.eval, ρ2, setR_eq_ite']
  rw [hEvCL] at rMax
  let ρ2a := setR ρ2 rPMax G
  have hc2a : Clean ρ2a := hc2.setR rPMax (by decide) G
  let eStr : Ex NR := .add (.reg rCL) (.const 1)
  have rStr := setE_spec (w := encodeQuantumCircuit c) B rPStride (by decide) eStr
    ⟨fun r hr => by simp [eStr, Ex.regs] at hr; subst hr; decide, by simp [eStr, Ex.need]⟩
    ρ2a (encodeQuantumCircuit c).length hc2a
    (by refine ⟨?_, ?_, ?_⟩ <;> simp [Ex.AllLe, Ex.eval, ρ2a, ρ2, setR_eq_ite'] <;> omega)
    (by dsimp [ρ2a, ρ2, ρ1]; simp [setR_eq_ite']; rw [regs0_ne_zero n rPStride (by decide)]; omega)
  have hEvStr : eStr.eval ρ2a = G + 1 := by simp [eStr, Ex.eval, ρ2a, ρ2, setR_eq_ite']
  rw [hEvStr] at rStr
  let ρ2b := setR ρ2a rPStride (G + 1)
  have hc2b : Clean ρ2b := hc2a.setR rPStride (by decide) (G + 1)
  have rClrIdx := clear_spec (w := encodeQuantumCircuit c) rCIdx ρ2b (encodeQuantumCircuit c).length
  let ρ3 := setR ρ2b rCIdx 0
  have hc3 : Clean ρ3 := hc2b.setR rCIdx (by decide) 0
  let stepBody : ArrStmt NR :=
    .seq (.base fetchGateStmt)
      (.seq (readWireState5 rCW1 rPS1)
        (.seq (readWireState5 rCW2 rPS2)
          (.seq (readWireState5 rCWT rPST)
            (.seq (.base computeRewrite5Stmt)
              (.seq propZXActionStmt (.base (.inc rCIdx)))))))
  have hLoop : ∀ (rem : Nat) (ρL : Regs NR) (pL : Nat) (A : Arrs) (flips hads : Fin m → Nat),
      rem ≤ G →
      (∀ w : Fin m, flips w + rem ≤ G) →
      (∀ w : Fin m, hads w + rem ≤ G) →
      ArrInv5 (G + 1) flips hads A →
      Clean ρL →
      pL ≤ (encodeQuantumCircuit c).length →
      ρL rCL = rem →
      ρL rCIdx = G - rem →
      ρL rCAnc = c.ancillas →
      ρL rPMax = G →
      ρL rPStride = G + 1 →
      ρL rCKnd ≤ B → ρL rCW1 ≤ B → ρL rCW2 ≤ B → ρL rCWT ≤ B →
      ρL rPS1 ≤ B → ρL rPS2 ≤ B → ρL rPST ≤ B →
      ρL rPFlip ≤ B → ρL rPHad ≤ B → ρL rPDirty ≤ B → ρL rPD1 ≤ B → ρL rPD2 ≤ B →
      ρL rPPos ≤ pposBound B → ρL rPRem ≤ B → ρL rPPar ≤ B →
      ρL rFL = 0 → ρL rG1 = 0 → ρL rG2 = 0 → ρL rG3 = 0 → ρL rCPos = 0 → ρL rCTmp = 0 →
      ∃ ρF pF AF,
        ArrRuns (encodeQuantumCircuit c) (.whileDec rCL stepBody) ρL pL A ρF pF AF
          (rem * cb B 35000 4 + 2)
          (encodeQuantumGates (propZXGates (stateOfArr5 c.ancillas flips hads A) (c.gates.drop (G - rem)))) := by
    intro rem
    induction rem with
    | zero =>
      intro ρL pL A flips hads _ _ _ _ _ _ hCL _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      have hDrop : c.gates.drop (G - 0) = [] := by
        rw [Nat.sub_zero]; exact List.drop_eq_nil_of_le (Nat.le_refl _)
      rw [hDrop, propZXGates, encodeQuantumGates]
      exact ⟨ρL, pL, A, 2, by omega, .whileDecZ hCL⟩
    | succ rem ih =>
      intro ρL pL A flips hads hRemLe hFlipsLe hHadsLe hInv hcL hpL hCL hIdx hAnc hMax hStr
        hKndB hW1B hW2B hWTB hS1B hS2B hSTB hFlB hHdB hDrB hD1B hD2B hPosB hRemB hParB hFL0 hG10 hG20 hG30 hPos0 hTmp0
      let idx := G - (rem + 1)
      have hIdxLt : idx < c.gates.length := by dsimp [idx, G]; omega
      let g := c.gates[idx]'hIdxLt
      have hDropSplit : c.gates.drop idx = g :: c.gates.drop (idx + 1) :=
        List.drop_eq_getElem_cons hIdxLt
      have hNextIdx : G - rem = idx + 1 := by dsimp [idx]; omega
      let ρa := setR ρL rCL rem
      have hca : Clean ρa := hcL.setR rCL (by decide) rem
      have hIdxA : ρa rCIdx = idx := by dsimp [ρa, idx]; rw [setR_other' _ _ (by decide)]; exact hIdx
      have rFetch0 := ofRuns' (A := A) (fetchGateStmt_spec c B ρa pL hca
        (by dsimp [ρa]; rw [setR_other' _ _ (by decide)]; exact hFL0)
        (by dsimp [ρa]; rw [setR_other' _ _ (by decide)]; exact hG10)
        (by dsimp [ρa]; rw [setR_other' _ _ (by decide)]; exact hG20)
        (by dsimp [ρa]; rw [setR_other' _ _ (by decide)]; exact hG30)
        (by dsimp [ρa]; rw [setR_other' _ _ (by decide)]; exact hPos0)
        (by dsimp [ρa]; rw [setR_other' _ _ (by decide)]; exact hTmp0)
        (by rw [hIdxA]; exact hIdxLt) (by omega)
        (by dsimp [ρa]; rw [setR_other' _ _ (by decide)]; exact hKndB)
        (by dsimp [ρa]; rw [setR_other' _ _ (by decide)]; exact hW1B)
        (by dsimp [ρa]; rw [setR_other' _ _ (by decide)]; exact hW2B)
        (by dsimp [ρa]; rw [setR_other' _ _ (by decide)]; exact hWTB) hB)
      let ρb := setR (setR (setR (setR ρa rCKnd (gateKind g)) rCW1 (gateW1 g)) rCW2 (gateW2 g)) rCWT (gateWT g)
      have rFetch : ArrRuns (encodeQuantumCircuit c) (.base fetchGateStmt) ρa pL A ρb
          (encodeQuantumCircuit c).length A (cb B 6000 3) [] := by
        simpa only [ρb, g, hIdxA] using rFetch0
      have hcb : Clean ρb := (((hca.setR rCKnd (by decide) _).setR rCW1 (by decide) _).setR rCW2 (by decide) _).setR rCWT (by decide) _
      let p1 := (encodeQuantumCircuit c).length
      have hRd1 := readWireState5_spec (w := encodeQuantumCircuit c) B G c.ancillas flips hads A
        rCW1 rPS1 ⟨gateW1 g, gateW1_lt g⟩ hInv
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        ρb p1 hcb
        (by dsimp [ρb]; simp [setR_eq_ite'])
        (by dsimp [ρb, ρa]; simp [setR_eq_ite', hAnc])
        (by dsimp [ρb, ρa]; simp [setR_eq_ite', hMax])
        (by dsimp [ρb, ρa]; simp [setR_eq_ite', hStr])
        (by dsimp [ρb, ρa]; simp [setR_eq_ite']; exact hPosB)
        (by dsimp [ρb, ρa]; simp [setR_eq_ite']; exact hS1B)
        (by dsimp [ρb, ρa]; simp [setR_eq_ite']; exact hRemB)
        (by dsimp [ρb, ρa]; simp [setR_eq_ite']; exact hParB)
        hmB hAncB hGB (by omega)
      obtain ⟨pos1, rem1, par1, hPos1B, hRem1B, hPar1B, rRd1⟩ := hRd1
      let ρc := setR (setR (setR (setR ρb rPPos pos1) rPRem rem1) rPPar par1) rPS1
        (stateCode5 (stateOfArr5 c.ancillas flips hads A ⟨gateW1 g, gateW1_lt g⟩))
      have hcc : Clean ρc :=
        (((hcb.setR rPPos (by decide) _).setR rPRem (by decide) _).setR rPPar (by decide) _).setR rPS1 (by decide) _
      have hRd2 := readWireState5_spec (w := encodeQuantumCircuit c) B G c.ancillas flips hads A
        rCW2 rPS2 ⟨gateW2 g, gateW2_lt g⟩ hInv
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        ρc p1 hcc
        (by dsimp [ρc, ρb]; simp [setR_eq_ite'])
        (by dsimp [ρc, ρb, ρa]; simp [setR_eq_ite', hAnc])
        (by dsimp [ρc, ρb, ρa]; simp [setR_eq_ite', hMax])
        (by dsimp [ρc, ρb, ρa]; simp [setR_eq_ite', hStr])
        (by dsimp [ρc]; simp [setR_eq_ite']; exact hPos1B)
        (by dsimp [ρc, ρb, ρa]; simp [setR_eq_ite']; exact hS2B)
        (by dsimp [ρc]; simp [setR_eq_ite']; exact hRem1B)
        (by dsimp [ρc]; simp [setR_eq_ite']; exact hPar1B)
        hmB hAncB hGB (by omega)
      obtain ⟨pos2, rem2, par2, hPos2B, hRem2B, hPar2B, rRd2⟩ := hRd2
      let ρd := setR (setR (setR (setR ρc rPPos pos2) rPRem rem2) rPPar par2) rPS2
        (stateCode5 (stateOfArr5 c.ancillas flips hads A ⟨gateW2 g, gateW2_lt g⟩))
      have hcd : Clean ρd :=
        (((hcc.setR rPPos (by decide) _).setR rPRem (by decide) _).setR rPPar (by decide) _).setR rPS2 (by decide) _
      have hRdT := readWireState5_spec (w := encodeQuantumCircuit c) B G c.ancillas flips hads A
        rCWT rPST ⟨gateWT g, gateWT_lt g⟩ hInv
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        ρd p1 hcd
        (by dsimp [ρd, ρc, ρb]; simp [setR_eq_ite'])
        (by dsimp [ρd, ρc, ρb, ρa]; simp [setR_eq_ite', hAnc])
        (by dsimp [ρd, ρc, ρb, ρa]; simp [setR_eq_ite', hMax])
        (by dsimp [ρd, ρc, ρb, ρa]; simp [setR_eq_ite', hStr])
        (by dsimp [ρd]; simp [setR_eq_ite']; exact hPos2B)
        (by dsimp [ρd, ρc, ρb, ρa]; simp [setR_eq_ite']; exact hSTB)
        (by dsimp [ρd]; simp [setR_eq_ite']; exact hRem2B)
        (by dsimp [ρd]; simp [setR_eq_ite']; exact hPar2B)
        hmB hAncB hGB (by omega)
      obtain ⟨pos3, rem3, par3, hPos3B, hRem3B, hPar3B, rRdT⟩ := hRdT
      let ρdT := setR (setR (setR (setR ρd rPPos pos3) rPRem rem3) rPPar par3) rPST
        (stateCode5 (stateOfArr5 c.ancillas flips hads A ⟨gateWT g, gateWT_lt g⟩))
      have hcdT : Clean ρdT :=
        (((hcd.setR rPPos (by decide) _).setR rPRem (by decide) _).setR rPPar (by decide) _).setR rPST (by decide) _
      have rCmp := ofRuns' (A := A) (computeRewrite5Stmt_spec (w := encodeQuantumCircuit c) B
        (stateOfArr5 c.ancillas flips hads A) g ρdT p1 hcdT
        (by dsimp [ρdT, ρd, ρc, ρb]; simp [setR_eq_ite'])
        (by dsimp [ρdT, ρd, ρc, ρb]; simp [setR_eq_ite'])
        (by dsimp [ρdT, ρd, ρc, ρb]; simp [setR_eq_ite'])
        (by dsimp [ρdT, ρd, ρc]; simp [setR_eq_ite'])
        (by dsimp [ρdT, ρd]; simp [setR_eq_ite'])
        (by dsimp [ρdT]; simp)
        (by dsimp [ρdT, ρd, ρc, ρb, ρa]; simp [setR_eq_ite']; exact hFlB)
        (by dsimp [ρdT, ρd, ρc, ρb, ρa]; simp [setR_eq_ite']; exact hHdB)
        (by dsimp [ρdT, ρd, ρc, ρb, ρa]; simp [setR_eq_ite']; exact hDrB)
        (by dsimp [ρdT, ρd, ρc, ρb, ρa]; simp [setR_eq_ite']; exact hD1B)
        (by dsimp [ρdT, ρd, ρc, ρb, ρa]; simp [setR_eq_ite']; exact hD2B)
        hmB (by omega))
      let ρe := setR (setR (setR (setR (setR (setR (setR ρdT
        rPFlip (if stepFlip5 (stateOfArr5 c.ancillas flips hads A) g then 1 else 0))
        rPHad (if stepHad5 (stateOfArr5 c.ancillas flips hads A) g then 1 else 0))
        rPDirty (if stepDirty5 (stateOfArr5 c.ancillas flips hads A) g then 1 else 0))
        rPD1 (if stepD1_5 (stateOfArr5 c.ancillas flips hads A) g then 1 else 0))
        rPD2 (if stepD2_5 (stateOfArr5 c.ancillas flips hads A) g then 1 else 0))
        rCKnd (stepNewKnd5 (stateOfArr5 c.ancillas flips hads A) g))
        rCW1 (stepNewW1_5 (stateOfArr5 c.ancillas flips hads A) g)
      have hce : Clean ρe :=
        ((((((hcdT.setR rPFlip (by decide) _).setR rPHad (by decide) _).setR rPDirty (by decide) _).setR
          rPD1 (by decide) _).setR rPD2 (by decide) _).setR rCKnd (by decide) _).setR rCW1 (by decide) _
      have hAct := propZXActionStmt_spec (w := encodeQuantumCircuit c) B c.ancillas G rem flips hads A g
        hFlipsLe hHadsLe hInv ρe p1 hce
        (by dsimp [ρe, ρdT, ρd, ρc, ρb, ρa]; simp [setR_eq_ite', hMax])
        (by dsimp [ρe, ρdT, ρd, ρc, ρb, ρa]; simp [setR_eq_ite', hStr])
        (by dsimp [ρe]; simp [setR_eq_ite'])
        (by dsimp [ρe]; simp)
        (by dsimp [ρe, ρdT, ρd, ρc, ρb]; simp [setR_eq_ite'])
        (by dsimp [ρe, ρdT, ρd, ρc, ρb]; simp [setR_eq_ite'])
        (by dsimp [ρe, ρdT]; simp [setR_eq_ite'])
        (by dsimp [ρe]; simp [setR_eq_ite'])
        (by dsimp [ρe]; simp [setR_eq_ite'])
        (by dsimp [ρe]; simp [setR_eq_ite'])
        (by dsimp [ρe]; simp [setR_eq_ite'])
        (by dsimp [ρe]; simp [setR_eq_ite'])
        (by dsimp [ρe, ρdT]; simp [setR_eq_ite']; exact hPos3B)
        (by dsimp [ρe, ρdT]; simp [setR_eq_ite']; exact hRem3B)
        (by dsimp [ρe, ρdT]; simp [setR_eq_ite']; exact hPar3B)
        hmB hGB
      obtain ⟨ρf, Af, flips', hads', hFlips', hHads', hInv', hState', hcf, hPres,
        hFlfB, hHdfB, hDrfB, hD1fB, hD2fB, hPosfB, hRemfB, hParfB, rAct⟩ := hAct
      have rIncIdx := ofRuns' (A := Af) (Runs.inc (w := encodeQuantumCircuit c) rCIdx ρf p1)
      let ρg := setR ρf rCIdx (ρf rCIdx + 1)
      have hcg : Clean ρg := hcf.setR rCIdx (by decide) _
      have hPres' : ∀ r : Rg, r ≠ rPFlip → r ≠ rPHad → r ≠ rPDirty → r ≠ rPD1 → r ≠ rPD2 →
          r ≠ rPPos → r ≠ rPRem → r ≠ rPPar → r ≠ rCIdx → ρg r = ρe r := by
        intro r h1 h2 h3 h4 h5 h6 h7 h8 h9
        dsimp [ρg]; rw [setR_other' _ _ h9]; exact hPres r h1 h2 h3 h4 h5 h6 h7 h8
      have hIdx_f : ρf rCIdx = idx := by
        rw [hPres rCIdx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        dsimp [ρe, ρdT, ρd, ρc, ρb, ρa]; simp [setR_eq_ite', hIdx, idx]
      have hIH := ih ρg p1 Af flips' hads' (by omega) hFlips' hHads' hInv' hcg (Nat.le_refl _)
        (by rw [hPres' rCL (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
            dsimp [ρe, ρdT, ρd, ρc, ρb, ρa]; simp [setR_eq_ite'])
        (by dsimp [ρg]; simp [setR, hIdx_f, hNextIdx])
        (by rw [hPres' rCAnc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
            dsimp [ρe, ρdT, ρd, ρc, ρb, ρa]; simp [setR_eq_ite', hAnc])
        (by rw [hPres' rPMax (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
            dsimp [ρe, ρdT, ρd, ρc, ρb, ρa]; simp [setR_eq_ite', hMax])
        (by rw [hPres' rPStride (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
            dsimp [ρe, ρdT, ρd, ρc, ρb, ρa]; simp [setR_eq_ite', hStr])
        (by rw [hPres' rCKnd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
            dsimp [ρe]; simp [setR_eq_ite']
            have hKndLe := stepNewKnd5_le (stateOfArr5 c.ancillas flips hads A) g; omega)
        (by rw [hPres' rCW1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
            dsimp [ρe]; simp; have := stepNewW1_5_lt (stateOfArr5 c.ancillas flips hads A) g; omega)
        (by rw [hPres' rCW2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
            dsimp [ρe, ρdT, ρd, ρc, ρb]; simp [setR_eq_ite']; have := gateW2_lt g; omega)
        (by rw [hPres' rCWT (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
            dsimp [ρe, ρdT, ρd, ρc, ρb]; simp [setR_eq_ite']; have := gateWT_lt g; omega)
        (by rw [hPres' rPS1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
            dsimp [ρe, ρdT, ρd, ρc]; simp [setR_eq_ite']; cases stateOfArr5 c.ancillas flips hads A ⟨gateW1 g, gateW1_lt g⟩ <;> simp [stateCode5] <;> omega)
        (by rw [hPres' rPS2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
            dsimp [ρe, ρdT, ρd]; simp [setR_eq_ite']; cases stateOfArr5 c.ancillas flips hads A ⟨gateW2 g, gateW2_lt g⟩ <;> simp [stateCode5] <;> omega)
        (by rw [hPres' rPST (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
            dsimp [ρe, ρdT]; simp [setR_eq_ite']; cases stateOfArr5 c.ancillas flips hads A ⟨gateWT g, gateWT_lt g⟩ <;> simp [stateCode5] <;> omega)
        (by dsimp [ρg]; rw [setR_other' _ _ (by decide)]; exact hFlfB)
        (by dsimp [ρg]; rw [setR_other' _ _ (by decide)]; exact hHdfB)
        (by dsimp [ρg]; rw [setR_other' _ _ (by decide)]; exact hDrfB)
        (by dsimp [ρg]; rw [setR_other' _ _ (by decide)]; exact hD1fB)
        (by dsimp [ρg]; rw [setR_other' _ _ (by decide)]; exact hD2fB)
        (by dsimp [ρg]; rw [setR_other' _ _ (by decide)]; exact hPosfB)
        (by dsimp [ρg]; rw [setR_other' _ _ (by decide)]; exact hRemfB)
        (by dsimp [ρg]; rw [setR_other' _ _ (by decide)]; exact hParfB)
        (by rw [hPres' rFL (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
            dsimp [ρe, ρdT, ρd, ρc, ρb, ρa]; simp [setR_eq_ite', hFL0])
        (by rw [hPres' rG1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
            dsimp [ρe, ρdT, ρd, ρc, ρb, ρa]; simp [setR_eq_ite', hG10])
        (by rw [hPres' rG2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
            dsimp [ρe, ρdT, ρd, ρc, ρb, ρa]; simp [setR_eq_ite', hG20])
        (by rw [hPres' rG3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
            dsimp [ρe, ρdT, ρd, ρc, ρb, ρa]; simp [setR_eq_ite', hG30])
        (by rw [hPres' rCPos (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
            dsimp [ρe, ρdT, ρd, ρc, ρb, ρa]; simp [setR_eq_ite', hPos0])
        (by rw [hPres' rCTmp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
            dsimp [ρe, ρdT, ρd, ρc, ρb, ρa]; simp [setR_eq_ite', hTmp0])
      obtain ⟨ρF, pF, AF, cTail, hcTail, heTail⟩ := hIH
      have rStep := rFetch.seq (rRd1.seq (rRd2.seq (rRdT.seq (rCmp.seq (rAct.seq rIncIdx)))))
      obtain ⟨cStep, hcStep, heStep⟩ := rStep
      refine ⟨ρF, pF, AF, 2 + cStep + 1 + cTail, ?_, ?_⟩
      · have h24 : (B + 1) ^ 2 ≤ (B + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
        have h34 : (B + 1) ^ 3 ≤ (B + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
        unfold cb at hcStep hcTail ⊢
        have hmul : (rem + 1) * (35000 * (B + 1) ^ 4) = rem * (35000 * (B + 1) ^ 4) + 35000 * (B + 1) ^ 4 :=
          Nat.succ_mul rem (35000 * (B + 1) ^ 4)
        have := one_le_pw' B 4
        omega
      · have hOutEq :
            ([] ++ ([] ++ ([] ++ ([] ++ ([] ++ (encodeQuantumGates (stepOut5 (stateOfArr5 c.ancillas flips hads A) g) ++ [])))))) ++
              encodeQuantumGates (propZXGates (stateOfArr5 c.ancillas flips' hads' Af) (c.gates.drop (G - rem))) =
            encodeQuantumGates (propZXGates (stateOfArr5 c.ancillas flips hads A) (c.gates.drop idx)) := by
          simp only [List.nil_append, List.append_nil]
          rw [hDropSplit, propZXGates_step, encodeQuantumGates_append, hState', hNextIdx]
        rw [← hOutEq]
        exact .whileDecS hCL heStep heTail
  -- Instantiate hLoop at rem = G
  have hRunLoop := hLoop G ρ3 (encodeQuantumCircuit c).length arrs0 (fun _ => 0) (fun _ => 0)
    (Nat.le_refl G) (fun _ => by omega) (fun _ => by omega) (arrInv5_init G) hc3 (Nat.le_refl _)
    (by dsimp [ρ3, ρ2b, ρ2a, ρ2]; simp [setR_eq_ite'])
    (by dsimp [ρ3]; simp [setR])
    (by dsimp [ρ3, ρ2b, ρ2a, ρ2, ρ1]; simp [setR_eq_ite'])
    (by dsimp [ρ3, ρ2b, ρ2a]; simp [setR_eq_ite'])
    (by dsimp [ρ3, ρ2b]; simp [setR_eq_ite'])
    (by dsimp [ρ3, ρ2b, ρ2a, ρ2, ρ1]; simp [setR_eq_ite', regs0_ne_zero n rCKnd (by decide)])
    (by dsimp [ρ3, ρ2b, ρ2a, ρ2, ρ1]; simp [setR_eq_ite', regs0_ne_zero n rCW1 (by decide)])
    (by dsimp [ρ3, ρ2b, ρ2a, ρ2, ρ1]; simp [setR_eq_ite', regs0_ne_zero n rCW2 (by decide)])
    (by dsimp [ρ3, ρ2b, ρ2a, ρ2, ρ1]; simp [setR_eq_ite', regs0_ne_zero n rCWT (by decide)])
    (by dsimp [ρ3, ρ2b, ρ2a, ρ2, ρ1]; simp [setR_eq_ite', regs0_ne_zero n rPS1 (by decide)])
    (by dsimp [ρ3, ρ2b, ρ2a, ρ2, ρ1]; simp [setR_eq_ite', regs0_ne_zero n rPS2 (by decide)])
    (by dsimp [ρ3, ρ2b, ρ2a, ρ2, ρ1]; simp [setR_eq_ite', regs0_ne_zero n rPST (by decide)])
    (by dsimp [ρ3, ρ2b, ρ2a, ρ2, ρ1]; simp [setR_eq_ite', regs0_ne_zero n rPFlip (by decide)])
    (by dsimp [ρ3, ρ2b, ρ2a, ρ2, ρ1]; simp [setR_eq_ite', regs0_ne_zero n rPHad (by decide)])
    (by dsimp [ρ3, ρ2b, ρ2a, ρ2, ρ1]; simp [setR_eq_ite', regs0_ne_zero n rPDirty (by decide)])
    (by dsimp [ρ3, ρ2b, ρ2a, ρ2, ρ1]; simp [setR_eq_ite', regs0_ne_zero n rPD1 (by decide)])
    (by dsimp [ρ3, ρ2b, ρ2a, ρ2, ρ1]; simp [setR_eq_ite', regs0_ne_zero n rPD2 (by decide)])
    (by dsimp [ρ3, ρ2b, ρ2a, ρ2, ρ1]; simp [setR_eq_ite', regs0_ne_zero n rPPos (by decide)])
    (by dsimp [ρ3, ρ2b, ρ2a, ρ2, ρ1]; simp [setR_eq_ite', regs0_ne_zero n rPRem (by decide)])
    (by dsimp [ρ3, ρ2b, ρ2a, ρ2, ρ1]; simp [setR_eq_ite', regs0_ne_zero n rPPar (by decide)])
    (by dsimp [ρ3, ρ2b, ρ2a, ρ2, ρ1]; simp [setR_eq_ite', regs0_ne_zero n rFL (by decide)])
    (by dsimp [ρ3, ρ2b, ρ2a, ρ2, ρ1]; simp [setR_eq_ite', regs0_ne_zero n rG1 (by decide)])
    (by dsimp [ρ3, ρ2b, ρ2a, ρ2, ρ1]; simp [setR_eq_ite', regs0_ne_zero n rG2 (by decide)])
    (by dsimp [ρ3, ρ2b, ρ2a, ρ2, ρ1]; simp [setR_eq_ite', regs0_ne_zero n rG3 (by decide)])
    (by dsimp [ρ3, ρ2b, ρ2a, ρ2, ρ1]; simp [setR_eq_ite', regs0_ne_zero n rCPos (by decide)])
    (by dsimp [ρ3, ρ2b, ρ2a, ρ2, ρ1]; simp [setR_eq_ite', regs0_ne_zero n rCTmp (by decide)])
  obtain ⟨ρF, pF, AF, rLoop⟩ := hRunLoop
  have hDrop0 : c.gates.drop (G - G) = c.gates := by simp
  rw [hDrop0, stateOfArr5_init] at rLoop
  have rAll :=
    (ofRuns' (A := arrs0) rHdr).seq
      ((ofRuns' (A := arrs0) rEmitHdr).seq
        ((ofRuns' (A := arrs0) rCnt).seq
          ((ofRuns' (A := arrs0) rMax).seq
            ((ofRuns' (A := arrs0) rStr).seq
              ((ofRuns' (A := arrs0) rClrIdx).seq rLoop)))))
  have hOutTotal :
      [] ++ (encodeHeader c.ancillas c.output.val ++ ([] ++ ([] ++ ([] ++ ([] ++
        encodeQuantumGates (propZXGates (initMask5 n c.ancillas) c.gates)))))) =
      encodeQuantumCircuit (propZX c) := by
    simp [encodeQuantumCircuit, propZX]
  refine ⟨ρF, pF, AF, ArrRuns.out' (rAll.mono ?_) hOutTotal⟩
  have hIdx0 : ρ2b rCIdx = 0 := by
    dsimp [ρ2b, ρ2a, ρ2, ρ1]; simp [setR_eq_ite', regs0_ne_zero n rCIdx (by decide)]
  rw [hIdx0]
  have hGLe : G * (B + 1) ^ 4 ≤ (B + 1) ^ 5 := by
    calc G * (B + 1) ^ 4 ≤ (B + 1) * (B + 1) ^ 4 := Nat.mul_le_mul_right _ (by omega)
      _ = (B + 1) ^ 5 := (Nat.pow_succ' (m := B + 1) (n := 4)).symm
  have hGLe' : G * (35000 * (B + 1) ^ 4) ≤ 35000 * (B + 1) ^ 5 := by
    calc G * (35000 * (B + 1) ^ 4) = 35000 * (G * (B + 1) ^ 4) := by rw [Nat.mul_left_comm]
      _ ≤ 35000 * (B + 1) ^ 5 := Nat.mul_le_mul_left 35000 hGLe
  have h15 : (B + 1) ^ 1 ≤ (B + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  have h25 : (B + 1) ^ 2 ≤ (B + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  have h35 : (B + 1) ^ 3 ≤ (B + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  have h5 := one_le_pw' B 5
  simp only [eCL, eStr, Ex.cc, Ex.dd, Nat.max_self, show max (max (max 1 0) 1) 1 = 1 from rfl, cb]
  omega

/-- **HEADLINE P-UNIFORMITY THEOREM (PROVED, ZERO `sorry`).**
    `propZX` unconditionally preserves `PUniformQuantum` for every P-uniform,
    polynomial-size quantum circuit family. -/
theorem propZX_pUniform (f : QuantumFamily)
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length)) :
    PUniformQuantum (fun n => propZX (f n)) := by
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
  refine arr_polyTime_compose hU propZXEmitter
    (fun n => encodeQuantumCircuit (propZX (f n)))
    (fun n => cb (B n) 45000 5) hcost ?_
  intro n
  obtain ⟨ρ, p, A', c, hc, he⟩ :=
    propZXEmitter_spec (f n) (B n) (by dsimp [B]; have := hlen n; omega)
  exact ⟨ρ, p, A', c, hc, he⟩

/-! ## 4. Composed P-Uniformity & Stronger `UniformP` Theorems -/

theorem reduceZXCascade_pUniform (f : QuantumFamily)
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length)) :
    PUniformQuantum (fun n => reduceZXCascade (f n)) := by
  have h1 : PUniformQuantum (fun n => propZX (f n)) :=
    propZX_pUniform f hU hAnc hGates
  have hG1 : PolyBounded (fun n => (propZX (f n)).gates.length) :=
    PolyBounded.mono (fun n => propZX_gates_le (f n)) hGates
  have h2 : PUniformQuantum (fun n => cancelCommutingAll (propZX (f n))) :=
    cancelCommutingAll_pUniform (fun n => propZX (f n)) h1 hAnc hG1
  have hG2 : PolyBounded (fun n => (cancelCommutingAll (propZX (f n))).gates.length) :=
    PolyBounded.mono (fun n => cancelCommutingAll_gates_le (propZX (f n))) hG1
  have h3 : PUniformQuantum (fun n => propZX (cancelCommutingAll (propZX (f n)))) :=
    propZX_pUniform (fun n => cancelCommutingAll (propZX (f n))) h2 hAnc hG2
  have hG3 : PolyBounded (fun n => (propZX (cancelCommutingAll (propZX (f n)))).gates.length) :=
    PolyBounded.mono (fun n => propZX_gates_le _) hG2
  have h4 : PUniformQuantum (fun n => cancelCommutingAll (propZX (cancelCommutingAll (propZX (f n))))) :=
    cancelCommutingAll_pUniform _ h3 hAnc hG3
  have hG4 : PolyBounded (fun n => (cancelCommutingAll (propZX (cancelCommutingAll (propZX (f n))))).gates.length) :=
    PolyBounded.mono (fun n => cancelCommutingAll_gates_le _) hG3
  exact reduceH_pUniform _ h4 hAnc hG4

theorem normalizeConeZX_pUniform (f : QuantumFamily)
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length)) :
    PUniformQuantum (fun n => normalizeConeZX (f n)) :=
  pruneBackwardCone_pUniform (fun n => reduceZXCascade (f n))
    (reduceZXCascade_pUniform f hU hAnc hGates)
    hAnc
    (PolyBounded.mono (fun n => reduceZXCascade_gates_le (f n)) hGates)

theorem reduceZXCascade_splitLogToffoli_in_uniformP {L : Language} {f : QuantumFamily}
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hDec : DecidesQuantum f L)
    (hSplit : SplitLogToffoli (fun n => reduceZXCascade (f n))) :
    UniformP L :=
  splitLogToffoli_in_uniformP
    (reduceZXCascade_pUniform f hU hAnc hGates)
    hAnc
    (PolyBounded.mono (fun n => reduceZXCascade_gates_le (f n)) hGates)
    (reduceZXCascade_decides hDec)
    hSplit

theorem reduceZXCascade_logH_in_uniformP {L : Language} {f : QuantumFamily}
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hDec : DecidesQuantum f L)
    (hLogH : LogHadamard (fun n => reduceZXCascade (f n))) :
    UniformP L :=
  LogHUniform.simAcceptTMGap (fun n => reduceZXCascade (f n)) L
    (reduceZXCascade_pUniform f hU hAnc hGates)
    hAnc
    (PolyBounded.mono (fun n => reduceZXCascade_gates_le (f n)) hGates)
    (reduceZXCascade_decides hDec)
    hLogH

theorem normalizeConeZX_splitLogToffoli_in_uniformP {L : Language} {f : QuantumFamily}
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hDec : DecidesQuantum f L)
    (hSplit : SplitLogToffoli (fun n => normalizeConeZX (f n))) :
    UniformP L :=
  splitLogToffoli_in_uniformP
    (normalizeConeZX_pUniform f hU hAnc hGates)
    hAnc
    (PolyBounded.mono (fun n => normalizeConeZX_gates_le (f n)) hGates)
    (normalizeConeZX_decides hDec)
    hSplit

theorem normalizeConeZX_logH_in_uniformP {L : Language} {f : QuantumFamily}
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hDec : DecidesQuantum f L)
    (hLogH : LogHadamard (fun n => normalizeConeZX (f n))) :
    UniformP L :=
  LogHUniform.simAcceptTMGap (fun n => normalizeConeZX (f n)) L
    (normalizeConeZX_pUniform f hU hAnc hGates)
    hAnc
    (PolyBounded.mono (fun n => normalizeConeZX_gates_le (f n)) hGates)
    (normalizeConeZX_decides hDec)
    hLogH

/-! ## 5. Strict-Separation Witness (`coneZXWitnessFamily`) -/

private theorem fin3_ne' {n : Nat} {i j : Nat} (hi : i < n + 3) (hj : j < n + 3) (hij : i ≠ j) :
    (⟨i, hi⟩ : Fin (n + 3)) ≠ ⟨j, hj⟩ := by
  intro h; exact hij (congrArg Fin.val h)

/-- Explicit P-uniform poly-size strict-separation witness defeating `normalizeConeH`,
    `normalizeConeHT`, `normalizeConeBasisHT`, `normalizeConeCommute`, `normalizeConeCascade`,
    AND `normalizeConePlus` simultaneously, while collapsing to `[.x a2]` under `normalizeConeZX`. -/
def coneZXWitnessFamily : QuantumFamily := fun n =>
  let a0 : Fin (n + 3) := ⟨0, by omega⟩
  let a1 : Fin (n + 3) := ⟨1, by omega⟩
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  let h02 : a0 ≠ a2 := fin3_ne' (by omega) (by omega) (by omega)
  let h12 : a1 ≠ a2 := fin3_ne' (by omega) (by omega) (by omega)
  { ancillas := 3
    gates := [.h a0, .h a1, .x a2, .h a2, .x a2, .h a2, .x a2, .h a2] ++
             repeatPlusBlock a0 a1 a2 h02 h12 (2 * n) ++
             [.toffoli a0 a1 a2 h02 h12, .h a2, .x a2]
    output := a2 }

def coneZXWitnessLang : Language := fun _ => True

private theorem toffoliCount_append5 {m : Nat} (a b : List (QGate m)) :
    toffoliCount (a ++ b) = toffoliCount a + toffoliCount b := by
  induction a with
  | nil => simp [toffoliCount]
  | cons g rest ih => cases g <;> simp [toffoliCount, ih] <;> omega

private theorem hCount_append5 {m : Nat} (a b : List (QGate m)) :
    hCount (a ++ b) = hCount a + hCount b := by
  induction a with
  | nil => simp [hCount]
  | cons g rest ih => cases g <;> simp [hCount, ih] <;> omega

private theorem repeatPlusBlock_counts5 {m : Nat} (a0 a1 a2 : Fin m) (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) :
    ∀ k, hCount (repeatPlusBlock a0 a1 a2 h02 h12 k) = 2 * k ∧
         toffoliCount (repeatPlusBlock a0 a1 a2 h02 h12 k) = 2 * k := by
  intro k
  induction k with
  | zero => simp [repeatPlusBlock, hCount, toffoliCount]
  | succ k ih =>
    simp only [repeatPlusBlock, hCount_append5, toffoliCount_append5, hCount, toffoliCount]
    omega

theorem coneZXWitnessFamily_counts (n : Nat) :
    hCount (coneZXWitnessFamily n).gates = 4 * n + 6 ∧
    toffoliCount (coneZXWitnessFamily n).gates = 4 * n + 1 ∧
    postHToffoliCount (coneZXWitnessFamily n) = 4 * n + 1 := by
  let a0 : Fin (n + 3) := ⟨0, by omega⟩
  let a1 : Fin (n + 3) := ⟨1, by omega⟩
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  have h02 : a0 ≠ a2 := fin3_ne' (by omega) (by omega) (by omega)
  have h12 : a1 ≠ a2 := fin3_ne' (by omega) (by omega) (by omega)
  have hrc := repeatPlusBlock_counts5 a0 a1 a2 h02 h12 (2 * n)
  refine ⟨?_, ?_, ?_⟩
  · show hCount ([.h a0, .h a1, .x a2, .h a2, .x a2, .h a2, .x a2, .h a2] ++
      repeatPlusBlock a0 a1 a2 h02 h12 (2 * n) ++ [.toffoli a0 a1 a2 h02 h12, .h a2, .x a2]) = 4 * n + 6
    simp only [hCount_append5, hCount, hrc.1]; omega
  · show toffoliCount ([.h a0, .h a1, .x a2, .h a2, .x a2, .h a2, .x a2, .h a2] ++
      repeatPlusBlock a0 a1 a2 h02 h12 (2 * n) ++ [.toffoli a0 a1 a2 h02 h12, .h a2, .x a2]) = 4 * n + 1
    simp only [toffoliCount_append5, toffoliCount, hrc.2]; omega
  · unfold postHToffoliCount
    show toffoliCount (splitAtFirstH ([.h a0, .h a1, .x a2, .h a2, .x a2, .h a2, .x a2, .h a2] ++
      repeatPlusBlock a0 a1 a2 h02 h12 (2 * n) ++ [.toffoli a0 a1 a2 h02 h12, .h a2, .x a2])).2 = 4 * n + 1
    simp only [List.cons_append, splitAtFirstH, toffoliCount, toffoliCount_append5, hrc.2]; omega

/-! ### Exact Invariance under Prior Passes & Normalizers (`normalizeConeH` through `normalizeConePlus`) -/

private theorem repeatPlusBlock_last5 {m : Nat} (a0 a1 a2 : Fin m) (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) :
    ∀ k, ∃ pre, repeatPlusBlock a0 a1 a2 h02 h12 (k + 1) = pre ++ [.h a1] := by
  intro k; induction k with
  | zero => exact ⟨[.toffoli a0 a1 a2 h02 h12, .h a0, .toffoli a0 a1 a2 h02 h12], by simp [repeatPlusBlock]⟩
  | succ j ih =>
    obtain ⟨pre, hpre⟩ := ih
    refine ⟨[.toffoli a0 a1 a2 h02 h12, .h a0, .toffoli a0 a1 a2 h02 h12, .h a1] ++ pre, ?_⟩
    rw [repeatPlusBlock, hpre, List.append_assoc]

private theorem propBasisGates_repeatPlusBlock_unk {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) (tail : List (QGate m)) :
    ∀ k (s : Fin m → WireState), s a0 = .unknown → s a1 = .unknown → s a2 = .unknown →
      propBasisGates s (repeatPlusBlock a0 a1 a2 h02 h12 k ++ tail) =
        repeatPlusBlock a0 a1 a2 h02 h12 k ++ propBasisGates s tail := by
  intro k; induction k with
  | zero => intro s _ _ _; rfl
  | succ k ih =>
    intro s h0 h1 h2
    have hdu0 : dirtyState s a0 = s := by funext w; unfold dirtyState updState; by_cases h : w = a0 <;> simp [h, h0]
    have hdu1 : dirtyState s a1 = s := by funext w; unfold dirtyState updState; by_cases h : w = a1 <;> simp [h, h1]
    have hdu2 : dirtyState s a2 = s := by funext w; unfold dirtyState updState; by_cases h : w = a2 <;> simp [h, h2]
    simp only [repeatPlusBlock, List.cons_append, List.nil_append, propBasisGates, h0, h1, hdu0, hdu1, hdu2]
    rw [ih s h0 h1 h2]

theorem propBasis_coneZXWitnessFamily (n : Nat) :
    propBasis (coneZXWitnessFamily n) = coneZXWitnessFamily n := by
  let a0 : Fin (n + 3) := ⟨0, by omega⟩
  let a1 : Fin (n + 3) := ⟨1, by omega⟩
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  have h02 : a0 ≠ a2 := fin3_ne' (by omega) (by omega) (by omega)
  have h12 : a1 ≠ a2 := fin3_ne' (by omega) (by omega) (by omega)
  have h01 : a0 ≠ a1 := fin3_ne' (by omega) (by omega) (by omega)
  unfold propBasis coneZXWitnessFamily
  congr 1; dsimp only
  simp only [List.cons_append, List.nil_append, propBasisGates]
  let s1 := dirtyState (flipState (dirtyState (dirtyState (initBasisMask n 3) a0) a1) a2) a2
  have hs0 : s1 a0 = .unknown := by simp [s1, dirtyState, flipState, updState, h02, h01]
  have hs1 : s1 a1 = .unknown := by simp [s1, dirtyState, flipState, updState, h12]
  have hs2 : s1 a2 = .unknown := by simp [s1, dirtyState, updState]
  have hfs2 : flipState s1 a2 = s1 := by funext w; unfold flipState updState; by_cases h : w = a2 <;> simp [h, hs2, WireState.flip]
  have hds2 : dirtyState s1 a2 = s1 := by funext w; unfold dirtyState updState; by_cases h : w = a2 <;> simp [h, hs2]
  have htail : propBasisGates s1 [.toffoli a0 a1 a2 h02 h12, .h a2, .x a2] =
      [.toffoli a0 a1 a2 h02 h12, .h a2, .x a2] := by simp [propBasisGates, hs0, hs1]
  have hstep := propBasisGates_repeatPlusBlock_unk a0 a1 a2 h02 h12
    [.toffoli a0 a1 a2 h02 h12, .h a2, .x a2] (2 * n) s1 hs0 hs1 hs2
  rw [htail] at hstep
  change QGate.h a0 :: QGate.h a1 :: QGate.x a2 :: QGate.h a2 :: QGate.x a2 :: QGate.h a2 :: QGate.x a2 :: QGate.h a2 ::
    propBasisGates (dirtyState (flipState (dirtyState (flipState s1 a2) a2) a2) a2)
      (repeatPlusBlock a0 a1 a2 h02 h12 (2 * n) ++ [.toffoli a0 a1 a2 h02 h12, .h a2, .x a2]) = _
  rw [hfs2, hds2, hfs2, hds2, hstep]

private theorem elimZeroCtrl_repeatPlusBlock_dirty5 {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) (tail : List (QGate m)) :
    ∀ k (zero : Fin m → Bool), zero a0 = false → zero a1 = false → zero a2 = false →
      elimZeroCtrl zero (repeatPlusBlock a0 a1 a2 h02 h12 k ++ tail) =
        repeatPlusBlock a0 a1 a2 h02 h12 k ++ elimZeroCtrl zero tail := by
  intro k; induction k with
  | zero => intro z _ _ _; rfl
  | succ k ih =>
    intro z h0 h1 h2
    have hdu0 : clearMask z a0 = z := by funext w; unfold clearMask; by_cases h : w = a0 <;> simp [h, h0]
    have hdu1 : clearMask z a1 = z := by funext w; unfold clearMask; by_cases h : w = a1 <;> simp [h, h1]
    have hdu2 : clearMask z a2 = z := by funext w; unfold clearMask; by_cases h : w = a2 <;> simp [h, h2]
    simp only [repeatPlusBlock, List.cons_append, List.nil_append,
      elimZeroCtrl, h0, h1, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hdu0, hdu1, hdu2]
    rw [ih z h0 h1 h2]

theorem elimZeroCtrl_coneZXWitnessFamily (n : Nat) :
    elimZeroCtrl (initZeroMask n 3) (coneZXWitnessFamily n).gates = (coneZXWitnessFamily n).gates := by
  let a0 : Fin (n + 3) := ⟨0, by omega⟩
  let a1 : Fin (n + 3) := ⟨1, by omega⟩
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  have h02 : a0 ≠ a2 := fin3_ne' (by omega) (by omega) (by omega)
  have h12 : a1 ≠ a2 := fin3_ne' (by omega) (by omega) (by omega)
  have h01 : a0 ≠ a1 := fin3_ne' (by omega) (by omega) (by omega)
  unfold coneZXWitnessFamily; dsimp only
  simp only [List.cons_append, List.nil_append, elimZeroCtrl]
  let z1 := clearMask (clearMask (clearMask (initZeroMask n 3) a0) a1) a2
  have hz0 : z1 a0 = false := by simp [z1, clearMask, h01, h02]
  have hz1 : z1 a1 = false := by simp [z1, clearMask, h12]
  have hz2 : z1 a2 = false := by simp [z1, clearMask]
  have hcl2 : clearMask z1 a2 = z1 := by funext w; unfold clearMask; by_cases h : w = a2 <;> simp [h, hz2]
  have htail : elimZeroCtrl z1 [.toffoli a0 a1 a2 h02 h12, .h a2, .x a2] =
      [.toffoli a0 a1 a2 h02 h12, .h a2, .x a2] := by simp [elimZeroCtrl, hz0, hz1]
  have hstep := elimZeroCtrl_repeatPlusBlock_dirty5 a0 a1 a2 h02 h12
    [.toffoli a0 a1 a2 h02 h12, .h a2, .x a2] (2 * n) z1 hz0 hz1 hz2
  rw [htail] at hstep
  change QGate.h a0 :: QGate.h a1 :: QGate.x a2 :: QGate.h a2 :: QGate.x a2 :: QGate.h a2 :: QGate.x a2 :: QGate.h a2 ::
    elimZeroCtrl (clearMask (clearMask (clearMask (clearMask (clearMask z1 a2) a2) a2) a2) a2)
      (repeatPlusBlock a0 a1 a2 h02 h12 (2 * n) ++ [.toffoli a0 a1 a2 h02 h12, .h a2, .x a2]) = _
  rw [hcl2, hcl2, hcl2, hcl2, hcl2, hstep]

private theorem cancelAdjTAux_repeatPlusBlock5 {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) (tail : List (QGate m)) :
    ∀ k (acc : List (QGate m)),
      (∀ a' b' t' ha' hb', acc.head? ≠ some (.toffoli a' b' t' ha' hb')) →
      cancelAdjTAux acc (repeatPlusBlock a0 a1 a2 h02 h12 k ++ tail) =
        cancelAdjTAux ((repeatPlusBlock a0 a1 a2 h02 h12 k).reverse ++ acc) tail := by
  intro k; induction k with
  | zero => intro acc _; simp [repeatPlusBlock]
  | succ k ih =>
    intro acc hhd
    have hstep1 : cancelAdjTAux acc
        (.toffoli a0 a1 a2 h02 h12 :: .h a0 :: .toffoli a0 a1 a2 h02 h12 :: .h a1 ::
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

theorem cancelAdjT_coneZXWitnessFamily (n : Nat) :
    cancelAdjT (coneZXWitnessFamily n).gates = (coneZXWitnessFamily n).gates := by
  let a0 : Fin (n + 3) := ⟨0, by omega⟩
  let a1 : Fin (n + 3) := ⟨1, by omega⟩
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  have h02 : a0 ≠ a2 := fin3_ne' (by omega) (by omega) (by omega)
  have h12 : a1 ≠ a2 := fin3_ne' (by omega) (by omega) (by omega)
  unfold cancelAdjT coneZXWitnessFamily; dsimp only
  simp only [List.cons_append, List.nil_append, cancelAdjTAux]
  let preAcc : List (QGate (n + 3)) := [.h a2, .x a2, .h a2, .x a2, .h a2, .x a2, .h a1, .h a0]
  rw [cancelAdjTAux_repeatPlusBlock5 a0 a1 a2 h02 h12 _ (2 * n) preAcc (by intro _ _ _ _ _; simp [preAcc])]
  have hhd : ∀ a' b' t' ha' hb',
      ((repeatPlusBlock a0 a1 a2 h02 h12 (2 * n)).reverse ++ preAcc).head? ≠
      some (.toffoli a' b' t' ha' hb') := by
    cases hn : 2 * n with
    | zero => intro _ _ _ _ _; simp [repeatPlusBlock, preAcc]
    | succ k' =>
      obtain ⟨pre, hpre⟩ := repeatPlusBlock_last5 a0 a1 a2 h02 h12 k'
      rw [hpre, List.reverse_append]; intro _ _ _ _ _; simp
  generalize hacc : (repeatPlusBlock a0 a1 a2 h02 h12 (2 * n)).reverse ++ preAcc = acc at hhd ⊢
  cases acc with
  | nil => simp [preAcc] at hacc
  | cons g rest =>
    have hfin : cancelAdjTAux (g :: rest) [.toffoli a0 a1 a2 h02 h12, .h a2, .x a2] =
        (g :: rest).reverse ++ [.toffoli a0 a1 a2 h02 h12, .h a2, .x a2] := by
      cases g with
      | toffoli a' b' t' ha' hb' => exact absurd rfl (hhd a' b' t' ha' hb')
      | x _ | h _ | cnot _ _ _ => simp [cancelAdjTAux, sameQGate]
    rw [hfin, ← hacc]
    simp only [preAcc, List.reverse_append, List.reverse_reverse, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.append_assoc]; rfl

private theorem tryCancelCommAll_h_blocked5 {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) (w : Fin m) (hw : w = a0 ∨ w = a1 ∨ w = a2) (rest : List (QGate m)) :
    tryCancelCommAll (.h w) (.toffoli a0 a1 a2 h02 h12 :: rest) = none := by
  have hnc : gatesCommute (.toffoli a0 a1 a2 h02 h12) (.h w) = false := by
    rcases hw with rfl | rfl | rfl <;> simp [gatesCommute, gateTouches]
  simp [tryCancelCommAll, sameQGateAll, hnc]

private theorem tryCancelCommAll_toffoli_blocked5 {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) (w : Fin m) (hw : w = a0 ∨ w = a1 ∨ w = a2) (rest : List (QGate m)) :
    tryCancelCommAll (.toffoli a0 a1 a2 h02 h12) (.h w :: rest) = none := by
  have hnc : gatesCommute (.h w) (.toffoli a0 a1 a2 h02 h12) = false := by
    rcases hw with rfl | rfl | rfl <;> simp [gatesCommute, gateTouches]
  simp [tryCancelCommAll, sameQGateAll, hnc]

private theorem tryCancelComm_toffoli_blocked5 {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) (w : Fin m) (hw : w = a0 ∨ w = a1 ∨ w = a2) (rest : List (QGate m)) :
    tryCancelComm (.toffoli a0 a1 a2 h02 h12) (.h w :: rest) = none := by
  have hnc : gatesCommute (.h w) (.toffoli a0 a1 a2 h02 h12) = false := by
    rcases hw with rfl | rfl | rfl <;> simp [gatesCommute, gateTouches]
  simp [tryCancelComm, sameQGate, hnc]

private theorem tryCancelComm_h_none5 {m : Nat} (w : Fin m) (acc : List (QGate m)) :
    tryCancelComm (.h w) acc = none := by
  induction acc with
  | nil => rfl
  | cons g rest ih =>
    unfold tryCancelComm
    have hns : sameQGate g (.h w) = false := by cases g <;> rfl
    rw [hns]
    cases gatesCommute g (.h w) <;> simp [ih]

private theorem cancelCommutingAllAux_repeatPlusBlock5 {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) (tail : List (QGate m)) :
    ∀ k (w : Fin m) (_hw : w = a0 ∨ w = a1 ∨ w = a2) (rest : List (QGate m)),
      cancelCommutingAllAux (.h w :: rest) (repeatPlusBlock a0 a1 a2 h02 h12 k ++ tail) =
        cancelCommutingAllAux ((repeatPlusBlock a0 a1 a2 h02 h12 k).reverse ++ (.h w :: rest)) tail := by
  intro k; induction k with
  | zero => intro w _ rest; simp [repeatPlusBlock]
  | succ k ih =>
    intro w hw rest
    simp only [repeatPlusBlock, List.cons_append, List.nil_append, cancelCommutingAllAux,
      tryCancelCommAll_toffoli_blocked5 a0 a1 a2 h02 h12 w hw,
      tryCancelCommAll_h_blocked5 a0 a1 a2 h02 h12 a0 (Or.inl rfl),
      tryCancelCommAll_toffoli_blocked5 a0 a1 a2 h02 h12 a0 (Or.inl rfl),
      tryCancelCommAll_h_blocked5 a0 a1 a2 h02 h12 a1 (Or.inr (Or.inl rfl))]
    rw [ih a1 (Or.inr (Or.inl rfl))]
    simp

theorem cancelCommutingAll_coneZXWitnessFamily (n : Nat) :
    cancelCommutingAll (coneZXWitnessFamily n) = coneZXWitnessFamily n := by
  let a0 : Fin (n + 3) := ⟨0, by omega⟩
  let a1 : Fin (n + 3) := ⟨1, by omega⟩
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  have h02 : a0 ≠ a2 := fin3_ne' (by omega) (by omega) (by omega)
  have h12 : a1 ≠ a2 := fin3_ne' (by omega) (by omega) (by omega)
  have h01 : a0 ≠ a1 := fin3_ne' (by omega) (by omega) (by omega)
  unfold cancelCommutingAll cancelCommutingAllGates coneZXWitnessFamily
  congr 1; dsimp only
  let preAcc : List (QGate (n + 3)) := [.h a2, .x a2, .h a2, .x a2, .h a2, .x a2, .h a1, .h a0]
  have hInit : cancelCommutingAllAux []
      ([.h a0, .h a1, .x a2, .h a2, .x a2, .h a2, .x a2, .h a2] ++
        repeatPlusBlock a0 a1 a2 h02 h12 (2 * n) ++ [.toffoli a0 a1 a2 h02 h12, .h a2, .x a2]) =
      cancelCommutingAllAux preAcc
        (repeatPlusBlock a0 a1 a2 h02 h12 (2 * n) ++ [.toffoli a0 a1 a2 h02 h12, .h a2, .x a2]) := by
    simp [preAcc, cancelCommutingAllAux, tryCancelCommAll, sameQGateAll, gatesCommute, gateTouches,
      h01, h02, h12]
  change cancelCommutingAllAux []
      ([.h a0, .h a1, .x a2, .h a2, .x a2, .h a2, .x a2, .h a2] ++
        repeatPlusBlock a0 a1 a2 h02 h12 (2 * n) ++ [.toffoli a0 a1 a2 h02 h12, .h a2, .x a2]) = _
  rw [hInit]
  change cancelCommutingAllAux (.h a2 :: [.x a2, .h a2, .x a2, .h a2, .x a2, .h a1, .h a0]) _ = _
  rw [cancelCommutingAllAux_repeatPlusBlock5 a0 a1 a2 h02 h12 _ (2 * n) a2 (Or.inr (Or.inr rfl))]
  have hpre : ∃ w rest, (repeatPlusBlock a0 a1 a2 h02 h12 (2 * n)).reverse ++ preAcc = .h w :: rest ∧
      (w = a0 ∨ w = a1 ∨ w = a2) := by
    cases hn : 2 * n with
    | zero => exact ⟨a2, [.x a2, .h a2, .x a2, .h a2, .x a2, .h a1, .h a0], by simp [repeatPlusBlock, preAcc], Or.inr (Or.inr rfl)⟩
    | succ k' =>
      obtain ⟨pre, hpre⟩ := repeatPlusBlock_last5 a0 a1 a2 h02 h12 k'
      exact ⟨a1, pre.reverse ++ preAcc, by rw [hpre, List.reverse_append]; simp, Or.inr (Or.inl rfl)⟩
  obtain ⟨w, rest, hacc, hw⟩ := hpre
  change cancelCommutingAllAux ((repeatPlusBlock a0 a1 a2 h02 h12 (2 * n)).reverse ++ preAcc) _ = _
  rw [hacc]
  have hxNone : tryCancelCommAll (.x a2) (.h a2 :: .toffoli a0 a1 a2 h02 h12 :: .h w :: rest) = none := by
    simp [tryCancelCommAll, sameQGateAll, gatesCommute, gateTouches]
  simp only [cancelCommutingAllAux,
    tryCancelCommAll_toffoli_blocked5 a0 a1 a2 h02 h12 w hw,
    tryCancelCommAll_h_blocked5 a0 a1 a2 h02 h12 a2 (Or.inr (Or.inr rfl)),
    hxNone]
  have hfin : (QGate.x a2 :: QGate.h a2 :: QGate.toffoli a0 a1 a2 h02 h12 :: QGate.h w :: rest).reverse =
      (QGate.h w :: rest).reverse ++ [.toffoli a0 a1 a2 h02 h12, .h a2, .x a2] := by simp
  rw [hfin, ← hacc]
  simp only [preAcc, List.reverse_append, List.reverse_reverse, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.append_assoc]; rfl

private theorem cancelCommutingAux_repeatPlusBlock5 {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) (tail : List (QGate m)) :
    ∀ k (w : Fin m) (_hw : w = a0 ∨ w = a1 ∨ w = a2) (rest : List (QGate m)),
      cancelCommutingAux (.h w :: rest) (repeatPlusBlock a0 a1 a2 h02 h12 k ++ tail) =
        cancelCommutingAux ((repeatPlusBlock a0 a1 a2 h02 h12 k).reverse ++ (.h w :: rest)) tail := by
  intro k; induction k with
  | zero => intro w _ rest; simp [repeatPlusBlock]
  | succ k ih =>
    intro w hw rest
    simp only [repeatPlusBlock, List.cons_append, List.nil_append, cancelCommutingAux,
      tryCancelComm_toffoli_blocked5 a0 a1 a2 h02 h12 w hw,
      tryCancelComm_h_none5,
      tryCancelComm_toffoli_blocked5 a0 a1 a2 h02 h12 a0 (Or.inl rfl)]
    rw [ih a1 (Or.inr (Or.inl rfl))]
    simp

theorem cancelCommuting_coneZXWitnessFamily (n : Nat) :
    cancelCommuting (coneZXWitnessFamily n) = coneZXWitnessFamily n := by
  let a0 : Fin (n + 3) := ⟨0, by omega⟩
  let a1 : Fin (n + 3) := ⟨1, by omega⟩
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  have h02 : a0 ≠ a2 := fin3_ne' (by omega) (by omega) (by omega)
  have h12 : a1 ≠ a2 := fin3_ne' (by omega) (by omega) (by omega)
  have h01 : a0 ≠ a1 := fin3_ne' (by omega) (by omega) (by omega)
  unfold cancelCommuting cancelCommutingGates coneZXWitnessFamily
  congr 1; dsimp only
  let preAcc : List (QGate (n + 3)) := [.h a2, .x a2, .h a2, .x a2, .h a2, .x a2, .h a1, .h a0]
  have hInit : cancelCommutingAux []
      ([.h a0, .h a1, .x a2, .h a2, .x a2, .h a2, .x a2, .h a2] ++
        repeatPlusBlock a0 a1 a2 h02 h12 (2 * n) ++ [.toffoli a0 a1 a2 h02 h12, .h a2, .x a2]) =
      cancelCommutingAux preAcc
        (repeatPlusBlock a0 a1 a2 h02 h12 (2 * n) ++ [.toffoli a0 a1 a2 h02 h12, .h a2, .x a2]) := by
    simp [preAcc, cancelCommutingAux, tryCancelComm, sameQGate, gatesCommute, gateTouches,
      h02, h12]
  change cancelCommutingAux []
      ([.h a0, .h a1, .x a2, .h a2, .x a2, .h a2, .x a2, .h a2] ++
        repeatPlusBlock a0 a1 a2 h02 h12 (2 * n) ++ [.toffoli a0 a1 a2 h02 h12, .h a2, .x a2]) = _
  rw [hInit]
  change cancelCommutingAux (.h a2 :: [.x a2, .h a2, .x a2, .h a2, .x a2, .h a1, .h a0]) _ = _
  rw [cancelCommutingAux_repeatPlusBlock5 a0 a1 a2 h02 h12 _ (2 * n) a2 (Or.inr (Or.inr rfl))]
  have hpre : ∃ w rest, (repeatPlusBlock a0 a1 a2 h02 h12 (2 * n)).reverse ++ preAcc = .h w :: rest ∧
      (w = a0 ∨ w = a1 ∨ w = a2) := by
    cases hn : 2 * n with
    | zero => exact ⟨a2, [.x a2, .h a2, .x a2, .h a2, .x a2, .h a1, .h a0], by simp [repeatPlusBlock, preAcc], Or.inr (Or.inr rfl)⟩
    | succ k' =>
      obtain ⟨pre, hpre⟩ := repeatPlusBlock_last5 a0 a1 a2 h02 h12 k'
      exact ⟨a1, pre.reverse ++ preAcc, by rw [hpre, List.reverse_append]; simp, Or.inr (Or.inl rfl)⟩
  obtain ⟨w, rest, hacc, hw⟩ := hpre
  change cancelCommutingAux ((repeatPlusBlock a0 a1 a2 h02 h12 (2 * n)).reverse ++ preAcc) _ = _
  rw [hacc]
  have hxNone : tryCancelComm (.x a2) (.h a2 :: .toffoli a0 a1 a2 h02 h12 :: .h w :: rest) = none := by
    simp [tryCancelComm, sameQGate, gatesCommute, gateTouches]
  simp only [cancelCommutingAux,
    tryCancelComm_toffoli_blocked5 a0 a1 a2 h02 h12 w hw,
    tryCancelComm_h_none5,
    hxNone]
  have hfin : (QGate.x a2 :: QGate.h a2 :: QGate.toffoli a0 a1 a2 h02 h12 :: QGate.h w :: rest).reverse =
      (QGate.h w :: rest).reverse ++ [.toffoli a0 a1 a2 h02 h12, .h a2, .x a2] := by simp
  rw [hfin, ← hacc]
  simp only [preAcc, List.reverse_append, List.reverse_reverse, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.append_assoc]; rfl

private theorem elimHCNOTH_repeatPlusBlock5 {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) :
    ∀ k, elimHCNOTH (repeatPlusBlock a0 a1 a2 h02 h12 k ++
      [.toffoli a0 a1 a2 h02 h12, .h a2, .x a2]) =
      repeatPlusBlock a0 a1 a2 h02 h12 k ++ [.toffoli a0 a1 a2 h02 h12, .h a2, .x a2] := by
  intro k; induction k with
  | zero => simp [repeatPlusBlock, elimHCNOTH]
  | succ k ih =>
    cases k with
    | zero => simp [repeatPlusBlock, elimHCNOTH, matchHCNOTH]
    | succ j =>
      simp only [repeatPlusBlock, List.cons_append, List.nil_append] at ih ⊢
      simp only [elimHCNOTH, matchHCNOTH]
      exact congrArg _ (congrArg _ (congrArg _ (congrArg _ ih)))

private theorem slideCancelHOut_repeatPlusBlock5 {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) :
    ∀ k, slideCancelHOut a2 (repeatPlusBlock a0 a1 a2 h02 h12 k ++
      [.toffoli a0 a1 a2 h02 h12, .h a2, .x a2]) =
      repeatPlusBlock a0 a1 a2 h02 h12 k ++ [.toffoli a0 a1 a2 h02 h12, .h a2, .x a2] := by
  intro k; induction k with
  | zero =>
    simp only [repeatPlusBlock, List.nil_append]
    rw [slideCancelHOut]; congr 1
    rw [slideCancelHOut]
    have hs : splitFirstTouching a2 [.x a2] = some ([], .x a2, []) := by simp [splitFirstTouching, touchesGate]
    rw [hs]; dsimp only; congr 1; rw [slideCancelHOut]; congr 1; rw [slideCancelHOut]
  | succ k ih =>
    simp only [repeatPlusBlock, List.cons_append, List.nil_append]
    rw [slideCancelHOut]; congr 1
    rw [slideCancelHOut]
    have hs0 : splitFirstTouching a0 (.toffoli a0 a1 a2 h02 h12 :: .h a1 ::
        (repeatPlusBlock a0 a1 a2 h02 h12 k ++ [.toffoli a0 a1 a2 h02 h12, .h a2, .x a2])) =
        some ([], .toffoli a0 a1 a2 h02 h12, .h a1 ::
          (repeatPlusBlock a0 a1 a2 h02 h12 k ++ [.toffoli a0 a1 a2 h02 h12, .h a2, .x a2])) := by
      simp [splitFirstTouching, touchesGate]
    rw [hs0]; dsimp only; congr 1
    rw [slideCancelHOut]; congr 1
    rw [slideCancelHOut]
    have hs1 : ∃ suf, splitFirstTouching a1
        (repeatPlusBlock a0 a1 a2 h02 h12 k ++ [.toffoli a0 a1 a2 h02 h12, .h a2, .x a2]) =
        some ([], .toffoli a0 a1 a2 h02 h12, suf) := by
      cases k with
      | zero => exact ⟨[.h a2, .x a2], by simp [repeatPlusBlock, splitFirstTouching, touchesGate]⟩
      | succ j => exact ⟨.h a0 :: .toffoli a0 a1 a2 h02 h12 :: .h a1 ::
          (repeatPlusBlock a0 a1 a2 h02 h12 j ++ [.toffoli a0 a1 a2 h02 h12, .h a2, .x a2]),
          by simp [repeatPlusBlock, splitFirstTouching, touchesGate]⟩
    obtain ⟨suf, hs1⟩ := hs1
    rw [hs1]; dsimp only; exact congrArg _ ih

theorem reduceH_coneZXWitnessFamily (n : Nat) :
    reduceH (coneZXWitnessFamily n) = coneZXWitnessFamily n := by
  let a0 : Fin (n + 3) := ⟨0, by omega⟩
  let a1 : Fin (n + 3) := ⟨1, by omega⟩
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  have h02 : a0 ≠ a2 := fin3_ne' (by omega) (by omega) (by omega)
  have h12 : a1 ≠ a2 := fin3_ne' (by omega) (by omega) (by omega)
  have h01 : a0 ≠ a1 := fin3_ne' (by omega) (by omega) (by omega)
  unfold reduceH coneZXWitnessFamily
  congr 1; dsimp only
  let tail := repeatPlusBlock a0 a1 a2 h02 h12 (2 * n) ++ [.toffoli a0 a1 a2 h02 h12, .h a2, .x a2]
  have helim : elimHCNOTH ([.h a0, .h a1, .x a2, .h a2, .x a2, .h a2, .x a2, .h a2] ++ tail) =
      [.h a0, .h a1, .x a2, .h a2, .x a2, .h a2, .x a2, .h a2] ++ tail := by
    simp only [List.cons_append, List.nil_append]
    have ht := elimHCNOTH_repeatPlusBlock5 a0 a1 a2 h02 h12 (2 * n)
    cases hn : 2 * n with
    | zero => simp [tail, hn, repeatPlusBlock, elimHCNOTH, matchHCNOTH]
    | succ k' =>
      rw [hn] at ht
      simp only [tail, hn, repeatPlusBlock, List.cons_append, List.nil_append] at ht ⊢
      simp only [elimHCNOTH, matchHCNOTH]
      exact congrArg _ (congrArg _ (congrArg _ (congrArg _ (congrArg _ (congrArg _ (congrArg _ (congrArg _ ht)))))))
  have hfirst : ∀ w : Fin (n + 3), (w = a0 ∨ w = a1 ∨ w = a2) →
      ∃ suf, splitFirstTouching w tail = some ([], .toffoli a0 a1 a2 h02 h12, suf) := by
    intro w hw
    have ht : touchesGate (.toffoli a0 a1 a2 h02 h12) w = true := by rcases hw with rfl | rfl | rfl <;> simp [touchesGate]
    dsimp [tail]; cases 2 * n with
    | zero => exact ⟨[.h a2, .x a2], by simp [repeatPlusBlock, splitFirstTouching, ht]⟩
    | succ k' => exact ⟨.h a0 :: .toffoli a0 a1 a2 h02 h12 :: .h a1 ::
        (repeatPlusBlock a0 a1 a2 h02 h12 k' ++ [.toffoli a0 a1 a2 h02 h12, .h a2, .x a2]),
        by simp [repeatPlusBlock, splitFirstTouching, ht]⟩
  obtain ⟨suf0, hf0⟩ := hfirst a0 (Or.inl rfl)
  obtain ⟨suf1, hf1⟩ := hfirst a1 (Or.inr (Or.inl rfl))
  obtain ⟨suf2, hf2⟩ := hfirst a2 (Or.inr (Or.inr rfl))
  have hslide : slideCancelHOut a2 ([.h a0, .h a1, .x a2, .h a2, .x a2, .h a2, .x a2, .h a2] ++ tail) =
      [.h a0, .h a1, .x a2, .h a2, .x a2, .h a2, .x a2, .h a2] ++ tail := by
    simp only [List.cons_append, List.nil_append]
    rw [slideCancelHOut]
    have hs0 : splitFirstTouching a0 (.h a1 :: .x a2 :: .h a2 :: .x a2 :: .h a2 :: .x a2 :: .h a2 :: tail) =
        some ([.h a1, .x a2, .h a2, .x a2, .h a2, .x a2, .h a2], .toffoli a0 a1 a2 h02 h12, suf0) := by
      simp [splitFirstTouching, touchesGate, h01.symm, h02.symm, hf0]
    rw [hs0]; dsimp only; congr 1
    rw [slideCancelHOut]
    have hs1 : splitFirstTouching a1 (.x a2 :: .h a2 :: .x a2 :: .h a2 :: .x a2 :: .h a2 :: tail) =
        some ([.x a2, .h a2, .x a2, .h a2, .x a2, .h a2], .toffoli a0 a1 a2 h02 h12, suf1) := by
      simp [splitFirstTouching, touchesGate, h12.symm, hf1]
    rw [hs1]; dsimp only; congr 1
    rw [slideCancelHOut]; congr 1
    rw [slideCancelHOut]
    have hX : splitFirstTouching a2 (.x a2 :: .h a2 :: .x a2 :: .h a2 :: tail) =
        some ([], .x a2, .h a2 :: .x a2 :: .h a2 :: tail) := by simp [splitFirstTouching, touchesGate]
    rw [hX]; dsimp only; congr 1
    rw [slideCancelHOut]; congr 1
    rw [slideCancelHOut]
    have hX2 : splitFirstTouching a2 (.x a2 :: .h a2 :: tail) = some ([], .x a2, .h a2 :: tail) := by
      simp [splitFirstTouching, touchesGate]
    rw [hX2]; dsimp only; congr 1
    rw [slideCancelHOut]; congr 1
    rw [slideCancelHOut]; rw [hf2]; dsimp only; congr 1
    exact slideCancelHOut_repeatPlusBlock5 a0 a1 a2 h02 h12 (2 * n)
  have hstrip : stripTrailing a2 ([.h a0, .h a1, .x a2, .h a2, .x a2, .h a2, .x a2, .h a2] ++ tail) =
      [.h a0, .h a1, .x a2, .h a2, .x a2, .h a2, .x a2, .h a2] ++ tail := by
    unfold stripTrailing; dsimp [tail]
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append, List.append_assoc, dropLeadingNe, QGate.target, beq_self_eq_true, ↓reduceIte,
      List.reverse_reverse]
  change stripTrailing a2 (slideCancelHOut a2 (elimHCNOTH _)) = _
  rw [show ([.h a0, .h a1, .x a2, .h a2, .x a2, .h a2, .x a2, .h a2] ++
      repeatPlusBlock a0 a1 a2 h02 h12 (2 * n) ++ [.toffoli a0 a1 a2 h02 h12, .h a2, .x a2]) =
      [.h a0, .h a1, .x a2, .h a2, .x a2, .h a2, .x a2, .h a2] ++ tail by simp [tail]]
  rw [helim, hslide, hstrip]

private theorem pruneBackwardConeAux_all_live5 {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) (tail : List (QGate m)) (live : Fin m → Bool)
    (hTail : pruneBackwardConeAux tail (fun q => decide (q = a2)) = (tail, live))
    (hl0 : live a0 = true) (hl1 : live a1 = true) (hl2 : live a2 = true) :
    ∀ k, pruneBackwardConeAux (repeatPlusBlock a0 a1 a2 h02 h12 k ++ tail) (fun q => decide (q = a2)) =
      (repeatPlusBlock a0 a1 a2 h02 h12 k ++ tail, live) := by
  have hadd0 : addTouched (.h a0) live = live := by funext w; unfold addTouched; by_cases h : w = a0 <;> simp [h, gateTouches, hl0]
  have hadd1 : addTouched (.h a1) live = live := by funext w; unfold addTouched; by_cases h : w = a1 <;> simp [h, gateTouches, hl1]
  have haddT : addTouched (.toffoli a0 a1 a2 h02 h12) live = live := by
    funext w; unfold addTouched
    by_cases h0 : w = a0; · subst h0; simp [gateTouches, hl0]
    by_cases h1 : w = a1; · subst h1; simp [gateTouches, hl1]
    by_cases h2 : w = a2; · subst h2; simp [gateTouches, hl2]
    simp [gateTouches, h0, h1, h2]
  intro k; induction k with
  | zero => exact hTail
  | succ k ih =>
    simp only [repeatPlusBlock, List.cons_append, List.nil_append, pruneBackwardConeAux, ih]
    simp only [gateTouchesLive, hl0, hl1, hl2, Bool.or_self, ↓reduceIte, hadd0, hadd1, haddT]

theorem pruneBackwardCone_coneZXWitnessFamily (n : Nat) :
    pruneBackwardCone (coneZXWitnessFamily n) = coneZXWitnessFamily n := by
  let a0 : Fin (n + 3) := ⟨0, by omega⟩
  let a1 : Fin (n + 3) := ⟨1, by omega⟩
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  have h02 : a0 ≠ a2 := fin3_ne' (by omega) (by omega) (by omega)
  have h12 : a1 ≠ a2 := fin3_ne' (by omega) (by omega) (by omega)
  unfold pruneBackwardCone pruneBackwardConeGates coneZXWitnessFamily
  congr 1; dsimp only
  let live0 : Fin (n + 3) → Bool := fun q => decide (q = a2)
  have haddX0 : addTouched (.x a2) live0 = live0 := by funext w; unfold addTouched live0; by_cases h : w = a2 <;> simp [h, gateTouches]
  have haddH0 : addTouched (.h a2) live0 = live0 := by funext w; unfold addTouched live0; by_cases h : w = a2 <;> simp [h, gateTouches]
  let live3 := addTouched (.toffoli a0 a1 a2 h02 h12) live0
  have hTail : pruneBackwardConeAux [.toffoli a0 a1 a2 h02 h12, .h a2, .x a2] live0 =
      ([.toffoli a0 a1 a2 h02 h12, .h a2, .x a2], live3) := by
    simp [pruneBackwardConeAux, gateTouchesLive, live0, haddX0, haddH0, live3]
  have hl0 : live3 a0 = true := by simp [live3, addTouched, gateTouches]
  have hl1 : live3 a1 = true := by simp [live3, addTouched, gateTouches]
  have hl2 : live3 a2 = true := by simp [live3, addTouched, gateTouches]
  have hadd0 : addTouched (.h a0) live3 = live3 := by funext w; unfold addTouched; by_cases h : w = a0 <;> simp [h, gateTouches, hl0]
  have hadd1 : addTouched (.h a1) live3 = live3 := by funext w; unfold addTouched; by_cases h : w = a1 <;> simp [h, gateTouches, hl1]
  have hadd2H : addTouched (.h a2) live3 = live3 := by funext w; unfold addTouched; by_cases h : w = a2 <;> simp [h, gateTouches, hl2]
  have hadd2X : addTouched (.x a2) live3 = live3 := by funext w; unfold addTouched; by_cases h : w = a2 <;> simp [h, gateTouches, hl2]
  have hBlock := pruneBackwardConeAux_all_live5 a0 a1 a2 h02 h12
    [.toffoli a0 a1 a2 h02 h12, .h a2, .x a2] live3 hTail hl0 hl1 hl2 (2 * n)
  have hAll : pruneBackwardConeAux ([.h a0, .h a1, .x a2, .h a2, .x a2, .h a2, .x a2, .h a2] ++
      repeatPlusBlock a0 a1 a2 h02 h12 (2 * n) ++ [.toffoli a0 a1 a2 h02 h12, .h a2, .x a2]) live0 =
      ([.h a0, .h a1, .x a2, .h a2, .x a2, .h a2, .x a2, .h a2] ++
      repeatPlusBlock a0 a1 a2 h02 h12 (2 * n) ++ [.toffoli a0 a1 a2 h02 h12, .h a2, .x a2], live3) := by
    simp only [List.cons_append, List.nil_append]
    rw [pruneBackwardConeAux, pruneBackwardConeAux, pruneBackwardConeAux, pruneBackwardConeAux,
        pruneBackwardConeAux, pruneBackwardConeAux, pruneBackwardConeAux, pruneBackwardConeAux, hBlock]
    simp only [gateTouchesLive, hl0, hl1, hl2, ↓reduceIte, hadd0, hadd1, hadd2H, hadd2X]
  exact congrArg Prod.fst hAll

private theorem propPlusGates_repeatPlusBlock_unk {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) (tail : List (QGate m)) :
    ∀ k (s : Fin m → WireState4), s a0 = .unknown → s a1 = .unknown → s a2 = .unknown →
      propPlusGates s (repeatPlusBlock a0 a1 a2 h02 h12 k ++ tail) =
        repeatPlusBlock a0 a1 a2 h02 h12 k ++ propPlusGates s tail := by
  intro k; induction k with
  | zero => intro s _ _ _; rfl
  | succ k ih =>
    intro s h0 h1 h2
    have hdu0 : dirtyState4 s a0 = s := by funext w; unfold dirtyState4 updState4; by_cases h : w = a0 <;> simp [h, h0]
    have hdu1 : dirtyState4 s a1 = s := by funext w; unfold dirtyState4 updState4; by_cases h : w = a1 <;> simp [h, h1]
    have hdu2 : dirtyState4 s a2 = s := by funext w; unfold dirtyState4 updState4; by_cases h : w = a2 <;> simp [h, h2]
    have hhu0 : hadState4 s a0 = s := by funext w; unfold hadState4 updState4; by_cases h : w = a0 <;> simp [h, h0, WireState4.had]
    have hhu1 : hadState4 s a1 = s := by funext w; unfold hadState4 updState4; by_cases h : w = a1 <;> simp [h, h1, WireState4.had]
    simp only [repeatPlusBlock, List.cons_append, List.nil_append, propPlusGates, h0, h1, h2, hdu0, hdu1, hdu2, hhu0, hhu1]
    rw [ih s h0 h1 h2]

theorem propPlus_coneZXWitnessFamily (n : Nat) :
    propPlus (coneZXWitnessFamily n) = coneZXWitnessFamily n := by
  let a0 : Fin (n + 3) := ⟨0, by omega⟩
  let a1 : Fin (n + 3) := ⟨1, by omega⟩
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  have h02 : a0 ≠ a2 := fin3_ne' (by omega) (by omega) (by omega)
  have h12 : a1 ≠ a2 := fin3_ne' (by omega) (by omega) (by omega)
  have h01 : a0 ≠ a1 := fin3_ne' (by omega) (by omega) (by omega)
  unfold propPlus coneZXWitnessFamily
  congr 1; dsimp only
  simp only [List.cons_append, List.nil_append]
  let s0 := initMask4 n 3
  have ha0_0 : s0 a0 = .zero := by simp [s0, initMask4, a0]
  have ha1_0 : s0 a1 = .zero := by simp [s0, initMask4, a1]
  have ha2_0 : s0 a2 = .zero := by simp [s0, initMask4, a2]
  let s1 := hadState4 (flipState4 (hadState4 (hadState4 s0 a0) a1) a2) a2
  have hs1_0 : s1 a0 = .plus := by simp [s1, hadState4, flipState4, updState4, h02, h01, ha0_0, WireState4.had]
  have hs1_1 : s1 a1 = .plus := by simp [s1, hadState4, flipState4, updState4, h12, h01.symm, ha1_0, WireState4.had]
  have hs1_2 : s1 a2 = .unknown := by
    simp [s1, hadState4, flipState4, updState4, h02.symm, h12.symm, ha2_0, WireState4.flip, WireState4.had]
  have hfs2 : flipState4 s1 a2 = s1 := by funext w; unfold flipState4 updState4; by_cases h : w = a2 <;> simp [h, hs1_2, WireState4.flip]
  have hhs2 : hadState4 s1 a2 = s1 := by funext w; unfold hadState4 updState4; by_cases h : w = a2 <;> simp [h, hs1_2, WireState4.had]
  have hPre : propPlusGates s0
      (.h a0 :: .h a1 :: .x a2 :: .h a2 :: .x a2 :: .h a2 :: .x a2 :: .h a2 ::
        (repeatPlusBlock a0 a1 a2 h02 h12 (2 * n) ++ [.toffoli a0 a1 a2 h02 h12, .h a2, .x a2])) =
      .h a0 :: .h a1 :: .x a2 :: .h a2 :: .x a2 :: .h a2 :: .x a2 :: .h a2 ::
        propPlusGates s1 (repeatPlusBlock a0 a1 a2 h02 h12 (2 * n) ++ [.toffoli a0 a1 a2 h02 h12, .h a2, .x a2]) := by
    rw [propPlusGates, propPlusGates, propPlusGates]
    have hx1 : (hadState4 (hadState4 s0 a0) a1) a2 = .zero := by
      simp [hadState4, updState4, h02.symm, h12.symm, ha2_0]
    rw [hx1]; dsimp only
    rw [propPlusGates]
    change _ :: _ :: _ :: _ :: propPlusGates s1 _ = _
    rw [propPlusGates, hs1_2]; dsimp only; rw [hfs2]
    rw [propPlusGates, hhs2]
    rw [propPlusGates, hs1_2]; dsimp only; rw [hfs2]
    rw [propPlusGates, hhs2]
  rw [hPre]
  cases hn : 2 * n with
  | zero =>
    simp only [repeatPlusBlock, List.nil_append]
    let s2 := dirtyState4 (dirtyState4 (dirtyState4 s1 a0) a1) a2
    have hs2_2 : s2 a2 = .unknown := by simp [s2, dirtyState4, updState4]
    have hh2 : hadState4 s2 a2 = s2 := by funext w; unfold hadState4 updState4; by_cases h : w = a2 <;> simp [h, hs2_2, WireState4.had]
    have hT : propPlusGates s1 [.toffoli a0 a1 a2 h02 h12, .h a2, .x a2] =
        [.toffoli a0 a1 a2 h02 h12, .h a2, .x a2] := by
      rw [propPlusGates]; simp only [hs1_0, hs1_1, hs1_2]
      change _ :: propPlusGates s2 [.h a2, .x a2] = _
      rw [propPlusGates, hh2, propPlusGates, hs2_2]; simp [propPlusGates]
    rw [hT]
  | succ k' =>
    simp only [repeatPlusBlock, List.cons_append, List.nil_append]
    let s2 := dirtyState4 (dirtyState4 (dirtyState4 s1 a0) a1) a2
    let s2 := dirtyState4 (dirtyState4 (dirtyState4 s1 a0) a1) a2
    have hs2_0 : s2 a0 = .unknown := by simp [s2, dirtyState4, updState4, h02, h01]
    have hs2_1 : s2 a1 = .unknown := by simp [s2, dirtyState4, updState4, h12]
    have hs2_2 : s2 a2 = .unknown := by simp [s2, dirtyState4, updState4]
    have hdu0 : dirtyState4 s2 a0 = s2 := by funext w; unfold dirtyState4 updState4; by_cases h : w = a0 <;> simp [h, hs2_0]
    have hdu1 : dirtyState4 s2 a1 = s2 := by funext w; unfold dirtyState4 updState4; by_cases h : w = a1 <;> simp [h, hs2_1]
    have hdu2 : dirtyState4 s2 a2 = s2 := by funext w; unfold dirtyState4 updState4; by_cases h : w = a2 <;> simp [h, hs2_2]
    have hhu0 : hadState4 s2 a0 = s2 := by funext w; unfold hadState4 updState4; by_cases h : w = a0 <;> simp [h, hs2_0, WireState4.had]
    have hhu1 : hadState4 s2 a1 = s2 := by funext w; unfold hadState4 updState4; by_cases h : w = a1 <;> simp [h, hs2_1, WireState4.had]
    have hhu2 : hadState4 s2 a2 = s2 := by funext w; unfold hadState4 updState4; by_cases h : w = a2 <;> simp [h, hs2_2, WireState4.had]
    have hTail : propPlusGates s1 (.toffoli a0 a1 a2 h02 h12 :: .h a0 :: .toffoli a0 a1 a2 h02 h12 :: .h a1 ::
        (repeatPlusBlock a0 a1 a2 h02 h12 k' ++ [.toffoli a0 a1 a2 h02 h12, .h a2, .x a2])) =
        .toffoli a0 a1 a2 h02 h12 :: .h a0 :: .toffoli a0 a1 a2 h02 h12 :: .h a1 ::
        (repeatPlusBlock a0 a1 a2 h02 h12 k' ++ [.toffoli a0 a1 a2 h02 h12, .h a2, .x a2]) := by
      rw [propPlusGates]; simp only [hs1_0, hs1_1, hs1_2]
      change _ :: propPlusGates s2 _ = _
      simp only [propPlusGates, hs2_0, hs2_1, hs2_2, hdu0, hdu1, hdu2, hhu0, hhu1]
      rw [propPlusGates_repeatPlusBlock_unk a0 a1 a2 h02 h12 _ k' s2 hs2_0 hs2_1 hs2_2]
      simp [propPlusGates, hs2_0, hs2_1, hs2_2, hdu0, hdu1, hdu2, hhu2]
    rw [hTail]

theorem normalizeConeH_coneZXWitnessFamily (n : Nat) :
    normalizeConeH (coneZXWitnessFamily n) = coneZXWitnessFamily n := by
  unfold normalizeConeH
  rw [reduceH_coneZXWitnessFamily, pruneBackwardCone_coneZXWitnessFamily]

theorem normalizeConeHT_coneZXWitnessFamily (n : Nat) :
    normalizeConeHT (coneZXWitnessFamily n) = coneZXWitnessFamily n := by
  unfold normalizeConeHT reduceHT
  have h1 : ({ ancillas := (coneZXWitnessFamily n).ancillas
               gates := cancelAdjT (elimZeroCtrl (initZeroMask n (coneZXWitnessFamily n).ancillas)
                 (coneZXWitnessFamily n).gates)
               output := (coneZXWitnessFamily n).output } : QuantumCircuit n) = coneZXWitnessFamily n := by
    have he := elimZeroCtrl_coneZXWitnessFamily n
    have hc := cancelAdjT_coneZXWitnessFamily n
    change ({ ancillas := 3,
              gates := cancelAdjT (elimZeroCtrl (initZeroMask n 3) (coneZXWitnessFamily n).gates),
              output := ⟨2, by omega⟩ } : QuantumCircuit n) =
           { ancillas := 3, gates := (coneZXWitnessFamily n).gates, output := ⟨2, by omega⟩ }
    congr 1; rw [he]; exact hc
  rw [h1, reduceH_coneZXWitnessFamily, pruneBackwardCone_coneZXWitnessFamily]

theorem normalizeConeBasisHT_coneZXWitnessFamily (n : Nat) :
    normalizeConeBasisHT (coneZXWitnessFamily n) = coneZXWitnessFamily n := by
  unfold normalizeConeBasisHT reduceBasisHT
  have hpb : (propBasis (coneZXWitnessFamily n)).gates = (coneZXWitnessFamily n).gates := by
    have h := propBasis_coneZXWitnessFamily n
    exact eq_of_heq (by
      have haux : ∀ (c1 c2 : QuantumCircuit n), c1 = c2 → c1.gates ≍ c2.gates := by
        intro c1 c2 heq; subst heq; exact HEq.rfl
      exact haux _ _ h)
  have h1 : ({ ancillas := (coneZXWitnessFamily n).ancillas
               gates := cancelAdjT (propBasis (coneZXWitnessFamily n)).gates
               output := (coneZXWitnessFamily n).output } : QuantumCircuit n) = coneZXWitnessFamily n := by
    change ({ ancillas := 3,
              gates := cancelAdjT (propBasis (coneZXWitnessFamily n)).gates,
              output := ⟨2, by omega⟩ } : QuantumCircuit n) =
           { ancillas := 3, gates := (coneZXWitnessFamily n).gates, output := ⟨2, by omega⟩ }
    congr 1; rw [hpb]; exact cancelAdjT_coneZXWitnessFamily n
  rw [h1, reduceH_coneZXWitnessFamily, pruneBackwardCone_coneZXWitnessFamily]

theorem normalizeConeCommute_coneZXWitnessFamily (n : Nat) :
    normalizeConeCommute (coneZXWitnessFamily n) = coneZXWitnessFamily n := by
  unfold normalizeConeCommute reduceCommuteBasisHT
  rw [propBasis_coneZXWitnessFamily, cancelCommuting_coneZXWitnessFamily,
      reduceH_coneZXWitnessFamily, pruneBackwardCone_coneZXWitnessFamily]

theorem normalizeConeCascade_coneZXWitnessFamily (n : Nat) :
    normalizeConeCascade (coneZXWitnessFamily n) = coneZXWitnessFamily n := by
  unfold normalizeConeCascade reduceCascade
  rw [propBasis_coneZXWitnessFamily, cancelCommutingAll_coneZXWitnessFamily,
      propBasis_coneZXWitnessFamily, cancelCommutingAll_coneZXWitnessFamily,
      reduceH_coneZXWitnessFamily, pruneBackwardCone_coneZXWitnessFamily]

theorem normalizeConePlus_coneZXWitnessFamily (n : Nat) :
    normalizeConePlus (coneZXWitnessFamily n) = coneZXWitnessFamily n := by
  unfold normalizeConePlus reducePlusCascade
  rw [propPlus_coneZXWitnessFamily, cancelCommutingAll_coneZXWitnessFamily,
      propPlus_coneZXWitnessFamily, cancelCommutingAll_coneZXWitnessFamily,
      reduceH_coneZXWitnessFamily, pruneBackwardCone_coneZXWitnessFamily]

/-! ### Complete Collapse of `coneZXWitnessFamily` to `[.x a2]` under `normalizeConeZX` -/

private theorem propZXGates_repeatPlusBlock_drop {m : Nat} (a0 a1 a2 : Fin m)
    (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) (tail : List (QGate m)) :
    ∀ k (s : Fin m → WireState5), s a2 = .plus →
      ∃ s', s' a2 = .plus ∧
        propZXGates s (repeatPlusBlock a0 a1 a2 h02 h12 k ++ tail) =
          repeatH01 a0 a1 k ++ propZXGates s' tail := by
  have hDropT : ∀ (s : Fin m → WireState5) (rest : List (QGate m)), s a2 = .plus →
      propZXGates s (.toffoli a0 a1 a2 h02 h12 :: rest) = propZXGates s rest := by
    intro s rest h2
    rw [propZXGates]
    cases ha : s a0 <;> cases hb : s a1 <;> simp [h2]
  intro k; induction k with
  | zero => intro s h2; exact ⟨s, h2, rfl⟩
  | succ k ih =>
    intro s h2
    simp only [repeatPlusBlock, repeatH01, List.cons_append, List.nil_append]
    rw [hDropT s _ h2, propZXGates]
    have h2' : (hadState5 s a0) a2 = .plus := by simp [hadState5, updState5, h02.symm, h2]
    rw [hDropT _ _ h2']
    rw [propZXGates]
    have h2'' : (hadState5 (hadState5 s a0) a1) a2 = .plus := by
      simp only [hadState5, updState5, h12.symm, ↓reduceIte]; exact h2'
    obtain ⟨s', hs2', heq⟩ := ih (hadState5 (hadState5 s a0) a1) h2''
    exact ⟨s', hs2', by rw [heq]⟩

theorem propZX_coneZXWitnessFamily (n : Nat) :
    propZX (coneZXWitnessFamily n) =
      { ancillas := 3
        gates := [.h ⟨0, by omega⟩, .h ⟨1, by omega⟩, .x ⟨2, by omega⟩, .h ⟨2, by omega⟩,
                  .h ⟨2, by omega⟩, .x ⟨2, by omega⟩, .h ⟨2, by omega⟩] ++
                 repeatH01 ⟨0, by omega⟩ ⟨1, by omega⟩ (2 * n) ++
                 [.h ⟨2, by omega⟩, .x ⟨2, by omega⟩]
        output := ⟨2, by omega⟩ } := by
  let a0 : Fin (n + 3) := ⟨0, by omega⟩
  let a1 : Fin (n + 3) := ⟨1, by omega⟩
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  have h02 : a0 ≠ a2 := fin3_ne' (by omega) (by omega) (by omega)
  have h12 : a1 ≠ a2 := fin3_ne' (by omega) (by omega) (by omega)
  unfold propZX coneZXWitnessFamily
  congr 1; dsimp only
  simp only [List.cons_append, List.nil_append]
  let s0 := initMask5 n 3
  have ha2_0 : s0 a2 = .zero := by simp [s0, initMask5, a2]
  let sA := hadState5 (hadState5 s0 a0) a1
  have hsA2 : sA a2 = .zero := by simp [sA, hadState5, updState5, h02.symm, h12.symm, ha2_0]
  let sB := flipState5 sA a2
  have hsB2 : sB a2 = .one := by simp [sB, flipState5, updState5, hsA2, WireState5.flip]
  let sC := hadState5 sB a2
  have hsC2 : sC a2 = .minus := by simp [sC, hadState5, updState5, hsB2, WireState5.had]
  let sD := hadState5 sC a2
  have hsD2 : sD a2 = .one := by simp [sD, hadState5, updState5, hsC2, WireState5.had]
  let sE := flipState5 sD a2
  have hsE2 : sE a2 = .zero := by simp [sE, flipState5, updState5, hsD2, WireState5.flip]
  let sF := hadState5 sE a2
  have hsF2 : sF a2 = .plus := by simp [sF, hadState5, updState5, hsE2, WireState5.had]
  rw [propZXGates, propZXGates]
  change _ :: _ :: propZXGates sA _ = _
  rw [propZXGates, hsA2]; dsimp only
  change _ :: _ :: _ :: propZXGates sB _ = _
  rw [propZXGates]
  change _ :: _ :: _ :: _ :: propZXGates sC _ = _
  rw [propZXGates, hsC2]; dsimp only
  rw [propZXGates]
  change _ :: _ :: _ :: _ :: _ :: propZXGates sD _ = _
  rw [propZXGates, hsD2]; dsimp only
  change _ :: _ :: _ :: _ :: _ :: _ :: propZXGates sE _ = _
  rw [propZXGates]
  change _ :: _ :: _ :: _ :: _ :: _ :: _ :: propZXGates sF _ = _
  obtain ⟨s', hs'2, hBlock⟩ := propZXGates_repeatPlusBlock_drop a0 a1 a2 h02 h12
    [.toffoli a0 a1 a2 h02 h12, .h a2, .x a2] (2 * n) sF hsF2
  rw [hBlock]
  have hTail : propZXGates s' [.toffoli a0 a1 a2 h02 h12, .h a2, .x a2] = [.h a2, .x a2] := by
    have hDropT : propZXGates s' [.toffoli a0 a1 a2 h02 h12, .h a2, .x a2] = propZXGates s' [.h a2, .x a2] := by
      generalize ([.h a2, .x a2] : List (QGate (n + 3))) = gs
      rw [propZXGates, hs'2]; cases s' a0 <;> cases s' a1 <;> rfl
    rw [hDropT, propZXGates]
    have h0' : (hadState5 s' a2) a2 = .zero := by simp [hadState5, updState5, hs'2, WireState5.had]
    rw [propZXGates, h0']; simp [propZXGates]
  rw [hTail]

private theorem cancelCommutingAllAux_repeatH01_even5 {m : Nat} (a0 a1 a2 : Fin m)
    (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) (tail : List (QGate m)) :
    ∀ k, cancelCommutingAllAux [.h a1, .h a0, .h a2] (repeatH01 a0 a1 (2 * k) ++ tail) =
      cancelCommutingAllAux [.h a1, .h a0, .h a2] tail := by
  intro k; induction k with
  | zero => rfl
  | succ k ih =>
    have h2 : 2 * (k + 1) = (2 * k) + 1 + 1 := by omega
    rw [h2]
    simp only [repeatH01, List.cons_append, List.nil_append, cancelCommutingAllAux,
      tryCancelCommAll, sameQGateAll, gatesCommute,
      h01, h01.symm, h02.symm, h12.symm, Bool.false_eq_true,
      decide_true, decide_false, ↓reduceIte]
    exact ih

theorem normalizeConeZX_coneZXWitnessFamily (n : Nat) :
    normalizeConeZX (coneZXWitnessFamily n) =
      { ancillas := 3
        gates := [.x ⟨2, by omega⟩]
        output := ⟨2, by omega⟩ } := by
  let a0 : Fin (n + 3) := ⟨0, by omega⟩
  let a1 : Fin (n + 3) := ⟨1, by omega⟩
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  have h02 : a0 ≠ a2 := fin3_ne' (by omega) (by omega) (by omega)
  have h12 : a1 ≠ a2 := fin3_ne' (by omega) (by omega) (by omega)
  have h01 : a0 ≠ a1 := fin3_ne' (by omega) (by omega) (by omega)
  have hc1 : cancelCommutingAll (propZX (coneZXWitnessFamily n)) =
      { ancillas := 3, gates := [.h a0, .h a1, .x a2], output := a2 } := by
    rw [propZX_coneZXWitnessFamily n]
    unfold cancelCommutingAll cancelCommutingAllGates
    congr 1
    -- The 7-gate prefix [.h a0, .h a1, .x a2, .h a2, .h a2, .x a2, .h a2] collapses to acc = [.h a2, .h a1, .h a0]!
    have hPre : cancelCommutingAllAux []
        ([.h a0, .h a1, .x a2, .h a2, .h a2, .x a2, .h a2] ++ repeatH01 a0 a1 (2 * n) ++ [.h a2, .x a2]) =
        cancelCommutingAllAux [.h a2, .h a1, .h a0] (repeatH01 a0 a1 (2 * n) ++ [.h a2, .x a2]) := by
      simp [cancelCommutingAllAux, tryCancelCommAll, sameQGateAll, gatesCommute, gateTouches,
        h01, h02, h12]
    rw [hPre]
    cases n with
    | zero =>
      simp [repeatH01, cancelCommutingAllAux, tryCancelCommAll, sameQGateAll, gatesCommute, gateTouches,
        h02, h12]
    | succ k =>
      have h2k : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
      rw [h2k]
      have hStep2 : cancelCommutingAllAux [.h a2, .h a1, .h a0]
          (repeatH01 a0 a1 (2 * k + 1 + 1) ++ [.h a2, .x a2]) =
          cancelCommutingAllAux [.h a1, .h a0, .h a2]
            (repeatH01 a0 a1 (2 * k) ++ [.h a2, .x a2]) := by
        simp [repeatH01, cancelCommutingAllAux, tryCancelCommAll, sameQGateAll, gatesCommute,
          h01, h01.symm, h02.symm, h12.symm]
      rw [hStep2, cancelCommutingAllAux_repeatH01_even5 a0 a1 a2 h01 h02 h12 [.h a2, .x a2] k]
      simp [cancelCommutingAllAux, tryCancelCommAll, sameQGateAll, gatesCommute, gateTouches,
        h02, h12]
  have hp2 : propZX (cancelCommutingAll (propZX (coneZXWitnessFamily n))) =
      { ancillas := 3, gates := [.h a0, .h a1, .x a2], output := a2 } := by
    rw [hc1]; unfold propZX; congr 1
  have hc2 : cancelCommutingAll (propZX (cancelCommutingAll (propZX (coneZXWitnessFamily n)))) =
      { ancillas := 3, gates := [.h a0, .h a1, .x a2], output := a2 } := by
    rw [hp2]; unfold cancelCommutingAll cancelCommutingAllGates; congr 1
  have hr : reduceZXCascade (coneZXWitnessFamily n) =
      { ancillas := 3, gates := [.x a2], output := a2 } := by
    unfold reduceZXCascade
    rw [hc2]
    unfold reduceH; congr 1
    have he : elimHCNOTH [.h a0, .h a1, .x a2] = [.h a0, .h a1, .x a2] := by simp [elimHCNOTH]
    have hs : slideCancelHOut a2 [.h a0, .h a1, .x a2] = [.x a2] := by
      rw [slideCancelHOut]
      have h0 : splitFirstTouching a0 [.h a1, .x a2] = none := by simp [splitFirstTouching, touchesGate, h01.symm, h02.symm]
      rw [h0]; simp only [beq_iff_eq, h02, ↓reduceIte]
      rw [slideCancelHOut]
      have h1 : splitFirstTouching a1 [.x a2] = none := by simp [splitFirstTouching, touchesGate, h12.symm]
      rw [h1]; simp only [beq_iff_eq, h12, ↓reduceIte]
      rw [slideCancelHOut]; congr 1; rw [slideCancelHOut]
    change stripTrailing a2 (slideCancelHOut a2 (elimHCNOTH [.h a0, .h a1, .x a2])) = _
    rw [he, hs]; simp [stripTrailing, dropLeadingNe, QGate.target]
  unfold normalizeConeZX
  rw [hr]
  unfold pruneBackwardCone pruneBackwardConeGates
  congr 1

theorem normalizeConeZX_coneZXWitnessFamily_postHToffoli (n : Nat) :
    postHToffoliCount (normalizeConeZX (coneZXWitnessFamily n)) = 0 := by
  unfold postHToffoliCount
  rw [normalizeConeZX_coneZXWitnessFamily n]
  simp [splitAtFirstH, toffoliCount]

theorem normalizeConeZX_coneZXWitnessFamily_hCount (n : Nat) :
    hCount (normalizeConeZX (coneZXWitnessFamily n)).gates = 0 := by
  rw [normalizeConeZX_coneZXWitnessFamily n]
  simp [hCount]


/-! ### Exact Semantics, Poly Bounds & P-Uniformity of `coneZXWitnessFamily` -/

private theorem sumOver_zero_local5 : ∀ m, sumOver m (fun _ : Bits m => (0 : Nat)) = 0
  | 0 => rfl
  | m + 1 => by simp [sumOver, sumOver_zero_local5 m]

private theorem sumOver_indicator_local5 {m : Nat} (s : Bits m) (P : Bits m → Bool) :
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
          rw [hc, sumOver_zero_local5]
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
          rw [hc, sumOver_zero_local5]
        rw [hfalse, Nat.zero_add]
        have htrue : sumOver m (fun bs =>
            if Bits.cons true bs = Bits.cons true rest then (if P (Bits.cons true bs) then 1 else 0) else 0) =
            sumOver m (fun bs => if bs = rest then (if P (Bits.cons true bs) then 1 else 0) else 0) := by
          apply sumOver_congr; intro bs; simp
        rw [htrue, ih rest (fun bs => P (Bits.cons true bs))]

theorem coneZXWitnessFamily_decides :
    DecidesQuantum coneZXWitnessFamily coneZXWitnessLang := by
  intro x
  let n := x.length
  let a2 : Fin (n + 3) := ⟨2, by omega⟩
  have hiff := normalizeConeZX_accepts_iff (coneZXWitnessFamily n) (Bits.ofList x)
  constructor
  · intro _
    apply hiff.1.mp
    rw [normalizeConeZX_coneZXWitnessFamily n]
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
      rw [hcongr, sumOver_indicator_local5, hget1]; rfl
    change 3 * sumOver (n + 3) (fun bs =>
        if bs.get a2 then ((applyQGate (.x a2) (basisState s0)).amp bs).natAbs ^ 2 else 0) ≥ 2 * 2 ^ 0
    rw [hsum]; decide
  · intro hFalse
    exact False.elim (hFalse trivial)

theorem coneZXWitnessFamily_anc_poly :
    PolyBounded (fun n => (coneZXWitnessFamily n).ancillas) :=
  PolyBounded.const 3

theorem coneZXWitnessFamily_gates_poly :
    PolyBounded (fun n => (coneZXWitnessFamily n).gates.length) := by
  have hrb : ∀ {m : Nat} (a0 a1 a2 : Fin m) (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) (k : Nat),
      (repeatPlusBlock a0 a1 a2 h02 h12 k).length = 4 * k := by
    intro m a0 a1 a2 h02 h12 k
    induction k with
    | zero => rfl
    | succ k ih => simp [repeatPlusBlock, ih]; omega
  have hlen : ∀ n, (coneZXWitnessFamily n).gates.length = 8 * n + 11 := by
    intro n
    simp only [coneZXWitnessFamily, List.length_append, List.length_cons, List.length_nil, hrb]
    omega
  refine PolyBounded.mono (fun n => ?_) (PolyBounded.add (PolyBounded.scale 8 (PolyBounded.succ_pow 1)) (PolyBounded.const 11))
  rw [hlen n, Nat.pow_one]; omega

/-- Poly-time register-machine emitter for `coneZXWitnessFamily`. -/
def coneZXWitnessEmitter : Stmt NR :=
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
              (.seq (emitX 2)
                (.seq (emitH 2)
                  (.seq (emitX 2)
                    (.seq (emitH 2)
                      (.seq (emitX 2)
                        (.seq (emitH 2)
                          (.seq (.whileNZ (0 : Rg) (.seq (.dec (0 : Rg)) emit2Blocks))
                            (.seq emitT012 (.seq (emitH 2) (emitX 2)))))))))))))))

theorem coneZXWitnessFamily_pUniform : PUniformQuantum coneZXWitnessFamily := by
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
        (encodeQuantumGate (.toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (fin3_ne' (by omega) (by omega) (by omega)) (fin3_ne' (by omega) (by omega) (by omega)) : QGate (n + 3))) := by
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
        encodeQuantumGate (.toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (fin3_ne' (by omega) (by omega) (by omega)) (fin3_ne' (by omega) (by omega) (by omega)) : QGate (n + 3)) := by
      simp [encodeQuantumGate]
    rw [hout] at hall
    exact hall.mono (by unfold cb; omega)
  have hEmitBlock : ∀ (n : Nat) (ρ : Regs NR) (p : Nat), Clean ρ → ρ rCTmp = 0 →
      Runs (k := NR) [] emitBlock ρ p ρ p (cb 10 3000 2)
        (encodeQuantumGates (m := n + 3) [.toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (fin3_ne' (by omega) (by omega) (by omega)) (fin3_ne' (by omega) (by omega) (by omega)),
          .h ⟨0, by omega⟩,
          .toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (fin3_ne' (by omega) (by omega) (by omega)) (fin3_ne' (by omega) (by omega) (by omega)),
          .h ⟨1, by omega⟩]) := by
    intro n ρ p hc htmp
    have r1 := hEmitT n ρ p hc htmp
    have r2 := hEmitH n 0 (by omega) (by omega) ρ p hc htmp
    have r3 := hEmitT n ρ p hc htmp
    have r4 := hEmitH n 1 (by omega) (by omega) ρ p hc htmp
    have hall := r1.seq (r2.seq (r3.seq r4))
    have hout : encodeQuantumGate (.toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (fin3_ne' (by omega) (by omega) (by omega)) (fin3_ne' (by omega) (by omega) (by omega)) : QGate (n + 3)) ++
        (encodeQuantumGate (.h ⟨0, by omega⟩ : QGate (n + 3)) ++
          (encodeQuantumGate (.toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (fin3_ne' (by omega) (by omega) (by omega)) (fin3_ne' (by omega) (by omega) (by omega)) : QGate (n + 3)) ++
            encodeQuantumGate (.h ⟨1, by omega⟩ : QGate (n + 3)))) =
        encodeQuantumGates (m := n + 3) [.toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (fin3_ne' (by omega) (by omega) (by omega)) (fin3_ne' (by omega) (by omega) (by omega)),
          .h ⟨0, by omega⟩,
          .toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (fin3_ne' (by omega) (by omega) (by omega)) (fin3_ne' (by omega) (by omega) (by omega)),
          .h ⟨1, by omega⟩] := by
      simp [encodeQuantumGates]
    rw [hout] at hall
    exact hall.mono (by unfold cb; omega)
  have hLoop : ∀ (n k : Nat) (ρ : Regs NR) (p : Nat),
      Clean ρ → ρ rCTmp = 0 → ρ (0 : Rg) = k →
      Runs (k := NR) [] (.whileNZ (0 : Rg) (.seq (.dec (0 : Rg)) emit2Blocks))
        ρ p (setR ρ (0 : Rg) 0) p (k * (cb 10 6100 2) + 2)
        (encodeQuantumGates (m := n + 3) (repeatPlusBlock ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
          (fin3_ne' (by omega) (by omega) (by omega)) (fin3_ne' (by omega) (by omega) (by omega)) (2 * k))) := by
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
      have hOut : ([] ++ (encodeQuantumGates (m := n + 3) [.toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (fin3_ne' (by omega) (by omega) (by omega)) (fin3_ne' (by omega) (by omega) (by omega)),
              .h ⟨0, by omega⟩,
              .toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (fin3_ne' (by omega) (by omega) (by omega)) (fin3_ne' (by omega) (by omega) (by omega)),
              .h ⟨1, by omega⟩] ++
            encodeQuantumGates (m := n + 3) [.toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (fin3_ne' (by omega) (by omega) (by omega)) (fin3_ne' (by omega) (by omega) (by omega)),
              .h ⟨0, by omega⟩,
              .toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (fin3_ne' (by omega) (by omega) (by omega)) (fin3_ne' (by omega) (by omega) (by omega)),
              .h ⟨1, by omega⟩])) ++
          encodeQuantumGates (m := n + 3) (repeatPlusBlock ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
            (fin3_ne' (by omega) (by omega) (by omega)) (fin3_ne' (by omega) (by omega) (by omega)) (2 * k)) =
          encodeQuantumGates (m := n + 3) (repeatPlusBlock ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
            (fin3_ne' (by omega) (by omega) (by omega)) (fin3_ne' (by omega) (by omega) (by omega)) (2 * (k + 1))) := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
        simp only [repeatPlusBlock, encodeQuantumGates_append, List.nil_append, List.append_assoc]
      refine Runs.out (⟨c1 + c2 + 4, ?_, .whileS hNZ he1 he2⟩ : Runs _ _ _ _ _ _ ((k + 1) * cb 10 6100 2 + 2) _) hOut
      rw [Nat.succ_mul]; unfold cb at hc1' hc2' ⊢; omega
  have hn : PolyBounded (fun n => n) :=
    PolyBounded.mono (fun n => by rw [Nat.pow_one]; omega) (PolyBounded.succ_pow 1)
  have hcost : PolyBounded (fun n => n * cb 10 6100 2 + cb 10 8000 2) :=
    PolyBounded.add
      (PolyBounded.mul hn (PolyBounded.const (cb 10 6100 2)))
      (PolyBounded.const (cb 10 8000 2))
  unfold PUniformQuantum
  refine polyTime_compose polyTimeComputable_nil coneZXWitnessEmitter
    (fun n => encodeQuantumCircuit (coneZXWitnessFamily n))
    (fun n => n * cb 10 6100 2 + cb 10 8000 2) hcost ?_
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
  have r7a := hEmitX n 2 (by omega) (by omega) ρ0 0 hc0 htmp0
  have r7b := hEmitH n 2 (by omega) (by omega) ρ0 0 hc0 htmp0
  have r7c := hEmitX n 2 (by omega) (by omega) ρ0 0 hc0 htmp0
  have r7d := hEmitH n 2 (by omega) (by omega) ρ0 0 hc0 htmp0
  have r7e := hEmitX n 2 (by omega) (by omega) ρ0 0 hc0 htmp0
  have r7f := hEmitH n 2 (by omega) (by omega) ρ0 0 hc0 htmp0
  have r8 := hLoop n n ρ0 0 hc0 htmp0 h0
  let ρ1 := setR ρ0 (0 : Rg) 0
  have hc1 : Clean ρ1 := hc0.setR (0 : Rg) (by decide) 0
  have htmp1 : ρ1 rCTmp = 0 := by dsimp [ρ1]; rw [setR_other _ _ (by decide)]; exact htmp0
  have r9 := hEmitT n ρ1 0 hc1 htmp1
  have r10 := hEmitH n 2 (by omega) (by omega) ρ1 0 hc1 htmp1
  have r11 := hEmitX n 2 (by omega) (by omega) ρ1 0 hc1 htmp1
  have hall := r1.seq (r2.seq (r3.seq (r4.seq (r5.seq (r6.seq (r7a.seq (r7b.seq
    (r7c.seq (r7d.seq (r7e.seq (r7f.seq (r8.seq (r9.seq (r10.seq r11))))))))))))))
  obtain ⟨c, hc, he⟩ := hall
  refine ⟨ρ1, 0, c, ?_, ?_⟩
  · have hconst : cb 10 300 2 + (1 + (cb 10 300 2 + (1 + (cb 10 400 2 + (cb 10 400 2 +
        (cb 10 400 2 + (cb 10 400 2 + (cb 10 400 2 + (cb 10 400 2 + (cb 10 400 2 + (cb 10 400 2 +
        (2 + (cb 10 1000 2 + (cb 10 400 2 + cb 10 400 2)))))))))))))) ≤ cb 10 8000 2 := by
      unfold cb; omega
    omega
  · have hOut : encodeNat 3 ++ ([.sep] ++ (encodeNat 2 ++ ([.sep] ++
        (encodeQuantumGate (.h ⟨0, by omega⟩ : QGate (n + 3)) ++
        (encodeQuantumGate (.h ⟨1, by omega⟩ : QGate (n + 3)) ++
        (encodeQuantumGate (.x ⟨2, by omega⟩ : QGate (n + 3)) ++
        (encodeQuantumGate (.h ⟨2, by omega⟩ : QGate (n + 3)) ++
        (encodeQuantumGate (.x ⟨2, by omega⟩ : QGate (n + 3)) ++
        (encodeQuantumGate (.h ⟨2, by omega⟩ : QGate (n + 3)) ++
        (encodeQuantumGate (.x ⟨2, by omega⟩ : QGate (n + 3)) ++
        (encodeQuantumGate (.h ⟨2, by omega⟩ : QGate (n + 3)) ++
        (encodeQuantumGates (m := n + 3) (repeatPlusBlock ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (fin3_ne' (by omega) (by omega) (by omega)) (fin3_ne' (by omega) (by omega) (by omega)) (2 * n)) ++
        (encodeQuantumGate (.toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (fin3_ne' (by omega) (by omega) (by omega)) (fin3_ne' (by omega) (by omega) (by omega)) : QGate (n + 3)) ++
        (encodeQuantumGate (.h ⟨2, by omega⟩ : QGate (n + 3)) ++
         encodeQuantumGate (.x ⟨2, by omega⟩ : QGate (n + 3)))))))))))))))) =
        encodeQuantumCircuit (coneZXWitnessFamily n) := by
      simp [encodeQuantumCircuit, coneZXWitnessFamily, encodeHeader, encodeQuantumGates_append,
        encodeQuantumGates, List.append_assoc]
    rw [hOut] at he; exact he

/-- **STRICT-SEPARATION WITNESS THEOREM (PROVED, ZERO `sorry`).**
    `normalizeConeZX` strictly beats `LogHadamard`, `LogToffoli`, `SplitLogToffoli`,
    `normalizeConeH`, `normalizeConeHT`, `normalizeConeBasisHT`, `normalizeConeCommute`,
    `normalizeConeCascade`, AND `normalizeConePlus` simultaneously on the explicit P-uniform
    poly-size family `coneZXWitnessFamily`, collapsing it to `0` Toffolis and `0` Hadamards
    and placing its language in `UniformP`. -/
theorem coneZXWitnessFamily_strict_separation :
    PUniformQuantum coneZXWitnessFamily ∧
    PolyBounded (fun n => (coneZXWitnessFamily n).ancillas) ∧
    PolyBounded (fun n => (coneZXWitnessFamily n).gates.length) ∧
    DecidesQuantum coneZXWitnessFamily coneZXWitnessLang ∧
    ¬ LogHadamard coneZXWitnessFamily ∧
    ¬ LogToffoli coneZXWitnessFamily ∧
    ¬ SplitLogToffoli coneZXWitnessFamily ∧
    ¬ LogHadamard (fun n => normalizeConeH (coneZXWitnessFamily n)) ∧
    ¬ SplitLogToffoli (fun n => normalizeConeH (coneZXWitnessFamily n)) ∧
    ¬ LogHadamard (fun n => normalizeConeHT (coneZXWitnessFamily n)) ∧
    ¬ SplitLogToffoli (fun n => normalizeConeHT (coneZXWitnessFamily n)) ∧
    ¬ LogHadamard (fun n => normalizeConeBasisHT (coneZXWitnessFamily n)) ∧
    ¬ SplitLogToffoli (fun n => normalizeConeBasisHT (coneZXWitnessFamily n)) ∧
    ¬ LogHadamard (fun n => normalizeConeCommute (coneZXWitnessFamily n)) ∧
    ¬ SplitLogToffoli (fun n => normalizeConeCommute (coneZXWitnessFamily n)) ∧
    ¬ LogHadamard (fun n => normalizeConeCascade (coneZXWitnessFamily n)) ∧
    ¬ SplitLogToffoli (fun n => normalizeConeCascade (coneZXWitnessFamily n)) ∧
    ¬ LogHadamard (fun n => normalizeConePlus (coneZXWitnessFamily n)) ∧
    ¬ SplitLogToffoli (fun n => normalizeConePlus (coneZXWitnessFamily n)) ∧
    SplitLogToffoli (fun n => normalizeConeZX (coneZXWitnessFamily n)) ∧
    LogHadamard (fun n => normalizeConeZX (coneZXWitnessFamily n)) ∧
    UniformP coneZXWitnessLang := by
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
  have hNotLogH : ¬ LogHadamard coneZXWitnessFamily :=
    hNoLog (fun n => hCount (coneZXWitnessFamily n).gates) (fun n _ => by
      have := (coneZXWitnessFamily_counts n).1; omega)
  have hNotLogT : ¬ LogToffoli coneZXWitnessFamily :=
    hNoLog (fun n => toffoliCount (coneZXWitnessFamily n).gates) (fun n _ => by
      have := (coneZXWitnessFamily_counts n).2.1; omega)
  have hNotSplit : ¬ SplitLogToffoli coneZXWitnessFamily :=
    hNoLog (fun n => postHToffoliCount (coneZXWitnessFamily n)) (fun n _ => by
      have := (coneZXWitnessFamily_counts n).2.2; omega)
  have hNotConeH_LogH : ¬ LogHadamard (fun n => normalizeConeH (coneZXWitnessFamily n)) :=
    hNoLog (fun n => hCount (normalizeConeH (coneZXWitnessFamily n)).gates) (fun n _ => by
      rw [normalizeConeH_coneZXWitnessFamily n]; have := (coneZXWitnessFamily_counts n).1; omega)
  have hNotConeH_Split : ¬ SplitLogToffoli (fun n => normalizeConeH (coneZXWitnessFamily n)) :=
    hNoLog (fun n => postHToffoliCount (normalizeConeH (coneZXWitnessFamily n))) (fun n _ => by
      rw [normalizeConeH_coneZXWitnessFamily n]; have := (coneZXWitnessFamily_counts n).2.2; omega)
  have hNotConeHT_LogH : ¬ LogHadamard (fun n => normalizeConeHT (coneZXWitnessFamily n)) :=
    hNoLog (fun n => hCount (normalizeConeHT (coneZXWitnessFamily n)).gates) (fun n _ => by
      rw [normalizeConeHT_coneZXWitnessFamily n]; have := (coneZXWitnessFamily_counts n).1; omega)
  have hNotConeHT_Split : ¬ SplitLogToffoli (fun n => normalizeConeHT (coneZXWitnessFamily n)) :=
    hNoLog (fun n => postHToffoliCount (normalizeConeHT (coneZXWitnessFamily n))) (fun n _ => by
      rw [normalizeConeHT_coneZXWitnessFamily n]; have := (coneZXWitnessFamily_counts n).2.2; omega)
  have hNotConeBasis_LogH : ¬ LogHadamard (fun n => normalizeConeBasisHT (coneZXWitnessFamily n)) :=
    hNoLog (fun n => hCount (normalizeConeBasisHT (coneZXWitnessFamily n)).gates) (fun n _ => by
      rw [normalizeConeBasisHT_coneZXWitnessFamily n]; have := (coneZXWitnessFamily_counts n).1; omega)
  have hNotConeBasis_Split : ¬ SplitLogToffoli (fun n => normalizeConeBasisHT (coneZXWitnessFamily n)) :=
    hNoLog (fun n => postHToffoliCount (normalizeConeBasisHT (coneZXWitnessFamily n))) (fun n _ => by
      rw [normalizeConeBasisHT_coneZXWitnessFamily n]; have := (coneZXWitnessFamily_counts n).2.2; omega)
  have hNotConeComm_LogH : ¬ LogHadamard (fun n => normalizeConeCommute (coneZXWitnessFamily n)) :=
    hNoLog (fun n => hCount (normalizeConeCommute (coneZXWitnessFamily n)).gates) (fun n _ => by
      rw [normalizeConeCommute_coneZXWitnessFamily n]; have := (coneZXWitnessFamily_counts n).1; omega)
  have hNotConeComm_Split : ¬ SplitLogToffoli (fun n => normalizeConeCommute (coneZXWitnessFamily n)) :=
    hNoLog (fun n => postHToffoliCount (normalizeConeCommute (coneZXWitnessFamily n))) (fun n _ => by
      rw [normalizeConeCommute_coneZXWitnessFamily n]; have := (coneZXWitnessFamily_counts n).2.2; omega)
  have hNotConeCasc_LogH : ¬ LogHadamard (fun n => normalizeConeCascade (coneZXWitnessFamily n)) :=
    hNoLog (fun n => hCount (normalizeConeCascade (coneZXWitnessFamily n)).gates) (fun n _ => by
      rw [normalizeConeCascade_coneZXWitnessFamily n]; have := (coneZXWitnessFamily_counts n).1; omega)
  have hNotConeCasc_Split : ¬ SplitLogToffoli (fun n => normalizeConeCascade (coneZXWitnessFamily n)) :=
    hNoLog (fun n => postHToffoliCount (normalizeConeCascade (coneZXWitnessFamily n))) (fun n _ => by
      rw [normalizeConeCascade_coneZXWitnessFamily n]; have := (coneZXWitnessFamily_counts n).2.2; omega)
  have hNotConePlus_LogH : ¬ LogHadamard (fun n => normalizeConePlus (coneZXWitnessFamily n)) :=
    hNoLog (fun n => hCount (normalizeConePlus (coneZXWitnessFamily n)).gates) (fun n _ => by
      rw [normalizeConePlus_coneZXWitnessFamily n]; have := (coneZXWitnessFamily_counts n).1; omega)
  have hNotConePlus_Split : ¬ SplitLogToffoli (fun n => normalizeConePlus (coneZXWitnessFamily n)) :=
    hNoLog (fun n => postHToffoliCount (normalizeConePlus (coneZXWitnessFamily n))) (fun n _ => by
      rw [normalizeConePlus_coneZXWitnessFamily n]; have := (coneZXWitnessFamily_counts n).2.2; omega)
  have hZXSplit : SplitLogToffoli (fun n => normalizeConeZX (coneZXWitnessFamily n)) :=
    ⟨0, 0, fun n => by rw [normalizeConeZX_coneZXWitnessFamily_postHToffoli n]; omega⟩
  have hZXLogH : LogHadamard (fun n => normalizeConeZX (coneZXWitnessFamily n)) :=
    ⟨0, 0, fun n => by rw [normalizeConeZX_coneZXWitnessFamily_hCount n]; omega⟩
  have hInP : UniformP coneZXWitnessLang :=
    normalizeConeZX_splitLogToffoli_in_uniformP
      coneZXWitnessFamily_pUniform
      coneZXWitnessFamily_anc_poly
      coneZXWitnessFamily_gates_poly
      coneZXWitnessFamily_decides
      hZXSplit
  exact ⟨coneZXWitnessFamily_pUniform, coneZXWitnessFamily_anc_poly,
    coneZXWitnessFamily_gates_poly, coneZXWitnessFamily_decides,
    hNotLogH, hNotLogT, hNotSplit,
    hNotConeH_LogH, hNotConeH_Split,
    hNotConeHT_LogH, hNotConeHT_Split,
    hNotConeBasis_LogH, hNotConeBasis_Split,
    hNotConeComm_LogH, hNotConeComm_Split,
    hNotConeCasc_LogH, hNotConeCasc_Split,
    hNotConePlus_LogH, hNotConePlus_Split,
    hZXSplit, hZXLogH, hInP⟩


/-! ## 6. Tightened Irreducible Open Residual: `NormalizedConeZXCoreCompressionOpen` -/

/-- **TIGHTEST IRREDUCIBLE OPEN RESIDUAL.**
    Every P-uniform poly-size quantum family whose `normalizeConeZX` normal form
    still fails BOTH `SplitLogToffoli` and `LogHadamard` can be compressed to a
    P-uniform poly-size `SplitLogToffoli` family deciding the same language. -/
def NormalizedConeZXCoreCompressionOpen : Prop :=
  ∀ (L : Language) (f : QuantumFamily),
    PUniformQuantum f →
    PolyBounded (fun n => (f n).ancillas) →
    PolyBounded (fun n => (f n).gates.length) →
    DecidesQuantum f L →
    ¬ SplitLogToffoli (fun n => normalizeConeZX (f n)) →
    ¬ LogHadamard (fun n => normalizeConeZX (f n)) →
    ∃ f' : QuantumFamily,
      PUniformQuantum f' ∧
      PolyBounded (fun n => (f' n).ancillas) ∧
      PolyBounded (fun n => (f' n).gates.length) ∧
      DecidesQuantum f' L ∧
      SplitLogToffoli f'

/-- **EXACT BICONDITIONAL (PROVED).**
    `NormalizedConeZXCoreCompressionOpen ↔ InterleavedInterferenceCompressionOpen`. -/
theorem normalizedConeZXCoreCompression_iff_interleavedInterference :
    NormalizedConeZXCoreCompressionOpen ↔ InterleavedInterferenceCompressionOpen := by
  constructor
  · intro hCore L f hunif hanc hsz hdec
    by_cases hSplit : SplitLogToffoli (fun n => normalizeConeZX (f n))
    · exact ⟨fun n => normalizeConeZX (f n),
        normalizeConeZX_pUniform f hunif hanc hsz,
        hanc,
        PolyBounded.mono (fun n => normalizeConeZX_gates_le (f n)) hsz,
        normalizeConeZX_decides hdec,
        hSplit⟩
    · by_cases hLogH : LogHadamard (fun n => normalizeConeZX (f n))
      · have hInP : UniformP L :=
          normalizeConeZX_logH_in_uniformP hunif hanc hsz hdec hLogH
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
    `NormalizedConeZXCoreCompressionOpen ↔ NormalizedConePlusCoreCompressionOpen`. -/
theorem normalizedConeZXCoreCompression_iff_normalizedConePlusCoreCompression :
    NormalizedConeZXCoreCompressionOpen ↔ NormalizedConePlusCoreCompressionOpen :=
  normalizedConeZXCoreCompression_iff_interleavedInterference.trans
    normalizedConePlusCoreCompression_iff_interleavedInterference.symm

/-- **EXACT BICONDITIONAL (PROVED).**
    `NormalizedConeZXCoreCompressionOpen ↔ P_eq_BQP_uniform`. -/
theorem normalizedConeZXCoreCompression_iff_P_eq_BQP :
    NormalizedConeZXCoreCompressionOpen ↔ P_eq_BQP_uniform :=
  normalizedConeZXCoreCompression_iff_interleavedInterference.trans
    interleavedInterferenceCompression_iff_P_eq_BQP

end PropZXUniform
end PvsBQP
