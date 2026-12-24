import Stage4SweepAG
import Stage4PrimePowerAG

/-!
# Stage 4: Unified H-Free Reversible Post-Processing Circuit (`shorPostProcUnifiedG`)

Composes the three verified clean-ancilla reversible factor-witness subcircuits into a single
H-free `AG` circuit writing their Boolean OR into one output qubit `out`, while preserving all
input registers and restoring every scratch ancilla to `false`:

1. `evenOrGcdWitnessG` (`Stage4CFAG`): even composite `(4 ≤ N ∧ N % 2 = 0 ∧ 2 ≤ k)` or
   direct GCD witness `g = Nat.gcd N a`.
2. `primePowerWitnessG` (`Stage4PrimePowerAG`): perfect-power / prime-power witness
   `∃ e ∈ [2, w], isDivWitness N k (natNthRoot N e (w + 1))`.
3. `cfSweepWitnessG` (`Stage4SweepAG`): `T`-step continued-fraction convergent sweep
   `∃ t < T, isShorCFWitness N k a Q c t`.

## Proved here (zero `sorry`, standard axioms only)
* `length_shorPostProcUnifiedG_poly` — explicit polynomial `O((w+2)^5 + (T+1)^2 (w+1)^2 + (T+1)(w+1)^3)` gate bound.
* `shorPostProcUnifiedG_valid` — every gate is valid (`Valid`).
* `shorPostProcUnifiedG_touch` — touches only `Nb, Kb, Ab, Cb, Qb, out` and scratch `[p, p + postProcUnifiedSize w T)`.
* `shorPostProcUnifiedG_spec` — clean-ancilla functional specification: XORs
  `decide (isUnifiedShorWitness N k a Q c w T)` into `out` and restores every other wire.
* `shorPostProcUnifiedG_sound` — whenever `isUnifiedShorWitness N k a Q c w T` holds,
  `FactoringLang (pairBits N k)` holds.
* `shorPostProcUnifiedG_complete_even`, `shorPostProcUnifiedG_complete_gcd`,
  `shorPostProcUnifiedG_complete_primePower`, `shorPostProcUnifiedG_complete_cf`, and
  `shorPostProcUnifiedG_complete` — completeness across all four Shor post-processing regimes.

Nothing here claims `P = BQP` or closes `FactoringInUniformBQPOpen`.
-/

namespace PvsBQP
namespace Stage4
namespace PostProcUnifiedAG

open Stage4.Arith Stage4.PolySize Stage4.PostProc Stage4.DivVerify Stage4.GcdAG
open Stage4.CFAG Stage4.SweepAG Stage4.PrimePowerAG

/-! ## 1. Unified witness predicate -/

/-- Unified classical post-processing witness predicate computed reversibly by
    `shorPostProcUnifiedG`: true iff any of the four factor-finding branches succeeds:
    (1) even composite `N ≥ 4` with `k ≥ 2`,
    (2) direct `Nat.gcd N a` divisor witness,
    (3) perfect-power / prime-power `e`-th root divisor witness for some `2 ≤ e ≤ w`, or
    (4) continued-fraction convergent witness for some `t < T`. -/
def isUnifiedShorWitness (N k a Q c w T : Nat) : Prop :=
  (4 ≤ N ∧ N % 2 = 0 ∧ 2 ≤ k) ∨
  (let g := Nat.gcd N a; 2 ≤ g ∧ g ≤ k ∧ g < N ∧ N % g = 0) ∨
  (∃ e, e < w + 1 ∧ 2 ≤ e ∧ isDivWitness N k (natNthRoot N e (w + 1))) ∨
  (∃ t, t < T ∧ isShorCFWitness N k a Q c t)

instance (N k a Q c w T : Nat) : Decidable (isUnifiedShorWitness N k a Q c w T) := by
  unfold isUnifiedShorWitness
  infer_instance

/-! ## 2. Workspace layout and circuit definition -/

def ppuOffF1 : Nat := 0
def ppuOffF2 : Nat := 1
def ppuOffF3 : Nat := 2
def ppuOffWork : Nat := 3

/-- Shared reusable scratch size for the three subcircuits plus the 3-bit `isZeroG` scratch. -/
def ppuWorkSize (w T : Nat) : Nat :=
  3 + evenOrGcdSize w + ppSweepSize w + cfSweepSize w T

/-- Total clean-ancilla workspace size of `shorPostProcUnifiedG`. -/
def postProcUnifiedSize (w T : Nat) : Nat :=
  3 + ppuWorkSize w T

/-- Forward pass: evaluates all three clean-ancilla witness detectors into flag wires
    `p + 0`, `p + 1`, `p + 2`, reusing the clean scratch region starting at `p + 3`. -/
def shorPostProcFwd (Nb Kb Ab Cb Qb w T p : Nat) : List AG :=
  evenOrGcdWitnessG Nb Kb Ab (p + ppuOffF1) w (p + ppuOffWork) ++
  primePowerWitnessG Nb Kb (p + ppuOffF2) w (p + ppuOffWork) ++
  cfSweepWitnessG Nb Kb Ab Cb Qb (p + ppuOffF3) w T (p + ppuOffWork)

/-- **Unified H-free clean-ancilla Shor post-processing circuit:**
    XORs `decide (isUnifiedShorWitness N k a Q c w T)` into `out` and Bennett-uncomputes
    all `postProcUnifiedSize w T` scratch wires back to `false`. -/
def shorPostProcUnifiedG (Nb Kb Ab Cb Qb out w T p : Nat) : List AG :=
  let fwd := shorPostProcFwd Nb Kb Ab Cb Qb w T p
  fwd ++ ([AG.x out] ++ isZeroG p out 3 (p + ppuOffWork)) ++ fwd.reverse

/-! ## 3. Polynomial gate-count bound -/

theorem length_shorPostProcFwd_le (Nb Kb Ab Cb Qb w T p : Nat) :
    (shorPostProcFwd Nb Kb Ab Cb Qb w T p).length ≤
      3200 * (T + 1) ^ 2 * (w + 1) ^ 2 +
      32000 * (T + 1) * (w + 1) ^ 3 +
      1600 * (w + 2) ^ 5 +
      30300 * (w + 1) ^ 3 +
      10 * (w + 1) + 4 * T + 2 := by
  unfold shorPostProcFwd
  simp only [List.length_append]
  have h1 := length_evenOrGcdWitnessG_poly Nb Kb Ab (p + ppuOffF1) w (p + ppuOffWork)
  have h2 := length_primePowerWitnessG_poly Nb Kb (p + ppuOffF2) w (p + ppuOffWork)
  have h3 := length_cfSweepWitnessG_poly Nb Kb Ab Cb Qb (p + ppuOffF3) w T (p + ppuOffWork)
  omega

/-- **PROVED.** Explicit polynomial gate-count bound for `shorPostProcUnifiedG`. -/
theorem length_shorPostProcUnifiedG_poly (Nb Kb Ab Cb Qb out w T p : Nat) :
    (shorPostProcUnifiedG Nb Kb Ab Cb Qb out w T p).length ≤
      6400 * (T + 1) ^ 2 * (w + 1) ^ 2 +
      64000 * (T + 1) * (w + 1) ^ 3 +
      3200 * (w + 2) ^ 5 +
      60600 * (w + 1) ^ 3 +
      20 * (w + 1) + 8 * T + 18 := by
  unfold shorPostProcUnifiedG
  simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil]
  have hf := length_shorPostProcFwd_le Nb Kb Ab Cb Qb w T p
  have hiz := length_isZeroG p out 3 (p + ppuOffWork)
  have hA : 2 * (3200 * (T + 1) ^ 2 * (w + 1) ^ 2) = 6400 * (T + 1) ^ 2 * (w + 1) ^ 2 := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc]
  have hB : 2 * (32000 * (T + 1) * (w + 1) ^ 3) = 64000 * (T + 1) * (w + 1) ^ 3 := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc]
  omega

/-! ## 4. Local `Touch` and `Valid` helpers -/

private theorem orAccumG_touch (f1 f2 out : Nat) :
    Touch (fun i => i = f1 ∨ i = f2 ∨ i = out) (orAccumG f1 f2 out) := by
  intro g hg
  simp only [orAccumG, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [AG.all]

private theorem notG_touch_local : ∀ m A,
    Touch (fun i => A ≤ i ∧ i < A + m) (notG A m)
  | 0, _ => fun _ h => by simp [notG] at h
  | k + 1, A => by
      intro g hg
      simp only [notG, List.mem_cons] at hg
      rcases hg with rfl | hg
      · simp [AG.all]
      · exact touch_mono (fun i hi => by omega) (notG_touch_local k (A + 1)) g hg

private theorem notG_valid_local : ∀ m A, Valid (notG A m)
  | 0, _ => fun _ h => by simp [notG] at h
  | k + 1, A => by
      intro g hg
      simp only [notG, List.mem_cons] at hg
      rcases hg with rfl | hg
      · trivial
      · exact notG_valid_local k (A + 1) g hg

private theorem isZeroG_touch_local (A out m p : Nat) :
    Touch (fun i => (A ≤ i ∧ i < A + m) ∨ i = out ∨ (p ≤ i ∧ i < p + m))
      (isZeroG A out m p) := by
  unfold isZeroG
  split
  · intro g hg; simp only [List.mem_singleton] at hg; subst hg; simp [AG.all]
  · rename_i hm0
    refine touch_append (touch_append (touch_append (touch_append ?_ ?_) ?_) ?_) ?_
    · exact touch_mono (fun i hi => Or.inl hi) (notG_touch_local m A)
    · exact touch_mono (fun i hi => by rcases hi with h | h; exact Or.inr (Or.inr h); exact Or.inl h)
        (andChainAux_touch A p m)
    · intro g hg; simp only [List.mem_singleton] at hg; subst hg
      simp only [AG.all]
      exact ⟨Or.inr (Or.inr ⟨by omega, by omega⟩), Or.inr (Or.inl trivial)⟩
    · exact touch_reverse (touch_mono (fun i hi => by
        rcases hi with h | h; exact Or.inr (Or.inr h); exact Or.inl h)
        (andChainAux_touch A p m))
    · exact touch_mono (fun i hi => Or.inl hi) (notG_touch_local m A)

private theorem isZeroG_valid_local (A out m p : Nat) (hm : 0 < m)
    (hAp : Out A m p m) (houtP : out < p ∨ p + m ≤ out) :
    Valid (isZeroG A out m p) := by
  unfold isZeroG
  have hm0 : m ≠ 0 := by omega
  simp only [hm0, ↓reduceIte]
  have hna := notG_valid_local m A
  have hac := andChainAux_valid A p m hAp
  refine valid_append (valid_append (valid_append (valid_append hna hac) ?_) (valid_reverse hac)) hna
  intro g hg
  simp only [List.mem_singleton] at hg
  subst hg
  simp [AG.ok]; omega

private theorem evenOrGcdWitnessG_touch (Nb Kb Ab out w p : Nat) (hw : 2 ≤ w) :
    Touch (fun i =>
      (p ≤ i ∧ i < p + evenOrGcdSize w) ∨ i = out ∨
      (Nb ≤ i ∧ i < Nb + (w + 1)) ∨
      (Kb ≤ i ∧ i < Kb + (w + 1)) ∨
      (Ab ≤ i ∧ i < Ab + (w + 1)))
      (evenOrGcdWitnessG Nb Kb Ab out w p) := by
  have hfwd : Touch (fun i =>
      (p ≤ i ∧ i < p + evenOrGcdSize w) ∨
      (Nb ≤ i ∧ i < Nb + (w + 1)) ∨
      (Kb ≤ i ∧ i < Kb + (w + 1)) ∨
      (Ab ≤ i ∧ i < Ab + (w + 1)))
      (evenOrGcdFwd Nb Kb Ab w p) := by
    unfold evenOrGcdFwd eogOffF1 eogOffF2 eogOffEven eogOffGcd
    refine touch_append ?_ ?_
    · exact touch_mono (fun i hi => by
        unfold evenOrGcdSize eogOffGcd; rcases hi with h | h | h | h <;> omega)
        (evenFactorCheckG_touch Nb Kb (p + 0) w (p + 2) hw)
    · unfold gcdWitnessCheckG
      refine touch_append (touch_append ?_ ?_) (touch_reverse ?_)
      · exact touch_mono (fun i hi => by
          unfold evenOrGcdSize eogOffGcd gcdWitnessSize gwOffDiv at *
          unfold gwOffGcd at hi
          rcases hi with h | h | h | h <;> omega)
          (gcdCleanG_touch Ab Nb (p + (2 + evenCheckSize w)) w
            (p + (2 + evenCheckSize w) + gwOffGcd w))
      · unfold divCheckG
        refine touch_append (touch_append ?_ ?_) (touch_reverse ?_)
        · exact touch_mono (fun i hi => by
            unfold evenOrGcdSize eogOffGcd gcdWitnessSize gwOffDiv at *
            rcases hi with h | h | h | h <;> omega)
            (divCheckFwd_touch Nb Kb (p + (2 + evenCheckSize w)) w
              (p + (2 + evenCheckSize w) + gwOffDiv w))
        · intro g hg; simp only [List.mem_singleton] at hg; subst hg
          simp only [AG.all]
          unfold evenOrGcdSize eogOffGcd gcdWitnessSize gwOffDiv divCheckSize dcOffAnd
          constructor <;> omega
        · exact touch_mono (fun i hi => by
            unfold evenOrGcdSize eogOffGcd gcdWitnessSize gwOffDiv at *
            rcases hi with h | h | h | h <;> omega)
            (divCheckFwd_touch Nb Kb (p + (2 + evenCheckSize w)) w
              (p + (2 + evenCheckSize w) + gwOffDiv w))
      · exact touch_mono (fun i hi => by
          unfold evenOrGcdSize eogOffGcd gcdWitnessSize gwOffDiv at *
          unfold gwOffGcd at hi
          rcases hi with h | h | h | h <;> omega)
          (gcdCleanG_touch Ab Nb (p + (2 + evenCheckSize w)) w
            (p + (2 + evenCheckSize w) + gwOffGcd w))
  unfold evenOrGcdWitnessG
  refine touch_append (touch_append
    (touch_mono (fun i hi => by rcases hi with h | h | h | h <;> omega) hfwd)
    (touch_mono (fun i hi => by
      unfold eogOffF1 eogOffF2 evenOrGcdSize eogOffGcd at *
      rcases hi with rfl | rfl | rfl <;> omega)
      (orAccumG_touch (p + eogOffF1 w) (p + eogOffF2 w) out)))
    (touch_reverse (touch_mono (fun i hi => by rcases hi with h | h | h | h <;> omega) hfwd))

private theorem primePowerWitnessG_touch (Nb Kb out w p : Nat) :
    Touch (fun i =>
      (p ≤ i ∧ i < p + ppSweepSize w) ∨ i = out ∨
      (Nb ≤ i ∧ i < Nb + (w + 1)) ∨
      (Kb ≤ i ∧ i < Kb + (w + 1)))
      (primePowerWitnessG Nb Kb out w p) := by
  have hfwd := ppSweepFwd_touch Nb Kb w p (w - 1) (Nat.le_refl _)
  unfold primePowerWitnessG
  refine touch_append (touch_append
    (touch_mono (fun i hi => by rcases hi with h | h | h <;> omega) hfwd)
    (touch_append ?_ ?_))
    (touch_reverse (touch_mono (fun i hi => by rcases hi with h | h | h <;> omega) hfwd))
  · intro g hg; simp only [List.mem_singleton] at hg; subst hg; simp [AG.all]
  · exact touch_mono (fun i hi => by
      unfold ppSweepSize; rcases hi with h | h | h <;> omega)
      (isZeroG_touch_local p out (w - 1) (p + w))

private theorem cfSweepWitnessG_touch (Nb Kb Ab Cb Qb out w T p : Nat) :
    Touch (fun i =>
      (p ≤ i ∧ i < p + cfSweepSize w T) ∨ i = out ∨
      (Nb ≤ i ∧ i < Nb + (w + 1)) ∨
      (Kb ≤ i ∧ i < Kb + (w + 1)) ∨
      (Ab ≤ i ∧ i < Ab + (w + 1)) ∨
      (Cb ≤ i ∧ i < Cb + (w + 1)) ∨
      (Qb ≤ i ∧ i < Qb + (w + 1)))
      (cfSweepWitnessG Nb Kb Ab Cb Qb out w T p) := by
  have hfwd := cfSweepFwd_touch Nb Kb Ab Cb Qb w T p T (Nat.le_refl T)
  unfold cfSweepWitnessG
  refine touch_append (touch_append
    (touch_mono (fun i hi => by rcases hi with h | h | h | h | h | h <;> omega) hfwd)
    (touch_append ?_ ?_))
    (touch_reverse (touch_mono (fun i hi => by rcases hi with h | h | h | h | h | h <;> omega) hfwd))
  · intro g hg; simp only [List.mem_singleton] at hg; subst hg; simp [AG.all]
  · exact touch_mono (fun i hi => by
      unfold cfSweepSize; rcases hi with h | h | h <;> omega)
      (isZeroG_touch_local p out T (p + T))

/-! ## 5. Validity and `Touch` for `shorPostProcUnifiedG` -/

theorem shorPostProcFwd_valid (Nb Kb Ab Cb Qb w T p : Nat) (hw : 2 ≤ w) (hT : 0 < T)
    (hN : Out Nb (w + 1) p (postProcUnifiedSize w T))
    (hK : Out Kb (w + 1) p (postProcUnifiedSize w T))
    (hA : Out Ab (w + 1) p (postProcUnifiedSize w T))
    (hC : Out Cb (w + 1) p (postProcUnifiedSize w T))
    (hQ : Out Qb (w + 1) p (postProcUnifiedSize w T))
    (hAN : Ab + (w + 1) ≤ Nb ∨ Nb + (w + 1) ≤ Ab)
    (hCQ : Cb + (w + 1) ≤ Qb ∨ Qb + (w + 1) ≤ Cb) :
    Valid (shorPostProcFwd Nb Kb Ab Cb Qb w T p) := by
  unfold postProcUnifiedSize ppuWorkSize Out at hN hK hA hC hQ
  unfold shorPostProcFwd ppuOffF1 ppuOffF2 ppuOffF3 ppuOffWork
  refine valid_append (valid_append ?_ ?_) ?_
  · exact evenOrGcdWitnessG_valid Nb Kb Ab (p + 0) w (p + 3) hw
      (by unfold Out; omega) (by unfold Out; omega) (by unfold Out; omega) hAN (by omega)
  · exact primePowerWitnessG_valid Nb Kb (p + 1) w (p + 3) hw
      (by unfold Out; omega) (by unfold Out; omega) (by omega)
  · exact cfSweepWitnessG_valid Nb Kb Ab Cb Qb (p + 2) w T (p + 3) hT
      (by unfold Out; omega) (by unfold Out; omega) (by unfold Out; omega)
      (by unfold Out; omega) (by unfold Out; omega) hCQ (by omega)

/-- **PROVED.** Every gate in `shorPostProcUnifiedG` is valid. -/
theorem shorPostProcUnifiedG_valid (Nb Kb Ab Cb Qb out w T p : Nat) (hw : 2 ≤ w) (hT : 0 < T)
    (hN : Out Nb (w + 1) p (postProcUnifiedSize w T))
    (hK : Out Kb (w + 1) p (postProcUnifiedSize w T))
    (hA : Out Ab (w + 1) p (postProcUnifiedSize w T))
    (hC : Out Cb (w + 1) p (postProcUnifiedSize w T))
    (hQ : Out Qb (w + 1) p (postProcUnifiedSize w T))
    (hAN : Ab + (w + 1) ≤ Nb ∨ Nb + (w + 1) ≤ Ab)
    (hCQ : Cb + (w + 1) ≤ Qb ∨ Qb + (w + 1) ≤ Cb)
    (houtP : out < p ∨ p + postProcUnifiedSize w T ≤ out) :
    Valid (shorPostProcUnifiedG Nb Kb Ab Cb Qb out w T p) := by
  have hvf := shorPostProcFwd_valid Nb Kb Ab Cb Qb w T p hw hT hN hK hA hC hQ hAN hCQ
  unfold postProcUnifiedSize ppuWorkSize at houtP
  unfold shorPostProcUnifiedG ppuOffWork
  refine valid_append (valid_append hvf (valid_append ?_ ?_)) (valid_reverse hvf)
  · intro g hg; simp only [List.mem_singleton] at hg; subst hg; trivial
  · exact isZeroG_valid_local p out 3 (p + 3) (by omega) (by unfold Out; omega) (by omega)

theorem shorPostProcFwd_touch (Nb Kb Ab Cb Qb w T p : Nat) (hw : 2 ≤ w) :
    Touch (fun i =>
      (p ≤ i ∧ i < p + postProcUnifiedSize w T) ∨
      (Nb ≤ i ∧ i < Nb + (w + 1)) ∨
      (Kb ≤ i ∧ i < Kb + (w + 1)) ∨
      (Ab ≤ i ∧ i < Ab + (w + 1)) ∨
      (Cb ≤ i ∧ i < Cb + (w + 1)) ∨
      (Qb ≤ i ∧ i < Qb + (w + 1)))
      (shorPostProcFwd Nb Kb Ab Cb Qb w T p) := by
  unfold shorPostProcFwd ppuOffF1 ppuOffF2 ppuOffF3 ppuOffWork
  refine touch_append (touch_append ?_ ?_) ?_
  · exact touch_mono (fun i hi => by
      unfold postProcUnifiedSize ppuWorkSize
      rcases hi with h | h | h | h | h <;> omega)
      (evenOrGcdWitnessG_touch Nb Kb Ab (p + 0) w (p + 3) hw)
  · exact touch_mono (fun i hi => by
      unfold postProcUnifiedSize ppuWorkSize
      rcases hi with h | h | h | h <;> omega)
      (primePowerWitnessG_touch Nb Kb (p + 1) w (p + 3))
  · exact touch_mono (fun i hi => by
      unfold postProcUnifiedSize ppuWorkSize
      rcases hi with h | h | h | h | h | h | h <;> omega)
      (cfSweepWitnessG_touch Nb Kb Ab Cb Qb (p + 2) w T (p + 3))

/-- **PROVED.** Wire-touch footprint of `shorPostProcUnifiedG`. -/
theorem shorPostProcUnifiedG_touch (Nb Kb Ab Cb Qb out w T p : Nat) (hw : 2 ≤ w) :
    Touch (fun i =>
      (p ≤ i ∧ i < p + postProcUnifiedSize w T) ∨ i = out ∨
      (Nb ≤ i ∧ i < Nb + (w + 1)) ∨
      (Kb ≤ i ∧ i < Kb + (w + 1)) ∨
      (Ab ≤ i ∧ i < Ab + (w + 1)) ∨
      (Cb ≤ i ∧ i < Cb + (w + 1)) ∨
      (Qb ≤ i ∧ i < Qb + (w + 1)))
      (shorPostProcUnifiedG Nb Kb Ab Cb Qb out w T p) := by
  have htf := shorPostProcFwd_touch Nb Kb Ab Cb Qb w T p hw
  unfold shorPostProcUnifiedG ppuOffWork
  refine touch_append (touch_append
    (touch_mono (fun i hi => by rcases hi with h | h | h | h | h | h <;> omega) htf)
    (touch_append ?_ ?_))
    (touch_reverse (touch_mono (fun i hi => by rcases hi with h | h | h | h | h | h <;> omega) htf))
  · intro g hg; simp only [List.mem_singleton] at hg; subst hg; simp [AG.all]
  · exact touch_mono (fun i hi => by
      unfold postProcUnifiedSize ppuWorkSize
      rcases hi with h | h | h <;> omega)
      (isZeroG_touch_local p out 3 (p + 3))

/-! ## 6. Clean-ancilla functional specification -/

private theorem val_congr_reg {σ τ : Asg} {base m : Nat}
    (h : ∀ i, base ≤ i → i < base + m → σ i = τ i) :
    val σ base m = val τ base m := by
  induction m generalizing base with
  | zero => rfl
  | succ k ih =>
    simp only [val]
    rw [h base (Nat.le_refl _) (by omega), ih (fun i h1 h2 => h i (by omega) (by omega))]

private theorem val_three_eq_zero_iff (τ : Asg) (p : Nat) :
    val τ p 3 = 0 ↔ (τ (p + 0) = false ∧ τ (p + 1) = false ∧ τ (p + 2) = false) := by
  simp only [val]
  cases τ (p + 0) <;> cases τ (p + 1) <;> cases τ (p + 2) <;> decide

/-- **PROVED.** Exact clean-ancilla functional specification of `shorPostProcUnifiedG`:
    flips `out` iff `isUnifiedShorWitness N k a Q c w T` holds, preserves `Nb, Kb, Ab, Cb, Qb`
    and all external wires, and restores all `postProcUnifiedSize w T` scratch wires to `false`. -/
theorem shorPostProcUnifiedG_spec (Nb Kb Ab Cb Qb out w T p : Nat) (hw : 2 ≤ w) (hT : 0 < T)
    (hN : Out Nb (w + 1) p (postProcUnifiedSize w T))
    (hK : Out Kb (w + 1) p (postProcUnifiedSize w T))
    (hA : Out Ab (w + 1) p (postProcUnifiedSize w T))
    (hC : Out Cb (w + 1) p (postProcUnifiedSize w T))
    (hQ : Out Qb (w + 1) p (postProcUnifiedSize w T))
    (hAN : Ab + (w + 1) ≤ Nb ∨ Nb + (w + 1) ≤ Ab)
    (hCQ : Cb + (w + 1) ≤ Qb ∨ Qb + (w + 1) ≤ Cb)
    (houtP : out < p ∨ p + postProcUnifiedSize w T ≤ out)
    (houtN : out < Nb ∨ Nb + (w + 1) ≤ out)
    (houtK : out < Kb ∨ Kb + (w + 1) ≤ out)
    (houtA : out < Ab ∨ Ab + (w + 1) ≤ out)
    (houtC : out < Cb ∨ Cb + (w + 1) ≤ out)
    (houtQ : out < Qb ∨ Qb + (w + 1) ≤ out)
    (σ : Asg) (hz : ∀ i, p ≤ i → i < p + postProcUnifiedSize w T → σ i = false)
    (hN2 : 2 ≤ val σ Nb (w + 1)) (hNw : val σ Nb (w + 1) ≤ 2 ^ w)
    (ha : val σ Ab (w + 1) < val σ Nb (w + 1))
    (hQ2 : 2 ≤ val σ Qb (w + 1)) (hQw : val σ Qb (w + 1) ≤ 2 ^ w)
    (hc : val σ Cb (w + 1) < val σ Qb (w + 1)) :
    let N := val σ Nb (w + 1)
    let k := val σ Kb (w + 1)
    let a := val σ Ab (w + 1)
    let Q := val σ Qb (w + 1)
    let c := val σ Cb (w + 1)
    run (shorPostProcUnifiedG Nb Kb Ab Cb Qb out w T p) σ = fun i =>
      if i = out then σ out ^^ decide (isUnifiedShorWitness N k a Q c w T) else σ i := by
  intro N k a Q c
  have hN' : Nb + (w + 1) ≤ p ∨ p + (3 + (3 + evenOrGcdSize w + ppSweepSize w + cfSweepSize w T)) ≤ Nb := hN
  have hK' : Kb + (w + 1) ≤ p ∨ p + (3 + (3 + evenOrGcdSize w + ppSweepSize w + cfSweepSize w T)) ≤ Kb := hK
  have hA' : Ab + (w + 1) ≤ p ∨ p + (3 + (3 + evenOrGcdSize w + ppSweepSize w + cfSweepSize w T)) ≤ Ab := hA
  have hC' : Cb + (w + 1) ≤ p ∨ p + (3 + (3 + evenOrGcdSize w + ppSweepSize w + cfSweepSize w T)) ≤ Cb := hC
  have hQ' : Qb + (w + 1) ≤ p ∨ p + (3 + (3 + evenOrGcdSize w + ppSweepSize w + cfSweepSize w T)) ≤ Qb := hQ
  have houtP' : out < p ∨ p + (3 + (3 + evenOrGcdSize w + ppSweepSize w + cfSweepSize w T)) ≤ out := houtP
  have hvf := shorPostProcFwd_valid Nb Kb Ab Cb Qb w T p hw hT hN hK hA hC hQ hAN hCQ
  have htouch : Touch (fun i => i ≠ out) (shorPostProcFwd Nb Kb Ab Cb Qb w T p) :=
    touch_mono (fun i hi => by
      unfold postProcUnifiedSize ppuWorkSize at hi
      rcases hi with h | h | h | h | h | h <;> omega)
      (shorPostProcFwd_touch Nb Kb Ab Cb Qb w T p hw)
  have hwrites : WritesIn (fun i => i ≠ out) (shorPostProcFwd Nb Kb Ab Cb Qb w T p).reverse :=
    writes_of_touch (touch_reverse htouch)
  let b1 : Bool :=
    decide (4 ≤ N ∧ N % 2 = 0 ∧ 2 ≤ k) ||
    decide (2 ≤ Nat.gcd N a ∧ Nat.gcd N a ≤ k ∧ Nat.gcd N a < N ∧ N % Nat.gcd N a = 0)
  let b2 : Bool :=
    decide (∃ e, e < w + 1 ∧ 2 ≤ e ∧ isDivWitness N k (natNthRoot N e (w + 1)))
  let b3 : Bool :=
    decide (∃ t, t < T ∧ isShorCFWitness N k a Q c t)
  -- Step 1: evaluate `evenOrGcdWitnessG`
  set σA := run (evenOrGcdWitnessG Nb Kb Ab (p + ppuOffF1) w (p + ppuOffWork)) σ
  have hσA : ∀ i, σA i = if i = p then b1 else σ i := by
    have h1 := evenOrGcdWitnessG_spec Nb Kb Ab p w (p + 3) hw
      (by unfold Out; omega) (by unfold Out; omega) (by unfold Out; omega) hAN
      (by omega) (by omega) (by omega) (by omega) σ
      (fun i hi1 hi2 => hz i (by omega) (by unfold postProcUnifiedSize ppuWorkSize; omega))
      hN2 hNw ha
    intro i
    have hi := congrFun h1 i
    simp only [σA, ppuOffF1, ppuOffWork, Nat.add_zero]
    rw [hi]
    by_cases h0 : i = p
    · rw [h0]
      have hz0 : σ p = false := hz p (by omega) (by unfold postProcUnifiedSize ppuWorkSize; omega)
      simp [hz0, b1, N, k, a]
    · simp [h0]
  -- Step 2: evaluate `primePowerWitnessG` on `σA`
  have hNA : val σA Nb (w + 1) = N := val_congr_reg (fun i h1 h2 => by
    rw [hσA i]; simp only [show i ≠ p by omega, ↓reduceIte])
  have hKA : val σA Kb (w + 1) = k := val_congr_reg (fun i h1 h2 => by
    rw [hσA i]; simp only [show i ≠ p by omega, ↓reduceIte])
  set σB := run (primePowerWitnessG Nb Kb (p + ppuOffF2) w (p + ppuOffWork)) σA
  have hσB : ∀ i, σB i = if i = p + 1 then b2 else if i = p then b1 else σ i := by
    have h2 := primePowerWitnessG_spec Nb Kb (p + 1) w (p + 3) hw
      (by unfold Out; omega) (by unfold Out; omega)
      (by omega) (by omega) (by omega) σA
      (fun i hi1 hi2 => by
        rw [hσA i]; simp only [show i ≠ p by omega, ↓reduceIte]
        exact hz i (by omega) (by unfold postProcUnifiedSize ppuWorkSize; omega))
      (by rw [hNA]; exact hNw)
    intro i
    have hi := congrFun h2 i
    simp only [σB, ppuOffF2, ppuOffWork]
    rw [hi]
    by_cases h1 : i = p + 1
    · subst h1
      have hz1 : σA (p + 1) = false := by
        rw [hσA (p + 1)]; simp only [show p + 1 ≠ p by omega, ↓reduceIte]
        exact hz (p + 1) (by omega) (by unfold postProcUnifiedSize ppuWorkSize; omega)
      simp [hz1, hNA, hKA, b2]
    · simp [h1, hσA i]
  -- Step 3: evaluate `cfSweepWitnessG` on `σB`
  have hNB : val σB Nb (w + 1) = N := val_congr_reg (fun i h1 h2 => by
    rw [hσB i]; simp only [show i ≠ p + 1 by omega, show i ≠ p by omega, ↓reduceIte])
  have hKB : val σB Kb (w + 1) = k := val_congr_reg (fun i h1 h2 => by
    rw [hσB i]; simp only [show i ≠ p + 1 by omega, show i ≠ p by omega, ↓reduceIte])
  have hAB : val σB Ab (w + 1) = a := val_congr_reg (fun i h1 h2 => by
    rw [hσB i]; simp only [show i ≠ p + 1 by omega, show i ≠ p by omega, ↓reduceIte])
  have hCB : val σB Cb (w + 1) = c := val_congr_reg (fun i h1 h2 => by
    rw [hσB i]; simp only [show i ≠ p + 1 by omega, show i ≠ p by omega, ↓reduceIte])
  have hQB : val σB Qb (w + 1) = Q := val_congr_reg (fun i h1 h2 => by
    rw [hσB i]; simp only [show i ≠ p + 1 by omega, show i ≠ p by omega, ↓reduceIte])
  set σ1 := run (shorPostProcFwd Nb Kb Ab Cb Qb w T p) σ
  have hσ1 : ∀ i, σ1 i =
      if i = p + 2 then b3
      else if i = p + 1 then b2
      else if i = p then b1
      else σ i := by
    have h3 := cfSweepWitnessG_spec Nb Kb Ab Cb Qb (p + 2) w T (p + 3) (by omega)
      (by unfold Out; omega) (by unfold Out; omega) (by unfold Out; omega)
      (by unfold Out; omega) (by unfold Out; omega) hCQ
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) σB
      (fun i hi1 hi2 => by
        rw [hσB i]; simp only [show i ≠ p + 1 by omega, show i ≠ p by omega, ↓reduceIte]
        exact hz i (by omega) (by unfold postProcUnifiedSize ppuWorkSize; omega))
      (by rw [hNB]; exact hN2) (by rw [hNB]; exact hNw) (by rw [hAB, hNB]; exact ha)
      (by rw [hQB]; exact hQ2) (by rw [hQB]; exact hQw) (by rw [hCB, hQB]; exact hc)
    intro i
    have hfwd_eq : σ1 = run (cfSweepWitnessG Nb Kb Ab Cb Qb (p + ppuOffF3) w T (p + ppuOffWork)) σB := by
      simp only [σ1, shorPostProcFwd, run_append, σB, σA]
    rw [hfwd_eq]
    have hi := congrFun h3 i
    simp only [ppuOffF3, ppuOffWork]
    rw [hi]
    by_cases h2 : i = p + 2
    · subst h2
      have hz2 : σB (p + 2) = false := by
        rw [hσB (p + 2)]; simp only [show p + 2 ≠ p + 1 by omega, show p + 2 ≠ p by omega, ↓reduceIte]
        exact hz (p + 2) (by omega) (by unfold postProcUnifiedSize ppuWorkSize; omega)
      simp [hz2, hNB, hKB, hAB, hCB, hQB, b3]
    · simp [h2, hσB i]
  -- Step 4: OR-reduce the 3 flags into `out` via `[.x out] ++ isZeroG p out 3 (p + 3)`
  have hout1 : σ1 out = σ out := by
    rw [hσ1 out]
    simp [show out ≠ p + 2 by omega, show out ≠ p + 1 by omega, show out ≠ p by omega]
  set σ1' := run [AG.x out] σ1
  have hσ1' : ∀ i, σ1' i = if i = out then !σ1 out else σ1 i := by
    intro i; simp only [σ1', run_cons, run_nil, AG.step]; split <;> simp [*]
  have hiz := isZeroG_spec p out 3 (p + 3) (by unfold Out; omega) (by omega) (by omega) σ1'
    (fun i hi1 hi2 => by
      rw [hσ1' i]; simp only [show i ≠ out by omega, ↓reduceIte]
      rw [hσ1 i]; simp only [show i ≠ p + 2 by omega, show i ≠ p + 1 by omega, show i ≠ p by omega, ↓reduceIte]
      exact hz i (by omega) (by unfold postProcUnifiedSize ppuWorkSize; omega))
  have hzero_iff : val σ1' p 3 = 0 ↔ ¬ isUnifiedShorWitness N k a Q c w T := by
    rw [val_three_eq_zero_iff]
    have h0' : σ1' (p + 0) = b1 := by
      rw [hσ1' (p + 0)]; simp only [show p + 0 ≠ out by omega, ↓reduceIte]
      rw [hσ1 (p + 0)]; simp
    have h1' : σ1' (p + 1) = b2 := by
      rw [hσ1' (p + 1)]; simp only [show p + 1 ≠ out by omega, ↓reduceIte]
      rw [hσ1 (p + 1)]; simp
    have h2' : σ1' (p + 2) = b3 := by
      rw [hσ1' (p + 2)]; simp only [show p + 2 ≠ out by omega, ↓reduceIte]
      rw [hσ1 (p + 2)]; simp
    rw [h0', h1', h2']
    simp only [b1, b2, b3, Bool.or_eq_false_iff, decide_eq_false_iff_not, isUnifiedShorWitness]
    constructor
    · rintro ⟨⟨h1a, h1b⟩, h2, h3⟩ hwit
      rcases hwit with h | h | h | h
      · exact h1a h
      · exact h1b h
      · exact h2 h
      · exact h3 h
    · intro hno
      exact ⟨⟨fun h => hno (Or.inl h), fun h => hno (Or.inr (Or.inl h))⟩,
             fun h => hno (Or.inr (Or.inr (Or.inl h))),
             fun h => hno (Or.inr (Or.inr (Or.inr h)))⟩
  -- Step 5: Bennett uncomputation via `fwd.reverse`
  have htot : run (shorPostProcUnifiedG Nb Kb Ab Cb Qb out w T p) σ =
      run (shorPostProcFwd Nb Kb Ab Cb Qb w T p).reverse
        (fun j => if j = out then σ1' out ^^ decide (val σ1' p 3 = 0) else σ1' j) := by
    simp only [shorPostProcUnifiedG, ppuOffWork, run_append]
    rw [show run (shorPostProcFwd Nb Kb Ab Cb Qb w T p) σ = σ1 from rfl,
        show run [AG.x out] σ1 = σ1' from rfl, hiz]
  rw [htot]
  funext i
  by_cases hi : i = out
  · subst hi
    rw [run_frame hwrites _ (by simp)]
    simp only [↓reduceIte, hσ1' i, hout1]
    by_cases hwit : isUnifiedShorWitness N k a Q c w T
    · have hnz : val σ1' p 3 ≠ 0 := fun h0 => hzero_iff.mp h0 hwit
      simp [hwit, hnz]
    · have hz0 : val σ1' p 3 = 0 := hzero_iff.mpr hwit
      simp [hwit, hz0]
  · simp only [hi, ↓reduceIte]
    have hagree : ∀ j, j ≠ out →
        (if j = out then σ1' out ^^ decide (val σ1' p 3 = 0) else σ1' j) = σ1 j := by
      intro j hj
      simp only [hj, ↓reduceIte, hσ1' j]
    have hloc := run_local (touch_reverse htouch)
      (σ := fun j => if j = out then σ1' out ^^ decide (val σ1' p 3 = 0) else σ1' j)
      (τ := σ1) hagree i hi
    rw [hloc]
    exact congrFun (run_reverse hvf σ) i

/-! ## 7. Soundness and completeness -/

/-- **PROVED (Soundness).** Whenever `shorPostProcUnifiedG` accepts,
    `FactoringLang (pairBits N k)` holds. -/
theorem shorPostProcUnifiedG_sound (N k a Q c w T : Nat)
    (h : isUnifiedShorWitness N k a Q c w T) :
    FactoringLang (pairBits N k) := by
  rcases h with hEven | hGcd | hPP | hCF
  · exact evenOrGcdWitnessG_sound N k a (by simp [hEven])
  · exact evenOrGcdWitnessG_sound N k a (by simp [hGcd])
  · exact primePowerWitnessG_sound N k w hPP
  · exact cfSweepWitnessG_sound N k a Q c T (decide_eq_true hCF)

/-- **PROVED (Completeness — even composite branch).** -/
theorem shorPostProcUnifiedG_complete_even (N k a Q c w T : Nat)
    (hN4 : 4 ≤ N) (hEven : N % 2 = 0) (hk2 : 2 ≤ k) :
    isUnifiedShorWitness N k a Q c w T :=
  Or.inl ⟨hN4, hEven, hk2⟩

/-- **PROVED (Completeness — direct GCD witness branch).** -/
theorem shorPostProcUnifiedG_complete_gcd (N k a Q c w T : Nat)
    (h2 : 2 ≤ Nat.gcd N a) (hk : Nat.gcd N a ≤ k) (hN : Nat.gcd N a < N) :
    isUnifiedShorWitness N k a Q c w T :=
  Or.inr (Or.inl ⟨h2, hk, hN, Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left N a)⟩)

/-- **PROVED (Completeness — perfect-power / prime-power branch).** -/
theorem shorPostProcUnifiedG_complete_primePower (b e k a Q c w T : Nat)
    (hb : 2 ≤ b) (he : 2 ≤ e) (hbk : b ≤ k) (hNw : b ^ e ≤ 2 ^ w) :
    isUnifiedShorWitness (b ^ e) k a Q c w T :=
  Or.inr (Or.inr (Or.inl (primePowerWitnessG_complete b e k w hb he hbk hNw)))

/-- **PROVED (Completeness — continued-fraction convergent branch).** -/
theorem shorPostProcUnifiedG_complete_cf (N k a Q c w T t : Nat)
    (ht : t < T) (hwit : isShorCFWitness N k a Q c t) :
    isUnifiedShorWitness N k a Q c w T :=
  Or.inr (Or.inr (Or.inr ⟨t, ht, hwit⟩))

/-- **PROVED (Combined completeness across all four Shor post-processing regimes).** -/
theorem shorPostProcUnifiedG_complete (N k a Q c w T : Nat)
    (h : (4 ≤ N ∧ N % 2 = 0 ∧ 2 ≤ k) ∨
         (2 ≤ Nat.gcd N a ∧ Nat.gcd N a ≤ k ∧ Nat.gcd N a < N) ∨
         (∃ b e, N = b ^ e ∧ 2 ≤ b ∧ 2 ≤ e ∧ b ≤ k ∧ N ≤ 2 ^ w) ∨
         (∃ t, t < T ∧ isShorCFWitness N k a Q c t)) :
    isUnifiedShorWitness N k a Q c w T := by
  rcases h with ⟨hN4, hEven, hk2⟩ | ⟨h2, hk, hN⟩ | ⟨b, e, rfl, hb, he, hbk, hNw⟩ | ⟨t, ht, hwit⟩
  · exact shorPostProcUnifiedG_complete_even N k a Q c w T hN4 hEven hk2
  · exact shorPostProcUnifiedG_complete_gcd N k a Q c w T h2 hk hN
  · exact shorPostProcUnifiedG_complete_primePower b e k a Q c w T hb he hbk hNw
  · exact shorPostProcUnifiedG_complete_cf N k a Q c w T t ht hwit

end PostProcUnifiedAG
end Stage4
end PvsBQP
