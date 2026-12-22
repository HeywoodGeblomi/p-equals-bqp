import Stage4CFAG

/-!
# Stage 4: Reversible `AG` Modular Binary Exponentiation & Shor Order-to-Factor Witness Check

Advances Residual 1 (reversible `AG` factoring post-processing) toward
`BQP Uniformity.pUniform FactoringLang`:

## Proved here (zero `sorry`, standard axioms only)
1. **Modular Binary Exponentiation (`modPowCleanG`, `modPowCleanG_valid`,
   `modPowCleanG_spec`, `length_modPowCleanG_poly`)**:
   computes `a ^ e % N` cleanly for an arbitrary `m`-bit register exponent `e = val σ Eb m`
   (width `w + 1` for `a, N, out`, `2 ≤ N ≤ 2 ^ w`, `a < N`) using `mulOutG` + `selG` in
   Bennett compute–copy–uncompute form, restoring all scratch wires to `false`, in
   `≤ 120 * (m + 1) * (w + 1) ^ 2` `AG` gates.
2. **Clean-Ancilla Nat Decrement (`dec1CleanG`, `dec1CleanG_valid`, `dec1CleanG_spec`,
   `length_dec1CleanG_poly`)**:
   computes `y - 1` (in `Nat`, so `0 - 1 = 0`) cleanly into `Tb` (width `w + 1`) using
   `isZeroG` + `notG` + `addG` + `selG` in Bennett form, restoring all scratch wires to `false`.
3. **Shor Half-Order Factor Witness Check (`shorHalfWitnessG`, `shorHalfWitnessG_valid`,
   `shorHalfWitnessG_spec`, `shorHalfWitnessG_sound`, `length_shorHalfWitnessG_poly`)**:
   given registers `(N, k, a, r)` (e.g., `r` extracted by `Stage4CFAG.cfDenomCleanG`),
   computes `y = a ^ (r / 2) % N` via `modPowCleanG` on `Rb + 1` (zero shift gates),
   computes `y - 1` via `dec1CleanG`, and verifies `g = Nat.gcd N (y - 1)` via
   `Stage4GcdAG.gcdWitnessCheckG`, uncomputing all intermediate registers cleanly in
   `O((w + 1) ^ 3)` `AG` gates, with direct soundness to `FactoringLang (pairBits N k)`.
-/

namespace PvsBQP
namespace Stage4
namespace OrderAG

open Arith PostProc DivVerify GcdAG CFAG

private theorem natBit_val_eq (σ : Asg) : ∀ (b n k : Nat), k < n →
    natBit (val σ b n) k = σ (b + k)
  | _, 0, _, hk => absurd hk (Nat.not_lt_zero _)
  | b, n + 1, 0, _ => by
    simp only [val, natBit, Nat.pow_zero, Nat.div_one, Nat.add_zero]
    cases σ b <;> simp
  | b, n + 1, k + 1, hk => by
    have hdiv : val σ b (n + 1) / 2 = val σ (b + 1) n := by
      simp only [val]; cases σ b <;> simp <;> omega
    have hbit : natBit (val σ b (n + 1)) (k + 1) = natBit (val σ (b + 1) n) k := by
      simp only [natBit, Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, ← Nat.div_div_eq_div_mul, hdiv]
    rw [hbit, natBit_val_eq σ (b + 1) n k (by omega), show b + 1 + k = b + (k + 1) by omega]

private theorem val_shift1 (σ : Asg) (b w : Nat) :
    val σ (b + 1) w = val σ b (w + 1) / 2 := by
  simp only [val]
  cases σ b <;> simp <;> omega

private theorem val_ones (σ : Asg) : ∀ (b n : Nat),
    (∀ i, b ≤ i → i < b + n → σ i = true) → val σ b n = 2 ^ n - 1
  | _, 0, _ => by simp [val]
  | b, n + 1, h => by
    simp [val, h b (Nat.le_refl b) (by omega)]
    have ih := val_ones σ (b + 1) n (fun i a1 a2 => h i (by omega) (by omega))
    rw [ih, Nat.pow_succ]
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
    omega

private theorem val_eq_zero_iff (σ : Asg) : ∀ (b n : Nat),
    val σ b n = 0 ↔ (∀ i, b ≤ i → i < b + n → σ i = false)
  | _, 0 => ⟨fun _ _ h1 h2 => by omega, fun _ => rfl⟩
  | b, n + 1 => by
    constructor
    · intro h i hi1 hi2
      simp only [val] at h
      have hb0 : σ b = false := by cases hsb : σ b <;> simp [hsb] at h ⊢
      have hrest : val σ (b + 1) n = 0 := by simp [hb0] at h; omega
      by_cases hib : i = b
      · subst hib; exact hb0
      · exact (val_eq_zero_iff σ (b + 1) n).mp hrest i (by omega) (by omega)
    · intro h
      exact val_zero h

private theorem val_selG (z u t r n : Nat) (hu : u + n ≤ r ∨ r + n ≤ u)
    (ht : t + n ≤ r ∨ r + n ≤ t) (hz : z < r ∨ r + n ≤ z) (hzt : z < t ∨ t + n ≤ z)
    (σ : Asg) (hr0 : ∀ i, r ≤ i → i < r + n → σ i = false) :
    val (run (selG z u t r n) σ) r n = if σ z then val σ u n else val σ t n := by
  have hbit : ∀ i, r ≤ i → i < r + n →
      run (selG z u t r n) σ i = if σ z then σ (u + (i - r)) else σ (t + (i - r)) := by
    intro i hi1 hi2
    rw [selG_spec z u t r n hu ht hz hzt σ i]
    simp only [hi1, hi2, and_self, ↓reduceIte, hr0 i hi1 hi2, Bool.false_xor]
  by_cases hsz : σ z = true
  · simp only [hsz, ↓reduceIte]
    have hshift : ∀ (k : Nat), k ≤ n →
        val (run (selG z u t r n) σ) (r + (n - k)) k = val σ (u + (n - k)) k := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        simp only [val]
        have hi := hbit (r + (n - (k + 1))) (by omega) (by omega)
        simp only [hsz, ↓reduceIte] at hi
        rw [hi, show r + (n - (k + 1)) - r = n - (k + 1) by omega,
          show r + (n - (k + 1)) + 1 = r + (n - k) by omega,
          show u + (n - (k + 1)) + 1 = u + (n - k) by omega, ih (by omega)]
    simpa using hshift n (Nat.le_refl n)
  · have hszf : σ z = false := Bool.eq_false_iff.mpr hsz
    simp only [hszf, Bool.false_eq_true, ↓reduceIte]
    have hshift : ∀ (k : Nat), k ≤ n →
        val (run (selG z u t r n) σ) (r + (n - k)) k = val σ (t + (n - k)) k := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        simp only [val]
        have hi := hbit (r + (n - (k + 1))) (by omega) (by omega)
        simp only [hszf, Bool.false_eq_true, ↓reduceIte] at hi
        rw [hi, show r + (n - (k + 1)) - r = n - (k + 1) by omega,
          show r + (n - (k + 1)) + 1 = r + (n - k) by omega,
          show t + (n - (k + 1)) + 1 = t + (n - k) by omega, ih (by omega)]
    simpa using hshift n (Nat.le_refl n)

/-! ### Part 1: Arbitrary-Exponent Modular Binary Exponentiation (`modPowCleanG`) -/

def mpStepSize (w : Nat) : Nat :=
  mulOutSize (w + 1) (w + 1) + (w + 1) + mulOutSize (w + 1) (w + 1)

def mpAccOut (w q : Nat) : Nat := q + mulOutSize (w + 1) (w + 1)
def mpSqOut (w q : Nat) : Nat := mulOutRes (w + 1) (w + 1) (q + mulOutSize (w + 1) (w + 1) + (w + 1))

/-- One binary-exponentiation step: given `(acc, sq)` at `(accB, sqB)` and exponent bit `eBit`,
    writes `acc' = if eBit then (acc * sq) % N else acc` at `mpAccOut w q` and
    `sq' = (sq * sq) % N` at `mpSqOut w q`, writing only inside `[q, q + mpStepSize w)`. -/
def mpStepG (eBit accB sqB Nb w q : Nat) : List AG :=
  mulOutG accB sqB (w + 1) Nb (w + 1) q ++
  selG eBit (mulOutRes (w + 1) (w + 1) q) accB (mpAccOut w q) (w + 1) ++
  mulOutG sqB sqB (w + 1) Nb (w + 1) (q + mulOutSize (w + 1) (w + 1) + (w + 1))



-- Note: `selG` flips `eBit` twice (restoring it), so `mpStepG` touches `eBit` as a write wire!
-- Therefore, `WritesIn` for `mpStepG` includes `i = eBit` (with net identity on `eBit`).
theorem mpStepG_writes_e (eBit accB sqB Nb w q : Nat) :
    WritesIn (fun i => (q ≤ i ∧ i < q + mpStepSize w) ∨ i = eBit) (mpStepG eBit accB sqB Nb w q) := by
  unfold mpStepG mpStepSize mpAccOut
  refine writes_append (writes_append ?_ ?_) ?_
  · exact writes_mono (fun i h => Or.inl ⟨by omega, by omega⟩) (mulOutG_writes _ _ _ _ _ _)
  · unfold selG
    refine writes_append (writes_append (writes_append ?_ ?_) ?_) ?_
    · exact writes_mono (fun i h => Or.inl ⟨by omega, by omega⟩) (ccopyG_writes _ _ _ _)
    · intro g hg; simp only [List.mem_singleton] at hg; subst hg; simp [AG.tgt]
    · exact writes_mono (fun i h => Or.inl ⟨by omega, by omega⟩) (ccopyG_writes _ _ _ _)
    · intro g hg; simp only [List.mem_singleton] at hg; subst hg; simp [AG.tgt]
  · exact writes_mono (fun i h => Or.inl ⟨by omega, by omega⟩) (mulOutG_writes _ _ _ _ _ _)

theorem mpStepG_touch (eBit accB sqB Nb w q : Nat) :
    Touch (fun i => (q ≤ i ∧ i < q + mpStepSize w) ∨ i = eBit ∨
      (accB ≤ i ∧ i < accB + (w + 1)) ∨ (sqB ≤ i ∧ i < sqB + (w + 1)) ∨
      (Nb ≤ i ∧ i < Nb + (w + 1))) (mpStepG eBit accB sqB Nb w q) := by
  unfold mpStepG mpStepSize mpAccOut
  have hmr := mulOutRes_loc (w + 1) (w + 1) q
  refine touch_append (touch_append ?_ ?_) ?_
  · exact touch_mono (fun i h => by
      rcases h with h | h | h | h
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h))))
      (mulOutG_touch accB sqB (w + 1) Nb (w + 1) q)
  · unfold selG
    refine touch_append (touch_append (touch_append ?_ ?_) ?_) ?_
    · exact touch_mono (fun i h => by
        rcases h with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inl ⟨by omega, by omega⟩)
        (ccopyG_touch eBit (mulOutRes (w + 1) (w + 1) q) (q + mulOutSize (w + 1) (w + 1)) (w + 1))
    · intro g hg; simp only [List.mem_singleton] at hg; subst hg; simp [AG.all]
    · exact touch_mono (fun i h => by
        rcases h with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inl ⟨by omega, by omega⟩)
        (ccopyG_touch eBit accB (q + mulOutSize (w + 1) (w + 1)) (w + 1))
    · intro g hg; simp only [List.mem_singleton] at hg; subst hg; simp [AG.all]
  · exact touch_mono (fun i h => by
      rcases h with h | h | h | h
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h))))
      (mulOutG_touch sqB sqB (w + 1) Nb (w + 1) (q + mulOutSize (w + 1) (w + 1) + (w + 1)))

theorem mpStepG_valid (eBit accB sqB Nb w q : Nat)
    (hE : eBit < q ∨ q + mpStepSize w ≤ eBit)
    (hAcc : Out accB (w + 1) q (mpStepSize w))
    (hSq : Out sqB (w + 1) q (mpStepSize w))
    (hN : Out Nb (w + 1) q (mpStepSize w))
    (hEAcc : eBit < accB ∨ accB + (w + 1) ≤ eBit) :
    Valid (mpStepG eBit accB sqB Nb w q) := by
  unfold mpStepG mpStepSize mpAccOut Out at *
  have hmr := mulOutRes_loc (w + 1) (w + 1) q
  refine valid_append (valid_append ?_ ?_) ?_
  · exact mulOutG_valid accB sqB (w + 1) Nb (w + 1) q
      (by unfold Out; omega) (by unfold Out; omega) (by unfold Out; omega)
  · unfold selG
    refine valid_append (valid_append (valid_append ?_ ?_) ?_) ?_
    · exact ccopyG_valid _ _ _ _ (by omega) (by omega)
    · intro g hg; simp only [List.mem_singleton] at hg; subst hg; simp [AG.ok]
    · exact ccopyG_valid _ _ _ _ (by omega) (by omega)
    · intro g hg; simp only [List.mem_singleton] at hg; subst hg; simp [AG.ok]
  · exact mulOutG_valid sqB sqB (w + 1) Nb (w + 1) (q + mulOutSize (w + 1) (w + 1) + (w + 1))
      (by unfold Out; omega) (by unfold Out; omega) (by unfold Out; omega)

theorem mpStepG_spec (eBit accB sqB Nb w q : Nat) (σ : Asg)
    (hE : eBit < q ∨ q + mpStepSize w ≤ eBit)
    (hAcc : Out accB (w + 1) q (mpStepSize w))
    (hSq : Out sqB (w + 1) q (mpStepSize w))
    (hN : Out Nb (w + 1) q (mpStepSize w))
    (hEAcc : eBit < accB ∨ accB + (w + 1) ≤ eBit)
    (hz : ∀ i, q ≤ i → i < q + mpStepSize w → σ i = false)
    (hAccN : val σ accB (w + 1) < val σ Nb (w + 1))
    (hSqN : val σ sqB (w + 1) < val σ Nb (w + 1))
    (h2N : 2 * val σ Nb (w + 1) ≤ 2 ^ (w + 1)) :
    (∀ i, ¬ (q ≤ i ∧ i < q + mpStepSize w) → run (mpStepG eBit accB sqB Nb w q) σ i = σ i) ∧
    val (run (mpStepG eBit accB sqB Nb w q) σ) (mpAccOut w q) (w + 1) =
      (if σ eBit then val σ accB (w + 1) * val σ sqB (w + 1) % val σ Nb (w + 1)
       else val σ accB (w + 1)) ∧
    val (run (mpStepG eBit accB sqB Nb w q) σ) (mpSqOut w q) (w + 1) =
      val σ sqB (w + 1) * val σ sqB (w + 1) % val σ Nb (w + 1) := by
  unfold mpStepG mpStepSize mpAccOut mpSqOut Out at *
  have hmr := mulOutRes_loc (w + 1) (w + 1) q
  have hm1 := mulOut_spec accB sqB (w + 1) Nb (w + 1) q
    (by unfold Out; omega) (by unfold Out; omega) (by unfold Out; omega) σ
    (fun i a1 a2 => hz i a1 (by omega)) hAccN h2N
  set σ1 := run (mulOutG accB sqB (w + 1) Nb (w + 1) q) σ
  set σ2 := run (selG eBit (mulOutRes (w + 1) (w + 1) q) accB (q + mulOutSize (w + 1) (w + 1)) (w + 1)) σ1
  have hsel_at : ∀ i, σ2 i =
      if q + mulOutSize (w + 1) (w + 1) ≤ i ∧ i < q + mulOutSize (w + 1) (w + 1) + (w + 1) then
        σ1 i ^^ (if σ1 eBit then σ1 (mulOutRes (w + 1) (w + 1) q + (i - (q + mulOutSize (w + 1) (w + 1))))
                 else σ1 (accB + (i - (q + mulOutSize (w + 1) (w + 1)))))
      else σ1 i :=
    fun i => selG_spec eBit (mulOutRes (w + 1) (w + 1) q) accB (q + mulOutSize (w + 1) (w + 1)) (w + 1)
      (by omega) (by omega) (by omega) hEAcc σ1 i
  have hsel_val : val σ2 (q + mulOutSize (w + 1) (w + 1)) (w + 1) =
      if σ eBit then val σ accB (w + 1) * val σ sqB (w + 1) % val σ Nb (w + 1)
      else val σ accB (w + 1) := by
    have hv := val_selG eBit (mulOutRes (w + 1) (w + 1) q) accB (q + mulOutSize (w + 1) (w + 1)) (w + 1)
      (by omega) (by omega) (by omega) hEAcc σ1
      (fun i a1 a2 => by rw [hm1.1 i (by omega)]; exact hz i (by omega) (by omega))
    have he1 : σ1 eBit = σ eBit := hm1.1 eBit (by omega)
    have ha1 : val σ1 accB (w + 1) = val σ accB (w + 1) :=
      val_congr (fun i a1 a2 => hm1.1 i (by omega))
    rw [he1, hm1.2, ha1] at hv
    exact hv
  have hsq2 : val σ2 sqB (w + 1) = val σ sqB (w + 1) :=
    val_congr (fun i a1 a2 => by
      rw [hsel_at i]; simp only [show ¬ (q + mulOutSize (w + 1) (w + 1) ≤ i ∧
        i < q + mulOutSize (w + 1) (w + 1) + (w + 1)) by omega, ↓reduceIte]
      exact hm1.1 i (by omega))
  have hN2 : val σ2 Nb (w + 1) = val σ Nb (w + 1) :=
    val_congr (fun i a1 a2 => by
      rw [hsel_at i]; simp only [show ¬ (q + mulOutSize (w + 1) (w + 1) ≤ i ∧
        i < q + mulOutSize (w + 1) (w + 1) + (w + 1)) by omega, ↓reduceIte]
      exact hm1.1 i (by omega))
  have hm2 := mulOut_spec sqB sqB (w + 1) Nb (w + 1) (q + mulOutSize (w + 1) (w + 1) + (w + 1))
    (by unfold Out; omega) (by unfold Out; omega) (by unfold Out; omega) σ2
    (fun i a1 a2 => by
      rw [hsel_at i]; simp only [show ¬ (q + mulOutSize (w + 1) (w + 1) ≤ i ∧
        i < q + mulOutSize (w + 1) (w + 1) + (w + 1)) by omega, ↓reduceIte]
      rw [hm1.1 i (by omega)]
      exact hz i (by omega) (by omega))
    (by rw [hsq2, hN2]; exact hSqN) (by rw [hN2]; exact h2N)
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    simp only [run_append]
    rw [hm2.1 i (by omega), hsel_at i]
    simp only [show ¬ (q + mulOutSize (w + 1) (w + 1) ≤ i ∧
      i < q + mulOutSize (w + 1) (w + 1) + (w + 1)) by omega, ↓reduceIte]
    exact hm1.1 i (by omega)
  · simp only [run_append]
    have hacc3 : val (run (mulOutG sqB sqB (w + 1) Nb (w + 1)
        (q + mulOutSize (w + 1) (w + 1) + (w + 1))) σ2) (q + mulOutSize (w + 1) (w + 1)) (w + 1) =
        val σ2 (q + mulOutSize (w + 1) (w + 1)) (w + 1) :=
      val_congr (fun i a1 a2 => hm2.1 i (by omega))
    rw [hacc3, hsel_val]
  · simp only [run_append]
    rw [hm2.2, hsq2, hN2]

/-- Loop running `m` steps of modular binary exponentiation on `Eb[0..m-1]`. -/
def mpLoopG (Eb Nb w : Nat) : Nat → Nat → Nat → Nat → List AG
  | 0, _, _, _ => []
  | m + 1, accB, sqB, q =>
    mpStepG Eb accB sqB Nb w q ++
    mpLoopG (Eb + 1) Nb w m (mpAccOut w q) (mpSqOut w q) (q + mpStepSize w)

/-- Final `acc` base address after `m` steps of `mpLoopG`. -/
def mpFinalAcc (w : Nat) : Nat → Nat → Nat → Nat
  | 0, accB, _ => accB
  | m + 1, _, q => mpFinalAcc w m (mpAccOut w q) (q + mpStepSize w)

theorem mpFinalAcc_loc (w : Nat) : ∀ (m accB q : Nat),
    mpFinalAcc w m accB q = accB ∨
    (q ≤ mpFinalAcc w m accB q ∧ mpFinalAcc w m accB q + (w + 1) ≤ q + m * mpStepSize w)
  | 0, _, _ => Or.inl rfl
  | m + 1, _, q => by
    unfold mpFinalAcc
    rcases mpFinalAcc_loc w m (mpAccOut w q) (q + mpStepSize w) with h | ⟨h1, h2⟩
    · rw [h]
      refine Or.inr ⟨?_, ?_⟩
      · unfold mpAccOut; omega
      · have hstep : mpStepSize w ≤ (m + 1) * mpStepSize w :=
          Nat.le_mul_of_pos_left _ (Nat.succ_pos m)
        unfold mpAccOut mpStepSize at *; omega
    · refine Or.inr ⟨by omega, ?_⟩
      have hmul : (m + 1) * mpStepSize w = mpStepSize w + m * mpStepSize w := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      omega

theorem mpLoopG_touch (w : Nat) : ∀ (m Eb Nb accB sqB q : Nat),
    Touch (fun i => (q ≤ i ∧ i < q + m * mpStepSize w) ∨
      (Eb ≤ i ∧ i < Eb + m) ∨
      (accB ≤ i ∧ i < accB + (w + 1)) ∨ (sqB ≤ i ∧ i < sqB + (w + 1)) ∨
      (Nb ≤ i ∧ i < Nb + (w + 1))) (mpLoopG Eb Nb w m accB sqB q)
  | 0, _, _, _, _, _ => fun _ h => absurd h (List.not_mem_nil)
  | m + 1, Eb, Nb, accB, sqB, q => by
    unfold mpLoopG
    have hmul : (m + 1) * mpStepSize w = mpStepSize w + m * mpStepSize w := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    have hsq := mulOutRes_loc (w + 1) (w + 1) (q + mulOutSize (w + 1) (w + 1) + (w + 1))
    refine touch_append ?_ ?_
    · exact touch_mono (fun i h => by
        rcases h with h | h | h | h | h
        · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h))))
        (mpStepG_touch Eb accB sqB Nb w q)
    · exact touch_mono (fun i h => by
        rcases h with h | h | h | h | h
        · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
        · exact Or.inl ⟨by unfold mpAccOut at h; omega,
            by unfold mpAccOut at h; unfold mpStepSize at hmul ⊢; omega⟩
        · exact Or.inl ⟨by unfold mpSqOut at h; omega,
            by unfold mpSqOut at h; unfold mpStepSize at hmul ⊢; omega⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr h))))
        (mpLoopG_touch w m (Eb + 1) Nb (mpAccOut w q) (mpSqOut w q) (q + mpStepSize w))

theorem mpLoopG_valid (w : Nat) : ∀ (m Eb Nb accB sqB q : Nat),
    Out Eb m q (m * mpStepSize w) →
    Out accB (w + 1) q (m * mpStepSize w) →
    Out sqB (w + 1) q (m * mpStepSize w) →
    Out Nb (w + 1) q (m * mpStepSize w) →
    (Eb + m ≤ accB ∨ accB + (w + 1) ≤ Eb) →
    Valid (mpLoopG Eb Nb w m accB sqB q)
  | 0, _, _, _, _, _, _, _, _, _, _ => fun _ h => absurd h (List.not_mem_nil)
  | m + 1, Eb, Nb, accB, sqB, q, hE, hAcc, hSq, hN, hEAcc => by
    unfold mpLoopG
    unfold Out at hE hAcc hSq hN
    have hmul : (m + 1) * mpStepSize w = mpStepSize w + m * mpStepSize w := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    have hsq := mulOutRes_loc (w + 1) (w + 1) (q + mulOutSize (w + 1) (w + 1) + (w + 1))
    refine valid_append ?_ ?_
    · exact mpStepG_valid Eb accB sqB Nb w q (by omega)
        (by unfold Out; omega) (by unfold Out; omega) (by unfold Out; omega) (by omega)
    · exact mpLoopG_valid w m (Eb + 1) Nb (mpAccOut w q) (mpSqOut w q) (q + mpStepSize w)
        (by unfold Out; omega)
        (by unfold Out mpAccOut mpStepSize; omega)
        (by unfold Out mpSqOut mpStepSize; omega)
        (by unfold Out; omega)
        (by unfold mpAccOut; unfold mpStepSize at hE hmul; omega)

theorem mpLoopG_spec (w : Nat) : ∀ (m Eb Nb accB sqB q : Nat) (σ : Asg),
    Out Eb m q (m * mpStepSize w) →
    Out accB (w + 1) q (m * mpStepSize w) →
    Out sqB (w + 1) q (m * mpStepSize w) →
    Out Nb (w + 1) q (m * mpStepSize w) →
    (Eb + m ≤ accB ∨ accB + (w + 1) ≤ Eb) →
    (∀ i, q ≤ i → i < q + m * mpStepSize w → σ i = false) →
    val σ accB (w + 1) < val σ Nb (w + 1) →
    val σ sqB (w + 1) < val σ Nb (w + 1) →
    2 * val σ Nb (w + 1) ≤ 2 ^ (w + 1) →
    (∀ i, ¬ (q ≤ i ∧ i < q + m * mpStepSize w) →
      run (mpLoopG Eb Nb w m accB sqB q) σ i = σ i) ∧
    val (run (mpLoopG Eb Nb w m accB sqB q) σ) (mpFinalAcc w m accB q) (w + 1) =
      val σ accB (w + 1) * val σ sqB (w + 1) ^ val σ Eb m % val σ Nb (w + 1)
  | 0, Eb, Nb, accB, sqB, q, σ, _, _, _, _, _, _, hAccN, _, _ => by
    refine ⟨fun _ _ => rfl, ?_⟩
    simp only [mpLoopG, mpFinalAcc, run_nil, val, Nat.pow_zero, Nat.mul_one]
    exact (Nat.mod_eq_of_lt hAccN).symm
  | m + 1, Eb, Nb, accB, sqB, q, σ, hE, hAcc, hSq, hN, hEAcc, hz, hAccN, hSqN, h2N => by
    unfold mpLoopG mpFinalAcc
    unfold Out at hE hAcc hSq hN
    have hmul : (m + 1) * mpStepSize w = mpStepSize w + m * mpStepSize w := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    have hsq := mulOutRes_loc (w + 1) (w + 1) (q + mulOutSize (w + 1) (w + 1) + (w + 1))
    have hNpos : 0 < val σ Nb (w + 1) := by omega
    have hstep := mpStepG_spec Eb accB sqB Nb w q σ (by omega)
      (by unfold Out; omega) (by unfold Out; omega) (by unfold Out; omega) (by omega)
      (fun i a1 a2 => hz i a1 (by omega)) hAccN hSqN h2N
    set σ1 := run (mpStepG Eb accB sqB Nb w q) σ
    have hN1 : val σ1 Nb (w + 1) = val σ Nb (w + 1) :=
      val_congr (fun i a1 a2 => hstep.1 i (by omega))
    have hE1 : val σ1 (Eb + 1) m = val σ (Eb + 1) m :=
      val_congr (fun i a1 a2 => hstep.1 i (by omega))
    have hAcc1Lt : val σ1 (mpAccOut w q) (w + 1) < val σ1 Nb (w + 1) := by
      rw [hstep.2.1, hN1]
      split
      · exact Nat.mod_lt _ hNpos
      · exact hAccN
    have hSq1Lt : val σ1 (mpSqOut w q) (w + 1) < val σ1 Nb (w + 1) := by
      rw [hstep.2.2, hN1]
      exact Nat.mod_lt _ hNpos
    have hih := mpLoopG_spec w m (Eb + 1) Nb (mpAccOut w q) (mpSqOut w q) (q + mpStepSize w) σ1
      (by unfold Out; omega)
      (by unfold Out mpAccOut mpStepSize; omega)
      (by unfold Out mpSqOut mpStepSize; omega)
      (by unfold Out; omega)
      (by unfold mpAccOut; unfold mpStepSize at hE hmul; omega)
      (fun i a1 a2 => by rw [hstep.1 i (by omega)]; exact hz i (by omega) (by omega))
      hAcc1Lt hSq1Lt (by rw [hN1]; exact h2N)
    refine ⟨?_, ?_⟩
    · intro i hi
      rw [run_append, hih.1 i (by omega), hstep.1 i (by omega)]
    · rw [run_append, hih.2, hstep.2.1, hstep.2.2, hN1, hE1]
      set N := val σ Nb (w + 1)
      set A := val σ accB (w + 1)
      set S := val σ sqB (w + 1)
      set E := val σ (Eb + 1) m
      have hEval : val σ Eb (m + 1) = (if σ Eb then 1 else 0) + 2 * E := by simp only [val, E]; cases σ Eb <;> simp
      rw [hEval]
      have hsq_pow : (S * S % N) ^ E % N = (S ^ (2 * E)) % N := by
        rw [← Nat.pow_mod, show S * S = S ^ 2 from (Nat.pow_two S).symm, ← Nat.pow_mul]
      by_cases heb : σ Eb = true
      · simp only [heb, ↓reduceIte]
        rw [Nat.mul_mod, Nat.mod_mod, hsq_pow, ← Nat.mul_mod,
          Nat.mul_assoc, Nat.pow_add, Nat.pow_one]
      · have hebf : σ Eb = false := Bool.eq_false_iff.mpr heb
        simp only [hebf, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        rw [Nat.mul_mod, hsq_pow, ← Nat.mul_mod]

def mpSize (w m : Nat) : Nat := 2 * (w + 1) + m * mpStepSize w

def mpRes (w m p : Nat) : Nat := mpFinalAcc w m p (p + 2 * (w + 1))

/-- Forward modular binary exponentiation circuit computing `a ^ e % N` at `mpRes w m p`. -/
def mpFwdG (Ab Eb Nb w m p : Nat) : List AG :=
  [AG.x p] ++ copyG Ab (p + (w + 1)) (w + 1) ++
  mpLoopG Eb Nb w m p (p + (w + 1)) (p + 2 * (w + 1))

/-- Clean-ancilla Bennett modular binary exponentiation circuit:
    XORs `a ^ (val σ Eb m) % N` into `Tb` (width `w + 1`) and restores all `mpSize w m`
    scratch wires at `p` to `false`. -/
def modPowCleanG (Ab Eb Nb Tb w m p : Nat) : List AG :=
  mpFwdG Ab Eb Nb w m p ++ copyG (mpRes w m p) Tb (w + 1) ++ (mpFwdG Ab Eb Nb w m p).reverse

theorem mpRes_loc (w m p : Nat) :
    p ≤ mpRes w m p ∧ mpRes w m p + (w + 1) ≤ p + mpSize w m := by
  unfold mpRes mpSize
  rcases mpFinalAcc_loc w m p (p + 2 * (w + 1)) with h | ⟨h1, h2⟩ <;> omega

theorem mpFwdG_touch (Ab Eb Nb w m p : Nat) :
    Touch (fun i => (p ≤ i ∧ i < p + mpSize w m) ∨
      (Ab ≤ i ∧ i < Ab + (w + 1)) ∨ (Eb ≤ i ∧ i < Eb + m) ∨
      (Nb ≤ i ∧ i < Nb + (w + 1))) (mpFwdG Ab Eb Nb w m p) := by
  unfold mpFwdG mpSize
  refine touch_append (touch_append ?_ ?_) ?_
  · intro g hg; simp only [List.mem_singleton] at hg; subst hg; simp [AG.all]; omega
  · exact touch_mono (fun i h => by
      rcases h with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl ⟨by omega, by omega⟩)
      (copyG_touch Ab (p + (w + 1)) (w + 1))
  · exact touch_mono (fun i h => by
      rcases h with h | h | h | h | h
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr (Or.inr (Or.inr h)))
      (mpLoopG_touch w m Eb Nb p (p + (w + 1)) (p + 2 * (w + 1)))

theorem mpFwdG_valid (Ab Eb Nb w m p : Nat)
    (hA : Out Ab (w + 1) p (mpSize w m))
    (hE : Out Eb m p (mpSize w m))
    (hN : Out Nb (w + 1) p (mpSize w m)) :
    Valid (mpFwdG Ab Eb Nb w m p) := by
  unfold mpFwdG mpSize Out at *
  refine valid_append (valid_append ?_ ?_) ?_
  · intro g hg; simp only [List.mem_singleton] at hg; subst hg; simp [AG.ok]
  · exact copyG_valid Ab (p + (w + 1)) (w + 1) (by omega)
  · exact mpLoopG_valid w m Eb Nb p (p + (w + 1)) (p + 2 * (w + 1))
      (by unfold Out; omega) (by unfold Out; omega) (by unfold Out; omega)
      (by unfold Out; omega) (by omega)

theorem modPowCleanG_valid (Ab Eb Nb Tb w m p : Nat)
    (hA : Out Ab (w + 1) p (mpSize w m))
    (hE : Out Eb m p (mpSize w m))
    (hN : Out Nb (w + 1) p (mpSize w m))
    (hT : Out Tb (w + 1) p (mpSize w m)) :
    Valid (modPowCleanG Ab Eb Nb Tb w m p) := by
  have hv := mpFwdG_valid Ab Eb Nb w m p hA hE hN
  have hr := mpRes_loc w m p
  unfold modPowCleanG
  unfold Out at hT
  exact valid_append (valid_append hv (copyG_valid (mpRes w m p) Tb (w + 1) (by omega)))
    (valid_reverse hv)

theorem modPowCleanG_touch (Ab Eb Nb Tb w m p : Nat) :
    Touch (fun i => (p ≤ i ∧ i < p + mpSize w m) ∨
      (Ab ≤ i ∧ i < Ab + (w + 1)) ∨ (Eb ≤ i ∧ i < Eb + m) ∨
      (Nb ≤ i ∧ i < Nb + (w + 1)) ∨ (Tb ≤ i ∧ i < Tb + (w + 1)))
      (modPowCleanG Ab Eb Nb Tb w m p) := by
  unfold modPowCleanG
  have hr := mpRes_loc w m p
  refine touch_append (touch_append ?_ ?_) (touch_reverse ?_)
  · exact touch_mono (fun i h => by
      rcases h with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h))))
      (mpFwdG_touch Ab Eb Nb w m p)
  · exact touch_mono (fun i h => by
      rcases h with h | h
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr h))))
      (copyG_touch (mpRes w m p) Tb (w + 1))
  · exact touch_mono (fun i h => by
      rcases h with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h))))
      (mpFwdG_touch Ab Eb Nb w m p)

theorem mpSize_le (w m : Nat) : mpSize w m ≤ 40 * (m + 1) * (w + 1) ^ 2 := by
  unfold mpSize mpStepSize mulOutSize stepSize modaddSize
  have h1 : w + 1 ≤ (w + 1) ^ 2 := by
    rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos w)
  have hmul : (w + 1) * (w + 1 + 2 * (6 * (w + 1) + 2)) ≤ 17 * (w + 1) ^ 2 := by
    calc (w + 1) * (w + 1 + 2 * (6 * (w + 1) + 2))
        ≤ (w + 1) * (17 * (w + 1)) := Nat.mul_le_mul_left (w + 1) (by omega)
      _ = 17 * (w + 1) ^ 2 := by rw [Nat.pow_two, Nat.mul_left_comm]
  have hms : m * ((w + 1 + (w + 1) * (w + 1 + 2 * (6 * (w + 1) + 2))) + (w + 1) +
      (w + 1 + (w + 1) * (w + 1 + 2 * (6 * (w + 1) + 2)))) ≤ 40 * m * (w + 1) ^ 2 := by
    calc m * ((w + 1 + (w + 1) * (w + 1 + 2 * (6 * (w + 1) + 2))) + (w + 1) +
            (w + 1 + (w + 1) * (w + 1 + 2 * (6 * (w + 1) + 2))))
        ≤ m * (40 * (w + 1) ^ 2) := Nat.mul_le_mul_left m (by omega)
      _ = 40 * m * (w + 1) ^ 2 := by rw [Nat.mul_left_comm, Nat.mul_assoc]
  have hexp : 40 * (m + 1) * (w + 1) ^ 2 = 40 * m * (w + 1) ^ 2 + 40 * (w + 1) ^ 2 := by
    rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
  rw [hexp]; omega

theorem length_mpStepG (eBit accB sqB Nb w q : Nat) :
    (mpStepG eBit accB sqB Nb w q).length =
      2 * ((w + 1) * (33 * (w + 1) + 6)) + (2 * (w + 1) + 2) := by
  unfold mpStepG selG mulOutG
  simp only [List.length_append, List.length_cons, List.length_nil,
    length_mulLoopG, length_ccopyG]
  generalize (w + 1) * (33 * (w + 1) + 6) = M
  omega

theorem length_mpLoopG (w : Nat) : ∀ (m Eb Nb accB sqB q : Nat),
    (mpLoopG Eb Nb w m accB sqB q).length =
      m * (2 * ((w + 1) * (33 * (w + 1) + 6)) + (2 * (w + 1) + 2))
  | 0, _, _, _, _, _ => by simp [mpLoopG]
  | m + 1, Eb, Nb, accB, sqB, q => by
    rw [mpLoopG, List.length_append, length_mpStepG, length_mpLoopG w m,
      Nat.add_mul m 1, Nat.one_mul, Nat.add_comm]

theorem length_modPowCleanG_poly (Ab Eb Nb Tb w m p : Nat) :
    (modPowCleanG Ab Eb Nb Tb w m p).length ≤ 200 * (m + 1) * (w + 1) ^ 2 := by
  unfold modPowCleanG mpFwdG
  simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil,
    length_copyG, length_mpLoopG]
  have h1 : w + 1 ≤ (w + 1) ^ 2 := by
    rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos w)
  have hstep : 2 * ((w + 1) * (33 * (w + 1) + 6)) + (2 * (w + 1) + 2) ≤ 90 * (w + 1) ^ 2 := by
    have hm : (w + 1) * (33 * (w + 1) + 6) ≤ 39 * (w + 1) ^ 2 := by
      calc (w + 1) * (33 * (w + 1) + 6)
          ≤ (w + 1) * (39 * (w + 1)) := Nat.mul_le_mul_left (w + 1) (by omega)
        _ = 39 * (w + 1) ^ 2 := by rw [Nat.pow_two, Nat.mul_left_comm]
    have h1' : 1 ≤ (w + 1) ^ 2 := Nat.le_trans (Nat.succ_pos w) h1
    omega
  have hml : m * (2 * ((w + 1) * (33 * (w + 1) + 6)) + (2 * (w + 1) + 2)) ≤
      90 * m * (w + 1) ^ 2 := by
    calc m * (2 * ((w + 1) * (33 * (w + 1) + 6)) + (2 * (w + 1) + 2))
        ≤ m * (90 * (w + 1) ^ 2) := Nat.mul_le_mul_left m hstep
      _ = 90 * m * (w + 1) ^ 2 := by rw [Nat.mul_left_comm, Nat.mul_assoc]
  have h1' : 1 ≤ (w + 1) ^ 2 := Nat.le_trans (Nat.succ_pos w) h1
  have hexp : 200 * (m + 1) * (w + 1) ^ 2 = 200 * m * (w + 1) ^ 2 + 200 * (w + 1) ^ 2 := by
    rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
  rw [hexp]
  generalize m * (2 * ((w + 1) * (33 * (w + 1) + 6)) + (2 * (w + 1) + 2)) = X at hml ⊢
  generalize (w + 1) ^ 2 = sq at h1 h1' hml ⊢
  have h200 : 2 * (90 * m * sq) ≤ 200 * m * sq := by
    have h180 : 2 * (90 * m * sq) = 180 * (m * sq) := by rw [Nat.mul_assoc, ← Nat.mul_assoc]
    have h200' : 200 * m * sq = 200 * (m * sq) := Nat.mul_assoc _ _ _
    omega
  omega

/-- **PROVED.** `modPowCleanG` XORs `a ^ (val σ Eb m) % N` into `Tb` (width `w + 1`) cleanly,
    restoring all scratch wires to `false`. -/
theorem modPowCleanG_spec (Ab Eb Nb Tb w m p : Nat) (σ : Asg)
    (hA : Out Ab (w + 1) p (mpSize w m))
    (hE : Out Eb m p (mpSize w m))
    (hN : Out Nb (w + 1) p (mpSize w m))
    (hT : Out Tb (w + 1) p (mpSize w m))
    (hAT : Ab + (w + 1) ≤ Tb ∨ Tb + (w + 1) ≤ Ab)
    (hET : Eb + m ≤ Tb ∨ Tb + (w + 1) ≤ Eb)
    (hNT : Nb + (w + 1) ≤ Tb ∨ Tb + (w + 1) ≤ Nb)
    (hz : ∀ i, p ≤ i → i < p + mpSize w m → σ i = false)
    (hN2 : 2 ≤ val σ Nb (w + 1)) (hNw : val σ Nb (w + 1) ≤ 2 ^ w)
    (ha : val σ Ab (w + 1) < val σ Nb (w + 1)) :
    let res := val σ Ab (w + 1) ^ val σ Eb m % val σ Nb (w + 1)
    run (modPowCleanG Ab Eb Nb Tb w m p) σ = fun i =>
      if Tb ≤ i ∧ i < Tb + (w + 1) then σ i ^^ natBit res (i - Tb) else σ i := by
  intro res
  have hA' : Ab + (w + 1) ≤ p ∨ p + (2 * (w + 1) + m * mpStepSize w) ≤ Ab := hA
  have hE' : Eb + m ≤ p ∨ p + (2 * (w + 1) + m * mpStepSize w) ≤ Eb := hE
  have hN' : Nb + (w + 1) ≤ p ∨ p + (2 * (w + 1) + m * mpStepSize w) ≤ Nb := hN
  have hT' : Tb + (w + 1) ≤ p ∨ p + (2 * (w + 1) + m * mpStepSize w) ≤ Tb := hT
  have hfwd_out : ∀ i, ¬ (p ≤ i ∧ i < p + mpSize w m) →
      run (mpFwdG Ab Eb Nb w m p) σ i = σ i := by
    intro i hi
    unfold mpFwdG mpSize at *
    rw [run_append, run_append]
    set σ0 := run [AG.x p] σ
    set σ1 := run (copyG Ab (p + (w + 1)) (w + 1)) σ0
    have hloop := mpLoopG_spec w m Eb Nb p (p + (w + 1)) (p + 2 * (w + 1)) σ1
      (by unfold Out; omega) (by unfold Out; omega) (by unfold Out; omega)
      (by unfold Out; omega) (by omega)
      (fun j hj1 hj2 => by
        have h1 : σ1 j = σ0 j := by
          simp only [σ1]; rw [copyG_spec Ab (p + (w + 1)) (w + 1) (by omega)]
          simp [show ¬ (p + (w + 1) ≤ j ∧ j < p + (w + 1) + (w + 1)) by omega]
        rw [h1]; simp only [σ0, run_cons, run_nil, AG.step, show j ≠ p by omega, ↓reduceIte]
        exact hz j (by omega) (by omega))
      (by
        have h1 : val σ1 p (w + 1) = 1 := by
          have hbit : ∀ j, p ≤ j → j < p + (w + 1) → σ1 j = (j == p) := by
            intro j hj1 hj2
            simp only [σ1]; rw [copyG_spec Ab (p + (w + 1)) (w + 1) (by omega)]
            simp only [show ¬ (p + (w + 1) ≤ j ∧ j < p + (w + 1) + (w + 1)) by omega, ↓reduceIte]
            simp only [σ0, run_cons, run_nil, AG.step]
            by_cases hjp : j = p
            · rw [hjp]; simp [hz p (Nat.le_refl p) (by omega)]
            · simp [hjp, hz j hj1 (by omega)]
          simp [val, hbit p (Nat.le_refl p) (by omega)]
          have hzrest : val σ1 (p + 1) w = 0 :=
            val_zero (fun j hj1 hj2 => by rw [hbit j (by omega) (by omega)]; simp [show j ≠ p by omega])
          rw [hzrest]
        have hN1 : val σ1 Nb (w + 1) = val σ Nb (w + 1) :=
          val_congr (fun j hj1 hj2 => by
            simp only [σ1]; rw [copyG_spec Ab (p + (w + 1)) (w + 1) (by omega)]
            simp only [show ¬ (p + (w + 1) ≤ j ∧ j < p + (w + 1) + (w + 1)) by omega, ↓reduceIte]
            simp [σ0, run_cons, run_nil, AG.step, show j ≠ p by omega])
        rw [h1, hN1]; omega)
      (by
        have hsq1 : val σ1 (p + (w + 1)) (w + 1) = val σ Ab (w + 1) := by
          have hsh : ∀ k, k ≤ w + 1 →
              val σ1 (p + (w + 1) + (w + 1 - k)) k = val σ (Ab + (w + 1 - k)) k := by
            intro k hk
            induction k with
            | zero => rfl
            | succ k ih =>
              simp only [val]
              have hcp := copyG_spec Ab (p + (w + 1)) (w + 1) (by omega) σ0 (p + (w + 1) + (w + 1 - (k + 1)))
              have hmem : p + (w + 1) ≤ p + (w + 1) + (w + 1 - (k + 1)) ∧
                  p + (w + 1) + (w + 1 - (k + 1)) < p + (w + 1) + (w + 1) := by omega
              simp only [hmem, and_self, ↓reduceIte] at hcp
              have hsub : p + (w + 1) + (w + 1 - (k + 1)) - (p + (w + 1)) = w + 1 - (k + 1) := by omega
              rw [hsub] at hcp
              have hz0 : σ0 (p + (w + 1) + (w + 1 - (k + 1))) = false := by
                simp only [σ0, run_cons, run_nil, AG.step,
                  show p + (w + 1) + (w + 1 - (k + 1)) ≠ p by omega, ↓reduceIte]
                exact hz _ (by omega) (by omega)
              have hA0 : σ0 (Ab + (w + 1 - (k + 1))) = σ (Ab + (w + 1 - (k + 1))) := by
                simp only [σ0, run_cons, run_nil, AG.step,
                  show Ab + (w + 1 - (k + 1)) ≠ p by omega, ↓reduceIte]
              rw [show σ1 (p + (w + 1) + (w + 1 - (k + 1))) = σ (Ab + (w + 1 - (k + 1))) by
                change run (copyG Ab (p + (w + 1)) (w + 1)) σ0 _ = _
                rw [hcp, hz0, hA0, Bool.false_xor]]
              rw [show p + (w + 1) + (w + 1 - (k + 1)) + 1 = p + (w + 1) + (w + 1 - k) by omega,
                show Ab + (w + 1 - (k + 1)) + 1 = Ab + (w + 1 - k) by omega, ih (by omega)]
          simpa using hsh (w + 1) (Nat.le_refl _)
        have hN1 : val σ1 Nb (w + 1) = val σ Nb (w + 1) :=
          val_congr (fun j hj1 hj2 => by
            simp only [σ1]; rw [copyG_spec Ab (p + (w + 1)) (w + 1) (by omega)]
            simp only [show ¬ (p + (w + 1) ≤ j ∧ j < p + (w + 1) + (w + 1)) by omega, ↓reduceIte]
            simp [σ0, run_cons, run_nil, AG.step, show j ≠ p by omega])
        rw [hsq1, hN1]; exact ha)
      (by
        have hN1 : val σ1 Nb (w + 1) = val σ Nb (w + 1) :=
          val_congr (fun j hj1 hj2 => by
            simp only [σ1]; rw [copyG_spec Ab (p + (w + 1)) (w + 1) (by omega)]
            simp only [show ¬ (p + (w + 1) ≤ j ∧ j < p + (w + 1) + (w + 1)) by omega, ↓reduceIte]
            simp [σ0, run_cons, run_nil, AG.step, show j ≠ p by omega])
        rw [hN1, Nat.pow_succ]; omega)
    rw [hloop.1 i (by omega)]
    simp only [σ1]; rw [copyG_spec Ab (p + (w + 1)) (w + 1) (by omega)]
    simp only [show ¬ (p + (w + 1) ≤ i ∧ i < p + (w + 1) + (w + 1)) by omega, ↓reduceIte]
    simp [σ0, run_cons, run_nil, AG.step, show i ≠ p by omega]
  have hfwd_val : val (run (mpFwdG Ab Eb Nb w m p) σ) (mpRes w m p) (w + 1) = res := by
    unfold mpFwdG mpRes mpSize at *
    rw [run_append, run_append]
    set σ0 := run [AG.x p] σ
    set σ1 := run (copyG Ab (p + (w + 1)) (w + 1)) σ0
    have h1 : val σ1 p (w + 1) = 1 := by
      have hbit : ∀ j, p ≤ j → j < p + (w + 1) → σ1 j = (j == p) := by
        intro j hj1 hj2
        simp only [σ1]; rw [copyG_spec Ab (p + (w + 1)) (w + 1) (by omega)]
        simp only [show ¬ (p + (w + 1) ≤ j ∧ j < p + (w + 1) + (w + 1)) by omega, ↓reduceIte]
        simp only [σ0, run_cons, run_nil, AG.step]
        by_cases hjp : j = p
        · rw [hjp]; simp [hz p (Nat.le_refl p) (by omega)]
        · simp [hjp, hz j hj1 (by omega)]
      simp [val, hbit p (Nat.le_refl p) (by omega)]
      have hzrest : val σ1 (p + 1) w = 0 :=
        val_zero (fun j hj1 hj2 => by rw [hbit j (by omega) (by omega)]; simp [show j ≠ p by omega])
      rw [hzrest]
    have hsq1 : val σ1 (p + (w + 1)) (w + 1) = val σ Ab (w + 1) := by
      have hsh : ∀ k, k ≤ w + 1 →
          val σ1 (p + (w + 1) + (w + 1 - k)) k = val σ (Ab + (w + 1 - k)) k := by
        intro k hk
        induction k with
        | zero => rfl
        | succ k ih =>
          simp only [val]
          have hcp := copyG_spec Ab (p + (w + 1)) (w + 1) (by omega) σ0 (p + (w + 1) + (w + 1 - (k + 1)))
          have hmem : p + (w + 1) ≤ p + (w + 1) + (w + 1 - (k + 1)) ∧
              p + (w + 1) + (w + 1 - (k + 1)) < p + (w + 1) + (w + 1) := by omega
          simp only [hmem, and_self, ↓reduceIte] at hcp
          have hsub : p + (w + 1) + (w + 1 - (k + 1)) - (p + (w + 1)) = w + 1 - (k + 1) := by omega
          rw [hsub] at hcp
          have hz0 : σ0 (p + (w + 1) + (w + 1 - (k + 1))) = false := by
            simp only [σ0, run_cons, run_nil, AG.step,
              show p + (w + 1) + (w + 1 - (k + 1)) ≠ p by omega, ↓reduceIte]
            exact hz _ (by omega) (by omega)
          have hA0 : σ0 (Ab + (w + 1 - (k + 1))) = σ (Ab + (w + 1 - (k + 1))) := by
            simp only [σ0, run_cons, run_nil, AG.step,
              show Ab + (w + 1 - (k + 1)) ≠ p by omega, ↓reduceIte]
          rw [show σ1 (p + (w + 1) + (w + 1 - (k + 1))) = σ (Ab + (w + 1 - (k + 1))) by
            change run (copyG Ab (p + (w + 1)) (w + 1)) σ0 _ = _
            rw [hcp, hz0, hA0, Bool.false_xor]]
          rw [show p + (w + 1) + (w + 1 - (k + 1)) + 1 = p + (w + 1) + (w + 1 - k) by omega,
            show Ab + (w + 1 - (k + 1)) + 1 = Ab + (w + 1 - k) by omega, ih (by omega)]
      simpa using hsh (w + 1) (Nat.le_refl _)
    have hN1 : val σ1 Nb (w + 1) = val σ Nb (w + 1) :=
      val_congr (fun j hj1 hj2 => by
        simp only [σ1]; rw [copyG_spec Ab (p + (w + 1)) (w + 1) (by omega)]
        simp only [show ¬ (p + (w + 1) ≤ j ∧ j < p + (w + 1) + (w + 1)) by omega, ↓reduceIte]
        simp [σ0, run_cons, run_nil, AG.step, show j ≠ p by omega])
    have hE1 : val σ1 Eb m = val σ Eb m :=
      val_congr (fun j hj1 hj2 => by
        simp only [σ1]; rw [copyG_spec Ab (p + (w + 1)) (w + 1) (by omega)]
        simp only [show ¬ (p + (w + 1) ≤ j ∧ j < p + (w + 1) + (w + 1)) by omega, ↓reduceIte]
        simp [σ0, run_cons, run_nil, AG.step, show j ≠ p by omega])
    have hloop := mpLoopG_spec w m Eb Nb p (p + (w + 1)) (p + 2 * (w + 1)) σ1
      (by unfold Out; omega) (by unfold Out; omega) (by unfold Out; omega)
      (by unfold Out; omega) (by omega)
      (fun j hj1 hj2 => by
        simp only [σ1]; rw [copyG_spec Ab (p + (w + 1)) (w + 1) (by omega)]
        simp only [show ¬ (p + (w + 1) ≤ j ∧ j < p + (w + 1) + (w + 1)) by omega, ↓reduceIte]
        simp only [σ0, run_cons, run_nil, AG.step, show j ≠ p by omega, ↓reduceIte]
        exact hz j (by omega) (by omega))
      (by rw [h1, hN1]; omega) (by rw [hsq1, hN1]; exact ha)
      (by rw [hN1, Nat.pow_succ]; omega)
    rw [hloop.2, h1, hsq1, hE1, hN1, Nat.one_mul]
  have hv := mpFwdG_valid Ab Eb Nb w m p hA hE hN
  have hr := mpRes_loc w m p
  have hcopy_disj : mpRes w m p + (w + 1) ≤ Tb ∨ Tb + (w + 1) ≤ mpRes w m p := by
    unfold mpSize at hr; omega
  have hben := bennett (P := fun i => (p ≤ i ∧ i < p + mpSize w m) ∨
      (Ab ≤ i ∧ i < Ab + (w + 1)) ∨ (Eb ≤ i ∧ i < Eb + m) ∨
      (Nb ≤ i ∧ i < Nb + (w + 1)))
    (Q := fun i => Tb ≤ i ∧ i < Tb + (w + 1))
    (mpFwdG_touch Ab Eb Nb w m p) hv (copyG_writes (mpRes w m p) Tb (w + 1))
    (fun i hp hq => by
      unfold mpSize at hp
      rcases hp with h | h | h | h <;> omega)
    σ
  unfold modPowCleanG
  funext i
  by_cases hi : Tb ≤ i ∧ i < Tb + (w + 1)
  · have hnotP : ¬ ((p ≤ i ∧ i < p + mpSize w m) ∨
        (Ab ≤ i ∧ i < Ab + (w + 1)) ∨ (Eb ≤ i ∧ i < Eb + m) ∨
        (Nb ≤ i ∧ i < Nb + (w + 1))) := by
      unfold mpSize; omega
    rw [hben.2 i hnotP, copyG_spec (mpRes w m p) Tb (w + 1) hcopy_disj]
    simp only [hi]
    have hTσ : run (mpFwdG Ab Eb Nb w m p) σ i = σ i :=
      hfwd_out i (by unfold mpSize; omega)
    have hbit := natBit_val_eq (run (mpFwdG Ab Eb Nb w m p) σ) (mpRes w m p) (w + 1) (i - Tb) (by omega)
    rw [hTσ, ← hbit, hfwd_val]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hi)]
    by_cases hP : (p ≤ i ∧ i < p + mpSize w m) ∨
        (Ab ≤ i ∧ i < Ab + (w + 1)) ∨ (Eb ≤ i ∧ i < Eb + m) ∨
        (Nb ≤ i ∧ i < Nb + (w + 1))
    · exact hben.1 i hP
    · rw [hben.2 i hP, copyG_spec (mpRes w m p) Tb (w + 1) hcopy_disj,
        ite_eq_right_iff.mpr (fun h => absurd h hi)]
      exact hfwd_out i (fun h => hP (Or.inl h))

/-! ### Part 2: Clean-Ancilla Nat Decrement (`dec1CleanG`, `0 - 1 = 0`) -/

def d1OffZ (_w : Nat) : Nat := 0
def d1OffIsZ (_w : Nat) : Nat := 1
def d1OffOnes (w : Nat) : Nat := 1 + (w + 1)
def d1OffCar (w : Nat) : Nat := d1OffOnes w + (w + 1)
def d1OffSum (w : Nat) : Nat := d1OffCar w + (w + 2)
def d1OffZero (w : Nat) : Nat := d1OffSum w + (w + 1)
def d1OffRes (w : Nat) : Nat := d1OffZero w + (w + 1)
def dec1Size (w : Nat) : Nat := d1OffRes w + (w + 1)

/-- Forward `Nat` decrement: computes `val σ Yb (w + 1) - 1` (with `0 - 1 = 0`) at `p + d1OffRes w`. -/
def dec1FwdG (Yb w p : Nat) : List AG :=
  isZeroG Yb (p + d1OffZ w) (w + 1) (p + d1OffIsZ w) ++
  notG (p + d1OffOnes w) (w + 1) ++
  addG Yb (p + d1OffOnes w) (p + d1OffCar w) (p + d1OffSum w) (w + 1) ++
  selG (p + d1OffZ w) (p + d1OffZero w) (p + d1OffSum w) (p + d1OffRes w) (w + 1)

/-- Clean-ancilla Bennett `Nat` decrement: XORs `(val σ Yb (w + 1) - 1)` into `Tb` (width `w + 1`)
    and restores all `dec1Size w` scratch wires at `p` to `false`. -/
def dec1CleanG (Yb Tb w p : Nat) : List AG :=
  dec1FwdG Yb w p ++ copyG (p + d1OffRes w) Tb (w + 1) ++ (dec1FwdG Yb w p).reverse

theorem dec1Size_le (w : Nat) : dec1Size w ≤ 10 * (w + 1) := by
  unfold dec1Size d1OffRes d1OffZero d1OffSum d1OffCar d1OffOnes
  omega

private theorem isZeroG_touch_local (A t n p : Nat) (hn : 0 < n) :
    Touch (fun i => i = t ∨ (A ≤ i ∧ i < A + n) ∨ (p ≤ i ∧ i < p + n)) (isZeroG A t n p) := by
  unfold isZeroG
  simp only [Nat.ne_of_gt hn, ↓reduceIte]
  have h1 := notG_touch A n
  have h2 := andChainAux_touch A p n
  refine touch_append (touch_append (touch_append (touch_append ?_ ?_) ?_) ?_) ?_
  · exact touch_mono (fun i h => Or.inr (Or.inl h)) h1
  · exact touch_mono (fun i h => by rcases h with h | h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h)) h2
  · intro g hg; simp only [List.mem_singleton] at hg; subst hg; simp [AG.all]; omega
  · exact touch_reverse (touch_mono (fun i h => by rcases h with h | h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h)) h2)
  · exact touch_mono (fun i h => Or.inr (Or.inl h)) h1

private theorem isZeroG_valid_local (A t n p : Nat) (hn : 0 < n)
    (hAp : Out A n p n) (htp : t < p ∨ p + n ≤ t) :
    Valid (isZeroG A t n p) := by
  unfold isZeroG
  simp only [Nat.ne_of_gt hn, ↓reduceIte]
  have h2 := andChainAux_valid A p n hAp
  refine valid_append (valid_append (valid_append (valid_append (notG_valid A n) h2) ?_) (valid_reverse h2)) (notG_valid A n)
  intro g hg; simp only [List.mem_singleton] at hg; subst hg; simp [AG.ok]; omega

theorem dec1FwdG_touch (Yb w p : Nat) :
    Touch (fun i => (p ≤ i ∧ i < p + dec1Size w) ∨ (Yb ≤ i ∧ i < Yb + (w + 1)))
      (dec1FwdG Yb w p) := by
  unfold dec1FwdG dec1Size d1OffRes d1OffZero d1OffSum d1OffCar d1OffOnes d1OffIsZ d1OffZ
  refine touch_append (touch_append (touch_append ?_ ?_) ?_) ?_
  · exact touch_mono (fun i h => by
      rcases h with h | h | h
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr h
      · exact Or.inl ⟨by omega, by omega⟩)
      (isZeroG_touch_local Yb (p + 0) (w + 1) (p + 1) (Nat.succ_pos w))
  · exact touch_mono (fun i h => Or.inl ⟨by omega, by omega⟩) (notG_touch _ _)
  · exact touch_mono (fun i h => by
      rcases h with h | h | h | h
      · exact Or.inr h
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inl ⟨by omega, by omega⟩)
      (addG_touch _ _ _ _ _)
  · unfold selG
    refine touch_append (touch_append (touch_append ?_ ?_) ?_) ?_
    · exact touch_mono (fun i h => by rcases h with h | h | h <;> exact Or.inl ⟨by omega, by omega⟩)
        (ccopyG_touch _ _ _ _)
    · intro g hg; simp only [List.mem_singleton] at hg; subst hg; simp [AG.all]; omega
    · exact touch_mono (fun i h => by rcases h with h | h | h <;> exact Or.inl ⟨by omega, by omega⟩)
        (ccopyG_touch _ _ _ _)
    · intro g hg; simp only [List.mem_singleton] at hg; subst hg; simp [AG.all]; omega

theorem dec1FwdG_writes (Yb w p : Nat) :
    WritesIn (fun i => (p ≤ i ∧ i < p + dec1Size w) ∨ (Yb ≤ i ∧ i < Yb + (w + 1))) (dec1FwdG Yb w p) :=
  writes_of_touch (dec1FwdG_touch Yb w p)

theorem dec1FwdG_valid (Yb w p : Nat) (hY : Out Yb (w + 1) p (dec1Size w)) :
    Valid (dec1FwdG Yb w p) := by
  unfold dec1FwdG dec1Size d1OffRes d1OffZero d1OffSum d1OffCar d1OffOnes d1OffIsZ d1OffZ Out at *
  refine valid_append (valid_append (valid_append ?_ ?_) ?_) ?_
  · exact isZeroG_valid_local Yb (p + 0) (w + 1) (p + 1) (Nat.succ_pos w)
      (by unfold Out; omega) (by omega)
  · exact notG_valid _ _
  · exact addG_valid _ _ _ _ _ (by unfold DisjAdd; omega)
  · unfold selG
    refine valid_append (valid_append (valid_append ?_ ?_) ?_) ?_
    · exact ccopyG_valid _ _ _ _ (by omega) (by omega)
    · intro g hg; simp only [List.mem_singleton] at hg; subst hg; simp [AG.ok]
    · exact ccopyG_valid _ _ _ _ (by omega) (by omega)
    · intro g hg; simp only [List.mem_singleton] at hg; subst hg; simp [AG.ok]

theorem dec1CleanG_valid (Yb Tb w p : Nat)
    (hY : Out Yb (w + 1) p (dec1Size w)) (hT : Out Tb (w + 1) p (dec1Size w)) :
    Valid (dec1CleanG Yb Tb w p) := by
  have hv := dec1FwdG_valid Yb w p hY
  unfold dec1CleanG
  unfold dec1Size d1OffRes d1OffZero d1OffSum d1OffCar d1OffOnes Out at hT
  unfold d1OffRes d1OffZero d1OffSum d1OffCar d1OffOnes
  exact valid_append (valid_append hv (copyG_valid _ Tb (w + 1) (by omega)))
    (valid_reverse hv)

theorem dec1CleanG_touch (Yb Tb w p : Nat) :
    Touch (fun i => (p ≤ i ∧ i < p + dec1Size w) ∨
      (Yb ≤ i ∧ i < Yb + (w + 1)) ∨ (Tb ≤ i ∧ i < Tb + (w + 1)))
      (dec1CleanG Yb Tb w p) := by
  unfold dec1CleanG
  refine touch_append (touch_append ?_ ?_) (touch_reverse ?_)
  · exact touch_mono (fun i h => by rcases h with h | h; exact Or.inl h; exact Or.inr (Or.inl h))
      (dec1FwdG_touch Yb w p)
  · exact touch_mono (fun i h => by
      rcases h with h | h
      · exact Or.inl ⟨by omega, by unfold dec1Size; omega⟩
      · exact Or.inr (Or.inr h))
      (copyG_touch (p + d1OffRes w) Tb (w + 1))
  · exact touch_mono (fun i h => by rcases h with h | h; exact Or.inl h; exact Or.inr (Or.inl h))
      (dec1FwdG_touch Yb w p)

theorem length_dec1CleanG_poly (Yb Tb w p : Nat) :
    (dec1CleanG Yb Tb w p).length ≤ 40 * (w + 1) := by
  unfold dec1CleanG dec1FwdG selG
  simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil,
    length_copyG, length_notG, length_addG, length_ccopyG]
  have hiz := length_isZeroG Yb (p + d1OffZ w) (w + 1) (p + d1OffIsZ w)
  omega

/-- **PROVED.** `dec1CleanG` XORs `val σ Yb (w + 1) - 1` (in `Nat`, so `0 - 1 = 0`) into `Tb`
    cleanly, restoring all scratch wires to `false`. -/
theorem dec1CleanG_spec (Yb Tb w p : Nat) (σ : Asg)
    (hY : Out Yb (w + 1) p (dec1Size w)) (hT : Out Tb (w + 1) p (dec1Size w))
    (hYT : Yb + (w + 1) ≤ Tb ∨ Tb + (w + 1) ≤ Yb)
    (hz : ∀ i, p ≤ i → i < p + dec1Size w → σ i = false) :
    let y := val σ Yb (w + 1)
    run (dec1CleanG Yb Tb w p) σ = fun i =>
      if Tb ≤ i ∧ i < Tb + (w + 1) then σ i ^^ natBit (y - 1) (i - Tb) else σ i := by
  intro y
  have hY' : Yb + (w + 1) ≤ p ∨ p + dec1Size w ≤ Yb := hY
  have hT' : Tb + (w + 1) ≤ p ∨ p + dec1Size w ≤ Tb := hT
  have hfwd_val : val (run (dec1FwdG Yb w p) σ) (p + d1OffRes w) (w + 1) = y - 1 := by
    unfold dec1FwdG
    simp only [run_append]
    have hiz := isZeroG_spec Yb (p + d1OffZ w) (w + 1) (p + d1OffIsZ w)
      (by unfold Out d1OffIsZ dec1Size d1OffRes d1OffZero d1OffSum d1OffCar d1OffOnes at *; omega)
      (by unfold d1OffZ dec1Size d1OffRes d1OffZero d1OffSum d1OffCar d1OffOnes at *; omega)
      (by unfold d1OffZ d1OffIsZ; omega)
      σ (fun i a1 a2 => hz i (by unfold d1OffIsZ at a1; omega)
        (by unfold d1OffIsZ dec1Size d1OffRes d1OffZero d1OffSum d1OffCar d1OffOnes at *; omega))
    set σ1 := run (isZeroG Yb (p + d1OffZ w) (w + 1) (p + d1OffIsZ w)) σ
    have hσ1_at : ∀ i, σ1 i = if i = p then σ p ^^ decide (y = 0) else σ i := by
      intro i; exact congrFun hiz i
    set σ2 := run (notG (p + d1OffOnes w) (w + 1)) σ1
    have hσ2_at : ∀ i, σ2 i =
        if p + d1OffOnes w ≤ i ∧ i < p + d1OffOnes w + (w + 1) then !σ1 i else σ1 i :=
      fun i => notG_spec (p + d1OffOnes w) (w + 1) σ1 i
    have hY2 : val σ2 Yb (w + 1) = y :=
      val_congr (fun i a1 a2 => by
        rw [hσ2_at i]; simp only [show ¬ (p + d1OffOnes w ≤ i ∧ i < p + d1OffOnes w + (w + 1)) by
          unfold dec1Size d1OffRes d1OffZero d1OffSum d1OffCar d1OffOnes at *; omega, ↓reduceIte]
        rw [hσ1_at i]; simp [show i ≠ p by
          unfold dec1Size d1OffRes d1OffZero d1OffSum d1OffCar d1OffOnes at *; omega])
    have hOnes2 : val σ2 (p + d1OffOnes w) (w + 1) = 2 ^ (w + 1) - 1 := by
      apply val_ones
      intro i a1 a2
      rw [hσ2_at i]; simp only [a1, a2, and_self, ↓reduceIte]
      rw [hσ1_at i]; simp only [show i ≠ p by unfold d1OffOnes at *; omega, ↓reduceIte]
      rw [hz i (by unfold d1OffOnes at *; omega)
        (by unfold dec1Size d1OffRes d1OffZero d1OffSum d1OffCar d1OffOnes at *; omega)]
      rfl
    set σ3 := run (addG Yb (p + d1OffOnes w) (p + d1OffCar w) (p + d1OffSum w) (w + 1)) σ2
    have hadd_frame : ∀ i, ¬ ((p + d1OffCar w < i ∧ i ≤ p + d1OffCar w + (w + 1)) ∨
        (p + d1OffSum w ≤ i ∧ i < p + d1OffSum w + (w + 1))) → σ3 i = σ2 i :=
      fun i hi => run_frame (addG_writes Yb (p + d1OffOnes w) (p + d1OffCar w) (p + d1OffSum w) (w + 1)) σ2 hi
    have hadd_val := addG_val Yb (p + d1OffOnes w) (p + d1OffCar w) (p + d1OffSum w) (w + 1)
      (by unfold dec1Size d1OffRes d1OffZero d1OffSum d1OffCar d1OffOnes at hY'; unfold DisjAdd d1OffSum d1OffCar d1OffOnes; omega)
      σ2
      (fun i a1 a2 => by
        rw [hσ2_at i]; simp only [show ¬ (p + d1OffOnes w ≤ i ∧ i < p + d1OffOnes w + (w + 1)) by
          unfold d1OffCar d1OffOnes at *; omega, ↓reduceIte]
        rw [hσ1_at i]; simp only [show i ≠ p by unfold d1OffCar d1OffOnes at *; omega, ↓reduceIte]
        exact hz i (by unfold d1OffCar d1OffOnes at *; omega)
          (by unfold dec1Size d1OffRes d1OffZero d1OffSum d1OffCar d1OffOnes at *; omega))
      (fun i a1 a2 => by
        rw [hσ2_at i]; simp only [show ¬ (p + d1OffOnes w ≤ i ∧ i < p + d1OffOnes w + (w + 1)) by
          unfold d1OffSum d1OffCar d1OffOnes at *; omega, ↓reduceIte]
        rw [hσ1_at i]; simp only [show i ≠ p by unfold d1OffSum d1OffCar d1OffOnes at *; omega, ↓reduceIte]
        exact hz i (by unfold d1OffSum d1OffCar d1OffOnes at *; omega)
          (by unfold dec1Size d1OffRes d1OffZero d1OffSum d1OffCar d1OffOnes at *; omega))
    have hc0 : σ2 (p + d1OffCar w) = false := by
      rw [hσ2_at (p + d1OffCar w)]
      simp only [show ¬ (p + d1OffOnes w ≤ p + d1OffCar w ∧ p + d1OffCar w < p + d1OffOnes w + (w + 1)) by
        unfold d1OffCar d1OffOnes; omega, ↓reduceIte]
      rw [hσ1_at (p + d1OffCar w)]
      simp only [show p + d1OffCar w ≠ p by unfold d1OffCar d1OffOnes; omega, ↓reduceIte]
      exact hz _ (by unfold d1OffCar d1OffOnes; omega)
        (by unfold dec1Size d1OffRes d1OffZero d1OffSum d1OffCar d1OffOnes; omega)
    have hsum3 : val σ3 (p + d1OffSum w) (w + 1) = (y + (2 ^ (w + 1) - 1)) % 2 ^ (w + 1) := by
      change val σ3 (p + d1OffSum w) (w + 1) + 2 ^ (w + 1) * (σ3 (p + d1OffCar w + (w + 1))).toNat = _ at hadd_val
      rw [hY2, hOnes2, hc0] at hadd_val
      simp only [Bool.toNat_false, Nat.add_zero] at hadd_val
      have hlt : val σ3 (p + d1OffSum w) (w + 1) < 2 ^ (w + 1) := val_lt _ _ _
      have hmod := congrArg (· % 2 ^ (w + 1)) hadd_val
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt] at hmod
      exact hmod
    have hzero3 : val σ3 (p + d1OffZero w) (w + 1) = 0 :=
      val_zero (fun i a1 a2 => by
        rw [hadd_frame i (by unfold d1OffZero d1OffSum d1OffCar d1OffOnes at *; omega)]
        rw [hσ2_at i]; simp only [show ¬ (p + d1OffOnes w ≤ i ∧ i < p + d1OffOnes w + (w + 1)) by
          unfold d1OffZero d1OffSum d1OffCar d1OffOnes at *; omega, ↓reduceIte]
        rw [hσ1_at i]; simp only [show i ≠ p by unfold d1OffZero d1OffSum d1OffCar d1OffOnes at *; omega, ↓reduceIte]
        exact hz i (by unfold d1OffZero d1OffSum d1OffCar d1OffOnes at *; omega)
          (by unfold dec1Size d1OffRes d1OffZero d1OffSum d1OffCar d1OffOnes at *; omega))
    have hz3 : σ3 (p + d1OffZ w) = decide (y = 0) := by
      rw [hadd_frame (p + d1OffZ w) (by unfold d1OffZ d1OffCar d1OffSum d1OffOnes; omega)]
      rw [hσ2_at (p + d1OffZ w)]
      simp only [show ¬ (p + d1OffOnes w ≤ p + d1OffZ w ∧ p + d1OffZ w < p + d1OffOnes w + (w + 1)) by
        unfold d1OffZ d1OffOnes; omega, ↓reduceIte]
      rw [hσ1_at (p + d1OffZ w)]
      simp only [d1OffZ, Nat.add_zero, ↓reduceIte,
        hz p (Nat.le_refl p) (by unfold dec1Size d1OffRes d1OffZero d1OffSum d1OffCar d1OffOnes; omega),
        Bool.false_xor]

    have hsel := val_selG (p + d1OffZ w) (p + d1OffZero w) (p + d1OffSum w) (p + d1OffRes w) (w + 1)
      (by unfold d1OffRes d1OffZero; omega) (by unfold d1OffRes d1OffZero d1OffSum; omega)
      (by unfold d1OffZ d1OffRes d1OffZero d1OffSum d1OffCar d1OffOnes; omega)
      (by unfold d1OffZ d1OffSum d1OffCar d1OffOnes; omega) σ3
      (fun i a1 a2 => by
        rw [hadd_frame i (by unfold d1OffRes d1OffZero d1OffSum d1OffCar d1OffOnes at *; omega)]
        rw [hσ2_at i]; simp only [show ¬ (p + d1OffOnes w ≤ i ∧ i < p + d1OffOnes w + (w + 1)) by
          unfold d1OffRes d1OffZero d1OffSum d1OffCar d1OffOnes at *; omega, ↓reduceIte]
        rw [hσ1_at i]; simp only [show i ≠ p by unfold d1OffRes d1OffZero d1OffSum d1OffCar d1OffOnes at *; omega, ↓reduceIte]
        exact hz i (by unfold d1OffRes d1OffZero d1OffSum d1OffCar d1OffOnes at *; omega)
          (by unfold dec1Size at *; omega))
    rw [hsel, hz3, hzero3, hsum3]
    by_cases hy0 : y = 0
    · simp [hy0]
    · simp only [hy0, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hylt : y < 2 ^ (w + 1) := val_lt σ Yb (w + 1)
      have hpos : 1 ≤ 2 ^ (w + 1) := Nat.one_le_pow (w + 1) 2 (by omega)
      have hrew : y + (2 ^ (w + 1) - 1) = (y - 1) + 2 ^ (w + 1) := by omega
      rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hv := dec1FwdG_valid Yb w p hY
  have hcopy_disj : p + d1OffRes w + (w + 1) ≤ Tb ∨ Tb + (w + 1) ≤ p + d1OffRes w := by
    unfold dec1Size at hT'; omega
  have hben := bennett (P := fun i => (p ≤ i ∧ i < p + dec1Size w) ∨ (Yb ≤ i ∧ i < Yb + (w + 1)))
    (Q := fun i => Tb ≤ i ∧ i < Tb + (w + 1))
    (dec1FwdG_touch Yb w p) hv (copyG_writes (p + d1OffRes w) Tb (w + 1))
    (fun i hp hq => by rcases hp with h | h <;> omega)
    σ
  unfold dec1CleanG
  funext i
  by_cases hi : Tb ≤ i ∧ i < Tb + (w + 1)
  · have hnotP : ¬ ((p ≤ i ∧ i < p + dec1Size w) ∨ (Yb ≤ i ∧ i < Yb + (w + 1))) := by omega
    rw [hben.2 i hnotP, copyG_spec (p + d1OffRes w) Tb (w + 1) hcopy_disj]
    simp only [hi]
    have hTσ : run (dec1FwdG Yb w p) σ i = σ i :=
      run_frame (dec1FwdG_writes Yb w p) σ hnotP
    have hbit := natBit_val_eq (run (dec1FwdG Yb w p) σ) (p + d1OffRes w) (w + 1) (i - Tb) (by omega)
    rw [hTσ, ← hbit, hfwd_val]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hi)]
    by_cases hP : (p ≤ i ∧ i < p + dec1Size w) ∨ (Yb ≤ i ∧ i < Yb + (w + 1))
    · exact hben.1 i hP
    · rw [hben.2 i hP, copyG_spec (p + d1OffRes w) Tb (w + 1) hcopy_disj,
        ite_eq_right_iff.mpr (fun h => absurd h hi)]
      exact run_frame (dec1FwdG_writes Yb w p) σ hP

/-! ### Part 3: Shor Half-Order Factor Witness Check (`shorHalfWitnessG`) -/

def shOffY (_w : Nat) : Nat := 0
def shOffYm1 (w : Nat) : Nat := w + 1
def shOffPow (w : Nat) : Nat := 2 * (w + 1)
def shOffDec (w : Nat) : Nat := 2 * (w + 1) + mpSize w w
def shOffGcd (w : Nat) : Nat := shOffDec w + dec1Size w
def shorHalfSize (w : Nat) : Nat := shOffGcd w + gcdWitnessSize w

/-- Forward computation of `y = a ^ (r / 2) % N` at `p` and `y - 1` at `p + (w + 1)`. -/
def shorHalfPrep (Ab Rb Nb w p : Nat) : List AG :=
  modPowCleanG Ab (Rb + 1) Nb (p + shOffY w) w w (p + shOffPow w) ++
  dec1CleanG (p + shOffY w) (p + shOffYm1 w) w (p + shOffDec w)

/-- Clean-ancilla Bennett Shor half-order factor witness check:
    given `(N, k, a, r)`, computes `y = a ^ (r / 2) % N`, computes `y - 1`, verifies
    `g = Nat.gcd N (y - 1)` as a `FactoringLang` divisor witness via `gcdWitnessCheckG`,
    and restores all `shorHalfSize w` scratch wires to `false`. -/
def shorHalfWitnessG (Nb Kb Ab Rb out w p : Nat) : List AG :=
  shorHalfPrep Ab Rb Nb w p ++
  gcdWitnessCheckG Nb Kb (p + shOffYm1 w) out w (p + shOffGcd w) ++
  (shorHalfPrep Ab Rb Nb w p).reverse

theorem length_shorHalfWitnessG_poly (Nb Kb Ab Rb out w p : Nat) :
    (shorHalfWitnessG Nb Kb Ab Rb out w p).length ≤ 16000 * (w + 1) ^ 3 := by
  unfold shorHalfWitnessG shorHalfPrep
  simp only [List.length_append, List.length_reverse]
  have hp := length_modPowCleanG_poly Ab (Rb + 1) Nb (p + shOffY w) w w (p + shOffPow w)
  have hd := length_dec1CleanG_poly (p + shOffY w) (p + shOffYm1 w) w (p + shOffDec w)
  have hg := length_gcdWitnessCheckG_poly Nb Kb (p + shOffYm1 w) out w (p + shOffGcd w)
  have hlin : w + 1 ≤ (w + 1) ^ 3 := by
    have h1 : 1 ≤ (w + 1) ^ 2 := Nat.one_le_pow 2 (w + 1) (Nat.succ_pos w)
    calc w + 1 = (w + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ (w + 1) * (w + 1) ^ 2 := Nat.mul_le_mul_left _ h1
      _ = (w + 1) ^ 3 := by rw [Nat.mul_comm]; rfl
  have hpow : 200 * (w + 1) * (w + 1) ^ 2 = 200 * (w + 1) ^ 3 := by
    rw [Nat.mul_assoc, show (w + 1) * (w + 1) ^ 2 = (w + 1) ^ 3 by rw [Nat.mul_comm]; rfl]
  rw [hpow] at hp
  omega

theorem shorHalfWitnessG_valid (Nb Kb Ab Rb out w p : Nat)
    (hN : Out Nb (w + 1) p (shorHalfSize w))
    (hK : Out Kb (w + 1) p (shorHalfSize w))
    (hA : Out Ab (w + 1) p (shorHalfSize w))
    (hR : Out Rb (w + 1) p (shorHalfSize w))
    (houtP : out < p ∨ p + shorHalfSize w ≤ out) :
    Valid (shorHalfWitnessG Nb Kb Ab Rb out w p) := by
  have hN' : Nb + (w + 1) ≤ p ∨ p + (2 * (w + 1) + mpSize w w + dec1Size w + gcdWitnessSize w) ≤ Nb := hN
  have hK' : Kb + (w + 1) ≤ p ∨ p + (2 * (w + 1) + mpSize w w + dec1Size w + gcdWitnessSize w) ≤ Kb := hK
  have hA' : Ab + (w + 1) ≤ p ∨ p + (2 * (w + 1) + mpSize w w + dec1Size w + gcdWitnessSize w) ≤ Ab := hA
  have hR' : Rb + (w + 1) ≤ p ∨ p + (2 * (w + 1) + mpSize w w + dec1Size w + gcdWitnessSize w) ≤ Rb := hR
  have houtP' : out < p ∨ p + (2 * (w + 1) + mpSize w w + dec1Size w + gcdWitnessSize w) ≤ out := houtP
  have hvp : Valid (shorHalfPrep Ab Rb Nb w p) := by
    unfold shorHalfPrep shOffY shOffYm1 shOffPow shOffDec
    exact valid_append
      (modPowCleanG_valid Ab (Rb + 1) Nb (p + 0) w w (p + 2 * (w + 1))
        (by unfold Out; omega) (by unfold Out; omega) (by unfold Out; omega) (by unfold Out; omega))
      (dec1CleanG_valid (p + 0) (p + (w + 1)) w (p + (2 * (w + 1) + mpSize w w))
        (by unfold Out; omega) (by unfold Out; omega))
  unfold shorHalfWitnessG shOffYm1 shOffGcd shOffDec
  exact valid_append (valid_append hvp
    (gcdWitnessCheckG_valid Nb Kb (p + (w + 1)) out w (p + (2 * (w + 1) + mpSize w w + dec1Size w))
      (by unfold Out; omega) (by unfold Out; omega) (by unfold Out; omega) (by omega) (by omega)))
    (valid_reverse hvp)

/-- **PROVED.** `shorHalfWitnessG` flips `out` iff `g = Nat.gcd N (a ^ (r / 2) % N - 1)` is a
    valid `FactoringLang` divisor witness, restoring all scratch wires to `false`. -/
theorem shorHalfWitnessG_spec (Nb Kb Ab Rb out w p : Nat) (hw : 1 ≤ w)
    (hN : Out Nb (w + 1) p (shorHalfSize w))
    (hK : Out Kb (w + 1) p (shorHalfSize w))
    (hA : Out Ab (w + 1) p (shorHalfSize w))
    (hR : Out Rb (w + 1) p (shorHalfSize w))
    (houtP : out < p ∨ p + shorHalfSize w ≤ out)
    (houtN : out < Nb ∨ Nb + (w + 1) ≤ out)
    (houtK : out < Kb ∨ Kb + (w + 1) ≤ out)
    (houtA : out < Ab ∨ Ab + (w + 1) ≤ out)
    (houtR : out < Rb ∨ Rb + (w + 1) ≤ out)
    (σ : Asg) (hz : ∀ i, p ≤ i → i < p + shorHalfSize w → σ i = false)
    (hN2 : 2 ≤ val σ Nb (w + 1)) (hNw : val σ Nb (w + 1) ≤ 2 ^ w)
    (ha : val σ Ab (w + 1) < val σ Nb (w + 1)) :
    let N := val σ Nb (w + 1)
    let k := val σ Kb (w + 1)
    let y := val σ Ab (w + 1) ^ (val σ Rb (w + 1) / 2) % N
    let g := Nat.gcd N (y - 1)
    run (shorHalfWitnessG Nb Kb Ab Rb out w p) σ = fun i =>
      if i = out then σ out ^^ decide (2 ≤ g ∧ g ≤ k ∧ g < N ∧ N % g = 0) else σ i := by
  intro N k y g
  have hN' : Nb + (w + 1) ≤ p ∨ p + (2 * (w + 1) + mpSize w w + dec1Size w + gcdWitnessSize w) ≤ Nb := hN
  have hK' : Kb + (w + 1) ≤ p ∨ p + (2 * (w + 1) + mpSize w w + dec1Size w + gcdWitnessSize w) ≤ Kb := hK
  have hA' : Ab + (w + 1) ≤ p ∨ p + (2 * (w + 1) + mpSize w w + dec1Size w + gcdWitnessSize w) ≤ Ab := hA
  have hR' : Rb + (w + 1) ≤ p ∨ p + (2 * (w + 1) + mpSize w w + dec1Size w + gcdWitnessSize w) ≤ Rb := hR
  have houtP' : out < p ∨ p + (2 * (w + 1) + mpSize w w + dec1Size w + gcdWitnessSize w) ≤ out := houtP
  have hvp : Valid (shorHalfPrep Ab Rb Nb w p) := by
    unfold shorHalfPrep shOffY shOffYm1 shOffPow shOffDec
    exact valid_append
      (modPowCleanG_valid Ab (Rb + 1) Nb (p + 0) w w (p + 2 * (w + 1))
        (by unfold Out; omega) (by unfold Out; omega) (by unfold Out; omega) (by unfold Out; omega))
      (dec1CleanG_valid (p + 0) (p + (w + 1)) w (p + (2 * (w + 1) + mpSize w w))
        (by unfold Out; omega) (by unfold Out; omega))
  -- Step 1: evaluate `shorHalfPrep` on `σ`
  have hprep : run (shorHalfPrep Ab Rb Nb w p) σ = fun i =>
      if p + (w + 1) ≤ i ∧ i < p + 2 * (w + 1) then natBit (y - 1) (i - (p + (w + 1)))
      else if p ≤ i ∧ i < p + (w + 1) then natBit y (i - p)
      else σ i := by
    unfold shorHalfPrep shOffY shOffYm1 shOffPow shOffDec
    rw [run_append]
    have hmp := modPowCleanG_spec Ab (Rb + 1) Nb (p + 0) w w (p + 2 * (w + 1)) σ
      (by unfold Out; omega) (by unfold Out; omega) (by unfold Out; omega) (by unfold Out; omega)
      (by omega) (by omega) (by omega)
      (fun i a1 a2 => hz i (by omega) (by unfold shorHalfSize shOffGcd shOffDec; omega))
      hN2 hNw ha
    set σ1 := run (modPowCleanG Ab (Rb + 1) Nb (p + 0) w w (p + 2 * (w + 1))) σ
    have hmp_at : ∀ i, σ1 i =
        if p ≤ i ∧ i < p + (w + 1) then σ i ^^ natBit y (i - p) else σ i := by
      intro i
      have h := congrFun hmp i
      simpa [σ1, y, val_shift1] using h
    have hy1 : val σ1 p (w + 1) = y := by
      have hlt : y < 2 ^ (w + 1) := by
        have hltN : y < N := Nat.mod_lt _ (by omega)
        have h2w : 2 ^ w < 2 ^ (w + 1) := by rw [Nat.pow_succ]; have := Nat.one_le_pow w 2 (by omega); omega
        omega
      have hbit : ∀ j, j < w + 1 → σ1 (p + j) = natBit y j := by
        intro j hj
        rw [hmp_at (p + j)]
        simp only [show p ≤ p + j ∧ p + j < p + (w + 1) by omega, and_self, ↓reduceIte,
          show p + j - p = j by omega]
        rw [hz (p + j) (by omega) (by unfold shorHalfSize shOffGcd shOffDec; omega), Bool.false_xor]
      have hval_bits : ∀ k (x : Nat), x < 2 ^ k → ∀ b (τ : Asg),
          (∀ j, j < k → τ (b + j) = natBit x j) → val τ b k = x := by
        intro k
        induction k with
        | zero => intro x hx _ _ _; simp [val]; omega
        | succ k ih =>
          intro x hx b τ hτ
          simp only [val]
          have h0 := hτ 0 (Nat.succ_pos k)
          simp only [Nat.add_zero, natBit, Nat.pow_zero, Nat.div_one] at h0
          rw [h0]
          have ih' := ih (x / 2) (by rw [Nat.pow_succ] at hx; omega) (b + 1) τ (fun j hj => by
            have := hτ (j + 1) (by omega)
            rw [show b + (j + 1) = b + 1 + j by omega] at this
            rw [this]
            simp only [natBit, Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, ← Nat.div_div_eq_div_mul])
          rw [ih']
          cases hodd : decide (x % 2 = 1) <;> simp_all <;> omega
      exact hval_bits (w + 1) y hlt p σ1 hbit
    have hdec := dec1CleanG_spec (p + 0) (p + (w + 1)) w (p + (2 * (w + 1) + mpSize w w)) σ1
      (by unfold Out; omega) (by unfold Out; omega) (by omega)
      (fun i a1 a2 => by
        rw [hmp_at i]
        simp only [show ¬ (p ≤ i ∧ i < p + (w + 1)) by omega, ↓reduceIte]
        exact hz i (by omega) (by unfold shorHalfSize shOffGcd shOffDec; omega))
    rw [hdec]
    funext i
    simp only [Nat.add_zero, hy1, show p + (w + 1) + (w + 1) = p + 2 * (w + 1) by omega]
    by_cases h2 : p + (w + 1) ≤ i ∧ i < p + 2 * (w + 1)
    · simp only [h2, and_self, ↓reduceIte]
      rw [hmp_at i]
      simp only [show ¬ (p ≤ i ∧ i < p + (w + 1)) by omega, ↓reduceIte,
        hz i (by omega) (by unfold shorHalfSize shOffGcd shOffDec; omega), Bool.false_xor]
    · simp only [h2, ↓reduceIte, hmp_at i]
      by_cases h1 : p ≤ i ∧ i < p + (w + 1)
      · simp only [h1, and_self, ↓reduceIte,
          hz i (by omega) (by unfold shorHalfSize shOffGcd shOffDec; omega), Bool.false_xor]
      · simp [h1]
  -- Step 2: apply `gcdWitnessCheckG` and uncompute `shorHalfPrep.reverse`
  set σ1 := run (shorHalfPrep Ab Rb Nb w p) σ
  have hN1 : val σ1 Nb (w + 1) = N :=
    val_congr (fun i a1 a2 => by
      have := congrFun hprep i
      simpa [σ1, show ¬ (p + (w + 1) ≤ i ∧ i < p + 2 * (w + 1)) by omega,
        show ¬ (p ≤ i ∧ i < p + (w + 1)) by omega] using this)
  have hK1 : val σ1 Kb (w + 1) = k :=
    val_congr (fun i a1 a2 => by
      have := congrFun hprep i
      simpa [σ1, show ¬ (p + (w + 1) ≤ i ∧ i < p + 2 * (w + 1)) by omega,
        show ¬ (p ≤ i ∧ i < p + (w + 1)) by omega] using this)
  have hYm1 : val σ1 (p + (w + 1)) (w + 1) = y - 1 := by
    have hlt : y - 1 < 2 ^ (w + 1) := by
      have hltN : y < N := Nat.mod_lt _ (by omega)
      have h2w : 2 ^ w < 2 ^ (w + 1) := by rw [Nat.pow_succ]; have := Nat.one_le_pow w 2 (by omega); omega
      omega
    have hval_bits : ∀ k (x : Nat), x < 2 ^ k → ∀ b (τ : Asg),
        (∀ j, j < k → τ (b + j) = natBit x j) → val τ b k = x := by
      intro k
      induction k with
      | zero => intro x hx _ _ _; simp [val]; omega
      | succ k ih =>
        intro x hx b τ hτ
        simp only [val]
        have h0 := hτ 0 (Nat.succ_pos k)
        simp only [Nat.add_zero, natBit, Nat.pow_zero, Nat.div_one] at h0
        rw [h0]
        have ih' := ih (x / 2) (by rw [Nat.pow_succ] at hx; omega) (b + 1) τ (fun j hj => by
          have := hτ (j + 1) (by omega)
          rw [show b + (j + 1) = b + 1 + j by omega] at this
          rw [this]
          simp only [natBit, Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, ← Nat.div_div_eq_div_mul])
        rw [ih']
        cases hodd : decide (x % 2 = 1) <;> simp_all <;> omega
    exact hval_bits (w + 1) (y - 1) hlt (p + (w + 1)) σ1 (fun j hj => by
      have := congrFun hprep (p + (w + 1) + j)
      simpa [σ1, show p + (w + 1) ≤ p + (w + 1) + j ∧ p + (w + 1) + j < p + 2 * (w + 1) by omega,
        show p + (w + 1) + j - (p + (w + 1)) = j by omega] using this)
  have hgcd := gcdWitnessCheckG_spec Nb Kb (p + (w + 1)) out w
    (p + (2 * (w + 1) + mpSize w w + dec1Size w)) hw
    (by unfold Out; omega) (by unfold Out; omega) (by unfold Out; omega) (by omega)
    (by omega) houtN houtK (by omega) σ1
    (fun i a1 a2 => by
      have := congrFun hprep i
      rw [show σ1 i = σ i by
        simpa [σ1, show ¬ (p + (w + 1) ≤ i ∧ i < p + 2 * (w + 1)) by omega,
          show ¬ (p ≤ i ∧ i < p + (w + 1)) by omega] using this]
      exact hz i (by omega) (by unfold shorHalfSize shOffGcd shOffDec; omega))
    (by rw [hN1]; exact hN2) (by rw [hN1]; exact hNw)
    (by rw [hN1, hYm1]; have := Nat.mod_lt (val σ Ab (w + 1) ^ (val σ Rb (w + 1) / 2)) (by omega : 0 < N); omega)
  have hout1 : σ1 out = σ out := by
    have := congrFun hprep out
    simpa [σ1, show ¬ (p + (w + 1) ≤ out ∧ out < p + 2 * (w + 1)) by omega,
      show ¬ (p ≤ out ∧ out < p + (w + 1)) by omega] using this
  have htouch : Touch (fun i => i ≠ out) (shorHalfPrep Ab Rb Nb w p).reverse := by
    refine touch_reverse (touch_append ?_ ?_)
    · exact touch_mono (fun i hi => by
        unfold shOffY shOffPow at hi
        rcases hi with h | h | h | h | h <;> omega)
        (modPowCleanG_touch Ab (Rb + 1) Nb (p + shOffY w) w w (p + shOffPow w))
    · exact touch_mono (fun i hi => by
        unfold shOffY shOffYm1 shOffDec at hi
        rcases hi with h | h | h <;> omega)
        (dec1CleanG_touch (p + shOffY w) (p + shOffYm1 w) w (p + shOffDec w))
  have hwrites : WritesIn (fun i => i ≠ out) (shorHalfPrep Ab Rb Nb w p).reverse :=
    writes_of_touch htouch
  unfold shorHalfWitnessG shOffYm1 shOffGcd shOffDec
  rw [run_append, run_append, hgcd, hN1, hK1, hYm1, hout1]
  set σ2 : Asg := fun i =>
    if i = out then σ out ^^ decide (2 ≤ g ∧ g ≤ k ∧ g < N ∧ N % g = 0) else σ1 i
  funext i
  by_cases hi : i = out
  · subst hi
    rw [run_frame hwrites σ2 (by simp)]
    simp [σ2]
  · simp only [hi, ↓reduceIte]
    have hloc := run_local htouch (σ := σ2) (τ := σ1)
      (fun j hj => by simp [σ2, hj]) i hi
    rw [hloc]
    exact run_reverse hvp σ |> fun h => congrFun h i

/-- **PROVED.** Soundness of `shorHalfWitnessG`: if the check outputs `true`, then
    `FactoringLang (pairBits N k)`. -/
theorem shorHalfWitnessG_sound (N k a r : Nat)
    (h : decide (2 ≤ Nat.gcd N (a ^ (r / 2) % N - 1) ∧
                 Nat.gcd N (a ^ (r / 2) % N - 1) ≤ k ∧
                 Nat.gcd N (a ^ (r / 2) % N - 1) < N ∧
                 N % Nat.gcd N (a ^ (r / 2) % N - 1) = 0) = true) :
    FactoringLang (pairBits N k) :=
  gcdWitnessCheckG_sound N k (a ^ (r / 2) % N - 1) h

end OrderAG
end Stage4
end PvsBQP
