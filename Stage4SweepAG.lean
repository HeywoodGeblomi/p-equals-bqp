import Stage4OrderAG

/-!
# Stage 4: Reversible `AG` Full Continued-Fraction Convergent Sweep & Shor Phase-to-Factor Decoder

Closes the full Shor continued-fraction → modular-exponentiation → GCD → `FactoringLang`
post-processing pipeline in clean-ancilla reversible `AG`:

## Proved here (zero `sorry`, standard axioms only)
1. **Single-Convergent Shor Witness Check (`cfStepWitnessG`, `cfStepWitnessG_valid`,
   `cfStepWitnessG_spec`, `cfStepWitnessG_sound`, `length_cfStepWitnessG_poly`)**:
   composes `Stage4CFAG.cfDenomCleanG` (extracting the `t`-th continued-fraction convergent
   denominator `q_t = (euIter Q t (euStart Q c)).u0` into a temporary register) with
   `Stage4OrderAG.shorHalfWitnessG` (computing `y = a ^ (q_t / 2) % N`, `y - 1`, and verifying
   `g = Nat.gcd N (y - 1)` as a `FactoringLang` divisor witness), then Bennett-uncomputing
   `q_t` so all scratch wires return to `false`.
2. **Full `T`-Step Convergent Sweep (`cfSweepWitnessG`, `cfSweepWitnessG_valid`,
   `cfSweepWitnessG_spec`, `cfSweepWitnessG_sound`, `length_cfSweepWitnessG_poly`)**:
   sweeps `t = 0 .. T - 1` while **reusing** a single `cfStepSize w T` scratch workspace across
   all `T` steps, records each step's witness bit in `[p, p + T)`, OR-reduces the `T` flag bits
   into `out` via `[AG.x out] ++ isZeroG p out T (p + T)` (reusing the clean scratch `[p + T, p + 2*T)`),
   and Bennett-uncomputes all `T` flags so every scratch wire returns to `false`.
   For `T = 2 * (w + 1)`, total gate count is `O((w + 1) ^ 4)` and scratch is `O((w + 1) ^ 3)`,
   with direct soundness `cfSweepWitnessG_sound : ... → FactoringLang (pairBits N k)`.
-/

namespace PvsBQP
namespace Stage4
namespace SweepAG

open Arith PostProc DivVerify GcdAG CFAG OrderAG

/-- Predicate stating that the `t`-th continued-fraction convergent denominator `q_t` of `c / Q`
    yields a valid `FactoringLang` divisor witness `g = Nat.gcd N (a ^ (q_t / 2) % N - 1)`. -/
def isShorCFWitness (N k a Q c t : Nat) : Prop :=
  let q := (euIter Q t (euStart Q c)).u0
  let g := Nat.gcd N (a ^ (q / 2) % N - 1)
  2 ≤ g ∧ g ≤ k ∧ g < N ∧ N % g = 0

instance (N k a Q c t : Nat) : Decidable (isShorCFWitness N k a Q c t) := by
  unfold isShorCFWitness; infer_instance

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

private theorem val_bits_eq : ∀ (k x : Nat), x < 2 ^ k → ∀ (b : Nat) (τ : Asg),
    (∀ j, j < k → τ (b + j) = natBit x j) → val τ b k = x
  | 0, x, hx, _, _, _ => by simp [val]; omega
  | k + 1, x, hx, b, τ, hτ => by
    simp only [val]
    have h0 := hτ 0 (Nat.succ_pos k)
    simp only [Nat.add_zero, natBit, Nat.pow_zero, Nat.div_one] at h0
    rw [h0]
    have ih := val_bits_eq k (x / 2) (by rw [Nat.pow_succ] at hx; omega) (b + 1) τ (fun j hj => by
      have := hτ (j + 1) (by omega)
      rw [show b + (j + 1) = b + 1 + j by omega] at this
      rw [this]
      simp only [natBit, Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, ← Nat.div_div_eq_div_mul])
    rw [ih]
    cases hodd : decide (x % 2 = 1) <;> simp_all <;> omega

private theorem val_eq_zero_iff_all_false (σ : Asg) : ∀ (b n : Nat),
    val σ b n = 0 ↔ ∀ j, j < n → σ (b + j) = false
  | _, 0 => ⟨fun _ _ hj => absurd hj (Nat.not_lt_zero _), fun _ => rfl⟩
  | b, n + 1 => by
    constructor
    · intro h j hj
      simp only [val] at h
      have hb : σ b = false := by cases hsb : σ b <;> simp [hsb] at h ⊢
      have hrest : val σ (b + 1) n = 0 := by simp [hb] at h; omega
      cases j with
      | zero => simpa using hb
      | succ j =>
        rw [show b + (j + 1) = b + 1 + j by omega]
        exact (val_eq_zero_iff_all_false σ (b + 1) n).mp hrest j (by omega)
    · intro h
      simp only [val]
      have hb : σ b = false := by simpa using h 0 (Nat.succ_pos n)
      have hrest : val σ (b + 1) n = 0 :=
        (val_eq_zero_iff_all_false σ (b + 1) n).mpr (fun j hj => by
          rw [show b + 1 + j = b + (j + 1) by omega]; exact h (j + 1) (by omega))
      simp [hb, hrest]

/-! ### Part 1: Single-Convergent Shor Witness Check (`cfStepWitnessG`) -/

def csOffR (_w : Nat) : Nat := 0
def csOffCF (w : Nat) : Nat := w + 1
def csOffSH (w t : Nat) : Nat := (w + 1) + cfSize w t
def cfStepSize (w t : Nat) : Nat := csOffSH w t + shorHalfSize w

theorem cfStepSize_mono (w t1 t2 : Nat) (h : t1 ≤ t2) : cfStepSize w t1 ≤ cfStepSize w t2 := by
  unfold cfStepSize csOffSH cfSize
  have := Nat.mul_le_mul_right (euSize w) h
  omega

/-- Clean-ancilla Bennett single-convergent Shor witness check:
    extracts `q_t = (euIter Q t (euStart Q c)).u0` into `p`, runs `shorHalfWitnessG` on
    `(N, k, a, q_t)` into `out`, and uncomputes `q_t`, restoring all `cfStepSize w t` scratch
    wires to `false`. -/
def cfStepWitnessG (Nb Kb Ab Cb Qb out w t p : Nat) : List AG :=
  cfDenomCleanG Cb Qb (p + csOffR w) w t (p + csOffCF w) ++
  shorHalfWitnessG Nb Kb Ab (p + csOffR w) out w (p + csOffSH w t) ++
  (cfDenomCleanG Cb Qb (p + csOffR w) w t (p + csOffCF w)).reverse

theorem length_cfStepWitnessG_poly (Nb Kb Ab Cb Qb out w t p : Nat) :
    (cfStepWitnessG Nb Kb Ab Cb Qb out w t p).length ≤
      1600 * (t + 1) * (w + 1) ^ 2 + 16000 * (w + 1) ^ 3 := by
  unfold cfStepWitnessG
  simp only [List.length_append, List.length_reverse]
  have hcf := length_cfDenomCleanG_poly Cb Qb (p + csOffR w) w t (p + csOffCF w)
  have hsh := length_shorHalfWitnessG_poly Nb Kb Ab (p + csOffR w) out w (p + csOffSH w t)
  have h2 : 2 * (800 * (t + 1) * (w + 1) ^ 2) = 1600 * (t + 1) * (w + 1) ^ 2 := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc]
  omega

theorem cfStepWitnessG_valid (Nb Kb Ab Cb Qb out w t p : Nat)
    (hN : Out Nb (w + 1) p (cfStepSize w t))
    (hK : Out Kb (w + 1) p (cfStepSize w t))
    (hA : Out Ab (w + 1) p (cfStepSize w t))
    (hC : Out Cb (w + 1) p (cfStepSize w t))
    (hQ : Out Qb (w + 1) p (cfStepSize w t))
    (hCQ : Cb + (w + 1) ≤ Qb ∨ Qb + (w + 1) ≤ Cb)
    (houtP : out < p ∨ p + cfStepSize w t ≤ out) :
    Valid (cfStepWitnessG Nb Kb Ab Cb Qb out w t p) := by
  have hN' : Nb + (w + 1) ≤ p ∨ p + (w + 1 + cfSize w t + shorHalfSize w) ≤ Nb := hN
  have hK' : Kb + (w + 1) ≤ p ∨ p + (w + 1 + cfSize w t + shorHalfSize w) ≤ Kb := hK
  have hA' : Ab + (w + 1) ≤ p ∨ p + (w + 1 + cfSize w t + shorHalfSize w) ≤ Ab := hA
  have hC' : Cb + (w + 1) ≤ p ∨ p + (w + 1 + cfSize w t + shorHalfSize w) ≤ Cb := hC
  have hQ' : Qb + (w + 1) ≤ p ∨ p + (w + 1 + cfSize w t + shorHalfSize w) ≤ Qb := hQ
  have houtP' : out < p ∨ p + (w + 1 + cfSize w t + shorHalfSize w) ≤ out := houtP
  have hvc : Valid (cfDenomCleanG Cb Qb (p + csOffR w) w t (p + csOffCF w)) := by
    unfold csOffR csOffCF
    exact cfDenomCleanG_valid Cb Qb (p + 0) w t (p + (w + 1))
      (by unfold Out; omega) (by unfold Out; omega) (by unfold Out; omega) hCQ
  unfold cfStepWitnessG csOffR csOffSH
  exact valid_append (valid_append hvc
    (shorHalfWitnessG_valid Nb Kb Ab (p + 0) out w (p + (w + 1 + cfSize w t))
      (by unfold Out; omega) (by unfold Out; omega) (by unfold Out; omega)
      (by unfold Out; omega) (by omega)))
    (valid_reverse hvc)

/-- **PROVED.** `cfStepWitnessG` flips `out` iff `isShorCFWitness N k a Q c t`, restoring all
    `cfStepSize w t` scratch wires to `false`. -/
theorem cfStepWitnessG_spec (Nb Kb Ab Cb Qb out w t p : Nat) (hw : 1 ≤ w)
    (hN : Out Nb (w + 1) p (cfStepSize w t))
    (hK : Out Kb (w + 1) p (cfStepSize w t))
    (hA : Out Ab (w + 1) p (cfStepSize w t))
    (hC : Out Cb (w + 1) p (cfStepSize w t))
    (hQ : Out Qb (w + 1) p (cfStepSize w t))
    (hCQ : Cb + (w + 1) ≤ Qb ∨ Qb + (w + 1) ≤ Cb)
    (houtP : out < p ∨ p + cfStepSize w t ≤ out)
    (houtN : out < Nb ∨ Nb + (w + 1) ≤ out)
    (houtK : out < Kb ∨ Kb + (w + 1) ≤ out)
    (houtA : out < Ab ∨ Ab + (w + 1) ≤ out)
    (houtC : out < Cb ∨ Cb + (w + 1) ≤ out)
    (houtQ : out < Qb ∨ Qb + (w + 1) ≤ out)
    (σ : Asg) (hz : ∀ i, p ≤ i → i < p + cfStepSize w t → σ i = false)
    (hN2 : 2 ≤ val σ Nb (w + 1)) (hNw : val σ Nb (w + 1) ≤ 2 ^ w)
    (ha : val σ Ab (w + 1) < val σ Nb (w + 1))
    (hQ2 : 2 ≤ val σ Qb (w + 1)) (hQw : val σ Qb (w + 1) ≤ 2 ^ w)
    (hc : val σ Cb (w + 1) < val σ Qb (w + 1)) :
    let N := val σ Nb (w + 1)
    let k := val σ Kb (w + 1)
    let a := val σ Ab (w + 1)
    let Q := val σ Qb (w + 1)
    let c := val σ Cb (w + 1)
    run (cfStepWitnessG Nb Kb Ab Cb Qb out w t p) σ = fun i =>
      if i = out then σ out ^^ decide (isShorCFWitness N k a Q c t) else σ i := by
  intro N k a Q c
  have hN' : Nb + (w + 1) ≤ p ∨ p + (w + 1 + cfSize w t + shorHalfSize w) ≤ Nb := hN
  have hK' : Kb + (w + 1) ≤ p ∨ p + (w + 1 + cfSize w t + shorHalfSize w) ≤ Kb := hK
  have hA' : Ab + (w + 1) ≤ p ∨ p + (w + 1 + cfSize w t + shorHalfSize w) ≤ Ab := hA
  have hC' : Cb + (w + 1) ≤ p ∨ p + (w + 1 + cfSize w t + shorHalfSize w) ≤ Cb := hC
  have hQ' : Qb + (w + 1) ≤ p ∨ p + (w + 1 + cfSize w t + shorHalfSize w) ≤ Qb := hQ
  have houtP' : out < p ∨ p + (w + 1 + cfSize w t + shorHalfSize w) ≤ out := houtP
  have hvc : Valid (cfDenomCleanG Cb Qb (p + csOffR w) w t (p + csOffCF w)) := by
    unfold csOffR csOffCF
    exact cfDenomCleanG_valid Cb Qb (p + 0) w t (p + (w + 1))
      (by unfold Out; omega) (by unfold Out; omega) (by unfold Out; omega) hCQ
  set q := (euIter Q t (euStart Q c)).u0
  have hcf := cfDenomCleanG_spec Cb Qb (p + 0) w t (p + (w + 1)) σ
    (by unfold Out; omega) (by unfold Out; omega) (by unfold Out; omega)
    hCQ (by omega) (by omega)
    (fun i a1 a2 => hz i (by omega) (by unfold cfStepSize csOffSH; omega))
    hQ2 hQw hc
  set σ1 := run (cfDenomCleanG Cb Qb (p + csOffR w) w t (p + csOffCF w)) σ
  have hσ1_at : ∀ i, σ1 i =
      if p ≤ i ∧ i < p + (w + 1) then σ i ^^ natBit q (i - p) else σ i := by
    intro i
    have h := congrFun hcf i
    simpa only [σ1, csOffR, csOffCF, Nat.add_zero] using h
  have hN1 : val σ1 Nb (w + 1) = N :=
    val_congr (fun i a1 a2 => by rw [hσ1_at i]; simp [show ¬ (p ≤ i ∧ i < p + (w + 1)) by omega])
  have hK1 : val σ1 Kb (w + 1) = k :=
    val_congr (fun i a1 a2 => by rw [hσ1_at i]; simp [show ¬ (p ≤ i ∧ i < p + (w + 1)) by omega])
  have hA1 : val σ1 Ab (w + 1) = a :=
    val_congr (fun i a1 a2 => by rw [hσ1_at i]; simp [show ¬ (p ≤ i ∧ i < p + (w + 1)) by omega])
  have hq_lt : q < 2 ^ (w + 1) := by
    have hqQ : q < Q := (cfDenom_bezout Q c t hQ2 hc).1
    have h2w : 2 ^ w < 2 ^ (w + 1) := by rw [Nat.pow_succ]; have := Nat.one_le_pow w 2 (by omega); omega
    omega
  have hR1 : val σ1 p (w + 1) = q :=
    val_bits_eq (w + 1) q hq_lt p σ1 (fun j hj => by
      rw [hσ1_at (p + j)]
      simp only [show p ≤ p + j ∧ p + j < p + (w + 1) by omega, and_self, ↓reduceIte,
        show p + j - p = j by omega]
      rw [hz (p + j) (by omega) (by unfold cfStepSize csOffSH; omega), Bool.false_xor])
  have hsh := shorHalfWitnessG_spec Nb Kb Ab (p + 0) out w (p + (w + 1 + cfSize w t)) hw
    (by unfold Out; omega) (by unfold Out; omega) (by unfold Out; omega)
    (by unfold Out; omega) (by omega) houtN houtK houtA (by omega) σ1
    (fun i a1 a2 => by
      rw [hσ1_at i]; simp only [show ¬ (p ≤ i ∧ i < p + (w + 1)) by omega, ↓reduceIte]
      exact hz i (by omega) (by unfold cfStepSize csOffSH; omega))
    (by rw [hN1]; exact hN2) (by rw [hN1]; exact hNw) (by rw [hN1, hA1]; exact ha)
  have hout1 : σ1 out = σ out := by
    rw [hσ1_at out]; simp [show ¬ (p ≤ out ∧ out < p + (w + 1)) by omega]
  have htouch : Touch (fun i => i ≠ out)
      (cfDenomCleanG Cb Qb (p + csOffR w) w t (p + csOffCF w)).reverse :=
    touch_reverse (touch_mono (fun i hi => by
      unfold csOffR csOffCF at hi
      rcases hi with h | h | h | h <;> omega)
      (cfDenomCleanG_touch Cb Qb (p + csOffR w) w t (p + csOffCF w)))
  have hwrites : WritesIn (fun i => i ≠ out)
      (cfDenomCleanG Cb Qb (p + csOffR w) w t (p + csOffCF w)).reverse :=
    writes_of_touch htouch
  unfold cfStepWitnessG
  rw [run_append, run_append]
  have hsh' : run (shorHalfWitnessG Nb Kb Ab (p + csOffR w) out w (p + csOffSH w t)) σ1 = fun i =>
      if i = out then σ out ^^ decide (isShorCFWitness N k a Q c t) else σ1 i := by
    simpa only [csOffR, csOffSH, Nat.add_zero, hN1, hK1, hA1, hR1, hout1, isShorCFWitness] using hsh
  rw [hsh']
  set σ2 : Asg := fun i =>
    if i = out then σ out ^^ decide (isShorCFWitness N k a Q c t) else σ1 i
  funext i
  by_cases hi : i = out
  · subst hi
    rw [run_frame hwrites σ2 (by simp)]
    simp [σ2]
  · simp only [hi, ↓reduceIte]
    have hloc := run_local htouch (σ := σ2) (τ := σ1)
      (fun j hj => by simp [σ2, hj]) i hi
    rw [hloc]
    exact run_reverse hvc σ |> fun h => congrFun h i

/-- **PROVED.** Soundness of `cfStepWitnessG`. -/
theorem cfStepWitnessG_sound (N k a Q c t : Nat) (h : decide (isShorCFWitness N k a Q c t) = true) :
    FactoringLang (pairBits N k) :=
  shorHalfWitnessG_sound N k a (euIter Q t (euStart Q c)).u0 h

/-! ### Part 2: Full `T`-Step Convergent Sweep (`cfSweepWitnessG`) -/

/-- Total scratch size for `cfSweepWitnessG`: `T` flag wires `[p, p + T)` plus a single reused
    workspace `[p + T, p + T + max T (cfStepSize w T))`. -/
def cfSweepSize (w T : Nat) : Nat := T + (T + cfStepSize w T)

/-- Forward `T`-step convergent sweep: writes `decide (isShorCFWitness N k a Q c t)` into
    flag wire `p + t` for every `t < T`, reusing `[p + T, p + T + cfStepSize w T)` across steps. -/
def cfSweepFwd (Nb Kb Ab Cb Qb w T p : Nat) : Nat → List AG
  | 0 => []
  | t + 1 => cfSweepFwd Nb Kb Ab Cb Qb w T p t ++
      cfStepWitnessG Nb Kb Ab Cb Qb (p + t) w t (p + T)

/-- Clean-ancilla Bennett full `T`-step convergent sweep:
    flips `out` iff `∃ t < T, isShorCFWitness N k a Q c t`, restoring all `cfSweepSize w T`
    scratch wires to `false`. -/
def cfSweepWitnessG (Nb Kb Ab Cb Qb out w T p : Nat) : List AG :=
  cfSweepFwd Nb Kb Ab Cb Qb w T p T ++
  ([AG.x out] ++ isZeroG p out T (p + T)) ++
  (cfSweepFwd Nb Kb Ab Cb Qb w T p T).reverse

theorem cfSweepFwd_valid (Nb Kb Ab Cb Qb w T p : Nat)
    (hN : Out Nb (w + 1) p (cfSweepSize w T))
    (hK : Out Kb (w + 1) p (cfSweepSize w T))
    (hA : Out Ab (w + 1) p (cfSweepSize w T))
    (hC : Out Cb (w + 1) p (cfSweepSize w T))
    (hQ : Out Qb (w + 1) p (cfSweepSize w T))
    (hCQ : Cb + (w + 1) ≤ Qb ∨ Qb + (w + 1) ≤ Cb) :
    ∀ t, t ≤ T → Valid (cfSweepFwd Nb Kb Ab Cb Qb w T p t)
  | 0, _ => fun _ h => absurd h List.not_mem_nil
  | t + 1, ht => by
    unfold cfSweepFwd
    unfold cfSweepSize Out at hN hK hA hC hQ
    have hmono := cfStepSize_mono w t T (by omega)
    exact valid_append (cfSweepFwd_valid Nb Kb Ab Cb Qb w T p hN hK hA hC hQ hCQ t (by omega))
      (cfStepWitnessG_valid Nb Kb Ab Cb Qb (p + t) w t (p + T)
        (by unfold Out; omega) (by unfold Out; omega) (by unfold Out; omega)
        (by unfold Out; omega) (by unfold Out; omega) hCQ (by omega))

theorem cfSweepWitnessG_valid (Nb Kb Ab Cb Qb out w T p : Nat) (hT : 0 < T)
    (hN : Out Nb (w + 1) p (cfSweepSize w T))
    (hK : Out Kb (w + 1) p (cfSweepSize w T))
    (hA : Out Ab (w + 1) p (cfSweepSize w T))
    (hC : Out Cb (w + 1) p (cfSweepSize w T))
    (hQ : Out Qb (w + 1) p (cfSweepSize w T))
    (hCQ : Cb + (w + 1) ≤ Qb ∨ Qb + (w + 1) ≤ Cb)
    (houtP : out < p ∨ p + cfSweepSize w T ≤ out) :
    Valid (cfSweepWitnessG Nb Kb Ab Cb Qb out w T p) := by
  have hvf := cfSweepFwd_valid Nb Kb Ab Cb Qb w T p hN hK hA hC hQ hCQ T (Nat.le_refl T)
  unfold cfSweepSize at houtP
  unfold cfSweepWitnessG
  refine valid_append (valid_append hvf ?_) (valid_reverse hvf)
  refine valid_append ?_ (isZeroG_valid_local p out T (p + T) hT (by unfold Out; omega) (by omega))
  intro g hg; simp only [List.mem_singleton] at hg; subst hg; simp [AG.ok]

theorem length_cfSweepFwd_le (Nb Kb Ab Cb Qb w T p : Nat) :
    ∀ t, t ≤ T → (cfSweepFwd Nb Kb Ab Cb Qb w T p t).length ≤
      t * (1600 * (T + 1) * (w + 1) ^ 2 + 16000 * (w + 1) ^ 3)
  | 0, _ => by simp [cfSweepFwd]
  | t + 1, ht => by
    rw [cfSweepFwd, List.length_append]
    have ih := length_cfSweepFwd_le Nb Kb Ab Cb Qb w T p t (by omega)
    have hst := length_cfStepWitnessG_poly Nb Kb Ab Cb Qb (p + t) w t (p + T)
    have htm : 1600 * (t + 1) * (w + 1) ^ 2 ≤ 1600 * (T + 1) * (w + 1) ^ 2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 1600 (by omega))
    rw [Nat.add_mul t 1, Nat.one_mul]
    omega

theorem length_cfSweepWitnessG_poly (Nb Kb Ab Cb Qb out w T p : Nat) :
    (cfSweepWitnessG Nb Kb Ab Cb Qb out w T p).length ≤
      3200 * (T + 1) ^ 2 * (w + 1) ^ 2 + 32000 * (T + 1) * (w + 1) ^ 3 + 4 * T + 2 := by
  unfold cfSweepWitnessG
  simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil]
  have hf := length_cfSweepFwd_le Nb Kb Ab Cb Qb w T p T (Nat.le_refl T)
  have hiz := length_isZeroG p out T (p + T)
  have h2 : 2 * (T * (1600 * (T + 1) * (w + 1) ^ 2 + 16000 * (w + 1) ^ 3)) ≤
      3200 * (T + 1) ^ 2 * (w + 1) ^ 2 + 32000 * (T + 1) * (w + 1) ^ 3 := by
    have hT1 : T ≤ T + 1 := Nat.le_succ T
    calc 2 * (T * (1600 * (T + 1) * (w + 1) ^ 2 + 16000 * (w + 1) ^ 3))
        ≤ 2 * ((T + 1) * (1600 * (T + 1) * (w + 1) ^ 2 + 16000 * (w + 1) ^ 3)) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hT1)
      _ = 2 * ((T + 1) * (1600 * (T + 1) * (w + 1) ^ 2)) +
          2 * ((T + 1) * (16000 * (w + 1) ^ 3)) := by rw [Nat.mul_add, Nat.mul_add]
      _ = 3200 * (T + 1) ^ 2 * (w + 1) ^ 2 + 32000 * (T + 1) * (w + 1) ^ 3 := by
          congr 1
          · rw [Nat.pow_two (T + 1), show (T + 1) * (1600 * (T + 1) * (w + 1) ^ 2) =
                1600 * ((T + 1) * (T + 1)) * (w + 1) ^ 2 by
                  rw [← Nat.mul_assoc, Nat.mul_left_comm (T + 1) 1600, Nat.mul_assoc 1600],
                ← Nat.mul_assoc, ← Nat.mul_assoc]
          · rw [Nat.mul_left_comm (T + 1) 16000, ← Nat.mul_assoc, ← Nat.mul_assoc]
  omega

theorem cfSweepFwd_spec (Nb Kb Ab Cb Qb w T p : Nat) (hw : 1 ≤ w)
    (hN : Out Nb (w + 1) p (cfSweepSize w T))
    (hK : Out Kb (w + 1) p (cfSweepSize w T))
    (hA : Out Ab (w + 1) p (cfSweepSize w T))
    (hC : Out Cb (w + 1) p (cfSweepSize w T))
    (hQ : Out Qb (w + 1) p (cfSweepSize w T))
    (hCQ : Cb + (w + 1) ≤ Qb ∨ Qb + (w + 1) ≤ Cb)
    (σ : Asg) (hz : ∀ i, p ≤ i → i < p + cfSweepSize w T → σ i = false)
    (hN2 : 2 ≤ val σ Nb (w + 1)) (hNw : val σ Nb (w + 1) ≤ 2 ^ w)
    (ha : val σ Ab (w + 1) < val σ Nb (w + 1))
    (hQ2 : 2 ≤ val σ Qb (w + 1)) (hQw : val σ Qb (w + 1) ≤ 2 ^ w)
    (hc : val σ Cb (w + 1) < val σ Qb (w + 1)) :
    ∀ t, t ≤ T →
      run (cfSweepFwd Nb Kb Ab Cb Qb w T p t) σ = fun i =>
        if p ≤ i ∧ i < p + t then
          decide (isShorCFWitness (val σ Nb (w + 1)) (val σ Kb (w + 1))
            (val σ Ab (w + 1)) (val σ Qb (w + 1)) (val σ Cb (w + 1)) (i - p))
        else σ i
  | 0, _ => by
    funext i
    simp only [cfSweepFwd, run_nil, show ¬ (p ≤ i ∧ i < p + 0) by omega, ↓reduceIte]
  | t + 1, ht => by
    unfold cfSweepFwd
    rw [run_append]
    have ih := cfSweepFwd_spec Nb Kb Ab Cb Qb w T p hw hN hK hA hC hQ hCQ
      σ hz hN2 hNw ha hQ2 hQw hc t (by omega)
    set σ1 := run (cfSweepFwd Nb Kb Ab Cb Qb w T p t) σ
    have hσ1_at : ∀ i, σ1 i =
        if p ≤ i ∧ i < p + t then
          decide (isShorCFWitness (val σ Nb (w + 1)) (val σ Kb (w + 1))
            (val σ Ab (w + 1)) (val σ Qb (w + 1)) (val σ Cb (w + 1)) (i - p))
        else σ i := fun i => congrFun ih i
    unfold cfSweepSize Out at hN hK hA hC hQ
    have hmono := cfStepSize_mono w t T (by omega)
    have hN1 : val σ1 Nb (w + 1) = val σ Nb (w + 1) :=
      val_congr (fun i a1 a2 => by rw [hσ1_at i]; simp [show ¬ (p ≤ i ∧ i < p + t) by omega])
    have hK1 : val σ1 Kb (w + 1) = val σ Kb (w + 1) :=
      val_congr (fun i a1 a2 => by rw [hσ1_at i]; simp [show ¬ (p ≤ i ∧ i < p + t) by omega])
    have hA1 : val σ1 Ab (w + 1) = val σ Ab (w + 1) :=
      val_congr (fun i a1 a2 => by rw [hσ1_at i]; simp [show ¬ (p ≤ i ∧ i < p + t) by omega])
    have hC1 : val σ1 Cb (w + 1) = val σ Cb (w + 1) :=
      val_congr (fun i a1 a2 => by rw [hσ1_at i]; simp [show ¬ (p ≤ i ∧ i < p + t) by omega])
    have hQ1 : val σ1 Qb (w + 1) = val σ Qb (w + 1) :=
      val_congr (fun i a1 a2 => by rw [hσ1_at i]; simp [show ¬ (p ≤ i ∧ i < p + t) by omega])
    have hstep := cfStepWitnessG_spec Nb Kb Ab Cb Qb (p + t) w t (p + T) hw
      (by unfold Out; omega) (by unfold Out; omega) (by unfold Out; omega)
      (by unfold Out; omega) (by unfold Out; omega) hCQ
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) σ1
      (fun i a1 a2 => by
        rw [hσ1_at i]; simp only [show ¬ (p ≤ i ∧ i < p + t) by omega, ↓reduceIte]
        exact hz i (by omega) (by unfold cfSweepSize; omega))
      (by rw [hN1]; exact hN2) (by rw [hN1]; exact hNw) (by rw [hN1, hA1]; exact ha)
      (by rw [hQ1]; exact hQ2) (by rw [hQ1]; exact hQw) (by rw [hQ1, hC1]; exact hc)
    rw [hstep, hN1, hK1, hA1, hC1, hQ1]
    funext i
    by_cases hit : i = p + t
    · rw [hit]
      simp only [↓reduceIte, show p ≤ p + t ∧ p + t < p + (t + 1) by omega, and_self,
        show p + t - p = t by omega]
      rw [hσ1_at (p + t)]
      simp only [show ¬ (p ≤ p + t ∧ p + t < p + t) by omega, ↓reduceIte,
        hz (p + t) (by omega) (by unfold cfSweepSize; omega), Bool.false_xor]
    · simp only [hit, ↓reduceIte, hσ1_at i]
      by_cases hlt : p ≤ i ∧ i < p + t
      · simp only [hlt, and_self, ↓reduceIte, show p ≤ i ∧ i < p + (t + 1) by omega]
      · simp only [hlt, ↓reduceIte, show ¬ (p ≤ i ∧ i < p + (t + 1)) by omega]

theorem cfSweepFwd_touch (Nb Kb Ab Cb Qb w T p : Nat) :
    ∀ t, t ≤ T →
      Touch (fun i => (p ≤ i ∧ i < p + cfSweepSize w T) ∨
        (Nb ≤ i ∧ i < Nb + (w + 1)) ∨ (Kb ≤ i ∧ i < Kb + (w + 1)) ∨
        (Ab ≤ i ∧ i < Ab + (w + 1)) ∨ (Cb ≤ i ∧ i < Cb + (w + 1)) ∨
        (Qb ≤ i ∧ i < Qb + (w + 1))) (cfSweepFwd Nb Kb Ab Cb Qb w T p t) := by
  intro t ht
  induction t with
  | zero => exact fun _ h => absurd h List.not_mem_nil
  | succ t ih =>
    unfold cfSweepFwd
    refine touch_append (ih (by omega)) ?_
    have hmono : (w + 1) + cfSize w t + (2 * (w + 1) + mpSize w w + dec1Size w + (w + 1 + gcdSize w + divCheckSize w)) ≤ cfStepSize w T := cfStepSize_mono w t T (by omega)
    unfold cfStepWitnessG
    refine touch_append (touch_append ?_ ?_) (touch_reverse ?_)
    · exact touch_mono (fun i hi => by
        dsimp only [csOffR, csOffCF, csOffSH, shOffY, shOffYm1, shOffPow, shOffDec, shOffGcd, gwOffGcd, gwOffDiv] at hi; unfold cfSweepSize
        rcases hi with h | h | h | h
        · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
        · exact Or.inl ⟨by omega, by omega⟩)
        (cfDenomCleanG_touch Cb Qb (p + T + csOffR w) w t (p + T + csOffCF w))
    · unfold shorHalfWitnessG shorHalfPrep
      refine touch_append (touch_append (touch_append ?_ ?_) ?_) (touch_reverse (touch_append ?_ ?_))
      · exact touch_mono (fun i hi => by
          dsimp only [csOffR, csOffCF, csOffSH, shOffY, shOffYm1, shOffPow, shOffDec, shOffGcd, gwOffGcd, gwOffDiv] at hi; unfold cfSweepSize
          rcases hi with h | h | h | h | h
          · exact Or.inl ⟨by omega, by omega⟩
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inl ⟨by omega, by omega⟩
          · exact Or.inr (Or.inl h)
          · exact Or.inl ⟨by omega, by omega⟩)
          (modPowCleanG_touch Ab (p + T + csOffR w + 1) Nb (p + T + csOffSH w t + shOffY w) w w
            (p + T + csOffSH w t + shOffPow w))
      · exact touch_mono (fun i hi => by
          dsimp only [csOffR, csOffCF, csOffSH, shOffY, shOffYm1, shOffPow, shOffDec, shOffGcd, gwOffGcd, gwOffDiv] at hi; unfold cfSweepSize
          rcases hi with h | h | h
          · exact Or.inl ⟨by omega, by omega⟩
          · exact Or.inl ⟨by omega, by omega⟩
          · exact Or.inl ⟨by omega, by omega⟩)
          (dec1CleanG_touch (p + T + csOffSH w t + shOffY w) (p + T + csOffSH w t + shOffYm1 w) w
            (p + T + csOffSH w t + shOffDec w))
      · unfold gcdWitnessCheckG divCheckG
        refine touch_append (touch_append ?_ (touch_append (touch_append ?_ ?_) (touch_reverse ?_))) (touch_reverse ?_)
        · exact touch_mono (fun i hi => by
            dsimp only [csOffR, csOffCF, csOffSH, shOffY, shOffYm1, shOffPow, shOffDec, shOffGcd, gwOffGcd, gwOffDiv] at hi; unfold cfSweepSize
            rcases hi with h | h | h | h
            · exact Or.inl ⟨by omega, by omega⟩
            · exact Or.inl ⟨by omega, by omega⟩
            · exact Or.inr (Or.inl h)
            · exact Or.inl ⟨by omega, by omega⟩)
            (gcdCleanG_touch (p + T + csOffSH w t + shOffYm1 w) Nb (p + T + csOffSH w t + shOffGcd w) w
              (p + T + csOffSH w t + shOffGcd w + gwOffGcd w))
        · exact touch_mono (fun i hi => by
            dsimp only [csOffR, csOffCF, csOffSH, shOffY, shOffYm1, shOffPow, shOffDec, shOffGcd, gwOffGcd, gwOffDiv] at hi; unfold cfSweepSize
            rcases hi with h | h | h | h
            · exact Or.inl ⟨by omega, by omega⟩
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inl ⟨by omega, by omega⟩)
            (divCheckFwd_touch Nb Kb (p + T + csOffSH w t + shOffGcd w) w
              (p + T + csOffSH w t + shOffGcd w + gwOffDiv w))
        · intro g hg; simp only [List.mem_singleton] at hg; subst hg; simp only [AG.all]
          constructor
          · exact Or.inl ⟨by omega, by
              dsimp only [cfSweepSize, csOffR, csOffCF, csOffSH, shOffY, shOffYm1, shOffPow, shOffDec, shOffGcd, gwOffGcd, gwOffDiv, divCheckSize, dcOffAnd, dcOffFlags, dcOffZ, dcOffDiv, dcOffG3, dcOffG2, dcOffG1, geqSize, divSize] at hmono ⊢
              omega⟩
          · exact Or.inl ⟨by omega, by unfold cfSweepSize; omega⟩
        · exact touch_mono (fun i hi => by
            dsimp only [csOffR, csOffCF, csOffSH, shOffY, shOffYm1, shOffPow, shOffDec, shOffGcd, gwOffGcd, gwOffDiv] at hi; unfold cfSweepSize
            rcases hi with h | h | h | h
            · exact Or.inl ⟨by omega, by omega⟩
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inl ⟨by omega, by omega⟩)
            (divCheckFwd_touch Nb Kb (p + T + csOffSH w t + shOffGcd w) w
              (p + T + csOffSH w t + shOffGcd w + gwOffDiv w))
        · exact touch_mono (fun i hi => by
            dsimp only [csOffR, csOffCF, csOffSH, shOffY, shOffYm1, shOffPow, shOffDec, shOffGcd, gwOffGcd, gwOffDiv] at hi; unfold cfSweepSize
            rcases hi with h | h | h | h
            · exact Or.inl ⟨by omega, by omega⟩
            · exact Or.inl ⟨by omega, by omega⟩
            · exact Or.inr (Or.inl h)
            · exact Or.inl ⟨by omega, by omega⟩)
            (gcdCleanG_touch (p + T + csOffSH w t + shOffYm1 w) Nb (p + T + csOffSH w t + shOffGcd w) w
              (p + T + csOffSH w t + shOffGcd w + gwOffGcd w))
      · exact touch_mono (fun i hi => by
          dsimp only [csOffR, csOffCF, csOffSH, shOffY, shOffYm1, shOffPow, shOffDec, shOffGcd, gwOffGcd, gwOffDiv] at hi; unfold cfSweepSize
          rcases hi with h | h | h | h | h
          · exact Or.inl ⟨by omega, by omega⟩
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inl ⟨by omega, by omega⟩
          · exact Or.inr (Or.inl h)
          · exact Or.inl ⟨by omega, by omega⟩)
          (modPowCleanG_touch Ab (p + T + csOffR w + 1) Nb (p + T + csOffSH w t + shOffY w) w w
            (p + T + csOffSH w t + shOffPow w))
      · exact touch_mono (fun i hi => by
          dsimp only [csOffR, csOffCF, csOffSH, shOffY, shOffYm1, shOffPow, shOffDec, shOffGcd, gwOffGcd, gwOffDiv] at hi; unfold cfSweepSize
          rcases hi with h | h | h
          · exact Or.inl ⟨by omega, by omega⟩
          · exact Or.inl ⟨by omega, by omega⟩
          · exact Or.inl ⟨by omega, by omega⟩)
          (dec1CleanG_touch (p + T + csOffSH w t + shOffY w) (p + T + csOffSH w t + shOffYm1 w) w
            (p + T + csOffSH w t + shOffDec w))
    · exact touch_mono (fun i hi => by
        dsimp only [csOffR, csOffCF, csOffSH, shOffY, shOffYm1, shOffPow, shOffDec, shOffGcd, gwOffGcd, gwOffDiv] at hi; unfold cfSweepSize
        rcases hi with h | h | h | h
        · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
        · exact Or.inl ⟨by omega, by omega⟩)
        (cfDenomCleanG_touch Cb Qb (p + T + csOffR w) w t (p + T + csOffCF w))

/-- **PROVED.** `cfSweepWitnessG` flips `out` iff there exists `t < T` such that the `t`-th
    continued-fraction convergent denominator of `c / Q` yields a valid `FactoringLang` divisor
    witness `g = Nat.gcd N (a ^ (q_t / 2) % N - 1)`, restoring all `cfSweepSize w T` scratch
    wires to `false`. -/
theorem cfSweepWitnessG_spec (Nb Kb Ab Cb Qb out w T p : Nat) (hw : 1 ≤ w)
    (hN : Out Nb (w + 1) p (cfSweepSize w T))
    (hK : Out Kb (w + 1) p (cfSweepSize w T))
    (hA : Out Ab (w + 1) p (cfSweepSize w T))
    (hC : Out Cb (w + 1) p (cfSweepSize w T))
    (hQ : Out Qb (w + 1) p (cfSweepSize w T))
    (hCQ : Cb + (w + 1) ≤ Qb ∨ Qb + (w + 1) ≤ Cb)
    (houtP : out < p ∨ p + cfSweepSize w T ≤ out)
    (houtN : out < Nb ∨ Nb + (w + 1) ≤ out)
    (houtK : out < Kb ∨ Kb + (w + 1) ≤ out)
    (houtA : out < Ab ∨ Ab + (w + 1) ≤ out)
    (houtC : out < Cb ∨ Cb + (w + 1) ≤ out)
    (houtQ : out < Qb ∨ Qb + (w + 1) ≤ out)
    (σ : Asg) (hz : ∀ i, p ≤ i → i < p + cfSweepSize w T → σ i = false)
    (hN2 : 2 ≤ val σ Nb (w + 1)) (hNw : val σ Nb (w + 1) ≤ 2 ^ w)
    (ha : val σ Ab (w + 1) < val σ Nb (w + 1))
    (hQ2 : 2 ≤ val σ Qb (w + 1)) (hQw : val σ Qb (w + 1) ≤ 2 ^ w)
    (hc : val σ Cb (w + 1) < val σ Qb (w + 1)) :
    let N := val σ Nb (w + 1)
    let k := val σ Kb (w + 1)
    let a := val σ Ab (w + 1)
    let Q := val σ Qb (w + 1)
    let c := val σ Cb (w + 1)
    run (cfSweepWitnessG Nb Kb Ab Cb Qb out w T p) σ = fun i =>
      if i = out then σ out ^^ decide (∃ t, t < T ∧ isShorCFWitness N k a Q c t) else σ i := by
  intro N k a Q c
  have hvf := cfSweepFwd_valid Nb Kb Ab Cb Qb w T p hN hK hA hC hQ hCQ T (Nat.le_refl T)
  have hfwd := cfSweepFwd_spec Nb Kb Ab Cb Qb w T p hw hN hK hA hC hQ hCQ
    σ hz hN2 hNw ha hQ2 hQw hc T (Nat.le_refl T)
  set σ1 := run (cfSweepFwd Nb Kb Ab Cb Qb w T p T) σ
  have hσ1_at : ∀ i, σ1 i =
      if p ≤ i ∧ i < p + T then decide (isShorCFWitness N k a Q c (i - p)) else σ i :=
    fun i => congrFun hfwd i
  have hout1 : σ1 out = σ out := by
    rw [hσ1_at out]; unfold cfSweepSize at houtP
    simp [show ¬ (p ≤ out ∧ out < p + T) by omega]
  set σ1' := run [AG.x out] σ1
  have hσ1'_at : ∀ i, σ1' i = if i = out then !σ1 out else σ1 i := by
    intro i; simp only [σ1', run_cons, run_nil, AG.step]; split <;> simp [*]
  have hiz := isZeroG_spec p out T (p + T) (by unfold Out; omega)
    (by unfold cfSweepSize at houtP; omega) (by unfold cfSweepSize at houtP; omega) σ1'
    (fun i a1 a2 => by
      rw [hσ1'_at i]; unfold cfSweepSize at houtP
      simp only [show i ≠ out by omega, ↓reduceIte]
      rw [hσ1_at i]
      simp only [show ¬ (p ≤ i ∧ i < p + T) by omega, ↓reduceIte]
      exact hz i (by omega) (by unfold cfSweepSize; omega))
  have hzero_iff : val σ1' p T = 0 ↔ ¬ (∃ t, t < T ∧ isShorCFWitness N k a Q c t) := by
    rw [val_eq_zero_iff_all_false]
    constructor
    · intro hall ⟨t, ht, hwit⟩
      have h := hall t ht
      rw [hσ1'_at (p + t)] at h
      unfold cfSweepSize at houtP
      simp only [show p + t ≠ out by omega, ↓reduceIte, hσ1_at (p + t),
        show p ≤ p + t ∧ p + t < p + T by omega, and_self, show p + t - p = t by omega] at h
      simp [hwit] at h
    · intro hno j hj
      rw [hσ1'_at (p + j)]
      unfold cfSweepSize at houtP
      simp only [show p + j ≠ out by omega, ↓reduceIte, hσ1_at (p + j),
        show p ≤ p + j ∧ p + j < p + T by omega, and_self, show p + j - p = j by omega]
      have hnj : ¬ isShorCFWitness N k a Q c j := fun hwit => hno ⟨j, hj, hwit⟩
      simp [hnj]
  have hmid : run ([AG.x out] ++ isZeroG p out T (p + T)) σ1 = fun i =>
      if i = out then σ out ^^ decide (∃ t, t < T ∧ isShorCFWitness N k a Q c t) else σ1 i := by
    rw [run_append, hiz]
    funext i
    by_cases hi : i = out
    · rw [hi]
      simp only [↓reduceIte, hσ1'_at out, hout1]
      by_cases hex : ∃ t, t < T ∧ isShorCFWitness N k a Q c t
      · have hnz : val σ1' p T ≠ 0 := fun h => hzero_iff.mp h hex
        simp only [hex, decide_true, hnz, decide_false, Bool.xor_false]
        cases σ out <;> rfl
      · have hz0 : val σ1' p T = 0 := hzero_iff.mpr hex
        simp only [hex, decide_false, hz0, decide_true, Bool.xor_false]
        cases σ out <;> rfl
    · simp only [hi, ↓reduceIte, hσ1'_at i]
  have htouch : Touch (fun i => i ≠ out) (cfSweepFwd Nb Kb Ab Cb Qb w T p T).reverse :=
    touch_reverse (touch_mono (fun i hi => by
      rcases hi with h | h | h | h | h | h <;> omega)
      (cfSweepFwd_touch Nb Kb Ab Cb Qb w T p T (Nat.le_refl T)))
  have hwrites : WritesIn (fun i => i ≠ out) (cfSweepFwd Nb Kb Ab Cb Qb w T p T).reverse :=
    writes_of_touch htouch
  unfold cfSweepWitnessG
  rw [run_append, run_append, hmid]
  set σ2 : Asg := fun i =>
    if i = out then σ out ^^ decide (∃ t, t < T ∧ isShorCFWitness N k a Q c t) else σ1 i
  funext i
  by_cases hi : i = out
  · subst hi
    rw [run_frame hwrites σ2 (by simp)]
    simp [σ2]
  · simp only [hi, ↓reduceIte]
    have hloc := run_local htouch (σ := σ2) (τ := σ1)
      (fun j hj => by simp [σ2, hj]) i hi
    rw [hloc]
    exact run_reverse hvf σ |> fun h => congrFun h i

/-- **PROVED.** Soundness of `cfSweepWitnessG`: if any convergent `t < T` yields a witness,
    then `FactoringLang (pairBits N k)`. -/
theorem cfSweepWitnessG_sound (N k a Q c T : Nat)
    (h : decide (∃ t, t < T ∧ isShorCFWitness N k a Q c t) = true) :
    FactoringLang (pairBits N k) := by
  have ⟨t, _, hwit⟩ := of_decide_eq_true h
  exact cfStepWitnessG_sound N k a Q c t (decide_eq_true hwit)

end SweepAG
end Stage4
end PvsBQP
