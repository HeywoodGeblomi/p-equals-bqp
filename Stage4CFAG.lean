import Stage4GcdAG

/-!
# Stage 4: Reversible `AG` Continued-Fraction Convergent Extraction & Witness OR-Composition

Advances the reversible `AG` factoring post-processing residual toward
`BQP Uniformity.pUniform FactoringLang`:

## Proved here (zero `sorry`, standard axioms only)
1. **Unconditional Continued-Fraction Bezout Invariant (`CFInv`, `cfInv_step`, `cfInv_iter`,
   `cfDenom_bezout`)**:
   without assuming `Nat.gcd Q c = 1`, for every `2 ≤ Q`, `c < Q`, and step `t`, the state
   `s = euIter Q t (euStart Q c)` satisfies `s.u0 < Q`, `s.u1 < Q`, and the exact Bezout
   congruences relating the convergent denominator `s.u0` and remainder `s.r0` to `c` mod `Q`.
2. **Clean-ancilla Convergent Denominator Extractor (`cfDenomCleanG`, `cfDenomCleanG_spec`,
   `length_cfDenomCleanG_poly`)**:
   wraps `invInitG Cb Qb w p ++ euLoopG Qb w p t (p + invLoopOff w)` in Bennett
   compute–copy–uncompute to XOR the `t`-th continued-fraction convergent denominator
   `(euIter Q t (euStart Q c)).u0` into `Tb` (width `w + 1`) while restoring all scratch wires
   to `false`, in `O((t + 1) * w ^ 2)` `AG` gates.
3. **Zero-ancilla Reversible OR-Accumulator (`orAccumG`, `orAccumG_spec`, `orAccumG_valid`)**:
   6-gate `AG` gadget `[.x f1, .x f2, .x out, .ccx f1 f2 out, .x f1, .x f2]` computing
   `out ← out ⊕ (f1 ∨ f2)` with zero scratch wires and leaving `f1, f2` unchanged.
4. **Combined Even-or-GCD Factoring Witness Check (`evenOrGcdWitnessG`,
   `evenOrGcdWitnessG_spec`, `evenOrGcdWitnessG_sound`, `length_evenOrGcdWitnessG_poly`)**:
   composes `evenFactorCheckG`, `gcdWitnessCheckG`, and `orAccumG` in Bennett form to flip
   `out` iff either `N` is an even composite with `2 ≤ k` or `Nat.gcd N a` is a valid
   `FactoringLang` divisor witness, restoring all scratch wires to `false`, and proving
   soundness (`true → FactoringLang (pairBits N k)`).
-/

namespace PvsBQP
namespace Stage4
namespace CFAG

open Arith PostProc DivVerify GcdAG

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

/-! ### Part 1: Unconditional Continued-Fraction Bezout Invariant -/

/-- Unconditional continued-fraction Bezout invariant for `euStep Q` on `euStart Q c`
    (no coprimality assumption on `Q` and `c`). -/
def CFInv (Q c : Nat) (s : ES) : Prop :=
  s.u0 < Q ∧ s.u1 < Q ∧ (s.r1 = 0 ∨ s.r1 < s.r0) ∧
  (s.par = true → s.u1 * c % Q = s.r1 % Q ∧ (s.u0 * c + s.r0) % Q = 0) ∧
  (s.par = false → (s.u1 * c + s.r1) % Q = 0 ∧ s.u0 * c % Q = s.r0 % Q)

theorem cfInv_step (Q c : Nat) (hQ : 0 < Q) (s : ES) (h : CFInv Q c s) :
    CFInv Q c (euStep Q s) := by
  unfold euStep
  by_cases h0 : s.r1 = 0
  · simp [h0]; exact h
  · simp only [h0, ↓reduceIte]
    rcases h with ⟨hu0, hu1, hord, htrue, hfalse⟩
    have hpos : 0 < s.r1 := Nat.pos_of_ne_zero h0
    have hrem : s.r0 % s.r1 < s.r1 := Nat.mod_lt _ hpos
    have hdiv : s.r0 = s.r1 * (s.r0 / s.r1) + s.r0 % s.r1 := (Nat.div_add_mod s.r0 s.r1).symm
    refine ⟨hu1, Nat.mod_lt _ hQ, Or.inr hrem, ?_, ?_⟩
    · intro hp
      have hpf : s.par = false := by cases hsp : s.par <;> simp [hsp] at hp; rfl
      obtain ⟨h1, h2⟩ := hfalse hpf
      refine ⟨?_, ?_⟩
      · show ((s.u0 + s.u1 * (s.r0 / s.r1)) % Q) * c % Q = (s.r0 % s.r1) % Q
        rw [Nat.mod_mul_mod]
        have hexp : (s.u0 + s.u1 * (s.r0 / s.r1)) * c = s.u0 * c + (s.r0 / s.r1) * (s.u1 * c) := by
          rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (s.r0 / s.r1) c, ← Nat.mul_assoc,
            Nat.mul_comm (s.u1 * c) (s.r0 / s.r1)]
        -- Add `(s.r0 / s.r1) * s.r1` and reduce mod Q using `(s.u1 * c + s.r1) % Q = 0`
        have hzero : ((s.u0 + s.u1 * (s.r0 / s.r1)) * c + (s.r0 / s.r1) * s.r1) % Q = s.r0 % Q := by
          have ha : (s.u0 + s.u1 * (s.r0 / s.r1)) * c + (s.r0 / s.r1) * s.r1 =
              s.u0 * c + (s.r0 / s.r1) * (s.u1 * c + s.r1) := by
            rw [hexp, Nat.mul_add, Nat.add_assoc]
          rw [ha, mod_congr_add_mul Q (s.u0 * c) (s.r0 / s.r1) (s.u1 * c + s.r1) 0 (by simpa using h1)]
          simpa using h2
        have hr0 : s.r0 = s.r0 % s.r1 + (s.r0 / s.r1) * s.r1 := by
          rw [Nat.mul_comm, Nat.add_comm]; exact hdiv
        -- Cancel `(s.r0 / s.r1) * s.r1` modulo Q
        have hmod : ((s.u0 + s.u1 * (s.r0 / s.r1)) * c + (s.r0 / s.r1) * s.r1) % Q =
            (s.r0 % s.r1 + (s.r0 / s.r1) * s.r1) % Q := by
          rw [hzero, ← hr0]
        -- Use `a % Q = b % Q` from `(a + d) % Q = (b + d) % Q`
        set A := (s.u0 + s.u1 * (s.r0 / s.r1)) * c
        set B := s.r0 % s.r1
        set D := (s.r0 / s.r1) * s.r1
        have hA : A % Q < Q := Nat.mod_lt _ hQ
        have hB : B % Q < Q := Nat.mod_lt _ hQ
        have hD : D % Q < Q := Nat.mod_lt _ hQ
        rw [Nat.add_mod A D Q, Nat.add_mod B D Q] at hmod
        have hred : ∀ x y : Nat, x < Q → y < Q →
            (x + y) % Q = if x + y < Q then x + y else x + y - Q := by
          intro x y hx hy
          split
          · exact Nat.mod_eq_of_lt ‹_›
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hred (A % Q) (D % Q) hA hD, hred (B % Q) (D % Q) hB hD] at hmod
        split at hmod <;> split at hmod <;> omega
      · exact h1
    · intro hp
      have hpt : s.par = true := by cases hsp : s.par <;> simp [hsp] at hp; rfl
      obtain ⟨h1, h2⟩ := htrue hpt
      refine ⟨?_, ?_⟩
      · show (((s.u0 + s.u1 * (s.r0 / s.r1)) % Q) * c + s.r0 % s.r1) % Q = 0
        rw [Nat.add_mod, Nat.mod_mul_mod, ← Nat.add_mod]
        have hexp : (s.u0 + s.u1 * (s.r0 / s.r1)) * c + s.r0 % s.r1 =
            (s.u0 * c + s.r0 % s.r1) + (s.r0 / s.r1) * (s.u1 * c) := by
          rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (s.r0 / s.r1) c, ← Nat.mul_assoc,
            Nat.mul_comm (s.u1 * c) (s.r0 / s.r1)]
          omega
        rw [hexp, mod_congr_add_mul Q (s.u0 * c + s.r0 % s.r1) (s.r0 / s.r1) (s.u1 * c) s.r1 h1]
        have hcomb : s.u0 * c + s.r0 % s.r1 + (s.r0 / s.r1) * s.r1 = s.u0 * c + s.r0 := by
          rw [Nat.add_assoc, Nat.mul_comm (s.r0 / s.r1) s.r1, Nat.add_comm (s.r0 % s.r1), ← hdiv]
        rw [hcomb]
        exact h2
      · exact h1

theorem cfInv_iter (Q c : Nat) (hQ : 0 < Q) : ∀ (t : Nat) (s : ES),
    CFInv Q c s → CFInv Q c (euIter Q t s)
  | 0, _, h => h
  | t + 1, s, h => cfInv_iter Q c hQ t _ (cfInv_step Q c hQ s h)

/-- **PROVED.** For any `2 ≤ Q`, `c < Q`, and step `t`, the `t`-th convergent state
    `s = euIter Q t (euStart Q c)` satisfies `s.u0 < Q` and the exact Bezout congruence
    linking `s.u0 * c` and `s.r0` modulo `Q`. -/
theorem cfDenom_bezout (Q c t : Nat) (hQ : 2 ≤ Q) (hc : c < Q) :
    let s := euIter Q t (euStart Q c)
    s.u0 < Q ∧
    ((s.u0 * c + s.r0) % Q = 0 ∨ s.u0 * c % Q = s.r0 % Q) := by
  have h0 : CFInv Q c (euStart Q c) := by
    refine ⟨by show 0 < Q; omega, by show 1 < Q; omega, Or.inr hc, fun _ => ⟨?_, ?_⟩,
      fun h => absurd h (by simp [euStart])⟩
    · show 1 * c % Q = c % Q; rw [Nat.one_mul]
    · show (0 * c + Q) % Q = 0; simp
  have ht := cfInv_iter Q c (by omega) t (euStart Q c) h0
  refine ⟨ht.1, ?_⟩
  cases hp : (euIter Q t (euStart Q c)).par
  · exact Or.inr (ht.2.2.2.2 hp).2
  · exact Or.inl (ht.2.2.2.1 hp).2

/-! ### Part 2: Clean-Ancilla Convergent Denominator Extractor (`cfDenomCleanG`) -/

/-- Scratch size for `cfDenomFwdG` running `t` Euclid steps. -/
def cfSize (w t : Nat) : Nat := invLoopOff w + t * euSize w

/-- Base address of the `u0` convergent-denominator register after `t` Euclid steps. -/
def cfRes (w t p : Nat) : Nat := euBase w p t (p + invLoopOff w) + 2 * (w + 1)

/-- Forward `t`-step Euclid circuit computing the `t`-th continued-fraction state of `c / Q`. -/
def cfDenomFwdG (Cb Qb w t p : Nat) : List AG :=
  invInitG Cb Qb w p ++ euLoopG Qb w p t (p + invLoopOff w)

/-- Clean-ancilla Bennett continued-fraction convergent denominator extractor:
    XORs `(euIter Q t (euStart Q c)).u0` into `Tb` (width `w + 1`) and restores all
    `cfSize w t` scratch wires at `p` to `false`. -/
def cfDenomCleanG (Cb Qb Tb w t p : Nat) : List AG :=
  cfDenomFwdG Cb Qb w t p ++ copyG (cfRes w t p) Tb (w + 1) ++ (cfDenomFwdG Cb Qb w t p).reverse

theorem cfRes_loc (w t p : Nat) :
    p ≤ cfRes w t p ∧ cfRes w t p + (w + 1) ≤ p + cfSize w t := by
  have h := euBase_loc w p t (p + invLoopOff w)
  unfold cfRes cfSize invLoopOff invStateSize at *
  rcases h with h | ⟨h1, h2⟩ <;> omega

theorem cfDenomFwdG_writes (Cb Qb w t p : Nat) :
    WritesIn (fun i => p ≤ i ∧ i < p + cfSize w t) (cfDenomFwdG Cb Qb w t p) := by
  unfold cfDenomFwdG cfSize invLoopOff
  exact writes_append
    (writes_mono (fun i h => by omega) (invInitG_writes Cb Qb w p))
    (writes_mono (fun i h => by omega) (euLoopG_writes Qb w p t (p + invStateSize w)))

theorem cfDenomFwdG_touch (Cb Qb w t p : Nat) :
    Touch (fun i => (p ≤ i ∧ i < p + cfSize w t) ∨ (Cb ≤ i ∧ i < Cb + (w + 1)) ∨
      (Qb ≤ i ∧ i < Qb + (w + 1))) (cfDenomFwdG Cb Qb w t p) := by
  unfold cfDenomFwdG cfSize invLoopOff
  exact touch_append
    (touch_mono (fun i h => by
      rcases h with h | h | h
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h))
      (invInitG_touch Cb Qb w p))
    (touch_mono (fun i h => by
      rcases h with h | h | h
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inl ⟨by omega, by unfold invStateSize at *; omega⟩
      · exact Or.inr (Or.inr h))
      (euLoopG_touch Qb w p t (p + invStateSize w)))

theorem cfDenomFwdG_valid (Cb Qb w t p : Nat)
    (hC : Out Cb (w + 1) p (cfSize w t)) (hQ : Out Qb (w + 1) p (cfSize w t))
    (hCQ : Cb + (w + 1) ≤ Qb ∨ Qb + (w + 1) ≤ Cb) :
    Valid (cfDenomFwdG Cb Qb w t p) := by
  unfold cfDenomFwdG cfSize invLoopOff Out at *
  refine valid_append
    (invInitG_valid Cb Qb w p (by unfold Out; omega) (by unfold Out; omega) hCQ)
    (euLoopG_valid Qb w p t (p + invStateSize w)
      (by unfold Out invStateSize; omega) (by unfold Out; omega))

theorem cfDenomCleanG_writes (Cb Qb Tb w t p : Nat) :
    WritesIn (fun i => (p ≤ i ∧ i < p + cfSize w t) ∨ (Tb ≤ i ∧ i < Tb + (w + 1)))
      (cfDenomCleanG Cb Qb Tb w t p) := by
  unfold cfDenomCleanG
  refine writes_append (writes_append
    (writes_mono (fun i h => Or.inl h) (cfDenomFwdG_writes Cb Qb w t p))
    (writes_mono (fun i h => Or.inr h) (copyG_writes (cfRes w t p) Tb (w + 1))))
    (writes_mono (fun i h => Or.inl h)
      (fun g hg => cfDenomFwdG_writes Cb Qb w t p g (List.mem_reverse.mp hg)))

theorem cfDenomCleanG_touch (Cb Qb Tb w t p : Nat) :
    Touch (fun i => (p ≤ i ∧ i < p + cfSize w t) ∨ (Cb ≤ i ∧ i < Cb + (w + 1)) ∨
      (Qb ≤ i ∧ i < Qb + (w + 1)) ∨ (Tb ≤ i ∧ i < Tb + (w + 1)))
      (cfDenomCleanG Cb Qb Tb w t p) := by
  unfold cfDenomCleanG
  have hr := cfRes_loc w t p
  refine touch_append (touch_append
    (touch_mono (fun i h => by
      rcases h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h)))
      (cfDenomFwdG_touch Cb Qb w t p))
    (touch_mono (fun i h => by
      rcases h with h | h
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr (Or.inr (Or.inr h)))
      (copyG_touch (cfRes w t p) Tb (w + 1))))
    (touch_reverse (touch_mono (fun i h => by
      rcases h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h)))
      (cfDenomFwdG_touch Cb Qb w t p)))

theorem cfDenomCleanG_valid (Cb Qb Tb w t p : Nat)
    (hC : Out Cb (w + 1) p (cfSize w t)) (hQ : Out Qb (w + 1) p (cfSize w t))
    (hT : Out Tb (w + 1) p (cfSize w t))
    (hCQ : Cb + (w + 1) ≤ Qb ∨ Qb + (w + 1) ≤ Cb) :
    Valid (cfDenomCleanG Cb Qb Tb w t p) := by
  unfold cfDenomCleanG
  have hv := cfDenomFwdG_valid Cb Qb w t p hC hQ hCQ
  have hr := cfRes_loc w t p
  unfold Out at hT
  exact valid_append (valid_append hv (copyG_valid (cfRes w t p) Tb (w + 1) (by omega)))
    (valid_reverse hv)

theorem length_cfDenomCleanG_poly (Cb Qb Tb w t p : Nat) :
    (cfDenomCleanG Cb Qb Tb w t p).length ≤ 800 * (t + 1) * (w + 1) ^ 2 := by
  unfold cfDenomCleanG cfDenomFwdG
  simp only [List.length_append, List.length_reverse, length_invInitG, length_euLoopG, length_copyG]
  have heu : euStepLen w ≤ 400 * (w + 1) ^ 2 := by
    unfold euStepLen
    have hdiv : (w + 1) * (11 * w + 15) ≤ 20 * (w + 1) ^ 2 := by
      calc (w + 1) * (11 * w + 15)
          ≤ (w + 1) * (20 * (w + 1)) := Nat.mul_le_mul_left (w + 1) (by omega)
        _ = 20 * (w + 1) ^ 2 := by rw [Nat.pow_two, Nat.mul_left_comm]
    have hmul : (w + 1) * (33 * (w + 1) + 6) ≤ 40 * (w + 1) ^ 2 := by
      calc (w + 1) * (33 * (w + 1) + 6)
          ≤ (w + 1) * (40 * (w + 1)) := Nat.mul_le_mul_left (w + 1) (by omega)
        _ = 40 * (w + 1) ^ 2 := by rw [Nat.pow_two, Nat.mul_left_comm]
    have h1 : (w + 1) ≤ (w + 1) ^ 2 := by
      rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos w)
    have h2 : 1 ≤ (w + 1) ^ 2 := Nat.le_trans (Nat.succ_pos w) h1
    omega
  have ht : t * euStepLen w ≤ 400 * t * (w + 1) ^ 2 := by
    calc t * euStepLen w ≤ t * (400 * (w + 1) ^ 2) := Nat.mul_le_mul_left t heu
      _ = 400 * t * (w + 1) ^ 2 := by rw [Nat.mul_left_comm, Nat.mul_assoc]
  have h1 : (w + 1) ≤ (w + 1) ^ 2 := by
    rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos w)
  have h2 : 1 ≤ (w + 1) ^ 2 := Nat.le_trans (Nat.succ_pos w) h1
  have hmul : 800 * (t + 1) * (w + 1) ^ 2 = 800 * t * (w + 1) ^ 2 + 800 * (w + 1) ^ 2 := by
    rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
  rw [hmul]
  have h2t : 2 * (t * euStepLen w) ≤ 800 * t * (w + 1) ^ 2 := by
    calc 2 * (t * euStepLen w) ≤ 2 * (400 * t * (w + 1) ^ 2) := Nat.mul_le_mul_left 2 ht
      _ = 800 * t * (w + 1) ^ 2 := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]
  omega

/-- **PROVED.** `cfDenomCleanG` XORs the `t`-th continued-fraction convergent denominator
    `(euIter Q t (euStart Q c)).u0` into `Tb` (width `w + 1`) cleanly, restoring all scratch
    wires to `false`. -/
theorem cfDenomCleanG_spec (Cb Qb Tb w t p : Nat) (σ : Asg)
    (hC : Out Cb (w + 1) p (cfSize w t)) (hQ : Out Qb (w + 1) p (cfSize w t))
    (hT : Out Tb (w + 1) p (cfSize w t))
    (hCQ : Cb + (w + 1) ≤ Qb ∨ Qb + (w + 1) ≤ Cb)
    (hCT : Cb + (w + 1) ≤ Tb ∨ Tb + (w + 1) ≤ Cb)
    (hQT : Qb + (w + 1) ≤ Tb ∨ Tb + (w + 1) ≤ Qb)
    (hz : ∀ i, p ≤ i → i < p + cfSize w t → σ i = false)
    (hQ2 : 2 ≤ val σ Qb (w + 1)) (hQw : val σ Qb (w + 1) ≤ 2 ^ w)
    (hc : val σ Cb (w + 1) < val σ Qb (w + 1)) :
    let Q := val σ Qb (w + 1)
    let c := val σ Cb (w + 1)
    let q := (euIter Q t (euStart Q c)).u0
    run (cfDenomCleanG Cb Qb Tb w t p) σ = fun i =>
      if Tb ≤ i ∧ i < Tb + (w + 1) then σ i ^^ natBit q (i - Tb) else σ i := by
  intro Q c q
  have hC' : Cb + (w + 1) ≤ p ∨ p + (invLoopOff w + t * euSize w) ≤ Cb := hC
  have hQ' : Qb + (w + 1) ≤ p ∨ p + (invLoopOff w + t * euSize w) ≤ Qb := hQ
  have hT' : Tb + (w + 1) ≤ p ∨ p + (invLoopOff w + t * euSize w) ≤ Tb := hT
  have hfwd_val : val (run (cfDenomFwdG Cb Qb w t p) σ) (cfRes w t p) (w + 1) = q := by
    unfold cfDenomFwdG
    rw [run_append]
    have hinit := invInit_spec Cb Qb w p σ
      (by unfold Out; unfold invLoopOff at hC'; omega)
      (by unfold Out; unfold invLoopOff at hQ'; omega)
      hCQ (fun i a1 a2 => hz i a1 (by unfold cfSize invLoopOff; omega))
    generalize hσ1 : run (invInitG Cb Qb w p) σ = σ1 at hinit
    have hQb1 : val σ1 Qb (w + 1) = Q :=
      val_congr (fun i a1 a2 => hinit.1 i (by unfold invLoopOff at hQ'; omega))
    have hloop := euLoop_spec Qb w p t (p + invLoopOff w) σ1
      (by unfold Out invLoopOff invStateSize; omega)
      (by unfold Out; omega)
      (fun i a1 a2 => by
        rw [hinit.1 i (by unfold invLoopOff at a1; omega)]
        exact hz i (by omega) (by unfold cfSize; omega))
      (by rw [hQb1]; exact hQw)
      (by rw [hinit.2]; exact hQw)
      (by rw [hinit.2]; exact Nat.le_trans (Nat.le_of_lt hc) hQw)
      (by rw [hinit.2, hQb1]; show 0 < Q; omega)
      (by rw [hinit.2, hQb1]; show 1 < Q; omega)
    have hst : stOf (run (euLoopG Qb w p t (p + invLoopOff w)) σ1)
        (euBase w p t (p + invLoopOff w)) w = euIter Q t (euStart Q c) := by
      rw [hloop.2, hQb1, hinit.2]
    exact congrArg ES.u0 hst
  have hv := cfDenomFwdG_valid Cb Qb w t p hC hQ hCQ
  have hr := cfRes_loc w t p
  have hcopy_disj : cfRes w t p + (w + 1) ≤ Tb ∨ Tb + (w + 1) ≤ cfRes w t p := by
    unfold cfSize at hr; omega
  have hben := bennett (P := fun i => (p ≤ i ∧ i < p + cfSize w t) ∨
      (Cb ≤ i ∧ i < Cb + (w + 1)) ∨ (Qb ≤ i ∧ i < Qb + (w + 1)))
    (Q := fun i => Tb ≤ i ∧ i < Tb + (w + 1))
    (cfDenomFwdG_touch Cb Qb w t p) hv (copyG_writes (cfRes w t p) Tb (w + 1))
    (fun i hp hq => by
      unfold cfSize at hp
      rcases hp with h | h | h <;> omega)
    σ
  unfold cfDenomCleanG
  funext i
  by_cases hi : Tb ≤ i ∧ i < Tb + (w + 1)
  · have hnotP : ¬ ((p ≤ i ∧ i < p + cfSize w t) ∨
        (Cb ≤ i ∧ i < Cb + (w + 1)) ∨ (Qb ≤ i ∧ i < Qb + (w + 1))) := by
      unfold cfSize; omega
    rw [hben.2 i hnotP, copyG_spec (cfRes w t p) Tb (w + 1) hcopy_disj]
    simp only [hi]
    have hTσ : run (cfDenomFwdG Cb Qb w t p) σ i = σ i :=
      run_frame (cfDenomFwdG_writes Cb Qb w t p) σ (by unfold cfSize; omega)
    have hbit := natBit_val_eq (run (cfDenomFwdG Cb Qb w t p) σ) (cfRes w t p) (w + 1) (i - Tb) (by omega)
    rw [hTσ, ← hbit, hfwd_val]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hi)]
    by_cases hP : (p ≤ i ∧ i < p + cfSize w t) ∨
        (Cb ≤ i ∧ i < Cb + (w + 1)) ∨ (Qb ≤ i ∧ i < Qb + (w + 1))
    · exact hben.1 i hP
    · rw [hben.2 i hP, copyG_spec (cfRes w t p) Tb (w + 1) hcopy_disj, ite_eq_right_iff.mpr (fun h => absurd h hi)]
      exact run_frame (cfDenomFwdG_writes Cb Qb w t p) σ (fun h => hP (Or.inl h))

/-! ### Part 3: Zero-Ancilla Reversible OR-Accumulator (`orAccumG`) -/

/-- Zero-ancilla 6-gate `AG` OR-accumulator: `out ← out ⊕ (f1 ∨ f2)`, preserving `f1` and `f2`. -/
def orAccumG (f1 f2 out : Nat) : List AG :=
  [.x f1, .x f2, .x out, .ccx f1 f2 out, .x f1, .x f2]

theorem orAccumG_valid (f1 f2 out : Nat) (h1 : f1 ≠ out) (h2 : f2 ≠ out) :
    Valid (orAccumG f1 f2 out) := by
  intro g hg
  simp only [orAccumG, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [AG.ok, h1, h2]

theorem orAccumG_writes (f1 f2 out : Nat) :
    WritesIn (fun i => i = f1 ∨ i = f2 ∨ i = out) (orAccumG f1 f2 out) := by
  intro g hg
  simp only [orAccumG, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [AG.tgt]

/-- **PROVED.** `orAccumG` flips `out` iff `σ f1 || σ f2`, leaving all other wires unchanged. -/
theorem orAccumG_spec (f1 f2 out : Nat) (h12 : f1 ≠ f2) (h1o : f1 ≠ out) (h2o : f2 ≠ out)
    (σ : Asg) :
    run (orAccumG f1 f2 out) σ = fun i =>
      if i = out then σ out ^^ (σ f1 || σ f2) else σ i := by
  funext i
  unfold orAccumG
  simp only [run_cons, run_nil, AG.step]
  by_cases ho : i = out
  · subst ho
    simp only [h1o, h2o, h1o.symm, h2o.symm, h12, h12.symm, ↓reduceIte]
    cases σ f1 <;> cases σ f2 <;> cases σ i <;> rfl
  · by_cases h1 : i = f1
    · subst h1
      simp only [ho, h12, ↓reduceIte, Bool.not_not]
    · by_cases h2 : i = f2
      · subst h2
        simp only [ho, h1, ↓reduceIte, Bool.not_not]
      · simp only [ho, h1, h2, ↓reduceIte]

/-! ### Part 4: Combined Even-or-GCD Factoring Witness Check (`evenOrGcdWitnessG`) -/

def eogOffF1 (_w : Nat) : Nat := 0
def eogOffF2 (_w : Nat) : Nat := 1
def eogOffEven (_w : Nat) : Nat := 2
def eogOffGcd (w : Nat) : Nat := 2 + evenCheckSize w
def evenOrGcdSize (w : Nat) : Nat := eogOffGcd w + gcdWitnessSize w

/-- Forward computation of the two witness flags `f1` (even-factor) and `f2` (GCD witness). -/
def evenOrGcdFwd (Nb Kb Ab w p : Nat) : List AG :=
  evenFactorCheckG Nb Kb (p + eogOffF1 w) w (p + eogOffEven w) ++
  gcdWitnessCheckG Nb Kb Ab (p + eogOffF2 w) w (p + eogOffGcd w)

/-- Clean-ancilla Bennett combined witness check: flips `out` iff either
    `(4 ≤ N ∧ N % 2 = 0 ∧ 2 ≤ k)` OR `g = Nat.gcd N a` satisfies
    `2 ≤ g ∧ g ≤ k ∧ g < N ∧ N % g = 0`, restoring all scratch wires to `false`. -/
def evenOrGcdWitnessG (Nb Kb Ab out w p : Nat) : List AG :=
  evenOrGcdFwd Nb Kb Ab w p ++
  orAccumG (p + eogOffF1 w) (p + eogOffF2 w) out ++
  (evenOrGcdFwd Nb Kb Ab w p).reverse

theorem evenOrGcdSize_le (w : Nat) : evenOrGcdSize w ≤ 150 * (w + 1) ^ 3 := by
  unfold evenOrGcdSize eogOffGcd
  have he := evenCheckSize_le w
  have hg := gcdWitnessSize_le w
  have hlin : w + 1 ≤ (w + 1) ^ 3 := by
    have h1 : 1 ≤ (w + 1) ^ 2 := Nat.one_le_pow 2 (w + 1) (Nat.succ_pos w)
    calc w + 1 = (w + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ (w + 1) * (w + 1) ^ 2 := Nat.mul_le_mul_left _ h1
      _ = (w + 1) ^ 3 := by rw [Nat.mul_comm]; rfl
  have h1 : 1 ≤ (w + 1) ^ 3 := Nat.le_trans (Nat.succ_pos w) hlin
  omega

theorem length_evenOrGcdWitnessG_poly (Nb Kb Ab out w p : Nat) :
    (evenOrGcdWitnessG Nb Kb Ab out w p).length ≤ 30000 * (w + 1) ^ 3 := by
  unfold evenOrGcdWitnessG evenOrGcdFwd orAccumG
  simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil]
  have he := length_evenFactorCheckG_poly Nb Kb (p + eogOffF1 w) w (p + eogOffEven w)
  have hg := length_gcdWitnessCheckG_poly Nb Kb Ab (p + eogOffF2 w) w (p + eogOffGcd w)
  have hlin : w + 1 ≤ (w + 1) ^ 3 := by
    have h1 : 1 ≤ (w + 1) ^ 2 := Nat.one_le_pow 2 (w + 1) (Nat.succ_pos w)
    calc w + 1 = (w + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ (w + 1) * (w + 1) ^ 2 := Nat.mul_le_mul_left _ h1
      _ = (w + 1) ^ 3 := by rw [Nat.mul_comm]; rfl
  have h1 : 1 ≤ (w + 1) ^ 3 := Nat.le_trans (Nat.succ_pos w) hlin
  omega

theorem evenOrGcdWitnessG_valid (Nb Kb Ab out w p : Nat) (hw : 2 ≤ w)
    (hN : Out Nb (w + 1) p (evenOrGcdSize w))
    (hK : Out Kb (w + 1) p (evenOrGcdSize w))
    (hA : Out Ab (w + 1) p (evenOrGcdSize w))
    (hAN : Ab + (w + 1) ≤ Nb ∨ Nb + (w + 1) ≤ Ab)
    (houtP : out < p ∨ p + evenOrGcdSize w ≤ out) :
    Valid (evenOrGcdWitnessG Nb Kb Ab out w p) := by
  have hN' : Nb + (w + 1) ≤ p ∨ p + (2 + evenCheckSize w + gcdWitnessSize w) ≤ Nb := hN
  have hK' : Kb + (w + 1) ≤ p ∨ p + (2 + evenCheckSize w + gcdWitnessSize w) ≤ Kb := hK
  have hA' : Ab + (w + 1) ≤ p ∨ p + (2 + evenCheckSize w + gcdWitnessSize w) ≤ Ab := hA
  have houtP' : out < p ∨ p + (2 + evenCheckSize w + gcdWitnessSize w) ≤ out := houtP
  have hvf : Valid (evenOrGcdFwd Nb Kb Ab w p) := by
    unfold evenOrGcdFwd eogOffF1 eogOffF2 eogOffEven eogOffGcd
    exact valid_append
      (evenFactorCheckG_valid Nb Kb (p + 0) w (p + 2) hw
        (by unfold Out; omega) (by unfold Out; omega) (by omega))
      (gcdWitnessCheckG_valid Nb Kb Ab (p + 1) w (p + (2 + evenCheckSize w))
        (by unfold Out; omega) (by unfold Out; omega) (by unfold Out; omega) hAN (by omega))
  unfold evenOrGcdWitnessG
  exact valid_append (valid_append hvf
    (orAccumG_valid _ _ _ (by unfold eogOffF1; omega) (by unfold eogOffF2; omega)))
    (valid_reverse hvf)

/-- **PROVED.** `evenOrGcdWitnessG` flips `out` iff either `N` is an even composite with `2 ≤ k`
    or `g = Nat.gcd N a` is a valid `FactoringLang` divisor witness, restoring all scratch wires
    to `false`. -/
theorem evenOrGcdWitnessG_spec (Nb Kb Ab out w p : Nat) (hw : 2 ≤ w)
    (hN : Out Nb (w + 1) p (evenOrGcdSize w))
    (hK : Out Kb (w + 1) p (evenOrGcdSize w))
    (hA : Out Ab (w + 1) p (evenOrGcdSize w))
    (hAN : Ab + (w + 1) ≤ Nb ∨ Nb + (w + 1) ≤ Ab)
    (houtP : out < p ∨ p + evenOrGcdSize w ≤ out)
    (houtN : out < Nb ∨ Nb + (w + 1) ≤ out)
    (houtK : out < Kb ∨ Kb + (w + 1) ≤ out)
    (houtA : out < Ab ∨ Ab + (w + 1) ≤ out)
    (σ : Asg) (hz : ∀ i, p ≤ i → i < p + evenOrGcdSize w → σ i = false)
    (hN2 : 2 ≤ val σ Nb (w + 1)) (hNw : val σ Nb (w + 1) ≤ 2 ^ w)
    (ha : val σ Ab (w + 1) < val σ Nb (w + 1)) :
    let N := val σ Nb (w + 1)
    let k := val σ Kb (w + 1)
    let g := Nat.gcd N (val σ Ab (w + 1))
    run (evenOrGcdWitnessG Nb Kb Ab out w p) σ = fun i =>
      if i = out then
        σ out ^^ (decide (4 ≤ N ∧ N % 2 = 0 ∧ 2 ≤ k) ||
                  decide (2 ≤ g ∧ g ≤ k ∧ g < N ∧ N % g = 0))
      else σ i := by
  intro N k g
  have hN' : Nb + (w + 1) ≤ p ∨ p + (2 + evenCheckSize w + gcdWitnessSize w) ≤ Nb := hN
  have hK' : Kb + (w + 1) ≤ p ∨ p + (2 + evenCheckSize w + gcdWitnessSize w) ≤ Kb := hK
  have hA' : Ab + (w + 1) ≤ p ∨ p + (2 + evenCheckSize w + gcdWitnessSize w) ≤ Ab := hA
  have houtP' : out < p ∨ p + (2 + evenCheckSize w + gcdWitnessSize w) ≤ out := houtP
  have hvf : Valid (evenOrGcdFwd Nb Kb Ab w p) := by
    unfold evenOrGcdFwd eogOffF1 eogOffF2 eogOffEven eogOffGcd
    exact valid_append
      (evenFactorCheckG_valid Nb Kb (p + 0) w (p + 2) hw
        (by unfold Out; omega) (by unfold Out; omega) (by omega))
      (gcdWitnessCheckG_valid Nb Kb Ab (p + 1) w (p + (2 + evenCheckSize w))
        (by unfold Out; omega) (by unfold Out; omega) (by unfold Out; omega) hAN (by omega))
  -- Step 1: evaluate `evenOrGcdFwd` on `σ`
  have hfwd_eq : run (evenOrGcdFwd Nb Kb Ab w p) σ = fun i =>
      if i = p + 1 then decide (2 ≤ g ∧ g ≤ k ∧ g < N ∧ N % g = 0)
      else if i = p then decide (4 ≤ N ∧ N % 2 = 0 ∧ 2 ≤ k)
      else σ i := by
    unfold evenOrGcdFwd eogOffF1 eogOffF2 eogOffEven eogOffGcd
    rw [run_append]
    have h1 := evenFactorCheckG_spec Nb Kb (p + 0) w (p + 2) hw
      (by unfold Out; omega) (by unfold Out; omega) (by omega) (by omega) (by omega)
      σ (fun i a b => hz i (by omega) (by unfold evenOrGcdSize eogOffGcd; omega))
    generalize hσ1 : run (evenFactorCheckG Nb Kb (p + 0) w (p + 2)) σ = σ1 at h1
    have h1_at : ∀ i, σ1 i = if i = p then σ p ^^ decide (4 ≤ N ∧ N % 2 = 0 ∧ 2 ≤ k) else σ i :=
      fun i => by simpa using congrFun h1 i
    have hN1 : val σ1 Nb (w + 1) = N :=
      val_congr (fun i a b => by rw [h1_at i]; simp [show i ≠ p by omega])
    have hK1 : val σ1 Kb (w + 1) = k :=
      val_congr (fun i a b => by rw [h1_at i]; simp [show i ≠ p by omega])
    have hA1 : val σ1 Ab (w + 1) = val σ Ab (w + 1) :=
      val_congr (fun i a b => by rw [h1_at i]; simp [show i ≠ p by omega])
    have h2 := gcdWitnessCheckG_spec Nb Kb Ab (p + 1) w (p + (2 + evenCheckSize w)) (by omega)
      (by unfold Out; omega) (by unfold Out; omega) (by unfold Out; omega) hAN
      (by omega) (by omega) (by omega) (by omega)
      σ1
      (fun i a b => by
        rw [h1_at i]; simp only [show i ≠ p by omega, ↓reduceIte]
        exact hz i (by omega) (by unfold evenOrGcdSize eogOffGcd; omega))
      (by rw [hN1]; exact hN2) (by rw [hN1]; exact hNw) (by rw [hN1, hA1]; exact ha)
    rw [h2, hN1, hK1, hA1]
    funext i
    by_cases hi1 : i = p + 1
    · subst hi1
      simp only [↓reduceIte, h1_at (p + 1), show p + 1 ≠ p by omega]
      have hz1 := hz (p + 1) (by omega) (by unfold evenOrGcdSize eogOffGcd; omega)
      rw [hz1, Bool.false_xor]
    · simp only [hi1, ↓reduceIte, h1_at i]
      by_cases hi0 : i = p
      · rw [hi0]
        have hz0 := hz p (by omega) (by unfold evenOrGcdSize eogOffGcd; omega)
        simp [hz0]
      · simp [hi0]
  -- Step 2: apply `orAccumG` and uncompute `evenOrGcdFwd.reverse`
  unfold evenOrGcdWitnessG
  rw [run_append, run_append]
  set σ1 := run (evenOrGcdFwd Nb Kb Ab w p) σ
  have hor := orAccumG_spec (p + eogOffF1 w) (p + eogOffF2 w) out
    (by unfold eogOffF1 eogOffF2; omega) (by unfold eogOffF1; omega) (by unfold eogOffF2; omega) σ1
  rw [hor]
  have hf1 : σ1 (p + eogOffF1 w) = decide (4 ≤ N ∧ N % 2 = 0 ∧ 2 ≤ k) := by
    have := congrFun hfwd_eq p
    simpa [σ1, eogOffF1, show p ≠ p + 1 by omega] using this
  have hf2 : σ1 (p + eogOffF2 w) = decide (2 ≤ g ∧ g ≤ k ∧ g < N ∧ N % g = 0) := by
    have := congrFun hfwd_eq (p + 1)
    simpa [σ1, eogOffF2] using this
  have hout1 : σ1 out = σ out := by
    have := congrFun hfwd_eq out
    simpa [σ1, show out ≠ p + 1 by omega, show out ≠ p by omega] using this
  rw [hf1, hf2, hout1]
  have htouch : Touch (fun i => i ≠ out) (evenOrGcdFwd Nb Kb Ab w p).reverse := by
    unfold gcdWitnessSize gwOffDiv at houtP'
    refine touch_reverse (touch_append ?_ ?_)
    · exact touch_mono (fun i hi => by
        unfold eogOffF1 eogOffEven at hi
        rcases hi with h | h | h | h <;> omega)
        (evenFactorCheckG_touch Nb Kb (p + eogOffF1 w) w (p + eogOffEven w) hw)
    · -- `gcdWitnessCheckG` does not touch `out`
      unfold gcdWitnessCheckG eogOffF2 eogOffGcd
      refine touch_append (touch_append ?_ ?_) (touch_reverse ?_)
      · exact touch_mono (fun i hi => by
          unfold gwOffGcd at hi
          rcases hi with h | h | h | h <;> omega)
          (gcdCleanG_touch Ab Nb (p + (2 + evenCheckSize w)) w
            (p + (2 + evenCheckSize w) + gwOffGcd w))
      · unfold divCheckG
        refine touch_append (touch_append ?_ ?_) (touch_reverse ?_)
        · exact touch_mono (fun i hi => by
            unfold gwOffDiv at hi
            rcases hi with h | h | h | h <;> omega)
            (divCheckFwd_touch Nb Kb (p + (2 + evenCheckSize w)) w
              (p + (2 + evenCheckSize w) + gwOffDiv w))
        · intro g hg; simp only [List.mem_singleton] at hg; subst hg
          simp only [AG.all]
          constructor
          · unfold gwOffDiv dcOffAnd dcOffFlags dcOffZ dcOffDiv dcOffG3 dcOffG2 dcOffG1 geqSize divSize; unfold divCheckSize dcOffAnd dcOffFlags dcOffZ dcOffDiv dcOffG3 dcOffG2 dcOffG1 geqSize divSize at houtP'; omega
          · omega
        · exact touch_mono (fun i hi => by
            unfold gwOffDiv at hi
            rcases hi with h | h | h | h <;> omega)
            (divCheckFwd_touch Nb Kb (p + (2 + evenCheckSize w)) w
              (p + (2 + evenCheckSize w) + gwOffDiv w))
      · exact touch_mono (fun i hi => by
          unfold gwOffGcd at hi
          rcases hi with h | h | h | h <;> omega)
          (gcdCleanG_touch Ab Nb (p + (2 + evenCheckSize w)) w
            (p + (2 + evenCheckSize w) + gwOffGcd w))
  have hwrites : WritesIn (fun i => i ≠ out) (evenOrGcdFwd Nb Kb Ab w p).reverse :=
    writes_of_touch htouch
  set σ2 : Asg := fun i =>
    if i = out then
      σ out ^^ (decide (4 ≤ N ∧ N % 2 = 0 ∧ 2 ≤ k) || decide (2 ≤ g ∧ g ≤ k ∧ g < N ∧ N % g = 0))
    else σ1 i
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

/-- **PROVED.** Soundness of `evenOrGcdWitnessG`: if the combined check outputs `true`,
    then `FactoringLang (pairBits N k)`. -/
theorem evenOrGcdWitnessG_sound (N k a : Nat)
    (h : (decide (4 ≤ N ∧ N % 2 = 0 ∧ 2 ≤ k) ||
          decide (2 ≤ Nat.gcd N a ∧ Nat.gcd N a ≤ k ∧ Nat.gcd N a < N ∧
                  N % Nat.gcd N a = 0)) = true) :
    FactoringLang (pairBits N k) := by
  simp only [Bool.or_eq_true] at h
  rcases h with h1 | h2
  · exact evenFactorCheckG_sound N k h1
  · exact gcdWitnessCheckG_sound N k a h2

end CFAG
end Stage4
end PvsBQP
