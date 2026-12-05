import Stage4Pow

/-!
# Stage 4, in-circuit inverse, part 1: comparison/subtraction and long division

`geqG`: flag `[B ≤ A]` and difference `A - B` (one adder with carry-in 1 on `¬B`).
`divG`: restoring long division over registers: quotient `X / D` and remainder `X mod D`,
both read from registers (`D > 0`).
-/

namespace PvsBQP
namespace Stage4
namespace Arith

open Kitaev

/-! ### Comparison and subtraction -/

def geqG (A B n p : Nat) : List AG :=
  (copyG B p n ++ notG p n) ++ [AG.x (p + n)] ++ addG A p (p + n) (p + 2 * n + 1) n

def geqSize (n : Nat) : Nat := 3 * n + 1

theorem geqG_writes (A B n p : Nat) :
    WritesIn (fun i => p ≤ i ∧ i < p + geqSize n) (geqG A B n p) := by
  unfold geqG geqSize
  refine writes_append (writes_append (writes_append ?_ ?_) ?_) ?_
  · exact writes_mono (fun i h => by omega) (copyG_writes _ _ _)
  · exact writes_mono (fun i h => by omega) (writes_of_touch (notG_touch _ _))
  · intro g hg; simp at hg; subst hg; simp only [AG.tgt]; omega
  · exact writes_mono (fun i h => by omega) (addG_writes _ _ _ _ _)

theorem geqG_touch (A B n p : Nat) :
    Touch (fun i => (p ≤ i ∧ i < p + geqSize n) ∨ (A ≤ i ∧ i < A + n) ∨ (B ≤ i ∧ i < B + n))
      (geqG A B n p) := by
  unfold geqG geqSize
  refine touch_append (touch_append (touch_append ?_ ?_) ?_) ?_
  · exact touch_mono (fun i h => by omega) (copyG_touch _ _ _)
  · exact touch_mono (fun i h => by omega) (notG_touch _ _)
  · intro g hg; simp at hg; subst hg; simp only [AG.all]; omega
  · exact touch_mono (fun i h => by omega) (addG_touch _ _ _ _ _)

theorem geqG_valid (A B n p : Nat) (hA : Out A n p (geqSize n)) (hB : Out B n p (geqSize n)) :
    Valid (geqG A B n p) := by
  unfold geqG
  unfold Out geqSize at *
  refine valid_append (valid_append (valid_append ?_ (notG_valid _ _)) ?_) ?_
  · exact copyG_valid _ _ _ (by omega)
  · intro g hg; simp at hg; subst hg; trivial
  · exact addG_valid _ _ _ _ _ (by unfold DisjAdd; omega)

/-- **Comparison / subtraction (proved).**  Flag wire `p + 2n` becomes `[B ≤ A]`; when
    `B ≤ A` the register at `p + 2n + 1` holds `A - B`. -/
theorem geq_spec (A B n p : Nat) (σ : Asg) (hA : Out A n p (geqSize n)) (hB : Out B n p (geqSize n))
    (hz : ∀ i, p ≤ i → i < p + geqSize n → σ i = false) :
    (∀ i, ¬ (p ≤ i ∧ i < p + geqSize n) → run (geqG A B n p) σ i = σ i) ∧
    run (geqG A B n p) σ (p + 2 * n) = decide (val σ B n ≤ val σ A n) ∧
    (val σ B n ≤ val σ A n → val (run (geqG A B n p) σ) (p + 2 * n + 1) n = val σ A n - val σ B n) := by
  refine ⟨fun i hi => run_frame (geqG_writes _ _ _ _) σ hi, ?_⟩
  unfold Out geqSize at *
  unfold geqG
  rw [run_append _ (addG A p (p + n) (p + 2 * n + 1) n),
    run_append (copyG B p n ++ notG p n) [AG.x (p + n)]]
  have s1 : ∀ i, run (copyG B p n ++ notG p n) σ i =
      if p ≤ i ∧ i < p + n then !σ (B + (i - p)) else σ i := by
    intro i
    rw [run_append, notG_spec, copyG_spec B p n (by omega)]
    by_cases h : p ≤ i ∧ i < p + n
    · rw [ite_t h, ite_t h, ite_t h, hz i h.1 (by omega)]; simp
    · rw [ite_f h, ite_f h, ite_f h]
  generalize hσ1 : run (copyG B p n ++ notG p n) σ = σ1 at s1
  have s2 : ∀ i, run [AG.x (p + n)] σ1 i = if i = p + n then !σ1 i else σ1 i := fun i => rfl
  generalize hσ2 : run [AG.x (p + n)] σ1 = σ2 at s2
  have vB : val σ2 p n = 2 ^ n - 1 - val σ B n := by
    apply val_not; intro i hi
    rw [s2, ite_f (by omega), s1, ite_t (by omega), Nat.add_sub_cancel_left]
  have vA : val σ2 A n = val σ A n := val_congr (fun i a b => by
    rw [s2, ite_f (by omega), s1, ite_f (by omega)])
  have cin : σ2 (p + n) = true := by
    rw [s2, ite_t rfl, s1, ite_f (by omega), hz _ (by omega) (by omega)]; rfl
  have h := addG_val A p (p + n) (p + 2 * n + 1) n (by unfold DisjAdd; omega) σ2
    (fun i a b => by rw [s2, ite_f (by omega), s1, ite_f (by omega)]; exact hz i (by omega) (by omega))
    (fun i a b => by rw [s2, ite_f (by omega), s1, ite_f (by omega)]; exact hz i (by omega) (by omega))
  rw [vB, vA, cin, show p + n + n = p + 2 * n by omega] at h
  have lA := val_lt σ A n
  have lB := val_lt σ B n
  have lS := val_lt (run (addG A p (p + n) (p + 2 * n + 1) n) σ2) (p + 2 * n + 1) n
  have lc := toNat_le_one (run (addG A p (p + n) (p + 2 * n + 1) n) σ2 (p + 2 * n))
  have hp : 0 < 2 ^ n := Nat.two_pow_pos n
  simp only [Bool.toNat_true] at h
  refine ⟨?_, fun hle => ?_⟩
  · cases hc : run (addG A p (p + n) (p + 2 * n + 1) n) σ2 (p + 2 * n) <;> rw [hc] at h <;>
      simp only [Bool.toNat_false, Bool.toNat_true] at h
    · symm; apply decide_eq_false; intro hle
      have : 2 ^ n * 0 = 0 := Nat.mul_zero _
      omega
    · symm; apply decide_eq_true
      have : 2 ^ n * 1 = 2 ^ n := Nat.mul_one _
      omega
  · cases hc : run (addG A p (p + n) (p + 2 * n + 1) n) σ2 (p + 2 * n) <;> rw [hc] at h <;>
      simp only [Bool.toNat_false, Bool.toNat_true] at h
    · have : 2 ^ n * 0 = 0 := Nat.mul_zero _
      omega
    · have : 2 ^ n * 1 = 2 ^ n := Nat.mul_one _
      omega

/-! ### Select into a zero register, as values -/

theorem selG_val (z u t r n : Nat) (hu : u + n ≤ r ∨ r + n ≤ u) (ht : t + n ≤ r ∨ r + n ≤ t)
    (hz : z < r ∨ r + n ≤ z) (hzt : z < t ∨ t + n ≤ z) (σ : Asg)
    (h0 : ∀ i, r ≤ i → i < r + n → σ i = false) :
    val (run (selG z u t r n) σ) r n = if σ z then val σ u n else val σ t n := by
  cases hq : σ z
  · rw [ite_f (by simp)]
    apply val_of_bits; intro i hi
    rw [selG_spec z u t r n hu ht hz hzt, ite_t (by omega), hq, h0 _ (by omega) (by omega),
      Nat.add_sub_cancel_left]; simp
  · rw [ite_t rfl]
    apply val_of_bits; intro i hi
    rw [selG_spec z u t r n hu ht hz hzt, ite_t (by omega), hq, h0 _ (by omega) (by omega),
      Nat.add_sub_cancel_left]; simp

/-! ### One step of restoring division -/

/-- `T = 2R + b` at `p`; `geq(T, D)` at `p + n` (flag `p + 3n`, difference `p + 3n + 1`);
    new remainder `NR = flag ? T - D : T` at `p + 4n + 1`.  `n = w + 1`. -/
def divStepG (Xbit Rb Db w p : Nat) : List AG :=
  [AG.cx Xbit p] ++ copyG Rb (p + 1) w ++ geqG p Db (w + 1) (p + (w + 1)) ++
    selG (p + 3 * (w + 1)) (p + 3 * (w + 1) + 1) p (p + 4 * (w + 1) + 1) (w + 1)

def divStepSize (w : Nat) : Nat := 5 * (w + 1) + 1

theorem divStepG_writes (Xbit Rb Db w p : Nat) :
    WritesIn (fun i => p ≤ i ∧ i < p + divStepSize w) (divStepG Xbit Rb Db w p) := by
  unfold divStepG divStepSize
  refine writes_append (writes_append (writes_append ?_ ?_) ?_) ?_
  · intro g hg; simp at hg; subst hg; simp only [AG.tgt]; omega
  · exact writes_mono (fun i h => by omega) (copyG_writes _ _ _)
  · exact writes_mono (fun i h => by unfold geqSize at h; omega) (geqG_writes _ _ _ _)
  · exact writes_mono (fun i h => by omega) (selG_writes _ _ _ _ _)

theorem divStepG_touch (Xbit Rb Db w p : Nat) :
    Touch (fun i => (p ≤ i ∧ i < p + divStepSize w) ∨ i = Xbit ∨ (Rb ≤ i ∧ i < Rb + (w + 1)) ∨
      (Db ≤ i ∧ i < Db + (w + 1))) (divStepG Xbit Rb Db w p) := by
  unfold divStepG divStepSize
  refine touch_append (touch_append (touch_append ?_ ?_) ?_) ?_
  · intro g hg; simp at hg; subst hg
    exact ⟨Or.inr (Or.inl rfl), Or.inl ⟨Nat.le_refl _, by omega⟩⟩
  · exact touch_mono (fun i h => by omega) (copyG_touch _ _ _)
  · exact touch_mono (fun i h => by unfold geqSize at h; omega) (geqG_touch _ _ _ _)
  · exact touch_mono (fun i h => by omega) (selG_touch _ _ _ _ _)

theorem divStepG_valid (Xbit Rb Db w p : Nat) (hX : Xbit < p ∨ p + divStepSize w ≤ Xbit)
    (hR : Out Rb (w + 1) p (divStepSize w)) (hD : Out Db (w + 1) p (divStepSize w)) :
    Valid (divStepG Xbit Rb Db w p) := by
  unfold divStepG
  unfold Out divStepSize at *
  refine valid_append (valid_append (valid_append ?_ ?_) ?_) ?_
  · intro g hg; simp at hg; subst hg; show Xbit ≠ p; omega
  · exact copyG_valid _ _ _ (by omega)
  · exact geqG_valid _ _ _ _ (by unfold Out geqSize; omega) (by unfold Out geqSize; omega)
  · exact selG_valid _ _ _ _ _ (by omega) (by omega) (by omega)

theorem two_mod_step (T D : Nat) (hT : T < 2 * D) :
    (if D ≤ T then T - D else T) = T % D := by
  by_cases h : D ≤ T
  · rw [ite_t h, Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
  · rw [ite_f h, Nat.mod_eq_of_lt (by omega)]

/-- **Division step (proved).**  `R < D ≤ 2^w`, `D > 0`, `b` the dividend bit: flag
    `= [D ≤ 2R + b]`, new remainder `= (2R + b) mod D`. -/
theorem divStep_spec (Xbit Rb Db w p : Nat) (σ : Asg)
    (hR : Out Rb (w + 1) p (divStepSize w)) (hD : Out Db (w + 1) p (divStepSize w))
    (hz : ∀ i, p ≤ i → i < p + divStepSize w → σ i = false)
    (hDw : val σ Db (w + 1) ≤ 2 ^ w)
    (hRD : val σ Rb (w + 1) < val σ Db (w + 1)) :
    (∀ i, ¬ (p ≤ i ∧ i < p + divStepSize w) → run (divStepG Xbit Rb Db w p) σ i = σ i) ∧
    run (divStepG Xbit Rb Db w p) σ (p + 3 * (w + 1)) =
      decide (val σ Db (w + 1) ≤ 2 * val σ Rb (w + 1) + (σ Xbit).toNat) ∧
    val (run (divStepG Xbit Rb Db w p) σ) (p + 4 * (w + 1) + 1) (w + 1) =
      (2 * val σ Rb (w + 1) + (σ Xbit).toNat) % val σ Db (w + 1) := by
  refine ⟨fun i hi => run_frame (divStepG_writes _ _ _ _ _) σ hi, ?_⟩
  unfold Out divStepSize at *
  unfold divStepG
  rw [run_append _ (selG _ _ _ _ _), run_append _ (geqG _ _ _ _), run_append [AG.cx Xbit p]]
  have s1 : ∀ i, run [AG.cx Xbit p] σ i = if i = p then (σ i ^^ σ Xbit) else σ i := fun i => rfl
  generalize hσ1 : run [AG.cx Xbit p] σ = σ1 at s1
  have s2 := copyG_spec Rb (p + 1) w (by omega) σ1
  generalize hσ2 : run (copyG Rb (p + 1) w) σ1 = σ2 at s2
  have hRw : val σ Rb w = val σ Rb (w + 1) := val_low _ _ _ (by omega)
  have vT : val σ2 p (w + 1) = 2 * val σ Rb (w + 1) + (σ Xbit).toNat := by
    show (σ2 p).toNat + 2 * val σ2 (p + 1) w = _
    have : val σ2 (p + 1) w = val σ Rb w := by
      apply val_of_bits; intro i hi
      rw [s2, ite_t (by omega), s1, ite_f (by omega), s1, ite_f (by omega),
        hz _ (by omega) (by omega), show p + 1 + i - (p + 1) = i by omega]; simp
    rw [this, hRw, s2, ite_f (by omega), s1, ite_t rfl, hz p (Nat.le_refl _) (by omega)]
    simp; omega
  have fr12 : ∀ i, ¬ (p ≤ i ∧ i < p + (w + 1)) → σ2 i = σ i := fun i h => by
    rw [s2, ite_f (by omega), s1, ite_f (by omega)]
  have vD2 : val σ2 Db (w + 1) = val σ Db (w + 1) := val_congr (fun i a b => fr12 i (by omega))
  obtain ⟨fr3, fl3, df3⟩ := geq_spec p Db (w + 1) (p + (w + 1)) σ2 (by unfold Out geqSize; omega)
    (by unfold Out geqSize; omega)
    (fun i a b => by unfold geqSize at b; rw [fr12 i (by omega)]; exact hz i (by omega) (by omega))
  rw [vT, vD2] at fl3 df3
  rw [show p + (w + 1) + 2 * (w + 1) = p + 3 * (w + 1) by omega] at fl3
  rw [show p + (w + 1) + 2 * (w + 1) + 1 = p + 3 * (w + 1) + 1 by omega] at df3
  generalize hσ3 : run (geqG p Db (w + 1) (p + (w + 1))) σ2 = σ3 at fr3 fl3 df3
  have vT3 : val σ3 p (w + 1) = 2 * val σ Rb (w + 1) + (σ Xbit).toNat := by
    rw [← vT]; exact val_congr (fun i a b => fr3 i (by unfold geqSize; omega))
  have hb1 := toNat_le_one (σ Xbit)
  have hsel := selG_spec (p + 3 * (w + 1)) (p + 3 * (w + 1) + 1) p (p + 4 * (w + 1) + 1) (w + 1)
    (by omega) (by omega) (by omega) (by omega)
  refine ⟨by rw [hsel, ite_f (by omega), fl3], ?_⟩
  rw [selG_val _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) σ3
    (fun i a b => by rw [fr3 i (by unfold geqSize; omega), fr12 i (by omega)]; exact hz i (by omega) (by omega)),
    fl3, ← two_mod_step _ _ (by omega)]
  by_cases h : val σ Db (w + 1) ≤ 2 * val σ Rb (w + 1) + (σ Xbit).toNat
  · rw [decide_eq_true h, ite_t rfl, ite_t h, df3 h]
  · rw [decide_eq_false h, ite_f (by simp), ite_f h, vT3]

/-! ### Arithmetic of one long-division step -/

theorem div_step_arith (D R b X P : Nat) (hD : 0 < D) (hX : X < P) :
    R * (2 * P) + (X + P * b) = D * ((2 * R + b) / D * P) + ((2 * R + b) % D * P + X) ∧
    (2 * R + b) % D * P + X < D * P := by
  have e1 := (Nat.div_add_mod (2 * R + b) D).symm
  have e2 : (2 * R + b) * P = D * ((2 * R + b) / D * P) + (2 * R + b) % D * P := by
    conv => lhs; rw [e1]
    rw [Nat.add_mul, Nat.mul_assoc]
  have e3 : (2 * R + b) * P = R * (2 * P) + P * b := by
    rw [Nat.add_mul, Nat.mul_comm b P, Nat.mul_comm 2 R, Nat.mul_assoc]
  have hr := Nat.mod_lt (2 * R + b) hD
  have e4 : ((2 * R + b) % D + 1) * P ≤ D * P := Nat.mul_le_mul_right _ hr
  rw [Nat.add_mul, Nat.one_mul] at e4
  constructor <;> omega

theorem natBit_add_high (W f m t : Nat) (ht : t < m) : natBit (W + f * 2 ^ m) t = natBit W t := by
  unfold natBit
  obtain ⟨k, rfl⟩ : ∃ k, m = t + (k + 1) := ⟨m - t - 1, by omega⟩
  have e : W + f * 2 ^ (t + (k + 1)) = W + 2 ^ t * (2 * (f * 2 ^ k)) := by
    rw [Nat.pow_add, Nat.pow_succ]
    simp only [Nat.mul_comm, Nat.mul_left_comm]
  rw [e, Nat.add_mul_div_left _ _ (Nat.two_pow_pos t), Nat.add_mul_mod_self_left]

theorem natBit_top (W m : Nat) (f : Bool) (hW : W < 2 ^ m) : natBit (W + f.toNat * 2 ^ m) m = f := by
  unfold natBit
  rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos m), Nat.div_eq_of_lt hW, Nat.zero_add]
  cases f <;> rfl

/-! ### The division loop -/

def divLoopG (Xb Db Qb w : Nat) : Nat → Nat → Nat → List AG
  | 0, _, _ => []
  | m + 1, Rb, p => divStepG (Xb + m) Rb Db w p ++ [AG.cx (p + 3 * (w + 1)) (Qb + m)] ++
      divLoopG Xb Db Qb w m (p + 4 * (w + 1) + 1) (p + divStepSize w)

def divRem (w : Nat) : Nat → Nat → Nat → Nat
  | 0, Rb, _ => Rb
  | m + 1, _, p => divRem w m (p + 4 * (w + 1) + 1) (p + divStepSize w)

theorem succ_mul_eq (m S : Nat) : (m + 1) * S = m * S + S := by rw [Nat.add_mul, Nat.one_mul]

theorem divRem_loc (w : Nat) : ∀ (m Rb p : Nat), divRem w m Rb p = Rb ∨
    (p ≤ divRem w m Rb p ∧ divRem w m Rb p + (w + 1) ≤ p + m * divStepSize w)
  | 0, _, _ => Or.inl rfl
  | m + 1, Rb, p => by
    right
    show p ≤ divRem w m (p + 4 * (w + 1) + 1) (p + divStepSize w) ∧
      divRem w m (p + 4 * (w + 1) + 1) (p + divStepSize w) + (w + 1) ≤ p + (m + 1) * divStepSize w
    rw [succ_mul_eq m (divStepSize w)]
    have : divStepSize w = 5 * (w + 1) + 1 := rfl
    rcases divRem_loc w m (p + 4 * (w + 1) + 1) (p + divStepSize w) with h | h
    · rw [h]; omega
    · omega

theorem divLoopG_writes (Xb Db Qb w : Nat) : ∀ (m Rb p : Nat),
    WritesIn (fun i => (p ≤ i ∧ i < p + m * divStepSize w) ∨ (Qb ≤ i ∧ i < Qb + m))
      (divLoopG Xb Db Qb w m Rb p)
  | 0, _, _ => fun g hg => by simp [divLoopG] at hg
  | m + 1, Rb, p => by
    rw [succ_mul_eq m (divStepSize w)]
    have : divStepSize w = 5 * (w + 1) + 1 := rfl
    refine writes_append (writes_append ?_ ?_) ?_
    · exact writes_mono (fun i h => by omega) (divStepG_writes _ _ _ _ _)
    · intro g hg; simp at hg; subst hg; simp only [AG.tgt]; omega
    · exact writes_mono (fun i h => by omega) (divLoopG_writes Xb Db Qb w m _ _)

theorem divLoopG_touch (Xb Db Qb w : Nat) : ∀ (m Rb p : Nat),
    Touch (fun i => (p ≤ i ∧ i < p + m * divStepSize w) ∨ (Qb ≤ i ∧ i < Qb + m) ∨
      (Xb ≤ i ∧ i < Xb + m) ∨ (Db ≤ i ∧ i < Db + (w + 1)) ∨ (Rb ≤ i ∧ i < Rb + (w + 1)))
      (divLoopG Xb Db Qb w m Rb p)
  | 0, _, _ => fun g hg => by simp [divLoopG] at hg
  | m + 1, Rb, p => by
    rw [succ_mul_eq m (divStepSize w)]
    have : divStepSize w = 5 * (w + 1) + 1 := rfl
    refine touch_append (touch_append ?_ ?_) ?_
    · exact touch_mono (fun i h => by omega) (divStepG_touch _ _ _ _ _)
    · intro g hg; simp at hg; subst hg; simp only [AG.all]; omega
    · exact touch_mono (fun i h => by omega) (divLoopG_touch Xb Db Qb w m _ _)

theorem divLoopG_valid (Xb Db Qb w : Nat) : ∀ (m Rb p : Nat),
    Out Xb m p (m * divStepSize w) → Out Db (w + 1) p (m * divStepSize w) →
    Out Rb (w + 1) p (m * divStepSize w) → Out Qb m p (m * divStepSize w) →
    Valid (divLoopG Xb Db Qb w m Rb p)
  | 0, _, _, _, _, _, _ => fun g hg => by simp [divLoopG] at hg
  | m + 1, Rb, p, hX, hD, hR, hQ => by
    rw [succ_mul_eq m (divStepSize w)] at hX hD hR hQ
    unfold Out at hX hD hR hQ
    have : divStepSize w = 5 * (w + 1) + 1 := rfl
    refine valid_append (valid_append ?_ ?_) ?_
    · exact divStepG_valid _ _ _ _ _ (by omega) (by unfold Out; omega) (by unfold Out; omega)
    · intro g hg; simp at hg; subst hg; show _ ≠ _; omega
    · exact divLoopG_valid Xb Db Qb w m _ _ (by unfold Out; omega) (by unfold Out; omega)
        (by unfold Out; omega) (by unfold Out; omega)

/-- **Long division loop (proved).**  Remainder register value `R < D`, dividend bits
    `[Xb, Xb + m)` with value `X`: afterwards the remainder register holds `(R·2^m + X) mod D`
    and quotient bit `t` has been XORed with bit `t` of `(R·2^m + X) / D`. -/
theorem divLoop_spec (Xb Db Qb w : Nat) : ∀ (m Rb p : Nat) (σ : Asg),
    Out Xb m p (m * divStepSize w) → Out Db (w + 1) p (m * divStepSize w) →
    Out Rb (w + 1) p (m * divStepSize w) → Out Qb m p (m * divStepSize w) →
    (Qb + m ≤ Xb ∨ Xb + m ≤ Qb) → (Qb + m ≤ Db ∨ Db + (w + 1) ≤ Qb) →
    (Qb + m ≤ Rb ∨ Rb + (w + 1) ≤ Qb) →
    (∀ i, p ≤ i → i < p + m * divStepSize w → σ i = false) →
    0 < val σ Db (w + 1) → val σ Db (w + 1) ≤ 2 ^ w → val σ Rb (w + 1) < val σ Db (w + 1) →
    (∀ i, ¬ (p ≤ i ∧ i < p + m * divStepSize w) → ¬ (Qb ≤ i ∧ i < Qb + m) →
      run (divLoopG Xb Db Qb w m Rb p) σ i = σ i) ∧
    val (run (divLoopG Xb Db Qb w m Rb p) σ) (divRem w m Rb p) (w + 1) =
      (val σ Rb (w + 1) * 2 ^ m + val σ Xb m) % val σ Db (w + 1) ∧
    ∀ t, t < m → run (divLoopG Xb Db Qb w m Rb p) σ (Qb + t) =
      (σ (Qb + t) ^^ natBit ((val σ Rb (w + 1) * 2 ^ m + val σ Xb m) / val σ Db (w + 1)) t)
  | 0, Rb, p, σ, _, _, _, _, _, _, _, _, _, _, hRD => by
    refine ⟨fun i _ _ => rfl, ?_, fun t ht => absurd ht (Nat.not_lt_zero _)⟩
    show val σ Rb (w + 1) = _
    simp only [Nat.pow_zero, Nat.mul_one, val, Nat.add_zero]
    exact (Nat.mod_eq_of_lt hRD).symm
  | m + 1, Rb, p, σ, hX, hD, hR, hQ, hQX, hQD, hQR, hz, hD0, hDw, hRD => by
    rw [succ_mul_eq m (divStepSize w)] at hX hD hR hQ hz
    unfold Out at hX hD hR hQ
    have hS : divStepSize w = 5 * (w + 1) + 1 := rfl
    have unf : divLoopG Xb Db Qb w (m + 1) Rb p = divStepG (Xb + m) Rb Db w p ++
      [AG.cx (p + 3 * (w + 1)) (Qb + m)] ++
      divLoopG Xb Db Qb w m (p + 4 * (w + 1) + 1) (p + divStepSize w) := rfl
    have unr : divRem w (m + 1) Rb p = divRem w m (p + 4 * (w + 1) + 1) (p + divStepSize w) := rfl
    rw [unf, unr, run_append, run_append]
    obtain ⟨fr1, fl1, vr1⟩ := divStep_spec (Xb + m) Rb Db w p σ (by unfold Out; omega)
      (by unfold Out; omega) (fun i a b => hz i a (by omega)) hDw hRD
    generalize hσ1 : run (divStepG (Xb + m) Rb Db w p) σ = σ1 at fr1 fl1 vr1
    have s2 : ∀ i, run [AG.cx (p + 3 * (w + 1)) (Qb + m)] σ1 i =
        if i = Qb + m then (σ1 i ^^ σ1 (p + 3 * (w + 1))) else σ1 i := fun i => rfl
    generalize hσ2 : run [AG.cx (p + 3 * (w + 1)) (Qb + m)] σ1 = σ2 at s2
    have fr2 : ∀ i, ¬ (p ≤ i ∧ i < p + divStepSize w) → i ≠ Qb + m → σ2 i = σ i :=
      fun i h1 h2 => by rw [s2, ite_f h2, fr1 i h1]
    have vD2 : val σ2 Db (w + 1) = val σ Db (w + 1) := val_congr (fun i a b => fr2 i (by omega) (by omega))
    have vX2 : val σ2 Xb m = val σ Xb m := val_congr (fun i a b => fr2 i (by omega) (by omega))
    have vR2 : val σ2 (p + 4 * (w + 1) + 1) (w + 1) =
        (2 * val σ Rb (w + 1) + (σ (Xb + m)).toNat) % val σ Db (w + 1) := by
      rw [← vr1]; exact val_congr (fun i a b => by rw [s2, ite_f (by omega)])
    obtain ⟨fr3, vr3, q3⟩ := divLoop_spec Xb Db Qb w m (p + 4 * (w + 1) + 1) (p + divStepSize w) σ2
      (by unfold Out; omega) (by unfold Out; omega) (by unfold Out; omega) (by unfold Out; omega)
      (by omega) (by omega) (by omega)
      (fun i a b => by rw [fr2 i (by omega) (by omega)]; exact hz i (by omega) (by omega))
      (by rw [vD2]; exact hD0) (by rw [vD2]; exact hDw)
      (by rw [vR2, vD2]; exact Nat.mod_lt _ hD0)
    rw [vR2, vD2, vX2] at vr3 q3
    have hb := toNat_le_one (σ (Xb + m))
    obtain ⟨ar1, ar2⟩ := div_step_arith (val σ Db (w + 1)) (val σ Rb (w + 1)) (σ (Xb + m)).toNat
      (val σ Xb m) (2 ^ m) hD0 (val_lt σ Xb m)
    have hV : val σ Rb (w + 1) * 2 ^ (m + 1) + val σ Xb (m + 1) =
        ((2 * val σ Rb (w + 1) + (σ (Xb + m)).toNat) % val σ Db (w + 1) * 2 ^ m + val σ Xb m) +
          val σ Db (w + 1) * ((2 * val σ Rb (w + 1) + (σ (Xb + m)).toNat) / val σ Db (w + 1) * 2 ^ m) := by
      rw [val_top σ Xb m, Nat.pow_succ, Nat.mul_comm (2 ^ m) 2]; omega
    have hdiv : (2 * val σ Rb (w + 1) + (σ (Xb + m)).toNat) / val σ Db (w + 1) =
        (decide (val σ Db (w + 1) ≤ 2 * val σ Rb (w + 1) + (σ (Xb + m)).toNat)).toNat := by
      by_cases h : val σ Db (w + 1) ≤ 2 * val σ Rb (w + 1) + (σ (Xb + m)).toNat
      · rw [decide_eq_true h, Nat.div_eq_sub_div hD0 h, Nat.div_eq_of_lt (by omega)]; rfl
      · rw [decide_eq_false h, Nat.div_eq_of_lt (by omega)]; rfl
    have hW : ((2 * val σ Rb (w + 1) + (σ (Xb + m)).toNat) % val σ Db (w + 1) * 2 ^ m + val σ Xb m) /
        val σ Db (w + 1) < 2 ^ m := (Nat.div_lt_iff_lt_mul hD0).mpr (by rw [Nat.mul_comm (2 ^ m) (val σ Db (w + 1))]; exact ar2)
    have eS := succ_mul_eq m (divStepSize w)
    refine ⟨fun i h1 h2 => ?_, ?_, fun t ht => ?_⟩
    · rw [fr3 i (by omega) (by omega), fr2 i (by omega) (by omega)]
    · rw [vr3, hV, Nat.add_mul_mod_self_left]
    · rw [hV, Nat.add_mul_div_left _ _ hD0, hdiv]
      by_cases htm : t < m
      · rw [q3 t htm, s2, ite_f (by omega), fr1 _ (by omega), natBit_add_high _ _ _ _ htm]
      · have e : t = m := by omega
        subst e
        rw [fr3 _ (by omega) (by omega), s2, ite_t rfl, fl1, fr1 _ (by omega), natBit_top _ _ _ hW]

/-! ### Division with its own zeroed remainder and quotient registers -/

/-- Region: zero remainder register `[p, p+n)`, quotient `[p+n, p+n+m)`, then the loop. -/
def divG (Xb Db w m p : Nat) : List AG := divLoopG Xb Db (p + (w + 1)) w m p (p + (w + 1) + m)

def divSize (w m : Nat) : Nat := (w + 1) + m + m * divStepSize w
def divQ (w p : Nat) : Nat := p + (w + 1)
def divR (w m p : Nat) : Nat := divRem w m p (p + (w + 1) + m)

theorem divR_loc (w m p : Nat) : p ≤ divR w m p ∧ divR w m p + (w + 1) ≤ p + divSize w m := by
  unfold divR divSize
  rcases divRem_loc w m p (p + (w + 1) + m) with h | h <;> omega

theorem divG_writes (Xb Db w m p : Nat) :
    WritesIn (fun i => p ≤ i ∧ i < p + divSize w m) (divG Xb Db w m p) :=
  writes_mono (fun i h => by unfold divSize; omega) (divLoopG_writes _ _ _ _ _ _ _)

theorem divG_touch (Xb Db w m p : Nat) :
    Touch (fun i => (p ≤ i ∧ i < p + divSize w m) ∨ (Xb ≤ i ∧ i < Xb + m) ∨
      (Db ≤ i ∧ i < Db + (w + 1))) (divG Xb Db w m p) :=
  touch_mono (fun i h => by unfold divSize; omega) (divLoopG_touch _ _ _ _ _ _ _)

theorem divG_valid (Xb Db w m p : Nat) (hX : Out Xb m p (divSize w m)) (hD : Out Db (w + 1) p (divSize w m)) :
    Valid (divG Xb Db w m p) := by
  unfold Out divSize at *
  exact divLoopG_valid _ _ _ _ _ _ _ (by unfold Out; omega) (by unfold Out; omega)
    (by unfold Out; omega) (by unfold Out; omega)

/-- **Long division (proved).**  Dividend `X` (`m` bits) and divisor `0 < D ≤ 2^w` read from
    registers: quotient register holds `X / D`, remainder register holds `X mod D`. -/
theorem div_spec (Xb Db w m p : Nat) (σ : Asg) (hX : Out Xb m p (divSize w m))
    (hD : Out Db (w + 1) p (divSize w m)) (hz : ∀ i, p ≤ i → i < p + divSize w m → σ i = false)
    (hD0 : 0 < val σ Db (w + 1)) (hDw : val σ Db (w + 1) ≤ 2 ^ w) :
    (∀ i, ¬ (p ≤ i ∧ i < p + divSize w m) → run (divG Xb Db w m p) σ i = σ i) ∧
    val (run (divG Xb Db w m p) σ) (divR w m p) (w + 1) = val σ Xb m % val σ Db (w + 1) ∧
    val (run (divG Xb Db w m p) σ) (divQ w p) m = val σ Xb m / val σ Db (w + 1) := by
  refine ⟨fun i hi => run_frame (divG_writes _ _ _ _ _) σ hi, ?_⟩
  unfold Out divSize at *
  unfold divG divR
  have hR0 : val σ p (w + 1) = 0 := val_zero (fun i a b => hz i a (by omega))
  obtain ⟨_, hr, hq⟩ := divLoop_spec Xb Db (p + (w + 1)) w m p (p + (w + 1) + m) σ
    (by unfold Out; omega) (by unfold Out; omega) (by unfold Out; omega) (by unfold Out; omega)
    (by omega) (by omega) (by omega) (fun i a b => hz i (by omega) (by omega)) hD0 hDw
    (by rw [hR0]; exact hD0)
  rw [hR0, Nat.zero_mul, Nat.zero_add] at hr hq
  refine ⟨hr, ?_⟩
  unfold divQ
  rw [val_natBit m _ (val σ Xb m / val σ Db (w + 1)) _ (fun t ht => by
    rw [hq t ht, hz _ (by omega) (by omega)]; simp)]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (val_lt σ Xb m))

theorem length_divLoopG (Xb Db Qb w : Nat) : ∀ (m Rb p : Nat),
    (divLoopG Xb Db Qb w m Rb p).length = m * (11 * w + 15)
  | 0, _, _ => by simp [divLoopG]
  | m + 1, Rb, p => by
    simp only [divLoopG, divStepG, geqG, selG, List.length_append, length_copyG, length_notG,
      length_addG, length_ccopyG, List.length_cons, List.length_nil, length_divLoopG Xb Db Qb w m]
    have := succ_mul_eq m (11 * w + 15)
    omega

end Arith
end Stage4
end PvsBQP
