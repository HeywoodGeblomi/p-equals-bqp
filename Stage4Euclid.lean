import Stage4Div

/-!
# Stage 4, in-circuit inverse, part 2: the extended Euclid recurrence

Pure arithmetic first.  State `(r₀, r₁, u₀, u₁, par)`; one step (when `r₁ ≠ 0`) is
`(r₁, r₀ mod r₁, u₁, (u₀ + u₁·⌊r₀/r₁⌋) mod N, ¬par)`, and does nothing when `r₁ = 0`.
Started at `(N, a, 0, 1, true)`, after `2(w+1)` steps `r₁ = 0`, `r₀ = gcd = 1`, and the inverse
of `a` is `u₀` or `N - u₀` according to `par`.  The `u`'s are the absolute values of the
Bezout coefficients (they alternate in sign), kept reduced mod `N`.
-/

namespace PvsBQP
namespace Stage4
namespace Arith

open Kitaev

structure ES where
  r0 : Nat
  r1 : Nat
  u0 : Nat
  u1 : Nat
  par : Bool

def euStep (N : Nat) (s : ES) : ES :=
  if s.r1 = 0 then s else ⟨s.r1, s.r0 % s.r1, s.u1, (s.u0 + s.u1 * (s.r0 / s.r1)) % N, !s.par⟩

def euIter (N : Nat) : Nat → ES → ES
  | 0, s => s
  | t + 1, s => euIter N t (euStep N s)

def EInv (N a : Nat) (s : ES) : Prop :=
  s.u0 < N ∧ s.u1 < N ∧ Nat.gcd s.r0 s.r1 = 1 ∧ (s.r1 = 0 ∨ s.r1 < s.r0) ∧
  (s.par = true → s.u1 * a % N = s.r1 % N ∧ (s.u0 * a + s.r0) % N = 0) ∧
  (s.par = false → (s.u1 * a + s.r1) % N = 0 ∧ s.u0 * a % N = s.r0 % N)

theorem mod_congr_add_mul (N z c x y : Nat) (h : x % N = y % N) : (z + c * x) % N = (z + c * y) % N := by
  rw [Nat.add_mod, Nat.mul_mod, h, ← Nat.mul_mod, ← Nat.add_mod]

theorem einv_step (N a : Nat) (hN : 0 < N) (s : ES) (h : EInv N a s) : EInv N a (euStep N s) := by
  unfold euStep
  by_cases h0 : s.r1 = 0
  · rw [ite_t h0]; exact h
  rw [ite_f h0]
  obtain ⟨hu0, hu1, hg, _, hp, hn⟩ := h
  have hdm := Nat.div_add_mod s.r0 s.r1
  generalize s.r0 / s.r1 = q at hdm ⊢
  generalize hrem : s.r0 % s.r1 = r at hdm
  have hr : r < s.r1 := by rw [← hrem]; exact Nat.mod_lt _ (by omega)
  refine ⟨hu1, Nat.mod_lt _ hN, ?_, ?_, ?_, ?_⟩
  · show Nat.gcd s.r1 r = 1
    rw [← hrem, Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]; exact hg
  · show r = 0 ∨ r < s.r1
    exact Or.inr hr
  · intro hpar
    have hpf : s.par = false := by cases hq : s.par <;> simp_all
    obtain ⟨e1, e2⟩ := hn hpf
    refine ⟨?_, e1⟩
    show (s.u0 + s.u1 * q) % N * a % N = r % N
    -- u0·a + q·u1·a ≡ r0 + q·u1·a = r + q·(r1 + u1·a) ≡ r
    rw [Nat.mod_mul_mod, Nat.add_mul, Nat.add_mod, e2, ← Nat.add_mod, ← hdm,
      Nat.mul_assoc, Nat.mul_comm q a, ← Nat.mul_assoc]
    have : s.r1 * q + r + s.u1 * a * q = r + q * (s.u1 * a + s.r1) := by
      rw [Nat.mul_comm q, Nat.add_mul, Nat.mul_comm s.r1 q, Nat.mul_comm q s.r1]; omega
    rw [this, mod_congr_add_mul N r q (s.u1 * a + s.r1) 0 (by rw [e1, Nat.zero_mod]),
      Nat.mul_zero, Nat.add_zero]
  · intro hpar
    have hpt : s.par = true := by cases hq : s.par <;> simp_all
    obtain ⟨e1, e2⟩ := hp hpt
    refine ⟨?_, e1⟩
    show ((s.u0 + s.u1 * q) % N * a + r) % N = 0
    -- u0·a + q·u1·a + r ≡ u0·a + q·r1 + r = u0·a + r0 ≡ 0
    rw [Nat.add_mod, Nat.mod_mul_mod, ← Nat.add_mod, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm q a,
      ← Nat.mul_assoc]
    have : s.u0 * a + s.u1 * a * q + r = (s.u0 * a + r) + q * (s.u1 * a) := by
      rw [Nat.mul_comm q]; omega
    rw [this, mod_congr_add_mul N (s.u0 * a + r) q (s.u1 * a) s.r1 e1]
    have : s.u0 * a + r + q * s.r1 = s.u0 * a + s.r0 := by rw [← hdm, Nat.mul_comm q]; omega
    rw [this, e2]

theorem einv_iter (N a : Nat) (hN : 0 < N) : ∀ (t : Nat) (s : ES), EInv N a s → EInv N a (euIter N t s)
  | 0, _, h => h
  | t + 1, s, h => einv_iter N a hN t _ (einv_step N a hN s h)

theorem euIter_fix (N : Nat) : ∀ (t : Nat) (s : ES), s.r1 = 0 → euIter N t s = s
  | 0, _, _ => rfl
  | t + 1, s, h => by
    show euIter N t (euStep N s) = s
    have : euStep N s = s := by unfold euStep; rw [ite_t h]
    rw [this, euIter_fix N t s h]

theorem halving (r0 r1 : Nat) (h0 : 0 < r1) (h1 : r1 < r0) : 2 * (r0 % r1) < r0 := by
  by_cases h : 2 * r1 ≤ r0
  · have := Nat.mod_lt r0 h0; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

/-- **Termination.**  If `r₁ = 0 ∨ r₁ < r₀ < 2^b`, then `2b` steps reach `r₁ = 0`. -/
theorem euIter_done (N : Nat) : ∀ (b : Nat) (s : ES), (s.r1 = 0 ∨ s.r1 < s.r0) → s.r0 < 2 ^ b →
    (euIter N (2 * b) s).r1 = 0
  | 0, s, h, hb => by
    show s.r1 = 0
    rw [Nat.pow_zero] at hb; omega
  | b + 1, s, h, hb => by
    by_cases h0 : s.r1 = 0
    · rw [euIter_fix N _ s h0]; exact h0
    have e : 2 * (b + 1) = 2 * b + 1 + 1 := by omega
    rw [e]
    show (euIter N (2 * b) (euStep N (euStep N s))).r1 = 0
    have s1 : euStep N s = ⟨s.r1, s.r0 % s.r1, s.u1, (s.u0 + s.u1 * (s.r0 / s.r1)) % N, !s.par⟩ := by
      unfold euStep; rw [ite_f h0]
    rw [s1]
    by_cases h1 : s.r0 % s.r1 = 0
    · rw [euStep, ite_t h1, euIter_fix N _ _ h1]; exact h1
    · rw [euStep, ite_f h1]
      have hr0 : 0 < s.r1 := by omega
      have hlt : s.r1 < s.r0 := by omega
      apply euIter_done N b
      · show s.r1 % (s.r0 % s.r1) = 0 ∨ s.r1 % (s.r0 % s.r1) < s.r0 % s.r1
        exact Or.inr (Nat.mod_lt _ (by omega))
      · have := halving s.r0 s.r1 hr0 hlt
        rw [Nat.pow_succ] at hb
        show s.r0 % s.r1 < 2 ^ b
        omega

def euStart (N a : Nat) : ES := ⟨N, a, 0, 1, true⟩

/-- The output map `(u₀, par) ↦ par ? N - u₀ : u₀`. -/
def euOut (N : Nat) (s : ES) : Nat := if s.par then N - s.u0 else s.u0

/-- **Extended Euclid computes the inverse (proved).** -/
theorem eu_inverse (N a w : Nat) (hN : 2 ≤ N) (hNw : N ≤ 2 ^ w) (ha : a < N) (hg : Nat.gcd N a = 1) :
    euOut N (euIter N (2 * (w + 1)) (euStart N a)) < N ∧
    a * euOut N (euIter N (2 * (w + 1)) (euStart N a)) % N = 1 := by
  have h0 : EInv N a (euStart N a) := by
    refine ⟨by show 0 < N; omega, by show 1 < N; omega, hg, Or.inr ha, fun _ => ⟨?_, ?_⟩,
      fun h => absurd h (by simp [euStart])⟩
    · show 1 * a % N = a % N; rw [Nat.one_mul]
    · show (0 * a + N) % N = 0; simp
  have hd := euIter_done N (w + 1) (euStart N a) (Or.inr ha)
    (by show N < 2 ^ (w + 1); rw [Nat.pow_succ]; have := Nat.two_pow_pos w; omega)
  have hI := einv_iter N a (by omega) (2 * (w + 1)) _ h0
  generalize euIter N (2 * (w + 1)) (euStart N a) = s at hd hI
  obtain ⟨hu0, _, hg', _, hp, hn⟩ := hI
  rw [hd, Nat.gcd_zero_right] at hg'
  have h1 : 1 % N = 1 := Nat.mod_eq_of_lt (by omega)
  unfold euOut
  cases hpar : s.par
  · obtain ⟨_, e⟩ := hn hpar
    rw [hg', h1] at e
    refine ⟨by simp; exact hu0, by simp; rw [Nat.mul_comm]; exact e⟩
  · obtain ⟨_, e⟩ := hp hpar
    rw [hg'] at e
    have hu : 0 < s.u0 := by
      rcases Nat.eq_zero_or_pos s.u0 with h | h
      · rw [h, Nat.zero_mul, Nat.zero_add, h1] at e; exact absurd e (by decide)
      · exact h
    refine ⟨by simp; omega, ?_⟩
    rw [ite_t rfl]
    have key : a * (N - s.u0) + (s.u0 * a + 1) = N * a + 1 := by
      rw [Nat.mul_sub, Nat.mul_comm s.u0 a, Nat.mul_comm a N]
      have : a * s.u0 ≤ N * a := by rw [Nat.mul_comm N a]; exact Nat.mul_le_mul_left _ (by omega)
      omega
    have := congrArg (· % N) key
    rw [Nat.add_mod, e, Nat.add_zero, Nat.mod_mod, Nat.add_comm, Nat.add_mul_mod_self_left, h1] at this
    exact this

/-! ### One extended-Euclid step as a circuit

Inputs (read-only, `n = w + 1` bits each): `R0b, R1b, U0b, U1b`, parity wire `Pw`, modulus `Nr`.
Region at `p`: constant `1` at `p`; `geq(R1, 1)` at `p + n` (flag `nz = p + 3n`, i.e.
`[r₁ ≠ 0]`); division `r₀ / r₁` at `eD`; `(u₀ + u₁·q) mod N` at `eM`; outputs at `eS`:
`R0' = nz ? r₁ : r₀`, `R1' = nz ? r₀ mod r₁ : r₁`, `U0' = nz ? u₁ : u₀`,
`U1' = nz ? (u₀ + u₁ q) mod N : u₁`, `P' = P ⊕ nz`. -/

open Kitaev

def eD (w p : Nat) : Nat := p + 4 * (w + 1) + 1
def eM (w p : Nat) : Nat := eD w p + divSize w (w + 1)
def eS (w p : Nat) : Nat := eM w p + (w + 1) * stepSize (w + 1)
def euSize (w : Nat) : Nat :=
  4 * (w + 1) + 1 + divSize w (w + 1) + (w + 1) * stepSize (w + 1) + 4 * (w + 1) + 1

def euStepG (R0b R1b U0b U1b Pw Nr w p : Nat) : List AG :=
  [AG.x p] ++ geqG R1b p (w + 1) (p + (w + 1)) ++ divG R0b R1b w (w + 1) (eD w p) ++
    mulLoopG Nr (w + 1) U1b U0b (divQ w (eD w p)) (w + 1) (eM w p) ++
    selG (p + 3 * (w + 1)) R1b R0b (eS w p) (w + 1) ++
    selG (p + 3 * (w + 1)) (divR w (w + 1) (eD w p)) R1b (eS w p + (w + 1)) (w + 1) ++
    selG (p + 3 * (w + 1)) U1b U0b (eS w p + 2 * (w + 1)) (w + 1) ++
    selG (p + 3 * (w + 1)) (mulRes (w + 1) U0b (w + 1) (eM w p)) U1b (eS w p + 3 * (w + 1)) (w + 1) ++
    [AG.cx Pw (eS w p + 4 * (w + 1)), AG.cx (p + 3 * (w + 1)) (eS w p + 4 * (w + 1))]

/-- Register inputs avoid the region. -/
def EIn (R0b R1b U0b U1b Pw Nr w p : Nat) : Prop :=
  Out R0b (w + 1) p (euSize w) ∧ Out R1b (w + 1) p (euSize w) ∧ Out U0b (w + 1) p (euSize w) ∧
  Out U1b (w + 1) p (euSize w) ∧ (Pw < p ∨ p + euSize w ≤ Pw) ∧ Out Nr (w + 1) p (euSize w)

theorem euStepG_writes (R0b R1b U0b U1b Pw Nr w p : Nat) :
    WritesIn (fun i => p ≤ i ∧ i < p + euSize w) (euStepG R0b R1b U0b U1b Pw Nr w p) := by
  unfold euStepG
  have hd := divR_loc w (w + 1) (eD w p)
  unfold eS eM eD euSize at *
  unfold divQ
  refine writes_append (writes_append (writes_append (writes_append (writes_append (writes_append
    (writes_append (writes_append ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · intro g hg; simp at hg; subst hg; simp only [AG.tgt]; omega
  · exact writes_mono (fun i h => by unfold geqSize at h; omega) (geqG_writes _ _ _ _)
  · exact writes_mono (fun i h => by omega) (divG_writes _ _ _ _ _)
  · exact writes_mono (fun i h => by omega) (mulLoopG_writes _ _ _ _ _ _ _)
  all_goals first
    | exact writes_mono (fun i h => by omega) (selG_writes _ _ _ _ _)
    | (intro g hg; simp at hg; rcases hg with h | h <;> subst h <;> simp only [AG.tgt] <;> omega)

theorem euStepG_touch (R0b R1b U0b U1b Pw Nr w p : Nat) :
    Touch (fun i => (p ≤ i ∧ i < p + euSize w) ∨ (R0b ≤ i ∧ i < R0b + (w + 1)) ∨
      (R1b ≤ i ∧ i < R1b + (w + 1)) ∨ (U0b ≤ i ∧ i < U0b + (w + 1)) ∨
      (U1b ≤ i ∧ i < U1b + (w + 1)) ∨ i = Pw ∨ (Nr ≤ i ∧ i < Nr + (w + 1)))
      (euStepG R0b R1b U0b U1b Pw Nr w p) := by
  unfold euStepG
  have hd := divR_loc w (w + 1) (eD w p)
  have hm := mulRes_loc (w + 1) U0b (w + 1) (eM w p)
  unfold eS eM eD euSize at *
  unfold divQ
  refine touch_append (touch_append (touch_append (touch_append (touch_append (touch_append
    (touch_append (touch_append ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · intro g hg; simp at hg; subst hg; simp only [AG.all]; omega
  · exact touch_mono (fun i h => by unfold geqSize at h; omega) (geqG_touch _ _ _ _)
  · exact touch_mono (fun i h => by omega) (divG_touch _ _ _ _ _)
  · exact touch_mono (fun i h => by omega) (mulLoopG_touch _ _ _ _ _ _ _)
  · exact touch_mono (fun i h => by omega) (selG_touch _ _ _ _ _)
  · exact touch_mono (fun i h => by omega) (selG_touch _ _ _ _ _)
  · exact touch_mono (fun i h => by omega) (selG_touch _ _ _ _ _)
  · exact touch_mono (fun i h => by omega) (selG_touch _ _ _ _ _)
  · intro g hg; simp at hg
    rcases hg with h | h <;> subst h
    · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), Or.inl ⟨by omega, by omega⟩⟩
    · exact ⟨Or.inl ⟨by omega, by omega⟩, Or.inl ⟨by omega, by omega⟩⟩

theorem euStepG_valid (R0b R1b U0b U1b Pw Nr w p : Nat) (h : EIn R0b R1b U0b U1b Pw Nr w p) :
    Valid (euStepG R0b R1b U0b U1b Pw Nr w p) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  unfold euStepG
  have hd := divR_loc w (w + 1) (eD w p)
  have hm := mulRes_loc (w + 1) U0b (w + 1) (eM w p)
  unfold Out at *
  unfold eS eM eD euSize at *
  unfold divQ
  refine valid_append (valid_append (valid_append (valid_append (valid_append (valid_append
    (valid_append (valid_append ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · intro g hg; simp at hg; subst hg; trivial
  · exact geqG_valid _ _ _ _ (by unfold Out geqSize; omega) (by unfold Out geqSize; omega)
  · exact divG_valid _ _ _ _ _ (by unfold Out; omega) (by unfold Out; omega)
  · exact mulLoopG_valid _ _ _ _ _ _ _ (by unfold Out; omega) (by unfold Out; omega)
      (by unfold Out; unfold divSize at *; omega) (by unfold Out; omega)
  · exact selG_valid _ _ _ _ _ (by omega) (by omega) (by omega)
  · exact selG_valid _ _ _ _ _ (by omega) (by omega) (by omega)
  · exact selG_valid _ _ _ _ _ (by omega) (by omega) (by omega)
  · rcases hm with hm | hm
    · rw [hm]; exact selG_valid _ _ _ _ _ (by omega) (by omega) (by omega)
    · exact selG_valid _ _ _ _ _ (by omega) (by omega) (by omega)
  · intro g hg; simp at hg
    rcases hg with h | h <;> subst h <;> (show _ ≠ _; omega)

theorem val_one_at (σ : Asg) (p w : Nat) (hz : ∀ i, p ≤ i → i < p + (w + 1) → σ i = false) :
    val (run [AG.x p] σ) p (w + 1) = 1 := by
  have s1 : ∀ i, run [AG.x p] σ i = if i = p then !σ i else σ i := fun i => rfl
  show ((run [AG.x p] σ) p).toNat + 2 * val (run [AG.x p] σ) (p + 1) w = 1
  rw [s1, ite_t rfl, hz p (Nat.le_refl _) (by omega),
    val_zero (fun i a b => by rw [s1, ite_f (by omega)]; exact hz i (by omega) (by omega))]
  rfl

theorem selG_frame (z u t r n : Nat) (hu : u + n ≤ r ∨ r + n ≤ u) (ht : t + n ≤ r ∨ r + n ≤ t)
    (hz : z < r ∨ r + n ≤ z) (hzt : z < t ∨ t + n ≤ z) (σ : Asg) (i : Nat)
    (hi : ¬ (r ≤ i ∧ i < r + n)) : run (selG z u t r n) σ i = σ i := by
  rw [selG_spec z u t r n hu ht hz hzt, ite_f hi]

/-- After the constant-one gate and the nonzero comparison. -/
private theorem euStep_geq_stage (R0b R1b w p : Nat)
    (hR0 : Out R0b (w + 1) p (euSize w)) (hR1 : Out R1b (w + 1) p (euSize w))
    (σ : Asg) (hz : ∀ i, p ≤ i → i < p + euSize w → σ i = false) :
    (∀ i, ¬ (p ≤ i ∧ i < p + 4 * (w + 1) + 1) →
      run (geqG R1b p (w + 1) (p + (w + 1))) (run [AG.x p] σ) i = σ i) ∧
    run (geqG R1b p (w + 1) (p + (w + 1))) (run [AG.x p] σ) (p + 3 * (w + 1)) =
      decide (1 ≤ val σ R1b (w + 1)) ∧
    val (run (geqG R1b p (w + 1) (p + (w + 1))) (run [AG.x p] σ)) R0b (w + 1) =
      val σ R0b (w + 1) ∧
    val (run (geqG R1b p (w + 1) (p + (w + 1))) (run [AG.x p] σ)) R1b (w + 1) =
      val σ R1b (w + 1) := by
  unfold Out at *
  unfold euSize at *
  have s1 : ∀ i, run [AG.x p] σ i = if i = p then !σ i else σ i := fun i => rfl
  have v1 := val_one_at σ p w (fun i a b => hz i a (by omega))
  generalize hσ1 : run [AG.x p] σ = σ1 at s1 v1
  have fr1 : ∀ i, i ≠ p → σ1 i = σ i := fun i h => by rw [s1, ite_f h]
  obtain ⟨fr2, nz2, _⟩ := geq_spec R1b p (w + 1) (p + (w + 1)) σ1 (by unfold Out geqSize; omega)
    (by unfold Out geqSize; omega)
    (fun i a b => by unfold geqSize at b; rw [fr1 i (by omega)]; exact hz i (by omega) (by omega))
  rw [v1, val_congr (fun i a b => fr1 i (by omega))] at nz2
  rw [show p + (w + 1) + 2 * (w + 1) = p + 3 * (w + 1) by omega] at nz2
  refine ⟨fun i h => ?_, nz2, ?_, ?_⟩
  · rw [fr2 i (by unfold geqSize; omega), fr1 i (by omega)]
  · exact val_congr (fun i a b => by rw [fr2 i (by unfold geqSize; omega), fr1 i (by omega)])
  · exact val_congr (fun i a b => by rw [fr2 i (by unfold geqSize; omega), fr1 i (by omega)])

/-- After restoring division of `r₀` by `r₁`. -/
private theorem euStep_div_stage (R0b R1b w p : Nat)
    (hR0 : Out R0b (w + 1) p (euSize w)) (hR1 : Out R1b (w + 1) p (euSize w))
    (σ : Asg) (hz : ∀ i, p ≤ i → i < p + euSize w → σ i = false)
    (hr1 : val σ R1b (w + 1) ≤ 2 ^ w) :
    (∀ i, ¬ (p ≤ i ∧ i < p + 4 * (w + 1) + 1 + divSize w (w + 1)) →
      run (divG R0b R1b w (w + 1) (p + 4 * (w + 1) + 1))
        (run (geqG R1b p (w + 1) (p + (w + 1))) (run [AG.x p] σ)) i = σ i) ∧
    (0 < val σ R1b (w + 1) →
      val (run (divG R0b R1b w (w + 1) (p + 4 * (w + 1) + 1))
        (run (geqG R1b p (w + 1) (p + (w + 1))) (run [AG.x p] σ)))
        (divR w (w + 1) (p + 4 * (w + 1) + 1)) (w + 1) =
          val σ R0b (w + 1) % val σ R1b (w + 1) ∧
      val (run (divG R0b R1b w (w + 1) (p + 4 * (w + 1) + 1))
        (run (geqG R1b p (w + 1) (p + (w + 1))) (run [AG.x p] σ)))
        (p + 4 * (w + 1) + 1 + (w + 1)) (w + 1) =
          val σ R0b (w + 1) / val σ R1b (w + 1)) := by
  obtain ⟨fr12, _, vr0, vr1⟩ := euStep_geq_stage R0b R1b w p hR0 hR1 σ hz
  unfold Out at *
  unfold euSize at *
  generalize hσ2 : run (geqG R1b p (w + 1) (p + (w + 1))) (run [AG.x p] σ) = σ2 at fr12 vr0 vr1
  have hzD : ∀ i, p + 4 * (w + 1) + 1 ≤ i → i < p + 4 * (w + 1) + 1 + divSize w (w + 1) →
      σ2 i = false := fun i a b => by
    rw [fr12 i (by omega)]; exact hz i (by omega) (by omega)
  have fr3 : ∀ i, ¬ (p + 4 * (w + 1) + 1 ≤ i ∧ i < p + 4 * (w + 1) + 1 + divSize w (w + 1)) →
      run (divG R0b R1b w (w + 1) (p + 4 * (w + 1) + 1)) σ2 i = σ2 i :=
    fun i h => run_frame (divG_writes _ _ _ _ _) σ2 h
  refine ⟨fun i h => ?_, fun h0 => ?_⟩
  · rw [fr3 i (by omega), fr12 i (by omega)]
  · obtain ⟨_, rem, quot⟩ := div_spec R0b R1b w (w + 1) (p + 4 * (w + 1) + 1) σ2
      (by unfold Out; omega) (by unfold Out; omega) hzD
      (by rw [vr1]; exact h0) (by rw [vr1]; exact hr1)
    rw [vr0, vr1] at rem quot
    unfold divQ at quot
    exact ⟨rem, quot⟩


/-- After `(u₀ + u₁ · q) mod N`. -/
private theorem euStep_mul_stage (R0b R1b U0b U1b Nr w p : Nat)
    (hR0 : Out R0b (w + 1) p (euSize w)) (hR1 : Out R1b (w + 1) p (euSize w))
    (hU0 : Out U0b (w + 1) p (euSize w)) (hU1 : Out U1b (w + 1) p (euSize w))
    (hN : Out Nr (w + 1) p (euSize w))
    (σ : Asg) (hz : ∀ i, p ≤ i → i < p + euSize w → σ i = false)
    (hNw : val σ Nr (w + 1) ≤ 2 ^ w) (hr1 : val σ R1b (w + 1) ≤ 2 ^ w)
    (hu0 : val σ U0b (w + 1) < val σ Nr (w + 1)) (hu1 : val σ U1b (w + 1) < val σ Nr (w + 1)) :
    (∀ i, ¬ (p ≤ i ∧
        i < p + 4 * (w + 1) + 1 + divSize w (w + 1) + (w + 1) * stepSize (w + 1)) →
      run (mulLoopG Nr (w + 1) U1b U0b (p + 4 * (w + 1) + 1 + (w + 1)) (w + 1)
        (p + 4 * (w + 1) + 1 + divSize w (w + 1)))
        (run (divG R0b R1b w (w + 1) (p + 4 * (w + 1) + 1))
          (run (geqG R1b p (w + 1) (p + (w + 1))) (run [AG.x p] σ))) i = σ i) ∧
    val (run (mulLoopG Nr (w + 1) U1b U0b (p + 4 * (w + 1) + 1 + (w + 1)) (w + 1)
        (p + 4 * (w + 1) + 1 + divSize w (w + 1)))
        (run (divG R0b R1b w (w + 1) (p + 4 * (w + 1) + 1))
          (run (geqG R1b p (w + 1) (p + (w + 1))) (run [AG.x p] σ))))
      (mulRes (w + 1) U0b (w + 1) (p + 4 * (w + 1) + 1 + divSize w (w + 1))) (w + 1) =
      (val σ U0b (w + 1) + val σ U1b (w + 1) *
        val (run (divG R0b R1b w (w + 1) (p + 4 * (w + 1) + 1))
          (run (geqG R1b p (w + 1) (p + (w + 1))) (run [AG.x p] σ)))
          (p + 4 * (w + 1) + 1 + (w + 1)) (w + 1)) % val σ Nr (w + 1) ∧
    (∀ i, p + 4 * (w + 1) + 1 + divSize w (w + 1) + (w + 1) * stepSize (w + 1) ≤ i →
      i < p + 4 * (w + 1) + 1 + divSize w (w + 1) + (w + 1) * stepSize (w + 1) +
        4 * (w + 1) + 1 →
      run (mulLoopG Nr (w + 1) U1b U0b (p + 4 * (w + 1) + 1 + (w + 1)) (w + 1)
        (p + 4 * (w + 1) + 1 + divSize w (w + 1)))
        (run (divG R0b R1b w (w + 1) (p + 4 * (w + 1) + 1))
          (run (geqG R1b p (w + 1) (p + (w + 1))) (run [AG.x p] σ))) i = false) := by
  obtain ⟨fr13, _⟩ := euStep_div_stage R0b R1b w p hR0 hR1 σ hz hr1
  generalize hσ3 : run (divG R0b R1b w (w + 1) (p + 4 * (w + 1) + 1))
      (run (geqG R1b p (w + 1) (p + (w + 1))) (run [AG.x p] σ)) = σ3
  have fr13' : ∀ i, ¬ (p ≤ i ∧ i < p + 4 * (w + 1) + 1 + divSize w (w + 1)) → σ3 i = σ i :=
    fun i h => by rw [← hσ3]; exact fr13 i h
  have h2N : 2 * val σ Nr (w + 1) ≤ 2 ^ (w + 1) := by rw [Nat.pow_succ]; omega
  unfold Out at *
  unfold euSize at *
  have vN3 : val σ3 Nr (w + 1) = val σ Nr (w + 1) := val_congr (fun i a b => fr13' i (by omega))
  have vU03 : val σ3 U0b (w + 1) = val σ U0b (w + 1) := val_congr (fun i a b => fr13' i (by omega))
  have vU13 : val σ3 U1b (w + 1) = val σ U1b (w + 1) := val_congr (fun i a b => fr13' i (by omega))
  have hzM : ∀ i, p + 4 * (w + 1) + 1 + divSize w (w + 1) ≤ i →
      i < p + 4 * (w + 1) + 1 + divSize w (w + 1) + (w + 1) * stepSize (w + 1) → σ3 i = false :=
    fun i a b => by rw [fr13' i (by omega)]; exact hz i (by omega) (by omega)
  have mv := mulLoop_spec Nr (w + 1) U1b U0b (p + 4 * (w + 1) + 1 + (w + 1)) (w + 1)
    (p + 4 * (w + 1) + 1 + divSize w (w + 1)) σ3 (by unfold Out; omega) (by unfold Out; omega)
    (by unfold Out; unfold divSize at *; omega) (by unfold Out; omega) hzM
    (by rw [vU13, vN3]; exact hu1) (by rw [vU03, vN3]; exact hu0) (by rw [vN3]; exact h2N)
  rw [vN3, vU03, vU13] at mv
  have fr4 : ∀ i, ¬ (p + 4 * (w + 1) + 1 + divSize w (w + 1) ≤ i ∧
      i < p + 4 * (w + 1) + 1 + divSize w (w + 1) + (w + 1) * stepSize (w + 1)) →
      run (mulLoopG Nr (w + 1) U1b U0b (p + 4 * (w + 1) + 1 + (w + 1)) (w + 1)
        (p + 4 * (w + 1) + 1 + divSize w (w + 1))) σ3 i = σ3 i :=
    fun i h => run_frame (mulLoopG_writes _ _ _ _ _ _ _) σ3 h
  have fr14 : ∀ i, ¬ (p ≤ i ∧
      i < p + 4 * (w + 1) + 1 + divSize w (w + 1) + (w + 1) * stepSize (w + 1)) →
      run (mulLoopG Nr (w + 1) U1b U0b (p + 4 * (w + 1) + 1 + (w + 1)) (w + 1)
        (p + 4 * (w + 1) + 1 + divSize w (w + 1))) σ3 i = σ i := fun i h => by
    rw [fr4 i (by omega), fr13' i (by omega)]
  refine ⟨fr14, mv, ?_⟩
  intro i a b
  rw [fr14 i (by omega)]
  exact hz i (by omega) (by omega)



/-- The output base of one Euclid step. -/
private theorem euE_def (w p : Nat) :
    eS w p = p + 4 * (w + 1) + 1 + divSize w (w + 1) + (w + 1) * stepSize (w + 1) := by
  unfold eS eM eD; rfl

/-- An input register of width `w+1` is disjoint from the five output registers. -/
private theorem eu_out_disj (b w p E : Nat) (h : Out b (w + 1) p (euSize w)) (hE : E = eS w p) :
    b + (w + 1) ≤ E ∨ E + 4 * (w + 1) + 1 ≤ b := by
  unfold Out at h
  have hsz : p + euSize w = E + 4 * (w + 1) + 1 := by
    rw [hE]; unfold eS eM eD euSize; omega
  have hpE : p ≤ E := by rw [hE]; unfold eS eM eD; omega
  omega

/-- The nonzero flag sits strictly before the output registers. -/
private theorem eu_nz_lt_E (w p E : Nat) (hE : E = eS w p) : p + 3 * (w + 1) < E := by
  rw [hE]; unfold eS eM eD; omega

/-- First two selects of one Euclid step: write `r₀` and `r₁`. -/
private theorem euStep_sel01 (R0b R1b w p E : Nat)
    (l0 : Out R0b (w + 1) p (euSize w)) (l1 : Out R1b (w + 1) p (euSize w))
    (σ4 : Asg) (hE0 : ∀ i, E ≤ i → i < E + 4 * (w + 1) + 1 → σ4 i = false)
    (hE : E = eS w p) :
    let σ5 := run (selG (p + 3 * (w + 1)) R1b R0b E (w + 1)) σ4
    let σ6 := run (selG (p + 3 * (w + 1)) (divR w (w + 1) (p + 4 * (w + 1) + 1)) R1b
      (E + (w + 1)) (w + 1)) σ5
    (∀ i, ¬ (E ≤ i ∧ i < E + (w + 1)) → σ5 i = σ4 i) ∧
    (∀ i, ¬ (E + (w + 1) ≤ i ∧ i < E + 2 * (w + 1)) → σ6 i = σ5 i) ∧
    σ5 (p + 3 * (w + 1)) = σ4 (p + 3 * (w + 1)) ∧
    σ6 (p + 3 * (w + 1)) = σ4 (p + 3 * (w + 1)) ∧
    val σ5 E (w + 1) =
      (if σ4 (p + 3 * (w + 1)) then val σ4 R1b (w + 1) else val σ4 R0b (w + 1)) ∧
    val σ6 (E + (w + 1)) (w + 1) =
      (if σ5 (p + 3 * (w + 1)) then
        val σ5 (divR w (w + 1) (p + 4 * (w + 1) + 1)) (w + 1)
      else val σ5 R1b (w + 1)) := by
  intro σ5 σ6
  have hd := divR_loc w (w + 1) (eD w p)
  have hR0 := eu_out_disj R0b w p E l0 hE
  have hR1 := eu_out_disj R1b w p E l1 hE
  have hzE := eu_nz_lt_E w p E hE
  have heD : eD w p = p + 4 * (w + 1) + 1 := rfl
  have hdiv : divR w (w + 1) (p + 4 * (w + 1) + 1) + (w + 1) ≤ E := by
    have := hd.2; rw [heD] at this; rw [hE]; unfold eS eM eD at *; omega
  have hdivL : p + 4 * (w + 1) + 1 ≤ divR w (w + 1) (p + 4 * (w + 1) + 1) := by
    have := hd.1; rwa [heD] at this
  have hR0z : R0b + (w + 1) ≤ p + 3 * (w + 1) ∨ p + 3 * (w + 1) < R0b := by
    unfold Out at l0
    have : p + 3 * (w + 1) < p + euSize w := by unfold euSize; omega
    omega
  have hR1z : R1b + (w + 1) ≤ p + 3 * (w + 1) ∨ p + 3 * (w + 1) < R1b := by
    unfold Out at l1
    have : p + 3 * (w + 1) < p + euSize w := by unfold euSize; omega
    omega
  have sp5 := selG_spec (p + 3 * (w + 1)) R1b R0b E (w + 1)
    (by omega) (by omega) (by omega) (by omega)
  have vv5 := selG_val (p + 3 * (w + 1)) R1b R0b E (w + 1)
    (by omega) (by omega) (by omega) (by omega) σ4
    (fun i a b => hE0 i a (by omega))
  have f54 : ∀ i, ¬ (E ≤ i ∧ i < E + (w + 1)) → σ5 i = σ4 i := fun i h => by
    dsimp [σ5]; rw [sp5, ite_f h]
  have sp6 := selG_spec (p + 3 * (w + 1)) (divR w (w + 1) (p + 4 * (w + 1) + 1)) R1b
    (E + (w + 1)) (w + 1) (by omega) (by omega) (by omega) (by omega)
  have vv6 := selG_val (p + 3 * (w + 1)) (divR w (w + 1) (p + 4 * (w + 1) + 1)) R1b
    (E + (w + 1)) (w + 1) (by omega) (by omega) (by omega) (by omega) σ5
    (fun i a b => by
      have hf : ¬ (E ≤ i ∧ i < E + (w + 1)) := by omega
      rw [f54 i hf]; exact hE0 i (by omega) (by omega))
  have f65 : ∀ i, ¬ (E + (w + 1) ≤ i ∧ i < E + 2 * (w + 1)) → σ6 i = σ5 i := fun i h => by
    dsimp [σ6]; rw [sp6]
    have h' : ¬ (E + (w + 1) ≤ i ∧ i < E + (w + 1) + (w + 1)) := by
      intro ⟨ha, hb⟩; exact h ⟨ha, by omega⟩
    rw [ite_f h']
  refine ⟨f54, f65, f54 _ (by omega), ?_, vv5, vv6⟩
  rw [f65 _ (by omega), f54 _ (by omega)]

/-- Last two selects of one Euclid step: write `u₀` and `u₁`. -/
private theorem euStep_sel23 (U0b U1b w p E : Nat)
    (l2 : Out U0b (w + 1) p (euSize w)) (l3 : Out U1b (w + 1) p (euSize w))
    (σ4 σ6 : Asg)
    (hE0 : ∀ i, E ≤ i → i < E + 4 * (w + 1) + 1 → σ4 i = false)
    (hE : E = eS w p)
    (f64 : ∀ i, ¬ (E ≤ i ∧ i < E + 2 * (w + 1)) → σ6 i = σ4 i) :
    let σ7 := run (selG (p + 3 * (w + 1)) U1b U0b (E + 2 * (w + 1)) (w + 1)) σ6
    let σ8 := run (selG (p + 3 * (w + 1))
        (mulRes (w + 1) U0b (w + 1) (p + 4 * (w + 1) + 1 + divSize w (w + 1)))
        U1b (E + 3 * (w + 1)) (w + 1)) σ7
    (∀ i, ¬ (E + 2 * (w + 1) ≤ i ∧ i < E + 3 * (w + 1)) → σ7 i = σ6 i) ∧
    (∀ i, ¬ (E + 3 * (w + 1) ≤ i ∧ i < E + 4 * (w + 1)) → σ8 i = σ7 i) ∧
    σ7 (p + 3 * (w + 1)) = σ6 (p + 3 * (w + 1)) ∧
    σ8 (p + 3 * (w + 1)) = σ6 (p + 3 * (w + 1)) ∧
    val σ7 (E + 2 * (w + 1)) (w + 1) =
      (if σ6 (p + 3 * (w + 1)) then val σ6 U1b (w + 1) else val σ6 U0b (w + 1)) ∧
    val σ8 (E + 3 * (w + 1)) (w + 1) =
      (if σ7 (p + 3 * (w + 1)) then
        val σ7 (mulRes (w + 1) U0b (w + 1) (p + 4 * (w + 1) + 1 + divSize w (w + 1))) (w + 1)
      else val σ7 U1b (w + 1)) := by
  intro σ7 σ8
  have hm := mulRes_loc (w + 1) U0b (w + 1) (eM w p)
  have hU0 := eu_out_disj U0b w p E l2 hE
  have hU1 := eu_out_disj U1b w p E l3 hE
  have hzE := eu_nz_lt_E w p E hE
  have hU0z : U0b + (w + 1) ≤ p + 3 * (w + 1) ∨ p + 3 * (w + 1) < U0b := by
    unfold Out at l2
    have : p + 3 * (w + 1) < p + euSize w := by unfold euSize; omega
    omega
  have hU1z : U1b + (w + 1) ≤ p + 3 * (w + 1) ∨ p + 3 * (w + 1) < U1b := by
    unfold Out at l3
    have : p + 3 * (w + 1) < p + euSize w := by unfold euSize; omega
    omega
  have hmE :
      mulRes (w + 1) U0b (w + 1) (eM w p) = U0b ∨
        mulRes (w + 1) U0b (w + 1) (eM w p) + (w + 1) ≤ E := by
    rcases hm with h | h
    · exact Or.inl h
    · right; have := h.2; rw [hE]; unfold eS eM at *; omega
  have hm' :
      mulRes (w + 1) U0b (w + 1) (p + 4 * (w + 1) + 1 + divSize w (w + 1)) + (w + 1) ≤
        E + 3 * (w + 1) ∨
      E + 3 * (w + 1) + (w + 1) ≤
        mulRes (w + 1) U0b (w + 1) (p + 4 * (w + 1) + 1 + divSize w (w + 1)) := by
    have heq : eM w p = p + 4 * (w + 1) + 1 + divSize w (w + 1) := by unfold eM eD; rfl
    rcases hmE with h | h
    · rw [← heq, h]
      rcases hU0 with hU | hU
      · left; omega
      · right; omega
    · left; rw [← heq]; omega
  have hzM :
      p + 3 * (w + 1) <
        mulRes (w + 1) U0b (w + 1) (p + 4 * (w + 1) + 1 + divSize w (w + 1)) ∨
      mulRes (w + 1) U0b (w + 1) (p + 4 * (w + 1) + 1 + divSize w (w + 1)) + (w + 1) ≤
        p + 3 * (w + 1) := by
    have heq : eM w p = p + 4 * (w + 1) + 1 + divSize w (w + 1) := by unfold eM eD; rfl
    rcases hm with h | h
    · rw [← heq, h]
      rcases hU0z with hU | hU
      · right; exact hU
      · left; exact hU
    · left
      have hle := h.1
      have heM : p + 3 * (w + 1) < eM w p := by unfold eM eD; omega
      rw [← heq]; omega
  have sp7 := selG_spec (p + 3 * (w + 1)) U1b U0b (E + 2 * (w + 1)) (w + 1)
    (by omega) (by omega) (by omega) (by omega)
  have vv7 := selG_val (p + 3 * (w + 1)) U1b U0b (E + 2 * (w + 1)) (w + 1)
    (by omega) (by omega) (by omega) (by omega) σ6
    (fun i a b => by
      have hf : ¬ (E ≤ i ∧ i < E + 2 * (w + 1)) := by omega
      rw [f64 i hf]; exact hE0 i (by omega) (by omega))
  have f76 : ∀ i, ¬ (E + 2 * (w + 1) ≤ i ∧ i < E + 3 * (w + 1)) → σ7 i = σ6 i := fun i h => by
    dsimp [σ7]; rw [sp7]
    have h' : ¬ (E + 2 * (w + 1) ≤ i ∧ i < E + 2 * (w + 1) + (w + 1)) := by
      intro ⟨ha, hb⟩; exact h ⟨ha, by omega⟩
    rw [ite_f h']
  have sp8 := selG_spec (p + 3 * (w + 1))
    (mulRes (w + 1) U0b (w + 1) (p + 4 * (w + 1) + 1 + divSize w (w + 1)))
    U1b (E + 3 * (w + 1)) (w + 1) hm' (by omega) (by omega) (by omega)
  have vv8 := selG_val (p + 3 * (w + 1))
    (mulRes (w + 1) U0b (w + 1) (p + 4 * (w + 1) + 1 + divSize w (w + 1)))
    U1b (E + 3 * (w + 1)) (w + 1) hm' (by omega) (by omega) (by omega) σ7
    (fun i a b => by
      have hf76 : ¬ (E + 2 * (w + 1) ≤ i ∧ i < E + 3 * (w + 1)) := by omega
      have hf64 : ¬ (E ≤ i ∧ i < E + 2 * (w + 1)) := by omega
      rw [f76 i hf76, f64 i hf64]; exact hE0 i (by omega) (by omega))
  have f87 : ∀ i, ¬ (E + 3 * (w + 1) ≤ i ∧ i < E + 4 * (w + 1)) → σ8 i = σ7 i := fun i h => by
    dsimp [σ8]; rw [sp8]
    have h' : ¬ (E + 3 * (w + 1) ≤ i ∧ i < E + 3 * (w + 1) + (w + 1)) := by
      intro ⟨ha, hb⟩; exact h ⟨ha, by omega⟩
    rw [ite_f h']
  refine ⟨f76, f87, f76 _ (by omega), ?_, vv7, vv8⟩
  rw [f87 _ (by omega), f76 _ (by omega)]

/-- Parity update after the four selects. -/
private theorem euStep_par (Pw w p E : Nat)
    (hP : Pw < E ∨ E + 4 * (w + 1) + 1 ≤ Pw)
    (hzE : p + 3 * (w + 1) < E) (σ8 : Asg) :
    ∀ i, run [AG.cx Pw (E + 4 * (w + 1)), AG.cx (p + 3 * (w + 1)) (E + 4 * (w + 1))] σ8 i =
      if i = E + 4 * (w + 1) then ((σ8 i ^^ σ8 Pw) ^^ σ8 (p + 3 * (w + 1))) else σ8 i := by
  intro i
  show (AG.cx (p + 3 * (w + 1)) (E + 4 * (w + 1))).step
      ((AG.cx Pw (E + 4 * (w + 1))).step σ8) i = _
  simp only [AG.step]
  by_cases h : i = E + 4 * (w + 1)
  · have hnz : p + 3 * (w + 1) ≠ E + 4 * (w + 1) := by omega
    have hPne : Pw ≠ E + 4 * (w + 1) := by
      intro heq; rcases hP with hP | hP <;> omega
    rw [ite_t h, ite_t h, ite_t h, ite_f hnz]
  · rw [ite_f h, ite_f h, ite_f h]

/-- Select/readout half of one Euclid step, starting from the post-multiply state. -/
private theorem euStep_from_σ4
    (R0b R1b U0b U1b Pw Nr w p : Nat)
    (l0 : Out R0b (w + 1) p (euSize w)) (l1 : Out R1b (w + 1) p (euSize w))
    (l2 : Out U0b (w + 1) p (euSize w)) (l3 : Out U1b (w + 1) p (euSize w))
    (l4 : Pw < p ∨ p + euSize w ≤ Pw)
    (σ σ2 σ3 σ4 : Asg) (E : Nat)
    (hd : eD w p ≤ divR w (w + 1) (eD w p) ∧
      divR w (w + 1) (eD w p) + (w + 1) ≤ eD w p + divSize w (w + 1))
    (hm : mulRes (w + 1) U0b (w + 1) (eM w p) = U0b ∨
      eM w p ≤ mulRes (w + 1) U0b (w + 1) (eM w p) ∧
        mulRes (w + 1) U0b (w + 1) (eM w p) + (w + 1) ≤ eM w p + (w + 1) * stepSize (w + 1))
    (_fr12 : ∀ i, ¬ (p ≤ i ∧ i < p + 4 * (w + 1) + 1) → σ2 i = σ i)
    (nz2 : σ2 (p + 3 * (w + 1)) = decide (1 ≤ val σ R1b (w + 1)))
    (fr3 : ∀ i, ¬ (p + 4 * (w + 1) + 1 ≤ i ∧ i < p + 4 * (w + 1) + 1 + divSize w (w + 1)) →
      σ3 i = σ2 i)
    (fr4 : ∀ i, ¬ (p + 4 * (w + 1) + 1 + divSize w (w + 1) ≤ i ∧
      i < p + 4 * (w + 1) + 1 + divSize w (w + 1) + (w + 1) * stepSize (w + 1)) →
      σ4 i = σ3 i)
    (fr14 : ∀ i, ¬ (p ≤ i ∧ i < E) → σ4 i = σ i)
    (dv : 0 < val σ R1b (w + 1) →
      val σ3 (divR w (w + 1) (p + 4 * (w + 1) + 1)) (w + 1) =
        val σ R0b (w + 1) % val σ R1b (w + 1) ∧
      val σ3 (p + 4 * (w + 1) + 1 + (w + 1)) (w + 1) =
        val σ R0b (w + 1) / val σ R1b (w + 1))
    (mv : val σ4 (mulRes (w + 1) U0b (w + 1) (p + 4 * (w + 1) + 1 + divSize w (w + 1))) (w + 1) =
      (val σ U0b (w + 1) + val σ U1b (w + 1) *
        val σ3 (p + 4 * (w + 1) + 1 + (w + 1)) (w + 1)) % val σ Nr (w + 1))
    (hE0 : ∀ i, E ≤ i → i < E + 4 * (w + 1) + 1 → σ4 i = false)
    (hE : E = eS w p)
    (hσrun : run (euStepG R0b R1b U0b U1b Pw Nr w p) σ =
      run [AG.cx Pw (E + 4 * (w + 1)), AG.cx (p + 3 * (w + 1)) (E + 4 * (w + 1))]
        (run (selG (p + 3 * (w + 1))
            (mulRes (w + 1) U0b (w + 1) (p + 4 * (w + 1) + 1 + divSize w (w + 1)))
            U1b (E + 3 * (w + 1)) (w + 1))
          (run (selG (p + 3 * (w + 1)) U1b U0b (E + 2 * (w + 1)) (w + 1))
            (run (selG (p + 3 * (w + 1)) (divR w (w + 1) (p + 4 * (w + 1) + 1)) R1b
                (E + (w + 1)) (w + 1))
              (run (selG (p + 3 * (w + 1)) R1b R0b E (w + 1)) σ4))))) :
    val (run (euStepG R0b R1b U0b U1b Pw Nr w p) σ) (eS w p) (w + 1) =
      (euStep (val σ Nr (w + 1)) ⟨val σ R0b (w + 1), val σ R1b (w + 1), val σ U0b (w + 1),
        val σ U1b (w + 1), σ Pw⟩).r0 ∧
    val (run (euStepG R0b R1b U0b U1b Pw Nr w p) σ) (eS w p + (w + 1)) (w + 1) =
      (euStep (val σ Nr (w + 1)) ⟨val σ R0b (w + 1), val σ R1b (w + 1), val σ U0b (w + 1),
        val σ U1b (w + 1), σ Pw⟩).r1 ∧
    val (run (euStepG R0b R1b U0b U1b Pw Nr w p) σ) (eS w p + 2 * (w + 1)) (w + 1) =
      (euStep (val σ Nr (w + 1)) ⟨val σ R0b (w + 1), val σ R1b (w + 1), val σ U0b (w + 1),
        val σ U1b (w + 1), σ Pw⟩).u0 ∧
    val (run (euStepG R0b R1b U0b U1b Pw Nr w p) σ) (eS w p + 3 * (w + 1)) (w + 1) =
      (euStep (val σ Nr (w + 1)) ⟨val σ R0b (w + 1), val σ R1b (w + 1), val σ U0b (w + 1),
        val σ U1b (w + 1), σ Pw⟩).u1 ∧
    run (euStepG R0b R1b U0b U1b Pw Nr w p) σ (eS w p + 4 * (w + 1)) =
      (euStep (val σ Nr (w + 1)) ⟨val σ R0b (w + 1), val σ R1b (w + 1), val σ U0b (w + 1),
        val σ U1b (w + 1), σ Pw⟩).par := by
  rw [hσrun, ← hE]
  set σ5 := run (selG (p + 3 * (w + 1)) R1b R0b E (w + 1)) σ4
  set σ6 := run (selG (p + 3 * (w + 1)) (divR w (w + 1) (p + 4 * (w + 1) + 1)) R1b
    (E + (w + 1)) (w + 1)) σ5
  set σ7 := run (selG (p + 3 * (w + 1)) U1b U0b (E + 2 * (w + 1)) (w + 1)) σ6
  set σ8 := run (selG (p + 3 * (w + 1))
      (mulRes (w + 1) U0b (w + 1) (p + 4 * (w + 1) + 1 + divSize w (w + 1)))
      U1b (E + 3 * (w + 1)) (w + 1)) σ7
  obtain ⟨f54, f65, nz5, nz6, vv5, vv6⟩ := euStep_sel01 R0b R1b w p E l0 l1 σ4 hE0 hE
  have f54 : ∀ i, ¬ (E ≤ i ∧ i < E + (w + 1)) → σ5 i = σ4 i := f54
  have f65 : ∀ i, ¬ (E + (w + 1) ≤ i ∧ i < E + 2 * (w + 1)) → σ6 i = σ5 i := f65
  have nz5 : σ5 (p + 3 * (w + 1)) = σ4 (p + 3 * (w + 1)) := nz5
  have nz6 : σ6 (p + 3 * (w + 1)) = σ4 (p + 3 * (w + 1)) := nz6
  have vv5 : val σ5 E (w + 1) =
      (if σ4 (p + 3 * (w + 1)) then val σ4 R1b (w + 1) else val σ4 R0b (w + 1)) := vv5
  have vv6 : val σ6 (E + (w + 1)) (w + 1) =
      (if σ5 (p + 3 * (w + 1)) then
        val σ5 (divR w (w + 1) (p + 4 * (w + 1) + 1)) (w + 1)
      else val σ5 R1b (w + 1)) := vv6
  have f64 : ∀ i, ¬ (E ≤ i ∧ i < E + 2 * (w + 1)) → σ6 i = σ4 i := fun i h => by
    rw [f65 i (by omega), f54 i (by omega)]
  obtain ⟨f76, f87, nz7, nz8, vv7, vv8⟩ :=
    euStep_sel23 U0b U1b w p E l2 l3 σ4 σ6 hE0 hE f64
  have f76 : ∀ i, ¬ (E + 2 * (w + 1) ≤ i ∧ i < E + 3 * (w + 1)) → σ7 i = σ6 i := f76
  have f87 : ∀ i, ¬ (E + 3 * (w + 1) ≤ i ∧ i < E + 4 * (w + 1)) → σ8 i = σ7 i := f87
  have nz7 : σ7 (p + 3 * (w + 1)) = σ6 (p + 3 * (w + 1)) := nz7
  have nz8 : σ8 (p + 3 * (w + 1)) = σ6 (p + 3 * (w + 1)) := nz8
  have vv7 : val σ7 (E + 2 * (w + 1)) (w + 1) =
      (if σ6 (p + 3 * (w + 1)) then val σ6 U1b (w + 1) else val σ6 U0b (w + 1)) := vv7
  have vv8 : val σ8 (E + 3 * (w + 1)) (w + 1) =
      (if σ7 (p + 3 * (w + 1)) then
        val σ7 (mulRes (w + 1) U0b (w + 1) (p + 4 * (w + 1) + 1 + divSize w (w + 1))) (w + 1)
      else val σ7 U1b (w + 1)) := vv8
  have hPdisj : Pw < E ∨ E + 4 * (w + 1) + 1 ≤ Pw := by
    have hpE : p ≤ E := by rw [hE]; unfold eS eM eD; omega
    have hsz : p + euSize w = E + 4 * (w + 1) + 1 := by
      rw [hE]; unfold eS eM eD euSize; omega
    omega
  have s9 := euStep_par Pw w p E hPdisj (eu_nz_lt_E w p E hE) σ8
  have f85 : ∀ i, ¬ (E + (w + 1) ≤ i ∧ i < E + 4 * (w + 1)) → σ8 i = σ5 i := fun i h => by
    rw [f87 i (by omega), f76 i (by omega), f65 i (by omega)]
  have nz4 : σ4 (p + 3 * (w + 1)) = σ2 (p + 3 * (w + 1)) := by
    have hzE := eu_nz_lt_E w p E hE
    rw [fr4 _ (by omega), fr3 _ (by omega)]
  have vin4 : ∀ b, b + (w + 1) ≤ p ∨ p + euSize w ≤ b →
      val σ4 b (w + 1) = val σ b (w + 1) := fun b hb =>
    val_congr (fun i a c => fr14 i (by
      have hpE : p ≤ E := by rw [hE]; unfold eS eM eD; omega
      have hsz : p + euSize w = E + 4 * (w + 1) + 1 := by
        rw [hE]; unfold eS eM eD euSize; omega
      omega))
  have vin5 : ∀ b, b + (w + 1) ≤ p ∨ p + euSize w ≤ b →
      val σ5 b (w + 1) = val σ b (w + 1) := fun b hb => by
    rw [← vin4 b hb]; exact val_congr (fun i a c => f54 i (by
      have := eu_out_disj b w p E (by unfold Out; exact hb) hE; omega))
  have vin6 : ∀ b, b + (w + 1) ≤ p ∨ p + euSize w ≤ b →
      val σ6 b (w + 1) = val σ b (w + 1) := fun b hb => by
    rw [← vin5 b hb]; exact val_congr (fun i a c => f65 i (by
      have := eu_out_disj b w p E (by unfold Out; exact hb) hE; omega))
  have vin7 : ∀ b, b + (w + 1) ≤ p ∨ p + euSize w ≤ b →
      val σ7 b (w + 1) = val σ b (w + 1) := fun b hb => by
    rw [← vin6 b hb]; exact val_congr (fun i a c => f76 i (by
      have := eu_out_disj b w p E (by unfold Out; exact hb) hE; omega))
  have hR0o : R0b + (w + 1) ≤ p ∨ p + euSize w ≤ R0b := l0
  have hR1o : R1b + (w + 1) ≤ p ∨ p + euSize w ≤ R1b := l1
  have hU0o : U0b + (w + 1) ≤ p ∨ p + euSize w ≤ U0b := l2
  have hU1o : U1b + (w + 1) ≤ p ∨ p + euSize w ≤ U1b := l3
  rw [nz4] at vv5
  rw [nz5, nz4] at vv6
  rw [nz6, nz4] at vv7
  rw [nz7, nz6, nz4] at vv8
  rw [vin4 R1b hR1o, vin4 R0b hR0o] at vv5
  rw [vin5 R1b hR1o] at vv6
  rw [vin6 U1b hU1o, vin6 U0b hU0o] at vv7
  rw [vin7 U1b hU1o] at vv8
  have vrem : val σ5 (divR w (w + 1) (p + 4 * (w + 1) + 1)) (w + 1) =
      val σ3 (divR w (w + 1) (p + 4 * (w + 1) + 1)) (w + 1) :=
    val_congr (fun i a c => by
      have heD : eD w p = p + 4 * (w + 1) + 1 := rfl
      have hdivE : divR w (w + 1) (p + 4 * (w + 1) + 1) + (w + 1) ≤ E := by
        have := hd.2; rw [heD] at this; rw [hE]; unfold eS eM eD at *; omega
      have hdivL : p + 4 * (w + 1) + 1 ≤ divR w (w + 1) (p + 4 * (w + 1) + 1) := by
        have := hd.1; rwa [heD] at this
      have hdivR : divR w (w + 1) (p + 4 * (w + 1) + 1) + (w + 1) ≤
          p + 4 * (w + 1) + 1 + divSize w (w + 1) := by
        have := hd.2; rwa [heD] at this
      have hmulL : p + 4 * (w + 1) + 1 + divSize w (w + 1) ≤ E := by
        rw [hE]; unfold eS eM eD; omega
      have hf54 : ¬ (E ≤ i ∧ i < E + (w + 1)) := by omega
      have hfr4 : ¬ (p + 4 * (w + 1) + 1 + divSize w (w + 1) ≤ i ∧
          i < p + 4 * (w + 1) + 1 + divSize w (w + 1) + (w + 1) * stepSize (w + 1)) := by
        omega
      rw [f54 i hf54, fr4 i hfr4])
  have vmul : val σ7 (mulRes (w + 1) U0b (w + 1) (p + 4 * (w + 1) + 1 + divSize w (w + 1)))
      (w + 1) =
      val σ4 (mulRes (w + 1) U0b (w + 1) (p + 4 * (w + 1) + 1 + divSize w (w + 1))) (w + 1) :=
    val_congr (fun i a c => by
      have hm' := hm
      have : eM w p = p + 4 * (w + 1) + 1 + divSize w (w + 1) := by unfold eM eD; rfl
      rw [this] at hm'
      have hzE := eu_nz_lt_E w p E hE
      have hME : mulRes (w + 1) U0b (w + 1)
          (p + 4 * (w + 1) + 1 + divSize w (w + 1)) + (w + 1) ≤ E ∨
          E + 4 * (w + 1) ≤ mulRes (w + 1) U0b (w + 1)
            (p + 4 * (w + 1) + 1 + divSize w (w + 1)) := by
        rcases hm' with h | h
        · rw [h]
          have := eu_out_disj U0b w p E l2 hE
          omega
        · left; rw [hE]; unfold eS; omega
      have houtE : i < E ∨ E + 4 * (w + 1) ≤ i := by omega
      have hf76 : ¬ (E + 2 * (w + 1) ≤ i ∧ i < E + 3 * (w + 1)) := by omega
      have hf65 : ¬ (E + (w + 1) ≤ i ∧ i < E + 2 * (w + 1)) := by omega
      have hf54 : ¬ (E ≤ i ∧ i < E + (w + 1)) := by omega
      rw [f76 i hf76, f65 i hf65, f54 i hf54])
  rw [vrem] at vv6
  rw [vmul, mv] at vv8
  have o5 : ∀ i, E ≤ i → i < E + (w + 1) →
      run [AG.cx Pw (E + 4 * (w + 1)), AG.cx (p + 3 * (w + 1)) (E + 4 * (w + 1))] σ8 i = σ5 i :=
    fun i a b => by rw [s9, ite_f (by omega), f85 i (by omega)]
  have o6 : ∀ i, E + (w + 1) ≤ i → i < E + 2 * (w + 1) →
      run [AG.cx Pw (E + 4 * (w + 1)), AG.cx (p + 3 * (w + 1)) (E + 4 * (w + 1))] σ8 i = σ6 i :=
    fun i a b => by rw [s9, ite_f (by omega), f87 i (by omega), f76 i (by omega)]
  have o7 : ∀ i, E + 2 * (w + 1) ≤ i → i < E + 3 * (w + 1) →
      run [AG.cx Pw (E + 4 * (w + 1)), AG.cx (p + 3 * (w + 1)) (E + 4 * (w + 1))] σ8 i = σ7 i :=
    fun i a b => by rw [s9, ite_f (by omega), f87 i (by omega)]
  have o8 : ∀ i, E + 3 * (w + 1) ≤ i → i < E + 4 * (w + 1) →
      run [AG.cx Pw (E + 4 * (w + 1)), AG.cx (p + 3 * (w + 1)) (E + 4 * (w + 1))] σ8 i = σ8 i :=
    fun i a b => by rw [s9, ite_f (by omega)]
  have hP8 : σ8 Pw = σ Pw := by
    have hPf : ¬ (E + (w + 1) ≤ Pw ∧ Pw < E + 4 * (w + 1)) := by omega
    have hPf4 : ¬ (E ≤ Pw ∧ Pw < E + (w + 1)) := by omega
    have hPf14 : ¬ (p ≤ Pw ∧ Pw < E) := by
      have hpE : p ≤ E := by rw [hE]; unfold eS eM eD; omega
      have hsz : p + euSize w = E + 4 * (w + 1) + 1 := by
        rw [hE]; unfold eS eM eD euSize; omega
      omega
    rw [f85 _ hPf, f54 _ hPf4, fr14 _ hPf14]
  have hT8 : σ8 (E + 4 * (w + 1)) = false := by
    rw [f85 _ (by omega), f54 _ (by omega)]; exact hE0 _ (by omega) (by omega)
  have nz8' : σ8 (p + 3 * (w + 1)) = σ2 (p + 3 * (w + 1)) := by
    rw [nz8, nz6, nz4]
  rw [val_congr (fun i a b => o5 i a b), val_congr (fun i a b => o6 i a (by omega)),
    val_congr (fun i a b => o7 i a (by omega)), val_congr (fun i a b => o8 i a (by omega)),
    s9, ite_t rfl, hP8, hT8, nz8', vv5, vv6, vv7, vv8, nz2]
  unfold euStep
  by_cases h0 : val σ R1b (w + 1) = 0
  · rw [h0, decide_eq_false (by omega)]
    simp
  · rw [decide_eq_true (by omega)]
    obtain ⟨dr, dq⟩ := dv (by omega)
    simp only [ite_true, h0, ite_false, dq, dr]
    refine ⟨trivial, trivial, trivial, trivial, ?_⟩
    try simp

/-- Output registers of one Euclid step, after the four selects and the parity update. -/
private theorem euStep_outputs (R0b R1b U0b U1b Pw Nr w p : Nat) (hL : EIn R0b R1b U0b U1b Pw Nr w p)
    (σ : Asg) (hz : ∀ i, p ≤ i → i < p + euSize w → σ i = false)
    (hNw : val σ Nr (w + 1) ≤ 2 ^ w) (hr1 : val σ R1b (w + 1) ≤ 2 ^ w)
    (hu0 : val σ U0b (w + 1) < val σ Nr (w + 1)) (hu1 : val σ U1b (w + 1) < val σ Nr (w + 1)) :
    val (run (euStepG R0b R1b U0b U1b Pw Nr w p) σ) (eS w p) (w + 1) =
      (euStep (val σ Nr (w + 1)) ⟨val σ R0b (w + 1), val σ R1b (w + 1), val σ U0b (w + 1),
        val σ U1b (w + 1), σ Pw⟩).r0 ∧
    val (run (euStepG R0b R1b U0b U1b Pw Nr w p) σ) (eS w p + (w + 1)) (w + 1) =
      (euStep (val σ Nr (w + 1)) ⟨val σ R0b (w + 1), val σ R1b (w + 1), val σ U0b (w + 1),
        val σ U1b (w + 1), σ Pw⟩).r1 ∧
    val (run (euStepG R0b R1b U0b U1b Pw Nr w p) σ) (eS w p + 2 * (w + 1)) (w + 1) =
      (euStep (val σ Nr (w + 1)) ⟨val σ R0b (w + 1), val σ R1b (w + 1), val σ U0b (w + 1),
        val σ U1b (w + 1), σ Pw⟩).u0 ∧
    val (run (euStepG R0b R1b U0b U1b Pw Nr w p) σ) (eS w p + 3 * (w + 1)) (w + 1) =
      (euStep (val σ Nr (w + 1)) ⟨val σ R0b (w + 1), val σ R1b (w + 1), val σ U0b (w + 1),
        val σ U1b (w + 1), σ Pw⟩).u1 ∧
    run (euStepG R0b R1b U0b U1b Pw Nr w p) σ (eS w p + 4 * (w + 1)) =
      (euStep (val σ Nr (w + 1)) ⟨val σ R0b (w + 1), val σ R1b (w + 1), val σ U0b (w + 1),
        val σ U1b (w + 1), σ Pw⟩).par := by
  obtain ⟨l0, l1, l2, l3, l4, l5⟩ := hL
  have hd := divR_loc w (w + 1) (eD w p)
  have hm := mulRes_loc (w + 1) U0b (w + 1) (eM w p)
  obtain ⟨fr12₀, nz2₀, _, _⟩ := euStep_geq_stage R0b R1b w p l0 l1 σ hz
  obtain ⟨fr13₀, dv₀⟩ := euStep_div_stage R0b R1b w p l0 l1 σ hz hr1
  obtain ⟨fr14₀, mv₀, hE0₀⟩ :=
    euStep_mul_stage R0b R1b U0b U1b Nr w p l0 l1 l2 l3 l5 σ hz hNw hr1 hu0 hu1
  generalize hσ2 : run (geqG R1b p (w + 1) (p + (w + 1))) (run [AG.x p] σ) = σ2
  generalize hσ3 : run (divG R0b R1b w (w + 1) (p + 4 * (w + 1) + 1)) σ2 = σ3
  generalize hσ4 : run (mulLoopG Nr (w + 1) U1b U0b (p + 4 * (w + 1) + 1 + (w + 1)) (w + 1)
    (p + 4 * (w + 1) + 1 + divSize w (w + 1))) σ3 = σ4
  have fr12 : ∀ i, ¬ (p ≤ i ∧ i < p + 4 * (w + 1) + 1) → σ2 i = σ i := by
    intro i hi; rw [← hσ2]; exact fr12₀ i hi
  have nz2 : σ2 (p + 3 * (w + 1)) = decide (1 ≤ val σ R1b (w + 1)) := by
    rw [← hσ2]; exact nz2₀
  have dv : 0 < val σ R1b (w + 1) →
      val σ3 (divR w (w + 1) (p + 4 * (w + 1) + 1)) (w + 1) =
        val σ R0b (w + 1) % val σ R1b (w + 1) ∧
      val σ3 (p + 4 * (w + 1) + 1 + (w + 1)) (w + 1) =
        val σ R0b (w + 1) / val σ R1b (w + 1) := by
    intro h0; rw [← hσ3, ← hσ2]; exact dv₀ h0
  have fr3 : ∀ i, ¬ (p + 4 * (w + 1) + 1 ≤ i ∧ i < p + 4 * (w + 1) + 1 + divSize w (w + 1)) →
      σ3 i = σ2 i := fun i hi => by
    rw [← hσ3]; exact run_frame (divG_writes _ _ _ _ _) σ2 hi
  have fr4 : ∀ i, ¬ (p + 4 * (w + 1) + 1 + divSize w (w + 1) ≤ i ∧
      i < p + 4 * (w + 1) + 1 + divSize w (w + 1) + (w + 1) * stepSize (w + 1)) →
      σ4 i = σ3 i := fun i hi => by
    rw [← hσ4]; exact run_frame (mulLoopG_writes _ _ _ _ _ _ _) σ3 hi
  have hE : eS w p = eS w p := rfl
  have fr14 : ∀ i, ¬ (p ≤ i ∧ i < eS w p) → σ4 i = σ i := by
    intro i hi; rw [← hσ4, ← hσ3, ← hσ2]
    have : eS w p = p + 4 * (w + 1) + 1 + divSize w (w + 1) + (w + 1) * stepSize (w + 1) :=
      euE_def w p
    exact fr14₀ i (by rw [this] at hi; exact hi)
  have mv : val σ4 (mulRes (w + 1) U0b (w + 1) (p + 4 * (w + 1) + 1 + divSize w (w + 1))) (w + 1) =
      (val σ U0b (w + 1) + val σ U1b (w + 1) *
        val σ3 (p + 4 * (w + 1) + 1 + (w + 1)) (w + 1)) % val σ Nr (w + 1) := by
    rw [← hσ4, ← hσ3, ← hσ2]; exact mv₀
  have hE0 : ∀ i, eS w p ≤ i → i < eS w p + 4 * (w + 1) + 1 → σ4 i = false := by
    intro i ha hb; rw [← hσ4, ← hσ3, ← hσ2]
    have hEe := euE_def w p
    exact hE0₀ i (by rw [← hEe]; exact ha) (by rw [← hEe]; exact hb)
  have hrun : run (euStepG R0b R1b U0b U1b Pw Nr w p) σ =
      run [AG.cx Pw (eS w p + 4 * (w + 1)), AG.cx (p + 3 * (w + 1)) (eS w p + 4 * (w + 1))]
        (run (selG (p + 3 * (w + 1))
            (mulRes (w + 1) U0b (w + 1) (p + 4 * (w + 1) + 1 + divSize w (w + 1)))
            U1b (eS w p + 3 * (w + 1)) (w + 1))
          (run (selG (p + 3 * (w + 1)) U1b U0b (eS w p + 2 * (w + 1)) (w + 1))
            (run (selG (p + 3 * (w + 1)) (divR w (w + 1) (p + 4 * (w + 1) + 1)) R1b
                (eS w p + (w + 1)) (w + 1))
              (run (selG (p + 3 * (w + 1)) R1b R0b (eS w p) (w + 1)) σ4)))) := by
    unfold euStepG
    simp only [divQ, run_append, ← hσ2, ← hσ3, ← hσ4]
    unfold eD eM
    rfl
  exact euStep_from_σ4 R0b R1b U0b U1b Pw Nr w p l0 l1 l2 l3 l4 σ σ2 σ3 σ4 (eS w p)
    hd hm fr12 nz2 fr3 fr4 fr14 dv mv hE0 hE hrun

/-- **One extended-Euclid step (proved).**  The five output registers hold `euStep N s` for the
    input state `s = (r₀, r₁, u₀, u₁, P)` read from registers, provided `r₁ ≤ 2^w`,
    `u₀, u₁ < N ≤ 2^w`. -/
theorem euStep_spec (R0b R1b U0b U1b Pw Nr w p : Nat) (hL : EIn R0b R1b U0b U1b Pw Nr w p)
    (σ : Asg) (hz : ∀ i, p ≤ i → i < p + euSize w → σ i = false)
    (hNw : val σ Nr (w + 1) ≤ 2 ^ w) (hr1 : val σ R1b (w + 1) ≤ 2 ^ w)
    (hu0 : val σ U0b (w + 1) < val σ Nr (w + 1)) (hu1 : val σ U1b (w + 1) < val σ Nr (w + 1)) :
    (∀ i, ¬ (p ≤ i ∧ i < p + euSize w) → run (euStepG R0b R1b U0b U1b Pw Nr w p) σ i = σ i) ∧
    val (run (euStepG R0b R1b U0b U1b Pw Nr w p) σ) (eS w p) (w + 1) =
      (euStep (val σ Nr (w + 1)) ⟨val σ R0b (w + 1), val σ R1b (w + 1), val σ U0b (w + 1),
        val σ U1b (w + 1), σ Pw⟩).r0 ∧
    val (run (euStepG R0b R1b U0b U1b Pw Nr w p) σ) (eS w p + (w + 1)) (w + 1) =
      (euStep (val σ Nr (w + 1)) ⟨val σ R0b (w + 1), val σ R1b (w + 1), val σ U0b (w + 1),
        val σ U1b (w + 1), σ Pw⟩).r1 ∧
    val (run (euStepG R0b R1b U0b U1b Pw Nr w p) σ) (eS w p + 2 * (w + 1)) (w + 1) =
      (euStep (val σ Nr (w + 1)) ⟨val σ R0b (w + 1), val σ R1b (w + 1), val σ U0b (w + 1),
        val σ U1b (w + 1), σ Pw⟩).u0 ∧
    val (run (euStepG R0b R1b U0b U1b Pw Nr w p) σ) (eS w p + 3 * (w + 1)) (w + 1) =
      (euStep (val σ Nr (w + 1)) ⟨val σ R0b (w + 1), val σ R1b (w + 1), val σ U0b (w + 1),
        val σ U1b (w + 1), σ Pw⟩).u1 ∧
    run (euStepG R0b R1b U0b U1b Pw Nr w p) σ (eS w p + 4 * (w + 1)) =
      (euStep (val σ Nr (w + 1)) ⟨val σ R0b (w + 1), val σ R1b (w + 1), val σ U0b (w + 1),
        val σ U1b (w + 1), σ Pw⟩).par :=
  ⟨fun i hi => run_frame (euStepG_writes _ _ _ _ _ _ _ _) σ hi,
    euStep_outputs R0b R1b U0b U1b Pw Nr w p hL σ hz hNw hr1 hu0 hu1⟩

end Arith
end Stage4
end PvsBQP
