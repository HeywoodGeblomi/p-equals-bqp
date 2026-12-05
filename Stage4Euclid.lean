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

set_option maxHeartbeats 4000000 in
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
        val σ U1b (w + 1), σ Pw⟩).par := by
  refine ⟨fun i hi => run_frame (euStepG_writes _ _ _ _ _ _ _ _) σ hi, ?_⟩
  obtain ⟨l0, l1, l2, l3, l4, l5⟩ := hL
  have hd := divR_loc w (w + 1) (eD w p)
  have hm := mulRes_loc (w + 1) U0b (w + 1) (eM w p)
  have h2N : 2 * val σ Nr (w + 1) ≤ 2 ^ (w + 1) := by rw [Nat.pow_succ]; omega
  unfold Out at *
  unfold eS eM eD euSize at *
  unfold euStepG
  simp only [divQ, run_append, eS, eM, eD]
  -- the constant one
  have s1 : ∀ i, run [AG.x p] σ i = if i = p then !σ i else σ i := fun i => rfl
  have v1 := val_one_at σ p w (fun i a b => hz i a (by omega))
  generalize hσ1 : run [AG.x p] σ = σ1 at s1 v1
  have fr1 : ∀ i, i ≠ p → σ1 i = σ i := fun i h => by rw [s1, ite_f h]
  -- nz = [1 ≤ r₁]
  obtain ⟨fr2, nz2, _⟩ := geq_spec R1b p (w + 1) (p + (w + 1)) σ1 (by unfold Out geqSize; omega)
    (by unfold Out geqSize; omega)
    (fun i a b => by unfold geqSize at b; rw [fr1 i (by omega)]; exact hz i (by omega) (by omega))
  rw [v1, val_congr (fun i a b => fr1 i (by omega)) ] at nz2
  rw [show p + (w + 1) + 2 * (w + 1) = p + 3 * (w + 1) by omega] at nz2
  generalize hσ2 : run (geqG R1b p (w + 1) (p + (w + 1))) σ1 = σ2 at fr2 nz2
  have fr12 : ∀ i, ¬ (p ≤ i ∧ i < p + 4 * (w + 1) + 1) → σ2 i = σ i := fun i h => by
    rw [fr2 i (by unfold geqSize; omega), fr1 i (by omega)]
  -- division
  have dv := fun (h0 : 0 < val σ2 R1b (w + 1)) => (div_spec R0b R1b w (w + 1) (p + 4 * (w + 1) + 1) σ2
    (by unfold Out; omega) (by unfold Out; omega)
    (fun i a b => by rw [fr12 i (by omega)]; exact hz i (by omega) (by omega)) h0
    (by rw [val_congr (fun i a b => fr12 i (by omega))]; exact hr1)).2
  have fr3 : ∀ i, ¬ (p + 4 * (w + 1) + 1 ≤ i ∧ i < p + 4 * (w + 1) + 1 + divSize w (w + 1)) →
      run (divG R0b R1b w (w + 1) (p + 4 * (w + 1) + 1)) σ2 i = σ2 i :=
    fun i h => run_frame (divG_writes _ _ _ _ _) σ2 h
  unfold divQ at dv
  generalize hσ3 : run (divG R0b R1b w (w + 1) (p + 4 * (w + 1) + 1)) σ2 = σ3 at dv fr3
  have fr13 : ∀ i, ¬ (p ≤ i ∧ i < p + 4 * (w + 1) + 1 + divSize w (w + 1)) → σ3 i = σ i :=
    fun i h => by rw [fr3 i (by omega), fr12 i (by omega)]
  have vN3 : val σ3 Nr (w + 1) = val σ Nr (w + 1) := val_congr (fun i a b => fr13 i (by omega))
  have vU03 : val σ3 U0b (w + 1) = val σ U0b (w + 1) := val_congr (fun i a b => fr13 i (by omega))
  have vU13 : val σ3 U1b (w + 1) = val σ U1b (w + 1) := val_congr (fun i a b => fr13 i (by omega))
  -- (u₀ + u₁ q) mod N
  have mv := mulLoop_spec Nr (w + 1) U1b U0b (p + 4 * (w + 1) + 1 + (w + 1)) (w + 1)
    (p + 4 * (w + 1) + 1 + divSize w (w + 1)) σ3 (by unfold Out; omega) (by unfold Out; omega)
    (by unfold Out; unfold divSize at *; omega) (by unfold Out; omega)
    (fun i a b => by rw [fr13 i (by omega)]; exact hz i (by omega) (by omega))
    (by rw [vU13, vN3]; exact hu1) (by rw [vU03, vN3]; exact hu0) (by rw [vN3]; exact h2N)
  rw [vN3, vU03, vU13] at mv
  have fr4 : ∀ i, ¬ (p + 4 * (w + 1) + 1 + divSize w (w + 1) ≤ i ∧
      i < p + 4 * (w + 1) + 1 + divSize w (w + 1) + (w + 1) * stepSize (w + 1)) →
      run (mulLoopG Nr (w + 1) U1b U0b (p + 4 * (w + 1) + 1 + (w + 1)) (w + 1)
        (p + 4 * (w + 1) + 1 + divSize w (w + 1))) σ3 i = σ3 i :=
    fun i h => run_frame (mulLoopG_writes _ _ _ _ _ _ _) σ3 h
  generalize hσ4 : run (mulLoopG Nr (w + 1) U1b U0b (p + 4 * (w + 1) + 1 + (w + 1)) (w + 1)
    (p + 4 * (w + 1) + 1 + divSize w (w + 1))) σ3 = σ4 at mv fr4
  -- shorthand for the output base
  generalize hE : p + 4 * (w + 1) + 1 + divSize w (w + 1) + (w + 1) * stepSize (w + 1) = E at *
  have fr14 : ∀ i, ¬ (p ≤ i ∧ i < E) → σ4 i = σ i := fun i h => by
    rw [fr4 i (by omega), fr13 i (by omega)]
  have hE0 : ∀ i, E ≤ i → i < E + 4 * (w + 1) + 1 → σ4 i = false := fun i a b => by
    rw [fr14 i (by omega)]; exact hz i (by omega) (by omega)
  -- the four selects
  have sp5 := selG_spec (p + 3 * (w + 1)) R1b R0b E (w + 1) (by omega) (by omega) (by omega) (by omega)
  have vv5 := selG_val (p + 3 * (w + 1)) R1b R0b E (w + 1) (by omega) (by omega) (by omega) (by omega) σ4
    (fun i a b => hE0 i a (by omega))
  generalize hσ5 : run (selG (p + 3 * (w + 1)) R1b R0b E (w + 1)) σ4 = σ5 at vv5
  have sp6 := selG_spec (p + 3 * (w + 1)) (divR w (w + 1) (p + 4 * (w + 1) + 1)) R1b (E + (w + 1)) (w + 1)
    (by omega) (by omega) (by omega) (by omega)
  have vv6 := selG_val (p + 3 * (w + 1)) (divR w (w + 1) (p + 4 * (w + 1) + 1)) R1b (E + (w + 1)) (w + 1)
    (by omega) (by omega) (by omega) (by omega) σ5
    (fun i a b => by rw [← hσ5, sp5, ite_f (by omega)]; exact hE0 i (by omega) (by omega))
  generalize hσ6 : run (selG (p + 3 * (w + 1)) (divR w (w + 1) (p + 4 * (w + 1) + 1)) R1b (E + (w + 1))
    (w + 1)) σ5 = σ6 at vv6
  have sp7 := selG_spec (p + 3 * (w + 1)) U1b U0b (E + 2 * (w + 1)) (w + 1) (by omega) (by omega)
    (by omega) (by omega)
  have vv7 := selG_val (p + 3 * (w + 1)) U1b U0b (E + 2 * (w + 1)) (w + 1) (by omega) (by omega)
    (by omega) (by omega) σ6
    (fun i a b => by rw [← hσ6, sp6, ite_f (by omega), ← hσ5, sp5, ite_f (by omega)];
                     exact hE0 i (by omega) (by omega))
  generalize hσ7 : run (selG (p + 3 * (w + 1)) U1b U0b (E + 2 * (w + 1)) (w + 1)) σ6 = σ7 at vv7
  have hm' : (mulRes (w + 1) U0b (w + 1) (p + 4 * (w + 1) + 1 + divSize w (w + 1)) + (w + 1) ≤
      E + 3 * (w + 1) ∨ E + 3 * (w + 1) + (w + 1) ≤ mulRes (w + 1) U0b (w + 1)
        (p + 4 * (w + 1) + 1 + divSize w (w + 1))) := by omega
  have sp8 := selG_spec (p + 3 * (w + 1)) (mulRes (w + 1) U0b (w + 1) (p + 4 * (w + 1) + 1 + divSize w (w + 1)))
    U1b (E + 3 * (w + 1)) (w + 1) hm' (by omega) (by omega) (by omega)
  have vv8 := selG_val (p + 3 * (w + 1)) (mulRes (w + 1) U0b (w + 1) (p + 4 * (w + 1) + 1 + divSize w (w + 1)))
    U1b (E + 3 * (w + 1)) (w + 1) hm' (by omega) (by omega) (by omega) σ7
    (fun i a b => by rw [← hσ7, sp7, ite_f (by omega), ← hσ6, sp6, ite_f (by omega), ← hσ5, sp5,
                          ite_f (by omega)]; exact hE0 i (by omega) (by omega))
  generalize hσ8 : run (selG (p + 3 * (w + 1)) (mulRes (w + 1) U0b (w + 1)
    (p + 4 * (w + 1) + 1 + divSize w (w + 1))) U1b (E + 3 * (w + 1)) (w + 1)) σ7 = σ8 at vv8
  have s9 : ∀ i, run [AG.cx Pw (E + 4 * (w + 1)), AG.cx (p + 3 * (w + 1)) (E + 4 * (w + 1))] σ8 i =
      if i = E + 4 * (w + 1) then ((σ8 i ^^ σ8 Pw) ^^ σ8 (p + 3 * (w + 1))) else σ8 i := by
    intro i
    show (AG.cx (p + 3 * (w + 1)) (E + 4 * (w + 1))).step ((AG.cx Pw (E + 4 * (w + 1))).step σ8) i = _
    simp only [AG.step]
    by_cases h : i = E + 4 * (w + 1)
    · rw [ite_t h, ite_t h, ite_t h, ite_f (by omega)]
    · rw [ite_f h, ite_f h, ite_f h]
  -- frames of the later stages
  have f85 : ∀ i, ¬ (E + (w + 1) ≤ i ∧ i < E + 4 * (w + 1)) → σ8 i = σ5 i := fun i h => by
    rw [← hσ8, sp8, ite_f (by omega), ← hσ7, sp7, ite_f (by omega), ← hσ6, sp6, ite_f (by omega)]
  have f54 : ∀ i, ¬ (E ≤ i ∧ i < E + (w + 1)) → σ5 i = σ4 i := fun i h => by
    rw [← hσ5, sp5, ite_f h]
  have nz8 : σ8 (p + 3 * (w + 1)) = σ2 (p + 3 * (w + 1)) := by
    rw [f85 _ (by omega), f54 _ (by omega), fr4 _ (by omega), fr3 _ (by omega)]
  have nz4 : σ4 (p + 3 * (w + 1)) = σ2 (p + 3 * (w + 1)) := by
    rw [fr4 _ (by omega), fr3 _ (by omega)]
  have nz5 : σ5 (p + 3 * (w + 1)) = σ2 (p + 3 * (w + 1)) := by rw [f54 _ (by omega), nz4]
  have nz6 : σ6 (p + 3 * (w + 1)) = σ2 (p + 3 * (w + 1)) := by
    rw [← hσ6, sp6, ite_f (by omega), nz5]
  have nz7 : σ7 (p + 3 * (w + 1)) = σ2 (p + 3 * (w + 1)) := by
    rw [← hσ7, sp7, ite_f (by omega), nz6]
  rw [nz4] at vv5
  rw [nz5] at vv6
  rw [nz6] at vv7
  rw [nz7] at vv8
  -- input values seen at each stage
  have vin4 : ∀ b, b + (w + 1) ≤ p ∨ p + (E - p + 4 * (w + 1) + 1) ≤ b →
      val σ4 b (w + 1) = val σ b (w + 1) := fun b hb => val_congr (fun i a c => fr14 i (by omega))
  have vin5 : ∀ b, b + (w + 1) ≤ p ∨ p + (E - p + 4 * (w + 1) + 1) ≤ b →
      val σ5 b (w + 1) = val σ b (w + 1) := fun b hb => by
    rw [← vin4 b hb]; exact val_congr (fun i a c => f54 i (by omega))
  have vin6 : ∀ b, b + (w + 1) ≤ p ∨ p + (E - p + 4 * (w + 1) + 1) ≤ b →
      val σ6 b (w + 1) = val σ b (w + 1) := fun b hb => by
    rw [← vin5 b hb]; exact val_congr (fun i a c => by rw [← hσ6, sp6, ite_f (by omega)])
  have vin7 : ∀ b, b + (w + 1) ≤ p ∨ p + (E - p + 4 * (w + 1) + 1) ≤ b →
      val σ7 b (w + 1) = val σ b (w + 1) := fun b hb => by
    rw [← vin6 b hb]; exact val_congr (fun i a c => by rw [← hσ7, sp7, ite_f (by omega)])
  rw [vin4 R1b (by omega), vin4 R0b (by omega)] at vv5
  rw [vin5 R1b (by omega)] at vv6
  rw [vin6 U1b (by omega), vin6 U0b (by omega)] at vv7
  rw [vin7 U1b (by omega)] at vv8
  -- remainder and product values carried to σ5, σ7
  have vrem : val σ5 (divR w (w + 1) (p + 4 * (w + 1) + 1)) (w + 1) =
      val σ3 (divR w (w + 1) (p + 4 * (w + 1) + 1)) (w + 1) :=
    val_congr (fun i a c => by rw [f54 i (by omega), fr4 i (by omega)])
  have vq : val σ3 (p + 4 * (w + 1) + 1 + (w + 1)) (w + 1) =
      val σ3 (p + 4 * (w + 1) + 1 + (w + 1)) (w + 1) := rfl
  have vmul : val σ7 (mulRes (w + 1) U0b (w + 1) (p + 4 * (w + 1) + 1 + divSize w (w + 1))) (w + 1) =
      val σ4 (mulRes (w + 1) U0b (w + 1) (p + 4 * (w + 1) + 1 + divSize w (w + 1))) (w + 1) :=
    val_congr (fun i a c => by
      rw [← hσ7, sp7, ite_f (by omega), ← hσ6, sp6, ite_f (by omega), f54 i (by omega)])
  rw [vrem] at vv6
  rw [vmul, mv] at vv8
  have vr12 : val σ2 R1b (w + 1) = val σ R1b (w + 1) := val_congr (fun i a c => fr12 i (by omega))
  have vr02 : val σ2 R0b (w + 1) = val σ R0b (w + 1) := val_congr (fun i a c => fr12 i (by omega))
  rw [vr12, vr02] at dv
  -- outputs at σ9
  have o5 : ∀ i, E ≤ i → i < E + (w + 1) →
      run [AG.cx Pw (E + 4 * (w + 1)), AG.cx (p + 3 * (w + 1)) (E + 4 * (w + 1))] σ8 i = σ5 i :=
    fun i a b => by rw [s9, ite_f (by omega), f85 i (by omega)]
  have o6 : ∀ i, E + (w + 1) ≤ i → i < E + 2 * (w + 1) →
      run [AG.cx Pw (E + 4 * (w + 1)), AG.cx (p + 3 * (w + 1)) (E + 4 * (w + 1))] σ8 i = σ6 i :=
    fun i a b => by rw [s9, ite_f (by omega), ← hσ8, sp8, ite_f (by omega), ← hσ7, sp7, ite_f (by omega)]
  have o7 : ∀ i, E + 2 * (w + 1) ≤ i → i < E + 3 * (w + 1) →
      run [AG.cx Pw (E + 4 * (w + 1)), AG.cx (p + 3 * (w + 1)) (E + 4 * (w + 1))] σ8 i = σ7 i :=
    fun i a b => by rw [s9, ite_f (by omega), ← hσ8, sp8, ite_f (by omega)]
  have o8 : ∀ i, E + 3 * (w + 1) ≤ i → i < E + 4 * (w + 1) →
      run [AG.cx Pw (E + 4 * (w + 1)), AG.cx (p + 3 * (w + 1)) (E + 4 * (w + 1))] σ8 i = σ8 i :=
    fun i a b => by rw [s9, ite_f (by omega)]
  have hP8 : σ8 Pw = σ Pw := by
    rw [f85 _ (by omega), f54 _ (by omega), fr14 _ (by omega)]
  have hT8 : σ8 (E + 4 * (w + 1)) = false := by
    rw [f85 _ (by omega), f54 _ (by omega)]; exact hE0 _ (by omega) (by omega)
  rw [val_congr (fun i a b => o5 i a b), val_congr (fun i a b => o6 i a (by omega)),
    val_congr (fun i a b => o7 i a (by omega)), val_congr (fun i a b => o8 i a (by omega)),
    s9, ite_t rfl, hP8, hT8, nz8, vv5, vv6, vv7, vv8, nz2]
  unfold euStep
  by_cases h0 : val σ R1b (w + 1) = 0
  · rw [h0, decide_eq_false (by omega)]
    simp
  · rw [decide_eq_true (by omega)]
    obtain ⟨dr, dq⟩ := dv (by omega)
    have hq3 : val σ3 (p + 4 * (w + 1) + 1 + (w + 1)) (w + 1) = val σ R0b (w + 1) / val σ R1b (w + 1) := dq
    simp only [ite_true, h0, ite_false, hq3, dr]
    refine ⟨trivial, trivial, trivial, trivial, ?_⟩
    try simp

end Arith
end Stage4
end PvsBQP
