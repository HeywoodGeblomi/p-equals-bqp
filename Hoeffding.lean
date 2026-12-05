import ShorAnalytic

/-!
# Stage 3: a purely rational Hoeffding-type tail bound (`HoeffdingRational`), PROVED

This file proves `HoeffdingRational F` (stated, open, in `ShorAnalytic`) for EVERY ordered
field `F` (in particular `Rat`), with no `exp`, no logarithms and no real analysis:

  `0 ≤ p ≤ 1`, `0 < δ ≤ 1/2`, `f` a `[0,1]`-valued weight supported where
  `|k - S p| ≥ S δ`  ⟹  `E_{X ~ Bin(S,p)}[f(X)] ≤ 2 (1 - δ²)^S`.

## Method (rational Chernoff with an AM–GM certificate)

For a target mean `a ∈ (0,1)` put `b = 1 - a`, `q = 1 - p` and the RATIONAL tilt
  `u = 2a/(a+p)`,  `v = 2b/(b+q)`,  weight `g(k) = u^k v^(S-k)`.
* `E[g(X)] = (q v + p u)^S` exactly (`bexp_weight`), and
  `(a+p)(b+q) · (q v + p u) = (a+p)(b+q) - (a-p)²` with `0 < (a+p)(b+q) ≤ 1`
  (the two factors sum to 2), so `q v + p u ≤ 1 - (a-p)²` (`chernoff_side`).
* `g(k) ≥ 1` whenever `k ≤ S` and `(a-p)(k - S a) ≥ 0`: indeed `a/u + b/v = 1`, hence
  `k/u + (S-k)/v - S = (k - S a)(1/u - 1/v)` and `1/u - 1/v = (p-a)/(2ab)`, so
  `k/u + (S-k)/v ≤ S`, and the n-term AM–GM inequality (`amgm`, proved here by induction
  from the homogeneous Bernoulli inequality `μ^n((n+1)m - nμ) ≤ m^(n+1)`) gives
  `u^{-k} v^{-(S-k)} ≤ 1`.
Taking `a = p + δ` (upper tail) and `a = p - δ` (lower tail), plus the degenerate
boundary cases `p ± δ ∈ {0, 1}` (handled with the exact weights `0^(S-k)` / `0^k`) and the
empty cases, and adding the two one-sided weights, gives the two-sided bound.

Consequence (also proved, `estimate_failure_hoeffding`): with `δ = 1/16`, each Kitaev
estimate fails with probability `≤ 2 (255/256)^S`; this is `≤ ε` once
`(256/255)^S ≥ 2/ε`, i.e. for `S = O(log(1/ε))` shots, so `S = O(log L)` shots per estimate
suffice for a union bound over the `2L` estimates (`union_bound_hoeffding`).

Nothing here is axiomatized; no placeholder proofs.
-/

open Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false

namespace PvsBQP
namespace Analytic

section Hoeffding

variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F]
  [OrderedRing F]

/-! ### Small power lemmas -/

theorem hpow_nonneg {x : F} (h : 0 ≤ x) : ∀ n : Nat, 0 ≤ x ^ n
  | 0 => by rw [Semiring.pow_zero]; exact OrderedRing.zero_le_one
  | n + 1 => by rw [Semiring.pow_succ]; exact OrderedRing.mul_nonneg (hpow_nonneg h n) h

theorem hpow_le_pow {x y : F} (h0 : 0 ≤ x) (h : x ≤ y) : ∀ n : Nat, x ^ n ≤ y ^ n
  | 0 => by rw [Semiring.pow_zero, Semiring.pow_zero]; grind
  | n + 1 => by
    rw [Semiring.pow_succ, Semiring.pow_succ]
    have ih := hpow_le_pow h0 h n
    have h1 := OrderedRing.mul_le_mul_of_nonneg_right ih h0
    have h2 := OrderedRing.mul_le_mul_of_nonneg_left h (hpow_nonneg (x := y) (by grind) n)
    grind

theorem hmul_pow (x y : F) : ∀ n : Nat, (x * y) ^ n = x ^ n * y ^ n
  | 0 => by rw [Semiring.pow_zero, Semiring.pow_zero, Semiring.pow_zero]; grind
  | n + 1 => by
    rw [Semiring.pow_succ, Semiring.pow_succ, Semiring.pow_succ, hmul_pow x y n]; grind

theorem hone_pow : ∀ n : Nat, (1 : F) ^ n = 1
  | 0 => by rw [Semiring.pow_zero]
  | n + 1 => by rw [Semiring.pow_succ, hone_pow n]; grind

theorem hzero_pow_succ (n : Nat) : (0 : F) ^ (n + 1) = 0 := by
  rw [Semiring.pow_succ]; grind

/-! ### `bexp` only reads `f` on `0..S` -/

theorem bexp_congr (p : F) : ∀ (S : Nat) (f g : Nat → F), (∀ k, k ≤ S → f k = g k) →
    bexp p S f = bexp p S g
  | 0, f, g, h => h 0 (Nat.le_refl 0)
  | S + 1, f, g, h => by
    simp only [bexp]
    rw [bexp_congr p S f g (fun k hk => h k (by omega)),
      bexp_congr p S (fun k => f (k + 1)) (fun k => g (k + 1)) (fun k hk => h (k + 1) (by omega))]

theorem bexp_mono_le {p : F} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : ∀ (S : Nat) (f g : Nat → F),
    (∀ k, k ≤ S → f k ≤ g k) → bexp p S f ≤ bexp p S g
  | 0, f, g, h => h 0 (Nat.le_refl 0)
  | S + 1, f, g, h => by
    simp only [bexp]
    have hq : 0 ≤ 1 - p := by grind
    have a1 := OrderedRing.mul_le_mul_of_nonneg_left
      (bexp_mono_le hp0 hp1 S f g (fun k hk => h k (by omega))) hq
    have a2 := OrderedRing.mul_le_mul_of_nonneg_left
      (bexp_mono_le hp0 hp1 S (fun k => f (k + 1)) (fun k => g (k + 1))
        (fun k hk => h (k + 1) (by omega))) hp0
    grind

/-- Exact expectation of the exponential tilt: `E[u^X v^(S-X)] = (q v + p u)^S`. -/
theorem bexp_weight (p u v : F) : ∀ S : Nat,
    bexp p S (fun k => u ^ k * v ^ (S - k)) = ((1 - p) * v + p * u) ^ S
  | 0 => by
    simp only [bexp, Nat.sub_self, Semiring.pow_zero]; grind
  | S + 1 => by
    simp only [bexp]
    have e1 := bexp_congr p S (fun k => u ^ k * v ^ (S + 1 - k))
      (fun k => v * (u ^ k * v ^ (S - k)))
      (fun k hk => by
        show u ^ k * v ^ (S + 1 - k) = v * (u ^ k * v ^ (S - k))
        rw [show S + 1 - k = (S - k) + 1 by omega, Semiring.pow_succ]; grind)
    have e2 := bexp_congr p S (fun k => u ^ (k + 1) * v ^ (S + 1 - (k + 1)))
      (fun k => u * (u ^ k * v ^ (S - k)))
      (fun k hk => by
        show u ^ (k + 1) * v ^ (S + 1 - (k + 1)) = u * (u ^ k * v ^ (S - k))
        rw [show S + 1 - (k + 1) = S - k by omega, Semiring.pow_succ]; grind)
    rw [e1, e2, bexp_smul, bexp_smul, bexp_weight p u v S, Semiring.pow_succ]
    grind

/-! ### AM–GM over an ordered field -/

def psum (a : Nat → F) : Nat → F
  | 0 => 0
  | n + 1 => psum a n + a n

def pprod (a : Nat → F) : Nat → F
  | 0 => 1
  | n + 1 => pprod a n * a n

theorem psum_nonneg (a : Nat → F) : ∀ n, (∀ i, i < n → 0 ≤ a i) → 0 ≤ psum a n
  | 0, _ => by simp only [psum]; grind
  | n + 1, h => by
    simp only [psum]
    have := psum_nonneg a n (fun i hi => h i (by omega))
    have := h n (by omega)
    grind

/-- Homogeneous Bernoulli inequality: `μ^n ((n+1) m - n μ) ≤ m^(n+1)` for `μ, m ≥ 0`. -/
theorem bern_hom {μ m : F} (hμ : 0 ≤ μ) (hm : 0 ≤ m) : ∀ n : Nat,
    μ ^ n * (((n : F) + 1) * m - (n : F) * μ) ≤ m ^ (n + 1)
  | 0 => by
    rw [Semiring.pow_zero, Semiring.pow_succ, Semiring.pow_zero, Semiring.natCast_zero]; grind
  | n + 1 => by
    have ih := bern_hom hμ hm n
    rw [natCast_succ']
    have hN : (0 : F) ≤ (n : F) := OrderedRing.natCast_nonneg
    have hsq : (0 : F) ≤ ((n : F) + 1) * (m - μ) ^ 2 :=
      OrderedRing.mul_nonneg (by grind) OrderedRing.sq_nonneg
    have hk := OrderedRing.mul_nonneg (hpow_nonneg hμ n) hsq
    have hm' := OrderedRing.mul_le_mul_of_nonneg_left ih hm
    have e1 : μ ^ (n + 1) = μ ^ n * μ := Semiring.pow_succ μ n
    have e2 : m ^ (n + 1 + 1) = m ^ (n + 1) * m := Semiring.pow_succ m (n + 1)
    rw [e1, e2]
    grind

/-- AM–GM: nonnegative `a_0..a_{n-1}` with `Σ a_i ≤ n m` (`m ≥ 0`) have `Π a_i ≤ m^n`. -/
theorem amgm : ∀ (n : Nat) (a : Nat → F) (m : F), 0 ≤ m → (∀ i, i < n → 0 ≤ a i) →
    psum a n ≤ (n : F) * m → pprod a n ≤ m ^ n
  | 0, a, m, _, _, _ => by simp only [pprod, Semiring.pow_zero]; grind
  | n + 1, a, m, hm, ha, hs => by
    simp only [psum, pprod] at hs ⊢
    rw [natCast_succ'] at hs
    have hs0 := psum_nonneg a n (fun i hi => ha i (by omega))
    have han := ha n (by omega)
    have hN : (0 : F) ≤ (n : F) := OrderedRing.natCast_nonneg
    -- the mean of the first `n` terms
    obtain ⟨μ, hμ0, hμ⟩ : ∃ μ : F, 0 ≤ μ ∧ psum a n = (n : F) * μ := by
      by_cases hn : n = 0
      · subst hn; refine ⟨0, by grind, ?_⟩; simp only [psum]; rw [Semiring.natCast_zero]; grind
      · have hNp : (0 : F) < (n : F) := OrderedRing.pos_natCast_of_pos n (by omega)
        refine ⟨psum a n * (n : F)⁻¹, ?_, ?_⟩
        · exact OrderedRing.mul_nonneg hs0
            (Field.IsOrdered.inv_nonneg_iff.mpr (by grind))
        · grind
    have ih := amgm n a μ hμ0 (fun i hi => ha i (by omega)) (by grind)
    have hb := bern_hom hμ0 hm n
    have h1 := OrderedRing.mul_le_mul_of_nonneg_right ih han
    have h2 := OrderedRing.mul_le_mul_of_nonneg_left
      (show a n ≤ ((n : F) + 1) * m - (n : F) * μ by grind) (hpow_nonneg hμ0 n)
    grind

/-- Two-valued sums/products: first `k` entries `x`, then `y`. -/
theorem psum_two (x y : F) (k : Nat) : ∀ n, k ≤ n →
    psum (fun i => if i < k then x else y) n = (k : F) * x + ((n - k : Nat) : F) * y := by
  have pre : ∀ n, n ≤ k → psum (fun i => if i < k then x else y) n = (n : F) * x := by
    intro n
    induction n with
    | zero => intro _; simp only [psum]; rw [Semiring.natCast_zero]; grind
    | succ n ih =>
      intro hn
      simp only [psum]
      rw [ih (by omega), natCast_succ']; simp only [show n < k by omega, ↓reduceIte]; grind
  intro n
  induction n with
  | zero =>
    intro hk
    have : k = 0 := by omega
    subst this
    simp only [psum, Nat.sub_self]; rw [Semiring.natCast_zero]; grind
  | succ n ih =>
    intro hk
    by_cases hkn : k ≤ n
    · simp only [psum]
      simp only [show ¬ n < k by omega, ↓reduceIte]
      rw [ih hkn, show n + 1 - k = (n - k) + 1 by omega, natCast_succ']
      grind
    · have : k = n + 1 := by omega
      subst this
      rw [pre (n + 1) (Nat.le_refl _), Nat.sub_self, Semiring.natCast_zero]; grind

theorem pprod_two (x y : F) (k : Nat) : ∀ n, k ≤ n →
    pprod (fun i => if i < k then x else y) n = x ^ k * y ^ (n - k) := by
  have pre : ∀ n, n ≤ k → pprod (fun i => if i < k then x else y) n = x ^ n := by
    intro n
    induction n with
    | zero => intro _; simp only [pprod]; rw [Semiring.pow_zero]
    | succ n ih =>
      intro hn
      simp only [pprod]
      simp only [show n < k by omega, ↓reduceIte]; rw [ih (by omega), Semiring.pow_succ]
  intro n
  induction n with
  | zero =>
    intro hk
    have : k = 0 := by omega
    subst this
    simp only [pprod, Nat.sub_self, Semiring.pow_zero]; grind
  | succ n ih =>
    intro hk
    by_cases hkn : k ≤ n
    · simp only [pprod]
      simp only [show ¬ n < k by omega, ↓reduceIte]
      rw [ih hkn, show n + 1 - k = (n - k) + 1 by omega, Semiring.pow_succ y (n - k)]
      grind
    · have : k = n + 1 := by omega
      subst this
      rw [pre (n + 1) (Nat.le_refl _), Nat.sub_self, Semiring.pow_zero]; grind

/-- If `k/u + (S-k)/v ≤ S` (`u, v > 0`, `k ≤ S`) then `u^k v^(S-k) ≥ 1`. -/
theorem weight_ge_one {u v : F} (hu : 0 < u) (hv : 0 < v) (S k : Nat) (hk : k ≤ S)
    (h : (k : F) * u⁻¹ + ((S - k : Nat) : F) * v⁻¹ ≤ (S : F)) : 1 ≤ u ^ k * v ^ (S - k) := by
  have hx : 0 ≤ u⁻¹ := Field.IsOrdered.inv_nonneg_iff.mpr (by grind)
  have hy : 0 ≤ v⁻¹ := Field.IsOrdered.inv_nonneg_iff.mpr (by grind)
  have hQ := amgm S (fun i => if i < k then u⁻¹ else v⁻¹) 1 OrderedRing.zero_le_one
    (fun i _ => by by_cases hi : i < k <;> simp only [hi, ↓reduceIte] <;> assumption)
    (by rw [psum_two _ _ k S hk]; grind)
  rw [pprod_two _ _ k S hk, hone_pow] at hQ
  have hprod : (u ^ k * v ^ (S - k)) * (u⁻¹ ^ k * v⁻¹ ^ (S - k)) = 1 := by
    have e1 : u ^ k * u⁻¹ ^ k = 1 := by
      rw [← hmul_pow, show u * u⁻¹ = 1 by grind, hone_pow]
    have e2 : v ^ (S - k) * v⁻¹ ^ (S - k) = 1 := by
      rw [← hmul_pow, show v * v⁻¹ = 1 by grind, hone_pow]
    grind
  have hP : 0 ≤ u ^ k * v ^ (S - k) :=
    OrderedRing.mul_nonneg (hpow_nonneg (by grind) k) (hpow_nonneg (by grind) (S - k))
  have := OrderedRing.mul_le_mul_of_nonneg_left hQ hP
  grind

/-! ### One-sided rational Chernoff bound -/

/-- For a target mean `0 < a < 1`: a nonnegative weight that is `≥ 1` on the tail
    `{k ≤ S : (a - p)(k - S a) ≥ 0}` and has expectation `≤ (1 - (a - p)²)^S`. -/
theorem chernoff_side {p a : F} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ha0 : 0 < a) (ha1 : a < 1)
    (S : Nat) : ∃ g : Nat → F, (∀ k, 0 ≤ g k) ∧
      (∀ k, k ≤ S → 0 ≤ (a - p) * ((k : F) - (S : F) * a) → 1 ≤ g k) ∧
      bexp p S g ≤ (1 - (a - p) ^ 2) ^ S := by
  have hD1 : 0 < a + p := by grind
  have hD2 : 0 < (1 - a) + (1 - p) := by grind
  have hb : 0 < 1 - a := by grind
  let u : F := 2 * a / (a + p)
  let v : F := 2 * (1 - a) / ((1 - a) + (1 - p))
  have hu : 0 < u := by
    show 0 < 2 * a / (a + p)
    rw [Field.div_eq_mul_inv]
    exact OrderedRing.mul_pos (by grind) (Field.IsOrdered.inv_pos_iff.mpr hD1)
  have hv : 0 < v := by
    show 0 < 2 * (1 - a) / ((1 - a) + (1 - p))
    rw [Field.div_eq_mul_inv]
    exact OrderedRing.mul_pos (by grind) (Field.IsOrdered.inv_pos_iff.mpr hD2)
  refine ⟨fun k => u ^ k * v ^ (S - k), ?_, ?_, ?_⟩
  · intro k
    exact OrderedRing.mul_nonneg (hpow_nonneg (by grind) k) (hpow_nonneg (by grind) (S - k))
  · intro k hk hreg
    apply weight_ge_one hu hv S k hk
    have hcast : ((S - k : Nat) : F) = (S : F) - (k : F) := by
      have := Semiring.natCast_add (α := F) (S - k) k
      rw [show S - k + k = S by omega] at this
      grind
    rw [hcast]
    -- `k/u + (S-k)/v - S = (k - S a)(1/u - 1/v)`, and `2ab (1/u - 1/v) = p - a`.
    have hui : u⁻¹ = (a + p) / (2 * a) := by
      show (2 * a / (a + p))⁻¹ = (a + p) / (2 * a); grind
    have hvi : v⁻¹ = ((1 - a) + (1 - p)) / (2 * (1 - a)) := by
      show (2 * (1 - a) / ((1 - a) + (1 - p)))⁻¹ = ((1 - a) + (1 - p)) / (2 * (1 - a)); grind
    have hab : 0 < 2 * a * (1 - a) := OrderedRing.mul_pos (by grind) hb
    have key : 2 * a * (1 - a) *
        ((k : F) * u⁻¹ + ((S : F) - (k : F)) * v⁻¹ - (S : F)) =
        -((a - p) * ((k : F) - (S : F) * a)) := by
      rw [hui, hvi, Field.div_eq_mul_inv, Field.div_eq_mul_inv]
      have hX : 2 * a * (2 * a)⁻¹ = 1 := Field.mul_inv_cancel (by grind)
      have hY : 2 * (1 - a) * (2 * (1 - a))⁻¹ = 1 := Field.mul_inv_cancel (by grind)
      generalize (2 * a)⁻¹ = X at hX ⊢
      generalize (2 * (1 - a))⁻¹ = Y at hY ⊢
      grind
    have hneg : 2 * a * (1 - a) *
        ((k : F) * u⁻¹ + ((S : F) - (k : F)) * v⁻¹ - (S : F)) ≤ 2 * a * (1 - a) * 0 := by
      rw [key]; grind
    have := (Field.IsOrdered.mul_le_mul_iff_of_pos_left hab).mp hneg
    grind
  · show bexp p S (fun k => u ^ k * v ^ (S - k)) ≤ (1 - (a - p) ^ 2) ^ S
    rw [bexp_weight]
    have hD := OrderedRing.mul_pos hD1 hD2
    have hD1' : (a + p) * ((1 - a) + (1 - p)) ≤ 1 := by
      have : 0 ≤ ((a + p) - ((1 - a) + (1 - p))) ^ 2 := OrderedRing.sq_nonneg
      grind
    have hid : (a + p) * ((1 - a) + (1 - p)) * ((1 - p) * v + p * u) =
        (a + p) * ((1 - a) + (1 - p)) - (a - p) ^ 2 := by
      show (a + p) * ((1 - a) + (1 - p)) *
        ((1 - p) * (2 * (1 - a) / ((1 - a) + (1 - p))) + p * (2 * a / (a + p))) = _
      grind
    have hsq : 0 ≤ (a - p) ^ 2 := OrderedRing.sq_nonneg
    have hm := OrderedRing.mul_le_mul_of_nonneg_left hD1' hsq
    have hle : (a + p) * ((1 - a) + (1 - p)) * ((1 - p) * v + p * u) ≤
        (a + p) * ((1 - a) + (1 - p)) * (1 - (a - p) ^ 2) := by
      rw [hid]; grind
    have hfac := (Field.IsOrdered.mul_le_mul_iff_of_pos_left hD).mp hle
    have hnn : 0 ≤ (1 - p) * v + p * u :=
      have := OrderedRing.mul_nonneg (show (0:F) ≤ 1 - p by grind) (show 0 ≤ v by grind)
      have := OrderedRing.mul_nonneg hp0 (show 0 ≤ u by grind)
      by grind
    exact hpow_le_pow hnn hfac S

/-! ### The two one-sided tails, including the degenerate boundary cases -/

theorem delta_sq_le {δ : F} (hδ : 0 < δ) (hδ1 : δ ≤ 1/2) : δ ^ 2 ≤ δ ∧ 0 ≤ 1 - δ ^ 2 := by
  have h1 := OrderedRing.mul_le_mul_of_nonneg_left hδ1 (show 0 ≤ δ by grind)
  have e : δ ^ 2 = δ * δ := by rw [Semiring.pow_two]
  constructor <;> grind

theorem upper_weight {p : F} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Nat) (hS : 0 < S) {δ : F}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1/2) :
    ∃ g : Nat → F, (∀ k, 0 ≤ g k) ∧
      (∀ k, k ≤ S → (S : F) * δ ≤ (k : F) - (S : F) * p → 1 ≤ g k) ∧
      bexp p S g ≤ (1 - δ ^ 2) ^ S := by
  obtain ⟨hdd, hd1⟩ := delta_sq_le hδ hδ1
  have hSp : (0 : F) < (S : F) := OrderedRing.pos_natCast_of_pos S hS
  rcases Std.lt_trichotomy (p + δ) 1 with hlt | heq | hgt
  · obtain ⟨g, h0, h1, h2⟩ := chernoff_side hp0 hp1 (a := p + δ) (by grind) hlt S
    refine ⟨g, h0, ?_, ?_⟩
    · intro k hk hr
      apply h1 k hk
      have e : (p + δ - p) * ((k : F) - (S : F) * (p + δ)) =
          δ * ((k : F) - (S : F) * p - (S : F) * δ) := by grind
      rw [e]; exact OrderedRing.mul_nonneg (by grind) (by grind)
    · have e : (p + δ - p) ^ 2 = δ ^ 2 := by grind
      rw [e] at h2; exact h2
  · refine ⟨fun k => (1 : F) ^ k * (0 : F) ^ (S - k), ?_, ?_, ?_⟩
    · intro k; show 0 ≤ (1 : F) ^ k * (0 : F) ^ (S - k); rw [hone_pow]
      have := hpow_nonneg (x := (0 : F)) (by grind) (S - k); grind
    · intro k hk hr
      have hkS : (S : F) ≤ (k : F) := by
        have e : (S : F) * (p + δ) = (S : F) := by rw [heq]; grind
        grind
      have := OrderedRing.le_of_natCast_le_natCast (R := F) S k hkS
      have hk' : k = S := by omega
      subst hk'
      show 1 ≤ (1 : F) ^ k * (0 : F) ^ (k - k)
      rw [Nat.sub_self, hone_pow, Semiring.pow_zero]; grind
    · show bexp p S (fun k => (1 : F) ^ k * (0 : F) ^ (S - k)) ≤ (1 - δ ^ 2) ^ S
      rw [bexp_weight]
      exact hpow_le_pow (by grind) (by grind) S
  · refine ⟨fun _ => 0, fun _ => by grind, ?_, ?_⟩
    · intro k hk hr
      exfalso
      have hkS : (S : F) < (k : F) := by
        have := (Field.IsOrdered.mul_lt_mul_iff_of_pos_left hSp).mpr hgt
        grind
      have := OrderedRing.lt_of_natCast_lt_natCast (R := F) S k hkS
      omega
    · rw [bexp_const]; exact hpow_nonneg hd1 S

theorem lower_weight {p : F} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Nat) (hS : 0 < S) {δ : F}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1/2) :
    ∃ g : Nat → F, (∀ k, 0 ≤ g k) ∧
      (∀ k, k ≤ S → (k : F) - (S : F) * p ≤ -((S : F) * δ) → 1 ≤ g k) ∧
      bexp p S g ≤ (1 - δ ^ 2) ^ S := by
  obtain ⟨hdd, hd1⟩ := delta_sq_le hδ hδ1
  have hSp : (0 : F) < (S : F) := OrderedRing.pos_natCast_of_pos S hS
  have hk0 : ∀ k : Nat, (0 : F) ≤ (k : F) := fun _ => OrderedRing.natCast_nonneg
  rcases Std.lt_trichotomy 0 (p - δ) with hlt | heq | hgt
  · obtain ⟨g, h0, h1, h2⟩ := chernoff_side hp0 hp1 (a := p - δ) hlt (by grind) S
    refine ⟨g, h0, ?_, ?_⟩
    · intro k hk hr
      apply h1 k hk
      have e : (p - δ - p) * ((k : F) - (S : F) * (p - δ)) =
          δ * (-((k : F) - (S : F) * p) - (S : F) * δ) := by grind
      rw [e]; exact OrderedRing.mul_nonneg (by grind) (by grind)
    · have e : (p - δ - p) ^ 2 = δ ^ 2 := by grind
      rw [e] at h2; exact h2
  · refine ⟨fun k => (0 : F) ^ k * (1 : F) ^ (S - k), ?_, ?_, ?_⟩
    · intro k; show 0 ≤ (0 : F) ^ k * (1 : F) ^ (S - k); rw [hone_pow]
      have := hpow_nonneg (x := (0 : F)) (by grind) k; grind
    · intro k hk hr
      have hk1 : (k : F) ≤ 0 := by
        have : (S : F) * (p - δ) = 0 := by rw [← heq]; grind
        grind
      have := OrderedRing.le_of_natCast_le_natCast (R := F) k 0
        (by rw [Semiring.natCast_zero]; exact hk1)
      have hk' : k = 0 := by omega
      subst hk'
      show 1 ≤ (0 : F) ^ 0 * (1 : F) ^ (S - 0)
      rw [hone_pow, Semiring.pow_zero]; grind
    · show bexp p S (fun k => (0 : F) ^ k * (1 : F) ^ (S - k)) ≤ (1 - δ ^ 2) ^ S
      rw [bexp_weight]
      exact hpow_le_pow (by grind) (by grind) S
  · refine ⟨fun _ => 0, fun _ => by grind, ?_, ?_⟩
    · intro k hk hr
      exfalso
      have := (Field.IsOrdered.mul_lt_mul_iff_of_pos_left hSp).mpr hgt
      have := hk0 k
      grind
    · rw [bexp_const]; exact hpow_nonneg hd1 S

/-! ### `HoeffdingRational` — PROVED for every ordered field -/

/-- **Rational Hoeffding bound (proved).**  For every ordered field `F`:
    `E_{Bin(S,p)}[f] ≤ 2 (1 - δ²)^S` for any `[0,1]`-weight `f` supported on
    `|k - S p| ≥ S δ`, `0 < δ ≤ 1/2`.  This discharges the formerly OPEN `HoeffdingRational`. -/
theorem hoeffding_rational : HoeffdingRational F := by
  intro p hp0 hp1 S δ hδ hδ1 f hf0 hf
  obtain ⟨hdd, hd1⟩ := delta_sq_le hδ hδ1
  by_cases hS : S = 0
  · subst hS
    show f 0 ≤ 2 * (1 - δ ^ 2) ^ 0
    rw [Semiring.pow_zero]
    rcases hf 0 with h | ⟨h, _⟩ <;> grind
  have hSpos : 0 < S := by omega
  obtain ⟨gU, hU0, hU1, hU2⟩ := upper_weight hp0 hp1 S hSpos hδ hδ1
  obtain ⟨gL, hL0, hL1, hL2⟩ := lower_weight hp0 hp1 S hSpos hδ hδ1
  have hle : ∀ k, k ≤ S → f k ≤ gU k + gL k := by
    intro k hk
    have a0 := hU0 k
    have b0 := hL0 k
    rcases hf k with h | ⟨h1, h2⟩
    · rw [h]; grind
    · have ht : (0 : F) ≤ (S : F) * δ :=
        OrderedRing.mul_nonneg OrderedRing.natCast_nonneg (by grind)
      have hprod : 0 ≤ (((k : F) - (S : F) * p) - (S : F) * δ) *
          (((k : F) - (S : F) * p) + (S : F) * δ) := by grind
      rcases OrderedRing.mul_nonneg_iff.mp hprod with ⟨c1, _⟩ | ⟨_, c2⟩
      · have := hU1 k hk (by grind); grind
      · have := hL1 k hk (by grind); grind
  calc bexp p S f ≤ bexp p S (fun k => gU k + gL k) := bexp_mono_le hp0 hp1 S _ _ hle
    _ = bexp p S gU + bexp p S gL := bexp_add p S gU gL
    _ ≤ 2 * (1 - δ ^ 2) ^ S := by grind

/-! ### Consequences for the Kitaev shot count: `S = O(log L)` -/

/-- Per-estimate failure with the Kitaev tolerance `S/16`: `≤ 2 (255/256)^S`. -/
theorem estimate_failure_hoeffding {p : F} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Nat)
    (f : Nat → F) (hf0 : ∀ k, 0 ≤ f k)
    (hf : ∀ k, f k = 0 ∨ (f k ≤ 1 ∧ ((S : F) / 16) ^ 2 ≤ ((k : F) - (S : F) * p) ^ 2)) :
    bexp p S f ≤ 2 * (255 / 256 : F) ^ S := by
  have h := hoeffding_rational p hp0 hp1 S (1 / 16) (by grind) (by grind) f hf0
    (fun k => by
      rcases hf k with h | ⟨h1, h2⟩
      · exact Or.inl h
      · refine Or.inr ⟨h1, ?_⟩
        have : (S : F) * (1 / 16) = (S : F) / 16 := by grind
        rw [this]; exact h2)
  have e : (1 : F) - (1 / 16) ^ 2 = 255 / 256 := by grind
  rw [e] at h; exact h

/-- Bernoulli: `(1 + x)^n ≥ 1 + n x` for `x ≥ 0`. -/
theorem bernoulli_ge {x : F} (hx : 0 ≤ x) : ∀ n : Nat, 1 + (n : F) * x ≤ (1 + x) ^ n
  | 0 => by rw [Semiring.pow_zero, Semiring.natCast_zero]; grind
  | n + 1 => by
    have ih := bernoulli_ge hx n
    rw [Semiring.pow_succ, natCast_succ']
    have hN : (0 : F) ≤ (n : F) := OrderedRing.natCast_nonneg
    have h1 := OrderedRing.mul_le_mul_of_nonneg_right ih (show (0 : F) ≤ 1 + x by grind)
    have h2 := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hN hx) hx
    grind

/-- `(255/256)^256 ≤ 1/2`, hence `(255/256)^(256 m) · 2^m ≤ 1`. -/
theorem decay_256 : 2 * (255 / 256 : F) ^ 256 ≤ 1 := by
  have hb := bernoulli_ge (x := (1 / 256 : F)) (by grind) 256
  have e256 : ((256 : Nat) : F) = 256 := Semiring.natCast_eq_ofNat 256
  rw [e256] at hb
  have hprod : (255 / 256 : F) ^ 256 * (1 + 1 / 256) ^ 256 ≤ 1 := by
    rw [← hmul_pow]
    have h0 : (0 : F) ≤ 255 / 256 * (1 + 1 / 256) := by grind
    have h1 : (255 / 256 : F) * (1 + 1 / 256) ≤ 1 := by grind
    have := hpow_le_pow h0 h1 256
    rw [hone_pow] at this; exact this
  have hp : (0 : F) ≤ (255 / 256 : F) ^ 256 := hpow_nonneg (by grind) 256
  have := OrderedRing.mul_le_mul_of_nonneg_left hb hp
  grind

theorem shots_log (m S : Nat) (h : 256 * m ≤ S) : (2 : F) ^ m * (255 / 256 : F) ^ S ≤ 1 := by
  have hq0 : (0 : F) ≤ 255 / 256 := by grind
  have hq1 : (255 / 256 : F) ≤ 1 := by grind
  -- `(255/256)^S ≤ (255/256)^(256 m)`
  have mono : ∀ a b : Nat, a ≤ b → (255 / 256 : F) ^ b ≤ (255 / 256 : F) ^ a := by
    intro a b hab
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [Semiring.pow_add]
    have := hpow_le_pow hq0 hq1 c
    rw [hone_pow] at this
    have := OrderedRing.mul_le_mul_of_nonneg_left this (hpow_nonneg hq0 a)
    grind
  have hS := mono _ _ h
  have base : ∀ m : Nat, (2 : F) ^ m * (255 / 256 : F) ^ (256 * m) ≤ 1 := by
    intro m
    induction m with
    | zero => rw [Semiring.pow_zero, Nat.mul_zero, Semiring.pow_zero]; grind
    | succ m ih =>
      rw [Semiring.pow_succ, show 256 * (m + 1) = 256 * m + 256 by omega, Semiring.pow_add]
      have hd := decay_256 (F := F)
      have hA : (0 : F) ≤ (2 : F) ^ m * (255 / 256 : F) ^ (256 * m) :=
        OrderedRing.mul_nonneg (hpow_nonneg (by grind) m) (hpow_nonneg hq0 _)
      have := OrderedRing.mul_le_mul_of_nonneg_left hd hA
      grind
  have h2 : (0 : F) ≤ (2 : F) ^ m := hpow_nonneg (by grind) m
  have := OrderedRing.mul_le_mul_of_nonneg_left hS h2
  have := base m
  grind

/-- **Union bound with `S = O(log L)` shots (proved).**  With `2L` estimates each failing
    with probability `≤ 2 (255/256)^S` (`estimate_failure_hoeffding`), if `24 L ≤ 2^m` and
    `S ≥ 256 m` — e.g. `m = ⌈log₂(24 L)⌉`, so `S = 256 ⌈log₂(24L)⌉ = O(log L)` — the total
    failure probability is `≤ 1/6`. -/
theorem union_bound_hoeffding (L m S : Nat) (hL : 24 * L ≤ 2 ^ m) (hS : 256 * m ≤ S) :
    6 * ((2 * L : Nat) : F) * (2 * (255 / 256 : F) ^ S) ≤ 1 := by
  have h := shots_log (F := F) m S hS
  have hcast : ((24 * L : Nat) : F) ≤ ((2 ^ m : Nat) : F) :=
    OrderedRing.natCast_le_natCast_of_le _ _ hL
  rw [Semiring.natCast_pow, Semiring.natCast_mul] at hcast
  rw [Semiring.natCast_mul]
  have e2 : ((2 : Nat) : F) = 2 := Semiring.natCast_eq_ofNat 2
  have e24 : ((24 : Nat) : F) = 24 := Semiring.natCast_eq_ofNat 24
  rw [e2] at hcast ⊢
  rw [e24] at hcast
  have hq : (0 : F) ≤ (255 / 256 : F) ^ S := hpow_nonneg (by grind) S
  have := OrderedRing.mul_le_mul_of_nonneg_right hcast hq
  grind

end Hoeffding

end Analytic
end PvsBQP
