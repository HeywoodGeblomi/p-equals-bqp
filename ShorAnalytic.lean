/-!
# Stage 3, piece 2: minimal analytic core (core Lean only, no Mathlib)

What this file PROVES (standard axioms only):

* **Exact complex arithmetic** `Cx F` over an arbitrary ordered field `F` (instantiate with
  `Rat` today, with a Cauchy-real type once one exists): `+`, `*`, conjugation, `normSq`,
  `normSq_mul`, `normSq_eq_zero`, cancellation (`Cx.eq_zero_of_mul_eq_zero`).
* **Geometric sums and orthogonality of roots of unity** in `Cx F`:
  `(z - 1)·Σ_{t<n} z^t = z^n - 1`; if `z^n = 1`, `z ≠ 1` then `Σ_{t<n} z^t = 0`; and for any
  primitive `r`-th root `ω`, `Σ_{t<r} ω^{t·((s - s') mod r)} = r·δ_{s,s'}` (`orthogonality`).
* **Concentration for `S` independent Bernoulli(`p`) trials** (`bexp` is the exact expectation
  operator of the binomial law, defined by the recursion `X_{S+1} = X_S + B`): exact first and
  second moments and **Chebyshev**:
  `Pr[|X - S p| ≥ t] ≤ S p (1-p) / t² ≤ S / (4 t²)`, i.e. `Pr[|p̂ - p| ≥ δ] ≤ 1/(4 S δ²)`.
  This is enough for Stage 3 with `S = O(L)` trials per estimate (a polynomial cost); the
  exponential form needed for `S = O(log L)` (`HoeffdingRational`, stated below) is PROVED
  for every ordered field in `Hoeffding.lean` (`hoeffding_rational`).
* **A trigonometric interface `TrigModel F`**: functions `cosT θ = cos(2πθ)`, `sinT θ =
  sin(2πθ)` (θ in turns, rational) together with a finite list of TRUE facts about real
  cos/sin (addition formulas, `cos 2π = 1`, `cos(2πθ) ≠ 1` for `0 < θ < 1`, Pythagoras, and
  explicit octant margin bounds).  From a `TrigModel` we DERIVE `ω_r = cosT(1/r) + i sinT(1/r)`,
  `ω_r^t = cosT(t/r) + i sinT(t/r)`, `ω_r^r = 1`, primitivity and orthogonality.

What this file does NOT prove (OPEN; nothing is axiomatized or left as a placeholder proof — downstream theorems
take these as explicit hypotheses):

* (formerly OPEN, now CLOSED) `trig_model_exists`:
  `∃ (F : Type) (_ : Lean.Grind.Field F) (_ : LE F) (_ : LT F) (_ : Std.IsLinearOrder F)
     (_ : Std.LawfulOrderLT F) (_ : Lean.Grind.OrderedRing F), Nonempty (TrigModel F)`.
  Proved in `CReal.lean` (`trig_model_exists`, concrete instance `creal_trigModel :
  TrigModel CReal`), standard axioms only, without power series, `π` or the IVT:
  `TrigCircle` derives every `TrigModel` field from a minimal `CircleHom` interface,
  `CircleConstruct` builds a `CircleHom` in every Archimedean, geometric-rate-complete
  ordered field (square roots by bisection, the dyadic circle by half-angles, limits), and
  `CReal` constructs the Cauchy reals over `Rat` with that structure.  Theorems in this file
  and downstream still take `T : TrigModel F` as an explicit argument; `creal_trigModel`
  can be supplied for it.
* (formerly OPEN, now CLOSED) `HoeffdingRational` below: the exponential tail
  `Pr[|X - S p| ≥ S δ] ≤ 2 (1 - δ²)^S`.  Proved in `Hoeffding.lean` (`hoeffding_rational`)
  by a rational Chernoff argument (rational tilt `u = 2a/(a+p)`, `v = 2b/(b+q)` plus an
  n-term AM–GM certificate) — no `exp`, no real analysis.
-/

open Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false

namespace PvsBQP
namespace Analytic

section OrderedField

variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F]
  [OrderedRing F]

/-! ### Exact complex numbers over an ordered field -/

structure Cx (F : Type) where
  re : F
  im : F

namespace Cx

theorem ext' {z w : Cx F} (h1 : z.re = w.re) (h2 : z.im = w.im) : z = w := by
  cases z; cases w; simp only at h1 h2; subst h1; subst h2; rfl

def zero : Cx F := ⟨0, 0⟩
def one : Cx F := ⟨1, 0⟩
def add (z w : Cx F) : Cx F := ⟨z.re + w.re, z.im + w.im⟩
def sub (z w : Cx F) : Cx F := ⟨z.re - w.re, z.im - w.im⟩
def mul (z w : Cx F) : Cx F := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
def conj (z : Cx F) : Cx F := ⟨z.re, -z.im⟩
def normSq (z : Cx F) : F := z.re ^ 2 + z.im ^ 2
def ofNat (n : Nat) : Cx F := ⟨(n : F), 0⟩

def pow (z : Cx F) : Nat → Cx F
  | 0 => one
  | n + 1 => mul (pow z n) z

/-- `Σ_{t<n} z^t`. -/
def gsum (z : Cx F) : Nat → Cx F
  | 0 => zero
  | n + 1 => add (gsum z n) (pow z n)

theorem mul_conj (z : Cx F) : mul z (conj z) = ⟨normSq z, 0⟩ := by
  apply ext' <;> simp [mul, conj, normSq] <;> grind

theorem normSq_mul (z w : Cx F) : normSq (mul z w) = normSq z * normSq w := by
  simp [normSq, mul]; grind

theorem conj_conj (z : Cx F) : conj (conj z) = z := by
  apply ext' <;> simp only [conj] <;> grind

theorem normSq_nonneg (z : Cx F) : 0 ≤ normSq z := by
  have h1 : 0 ≤ z.re ^ 2 := OrderedRing.sq_nonneg
  have h2 : 0 ≤ z.im ^ 2 := OrderedRing.sq_nonneg
  simp only [normSq]; grind

theorem normSq_eq_zero {z : Cx F} (h : normSq z = 0) : z = zero := by
  have h1 : 0 ≤ z.re ^ 2 := OrderedRing.sq_nonneg
  have h2 : 0 ≤ z.im ^ 2 := OrderedRing.sq_nonneg
  simp only [normSq] at h
  have hr : z.re ^ 2 = 0 := by grind
  have hi : z.im ^ 2 = 0 := by grind
  have hr' : z.re = 0 := by
    false_or_by_contra
    have := OrderedRing.sq_pos (a := z.re) (by assumption); grind
  have hi' : z.im = 0 := by
    false_or_by_contra
    have := OrderedRing.sq_pos (a := z.im) (by assumption); grind
  exact ext' hr' hi'

/-- Cancellation in `Cx F` (no zero divisors). -/
theorem eq_zero_of_mul_eq_zero {z w : Cx F} (hz : z ≠ zero) (h : mul z w = zero) :
    w = zero := by
  have hn : normSq z ≠ 0 := fun h0 => hz (normSq_eq_zero h0)
  simp only [mul, zero, Cx.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have e1 : normSq z * w.re = 0 := by simp only [normSq]; grind
  have e2 : normSq z * w.im = 0 := by simp only [normSq]; grind
  have hinv : (normSq z)⁻¹ * normSq z = 1 := by
    rw [CommSemiring.mul_comm (normSq z)⁻¹ (normSq z)]
    exact Field.mul_inv_cancel hn
  apply ext'
  · show w.re = 0
    calc w.re = (normSq z)⁻¹ * (normSq z * w.re) := by rw [← Semiring.mul_assoc, hinv]; grind
      _ = 0 := by rw [e1]; grind
  · show w.im = 0
    calc w.im = (normSq z)⁻¹ * (normSq z * w.im) := by rw [← Semiring.mul_assoc, hinv]; grind
      _ = 0 := by rw [e2]; grind

/-- `(z - 1)·Σ_{t<n} z^t = z^n - 1`. -/
theorem geom (z : Cx F) (n : Nat) : mul (sub z one) (gsum z n) = sub (pow z n) one := by
  induction n with
  | zero => apply ext' <;> simp only [mul, sub, gsum, pow, zero, one] <;> grind
  | succ n ih =>
    have h1 := congrArg Cx.re ih
    have h2 := congrArg Cx.im ih
    simp only [mul, sub, one] at h1 h2
    apply ext' <;> simp only [mul, sub, gsum, pow, add, one] <;> grind

theorem pow_add (z : Cx F) (a b : Nat) : pow z (a + b) = mul (pow z a) (pow z b) := by
  induction b with
  | zero => apply ext' <;> simp only [Nat.add_zero, pow, mul, one] <;> grind
  | succ b ih =>
    rw [← Nat.add_assoc]
    simp only [pow]
    rw [ih]
    apply ext' <;> simp only [mul] <;> grind

theorem pow_mul (z : Cx F) (a b : Nat) : pow z (a * b) = pow (pow z a) b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.mul_succ, pow_add, ih]; rfl

theorem pow_one_base (n : Nat) : pow (one : Cx F) n = one := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pow, ih]; apply ext' <;> simp only [mul, one] <;> grind

theorem gsum_one (n : Nat) : gsum (one : Cx F) n = ofNat n := by
  induction n with
  | zero => apply ext' <;> simp only [gsum, ofNat, zero] <;> grind
  | succ n ih =>
    simp only [gsum, ih, pow_one_base]
    apply ext' <;> simp only [add, ofNat, one] <;> grind

/-- If `z^n = 1` and `z ≠ 1` then `Σ_{t<n} z^t = 0`. -/
theorem gsum_eq_zero {z : Cx F} {n : Nat} (hn : pow z n = one) (hz : z ≠ one) :
    gsum z n = zero := by
  have hne : sub z one ≠ zero := by
    intro h
    apply hz
    have h1 := congrArg Cx.re h
    have h2 := congrArg Cx.im h
    simp only [sub, one, zero] at h1 h2
    apply ext' <;> simp only [one] <;> grind
  apply eq_zero_of_mul_eq_zero hne
  rw [geom, hn]
  apply ext' <;> simp only [sub, zero, one] <;> grind

/-- Orthogonality of the characters of `ℤ/r`: for a primitive `r`-th root of unity `ω` and
    `s, s' < r`, `Σ_{t<r} ω^{t·k} = r·δ_{s,s'}` where `k = (s + r - s') mod r` represents
    `s - s'`. -/
theorem orthogonality {ω : Cx F} {r : Nat} (hr : pow ω r = one)
    (hprim : ∀ k, 0 < k → k < r → pow ω k ≠ one) {s s' : Nat} (hs : s < r) (hs' : s' < r) :
    gsum (pow ω ((s + r - s') % r)) r = if s = s' then ofNat r else zero := by
  by_cases h : s = s'
  · subst h
    have : (s + r - s) % r = 0 := by
      rw [Nat.add_sub_cancel_left, Nat.mod_self]
    rw [this, if_pos rfl]
    exact gsum_one r
  · rw [if_neg h]
    have hr0 : 0 < r := by omega
    have hk0 : 0 < (s + r - s') % r := by
      false_or_by_contra
      have hz : (s + r - s') % r = 0 := by omega
      have := Nat.dvd_of_mod_eq_zero hz
      obtain ⟨c, hc⟩ := this
      have : c = 1 := by
        rcases c with _ | _ | c
        · omega
        · rfl
        · rw [Nat.mul_succ, Nat.mul_succ] at hc; omega
      subst this; omega
    apply gsum_eq_zero
    · rw [← pow_mul, Nat.mul_comm, pow_mul, hr, pow_one_base]
    · exact hprim _ hk0 (Nat.mod_lt _ hr0)

end Cx

/-! ### Concentration for independent Bernoulli trials -/

/-- `bexp p S f = E[f(X)]` for `X ~ Binomial(S, p)`, via `X_{S+1} = X_S + B`,
    `B ~ Bernoulli(p)` independent. -/
def bexp (p : F) : Nat → (Nat → F) → F
  | 0, f => f 0
  | S + 1, f => (1 - p) * bexp p S f + p * bexp p S (fun k => f (k + 1))

theorem bexp_const (p : F) (c : F) : ∀ S, bexp p S (fun _ => c) = c := by
  intro S
  induction S with
  | zero => rfl
  | succ S ih => simp only [bexp, ih]; grind

theorem bexp_add (p : F) : ∀ S (f g : Nat → F),
    bexp p S (fun k => f k + g k) = bexp p S f + bexp p S g := by
  intro S
  induction S with
  | zero => intro f g; rfl
  | succ S ih =>
    intro f g
    simp only [bexp]
    rw [ih f g, ih (fun k => f (k + 1)) (fun k => g (k + 1))]
    grind

theorem bexp_smul (p : F) (c : F) : ∀ S (f : Nat → F),
    bexp p S (fun k => c * f k) = c * bexp p S f := by
  intro S
  induction S with
  | zero => intro f; rfl
  | succ S ih =>
    intro f
    simp only [bexp]
    rw [ih f, ih (fun k => f (k + 1))]
    grind

theorem bexp_mono {p : F} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : ∀ S (f g : Nat → F),
    (∀ k, f k ≤ g k) → bexp p S f ≤ bexp p S g := by
  intro S
  induction S with
  | zero => intro f g h; exact h 0
  | succ S ih =>
    intro f g h
    simp only [bexp]
    have hq : 0 ≤ 1 - p := by grind
    have a1 := OrderedRing.mul_le_mul_of_nonneg_left (ih f g h) hq
    have a2 := OrderedRing.mul_le_mul_of_nonneg_left
      (ih (fun k => f (k + 1)) (fun k => g (k + 1)) (fun k => h (k + 1))) hp0
    grind

theorem bexp_nonneg {p : F} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Nat) (f : Nat → F)
    (hf : ∀ k, 0 ≤ f k) : 0 ≤ bexp p S f := by
  have := bexp_mono hp0 hp1 S (fun _ => 0) f hf
  rw [bexp_const] at this
  exact this

theorem natCast_succ' (k : Nat) : ((k + 1 : Nat) : F) = (k : F) + 1 := by
  rw [Semiring.natCast_succ]

/-- First moment: `E[X + c] = S p + c`. -/
theorem bexp_lin (p : F) : ∀ S (c : F), bexp p S (fun k => (k : F) + c) = (S : F) * p + c := by
  intro S
  induction S with
  | zero => intro c; simp [bexp]; rw [Semiring.natCast_zero]; grind
  | succ S ih =>
    intro c
    simp only [bexp]
    have e : (fun k : Nat => ((k + 1 : Nat) : F) + c) = (fun k : Nat => (k : F) + (c + 1)) := by
      funext k; rw [natCast_succ']; grind
    rw [e, ih c, ih (c + 1), natCast_succ']
    grind

/-- Second moment: `E[(X + c)²] = (S p + c)² + S p (1 - p)`. -/
theorem bexp_sq (p : F) : ∀ S (c : F),
    bexp p S (fun k => ((k : F) + c) ^ 2) = ((S : F) * p + c) ^ 2 + (S : F) * p * (1 - p) := by
  intro S
  induction S with
  | zero => intro c; simp [bexp]; rw [Semiring.natCast_zero]; grind
  | succ S ih =>
    intro c
    simp only [bexp]
    have e : (fun k : Nat => (((k + 1 : Nat) : F) + c) ^ 2) =
        (fun k : Nat => ((k : F) + (c + 1)) ^ 2) := by
      funext k; rw [natCast_succ']; grind
    rw [e, ih c, ih (c + 1), natCast_succ']
    grind

/-- Variance: `E[(X - S p)²] = S p (1 - p)`. -/
theorem bexp_var (p : F) (S : Nat) :
    bexp p S (fun k => ((k : F) - (S : F) * p) ^ 2) = (S : F) * p * (1 - p) := by
  have e : (fun k : Nat => ((k : F) - (S : F) * p) ^ 2) =
      (fun k : Nat => ((k : F) + (-((S : F) * p))) ^ 2) := by
    funext k; grind
  rw [e, bexp_sq]
  grind

/-- **Chebyshev** for the binomial law.  `f` is any `[0,1]`-valued event weight supported
    where `|X - S p| ≥ t` (e.g. the indicator of that event).  Then
    `E[f] · t² ≤ S p (1 - p)`. -/
theorem chebyshev {p : F} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Nat) (t : F) (f : Nat → F)
    (hf0 : ∀ k, 0 ≤ f k)
    (hf : ∀ k, f k = 0 ∨ (f k ≤ 1 ∧ t ^ 2 ≤ ((k : F) - (S : F) * p) ^ 2)) :
    bexp p S f * t ^ 2 ≤ (S : F) * p * (1 - p) := by
  have hpt : ∀ k, f k * t ^ 2 ≤ ((k : F) - (S : F) * p) ^ 2 := by
    intro k
    rcases hf k with h | ⟨h1, h2⟩
    · rw [h]
      have : (0 : F) ≤ ((k : F) - (S : F) * p) ^ 2 := OrderedRing.sq_nonneg
      grind
    · have ht : (0 : F) ≤ t ^ 2 := OrderedRing.sq_nonneg
      have := OrderedRing.mul_le_mul_of_nonneg_right h1 ht
      grind
  have hm := bexp_mono hp0 hp1 S (fun k => t ^ 2 * f k) (fun k => ((k : F) - (S : F) * p) ^ 2)
    (fun k => by have := hpt k; grind)
  rw [bexp_smul, bexp_var] at hm
  grind

/-- `p (1 - p) ≤ 1/4`, so `E[f] · t² ≤ S / 4`. -/
theorem chebyshev_quarter {p : F} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Nat) (t : F) (f : Nat → F)
    (hf0 : ∀ k, 0 ≤ f k)
    (hf : ∀ k, f k = 0 ∨ (f k ≤ 1 ∧ t ^ 2 ≤ ((k : F) - (S : F) * p) ^ 2)) :
    4 * (bexp p S f * t ^ 2) ≤ (S : F) := by
  have h := chebyshev hp0 hp1 S t f hf0 hf
  have hsq : (0 : F) ≤ (p - 1/2) ^ 2 := OrderedRing.sq_nonneg
  have hS : (0 : F) ≤ (S : F) := OrderedRing.natCast_nonneg
  have hq : p * (1 - p) ≤ 1/4 := by grind
  have := OrderedRing.mul_le_mul_of_nonneg_left hq hS
  grind

/-- Exponential tail, rationalized (stated as a `Prop`).  PROVED for every ordered field in
    `Hoeffding.lean` (`hoeffding_rational : HoeffdingRational F`). -/
def HoeffdingRational (F : Type) [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
    [Std.LawfulOrderLT F] [OrderedRing F] : Prop :=
  ∀ (p : F), 0 ≤ p → p ≤ 1 → ∀ (S : Nat) (δ : F), 0 < δ → δ ≤ 1/2 → ∀ (f : Nat → F),
    (∀ k, 0 ≤ f k) →
    (∀ k, f k = 0 ∨ (f k ≤ 1 ∧ ((S : F) * δ) ^ 2 ≤ ((k : F) - (S : F) * p) ^ 2)) →
    bexp p S f ≤ 2 * (1 - δ ^ 2) ^ S

end OrderedField

/-! ### Torus distance on `Rat` and the octant linear forms -/

/-- `θ` is within `ε` of `c` on the circle `ℝ/ℤ` (θ, c in turns). -/
def NearT (θ c ε : Rat) : Prop :=
  ∃ k : Int, -ε ≤ θ - c - k ∧ θ - c - k ≤ ε

section OrderedField2

variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F]
  [OrderedRing F]

/-- The four octant linear forms `ℓ_0 = c`, `ℓ_1 = c + s`, `ℓ_2 = s`, `ℓ_3 = s - c`;
    `ℓ_d(cos 2πθ, sin 2πθ) = cos(2π(θ - d/8))·(1 or √2)`. -/
def ell (d : Nat) (c s : F) : F :=
  match d with
  | 0 => c
  | 1 => c + s
  | 2 => s
  | _ => s - c

/-- Margin thresholds: `1/8` for the axis forms, `1/4` for the diagonal forms. -/
def thr (d : Nat) : F := if d % 2 = 0 then 1/8 else 1/4

/-- Interface to real trigonometry: `cosT θ = cos(2πθ)`, `sinT θ = sin(2πθ)` for rational
    `θ` (turns).  Every field is a TRUE statement about the real functions; a concrete
    instance is `creal_trigModel : TrigModel CReal` (`CReal.lean`, `trig_model_exists`).  The margin
    fields are the numerical facts `cos(2π·7/32) ≈ 0.195 ≥ 1/8` and
    `√2·cos(2π·7/32) ≈ 0.276 ≥ 1/4`. -/
structure TrigModel (F : Type) [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
    [Std.LawfulOrderLT F] [OrderedRing F] where
  cosT : Rat → F
  sinT : Rat → F
  cos_zero : cosT 0 = 1
  sin_zero : sinT 0 = 0
  cos_add : ∀ a b, cosT (a + b) = cosT a * cosT b - sinT a * sinT b
  sin_add : ∀ a b, sinT (a + b) = sinT a * cosT b + cosT a * sinT b
  cos_one : cosT 1 = 1
  sin_one : sinT 1 = 0
  pythag : ∀ θ, cosT θ ^ 2 + sinT θ ^ 2 = 1
  cos_ne_one : ∀ θ, 0 < θ → θ < 1 → cosT θ ≠ 1
  margin_pos : ∀ (θ : Rat) (d : Nat), d < 4 → NearT θ ((d : Rat) / 8) (7/32) →
    thr d ≤ ell d (cosT θ) (sinT θ)
  margin_neg : ∀ (θ : Rat) (d : Nat), d < 4 → NearT θ ((d : Rat) / 8 + 1/2) (7/32) →
    ell d (cosT θ) (sinT θ) ≤ -thr d

namespace TrigModel

variable (T : TrigModel F)

/-- `e(θ) = cos 2πθ + i sin 2πθ`. -/
def expT (θ : Rat) : Cx F := ⟨T.cosT θ, T.sinT θ⟩

/-- `ω_r = e(1/r) = cos(2π/r) + i sin(2π/r)`. -/
def omega (r : Nat) : Cx F := T.expT (1 / (r : Rat))

theorem expT_add (a b : Rat) : Cx.mul (T.expT a) (T.expT b) = T.expT (a + b) := by
  apply Cx.ext' <;> simp only [Cx.mul, expT, T.cos_add, T.sin_add] <;> grind

theorem omega_pow (r t : Nat) : Cx.pow (T.omega r) t = T.expT ((t : Rat) / (r : Rat)) := by
  induction t with
  | zero =>
    have : ((0 : Nat) : Rat) / (r : Rat) = 0 := by grind
    rw [this]
    apply Cx.ext' <;> simp only [Cx.pow, Cx.one, expT, T.cos_zero, T.sin_zero]
  | succ t ih =>
    have : ((t + 1 : Nat) : Rat) / (r : Rat) = (t : Rat) / r + 1 / r := by grind
    rw [this, ← expT_add, ← ih]
    rfl

/-- `ω_r^r = 1`. -/
theorem omega_pow_self {r : Nat} (hr : 0 < r) : Cx.pow (T.omega r) r = Cx.one := by
  rw [omega_pow]
  have h0 : (r : Rat) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hr)
  have : (r : Rat) / (r : Rat) = 1 := by grind
  rw [this]
  apply Cx.ext' <;> simp only [expT, Cx.one, T.cos_one, T.sin_one]

theorem rat_div_bounds {r k : Nat} (h : 0 < k) (hk : k < r) :
    (0 : Rat) < (k : Rat) / (r : Rat) ∧ (k : Rat) / r < 1 := by
  have h1 : (0 : Rat) < k := by exact_mod_cast h
  have h2 : (k : Rat) < r := by exact_mod_cast hk
  have h3 : (0 : Rat) < r := by grind
  have i1 := (Field.IsOrdered.inv_pos_iff (a := (r : Rat))).mpr h3
  have := (Field.IsOrdered.mul_inv_lt_iff_lt_mul (k : Rat) 1 h3).mpr (by grind)
  constructor
  · rw [Rat.div_def]; exact OrderedRing.mul_pos h1 i1
  · rw [Rat.div_def]; exact this

/-- Primitivity: `ω_r^k ≠ 1` for `0 < k < r`. -/
theorem omega_pow_ne_one {r k : Nat} (hk : 0 < k) (hkr : k < r) :
    Cx.pow (T.omega r) k ≠ Cx.one := by
  rw [omega_pow]
  intro h
  have h1 := congrArg Cx.re h
  simp only [expT, Cx.one] at h1
  have ⟨hpos, hlt⟩ := rat_div_bounds hk hkr
  exact T.cos_ne_one _ hpos hlt h1

/-- Orthogonality for `ω_r`: `Σ_{t<r} ω_r^{t·(s-s')} = r·δ_{s,s'}`. -/
theorem omega_orthogonality {r : Nat} (hr : 0 < r) {s s' : Nat} (hs : s < r) (hs' : s' < r) :
    Cx.gsum (Cx.pow (T.omega r) ((s + r - s') % r)) r = if s = s' then Cx.ofNat r else Cx.zero :=
  Cx.orthogonality (T.omega_pow_self hr) (fun _ hk hkr => T.omega_pow_ne_one hk hkr) hs hs'

end TrigModel

end OrderedField2

end Analytic
end PvsBQP
