import ShorAnalytic

/-!
# Stage 3: `TrigModel` from a minimal "rational circle" interface (proved)

`TrigModel F` (in `ShorAnalytic`) lists ten facts about `cos/sin(2πθ)`, including the
numerical octant margins.  This file shows that ALL of them follow, by pure ordered-field
algebra, from a much smaller interface `CircleHom F`:

* `c, s : Rat → F` with the addition formulas and `c² + s² = 1`,
* `c 1 = 1`, `c (1/4) = 0`,
* the first quadrant is nonnegative: `0 ≤ θ ≤ 1/4 → 0 ≤ c θ ∧ 0 ≤ s θ`.

(`trigModel_of_circle : CircleHom F → TrigModel F`, axioms: standard only.)

Derivation sketch.  `e(1/4) = i`, `e(1/2) = -1`, `e(1/8) = (κ, κ)` with `2κ² = 1`, and the
half-angle identities give `s(1/32)² = (1 - c(1/16))/2 ≥ 1/32` from `κ ≤ 97/128`.  `c` is
even and decreasing on `[0, 1/4]` (addition formula + quadrant signs), so on the arc
`|φ| ≤ 7/32`, `c φ ≥ c(7/32) = s(1/32) ≥ 1/8`.  Rotating by `e(d/8)` turns every octant
form `ℓ_d` into `c φ` (axis forms) or `2κ·c φ ≥ 2κ·s(1/32) ≥ 1/4` (diagonal forms), and
`e(1/2) = -1` gives the negative margins.  `c θ ≠ 1` on `(0,1)`: otherwise `e(nθ) = 1` for
all `n`, but some multiple `nθ` lands in `[9/32, 23/32]`, where `c ≤ -1/8`.

So `trig_model_exists` is reduced to constructing ONE `CircleHom` over a concrete ordered
field; no `π`, no power series and no intermediate value theorem are needed for that
reduction.  (That construction is `CircleConstruct.lean` + `CReal.lean`, where
`trig_model_exists` is proved.)
-/

open Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false

namespace PvsBQP
namespace Analytic

section Circle

variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F]
  [OrderedRing F]

/-- A homomorphism `(ℚ, +) → S¹(F)` (θ in turns) with `e(1) = 1`, `e(1/4) = i` and a
    nonnegative first quadrant. -/
structure CircleHom (F : Type) [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
    [Std.LawfulOrderLT F] [OrderedRing F] where
  c : Rat → F
  s : Rat → F
  c_add : ∀ a b, c (a + b) = c a * c b - s a * s b
  s_add : ∀ a b, s (a + b) = s a * c b + c a * s b
  pythag : ∀ θ, c θ ^ 2 + s θ ^ 2 = 1
  c_one : c 1 = 1
  c_quarter : c (1 / 4) = 0
  quad : ∀ θ, 0 ≤ θ → θ ≤ 1 / 4 → 0 ≤ c θ ∧ 0 ≤ s θ

namespace CircleHom

variable (E : CircleHom F)

theorem sq_eq (x : F) : x ^ 2 = x * x := Semiring.pow_two x

theorem mul_eq_zero' {a b : F} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    have hi : a⁻¹ * a = 1 := by rw [CommSemiring.mul_comm]; exact Field.mul_inv_cancel ha
    calc b = (a⁻¹ * a) * b := by rw [hi]; grind
      _ = a⁻¹ * (a * b) := by grind
      _ = 0 := by rw [h]; grind

theorem nonneg_of_sq_le {x y : F} (_hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  false_or_by_contra
  rename_i hc
  have hlt : y < x := by grind
  have h1 := OrderedRing.mul_le_mul_of_nonneg_left (show y ≤ x by grind) hy
  have h2 := OrderedRing.mul_lt_mul_of_pos_right hlt (show 0 < x by grind)
  rw [sq_eq, sq_eq] at h
  grind

theorem c_le_one (θ : Rat) : E.c θ ≤ 1 := by
  have hp := E.pythag θ
  have hs : 0 ≤ E.s θ ^ 2 := OrderedRing.sq_nonneg
  false_or_by_contra
  rename_i h
  have h1 : 1 < E.c θ := by grind
  have := OrderedRing.mul_lt_mul_of_pos_right h1 (show (0 : F) < E.c θ by grind)
  rw [sq_eq] at hp
  grind

theorem s_le_one (θ : Rat) : E.s θ ≤ 1 := by
  have hp := E.pythag θ
  have hs : 0 ≤ E.c θ ^ 2 := OrderedRing.sq_nonneg
  false_or_by_contra
  rename_i h
  have h1 : 1 < E.s θ := by grind
  have := OrderedRing.mul_lt_mul_of_pos_right h1 (show (0 : F) < E.s θ by grind)
  rw [sq_eq (E.s θ)] at hp
  grind

theorem c_zero : E.c 0 = 1 ∧ E.s 0 = 0 := by
  obtain ⟨h1, h2⟩ := E.quad 0 (by grind) (by grind)
  have ec := E.c_add 0 0
  have es := E.s_add 0 0
  have hp := E.pythag 0
  rw [show (0 : Rat) + 0 = 0 by grind] at ec es
  rw [sq_eq, sq_eq] at hp
  -- `s0 = 2 s0 c0` and `c0 = c0² - s0²`
  by_cases hs : E.s 0 = 0
  · rw [hs] at ec hp
    have : E.c 0 * (E.c 0 - 1) = 0 := by grind
    rcases mul_eq_zero' this with h | h
    · rw [h] at hp; grind
    · exact ⟨by grind, hs⟩
  · exfalso
    have : E.s 0 * (2 * E.c 0 - 1) = 0 := by grind
    rcases mul_eq_zero' this with h | h
    · exact hs h
    · have hc : E.c 0 = 1 / 2 := by grind
      rw [hc] at ec
      have := OrderedRing.sq_nonneg (a := E.s 0)
      rw [sq_eq] at this
      grind

theorem s_one : E.s 1 = 0 := by
  have hp := E.pythag 1
  rw [E.c_one] at hp
  have : E.s 1 ^ 2 = 0 := by grind
  false_or_by_contra
  have := OrderedRing.sq_pos (a := E.s 1) (by assumption)
  grind

theorem s_quarter : E.s (1 / 4) = 1 := by
  have hp := E.pythag (1 / 4)
  rw [E.c_quarter] at hp
  obtain ⟨_, h2⟩ := E.quad (1 / 4) (by grind) (by grind)
  rw [sq_eq, sq_eq] at hp
  have : (E.s (1 / 4) - 1) * (E.s (1 / 4) + 1) = 0 := by grind
  rcases mul_eq_zero' this with h | h <;> grind

theorem e_half : E.c (1 / 2) = -1 ∧ E.s (1 / 2) = 0 := by
  have ec := E.c_add (1 / 4) (1 / 4)
  have es := E.s_add (1 / 4) (1 / 4)
  rw [show (1 / 4 : Rat) + 1 / 4 = 1 / 2 by grind, E.c_quarter, E.s_quarter] at ec es
  constructor <;> grind

/-- `e(θ + 1/2) = -e(θ)`. -/
theorem e_add_half (θ : Rat) : E.c (θ + 1 / 2) = -E.c θ ∧ E.s (θ + 1 / 2) = -E.s θ := by
  have ec := E.c_add θ (1 / 2)
  have es := E.s_add θ (1 / 2)
  obtain ⟨h1, h2⟩ := E.e_half
  rw [h1, h2] at ec es
  constructor <;> grind

/-- Evenness / oddness: `e(-θ) = conj e(θ)`. -/
theorem e_neg (θ : Rat) : E.c (-θ) = E.c θ ∧ E.s (-θ) = -E.s θ := by
  have ec := E.c_add (-θ) θ
  have es := E.s_add (-θ) θ
  obtain ⟨c0, s0⟩ := E.c_zero
  rw [show -θ + θ = 0 by grind, c0] at ec
  rw [show -θ + θ = 0 by grind, s0] at es
  have hp := E.pythag θ
  rw [sq_eq, sq_eq] at hp
  constructor
  · calc E.c (-θ) = E.c (-θ) * (E.c θ * E.c θ + E.s θ * E.s θ) := by rw [hp]; grind
      _ = E.c θ * (E.c (-θ) * E.c θ - E.s (-θ) * E.s θ) +
          E.s θ * (E.s (-θ) * E.c θ + E.c (-θ) * E.s θ) := by grind
      _ = E.c θ := by rw [← ec, ← es]; grind
  · calc E.s (-θ) = E.s (-θ) * (E.c θ * E.c θ + E.s θ * E.s θ) := by rw [hp]; grind
      _ = E.c θ * (E.s (-θ) * E.c θ + E.c (-θ) * E.s θ) -
          E.s θ * (E.c (-θ) * E.c θ - E.s (-θ) * E.s θ) := by grind
      _ = -E.s θ := by rw [← ec, ← es]; grind

/-- Periodicity: `e(θ + n) = e(θ)` for integers `n`. -/
theorem e_add_nat (θ : Rat) : ∀ n : Nat, E.c (θ + n) = E.c θ ∧ E.s (θ + n) = E.s θ
  | 0 => by rw [show θ + ((0 : Nat) : Rat) = θ by grind]; exact ⟨rfl, rfl⟩
  | n + 1 => by
    obtain ⟨ih1, ih2⟩ := e_add_nat θ n
    have e : θ + ((n + 1 : Nat) : Rat) = (θ + n) + 1 := by push_cast; grind
    rw [e, E.c_add (θ + n) 1, E.s_add (θ + n) 1, E.c_one, E.s_one, ih1, ih2]
    constructor <;> grind

theorem e_add_int (θ : Rat) (k : Int) : E.c (θ + k) = E.c θ ∧ E.s (θ + k) = E.s θ := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · have := E.e_add_nat θ n; push_cast; exact this
  · have := E.e_add_nat (θ + ((-(n : Int) : Int) : Rat)) n
    rw [show θ + ((-(n : Int) : Int) : Rat) + (n : Rat) = θ by push_cast; grind] at this
    exact ⟨this.1.symm, this.2.symm⟩

/-- `κ = c(1/8) = s(1/8)`, `2κ² = 1`. -/
theorem e_eighth : E.s (1 / 8) = E.c (1 / 8) ∧ 2 * (E.c (1 / 8) * E.c (1 / 8)) = 1 := by
  have ec := E.c_add (1 / 8) (1 / 8)
  have es := E.s_add (1 / 8) (1 / 8)
  rw [show (1 / 8 : Rat) + 1 / 8 = 1 / 4 by grind, E.c_quarter] at ec
  rw [show (1 / 8 : Rat) + 1 / 8 = 1 / 4 by grind, E.s_quarter] at es
  obtain ⟨h1, h2⟩ := E.quad (1 / 8) (by grind) (by grind)
  have : (E.c (1 / 8) - E.s (1 / 8)) * (E.c (1 / 8) + E.s (1 / 8)) = 0 := by grind
  rcases mul_eq_zero' this with h | h
  · constructor <;> grind
  · exfalso
    have : E.c (1 / 8) = 0 := by grind
    rw [this] at es; grind

theorem kappa_le : E.c (1 / 8) ≤ 97 / 128 := by
  obtain ⟨_, h⟩ := E.e_eighth
  have h0 := (E.quad (1 / 8) (by grind) (by grind)).1
  apply nonneg_of_sq_le h0 (by grind)
  rw [sq_eq, sq_eq]; grind

/-- Half-angle: `c(θ)² - ... `: from `e(θ/2)² = e(θ)`, `2 s(θ/2)² = 1 - c θ`,
    `2 c(θ/2)² = 1 + c θ`. -/
theorem half_angle (θ : Rat) :
    2 * (E.s (θ / 2) * E.s (θ / 2)) = 1 - E.c θ ∧ 2 * (E.c (θ / 2) * E.c (θ / 2)) = 1 + E.c θ := by
  have ec := E.c_add (θ / 2) (θ / 2)
  rw [show θ / 2 + θ / 2 = θ by grind] at ec
  have hp := E.pythag (θ / 2)
  rw [sq_eq, sq_eq] at hp
  constructor <;> grind

/-- `s(1/32)² ≥ 1/32` and `s(1/32) ≥ 1/8`. -/
theorem s32_bounds : 1 / 32 ≤ E.s (1 / 32) * E.s (1 / 32) ∧ 1 / 8 ≤ E.s (1 / 32) := by
  have k := E.kappa_le
  have h16 := (E.half_angle (1 / 8)).2
  rw [show (1 / 8 : Rat) / 2 = 1 / 16 by grind] at h16
  have h32 := (E.half_angle (1 / 16)).1
  rw [show (1 / 16 : Rat) / 2 = 1 / 32 by grind] at h32
  have c16 : E.c (1 / 16) ≤ 15 / 16 := by
    have h0 := (E.quad (1 / 16) (by grind) (by grind)).1
    apply nonneg_of_sq_le h0 (by grind)
    rw [sq_eq, sq_eq]; grind
  have hs2 : 1 / 32 ≤ E.s (1 / 32) * E.s (1 / 32) := by grind
  refine ⟨hs2, ?_⟩
  have h0 := (E.quad (1 / 32) (by grind) (by grind)).2
  apply nonneg_of_sq_le (by grind) h0
  rw [sq_eq, sq_eq]; grind

/-- `c` is decreasing on `[0, 1/4]`. -/
theorem c_anti {φ h : Rat} (hφ : 0 ≤ φ) (hh : 0 ≤ h) (hs : φ + h ≤ 1 / 4) :
    E.c (φ + h) ≤ E.c φ := by
  obtain ⟨a1, a2⟩ := E.quad φ hφ (by grind)
  obtain ⟨b1, b2⟩ := E.quad h hh (by grind)
  have hc := E.c_le_one h
  rw [E.c_add]
  have := OrderedRing.mul_le_mul_of_nonneg_left hc a1
  have := OrderedRing.mul_nonneg a2 b2
  grind

/-- On the arc `|φ| ≤ 7/32`: `c φ ≥ s(1/32)`. -/
theorem c_arc {φ : Rat} (h1 : -(7 / 32) ≤ φ) (h2 : φ ≤ 7 / 32) : E.s (1 / 32) ≤ E.c φ := by
  have key : ∀ ψ : Rat, 0 ≤ ψ → ψ ≤ 7 / 32 → E.s (1 / 32) ≤ E.c ψ := by
    intro ψ h0 h1
    have hm := E.c_anti (φ := ψ) (h := 7 / 32 - ψ) h0 (by grind) (by grind)
    rw [show ψ + (7 / 32 - ψ) = 1 / 4 + -(1 / 32) by grind, E.c_add, E.c_quarter,
      E.s_quarter, (E.e_neg _).2] at hm
    grind
  by_cases hφ : 0 ≤ φ
  · exact key φ hφ h2
  · have := key (-φ) (by grind) (by grind)
    rw [(E.e_neg φ).1] at this; exact this

theorem near_decomp {θ c ε : Rat} (h : NearT θ c ε) :
    ∃ φ : Rat, -ε ≤ φ ∧ φ ≤ ε ∧ E.c θ = E.c (c + φ) ∧ E.s θ = E.s (c + φ) := by
  obtain ⟨k, h1, h2⟩ := h
  refine ⟨θ - c - k, h1, h2, ?_, ?_⟩
  · have := (E.e_add_int (c + (θ - c - k)) k).1
    rw [show c + (θ - c - k) + k = θ by grind] at this; exact this
  · have := (E.e_add_int (c + (θ - c - k)) k).2
    rw [show c + (θ - c - k) + k = θ by grind] at this; exact this

/-- The octant form at `d/8 + φ` equals `c φ` (axis) or `2κ c φ` (diagonal). -/
theorem ell_rot (d : Nat) (hd : d < 4) (φ : Rat) :
    ell d (E.c ((d : Rat) / 8 + φ)) (E.s ((d : Rat) / 8 + φ)) =
      (if d % 2 = 0 then 1 else 2 * E.c (1 / 8)) * E.c φ := by
  obtain ⟨k8, _⟩ := E.e_eighth
  have q1 := E.c_quarter
  have q2 := E.s_quarter
  obtain rfl | rfl | rfl | rfl : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  · simp only [ell]
    rw [show ((0 : Nat) : Rat) / 8 + φ = 0 + φ by push_cast; grind, E.c_add]
    obtain ⟨c0, s0⟩ := E.c_zero
    rw [c0, s0]; simp; grind
  · simp only [ell]
    rw [show ((1 : Nat) : Rat) / 8 + φ = 1 / 8 + φ by push_cast; grind, E.c_add, E.s_add, k8]
    simp; grind
  · simp only [ell]
    rw [show ((2 : Nat) : Rat) / 8 + φ = 1 / 4 + φ by push_cast; grind, E.s_add, q1, q2]
    simp; grind
  · simp only [ell]
    have e38c : E.c (3 / 8) = -E.c (1 / 8) := by
      rw [show (3 / 8 : Rat) = 1 / 4 + 1 / 8 by grind, E.c_add, q1, q2, k8]; grind
    have e38s : E.s (3 / 8) = E.c (1 / 8) := by
      rw [show (3 / 8 : Rat) = 1 / 4 + 1 / 8 by grind, E.s_add, q1, q2]; grind
    rw [show ((3 : Nat) : Rat) / 8 + φ = 3 / 8 + φ by push_cast; grind, E.c_add, E.s_add,
      e38c, e38s]
    simp; grind

theorem margin_core (d : Nat) (_hd : d < 4) {φ : Rat} (h1 : -(7 / 32) ≤ φ) (h2 : φ ≤ 7 / 32) :
    thr d ≤ (if d % 2 = 0 then 1 else 2 * E.c (1 / 8)) * E.c φ := by
  have hc := E.c_arc h1 h2
  obtain ⟨hs2, hs1⟩ := E.s32_bounds
  obtain ⟨_, k2⟩ := E.e_eighth
  have k0 := (E.quad (1 / 8) (by grind) (by grind)).1
  by_cases hd2 : d % 2 = 0
  · simp only [thr, hd2, ↓reduceIte]; grind
  · simp only [thr, hd2, ↓reduceIte]
    have hk : (0 : F) ≤ 2 * E.c (1 / 8) := by grind
    have hm := OrderedRing.mul_le_mul_of_nonneg_left hc hk
    -- `(2κ s32)² = 2 s32² ≥ 1/16`, so `2κ s32 ≥ 1/4`
    have hq : (1 : F) / 4 ≤ 2 * E.c (1 / 8) * E.s (1 / 32) := by
      apply nonneg_of_sq_le (by grind)
        (OrderedRing.mul_nonneg hk (by grind))
      rw [sq_eq, sq_eq]
      have : 2 * E.c (1 / 8) * E.s (1 / 32) * (2 * E.c (1 / 8) * E.s (1 / 32)) =
          2 * (2 * (E.c (1 / 8) * E.c (1 / 8))) * (E.s (1 / 32) * E.s (1 / 32)) := by grind
      rw [this, k2]; grind
    grind

theorem margin_pos' (θ : Rat) (d : Nat) (hd : d < 4) (h : NearT θ ((d : Rat) / 8) (7 / 32)) :
    thr d ≤ ell d (E.c θ) (E.s θ) := by
  obtain ⟨φ, h1, h2, ec, es⟩ := E.near_decomp h
  rw [ec, es, E.ell_rot d hd φ]
  exact E.margin_core d hd h1 h2

theorem ell_neg (d : Nat) (x y : F) : ell d (-x) (-y) = -ell d x y := by
  unfold ell; split <;> grind

theorem margin_neg' (θ : Rat) (d : Nat) (hd : d < 4)
    (h : NearT θ ((d : Rat) / 8 + 1 / 2) (7 / 32)) : ell d (E.c θ) (E.s θ) ≤ -thr d := by
  obtain ⟨φ, h1, h2, ec, es⟩ := E.near_decomp h
  rw [show (d : Rat) / 8 + 1 / 2 + φ = ((d : Rat) / 8 + φ) + 1 / 2 by grind] at ec es
  rw [ec, es, (E.e_add_half _).1, (E.e_add_half _).2, ell_neg, E.ell_rot d hd φ]
  have := E.margin_core d hd h1 h2
  grind

/-- Rational Archimedean step: some multiple of `θ ∈ (0, 9/32)` lands in `[9/32, 9/32 + θ)`. -/
theorem first_multiple {θ : Rat} (h0 : 0 < θ) :
    ∃ n : Nat, 9 / 32 ≤ (n : Rat) * θ ∧ (n : Rat) * θ < 9 / 32 + θ := by
  have step : ∀ N : Nat, 9 / 32 ≤ (N : Rat) * θ →
      ∃ n : Nat, 9 / 32 ≤ (n : Rat) * θ ∧ (n : Rat) * θ < 9 / 32 + θ := by
    intro N
    induction N with
    | zero => intro h; simp at h; grind
    | succ N ih =>
      intro h
      by_cases hN : 9 / 32 ≤ (N : Rat) * θ
      · exact ih hN
      · refine ⟨N + 1, h, ?_⟩
        push_cast; grind
  -- Archimedes for `Rat`: `m = ⌊1/θ⌋ + 1` has `m θ > 1`.
  let m : Int := (1 / θ).floor + 1
  have hm : 1 / θ < (m : Rat) := by
    have := Rat.floor_lt_iff (a := 1 / θ) (x := m)
    exact this.mp (by omega)
  have hpos : (0 : Rat) < 1 / θ := by
    have := (Field.IsOrdered.inv_pos_iff (a := θ)).mpr h0
    have e : 1 / θ = θ⁻¹ := by grind
    rw [e]; exact this
  have hm0 : 0 ≤ m := by
    have : (0 : Rat) < (m : Rat) := by grind
    exact Int.le_of_lt (by exact_mod_cast this)
  refine step m.toNat ?_
  have hc : ((m.toNat : Nat) : Rat) = (m : Rat) := by
    rw [show ((m.toNat : Nat) : Rat) = ((m.toNat : Int) : Rat) by push_cast; rfl,
      Int.toNat_of_nonneg hm0]
  rw [hc]
  have h1 : 1 / θ * θ = 1 := by grind
  have := OrderedRing.mul_lt_mul_of_pos_right hm h0
  grind

theorem e_mul_nat {θ : Rat} (hc : E.c θ = 1) (hs : E.s θ = 0) :
    ∀ n : Nat, E.c ((n : Rat) * θ) = 1 := by
  have aux : ∀ n : Nat, E.c ((n : Rat) * θ) = 1 ∧ E.s ((n : Rat) * θ) = 0 := by
    intro n
    induction n with
    | zero =>
      rw [show ((0 : Nat) : Rat) * θ = 0 by push_cast; grind]
      exact E.c_zero
    | succ n ih =>
      rw [show ((n + 1 : Nat) : Rat) * θ = (n : Rat) * θ + θ by push_cast; grind,
        E.c_add, E.s_add, ih.1, ih.2, hc, hs]
      constructor <;> grind
  exact fun n => (aux n).1

theorem cos_ne_one' (θ : Rat) (h0 : 0 < θ) (h1 : θ < 1) : E.c θ ≠ 1 := by
  intro hc
  have hs : E.s θ = 0 := by
    have hp := E.pythag θ
    rw [hc] at hp
    have : E.s θ ^ 2 = 0 := by grind
    false_or_by_contra
    have := OrderedRing.sq_pos (a := E.s θ) (by assumption); grind
  -- reduce to `θ ≤ 1/2`
  have red : ∃ ψ : Rat, 0 < ψ ∧ ψ ≤ 1 / 2 ∧ E.c ψ = 1 ∧ E.s ψ = 0 := by
    by_cases hθ : θ ≤ 1 / 2
    · exact ⟨θ, h0, hθ, hc, hs⟩
    · refine ⟨1 - θ, by grind, by grind, ?_, ?_⟩
      · rw [show 1 - θ = 1 + -θ by grind, E.c_add, E.c_one, E.s_one, (E.e_neg θ).1, hc]; grind
      · rw [show 1 - θ = 1 + -θ by grind, E.s_add, E.c_one, E.s_one, (E.e_neg θ).2, hs]; grind
  obtain ⟨ψ, p0, p1, pc, ps⟩ := red
  -- some multiple of `ψ` is within `7/32` of `1/2`
  have hw : ∃ n : Nat, 9 / 32 ≤ (n : Rat) * ψ ∧ (n : Rat) * ψ ≤ 23 / 32 := by
    by_cases hψ : 9 / 32 ≤ ψ
    · exact ⟨1, by push_cast; grind, by push_cast; grind⟩
    · obtain ⟨n, a, b⟩ := first_multiple p0
      exact ⟨n, a, by grind⟩
  obtain ⟨n, a, b⟩ := hw
  have hnear : NearT ((n : Rat) * ψ) (((0 : Nat) : Rat) / 8 + 1 / 2) (7 / 32) :=
    ⟨0, by push_cast; grind, by push_cast; grind⟩
  have := E.margin_neg' _ 0 (by omega) hnear
  rw [E.e_mul_nat pc ps n] at this
  simp only [ell, thr] at this
  grind

/-- **The reduction (proved):** every `CircleHom` yields a `TrigModel`. -/
def toTrigModel : TrigModel F where
  cosT := E.c
  sinT := E.s
  cos_zero := E.c_zero.1
  sin_zero := E.c_zero.2
  cos_add := E.c_add
  sin_add := E.s_add
  cos_one := E.c_one
  sin_one := E.s_one
  pythag := E.pythag
  cos_ne_one := E.cos_ne_one'
  margin_pos := E.margin_pos'
  margin_neg := E.margin_neg'

end CircleHom

theorem trigModel_of_circle (E : CircleHom F) : Nonempty (TrigModel F) := ⟨E.toTrigModel⟩

end Circle

end Analytic
end PvsBQP
