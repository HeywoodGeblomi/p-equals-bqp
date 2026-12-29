import RegisterMachine
import RMLib
import UnifiedFrontier
import Stage4FactoringBridge

/-!
# Polynomial-Time Equivalence Between Dyadic `UniformBQP` and Standard Complex Clifford+T

This module formalizes the standard complex Clifford+T gate set `{H, S, T, CNOT}` over the exact
cyclotomic ring `ℤ[ζ₈]` (with `ζ₈ = e^{iπ/4}`, `i = ζ₈²`, and dyadic Hadamard denominator
`(√2)^h`), together with the P-uniform complexity class `ComplexCliffordTUniformBQP`, and proves
exact polynomial-time equivalence:

  `UniformBQP = ComplexCliffordTUniformBQP`

Both directions are constructive, exact, and P-uniform (via `RM.polyTime_compose`):
1. **Direction 1 (`UniformBQP ⊆ ComplexCliffordTUniformBQP`):** exact gate-by-gate compilation
   (`H → H`, `CNOT → CNOT`, `X → H S S H`, `Toffoli → CNOT` when `c₁ = c₂` and the exact 24-gate
   Nielsen–Chuang `{H, S, T, CNOT}` decomposition when `c₁ ≠ c₂`), using zero extra ancillas and
   at most `24×` gates.
2. **Direction 2 (`ComplexCliffordTUniformBQP ⊆ UniformBQP`):** exact 2-phase-qubit `ℤ[ζ₈]`
   representation initialized to `H p₀ |00⟩` combined with 5-copy majority amplification. Every
   `{H, S, T, CNOT}` gate is simulated *exactly* by a constant-size `{X, CNOT, Toffoli, H}` gadget
   (zero approximation error accumulation, linear size blowup `≤ 4n + 25g + 21`), yielding
   acceptance probability `(R₅ + I₅) / 2^(5h)`, which preserves the `2/3` vs `1/3` BQP gap by
   pure integer algebra in `ℤ[√2]`.

Top-level corollaries eliminate any restricted-model caveat on `Factoring` and
`AllSevenCoreCompressionOpen`.
-/

namespace PvsBQP
namespace CliffordTBridge

/-! ## Section 1: Exact Cyclotomic Ring `ℤ[ζ₈]` and `ℤ[√2]` Ordering -/

/-- Exact element `a + b·ζ₈ + c·ζ₈² + d·ζ₈³ ∈ ℤ[ζ₈]`, where `ζ₈ = e^{iπ/4}`, `ζ₈² = i`, `ζ₈⁴ = -1`. -/
structure Z8 where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq, Repr

private theorem int_mul_self_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -a := by omega
    have h2 : 0 ≤ (-a) * (-a) := Int.mul_nonneg h' h'
    grind

namespace Z8

def zero : Z8 := ⟨0, 0, 0, 0⟩
def one : Z8 := ⟨1, 0, 0, 0⟩

def add (x y : Z8) : Z8 := ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩
def sub (x y : Z8) : Z8 := ⟨x.a - y.a, x.b - y.b, x.c - y.c, x.d - y.d⟩
def neg (x : Z8) : Z8 := ⟨-x.a, -x.b, -x.c, -x.d⟩
def smul (k : Int) (x : Z8) : Z8 := ⟨k * x.a, k * x.b, k * x.c, k * x.d⟩

/-- Multiplication by `i = ζ₈²`. -/
def mulS (x : Z8) : Z8 := ⟨-x.c, -x.d, x.a, x.b⟩

/-- Multiplication by `ζ₈ = e^{iπ/4}`. -/
def mulT (x : Z8) : Z8 := ⟨-x.d, x.a, x.b, x.c⟩

/-- Multiplication by `ζ₈⁻¹ = -ζ₈³`. -/
def mulTdg (x : Z8) : Z8 := ⟨x.b, x.c, x.d, -x.a⟩

/-- Ring multiplication in `ℤ[ζ₈]` (`ζ₈⁴ = -1`). -/
def mul (x y : Z8) : Z8 :=
  ⟨x.a * y.a - x.b * y.d - x.c * y.c - x.d * y.b,
   x.a * y.b + x.b * y.a - x.c * y.d - x.d * y.c,
   x.a * y.c + x.b * y.b + x.c * y.a - x.d * y.d,
   x.a * y.d + x.b * y.c + x.c * y.b + x.d * y.a⟩

/-- Rational part of `|z|² = normR z + normI z · √2 ∈ ℤ[√2]`. -/
def normR (z : Z8) : Int :=
  z.a * z.a + z.b * z.b + z.c * z.c + z.d * z.d

/-- `√2`-coefficient of `|z|² = normR z + normI z · √2 ∈ ℤ[√2]`. -/
def normI (z : Z8) : Int :=
  z.a * (z.b - z.d) + z.c * (z.b + z.d)

@[simp] theorem add_zero (x : Z8) : x.add zero = x := by cases x; simp [add, zero]
@[simp] theorem zero_add (x : Z8) : zero.add x = x := by cases x; simp [add, zero]
@[simp] theorem sub_zero (x : Z8) : x.sub zero = x := by cases x; simp [sub, zero]
@[simp] theorem zero_sub (x : Z8) : zero.sub x = x.neg := by cases x; simp [sub, zero, neg]
@[simp] theorem mul_one (x : Z8) : x.mul one = x := by cases x; simp [mul, one]
@[simp] theorem one_mul (x : Z8) : one.mul x = x := by cases x; simp [mul, one]
@[simp] theorem mul_zero (x : Z8) : x.mul zero = zero := by cases x; simp [mul, zero]
@[simp] theorem zero_mul (x : Z8) : zero.mul x = zero := by cases x; simp [mul, zero]

theorem mul_add_left (x y z : Z8) : x.mul (y.add z) = (x.mul y).add (x.mul z) := by
  cases x; cases y; cases z; simp only [mul, add, Z8.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem mul_sub_left (x y z : Z8) : x.mul (y.sub z) = (x.mul y).sub (x.mul z) := by
  cases x; cases y; cases z; simp only [mul, sub, Z8.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem mul_mulS_right (x y : Z8) : x.mul y.mulS = (x.mul y).mulS := by
  cases x; cases y; simp only [mul, mulS, Z8.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem mul_mulT_right (x y : Z8) : x.mul y.mulT = (x.mul y).mulT := by
  cases x; cases y; simp only [mul, mulT, Z8.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem mulS_mulS (x : Z8) : x.mulS.mulS = x.neg := by
  cases x; simp [mulS, neg]

theorem mulT_mulT (x : Z8) : x.mulT.mulT = x.mulS := by
  cases x; simp [mulT, mulS]

theorem mulS_cube_mulT (x : Z8) : x.mulS.mulS.mulS.mulT = x.mulTdg := by
  cases x; simp [mulS, mulT, mulTdg]

theorem mulT_mulTdg (x : Z8) : x.mulT.mulTdg = x := by
  cases x; simp [mulT, mulTdg]

theorem mulTdg_mulT (x : Z8) : x.mulTdg.mulT = x := by
  cases x; simp [mulT, mulTdg]

theorem normR_nonneg (z : Z8) : 0 ≤ z.normR := by
  unfold normR
  have h1 : 0 ≤ z.a * z.a := int_mul_self_nonneg z.a
  have h2 : 0 ≤ z.b * z.b := int_mul_self_nonneg z.b
  have h3 : 0 ≤ z.c * z.c := int_mul_self_nonneg z.c
  have h4 : 0 ≤ z.d * z.d := int_mul_self_nonneg z.d
  omega

theorem normR_sq_ge_two_normI_sq (z : Z8) : 2 * (z.normI * z.normI) ≤ z.normR * z.normR := by
  unfold normR normI
  have h1 : 0 ≤ (z.a * z.a + z.c * z.c - z.b * z.b - z.d * z.d) *
      (z.a * z.a + z.c * z.c - z.b * z.b - z.d * z.d) := int_mul_self_nonneg _
  have h2 : 0 ≤ ((z.a + z.c) * z.d - (z.c - z.a) * z.b) *
      ((z.a + z.c) * z.d - (z.c - z.a) * z.b) := int_mul_self_nonneg _
  have hid :
      (z.a * z.a + z.b * z.b + z.c * z.c + z.d * z.d) *
      (z.a * z.a + z.b * z.b + z.c * z.c + z.d * z.d) -
      2 * ((z.a * (z.b - z.d) + z.c * (z.b + z.d)) * (z.a * (z.b - z.d) + z.c * (z.b + z.d))) =
      (z.a * z.a + z.c * z.c - z.b * z.b - z.d * z.d) *
      (z.a * z.a + z.c * z.c - z.b * z.b - z.d * z.d) +
      2 * (((z.a + z.c) * z.d - (z.c - z.a) * z.b) *
           ((z.a + z.c) * z.d - (z.c - z.a) * z.b)) := by grind
  omega

theorem normR_mulS (z : Z8) : z.mulS.normR = z.normR := by
  cases z; simp only [mulS, normR]; grind

theorem normI_mulS (z : Z8) : z.mulS.normI = z.normI := by
  cases z; simp only [mulS, normI]; grind

theorem normR_mulT (z : Z8) : z.mulT.normR = z.normR := by
  cases z; simp only [mulT, normR]; grind

theorem normI_mulT (z : Z8) : z.mulT.normI = z.normI := by
  cases z; simp only [mulT, normI]; grind

theorem normR_add_sub (x y : Z8) :
    (x.add y).normR + (x.sub y).normR = 2 * (x.normR + y.normR) := by
  cases x; cases y; simp only [add, sub, normR]; grind

theorem normI_add_sub (x y : Z8) :
    (x.add y).normI + (x.sub y).normI = 2 * (x.normI + y.normI) := by
  cases x; cases y; simp only [add, sub, normI]; grind

theorem normR_smul (k : Int) (z : Z8) : (z.smul k).normR = k * k * z.normR := by
  cases z; simp only [smul, normR]; grind

theorem normI_smul (k : Int) (z : Z8) : (z.smul k).normI = k * k * z.normI := by
  cases z; simp only [smul, normI]; grind

theorem normR_mul (x y : Z8) :
    (x.mul y).normR = x.normR * y.normR + 2 * x.normI * y.normI := by
  cases x; cases y; simp only [mul, normR, normI]; grind

theorem normI_mul (x y : Z8) :
    (x.mul y).normI = x.normR * y.normI + x.normI * y.normR := by
  cases x; cases y; simp only [mul, normR, normI]; grind

end Z8

/-! ### Exact `ℤ[√2]` Arithmetic and Nonnegativity -/

/-- Exact element `r + i·√2 ∈ ℤ[√2]`. -/
structure ZSqrt2 where
  r : Int
  i : Int
  deriving DecidableEq, Repr

namespace ZSqrt2

def zero : ZSqrt2 := ⟨0, 0⟩
def ofInt (n : Int) : ZSqrt2 := ⟨n, 0⟩
def add (x y : ZSqrt2) : ZSqrt2 := ⟨x.r + y.r, x.i + y.i⟩
def sub (x y : ZSqrt2) : ZSqrt2 := ⟨x.r - y.r, x.i - y.i⟩
def smul (k : Int) (x : ZSqrt2) : ZSqrt2 := ⟨k * x.r, k * x.i⟩
def mul (x y : ZSqrt2) : ZSqrt2 := ⟨x.r * y.r + 2 * x.i * y.i, x.r * y.i + x.i * y.r⟩
def conj (x : ZSqrt2) : ZSqrt2 := ⟨x.r, -x.i⟩

/-- Exact predicate for `x.r + x.i · √2 ≥ 0` in pure integer arithmetic. -/
def nonneg (x : ZSqrt2) : Prop :=
  (0 ≤ x.r ∧ 0 ≤ x.i) ∨
  (0 ≤ x.r ∧ x.i < 0 ∧ 2 * (x.i * x.i) ≤ x.r * x.r) ∨
  (x.r < 0 ∧ 0 ≤ x.i ∧ x.r * x.r ≤ 2 * (x.i * x.i))

private theorem sq_le_of_nonneg_le {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) :
    a * a ≤ b * b := by
  have h1 : 0 ≤ b - a := by omega
  have h2 : 0 ≤ b + a := by omega
  have h3 : 0 ≤ (b - a) * (b + a) := Int.mul_nonneg h1 h2
  have hid : b * b - a * a = (b - a) * (b + a) := by grind
  omega

private theorem le_of_sq_le {a b : Int} (hb : 0 ≤ b) (hsq : a * a ≤ b * b) :
    a ≤ b := by
  by_contra h
  have hlt : b < a := by omega
  have h1 : 0 < a - b := by omega
  have h2 : 0 < a + b := by omega
  have h3 : 0 < (a - b) * (a + b) := Int.mul_pos h1 h2
  have hid : a * a - b * b = (a - b) * (a + b) := by grind
  omega

theorem nonneg_ofInt {n : Int} (hn : 0 ≤ n) : (ofInt n).nonneg :=
  Or.inl ⟨hn, Int.le_refl 0⟩

theorem nonneg_add {x y : ZSqrt2} (hx : x.nonneg) (hy : y.nonneg) : (x.add y).nonneg := by
  simp only [add, nonneg]
  rcases hx with ⟨hxr, hxi⟩ | ⟨hxr, hxi, hxsq⟩ | ⟨hxr, hxi, hxsq⟩ <;>
  rcases hy with ⟨hyr, hyi⟩ | ⟨hyr, hyi, hysq⟩ | ⟨hyr, hyi, hysq⟩
  · exact Or.inl ⟨by omega, by omega⟩
  · by_cases hi : 0 ≤ x.i + y.i
    · exact Or.inl ⟨by omega, hi⟩
    · refine Or.inr (Or.inl ⟨by omega, by omega, ?_⟩)
      have h1 : -(x.i + y.i) ≤ -y.i := by omega
      have h2 : 0 ≤ -(x.i + y.i) := by omega
      have h3 : (x.i + y.i) * (x.i + y.i) ≤ y.i * y.i := by
        have := sq_le_of_nonneg_le h2 h1; grind
      have h4 : y.r * y.r ≤ (x.r + y.r) * (x.r + y.r) := sq_le_of_nonneg_le hyr (by omega)
      omega
  · by_cases hr : 0 ≤ x.r + y.r
    · exact Or.inl ⟨hr, by omega⟩
    · refine Or.inr (Or.inr ⟨by omega, by omega, ?_⟩)
      have h1 : -(x.r + y.r) ≤ -y.r := by omega
      have h2 : 0 ≤ -(x.r + y.r) := by omega
      have h3 : (x.r + y.r) * (x.r + y.r) ≤ y.r * y.r := by
        have := sq_le_of_nonneg_le h2 h1; grind
      have h4 : y.i * y.i ≤ (x.i + y.i) * (x.i + y.i) := sq_le_of_nonneg_le hyi (by omega)
      omega
  · by_cases hi : 0 ≤ x.i + y.i
    · exact Or.inl ⟨by omega, hi⟩
    · refine Or.inr (Or.inl ⟨by omega, by omega, ?_⟩)
      have h1 : -(x.i + y.i) ≤ -x.i := by omega
      have h2 : 0 ≤ -(x.i + y.i) := by omega
      have h3 : (x.i + y.i) * (x.i + y.i) ≤ x.i * x.i := by
        have := sq_le_of_nonneg_le h2 h1; grind
      have h4 : x.r * x.r ≤ (x.r + y.r) * (x.r + y.r) := sq_le_of_nonneg_le hxr (by omega)
      omega
  · refine Or.inr (Or.inl ⟨by omega, by omega, ?_⟩)
    -- 2*(xi + yi)^2 <= (xr + yr)^2 from 2*xi^2 <= xr^2 and 2*yi^2 <= yr^2
    have hxy : 0 ≤ (x.r * (-y.i) - y.r * (-x.i)) * (x.r * (-y.i) - y.r * (-x.i)) := int_mul_self_nonneg _
    have hprod : 4 * (x.i * x.i) * (y.i * y.i) ≤ (x.r * x.r) * (y.r * y.r) := by
      have ha : 0 ≤ 2 * (x.i * x.i) := by have := int_mul_self_nonneg x.i; omega
      have hb : 0 ≤ 2 * (y.i * y.i) := by have := int_mul_self_nonneg y.i; omega
      have hxi2 : 0 ≤ x.i * x.i := int_mul_self_nonneg x.i
      have h := Int.mul_le_mul hxsq hysq hb (by omega)
      grind
    have hcross : 2 * ((-x.i) * (-y.i)) ≤ x.r * y.r := by
      apply le_of_sq_le (Int.mul_nonneg hxr hyr)
      grind
    grind
  · -- x: xr >= 0, xi < 0, 2*xi^2 <= xr^2; y: yr < 0, yi >= 0, yr^2 <= 2*yi^2
    have hxr_mul : 0 ≤ x.r * y.i := Int.mul_nonneg hxr hyi
    have hprod_le : (-y.r) * (-x.i) ≤ x.r * y.i := by
      apply le_of_sq_le hxr_mul
      have ha : 0 ≤ y.r * y.r := int_mul_self_nonneg y.r
      have hb : 0 ≤ 2 * (x.i * x.i) := by have := int_mul_self_nonneg x.i; omega
      have h := Int.mul_le_mul hysq hxsq hb (by omega)
      grind
    by_cases hr : 0 ≤ x.r + y.r
    · by_cases hi : 0 ≤ x.i + y.i
      · exact Or.inl ⟨hr, hi⟩
      · refine Or.inr (Or.inl ⟨hr, by omega, ?_⟩)
        -- Need 2*(xi + yi)^2 <= (xr + yr)^2, with xi + yi < 0, xr + yr >= 0
        -- Note xr >= -yr > 0 and -xi > yi >= 0
        -- Multiply by xr^2 > 0? Even simpler: (xr + yr)*xr >= xr^2 + yr*xr
        -- Actually use (x.r + y.r)^2 - 2*(x.i + y.i)^2:
        -- Since -y.r <= x.r and y.i < -x.i:
        -- Wait: we have y.r^2 <= 2*y.i^2 and 2*x.i^2 <= x.r^2.
        -- So 2*(-xi - yi)*(-xi) <= 2*xi^2 <= xr^2 ... wait:
        -- Use 2*(xi*yi) <= xr*yr? Wait xi < 0, yi >= 0, yr < 0, xr >= 0, so
        -- xr*yr = -(xr*(-yr)) and 2*xi*yi = -(2*(-xi)*yi).
        -- We need xr^2 + yr^2 + 2*xr*yr >= 2*xi^2 + 2*yi^2 + 4*xi*yi
        -- i.e. (xr^2 - 2*xi^2) + (2*yi^2 - yr^2)? No, opposite sign!
        -- Wait: we know (-yr)*xr <= ? No, we know xr >= -yr > 0 and -xi > yi >= 0.
        -- Notice: (xr + yr)*(-xi) = xr*(-xi) - (-yr)*(-xi) >= xr*(-xi) - xr*yi = xr*(-xi - yi)!
        -- And 2*(-xi)^2 <= xr^2, so (-xi)^2 * 2 <= xr^2.
        -- Multiply (xr + yr)*(-xi) >= xr*(-xi - yi) >= 0 and square both sides!
        have hpos : 0 ≤ x.r * (-(x.i + y.i)) := Int.mul_nonneg hxr (by omega)
        have hlin : x.r * (-(x.i + y.i)) ≤ (x.r + y.r) * (-x.i) := by
          have : x.r * (-x.i) - (-y.r) * (-x.i) = (x.r + y.r) * (-x.i) := by grind
          have : x.r * (-(x.i + y.i)) = x.r * (-x.i) - x.r * y.i := by grind
          omega
        have hsq := sq_le_of_nonneg_le hpos hlin
        -- hsq: xr^2 * (xi+yi)^2 <= (xr+yr)^2 * xi^2
        -- Multiply by 2: 2 * xr^2 * (xi+yi)^2 <= (xr+yr)^2 * (2 * xi^2) <= (xr+yr)^2 * xr^2!
        have hxr_pos : 0 < x.r * x.r := Int.mul_pos (by omega) (by omega)
        have hmul : (x.r + y.r) * (x.r + y.r) * (2 * (x.i * x.i)) ≤
            (x.r + y.r) * (x.r + y.r) * (x.r * x.r) :=
          Int.mul_le_mul_of_nonneg_left hxsq (int_mul_self_nonneg _)
        have hstep : 2 * ((x.i + y.i) * (x.i + y.i)) * (x.r * x.r) ≤
            ((x.r + y.r) * (x.r + y.r)) * (x.r * x.r) := by grind
        exact Int.le_of_mul_le_mul_right hstep hxr_pos
    · by_cases hi : 0 ≤ x.i + y.i
      · refine Or.inr (Or.inr ⟨by omega, hi, ?_⟩)
        -- Symmetric: xr + yr < 0 (so -yr > xr >= 0), xi + yi >= 0 (so yi >= -xi > 0)
        -- (xi + yi)*(-yr) = yi*(-yr) - (-xi)*(-yr) >= yi*(-yr) - yi*xr = yi*(-yr - xr) >= 0!
        have hpos : 0 ≤ y.i * (-(x.r + y.r)) := Int.mul_nonneg hyi (by omega)
        have hlin : y.i * (-(x.r + y.r)) ≤ (x.i + y.i) * (-y.r) := by
          have h1 : y.i * (-y.r) - (-y.r) * (-x.i) = (x.i + y.i) * (-y.r) := by grind
          have h2 : y.i * (-(x.r + y.r)) = y.i * (-y.r) - x.r * y.i := by grind
          omega
        have hsq := sq_le_of_nonneg_le hpos hlin
        have hyi_pos : 0 < y.i * y.i := Int.mul_pos (by omega) (by omega)
        have hmul : (x.i + y.i) * (x.i + y.i) * (y.r * y.r) ≤
            (x.i + y.i) * (x.i + y.i) * (2 * (y.i * y.i)) :=
          Int.mul_le_mul_of_nonneg_left hysq (int_mul_self_nonneg _)
        have hstep : ((x.r + y.r) * (x.r + y.r)) * (y.i * y.i) ≤
            (2 * ((x.i + y.i) * (x.i + y.i))) * (y.i * y.i) := by grind
        exact Int.le_of_mul_le_mul_right hstep hyi_pos
      · -- Impossible: xr + yr < 0 => xr < -yr, xi + yi < 0 => yi < -xi => xr*yi < (-yr)*(-xi), contradicts hprod_le!
        have h1 : x.r * y.i ≤ (-y.r) * y.i := Int.mul_le_mul_of_nonneg_right (by omega) hyi
        have h2 : (-y.r) * y.i < (-y.r) * (-x.i) := Int.mul_lt_mul_of_pos_left (by omega) (by omega)
        omega
  · by_cases hr : 0 ≤ x.r + y.r
    · exact Or.inl ⟨hr, by omega⟩
    · refine Or.inr (Or.inr ⟨by omega, by omega, ?_⟩)
      have h1 : -(x.r + y.r) ≤ -x.r := by omega
      have h2 : 0 ≤ -(x.r + y.r) := by omega
      have h3 : (x.r + y.r) * (x.r + y.r) ≤ x.r * x.r := by
        have := sq_le_of_nonneg_le h2 h1; grind
      have h4 : x.i * x.i ≤ (x.i + y.i) * (x.i + y.i) := sq_le_of_nonneg_le hxi (by omega)
      omega
  · -- Symmetric to (2, 3): x has xr < 0, xi >= 0; y has yr >= 0, yi < 0
    have hyr_mul : 0 ≤ y.r * x.i := Int.mul_nonneg hyr hxi
    have hprod_le : (-x.r) * (-y.i) ≤ y.r * x.i := by
      apply le_of_sq_le hyr_mul
      have hb : 0 ≤ 2 * (y.i * y.i) := by have := int_mul_self_nonneg y.i; omega
      have hxi2 : 0 ≤ x.i * x.i := int_mul_self_nonneg x.i
      have h := Int.mul_le_mul hxsq hysq hb (by omega)
      grind
    by_cases hr : 0 ≤ x.r + y.r
    · by_cases hi : 0 ≤ x.i + y.i
      · exact Or.inl ⟨hr, hi⟩
      · refine Or.inr (Or.inl ⟨hr, by omega, ?_⟩)
        have hpos : 0 ≤ y.r * (-(x.i + y.i)) := Int.mul_nonneg hyr (by omega)
        have hlin : y.r * (-(x.i + y.i)) ≤ (x.r + y.r) * (-y.i) := by
          have : y.r * (-y.i) - (-x.r) * (-y.i) = (x.r + y.r) * (-y.i) := by grind
          have : y.r * (-(x.i + y.i)) = y.r * (-y.i) - y.r * x.i := by grind
          omega
        have hsq := sq_le_of_nonneg_le hpos hlin
        have hyr_pos : 0 < y.r * y.r := Int.mul_pos (by omega) (by omega)
        have hmul : (x.r + y.r) * (x.r + y.r) * (2 * (y.i * y.i)) ≤
            (x.r + y.r) * (x.r + y.r) * (y.r * y.r) :=
          Int.mul_le_mul_of_nonneg_left hysq (int_mul_self_nonneg _)
        have hstep : 2 * ((x.i + y.i) * (x.i + y.i)) * (y.r * y.r) ≤
            ((x.r + y.r) * (x.r + y.r)) * (y.r * y.r) := by grind
        exact Int.le_of_mul_le_mul_right hstep hyr_pos
    · by_cases hi : 0 ≤ x.i + y.i
      · refine Or.inr (Or.inr ⟨by omega, hi, ?_⟩)
        have hpos : 0 ≤ x.i * (-(x.r + y.r)) := Int.mul_nonneg hxi (by omega)
        have hlin : x.i * (-(x.r + y.r)) ≤ (x.i + y.i) * (-x.r) := by
          have h1 : x.i * (-x.r) - (-x.r) * (-y.i) = (x.i + y.i) * (-x.r) := by grind
          have h2 : x.i * (-(x.r + y.r)) = x.i * (-x.r) - y.r * x.i := by grind
          omega
        have hsq := sq_le_of_nonneg_le hpos hlin
        have hxi_pos : 0 < x.i * x.i := Int.mul_pos (by omega) (by omega)
        have hmul : (x.i + y.i) * (x.i + y.i) * (x.r * x.r) ≤
            (x.i + y.i) * (x.i + y.i) * (2 * (x.i * x.i)) :=
          Int.mul_le_mul_of_nonneg_left hxsq (int_mul_self_nonneg _)
        have hstep : ((x.r + y.r) * (x.r + y.r)) * (x.i * x.i) ≤
            (2 * ((x.i + y.i) * (x.i + y.i))) * (x.i * x.i) := by grind
        exact Int.le_of_mul_le_mul_right hstep hxi_pos
      · have h1 : y.r * x.i ≤ (-x.r) * x.i := Int.mul_le_mul_of_nonneg_right (by omega) hxi
        have h2 : (-x.r) * x.i < (-x.r) * (-y.i) := Int.mul_lt_mul_of_pos_left (by omega) (by omega)
        omega
  · refine Or.inr (Or.inr ⟨by omega, by omega, ?_⟩)
    have hprod : (x.r * x.r) * (y.r * y.r) ≤ 4 * (x.i * x.i) * (y.i * y.i) := by
      have ha : 0 ≤ x.r * x.r := int_mul_self_nonneg x.r
      have hb : 0 ≤ y.r * y.r := int_mul_self_nonneg y.r
      have h := Int.mul_le_mul hxsq hysq hb (by omega)
      grind
    have hcross : (-x.r) * (-y.r) ≤ 2 * (x.i * y.i) := by
      apply le_of_sq_le (by have := Int.mul_nonneg hxi hyi; omega)
      grind
    grind

theorem nonneg_smul {k : Int} (hk : 0 ≤ k) {x : ZSqrt2} (hx : x.nonneg) : (x.smul k).nonneg := by
  by_cases hk0 : k = 0
  · subst hk0; exact Or.inl ⟨by simp [smul], by simp [smul]⟩
  · have hkp : 0 < k := by omega
    have hk2 : 0 ≤ k * k := int_mul_self_nonneg k
    rcases hx with ⟨hr, hi⟩ | ⟨hr, hi, hsq⟩ | ⟨hr, hi, hsq⟩
    · exact Or.inl ⟨Int.mul_nonneg hk hr, Int.mul_nonneg hk hi⟩
    · refine Or.inr (Or.inl ⟨Int.mul_nonneg hk hr, Int.mul_neg_of_pos_of_neg hkp hi, ?_⟩)
      have h := Int.mul_le_mul_of_nonneg_left hsq hk2
      simp only [smul]; grind
    · refine Or.inr (Or.inr ⟨Int.mul_neg_of_pos_of_neg hkp hr, Int.mul_nonneg hk hi, ?_⟩)
      have h := Int.mul_le_mul_of_nonneg_left hsq hk2
      simp only [smul]; grind

theorem nonneg_mul {x y : ZSqrt2} (hx : x.nonneg) (hy : y.nonneg) : (x.mul y).nonneg := by
  cases x with | mk xr xi =>
  cases y with | mk yr yi =>
  simp only [nonneg] at hx hy
  rcases hx with ⟨hxr, hxi⟩ | ⟨hxr, hxi, hxsq⟩ | ⟨hxr, hxi, hxsq⟩ <;>
  rcases hy with ⟨hyr, hyi⟩ | ⟨hyr, hyi, hysq⟩ | ⟨hyr, hyi, hysq⟩
  · exact Or.inl ⟨by have := Int.mul_nonneg hxr hyr; have := Int.mul_nonneg hxi hyi; simp only [mul]; grind,
                  by have := Int.mul_nonneg hxr hyi; have := Int.mul_nonneg hxi hyr; simp only [mul]; omega⟩
  · have h1 : (ZSqrt2.mk yr yi |>.smul xr).nonneg := nonneg_smul hxr (Or.inr (Or.inl ⟨hyr, hyi, hysq⟩))
    have h2 : (⟨2 * xi * yi, xi * yr⟩ : ZSqrt2).nonneg := by
      by_cases hxi0 : xi = 0
      · subst hxi0; exact Or.inl ⟨by simp, by simp⟩
      · refine Or.inr (Or.inr ⟨?_, Int.mul_nonneg hxi hyr, ?_⟩)
        · have := Int.mul_neg_of_pos_of_neg (by omega : 0 < xi) hyi; grind
        · have h := Int.mul_le_mul_of_nonneg_left hysq (by have := int_mul_self_nonneg xi; omega : 0 ≤ 2 * (xi * xi))
          grind
    have heq : (ZSqrt2.mk xr xi).mul (ZSqrt2.mk yr yi) = ((ZSqrt2.mk yr yi).smul xr).add ⟨2 * xi * yi, xi * yr⟩ := by
      simp only [mul, smul, add]
    rw [heq]; exact nonneg_add h1 h2
  · have h1 : (ZSqrt2.mk yr yi |>.smul xr).nonneg := nonneg_smul hxr (Or.inr (Or.inr ⟨hyr, hyi, hysq⟩))
    have h2 : (⟨2 * xi * yi, xi * yr⟩ : ZSqrt2).nonneg := by
      by_cases hxi0 : xi = 0
      · subst hxi0; exact Or.inl ⟨by simp, by simp⟩
      · refine Or.inr (Or.inl ⟨by have := Int.mul_nonneg hxi hyi; grind,
          Int.mul_neg_of_pos_of_neg (by omega : 0 < xi) hyr, ?_⟩)
        have h := Int.mul_le_mul_of_nonneg_left hysq (by have := int_mul_self_nonneg xi; omega : 0 ≤ 2 * (xi * xi))
        grind
    have heq : (ZSqrt2.mk xr xi).mul (ZSqrt2.mk yr yi) = ((ZSqrt2.mk yr yi).smul xr).add ⟨2 * xi * yi, xi * yr⟩ := by
      simp only [mul, smul, add]
    rw [heq]; exact nonneg_add h1 h2
  · have h1 : (ZSqrt2.mk xr xi |>.smul yr).nonneg := nonneg_smul hyr (Or.inr (Or.inl ⟨hxr, hxi, hxsq⟩))
    have h2 : (⟨2 * xi * yi, xr * yi⟩ : ZSqrt2).nonneg := by
      by_cases hyi0 : yi = 0
      · subst hyi0; exact Or.inl ⟨by simp, by simp⟩
      · refine Or.inr (Or.inr ⟨?_, Int.mul_nonneg hxr hyi, ?_⟩)
        · have := Int.mul_neg_of_pos_of_neg (by omega : 0 < yi) hxi; grind
        · have h := Int.mul_le_mul_of_nonneg_left hxsq (by have := int_mul_self_nonneg yi; omega : 0 ≤ 2 * (yi * yi))
          grind
    have heq : (ZSqrt2.mk xr xi).mul (ZSqrt2.mk yr yi) = ((ZSqrt2.mk xr xi).smul yr).add ⟨2 * xi * yi, xr * yi⟩ := by
      simp only [mul, smul, add]; grind
    rw [heq]; exact nonneg_add h1 h2
  · refine Or.inr (Or.inl ⟨by have := Int.mul_nonneg hxr hyr; have := Int.mul_pos (by omega : 0 < -xi) (by omega : 0 < -yi); simp only [mul]; grind,
      by have h1 : xr * yi ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos hxr (by omega)
         have h2 : xi * yr ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) hyr
         have hxrp : 0 < xr := by
           have : 0 < 2 * (xi * xi) := by have := Int.mul_pos (by omega : 0 < -xi) (by omega : 0 < -xi); grind
           by_contra h; have h0 : xr = 0 := by omega
           subst h0; omega
         have h1' : xr * yi < 0 := Int.mul_neg_of_pos_of_neg hxrp hyi
         simp only [mul]; omega, ?_⟩)
    have hprod : 0 ≤ (xr * xr - 2 * (xi * xi)) * (yr * yr - 2 * (yi * yi)) :=
      Int.mul_nonneg (by omega) (by omega)
    simp only [mul]; grind
  · have hmi : 0 ≤ xr * yi + xi * yr := by
      have h1 := Int.mul_nonneg hxr hyi
      have h2 : 0 ≤ xi * yr := by
        have := Int.mul_pos (by omega : 0 < -xi) (by omega : 0 < -yr); grind
      omega
    by_cases hmr : 0 ≤ xr * yr + 2 * xi * yi
    · exact Or.inl ⟨hmr, hmi⟩
    · refine Or.inr (Or.inr ⟨by simp only [mul]; omega, by simp only [mul]; exact hmi, ?_⟩)
      have hprod : 0 ≤ (xr * xr - 2 * (xi * xi)) * (2 * (yi * yi) - yr * yr) :=
        Int.mul_nonneg (by omega) (by omega)
      simp only [mul]; grind
  · have h1 : (ZSqrt2.mk xr xi |>.smul yr).nonneg := nonneg_smul hyr (Or.inr (Or.inr ⟨hxr, hxi, hxsq⟩))
    have h2 : (⟨2 * xi * yi, xr * yi⟩ : ZSqrt2).nonneg := by
      by_cases hyi0 : yi = 0
      · subst hyi0; exact Or.inl ⟨by simp, by simp⟩
      · refine Or.inr (Or.inl ⟨by have := Int.mul_nonneg hxi hyi; grind,
          by have := Int.mul_neg_of_pos_of_neg (by omega : 0 < yi) hxr; grind, ?_⟩)
        have h := Int.mul_le_mul_of_nonneg_left hxsq (by have := int_mul_self_nonneg yi; omega : 0 ≤ 2 * (yi * yi))
        grind
    have heq : (ZSqrt2.mk xr xi).mul (ZSqrt2.mk yr yi) = ((ZSqrt2.mk xr xi).smul yr).add ⟨2 * xi * yi, xr * yi⟩ := by
      simp only [mul, smul, add]; grind
    rw [heq]; exact nonneg_add h1 h2
  · have hmi : 0 ≤ xr * yi + xi * yr := by
      have h1 : 0 ≤ xr * yi := by
        have := Int.mul_pos (by omega : 0 < -xr) (by omega : 0 < -yi); grind
      have h2 := Int.mul_nonneg hxi hyr
      omega
    by_cases hmr : 0 ≤ xr * yr + 2 * xi * yi
    · exact Or.inl ⟨hmr, hmi⟩
    · refine Or.inr (Or.inr ⟨by simp only [mul]; omega, by simp only [mul]; exact hmi, ?_⟩)
      have hprod : 0 ≤ (2 * (xi * xi) - xr * xr) * (yr * yr - 2 * (yi * yi)) :=
        Int.mul_nonneg (by omega) (by omega)
      simp only [mul]; grind
  · have hmr : 0 ≤ xr * yr + 2 * xi * yi := by
      have h1 : 0 < xr * yr := by have := Int.mul_pos (by omega : 0 < -xr) (by omega : 0 < -yr); grind
      have h2 := Int.mul_nonneg hxi hyi
      have h3 : 2 * xi * yi = 2 * (xi * yi) := by grind
      omega
    by_cases hmi : 0 ≤ xr * yi + xi * yr
    · exact Or.inl ⟨hmr, hmi⟩
    · refine Or.inr (Or.inl ⟨hmr, by simp only [mul]; omega, ?_⟩)
      have hprod : 0 ≤ (2 * (xi * xi) - xr * xr) * (2 * (yi * yi) - yr * yr) :=
        Int.mul_nonneg (by omega) (by omega)
      simp only [mul]; grind

/-- Key pure-integer threshold lemma: if `81·(R + I√2) ≥ 64·D` and `R - I√2 ≥ 0`,
    then `3·(R + I) ≥ 2·D`. (Uses `54756 > 52488`.) -/
theorem threshold_5copy {R I D : Int}
    (hR0 : 0 ≤ R) (hD0 : 0 ≤ D)
    (hAccept : (⟨81 * R - 64 * D, 81 * I⟩ : ZSqrt2).nonneg)
    (hConj : (⟨R, -I⟩ : ZSqrt2).nonneg) :
    2 * D ≤ 3 * (R + I) := by
  simp only [nonneg] at hAccept hConj
  by_cases hI : I ≤ 0
  · -- When I <= 0, 81*R - 64*D >= -81*I*sqrt(2) >= -81*I, so 81*(R + I) >= 64*D >= 54*D
    rcases hAccept with ⟨h1, h2⟩ | ⟨h1, h2, hsq⟩ | ⟨h1, h2, hsq⟩
    · omega
    · have hle : (-81 * I) ≤ 81 * R - 64 * D := by
        apply le_of_sq_le h1
        have : 0 ≤ (81 * I) * (81 * I) := int_mul_self_nonneg _
        grind
      omega
    · have hI0 : I = 0 := by omega
      subst hI0
      have : 0 < (64 * D - 81 * R) * (64 * D - 81 * R) := Int.mul_pos (by omega) (by omega)
      grind
  · -- I > 0: from hConj, R >= 0 and 2*I^2 <= R^2
    have hIp : 0 < I := by omega
    have hRsq : 2 * (I * I) ≤ R * R := by
      rcases hConj with ⟨_, h2⟩ | ⟨_, _, hsq⟩ | ⟨_, h2, _⟩
      · omega
      · grind
      · omega
    -- 5*R >= 7*I since (7*I)^2 = 49*I^2 <= 50*I^2 <= 25*R^2 = (5*R)^2
    have h5R : 7 * I ≤ 5 * R := by
      apply le_of_sq_le (by omega)
      have h1 : (7 * I) * (7 * I) = 49 * (I * I) := by grind
      have h2 : (5 * R) * (5 * R) = 25 * (R * R) := by grind
      have hI2 : 0 ≤ I * I := int_mul_self_nonneg I
      omega
    by_cases h81 : 64 * D ≤ 81 * R
    · omega
    · -- 81*R - 64*D < 0, so from hAccept: (64*D - 81*R)^2 <= 2*(81*I)^2
      have hsq : (64 * D - 81 * R) * (64 * D - 81 * R) ≤ 2 * ((81 * I) * (81 * I)) := by
        rcases hAccept with ⟨h1, _⟩ | ⟨h1, _, _⟩ | ⟨_, _, hsq⟩
        · omega
        · omega
        · grind
      -- Need 2*(64*D - 81*R) <= 3*(10*R + 64*I), which gives 128*D <= 192*(R + I), i.e. 2*D <= 3*(R + I)
      have hlin : 2 * (64 * D - 81 * R) ≤ 3 * (10 * R + 64 * I) := by
        apply le_of_sq_le (by omega)
        have hRHS : 234 * I ≤ 3 * (10 * R + 64 * I) := by omega
        have hRHSsq : (234 * I) * (234 * I) ≤ (3 * (10 * R + 64 * I)) * (3 * (10 * R + 64 * I)) :=
          sq_le_of_nonneg_le (by omega) hRHS
        have hLHSsq : (2 * (64 * D - 81 * R)) * (2 * (64 * D - 81 * R)) ≤ 52488 * (I * I) := by grind
        have hI2 : 0 ≤ I * I := int_mul_self_nonneg I
        grind
      omega

end ZSqrt2

/-- Exact 5-copy majority amplification inequality in `ℤ[√2]`:
    if `P ≥ 0`, `Q ≥ 0`, and `P - 2Q ≥ 0`, then
    `81·(10 P³ Q² + 5 P⁴ Q + P⁵) ≥ 64·(P + Q)⁵`. -/
theorem maj5_amplify_zsqrt2 (P Q : ZSqrt2)
    (hQ : Q.nonneg) (hX : (P.sub (Q.smul 2)).nonneg) :
    let P2 := P.mul P
    let P3 := P2.mul P
    let P4 := P3.mul P
    let P5 := P4.mul P
    let Q2 := Q.mul Q
    let P5_maj := ((P3.mul Q2).smul 10).add (((P4.mul Q).smul 5).add P5)
    let D := P.add Q
    let D2 := D.mul D
    let D4 := D2.mul D2
    let D5 := D4.mul D
    ((P5_maj.smul 81).sub (D5.smul 64)).nonneg := by
  intro P2 P3 P4 P5 Q2 P5_maj D D2 D4 D5
  let X := P.sub (Q.smul 2)
  have hQ2 := ZSqrt2.nonneg_mul hQ hQ
  have hQ3 := ZSqrt2.nonneg_mul hQ2 hQ
  have hQ4 := ZSqrt2.nonneg_mul hQ3 hQ
  have hX2 := ZSqrt2.nonneg_mul hX hX
  have hX3 := ZSqrt2.nonneg_mul hX2 hX
  have hX4 := ZSqrt2.nonneg_mul hX3 hX
  have hX5 := ZSqrt2.nonneg_mul hX4 hX
  let Q3 := Q2.mul Q
  let Q4 := Q3.mul Q
  let X2 := X.mul X
  let X3 := X2.mul X
  let X4 := X3.mul X
  let X5 := X4.mul X
  let T1 := (Q4.mul X).smul 3240
  let T2 := (Q3.mul X2).smul 3780
  let T3 := (Q2.mul X3).smul 1530
  let T4 := (Q.mul X4).smul 255
  let T5 := X5.smul 17
  have hT1 : T1.nonneg := ZSqrt2.nonneg_smul (by omega) (ZSqrt2.nonneg_mul hQ4 hX)
  have hT2 : T2.nonneg := ZSqrt2.nonneg_smul (by omega) (ZSqrt2.nonneg_mul hQ3 hX2)
  have hT3 : T3.nonneg := ZSqrt2.nonneg_smul (by omega) (ZSqrt2.nonneg_mul hQ2 hX3)
  have hT4 : T4.nonneg := ZSqrt2.nonneg_smul (by omega) (ZSqrt2.nonneg_mul hQ hX4)
  have hT5 : T5.nonneg := ZSqrt2.nonneg_smul (by omega) hX5
  have hAll : (T1.add (T2.add (T3.add (T4.add T5)))).nonneg :=
    ZSqrt2.nonneg_add hT1 (ZSqrt2.nonneg_add hT2 (ZSqrt2.nonneg_add hT3 (ZSqrt2.nonneg_add hT4 hT5)))
  have hEq : (P5_maj.smul 81).sub (D5.smul 64) = T1.add (T2.add (T3.add (T4.add T5))) := by
    cases P with | mk pr pi =>
    cases Q with | mk qr qi =>
    simp only [P5_maj, P5, P4, P3, P2, Q2, D5, D4, D2, D,
      T1, T2, T3, T4, T5, Q4, Q3, X5, X4, X3, X2, X,
      ZSqrt2.add, ZSqrt2.sub, ZSqrt2.mul, ZSqrt2.smul, ZSqrt2.mk.injEq]
    constructor <;> grind
  rw [hEq]
  exact hAll


/-! ## Section 2: Standard Complex Clifford+T Model (`{H, S, T, CNOT}` over `ℤ[ζ₈]`) -/

/-- Exact integer sum over all `2^m` computational basis states. -/
def sumOverInt : (m : Nat) → (Bits m → Int) → Int
  | 0, f => f .nil
  | m + 1, f =>
    sumOverInt m (fun bs => f (.cons false bs)) +
    sumOverInt m (fun bs => f (.cons true bs))

theorem sumOverInt_zero {m : Nat} : sumOverInt m (fun _ => 0) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [sumOverInt, ih]

theorem sumOverInt_congr {m : Nat} {f g : Bits m → Int} (h : ∀ bs, f bs = g bs) :
    sumOverInt m f = sumOverInt m g := by
  induction m with
  | zero => exact h .nil
  | succ m ih =>
    simp only [sumOverInt]
    rw [ih (fun bs => h (.cons false bs)), ih (fun bs => h (.cons true bs))]

theorem sumOverInt_add {m : Nat} (f g : Bits m → Int) :
    sumOverInt m (fun bs => f bs + g bs) = sumOverInt m f + sumOverInt m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumOverInt, ih]
    omega

theorem sumOverInt_const_mul {m : Nat} (c : Int) (f : Bits m → Int) :
    sumOverInt m (fun bs => c * f bs) = c * sumOverInt m f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumOverInt, ih]
    grind

theorem sumOverInt_ite_eq {m : Nat} (target : Bits m) (v : Int) :
    sumOverInt m (fun bs => if bs = target then v else 0) = v := by
  induction target with
  | nil => rfl
  | cons b rest ih =>
    cases b with
    | false =>
      simp only [sumOverInt]
      have h1 : sumOverInt _ (fun bs => if Bits.cons false bs = Bits.cons false rest then v else 0) =
          sumOverInt _ (fun bs => if bs = rest then v else 0) :=
        sumOverInt_congr (fun bs => by simp)
      have h2 : sumOverInt _ (fun bs => if Bits.cons true bs = Bits.cons false rest then v else 0) =
          sumOverInt _ (fun _ => 0) :=
        sumOverInt_congr (fun bs => by simp)
      rw [h1, h2, ih, sumOverInt_zero]; omega
    | true =>
      simp only [sumOverInt]
      have h1 : sumOverInt _ (fun bs => if Bits.cons false bs = Bits.cons true rest then v else 0) =
          sumOverInt _ (fun _ => 0) :=
        sumOverInt_congr (fun bs => by simp)
      have h2 : sumOverInt _ (fun bs => if Bits.cons true bs = Bits.cons true rest then v else 0) =
          sumOverInt _ (fun bs => if bs = rest then v else 0) :=
        sumOverInt_congr (fun bs => by simp)
      rw [h1, h2, ih, sumOverInt_zero]; omega

theorem sumOverInt_nonneg {m : Nat} {f : Bits m → Int} (hf : ∀ bs, 0 ≤ f bs) :
    0 ≤ sumOverInt m f := by
  induction m with
  | zero => exact hf .nil
  | succ m ih =>
    simp only [sumOverInt]
    have h1 := ih (fun bs => hf (.cons false bs))
    have h2 := ih (fun bs => hf (.cons true bs))
    omega

theorem sumOverInt_flip {m : Nat} (t : Fin m) (f : Bits m → Int) :
    sumOverInt m (fun bs => f (bs.flip t)) = sumOverInt m f := by
  induction m with
  | zero => exact Fin.elim0 t
  | succ m ih =>
    cases t with | mk idx h =>
    cases idx with
    | zero =>
      simp only [sumOverInt]
      have h1 : sumOverInt m (fun bs => f (Bits.flip (Bits.cons false bs) ⟨0, h⟩)) =
          sumOverInt m (fun bs => f (Bits.cons true bs)) :=
        sumOverInt_congr (fun _ => rfl)
      have h2 : sumOverInt m (fun bs => f (Bits.flip (Bits.cons true bs) ⟨0, h⟩)) =
          sumOverInt m (fun bs => f (Bits.cons false bs)) :=
        sumOverInt_congr (fun _ => rfl)
      rw [h1, h2]; omega
    | succ k =>
      simp only [sumOverInt]
      have h1 := ih ⟨k, Nat.lt_of_succ_lt_succ h⟩ (fun bs => f (.cons false bs))
      have h2 := ih ⟨k, Nat.lt_of_succ_lt_succ h⟩ (fun bs => f (.cons true bs))
      rw [← h1, ← h2]
      congr 1 <;> apply sumOverInt_congr <;> intro bs <;> rfl

theorem sumOverInt_cnot {m : Nat} (c t : Fin m) (hct : c ≠ t) (f : Bits m → Int) :
    sumOverInt m (fun bs => if bs.get c then f (bs.flip t) else f bs) = sumOverInt m f := by
  -- Split by bs.get c: when false, identity; when true, flip t preserves bs.get c!
  have h1 : sumOverInt m (fun bs => if bs.get c then f (bs.flip t) else f bs) =
      sumOverInt m (fun bs => if bs.get c then f (bs.flip t) else 0) +
      sumOverInt m (fun bs => if bs.get c then 0 else f bs) := by
    rw [← sumOverInt_add]
    apply sumOverInt_congr; intro bs; cases bs.get c <;> simp
  have h2 : sumOverInt m (fun bs => if bs.get c then f (bs.flip t) else 0) =
      sumOverInt m (fun bs => if bs.get c then f bs else 0) := by
    rw [← sumOverInt_flip t (fun bs => if bs.get c then f bs else 0)]
    apply sumOverInt_congr; intro bs
    have hget : (bs.flip t).get c = bs.get c := Bits.get_set_ne bs hct.symm _
    rw [hget]
  rw [h1, h2, ← sumOverInt_add]
  apply sumOverInt_congr; intro bs; cases bs.get c <;> simp

theorem sumOverInt_pair_set {m : Nat} (t : Fin m) (f : Bits m → Int) :
    sumOverInt m (fun bs => f (bs.set t false) + f (bs.set t true)) = 2 * sumOverInt m f := by
  have h1 : sumOverInt m (fun bs => f (bs.set t false)) =
      sumOverInt m (fun bs => if bs.get t then 0 else 2 * f bs) := by
    -- Split by bs.get t: bs.set t false maps both (t=false) and (t=true) to (t=false)
    have ha : sumOverInt m (fun bs => f (bs.set t false)) =
        sumOverInt m (fun bs => if bs.get t then f (bs.set t false) else 0) +
        sumOverInt m (fun bs => if bs.get t then 0 else f (bs.set t false)) := by
      rw [← sumOverInt_add]; apply sumOverInt_congr; intro bs; cases bs.get t <;> simp
    have hb : sumOverInt m (fun bs => if bs.get t then f (bs.set t false) else 0) =
        sumOverInt m (fun bs => if bs.get t then 0 else f bs) := by
      rw [← sumOverInt_flip t (fun bs => if bs.get t then 0 else f bs)]
      apply sumOverInt_congr; intro bs
      have hg : (bs.flip t).get t = !(bs.get t) := Bits.get_set_same bs t _
      rw [hg]
      cases hbt : bs.get t with
      | false => simp
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        congr 1; unfold Bits.flip; rw [hbt]; rfl
    have hc : sumOverInt m (fun bs => if bs.get t then 0 else f (bs.set t false)) =
        sumOverInt m (fun bs => if bs.get t then 0 else f bs) := by
      apply sumOverInt_congr; intro bs
      cases hbt : bs.get t with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        congr 1; rw [← hbt, Bits.set_get]
    rw [ha, hb, hc, ← sumOverInt_add]
    apply sumOverInt_congr; intro bs; cases bs.get t <;> simp <;> omega
  have h2 : sumOverInt m (fun bs => f (bs.set t true)) =
      sumOverInt m (fun bs => if bs.get t then 2 * f bs else 0) := by
    have ha : sumOverInt m (fun bs => f (bs.set t true)) =
        sumOverInt m (fun bs => if bs.get t then f (bs.set t true) else 0) +
        sumOverInt m (fun bs => if bs.get t then 0 else f (bs.set t true)) := by
      rw [← sumOverInt_add]; apply sumOverInt_congr; intro bs; cases bs.get t <;> simp
    have hb : sumOverInt m (fun bs => if bs.get t then 0 else f (bs.set t true)) =
        sumOverInt m (fun bs => if bs.get t then f bs else 0) := by
      rw [← sumOverInt_flip t (fun bs => if bs.get t then f bs else 0)]
      apply sumOverInt_congr; intro bs
      have hg : (bs.flip t).get t = !(bs.get t) := Bits.get_set_same bs t _
      rw [hg]
      cases hbt : bs.get t with
      | true => simp
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        congr 1; unfold Bits.flip; rw [hbt]; rfl
    have hc : sumOverInt m (fun bs => if bs.get t then f (bs.set t true) else 0) =
        sumOverInt m (fun bs => if bs.get t then f bs else 0) := by
      apply sumOverInt_congr; intro bs
      cases hbt : bs.get t with
      | false => rfl
      | true =>
        simp only [↓reduceIte]
        congr 1; rw [← hbt, Bits.set_get]
    rw [ha, hb, hc, ← sumOverInt_add]
    apply sumOverInt_congr; intro bs; cases bs.get t <;> simp <;> omega
  rw [sumOverInt_add, h1, h2, ← sumOverInt_add, ← sumOverInt_const_mul]
  apply sumOverInt_congr; intro bs; cases bs.get t <;> simp <;> omega

theorem sumOverInt_ofNat {m : Nat} (f : Bits m → Nat) :
    sumOverInt m (fun bs => (f bs : Int)) = (sumOver m f : Int) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumOverInt, sumOver, ih, Int.natCast_add]

/-- Standard complex Clifford+T gate set `{H, S, T, CNOT}`. -/
inductive CTGate (m : Nat) where
  | h (target : Fin m)
  | s (target : Fin m)
  | t (target : Fin m)
  | cnot (ctrl target : Fin m) (h : ctrl ≠ target)

/-- Complex quantum state with exact `ℤ[ζ₈]` amplitudes `amp bs / (√2)^hadamards`. -/
structure CTState (m : Nat) where
  amp : Bits m → Z8
  hadamards : Nat

def ctBasisState {m : Nat} (s : Bits m) : CTState m where
  amp := fun bs => if bs = s then Z8.one else Z8.zero
  hadamards := 0

def applyCTGate {m : Nat} (g : CTGate m) (st : CTState m) : CTState m :=
  match g with
  | .h t =>
    { amp := fun bs =>
        if bs.get t then
          (st.amp (bs.set t false)).sub (st.amp (bs.set t true))
        else
          (st.amp (bs.set t false)).add (st.amp (bs.set t true))
      hadamards := st.hadamards + 1 }
  | .s t =>
    { amp := fun bs => if bs.get t then (st.amp bs).mulS else st.amp bs
      hadamards := st.hadamards }
  | .t t =>
    { amp := fun bs => if bs.get t then (st.amp bs).mulT else st.amp bs
      hadamards := st.hadamards }
  | .cnot c t _ =>
    { amp := fun bs => if bs.get c then st.amp (bs.flip t) else st.amp bs
      hadamards := st.hadamards }

def evalCTGates {m : Nat} (gs : List (CTGate m)) (st : CTState m) : CTState m :=
  gs.foldl (fun acc g => applyCTGate g acc) st

theorem evalCTGates_append {m : Nat} (g1 g2 : List (CTGate m)) (st : CTState m) :
    evalCTGates (g1 ++ g2) st = evalCTGates g2 (evalCTGates g1 st) :=
  List.foldl_append

structure CTCircuit (n : Nat) where
  ancillas : Nat
  gates : List (CTGate (n + ancillas))
  output : Fin (n + ancillas)

def runCT {n : Nat} (c : CTCircuit n) (x : Bits n) : CTState (n + c.ancillas) :=
  evalCTGates c.gates (ctBasisState (x.padZeros c.ancillas))

/-- Exact `ℤ[√2]` acceptance weight; true acceptance probability is `acceptWeightCT / 2^hadamards`. -/
def acceptWeightCT {m : Nat} (st : CTState m) (out : Fin m) : ZSqrt2 where
  r := sumOverInt m (fun bs => if bs.get out then (st.amp bs).normR else 0)
  i := sumOverInt m (fun bs => if bs.get out then (st.amp bs).normI else 0)

def rejectWeightCT {m : Nat} (st : CTState m) (out : Fin m) : ZSqrt2 where
  r := sumOverInt m (fun bs => if bs.get out then 0 else (st.amp bs).normR)
  i := sumOverInt m (fun bs => if bs.get out then 0 else (st.amp bs).normI)

def totalWeightCT {m : Nat} (st : CTState m) : ZSqrt2 where
  r := sumOverInt m (fun bs => (st.amp bs).normR)
  i := sumOverInt m (fun bs => (st.amp bs).normI)

theorem accept_add_reject_weightCT {m : Nat} (st : CTState m) (out : Fin m) :
    (acceptWeightCT st out).add (rejectWeightCT st out) = totalWeightCT st := by
  simp only [acceptWeightCT, rejectWeightCT, totalWeightCT, ZSqrt2.add, ZSqrt2.mk.injEq]
  constructor
  · rw [← sumOverInt_add]; apply sumOverInt_congr; intro bs; cases bs.get out <;> simp
  · rw [← sumOverInt_add]; apply sumOverInt_congr; intro bs; cases bs.get out <;> simp

theorem sumOverInt_zsqrt2_nonneg {m : Nat} (f : Bits m → ZSqrt2) (hf : ∀ bs, (f bs).nonneg) :
    (⟨sumOverInt m (fun bs => (f bs).r), sumOverInt m (fun bs => (f bs).i)⟩ : ZSqrt2).nonneg := by
  induction m with
  | zero => exact hf .nil
  | succ m ih =>
    have h1 := ih (fun bs => f (.cons false bs)) (fun bs => hf (.cons false bs))
    have h2 := ih (fun bs => f (.cons true bs)) (fun bs => hf (.cons true bs))
    exact ZSqrt2.nonneg_add h1 h2

theorem z8_norm_nonneg (z : Z8) : (⟨z.normR, z.normI⟩ : ZSqrt2).nonneg := by
  have hr := z.normR_nonneg
  have hsq := z.normR_sq_ge_two_normI_sq
  simp only [ZSqrt2.nonneg]
  by_cases hi : 0 ≤ z.normI
  · exact Or.inl ⟨hr, hi⟩
  · exact Or.inr (Or.inl ⟨hr, by omega, hsq⟩)

theorem z8_norm_conj_nonneg (z : Z8) : (⟨z.normR, -z.normI⟩ : ZSqrt2).nonneg := by
  have hr := z.normR_nonneg
  have hsq := z.normR_sq_ge_two_normI_sq
  simp only [ZSqrt2.nonneg]
  by_cases hi : 0 ≤ -z.normI
  · exact Or.inl ⟨hr, hi⟩
  · exact Or.inr (Or.inl ⟨hr, by omega, by grind⟩)

theorem acceptWeightCT_nonneg {m : Nat} (st : CTState m) (out : Fin m) :
    (acceptWeightCT st out).nonneg := by
  have h := sumOverInt_zsqrt2_nonneg
    (fun bs => if bs.get out then ⟨(st.amp bs).normR, (st.amp bs).normI⟩ else ZSqrt2.zero)
    (fun bs => by cases bs.get out; exact ZSqrt2.nonneg_ofInt (Int.le_refl 0); exact z8_norm_nonneg _)
  have heq : (⟨sumOverInt m (fun bs => (if bs.get out then (⟨(st.amp bs).normR, (st.amp bs).normI⟩ : ZSqrt2) else ZSqrt2.zero).r),
               sumOverInt m (fun bs => (if bs.get out then (⟨(st.amp bs).normR, (st.amp bs).normI⟩ : ZSqrt2) else ZSqrt2.zero).i)⟩ : ZSqrt2) =
      acceptWeightCT st out := by
    simp only [acceptWeightCT, ZSqrt2.mk.injEq]
    constructor <;> apply sumOverInt_congr <;> intro bs <;> cases bs.get out <;> rfl
  rw [← heq]; exact h

theorem rejectWeightCT_nonneg {m : Nat} (st : CTState m) (out : Fin m) :
    (rejectWeightCT st out).nonneg := by
  have h := sumOverInt_zsqrt2_nonneg
    (fun bs => if bs.get out then ZSqrt2.zero else ⟨(st.amp bs).normR, (st.amp bs).normI⟩)
    (fun bs => by cases bs.get out; exact z8_norm_nonneg _; exact ZSqrt2.nonneg_ofInt (Int.le_refl 0))
  have heq : (⟨sumOverInt m (fun bs => (if bs.get out then ZSqrt2.zero else (⟨(st.amp bs).normR, (st.amp bs).normI⟩ : ZSqrt2)).r),
               sumOverInt m (fun bs => (if bs.get out then ZSqrt2.zero else (⟨(st.amp bs).normR, (st.amp bs).normI⟩ : ZSqrt2)).i)⟩ : ZSqrt2) =
      rejectWeightCT st out := by
    simp only [rejectWeightCT, ZSqrt2.mk.injEq]
    constructor <;> apply sumOverInt_congr <;> intro bs <;> cases bs.get out <;> rfl
  rw [← heq]; exact h

theorem acceptWeightCT_conj_nonneg {m : Nat} (st : CTState m) (out : Fin m) :
    (acceptWeightCT st out).conj.nonneg := by
  have h := sumOverInt_zsqrt2_nonneg
    (fun bs => if bs.get out then ⟨(st.amp bs).normR, -(st.amp bs).normI⟩ else ZSqrt2.zero)
    (fun bs => by cases bs.get out; exact ZSqrt2.nonneg_ofInt (Int.le_refl 0); exact z8_norm_conj_nonneg _)
  have h' : (⟨sumOverInt m (fun bs => if bs.get out then (st.amp bs).normR else 0),
              sumOverInt m (fun bs => if bs.get out then -(st.amp bs).normI else 0)⟩ : ZSqrt2).nonneg := by
    have heq1 : (⟨sumOverInt m (fun bs => (if bs.get out then (⟨(st.amp bs).normR, -(st.amp bs).normI⟩ : ZSqrt2) else ZSqrt2.zero).r),
                  sumOverInt m (fun bs => (if bs.get out then (⟨(st.amp bs).normR, -(st.amp bs).normI⟩ : ZSqrt2) else ZSqrt2.zero).i)⟩ : ZSqrt2) =
        ⟨sumOverInt m (fun bs => if bs.get out then (st.amp bs).normR else 0),
         sumOverInt m (fun bs => if bs.get out then -(st.amp bs).normI else 0)⟩ := by
      simp only [ZSqrt2.mk.injEq]
      constructor <;> apply sumOverInt_congr <;> intro bs <;> cases bs.get out <;> rfl
    rw [← heq1]; exact h
  have heq : (⟨sumOverInt m (fun bs => if bs.get out then (st.amp bs).normR else 0),
               sumOverInt m (fun bs => if bs.get out then -(st.amp bs).normI else 0)⟩ : ZSqrt2) =
      (acceptWeightCT st out).conj := by
    simp only [acceptWeightCT, ZSqrt2.conj, ZSqrt2.mk.injEq]
    refine ⟨trivial, ?_⟩
    have hneg := sumOverInt_const_mul (-1) (fun bs => if bs.get out then (st.amp bs).normI else 0)
    have hcongr : sumOverInt m (fun bs => (-1 : Int) * (if bs.get out then (st.amp bs).normI else 0)) =
        sumOverInt m (fun bs => if bs.get out then -(st.amp bs).normI else 0) :=
      sumOverInt_congr (fun bs => by cases bs.get out <;> simp)
    omega
  rw [← heq]; exact h'

theorem rejectWeightCT_conj_nonneg {m : Nat} (st : CTState m) (out : Fin m) :
    (rejectWeightCT st out).conj.nonneg := by
  have h := sumOverInt_zsqrt2_nonneg
    (fun bs => if bs.get out then ZSqrt2.zero else ⟨(st.amp bs).normR, -(st.amp bs).normI⟩)
    (fun bs => by cases bs.get out; exact z8_norm_conj_nonneg _; exact ZSqrt2.nonneg_ofInt (Int.le_refl 0))
  have h' : (⟨sumOverInt m (fun bs => if bs.get out then 0 else (st.amp bs).normR),
              sumOverInt m (fun bs => if bs.get out then 0 else -(st.amp bs).normI)⟩ : ZSqrt2).nonneg := by
    have heq1 : (⟨sumOverInt m (fun bs => (if bs.get out then ZSqrt2.zero else (⟨(st.amp bs).normR, -(st.amp bs).normI⟩ : ZSqrt2)).r),
                  sumOverInt m (fun bs => (if bs.get out then ZSqrt2.zero else (⟨(st.amp bs).normR, -(st.amp bs).normI⟩ : ZSqrt2)).i)⟩ : ZSqrt2) =
        ⟨sumOverInt m (fun bs => if bs.get out then 0 else (st.amp bs).normR),
         sumOverInt m (fun bs => if bs.get out then 0 else -(st.amp bs).normI)⟩ := by
      simp only [ZSqrt2.mk.injEq]
      constructor <;> apply sumOverInt_congr <;> intro bs <;> cases bs.get out <;> rfl
    rw [← heq1]; exact h
  have heq : (⟨sumOverInt m (fun bs => if bs.get out then 0 else (st.amp bs).normR),
               sumOverInt m (fun bs => if bs.get out then 0 else -(st.amp bs).normI)⟩ : ZSqrt2) =
      (rejectWeightCT st out).conj := by
    simp only [rejectWeightCT, ZSqrt2.conj, ZSqrt2.mk.injEq]
    refine ⟨trivial, ?_⟩
    have hneg := sumOverInt_const_mul (-1) (fun bs => if bs.get out then 0 else (st.amp bs).normI)
    have hcongr : sumOverInt m (fun bs => (-1 : Int) * (if bs.get out then 0 else (st.amp bs).normI)) =
        sumOverInt m (fun bs => if bs.get out then 0 else -(st.amp bs).normI) :=
      sumOverInt_congr (fun bs => by cases bs.get out <;> simp)
    omega
  rw [← heq]; exact h'

theorem acceptWeightCT_r_nonneg {m : Nat} (st : CTState m) (out : Fin m) :
    0 ≤ (acceptWeightCT st out).r :=
  sumOverInt_nonneg (fun bs => by cases bs.get out; exact Int.le_refl 0; exact (st.amp bs).normR_nonneg)

theorem rejectWeightCT_r_nonneg {m : Nat} (st : CTState m) (out : Fin m) :
    0 ≤ (rejectWeightCT st out).r :=
  sumOverInt_nonneg (fun bs => by cases bs.get out; exact (st.amp bs).normR_nonneg; exact Int.le_refl 0)

/-- Exact unitarity of every Clifford+T gate on `totalWeightCT`. -/
theorem totalWeightCT_applyCTGate {m : Nat} (g : CTGate m) (st : CTState m) :
    totalWeightCT (applyCTGate g st) =
      match g with
      | .h _ => (totalWeightCT st).smul 2
      | _ => totalWeightCT st := by
  cases g with
  | s t =>
    simp only [applyCTGate, totalWeightCT, ZSqrt2.mk.injEq]
    constructor <;> apply sumOverInt_congr <;> intro bs <;> cases bs.get t <;>
      simp [Z8.normR_mulS, Z8.normI_mulS]
  | t t =>
    simp only [applyCTGate, totalWeightCT, ZSqrt2.mk.injEq]
    constructor <;> apply sumOverInt_congr <;> intro bs <;> cases bs.get t <;>
      simp [Z8.normR_mulT, Z8.normI_mulT]
  | cnot c t hct =>
    simp only [applyCTGate, totalWeightCT, ZSqrt2.mk.injEq]
    constructor
    · have := sumOverInt_cnot c t hct (fun bs => (st.amp bs).normR)
      rw [← this]; apply sumOverInt_congr; intro bs; cases bs.get c <;> rfl
    · have := sumOverInt_cnot c t hct (fun bs => (st.amp bs).normI)
      rw [← this]; apply sumOverInt_congr; intro bs; cases bs.get c <;> rfl
  | h t =>
    simp only [applyCTGate, totalWeightCT, ZSqrt2.smul, ZSqrt2.mk.injEq]
    constructor
    · have h1 : sumOverInt m (fun bs =>
          (if bs.get t then (st.amp (bs.set t false)).sub (st.amp (bs.set t true))
           else (st.amp (bs.set t false)).add (st.amp (bs.set t true))).normR) =
        sumOverInt m (fun bs =>
          if bs.get t then ((st.amp (bs.set t false)).sub (st.amp (bs.set t true))).normR else 0) +
        sumOverInt m (fun bs =>
          if bs.get t then 0 else ((st.amp (bs.set t false)).add (st.amp (bs.set t true))).normR) := by
        rw [← sumOverInt_add]; apply sumOverInt_congr; intro bs; cases bs.get t <;> simp
      have h2 : sumOverInt m (fun bs =>
          if bs.get t then ((st.amp (bs.set t false)).sub (st.amp (bs.set t true))).normR else 0) =
        sumOverInt m (fun bs =>
          if bs.get t then 0 else ((st.amp (bs.set t false)).sub (st.amp (bs.set t true))).normR) := by
        rw [← sumOverInt_flip t (fun bs =>
          if bs.get t then 0 else ((st.amp (bs.set t false)).sub (st.amp (bs.set t true))).normR)]
        apply sumOverInt_congr; intro bs
        have hg : (bs.flip t).get t = !(bs.get t) := Bits.get_set_same bs t _
        have hs0 : (bs.flip t).set t false = bs.set t false := Bits.set_set_same bs t _ false
        have hs1 : (bs.flip t).set t true = bs.set t true := Bits.set_set_same bs t _ true
        rw [hg, hs0, hs1]; cases bs.get t <;> simp
      rw [h1, h2, ← sumOverInt_add]
      have h3 : sumOverInt m (fun bs =>
          (if bs.get t then 0 else ((st.amp (bs.set t false)).sub (st.amp (bs.set t true))).normR) +
          (if bs.get t then 0 else ((st.amp (bs.set t false)).add (st.amp (bs.set t true))).normR)) =
        sumOverInt m (fun bs =>
          if bs.get t then 0 else 2 * ((st.amp (bs.set t false)).normR + (st.amp (bs.set t true)).normR)) := by
        apply sumOverInt_congr; intro bs
        cases bs.get t
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have := Z8.normR_add_sub (st.amp (bs.set t false)) (st.amp (bs.set t true)); omega
        · simp
      rw [h3]
      have h4 : sumOverInt m (fun bs =>
          if bs.get t then 0 else (st.amp (bs.set t false)).normR + (st.amp (bs.set t true)).normR) =
        sumOverInt m (fun bs => (st.amp bs).normR) := by
        have hpair := sumOverInt_pair_set t (fun bs => (st.amp bs).normR)
        have hsym : sumOverInt m (fun bs =>
            if bs.get t then (st.amp (bs.set t false)).normR + (st.amp (bs.set t true)).normR else 0) =
          sumOverInt m (fun bs =>
            if bs.get t then 0 else (st.amp (bs.set t false)).normR + (st.amp (bs.set t true)).normR) := by
          rw [← sumOverInt_flip t (fun bs =>
            if bs.get t then 0 else (st.amp (bs.set t false)).normR + (st.amp (bs.set t true)).normR)]
          apply sumOverInt_congr; intro bs
          unfold Bits.flip; rw [Bits.get_set_same, Bits.set_set_same, Bits.set_set_same]
          cases bs.get t <;> simp
        have hsplit : sumOverInt m (fun bs => (st.amp (bs.set t false)).normR + (st.amp (bs.set t true)).normR) =
          sumOverInt m (fun bs =>
            if bs.get t then (st.amp (bs.set t false)).normR + (st.amp (bs.set t true)).normR else 0) +
          sumOverInt m (fun bs =>
            if bs.get t then 0 else (st.amp (bs.set t false)).normR + (st.amp (bs.set t true)).normR) := by
          rw [← sumOverInt_add]; apply sumOverInt_congr; intro bs; cases bs.get t <;> simp
        omega
      have h5 : sumOverInt m (fun bs =>
          if bs.get t then 0 else 2 * ((st.amp (bs.set t false)).normR + (st.amp (bs.set t true)).normR)) =
        2 * sumOverInt m (fun bs =>
          if bs.get t then 0 else (st.amp (bs.set t false)).normR + (st.amp (bs.set t true)).normR) := by
        rw [← sumOverInt_const_mul]; apply sumOverInt_congr; intro bs; cases bs.get t <;> simp
      rw [h5, h4]
    · have h1 : sumOverInt m (fun bs =>
          (if bs.get t then (st.amp (bs.set t false)).sub (st.amp (bs.set t true))
           else (st.amp (bs.set t false)).add (st.amp (bs.set t true))).normI) =
        sumOverInt m (fun bs =>
          if bs.get t then ((st.amp (bs.set t false)).sub (st.amp (bs.set t true))).normI else 0) +
        sumOverInt m (fun bs =>
          if bs.get t then 0 else ((st.amp (bs.set t false)).add (st.amp (bs.set t true))).normI) := by
        rw [← sumOverInt_add]; apply sumOverInt_congr; intro bs; cases bs.get t <;> simp
      have h2 : sumOverInt m (fun bs =>
          if bs.get t then ((st.amp (bs.set t false)).sub (st.amp (bs.set t true))).normI else 0) =
        sumOverInt m (fun bs =>
          if bs.get t then 0 else ((st.amp (bs.set t false)).sub (st.amp (bs.set t true))).normI) := by
        rw [← sumOverInt_flip t (fun bs =>
          if bs.get t then 0 else ((st.amp (bs.set t false)).sub (st.amp (bs.set t true))).normI)]
        apply sumOverInt_congr; intro bs
        unfold Bits.flip; rw [Bits.get_set_same, Bits.set_set_same, Bits.set_set_same]
        cases bs.get t <;> simp
      rw [h1, h2, ← sumOverInt_add]
      have h3 : sumOverInt m (fun bs =>
          (if bs.get t then 0 else ((st.amp (bs.set t false)).sub (st.amp (bs.set t true))).normI) +
          (if bs.get t then 0 else ((st.amp (bs.set t false)).add (st.amp (bs.set t true))).normI)) =
        sumOverInt m (fun bs =>
          if bs.get t then 0 else 2 * ((st.amp (bs.set t false)).normI + (st.amp (bs.set t true)).normI)) := by
        apply sumOverInt_congr; intro bs
        cases bs.get t
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have := Z8.normI_add_sub (st.amp (bs.set t false)) (st.amp (bs.set t true)); omega
        · simp
      rw [h3]
      have h4 : sumOverInt m (fun bs =>
          if bs.get t then 0 else (st.amp (bs.set t false)).normI + (st.amp (bs.set t true)).normI) =
        sumOverInt m (fun bs => (st.amp bs).normI) := by
        have hpair := sumOverInt_pair_set t (fun bs => (st.amp bs).normI)
        have hsym : sumOverInt m (fun bs =>
            if bs.get t then (st.amp (bs.set t false)).normI + (st.amp (bs.set t true)).normI else 0) =
          sumOverInt m (fun bs =>
            if bs.get t then 0 else (st.amp (bs.set t false)).normI + (st.amp (bs.set t true)).normI) := by
          rw [← sumOverInt_flip t (fun bs =>
            if bs.get t then 0 else (st.amp (bs.set t false)).normI + (st.amp (bs.set t true)).normI)]
          apply sumOverInt_congr; intro bs
          unfold Bits.flip; rw [Bits.get_set_same, Bits.set_set_same, Bits.set_set_same]
          cases bs.get t <;> simp
        have hsplit : sumOverInt m (fun bs => (st.amp (bs.set t false)).normI + (st.amp (bs.set t true)).normI) =
          sumOverInt m (fun bs =>
            if bs.get t then (st.amp (bs.set t false)).normI + (st.amp (bs.set t true)).normI else 0) +
          sumOverInt m (fun bs =>
            if bs.get t then 0 else (st.amp (bs.set t false)).normI + (st.amp (bs.set t true)).normI) := by
          rw [← sumOverInt_add]; apply sumOverInt_congr; intro bs; cases bs.get t <;> simp
        omega
      have h5 : sumOverInt m (fun bs =>
          if bs.get t then 0 else 2 * ((st.amp (bs.set t false)).normI + (st.amp (bs.set t true)).normI)) =
        2 * sumOverInt m (fun bs =>
          if bs.get t then 0 else (st.amp (bs.set t false)).normI + (st.amp (bs.set t true)).normI) := by
        rw [← sumOverInt_const_mul]; apply sumOverInt_congr; intro bs; cases bs.get t <;> simp
      rw [h5, h4]

theorem totalWeightCT_evalCTGates {m : Nat} (gs : List (CTGate m)) (st : CTState m)
    (hinit : totalWeightCT st = ZSqrt2.ofInt (2 ^ st.hadamards : Int)) :
    totalWeightCT (evalCTGates gs st) = ZSqrt2.ofInt (2 ^ (evalCTGates gs st).hadamards : Int) := by
  induction gs generalizing st with
  | nil => exact hinit
  | cons g gs ih =>
    apply ih (applyCTGate g st)
    rw [totalWeightCT_applyCTGate]
    cases g with
    | h _ =>
      rw [hinit]
      simp only [applyCTGate, ZSqrt2.ofInt, ZSqrt2.smul, ZSqrt2.mk.injEq]
      exact ⟨by rw [Int.pow_succ]; omega, by omega⟩
    | s _ => exact hinit
    | t _ => exact hinit
    | cnot _ _ _ => exact hinit

theorem totalWeightCT_basisState {m : Nat} (s : Bits m) :
    totalWeightCT (ctBasisState s) = ZSqrt2.ofInt 1 := by
  simp only [totalWeightCT, ctBasisState, ZSqrt2.ofInt, ZSqrt2.mk.injEq]
  constructor
  · have h : sumOverInt m (fun bs => (if bs = s then Z8.one else Z8.zero).normR) =
        sumOverInt m (fun bs => if bs = s then (1 : Int) else 0) :=
      sumOverInt_congr (fun bs => by split <;> simp [Z8.one, Z8.zero, Z8.normR])
    rw [h, sumOverInt_ite_eq]
  · have h : sumOverInt m (fun bs => (if bs = s then Z8.one else Z8.zero).normI) =
        sumOverInt m (fun bs => if bs = s then (0 : Int) else 0) :=
      sumOverInt_congr (fun bs => by split <;> simp [Z8.one, Z8.zero, Z8.normI])
    rw [h, sumOverInt_ite_eq]

theorem totalWeightCT_runCT {n : Nat} (c : CTCircuit n) (x : Bits n) :
    totalWeightCT (runCT c x) = ZSqrt2.ofInt (2 ^ (runCT c x).hadamards : Int) :=
  totalWeightCT_evalCTGates c.gates (ctBasisState (x.padZeros c.ancillas))
    (totalWeightCT_basisState _)

/-- Exact complex Clifford+T acceptance probability `≥ 2/3`. -/
def acceptsCT {m : Nat} (st : CTState m) (out : Fin m) : Prop :=
  (((acceptWeightCT st out).smul 3).sub (ZSqrt2.ofInt (2 * (2 ^ st.hadamards : Int)))).nonneg

/-- Exact complex Clifford+T acceptance probability `≤ 1/3`. -/
def rejectsCT {m : Nat} (st : CTState m) (out : Fin m) : Prop :=
  ((ZSqrt2.ofInt (2 ^ st.hadamards : Int)).sub ((acceptWeightCT st out).smul 3)).nonneg

abbrev CTFamily := (n : Nat) → CTCircuit n

def DecidesCT (f : CTFamily) (L : Language) : Prop :=
  ∀ x : List Bool,
    (L x → acceptsCT (runCT (f x.length) (Bits.ofList x)) (f x.length).output) ∧
    (¬ L x → rejectsCT (runCT (f x.length) (Bits.ofList x)) (f x.length).output)

/-- Stream encoding of Clifford+T gates over `OutSym` (`gH=H`, `gX=S`, `gToffoli=T`, `gCNOT=CNOT`). -/
def encodeCTGate {m : Nat} : CTGate m → List OutSym
  | .h t => .gH :: (encodeNat t.val ++ [.sep])
  | .s t => .gX :: (encodeNat t.val ++ [.sep])
  | .t t => .gToffoli :: (encodeNat t.val ++ [.sep])
  | .cnot c t _ => .gCNOT :: (encodeNat c.val ++ .sep :: (encodeNat t.val ++ [.sep]))

def encodeCTGates {m : Nat} : List (CTGate m) → List OutSym
  | [] => []
  | g :: gs => encodeCTGate g ++ encodeCTGates gs

theorem encodeCTGates_append {m : Nat} (g1 g2 : List (CTGate m)) :
    encodeCTGates (g1 ++ g2) = encodeCTGates g1 ++ encodeCTGates g2 := by
  induction g1 with
  | nil => rfl
  | cons g gs ih => simp [encodeCTGates, ih, List.append_assoc]

def encodeCTCircuit {n : Nat} (c : CTCircuit n) : List OutSym :=
  encodeHeader c.ancillas c.output.val ++ encodeCTGates c.gates

/-- P-uniformity of a Clifford+T circuit family using the exact same `PolyTimeComputable` DTM model. -/
def PUniformCT (f : CTFamily) : Prop :=
  PolyTimeComputable (fun n => encodeCTCircuit (f n))

/-- Standard complex Clifford+T uniform BQP (`{H, S, T, CNOT}` over `ℤ[ζ₈]`, P-uniform). -/
def ComplexCliffordTUniformBQP : ComplexityClass := fun L =>
  ∃ f : CTFamily,
    PUniformCT f ∧
    PolyBounded (fun n => (f n).ancillas) ∧
    PolyBounded (fun n => (f n).gates.length) ∧
    DecidesCT f L


/-! ## Section 3: Direction 1 (`UniformBQP ⊆ ComplexCliffordTUniformBQP`) -/

/-- Exact `T† = S·S·S·T` gadget (4 gates, zero ancillas). -/
def ctTdg {m : Nat} (t : Fin m) : List (CTGate m) :=
  [.s t, .s t, .s t, .t t]

/-- Exact gate-by-gate compilation from `{X, CNOT, Toffoli, H}` to `{H, S, T, CNOT}`.
    Zero extra ancillas, at most 24 gates per input gate. -/
def compileQGateToCT {m : Nat} : QGate m → List (CTGate m)
  | .h t => [.h t]
  | .cnot c t h => [.cnot c t h]
  | .x t => [.h t, .s t, .s t, .h t]
  | .toffoli c1 c2 t h1 h2 =>
    if hc : c1 = c2 then
      [.cnot c1 t h1]
    else
      [.h t, .cnot c2 t h2] ++ ctTdg t ++
      [.cnot c1 t h1, .t t, .cnot c2 t h2] ++ ctTdg t ++
      [.cnot c1 t h1, .t c2, .t t, .h t, .cnot c1 c2 hc, .t c1] ++ ctTdg c2 ++
      [.cnot c1 c2 hc]

def compileQGatesToCT {m : Nat} : List (QGate m) → List (CTGate m)
  | [] => []
  | g :: gs => compileQGateToCT g ++ compileQGatesToCT gs

theorem compileQGateToCT_length_le {m : Nat} (g : QGate m) :
    (compileQGateToCT g).length ≤ 24 := by
  cases g with
  | h _ => simp [compileQGateToCT]
  | cnot _ _ _ => simp [compileQGateToCT]
  | x _ => simp [compileQGateToCT]
  | toffoli c1 c2 _ _ _ =>
    simp only [compileQGateToCT]
    split <;> simp [ctTdg]

theorem compileQGatesToCT_length_le {m : Nat} (gs : List (QGate m)) :
    (compileQGatesToCT gs).length ≤ 24 * gs.length := by
  induction gs with
  | nil => simp [compileQGatesToCT]
  | cons g gs ih =>
    simp only [compileQGatesToCT, List.length_append, List.length_cons]
    have hg := compileQGateToCT_length_le g
    omega

def compileCircuitToCT {n : Nat} (c : QuantumCircuit n) : CTCircuit n where
  ancillas := c.ancillas
  gates := compileQGatesToCT c.gates
  output := c.output

def compileFamilyToCT (f : QuantumFamily) : CTFamily :=
  fun n => compileCircuitToCT (f n)

/-! ### Exact Semantic Preservation for Direction 1 -/

def embedQState {m : Nat} (st : QState m) : CTState m where
  amp := fun bs => ⟨st.amp bs, 0, 0, 0⟩
  hadamards := st.hadamards

def scaleCTState {m : Nat} (k : Nat) (st : CTState m) : CTState m where
  amp := fun bs => (st.amp bs).smul (2 ^ k : Int)
  hadamards := st.hadamards + 2 * k

theorem applyCTGate_scale {m : Nat} (g : CTGate m) (k : Nat) (st : CTState m) :
    applyCTGate g (scaleCTState k st) = scaleCTState k (applyCTGate g st) := by
  cases g with
  | h t =>
    simp only [applyCTGate, scaleCTState, CTState.mk.injEq]
    refine ⟨funext fun bs => ?_, by omega⟩
    cases bs.get t <;> simp [Z8.add, Z8.sub, Z8.smul] <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> grind
  | s t =>
    simp only [applyCTGate, scaleCTState, CTState.mk.injEq]
    refine ⟨funext fun bs => ?_, trivial⟩
    cases bs.get t <;> simp [Z8.mulS, Z8.smul]
    exact ⟨by grind, by grind⟩
  | t t =>
    simp only [applyCTGate, scaleCTState, CTState.mk.injEq]
    refine ⟨funext fun bs => ?_, trivial⟩
    cases bs.get t <;> simp [Z8.mulT, Z8.smul]
    grind
  | cnot c t _ =>
    simp only [applyCTGate, scaleCTState, CTState.mk.injEq]
    refine ⟨funext fun bs => ?_, trivial⟩
    cases bs.get c <;> rfl

theorem evalCTGates_scale {m : Nat} (gs : List (CTGate m)) (k : Nat) (st : CTState m) :
    evalCTGates gs (scaleCTState k st) = scaleCTState k (evalCTGates gs st) := by
  induction gs generalizing st with
  | nil => rfl
  | cons g gs ih =>
    simp only [evalCTGates, List.foldl_cons] at ih ⊢
    rw [applyCTGate_scale, ih]

theorem evalCTGates_ctTdg {m : Nat} (t : Fin m) (st : CTState m) :
    evalCTGates (ctTdg t) st =
      { amp := fun bs => if bs.get t then (st.amp bs).mulTdg else st.amp bs
        hadamards := st.hadamards } := by
  simp only [ctTdg, evalCTGates, List.foldl_cons, List.foldl_nil, applyCTGate, CTState.mk.injEq]
  refine ⟨funext fun bs => ?_, trivial⟩
  cases bs.get t
  · rfl
  · simp [Z8.mulS_cube_mulT]

/-- Exact `CCZ` phase gate implemented by the 13-step inner Nielsen–Chuang Clifford+T block. -/
private def cczGates {m : Nat} (a b c : Fin m) (hac : a ≠ c) (hbc : b ≠ c) :
    List (CTGate m) :=
  [.cnot b c hbc] ++ ctTdg c ++
  [.cnot a c hac, .t c, .cnot b c hbc] ++ ctTdg c ++
  [.cnot a c hac, .t b, .t c]

private def cczPhaseAux {m : Nat} (a b : Fin m) (hab : a ≠ b) :
    List (CTGate m) :=
  [.cnot a b hab, .t a] ++ ctTdg b ++ [.cnot a b hab]

private theorem bits_set_set_ne {m : Nat} (x : Bits m) {i j : Fin m} (hij : i ≠ j) (u w : Bool) :
    (x.set i u).set j w = (x.set j w).set i u := by
  induction x with
  | nil => exact Fin.elim0 i
  | cons hd tl ih =>
    cases i with | mk iv hi =>
    cases j with | mk jv hj =>
    cases iv with
    | zero =>
      cases jv with
      | zero => exact absurd rfl hij
      | succ _ => rfl
    | succ iv' =>
      cases jv with
      | zero => rfl
      | succ jv' =>
        simp only [Bits.set]
        congr 1
        exact ih (i := ⟨iv', Nat.lt_of_succ_lt_succ hi⟩) (j := ⟨jv', Nat.lt_of_succ_lt_succ hj⟩)
          (fun h => hij (by cases h; rfl))

private theorem evalCTGates_cnot_tdg_cnot {m : Nat} (c t : Fin m) (hct : c ≠ t) (st : CTState m) :
    evalCTGates ([.cnot c t hct] ++ ctTdg t ++ [.cnot c t hct]) st =
      { amp := fun bs => if (bs.get t != bs.get c) then (st.amp bs).mulTdg else st.amp bs
        hadamards := st.hadamards } := by
  rw [evalCTGates_append, evalCTGates_append, evalCTGates_ctTdg]
  simp only [evalCTGates, List.foldl_cons, List.foldl_nil, applyCTGate]
  congr 1; funext bs
  have hget_ct : (bs.flip t).get c = bs.get c := Bits.get_set_ne bs hct.symm _
  have hget_tt : (bs.flip t).get t = !(bs.get t) := Bits.get_set_same bs t _
  cases hc : bs.get c <;> cases ht : bs.get t <;>
    simp [hc, ht, hget_ct, hget_tt, Bits.flip_flip]

private theorem evalCTGates_cczPhaseAux {m : Nat} (a b : Fin m) (hab : a ≠ b) (st : CTState m) :
    evalCTGates (cczPhaseAux a b hab) st =
      { amp := fun bs =>
          let s1 := if bs.get a then (st.amp bs).mulT else st.amp bs
          if (bs.get b != bs.get a) then s1.mulTdg else s1
        hadamards := st.hadamards } := by
  unfold cczPhaseAux
  rw [evalCTGates_append, evalCTGates_append, evalCTGates_ctTdg]
  simp only [evalCTGates, List.foldl_cons, List.foldl_nil, applyCTGate]
  congr 1; funext bs
  have hget_ab : (bs.flip b).get a = bs.get a := Bits.get_set_ne bs hab.symm _
  have hget_bb : (bs.flip b).get b = !(bs.get b) := Bits.get_set_same bs b _
  cases ha : bs.get a <;> cases hb : bs.get b <;>
    simp [ha, hb, hget_ab, hget_bb, Bits.flip_flip]

private theorem evalCTGates_ccz {m : Nat} (a b c : Fin m)
    (hac : a ≠ c) (hbc : b ≠ c) (hab : a ≠ b) (st : CTState m) :
    evalCTGates (cczGates a b c hac hbc ++ cczPhaseAux a b hab) st =
      { amp := fun bs => if bs.get a && bs.get b && bs.get c then (st.amp bs).neg else st.amp bs
        hadamards := st.hadamards } := by
  have h1 : evalCTGates (cczGates a b c hac hbc) st =
      { amp := fun bs =>
          let x := bs.get a
          let y := bs.get b
          let z := bs.get c
          let s0 := st.amp bs
          let s1 := if z != y then s0.mulTdg else s0
          let s2 := if (z != y) != x then s1.mulT else s1
          let s3 := if z != x then s2.mulTdg else s2
          let s4 := if y then s3.mulT else s3
          if z then s4.mulT else s4
        hadamards := st.hadamards } := by
    unfold cczGates
    rw [evalCTGates_append, evalCTGates_append, evalCTGates_append, evalCTGates_append,
        evalCTGates_ctTdg, evalCTGates_ctTdg]
    simp only [evalCTGates, List.foldl_cons, List.foldl_nil, applyCTGate]
    congr 1; funext bs
    have hget_bc : ∀ s : Bits m, (s.flip c).get b = s.get b := fun s => Bits.get_set_ne s hbc.symm _
    have hget_ac : ∀ s : Bits m, (s.flip c).get a = s.get a := fun s => Bits.get_set_ne s hac.symm _
    have hget_cc : ∀ s : Bits m, (s.flip c).get c = !(s.get c) := fun s => Bits.get_set_same s c _
    cases ha : bs.get a <;> cases hb : bs.get b <;> cases hc : bs.get c <;>
      simp [ha, hb, hc, hget_bc, hget_ac, hget_cc, Bits.flip_flip]
  rw [evalCTGates_append, h1, evalCTGates_cczPhaseAux]
  congr 1; funext bs
  cases ha : bs.get a <;> cases hb : bs.get b <;> cases hc : bs.get c <;>
    simp [ha, hb, hc] <;>
    cases st.amp bs <;> simp [Z8.mulT, Z8.mulTdg, Z8.neg]

private theorem ccz_comm_h {m : Nat} (a b c : Fin m)
    (hac : a ≠ c) (hbc : b ≠ c) (hab : a ≠ b) (st : CTState m) :
    evalCTGates (cczPhaseAux a b hab) (applyCTGate (.h c) st) =
      applyCTGate (.h c) (evalCTGates (cczPhaseAux a b hab) st) := by
  rw [evalCTGates_cczPhaseAux, evalCTGates_cczPhaseAux]
  simp only [applyCTGate]
  congr 1; funext bs
  have hset_ac : ∀ v, (bs.set c v).get a = bs.get a := fun v => Bits.get_set_ne bs hac.symm v
  have hset_bc : ∀ v, (bs.set c v).get b = bs.get b := fun v => Bits.get_set_ne bs hbc.symm v
  cases ha : bs.get a <;> cases hb : bs.get b <;> cases hc : bs.get c <;>
    simp [ha, hb, hset_ac, hset_bc] <;>
    cases st.amp (bs.set c false) <;> cases st.amp (bs.set c true) <;>
    simp [Z8.add, Z8.sub, Z8.mulT, Z8.mulTdg] <;> (try refine ⟨?_, ?_, ?_, ?_⟩) <;> omega

theorem evalCTGates_compileQGateToCT {m : Nat} (g : QGate m) (st : QState m) :
    ∃ k : Nat, evalCTGates (compileQGateToCT g) (embedQState st) =
      scaleCTState k (embedQState (applyQGate g st)) := by
  cases g with
  | h t =>
    refine ⟨0, ?_⟩
    simp only [compileQGateToCT, evalCTGates, List.foldl_cons, List.foldl_nil,
      applyCTGate, applyQGate, embedQState, scaleCTState]
    congr 1; funext bs
    cases bs.get t <;> simp [Z8.add, Z8.sub, Z8.smul]
  | cnot c t h =>
    refine ⟨0, ?_⟩
    simp only [compileQGateToCT, evalCTGates, List.foldl_cons, List.foldl_nil,
      applyCTGate, applyQGate, embedQState, scaleCTState]
    congr 1; funext bs
    cases bs.get c <;> simp [Z8.smul]
  | x t =>
    refine ⟨1, ?_⟩
    simp only [compileQGateToCT, evalCTGates, List.foldl_cons, List.foldl_nil,
      applyCTGate, applyQGate, embedQState, scaleCTState]
    congr 1; funext bs
    rw [Bits.get_set_same, Bits.get_set_same, Bits.set_set_same, Bits.set_set_same,
        Bits.set_set_same, Bits.set_set_same]
    cases hbt : bs.get t with
    | false =>
      have hf : bs.flip t = bs.set t true := by unfold Bits.flip; rw [hbt]; rfl
      rw [hf]
      simp [Z8.add, Z8.sub, Z8.mulS, Z8.smul]
      omega
    | true =>
      have hf : bs.flip t = bs.set t false := by unfold Bits.flip; rw [hbt]; rfl
      rw [hf]
      simp [Z8.add, Z8.sub, Z8.mulS, Z8.smul]
      omega
  | toffoli c1 c2 t h1 h2 =>
    simp only [compileQGateToCT]
    split
    · rename_i hc
      subst hc
      refine ⟨0, ?_⟩
      simp only [evalCTGates, List.foldl_cons, List.foldl_nil,
        applyCTGate, applyQGate, embedQState, scaleCTState]
      congr 1; funext bs
      cases bs.get c1 <;> simp [Z8.smul]
    · rename_i hc
      refine ⟨1, ?_⟩
      -- Rewrite the 24-gate list as [H t] ++ cczGates ++ [H t] ++ cczPhaseAux,
      -- commute cczPhaseAux past H t, apply evalCTGates_ccz, then apply H t!
      have hlist :
          [.h t, .cnot c2 t h2] ++ ctTdg t ++
          [.cnot c1 t h1, .t t, .cnot c2 t h2] ++ ctTdg t ++
          [.cnot c1 t h1, .t c2, .t t, .h t, .cnot c1 c2 hc, .t c1] ++ ctTdg c2 ++
          [.cnot c1 c2 hc] =
          [.h t] ++ cczGates c1 c2 t h1 h2 ++ [.h t] ++ cczPhaseAux c1 c2 hc := by
        simp [cczGates, cczPhaseAux, List.append_assoc]
      rw [hlist, evalCTGates_append, evalCTGates_append, evalCTGates_append]
      have hsingle : ∀ s : CTState m, evalCTGates [.h t] s = applyCTGate (.h t) s := fun _ => rfl
      rw [hsingle, hsingle, ccz_comm_h c1 c2 t h1 h2 hc]
      have hccz := evalCTGates_ccz c1 c2 t h1 h2 hc (applyCTGate (.h t) (embedQState st))
      rw [evalCTGates_append] at hccz
      rw [hccz]
      simp only [applyCTGate, applyQGate, embedQState, scaleCTState]
      congr 1; funext bs
      have hs1 : ∀ v, (bs.set t v).get c1 = bs.get c1 := fun v => Bits.get_set_ne bs h1.symm v
      have hs2 : ∀ v, (bs.set t v).get c2 = bs.get c2 := fun v => Bits.get_set_ne bs h2.symm v
      have hst : ∀ v, (bs.set t v).get t = v := fun v => Bits.get_set_same bs t v
      rw [Bits.set_set_same, Bits.set_set_same, Bits.set_set_same, Bits.set_set_same]
      cases h1b : bs.get c1 <;> cases h2b : bs.get c2 <;> cases htb : bs.get t
      all_goals
        simp [hs1, hs2, hst, h1b, h2b, Z8.add, Z8.sub, Z8.neg, Z8.smul]
      all_goals
        (try have hset : bs.set t false = bs := by rw [← htb, Bits.set_get])
        (try have hset : bs.set t true = bs := by rw [← htb, Bits.set_get])
        (try have hfl : bs.flip t = bs.set t true := by unfold Bits.flip; rw [htb]; rfl)
        (try have hfl : bs.flip t = bs.set t false := by unfold Bits.flip; rw [htb]; rfl)
        (try rw [hset])
        (try rw [hfl])
        omega

theorem evalCTGates_compileQGatesToCT {m : Nat} (gs : List (QGate m)) (st : QState m) :
    ∃ k : Nat, evalCTGates (compileQGatesToCT gs) (embedQState st) =
      scaleCTState k (embedQState (evalQGates gs st)) := by
  induction gs generalizing st with
  | nil =>
    refine ⟨0, ?_⟩
    simp only [compileQGatesToCT, evalCTGates, evalQGates, scaleCTState, List.foldl_nil,
      Nat.mul_zero, Nat.add_zero, Int.pow_zero]
    cases st; simp [embedQState, Z8.smul]
  | cons g gs ih =>
    simp only [compileQGatesToCT, evalCTGates_append, evalQGates, List.foldl_cons]
    obtain ⟨k1, hk1⟩ := evalCTGates_compileQGateToCT g st
    rw [hk1, evalCTGates_scale]
    obtain ⟨k2, hk2⟩ := ih (applyQGate g st)
    rw [hk2]
    refine ⟨k1 + k2, ?_⟩
    simp only [scaleCTState, evalQGates, CTState.mk.injEq]
    refine ⟨funext fun bs => ?_, by omega⟩
    simp only [Z8.smul, Z8.mk.injEq]
    have hpow : (2 : Int) ^ (k1 + k2) = (2 : Int) ^ k1 * (2 : Int) ^ k2 := Int.pow_add 2 k1 k2
    rw [hpow]
    exact ⟨(Int.mul_assoc _ _ _).symm, (Int.mul_assoc _ _ _).symm,
           (Int.mul_assoc _ _ _).symm, (Int.mul_assoc _ _ _).symm⟩

theorem acceptWeightCT_scale {m : Nat} (k : Nat) (st : CTState m) (out : Fin m) :
    acceptWeightCT (scaleCTState k st) out = (acceptWeightCT st out).smul ((2 : Int) ^ (2 * k)) := by
  have hsq : ((2 : Int) ^ k) * ((2 : Int) ^ k) = (2 : Int) ^ (2 * k) := by
    rw [← Int.pow_add]; congr 1; omega
  simp only [acceptWeightCT, scaleCTState, ZSqrt2.smul, ZSqrt2.mk.injEq]
  constructor
  · rw [← sumOverInt_const_mul]
    apply sumOverInt_congr; intro bs
    cases bs.get out
    · simp
    · simp only [↓reduceIte, Z8.normR_smul, hsq]
  · rw [← sumOverInt_const_mul]
    apply sumOverInt_congr; intro bs
    cases bs.get out
    · simp
    · simp only [↓reduceIte, Z8.normI_smul, hsq]

theorem acceptWeightCT_embed {m : Nat} (st : QState m) (out : Fin m) :
    acceptWeightCT (embedQState st) out = ZSqrt2.ofInt (acceptWeight st out : Int) := by
  simp only [acceptWeightCT, embedQState, acceptWeight, ZSqrt2.ofInt, ZSqrt2.mk.injEq]
  constructor
  · rw [← sumOverInt_ofNat]
    apply sumOverInt_congr; intro bs
    cases bs.get out
    · simp
    · simp only [↓reduceIte, Z8.normR]
      have hsq : (st.amp bs) * (st.amp bs) = (((st.amp bs).natAbs ^ 2 : Nat) : Int) := by
        have h := Int.natAbs_mul_self' (st.amp bs)
        have h2 : (st.amp bs).natAbs ^ 2 = (st.amp bs).natAbs * (st.amp bs).natAbs := by
          rw [Nat.pow_two]
        rw [h2]; push_cast; omega
      omega
  · rw [sumOverInt_congr (g := fun _ => (0 : Int)) (fun bs => by cases bs.get out <;> simp [Z8.normI]),
        sumOverInt_zero]

theorem compileFamilyToCT_decides {f : QuantumFamily} {L : Language}
    (hDec : DecidesQuantum f L) : DecidesCT (compileFamilyToCT f) L := by
  intro x
  have hx := hDec x
  let c := f x.length
  let xB := Bits.ofList x
  have hrun : ∃ k : Nat, runCT (compileCircuitToCT c) xB = scaleCTState k (embedQState (runQuantum c xB)) := by
    have hinit : ctBasisState (xB.padZeros c.ancillas) = embedQState (basisState (xB.padZeros c.ancillas)) := by
      simp only [ctBasisState, embedQState, basisState]
      congr 1; funext bs; split <;> rfl
    show ∃ k, evalCTGates (compileQGatesToCT c.gates) (ctBasisState (xB.padZeros c.ancillas)) = _
    rw [hinit]
    exact evalCTGates_compileQGatesToCT c.gates (basisState (xB.padZeros c.ancillas))
  obtain ⟨k, hk⟩ := hrun
  have hpow : (2 : Int) ^ ((runQuantum c xB).hadamards + 2 * k) =
      (2 : Int) ^ (2 * k) * (2 : Int) ^ (runQuantum c xB).hadamards := by
    rw [Int.pow_add]; grind
  have hpos : (0 : Int) ≤ (2 : Int) ^ (2 * k) := Int.pow_nonneg (by omega)
  constructor
  · intro hL
    have hAcc : 3 * acceptWeight (runQuantum c xB) c.output ≥ 2 * (2 ^ (runQuantum c xB).hadamards) := hx.1 hL
    have hgoal : acceptsCT (scaleCTState k (embedQState (runQuantum c xB))) c.output := by
      unfold acceptsCT
      rw [acceptWeightCT_scale, acceptWeightCT_embed]
      simp only [scaleCTState, embedQState, ZSqrt2.ofInt, ZSqrt2.smul, ZSqrt2.sub, ZSqrt2.nonneg]
      left
      refine ⟨?_, by omega⟩
      rw [hpow]
      have hI : (2 * ((2 : Int) ^ (runQuantum c xB).hadamards) : Int) ≤ 3 * (acceptWeight (runQuantum c xB) c.output : Int) := by
        have : (2 * 2 ^ (runQuantum c xB).hadamards : Nat) ≤ 3 * acceptWeight (runQuantum c xB) c.output := hAcc
        exact_mod_cast this
      have hm := Int.mul_le_mul_of_nonneg_left hI hpos
      grind
    show acceptsCT (runCT (compileCircuitToCT c) xB) c.output
    rw [hk]; exact hgoal
  · intro hNL
    have hRej : 3 * acceptWeight (runQuantum c xB) c.output ≤ 2 ^ (runQuantum c xB).hadamards := hx.2 hNL
    have hgoal : rejectsCT (scaleCTState k (embedQState (runQuantum c xB))) c.output := by
      unfold rejectsCT
      rw [acceptWeightCT_scale, acceptWeightCT_embed]
      simp only [scaleCTState, embedQState, ZSqrt2.ofInt, ZSqrt2.smul, ZSqrt2.sub, ZSqrt2.nonneg]
      left
      refine ⟨?_, by omega⟩
      rw [hpow]
      have hI : 3 * (acceptWeight (runQuantum c xB) c.output : Int) ≤ ((2 : Int) ^ (runQuantum c xB).hadamards : Int) := by
        have : 3 * acceptWeight (runQuantum c xB) c.output ≤ 2 ^ (runQuantum c xB).hadamards := hRej
        exact_mod_cast this
      have hm := Int.mul_le_mul_of_nonneg_left hI hpos
      grind
    show rejectsCT (runCT (compileCircuitToCT c) xB) c.output
    rw [hk]; exact hgoal


/-! ### P-Uniformity Preservation for Direction 1 (`compileFamilyToCT_pUniform`) -/

section Dir1PUniform

open RM

-- 13 registers (Fin 13, k = 12):
-- 0: input n (untouched)
-- 1: rA, 2: rB, 3: rC (parsed wire indices / header values)
-- 4: rY (emitNat temp / readNat pw)
-- 5: rQ (emitNat temp), 6: rBit (emitNat temp), 7: rT (shared scratch temp)
-- 8: rF (readNat flag), 9: rG (outer gate-loop flag)
-- 10: rE1, 11: rE2, 12: rEq (equality test for c1 == c2)
private abbrev d1A : Fin 13 := ⟨1, by decide⟩
private abbrev d1B : Fin 13 := ⟨2, by decide⟩
private abbrev d1C : Fin 13 := ⟨3, by decide⟩
private abbrev d1Y : Fin 13 := ⟨4, by decide⟩
private abbrev d1Q : Fin 13 := ⟨5, by decide⟩
private abbrev d1Bit : Fin 13 := ⟨6, by decide⟩
private abbrev d1T : Fin 13 := ⟨7, by decide⟩
private abbrev d1F : Fin 13 := ⟨8, by decide⟩
private abbrev d1G : Fin 13 := ⟨9, by decide⟩
private abbrev d1E1 : Fin 13 := ⟨10, by decide⟩
private abbrev d1E2 : Fin 13 := ⟨11, by decide⟩
private abbrev d1Eq : Fin 13 := ⟨12, by decide⟩

private def d1EmitNat (x : Fin 13) : Stmt 12 :=
  emitNat x d1Y d1Q d1Bit d1T

private def d1Emit1 (op : OutSym) (x : Fin 13) : Stmt 12 :=
  .seq (.emit op) (.seq (d1EmitNat x) (.emit .sep))

private def d1Emit2 (op : OutSym) (x y : Fin 13) : Stmt 12 :=
  .seq (.emit op) (.seq (d1EmitNat x) (.seq (.emit .sep) (.seq (d1EmitNat y) (.emit .sep))))

private def d1EmitTdg (x : Fin 13) : Stmt 12 :=
  .seq (d1Emit1 .gX x) (.seq (d1Emit1 .gX x) (.seq (d1Emit1 .gX x) (d1Emit1 .gToffoli x)))

private def d1EmitSeq : List (Stmt 12) → Stmt 12
  | [] => .skip
  | [s] => s
  | s :: ss => .seq s (d1EmitSeq ss)

private def d1EmitToffoliNe : Stmt 12 :=
  d1EmitSeq [
    d1Emit1 .gH d1C,
    d1Emit2 .gCNOT d1B d1C,
    d1EmitTdg d1C,
    d1Emit2 .gCNOT d1A d1C,
    d1Emit1 .gToffoli d1C,
    d1Emit2 .gCNOT d1B d1C,
    d1EmitTdg d1C,
    d1Emit2 .gCNOT d1A d1C,
    d1Emit1 .gToffoli d1B,
    d1Emit1 .gToffoli d1C,
    d1Emit1 .gH d1C,
    d1Emit2 .gCNOT d1A d1B,
    d1Emit1 .gToffoli d1A,
    d1EmitTdg d1B,
    d1Emit2 .gCNOT d1A d1B
  ]

/-- Compare `ρ d1A = ρ d1B` into `d1Eq` (1 if equal, 0 if unequal), preserving `d1A, d1B`
    and leaving `d1E1 = d1E2 = d1F = d1T = 0`. -/
private def d1EqAB : Stmt 12 :=
  d1EmitSeq [
    clear d1E1, clear d1E2, clear d1Eq, clear d1F, .inc d1F,
    copy d1A d1E1 d1T,
    copy d1B d1E2 d1T,
    .whileNZ d1F
      (.ifZ d1E1
        (.ifZ d1E2 (.seq (.inc d1Eq) (.dec d1F)) (.dec d1F))
        (.ifZ d1E2 (.dec d1F) (.seq (.dec d1E1) (.dec d1E2)))),
    clear d1E1, clear d1E2
  ]

private def d1ReadNat (x : Fin 13) : Stmt 12 :=
  readNat x d1Y d1T d1F

private def d1GateBody : Stmt 12 :=
  .ifSym (some .gH)
    (d1EmitSeq [.adv, d1ReadNat d1A, d1Emit1 .gH d1A])
    (.ifSym (some .gCNOT)
      (d1EmitSeq [.adv, d1ReadNat d1A, d1ReadNat d1B, d1Emit2 .gCNOT d1A d1B])
      (.ifSym (some .gX)
        (d1EmitSeq [.adv, d1ReadNat d1A,
          d1Emit1 .gH d1A, d1Emit1 .gX d1A, d1Emit1 .gX d1A, d1Emit1 .gH d1A])
        (.ifSym (some .gToffoli)
          (d1EmitSeq [.adv, d1ReadNat d1A, d1ReadNat d1B, d1ReadNat d1C, d1EqAB,
            .ifZ d1Eq d1EmitToffoliNe (d1Emit2 .gCNOT d1A d1C)])
          (.dec d1G))))

private def d1Compiler : Stmt 12 :=
  d1EmitSeq [
    .rewind,
    d1ReadNat d1A, d1EmitNat d1A, .emit .sep,
    d1ReadNat d1B, d1EmitNat d1B, .emit .sep,
    .inc d1G,
    .whileNZ d1G d1GateBody
  ]

/-- Clean scratch-zero invariant for `d1Compiler`. -/
private def D1Clean (ρ : Regs 12) : Prop :=
  ρ d1Y = 0 ∧ ρ d1Q = 0 ∧ ρ d1Bit = 0 ∧ ρ d1T = 0 ∧ ρ d1F = 0 ∧
  ρ d1E1 = 0 ∧ ρ d1E2 = 0

private theorem d1EmitNat_runs {w : List OutSym} (x : Fin 13)
    (hxy : x ≠ d1Y) (hxt : x ≠ d1T)
    (ρ : Regs 12) (p : Nat) (hc : D1Clean ρ) :
    Runs w (d1EmitNat x) ρ p ρ p (96 * ρ x + 8) (encodeNat (ρ x)) := by
  have h := emitNat_spec (w := w) x d1Y d1Q d1Bit d1T hxy hxt
    (by decide) (by decide) (by decide) (by decide) ρ p hc.2.1 hc.2.2.1 hc.2.2.2.1
  have hset : setR ρ d1Y 0 = ρ := by
    funext i; by_cases hi : i = d1Y
    · subst hi; simp [setR, hc.1]
    · simp [setR, hi]
  rw [hset, hc.1] at h
  exact h.mono (by omega)

private theorem d1Emit1_runs {w : List OutSym} (op : OutSym) (x : Fin 13)
    (hxy : x ≠ d1Y) (hxt : x ≠ d1T)
    (ρ : Regs 12) (p : Nat) (hc : D1Clean ρ) :
    Runs w (d1Emit1 op x) ρ p ρ p (96 * ρ x + 10) (op :: (encodeNat (ρ x) ++ [.sep])) := by
  have h1 := Runs.emit (w := w) op ρ p
  have h2 := d1EmitNat_runs (w := w) x hxy hxt ρ p hc
  have h3 := Runs.emit (w := w) .sep ρ p
  exact ((h1.seq (h2.seq h3)).mono (by omega)).out (by simp)

private theorem d1Emit2_runs {w : List OutSym} (op : OutSym) (x y : Fin 13)
    (hxy : x ≠ d1Y) (hxt : x ≠ d1T) (hyy : y ≠ d1Y) (hyt : y ≠ d1T)
    (ρ : Regs 12) (p : Nat) (hc : D1Clean ρ) :
    Runs w (d1Emit2 op x y) ρ p ρ p (96 * ρ x + 96 * ρ y + 19)
      (op :: (encodeNat (ρ x) ++ .sep :: (encodeNat (ρ y) ++ [.sep]))) := by
  have h1 := Runs.emit (w := w) op ρ p
  have h2 := d1EmitNat_runs (w := w) x hxy hxt ρ p hc
  have h3 := Runs.emit (w := w) .sep ρ p
  have h4 := d1EmitNat_runs (w := w) y hyy hyt ρ p hc
  have h5 := Runs.emit (w := w) .sep ρ p
  exact ((h1.seq (h2.seq (h3.seq (h4.seq h5)))).mono (by omega)).out (by simp)

private theorem d1EmitTdg_runs {w : List OutSym} (x : Fin 13)
    (hxy : x ≠ d1Y) (hxt : x ≠ d1T)
    (ρ : Regs 12) (p : Nat) (hc : D1Clean ρ) :
    Runs w (d1EmitTdg x) ρ p ρ p (384 * ρ x + 40)
      ((.gX :: (encodeNat (ρ x) ++ [.sep])) ++
       (.gX :: (encodeNat (ρ x) ++ [.sep])) ++
       (.gX :: (encodeNat (ρ x) ++ [.sep])) ++
       (.gToffoli :: (encodeNat (ρ x) ++ [.sep]))) := by
  have hs := d1Emit1_runs (w := w) .gX x hxy hxt ρ p hc
  have ht := d1Emit1_runs (w := w) .gToffoli x hxy hxt ρ p hc
  exact ((hs.seq (hs.seq (hs.seq ht))).mono (by omega)).out (by simp [List.append_assoc])

private theorem d1ReadNat_runs {w : List OutSym} (x : Fin 13)
    (hxy : x ≠ d1Y) (hxt : x ≠ d1T) (hxf : x ≠ d1F)
    (pre rest : List OutSym) (v : Nat)
    (hw : w = pre ++ (encodeNat v ++ OutSym.sep :: rest))
    (ρ : Regs 12) (hc : D1Clean ρ) :
    Runs w (d1ReadNat x) ρ pre.length (setR ρ x v)
      (pre.length + (encodeNatBits v).length + 1)
      (6 * ρ x + 12 + (v + 1) * (31 * (2 * v + 1) + 15) + 6 * (2 * v + 1)) [] := by
  have h := readNat_spec (w := w) x d1Y d1T d1F hxy hxt hxf
    (by decide) (by decide) (by decide) pre rest v hw ρ hc.2.2.2.1
  have hset : setR (setR (setR ρ x v) d1Y 0) d1F 0 = setR ρ x v := by
    funext i
    by_cases hf : i = d1F
    · subst hf; simp [setR, hxf.symm, hc.2.2.2.2.1]
    · by_cases hy : i = d1Y
      · subst hy; simp [setR, hf, hxy.symm, hc.1]
      · simp [setR, hf, hy]
  rw [hset, hc.1, hc.2.2.2.2.1] at h
  have hlen := encodeNatBits_len_le v
  have hpow := encodeNatBits_len_pow v
  have hmul : ((encodeNatBits v).length + 1) * (31 * 2 ^ (encodeNatBits v).length + 15) ≤
      (v + 1) * (31 * (2 * v + 1) + 15) :=
    Nat.mul_le_mul (by omega) (by omega)
  exact h.mono (by omega)

private theorem d1Clean_setR {ρ : Regs 12} (hc : D1Clean ρ) (x : Fin 13) (v : Nat)
    (hy : d1Y ≠ x) (hq : d1Q ≠ x) (hb : d1Bit ≠ x) (ht : d1T ≠ x)
    (hf : d1F ≠ x) (he1 : d1E1 ≠ x) (he2 : d1E2 ≠ x) :
    D1Clean (setR ρ x v) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [setR, *, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1,
    hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2]

private theorem d1EqAB_runs {w : List OutSym} (ρ : Regs 12) (p : Nat) (hc : D1Clean ρ) :
    Runs w d1EqAB ρ p (setR ρ d1Eq (if ρ d1A = ρ d1B then 1 else 0)) p
      (30 * (ρ d1A + ρ d1B) + 6 * ρ d1Eq + 80) [] := by
  let a := ρ d1A
  let b := ρ d1B
  let m := min a b
  let ρ0 := setR (setR ρ d1Eq 0) d1F 1
  let ρ1 := setR (setR ρ0 d1E1 a) d1E2 b
  have s1 := clear_spec (w := w) d1E1 ρ p
  have h1 : setR ρ d1E1 0 = ρ := by
    funext i; by_cases hi : i = d1E1
    · subst hi; simp [setR, hc.2.2.2.2.2.1]
    · simp [setR, hi]
  rw [h1, hc.2.2.2.2.2.1] at s1
  have s2 := clear_spec (w := w) d1E2 ρ p
  have h2 : setR ρ d1E2 0 = ρ := by
    funext i; by_cases hi : i = d1E2
    · subst hi; simp [setR, hc.2.2.2.2.2.2]
    · simp [setR, hi]
  rw [h2, hc.2.2.2.2.2.2] at s2
  have s3 := clear_spec (w := w) d1Eq ρ p
  have s4 := clear_spec (w := w) d1F (setR ρ d1Eq 0) p
  have h4 : setR (setR ρ d1Eq 0) d1F 0 = setR ρ d1Eq 0 := by
    funext i; by_cases hi : i = d1F
    · subst hi; simp [setR, hc.2.2.2.2.1]
    · simp [setR, hi]
  have h4v : setR ρ d1Eq 0 d1F = 0 := by simp [setR, hc.2.2.2.2.1]
  rw [h4, h4v] at s4
  have s5 := Runs.inc (w := w) d1F (setR ρ d1Eq 0) p
  have h5 : setR (setR ρ d1Eq 0) d1F (setR ρ d1Eq 0 d1F + 1) = ρ0 := by
    rw [h4v]
  rw [h5] at s5
  have hρ0T : ρ0 d1T = 0 := by simp [ρ0, setR, hc.2.2.2.1]
  have s6 := copy_spec (w := w) d1A d1E1 d1T (by decide) (by decide) (by decide) ρ0 p hρ0T
  have h6 : setR ρ0 d1E1 (ρ0 d1E1 + ρ0 d1A) = setR ρ0 d1E1 a := by
    have h0e : ρ0 d1E1 = 0 := by simp [ρ0, setR, hc.2.2.2.2.2.1]
    have h0a : ρ0 d1A = a := by simp [ρ0, setR, d1A, d1F, d1Eq, a]
    rw [h0e, h0a, Nat.zero_add]
  have h6a : ρ0 d1A = a := by simp [ρ0, setR, d1A, d1F, d1Eq, a]
  rw [h6, h6a] at s6
  have hρ0aT : setR ρ0 d1E1 a d1T = 0 := by simp [setR, hρ0T]
  have s7 := copy_spec (w := w) d1B d1E2 d1T (by decide) (by decide) (by decide) (setR ρ0 d1E1 a) p hρ0aT
  have h7 : setR (setR ρ0 d1E1 a) d1E2 (setR ρ0 d1E1 a d1E2 + setR ρ0 d1E1 a d1B) = ρ1 := by
    have h0e : setR ρ0 d1E1 a d1E2 = 0 := by simp [ρ0, setR, hc.2.2.2.2.2.2]
    have h0b : setR ρ0 d1E1 a d1B = b := by simp [ρ0, setR, d1B, d1E1, d1F, d1Eq, b]
    rw [h0e, h0b, Nat.zero_add]
  have h7b : setR ρ0 d1E1 a d1B = b := by simp [ρ0, setR, d1B, d1E1, d1F, d1Eq, b]
  rw [h7, h7b] at s7
  -- Loop
  let body := Stmt.ifZ d1E1
    (.ifZ d1E2 (.seq (.inc d1Eq) (.dec d1F)) (.dec d1F))
    (.ifZ d1E2 (.dec d1F) (.seq (.dec d1E1) (.dec d1E2)))
  let Inv : Nat → Regs 12 → Nat → Prop := fun i ρ' p' =>
    p = p' ∧
    (i ≤ m → ρ' = setR (setR ρ0 d1E1 (a - i)) d1E2 (b - i)) ∧
    (i = m + 1 → ρ' = setR (setR (setR (setR ρ d1Eq (if a = b then 1 else 0)) d1F 0)
      d1E1 (a - m)) d1E2 (b - m))
  have hloop := Runs.loop (w := w) d1F body 12 (m + 1) Inv (fun _ => [])
    (fun i hi ρ' p' hI => by have := hI.2.1 (by omega); subst this; simp [ρ0, setR])
    (fun ρ' p' hI => by have := hI.2.2 rfl; subst this; simp [setR])
    (fun i hi ρ' p' hI => by
      obtain ⟨rfl, hle, _⟩ := hI
      have hρ' := hle (by omega)
      subst hρ'
      let ρi := setR (setR ρ0 d1E1 (a - i)) d1E2 (b - i)
      have hE1 : ρi d1E1 = a - i := by simp [ρi, setR]
      have hE2 : ρi d1E2 = b - i := by simp [ρi]
      rcases Nat.lt_or_ge i m with him | him
      · have ha1 : ρi d1E1 ≠ 0 := by rw [hE1]; omega
        have hb1 : ρi d1E2 ≠ 0 := by rw [hE2]; omega
        have hstep : Runs w body ρi p _ p _ _ := Runs.ifZF (w := w) (r := d1E1) ha1
          (Runs.ifZF (w := w) (r := d1E2) hb1
            ((Runs.dec (w := w) d1E1 ρi p).seq (Runs.dec (w := w) d1E2 (setR ρi d1E1 (ρi d1E1 - 1)) p)))
        refine ⟨_, p, ⟨rfl, fun _ => ?_, fun h => by omega⟩, (hstep.mono (by omega)).out (by simp)⟩
        funext j
        by_cases hj2 : j = d1E2
        · subst hj2; simp [ρi, setR]; omega
        · by_cases hj1 : j = d1E1
          · subst hj1; simp [ρi, setR]; omega
          · simp [ρi, setR, hj1, hj2]
      · have hi_eq : i = m := by omega
        subst hi_eq
        by_cases hab : a = b
        · have ha0 : ρi d1E1 = 0 := by rw [hE1]; omega
          have hb0 : ρi d1E2 = 0 := by rw [hE2]; omega
          have hstep : Runs w body ρi p _ p _ _ := Runs.ifZT (w := w) (r := d1E1) ha0
            (Runs.ifZT (w := w) (r := d1E2) hb0
              ((Runs.inc (w := w) d1Eq ρi p).seq (Runs.dec (w := w) d1F (setR ρi d1Eq (ρi d1Eq + 1)) p)))
          refine ⟨_, p, ⟨rfl, fun h => by omega, fun _ => ?_⟩, (hstep.mono (by omega)).out (by simp)⟩
          funext j
          by_cases hj2 : j = d1E2
          · subst hj2; simp [ρi, setR]
          · by_cases hj1 : j = d1E1
            · subst hj1; simp [ρi, setR]
            · by_cases hjF : j = d1F
              · subst hjF; simp [ρi, ρ0, setR]
              · by_cases hjEq : j = d1Eq
                · subst hjEq; simp [ρi, ρ0, setR, hab]
                · simp [ρi, ρ0, setR, hj1, hj2, hjF, hjEq]
        · rcases Nat.lt_or_gt_of_ne hab with hlt | hgt
          · have ha0 : ρi d1E1 = 0 := by rw [hE1]; omega
            have hb1 : ρi d1E2 ≠ 0 := by rw [hE2]; omega
            have hstep : Runs w body ρi p _ p _ _ := Runs.ifZT (w := w) (r := d1E1) ha0
              (Runs.ifZF (w := w) (r := d1E2) hb1 (Runs.dec (w := w) d1F ρi p))
            refine ⟨_, p, ⟨rfl, fun h => by omega, fun _ => ?_⟩, (hstep.mono (by omega)).out (by simp)⟩
            funext j
            by_cases hj2 : j = d1E2
            · subst hj2; simp [ρi, setR]
            · by_cases hj1 : j = d1E1
              · subst hj1; simp [ρi, setR]
              · by_cases hjF : j = d1F
                · subst hjF; simp [ρi, ρ0, setR]
                · by_cases hjEq : j = d1Eq
                  · subst hjEq; simp [ρi, ρ0, setR, hab]
                  · simp [ρi, ρ0, setR, hj1, hj2, hjF, hjEq]
          · have ha1 : ρi d1E1 ≠ 0 := by rw [hE1]; omega
            have hb0 : ρi d1E2 = 0 := by rw [hE2]; omega
            have hstep : Runs w body ρi p _ p _ _ := Runs.ifZF (w := w) (r := d1E1) ha1
              (Runs.ifZT (w := w) (r := d1E2) hb0 (Runs.dec (w := w) d1F ρi p))
            refine ⟨_, p, ⟨rfl, fun h => by omega, fun _ => ?_⟩, (hstep.mono (by omega)).out (by simp)⟩
            funext j
            by_cases hj2 : j = d1E2
            · subst hj2; simp [ρi, setR]
            · by_cases hj1 : j = d1E1
              · subst hj1; simp [ρi, setR]
              · by_cases hjF : j = d1F
                · subst hjF; simp [ρi, ρ0, setR]
                · by_cases hjEq : j = d1Eq
                  · subst hjEq; simp [ρi, ρ0, setR, hab]
                  · simp [ρi, ρ0, setR, hj1, hj2, hjF, hjEq])
    ρ1 p ⟨rfl, fun _ => by simp [ρ1, a, b], fun h => by omega⟩
  obtain ⟨ρ2, p2, ⟨rfl, _, hρ2⟩, hloop_r⟩ := hloop
  have hρ2' := hρ2 rfl
  subst hρ2'
  let ρ2_end := setR (setR (setR (setR ρ d1Eq (if a = b then 1 else 0)) d1F 0) d1E1 (a - m)) d1E2 (b - m)
  have hc1 := clear_spec (w := w) d1E1 ρ2_end p
  have hc2 := clear_spec (w := w) d1E2 (setR ρ2_end d1E1 0) p
  have hfin : setR (setR ρ2_end d1E1 0) d1E2 0 =
      setR ρ d1Eq (if a = b then 1 else 0) := by
    funext j
    by_cases hj2 : j = d1E2
    · subst hj2; simp [setR, hc.2.2.2.2.2.2]
    · by_cases hj1 : j = d1E1
      · subst hj1; simp [ρ2_end, setR, hc.2.2.2.2.2.1]
      · by_cases hjF : j = d1F
        · subst hjF; simp [ρ2_end, setR, hc.2.2.2.2.1]
        · by_cases hjEq : j = d1Eq
          · subst hjEq; simp [ρ2_end, setR]
          · simp [ρ2_end, setR, hj1, hj2, hjF, hjEq]
  rw [hfin] at hc2
  have hval1 : ρ2_end d1E1 = a - m := by simp [ρ2_end, setR]
  have hval2 : setR ρ2_end d1E1 0 d1E2 = b - m := by simp [ρ2_end, setR]
  rw [hval1] at hc1
  rw [hval2] at hc2
  have hall := s1.seq (s2.seq (s3.seq (s4.seq (s5.seq (s6.seq (s7.seq (hloop_r.seq (hc1.seq hc2))))))))
  have hcost : 6 * 0 + 2 + (6 * 0 + 2 + (6 * ρ d1Eq + 2 + (6 * 0 + 2 + (1 + (15 * a + 4 + (15 * b + 4 +
      ((m + 1) * (12 + 4) + 2 + (6 * (a - m) + 2 + (6 * (b - m) + 2))))))))) ≤ 30 * (a + b) + 6 * ρ d1Eq + 80 := by omega
  exact (hall.mono hcost).out (by simp)

/-- Per-gate cost bound for `d1GateBody` on a circuit with wire count `≤ W`. -/
private def d1GateCost (W : Nat) : Nat :=
  4000 * (W + 1) ^ 2 + 2000

private theorem d1GateBody_gate {m : Nat} {w : List OutSym} (g : QGate m)
    (pre rest : List OutSym) (hw : w = pre ++ (encodeQuantumGate g ++ rest))
    (ρ : Regs 12) (hc : D1Clean ρ) (hG : ρ d1G = 1)
    (hA : ρ d1A ≤ m) (hB : ρ d1B ≤ m) (hC : ρ d1C ≤ m) (hEq : ρ d1Eq ≤ 1) :
    ∃ ρ', D1Clean ρ' ∧ ρ' d1G = 1 ∧ ρ' d1A ≤ m ∧ ρ' d1B ≤ m ∧ ρ' d1C ≤ m ∧ ρ' d1Eq ≤ 1 ∧
      Runs w d1GateBody ρ pre.length ρ' (pre.length + (encodeQuantumGate g).length)
        (d1GateCost m) (encodeCTGates (compileQGateToCT g)) := by
  cases g with
  | h t =>
    have hsym : w[pre.length]? = some .gH := by
      rw [hw, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    have hadv : min (pre.length + 1) w.length = pre.length + 1 := by
      rw [hw]; simp [encodeQuantumGate]
    have hw' : w = (pre ++ [.gH]) ++ (encodeNat t.val ++ OutSym.sep :: rest) := by
      rw [hw]; simp [encodeQuantumGate, List.append_assoc]
    have s1 := Runs.adv (w := w) ρ pre.length
    rw [hadv] at s1
    have s2 := d1ReadNat_runs (w := w) d1A (by decide) (by decide) (by decide)
      (pre ++ [.gH]) rest t.val hw' ρ hc
    simp only [List.length_append, List.length_singleton] at s2
    have hc' := d1Clean_setR hc d1A t.val (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    have s3 := d1Emit1_runs (w := w) .gH d1A (by decide) (by decide) (setR ρ d1A t.val) (pre.length + 1 + (encodeNatBits t.val).length + 1) hc'
    simp only [setR, ↓reduceIte] at s3
    have hall : Runs w d1GateBody ρ pre.length (setR ρ d1A t.val) _ _ _ :=
      Runs.ifSymT hsym (s1.seq (s2.seq s3))
    have hlen : pre.length + 1 + (encodeNatBits t.val).length + 1 =
        pre.length + (encodeQuantumGate (.h t)).length := by
      simp [encodeQuantumGate, encodeNat]; omega
    rw [hlen] at hall
    refine ⟨setR ρ d1A t.val, hc', by rw [setR_other _ _ (by decide)]; exact hG, by rw [setR_same]; exact Nat.le_of_lt t.isLt,
      by rw [setR_other _ _ (by decide)]; exact hB, by rw [setR_other _ _ (by decide)]; exact hC, by rw [setR_other _ _ (by decide)]; exact hEq, ?_⟩
    have htv : t.val ≤ m := Nat.le_of_lt t.isLt
    have hmul : (t.val + 1) * (31 * (2 * t.val + 1) + 15) ≤ (m + 1) * (31 * (2 * m + 1) + 15) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hsq : (m + 1) * (31 * (2 * m + 1) + 15) ≤ 62 * (m + 1) ^ 2 + 15 * (m + 1) := by
      rw [Nat.pow_two]; grind
    have h1m : m + 1 ≤ (m + 1) ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_self (m + 1)
    exact (hall.mono (by unfold d1GateCost; omega)).out
      (by simp [compileQGateToCT, encodeCTGates, encodeCTGate])
  | cnot c t hct =>
    have hsym : w[pre.length]? = some .gCNOT := by
      rw [hw, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    have hneH : w[pre.length]? ≠ some .gH := by rw [hsym]; decide
    have hadv : min (pre.length + 1) w.length = pre.length + 1 := by
      rw [hw]; simp [encodeQuantumGate]
    have hw1 : w = (pre ++ [.gCNOT]) ++ (encodeNat c.val ++ OutSym.sep :: (encodeNat t.val ++ OutSym.sep :: rest)) := by
      rw [hw]; simp [encodeQuantumGate, List.append_assoc]
    have hw2 : w = (pre ++ [.gCNOT] ++ encodeNat c.val ++ [.sep]) ++ (encodeNat t.val ++ OutSym.sep :: rest) := by
      rw [hw]; simp [encodeQuantumGate, List.append_assoc]
    have s1 := Runs.adv (w := w) ρ pre.length
    rw [hadv] at s1
    have s2 := d1ReadNat_runs (w := w) d1A (by decide) (by decide) (by decide)
      (pre ++ [.gCNOT]) _ c.val hw1 ρ hc
    simp only [List.length_append, List.length_singleton] at s2
    have hc1 := d1Clean_setR hc d1A c.val (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    have s3 := d1ReadNat_runs (w := w) d1B (by decide) (by decide) (by decide)
      (pre ++ [.gCNOT] ++ encodeNat c.val ++ [.sep]) rest t.val hw2 (setR ρ d1A c.val) hc1
    simp only [List.length_append, List.length_singleton, encodeNat, List.length_map] at s3
    have hc2 := d1Clean_setR hc1 d1B t.val (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    have s4 := d1Emit2_runs (w := w) .gCNOT d1A d1B (by decide) (by decide) (by decide) (by decide)
      (setR (setR ρ d1A c.val) d1B t.val) (pre.length + 1 + (encodeNatBits c.val).length + 1 + (encodeNatBits t.val).length + 1) hc2
    have ha' : setR (setR ρ d1A c.val) d1B t.val d1A = c.val := by simp [setR, d1A, d1B]
    have hb' : setR (setR ρ d1A c.val) d1B t.val d1B = t.val := by simp [setR, d1B]
    rw [ha', hb'] at s4
    have hall : Runs w d1GateBody ρ pre.length (setR (setR ρ d1A c.val) d1B t.val) _ _ _ :=
      Runs.ifSymF hneH (Runs.ifSymT hsym (s1.seq (s2.seq (s3.seq s4))))
    have hlen : pre.length + 1 + (encodeNatBits c.val).length + 1 + (encodeNatBits t.val).length + 1 =
        pre.length + (encodeQuantumGate (.cnot c t hct)).length := by
      simp [encodeQuantumGate, encodeNat]; omega
    rw [hlen] at hall
    refine ⟨setR (setR ρ d1A c.val) d1B t.val, hc2, by rw [setR_other _ _ (by decide), setR_other _ _ (by decide)]; exact hG, by rw [setR_other _ _ (by decide), setR_same]; exact Nat.le_of_lt c.isLt,
      by rw [setR_same]; exact Nat.le_of_lt t.isLt, by rw [setR_other _ _ (by decide), setR_other _ _ (by decide)]; exact hC, by rw [setR_other _ _ (by decide), setR_other _ _ (by decide)]; exact hEq, ?_⟩
    have hcv : c.val ≤ m := Nat.le_of_lt c.isLt
    have htv : t.val ≤ m := Nat.le_of_lt t.isLt
    have hmul1 : (c.val + 1) * (31 * (2 * c.val + 1) + 15) ≤ (m + 1) * (31 * (2 * m + 1) + 15) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hmul2 : (t.val + 1) * (31 * (2 * t.val + 1) + 15) ≤ (m + 1) * (31 * (2 * m + 1) + 15) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hsq : (m + 1) * (31 * (2 * m + 1) + 15) ≤ 62 * (m + 1) ^ 2 + 15 * (m + 1) := by
      rw [Nat.pow_two]; grind
    have h1m : m + 1 ≤ (m + 1) ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_self (m + 1)
    have hrb : setR ρ d1A c.val d1B = ρ d1B := by simp [setR, d1A, d1B]
    rw [hrb] at hall
    exact (hall.mono (by unfold d1GateCost; omega)).out
      (by simp [compileQGateToCT, encodeCTGates, encodeCTGate])
  | x t =>
    have hsym : w[pre.length]? = some .gX := by
      rw [hw, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    have hneH : w[pre.length]? ≠ some .gH := by rw [hsym]; decide
    have hneC : w[pre.length]? ≠ some .gCNOT := by rw [hsym]; decide
    have hadv : min (pre.length + 1) w.length = pre.length + 1 := by
      rw [hw]; simp [encodeQuantumGate]
    have hw' : w = (pre ++ [.gX]) ++ (encodeNat t.val ++ OutSym.sep :: rest) := by
      rw [hw]; simp [encodeQuantumGate, List.append_assoc]
    have s1 := Runs.adv (w := w) ρ pre.length
    rw [hadv] at s1
    have s2 := d1ReadNat_runs (w := w) d1A (by decide) (by decide) (by decide)
      (pre ++ [.gX]) rest t.val hw' ρ hc
    simp only [List.length_append, List.length_singleton] at s2
    have hc' := d1Clean_setR hc d1A t.val (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    have sh := d1Emit1_runs (w := w) .gH d1A (by decide) (by decide) (setR ρ d1A t.val) (pre.length + 1 + (encodeNatBits t.val).length + 1) hc'
    have ss := d1Emit1_runs (w := w) .gX d1A (by decide) (by decide) (setR ρ d1A t.val) (pre.length + 1 + (encodeNatBits t.val).length + 1) hc'
    simp only [setR, ↓reduceIte] at sh ss
    have hall : Runs w d1GateBody ρ pre.length (setR ρ d1A t.val) _ _ _ :=
      Runs.ifSymF hneH (Runs.ifSymF hneC (Runs.ifSymT hsym
        (s1.seq (s2.seq (sh.seq (ss.seq (ss.seq sh)))))))
    have hlen : pre.length + 1 + (encodeNatBits t.val).length + 1 =
        pre.length + (encodeQuantumGate (.x t)).length := by
      simp [encodeQuantumGate, encodeNat]; omega
    rw [hlen] at hall
    refine ⟨setR ρ d1A t.val, hc', by rw [setR_other _ _ (by decide)]; exact hG, by rw [setR_same]; exact Nat.le_of_lt t.isLt,
      by rw [setR_other _ _ (by decide)]; exact hB, by rw [setR_other _ _ (by decide)]; exact hC, by rw [setR_other _ _ (by decide)]; exact hEq, ?_⟩
    have htv : t.val ≤ m := Nat.le_of_lt t.isLt
    have hmul : (t.val + 1) * (31 * (2 * t.val + 1) + 15) ≤ (m + 1) * (31 * (2 * m + 1) + 15) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hsq : (m + 1) * (31 * (2 * m + 1) + 15) ≤ 62 * (m + 1) ^ 2 + 15 * (m + 1) := by
      rw [Nat.pow_two]; grind
    have h1m : m + 1 ≤ (m + 1) ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_self (m + 1)
    exact (hall.mono (by unfold d1GateCost; omega)).out
      (by simp [compileQGateToCT, encodeCTGates, encodeCTGate, List.append_assoc])
  | toffoli c1 c2 t h1 h2 =>
    have hsym : w[pre.length]? = some .gToffoli := by
      rw [hw, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    have hneH : w[pre.length]? ≠ some .gH := by rw [hsym]; decide
    have hneC : w[pre.length]? ≠ some .gCNOT := by rw [hsym]; decide
    have hneX : w[pre.length]? ≠ some .gX := by rw [hsym]; decide
    have hadv : min (pre.length + 1) w.length = pre.length + 1 := by
      rw [hw]; simp [encodeQuantumGate]
    have hw1 : w = (pre ++ [.gToffoli]) ++ (encodeNat c1.val ++ OutSym.sep ::
        (encodeNat c2.val ++ OutSym.sep :: (encodeNat t.val ++ OutSym.sep :: rest))) := by
      rw [hw]; simp [encodeQuantumGate, List.append_assoc]
    have hw2 : w = (pre ++ [.gToffoli] ++ encodeNat c1.val ++ [.sep]) ++
        (encodeNat c2.val ++ OutSym.sep :: (encodeNat t.val ++ OutSym.sep :: rest)) := by
      rw [hw]; simp [encodeQuantumGate, List.append_assoc]
    have hw3 : w = (pre ++ [.gToffoli] ++ encodeNat c1.val ++ [.sep] ++ encodeNat c2.val ++ [.sep]) ++
        (encodeNat t.val ++ OutSym.sep :: rest) := by
      rw [hw]; simp [encodeQuantumGate, List.append_assoc]
    have s1 := Runs.adv (w := w) ρ pre.length
    rw [hadv] at s1
    have s2 := d1ReadNat_runs (w := w) d1A (by decide) (by decide) (by decide)
      (pre ++ [.gToffoli]) _ c1.val hw1 ρ hc
    simp only [List.length_append, List.length_singleton] at s2
    have hc1 := d1Clean_setR hc d1A c1.val (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    have s3 := d1ReadNat_runs (w := w) d1B (by decide) (by decide) (by decide)
      (pre ++ [.gToffoli] ++ encodeNat c1.val ++ [.sep]) _ c2.val hw2 (setR ρ d1A c1.val) hc1
    simp only [List.length_append, List.length_singleton, encodeNat, List.length_map] at s3
    have hc2 := d1Clean_setR hc1 d1B c2.val (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    have s4 := d1ReadNat_runs (w := w) d1C (by decide) (by decide) (by decide)
      (pre ++ [.gToffoli] ++ encodeNat c1.val ++ [.sep] ++ encodeNat c2.val ++ [.sep]) rest t.val hw3
      (setR (setR ρ d1A c1.val) d1B c2.val) hc2
    simp only [List.length_append, List.length_singleton, encodeNat, List.length_map] at s4
    have hc3 := d1Clean_setR hc2 d1C t.val (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    let ρ3 := setR (setR (setR ρ d1A c1.val) d1B c2.val) d1C t.val
    have hρ3A : ρ3 d1A = c1.val := by simp [ρ3, setR, d1A, d1B, d1C]
    have hρ3B : ρ3 d1B = c2.val := by simp [ρ3, setR, d1B, d1C]
    have hρ3C : ρ3 d1C = t.val := by simp [ρ3]
    have hρ3Eq : ρ3 d1Eq = ρ d1Eq := by simp only [ρ3]; rw [setR_other _ _ (by decide), setR_other _ _ (by decide), setR_other _ _ (by decide)]
    have s5 := d1EqAB_runs (w := w) ρ3 (pre.length + 1 + (encodeNatBits c1.val).length + 1 + (encodeNatBits c2.val).length + 1 + (encodeNatBits t.val).length + 1) hc3
    rw [hρ3A, hρ3B, hρ3Eq] at s5
    let ρ4 := setR ρ3 d1Eq (if c1.val = c2.val then 1 else 0)
    have hc4 := d1Clean_setR hc3 d1Eq (if c1.val = c2.val then 1 else 0)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hρ4A : ρ4 d1A = c1.val := by simp only [ρ4]; rw [setR_other _ _ (by decide)]; exact hρ3A
    have hρ4B : ρ4 d1B = c2.val := by simp only [ρ4]; rw [setR_other _ _ (by decide)]; exact hρ3B
    have hρ4C : ρ4 d1C = t.val := by simp only [ρ4]; rw [setR_other _ _ (by decide)]; exact hρ3C
    have hlen : pre.length + 1 + (encodeNatBits c1.val).length + 1 +
        (encodeNatBits c2.val).length + 1 + (encodeNatBits t.val).length + 1 =
        pre.length + (encodeQuantumGate (.toffoli c1 c2 t h1 h2)).length := by
      simp [encodeQuantumGate, encodeNat]; omega
    have hbranch : Runs w (.ifZ d1Eq d1EmitToffoliNe (d1Emit2 .gCNOT d1A d1C))
        ρ4 (pre.length + (encodeQuantumGate (.toffoli c1 c2 t h1 h2)).length)
        ρ4 (pre.length + (encodeQuantumGate (.toffoli c1 c2 t h1 h2)).length)
        (3000 * m + 500) (encodeCTGates (compileQGateToCT (.toffoli c1 c2 t h1 h2))) := by
      by_cases hcc : c1 = c2
      · have hval : c1.val = c2.val := congrArg Fin.val hcc
        have hnz : ρ4 d1Eq ≠ 0 := by simp [ρ4, hval]
        have se := d1Emit2_runs (w := w) .gCNOT d1A d1C (by decide) (by decide) (by decide) (by decide)
          ρ4 (pre.length + (encodeQuantumGate (.toffoli c1 c2 t h1 h2)).length) hc4
        rw [hρ4A, hρ4C] at se
        have h1' : Runs w (.ifZ d1Eq d1EmitToffoliNe (d1Emit2 .gCNOT d1A d1C)) ρ4 _ ρ4 _ _ _ := Runs.ifZF hnz se
        have hc1m : c1.val ≤ m := Nat.le_of_lt c1.isLt
        have htm : t.val ≤ m := Nat.le_of_lt t.isLt
        exact (h1'.mono (by omega)).out
          (by simp [compileQGateToCT, hcc, encodeCTGates, encodeCTGate])
      · have hval : c1.val ≠ c2.val := fun h => hcc (Fin.ext h)
        have hz : ρ4 d1Eq = 0 := by simp [ρ4, hval]
        have eH_C := d1Emit1_runs (w := w) .gH d1C (by decide) (by decide) ρ4 (pre.length + (encodeQuantumGate (.toffoli c1 c2 t h1 h2)).length) hc4
        have eCN_BC := d1Emit2_runs (w := w) .gCNOT d1B d1C (by decide) (by decide) (by decide) (by decide) ρ4 (pre.length + (encodeQuantumGate (.toffoli c1 c2 t h1 h2)).length) hc4
        have eTdg_C := d1EmitTdg_runs (w := w) d1C (by decide) (by decide) ρ4 (pre.length + (encodeQuantumGate (.toffoli c1 c2 t h1 h2)).length) hc4
        have eCN_AC := d1Emit2_runs (w := w) .gCNOT d1A d1C (by decide) (by decide) (by decide) (by decide) ρ4 (pre.length + (encodeQuantumGate (.toffoli c1 c2 t h1 h2)).length) hc4
        have eT_C := d1Emit1_runs (w := w) .gToffoli d1C (by decide) (by decide) ρ4 (pre.length + (encodeQuantumGate (.toffoli c1 c2 t h1 h2)).length) hc4
        have eT_B := d1Emit1_runs (w := w) .gToffoli d1B (by decide) (by decide) ρ4 (pre.length + (encodeQuantumGate (.toffoli c1 c2 t h1 h2)).length) hc4
        have eCN_AB := d1Emit2_runs (w := w) .gCNOT d1A d1B (by decide) (by decide) (by decide) (by decide) ρ4 (pre.length + (encodeQuantumGate (.toffoli c1 c2 t h1 h2)).length) hc4
        have eT_A := d1Emit1_runs (w := w) .gToffoli d1A (by decide) (by decide) ρ4 (pre.length + (encodeQuantumGate (.toffoli c1 c2 t h1 h2)).length) hc4
        have eTdg_B := d1EmitTdg_runs (w := w) d1B (by decide) (by decide) ρ4 (pre.length + (encodeQuantumGate (.toffoli c1 c2 t h1 h2)).length) hc4
        rw [hρ4A] at eCN_AC eCN_AB eT_A
        rw [hρ4B] at eCN_BC eT_B eCN_AB eTdg_B
        rw [hρ4C] at eH_C eCN_BC eTdg_C eCN_AC eT_C
        have se := eH_C.seq (eCN_BC.seq (eTdg_C.seq (eCN_AC.seq (eT_C.seq (eCN_BC.seq (eTdg_C.seq
          (eCN_AC.seq (eT_B.seq (eT_C.seq (eH_C.seq (eCN_AB.seq (eT_A.seq (eTdg_B.seq eCN_AB)))))))))))))
        have h1' : Runs w (.ifZ d1Eq d1EmitToffoliNe (d1Emit2 .gCNOT d1A d1C)) ρ4 _ ρ4 _ _ _ := Runs.ifZT hz se
        have hc1m : c1.val ≤ m := Nat.le_of_lt c1.isLt
        have hc2m : c2.val ≤ m := Nat.le_of_lt c2.isLt
        have htm : t.val ≤ m := Nat.le_of_lt t.isLt
        exact (h1'.mono (by omega)).out
          (by simp [compileQGateToCT, hcc, ctTdg, encodeCTGates, encodeCTGate, List.append_assoc])
    rw [← hlen] at hbranch
    have hall : Runs w d1GateBody ρ pre.length ρ4 _ _ _ :=
      Runs.ifSymF hneH (Runs.ifSymF hneC (Runs.ifSymF hneX (Runs.ifSymT hsym
        (s1.seq (s2.seq (s3.seq (s4.seq (s5.seq hbranch))))))))
    rw [hlen] at hall
    refine ⟨ρ4, hc4, by simp only [ρ4, ρ3]; rw [setR_other _ _ (by decide), setR_other _ _ (by decide), setR_other _ _ (by decide), setR_other _ _ (by decide)]; exact hG, by rw [hρ4A]; exact Nat.le_of_lt c1.isLt,
      by rw [hρ4B]; exact Nat.le_of_lt c2.isLt, by rw [hρ4C]; exact Nat.le_of_lt t.isLt,
      by simp [ρ4]; split <;> omega, ?_⟩
    have hc1m : c1.val ≤ m := Nat.le_of_lt c1.isLt
    have hc2m : c2.val ≤ m := Nat.le_of_lt c2.isLt
    have htm : t.val ≤ m := Nat.le_of_lt t.isLt
    have hmul1 : (c1.val + 1) * (31 * (2 * c1.val + 1) + 15) ≤ (m + 1) * (31 * (2 * m + 1) + 15) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hmul2 : (c2.val + 1) * (31 * (2 * c2.val + 1) + 15) ≤ (m + 1) * (31 * (2 * m + 1) + 15) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hmul3 : (t.val + 1) * (31 * (2 * t.val + 1) + 15) ≤ (m + 1) * (31 * (2 * m + 1) + 15) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hsq : (m + 1) * (31 * (2 * m + 1) + 15) ≤ 62 * (m + 1) ^ 2 + 15 * (m + 1) := by
      rw [Nat.pow_two]; grind
    have h1m : m + 1 ≤ (m + 1) ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_self (m + 1)
    have hrb : setR ρ d1A c1.val d1B = ρ d1B := by simp [setR, d1A, d1B]
    have hrc : setR (setR ρ d1A c1.val) d1B c2.val d1C = ρ d1C := by simp [setR, d1A, d1B, d1C]
    rw [hrb, hrc] at hall
    exact (hall.mono (by unfold d1GateCost; omega)).out (by simp)

private theorem d1GateBody_eof {w : List OutSym} (ρ : Regs 12) (hG : ρ d1G = 1) :
    Runs w d1GateBody ρ w.length (setR ρ d1G 0) w.length 20 [] := by
  have hnone : w[w.length]? = none := List.getElem?_eq_none (Nat.le_refl _)
  have hneH : w[w.length]? ≠ some .gH := by rw [hnone]; decide
  have hneC : w[w.length]? ≠ some .gCNOT := by rw [hnone]; decide
  have hneX : w[w.length]? ≠ some .gX := by rw [hnone]; decide
  have hneT : w[w.length]? ≠ some .gToffoli := by rw [hnone]; decide
  have hdec := Runs.dec (w := w) d1G ρ w.length
  rw [hG] at hdec
  have h : Runs w d1GateBody ρ w.length (setR ρ d1G 0) w.length _ [] :=
    Runs.ifSymF hneH (Runs.ifSymF hneC (Runs.ifSymF hneX (Runs.ifSymF hneT hdec)))
  exact h.mono (by omega)

private theorem d1Compiler_spec {n : Nat} (c : QuantumCircuit n) :
    let w := encodeQuantumCircuit c
    let m := n + c.ancillas
    ∃ ρ p cost, cost ≤ w.length + (c.gates.length + 2) * (d1GateCost m + 100) + 100 ∧
      Exec w d1Compiler (regs0 12 n) w.length ρ p cost (encodeCTCircuit (compileCircuitToCT c)) := by
  intro w m
  -- Step 1: rewind, read ancillas & output, emit header, inc d1G
  have hc0 : D1Clean (regs0 12 n) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [regs0]
  have s0 := Runs.rewind (w := w) (regs0 12 n) w.length
  have hw1 : w = [] ++ (encodeNat c.ancillas ++ OutSym.sep :: (encodeNat c.output.val ++ OutSym.sep :: encodeQuantumGates c.gates)) := by
    simp [w, encodeQuantumCircuit, encodeHeader, List.append_assoc]
  have s1 := d1ReadNat_runs (w := w) d1A (by decide) (by decide) (by decide) [] _ c.ancillas hw1 (regs0 12 n) hc0
  simp only [List.length_nil, Nat.zero_add] at s1
  have hc1 := d1Clean_setR hc0 d1A c.ancillas (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have s2 := d1EmitNat_runs (w := w) d1A (by decide) (by decide) (setR (regs0 12 n) d1A c.ancillas) ((encodeNatBits c.ancillas).length + 1) hc1
  simp only [setR, ↓reduceIte] at s2
  have s3 := Runs.emit (w := w) .sep (setR (regs0 12 n) d1A c.ancillas) ((encodeNatBits c.ancillas).length + 1)
  have hw2 : w = (encodeNat c.ancillas ++ [.sep]) ++ (encodeNat c.output.val ++ OutSym.sep :: encodeQuantumGates c.gates) := by
    simp [w, encodeQuantumCircuit, encodeHeader, List.append_assoc]
  have s4 := d1ReadNat_runs (w := w) d1B (by decide) (by decide) (by decide)
    (encodeNat c.ancillas ++ [.sep]) _ c.output.val hw2 (setR (regs0 12 n) d1A c.ancillas) hc1
  simp only [List.length_append, List.length_singleton, encodeNat, List.length_map] at s4
  have hc2 := d1Clean_setR hc1 d1B c.output.val (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have s5 := d1EmitNat_runs (w := w) d1B (by decide) (by decide) (setR (setR (regs0 12 n) d1A c.ancillas) d1B c.output.val) ((encodeNatBits c.ancillas).length + 1 + (encodeNatBits c.output.val).length + 1) hc2
  simp only [setR, ↓reduceIte] at s5
  have s6 := Runs.emit (w := w) .sep (setR (setR (regs0 12 n) d1A c.ancillas) d1B c.output.val) ((encodeNatBits c.ancillas).length + 1 + (encodeNatBits c.output.val).length + 1)
  have s7 := Runs.inc (w := w) d1G (setR (setR (regs0 12 n) d1A c.ancillas) d1B c.output.val) ((encodeNatBits c.ancillas).length + 1 + (encodeNatBits c.output.val).length + 1)
  let ρ_hdr := setR (setR (setR (regs0 12 n) d1A c.ancillas) d1B c.output.val) d1G 1
  have hρ_hdr_eq : setR (setR (setR (regs0 12 n) d1A c.ancillas) d1B c.output.val) d1G
      (setR (setR (regs0 12 n) d1A c.ancillas) d1B c.output.val d1G + 1) = ρ_hdr := by
    have : setR (setR (regs0 12 n) d1A c.ancillas) d1B c.output.val d1G = 0 := by
      rw [setR_other _ _ (by decide), setR_other _ _ (by decide)]; simp [regs0]
    rw [this]
  rw [hρ_hdr_eq] at s7
  have hc_hdr := d1Clean_setR hc2 d1G 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  -- Step 2: loop over c.gates (c.gates.length + 1 iterations: g gates + 1 EOF)
  let p_hdr := (encodeHeader c.ancillas c.output.val).length
  have hp_hdr : (encodeNatBits c.ancillas).length + 1 + (encodeNatBits c.output.val).length + 1 = p_hdr := by
    simp [p_hdr, encodeHeader, encodeNat]; omega
  rw [hp_hdr] at s4 s5 s6 s7
  let pref : Nat → List OutSym := fun i =>
    encodeHeader c.ancillas c.output.val ++ encodeQuantumGates (c.gates.take i)
  let suff : Nat → List OutSym := fun i =>
    encodeQuantumGates (c.gates.drop i)
  have hsplit : ∀ i, w = pref i ++ suff i := by
    intro i
    have hApp : ∀ (xs ys : List (QGate m)),
        encodeQuantumGates (xs ++ ys) = encodeQuantumGates xs ++ encodeQuantumGates ys := by
      intro xs ys; induction xs with | nil => rfl | cons x xs ih => simp [encodeQuantumGates, ih, List.append_assoc]
    simp only [w, encodeQuantumCircuit, pref, suff, List.append_assoc]
    rw [← hApp, List.take_append_drop]
  let Inv : Nat → Regs 12 → Nat → Prop := fun i ρ' p' =>
    (i ≤ c.gates.length → D1Clean ρ' ∧ ρ' d1G = 1 ∧ ρ' d1A ≤ m ∧ ρ' d1B ≤ m ∧ ρ' d1C ≤ m ∧ ρ' d1Eq ≤ 1 ∧ p' = (pref i).length) ∧
    (i = c.gates.length + 1 → ρ' d1G = 0 ∧ p' = w.length)
  let O : Nat → List OutSym := fun i =>
    match c.gates[i]? with
    | some g => encodeCTGates (compileQGateToCT g)
    | none => []
  have hloop := Runs.loop (w := w) d1G d1GateBody (d1GateCost m) (c.gates.length + 1) Inv O
    (fun i hi ρ' p' hI => by have := (hI.1 (by omega)).2.1; omega)
    (fun ρ' p' hI => (hI.2 rfl).1)
    (fun i hi ρ' p' hI => by
      rcases Nat.lt_or_ge i c.gates.length with hig | hig
      · obtain ⟨hc', hG', hA', hB', hC', hEq', hp'⟩ := hI.1 (by omega)
        subst hp'
        have hdrop : c.gates.drop i = c.gates[i] :: c.gates.drop (i + 1) := List.drop_eq_getElem_cons hig
        have hw_i : w = pref i ++ (encodeQuantumGate c.gates[i] ++ suff (i + 1)) := by
          rw [hsplit i]; simp only [suff, hdrop, encodeQuantumGates]
        obtain ⟨ρ'', hc'', hG'', hA'', hB'', hC'', hEq'', hrun⟩ :=
          d1GateBody_gate c.gates[i] (pref i) (suff (i + 1)) hw_i ρ' hc' hG' hA' hB' hC' hEq'
        have htake : c.gates.take (i + 1) = c.gates.take i ++ [c.gates[i]] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hig]; rfl
        have hApp : ∀ (xs ys : List (QGate m)),
            encodeQuantumGates (xs ++ ys) = encodeQuantumGates xs ++ encodeQuantumGates ys := by
          intro xs ys; induction xs with | nil => rfl | cons x xs ih => simp [encodeQuantumGates, ih, List.append_assoc]
        have hpref_len : (pref i).length + (encodeQuantumGate c.gates[i]).length = (pref (i + 1)).length := by
          simp only [pref, htake, hApp, encodeQuantumGates, List.append_nil, List.length_append]; omega
        rw [hpref_len] at hrun
        refine ⟨ρ'', (pref (i + 1)).length, ⟨fun _ => ⟨hc'', hG'', hA'', hB'', hC'', hEq'', rfl⟩,
          fun h => by omega⟩, hrun.out ?_⟩
        simp [O, List.getElem?_eq_getElem hig]
      · have hi_eq : i = c.gates.length := by omega
        subst hi_eq
        obtain ⟨_, hG', _, _, _, _, hp'⟩ := hI.1 (Nat.le_refl _)
        have hp_w : p' = w.length := by
          rw [hp']; simp [pref, w, encodeQuantumCircuit]
        subst hp_w
        have heof := d1GateBody_eof (w := w) ρ' hG'
        refine ⟨setR ρ' d1G 0, w.length, ⟨fun h => by omega, fun _ => ⟨by simp [setR], rfl⟩⟩,
          (heof.mono (by unfold d1GateCost; omega)).out ?_⟩
        simp [O])
    ρ_hdr p_hdr
    ⟨fun _ => ⟨hc_hdr, by simp [ρ_hdr], by simp [ρ_hdr, setR, d1A, d1B, d1G, m],
      by simp [ρ_hdr, setR, d1B, d1G, m],
      by simp [ρ_hdr, setR, regs0, d1C, d1G, d1B, d1A], by simp [ρ_hdr, setR, regs0, d1Eq, d1G, d1B, d1A],
      by simp [pref, p_hdr, encodeQuantumGates]⟩, fun h => by omega⟩
  obtain ⟨ρ_end, p_end, _, hloop_r⟩ := hloop
  have hout : (List.range (c.gates.length + 1)).flatMap O = encodeCTGates (compileQGatesToCT c.gates) := by
    have hlast : List.range (c.gates.length + 1) = List.range c.gates.length ++ [c.gates.length] :=
      List.range_succ
    rw [hlast, List.flatMap_append, List.flatMap_cons, List.flatMap_nil]
    have hnone : O c.gates.length = [] := by simp [O]
    rw [hnone, List.append_nil, List.append_nil]
    have hflat : ∀ (gs : List (QGate (n + c.ancillas))),
        (List.range gs.length).flatMap (fun i => match gs[i]? with | some g => encodeCTGates (compileQGateToCT g) | none => []) =
        encodeCTGates (compileQGatesToCT gs) := by
      intro gs
      induction gs with
      | nil => rfl
      | cons g gs ih =>
        simp only [List.length_cons, range_succ_flatMap, List.getElem?_cons_zero, List.getElem?_cons_succ,
          compileQGatesToCT, encodeCTGates_append, ih]
    exact hflat c.gates
  rw [hout] at hloop_r
  have hall := s0.seq (s1.seq (s2.seq (s3.seq (s4.seq (s5.seq (s6.seq (s7.seq hloop_r)))))))
  have hr0A : regs0 12 n d1A = 0 := by simp [regs0]
  have hr0B : setR (regs0 12 n) d1A c.ancillas d1B = 0 := by rw [setR_other _ _ (by decide)]; simp [regs0]
  rw [hr0A, hr0B] at hall
  have hanc_le : c.ancillas ≤ m := by omega
  have hout_le : c.output.val ≤ m := Nat.le_of_lt c.output.isLt
  have hm1 : (c.ancillas + 1) * (31 * (2 * c.ancillas + 1) + 15) ≤ (m + 1) * (31 * (2 * m + 1) + 15) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hm2 : (c.output.val + 1) * (31 * (2 * c.output.val + 1) + 15) ≤ (m + 1) * (31 * (2 * m + 1) + 15) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hsq : (m + 1) * (31 * (2 * m + 1) + 15) ≤ 62 * (m + 1) ^ 2 + 15 * (m + 1) := by
    rw [Nat.pow_two]; grind
  have h1m : m + 1 ≤ (m + 1) ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_self (m + 1)
  have hstep : (c.gates.length + 1) * (d1GateCost m + 4) + (d1GateCost m + 100) ≤
      (c.gates.length + 2) * (d1GateCost m + 100) := by
    have hle : (c.gates.length + 1) * (d1GateCost m + 4) ≤ (c.gates.length + 1) * (d1GateCost m + 100) :=
      Nat.mul_le_mul_left _ (by omega)
    have hmul : (c.gates.length + 2) * (d1GateCost m + 100) =
        (c.gates.length + 1) * (d1GateCost m + 100) + (d1GateCost m + 100) := Nat.succ_mul _ _
    omega
  obtain ⟨cost, hcost, hexec⟩ := hall.out (out' := encodeCTCircuit (compileCircuitToCT c)) (by simp [encodeCTCircuit, compileCircuitToCT, encodeHeader, List.append_assoc])
  refine ⟨ρ_end, p_end, cost, ?_, hexec⟩
  have hhdr_cost : w.length + 2 +
      (6 * 0 + 12 + (c.ancillas + 1) * (31 * (2 * c.ancillas + 1) + 15) + 6 * (2 * c.ancillas + 1) +
      (96 * c.ancillas + 8 + (1 + (6 * 0 + 12 + (c.output.val + 1) * (31 * (2 * c.output.val + 1) + 15) +
      6 * (2 * c.output.val + 1) + (96 * c.output.val + 8 + (1 + (1 + ((c.gates.length + 1) * (d1GateCost m + 4) + 2)))))))) ≤
      w.length + (c.gates.length + 2) * (d1GateCost m + 100) + 100 := by
    have hsmall : 2 + (6 * 0 + 12 + (c.ancillas + 1) * (31 * (2 * c.ancillas + 1) + 15) + 6 * (2 * c.ancillas + 1) +
        (96 * c.ancillas + 8 + (1 + (6 * 0 + 12 + (c.output.val + 1) * (31 * (2 * c.output.val + 1) + 15) +
        6 * (2 * c.output.val + 1) + (96 * c.output.val + 8 + (1 + (1 + 2))))))) ≤ d1GateCost m + 100 := by
      unfold d1GateCost; omega
    omega
  exact Nat.le_trans hcost hhdr_cost

/-- **Direction 1 P-Uniformity (PROVED, ZERO `sorry`):**
    Compiling a P-uniform polynomial-size `{X, CNOT, Toffoli, H}` family into `{H, S, T, CNOT}`
    preserves P-uniformity. -/
theorem compileFamilyToCT_pUniform (f : QuantumFamily)
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length)) :
    PUniformCT (compileFamilyToCT f) := by
  obtain ⟨Lb, hLb, hlen⟩ := RM.PolyTimeComputable.length_bound hU
  have hn : PolyBounded (fun n => n) :=
    PolyBounded.mono (fun n => by rw [Nat.pow_one]; omega) (PolyBounded.succ_pow 1)
  have hm : PolyBounded (fun n => n + (f n).ancillas + 1) :=
    PolyBounded.add (PolyBounded.add hn hAnc) (PolyBounded.const 1)
  have hm2 : PolyBounded (fun n => (n + (f n).ancillas + 1) ^ 2) := by
    obtain ⟨c, k, h⟩ := hm
    refine ⟨c * c, k + k, fun n => ?_⟩
    have hn1 := h n
    calc (n + (f n).ancillas + 1) ^ 2
        = (n + (f n).ancillas + 1) * (n + (f n).ancillas + 1) := Nat.pow_two _
      _ ≤ (c * (n + 1) ^ k) * (c * (n + 1) ^ k) := Nat.mul_le_mul hn1 hn1
      _ = (c * c) * ((n + 1) ^ k * (n + 1) ^ k) := by ac_rfl
      _ = (c * c) * (n + 1) ^ (k + k) := by rw [← Nat.pow_add]
  have hGC : PolyBounded (fun n => d1GateCost (n + (f n).ancillas) + 100) := by
    unfold d1GateCost
    exact PolyBounded.add (PolyBounded.add (PolyBounded.scale 4000 hm2) (PolyBounded.const 2000)) (PolyBounded.const 100)
  have hProd : PolyBounded (fun n => ((f n).gates.length + 2) * (d1GateCost (n + (f n).ancillas) + 100)) := by
    obtain ⟨c1, k1, h1⟩ := PolyBounded.add hGates (PolyBounded.const 2)
    obtain ⟨c2, k2, h2⟩ := hGC
    refine ⟨c1 * c2, k1 + k2, fun n => ?_⟩
    calc ((f n).gates.length + 2) * (d1GateCost (n + (f n).ancillas) + 100)
        ≤ (c1 * (n + 1) ^ k1) * (c2 * (n + 1) ^ k2) := Nat.mul_le_mul (h1 n) (h2 n)
      _ = (c1 * c2) * ((n + 1) ^ k1 * (n + 1) ^ k2) := by ac_rfl
      _ = (c1 * c2) * (n + 1) ^ (k1 + k2) := by rw [← Nat.pow_add]
  have hCost : PolyBounded (fun n => Lb n + ((f n).gates.length + 2) * (d1GateCost (n + (f n).ancillas) + 100) + 100) :=
    PolyBounded.add (PolyBounded.add hLb hProd) (PolyBounded.const 100)
  refine RM.polyTime_compose hU d1Compiler
    (fun n => encodeCTCircuit (compileFamilyToCT f n))
    (fun n => Lb n + ((f n).gates.length + 2) * (d1GateCost (n + (f n).ancillas) + 100) + 100)
    hCost (fun n => ?_)
  obtain ⟨ρ, p, cost, hcost, hexec⟩ := d1Compiler_spec (f n)
  exact ⟨ρ, p, cost, Nat.le_trans hcost (by have := hlen n; omega), hexec⟩

end Dir1PUniform

/-- **Direction 1 Headline Theorem (PROVED, ZERO `sorry`):**
    Every language in dyadic `UniformBQP` is in standard complex Clifford+T `ComplexCliffordTUniformBQP`. -/
theorem uniformBQP_subset_complexCliffordTUniformBQP :
    UniformBQP ⊆ ComplexCliffordTUniformBQP := by
  intro L hL
  obtain ⟨f, hU, hAnc, hGates, hDec⟩ := hL
  refine ⟨compileFamilyToCT f, compileFamilyToCT_pUniform f hU hAnc hGates, hAnc, ?_,
    compileFamilyToCT_decides hDec⟩
  exact PolyBounded.mono (fun n => compileQGatesToCT_length_le (f n).gates)
    (PolyBounded.scale 24 hGates)


/-! ## Section 4: Direction 2 (`ComplexCliffordTUniformBQP ⊆ UniformBQP`) -/

/-! ### Step A: Exact 2-Phase-Qubit `ℤ[ζ₈]` Simulation in `{X, CNOT, Toffoli, H}` -/

/-- Exact 2-phase-qubit real encoding of a `CTState M` into `QState (M + 2)` with
    phase qubits `p₁ = 0`, `p₀ = 1` initialized to `H p₀ |00⟩ = (|00⟩ + |01⟩)/√2`. -/
def phaseEncode {M : Nat} (st : CTState M) : QState (M + 2) where
  amp := fun bs =>
    match bs with
    | .cons false (.cons false data) => (st.amp data).a - (st.amp data).d
    | .cons false (.cons true  data) => (st.amp data).a + (st.amp data).b
    | .cons true  (.cons false data) => (st.amp data).b + (st.amp data).c
    | .cons true  (.cons true  data) => (st.amp data).c + (st.amp data).d
  hadamards := st.hadamards + 1

def scaleQState {M : Nat} (k : Nat) (st : QState M) : QState M where
  amp := fun bs => (2 : Int) ^ k * st.amp bs
  hadamards := st.hadamards + 2 * k

theorem applyQGate_scale {M : Nat} (g : QGate M) (k : Nat) (st : QState M) :
    applyQGate g (scaleQState k st) = scaleQState k (applyQGate g st) := by
  cases g with
  | x t => rfl
  | cnot c t _ =>
    simp only [applyQGate, scaleQState]; congr 1; funext bs; cases bs.get c <;> rfl
  | toffoli c1 c2 t _ _ =>
    simp only [applyQGate, scaleQState]; congr 1; funext bs; cases bs.get c1 && bs.get c2 <;> rfl
  | h t =>
    simp only [applyQGate, scaleQState, QState.mk.injEq]
    refine ⟨funext fun bs => ?_, by omega⟩
    cases bs.get t <;> grind

theorem evalQGates_scale {M : Nat} (gs : List (QGate M)) (k : Nat) (st : QState M) :
    evalQGates gs (scaleQState k st) = scaleQState k (evalQGates gs st) := by
  induction gs generalizing st with
  | nil => rfl
  | cons g gs ih =>
    simp only [evalQGates, List.foldl_cons] at ih ⊢
    rw [applyQGate_scale, ih]

theorem evalQGates_append {M : Nat} (g1 g2 : List (QGate M)) (st : QState M) :
    evalQGates (g1 ++ g2) st = evalQGates g2 (evalQGates g1 st) :=
  List.foldl_append

/-- Exact 2-phase-qubit translation of a Clifford+T gate on `Fin M` into `QGate (M + 2)`
    (data wire `j` lives at `j + 2`; phase qubits are `p₁ = 0`, `p₀ = 1`). -/
def simCTGate {M : Nat} : CTGate M → List (QGate (M + 2))
  | .h j => [.h ⟨j.val + 2, by omega⟩]
  | .cnot c t h =>
    [.cnot ⟨c.val + 2, by omega⟩ ⟨t.val + 2, by omega⟩ (fun heq => h (Fin.ext (by
      have := congrArg Fin.val heq; simp at this; exact this)))]
  | .s j =>
    let p1 : Fin (M + 2) := ⟨0, by omega⟩
    let j' : Fin (M + 2) := ⟨j.val + 2, by omega⟩
    have hj1 : j' ≠ p1 := fun h => by have := congrArg Fin.val h; simp [j', p1] at this
    [.h p1, .cnot j' p1 hj1, .h p1, .cnot j' p1 hj1]
  | .t j =>
    let p1 : Fin (M + 2) := ⟨0, by omega⟩
    let p0 : Fin (M + 2) := ⟨1, by omega⟩
    let j' : Fin (M + 2) := ⟨j.val + 2, by omega⟩
    have hj0 : j' ≠ p0 := fun h => by have := congrArg Fin.val h; simp [j', p0] at this
    have hj1 : j' ≠ p1 := fun h => by have := congrArg Fin.val h; simp [j', p1] at this
    have h10 : p1 ≠ p0 := fun h => by have := congrArg Fin.val h; simp [p1, p0] at this
    have h01 : p0 ≠ p1 := h10.symm
    [.h p0, .toffoli j' p1 p0 hj0 h10, .h p0, .toffoli j' p0 p1 hj1 h01, .cnot j' p0 hj0]

def simCTGates {M : Nat} : List (CTGate M) → List (QGate (M + 2))
  | [] => []
  | g :: gs => simCTGate g ++ simCTGates gs

theorem simCTGate_length_le {M : Nat} (g : CTGate M) : (simCTGate g).length ≤ 5 := by
  cases g <;> simp [simCTGate]

theorem simCTGates_length_le {M : Nat} (gs : List (CTGate M)) :
    (simCTGates gs).length ≤ 5 * gs.length := by
  induction gs with
  | nil => simp [simCTGates]
  | cons g gs ih =>
    simp only [simCTGates, List.length_append, List.length_cons]
    have := simCTGate_length_le g
    omega

theorem simCTGates_append {M : Nat} (g1 g2 : List (CTGate M)) :
    simCTGates (g1 ++ g2) = simCTGates g1 ++ simCTGates g2 := by
  induction g1 with
  | nil => rfl
  | cons g gs ih => simp [simCTGates, ih, List.append_assoc]

private theorem bits_get_0 {M : Nat} (b1 b0 : Bool) (data : Bits M) :
    (Bits.cons b1 (Bits.cons b0 data)).get (0 : Fin (M + 2)) = b1 := rfl
private theorem bits_get_1 {M : Nat} (b1 b0 : Bool) (data : Bits M) :
    (Bits.cons b1 (Bits.cons b0 data)).get (1 : Fin (M + 2)) = b0 := rfl
private theorem bits_set_0 {M : Nat} (b1 b0 v : Bool) (data : Bits M) :
    (Bits.cons b1 (Bits.cons b0 data)).set (0 : Fin (M + 2)) v = .cons v (.cons b0 data) := rfl
private theorem bits_set_1 {M : Nat} (b1 b0 v : Bool) (data : Bits M) :
    (Bits.cons b1 (Bits.cons b0 data)).set (1 : Fin (M + 2)) v = .cons b1 (.cons v data) := rfl
private theorem bits_get_add2 {M : Nat} (b1 b0 : Bool) (data : Bits M) (j : Fin M) :
    (Bits.cons b1 (Bits.cons b0 data)).get ⟨j.val + 2, by omega⟩ = data.get j := rfl
private theorem bits_set_add2 {M : Nat} (b1 b0 v : Bool) (data : Bits M) (j : Fin M) :
    (Bits.cons b1 (Bits.cons b0 data)).set ⟨j.val + 2, by omega⟩ v = .cons b1 (.cons b0 (data.set j v)) := rfl
private theorem bits_flip_0 {M : Nat} (b1 b0 : Bool) (data : Bits M) :
    (Bits.cons b1 (Bits.cons b0 data)).flip (0 : Fin (M + 2)) = .cons (!b1) (.cons b0 data) := rfl
private theorem bits_flip_1 {M : Nat} (b1 b0 : Bool) (data : Bits M) :
    (Bits.cons b1 (Bits.cons b0 data)).flip (1 : Fin (M + 2)) = .cons b1 (.cons (!b0) data) := rfl
private theorem bits_flip_add2 {M : Nat} (b1 b0 : Bool) (data : Bits M) (j : Fin M) :
    (Bits.cons b1 (Bits.cons b0 data)).flip ⟨j.val + 2, by omega⟩ = .cons b1 (.cons b0 (data.flip j)) := rfl

theorem phaseEncode_init {M : Nat} (s : Bits M) :
    applyQGate (.h ⟨1, by omega⟩) (basisState (.cons false (.cons false s))) =
      phaseEncode (ctBasisState s) := by
  simp only [applyQGate, basisState, phaseEncode, ctBasisState]
  congr 1; funext bs
  cases bs with | cons b1 rest =>
  cases rest with | cons b0 data =>
  cases b1 <;> cases b0 <;> (by_cases h : data = s <;>
    simp [bits_get_1, bits_set_1, h, Z8.one, Z8.zero])

theorem evalQGates_simCTGate {M : Nat} (g : CTGate M) (st : CTState M) :
    ∃ k : Nat, evalQGates (simCTGate g) (phaseEncode st) =
      scaleQState k (phaseEncode (applyCTGate g st)) := by
  cases g with
  | h j =>
    refine ⟨0, ?_⟩
    simp only [simCTGate, evalQGates, List.foldl_cons, List.foldl_nil,
      applyQGate, phaseEncode, applyCTGate, scaleQState, QState.mk.injEq]
    refine ⟨funext fun bs => ?_, by simp⟩
    cases bs with | cons b1 rest =>
    cases rest with | cons b0 data =>
    cases b1 <;> cases b0 <;>
      (simp only [bits_get_add2, bits_set_add2]; cases data.get j <;> simp [Z8.add, Z8.sub] <;> omega)
  | cnot c t h =>
    refine ⟨0, ?_⟩
    simp only [simCTGate, evalQGates, List.foldl_cons, List.foldl_nil,
      applyQGate, phaseEncode, applyCTGate, scaleQState, QState.mk.injEq]
    refine ⟨funext fun bs => ?_, by simp⟩
    cases bs with | cons b1 rest =>
    cases rest with | cons b0 data =>
    cases b1 <;> cases b0 <;>
      (simp only [bits_get_add2, bits_flip_add2]; cases data.get c <;> simp)
  | s j =>
    refine ⟨1, ?_⟩
    simp only [simCTGate, evalQGates, List.foldl_cons, List.foldl_nil,
      applyQGate, phaseEncode, applyCTGate, scaleQState, QState.mk.injEq]
    refine ⟨funext fun bs => ?_, by simp⟩
    cases bs with | cons b1 rest =>
    cases rest with | cons b0 data =>
    cases b1 <;> cases b0 <;>
      (cases h : data.get j <;>
        simp [bits_get_0, bits_get_add2, bits_set_0, bits_flip_0, h, Z8.mulS] <;> omega)
  | t j =>
    refine ⟨1, ?_⟩
    simp only [simCTGate, evalQGates, List.foldl_cons, List.foldl_nil,
      applyQGate, phaseEncode, applyCTGate, scaleQState, QState.mk.injEq]
    refine ⟨funext fun bs => ?_, by simp⟩
    cases bs with | cons b1 rest =>
    cases rest with | cons b0 data =>
    cases b1 <;> cases b0 <;>
      (cases h : data.get j <;>
        simp [bits_get_0, bits_get_1, bits_get_add2, bits_set_1,
              bits_flip_0, bits_flip_1, h, Z8.mulT] <;> omega)

theorem evalQGates_simCTGates {M : Nat} (gs : List (CTGate M)) (st : CTState M) :
    ∃ k : Nat, evalQGates (simCTGates gs) (phaseEncode st) =
      scaleQState k (phaseEncode (evalCTGates gs st)) := by
  induction gs generalizing st with
  | nil =>
    refine ⟨0, ?_⟩
    simp only [simCTGates, evalQGates, evalCTGates, scaleQState, List.foldl_nil,
      Nat.mul_zero, Nat.add_zero, Int.pow_zero, Int.one_mul]
  | cons g gs ih =>
    simp only [simCTGates, evalQGates_append, evalCTGates, List.foldl_cons]
    obtain ⟨k1, hk1⟩ := evalQGates_simCTGate g st
    rw [hk1, evalQGates_scale]
    obtain ⟨k2, hk2⟩ := ih (applyCTGate g st)
    rw [hk2]
    refine ⟨k1 + k2, ?_⟩
    simp only [scaleQState, evalCTGates, QState.mk.injEq]
    refine ⟨funext fun bs => ?_, by omega⟩
    rw [Int.pow_add]; exact (Int.mul_assoc _ _ _).symm

/-- Exact algebraic identity: for ANY `CTState M`, the acceptance weight of `phaseEncode st`
    is literally `2 * (R + I)` where `(R, I) = acceptWeightCT st out`. -/
theorem acceptWeight_phaseEncode {M : Nat} (st : CTState M) (out : Fin M) :
    (acceptWeight (phaseEncode st) ⟨out.val + 2, by omega⟩ : Int) =
      2 * ((acceptWeightCT st out).r + (acceptWeightCT st out).i) := by
  unfold acceptWeight acceptWeightCT
  rw [← sumOverInt_ofNat]
  simp only [sumOverInt]
  rw [← sumOverInt_add, ← sumOverInt_add, ← sumOverInt_add, ← sumOverInt_add, ← sumOverInt_const_mul]
  apply sumOverInt_congr; intro data
  simp only [phaseEncode, Bits.get]
  cases data.get out with
  | false => simp
  | true =>
    simp only [↓reduceIte, Z8.normR, Z8.normI]
    have hsq : ∀ z : Int, ((z.natAbs ^ 2 : Nat) : Int) = z * z := by
      intro z
      have h1 : z.natAbs ^ 2 = z.natAbs * z.natAbs := Nat.pow_two _
      have h2 := Int.natAbs_mul_self' z
      rw [h1]; push_cast; omega
    rw [hsq, hsq, hsq, hsq]
    grind

theorem acceptWeight_scaleQState {M : Nat} (k : Nat) (st : QState M) (out : Fin M) :
    (acceptWeight (scaleQState k st) out : Int) =
      (2 : Int) ^ (2 * k) * (acceptWeight st out : Int) := by
  unfold acceptWeight scaleQState
  rw [← sumOverInt_ofNat, ← sumOverInt_ofNat, ← sumOverInt_const_mul]
  apply sumOverInt_congr; intro bs
  cases bs.get out with
  | false => simp
  | true =>
    simp only [↓reduceIte]
    have hsq : ∀ z : Int, ((z.natAbs ^ 2 : Nat) : Int) = z * z := by
      intro z
      have h1 : z.natAbs ^ 2 = z.natAbs * z.natAbs := Nat.pow_two _
      have h2 := Int.natAbs_mul_self' z
      rw [h1]; push_cast; omega
    rw [hsq, hsq]
    have hpow : (2 : Int) ^ (2 * k) = (2 : Int) ^ k * (2 : Int) ^ k := by
      rw [← Int.pow_add]; congr 1; omega
    rw [hpow]; grind

/-- Lifting a classical permutation `QGate` (`CNOT` or `Toffoli`) on `Fin M` to `Fin (M + 2)`
    commutes with `phaseEncode`. -/
def liftPermToPhase {M : Nat} (g : QGate M) : QGate (M + 2) :=
  match g with
  | .x t => .x ⟨t.val + 2, by omega⟩
  | .cnot c t h =>
    .cnot ⟨c.val + 2, by omega⟩ ⟨t.val + 2, by omega⟩ (fun heq => h (Fin.ext (by
      have := congrArg Fin.val heq; simp at this; exact this)))
  | .toffoli c1 c2 t h1 h2 =>
    .toffoli ⟨c1.val + 2, by omega⟩ ⟨c2.val + 2, by omega⟩ ⟨t.val + 2, by omega⟩
      (fun heq => h1 (Fin.ext (by have := congrArg Fin.val heq; simp at this; exact this)))
      (fun heq => h2 (Fin.ext (by have := congrArg Fin.val heq; simp at this; exact this)))
  | .h t => .h ⟨t.val + 2, by omega⟩

def applyQGateToCT {M : Nat} (g : QGate M) (st : CTState M) : CTState M :=
  match g with
  | .x t => { amp := fun bs => st.amp (bs.flip t), hadamards := st.hadamards }
  | .cnot c t _ => { amp := fun bs => if bs.get c then st.amp (bs.flip t) else st.amp bs, hadamards := st.hadamards }
  | .toffoli c1 c2 t _ _ =>
    { amp := fun bs => if bs.get c1 && bs.get c2 then st.amp (bs.flip t) else st.amp bs, hadamards := st.hadamards }
  | .h t => applyCTGate (.h t) st

def evalQGatesToCT {M : Nat} (gs : List (QGate M)) (st : CTState M) : CTState M :=
  gs.foldl (fun acc g => applyQGateToCT g acc) st

theorem applyQGate_liftPermToPhase {M : Nat} (g : QGate M) (st : CTState M) :
    applyQGate (liftPermToPhase g) (phaseEncode st) = phaseEncode (applyQGateToCT g st) := by
  cases g with
  | x t =>
    simp only [liftPermToPhase, applyQGate, phaseEncode, applyQGateToCT]
    congr 1; funext bs
    cases bs with | cons b1 rest =>
    cases rest with | cons b0 data =>
    cases b1 <;> cases b0 <;> rfl
  | cnot c t h =>
    simp only [liftPermToPhase, applyQGate, phaseEncode, applyQGateToCT]
    congr 1; funext bs
    cases bs with | cons b1 rest =>
    cases rest with | cons b0 data =>
    cases b1 <;> cases b0 <;> (simp only [bits_get_add2, bits_flip_add2]; cases data.get c <;> rfl)
  | toffoli c1 c2 t h1 h2 =>
    simp only [liftPermToPhase, applyQGate, phaseEncode, applyQGateToCT]
    congr 1; funext bs
    cases bs with | cons b1 rest =>
    cases rest with | cons b0 data =>
    cases b1 <;> cases b0 <;> (simp only [bits_get_add2, bits_flip_add2]; cases data.get c1 && data.get c2 <;> rfl)
  | h t =>
    simp only [liftPermToPhase, applyQGate, phaseEncode, applyQGateToCT, applyCTGate]
    congr 1; funext bs
    cases bs with | cons b1 rest =>
    cases rest with | cons b0 data =>
    cases b1 <;> cases b0 <;> (simp only [bits_get_add2, bits_set_add2]; cases data.get t <;> simp [Z8.add, Z8.sub] <;> omega)

theorem evalQGates_liftPermToPhase {M : Nat} (gs : List (QGate M)) (st : CTState M) :
    evalQGates (gs.map liftPermToPhase) (phaseEncode st) = phaseEncode (evalQGatesToCT gs st) := by
  induction gs generalizing st with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons, evalQGates, evalQGatesToCT, List.foldl_cons] at ih ⊢
    rw [applyQGate_liftPermToPhase, ih]

private theorem bits_ext {m : Nat} {a b : Bits m} (h : ∀ j : Fin m, a.get j = b.get j) : a = b := by
  induction m with
  | zero => cases a; cases b; rfl
  | succ m ih =>
    cases a with | cons a0 ar =>
    cases b with | cons b0 br =>
    congr 1
    · exact h ⟨0, Nat.zero_lt_succ m⟩
    · exact ih fun j => h j.succ

/-! ### Step B: 5-Copy Tensor Product, `Maj5` Circuit, and Semantic Correctness -/

theorem Z8.mul_add (u v w : Z8) : u.mul (v.add w) = (u.mul v).add (u.mul w) := by
  simp only [Z8.mul, Z8.add, Z8.mk.injEq]; refine ⟨by grind, by grind, by grind, by grind⟩

theorem Z8.mul_sub (u v w : Z8) : u.mul (v.sub w) = (u.mul v).sub (u.mul w) := by
  simp only [Z8.mul, Z8.sub, Z8.mk.injEq]; refine ⟨by grind, by grind, by grind, by grind⟩

theorem Z8.mul_mulS (u v : Z8) : u.mul v.mulS = (u.mul v).mulS := by
  simp only [Z8.mul, Z8.mulS, Z8.mk.injEq]; refine ⟨by grind, by grind, by grind, by grind⟩

theorem Z8.mul_mulT (u v : Z8) : u.mul v.mulT = (u.mul v).mulT := by
  simp only [Z8.mul, Z8.mulT, Z8.mk.injEq]; refine ⟨by grind, by grind, by grind, by grind⟩


theorem Z8.mul_comm (u v : Z8) : u.mul v = v.mul u := by
  simp only [Z8.mul, Z8.mk.injEq]; refine ⟨by grind, by grind, by grind, by grind⟩

theorem Z8.mul_assoc (u v w : Z8) : (u.mul v).mul w = u.mul (v.mul w) := by
  simp only [Z8.mul, Z8.mk.injEq]; refine ⟨by grind, by grind, by grind, by grind⟩

def Z8.norm (z : Z8) : ZSqrt2 := ⟨z.normR, z.normI⟩

theorem Z8.norm_mul (u v : Z8) : Z8.norm (u.mul v) = (Z8.norm u).mul (Z8.norm v) := by
  simp only [Z8.norm, Z8.mul, Z8.normR, Z8.normI, ZSqrt2.mul, ZSqrt2.mk.injEq]
  refine ⟨by grind, by grind⟩

theorem Z8.norm_one : Z8.norm Z8.one = ⟨1, 0⟩ := by
  simp [Z8.norm, Z8.one, Z8.normR, Z8.normI]

theorem Z8.norm_zero : Z8.norm Z8.zero = ZSqrt2.zero := by
  simp [Z8.norm, Z8.zero, Z8.normR, Z8.normI, ZSqrt2.zero]

/-- Extract a contiguous block of `m` bits starting at offset `off` inside `Bits M`. -/
def extractBlock {M : Nat} (off : Nat) : (m : Nat) → (off + m ≤ M) → Bits M → Bits m
  | 0, _, _ => .nil
  | m + 1, h, bs => .cons (bs.get ⟨off, by omega⟩) (extractBlock (off + 1) m (by omega) bs)

theorem extractBlock_get {M : Nat} (off m : Nat) (h : off + m ≤ M) (bs : Bits M) (j : Fin m) :
    (extractBlock off m h bs).get j = bs.get ⟨off + j.val, by omega⟩ := by
  induction m generalizing off with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      change (extractBlock (off + 1) m (by omega) bs).get j = _
      rw [ih (off + 1) (by omega) j]
      congr 1; ext; simp; omega

theorem extractBlock_set_inside {M : Nat} (off m : Nat) (h : off + m ≤ M)
    (bs : Bits M) (j : Fin m) (v : Bool) :
    extractBlock off m h (bs.set ⟨off + j.val, by omega⟩ v) =
      (extractBlock off m h bs).set j v := by
  induction m generalizing off with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    cases j using Fin.cases with
    | zero =>
      change Bits.cons ((bs.set ⟨off + 0, by omega⟩ v).get ⟨off, by omega⟩)
        (extractBlock (off + 1) m (by omega) (bs.set ⟨off + 0, by omega⟩ v)) =
        Bits.cons v (extractBlock (off + 1) m (by omega) bs)
      simp only [Nat.add_zero]
      congr 1
      · exact Bits.get_set_same bs ⟨off, by omega⟩ v
      · clear ih
        suffices ∀ (o k : Nat) (hk : o + k ≤ M) (ho : off < o),
            extractBlock o k hk (bs.set ⟨off, by omega⟩ v) = extractBlock o k hk bs from
          this (off + 1) m (by omega) (by omega)
        intro o k hk ho
        induction k generalizing o with
        | zero => rfl
        | succ k ihk =>
          simp only [extractBlock]
          congr 1
          · exact Bits.get_set_ne bs (fun heq => by
              have := congrArg Fin.val heq; simp at this; omega) v
          · exact ihk (o + 1) (by omega) (by omega)
    | succ j =>
      change Bits.cons ((bs.set ⟨off + (j.val + 1), by omega⟩ v).get ⟨off, by omega⟩)
        (extractBlock (off + 1) m (by omega) (bs.set ⟨off + (j.val + 1), by omega⟩ v)) =
        Bits.cons (bs.get ⟨off, by omega⟩) ((extractBlock (off + 1) m (by omega) bs).set j v)
      congr 1
      · exact Bits.get_set_ne bs (fun heq => by
          have := congrArg Fin.val heq; simp at this) v
      · have heq : (⟨off + (j.val + 1), by omega⟩ : Fin M) = ⟨(off + 1) + j.val, by omega⟩ := by
          ext; simp; omega
        rw [heq]
        exact ih (off + 1) (by omega) j

theorem extractBlock_set_outside {M : Nat} (off m : Nat) (h : off + m ≤ M)
    (bs : Bits M) (i : Fin M) (v : Bool) (hout : i.val < off ∨ off + m ≤ i.val) :
    extractBlock off m h (bs.set i v) = extractBlock off m h bs := by
  induction m generalizing off with
  | zero => rfl
  | succ m ih =>
    simp only [extractBlock]
    congr 1
    · exact Bits.get_set_ne bs (fun heq => by
        have := congrArg Fin.val heq; simp at this; omega) v
    · exact ih (off + 1) (by omega) (by omega)

theorem extractBlock_flip_inside {M : Nat} (off m : Nat) (h : off + m ≤ M)
    (bs : Bits M) (j : Fin m) :
    extractBlock off m h (bs.flip ⟨off + j.val, by omega⟩) =
      (extractBlock off m h bs).flip j := by
  simp only [Bits.flip]
  rw [← extractBlock_get off m h bs j]
  exact extractBlock_set_inside off m h bs j (!(extractBlock off m h bs).get j)

theorem extractBlock_flip_outside {M : Nat} (off m : Nat) (h : off + m ≤ M)
    (bs : Bits M) (i : Fin M) (hout : i.val < off ∨ off + m ≤ i.val) :
    extractBlock off m h (bs.flip i) = extractBlock off m h bs :=
  extractBlock_set_outside off m h bs i (!bs.get i) hout

/-- Shift a `CTGate m` into `CTGate M` at wire offset `off`. -/
def shiftCTGate {m M : Nat} (off : Nat) (h : off + m ≤ M) : CTGate m → CTGate M
  | .h j => .h ⟨off + j.val, by omega⟩
  | .s j => .s ⟨off + j.val, by omega⟩
  | .t j => .t ⟨off + j.val, by omega⟩
  | .cnot c t hne =>
    .cnot ⟨off + c.val, by omega⟩ ⟨off + t.val, by omega⟩ (fun heq => hne (Fin.ext (by
      have := congrArg Fin.val heq; simp at this; omega)))

def shiftCTGates {m M : Nat} (off : Nat) (h : off + m ≤ M) (gs : List (CTGate m)) : List (CTGate M) :=
  gs.map (shiftCTGate off h)

/-- One-block tensor-product lemma: a shifted Clifford+T gate acts independently on
    the `[off, off + m)` block whenever `rest` does not depend on that block. -/
theorem applyCTGate_shift_tensor {m M : Nat} (off : Nat) (h : off + m ≤ M)
    (g : CTGate m) (st : CTState M) (localSt : CTState m) (rest : Bits M → Z8)
    (hrest : ∀ bs (j : Fin m) v, rest (bs.set ⟨off + j.val, by omega⟩ v) = rest bs)
    (hamp : ∀ bs, st.amp bs = (rest bs).mul (localSt.amp (extractBlock off m h bs))) :
    (∀ bs, (applyCTGate (shiftCTGate off h g) st).amp bs =
      (rest bs).mul ((applyCTGate g localSt).amp (extractBlock off m h bs))) ∧
    (applyCTGate (shiftCTGate off h g) st).hadamards + localSt.hadamards =
      st.hadamards + (applyCTGate g localSt).hadamards := by
  have hrest_flip : ∀ bs (j : Fin m), rest (bs.flip ⟨off + j.val, by omega⟩) = rest bs :=
    fun bs j => hrest bs j _
  cases g with
  | h j =>
    refine ⟨fun bs => ?_, by simp [shiftCTGate, applyCTGate]; omega⟩
    simp only [shiftCTGate, applyCTGate]
    rw [hamp, hamp, hrest, hrest, extractBlock_set_inside, extractBlock_set_inside, extractBlock_get]
    cases bs.get ⟨off + j.val, by omega⟩
    · simp [Z8.mul_add]
    · simp [Z8.mul_sub]
  | s j =>
    refine ⟨fun bs => ?_, by simp [shiftCTGate, applyCTGate]⟩
    simp only [shiftCTGate, applyCTGate]
    rw [hamp, extractBlock_get]
    cases bs.get ⟨off + j.val, by omega⟩
    · simp
    · simp [Z8.mul_mulS]
  | t j =>
    refine ⟨fun bs => ?_, by simp [shiftCTGate, applyCTGate]⟩
    simp only [shiftCTGate, applyCTGate]
    rw [hamp, extractBlock_get]
    cases bs.get ⟨off + j.val, by omega⟩
    · simp
    · simp [Z8.mul_mulT]
  | cnot c t hne =>
    refine ⟨fun bs => ?_, by simp [shiftCTGate, applyCTGate]⟩
    simp only [shiftCTGate, applyCTGate]
    rw [extractBlock_get]
    cases bs.get ⟨off + c.val, by omega⟩
    · simp [hamp]
    · simp [hamp, hrest_flip, extractBlock_flip_inside]

theorem evalCTGates_shift_tensor {m M : Nat} (off : Nat) (h : off + m ≤ M)
    (gs : List (CTGate m)) (st : CTState M) (localSt : CTState m) (rest : Bits M → Z8)
    (hrest : ∀ bs (j : Fin m) v, rest (bs.set ⟨off + j.val, by omega⟩ v) = rest bs)
    (hamp : ∀ bs, st.amp bs = (rest bs).mul (localSt.amp (extractBlock off m h bs))) :
    (∀ bs, (evalCTGates (shiftCTGates off h gs) st).amp bs =
      (rest bs).mul ((evalCTGates gs localSt).amp (extractBlock off m h bs))) ∧
    (evalCTGates (shiftCTGates off h gs) st).hadamards + localSt.hadamards =
      st.hadamards + (evalCTGates gs localSt).hadamards := by
  induction gs generalizing st localSt with
  | nil =>
    exact ⟨hamp, by simp [shiftCTGates, evalCTGates]⟩
  | cons g gs ih =>
    simp only [shiftCTGates, List.map_cons, evalCTGates, List.foldl_cons]
    have ⟨hamp1, hh1⟩ := applyCTGate_shift_tensor off h g st localSt rest hrest hamp
    have ⟨hamp2, hh2⟩ := ih (applyCTGate (shiftCTGate off h g) st) (applyCTGate g localSt) hamp1
    simp only [evalCTGates, shiftCTGates] at hh2
    exact ⟨hamp2, by omega⟩

/-! #### Fan-Out Circuit (copying input `x` from Copy 4 to Copies 0..3) -/

/-- Fan-out CNOTs inside `Fin M` (before lifting by `+2`): copies Copy 4's input bits
    (at `5 + 4 * m + a + i`) to Copy `r`'s input bits (at `5 + r * m + a + i`) for `r = 0..3`. -/
def fanOutCopy (a n : Nat) (r : Nat) (hr : r < 4) :
    (i : Nat) → (i ≤ n) → List (QGate (n + (4 * n + 5 * a + 5)))
  | 0, _ => []
  | i + 1, hi =>
    let m := n + a
    let src : Fin (n + (4 * n + 5 * a + 5)) := ⟨5 + 4 * m + a + i, by omega⟩
    let dst : Fin (n + (4 * n + 5 * a + 5)) := ⟨5 + r * m + a + i, by
      have : r * m ≤ 3 * m := Nat.mul_le_mul_right m (by omega); omega⟩
    have hne : src ≠ dst := fun h => by
      have := congrArg Fin.val h; simp [src, dst, m] at this
      have : r * (n + a) ≤ 3 * (n + a) := Nat.mul_le_mul_right (n + a) (by omega); omega
    fanOutCopy a n r hr i (by omega) ++ [.cnot src dst hne]

def fanOutAll (a n : Nat) : List (QGate (n + (4 * n + 5 * a + 5))) :=
  fanOutCopy a n 0 (by omega) n (Nat.le_refl n) ++
  fanOutCopy a n 1 (by omega) n (Nat.le_refl n) ++
  fanOutCopy a n 2 (by omega) n (Nat.le_refl n) ++
  fanOutCopy a n 3 (by omega) n (Nat.le_refl n)

theorem fanOutCopy_length (a n r : Nat) (hr : r < 4) (i : Nat) (hi : i ≤ n) :
    (fanOutCopy a n r hr i hi).length = i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [fanOutCopy, ih]

theorem fanOutAll_length (a n : Nat) : (fanOutAll a n).length = 4 * n := by
  simp [fanOutAll, fanOutCopy_length]; omega

/-- Classical action of a `CNOT` on a basis state `basisState s`. -/
theorem applyQGate_cnot_basis {M : Nat} (c t : Fin M) (h : c ≠ t) (s : Bits M) :
    applyQGate (.cnot c t h) (basisState s) =
      basisState (if s.get c then s.flip t else s) := by
  simp only [applyQGate, basisState]
  congr 1; funext bs
  cases hc : bs.get c with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hs : s.get c with
    | false => simp
    | true =>
      simp only [↓reduceIte]
      have hne1 : bs ≠ s := fun heq => by rw [heq, hs] at hc; exact Bool.noConfusion hc
      have hne2 : bs ≠ s.flip t := fun heq => by
        have := congrArg (fun b => b.get c) heq
        rw [hc, Bits.flip, Bits.get_set_ne s h.symm _, hs] at this
        exact Bool.noConfusion this
      simp [hne1, hne2]
  | true =>
    simp only [↓reduceIte]
    cases hs : s.get c with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hne1 : bs.flip t ≠ s := fun heq => by
        have := congrArg (fun b => b.get c) heq
        rw [Bits.flip, Bits.get_set_ne bs h.symm _, hc, hs] at this
        exact Bool.noConfusion this
      have hne2 : bs ≠ s := fun heq => by rw [heq, hs] at hc; exact Bool.noConfusion hc
      simp [hne1, hne2]
    | true =>
      simp only [↓reduceIte]
      have hiff : bs.flip t = s ↔ bs = s.flip t := by
        constructor
        · intro heq; rw [← heq, Bits.flip_flip]
        · intro heq; rw [heq, Bits.flip_flip]
      by_cases hb : bs = s.flip t
      · simp [hb, Bits.flip_flip]
      · simp [hb, mt hiff.mp hb]

/-- The target 5-copy basis state after fan-out: wires 0..4 are `false`, and every copy `r ∈ 0..4`
    holds `x.padZeros a`. -/
private def fiveCopyInitBitsGo {n : Nat} (a : Nat) (x : Bits n) :
    (k : Nat) → (hk : k ≤ n + (4 * n + 5 * a + 5)) → Bits k
  | 0, _ => .nil
  | k + 1, hk =>
    let idx := (n + (4 * n + 5 * a + 5)) - (k + 1)
    let bit :=
      if idx < 5 then false
      else
        let rel := idx - 5
        let pos := rel % (n + a)
        if hm : pos < n + a then (x.padZeros a).get ⟨pos, hm⟩ else false
    .cons bit (fiveCopyInitBitsGo a x k (by omega))

def fiveCopyInitBits {n : Nat} (a : Nat) (x : Bits n) : Bits (n + (4 * n + 5 * a + 5)) :=
  fiveCopyInitBitsGo a x (n + (4 * n + 5 * a + 5)) (Nat.le_refl _)

theorem fiveCopyInitBits_get_aux {n : Nat} (a : Nat) (x : Bits n)
    (k : Nat) (hk : k ≤ n + (4 * n + 5 * a + 5)) (j : Fin k) :
    (fiveCopyInitBitsGo a x k hk).get j =
      let idx := (n + (4 * n + 5 * a + 5)) - k + j.val
      if idx < 5 then false
      else
        let m := n + a
        let pos := (idx - 5) % m
        if hm : pos < m then (x.padZeros a).get ⟨pos, hm⟩ else false := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    cases j using Fin.cases with
    | zero =>
      change (if n + (4 * n + 5 * a + 5) - (k + 1) < 5 then false
        else let rel := n + (4 * n + 5 * a + 5) - (k + 1) - 5; let pos := rel % (n + a)
             if hm : pos < n + a then (x.padZeros a).get ⟨pos, hm⟩ else false) = _
      simp only [Fin.val_zero, Nat.add_zero]; rfl
    | succ j =>
      change (fiveCopyInitBitsGo a x k (by omega)).get j = _
      rw [ih (by omega) j]
      have : n + (4 * n + 5 * a + 5) - k + j.val = n + (4 * n + 5 * a + 5) - (k + 1) + (j.val + 1) := by omega
      simp [this]

theorem fiveCopyInitBits_get {n : Nat} (a : Nat) (x : Bits n)
    (j : Fin (n + (4 * n + 5 * a + 5))) :
    (fiveCopyInitBits a x).get j =
      if j.val < 5 then false
      else
        let m := n + a
        let pos := (j.val - 5) % m
        if hm : pos < m then (x.padZeros a).get ⟨pos, hm⟩ else false := by
  unfold fiveCopyInitBits
  rw [fiveCopyInitBits_get_aux]
  simp

theorem fiveCopyInitBits_extractBlock {n : Nat} (a : Nat) (x : Bits n) (r : Nat) (hr : r < 5) :
    extractBlock (5 + r * (n + a)) (n + a) (by
      have : r * (n + a) ≤ 4 * (n + a) := Nat.mul_le_mul_right (n + a) (by omega); omega)
      (fiveCopyInitBits a x) = x.padZeros a := by
  apply bits_ext; intro j
  rw [extractBlock_get, fiveCopyInitBits_get]
  have h1 : ¬ (5 + r * (n + a) + j.val < 5) := by omega
  have h2 : (5 + r * (n + a) + j.val - 5) % (n + a) = j.val := by
    have : 5 + r * (n + a) + j.val - 5 = j.val + r * (n + a) := by omega
    rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
  simp [h1, h2, j.isLt]

theorem padZeros_get_lt {n : Nat} (k : Nat) (x : Bits n) (j : Fin (n + k)) (hj : j.val < k) :
    (x.padZeros k).get j = false := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases j using Fin.cases with
    | zero => rfl
    | succ j => exact ih j (by simp at hj; omega)

theorem padZeros_get_ge {n : Nat} (k : Nat) (x : Bits n) (j : Fin (n + k)) (hj : k ≤ j.val) :
    (x.padZeros k).get j = x.get ⟨j.val - k, by omega⟩ := by
  induction k with
  | zero =>
    have : (⟨j.val - 0, by omega⟩ : Fin n) = j := by ext; simp
    rw [this]; rfl
  | succ k ih =>
    cases j using Fin.cases with
    | zero => simp at hj
    | succ j =>
      change (x.padZeros k).get j = _
      rw [ih j (by simp at hj; omega)]
      congr 1; ext; simp

/-- Helper: classical action of `fanOutCopy` on a basis state. -/
private def fanOutBitsGo {n : Nat} (a : Nat) (x : Bits n) (r i : Nat) :
    (k : Nat) → (hk : k ≤ n + (4 * n + 5 * a + 5)) → Bits k
  | 0, _ => .nil
  | k + 1, hk =>
    let idx := (n + (4 * n + 5 * a + 5)) - (k + 1)
    let m := n + a
    let bit :=
      if h4 : 5 + 4 * m + a ≤ idx then
        x.get ⟨idx - (5 + 4 * m + a), by omega⟩
      else if idx < 5 then false
      else
        let rel := idx - 5
        let copy := rel / m
        let pos := rel % m
        if copy < r ∧ a ≤ pos then
          if hpos : pos - a < n then x.get ⟨pos - a, hpos⟩ else false
        else if copy = r ∧ a ≤ pos ∧ pos - a < i then
          if hpos : pos - a < n then x.get ⟨pos - a, hpos⟩ else false
        else false
    .cons bit (fanOutBitsGo a x r i k (by omega))

private def fanOutBits {n : Nat} (a : Nat) (x : Bits n) (r i : Nat) :
    Bits (n + (4 * n + 5 * a + 5)) :=
  fanOutBitsGo a x r i (n + (4 * n + 5 * a + 5)) (Nat.le_refl _)

private theorem fanOutBits_get_aux {n : Nat} (a : Nat) (x : Bits n) (r i : Nat)
    (k : Nat) (hk : k ≤ n + (4 * n + 5 * a + 5)) (j : Fin k) :
    (fanOutBitsGo a x r i k hk).get j =
      let idx := (n + (4 * n + 5 * a + 5)) - k + j.val
      let m := n + a
      if h4 : 5 + 4 * m + a ≤ idx then
        x.get ⟨idx - (5 + 4 * m + a), by omega⟩
      else if idx < 5 then false
      else
        let rel := idx - 5
        let copy := rel / m
        let pos := rel % m
        if copy < r ∧ a ≤ pos then
          if hpos : pos - a < n then x.get ⟨pos - a, hpos⟩ else false
        else if copy = r ∧ a ≤ pos ∧ pos - a < i then
          if hpos : pos - a < n then x.get ⟨pos - a, hpos⟩ else false
        else false := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    cases j using Fin.cases with
    | zero =>
      change (let idx := n + (4 * n + 5 * a + 5) - (k + 1);
        if h4 : 5 + 4 * (n + a) + a ≤ idx then x.get ⟨idx - (5 + 4 * (n + a) + a), by omega⟩
        else if idx < 5 then false
        else let rel := idx - 5; let copy := rel / (n + a); let pos := rel % (n + a)
          if copy < r ∧ a ≤ pos then (if hpos : pos - a < n then x.get ⟨pos - a, hpos⟩ else false)
          else if copy = r ∧ a ≤ pos ∧ pos - a < i then (if hpos : pos - a < n then x.get ⟨pos - a, hpos⟩ else false)
          else false) = _
      simp only [Fin.val_zero, Nat.add_zero]; rfl
    | succ j =>
      change (fanOutBitsGo a x r i k (by omega)).get j = _
      rw [ih (by omega) j]
      have : n + (4 * n + 5 * a + 5) - k + j.val = n + (4 * n + 5 * a + 5) - (k + 1) + (j.val + 1) := by omega
      simp [this]

private theorem fanOutBits_get {n : Nat} (a : Nat) (x : Bits n) (r i : Nat)
    (j : Fin (n + (4 * n + 5 * a + 5))) :
    (fanOutBits a x r i).get j =
      let m := n + a
      if h4 : 5 + 4 * m + a ≤ j.val then
        x.get ⟨j.val - (5 + 4 * m + a), by omega⟩
      else if j.val < 5 then false
      else
        let rel := j.val - 5
        let copy := rel / m
        let pos := rel % m
        if copy < r ∧ a ≤ pos then
          if hpos : pos - a < n then x.get ⟨pos - a, hpos⟩ else false
        else if copy = r ∧ a ≤ pos ∧ pos - a < i then
          if hpos : pos - a < n then x.get ⟨pos - a, hpos⟩ else false
        else false := by
  unfold fanOutBits
  rw [fanOutBits_get_aux]
  simp

private theorem fanOutBits_zero {n : Nat} (a : Nat) (x : Bits n) :
    fanOutBits a x 0 0 = x.padZeros (4 * n + 5 * a + 5) := by
  apply bits_ext; intro j
  rw [fanOutBits_get]
  by_cases h4 : 5 + 4 * (n + a) + a ≤ j.val
  · simp only [h4, ↓reduceDIte]; rw [padZeros_get_ge _ x j (by omega)]
    congr 1; ext; simp; omega
  · simp only [h4, ↓reduceDIte]; rw [padZeros_get_lt _ x j (by omega)]
    split <;> simp

private theorem fanOutBits_next_copy {n : Nat} (a : Nat) (x : Bits n) (r : Nat) :
    fanOutBits a x r n = fanOutBits a x (r + 1) 0 := by
  apply bits_ext; intro j
  rw [fanOutBits_get, fanOutBits_get]
  by_cases h4 : 5 + 4 * (n + a) + a ≤ j.val
  · simp [h4]
  · simp only [h4, ↓reduceDIte]
    by_cases h5 : j.val < 5
    · simp [h5]
    · simp only [h5, ↓reduceIte]
      have hmod : (j.val - 5) % (n + a) < n + a := by
        by_cases hm : n + a = 0
        · omega
        · exact Nat.mod_lt _ (by omega)
      by_cases ha : a ≤ (j.val - 5) % (n + a)
      · have hlt : (j.val - 5) % (n + a) - a < n := by omega
        by_cases hcr : (j.val - 5) / (n + a) < r
        · have hcr' : (j.val - 5) / (n + a) < r + 1 := by omega
          simp [ha, hcr, hcr']
        · by_cases heq : (j.val - 5) / (n + a) = r
          · have hcr' : (j.val - 5) / (n + a) < r + 1 := by omega
            simp [ha, hlt, heq]
          · have hcr' : ¬ ((j.val - 5) / (n + a) < r + 1) := by omega
            simp [ha, hcr, heq, hcr']
      · simp [ha]

private theorem fanOutBits_done {n : Nat} (a : Nat) (x : Bits n) :
    fanOutBits a x 4 0 = fiveCopyInitBits a x := by
  apply bits_ext; intro j
  rw [fanOutBits_get, fiveCopyInitBits_get]
  by_cases h5 : j.val < 5
  · have h4 : ¬ (5 + 4 * (n + a) + a ≤ j.val) := by omega
    simp [h4, h5]
  · simp only [h5, ↓reduceIte]
    have hm_pos : 0 < n + a := by omega
    have hmod_lt : (j.val - 5) % (n + a) < n + a := Nat.mod_lt _ hm_pos
    simp only [hmod_lt, ↓reduceDIte]
    by_cases h4 : 5 + 4 * (n + a) + a ≤ j.val
    · simp only [h4, ↓reduceDIte]
      have hpos : (j.val - 5) % (n + a) = j.val - (5 + 4 * (n + a)) := by
        have hrel : j.val - 5 = (j.val - (5 + 4 * (n + a))) + 4 * (n + a) := by omega
        rw [hrel, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [padZeros_get_ge a x _ (by simp [hpos]; omega)]
      congr 1; ext; simp [hpos]; omega
    · simp only [h4, ↓reduceDIte]
      by_cases hcopy : (j.val - 5) / (n + a) < 4
      · by_cases ha : a ≤ (j.val - 5) % (n + a)
        · have hlt : (j.val - 5) % (n + a) - a < n := by omega
          simp only [hcopy, ha, and_self, ↓reduceIte, hlt, ↓reduceDIte]
          rw [padZeros_get_ge a x _ (by simp; omega)]
        · simp only [hcopy, ha, and_false, ↓reduceIte, false_and]
          rw [padZeros_get_lt a x _ (by simp; omega)]
      · have hcopy4 : (j.val - 5) / (n + a) = 4 := by
          have hlt5 : (j.val - 5) / (n + a) < 5 := Nat.div_lt_of_lt_mul (by omega)
          omega
        have hpos_lt : (j.val - 5) % (n + a) < a := by
          have hdm := Nat.div_add_mod (j.val - 5) (n + a)
          rw [hcopy4] at hdm; omega
        rw [padZeros_get_lt a x _ (by simp; omega)]
        simp [hcopy]

private theorem evalQGates_fanOutCopy {n : Nat} (a : Nat) (x : Bits n)
    (r : Nat) (hr : r < 4) (i : Nat) (hi : i ≤ n) :
    evalQGates ((fanOutCopy a n r hr i hi).map liftPermToPhase)
      (basisState (.cons false (.cons false (fanOutBits a x r 0)))) =
    basisState (.cons false (.cons false (fanOutBits a x r i))) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [fanOutCopy, List.map_append, List.map_cons, List.map_nil, evalQGates_append]
    rw [ih (by omega)]
    simp only [evalQGates, List.foldl_cons, List.foldl_nil]
    dsimp only [liftPermToPhase]
    rw [applyQGate_cnot_basis]
    congr 1
    change (if (fanOutBits a x r i).get ⟨5 + 4 * (n + a) + a + i, _⟩ = true then
      Bits.cons false (Bits.cons false ((fanOutBits a x r i).flip ⟨5 + r * (n + a) + a + i, _⟩))
      else Bits.cons false (Bits.cons false (fanOutBits a x r i))) = _
    have hsrc : (fanOutBits a x r i).get ⟨5 + 4 * (n + a) + a + i, by omega⟩ = x.get ⟨i, hi⟩ := by
      rw [fanOutBits_get]
      have h4 : 5 + 4 * (n + a) + a ≤ 5 + 4 * (n + a) + a + i := by omega
      simp only [h4, ↓reduceDIte]
      congr 1; ext; simp
    rw [hsrc]
    cases hx : x.get ⟨i, hi⟩ with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      congr 2; apply bits_ext; intro j
      rw [fanOutBits_get, fanOutBits_get]
      by_cases h4 : 5 + 4 * (n + a) + a ≤ j.val
      · simp [h4]
      · simp only [h4, ↓reduceDIte]
        by_cases h5 : j.val < 5
        · simp [h5]
        · simp only [h5, ↓reduceIte]
          by_cases h1 : (j.val - 5) / (n + a) < r ∧ a ≤ (j.val - 5) % (n + a)
          · simp [h1]
          · simp only [h1, ↓reduceIte]
            by_cases h2 : (j.val - 5) / (n + a) = r ∧ a ≤ (j.val - 5) % (n + a)
            · by_cases hpos : (j.val - 5) % (n + a) - a = i
              · simp [h2, hpos, hx]
              · have hiff : ((j.val - 5) % (n + a) - a < i) ↔ ((j.val - 5) % (n + a) - a < i + 1) := by omega
                simp [h2, hiff]
            · by_cases heq : (j.val - 5) / (n + a) = r
              · have hna : ¬ (a ≤ (j.val - 5) % (n + a)) := fun ha => h2 ⟨heq, ha⟩
                simp [heq, hna]
              · simp [heq]
    | true =>
      simp only [↓reduceIte]
      congr 2; apply bits_ext; intro j
      by_cases hjeq : j = ⟨5 + r * (n + a) + a + i, by
        have : r * (n + a) ≤ 3 * (n + a) := Nat.mul_le_mul_right (n + a) (by omega); omega⟩
      · subst hjeq
        simp only [Bits.flip, Bits.get_set_same]
        rw [fanOutBits_get, fanOutBits_get]
        have hrm : r * (n + a) ≤ 3 * (n + a) := Nat.mul_le_mul_right (n + a) (by omega)
        have h4 : ¬ (5 + 4 * (n + a) + a ≤ 5 + r * (n + a) + a + i) := by omega
        have h5 : ¬ (5 + r * (n + a) + a + i < 5) := by omega
        have hdiv : (5 + r * (n + a) + a + i - 5) / (n + a) = r := by
          have : 5 + r * (n + a) + a + i - 5 = (a + i) + r * (n + a) := by omega
          rw [this, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
        have hmod : (5 + r * (n + a) + a + i - 5) % (n + a) = a + i := by
          have : 5 + r * (n + a) + a + i - 5 = (a + i) + r * (n + a) := by omega
          rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        have hlt_i : ¬ (i < i) := Nat.lt_irrefl i
        have hlt_i1 : i < i + 1 := Nat.lt_succ_self i
        simp [h4, h5, hdiv, hmod, hlt_i, hlt_i1, hx]; exact hi
      · simp only [Bits.flip]
        rw [Bits.get_set_ne _ (Ne.symm hjeq) _, fanOutBits_get, fanOutBits_get]
        by_cases h4 : 5 + 4 * (n + a) + a ≤ j.val
        · simp [h4]
        · simp only [h4, ↓reduceDIte]
          by_cases h5 : j.val < 5
          · simp [h5]
          · simp only [h5, ↓reduceIte]
            by_cases h1 : (j.val - 5) / (n + a) < r ∧ a ≤ (j.val - 5) % (n + a)
            · simp [h1]
            · simp only [h1, ↓reduceIte]
              by_cases h2 : (j.val - 5) / (n + a) = r ∧ a ≤ (j.val - 5) % (n + a)
              · have hne_pos : (j.val - 5) % (n + a) - a ≠ i := by
                  intro heq
                  apply hjeq; ext
                  have hdm := Nat.div_add_mod (j.val - 5) (n + a)
                  rw [h2.1, Nat.mul_comm] at hdm; simp; omega
                have hiff : ((j.val - 5) % (n + a) - a < i) ↔ ((j.val - 5) % (n + a) - a < i + 1) := by omega
                simp [h2, hiff]
              · by_cases heq : (j.val - 5) / (n + a) = r
                · have hna : ¬ (a ≤ (j.val - 5) % (n + a)) := fun ha => h2 ⟨heq, ha⟩
                  simp [heq, hna]
                · simp [heq]

theorem evalQGates_fanOutAll {n : Nat} (a : Nat) (x : Bits n) :
    evalQGates ((fanOutAll a n).map liftPermToPhase)
      (basisState (.cons false (.cons false (x.padZeros (4 * n + 5 * a + 5))))) =
    basisState (.cons false (.cons false (fiveCopyInitBits a x))) := by
  simp only [fanOutAll, List.map_append, evalQGates_append]
  rw [← fanOutBits_zero a x,
      evalQGates_fanOutCopy a x 0 (by omega) n (Nat.le_refl n),
      fanOutBits_next_copy,
      evalQGates_fanOutCopy a x 1 (by omega) n (Nat.le_refl n),
      fanOutBits_next_copy,
      evalQGates_fanOutCopy a x 2 (by omega) n (Nat.le_refl n),
      fanOutBits_next_copy,
      evalQGates_fanOutCopy a x 3 (by omega) n (Nat.le_refl n),
      fanOutBits_next_copy,
      fanOutBits_done]

/-! #### `Maj5` 20-Gate Reversible Circuit and 5-Copy Majority Weight Theorem -/

/-- Exact 5-bit majority predicate (`≥ 3` of 5 bits are `true`). -/
def maj5Bool (b0 b1 b2 b3 b4 : Bool) : Bool :=
  (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) +
  (if b3 then 1 else 0) + (if b4 then 1 else 0) ≥ 3

/-- 5-gate reversible counter increment `(s0, s1, s2) += b` using scratch wire `t`. -/
def incCounterGates {M : Nat} (hM : 5 ≤ M) (b : Fin M) (hb : 5 ≤ b.val) : List (QGate M) :=
  let s0 : Fin M := ⟨0, by omega⟩
  let s1 : Fin M := ⟨1, by omega⟩
  let s2 : Fin M := ⟨2, by omega⟩
  let t  : Fin M := ⟨3, by omega⟩
  have hbs0 : b ≠ s0 := fun h => by have := congrArg Fin.val h; simp [s0] at this; omega
  have hbs1 : b ≠ s1 := fun h => by have := congrArg Fin.val h; simp [s1] at this; omega
  have hbt  : b ≠ t  := fun h => by have := congrArg Fin.val h; simp [t]  at this; omega
  have hs0t : s0 ≠ t := fun h => by have := congrArg Fin.val h; simp [s0, t] at this
  have hts2 : t ≠ s2 := fun h => by have := congrArg Fin.val h; simp [t, s2] at this
  have hs1s2 : s1 ≠ s2 := fun h => by have := congrArg Fin.val h; simp [s1, s2] at this
  have hs0s1 : s0 ≠ s1 := fun h => by have := congrArg Fin.val h; simp [s0, s1] at this
  [ .toffoli b s0 t hbt hs0t,
    .toffoli t s1 s2 hts2 hs1s2,
    .toffoli b s0 t hbt hs0t,
    .toffoli b s0 s1 hbs1 hs0s1,
    .cnot b s0 hbs0 ]

/-- 20-gate reversible `Maj5` circuit on `Fin M` (`s0=0, s1=1, s2=2, t=3, out'=4`)
    reading copy outputs `o0..o4 ≥ 5`. -/
def maj5Gates {M : Nat} (hM : 5 ≤ M) (o0 o1 o2 o3 o4 : Fin M)
    (h0 : 5 ≤ o0.val) (h1 : 5 ≤ o1.val) (h2 : 5 ≤ o2.val) (h3 : 5 ≤ o3.val) (h4 : 5 ≤ o4.val) :
    List (QGate M) :=
  let s0 : Fin M := ⟨0, by omega⟩
  let s1 : Fin M := ⟨1, by omega⟩
  let s2 : Fin M := ⟨2, by omega⟩
  let out' : Fin M := ⟨4, by omega⟩
  have ho0s0 : o0 ≠ s0 := fun h => by have := congrArg Fin.val h; simp [s0] at this; omega
  have ho1s0 : o1 ≠ s0 := fun h => by have := congrArg Fin.val h; simp [s0] at this; omega
  have ho1s1 : o1 ≠ s1 := fun h => by have := congrArg Fin.val h; simp [s1] at this; omega
  have hs0s1 : s0 ≠ s1 := fun h => by have := congrArg Fin.val h; simp [s0, s1] at this
  have hs2o  : s2 ≠ out' := fun h => by have := congrArg Fin.val h; simp [s2, out'] at this
  have hs0o  : s0 ≠ out' := fun h => by have := congrArg Fin.val h; simp [s0, out'] at this
  have hs1o  : s1 ≠ out' := fun h => by have := congrArg Fin.val h; simp [s1, out'] at this
  [ .cnot o0 s0 ho0s0,
    .toffoli o1 s0 s1 ho1s1 hs0s1,
    .cnot o1 s0 ho1s0 ] ++
  incCounterGates hM o2 h2 ++
  incCounterGates hM o3 h3 ++
  incCounterGates hM o4 h4 ++
  [ .cnot s2 out' hs2o,
    .toffoli s0 s1 out' hs0o hs1o ]

theorem maj5Gates_length {M : Nat} (hM : 5 ≤ M) (o0 o1 o2 o3 o4 : Fin M)
    (h0 : 5 ≤ o0.val) (h1 : 5 ≤ o1.val) (h2 : 5 ≤ o2.val) (h3 : 5 ≤ o3.val) (h4 : 5 ≤ o4.val) :
    (maj5Gates hM o0 o1 o2 o3 o4 h0 h1 h2 h3 h4).length = 20 := rfl

/-- Pure 5-bit inverse permutation induced by `maj5Gates` on `(s0, s1, s2, t, out')`. -/
def incCounterInv (b : Bool) (p : Bool × Bool × Bool × Bool × Bool) :
    Bool × Bool × Bool × Bool × Bool :=
  let (s0, s1, s2, t, out') := p
  -- Reverse of: Toff(b,s0,t); Toff(t,s1,s2); Toff(b,s0,t); Toff(b,s0,s1); CNOT(b,s0)
  let s0 := if b then !s0 else s0
  let s1 := if b && s0 then !s1 else s1
  let t  := if b && s0 then !t else t
  let s2 := if t && s1 then !s2 else s2
  let t  := if b && s0 then !t else t
  (s0, s1, s2, t, out')

def maj5Inv (b0 b1 b2 b3 b4 : Bool) (p : Bool × Bool × Bool × Bool × Bool) :
    Bool × Bool × Bool × Bool × Bool :=
  let (s0, s1, s2, t, out') := p
  let out' := if s0 && s1 then !out' else out'
  let out' := if s2 then !out' else out'
  let p := incCounterInv b4 (s0, s1, s2, t, out')
  let p := incCounterInv b3 p
  let p := incCounterInv b2 p
  let (s0, s1, s2, t, out') := p
  let s0 := if b1 then !s0 else s0
  let s1 := if b1 && s0 then !s1 else s1
  let s0 := if b0 then !s0 else s0
  (s0, s1, s2, t, out')

private def head5 {K : Nat} (p : Bool × Bool × Bool × Bool × Bool) (tail : Bits K) : Bits (K + 5) :=
  .cons p.1 (.cons p.2.1 (.cons p.2.2.1 (.cons p.2.2.2.1 (.cons p.2.2.2.2 tail))))

private theorem head5_get_ge5 {K : Nat} (p : Bool × Bool × Bool × Bool × Bool) (tail : Bits K)
    (i : Fin (K + 5)) (hi : 5 ≤ i.val) :
    (head5 p tail).get i = tail.get ⟨i.val - 5, by omega⟩ := by
  rcases i with ⟨val, hlt⟩
  simp only at hi
  have h5 : ∃ d, val = d + 5 := ⟨val - 5, by omega⟩
  rcases h5 with ⟨d, rfl⟩
  have hsub : d + 5 - 5 = d := by omega
  simp only [hsub]; rfl

private theorem evalQGatesToCT_append {M : Nat} (g1 g2 : List (QGate M)) (st : CTState M) :
    evalQGatesToCT (g1 ++ g2) st = evalQGatesToCT g2 (evalQGatesToCT g1 st) :=
  List.foldl_append

private theorem head5_cnot_ext_0 {K : Nat} (o : Fin (K + 5)) (ho : 5 ≤ o.val) (h : o ≠ ⟨0, by omega⟩)
    (st : CTState (K + 5)) (a b c d e : Bool) (tail : Bits K) :
    (applyQGateToCT (.cnot o ⟨0, by omega⟩ h) st).amp (head5 (a, b, c, d, e) tail) =
      st.amp (head5 (if tail.get ⟨o.val - 5, by omega⟩ then !a else a, b, c, d, e) tail) := by
  simp only [applyQGateToCT, head5_get_ge5 _ tail o ho]
  cases tail.get ⟨o.val - 5, by omega⟩ <;> rfl

private theorem head5_toff_ext_0_1 {K : Nat} (o : Fin (K + 5)) (ho : 5 ≤ o.val)
    (h1 : o ≠ ⟨1, by omega⟩) (h2 : (⟨0, by omega⟩ : Fin (K + 5)) ≠ ⟨1, by omega⟩)
    (st : CTState (K + 5)) (a b c d e : Bool) (tail : Bits K) :
    (applyQGateToCT (.toffoli o ⟨0, by omega⟩ ⟨1, by omega⟩ h1 h2) st).amp (head5 (a, b, c, d, e) tail) =
      st.amp (head5 (a, if tail.get ⟨o.val - 5, by omega⟩ && a then !b else b, c, d, e) tail) := by
  simp only [applyQGateToCT, head5_get_ge5 _ tail o ho]
  change (if (tail.get ⟨o.val - 5, by omega⟩ && a) = true then _ else _) = _
  cases tail.get ⟨o.val - 5, by omega⟩ && a <;> rfl

private theorem head5_toff_ext_0_3 {K : Nat} (o : Fin (K + 5)) (ho : 5 ≤ o.val)
    (h1 : o ≠ ⟨3, by omega⟩) (h2 : (⟨0, by omega⟩ : Fin (K + 5)) ≠ ⟨3, by omega⟩)
    (st : CTState (K + 5)) (a b c d e : Bool) (tail : Bits K) :
    (applyQGateToCT (.toffoli o ⟨0, by omega⟩ ⟨3, by omega⟩ h1 h2) st).amp (head5 (a, b, c, d, e) tail) =
      st.amp (head5 (a, b, c, if tail.get ⟨o.val - 5, by omega⟩ && a then !d else d, e) tail) := by
  simp only [applyQGateToCT, head5_get_ge5 _ tail o ho]
  change (if (tail.get ⟨o.val - 5, by omega⟩ && a) = true then _ else _) = _
  cases tail.get ⟨o.val - 5, by omega⟩ && a <;> rfl

private theorem head5_toff_3_1_2 {K : Nat}
    (h1 : (⟨3, by omega⟩ : Fin (K + 5)) ≠ ⟨2, by omega⟩) (h2 : (⟨1, by omega⟩ : Fin (K + 5)) ≠ ⟨2, by omega⟩)
    (st : CTState (K + 5)) (a b c d e : Bool) (tail : Bits K) :
    (applyQGateToCT (.toffoli ⟨3, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ h1 h2) st).amp (head5 (a, b, c, d, e) tail) =
      st.amp (head5 (a, b, if d && b then !c else c, d, e) tail) := by
  simp only [applyQGateToCT]
  change (if (d && b) = true then _ else _) = _
  cases d && b <;> rfl

private theorem head5_cnot_2_4 {K : Nat} (h : (⟨2, by omega⟩ : Fin (K + 5)) ≠ ⟨4, by omega⟩)
    (st : CTState (K + 5)) (a b c d e : Bool) (tail : Bits K) :
    (applyQGateToCT (.cnot ⟨2, by omega⟩ ⟨4, by omega⟩ h) st).amp (head5 (a, b, c, d, e) tail) =
      st.amp (head5 (a, b, c, d, if c then !e else e) tail) := by
  simp only [applyQGateToCT]
  change (if c = true then _ else _) = _
  cases c <;> rfl

private theorem head5_toff_0_1_4 {K : Nat}
    (h1 : (⟨0, by omega⟩ : Fin (K + 5)) ≠ ⟨4, by omega⟩) (h2 : (⟨1, by omega⟩ : Fin (K + 5)) ≠ ⟨4, by omega⟩)
    (st : CTState (K + 5)) (a b c d e : Bool) (tail : Bits K) :
    (applyQGateToCT (.toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨4, by omega⟩ h1 h2) st).amp (head5 (a, b, c, d, e) tail) =
      st.amp (head5 (a, b, c, d, if a && b then !e else e) tail) := by
  simp only [applyQGateToCT]
  change (if (a && b) = true then _ else _) = _
  cases a && b <;> rfl

private theorem evalQGatesToCT_incCounter {K : Nat} (o : Fin (K + 5)) (ho : 5 ≤ o.val)
    (st : CTState (K + 5)) (p : Bool × Bool × Bool × Bool × Bool) (tail : Bits K) :
    (evalQGatesToCT (incCounterGates (by omega) o ho) st).amp (head5 p tail) =
      st.amp (head5 (incCounterInv (tail.get ⟨o.val - 5, by omega⟩) p) tail) ∧
    (evalQGatesToCT (incCounterGates (by omega) o ho) st).hadamards = st.hadamards := by
  rcases p with ⟨s0, s1, s2, t, out'⟩
  refine ⟨?_, rfl⟩
  simp only [incCounterGates, evalQGatesToCT, List.foldl_cons, List.foldl_nil]
  rw [head5_cnot_ext_0 o ho, head5_toff_ext_0_1 o ho, head5_toff_ext_0_3 o ho,
      head5_toff_3_1_2, head5_toff_ext_0_3 o ho]
  rfl

theorem evalQGatesToCT_maj5Gates {K : Nat} (o0 o1 o2 o3 o4 : Fin (K + 5))
    (h0 : 5 ≤ o0.val) (h1 : 5 ≤ o1.val) (h2 : 5 ≤ o2.val) (h3 : 5 ≤ o3.val) (h4 : 5 ≤ o4.val)
    (st : CTState (K + 5)) (p : Bool × Bool × Bool × Bool × Bool) (tail : Bits K) :
    (evalQGatesToCT (maj5Gates (by omega) o0 o1 o2 o3 o4 h0 h1 h2 h3 h4) st).amp (head5 p tail) =
      st.amp (head5 (maj5Inv (tail.get ⟨o0.val - 5, by omega⟩) (tail.get ⟨o1.val - 5, by omega⟩)
        (tail.get ⟨o2.val - 5, by omega⟩) (tail.get ⟨o3.val - 5, by omega⟩)
        (tail.get ⟨o4.val - 5, by omega⟩) p) tail) ∧
    (evalQGatesToCT (maj5Gates (by omega) o0 o1 o2 o3 o4 h0 h1 h2 h3 h4) st).hadamards = st.hadamards := by
  simp only [maj5Gates, evalQGatesToCT_append]
  refine ⟨?_, ?_⟩
  · rcases p with ⟨s0, s1, s2, t, out'⟩
    have hlast : ∀ st' : CTState (K + 5),
        (evalQGatesToCT [QGate.cnot ⟨2, by omega⟩ ⟨4, by omega⟩ (fun h => by have := congrArg Fin.val h; simp at this),
                         QGate.toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨4, by omega⟩
                           (fun h => by have := congrArg Fin.val h; simp at this)
                           (fun h => by have := congrArg Fin.val h; simp at this)] st').amp
          (head5 (s0, s1, s2, t, out') tail) =
        st'.amp (head5 (s0, s1, s2, t,
          let out' := if s0 && s1 then !out' else out'
          if s2 then !out' else out') tail) := by
      intro st'
      simp only [evalQGatesToCT, List.foldl_cons, List.foldl_nil]
      rw [head5_toff_0_1_4, head5_cnot_2_4]
    rw [hlast, (evalQGatesToCT_incCounter o4 h4 _ _ tail).1,
        (evalQGatesToCT_incCounter o3 h3 _ _ tail).1,
        (evalQGatesToCT_incCounter o2 h2 _ _ tail).1]
    simp only [evalQGatesToCT, List.foldl_cons, List.foldl_nil]
    rw [head5_cnot_ext_0 o1 h1, head5_toff_ext_0_1 o1 h1, head5_cnot_ext_0 o0 h0]
    rfl
  · have hlastH : ∀ st' : CTState (K + 5),
        (evalQGatesToCT [QGate.cnot ⟨2, by omega⟩ ⟨4, by omega⟩ (fun h => by have := congrArg Fin.val h; simp at this),
                         QGate.toffoli ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨4, by omega⟩
                           (fun h => by have := congrArg Fin.val h; simp at this)
                           (fun h => by have := congrArg Fin.val h; simp at this)] st').hadamards = st'.hadamards :=
      fun _ => rfl
    rw [hlastH, (evalQGatesToCT_incCounter o4 h4 _ p tail).2,
        (evalQGatesToCT_incCounter o3 h3 _ p tail).2,
        (evalQGatesToCT_incCounter o2 h2 _ p tail).2]
    rfl

/-- Pure 5-bool combinatorics: for every `(b0, b1, b2, b3, b4)`, summing the indicator of
    `maj5Inv b0..b4 (s0, s1, s2, t, true) = (false, false, false, false, false)` over all 16
    values of `(s0, s1, s2, t)` equals `if maj5Bool b0..b4 then 1 else 0`. -/
theorem maj5Inv_count_accept (b0 b1 b2 b3 b4 : Bool) :
    (let f := fun s0 s1 s2 t =>
      if maj5Inv b0 b1 b2 b3 b4 (s0, s1, s2, t, true) = (false, false, false, false, false)
      then (1 : Int) else 0
     f false false false false + f false false false true +
     f false false true  false + f false false true  true +
     f false true  false false + f false true  false true +
     f false true  true  false + f false true  true  true +
     f true  false false false + f true  false false true +
     f true  false true  false + f true  false true  true +
     f true  true  false false + f true  true  false true +
     f true  true  true  false + f true  true  true  true) =
    if maj5Bool b0 b1 b2 b3 b4 then 1 else 0 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> rfl

theorem maj5Inv_count_reject (b0 b1 b2 b3 b4 : Bool) :
    (let f := fun s0 s1 s2 t =>
      if maj5Inv b0 b1 b2 b3 b4 (s0, s1, s2, t, false) = (false, false, false, false, false)
      then (1 : Int) else 0
     f false false false false + f false false false true +
     f false false true  false + f false false true  true +
     f false true  false false + f false true  false true +
     f false true  true  false + f false true  true  true +
     f true  false false false + f true  false false true +
     f true  false true  false + f true  false true  true +
     f true  true  false false + f true  true  false true +
     f true  true  true  false + f true  true  true  true) =
    if maj5Bool b0 b1 b2 b3 b4 then 0 else 1 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> rfl

/-! #### 5-Copy Factorization, `compileCTToQ`, and `compileFamilyCTToQ_decides` -/

def bitsAppend {k1 k2 : Nat} : Bits k1 → Bits k2 → Bits (k2 + k1)
  | .nil, b => b
  | .cons x xs, b => .cons x (bitsAppend xs b)

theorem sumOverInt_append {k1 k2 : Nat} (f : Bits (k2 + k1) → Int) :
    sumOverInt (k2 + k1) f =
      sumOverInt k1 (fun a => sumOverInt k2 (fun b => f (bitsAppend a b))) := by
  induction k1 with
  | zero => rfl
  | succ k1 ih =>
    change sumOverInt (k2 + k1) (fun bs => f (.cons false bs)) +
           sumOverInt (k2 + k1) (fun bs => f (.cons true bs)) =
           sumOverInt k1 (fun a => sumOverInt k2 (fun b => f (.cons false (bitsAppend a b)))) +
           sumOverInt k1 (fun a => sumOverInt k2 (fun b => f (.cons true (bitsAppend a b))))
    rw [ih, ih]

theorem extractBlock_append_left {k1 k2 : Nat} (a : Bits k1) (b : Bits k2) :
    extractBlock 0 k1 (by omega) (bitsAppend a b) = a := by
  induction k1 with
  | zero => cases a; rfl
  | succ k1 ih =>
    cases a with | cons x xs =>
    simp only [extractBlock, bitsAppend]
    congr 1
    -- extractBlock 1 k1 _ (.cons x (bitsAppend xs b)) = extractBlock 0 k1 _ (bitsAppend xs b)
    have hshift : ∀ (o m : Nat) (h : o + 1 + m ≤ k2 + k1 + 1) (hd : Bool) (tl : Bits (k2 + k1)),
        extractBlock (o + 1) m h (.cons hd tl) = extractBlock o m (by omega) tl := by
      intro o m
      induction m generalizing o with
      | zero => intro _ _ _; rfl
      | succ m ihm =>
        intro h hd tl
        simp only [extractBlock]
        congr 1
        exact ihm (o + 1) (by omega) hd tl
    rw [hshift 0 k1 (by omega) x (bitsAppend xs b)]
    exact ih xs

theorem extractBlock_append_right {k1 k2 off m : Nat} (h : k1 + off + m ≤ k2 + k1)
    (a : Bits k1) (b : Bits k2) :
    extractBlock (k1 + off) m h (bitsAppend a b) = extractBlock off m (by omega) b := by
  induction k1 generalizing off with
  | zero =>
    cases a
    have h0 : 0 + off = off := Nat.zero_add off
    simp only [bitsAppend, h0]
  | succ k1 ih =>
    cases a with | cons x xs =>
    have hshift : ∀ (o m' : Nat) (ho : o + 1 + m' ≤ k2 + k1 + 1) (hd : Bool) (tl : Bits (k2 + k1)),
        extractBlock (o + 1) m' ho (.cons hd tl) = extractBlock o m' (by omega) tl := by
      intro o m'
      clear ih
      induction m' generalizing o with
      | zero => intro _ _ _; rfl
      | succ m' ihm =>
        intro ho hd tl
        simp only [extractBlock]
        congr 1
        exact ihm (o + 1) (by omega) hd tl
    have h1 : k1 + 1 + off = (k1 + off) + 1 := by omega
    have heq : extractBlock (k1 + 1 + off) m h (.cons x (bitsAppend xs b)) =
        extractBlock ((k1 + off) + 1) m (by omega) (.cons x (bitsAppend xs b)) := by
      congr 1
    simp only [bitsAppend]
    rw [heq, hshift (k1 + off) m (by omega) x (bitsAppend xs b)]
    exact ih (by omega) xs

/-- Sum of `ZSqrt2` over `Bits m`. -/
def ZSqrt2.pow (x : ZSqrt2) : Nat → ZSqrt2
  | 0 => ⟨1, 0⟩
  | k + 1 => x.mul (x.pow k)

def sumZSqrt2 {m : Nat} (f : Bits m → ZSqrt2) : ZSqrt2 :=
  ⟨sumOverInt m (fun y => (f y).r), sumOverInt m (fun y => (f y).i)⟩

theorem sumZSqrt2_add {m : Nat} (f g : Bits m → ZSqrt2) :
    sumZSqrt2 (fun y => (f y).add (g y)) = (sumZSqrt2 f).add (sumZSqrt2 g) := by
  simp [sumZSqrt2, ZSqrt2.add, sumOverInt_add]

theorem sumZSqrt2_mul_const_left {m : Nat} (c : ZSqrt2) (f : Bits m → ZSqrt2) :
    sumZSqrt2 (fun y => c.mul (f y)) = c.mul (sumZSqrt2 f) := by
  simp only [sumZSqrt2, ZSqrt2.mul, ZSqrt2.mk.injEq]
  constructor
  · rw [sumOverInt_add, sumOverInt_const_mul, sumOverInt_const_mul]
  · rw [sumOverInt_add, sumOverInt_const_mul, sumOverInt_const_mul]

theorem sumZSqrt2_mul_const_right {m : Nat} (f : Bits m → ZSqrt2) (c : ZSqrt2) :
    sumZSqrt2 (fun y => (f y).mul c) = (sumZSqrt2 f).mul c := by
  have hcomm : ∀ x y : ZSqrt2, x.mul y = y.mul x := by
    intro x y; simp only [ZSqrt2.mul, ZSqrt2.mk.injEq]; refine ⟨by grind, by grind⟩
  rw [hcomm]
  simpa [hcomm] using sumZSqrt2_mul_const_left c f

theorem sumZSqrt2_ite_bool {m : Nat} (p : Bits m → Bool) (f : Bits m → ZSqrt2) (wT wF : ZSqrt2) :
    sumZSqrt2 (fun y => (f y).mul (if p y then wT else wF)) =
      ((sumZSqrt2 (fun y => if p y then f y else ZSqrt2.zero)).mul wT).add
      ((sumZSqrt2 (fun y => if p y then ZSqrt2.zero else f y)).mul wF) := by
  rw [← sumZSqrt2_mul_const_right, ← sumZSqrt2_mul_const_right, ← sumZSqrt2_add]
  congr 1; funext y
  cases p y <;> simp [ZSqrt2.zero, ZSqrt2.mul, ZSqrt2.add]

/-- 5-fold majority sum in `ZSqrt2` equals `10 P³ Q² + 5 P⁴ Q + P⁵`. -/
theorem sumZSqrt2_maj5_accept {m : Nat} (f : Bits m → ZSqrt2) (p : Bits m → Bool) :
    let P := sumZSqrt2 (fun y => if p y then f y else ZSqrt2.zero)
    let Q := sumZSqrt2 (fun y => if p y then ZSqrt2.zero else f y)
    sumZSqrt2 (fun y0 => sumZSqrt2 (fun y1 => sumZSqrt2 (fun y2 => sumZSqrt2 (fun y3 => sumZSqrt2 (fun y4 =>
      if maj5Bool (p y0) (p y1) (p y2) (p y3) (p y4)
      then (f y0).mul ((f y1).mul ((f y2).mul ((f y3).mul (f y4))))
      else ZSqrt2.zero))))) =
    (((P.pow 3).mul (Q.pow 2)).smul 10).add
      ((((P.pow 4).mul Q).smul 5).add (P.pow 5)) := by
  intro P Q
  have hpull_ite : ∀ (c : ZSqrt2) (cond : Bits m → Bool) (g : Bits m → ZSqrt2),
      sumZSqrt2 (fun y => if cond y then c.mul (g y) else ZSqrt2.zero) =
        c.mul (sumZSqrt2 (fun y => if cond y then g y else ZSqrt2.zero)) := by
    intro c cond g
    rw [← sumZSqrt2_mul_const_left]
    congr 1; funext y; cases cond y <;> simp [ZSqrt2.mul, ZSqrt2.zero]
  have h4 : ∀ b0 b1 b2 b3 : Bool,
      sumZSqrt2 (fun y4 => if maj5Bool b0 b1 b2 b3 (p y4) then f y4 else ZSqrt2.zero) =
      (if maj5Bool b0 b1 b2 b3 true then P else ZSqrt2.zero).add
        (if maj5Bool b0 b1 b2 b3 false then Q else ZSqrt2.zero) := by
    intro b0 b1 b2 b3
    have hmul1 : ∀ x : ZSqrt2, x.mul ⟨1, 0⟩ = x := fun x => by simp [ZSqrt2.mul]
    have hmul0 : ∀ x : ZSqrt2, x.mul ZSqrt2.zero = ZSqrt2.zero := fun x => by simp [ZSqrt2.mul, ZSqrt2.zero]
    have hbase := sumZSqrt2_ite_bool p f
      (if maj5Bool b0 b1 b2 b3 true then ⟨1, 0⟩ else ZSqrt2.zero)
      (if maj5Bool b0 b1 b2 b3 false then ⟨1, 0⟩ else ZSqrt2.zero)
    have hlhs : sumZSqrt2 (fun y4 => if maj5Bool b0 b1 b2 b3 (p y4) then f y4 else ZSqrt2.zero) =
        sumZSqrt2 (fun y4 => (f y4).mul (if p y4 then
          (if maj5Bool b0 b1 b2 b3 true then ⟨1, 0⟩ else ZSqrt2.zero)
        else
          (if maj5Bool b0 b1 b2 b3 false then ⟨1, 0⟩ else ZSqrt2.zero))) := by
      congr 1; funext y4
      cases p y4 <;> cases maj5Bool b0 b1 b2 b3 true <;> cases maj5Bool b0 b1 b2 b3 false <;>
        simp [hmul1, hmul0]
    rw [hlhs, hbase]
    cases maj5Bool b0 b1 b2 b3 true <;> cases maj5Bool b0 b1 b2 b3 false <;>
      simp [P, Q, hmul1, hmul0]
  have h3 : ∀ b0 b1 b2 : Bool,
      sumZSqrt2 (fun y3 => sumZSqrt2 (fun y4 =>
        if maj5Bool b0 b1 b2 (p y3) (p y4) then (f y3).mul (f y4) else ZSqrt2.zero)) =
      (P.mul ((if maj5Bool b0 b1 b2 true true then P else ZSqrt2.zero).add
              (if maj5Bool b0 b1 b2 true false then Q else ZSqrt2.zero))).add
      (Q.mul ((if maj5Bool b0 b1 b2 false true then P else ZSqrt2.zero).add
              (if maj5Bool b0 b1 b2 false false then Q else ZSqrt2.zero))) := by
    intro b0 b1 b2
    have hstep : ∀ y3, sumZSqrt2 (fun y4 =>
        if maj5Bool b0 b1 b2 (p y3) (p y4) then (f y3).mul (f y4) else ZSqrt2.zero) =
      (f y3).mul (if p y3 then
        (if maj5Bool b0 b1 b2 true true then P else ZSqrt2.zero).add
          (if maj5Bool b0 b1 b2 true false then Q else ZSqrt2.zero)
      else
        (if maj5Bool b0 b1 b2 false true then P else ZSqrt2.zero).add
          (if maj5Bool b0 b1 b2 false false then Q else ZSqrt2.zero)) := by
      intro y3
      rw [hpull_ite, h4 b0 b1 b2 (p y3)]
      cases p y3 <;> rfl
    simp only [hstep]
    exact sumZSqrt2_ite_bool p f _ _

  -- Pull f y0, f y1, f y2 out of inner sums, then apply sumZSqrt2_ite_bool 3 times:
  have h2 : ∀ b0 b1 : Bool,
      sumZSqrt2 (fun y2 => sumZSqrt2 (fun y3 => sumZSqrt2 (fun y4 =>
        if maj5Bool b0 b1 (p y2) (p y3) (p y4) then (f y2).mul ((f y3).mul (f y4)) else ZSqrt2.zero))) =
      let W := fun b2 =>
        (P.mul ((if maj5Bool b0 b1 b2 true true then P else ZSqrt2.zero).add
                (if maj5Bool b0 b1 b2 true false then Q else ZSqrt2.zero))).add
        (Q.mul ((if maj5Bool b0 b1 b2 false true then P else ZSqrt2.zero).add
                (if maj5Bool b0 b1 b2 false false then Q else ZSqrt2.zero)))
      (P.mul (W true)).add (Q.mul (W false)) := by
    intro b0 b1
    have hstep : ∀ y2, sumZSqrt2 (fun y3 => sumZSqrt2 (fun y4 =>
        if maj5Bool b0 b1 (p y2) (p y3) (p y4) then (f y2).mul ((f y3).mul (f y4)) else ZSqrt2.zero)) =
      (f y2).mul (if p y2 then
        (P.mul ((if maj5Bool b0 b1 true true true then P else ZSqrt2.zero).add
                (if maj5Bool b0 b1 true true false then Q else ZSqrt2.zero))).add
        (Q.mul ((if maj5Bool b0 b1 true false true then P else ZSqrt2.zero).add
                (if maj5Bool b0 b1 true false false then Q else ZSqrt2.zero)))
      else
        (P.mul ((if maj5Bool b0 b1 false true true then P else ZSqrt2.zero).add
                (if maj5Bool b0 b1 false true false then Q else ZSqrt2.zero))).add
        (Q.mul ((if maj5Bool b0 b1 false false true then P else ZSqrt2.zero).add
                (if maj5Bool b0 b1 false false false then Q else ZSqrt2.zero)))) := by
      intro y2
      simp only [hpull_ite (f y2), sumZSqrt2_mul_const_left (f y2)]
      rw [h3 b0 b1 (p y2)]; cases p y2 <;> rfl
    simp only [hstep]
    exact sumZSqrt2_ite_bool p f _ _
  have h1 : ∀ b0 : Bool,
      sumZSqrt2 (fun y1 => sumZSqrt2 (fun y2 => sumZSqrt2 (fun y3 => sumZSqrt2 (fun y4 =>
        if maj5Bool b0 (p y1) (p y2) (p y3) (p y4)
        then (f y1).mul ((f y2).mul ((f y3).mul (f y4))) else ZSqrt2.zero)))) =
      let W2 := fun b1 b2 =>
        (P.mul ((if maj5Bool b0 b1 b2 true true then P else ZSqrt2.zero).add
                (if maj5Bool b0 b1 b2 true false then Q else ZSqrt2.zero))).add
        (Q.mul ((if maj5Bool b0 b1 b2 false true then P else ZSqrt2.zero).add
                (if maj5Bool b0 b1 b2 false false then Q else ZSqrt2.zero)))
      let W1 := fun b1 => (P.mul (W2 b1 true)).add (Q.mul (W2 b1 false))
      (P.mul (W1 true)).add (Q.mul (W1 false)) := by
    intro b0
    have hstep : ∀ y1, sumZSqrt2 (fun y2 => sumZSqrt2 (fun y3 => sumZSqrt2 (fun y4 =>
        if maj5Bool b0 (p y1) (p y2) (p y3) (p y4)
        then (f y1).mul ((f y2).mul ((f y3).mul (f y4))) else ZSqrt2.zero))) =
      (f y1).mul (if p y1 then
        (P.mul ((P.mul ((if maj5Bool b0 true true true true then P else ZSqrt2.zero).add
                        (if maj5Bool b0 true true true false then Q else ZSqrt2.zero))).add
                (Q.mul ((if maj5Bool b0 true true false true then P else ZSqrt2.zero).add
                        (if maj5Bool b0 true true false false then Q else ZSqrt2.zero))))).add
        (Q.mul ((P.mul ((if maj5Bool b0 true false true true then P else ZSqrt2.zero).add
                        (if maj5Bool b0 true false true false then Q else ZSqrt2.zero))).add
                (Q.mul ((if maj5Bool b0 true false false true then P else ZSqrt2.zero).add
                        (if maj5Bool b0 true false false false then Q else ZSqrt2.zero)))))
      else
        (P.mul ((P.mul ((if maj5Bool b0 false true true true then P else ZSqrt2.zero).add
                        (if maj5Bool b0 false true true false then Q else ZSqrt2.zero))).add
                (Q.mul ((if maj5Bool b0 false true false true then P else ZSqrt2.zero).add
                        (if maj5Bool b0 false true false false then Q else ZSqrt2.zero))))).add
        (Q.mul ((P.mul ((if maj5Bool b0 false false true true then P else ZSqrt2.zero).add
                        (if maj5Bool b0 false false true false then Q else ZSqrt2.zero))).add
                (Q.mul ((if maj5Bool b0 false false false true then P else ZSqrt2.zero).add
                        (if maj5Bool b0 false false false false then Q else ZSqrt2.zero)))))) := by
      intro y1
      simp only [hpull_ite (f y1), sumZSqrt2_mul_const_left (f y1)]
      rw [h2 b0 (p y1)]; cases p y1 <;> rfl
    simp only [hstep]
    exact sumZSqrt2_ite_bool p f _ _
  have hstep0 : ∀ y0, sumZSqrt2 (fun y1 => sumZSqrt2 (fun y2 => sumZSqrt2 (fun y3 => sumZSqrt2 (fun y4 =>
      if maj5Bool (p y0) (p y1) (p y2) (p y3) (p y4)
      then (f y0).mul ((f y1).mul ((f y2).mul ((f y3).mul (f y4)))) else ZSqrt2.zero)))) =
    (f y0).mul (if p y0 then
      let W2 := fun b1 b2 =>
        (P.mul ((if maj5Bool true b1 b2 true true then P else ZSqrt2.zero).add
                (if maj5Bool true b1 b2 true false then Q else ZSqrt2.zero))).add
        (Q.mul ((if maj5Bool true b1 b2 false true then P else ZSqrt2.zero).add
                (if maj5Bool true b1 b2 false false then Q else ZSqrt2.zero)))
      let W1 := fun b1 => (P.mul (W2 b1 true)).add (Q.mul (W2 b1 false))
      (P.mul (W1 true)).add (Q.mul (W1 false))
    else
      let W2 := fun b1 b2 =>
        (P.mul ((if maj5Bool false b1 b2 true true then P else ZSqrt2.zero).add
                (if maj5Bool false b1 b2 true false then Q else ZSqrt2.zero))).add
        (Q.mul ((if maj5Bool false b1 b2 false true then P else ZSqrt2.zero).add
                (if maj5Bool false b1 b2 false false then Q else ZSqrt2.zero)))
      let W1 := fun b1 => (P.mul (W2 b1 true)).add (Q.mul (W2 b1 false))
      (P.mul (W1 true)).add (Q.mul (W1 false))) := by
    intro y0
    simp only [hpull_ite (f y0), sumZSqrt2_mul_const_left (f y0)]
    rw [h1 (p y0)]; cases p y0 <;> rfl
  simp only [hstep0]
  rw [sumZSqrt2_ite_bool]
  have hadd0 : ∀ x : ZSqrt2, x.add ZSqrt2.zero = x := fun x => by simp [ZSqrt2.add, ZSqrt2.zero]
  have hmul0 : ∀ x : ZSqrt2, x.mul ZSqrt2.zero = ZSqrt2.zero := fun x => by simp [ZSqrt2.mul, ZSqrt2.zero]
  have hmul_add : ∀ x y z : ZSqrt2, x.mul (y.add z) = (x.mul y).add (x.mul z) := fun x y z => by
    simp only [ZSqrt2.mul, ZSqrt2.add, ZSqrt2.mk.injEq]; refine ⟨by grind, by grind⟩
  have hmul_comm : ∀ x y : ZSqrt2, x.mul y = y.mul x := fun x y => by
    simp only [ZSqrt2.mul, ZSqrt2.mk.injEq]; refine ⟨by grind, by grind⟩
  have hmul_assoc : ∀ x y z : ZSqrt2, (x.mul y).mul z = x.mul (y.mul z) := fun x y z => by
    simp only [ZSqrt2.mul, ZSqrt2.mk.injEq]; refine ⟨by grind, by grind⟩
  -- Collapse all 32 concrete maj5Bool branches first, then distribute into 16 monomials!
  have hPdef : (sumZSqrt2 fun y => if p y = true then f y else ZSqrt2.zero) = P := rfl
  have hQdef : (sumZSqrt2 fun y => if p y = true then ZSqrt2.zero else f y) = Q := rfl
  rw [hPdef, hQdef]
  simp only [maj5Bool, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.zero_add,
    show (1 + 1 : Nat) = 2 from rfl, show (2 + 1 : Nat) = 3 from rfl,
    show (3 + 1 : Nat) = 4 from rfl, show (4 + 1 : Nat) = 5 from rfl,
    show decide (0 ≥ 3) = false from rfl, show decide (1 ≥ 3) = false from rfl,
    show decide (2 ≥ 3) = false from rfl, show decide (3 ≥ 3) = true from rfl,
    show decide (4 ≥ 3) = true from rfl, show decide (5 ≥ 3) = true from rfl,
    hadd0, hmul0, hmul_add]
  -- Rewrite every one of the 16 monomials to canonical form (P⁵, P⁴Q, or P³Q²) using hmul_comm / hmul_assoc!
  have hm1 : ∀ x : ZSqrt2, x.mul ⟨1, 0⟩ = x := fun x => by simp [ZSqrt2.mul]
  have hP5 : P.mul (P.mul (P.mul (P.mul P))) = P.pow 5 := by simp [ZSqrt2.pow, hm1]
  have hP4Q : P.mul (P.mul (P.mul (P.mul Q))) = (P.pow 4).mul Q := by
    simp only [ZSqrt2.pow, hm1, hmul_assoc]
  have hP3Q2 : P.mul (P.mul (P.mul (Q.mul Q))) = (P.pow 3).mul (Q.pow 2) := by
    simp only [ZSqrt2.pow, hm1, hmul_assoc]
  -- Canonicalize Q before P via a single 1-line helper:
  have hQP : ∀ x : ZSqrt2, Q.mul (P.mul x) = P.mul (Q.mul x) := fun x => by
    rw [← hmul_assoc, hmul_comm Q P, hmul_assoc]
  have hQP0 : Q.mul P = P.mul Q := hmul_comm Q P
  simp only [hQP, hQP0, hP5, hP4Q, hP3Q2]
  simp only [ZSqrt2.add, ZSqrt2.smul, ZSqrt2.mk.injEq]
  refine ⟨by omega, by omega⟩


/-- Symmetric 5-fold reject majority sum: `10 Q³ P² + 5 Q⁴ P + Q⁵`. -/
theorem sumZSqrt2_maj5_reject {m : Nat} (f : Bits m → ZSqrt2) (p : Bits m → Bool) :
    let P := sumZSqrt2 (fun y => if p y then f y else ZSqrt2.zero)
    let Q := sumZSqrt2 (fun y => if p y then ZSqrt2.zero else f y)
    sumZSqrt2 (fun y0 => sumZSqrt2 (fun y1 => sumZSqrt2 (fun y2 => sumZSqrt2 (fun y3 => sumZSqrt2 (fun y4 =>
      if maj5Bool (p y0) (p y1) (p y2) (p y3) (p y4)
      then ZSqrt2.zero
      else (f y0).mul ((f y1).mul ((f y2).mul ((f y3).mul (f y4))))))))) =
    (((Q.pow 3).mul (P.pow 2)).smul 10).add
      ((((Q.pow 4).mul P).smul 5).add (Q.pow 5)) := by
  intro P Q
  have hneg : ∀ b0 b1 b2 b3 b4 : Bool,
      (!maj5Bool b0 b1 b2 b3 b4) = maj5Bool (!b0) (!b1) (!b2) (!b3) (!b4) := by
    intro b0 b1 b2 b3 b4
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> rfl
  have h := sumZSqrt2_maj5_accept f (fun y => !p y)
  have hP : sumZSqrt2 (fun y => if (!p y) = true then f y else ZSqrt2.zero) = Q := by
    congr 1; funext y; cases p y <;> rfl
  have hQ : sumZSqrt2 (fun y => if (!p y) = true then ZSqrt2.zero else f y) = P := by
    congr 1; funext y; cases p y <;> rfl
  rw [hP, hQ] at h
  rw [← h]
  congr 1; funext y0; congr 1; funext y1; congr 1; funext y2; congr 1; funext y3; congr 1; funext y4
  have hn := hneg (p y0) (p y1) (p y2) (p y3) (p y4)
  cases hm : maj5Bool (p y0) (p y1) (p y2) (p y3) (p y4) <;> simp [hm] at hn <;> simp [hn]

/-- Five shifted copies of `c.gates` inside `CTGate (n + (4 * n + 5 * c.ancillas + 5))`. -/
def fiveCopyCTGates {n : Nat} (c : CTCircuit n) : List (CTGate (n + (4 * n + 5 * c.ancillas + 5))) :=
  let m := n + c.ancillas
  shiftCTGates (5 + 0 * m) (by omega) c.gates ++
  shiftCTGates (5 + 1 * m) (by omega) c.gates ++
  shiftCTGates (5 + 2 * m) (by omega) c.gates ++
  shiftCTGates (5 + 3 * m) (by omega) c.gates ++
  shiftCTGates (5 + 4 * m) (by omega) c.gates

theorem fiveCopyCTGates_length {n : Nat} (c : CTCircuit n) :
    (fiveCopyCTGates c).length = 5 * c.gates.length := by
  simp [fiveCopyCTGates, shiftCTGates]; omega

/-- The 20-gate `Maj5` circuit wired to the 5 copy outputs of `c`. -/
def fiveCopyMaj5Gates {n : Nat} (c : CTCircuit n) : List (QGate (n + (4 * n + 5 * c.ancillas + 5))) :=
  let m := n + c.ancillas
  maj5Gates (by omega)
    ⟨5 + 0 * m + c.output.val, by omega⟩
    ⟨5 + 1 * m + c.output.val, by omega⟩
    ⟨5 + 2 * m + c.output.val, by omega⟩
    ⟨5 + 3 * m + c.output.val, by omega⟩
    ⟨5 + 4 * m + c.output.val, by omega⟩
    (by simp only; omega) (by simp only; omega) (by simp only; omega) (by simp only; omega) (by simp only; omega)

/-- Direction 2 compiler: compiles any complex Clifford+T circuit `c : CTCircuit n` into an
    EXACT dyadic `{X, CNOT, Toffoli, H}` `QuantumCircuit n` using 2 phase qubits + 5-copy
    majority amplification. Zero approximation, linear gate/ancilla overhead. -/
def compileCTToQ {n : Nat} (c : CTCircuit n) : QuantumCircuit n where
  ancillas := (4 * n + 5 * c.ancillas + 5) + 2
  gates :=
    (fanOutAll c.ancillas n).map liftPermToPhase ++
    [.h ⟨1, by omega⟩] ++
    simCTGates (fiveCopyCTGates c) ++
    (fiveCopyMaj5Gates c).map liftPermToPhase
  output := ⟨6, by omega⟩

theorem compileCTToQ_size {n : Nat} (c : CTCircuit n) :
    (compileCTToQ c).gates.length ≤ 4 * n + 25 * c.gates.length + 21 := by
  simp only [compileCTToQ, List.length_append, List.length_map, List.length_cons, List.length_nil,
    fanOutAll_length, fiveCopyMaj5Gates, maj5Gates_length]
  have hsim := simCTGates_length_le (fiveCopyCTGates c)
  rw [fiveCopyCTGates_length] at hsim
  omega

/-- Indicator for the 5 `Maj5` scratch/output wires `0..4` all being `false`. -/
private def headZero {M : Nat} (hM : 5 ≤ M) (bs : Bits M) : Z8 :=
  if bs.get ⟨0, by omega⟩ = false ∧ bs.get ⟨1, by omega⟩ = false ∧
     bs.get ⟨2, by omega⟩ = false ∧ bs.get ⟨3, by omega⟩ = false ∧
     bs.get ⟨4, by omega⟩ = false
  then Z8.one else Z8.zero

private theorem headZero_set_ge5 {M : Nat} (hM : 5 ≤ M) (bs : Bits M) (i : Fin M) (hi : 5 ≤ i.val) (v : Bool) :
    headZero hM (bs.set i v) = headZero hM bs := by
  simp only [headZero]
  rw [Bits.get_set_ne bs (fun h => by have := congrArg Fin.val h; simp at this; omega) v,
      Bits.get_set_ne bs (fun h => by have := congrArg Fin.val h; simp at this; omega) v,
      Bits.get_set_ne bs (fun h => by have := congrArg Fin.val h; simp at this; omega) v,
      Bits.get_set_ne bs (fun h => by have := congrArg Fin.val h; simp at this; omega) v,
      Bits.get_set_ne bs (fun h => by have := congrArg Fin.val h; simp at this; omega) v]

private theorem evalCTGates_fiveCopy_init {n : Nat} (a : Nat) (x : Bits n) :
    let s0 := x.padZeros a
    let b0 := ctBasisState s0
    let m := n + a
    ∀ bs : Bits (n + (4 * n + 5 * a + 5)),
      (ctBasisState (fiveCopyInitBits a x)).amp bs =
        (headZero (by omega) bs).mul (
          (b0.amp (extractBlock (5 + 0 * m) m (by omega) bs)).mul (
          (b0.amp (extractBlock (5 + 1 * m) m (by omega) bs)).mul (
          (b0.amp (extractBlock (5 + 2 * m) m (by omega) bs)).mul (
          (b0.amp (extractBlock (5 + 3 * m) m (by omega) bs)).mul
          (b0.amp (extractBlock (5 + 4 * m) m (by omega) bs)))))) := by
  intro s0 b0 m bs
  simp only [ctBasisState, b0, headZero]
  by_cases heq : bs = fiveCopyInitBits a x
  · subst heq
    have h0 : (fiveCopyInitBits a x).get ⟨0, by omega⟩ = false := by rw [fiveCopyInitBits_get]; simp
    have h1 : (fiveCopyInitBits a x).get ⟨1, by omega⟩ = false := by rw [fiveCopyInitBits_get]; simp
    have h2 : (fiveCopyInitBits a x).get ⟨2, by omega⟩ = false := by rw [fiveCopyInitBits_get]; simp
    have h3 : (fiveCopyInitBits a x).get ⟨3, by omega⟩ = false := by rw [fiveCopyInitBits_get]; simp
    have h4 : (fiveCopyInitBits a x).get ⟨4, by omega⟩ = false := by rw [fiveCopyInitBits_get]; simp
    have eb0 : extractBlock (5 + 0 * m) m (by omega) (fiveCopyInitBits a x) = s0 :=
      fiveCopyInitBits_extractBlock a x 0 (by omega)
    have eb1 : extractBlock (5 + 1 * m) m (by omega) (fiveCopyInitBits a x) = s0 :=
      fiveCopyInitBits_extractBlock a x 1 (by omega)
    have eb2 : extractBlock (5 + 2 * m) m (by omega) (fiveCopyInitBits a x) = s0 :=
      fiveCopyInitBits_extractBlock a x 2 (by omega)
    have eb3 : extractBlock (5 + 3 * m) m (by omega) (fiveCopyInitBits a x) = s0 :=
      fiveCopyInitBits_extractBlock a x 3 (by omega)
    have eb4 : extractBlock (5 + 4 * m) m (by omega) (fiveCopyInitBits a x) = s0 :=
      fiveCopyInitBits_extractBlock a x 4 (by omega)
    rw [h0, h1, h2, h3, h4, eb0, eb1, eb2, eb3, eb4]
    simp [Z8.mul_one]
  · simp only [heq, ↓reduceIte]
    by_cases hH : bs.get ⟨0, by omega⟩ = false ∧ bs.get ⟨1, by omega⟩ = false ∧
        bs.get ⟨2, by omega⟩ = false ∧ bs.get ⟨3, by omega⟩ = false ∧
        bs.get ⟨4, by omega⟩ = false
    · by_cases hB0 : extractBlock (5 + 0 * m) m (by omega) bs = s0
      · by_cases hB1 : extractBlock (5 + 1 * m) m (by omega) bs = s0
        · by_cases hB2 : extractBlock (5 + 2 * m) m (by omega) bs = s0
          · by_cases hB3 : extractBlock (5 + 3 * m) m (by omega) bs = s0
            · by_cases hB4 : extractBlock (5 + 4 * m) m (by omega) bs = s0
              · exfalso; apply heq; apply bits_ext; intro j
                rw [fiveCopyInitBits_get]
                by_cases hj5 : j.val < 5
                · simp only [hj5, ↓reduceIte]
                  rcases j with ⟨jv, _⟩
                  simp only at hj5
                  have h5c : jv = 0 ∨ jv = 1 ∨ jv = 2 ∨ jv = 3 ∨ jv = 4 := by omega
                  rcases h5c with rfl | rfl | rfl | rfl | rfl
                  · exact hH.1
                  · exact hH.2.1
                  · exact hH.2.2.1
                  · exact hH.2.2.2.1
                  · exact hH.2.2.2.2
                · simp only [hj5, ↓reduceIte]
                  have hm_pos : 0 < m := by omega
                  have hmod_lt : (j.val - 5) % m < m := Nat.mod_lt _ hm_pos
                  have hmod_lt' : (j.val - 5) % (n + a) < n + a := hmod_lt
                  simp only [hmod_lt', ↓reduceDIte]
                  have hcopy_lt : (j.val - 5) / m < 5 := Nat.div_lt_of_lt_mul (by omega)
                  have hdm := Nat.div_add_mod (j.val - 5) m
                  have hget : ∀ (k : Nat) (hk : k < 5) (hdiv : (j.val - 5) / m = k)
                      (heb : extractBlock (5 + k * m) m (by
                        have : k * m ≤ 4 * m := Nat.mul_le_mul_right m (by omega); omega) bs = s0),
                      bs.get j = s0.get ⟨(j.val - 5) % m, hmod_lt⟩ := by
                    intro k hk hdiv heb
                    rw [← heb, extractBlock_get]
                    congr 1; ext
                    change j.val = 5 + k * m + (j.val - 5) % m
                    rw [hdiv, Nat.mul_comm] at hdm; omega
                  have hcases : (j.val - 5) / m = 0 ∨ (j.val - 5) / m = 1 ∨ (j.val - 5) / m = 2 ∨
                                (j.val - 5) / m = 3 ∨ (j.val - 5) / m = 4 := by
                    rcases hq : (j.val - 5) / m with _ | _ | _ | _ | _ | k
                    · exact Or.inl rfl
                    · exact Or.inr (Or.inl rfl)
                    · exact Or.inr (Or.inr (Or.inl rfl))
                    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
                    · rw [hq] at hcopy_lt; omega
                  rcases hcases with h | h | h | h | h
                  · exact hget 0 (by omega) h hB0
                  · exact hget 1 (by omega) h hB1
                  · exact hget 2 (by omega) h hB2
                  · exact hget 3 (by omega) h hB3
                  · exact hget 4 (by omega) h hB4
              · simp only [hB4, ↓reduceIte, Z8.mul_zero]
            · simp only [hB3, ↓reduceIte, Z8.zero_mul, Z8.mul_zero]
          · simp only [hB2, ↓reduceIte, Z8.zero_mul, Z8.mul_zero]
        · simp only [hB1, ↓reduceIte, Z8.zero_mul, Z8.mul_zero]
      · simp only [hB0, ↓reduceIte, Z8.zero_mul, Z8.mul_zero]
    · simp only [hH, ↓reduceIte, Z8.zero_mul]

private theorem z8_pull0 (h a b c d e : Z8) :
    h.mul (a.mul (b.mul (c.mul (d.mul e)))) = (h.mul (b.mul (c.mul (d.mul e)))).mul a := by
  rw [Z8.mul_comm a, ← Z8.mul_assoc]

private theorem z8_pull1 (h a b c d e : Z8) :
    (h.mul (b.mul (c.mul (d.mul e)))).mul a = (h.mul (a.mul (c.mul (d.mul e)))).mul b := by
  rw [Z8.mul_assoc h, Z8.mul_comm (b.mul _) a, Z8.mul_comm b, ← Z8.mul_assoc a, ← Z8.mul_assoc h]

private theorem z8_pull2 (h a b c d e : Z8) :
    (h.mul (a.mul (c.mul (d.mul e)))).mul b = (h.mul (a.mul (b.mul (d.mul e)))).mul c := by
  rw [Z8.mul_assoc h, Z8.mul_assoc a, Z8.mul_comm (c.mul _) b, Z8.mul_comm c,
      ← Z8.mul_assoc b, ← Z8.mul_assoc a, ← Z8.mul_assoc h]

private theorem z8_pull3 (h a b c d e : Z8) :
    (h.mul (a.mul (b.mul (d.mul e)))).mul c = (h.mul (a.mul (b.mul (c.mul e)))).mul d := by
  rw [Z8.mul_assoc h, Z8.mul_assoc a, Z8.mul_assoc b, Z8.mul_comm (d.mul e) c, Z8.mul_comm d e,
      ← Z8.mul_assoc c, ← Z8.mul_assoc b, ← Z8.mul_assoc a, ← Z8.mul_assoc h]

private theorem z8_pull4 (h a b c d e : Z8) :
    (h.mul (a.mul (b.mul (c.mul e)))).mul d = (h.mul (a.mul (b.mul (c.mul d)))).mul e := by
  rw [Z8.mul_assoc h, Z8.mul_assoc a, Z8.mul_assoc b, Z8.mul_assoc c, Z8.mul_comm e d,
      ← Z8.mul_assoc c, ← Z8.mul_assoc b, ← Z8.mul_assoc a, ← Z8.mul_assoc h]

private theorem z8_finish (h a b c d e : Z8) :
    (h.mul (a.mul (b.mul (c.mul d)))).mul e = h.mul (a.mul (b.mul (c.mul (d.mul e)))) := by
  simp only [Z8.mul_assoc]

/-- After running all 5 shifted copies of `c.gates` from `ctBasisState (fiveCopyInitBits c.ancillas x)`,
    the `CTState` amplitude is the exact 5-fold product of `(runCT c x).amp`. -/
theorem evalCTGates_fiveCopy {n : Nat} (c : CTCircuit n) (x : Bits n) :
    let st5 := evalCTGates (fiveCopyCTGates c) (ctBasisState (fiveCopyInitBits c.ancillas x))
    let r := runCT c x
    let m := n + c.ancillas
    (∀ bs, st5.amp bs =
      (headZero (by omega) bs).mul (
        (r.amp (extractBlock (5 + 0 * m) m (by omega) bs)).mul (
        (r.amp (extractBlock (5 + 1 * m) m (by omega) bs)).mul (
        (r.amp (extractBlock (5 + 2 * m) m (by omega) bs)).mul (
        (r.amp (extractBlock (5 + 3 * m) m (by omega) bs)).mul
        (r.amp (extractBlock (5 + 4 * m) m (by omega) bs))))))) ∧
    st5.hadamards = 5 * r.hadamards := by
  intro st5 r m
  let b0 := ctBasisState (x.padZeros c.ancillas)
  have h0 := evalCTGates_shift_tensor (5 + 0 * m) (by omega) c.gates
    (ctBasisState (fiveCopyInitBits c.ancillas x)) b0
    (fun bs => (headZero (by omega) bs).mul (
      (b0.amp (extractBlock (5 + 1 * m) m (by omega) bs)).mul (
      (b0.amp (extractBlock (5 + 2 * m) m (by omega) bs)).mul (
      (b0.amp (extractBlock (5 + 3 * m) m (by omega) bs)).mul
      (b0.amp (extractBlock (5 + 4 * m) m (by omega) bs))))))
    (fun bs j v => by
      have hj : j.val < m := j.isLt
      rw [headZero_set_ge5 _ _ _ (by simp only; omega),
          extractBlock_set_outside _ _ _ _ _ _ (by simp only; omega),
          extractBlock_set_outside _ _ _ _ _ _ (by simp only; omega),
          extractBlock_set_outside _ _ _ _ _ _ (by simp only; omega),
          extractBlock_set_outside _ _ _ _ _ _ (by simp only; omega)])
    (fun bs => by rw [evalCTGates_fiveCopy_init c.ancillas x bs, z8_pull0])
  let s1 := evalCTGates (shiftCTGates (5 + 0 * m) (by omega) c.gates) (ctBasisState (fiveCopyInitBits c.ancillas x))
  have h1 := evalCTGates_shift_tensor (5 + 1 * m) (by omega) c.gates s1 b0
    (fun bs => (headZero (by omega) bs).mul (
      (r.amp (extractBlock (5 + 0 * m) m (by omega) bs)).mul (
      (b0.amp (extractBlock (5 + 2 * m) m (by omega) bs)).mul (
      (b0.amp (extractBlock (5 + 3 * m) m (by omega) bs)).mul
      (b0.amp (extractBlock (5 + 4 * m) m (by omega) bs))))))
    (fun bs j v => by
      have hj : j.val < m := j.isLt
      rw [headZero_set_ge5 _ _ _ (by simp only; omega),
          extractBlock_set_outside _ _ _ _ _ _ (by simp only; omega),
          extractBlock_set_outside _ _ _ _ _ _ (by simp only; omega),
          extractBlock_set_outside _ _ _ _ _ _ (by simp only; omega),
          extractBlock_set_outside _ _ _ _ _ _ (by simp only; omega)])
    (fun bs => by rw [h0.1 bs]; exact z8_pull1 _ _ _ _ _ _)
  let s2 := evalCTGates (shiftCTGates (5 + 1 * m) (by omega) c.gates) s1
  have h2 := evalCTGates_shift_tensor (5 + 2 * m) (by omega) c.gates s2 b0
    (fun bs => (headZero (by omega) bs).mul (
      (r.amp (extractBlock (5 + 0 * m) m (by omega) bs)).mul (
      (r.amp (extractBlock (5 + 1 * m) m (by omega) bs)).mul (
      (b0.amp (extractBlock (5 + 3 * m) m (by omega) bs)).mul
      (b0.amp (extractBlock (5 + 4 * m) m (by omega) bs))))))
    (fun bs j v => by
      have hj : j.val < m := j.isLt
      rw [headZero_set_ge5 _ _ _ (by simp only; omega),
          extractBlock_set_outside _ _ _ _ _ _ (by simp only; omega),
          extractBlock_set_outside _ _ _ _ _ _ (by simp only; omega),
          extractBlock_set_outside _ _ _ _ _ _ (by simp only; omega),
          extractBlock_set_outside _ _ _ _ _ _ (by simp only; omega)])
    (fun bs => by rw [h1.1 bs]; exact z8_pull2 _ _ _ _ _ _)
  let s3 := evalCTGates (shiftCTGates (5 + 2 * m) (by omega) c.gates) s2
  have h3 := evalCTGates_shift_tensor (5 + 3 * m) (by omega) c.gates s3 b0
    (fun bs => (headZero (by omega) bs).mul (
      (r.amp (extractBlock (5 + 0 * m) m (by omega) bs)).mul (
      (r.amp (extractBlock (5 + 1 * m) m (by omega) bs)).mul (
      (r.amp (extractBlock (5 + 2 * m) m (by omega) bs)).mul
      (b0.amp (extractBlock (5 + 4 * m) m (by omega) bs))))))
    (fun bs j v => by
      have hj : j.val < m := j.isLt
      rw [headZero_set_ge5 _ _ _ (by simp only; omega),
          extractBlock_set_outside _ _ _ _ _ _ (by simp only; omega),
          extractBlock_set_outside _ _ _ _ _ _ (by simp only; omega),
          extractBlock_set_outside _ _ _ _ _ _ (by simp only; omega),
          extractBlock_set_outside _ _ _ _ _ _ (by simp only; omega)])
    (fun bs => by rw [h2.1 bs]; exact z8_pull3 _ _ _ _ _ _)
  let s4 := evalCTGates (shiftCTGates (5 + 3 * m) (by omega) c.gates) s3
  have h4 := evalCTGates_shift_tensor (5 + 4 * m) (by omega) c.gates s4 b0
    (fun bs => (headZero (by omega) bs).mul (
      (r.amp (extractBlock (5 + 0 * m) m (by omega) bs)).mul (
      (r.amp (extractBlock (5 + 1 * m) m (by omega) bs)).mul (
      (r.amp (extractBlock (5 + 2 * m) m (by omega) bs)).mul
      (r.amp (extractBlock (5 + 3 * m) m (by omega) bs))))))
    (fun bs j v => by
      have hj : j.val < m := j.isLt
      rw [headZero_set_ge5 _ _ _ (by simp only; omega),
          extractBlock_set_outside _ _ _ _ _ _ (by simp only; omega),
          extractBlock_set_outside _ _ _ _ _ _ (by simp only; omega),
          extractBlock_set_outside _ _ _ _ _ _ (by simp only; omega),
          extractBlock_set_outside _ _ _ _ _ _ (by simp only; omega)])
    (fun bs => by rw [h3.1 bs]; exact z8_pull4 _ _ _ _ _ _)
  have hst : st5 = evalCTGates (shiftCTGates (5 + 4 * m) (by omega) c.gates) s4 := by
    simp only [st5, s4, s3, s2, s1, fiveCopyCTGates, evalCTGates, List.foldl_append, m]
  rw [hst]
  refine ⟨fun bs => ?_, ?_⟩
  · rw [h4.1 bs]; exact z8_finish _ _ _ _ _ _
  · have hh0 : s1.hadamards + b0.hadamards = (ctBasisState (fiveCopyInitBits c.ancillas x)).hadamards + (evalCTGates c.gates b0).hadamards := h0.2
    have hh1 : s2.hadamards + b0.hadamards = s1.hadamards + (evalCTGates c.gates b0).hadamards := h1.2
    have hh2 : s3.hadamards + b0.hadamards = s2.hadamards + (evalCTGates c.gates b0).hadamards := h2.2
    have hh3 : s4.hadamards + b0.hadamards = s3.hadamards + (evalCTGates c.gates b0).hadamards := h3.2
    have hh4 := h4.2
    have hb0 : b0.hadamards = 0 := rfl
    have hinitH : (ctBasisState (fiveCopyInitBits c.ancillas x)).hadamards = 0 := rfl
    have hrH : (evalCTGates c.gates b0).hadamards = r.hadamards := rfl
    omega


private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  have h := Int.natAbs_mul_self' x
  rw [← h]
  exact Int.natCast_nonneg _

/-- Every `Z8` squared norm `|z|² = normR + normI·√2` is nonnegative, AND its Galois conjugate
    `normR - normI·√2` is also nonnegative, by the exact two-square identity
    `normR² - 2·normI² = (a² - c² + 2bd)² + (2ac - b² + d²)² ≥ 0`. -/
theorem Z8.norm_nonneg (z : Z8) : (Z8.norm z).nonneg := by
  unfold ZSqrt2.nonneg Z8.norm Z8.normR Z8.normI; dsimp only
  have ha := int_sq_nonneg z.a
  have hb := int_sq_nonneg z.b
  have hc := int_sq_nonneg z.c
  have hd := int_sq_nonneg z.d
  have hU := int_sq_nonneg (z.a * z.a - z.c * z.c + 2 * z.b * z.d)
  have hV := int_sq_nonneg (2 * z.a * z.c - z.b * z.b + z.d * z.d)
  have hid : (z.a * z.a + z.b * z.b + z.c * z.c + z.d * z.d) *
      (z.a * z.a + z.b * z.b + z.c * z.c + z.d * z.d) -
      2 * ((z.a * (z.b - z.d) + z.c * (z.b + z.d)) *
           (z.a * (z.b - z.d) + z.c * (z.b + z.d))) =
      (z.a * z.a - z.c * z.c + 2 * z.b * z.d) * (z.a * z.a - z.c * z.c + 2 * z.b * z.d) +
      (2 * z.a * z.c - z.b * z.b + z.d * z.d) * (2 * z.a * z.c - z.b * z.b + z.d * z.d) := by
    grind
  have h2i : 2 * (z.a * (z.b - z.d) + z.c * (z.b + z.d)) * (z.a * (z.b - z.d) + z.c * (z.b + z.d)) =
      2 * ((z.a * (z.b - z.d) + z.c * (z.b + z.d)) * (z.a * (z.b - z.d) + z.c * (z.b + z.d))) := by grind
  by_cases hi : 0 ≤ z.a * (z.b - z.d) + z.c * (z.b + z.d)
  · left; exact ⟨by omega, hi⟩
  · right; left; exact ⟨by omega, by omega, by omega⟩

theorem Z8.norm_conj_nonneg (z : Z8) : (⟨z.normR, -z.normI⟩ : ZSqrt2).nonneg := by
  have h := Z8.norm_nonneg ⟨z.a, -z.b, z.c, -z.d⟩
  have hr : (⟨z.a, -z.b, z.c, -z.d⟩ : Z8).normR = z.normR := by simp [Z8.normR]; grind
  have hi : (⟨z.a, -z.b, z.c, -z.d⟩ : Z8).normI = -z.normI := by simp [Z8.normI]; grind
  simpa [Z8.norm, hr, hi] using h

theorem sumZSqrt2_nonneg {m : Nat} (f : Bits m → ZSqrt2) (hf : ∀ y, (f y).nonneg) :
    (sumZSqrt2 f).nonneg := by
  induction m with
  | zero => exact hf .nil
  | succ m ih =>
    have h1 := ih (fun bs => f (.cons false bs)) (fun bs => hf (.cons false bs))
    have h2 := ih (fun bs => f (.cons true bs)) (fun bs => hf (.cons true bs))
    exact ZSqrt2.nonneg_add h1 h2

theorem acceptWeightCT_nonneg' {M : Nat} (st : CTState M) (out : Fin M) :
    (acceptWeightCT st out).nonneg := by
  have heq : acceptWeightCT st out = sumZSqrt2 (fun bs => if bs.get out then Z8.norm (st.amp bs) else ZSqrt2.zero) := by
    simp only [acceptWeightCT, sumZSqrt2, Z8.norm, ZSqrt2.zero, ZSqrt2.mk.injEq]
    exact ⟨sumOverInt_congr fun bs => by cases bs.get out <;> rfl,
           sumOverInt_congr fun bs => by cases bs.get out <;> rfl⟩
  rw [heq]
  apply sumZSqrt2_nonneg; intro bs
  cases bs.get out
  · left; simp [ZSqrt2.zero]
  · exact Z8.norm_nonneg (st.amp bs)

theorem rejectWeightCT_nonneg' {M : Nat} (st : CTState M) (out : Fin M) :
    (rejectWeightCT st out).nonneg := by
  have heq : rejectWeightCT st out = sumZSqrt2 (fun bs => if bs.get out then ZSqrt2.zero else Z8.norm (st.amp bs)) := by
    simp only [rejectWeightCT, sumZSqrt2, Z8.norm, ZSqrt2.zero, ZSqrt2.mk.injEq]
    exact ⟨sumOverInt_congr fun bs => by cases bs.get out <;> rfl,
           sumOverInt_congr fun bs => by cases bs.get out <;> rfl⟩
  rw [heq]
  apply sumZSqrt2_nonneg; intro bs
  cases bs.get out
  · exact Z8.norm_nonneg (st.amp bs)
  · left; simp [ZSqrt2.zero]

theorem acceptWeightCT_conj_nonneg' {M : Nat} (st : CTState M) (out : Fin M) :
    (⟨(acceptWeightCT st out).r, -(acceptWeightCT st out).i⟩ : ZSqrt2).nonneg := by
  have h : (⟨(acceptWeightCT st out).r, -(acceptWeightCT st out).i⟩ : ZSqrt2) =
      sumZSqrt2 (fun bs => if bs.get out then ⟨(st.amp bs).normR, -(st.amp bs).normI⟩ else ZSqrt2.zero) := by
    simp only [acceptWeightCT, sumZSqrt2, ZSqrt2.mk.injEq]
    refine ⟨?_, ?_⟩
    · apply sumOverInt_congr; intro bs; cases bs.get out <;> rfl
    · have hneg : ∀ (k : Nat) (g : Bits k → Int), -sumOverInt k g = sumOverInt k (fun bs => -g bs) := by
        intro k g; induction k with
        | zero => rfl
        | succ k ih => simp only [sumOverInt]; rw [Int.neg_add, ih, ih]
      rw [hneg]; apply sumOverInt_congr; intro bs; cases bs.get out <;> simp [ZSqrt2.zero]
  rw [h]
  apply sumZSqrt2_nonneg; intro bs
  cases bs.get out
  · left; simp [ZSqrt2.zero]
  · exact Z8.norm_conj_nonneg (st.amp bs)

theorem rejectWeightCT_conj_nonneg' {M : Nat} (st : CTState M) (out : Fin M) :
    (⟨(rejectWeightCT st out).r, -(rejectWeightCT st out).i⟩ : ZSqrt2).nonneg := by
  have h : (⟨(rejectWeightCT st out).r, -(rejectWeightCT st out).i⟩ : ZSqrt2) =
      sumZSqrt2 (fun bs => if bs.get out then ZSqrt2.zero else ⟨(st.amp bs).normR, -(st.amp bs).normI⟩) := by
    simp only [rejectWeightCT, sumZSqrt2, ZSqrt2.mk.injEq]
    refine ⟨?_, ?_⟩
    · apply sumOverInt_congr; intro bs; cases bs.get out <;> rfl
    · have hneg : ∀ (k : Nat) (g : Bits k → Int), -sumOverInt k g = sumOverInt k (fun bs => -g bs) := by
        intro k g; induction k with
        | zero => rfl
        | succ k ih => simp only [sumOverInt]; rw [Int.neg_add, ih, ih]
      rw [hneg]; apply sumOverInt_congr; intro bs; cases bs.get out <;> simp [ZSqrt2.zero]
  rw [h]
  apply sumZSqrt2_nonneg; intro bs
  cases bs.get out
  · exact Z8.norm_conj_nonneg (st.amp bs)
  · left; simp [ZSqrt2.zero]

/-- Helper: peeling the 5 head bits off `sumOverInt (K + 5)` and collapsing `maj5Inv`. -/
private theorem sumOverInt_head5_accept {K : Nat} (o0 o1 o2 o3 o4 : Fin (K + 5))
    (h0 : 5 ≤ o0.val) (h1 : 5 ≤ o1.val) (h2 : 5 ≤ o2.val) (h3 : 5 ≤ o3.val) (h4 : 5 ≤ o4.val)
    (val : Bits K → Int) :
    sumOverInt (K + 5) (fun bs =>
      if bs.get ⟨4, by omega⟩ then
        match bs with
        | .cons s0 (.cons s1 (.cons s2 (.cons t (.cons out' tail)))) =>
          if maj5Inv (tail.get ⟨o0.val - 5, by omega⟩) (tail.get ⟨o1.val - 5, by omega⟩)
              (tail.get ⟨o2.val - 5, by omega⟩) (tail.get ⟨o3.val - 5, by omega⟩)
              (tail.get ⟨o4.val - 5, by omega⟩) (s0, s1, s2, t, out') =
            (false, false, false, false, false)
          then val tail else 0
      else 0) =
    sumOverInt K (fun tail =>
      if maj5Bool (tail.get ⟨o0.val - 5, by omega⟩) (tail.get ⟨o1.val - 5, by omega⟩)
          (tail.get ⟨o2.val - 5, by omega⟩) (tail.get ⟨o3.val - 5, by omega⟩)
          (tail.get ⟨o4.val - 5, by omega⟩)
      then val tail else 0) := by
  simp only [sumOverInt]
  have hget4 : ∀ (s0 s1 s2 t out' : Bool) (tail : Bits K),
      (Bits.cons s0 (Bits.cons s1 (Bits.cons s2 (Bits.cons t (Bits.cons out' tail))))).get ⟨4, by omega⟩ = out' :=
    fun _ _ _ _ _ _ => rfl
  simp only [hget4, Bool.false_eq_true, ↓reduceIte, sumOverInt_zero, Int.zero_add]
  repeat rw [← sumOverInt_add]
  apply sumOverInt_congr; intro tail
  have hc := maj5Inv_count_accept (tail.get ⟨o0.val - 5, by omega⟩) (tail.get ⟨o1.val - 5, by omega⟩)
    (tail.get ⟨o2.val - 5, by omega⟩) (tail.get ⟨o3.val - 5, by omega⟩) (tail.get ⟨o4.val - 5, by omega⟩)
  have hmul : ∀ (cond : Prop) [Decidable cond], (if cond then val tail else 0) = (if cond then (1 : Int) else 0) * val tail := by
    intro cond _; split <;> simp
  simp only [hmul]
  grind

private theorem sumOverInt_head5_reject {K : Nat} (o0 o1 o2 o3 o4 : Fin (K + 5))
    (h0 : 5 ≤ o0.val) (h1 : 5 ≤ o1.val) (h2 : 5 ≤ o2.val) (h3 : 5 ≤ o3.val) (h4 : 5 ≤ o4.val)
    (val : Bits K → Int) :
    sumOverInt (K + 5) (fun bs =>
      if bs.get ⟨4, by omega⟩ then 0 else
        match bs with
        | .cons s0 (.cons s1 (.cons s2 (.cons t (.cons out' tail)))) =>
          if maj5Inv (tail.get ⟨o0.val - 5, by omega⟩) (tail.get ⟨o1.val - 5, by omega⟩)
              (tail.get ⟨o2.val - 5, by omega⟩) (tail.get ⟨o3.val - 5, by omega⟩)
              (tail.get ⟨o4.val - 5, by omega⟩) (s0, s1, s2, t, out') =
            (false, false, false, false, false)
          then val tail else 0) =
    sumOverInt K (fun tail =>
      if maj5Bool (tail.get ⟨o0.val - 5, by omega⟩) (tail.get ⟨o1.val - 5, by omega⟩)
          (tail.get ⟨o2.val - 5, by omega⟩) (tail.get ⟨o3.val - 5, by omega⟩)
          (tail.get ⟨o4.val - 5, by omega⟩)
      then 0 else val tail) := by
  simp only [sumOverInt]
  have hget4 : ∀ (s0 s1 s2 t out' : Bool) (tail : Bits K),
      (Bits.cons s0 (Bits.cons s1 (Bits.cons s2 (Bits.cons t (Bits.cons out' tail))))).get ⟨4, by omega⟩ = out' :=
    fun _ _ _ _ _ _ => rfl
  simp only [hget4, Bool.false_eq_true, ↓reduceIte, sumOverInt_zero, Int.add_zero]
  repeat rw [← sumOverInt_add]
  apply sumOverInt_congr; intro tail
  have hc := maj5Inv_count_reject (tail.get ⟨o0.val - 5, by omega⟩) (tail.get ⟨o1.val - 5, by omega⟩)
    (tail.get ⟨o2.val - 5, by omega⟩) (tail.get ⟨o3.val - 5, by omega⟩) (tail.get ⟨o4.val - 5, by omega⟩)
  have hmul : ∀ (cond : Prop) [Decidable cond], (if cond then val tail else 0) = (if cond then (1 : Int) else 0) * val tail := by
    intro cond _; split <;> simp
  have hmul0 : ∀ (cond : Prop) [Decidable cond], (if cond then 0 else val tail) = (if cond then (0 : Int) else 1) * val tail := by
    intro cond _; split <;> simp
  simp only [hmul, hmul0]
  grind

private theorem extractBlock_congr_off {M off1 off2 m : Nat} (heq : off1 = off2)
    (h1 : off1 + m ≤ M) (h2 : off2 + m ≤ M) (bs : Bits M) :
    extractBlock off1 m h1 bs = extractBlock off2 m h2 bs := by
  subst heq; rfl

private theorem extractBlock_fiveAppend {m : Nat} (y0 y1 y2 y3 y4 : Bits m) :
    let tail : Bits (m * 5) := bitsAppend y0 (bitsAppend y1 (bitsAppend y2 (bitsAppend y3 (bitsAppend y4 .nil))))
    extractBlock (0 * m) m (by omega) tail = y0 ∧
    extractBlock (1 * m) m (by omega) tail = y1 ∧
    extractBlock (2 * m) m (by omega) tail = y2 ∧
    extractBlock (3 * m) m (by omega) tail = y3 ∧
    extractBlock (4 * m) m (by omega) tail = y4 := by
  intro tail
  have t1 := extractBlock_append_right (k1 := m) (k2 := m * 4) (off := 0) (m := m) (by omega) y0
    (bitsAppend y1 (bitsAppend y2 (bitsAppend y3 (bitsAppend y4 .nil))))
  have t2a := extractBlock_append_right (k1 := m) (k2 := m * 4) (off := m) (m := m) (by omega) y0
    (bitsAppend y1 (bitsAppend y2 (bitsAppend y3 (bitsAppend y4 .nil))))
  have t2b := extractBlock_append_right (k1 := m) (k2 := m * 3) (off := 0) (m := m) (by omega) y1
    (bitsAppend y2 (bitsAppend y3 (bitsAppend y4 .nil)))
  have t3a := extractBlock_append_right (k1 := m) (k2 := m * 4) (off := 2 * m) (m := m) (by omega) y0
    (bitsAppend y1 (bitsAppend y2 (bitsAppend y3 (bitsAppend y4 .nil))))
  have t3b := extractBlock_append_right (k1 := m) (k2 := m * 3) (off := m) (m := m) (by omega) y1
    (bitsAppend y2 (bitsAppend y3 (bitsAppend y4 .nil)))
  have t3c := extractBlock_append_right (k1 := m) (k2 := m * 2) (off := 0) (m := m) (by omega) y2
    (bitsAppend y3 (bitsAppend y4 .nil))
  have t4a := extractBlock_append_right (k1 := m) (k2 := m * 4) (off := 3 * m) (m := m) (by omega) y0
    (bitsAppend y1 (bitsAppend y2 (bitsAppend y3 (bitsAppend y4 .nil))))
  have t4b := extractBlock_append_right (k1 := m) (k2 := m * 3) (off := 2 * m) (m := m) (by omega) y1
    (bitsAppend y2 (bitsAppend y3 (bitsAppend y4 .nil)))
  have t4c := extractBlock_append_right (k1 := m) (k2 := m * 2) (off := m) (m := m) (by omega) y2
    (bitsAppend y3 (bitsAppend y4 .nil))
  have t4d := extractBlock_append_right (k1 := m) (k2 := m * 1) (off := 0) (m := m) (by omega) y3
    (bitsAppend y4 .nil)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [Nat.zero_mul] using extractBlock_append_left y0 (bitsAppend y1 (bitsAppend y2 (bitsAppend y3 (bitsAppend y4 .nil))))
  · have h1 : 1 * m = m + 0 := by omega
    simpa [h1, extractBlock_append_left] using t1
  · exact (extractBlock_congr_off (by omega) _ _ _).trans (t2a.trans
      ((extractBlock_congr_off (by omega) _ _ _).trans (t2b.trans (extractBlock_append_left y2 _))))
  · exact (extractBlock_congr_off (by omega) _ _ _).trans (t3a.trans
      ((extractBlock_congr_off (by omega) _ _ _).trans (t3b.trans
        ((extractBlock_congr_off (by omega) _ _ _).trans (t3c.trans (extractBlock_append_left y3 _))))))
  · exact (extractBlock_congr_off (by omega) _ _ _).trans (t4a.trans
      ((extractBlock_congr_off (by omega) _ _ _).trans (t4b.trans
        ((extractBlock_congr_off (by omega) _ _ _).trans (t4c.trans
          ((extractBlock_congr_off (by omega) _ _ _).trans (t4d.trans (extractBlock_append_left y4 .nil))))))))

private theorem sumOverInt_fiveBlocks {m : Nat} (g : Bits (m * 5) → Int) :
    sumOverInt (m * 5) g =
      sumOverInt m (fun y0 => sumOverInt m (fun y1 => sumOverInt m (fun y2 =>
        sumOverInt m (fun y3 => sumOverInt m (fun y4 =>
          g (bitsAppend y0 (bitsAppend y1 (bitsAppend y2 (bitsAppend y3 (bitsAppend y4 .nil)))))))))) := by
  change sumOverInt (((((0 + m) + m) + m) + m) + m) g = _
  rw [sumOverInt_append]; apply sumOverInt_congr; intro y0
  rw [sumOverInt_append]; apply sumOverInt_congr; intro y1
  rw [sumOverInt_append]; apply sumOverInt_congr; intro y2
  rw [sumOverInt_append]; apply sumOverInt_congr; intro y3
  rw [sumOverInt_append]; apply sumOverInt_congr; intro y4
  rfl

private theorem fiveCopy_proj_accept_aux {m : Nat} (r : CTState m) (out : Fin m)
    (f : Bits (m * 5 + 5) → Z8)
    (hf : ∀ p tail, f (head5 p tail) =
      (if maj5Inv (tail.get ⟨5 + 0 * m + out.val - 5, by omega⟩)
          (tail.get ⟨5 + 1 * m + out.val - 5, by omega⟩)
          (tail.get ⟨5 + 2 * m + out.val - 5, by omega⟩)
          (tail.get ⟨5 + 3 * m + out.val - 5, by omega⟩)
          (tail.get ⟨5 + 4 * m + out.val - 5, by omega⟩) p =
        (false, false, false, false, false) then Z8.one else Z8.zero).mul (
        (r.amp (extractBlock (0 * m) m (by omega) tail)).mul (
        (r.amp (extractBlock (1 * m) m (by omega) tail)).mul (
        (r.amp (extractBlock (2 * m) m (by omega) tail)).mul (
        (r.amp (extractBlock (3 * m) m (by omega) tail)).mul
        (r.amp (extractBlock (4 * m) m (by omega) tail)))))))
    (proj : ZSqrt2 → Int) (hproj0 : proj ZSqrt2.zero = 0) :
    sumOverInt (m * 5 + 5) (fun bs => if bs.get ⟨4, by omega⟩ then proj (Z8.norm (f bs)) else 0) =
    sumOverInt m (fun y0 => sumOverInt m (fun y1 => sumOverInt m (fun y2 =>
      sumOverInt m (fun y3 => sumOverInt m (fun y4 =>
        if maj5Bool (y0.get out) (y1.get out) (y2.get out) (y3.get out) (y4.get out)
        then proj ((Z8.norm (r.amp y0)).mul ((Z8.norm (r.amp y1)).mul ((Z8.norm (r.amp y2)).mul
                   ((Z8.norm (r.amp y3)).mul (Z8.norm (r.amp y4))))))
        else 0))))) := by
  let val : Bits (m * 5) → Int := fun tail =>
    proj ((Z8.norm (r.amp (extractBlock (0 * m) m (by omega) tail))).mul (
          (Z8.norm (r.amp (extractBlock (1 * m) m (by omega) tail))).mul (
          (Z8.norm (r.amp (extractBlock (2 * m) m (by omega) tail))).mul (
          (Z8.norm (r.amp (extractBlock (3 * m) m (by omega) tail))).mul
          (Z8.norm (r.amp (extractBlock (4 * m) m (by omega) tail)))))))
  have hstep1 : sumOverInt (m * 5 + 5) (fun bs => if bs.get ⟨4, by omega⟩ then proj (Z8.norm (f bs)) else 0) =
      sumOverInt (m * 5 + 5) (fun bs =>
        if bs.get ⟨4, by omega⟩ then
          match bs with
          | .cons s0 (.cons s1 (.cons s2 (.cons t (.cons out' tail)))) =>
            if maj5Inv (tail.get ⟨5 + 0 * m + out.val - 5, by omega⟩)
                (tail.get ⟨5 + 1 * m + out.val - 5, by omega⟩)
                (tail.get ⟨5 + 2 * m + out.val - 5, by omega⟩)
                (tail.get ⟨5 + 3 * m + out.val - 5, by omega⟩)
                (tail.get ⟨5 + 4 * m + out.val - 5, by omega⟩) (s0, s1, s2, t, out') =
              (false, false, false, false, false)
            then val tail else 0
        else 0) := by
    apply sumOverInt_congr; intro bs
    cases bs with | cons s0 r1 => cases r1 with | cons s1 r2 =>
    cases r2 with | cons s2 r3 => cases r3 with | cons t r4 =>
    cases r4 with | cons out' tail =>
    cases out'
    · rfl
    · change proj (Z8.norm (f (head5 (s0, s1, s2, t, true) tail))) =
        if maj5Inv (tail.get ⟨5 + 0 * m + out.val - 5, by omega⟩)
            (tail.get ⟨5 + 1 * m + out.val - 5, by omega⟩)
            (tail.get ⟨5 + 2 * m + out.val - 5, by omega⟩)
            (tail.get ⟨5 + 3 * m + out.val - 5, by omega⟩)
            (tail.get ⟨5 + 4 * m + out.val - 5, by omega⟩) (s0, s1, s2, t, true) =
          (false, false, false, false, false) then val tail else 0
      rw [hf (s0, s1, s2, t, true) tail]
      split
      · simp only [Z8.one_mul, Z8.norm_mul, val]
      · simp only [Z8.zero_mul, Z8.norm_zero, hproj0]
  have hhd := sumOverInt_head5_accept ⟨5 + 0 * m + out.val, by omega⟩ ⟨5 + 1 * m + out.val, by omega⟩
    ⟨5 + 2 * m + out.val, by omega⟩ ⟨5 + 3 * m + out.val, by omega⟩ ⟨5 + 4 * m + out.val, by omega⟩
    (by simp only; omega) (by simp only; omega) (by simp only; omega) (by simp only; omega) (by simp only; omega) val
  dsimp only at hhd
  rw [hstep1.trans hhd, sumOverInt_fiveBlocks]
  apply sumOverInt_congr; intro y0; apply sumOverInt_congr; intro y1
  apply sumOverInt_congr; intro y2; apply sumOverInt_congr; intro y3
  apply sumOverInt_congr; intro y4
  have ⟨hb0, hb1, hb2, hb3, hb4⟩ := extractBlock_fiveAppend y0 y1 y2 y3 y4
  have hGetOut : ∀ (k : Nat) (hk : k < 5) (tail : Bits (m * 5)),
      tail.get ⟨5 + k * m + out.val - 5, by
        have : k * m ≤ 4 * m := Nat.mul_le_mul_right m (by omega); omega⟩ =
      (extractBlock (k * m) m (by
        have : k * m ≤ 4 * m := Nat.mul_le_mul_right m (by omega); omega) tail).get out := by
    intro k hk tail; rw [extractBlock_get]; congr 1; ext; simp only; omega
  simp only [val, hGetOut 0 (by omega), hGetOut 1 (by omega), hGetOut 2 (by omega),
    hGetOut 3 (by omega), hGetOut 4 (by omega), hb0, hb1, hb2, hb3, hb4]

private theorem fiveCopy_proj_reject_aux {m : Nat} (r : CTState m) (out : Fin m)
    (f : Bits (m * 5 + 5) → Z8)
    (hf : ∀ p tail, f (head5 p tail) =
      (if maj5Inv (tail.get ⟨5 + 0 * m + out.val - 5, by omega⟩)
          (tail.get ⟨5 + 1 * m + out.val - 5, by omega⟩)
          (tail.get ⟨5 + 2 * m + out.val - 5, by omega⟩)
          (tail.get ⟨5 + 3 * m + out.val - 5, by omega⟩)
          (tail.get ⟨5 + 4 * m + out.val - 5, by omega⟩) p =
        (false, false, false, false, false) then Z8.one else Z8.zero).mul (
        (r.amp (extractBlock (0 * m) m (by omega) tail)).mul (
        (r.amp (extractBlock (1 * m) m (by omega) tail)).mul (
        (r.amp (extractBlock (2 * m) m (by omega) tail)).mul (
        (r.amp (extractBlock (3 * m) m (by omega) tail)).mul
        (r.amp (extractBlock (4 * m) m (by omega) tail)))))))
    (proj : ZSqrt2 → Int) (hproj0 : proj ZSqrt2.zero = 0) :
    sumOverInt (m * 5 + 5) (fun bs => if bs.get ⟨4, by omega⟩ then 0 else proj (Z8.norm (f bs))) =
    sumOverInt m (fun y0 => sumOverInt m (fun y1 => sumOverInt m (fun y2 =>
      sumOverInt m (fun y3 => sumOverInt m (fun y4 =>
        if maj5Bool (y0.get out) (y1.get out) (y2.get out) (y3.get out) (y4.get out)
        then 0
        else proj ((Z8.norm (r.amp y0)).mul ((Z8.norm (r.amp y1)).mul ((Z8.norm (r.amp y2)).mul
                   ((Z8.norm (r.amp y3)).mul (Z8.norm (r.amp y4))))))))))) := by
  let val : Bits (m * 5) → Int := fun tail =>
    proj ((Z8.norm (r.amp (extractBlock (0 * m) m (by omega) tail))).mul (
          (Z8.norm (r.amp (extractBlock (1 * m) m (by omega) tail))).mul (
          (Z8.norm (r.amp (extractBlock (2 * m) m (by omega) tail))).mul (
          (Z8.norm (r.amp (extractBlock (3 * m) m (by omega) tail))).mul
          (Z8.norm (r.amp (extractBlock (4 * m) m (by omega) tail)))))))
  have hstep1 : sumOverInt (m * 5 + 5) (fun bs => if bs.get ⟨4, by omega⟩ then 0 else proj (Z8.norm (f bs))) =
      sumOverInt (m * 5 + 5) (fun bs =>
        if bs.get ⟨4, by omega⟩ then 0 else
          match bs with
          | .cons s0 (.cons s1 (.cons s2 (.cons t (.cons out' tail)))) =>
            if maj5Inv (tail.get ⟨5 + 0 * m + out.val - 5, by omega⟩)
                (tail.get ⟨5 + 1 * m + out.val - 5, by omega⟩)
                (tail.get ⟨5 + 2 * m + out.val - 5, by omega⟩)
                (tail.get ⟨5 + 3 * m + out.val - 5, by omega⟩)
                (tail.get ⟨5 + 4 * m + out.val - 5, by omega⟩) (s0, s1, s2, t, out') =
              (false, false, false, false, false)
            then val tail else 0) := by
    apply sumOverInt_congr; intro bs
    cases bs with | cons s0 r1 => cases r1 with | cons s1 r2 =>
    cases r2 with | cons s2 r3 => cases r3 with | cons t r4 =>
    cases r4 with | cons out' tail =>
    cases out'
    · change proj (Z8.norm (f (head5 (s0, s1, s2, t, false) tail))) =
        if maj5Inv (tail.get ⟨5 + 0 * m + out.val - 5, by omega⟩)
            (tail.get ⟨5 + 1 * m + out.val - 5, by omega⟩)
            (tail.get ⟨5 + 2 * m + out.val - 5, by omega⟩)
            (tail.get ⟨5 + 3 * m + out.val - 5, by omega⟩)
            (tail.get ⟨5 + 4 * m + out.val - 5, by omega⟩) (s0, s1, s2, t, false) =
          (false, false, false, false, false) then val tail else 0
      rw [hf (s0, s1, s2, t, false) tail]
      split
      · simp only [Z8.one_mul, Z8.norm_mul, val]
      · simp only [Z8.zero_mul, Z8.norm_zero, hproj0]
    · rfl
  have hhd := sumOverInt_head5_reject ⟨5 + 0 * m + out.val, by omega⟩ ⟨5 + 1 * m + out.val, by omega⟩
    ⟨5 + 2 * m + out.val, by omega⟩ ⟨5 + 3 * m + out.val, by omega⟩ ⟨5 + 4 * m + out.val, by omega⟩
    (by simp only; omega) (by simp only; omega) (by simp only; omega) (by simp only; omega) (by simp only; omega) val
  dsimp only at hhd
  rw [hstep1.trans hhd, sumOverInt_fiveBlocks]
  apply sumOverInt_congr; intro y0; apply sumOverInt_congr; intro y1
  apply sumOverInt_congr; intro y2; apply sumOverInt_congr; intro y3
  apply sumOverInt_congr; intro y4
  have ⟨hb0, hb1, hb2, hb3, hb4⟩ := extractBlock_fiveAppend y0 y1 y2 y3 y4
  have hGetOut : ∀ (k : Nat) (hk : k < 5) (tail : Bits (m * 5)),
      tail.get ⟨5 + k * m + out.val - 5, by
        have : k * m ≤ 4 * m := Nat.mul_le_mul_right m (by omega); omega⟩ =
      (extractBlock (k * m) m (by
        have : k * m ≤ 4 * m := Nat.mul_le_mul_right m (by omega); omega) tail).get out := by
    intro k hk tail; rw [extractBlock_get]; congr 1; ext; simp only; omega
  simp only [val, hGetOut 0 (by omega), hGetOut 1 (by omega), hGetOut 2 (by omega),
    hGetOut 3 (by omega), hGetOut 4 (by omega), hb0, hb1, hb2, hb3, hb4]

private def fiveCopyMaj5Std (m : Nat) (out : Fin m) : List (QGate (m * 5 + 5)) :=
  maj5Gates (by omega)
    ⟨5 + 0 * m + out.val, by omega⟩ ⟨5 + 1 * m + out.val, by omega⟩
    ⟨5 + 2 * m + out.val, by omega⟩ ⟨5 + 3 * m + out.val, by omega⟩
    ⟨5 + 4 * m + out.val, by omega⟩
    (by simp only; omega) (by simp only; omega) (by simp only; omega) (by simp only; omega) (by simp only; omega)

private theorem fiveCopy_stF_amp {m : Nat} (r : CTState m) (out : Fin m)
    (st5' : CTState (m * 5 + 5))
    (hamp : ∀ bs, st5'.amp bs =
      (headZero (by omega) bs).mul (
        (r.amp (extractBlock (5 + 0 * m) m (by omega) bs)).mul (
        (r.amp (extractBlock (5 + 1 * m) m (by omega) bs)).mul (
        (r.amp (extractBlock (5 + 2 * m) m (by omega) bs)).mul (
        (r.amp (extractBlock (5 + 3 * m) m (by omega) bs)).mul
        (r.amp (extractBlock (5 + 4 * m) m (by omega) bs))))))) :
    ∀ p tail, (evalQGatesToCT (fiveCopyMaj5Std m out) st5').amp (head5 p tail) =
      (if maj5Inv (tail.get ⟨5 + 0 * m + out.val - 5, by omega⟩)
          (tail.get ⟨5 + 1 * m + out.val - 5, by omega⟩)
          (tail.get ⟨5 + 2 * m + out.val - 5, by omega⟩)
          (tail.get ⟨5 + 3 * m + out.val - 5, by omega⟩)
          (tail.get ⟨5 + 4 * m + out.val - 5, by omega⟩) p =
        (false, false, false, false, false) then Z8.one else Z8.zero).mul (
        (r.amp (extractBlock (0 * m) m (by omega) tail)).mul (
        (r.amp (extractBlock (1 * m) m (by omega) tail)).mul (
        (r.amp (extractBlock (2 * m) m (by omega) tail)).mul (
        (r.amp (extractBlock (3 * m) m (by omega) tail)).mul
        (r.amp (extractBlock (4 * m) m (by omega) tail)))))) := by
  intro p tail
  have hEB5 : ∀ (k : Nat) (hk : k < 5) (p' : Bool × Bool × Bool × Bool × Bool),
      extractBlock (5 + k * m) m (by
        have : k * m ≤ 4 * m := Nat.mul_le_mul_right m (by omega); omega) (head5 p' tail) =
      extractBlock (k * m) m (by
        have : k * m ≤ 4 * m := Nat.mul_le_mul_right m (by omega); omega) tail := by
    intro k hk p'
    apply bits_ext; intro j
    rw [extractBlock_get, extractBlock_get, head5_get_ge5 _ _ _ (by simp only; omega)]
    congr 1; ext; simp only; omega
  have hHZ : ∀ (p' : Bool × Bool × Bool × Bool × Bool),
      headZero (by omega) (head5 p' tail) =
        if p' = (false, false, false, false, false) then Z8.one else Z8.zero := by
    intro ⟨a, b, c', d, e⟩
    simp only [headZero, head5]
    cases a <;> cases b <;> cases c' <;> cases d <;> cases e <;> rfl
  unfold fiveCopyMaj5Std
  rw [(evalQGatesToCT_maj5Gates _ _ _ _ _ _ _ _ _ _ st5' p tail).1, hamp, hHZ,
      hEB5 0 (by omega), hEB5 1 (by omega), hEB5 2 (by omega), hEB5 3 (by omega), hEB5 4 (by omega)]

private theorem weights_fiveCopy_from_amp {m : Nat} (r : CTState m) (out : Fin m)
    (stF : CTState (m * 5 + 5))
    (hf : ∀ p tail, stF.amp (head5 p tail) =
      (if maj5Inv (tail.get ⟨5 + 0 * m + out.val - 5, by omega⟩)
          (tail.get ⟨5 + 1 * m + out.val - 5, by omega⟩)
          (tail.get ⟨5 + 2 * m + out.val - 5, by omega⟩)
          (tail.get ⟨5 + 3 * m + out.val - 5, by omega⟩)
          (tail.get ⟨5 + 4 * m + out.val - 5, by omega⟩) p =
        (false, false, false, false, false) then Z8.one else Z8.zero).mul (
        (r.amp (extractBlock (0 * m) m (by omega) tail)).mul (
        (r.amp (extractBlock (1 * m) m (by omega) tail)).mul (
        (r.amp (extractBlock (2 * m) m (by omega) tail)).mul (
        (r.amp (extractBlock (3 * m) m (by omega) tail)).mul
        (r.amp (extractBlock (4 * m) m (by omega) tail))))))) :
    let P := acceptWeightCT r out
    let Q := rejectWeightCT r out
    acceptWeightCT stF ⟨4, by omega⟩ =
      (((P.pow 3).mul (Q.pow 2)).smul 10).add ((((P.pow 4).mul Q).smul 5).add (P.pow 5)) ∧
    rejectWeightCT stF ⟨4, by omega⟩ =
      (((Q.pow 3).mul (P.pow 2)).smul 10).add ((((Q.pow 4).mul P).smul 5).add (Q.pow 5)) := by
  intro P Q
  have hP : sumZSqrt2 (fun y => if y.get out = true then Z8.norm (r.amp y) else ZSqrt2.zero) = P := by
    simp only [P, acceptWeightCT, sumZSqrt2, ZSqrt2.mk.injEq, Z8.norm, ZSqrt2.zero]
    exact ⟨sumOverInt_congr fun y => by cases y.get out <;> rfl,
           sumOverInt_congr fun y => by cases y.get out <;> rfl⟩
  have hQ : sumZSqrt2 (fun y => if y.get out = true then ZSqrt2.zero else Z8.norm (r.amp y)) = Q := by
    simp only [Q, rejectWeightCT, sumZSqrt2, ZSqrt2.mk.injEq, Z8.norm, ZSqrt2.zero]
    exact ⟨sumOverInt_congr fun y => by cases y.get out <;> rfl,
           sumOverInt_congr fun y => by cases y.get out <;> rfl⟩
  refine ⟨?_, ?_⟩
  · have hacc := sumZSqrt2_maj5_accept (fun y => Z8.norm (r.amp y)) (fun y => y.get out)
    rw [hP, hQ] at hacc; rw [← hacc]
    simp only [acceptWeightCT, sumZSqrt2, ZSqrt2.mk.injEq]
    refine ⟨?_, ?_⟩
    · refine (fiveCopy_proj_accept_aux r out stF.amp hf ZSqrt2.r rfl).trans ?_
      apply sumOverInt_congr; intro y0; apply sumOverInt_congr; intro y1
      apply sumOverInt_congr; intro y2; apply sumOverInt_congr; intro y3
      apply sumOverInt_congr; intro y4
      cases maj5Bool (y0.get out) (y1.get out) (y2.get out) (y3.get out) (y4.get out) <;> rfl
    · refine (fiveCopy_proj_accept_aux r out stF.amp hf ZSqrt2.i rfl).trans ?_
      apply sumOverInt_congr; intro y0; apply sumOverInt_congr; intro y1
      apply sumOverInt_congr; intro y2; apply sumOverInt_congr; intro y3
      apply sumOverInt_congr; intro y4
      cases maj5Bool (y0.get out) (y1.get out) (y2.get out) (y3.get out) (y4.get out) <;> rfl
  · have hrej := sumZSqrt2_maj5_reject (fun y => Z8.norm (r.amp y)) (fun y => y.get out)
    rw [hP, hQ] at hrej; rw [← hrej]
    simp only [rejectWeightCT, sumZSqrt2, ZSqrt2.mk.injEq]
    refine ⟨?_, ?_⟩
    · refine (fiveCopy_proj_reject_aux r out stF.amp hf ZSqrt2.r rfl).trans ?_
      apply sumOverInt_congr; intro y0; apply sumOverInt_congr; intro y1
      apply sumOverInt_congr; intro y2; apply sumOverInt_congr; intro y3
      apply sumOverInt_congr; intro y4
      cases maj5Bool (y0.get out) (y1.get out) (y2.get out) (y3.get out) (y4.get out) <;> rfl
    · refine (fiveCopy_proj_reject_aux r out stF.amp hf ZSqrt2.i rfl).trans ?_
      apply sumOverInt_congr; intro y0; apply sumOverInt_congr; intro y1
      apply sumOverInt_congr; intro y2; apply sumOverInt_congr; intro y3
      apply sumOverInt_congr; intro y4
      cases maj5Bool (y0.get out) (y1.get out) (y2.get out) (y3.get out) (y4.get out) <;> rfl

private theorem weights_fiveCopy_maj5_gen {m M : Nat} (hEq : M = m * 5 + 5)
    (r : CTState m) (out : Fin m) (st5' : CTState M)
    (hamp : ∀ bs, st5'.amp bs =
      (headZero (by omega) bs).mul (
        (r.amp (extractBlock (5 + 0 * m) m (by omega) bs)).mul (
        (r.amp (extractBlock (5 + 1 * m) m (by omega) bs)).mul (
        (r.amp (extractBlock (5 + 2 * m) m (by omega) bs)).mul (
        (r.amp (extractBlock (5 + 3 * m) m (by omega) bs)).mul
        (r.amp (extractBlock (5 + 4 * m) m (by omega) bs)))))))
    (hH : st5'.hadamards = 5 * r.hadamards)
    (maj : List (QGate M))
    (hmaj : maj = maj5Gates (by omega)
      ⟨5 + 0 * m + out.val, by omega⟩ ⟨5 + 1 * m + out.val, by omega⟩
      ⟨5 + 2 * m + out.val, by omega⟩ ⟨5 + 3 * m + out.val, by omega⟩
      ⟨5 + 4 * m + out.val, by omega⟩
      (by simp only; omega) (by simp only; omega) (by simp only; omega) (by simp only; omega) (by simp only; omega)) :
    let P := acceptWeightCT r out
    let Q := rejectWeightCT r out
    let stF := evalQGatesToCT maj st5'
    acceptWeightCT stF ⟨4, by omega⟩ =
      (((P.pow 3).mul (Q.pow 2)).smul 10).add ((((P.pow 4).mul Q).smul 5).add (P.pow 5)) ∧
    rejectWeightCT stF ⟨4, by omega⟩ =
      (((Q.pow 3).mul (P.pow 2)).smul 10).add ((((Q.pow 4).mul P).smul 5).add (Q.pow 5)) ∧
    stF.hadamards = 5 * r.hadamards := by
  subst hEq
  intro P Q stF
  have hstF : stF = evalQGatesToCT (fiveCopyMaj5Std m out) st5' := by
    dsimp only [stF]; rw [hmaj]; rfl
  have hW := weights_fiveCopy_from_amp r out (evalQGatesToCT (fiveCopyMaj5Std m out) st5')
    (fiveCopy_stF_amp r out st5' hamp)
  rw [hstF]
  refine ⟨hW.1, hW.2, ?_⟩
  exact hH

/-- Exact 5-copy majority accept/reject weights on `stFinal = evalQGatesToCT (fiveCopyMaj5Gates c) st5`. -/
theorem weights_fiveCopy_maj5 {n : Nat} (c : CTCircuit n) (x : Bits n) :
    let st5 := evalCTGates (fiveCopyCTGates c) (ctBasisState (fiveCopyInitBits c.ancillas x))
    let stFinal := evalQGatesToCT (fiveCopyMaj5Gates c) st5
    let P := acceptWeightCT (runCT c x) c.output
    let Q := rejectWeightCT (runCT c x) c.output
    acceptWeightCT stFinal ⟨4, by omega⟩ =
      (((P.pow 3).mul (Q.pow 2)).smul 10).add ((((P.pow 4).mul Q).smul 5).add (P.pow 5)) ∧
    rejectWeightCT stFinal ⟨4, by omega⟩ =
      (((Q.pow 3).mul (P.pow 2)).smul 10).add ((((Q.pow 4).mul P).smul 5).add (Q.pow 5)) ∧
    stFinal.hadamards = 5 * (runCT c x).hadamards :=
  let hfive := evalCTGates_fiveCopy c x
  weights_fiveCopy_maj5_gen (by omega) (runCT c x) c.output _ hfive.1 hfive.2 (fiveCopyMaj5Gates c) rfl

/-- Exact end-to-end simulation of `runQuantum (compileCTToQ c) x`. -/
theorem runQuantum_compileCTToQ {n : Nat} (c : CTCircuit n) (x : Bits n) :
    ∃ k : Nat,
      runQuantum (compileCTToQ c) x =
        scaleQState k (phaseEncode (evalQGatesToCT (fiveCopyMaj5Gates c)
          (evalCTGates (fiveCopyCTGates c) (ctBasisState (fiveCopyInitBits c.ancillas x))))) := by
  unfold runQuantum compileCTToQ
  simp only [evalQGates_append]
  have hpad : x.padZeros ((4 * n + 5 * c.ancillas + 5) + 2) =
      .cons false (.cons false (x.padZeros (4 * n + 5 * c.ancillas + 5))) := rfl
  rw [hpad, evalQGates_fanOutAll]
  change ∃ k, evalQGates ((fiveCopyMaj5Gates c).map liftPermToPhase)
      (evalQGates (simCTGates (fiveCopyCTGates c))
        (applyQGate (.h ⟨1, by omega⟩) (basisState (.cons false (.cons false (fiveCopyInitBits c.ancillas x)))))) = _
  rw [phaseEncode_init]
  obtain ⟨k, hk⟩ := evalQGates_simCTGates (fiveCopyCTGates c) (ctBasisState (fiveCopyInitBits c.ancillas x))
  refine ⟨k, ?_⟩
  rw [hk, evalQGates_scale, evalQGates_liftPermToPhase]

/-- Helper: `P⁵ + 5 P⁴ Q + 10 P³ Q² + 10 Q³ P² + 5 Q⁴ P + Q⁵ = (P + Q)⁵`. -/
private theorem zsqrt2_maj5_sum (P Q : ZSqrt2) (D : Int) (hPQ : P.add Q = ⟨D, 0⟩) :
    let P5 := (((P.pow 3).mul (Q.pow 2)).smul 10).add ((((P.pow 4).mul Q).smul 5).add (P.pow 5))
    let Q5 := (((Q.pow 3).mul (P.pow 2)).smul 10).add ((((Q.pow 4).mul P).smul 5).add (Q.pow 5))
    P5.r + Q5.r = D ^ 5 ∧ P5.i + Q5.i = 0 := by
  have hPr : P.r + Q.r = D := by have := congrArg ZSqrt2.r hPQ; simpa [ZSqrt2.add] using this
  have hPi : P.i + Q.i = 0 := by have := congrArg ZSqrt2.i hPQ; simpa [ZSqrt2.add] using this
  have hQr : Q.r = D - P.r := by omega
  have hQi : Q.i = -P.i := by omega
  simp only [ZSqrt2.pow, ZSqrt2.mul, ZSqrt2.add, ZSqrt2.smul, hQr, hQi]
  refine ⟨by grind, by grind⟩

/-- Helper: `P⁵ + 5 P⁴ Q + 10 P³ Q²` matches the `maj5_amplify_zsqrt2` expression. -/
private theorem zsqrt2_maj5_eq_amplify (P Q : ZSqrt2) :
    let P5 := (((P.pow 3).mul (Q.pow 2)).smul 10).add ((((P.pow 4).mul Q).smul 5).add (P.pow 5))
    let P2 := P.mul P
    let P3 := P2.mul P
    let P4 := P3.mul P
    let P5' := P4.mul P
    let Q2 := Q.mul Q
    P5 = ((P3.mul Q2).smul 10).add (((P4.mul Q).smul 5).add P5') := by
  simp only [ZSqrt2.pow, ZSqrt2.mul, ZSqrt2.add, ZSqrt2.smul, ZSqrt2.mk.injEq]
  refine ⟨by grind, by grind⟩

/-- Direction 2 YES soundness: if `c` accepts `x` (`≥ 2/3`), then `compileCTToQ c` accepts `x` (`≥ 2/3`). -/
theorem compileCTToQ_accepts {n : Nat} (c : CTCircuit n) (x : Bits n)
    (hacc : acceptsCT (runCT c x) c.output) :
    accepts (runQuantum (compileCTToQ c) x) (compileCTToQ c).output := by
  obtain ⟨k, hk⟩ := runQuantum_compileCTToQ c x
  let st5 := evalCTGates (fiveCopyCTGates c) (ctBasisState (fiveCopyInitBits c.ancillas x))
  let stF := evalQGatesToCT (fiveCopyMaj5Gates c) st5
  have ⟨hP5, _, hH⟩ := weights_fiveCopy_maj5 c x
  let P := acceptWeightCT (runCT c x) c.output
  let Q := rejectWeightCT (runCT c x) c.output
  let D : Int := (2 : Int) ^ (runCT c x).hadamards
  have hPQ : P.add Q = ⟨D, 0⟩ := by
    have htot := totalWeightCT_runCT c x
    have hsplit : P.add Q = totalWeightCT (runCT c x) := by
      simp only [P, Q, acceptWeightCT, rejectWeightCT, totalWeightCT, ZSqrt2.add, ZSqrt2.mk.injEq]
      refine ⟨?_, ?_⟩
      · rw [← sumOverInt_add]; apply sumOverInt_congr; intro bs; cases bs.get c.output <;> simp
      · rw [← sumOverInt_add]; apply sumOverInt_congr; intro bs; cases bs.get c.output <;> simp
    rw [hsplit, htot]; simp [D, ZSqrt2.ofInt]
  -- From acceptsCT: (3*P - 2*D).nonneg => (P - 2*Q).nonneg!
  have hP2Q : (P.sub (Q.smul 2)).nonneg := by
    have hsub : P.sub (Q.smul 2) = (P.smul 3).sub ⟨2 * D, 0⟩ := by
      have hPr : P.r + Q.r = D := by have := congrArg ZSqrt2.r hPQ; simpa [ZSqrt2.add] using this
      have hPi : P.i + Q.i = 0 := by have := congrArg ZSqrt2.i hPQ; simpa [ZSqrt2.add] using this
      simp only [ZSqrt2.sub, ZSqrt2.smul, ZSqrt2.mk.injEq]
      refine ⟨by omega, by omega⟩
    rw [hsub]; exact hacc
  -- Apply maj5_amplify_zsqrt2!
  have hamp81 := maj5_amplify_zsqrt2 P Q (rejectWeightCT_nonneg' (runCT c x) c.output) hP2Q
  have hP5eq : acceptWeightCT stF ⟨4, by omega⟩ =
      (((((P.mul P).mul P).mul (Q.mul Q)).smul 10).add
       ((((((P.mul P).mul P).mul P).mul Q).smul 5).add
        ((((P.mul P).mul P).mul P).mul P))) := by
    rw [hP5, zsqrt2_maj5_eq_amplify]
  dsimp only at hamp81
  have hD5 : (((P.add Q).mul (P.add Q)).mul ((P.add Q).mul (P.add Q))).mul (P.add Q) = ⟨D ^ 5, 0⟩ := by
    rw [hPQ]; simp only [ZSqrt2.mul, ZSqrt2.mk.injEq]; refine ⟨by grind, by grind⟩
  rw [← hP5eq, hD5] at hamp81
  -- Apply ZSqrt2.threshold_5copy!
  have hD5_nn : (0 : Int) ≤ D ^ 5 := by
    have hD_pos : (0 : Int) ≤ D := by
      change (0 : Int) ≤ (2 : Int) ^ (runCT c x).hadamards
      exact Int.pow_nonneg (by omega)
    have h5 : D ^ 5 = D * (D * (D * (D * D))) := by grind
    rw [h5]
    exact Int.mul_nonneg hD_pos (Int.mul_nonneg hD_pos (Int.mul_nonneg hD_pos (Int.mul_nonneg hD_pos hD_pos)))
  have hconj := acceptWeightCT_conj_nonneg' stF ⟨4, by omega⟩
  have hR_nn : 0 ≤ (acceptWeightCT stF ⟨4, by omega⟩).r := by
    have hnn := acceptWeightCT_nonneg' stF ⟨4, by omega⟩
    dsimp only [ZSqrt2.nonneg] at hnn hconj
    rcases hnn with ⟨hr, _⟩ | ⟨hr, _, _⟩ | ⟨hr, hi, h2⟩
    · exact hr
    · exact hr
    · rcases hconj with ⟨hr', _⟩ | ⟨hr', _, _⟩ | ⟨_, hi', _⟩
      · exact hr'
      · exact hr'
      · have h0 : (acceptWeightCT stF ⟨4, by omega⟩).i = 0 := by omega
        rw [h0] at h2
        have hpos : (acceptWeightCT stF ⟨4, by omega⟩).r * (acceptWeightCT stF ⟨4, by omega⟩).r ≥ 1 := by
          have := Int.mul_pos (show 0 < -(acceptWeightCT stF ⟨4, by omega⟩).r by omega) (show 0 < -(acceptWeightCT stF ⟨4, by omega⟩).r by omega)
          grind
        omega
  have h81 : (⟨81 * (acceptWeightCT stF ⟨4, by omega⟩).r - 64 * D ^ 5,
               81 * (acceptWeightCT stF ⟨4, by omega⟩).i⟩ : ZSqrt2).nonneg := by
    simpa [ZSqrt2.sub, ZSqrt2.smul] using hamp81
  have h32 : 2 * D ^ 5 ≤ 3 * ((acceptWeightCT stF ⟨4, by omega⟩).r + (acceptWeightCT stF ⟨4, by omega⟩).i) :=
    ZSqrt2.threshold_5copy hR_nn hD5_nn h81 hconj
  -- Translate back to accepts (compileCTToQ c) x!
  unfold accepts
  have hW : (acceptWeight (runQuantum (compileCTToQ c) x) (compileCTToQ c).output : Int) =
      (2 : Int) ^ (2 * k) * (2 * ((acceptWeightCT stF ⟨4, by omega⟩).r + (acceptWeightCT stF ⟨4, by omega⟩).i)) := by
    rw [hk]
    change (acceptWeight (scaleQState k (phaseEncode stF)) ⟨4 + 2, by omega⟩ : Int) = _
    rw [acceptWeight_scaleQState, acceptWeight_phaseEncode stF ⟨4, by omega⟩]
  have hHad : (runQuantum (compileCTToQ c) x).hadamards = 5 * (runCT c x).hadamards + 1 + 2 * k := by
    rw [hk]; simp only [scaleQState, phaseEncode, hH]
  have hPow : ((2 ^ (runQuantum (compileCTToQ c) x).hadamards : Nat) : Int) =
      (2 : Int) ^ (2 * k) * (2 * D ^ 5) := by
    rw [hHad]
    push_cast
    have hD5p : D ^ 5 = (2 : Int) ^ (5 * (runCT c x).hadamards) := by
      dsimp only [D]; rw [← Int.pow_mul]; congr 1; omega
    rw [hD5p, Int.pow_add, Int.pow_add, Int.pow_one]; grind
  have h2k_nn : (0 : Int) ≤ (2 : Int) ^ (2 * k) := Int.pow_nonneg (by omega)
  have hgoalInt : 2 * ((2 ^ (runQuantum (compileCTToQ c) x).hadamards : Nat) : Int) ≤
      3 * (acceptWeight (runQuantum (compileCTToQ c) x) (compileCTToQ c).output : Int) := by
    rw [hW, hPow]
    have := Int.mul_le_mul_of_nonneg_left h32 (show (0 : Int) ≤ 2 * (2 : Int) ^ (2 * k) by omega)
    grind
  omega

/-- Direction 2 NO soundness: if `c` rejects `x` (`≤ 1/3`), then `compileCTToQ c` rejects `x` (`≤ 1/3`). -/
theorem compileCTToQ_rejects {n : Nat} (c : CTCircuit n) (x : Bits n)
    (hrej : rejectsCT (runCT c x) c.output) :
    rejects (runQuantum (compileCTToQ c) x) (compileCTToQ c).output := by
  obtain ⟨k, hk⟩ := runQuantum_compileCTToQ c x
  let st5 := evalCTGates (fiveCopyCTGates c) (ctBasisState (fiveCopyInitBits c.ancillas x))
  let stF := evalQGatesToCT (fiveCopyMaj5Gates c) st5
  have ⟨hP5, hQ5, hH⟩ := weights_fiveCopy_maj5 c x
  let P := acceptWeightCT (runCT c x) c.output
  let Q := rejectWeightCT (runCT c x) c.output
  let D : Int := (2 : Int) ^ (runCT c x).hadamards
  have hPQ : P.add Q = ⟨D, 0⟩ := by
    have htot := totalWeightCT_runCT c x
    have hsplit : P.add Q = totalWeightCT (runCT c x) := by
      simp only [P, Q, acceptWeightCT, rejectWeightCT, totalWeightCT, ZSqrt2.add, ZSqrt2.mk.injEq]
      refine ⟨?_, ?_⟩
      · rw [← sumOverInt_add]; apply sumOverInt_congr; intro bs; cases bs.get c.output <;> simp
      · rw [← sumOverInt_add]; apply sumOverInt_congr; intro bs; cases bs.get c.output <;> simp
    rw [hsplit, htot]; simp [D, ZSqrt2.ofInt]
  have hQP : Q.add P = ⟨D, 0⟩ := by
    rw [← hPQ]; simp only [ZSqrt2.add, ZSqrt2.mk.injEq]; refine ⟨by omega, by omega⟩
  -- From rejectsCT: (D - 3*P).nonneg => (Q - 2*P).nonneg!
  have hQ2P : (Q.sub (P.smul 2)).nonneg := by
    have hsub : Q.sub (P.smul 2) = (⟨D, 0⟩ : ZSqrt2).sub (P.smul 3) := by
      have hPr : P.r + Q.r = D := by have := congrArg ZSqrt2.r hPQ; simpa [ZSqrt2.add] using this
      have hPi : P.i + Q.i = 0 := by have := congrArg ZSqrt2.i hPQ; simpa [ZSqrt2.add] using this
      simp only [ZSqrt2.sub, ZSqrt2.smul, ZSqrt2.mk.injEq]
      refine ⟨by omega, by omega⟩
    rw [hsub]; exact hrej
  -- Apply maj5_amplify_zsqrt2 with (Q, P) swapped!
  have hamp81 := maj5_amplify_zsqrt2 Q P (acceptWeightCT_nonneg' (runCT c x) c.output) hQ2P
  have hQ5eq : rejectWeightCT stF ⟨4, by omega⟩ =
      (((((Q.mul Q).mul Q).mul (P.mul P)).smul 10).add
       ((((((Q.mul Q).mul Q).mul Q).mul P).smul 5).add
        ((((Q.mul Q).mul Q).mul Q).mul Q))) := by
    rw [hQ5, zsqrt2_maj5_eq_amplify]
  dsimp only at hamp81
  have hD5 : (((Q.add P).mul (Q.add P)).mul ((Q.add P).mul (Q.add P))).mul (Q.add P) = ⟨D ^ 5, 0⟩ := by
    rw [hQP]; simp only [ZSqrt2.mul, ZSqrt2.mk.injEq]; refine ⟨by grind, by grind⟩
  rw [← hQ5eq, hD5] at hamp81
  have hD5_nn : (0 : Int) ≤ D ^ 5 := by
    have hD_pos : (0 : Int) ≤ D := Int.pow_nonneg (by omega)
    have h5 : D ^ 5 = D * (D * (D * (D * D))) := by grind
    rw [h5]
    exact Int.mul_nonneg hD_pos (Int.mul_nonneg hD_pos (Int.mul_nonneg hD_pos (Int.mul_nonneg hD_pos hD_pos)))
  have hconj := rejectWeightCT_conj_nonneg' stF ⟨4, by omega⟩
  have hR_nn : 0 ≤ (rejectWeightCT stF ⟨4, by omega⟩).r := by
    have hnn := rejectWeightCT_nonneg' stF ⟨4, by omega⟩
    dsimp only [ZSqrt2.nonneg] at hnn hconj
    rcases hnn with ⟨hr, _⟩ | ⟨hr, _, _⟩ | ⟨hr, hi, h2⟩
    · exact hr
    · exact hr
    · rcases hconj with ⟨hr', _⟩ | ⟨hr', _, _⟩ | ⟨_, hi', _⟩
      · exact hr'
      · exact hr'
      · have h0 : (rejectWeightCT stF ⟨4, by omega⟩).i = 0 := by omega
        rw [h0] at h2
        have hpos : (rejectWeightCT stF ⟨4, by omega⟩).r * (rejectWeightCT stF ⟨4, by omega⟩).r ≥ 1 := by
          have := Int.mul_pos (show 0 < -(rejectWeightCT stF ⟨4, by omega⟩).r by omega) (show 0 < -(rejectWeightCT stF ⟨4, by omega⟩).r by omega)
          grind
        omega
  have h81 : (⟨81 * (rejectWeightCT stF ⟨4, by omega⟩).r - 64 * D ^ 5,
               81 * (rejectWeightCT stF ⟨4, by omega⟩).i⟩ : ZSqrt2).nonneg := by
    simpa [ZSqrt2.sub, ZSqrt2.smul] using hamp81
  have h32Q : 2 * D ^ 5 ≤ 3 * ((rejectWeightCT stF ⟨4, by omega⟩).r + (rejectWeightCT stF ⟨4, by omega⟩).i) :=
    ZSqrt2.threshold_5copy hR_nn hD5_nn h81 hconj
  have ⟨hSumR, hSumI⟩ := zsqrt2_maj5_sum P Q D hPQ
  have hP5' : acceptWeightCT stF ⟨4, by omega⟩ = (((P.pow 3).mul (Q.pow 2)).smul 10).add ((((P.pow 4).mul Q).smul 5).add (P.pow 5)) := hP5
  have hQ5' : rejectWeightCT stF ⟨4, by omega⟩ = (((Q.pow 3).mul (P.pow 2)).smul 10).add ((((Q.pow 4).mul P).smul 5).add (Q.pow 5)) := hQ5
  rw [← hP5', ← hQ5'] at hSumR hSumI
  have h31P : 3 * ((acceptWeightCT stF ⟨4, by omega⟩).r + (acceptWeightCT stF ⟨4, by omega⟩).i) ≤ D ^ 5 := by
    omega
  unfold rejects
  have hW : (acceptWeight (runQuantum (compileCTToQ c) x) (compileCTToQ c).output : Int) =
      (2 : Int) ^ (2 * k) * (2 * ((acceptWeightCT stF ⟨4, by omega⟩).r + (acceptWeightCT stF ⟨4, by omega⟩).i)) := by
    rw [hk]
    change (acceptWeight (scaleQState k (phaseEncode stF)) ⟨4 + 2, by omega⟩ : Int) = _
    rw [acceptWeight_scaleQState, acceptWeight_phaseEncode stF ⟨4, by omega⟩]
  have hHad : (runQuantum (compileCTToQ c) x).hadamards = 5 * (runCT c x).hadamards + 1 + 2 * k := by
    rw [hk]; simp only [scaleQState, phaseEncode, hH]
  have hPow : ((2 ^ (runQuantum (compileCTToQ c) x).hadamards : Nat) : Int) =
      (2 : Int) ^ (2 * k) * (2 * D ^ 5) := by
    rw [hHad]
    push_cast
    have hD5p : D ^ 5 = (2 : Int) ^ (5 * (runCT c x).hadamards) := by
      dsimp only [D]; rw [← Int.pow_mul]; congr 1; omega
    rw [hD5p, Int.pow_add, Int.pow_add, Int.pow_one]; grind
  have h2k_nn : (0 : Int) ≤ (2 : Int) ^ (2 * k) := Int.pow_nonneg (by omega)
  have hgoalInt : 3 * (acceptWeight (runQuantum (compileCTToQ c) x) (compileCTToQ c).output : Int) ≤
      ((2 ^ (runQuantum (compileCTToQ c) x).hadamards : Nat) : Int) := by
    rw [hW, hPow]
    have := Int.mul_le_mul_of_nonneg_left h31P (show (0 : Int) ≤ 2 * (2 : Int) ^ (2 * k) by omega)
    grind
  omega

/-- Family-level Direction 2 compiler. -/
def compileFamilyCTToQ (f : CTFamily) : QuantumFamily :=
  fun n => compileCTToQ (f n)

theorem compileFamilyCTToQ_decides (f : CTFamily) (L : Language)
    (hdec : DecidesCT f L) : DecidesQuantum (compileFamilyCTToQ f) L := by
  intro x
  have ⟨h1, h2⟩ := hdec x
  exact ⟨fun hx => compileCTToQ_accepts (f x.length) (Bits.ofList x) (h1 hx),
         fun hx => compileCTToQ_rejects (f x.length) (Bits.ofList x) (h2 hx)⟩


/-! ### Step C: Constructive P-Uniformity of Direction 2 (`d2Compiler` via `RM.polyTime_compose`) -/

section D2Uniformity
open RM

@[local simp] private theorem fin17_zero_eq_mk (k : Nat) (hk : k < 17) : ((0 : Fin 17) = ⟨k, hk⟩) ↔ (0 = k) :=
  ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
@[local simp] private theorem fin17_one_eq_mk (k : Nat) (hk : k < 17) : ((1 : Fin 17) = ⟨k, hk⟩) ↔ (1 = k) :=
  ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
@[local simp] private theorem fin17_mk_eq_zero (k : Nat) (hk : k < 17) : ((⟨k, hk⟩ : Fin 17) = 0) ↔ (k = 0) :=
  ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
@[local simp] private theorem fin17_mk_eq_one (k : Nat) (hk : k < 17) : ((⟨k, hk⟩ : Fin 17) = 1) ↔ (k = 1) :=
  ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩

private abbrev d2N   : Fin 17 := 0
private abbrev d2Anc : Fin 17 := 1
private abbrev d2Out : Fin 17 := ⟨2,  by decide⟩
private abbrev d2M   : Fin 17 := ⟨3,  by decide⟩
private abbrev d2Off : Fin 17 := ⟨4,  by decide⟩
private abbrev d2A   : Fin 17 := ⟨5,  by decide⟩
private abbrev d2B   : Fin 17 := ⟨6,  by decide⟩
private abbrev d2Idx : Fin 17 := ⟨7,  by decide⟩
private abbrev d2Src : Fin 17 := ⟨8,  by decide⟩
private abbrev d2Dst : Fin 17 := ⟨9,  by decide⟩
private abbrev d2G   : Fin 17 := ⟨10, by decide⟩
private abbrev d2Tmp : Fin 17 := ⟨11, by decide⟩
private abbrev d2Y   : Fin 17 := ⟨12, by decide⟩
private abbrev d2Q   : Fin 17 := ⟨13, by decide⟩
private abbrev d2Bit : Fin 17 := ⟨14, by decide⟩
private abbrev d2T   : Fin 17 := ⟨15, by decide⟩
private abbrev d2F   : Fin 17 := ⟨16, by decide⟩

private def d2Seq : List (Stmt 16) → Stmt 16
  | [] => .skip
  | [s] => s
  | s :: ss => .seq s (d2Seq ss)

private def d2EmitSyms : List OutSym → Stmt 16
  | [] => .skip
  | s :: ss => .seq (.emit s) (d2EmitSyms ss)

private def d2IncN (r : Fin 17) : Nat → Stmt 16
  | 0 => .skip
  | k + 1 => .seq (.inc r) (d2IncN r k)

private def d2EmitNat (x : Fin 17) : Stmt 16 :=
  emitNat x d2Y d2Q d2Bit d2T

private def d2ReadNat (x : Fin 17) : Stmt 16 :=
  readNat x d2Y d2T d2F

private def d2Emit1 (op : OutSym) (x : Fin 17) : Stmt 16 :=
  d2Seq [.emit op, d2EmitNat x, .emit .sep]

private def d2Emit2 (op : OutSym) (x y : Fin 17) : Stmt 16 :=
  d2Seq [.emit op, d2EmitNat x, .emit .sep, d2EmitNat y, .emit .sep]

private def d2Emit1C (op : OutSym) (x : Fin 17) (c : Nat) : Stmt 16 :=
  d2Seq [.emit op, d2EmitNat x, d2EmitSyms (.sep :: (encodeNat c ++ [.sep]))]

private def d2Emit1CC (op : OutSym) (x : Fin 17) (c1 c2 : Nat) : Stmt 16 :=
  d2Seq [.emit op, d2EmitNat x,
    d2EmitSyms (.sep :: (encodeNat c1 ++ (.sep :: (encodeNat c2 ++ [.sep]))))]

private def d2EmitS (x : Fin 17) : Stmt 16 :=
  let h0 := d2EmitSyms (.gH :: (encodeNat 0 ++ [.sep]))
  d2Seq [h0, d2Emit1C .gCNOT x 0, h0, d2Emit1C .gCNOT x 0]

private def d2EmitT (x : Fin 17) : Stmt 16 :=
  let h1 := d2EmitSyms (.gH :: (encodeNat 1 ++ [.sep]))
  d2Seq [h1, d2Emit1CC .gToffoli x 0 1, h1, d2Emit1CC .gToffoli x 1 0, d2Emit1C .gCNOT x 1]

private def d2EmitIncCounter (x : Fin 17) : Stmt 16 :=
  let t534 := d2EmitSyms (.gToffoli :: (encodeNat 5 ++ (.sep :: (encodeNat 3 ++ (.sep :: (encodeNat 4 ++ [.sep]))))))
  d2Seq [d2Emit1CC .gToffoli x 2 5, t534, d2Emit1CC .gToffoli x 2 5,
         d2Emit1CC .gToffoli x 2 3, d2Emit1C .gCNOT x 2]

private def d2FanOutBody : Stmt 16 :=
  d2Seq [d2Emit2 .gCNOT d2Src d2Dst, .inc d2Src, .inc d2Dst, .dec d2Idx]

private def d2FanOutCopyStmt : Stmt 16 :=
  d2Seq [
    clear d2Src, d2IncN d2Src 7,
    copy d2M d2Src d2T, copy d2M d2Src d2T, copy d2M d2Src d2T, copy d2M d2Src d2T,
    copy d2Anc d2Src d2T,
    clear d2Idx, copy d2N d2Idx d2T,
    .whileNZ d2Idx d2FanOutBody
  ]

private def d2GateBody : Stmt 16 :=
  .ifSym (some .gH)
    (d2Seq [.adv, d2ReadNat d2A, copy d2Off d2A d2T, d2Emit1 .gH d2A])
    (.ifSym (some .gCNOT)
      (d2Seq [.adv, d2ReadNat d2A, d2ReadNat d2B, copy d2Off d2A d2T, copy d2Off d2B d2T,
              d2Emit2 .gCNOT d2A d2B])
      (.ifSym (some .gX)
        (d2Seq [.adv, d2ReadNat d2A, copy d2Off d2A d2T, d2EmitS d2A])
        (.ifSym (some .gToffoli)
          (d2Seq [.adv, d2ReadNat d2A, copy d2Off d2A d2T, d2EmitT d2A])
          (.dec d2G))))

private def d2SimPass : Stmt 16 :=
  d2Seq [.inc d2G, .whileNZ d2G d2GateBody]

private def d2SkipHeader : Stmt 16 :=
  d2Seq [.rewind, d2ReadNat d2Tmp, clear d2Tmp, d2ReadNat d2Tmp, clear d2Tmp]

private def d2Header : Stmt 16 :=
  d2Seq [
    .rewind,
    d2ReadNat d2Anc,
    d2ReadNat d2Out,
    copy d2N d2M d2T, copy d2Anc d2M d2T,
    copy d2M d2Tmp d2T, copy d2M d2Tmp d2T, copy d2M d2Tmp d2T, copy d2M d2Tmp d2T,
    copy d2Anc d2Tmp d2T, d2IncN d2Tmp 7,
    d2EmitNat d2Tmp,
    d2EmitSyms (.sep :: (encodeNat 6 ++ [.sep])),
    clear d2Tmp
  ]

private def d2FanOutAllStmt : Stmt 16 :=
  d2Seq [
    d2IncN d2Dst 7, copy d2Anc d2Dst d2T,
    d2FanOutCopyStmt,
    copy d2Anc d2Dst d2T,
    d2FanOutCopyStmt,
    copy d2Anc d2Dst d2T,
    d2FanOutCopyStmt,
    copy d2Anc d2Dst d2T,
    d2FanOutCopyStmt
  ]

private def d2Maj5Stmt : Stmt 16 :=
  let tail2 := d2EmitSyms (
    (.gCNOT :: (encodeNat 4 ++ (.sep :: (encodeNat 6 ++ [.sep])))) ++
    (.gToffoli :: (encodeNat 2 ++ (.sep :: (encodeNat 3 ++ (.sep :: (encodeNat 6 ++ [.sep])))))))
  d2Seq [
    clear d2A, d2IncN d2A 7, copy d2Out d2A d2T,
    d2Emit1C .gCNOT d2A 2,
    copy d2M d2A d2T,
    d2Emit1CC .gToffoli d2A 2 3, d2Emit1C .gCNOT d2A 2,
    copy d2M d2A d2T,
    d2EmitIncCounter d2A,
    copy d2M d2A d2T,
    d2EmitIncCounter d2A,
    copy d2M d2A d2T,
    d2EmitIncCounter d2A,
    tail2
  ]

private def d2CopyStep : Stmt 16 :=
  d2Seq [d2SkipHeader, copy d2M d2Off d2T, d2SimPass]

private def d2Pre : Stmt 16 :=
  d2Seq [d2Header, d2FanOutAllStmt, d2EmitSyms (.gH :: (encodeNat 1 ++ [.sep])), d2IncN d2Off 7]

private def d2Tail : Stmt 16 :=
  d2Seq [d2SimPass, d2CopyStep, d2CopyStep, d2CopyStep, d2CopyStep, d2Maj5Stmt]

private def d2Compiler : Stmt 16 :=
  d2Pre.seq d2Tail

/-- Clean scratch-zero invariant for `d2Compiler`. -/
private def D2Clean (ρ : Regs 16) : Prop :=
  ρ d2Tmp = 0 ∧ ρ d2Y = 0 ∧ ρ d2Q = 0 ∧ ρ d2Bit = 0 ∧ ρ d2T = 0 ∧ ρ d2F = 0

private theorem d2Clean_setR {ρ : Regs 16} (hc : D2Clean ρ) (r : Fin 17) (v : Nat)
    (h1 : r ≠ d2Tmp) (h2 : r ≠ d2Y) (h3 : r ≠ d2Q) (h4 : r ≠ d2Bit) (h5 : r ≠ d2T) (h6 : r ≠ d2F) :
    D2Clean (setR ρ r v) :=
  ⟨by rw [setR_other _ _ h1.symm]; exact hc.1,
   by rw [setR_other _ _ h2.symm]; exact hc.2.1,
   by rw [setR_other _ _ h3.symm]; exact hc.2.2.1,
   by rw [setR_other _ _ h4.symm]; exact hc.2.2.2.1,
   by rw [setR_other _ _ h5.symm]; exact hc.2.2.2.2.1,
   by rw [setR_other _ _ h6.symm]; exact hc.2.2.2.2.2⟩

private theorem d2EmitSyms_runs {w : List OutSym} (ss : List OutSym) (ρ : Regs 16) (p : Nat) :
    Runs w (d2EmitSyms ss) ρ p ρ p (ss.length + 1) ss := by
  induction ss with
  | nil => exact (Runs.skip ρ p).mono (by omega)
  | cons s ss ih =>
    exact (((Runs.emit (w := w) s ρ p).seq ih).mono (by simp; omega)).out (by simp)

private theorem d2IncN_runs {w : List OutSym} (r : Fin 17) (k : Nat) (ρ : Regs 16) (p : Nat) :
    Runs w (d2IncN r k) ρ p (setR ρ r (ρ r + k)) p (k + 1) [] := by
  induction k generalizing ρ with
  | zero =>
    have h0 : setR ρ r (ρ r + 0) = ρ := by
      funext i; by_cases hi : i = r
      · subst hi; simp [setR]
      · simp [setR, hi]
    rw [h0]; exact (Runs.skip ρ p).mono (by omega)
  | succ k ih =>
    have h1 := Runs.inc (w := w) r ρ p
    have h2 := ih (setR ρ r (ρ r + 1))
    have heq : setR (setR ρ r (ρ r + 1)) r (setR ρ r (ρ r + 1) r + k) = setR ρ r (ρ r + (k + 1)) := by
      funext i; by_cases hi : i = r
      · subst hi; simp [setR]; omega
      · simp [setR, hi]
    rw [heq] at h2
    exact ((h1.seq h2).mono (by omega)).out (by simp)

private theorem d2EmitNat_runs {w : List OutSym} (x : Fin 17)
    (hxy : x ≠ d2Y) (hxt : x ≠ d2T) (ρ : Regs 16) (p : Nat) (hc : D2Clean ρ) :
    Runs w (d2EmitNat x) ρ p ρ p (96 * ρ x + 8) (encodeNat (ρ x)) := by
  have h := emitNat_spec (w := w) x d2Y d2Q d2Bit d2T hxy hxt
    (by decide) (by decide) (by decide) (by decide) ρ p hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1
  have hset : setR ρ d2Y 0 = ρ := by
    funext i; by_cases hi : i = d2Y
    · subst hi; simp [setR, hc.2.1]
    · simp [setR, hi]
  rw [hset, hc.2.1] at h
  exact h.mono (by omega)

private theorem d2ReadNat_runs {w : List OutSym} (x : Fin 17)
    (hxy : x ≠ d2Y) (hxt : x ≠ d2T) (hxf : x ≠ d2F)
    (pre rest : List OutSym) (v : Nat)
    (hw : w = pre ++ (encodeNat v ++ OutSym.sep :: rest))
    (ρ : Regs 16) (hc : D2Clean ρ) :
    Runs w (d2ReadNat x) ρ pre.length (setR ρ x v)
      (pre.length + (encodeNatBits v).length + 1)
      (6 * ρ x + 12 + (v + 1) * (31 * (2 * v + 1) + 15) + 6 * (2 * v + 1)) [] := by
  have h := readNat_spec (w := w) x d2Y d2T d2F hxy hxt hxf
    (by decide) (by decide) (by decide) pre rest v hw ρ hc.2.2.2.2.1
  have hset : setR (setR (setR ρ x v) d2Y 0) d2F 0 = setR ρ x v := by
    funext i
    by_cases hf : i = d2F
    · subst hf; simp [setR, hxf.symm, hc.2.2.2.2.2]
    · by_cases hy : i = d2Y
      · subst hy; simp [setR, hf, hxy.symm, hc.2.1]
      · simp [setR, hf, hy]
  rw [hset, hc.2.1, hc.2.2.2.2.2] at h
  have hlen := encodeNatBits_len_le v
  have hpow := encodeNatBits_len_pow v
  have hmul : ((encodeNatBits v).length + 1) * (31 * 2 ^ (encodeNatBits v).length + 15) ≤
      (v + 1) * (31 * (2 * v + 1) + 15) :=
    Nat.mul_le_mul (by omega) (by omega)
  exact h.mono (by omega)

private theorem d2Emit1_runs {w : List OutSym} (op : OutSym) (x : Fin 17)
    (hxy : x ≠ d2Y) (hxt : x ≠ d2T) (ρ : Regs 16) (p : Nat) (hc : D2Clean ρ) :
    Runs w (d2Emit1 op x) ρ p ρ p (96 * ρ x + 10) (op :: (encodeNat (ρ x) ++ [.sep])) :=
  (((Runs.emit (w := w) op ρ p).seq ((d2EmitNat_runs x hxy hxt ρ p hc).seq (Runs.emit .sep ρ p))).mono (by omega)).out (by simp)

private theorem d2Emit2_runs {w : List OutSym} (op : OutSym) (x y : Fin 17)
    (hxy : x ≠ d2Y) (hxt : x ≠ d2T) (hyy : y ≠ d2Y) (hyt : y ≠ d2T)
    (ρ : Regs 16) (p : Nat) (hc : D2Clean ρ) :
    Runs w (d2Emit2 op x y) ρ p ρ p (96 * ρ x + 96 * ρ y + 19)
      (op :: (encodeNat (ρ x) ++ .sep :: (encodeNat (ρ y) ++ [.sep]))) :=
  (((Runs.emit (w := w) op ρ p).seq ((d2EmitNat_runs x hxy hxt ρ p hc).seq
    ((Runs.emit .sep ρ p).seq ((d2EmitNat_runs y hyy hyt ρ p hc).seq (Runs.emit .sep ρ p))))).mono (by omega)).out (by simp)

private theorem d2Emit1C_runs {w : List OutSym} (op : OutSym) (x : Fin 17) (c : Nat)
    (hxy : x ≠ d2Y) (hxt : x ≠ d2T) (ρ : Regs 16) (p : Nat) (hc : D2Clean ρ) :
    Runs w (d2Emit1C op x c) ρ p ρ p (96 * ρ x + (encodeNat c).length + 12)
      (op :: (encodeNat (ρ x) ++ .sep :: (encodeNat c ++ [.sep]))) :=
  (((Runs.emit (w := w) op ρ p).seq ((d2EmitNat_runs x hxy hxt ρ p hc).seq
    (d2EmitSyms_runs (OutSym.sep :: (encodeNat c ++ [OutSym.sep])) ρ p))).mono (by simp; omega)).out (by simp)

private theorem d2Emit1CC_runs {w : List OutSym} (op : OutSym) (x : Fin 17) (c1 c2 : Nat)
    (hxy : x ≠ d2Y) (hxt : x ≠ d2T) (ρ : Regs 16) (p : Nat) (hc : D2Clean ρ) :
    Runs w (d2Emit1CC op x c1 c2) ρ p ρ p
      (96 * ρ x + (encodeNat c1).length + (encodeNat c2).length + 14)
      (op :: (encodeNat (ρ x) ++ .sep :: (encodeNat c1 ++ .sep :: (encodeNat c2 ++ [.sep])))) :=
  (((Runs.emit (w := w) op ρ p).seq ((d2EmitNat_runs x hxy hxt ρ p hc).seq
    (d2EmitSyms_runs (OutSym.sep :: (encodeNat c1 ++ (OutSym.sep :: (encodeNat c2 ++ [OutSym.sep])))) ρ p))).mono (by simp; omega)).out (by simp)

private theorem d2EmitS_runs {w : List OutSym} (x : Fin 17)
    (hxy : x ≠ d2Y) (hxt : x ≠ d2T) (ρ : Regs 16) (p : Nat) (hc : D2Clean ρ) :
    Runs w (d2EmitS x) ρ p ρ p (192 * ρ x + 50)
      ((.gH :: (encodeNat 0 ++ [.sep])) ++
       (.gCNOT :: (encodeNat (ρ x) ++ .sep :: (encodeNat 0 ++ [.sep]))) ++
       (.gH :: (encodeNat 0 ++ [.sep])) ++
       (.gCNOT :: (encodeNat (ρ x) ++ .sep :: (encodeNat 0 ++ [.sep])))) := by
  have sh := d2EmitSyms_runs (w := w) (.gH :: (encodeNat 0 ++ [.sep])) ρ p
  have sc := d2Emit1C_runs (w := w) .gCNOT x 0 hxy hxt ρ p hc
  have h0 : (encodeNat 0).length ≤ 2 := by decide
  exact ((sh.seq (sc.seq (sh.seq sc))).mono (by simp; omega)).out (by simp [List.append_assoc])

private theorem d2EmitT_runs {w : List OutSym} (x : Fin 17)
    (hxy : x ≠ d2Y) (hxt : x ≠ d2T) (ρ : Regs 16) (p : Nat) (hc : D2Clean ρ) :
    Runs w (d2EmitT x) ρ p ρ p (288 * ρ x + 80)
      ((.gH :: (encodeNat 1 ++ [.sep])) ++
       (.gToffoli :: (encodeNat (ρ x) ++ .sep :: (encodeNat 0 ++ .sep :: (encodeNat 1 ++ [.sep])))) ++
       (.gH :: (encodeNat 1 ++ [.sep])) ++
       (.gToffoli :: (encodeNat (ρ x) ++ .sep :: (encodeNat 1 ++ .sep :: (encodeNat 0 ++ [.sep])))) ++
       (.gCNOT :: (encodeNat (ρ x) ++ .sep :: (encodeNat 1 ++ [.sep])))) := by
  have sh := d2EmitSyms_runs (w := w) (.gH :: (encodeNat 1 ++ [.sep])) ρ p
  have st1 := d2Emit1CC_runs (w := w) .gToffoli x 0 1 hxy hxt ρ p hc
  have st2 := d2Emit1CC_runs (w := w) .gToffoli x 1 0 hxy hxt ρ p hc
  have sc := d2Emit1C_runs (w := w) .gCNOT x 1 hxy hxt ρ p hc
  have h0 : (encodeNat 0).length ≤ 2 := by decide
  have h1 : (encodeNat 1).length ≤ 2 := by decide
  exact ((sh.seq (st1.seq (sh.seq (st2.seq sc)))).mono (by simp; omega)).out (by simp [List.append_assoc])

private theorem d2EmitIncCounter_runs {w : List OutSym} (x : Fin 17)
    (hxy : x ≠ d2Y) (hxt : x ≠ d2T) (ρ : Regs 16) (p : Nat) (hc : D2Clean ρ) :
    Runs w (d2EmitIncCounter x) ρ p ρ p (384 * ρ x + 120)
      ((.gToffoli :: (encodeNat (ρ x) ++ .sep :: (encodeNat 2 ++ .sep :: (encodeNat 5 ++ [.sep])))) ++
       (.gToffoli :: (encodeNat 5 ++ .sep :: (encodeNat 3 ++ .sep :: (encodeNat 4 ++ [.sep])))) ++
       (.gToffoli :: (encodeNat (ρ x) ++ .sep :: (encodeNat 2 ++ .sep :: (encodeNat 5 ++ [.sep])))) ++
       (.gToffoli :: (encodeNat (ρ x) ++ .sep :: (encodeNat 2 ++ .sep :: (encodeNat 3 ++ [.sep])))) ++
       (.gCNOT :: (encodeNat (ρ x) ++ .sep :: (encodeNat 2 ++ [.sep])))) := by
  have s1 := d2Emit1CC_runs (w := w) .gToffoli x 2 5 hxy hxt ρ p hc
  have s2 := d2EmitSyms_runs (w := w) (.gToffoli :: (encodeNat 5 ++ (.sep :: (encodeNat 3 ++ (.sep :: (encodeNat 4 ++ [.sep])))))) ρ p
  have s3 := d2Emit1CC_runs (w := w) .gToffoli x 2 3 hxy hxt ρ p hc
  have s4 := d2Emit1C_runs (w := w) .gCNOT x 2 hxy hxt ρ p hc
  have h2 : (encodeNat 2).length ≤ 4 := by decide
  have h3 : (encodeNat 3).length ≤ 4 := by decide
  have h4 : (encodeNat 4).length ≤ 4 := by decide
  have h5 : (encodeNat 5).length ≤ 4 := by decide
  exact ((s1.seq (s2.seq (s1.seq (s3.seq s4)))).mono (by simp; omega)).out (by simp [List.append_assoc])

/-- Helper: `encodeQuantumGates` distributes over `++`. -/
private theorem encodeQuantumGates_append {M : Nat} (g1 g2 : List (QGate M)) :
    encodeQuantumGates (g1 ++ g2) = encodeQuantumGates g1 ++ encodeQuantumGates g2 := by
  induction g1 with
  | nil => rfl
  | cons g gs ih => simp [encodeQuantumGates, ih, List.append_assoc]

/-- Encoding of `fanOutCopy` lifted by `+2`. -/
private theorem encode_fanOutCopy {a n r : Nat} (hr : r < 4) (i : Nat) (hi : i ≤ n) :
    encodeQuantumGates ((fanOutCopy a n r hr i hi).map liftPermToPhase) =
      (List.range i).flatMap (fun k =>
        .gCNOT :: (encodeNat (7 + 4 * (n + a) + a + k) ++ .sep :: (encodeNat (7 + r * (n + a) + a + k) ++ [.sep]))) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [fanOutCopy, List.map_append, List.map_cons, List.map_nil, encodeQuantumGates_append,
      List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rw [ih (by omega)]
    congr 1
    simp only [encodeQuantumGates, encodeQuantumGate, liftPermToPhase, List.append_nil]
    have h1 : 5 + 4 * (n + a) + a + i + 2 = 7 + 4 * (n + a) + a + i := by omega
    have h2 : 5 + r * (n + a) + a + i + 2 = 7 + r * (n + a) + a + i := by omega
    rw [h1, h2]

/-- Correctness & cost of one `d2FanOutCopyStmt` run. -/
private theorem d2FanOutCopy_runs {w : List OutSym} (a n r : Nat) (hr : r < 4)
    (ρ : Regs 16) (p : Nat) (hc : D2Clean ρ)
    (hN : ρ d2N = n) (hAnc : ρ d2Anc = a) (hM : ρ d2M = n + a)
    (hDst : ρ d2Dst = 7 + r * (n + a) + a) (hSrcB : ρ d2Src ≤ 7 + 5 * (n + a)) (hIdxB : ρ d2Idx ≤ n) :
    let m := n + a
    let ρ' := setR (setR (setR ρ d2Src (7 + 4 * m + a + n)) d2Dst (7 + (r + 1) * m)) d2Idx 0
    Runs w d2FanOutCopyStmt ρ p ρ' p
      ((n + 1) * (200 * (7 + 5 * m) + 40) + 50 * m + 100)
      (encodeQuantumGates ((fanOutCopy a n r hr n (Nat.le_refl n)).map liftPermToPhase)) := by
  intro m ρ'
  -- Setup: clear d2Src; d2IncN d2Src 7; 4× copy d2M d2Src; copy d2Anc d2Src; clear d2Idx; copy d2N d2Idx
  have s0 := clear_spec (w := w) d2Src ρ p
  have s1 := d2IncN_runs (w := w) d2Src 7 (setR ρ d2Src 0) p
  have hρ1 : setR (setR ρ d2Src 0) d2Src (setR ρ d2Src 0 d2Src + 7) = setR ρ d2Src 7 := by
    funext i; by_cases hi : i = d2Src <;> simp [setR, hi]
  rw [hρ1] at s1
  have hc1 := d2Clean_setR hc d2Src 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have s2 := copy_spec (w := w) d2M d2Src d2T (by decide) (by decide) (by decide) (setR ρ d2Src 7) p hc1.2.2.2.2.1
  have hρ2 : setR (setR ρ d2Src 7) d2Src (setR ρ d2Src 7 d2Src + setR ρ d2Src 7 d2M) = setR ρ d2Src (7 + m) := by
    funext i; by_cases hi : i = d2Src <;> simp [setR, hi, hM, m]
  have hm2 : setR ρ d2Src 7 d2M = m := by simp [setR, hM, m]
  rw [hρ2, hm2] at s2
  have hc2 := d2Clean_setR hc d2Src (7 + m) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have s3 := copy_spec (w := w) d2M d2Src d2T (by decide) (by decide) (by decide) (setR ρ d2Src (7 + m)) p hc2.2.2.2.2.1
  have hρ3 : setR (setR ρ d2Src (7 + m)) d2Src (setR ρ d2Src (7 + m) d2Src + setR ρ d2Src (7 + m) d2M) = setR ρ d2Src (7 + 2 * m) := by
    funext i; by_cases hi : i = d2Src <;> (simp [setR, hi, hM, m]; try omega)
  have hm3 : setR ρ d2Src (7 + m) d2M = m := by simp [setR, hM, m]
  rw [hρ3, hm3] at s3
  have hc3 := d2Clean_setR hc d2Src (7 + 2 * m) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have s4 := copy_spec (w := w) d2M d2Src d2T (by decide) (by decide) (by decide) (setR ρ d2Src (7 + 2 * m)) p hc3.2.2.2.2.1
  have hρ4 : setR (setR ρ d2Src (7 + 2 * m)) d2Src (setR ρ d2Src (7 + 2 * m) d2Src + setR ρ d2Src (7 + 2 * m) d2M) = setR ρ d2Src (7 + 3 * m) := by
    funext i; by_cases hi : i = d2Src <;> (simp [setR, hi, hM, m]; try omega)
  have hm4 : setR ρ d2Src (7 + 2 * m) d2M = m := by simp [setR, hM, m]
  rw [hρ4, hm4] at s4
  have hc4 := d2Clean_setR hc d2Src (7 + 3 * m) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have s5 := copy_spec (w := w) d2M d2Src d2T (by decide) (by decide) (by decide) (setR ρ d2Src (7 + 3 * m)) p hc4.2.2.2.2.1
  have hρ5 : setR (setR ρ d2Src (7 + 3 * m)) d2Src (setR ρ d2Src (7 + 3 * m) d2Src + setR ρ d2Src (7 + 3 * m) d2M) = setR ρ d2Src (7 + 4 * m) := by
    funext i; by_cases hi : i = d2Src <;> (simp [setR, hi, hM, m]; try omega)
  have hm5 : setR ρ d2Src (7 + 3 * m) d2M = m := by simp [setR, hM, m]
  rw [hρ5, hm5] at s5
  have hc5 := d2Clean_setR hc d2Src (7 + 4 * m) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have s6 := copy_spec (w := w) d2Anc d2Src d2T (by decide) (by decide) (by decide) (setR ρ d2Src (7 + 4 * m)) p hc5.2.2.2.2.1
  have hρ6 : setR (setR ρ d2Src (7 + 4 * m)) d2Src (setR ρ d2Src (7 + 4 * m) d2Src + setR ρ d2Src (7 + 4 * m) d2Anc) = setR ρ d2Src (7 + 4 * m + a) := by
    funext i; by_cases hi : i = d2Src <;> simp [setR, hi, hAnc]
  have ha6 : setR ρ d2Src (7 + 4 * m) d2Anc = a := by simp [setR, hAnc]
  rw [hρ6, ha6] at s6
  have s7 := clear_spec (w := w) d2Idx (setR ρ d2Src (7 + 4 * m + a)) p
  have hidx7 : setR ρ d2Src (7 + 4 * m + a) d2Idx = ρ d2Idx := by simp [setR]
  rw [hidx7] at s7
  have hc7 := d2Clean_setR (d2Clean_setR hc d2Src (7 + 4 * m + a) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    d2Idx 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have s8 := copy_spec (w := w) d2N d2Idx d2T (by decide) (by decide) (by decide)
    (setR (setR ρ d2Src (7 + 4 * m + a)) d2Idx 0) p hc7.2.2.2.2.1
  let ρ0 := setR (setR ρ d2Src (7 + 4 * m + a)) d2Idx n
  have hρ8 : setR (setR (setR ρ d2Src (7 + 4 * m + a)) d2Idx 0) d2Idx
      (setR (setR ρ d2Src (7 + 4 * m + a)) d2Idx 0 d2Idx + setR (setR ρ d2Src (7 + 4 * m + a)) d2Idx 0 d2N) = ρ0 := by
    funext i; by_cases hi : i = d2Idx <;> simp [ρ0, setR, hi, hN]
  have hn8 : setR (setR ρ d2Src (7 + 4 * m + a)) d2Idx 0 d2N = n := by simp [setR, hN]
  rw [hρ8, hn8] at s8
  -- Loop n times!
  let Inv : Nat → Regs 16 → Nat → Prop := fun k ρk pk =>
    pk = p ∧ ρk = setR (setR (setR ρ d2Src (7 + 4 * m + a + k)) d2Dst (7 + r * m + a + k)) d2Idx (n - k)
  let outK : Nat → List OutSym := fun k =>
    .gCNOT :: (encodeNat (7 + 4 * m + a + k) ++ .sep :: (encodeNat (7 + r * m + a + k) ++ [.sep]))
  have hloop := Runs.loop (w := w) d2Idx d2FanOutBody (192 * (7 + 5 * m) + 30) n Inv outK
    (fun k hk ρk pk hI => by rw [hI.2]; simp [setR]; omega)
    (fun ρk pk hI => by rw [hI.2]; simp [setR])
    (fun k hk ρk pk hI => by
      obtain ⟨rfl, rfl⟩ := hI
      let ρk := setR (setR (setR ρ d2Src (7 + 4 * m + a + k)) d2Dst (7 + r * m + a + k)) d2Idx (n - k)
      have hck : D2Clean ρk :=
        d2Clean_setR (d2Clean_setR (d2Clean_setR hc d2Src _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          d2Dst _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          d2Idx _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have e1 := d2Emit2_runs (w := w) .gCNOT d2Src d2Dst (by decide) (by decide) (by decide) (by decide) ρk pk hck
      have hsrc : ρk d2Src = 7 + 4 * m + a + k := by simp [ρk, setR]
      have hdst : ρk d2Dst = 7 + r * m + a + k := by simp [ρk, setR]
      rw [hsrc, hdst] at e1
      have e2 := Runs.inc (w := w) d2Src ρk pk
      have e3 := Runs.inc (w := w) d2Dst (setR ρk d2Src (ρk d2Src + 1)) pk
      have e4 := Runs.dec (w := w) d2Idx (setR (setR ρk d2Src (ρk d2Src + 1)) d2Dst (setR ρk d2Src (ρk d2Src + 1) d2Dst + 1)) pk
      have hstep := e1.seq (e2.seq (e3.seq e4))
      have hrm : r * m ≤ 3 * m := Nat.mul_le_mul_right m (by omega)
      have hcost : 96 * (7 + 4 * m + a + k) + 96 * (7 + r * m + a + k) + 19 + (1 + (1 + 2)) ≤ 192 * (7 + 5 * m) + 30 := by omega
      have hout_k : (OutSym.gCNOT :: (encodeNat (7 + 4 * m + a + k) ++ OutSym.sep :: (encodeNat (7 + r * m + a + k) ++ [OutSym.sep]))) ++ ([] ++ ([] ++ [])) = outK k := by simp [outK]
      refine ⟨_, pk, ⟨rfl, ?_⟩, (hstep.mono hcost).out hout_k⟩
      funext i
      by_cases hi1 : i = d2Idx
      · subst hi1; simp [ρk, setR]; omega
      · by_cases hi2 : i = d2Dst
        · subst hi2; simp [ρk, setR]; omega
        · by_cases hi3 : i = d2Src
          · subst hi3; simp [ρk, setR]; omega
          · simp [ρk, setR, hi1, hi2, hi3])
    ρ0 p ⟨rfl, by
      funext i
      by_cases hi1 : i = d2Idx
      · subst hi1; simp [ρ0, setR]
      · by_cases hi2 : i = d2Dst
        · subst hi2; simp [ρ0, setR, hDst, m]
        · by_cases hi3 : i = d2Src
          · subst hi3; simp [ρ0, setR]
          · simp [ρ0, setR, hi1, hi2, hi3]⟩
  obtain ⟨ρend, pend, ⟨rfl, hρend⟩, hrun⟩ := hloop
  have hρend' : ρend = ρ' := by
    rw [hρend]; funext i
    by_cases hi1 : i = d2Idx
    · subst hi1; simp [ρ', setR]
    · by_cases hi2 : i = d2Dst
      · subst hi2; simp [ρ', setR, m]; rw [Nat.succ_mul]; omega
      · by_cases hi3 : i = d2Src
        · subst hi3; simp [ρ', setR]
        · simp [ρ', setR, hi1, hi2, hi3]
  rw [hρend'] at hrun
  have hall := s0.seq (s1.seq (s2.seq (s3.seq (s4.seq (s5.seq (s6.seq (s7.seq (s8.seq hrun))))))))
  have hgap : n * (192 * (7 + 5 * m) + 30 + 4) + 200 * (7 + 5 * m) + 40 ≤
      (n + 1) * (200 * (7 + 5 * m) + 40) := by grind
  exact (hall.mono (by omega)).out (by simp [encode_fanOutCopy, outK, m])

/-- Per-gate cost bound for `d2GateBody` with wire indices bounded by `W`. -/
private def d2GateCost (W : Nat) : Nat :=
  1000 * (W + 1) ^ 2 + 500

/-- Encoding of `simCTGate (shiftCTGate off h g)`. -/
private theorem encode_simShiftCTGate {m M : Nat} (off : Nat) (h : off + m ≤ M) (g : CTGate m) :
    encodeQuantumGates (simCTGate (shiftCTGate off h g)) =
      match g with
      | .h j => .gH :: (encodeNat (off + 2 + j.val) ++ [.sep])
      | .cnot c t _ =>
        .gCNOT :: (encodeNat (off + 2 + c.val) ++ .sep :: (encodeNat (off + 2 + t.val) ++ [.sep]))
      | .s j =>
        (.gH :: (encodeNat 0 ++ [.sep])) ++
        (.gCNOT :: (encodeNat (off + 2 + j.val) ++ .sep :: (encodeNat 0 ++ [.sep]))) ++
        (.gH :: (encodeNat 0 ++ [.sep])) ++
        (.gCNOT :: (encodeNat (off + 2 + j.val) ++ .sep :: (encodeNat 0 ++ [.sep])))
      | .t j =>
        (.gH :: (encodeNat 1 ++ [.sep])) ++
        (.gToffoli :: (encodeNat (off + 2 + j.val) ++ .sep :: (encodeNat 0 ++ .sep :: (encodeNat 1 ++ [.sep])))) ++
        (.gH :: (encodeNat 1 ++ [.sep])) ++
        (.gToffoli :: (encodeNat (off + 2 + j.val) ++ .sep :: (encodeNat 1 ++ .sep :: (encodeNat 0 ++ [.sep])))) ++
        (.gCNOT :: (encodeNat (off + 2 + j.val) ++ .sep :: (encodeNat 1 ++ [.sep]))) := by
  cases g with
  | h j =>
    simp only [shiftCTGate, simCTGate, encodeQuantumGates, encodeQuantumGate, List.append_nil]
    have : off + j.val + 2 = off + 2 + j.val := by omega
    rw [this]
  | cnot c t hne =>
    simp only [shiftCTGate, simCTGate, encodeQuantumGates, encodeQuantumGate, List.append_nil]
    have h1 : off + c.val + 2 = off + 2 + c.val := by omega
    have h2 : off + t.val + 2 = off + 2 + t.val := by omega
    rw [h1, h2]
  | s j =>
    simp only [shiftCTGate, simCTGate, encodeQuantumGates, encodeQuantumGate, List.append_nil, List.append_assoc]
    have : off + j.val + 2 = off + 2 + j.val := by omega
    rw [this]
  | t j =>
    simp only [shiftCTGate, simCTGate, encodeQuantumGates, encodeQuantumGate, List.append_nil, List.nil_append, List.append_assoc, List.cons_append]
    have : off + j.val + 2 = off + 2 + j.val := by omega
    rw [this]

private theorem d2GateBody_gate {m M : Nat} {w : List OutSym} (off : Nat) (h : off + m ≤ M)
    (g : CTGate m) (pre rest : List OutSym) (hw : w = pre ++ (encodeCTGate g ++ rest))
    (ρ : Regs 16) (hc : D2Clean ρ) (hG : ρ d2G = 1) (hOff : ρ d2Off = off + 2)
    (hA : ρ d2A ≤ M + 2) (hB : ρ d2B ≤ M + 2) :
    ∃ ρ', D2Clean ρ' ∧ ρ' d2G = 1 ∧ ρ' d2Off = off + 2 ∧ ρ' d2A ≤ M + 2 ∧ ρ' d2B ≤ M + 2 ∧
      (∀ r : Fin 17, r ≠ d2A → r ≠ d2B → ρ' r = ρ r) ∧
      Runs w d2GateBody ρ pre.length ρ' (pre.length + (encodeCTGate g).length)
        (d2GateCost (M + 2)) (encodeQuantumGates (simCTGate (shiftCTGate off h g))) := by
  let W := M + 2
  have hsqW : (M + 2 + 1) * (31 * (2 * (M + 2) + 1) + 15) ≤ 62 * (M + 2 + 1) ^ 2 + 15 * (M + 2 + 1) := by
    rw [Nat.pow_two]; grind
  have h1W : M + 2 + 1 ≤ (M + 2 + 1) ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_self (M + 2 + 1)
  cases g with
  | h j =>
    have hsym : w[pre.length]? = some .gH := by
      rw [hw, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    have hadv : min (pre.length + 1) w.length = pre.length + 1 := by rw [hw]; simp [encodeCTGate]
    have hw' : w = (pre ++ [.gH]) ++ (encodeNat j.val ++ OutSym.sep :: rest) := by
      rw [hw]; simp [encodeCTGate, List.append_assoc]
    have s1 := Runs.adv (w := w) ρ pre.length; rw [hadv] at s1
    have s2 := d2ReadNat_runs (w := w) d2A (by decide) (by decide) (by decide) (pre ++ [.gH]) rest j.val hw' ρ hc
    simp only [List.length_append, List.length_singleton] at s2
    have hc1 := d2Clean_setR hc d2A j.val (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have s3 := copy_spec (w := w) d2Off d2A d2T (by decide) (by decide) (by decide) (setR ρ d2A j.val) (pre.length + 1 + (encodeNatBits j.val).length + 1) hc1.2.2.2.2.1
    have hρ3 : setR (setR ρ d2A j.val) d2A (setR ρ d2A j.val d2A + setR ρ d2A j.val d2Off) = setR ρ d2A (off + 2 + j.val) := by
      funext i; by_cases hi : i = d2A <;> (simp [setR, hi, hOff]; try omega)
    have hoff3 : setR ρ d2A j.val d2Off = off + 2 := by simp [setR, hOff]
    rw [hρ3, hoff3] at s3
    have hc2 := d2Clean_setR hc d2A (off + 2 + j.val) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have s4 := d2Emit1_runs (w := w) .gH d2A (by decide) (by decide) (setR ρ d2A (off + 2 + j.val)) (pre.length + 1 + (encodeNatBits j.val).length + 1) hc2
    have ha4 : setR ρ d2A (off + 2 + j.val) d2A = off + 2 + j.val := by simp [setR]
    rw [ha4] at s4
    have hall : Runs w d2GateBody _ _ _ _ _ _ := Runs.ifSymT hsym (s1.seq (s2.seq (s3.seq s4)))
    have hlen : pre.length + 1 + (encodeNatBits j.val).length + 1 = pre.length + (encodeCTGate (.h j)).length := by
      simp [encodeCTGate, encodeNat]; omega
    rw [hlen] at hall
    have hjW : j.val ≤ W := by omega
    have hmul : (j.val + 1) * (31 * (2 * j.val + 1) + 15) ≤ (M + 2 + 1) * (31 * (2 * (M + 2) + 1) + 15) :=
      Nat.mul_le_mul (by omega) (by omega)
    refine ⟨setR ρ d2A (off + 2 + j.val), hc2, by simp [setR, hG], by simp [setR, hOff],
      by simp [setR]; omega, by simp [setR]; exact hB,
      fun r hrA _ => setR_other _ _ hrA, ?_⟩
    exact (hall.mono (by unfold d2GateCost; omega)).out (by rw [encode_simShiftCTGate]; simp)
  | cnot c t hne =>
    have hsym : w[pre.length]? = some .gCNOT := by
      rw [hw, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    have hneH : w[pre.length]? ≠ some .gH := by rw [hsym]; decide
    have hadv : min (pre.length + 1) w.length = pre.length + 1 := by rw [hw]; simp [encodeCTGate]
    have hw1 : w = (pre ++ [.gCNOT]) ++ (encodeNat c.val ++ OutSym.sep :: (encodeNat t.val ++ OutSym.sep :: rest)) := by
      rw [hw]; simp [encodeCTGate, List.append_assoc]
    have hw2 : w = (pre ++ [.gCNOT] ++ encodeNat c.val ++ [.sep]) ++ (encodeNat t.val ++ OutSym.sep :: rest) := by
      rw [hw]; simp [encodeCTGate, List.append_assoc]
    have s1 := Runs.adv (w := w) ρ pre.length; rw [hadv] at s1
    have s2 := d2ReadNat_runs (w := w) d2A (by decide) (by decide) (by decide) (pre ++ [.gCNOT]) _ c.val hw1 ρ hc
    simp only [List.length_append, List.length_singleton] at s2
    have hc1 := d2Clean_setR hc d2A c.val (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have s3 := d2ReadNat_runs (w := w) d2B (by decide) (by decide) (by decide) (pre ++ [.gCNOT] ++ encodeNat c.val ++ [.sep]) rest t.val hw2 (setR ρ d2A c.val) hc1
    simp only [List.length_append, List.length_singleton, encodeNat, List.length_map] at s3
    have hc2 := d2Clean_setR hc1 d2B t.val (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have s4 := copy_spec (w := w) d2Off d2A d2T (by decide) (by decide) (by decide) (setR (setR ρ d2A c.val) d2B t.val) (pre.length + 1 + (encodeNatBits c.val).length + 1 + (encodeNatBits t.val).length + 1) hc2.2.2.2.2.1
    have hρ4 : setR (setR (setR ρ d2A c.val) d2B t.val) d2A
        (setR (setR ρ d2A c.val) d2B t.val d2A + setR (setR ρ d2A c.val) d2B t.val d2Off) =
        setR (setR ρ d2A (off + 2 + c.val)) d2B t.val := by
      funext i; by_cases hiB : i = d2B
      · subst hiB; simp [setR]
      · by_cases hiA : i = d2A
        · subst hiA; simp [setR, hOff]; omega
        · simp [setR, hiA, hiB]
    have hoff4 : setR (setR ρ d2A c.val) d2B t.val d2Off = off + 2 := by simp [setR, hOff]
    rw [hρ4, hoff4] at s4
    have hc3 := d2Clean_setR (d2Clean_setR hc d2A (off + 2 + c.val) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      d2B t.val (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have s5 := copy_spec (w := w) d2Off d2B d2T (by decide) (by decide) (by decide) (setR (setR ρ d2A (off + 2 + c.val)) d2B t.val) (pre.length + 1 + (encodeNatBits c.val).length + 1 + (encodeNatBits t.val).length + 1) hc3.2.2.2.2.1
    have hρ5 : setR (setR (setR ρ d2A (off + 2 + c.val)) d2B t.val) d2B
        (setR (setR ρ d2A (off + 2 + c.val)) d2B t.val d2B + setR (setR ρ d2A (off + 2 + c.val)) d2B t.val d2Off) =
        setR (setR ρ d2A (off + 2 + c.val)) d2B (off + 2 + t.val) := by
      funext i; by_cases hiB : i = d2B
      · subst hiB; simp [setR, hOff]; omega
      · simp [setR, hiB]
    have hoff5 : setR (setR ρ d2A (off + 2 + c.val)) d2B t.val d2Off = off + 2 := by simp [setR, hOff]
    rw [hρ5, hoff5] at s5
    have hc4 := d2Clean_setR (d2Clean_setR hc d2A (off + 2 + c.val) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      d2B (off + 2 + t.val) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have s6 := d2Emit2_runs (w := w) .gCNOT d2A d2B (by decide) (by decide) (by decide) (by decide)
      (setR (setR ρ d2A (off + 2 + c.val)) d2B (off + 2 + t.val)) (pre.length + 1 + (encodeNatBits c.val).length + 1 + (encodeNatBits t.val).length + 1) hc4
    have ha6 : setR (setR ρ d2A (off + 2 + c.val)) d2B (off + 2 + t.val) d2A = off + 2 + c.val := by simp [setR]
    have hb6 : setR (setR ρ d2A (off + 2 + c.val)) d2B (off + 2 + t.val) d2B = off + 2 + t.val := by simp [setR]
    rw [ha6, hb6] at s6
    have hall : Runs w d2GateBody _ _ _ _ _ _ := Runs.ifSymF hneH (Runs.ifSymT hsym (s1.seq (s2.seq (s3.seq (s4.seq (s5.seq s6))))))
    have hlen : pre.length + 1 + (encodeNatBits c.val).length + 1 + (encodeNatBits t.val).length + 1 =
        pre.length + (encodeCTGate (.cnot c t hne)).length := by
      simp [encodeCTGate, encodeNat]; omega
    rw [hlen] at hall
    have hrb : setR ρ d2A c.val d2B = ρ d2B := by simp [setR]
    rw [hrb] at hall
    have hm1 : (c.val + 1) * (31 * (2 * c.val + 1) + 15) ≤ (M + 2 + 1) * (31 * (2 * (M + 2) + 1) + 15) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hm2 : (t.val + 1) * (31 * (2 * t.val + 1) + 15) ≤ (M + 2 + 1) * (31 * (2 * (M + 2) + 1) + 15) :=
      Nat.mul_le_mul (by omega) (by omega)
    refine ⟨setR (setR ρ d2A (off + 2 + c.val)) d2B (off + 2 + t.val), hc4,
      by simp [setR, hG], by simp [setR, hOff], by simp [setR]; omega, by simp [setR]; omega,
      fun r hrA hrB => by rw [setR_other _ _ hrB, setR_other _ _ hrA], ?_⟩
    exact (hall.mono (by unfold d2GateCost; omega)).out (by rw [encode_simShiftCTGate]; simp)
  | s j =>
    have hsym : w[pre.length]? = some .gX := by
      rw [hw, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    have hneH : w[pre.length]? ≠ some .gH := by rw [hsym]; decide
    have hneC : w[pre.length]? ≠ some .gCNOT := by rw [hsym]; decide
    have hadv : min (pre.length + 1) w.length = pre.length + 1 := by rw [hw]; simp [encodeCTGate]
    have hw' : w = (pre ++ [.gX]) ++ (encodeNat j.val ++ OutSym.sep :: rest) := by
      rw [hw]; simp [encodeCTGate, List.append_assoc]
    have s1 := Runs.adv (w := w) ρ pre.length; rw [hadv] at s1
    have s2 := d2ReadNat_runs (w := w) d2A (by decide) (by decide) (by decide) (pre ++ [.gX]) rest j.val hw' ρ hc
    simp only [List.length_append, List.length_singleton] at s2
    have hc1 := d2Clean_setR hc d2A j.val (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have s3 := copy_spec (w := w) d2Off d2A d2T (by decide) (by decide) (by decide) (setR ρ d2A j.val) (pre.length + 1 + (encodeNatBits j.val).length + 1) hc1.2.2.2.2.1
    have hρ3 : setR (setR ρ d2A j.val) d2A (setR ρ d2A j.val d2A + setR ρ d2A j.val d2Off) = setR ρ d2A (off + 2 + j.val) := by
      funext i; by_cases hi : i = d2A <;> (simp [setR, hi, hOff]; try omega)
    have hoff3 : setR ρ d2A j.val d2Off = off + 2 := by simp [setR, hOff]
    rw [hρ3, hoff3] at s3
    have hc2 := d2Clean_setR hc d2A (off + 2 + j.val) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have s4 := d2EmitS_runs (w := w) d2A (by decide) (by decide) (setR ρ d2A (off + 2 + j.val)) (pre.length + 1 + (encodeNatBits j.val).length + 1) hc2
    have ha4 : setR ρ d2A (off + 2 + j.val) d2A = off + 2 + j.val := by simp [setR]
    rw [ha4] at s4
    have hall : Runs w d2GateBody _ _ _ _ _ _ := Runs.ifSymF hneH (Runs.ifSymF hneC (Runs.ifSymT hsym (s1.seq (s2.seq (s3.seq s4)))))
    have hlen : pre.length + 1 + (encodeNatBits j.val).length + 1 = pre.length + (encodeCTGate (.s j)).length := by
      simp [encodeCTGate, encodeNat]; omega
    rw [hlen] at hall
    have hmul : (j.val + 1) * (31 * (2 * j.val + 1) + 15) ≤ (M + 2 + 1) * (31 * (2 * (M + 2) + 1) + 15) :=
      Nat.mul_le_mul (by omega) (by omega)
    refine ⟨setR ρ d2A (off + 2 + j.val), hc2, by simp [setR, hG], by simp [setR, hOff],
      by simp [setR]; omega, by simp [setR]; exact hB,
      fun r hrA _ => setR_other _ _ hrA, ?_⟩
    exact (hall.mono (by unfold d2GateCost; omega)).out (by rw [encode_simShiftCTGate]; simp [List.append_assoc])
  | t j =>
    have hsym : w[pre.length]? = some .gToffoli := by
      rw [hw, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    have hneH : w[pre.length]? ≠ some .gH := by rw [hsym]; decide
    have hneC : w[pre.length]? ≠ some .gCNOT := by rw [hsym]; decide
    have hneX : w[pre.length]? ≠ some .gX := by rw [hsym]; decide
    have hadv : min (pre.length + 1) w.length = pre.length + 1 := by rw [hw]; simp [encodeCTGate]
    have hw' : w = (pre ++ [.gToffoli]) ++ (encodeNat j.val ++ OutSym.sep :: rest) := by
      rw [hw]; simp [encodeCTGate, List.append_assoc]
    have s1 := Runs.adv (w := w) ρ pre.length; rw [hadv] at s1
    have s2 := d2ReadNat_runs (w := w) d2A (by decide) (by decide) (by decide) (pre ++ [.gToffoli]) rest j.val hw' ρ hc
    simp only [List.length_append, List.length_singleton] at s2
    have hc1 := d2Clean_setR hc d2A j.val (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have s3 := copy_spec (w := w) d2Off d2A d2T (by decide) (by decide) (by decide) (setR ρ d2A j.val) (pre.length + 1 + (encodeNatBits j.val).length + 1) hc1.2.2.2.2.1
    have hρ3 : setR (setR ρ d2A j.val) d2A (setR ρ d2A j.val d2A + setR ρ d2A j.val d2Off) = setR ρ d2A (off + 2 + j.val) := by
      funext i; by_cases hi : i = d2A <;> (simp [setR, hi, hOff]; try omega)
    have hoff3 : setR ρ d2A j.val d2Off = off + 2 := by simp [setR, hOff]
    rw [hρ3, hoff3] at s3
    have hc2 := d2Clean_setR hc d2A (off + 2 + j.val) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have s4 := d2EmitT_runs (w := w) d2A (by decide) (by decide) (setR ρ d2A (off + 2 + j.val)) (pre.length + 1 + (encodeNatBits j.val).length + 1) hc2
    have ha4 : setR ρ d2A (off + 2 + j.val) d2A = off + 2 + j.val := by simp [setR]
    rw [ha4] at s4
    have hall : Runs w d2GateBody _ _ _ _ _ _ := Runs.ifSymF hneH (Runs.ifSymF hneC (Runs.ifSymF hneX (Runs.ifSymT hsym (s1.seq (s2.seq (s3.seq s4))))))
    have hlen : pre.length + 1 + (encodeNatBits j.val).length + 1 = pre.length + (encodeCTGate (.t j)).length := by
      simp [encodeCTGate, encodeNat]; omega
    rw [hlen] at hall
    have hmul : (j.val + 1) * (31 * (2 * j.val + 1) + 15) ≤ (M + 2 + 1) * (31 * (2 * (M + 2) + 1) + 15) :=
      Nat.mul_le_mul (by omega) (by omega)
    refine ⟨setR ρ d2A (off + 2 + j.val), hc2, by simp [setR, hG], by simp [setR, hOff],
      by simp [setR]; omega, by simp [setR]; exact hB,
      fun r hrA _ => setR_other _ _ hrA, ?_⟩
    exact (hall.mono (by unfold d2GateCost; omega)).out (by rw [encode_simShiftCTGate]; simp [List.append_assoc])

private theorem d2GateBody_eof {w : List OutSym} (ρ : Regs 16) (p : Nat) (hnone : w[p]? = none) :
    Runs w d2GateBody ρ p (setR ρ d2G (ρ d2G - 1)) p 10 [] :=
  (Runs.ifSymF (by rw [hnone]; decide)
    (Runs.ifSymF (by rw [hnone]; decide)
      (Runs.ifSymF (by rw [hnone]; decide)
        (Runs.ifSymF (by rw [hnone]; decide) (Runs.dec d2G ρ p))))).mono (by omega)

/-- Full pass of `d2SimPass` over `encodeCTGates gs` at wire offset `off`. -/
private theorem d2SimPass_runs {m M : Nat} {w : List OutSym} (off : Nat) (h : off + m ≤ M)
    (hdr : List OutSym) (gs : List (CTGate m)) (hw : w = hdr ++ encodeCTGates gs)
    (ρ : Regs 16) (hc : D2Clean ρ) (hG0 : ρ d2G = 0) (hOff : ρ d2Off = off + 2)
    (hA : ρ d2A ≤ M + 2) (hB : ρ d2B ≤ M + 2) :
    ∃ ρ', D2Clean ρ' ∧ ρ' d2G = 0 ∧ ρ' d2Off = off + 2 ∧ ρ' d2A ≤ M + 2 ∧ ρ' d2B ≤ M + 2 ∧
      (∀ r : Fin 17, r ≠ d2A → r ≠ d2B → r ≠ d2G → ρ' r = ρ r) ∧
      Runs w d2SimPass ρ hdr.length ρ' w.length
        ((gs.length + 1) * (d2GateCost (M + 2) + 4) + 5)
        (encodeQuantumGates (simCTGates (shiftCTGates off h gs))) := by
  have hinc := Runs.inc (w := w) d2G ρ hdr.length
  let ρ0 := setR ρ d2G 1
  have hρ0 : setR ρ d2G (ρ d2G + 1) = ρ0 := by rw [hG0]
  rw [hρ0] at hinc
  have hc0 : D2Clean ρ0 := d2Clean_setR hc d2G 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let Inv : Nat → Regs 16 → Nat → Prop := fun i ρi pi =>
    D2Clean ρi ∧ ρi d2Off = off + 2 ∧ ρi d2A ≤ M + 2 ∧ ρi d2B ≤ M + 2 ∧
    (∀ r : Fin 17, r ≠ d2A → r ≠ d2B → r ≠ d2G → ρi r = ρ r) ∧
    (i ≤ gs.length → ρi d2G = 1 ∧ pi = hdr.length + (encodeCTGates (gs.take i)).length) ∧
    (i = gs.length + 1 → ρi d2G = 0 ∧ pi = w.length)
  let outI : Nat → List OutSym := fun i =>
    match gs[i]? with
    | some g => encodeQuantumGates (simCTGate (shiftCTGate off h g))
    | none => []
  have hloop := Runs.loop (w := w) d2G d2GateBody (d2GateCost (M + 2)) (gs.length + 1) Inv outI
    (fun i hi ρi pi hI => by rw [(hI.2.2.2.2.2.1 (by omega)).1]; omega)
    (fun ρi pi hI => (hI.2.2.2.2.2.2 rfl).1)
    (fun i hi ρi pi hI => by
      obtain ⟨hci, hoffi, hAi, hBi, hpres, hle, _⟩ := hI
      obtain ⟨hGi, rfl⟩ := hle (by omega)
      rcases Nat.lt_or_ge i gs.length with hilt | hige
      · have hsplit := List.take_append_drop i gs
        have hdrop : gs.drop i = gs[i] :: gs.drop (i + 1) := List.drop_eq_getElem_cons hilt
        have hgs : encodeCTGates gs = encodeCTGates (gs.take i) ++ (encodeCTGate gs[i] ++ encodeCTGates (gs.drop (i + 1))) := by
          conv => lhs; rw [← hsplit]
          rw [encodeCTGates_append, hdrop, encodeCTGates]
        have hw' : w = (hdr ++ encodeCTGates (gs.take i)) ++ (encodeCTGate gs[i] ++ encodeCTGates (gs.drop (i + 1))) := by
          rw [hw, hgs, List.append_assoc]
        obtain ⟨ρ', hc', hG', hOff', hA', hB', hpr', hstep⟩ :=
          d2GateBody_gate off h gs[i] (hdr ++ encodeCTGates (gs.take i)) (encodeCTGates (gs.drop (i + 1)))
            hw' ρi hci hGi hoffi hAi hBi
        simp only [List.length_append] at hstep
        have htake : gs.take (i + 1) = gs.take i ++ [gs[i]] := List.take_succ_eq_append_getElem hilt
        have hlen' : hdr.length + (encodeCTGates (gs.take i)).length + (encodeCTGate gs[i]).length =
            hdr.length + (encodeCTGates (gs.take (i + 1))).length := by
          rw [htake, encodeCTGates_append]; simp [encodeCTGates]; omega
        rw [hlen'] at hstep
        refine ⟨ρ', hdr.length + (encodeCTGates (gs.take (i + 1))).length,
          ⟨hc', hOff', hA', hB', fun r hrA hrB hrG => (hpr' r hrA hrB).trans (hpres r hrA hrB hrG),
            fun _ => ⟨hG', rfl⟩, fun heq => by omega⟩, ?_⟩
        exact hstep.out (by simp [outI, List.getElem?_eq_getElem hilt])
      · have hi_eq : i = gs.length := by omega
        subst hi_eq
        have htake : gs.take gs.length = gs := List.take_length
        have hp_end : hdr.length + (encodeCTGates (gs.take gs.length)).length = w.length := by
          rw [htake, hw, List.length_append]
        have hnone : w[hdr.length + (encodeCTGates (gs.take gs.length)).length]? = none := by
          rw [hp_end]; exact List.getElem?_eq_none (Nat.le_refl _)
        have hstep := d2GateBody_eof (w := w) ρi (hdr.length + (encodeCTGates (gs.take gs.length)).length) hnone
        rw [hGi] at hstep
        simp only [Nat.sub_self] at hstep
        have hc' := d2Clean_setR hci d2G 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        refine ⟨setR ρi d2G 0, w.length,
          ⟨hc', by simp [setR, hoffi], by simp [setR]; exact hAi, by simp [setR]; exact hBi,
            fun r hrA hrB hrG => by rw [setR_other _ _ hrG]; exact hpres r hrA hrB hrG,
            fun h => by omega, fun _ => ⟨by simp [setR], rfl⟩⟩, ?_⟩
        rw [hp_end]
        rw [hp_end] at hstep
        have hcost : 10 ≤ d2GateCost (M + 2) := by unfold d2GateCost; omega
        have hout_eof : ([] : List OutSym) = outI gs.length := by simp [outI]
        exact (hstep.mono hcost).out hout_eof
    ) ρ0 hdr.length ⟨hc0, by simp [ρ0, setR, hOff], by simp [ρ0, setR]; exact hA, by simp [ρ0, setR]; exact hB,
      fun r _ _ hrG => setR_other _ _ hrG, fun _ => ⟨by simp [ρ0], by rfl⟩, fun h => by omega⟩
  obtain ⟨ρend, pend, ⟨hc', hOff', hA', hB', hpres', _, hdone⟩, hrun⟩ := hloop
  obtain ⟨hG', rfl⟩ := hdone rfl
  have hout : (List.range (gs.length + 1)).flatMap outI =
      encodeQuantumGates (simCTGates (shiftCTGates off h gs)) := by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hnone : outI gs.length = [] := by simp [outI]
    rw [hnone, List.append_nil]
    have hflat : ∀ (ls : List (CTGate m)),
        (List.range ls.length).flatMap (fun i =>
          match ls[i]? with
          | some g => encodeQuantumGates (simCTGate (shiftCTGate off h g))
          | none => []) =
        encodeQuantumGates (simCTGates (shiftCTGates off h ls)) := by
      intro ls
      induction ls with
      | nil => rfl
      | cons g ls ih =>
        simp only [List.length_cons, range_succ_flatMap, List.getElem?_cons_zero, List.getElem?_cons_succ,
          shiftCTGates, List.map_cons, simCTGates, encodeQuantumGates_append]
        congr 1
    exact hflat gs
  rw [hout] at hrun
  exact ⟨ρend, hc', hG', hOff', hA', hB', hpres', ((hinc.seq hrun).mono (by omega)).out (by simp)⟩

/-- `d2SkipHeader` rewinds to 0 and skips `encodeHeader a out`, leaving `ρ` unchanged and `p = hdr.length`. -/
private theorem d2SkipHeader_runs {w : List OutSym} (a out : Nat) (rest : List OutSym)
    (hw : w = encodeHeader a out ++ rest) (ρ : Regs 16) (p : Nat) (hp : p ≤ w.length) (hc : D2Clean ρ) :
    Runs w d2SkipHeader ρ p ρ (encodeHeader a out).length
      (w.length + (a + 1) * (31 * (2 * a + 1) + 15) + (out + 1) * (31 * (2 * out + 1) + 15) +
       20 * a + 20 * out + 60) [] := by
  have hw1 : w = [] ++ (encodeNat a ++ OutSym.sep :: (encodeNat out ++ OutSym.sep :: rest)) := by
    rw [hw]; simp [encodeHeader, List.append_assoc]
  have hw2 : w = (encodeNat a ++ [OutSym.sep]) ++ (encodeNat out ++ OutSym.sep :: rest) := by
    rw [hw]; simp [encodeHeader, List.append_assoc]
  have s0 := Runs.rewind (w := w) ρ p
  have s1 := d2ReadNat_runs (w := w) d2Tmp (by decide) (by decide) (by decide) [] _ a hw1 ρ hc
  simp only [List.length_nil, Nat.zero_add, hc.1, Nat.mul_zero] at s1
  have s2 := clear_spec (w := w) d2Tmp (setR ρ d2Tmp a) ((encodeNatBits a).length + 1)
  have h2r : setR (setR ρ d2Tmp a) d2Tmp 0 = ρ := by
    funext i; by_cases hi : i = d2Tmp
    · subst hi; simp [setR, hc.1]
    · simp [setR, hi]
  have h2v : setR ρ d2Tmp a d2Tmp = a := by simp [setR]
  rw [h2r, h2v] at s2
  have hlen1 : (encodeNatBits a).length + 1 = (encodeNat a ++ [OutSym.sep]).length := by
    simp [encodeNat]
  rw [hlen1] at s1 s2
  have s3 := d2ReadNat_runs (w := w) d2Tmp (by decide) (by decide) (by decide) (encodeNat a ++ [OutSym.sep]) rest out hw2 ρ hc
  simp only [hc.1, Nat.mul_zero] at s3
  have s4 := clear_spec (w := w) d2Tmp (setR ρ d2Tmp out) ((encodeNat a ++ [OutSym.sep]).length + (encodeNatBits out).length + 1)
  have h4r : setR (setR ρ d2Tmp out) d2Tmp 0 = ρ := by
    funext i; by_cases hi : i = d2Tmp
    · subst hi; simp [setR, hc.1]
    · simp [setR, hi]
  have h4v : setR ρ d2Tmp out d2Tmp = out := by simp [setR]
  rw [h4r, h4v] at s4
  have hlen2 : (encodeNat a ++ [OutSym.sep]).length + (encodeNatBits out).length + 1 = (encodeHeader a out).length := by
    simp [encodeHeader, encodeNat]; omega
  rw [hlen2] at s3 s4
  exact ((s0.seq (s1.seq (s2.seq (s3.seq s4)))).mono (by omega)).out (by simp)

/-- `d2Maj5Stmt` emits the exact 20-gate lifted `Maj5` encoding. -/
private theorem encode_fiveCopyMaj5 {n : Nat} (c : CTCircuit n) :
    let m := n + c.ancillas
    let o := fun r => 7 + r * m + c.output.val
    encodeQuantumGates ((fiveCopyMaj5Gates c).map liftPermToPhase) =
      (.gCNOT :: (encodeNat (o 0) ++ .sep :: (encodeNat 2 ++ [.sep]))) ++
      (.gToffoli :: (encodeNat (o 1) ++ .sep :: (encodeNat 2 ++ .sep :: (encodeNat 3 ++ [.sep])))) ++
      (.gCNOT :: (encodeNat (o 1) ++ .sep :: (encodeNat 2 ++ [.sep]))) ++
      ((.gToffoli :: (encodeNat (o 2) ++ .sep :: (encodeNat 2 ++ .sep :: (encodeNat 5 ++ [.sep])))) ++
       (.gToffoli :: (encodeNat 5 ++ .sep :: (encodeNat 3 ++ .sep :: (encodeNat 4 ++ [.sep])))) ++
       (.gToffoli :: (encodeNat (o 2) ++ .sep :: (encodeNat 2 ++ .sep :: (encodeNat 5 ++ [.sep])))) ++
       (.gToffoli :: (encodeNat (o 2) ++ .sep :: (encodeNat 2 ++ .sep :: (encodeNat 3 ++ [.sep])))) ++
       (.gCNOT :: (encodeNat (o 2) ++ .sep :: (encodeNat 2 ++ [.sep])))) ++
      ((.gToffoli :: (encodeNat (o 3) ++ .sep :: (encodeNat 2 ++ .sep :: (encodeNat 5 ++ [.sep])))) ++
       (.gToffoli :: (encodeNat 5 ++ .sep :: (encodeNat 3 ++ .sep :: (encodeNat 4 ++ [.sep])))) ++
       (.gToffoli :: (encodeNat (o 3) ++ .sep :: (encodeNat 2 ++ .sep :: (encodeNat 5 ++ [.sep])))) ++
       (.gToffoli :: (encodeNat (o 3) ++ .sep :: (encodeNat 2 ++ .sep :: (encodeNat 3 ++ [.sep])))) ++
       (.gCNOT :: (encodeNat (o 3) ++ .sep :: (encodeNat 2 ++ [.sep])))) ++
      ((.gToffoli :: (encodeNat (o 4) ++ .sep :: (encodeNat 2 ++ .sep :: (encodeNat 5 ++ [.sep])))) ++
       (.gToffoli :: (encodeNat 5 ++ .sep :: (encodeNat 3 ++ .sep :: (encodeNat 4 ++ [.sep])))) ++
       (.gToffoli :: (encodeNat (o 4) ++ .sep :: (encodeNat 2 ++ .sep :: (encodeNat 5 ++ [.sep])))) ++
       (.gToffoli :: (encodeNat (o 4) ++ .sep :: (encodeNat 2 ++ .sep :: (encodeNat 3 ++ [.sep])))) ++
       (.gCNOT :: (encodeNat (o 4) ++ .sep :: (encodeNat 2 ++ [.sep])))) ++
      ((.gCNOT :: (encodeNat 4 ++ .sep :: (encodeNat 6 ++ [.sep]))) ++
       (.gToffoli :: (encodeNat 2 ++ .sep :: (encodeNat 3 ++ .sep :: (encodeNat 6 ++ [.sep]))))) := by
  intro m o
  simp only [fiveCopyMaj5Gates, maj5Gates, incCounterGates, List.map_append, List.map_cons, List.map_nil,
    encodeQuantumGates_append, encodeQuantumGates, encodeQuantumGate, liftPermToPhase,
    List.append_nil, List.append_assoc, o, m]
  have h0 : 5 + 0 * (n + c.ancillas) + c.output.val + 2 = 7 + 0 * (n + c.ancillas) + c.output.val := by omega
  have h1 : 5 + 1 * (n + c.ancillas) + c.output.val + 2 = 7 + 1 * (n + c.ancillas) + c.output.val := by omega
  have h2 : 5 + 2 * (n + c.ancillas) + c.output.val + 2 = 7 + 2 * (n + c.ancillas) + c.output.val := by omega
  have h3 : 5 + 3 * (n + c.ancillas) + c.output.val + 2 = 7 + 3 * (n + c.ancillas) + c.output.val := by omega
  have h4 : 5 + 4 * (n + c.ancillas) + c.output.val + 2 = 7 + 4 * (n + c.ancillas) + c.output.val := by omega
  rw [h0, h1, h2, h3, h4]

private theorem d2Maj5_runs {n : Nat} {w : List OutSym} (c : CTCircuit n)
    (ρ : Regs 16) (p : Nat) (hc : D2Clean ρ)
    (hOut : ρ d2Out = c.output.val) (hM : ρ d2M = n + c.ancillas) (hA : ρ d2A ≤ 7 + 5 * (n + c.ancillas)) :
    let m := n + c.ancillas
    Runs w d2Maj5Stmt ρ p (setR ρ d2A (7 + 4 * m + c.output.val)) p
      (8000 * (7 + 5 * m) + 1000)
      (encodeQuantumGates ((fiveCopyMaj5Gates c).map liftPermToPhase)) := by
  intro m
  let o := fun r => 7 + r * m + c.output.val
  have h2 : (encodeNat 2).length ≤ 4 := by decide
  have h3 : (encodeNat 3).length ≤ 4 := by decide
  have h4 : (encodeNat 4).length ≤ 4 := by decide
  have h6 : (encodeNat 6).length ≤ 4 := by decide
  have s0 := clear_spec (w := w) d2A ρ p
  have s1 := d2IncN_runs (w := w) d2A 7 (setR ρ d2A 0) p
  have hρ1 : setR (setR ρ d2A 0) d2A (setR ρ d2A 0 d2A + 7) = setR ρ d2A 7 := by
    funext i; by_cases hi : i = d2A <;> simp [setR, hi]
  rw [hρ1] at s1
  have hc1 := d2Clean_setR hc d2A 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have s2 := copy_spec (w := w) d2Out d2A d2T (by decide) (by decide) (by decide) (setR ρ d2A 7) p hc1.2.2.2.2.1
  have hρ2 : setR (setR ρ d2A 7) d2A (setR ρ d2A 7 d2A + setR ρ d2A 7 d2Out) = setR ρ d2A (o 0) := by
    funext i; by_cases hi : i = d2A <;> (simp [setR, hi, hOut, o]; try omega)
  have hout2 : setR ρ d2A 7 d2Out = c.output.val := by simp [setR, hOut]
  rw [hρ2, hout2] at s2
  have hcO0 := d2Clean_setR hc d2A (o 0) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have s3 := d2Emit1C_runs (w := w) .gCNOT d2A 2 (by decide) (by decide) (setR ρ d2A (o 0)) p hcO0
  have ha0 : setR ρ d2A (o 0) d2A = o 0 := by simp [setR]
  rw [ha0] at s3
  -- Advance to o 1:
  have s4 := copy_spec (w := w) d2M d2A d2T (by decide) (by decide) (by decide) (setR ρ d2A (o 0)) p hcO0.2.2.2.2.1
  have hρ4 : setR (setR ρ d2A (o 0)) d2A (setR ρ d2A (o 0) d2A + setR ρ d2A (o 0) d2M) = setR ρ d2A (o 1) := by
    funext i; by_cases hi : i = d2A <;> (simp [setR, hi, hM, m, o]; try omega)
  have hm4 : setR ρ d2A (o 0) d2M = m := by simp [setR, hM, m]
  rw [hρ4, hm4] at s4
  have hcO1 := d2Clean_setR hc d2A (o 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have s5 := d2Emit1CC_runs (w := w) .gToffoli d2A 2 3 (by decide) (by decide) (setR ρ d2A (o 1)) p hcO1
  have s6 := d2Emit1C_runs (w := w) .gCNOT d2A 2 (by decide) (by decide) (setR ρ d2A (o 1)) p hcO1
  have ha1 : setR ρ d2A (o 1) d2A = o 1 := by simp [setR]
  rw [ha1] at s5 s6
  -- Advance to o 2:
  have s7 := copy_spec (w := w) d2M d2A d2T (by decide) (by decide) (by decide) (setR ρ d2A (o 1)) p hcO1.2.2.2.2.1
  have hρ7 : setR (setR ρ d2A (o 1)) d2A (setR ρ d2A (o 1) d2A + setR ρ d2A (o 1) d2M) = setR ρ d2A (o 2) := by
    funext i; by_cases hi : i = d2A <;> (simp [setR, hi, hM, m, o]; try omega)
  have hm7 : setR ρ d2A (o 1) d2M = m := by simp [setR, hM, m]
  rw [hρ7, hm7] at s7
  have hcO2 := d2Clean_setR hc d2A (o 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have s8 := d2EmitIncCounter_runs (w := w) d2A (by decide) (by decide) (setR ρ d2A (o 2)) p hcO2
  have ha2 : setR ρ d2A (o 2) d2A = o 2 := by simp [setR]
  rw [ha2] at s8
  -- Advance to o 3:
  have s9 := copy_spec (w := w) d2M d2A d2T (by decide) (by decide) (by decide) (setR ρ d2A (o 2)) p hcO2.2.2.2.2.1
  have hρ9 : setR (setR ρ d2A (o 2)) d2A (setR ρ d2A (o 2) d2A + setR ρ d2A (o 2) d2M) = setR ρ d2A (o 3) := by
    funext i; by_cases hi : i = d2A <;> (simp [setR, hi, hM, m, o]; try omega)
  have hm9 : setR ρ d2A (o 2) d2M = m := by simp [setR, hM, m]
  rw [hρ9, hm9] at s9
  have hcO3 := d2Clean_setR hc d2A (o 3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have s10 := d2EmitIncCounter_runs (w := w) d2A (by decide) (by decide) (setR ρ d2A (o 3)) p hcO3
  have ha3 : setR ρ d2A (o 3) d2A = o 3 := by simp [setR]
  rw [ha3] at s10
  -- Advance to o 4:
  have s11 := copy_spec (w := w) d2M d2A d2T (by decide) (by decide) (by decide) (setR ρ d2A (o 3)) p hcO3.2.2.2.2.1
  have hρ11 : setR (setR ρ d2A (o 3)) d2A (setR ρ d2A (o 3) d2A + setR ρ d2A (o 3) d2M) = setR ρ d2A (o 4) := by
    funext i; by_cases hi : i = d2A <;> (simp [setR, hi, hM, m, o]; try omega)
  have hm11 : setR ρ d2A (o 3) d2M = m := by simp [setR, hM, m]
  rw [hρ11, hm11] at s11
  have hcO4 := d2Clean_setR hc d2A (o 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have s12 := d2EmitIncCounter_runs (w := w) d2A (by decide) (by decide) (setR ρ d2A (o 4)) p hcO4
  have ha4 : setR ρ d2A (o 4) d2A = o 4 := by simp [setR]
  rw [ha4] at s12
  have s13 := d2EmitSyms_runs (w := w) (
    (.gCNOT :: (encodeNat 4 ++ (.sep :: (encodeNat 6 ++ [.sep])))) ++
    (.gToffoli :: (encodeNat 2 ++ (.sep :: (encodeNat 3 ++ (.sep :: (encodeNat 6 ++ [.sep])))))))
    (setR ρ d2A (o 4)) p
  have hall := s0.seq (s1.seq (s2.seq (s3.seq (s4.seq (s5.seq (s6.seq (s7.seq (s8.seq (s9.seq (s10.seq (s11.seq (s12.seq s13))))))))))))
  have hout_lt : c.output.val < m := c.output.isLt
  exact (hall.mono (by simp [o]; omega)).out (by rw [encode_fiveCopyMaj5]; simp [o, m, List.append_assoc])

/-- Full execution of `d2Header` from `regs0 16 n`. -/
private theorem d2Header_runs {n : Nat} (c : CTCircuit n) (p0 : Nat) (hp0 : p0 ≤ (encodeCTCircuit c).length) :
    let w := encodeCTCircuit c
    let m := n + c.ancillas
    let ρH := setR (setR (setR (regs0 16 n) d2Anc c.ancillas) d2Out c.output.val) d2M m
    Runs w d2Header (regs0 16 n) p0 ρH (encodeHeader c.ancillas c.output.val).length
      (w.length + 200 * (m + 1) ^ 2 + 2000 * m + 2000)
      (encodeHeader ((4 * n + 5 * c.ancillas + 5) + 2) 6) := by
  intro w m ρH
  have hc0 : D2Clean (regs0 16 n) := by simp [D2Clean, regs0]
  have hw1 : w = [] ++ (encodeNat c.ancillas ++ OutSym.sep :: (encodeNat c.output.val ++ OutSym.sep :: encodeCTGates c.gates)) := by
    simp [w, encodeCTCircuit, encodeHeader, List.append_assoc]
  have hw2 : w = (encodeNat c.ancillas ++ [OutSym.sep]) ++ (encodeNat c.output.val ++ OutSym.sep :: encodeCTGates c.gates) := by
    simp [w, encodeCTCircuit, encodeHeader, List.append_assoc]
  have s0 := Runs.rewind (w := w) (regs0 16 n) p0
  have s1 := d2ReadNat_runs (w := w) d2Anc (by decide) (by decide) (by decide) [] _ c.ancillas hw1 (regs0 16 n) hc0
  simp only [List.length_nil, Nat.zero_add] at s1
  have hr0a : regs0 16 n d2Anc = 0 := by simp [regs0]
  rw [hr0a] at s1
  have hlen1 : (encodeNatBits c.ancillas).length + 1 = (encodeNat c.ancillas ++ [OutSym.sep]).length := by simp [encodeNat]
  rw [hlen1] at s1
  have hc1 := d2Clean_setR hc0 d2Anc c.ancillas (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have s2 := d2ReadNat_runs (w := w) d2Out (by decide) (by decide) (by decide) (encodeNat c.ancillas ++ [OutSym.sep]) _ c.output.val hw2 (setR (regs0 16 n) d2Anc c.ancillas) hc1
  have hr1o : setR (regs0 16 n) d2Anc c.ancillas d2Out = 0 := by simp [setR, regs0]
  rw [hr1o] at s2
  have hlen2 : (encodeNat c.ancillas ++ [OutSym.sep]).length + (encodeNatBits c.output.val).length + 1 =
      (encodeHeader c.ancillas c.output.val).length := by
    simp [encodeHeader, encodeNat]; omega
  rw [hlen2] at s2
  let pH := (encodeHeader c.ancillas c.output.val).length
  let ρ2 := setR (setR (regs0 16 n) d2Anc c.ancillas) d2Out c.output.val
  have hc2 := d2Clean_setR hc1 d2Out c.output.val (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have s3 := copy_spec (w := w) d2N d2M d2T (by decide) (by decide) (by decide) ρ2 pH hc2.2.2.2.2.1
  have hρ3 : setR ρ2 d2M (ρ2 d2M + ρ2 d2N) = setR ρ2 d2M n := by
    funext i; by_cases hi : i = d2M <;> simp [ρ2, setR, regs0, hi]
  have hn3 : ρ2 d2N = n := by simp [ρ2, setR, regs0]
  rw [hρ3, hn3] at s3
  have hc3 := d2Clean_setR hc2 d2M n (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have s4 := copy_spec (w := w) d2Anc d2M d2T (by decide) (by decide) (by decide) (setR ρ2 d2M n) pH hc3.2.2.2.2.1
  have hρ4 : setR (setR ρ2 d2M n) d2M (setR ρ2 d2M n d2M + setR ρ2 d2M n d2Anc) = ρH := by
    funext i; by_cases hi : i = d2M <;> simp [ρH, ρ2, setR, hi, m]
  have ha4 : setR ρ2 d2M n d2Anc = c.ancillas := by simp [ρ2, setR]
  rw [hρ4, ha4] at s4
  have hcH := d2Clean_setR hc2 d2M m (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  -- Compute d2Tmp := 4*m + a + 7 = (4*n + 5*a + 5) + 2
  have s5 := copy_spec (w := w) d2M d2Tmp d2T (by decide) (by decide) (by decide) ρH pH hcH.2.2.2.2.1
  have hρ5 : setR ρH d2Tmp (ρH d2Tmp + ρH d2M) = setR ρH d2Tmp m := by
    funext i; by_cases hi : i = d2Tmp <;> simp [ρH, setR, regs0, hi]
  have hm5 : ρH d2M = m := by simp [ρH]
  rw [hρ5, hm5] at s5
  have s6 := copy_spec (w := w) d2M d2Tmp d2T (by decide) (by decide) (by decide) (setR ρH d2Tmp m) pH (by rw [setR_other _ _ (by decide)]; exact hcH.2.2.2.2.1)
  have hρ6 : setR (setR ρH d2Tmp m) d2Tmp (setR ρH d2Tmp m d2Tmp + setR ρH d2Tmp m d2M) = setR ρH d2Tmp (2 * m) := by
    funext i; by_cases hi : i = d2Tmp <;> (simp [ρH, setR, hi]; try omega)
  have hm6 : setR ρH d2Tmp m d2M = m := by simp [ρH, setR]
  rw [hρ6, hm6] at s6
  have s7 := copy_spec (w := w) d2M d2Tmp d2T (by decide) (by decide) (by decide) (setR ρH d2Tmp (2 * m)) pH (by rw [setR_other _ _ (by decide)]; exact hcH.2.2.2.2.1)
  have hρ7 : setR (setR ρH d2Tmp (2 * m)) d2Tmp (setR ρH d2Tmp (2 * m) d2Tmp + setR ρH d2Tmp (2 * m) d2M) = setR ρH d2Tmp (3 * m) := by
    funext i; by_cases hi : i = d2Tmp <;> (simp [ρH, setR, hi]; try omega)
  have hm7 : setR ρH d2Tmp (2 * m) d2M = m := by simp [ρH, setR]
  rw [hρ7, hm7] at s7
  have s8 := copy_spec (w := w) d2M d2Tmp d2T (by decide) (by decide) (by decide) (setR ρH d2Tmp (3 * m)) pH (by rw [setR_other _ _ (by decide)]; exact hcH.2.2.2.2.1)
  have hρ8 : setR (setR ρH d2Tmp (3 * m)) d2Tmp (setR ρH d2Tmp (3 * m) d2Tmp + setR ρH d2Tmp (3 * m) d2M) = setR ρH d2Tmp (4 * m) := by
    funext i; by_cases hi : i = d2Tmp <;> (simp [ρH, setR, hi]; try omega)
  have hm8 : setR ρH d2Tmp (3 * m) d2M = m := by simp [ρH, setR]
  rw [hρ8, hm8] at s8
  have s9 := copy_spec (w := w) d2Anc d2Tmp d2T (by decide) (by decide) (by decide) (setR ρH d2Tmp (4 * m)) pH (by rw [setR_other _ _ (by decide)]; exact hcH.2.2.2.2.1)
  have hρ9 : setR (setR ρH d2Tmp (4 * m)) d2Tmp (setR ρH d2Tmp (4 * m) d2Tmp + setR ρH d2Tmp (4 * m) d2Anc) = setR ρH d2Tmp (4 * m + c.ancillas) := by
    funext i; by_cases hi : i = d2Tmp <;> simp [ρH, setR, hi]
  have ha9 : setR ρH d2Tmp (4 * m) d2Anc = c.ancillas := by simp [ρH, setR]
  rw [hρ9, ha9] at s9
  have s10 := d2IncN_runs (w := w) d2Tmp 7 (setR ρH d2Tmp (4 * m + c.ancillas)) pH
  let anc' := (4 * n + 5 * c.ancillas + 5) + 2
  have hρ10 : setR (setR ρH d2Tmp (4 * m + c.ancillas)) d2Tmp (setR ρH d2Tmp (4 * m + c.ancillas) d2Tmp + 7) = setR ρH d2Tmp anc' := by
    funext i; by_cases hi : i = d2Tmp <;> (simp [setR, hi, anc', m]; try omega)
  rw [hρ10] at s10
  have s11 := emitNat_spec (w := w) d2Tmp d2Y d2Q d2Bit d2T (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (setR ρH d2Tmp anc') pH
    (by rw [setR_other _ _ (by decide)]; exact hcH.2.2.1)
    (by rw [setR_other _ _ (by decide)]; exact hcH.2.2.2.1)
    (by rw [setR_other _ _ (by decide)]; exact hcH.2.2.2.2.1)
  have h11r : setR (setR ρH d2Tmp anc') d2Y 0 = setR ρH d2Tmp anc' := by
    funext i; by_cases hi : i = d2Y
    · subst hi; simp [setR, ρH, regs0]
    · simp [setR, hi]
  have h11y : setR ρH d2Tmp anc' d2Y = 0 := by rw [setR_other _ _ (by decide)]; exact hcH.2.1
  have h11t : setR ρH d2Tmp anc' d2Tmp = anc' := by simp [setR]
  rw [h11r, h11y, h11t] at s11
  have s12 := d2EmitSyms_runs (w := w) (OutSym.sep :: (encodeNat 6 ++ [OutSym.sep])) (setR ρH d2Tmp anc') pH
  have s13 := clear_spec (w := w) d2Tmp (setR ρH d2Tmp anc') pH
  have h13r : setR (setR ρH d2Tmp anc') d2Tmp 0 = ρH := by
    funext i; by_cases hi : i = d2Tmp
    · subst hi; simp [setR, ρH, regs0]
    · simp [setR, hi]
  rw [h13r, h11t] at s13
  have hall := s0.seq (s1.seq (s2.seq (s3.seq (s4.seq (s5.seq (s6.seq (s7.seq (s8.seq (s9.seq (s10.seq (s11.seq (s12.seq s13))))))))))))
  have h6len : (encodeNat 6).length ≤ 4 := by decide
  have ha_le : c.ancillas ≤ m := by omega
  have ho_le : c.output.val ≤ m := Nat.le_of_lt c.output.isLt
  have hm1 : (c.ancillas + 1) * (31 * (2 * c.ancillas + 1) + 15) ≤ (m + 1) * (31 * (2 * m + 1) + 15) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hm2 : (c.output.val + 1) * (31 * (2 * c.output.val + 1) + 15) ≤ (m + 1) * (31 * (2 * m + 1) + 15) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hsq : (m + 1) * (31 * (2 * m + 1) + 15) ≤ 62 * (m + 1) ^ 2 + 15 * (m + 1) := by
    rw [Nat.pow_two]; grind
  have h1m : m + 1 ≤ (m + 1) ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_self (m + 1)
  have hw_eq : p0 ≤ w.length := hp0
  have hlen12 : (OutSym.sep :: (encodeNat 6 ++ [OutSym.sep])).length ≤ 6 := by simp; omega
  exact (hall.mono (by dsimp only [anc', m] at *; omega)).out (by simp [encodeHeader, anc'])

/-- Full execution of `d2FanOutAllStmt`. -/
private theorem d2FanOutAll_runs {n : Nat} {w : List OutSym} (a : Nat)
    (ρ : Regs 16) (p : Nat) (hc : D2Clean ρ)
    (hN : ρ d2N = n) (hAnc : ρ d2Anc = a) (hM : ρ d2M = n + a)
    (hSrc0 : ρ d2Src = 0) (hDst0 : ρ d2Dst = 0) (hIdx0 : ρ d2Idx = 0) :
    let m := n + a
    let ρ' := setR (setR (setR ρ d2Src (7 + 4 * m + a + n)) d2Dst (7 + 4 * m)) d2Idx 0
    Runs w d2FanOutAllStmt ρ p ρ' p
      (4 * ((n + 1) * (200 * (7 + 5 * m) + 40) + 100 * m + 150))
      (encodeQuantumGates ((fanOutAll a n).map liftPermToPhase)) := by
  intro m ρ'
  have s0 := d2IncN_runs (w := w) d2Dst 7 ρ p
  rw [hDst0, Nat.zero_add] at s0
  have hc0 := d2Clean_setR hc d2Dst 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have s1 := copy_spec (w := w) d2Anc d2Dst d2T (by decide) (by decide) (by decide) (setR ρ d2Dst 7) p hc0.2.2.2.2.1
  have hρ1 : setR (setR ρ d2Dst 7) d2Dst (setR ρ d2Dst 7 d2Dst + setR ρ d2Dst 7 d2Anc) = setR ρ d2Dst (7 + a) := by
    funext i; by_cases hi : i = d2Dst <;> simp [setR, hi, hAnc]
  have ha1 : setR ρ d2Dst 7 d2Anc = a := by simp [setR, hAnc]
  rw [hρ1, ha1] at s1
  have hc1 := d2Clean_setR hc d2Dst (7 + a) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  -- Copy 0:
  have c0 := d2FanOutCopy_runs (w := w) a n 0 (by omega) (setR ρ d2Dst (7 + a)) p hc1
    (by simp [setR, hN]) (by simp [setR, hAnc]) (by simp [setR, hM])
    (by simp [setR]) (by simp [setR, hSrc0]) (by simp [setR, hIdx0])
  let ρc0 := setR (setR (setR ρ d2Src (7 + 4 * m + a + n)) d2Dst (7 + 1 * m)) d2Idx 0
  have hrc0 : setR (setR (setR (setR ρ d2Dst (7 + a)) d2Src (7 + 4 * m + a + n)) d2Dst (7 + (0 + 1) * m)) d2Idx 0 = ρc0 := by
    funext i; by_cases h1 : i = d2Idx <;> by_cases h2 : i = d2Dst <;> by_cases h3 : i = d2Src <;> simp [ρc0, setR, h1, h2, h3]
  dsimp only at c0; rw [hrc0] at c0
  have hcc0 : D2Clean ρc0 := d2Clean_setR (d2Clean_setR (d2Clean_setR hc d2Src _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    d2Dst _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    d2Idx 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  -- Copy 1:
  have a1 := copy_spec (w := w) d2Anc d2Dst d2T (by decide) (by decide) (by decide) ρc0 p hcc0.2.2.2.2.1
  let ρa1 := setR (setR (setR ρ d2Src (7 + 4 * m + a + n)) d2Dst (7 + 1 * m + a)) d2Idx 0
  have hra1 : setR ρc0 d2Dst (ρc0 d2Dst + ρc0 d2Anc) = ρa1 := by
    funext i; by_cases h1 : i = d2Idx <;> by_cases h2 : i = d2Dst <;> by_cases h3 : i = d2Src <;> simp [ρa1, ρc0, setR, hAnc, h1, h2, h3]
  have haa1 : ρc0 d2Anc = a := by simp [ρc0, setR, hAnc]
  rw [hra1, haa1] at a1
  have hca1 : D2Clean ρa1 := d2Clean_setR (d2Clean_setR (d2Clean_setR hc d2Src _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    d2Dst _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    d2Idx 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have c1 := d2FanOutCopy_runs (w := w) a n 1 (by omega) ρa1 p hca1
    (by simp [ρa1, setR, hN]) (by simp [ρa1, setR, hAnc]) (by simp [ρa1, setR, hM])
    (by simp [ρa1, setR, m]) (by simp [ρa1, setR]; omega) (by simp [ρa1])
  let ρc1 := setR (setR (setR ρ d2Src (7 + 4 * m + a + n)) d2Dst (7 + 2 * m)) d2Idx 0
  have hrc1 : setR (setR (setR ρa1 d2Src (7 + 4 * m + a + n)) d2Dst (7 + (1 + 1) * m)) d2Idx 0 = ρc1 := by
    funext i; by_cases h1 : i = d2Idx <;> by_cases h2 : i = d2Dst <;> by_cases h3 : i = d2Src <;> simp [ρc1, ρa1, setR, h1, h2, h3]
  dsimp only at c1; rw [hrc1] at c1
  have hcc1 : D2Clean ρc1 := d2Clean_setR (d2Clean_setR (d2Clean_setR hc d2Src _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    d2Dst _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    d2Idx 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  -- Copy 2:
  have a2 := copy_spec (w := w) d2Anc d2Dst d2T (by decide) (by decide) (by decide) ρc1 p hcc1.2.2.2.2.1
  let ρa2 := setR (setR (setR ρ d2Src (7 + 4 * m + a + n)) d2Dst (7 + 2 * m + a)) d2Idx 0
  have hra2 : setR ρc1 d2Dst (ρc1 d2Dst + ρc1 d2Anc) = ρa2 := by
    funext i; by_cases h1 : i = d2Idx <;> by_cases h2 : i = d2Dst <;> by_cases h3 : i = d2Src <;> simp [ρa2, ρc1, setR, hAnc, h1, h2, h3]
  have haa2 : ρc1 d2Anc = a := by simp [ρc1, setR, hAnc]
  rw [hra2, haa2] at a2
  have hca2 : D2Clean ρa2 := d2Clean_setR (d2Clean_setR (d2Clean_setR hc d2Src _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    d2Dst _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    d2Idx 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have c2 := d2FanOutCopy_runs (w := w) a n 2 (by omega) ρa2 p hca2
    (by simp [ρa2, setR, hN]) (by simp [ρa2, setR, hAnc]) (by simp [ρa2, setR, hM])
    (by simp [ρa2, setR, m]) (by simp [ρa2, setR]; omega) (by simp [ρa2])
  let ρc2 := setR (setR (setR ρ d2Src (7 + 4 * m + a + n)) d2Dst (7 + 3 * m)) d2Idx 0
  have hrc2 : setR (setR (setR ρa2 d2Src (7 + 4 * m + a + n)) d2Dst (7 + (2 + 1) * m)) d2Idx 0 = ρc2 := by
    funext i; by_cases h1 : i = d2Idx <;> by_cases h2 : i = d2Dst <;> by_cases h3 : i = d2Src <;> simp [ρc2, ρa2, setR, h1, h2, h3]
  dsimp only at c2; rw [hrc2] at c2
  have hcc2 : D2Clean ρc2 := d2Clean_setR (d2Clean_setR (d2Clean_setR hc d2Src _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    d2Dst _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    d2Idx 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  -- Copy 3:
  have a3 := copy_spec (w := w) d2Anc d2Dst d2T (by decide) (by decide) (by decide) ρc2 p hcc2.2.2.2.2.1
  let ρa3 := setR (setR (setR ρ d2Src (7 + 4 * m + a + n)) d2Dst (7 + 3 * m + a)) d2Idx 0
  have hra3 : setR ρc2 d2Dst (ρc2 d2Dst + ρc2 d2Anc) = ρa3 := by
    funext i; by_cases h1 : i = d2Idx <;> by_cases h2 : i = d2Dst <;> by_cases h3 : i = d2Src <;> simp [ρa3, ρc2, setR, hAnc, h1, h2, h3]
  have haa3 : ρc2 d2Anc = a := by simp [ρc2, setR, hAnc]
  rw [hra3, haa3] at a3
  have hca3 : D2Clean ρa3 := d2Clean_setR (d2Clean_setR (d2Clean_setR hc d2Src _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    d2Dst _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    d2Idx 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have c3 := d2FanOutCopy_runs (w := w) a n 3 (by omega) ρa3 p hca3
    (by simp [ρa3, setR, hN]) (by simp [ρa3, setR, hAnc]) (by simp [ρa3, setR, hM])
    (by simp [ρa3, setR, m]) (by simp [ρa3, setR]; omega) (by simp [ρa3])
  have hrc3 : setR (setR (setR ρa3 d2Src (7 + 4 * m + a + n)) d2Dst (7 + (3 + 1) * m)) d2Idx 0 = ρ' := by
    funext i; by_cases h1 : i = d2Idx <;> by_cases h2 : i = d2Dst <;> by_cases h3 : i = d2Src <;> simp [ρ', ρa3, setR, h1, h2, h3]
  dsimp only at c3; rw [hrc3] at c3
  have hall := s0.seq (s1.seq (c0.seq (a1.seq (c1.seq (a2.seq (c2.seq (a3.seq c3)))))))
  have h4 : 4 * ((n + 1) * (200 * (7 + 5 * (n + a)) + 40)) + 400 * (n + a) + 600 =
      4 * ((n + 1) * (200 * (7 + 5 * (n + a)) + 40) + 100 * (n + a) + 150) := by grind
  exact (hall.mono (by dsimp only [m] at *; omega)).out (by simp [fanOutAll, encodeQuantumGates_append, List.append_assoc])

/-- One copy-pass step (`d2CopyStep`) for copies 1..4 of `d2Compiler`. -/
private theorem d2CopyStep_runs {n : Nat} (c : CTCircuit n) (r : Nat) (hr : r < 4)
    (ρin : Regs 16) (hc : D2Clean ρin) (hG : ρin d2G = 0)
    (hO : ρin d2Off = 5 + r * (n + c.ancillas) + 2)
    (hA : ρin d2A ≤ n + (4 * n + 5 * c.ancillas + 5) + 2)
    (hB : ρin d2B ≤ n + (4 * n + 5 * c.ancillas + 5) + 2)
    (hMr : ρin d2M = n + c.ancillas) (hOutr : ρin d2Out = c.output.val) :
    let w := encodeCTCircuit c
    let m := n + c.ancillas
    let M := n + (4 * n + 5 * c.ancillas + 5)
    let W := M + 2
    ∃ ρout, D2Clean ρout ∧ ρout d2G = 0 ∧ ρout d2Off = 5 + (r + 1) * m + 2 ∧
      ρout d2A ≤ W ∧ ρout d2B ≤ W ∧ ρout d2M = m ∧ ρout d2Out = c.output.val ∧
      Runs w d2CopyStep ρin w.length ρout w.length
        (w.length + 200 * (m + 1) ^ 2 + 100 * m + 100 + (c.gates.length + 1) * (d2GateCost W + 4) + 5)
        (encodeQuantumGates (simCTGates (shiftCTGates (M := M) (5 + (r + 1) * m) (by
          have : (r + 1) * m ≤ 4 * m := Nat.mul_le_mul_right m (by omega); omega) c.gates))) := by
  intro w m M W
  let hdr := encodeHeader c.ancillas c.output.val
  have hw : w = hdr ++ encodeCTGates c.gates := rfl
  have sk := d2SkipHeader_runs (w := w) c.ancillas c.output.val (encodeCTGates c.gates) hw ρin w.length (Nat.le_refl _) hc
  have cp := copy_spec (w := w) d2M d2Off d2T (by decide) (by decide) (by decide) ρin hdr.length hc.2.2.2.2.1
  have hO' : ρin d2Off + ρin d2M = 5 + (r + 1) * m + 2 := by rw [hO, hMr, Nat.succ_mul]; dsimp only [m]; omega
  rw [hO', hMr] at cp
  have hc' := d2Clean_setR hc d2Off (5 + (r + 1) * m + 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨ρout, hco, hGo, hOo, hAo, hBo, hpro, sP⟩ :=
    d2SimPass_runs (M := M) (5 + (r + 1) * m) (by
      have : (r + 1) * m ≤ 4 * m := Nat.mul_le_mul_right m (by omega); omega)
      hdr c.gates hw (setR ρin d2Off (5 + (r + 1) * m + 2)) hc'
      (by simp [setR, hG]) (by simp [setR]) (by simp [setR]; exact hA) (by simp [setR]; exact hB)
  have ha_le : c.ancillas ≤ m := by omega
  have ho_le : c.output.val ≤ m := Nat.le_of_lt c.output.isLt
  have hm1 : (c.ancillas + 1) * (31 * (2 * c.ancillas + 1) + 15) ≤ (m + 1) * (31 * (2 * m + 1) + 15) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hm2 : (c.output.val + 1) * (31 * (2 * c.output.val + 1) + 15) ≤ (m + 1) * (31 * (2 * m + 1) + 15) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hsq : (m + 1) * (31 * (2 * m + 1) + 15) ≤ 62 * (m + 1) ^ 2 + 15 * (m + 1) := by
    rw [Nat.pow_two]; grind
  have h1m : m + 1 ≤ (m + 1) ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_self (m + 1)
  have hGC_eq : d2GateCost (M + 2) = d2GateCost W := rfl
  rw [hGC_eq] at sP
  refine ⟨ρout, hco, hGo, hOo, hAo, hBo,
    by rw [hpro d2M (by decide) (by decide) (by decide)]; simp [setR, hMr, m],
    by rw [hpro d2Out (by decide) (by decide) (by decide)]; simp [setR, hOutr], ?_⟩
  exact ((sk.seq (cp.seq sP)).mono (by omega)).out (by simp)

/-- Prefix of `d2Compiler`: header + fan-out + `H 1` + `d2Off := 7`. -/
private theorem d2Compiler_prefix_runs {n : Nat} (c : CTCircuit n) :
    let w := encodeCTCircuit c
    let m := n + c.ancillas
    let ρH := setR (setR (setR (regs0 16 n) d2Anc c.ancillas) d2Out c.output.val) d2M m
    let ρF := setR (setR (setR ρH d2Src (7 + 4 * m + c.ancillas + n)) d2Dst (7 + 4 * m)) d2Idx 0
    let ρP0 := setR ρF d2Off 7
    Runs w d2Pre
      (regs0 16 n) w.length ρP0 (encodeHeader c.ancillas c.output.val).length
      (w.length + 200 * (m + 1) ^ 2 + 2000 * m + 2000 +
       (4 * ((n + 1) * (200 * (7 + 5 * m) + 40) + 100 * m + 150) +
        ((OutSym.gH :: (encodeNat 1 ++ [OutSym.sep])).length + 1 + (7 + 1))))
      (encodeHeader ((4 * n + 5 * c.ancillas + 5) + 2) 6 ++
       (encodeQuantumGates ((fanOutAll c.ancillas n).map liftPermToPhase) ++
        ((.gH :: (encodeNat 1 ++ [.sep])) ++ []))) := by
  intro w m ρH ρF ρP0
  let hdr := encodeHeader c.ancillas c.output.val
  have sHdr := d2Header_runs c w.length (Nat.le_refl _)
  have hcH : D2Clean ρH :=
    d2Clean_setR (d2Clean_setR (d2Clean_setR (by simp [D2Clean, regs0])
      d2Anc _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      d2Out _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      d2M _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have sFO := d2FanOutAll_runs (n := n) (w := w) c.ancillas ρH hdr.length hcH
    (by simp [ρH, setR, regs0]) (by simp [ρH, setR]) (by simp [ρH, m])
    (by simp [ρH, setR, regs0]) (by simp [ρH, setR, regs0]) (by simp [ρH, setR, regs0])
  have sH1 := d2EmitSyms_runs (w := w) (.gH :: (encodeNat 1 ++ [.sep])) ρF hdr.length
  have sOff0 := d2IncN_runs (w := w) d2Off 7 ρF hdr.length
  have hOff0_eq : setR ρF d2Off (ρF d2Off + 7) = ρP0 := by
    funext i; by_cases hi : i = d2Off <;> simp [ρP0, ρF, ρH, setR, regs0, hi]
  rw [hOff0_eq] at sOff0
  dsimp only at sHdr sFO
  exact sHdr.seq (sFO.seq (sH1.seq sOff0))

/-- Tail of `d2Compiler`: 5 simulation passes + `d2Maj5Stmt`. -/
private theorem d2Compiler_tail_runs {n : Nat} (c : CTCircuit n)
    (ρP0 : Regs 16) (hcP0 : D2Clean ρP0)
    (hG : ρP0 d2G = 0) (hOff : ρP0 d2Off = 7)
    (hA : ρP0 d2A ≤ n + (4 * n + 5 * c.ancillas + 5) + 2)
    (hB : ρP0 d2B ≤ n + (4 * n + 5 * c.ancillas + 5) + 2)
    (hM : ρP0 d2M = n + c.ancillas) (hOut : ρP0 d2Out = c.output.val) :
    let w := encodeCTCircuit c
    let m := n + c.ancillas
    let M := n + (4 * n + 5 * c.ancillas + 5)
    let W := M + 2
    ∃ ρend,
      Runs w d2Tail ρP0 (encodeHeader c.ancillas c.output.val).length ρend w.length
        (4 * w.length + 5 * ((c.gates.length + 1) * (d2GateCost W + 4)) +
         800 * (m + 1) ^ 2 + 8400 * (7 + 5 * m) + 2000)
        (encodeQuantumGates (simCTGates (fiveCopyCTGates c)) ++
         encodeQuantumGates ((fiveCopyMaj5Gates c).map liftPermToPhase)) := by
  intro w m M W
  let hdr := encodeHeader c.ancillas c.output.val
  have hw : w = hdr ++ encodeCTGates c.gates := rfl
  obtain ⟨ρ0, hc0, hG0, hO0, hA0, hB0, hpr0, sPass0⟩ :=
    d2SimPass_runs (M := M) (5 + 0 * m) (by omega) hdr c.gates hw ρP0 hcP0 hG (by omega) hA hB
  have hM0 : ρ0 d2M = m := by rw [hpr0 d2M (by decide) (by decide) (by decide)]; exact hM
  have hOut0 : ρ0 d2Out = c.output.val := by rw [hpr0 d2Out (by decide) (by decide) (by decide)]; exact hOut
  obtain ⟨ρ1, hc1, hG1, hO1, hA1, hB1, hM1, hOut1, sPass1⟩ := d2CopyStep_runs c 0 (by omega) ρ0 hc0 hG0 hO0 hA0 hB0 hM0 hOut0
  obtain ⟨ρ2, hc2, hG2, hO2, hA2, hB2, hM2, hOut2, sPass2⟩ := d2CopyStep_runs c 1 (by omega) ρ1 hc1 hG1 hO1 hA1 hB1 hM1 hOut1
  obtain ⟨ρ3, hc3, hG3, hO3, hA3, hB3, hM3, hOut3, sPass3⟩ := d2CopyStep_runs c 2 (by omega) ρ2 hc2 hG2 hO2 hA2 hB2 hM2 hOut2
  obtain ⟨ρ4, hc4, hG4, hO4, hA4, hB4, hM4, hOut4, sPass4⟩ := d2CopyStep_runs c 3 (by omega) ρ3 hc3 hG3 hO3 hA3 hB3 hM3 hOut3
  have sMaj := d2Maj5_runs (w := w) c ρ4 w.length hc4 hOut4 hM4 (by omega)
  dsimp only at sMaj
  have sTail := sPass0.seq (sPass1.seq (sPass2.seq (sPass3.seq (sPass4.seq sMaj))))
  have hGC_eq : d2GateCost (M + 2) = d2GateCost W := rfl
  rw [hGC_eq] at sTail
  refine ⟨setR ρ4 d2A (7 + 4 * m + c.output.val), (sTail.mono ?_).out ?_⟩
  · have hw_eq : (encodeCTCircuit c).length = w.length := rfl
    rw [hw_eq]
    generalize (c.gates.length + 1) * (d2GateCost W + 4) = G
    generalize (m + 1) ^ 2 = Sm
    omega
  · simp only [fiveCopyCTGates, simCTGates_append, encodeQuantumGates_append, List.append_assoc, m, M]

/-- Helper: cost arithmetic for `d2Compiler_runs`, kept separate from `Runs` terms. -/
private theorem d2Compiler_cost_arith (n a L G F m W : Nat)
    (hW : W = 7 + 5 * m) (hm : m = n + a) (_hL : n + a ≤ W)
    (hF : F = (n + 1) * (200 * W + 40))
    (hH1 : (OutSym.gH :: (encodeNat 1 ++ [OutSym.sep])).length ≤ 4) :
    (L + 200 * (m + 1) ^ 2 + 2000 * m + 2000 +
      (4 * ((n + 1) * (200 * (7 + 5 * m) + 40) + 100 * m + 150) +
       ((OutSym.gH :: (encodeNat 1 ++ [OutSym.sep])).length + 1 + (7 + 1)))) +
    (4 * L + G + 800 * (m + 1) ^ 2 + 8400 * (7 + 5 * m) + 2000) ≤
    5 * L + G + 4 * F + 2000 * (W + 1) ^ 2 + 20000 * W + 10000 := by
  have hmW : m + 1 ≤ W + 1 := by omega
  have hm2W2 : (m + 1) ^ 2 ≤ (W + 1) ^ 2 := by
    rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_le_mul hmW hmW
  rw [hW] at hF
  rw [hF]
  have h4 : 4 * ((n + 1) * (200 * (7 + 5 * m) + 40) + 100 * m + 150) =
      4 * ((n + 1) * (200 * (7 + 5 * m) + 40)) + 400 * m + 600 := by
    rw [Nat.mul_add, Nat.mul_add]; omega
  rw [h4]
  omega

/-- End-to-end execution of `d2Compiler` on `encodeCTCircuit c`, emitting `encodeQuantumCircuit (compileCTToQ c)`. -/
private theorem d2Compiler_runs {n : Nat} (c : CTCircuit n) :
    let w := encodeCTCircuit c
    let W := n + (4 * n + 5 * c.ancillas + 5) + 2
    ∃ ρ' p' cost,
      cost ≤ 5 * w.length + 5 * ((c.gates.length + 1) * (d2GateCost W + 4)) +
             4 * ((n + 1) * (200 * W + 40)) + 2000 * (W + 1) ^ 2 + 20000 * W + 10000 ∧
      Exec w d2Compiler (regs0 16 n) w.length ρ' p' cost (encodeQuantumCircuit (compileCTToQ c)) := by
  intro w W
  let m := n + c.ancillas
  let ρH := setR (setR (setR (regs0 16 n) d2Anc c.ancillas) d2Out c.output.val) d2M m
  let ρF := setR (setR (setR ρH d2Src (7 + 4 * m + c.ancillas + n)) d2Dst (7 + 4 * m)) d2Idx 0
  let ρP0 := setR ρF d2Off 7
  have hcH : D2Clean ρH :=
    d2Clean_setR (d2Clean_setR (d2Clean_setR (by simp [D2Clean, regs0])
      d2Anc _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      d2Out _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      d2M _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hcF : D2Clean ρF :=
    d2Clean_setR (d2Clean_setR (d2Clean_setR hcH d2Src _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      d2Dst _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      d2Idx 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hcP0 : D2Clean ρP0 := d2Clean_setR hcF d2Off 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have sPre := d2Compiler_prefix_runs c
  obtain ⟨ρend, sTail⟩ := d2Compiler_tail_runs c ρP0 hcP0
    (by simp [ρP0, ρF, ρH, setR, regs0]) (by simp [ρP0])
    (by simp [ρP0, ρF, ρH, setR, regs0]) (by simp [ρP0, ρF, ρH, setR, regs0])
    (by simp [ρP0, ρF, ρH, setR, m]) (by simp [ρP0, ρF, ρH, setR])
  dsimp only at sPre sTail
  have hSeq := sPre.seq sTail
  have hOut :
      (encodeHeader ((4 * n + 5 * c.ancillas + 5) + 2) 6 ++
        (encodeQuantumGates ((fanOutAll c.ancillas n).map liftPermToPhase) ++
          ((.gH :: (encodeNat 1 ++ [.sep])) ++ []))) ++
      (encodeQuantumGates (simCTGates (fiveCopyCTGates c)) ++
        encodeQuantumGates ((fiveCopyMaj5Gates c).map liftPermToPhase)) =
      encodeQuantumCircuit (compileCTToQ c) := by
    simp only [encodeQuantumCircuit, compileCTToQ, encodeQuantumGates_append,
      encodeQuantumGates, encodeQuantumGate, List.nil_append, List.append_assoc, List.cons_append]
  have h1len : (encodeNat 1).length ≤ 2 := by decide
  have hH1 : (OutSym.gH :: (encodeNat 1 ++ [OutSym.sep])).length ≤ 4 := by simp; omega
  have hCost := d2Compiler_cost_arith n c.ancillas w.length
    (5 * ((c.gates.length + 1) * (d2GateCost W + 4)))
    ((n + 1) * (200 * W + 40)) m W (by omega) rfl (by omega) rfl hH1
  obtain ⟨cost, hcle, hexec⟩ := (hSeq.mono hCost).out hOut
  exact ⟨ρend, w.length, cost, hcle, hexec⟩

/-- **Direction 2 P-Uniformity (PROVED, ZERO `sorry`):**
    Compiling a P-uniform polynomial-size complex Clifford+T family into dyadic
    `{X, CNOT, Toffoli, H}` preserves P-uniformity. -/
theorem compileFamilyCTToQ_pUniform (f : CTFamily)
    (hU : PUniformCT f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length)) :
    PUniformQuantum (compileFamilyCTToQ f) := by
  obtain ⟨Lb, hLb, hlen⟩ := RM.PolyTimeComputable.length_bound hU
  have hn : PolyBounded (fun n => n) :=
    PolyBounded.mono (fun n => by rw [Nat.pow_one]; omega) (PolyBounded.succ_pow 1)
  have hW : PolyBounded (fun n => n + (4 * n + 5 * (f n).ancillas + 5) + 2) :=
    PolyBounded.add (PolyBounded.add hn
      (PolyBounded.add (PolyBounded.add (PolyBounded.scale 4 hn) (PolyBounded.scale 5 hAnc)) (PolyBounded.const 5)))
      (PolyBounded.const 2)
  have hW1 : PolyBounded (fun n => n + (4 * n + 5 * (f n).ancillas + 5) + 2 + 1) :=
    PolyBounded.add hW (PolyBounded.const 1)
  have hW2 : PolyBounded (fun n => (n + (4 * n + 5 * (f n).ancillas + 5) + 2 + 1) ^ 2) := by
    obtain ⟨c, k, h⟩ := hW1
    refine ⟨c * c, k + k, fun n => ?_⟩
    have hn1 := h n
    calc (n + (4 * n + 5 * (f n).ancillas + 5) + 2 + 1) ^ 2
        = (n + (4 * n + 5 * (f n).ancillas + 5) + 2 + 1) * (n + (4 * n + 5 * (f n).ancillas + 5) + 2 + 1) := Nat.pow_two _
      _ ≤ (c * (n + 1) ^ k) * (c * (n + 1) ^ k) := Nat.mul_le_mul hn1 hn1
      _ = (c * c) * ((n + 1) ^ k * (n + 1) ^ k) := by ac_rfl
      _ = (c * c) * (n + 1) ^ (k + k) := by rw [← Nat.pow_add]
  have hGC : PolyBounded (fun n => d2GateCost (n + (4 * n + 5 * (f n).ancillas + 5) + 2) + 4) := by
    unfold d2GateCost
    exact PolyBounded.add (PolyBounded.add (PolyBounded.scale 1000 hW2) (PolyBounded.const 500)) (PolyBounded.const 4)
  have hP1 : PolyBounded (fun n => ((f n).gates.length + 1) * (d2GateCost (n + (4 * n + 5 * (f n).ancillas + 5) + 2) + 4)) := by
    obtain ⟨c1, k1, h1⟩ := PolyBounded.add hGates (PolyBounded.const 1)
    obtain ⟨c2, k2, h2⟩ := hGC
    refine ⟨c1 * c2, k1 + k2, fun n => ?_⟩
    calc ((f n).gates.length + 1) * (d2GateCost (n + (4 * n + 5 * (f n).ancillas + 5) + 2) + 4)
        ≤ (c1 * (n + 1) ^ k1) * (c2 * (n + 1) ^ k2) := Nat.mul_le_mul (h1 n) (h2 n)
      _ = (c1 * c2) * ((n + 1) ^ k1 * (n + 1) ^ k2) := by ac_rfl
      _ = (c1 * c2) * (n + 1) ^ (k1 + k2) := by rw [← Nat.pow_add]
  have hP2 : PolyBounded (fun n => (n + 1) * (200 * (n + (4 * n + 5 * (f n).ancillas + 5) + 2) + 40)) := by
    obtain ⟨c1, k1, h1⟩ := PolyBounded.add hn (PolyBounded.const 1)
    obtain ⟨c2, k2, h2⟩ := PolyBounded.add (PolyBounded.scale 200 hW) (PolyBounded.const 40)
    refine ⟨c1 * c2, k1 + k2, fun n => ?_⟩
    calc (n + 1) * (200 * (n + (4 * n + 5 * (f n).ancillas + 5) + 2) + 40)
        ≤ (c1 * (n + 1) ^ k1) * (c2 * (n + 1) ^ k2) := Nat.mul_le_mul (h1 n) (h2 n)
      _ = (c1 * c2) * ((n + 1) ^ k1 * (n + 1) ^ k2) := by ac_rfl
      _ = (c1 * c2) * (n + 1) ^ (k1 + k2) := by rw [← Nat.pow_add]
  have hCost : PolyBounded (fun n =>
      5 * Lb n + 5 * (((f n).gates.length + 1) * (d2GateCost (n + (4 * n + 5 * (f n).ancillas + 5) + 2) + 4)) +
      4 * ((n + 1) * (200 * (n + (4 * n + 5 * (f n).ancillas + 5) + 2) + 40)) +
      2000 * (n + (4 * n + 5 * (f n).ancillas + 5) + 2 + 1) ^ 2 +
      20000 * (n + (4 * n + 5 * (f n).ancillas + 5) + 2) + 10000) :=
    PolyBounded.add
      (PolyBounded.add
        (PolyBounded.add
          (PolyBounded.add
            (PolyBounded.add (PolyBounded.scale 5 hLb) (PolyBounded.scale 5 hP1))
            (PolyBounded.scale 4 hP2))
          (PolyBounded.scale 2000 hW2))
        (PolyBounded.scale 20000 hW))
      (PolyBounded.const 10000)
  exact RM.polyTime_compose hU d2Compiler (fun n => encodeQuantumCircuit (compileFamilyCTToQ f n)) _ hCost (fun n => by
    obtain ⟨ρ', p', cost, hle, hexec⟩ := d2Compiler_runs (f n)
    have hl : 5 * (encodeCTCircuit (f n)).length ≤ 5 * Lb n := Nat.mul_le_mul_left 5 (hlen n)
    refine ⟨ρ', p', cost, ?_, hexec⟩
    exact Nat.le_trans hle (by omega))

end D2Uniformity

/-- **Direction 2 Headline Theorem:**
    Every language in `ComplexCliffordTUniformBQP` is in `UniformBQP`. -/
theorem complexCliffordTUniformBQP_subset_uniformBQP :
    ∀ L, ComplexCliffordTUniformBQP L → UniformBQP L := by
  intro L ⟨f, hU, hAnc, hGates, hDec⟩
  have hn : PolyBounded (fun n => n) :=
    PolyBounded.mono (fun n => by rw [Nat.pow_one]; omega) (PolyBounded.succ_pow 1)
  have hAnc' : PolyBounded (fun n => (compileFamilyCTToQ f n).ancillas) :=
    PolyBounded.add (PolyBounded.add (PolyBounded.add (PolyBounded.scale 4 hn) (PolyBounded.scale 5 hAnc)) (PolyBounded.const 5)) (PolyBounded.const 2)
  have hGates' : PolyBounded (fun n => (compileFamilyCTToQ f n).gates.length) :=
    PolyBounded.mono (fun n => compileCTToQ_size (f n))
      (PolyBounded.add (PolyBounded.add (PolyBounded.scale 4 hn) (PolyBounded.scale 25 hGates)) (PolyBounded.const 21))
  exact ⟨compileFamilyCTToQ f, compileFamilyCTToQ_pUniform f hU hAnc hGates,
    hAnc', hGates', compileFamilyCTToQ_decides f L hDec⟩

/-! ## Section 5: Top-Level Equivalence & Corollaries -/

/-- **Main Bridge Theorem (Pointwise Equivalence):**
    The repository's dyadic `{X, CNOT, Toffoli, H}` `UniformBQP` class coincides
    EXACTLY with standard complex `{H, S, T, CNOT}` Clifford+T `ComplexCliffordTUniformBQP`. -/
theorem uniformBQP_iff_complexCliffordTUniformBQP (L : Language) :
    UniformBQP L ↔ ComplexCliffordTUniformBQP L :=
  ⟨uniformBQP_subset_complexCliffordTUniformBQP L,
   complexCliffordTUniformBQP_subset_uniformBQP L⟩

/-- **Main Bridge Theorem (Class Equality):**
    `UniformBQP = ComplexCliffordTUniformBQP`. -/
theorem uniformBQP_eq_complexCliffordTUniformBQP :
    UniformBQP = ComplexCliffordTUniformBQP :=
  funext fun L => propext (uniformBQP_iff_complexCliffordTUniformBQP L)

/-- **Corollary 1 (Shor Factoring in Standard Complex Clifford+T UniformBQP):**
    Eliminates any restricted-model caveat on `Stage4RMEmitFactoring.factoringInUniformBQP`:
    `FactoringLang` is unconditionally in standard complex `{H, S, T, CNOT}` `UniformBQP`. -/
theorem factoring_in_complexCliffordTUniformBQP :
    ComplexCliffordTUniformBQP Stage4.FactoringLang :=
  uniformBQP_subset_complexCliffordTUniformBQP _ Stage4.RMEmitFactoring.factoringInUniformBQP

/-- **Corollary 2 (7-Pillar Unified Frontier in Standard Complex Clifford+T UniformBQP):**
    Eliminates any restricted-model caveat on `UnifiedFrontier.AllSevenCoreCompressionOpen`:
    all seven simulation pillars' core compression statements are jointly equivalent to
    `UniformP = ComplexCliffordTUniformBQP`. -/
theorem allSevenCoreCompressionOpen_iff_complexCliffordT :
    UnifiedFrontier.AllSevenCoreCompressionOpen ↔
      (∀ L, UniformP L ↔ ComplexCliffordTUniformBQP L) := by
  rw [UnifiedFrontier.allSevenCoreCompression_iff_P_eq_BQP, P_eq_BQP_uniform]
  constructor
  · intro h L
    have hL : UniformP L ↔ UniformBQP L := by rw [h]
    exact hL.trans (uniformBQP_iff_complexCliffordTUniformBQP L)
  · intro h
    funext L
    exact propext ((h L).trans (uniformBQP_iff_complexCliffordTUniformBQP L).symm)

end CliffordTBridge
end PvsBQP
