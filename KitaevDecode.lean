import ShorAnalytic

/-!
# Stage 3, piece 4: trig-free bottom-up Kitaev decoder

Input: for each level `j < L` integer estimate numerators `Est = (a_j, b_j)` (with `S` shots,
`ĉ_j = a_j/S`, `ŝ_j = b_j/S`).  The decoder uses ONLY sign checks of the four integer forms
`a`, `a + b`, `b`, `b - a` (`ellZ`), halving, adding `1/2`, and rounding `8u` to the nearest
integer (the top 3 fractional bits); all intermediate values are dyadic rationals
`v / 2^(L+3-j)`.  (A formal integer-register / NAND implementation is Stage 4 work; here the
decoder is a Lean function on `Rat`.)

* Base (`j = L-1`, `base_correct`): the sign pattern of `(ĉ, ĉ+ŝ, ŝ, ŝ-ĉ)` picks an octant
  centre `(2k+1)/16`, within `1/16 + 1/32 = 3/32 < 1/8` of `2^(L-1) φ` on the circle.
  (Proved by an exhaustive 32-way case split on `⌊32θ⌋ mod 32`.)
* Step (`stepSelect_correct`): from an estimate within `ε ≤ 3/32` of `2θ`, the candidates
  `u₀ = φ̃/2`, `u₁ = u₀ + 1/2`; one sign check of the form for the octant nearest `u₀` picks
  the right one, giving error `ε/2` for `θ`.
* `decode_correct`: error `(3/32)/2^(L-1)` for `φ`; `decode_precision`: with
  `L = numLevels N = 2(⌊log₂N⌋+1)+1`, `2N²·error < 1`, i.e. `error < 1/(2N²)`.

The decoder's hypothesis is the trig-free predicate `MarginOK θ e` at every level
("each form has the correct sign whenever the true phase is within `7/32` of the form's
positive/negative direction").  `marginOK_of_close` derives it, for any `TrigModel`, from
`|ĉ - cos 2πθ| < 1/8` and `|ŝ - sin 2πθ| < 1/8` (exactly the plan's hypothesis).
Everything here is fully proved; the `TrigModel` input is supplied concretely by
`creal_trigModel` (`CReal.lean`, `trig_model_exists`).
-/

set_option linter.unusedSimpArgs false

namespace PvsBQP
namespace Kitaev
open Analytic

/-- Integer estimate numerators `(a, b)`; `ĉ = a/S`, `ŝ = b/S` for `S` shots. -/
structure Est where
  a : Int
  b : Int

/-- The octant forms on integer numerators: `a`, `a + b`, `b`, `b - a`. -/
def ellZ (d : Nat) (e : Est) : Int :=
  match d with
  | 0 => e.a
  | 1 => e.a + e.b
  | 2 => e.b
  | _ => e.b - e.a

/-- Trig-free sign hypothesis at one level (true phase `θ`, in turns). -/
def MarginOK (θ : Rat) (e : Est) : Prop :=
  ∀ d : Nat, d < 4 →
    (NearT θ ((d : Rat) / 8) (7/32) → 0 < ellZ d e) ∧
    (NearT θ ((d : Rat) / 8 + 1/2) (7/32) → ellZ d e < 0)

def baseSector (e : Est) : Nat :=
  if 0 < ellZ 0 e then
    if 0 < ellZ 1 e then
      if 0 < ellZ 2 e then (if 0 < ellZ 3 e then 1 else 0) else 7
    else 6
  else
    if 0 < ellZ 1 e then 2
    else if 0 < ellZ 2 e then 3
    else if 0 < ellZ 3 e then 4 else 5

def baseCenter (e : Est) : Rat := (2 * (baseSector e : Rat) + 1) / 16

theorem base_correct (θ : Rat) (e : Est) (hM : MarginOK θ e) :
    NearT θ (baseCenter e) (3/32) := by
  have hfl1 := Rat.floor_le (32 * θ)
  have hfl2 := Rat.lt_floor_add_one (32 * θ)
  generalize hF : (32 * θ).floor = F at hfl1 hfl2
  have hdiv := Int.emod_add_mul_ediv F 32
  have hlo := Int.emod_nonneg F (by decide : (32 : Int) ≠ 0)
  have hhi := Int.emod_lt_of_pos F (by decide : (0 : Int) < 32)
  generalize F / 32 = q at hdiv
  generalize F % 32 = i at hdiv hlo hhi
  have hcast : (F : Rat) = (i : Rat) + 32 * (q : Rat) := by
    rw [← hdiv]; push_cast; grind
  push_cast at hfl2
  rw [hcast] at hfl1 hfl2
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
  rcases hcases with hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase
  · -- 32θ ∈ [32q+0, 32q+1)
    have hi : i = 0 := hcase
    subst hi
    have s0 : 0 < ellZ 0 e := (hM 0 (by decide)).1 ⟨q + (0), by grind, by grind⟩
    have s1 : 0 < ellZ 1 e := (hM 1 (by decide)).1 ⟨q + (0), by grind, by grind⟩
    have s3 : ¬ 0 < ellZ 3 e := by
      have := (hM 3 (by decide)).2 ⟨q + (-1), by grind, by grind⟩; omega
    by_cases s2 : 0 < ellZ 2 e
    ·
      have hk : baseSector e = 0 := by simp [baseSector, s0, s1, s3, s2]
      rw [baseCenter, hk]
      exact ⟨q + (0), by grind, by grind⟩
    ·
      have hk : baseSector e = 7 := by simp [baseSector, s0, s1, s3, s2]
      rw [baseCenter, hk]
      exact ⟨q + (-1), by grind, by grind⟩
  · -- 32θ ∈ [32q+1, 32q+2)
    have hi : i = 1 := hcase
    subst hi
    have s0 : 0 < ellZ 0 e := (hM 0 (by decide)).1 ⟨q + (0), by grind, by grind⟩
    have s1 : 0 < ellZ 1 e := (hM 1 (by decide)).1 ⟨q + (0), by grind, by grind⟩
    have s2 : 0 < ellZ 2 e := (hM 2 (by decide)).1 ⟨q + (0), by grind, by grind⟩
    have s3 : ¬ 0 < ellZ 3 e := by
      have := (hM 3 (by decide)).2 ⟨q + (-1), by grind, by grind⟩; omega
    have hk : baseSector e = 0 := by simp [baseSector, s0, s1, s2, s3]
    rw [baseCenter, hk]
    exact ⟨q + (0), by grind, by grind⟩
  · -- 32θ ∈ [32q+2, 32q+3)
    have hi : i = 2 := hcase
    subst hi
    have s0 : 0 < ellZ 0 e := (hM 0 (by decide)).1 ⟨q + (0), by grind, by grind⟩
    have s1 : 0 < ellZ 1 e := (hM 1 (by decide)).1 ⟨q + (0), by grind, by grind⟩
    have s2 : 0 < ellZ 2 e := (hM 2 (by decide)).1 ⟨q + (0), by grind, by grind⟩
    have s3 : ¬ 0 < ellZ 3 e := by
      have := (hM 3 (by decide)).2 ⟨q + (-1), by grind, by grind⟩; omega
    have hk : baseSector e = 0 := by simp [baseSector, s0, s1, s2, s3]
    rw [baseCenter, hk]
    exact ⟨q + (0), by grind, by grind⟩
  · -- 32θ ∈ [32q+3, 32q+4)
    have hi : i = 3 := hcase
    subst hi
    have s0 : 0 < ellZ 0 e := (hM 0 (by decide)).1 ⟨q + (0), by grind, by grind⟩
    have s1 : 0 < ellZ 1 e := (hM 1 (by decide)).1 ⟨q + (0), by grind, by grind⟩
    have s2 : 0 < ellZ 2 e := (hM 2 (by decide)).1 ⟨q + (0), by grind, by grind⟩
    by_cases s3 : 0 < ellZ 3 e
    ·
      have hk : baseSector e = 1 := by simp [baseSector, s0, s1, s2, s3]
      rw [baseCenter, hk]
      exact ⟨q + (0), by grind, by grind⟩
    ·
      have hk : baseSector e = 0 := by simp [baseSector, s0, s1, s2, s3]
      rw [baseCenter, hk]
      exact ⟨q + (0), by grind, by grind⟩
  · -- 32θ ∈ [32q+4, 32q+5)
    have hi : i = 4 := hcase
    subst hi
    have s0 : 0 < ellZ 0 e := (hM 0 (by decide)).1 ⟨q + (0), by grind, by grind⟩
    have s1 : 0 < ellZ 1 e := (hM 1 (by decide)).1 ⟨q + (0), by grind, by grind⟩
    have s2 : 0 < ellZ 2 e := (hM 2 (by decide)).1 ⟨q + (0), by grind, by grind⟩
    by_cases s3 : 0 < ellZ 3 e
    ·
      have hk : baseSector e = 1 := by simp [baseSector, s0, s1, s2, s3]
      rw [baseCenter, hk]
      exact ⟨q + (0), by grind, by grind⟩
    ·
      have hk : baseSector e = 0 := by simp [baseSector, s0, s1, s2, s3]
      rw [baseCenter, hk]
      exact ⟨q + (0), by grind, by grind⟩
  · -- 32θ ∈ [32q+5, 32q+6)
    have hi : i = 5 := hcase
    subst hi
    have s0 : 0 < ellZ 0 e := (hM 0 (by decide)).1 ⟨q + (0), by grind, by grind⟩
    have s1 : 0 < ellZ 1 e := (hM 1 (by decide)).1 ⟨q + (0), by grind, by grind⟩
    have s2 : 0 < ellZ 2 e := (hM 2 (by decide)).1 ⟨q + (0), by grind, by grind⟩
    have s3 : 0 < ellZ 3 e := (hM 3 (by decide)).1 ⟨q + (0), by grind, by grind⟩
    have hk : baseSector e = 1 := by simp [baseSector, s0, s1, s2, s3]
    rw [baseCenter, hk]
    exact ⟨q + (0), by grind, by grind⟩
  · -- 32θ ∈ [32q+6, 32q+7)
    have hi : i = 6 := hcase
    subst hi
    have s0 : 0 < ellZ 0 e := (hM 0 (by decide)).1 ⟨q + (0), by grind, by grind⟩
    have s1 : 0 < ellZ 1 e := (hM 1 (by decide)).1 ⟨q + (0), by grind, by grind⟩
    have s2 : 0 < ellZ 2 e := (hM 2 (by decide)).1 ⟨q + (0), by grind, by grind⟩
    have s3 : 0 < ellZ 3 e := (hM 3 (by decide)).1 ⟨q + (0), by grind, by grind⟩
    have hk : baseSector e = 1 := by simp [baseSector, s0, s1, s2, s3]
    rw [baseCenter, hk]
    exact ⟨q + (0), by grind, by grind⟩
  · -- 32θ ∈ [32q+7, 32q+8)
    have hi : i = 7 := hcase
    subst hi
    have s1 : 0 < ellZ 1 e := (hM 1 (by decide)).1 ⟨q + (0), by grind, by grind⟩
    have s2 : 0 < ellZ 2 e := (hM 2 (by decide)).1 ⟨q + (0), by grind, by grind⟩
    have s3 : 0 < ellZ 3 e := (hM 3 (by decide)).1 ⟨q + (0), by grind, by grind⟩
    by_cases s0 : 0 < ellZ 0 e
    ·
      have hk : baseSector e = 1 := by simp [baseSector, s1, s2, s3, s0]
      rw [baseCenter, hk]
      exact ⟨q + (0), by grind, by grind⟩
    ·
      have hk : baseSector e = 2 := by simp [baseSector, s1, s2, s3, s0]
      rw [baseCenter, hk]
      exact ⟨q + (0), by grind, by grind⟩
  · -- 32θ ∈ [32q+8, 32q+9)
    have hi : i = 8 := hcase
    subst hi
    have s1 : 0 < ellZ 1 e := (hM 1 (by decide)).1 ⟨q + (0), by grind, by grind⟩
    have s2 : 0 < ellZ 2 e := (hM 2 (by decide)).1 ⟨q + (0), by grind, by grind⟩
    have s3 : 0 < ellZ 3 e := (hM 3 (by decide)).1 ⟨q + (0), by grind, by grind⟩
    by_cases s0 : 0 < ellZ 0 e
    ·
      have hk : baseSector e = 1 := by simp [baseSector, s1, s2, s3, s0]
      rw [baseCenter, hk]
      exact ⟨q + (0), by grind, by grind⟩
    ·
      have hk : baseSector e = 2 := by simp [baseSector, s1, s2, s3, s0]
      rw [baseCenter, hk]
      exact ⟨q + (0), by grind, by grind⟩
  · -- 32θ ∈ [32q+9, 32q+10)
    have hi : i = 9 := hcase
    subst hi
    have s0 : ¬ 0 < ellZ 0 e := by
      have := (hM 0 (by decide)).2 ⟨q + (0), by grind, by grind⟩; omega
    have s1 : 0 < ellZ 1 e := (hM 1 (by decide)).1 ⟨q + (0), by grind, by grind⟩
    have s2 : 0 < ellZ 2 e := (hM 2 (by decide)).1 ⟨q + (0), by grind, by grind⟩
    have s3 : 0 < ellZ 3 e := (hM 3 (by decide)).1 ⟨q + (0), by grind, by grind⟩
    have hk : baseSector e = 2 := by simp [baseSector, s0, s1, s2, s3]
    rw [baseCenter, hk]
    exact ⟨q + (0), by grind, by grind⟩
  · -- 32θ ∈ [32q+10, 32q+11)
    have hi : i = 10 := hcase
    subst hi
    have s0 : ¬ 0 < ellZ 0 e := by
      have := (hM 0 (by decide)).2 ⟨q + (0), by grind, by grind⟩; omega
    have s1 : 0 < ellZ 1 e := (hM 1 (by decide)).1 ⟨q + (0), by grind, by grind⟩
    have s2 : 0 < ellZ 2 e := (hM 2 (by decide)).1 ⟨q + (0), by grind, by grind⟩
    have s3 : 0 < ellZ 3 e := (hM 3 (by decide)).1 ⟨q + (0), by grind, by grind⟩
    have hk : baseSector e = 2 := by simp [baseSector, s0, s1, s2, s3]
    rw [baseCenter, hk]
    exact ⟨q + (0), by grind, by grind⟩
  · -- 32θ ∈ [32q+11, 32q+12)
    have hi : i = 11 := hcase
    subst hi
    have s0 : ¬ 0 < ellZ 0 e := by
      have := (hM 0 (by decide)).2 ⟨q + (0), by grind, by grind⟩; omega
    have s2 : 0 < ellZ 2 e := (hM 2 (by decide)).1 ⟨q + (0), by grind, by grind⟩
    have s3 : 0 < ellZ 3 e := (hM 3 (by decide)).1 ⟨q + (0), by grind, by grind⟩
    by_cases s1 : 0 < ellZ 1 e
    ·
      have hk : baseSector e = 2 := by simp [baseSector, s0, s2, s3, s1]
      rw [baseCenter, hk]
      exact ⟨q + (0), by grind, by grind⟩
    ·
      have hk : baseSector e = 3 := by simp [baseSector, s0, s2, s3, s1]
      rw [baseCenter, hk]
      exact ⟨q + (0), by grind, by grind⟩
  · -- 32θ ∈ [32q+12, 32q+13)
    have hi : i = 12 := hcase
    subst hi
    have s0 : ¬ 0 < ellZ 0 e := by
      have := (hM 0 (by decide)).2 ⟨q + (0), by grind, by grind⟩; omega
    have s2 : 0 < ellZ 2 e := (hM 2 (by decide)).1 ⟨q + (0), by grind, by grind⟩
    have s3 : 0 < ellZ 3 e := (hM 3 (by decide)).1 ⟨q + (0), by grind, by grind⟩
    by_cases s1 : 0 < ellZ 1 e
    ·
      have hk : baseSector e = 2 := by simp [baseSector, s0, s2, s3, s1]
      rw [baseCenter, hk]
      exact ⟨q + (0), by grind, by grind⟩
    ·
      have hk : baseSector e = 3 := by simp [baseSector, s0, s2, s3, s1]
      rw [baseCenter, hk]
      exact ⟨q + (0), by grind, by grind⟩
  · -- 32θ ∈ [32q+13, 32q+14)
    have hi : i = 13 := hcase
    subst hi
    have s0 : ¬ 0 < ellZ 0 e := by
      have := (hM 0 (by decide)).2 ⟨q + (0), by grind, by grind⟩; omega
    have s1 : ¬ 0 < ellZ 1 e := by
      have := (hM 1 (by decide)).2 ⟨q + (0), by grind, by grind⟩; omega
    have s2 : 0 < ellZ 2 e := (hM 2 (by decide)).1 ⟨q + (0), by grind, by grind⟩
    have s3 : 0 < ellZ 3 e := (hM 3 (by decide)).1 ⟨q + (0), by grind, by grind⟩
    have hk : baseSector e = 3 := by simp [baseSector, s0, s1, s2, s3]
    rw [baseCenter, hk]
    exact ⟨q + (0), by grind, by grind⟩
  · -- 32θ ∈ [32q+14, 32q+15)
    have hi : i = 14 := hcase
    subst hi
    have s0 : ¬ 0 < ellZ 0 e := by
      have := (hM 0 (by decide)).2 ⟨q + (0), by grind, by grind⟩; omega
    have s1 : ¬ 0 < ellZ 1 e := by
      have := (hM 1 (by decide)).2 ⟨q + (0), by grind, by grind⟩; omega
    have s2 : 0 < ellZ 2 e := (hM 2 (by decide)).1 ⟨q + (0), by grind, by grind⟩
    have s3 : 0 < ellZ 3 e := (hM 3 (by decide)).1 ⟨q + (0), by grind, by grind⟩
    have hk : baseSector e = 3 := by simp [baseSector, s0, s1, s2, s3]
    rw [baseCenter, hk]
    exact ⟨q + (0), by grind, by grind⟩
  · -- 32θ ∈ [32q+15, 32q+16)
    have hi : i = 15 := hcase
    subst hi
    have s0 : ¬ 0 < ellZ 0 e := by
      have := (hM 0 (by decide)).2 ⟨q + (0), by grind, by grind⟩; omega
    have s1 : ¬ 0 < ellZ 1 e := by
      have := (hM 1 (by decide)).2 ⟨q + (0), by grind, by grind⟩; omega
    have s3 : 0 < ellZ 3 e := (hM 3 (by decide)).1 ⟨q + (0), by grind, by grind⟩
    by_cases s2 : 0 < ellZ 2 e
    ·
      have hk : baseSector e = 3 := by simp [baseSector, s0, s1, s3, s2]
      rw [baseCenter, hk]
      exact ⟨q + (0), by grind, by grind⟩
    ·
      have hk : baseSector e = 4 := by simp [baseSector, s0, s1, s3, s2]
      rw [baseCenter, hk]
      exact ⟨q + (0), by grind, by grind⟩
  · -- 32θ ∈ [32q+16, 32q+17)
    have hi : i = 16 := hcase
    subst hi
    have s0 : ¬ 0 < ellZ 0 e := by
      have := (hM 0 (by decide)).2 ⟨q + (0), by grind, by grind⟩; omega
    have s1 : ¬ 0 < ellZ 1 e := by
      have := (hM 1 (by decide)).2 ⟨q + (0), by grind, by grind⟩; omega
    have s3 : 0 < ellZ 3 e := (hM 3 (by decide)).1 ⟨q + (0), by grind, by grind⟩
    by_cases s2 : 0 < ellZ 2 e
    ·
      have hk : baseSector e = 3 := by simp [baseSector, s0, s1, s3, s2]
      rw [baseCenter, hk]
      exact ⟨q + (0), by grind, by grind⟩
    ·
      have hk : baseSector e = 4 := by simp [baseSector, s0, s1, s3, s2]
      rw [baseCenter, hk]
      exact ⟨q + (0), by grind, by grind⟩
  · -- 32θ ∈ [32q+17, 32q+18)
    have hi : i = 17 := hcase
    subst hi
    have s0 : ¬ 0 < ellZ 0 e := by
      have := (hM 0 (by decide)).2 ⟨q + (0), by grind, by grind⟩; omega
    have s1 : ¬ 0 < ellZ 1 e := by
      have := (hM 1 (by decide)).2 ⟨q + (0), by grind, by grind⟩; omega
    have s2 : ¬ 0 < ellZ 2 e := by
      have := (hM 2 (by decide)).2 ⟨q + (0), by grind, by grind⟩; omega
    have s3 : 0 < ellZ 3 e := (hM 3 (by decide)).1 ⟨q + (0), by grind, by grind⟩
    have hk : baseSector e = 4 := by simp [baseSector, s0, s1, s2, s3]
    rw [baseCenter, hk]
    exact ⟨q + (0), by grind, by grind⟩
  · -- 32θ ∈ [32q+18, 32q+19)
    have hi : i = 18 := hcase
    subst hi
    have s0 : ¬ 0 < ellZ 0 e := by
      have := (hM 0 (by decide)).2 ⟨q + (0), by grind, by grind⟩; omega
    have s1 : ¬ 0 < ellZ 1 e := by
      have := (hM 1 (by decide)).2 ⟨q + (0), by grind, by grind⟩; omega
    have s2 : ¬ 0 < ellZ 2 e := by
      have := (hM 2 (by decide)).2 ⟨q + (0), by grind, by grind⟩; omega
    have s3 : 0 < ellZ 3 e := (hM 3 (by decide)).1 ⟨q + (0), by grind, by grind⟩
    have hk : baseSector e = 4 := by simp [baseSector, s0, s1, s2, s3]
    rw [baseCenter, hk]
    exact ⟨q + (0), by grind, by grind⟩
  · -- 32θ ∈ [32q+19, 32q+20)
    have hi : i = 19 := hcase
    subst hi
    have s0 : ¬ 0 < ellZ 0 e := by
      have := (hM 0 (by decide)).2 ⟨q + (0), by grind, by grind⟩; omega
    have s1 : ¬ 0 < ellZ 1 e := by
      have := (hM 1 (by decide)).2 ⟨q + (0), by grind, by grind⟩; omega
    have s2 : ¬ 0 < ellZ 2 e := by
      have := (hM 2 (by decide)).2 ⟨q + (0), by grind, by grind⟩; omega
    by_cases s3 : 0 < ellZ 3 e
    ·
      have hk : baseSector e = 4 := by simp [baseSector, s0, s1, s2, s3]
      rw [baseCenter, hk]
      exact ⟨q + (0), by grind, by grind⟩
    ·
      have hk : baseSector e = 5 := by simp [baseSector, s0, s1, s2, s3]
      rw [baseCenter, hk]
      exact ⟨q + (0), by grind, by grind⟩
  · -- 32θ ∈ [32q+20, 32q+21)
    have hi : i = 20 := hcase
    subst hi
    have s0 : ¬ 0 < ellZ 0 e := by
      have := (hM 0 (by decide)).2 ⟨q + (0), by grind, by grind⟩; omega
    have s1 : ¬ 0 < ellZ 1 e := by
      have := (hM 1 (by decide)).2 ⟨q + (0), by grind, by grind⟩; omega
    have s2 : ¬ 0 < ellZ 2 e := by
      have := (hM 2 (by decide)).2 ⟨q + (0), by grind, by grind⟩; omega
    by_cases s3 : 0 < ellZ 3 e
    ·
      have hk : baseSector e = 4 := by simp [baseSector, s0, s1, s2, s3]
      rw [baseCenter, hk]
      exact ⟨q + (0), by grind, by grind⟩
    ·
      have hk : baseSector e = 5 := by simp [baseSector, s0, s1, s2, s3]
      rw [baseCenter, hk]
      exact ⟨q + (0), by grind, by grind⟩
  · -- 32θ ∈ [32q+21, 32q+22)
    have hi : i = 21 := hcase
    subst hi
    have s0 : ¬ 0 < ellZ 0 e := by
      have := (hM 0 (by decide)).2 ⟨q + (0), by grind, by grind⟩; omega
    have s1 : ¬ 0 < ellZ 1 e := by
      have := (hM 1 (by decide)).2 ⟨q + (0), by grind, by grind⟩; omega
    have s2 : ¬ 0 < ellZ 2 e := by
      have := (hM 2 (by decide)).2 ⟨q + (0), by grind, by grind⟩; omega
    have s3 : ¬ 0 < ellZ 3 e := by
      have := (hM 3 (by decide)).2 ⟨q + (0), by grind, by grind⟩; omega
    have hk : baseSector e = 5 := by simp [baseSector, s0, s1, s2, s3]
    rw [baseCenter, hk]
    exact ⟨q + (0), by grind, by grind⟩
  · -- 32θ ∈ [32q+22, 32q+23)
    have hi : i = 22 := hcase
    subst hi
    have s0 : ¬ 0 < ellZ 0 e := by
      have := (hM 0 (by decide)).2 ⟨q + (0), by grind, by grind⟩; omega
    have s1 : ¬ 0 < ellZ 1 e := by
      have := (hM 1 (by decide)).2 ⟨q + (0), by grind, by grind⟩; omega
    have s2 : ¬ 0 < ellZ 2 e := by
      have := (hM 2 (by decide)).2 ⟨q + (0), by grind, by grind⟩; omega
    have s3 : ¬ 0 < ellZ 3 e := by
      have := (hM 3 (by decide)).2 ⟨q + (0), by grind, by grind⟩; omega
    have hk : baseSector e = 5 := by simp [baseSector, s0, s1, s2, s3]
    rw [baseCenter, hk]
    exact ⟨q + (0), by grind, by grind⟩
  · -- 32θ ∈ [32q+23, 32q+24)
    have hi : i = 23 := hcase
    subst hi
    have s1 : ¬ 0 < ellZ 1 e := by
      have := (hM 1 (by decide)).2 ⟨q + (0), by grind, by grind⟩; omega
    have s2 : ¬ 0 < ellZ 2 e := by
      have := (hM 2 (by decide)).2 ⟨q + (0), by grind, by grind⟩; omega
    have s3 : ¬ 0 < ellZ 3 e := by
      have := (hM 3 (by decide)).2 ⟨q + (0), by grind, by grind⟩; omega
    by_cases s0 : 0 < ellZ 0 e
    ·
      have hk : baseSector e = 6 := by simp [baseSector, s1, s2, s3, s0]
      rw [baseCenter, hk]
      exact ⟨q + (0), by grind, by grind⟩
    ·
      have hk : baseSector e = 5 := by simp [baseSector, s1, s2, s3, s0]
      rw [baseCenter, hk]
      exact ⟨q + (0), by grind, by grind⟩
  · -- 32θ ∈ [32q+24, 32q+25)
    have hi : i = 24 := hcase
    subst hi
    have s1 : ¬ 0 < ellZ 1 e := by
      have := (hM 1 (by decide)).2 ⟨q + (0), by grind, by grind⟩; omega
    have s2 : ¬ 0 < ellZ 2 e := by
      have := (hM 2 (by decide)).2 ⟨q + (0), by grind, by grind⟩; omega
    have s3 : ¬ 0 < ellZ 3 e := by
      have := (hM 3 (by decide)).2 ⟨q + (0), by grind, by grind⟩; omega
    by_cases s0 : 0 < ellZ 0 e
    ·
      have hk : baseSector e = 6 := by simp [baseSector, s1, s2, s3, s0]
      rw [baseCenter, hk]
      exact ⟨q + (0), by grind, by grind⟩
    ·
      have hk : baseSector e = 5 := by simp [baseSector, s1, s2, s3, s0]
      rw [baseCenter, hk]
      exact ⟨q + (0), by grind, by grind⟩
  · -- 32θ ∈ [32q+25, 32q+26)
    have hi : i = 25 := hcase
    subst hi
    have s0 : 0 < ellZ 0 e := (hM 0 (by decide)).1 ⟨q + (1), by grind, by grind⟩
    have s1 : ¬ 0 < ellZ 1 e := by
      have := (hM 1 (by decide)).2 ⟨q + (0), by grind, by grind⟩; omega
    have s2 : ¬ 0 < ellZ 2 e := by
      have := (hM 2 (by decide)).2 ⟨q + (0), by grind, by grind⟩; omega
    have s3 : ¬ 0 < ellZ 3 e := by
      have := (hM 3 (by decide)).2 ⟨q + (0), by grind, by grind⟩; omega
    have hk : baseSector e = 6 := by simp [baseSector, s0, s1, s2, s3]
    rw [baseCenter, hk]
    exact ⟨q + (0), by grind, by grind⟩
  · -- 32θ ∈ [32q+26, 32q+27)
    have hi : i = 26 := hcase
    subst hi
    have s0 : 0 < ellZ 0 e := (hM 0 (by decide)).1 ⟨q + (1), by grind, by grind⟩
    have s1 : ¬ 0 < ellZ 1 e := by
      have := (hM 1 (by decide)).2 ⟨q + (0), by grind, by grind⟩; omega
    have s2 : ¬ 0 < ellZ 2 e := by
      have := (hM 2 (by decide)).2 ⟨q + (0), by grind, by grind⟩; omega
    have s3 : ¬ 0 < ellZ 3 e := by
      have := (hM 3 (by decide)).2 ⟨q + (0), by grind, by grind⟩; omega
    have hk : baseSector e = 6 := by simp [baseSector, s0, s1, s2, s3]
    rw [baseCenter, hk]
    exact ⟨q + (0), by grind, by grind⟩
  · -- 32θ ∈ [32q+27, 32q+28)
    have hi : i = 27 := hcase
    subst hi
    have s0 : 0 < ellZ 0 e := (hM 0 (by decide)).1 ⟨q + (1), by grind, by grind⟩
    have s2 : ¬ 0 < ellZ 2 e := by
      have := (hM 2 (by decide)).2 ⟨q + (0), by grind, by grind⟩; omega
    have s3 : ¬ 0 < ellZ 3 e := by
      have := (hM 3 (by decide)).2 ⟨q + (0), by grind, by grind⟩; omega
    by_cases s1 : 0 < ellZ 1 e
    ·
      have hk : baseSector e = 7 := by simp [baseSector, s0, s2, s3, s1]
      rw [baseCenter, hk]
      exact ⟨q + (0), by grind, by grind⟩
    ·
      have hk : baseSector e = 6 := by simp [baseSector, s0, s2, s3, s1]
      rw [baseCenter, hk]
      exact ⟨q + (0), by grind, by grind⟩
  · -- 32θ ∈ [32q+28, 32q+29)
    have hi : i = 28 := hcase
    subst hi
    have s0 : 0 < ellZ 0 e := (hM 0 (by decide)).1 ⟨q + (1), by grind, by grind⟩
    have s2 : ¬ 0 < ellZ 2 e := by
      have := (hM 2 (by decide)).2 ⟨q + (0), by grind, by grind⟩; omega
    have s3 : ¬ 0 < ellZ 3 e := by
      have := (hM 3 (by decide)).2 ⟨q + (0), by grind, by grind⟩; omega
    by_cases s1 : 0 < ellZ 1 e
    ·
      have hk : baseSector e = 7 := by simp [baseSector, s0, s2, s3, s1]
      rw [baseCenter, hk]
      exact ⟨q + (0), by grind, by grind⟩
    ·
      have hk : baseSector e = 6 := by simp [baseSector, s0, s2, s3, s1]
      rw [baseCenter, hk]
      exact ⟨q + (0), by grind, by grind⟩
  · -- 32θ ∈ [32q+29, 32q+30)
    have hi : i = 29 := hcase
    subst hi
    have s0 : 0 < ellZ 0 e := (hM 0 (by decide)).1 ⟨q + (1), by grind, by grind⟩
    have s1 : 0 < ellZ 1 e := (hM 1 (by decide)).1 ⟨q + (1), by grind, by grind⟩
    have s2 : ¬ 0 < ellZ 2 e := by
      have := (hM 2 (by decide)).2 ⟨q + (0), by grind, by grind⟩; omega
    have s3 : ¬ 0 < ellZ 3 e := by
      have := (hM 3 (by decide)).2 ⟨q + (0), by grind, by grind⟩; omega
    have hk : baseSector e = 7 := by simp [baseSector, s0, s1, s2, s3]
    rw [baseCenter, hk]
    exact ⟨q + (0), by grind, by grind⟩
  · -- 32θ ∈ [32q+30, 32q+31)
    have hi : i = 30 := hcase
    subst hi
    have s0 : 0 < ellZ 0 e := (hM 0 (by decide)).1 ⟨q + (1), by grind, by grind⟩
    have s1 : 0 < ellZ 1 e := (hM 1 (by decide)).1 ⟨q + (1), by grind, by grind⟩
    have s2 : ¬ 0 < ellZ 2 e := by
      have := (hM 2 (by decide)).2 ⟨q + (0), by grind, by grind⟩; omega
    have s3 : ¬ 0 < ellZ 3 e := by
      have := (hM 3 (by decide)).2 ⟨q + (0), by grind, by grind⟩; omega
    have hk : baseSector e = 7 := by simp [baseSector, s0, s1, s2, s3]
    rw [baseCenter, hk]
    exact ⟨q + (0), by grind, by grind⟩
  · -- 32θ ∈ [32q+31, 32q+32)
    have hi : i = 31 := hcase
    subst hi
    have s0 : 0 < ellZ 0 e := (hM 0 (by decide)).1 ⟨q + (1), by grind, by grind⟩
    have s1 : 0 < ellZ 1 e := (hM 1 (by decide)).1 ⟨q + (1), by grind, by grind⟩
    have s3 : ¬ 0 < ellZ 3 e := by
      have := (hM 3 (by decide)).2 ⟨q + (0), by grind, by grind⟩; omega
    by_cases s2 : 0 < ellZ 2 e
    ·
      have hk : baseSector e = 0 := by simp [baseSector, s0, s1, s3, s2]
      rw [baseCenter, hk]
      exact ⟨q + (1), by grind, by grind⟩
    ·
      have hk : baseSector e = 7 := by simp [baseSector, s0, s1, s3, s2]
      rw [baseCenter, hk]
      exact ⟨q + (0), by grind, by grind⟩

/-! ### Step `j+1 → j` -/

/-- Nearest octant index `d` to `u` (`|u - d/8| ≤ 1/16`); only the top fractional bits matter. -/
def nearestOct (u : Rat) : Int := (8 * u + 1/2).floor

/-- One decoding step: candidates `u₀ = φ/2`, `u₁ = u₀ + 1/2`; select with one sign check. -/
def stepSelect (φ : Rat) (e : Est) : Rat :=
  let u0 := φ / 2
  let d := nearestOct u0
  let ρ := (d % 4).toNat
  let q := d / 4
  if (if q % 2 = 0 then 0 < ellZ ρ e else ellZ ρ e < 0) then u0 else u0 + 1/2

theorem stepSelect_correct (θ φ ε : Rat) (e : Est) (hε : ε ≤ 3/32)
    (hnear : NearT (2 * θ) φ ε) (hM : MarginOK θ e) :
    NearT θ (stepSelect φ e) (ε / 2) := by
  obtain ⟨k, hk1, hk2⟩ := hnear
  -- nearest octant
  have hd1 := Rat.floor_le (8 * (φ / 2) + 1/2)
  have hd2 := Rat.lt_floor_add_one (8 * (φ / 2) + 1/2)
  have hdef : nearestOct (φ / 2) = (8 * (φ / 2) + 1/2).floor := rfl
  generalize hD : (8 * (φ / 2) + 1/2).floor = d at hd1 hd2 hdef
  push_cast at hd2
  have hdm := Int.emod_add_mul_ediv d 4
  have hρ0 := Int.emod_nonneg d (by decide : (4 : Int) ≠ 0)
  have hρ4 := Int.emod_lt_of_pos d (by decide : (0 : Int) < 4)
  have hk2m := Int.emod_add_mul_ediv k 2
  have hk0 := Int.emod_nonneg k (by decide : (2 : Int) ≠ 0)
  have hk4 := Int.emod_lt_of_pos k (by decide : (0 : Int) < 2)
  have hq2m := Int.emod_add_mul_ediv (d / 4) 2
  have hq0 := Int.emod_nonneg (d / 4) (by decide : (2 : Int) ≠ 0)
  have hq4 := Int.emod_lt_of_pos (d / 4) (by decide : (0 : Int) < 2)
  unfold stepSelect
  simp only [hdef]
  generalize d % 4 = ρ at hdm hρ0 hρ4
  generalize hQ : d / 4 = q at hdm hq2m hq0 hq4
  generalize hQ2 : q % 2 = qb at hq2m hq0 hq4
  generalize q / 2 = q' at hq2m
  generalize k % 2 = kb at hk2m hk0 hk4
  generalize k / 2 = k' at hk2m
  have hρnat : ((ρ.toNat : Nat) : Rat) = (ρ : Rat) := by
    have : ((ρ.toNat : Nat) : Int) = ρ := Int.toNat_of_nonneg hρ0
    rw [← this]; rfl
  have hdcast : (d : Rat) = (ρ : Rat) + 4 * (q : Rat) := by rw [← hdm]; push_cast; grind
  have hkcast : (k : Rat) = (kb : Rat) + 2 * (k' : Rat) := by rw [← hk2m]; push_cast; grind
  have hqcast : (q : Rat) = (qb : Rat) + 2 * (q' : Rat) := by rw [← hq2m]; push_cast; grind
  have hρlt : ρ.toNat < 4 := by omega
  have hMρ := hM ρ.toNat hρlt
  rw [hρnat] at hMρ
  rw [hdcast] at hd1 hd2
  rw [hkcast] at hk1 hk2
  have hkb : kb = 0 ∨ kb = 1 := by omega
  have hqb : qb = 0 ∨ qb = 1 := by omega
  rcases hkb with hkb | hkb <;> rcases hqb with hqb | hqb <;> subst hkb hqb <;>
    rw [hqcast] at hd1 hd2 <;> push_cast at hd1 hd2 hk1 hk2
  · -- k even, q even: θ near ρ/8 (+ integer): select u₀
    have hpos := hMρ.1 ⟨k' + q', by grind, by grind⟩
    simp only [hpos, if_true, decide_true]
    exact ⟨k', by grind, by grind⟩
  · -- k even, q odd: θ near ρ/8 + 1/2: ell < 0, select u₀
    have hneg := hMρ.2 ⟨k' + q', by grind, by grind⟩
    simp only [hneg, if_true, decide_true, show (1 : Int) ≠ 0 from by decide, if_false]
    exact ⟨k', by grind, by grind⟩
  · -- k odd, q even: θ near ρ/8 + 1/2: ell < 0, select u₁
    have hneg := hMρ.2 ⟨k' + q', by grind, by grind⟩
    have hnp : ¬ 0 < ellZ ρ.toNat e := by omega
    simp only [hnp, if_true, if_false]
    exact ⟨k', by grind, by grind⟩
  · -- k odd, q odd: θ near ρ/8 + integer: ell > 0, select u₁
    have hpos := hMρ.1 ⟨k' + q' + 1, by grind, by grind⟩
    have hnn : ¬ ellZ ρ.toNat e < 0 := by omega
    simp only [hnn, show (1 : Int) ≠ 0 from by decide, if_false]
    exact ⟨k', by grind, by grind⟩

/-! ### The full bottom-up decoder -/

/-- Process levels `j-1, …, 0` starting from the level-`j` estimate `φ`. -/
def decodeFrom (ests : Nat → Est) : Nat → Rat → Rat
  | 0, φ => φ
  | j + 1, φ => decodeFrom ests j (stepSelect φ (ests j))

/-- The decoder: base octant at level `L-1`, then `L-1` halving steps. -/
def decode (L : Nat) (ests : Nat → Est) : Rat :=
  decodeFrom ests (L - 1) (baseCenter (ests (L - 1)))

theorem decodeFrom_correct (φ : Rat) (ests : Nat → Est) :
    ∀ (j : Nat) (φt ε : Rat), 0 ≤ ε → ε ≤ 3/32 → NearT ((2 : Rat) ^ j * φ) φt ε →
      (∀ i, i < j → MarginOK ((2 : Rat) ^ i * φ) (ests i)) →
      NearT φ (decodeFrom ests j φt) (ε / (2 : Rat) ^ j) := by
  intro j
  induction j with
  | zero =>
    intro φt ε _ _ h _
    simp only [decodeFrom]
    have e1 : (2 : Rat) ^ 0 * φ = φ := by grind
    have e2 : ε / (2 : Rat) ^ 0 = ε := by grind
    rw [e1] at h; rw [e2]; exact h
  | succ j ih =>
    intro φt ε h0 h1 h hM
    simp only [decodeFrom]
    have e1 : (2 : Rat) ^ (j + 1) * φ = 2 * ((2 : Rat) ^ j * φ) := by grind
    rw [e1] at h
    have hs := stepSelect_correct ((2 : Rat) ^ j * φ) φt ε (ests j) h1 h (hM j (by omega))
    have := ih (stepSelect φt (ests j)) (ε / 2) (by grind) (by grind) hs
      (fun i hi => hM i (by omega))
    have e2 : ε / 2 / (2 : Rat) ^ j = ε / (2 : Rat) ^ (j + 1) := by
      have hp : (0 : Rat) < 2 ^ j := Rat.pow_pos rfl
      have hp' : (2 : Rat) ^ j ≠ 0 := by grind
      rw [Rat.pow_succ]; grind
    rw [← e2]; exact this

/-- **Decoder correctness.**  If every level `j < L` satisfies the trig-free sign hypothesis
    `MarginOK (2^j φ) (ests j)`, the output is within `(3/32)/2^(L-1)` of `φ` on the circle. -/
theorem decode_correct (φ : Rat) (L : Nat) (hL : 0 < L) (ests : Nat → Est)
    (hM : ∀ j, j < L → MarginOK ((2 : Rat) ^ j * φ) (ests j)) :
    NearT φ (decode L ests) ((3/32) / (2 : Rat) ^ (L - 1)) := by
  unfold decode
  apply decodeFrom_correct φ ests (L - 1) _ (3/32) (by grind) (by grind)
  · exact base_correct _ _ (hM (L - 1) (by omega))
  · intro i hi; exact hM i (by omega)

/-! ### Precision -/

/-- Number of phase bits: `L = 2·(⌊log₂ N⌋ + 1) + 1` (note `⌊log₂ N⌋ + 1 ≥ ⌈log₂ N⌉`). -/
def numLevels (N : Nat) : Nat := 2 * (Nat.log2 N + 1) + 1

theorem sq_le_pow_levels (N : Nat) : N ^ 2 ≤ 2 ^ (numLevels N - 1) := by
  have h := Nat.lt_log2_self (n := N)
  have e : numLevels N - 1 = (Nat.log2 N + 1) + (Nat.log2 N + 1) := by unfold numLevels; omega
  rw [e, Nat.pow_add, Nat.pow_two]
  exact Nat.mul_le_mul (Nat.le_of_lt h) (Nat.le_of_lt h)

/-- With `L = numLevels N` the decoder error `ε = (3/32)/2^(L-1)` satisfies `2 N² ε < 1`,
    i.e. `ε < 1/(2N²)` (Legendre's threshold for denominators `≤ N`). -/
theorem decode_precision (N : Nat) :
    2 * ((N : Rat) ^ 2) * ((3/32) / (2 : Rat) ^ (numLevels N - 1)) < 1 := by
  have h := sq_le_pow_levels N
  have hP : (0 : Rat) < (2 : Rat) ^ (numLevels N - 1) := Rat.pow_pos rfl
  have hcast : ((N : Rat) ^ 2) ≤ (2 : Rat) ^ (numLevels N - 1) := by
    have : ((N ^ 2 : Nat) : Rat) ≤ ((2 ^ (numLevels N - 1) : Nat) : Rat) := by exact_mod_cast h
    push_cast at this; exact this
  generalize (2 : Rat) ^ (numLevels N - 1) = P at hP hcast
  have hε : (0 : Rat) ≤ (3/32) / P := by
    rw [Rat.div_def]
    have := (Lean.Grind.Field.IsOrdered.inv_pos_iff (a := P)).mpr hP
    exact Lean.Grind.OrderedRing.mul_nonneg (by grind) (by grind)
  have hPe : P * ((3/32) / P) = 3/32 := by
    have : P ≠ 0 := by grind
    grind
  have := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right hcast hε
  grind

/-! ### Bridge from real trigonometry (relative to a `TrigModel`) -/

section Bridge
open Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast

variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F]
  [OrderedRing F]

/-- Integer estimates within `S/8` of `S·cos(2πθ)` and `S·sin(2πθ)` (i.e. `|ĉ - cos| < 1/8`,
    `|ŝ - sin| < 1/8`) satisfy the trig-free sign hypothesis `MarginOK θ`. -/
theorem marginOK_of_close (T : TrigModel F) (θ : Rat) (S : Nat) (hS : 0 < S) (e : Est)
    (hc1 : -((S : F) / 8) < (e.a : F) - (S : F) * T.cosT θ)
    (hc2 : (e.a : F) - (S : F) * T.cosT θ < (S : F) / 8)
    (hs1 : -((S : F) / 8) < (e.b : F) - (S : F) * T.sinT θ)
    (hs2 : (e.b : F) - (S : F) * T.sinT θ < (S : F) / 8) :
    MarginOK θ e := by
  have hSpos : (0 : F) < (S : F) := OrderedRing.pos_natCast_of_pos S hS
  have hSn : (0 : F) ≤ (S : F) := OrderedRing.natCast_nonneg
  intro d hd
  have hd4 : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  constructor
  · intro hN
    have hm := T.margin_pos θ d hd hN
    have hm' := OrderedRing.mul_le_mul_of_nonneg_left hm hSn
    have key : (0 : F) < ((ellZ d e : Int) : F) := by
      rcases hd4 with h | h | h | h <;> subst h <;>
        simp only [ell, thr, ellZ] at hm' ⊢ <;> push_cast <;> grind
    exact OrderedRing.lt_of_intCast_lt_intCast (R := F) 0 _ (by rw [Ring.intCast_zero]; exact key)
  · intro hN
    have hm := T.margin_neg θ d hd hN
    have hm' := OrderedRing.mul_le_mul_of_nonneg_left hm hSn
    have key : ((ellZ d e : Int) : F) < 0 := by
      rcases hd4 with h | h | h | h <;> subst h <;>
        simp only [ell, thr, ellZ] at hm' ⊢ <;> push_cast <;> grind
    exact OrderedRing.lt_of_intCast_lt_intCast (R := F) _ 0 (by rw [Ring.intCast_zero]; exact key)

end Bridge

end Kitaev
end PvsBQP
