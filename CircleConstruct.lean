import TrigCircle

/-!
# Stage 3: a `CircleHom` in every complete Archimedean ordered field (proved)

`CompleteArch F` is the hypothesis that the ordered field `F` is Archimedean and that every
sequence that is Cauchy at the explicit geometric rate `C·2^{-n}` converges (at some
geometric rate).  From it this file CONSTRUCTS a `CircleHom F` (hence a `TrigModel F`, by
`TrigCircle`), with no `π`, no power series and no intermediate value theorem:

1. square roots (`sqrt_exists`) by bisection;
2. the dyadic circle `w_j = e(1/2^{j+2})`: `w_0 = i`,
   `w_{j+1} = (√((1+c_j)/2), √((1-c_j)/2))`, so `w_{j+1}² = w_j`, `|w_j| = 1`,
   both coordinates `≥ 0`, and the tangent-halving bound `s_{j+1} ≤ 2^{-j} c_{j+1}`;
3. `e_j(θ) = w_j^{⌊θ 2^{j+2}⌋ mod 2^{j+2}}`, which is exactly multiplicative up to one
   factor `w_j` and moves by at most `4·2^{-j}` per level;
4. `e(θ) = lim_j e_j(θ)` (coordinatewise); the addition formulas, `c² + s² = 1`,
   `e(1) = 1`, `e(1/4) = i` and the nonnegative first quadrant pass to the limit.
-/

open Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false

namespace PvsBQP
namespace Analytic

section Construct

variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F]
  [OrderedRing F]

/-- `2^{-n}`. -/
def tw (n : Nat) : F := ((2 : F) ^ n)⁻¹

/-- `x_n → L` at rate `K·2^{-n}`. -/
def Conv (x : Nat → F) (L K : F) : Prop :=
  ∀ n, -(K * tw n) ≤ L - x n ∧ L - x n ≤ K * tw n

/-- Complete Archimedean ordered field (the only hypothesis of this file). -/
structure CompleteArch (F : Type) [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
    [Std.LawfulOrderLT F] [OrderedRing F] : Prop where
  arch : ∀ x : F, ∃ n : Nat, x < (n : F)
  complete : ∀ (x : Nat → F) (C : F), 0 ≤ C →
    (∀ n m, n ≤ m → -(C * tw n) ≤ x m - x n ∧ x m - x n ≤ C * tw n) →
    ∃ L K, 0 ≤ K ∧ Conv x L K

theorem two_pow_pos : ∀ n : Nat, (0 : F) < (2 : F) ^ n
  | 0 => by rw [Semiring.pow_zero]; exact OrderedRing.zero_lt_one
  | n + 1 => by
    rw [Semiring.pow_succ]; exact OrderedRing.mul_pos (two_pow_pos n) (by grind)

theorem tw_pos (n : Nat) : (0 : F) < tw n :=
  Field.IsOrdered.inv_pos_iff.mpr (two_pow_pos n)

theorem tw_zero : tw 0 = (1 : F) := by
  unfold tw; rw [Semiring.pow_zero]; grind

theorem tw_succ (n : Nat) : tw (n + 1) = tw n / (2 : F) := by
  unfold tw
  have h := two_pow_pos (F := F) n
  rw [Semiring.pow_succ]; grind

theorem tw_le_one : ∀ n : Nat, tw n ≤ (1 : F)
  | 0 => by rw [tw_zero]; grind
  | n + 1 => by rw [tw_succ]; have := tw_le_one n; have := tw_pos (F := F) n; grind

theorem tw_anti (n : Nat) : ∀ k, tw (n + k) ≤ (tw n : F)
  | 0 => by simp only [Nat.add_zero]; grind
  | k + 1 => by
    rw [show n + (k + 1) = n + k + 1 by omega, tw_succ]
    have := tw_anti n k; have := tw_pos (F := F) (n + k); grind

theorem tw_mul_two_pow (n : Nat) : tw n * (2 : F) ^ n = 1 := by
  unfold tw
  have h := two_pow_pos (F := F) n
  grind

theorem nat_lt_two_pow : ∀ n : Nat, ((n : F) + 1) ≤ (2 : F) ^ n
  | 0 => by rw [Semiring.pow_zero, Semiring.natCast_zero]; grind
  | n + 1 => by
    rw [Semiring.pow_succ, natCast_succ']
    have := nat_lt_two_pow n
    have : (0 : F) ≤ (n : F) := OrderedRing.natCast_nonneg
    grind

variable (H : CompleteArch F)
include H

/-- Archimedes in `2^{-n}` form. -/
theorem exists_tw_lt {d : F} (hd : 0 < d) : ∃ n, tw n < d := by
  obtain ⟨n, hn⟩ := H.arch d⁻¹
  refine ⟨n, ?_⟩
  have h1 := nat_lt_two_pow (F := F) n
  have hp := two_pow_pos (F := F) n
  have hdi : 0 < d⁻¹ := Field.IsOrdered.inv_pos_iff.mpr hd
  have hlt : d⁻¹ < (2 : F) ^ n := by grind
  unfold tw
  generalize (2 : F) ^ n = P at hlt hp ⊢
  have hPi : 0 < P⁻¹ := Field.IsOrdered.inv_pos_iff.mpr hp
  have hm := OrderedRing.mul_lt_mul_of_pos_right hlt (OrderedRing.mul_pos hd hPi)
  have e1 : d⁻¹ * (d * P⁻¹) = P⁻¹ := by grind
  have e2 : P * (d * P⁻¹) = d := by grind
  grind

/-- A quantity bounded below by `-K·2^{-n}` for every `n` is `≥ 0`. -/
theorem nonneg_of_tw {d K : F} (hK : 0 ≤ K) (h : ∀ n, -(K * tw n) ≤ d) : 0 ≤ d := by
  false_or_by_contra
  rename_i hd
  have hneg : 0 < -d := by grind
  by_cases hK0 : K = 0
  · have := h 0; rw [hK0] at this; grind
  · have hKp : 0 < K := by grind
    have hq : 0 < -d * K⁻¹ := OrderedRing.mul_pos hneg (Field.IsOrdered.inv_pos_iff.mpr hKp)
    obtain ⟨n, hn⟩ := exists_tw_lt H hq
    have := OrderedRing.mul_lt_mul_of_pos_left hn hKp
    have := h n
    have : K * (-d * K⁻¹) = -d := by grind
    grind

theorem eq_of_tw {d K : F} (hK : 0 ≤ K) (h : ∀ n, -(K * tw n) ≤ d ∧ d ≤ K * tw n) : d = 0 := by
  have h1 := nonneg_of_tw H hK (fun n => (h n).1)
  have h2 := nonneg_of_tw H hK (fun n => show -(K * tw n) ≤ -d by have := (h n).2; grind)
  grind

theorem conv_unique {x : Nat → F} {L L' K K' : F} (hK : 0 ≤ K) (hK' : 0 ≤ K')
    (h : Conv x L K) (h' : Conv x L' K') : L = L' := by
  have := eq_of_tw H (K := K + K') (d := L - L') (by grind) (fun n => by
    have a := h n; have b := h' n; constructor <;> grind)
  grind

theorem conv_nonneg {x : Nat → F} {L K : F} (hK : 0 ≤ K) (h : Conv x L K)
    (hx : ∀ n, 0 ≤ x n) : 0 ≤ L :=
  nonneg_of_tw H hK (fun n => by have := (h n).1; have := hx n; grind)

theorem conv_le {x : Nat → F} {L K B : F} (hK : 0 ≤ K) (h : Conv x L K)
    (hx : ∀ n, x n ≤ B) : L ≤ B := by
  have := nonneg_of_tw H hK (d := B - L) (fun n => by have := (h n).2; have := hx n; grind)
  grind

omit H in
theorem conv_const (a : F) : Conv (fun _ => a) a 0 := fun n => by
  constructor <;> grind

omit H in
theorem conv_add {x y : Nat → F} {X Y A B : F} (hx : Conv x X A) (hy : Conv y Y B) :
    Conv (fun n => x n + y n) (X + Y) (A + B) := fun n => by
  have a := hx n; have b := hy n; constructor <;> grind

omit H in
theorem conv_sub {x y : Nat → F} {X Y A B : F} (hx : Conv x X A) (hy : Conv y Y B) :
    Conv (fun n => x n - y n) (X - Y) (A + B) := fun n => by
  have a := hx n; have b := hy n; constructor <;> grind

omit H in
theorem conv_close {x y : Nat → F} {X A D : F} (hx : Conv x X A)
    (hd : ∀ n, -(D * tw n) ≤ y n - x n ∧ y n - x n ≤ D * tw n) :
    Conv y X (A + D) := fun n => by
  have a := hx n; have b := hd n; constructor <;> grind

omit H in
/-- `|u| ≤ ε`, `|v| ≤ 1` ⇒ `|u v| ≤ ε`. -/
theorem abs_mul_le {u v ε : F} (hu1 : -ε ≤ u) (hu2 : u ≤ ε) (hv1 : -1 ≤ v) (hv2 : v ≤ 1) :
    -ε ≤ u * v ∧ u * v ≤ ε := by
  have hε : 0 ≤ ε := by grind
  rcases (Std.le_total : (0 : F) ≤ u ∨ u ≤ 0) with hu | hu
  · have a := OrderedRing.mul_le_mul_of_nonneg_left hv2 hu
    have b := OrderedRing.mul_le_mul_of_nonneg_left hv1 hu
    constructor <;> grind
  · have a := OrderedRing.mul_le_mul_of_nonpos_left hv2 hu
    have b := OrderedRing.mul_le_mul_of_nonpos_left hv1 hu
    constructor <;> grind

omit H in
theorem conv_mul {x y : Nat → F} {X Y A B : F} (hx : Conv x X A) (hy : Conv y Y B)
    (hxb : ∀ n, -1 ≤ x n ∧ x n ≤ 1) (hY1 : -1 ≤ Y) (hY2 : Y ≤ 1) :
    Conv (fun n => x n * y n) (X * Y) (A + B) := fun n => by
  obtain ⟨a1, a2⟩ := hx n
  obtain ⟨b1, b2⟩ := hy n
  obtain ⟨c1, c2⟩ := hxb n
  -- `XY - x y = (X - x) Y + x (Y - y)`
  have p := abs_mul_le a1 a2 hY1 hY2
  have q := abs_mul_le b1 b2 c1 c2
  have e : X * Y - x n * y n = (X - x n) * Y + (Y - y n) * x n := by grind
  rw [e]
  constructor <;> grind

omit H in
/-- Telescoping: steps `≤ D·2^{-j}` give the Cauchy bound `2D·2^{-n}`. -/
theorem cauchy_of_steps {x : Nat → F} {D : F} (hD : 0 ≤ D)
    (h : ∀ j, -(D * tw j) ≤ x (j + 1) - x j ∧ x (j + 1) - x j ≤ D * tw j) :
    ∀ n m, n ≤ m → -((2 * D) * tw n) ≤ x m - x n ∧ x m - x n ≤ (2 * D) * tw n := by
  have strong : ∀ n k, -(2 * D * (tw n - tw (n + k))) ≤ x (n + k) - x n ∧
      x (n + k) - x n ≤ 2 * D * (tw n - tw (n + k)) := by
    intro n k
    induction k with
    | zero => simp only [Nat.add_zero]; constructor <;> grind
    | succ k ih =>
      have s := h (n + k)
      rw [show n + (k + 1) = n + k + 1 by omega, tw_succ]
      have : 0 ≤ D * tw (n + k) := OrderedRing.mul_nonneg hD (by have := tw_pos (F := F) (n + k); grind)
      constructor <;> grind
  intro n m hnm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  have := strong n k
  have hp := tw_pos (F := F) (n + k)
  have hD2 : 0 ≤ 2 * D := by grind
  have := OrderedRing.mul_le_mul_of_nonneg_left (show tw n - tw (n + k) ≤ tw n by grind) hD2
  have := OrderedRing.mul_nonneg hD2 (show 0 ≤ tw n - tw (n + k) by
    have := tw_anti (F := F) n k; grind)
  constructor <;> grind

omit H in
/-- `|u| ≤ ε`, `0 ≤ v ≤ V` ⇒ `|u v| ≤ ε V`. -/
theorem abs_mul_le' {u v ε V : F} (hu1 : -ε ≤ u) (hu2 : u ≤ ε) (hv1 : 0 ≤ v) (hv2 : v ≤ V) :
    -(ε * V) ≤ u * v ∧ u * v ≤ ε * V := by
  have hε : 0 ≤ ε := by grind
  have a := OrderedRing.mul_le_mul_of_nonneg_right hu2 hv1
  have b := OrderedRing.mul_le_mul_of_nonneg_right hu1 hv1
  have c := OrderedRing.mul_le_mul_of_nonneg_left hv2 hε
  constructor <;> grind

omit H in
theorem eq_of_sq_eq {x y : F} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x * x = y * y) : x = y := by
  have : (x - y) * (x + y) = 0 := by grind
  rcases CircleHom.mul_eq_zero' this with h1 | h1 <;> grind

omit H in
theorem abs_le_one_of_sq {c s : F} (h : c * c + s * s = 1) : -1 ≤ c ∧ c ≤ 1 := by
  have hs : 0 ≤ s * s := by have := OrderedRing.sq_nonneg (a := s); rw [Semiring.pow_two] at this; exact this
  constructor
  · false_or_by_contra
    rename_i hc
    have h1 : c < -1 := by grind
    have := OrderedRing.mul_lt_mul_of_neg_left h1 (show c < 0 by grind)
    grind
  · false_or_by_contra
    rename_i hc
    have h1 : 1 < c := by grind
    have := OrderedRing.mul_lt_mul_of_pos_left h1 (show 0 < c by grind)
    grind

/-! ### Square roots by bisection -/

open Classical in
noncomputable def bisect (y M : F) : Nat → F × F
  | 0 => (0, M)
  | n + 1 =>
    let ab := bisect y M n
    if (ab.1 + ab.2) / 2 * ((ab.1 + ab.2) / 2) ≤ y then ((ab.1 + ab.2) / 2, ab.2)
    else (ab.1, (ab.1 + ab.2) / 2)

omit H in
theorem bisect_inv {y M : F} (hy : 0 ≤ y) (hM : 0 ≤ M) (hyM : y ≤ M * M) : ∀ n,
    0 ≤ (bisect y M n).1 ∧ (bisect y M n).1 * (bisect y M n).1 ≤ y ∧
    y ≤ (bisect y M n).2 * (bisect y M n).2 ∧
    (bisect y M n).2 - (bisect y M n).1 = M * tw n ∧ (bisect y M n).1 ≤ (bisect y M n).2
  | 0 => by
    simp only [bisect]; rw [tw_zero]; refine ⟨by grind, by grind, hyM, by grind, hM⟩
  | n + 1 => by
    obtain ⟨a0, a1, a2, a3, a4⟩ := bisect_inv hy hM hyM n
    simp only [bisect]
    split
    · rename_i hmid
      refine ⟨by grind, hmid, a2, ?_, by grind⟩
      rw [tw_succ]; grind
    · rename_i hmid
      refine ⟨a0, a1, by grind, ?_, by grind⟩
      rw [tw_succ]; grind

omit H in
theorem bisect_mono {y M : F} (hy : 0 ≤ y) (hM : 0 ≤ M) (hyM : y ≤ M * M) : ∀ n k,
    (bisect y M n).1 ≤ (bisect y M (n + k)).1 ∧ (bisect y M (n + k)).2 ≤ (bisect y M n).2
  | n, 0 => by simp only [Nat.add_zero]; constructor <;> grind
  | n, k + 1 => by
    obtain ⟨ih1, ih2⟩ := bisect_mono hy hM hyM n k
    have inv := bisect_inv hy hM hyM (n + k)
    rw [show n + (k + 1) = n + k + 1 by omega]
    simp only [bisect]
    split <;> constructor <;> grind

theorem sqrt_exists {y : F} (hy : 0 ≤ y) : ∃ r, 0 ≤ r ∧ r * r = y := by
  obtain ⟨n, hn⟩ := H.arch y
  have hn0 : (0 : F) ≤ (n : F) := OrderedRing.natCast_nonneg
  let M : F := (n : F) + 1
  have hM : 0 ≤ M := by grind
  have hyM : y ≤ M * M := by
    have := OrderedRing.mul_le_mul_of_nonneg_left (show (1 : F) ≤ M by grind) hM
    grind
  let a : Nat → F := fun k => (bisect y M k).1
  have hc : ∀ k m, k ≤ m → -(M * tw k) ≤ a m - a k ∧ a m - a k ≤ M * tw k := by
    intro k m hkm
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkm
    obtain ⟨m1, m2⟩ := bisect_mono hy hM hyM k j
    have i1 := bisect_inv hy hM hyM k
    have i2 := bisect_inv hy hM hyM (k + j)
    have := OrderedRing.mul_nonneg hM (show 0 ≤ tw (F := F) k by have := tw_pos (F := F) k; grind)
    show -(M * tw k) ≤ (bisect y M (k + j)).1 - (bisect y M k).1 ∧
      (bisect y M (k + j)).1 - (bisect y M k).1 ≤ M * tw k
    constructor <;> grind
  obtain ⟨L, K, hK, hL⟩ := H.complete a M hM hc
  have hL0 : 0 ≤ L := conv_nonneg H hK hL (fun k => (bisect_inv hy hM hyM k).1)
  have hbM : ∀ k, (bisect y M k).2 ≤ M := fun k => by
    have := (bisect_mono hy hM hyM 0 k).2
    rw [Nat.zero_add] at this
    exact this
  have hLM : L ≤ M := conv_le H hK hL (fun k => by
    have := hbM k
    have := bisect_inv hy hM hyM k
    show (bisect y M k).1 ≤ M
    grind)
  refine ⟨L, hL0, ?_⟩
  have := eq_of_tw H (d := L * L - y) (K := K * (2 * M) + M * (2 * M))
    (by
      have := OrderedRing.mul_nonneg hK (show 0 ≤ 2 * M by grind)
      have := OrderedRing.mul_nonneg hM (show 0 ≤ 2 * M by grind)
      grind)
    (fun k => by
      obtain ⟨i0, i1, i2, i3, i4⟩ := bisect_inv hy hM hyM k
      have hb : (bisect y M k).2 ≤ M := hbM k
      obtain ⟨c1, c2⟩ := hL k
      -- `L² - a² = (L - a)(L + a)`, `0 ≤ L + a ≤ 2M`
      have p := abs_mul_le' c1 c2 (show 0 ≤ L + (bisect y M k).1 by grind)
        (show L + (bisect y M k).1 ≤ 2 * M by grind)
      -- `0 ≤ b² - a² = (b - a)(b + a) ≤ M tw · 2M`
      have q := abs_mul_le' (u := (bisect y M k).2 - (bisect y M k).1) (ε := M * tw k)
        (by have := OrderedRing.mul_nonneg hM (show 0 ≤ tw (F := F) k by have := tw_pos (F := F) k; grind); grind)
        (by grind) (show 0 ≤ (bisect y M k).2 + (bisect y M k).1 by grind)
        (show (bisect y M k).2 + (bisect y M k).1 ≤ 2 * M by grind)
      have e1 : (L - (bisect y M k).1) * (L + (bisect y M k).1) =
          L * L - (bisect y M k).1 * (bisect y M k).1 := by grind
      have e2 : ((bisect y M k).2 - (bisect y M k).1) * ((bisect y M k).2 + (bisect y M k).1) =
          (bisect y M k).2 * (bisect y M k).2 - (bisect y M k).1 * (bisect y M k).1 := by grind
      have e3 : (K * (2 * M) + M * (2 * M)) * tw k = K * tw k * (2 * M) + M * tw k * (2 * M) := by
        grind
      rw [e3]
      constructor <;> grind)
  grind

open Classical in
/-- A chosen square root. -/
noncomputable def fsqrt (y : F) : F :=
  if h : 0 ≤ y then Classical.choose (sqrt_exists H h) else 0

open Classical in
theorem fsqrt_spec {y : F} (hy : 0 ≤ y) : 0 ≤ fsqrt H y ∧ fsqrt H y * fsqrt H y = y := by
  unfold fsqrt
  simp only [hy, ↓reduceDIte]
  exact Classical.choose_spec (sqrt_exists H hy)

/-! ### The dyadic circle `w_j = e(1/2^{j+2})` -/

noncomputable def wseq : Nat → Cx F
  | 0 => ⟨0, 1⟩
  | j + 1 => ⟨fsqrt H ((1 + (wseq j).re) / 2), fsqrt H ((1 - (wseq j).re) / 2)⟩

theorem w_inv : ∀ j, (wseq H j).re * (wseq H j).re + (wseq H j).im * (wseq H j).im = 1 ∧
    0 ≤ (wseq H j).re ∧ 0 ≤ (wseq H j).im
  | 0 => by simp only [wseq]; refine ⟨by grind, by grind, by grind⟩
  | j + 1 => by
    obtain ⟨h1, _, _⟩ := w_inv j
    obtain ⟨b1, b2⟩ := abs_le_one_of_sq h1
    obtain ⟨p1, p2⟩ := fsqrt_spec H (y := (1 + (wseq H j).re) / 2) (by grind)
    obtain ⟨q1, q2⟩ := fsqrt_spec H (y := (1 - (wseq H j).re) / 2) (by grind)
    simp only [wseq]
    refine ⟨by grind, p1, q1⟩

theorem w_succ_sq (j : Nat) :
    (wseq H (j + 1)).re * (wseq H (j + 1)).re = (1 + (wseq H j).re) / 2 ∧
    (wseq H (j + 1)).im * (wseq H (j + 1)).im = (1 - (wseq H j).re) / 2 := by
  obtain ⟨h1, _, _⟩ := w_inv H j
  obtain ⟨b1, b2⟩ := abs_le_one_of_sq h1
  obtain ⟨_, p2⟩ := fsqrt_spec H (y := (1 + (wseq H j).re) / 2) (by grind)
  obtain ⟨_, q2⟩ := fsqrt_spec H (y := (1 - (wseq H j).re) / 2) (by grind)
  simp only [wseq]
  exact ⟨p2, q2⟩

theorem w_sq (j : Nat) : Cx.mul (wseq H (j + 1)) (wseq H (j + 1)) = wseq H j := by
  obtain ⟨e1, e2⟩ := w_succ_sq H j
  obtain ⟨h1, h2, h3⟩ := w_inv H j
  obtain ⟨g1, g2, g3⟩ := w_inv H (j + 1)
  apply Cx.ext'
  · simp only [Cx.mul]; grind
  · simp only [Cx.mul]
    -- `(2CS)² = (1+c)(1-c) = s²`, both sides `≥ 0`
    have := eq_of_sq_eq (x := (wseq H (j + 1)).re * (wseq H (j + 1)).im +
        (wseq H (j + 1)).im * (wseq H (j + 1)).re) (y := (wseq H j).im)
      (by have := OrderedRing.mul_nonneg g2 g3; grind) h3
      (by
        have : ((wseq H (j + 1)).re * (wseq H (j + 1)).im +
            (wseq H (j + 1)).im * (wseq H (j + 1)).re) *
            ((wseq H (j + 1)).re * (wseq H (j + 1)).im +
            (wseq H (j + 1)).im * (wseq H (j + 1)).re) =
            4 * (((wseq H (j + 1)).re * (wseq H (j + 1)).re) *
              ((wseq H (j + 1)).im * (wseq H (j + 1)).im)) := by grind
        rw [this, e1, e2]; grind)
    exact this

theorem w_re_pos (j : Nat) : 0 < (wseq H (j + 1)).re := by
  obtain ⟨e1, _⟩ := w_succ_sq H j
  obtain ⟨_, h2, _⟩ := w_inv H j
  obtain ⟨_, g2, _⟩ := w_inv H (j + 1)
  false_or_by_contra
  have : (wseq H (j + 1)).re = 0 := by grind
  rw [this] at e1; grind

/-- Tangent halving: `s_{j+1} ≤ 2^{-j} c_{j+1}`. -/
theorem w_tan : ∀ j, (wseq H (j + 1)).im ≤ tw j * (wseq H (j + 1)).re
  | 0 => by
    obtain ⟨e1, e2⟩ := w_succ_sq H 0
    obtain ⟨_, g2, g3⟩ := w_inv H 1
    have h0 : (wseq H 0).re = 0 := rfl
    rw [h0] at e1 e2
    have := eq_of_sq_eq g3 g2 (by grind)
    rw [tw_zero]; grind
  | j + 1 => by
    have ih := w_tan j
    have hsq := w_sq H (j + 1)
    have hr := congrArg Cx.re hsq
    have hi := congrArg Cx.im hsq
    simp only [Cx.mul] at hr hi
    have hc := w_re_pos H j
    have hC := w_re_pos H (j + 1)
    obtain ⟨_, _, g3⟩ := w_inv H (j + 2)
    -- `2 S c = 2S(C² - S²) ≤ 2 S C² = s C ≤ tw j · c · C`
    have k1 : 2 * (wseq H (j + 2)).im * (wseq H (j + 1)).re ≤
        (wseq H (j + 1)).im * (wseq H (j + 2)).re := by
      rw [← hr, ← hi]
      have := OrderedRing.mul_nonneg g3 (OrderedRing.mul_nonneg g3 g3)
      grind
    have k2 := OrderedRing.mul_le_mul_of_nonneg_right ih (show 0 ≤ (wseq H (j + 2)).re by grind)
    have k3 : (wseq H (j + 1)).re * (2 * (wseq H (j + 2)).im) ≤
        (wseq H (j + 1)).re * (tw j * (wseq H (j + 2)).re) := by grind
    have k4 := (Field.IsOrdered.mul_le_mul_iff_of_pos_left hc).mp k3
    rw [tw_succ]; grind

theorem w_bounds (j : Nat) : (wseq H (j + 1)).im ≤ tw j ∧
    1 - (wseq H (j + 1)).re ≤ (wseq H (j + 1)).im ∧ (wseq H (j + 1)).re ≤ 1 := by
  have t := w_tan H j
  obtain ⟨g1, g2, g3⟩ := w_inv H (j + 1)
  obtain ⟨_, b2⟩ := abs_le_one_of_sq g1
  have sb : (wseq H (j + 1)).im ≤ 1 := by
    have := abs_le_one_of_sq (c := (wseq H (j + 1)).im) (s := (wseq H (j + 1)).re) (by grind)
    exact this.2
  have hp := tw_pos (F := F) j
  refine ⟨?_, ?_, b2⟩
  · have := OrderedRing.mul_le_mul_of_nonneg_left b2 (show 0 ≤ tw (F := F) j by grind); grind
  · -- `1 - C ≤ (1 - C)(1 + C) = S² ≤ S`
    have a := OrderedRing.mul_le_mul_of_nonneg_left (show (1 : F) ≤ 1 + (wseq H (j + 1)).re by grind)
      (show 0 ≤ 1 - (wseq H (j + 1)).re by grind)
    have b := OrderedRing.mul_le_mul_of_nonneg_left sb g3
    grind

/-- One extra factor `w_j` moves a unit vector by at most `4·2^{-j}` per coordinate. -/
theorem step_bound (j : Nat) (z : Cx F) (hz : z.re * z.re + z.im * z.im = 1) :
    (-(4 * tw j) ≤ (Cx.mul z (wseq H j)).re - z.re ∧ (Cx.mul z (wseq H j)).re - z.re ≤ 4 * tw j) ∧
    (-(4 * tw j) ≤ (Cx.mul z (wseq H j)).im - z.im ∧ (Cx.mul z (wseq H j)).im - z.im ≤ 4 * tw j) := by
  obtain ⟨r1, r2⟩ := abs_le_one_of_sq hz
  obtain ⟨i1, i2⟩ := abs_le_one_of_sq (c := z.im) (s := z.re) (by grind)
  cases j with
  | zero =>
    simp only [Cx.mul, wseq]; rw [tw_zero]
    constructor <;> constructor <;> grind
  | succ j =>
    obtain ⟨b1, b2, b3⟩ := w_bounds H j
    obtain ⟨_, _, g3⟩ := w_inv H (j + 1)
    have ht : tw j = 2 * tw (F := F) (j + 1) := by rw [tw_succ]; grind
    have u1 := abs_mul_le (u := (wseq H (j + 1)).re - 1) (v := z.re) (ε := 2 * tw (j + 1))
      (by grind) (by grind) r1 r2
    have u2 := abs_mul_le (u := (wseq H (j + 1)).im) (v := z.im) (ε := 2 * tw (j + 1))
      (by grind) (by grind) i1 i2
    have u3 := abs_mul_le (u := (wseq H (j + 1)).re - 1) (v := z.im) (ε := 2 * tw (j + 1))
      (by grind) (by grind) i1 i2
    have u4 := abs_mul_le (u := (wseq H (j + 1)).im) (v := z.re) (ε := 2 * tw (j + 1))
      (by grind) (by grind) r1 r2
    simp only [Cx.mul]
    constructor <;> constructor <;> grind

/-! ### Powers of `w_j` -/

omit H in
theorem mul_nrm {z u : Cx F} (hz : z.re * z.re + z.im * z.im = 1)
    (hu : u.re * u.re + u.im * u.im = 1) :
    (Cx.mul z u).re * (Cx.mul z u).re + (Cx.mul z u).im * (Cx.mul z u).im = 1 := by
  simp only [Cx.mul]
  have e : (z.re * u.re - z.im * u.im) * (z.re * u.re - z.im * u.im) +
      (z.re * u.im + z.im * u.re) * (z.re * u.im + z.im * u.re) =
      (z.re * z.re + z.im * z.im) * (u.re * u.re + u.im * u.im) := by grind
  rw [e, hz, hu]; grind

omit H in
theorem pow_nrm {z : Cx F} (hz : z.re * z.re + z.im * z.im = 1) : ∀ n,
    (Cx.pow z n).re * (Cx.pow z n).re + (Cx.pow z n).im * (Cx.pow z n).im = 1
  | 0 => by simp only [Cx.pow, Cx.one]; grind
  | n + 1 => by simp only [Cx.pow]; exact mul_nrm (pow_nrm hz n) hz

omit H in
theorem pow_two_eq (z : Cx F) : Cx.pow z 2 = Cx.mul z z := by
  apply Cx.ext' <;> simp only [Cx.pow, Cx.mul, Cx.one] <;> grind

omit H in
theorem pow_one_eq (z : Cx F) : Cx.pow z 1 = z := by
  apply Cx.ext' <;> simp only [Cx.pow, Cx.mul, Cx.one] <;> grind

omit H in
theorem mul_one_eq (z : Cx F) : Cx.mul z Cx.one = z := by
  apply Cx.ext' <;> simp only [Cx.mul, Cx.one] <;> grind

theorem w_nrm (j : Nat) : (wseq H j).re * (wseq H j).re + (wseq H j).im * (wseq H j).im = 1 :=
  (w_inv H j).1

theorem w_pow_double (j m : Nat) : Cx.pow (wseq H (j + 1)) (2 * m) = Cx.pow (wseq H j) m := by
  rw [Cx.pow_mul, pow_two_eq, w_sq]

theorem w_period : ∀ j, Cx.pow (wseq H j) (2 ^ (j + 2)) = Cx.one
  | 0 => by
    show Cx.pow (wseq H 0) 4 = Cx.one
    apply Cx.ext' <;> simp only [Cx.pow, Cx.mul, Cx.one, wseq] <;> grind
  | j + 1 => by
    rw [show 2 ^ (j + 1 + 2) = 2 * 2 ^ (j + 2) by rw [Nat.pow_succ]; omega, w_pow_double]
    exact w_period j

theorem w_quarter : ∀ j, Cx.pow (wseq H j) (2 ^ j) = wseq H 0
  | 0 => by rw [Nat.pow_zero, pow_one_eq]
  | j + 1 => by
    rw [show 2 ^ (j + 1) = 2 * 2 ^ j by rw [Nat.pow_succ]; omega, w_pow_double]
    exact w_quarter j

theorem w_pow_mod (j n : Nat) :
    Cx.pow (wseq H j) n = Cx.pow (wseq H j) (n % 2 ^ (j + 2)) := by
  conv => lhs; rw [← Nat.div_add_mod n (2 ^ (j + 2))]
  rw [Cx.pow_add, Cx.pow_mul, w_period, Cx.pow_one_base]
  apply Cx.ext' <;> simp only [Cx.mul, Cx.one] <;> grind

/-- First-quadrant powers: `m ≤ 2^j` ⇒ both coordinates of `w_j^m` are `≥ 0`. -/
theorem w_quad : ∀ j m, m ≤ 2 ^ j →
    0 ≤ (Cx.pow (wseq H j) m).re ∧ 0 ≤ (Cx.pow (wseq H j) m).im
  | 0, m, hm => by
    rcases (show m = 0 ∨ m = 1 by rw [Nat.pow_zero] at hm; omega) with rfl | rfl
    · simp only [Cx.pow, Cx.one]; constructor <;> grind
    · rw [pow_one_eq]; simp only [wseq]; constructor <;> grind
  | j + 1, m, hm => by
    rw [Nat.pow_succ] at hm
    obtain ⟨m', hm'⟩ : ∃ m', m = 2 * m' ∨ m = 2 * m' + 1 := ⟨m / 2, by omega⟩
    rcases hm' with rfl | rfl
    · rw [w_pow_double]; exact w_quad j m' (by omega)
    · obtain ⟨a1, a2⟩ := w_quad j m' (by omega)
      obtain ⟨b1, b2⟩ := w_quad j (m' + 1) (by omega)
      obtain ⟨g1, g2, g3⟩ := w_inv H (j + 1)
      have eA : Cx.pow (wseq H (j + 1)) (2 * m' + 1) =
          Cx.mul (Cx.pow (wseq H j) m') (wseq H (j + 1)) := by
        simp only [Cx.pow]; rw [w_pow_double]
      have eB : Cx.pow (wseq H j) (m' + 1) =
          Cx.mul (Cx.pow (wseq H (j + 1)) (2 * m' + 1)) (wseq H (j + 1)) := by
        rw [← w_pow_double]; rfl
      rw [eB] at b1 b2
      generalize Cx.pow (wseq H (j + 1)) (2 * m' + 1) = Z at b1 b2 eA
      constructor
      · simp only [Cx.mul] at b1 b2
        have e : (Z.re * (wseq H (j + 1)).re - Z.im * (wseq H (j + 1)).im) * (wseq H (j + 1)).re +
            (Z.re * (wseq H (j + 1)).im + Z.im * (wseq H (j + 1)).re) * (wseq H (j + 1)).im =
            Z.re * ((wseq H (j + 1)).re * (wseq H (j + 1)).re +
              (wseq H (j + 1)).im * (wseq H (j + 1)).im) := by grind
        rw [g1] at e
        have := OrderedRing.mul_nonneg b1 g2
        have := OrderedRing.mul_nonneg b2 g3
        grind
      · rw [eA]; simp only [Cx.mul]
        have := OrderedRing.mul_nonneg a1 g3
        have := OrderedRing.mul_nonneg a2 g2
        grind

/-! ### Integer powers via the period, and the level-`j` approximants -/

/-- `w_j^M` for `M : Int`, reduced mod the period `2^{j+2}`. -/
noncomputable def zpowW (j : Nat) (M : Int) : Cx F :=
  Cx.pow (wseq H j) (M % ((2 ^ (j + 2) : Nat) : Int)).toNat

omit H in
theorem P_pos (j : Nat) : (0 : Int) < ((2 ^ (j + 2) : Nat) : Int) := by
  have := Nat.two_pow_pos (j + 2); omega

theorem zpowW_add (j : Nat) (M N : Int) :
    zpowW H j (M + N) = Cx.mul (zpowW H j M) (zpowW H j N) := by
  unfold zpowW
  rw [← Cx.pow_add, w_pow_mod H j ((M % _).toNat + (N % _).toNat)]
  congr 1
  have hP := P_pos j
  apply Int.ofNat_inj.mp
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
  rw [Int.natCast_emod, Int.natCast_add, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), ← Int.add_emod]

theorem zpowW_one (j : Nat) : zpowW H j 1 = wseq H j := by
  unfold zpowW
  have hP : (1 : Int) < ((2 ^ (j + 2) : Nat) : Int) := by
    have : 4 ≤ 2 ^ (j + 2) := by
      rw [Nat.pow_add]; have := Nat.two_pow_pos j; simp; omega
    omega
  rw [Int.emod_eq_of_lt (by omega) hP]
  exact pow_one_eq _

theorem zpowW_double (j : Nat) (M : Int) : zpowW H (j + 1) (2 * M) = zpowW H j M := by
  unfold zpowW
  have hP := P_pos j
  have e : ((2 ^ (j + 1 + 2) : Nat) : Int) = 2 * ((2 ^ (j + 2) : Nat) : Int) := by
    rw [show j + 1 + 2 = (j + 2) + 1 by omega, Nat.pow_succ]; push_cast; grind
  rw [e, Int.mul_emod_mul_of_pos _ _ (by omega)]
  have h0 := Int.emod_nonneg M (show ((2 ^ (j + 2) : Nat) : Int) ≠ 0 by omega)
  rw [show (2 * (M % ((2 ^ (j + 2) : Nat) : Int))).toNat =
      2 * (M % ((2 ^ (j + 2) : Nat) : Int)).toNat by omega]
  exact w_pow_double H j _

theorem zpowW_nrm (j : Nat) (M : Int) :
    (zpowW H j M).re * (zpowW H j M).re + (zpowW H j M).im * (zpowW H j M).im = 1 :=
  pow_nrm (w_nrm H j) _

omit H in
theorem floor_eq_of {x : Rat} {k : Int} (h1 : (k : Rat) ≤ x) (h2 : x < (k : Rat) + 1) :
    x.floor = k := by
  have a := Rat.le_floor_iff.mpr h1
  have b := Rat.floor_lt_iff.mpr (show x < ((k + 1 : Int) : Rat) by push_cast; exact h2)
  omega

omit H in
theorem floor_two (x : Rat) : (2 * x).floor = 2 * x.floor ∨ (2 * x).floor = 2 * x.floor + 1 := by
  have h1 := Rat.floor_le x
  have h2 := Rat.lt_floor_add_one x
  push_cast at h2
  by_cases h : 2 * x < 2 * (x.floor : Rat) + 1
  · left; exact floor_eq_of (by push_cast; grind) (by push_cast; grind)
  · right; exact floor_eq_of (by push_cast; grind) (by push_cast; grind)

omit H in
theorem floor_add2 (x y : Rat) :
    (x + y).floor = x.floor + y.floor ∨ (x + y).floor = x.floor + y.floor + 1 := by
  have h1 := Rat.floor_le x
  have h2 := Rat.lt_floor_add_one x
  have h3 := Rat.floor_le y
  have h4 := Rat.lt_floor_add_one y
  push_cast at h2 h4
  by_cases h : x + y < (x.floor : Rat) + y.floor + 1
  · left; exact floor_eq_of (by push_cast; grind) (by push_cast; grind)
  · right; exact floor_eq_of (by push_cast; grind) (by push_cast; grind)

/-- Level-`j` approximant `e_j(θ) = w_j^{⌊θ 2^{j+2}⌋}`. -/
noncomputable def ej (j : Nat) (θ : Rat) : Cx F := zpowW H j (θ * (2 : Rat) ^ (j + 2)).floor

theorem ej_nrm (j : Nat) (θ : Rat) :
    (ej H j θ).re * (ej H j θ).re + (ej H j θ).im * (ej H j θ).im = 1 := zpowW_nrm H j _

theorem ej_succ (j : Nat) (θ : Rat) :
    ej H (j + 1) θ = ej H j θ ∨ ej H (j + 1) θ = Cx.mul (ej H j θ) (wseq H (j + 1)) := by
  unfold ej
  have e : θ * (2 : Rat) ^ (j + 1 + 2) = 2 * (θ * (2 : Rat) ^ (j + 2)) := by
    rw [show j + 1 + 2 = (j + 2) + 1 by omega, Rat.pow_succ]; grind
  rw [e]
  rcases floor_two (θ * (2 : Rat) ^ (j + 2)) with h | h <;> rw [h]
  · left; exact zpowW_double H j _
  · right; rw [zpowW_add, zpowW_double, zpowW_one]

theorem ej_add (j : Nat) (a b : Rat) :
    ej H j (a + b) = Cx.mul (ej H j a) (ej H j b) ∨
      ej H j (a + b) = Cx.mul (Cx.mul (ej H j a) (ej H j b)) (wseq H j) := by
  unfold ej
  rw [show (a + b) * (2 : Rat) ^ (j + 2) = a * (2 : Rat) ^ (j + 2) + b * (2 : Rat) ^ (j + 2) by
    grind]
  rcases floor_add2 (a * (2 : Rat) ^ (j + 2)) (b * (2 : Rat) ^ (j + 2)) with h | h <;> rw [h]
  · left; rw [zpowW_add]
  · right; rw [zpowW_add, zpowW_add, zpowW_one]

/-! ### Passing to the limit -/

theorem conv_ge {x : Nat → F} {L K B : F} (hK : 0 ≤ K) (h : Conv x L K)
    (hx : ∀ n, B ≤ x n) : B ≤ L := by
  have := nonneg_of_tw H hK (d := L - B) (fun n => by have := (h n).1; have := hx n; grind)
  grind

theorem ej_step (θ : Rat) (j : Nat) :
    (-(4 * tw j) ≤ (ej H (j + 1) θ).re - (ej H j θ).re ∧
      (ej H (j + 1) θ).re - (ej H j θ).re ≤ 4 * tw j) ∧
    (-(4 * tw j) ≤ (ej H (j + 1) θ).im - (ej H j θ).im ∧
      (ej H (j + 1) θ).im - (ej H j θ).im ≤ 4 * tw j) := by
  have ha := tw_anti (F := F) j 1
  have hp := tw_pos (F := F) (j + 1)
  rcases ej_succ H j θ with h | h
  · rw [h]; constructor <;> constructor <;> grind
  · rw [h]
    obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := step_bound H (j + 1) (ej H j θ) (ej_nrm H j θ)
    constructor <;> constructor <;> grind

theorem lim_re (θ : Rat) : ∃ L K, 0 ≤ K ∧ Conv (fun j => (ej H j θ).re) L K :=
  H.complete _ (2 * 4) (by grind)
    (cauchy_of_steps (D := 4) (by grind) (fun j => (ej_step H θ j).1))

theorem lim_im (θ : Rat) : ∃ L K, 0 ≤ K ∧ Conv (fun j => (ej H j θ).im) L K :=
  H.complete _ (2 * 4) (by grind)
    (cauchy_of_steps (D := 4) (by grind) (fun j => (ej_step H θ j).2))

/-- `cos(2πθ)`, constructed. -/
noncomputable def cre (θ : Rat) : F := Classical.choose (lim_re H θ)
/-- `sin(2πθ)`, constructed. -/
noncomputable def cim (θ : Rat) : F := Classical.choose (lim_im H θ)

theorem cre_spec (θ : Rat) : ∃ K, 0 ≤ K ∧ Conv (fun j => (ej H j θ).re) (cre H θ) K :=
  Classical.choose_spec (lim_re H θ)

theorem cim_spec (θ : Rat) : ∃ K, 0 ≤ K ∧ Conv (fun j => (ej H j θ).im) (cim H θ) K :=
  Classical.choose_spec (lim_im H θ)

theorem ej_re_bd (j : Nat) (θ : Rat) : -1 ≤ (ej H j θ).re ∧ (ej H j θ).re ≤ 1 :=
  abs_le_one_of_sq (ej_nrm H j θ)

theorem ej_im_bd (j : Nat) (θ : Rat) : -1 ≤ (ej H j θ).im ∧ (ej H j θ).im ≤ 1 :=
  abs_le_one_of_sq (c := (ej H j θ).im) (s := (ej H j θ).re) (by have := ej_nrm H j θ; grind)

theorem cre_bd (θ : Rat) : -1 ≤ cre H θ ∧ cre H θ ≤ 1 := by
  obtain ⟨K, hK, h⟩ := cre_spec H θ
  exact ⟨conv_ge H hK h (fun j => (ej_re_bd H j θ).1), conv_le H hK h (fun j => (ej_re_bd H j θ).2)⟩

theorem cim_bd (θ : Rat) : -1 ≤ cim H θ ∧ cim H θ ≤ 1 := by
  obtain ⟨K, hK, h⟩ := cim_spec H θ
  exact ⟨conv_ge H hK h (fun j => (ej_im_bd H j θ).1), conv_le H hK h (fun j => (ej_im_bd H j θ).2)⟩

theorem ej_add_close (j : Nat) (a b : Rat) :
    (-(4 * tw j) ≤ (ej H j (a + b)).re - (Cx.mul (ej H j a) (ej H j b)).re ∧
      (ej H j (a + b)).re - (Cx.mul (ej H j a) (ej H j b)).re ≤ 4 * tw j) ∧
    (-(4 * tw j) ≤ (ej H j (a + b)).im - (Cx.mul (ej H j a) (ej H j b)).im ∧
      (ej H j (a + b)).im - (Cx.mul (ej H j a) (ej H j b)).im ≤ 4 * tw j) := by
  have hp := tw_pos (F := F) j
  rcases ej_add H j a b with h | h
  · rw [h]; constructor <;> constructor <;> grind
  · rw [h]
    exact step_bound H j _ (mul_nrm (ej_nrm H j a) (ej_nrm H j b))

theorem cre_add (a b : Rat) : cre H (a + b) = cre H a * cre H b - cim H a * cim H b := by
  obtain ⟨Ka, hKa, ha⟩ := cre_spec H a
  obtain ⟨Kb, hKb, hb⟩ := cre_spec H b
  obtain ⟨Ka', hKa', ha'⟩ := cim_spec H a
  obtain ⟨Kb', hKb', hb'⟩ := cim_spec H b
  obtain ⟨K, hK, hab⟩ := cre_spec H (a + b)
  have p := conv_sub (conv_mul ha hb (fun j => ej_re_bd H j a) (cre_bd H b).1 (cre_bd H b).2)
    (conv_mul ha' hb' (fun j => ej_im_bd H j a) (cim_bd H b).1 (cim_bd H b).2)
  have q := conv_close p (y := fun j => (ej H j (a + b)).re) (D := 4)
    (fun j => (ej_add_close H j a b).1)
  exact conv_unique H hK (by grind) hab q

theorem cim_add (a b : Rat) : cim H (a + b) = cim H a * cre H b + cre H a * cim H b := by
  obtain ⟨Ka, hKa, ha⟩ := cre_spec H a
  obtain ⟨Kb, hKb, hb⟩ := cre_spec H b
  obtain ⟨Ka', hKa', ha'⟩ := cim_spec H a
  obtain ⟨Kb', hKb', hb'⟩ := cim_spec H b
  obtain ⟨K, hK, hab⟩ := cim_spec H (a + b)
  have p := conv_add (conv_mul ha hb' (fun j => ej_re_bd H j a) (cim_bd H b).1 (cim_bd H b).2)
    (conv_mul ha' hb (fun j => ej_im_bd H j a) (cre_bd H b).1 (cre_bd H b).2)
  have q := conv_close p (y := fun j => (ej H j (a + b)).im) (D := 4)
    (fun j => (ej_add_close H j a b).2)
  have := conv_unique H hK (by grind) hab q
  rw [this]; grind

theorem cre_pythag (θ : Rat) : cre H θ ^ 2 + cim H θ ^ 2 = 1 := by
  obtain ⟨Ka, hKa, ha⟩ := cre_spec H θ
  obtain ⟨Kb, hKb, hb⟩ := cim_spec H θ
  have p := conv_add (conv_mul ha ha (fun j => ej_re_bd H j θ) (cre_bd H θ).1 (cre_bd H θ).2)
    (conv_mul hb hb (fun j => ej_im_bd H j θ) (cim_bd H θ).1 (cim_bd H θ).2)
  have e : (fun j => (ej H j θ).re * (ej H j θ).re + (ej H j θ).im * (ej H j θ).im) =
      (fun _ => (1 : F)) := funext (fun j => ej_nrm H j θ)
  simp only [e] at p
  have := conv_unique H (by grind) (le_refl_zero) p (conv_const 1)
  rw [Semiring.pow_two, Semiring.pow_two]; exact this
where le_refl_zero : (0 : F) ≤ 0 := by grind

theorem ej_one (j : Nat) : ej H j 1 = Cx.one := by
  unfold ej zpowW
  have e : (1 : Rat) * (2 : Rat) ^ (j + 2) = (((2 ^ (j + 2) : Nat) : Int) : Rat) := by
    push_cast; grind
  rw [e, Rat.floor_intCast, Int.emod_self]
  rfl

theorem ej_quarter (j : Nat) : ej H j (1 / 4) = wseq H 0 := by
  unfold ej zpowW
  have e : (1 / 4 : Rat) * (2 : Rat) ^ (j + 2) = (((2 ^ j : Nat) : Int) : Rat) := by
    push_cast; rw [Rat.pow_succ, Rat.pow_succ]; grind
  rw [e, Rat.floor_intCast]
  have h1 : 2 ^ j < 2 ^ (j + 2) := Nat.pow_lt_pow_right (by omega) (by omega)
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr h1), Int.toNat_natCast]
  exact w_quarter H j

theorem cre_one : cre H 1 = 1 := by
  obtain ⟨K, hK, h⟩ := cre_spec H 1
  have e : (fun j => (ej H j 1).re) = (fun _ => (1 : F)) := funext (fun j => by
    rw [ej_one]; rfl)
  simp only [e] at h
  exact conv_unique H hK (show (0 : F) ≤ 0 by grind) h (conv_const 1)

theorem cre_quarter : cre H (1 / 4) = 0 := by
  obtain ⟨K, hK, h⟩ := cre_spec H (1 / 4)
  have e : (fun j => (ej H j (1 / 4)).re) = (fun _ => (0 : F)) := funext (fun j => by
    rw [ej_quarter]; rfl)
  simp only [e] at h
  exact conv_unique H hK (show (0 : F) ≤ 0 by grind) h (conv_const 0)

theorem ej_quad (j : Nat) {θ : Rat} (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 4) :
    0 ≤ (ej H j θ).re ∧ 0 ≤ (ej H j θ).im := by
  unfold ej zpowW
  have hpos : (0 : Rat) ≤ θ * (2 : Rat) ^ (j + 2) :=
    Rat.mul_nonneg h0 (Rat.le_of_lt (Rat.pow_pos (by decide)))
  have hle : θ * (2 : Rat) ^ (j + 2) ≤ (((2 ^ j : Nat) : Int) : Rat) := by
    push_cast; rw [Rat.pow_succ, Rat.pow_succ]
    have := Rat.pow_pos (a := 2) (n := j) (by decide)
    have := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt this)
    grind
  have k0 : 0 ≤ (θ * (2 : Rat) ^ (j + 2)).floor := Rat.le_floor_iff.mpr (by push_cast; exact hpos)
  have k1 := Rat.floor_monotone hle
  rw [Rat.floor_intCast] at k1
  have h2 : 2 ^ j < 2 ^ (j + 2) := Nat.pow_lt_pow_right (by omega) (by omega)
  have k2 : (θ * (2 : Rat) ^ (j + 2)).floor < ((2 ^ (j + 2) : Nat) : Int) :=
    Int.lt_of_le_of_lt k1 (Int.ofNat_lt.mpr h2)
  rw [Int.emod_eq_of_lt k0 k2]
  apply w_quad H j _
  have : ((θ * (2 : Rat) ^ (j + 2)).floor).toNat ≤ ((((2 ^ j : Nat) : Int)).toNat) :=
    Int.toNat_le_toNat k1
  rw [Int.toNat_natCast] at this; exact this

theorem cre_quad (θ : Rat) (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 4) : 0 ≤ cre H θ ∧ 0 ≤ cim H θ := by
  obtain ⟨K, hK, h⟩ := cre_spec H θ
  obtain ⟨K', hK', h'⟩ := cim_spec H θ
  exact ⟨conv_nonneg H hK h (fun j => (ej_quad H j h0 h1).1),
    conv_nonneg H hK' h' (fun j => (ej_quad H j h0 h1).2)⟩

/-- **The construction:** a `CircleHom` in every complete Archimedean ordered field. -/
noncomputable def circleHom : CircleHom F where
  c := cre H
  s := cim H
  c_add := cre_add H
  s_add := cim_add H
  pythag := cre_pythag H
  c_one := cre_one H
  c_quarter := cre_quarter H
  quad := cre_quad H

/-- Hence a `TrigModel` (via `TrigCircle.trigModel_of_circle`). -/
theorem trigModel_of_completeArch : Nonempty (TrigModel F) :=
  trigModel_of_circle (circleHom H)

end Construct

end Analytic
end PvsBQP
