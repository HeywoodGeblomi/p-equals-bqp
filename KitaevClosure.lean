import KitaevDecode
import KitaevTest
import ShorDensity

/-!
# Stage 3, piece 5: closure — what is proved, and the exact remaining open lemmas

## PROVED here (`stage3_core`)

For any `TrigModel F` (real trigonometry interface), any `N ≥ 2`, any good base `a`
(`IsGoodBase N a`, order `r = ord a N` even, `a^(r/2) ≢ -1`), any eigen-index `s` with
`0 < s < r`, `gcd(s, r) = 1`, and ANY integer shot counts `(a_j, b_j)` (`S` shots) whose
empirical cos/sin estimates are within `1/8` of `cos/sin(2π·2^j·s/r)` at every level
`j < L = numLevels N`:

* the trig-free decoder output `φ̃` has fractional part `p/q` (explicit `p < q`), and
* `(s, r)` is a convergent of `p/q` (Stage 1's `legendre_convergent`), so the classical
  continued-fraction post-processing finds `r` among the convergents, and
* `gcd(a^(r/2) - 1, N)` is a nontrivial factor of `N` (Stage 1's `shor_split_of_even_order`
  via `good_base_splits`).

Also proved: the per-estimate shot-noise bound from Chebyshev (`estimate_failure_le`:
failure probability `≤ 64/S`), the conversion from shot counts to the decoder's closeness
hypothesis (`close_of_count`), and the union-bound arithmetic (`union_bound_arith`:
`S ≥ 768·L` makes the total failure over the `2L` estimates `≤ 1/6`), and Stage 2's density
(`good_base_density`) is re-exported as `stage2_density`.

## NOT proved (OPEN) — the precise list

1. ~~`trig_model_exists`~~ — CLOSED in `CReal.lean` (`trig_model_exists`, concrete
   `creal_trigModel : TrigModel CReal`; via `TrigCircle` + `CircleConstruct`).  Theorems here
   still take `T : TrigModel F` as an argument; `creal_trigModel` can be supplied.
2. ~~`HoeffdingRational`~~ — CLOSED in `Hoeffding.lean` (`hoeffding_rational`, every ordered
   field): per-estimate failure `≤ 2 (255/256)^S` (`estimate_failure_hoeffding`) and the union
   bound with `S ≥ 256 m`, `24 L ≤ 2^m`, i.e. `S = O(log L)` (`union_bound_hoeffding`).
   Chebyshev (`estimate_failure_le`, `S = O(L)`) is kept as well.
3. ~~`KitaevCompositionOpen`~~ — CLOSED in `KitaevCompose.lean` (`kitaev_composition`).
4. ~~`KitaevJointLawOpen`~~ — CLOSED in `KitaevJoint.lean` (`kitaev_joint_law`).
5. `Stage3ClosureOpen` (below) — RETIRED as DEGENERATE: `stage3ClosureOpen_degenerate`
   (`KitaevEndToEnd.lean`) proves it with a one-ancilla circuit that flips its output bit and
   a `factorOut` that ignores the measurement and returns a classically chosen factor of `N`
   (allowed because `factorOut` may depend on `N`).  It carries no quantum content.  The
   meaningful end-to-end content is now PROVED one run at a time in `KitaevEndToEnd.lean`:
   `stage3_single_run` (ANY `ctrlU` with `ImplementsCtrl … (mulInvPerm N a j w)`, good base:
   `Pr[KitSuccess] ≥ (5/6)·#{0<s<r, gcd(s,r)=1}/r`, and every successful outcome string
   decodes to a convergent of `s/r` and a nontrivial factor of `N`).  Because
   `φ(r)/r` is not bounded below by a constant, one run does NOT reach `2/3`; the residual
   OPEN statements are `CoprimeDensityOpen` (`φ(r) ≥ r/(log₂ r + 1)`) and
   `Stage3AmplifiedOpen` (`K ≤ 3(log₂ N + 1)` independent runs succeed w.p. `≥ 2/3`), with
   the arithmetic `amplify_arith` proved.  A single-circuit realisation of the `K` runs, the
   reversible post-processing, base sampling, uniformity and the mod-exp `ctrlU` are Stage 4.

This file does NOT prove `P = BQP`, nor that factoring is in `BQP` in this repo's model:
everything is relative to an ABSTRACT controlled-`U_a^{2^j}` circuit (Stage 4 supplies the
modular-exponentiation circuit) and to the open items above.
-/

namespace PvsBQP
namespace Kitaev

open Analytic

/-! ### Rational post-processing -/

theorem nearT_shift (θ c ε : Rat) (n : Int) (h : NearT θ c ε) : NearT θ (c - n) ε := by
  obtain ⟨k, h1, h2⟩ := h
  refine ⟨k + n, ?_, ?_⟩ <;> rw [Rat.intCast_add] <;>
    generalize (k : Rat) = K at * <;> generalize (n : Rat) = M at * <;> grind

/-- Fractional part of a rational as `p/q` with `p < q`. -/
theorem frac_repr (x : Rat) : ∃ p q : Nat, 0 < q ∧ p < q ∧ (p : Rat) / q = x - x.floor := by
  have hx : x = (x.num : Rat) / (x.den : Rat) := by rw [← Rat.mkRat_eq_div, Rat.mkRat_self]
  have hden : (0 : Rat) < (x.den : Rat) := by exact_mod_cast x.den_pos
  have hdne : (x.den : Rat) ≠ 0 := by grind
  have hfl1 := Rat.floor_le x
  have hfl2 := Rat.lt_floor_add_one x
  push_cast at hfl2
  have hxd : x * (x.den : Rat) = (x.num : Rat) := by
    conv => lhs; rw [hx]
    grind
  let P : Int := x.num - x.floor * x.den
  have hP : (P : Rat) = (x - x.floor) * (x.den : Rat) := by
    simp only [P]; push_cast; grind
  have hP0 : (0 : Rat) ≤ (P : Rat) := by
    rw [hP]; exact Lean.Grind.OrderedRing.mul_nonneg (by grind) (by grind)
  have hP1 : (P : Rat) < (x.den : Rat) := by
    rw [hP]
    have := (Lean.Grind.Field.IsOrdered.mul_lt_mul_iff_of_pos_right (a := x - x.floor) (b := 1)
      hden).mpr (by grind)
    grind
  have hPi0 : 0 ≤ P := by exact_mod_cast hP0
  have hPi1 : P < (x.den : Int) := by exact_mod_cast hP1
  refine ⟨P.toNat, x.den, x.den_pos, by omega, ?_⟩
  have : ((P.toNat : Nat) : Rat) = (P : Rat) := by
    have h := Int.toNat_of_nonneg hPi0
    rw [← h]; rfl
  rw [this, hP]
  grind

/-- Legendre glue: if `p/q ∈ [0,1)` is within `ε` of `s/r` on the circle, `0 < s < r ≤ N`,
    `gcd(s, r) = 1` and `2N²ε < 1`, then `s/r` is a convergent of `p/q`. -/
theorem recover_convergent {p q s r N : Nat} (ε : Rat) (hq : 0 < q) (hpq : p < q)
    (hs : 0 < s) (hsr : s < r) (hrN : r ≤ N) (hcop : Nat.gcd s r = 1)
    (hε0 : 0 ≤ ε) (hε : 2 * ((N : Rat) ^ 2) * ε < 1)
    (hnear : NearT ((s : Rat) / r) ((p : Rat) / q) ε) :
    IsConvergent p q s r := by
  have hr : 0 < r := by omega
  apply legendre_convergent hq hr hcop
  obtain ⟨k, hk1, hk2⟩ := hnear
  have hrR : (0 : Rat) < (r : Rat) := by exact_mod_cast hr
  have hqR : (0 : Rat) < (q : Rat) := by exact_mod_cast hq
  have hrne : (r : Rat) ≠ 0 := by grind
  have hqne : (q : Rat) ≠ 0 := by grind
  -- r² ε ≤ N² ε, so 2 r² ε < 1 and 2 r ε < 1
  have hrN' : (r : Rat) ≤ (N : Rat) := by exact_mod_cast hrN
  have hr1 : (1 : Rat) ≤ (r : Rat) := by exact_mod_cast hr
  have hr2 : (r : Rat) ^ 2 ≤ (N : Rat) ^ 2 := by
    have a1 := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left hrN' (c := (r : Rat)) (by grind)
    have a2 := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right hrN' (c := (N : Rat)) (by grind)
    grind
  have hr2e : (r : Rat) ^ 2 * ε ≤ (N : Rat) ^ 2 * ε :=
    Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right hr2 hε0
  have hrε_le : (r : Rat) * ε ≤ (r : Rat) ^ 2 * ε := by
    have := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right hr1 (Lean.Grind.OrderedRing.mul_nonneg
      (by grind : (0 : Rat) ≤ r) hε0)
    grind
  -- s/r and p/q as rationals in [0,1)
  have hX : (s : Rat) / r * r = s := by grind
  have hY : (p : Rat) / q * q = p := by grind
  have hsr' : (s : Rat) + 1 ≤ (r : Rat) := by exact_mod_cast hsr
  have hs1 : (1 : Rat) ≤ (s : Rat) := by exact_mod_cast hs
  have hpq' : (p : Rat) + 1 ≤ (q : Rat) := by exact_mod_cast hpq
  have hp0 : (0 : Rat) ≤ (p : Rat) := by exact_mod_cast Nat.zero_le p
  generalize hXd : (s : Rat) / r = X at hk1 hk2 hX
  generalize hYd : (p : Rat) / q = Y at hk1 hk2 hY
  -- bounds on X, Y
  have hXlo : 1 ≤ X * r := by grind
  have hXhi : X * r + 1 ≤ r := by grind
  have hY0 : 0 ≤ Y * q := by grind
  have hY1 : Y * q + 1 ≤ q := by grind
  have hXpos : 0 ≤ X := by
    false_or_by_contra
    have := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right
      (show X ≤ 0 by grind) (show (0 : Rat) ≤ r by grind)
    grind
  have hYlt : Y < 1 := by
    false_or_by_contra
    have := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right
      (show (1 : Rat) ≤ Y by grind) (show (0 : Rat) ≤ q by grind)
    grind
  have hY0' : 0 ≤ Y := by
    false_or_by_contra
    have := (Lean.Grind.Field.IsOrdered.mul_lt_mul_iff_of_pos_right (a := Y) (b := 0) hqR).mpr
      (by grind)
    grind
  -- k = 0
  have hk : k = 0 := by
    rcases Int.lt_or_le k 1 with hk | hk
    · rcases Int.lt_or_le k 0 with hk' | hk'
      · -- k ≤ -1: X - Y + 1 ≤ ε, so X ≤ ε, X r ≤ r ε < 1
        have hkR : (k : Rat) + 1 ≤ 0 := by
          have : k + 1 ≤ 0 := by omega
          have h' : ((k + 1 : Int) : Rat) ≤ ((0 : Int) : Rat) := by exact_mod_cast this
          rw [Rat.intCast_add] at h'; simpa using h'
        have hXe : X ≤ ε := by grind
        have := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right hXe (show (0 : Rat) ≤ r by grind)
        grind
      · omega
    · -- k ≥ 1: X ≥ 1 - ε, so r ≤ X r + r ε, contradiction with X r + 1 ≤ r
      have hkR : (1 : Rat) ≤ (k : Rat) := by exact_mod_cast hk
      have hXe : 1 - ε ≤ X := by grind
      have := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right hXe (show (0 : Rat) ≤ r by grind)
      grind
  subst hk
  simp only [Rat.intCast_zero] at hk1 hk2
  -- |X - Y| ≤ ε  ⇒  |s q - p r| ≤ ε r q
  have hqr : (0 : Rat) ≤ (r : Rat) * q := Lean.Grind.OrderedRing.mul_nonneg (by grind) (by grind)
  have m1 := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right hk2 hqr
  have m2 := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right hk1 hqr
  have hXr : X * (r * q) = (s : Rat) * q := by grind
  have hYq : Y * (r * q) = (p : Rat) * r := by grind
  -- 2 r · (ε r q) ≤ 2 N² ε q < q
  have hfin : 2 * (r : Rat) * (ε * ((r : Rat) * q)) < q := by
    have e1 : 2 * (r : Rat) * (ε * ((r : Rat) * q)) = 2 * ((r : Rat) ^ 2 * ε) * q := by grind
    rw [e1]
    have := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right hr2e (show (0 : Rat) ≤ 2 * q by grind)
    have h3 := (Lean.Grind.Field.IsOrdered.mul_lt_mul_iff_of_pos_right
      (a := 2 * ((N : Rat) ^ 2) * ε) (b := 1) hqR).mpr hε
    grind
  have z1 : 2 * (r : Rat) * (((p * r : Nat) : Rat) - ((s * q : Nat) : Rat)) < q := by
    push_cast
    have := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left
      (show (p : Rat) * r - s * q ≤ ε * (r * q) by grind) (show (0 : Rat) ≤ 2 * r by grind)
    grind
  have z2 : -(2 * (r : Rat) * (((p * r : Nat) : Rat) - ((s * q : Nat) : Rat))) < q := by
    push_cast
    have := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left
      (show (s : Rat) * q - p * r ≤ ε * (r * q) by grind) (show (0 : Rat) ≤ 2 * r by grind)
    grind
  generalize hz : (((p * r : Nat) : Int) - ((s * q : Nat) : Int)) = z
  have hzR : ((z : Int) : Rat) = ((p * r : Nat) : Rat) - ((s * q : Nat) : Rat) := by
    rw [← hz]; push_cast; rfl
  rw [← hzR] at z1 z2
  have i1 : 2 * (r : Int) * z < q := by exact_mod_cast z1
  have i2 : -(2 * (r : Int) * z) < q := by exact_mod_cast z2
  rcases Int.natAbs_eq z with h | h
  · rw [h] at i1
    have : ((2 * r * z.natAbs : Nat) : Int) < q := by push_cast; exact i1
    exact_mod_cast this
  · rw [h] at i2
    have : ((2 * r * z.natAbs : Nat) : Int) < q := by push_cast; grind
    exact_mod_cast this

/-! ### Shot noise: counts → closeness, Chebyshev failure bound, union-bound arithmetic -/

section Noise
open Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast

variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F]
  [OrderedRing F]

/-- If the count `k` of outcome-0 results among `S` shots satisfies `|k - S p| < S/16` with
    `p = (1 + v)/2`, then `a = 2k - S` satisfies `|a - S v| < S/8` (i.e. `|ĉ - v| < 1/8`). -/
theorem close_of_count (S k : Nat) (v : F)
    (h1 : -((S : F) / 16) < (k : F) - (S : F) * ((1 + v) / 2))
    (h2 : (k : F) - (S : F) * ((1 + v) / 2) < (S : F) / 16) :
    -((S : F) / 8) < (((2 * (k : Int) - S : Int)) : F) - (S : F) * v ∧
      (((2 * (k : Int) - S : Int)) : F) - (S : F) * v < (S : F) / 8 := by
  have e : (((2 * (k : Int) - S : Int)) : F) = 2 * (k : F) - (S : F) := by
    rw [Ring.intCast_sub, Ring.intCast_mul, Ring.intCast_natCast, Ring.intCast_natCast]
    rw [show ((2 : Int) : F) = 2 from Ring.intCast_ofNat 2]
  rw [e]
  constructor <;> grind

/-- Chebyshev failure bound for one estimate: if `f` weights only shot counts with
    `|k - S p| ≥ S/16`, then `E[f] · S ≤ 64`, i.e. failure probability `≤ 64/S`. -/
theorem estimate_failure_le {p : F} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Nat) (hS : 0 < S)
    (f : Nat → F) (hf0 : ∀ k, 0 ≤ f k)
    (hf : ∀ k, f k = 0 ∨ (f k ≤ 1 ∧ ((S : F) / 16) ^ 2 ≤ ((k : F) - (S : F) * p) ^ 2)) :
    bexp p S f * (S : F) ≤ 64 := by
  have h := chebyshev_quarter hp0 hp1 S ((S : F) / 16) f hf0 hf
  have hSpos : (0 : F) < (S : F) := OrderedRing.pos_natCast_of_pos S hS
  have hE := bexp_nonneg hp0 hp1 S f hf0
  -- 4 E (S/16)² ≤ S  ⇒  E S² ≤ 64 S  ⇒  E S ≤ 64
  have h' : (bexp p S f * (S : F)) * (S : F) ≤ 64 * (S : F) := by grind
  exact (Field.IsOrdered.mul_le_mul_iff_of_pos_right hSpos).mp h'

end Noise

/-- Union bound arithmetic: `2L` estimates each failing with probability `≤ 64/S`; with
    `S ≥ 768 L` the total is `≤ 1/6`. -/
theorem union_bound_arith (L S : Nat) (hS : 768 * L ≤ S) :
    6 * (2 * L * 64) ≤ S := by omega

/-- Stage 2, re-exported: at least half of the units mod `N = m n` (coprime `m, n ≥ 3`) are
    good bases. -/
theorem stage2_density {N m n : Nat} (hNeq : N = m * n) (hm : 3 ≤ m) (hn : 3 ≤ n)
    (hcop : Nat.Coprime m n) : unitCount N ≤ 2 * goodCount N :=
  good_base_density hNeq hm hn hcop

/-! ### The deterministic Stage 3 core -/

section Core
open Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast

variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F]
  [OrderedRing F]

/-- **Stage 3 core (proved, relative to a `TrigModel`).**  Good base `a`, eigen-index `s`
    coprime to `r = ord a N` with `0 < s < r`, and shot estimates within `1/8` of the true
    `cos/sin(2π 2^j s/r)` at every level ⇒ the decoder's output, reduced mod 1 to `p/q`, has
    `s/r` as a continued-fraction convergent, and `gcd(a^(r/2) - 1, N)` is a nontrivial
    factor of `N`. -/
theorem stage3_core (T : TrigModel F) {N a : Nat} (hN : 2 ≤ N) (hg : IsGoodBase N a)
    (s : Nat) (hs : 0 < s) (hsr : s < ord a N) (hcop : Nat.gcd s (ord a N) = 1)
    (S : Nat) (hS : 0 < S) (ests : Nat → Est)
    (hclose : ∀ j, j < numLevels N →
      let θ : Rat := (2 : Rat) ^ j * ((s : Rat) / (ord a N : Rat))
      (-((S : F) / 8) < ((ests j).a : F) - (S : F) * T.cosT θ ∧
        ((ests j).a : F) - (S : F) * T.cosT θ < (S : F) / 8) ∧
      (-((S : F) / 8) < ((ests j).b : F) - (S : F) * T.sinT θ ∧
        ((ests j).b : F) - (S : F) * T.sinT θ < (S : F) / 8)) :
    ∃ p q : Nat, 0 < q ∧ p < q ∧
      (p : Rat) / q = decode (numLevels N) ests - (decode (numLevels N) ests).floor ∧
      IsConvergent p q s (ord a N) ∧
      (2 ≤ Nat.gcd (a ^ (ord a N / 2) - 1) N ∧ Nat.gcd (a ^ (ord a N / 2) - 1) N < N ∧
        Nat.gcd (a ^ (ord a N / 2) - 1) N ∣ N) := by
  have hM : ∀ j, j < numLevels N →
      MarginOK ((2 : Rat) ^ j * ((s : Rat) / (ord a N : Rat))) (ests j) := by
    intro j hj
    obtain ⟨⟨c1, c2⟩, ⟨s1, s2⟩⟩ := hclose j hj
    exact marginOK_of_close T _ S hS (ests j) c1 c2 s1 s2
  have hdec := decode_correct ((s : Rat) / (ord a N : Rat)) (numLevels N)
    (by unfold numLevels; omega) ests hM
  have hprec := decode_precision N
  set φt := decode (numLevels N) ests
  obtain ⟨p, q, hq, hpq, hpqe⟩ := frac_repr φt
  have hnear := nearT_shift _ _ _ φt.floor hdec
  rw [← hpqe] at hnear
  have hc := (ord_spec hN hg.1).2.1
  have hε0 : (0 : Rat) ≤ (3/32) / (2 : Rat) ^ (numLevels N - 1) := by
    have hP : (0 : Rat) < (2 : Rat) ^ (numLevels N - 1) := Rat.pow_pos rfl
    rw [Rat.div_def]
    have := (Lean.Grind.Field.IsOrdered.inv_pos_iff (a := (2 : Rat) ^ (numLevels N - 1))).mpr hP
    exact Lean.Grind.OrderedRing.mul_nonneg (by grind) (by grind)
  refine ⟨p, q, hq, hpq, hpqe, ?_, good_base_splits hN hg⟩
  exact recover_convergent _ hq hpq hs hsr hc hcop hε0 hprec hnear

end Core

/-! ### The OPEN end-to-end statement -/

/-- Little-endian binary encoding of a natural number into `m` bits. -/
def natBits : (m : Nat) → Nat → Bits m
  | 0, _ => .nil
  | m + 1, x => .cons (x % 2 == 1) (natBits m (x / 2))

def bitsNat : {m : Nat} → Bits m → Nat
  | 0, .nil => 0
  | _ + 1, .cons b rest => (if b then 1 else 0) + 2 * bitsNat rest

/-- The inverse permutation of `U_a^{2^j} : |x⟩ ↦ |a^{2^j} x mod N⟩` on `m`-bit registers
    (identity on `x ≥ N`); the inverse multiplier is `a^((ord a N - 1)·2^j)`. -/
def mulInvPerm (N a j m : Nat) (x : Bits m) : Bits m :=
  if bitsNat x < N then natBits m ((a ^ ((ord a N - 1) * 2 ^ j) * bitsNat x) % N) else x

/-- OPEN (`stage3_closure`).  For every admissible `N` (odd, `N = m n`, coprime `m, n ≥ 3`) and
    every data width `w` with `N ≤ 2^w`, given ANY exact circuits `ctrlU a j` implementing
    controlled-`U_a^{2^j}` (`ImplementsCtrl` w.r.t. `mulInvPerm`), the circuit
    `build N w ctrlU` (phase estimation + post-processing + verification, over the exact gate
    set) accepts with integer weight `3w ≥ 2·2^h`, and it is SOUND: every basis state in the
    final support with the output bit set carries, in the register read by `factorOut`, a
    nontrivial factor of `N`.  (Uniformity of `build` in `N` is a further, separate
    requirement for `BQP`.)  Nothing in the repository assumes this.
    NOTE: DEGENERATE — proved classically by `stage3ClosureOpen_degenerate`
    (`KitaevEndToEnd.lean`), since `factorOut` may depend on `N`; see item 5 above. -/
def Stage3ClosureOpen : Prop :=
  ∃ (build : (N w : Nat) → (Nat → Nat → List (QGate (w + 1))) → QuantumCircuit 0)
    (factorOut : (N w : Nat) → (ctrlU : Nat → Nat → List (QGate (w + 1))) →
      Bits (0 + (build N w ctrlU).ancillas) → Nat),
    ∀ (N m n w : Nat), N = m * n → 3 ≤ m → 3 ≤ n → Nat.Coprime m n → N % 2 = 1 → N ≤ 2 ^ w →
      ∀ ctrlU : Nat → Nat → List (QGate (w + 1)),
        (∀ a j, Nat.Coprime a N → ImplementsCtrl (ctrlU a j) (mulInvPerm N a j w)) →
        accepts (runQuantum (build N w ctrlU) .nil) (build N w ctrlU).output ∧
        ∀ bs, (runQuantum (build N w ctrlU) .nil).amp bs ≠ 0 →
          bs.get (build N w ctrlU).output = true →
          2 ≤ factorOut N w ctrlU bs ∧ factorOut N w ctrlU bs < N ∧ factorOut N w ctrlU bs ∣ N

end Kitaev
end PvsBQP
