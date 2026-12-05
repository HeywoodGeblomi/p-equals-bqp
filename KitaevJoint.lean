import KitaevTest

/-!
# Stage 3: the eigenbasis joint law — `KitaevJointLawOpen` (proved)

For `U` (inverse permutation `πinv`, injective) of order `r` on the orbit of `x₁`
(`p_j = πinv^j x₁`, `p_r = p_0`, `p_j ≠ p_0` for `0 < j < r`), starting from `|x₁⟩`,
every branch state `b = branchState πinv ts os |x₁⟩` satisfies

  `‖b‖² / 2^h = (1/r) Σ_{s<r} Π_i Bern_i(o_i | s)`        (`kitaev_joint_law`).

Proof, entirely over an abstract ordered field `F` with a `TrigModel` (no `π`, no analysis):

* `Cx F` is made a `Lean.Grind.CommRing` (pointwise identities, `grind`);
* the orbit coefficients `a_j = b(p_j) ∈ Cx F` and the discrete Fourier transform
  `G(s) = Σ_{j<r} a_j ω^{s j}` (`ω = T.omega r`);
* `U` acts on orbit coefficients by rotation (`a_j ↦ a_{(j+1) mod r}`), hence diagonally on `G`:
  `G_{Ug}(s) = ω^{s(r-1)} G_g(s)` (`fourier_applyU`); each test multiplies `G(s)` by
  `1 ± μ` (cos-test) or `2(1 ± (-i)μ)` (sin-test), `μ = ω^{k s (r-1)}` (`fourier_testStep`);
* `|1 ± e(θ)|² = 4·(1 ± cos 2πθ)/2`, `|2(1 ± (-i)e(θ))|² = 16·(1 ± sin 2πθ)/2` (Pythagoras);
* Parseval `Σ_s |G(s)|² = r Σ_j |a_j|²` from `omega_orthogonality` (`parseval`);
* `b` vanishes off the orbit (injectivity), so `‖b‖² = Σ_j |a_j|²`, and `G_{|x₁⟩} ≡ 1`;
* the eigen-index `s(r-1) ≡ -s (mod r)` is re-indexed to `s` (`fsum_reflect`, periodicity of
  `cosT`, `sinT`).
-/

namespace PvsBQP
namespace Kitaev

open Lean.Grind Analytic RealEnc

set_option linter.unusedSectionVars false

section CxRing

variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F]
  [OrderedRing F]

attribute [local instance] Semiring.natCast Ring.intCast

namespace CxR

instance : Add (Cx F) := ⟨Cx.add⟩
instance : Mul (Cx F) := ⟨Cx.mul⟩
instance : Neg (Cx F) := ⟨fun z => ⟨-z.re, -z.im⟩⟩
instance : Sub (Cx F) := ⟨Cx.sub⟩
instance : NatCast (Cx F) := ⟨fun n => ⟨(n : F), 0⟩⟩
instance : IntCast (Cx F) := ⟨fun i => ⟨(i : F), 0⟩⟩
instance (n : Nat) : OfNat (Cx F) n := ⟨⟨(n : F), 0⟩⟩
instance : HPow (Cx F) Nat (Cx F) := ⟨Cx.pow⟩
instance : SMul Nat (Cx F) := ⟨fun n z => (n : Cx F) * z⟩
instance : SMul Int (Cx F) := ⟨fun i z => (i : Cx F) * z⟩

@[simp] theorem add_re (z w : Cx F) : (z + w).re = z.re + w.re := rfl
@[simp] theorem add_im (z w : Cx F) : (z + w).im = z.im + w.im := rfl
@[simp] theorem mul_re (z w : Cx F) : (z * w).re = z.re * w.re - z.im * w.im := rfl
@[simp] theorem mul_im (z w : Cx F) : (z * w).im = z.re * w.im + z.im * w.re := rfl
@[simp] theorem neg_re (z : Cx F) : (-z).re = -z.re := rfl
@[simp] theorem neg_im (z : Cx F) : (-z).im = -z.im := rfl
@[simp] theorem sub_re (z w : Cx F) : (z - w).re = z.re - w.re := rfl
@[simp] theorem sub_im (z w : Cx F) : (z - w).im = z.im - w.im := rfl
@[simp] theorem natCast_re (n : Nat) : (n : Cx F).re = (n : F) := rfl
@[simp] theorem natCast_im (n : Nat) : (n : Cx F).im = 0 := rfl
@[simp] theorem intCast_re (i : Int) : (i : Cx F).re = (i : F) := rfl
@[simp] theorem intCast_im (i : Int) : (i : Cx F).im = 0 := rfl
@[simp] theorem ofNat_re (n : Nat) : (OfNat.ofNat n : Cx F).re = (n : F) := rfl
@[simp] theorem ofNat_im (n : Nat) : (OfNat.ofNat n : Cx F).im = 0 := rfl

@[simp] theorem zero_re : (0 : Cx F).re = 0 := Semiring.natCast_zero
@[simp] theorem zero_im : (0 : Cx F).im = 0 := rfl
@[simp] theorem one_re : (1 : Cx F).re = 1 := Semiring.natCast_one
@[simp] theorem one_im : (1 : Cx F).im = 0 := rfl

@[simp] theorem two_re : (2 : Cx F).re = ((2 : Nat) : F) := rfl
@[simp] theorem two_im : (2 : Cx F).im = 0 := rfl

theorem ext {z w : Cx F} (h1 : z.re = w.re) (h2 : z.im = w.im) : z = w := Cx.ext' h1 h2

instance instCommRing : CommRing (Cx F) where
  add_zero := by intro a; apply ext <;> simp <;> grind
  add_comm := by intro a b; apply ext <;> simp <;> grind
  add_assoc := by intro a b c; apply ext <;> simp <;> grind
  mul_assoc := by intro a b c; apply ext <;> simp <;> grind
  mul_one := by intro a; apply ext <;> simp <;> grind
  one_mul := by intro a; apply ext <;> simp <;> grind
  left_distrib := by intro a b c; apply ext <;> simp <;> grind
  right_distrib := by intro a b c; apply ext <;> simp <;> grind
  zero_mul := by intro a; apply ext <;> simp <;> grind
  mul_zero := by intro a; apply ext <;> simp <;> grind
  pow_zero := by intro a; show Cx.pow a 0 = 1; apply ext <;> simp [Cx.pow, Cx.one]
  pow_succ := fun _ _ => rfl
  ofNat_succ := by
    intro a; apply ext <;> simp [Semiring.natCast_succ] <;> grind
  ofNat_eq_natCast := fun _ => rfl
  nsmul_eq_natCast_mul := fun _ _ => rfl
  neg_add_cancel := by intro a; apply ext <;> simp <;> grind
  sub_eq_add_neg := by intro a b; apply ext <;> simp <;> grind
  neg_zsmul := by
    intro i a
    show ((-i : Int) : Cx F) * a = -((i : Cx F) * a)
    apply ext <;> simp [Ring.intCast_neg] <;> grind
  zsmul_natCast_eq_nsmul := by
    intro n a
    show ((n : Int) : Cx F) * a = (n : Cx F) * a
    apply ext <;> simp [Ring.intCast_natCast]
  intCast_ofNat := by
    intro n; apply ext
    · show (((n : Nat) : Int) : F) = (n : F); exact Ring.intCast_natCast n
    · rfl
  intCast_neg := by
    intro i; apply ext <;> simp [Ring.intCast_neg] <;> grind
  mul_comm := by intro a b; apply ext <;> simp <;> grind

end CxR

end CxRing

/-! ### Finite sums in a commutative ring -/

section FSum

variable {α : Type} [CommRing α]

def fsum (f : Nat → α) : Nat → α
  | 0 => 0
  | n + 1 => fsum f n + f n

theorem fsum_congr {f g : Nat → α} : ∀ {n : Nat}, (∀ j, j < n → f j = g j) → fsum f n = fsum g n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [fsum]; rw [fsum_congr (fun j hj => h j (by omega)), h n (by omega)]

theorem fsum_zero : ∀ n, fsum (fun _ => (0 : α)) n = 0
  | 0 => rfl
  | n + 1 => by simp only [fsum]; rw [fsum_zero n]; grind

theorem fsum_add (f g : Nat → α) : ∀ n, fsum (fun j => f j + g j) n = fsum f n + fsum g n
  | 0 => by simp only [fsum]; grind
  | n + 1 => by simp only [fsum]; rw [fsum_add f g n]; grind

theorem fsum_sub (f g : Nat → α) : ∀ n, fsum (fun j => f j - g j) n = fsum f n - fsum g n
  | 0 => by simp only [fsum]; grind
  | n + 1 => by simp only [fsum]; rw [fsum_sub f g n]; grind

theorem fsum_mul_left (c : α) (f : Nat → α) : ∀ n, fsum (fun j => c * f j) n = c * fsum f n
  | 0 => by simp only [fsum]; grind
  | n + 1 => by simp only [fsum]; rw [fsum_mul_left c f n]; grind

theorem fsum_mul_right (c : α) (f : Nat → α) : ∀ n, fsum (fun j => f j * c) n = fsum f n * c
  | 0 => by simp only [fsum]; grind
  | n + 1 => by simp only [fsum]; rw [fsum_mul_right c f n]; grind

theorem fsum_succ_left (f : Nat → α) : ∀ n, fsum f (n + 1) = f 0 + fsum (fun j => f (j + 1)) n
  | 0 => by simp only [fsum]; grind
  | n + 1 => by
    have ih := fsum_succ_left f n
    simp only [fsum] at ih ⊢; rw [ih]; grind

theorem fsum_swap (f : Nat → Nat → α) (a : Nat) : ∀ b,
    fsum (fun i => fsum (fun j => f i j) b) a = fsum (fun j => fsum (fun i => f i j) a) b
  | 0 => by simp only [fsum]; exact fsum_zero a
  | b + 1 => by
    simp only [fsum]
    rw [fsum_add (fun i => fsum (fun j => f i j) b) (fun i => f i b) a, fsum_swap f a b]

theorem fsum_ite (c : Nat → α) {i : Nat} : ∀ {n : Nat}, i < n →
    fsum (fun j => if j = i then c j else 0) n = c i
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    simp only [fsum]
    by_cases hin : i = n
    · subst hin
      have : fsum (fun j => if j = i then c j else 0) i = 0 := by
        rw [fsum_congr (g := fun _ => 0) (fun j hj => by
          have : j ≠ i := by omega
          simp only [this, ↓reduceIte])]
        exact fsum_zero i
      rw [this]; simp only [↓reduceIte]; grind
    · rw [fsum_ite c (by omega)]
      have : n ≠ i := fun e => hin e.symm
      simp only [this, ↓reduceIte]; grind

theorem fsum_rotate (f : Nat → α) (q : Nat) :
    fsum (fun j => f ((j + 1) % (q + 1))) (q + 1) = fsum f (q + 1) := by
  rw [fsum_succ_left f q]
  simp only [fsum]
  rw [Nat.mod_self]
  rw [fsum_congr (g := fun j => f (j + 1)) (fun j hj => by
    rw [Nat.mod_eq_of_lt (by omega)])]
  grind

theorem fsum_rev (f : Nat → α) : ∀ n, fsum (fun j => f (n - 1 - j)) n = fsum f n
  | 0 => rfl
  | n + 1 => by
    show fsum (fun j => f (n + 1 - 1 - j)) n + f (n + 1 - 1 - n) = fsum f (n + 1)
    have h1 : fsum (fun j => f (n + 1 - 1 - j)) n = fsum (fun j => f (j + 1)) n := by
      rw [fsum_congr (g := fun j => (fun i => f (i + 1)) (n - 1 - j)) (fun j hj => by
        show f (n + 1 - 1 - j) = f (n - 1 - j + 1)
        congr 1; omega)]
      exact fsum_rev (fun i => f (i + 1)) n
    rw [h1, show n + 1 - 1 - n = 0 by omega]
    rw [fsum_succ_left f n]
    grind

theorem fsum_reflect (f : Nat → α) (q : Nat) :
    fsum (fun s => f ((q + 1 - s) % (q + 1))) (q + 1) = fsum f (q + 1) := by
  rw [fsum_succ_left _ q, fsum_succ_left f q]
  simp only [Nat.sub_zero, Nat.mod_self]
  congr 1
  rw [fsum_congr (g := fun j => (fun i => f (i + 1)) (q - 1 - j)) (fun j hj => by
    show f ((q + 1 - (j + 1)) % (q + 1)) = f (q - 1 - j + 1)
    congr 1
    rw [Nat.mod_eq_of_lt (by omega)]; omega)]
  exact fsum_rev (fun i => f (i + 1)) q

theorem foldl_range_eq (f : Nat → α) : ∀ n, ((List.range n).map f).foldl (· + ·) 0 = fsum f n
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.foldl_append, foldl_range_eq f n]
    rfl

theorem fsum_mul_fsum (f g : Nat → α) (a b : Nat) :
    fsum f a * fsum g b = fsum (fun i => fsum (fun j => f i * g j) b) a := by
  rw [← fsum_mul_right (fsum g b) f a]
  apply fsum_congr; intro i _
  rw [fsum_mul_left]

end FSum

/-- Natural-number finite sums (for `sumOver`). -/
def nsum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => nsum f n + f n

theorem sumOver_nsum {m : Nat} (h : Nat → Bits m → Nat) : ∀ n,
    sumOver m (fun x => nsum (fun j => h j x) n) = nsum (fun j => sumOver m (h j)) n
  | 0 => sumOver_zero
  | n + 1 => by
    simp only [nsum]
    rw [sumOver_add (fun x => nsum (fun j => h j x) n) (h n), sumOver_nsum h n]

theorem nsum_congr {f g : Nat → Nat} : ∀ {n : Nat}, (∀ j, j < n → f j = g j) → nsum f n = nsum g n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [nsum]; rw [nsum_congr (fun j hj => h j (by omega)), h n (by omega)]

theorem nsum_zero : ∀ n, nsum (fun _ => 0) n = 0
  | 0 => rfl
  | n + 1 => by simp only [nsum]; rw [nsum_zero n]

theorem nsum_single {f : Nat → Nat} {j0 : Nat} : ∀ {n : Nat}, j0 < n →
    (∀ j, j < n → j ≠ j0 → f j = 0) → nsum f n = f j0
  | 0, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, h, hz => by
    simp only [nsum]
    by_cases hj : j0 = n
    · subst hj
      rw [nsum_congr (g := fun _ => 0) (fun j hj' => hz j (by omega) (by omega)), nsum_zero]
      omega
    · rw [nsum_single (by omega) (fun j hj' hne => hz j (by omega) hne), hz n (by omega) (by omega),
        Nat.add_zero]


/-! ### Orbit coefficients and the discrete Fourier transform -/

section JL

variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F]
  [OrderedRing F]

attribute [local instance] Semiring.natCast Ring.intCast

/-- `-i`. -/
def negI : Cx F := ⟨0, -1⟩

/-- `p_j = πinv^j x₁`. -/
def orb {m : Nat} (πinv : Bits m → Bits m) (x₁ : Bits m) (j : Nat) : Bits m :=
  Nat.repeat πinv j x₁

/-- Orbit coefficient `a_j = g(p_j) ∈ Cx F`. -/
def coef {m : Nat} (πinv : Bits m → Bits m) (x₁ : Bits m) (g : CState m) (j : Nat) : Cx F :=
  ⟨(g.re (orb πinv x₁ j) : F), (g.im (orb πinv x₁ j) : F)⟩

/-- `G_g(s) = Σ_{j<r} a_j ω^{s j}`. -/
def four (T : TrigModel F) (r : Nat) {m : Nat} (πinv : Bits m → Bits m) (x₁ : Bits m)
    (g : CState m) (s : Nat) : Cx F :=
  fsum (fun j => coef πinv x₁ g j * T.omega r ^ (s * j)) r

variable {m : Nat} (πinv : Bits m → Bits m) (x₁ : Bits m)

theorem two_cast : ((2 : Int) : F) = ((2 : Nat) : F) := Ring.intCast_natCast 2

theorem coef_addC (f g : CState m) (j : Nat) :
    (coef πinv x₁ (addC f g) j : Cx F) = coef πinv x₁ f j + coef πinv x₁ g j := by
  apply CxR.ext <;> simp [coef, addC, Ring.intCast_add]

theorem coef_subC (f g : CState m) (j : Nat) :
    (coef πinv x₁ (subC f g) j : Cx F) = coef πinv x₁ f j - coef πinv x₁ g j := by
  apply CxR.ext <;> simp [coef, subC, Ring.intCast_sub]

theorem coef_smul2 (f : CState m) (j : Nat) :
    (coef πinv x₁ (smul2 f) j : Cx F) = 2 * coef πinv x₁ f j := by
  apply CxR.ext <;> simp [coef, smul2, Ring.intCast_mul, two_cast] <;> grind

theorem coef_mulNegI (f : CState m) (j : Nat) :
    (coef πinv x₁ (mulNegIC f) j : Cx F) = negI * coef πinv x₁ f j := by
  apply CxR.ext <;> simp [coef, mulNegIC, CState.mulNegI, negI, Ring.intCast_neg] <;> grind

theorem coef_applyU {r : Nat} (_hr0 : 0 < r) (hper : Nat.repeat πinv r x₁ = x₁) (g : CState m)
    {j : Nat} (hj : j < r) :
    (coef πinv x₁ (applyU πinv g) j : Cx F) = coef πinv x₁ g ((j + 1) % r) := by
  have e : πinv (orb πinv x₁ j) = orb πinv x₁ ((j + 1) % r) := by
    show orb πinv x₁ (j + 1) = _
    by_cases h : j + 1 < r
    · rw [Nat.mod_eq_of_lt h]
    · have : j + 1 = r := by omega
      rw [this, Nat.mod_self]; exact hper
  apply CxR.ext <;> simp only [coef, applyU, e]

section Omega

variable (T : TrigModel F) {r : Nat}

theorem pow_add' (z : Cx F) (a b : Nat) : z ^ a * z ^ b = z ^ (a + b) := (Cx.pow_add z a b).symm

theorem pow_mul' (z : Cx F) (a b : Nat) : (z ^ a) ^ b = z ^ (a * b) := (Cx.pow_mul z a b).symm

theorem omega_pow_mod (hr0 : 0 < r) (a : Nat) : T.omega r ^ a = T.omega r ^ (a % r) := by
  have h : Cx.pow (T.omega r) (r * (a / r) + a % r) = Cx.pow (T.omega r) (a % r) := by
    rw [Cx.pow_add, Cx.pow_mul, T.omega_pow_self hr0, Cx.pow_one_base]
    apply Cx.ext' <;> simp [Cx.mul, Cx.one] <;> grind
  rw [Nat.div_add_mod] at h
  exact h

theorem omega_pow_eq (hr0 : 0 < r) {a b : Nat} (h : a % r = b % r) :
    T.omega r ^ a = T.omega r ^ b := by
  rw [omega_pow_mod T hr0 a, omega_pow_mod T hr0 b, h]

theorem rot_identity (q s j : Nat) (hj : j < q + 1) :
    T.omega (q + 1) ^ (s * q) * T.omega (q + 1) ^ (s * ((j + 1) % (q + 1))) =
      T.omega (q + 1) ^ (s * j) := by
  rw [pow_add']
  apply omega_pow_eq T (by omega)
  by_cases h : j < q
  · rw [Nat.mod_eq_of_lt (show j + 1 < q + 1 by omega)]
    have : s * q + s * (j + 1) = s * j + (q + 1) * s := by
      rw [Nat.mul_succ, Nat.succ_mul, Nat.mul_comm q s]; omega
    rw [this, Nat.add_mul_mod_self_left]
  · have : j = q := by omega
    subst this
    rw [Nat.mod_self, Nat.mul_zero, Nat.add_zero]

end Omega

theorem four_applyU (T : TrigModel F) {r : Nat} (hr0 : 0 < r) (hper : Nat.repeat πinv r x₁ = x₁)
    (g : CState m) (s : Nat) :
    four T r πinv x₁ (applyU πinv g) s = T.omega r ^ (s * (r - 1)) * four T r πinv x₁ g s := by
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  unfold four
  rw [fsum_congr (g := fun j => (fun j' => coef πinv x₁ g j' *
      (T.omega (q + 1) ^ (s * q) * T.omega (q + 1) ^ (s * j'))) ((j + 1) % (q + 1)))
    (fun j hj => by
      show coef πinv x₁ (applyU πinv g) j * _ = coef πinv x₁ g ((j + 1) % (q + 1)) *
        (T.omega (q + 1) ^ (s * q) * T.omega (q + 1) ^ (s * ((j + 1) % (q + 1))))
      rw [coef_applyU πinv x₁ hr0 hper g hj, rot_identity T q s j hj])]
  refine Eq.trans (fsum_rotate (fun j' => coef πinv x₁ g j' *
      (T.omega (q + 1) ^ (s * q) * T.omega (q + 1) ^ (s * j'))) q) ?_
  rw [← fsum_mul_left]
  apply fsum_congr; intro j _; grind

theorem four_applyUPow (T : TrigModel F) {r : Nat} (hr0 : 0 < r)
    (hper : Nat.repeat πinv r x₁ = x₁) (s : Nat) : ∀ (k : Nat) (g : CState m),
    four T r πinv x₁ (applyUPow πinv k g) s =
      (T.omega r ^ (s * (r - 1))) ^ k * four T r πinv x₁ g s
  | 0, g => by simp only [applyUPow]; rw [Semiring.pow_zero]; grind
  | k + 1, g => by
    show four T r πinv x₁ (applyU πinv (applyUPow πinv k g)) s = _
    rw [four_applyU πinv x₁ T hr0 hper, four_applyUPow T hr0 hper s k g, Semiring.pow_succ]
    grind

theorem four_addC (T : TrigModel F) (r : Nat) (f g : CState m) (s : Nat) :
    four T r πinv x₁ (addC f g) s = four T r πinv x₁ f s + four T r πinv x₁ g s := by
  unfold four; rw [← fsum_add]; apply fsum_congr; intro j _; rw [coef_addC]; grind

theorem four_subC (T : TrigModel F) (r : Nat) (f g : CState m) (s : Nat) :
    four T r πinv x₁ (subC f g) s = four T r πinv x₁ f s - four T r πinv x₁ g s := by
  unfold four; rw [← fsum_sub]; apply fsum_congr; intro j _; rw [coef_subC]; grind

theorem four_smul2 (T : TrigModel F) (r : Nat) (f : CState m) (s : Nat) :
    four T r πinv x₁ (smul2 f) s = 2 * four T r πinv x₁ f s := by
  unfold four; rw [← fsum_mul_left]; apply fsum_congr; intro j _; rw [coef_smul2]; grind

theorem four_mulNegI (T : TrigModel F) (r : Nat) (f : CState m) (s : Nat) :
    four T r πinv x₁ (mulNegIC f) s = negI * four T r πinv x₁ f s := by
  unfold four; rw [← fsum_mul_left]; apply fsum_congr; intro j _; rw [coef_mulNegI]; grind

/-- Multiplier of one test on `G(s)`. -/
def tfac (isSin o : Bool) (z : Cx F) : Cx F :=
  match isSin, o with
  | false, false => 1 + z
  | false, true => 1 - z
  | true, false => 2 + 2 * (negI * z)
  | true, true => 2 - 2 * (negI * z)

theorem four_testStep (T : TrigModel F) {r : Nat} (hr0 : 0 < r)
    (hper : Nat.repeat πinv r x₁ = x₁) (k : Nat) (isSin o : Bool) (f : CState m) (s : Nat) :
    four T r πinv x₁ (testStep πinv k isSin o f) s =
      tfac isSin o ((T.omega r ^ (s * (r - 1))) ^ k) * four T r πinv x₁ f s := by
  have hU := four_applyUPow πinv x₁ T hr0 hper s k f
  cases isSin <;> cases o
  · show four T r πinv x₁ (addC f (applyUPow πinv k f)) s = _
    rw [four_addC, hU]; simp only [tfac]; grind
  · show four T r πinv x₁ (subC f (applyUPow πinv k f)) s = _
    rw [four_subC, hU]; simp only [tfac]; grind
  · show four T r πinv x₁ (addC (smul2 f) (smul2 (mulNegIC (applyUPow πinv k f)))) s = _
    rw [four_addC, four_smul2, four_smul2, four_mulNegI, hU]; simp only [tfac]; grind
  · show four T r πinv x₁ (subC (smul2 f) (smul2 (mulNegIC (applyUPow πinv k f)))) s = _
    rw [four_subC, four_smul2, four_smul2, four_mulNegI, hU]; simp only [tfac]; grind

/-- Product of the test multipliers for eigen-index `s`. -/
def cprod (T : TrigModel F) (r s : Nat) : List (Nat × Bool) → List Bool → Cx F
  | (k, isSin) :: ts, o :: os => tfac isSin o ((T.omega r ^ (s * (r - 1))) ^ k) * cprod T r s ts os
  | _, _ => 1

theorem four_branch (T : TrigModel F) {r : Nat} (hr0 : 0 < r)
    (hper : Nat.repeat πinv r x₁ = x₁) (s : Nat) : ∀ (ts : List (Nat × Bool)) (os : List Bool)
    (f : CState m), four T r πinv x₁ (branchState πinv ts os f) s =
      cprod T r s ts os * four T r πinv x₁ f s
  | [], os, f => by
    show four T r πinv x₁ f s = cprod T r s [] os * _
    cases os <;> (simp only [cprod]; grind)
  | (k, isSin) :: ts, [], f => by
    show four T r πinv x₁ f s = 1 * _
    grind
  | (k, isSin) :: ts, o :: os, f => by
    show four T r πinv x₁ (branchState πinv ts os (testStep πinv k isSin o f)) s = _
    rw [four_branch T hr0 hper s ts os, four_testStep πinv x₁ T hr0 hper]
    simp only [cprod]; grind

end JL

/-! ### Test multipliers: norms, Hadamard counts, periodicity -/

section Norms

variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F]
  [OrderedRing F]

attribute [local instance] Semiring.natCast Ring.intCast

/-- Bernoulli likelihood of one test (as in `bernProd`). -/
def bfac (T : TrigModel F) (θ : Rat) (isSin o : Bool) : F :=
  let v : F := if isSin then T.sinT θ else T.cosT θ
  if o then (1 - v) / 2 else (1 + v) / 2

theorem bernProd_cons (T : TrigModel F) (r s k : Nat) (isSin o : Bool) (ts : List (Nat × Bool))
    (os : List Bool) : bernProd T r s ((k, isSin) :: ts) (o :: os) =
      bfac T (((k * s : Nat) : Rat) / (r : Rat)) isSin o * bernProd T r s ts os := rfl

/-- Hadamard factor `Π (4 or 16)`. -/
def hfac : List (Nat × Bool) → List Bool → F
  | (_, isSin) :: ts, _ :: os => (if isSin then ((16 : Nat) : F) else ((4 : Nat) : F)) * hfac ts os
  | _, _ => 1

theorem normSq_tfac (T : TrigModel F) (θ : Rat) (isSin o : Bool) :
    Cx.normSq (tfac isSin o (T.expT θ)) =
      (if isSin then ((16 : Nat) : F) else ((4 : Nat) : F)) * bfac T θ isSin o := by
  have hp := T.pythag θ
  cases isSin <;> cases o <;>
    simp [tfac, bfac, Cx.normSq, TrigModel.expT, negI] <;> grind

theorem normSq_cprod (T : TrigModel F) (r s : Nat) : ∀ (ts : List (Nat × Bool)) (os : List Bool),
    Cx.normSq (cprod T r s ts os) = hfac ts os * bernProd T r (s * (r - 1)) ts os
  | [], os => by
    cases os <;> simp [cprod, hfac, bernProd, Cx.normSq] <;> grind
  | (k, isSin) :: ts, [] => by simp [cprod, hfac, bernProd, Cx.normSq] <;> grind
  | (k, isSin) :: ts, o :: os => by
    have hm : Cx.normSq (cprod T r s ((k, isSin) :: ts) (o :: os)) =
        Cx.normSq (tfac isSin o ((T.omega r ^ (s * (r - 1))) ^ k)) *
          Cx.normSq (cprod T r s ts os) :=
      Cx.normSq_mul _ _
    have he : (T.omega r ^ (s * (r - 1))) ^ k = T.expT (((k * (s * (r - 1)) : Nat) : Rat) / r) := by
      rw [pow_mul']
      rw [Nat.mul_comm (s * (r - 1)) k]
      exact T.omega_pow r _
    rw [hm, he, normSq_tfac, normSq_cprod T r s ts os, bernProd_cons]
    simp only [hfac]; grind

/-- Hadamard count of a branch state. -/
def hcount : List (Nat × Bool) → List Bool → Nat
  | (_, isSin) :: ts, _ :: os => (if isSin then 4 else 2) + hcount ts os
  | _, _ => 0

theorem testStep_hadamards_val {m : Nat} (πinv : Bits m → Bits m) (k : Nat) (isSin o : Bool)
    (f : CState m) : (testStep πinv k isSin o f).hadamards =
      f.hadamards + (if isSin then 4 else 2) := by
  cases isSin <;> cases o <;> rfl

theorem branchState_hadamards {m : Nat} (πinv : Bits m → Bits m) :
    ∀ (ts : List (Nat × Bool)) (os : List Bool) (f : CState m),
    (branchState πinv ts os f).hadamards = f.hadamards + hcount ts os
  | [], os, f => by cases os <;> rfl
  | (k, isSin) :: ts, [], f => rfl
  | (k, isSin) :: ts, o :: os, f => by
    show (branchState πinv ts os (testStep πinv k isSin o f)).hadamards = _
    rw [branchState_hadamards πinv ts os, testStep_hadamards_val]
    simp only [hcount]; omega

theorem two_pow_hcount : ∀ (ts : List (Nat × Bool)) (os : List Bool),
    ((2 ^ hcount ts os : Nat) : F) = hfac ts os
  | [], os => by cases os <;> simp [hcount, hfac, Semiring.natCast_one]
  | (k, isSin) :: ts, [] => by simp [hcount, hfac, Semiring.natCast_one]
  | (k, isSin) :: ts, o :: os => by
    simp only [hcount, hfac]
    rw [Nat.pow_add, Semiring.natCast_mul, two_pow_hcount ts os]
    cases isSin <;> rfl

theorem trig_add_nat (T : TrigModel F) (θ : Rat) : ∀ n : Nat,
    T.cosT (θ + (n : Rat)) = T.cosT θ ∧ T.sinT (θ + (n : Rat)) = T.sinT θ
  | 0 => by
    rw [show θ + ((0 : Nat) : Rat) = θ by grind]; exact ⟨rfl, rfl⟩
  | n + 1 => by
    have e : θ + ((n + 1 : Nat) : Rat) = (θ + (n : Rat)) + 1 := by push_cast; grind
    obtain ⟨ih1, ih2⟩ := trig_add_nat T θ n
    have c := T.cos_add (θ + (n : Rat)) 1
    have s := T.sin_add (θ + (n : Rat)) 1
    rw [e, c, s, T.cos_one, T.sin_one, ih1, ih2]
    constructor <;> grind

theorem bfac_shift (T : TrigModel F) {r : Nat} (hr0 : 0 < r) (k s : Nat) (isSin o : Bool) :
    bfac T (((k * s : Nat) : Rat) / (r : Rat)) isSin o =
      bfac T (((k * (s % r) : Nat) : Rat) / (r : Rat)) isSin o := by
  have hk : k * s = k * (s % r) + r * (k * (s / r)) := by
    have := Nat.mod_add_div s r
    calc k * s = k * (s % r + r * (s / r)) := by rw [this]
      _ = _ := by grind
  have hr : (r : Rat) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hr0)
  have e : ((k * s : Nat) : Rat) / (r : Rat) =
      ((k * (s % r) : Nat) : Rat) / (r : Rat) + ((k * (s / r) : Nat) : Rat) := by
    rw [hk]; push_cast; grind
  obtain ⟨h1, h2⟩ := trig_add_nat T (((k * (s % r) : Nat) : Rat) / (r : Rat)) (k * (s / r))
  simp only [bfac, e, h1, h2]

theorem bernProd_mod (T : TrigModel F) {r : Nat} (hr0 : 0 < r) (s : Nat) :
    ∀ (ts : List (Nat × Bool)) (os : List Bool), bernProd T r s ts os = bernProd T r (s % r) ts os
  | [], os => by cases os <;> rfl
  | (k, isSin) :: ts, [] => rfl
  | (k, isSin) :: ts, o :: os => by
    rw [bernProd_cons, bernProd_cons, bfac_shift T hr0, bernProd_mod T hr0 s ts os]

theorem reflect_index (q s : Nat) (hs : s < q + 1) : (s * q) % (q + 1) = (q + 1 - s) % (q + 1) := by
  rcases s with _ | t
  · simp
  · have : (t + 1) * q = (q - t) + (q + 1) * t := by
      rw [Nat.succ_mul, Nat.succ_mul, Nat.mul_comm t q]; omega
    rw [this, Nat.add_mul_mod_self_left]
    congr 1; omega

theorem sum_bern_reflect (T : TrigModel F) {r : Nat} (hr0 : 0 < r) (ts : List (Nat × Bool))
    (os : List Bool) :
    fsum (fun s => bernProd T r (s * (r - 1)) ts os) r = fsum (fun s => bernProd T r s ts os) r := by
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [fsum_congr (g := fun s => (fun s' => bernProd T (q + 1) s' ts os) ((q + 1 - s) % (q + 1)))
    (fun s hs => by
      show bernProd T (q + 1) (s * q) ts os = bernProd T (q + 1) ((q + 1 - s) % (q + 1)) ts os
      rw [bernProd_mod T hr0 (s * q), reflect_index q s hs, ← bernProd_mod T hr0])]
  exact fsum_reflect (fun s' => bernProd T (q + 1) s' ts os) q

end Norms

/-! ### Parseval for the `r`-point transform -/

section Parseval

variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F]
  [OrderedRing F]

attribute [local instance] Semiring.natCast Ring.intCast

theorem conj_add (z w : Cx F) : Cx.conj (z + w) = Cx.conj z + Cx.conj w := by
  apply CxR.ext <;> simp [Cx.conj] <;> grind

theorem conj_mul (z w : Cx F) : Cx.conj (z * w) = Cx.conj z * Cx.conj w := by
  apply CxR.ext <;> simp [Cx.conj] <;> grind

theorem conj_one : Cx.conj (1 : Cx F) = 1 := by
  apply CxR.ext <;> simp [Cx.conj] <;> grind

theorem conj_fsum (f : Nat → Cx F) : ∀ n, Cx.conj (fsum f n) = fsum (fun j => Cx.conj (f j)) n
  | 0 => by apply CxR.ext <;> simp [Cx.conj, fsum] <;> grind
  | n + 1 => by simp only [fsum]; rw [conj_add, conj_fsum f n]

theorem conj_pow (z : Cx F) : ∀ n : Nat, Cx.conj (z ^ n) = (Cx.conj z) ^ n
  | 0 => by rw [Semiring.pow_zero, Semiring.pow_zero, conj_one]
  | n + 1 => by rw [Semiring.pow_succ, Semiring.pow_succ, conj_mul, conj_pow z n]

theorem re_fsum (f : Nat → Cx F) : ∀ n, (fsum f n).re = fsum (fun j => (f j).re) n
  | 0 => by simp [fsum]
  | n + 1 => by simp only [fsum]; rw [CxR.add_re, re_fsum f n]

theorem mul_conj_re (z : Cx F) : (z * Cx.conj z).re = Cx.normSq z := by
  simp [Cx.conj, Cx.normSq]; grind

theorem gsum_eq_fsum (z : Cx F) : ∀ n, Cx.gsum z n = fsum (fun t => z ^ t) n
  | 0 => by apply CxR.ext <;> simp [Cx.gsum, Cx.zero, fsum]
  | n + 1 => by
    show Cx.add (Cx.gsum z n) (Cx.pow z n) = fsum (fun t => z ^ t) n + z ^ n
    rw [gsum_eq_fsum z n]; rfl

variable (T : TrigModel F) {r : Nat}

theorem conj_omega (hr0 : 0 < r) : Cx.conj (T.omega r) = T.omega r ^ (r - 1) := by
  have h1 : T.omega r * T.omega r ^ (r - 1) = 1 := by
    have e := pow_add' (T.omega r) 1 (r - 1)
    rw [show 1 + (r - 1) = r by omega] at e
    have e2 : T.omega r ^ r = 1 := by
      have := T.omega_pow_self hr0
      apply CxR.ext
      · have := congrArg Cx.re this; simp only [Cx.one] at this; simp; exact this
      · have := congrArg Cx.im this; simp only [Cx.one] at this; simp; exact this
    rw [Semiring.pow_one] at e
    rw [e, e2]
  have h2 : T.omega r * Cx.conj (T.omega r) = 1 := by
    have hm := Cx.mul_conj (T.omega r)
    have hn : Cx.normSq (T.omega r) = 1 := by
      have := T.pythag (1 / (r : Rat)); simp only [Cx.normSq, TrigModel.omega, TrigModel.expT]
      exact this
    apply CxR.ext
    · have := congrArg Cx.re hm; simp only at this; simp; rw [← hn]; exact this
    · have := congrArg Cx.im hm; simp only at this; simp; exact this
  grind

theorem orth_term (hr0 : 0 < r) (s j j' : Nat) (hj : j < r) (hj' : j' < r) :
    T.omega r ^ (s * j) * Cx.conj (T.omega r ^ (s * j')) =
      (T.omega r ^ ((j + r - j') % r)) ^ s := by
  rw [conj_pow, conj_omega T hr0, pow_mul', pow_add', pow_mul']
  apply omega_pow_eq T hr0
  rw [Nat.mod_mul_mod]
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
  obtain ⟨e, rfl⟩ : ∃ e, q = j' + e := ⟨q - j', by omega⟩
  have h1 : (s * j + (j' + e + 1 - 1) * (s * j') + (j' + e + 1) * s) % (j' + e + 1) =
      (s * j + (j' + e + 1 - 1) * (s * j')) % (j' + e + 1) := Nat.add_mul_mod_self_left _ _ _
  have h2 : ((j + (j' + e + 1) - j') * s + (j' + e + 1) * (s * j')) % (j' + e + 1) =
      ((j + (j' + e + 1) - j') * s) % (j' + e + 1) := Nat.add_mul_mod_self_left _ _ _
  rw [← h1, ← h2]
  congr 1
  rw [show j' + e + 1 - 1 = j' + e by omega, show j + (j' + e + 1) - j' = j + e + 1 by omega]
  grind

theorem orth_sum (hr0 : 0 < r) {j j' : Nat} (hj : j < r) (hj' : j' < r) :
    fsum (fun s => (T.omega r ^ ((j + r - j') % r)) ^ s) r = if j = j' then (r : Cx F) else 0 := by
  rw [← gsum_eq_fsum]
  have := T.omega_orthogonality hr0 hj hj'
  show Cx.gsum (Cx.pow (T.omega r) ((j + r - j') % r)) r = _
  rw [this]
  by_cases h : j = j'
  · simp only [h, ↓reduceIte]; rfl
  · simp only [h, ↓reduceIte]; apply CxR.ext <;> simp [Cx.zero]

theorem parseval_cx (hr0 : 0 < r) (a : Nat → Cx F) :
    fsum (fun s => fsum (fun j => a j * T.omega r ^ (s * j)) r *
      Cx.conj (fsum (fun j => a j * T.omega r ^ (s * j)) r)) r =
      (r : Cx F) * fsum (fun j => a j * Cx.conj (a j)) r := by
  have step1 : ∀ s, fsum (fun j => a j * T.omega r ^ (s * j)) r *
      Cx.conj (fsum (fun j => a j * T.omega r ^ (s * j)) r) =
      fsum (fun j => fsum (fun j' => (a j * Cx.conj (a j')) *
        (T.omega r ^ ((j + r - j') % r)) ^ s) r) r := by
    intro s
    rw [conj_fsum, fsum_mul_fsum]
    apply fsum_congr; intro j hj
    apply fsum_congr; intro j' hj'
    rw [conj_mul, ← orth_term T hr0 s j j' hj hj']
    grind
  rw [fsum_congr (fun s _ => step1 s)]
  rw [fsum_swap]
  rw [fsum_congr (g := fun j => fsum (fun j' => (a j * Cx.conj (a j')) *
      fsum (fun s => (T.omega r ^ ((j + r - j') % r)) ^ s) r) r) (fun j _ => by
    show fsum (fun s => fsum (fun j' => _) r) r = _
    rw [fsum_swap]
    apply fsum_congr; intro j' _
    rw [fsum_mul_left])]
  rw [← fsum_mul_left]
  apply fsum_congr; intro j hj
  rw [fsum_congr (g := fun j' => if j' = j then (a j * Cx.conj (a j')) * (r : Cx F) else 0)
    (fun j' hj' => by
      rw [orth_sum T hr0 hj hj']
      by_cases h : j = j'
      · subst h; simp only [↓reduceIte]
      · have h' : j' ≠ j := fun e => h e.symm
        simp only [h, h', ↓reduceIte]; grind)]
  rw [fsum_ite (fun j' => (a j * Cx.conj (a j')) * (r : Cx F)) hj]
  grind

theorem parseval (hr0 : 0 < r) (a : Nat → Cx F) :
    fsum (fun s => Cx.normSq (fsum (fun j => a j * T.omega r ^ (s * j)) r)) r =
      (r : F) * fsum (fun j => Cx.normSq (a j)) r := by
  have h := congrArg Cx.re (parseval_cx T hr0 a)
  rw [re_fsum] at h
  simp only [mul_conj_re] at h
  rw [h, CxR.mul_re, CxR.natCast_re, CxR.natCast_im, re_fsum]
  have : fsum (fun j => (a j * Cx.conj (a j)).re) r = fsum (fun j => Cx.normSq (a j)) r :=
    fsum_congr (fun j _ => mul_conj_re _)
  rw [this]; grind

end Parseval

/-! ### Support on the orbit, and the joint law -/

section Final

variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F]
  [OrderedRing F]

attribute [local instance] Semiring.natCast Ring.intCast

variable {m : Nat} (πinv : Bits m → Bits m) (x₁ : Bits m)

theorem repeat_add (b : Nat) : ∀ a, Nat.repeat πinv (a + b) x₁ =
    Nat.repeat πinv a (Nat.repeat πinv b x₁)
  | 0 => by rw [Nat.zero_add]; rfl
  | a + 1 => by
    rw [Nat.add_right_comm]
    show πinv (Nat.repeat πinv (a + b) x₁) = πinv (Nat.repeat πinv a (Nat.repeat πinv b x₁))
    rw [repeat_add b a]

theorem repeat_inj (hinj : ∀ x y, πinv x = πinv y → x = y) : ∀ (a : Nat) (x y : Bits m),
    Nat.repeat πinv a x = Nat.repeat πinv a y → x = y
  | 0, _, _, h => h
  | a + 1, x, y, h => repeat_inj hinj a x y (hinj _ _ h)

theorem orb_inj {r : Nat} (hinj : ∀ x y, πinv x = πinv y → x = y)
    (hord : ∀ k, 0 < k → k < r → Nat.repeat πinv k x₁ ≠ x₁) :
    ∀ {i j : Nat}, i < r → j < r → orb πinv x₁ i = orb πinv x₁ j → i = j := by
  have key : ∀ {i j : Nat}, i < j → j < r → orb πinv x₁ i = orb πinv x₁ j → False := by
    intro i j hij hj h
    have e : orb πinv x₁ j = Nat.repeat πinv i (Nat.repeat πinv (j - i) x₁) := by
      unfold orb; rw [← repeat_add]; congr 1; omega
    rw [e] at h
    exact hord (j - i) (by omega) (by omega)
      (repeat_inj πinv hinj i _ _ h).symm
  intro i j hi hj h
  rcases Nat.lt_trichotomy i j with hlt | heq | hgt
  · exact (key hlt hj h).elim
  · exact heq
  · exact (key hgt hi h.symm).elim

/-- `g` vanishes off the orbit `{p_j : j < r}`. -/
def OnOrbit (r : Nat) (g : CState m) : Prop :=
  ∀ x, (∀ j, j < r → x ≠ orb πinv x₁ j) → g.re x = 0 ∧ g.im x = 0

theorem orbit_back {r : Nat} (hinj : ∀ x y, πinv x = πinv y → x = y) (hr0 : 0 < r)
    (hper : Nat.repeat πinv r x₁ = x₁) {x : Bits m} {j : Nat} (hj : j < r)
    (h : πinv x = orb πinv x₁ j) : ∃ j', j' < r ∧ x = orb πinv x₁ j' := by
  rcases j with _ | j
  · obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
    refine ⟨q, by omega, hinj _ _ ?_⟩
    rw [h]; show x₁ = Nat.repeat πinv (q + 1) x₁; exact hper.symm
  · exact ⟨j, by omega, hinj _ _ h⟩

theorem onOrbit_applyU {r : Nat} (hinj : ∀ x y, πinv x = πinv y → x = y) (hr0 : 0 < r)
    (hper : Nat.repeat πinv r x₁ = x₁) {g : CState m} (hg : OnOrbit πinv x₁ r g) :
    OnOrbit πinv x₁ r (applyU πinv g) := by
  intro x hx
  apply hg (πinv x)
  intro j hj heq
  obtain ⟨j', hj', e⟩ := orbit_back πinv x₁ hinj hr0 hper hj heq
  exact hx j' hj' e

theorem onOrbit_applyUPow {r : Nat} (hinj : ∀ x y, πinv x = πinv y → x = y) (hr0 : 0 < r)
    (hper : Nat.repeat πinv r x₁ = x₁) : ∀ (k : Nat) {g : CState m}, OnOrbit πinv x₁ r g →
    OnOrbit πinv x₁ r (applyUPow πinv k g)
  | 0, _, hg => hg
  | k + 1, _, hg => onOrbit_applyU πinv x₁ hinj hr0 hper (onOrbit_applyUPow hinj hr0 hper k hg)

theorem onOrbit_testStep {r : Nat} (hinj : ∀ x y, πinv x = πinv y → x = y) (hr0 : 0 < r)
    (hper : Nat.repeat πinv r x₁ = x₁) (k : Nat) (isSin o : Bool) {f : CState m}
    (hf : OnOrbit πinv x₁ r f) : OnOrbit πinv x₁ r (testStep πinv k isSin o f) := by
  have hg := onOrbit_applyUPow πinv x₁ hinj hr0 hper k hf
  intro x hx
  obtain ⟨h1, h2⟩ := hf x hx
  obtain ⟨h3, h4⟩ := hg x hx
  cases isSin <;> cases o <;>
    simp [testStep, addC, subC, smul2, mulNegIC, CState.mulNegI, h1, h2, h3, h4]

theorem onOrbit_branch {r : Nat} (hinj : ∀ x y, πinv x = πinv y → x = y) (hr0 : 0 < r)
    (hper : Nat.repeat πinv r x₁ = x₁) : ∀ (ts : List (Nat × Bool)) (os : List Bool)
    {f : CState m}, OnOrbit πinv x₁ r f → OnOrbit πinv x₁ r (branchState πinv ts os f)
  | [], os, f, hf => by cases os <;> exact hf
  | (k, isSin) :: ts, [], f, hf => hf
  | (k, isSin) :: ts, o :: os, f, hf =>
    onOrbit_branch hinj hr0 hper ts os (onOrbit_testStep πinv x₁ hinj hr0 hper k isSin o hf)

theorem onOrbit_basis {r : Nat} (hr0 : 0 < r) : OnOrbit πinv x₁ r (CState.basis x₁) := by
  intro x hx
  have : x ≠ x₁ := hx 0 hr0
  simp [CState.basis, basisState, this]

theorem cast_nsum (v : Nat → Nat) : ∀ n, ((nsum v n : Nat) : F) = fsum (fun j => (v j : F)) n
  | 0 => Semiring.natCast_zero
  | n + 1 => by simp only [nsum, fsum]; rw [Semiring.natCast_add, cast_nsum v n]

theorem cast_cNormSq (a b : Int) : ((cNormSq a b : Nat) : F) = Cx.normSq (⟨(a : F), (b : F)⟩ : Cx F) := by
  have h : ∀ c : Int, ((c.natAbs ^ 2 : Nat) : F) = (c : F) ^ 2 := by
    intro c
    rw [← Ring.intCast_natCast, Int.natCast_pow, Int.natAbs_pow_two, Ring.intCast_pow]
  unfold cNormSq Cx.normSq
  rw [Semiring.natCast_add, h, h]

theorem norm_on_orbit {r : Nat} (hinj : ∀ x y, πinv x = πinv y → x = y)
    (hord : ∀ k, 0 < k → k < r → Nat.repeat πinv k x₁ ≠ x₁) (g : CState m)
    (hg : OnOrbit πinv x₁ r g) :
    (cNormSqState g : F) = fsum (fun j => Cx.normSq (coef πinv x₁ g j : Cx F)) r := by
  let v : Nat → Nat := fun j => cNormSq (g.re (orb πinv x₁ j)) (g.im (orb πinv x₁ j))
  have hpt : ∀ x, cNormSq (g.re x) (g.im x) =
      nsum (fun j => if x = orb πinv x₁ j then v j else 0) r := by
    intro x
    by_cases hx : ∃ j0, j0 < r ∧ x = orb πinv x₁ j0
    · obtain ⟨j0, hj0, rfl⟩ := hx
      rw [nsum_single hj0]
      · simp only [↓reduceIte, v]
      · intro j hj hne
        have : orb πinv x₁ j0 ≠ orb πinv x₁ j := fun e =>
          hne (orb_inj πinv x₁ hinj hord hj hj0 e.symm)
        simp only [this, ↓reduceIte]
    · have hx' : ∀ j, j < r → x ≠ orb πinv x₁ j := fun j hj e => hx ⟨j, hj, e⟩
      obtain ⟨h1, h2⟩ := hg x hx'
      rw [h1, h2, nsum_congr (g := fun _ => 0) (fun j hj => by simp only [hx' j hj, ↓reduceIte]),
        nsum_zero]
      rfl
  have hN : cNormSqState g = nsum v r := by
    unfold cNormSqState
    rw [sumOver_congr hpt]
    rw [sumOver_nsum (fun j x => if x = orb πinv x₁ j then v j else 0) r]
    apply nsum_congr; intro j _
    exact sumOver_ite_eq _ _
  rw [hN, cast_nsum]
  apply fsum_congr; intro j _
  exact cast_cNormSq _ _

theorem four_basis (T : TrigModel F) {r : Nat} (hr0 : 0 < r)
    (hord : ∀ k, 0 < k → k < r → Nat.repeat πinv k x₁ ≠ x₁) (s : Nat) :
    four T r πinv x₁ (CState.basis x₁) s = 1 := by
  unfold four
  rw [fsum_congr (g := fun j => if j = 0 then (1 : Cx F) else 0) (fun j hj => by
    by_cases h : j = 0
    · subst h
      simp only [↓reduceIte]
      have i0 : ((0 : Int) : F) = 0 := Ring.intCast_zero
      have i1 : ((1 : Int) : F) = 1 := Ring.intCast_one
      have : (coef πinv x₁ (CState.basis x₁) 0 : Cx F) = 1 := by
        have hz : Nat.repeat πinv 0 x₁ = x₁ := rfl
        apply CxR.ext <;> simp [coef, orb, CState.basis, basisState, i0, i1, hz]
      rw [this, Nat.mul_zero, Semiring.pow_zero]; grind
    · have hne : orb πinv x₁ j ≠ x₁ := hord j (by omega) hj
      have i0 : ((0 : Int) : F) = 0 := Ring.intCast_zero
      have : (coef πinv x₁ (CState.basis x₁) j : Cx F) = 0 := by
        apply CxR.ext <;> simp [coef, CState.basis, basisState, hne, i0]
      simp only [h, ↓reduceIte, this]; grind)]
  exact fsum_ite (fun _ => (1 : Cx F)) hr0

/-- `KitaevJointLawOpen` (CLOSED): the eigenbasis joint law, in every ordered field with a
    `TrigModel`. -/
theorem kitaev_joint_law : KitaevJointLawOpen F := by
  intro T m πinv x₁ r hinj hr0 hord hper ts os _hl
  dsimp only
  have hb := onOrbit_branch πinv x₁ hinj hr0 hper ts os (onOrbit_basis πinv x₁ hr0)
  have hN := norm_on_orbit (F := F) πinv x₁ hinj hord _ hb
  have hP := parseval T hr0 (coef πinv x₁ (branchState πinv ts os (CState.basis x₁)))
  have hF : ∀ s, Cx.normSq (fsum (fun j => coef πinv x₁ (branchState πinv ts os (CState.basis x₁)) j *
      T.omega r ^ (s * j)) r) = hfac ts os * bernProd T r (s * (r - 1)) ts os := by
    intro s
    show Cx.normSq (four T r πinv x₁ (branchState πinv ts os (CState.basis x₁)) s) = _
    rw [four_branch πinv x₁ T hr0 hper, four_basis πinv x₁ T hr0 hord]
    have := Cx.normSq_mul (cprod T r s ts os) 1
    rw [show Cx.mul (cprod T r s ts os) 1 = cprod T r s ts os * 1 from rfl] at this
    have h1 : Cx.normSq (1 : Cx F) = 1 := by simp [Cx.normSq]; grind
    rw [this, h1, normSq_cprod]; grind
  rw [fsum_congr (fun s _ => hF s), fsum_mul_left, sum_bern_reflect T hr0] at hP
  have hh : (branchState πinv ts os (CState.basis x₁)).hadamards = hcount ts os := by
    rw [branchState_hadamards]; show 0 + hcount ts os = _; omega
  have hH := two_pow_hcount (F := F) ts os
  rw [hh, foldl_range_eq, hH]
  have hHpos : (0 : F) < hfac ts os := by
    rw [← hH]
    have : 0 < 2 ^ hcount ts os := Nat.two_pow_pos _
    obtain ⟨k, hk⟩ : ∃ k, 2 ^ hcount ts os = k + 1 := ⟨2 ^ hcount ts os - 1, by omega⟩
    rw [hk, Semiring.natCast_succ]
    have := OrderedRing.natCast_nonneg (R := F) (a := k)
    have := OrderedRing.zero_lt_one (R := F)
    grind
  have hrpos : (0 : F) < (r : F) := by
    obtain ⟨k, hk⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    rw [hk, Semiring.natCast_succ]
    have := OrderedRing.natCast_nonneg (R := F) (a := k)
    have := OrderedRing.zero_lt_one (R := F)
    grind
  rw [hN]
  generalize fsum (fun j => Cx.normSq (coef πinv x₁ (branchState πinv ts os (CState.basis x₁)) j : Cx F)) r = A at hP ⊢
  generalize fsum (fun s => bernProd T r s ts os) r = B at hP ⊢
  generalize (hfac ts os : F) = H at hP hHpos ⊢
  generalize (r : F) = R at hP hrpos ⊢
  have hR : R ≠ 0 := by grind
  have hH0 : H ≠ 0 := by grind
  have e1 : R * R⁻¹ = 1 := Field.mul_inv_cancel hR
  have e2 : H * H⁻¹ = 1 := Field.mul_inv_cancel hH0
  rw [Field.div_eq_mul_inv (α := F), Field.div_eq_mul_inv (α := F)]
  have : A = R⁻¹ * (H * B) := by rw [hP]; grind
  rw [this]; grind

end Final

end Kitaev
end PvsBQP
