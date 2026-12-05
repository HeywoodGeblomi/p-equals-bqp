import ShorNumberTheory

/-!
# Stage 2: splitting for Shor's algorithm

Classical number theory behind "a random base splits `N`", core Lean only.

1. CRT for coprime moduli (existence via `egcdAux` Bézout, uniqueness, units correspond).
2. Multiplicative order: existence for `gcd(a, N) = 1` (pigeonhole), `ord` computed by
   bounded search, minimality, and `a^k ≡ 1 ↔ ord ∣ k`.
3. Odd prime powers: `z² ≡ 1 (mod p^e) → z ≡ ±1 (mod p^e)`.
4. Good bases: a good base yields a nontrivial divisor (via `shor_split_of_even_order`);
   the 2-adic ingredient of the density argument (`bad_base_orders`).
5. Density bound: see `ShorDensity.lean` (ψ / Miller–Rabin route). `failure_in_H` and
   `ord_eq_lcm` are proved; the final coset-injection `|H| ≤ |G|/2` is still open.
5. Perfect-power detection (decidable, with correctness) and the even case.
-/

namespace PvsBQP

/-! ## 0. Modular helpers -/

theorem mod_eq_of_dvd_sub {N x y : Nat} (hyx : y ≤ x) (h : N ∣ x - y) : x % N = y % N := by
  obtain ⟨k, hk⟩ := h
  have : x = y + N * k := by omega
  rw [this, Nat.add_mul_mod_self_left]

theorem dvd_sub_of_mod_eq {N x y : Nat} (h : x % N = y % N) : N ∣ x - y :=
  Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq h)

/-- Cancel a unit factor in a congruence. -/
theorem mod_cancel_left {N c x y : Nat} (hc : Nat.Coprime c N) (h : c * x % N = c * y % N) :
    x % N = y % N := by
  have hNc : Nat.Coprime N c := hc.symm
  rcases Nat.le_total y x with hyx | hxy
  · apply mod_eq_of_dvd_sub hyx
    have hd : N ∣ c * x - c * y := dvd_sub_of_mod_eq h
    rw [← Nat.mul_sub] at hd
    exact hNc.dvd_of_dvd_mul_left hd
  · have hd : N ∣ c * y - c * x := dvd_sub_of_mod_eq h.symm
    rw [← Nat.mul_sub] at hd
    exact (mod_eq_of_dvd_sub hxy (hNc.dvd_of_dvd_mul_left hd)).symm

/-- If `q ∣ x + 1` then `x ≡ -1 (mod q)`. -/
theorem mod_eq_pred_of_dvd_succ {q x : Nat} (hq : 1 ≤ q) (h : q ∣ x + 1) : x % q = q - 1 := by
  obtain ⟨k, hk⟩ := h
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0, Nat.mul_zero] at hk; omega
    · exact h0
  have hx : x = (q - 1) + q * (k - 1) := by
    rw [Nat.mul_sub_one]
    have : q ≤ q * k := Nat.le_mul_of_pos_right q hk1
    omega
  rw [hx, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-! ## 1. Chinese remainder theorem -/

theorem bezout_of_coprime {m n : Nat} (h : Nat.Coprime m n) :
    ∃ x y : Int, x * (m : Int) + y * (n : Int) = 1 := by
  have hs := egcdAux_spec m n
  dsimp only at hs
  obtain ⟨h1, h2, h3⟩ := hs
  have hd : (egcdAux m n).1 ∣ Nat.gcd m n := Nat.dvd_gcd h1 h2
  rw [h.gcd_eq_one] at hd
  have h1' : (egcdAux m n).1 = 1 := Nat.dvd_one.mp hd
  refine ⟨(egcdAux m n).2.1, (egcdAux m n).2.2, ?_⟩
  rw [← h3, h1']
  rfl

/-- CRT existence: for coprime `m, n > 0` every residue pair is hit below `m * n`. -/
theorem crt_exists {m n : Nat} (hm : 0 < m) (hn : 0 < n) (h : Nat.Coprime m n) (a b : Nat) :
    ∃ x, x < m * n ∧ x % m = a % m ∧ x % n = b % n := by
  obtain ⟨u, v, huv⟩ := bezout_of_coprime h
  let z : Int := (a : Int) * v * n + (b : Int) * u * m
  have hzm : z % (m : Int) = (a : Int) % m := by
    have hz : z = a + m * (b * u - a * u) := by simp only [z]; grind
    rw [hz, Int.add_mul_emod_self_left]
  have hzn : z % (n : Int) = (b : Int) % n := by
    have hz : z = b + n * (a * v - b * v) := by simp only [z]; grind
    rw [hz, Int.add_mul_emod_self_left]
  have hmn : (0 : Int) < ((m * n : Nat) : Int) := by
    have : 0 < m * n := Nat.mul_pos hm hn
    omega
  have hnn : 0 ≤ z % ((m * n : Nat) : Int) := Int.emod_nonneg _ (by omega)
  have hlt : z % ((m * n : Nat) : Int) < ((m * n : Nat) : Int) := Int.emod_lt_of_pos _ hmn
  refine ⟨(z % ((m * n : Nat) : Int)).toNat, ?_, ?_, ?_⟩
  · have := Int.toNat_of_nonneg hnn
    omega
  · have e1 := Int.toNat_of_nonneg hnn
    apply Int.ofNat.inj
    show (((z % ((m * n : Nat) : Int)).toNat % m : Nat) : Int) = ((a % m : Nat) : Int)
    rw [Int.natCast_emod, Int.natCast_emod, e1,
      Int.emod_emod_of_dvd _ (by rw [Int.natCast_mul]; exact Int.dvd_mul_right _ _), hzm]
  · have e1 := Int.toNat_of_nonneg hnn
    apply Int.ofNat.inj
    show (((z % ((m * n : Nat) : Int)).toNat % n : Nat) : Int) = ((b % n : Nat) : Int)
    rw [Int.natCast_emod, Int.natCast_emod, e1,
      Int.emod_emod_of_dvd _ (by rw [Int.natCast_mul]; exact Int.dvd_mul_left _ _), hzn]

/-- CRT uniqueness below `m * n`. -/
theorem crt_unique {m n x y : Nat} (h : Nat.Coprime m n) (hx : x < m * n) (hy : y < m * n)
    (h1 : x % m = y % m) (h2 : x % n = y % n) : x = y := by
  rcases Nat.le_total y x with hyx | hxy
  · have hd : m * n ∣ x - y :=
      h.mul_dvd_of_dvd_of_dvd (dvd_sub_of_mod_eq h1) (dvd_sub_of_mod_eq h2)
    have := Nat.eq_zero_of_dvd_of_lt hd (by omega)
    omega
  · have hd : m * n ∣ y - x :=
      h.mul_dvd_of_dvd_of_dvd (dvd_sub_of_mod_eq h1.symm) (dvd_sub_of_mod_eq h2.symm)
    have := Nat.eq_zero_of_dvd_of_lt hd (by omega)
    omega

theorem coprime_mod_iff (x m : Nat) : Nat.Coprime (x % m) m ↔ Nat.Coprime x m := by
  simp only [Nat.coprime_iff_gcd_eq_one]
  rw [← Nat.gcd_rec, Nat.gcd_comm]

/-- CRT on units: `x` is a unit mod `m * n` iff its residues are units mod `m` and mod `n`. -/
theorem crt_coprime_iff {m n : Nat} (x : Nat) :
    Nat.Coprime x (m * n) ↔ Nat.Coprime (x % m) m ∧ Nat.Coprime (x % n) n := by
  rw [Nat.coprime_mul_iff_right, coprime_mod_iff, coprime_mod_iff]

/-- The CRT bijection `Z/mn → Z/m × Z/n`, restricted to units: injective on `[0, mn)`,
    and every pair of units `(a, b)` has a (unique) preimage, which is itself a unit. -/
theorem crt_units_bijection {m n : Nat} (hm : 0 < m) (hn : 0 < n) (h : Nat.Coprime m n) :
    (∀ x y, x < m * n → y < m * n → x % m = y % m → x % n = y % n → x = y) ∧
    (∀ a b, a < m → b < n → Nat.Coprime a m → Nat.Coprime b n →
      ∃ x, x < m * n ∧ x % m = a ∧ x % n = b ∧ Nat.Coprime x (m * n)) ∧
    (∀ x, Nat.Coprime x (m * n) → Nat.Coprime (x % m) m ∧ Nat.Coprime (x % n) n) := by
  refine ⟨fun x y hx hy h1 h2 => crt_unique h hx hy h1 h2, ?_, fun x hx => (crt_coprime_iff x).mp hx⟩
  intro a b ha hb hua hub
  obtain ⟨x, hx, h1, h2⟩ := crt_exists hm hn h a b
  rw [Nat.mod_eq_of_lt ha] at h1
  rw [Nat.mod_eq_of_lt hb] at h2
  refine ⟨x, hx, h1, h2, (crt_coprime_iff x).mpr ⟨?_, ?_⟩⟩
  · rw [h1]; exact hua
  · rw [h2]; exact hub

/-! ## 2. Multiplicative order -/

/-- Pigeonhole: `N + 1` values below `N` contain a repeat. -/
theorem pigeonhole (N : Nat) : ∀ f : Nat → Nat, (∀ i, i ≤ N → f i < N) →
    ∃ i j, i < j ∧ j ≤ N ∧ f i = f j := by
  induction N with
  | zero => intro f hf; exact absurd (hf 0 (Nat.le_refl 0)) (Nat.not_lt_zero _)
  | succ N ih =>
    intro f hf
    by_cases hex : ∃ i, i ≤ N ∧ f i = f (N + 1)
    · obtain ⟨i, hi, he⟩ := hex
      exact ⟨i, N + 1, by omega, Nat.le_refl _, he⟩
    · have hne : ∀ i, i ≤ N → f i ≠ f (N + 1) := fun i hi he => hex ⟨i, hi, he⟩
      let g : Nat → Nat := fun i => if f i = N then f (N + 1) else f i
      have hg : ∀ i, i ≤ N → g i < N := by
        intro i hi
        simp only [g]
        split
        · rename_i hfi
          have h1 := hf (N + 1) (Nat.le_refl _)
          have h2 := hne i hi
          omega
        · rename_i hfi
          have := hf i (by omega)
          omega
      obtain ⟨i, j, hij, hj, he⟩ := ih g hg
      simp only [g] at he
      by_cases hfi : f i = N <;> by_cases hfj : f j = N <;> simp only [hfi, hfj, ite_true, ite_false] at he
      · exact ⟨i, j, hij, by omega, by rw [hfi, hfj]⟩
      · exact absurd he.symm (hne j (by omega))
      · exact absurd he (hne i (by omega))
      · exact ⟨i, j, hij, by omega, he⟩

/-- Existence of an exponent `1 ≤ k ≤ N` with `a^k ≡ 1 (mod N)` for a unit `a`. -/
theorem pow_order_exists {a N : Nat} (hN : 2 ≤ N) (h : Nat.Coprime a N) :
    ∃ k, 1 ≤ k ∧ k ≤ N ∧ a ^ k % N = 1 := by
  obtain ⟨i, j, hij, hj, he⟩ :=
    pigeonhole N (fun i => a ^ i % N) (fun i _ => Nat.mod_lt _ (by omega))
  refine ⟨j - i, by omega, by omega, ?_⟩
  have hsplit : a ^ j = a ^ i * a ^ (j - i) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hc : Nat.Coprime (a ^ i) N := Nat.Coprime.pow_left i h
  have : a ^ i * a ^ (j - i) % N = a ^ i * 1 % N := by
    rw [← hsplit, Nat.mul_one]; exact he.symm
  have := mod_cancel_left hc this
  rw [this, Nat.mod_eq_of_lt (by omega)]

/-- First index `≥ k` (within `fuel` steps) where `p` holds. -/
def firstHit (p : Nat → Bool) : Nat → Nat → Nat
  | 0, k => k
  | fuel + 1, k => if p k then k else firstHit p fuel (k + 1)

theorem firstHit_spec (p : Nat → Bool) : ∀ (fuel k j : Nat), k ≤ j → j < k + fuel → p j = true →
    p (firstHit p fuel k) = true ∧ k ≤ firstHit p fuel k ∧ firstHit p fuel k ≤ j ∧
      ∀ i, k ≤ i → i < firstHit p fuel k → p i = false := by
  intro fuel
  induction fuel with
  | zero => intro k j h1 h2 _; omega
  | succ fuel ih =>
    intro k j hkj hj hpj
    simp only [firstHit]
    by_cases hk : p k = true
    · rw [ite_eq_left hk]
      exact ⟨hk, Nat.le_refl _, hkj, fun i h1 h2 => absurd h2 (by omega)⟩
    · have hkf : p k = false := by simpa using hk
      rw [ite_eq_right hk]
      have hkj' : k + 1 ≤ j := by
        rcases Nat.lt_or_eq_of_le hkj with h | h
        · exact h
        · subst h; exact absurd hpj hk
      obtain ⟨r1, r2, r3, r4⟩ := ih (k + 1) j hkj' (by omega) hpj
      refine ⟨r1, by omega, r3, fun i hi1 hi2 => ?_⟩
      rcases Nat.lt_or_eq_of_le hi1 with h | h
      · exact r4 i h hi2
      · subst h; exact hkf

/-- Multiplicative order of `a` mod `N` (meaningful for `gcd(a, N) = 1`, `N ≥ 2`). -/
def ord (a N : Nat) : Nat := firstHit (fun k => a ^ k % N == 1) N 1

theorem ord_spec {a N : Nat} (hN : 2 ≤ N) (h : Nat.Coprime a N) :
    1 ≤ ord a N ∧ ord a N ≤ N ∧ a ^ ord a N % N = 1 ∧
      ∀ i, 1 ≤ i → i < ord a N → a ^ i % N ≠ 1 := by
  obtain ⟨k, hk1, hkN, hk⟩ := pow_order_exists hN h
  unfold ord
  obtain ⟨r1, r2, r3, r4⟩ :=
    firstHit_spec (fun k => a ^ k % N == 1) N 1 k hk1 (by omega) (by simp [hk])
  refine ⟨r2, by omega, by simpa using r1, fun i hi1 hi2 => ?_⟩
  have := r4 i hi1 hi2
  simpa using this

theorem pow_mul_add_mod {a N r q s : Nat} (hN : 2 ≤ N) (h : a ^ r % N = 1) :
    a ^ (r * q + s) % N = a ^ s % N := by
  have h1 : (a ^ r) ^ q % N = 1 := by
    rw [Nat.pow_mod, h, Nat.one_pow, Nat.mod_eq_of_lt (by omega)]
  rw [Nat.pow_add, Nat.pow_mul, Nat.mul_mod, h1, Nat.one_mul, Nat.mod_mod]

/-- `a^k ≡ 1 (mod N)` iff `ord a N ∣ k`. -/
theorem pow_mod_eq_one_iff_ord_dvd {a N : Nat} (hN : 2 ≤ N) (h : Nat.Coprime a N) (k : Nat) :
    a ^ k % N = 1 ↔ ord a N ∣ k := by
  obtain ⟨o1, _, o3, o4⟩ := ord_spec hN h
  constructor
  · intro hk
    have hdec := Nat.div_add_mod k (ord a N)
    have hs : a ^ (k % ord a N) % N = 1 := by
      rw [← pow_mul_add_mod (q := k / ord a N) hN o3, hdec]; exact hk
    apply Nat.dvd_of_mod_eq_zero
    apply Classical.byContradiction
    intro hne
    exact o4 (k % ord a N) (by omega) (Nat.mod_lt _ (by omega)) hs
  · rintro ⟨q, rfl⟩
    have := pow_mul_add_mod (q := q) (s := 0) hN o3
    simpa [Nat.mod_eq_of_lt (show 1 < N by omega)] using this

/-! ## 3. Square roots of 1 modulo an odd prime power -/

theorem coprime_of_prime_not_dvd {p x : Nat} (hp : IsPrime p) (h : ¬ p ∣ x) : Nat.Coprime p x := by
  rcases hp.2 (Nat.gcd p x) (Nat.gcd_dvd_left p x) with h1 | h1
  · exact h1
  · have hx := Nat.gcd_dvd_right p x
    rw [h1] at hx
    exact absurd hx h

/-- If `p` is an odd prime, `e ≥ 1` and `z² ≡ 1 (mod p^e)`, then `z ≡ ±1 (mod p^e)`. -/
theorem sq_eq_one_mod_prime_pow {p e z : Nat} (hp : IsPrime p) (hodd : p % 2 = 1) (he : 1 ≤ e)
    (hz : z * z % p ^ e = 1) : z % p ^ e = 1 ∨ z % p ^ e = p ^ e - 1 := by
  have hp3 : 3 ≤ p := by have := hp.1; omega
  have hq : p ≤ p ^ e := by
    have := Nat.pow_le_pow_right (n := p) (by omega) he
    simpa using this
  have hz1 : 1 ≤ z := by
    rcases Nat.eq_zero_or_pos z with h0 | h0
    · rw [h0] at hz; simp at hz
    · exact h0
  have hdiv : p ^ e ∣ (z - 1) * (z + 1) := by
    have hsq : (z - 1) * (z + 1) = z * z - 1 := by
      obtain ⟨y, rfl⟩ : ∃ y, z = y + 1 := ⟨z - 1, by omega⟩
      simp only [Nat.add_sub_cancel]; grind
    rw [hsq]
    apply dvd_sub_of_mod_eq
    rw [hz, Nat.mod_eq_of_lt (by omega)]
  by_cases hpm : p ∣ z - 1
  · have hpp : ¬ p ∣ z + 1 := by
      intro hpp
      have h2 : p ∣ (z + 1) - (z - 1) := Nat.dvd_sub hpp hpm
      have : (z + 1) - (z - 1) = 2 := by omega
      rw [this] at h2
      have := Nat.le_of_dvd (by omega) h2
      omega
    have hc : Nat.Coprime (p ^ e) (z + 1) := Nat.Coprime.pow_left e (coprime_of_prime_not_dvd hp hpp)
    have : p ^ e ∣ z - 1 := hc.dvd_of_dvd_mul_right hdiv
    left
    rw [mod_eq_of_dvd_sub hz1 this, Nat.mod_eq_of_lt (by omega)]
  · have hc : Nat.Coprime (p ^ e) (z - 1) := Nat.Coprime.pow_left e (coprime_of_prime_not_dvd hp hpm)
    have : p ^ e ∣ z + 1 := hc.dvd_of_dvd_mul_left hdiv
    right
    exact mod_eq_pred_of_dvd_succ (by omega) this

/-! ## 4. Good bases -/

/-- `a` is a good base for `N`: a unit of even order `r` with `a^(r/2) ≢ -1 (mod N)`. -/
def IsGoodBase (N a : Nat) : Prop :=
  Nat.Coprime a N ∧ ord a N % 2 = 0 ∧ a ^ (ord a N / 2) % N ≠ N - 1

def isGoodBaseB (N a : Nat) : Bool :=
  Nat.gcd a N == 1 && ord a N % 2 == 0 && a ^ (ord a N / 2) % N != N - 1

theorem isGoodBaseB_iff (N a : Nat) : isGoodBaseB N a = true ↔ IsGoodBase N a := by
  simp [isGoodBaseB, IsGoodBase, Nat.coprime_iff_gcd_eq_one, and_assoc]

/-- A good base gives a nontrivial divisor `gcd(a^(r/2) - 1, N)` of `N`. -/
theorem good_base_splits {N a : Nat} (hN : 2 ≤ N) (hg : IsGoodBase N a) :
    let g := Nat.gcd (a ^ (ord a N / 2) - 1) N
    2 ≤ g ∧ g < N ∧ g ∣ N := by
  obtain ⟨hc, hev, hneg⟩ := hg
  obtain ⟨o1, _, o3, o4⟩ := ord_spec hN hc
  have h2m : 2 * (ord a N / 2) = ord a N := by omega
  have hOrder : a ^ (2 * (ord a N / 2)) % N = 1 := by rw [h2m]; exact o3
  have hNeOne : a ^ (ord a N / 2) % N ≠ 1 := o4 _ (by omega) (by omega)
  exact shor_split_of_even_order hN hOrder hNeOne hneg

/-- 2-adic ingredient of the density argument. If `a` is a unit mod `N` of even order `r`
    with `a^(r/2) ≡ -1 (mod N)`, then for every divisor `N₁ ≥ 3` of `N`,
    `ord_{N₁}(a)` divides `r` but not `r/2`: all such local orders share the 2-adic
    valuation of `r`. -/
theorem bad_base_orders {N N₁ a : Nat} (hN : 2 ≤ N) (hN₁ : 3 ≤ N₁) (hdvd : N₁ ∣ N)
    (hc : Nat.Coprime a N) (_hev : ord a N % 2 = 0)
    (hneg : a ^ (ord a N / 2) % N = N - 1) :
    ord a N₁ ∣ ord a N ∧ ¬ ord a N₁ ∣ ord a N / 2 := by
  have hc1 : Nat.Coprime a N₁ := Nat.Coprime.coprime_dvd_right hdvd hc
  obtain ⟨_, _, o3, _⟩ := ord_spec hN hc
  constructor
  · rw [← pow_mod_eq_one_iff_ord_dvd (by omega) hc1, ← Nat.mod_mod_of_dvd _ hdvd, o3,
      Nat.mod_eq_of_lt (by omega)]
  · intro hd
    rw [← pow_mod_eq_one_iff_ord_dvd (by omega) hc1, ← Nat.mod_mod_of_dvd _ hdvd, hneg] at hd
    have hN1 : 1 ≤ N := by omega
    have : (N - 1) % N₁ = N₁ - 1 :=
      mod_eq_pred_of_dvd_succ (by omega) (by rw [Nat.sub_add_cancel hN1]; exact hdvd)
    omega

/-! ## 6. Perfect powers and the even case -/

def IsPerfectPower (M : Nat) : Prop := ∃ b e, 2 ≤ e ∧ b ^ e = M

/-- Decidable perfect-power test (bounded exhaustive search; a specification, not fast). -/
def perfectPowerB (M : Nat) : Bool :=
  (List.range (M + 3)).any fun e => decide (2 ≤ e) && (List.range (M + 2)).any fun b => b ^ e == M

theorem perfectPowerB_iff (M : Nat) : perfectPowerB M = true ↔ IsPerfectPower M := by
  simp only [perfectPowerB, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, IsPerfectPower]
  constructor
  · rintro ⟨e, _, he, b, _, hb⟩
    exact ⟨b, e, he, hb⟩
  · rintro ⟨b, e, he, hb⟩
    by_cases hb2 : 2 ≤ b
    · have h1 : b ≤ M := by rw [← hb]; exact Nat.le_self_pow (by omega) b
      have h2 : e < M := by
        have := (Nat.lt_two_pow_self (n := e))
        have h3 := Nat.pow_le_pow_left hb2 e
        omega
      exact ⟨e, by omega, he, b, by omega, hb⟩
    · have hbe : b ^ 2 = M := by
        rw [← hb]
        rcases (show b = 0 ∨ b = 1 by omega) with h | h
        · subst h; rw [Nat.zero_pow (by omega), Nat.zero_pow (by omega)]
        · subst h; simp
      have hM : M ≤ 1 := by
        rw [← hbe]
        rcases (show b = 0 ∨ b = 1 by omega) with h | h <;> subst h <;> simp
      exact ⟨2, by omega, Nat.le_refl _, b, by omega, hbe⟩

/-- A perfect power `M = b^e ≥ 2` (`e ≥ 2`) has the nontrivial divisor `b`. -/
theorem perfectPower_split {M b e : Nat} (hM : 2 ≤ M) (he : 2 ≤ e) (hb : b ^ e = M) :
    2 ≤ b ∧ b < M ∧ b ∣ M := by
  have hb2 : 2 ≤ b := by
    apply Classical.byContradiction
    intro hlt
    rcases (show b = 0 ∨ b = 1 by omega) with h | h
    · subst h; rw [Nat.zero_pow (by omega)] at hb; omega
    · subst h; simp at hb; omega
  refine ⟨hb2, ?_, ?_⟩
  · have h1 : b ^ 2 ≤ b ^ e := Nat.pow_le_pow_right (by omega) he
    have h2 : b * 2 ≤ b * b := Nat.mul_le_mul_left b hb2
    rw [Nat.pow_two] at h1
    omega
  · rw [← hb]
    exact ⟨b ^ (e - 1), by rw [← Nat.pow_succ']; congr 1; omega⟩

theorem perfectPowerB_split {M : Nat} (hM : 2 ≤ M) (h : perfectPowerB M = true) :
    ∃ d, 2 ≤ d ∧ d < M ∧ d ∣ M := by
  obtain ⟨b, e, he, hb⟩ := (perfectPowerB_iff M).mp h
  exact ⟨b, perfectPower_split hM he hb⟩

/-- Even case: an even `N > 2` has the nontrivial divisor `2`. -/
theorem even_split {N : Nat} (hN : 2 < N) (hev : N % 2 = 0) : 2 ≤ 2 ∧ 2 < N ∧ 2 ∣ N :=
  ⟨Nat.le_refl 2, hN, Nat.dvd_of_mod_eq_zero hev⟩

/-! ## Counts (for sanity checks) -/

def unitCount (N : Nat) : Nat := ((List.range N).filter fun a => Nat.gcd a N == 1).length

def goodCount (N : Nat) : Nat := ((List.range N).filter (isGoodBaseB N)).length

/-- Kernel-checked sanity counts (`decide`, no `native_decide`). -/
theorem goodCount_15 : goodCount 15 = 6 ∧ unitCount 15 = 8 := by decide
theorem goodCount_21 : goodCount 21 = 6 ∧ unitCount 21 = 12 := by decide
theorem goodCount_35 : goodCount 35 = 18 ∧ unitCount 35 = 24 := by decide
theorem perfectPowerB_examples : perfectPowerB 27 = true ∧ perfectPowerB 15 = false := by decide

end PvsBQP
