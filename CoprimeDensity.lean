import KitaevEndToEnd

/-!
# `CoprimeDensityOpen` — CLOSED: `φ(r) ≥ r / (log₂ r + 1)` (core Lean, from scratch)

`phi n = #{s < n : gcd(s, n) = 1}` as a recursive count `cnt`.  With `p` the least divisor
`≥ 2` of `n = p n'` (`MinDiv`, so `p` is prime):
* `p ∣ n'`: `φ(p n') = p φ(n')` (`phi_mul_dvd`, block periodicity `cnt_cop_mul`);
* `p ∤ n'`: `φ(p n') + φ(n') = p φ(n')` (`phi_mul_ndvd`: the multiples of `p` coprime to `n'`
  are counted by `t ↦ p t`, `cnt_mul_dvd`).
Strong induction with a floor `q` on all divisors `≥ 2` (`phi_bound`): there is `k` with
`q^k ≤ n` and `n (q-1) ≤ (q-1+k) φ(n)` — i.e. `φ(n)/n ≥ ∏ (1 - 1/p) ≥ (q-1)/(q-1+k)` since the
`i`-th distinct prime is `≥ q + i`.  With `q = 2`, `k ≤ log₂ n` gives `phi_log_bound`, and
`coprime_density : CoprimeDensityOpen`.

NOTE: this is `φ(r)/r ≥ 1/(log₂ r + 1)` — an `Ω(1/log r)` floor, NOT a constant.  A single
Kitaev run therefore succeeds with probability `≥ (5/6)/(log₂ N + 1)`, and `O(log N)` runs
are needed for `2/3` (no constant single-run floor exists in general: `φ(r)/r → 0` along
primorials).
-/

namespace PvsBQP
namespace Totient

/-- `cnt f k = #{s < k : f s}`. -/
def cnt (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => cnt f k + (if f k then 1 else 0)

theorem cnt_congr {f g : Nat → Bool} : ∀ {k : Nat}, (∀ s, s < k → f s = g s) → cnt f k = cnt g k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [cnt]; rw [cnt_congr (fun s hs => h s (by omega)), h k (by omega)]

theorem cnt_add_pt {f g h : Nat → Bool}
    (H : ∀ s, (if f s then 1 else 0) + (if g s then 1 else 0) = (if h s then 1 else 0)) :
    ∀ k, cnt f k + cnt g k = cnt h k
  | 0 => rfl
  | k + 1 => by simp only [cnt]; have := cnt_add_pt H k; have := H k; omega

theorem cnt_false {f : Nat → Bool} : ∀ {k : Nat}, (∀ s, s < k → f s = false) → cnt f k = 0
  | 0, _ => rfl
  | k + 1, h => by simp only [cnt]; rw [cnt_false (fun s hs => h s (by omega)), h k (by omega)]; rfl

theorem cnt_shift (f : Nat → Bool) (a : Nat) : ∀ b, cnt f (a + b) = cnt f a + cnt (fun i => f (a + i)) b
  | 0 => rfl
  | b + 1 => by
    rw [← Nat.add_assoc]; simp only [cnt]; rw [cnt_shift f a b]; omega

theorem cnt_le (f : Nat → Bool) : ∀ k, cnt f k ≤ k
  | 0 => Nat.le_refl 0
  | k + 1 => by simp only [cnt]; have := cnt_le f k; split <;> omega

theorem filter_length_eq (f : Nat → Bool) : ∀ k, ((List.range k).filter f).length = cnt f k
  | 0 => rfl
  | k + 1 => by
    rw [List.range_succ, List.filter_append, List.length_append, filter_length_eq f k]
    simp only [cnt, List.filter_cons, List.filter_nil]
    split <;> simp_all

/-- Euler's totient as a count: `φ n = #{s < n : gcd(s, n) = 1}`. -/
def phi (n : Nat) : Nat := cnt (fun s => Nat.gcd s n == 1) n

/-- Block periodicity: `#{s < k n : gcd(s,n) = 1} = k φ(n)`. -/
theorem cnt_cop_mul (n : Nat) : ∀ k, cnt (fun s => Nat.gcd s n == 1) (k * n) = k * phi n
  | 0 => by simp [cnt]
  | k + 1 => by
    rw [Nat.succ_mul, cnt_shift, cnt_cop_mul n k, Nat.succ_mul]
    congr 1
    unfold phi
    apply cnt_congr; intro s _
    show (Nat.gcd (k * n + s) n == 1) = (Nat.gcd s n == 1)
    rw [Nat.mul_comm, Nat.gcd_mul_left_add_left]

/-- `p` is the least divisor `≥ 2` of `n`. -/
def MinDiv (p n : Nat) : Prop := 2 ≤ p ∧ p ∣ n ∧ ∀ d, 2 ≤ d → d ∣ n → p ≤ d

theorem exists_minDiv_aux (n : Nat) : ∀ b, (∃ d, 2 ≤ d ∧ d ≤ b ∧ d ∣ n) → ∃ p, MinDiv p n
  | 0, ⟨d, h1, h2, _⟩ => absurd h2 (by omega)
  | b + 1, ⟨d, h1, h2, h3⟩ => by
    by_cases h : ∃ d, 2 ≤ d ∧ d ≤ b ∧ d ∣ n
    · exact exists_minDiv_aux n b h
    · have hd : d = b + 1 := by
        apply Classical.byContradiction; intro hne
        exact h ⟨d, h1, by omega, h3⟩
      subst hd
      refine ⟨b + 1, h1, h3, fun d' h1' h3' => ?_⟩
      apply Classical.byContradiction; intro hlt
      exact h ⟨d', h1', by omega, h3'⟩

theorem exists_minDiv {n : Nat} (hn : 2 ≤ n) : ∃ p, MinDiv p n :=
  exists_minDiv_aux n n ⟨n, hn, Nat.le_refl n, Nat.dvd_refl n⟩

theorem minDiv_dvd {p n : Nat} (h : MinDiv p n) (_hn : 0 < n) : ∀ d, d ∣ p → d = 1 ∨ d = p := by
  intro d hd
  have hp0 : 0 < p := by have := h.1; omega
  have hdp := Nat.le_of_dvd hp0 hd
  by_cases h0 : d = 0
  · subst h0; have := Nat.eq_zero_of_zero_dvd hd; omega
  by_cases h1 : d = 1
  · exact Or.inl h1
  · right
    have := h.2.2 d (by omega) (Nat.dvd_trans hd h.2.1)
    omega

theorem gcd_minDiv_eq_one {p n : Nat} (h : MinDiv p n) (hn : 0 < n) (s : Nat) :
    Nat.gcd s p = 1 ↔ ¬ p ∣ s := by
  constructor
  · intro hg hps
    have : Nat.gcd s p = p := Nat.gcd_eq_right hps
    have := h.1; omega
  · intro hps
    rcases minDiv_dvd h hn _ (Nat.gcd_dvd_right s p) with h1 | h1
    · exact h1
    · exact absurd (h1 ▸ Nat.gcd_dvd_left s p) hps

/-- Case `p ∣ n'`: `φ(p n') = p φ(n')`. -/
theorem phi_mul_dvd {p n' : Nat} (hpn : p ∣ n') : phi (p * n') = p * phi n' := by
  unfold phi
  rw [cnt_congr (g := fun s => Nat.gcd s n' == 1) (fun s _ => by
    have e : Nat.gcd s (p * n') = 1 ↔ Nat.gcd s n' = 1 := by
      constructor
      · intro h; exact Nat.Coprime.coprime_mul_left_right h
      · intro h
        exact Nat.coprime_mul_iff_right.mpr ⟨Nat.Coprime.coprime_dvd_right hpn h, h⟩
    show (Nat.gcd s (p * n') == 1) = (Nat.gcd s n' == 1)
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact e)]
  exact cnt_cop_mul n' p

theorem block_one (q a : Nat) (g : Nat → Bool) :
    cnt (fun i => ((1 + q) * a + i) % (1 + q) == 0 && g ((1 + q) * a + i)) (1 + q) =
      if g ((1 + q) * a) then 1 else 0 := by
  have hz : cnt (fun i => ((1 + q) * a + (1 + i)) % (1 + q) == 0 && g ((1 + q) * a + (1 + i)))
      q = 0 := cnt_false (fun i hi => by
    show (((1 + q) * a + (1 + i)) % (1 + q) == 0 && _) = false
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    simp)
  rw [cnt_shift _ 1 q, hz]
  show 0 + (if (((1 + q) * a + 0) % (1 + q) == 0 && g ((1 + q) * a + 0)) then 1 else 0) + 0 = _
  simp [Nat.mul_mod_right]

theorem cnt_mul_dvd {p : Nat} (hp : 0 < p) (g : Nat → Bool) : ∀ k,
    cnt (fun s => s % p == 0 && g s) (p * k) = cnt (fun t => g (p * t)) k
  | 0 => rfl
  | k + 1 => by
    rw [Nat.mul_succ, cnt_shift, cnt_mul_dvd hp g k]
    simp only [cnt]
    congr 1
    obtain ⟨q, rfl⟩ : ∃ q, p = 1 + q := ⟨p - 1, by omega⟩
    exact block_one q k g

/-- Case `p ∤ n'` (`p` the least divisor of `p n'`): `φ(p n') + φ(n') = p φ(n')`. -/
theorem phi_mul_ndvd {p n' : Nat} (hmin : MinDiv p (p * n')) (hn' : 0 < n') (hpn : ¬ p ∣ n') :
    phi (p * n') + phi n' = p * phi n' := by
  have hp0 : 0 < p := by have := hmin.1; omega
  have hn : 0 < p * n' := Nat.mul_pos hp0 hn'
  have hcop : Nat.Coprime p n' := by
    rcases minDiv_dvd hmin hn _ (Nat.gcd_dvd_left p n') with h | h
    · exact h
    · exact absurd (h ▸ Nat.gcd_dvd_right p n') hpn
  have key : cnt (fun s => Nat.gcd s (p * n') == 1) (p * n') +
      cnt (fun s => s % p == 0 && (Nat.gcd s n' == 1)) (p * n') =
      cnt (fun s => Nat.gcd s n' == 1) (p * n') := by
    apply cnt_add_pt; intro s
    have e : Nat.gcd s (p * n') = 1 ↔ (Nat.gcd s n' = 1 ∧ ¬ p ∣ s) := by
      rw [← gcd_minDiv_eq_one hmin hn s]
      constructor
      · intro h; exact ⟨Nat.Coprime.coprime_mul_left_right h, Nat.Coprime.coprime_mul_right_right h⟩
      · intro ⟨h1, h2⟩; exact Nat.coprime_mul_iff_right.mpr ⟨h2, h1⟩
    have hd : (s % p == 0) = decide (p ∣ s) := by
      by_cases h : p ∣ s
      · simp [h, Nat.mod_eq_zero_of_dvd h]
      · have : s % p ≠ 0 := fun h0 => h (Nat.dvd_of_mod_eq_zero h0)
        simp [h, this]
    rw [hd]
    by_cases h1 : Nat.gcd s n' = 1 <;> by_cases h2 : p ∣ s <;> simp [h1, h2, e]
  have h2 := cnt_cop_mul n' p
  rw [cnt_mul_dvd hp0, h2] at key
  have hm : cnt (fun t => Nat.gcd (p * t) n' == 1) n' = phi n' := cnt_congr (fun t _ => by
    show (Nat.gcd (p * t) n' == 1) = (Nat.gcd t n' == 1)
    rw [Nat.Coprime.gcd_mul_left_cancel t hcop])
  rw [hm] at key
  unfold phi
  exact key

theorem phi_one : phi 1 = 1 := rfl

theorem arith_step {p0 q0 k : Nat} (h : q0 ≤ p0) : (p0 + 1 + k) * q0 ≤ (q0 + k + 1) * p0 := by
  have h1 : k * q0 ≤ k * p0 := Nat.mul_le_mul_left k h
  have e1 : (p0 + 1 + k) * q0 = p0 * q0 + q0 + k * q0 := by
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
  have e2 : (q0 + k + 1) * p0 = p0 * q0 + p0 + k * p0 := by
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_comm q0 p0]; omega
  rw [e1, e2]; omega

/-- **Totient lower bound with a floor on the prime factors (proved).**  If every divisor
    `≥ 2` of `n ≥ 1` is `≥ q ≥ 2`, there is `k` (the number of distinct prime factors) with
    `q^k ≤ n` and `n (q - 1) ≤ (q - 1 + k) φ(n)`. -/
theorem phi_bound : ∀ (N n q : Nat), n ≤ N → 1 ≤ n → 2 ≤ q →
    (∀ d, 2 ≤ d → d ∣ n → q ≤ d) → ∃ k, q ^ k ≤ n ∧ n * (q - 1) ≤ (q - 1 + k) * phi n
  | 0, n, _, hN, h1, _, _ => absurd h1 (by omega)
  | N + 1, n, q, hN, h1, hq, hd => by
    by_cases hn1 : n = 1
    · subst hn1; exact ⟨0, by simp, by rw [phi_one]; omega⟩
    obtain ⟨p, hmin⟩ := exists_minDiv (n := n) (by omega)
    have hqp : q ≤ p := hd p hmin.1 hmin.2.1
    obtain ⟨n', hn'⟩ := hmin.2.1
    have hp2 := hmin.1
    have hn'pos : 1 ≤ n' := by
      apply Classical.byContradiction; intro h0
      have : n' = 0 := by omega
      subst this; omega
    have hn'lt : n' < n := by
      rw [hn']
      have := Nat.mul_le_mul_right n' hp2
      omega
    have hdn' : ∀ d, d ∣ n' → d ∣ n := fun d h => hn' ▸ Nat.dvd_trans h (Nat.dvd_mul_left n' p)
    by_cases hpn : p ∣ n'
    · obtain ⟨k, hk1, hk2⟩ := phi_bound N n' q (by omega) hn'pos hq
        (fun d h2 h3 => hd d h2 (hdn' d h3))
      refine ⟨k, Nat.le_trans hk1 (Nat.le_of_lt hn'lt), ?_⟩
      rw [hn', phi_mul_dvd hpn]
      have := Nat.mul_le_mul_left p hk2
      rw [Nat.mul_assoc, Nat.mul_left_comm (q - 1 + k)]
      exact this
    · obtain ⟨k, hk1, hk2⟩ := phi_bound N n' (p + 1) (by omega) hn'pos (by omega)
        (fun d h2 h3 => by
          have := hmin.2.2 d h2 (hdn' d h3)
          have hne : d ≠ p := fun he => hpn (he ▸ h3)
          omega)
      have hmin' : MinDiv p (p * n') := hn' ▸ hmin
      have hphi := phi_mul_ndvd hmin' (by omega) hpn
      obtain ⟨p0, rfl⟩ : ∃ p0, p = p0 + 1 := ⟨p - 1, by omega⟩
      obtain ⟨q0, rfl⟩ : ∃ q0, q = q0 + 1 := ⟨q - 1, by omega⟩
      have hphi' : phi ((p0 + 1) * n') = p0 * phi n' := by
        have : (p0 + 1) * phi n' = p0 * phi n' + phi n' := by rw [Nat.add_mul, Nat.one_mul]
        omega
      refine ⟨k + 1, ?_, ?_⟩
      · rw [Nat.pow_succ, hn', Nat.mul_comm (p0 + 1) n']
        exact Nat.mul_le_mul (Nat.le_trans (Nat.pow_le_pow_left (by omega) k) hk1) hqp
      · rw [hn', hphi']
        simp only [Nat.add_sub_cancel] at hk2 ⊢
        -- (p0+1) n' q0 ≤ (p0+1+k) φ' q0 ≤ (q0+k+1) p0 φ'
        have hA : (p0 + 1) * n' * q0 ≤ (p0 + 1 + k) * phi n' * q0 := by
          rw [Nat.mul_comm (p0 + 1) n']; exact Nat.mul_le_mul_right q0 hk2
        have hB := Nat.mul_le_mul_right (phi n') (arith_step (k := k) (by omega : q0 ≤ p0))
        have e1 : (p0 + 1 + k) * phi n' * q0 = (p0 + 1 + k) * q0 * phi n' := by
          rw [Nat.mul_assoc, Nat.mul_comm (phi n') q0, ← Nat.mul_assoc]
        have e2 : (q0 + (k + 1)) * (p0 * phi n') = (q0 + k + 1) * p0 * phi n' := by
          rw [← Nat.add_assoc, Nat.mul_assoc]
        rw [e2]; rw [e1] at hA; exact Nat.le_trans hA hB

/-- `φ(r) ≥ r / (log₂ r + 1)` (proved). -/
theorem phi_log_bound {r : Nat} (hr : 2 ≤ r) : r ≤ (Nat.log2 r + 1) * phi r := by
  obtain ⟨k, hk1, hk2⟩ := phi_bound r r 2 (Nat.le_refl r) (by omega) (Nat.le_refl 2)
    (fun d h _ => h)
  have hk : k ≤ Nat.log2 r := (Nat.le_log2 (by omega)).mpr hk1
  have := Nat.mul_le_mul_right (phi r) (by omega : 2 - 1 + k ≤ Nat.log2 r + 1)
  rw [Nat.mul_one] at hk2
  exact Nat.le_trans hk2 this

end Totient

namespace Kitaev

/-- **`CoprimeDensityOpen` (proved).** -/
theorem coprime_density : CoprimeDensityOpen := by
  intro r hr
  have h := Totient.phi_log_bound hr
  rw [Totient.filter_length_eq]
  have e : Totient.cnt (fun s => decide (0 < s ∧ Nat.gcd s r = 1)) r = Totient.phi r := by
    unfold Totient.phi
    apply Totient.cnt_congr
    intro s _
    by_cases hs : s = 0
    · subst hs; simp; omega
    · have : 0 < s := by omega
      simp only [this, true_and]
      by_cases hg : Nat.gcd s r = 1 <;> simp [hg]
  rw [e]; exact h

end Kitaev
end PvsBQP
