import ShorSplitting

/-!
# Stage 2b: ≥ ½ good-base density (Miller–Rabin / ψ route)

For `N = m * n` with `Nat.Coprime m n` and `3 ≤ m`, `3 ≤ n`,
`unitCount N ≤ 2 * goodCount N`.
-/

namespace PvsBQP

/-! ## Factorial -/

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => fact n * (n + 1)

theorem fact_pos : ∀ n, 0 < fact n
  | 0 => by decide
  | n + 1 => Nat.mul_pos (fact_pos n) (Nat.succ_pos _)

theorem dvd_fact_of_le : ∀ {k n : Nat}, 1 ≤ k → k ≤ n → k ∣ fact n
  | k, 0, h1, hk => by omega
  | k, n + 1, h1, hk => by
    rw [fact]
    rcases Nat.lt_or_eq_of_le hk with hlt | rfl
    · exact Nat.dvd_trans (dvd_fact_of_le h1 (Nat.le_of_lt_succ hlt)) (Nat.dvd_mul_right _ _)
    · exact Nat.dvd_mul_left _ _

theorem ord_dvd_fact {a N : Nat} (hN : 2 ≤ N) (h : Nat.Coprime a N) :
    ord a N ∣ fact N := by
  obtain ⟨o1, oN, _, _⟩ := ord_spec hN h
  exact dvd_fact_of_le o1 oN

theorem pow_fact_eq_one {a N : Nat} (hN : 2 ≤ N) (h : Nat.Coprime a N) :
    a ^ fact N % N = 1 :=
  (pow_mod_eq_one_iff_ord_dvd hN h _).mpr (ord_dvd_fact hN h)

/-! ## 2-valuation -/

def val2Fuel : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n =>
      if n = 0 then 0
      else if n % 2 = 0 then val2Fuel fuel (n / 2) + 1 else 0

def val2 (n : Nat) : Nat := val2Fuel n n

def oddPart (n : Nat) : Nat := n / 2 ^ val2 n

theorem pow2_dvd_val2Fuel : ∀ fuel n, 2 ^ val2Fuel fuel n ∣ n
  | 0, n => Nat.one_dvd _
  | fuel + 1, n => by
    simp only [val2Fuel]
    split
    · exact Nat.one_dvd _
    · split
      · next he =>
        have ih : 2 ^ val2Fuel fuel (n / 2) ∣ n / 2 := pow2_dvd_val2Fuel fuel (n / 2)
        have h2 : 2 ∣ n := Nat.dvd_of_mod_eq_zero he
        -- 2^(v+1) = 2 * 2^v ∣ 2 * (n/2) = n
        rw [Nat.pow_succ, Nat.mul_comm]
        have hmul := Nat.mul_dvd_mul_left 2 ih
        have : 2 * (n / 2) = n := Nat.mul_div_cancel' h2
        rwa [this] at hmul
      · exact Nat.one_dvd _

theorem pow2_dvd_of_val2 (n : Nat) : 2 ^ val2 n ∣ n :=
  pow2_dvd_val2Fuel n n

theorem val2_oddPart_decomp (n : Nat) : n = 2 ^ val2 n * oddPart n := by
  simp only [oddPart]
  exact (Nat.mul_div_cancel' (pow2_dvd_of_val2 n)).symm

theorem oddPart_odd_fuel :
    ∀ fuel n, n ≠ 0 → n ≤ fuel → (n / 2 ^ val2Fuel fuel n) % 2 = 1
  | 0, n, hn, hf => by
    have : n = 0 := by omega
    exact absurd this hn
  | fuel + 1, n, hn, hf => by
    simp only [val2Fuel]
    split
    · next h0 => exact absurd h0 hn
    · split
      · next he =>
        have hnz' : n / 2 ≠ 0 :=
          Nat.pos_iff_ne_zero.mp (Nat.div_pos (by omega) (by omega))
        have hfuel : n / 2 ≤ fuel := by omega
        have ih := oddPart_odd_fuel fuel (n / 2) hnz' hfuel
        rw [Nat.pow_succ]
        have : n / (2 ^ val2Fuel fuel (n / 2) * 2) =
            (n / 2) / 2 ^ val2Fuel fuel (n / 2) := by
          rw [Nat.mul_comm, Nat.div_div_eq_div_mul]
        rwa [this]
      · next =>
        simp only [Nat.pow_zero, Nat.div_one]
        omega

theorem oddPart_odd {n : Nat} (hn : n ≠ 0) : oddPart n % 2 = 1 := by
  simpa [oddPart, val2] using oddPart_odd_fuel n n hn (Nat.le_refl _)

def exp2 (N : Nat) : Nat := val2 (fact N)
def expOdd (N : Nat) : Nat := oddPart (fact N)

theorem fact_decomp (N : Nat) : fact N = 2 ^ exp2 N * expOdd N :=
  val2_oddPart_decomp _

theorem expOdd_odd (N : Nat) : expOdd N % 2 = 1 :=
  oddPart_odd (Nat.pos_iff_ne_zero.mp (fact_pos N))

theorem sq_pred_mod (N : Nat) (hN : 2 ≤ N) : ((N - 1) * (N - 1)) % N = 1 := by
  cases N with
  | zero => omega
  | succ N =>
    cases N with
    | zero => omega
    | succ N =>
      simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
      -- ((N+1)*(N+1)) % (N+2) = 1
      have hEq : (N + 1) * (N + 1) = (N + 2) * N + 1 := by grind
      rw [hEq, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]

theorem pow_pred_mod (N k : Nat) (hN : 2 ≤ N) :
    (N - 1) ^ k % N = if k % 2 = 0 then 1 else N - 1 := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt (show 1 < N by omega)]
  | succ k ih =>
    have hNm : (N - 1) % N = N - 1 := Nat.mod_eq_of_lt (by omega)
    rw [Nat.pow_succ, Nat.mul_mod, ih, hNm]
    by_cases hk : k % 2 = 0
    · simp only [hk, ite_true]
      by_cases hk2 : (k + 1) % 2 = 0
      · omega
      · simp [hk2]
    · simp only [hk, ite_false]
      rw [sq_pred_mod N hN]
      by_cases hk2 : (k + 1) % 2 = 0
      · simp [hk2]
      · omega

theorem gcd_pred_one {N : Nat} (hN : 2 ≤ N) : Nat.gcd (N - 1) N = 1 := by
  rcases Nat.eq_or_lt_of_le hN with hEq | hlt
  · -- N = 2
    subst hEq; decide
  · -- N ≥ 3 so N - 1 ≥ 2 > 1
    have hge : N - 1 ≤ N := Nat.sub_le _ _
    have hpos : 1 < N - 1 := by omega
    have hmod : N % (N - 1) = 1 := by
      rw [Nat.mod_eq_sub_mod hge]
      have h1 : N - (N - 1) = 1 := by omega
      rw [h1, Nat.mod_eq_of_lt hpos]
    have hrec := Nat.gcd_rec (N - 1) N
    rw [hrec, hmod, Nat.gcd_one_left]

/-! ## Critical level j₀ -/

def negPowB (N j b : Nat) : Bool :=
  decide (Nat.gcd b N = 1) && (b ^ (2 ^ j * expOdd N) % N == N - 1)

def hasNegPow (N j : Nat) : Bool :=
  (List.range N).any (negPowB N j)

def j0Aux (N : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => if hasNegPow N (j + 1) then j + 1 else j0Aux N j

def j0 (N : Nat) : Nat := j0Aux N (exp2 N)

theorem hasNegPow_zero {N : Nat} (hN : 2 ≤ N) : hasNegPow N 0 = true := by
  simp only [hasNegPow, List.any_eq_true, List.mem_range]
  refine ⟨N - 1, by omega, ?_⟩
  simp only [negPowB, Nat.pow_zero, Nat.one_mul, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq]
  exact ⟨gcd_pred_one hN, by
    have := pow_pred_mod N (expOdd N) hN
    simpa [expOdd_odd N] using this⟩

theorem j0Aux_has {N : Nat} (hN : 2 ≤ N) :
    ∀ fuel, hasNegPow N (j0Aux N fuel) = true ∧ j0Aux N fuel ≤ fuel ∧
      (∀ j, j0Aux N fuel < j → j ≤ fuel → hasNegPow N j = false)
  | 0 => by
    simp only [j0Aux]
    exact ⟨hasNegPow_zero hN, Nat.le_refl _, fun _ h1 h2 => by omega⟩
  | fuel + 1 => by
    simp only [j0Aux]
    by_cases h : hasNegPow N (fuel + 1)
    · rw [ite_eq_left h]
      exact ⟨h, Nat.le_refl _, fun j h1 h2 => by omega⟩
    · have hf : hasNegPow N (fuel + 1) = false := Bool.eq_false_of_ne_true h
      rw [ite_eq_right h]
      obtain ⟨h1, h2, h3⟩ := j0Aux_has hN fuel
      refine ⟨h1, by omega, fun j hj1 hj2 => ?_⟩
      rcases Nat.lt_or_eq_of_le hj2 with hlt | rfl
      · exact h3 j hj1 (Nat.le_of_lt_succ hlt)
      · exact hf

theorem j0_has {N : Nat} (hN : 2 ≤ N) :
    hasNegPow N (j0 N) = true ∧
      j0 N ≤ exp2 N ∧
      (∀ j, j0 N < j → j ≤ exp2 N → hasNegPow N j = false) :=
  j0Aux_has hN (exp2 N)

theorem exists_negPow_j0 {N : Nat} (hN : 2 ≤ N) :
    ∃ b, b < N ∧ Nat.Coprime b N ∧
      b ^ (2 ^ j0 N * expOdd N) % N = N - 1 := by
  obtain ⟨hany, _, _⟩ := j0_has hN
  simp only [hasNegPow, List.any_eq_true, List.mem_range, negPowB, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at hany
  exact hany


/-! ## Coprimality helpers -/

theorem gcd_odd_two {n : Nat} (h : n % 2 = 1) : Nat.gcd n 2 = 1 := by
  have h1 : Nat.gcd n 2 ∣ 2 := Nat.gcd_dvd_right n 2
  have hle : Nat.gcd n 2 ≤ 2 := Nat.le_of_dvd (by decide) h1
  have hcases : Nat.gcd n 2 = 0 ∨ Nat.gcd n 2 = 1 ∨ Nat.gcd n 2 = 2 := by omega
  rcases hcases with h0 | h1' | h2'
  · have := Nat.gcd_eq_zero_iff.mp h0; omega
  · exact h1'
  · have hd2 : 2 ∣ n := by
      have := Nat.gcd_dvd_left n 2; rwa [h2'] at this
    exact absurd (Nat.mod_eq_zero_of_dvd hd2) (by omega)

theorem coprime_odd_pow2 {n s : Nat} (h : n % 2 = 1) : Nat.Coprime n (2 ^ s) :=
  Nat.Coprime.pow_right s (Nat.coprime_iff_gcd_eq_one.mpr (gcd_odd_two h))

theorem odd_dvd_oddPart {n s u : Nat} (hodd : n % 2 = 1) (hd : n ∣ 2 ^ s * u) : n ∣ u :=
  (coprime_odd_pow2 hodd).dvd_of_dvd_mul_left hd

/-! ## The set H -/

def inHB (N x : Nat) : Bool :=
  decide (Nat.gcd x N = 1) &&
    (x ^ (2 ^ j0 N * expOdd N) % N == 1 ||
      x ^ (2 ^ j0 N * expOdd N) % N == N - 1)

def Hlist (N : Nat) : List Nat := (List.range N).filter (inHB N)

theorem pow_mul_of_pow_one {a N t q : Nat} (hN : 2 ≤ N) (h : a ^ t % N = 1) :
    a ^ (t * q) % N = 1 := by
  have := pow_mul_add_mod (a := a) (N := N) (r := t) (q := q) (s := 0) hN h
  simpa [Nat.mod_eq_of_lt (show 1 < N by omega)] using this

/-- Odd-order units lie in `H`. -/
theorem odd_order_in_H {a N : Nat} (hN : 3 ≤ N) (_ha : a < N) (hc : Nat.Coprime a N)
    (hodd : ord a N % 2 = 1) : inHB N a = true := by
  have hN2 : 2 ≤ N := by omega
  obtain ⟨o1, oN, o1mod, _⟩ := ord_spec hN2 hc
  have hord : ord a N ∣ fact N := ord_dvd_fact hN2 hc
  rw [fact_decomp N] at hord
  have hu : ord a N ∣ expOdd N := odd_dvd_oddPart hodd hord
  obtain ⟨q, hq⟩ := hu
  have hpow : a ^ expOdd N % N = 1 := by
    rw [hq]; exact pow_mul_of_pow_one hN2 o1mod
  have hpow2 : a ^ (2 ^ j0 N * expOdd N) % N = 1 := by
    rw [Nat.mul_comm]
    exact pow_mul_of_pow_one hN2 hpow
  simp only [inHB, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq]
  exact ⟨Nat.coprime_iff_gcd_eq_one.mp hc, Or.inl hpow2⟩


/-! ## Bad-base helpers -/

theorem val2_pos_of_even {n : Nat} (h : n % 2 = 0) (hn : 0 < n) : 1 ≤ val2 n := by
  have hde := val2_oddPart_decomp n
  by_contra hlt
  have hv0 : val2 n = 0 := by omega
  rw [hv0, Nat.pow_zero, Nat.one_mul] at hde
  have : n % 2 = 1 := by
    rw [hde]; exact oddPart_odd (Nat.pos_iff_ne_zero.mp hn)
  omega

theorem oddPart_dvd_of_dvd_fact {k N : Nat} (_hN : 2 ≤ N) (hk : 0 < k)
    (hd : k ∣ fact N) : oddPart k ∣ expOdd N := by
  rw [fact_decomp N] at hd
  have hodd_dvd_k : oddPart k ∣ k := by
    -- `a ∣ b` means ∃ c, b = a * c
    refine ⟨2 ^ val2 k, ?_⟩
    -- goal: k = oddPart k * 2 ^ val2 k
    rw [Nat.mul_comm]
    exact val2_oddPart_decomp k
  have hd' : oddPart k ∣ 2 ^ exp2 N * expOdd N := Nat.dvd_trans hodd_dvd_k hd
  exact (coprime_odd_pow2 (oddPart_odd (Nat.pos_iff_ne_zero.mp hk))).dvd_of_dvd_mul_left hd'

theorem div_two_val2 {n : Nat} (hval : 1 ≤ val2 n) :
    n / 2 = 2 ^ (val2 n - 1) * oddPart n := by
  revert hval
  generalize ht : val2 n = t
  generalize ho : oddPart n = v
  intro hval
  have hde : n = 2 ^ t * v := by rw [← ht, ← ho]; exact val2_oddPart_decomp n
  have hpow : 2 ^ t = 2 * 2 ^ (t - 1) := by
    cases t with
    | zero => omega
    | succ t =>
      simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
      rw [Nat.pow_succ, Nat.mul_comm]
  rw [hde, hpow, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by omega)]

theorem pow_mod_pow {a N e q : Nat} :
    (a ^ e) ^ q % N = (a ^ e % N) ^ q % N := by
  rw [← Nat.pow_mod]

theorem pow_neg_one_odd {N q : Nat} (hN : 2 ≤ N) (hodd : q % 2 = 1) :
    (N - 1) ^ q % N = N - 1 := by
  have := pow_pred_mod N q hN
  simpa [hodd] using this


/-- `2^{m}` is even for `m ≥ 1`. -/
theorem pow_two_pos_even {m : Nat} (hm : 1 ≤ m) : (2 ^ m) % 2 = 0 := by
  cases m with
  | zero => omega
  | succ m => rw [Nat.pow_succ, Nat.mul_comm]; simp

/-- `(N-1)^(2^m) ≡ 1 (mod N)` when `m ≥ 1`. -/
theorem pow_pred_pow2_ge1 (N m : Nat) (hN : 2 ≤ N) (hm : 1 ≤ m) :
    (N - 1) ^ (2 ^ m) % N = 1 := by
  have := pow_pred_mod N (2 ^ m) hN
  simpa [pow_two_pos_even hm] using this

theorem two_pow_dvd_val2_le {k n : Nat} (hd : 2 ^ k ∣ n) (hn : 0 < n) :
    k ≤ val2 n := by
  by_contra hlt
  have hge : val2 n + 1 ≤ k := by omega
  have hpow0 : 2 ^ (val2 n + 1) ∣ n := Nat.dvd_trans (Nat.pow_dvd_pow _ hge) hd
  revert hpow0
  generalize he : val2 n = e
  generalize ho : oddPart n = o
  intro hpow0
  have hde : n = 2 ^ e * o := by rw [← he, ← ho]; exact val2_oddPart_decomp n
  have hpow : 2 ^ (e + 1) ∣ 2 ^ e * o := by rwa [hde] at hpow0
  rw [Nat.pow_succ] at hpow
  have hpos : 0 < 2 ^ e := Nat.pow_pos (by omega)
  have hdiv : 2 ∣ o := (Nat.mul_dvd_mul_iff_left hpos).mp hpow
  have h0 : o % 2 = 0 := Nat.mod_eq_zero_of_dvd hdiv
  have h1 : o % 2 = 1 := by
    rw [← ho]; exact oddPart_odd (Nat.pos_iff_ne_zero.mp hn)
  omega

/-- A bad base lies in `H`. -/
theorem bad_in_H {a N : Nat} (hN : 3 ≤ N) (ha : a < N) (hc : Nat.Coprime a N)
    (hev : ord a N % 2 = 0)
    (hneg : a ^ (ord a N / 2) % N = N - 1) : inHB N a = true := by
  have hN2 : 2 ≤ N := by omega
  obtain ⟨o1, oN, o1mod, _⟩ := ord_spec hN2 hc
  have hval : 1 ≤ val2 (ord a N) := val2_pos_of_even hev (by omega)
  set t := val2 (ord a N)
  set v := oddPart (ord a N)
  have hde : ord a N = 2 ^ t * v := val2_oddPart_decomp _
  have hvodd : v % 2 = 1 := oddPart_odd (Nat.pos_iff_ne_zero.mp (by omega))
  have hhalf : ord a N / 2 = 2 ^ (t - 1) * v := div_two_val2 hval
  have hneg' : a ^ (2 ^ (t - 1) * v) % N = N - 1 := by rwa [← hhalf]
  have hv_dvd : v ∣ expOdd N :=
    oddPart_dvd_of_dvd_fact hN2 (by omega) (ord_dvd_fact hN2 hc)
  obtain ⟨q, hq⟩ := hv_dvd
  have hqodd : q % 2 = 1 := by
    have h1 : (v * q) % 2 = 1 := by rw [← hq]; exact expOdd_odd N
    have h2 : (v * q) % 2 = (v % 2 * (q % 2)) % 2 := Nat.mul_mod v q 2
    rw [h2, hvodd] at h1
    simpa using h1
  have hneg_exp : a ^ (2 ^ (t - 1) * expOdd N) % N = N - 1 := by
    have : 2 ^ (t - 1) * expOdd N = (2 ^ (t - 1) * v) * q := by
      rw [hq, Nat.mul_assoc]
    rw [this, Nat.pow_mul, pow_mod_pow, hneg']
    exact pow_neg_one_odd hN2 hqodd
  have hhas : hasNegPow N (t - 1) = true := by
    simp only [hasNegPow, List.any_eq_true, List.mem_range]
    refine ⟨a, ha, ?_⟩
    simp only [negPowB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨Nat.coprime_iff_gcd_eq_one.mp hc, hneg_exp⟩
  have ht_le_exp : t ≤ exp2 N := by
    have h2t : 2 ^ t ∣ ord a N := ⟨v, hde⟩
    have h2t_fact : 2 ^ t ∣ fact N := Nat.dvd_trans h2t (ord_dvd_fact hN2 hc)
    exact two_pow_dvd_val2_le h2t_fact (fact_pos N)
  have ht1_le : t - 1 ≤ exp2 N := by omega
  have hj0 : t - 1 ≤ j0 N := by
    obtain ⟨_, _, hmax⟩ := j0_has hN2
    by_contra hlt
    have hfalse := hmax (t - 1) (by omega) ht1_le
    simp [hfalse] at hhas
  have hpowH : a ^ (2 ^ j0 N * expOdd N) % N = 1 ∨
      a ^ (2 ^ j0 N * expOdd N) % N = N - 1 := by
    set d := j0 N - (t - 1)
    have hsplit : j0 N = (t - 1) + d := by omega
    have hexp : 2 ^ j0 N * expOdd N = (2 ^ (t - 1) * expOdd N) * 2 ^ d := by
      calc 2 ^ j0 N * expOdd N
          = 2 ^ ((t - 1) + d) * expOdd N := by rw [hsplit]
        _ = (2 ^ (t - 1) * 2 ^ d) * expOdd N := by rw [Nat.pow_add]
        _ = (2 ^ (t - 1) * expOdd N) * 2 ^ d := by ac_rfl
    rw [hexp, Nat.pow_mul, pow_mod_pow, hneg_exp]
    by_cases hdelta : d = 0
    · right
      simp [hdelta, Nat.mod_eq_of_lt (show N - 1 < N by omega)]
    · left
      exact pow_pred_pow2_ge1 N d hN2 (by omega)
  simp only [inHB, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq]
  exact ⟨Nat.coprime_iff_gcd_eq_one.mp hc, hpowH⟩

/-- Non-good unit ⇒ in `H`. -/
theorem failure_in_H {a N : Nat} (hN : 3 ≤ N) (ha : a < N) (hc : Nat.Coprime a N)
    (hnot : ¬ IsGoodBase N a) : inHB N a = true := by
  unfold IsGoodBase at hnot
  have hreduce : ¬ (ord a N % 2 = 0 ∧ a ^ (ord a N / 2) % N ≠ N - 1) := by
    intro h
    exact hnot ⟨hc, h⟩
  by_cases hev : ord a N % 2 = 0
  · have hneg : a ^ (ord a N / 2) % N = N - 1 := by
      by_contra hne
      exact hreduce ⟨hev, hne⟩
    exact bad_in_H hN ha hc hev hneg
  · have hodd : ord a N % 2 = 1 := by omega
    exact odd_order_in_H hN ha hc hodd


/-! ## Orders under CRT -/

theorem ord_dvd_of_mod_dvd {a N N₁ : Nat} (hN : 2 ≤ N) (hN₁ : 2 ≤ N₁)
    (hdvd : N₁ ∣ N) (hc : Nat.Coprime a N) :
    ord a N₁ ∣ ord a N := by
  have hc1 : Nat.Coprime a N₁ := Nat.Coprime.coprime_dvd_right hdvd hc
  obtain ⟨_, _, o3, _⟩ := ord_spec hN hc
  rw [← pow_mod_eq_one_iff_ord_dvd hN₁ hc1, ← Nat.mod_mod_of_dvd _ hdvd, o3,
    Nat.mod_eq_of_lt (by omega)]

theorem one_le_pow_of_pos {a k : Nat} (ha : 1 ≤ a) : 1 ≤ a ^ k :=
  Nat.one_le_pow k a ha

/-- `ord_{MN}(a) = lcm(ord_M(a), ord_K(a))` for coprime moduli. -/
theorem ord_eq_lcm {a M K : Nat} (hM : 2 ≤ M) (hK : 2 ≤ K) (hcop : Nat.Coprime M K)
    (hua : Nat.Coprime a (M * K)) :
    ord a (M * K) = Nat.lcm (ord a M) (ord a K) := by
  have hN : 2 ≤ M * K := by have := Nat.mul_le_mul hM hK; omega
  have hcM : Nat.Coprime a M :=
    (coprime_mod_iff a M).mp ((crt_coprime_iff a).mp hua).1
  have hcK : Nat.Coprime a K :=
    (coprime_mod_iff a K).mp ((crt_coprime_iff a).mp hua).2
  have h1 : ord a M ∣ ord a (M * K) :=
    ord_dvd_of_mod_dvd hN hM ⟨K, rfl⟩ hua
  have h2 : ord a K ∣ ord a (M * K) :=
    ord_dvd_of_mod_dvd hN hK ⟨M, by rw [Nat.mul_comm]⟩ hua
  have hlcm_dvd : Nat.lcm (ord a M) (ord a K) ∣ ord a (M * K) :=
    Nat.lcm_dvd_iff.mpr ⟨h1, h2⟩
  -- a^lcm ≡ 1 mod M and mod K ⇒ ≡ 1 mod MN
  set L := Nat.lcm (ord a M) (ord a K)
  have hLM : a ^ L % M = 1 :=
    (pow_mod_eq_one_iff_ord_dvd hM hcM L).mpr (Nat.dvd_lcm_left _ _)
  have hLK : a ^ L % K = 1 :=
    (pow_mod_eq_one_iff_ord_dvd hK hcK L).mpr (Nat.dvd_lcm_right _ _)
  have ha1 : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · subst h0; simp [Nat.coprime_zero_left] at hcM; omega
    · exact h0
  have hpow1 : 1 ≤ a ^ L := one_le_pow_of_pos ha1
  have hdM : M ∣ a ^ L - 1 := dvd_sub_of_mod_eq (by rw [hLM, Nat.mod_eq_of_lt (by omega)])
  have hdK : K ∣ a ^ L - 1 := dvd_sub_of_mod_eq (by rw [hLK, Nat.mod_eq_of_lt (by omega)])
  have hdN : M * K ∣ a ^ L - 1 := hcop.mul_dvd_of_dvd_of_dvd hdM hdK
  have hL1 : a ^ L % (M * K) = 1 := by
    have hmod := mod_eq_of_dvd_sub hpow1 hdN
    have h1lt : 1 < M * K := by
      have : 4 ≤ M * K := Nat.mul_le_mul hM hK
      omega
    rwa [Nat.mod_eq_of_lt h1lt] at hmod
  have hord_dvd_L : ord a (M * K) ∣ L :=
    (pow_mod_eq_one_iff_ord_dvd hN hua L).mp hL1
  exact Nat.dvd_antisymm hord_dvd_L hlcm_dvd

/-- Units outside `H` are good bases. -/
theorem not_in_H_is_good {a N : Nat} (hN : 3 ≤ N) (ha : a < N)
    (hc : Nat.Coprime a N) (hH : inHB N a = false) : IsGoodBase N a := by
  by_contra hnot
  have := failure_in_H hN ha hc hnot
  simp [this] at hH



/-! ## List counting helpers -/

theorem nodup_filter {α : Type} {p : α → Bool} {l : List α} (h : l.Nodup) :
    (l.filter p).Nodup :=
  List.Nodup.sublist List.filter_sublist h

theorem length_filter_add_not {α : Type} (p : α → Bool) :
    ∀ l : List α, (l.filter p).length + (l.filter fun x => !p x).length = l.length
  | [] => rfl
  | a :: l => by
    cases hp : p a
    · -- p a = false: a goes to the !p filter
      simp only [List.filter, hp, Bool.not_false]
      have ih := length_filter_add_not p l
      simp only [List.length_cons]
      omega
    · -- p a = true: a goes to the p filter
      simp only [List.filter, hp, Bool.not_true]
      have ih := length_filter_add_not p l
      simp only [List.length_cons]
      omega

theorem length_le_of_inj {α : Type} [BEq α] [LawfulBEq α]
    (l₁ l₂ : List α) (f : α → α)
    (h₁ : l₁.Nodup) (h₂ : l₂.Nodup)
    (hmem : ∀ x, x ∈ l₁ → f x ∈ l₂)
    (hinj : ∀ x y, x ∈ l₁ → y ∈ l₁ → f x = f y → x = y) :
    l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a l ih =>
    have ⟨ha_notin, hl_nodup⟩ := List.nodup_cons.mp h₁
    have ha_mem : f a ∈ l₂ := hmem a List.mem_cons_self
    have hf_ne : ∀ x, x ∈ l → f x ≠ f a := by
      intro x hx heq
      have eq := hinj x a (List.mem_cons_of_mem a hx) List.mem_cons_self heq
      subst eq; exact ha_notin hx
    have h₂' : (l₂.erase (f a)).Nodup :=
      List.Nodup.sublist List.erase_sublist h₂
    have ih' := ih (l₂.erase (f a)) hl_nodup h₂'
      (fun x hx => (List.mem_erase_of_ne (hf_ne x hx)).mpr
        (hmem x (List.mem_cons_of_mem a hx)))
      (fun x y hx hy h =>
        hinj x y (List.mem_cons_of_mem a hx) (List.mem_cons_of_mem a hy) h)
    have hlen : (l₂.erase (f a)).length = l₂.length - 1 :=
      List.length_erase_of_mem ha_mem
    -- l.length ≤ l₂.length - 1, so l.length + 1 ≤ l₂.length
    have : l.length ≤ l₂.length - 1 := by
      simpa [hlen] using ih'
    simp only [List.length_cons]
    have hpos : 0 < l₂.length := List.length_pos_of_mem ha_mem
    omega

def unitsL (N : Nat) : List Nat :=
  (List.range N).filter fun a => Nat.gcd a N == 1

theorem unitsL_length (N : Nat) : (unitsL N).length = unitCount N := rfl

theorem unitsL_nodup (N : Nat) : (unitsL N).Nodup :=
  nodup_filter List.nodup_range

theorem Hlist_nodup (N : Nat) : (Hlist N).Nodup :=
  nodup_filter List.nodup_range

theorem mem_unitsL {N a : Nat} : a ∈ unitsL N ↔ a < N ∧ Nat.gcd a N = 1 := by
  simp [unitsL, List.mem_filter, List.mem_range, beq_iff_eq]

theorem mem_Hlist {N a : Nat} : a ∈ Hlist N ↔ a < N ∧ inHB N a = true := by
  simp [Hlist, List.mem_filter, List.mem_range]

theorem Hlist_eq_units_filter (N : Nat) :
    Hlist N = (unitsL N).filter (inHB N) := by
  simp only [Hlist, unitsL, List.filter_filter]
  apply List.filter_congr
  intro a _
  by_cases h : inHB N a = true
  · have hg : Nat.gcd a N = 1 := by
      simp only [inHB, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1
    simp [h, hg]
  · have hf : inHB N a = false := Bool.eq_false_of_ne_true h
    simp [hf]

theorem notH_units_length (N : Nat) :
    (Hlist N).length + ((unitsL N).filter fun x => !(inHB N x)).length = unitCount N := by
  rw [Hlist_eq_units_filter, ← unitsL_length]
  exact length_filter_add_not (inHB N) (unitsL N)



/-! ## Coset witness and density -/

theorem pred_mod_of_dvd {N M : Nat} (hM : 0 < M) (hN : 1 ≤ N) (hd : M ∣ N) :
    (N - 1) % M = M - 1 :=
  mod_eq_pred_of_dvd_succ hM (by rw [Nat.sub_add_cancel hN]; exact hd)



theorem pow_mod_congr_mod {a b e M : Nat} (h : a % M = b % M) :
    a ^ e % M = b ^ e % M := by
  rw [Nat.pow_mod, h, ← Nat.pow_mod]

theorem coset_pow_residues {N m n b c e : Nat}
    (hNeq : N = m * n) (hm : 0 < m) (hn : 1 < n)
    (hcm : c % m = b % m) (hcn : c % n = 1)
    (hbPow : b ^ e % N = N - 1) (hN2 : 2 ≤ N) :
    c ^ e % m = m - 1 ∧ c ^ e % n = 1 := by
  constructor
  · have h1 : c ^ e % m = b ^ e % m := pow_mod_congr_mod hcm
    rw [h1]
    have hdv : m ∣ N := ⟨n, hNeq⟩
    have : b ^ e % m = (N - 1) % m := by
      rw [← Nat.mod_mod_of_dvd (b ^ e) hdv, hbPow]
    rw [this]
    exact pred_mod_of_dvd hm (by omega) hdv
  · have hcn' : c % n = 1 % n := by
      rw [hcn, Nat.mod_eq_of_lt hn]
    have h1 : c ^ e % n = (1 : Nat) ^ e % n := pow_mod_congr_mod hcn'
    simpa [Nat.one_pow, Nat.mod_eq_of_lt hn] using h1

theorem not_pm_one_of_residues {N m n z : Nat}
    (hNeq : N = m * n) (hm : 3 ≤ m) (hn : 3 ≤ n)
    (hzm : z % m = m - 1) (hzn : z % n = 1) :
    z % N ≠ 1 ∧ z % N ≠ N - 1 := by
  have hN2 : 2 ≤ N := by rw [hNeq]; have := Nat.mul_le_mul hm hn; omega
  constructor
  · intro h
    have : z % m = 1 := by
      rw [← Nat.mod_mod_of_dvd z ⟨n, hNeq⟩, h, Nat.mod_eq_of_lt (by omega)]
    omega
  · intro h
    have hdv : n ∣ N := ⟨m, by rw [Nat.mul_comm, hNeq]⟩
    have : z % n = n - 1 := by
      rw [← Nat.mod_mod_of_dvd z hdv, h]
      exact pred_mod_of_dvd (by omega) (by omega) hdv
    omega

theorem inHB_eq_false_of_pow_ne {N a : Nat} (_hN : 2 ≤ N)
    (hne1 : a ^ (2 ^ j0 N * expOdd N) % N ≠ 1)
    (hnen : a ^ (2 ^ j0 N * expOdd N) % N ≠ N - 1) :
    inHB N a = false := by
  simp only [inHB]
  cases hg : decide (Nat.gcd a N = 1)
  · simp
  · simp only [Bool.true_and]
    cases h1 : (a ^ (2 ^ j0 N * expOdd N) % N == 1)
    · cases h2 : (a ^ (2 ^ j0 N * expOdd N) % N == N - 1)
      · simp
      · simp only [beq_iff_eq] at h2; exact absurd h2 hnen
    · simp only [beq_iff_eq] at h1; exact absurd h1 hne1

theorem y_pow_mod_of_mul_mod {x c N e : Nat} :
    (x * c % N) ^ e % N = (x ^ e * c ^ e) % N := by
  have h1 : (x * c % N) ^ e % N = (x * c) ^ e % N :=
    (Nat.pow_mod (x * c) e N).symm
  rw [h1, Nat.mul_pow]

theorem local_mul_pow {x c e M : Nat} :
    (x * c % M) ^ e % M = (x ^ e % M * (c ^ e % M)) % M := by
  have h1 : (x * c % M) ^ e % M = (x * c) ^ e % M :=
    (Nat.pow_mod (x * c) e M).symm
  rw [h1, Nat.mul_pow, Nat.mul_mod]

theorem exists_coset_c {N m n : Nat}
    (hNeq : N = m * n) (hm : 3 ≤ m) (hn : 3 ≤ n) (hcop : Nat.Coprime m n) :
    ∃ c, c < N ∧ Nat.Coprime c N ∧ inHB N c = false ∧
      (∀ x, x ∈ Hlist N → x * c % N ∈ unitsL N ∧ inHB N (x * c % N) = false) ∧
      (∀ x y, x ∈ Hlist N → y ∈ Hlist N → x * c % N = y * c % N → x = y) := by
  have hN2 : 2 ≤ N := by rw [hNeq]; have := Nat.mul_le_mul hm hn; omega
  have hmpos : 0 < m := by omega
  have hnpos : 0 < n := by omega
  obtain ⟨b, hbN, hbC, hbPow⟩ := exists_negPow_j0 hN2
  set e := 2 ^ j0 N * expOdd N
  have heDef : e = 2 ^ j0 N * expOdd N := rfl
  have hbu : Nat.Coprime (b % m) m :=
    (coprime_mod_iff b m).mpr (Nat.Coprime.coprime_dvd_right ⟨n, hNeq⟩ hbC)
  obtain ⟨c0, hc0lt, hcm0, hcn0, hc0C⟩ :=
    (crt_units_bijection hmpos hnpos hcop).2.1 (b % m) 1
      (Nat.mod_lt b hmpos) (by omega) hbu (Nat.coprime_one_left _)
  -- Transport to N
  have hcN : c0 < N := by rwa [hNeq]
  have hcC : Nat.Coprime c0 N := by rwa [hNeq]
  have hcm : c0 % m = b % m := hcm0
  have hcn : c0 % n = 1 := hcn0
  have hbPow' : b ^ e % N = N - 1 := by simpa [heDef] using hbPow
  have hres := coset_pow_residues hNeq hmpos (by omega : 1 < n) hcm hcn hbPow' hN2
  have hc_pow_ne := not_pm_one_of_residues hNeq hm hn hres.1 hres.2
  have hc_ne_H : inHB N c0 = false :=
    inHB_eq_false_of_pow_ne hN2 (by simpa [heDef] using hc_pow_ne.1)
      (by simpa [heDef] using hc_pow_ne.2)
  refine ⟨c0, hcN, hcC, hc_ne_H, ?_, ?_⟩
  · intro x hx
    have ⟨hxN, hxH⟩ := mem_Hlist.mp hx
    have hxC : Nat.Coprime x N := by
      simp only [inHB, Bool.and_eq_true, decide_eq_true_eq] at hxH
      exact Nat.coprime_iff_gcd_eq_one.mpr hxH.1
    set y := x * c0 % N
    have hyN : y < N := Nat.mod_lt _ (by omega)
    have hyC : Nat.Coprime y N :=
      (coprime_mod_iff (x * c0) N).mpr (Nat.Coprime.mul_left hxC hcC)
    have hy_units : y ∈ unitsL N :=
      mem_unitsL.mpr ⟨hyN, Nat.coprime_iff_gcd_eq_one.mp hyC⟩
    have hxpow : x ^ e % N = 1 ∨ x ^ e % N = N - 1 := by
      simp only [inHB, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hxH
      simpa [heDef] using hxH.2
    have hdv_m : m ∣ N := ⟨n, hNeq⟩
    have hdv_n : n ∣ N := ⟨m, by rw [Nat.mul_comm, hNeq]⟩
    -- y % m = x*c0 % m
    have yc_m : y % m = x * c0 % m := by
      simp only [y]; exact Nat.mod_mod_of_dvd _ hdv_m
    have yc_n : y % n = x * c0 % n := by
      simp only [y]; exact Nat.mod_mod_of_dvd _ hdv_n
    have ypow_m : y ^ e % m = (x ^ e % m) * (c0 ^ e % m) % m := by
      have : y ^ e % m = (y % m) ^ e % m := Nat.pow_mod _ _ _
      rw [this, yc_m, local_mul_pow]
    have ypow_n : y ^ e % n = (x ^ e % n) * (c0 ^ e % n) % n := by
      have : y ^ e % n = (y % n) ^ e % n := Nat.pow_mod _ _ _
      rw [this, yc_n, local_mul_pow]
    have hy_ne : y ^ e % N ≠ 1 ∧ y ^ e % N ≠ N - 1 := by
      rcases hxpow with hx1 | hxm1
      · have xrm : x ^ e % m = 1 := by
          rw [← Nat.mod_mod_of_dvd _ hdv_m, hx1, Nat.mod_eq_of_lt (by omega)]
        have xrn : x ^ e % n = 1 := by
          rw [← Nat.mod_mod_of_dvd _ hdv_n, hx1, Nat.mod_eq_of_lt (by omega)]
        have zrm : y ^ e % m = m - 1 := by
          rw [ypow_m, xrm, hres.1]
          simp only [Nat.one_mul]
          exact Nat.mod_eq_of_lt (by omega)
        have zrn : y ^ e % n = 1 := by
          rw [ypow_n, xrn, hres.2]
          simp [Nat.mod_eq_of_lt (show 1 < n by omega)]
        exact not_pm_one_of_residues hNeq hm hn zrm zrn
      · have xrm : x ^ e % m = m - 1 := by
          rw [← Nat.mod_mod_of_dvd _ hdv_m, hxm1]
          exact pred_mod_of_dvd (by omega) (by omega) hdv_m
        have xrn : x ^ e % n = n - 1 := by
          rw [← Nat.mod_mod_of_dvd _ hdv_n, hxm1]
          exact pred_mod_of_dvd (by omega) (by omega) hdv_n
        have zrm : y ^ e % m = 1 := by
          rw [ypow_m, xrm, hres.1]
          exact sq_pred_mod m (by omega)
        have zrn : y ^ e % n = n - 1 := by
          rw [ypow_n, xrn, hres.2, Nat.mul_one,
            Nat.mod_eq_of_lt (by omega)]
        constructor
        · intro h1
          have : y ^ e % n = 1 := by
            rw [← Nat.mod_mod_of_dvd _ hdv_n, h1, Nat.mod_eq_of_lt (by omega)]
          omega
        · intro hm1
          have : y ^ e % m = m - 1 := by
            rw [← Nat.mod_mod_of_dvd _ hdv_m, hm1]
            exact pred_mod_of_dvd (by omega) (by omega) hdv_m
          omega
    have hy_ne_H : inHB N y = false :=
      inHB_eq_false_of_pow_ne hN2 (by simpa [heDef] using hy_ne.1)
        (by simpa [heDef] using hy_ne.2)
    exact ⟨hy_units, hy_ne_H⟩
  · intro x y hx hy heq
    have ⟨hxN, _⟩ := mem_Hlist.mp hx
    have ⟨hyN, _⟩ := mem_Hlist.mp hy
    have hmul : c0 * x % N = c0 * y % N := by
      rw [Nat.mul_comm c0 x, Nat.mul_comm c0 y]; exact heq
    have : x % N = y % N := mod_cancel_left hcC hmul
    rwa [Nat.mod_eq_of_lt hxN, Nat.mod_eq_of_lt hyN] at this

theorem notH_subset_good {N : Nat} (hN : 3 ≤ N) :
    ∀ a, a ∈ (unitsL N).filter (fun x => !(inHB N x)) → isGoodBaseB N a = true := by
  intro a ha
  have ⟨hu, hnot⟩ := List.mem_filter.mp ha
  have ⟨hlt, hg⟩ := mem_unitsL.mp hu
  have hH : inHB N a = false := by simpa using hnot
  have hg' : IsGoodBase N a :=
    not_in_H_is_good hN hlt (Nat.coprime_iff_gcd_eq_one.mpr hg) hH
  exact (isGoodBaseB_iff N a).mpr hg'

/-- The ≥ ½ good-base density bound. -/
theorem good_base_density {N m n : Nat}
    (hNeq : N = m * n) (hm : 3 ≤ m) (hn : 3 ≤ n) (hcop : Nat.Coprime m n) :
    unitCount N ≤ 2 * goodCount N := by
  have hN3 : 3 ≤ N := by
    rw [hNeq]; have := Nat.mul_le_mul hm hn; omega
  obtain ⟨c, hcN, hcC, _, hmap, hinj⟩ := exists_coset_c hNeq hm hn hcop
  set H := Hlist N
  set G := unitsL N
  set GnotH := G.filter fun x => !(inHB N x)
  have hsum := notH_units_length N
  have hinj_len : H.length ≤ GnotH.length := by
    refine length_le_of_inj H GnotH (fun x => x * c % N)
      (Hlist_nodup N) (nodup_filter (unitsL_nodup N)) ?_ ?_
    · intro x hx
      have ⟨hyU, hyH⟩ := hmap x hx
      exact List.mem_filter.mpr ⟨hyU, by simpa using hyH⟩
    · exact hinj
  have hgood_le : GnotH.length ≤ goodCount N := by
    refine length_le_of_inj GnotH ((List.range N).filter (isGoodBaseB N)) id
      (nodup_filter (unitsL_nodup N)) (nodup_filter List.nodup_range)
      (fun a ha => by
        have hap := notH_subset_good hN3 a ha
        have ⟨hu, _⟩ := List.mem_filter.mp ha
        have ⟨hlt, _⟩ := mem_unitsL.mp hu
        exact List.mem_filter.mpr ⟨List.mem_range.mpr hlt, hap⟩)
      (fun x y _ _ h => h)
  calc unitCount N = H.length + GnotH.length := hsum.symm
    _ ≤ GnotH.length + GnotH.length := by omega
    _ = 2 * GnotH.length := by omega
    _ ≤ 2 * goodCount N := Nat.mul_le_mul_left 2 hgood_le

end PvsBQP
