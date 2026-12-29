import Stage4KitaevDecodeAG

/-!
# Stage 4 (Gap A3): Recursive Splitting for `FactoringLang`

Closes Gap A3 toward `FactoringInUniformBQPOpen : BQP Uniformity.pUniform FactoringLang`:

## 1. Pure number theory & write-once BFS recursive splitting (`≤ w - 1` splits, `2*w - 2` steps)
* `composite_split_dichotomy` — every `M ≥ 2` is either prime (`IsPrime M`), even composite
  (`4 ≤ M ∧ M % 2 = 0`), a perfect power (`∃ b e, M = b ^ e ∧ 2 ≤ b ∧ 2 ≤ e`), or an odd
  coprime composite (`∃ m1 m2, M = m1 * m2 ∧ 3 ≤ m1 ∧ 3 ≤ m2 ∧ Nat.Coprime m1 m2`).
* `findSplitDivisor` — deterministic single-node divisor extractor scanning the 4 Shor branches
  (even, direct GCD, `e`-th root for `2 ≤ e ≤ w`, and `T` CF convergents); exact equivalence
  `findSplitDivisor_ne_zero_iff_unified` with `isUnifiedShorWitness M (M - 1)`.
* `recSplitRun`, `recSplitAccept` — write-once `2*w - 1`-slot BFS splitting tree (`2*w - 2`
  steps, at most `w - 1` splits, zero overflow for `N ≤ 2^w`).
* `recSplitAccept_sound` — `recSplitAccept N k w T wits → FactoringLang (pairBits N k)`
  (exact zero false positives on NO instances).
* `recSplitAccept_complete` — on every YES instance (`FactoringLang (pairBits N k)`), if every
  visited odd coprime composite node receives a witness with `findSplitDivisor ≠ 0`, then
  `recSplitAccept` holds.

## 2. Amplified probability bounds & adaptive union bound (`≥ 2/3` YES, `= 0` NO)
* `bernoulli_amplify`, `bernoulli_amplify_inv` — general ordered-field Bernoulli amplification.
* `stage4_krunNA_amplified_factoring_R` — `K = 15 * R * (Nat.log2 N + 1)` amplifies
  `kRunCircuitNA` to success probability `≥ 1 - 1 / (3 * R)`.
* `adaptiveUnionBound` — exact induction over `R` adaptive rounds with per-round failure `≤ ε`,
  yielding `≥ 1 - R * ε`, instantiated to `recSplit_yes_ge_two_thirds` (`≥ 2/3` on YES) and
  `recSplit_no_eq_zero` (`= 0` on NO).
-/

namespace PvsBQP
namespace Stage4
namespace RecSplitAG

open RealEnc Kitaev Lean.Grind Analytic Arith PostProc DivVerify GcdAG CFAG OrderAG SweepAG
  PrimePowerAG PostProcUnifiedAG BaseSelectNA WidthSweep KitaevDecodeAG

/-! ## Part 1: Number theory & abstract write-once BFS recursive splitting -/

/-- `p`-adic valuation of `n` (for `p ≥ 2`, `n ≥ 1`): largest `e` with `p ^ e ∣ n`. -/
def padicValAux (p : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n =>
    if 2 ≤ p ∧ 0 < n ∧ n % p = 0 then
      1 + padicValAux p fuel (n / p)
    else
      0

def padicVal (p n : Nat) : Nat := padicValAux p n n

theorem padicValAux_spec (p : Nat) (hp : 2 ≤ p) :
    ∀ (fuel n : Nat), 0 < n → n ≤ fuel →
      let e := padicValAux p fuel n
      p ^ e ∣ n ∧ ¬ (p ∣ n / p ^ e) := by
  intro fuel
  induction fuel with
  | zero => intro n hn hle; omega
  | succ fuel ih =>
    intro n hn hle
    unfold padicValAux
    by_cases hdiv : n % p = 0
    · have hcond : 2 ≤ p ∧ 0 < n ∧ n % p = 0 := ⟨hp, hn, hdiv⟩
      simp only [hcond, and_self, ↓reduceIte]
      have hnpos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_of_mod_eq_zero hdiv)) (by omega)
      have hnlt : n / p < n := Nat.div_lt_self hn (by omega)
      have hih := ih (n / p) hnpos (by omega)
      set e' := padicValAux p fuel (n / p)
      have hmul : n = p * (n / p) := by
        have := Nat.div_add_mod n p; rw [hdiv, Nat.add_zero] at this; exact this.symm
      constructor
      · obtain ⟨k, hk⟩ := hih.1
        refine ⟨k, ?_⟩
        rw [Nat.pow_add, Nat.pow_one]
        calc n = p * (n / p) := hmul
          _ = p * (p ^ e' * k) := by rw [hk]
          _ = (p * p ^ e') * k := (Nat.mul_assoc p (p ^ e') k).symm
      · have hdiv_eq : n / p ^ (1 + e') = (n / p) / p ^ e' := by
          rw [Nat.pow_add, Nat.pow_one, Nat.div_div_eq_div_mul]
        rw [hdiv_eq]
        exact hih.2
    · have hcond : ¬ (2 ≤ p ∧ 0 < n ∧ n % p = 0) := fun h => hdiv h.2.2
      simp only [hcond, ↓reduceIte, Nat.pow_zero, Nat.one_dvd, Nat.div_one, true_and]
      intro hdvd
      exact hdiv (Nat.mod_eq_zero_of_dvd hdvd)

theorem padicVal_spec {p n : Nat} (hp : 2 ≤ p) (hn : 0 < n) :
    p ^ padicVal p n ∣ n ∧ ¬ (p ∣ n / p ^ padicVal p n) :=
  padicValAux_spec p hp n n hn (Nat.le_refl n)

theorem padicVal_pos {p n : Nat} (hp : 2 ≤ p) (hn : 0 < n) (hdvd : p ∣ n) :
    1 ≤ padicVal p n := by
  have hspec := padicVal_spec hp hn
  by_cases h0 : padicVal p n = 0
  · rw [h0, Nat.pow_zero, Nat.div_one] at hspec
    exact absurd hdvd hspec.2
  · omega

/-- **PROVED (Composite splitting dichotomy).**
    Every integer `M ≥ 2` is either:
    1. prime (`IsPrime M`),
    2. even composite (`4 ≤ M ∧ M % 2 = 0`),
    3. a perfect power (`∃ b e, M = b ^ e ∧ 2 ≤ b ∧ 2 ≤ e`), or
    4. an odd coprime composite (`∃ m1 m2, M = m1 * m2 ∧ 3 ≤ m1 ∧ 3 ≤ m2 ∧ Nat.Coprime m1 m2`). -/
theorem composite_split_dichotomy {M : Nat} (hM : 2 ≤ M) :
    IsPrime M ∨
    (4 ≤ M ∧ M % 2 = 0) ∨
    (∃ b e, M = b ^ e ∧ 2 ≤ b ∧ 2 ≤ e) ∨
    (∃ m1 m2, M = m1 * m2 ∧ 3 ≤ m1 ∧ 3 ≤ m2 ∧ Nat.Coprime m1 m2) := by
  by_cases hpr : IsPrime M
  · exact Or.inl hpr
  · by_cases heven : M % 2 = 0
    · by_cases hM2 : M = 2
      · exfalso; apply hpr; subst hM2
        refine ⟨Nat.le_refl 2, fun d hd => ?_⟩
        have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
        have hle : d ≤ 2 := Nat.le_of_dvd (by omega) hd
        omega
      · exact Or.inr (Or.inl ⟨by omega, heven⟩)
    · have hodd : M % 2 = 1 := by omega
      obtain ⟨p, hp, hpdvd⟩ := exists_isPrime_dvd hM
      have hp2 : 2 ≤ p := hp.1
      have hp_odd : p % 2 = 1 := by
        by_contra hpe
        have h2p : 2 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
        have h2M : 2 ∣ M := Nat.dvd_trans h2p hpdvd
        have := Nat.mod_eq_zero_of_dvd h2M
        omega
      have hp3 : 3 ≤ p := by omega
      set e := padicVal p M
      have he1 : 1 ≤ e := padicVal_pos hp2 (by omega) hpdvd
      have hspec := padicVal_spec hp2 (by omega : 0 < M)
      set m1 := p ^ e
      set m2 := M / m1
      have hmul : M = m1 * m2 := (Nat.mul_div_cancel' hspec.1).symm
      have hm1_pos : 0 < m1 := Nat.pos_of_ne_zero (Nat.ne_of_gt (Nat.pow_pos (by omega)))
      have hm2_pos : 0 < m2 := by
        cases h0 : m2 with
        | zero => rw [h0, Nat.mul_zero] at hmul; omega
        | succ k => exact Nat.succ_pos k
      by_cases hm2_1 : m2 = 1
      · rw [hm2_1, Nat.mul_one] at hmul
        by_cases he_1 : e = 1
        · exfalso
          have hMp : M = p := by
            calc M = p ^ e := hmul
              _ = p ^ 1 := by rw [he_1]
              _ = p := Nat.pow_one p
          rw [hMp] at hpr
          exact hpr hp
        · exact Or.inr (Or.inr (Or.inl ⟨p, e, hmul, hp2, by omega⟩))
      · have hm1_3 : 3 ≤ m1 := by
          have : p ^ 1 ≤ p ^ e := Nat.pow_le_pow_right (by omega) he1
          rw [Nat.pow_one] at this; omega
        have hm2_odd : m2 % 2 = 1 := by
          by_contra hm2e
          have h2m2 : 2 ∣ m2 := Nat.dvd_of_mod_eq_zero (by omega)
          have h2M : 2 ∣ M := by rw [hmul]; exact Nat.dvd_trans h2m2 (Nat.dvd_mul_left m2 m1)
          have := Nat.mod_eq_zero_of_dvd h2M
          omega
        have hm2_3 : 3 ≤ m2 := by omega
        have hcop_pm2 : Nat.Coprime p m2 := coprime_of_prime_not_dvd hp hspec.2
        have hcop : Nat.Coprime m1 m2 := Nat.Coprime.pow_left e hcop_pm2
        exact Or.inr (Or.inr (Or.inr ⟨m1, m2, hmul, hm1_3, hm2_3, hcop⟩))

/-- Proper divisor predicate: `2 ≤ d < M` and `d ∣ M`. -/
def isProperDivisor (M d : Nat) : Prop :=
  2 ≤ d ∧ d < M ∧ M % d = 0

instance (M d : Nat) : Decidable (isProperDivisor M d) := by
  unfold isProperDivisor; infer_instance

theorem isProperDivisor_iff_isDivWitness_self (M d : Nat) :
    isProperDivisor M d ↔ isDivWitness M M d := by
  unfold isProperDivisor isDivWitness
  constructor
  · rintro ⟨h2, hlt, hmod⟩; exact ⟨h2, Nat.le_of_lt hlt, hlt, hmod⟩
  · rintro ⟨h2, _, hlt, hmod⟩; exact ⟨h2, hlt, hmod⟩

theorem isProperDivisor_iff_isDivWitness_pred (M d : Nat) :
    isProperDivisor M d ↔ isDivWitness M (M - 1) d := by
  unfold isProperDivisor isDivWitness
  constructor
  · rintro ⟨h2, hlt, hmod⟩; exact ⟨h2, by omega, hlt, hmod⟩
  · rintro ⟨h2, _, hlt, hmod⟩; exact ⟨h2, hlt, hmod⟩

/-- First-hit accumulator: keep `acc` if nonzero, else take `cand` if it is a proper divisor
    of `M`. -/
def pickFirstDiv (M acc cand : Nat) : Nat :=
  if acc ≠ 0 then acc else if isProperDivisor M cand then cand else 0

theorem pickFirstDiv_sound (M acc cand : Nat)
    (hacc : acc ≠ 0 → isProperDivisor M acc) :
    pickFirstDiv M acc cand ≠ 0 → isProperDivisor M (pickFirstDiv M acc cand) := by
  unfold pickFirstDiv
  by_cases h1 : acc ≠ 0
  · simp [h1]; exact hacc h1
  · simp only [h1, ↓reduceIte]
    by_cases h2 : isProperDivisor M cand
    · simp [h2]
    · simp [h2]

theorem pickFirstDiv_ne_zero_iff (M acc cand : Nat) :
    pickFirstDiv M acc cand ≠ 0 ↔ acc ≠ 0 ∨ isProperDivisor M cand := by
  unfold pickFirstDiv
  by_cases h1 : acc ≠ 0
  · simp [h1]
  · simp only [h1, ↓reduceIte, false_or]
    by_cases h2 : isProperDivisor M cand
    · simp only [h2, ↓reduceIte, iff_true]; have := h2.1; omega
    · simp [h2]

/-- Scan `e = 2 .. m` for `natNthRoot M e (w + 1)` as a proper divisor of `M`. -/
def scanNthRoots (M w : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | 1, acc => acc
  | e + 1, acc => pickFirstDiv M (scanNthRoots M w e acc) (natNthRoot M (e + 1) (w + 1))

theorem scanNthRoots_sound (M w : Nat) : ∀ (m acc : Nat),
    (acc ≠ 0 → isProperDivisor M acc) →
    scanNthRoots M w m acc ≠ 0 → isProperDivisor M (scanNthRoots M w m acc)
  | 0, _, h => h
  | 1, _, h => h
  | e + 2, acc, h =>
    pickFirstDiv_sound M _ _ (scanNthRoots_sound M w (e + 1) acc h)

theorem scanNthRoots_ne_zero_iff (M w : Nat) : ∀ (m acc : Nat),
    scanNthRoots M w m acc ≠ 0 ↔
      acc ≠ 0 ∨ ∃ e, 2 ≤ e ∧ e ≤ m ∧ isProperDivisor M (natNthRoot M e (w + 1))
  | 0, acc => by
    simp only [scanNthRoots]
    constructor
    · exact Or.inl
    · rintro (h | ⟨e, h2, h0, _⟩); exact h; omega
  | 1, acc => by
    simp only [scanNthRoots]
    constructor
    · exact Or.inl
    · rintro (h | ⟨e, h2, h1, _⟩); exact h; omega
  | e + 2, acc => by
    simp only [scanNthRoots, pickFirstDiv_ne_zero_iff, scanNthRoots_ne_zero_iff M w (e + 1) acc]
    constructor
    · rintro ((h | ⟨e', h2, hle, hp⟩) | hp)
      · exact Or.inl h
      · exact Or.inr ⟨e', h2, by omega, hp⟩
      · exact Or.inr ⟨e + 2, by omega, Nat.le_refl _, hp⟩
    · rintro (h | ⟨e', h2, hle, hp⟩)
      · exact Or.inl (Or.inl h)
      · by_cases heq : e' = e + 2
        · subst heq; exact Or.inr hp
        · exact Or.inl (Or.inr ⟨e', h2, by omega, hp⟩)

/-- Candidate divisor extracted from the `t`-th CF convergent of `c / Q`. -/
def cfCandDiv (M a Q c t : Nat) : Nat :=
  let q := (euIter Q t (euStart Q c)).u0
  Nat.gcd M (a ^ (q / 2) % M - 1)

/-- Scan `t = 0 .. T - 1` for `cfCandDiv M a Q c t` as a proper divisor of `M`. -/
def scanCFCands (M a Q c : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | T + 1, acc => pickFirstDiv M (scanCFCands M a Q c T acc) (cfCandDiv M a Q c T)

theorem scanCFCands_sound (M a Q c : Nat) : ∀ (T acc : Nat),
    (acc ≠ 0 → isProperDivisor M acc) →
    scanCFCands M a Q c T acc ≠ 0 → isProperDivisor M (scanCFCands M a Q c T acc)
  | 0, _, h => h
  | T + 1, acc, h =>
    pickFirstDiv_sound M _ _ (scanCFCands_sound M a Q c T acc h)

theorem scanCFCands_ne_zero_iff (M a Q c : Nat) : ∀ (T acc : Nat),
    scanCFCands M a Q c T acc ≠ 0 ↔
      acc ≠ 0 ∨ ∃ t, t < T ∧ isProperDivisor M (cfCandDiv M a Q c t)
  | 0, acc => by simp [scanCFCands]
  | T + 1, acc => by
    simp only [scanCFCands, pickFirstDiv_ne_zero_iff, scanCFCands_ne_zero_iff M a Q c T acc]
    constructor
    · rintro ((h | ⟨t, ht, hp⟩) | hp)
      · exact Or.inl h
      · exact Or.inr ⟨t, by omega, hp⟩
      · exact Or.inr ⟨T, Nat.lt_succ_self T, hp⟩
    · rintro (h | ⟨t, ht, hp⟩)
      · exact Or.inl (Or.inl h)
      · by_cases heq : t = T
        · subst heq; exact Or.inr hp
        · exact Or.inl (Or.inr ⟨t, by omega, hp⟩)

/-- **Deterministic single-node divisor extractor.**
    Given `M, a, Q, c, w, T`, scans the four Shor branches (even `2`, direct `Nat.gcd M a`,
    perfect-power `e`-th roots `2 ≤ e ≤ w`, and `T` CF convergents) and returns the first
    proper divisor `d` of `M` (`2 ≤ d < M ∧ M % d = 0`), or `0` if none exists. -/
def findSplitDivisor (M a Q c w T : Nat) : Nat :=
  let d0 := pickFirstDiv M 0 2
  let d1 := pickFirstDiv M d0 (Nat.gcd M a)
  let d2 := scanNthRoots M w w d1
  scanCFCands M a Q c T d2

theorem findSplitDivisor_sound (M a Q c w T : Nat)
    (h : findSplitDivisor M a Q c w T ≠ 0) :
    isProperDivisor M (findSplitDivisor M a Q c w T) := by
  unfold findSplitDivisor at h ⊢
  exact scanCFCands_sound M a Q c T _
    (scanNthRoots_sound M w w _
      (pickFirstDiv_sound M _ _
        (pickFirstDiv_sound M 0 2 (fun h0 => absurd rfl h0)))) h

theorem findSplitDivisor_le (M a Q c w T : Nat) :
    findSplitDivisor M a Q c w T ≤ M := by
  by_cases h : findSplitDivisor M a Q c w T = 0
  · rw [h]; exact Nat.zero_le M
  · exact Nat.le_of_lt (findSplitDivisor_sound M a Q c w T h).2.1

theorem findSplitDivisor_lt_two (M a Q c w T : Nat) (hM : M < 2) :
    findSplitDivisor M a Q c w T = 0 := by
  by_contra h
  have hd := findSplitDivisor_sound M a Q c w T h
  have h1 := hd.1
  have h2 := hd.2.1
  omega

/-- Exact equivalence between `findSplitDivisor M a Q c w T ≠ 0` and
    `isUnifiedShorWitness M (M - 1) a Q c w T`. -/
theorem findSplitDivisor_ne_zero_iff_unified (M a Q c w T : Nat) :
    findSplitDivisor M a Q c w T ≠ 0 ↔ isUnifiedShorWitness M (M - 1) a Q c w T := by
  unfold findSplitDivisor isUnifiedShorWitness
  rw [scanCFCands_ne_zero_iff, scanNthRoots_ne_zero_iff,
      pickFirstDiv_ne_zero_iff, pickFirstDiv_ne_zero_iff]
  simp only [ne_eq, not_true_eq_false, false_or]
  constructor
  · rintro (((h2 | hgcd) | ⟨e, he2, hew, hpp⟩) | ⟨t, ht, hcf⟩)
    · left
      have hM3 : 3 ≤ M := by have := h2.2.1; omega
      have hM4 : 4 ≤ M := by have := h2.2.2; omega
      exact ⟨hM4, h2.2.2, by omega⟩
    · right; left
      exact ⟨hgcd.1, by have := hgcd.2.1; omega, hgcd.2.1, hgcd.2.2⟩
    · right; right; left
      exact ⟨e, by omega, he2, (isProperDivisor_iff_isDivWitness_pred M _).mp hpp⟩
    · right; right; right
      refine ⟨t, ht, ?_⟩
      unfold isShorCFWitness
      unfold cfCandDiv at hcf
      exact (isProperDivisor_iff_isDivWitness_pred M _).mp hcf
  · rintro (⟨hM4, heven, _⟩ | ⟨h2, _, hlt, hmod⟩ | ⟨e, hew, he2, hpp⟩ | ⟨t, ht, hcf⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨Nat.le_refl 2, by omega, heven⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨h2, hlt, hmod⟩))
    · exact Or.inl (Or.inr ⟨e, he2, by omega, (isProperDivisor_iff_isDivWitness_pred M _).mpr hpp⟩)
    · refine Or.inr ⟨t, ht, ?_⟩
      unfold isShorCFWitness at hcf
      unfold cfCandDiv
      exact (isProperDivisor_iff_isDivWitness_pred M _).mpr hcf

theorem findSplitDivisor_complete_even {M a Q c w T : Nat}
    (hM4 : 4 ≤ M) (heven : M % 2 = 0) :
    findSplitDivisor M a Q c w T ≠ 0 :=
  (findSplitDivisor_ne_zero_iff_unified M a Q c w T).mpr
    (shorPostProcUnifiedG_complete_even M (M - 1) a Q c w T hM4 heven (by omega))

theorem findSplitDivisor_complete_primePower {b e a Q c w T : Nat}
    (hb : 2 ≤ b) (he : 2 ≤ e) (hbw : b ^ e ≤ 2 ^ w) :
    findSplitDivisor (b ^ e) a Q c w T ≠ 0 := by
  have hb_lt : b < b ^ e := by
    have h1 : b ^ 2 ≤ b ^ e := Nat.pow_le_pow_right (by omega) he
    have h2 : b * 2 ≤ b * b := Nat.mul_le_mul_left b hb
    have hp2 : b ^ 2 = b * b := by simp [Nat.pow_succ]
    omega
  exact (findSplitDivisor_ne_zero_iff_unified (b ^ e) a Q c w T).mpr
    (shorPostProcUnifiedG_complete_primePower b e (b ^ e - 1) a Q c w T hb he (by omega) hbw)

theorem findSplitDivisor_complete_factorSuccess {F : Type} [Lean.Grind.Field F]
    [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]
    (T : Analytic.TrigModel F) {M S a w Tcf : Nat} (hM : 2 ≤ M) (hS : 0 < S) (os : List Bool)
    (hT : 2 * (numLevels M + 4) + 1 ≤ Tcf)
    (hfs : FactorSuccess T M S a os) :
    findSplitDivisor M a (2 ^ (numLevels M + 3)) (kitaevDecodeNat S (numLevels M) os) w Tcf ≠ 0 := by
  rw [findSplitDivisor_ne_zero_iff_unified]
  have h1 := factorSuccess_to_unifiedShorWitness_singleSplit T hM hS os w hfs
  rcases h1 with h | h | h | ⟨t, ht, hcf⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr ⟨t, by omega, hcf⟩))

/-! ### Write-once `2*w - 1`-slot BFS splitting tree -/

/-- Witness triple `(a, Q, c)` supplied to one BFS step. -/
structure SplitWitness where
  a : Nat
  Q : Nat
  c : Nat

/-- State of the write-once BFS splitting tree. -/
structure RecSplitState where
  nodes : Nat → Nat
  splits : Nat

def recSplitInit (N : Nat) : RecSplitState :=
  ⟨fun i => if i = 0 then N else 0, 0⟩

/-- One step of the BFS splitting tree at index `head`, using witness `wit`. -/
def recSplitStep (w T : Nat) (head : Nat) (wit : SplitWitness) (st : RecSplitState) : RecSplitState :=
  let M := st.nodes head
  let d := findSplitDivisor M wit.a wit.Q wit.c w T
  if d ≠ 0 ∧ st.splits < w - 1 then
    let q := M / d
    let s := st.splits
    ⟨fun i =>
      if i = 2 * s + 1 then d
      else if i = 2 * s + 2 then q
      else st.nodes i,
     s + 1⟩
  else
    st

/-- Run `steps` BFS steps (`head = 0, 1, ..., steps - 1`). -/
def recSplitRun (N w T : Nat) (wits : Nat → SplitWitness) : Nat → RecSplitState
  | 0 => recSplitInit N
  | steps + 1 => recSplitStep w T steps (wits steps) (recSplitRun N w T wits steps)

/-- Acceptance predicate of the `2 * w - 2`-step BFS recursive splitter. -/
def recSplitAccept (N k w T : Nat) (wits : Nat → SplitWitness) : Prop :=
  let st := recSplitRun N w T wits (2 * w - 2)
  ∃ i, i < 2 * w - 1 ∧ isDivWitness N k (st.nodes i)

instance (N k w T : Nat) (wits : Nat → SplitWitness) :
    Decidable (recSplitAccept N k w T wits) := by
  unfold recSplitAccept; infer_instance

/-- **PROVED (Soundness / zero false positives on NO instances).** -/
theorem recSplitAccept_sound (N k w T : Nat) (wits : Nat → SplitWitness)
    (h : recSplitAccept N k w T wits) :
    FactoringLang (pairBits N k) := by
  obtain ⟨i, _, h2, hdk, hdN, hmod⟩ := h
  exact (pairBits_mem_FactoringLang_iff N k).mpr ⟨_, h2, hdk, hdN, Nat.dvd_of_mod_eq_zero hmod⟩

theorem recSplitAccept_no_false (N k w T : Nat) (wits : Nat → SplitWitness)
    (hno : ¬ FactoringLang (pairBits N k)) :
    ¬ recSplitAccept N k w T wits :=
  fun h => hno (recSplitAccept_sound N k w T wits h)

/-- Helper: product of a list of `Nat`s. -/
def listProd : List Nat → Nat
  | [] => 1
  | x :: xs => x * listProd xs

theorem listProd_ge_two_pow : ∀ (xs : List Nat), (∀ x ∈ xs, 2 ≤ x) → 2 ^ xs.length ≤ listProd xs
  | [], _ => by simp [listProd]
  | x :: xs, h => by
    simp only [List.length_cons, listProd, Nat.pow_succ]
    have hx := h x List.mem_cons_self
    have hih := listProd_ge_two_pow xs (fun y hy => h y (List.mem_cons_of_mem x hy))
    calc 2 ^ xs.length * 2 ≤ listProd xs * x := Nat.mul_le_mul hih hx
      _ = x * listProd xs := Nat.mul_comm _ _

theorem listProd_all_two : ∀ (xs : List Nat), (∀ x ∈ xs, 2 ≤ x) → listProd xs ≤ 2 ^ xs.length →
    ∀ x ∈ xs, x = 2
  | [], _, _, _, h => by simp at h
  | x :: xs, hge, hle, y, hy => by
    simp only [List.length_cons, listProd, Nat.pow_succ] at hle
    have hx : 2 ≤ x := hge x List.mem_cons_self
    have hih_pow : 2 ^ xs.length ≤ listProd xs :=
      listProd_ge_two_pow xs (fun z hz => hge z (List.mem_cons_of_mem x hz))
    have hpow_pos : 0 < 2 ^ xs.length := Nat.two_pow_pos xs.length
    have hx2 : x = 2 := by
      by_contra hne
      have hx3 : 3 ≤ x := by omega
      have h1 : 3 * 2 ^ xs.length ≤ x * listProd xs := Nat.mul_le_mul hx3 hih_pow
      omega
    have hxs_le : listProd xs ≤ 2 ^ xs.length := by
      rw [hx2] at hle; omega
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact hx2
    · exact listProd_all_two xs (fun z hz => hge z (List.mem_cons_of_mem x hz)) hxs_le y hy'

theorem listProd_map_erase {f : Nat → Nat} {x : Nat} : ∀ (xs : List Nat), x ∈ xs →
    listProd (xs.map f) = f x * listProd ((xs.erase x).map f)
  | [], h => by simp at h
  | y :: ys, h => by
    by_cases hxy : y = x
    · subst hxy
      simp [List.erase_cons_head, listProd]
    · have hmem : x ∈ ys := by
        rcases List.mem_cons.mp h with rfl | hm
        · exact absurd rfl hxy
        · exact hm
      have hbeq : (y == x) = false := beq_false_of_ne hxy
      have her : (y :: ys).erase x = y :: ys.erase x := by
        simp [hbeq]
      rw [her]
      simp only [List.map_cons, listProd]
      rw [listProd_map_erase ys hmem, Nat.mul_left_comm]

theorem listProd_map_congr {f g : Nat → Nat} : ∀ (xs : List Nat),
    (∀ x ∈ xs, f x = g x) → listProd (xs.map f) = listProd (xs.map g)
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.map_cons, listProd]
    rw [h x List.mem_cons_self, listProd_map_congr xs (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem isPrime_dvd_listProd {p : Nat} (hp : IsPrime p) :
    ∀ (xs : List Nat), p ∣ listProd xs → ∃ x ∈ xs, p ∣ x
  | [], h => by
    simp only [listProd] at h
    have := Nat.le_of_dvd (by decide) h
    have := hp.1; omega
  | x :: xs, h => by
    simp only [listProd] at h
    rcases isPrime_dvd_mul hp h with h1 | h2
    · exact ⟨x, List.mem_cons_self, h1⟩
    · obtain ⟨y, hy, hpy⟩ := isPrime_dvd_listProd hp xs h2
      exact ⟨y, List.mem_cons_of_mem x hy, hpy⟩

/-- Invariant of the BFS splitting tree at step `step`. -/
def RecSplitInv (N w T : Nat) (wits : Nat → SplitWitness) (step : Nat) (st : RecSplitState) : Prop :=
  st.splits ≤ w - 1 ∧
  (∀ i, i < 2 * st.splits + 1 → 2 ≤ st.nodes i ∧ st.nodes i ≤ N ∧ st.nodes i ∣ N) ∧
  (∀ i, 2 * st.splits + 1 ≤ i → st.nodes i = 0) ∧
  ∃ leaves : List Nat,
    leaves.length = st.splits + 1 ∧
    leaves.Nodup ∧
    (∀ i ∈ leaves, i < 2 * st.splits + 1) ∧
    (∀ i, step ≤ i → i < 2 * st.splits + 1 → i ∈ leaves) ∧
    listProd (leaves.map st.nodes) = N ∧
    (∀ j ∈ leaves, j < step →
      findSplitDivisor (st.nodes j) (wits j).a (wits j).Q (wits j).c w T = 0)

theorem recSplit_invariant (N w T : Nat) (wits : Nat → SplitWitness)
    (hN2 : 2 ≤ N) (hNw : N ≤ 2 ^ w) (hw : 2 ≤ w) :
    ∀ step, RecSplitInv N w T wits step (recSplitRun N w T wits step) := by
  intro step
  induction step with
  | zero =>
    show RecSplitInv N w T wits 0 (recSplitInit N)
    refine ⟨by simp [recSplitInit], ?_, ?_, [0], by simp [recSplitInit],
      List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, ?_, ?_, ?_, ?_⟩
    · intro i hi
      simp only [recSplitInit] at hi ⊢
      have hi0 : i = 0 := by omega
      subst hi0; simp only [↓reduceIte]; exact ⟨hN2, Nat.le_refl N, Nat.dvd_refl N⟩
    · intro i hi
      simp only [recSplitInit] at hi ⊢
      have hi0 : i ≠ 0 := by omega
      simp [hi0]
    · intro i hi; simp at hi; subst hi; simp [recSplitInit]
    · intro i _ hi
      simp only [recSplitInit] at hi
      have hi0 : i = 0 := by omega
      subst hi0; exact List.mem_cons_self
    · simp [listProd, recSplitInit]
    · intro j _ hj; omega
  | succ step ih =>
    set st := recSplitRun N w T wits step
    obtain ⟨hsle, hpop, hzero, leaves, hlen, hnd, hlt, hpend, hprod, hunsplit⟩ := ih
    show RecSplitInv N w T wits (step + 1) (recSplitStep w T step (wits step) st)
    unfold recSplitStep
    set M := st.nodes step
    set d := findSplitDivisor M (wits step).a (wits step).Q (wits step).c w T
    by_cases hd0 : d = 0
    · have hcond : ¬ (d ≠ 0 ∧ st.splits < w - 1) := fun h => h.1 hd0
      simp only [hcond, ↓reduceIte]
      refine ⟨hsle, hpop, hzero, leaves, hlen, hnd, hlt, ?_, hprod, ?_⟩
      · intro i hi1 hi2; exact hpend i (by omega) hi2
      · intro j hj hjl
        by_cases hjeq : j = step
        · subst hjeq; exact hd0
        · exact hunsplit j hj (by omega)
    · have hd_prop : isProperDivisor M d := findSplitDivisor_sound M _ _ _ w T hd0
      have hM_pos : 0 < M := by have := hd_prop.1; have := hd_prop.2.1; omega
      have hstep_lt : step < 2 * st.splits + 1 := by
        by_contra hge
        have hM0 : M = 0 := hzero step (by omega)
        omega
      have hstep_mem : step ∈ leaves := hpend step (Nat.le_refl step) hstep_lt
      have hM_info := hpop step hstep_lt
      set q := M / d
      have hd_dvd_M : d ∣ M := Nat.dvd_of_mod_eq_zero hd_prop.2.2
      have hmul : d * q = M := Nat.mul_div_cancel' hd_dvd_M
      have hq2 : 2 ≤ q := by
        cases hq_case : q with
        | zero => rw [hq_case, Nat.mul_zero] at hmul; omega
        | succ q' =>
          cases q' with
          | zero => rw [hq_case, Nat.mul_one] at hmul; have := hd_prop.2.1; omega
          | succ q'' => omega
      have hq_lt : q < M := by
        have h1 : 2 * q ≤ d * q := Nat.mul_le_mul_right q hd_prop.1
        omega
      have herase_len : (leaves.erase step).length = st.splits := by
        have := List.length_erase_of_mem hstep_mem; omega
      have hprod_erase : M * listProd ((leaves.erase step).map st.nodes) = N := by
        rw [← listProd_map_erase leaves hstep_mem]; exact hprod
      have hge_erase : ∀ x ∈ (leaves.erase step).map st.nodes, 2 ≤ x := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
        exact (hpop i (hlt i (List.mem_of_mem_erase hi))).1
      have hpow_erase : 2 ^ st.splits ≤ listProd ((leaves.erase step).map st.nodes) := by
        have := listProd_ge_two_pow ((leaves.erase step).map st.nodes) hge_erase
        simp only [List.length_map, herase_len] at this
        exact this
      have hM4 : 4 ≤ M := by
        have : 2 * 2 ≤ d * q := Nat.mul_le_mul hd_prop.1 hq2
        omega
      have hpow_new : 2 ^ (st.splits + 2) ≤ N := by
        calc 2 ^ (st.splits + 2) = 4 * 2 ^ st.splits := by
              rw [Nat.pow_add, show (2 : Nat) ^ 2 = 4 by decide, Nat.mul_comm]
          _ ≤ M * listProd ((leaves.erase step).map st.nodes) := Nat.mul_le_mul hM4 hpow_erase
          _ = N := hprod_erase
      have hs_lt : st.splits < w - 1 := by
        have hle2 : st.splits + 2 ≤ w := by
          by_contra hgt
          have hgt' : w + 1 ≤ st.splits + 2 := by omega
          have h1 : 2 ^ (w + 1) ≤ 2 ^ (st.splits + 2) := Nat.pow_le_pow_right (by decide) hgt'
          have h2 : 2 ^ w < 2 ^ (w + 1) := by rw [Nat.pow_succ]; have := Nat.two_pow_pos w; omega
          omega
        omega
      have hcond : d ≠ 0 ∧ st.splits < w - 1 := ⟨hd0, hs_lt⟩
      have hite : (if d ≠ 0 ∧ st.splits < w - 1 then
          RecSplitState.mk (fun i =>
              if i = 2 * st.splits + 1 then d
              else if i = 2 * st.splits + 2 then q
              else st.nodes i)
            (st.splits + 1)
        else st) =
        RecSplitState.mk (fun i =>
            if i = 2 * st.splits + 1 then d
            else if i = 2 * st.splits + 2 then q
            else st.nodes i)
          (st.splits + 1) := by simp [hcond]
      show RecSplitInv N w T wits (step + 1) _
      rw [hite]
      dsimp only [RecSplitInv]
      have hd_dvd_N : d ∣ N := Nat.dvd_trans hd_dvd_M hM_info.2.2
      have hq_dvd_N : q ∣ N := Nat.dvd_trans ⟨d, by rw [Nat.mul_comm, hmul]⟩ hM_info.2.2
      set nodes' : Nat → Nat := fun i =>
        if i = 2 * st.splits + 1 then d
        else if i = 2 * st.splits + 2 then q
        else st.nodes i

      set leaves' : List Nat := (2 * st.splits + 1) :: (2 * st.splits + 2) :: (leaves.erase step)
      refine ⟨by omega, ?_, ?_, leaves', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i hi
        by_cases h1 : i = 2 * st.splits + 1
        · subst h1; simp only [↓reduceIte]; exact ⟨hd_prop.1, by have := hd_prop.2.1; omega, hd_dvd_N⟩
        · by_cases h2 : i = 2 * st.splits + 2
          · subst h2; simp only [show 2 * st.splits + 2 ≠ 2 * st.splits + 1 by omega, ↓reduceIte]
            exact ⟨hq2, by omega, hq_dvd_N⟩
          · simp only [h1, h2, ↓reduceIte]; exact hpop i (by omega)
      · intro i hi
        simp only [show i ≠ 2 * st.splits + 1 by omega, show i ≠ 2 * st.splits + 2 by omega, ↓reduceIte]
        exact hzero i (by omega)
      · simp only [leaves', List.length_cons, herase_len]
      · refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, hnd.erase step⟩⟩
        · intro hm
          rcases List.mem_cons.mp hm with heq | hm2
          · omega
          · have := hlt _ (List.mem_of_mem_erase hm2); omega
        · intro hm
          have := hlt _ (List.mem_of_mem_erase hm); omega
      · intro i hi
        rcases List.mem_cons.mp hi with rfl | hi2
        · omega
        · rcases List.mem_cons.mp hi2 with rfl | hi3
          · omega
          · have := hlt i (List.mem_of_mem_erase hi3); omega
      · intro i hi1 hi2
        by_cases h1 : i = 2 * st.splits + 1
        · subst h1; exact List.mem_cons_self
        · by_cases h2 : i = 2 * st.splits + 2
          · subst h2; exact List.mem_cons_of_mem _ List.mem_cons_self
          · apply List.mem_cons_of_mem; apply List.mem_cons_of_mem
            have hmem := hpend i (by omega) (by omega)
            exact (List.mem_erase_of_ne (by omega)).mpr hmem
      · simp only [leaves', List.map_cons, listProd, nodes', ↓reduceIte,
          show 2 * st.splits + 2 ≠ 2 * st.splits + 1 by omega]
        rw [← Nat.mul_assoc, hmul]
        rw [listProd_map_congr (g := st.nodes) (leaves.erase step) (fun i hi => by
          have := hlt i (List.mem_of_mem_erase hi)
          simp only [show i ≠ 2 * st.splits + 1 by omega, show i ≠ 2 * st.splits + 2 by omega, ↓reduceIte])]
        exact hprod_erase
      · intro j hj hjl
        rcases List.mem_cons.mp hj with rfl | hj2
        · omega
        · rcases List.mem_cons.mp hj2 with rfl | hj3
          · omega
          · have hltj := hlt j (List.mem_of_mem_erase hj3)
            simp only [show j ≠ 2 * st.splits + 1 by omega, show j ≠ 2 * st.splits + 2 by omega, ↓reduceIte]
            have hne : j ≠ step := fun heq => by
              subst heq
              exact hnd.not_mem_erase hj3
            exact hunsplit j (List.mem_of_mem_erase hj3) (by omega)

/-- **PROVED (Completeness of the `2*w - 2`-step BFS recursive splitter).** -/
theorem recSplitAccept_complete (N k w T : Nat) (wits : Nat → SplitWitness)
    (hw : 2 ≤ w) (hNw : N ≤ 2 ^ w)
    (hyes : FactoringLang (pairBits N k))
    (horacle : ∀ step, step < 2 * w - 2 →
      let M := (recSplitRun N w T wits step).nodes step
      (∃ m1 m2, M = m1 * m2 ∧ 3 ≤ m1 ∧ 3 ≤ m2 ∧ Nat.Coprime m1 m2) →
      findSplitDivisor M (wits step).a (wits step).Q (wits step).c w T ≠ 0) :
    recSplitAccept N k w T wits := by
  obtain ⟨p, hp, hpk, hpN, hpdvd⟩ := (factoringLang_iff_prime_divisor N k).mp hyes
  have hN2 : 2 ≤ N := by have := hp.1; omega
  have hinv := recSplit_invariant N w T wits hN2 hNw hw (2 * w - 2)
  set st := recSplitRun N w T wits (2 * w - 2)
  obtain ⟨hsle, hpop, _, leaves, hlen, _, hlt, _, hprod, hunsplit⟩ := hinv
  have hpdvd_prod : p ∣ listProd (leaves.map st.nodes) := by rw [hprod]; exact hpdvd
  obtain ⟨x, hxmem, hpx⟩ := isPrime_dvd_listProd hp (leaves.map st.nodes) hpdvd_prod
  obtain ⟨i, hi_mem, rfl⟩ := List.mem_map.mp hxmem
  have hi_lt : i < 2 * st.splits + 1 := hlt i hi_mem
  have hi_bound : i < 2 * w - 1 := by omega
  have hi_info := hpop i hi_lt
  have hi_prime : IsPrime (st.nodes i) := by
    by_cases hi_vis : i < 2 * w - 2
    · have h0 : findSplitDivisor (st.nodes i) (wits i).a (wits i).Q (wits i).c w T = 0 :=
        hunsplit i hi_mem hi_vis
      have hnodes_eq : ∀ s1 s2, i < 2 * (recSplitRun N w T wits s1).splits + 1 → s1 ≤ s2 →
          (recSplitRun N w T wits s2).nodes i = (recSplitRun N w T wits s1).nodes i := by
        intro s1 s2 hlt1 hle
        induction hle with
        | refl => rfl
        | step hle ih =>
          rename_i s'
          rw [← ih]
          show (recSplitStep w T s' (wits s') (recSplitRun N w T wits s')).nodes i = _
          have hmon : (recSplitRun N w T wits s1).splits ≤ (recSplitRun N w T wits s').splits := by
            clear ih hlt1
            induction hle with
            | refl => exact Nat.le_refl _
            | step _ ihs =>
              refine Nat.le_trans ihs ?_
              show _ ≤ (recSplitStep _ _ _ _ _).splits
              unfold recSplitStep
              dsimp only
              split
              · exact Nat.le_succ _
              · exact Nat.le_refl _
          unfold recSplitStep
          dsimp only
          split
          · simp [show i ≠ 2 * (recSplitRun N w T wits s').splits + 1 by omega,
                  show i ≠ 2 * (recSplitRun N w T wits s').splits + 2 by omega]
          · rfl
      have hfrozen : ∀ s', i ≤ s' → i ≥ 2 * (recSplitRun N w T wits i).splits + 1 →
          recSplitRun N w T wits s' = recSplitRun N w T wits i := by
        intro s' hle hge
        induction hle with
        | refl => rfl
        | step hle ih =>
          rename_i s''
          show recSplitStep w T s'' (wits s'') (recSplitRun N w T wits s'') = _
          rw [ih]
          have hinv_i := recSplit_invariant N w T wits hN2 hNw hw i
          have hle_i : i ≤ s'' := Nat.le_trans hle (Nat.le_refl _)
          have hM0 : (recSplitRun N w T wits i).nodes s'' = 0 := hinv_i.2.2.1 s'' (by omega)
          unfold recSplitStep
          dsimp only
          rw [hM0, findSplitDivisor_lt_two 0 _ _ _ w T (by decide)]
          simp
      have hi_lt_at_i : i < 2 * (recSplitRun N w T wits i).splits + 1 := by
        by_contra hge
        have heq := hfrozen (2 * w - 2) (by omega) (by omega)
        have hst_eq : st = recSplitRun N w T wits (2 * w - 2) := rfl
        rw [hst_eq, heq] at hi_lt
        omega
      have hM_eq : (recSplitRun N w T wits i).nodes i = st.nodes i :=
        (hnodes_eq i (2 * w - 2) hi_lt_at_i (by omega)).symm
      rcases composite_split_dichotomy hi_info.1 with hpr | ⟨h4, hev⟩ | ⟨b, e, hbe, hb, he⟩ | hodd
      · exact hpr
      · exact absurd (findSplitDivisor_complete_even h4 hev) (by rw [h0]; simp)
      · have hbe_le : b ^ e ≤ 2 ^ w := by have := hi_info.2.1; omega
        exact absurd (findSplitDivisor_complete_primePower hb he hbe_le)
          (by rw [← hbe, h0]; simp)
      · have hne := horacle i hi_vis (by rw [hM_eq]; exact hodd)
        rw [hM_eq] at hne
        exact absurd hne (by rw [h0]; simp)
    · have hs_eq : st.splits = w - 1 := by omega
      have hlen_w : (leaves.map st.nodes).length = w := by rw [List.length_map, hlen]; omega
      have hge_all : ∀ x ∈ leaves.map st.nodes, 2 ≤ x := by
        intro x hx; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
        exact (hpop j (hlt j hj)).1
      have hle_pow : listProd (leaves.map st.nodes) ≤ 2 ^ (leaves.map st.nodes).length := by
        rw [hprod, hlen_w]; exact hNw
      have h2 : st.nodes i = 2 :=
        listProd_all_two (leaves.map st.nodes) hge_all hle_pow (st.nodes i) (List.mem_map_of_mem hi_mem)
      rw [h2]
      refine ⟨Nat.le_refl 2, fun d hd => ?_⟩
      have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
      have hle : d ≤ 2 := Nat.le_of_dvd (by omega) hd
      omega
  have hi_eq_p : st.nodes i = p := by
    rcases hi_prime.2 p hpx with h1 | hEq
    · have := hp.1; omega
    · exact hEq.symm
  refine ⟨i, hi_bound, ?_⟩
  rw [hi_eq_p]
  exact ⟨hp.1, hpk, hpN, Nat.mod_eq_zero_of_dvd hpdvd⟩

/-! ## Part 2: Amplified probability bounds & adaptive union bound (`≥ 2/3` YES, `= 0` NO) -/

section ProbRecSplit
variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F]
  [OrderedRing F]
attribute [local instance] Semiring.natCast Ring.intCast

/-- **PROVED (General ordered-field Bernoulli amplification).**
    For `0 ≤ p ≤ 1` and `(M : F) ≤ (K : F) * p`,
    `(1 - p) ^ K * ((M + 1 : Nat) : F) ≤ 1`. -/
theorem bernoulli_amplify {p : F} {K M : Nat}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hKp : (M : F) ≤ (K : F) * p) :
    (1 - p) ^ K * ((M + 1 : Nat) : F) ≤ 1 := by
  have hbern : ∀ k : Nat, (1 : F) + (k : F) * p ≤ (1 + p) ^ k := by
    intro k; induction k with
    | zero => simp [Semiring.pow_zero, Semiring.natCast_zero]; grind
    | succ k ih =>
      rw [Semiring.pow_succ, Semiring.natCast_succ]
      have h1 : ((1 : F) + (k : F) * p) * (1 + p) ≤ (1 + p) ^ k * (1 + p) :=
        OrderedRing.mul_le_mul_of_nonneg_right ih (by grind)
      have h2 : (0 : F) ≤ (k : F) * (p * p) :=
        OrderedRing.mul_nonneg OrderedRing.natCast_nonneg (OrderedRing.mul_nonneg hp0 hp0)
      have h3 : (1 : F) + ((k : F) + 1) * p ≤ ((1 : F) + (k : F) * p) * (1 + p) := by grind
      exact Std.le_trans h3 h1
  have hpow0_all : ∀ m : Nat, (0 : F) ≤ (1 - p) ^ m := by
    intro m; induction m with
    | zero => simp [Semiring.pow_zero]; grind
    | succ m ihm => rw [Semiring.pow_succ]; exact OrderedRing.mul_nonneg ihm (by grind)
  have hprod : ∀ k : Nat, (1 - p) ^ k * (1 + p) ^ k ≤ (1 : F) := by
    intro k; induction k with
    | zero => simp [Semiring.pow_zero]; grind
    | succ k ih =>
      rw [Semiring.pow_succ, Semiring.pow_succ]
      have hsq : (1 - p) * (1 + p) ≤ (1 : F) := by
        have : (0 : F) ≤ p * p := OrderedRing.mul_nonneg hp0 hp0
        grind
      have h0 : (0 : F) ≤ (1 - p) * (1 + p) :=
        OrderedRing.mul_nonneg (by grind) (by grind)
      have hrearr : (1 - p) ^ k * (1 - p) * ((1 + p) ^ k * (1 + p)) =
          ((1 - p) ^ k * (1 + p) ^ k) * ((1 - p) * (1 + p)) := by grind
      rw [hrearr]
      exact Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_right ih h0) (by grind)
  have hle : ((M + 1 : Nat) : F) ≤ (1 + p) ^ K := by
    rw [Semiring.natCast_succ]
    exact Std.le_trans (by grind) (hbern K)
  exact Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_left hle (hpow0_all K)) (hprod K)

/-- Corollary: for `R ≥ 1`, `0 ≤ p ≤ 1`, and `(3 * R : F) ≤ (K : F) * p`,
    `1 - 1 / ((3 * R : Nat) : F) ≤ 1 - (1 - p) ^ K`. -/
theorem bernoulli_amplify_inv {p : F} {K R : Nat} (hR : 1 ≤ R)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hKp : ((3 * R : Nat) : F) ≤ (K : F) * p) :
    (1 : F) - 1 / ((3 * R : Nat) : F) ≤ 1 - (1 - p) ^ K := by
  have hamp := bernoulli_amplify hp0 hp1 hKp
  have hpos : (0 : F) < ((3 * R : Nat) : F) :=
    OrderedRing.pos_natCast_of_pos _ (by omega)
  have hle1 : ((3 * R : Nat) : F) ≤ ((3 * R + 1 : Nat) : F) := by
    rw [Semiring.natCast_succ]; grind
  have hpow0 : (0 : F) ≤ (1 - p) ^ K := by
    clear hKp hamp
    induction K with
    | zero => simp [Semiring.pow_zero]; grind
    | succ k ih => rw [Semiring.pow_succ]; exact OrderedRing.mul_nonneg ih (by grind)
  have hmul : (1 - p) ^ K * ((3 * R : Nat) : F) ≤ 1 :=
    Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_left hle1 hpow0) hamp
  have hinv_pos : (0 : F) < (((3 * R : Nat) : F))⁻¹ :=
    (Field.IsOrdered.inv_pos_iff (a := ((3 * R : Nat) : F))).mpr hpos
  have hne : ((3 * R : Nat) : F) ≠ 0 := fun h => by rw [h] at hpos; exact absurd hpos (Std.lt_irrefl (a := _))
  have hdiv : (1 - p) ^ K ≤ 1 / ((3 * R : Nat) : F) := by
    have h1 := OrderedRing.mul_le_mul_of_nonneg_right hmul (Std.le_of_lt hinv_pos)
    have h2 : (1 - p) ^ K * ((3 * R : Nat) : F) * (((3 * R : Nat) : F))⁻¹ = (1 - p) ^ K := by
      rw [Semiring.mul_assoc, Field.mul_inv_cancel hne, Semiring.mul_one]
    rw [h2, ← Field.div_eq_mul_inv] at h1
    exact h1
  grind

private theorem kRunSum_congr_rs (w n : Nat) :
    ∀ (K : Nat) (f g : List (Nat × List Bool) → F),
      (∀ runs, runs.length = K → f runs = g runs) →
      kRunSum w n K f = kRunSum w n K g
  | 0, _, _, h => h [] rfl
  | K + 1, f, g, h => by
    simp only [kRunSum]
    apply fsum_congr; intro a _
    apply ssum_congr; intro os _
    exact kRunSum_congr_rs w n K _ _ (fun runs hl => h ((a, os) :: runs) (by simp [hl]))

/-- Single-run success probability of `baseSelectCircuit` is in `[0, 1]`. -/
private theorem singleRun_succ_bounds (T : TrigModel F) (N w S : Nat) :
    (0 : F) ≤ fsum (fun a => ssum (kitSched S (numLevels N)).length (fun os =>
      jointLawA (F := F) N w S a os * ind (FactorSuccess T N S a os))) (2 ^ w) ∧
    fsum (fun a => ssum (kitSched S (numLevels N)).length (fun os =>
      jointLawA (F := F) N w S a os * ind (FactorSuccess T N S a os))) (2 ^ w) ≤ 1 := by
  have hnn_law : ∀ a os, (0 : F) ≤ jointLawA (F := F) N w S a os := by
    intro a os
    rw [jointLawA_eq_unif_mul_runLawReg]
    have h2 : (0 : F) < ((2 ^ w : Nat) : F) :=
      OrderedRing.pos_natCast_of_pos _ (Nat.two_pow_pos _)
    have h1 : (0 : F) ≤ 1 / ((2 ^ w : Nat) : F) := by
      rw [Field.div_eq_mul_inv, Semiring.one_mul]
      exact Std.le_of_lt ((Field.IsOrdered.inv_pos_iff (a := _)).mpr h2)
    have hr : (0 : F) ≤ runLawReg (F := F) N w S a os := by
      unfold runLawReg
      have hn1 : (0 : F) ≤ ((branchWeightK (kitSched S (numLevels N)).length os
          (evalQGates (buildK (fun K => ctrlUICReg N (Nat.log2 K) w) (kitSched S (numLevels N)))
            (inputK (kitSched S (numLevels N)).length (CState.basis (inpReg w a 1)))) : Nat) : F) :=
        OrderedRing.natCast_nonneg
      have hd : (0 : F) < ((2 ^ (evalQGates (buildK (fun K => ctrlUICReg N (Nat.log2 K) w)
          (kitSched S (numLevels N)))
          (inputK (kitSched S (numLevels N)).length (CState.basis (inpReg w a 1)))).hadamards : Nat) : F) :=
        OrderedRing.pos_natCast_of_pos _ (Nat.two_pow_pos _)
      rw [Field.div_eq_mul_inv]
      exact OrderedRing.mul_nonneg hn1 (Std.le_of_lt ((Field.IsOrdered.inv_pos_iff (a := _)).mpr hd))
    exact OrderedRing.mul_nonneg h1 hr
  have hf_le : ∀ (m : Nat) (f1 f2 : Nat → F), (∀ i < m, f1 i ≤ f2 i) → fsum f1 m ≤ fsum f2 m := by
    intro m f1 f2 h; induction m with
    | zero => exact Std.IsPreorder.le_refl _
    | succ m ih =>
      have h0 := ih (fun i hi => h i (by omega))
      have h1 := h m (by omega)
      simp only [fsum]; grind
  have hs_le : ∀ (n : Nat) (g1 g2 : List Bool → F), (∀ os, g1 os ≤ g2 os) → ssum n g1 ≤ ssum n g2 := by
    intro n; induction n with
    | zero => intro g1 g2 h; exact h []
    | succ n ih =>
      intro g1 g2 h
      have h0 := ih (fun os => g1 (false :: os)) (fun os => g2 (false :: os)) (fun os => h _)
      have h1 := ih (fun os => g1 (true :: os)) (fun os => g2 (true :: os)) (fun os => h _)
      simp only [ssum]; grind
  constructor
  · have hs0 : ∀ m, ssum m (fun _ => (0 : F)) = 0 := by
      intro m; induction m with
      | zero => rfl
      | succ m ih => simp [ssum, ih]; grind
    have hf0 : ∀ m, fsum (fun _ => (0 : F)) m = 0 := by
      intro m; induction m with
      | zero => rfl
      | succ m ih => simp [fsum, ih]; grind
    have hz : fsum (fun _ => ssum (kitSched S (numLevels N)).length (fun _ => (0 : F))) (2 ^ w) = 0 := by
      rw [fsum_congr (fun _ _ => hs0 _), hf0]
    rw [← hz]
    apply hf_le; intro a _; apply hs_le; intro os
    unfold ind; split
    · rw [Semiring.mul_one]; exact hnn_law a os
    · rw [Semiring.mul_zero]; exact Std.IsPreorder.le_refl _
  · rw [← singleRun_mass_eq_one (F := F) N w S]
    apply hf_le; intro a _; apply hs_le; intro os
    have hnn := hnn_law a os
    unfold ind; split
    · rw [Semiring.mul_one]; exact Std.IsPreorder.le_refl _
    · rw [Semiring.mul_zero]; exact hnn

/-- **PROVED.** `≥ 1 - 1 / (3 * R)` amplified factoring success for `kRunCircuitNA` with
    `K = 15 * R * (Nat.log2 N + 1)`. -/
theorem stage4_krunNA_amplified_factoring_R (T : TrigModel F) {N m n w R : Nat}
    (hR : 1 ≤ R)
    (hNeq : N = m * n) (hm : 3 ≤ m) (hn : 3 ≤ n) (hcop : Nat.Coprime m n)
    (hNw : N ≤ 2 ^ w) (hTight : 2 ^ (w - 1) < N)
    (S μ : Nat) (hL : 24 * numLevels N ≤ 2 ^ μ) (hS : 256 * μ ≤ S) :
    let K := 15 * R * (Nat.log2 N + 1)
    (1 : F) - 1 / ((3 * R : Nat) : F) ≤
      kRunSum w (kitSched S (numLevels N)).length K (fun runs =>
        kJointLawNA (F := F) N w S K runs *
        ind (∃ r ∈ runs, FactorSuccess T N S r.1 r.2)) ∧
    ∀ runs : List (Nat × List Bool), (∃ r ∈ runs, FactorSuccess T N S r.1 r.2) →
      ∃ g, 2 ≤ g ∧ g < N ∧ g ∣ N := by
  intro K
  have hsingle := stage4_random_base_single_run (F := F) T hNeq hm hn hcop hNw hTight S μ hL hS
  refine ⟨?_, fun runs ⟨r, _, hfs⟩ => hsingle.2 r.1 r.2 hfs⟩
  have heq : kRunSum w (kitSched S (numLevels N)).length K (fun runs =>
        kJointLawNA (F := F) N w S K runs *
        ind (∃ r ∈ runs, FactorSuccess T N S r.1 r.2)) =
      kRunSum w (kitSched S (numLevels N)).length K (fun runs =>
        kJointLaw (F := F) N w S K runs *
        ind (∃ r ∈ runs, FactorSuccess T N S r.1 r.2)) := by
    apply kRunSum_congr_rs; intro runs hl
    rw [kJointLawNA_eq N w S K runs hl]
  rw [heq]
  have hprod_eq : kRunSum w (kitSched S (numLevels N)).length K (fun runs =>
        kJointLaw (F := F) N w S K runs *
        ind (∃ r ∈ runs, FactorSuccess T N S r.1 r.2)) =
      1 - (1 - fsum (fun a => ssum (kitSched S (numLevels N)).length (fun os =>
        jointLawA (F := F) N w S a os * ind (FactorSuccess T N S a os))) (2 ^ w)) ^ K := by
    have h1 := kRunSum_some_success (F := F) w (kitSched S (numLevels N)).length
      (jointLawA (F := F) N w S) (FactorSuccess T N S) (singleRun_mass_eq_one N w S) K
    rw [← h1]
    apply kRunSum_congr_rs; intro runs hl
    rw [kJointLaw_eq_prod N w S K runs hl]
  rw [hprod_eq]
  set p := fsum (fun a => ssum (kitSched S (numLevels N)).length (fun os =>
    jointLawA (F := F) N w S a os * ind (FactorSuccess T N S a os))) (2 ^ w)
  have hbounds := singleRun_succ_bounds (F := F) T N w S
  have hKp : ((3 * R : Nat) : F) ≤ (K : F) * p := by
    have hlog_pos : (0 : F) < ((Nat.log2 N + 1 : Nat) : F) :=
      OrderedRing.pos_natCast_of_pos _ (Nat.succ_pos _)
    have hlog_ne : ((Nat.log2 N + 1 : Nat) : F) ≠ 0 :=
      fun h => by rw [h] at hlog_pos; exact absurd hlog_pos (Std.lt_irrefl (a := _))
    have hKcast : (K : F) = ((15 * R : Nat) : F) * ((Nat.log2 N + 1 : Nat) : F) := by
      show (((15 * R * (Nat.log2 N + 1) : Nat)) : F) = _
      rw [Semiring.natCast_mul]
    have hKnn : (0 : F) ≤ (K : F) := OrderedRing.natCast_nonneg
    have h1 : (K : F) * ((5 / 24 : F) / ((Nat.log2 N + 1 : Nat) : F)) ≤ (K : F) * p :=
      OrderedRing.mul_le_mul_of_nonneg_left hsingle.1 hKnn
    have h2 : (K : F) * ((5 / 24 : F) / ((Nat.log2 N + 1 : Nat) : F)) =
        ((15 * R : Nat) : F) * (5 / 24 : F) := by
      rw [hKcast, Field.div_eq_mul_inv]
      have hcancel : ((Nat.log2 N + 1 : Nat) : F) * (((Nat.log2 N + 1 : Nat) : F))⁻¹ = 1 :=
        Field.mul_inv_cancel hlog_ne
      grind
    rw [h2] at h1
    have h3 : ((3 * R : Nat) : F) ≤ ((15 * R : Nat) : F) * (5 / 24 : F) := by
      have hRnn : (0 : F) ≤ (R : F) := OrderedRing.natCast_nonneg
      rw [Semiring.natCast_mul, Semiring.natCast_mul]
      have h75 : (3 : F) ≤ (15 : F) * (5 / 24 : F) := by grind
      have := OrderedRing.mul_le_mul_of_nonneg_right h75 hRnn
      grind
    exact Std.le_trans h3 h1
  exact bernoulli_amplify_inv hR hbounds.1 hbounds.2 hKp

/-! ### Adaptive union bound over `R` rounds -/

/-- Generic finite-horizon adaptive probability over `R` rounds. -/
noncomputable def adaptiveProb {St Ω : Type} (enum : List Ω)
    (μ : Nat → St → Ω → F) (next : Nat → St → Ω → St)
    (P : St → Prop) : Nat → Nat → St → F
  | 0, _, s => ind (P s)
  | R + 1, r, s =>
    enum.foldr (fun ω acc => μ r s ω * adaptiveProb enum μ next P R (r + 1) (next r s ω) + acc) 0

private theorem foldr_add_mono {Ω : Type} (f g : Ω → F) :
    ∀ (xs : List Ω), (∀ ω ∈ xs, f ω ≤ g ω) →
      xs.foldr (fun ω acc => f ω + acc) 0 ≤ xs.foldr (fun ω acc => g ω + acc) 0
  | [], _ => Std.IsPreorder.le_refl _
  | ω :: xs, h => by
    simp only [List.foldr_cons]
    have h1 := h ω List.mem_cons_self
    have h2 := foldr_add_mono f g xs (fun ω' h' => h ω' (List.mem_cons_of_mem ω h'))
    grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem foldr_mul_const {Ω : Type} (f : Ω → F) (c : F) :
    ∀ (xs : List Ω),
      xs.foldr (fun ω acc => f ω * c + acc) 0 = xs.foldr (fun ω acc => f ω + acc) 0 * c
  | [] => by simp only [List.foldr_nil]; grind
  | ω :: xs => by
    simp only [List.foldr_cons, foldr_mul_const f c xs]; grind

/-- **PROVED (Adaptive union bound over `R` rounds).** -/
theorem adaptiveUnionBound {St Ω : Type} (enum : List Ω)
    (μ : Nat → St → Ω → F) (next : Nat → St → Ω → St)
    (Inv : Nat → St → Prop) (Good : Nat → St → Ω → Prop)
    (P : St → Prop)
    (ε : F) (hε0 : 0 ≤ ε)
    (hnn : ∀ r s ω, ω ∈ enum → (0 : F) ≤ μ r s ω)
    (hsum1 : ∀ r s, enum.foldr (fun ω acc => μ r s ω + acc) 0 = 1)
    (hstep : ∀ r s ω, Inv r s → Good r s ω → Inv (r + 1) (next r s ω)) :
    ∀ (R r : Nat) (s : St),
      (∀ r' s', r ≤ r' → r' < r + R → Inv r' s' →
        (1 : F) - ε ≤ enum.foldr (fun ω acc => μ r' s' ω * ind (Good r' s' ω) + acc) 0) →
      (∀ s', Inv (r + R) s' → P s') →
      Inv r s →
      (1 : F) - (R : F) * ε ≤ adaptiveProb enum μ next P R r s := by
  intro R
  induction R with
  | zero =>
    intro r s _ hfin hinv
    simp only [adaptiveProb, Semiring.natCast_zero, Semiring.zero_mul]
    have hPs : P s := hfin s hinv
    unfold ind; simp [hPs]; grind
  | succ R ih =>
    intro r s hgood hfin hinv
    simp only [adaptiveProb]
    have hfin' : ∀ s', Inv ((r + 1) + R) s' → P s' := fun s' hs' =>
      hfin s' (by rwa [show r + (R + 1) = (r + 1) + R by omega])
    have hgood' : ∀ r' s', r + 1 ≤ r' → r' < (r + 1) + R → Inv r' s' →
        (1 : F) - ε ≤ enum.foldr (fun ω acc => μ r' s' ω * ind (Good r' s' ω) + acc) 0 :=
      fun r' s' h1 h2 hs' => hgood r' s' (by omega) (by omega) hs'
    have h1 : enum.foldr (fun ω acc =>
          μ r s ω * (ind (Good r s ω) - (R : F) * ε) + acc) 0 ≤
        enum.foldr (fun ω acc =>
          μ r s ω * adaptiveProb enum μ next P R (r + 1) (next r s ω) + acc) 0 := by
      apply foldr_add_mono
      intro ω hω
      apply OrderedRing.mul_le_mul_of_nonneg_left _ (hnn r s ω hω)
      by_cases hg : Good r s ω
      · unfold ind; simp only [hg, ↓reduceIte]
        exact ih (r + 1) (next r s ω) hgood' hfin' (hstep r s ω hinv hg)
      · unfold ind; simp only [hg, ↓reduceIte]
        have hprob_nn : (0 : F) ≤ adaptiveProb enum μ next P R (r + 1) (next r s ω) := by
          clear ih hgood hgood' hstep hfin' hfin hinv hg
          induction R generalizing r s ω with
          | zero =>
            simp only [adaptiveProb]; unfold ind; split
            · have : (0 : F) < 1 := OrderedRing.zero_lt_one; exact Std.le_of_lt this
            · exact Std.IsPreorder.le_refl _
          | succ R' ihnn =>
            simp only [adaptiveProb]
            have hz : ∀ xs : List Ω, xs.foldr (fun _ acc => (0 : F) + acc) 0 = 0 := by
              intro xs; induction xs with
              | nil => rfl
              | cons _ tl ihtl => simp only [List.foldr_cons, ihtl, Semiring.add_zero]
            refine Std.le_trans (Std.le_of_eq (hz enum).symm) ?_
            apply foldr_add_mono
            intro ω' hω'
            exact OrderedRing.mul_nonneg (hnn _ _ _ hω') (ihnn _ _ _ hω')
        have hRε : (0 : F) ≤ (R : F) * ε :=
          OrderedRing.mul_nonneg OrderedRing.natCast_nonneg hε0
        grind
    have hsplit : ∀ xs : List Ω, xs.foldr (fun ω acc =>
          μ r s ω * (ind (Good r s ω) - (R : F) * ε) + acc) 0 =
        xs.foldr (fun ω acc => μ r s ω * ind (Good r s ω) + acc) 0 -
        xs.foldr (fun ω acc => μ r s ω * ((R : F) * ε) + acc) 0 := by
      intro xs; induction xs with
      | nil => simp only [List.foldr_nil]; grind
      | cons ω tl ihtl =>
        simp only [List.foldr_cons, ihtl]; grind
    rw [hsplit enum, foldr_mul_const (μ r s) ((R : F) * ε) enum, hsum1 r s, Semiring.one_mul] at h1

    have hg := hgood r s (Nat.le_refl r) (by omega) hinv
    rw [Semiring.natCast_succ]
    grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
/-- **PROVED (Adaptive zero probability on NO instances).** -/
theorem adaptiveProb_false_eq_zero {St Ω : Type} (enum : List Ω)
    (μ : Nat → St → Ω → F) (next : Nat → St → Ω → St)
    (P : St → Prop)
    (hfalse : ∀ s, ¬ P s) :
    ∀ (R r : Nat) (s : St), adaptiveProb enum μ next P R r s = 0
  | 0, _, s => by simp [adaptiveProb, ind, hfalse s]
  | R + 1, r, s => by
    simp only [adaptiveProb]
    have hzero : ∀ xs : List Ω,
        xs.foldr (fun ω acc => μ r s ω * adaptiveProb enum μ next P R (r + 1) (next r s ω) + acc) 0 = 0 := by
      intro xs; induction xs with
      | nil => rfl
      | cons ω tl ihtl =>
        simp only [List.foldr_cons]
        rw [adaptiveProb_false_eq_zero enum μ next P hfalse R (r + 1), Semiring.mul_zero, ihtl,
            Semiring.add_zero]
    exact hzero enum

/-- **PROVED (YES-instance `≥ 2/3` recursive-splitting probability bound).** -/
theorem recSplit_yes_ge_two_thirds {Ω : Type} (enum : List Ω)
    (toWit : Ω → SplitWitness)
    (μ : Nat → RecSplitState → Ω → F)
    (N k w T : Nat) (hw : 2 ≤ w) (hNw : N ≤ 2 ^ w)
    (hyes : FactoringLang (pairBits N k))
    (hnn : ∀ r st ω, ω ∈ enum → (0 : F) ≤ μ r st ω)
    (hsum1 : ∀ r st, enum.foldr (fun ω acc => μ r st ω + acc) 0 = 1)
    (horacle : ∀ r st, r < 2 * w - 2 →
      (∃ m1 m2, st.nodes r = m1 * m2 ∧ 3 ≤ m1 ∧ 3 ≤ m2 ∧ Nat.Coprime m1 m2) →
      (1 : F) - 1 / ((6 * w : Nat) : F) ≤
        enum.foldr (fun ω acc =>
          μ r st ω * ind (findSplitDivisor (st.nodes r) (toWit ω).a (toWit ω).Q (toWit ω).c w T ≠ 0) + acc) 0) :
    (2 / 3 : F) ≤
      adaptiveProb enum μ (fun r st ω => recSplitStep w T r (toWit ω) st)
        (fun st => ∃ i, i < 2 * w - 1 ∧ isDivWitness N k (st.nodes i))
        (2 * w - 2) 0 (recSplitInit N) := by
  let nextH : Nat → (RecSplitState × (Nat → SplitWitness)) → Ω →
      (RecSplitState × (Nat → SplitWitness)) :=
    fun r ⟨st, wits⟩ ω =>
      (recSplitStep w T r (toWit ω) st, fun j => if j = r then toWit ω else wits j)
  let μH : Nat → (RecSplitState × (Nat → SplitWitness)) → Ω → F :=
    fun r p ω => μ r p.1 ω
  have hpair_eq : ∀ (R r : Nat) (st : RecSplitState) (wits : Nat → SplitWitness),
      adaptiveProb enum μH nextH
        (fun p => ∃ i, i < 2 * w - 1 ∧ isDivWitness N k (p.1.nodes i)) R r (st, wits) =
      adaptiveProb enum μ (fun r st ω => recSplitStep w T r (toWit ω) st)
        (fun st => ∃ i, i < 2 * w - 1 ∧ isDivWitness N k (st.nodes i)) R r st := by
    intro R; induction R with
    | zero => intro r st wits; rfl
    | succ R ih =>
      intro r st wits
      simp only [adaptiveProb, μH, nextH]
      have hfold : ∀ xs : List Ω,
          xs.foldr (fun ω acc => μ r st ω * adaptiveProb enum μH nextH
            (fun p => ∃ i, i < 2 * w - 1 ∧ isDivWitness N k (p.1.nodes i)) R (r + 1)
            (recSplitStep w T r (toWit ω) st, fun j => if j = r then toWit ω else wits j) + acc) 0 =
          xs.foldr (fun ω acc => μ r st ω * adaptiveProb enum μ
            (fun r st ω => recSplitStep w T r (toWit ω) st)
            (fun st => ∃ i, i < 2 * w - 1 ∧ isDivWitness N k (st.nodes i)) R (r + 1)
            (recSplitStep w T r (toWit ω) st) + acc) 0 := by
        intro xs; induction xs with
        | nil => rfl
        | cons ω tl _ => simp only [List.foldr_cons, ih]
      exact hfold enum
  rw [← hpair_eq (2 * w - 2) 0 (recSplitInit N) (fun _ => ⟨0, 0, 0⟩)]
  let Inv : Nat → (RecSplitState × (Nat → SplitWitness)) → Prop := fun r ⟨st, wits⟩ =>
    st = recSplitRun N w T wits r ∧
    ∀ step, step < r →
      (∃ m1 m2, (recSplitRun N w T wits step).nodes step = m1 * m2 ∧
        3 ≤ m1 ∧ 3 ≤ m2 ∧ Nat.Coprime m1 m2) →
      findSplitDivisor ((recSplitRun N w T wits step).nodes step)
        (wits step).a (wits step).Q (wits step).c w T ≠ 0
  let Good : Nat → (RecSplitState × (Nat → SplitWitness)) → Ω → Prop := fun r ⟨st, _⟩ ω =>
    (∃ m1 m2, st.nodes r = m1 * m2 ∧ 3 ≤ m1 ∧ 3 ≤ m2 ∧ Nat.Coprime m1 m2) →
    findSplitDivisor (st.nodes r) (toWit ω).a (toWit ω).Q (toWit ω).c w T ≠ 0
  have hrun_agree : ∀ (w1 w2 : Nat → SplitWitness) (m : Nat),
      (∀ j < m, w1 j = w2 j) → recSplitRun N w T w1 m = recSplitRun N w T w2 m := by
    intro w1 w2 m; induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro h
      simp only [recSplitRun]
      rw [ih (fun j hj => h j (by omega)), h m (Nat.lt_succ_self m)]
  have h6w_pos : (0 : F) < ((6 * w : Nat) : F) :=
    OrderedRing.pos_natCast_of_pos _ (by omega)
  have h6w_ne : ((6 * w : Nat) : F) ≠ 0 :=
    fun h => by rw [h] at h6w_pos; exact absurd h6w_pos (Std.lt_irrefl (a := _))
  have hε0 : (0 : F) ≤ 1 / ((6 * w : Nat) : F) := by
    rw [Field.div_eq_mul_inv, Semiring.one_mul]
    exact Std.le_of_lt ((Field.IsOrdered.inv_pos_iff (a := _)).mpr h6w_pos)
  have hbound := adaptiveUnionBound (F := F) enum μH nextH Inv Good
    (fun p => ∃ i, i < 2 * w - 1 ∧ isDivWitness N k (p.1.nodes i))
    (1 / ((6 * w : Nat) : F)) hε0
    (fun r p ω hω => hnn r p.1 ω hω)
    (fun r p => hsum1 r p.1)
    (fun r ⟨st, wits⟩ ω ⟨hst, hprev⟩ hg => by
      set wits' : Nat → SplitWitness := fun j => if j = r then toWit ω else wits j
      have hag : ∀ m, m ≤ r → recSplitRun N w T wits' m = recSplitRun N w T wits m := by
        intro m hm
        exact hrun_agree wits' wits m (fun j hj => by simp [wits', show j ≠ r by omega])
      refine ⟨?_, ?_⟩
      · show recSplitStep w T r (toWit ω) st = recSplitRun N w T wits' (r + 1)
        simp only [recSplitRun, hag r (Nat.le_refl r), hst]
        simp [wits']
      · intro step hstep hodd
        by_cases hsr : step = r
        · subst hsr
          rw [hag step (Nat.le_refl step), ← hst] at hodd ⊢
          simpa [wits'] using hg hodd
        · have hlt : step < r := by omega
          rw [hag step (by omega)] at hodd ⊢
          simpa [wits', show step ≠ r by omega] using hprev step hlt hodd)
    (2 * w - 2) 0 (recSplitInit N, fun _ => ⟨0, 0, 0⟩)
    (fun r ⟨st, wits⟩ _ hlt _ => by
      have hlt' : r < 2 * w - 2 := by omega
      by_cases hodd : ∃ m1 m2, st.nodes r = m1 * m2 ∧ 3 ≤ m1 ∧ 3 ≤ m2 ∧ Nat.Coprime m1 m2
      · have h1 := horacle r st hlt' hodd
        refine Std.le_trans h1 (foldr_add_mono _ _ enum (fun ω hω => ?_))
        apply OrderedRing.mul_le_mul_of_nonneg_left _ (hnn r st ω hω)
        have hiff : (Good r (st, wits) ω) ↔
            (findSplitDivisor (st.nodes r) (toWit ω).a (toWit ω).Q (toWit ω).c w T ≠ 0) :=
          ⟨fun hg => hg hodd, fun hf _ => hf⟩
        by_cases hf : findSplitDivisor (st.nodes r) (toWit ω).a (toWit ω).Q (toWit ω).c w T ≠ 0
        · have hg : Good r (st, wits) ω := hiff.mpr hf
          rw [ind_pos hf, ind_pos hg]; exact Std.IsPreorder.le_refl (1 : F)
        · have hg : ¬ Good r (st, wits) ω := fun h => hf (hiff.mp h)
          rw [ind_neg hf, ind_neg hg]; exact Std.IsPreorder.le_refl (0 : F)
      · have h1 : enum.foldr (fun ω acc => μ r st ω * ind (Good r (st, wits) ω) + acc) 0 = 1 := by
          have heq : ∀ xs : List Ω,
              xs.foldr (fun ω acc => μ r st ω * ind (Good r (st, wits) ω) + acc) 0 =
              xs.foldr (fun ω acc => μ r st ω + acc) 0 := by
            intro xs; induction xs with
            | nil => rfl
            | cons ω tl ihtl =>
              have hg : Good r (st, wits) ω := fun h => absurd h hodd
              simp only [List.foldr_cons]
              rw [ind_pos hg, Semiring.mul_one, ihtl]
          rw [heq enum, hsum1 r st]
        rw [h1]; grind)
    (fun ⟨st, wits⟩ ⟨hst, hor⟩ => by
      simp only [Nat.zero_add] at hst hor
      rw [hst]
      exact recSplitAccept_complete N k w T wits hw hNw hyes hor)
    ⟨rfl, fun _ h => by omega⟩
  refine Std.le_trans ?_ hbound
  -- Show 2/3 ≤ 1 - (2*w - 2) * (1 / (6 * w)), i.e. (2*w - 2) / (6*w) ≤ 1/3
  have hle_nat : ((2 * w - 2 : Nat) : F) ≤ ((2 * w : Nat) : F) := by
    have h1 : 2 * w - 2 ≤ 2 * w := Nat.sub_le _ _
    have ⟨d, hd⟩ := Nat.exists_eq_add_of_le h1
    rw [hd, Semiring.natCast_add]
    have hdnn : (0 : F) ≤ (d : F) := OrderedRing.natCast_nonneg
    grind
  have hinv_nn : (0 : F) ≤ (((6 * w : Nat) : F))⁻¹ :=
    Std.le_of_lt ((Field.IsOrdered.inv_pos_iff (a := _)).mpr h6w_pos)
  have hmul : ((2 * w - 2 : Nat) : F) * (1 / ((6 * w : Nat) : F)) ≤
      ((2 * w : Nat) : F) * (1 / ((6 * w : Nat) : F)) :=
    OrderedRing.mul_le_mul_of_nonneg_right hle_nat hε0
  have hthird : ((2 * w : Nat) : F) * (1 / ((6 * w : Nat) : F)) = 1 / 3 := by
    have h6 : ((6 * w : Nat) : F) = ((3 : Nat) : F) * ((2 * w : Nat) : F) := by
      have : 6 * w = 3 * (2 * w) := by omega
      rw [this, Semiring.natCast_mul]
    have h3eq : ((3 : Nat) : F) = (3 : F) := by
      rw [show (3 : Nat) = 1 + 1 + 1 from rfl, Semiring.natCast_add, Semiring.natCast_add,
          Semiring.natCast_one]; grind
    rw [h3eq] at h6
    have h3_ne : (3 : F) ≠ 0 := by
      have hpos : (0 : F) < ((3 : Nat) : F) := OrderedRing.pos_natCast_of_pos _ (by decide)
      rw [h3eq] at hpos
      exact fun h => by rw [h] at hpos; exact absurd hpos (Std.lt_irrefl (a := _))
    rw [Field.div_eq_mul_inv, Semiring.one_mul, Field.div_eq_mul_inv, Semiring.one_mul]
    have hinv_eq : (((6 * w : Nat) : F))⁻¹ * ((6 * w : Nat) : F) = 1 := Field.inv_mul_cancel h6w_ne
    have h3inv : (3 : F) * (3 : F)⁻¹ = 1 := Field.mul_inv_cancel h3_ne
    grind
  rw [hthird] at hmul
  grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
/-- **PROVED (NO-instance exact `0` recursive-splitting probability bound).** -/
theorem recSplit_no_eq_zero {Ω : Type} (enum : List Ω)
    (toWit : Ω → SplitWitness)
    (μ : Nat → RecSplitState → Ω → F)
    (N k w T : Nat)
    (hno : ¬ FactoringLang (pairBits N k)) :
    adaptiveProb enum μ (fun r st ω => recSplitStep w T r (toWit ω) st)
      (fun st => ∃ i, i < 2 * w - 1 ∧ isDivWitness N k (st.nodes i))
      (2 * w - 2) 0 (recSplitInit N) = 0 := by
  apply adaptiveProb_false_eq_zero
  intro st ⟨i, _, h2, hdk, hdN, hmod⟩
  exact hno ((pairBits_mem_FactoringLang_iff N k).mpr ⟨st.nodes i, h2, hdk, hdN, Nat.dvd_of_mod_eq_zero hmod⟩)

end ProbRecSplit
/-! ## Part 3: Clean-ancilla reversible `AG` subcircuits for single-node splitting -/

private theorem val_shift1 (σ : Asg) (b w : Nat) :
    val σ (b + 1) w = val σ b (w + 1) / 2 := by
  simp only [val]
  cases σ b <;> simp [Bool.toNat] <;> omega

private theorem val_bit_rs (σ : Asg) : ∀ (b m k : Nat), k < m →
    natBit (val σ b m) k = σ (b + k) := by
  intro b m
  induction m generalizing b with
  | zero => intro k hk; omega
  | succ m ih =>
    intro k hk
    cases k with
    | zero =>
      simp only [natBit, Nat.pow_zero, Nat.div_one, Nat.add_zero, val]
      rw [Nat.add_mul_mod_self_left]
      cases σ b <;> decide
    | succ k' =>
      have hdiv : val σ b (m + 1) / 2 = val σ (b + 1) m := (val_shift1 σ b m).symm
      unfold natBit
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ k') 2, ← Nat.div_div_eq_div_mul, hdiv]
      have := ih (b + 1) k' (by omega)
      rw [show b + 1 + k' = b + (k' + 1) by omega] at this
      exact this

private theorem notG_touch_rs : ∀ (n b : Nat), Touch (fun i => b ≤ i ∧ i < b + n) (notG b n)
  | 0, _ => fun _ h => by simp [notG] at h
  | n + 1, b => fun g hg => by
    simp only [notG, List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact ⟨Nat.le_refl b, by omega⟩
    · have h := notG_touch_rs n (b + 1) g hg
      cases g with
      | x a => exact ⟨by have := h.1; omega, by have := h.2; omega⟩
      | cx c a => exact ⟨⟨by have := h.1.1; omega, by have := h.1.2; omega⟩,
                          ⟨by have := h.2.1; omega, by have := h.2.2; omega⟩⟩
      | ccx c1 c2 a => exact ⟨⟨by have := h.1.1; omega, by have := h.1.2; omega⟩,
                              ⟨by have := h.2.1.1; omega, by have := h.2.1.2; omega⟩,
                              ⟨by have := h.2.2.1; omega, by have := h.2.2.2; omega⟩⟩

private theorem divCheckG_touch_rs (Nb Kb Gb out w p : Nat) :
    Touch (fun i => (p ≤ i ∧ i < p + divCheckSize w) ∨ i = out ∨
      (Nb ≤ i ∧ i < Nb + (w + 1)) ∨ (Kb ≤ i ∧ i < Kb + (w + 1)) ∨
      (Gb ≤ i ∧ i < Gb + (w + 1))) (divCheckG Nb Kb Gb out w p) := by
  unfold divCheckG
  have htf : Touch (fun i => (p ≤ i ∧ i < p + divCheckSize w) ∨ i = out ∨
      (Nb ≤ i ∧ i < Nb + (w + 1)) ∨ (Kb ≤ i ∧ i < Kb + (w + 1)) ∨
      (Gb ≤ i ∧ i < Gb + (w + 1))) (divCheckFwd Nb Kb Gb w p) :=
    touch_mono (fun _ hi => by
      rcases hi with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))) (divCheckFwd_touch Nb Kb Gb w p)
  refine touch_append (touch_append htf ?_) (touch_reverse htf)
  intro g hg; simp only [List.mem_singleton] at hg; subst hg
  exact ⟨Or.inl (by unfold divCheckSize dcOffAnd; omega), Or.inr (Or.inl rfl)⟩

private theorem notG_valid_rs : ∀ (n b : Nat), Valid (notG b n)
  | 0, _ => fun _ h => by simp [notG] at h
  | n + 1, b => fun g hg => by
    simp only [notG, List.mem_cons] at hg
    rcases hg with rfl | hg
    · trivial
    · exact notG_valid_rs n (b + 1) g hg

private theorem isZeroG_writes_rs (A out m p : Nat) :
    WritesIn (fun i => (A ≤ i ∧ i < A + m) ∨ i = out ∨ (p ≤ i ∧ i < p + m)) (isZeroG A out m p) := by
  unfold isZeroG
  split
  · intro g hg; simp only [List.mem_singleton] at hg; subst hg; exact Or.inr (Or.inl rfl)
  · refine writes_append (writes_append (writes_append (writes_append ?_ ?_) ?_) ?_) ?_
    · exact writes_mono (fun _ hi => Or.inl hi) (writes_of_touch (notG_touch_rs m A))
    · exact writes_mono (fun _ hi => Or.inr (Or.inr hi)) (andChainAux_writes A p m)
    · intro g hg; simp only [List.mem_singleton] at hg; subst hg; exact Or.inr (Or.inl rfl)
    · intro g hg
      exact Or.inr (Or.inr (andChainAux_writes A p m g (List.mem_reverse.mp hg)))
    · exact writes_mono (fun _ hi => Or.inl hi) (writes_of_touch (notG_touch_rs m A))

private theorem isZeroG_touch_rs (A out m p : Nat) :
    Touch (fun i => (A ≤ i ∧ i < A + m) ∨ i = out ∨ (p ≤ i ∧ i < p + m)) (isZeroG A out m p) := by
  unfold isZeroG
  split
  · intro g hg; simp only [List.mem_singleton] at hg; subst hg; exact Or.inr (Or.inl rfl)
  · rename_i hm0
    refine touch_append (touch_append (touch_append (touch_append ?_ ?_) ?_) ?_) ?_
    · exact touch_mono (fun _ hi => Or.inl hi) (notG_touch_rs m A)
    · exact touch_mono (fun _ hi => by rcases hi with h | h; exact Or.inr (Or.inr h); exact Or.inl h)
        (andChainAux_touch A p m)
    · intro g hg; simp only [List.mem_singleton] at hg; subst hg
      exact ⟨Or.inr (Or.inr ⟨by omega, by omega⟩), Or.inr (Or.inl rfl)⟩
    · exact touch_reverse (touch_mono (fun _ hi => by
        rcases hi with h | h; exact Or.inr (Or.inr h); exact Or.inl h)
        (andChainAux_touch A p m))
    · exact touch_mono (fun _ hi => Or.inl hi) (notG_touch_rs m A)

private theorem isZeroG_valid_rs (A out m p : Nat) (hm : 0 < m)
    (hAp : Out A m p m) (houtP : out < p ∨ p + m ≤ out) :
    Valid (isZeroG A out m p) := by
  unfold isZeroG
  have hm0 : m ≠ 0 := by omega
  simp only [hm0, ↓reduceIte]
  have hna := notG_valid_rs m A
  have hac := andChainAux_valid A p m hAp
  refine valid_append (valid_append (valid_append (valid_append hna hac) ?_) (valid_reverse hac)) hna
  intro g hg
  simp only [List.mem_singleton] at hg
  subst hg
  simp [AG.ok]; omega

/-- General clean-ancilla Bennett lemma: if `fwd` is valid and never touches `W`,
    while `run mid (run fwd σ)` agrees with `run fwd σ` outside `W`, then
    `fwd ++ mid ++ fwd.reverse` restores every wire outside `W` to `σ` and keeps `W` at
    `run mid (run fwd σ)`. -/
private theorem run_bennett_disjoint {W : Nat → Prop} [DecidablePred W]
    (fwd mid : List AG) (hvf : Valid fwd)
    (htf : Touch (fun i => ¬ W i) fwd)
    (hmid_out : ∀ i, ¬ W i → run mid (run fwd σ) i = run fwd σ i) :
    run (fwd ++ mid ++ fwd.reverse) σ = fun i =>
      if W i then run mid (run fwd σ) i else σ i := by
  rw [run_append, run_append]
  have htrev : Touch (fun i => ¬ W i) fwd.reverse := touch_reverse htf
  have hwr_rev : WritesIn (fun i => ¬ W i) fwd.reverse := writes_of_touch htrev
  funext i
  by_cases hi : W i
  · simp only [hi, ↓reduceIte]
    exact run_frame hwr_rev (run mid (run fwd σ)) (fun h => h hi)
  · simp only [hi, ↓reduceIte]
    have hstep : ∀ gs : List AG, Touch (fun j => ¬ W j) gs →
        ∀ σ1 σ2 : Asg, (∀ j, ¬ W j → σ1 j = σ2 j) →
        ∀ j, ¬ W j → run gs σ1 j = run gs σ2 j := by
      intro gs htg
      induction gs with
      | nil => intro σ1 σ2 hag j hj; exact hag j hj
      | cons g rest ih =>
        intro σ1 σ2 hag
        have hg := htg g List.mem_cons_self
        have hrest : Touch (fun j => ¬ W j) rest := fun g' hg' => htg g' (List.mem_cons_of_mem g hg')
        apply ih hrest
        intro j hj
        cases g with
        | x a =>
          simp only [AG.step]
          by_cases hja : j = a
          · subst hja; simp [hag j hj]
          · simp [hja, hag j hj]
        | cx c a =>
          simp only [AG.step]
          by_cases hja : j = a
          · subst hja; simp [hag j hj, hag c hg.1]
          · simp [hja, hag j hj]
        | ccx c1 c2 a =>
          simp only [AG.step]
          by_cases hja : j = a
          · subst hja; simp [hag j hj, hag c1 hg.1, hag c2 hg.2.1]
          · simp [hja, hag j hj]
    rw [hstep fwd.reverse htrev (run mid (run fwd σ)) (run fwd σ) hmid_out i hi,
        run_reverse hvf]

/-! ### 3.1 Input clamping (`clampPairG`) -/

/-- Clamped modulus `safeM M = if 2 ≤ M then M else 2`. -/
def safeM (M : Nat) : Nat := if 2 ≤ M then M else 2

/-- Clamped base/residue `safeA M a = if a < safeM M then a else 0`. -/
def safeA (M a : Nat) : Nat := if a < safeM M then a else 0

theorem safeM_ge_two (M : Nat) : 2 ≤ safeM M := by unfold safeM; split <;> omega
theorem safeM_le (M w : Nat) (hw : 1 ≤ w) (hM : M ≤ 2 ^ w) : safeM M ≤ 2 ^ w := by
  unfold safeM; split
  · exact hM
  · have : 2 ^ 1 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
    omega
theorem safeA_lt (M a : Nat) : safeA M a < safeM M := by
  unfold safeA; split
  · assumption
  · have := safeM_ge_two M; omega
theorem safeM_eq_of_ge {M : Nat} (h : 2 ≤ M) : safeM M = M := by simp [safeM, h]
theorem safeA_eq_of_lt {M a : Nat} (hM : 2 ≤ M) (ha : a < M) : safeA M a = a := by
  simp [safeA, safeM, hM, ha]

def clampOffC2 (_w : Nat) : Nat := 0
def clampOffG1 (w : Nat) : Nat := w + 1
def clampOffSn (w : Nat) : Nat := (w + 1) + geqSize (w + 1)
def clampOffG2 (w : Nat) : Nat := 2 * (w + 1) + geqSize (w + 1)
def clampOffSa (w : Nat) : Nat := 2 * (w + 1) + 2 * geqSize (w + 1)
def clampPairSize (w : Nat) : Nat := 3 * (w + 1) + 2 * geqSize (w + 1)

def clampPairFwdG (Nb Ab w p : Nat) : List AG :=
  let c2 := p + clampOffC2 w
  let g1 := p + clampOffG1 w
  let fM := g1 + 2 * (w + 1)
  let sn := p + clampOffSn w
  let g2 := p + clampOffG2 w
  let fGE := g2 + 2 * (w + 1)
  let sa := p + clampOffSa w
  [AG.x (c2 + 1)] ++
  geqG Nb c2 (w + 1) g1 ++
  ccopyG fM Nb sn (w + 1) ++
  [AG.x fM, AG.cx fM (sn + 1), AG.x fM] ++
  geqG Ab sn (w + 1) g2 ++
  [AG.x fGE] ++ ccopyG fGE Ab sa (w + 1) ++ [AG.x fGE]

/-- **Clean-ancilla input clamping:** XORs `safeM (val σ Nb (w + 1))` into `OutN` and
    `safeA (val σ Nb (w + 1)) (val σ Ab (w + 1))` into `OutA`, restoring all workspace to `false`. -/
def clampPairG (Nb Ab OutN OutA w p : Nat) : List AG :=
  let fwd := clampPairFwdG Nb Ab w p
  fwd ++ (copyG (p + clampOffSn w) OutN (w + 1) ++ copyG (p + clampOffSa w) OutA (w + 1)) ++ fwd.reverse

theorem clampPairSize_le (w : Nat) : clampPairSize w ≤ 10 * (w + 1) + 2 := by
  unfold clampPairSize geqSize; omega

theorem length_clampPairFwdG_le (Nb Ab w p : Nat) :
    (clampPairFwdG Nb Ab w p).length ≤ 20 * (w + 1) + 10 := by
  unfold clampPairFwdG geqG
  simp only [List.length_append, List.length_cons, List.length_nil,
    length_copyG, length_notG, length_addG, length_ccopyG]
  omega

theorem length_clampPairG_poly (Nb Ab OutN OutA w p : Nat) :
    (clampPairG Nb Ab OutN OutA w p).length ≤ 42 * (w + 1) + 20 := by
  unfold clampPairG
  simp only [List.length_append, List.length_reverse, length_copyG]
  have hf := length_clampPairFwdG_le Nb Ab w p
  omega

theorem clampPairFwdG_writes (Nb Ab w p : Nat) (hw : 1 ≤ w) :
    WritesIn (fun i => p ≤ i ∧ i < p + clampPairSize w) (clampPairFwdG Nb Ab w p) := by
  unfold clampPairFwdG
  refine writes_append (writes_append (writes_append (writes_append (writes_append
    (writes_append (writes_append ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · intro g hg; simp at hg; subst hg; simp only [AG.tgt, clampOffC2, clampPairSize, geqSize]; omega
  · exact writes_mono (fun i hi => by
      simp only [clampOffG1, clampPairSize, geqSize] at hi ⊢; omega)
      (geqG_writes Nb (p + clampOffC2 w) (w + 1) (p + clampOffG1 w))
  · exact writes_mono (fun i hi => by
      simp only [clampOffSn, clampPairSize, geqSize] at hi ⊢; omega)
      (ccopyG_writes (p + clampOffG1 w + 2 * (w + 1)) Nb (p + clampOffSn w) (w + 1))
  · intro g hg; simp at hg
    rcases hg with rfl | rfl | rfl <;>
      simp only [AG.tgt, clampOffG1, clampOffSn, clampPairSize, geqSize] <;> omega
  · exact writes_mono (fun i hi => by
      simp only [clampOffG2, clampPairSize, geqSize] at hi ⊢; omega)
      (geqG_writes Ab (p + clampOffSn w) (w + 1) (p + clampOffG2 w))
  · intro g hg; simp at hg; subst hg
    simp only [AG.tgt, clampOffG2, clampPairSize, geqSize]; omega
  · exact writes_mono (fun i hi => by
      simp only [clampOffSa, clampPairSize, geqSize] at hi ⊢; omega)
      (ccopyG_writes (p + clampOffG2 w + 2 * (w + 1)) Ab (p + clampOffSa w) (w + 1))
  · intro g hg; simp at hg; subst hg
    simp only [AG.tgt, clampOffG2, clampPairSize, geqSize]; omega

theorem clampPairFwdG_touch (Nb Ab w p : Nat) (hw : 1 ≤ w) :
    Touch (fun i => (p ≤ i ∧ i < p + clampPairSize w) ∨
      (Nb ≤ i ∧ i < Nb + (w + 1)) ∨ (Ab ≤ i ∧ i < Ab + (w + 1))) (clampPairFwdG Nb Ab w p) := by
  unfold clampPairFwdG
  refine touch_append (touch_append (touch_append (touch_append (touch_append
    (touch_append (touch_append ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · intro g hg; simp at hg; subst hg; left; unfold clampOffC2 clampPairSize geqSize; omega
  · exact touch_mono (fun i hi => by
      simp only [clampOffC2, clampOffG1, clampPairSize, geqSize] at hi ⊢
      rcases hi with h | h | h
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl h)
      · exact Or.inl (by omega))
      (geqG_touch Nb (p + clampOffC2 w) (w + 1) (p + clampOffG1 w))
  · exact touch_mono (fun i hi => by
      simp only [clampOffG1, clampOffSn, clampPairSize, geqSize] at hi ⊢
      rcases hi with h | h | h
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl h)
      · exact Or.inl (by omega))
      (ccopyG_touch (p + clampOffG1 w + 2 * (w + 1)) Nb (p + clampOffSn w) (w + 1))
  · intro g hg; simp at hg
    rcases hg with rfl | rfl | rfl
    · left; unfold clampOffG1 clampPairSize geqSize; omega
    · refine ⟨Or.inl (by unfold clampOffG1 clampPairSize geqSize; omega),
              Or.inl (by unfold clampOffSn clampPairSize geqSize; omega)⟩
    · left; unfold clampOffG1 clampPairSize geqSize; omega
  · exact touch_mono (fun i hi => by
      simp only [clampOffSn, clampOffG2, clampPairSize, geqSize] at hi ⊢
      rcases hi with h | h | h
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inr h)
      · exact Or.inl (by omega))
      (geqG_touch Ab (p + clampOffSn w) (w + 1) (p + clampOffG2 w))
  · intro g hg; simp at hg; subst hg; left; unfold clampOffG2 clampPairSize geqSize; omega
  · exact touch_mono (fun i hi => by
      simp only [clampOffG2, clampOffSa, clampPairSize, geqSize] at hi ⊢
      rcases hi with h | h | h
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inr h)
      · exact Or.inl (by omega))
      (ccopyG_touch (p + clampOffG2 w + 2 * (w + 1)) Ab (p + clampOffSa w) (w + 1))
  · intro g hg; simp at hg; subst hg; left; unfold clampOffG2 clampPairSize geqSize; omega

theorem clampPairFwdG_valid (Nb Ab w p : Nat) (hw : 1 ≤ w)
    (hN : Out Nb (w + 1) p (clampPairSize w)) (hA : Out Ab (w + 1) p (clampPairSize w)) :
    Valid (clampPairFwdG Nb Ab w p) := by
  unfold clampPairFwdG
  unfold Out clampPairSize clampOffC2 clampOffG1 clampOffSn clampOffG2 clampOffSa geqSize at *
  refine valid_append (valid_append (valid_append (valid_append (valid_append
    (valid_append (valid_append ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · intro g hg; simp at hg; subst hg; trivial
  · exact geqG_valid _ _ _ _ (by unfold Out geqSize; omega) (by unfold Out geqSize; omega)
  · exact ccopyG_valid _ _ _ _ (by omega) (by omega)
  · intro g hg; simp at hg; rcases hg with rfl | rfl | rfl <;> simp [AG.ok] <;> omega
  · exact geqG_valid _ _ _ _ (by unfold Out geqSize; omega) (by unfold Out geqSize; omega)
  · intro g hg; simp at hg; subst hg; trivial
  · exact ccopyG_valid _ _ _ _ (by omega) (by omega)
  · intro g hg; simp at hg; subst hg; trivial

theorem clampPairG_valid (Nb Ab OutN OutA w p : Nat) (hw : 1 ≤ w)
    (hN : Out Nb (w + 1) p (clampPairSize w)) (hA : Out Ab (w + 1) p (clampPairSize w))
    (hON : Out OutN (w + 1) p (clampPairSize w)) (hOA : Out OutA (w + 1) p (clampPairSize w)) :
    Valid (clampPairG Nb Ab OutN OutA w p) := by
  unfold clampPairG
  have hvf := clampPairFwdG_valid Nb Ab w p hw hN hA
  unfold Out clampPairSize clampOffSn clampOffSa geqSize at *
  refine valid_append (valid_append hvf (valid_append ?_ ?_)) (valid_reverse hvf)
  · exact copyG_valid _ _ _ (by omega)
  · exact copyG_valid _ _ _ (by omega)

theorem clampPairG_touch (Nb Ab OutN OutA w p : Nat) (hw : 1 ≤ w) :
    Touch (fun i => (p ≤ i ∧ i < p + clampPairSize w) ∨
      (Nb ≤ i ∧ i < Nb + (w + 1)) ∨ (Ab ≤ i ∧ i < Ab + (w + 1)) ∨
      (OutN ≤ i ∧ i < OutN + (w + 1)) ∨ (OutA ≤ i ∧ i < OutA + (w + 1)))
      (clampPairG Nb Ab OutN OutA w p) := by
  unfold clampPairG
  have htf : Touch (fun i => (p ≤ i ∧ i < p + clampPairSize w) ∨
      (Nb ≤ i ∧ i < Nb + (w + 1)) ∨ (Ab ≤ i ∧ i < Ab + (w + 1)) ∨
      (OutN ≤ i ∧ i < OutN + (w + 1)) ∨ (OutA ≤ i ∧ i < OutA + (w + 1)))
      (clampPairFwdG Nb Ab w p) :=
    touch_mono (fun i hi => by
      rcases hi with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))) (clampPairFwdG_touch Nb Ab w p hw)
  have ht1 : Touch (fun i => (p ≤ i ∧ i < p + clampPairSize w) ∨
      (Nb ≤ i ∧ i < Nb + (w + 1)) ∨ (Ab ≤ i ∧ i < Ab + (w + 1)) ∨
      (OutN ≤ i ∧ i < OutN + (w + 1)) ∨ (OutA ≤ i ∧ i < OutA + (w + 1)))
      (copyG (p + clampOffSn w) OutN (w + 1)) :=
    touch_mono (fun i hi => by
      simp only [clampOffSn, clampPairSize, geqSize] at hi ⊢
      rcases hi with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inr (Or.inr (Or.inl h))))
      (copyG_touch (p + clampOffSn w) OutN (w + 1))
  have ht2 : Touch (fun i => (p ≤ i ∧ i < p + clampPairSize w) ∨
      (Nb ≤ i ∧ i < Nb + (w + 1)) ∨ (Ab ≤ i ∧ i < Ab + (w + 1)) ∨
      (OutN ≤ i ∧ i < OutN + (w + 1)) ∨ (OutA ≤ i ∧ i < OutA + (w + 1)))
      (copyG (p + clampOffSa w) OutA (w + 1)) :=
    touch_mono (fun i hi => by
      simp only [clampOffSa, clampPairSize, geqSize] at hi ⊢
      rcases hi with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inr (Or.inr (Or.inr h))))
      (copyG_touch (p + clampOffSa w) OutA (w + 1))
  exact touch_append (touch_append htf (touch_append ht1 ht2)) (touch_reverse htf)

/-- Prefix of `clampPairFwdG` that writes `safeM` into `sn`. -/
private def clampPairSnG (Nb w p : Nat) : List AG :=
  let c2 := p + clampOffC2 w
  let g1 := p + clampOffG1 w
  let fM := g1 + 2 * (w + 1)
  let sn := p + clampOffSn w
  [AG.x (c2 + 1)] ++
  geqG Nb c2 (w + 1) g1 ++
  ccopyG fM Nb sn (w + 1) ++
  [AG.x fM, AG.cx fM (sn + 1), AG.x fM]

/-- Suffix of `clampPairFwdG` that writes `safeA` into `sa`. -/
private def clampPairSaG (Ab w p : Nat) : List AG :=
  let sn := p + clampOffSn w
  let g2 := p + clampOffG2 w
  let fGE := g2 + 2 * (w + 1)
  let sa := p + clampOffSa w
  geqG Ab sn (w + 1) g2 ++
  [AG.x fGE] ++
  ccopyG fGE Ab sa (w + 1) ++
  [AG.x fGE]

private theorem clampPairFwdG_eq_sn_sa (Nb Ab w p : Nat) :
    clampPairFwdG Nb Ab w p = clampPairSnG Nb w p ++ clampPairSaG Ab w p := by
  simp [clampPairFwdG, clampPairSnG, clampPairSaG, List.append_assoc]

/-- After the `safeM` half of `clampPairFwdG`. -/
private theorem clampPairFwd_sn (Nb Ab w p : Nat) (hw : 1 ≤ w)
    (hN : Out Nb (w + 1) p (clampPairSize w)) (hA : Out Ab (w + 1) p (clampPairSize w))
    (σ : Asg) (hz : ∀ i, p ≤ i → i < p + clampPairSize w → σ i = false) :
    let M := val σ Nb (w + 1)
    let a := val σ Ab (w + 1)
    let sn := p + clampOffSn w
    let g2 := p + clampOffG2 w
    val (run (clampPairSnG Nb w p) σ) sn (w + 1) = safeM M ∧
    (∀ i, ¬ (p ≤ i ∧ i < g2) → run (clampPairSnG Nb w p) σ i = σ i) ∧
    val (run (clampPairSnG Nb w p) σ) Ab (w + 1) = a ∧
    (∀ i, g2 ≤ i → i < g2 + geqSize (w + 1) → run (clampPairSnG Nb w p) σ i = false) := by
  intro M a sn g2
  unfold clampPairSnG
  simp only [run_append]
  set c2 := p + clampOffC2 w
  set g1 := p + clampOffG1 w
  set fM := g1 + 2 * (w + 1)
  have hc2_eq : c2 = p := by simp [c2, clampOffC2]
  have hg1_eq : g1 = p + (w + 1) := rfl
  have hsn_eq : sn = p + ((w + 1) + geqSize (w + 1)) := rfl
  have hg2_eq : g2 = p + (2 * (w + 1) + geqSize (w + 1)) := rfl
  unfold Out clampPairSize geqSize at *
  set σ1 := run [AG.x (c2 + 1)] σ
  have hσ1 : ∀ i, σ1 i = if i = c2 + 1 then !σ i else σ i := by
    intro i; simp [σ1, run, AG.step]
  have hc2_val : val σ1 c2 (w + 1) = 2 := by
    have hbits : ∀ k < w + 1, σ1 (c2 + k) = natBit 2 k := by
      intro k hk
      rw [hσ1 (c2 + k), hz (c2 + k) (by omega) (by omega)]
      by_cases hk1 : k = 1
      · subst hk1; simp [natBit]
      · simp only [show ¬ (c2 + k = c2 + 1) by omega, ↓reduceIte]
        cases k with
        | zero => rfl
        | succ k' =>
          cases k' with
          | zero => omega
          | succ k'' =>
            unfold natBit
            have hdiv : 2 / 2 ^ (k'' + 2) = 0 :=
              Nat.div_eq_of_lt (by
                have : 2 ^ 2 ≤ 2 ^ (k'' + 2) := Nat.pow_le_pow_right (by decide) (by omega)
                omega)
            rw [hdiv]; rfl
    rw [val_natBit (w + 1) c2 2 σ1 hbits]
    have hpow : 2 < 2 ^ (w + 1) := by
      have : 2 ^ 2 ≤ 2 ^ (w + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    exact Nat.mod_eq_of_lt hpow
  have hN1 : val σ1 Nb (w + 1) = M := val_congr (fun i hi1 hi2 => by rw [hσ1 i]; simp [show i ≠ c2 + 1 by omega])
  have hgeq1 := geq_spec Nb c2 (w + 1) g1 σ1
    (by unfold Out geqSize; simp only [g1, clampOffG1]; omega)
    (by unfold Out geqSize; simp only [c2, g1, clampOffC2, clampOffG1]; omega)
    (fun i hi1 hi2 => by rw [hσ1 i]; simp [show i ≠ c2 + 1 by simp only [c2, g1, clampOffC2, clampOffG1] at hi1 ⊢; omega, hz i (by simp only [g1, clampOffG1] at hi1; omega) (by simp only [g1, clampOffG1, geqSize] at hi2; omega)])
  generalize hσ2_def : run (geqG Nb c2 (w + 1) g1) σ1 = σ2 at hgeq1
  have hσ2_fr : ∀ i, ¬ (g1 ≤ i ∧ i < g1 + geqSize (w + 1)) → σ2 i = σ1 i := hgeq1.1
  have hfM2 : σ2 fM = decide (2 ≤ M) := by
    have := hgeq1.2.1; rw [hc2_val, hN1] at this; exact this
  have hN2 : val σ2 Nb (w + 1) = M := by
    rw [← hN1]; exact val_congr (fun i hi1 hi2 => hσ2_fr i (by unfold geqSize; omega))
  have hsn2_z : ∀ i, sn ≤ i → i < sn + (w + 1) → σ2 i = false := by
    intro i hi1 hi2
    rw [hσ2_fr i (by unfold geqSize; omega), hσ1 i]
    simp [show i ≠ c2 + 1 by omega, hz i (by omega) (by omega)]
  have hcc1 := ccopyG_spec fM Nb sn (w + 1) (by omega) (by omega) σ2
  generalize hσ3_def : run (ccopyG fM Nb sn (w + 1)) σ2 = σ3 at hcc1
  have hσ4_eq : ∀ i, run [AG.x fM, AG.cx fM (sn + 1), AG.x fM] σ3 i =
      if i = sn + 1 then σ3 (sn + 1) ^^ !σ3 fM else σ3 i := by
    intro i
    have hne1 : sn + 1 ≠ fM := by omega
    simp only [run, List.foldl_cons, List.foldl_nil, AG.step]
    by_cases hf : i = fM
    · subst hf; simp [hne1.symm]
    · by_cases hs : i = sn + 1
      · subst hs; simp [hf]
      · simp [hf, hs]
  generalize hσ4_def : run [AG.x fM, AG.cx fM (sn + 1), AG.x fM] σ3 = σ4' at hσ4_eq
  have hsn4_val : val σ4' sn (w + 1) = safeM M := by
    have hσ4_at : ∀ i, sn ≤ i → i < sn + (w + 1) →
        σ4' i = if i = sn + 1 then σ3 (sn + 1) ^^ !σ3 fM else σ3 i := fun i _ _ => hσ4_eq i
    have hfM3 : σ3 fM = decide (2 ≤ M) := by
      rw [hcc1 fM]; simp [show ¬ (sn ≤ fM ∧ fM < sn + (w + 1)) by omega, hfM2]
    by_cases h2 : 2 ≤ M
    · have hbits : ∀ k < w + 1, σ4' (sn + k) = σ2 (Nb + k) := by
        intro k hk
        have hcc_k : σ3 (sn + k) = σ2 (Nb + k) := by
          rw [hcc1 (sn + k)]
          simp only [show sn ≤ sn + k ∧ sn + k < sn + (w + 1) by omega, and_self, ↓reduceIte,
            hsn2_z (sn + k) (by omega) (by omega), Bool.false_xor, hfM2, decide_eq_true h2,
            Bool.true_and, show sn + k - sn = k by omega]
        rw [hσ4_at (sn + k) (by omega) (by omega), hfM3, decide_eq_true h2]
        simp only [Bool.not_true, Bool.xor_false]
        by_cases hk1 : sn + k = sn + 1
        · simp only [hk1, ↓reduceIte]; rw [← hk1, hcc_k]
        · simp only [hk1, ↓reduceIte, hcc_k]
      rw [safeM_eq_of_ge h2, ← hN2]
      exact val_of_bits hbits
    · have hbits : ∀ k < w + 1, σ4' (sn + k) = natBit 2 k := by
        intro k hk
        rw [hσ4_at (sn + k) (by omega) (by omega), hfM3]
        have h3k : σ3 (sn + k) = false := by
          rw [hcc1 (sn + k)]
          simp only [show sn ≤ sn + k ∧ sn + k < sn + (w + 1) by omega, and_self, ↓reduceIte,
            hsn2_z (sn + k) (by omega) (by omega), hfM2, decide_eq_false h2, Bool.false_and,
            Bool.false_xor]
        by_cases hk1 : k = 1
        · subst hk1; simp [h2, h3k, natBit]
        · simp only [show ¬ (sn + k = sn + 1) by omega, ↓reduceIte, h3k]
          cases k with
          | zero => rfl
          | succ k' =>
            cases k' with
            | zero => omega
            | succ k'' =>
              unfold natBit
              have hdiv : 2 / 2 ^ (k'' + 2) = 0 :=
                Nat.div_eq_of_lt (by
                  have : 2 ^ 2 ≤ 2 ^ (k'' + 2) := Nat.pow_le_pow_right (by decide) (by omega)
                  omega)
              rw [hdiv]; rfl
      rw [show safeM M = 2 by simp [safeM, h2]]
      rw [val_natBit (w + 1) sn 2 σ4' hbits]
      have hpow : 2 < 2 ^ (w + 1) := by
        have : 2 ^ 2 ≤ 2 ^ (w + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      exact Nat.mod_eq_of_lt hpow
  have hσ4_outside : ∀ i, ¬ (p ≤ i ∧ i < g2) → σ4' i = σ i := by
    intro i hi
    have hne_fM : i ≠ fM := by omega
    have hne_sn1 : i ≠ sn + 1 := by omega
    have h4 : σ4' i = σ3 i := by rw [hσ4_eq i]; simp [hne_sn1]
    have h3 : σ3 i = σ2 i := by rw [hcc1 i]; simp [show ¬ (sn ≤ i ∧ i < sn + (w + 1)) by omega]
    have h2 : σ2 i = σ1 i := hσ2_fr i (by unfold geqSize; omega)
    have h1 : σ1 i = σ i := by rw [hσ1 i]; simp [show i ≠ c2 + 1 by omega]
    rw [h4, h3, h2, h1]
  have hA4 : val σ4' Ab (w + 1) = a := val_congr (fun i hi1 hi2 => hσ4_outside i (by omega))
  have hz_g2 : ∀ i, g2 ≤ i → i < g2 + geqSize (w + 1) → σ4' i = false := fun i hi1 hi2 => by
    rw [hσ4_outside i (by simp only [g2, clampOffG2, geqSize] at hi1; omega),
        hz i (by simp only [g2, clampOffG2, geqSize] at hi1; omega)
             (by simp only [g2, clampOffG2, geqSize] at hi2; omega)]
  exact ⟨hsn4_val, hσ4_outside, hA4, hz_g2⟩

/-- After the `safeA` half of `clampPairFwdG`. -/
private theorem clampPairFwd_sa (Nb Ab w p : Nat) (hw : 1 ≤ w)
    (hN : Out Nb (w + 1) p (clampPairSize w)) (hA : Out Ab (w + 1) p (clampPairSize w))
    (σ : Asg) (hz : ∀ i, p ≤ i → i < p + clampPairSize w → σ i = false) :
    let M := val σ Nb (w + 1)
    let a := val σ Ab (w + 1)
    let sn := p + clampOffSn w
    let sa := p + clampOffSa w
    val (run (clampPairSaG Ab w p) (run (clampPairSnG Nb w p) σ)) sn (w + 1) = safeM M ∧
    val (run (clampPairSaG Ab w p) (run (clampPairSnG Nb w p) σ)) sa (w + 1) = safeA M a := by
  intro M a sn sa
  obtain ⟨hsn4_val, hσ4_outside, hA4, hz_g2⟩ :=
    clampPairFwd_sn Nb Ab w p hw hN hA σ hz
  set σ4 := run (clampPairSnG Nb w p) σ
  have hsn4_val : val σ4 sn (w + 1) = safeM M := hsn4_val
  have hσ4_outside : ∀ i, ¬ (p ≤ i ∧ i < p + clampOffG2 w) → σ4 i = σ i := hσ4_outside
  have hA4 : val σ4 Ab (w + 1) = a := hA4
  have hz_g2 : ∀ i, p + clampOffG2 w ≤ i → i < p + clampOffG2 w + geqSize (w + 1) → σ4 i = false := hz_g2
  unfold clampPairSaG
  simp only [run_append]
  set g2 := p + clampOffG2 w
  set fGE := g2 + 2 * (w + 1)
  have hsn_eq : sn = p + ((w + 1) + geqSize (w + 1)) := rfl
  have hg2_eq : g2 = p + (2 * (w + 1) + geqSize (w + 1)) := rfl
  have hsa_eq : sa = p + (2 * (w + 1) + 2 * geqSize (w + 1)) := rfl
  unfold Out clampPairSize geqSize at *
  have hAb_g2 : Out Ab (w + 1) g2 (geqSize (w + 1)) := by simp only [Out, g2, clampOffG2, geqSize]; omega
  have hsn_g2 : Out sn (w + 1) g2 (geqSize (w + 1)) := by simp only [Out, sn, g2, clampOffSn, clampOffG2, geqSize]; omega
  have hgeq2 := geq_spec Ab sn (w + 1) g2 σ4 hAb_g2 hsn_g2 hz_g2
  generalize hσ5_def : run (geqG Ab sn (w + 1) g2) σ4 = σ5 at hgeq2
  have hσ5_fr : ∀ i, ¬ (g2 ≤ i ∧ i < g2 + geqSize (w + 1)) → σ5 i = σ4 i := hgeq2.1
  have hfGE5 : σ5 fGE = decide (safeM M ≤ a) := by
    have := hgeq2.2.1; rw [hsn4_val, hA4] at this; exact this
  have hsn5_val : val σ5 sn (w + 1) = safeM M := by
    rw [← hsn4_val]; exact val_congr (fun i hi1 hi2 => hσ5_fr i (by unfold geqSize; omega))
  have hA5 : val σ5 Ab (w + 1) = a := by
    rw [← hA4]; exact val_congr (fun i hi1 hi2 => hσ5_fr i (by unfold geqSize; omega))
  have hsa5_z : ∀ i, sa ≤ i → i < sa + (w + 1) → σ5 i = false := by
    intro i hi1 hi2
    rw [hσ5_fr i (by unfold geqSize; omega), hσ4_outside i (by omega), hz i (by omega) (by omega)]
  have hσ6_eq : ∀ i, run [AG.x fGE] σ5 i = if i = fGE then !σ5 i else σ5 i := fun i => by simp [run, AG.step]
  generalize hσ6_def : run [AG.x fGE] σ5 = σ6 at hσ6_eq
  have hdisj1 : Ab + (w + 1) ≤ sa ∨ sa + (w + 1) ≤ Ab := by
    have : sa = p + (2 * (w + 1) + 2 * (3 * (w + 1) + 1)) := hsa_eq
    rcases hA with h | h
    · left; omega
    · right; omega
  have hdisj2 : fGE < sa ∨ sa + (w + 1) ≤ fGE := by
    have : fGE = g2 + 2 * (w + 1) := rfl
    left; omega
  have hcc2 := ccopyG_spec fGE Ab sa (w + 1) hdisj1 hdisj2 σ6
  generalize hσ7_def : run (ccopyG fGE Ab sa (w + 1)) σ6 = σ7 at hcc2
  set σ8' := run [AG.x fGE] σ7
  have hsn8 : val σ8' sn (w + 1) = safeM M := by
    rw [← hsn5_val]
    apply val_congr; intro i hi1 hi2
    have h8 : σ8' i = σ7 i := by simp only [σ8', run, List.foldl_cons, List.foldl_nil, AG.step, show i ≠ fGE by omega, ite_false]
    have h7 : σ7 i = σ6 i := by rw [hcc2 i]; simp only [show ¬ (sa ≤ i ∧ i < sa + (w + 1)) by omega, ite_false]
    have h6 : σ6 i = σ5 i := by rw [hσ6_eq i]; simp [show i ≠ fGE by omega]
    rw [h8, h7, h6]
  have hsa8 : val σ8' sa (w + 1) = safeA M a := by
    have hfGE6 : σ6 fGE = decide (a < safeM M) := by
      rw [hσ6_eq fGE]; simp only [↓reduceIte, hfGE5]
      by_cases hlt : a < safeM M
      · simp [hlt, show ¬ (safeM M ≤ a) by omega]
      · simp [hlt, show safeM M ≤ a by omega]
    by_cases hlt : a < safeM M
    · rw [show safeA M a = a by simp [safeA, hlt], ← hA5]
      apply val_of_bits; intro k hk
      have h8 : σ8' (sa + k) = σ7 (sa + k) := by
        simp only [σ8', run, List.foldl_cons, List.foldl_nil, AG.step, show sa + k ≠ fGE by omega, ite_false]
      have h6_sa : σ6 (sa + k) = false := by
        rw [hσ6_eq (sa + k)]; simp [show sa + k ≠ fGE by omega, hsa5_z (sa + k) (by omega) (by omega)]
      have h7 : σ7 (sa + k) = σ6 (Ab + k) := by
        rw [hcc2 (sa + k)]
        simp only [show sa ≤ sa + k ∧ sa + k < sa + (w + 1) by omega, and_self, ↓reduceIte,
          h6_sa, Bool.false_xor, hfGE6, decide_eq_true hlt, Bool.true_and, show sa + k - sa = k by omega]
      have h6 : σ6 (Ab + k) = σ5 (Ab + k) := by
        rw [hσ6_eq (Ab + k)]; simp [show Ab + k ≠ fGE by omega]
      rw [h8, h7, h6]
    · rw [show safeA M a = 0 by simp [safeA, hlt]]
      apply val_zero; intro i hi1 hi2
      have h8 : σ8' i = σ7 i := by
        simp only [σ8', run, List.foldl_cons, List.foldl_nil, AG.step, show i ≠ fGE by omega, ite_false]
      have h6_i : σ6 i = false := by
        rw [hσ6_eq i]; simp [show i ≠ fGE by omega, hsa5_z i hi1 hi2]
      have h7 : σ7 i = false := by
        rw [hcc2 i]
        simp only [hi1, hi2, and_self, ↓reduceIte, h6_i, hfGE6, decide_eq_false hlt, Bool.false_and, Bool.false_xor]
      rw [h8, h7]
  exact ⟨hsn8, hsa8⟩

theorem clampPairG_spec (Nb Ab OutN OutA w p : Nat) (hw : 1 ≤ w)
    (hN : Out Nb (w + 1) p (clampPairSize w)) (hA : Out Ab (w + 1) p (clampPairSize w))
    (hON : Out OutN (w + 1) p (clampPairSize w)) (hOA : Out OutA (w + 1) p (clampPairSize w))
    (hON_N : OutN + (w + 1) ≤ Nb ∨ Nb + (w + 1) ≤ OutN)
    (hON_A : OutN + (w + 1) ≤ Ab ∨ Ab + (w + 1) ≤ OutN)
    (hOA_N : OutA + (w + 1) ≤ Nb ∨ Nb + (w + 1) ≤ OutA)
    (hOA_A : OutA + (w + 1) ≤ Ab ∨ Ab + (w + 1) ≤ OutA)
    (hON_OA : OutN + (w + 1) ≤ OutA ∨ OutA + (w + 1) ≤ OutN)
    (σ : Asg) (hz : ∀ i, p ≤ i → i < p + clampPairSize w → σ i = false) :
    let M := val σ Nb (w + 1)
    let a := val σ Ab (w + 1)
    run (clampPairG Nb Ab OutN OutA w p) σ = fun i =>
      if OutN ≤ i ∧ i < OutN + (w + 1) then σ i ^^ natBit (safeM M) (i - OutN)
      else if OutA ≤ i ∧ i < OutA + (w + 1) then σ i ^^ natBit (safeA M a) (i - OutA)
      else σ i := by
  intro M a
  set fwd := clampPairFwdG Nb Ab w p
  set mid := copyG (p + clampOffSn w) OutN (w + 1) ++ copyG (p + clampOffSa w) OutA (w + 1)
  have hvf := clampPairFwdG_valid Nb Ab w p hw hN hA
  have htf : Touch (fun i => ¬ ((OutN ≤ i ∧ i < OutN + (w + 1)) ∨ (OutA ≤ i ∧ i < OutA + (w + 1)))) fwd :=
    touch_mono (fun i hi => by
      unfold Out at hON hOA
      rcases hi with h | h | h <;> omega) (clampPairFwdG_touch Nb Ab w p hw)
  have hwm : WritesIn (fun i => (OutN ≤ i ∧ i < OutN + (w + 1)) ∨ (OutA ≤ i ∧ i < OutA + (w + 1))) mid :=
    writes_append
      (writes_mono (fun _ h => Or.inl h) (copyG_writes _ _ _))
      (writes_mono (fun _ h => Or.inr h) (copyG_writes _ _ _))
  have hben := run_bennett_disjoint (σ := σ) fwd mid hvf htf
    (fun i hi => run_frame hwm (run fwd σ) hi)
  have hassoc : clampPairG Nb Ab OutN OutA w p = fwd ++ mid ++ fwd.reverse := rfl
  rw [hassoc, hben]
  have hfwd_vals : val (run fwd σ) (p + clampOffSn w) (w + 1) = safeM M ∧
                   val (run fwd σ) (p + clampOffSa w) (w + 1) = safeA M a := by
    have hsplit : run fwd σ =
        run (clampPairSaG Ab w p) (run (clampPairSnG Nb w p) σ) := by
      simp only [fwd, clampPairFwdG_eq_sn_sa, run_append]
    rw [hsplit]
    exact clampPairFwd_sa Nb Ab w p hw hN hA σ hz
  funext i
  have hmid_spec : ∀ j, run mid (run fwd σ) j =
      if OutN ≤ j ∧ j < OutN + (w + 1) then σ j ^^ natBit (safeM M) (j - OutN)
      else if OutA ≤ j ∧ j < OutA + (w + 1) then σ j ^^ natBit (safeA M a) (j - OutA)
      else run fwd σ j := by
    intro j
    simp only [mid, run_append]
    rw [copyG_spec (p + clampOffSa w) OutA (w + 1) (by simp only [Out, clampPairSize, clampOffSa, geqSize] at hOA ⊢; omega)]
    rw [copyG_spec (p + clampOffSn w) OutN (w + 1) (by simp only [Out, clampPairSize, clampOffSn, geqSize] at hON ⊢; omega)]
    have hfr_ON : ∀ x, OutN ≤ x → x < OutN + (w + 1) → run fwd σ x = σ x := fun x hx1 hx2 =>
      run_frame (clampPairFwdG_writes Nb Ab w p hw) σ (by unfold Out at hON; omega)
    have hfr_OA : ∀ x, OutA ≤ x → x < OutA + (w + 1) → run fwd σ x = σ x := fun x hx1 hx2 =>
      run_frame (clampPairFwdG_writes Nb Ab w p hw) σ (by unfold Out at hOA; omega)
    by_cases h1 : OutN ≤ j ∧ j < OutN + (w + 1)
    · have h2 : ¬ (OutA ≤ j ∧ j < OutA + (w + 1)) := by omega
      simp only [h1, h2, and_self, ↓reduceIte]
      rw [hfr_ON j h1.1 h1.2, ← hfwd_vals.1]
      congr 1
      exact (val_bit_rs (run fwd σ) (p + clampOffSn w) (w + 1) (j - OutN) (by omega)).symm
    · by_cases h2 : OutA ≤ j ∧ j < OutA + (w + 1)
      · simp only [h1, h2, and_self, ↓reduceIte]
        have hnot_ON : ¬ (OutN ≤ p + clampOffSa w + (j - OutA) ∧ p + clampOffSa w + (j - OutA) < OutN + (w + 1)) := by
          simp only [Out, clampPairSize, clampOffSa, geqSize] at hON ⊢; omega
        rw [copyG_spec (p + clampOffSn w) OutN (w + 1) (by simp only [Out, clampPairSize, clampOffSn, geqSize] at hON ⊢; omega)]
        simp only [hnot_ON, ↓reduceIte]
        rw [hfr_OA j h2.1 h2.2, ← hfwd_vals.2]
        congr 1
        exact (val_bit_rs (run fwd σ) (p + clampOffSa w) (w + 1) (j - OutA) (by omega)).symm
      · simp only [h1, h2, ↓reduceIte]
  by_cases h1 : OutN ≤ i ∧ i < OutN + (w + 1)
  · simp only [h1, true_or, ↓reduceIte, hmid_spec i, and_self]
  · by_cases h2 : OutA ≤ i ∧ i < OutA + (w + 1)
    · simp only [h1, h2, or_true, ↓reduceIte, hmid_spec i, and_self]
    · simp only [h1, h2, or_self, ↓reduceIte]

/-! ### 3.2 Clean-ancilla Shor half-order GCD (`shorHalfGcdCleanG`) & CF candidate (`cfCandCleanG`) -/

def shgOffY (_w : Nat) : Nat := 0
def shgOffYm1 (w : Nat) : Nat := w + 1
def shgOffSub (w : Nat) : Nat := 2 * (w + 1)
def shgSubSize (w : Nat) : Nat := mpSize w w + dec1Size w + gcdSize w
def shorHalfGcdSize (w : Nat) : Nat := 2 * (w + 1) + shgSubSize w

/-- Clean-ancilla `Nat.gcd M (a ^ (r / 2) % M - 1)` XORed into `Gb` (width `w + 1`). -/
def shorHalfGcdCleanG (Mb Ab Rb Gb w p : Nat) : List AG :=
  let yb := p + shgOffY w
  let ym1 := p + shgOffYm1 w
  let sub := p + shgOffSub w
  modPowCleanG Ab (Rb + 1) Mb yb w w sub ++
  dec1CleanG yb ym1 w sub ++
  gcdCleanG ym1 Mb Gb w sub ++
  dec1CleanG yb ym1 w sub ++
  modPowCleanG Ab (Rb + 1) Mb yb w w sub

theorem shorHalfGcdSize_le (w : Nat) : shorHalfGcdSize w ≤ 160 * (w + 1) ^ 3 := by
  unfold shorHalfGcdSize shgSubSize
  have hmp := mpSize_le w w
  have hdec := dec1Size_le w
  have hgcd := gcdSize_le w
  have hlin : w + 1 ≤ (w + 1) ^ 3 := by
    have h1 : 1 ≤ (w + 1) ^ 2 := Nat.one_le_pow 2 (w + 1) (Nat.succ_pos w)
    calc w + 1 = (w + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ (w + 1) * (w + 1) ^ 2 := Nat.mul_le_mul_left _ h1
      _ = (w + 1) ^ 3 := by rw [Nat.mul_comm]; rfl
  have hmul : (w + 1) * (w + 1) ^ 2 = (w + 1) ^ 3 := by rw [Nat.mul_comm]; rfl
  rw [show 40 * (w + 1) * (w + 1) ^ 2 = 40 * ((w + 1) * (w + 1) ^ 2) by rw [Nat.mul_assoc], hmul] at hmp
  omega

theorem length_shorHalfGcdCleanG_poly (Mb Ab Rb Gb w p : Nat) :
    (shorHalfGcdCleanG Mb Ab Rb Gb w p).length ≤ 7000 * (w + 1) ^ 3 := by
  unfold shorHalfGcdCleanG
  simp only [List.length_append]
  have hmp := length_modPowCleanG_poly Ab (Rb + 1) Mb (p + shgOffY w) w w (p + shgOffSub w)
  have hdec := length_dec1CleanG_poly (p + shgOffY w) (p + shgOffYm1 w) w (p + shgOffSub w)
  have hgcd := length_gcdCleanG_poly (p + shgOffYm1 w) Mb Gb w (p + shgOffSub w)
  have hlin : w + 1 ≤ (w + 1) ^ 3 := by
    have h1 : 1 ≤ (w + 1) ^ 2 := Nat.one_le_pow 2 (w + 1) (Nat.succ_pos w)
    calc w + 1 = (w + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ (w + 1) * (w + 1) ^ 2 := Nat.mul_le_mul_left _ h1
      _ = (w + 1) ^ 3 := by rw [Nat.mul_comm]; rfl
  have hsq : (w + 1) ^ 2 ≤ (w + 1) ^ 3 := by
    calc (w + 1) ^ 2 = (w + 1) ^ 2 * 1 := (Nat.mul_one _).symm
      _ ≤ (w + 1) ^ 2 * (w + 1) := Nat.mul_le_mul_left _ (Nat.succ_pos w)
  have h1 : 1 ≤ (w + 1) ^ 3 := Nat.le_trans (Nat.succ_pos w) hlin
  have hmul : 200 * (w + 1) * (w + 1) ^ 2 = 200 * (w + 1) ^ 3 := by
    rw [Nat.mul_assoc, Nat.mul_comm (w + 1)]; rfl
  rw [hmul] at hmp
  omega

theorem shorHalfGcdCleanG_valid (Mb Ab Rb Gb w p : Nat)
    (hM : Out Mb (w + 1) p (shorHalfGcdSize w)) (hA : Out Ab (w + 1) p (shorHalfGcdSize w))
    (hR : Out Rb (w + 1) p (shorHalfGcdSize w)) (hG : Out Gb (w + 1) p (shorHalfGcdSize w))
    (hMG : Mb + (w + 1) ≤ Gb ∨ Gb + (w + 1) ≤ Mb) :
    Valid (shorHalfGcdCleanG Mb Ab Rb Gb w p) := by
  unfold shorHalfGcdCleanG
  have hm1 : mpSize w w ≤ shgSubSize w := by unfold shgSubSize; omega
  have hm2 : dec1Size w ≤ shgSubSize w := by unfold shgSubSize; omega
  have hm3 : gcdSize w ≤ shgSubSize w := by unfold shgSubSize; omega
  unfold Out shorHalfGcdSize shgOffY shgOffYm1 shgOffSub at *
  have hv1 := modPowCleanG_valid Ab (Rb + 1) Mb (p + 0) w w (p + 2 * (w + 1))
    (by unfold Out; omega) (by unfold Out; omega) (by unfold Out; omega) (by unfold Out; omega)
  have hv2 := dec1CleanG_valid (p + 0) (p + (w + 1)) w (p + 2 * (w + 1))
    (by unfold Out; omega) (by unfold Out; omega)
  have hv3 := gcdCleanG_valid (p + (w + 1)) Mb Gb w (p + 2 * (w + 1))
    (by unfold Out; omega) (by unfold Out; omega) (by unfold Out; omega) (by omega)
  exact valid_append (valid_append (valid_append (valid_append hv1 hv2) hv3) hv2) hv1

theorem shorHalfGcdCleanG_touch (Mb Ab Rb Gb w p : Nat) :
    Touch (fun i => (p ≤ i ∧ i < p + shorHalfGcdSize w) ∨
      (Mb ≤ i ∧ i < Mb + (w + 1)) ∨ (Ab ≤ i ∧ i < Ab + (w + 1)) ∨
      (Rb ≤ i ∧ i < Rb + (w + 1)) ∨ (Gb ≤ i ∧ i < Gb + (w + 1)))
      (shorHalfGcdCleanG Mb Ab Rb Gb w p) := by
  unfold shorHalfGcdCleanG
  have hm1 : mpSize w w ≤ shgSubSize w := by unfold shgSubSize; omega
  have hm2 : dec1Size w ≤ shgSubSize w := by unfold shgSubSize; omega
  have hm3 : gcdSize w ≤ shgSubSize w := by unfold shgSubSize; omega
  let P : Nat → Prop := fun i => (p ≤ i ∧ i < p + shorHalfGcdSize w) ∨
      (Mb ≤ i ∧ i < Mb + (w + 1)) ∨ (Ab ≤ i ∧ i < Ab + (w + 1)) ∨
      (Rb ≤ i ∧ i < Rb + (w + 1)) ∨ (Gb ≤ i ∧ i < Gb + (w + 1))
  have ht1 : Touch P (modPowCleanG Ab (Rb + 1) Mb (p + shgOffY w) w w (p + shgOffSub w)) :=
    touch_mono (fun i hi => by
      dsimp only [P]; unfold shorHalfGcdSize; unfold shgOffY shgOffSub at hi
      rcases hi with h | h | h | h | h
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
      · exact Or.inr (Or.inl h)
      · exact Or.inl (by omega))
      (modPowCleanG_touch Ab (Rb + 1) Mb (p + shgOffY w) w w (p + shgOffSub w))
  have ht2 : Touch P (dec1CleanG (p + shgOffY w) (p + shgOffYm1 w) w (p + shgOffSub w)) :=
    touch_mono (fun i hi => by
      dsimp only [P]; unfold shorHalfGcdSize; unfold shgOffY shgOffYm1 shgOffSub at hi
      rcases hi with h | h | h <;> exact Or.inl (by omega))
      (dec1CleanG_touch (p + shgOffY w) (p + shgOffYm1 w) w (p + shgOffSub w))
  have ht3 : Touch P (gcdCleanG (p + shgOffYm1 w) Mb Gb w (p + shgOffSub w)) :=
    touch_mono (fun i hi => by
      dsimp only [P]; unfold shorHalfGcdSize; unfold shgOffYm1 shgOffSub at hi
      rcases hi with h | h | h | h
      · exact Or.inl (by omega)
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr (Or.inr h))))
      (gcdCleanG_touch (p + shgOffYm1 w) Mb Gb w (p + shgOffSub w))
  exact touch_append (touch_append (touch_append (touch_append ht1 ht2) ht3) ht2) ht1

theorem shorHalfGcdCleanG_spec (Mb Ab Rb Gb w p : Nat) (σ : Asg)
    (hM : Out Mb (w + 1) p (shorHalfGcdSize w)) (hA : Out Ab (w + 1) p (shorHalfGcdSize w))
    (hR : Out Rb (w + 1) p (shorHalfGcdSize w)) (hG : Out Gb (w + 1) p (shorHalfGcdSize w))
    (hMG : Mb + (w + 1) ≤ Gb ∨ Gb + (w + 1) ≤ Mb)
    (hAG : Ab + (w + 1) ≤ Gb ∨ Gb + (w + 1) ≤ Ab)
    (hRG : Rb + (w + 1) ≤ Gb ∨ Gb + (w + 1) ≤ Rb)
    (hz : ∀ i, p ≤ i → i < p + shorHalfGcdSize w → σ i = false)
    (hM2 : 2 ≤ val σ Mb (w + 1)) (hMw : val σ Mb (w + 1) ≤ 2 ^ w)
    (ha : val σ Ab (w + 1) < val σ Mb (w + 1)) :
    let M := val σ Mb (w + 1)
    let a := val σ Ab (w + 1)
    let r := val σ Rb (w + 1)
    let g := Nat.gcd M (a ^ (r / 2) % M - 1)
    run (shorHalfGcdCleanG Mb Ab Rb Gb w p) σ = fun i =>
      if Gb ≤ i ∧ i < Gb + (w + 1) then σ i ^^ natBit g (i - Gb) else σ i := by
  intro M a r g
  unfold shorHalfGcdCleanG
  simp only [run_append]
  unfold Out shorHalfGcdSize shgSubSize shgOffY shgOffYm1 shgOffSub at *
  set yb := p + 0
  set ym1 := p + (w + 1)
  set sub := p + 2 * (w + 1)
  have h1 := modPowCleanG_spec Ab (Rb + 1) Mb yb w w sub σ
    (by unfold Out; omega) (by unfold Out; omega) (by unfold Out; omega) (by unfold Out; omega)
    (by omega) (by omega) (by omega)
    (fun i hi1 hi2 => hz i (by omega) (by omega)) hM2 hMw ha
  set σ1 := run (modPowCleanG Ab (Rb + 1) Mb yb w w sub) σ
  have hσ1 : ∀ i, σ1 i = if yb ≤ i ∧ i < yb + (w + 1) then σ i ^^ natBit (a ^ (r / 2) % M) (i - yb) else σ i := by
    intro i; have := congrFun h1 i; rw [val_shift1 σ Rb w] at this; exact this
  have hy_lt : a ^ (r / 2) % M < 2 ^ (w + 1) :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (Nat.le_trans hMw (by rw [Nat.pow_succ]; have := Nat.two_pow_pos w; omega))
  have hy_val : val σ1 yb (w + 1) = a ^ (r / 2) % M := by
    rw [val_natBit (w + 1) yb (a ^ (r / 2) % M) σ1 (fun k hk => by
      rw [hσ1 (yb + k)]
      simp only [show yb ≤ yb + k ∧ yb + k < yb + (w + 1) by omega, and_self, ↓reduceIte,
        hz (yb + k) (by omega) (by omega), Bool.false_xor, show yb + k - yb = k by omega])]
    exact Nat.mod_eq_of_lt hy_lt
  have h2 := dec1CleanG_spec yb ym1 w sub σ1 (by unfold Out; omega) (by unfold Out; omega) (by omega)
    (fun i hi1 hi2 => by rw [hσ1 i]; simp [show ¬ (yb ≤ i ∧ i < yb + (w + 1)) by omega, hz i (by omega) (by omega)])
  set σ2 := run (dec1CleanG yb ym1 w sub) σ1
  have hσ2 : ∀ i, σ2 i = if ym1 ≤ i ∧ i < ym1 + (w + 1) then σ1 i ^^ natBit (a ^ (r / 2) % M - 1) (i - ym1) else σ1 i := by
    intro i; have := congrFun h2 i; rw [hy_val] at this; exact this
  have hym1_lt : a ^ (r / 2) % M - 1 < M := by
    have := Nat.mod_lt (a ^ (r / 2)) (by omega : 0 < M); omega
  have hym1_val : val σ2 ym1 (w + 1) = a ^ (r / 2) % M - 1 := by
    rw [val_natBit (w + 1) ym1 (a ^ (r / 2) % M - 1) σ2 (fun k hk => by
      rw [hσ2 (ym1 + k)]
      simp only [show ym1 ≤ ym1 + k ∧ ym1 + k < ym1 + (w + 1) by omega, and_self, ↓reduceIte,
        hσ1 (ym1 + k), show ¬ (yb ≤ ym1 + k ∧ ym1 + k < yb + (w + 1)) by omega,
        hz (ym1 + k) (by omega) (by omega), Bool.false_xor, show ym1 + k - ym1 = k by omega])]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hym1_lt (Nat.le_trans hMw (by rw [Nat.pow_succ]; have := Nat.two_pow_pos w; omega)))
  have hM2_2 : val σ2 Mb (w + 1) = M := val_congr (fun i hi1 hi2 => by
    rw [hσ2 i]; simp [show ¬ (ym1 ≤ i ∧ i < ym1 + (w + 1)) by omega, hσ1 i,
      show ¬ (yb ≤ i ∧ i < yb + (w + 1)) by omega])
  have h3 := gcdCleanG_spec ym1 Mb Gb w sub σ2
    (by unfold Out; omega) (by unfold Out; omega) (by unfold Out; omega)
    (by omega) (by omega) hMG
    (fun i hi1 hi2 => by
      rw [hσ2 i]; simp [show ¬ (ym1 ≤ i ∧ i < ym1 + (w + 1)) by omega, hσ1 i,
        show ¬ (yb ≤ i ∧ i < yb + (w + 1)) by omega, hz i (by omega) (by omega)])
    (by rw [hM2_2]; exact hM2) (by rw [hM2_2]; exact hMw) (by rw [hym1_val, hM2_2]; exact hym1_lt)
  set σ3 := run (gcdCleanG ym1 Mb Gb w sub) σ2
  have hσ3 : ∀ i, σ3 i = if Gb ≤ i ∧ i < Gb + (w + 1) then σ2 i ^^ natBit g (i - Gb) else σ2 i := by
    intro i; have := congrFun h3 i; rw [hM2_2, hym1_val] at this; exact this
  have hy_val3 : val σ3 yb (w + 1) = a ^ (r / 2) % M := by
    rw [← hy_val]; exact val_congr (fun i hi1 hi2 => by
      rw [hσ3 i]; simp [show ¬ (Gb ≤ i ∧ i < Gb + (w + 1)) by omega, hσ2 i,
        show ¬ (ym1 ≤ i ∧ i < ym1 + (w + 1)) by omega])
  have h4 := dec1CleanG_spec yb ym1 w sub σ3 (by unfold Out; omega) (by unfold Out; omega) (by omega)
    (fun i hi1 hi2 => by
      rw [hσ3 i]; simp [show ¬ (Gb ≤ i ∧ i < Gb + (w + 1)) by omega, hσ2 i,
        show ¬ (ym1 ≤ i ∧ i < ym1 + (w + 1)) by omega, hσ1 i,
        show ¬ (yb ≤ i ∧ i < yb + (w + 1)) by omega, hz i (by omega) (by omega)])
  set σ4 := run (dec1CleanG yb ym1 w sub) σ3
  have hσ4 : ∀ i, σ4 i = if ym1 ≤ i ∧ i < ym1 + (w + 1) then σ3 i ^^ natBit (a ^ (r / 2) % M - 1) (i - ym1) else σ3 i := by
    intro i; have := congrFun h4 i; rw [hy_val3] at this; exact this
  have hM4 : val σ4 Mb (w + 1) = M := val_congr (fun i hi1 hi2 => by
    rw [hσ4 i]; simp [show ¬ (ym1 ≤ i ∧ i < ym1 + (w + 1)) by omega, hσ3 i,
      show ¬ (Gb ≤ i ∧ i < Gb + (w + 1)) by omega, hσ2 i, hσ1 i,
      show ¬ (yb ≤ i ∧ i < yb + (w + 1)) by omega])
  have hA4 : val σ4 Ab (w + 1) = a := val_congr (fun i hi1 hi2 => by
    rw [hσ4 i]; simp [show ¬ (ym1 ≤ i ∧ i < ym1 + (w + 1)) by omega, hσ3 i,
      show ¬ (Gb ≤ i ∧ i < Gb + (w + 1)) by omega, hσ2 i, hσ1 i,
      show ¬ (yb ≤ i ∧ i < yb + (w + 1)) by omega])
  have hR4 : val σ4 (Rb + 1) w = r / 2 := by
    rw [← val_shift1 σ Rb w]
    exact val_congr (fun i hi1 hi2 => by
      rw [hσ4 i]; simp [show ¬ (ym1 ≤ i ∧ i < ym1 + (w + 1)) by omega, hσ3 i,
        show ¬ (Gb ≤ i ∧ i < Gb + (w + 1)) by omega, hσ2 i, hσ1 i,
        show ¬ (yb ≤ i ∧ i < yb + (w + 1)) by omega])
  have h5 := modPowCleanG_spec Ab (Rb + 1) Mb yb w w sub σ4
    (by unfold Out; omega) (by unfold Out; omega) (by unfold Out; omega) (by unfold Out; omega)
    (by omega) (by omega) (by omega)
    (fun i hi1 hi2 => by
      rw [hσ4 i]; simp [show ¬ (ym1 ≤ i ∧ i < ym1 + (w + 1)) by omega, hσ3 i,
        show ¬ (Gb ≤ i ∧ i < Gb + (w + 1)) by omega, hσ2 i, hσ1 i,
        show ¬ (yb ≤ i ∧ i < yb + (w + 1)) by omega, hz i (by omega) (by omega)])
    (by rw [hM4]; exact hM2) (by rw [hM4]; exact hMw) (by rw [hA4, hM4]; exact ha)
  funext i
  have hσ5 := congrFun h5 i
  rw [hM4, hA4, hR4] at hσ5
  rw [hσ5]
  by_cases hG_i : Gb ≤ i ∧ i < Gb + (w + 1)
  · simp only [hG_i, and_self, ↓reduceIte, show ¬ (yb ≤ i ∧ i < yb + (w + 1)) by omega,
      hσ4 i, show ¬ (ym1 ≤ i ∧ i < ym1 + (w + 1)) by omega, hσ3 i, hσ2 i, hσ1 i]
  · simp only [hG_i, ↓reduceIte]
    by_cases hyb_i : yb ≤ i ∧ i < yb + (w + 1)
    · simp only [hyb_i, and_self, ↓reduceIte, hσ4 i, show ¬ (ym1 ≤ i ∧ i < ym1 + (w + 1)) by omega,
        hσ3 i, hG_i, hσ2 i, hσ1 i]
      cases σ i <;> cases natBit (a ^ (r / 2) % M) (i - yb) <;> rfl
    · simp only [hyb_i, ↓reduceIte]
      by_cases hym1_i : ym1 ≤ i ∧ i < ym1 + (w + 1)
      · simp only [hσ4 i, hym1_i, and_self, ↓reduceIte, hσ3 i, hG_i, hσ2 i, hσ1 i, hyb_i]
        cases σ i <;> cases natBit (a ^ (r / 2) % M - 1) (i - ym1) <;> rfl
      · simp only [hσ4 i, hym1_i, ↓reduceIte, hσ3 i, hG_i, hσ2 i, hσ1 i, hyb_i]

/-- Workspace size of `cfCandCleanG`. -/
def cfCandSize (w t : Nat) : Nat := (w + 1) + (cfSize w t + shorHalfGcdSize w)

/-- Clean-ancilla `cfCandDiv M a Q c t` XORed into `Gb` (width `w + 1`). -/
def cfCandCleanG (Mb Ab Cb Qb Gb w t p : Nat) : List AG :=
  let rb := p
  let sub := p + (w + 1)
  cfDenomCleanG Cb Qb rb w t sub ++
  shorHalfGcdCleanG Mb Ab rb Gb w sub ++
  cfDenomCleanG Cb Qb rb w t sub

theorem cfCandSize_mono (w t1 t2 : Nat) (h : t1 ≤ t2) : cfCandSize w t1 ≤ cfCandSize w t2 := by
  unfold cfCandSize cfSize
  have := Nat.mul_le_mul_right (euSize w) h
  omega

theorem length_cfCandCleanG_poly (Mb Ab Cb Qb Gb w t p : Nat) :
    (cfCandCleanG Mb Ab Cb Qb Gb w t p).length ≤ (1600 * t + 8800) * (w + 1) ^ 3 := by
  unfold cfCandCleanG
  simp only [List.length_append]
  have hcf := length_cfDenomCleanG_poly Cb Qb p w t (p + (w + 1))
  have hsh := length_shorHalfGcdCleanG_poly Mb Ab p Gb w (p + (w + 1))
  have hsq : (w + 1) ^ 2 ≤ (w + 1) ^ 3 := by
    calc (w + 1) ^ 2 = (w + 1) ^ 2 * 1 := (Nat.mul_one _).symm
      _ ≤ (w + 1) ^ 2 * (w + 1) := Nat.mul_le_mul_left _ (Nat.succ_pos w)
  have hlin : w + 1 ≤ (w + 1) ^ 3 := by
    have h1 : 1 ≤ (w + 1) ^ 2 := Nat.one_le_pow 2 (w + 1) (Nat.succ_pos w)
    calc w + 1 = (w + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ (w + 1) * (w + 1) ^ 2 := Nat.mul_le_mul_left _ h1
      _ = (w + 1) ^ 3 := by rw [Nat.mul_comm]; rfl
  have h1 : 1 ≤ (w + 1) ^ 3 := Nat.le_trans (Nat.succ_pos w) hlin
  have ht2 : (t + 1) * (w + 1) ^ 2 ≤ (t + 1) * (w + 1) ^ 3 := Nat.mul_le_mul_left (t + 1) hsq
  have h800 : 800 * (t + 1) * (w + 1) ^ 2 ≤ 800 * (t + 1) * (w + 1) ^ 3 := by
    rw [Nat.mul_assoc, Nat.mul_assoc]; exact Nat.mul_le_mul_left 800 ht2
  have h800_exp : 800 * (t + 1) * (w + 1) ^ 3 = 800 * (t * (w + 1) ^ 3) + 800 * (w + 1) ^ 3 := by
    rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.mul_assoc]
  have hmul : (1600 * t + 8800) * (w + 1) ^ 3 = 1600 * (t * (w + 1) ^ 3) + 8800 * (w + 1) ^ 3 := by
    rw [Nat.add_mul, Nat.mul_assoc]
  omega

theorem cfCandCleanG_valid (Mb Ab Cb Qb Gb w t p : Nat)
    (hM : Out Mb (w + 1) p (cfCandSize w t)) (hA : Out Ab (w + 1) p (cfCandSize w t))
    (hC : Out Cb (w + 1) p (cfCandSize w t)) (hQ : Out Qb (w + 1) p (cfCandSize w t))
    (hG : Out Gb (w + 1) p (cfCandSize w t))
    (hCQ : Cb + (w + 1) ≤ Qb ∨ Qb + (w + 1) ≤ Cb)
    (hMG : Mb + (w + 1) ≤ Gb ∨ Gb + (w + 1) ≤ Mb) :
    Valid (cfCandCleanG Mb Ab Cb Qb Gb w t p) := by
  unfold cfCandCleanG
  have hm1 : cfSize w t ≤ max (cfSize w t) (shorHalfGcdSize w) := Nat.le_max_left _ _
  have hm2 : shorHalfGcdSize w ≤ max (cfSize w t) (shorHalfGcdSize w) := Nat.le_max_right _ _
  unfold Out cfCandSize at *
  have hv1 := cfDenomCleanG_valid Cb Qb p w t (p + (w + 1))
    (by unfold Out; omega) (by unfold Out; omega) (by unfold Out; omega) hCQ
  have hv2 := shorHalfGcdCleanG_valid Mb Ab p Gb w (p + (w + 1))
    (by unfold Out; omega) (by unfold Out; omega) (by unfold Out; omega) (by unfold Out; omega) hMG
  exact valid_append (valid_append hv1 hv2) hv1

theorem cfCandCleanG_touch (Mb Ab Cb Qb Gb w t p : Nat) :
    Touch (fun i => (p ≤ i ∧ i < p + cfCandSize w t) ∨
      (Mb ≤ i ∧ i < Mb + (w + 1)) ∨ (Ab ≤ i ∧ i < Ab + (w + 1)) ∨
      (Cb ≤ i ∧ i < Cb + (w + 1)) ∨ (Qb ≤ i ∧ i < Qb + (w + 1)) ∨
      (Gb ≤ i ∧ i < Gb + (w + 1))) (cfCandCleanG Mb Ab Cb Qb Gb w t p) := by
  unfold cfCandCleanG
  have hm1 : cfSize w t ≤ max (cfSize w t) (shorHalfGcdSize w) := Nat.le_max_left _ _
  have hm2 : shorHalfGcdSize w ≤ max (cfSize w t) (shorHalfGcdSize w) := Nat.le_max_right _ _
  let P : Nat → Prop := fun i => (p ≤ i ∧ i < p + cfCandSize w t) ∨
      (Mb ≤ i ∧ i < Mb + (w + 1)) ∨ (Ab ≤ i ∧ i < Ab + (w + 1)) ∨
      (Cb ≤ i ∧ i < Cb + (w + 1)) ∨ (Qb ≤ i ∧ i < Qb + (w + 1)) ∨
      (Gb ≤ i ∧ i < Gb + (w + 1))
  have ht1 : Touch P (cfDenomCleanG Cb Qb p w t (p + (w + 1))) :=
    touch_mono (fun i hi => by
      dsimp only [P]; unfold cfCandSize
      rcases hi with h | h | h | h
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inl (by omega)) (cfDenomCleanG_touch Cb Qb p w t (p + (w + 1)))
  have ht2 : Touch P (shorHalfGcdCleanG Mb Ab p Gb w (p + (w + 1))) :=
    touch_mono (fun i hi => by
      dsimp only [P]; unfold cfCandSize
      rcases hi with h | h | h | h | h
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
      (shorHalfGcdCleanG_touch Mb Ab p Gb w (p + (w + 1)))
  exact touch_append (touch_append ht1 ht2) ht1

theorem cfCandCleanG_spec (Mb Ab Cb Qb Gb w t p : Nat) (σ : Asg)
    (hM : Out Mb (w + 1) p (cfCandSize w t)) (hA : Out Ab (w + 1) p (cfCandSize w t))
    (hC : Out Cb (w + 1) p (cfCandSize w t)) (hQ : Out Qb (w + 1) p (cfCandSize w t))
    (hG : Out Gb (w + 1) p (cfCandSize w t))
    (hCQ : Cb + (w + 1) ≤ Qb ∨ Qb + (w + 1) ≤ Cb)
    (hMG : Mb + (w + 1) ≤ Gb ∨ Gb + (w + 1) ≤ Mb)
    (hAG : Ab + (w + 1) ≤ Gb ∨ Gb + (w + 1) ≤ Ab)
    (hCG : Cb + (w + 1) ≤ Gb ∨ Gb + (w + 1) ≤ Cb)
    (hQG : Qb + (w + 1) ≤ Gb ∨ Gb + (w + 1) ≤ Qb)
    (hz : ∀ i, p ≤ i → i < p + cfCandSize w t → σ i = false)
    (hM2 : 2 ≤ val σ Mb (w + 1)) (hMw : val σ Mb (w + 1) ≤ 2 ^ w)
    (ha : val σ Ab (w + 1) < val σ Mb (w + 1))
    (hQ2 : 2 ≤ val σ Qb (w + 1)) (hQw : val σ Qb (w + 1) ≤ 2 ^ w)
    (hc : val σ Cb (w + 1) < val σ Qb (w + 1)) :
    let M := val σ Mb (w + 1)
    let a := val σ Ab (w + 1)
    let Q := val σ Qb (w + 1)
    let c := val σ Cb (w + 1)
    run (cfCandCleanG Mb Ab Cb Qb Gb w t p) σ = fun i =>
      if Gb ≤ i ∧ i < Gb + (w + 1) then σ i ^^ natBit (cfCandDiv M a Q c t) (i - Gb) else σ i := by
  intro M a Q c
  unfold cfCandCleanG
  simp only [run_append]
  have hm1 : cfSize w t ≤ max (cfSize w t) (shorHalfGcdSize w) := Nat.le_max_left _ _
  have hm2 : shorHalfGcdSize w ≤ max (cfSize w t) (shorHalfGcdSize w) := Nat.le_max_right _ _
  unfold Out cfCandSize at *
  set rb := p
  set sub := p + (w + 1)
  have h1 := cfDenomCleanG_spec Cb Qb rb w t sub σ
    (by unfold Out; simp only [sub]; omega) (by unfold Out; simp only [sub]; omega)
    (by unfold Out; simp only [rb, sub]; omega)
    hCQ (by simp only [rb]; omega) (by simp only [rb]; omega)
    (fun i hi1 hi2 => hz i (by simp only [sub] at hi1; omega) (by simp only [sub] at hi2; omega)) hQ2 hQw hc
  set σ1 := run (cfDenomCleanG Cb Qb rb w t sub) σ
  have hσ1 : ∀ i, σ1 i = if rb ≤ i ∧ i < rb + (w + 1) then
      σ i ^^ natBit ((euIter Q t (euStart Q c)).u0) (i - rb) else σ i := fun i => congrFun h1 i
  have hQ2' : 2 ≤ Q := hQ2
  have hc' : c < Q := hc
  have hq_le : (euIter Q t (euStart Q c)).u0 ≤ Q := by
    have hinv := cfInv_iter Q c (Nat.lt_of_lt_of_le (by decide) hQ2') t (euStart Q c)
      (by unfold CFInv euStart; exact ⟨Nat.lt_of_lt_of_le (show 0 < 2 by decide) hQ2',
            Nat.lt_of_lt_of_le (show 1 < 2 by decide) hQ2', Or.inr hc',
            fun _ => ⟨by simp [Nat.mod_eq_of_lt hc'], by simp⟩, fun h => by simp at h⟩)
    exact Nat.le_of_lt hinv.1
  have hq_lt : (euIter Q t (euStart Q c)).u0 < 2 ^ (w + 1) :=
    Nat.lt_of_le_of_lt (Nat.le_trans hq_le hQw) (by rw [Nat.pow_succ]; have := Nat.two_pow_pos w; omega)
  have hr_val : val σ1 rb (w + 1) = (euIter Q t (euStart Q c)).u0 := by
    have hbits : ∀ k, k < w + 1 → σ1 (rb + k) = natBit ((euIter Q t (euStart Q c)).u0) k := by
      intro k hk
      rw [hσ1 (rb + k)]
      simp only [show rb ≤ rb + k ∧ rb + k < rb + (w + 1) by omega, and_self, ↓reduceIte,
        hz (rb + k) (by simp only [rb]; omega) (by simp only [rb]; omega), Bool.false_xor,
        show rb + k - rb = k by omega]
    rw [val_natBit (w + 1) rb _ σ1 hbits]
    exact Nat.mod_eq_of_lt hq_lt
  have hM1 : val σ1 Mb (w + 1) = M := val_congr (fun i hi1 hi2 => by
    rw [hσ1 i]; simp [show ¬ (rb ≤ i ∧ i < rb + (w + 1)) by omega])
  have hA1 : val σ1 Ab (w + 1) = a := val_congr (fun i hi1 hi2 => by
    rw [hσ1 i]; simp [show ¬ (rb ≤ i ∧ i < rb + (w + 1)) by omega])
  have h2 := shorHalfGcdCleanG_spec Mb Ab rb Gb w sub σ1
    (by unfold Out; simp only [sub]; omega) (by unfold Out; simp only [sub]; omega)
    (by unfold Out; simp only [rb, sub]; omega) (by unfold Out; simp only [sub]; omega)
    hMG hAG (by simp only [rb]; omega)
    (fun i hi1 hi2 => by
      rw [hσ1 i]; simp only [sub] at hi1 hi2
      simp [show ¬ (rb ≤ i ∧ i < rb + (w + 1)) by simp only [rb]; omega, hz i (by omega) (by omega)])
    (by rw [hM1]; exact hM2) (by rw [hM1]; exact hMw) (by rw [hA1, hM1]; exact ha)
  set σ2 := run (shorHalfGcdCleanG Mb Ab rb Gb w sub) σ1
  have hσ2 : ∀ i, σ2 i = if Gb ≤ i ∧ i < Gb + (w + 1) then
      σ1 i ^^ natBit (cfCandDiv M a Q c t) (i - Gb) else σ1 i := by
    intro i; have := congrFun h2 i; rw [hM1, hA1, hr_val] at this; exact this
  have hQ2_2 : val σ2 Qb (w + 1) = Q := val_congr (fun i hi1 hi2 => by
    rw [hσ2 i]; simp [show ¬ (Gb ≤ i ∧ i < Gb + (w + 1)) by omega, hσ1 i,
      show ¬ (rb ≤ i ∧ i < rb + (w + 1)) by omega])
  have hC2_2 : val σ2 Cb (w + 1) = c := val_congr (fun i hi1 hi2 => by
    rw [hσ2 i]; simp [show ¬ (Gb ≤ i ∧ i < Gb + (w + 1)) by omega, hσ1 i,
      show ¬ (rb ≤ i ∧ i < rb + (w + 1)) by omega])
  have h3 := cfDenomCleanG_spec Cb Qb rb w t sub σ2
    (by unfold Out; omega) (by unfold Out; omega) (by unfold Out; omega)
    hCQ (by omega) (by omega)
    (fun i hi1 hi2 => by
      rw [hσ2 i]; simp [show ¬ (Gb ≤ i ∧ i < Gb + (w + 1)) by omega, hσ1 i,
        show ¬ (rb ≤ i ∧ i < rb + (w + 1)) by omega, hz i (by omega) (by omega)])
    (by rw [hQ2_2]; exact hQ2) (by rw [hQ2_2]; exact hQw) (by rw [hC2_2, hQ2_2]; exact hc)
  funext i
  have hσ3 := congrFun h3 i
  rw [hQ2_2, hC2_2] at hσ3
  rw [hσ3]
  by_cases hG_i : Gb ≤ i ∧ i < Gb + (w + 1)
  · simp only [hG_i, and_self, ↓reduceIte, show ¬ (rb ≤ i ∧ i < rb + (w + 1)) by omega, hσ2 i, hσ1 i]
  · simp only [hG_i, ↓reduceIte]
    by_cases hrb_i : rb ≤ i ∧ i < rb + (w + 1)
    · simp only [hrb_i, and_self, ↓reduceIte, hσ2 i, hG_i, hσ1 i]
      cases σ i <;> cases natBit ((euIter Q t (euStart Q c)).u0) (i - rb) <;> rfl
    · simp only [hrb_i, ↓reduceIte, hσ2 i, hG_i, hσ1 i]

/-! ### 3.3 First-hit candidate combinator (`tryCandStepG`) & clean-ancilla `divQuotCleanG` -/

def tryCandSize (w : Nat) : Nat := 2 + (divCheckSize w + (w + 1))

/-- Given candidate `Gb` (`g ≤ 2 ^ w`), accumulator `Db` (`acc`), and clean `takeFlag`:
    sets `takeFlag := decide (acc = 0 ∧ isProperDivisor M g)`, XORs `g` into `Db` if `takeFlag`,
    and restores all `tryCandSize w` scratch wires to `false`. -/
def tryCandStepG (Mb Db Gb takeFlag w p : Nat) : List AG :=
  let ok := p
  let z := p + 1
  let sub := p + 2
  divCheckG Mb Mb Gb ok w sub ++
  isZeroG Db z (w + 1) sub ++
  [AG.ccx z ok takeFlag] ++
  isZeroG Db z (w + 1) sub ++
  divCheckG Mb Mb Gb ok w sub ++
  ccopyG takeFlag Gb Db (w + 1)

theorem length_tryCandStepG_poly (Mb Db Gb takeFlag w p : Nat) :
    (tryCandStepG Mb Db Gb takeFlag w p).length ≤ 300 * (w + 1) ^ 2 + 10 := by
  unfold tryCandStepG
  simp only [List.length_append, List.length_cons, List.length_nil, length_ccopyG]
  have hd := length_divCheckG_poly Mb Mb Gb p w (p + 2)
  have hiz := length_isZeroG Db (p + 1) (w + 1) (p + 2)
  have hlin : w + 1 ≤ (w + 1) ^ 2 := by
    rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos w)
  omega

theorem tryCandStepG_valid (Mb Db Gb takeFlag w p : Nat)
    (hM : Out Mb (w + 1) p (tryCandSize w)) (hD : Out Db (w + 1) p (tryCandSize w))
    (hG : Out Gb (w + 1) p (tryCandSize w))
    (htP : takeFlag < p ∨ p + tryCandSize w ≤ takeFlag)
    (hDG : Db + (w + 1) ≤ Gb ∨ Gb + (w + 1) ≤ Db)
    (htD : takeFlag < Db ∨ Db + (w + 1) ≤ takeFlag) :
    Valid (tryCandStepG Mb Db Gb takeFlag w p) := by
  unfold tryCandStepG
  unfold Out tryCandSize at *
  have hv1 := divCheckG_valid Mb Mb Gb p w (p + 2)
    (by unfold Out; omega) (by unfold Out; omega) (by unfold Out; omega) (by omega)
  have hv2 := isZeroG_valid_rs Db (p + 1) (w + 1) (p + 2) (Nat.succ_pos w)
    (by unfold Out; omega) (by omega)
  have hv3 : Valid [AG.ccx (p + 1) p takeFlag] := by
    intro g hg; simp at hg; subst hg; simp only [AG.ok]; omega
  have hv4 := ccopyG_valid takeFlag Gb Db (w + 1) (by omega) htD
  exact valid_append (valid_append (valid_append (valid_append (valid_append hv1 hv2) hv3) hv2) hv1) hv4

theorem tryCandStepG_touch (Mb Db Gb takeFlag w p : Nat) :
    Touch (fun i => (p ≤ i ∧ i < p + tryCandSize w) ∨ i = takeFlag ∨
      (Mb ≤ i ∧ i < Mb + (w + 1)) ∨ (Db ≤ i ∧ i < Db + (w + 1)) ∨
      (Gb ≤ i ∧ i < Gb + (w + 1))) (tryCandStepG Mb Db Gb takeFlag w p) := by
  unfold tryCandStepG
  have ht1 : Touch (fun i => (p ≤ i ∧ i < p + tryCandSize w) ∨ i = takeFlag ∨
      (Mb ≤ i ∧ i < Mb + (w + 1)) ∨ (Db ≤ i ∧ i < Db + (w + 1)) ∨
      (Gb ≤ i ∧ i < Gb + (w + 1))) (divCheckG Mb Mb Gb p w (p + 2)) :=
    touch_mono (fun i hi => by
      unfold tryCandSize
      have hm1 : divCheckSize w ≤ max (divCheckSize w) (w + 1) := Nat.le_max_left _ _
      rcases hi with h | rfl | h | h | h
      · exact Or.inl (by omega)
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))) (divCheckG_touch_rs Mb Mb Gb p w (p + 2))
  have ht2 : Touch (fun i => (p ≤ i ∧ i < p + tryCandSize w) ∨ i = takeFlag ∨
      (Mb ≤ i ∧ i < Mb + (w + 1)) ∨ (Db ≤ i ∧ i < Db + (w + 1)) ∨
      (Gb ≤ i ∧ i < Gb + (w + 1))) (isZeroG Db (p + 1) (w + 1) (p + 2)) :=
    touch_mono (fun i hi => by
      unfold tryCandSize
      have hm2 : w + 1 ≤ max (divCheckSize w) (w + 1) := Nat.le_max_right _ _
      rcases hi with h | h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inl (by omega)
      · exact Or.inl (by omega)) (isZeroG_touch_rs Db (p + 1) (w + 1) (p + 2))
  have ht3 : Touch (fun i => (p ≤ i ∧ i < p + tryCandSize w) ∨ i = takeFlag ∨
      (Mb ≤ i ∧ i < Mb + (w + 1)) ∨ (Db ≤ i ∧ i < Db + (w + 1)) ∨
      (Gb ≤ i ∧ i < Gb + (w + 1))) [AG.ccx (p + 1) p takeFlag] := by
    intro g hg; simp at hg; subst hg
    exact ⟨Or.inl (by unfold tryCandSize; omega), Or.inl (by unfold tryCandSize; omega), Or.inr (Or.inl rfl)⟩
  have ht4 : Touch (fun i => (p ≤ i ∧ i < p + tryCandSize w) ∨ i = takeFlag ∨
      (Mb ≤ i ∧ i < Mb + (w + 1)) ∨ (Db ≤ i ∧ i < Db + (w + 1)) ∨
      (Gb ≤ i ∧ i < Gb + (w + 1))) (ccopyG takeFlag Gb Db (w + 1)) :=
    touch_mono (fun i hi => by
      rcases hi with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))) (ccopyG_touch takeFlag Gb Db (w + 1))
  exact touch_append (touch_append (touch_append (touch_append (touch_append ht1 ht2) ht3) ht2) ht1) ht4

theorem tryCandStepG_spec (Mb Db Gb takeFlag w p : Nat) (hw : 1 ≤ w) (σ : Asg)
    (hM : Out Mb (w + 1) p (tryCandSize w)) (hD : Out Db (w + 1) p (tryCandSize w))
    (hG : Out Gb (w + 1) p (tryCandSize w))
    (htP : takeFlag < p ∨ p + tryCandSize w ≤ takeFlag)
    (htM : takeFlag < Mb ∨ Mb + (w + 1) ≤ takeFlag)
    (htD : takeFlag < Db ∨ Db + (w + 1) ≤ takeFlag)
    (htG : takeFlag < Gb ∨ Gb + (w + 1) ≤ takeFlag)
    (hDG : Db + (w + 1) ≤ Gb ∨ Gb + (w + 1) ≤ Db)
    (hz : ∀ i, p ≤ i → i < p + tryCandSize w → σ i = false)
    (htz : σ takeFlag = false)
    (hgw : val σ Gb (w + 1) ≤ 2 ^ w) :
    let M := val σ Mb (w + 1)
    let acc := val σ Db (w + 1)
    let g := val σ Gb (w + 1)
    let σ' := run (tryCandStepG Mb Db Gb takeFlag w p) σ
    (∀ i, ¬ (Db ≤ i ∧ i < Db + (w + 1)) → i ≠ takeFlag → σ' i = σ i) ∧
    σ' takeFlag = decide (acc = 0 ∧ isProperDivisor M g) ∧
    val σ' Db (w + 1) = pickFirstDiv M acc g := by
  intro M acc g σ'
  have hσ'_eq : σ' = run (ccopyG takeFlag Gb Db (w + 1))
      (run (divCheckG Mb Mb Gb p w (p + 2))
        (run (isZeroG Db (p + 1) (w + 1) (p + 2))
          (run [AG.ccx (p + 1) p takeFlag]
            (run (isZeroG Db (p + 1) (w + 1) (p + 2))
              (run (divCheckG Mb Mb Gb p w (p + 2)) σ))))) := by
    simp only [σ', tryCandStepG, run_append]
  unfold Out tryCandSize at *
  have h1 := divCheckG_spec Mb Mb Gb p w (p + 2) hw
    (by unfold Out; omega) (by unfold Out; omega) (by unfold Out; omega)
    (by omega) (by omega) (by omega) (by omega)
    σ (fun i hi1 hi2 => hz i (by omega) (by omega)) hgw
  set σ1 := run (divCheckG Mb Mb Gb p w (p + 2)) σ
  have hσ1 : ∀ i, σ1 i = if i = p then decide (isProperDivisor M g) else σ i := by
    intro i; have := congrFun h1 i; rw [this]
    by_cases hip : i = p
    · rw [hip]; simp only [↓reduceIte, hz p (Nat.le_refl p) (by omega), Bool.false_xor]
      apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
      exact (isProperDivisor_iff_isDivWitness_self M g).symm
    · simp [hip]
  have hD1 : val σ1 Db (w + 1) = acc := val_congr (fun i hi1 hi2 => by
    rw [hσ1 i]; simp [show i ≠ p by omega])
  have h2 := isZeroG_spec Db (p + 1) (w + 1) (p + 2)
    (by unfold Out; omega) (by omega) (by omega)
    σ1 (fun i hi1 hi2 => by rw [hσ1 i]; simp [show i ≠ p by omega, hz i (by omega) (by omega)])
  set σ2 := run (isZeroG Db (p + 1) (w + 1) (p + 2)) σ1
  have hσ2 : ∀ i, σ2 i = if i = p + 1 then decide (acc = 0) else σ1 i := by
    intro i; have := congrFun h2 i; rw [this, hD1]
    by_cases hip : i = p + 1
    · subst hip; simp only [↓reduceIte, hσ1 (p + 1), show ¬ (p + 1 = p) by omega,
        hz (p + 1) (by omega) (by omega), Bool.false_xor]
    · simp [hip]
  set σ3 := run [AG.ccx (p + 1) p takeFlag] σ2
  have hσ3 : ∀ i, σ3 i = if i = takeFlag then decide (acc = 0 ∧ isProperDivisor M g) else σ2 i := by
    intro i
    simp only [σ3, run, List.foldl_cons, List.foldl_nil, AG.step]
    by_cases hit : i = takeFlag
    · rw [hit]
      simp only [↓reduceIte, hσ2 takeFlag, show ¬ (takeFlag = p + 1) by omega,
        hσ1 takeFlag, show ¬ (takeFlag = p) by omega, htz, Bool.false_xor,
        hσ2 (p + 1), hσ2 p, show ¬ (p = p + 1) by omega, hσ1 p]
      by_cases ha0 : acc = 0 <;> by_cases hpd : isProperDivisor M g <;> simp [ha0, hpd]
    · simp [hit]
  have hD3 : val σ3 Db (w + 1) = acc := val_congr (fun i hi1 hi2 => by
    rw [hσ3 i]; simp [show i ≠ takeFlag by omega, hσ2 i, show i ≠ p + 1 by omega, hσ1 i, show i ≠ p by omega])
  have h4 := isZeroG_spec Db (p + 1) (w + 1) (p + 2)
    (by unfold Out; omega) (by omega) (by omega)
    σ3 (fun i hi1 hi2 => by
      rw [hσ3 i]; simp [show i ≠ takeFlag by omega, hσ2 i, show i ≠ p + 1 by omega, hσ1 i,
        show i ≠ p by omega, hz i (by omega) (by omega)])
  set σ4 := run (isZeroG Db (p + 1) (w + 1) (p + 2)) σ3
  have hσ4 : ∀ i, σ4 i = if i = takeFlag then decide (acc = 0 ∧ isProperDivisor M g)
                         else if i = p then decide (isProperDivisor M g) else σ i := by
    intro i; have := congrFun h4 i; rw [this, hD3]
    by_cases hip1 : i = p + 1
    · subst hip1
      simp only [↓reduceIte, show ¬ (p + 1 = takeFlag) by omega, show ¬ (p + 1 = p) by omega,
        hσ3 (p + 1), hσ2 (p + 1), Bool.xor_self, hz (p + 1) (by omega) (by omega)]
    · simp only [hip1, ↓reduceIte, hσ3 i]
      by_cases hit : i = takeFlag
      · simp [hit]
      · simp only [hit, ↓reduceIte, hσ2 i, hip1, hσ1 i]
  have hM4 : val σ4 Mb (w + 1) = M := val_congr (fun i hi1 hi2 => by
    rw [hσ4 i]; simp [show i ≠ takeFlag by omega, show i ≠ p by omega])
  have hG4 : val σ4 Gb (w + 1) = g := val_congr (fun i hi1 hi2 => by
    rw [hσ4 i]; simp [show i ≠ takeFlag by omega, show i ≠ p by omega])
  have h5 := divCheckG_spec Mb Mb Gb p w (p + 2) hw
    (by unfold Out; omega) (by unfold Out; omega) (by unfold Out; omega)
    (by omega) (by omega) (by omega) (by omega)
    σ4 (fun i hi1 hi2 => by
      rw [hσ4 i]; simp [show i ≠ takeFlag by omega, show i ≠ p by omega, hz i (by omega) (by omega)])
    (by rw [hG4]; exact hgw)
  set σ5 := run (divCheckG Mb Mb Gb p w (p + 2)) σ4
  have hσ5 : ∀ i, σ5 i = if i = takeFlag then decide (acc = 0 ∧ isProperDivisor M g) else σ i := by
    intro i; have := congrFun h5 i; rw [this, hM4, hG4]
    by_cases hip : i = p
    · rw [hip]
      have hiff : decide (2 ≤ g ∧ g ≤ M ∧ g < M ∧ M % g = 0) = decide (isProperDivisor M g) := by
        apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
        exact (isProperDivisor_iff_isDivWitness_self M g).symm
      simp only [↓reduceIte, show ¬ (p = takeFlag) by omega, hσ4 p, hiff, Bool.xor_self,
        hz p (Nat.le_refl p) (by omega)]
    · simp only [hip, ↓reduceIte, hσ4 i]
  have hcc := ccopyG_spec takeFlag Gb Db (w + 1) (by omega) htD σ5
  have hσ'_at : ∀ i, σ' i = if Db ≤ i ∧ i < Db + (w + 1) then
      σ5 i ^^ (σ5 takeFlag && σ5 (Gb + (i - Db))) else σ5 i := by
    intro i; rw [hσ'_eq]; exact hcc i
  refine ⟨?_, ?_, ?_⟩
  · intro i hiD hit
    rw [hσ'_at i]; simp [hiD, hσ5 i, hit]
  · rw [hσ'_at takeFlag]; simp [show ¬ (Db ≤ takeFlag ∧ takeFlag < Db + (w + 1)) by omega, hσ5 takeFlag]
  · by_cases htake : acc = 0 ∧ isProperDivisor M g
    · have hD0 : ∀ k < w + 1, σ (Db + k) = false := by
        intro k hk
        have hbit := val_bit_rs σ Db (w + 1) k hk
        have hacc0 : val σ Db (w + 1) = 0 := htake.1
        rw [hacc0] at hbit
        simpa [natBit] using hbit.symm
      have hbits : ∀ k < w + 1, σ' (Db + k) = σ (Gb + k) := by
        intro k hk
        rw [hσ'_at (Db + k)]
        simp only [show Db ≤ Db + k ∧ Db + k < Db + (w + 1) by omega, and_self, ↓reduceIte,
          hσ5 (Db + k), show Db + k ≠ takeFlag by omega, hD0 k hk, Bool.false_xor,
          hσ5 takeFlag, decide_eq_true htake, Bool.true_and, show Db + k - Db = k by omega,
          hσ5 (Gb + k), show Gb + k ≠ takeFlag by omega]
      rw [val_of_bits hbits]
      simp [pickFirstDiv, htake.1, htake.2, g, M]
    · have hbits : ∀ k < w + 1, σ' (Db + k) = σ (Db + k) := by
        intro k hk
        rw [hσ'_at (Db + k)]
        simp only [show Db ≤ Db + k ∧ Db + k < Db + (w + 1) by omega, and_self, ↓reduceIte,
          hσ5 (Db + k), show Db + k ≠ takeFlag by omega,
          hσ5 takeFlag, decide_eq_false htake, Bool.false_and, Bool.xor_false]
      rw [val_of_bits hbits]
      unfold pickFirstDiv
      by_cases ha0 : acc = 0
      · have hnp : ¬ isProperDivisor M g := fun hp => htake ⟨ha0, hp⟩
        simp [ha0, hnp, acc, M, g]
      · simp [ha0, acc]

/-! ### 3.4 Clean-ancilla quotient (`divQuotCleanG`) -/

def dqOffZ (_w : Nat) : Nat := 0
def dqOffDsafe (_w : Nat) : Nat := 1
def dqOffSub (w : Nat) : Nat := 1 + (w + 1)
def divQuotSize (w : Nat) : Nat := 1 + (w + 1) + ((w + 1) + divSize w (w + 1))

def divQuotFwdG (Mb Db w p : Nat) : List AG :=
  let zf := p + dqOffZ w
  let ds := p + dqOffDsafe w
  let sub := p + dqOffSub w
  isZeroG Db zf (w + 1) sub ++
  copyG Db ds (w + 1) ++
  [AG.cx zf ds] ++
  divG Mb ds w (w + 1) sub

/-- **Clean-ancilla integer quotient:** XORs `if d = 0 then 0 else M / d` into `OutQ`
    (for `d ≤ 2 ^ w`), restoring all workspace wires to `false`. -/
def divQuotCleanG (Mb Db OutQ w p : Nat) : List AG :=
  let fwd := divQuotFwdG Mb Db w p
  let zf := p + dqOffZ w
  let qreg := divQ w (p + dqOffSub w)
  fwd ++ ([AG.x zf] ++ ccopyG zf qreg OutQ (w + 1) ++ [AG.x zf]) ++ fwd.reverse

theorem divQuotSize_le (w : Nat) : divQuotSize w ≤ 15 * (w + 1) ^ 2 := by
  unfold divQuotSize divSize divStepSize
  have hlin : w + 1 ≤ (w + 1) ^ 2 := by
    rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos w)
  have h1 : 1 ≤ (w + 1) ^ 2 := Nat.le_trans (Nat.succ_pos w) hlin
  have hmul : (w + 1) * (5 * (w + 1) + 1) ≤ 6 * (w + 1) ^ 2 := by
    calc (w + 1) * (5 * (w + 1) + 1)
        ≤ (w + 1) * (6 * (w + 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 6 * (w + 1) ^ 2 := by rw [Nat.pow_two, Nat.mul_left_comm]
  omega

theorem length_divQuotCleanG_poly (Mb Db OutQ w p : Nat) :
    (divQuotCleanG Mb Db OutQ w p).length ≤ 45 * (w + 1) ^ 2 + 20 := by
  unfold divQuotCleanG divQuotFwdG divG
  simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil,
    length_copyG, length_ccopyG, length_divLoopG]
  have hiz := length_isZeroG Db (p + dqOffZ w) (w + 1) (p + dqOffSub w)
  have hlin : w + 1 ≤ (w + 1) ^ 2 := by
    rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos w)
  have hdiv : (w + 1) * (11 * w + 15) ≤ 15 * (w + 1) ^ 2 := by
    calc (w + 1) * (11 * w + 15) ≤ (w + 1) * (15 * (w + 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 15 * (w + 1) ^ 2 := by rw [Nat.pow_two, Nat.mul_left_comm]
  omega

theorem divQuotFwdG_touch (Mb Db w p : Nat) :
    Touch (fun i => (p ≤ i ∧ i < p + divQuotSize w) ∨
      (Mb ≤ i ∧ i < Mb + (w + 1)) ∨ (Db ≤ i ∧ i < Db + (w + 1))) (divQuotFwdG Mb Db w p) := by
  unfold divQuotFwdG
  refine touch_append (touch_append (touch_append ?_ ?_) ?_) ?_
  · exact touch_mono (fun i hi => by
      simp only [dqOffZ, dqOffSub, divQuotSize] at hi ⊢
      rcases hi with h | h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inl (by omega)
      · exact Or.inl (by omega)) (isZeroG_touch_rs Db (p + dqOffZ w) (w + 1) (p + dqOffSub w))
  · exact touch_mono (fun i hi => by
      simp only [dqOffDsafe, divQuotSize] at hi ⊢
      rcases hi with h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inl (by omega)) (copyG_touch Db (p + dqOffDsafe w) (w + 1))
  · intro g hg; simp at hg; subst hg
    exact ⟨Or.inl (by unfold dqOffZ divQuotSize; omega), Or.inl (by unfold dqOffDsafe divQuotSize; omega)⟩
  · exact touch_mono (fun i hi => by
      simp only [dqOffDsafe, dqOffSub, divQuotSize] at hi ⊢
      rcases hi with h | h | h
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl h)
      · exact Or.inl (by omega)) (divG_touch Mb (p + dqOffDsafe w) w (w + 1) (p + dqOffSub w))

theorem divQuotFwdG_valid (Mb Db w p : Nat)
    (hM : Out Mb (w + 1) p (divQuotSize w)) (hD : Out Db (w + 1) p (divQuotSize w)) :
    Valid (divQuotFwdG Mb Db w p) := by
  unfold divQuotFwdG
  unfold Out divQuotSize dqOffZ dqOffDsafe dqOffSub at *
  refine valid_append (valid_append (valid_append ?_ ?_) ?_) ?_
  · exact isZeroG_valid_rs _ _ (w + 1) _ (Nat.succ_pos w)
      (by unfold Out; omega) (by omega)
  · exact copyG_valid _ _ _ (by omega)
  · intro g hg; simp at hg; subst hg; simp only [AG.ok]; omega
  · exact divG_valid _ _ _ _ _ (by unfold Out; omega) (by unfold Out; omega)

theorem divQuotCleanG_valid (Mb Db OutQ w p : Nat)
    (hM : Out Mb (w + 1) p (divQuotSize w)) (hD : Out Db (w + 1) p (divQuotSize w))
    (hQ : Out OutQ (w + 1) p (divQuotSize w)) :
    Valid (divQuotCleanG Mb Db OutQ w p) := by
  unfold divQuotCleanG
  have hvf := divQuotFwdG_valid Mb Db w p hM hD
  unfold Out divQuotSize dqOffZ dqOffSub divQ divSize at *
  refine valid_append (valid_append hvf (valid_append (valid_append ?_ ?_) ?_)) (valid_reverse hvf)
  · intro g hg; simp at hg; subst hg; trivial
  · exact ccopyG_valid _ _ _ _ (by omega) (by omega)
  · intro g hg; simp at hg; subst hg; trivial

theorem divQuotCleanG_touch (Mb Db OutQ w p : Nat) :
    Touch (fun i => (p ≤ i ∧ i < p + divQuotSize w) ∨
      (Mb ≤ i ∧ i < Mb + (w + 1)) ∨ (Db ≤ i ∧ i < Db + (w + 1)) ∨
      (OutQ ≤ i ∧ i < OutQ + (w + 1))) (divQuotCleanG Mb Db OutQ w p) := by
  unfold divQuotCleanG
  have htf : Touch (fun i => (p ≤ i ∧ i < p + divQuotSize w) ∨
      (Mb ≤ i ∧ i < Mb + (w + 1)) ∨ (Db ≤ i ∧ i < Db + (w + 1)) ∨
      (OutQ ≤ i ∧ i < OutQ + (w + 1))) (divQuotFwdG Mb Db w p) :=
    touch_mono (fun i hi => by
      rcases hi with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))) (divQuotFwdG_touch Mb Db w p)
  have htm : Touch (fun i => (p ≤ i ∧ i < p + divQuotSize w) ∨
      (Mb ≤ i ∧ i < Mb + (w + 1)) ∨ (Db ≤ i ∧ i < Db + (w + 1)) ∨
      (OutQ ≤ i ∧ i < OutQ + (w + 1)))
      ([AG.x (p + dqOffZ w)] ++ ccopyG (p + dqOffZ w) (divQ w (p + dqOffSub w)) OutQ (w + 1) ++ [AG.x (p + dqOffZ w)]) := by
    refine touch_append (touch_append ?_ ?_) ?_
    · intro g hg; simp at hg; subst hg; exact Or.inl (by unfold dqOffZ divQuotSize; omega)
    · exact touch_mono (fun i hi => by
        simp only [dqOffZ, dqOffSub, divQ, divQuotSize, divSize] at hi ⊢
        rcases hi with rfl | h | h
        · exact Or.inl (by omega)
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inr (Or.inr h)))
        (ccopyG_touch (p + dqOffZ w) (divQ w (p + dqOffSub w)) OutQ (w + 1))
    · intro g hg; simp at hg; subst hg; exact Or.inl (by unfold dqOffZ divQuotSize; omega)
  exact touch_append (touch_append htf htm) (touch_reverse htf)

theorem divQuotCleanG_spec (Mb Db OutQ w p : Nat) (σ : Asg)
    (hM : Out Mb (w + 1) p (divQuotSize w)) (hD : Out Db (w + 1) p (divQuotSize w))
    (hQ : Out OutQ (w + 1) p (divQuotSize w))
    (hQM : OutQ + (w + 1) ≤ Mb ∨ Mb + (w + 1) ≤ OutQ)
    (hQD : OutQ + (w + 1) ≤ Db ∨ Db + (w + 1) ≤ OutQ)
    (hz : ∀ i, p ≤ i → i < p + divQuotSize w → σ i = false)
    (hdw : val σ Db (w + 1) ≤ 2 ^ w) :
    let M := val σ Mb (w + 1)
    let d := val σ Db (w + 1)
    let q := if d = 0 then 0 else M / d
    run (divQuotCleanG Mb Db OutQ w p) σ = fun i =>
      if OutQ ≤ i ∧ i < OutQ + (w + 1) then σ i ^^ natBit q (i - OutQ) else σ i := by
  intro M d q
  set fwd := divQuotFwdG Mb Db w p
  set zf := p + dqOffZ w
  set qreg := divQ w (p + dqOffSub w)
  set mid := [AG.x zf] ++ ccopyG zf qreg OutQ (w + 1) ++ [AG.x zf]
  have hvf := divQuotFwdG_valid Mb Db w p hM hD
  have htf : Touch (fun i => ¬ (OutQ ≤ i ∧ i < OutQ + (w + 1))) fwd :=
    touch_mono (fun i hi => by
      unfold Out at hQ; rcases hi with h | h | h <;> omega) (divQuotFwdG_touch Mb Db w p)
  have hmid_at : ∀ (τ : Asg) (j : Nat), run mid τ j =
      if OutQ ≤ j ∧ j < OutQ + (w + 1) then τ j ^^ (!(τ zf) && τ (qreg + (j - OutQ))) else τ j := by
    intro τ j
    simp only [mid, run_append]
    set τ1 := run [AG.x zf] τ
    have hτ1 : ∀ x, τ1 x = if x = zf then !τ x else τ x := fun x => by simp [τ1, run, AG.step]
    have hcc := ccopyG_spec zf qreg OutQ (w + 1)
      (by unfold Out divQuotSize divSize at hQ; simp only [qreg, dqOffSub, divQ]; omega)
      (by unfold Out divQuotSize at hQ; simp only [zf, dqOffZ]; omega) τ1
    have hzf_ne_Q : ¬ (OutQ ≤ zf ∧ zf < OutQ + (w + 1)) := by
      unfold Out divQuotSize at hQ; simp only [zf, dqOffZ]; omega
    have hzf_ne_qreg : ∀ k < w + 1, qreg + k ≠ zf := by
      intro k hk; simp only [qreg, zf, dqOffZ, dqOffSub, divQ]; omega
    have hlast : ∀ (τ' : Asg) (x : Nat), run [AG.x zf] τ' x = if x = zf then !τ' x else τ' x :=
      fun τ' x => by simp [run, AG.step]
    rw [hlast]
    by_cases hjz : j = zf
    · rw [hjz]
      simp only [↓reduceIte, hzf_ne_Q]
      rw [hcc zf]; simp only [hzf_ne_Q, ↓reduceIte, hτ1 zf, Bool.not_not]
    · simp only [hjz, ↓reduceIte]
      rw [hcc j]
      by_cases hjQ : OutQ ≤ j ∧ j < OutQ + (w + 1)
      · simp only [hjQ, and_self, ↓reduceIte, hτ1 j, hjz, hτ1 zf,
          hτ1 (qreg + (j - OutQ)), hzf_ne_qreg (j - OutQ) (by omega)]
      · simp only [hjQ, ↓reduceIte, hτ1 j, hjz]
  have hben := run_bennett_disjoint (σ := σ) fwd mid hvf htf
    (fun i hi => by rw [hmid_at (run fwd σ) i]; simp [hi])
  have hassoc : divQuotCleanG Mb Db OutQ w p = fwd ++ mid ++ fwd.reverse := rfl
  rw [hassoc, hben]
  -- Compute zf and qreg values after fwd
  have hfwd_spec : run fwd σ zf = decide (d = 0) ∧
      val (run fwd σ) qreg (w + 1) = M / (if d = 0 then 1 else d) ∧
      ∀ j, OutQ ≤ j → j < OutQ + (w + 1) → run fwd σ j = σ j := by
    have hfrQ : ∀ j, OutQ ≤ j → j < OutQ + (w + 1) → run fwd σ j = σ j := fun j hj1 hj2 =>
      run_frame (writes_of_touch htf) σ (fun h => h ⟨hj1, hj2⟩)
    refine ⟨?_, ?_, hfrQ⟩
    · unfold fwd divQuotFwdG
      simp only [run_append]
      unfold Out divQuotSize dqOffZ dqOffDsafe dqOffSub divSize at *
      have h1 := isZeroG_spec Db zf (w + 1) (p + (1 + (w + 1)))
        (by unfold Out; omega) (by simp only [zf, dqOffZ]; omega) (by simp only [zf, dqOffZ]; omega)
        σ (fun i hi1 hi2 => hz i (by omega) (by omega))
      set σ1 := run (isZeroG Db zf (w + 1) (p + (1 + (w + 1)))) σ
      have hσ1 : ∀ i, σ1 i = if i = zf then decide (d = 0) else σ i := by
        intro i; have := congrFun h1 i; rw [this]
        by_cases hiz : i = zf
        · rw [hiz]; simp [hz zf (by simp only [zf, dqOffZ]; omega) (by simp only [zf, dqOffZ]; omega), d]
        · simp [hiz]
      set σ2 := run (copyG Db (p + 1) (w + 1)) σ1
      set σ3 := run [AG.cx zf (p + 1)] σ2
      have hdiv_fr := run_frame (divG_writes Mb (p + 1) w (w + 1) (p + (1 + (w + 1)))) σ3
        (show ¬ (p + (1 + (w + 1)) ≤ zf ∧ zf < p + (1 + (w + 1)) + divSize w (w + 1)) by
          simp only [zf, dqOffZ]; omega)
      exact hdiv_fr.trans (by
        have h3 : σ3 zf = σ2 zf := by simp [σ3, run, AG.step, show zf ≠ p + 1 by simp only [zf, dqOffZ]; omega]
        have h2 : σ2 zf = σ1 zf := by
          dsimp only [σ2]
          rw [copyG_spec Db (p + 1) (w + 1) (by omega) σ1 zf]
          simp [show ¬ (p + 1 ≤ zf ∧ zf < p + 1 + (w + 1)) by simp only [zf, dqOffZ]; omega]
        rw [h3, h2, hσ1 zf]; simp)

    · unfold fwd divQuotFwdG
      simp only [run_append]
      unfold Out divQuotSize dqOffZ dqOffDsafe dqOffSub divSize at *
      have h1 := isZeroG_spec Db zf (w + 1) (p + (1 + (w + 1)))
        (by unfold Out; omega) (by simp only [zf, dqOffZ]; omega) (by simp only [zf, dqOffZ]; omega)
        σ (fun i hi1 hi2 => hz i (by omega) (by omega))
      set σ1 := run (isZeroG Db zf (w + 1) (p + (1 + (w + 1)))) σ
      have hσ1 : ∀ i, σ1 i = if i = zf then decide (d = 0) else σ i := by
        intro i; have := congrFun h1 i; rw [this]
        by_cases hiz : i = zf
        · rw [hiz]; simp [hz zf (by simp only [zf, dqOffZ]; omega) (by simp only [zf, dqOffZ]; omega), d]
        · simp [hiz]
      set σ2 := run (copyG Db (p + 1) (w + 1)) σ1
      have hcc : ∀ i, σ2 i = if p + 1 ≤ i ∧ i < p + 1 + (w + 1) then σ1 i ^^ σ1 (Db + (i - (p + 1))) else σ1 i :=
        copyG_spec Db (p + 1) (w + 1) (by omega) σ1
      set σ3 := run [AG.cx zf (p + 1)] σ2
      have hds_val : val σ3 (p + 1) (w + 1) = if d = 0 then 1 else d := by
        have hzf2 : σ2 zf = decide (d = 0) := by
          rw [hcc zf]; simp [show ¬ (p + 1 ≤ zf ∧ zf < p + 1 + (w + 1)) by simp only [zf, dqOffZ]; omega, hσ1 zf]
        by_cases hd0 : d = 0
        · simp only [hd0, ↓reduceIte]
          have hD0 : ∀ k < w + 1, σ (Db + k) = false := by
            intro k hk; have hbit := val_bit_rs σ Db (w + 1) k hk; have hd0' : val σ Db (w + 1) = 0 := hd0; rw [hd0'] at hbit; simpa [natBit] using hbit.symm
          have hbits : ∀ k < w + 1, σ3 (p + 1 + k) = natBit 1 k := by
            intro k hk
            simp only [σ3, run, List.foldl_cons, List.foldl_nil, AG.step, hzf2, hd0, decide_true]
            have h2k : σ2 (p + 1 + k) = false := by
              rw [hcc (p + 1 + k)]
              simp only [show p + 1 ≤ p + 1 + k ∧ p + 1 + k < p + 1 + (w + 1) by omega, and_self, ↓reduceIte,
                hσ1 (p + 1 + k), show p + 1 + k ≠ zf by simp only [zf, dqOffZ]; omega,
                hz (p + 1 + k) (by omega) (by omega), Bool.false_xor,
                show p + 1 + k - (p + 1) = k by omega, hσ1 (Db + k), show Db + k ≠ zf by simp only [zf, dqOffZ]; omega,
                hD0 k hk]
            cases k with
            | zero => simp [h2k, natBit]
            | succ k' =>
              simp only [show p + 1 + (k' + 1) ≠ p + 1 by omega, ↓reduceIte, h2k]
              unfold natBit
              have hdiv : 1 / 2 ^ (k' + 1) = 0 := Nat.div_eq_of_lt (by
                have : 2 ^ 1 ≤ 2 ^ (k' + 1) := Nat.pow_le_pow_right (by decide) (by omega); omega)
              rw [hdiv]; rfl
          rw [val_natBit (w + 1) (p + 1) 1 σ3 hbits]
          exact Nat.mod_eq_of_lt (by have : 2 ^ 1 ≤ 2 ^ (w + 1) := Nat.pow_le_pow_right (by decide) (by omega); omega)
        · simp only [hd0, ↓reduceIte]
          have hbits : ∀ k < w + 1, σ3 (p + 1 + k) = σ (Db + k) := by
            intro k hk
            simp only [σ3, run, List.foldl_cons, List.foldl_nil, AG.step, hzf2, decide_eq_false hd0,
              Bool.xor_false, ite_self]
            rw [hcc (p + 1 + k)]
            simp only [show p + 1 ≤ p + 1 + k ∧ p + 1 + k < p + 1 + (w + 1) by omega, and_self, ↓reduceIte,
              hσ1 (p + 1 + k), show p + 1 + k ≠ zf by simp only [zf, dqOffZ]; omega,
              hz (p + 1 + k) (by omega) (by omega), Bool.false_xor,
              show p + 1 + k - (p + 1) = k by omega, hσ1 (Db + k), show Db + k ≠ zf by simp only [zf, dqOffZ]; omega]
          exact val_of_bits hbits
      have hM3 : val σ3 Mb (w + 1) = M := val_congr (fun i hi1 hi2 => by
        have h3 : σ3 i = σ2 i := by simp [σ3, run, AG.step, show i ≠ p + 1 by omega]
        have h2 : σ2 i = σ1 i := by rw [hcc i]; simp [show ¬ (p + 1 ≤ i ∧ i < p + 1 + (w + 1)) by omega]
        have h1 : σ1 i = σ i := by rw [hσ1 i]; simp [show i ≠ zf by simp only [zf, dqOffZ]; omega]
        rw [h3, h2, h1])
      have hdiv := div_spec Mb (p + 1) w (w + 1) (p + (1 + (w + 1))) σ3
        (by unfold Out divSize; omega) (by unfold Out divSize; omega)
        (fun i hi1 hi2 => by
          have h3 : σ3 i = σ2 i := by simp [σ3, run, AG.step, show i ≠ p + 1 by omega]
          have h2 : σ2 i = σ1 i := by rw [hcc i]; simp [show ¬ (p + 1 ≤ i ∧ i < p + 1 + (w + 1)) by omega]
          have h1 : σ1 i = σ i := by rw [hσ1 i]; simp [show i ≠ zf by simp only [zf, dqOffZ]; omega]
          rw [h3, h2, h1, hz i (by omega) (by unfold divSize at hi2; omega)])
        (by rw [hds_val]; split <;> omega)
        (by rw [hds_val]; split; exact Nat.one_le_two_pow; exact hdw)
      rw [hM3, hds_val] at hdiv
      exact hdiv.2.2
  funext i
  by_cases hiQ : OutQ ≤ i ∧ i < OutQ + (w + 1)
  · simp only [hiQ, and_self, ↓reduceIte, hmid_at (run fwd σ) i,
      hfwd_spec.2.2 i hiQ.1 hiQ.2, hfwd_spec.1]
    by_cases hd0 : d = 0
    · simp [q, hd0, natBit]
    · simp only [q, hd0, ↓reduceIte]
      congr 1
      have hbit := val_bit_rs (run fwd σ) qreg (w + 1) (i - OutQ) (by omega)
      rw [hfwd_spec.2.1] at hbit
      simpa [hd0] using hbit.symm
  · simp only [hiQ, ↓reduceIte]

/-! ### 3.4 Clean-ancilla single-node divisor extractor (`findSplitDivisorG`) -/

private theorem not_mem_of_disj {A B m n i : Nat}
    (h : A + m ≤ B ∨ B + n ≤ A) (hi1 : A ≤ i) (hi2 : i < A + m) :
    ¬ (B ≤ i ∧ i < B + n) := by rcases h with h | h <;> omega

private theorem not_mem_of_disj_symm {A B m n i : Nat}
    (h : B + n ≤ A ∨ A + m ≤ B) (hi1 : A ≤ i) (hi2 : i < A + m) :
    ¬ (B ≤ i ∧ i < B + n) := by rcases h with h | h <;> omega

private theorem nrSize_mono_e (W e1 e2 : Nat) (h : e1 ≤ e2) :
    nrSize W e1 ≤ nrSize W e2 := by
  unfold nrSize cpLeSize cpChainSize
  have h1 : (e1 + 1) * (W + 2) ≤ (e2 + 1) * (W + 2) :=
    Nat.mul_le_mul_right (W + 2) (by omega)
  omega

private theorem natNthRoot_le_self (M e W : Nat) (he : 1 ≤ e) (hM : M < 2 ^ W) :
    natNthRoot M e W ≤ M := by
  have hlo := (natNthRoot_spec M e W he hM).1
  set r := natNthRoot M e W
  have hr : r ≤ r ^ e := by
    cases r with
    | zero => exact Nat.zero_le _
    | succ k =>
      simpa only [Nat.pow_one] using Nat.pow_le_pow_right (Nat.succ_pos k) he
  exact Nat.le_trans hr hlo

private theorem pickFirstDiv_lt_two {M acc cand : Nat} (hM : M < 2) :
    pickFirstDiv M acc cand = if acc ≠ 0 then acc else 0 := by
  unfold pickFirstDiv
  by_cases hacc : acc ≠ 0
  · simp [hacc]
  · simp only [hacc, ↓reduceIte]
    have hnot : ¬ isProperDivisor M cand := by
      intro ⟨h1, h2, _⟩; omega
    simp [hnot]

/-- Workspace layout for `findSplitDivisorG`. -/
def fsdOffSm (_w : Nat) : Nat := 0
def fsdOffSa (w : Nat) : Nat := w + 1
def fsdOffSq (w : Nat) : Nat := 2 * (w + 1)
def fsdOffSc (w : Nat) : Nat := 3 * (w + 1)
def fsdOffDb (w : Nat) : Nat := 4 * (w + 1)
def fsdOffGb (w : Nat) : Nat := 5 * (w + 1)
def fsdOffFlags (w : Nat) : Nat := 6 * (w + 1)
def fsdFlagsSize (w T : Nat) : Nat := 3 + w + T
def fsdOffSub (w T : Nat) : Nat := 6 * (w + 1) + fsdFlagsSize w T

def fsdSubSize (w T : Nat) : Nat :=
  clampPairSize w + gcdSize w + nrSize (w + 1) w + cfCandSize w T + tryCandSize w

def findSplitDivisorSize (w T : Nat) : Nat :=
  fsdOffSub w T + fsdSubSize w T

/-- Reversible loop scanning `e = 2 .. m` for `natNthRoot M e (w + 1)`. -/
def scanNthRootsG (Mb Db Gb flags sub w : Nat) : Nat → List AG
  | 0 => []
  | 1 => []
  | e + 1 =>
    scanNthRootsG Mb Db Gb flags sub w e ++
    (nthRootCleanG Mb Gb (w + 1) (e + 1) sub ++
     tryCandStepG Mb Db Gb (flags + 2 + (e + 1)) w sub ++
     (nthRootCleanG Mb Gb (w + 1) (e + 1) sub).reverse)

theorem scanNthRootsG_valid (Mb Db Gb flags sub w : Nat) :
    ∀ m, m ≤ w →
      Out Mb (w + 1) sub (nrSize (w + 1) w + tryCandSize w) →
      Out Db (w + 1) sub (nrSize (w + 1) w + tryCandSize w) →
      Out Gb (w + 1) sub (nrSize (w + 1) w + tryCandSize w) →
      (flags + 3 + w ≤ sub ∨ sub + (nrSize (w + 1) w + tryCandSize w) ≤ flags) →
      (Mb + (w + 1) ≤ Gb ∨ Gb + (w + 1) ≤ Mb) →
      (Db + (w + 1) ≤ Gb ∨ Gb + (w + 1) ≤ Db) →
      (flags + 3 + w ≤ Db ∨ Db + (w + 1) ≤ flags) →
      Valid (scanNthRootsG Mb Db Gb flags sub w m)
  | 0, _, _, _, _, _, _, _, _ => fun _ h => absurd h List.not_mem_nil
  | 1, _, _, _, _, _, _, _, _ => fun _ h => absurd h List.not_mem_nil
  | e + 2, hm, hM, hD, hG, hF, hMG, hDG, hFD => by
    unfold scanNthRootsG
    have ih := scanNthRootsG_valid Mb Db Gb flags sub w (e + 1) (by omega)
      hM hD hG hF hMG hDG hFD
    have hnr_le : nrSize (w + 1) (e + 2) ≤ nrSize (w + 1) w :=
      nrSize_mono_e (w + 1) (e + 2) w (by omega)
    have hv1 := nthRootCleanG_valid Mb Gb (w + 1) (e + 2) sub
      (hM.imp (fun h => h) (fun h => (by omega)))
      (hG.imp (fun h => h) (fun h => (by omega)))
    have hv2 := tryCandStepG_valid Mb Db Gb (flags + 2 + (e + 2)) w sub
      (hM.imp (fun h => h) (fun h => (by omega)))
      (hD.imp (fun h => h) (fun h => (by omega)))
      (hG.imp (fun h => h) (fun h => (by omega)))
      (hF.imp (fun h => (by omega)) (fun h => (by omega)))
      hDG
      (hFD.imp (fun h => (by omega)) (fun h => (by omega)))
    exact valid_append ih (valid_append (valid_append hv1 hv2) (valid_reverse hv1))

theorem scanNthRootsG_touch (Mb Db Gb flags sub w : Nat) :
    ∀ m, m ≤ w →
      Touch (fun i =>
        (sub ≤ i ∧ i < sub + (nrSize (w + 1) w + tryCandSize w)) ∨
        (flags ≤ i ∧ i < flags + 3 + w) ∨
        (Mb ≤ i ∧ i < Mb + (w + 1)) ∨
        (Db ≤ i ∧ i < Db + (w + 1)) ∨
        (Gb ≤ i ∧ i < Gb + (w + 1))) (scanNthRootsG Mb Db Gb flags sub w m)
  | 0, _ => fun _ h => absurd h List.not_mem_nil
  | 1, _ => fun _ h => absurd h List.not_mem_nil
  | e + 2, hm => by
    unfold scanNthRootsG
    let P : Nat → Prop := fun i =>
      (sub ≤ i ∧ i < sub + (nrSize (w + 1) w + tryCandSize w)) ∨
      (flags ≤ i ∧ i < flags + 3 + w) ∨
      (Mb ≤ i ∧ i < Mb + (w + 1)) ∨
      (Db ≤ i ∧ i < Db + (w + 1)) ∨
      (Gb ≤ i ∧ i < Gb + (w + 1))
    have ih : Touch P (scanNthRootsG Mb Db Gb flags sub w (e + 1)) :=
      scanNthRootsG_touch Mb Db Gb flags sub w (e + 1) (by omega)
    have hnr_le : nrSize (w + 1) (e + 2) ≤ nrSize (w + 1) w :=
      nrSize_mono_e (w + 1) (e + 2) w (by omega)
    have ht1 : Touch P (nthRootCleanG Mb Gb (w + 1) (e + 2) sub) :=
      touch_mono (fun i hi => by
        dsimp only [P]
        rcases hi with h | h | h
        · exact Or.inl ⟨h.1, by omega⟩
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h))))
        (nthRootCleanG_touch Mb Gb (w + 1) (e + 2) sub)
    have ht2 : Touch P (tryCandStepG Mb Db Gb (flags + 2 + (e + 2)) w sub) :=
      touch_mono (fun i hi => by
        dsimp only [P]
        rcases hi with h | rfl | h | h | h
        · exact Or.inl ⟨h.1, by omega⟩
        · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h))))
        (tryCandStepG_touch Mb Db Gb (flags + 2 + (e + 2)) w sub)
    exact touch_append ih (touch_append (touch_append ht1 ht2) (touch_reverse ht1))

theorem scanNthRootsG_spec (Mb Db Gb flags sub w : Nat) (hw : 1 ≤ w)
    (hM : Out Mb (w + 1) sub (nrSize (w + 1) w + tryCandSize w))
    (hD : Out Db (w + 1) sub (nrSize (w + 1) w + tryCandSize w))
    (hG : Out Gb (w + 1) sub (nrSize (w + 1) w + tryCandSize w))
    (hF : flags + 3 + w ≤ sub ∨ sub + (nrSize (w + 1) w + tryCandSize w) ≤ flags)
    (hMG : Mb + (w + 1) ≤ Gb ∨ Gb + (w + 1) ≤ Mb)
    (hMD : Mb + (w + 1) ≤ Db ∨ Db + (w + 1) ≤ Mb)
    (hDG : Db + (w + 1) ≤ Gb ∨ Gb + (w + 1) ≤ Db)
    (hFM : flags + 3 + w ≤ Mb ∨ Mb + (w + 1) ≤ flags)
    (hFD : flags + 3 + w ≤ Db ∨ Db + (w + 1) ≤ flags)
    (hFG : flags + 3 + w ≤ Gb ∨ Gb + (w + 1) ≤ flags) :
    ∀ (m : Nat), m ≤ w → ∀ (σ : Asg),
      (∀ i, sub ≤ i → i < sub + (nrSize (w + 1) w + tryCandSize w) → σ i = false) →
      (∀ i, Gb ≤ i → i < Gb + (w + 1) → σ i = false) →
      (∀ i, flags + 4 ≤ i → i < flags + 3 + w → σ i = false) →
      val σ Mb (w + 1) ≤ 2 ^ w →
      let σ' := run (scanNthRootsG Mb Db Gb flags sub w m) σ
      (∀ i, ¬ (Db ≤ i ∧ i < Db + (w + 1)) →
            ¬ (flags + 4 ≤ i ∧ i < flags + 3 + m) → σ' i = σ i) ∧
      val σ' Db (w + 1) = scanNthRoots (val σ Mb (w + 1)) w m (val σ Db (w + 1)) := by
  intro m
  induction m with
  | zero =>
    intro _ σ _ _ _ _
    exact ⟨fun _ _ _ => rfl, rfl⟩
  | succ m' ih =>
    cases m' with
    | zero =>
      intro _ σ _ _ _ _
      exact ⟨fun _ _ _ => rfl, rfl⟩
    | succ e =>
      intro hm σ hzSub hzGb hzF hMw
      simp only [scanNthRootsG, run_append]
      have hih := ih (by omega) σ hzSub hzGb hzF hMw
      set σ1 := run (scanNthRootsG Mb Db Gb flags sub w (e + 1)) σ
      have hM1 : val σ1 Mb (w + 1) = val σ Mb (w + 1) :=
        val_congr (fun i hi1 hi2 => hih.1 i (not_mem_of_disj hMD hi1 hi2)
          (by rcases hFM with h | h <;> omega))
      have hzSub1 : ∀ i, sub ≤ i → i < sub + (nrSize (w + 1) w + tryCandSize w) → σ1 i = false := by
        intro i hi1 hi2
        rw [hih.1 i (by rcases hD with h | h <;> omega) (by rcases hF with h | h <;> omega), hzSub i hi1 hi2]
      have hzGb1 : ∀ i, Gb ≤ i → i < Gb + (w + 1) → σ1 i = false := by
        intro i hi1 hi2
        rw [hih.1 i (not_mem_of_disj_symm hDG hi1 hi2) (by rcases hFG with h | h <;> omega), hzGb i hi1 hi2]
      have hfl1 : σ1 (flags + 2 + (e + 2)) = false := by
        rw [hih.1 (flags + 2 + (e + 2)) (by rcases hFD with h | h <;> omega) (by omega),
            hzF _ (by omega) (by omega)]
      have hnr_le : nrSize (w + 1) (e + 2) ≤ nrSize (w + 1) w :=
        nrSize_mono_e (w + 1) (e + 2) w (by omega)
      have hM_nr : Out Mb (w + 1) sub (nrSize (w + 1) (e + 2)) := hM.imp (fun h => h) (fun h => (by omega))
      have hG_nr : Out Gb (w + 1) sub (nrSize (w + 1) (e + 2)) := hG.imp (fun h => h) (fun h => (by omega))
      have hnr := nthRootCleanG_spec Mb Gb (w + 1) (e + 2) sub (by omega)
        hM_nr hG_nr hMG σ1 (fun i hi1 hi2 => hzSub1 i hi1 (by omega)) hzGb1
      set σ2 := run (nthRootCleanG Mb Gb (w + 1) (e + 2) sub) σ1
      have hM2 : val σ2 Mb (w + 1) = val σ Mb (w + 1) := by
        rw [← hM1]; exact val_congr (fun i hi1 hi2 => hnr.1 i (not_mem_of_disj hMG hi1 hi2))
      have hD2 : val σ2 Db (w + 1) = val σ1 Db (w + 1) :=
        val_congr (fun i hi1 hi2 => hnr.1 i (not_mem_of_disj hDG hi1 hi2))
      have hG2 : val σ2 Gb (w + 1) = natNthRoot (val σ Mb (w + 1)) (e + 2) (w + 1) := by
        rw [hnr.2, hM1]
      have hG2_le : val σ2 Gb (w + 1) ≤ 2 ^ w := by
        rw [hG2]
        have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
        have hlt : val σ Mb (w + 1) < 2 ^ (w + 1) := by rw [Nat.pow_succ]; omega
        exact Nat.le_trans (natNthRoot_le_self _ (e + 2) (w + 1) (by omega) hlt) hMw
      have htry := tryCandStepG_spec Mb Db Gb (flags + 2 + (e + 2)) w sub hw σ2
        (hM.imp (fun h => h) (fun h => (by omega)))
        (hD.imp (fun h => h) (fun h => (by omega)))
        (hG.imp (fun h => h) (fun h => (by omega)))
        (hF.imp (fun h => (by omega)) (fun h => (by omega)))
        (hFM.imp (fun h => (by omega)) (fun h => (by omega)))
        (hFD.imp (fun h => (by omega)) (fun h => (by omega)))
        (hFG.imp (fun h => (by omega)) (fun h => (by omega)))
        hDG
        (fun i hi1 hi2 => by rw [hnr.1 i (by rcases hG with h | h <;> omega)]; exact hzSub1 i hi1 (by omega))
        (by rw [hnr.1 _ (by rcases hFG with h | h <;> omega)]; exact hfl1) hG2_le
      have hvnr := nthRootCleanG_valid Mb Gb (w + 1) (e + 2) sub hM_nr hG_nr
      have htnr : Touch (fun i => ¬ ((Db ≤ i ∧ i < Db + (w + 1)) ∨ i = flags + 2 + (e + 2)))
          (nthRootCleanG Mb Gb (w + 1) (e + 2) sub) :=
        touch_mono (fun i hi => by
          rcases hi with h | h | h
          · intro hbad; rcases hbad with h1 | rfl
            · rcases hD with hd | hd <;> omega
            · rcases hF with hf | hf <;> omega
          · intro hbad; rcases hbad with h1 | rfl
            · exact not_mem_of_disj hMD h.1 h.2 h1
            · rcases hFM with hf | hf <;> omega
          · intro hbad; rcases hbad with h1 | rfl
            · exact not_mem_of_disj_symm hDG h.1 h.2 h1
            · rcases hFG with hf | hf <;> omega)
          (nthRootCleanG_touch Mb Gb (w + 1) (e + 2) sub)
      have hben := run_bennett_disjoint (σ := σ1)
        (W := fun i => (Db ≤ i ∧ i < Db + (w + 1)) ∨ i = flags + 2 + (e + 2))
        (nthRootCleanG Mb Gb (w + 1) (e + 2) sub)
        (tryCandStepG Mb Db Gb (flags + 2 + (e + 2)) w sub)
        hvnr htnr
        (fun i hi => htry.1 i (fun h => hi (Or.inl h)) (fun h => hi (Or.inr h)))
      rw [run_append, run_append] at hben
      refine ⟨?_, ?_⟩
      · intro i hnotD hnotF
        have hnotThis : i ≠ flags + 2 + (e + 2) := by omega
        have hhi : ¬ ((Db ≤ i ∧ i < Db + (w + 1)) ∨ i = flags + 2 + (e + 2)) := by
          intro h; rcases h with h1 | h2
          · exact hnotD h1
          · exact hnotThis h2
        rw [show run (nthRootCleanG Mb Gb (w + 1) (e + 2) sub).reverse _ i = _ from congrFun hben i]
        simp only [hhi, ↓reduceIte]
        exact hih.1 i hnotD (by omega)
      · have hD4 : val (run (nthRootCleanG Mb Gb (w + 1) (e + 2) sub).reverse
            (run (tryCandStepG Mb Db Gb (flags + 2 + (e + 2)) w sub) σ2)) Db (w + 1) =
            val (run (tryCandStepG Mb Db Gb (flags + 2 + (e + 2)) w sub) σ2) Db (w + 1) :=
          val_congr (fun i hi1 hi2 => by
            rw [show run (nthRootCleanG Mb Gb (w + 1) (e + 2) sub).reverse _ i = _ from congrFun hben i]
            have hcond : (Db ≤ i ∧ i < Db + (w + 1)) ∨ i = flags + 2 + (e + 2) := Or.inl ⟨hi1, hi2⟩
            simp only [hcond, ↓reduceIte]; rfl)
        rw [hD4, htry.2.2, hM2, hD2, hG2, hih.2]
        rfl

/-- Reversible loop scanning `t = 0 .. T - 1` for `cfCandDiv M (safeA M a) (safeM Q) (safeA Q c) t`. -/
def scanCFCandsG (Mb Sm Sa Sq Sc Db Gb flags sub w : Nat) : Nat → List AG
  | 0 => []
  | t + 1 =>
    scanCFCandsG Mb Sm Sa Sq Sc Db Gb flags sub w t ++
    cfCandCleanG Sm Sa Sc Sq Gb w t sub ++
    tryCandStepG Mb Db Gb (flags + 3 + w + t) w sub ++
    cfCandCleanG Sm Sa Sc Sq Gb w t sub

theorem scanCFCandsG_valid (Mb Sm Sa Sq Sc Db Gb flags sub w T : Nat)
    (hM : Out Mb (w + 1) sub (cfCandSize w T + tryCandSize w))
    (hSm : Out Sm (w + 1) sub (cfCandSize w T + tryCandSize w))
    (hSa : Out Sa (w + 1) sub (cfCandSize w T + tryCandSize w))
    (hSq : Out Sq (w + 1) sub (cfCandSize w T + tryCandSize w))
    (hSc : Out Sc (w + 1) sub (cfCandSize w T + tryCandSize w))
    (hD : Out Db (w + 1) sub (cfCandSize w T + tryCandSize w))
    (hG : Out Gb (w + 1) sub (cfCandSize w T + tryCandSize w))
    (hF : flags + 3 + w + T ≤ sub ∨ sub + (cfCandSize w T + tryCandSize w) ≤ flags)
    (hCQ : Sc + (w + 1) ≤ Sq ∨ Sq + (w + 1) ≤ Sc)
    (hSmG : Sm + (w + 1) ≤ Gb ∨ Gb + (w + 1) ≤ Sm)
    (hDG : Db + (w + 1) ≤ Gb ∨ Gb + (w + 1) ≤ Db)
    (hFD : flags + 3 + w + T ≤ Db ∨ Db + (w + 1) ≤ flags) :
    ∀ t, t ≤ T → Valid (scanCFCandsG Mb Sm Sa Sq Sc Db Gb flags sub w t) := by
  intro t
  induction t with
  | zero => intro _; exact fun _ h => absurd h List.not_mem_nil
  | succ t' ih =>
    intro ht
    unfold scanCFCandsG
    have hcf_le : cfCandSize w t' ≤ cfCandSize w T := cfCandSize_mono w t' T (by omega)
    have hv1 := cfCandCleanG_valid Sm Sa Sc Sq Gb w t' sub
      (hSm.imp (fun h => h) (fun h => (by omega)))
      (hSa.imp (fun h => h) (fun h => (by omega)))
      (hSc.imp (fun h => h) (fun h => (by omega)))
      (hSq.imp (fun h => h) (fun h => (by omega)))
      (hG.imp (fun h => h) (fun h => (by omega))) hCQ hSmG
    have hv2 := tryCandStepG_valid Mb Db Gb (flags + 3 + w + t') w sub
      (hM.imp (fun h => h) (fun h => (by omega)))
      (hD.imp (fun h => h) (fun h => (by omega)))
      (hG.imp (fun h => h) (fun h => (by omega)))
      (hF.imp (fun h => (by omega)) (fun h => (by omega)))
      hDG
      (hFD.imp (fun h => (by omega)) (fun h => (by omega)))
    exact valid_append (valid_append (valid_append (ih (by omega)) hv1) hv2) hv1

theorem scanCFCandsG_touch (Mb Sm Sa Sq Sc Db Gb flags sub w T : Nat) :
    ∀ t, t ≤ T →
      Touch (fun i =>
        (sub ≤ i ∧ i < sub + (cfCandSize w T + tryCandSize w)) ∨
        (flags + 3 + w ≤ i ∧ i < flags + 3 + w + T) ∨
        (Mb ≤ i ∧ i < Mb + (w + 1)) ∨
        (Sm ≤ i ∧ i < Sm + (w + 1)) ∨
        (Sa ≤ i ∧ i < Sa + (w + 1)) ∨
        (Sq ≤ i ∧ i < Sq + (w + 1)) ∨
        (Sc ≤ i ∧ i < Sc + (w + 1)) ∨
        (Db ≤ i ∧ i < Db + (w + 1)) ∨
        (Gb ≤ i ∧ i < Gb + (w + 1))) (scanCFCandsG Mb Sm Sa Sq Sc Db Gb flags sub w t) := by
  intro t
  induction t with
  | zero => intro _; exact fun _ h => absurd h List.not_mem_nil
  | succ t' ih =>
    intro ht
    unfold scanCFCandsG
    let P : Nat → Prop := fun i =>
      (sub ≤ i ∧ i < sub + (cfCandSize w T + tryCandSize w)) ∨
      (flags + 3 + w ≤ i ∧ i < flags + 3 + w + T) ∨
      (Mb ≤ i ∧ i < Mb + (w + 1)) ∨
      (Sm ≤ i ∧ i < Sm + (w + 1)) ∨
      (Sa ≤ i ∧ i < Sa + (w + 1)) ∨
      (Sq ≤ i ∧ i < Sq + (w + 1)) ∨
      (Sc ≤ i ∧ i < Sc + (w + 1)) ∨
      (Db ≤ i ∧ i < Db + (w + 1)) ∨
      (Gb ≤ i ∧ i < Gb + (w + 1))
    have hcf_le : cfCandSize w t' ≤ cfCandSize w T := cfCandSize_mono w t' T (by omega)
    have ht1 : Touch P (cfCandCleanG Sm Sa Sc Sq Gb w t' sub) :=
      touch_mono (fun i hi => by
        dsimp only [P]
        rcases hi with h | h | h | h | h | h
        · exact Or.inl ⟨h.1, by omega⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))
        (cfCandCleanG_touch Sm Sa Sc Sq Gb w t' sub)
    have ht2 : Touch P (tryCandStepG Mb Db Gb (flags + 3 + w + t') w sub) :=
      touch_mono (fun i hi => by
        dsimp only [P]
        rcases hi with h | rfl | h | h | h
        · exact Or.inl ⟨h.1, by omega⟩
        · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))
        (tryCandStepG_touch Mb Db Gb (flags + 3 + w + t') w sub)
    exact touch_append (touch_append (touch_append (ih (by omega)) ht1) ht2) ht1

theorem scanCFCandsG_spec (Mb Sm Sa Sq Sc Db Gb flags sub w T : Nat) (hw : 1 ≤ w)
    (hM : Out Mb (w + 1) sub (cfCandSize w T + tryCandSize w))
    (hSm : Out Sm (w + 1) sub (cfCandSize w T + tryCandSize w))
    (hSa : Out Sa (w + 1) sub (cfCandSize w T + tryCandSize w))
    (hSq : Out Sq (w + 1) sub (cfCandSize w T + tryCandSize w))
    (hSc : Out Sc (w + 1) sub (cfCandSize w T + tryCandSize w))
    (hD : Out Db (w + 1) sub (cfCandSize w T + tryCandSize w))
    (hG : Out Gb (w + 1) sub (cfCandSize w T + tryCandSize w))
    (hF : flags + 3 + w + T ≤ sub ∨ sub + (cfCandSize w T + tryCandSize w) ≤ flags)
    (hCQ : Sc + (w + 1) ≤ Sq ∨ Sq + (w + 1) ≤ Sc)
    (hSmG : Sm + (w + 1) ≤ Gb ∨ Gb + (w + 1) ≤ Sm)
    (hSaG : Sa + (w + 1) ≤ Gb ∨ Gb + (w + 1) ≤ Sa)
    (hSqG : Sq + (w + 1) ≤ Gb ∨ Gb + (w + 1) ≤ Sq)
    (hScG : Sc + (w + 1) ≤ Gb ∨ Gb + (w + 1) ≤ Sc)
    (hMG : Mb + (w + 1) ≤ Gb ∨ Gb + (w + 1) ≤ Mb)
    (hMD : Mb + (w + 1) ≤ Db ∨ Db + (w + 1) ≤ Mb)
    (hSmD : Sm + (w + 1) ≤ Db ∨ Db + (w + 1) ≤ Sm)
    (hSaD : Sa + (w + 1) ≤ Db ∨ Db + (w + 1) ≤ Sa)
    (hSqD : Sq + (w + 1) ≤ Db ∨ Db + (w + 1) ≤ Sq)
    (hScD : Sc + (w + 1) ≤ Db ∨ Db + (w + 1) ≤ Sc)
    (hDG : Db + (w + 1) ≤ Gb ∨ Gb + (w + 1) ≤ Db)
    (hFM : flags + 3 + w + T ≤ Mb ∨ Mb + (w + 1) ≤ flags)
    (hFSm : flags + 3 + w + T ≤ Sm ∨ Sm + (w + 1) ≤ flags)
    (hFSa : flags + 3 + w + T ≤ Sa ∨ Sa + (w + 1) ≤ flags)
    (hFSq : flags + 3 + w + T ≤ Sq ∨ Sq + (w + 1) ≤ flags)
    (hFSc : flags + 3 + w + T ≤ Sc ∨ Sc + (w + 1) ≤ flags)
    (hFD : flags + 3 + w + T ≤ Db ∨ Db + (w + 1) ≤ flags)
    (hFG : flags + 3 + w + T ≤ Gb ∨ Gb + (w + 1) ≤ flags) :
    ∀ (t : Nat), t ≤ T → ∀ (σ : Asg),
      (∀ i, sub ≤ i → i < sub + (cfCandSize w T + tryCandSize w) → σ i = false) →
      (∀ i, Gb ≤ i → i < Gb + (w + 1) → σ i = false) →
      (∀ i, flags + 3 + w ≤ i → i < flags + 3 + w + T → σ i = false) →
      val σ Sm (w + 1) = safeM (val σ Mb (w + 1)) →
      val σ Mb (w + 1) ≤ 2 ^ w →
      val σ Sa (w + 1) < val σ Sm (w + 1) →
      2 ≤ val σ Sq (w + 1) → val σ Sq (w + 1) ≤ 2 ^ w →
      val σ Sc (w + 1) < val σ Sq (w + 1) →
      let M := val σ Mb (w + 1)
      let a := val σ Sa (w + 1)
      let Q := val σ Sq (w + 1)
      let c := val σ Sc (w + 1)
      let σ' := run (scanCFCandsG Mb Sm Sa Sq Sc Db Gb flags sub w t) σ
      (∀ i, ¬ (Db ≤ i ∧ i < Db + (w + 1)) →
            ¬ (flags + 3 + w ≤ i ∧ i < flags + 3 + w + t) → σ' i = σ i) ∧
      val σ' Db (w + 1) = scanCFCands M a Q c t (val σ Db (w + 1)) := by
  intro t
  induction t with
  | zero =>
    intro _ σ _ _ _ _ _ _ _ _ _
    exact ⟨fun _ _ _ => rfl, rfl⟩
  | succ t' ih =>
    intro ht σ hzSub hzGb hzF hSmEq hMw hSaLt hSq2 hSqw hScLt
    simp only [scanCFCandsG, run_append]
    have hih := ih (by omega) σ hzSub hzGb hzF hSmEq hMw hSaLt hSq2 hSqw hScLt
    set σ1 := run (scanCFCandsG Mb Sm Sa Sq Sc Db Gb flags sub w t') σ
    have hM1 : val σ1 Mb (w + 1) = val σ Mb (w + 1) :=
      val_congr (fun i hi1 hi2 => hih.1 i (not_mem_of_disj hMD hi1 hi2)
        (by rcases hFM with h | h <;> omega))
    have hSm1 : val σ1 Sm (w + 1) = val σ Sm (w + 1) :=
      val_congr (fun i hi1 hi2 => hih.1 i (not_mem_of_disj hSmD hi1 hi2)
        (by rcases hFSm with h | h <;> omega))
    have hSa1 : val σ1 Sa (w + 1) = val σ Sa (w + 1) :=
      val_congr (fun i hi1 hi2 => hih.1 i (not_mem_of_disj hSaD hi1 hi2)
        (by rcases hFSa with h | h <;> omega))
    have hSq1 : val σ1 Sq (w + 1) = val σ Sq (w + 1) :=
      val_congr (fun i hi1 hi2 => hih.1 i (not_mem_of_disj hSqD hi1 hi2)
        (by rcases hFSq with h | h <;> omega))
    have hSc1 : val σ1 Sc (w + 1) = val σ Sc (w + 1) :=
      val_congr (fun i hi1 hi2 => hih.1 i (not_mem_of_disj hScD hi1 hi2)
        (by rcases hFSc with h | h <;> omega))
    have hzSub1 : ∀ i, sub ≤ i → i < sub + (cfCandSize w T + tryCandSize w) → σ1 i = false := by
      intro i hi1 hi2
      rw [hih.1 i (by rcases hD with h | h <;> omega) (by rcases hF with h | h <;> omega), hzSub i hi1 hi2]
    have hzGb1 : ∀ i, Gb ≤ i → i < Gb + (w + 1) → σ1 i = false := by
      intro i hi1 hi2
      rw [hih.1 i (not_mem_of_disj_symm hDG hi1 hi2) (by rcases hFG with h | h <;> omega), hzGb i hi1 hi2]
    have hfl1 : σ1 (flags + 3 + w + t') = false := by
      rw [hih.1 _ (by rcases hFD with h | h <;> omega) (by omega), hzF _ (by omega) (by omega)]
    have hcf_le : cfCandSize w t' ≤ cfCandSize w T := cfCandSize_mono w t' T (by omega)
    have hSm2 : 2 ≤ val σ1 Sm (w + 1) := by rw [hSm1, hSmEq]; exact safeM_ge_two _
    have hSmw : val σ1 Sm (w + 1) ≤ 2 ^ w := by rw [hSm1, hSmEq]; exact safeM_le _ w hw hMw
    have hSm_cf : Out Sm (w + 1) sub (cfCandSize w t') := hSm.imp (fun h => h) (fun h => (by omega))
    have hSa_cf : Out Sa (w + 1) sub (cfCandSize w t') := hSa.imp (fun h => h) (fun h => (by omega))
    have hSc_cf : Out Sc (w + 1) sub (cfCandSize w t') := hSc.imp (fun h => h) (fun h => (by omega))
    have hSq_cf : Out Sq (w + 1) sub (cfCandSize w t') := hSq.imp (fun h => h) (fun h => (by omega))
    have hG_cf : Out Gb (w + 1) sub (cfCandSize w t') := hG.imp (fun h => h) (fun h => (by omega))
    have hcf1 := cfCandCleanG_spec Sm Sa Sc Sq Gb w t' sub σ1
      hSm_cf hSa_cf hSc_cf hSq_cf hG_cf hCQ hSmG hSaG hScG hSqG
      (fun i hi1 hi2 => hzSub1 i hi1 (by omega)) hSm2 hSmw (by rw [hSa1, hSm1]; exact hSaLt)
      (by rw [hSq1]; exact hSq2) (by rw [hSq1]; exact hSqw) (by rw [hSc1, hSq1]; exact hScLt)
    set σ2 := run (cfCandCleanG Sm Sa Sc Sq Gb w t' sub) σ1
    set cand := cfCandDiv (val σ Sm (w + 1)) (val σ Sa (w + 1)) (val σ Sq (w + 1)) (val σ Sc (w + 1)) t'
    have hσ2 : ∀ i, σ2 i = if Gb ≤ i ∧ i < Gb + (w + 1) then natBit cand (i - Gb) else σ1 i := by
      intro i; rw [show σ2 i = _ from congrFun hcf1 i]
      by_cases hi : Gb ≤ i ∧ i < Gb + (w + 1)
      · simp [hi, hzGb1 i hi.1 hi.2, hSm1, hSa1, hSq1, hSc1, cand]
      · simp [hi]
    have hcand_le : cand ≤ 2 ^ w := by
      dsimp only [cand]; unfold cfCandDiv
      exact Nat.le_trans
        (Nat.le_of_dvd (by rw [hSmEq]; have := safeM_ge_two (val σ Mb (w + 1)); omega) (Nat.gcd_dvd_left _ _))
        (by rw [← hSm1]; exact hSmw)
    have hG2_val : val σ2 Gb (w + 1) = cand := by
      have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
      have hlt : cand < 2 ^ (w + 1) := by rw [Nat.pow_succ]; omega
      rw [val_natBit (w + 1) Gb cand σ2 (fun k hk => by rw [hσ2 (Gb + k)]; simp [show Gb ≤ Gb + k ∧ Gb + k < Gb + (w + 1) by omega]), Nat.mod_eq_of_lt hlt]
    have hM2 : val σ2 Mb (w + 1) = val σ Mb (w + 1) := by
      rw [← hM1]; exact val_congr (fun i hi1 hi2 => by rw [hσ2 i]; simp [not_mem_of_disj hMG hi1 hi2])
    have hD2 : val σ2 Db (w + 1) = val σ1 Db (w + 1) :=
      val_congr (fun i hi1 hi2 => by rw [hσ2 i]; simp [not_mem_of_disj hDG hi1 hi2])
    have htry := tryCandStepG_spec Mb Db Gb (flags + 3 + w + t') w sub hw σ2
      (hM.imp (fun h => h) (fun h => (by omega)))
      (hD.imp (fun h => h) (fun h => (by omega)))
      (hG.imp (fun h => h) (fun h => (by omega)))
      (hF.imp (fun h => (by omega)) (fun h => (by omega)))
      (hFM.imp (fun h => (by omega)) (fun h => (by omega)))
      (hFD.imp (fun h => (by omega)) (fun h => (by omega)))
      (hFG.imp (fun h => (by omega)) (fun h => (by omega)))
      hDG
      (fun i hi1 hi2 => by rw [hσ2 i]; simp [show ¬ (Gb ≤ i ∧ i < Gb + (w + 1)) by rcases hG with h | h <;> omega, hzSub1 i hi1 (by omega)])
      (by rw [hσ2 _]; simp [show ¬ (Gb ≤ flags + 3 + w + t' ∧ flags + 3 + w + t' < Gb + (w + 1)) by rcases hFG with h | h <;> omega, hfl1])
      (by rw [hG2_val]; exact hcand_le)
    set σ3 := run (tryCandStepG Mb Db Gb (flags + 3 + w + t') w sub) σ2
    have hSm3 : val σ3 Sm (w + 1) = val σ Sm (w + 1) := by
      rw [← hSm1]; exact val_congr (fun i hi1 hi2 => by
        rw [htry.1 i (not_mem_of_disj hSmD hi1 hi2) (by rcases hFSm with h | h <;> omega), hσ2 i]
        simp [not_mem_of_disj hSmG hi1 hi2])
    have hSa3 : val σ3 Sa (w + 1) = val σ Sa (w + 1) := by
      rw [← hSa1]; exact val_congr (fun i hi1 hi2 => by
        rw [htry.1 i (not_mem_of_disj hSaD hi1 hi2) (by rcases hFSa with h | h <;> omega), hσ2 i]
        simp [not_mem_of_disj hSaG hi1 hi2])
    have hSq3 : val σ3 Sq (w + 1) = val σ Sq (w + 1) := by
      rw [← hSq1]; exact val_congr (fun i hi1 hi2 => by
        rw [htry.1 i (not_mem_of_disj hSqD hi1 hi2) (by rcases hFSq with h | h <;> omega), hσ2 i]
        simp [not_mem_of_disj hSqG hi1 hi2])
    have hSc3 : val σ3 Sc (w + 1) = val σ Sc (w + 1) := by
      rw [← hSc1]; exact val_congr (fun i hi1 hi2 => by
        rw [htry.1 i (not_mem_of_disj hScD hi1 hi2) (by rcases hFSc with h | h <;> omega), hσ2 i]
        simp [not_mem_of_disj hScG hi1 hi2])
    have hcf2 := cfCandCleanG_spec Sm Sa Sc Sq Gb w t' sub σ3
      hSm_cf hSa_cf hSc_cf hSq_cf hG_cf hCQ hSmG hSaG hScG hSqG
      (fun i hi1 hi2 => by
        rw [htry.1 i (by rcases hD with h | h <;> omega) (by rcases hF with h | h <;> omega), hσ2 i]
        simp [show ¬ (Gb ≤ i ∧ i < Gb + (w + 1)) by rcases hG with h | h <;> omega, hzSub1 i hi1 (by omega)])
      (by rw [hSm3, ← hSm1]; exact hSm2) (by rw [hSm3, ← hSm1]; exact hSmw)
      (by rw [hSa3, hSm3]; exact hSaLt) (by rw [hSq3]; exact hSq2)
      (by rw [hSq3]; exact hSqw) (by rw [hSc3, hSq3]; exact hScLt)
    set σ4 := run (cfCandCleanG Sm Sa Sc Sq Gb w t' sub) σ3
    refine ⟨?_, ?_⟩
    · intro i hnotD hnotF
      have hnotThis : i ≠ flags + 3 + w + t' := by omega
      rw [show σ4 i = _ from congrFun hcf2 i]
      by_cases hiG : Gb ≤ i ∧ i < Gb + (w + 1)
      · simp only [hiG, and_self, ↓reduceIte, hSm3, hSa3, hSq3, hSc3]
        rw [htry.1 i hnotD hnotThis, hσ2 i]
        simp only [hiG, and_self, ↓reduceIte, cand, Bool.xor_self, hzGb i hiG.1 hiG.2]
      · simp only [hiG, ↓reduceIte]
        rw [htry.1 i hnotD hnotThis, hσ2 i]
        simp only [hiG, ↓reduceIte]
        exact hih.1 i hnotD (by omega)
    · have hD4 : val σ4 Db (w + 1) = val σ3 Db (w + 1) :=
        val_congr (fun i hi1 hi2 => by
          rw [show σ4 i = _ from congrFun hcf2 i]
          simp [not_mem_of_disj hDG hi1 hi2])
      rw [hD4, htry.2.2, hM2, hD2, hG2_val, hih.2]
      by_cases hM2c : 2 ≤ val σ Mb (w + 1)
      · have hsm : val σ Sm (w + 1) = val σ Mb (w + 1) := by rw [hSmEq, safeM_eq_of_ge hM2c]
        simp only [cand, hsm, scanCFCands]
      · have hMlt : val σ Mb (w + 1) < 2 := by omega
        simp only [scanCFCands, pickFirstDiv_lt_two hMlt]

/-- Forward pass of `findSplitDivisorG`: computes `findSplitDivisor M (safeA M a) (safeM Q) (safeA Q c) w T`
    into `p + fsdOffDb w`. -/
def findSplitDivisorFwdG (Mb Ab Qb Cb w T p : Nat) : List AG :=
  let sm := p + fsdOffSm w
  let sa := p + fsdOffSa w
  let sq := p + fsdOffSq w
  let sc := p + fsdOffSc w
  let db := p + fsdOffDb w
  let gb := p + fsdOffGb w
  let fl := p + fsdOffFlags w
  let sub := p + fsdOffSub w T
  clampPairG Mb Ab sm sa w sub ++
  clampPairG Qb Cb sq sc w sub ++
  ([AG.x (gb + 1)] ++ tryCandStepG Mb db gb fl w sub ++ [AG.x (gb + 1)]) ++
  (gcdCleanG sa sm gb w sub ++ tryCandStepG Mb db gb (fl + 1) w sub ++ gcdCleanG sa sm gb w sub) ++
  scanNthRootsG Mb db gb fl sub w w ++
  scanCFCandsG Mb sm sa sq sc db gb fl sub w T

/-- Clean-ancilla Bennett single-node divisor extractor: XORs
    `findSplitDivisor M (safeA M a) (safeM Q) (safeA Q c) w T` into `OutD` (width `w + 1`),
    restoring all `findSplitDivisorSize w T` scratch wires to `false`. -/
def findSplitDivisorG (Mb Ab Qb Cb OutD w T p : Nat) : List AG :=
  let fwd := findSplitDivisorFwdG Mb Ab Qb Cb w T p
  fwd ++ copyG (p + fsdOffDb w) OutD (w + 1) ++ fwd.reverse

theorem findSplitDivisorFwdG_valid (Mb Ab Qb Cb w T p : Nat) (hw : 1 ≤ w)
    (hM : Out Mb (w + 1) p (findSplitDivisorSize w T))
    (hA : Out Ab (w + 1) p (findSplitDivisorSize w T))
    (hQ : Out Qb (w + 1) p (findSplitDivisorSize w T))
    (hC : Out Cb (w + 1) p (findSplitDivisorSize w T)) :
    Valid (findSplitDivisorFwdG Mb Ab Qb Cb w T p) := by
  unfold findSplitDivisorFwdG
  unfold Out findSplitDivisorSize fsdOffSub fsdSubSize fsdFlagsSize
    fsdOffSm fsdOffSa fsdOffSq fsdOffSc fsdOffDb fsdOffGb fsdOffFlags at *
  have hv1 := clampPairG_valid Mb Ab p (p + (w + 1)) w (p + (6 * (w + 1) + (3 + w + T))) hw
    (hM.imp (fun h => (by omega)) (fun h => (by omega)))
    (hA.imp (fun h => (by omega)) (fun h => (by omega)))
    (by unfold Out; omega) (by unfold Out; omega)
  have hv2 := clampPairG_valid Qb Cb (p + 2 * (w + 1)) (p + 3 * (w + 1)) w
    (p + (6 * (w + 1) + (3 + w + T))) hw
    (hQ.imp (fun h => (by omega)) (fun h => (by omega)))
    (hC.imp (fun h => (by omega)) (fun h => (by omega)))
    (by unfold Out; omega) (by unfold Out; omega)
  have hvx : Valid [AG.x (p + 5 * (w + 1) + 1)] := by
    intro g hg; simp at hg; subst hg; trivial
  have hv3 := tryCandStepG_valid Mb (p + 4 * (w + 1)) (p + 5 * (w + 1)) (p + 6 * (w + 1)) w
    (p + (6 * (w + 1) + (3 + w + T)))
    (hM.imp (fun h => (by omega)) (fun h => (by omega)))
    (by unfold Out; omega) (by unfold Out; omega) (by omega) (by omega) (by omega)
  have hv4 := gcdCleanG_valid (p + (w + 1)) p (p + 5 * (w + 1)) w
    (p + (6 * (w + 1) + (3 + w + T)))
    (by unfold Out; omega) (by unfold Out; omega) (by unfold Out; omega) (by omega)
  have hv5 := tryCandStepG_valid Mb (p + 4 * (w + 1)) (p + 5 * (w + 1)) (p + 6 * (w + 1) + 1) w
    (p + (6 * (w + 1) + (3 + w + T)))
    (hM.imp (fun h => (by omega)) (fun h => (by omega)))
    (by unfold Out; omega) (by unfold Out; omega) (by omega) (by omega) (by omega)
  have hv6 := scanNthRootsG_valid Mb (p + 4 * (w + 1)) (p + 5 * (w + 1)) (p + 6 * (w + 1))
    (p + (6 * (w + 1) + (3 + w + T))) w w (Nat.le_refl w)
    (hM.imp (fun h => (by omega)) (fun h => (by omega)))
    (by unfold Out; omega) (by unfold Out; omega) (by omega)
    (hM.imp (fun h => (by omega)) (fun h => (by omega)))
    (by omega) (by omega)
  have hv7 := scanCFCandsG_valid Mb p (p + (w + 1)) (p + 2 * (w + 1)) (p + 3 * (w + 1))
    (p + 4 * (w + 1)) (p + 5 * (w + 1)) (p + 6 * (w + 1))
    (p + (6 * (w + 1) + (3 + w + T))) w T
    (hM.imp (fun h => (by omega)) (fun h => (by omega)))
    (by unfold Out; omega) (by unfold Out; omega) (by unfold Out; omega)
    (by unfold Out; omega) (by unfold Out; omega) (by unfold Out; omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) T (Nat.le_refl T)
  exact valid_append (valid_append (valid_append (valid_append (valid_append hv1 hv2)
    (valid_append (valid_append hvx hv3) hvx)) (valid_append (valid_append hv4 hv5) hv4)) hv6) hv7

theorem findSplitDivisorFwdG_touch (Mb Ab Qb Cb w T p : Nat) (hw : 1 ≤ w) :
    Touch (fun i =>
      (p ≤ i ∧ i < p + findSplitDivisorSize w T) ∨
      (Mb ≤ i ∧ i < Mb + (w + 1)) ∨ (Ab ≤ i ∧ i < Ab + (w + 1)) ∨
      (Qb ≤ i ∧ i < Qb + (w + 1)) ∨ (Cb ≤ i ∧ i < Cb + (w + 1)))
      (findSplitDivisorFwdG Mb Ab Qb Cb w T p) := by
  unfold findSplitDivisorFwdG
  let P : Nat → Prop := fun i =>
    (p ≤ i ∧ i < p + findSplitDivisorSize w T) ∨
    (Mb ≤ i ∧ i < Mb + (w + 1)) ∨ (Ab ≤ i ∧ i < Ab + (w + 1)) ∨
    (Qb ≤ i ∧ i < Qb + (w + 1)) ∨ (Cb ≤ i ∧ i < Cb + (w + 1))
  have ht1 : Touch P (clampPairG Mb Ab (p + fsdOffSm w) (p + fsdOffSa w) w (p + fsdOffSub w T)) :=
    touch_mono (fun i hi => by
      dsimp only [P]
      simp only [findSplitDivisorSize, fsdOffSub, fsdSubSize, fsdFlagsSize, fsdOffSm, fsdOffSa] at hi ⊢
      rcases hi with h | h | h | h | h
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inl (by omega)
      · exact Or.inl (by omega)) (clampPairG_touch _ _ _ _ w _ hw)
  have ht2 : Touch P (clampPairG Qb Cb (p + fsdOffSq w) (p + fsdOffSc w) w (p + fsdOffSub w T)) :=
    touch_mono (fun i hi => by
      dsimp only [P]
      simp only [findSplitDivisorSize, fsdOffSub, fsdSubSize, fsdFlagsSize, fsdOffSq, fsdOffSc] at hi ⊢
      rcases hi with h | h | h | h | h
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      · exact Or.inl (by omega)
      · exact Or.inl (by omega)) (clampPairG_touch _ _ _ _ w _ hw)
  have htx : Touch P [AG.x (p + fsdOffGb w + 1)] := by
    intro g hg; simp at hg; subst hg; dsimp only [P]
    simp only [findSplitDivisorSize, fsdOffSub, fsdSubSize, fsdFlagsSize, fsdOffGb]
    exact Or.inl (by omega)
  have ht3 : Touch P (tryCandStepG Mb (p + fsdOffDb w) (p + fsdOffGb w) (p + fsdOffFlags w) w (p + fsdOffSub w T)) :=
    touch_mono (fun i hi => by
      dsimp only [P]
      simp only [findSplitDivisorSize, fsdOffSub, fsdSubSize, fsdFlagsSize, fsdOffDb, fsdOffGb, fsdOffFlags] at hi ⊢
      rcases hi with h | rfl | h | h | h
      · exact Or.inl (by omega)
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl h)
      · exact Or.inl (by omega)
      · exact Or.inl (by omega)) (tryCandStepG_touch _ _ _ _ w _)
  have ht4 : Touch P (gcdCleanG (p + fsdOffSa w) (p + fsdOffSm w) (p + fsdOffGb w) w (p + fsdOffSub w T)) :=
    touch_mono (fun i hi => by
      dsimp only [P]
      simp only [findSplitDivisorSize, fsdOffSub, fsdSubSize, fsdFlagsSize, fsdOffSm, fsdOffSa, fsdOffGb] at hi ⊢
      rcases hi with h | h | h | h <;> exact Or.inl (by omega)) (gcdCleanG_touch _ _ _ w _)
  have ht5 : Touch P (tryCandStepG Mb (p + fsdOffDb w) (p + fsdOffGb w) (p + fsdOffFlags w + 1) w (p + fsdOffSub w T)) :=
    touch_mono (fun i hi => by
      dsimp only [P]
      simp only [findSplitDivisorSize, fsdOffSub, fsdSubSize, fsdFlagsSize, fsdOffDb, fsdOffGb, fsdOffFlags] at hi ⊢
      rcases hi with h | rfl | h | h | h
      · exact Or.inl (by omega)
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl h)
      · exact Or.inl (by omega)
      · exact Or.inl (by omega)) (tryCandStepG_touch _ _ _ _ w _)
  have ht6 : Touch P (scanNthRootsG Mb (p + fsdOffDb w) (p + fsdOffGb w) (p + fsdOffFlags w)
      (p + fsdOffSub w T) w w) :=
    touch_mono (fun i hi => by
      dsimp only [P]
      simp only [findSplitDivisorSize, fsdOffSub, fsdSubSize, fsdFlagsSize, fsdOffDb, fsdOffGb, fsdOffFlags] at hi ⊢
      rcases hi with h | h | h | h | h
      · exact Or.inl (by omega)
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl h)
      · exact Or.inl (by omega)
      · exact Or.inl (by omega)) (scanNthRootsG_touch _ _ _ _ _ w w (Nat.le_refl w))
  have ht7 : Touch P (scanCFCandsG Mb (p + fsdOffSm w) (p + fsdOffSa w) (p + fsdOffSq w)
      (p + fsdOffSc w) (p + fsdOffDb w) (p + fsdOffGb w) (p + fsdOffFlags w)
      (p + fsdOffSub w T) w T) :=
    touch_mono (fun i hi => by
      dsimp only [P]
      simp only [findSplitDivisorSize, fsdOffSub, fsdSubSize, fsdFlagsSize,
        fsdOffSm, fsdOffSa, fsdOffSq, fsdOffSc, fsdOffDb, fsdOffGb, fsdOffFlags] at hi ⊢
      rcases hi with h | h | h | h | h | h | h | h | h
      · exact Or.inl (by omega)
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl h)
      · exact Or.inl (by omega)
      · exact Or.inl (by omega)
      · exact Or.inl (by omega)
      · exact Or.inl (by omega)
      · exact Or.inl (by omega)
      · exact Or.inl (by omega)) (scanCFCandsG_touch _ _ _ _ _ _ _ _ _ w T T (Nat.le_refl T))
  exact touch_append (touch_append (touch_append (touch_append (touch_append ht1 ht2)
    (touch_append (touch_append htx ht3) htx)) (touch_append (touch_append ht4 ht5) ht4)) ht6) ht7

theorem findSplitDivisorG_valid (Mb Ab Qb Cb OutD w T p : Nat) (hw : 1 ≤ w)
    (hM : Out Mb (w + 1) p (findSplitDivisorSize w T))
    (hA : Out Ab (w + 1) p (findSplitDivisorSize w T))
    (hQ : Out Qb (w + 1) p (findSplitDivisorSize w T))
    (hC : Out Cb (w + 1) p (findSplitDivisorSize w T))
    (hO : Out OutD (w + 1) p (findSplitDivisorSize w T)) :
    Valid (findSplitDivisorG Mb Ab Qb Cb OutD w T p) := by
  unfold findSplitDivisorG
  have hvf := findSplitDivisorFwdG_valid Mb Ab Qb Cb w T p hw hM hA hQ hC
  unfold Out findSplitDivisorSize fsdOffSub fsdSubSize fsdFlagsSize fsdOffDb at *
  exact valid_append (valid_append hvf (copyG_valid _ _ _ (hO.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))))) (valid_reverse hvf)

theorem findSplitDivisorG_touch (Mb Ab Qb Cb OutD w T p : Nat) (hw : 1 ≤ w) :
    Touch (fun i =>
      (p ≤ i ∧ i < p + findSplitDivisorSize w T) ∨
      (Mb ≤ i ∧ i < Mb + (w + 1)) ∨ (Ab ≤ i ∧ i < Ab + (w + 1)) ∨
      (Qb ≤ i ∧ i < Qb + (w + 1)) ∨ (Cb ≤ i ∧ i < Cb + (w + 1)) ∨
      (OutD ≤ i ∧ i < OutD + (w + 1))) (findSplitDivisorG Mb Ab Qb Cb OutD w T p) := by
  unfold findSplitDivisorG
  let P : Nat → Prop := fun i =>
    (p ≤ i ∧ i < p + findSplitDivisorSize w T) ∨
    (Mb ≤ i ∧ i < Mb + (w + 1)) ∨ (Ab ≤ i ∧ i < Ab + (w + 1)) ∨
    (Qb ≤ i ∧ i < Qb + (w + 1)) ∨ (Cb ≤ i ∧ i < Cb + (w + 1)) ∨
    (OutD ≤ i ∧ i < OutD + (w + 1))
  have htf : Touch P (findSplitDivisorFwdG Mb Ab Qb Cb w T p) :=
    touch_mono (fun i hi => by
      dsimp only [P]
      rcases hi with h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      (findSplitDivisorFwdG_touch Mb Ab Qb Cb w T p hw)
  have htc : Touch P (copyG (p + fsdOffDb w) OutD (w + 1)) :=
    touch_mono (fun i hi => by
      dsimp only [P]
      simp only [findSplitDivisorSize, fsdOffSub, fsdSubSize, fsdFlagsSize, fsdOffDb] at hi ⊢
      rcases hi with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
      (copyG_touch (p + fsdOffDb w) OutD (w + 1))
  exact touch_append (touch_append htf htc) (touch_reverse htf)

/-- After both `clampPairG` stages of `findSplitDivisorFwdG`. -/
private theorem fsd_after_clamps (Mb Ab Qb Cb w T p : Nat) (hw : 1 ≤ w) (σ : Asg)
    (hM : Out Mb (w + 1) p (findSplitDivisorSize w T))
    (hA : Out Ab (w + 1) p (findSplitDivisorSize w T))
    (hQ : Out Qb (w + 1) p (findSplitDivisorSize w T))
    (hC : Out Cb (w + 1) p (findSplitDivisorSize w T))
    (hz : ∀ i, p ≤ i → i < p + findSplitDivisorSize w T → σ i = false)
    (hMw : val σ Mb (w + 1) ≤ 2 ^ w)
    (hQw : val σ Qb (w + 1) ≤ 2 ^ w) :
    let M := val σ Mb (w + 1)
    let a := val σ Ab (w + 1)
    let Q := val σ Qb (w + 1)
    let c := val σ Cb (w + 1)
    let sm := p
    let sa := p + (w + 1)
    let sq := p + 2 * (w + 1)
    let sc := p + 3 * (w + 1)
    let sub := p + (6 * (w + 1) + (3 + w + T))
    let σ2 := run (clampPairG Qb Cb sq sc w sub) (run (clampPairG Mb Ab sm sa w sub) σ)
    (∀ i, p + 4 * (w + 1) ≤ i →
        i < sub + (clampPairSize w + gcdSize w + nrSize (w + 1) w + cfCandSize w T + tryCandSize w) →
        σ2 i = false) ∧
    val σ2 Mb (w + 1) = M ∧
    val σ2 sm (w + 1) = safeM M ∧
    val σ2 sa (w + 1) = safeA M a ∧
    val σ2 sq (w + 1) = safeM Q ∧
    val σ2 sc (w + 1) = safeA Q c := by
  intro M a Q c
  have hM_le : M ≤ 2 ^ w := hMw
  have hQ_le : Q ≤ 2 ^ w := hQw
  let sm := p
  let sa := p + (w + 1)
  let sq := p + 2 * (w + 1)
  let sc := p + 3 * (w + 1)
  let sub := p + (6 * (w + 1) + (3 + w + T))
  let σ2 := run (clampPairG Qb Cb sq sc w sub) (run (clampPairG Mb Ab sm sa w sub) σ)
  unfold Out findSplitDivisorSize fsdOffSub fsdSubSize fsdFlagsSize at hM hA hQ hC
  have hz' : ∀ i, p ≤ i → i < sub + (clampPairSize w + gcdSize w + nrSize (w + 1) w + cfCandSize w T + tryCandSize w) → σ i = false := by
    intro i hi1 hi2
    exact hz i hi1 (by unfold findSplitDivisorSize fsdOffSub fsdSubSize fsdFlagsSize; omega)
  have hcl1 := clampPairG_spec Mb Ab sm sa w sub hw
    (hM.imp (fun h => (by omega)) (fun h => (by omega)))
    (hA.imp (fun h => (by omega)) (fun h => (by omega)))
    (by unfold Out; omega) (by unfold Out; omega)
    (hM.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))
    (hA.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))
    (hM.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))
    (hA.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))
    (by omega) σ (fun i hi1 hi2 => hz' i (by omega) (by omega))
  set σ1 := run (clampPairG Mb Ab sm sa w sub) σ
  have hσ1 : ∀ i, σ1 i =
      if sm ≤ i ∧ i < sm + (w + 1) then natBit (safeM M) (i - sm)
      else if sa ≤ i ∧ i < sa + (w + 1) then natBit (safeA M a) (i - sa)
      else σ i := by
    intro i; rw [show σ1 i = _ from congrFun hcl1 i]
    by_cases h1 : sm ≤ i ∧ i < sm + (w + 1)
    · simp [h1, hz' i (by omega) (by omega), M]
    · by_cases h2 : sa ≤ i ∧ i < sa + (w + 1)
      · simp [h1, h2, hz' i (by omega) (by omega), M, a]
      · simp [h1, h2]
  have hQ1 : val σ1 Qb (w + 1) = Q := val_congr (fun i hi1 hi2 => by
    rw [hσ1 i]; simp [show ¬ (sm ≤ i ∧ i < sm + (w + 1)) by rcases hQ with h | h <;> omega,
                      show ¬ (sa ≤ i ∧ i < sa + (w + 1)) by rcases hQ with h | h <;> omega])
  have hC1 : val σ1 Cb (w + 1) = c := val_congr (fun i hi1 hi2 => by
    rw [hσ1 i]; simp [show ¬ (sm ≤ i ∧ i < sm + (w + 1)) by rcases hC with h | h <;> omega,
                      show ¬ (sa ≤ i ∧ i < sa + (w + 1)) by rcases hC with h | h <;> omega])
  have hcl2 := clampPairG_spec Qb Cb sq sc w sub hw
    (hQ.imp (fun h => (by omega)) (fun h => (by omega)))
    (hC.imp (fun h => (by omega)) (fun h => (by omega)))
    (by unfold Out; omega) (by unfold Out; omega)
    (hQ.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))
    (hC.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))
    (hQ.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))
    (hC.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))
    (by omega) σ1
    (fun i hi1 hi2 => by rw [hσ1 i]; simp [show ¬ (sm ≤ i ∧ i < sm + (w + 1)) by omega, show ¬ (sa ≤ i ∧ i < sa + (w + 1)) by omega, hz' i (by omega) (by omega)])
  have hσ2_eq : σ2 = run (clampPairG Qb Cb sq sc w sub) σ1 := rfl
  have hσ2 : ∀ i, σ2 i =
      if sq ≤ i ∧ i < sq + (w + 1) then natBit (safeM Q) (i - sq)
      else if sc ≤ i ∧ i < sc + (w + 1) then natBit (safeA Q c) (i - sc)
      else σ1 i := by
    intro i; rw [hσ2_eq, show run (clampPairG Qb Cb sq sc w sub) σ1 i = _ from congrFun hcl2 i, hQ1, hC1]
    by_cases h1 : sq ≤ i ∧ i < sq + (w + 1)
    · simp [h1, hσ1 i, show ¬ (sm ≤ i ∧ i < sm + (w + 1)) by omega, show ¬ (sa ≤ i ∧ i < sa + (w + 1)) by omega, hz' i (by omega) (by omega)]
    · by_cases h2 : sc ≤ i ∧ i < sc + (w + 1)
      · simp [h1, h2, hσ1 i, show ¬ (sm ≤ i ∧ i < sm + (w + 1)) by omega, show ¬ (sa ≤ i ∧ i < sa + (w + 1)) by omega, hz' i (by omega) (by omega)]
      · simp [h1, h2]
  have hσ2_rest : ∀ i, p + 4 * (w + 1) ≤ i → i < sub + (clampPairSize w + gcdSize w + nrSize (w + 1) w + cfCandSize w T + tryCandSize w) → σ2 i = false := by
    intro i hi1 hi2
    rw [hσ2 i]
    simp [show ¬ (sq ≤ i ∧ i < sq + (w + 1)) by omega, show ¬ (sc ≤ i ∧ i < sc + (w + 1)) by omega,
      hσ1 i, show ¬ (sm ≤ i ∧ i < sm + (w + 1)) by omega, show ¬ (sa ≤ i ∧ i < sa + (w + 1)) by omega,
      hz' i (by omega) hi2]
  have hM2 : val σ2 Mb (w + 1) = M := val_congr (fun i hi1 hi2 => by
    rw [hσ2 i]
    have h1 : ¬ (sq ≤ i ∧ i < sq + (w + 1)) := by rcases hM with h | h <;> omega
    have h2 : ¬ (sc ≤ i ∧ i < sc + (w + 1)) := by rcases hM with h | h <;> omega
    have h3 : ¬ (sm ≤ i ∧ i < sm + (w + 1)) := by rcases hM with h | h <;> omega
    have h4 : ¬ (sa ≤ i ∧ i < sa + (w + 1)) := by rcases hM with h | h <;> omega
    simp [h1, h2, hσ1 i, h3, h4])
  have hSm2 : val σ2 sm (w + 1) = safeM M := by
    have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
    have hlt : safeM M < 2 ^ (w + 1) := by have := safeM_le M w hw hM_le; rw [Nat.pow_succ]; omega
    rw [val_natBit (w + 1) sm (safeM M) σ2 (fun k hk => by
      rw [hσ2 (sm + k)]; simp [show ¬ (sq ≤ sm + k ∧ sm + k < sq + (w + 1)) by omega, show ¬ (sc ≤ sm + k ∧ sm + k < sc + (w + 1)) by omega, hσ1 (sm + k), show sm ≤ sm + k ∧ sm + k < sm + (w + 1) by omega]), Nat.mod_eq_of_lt hlt]
  have hSa2 : val σ2 sa (w + 1) = safeA M a := by
    have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
    have hlt : safeA M a < 2 ^ (w + 1) := by
      have h1 := safeA_lt M a; have h2 := safeM_le M w hw hM_le; rw [Nat.pow_succ]; omega
    rw [val_natBit (w + 1) sa (safeA M a) σ2 (fun k hk => by
      rw [hσ2 (sa + k)]; simp [show ¬ (sq ≤ sa + k ∧ sa + k < sq + (w + 1)) by omega, show ¬ (sc ≤ sa + k ∧ sa + k < sc + (w + 1)) by omega, hσ1 (sa + k), show ¬ (sm ≤ sa + k ∧ sa + k < sm + (w + 1)) by omega, show sa ≤ sa + k ∧ sa + k < sa + (w + 1) by omega]), Nat.mod_eq_of_lt hlt]
  have hSq2 : val σ2 sq (w + 1) = safeM Q := by
    have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
    have hlt : safeM Q < 2 ^ (w + 1) := by have := safeM_le Q w hw hQ_le; rw [Nat.pow_succ]; omega
    rw [val_natBit (w + 1) sq (safeM Q) σ2 (fun k hk => by
      rw [hσ2 (sq + k)]; simp [show sq ≤ sq + k ∧ sq + k < sq + (w + 1) by omega]), Nat.mod_eq_of_lt hlt]
  have hSc2 : val σ2 sc (w + 1) = safeA Q c := by
    have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
    have hlt : safeA Q c < 2 ^ (w + 1) := by
      have h1 := safeA_lt Q c; have h2 := safeM_le Q w hw hQ_le; rw [Nat.pow_succ]; omega
    rw [val_natBit (w + 1) sc (safeA Q c) σ2 (fun k hk => by
      rw [hσ2 (sc + k)]; simp [show ¬ (sq ≤ sc + k ∧ sc + k < sq + (w + 1)) by omega, show sc ≤ sc + k ∧ sc + k < sc + (w + 1) by omega]), Nat.mod_eq_of_lt hlt]
  exact ⟨hσ2_rest, hM2, hSm2, hSa2, hSq2, hSc2⟩

/-- After trying candidate `2`. -/
private theorem fsd_after_try2 (Mb w T p : Nat) (hw : 1 ≤ w)
    (hM : Out Mb (w + 1) p (findSplitDivisorSize w T))
    (σ2 : Asg)
    (hσ2_rest : ∀ i, p + 4 * (w + 1) ≤ i →
        i < (p + (6 * (w + 1) + (3 + w + T))) +
          (clampPairSize w + gcdSize w + nrSize (w + 1) w + cfCandSize w T + tryCandSize w) →
        σ2 i = false) :
    let M := val σ2 Mb (w + 1)
    let db := p + 4 * (w + 1)
    let gb := p + 5 * (w + 1)
    let fl := p + 6 * (w + 1)
    let sub := p + (6 * (w + 1) + (3 + w + T))
    let σ3 := run [AG.x (gb + 1)] (run (tryCandStepG Mb db gb fl w sub)
      (run [AG.x (gb + 1)] σ2))
    (∀ i, ¬ (db ≤ i ∧ i < db + (w + 1)) → i ≠ fl → σ3 i = σ2 i) ∧
    val σ3 db (w + 1) = pickFirstDiv M 0 2 := by
  intro M
  let db := p + 4 * (w + 1)
  let gb := p + 5 * (w + 1)
  let fl := p + 6 * (w + 1)
  let sub := p + (6 * (w + 1) + (3 + w + T))
  let σ3 := run [AG.x (gb + 1)] (run (tryCandStepG Mb db gb fl w sub)
    (run [AG.x (gb + 1)] σ2))
  unfold Out findSplitDivisorSize fsdOffSub fsdSubSize fsdFlagsSize at hM
  set σ2x := run [AG.x (gb + 1)] σ2
  have hσ2x : ∀ i, σ2x i = if i = gb + 1 then !σ2 i else σ2 i := fun i => by simp [σ2x, run, AG.step]
  have hGb2x : val σ2x gb (w + 1) = 2 := by
    have hlt : 2 < 2 ^ (w + 1) := by
      have : 2 ≤ 2 ^ w := by simpa using Nat.pow_le_pow_right (by omega : 0 < 2) hw
      rw [Nat.pow_succ]; omega
    rw [val_natBit (w + 1) gb 2 σ2x (fun k hk => by
      rw [hσ2x (gb + k)]
      by_cases hk1 : k = 1
      · subst hk1; simp [hσ2_rest (gb + 1) (by omega) (by omega), natBit]
      · have hne : gb + k ≠ gb + 1 := by omega
        simp only [hne, ↓reduceIte, hσ2_rest (gb + k) (by omega) (by omega)]
        unfold natBit
        cases k with
        | zero => simp
        | succ k' =>
          cases k' with
          | zero => omega
          | succ k'' =>
            have hpow : 4 ≤ 2 ^ (k'' + 2) := by
              have : 2 ^ 2 ≤ 2 ^ (k'' + 2) := Nat.pow_le_pow_right (by omega) (by omega)
              omega
            have hdiv : 2 / 2 ^ (k'' + 2) = 0 := Nat.div_eq_of_lt (by omega)
            simp [hdiv]), Nat.mod_eq_of_lt hlt]
  have h2_le : val σ2x gb (w + 1) ≤ 2 ^ w := by
    rw [hGb2x]; simpa using Nat.pow_le_pow_right (by omega : 0 < 2) hw
  have htry0 := tryCandStepG_spec Mb db gb fl w sub hw σ2x
    (hM.imp (fun h => (by omega)) (fun h => (by omega)))
    (by unfold Out; omega) (by unfold Out; omega)
    (by omega) (hM.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))
    (by omega) (by omega) (by omega)
    (fun i hi1 hi2 => by rw [hσ2x i]; simp [show i ≠ gb + 1 by omega, hσ2_rest i (by omega) (by omega)])
    (by rw [hσ2x fl]; simp [show fl ≠ gb + 1 by omega, hσ2_rest fl (by omega) (by omega)])
    h2_le
  have hσ3_eq : ∀ i, ¬ (db ≤ i ∧ i < db + (w + 1)) → i ≠ fl → σ3 i = σ2 i := by
    intro i hnotD hnotF
    have h1 : σ3 i = if i = gb + 1 then !(run (tryCandStepG Mb db gb fl w sub) σ2x i)
        else run (tryCandStepG Mb db gb fl w sub) σ2x i := by
      simp [σ3, σ2x, run, AG.step]
    rw [h1, htry0.1 i hnotD hnotF, hσ2x i]
    by_cases heq : i = gb + 1 <;> simp [heq]
  have hD3 : val σ3 db (w + 1) = pickFirstDiv M 0 2 := by
    have hD3' : val σ3 db (w + 1) = val (run (tryCandStepG Mb db gb fl w sub) σ2x) db (w + 1) :=
      val_congr (fun i hi1 hi2 => by simp [σ3, σ2x, run, AG.step, show i ≠ gb + 1 by omega])
    have hM2x : val σ2x Mb (w + 1) = M :=
      val_congr (fun i hi1 hi2 => by rw [hσ2x i]; simp [show i ≠ gb + 1 by rcases hM with h | h <;> omega])
    have hD2x : val σ2x db (w + 1) = 0 :=
      val_zero (fun i hi1 hi2 => by rw [hσ2x i]; simp [show i ≠ gb + 1 by omega, hσ2_rest i (by omega) (by omega)])
    rw [hD3', htry0.2.2, hM2x, hD2x, hGb2x]
  exact ⟨hσ3_eq, hD3⟩

/-- After the direct GCD candidate stage. -/
private theorem fsd_after_gcd (Mb w T p : Nat) (hw : 1 ≤ w) (M a : Nat)
    (hM : Out Mb (w + 1) p (findSplitDivisorSize w T))
    (hMw : M ≤ 2 ^ w)
    (σ2 σ3 : Asg)
    (hσ2_rest : ∀ i, p + 4 * (w + 1) ≤ i →
        i < (p + (6 * (w + 1) + (3 + w + T))) +
          (clampPairSize w + gcdSize w + nrSize (w + 1) w + cfCandSize w T + tryCandSize w) →
        σ2 i = false)
    (hM2 : val σ2 Mb (w + 1) = M)
    (hSm2 : val σ2 p (w + 1) = safeM M)
    (hSa2 : val σ2 (p + (w + 1)) (w + 1) = safeA M a)
    (hσ3_eq : ∀ i, ¬ (p + 4 * (w + 1) ≤ i ∧ i < p + 4 * (w + 1) + (w + 1)) →
        i ≠ p + 6 * (w + 1) → σ3 i = σ2 i)
    (hD3 : val σ3 (p + 4 * (w + 1)) (w + 1) = pickFirstDiv M 0 2) :
    let db := p + 4 * (w + 1)
    let gb := p + 5 * (w + 1)
    let fl := p + 6 * (w + 1)
    let sm := p
    let sa := p + (w + 1)
    let sub := p + (6 * (w + 1) + (3 + w + T))
    let σ4 := run (gcdCleanG sa sm gb w sub)
      (run (tryCandStepG Mb db gb (fl + 1) w sub)
        (run (gcdCleanG sa sm gb w sub) σ3))
    (∀ i, ¬ (db ≤ i ∧ i < db + (w + 1)) → i ≠ fl → i ≠ fl + 1 → σ4 i = σ2 i) ∧
    val σ4 db (w + 1) = pickFirstDiv M (pickFirstDiv M 0 2) (Nat.gcd M (safeA M a)) ∧
    val σ4 Mb (w + 1) = M := by
  let db := p + 4 * (w + 1)
  let gb := p + 5 * (w + 1)
  let fl := p + 6 * (w + 1)
  let sm := p
  let sa := p + (w + 1)
  let sub := p + (6 * (w + 1) + (3 + w + T))
  let σ4 := run (gcdCleanG sa sm gb w sub)
    (run (tryCandStepG Mb db gb (fl + 1) w sub)
      (run (gcdCleanG sa sm gb w sub) σ3))
  unfold Out findSplitDivisorSize fsdOffSub fsdSubSize fsdFlagsSize at hM
  have hSm3 : val σ3 sm (w + 1) = safeM M := by rw [← hSm2]; exact val_congr (fun i hi1 hi2 => hσ3_eq i (by omega) (by omega))
  have hSa3 : val σ3 sa (w + 1) = safeA M a := by rw [← hSa2]; exact val_congr (fun i hi1 hi2 => hσ3_eq i (by omega) (by omega))
  have hgcd1 := gcdCleanG_spec sa sm gb w sub σ3
    (by unfold Out; omega) (by unfold Out; omega) (by unfold Out; omega)
    (by omega) (by omega) (by omega)
    (fun i hi1 hi2 => by rw [hσ3_eq i (by omega) (by omega)]; exact hσ2_rest i (by omega) (by omega))
    (by rw [hSm3]; exact safeM_ge_two M) (by rw [hSm3]; exact safeM_le M w hw hMw)
    (by rw [hSa3, hSm3]; exact safeA_lt M a)
  set σ3g := run (gcdCleanG sa sm gb w sub) σ3
  have hσ3g : ∀ i, σ3g i = if gb ≤ i ∧ i < gb + (w + 1)
      then natBit (Nat.gcd (safeM M) (safeA M a)) (i - gb) else σ3 i := by
    intro i; rw [show σ3g i = _ from congrFun hgcd1 i, hSm3, hSa3]
    by_cases hi : gb ≤ i ∧ i < gb + (w + 1)
    · simp [hi, hσ3_eq i (by omega) (by omega), hσ2_rest i (by omega) (by omega)]
    · simp [hi]
  have hgcd_le : Nat.gcd (safeM M) (safeA M a) ≤ 2 ^ w :=
    Nat.le_trans (Nat.le_of_dvd (by have := safeM_ge_two M; omega) (Nat.gcd_dvd_left _ _)) (safeM_le M w hw hMw)
  have hGb3g : val σ3g gb (w + 1) = Nat.gcd (safeM M) (safeA M a) := by
    have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
    have hlt : Nat.gcd (safeM M) (safeA M a) < 2 ^ (w + 1) := by
      have := hgcd_le; rw [Nat.pow_succ]; omega
    rw [val_natBit (w + 1) gb (Nat.gcd (safeM M) (safeA M a)) σ3g (fun k hk => by
      rw [hσ3g (gb + k)]; simp [show gb ≤ gb + k ∧ gb + k < gb + (w + 1) by omega]), Nat.mod_eq_of_lt hlt]
  have htry1 := tryCandStepG_spec Mb db gb (fl + 1) w sub hw σ3g
    (hM.imp (fun h => (by omega)) (fun h => (by omega)))
    (by unfold Out; omega) (by unfold Out; omega)
    (by omega) (hM.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))
    (by omega) (by omega) (by omega)
    (fun i hi1 hi2 => by rw [hσ3g i]; simp [show ¬ (gb ≤ i ∧ i < gb + (w + 1)) by omega, hσ3_eq i (by omega) (by omega), hσ2_rest i (by omega) (by omega)])
    (by rw [hσ3g (fl + 1)]; simp [show ¬ (gb ≤ fl + 1 ∧ fl + 1 < gb + (w + 1)) by omega, hσ3_eq (fl + 1) (by omega) (by omega), hσ2_rest (fl + 1) (by omega) (by omega)])
    (by rw [hGb3g]; exact hgcd_le)
  set σ3t := run (tryCandStepG Mb db gb (fl + 1) w sub) σ3g
  have hSm3t : val σ3t sm (w + 1) = safeM M := by
    rw [← hSm3]; exact val_congr (fun i hi1 hi2 => by rw [htry1.1 i (by omega) (by omega), hσ3g i]; simp [show ¬ (gb ≤ i ∧ i < gb + (w + 1)) by omega])
  have hSa3t : val σ3t sa (w + 1) = safeA M a := by
    rw [← hSa3]; exact val_congr (fun i hi1 hi2 => by rw [htry1.1 i (by omega) (by omega), hσ3g i]; simp [show ¬ (gb ≤ i ∧ i < gb + (w + 1)) by omega])
  have hgcd2 := gcdCleanG_spec sa sm gb w sub σ3t
    (by unfold Out; omega) (by unfold Out; omega) (by unfold Out; omega)
    (by omega) (by omega) (by omega)
    (fun i hi1 hi2 => by rw [htry1.1 i (by omega) (by omega), hσ3g i]; simp [show ¬ (gb ≤ i ∧ i < gb + (w + 1)) by omega, hσ3_eq i (by omega) (by omega), hσ2_rest i (by omega) (by omega)])
    (by rw [hSm3t]; exact safeM_ge_two M) (by rw [hSm3t]; exact safeM_le M w hw hMw)
    (by rw [hSa3t, hSm3t]; exact safeA_lt M a)
  have hσ4_eq : ∀ i, ¬ (db ≤ i ∧ i < db + (w + 1)) → i ≠ fl → i ≠ fl + 1 → σ4 i = σ2 i := by
    intro i hnotD hnotF0 hnotF1
    have hσ4i : σ4 i = run (gcdCleanG sa sm gb w sub) σ3t i := rfl
    rw [hσ4i, show run (gcdCleanG sa sm gb w sub) σ3t i = _ from congrFun hgcd2 i, hSm3t, hSa3t]
    by_cases hi : gb ≤ i ∧ i < gb + (w + 1)
    · simp only [hi, and_self, ↓reduceIte, htry1.1 i hnotD hnotF1, hσ3g i, Bool.xor_self]
      exact (hσ2_rest i (by omega) (by omega)).symm
    · simp only [hi, ↓reduceIte]
      rw [htry1.1 i hnotD hnotF1, hσ3g i]
      simp only [hi, ↓reduceIte]
      exact hσ3_eq i hnotD hnotF0
  have hD4 : val σ4 db (w + 1) = pickFirstDiv M (pickFirstDiv M 0 2) (Nat.gcd M (safeA M a)) := by
    have hD4' : val σ4 db (w + 1) = val σ3t db (w + 1) :=
      val_congr (fun i hi1 hi2 => by
        have hσ4i : σ4 i = run (gcdCleanG sa sm gb w sub) σ3t i := rfl
        rw [hσ4i, show run (gcdCleanG sa sm gb w sub) σ3t i = _ from congrFun hgcd2 i]
        simp [show ¬ (gb ≤ i ∧ i < gb + (w + 1)) by omega])
    have hM3g : val σ3g Mb (w + 1) = M := by
      rw [← hM2]; exact val_congr (fun i hi1 hi2 => by rw [hσ3g i]; simp [show ¬ (gb ≤ i ∧ i < gb + (w + 1)) by rcases hM with h | h <;> omega, hσ3_eq i (by rcases hM with h | h <;> omega) (by rcases hM with h | h <;> omega)])
    have hD3g : val σ3g db (w + 1) = pickFirstDiv M 0 2 := by
      rw [← hD3]; exact val_congr (fun i hi1 hi2 => by rw [hσ3g i]; simp [show ¬ (gb ≤ i ∧ i < gb + (w + 1)) by omega])
    rw [hD4', htry1.2.2, hM3g, hD3g, hGb3g]
    by_cases hM2c : 2 ≤ M
    · rw [safeM_eq_of_ge hM2c]
    · have hMlt : M < 2 := by omega
      simp [pickFirstDiv_lt_two hMlt]
  have hM4 : val σ4 Mb (w + 1) = M := by
    rw [← hM2]; exact val_congr (fun i hi1 hi2 => hσ4_eq i (by rcases hM with h | h <;> omega) (by rcases hM with h | h <;> omega) (by rcases hM with h | h <;> omega))
  exact ⟨hσ4_eq, hD4, hM4⟩

/-- After scanning nth-roots and CF candidates. -/
private theorem fsd_after_scans (Mb w T p : Nat) (hw : 1 ≤ w) (M a Q c : Nat)
    (hM : Out Mb (w + 1) p (findSplitDivisorSize w T))
    (hMw : M ≤ 2 ^ w) (hQw : Q ≤ 2 ^ w)
    (σ2 σ4 : Asg)
    (hσ2_rest : ∀ i, p + 4 * (w + 1) ≤ i →
        i < (p + (6 * (w + 1) + (3 + w + T))) +
          (clampPairSize w + gcdSize w + nrSize (w + 1) w + cfCandSize w T + tryCandSize w) →
        σ2 i = false)
    (hSm2 : val σ2 p (w + 1) = safeM M)
    (hSa2 : val σ2 (p + (w + 1)) (w + 1) = safeA M a)
    (hSq2 : val σ2 (p + 2 * (w + 1)) (w + 1) = safeM Q)
    (hSc2 : val σ2 (p + 3 * (w + 1)) (w + 1) = safeA Q c)
    (hσ4_eq : ∀ i, ¬ (p + 4 * (w + 1) ≤ i ∧ i < p + 4 * (w + 1) + (w + 1)) →
        i ≠ p + 6 * (w + 1) → i ≠ p + 6 * (w + 1) + 1 → σ4 i = σ2 i)
    (hD4 : val σ4 (p + 4 * (w + 1)) (w + 1) =
        pickFirstDiv M (pickFirstDiv M 0 2) (Nat.gcd M (safeA M a)))
    (hM4 : val σ4 Mb (w + 1) = M) :
    let db := p + 4 * (w + 1)
    let gb := p + 5 * (w + 1)
    let fl := p + 6 * (w + 1)
    let sm := p
    let sa := p + (w + 1)
    let sq := p + 2 * (w + 1)
    let sc := p + 3 * (w + 1)
    let sub := p + (6 * (w + 1) + (3 + w + T))
    val (run (scanCFCandsG Mb sm sa sq sc db gb fl sub w T)
        (run (scanNthRootsG Mb db gb fl sub w w) σ4)) db (w + 1) =
      findSplitDivisor M (safeA M a) (safeM Q) (safeA Q c) w T := by
  let db := p + 4 * (w + 1)
  let gb := p + 5 * (w + 1)
  let fl := p + 6 * (w + 1)
  let sm := p
  let sa := p + (w + 1)
  let sq := p + 2 * (w + 1)
  let sc := p + 3 * (w + 1)
  let sub := p + (6 * (w + 1) + (3 + w + T))
  unfold Out findSplitDivisorSize fsdOffSub fsdSubSize fsdFlagsSize at hM
  have hnr := scanNthRootsG_spec Mb db gb fl sub w hw
    (hM.imp (fun h => (by omega)) (fun h => (by omega)))
    (by unfold Out; omega) (by unfold Out; omega) (by omega)
    (hM.imp (fun h => (by omega)) (fun h => (by omega)))
    (hM.imp (fun h => (by omega)) (fun h => (by omega)))
    (by omega)
    (hM.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))
    (by omega) (by omega)
    w (Nat.le_refl w) σ4
    (fun i hi1 hi2 => by rw [hσ4_eq i (by omega) (by omega) (by omega)]; exact hσ2_rest i (by omega) (by omega))
    (fun i hi1 hi2 => by rw [hσ4_eq i (by omega) (by omega) (by omega)]; exact hσ2_rest i (by omega) (by omega))
    (fun i hi1 hi2 => by rw [hσ4_eq i (by omega) (by omega) (by omega)]; exact hσ2_rest i (by omega) (by omega))
    (by rw [hM4]; exact hMw)
  set σ5 := run (scanNthRootsG Mb db gb fl sub w w) σ4
  have hM5 : val σ5 Mb (w + 1) = M := by rw [← hM4]; exact val_congr (fun i hi1 hi2 => hnr.1 i (by rcases hM with h | h <;> omega) (by rcases hM with h | h <;> omega))
  have hSm5 : val σ5 sm (w + 1) = safeM M := by rw [← hSm2]; exact val_congr (fun i hi1 hi2 => by rw [hnr.1 i (by omega) (by omega), hσ4_eq i (by omega) (by omega) (by omega)])
  have hSa5 : val σ5 sa (w + 1) = safeA M a := by rw [← hSa2]; exact val_congr (fun i hi1 hi2 => by rw [hnr.1 i (by omega) (by omega), hσ4_eq i (by omega) (by omega) (by omega)])
  have hSq5 : val σ5 sq (w + 1) = safeM Q := by rw [← hSq2]; exact val_congr (fun i hi1 hi2 => by rw [hnr.1 i (by omega) (by omega), hσ4_eq i (by omega) (by omega) (by omega)])
  have hSc5 : val σ5 sc (w + 1) = safeA Q c := by rw [← hSc2]; exact val_congr (fun i hi1 hi2 => by rw [hnr.1 i (by omega) (by omega), hσ4_eq i (by omega) (by omega) (by omega)])
  have hcf := scanCFCandsG_spec Mb sm sa sq sc db gb fl sub w T hw
    (hM.imp (fun h => (by omega)) (fun h => (by omega)))
    (by unfold Out; omega) (by unfold Out; omega) (by unfold Out; omega)
    (by unfold Out; omega) (by unfold Out; omega) (by unfold Out; omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (hM.imp (fun h => (by omega)) (fun h => (by omega)))
    (hM.imp (fun h => (by omega)) (fun h => (by omega)))
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (hM.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    T (Nat.le_refl T) σ5
    (fun i hi1 hi2 => by rw [hnr.1 i (by omega) (by omega), hσ4_eq i (by omega) (by omega) (by omega)]; exact hσ2_rest i (by omega) (by omega))
    (fun i hi1 hi2 => by rw [hnr.1 i (by omega) (by omega), hσ4_eq i (by omega) (by omega) (by omega)]; exact hσ2_rest i (by omega) (by omega))
    (fun i hi1 hi2 => by rw [hnr.1 i (by omega) (by omega), hσ4_eq i (by omega) (by omega) (by omega)]; exact hσ2_rest i (by omega) (by omega))
    (by rw [hSm5, hM5]) (by rw [hM5]; exact hMw)
    (by rw [hSa5, hSm5]; exact safeA_lt M a)
    (by rw [hSq5]; exact safeM_ge_two Q) (by rw [hSq5]; exact safeM_le Q w hw hQw)
    (by rw [hSc5, hSq5]; exact safeA_lt Q c)
  rw [hcf.2, hM5, hSa5, hSq5, hSc5, hnr.2, hM4, hD4]
  rfl

private theorem findSplitDivisorFwdG_val (Mb Ab Qb Cb w T p : Nat) (hw : 1 ≤ w) (σ : Asg)
    (hM : Out Mb (w + 1) p (findSplitDivisorSize w T))
    (hA : Out Ab (w + 1) p (findSplitDivisorSize w T))
    (hQ : Out Qb (w + 1) p (findSplitDivisorSize w T))
    (hC : Out Cb (w + 1) p (findSplitDivisorSize w T))
    (hz : ∀ i, p ≤ i → i < p + findSplitDivisorSize w T → σ i = false)
    (hMw : val σ Mb (w + 1) ≤ 2 ^ w)
    (hQw : val σ Qb (w + 1) ≤ 2 ^ w) :
    let M := val σ Mb (w + 1)
    let a := val σ Ab (w + 1)
    let Q := val σ Qb (w + 1)
    let c := val σ Cb (w + 1)
    val (run (findSplitDivisorFwdG Mb Ab Qb Cb w T p) σ) (p + 4 * (w + 1)) (w + 1) =
      findSplitDivisor M (safeA M a) (safeM Q) (safeA Q c) w T := by
  intro M a Q c
  set fwd := findSplitDivisorFwdG Mb Ab Qb Cb w T p
  set db := p + 4 * (w + 1)
  set sm := p
  set sa := p + (w + 1)
  set sq := p + 2 * (w + 1)
  set sc := p + 3 * (w + 1)
  set gb := p + 5 * (w + 1)
  set fl := p + 6 * (w + 1)
  set sub := p + (6 * (w + 1) + (3 + w + T))
  obtain ⟨hσ2_rest, hM2, hSm2, hSa2, hSq2, hSc2⟩ :=
    fsd_after_clamps Mb Ab Qb Cb w T p hw σ hM hA hQ hC hz hMw hQw
  set σ2 := run (clampPairG Qb Cb sq sc w sub) (run (clampPairG Mb Ab sm sa w sub) σ)
  obtain ⟨hσ3_eq, hD3⟩ := fsd_after_try2 Mb w T p hw hM σ2 hσ2_rest
  have hM2' : val σ2 Mb (w + 1) = M := hM2
  have hD3' : val (run [AG.x (gb + 1)] (run (tryCandStepG Mb db gb fl w sub)
      (run [AG.x (gb + 1)] σ2))) db (w + 1) = pickFirstDiv M 0 2 := by
    rw [hM2'] at hD3; exact hD3
  set σ3 := run [AG.x (gb + 1)] (run (tryCandStepG Mb db gb fl w sub) (run [AG.x (gb + 1)] σ2))
  obtain ⟨hσ4_eq, hD4, hM4⟩ :=
    fsd_after_gcd Mb w T p hw M a hM hMw σ2 σ3 hσ2_rest hM2 hSm2 hSa2 hσ3_eq hD3'
  set σ4 := run (gcdCleanG sa sm gb w sub)
    (run (tryCandStepG Mb db gb (fl + 1) w sub) (run (gcdCleanG sa sm gb w sub) σ3))
  have hscan := fsd_after_scans Mb w T p hw M a Q c hM hMw hQw σ2 σ4
    hσ2_rest hSm2 hSa2 hSq2 hSc2 hσ4_eq hD4 hM4
  have hfwd_eq : run fwd σ =
      run (scanCFCandsG Mb sm sa sq sc db gb fl sub w T)
        (run (scanNthRootsG Mb db gb fl sub w w) σ4) := by
    simp only [fwd, findSplitDivisorFwdG, fsdOffSm, fsdOffSa, fsdOffSq, fsdOffSc, fsdOffDb,
      fsdOffGb, fsdOffFlags, fsdOffSub, fsdFlagsSize, Nat.add_zero, run_append,
      σ4, σ3, σ2, sm, sa, sq, sc, db, gb, fl, sub]
  rw [hfwd_eq]
  exact hscan


theorem findSplitDivisorG_spec (Mb Ab Qb Cb OutD w T p : Nat) (hw : 1 ≤ w) (σ : Asg)
    (hM : Out Mb (w + 1) p (findSplitDivisorSize w T))
    (hA : Out Ab (w + 1) p (findSplitDivisorSize w T))
    (hQ : Out Qb (w + 1) p (findSplitDivisorSize w T))
    (hC : Out Cb (w + 1) p (findSplitDivisorSize w T))
    (hO : Out OutD (w + 1) p (findSplitDivisorSize w T))
    (hOM : OutD + (w + 1) ≤ Mb ∨ Mb + (w + 1) ≤ OutD)
    (hOA : OutD + (w + 1) ≤ Ab ∨ Ab + (w + 1) ≤ OutD)
    (hOQ : OutD + (w + 1) ≤ Qb ∨ Qb + (w + 1) ≤ OutD)
    (hOC : OutD + (w + 1) ≤ Cb ∨ Cb + (w + 1) ≤ OutD)
    (hz : ∀ i, p ≤ i → i < p + findSplitDivisorSize w T → σ i = false)
    (hMw : val σ Mb (w + 1) ≤ 2 ^ w)
    (hQw : val σ Qb (w + 1) ≤ 2 ^ w) :
    let M := val σ Mb (w + 1)
    let a := val σ Ab (w + 1)
    let Q := val σ Qb (w + 1)
    let c := val σ Cb (w + 1)
    let res := findSplitDivisor M (safeA M a) (safeM Q) (safeA Q c) w T
    run (findSplitDivisorG Mb Ab Qb Cb OutD w T p) σ = fun i =>
      if OutD ≤ i ∧ i < OutD + (w + 1) then σ i ^^ natBit res (i - OutD) else σ i := by
  intro M a Q c res
  set fwd := findSplitDivisorFwdG Mb Ab Qb Cb w T p
  set db := p + 4 * (w + 1)
  have hvf := findSplitDivisorFwdG_valid Mb Ab Qb Cb w T p hw hM hA hQ hC
  have htf : Touch (fun i => ¬ (OutD ≤ i ∧ i < OutD + (w + 1))) fwd :=
    touch_mono (fun i hi => by
      rcases hi with h | h | h | h | h
      · rcases hO with ho | ho <;> omega
      · exact not_mem_of_disj_symm hOM h.1 h.2
      · exact not_mem_of_disj_symm hOA h.1 h.2
      · exact not_mem_of_disj_symm hOQ h.1 h.2
      · exact not_mem_of_disj_symm hOC h.1 h.2)
      (findSplitDivisorFwdG_touch Mb Ab Qb Cb w T p hw)
  have hdb_out : db + (w + 1) ≤ OutD ∨ OutD + (w + 1) ≤ db := by
    simp only [db, Out, findSplitDivisorSize, fsdOffSub, fsdSubSize, fsdFlagsSize] at hO ⊢
    rcases hO with ho | ho
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)
  have hmid_out : ∀ i, ¬ (OutD ≤ i ∧ i < OutD + (w + 1)) →
      run (copyG db OutD (w + 1)) (run fwd σ) i = run fwd σ i := by
    intro i hi
    rw [copyG_spec db OutD (w + 1) hdb_out]
    simp [hi]
  have hben := run_bennett_disjoint (σ := σ) fwd (copyG db OutD (w + 1)) hvf htf hmid_out
  have hfwd_val : val (run fwd σ) db (w + 1) = res :=
    findSplitDivisorFwdG_val Mb Ab Qb Cb w T p hw σ hM hA hQ hC hz hMw hQw
  unfold findSplitDivisorG
  dsimp only [fsdOffDb]
  rw [hben]
  funext i
  by_cases hi : OutD ≤ i ∧ i < OutD + (w + 1)
  · simp only [hi, and_self, ↓reduceIte]
    rw [copyG_spec db OutD (w + 1) hdb_out]
    simp only [hi, and_self, ↓reduceIte]
    have hσ_out : run fwd σ i = σ i :=
      run_frame (writes_of_touch htf) σ (fun h => h hi)
    rw [hσ_out]
    have hbit := val_bit_rs (run fwd σ) db (w + 1) (i - OutD) (by omega)
    rw [hfwd_val] at hbit
    exact congrArg (σ i ^^ ·) hbit.symm
  · simp only [hi, ↓reduceIte]

/-- Corollary: when `M < 2` or `(2 ≤ M ∧ a < M ∧ 2 ≤ Q ∧ c < Q)`, `findSplitDivisorG` computes
    the unclamped `findSplitDivisor M a Q c w T`. -/
theorem findSplitDivisorG_spec_unclamped (Mb Ab Qb Cb OutD w T p : Nat) (hw : 1 ≤ w) (σ : Asg)
    (hM : Out Mb (w + 1) p (findSplitDivisorSize w T))
    (hA : Out Ab (w + 1) p (findSplitDivisorSize w T))
    (hQ : Out Qb (w + 1) p (findSplitDivisorSize w T))
    (hC : Out Cb (w + 1) p (findSplitDivisorSize w T))
    (hO : Out OutD (w + 1) p (findSplitDivisorSize w T))
    (hOM : OutD + (w + 1) ≤ Mb ∨ Mb + (w + 1) ≤ OutD)
    (hOA : OutD + (w + 1) ≤ Ab ∨ Ab + (w + 1) ≤ OutD)
    (hOQ : OutD + (w + 1) ≤ Qb ∨ Qb + (w + 1) ≤ OutD)
    (hOC : OutD + (w + 1) ≤ Cb ∨ Cb + (w + 1) ≤ OutD)
    (hz : ∀ i, p ≤ i → i < p + findSplitDivisorSize w T → σ i = false)
    (hMw : val σ Mb (w + 1) ≤ 2 ^ w)
    (hQw : val σ Qb (w + 1) ≤ 2 ^ w)
    (hunclamp : val σ Mb (w + 1) < 2 ∨
      (2 ≤ val σ Mb (w + 1) ∧ val σ Ab (w + 1) < val σ Mb (w + 1) ∧
       2 ≤ val σ Qb (w + 1) ∧ val σ Cb (w + 1) < val σ Qb (w + 1))) :
    let M := val σ Mb (w + 1)
    let a := val σ Ab (w + 1)
    let Q := val σ Qb (w + 1)
    let c := val σ Cb (w + 1)
    let res := findSplitDivisor M a Q c w T
    run (findSplitDivisorG Mb Ab Qb Cb OutD w T p) σ = fun i =>
      if OutD ≤ i ∧ i < OutD + (w + 1) then σ i ^^ natBit res (i - OutD) else σ i := by
  intro M a Q c res
  have h := findSplitDivisorG_spec Mb Ab Qb Cb OutD w T p hw σ hM hA hQ hC hO hOM hOA hOQ hOC hz hMw hQw
  rcases hunclamp with hlt | ⟨hM2, haM, hQ2, hcQ⟩
  · have h1 : findSplitDivisor M (safeA M a) (safeM Q) (safeA Q c) w T = 0 :=
      findSplitDivisor_lt_two _ _ _ _ _ _ hlt
    have h2 : findSplitDivisor M a Q c w T = 0 :=
      findSplitDivisor_lt_two _ _ _ _ _ _ hlt
    change run (findSplitDivisorG Mb Ab Qb Cb OutD w T p) σ = fun i =>
      if OutD ≤ i ∧ i < OutD + (w + 1) then σ i ^^ natBit (findSplitDivisor M a Q c w T) (i - OutD) else σ i
    rw [h2]
    have h' : run (findSplitDivisorG Mb Ab Qb Cb OutD w T p) σ = fun i =>
        if OutD ≤ i ∧ i < OutD + (w + 1) then σ i ^^ natBit (findSplitDivisor M (safeA M a) (safeM Q) (safeA Q c) w T) (i - OutD) else σ i := h
    rw [h1] at h'
    exact h'
  · have h' : run (findSplitDivisorG Mb Ab Qb Cb OutD w T p) σ = fun i =>
        if OutD ≤ i ∧ i < OutD + (w + 1) then σ i ^^ natBit (findSplitDivisor M (safeA M a) (safeM Q) (safeA Q c) w T) (i - OutD) else σ i := h
    rw [safeM_eq_of_ge hQ2, safeA_eq_of_lt hM2 haM, safeA_eq_of_lt hQ2 hcQ] at h'
    exact h'

/-! ## Part 4: Full `2 * w - 2`-step clean-ancilla reversible `AG` recursive splitter (`recSplitG`) -/

/-- Clamped witness for modulus `M`: matches `wit` whenever `M < 2` or `(a < M ∧ 2 ≤ Q ∧ c < Q)`. -/
def clampWit (M : Nat) (wit : SplitWitness) : SplitWitness :=
  ⟨safeA M wit.a, safeM wit.Q, safeA wit.Q wit.c⟩

/-- One clamped BFS step matching `findSplitDivisorG`. -/
def recSplitStepClamped (w T : Nat) (head : Nat) (wit : SplitWitness) (st : RecSplitState) : RecSplitState :=
  recSplitStep w T head (clampWit (st.nodes head) wit) st

/-- `steps`-step clamped BFS run matching `recSplitLoopG`. -/
def recSplitRunClamped (N w T : Nat) (wits : Nat → SplitWitness) : Nat → RecSplitState
  | 0 => recSplitInit N
  | steps + 1 => recSplitStepClamped w T steps (wits steps) (recSplitRunClamped N w T wits steps)

/-- Acceptance predicate of the clamped BFS splitter. -/
def recSplitAcceptClamped (N k w T : Nat) (wits : Nat → SplitWitness) : Prop :=
  let st := recSplitRunClamped N w T wits (2 * w - 2)
  ∃ i, i < 2 * w - 1 ∧ isDivWitness N k (st.nodes i)

instance (N k w T : Nat) (wits : Nat → SplitWitness) :
    Decidable (recSplitAcceptClamped N k w T wits) := by
  unfold recSplitAcceptClamped; infer_instance

/-- Clamped run equals an unclamped run with the induced clamped witness stream. -/
theorem recSplitRunClamped_eq_recSplitRun (N w T : Nat) (wits : Nat → SplitWitness) :
    ∀ steps, recSplitRunClamped N w T wits steps =
      recSplitRun N w T (fun s => clampWit ((recSplitRunClamped N w T wits s).nodes s) (wits s)) steps
  | 0 => rfl
  | steps + 1 => by
    simp only [recSplitRunClamped, recSplitRun, recSplitStepClamped]
    rw [recSplitRunClamped_eq_recSplitRun N w T wits steps]

/-- Soundness of clamped acceptance (zero false positives on NO instances for arbitrary witnesses). -/
theorem recSplitAcceptClamped_sound (N k w T : Nat) (wits : Nat → SplitWitness)
    (h : recSplitAcceptClamped N k w T wits) :
    FactoringLang (pairBits N k) := by
  unfold recSplitAcceptClamped at h
  rw [recSplitRunClamped_eq_recSplitRun] at h
  exact recSplitAccept_sound N k w T _ h

/-- When all witnesses satisfy the natural bounds `(2 ≤ M → a < M) ∧ 2 ≤ Q ∧ c < Q`,
    `recSplitRunClamped` coincides identically with `recSplitRun`. -/
theorem recSplitRunClamped_eq_of_valid (N w T : Nat) (wits : Nat → SplitWitness) :
    ∀ steps,
      (∀ s, s < steps →
        let M := (recSplitRun N w T wits s).nodes s
        (2 ≤ M → (wits s).a < M) ∧ 2 ≤ (wits s).Q ∧ (wits s).c < (wits s).Q) →
      recSplitRunClamped N w T wits steps = recSplitRun N w T wits steps
  | 0, _ => rfl
  | steps + 1, hvalid => by
    have hprev := recSplitRunClamped_eq_of_valid N w T wits steps (fun s hs => hvalid s (by omega))
    simp only [recSplitRunClamped, recSplitRun, recSplitStepClamped, hprev]
    set st := recSplitRun N w T wits steps
    set M := st.nodes steps
    have hv := hvalid steps (by omega)
    unfold recSplitStep
    have hfd : findSplitDivisor M (clampWit M (wits steps)).a (clampWit M (wits steps)).Q
        (clampWit M (wits steps)).c w T =
        findSplitDivisor M (wits steps).a (wits steps).Q (wits steps).c w T := by
      by_cases hM2 : 2 ≤ M
      · simp only [clampWit, safeM_eq_of_ge hv.2.1, safeA_eq_of_lt hM2 (hv.1 hM2),
          safeA_eq_of_lt hv.2.1 hv.2.2]
      · have hlt : M < 2 := by omega
        rw [findSplitDivisor_lt_two _ _ _ _ _ _ hlt, findSplitDivisor_lt_two _ _ _ _ _ _ hlt]
    simp only [M, st] at hfd ⊢
    rw [hfd]

/-- Basic write-once invariant for `recSplitRunClamped`. -/
private theorem recSplitRunClamped_basic (N w T : Nat) (hw : 1 ≤ w) (hNw : N ≤ 2 ^ w)
    (wits : Nat → SplitWitness) :
    ∀ steps,
      let st := recSplitRunClamped N w T wits steps
      st.splits ≤ w - 1 ∧
      (∀ j, 2 * st.splits + 1 ≤ j → st.nodes j = 0) ∧
      (∀ j, st.nodes j ≤ 2 ^ w)
  | 0 => by
    refine ⟨Nat.zero_le _, fun j hj => by simp [recSplitRunClamped, recSplitInit]; omega, fun j => ?_⟩
    simp only [recSplitRunClamped, recSplitInit]
    split
    · exact hNw
    · exact Nat.zero_le _
  | steps + 1 => by
    have ih := recSplitRunClamped_basic N w T hw hNw wits steps
    simp only [recSplitRunClamped, recSplitStepClamped, recSplitStep]
    generalize hst : recSplitRunClamped N w T wits steps = st at ih ⊢
    split
    · rename_i hcond
      dsimp only
      have hd_le := findSplitDivisor_le (st.nodes steps) (clampWit (st.nodes steps) (wits steps)).a
        (clampWit (st.nodes steps) (wits steps)).Q (clampWit (st.nodes steps) (wits steps)).c w T
      have hM_le : st.nodes steps ≤ 2 ^ w := ih.2.2 steps
      refine ⟨by omega, fun j hj => ?_, fun j => ?_⟩
      · have h1 : j ≠ 2 * st.splits + 1 := by omega
        have h2 : j ≠ 2 * st.splits + 2 := by omega
        simp only [h1, h2, ↓reduceIte]
        exact ih.2.1 j (by omega)
      · by_cases h1 : j = 2 * st.splits + 1
        · simp only [h1, ↓reduceIte]; exact Nat.le_trans hd_le hM_le
        · by_cases h2 : j = 2 * st.splits + 2
          · have hne : 2 * st.splits + 2 ≠ 2 * st.splits + 1 := by omega
            simp only [h2, hne, ↓reduceIte]; exact Nat.le_trans (Nat.div_le_self _ _) hM_le
          · simp only [h1, h2, ↓reduceIte]; exact ih.2.2 j
    · exact ih

/-- Witness input block layout for `recSplitG`: `3 * (2 * w - 2) * (w + 1)` wires. -/
def recSplitWitSize (w : Nat) : Nat := 3 * (2 * w - 2) * (w + 1)
def rsWitA (Wb w s : Nat) : Nat := Wb + (3 * s) * (w + 1)
def rsWitQ (Wb w s : Nat) : Nat := Wb + (3 * s + 1) * (w + 1)
def rsWitC (Wb w s : Nat) : Nat := Wb + (3 * s + 2) * (w + 1)

/-- Extract the raw witness stream encoded in `Wb` under assignment `σ`. -/
def rawWitsOf (σ : Asg) (Wb w : Nat) : Nat → SplitWitness :=
  fun s => ⟨val σ (rsWitA Wb w s) (w + 1), val σ (rsWitQ Wb w s) (w + 1), val σ (rsWitC Wb w s) (w + 1)⟩

/-- Workspace layout for `recSplitG`. -/
def rsNodeReg (p w i : Nat) : Nat := p + i * (w + 1)
def rsOhOff (w : Nat) : Nat := (2 * w - 1) * (w + 1)
def rsOhReg (p w step s : Nat) : Nat := p + rsOhOff w + step * w + s
def rsHistOff (w : Nat) : Nat := rsOhOff w + (2 * w - 1) * w
def rsDoSplit (p w step : Nat) : Nat := p + rsHistOff w + step
def rsAccOff (w : Nat) : Nat := rsHistOff w + (2 * w - 2)
def rsDRegOff (w : Nat) : Nat := rsAccOff w + (2 * w - 1)
def rsQRegOff (w : Nat) : Nat := rsDRegOff w + (w + 1)
def rsZBitOff (w : Nat) : Nat := rsQRegOff w + (w + 1)
def rsFireOff (w : Nat) : Nat := rsZBitOff w + 1
def rsFinalZeroOff (w : Nat) : Nat := rsFireOff w + 1
def rsSubOff (w : Nat) : Nat := rsFinalZeroOff w + 1

def rsSubSize (w T : Nat) : Nat :=
  findSplitDivisorSize w T + divQuotSize w + divCheckSize w + (2 * w - 1)

def recSplitSize (w T : Nat) : Nat :=
  rsSubOff w + rsSubSize w T

/-- Conditionally XOR `dReg` into `node (2*s+1)` and `qReg` into `node (2*s+2)` for `s < m`
    when `doSplit ∧ ohRow[s]` holds. Restores `fireBit` to `false`. -/
def rsWriteChildrenG (nodesBase dReg qReg doSplit ohRow fireBit w : Nat) : Nat → List AG
  | 0 => []
  | s + 1 =>
    rsWriteChildrenG nodesBase dReg qReg doSplit ohRow fireBit w s ++
    [AG.ccx doSplit (ohRow + s) fireBit] ++
    ccopyG fireBit dReg (nodesBase + (2 * s + 1) * (w + 1)) (w + 1) ++
    ccopyG fireBit qReg (nodesBase + (2 * s + 2) * (w + 1)) (w + 1) ++
    [AG.ccx doSplit (ohRow + s) fireBit]

theorem rsWriteChildrenG_valid (nodesBase dReg qReg doSplit ohRow fireBit w : Nat) :
    ∀ m,
      nodesBase + (2 * m + 1) * (w + 1) ≤ dReg →
      nodesBase + (2 * m + 1) * (w + 1) ≤ qReg →
      nodesBase + (2 * m + 1) * (w + 1) ≤ fireBit →
      doSplit ≠ fireBit →
      (∀ s, s < m → ohRow + s ≠ fireBit) →
      (∀ s, s < m → doSplit ≠ ohRow + s) →
      Valid (rsWriteChildrenG nodesBase dReg qReg doSplit ohRow fireBit w m)
  | 0, _, _, _, _, _, _ => fun _ h => absurd h List.not_mem_nil
  | s + 1, hd, hq, hf, hdsf, hohf, hohd => by
    unfold rsWriteChildrenG
    have h1 : (2 * s + 1) * (w + 1) + (w + 1) ≤ (2 * (s + 1) + 1) * (w + 1) := by
      rw [show (2 * s + 1) * (w + 1) + (w + 1) = (2 * s + 2) * (w + 1) by simp only [Nat.add_mul, Nat.one_mul]; omega]
      exact Nat.mul_le_mul_right (w + 1) (by omega)
    have h2 : (2 * s + 2) * (w + 1) + (w + 1) = (2 * (s + 1) + 1) * (w + 1) := by
      simp only [Nat.add_mul, Nat.one_mul, Nat.mul_add]; omega
    have hprev : (2 * s + 1) * (w + 1) ≤ (2 * (s + 1) + 1) * (w + 1) :=
      Nat.mul_le_mul_right (w + 1) (by omega)
    have ih := rsWriteChildrenG_valid nodesBase dReg qReg doSplit ohRow fireBit w s
      (by omega) (by omega) (by omega) hdsf
      (fun j hj => hohf j (by omega)) (fun j hj => hohd j (by omega))
    have hvccx : Valid [AG.ccx doSplit (ohRow + s) fireBit] := by
      intro g hg; simp at hg; subst hg; simp only [AG.ok]
      exact ⟨hdsf, hohf s (by omega)⟩
    have hv1 := ccopyG_valid fireBit dReg (nodesBase + (2 * s + 1) * (w + 1)) (w + 1)
      (Or.inr (by omega)) (Or.inr (by omega))
    have hv2 := ccopyG_valid fireBit qReg (nodesBase + (2 * s + 2) * (w + 1)) (w + 1)
      (Or.inr (by omega)) (Or.inr (by omega))
    exact valid_append (valid_append (valid_append (valid_append ih hvccx) hv1) hv2) hvccx

theorem rsWriteChildrenG_touch (nodesBase dReg qReg doSplit ohRow fireBit w : Nat) :
    ∀ m,
      Touch (fun i =>
        (nodesBase + (w + 1) ≤ i ∧ i < nodesBase + (2 * m + 1) * (w + 1)) ∨
        (dReg ≤ i ∧ i < dReg + (w + 1)) ∨
        (qReg ≤ i ∧ i < qReg + (w + 1)) ∨
        i = doSplit ∨
        (ohRow ≤ i ∧ i < ohRow + m) ∨
        i = fireBit) (rsWriteChildrenG nodesBase dReg qReg doSplit ohRow fireBit w m)
  | 0 => fun _ h => absurd h List.not_mem_nil
  | s + 1 => by
    unfold rsWriteChildrenG
    let P : Nat → Prop := fun i =>
      (nodesBase + (w + 1) ≤ i ∧ i < nodesBase + (2 * (s + 1) + 1) * (w + 1)) ∨
      (dReg ≤ i ∧ i < dReg + (w + 1)) ∨
      (qReg ≤ i ∧ i < qReg + (w + 1)) ∨
      i = doSplit ∨
      (ohRow ≤ i ∧ i < ohRow + (s + 1)) ∨
      i = fireBit
    have hprev : (2 * s + 1) * (w + 1) ≤ (2 * (s + 1) + 1) * (w + 1) :=
      Nat.mul_le_mul_right (w + 1) (by omega)
    have h1 : (w + 1) ≤ (2 * s + 1) * (w + 1) := by
      simpa using Nat.mul_le_mul_right (w + 1) (by omega : 1 ≤ 2 * s + 1)
    have h2 : (2 * s + 1) * (w + 1) + (w + 1) ≤ (2 * (s + 1) + 1) * (w + 1) := by
      rw [show (2 * s + 1) * (w + 1) + (w + 1) = (2 * s + 2) * (w + 1) by simp only [Nat.add_mul, Nat.one_mul]; omega]
      exact Nat.mul_le_mul_right (w + 1) (by omega)
    have h3 : (2 * s + 2) * (w + 1) + (w + 1) = (2 * (s + 1) + 1) * (w + 1) := by
      simp only [Nat.add_mul, Nat.one_mul, Nat.mul_add]; omega
    have ih : Touch P (rsWriteChildrenG nodesBase dReg qReg doSplit ohRow fireBit w s) :=
      touch_mono (fun i hi => by
        dsimp only [P]
        rcases hi with h | h | h | rfl | h | rfl
        · exact Or.inl ⟨h.1, by omega⟩
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, by omega⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
        (rsWriteChildrenG_touch nodesBase dReg qReg doSplit ohRow fireBit w s)
    have htccx : Touch P [AG.ccx doSplit (ohRow + s) fireBit] := by
      intro g hg; simp at hg; subst hg; dsimp only [P]
      exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))),
             Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))),
             Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩
    have ht1 : Touch P (ccopyG fireBit dReg (nodesBase + (2 * s + 1) * (w + 1)) (w + 1)) :=
      touch_mono (fun i hi => by
        dsimp only [P]
        rcases hi with rfl | h | h
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
        · exact Or.inr (Or.inl h)
        · exact Or.inl ⟨by omega, by omega⟩)
        (ccopyG_touch fireBit dReg (nodesBase + (2 * s + 1) * (w + 1)) (w + 1))
    have ht2 : Touch P (ccopyG fireBit qReg (nodesBase + (2 * s + 2) * (w + 1)) (w + 1)) :=
      touch_mono (fun i hi => by
        dsimp only [P]
        rcases hi with rfl | h | h
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inl ⟨by omega, by omega⟩)
        (ccopyG_touch fireBit qReg (nodesBase + (2 * s + 2) * (w + 1)) (w + 1))
    exact touch_append (touch_append (touch_append (touch_append ih htccx) ht1) ht2) htccx

theorem rsWriteChildrenG_spec (nodesBase dReg qReg doSplit ohRow fireBit w : Nat) :
    ∀ m (σ : Asg),
      nodesBase + (2 * m + 1) * (w + 1) ≤ dReg →
      nodesBase + (2 * m + 1) * (w + 1) ≤ qReg →
      nodesBase + (2 * m + 1) * (w + 1) ≤ doSplit →
      nodesBase + (2 * m + 1) * (w + 1) ≤ ohRow →
      nodesBase + (2 * m + 1) * (w + 1) ≤ fireBit →
      (fireBit < dReg ∨ dReg + (w + 1) ≤ fireBit) →
      (fireBit < qReg ∨ qReg + (w + 1) ≤ fireBit) →
      doSplit ≠ fireBit →
      (∀ s, s < m → ohRow + s ≠ fireBit) →
      σ fireBit = false →
      (∀ s, s < m → σ (ohRow + s) = decide (s = curS)) →
      run (rsWriteChildrenG nodesBase dReg qReg doSplit ohRow fireBit w m) σ = fun i =>
        if σ doSplit ∧ curS < m ∧
           nodesBase + (2 * curS + 1) * (w + 1) ≤ i ∧ i < nodesBase + (2 * curS + 2) * (w + 1) then
          σ i ^^ σ (dReg + (i - (nodesBase + (2 * curS + 1) * (w + 1))))
        else if σ doSplit ∧ curS < m ∧
           nodesBase + (2 * curS + 2) * (w + 1) ≤ i ∧ i < nodesBase + (2 * curS + 3) * (w + 1) then
          σ i ^^ σ (qReg + (i - (nodesBase + (2 * curS + 2) * (w + 1))))
        else σ i := by
  intro m
  induction m with
  | zero =>
    intro σ _ _ _ _ _ _ _ _ _ _ _
    funext i; simp [rsWriteChildrenG, run]
  | succ s ih =>
    intro σ hd hq hds hoh hf hfd hfq hdsf hohf hfz hohv
    have hmul_s : (2 * s + 1) * (w + 1) + (w + 1) = (2 * s + 2) * (w + 1) := by
      simp only [Nat.add_mul, Nat.one_mul]; omega
    have hmul_s2 : (2 * s + 2) * (w + 1) + (w + 1) = (2 * (s + 1) + 1) * (w + 1) := by
      simp only [Nat.add_mul, Nat.one_mul, Nat.mul_add]; omega
    have hmul_prev : (2 * s + 1) * (w + 1) ≤ (2 * (s + 1) + 1) * (w + 1) :=
      Nat.mul_le_mul_right (w + 1) (by omega)
    have hih := ih σ (by omega) (by omega) (by omega) (by omega) (by omega) hfd hfq hdsf
      (fun j hj => hohf j (by omega)) hfz (fun j hj => hohv j (by omega))
    simp only [rsWriteChildrenG, run_append]
    set σ1 := run (rsWriteChildrenG nodesBase dReg qReg doSplit ohRow fireBit w s) σ
    have hσ1_out : ∀ i, nodesBase + (2 * s + 1) * (w + 1) ≤ i → σ1 i = σ i := by
      intro i hi
      rw [show σ1 i = _ from congrFun hih i]
      by_cases hc : curS < s
      · have hle1 : (2 * curS + 2) * (w + 1) ≤ (2 * s + 1) * (w + 1) :=
          Nat.mul_le_mul_right (w + 1) (by omega)
        have hle2 : (2 * curS + 3) * (w + 1) ≤ (2 * s + 1) * (w + 1) :=
          Nat.mul_le_mul_right (w + 1) (by omega)
        simp [show ¬ (σ doSplit ∧ curS < s ∧ nodesBase + (2 * curS + 1) * (w + 1) ≤ i ∧ i < nodesBase + (2 * curS + 2) * (w + 1)) by omega,
              show ¬ (σ doSplit ∧ curS < s ∧ nodesBase + (2 * curS + 2) * (w + 1) ≤ i ∧ i < nodesBase + (2 * curS + 3) * (w + 1)) by omega]
      · simp [hc]
    set σ2 := run [AG.ccx doSplit (ohRow + s) fireBit] σ1
    have hσ2 : ∀ i, σ2 i = if i = fireBit then (σ doSplit && decide (s = curS)) else σ1 i := by
      intro i; simp only [σ2, run, AG.step]
      by_cases heq : i = fireBit
      · subst i; simp [hσ1_out fireBit (by omega), hfz, hσ1_out doSplit (by omega), hσ1_out (ohRow + s) (by omega), hohv s (by omega)]
      · simp [heq]
    set σ3 := run (ccopyG fireBit dReg (nodesBase + (2 * s + 1) * (w + 1)) (w + 1)) σ2
    have hσ3 : ∀ i, σ3 i =
        if nodesBase + (2 * s + 1) * (w + 1) ≤ i ∧ i < nodesBase + (2 * s + 1) * (w + 1) + (w + 1) then
          σ2 i ^^ (σ2 fireBit && σ2 (dReg + (i - (nodesBase + (2 * s + 1) * (w + 1)))))
        else σ2 i := by
      intro i
      exact ccopyG_spec fireBit dReg (nodesBase + (2 * s + 1) * (w + 1)) (w + 1)
        (Or.inr (by omega)) (Or.inr (by omega)) σ2 i
    set σ4 := run (ccopyG fireBit qReg (nodesBase + (2 * s + 2) * (w + 1)) (w + 1)) σ3
    have hσ4 : ∀ i, σ4 i =
        if nodesBase + (2 * s + 2) * (w + 1) ≤ i ∧ i < nodesBase + (2 * s + 2) * (w + 1) + (w + 1) then
          σ3 i ^^ (σ3 fireBit && σ3 (qReg + (i - (nodesBase + (2 * s + 2) * (w + 1)))))
        else σ3 i := by
      intro i
      exact ccopyG_spec fireBit qReg (nodesBase + (2 * s + 2) * (w + 1)) (w + 1)
        (Or.inr (by omega)) (Or.inr (by omega)) σ3 i
    have hσ3_fire : σ3 fireBit = (σ doSplit && decide (s = curS)) := by
      rw [hσ3 fireBit]; simp only [show ¬ (nodesBase + (2 * s + 1) * (w + 1) ≤ fireBit ∧ fireBit < nodesBase + (2 * s + 1) * (w + 1) + (w + 1)) by omega, ↓reduceIte, hσ2 fireBit]
    funext i
    simp only [run, AG.step, List.foldl_cons, List.foldl_nil]
    by_cases hfi : i = fireBit
    · subst i
      have hne1 : ¬ (nodesBase + (2 * s + 2) * (w + 1) ≤ fireBit ∧ fireBit < nodesBase + (2 * s + 2) * (w + 1) + (w + 1)) := by omega
      have hne2 : ¬ (nodesBase + (2 * s + 1) * (w + 1) ≤ fireBit ∧ fireBit < nodesBase + (2 * s + 1) * (w + 1) + (w + 1)) := by omega
      have hds4 : σ4 doSplit = σ doSplit := by
        rw [hσ4 doSplit]; simp only [show ¬ (nodesBase + (2 * s + 2) * (w + 1) ≤ doSplit ∧ doSplit < nodesBase + (2 * s + 2) * (w + 1) + (w + 1)) by omega, ↓reduceIte, hσ3 doSplit, show ¬ (nodesBase + (2 * s + 1) * (w + 1) ≤ doSplit ∧ doSplit < nodesBase + (2 * s + 1) * (w + 1) + (w + 1)) by omega, hσ2 doSplit, hdsf, hσ1_out doSplit (by omega)]
      have hoh4 : σ4 (ohRow + s) = decide (s = curS) := by
        rw [hσ4 (ohRow + s)]; simp only [show ¬ (nodesBase + (2 * s + 2) * (w + 1) ≤ ohRow + s ∧ ohRow + s < nodesBase + (2 * s + 2) * (w + 1) + (w + 1)) by omega, ↓reduceIte, hσ3 (ohRow + s), show ¬ (nodesBase + (2 * s + 1) * (w + 1) ≤ ohRow + s ∧ ohRow + s < nodesBase + (2 * s + 1) * (w + 1) + (w + 1)) by omega, hσ2 (ohRow + s), hohf s (by omega), hσ1_out (ohRow + s) (by omega), hohv s (by omega)]
      have hf4 : σ4 fireBit = (σ doSplit && decide (s = curS)) := by
        rw [hσ4 fireBit]; simp only [hne1, ↓reduceIte, hσ3_fire]
      simp only [↓reduceIte, hf4, hds4, hoh4, Bool.xor_self]
      have hnot1 : ¬ (σ doSplit ∧ curS < s + 1 ∧ nodesBase + (2 * curS + 1) * (w + 1) ≤ fireBit ∧ fireBit < nodesBase + (2 * curS + 2) * (w + 1)) := by
        rintro ⟨_, hlt, _, hhi⟩
        have : (2 * curS + 2) * (w + 1) ≤ (2 * (s + 1) + 1) * (w + 1) := Nat.mul_le_mul_right (w + 1) (by omega)
        omega
      have hnot2 : ¬ (σ doSplit ∧ curS < s + 1 ∧ nodesBase + (2 * curS + 2) * (w + 1) ≤ fireBit ∧ fireBit < nodesBase + (2 * curS + 3) * (w + 1)) := by
        rintro ⟨_, hlt, _, hhi⟩
        have : (2 * curS + 3) * (w + 1) ≤ (2 * (s + 1) + 1) * (w + 1) := Nat.mul_le_mul_right (w + 1) (by omega)
        omega
      simp only [hnot1, hnot2, ↓reduceIte, hfz]
    · simp only [hfi, ↓reduceIte]
      rw [hσ4 i]
      by_cases hiq : nodesBase + (2 * s + 2) * (w + 1) ≤ i ∧ i < nodesBase + (2 * s + 2) * (w + 1) + (w + 1)
      · simp only [hiq, and_self, ↓reduceIte, hσ3_fire]
        have h3i : σ3 i = σ i := by
          rw [hσ3 i]; simp only [show ¬ (nodesBase + (2 * s + 1) * (w + 1) ≤ i ∧ i < nodesBase + (2 * s + 1) * (w + 1) + (w + 1)) by omega, ↓reduceIte, hσ2 i, hfi, hσ1_out i (by omega)]
        have h3q : σ3 (qReg + (i - (nodesBase + (2 * s + 2) * (w + 1)))) = σ (qReg + (i - (nodesBase + (2 * s + 2) * (w + 1)))) := by
          rw [hσ3 _]; simp only [show ¬ (nodesBase + (2 * s + 1) * (w + 1) ≤ qReg + (i - (nodesBase + (2 * s + 2) * (w + 1))) ∧ qReg + (i - (nodesBase + (2 * s + 2) * (w + 1))) < nodesBase + (2 * s + 1) * (w + 1) + (w + 1)) by omega, ↓reduceIte, hσ2 _, show qReg + (i - (nodesBase + (2 * s + 2) * (w + 1))) ≠ fireBit by rcases hfq with h | h <;> omega, hσ1_out (qReg + (i - (nodesBase + (2 * s + 2) * (w + 1)))) (by omega)]
        rw [h3i, h3q]
        by_cases hcs : curS = s
        · subst hcs
          have hnotd : ¬ (nodesBase + (2 * curS + 1) * (w + 1) ≤ i ∧ i < nodesBase + (2 * curS + 2) * (w + 1)) := by omega
          have hqcond : nodesBase + (2 * curS + 2) * (w + 1) ≤ i ∧ i < nodesBase + (2 * curS + 3) * (w + 1) := by
            have : (2 * curS + 3) * (w + 1) = (2 * curS + 2) * (w + 1) + (w + 1) := by simp only [Nat.add_mul]; omega
            omega
          cases hb : σ doSplit <;> simp [hnotd, hqcond]
        · have hdec : decide (s = curS) = false := by simp [Ne.symm hcs]
          simp only [hdec, Bool.and_false, Bool.false_and, Bool.xor_false]
          have hnot1 : ¬ (σ doSplit ∧ curS < s + 1 ∧ nodesBase + (2 * curS + 1) * (w + 1) ≤ i ∧ i < nodesBase + (2 * curS + 2) * (w + 1)) := by
            rintro ⟨_, hlt, _, hhi⟩
            have : (2 * curS + 2) * (w + 1) ≤ (2 * s + 2) * (w + 1) := Nat.mul_le_mul_right (w + 1) (by omega)
            omega
          have hnot2 : ¬ (σ doSplit ∧ curS < s + 1 ∧ nodesBase + (2 * curS + 2) * (w + 1) ≤ i ∧ i < nodesBase + (2 * curS + 3) * (w + 1)) := by
            rintro ⟨_, hlt, _, hhi⟩
            have : (2 * curS + 3) * (w + 1) ≤ (2 * s + 2) * (w + 1) := Nat.mul_le_mul_right (w + 1) (by omega)
            omega
          simp [hnot1, hnot2]
      · simp only [hiq, ↓reduceIte, hσ3 i]
        by_cases hid : nodesBase + (2 * s + 1) * (w + 1) ≤ i ∧ i < nodesBase + (2 * s + 1) * (w + 1) + (w + 1)
        · simp only [hid, and_self, ↓reduceIte]
          have h2i : σ2 i = σ i := by rw [hσ2 i]; simp only [hfi, ↓reduceIte, hσ1_out i (by omega)]
          have h2f : σ2 fireBit = (σ doSplit && decide (s = curS)) := by rw [hσ2 fireBit]; simp
          have h2d : σ2 (dReg + (i - (nodesBase + (2 * s + 1) * (w + 1)))) = σ (dReg + (i - (nodesBase + (2 * s + 1) * (w + 1)))) := by
            rw [hσ2 _]; simp only [show dReg + (i - (nodesBase + (2 * s + 1) * (w + 1))) ≠ fireBit by rcases hfd with h | h <;> omega, ↓reduceIte, hσ1_out (dReg + (i - (nodesBase + (2 * s + 1) * (w + 1)))) (by omega)]
          rw [h2i, h2f, h2d]
          by_cases hcs : curS = s
          · subst hcs
            have hdcond : nodesBase + (2 * curS + 1) * (w + 1) ≤ i ∧ i < nodesBase + (2 * curS + 2) * (w + 1) := by
              have : (2 * curS + 2) * (w + 1) = (2 * curS + 1) * (w + 1) + (w + 1) := by simp only [Nat.add_mul, Nat.one_mul]; omega
              omega
            have hnotq : ¬ (nodesBase + (2 * curS + 2) * (w + 1) ≤ i ∧ i < nodesBase + (2 * curS + 3) * (w + 1)) := by omega
            cases hb : σ doSplit <;> simp [hdcond, hnotq]
          · have hdec : decide (s = curS) = false := by simp [Ne.symm hcs]
            simp only [hdec, Bool.and_false, Bool.false_and, Bool.xor_false]
            have hnot1 : ¬ (σ doSplit ∧ curS < s + 1 ∧ nodesBase + (2 * curS + 1) * (w + 1) ≤ i ∧ i < nodesBase + (2 * curS + 2) * (w + 1)) := by
              rintro ⟨_, hlt, _, hhi⟩
              have : (2 * curS + 2) * (w + 1) ≤ (2 * s + 1) * (w + 1) := Nat.mul_le_mul_right (w + 1) (by omega)
              omega
            have hnot2 : ¬ (σ doSplit ∧ curS < s + 1 ∧ nodesBase + (2 * curS + 2) * (w + 1) ≤ i ∧ i < nodesBase + (2 * curS + 3) * (w + 1)) := by
              rintro ⟨_, hlt, _, hhi⟩
              have : (2 * curS + 3) * (w + 1) ≤ (2 * s + 1) * (w + 1) := Nat.mul_le_mul_right (w + 1) (by omega)
              omega
            simp [hnot1, hnot2]
        · simp only [hid, ↓reduceIte, hσ2 i, hfi]
          rw [show σ1 i = _ from congrFun hih i]
          by_cases hcs : curS = s
          · subst hcs
            have hnot1 : ¬ (nodesBase + (2 * curS + 1) * (w + 1) ≤ i ∧ i < nodesBase + (2 * curS + 2) * (w + 1)) := by
              have : (2 * curS + 2) * (w + 1) = (2 * curS + 1) * (w + 1) + (w + 1) := by simp only [Nat.add_mul, Nat.one_mul]; omega
              omega
            have hnot2 : ¬ (nodesBase + (2 * curS + 2) * (w + 1) ≤ i ∧ i < nodesBase + (2 * curS + 3) * (w + 1)) := by
              have : (2 * curS + 3) * (w + 1) = (2 * curS + 2) * (w + 1) + (w + 1) := by simp only [Nat.add_mul]; omega
              omega
            simp [hnot1, hnot2]
          · have hlt_iff : curS < s + 1 ↔ curS < s := by omega
            simp only [hlt_iff]

/-- One-hot split counter update: copies `ohCur` to `ohNext` if `!doSplit`, or shifts by +1 if `doSplit`. -/
def rsOhStayG (doSplit ohCur ohNext : Nat) : Nat → List AG
  | 0 => []
  | s + 1 => rsOhStayG doSplit ohCur ohNext s ++ [AG.ccx doSplit (ohCur + s) (ohNext + s)]

def rsOhIncG (doSplit ohCur ohNext : Nat) : Nat → List AG
  | 0 => []
  | s + 1 => rsOhIncG doSplit ohCur ohNext s ++ [AG.ccx doSplit (ohCur + s) (ohNext + s + 1)]

def rsOhUpdateG (doSplit ohCur ohNext w : Nat) : List AG :=
  [AG.x doSplit] ++ rsOhStayG doSplit ohCur ohNext w ++ [AG.x doSplit] ++
  rsOhIncG doSplit ohCur ohNext (w - 1)

theorem rsOhStayG_valid (doSplit ohCur ohNext : Nat) :
    ∀ m, ohCur + m ≤ ohNext → ohNext + m ≤ doSplit → Valid (rsOhStayG doSplit ohCur ohNext m)
  | 0, _, _ => fun _ h => absurd h List.not_mem_nil
  | s + 1, h1, h2 => by
    unfold rsOhStayG
    refine valid_append (rsOhStayG_valid doSplit ohCur ohNext s (by omega) (by omega)) ?_
    intro g hg; simp at hg; subst hg; simp only [AG.ok]; omega

theorem rsOhIncG_valid (doSplit ohCur ohNext : Nat) :
    ∀ m, ohCur + m ≤ ohNext → ohNext + m + 1 ≤ doSplit → Valid (rsOhIncG doSplit ohCur ohNext m)
  | 0, _, _ => fun _ h => absurd h List.not_mem_nil
  | s + 1, h1, h2 => by
    unfold rsOhIncG
    refine valid_append (rsOhIncG_valid doSplit ohCur ohNext s (by omega) (by omega)) ?_
    intro g hg; simp at hg; subst hg; simp only [AG.ok]; omega

theorem rsOhUpdateG_valid (doSplit ohCur ohNext w : Nat) (hw : 1 ≤ w)
    (h1 : ohCur + w ≤ ohNext) (h2 : ohNext + w ≤ doSplit) :
    Valid (rsOhUpdateG doSplit ohCur ohNext w) := by
  unfold rsOhUpdateG
  have hvx : Valid [AG.x doSplit] := by intro g hg; simp at hg; subst hg; trivial
  exact valid_append (valid_append (valid_append hvx
    (rsOhStayG_valid doSplit ohCur ohNext w h1 h2)) hvx)
    (rsOhIncG_valid doSplit ohCur ohNext (w - 1) (by omega) (by omega))

theorem rsOhStayG_touch (doSplit ohCur ohNext : Nat) :
    ∀ m, Touch (fun i => i = doSplit ∨ (ohCur ≤ i ∧ i < ohCur + m) ∨ (ohNext ≤ i ∧ i < ohNext + m))
      (rsOhStayG doSplit ohCur ohNext m)
  | 0 => fun _ h => absurd h List.not_mem_nil
  | s + 1 => by
    unfold rsOhStayG
    refine touch_append (touch_mono (fun i hi => by
      rcases hi with rfl | h | h
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨h.1, by omega⟩)
      · exact Or.inr (Or.inr ⟨h.1, by omega⟩)) (rsOhStayG_touch doSplit ohCur ohNext s)) ?_
    intro g hg; simp at hg; subst hg
    exact ⟨Or.inl rfl, Or.inr (Or.inl ⟨by omega, by omega⟩), Or.inr (Or.inr ⟨by omega, by omega⟩)⟩

theorem rsOhIncG_touch (doSplit ohCur ohNext : Nat) :
    ∀ m, Touch (fun i => i = doSplit ∨ (ohCur ≤ i ∧ i < ohCur + m) ∨ (ohNext + 1 ≤ i ∧ i < ohNext + m + 1))
      (rsOhIncG doSplit ohCur ohNext m)
  | 0 => fun _ h => absurd h List.not_mem_nil
  | s + 1 => by
    unfold rsOhIncG
    refine touch_append (touch_mono (fun i hi => by
      rcases hi with rfl | h | h
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨h.1, by omega⟩)
      · exact Or.inr (Or.inr ⟨h.1, by omega⟩)) (rsOhIncG_touch doSplit ohCur ohNext s)) ?_
    intro g hg; simp at hg; subst hg
    exact ⟨Or.inl rfl, Or.inr (Or.inl ⟨by omega, by omega⟩), Or.inr (Or.inr ⟨by omega, by omega⟩)⟩

theorem rsOhUpdateG_touch (doSplit ohCur ohNext w : Nat) (hw : 1 ≤ w) :
    Touch (fun i => i = doSplit ∨ (ohCur ≤ i ∧ i < ohCur + w) ∨ (ohNext ≤ i ∧ i < ohNext + w))
      (rsOhUpdateG doSplit ohCur ohNext w) := by
  unfold rsOhUpdateG
  have htx : Touch (fun i => i = doSplit ∨ (ohCur ≤ i ∧ i < ohCur + w) ∨ (ohNext ≤ i ∧ i < ohNext + w))
      [AG.x doSplit] := by intro g hg; simp at hg; subst hg; exact Or.inl rfl
  have ht2 : Touch (fun i => i = doSplit ∨ (ohCur ≤ i ∧ i < ohCur + w) ∨ (ohNext ≤ i ∧ i < ohNext + w))
      (rsOhIncG doSplit ohCur ohNext (w - 1)) :=
    touch_mono (fun i hi => by
      rcases hi with rfl | h | h
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨h.1, by omega⟩)
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)) (rsOhIncG_touch doSplit ohCur ohNext (w - 1))
  exact touch_append (touch_append (touch_append htx (rsOhStayG_touch doSplit ohCur ohNext w)) htx) ht2

private theorem rsOhStayG_spec (doSplit ohCur ohNext : Nat) :
    ∀ m (σ : Asg), ohCur + m ≤ ohNext → ohNext + m ≤ doSplit →
      run (rsOhStayG doSplit ohCur ohNext m) σ = fun i =>
        if ohNext ≤ i ∧ i < ohNext + m then σ i ^^ (σ doSplit && σ (ohCur + (i - ohNext))) else σ i
  | 0, σ, _, _ => by
    funext i; simp only [rsOhStayG, run, List.foldl_nil, Nat.add_zero]
    have hnot : ¬ (ohNext ≤ i ∧ i < ohNext) := by omega
    simp only [hnot, ↓reduceIte]
  | s + 1, σ, h1, h2 => by
    simp only [rsOhStayG, run_append]
    rw [rsOhStayG_spec doSplit ohCur ohNext s σ (by omega) (by omega)]
    funext i; simp only [run, AG.step, List.foldl_cons, List.foldl_nil]
    by_cases heq : i = ohNext + s
    · subst i
      have h1' : ¬ (ohNext ≤ doSplit ∧ doSplit < ohNext + s) := by omega
      have h2' : ¬ (ohNext ≤ ohCur + s) := by omega
      have h4' : ohNext ≤ ohNext + s ∧ ohNext + s < ohNext + (s + 1) := by omega
      simp [h1', h2', h4']
    · simp only [heq, ↓reduceIte]
      by_cases hi : ohNext ≤ i ∧ i < ohNext + s
      · have hi' : ohNext ≤ i ∧ i < ohNext + (s + 1) := by omega
        simp [hi, hi']
      · have hi' : ¬ (ohNext ≤ i ∧ i < ohNext + (s + 1)) := by omega
        simp [hi, hi']

private theorem rsOhIncG_spec (doSplit ohCur ohNext : Nat) :
    ∀ m (σ : Asg), ohCur + m ≤ ohNext → ohNext + m + 1 ≤ doSplit →
      run (rsOhIncG doSplit ohCur ohNext m) σ = fun i =>
        if ohNext + 1 ≤ i ∧ i < ohNext + m + 1 then σ i ^^ (σ doSplit && σ (ohCur + (i - (ohNext + 1)))) else σ i
  | 0, σ, _, _ => by
    funext i; simp only [rsOhIncG, run, List.foldl_nil, Nat.add_zero]
    have hnot : ¬ (ohNext + 1 ≤ i ∧ i < ohNext + 1) := by omega
    simp only [hnot, ↓reduceIte]
  | s + 1, σ, h1, h2 => by
    simp only [rsOhIncG, run_append]
    rw [rsOhIncG_spec doSplit ohCur ohNext s σ (by omega) (by omega)]
    funext i; simp only [run, AG.step, List.foldl_cons, List.foldl_nil]
    by_cases heq : i = ohNext + s + 1
    · subst i
      have h1' : ¬ (ohNext + 1 ≤ doSplit ∧ doSplit < ohNext + s + 1) := by omega
      have h2' : ¬ (ohNext + 1 ≤ ohCur + s ∧ ohCur + s < ohNext + s + 1) := by omega
      have h4' : ohNext + 1 ≤ ohNext + s + 1 ∧ ohNext + s + 1 < ohNext + (s + 1) + 1 := by omega
      have h5' : ohNext + s + 1 - (ohNext + 1) = s := by omega
      simp [h1', h2', h4', h5']
    · simp only [heq, ↓reduceIte]
      by_cases hi : ohNext + 1 ≤ i ∧ i < ohNext + s + 1
      · have hi' : ohNext + 1 ≤ i ∧ i < ohNext + (s + 1) + 1 := by omega
        simp [hi, hi']
      · have hi' : ¬ (ohNext + 1 ≤ i ∧ i < ohNext + (s + 1) + 1) := by omega
        simp [hi, hi']

theorem rsOhUpdateG_spec (doSplit ohCur ohNext w curS : Nat) (hw : 1 ≤ w)
    (h1 : ohCur + w ≤ ohNext) (h2 : ohNext + w ≤ doSplit)
    (σ : Asg)
    (hz : ∀ s, s < w → σ (ohNext + s) = false)
    (hcur : ∀ s, s < w → σ (ohCur + s) = decide (s = curS))
    :
    run (rsOhUpdateG doSplit ohCur ohNext w) σ = fun i =>
      if ohNext ≤ i ∧ i < ohNext + w then
        decide (i - ohNext = if σ doSplit then curS + 1 else curS)
      else σ i := by
  unfold rsOhUpdateG
  simp only [run_append]
  set σ1 := run [AG.x doSplit] σ
  have hσ1 : ∀ i, σ1 i = if i = doSplit then !σ i else σ i := fun i => by simp [σ1, run, AG.step]
  set σ2 := run (rsOhStayG doSplit ohCur ohNext w) σ1
  have hσ2 : ∀ i, σ2 i = if ohNext ≤ i ∧ i < ohNext + w then σ1 i ^^ (σ1 doSplit && σ1 (ohCur + (i - ohNext))) else σ1 i :=
    fun i => congrFun (rsOhStayG_spec doSplit ohCur ohNext w σ1 h1 h2) i
  set σ3 := run [AG.x doSplit] σ2
  have hσ3 : ∀ i, σ3 i = if i = doSplit then !σ2 i else σ2 i := fun i => by simp [σ3, run, AG.step]
  have hσ3_eq : ∀ i, σ3 i = if ohNext ≤ i ∧ i < ohNext + w then (!σ doSplit && decide (i - ohNext = curS)) else σ i := by
    intro i
    rw [hσ3 i]
    by_cases hds : i = doSplit
    · subst i
      rw [hσ2 doSplit]
      simp [show ¬ (ohNext ≤ doSplit ∧ doSplit < ohNext + w) by omega, hσ1 doSplit]
    · simp only [hds, ↓reduceIte, hσ2 i]
      by_cases hi : ohNext ≤ i ∧ i < ohNext + w
      · simp only [hi, and_self, ↓reduceIte]
        have hlt : i - ohNext < w := by omega
        have hzi : σ i = false := by rw [show i = ohNext + (i - ohNext) by omega]; exact hz (i - ohNext) hlt
        rw [hσ1 i, hσ1 doSplit, hσ1 (ohCur + (i - ohNext))]
        simp only [hds, ↓reduceIte, show ohCur + (i - ohNext) ≠ doSplit by omega, hzi, hcur (i - ohNext) hlt]
        simp
      · simp only [hi, ↓reduceIte, hσ1 i, hds]
  rw [rsOhIncG_spec doSplit ohCur ohNext (w - 1) σ3 (by omega) (by omega)]
  funext i
  by_cases hi : ohNext ≤ i ∧ i < ohNext + w
  · simp only [hi, and_self, ↓reduceIte]
    have hds3 : σ3 doSplit = σ doSplit := by
      rw [hσ3_eq doSplit]; simp [show ¬ (ohNext ≤ doSplit ∧ doSplit < ohNext + w) by omega]
    by_cases hi0 : i = ohNext
    · subst i
      have hnotinc : ¬ (ohNext + 1 ≤ ohNext ∧ ohNext < ohNext + (w - 1) + 1) := by omega
      simp only [hnotinc, ↓reduceIte, hσ3_eq ohNext, hi, Nat.sub_self]
      cases hb : σ doSplit <;> simp
    · have hinc : ohNext + 1 ≤ i ∧ i < ohNext + (w - 1) + 1 := by omega
      simp only [hinc, and_self, ↓reduceIte, hσ3_eq i, hi, hds3]
      have hoh3 : σ3 (ohCur + (i - (ohNext + 1))) = decide (i - (ohNext + 1) = curS) := by
        rw [hσ3_eq _]; simp only [show ¬ (ohNext ≤ ohCur + (i - (ohNext + 1)) ∧ ohCur + (i - (ohNext + 1)) < ohNext + w) by omega, ↓reduceIte, hcur (i - (ohNext + 1)) (by omega)]
      rw [hoh3]
      cases hb : σ doSplit
      · simp
      · simp only [Bool.not_true, Bool.false_and, Bool.false_xor, Bool.true_and]
        have : (i - (ohNext + 1) = curS) ↔ (i - ohNext = curS + 1) := by omega
        simp [this]
  · have hnotinc : ¬ (ohNext + 1 ≤ i ∧ i < ohNext + (w - 1) + 1) := by omega
    simp only [hi, hnotinc, ↓reduceIte, hσ3_eq i]

/-- One reversible BFS step circuit at index `step < 2 * w - 2`. -/
def recSplitStepG (Wb w T p step : Nat) : List AG :=
  let nodeM := rsNodeReg p w step
  let dReg := p + rsDRegOff w
  let qReg := p + rsQRegOff w
  let zBit := p + rsZBitOff w
  let fireBit := p + rsFireOff w
  let doSplit := rsDoSplit p w step
  let ohCur := p + rsOhOff w + step * w
  let ohNext := p + rsOhOff w + (step + 1) * w
  let sub := p + rsSubOff w
  findSplitDivisorG nodeM (rsWitA Wb w step) (rsWitQ Wb w step) (rsWitC Wb w step) dReg w T sub ++
  divQuotCleanG nodeM dReg qReg w sub ++
  isZeroG dReg zBit (w + 1) sub ++
  [AG.x zBit, AG.x (ohCur + (w - 1)), AG.ccx zBit (ohCur + (w - 1)) doSplit,
   AG.x (ohCur + (w - 1)), AG.x zBit] ++
  isZeroG dReg zBit (w + 1) sub ++
  rsWriteChildrenG p dReg qReg doSplit ohCur fireBit w (w - 1) ++
  rsOhUpdateG doSplit ohCur ohNext w ++
  divQuotCleanG nodeM dReg qReg w sub ++
  findSplitDivisorG nodeM (rsWitA Wb w step) (rsWitQ Wb w step) (rsWitC Wb w step) dReg w T sub

/-- Loop of `steps` BFS steps. -/
def recSplitLoopG (Wb w T p : Nat) : Nat → List AG
  | 0 => []
  | k + 1 => recSplitLoopG Wb w T p k ++ recSplitStepG Wb w T p k

/-- Check `isDivWitness N k (st.nodes i)` for `i = 0 .. m - 1` into `p + rsAccOff w + i`. -/
def rsCheckLoopG (Nb Kb w p : Nat) : Nat → List AG
  | 0 => []
  | i + 1 => rsCheckLoopG Nb Kb w p i ++
      divCheckG Nb Kb (rsNodeReg p w i) (p + rsAccOff w + i) w (p + rsSubOff w)

/-- Forward pass of `recSplitG`: runs `2 * w - 2` BFS steps and computes `finalZero`. -/
def recSplitFwdG (Nb Kb Wb w T p : Nat) : List AG :=
  copyG Nb (rsNodeReg p w 0) (w + 1) ++
  [AG.x (rsOhReg p w 0 0)] ++
  recSplitLoopG Wb w T p (2 * w - 2) ++
  rsCheckLoopG Nb Kb w p (2 * w - 1) ++
  isZeroG (p + rsAccOff w) (p + rsFinalZeroOff w) (2 * w - 1) (p + rsSubOff w)

/-- Full clean-ancilla Bennett recursive-splitting circuit: XORs
    `decide (recSplitAcceptClamped N k w T (rawWitsOf σ Wb w))` into `out`,
    leaving all inputs unchanged and restoring all `recSplitSize w T` scratch wires to `false`. -/
def recSplitG (Nb Kb Wb out w T p : Nat) : List AG :=
  let fwd := recSplitFwdG Nb Kb Wb w T p
  let fz := p + rsFinalZeroOff w
  fwd ++ [AG.x fz, AG.cx fz out, AG.x fz] ++ fwd.reverse

/-! ### 4.2 Validity, touch, functional spec, soundness, and completeness of `recSplitG` -/

private theorem rsNode_bound {w i : Nat} (hi : i < 2 * w - 1) :
    i * (w + 1) + (w + 1) ≤ rsOhOff w := by
  unfold rsOhOff
  rw [show i * (w + 1) + (w + 1) = (i + 1) * (w + 1) by rw [Nat.add_mul, Nat.one_mul]]
  exact Nat.mul_le_mul_right (w + 1) (by omega)

private theorem rsOhRow_bound {w step : Nat} (hs : step < 2 * w - 2) :
    (step + 1) * w + w ≤ (2 * w - 1) * w := by
  have heq : (step + 1) * w + w = (step + 2) * w := by
    calc (step + 1) * w + w = (step + 1) * w + 1 * w := by rw [Nat.one_mul]
      _ = (step + 2) * w := (Nat.add_mul (step + 1) 1 w).symm
  rw [heq]; exact Nat.mul_le_mul_right w (by omega)

private theorem rsWit_bound {w s : Nat} (hs : s < 2 * w - 2) :
    (3 * s + 2) * (w + 1) + (w + 1) ≤ recSplitWitSize w := by
  unfold recSplitWitSize
  rw [show (3 * s + 2) * (w + 1) + (w + 1) = (3 * (s + 1)) * (w + 1) by
    simp only [Nat.add_mul, Nat.mul_add]; omega]
  exact Nat.mul_le_mul_right (w + 1) (by omega)

private theorem rsChildren_bound {w : Nat} (hw : 1 ≤ w) :
    (2 * (w - 1) + 1) * (w + 1) = rsOhOff w := by
  unfold rsOhOff; congr 1; omega

theorem recSplitStepG_valid (Wb w T p step : Nat) (hw : 2 ≤ w) (hstep : step < 2 * w - 2)
    (hW : Out Wb (recSplitWitSize w) p (recSplitSize w T)) :
    Valid (recSplitStepG Wb w T p step) := by
  unfold recSplitStepG
  have hnb := rsNode_bound (w := w) (i := step) (by omega)
  have hohb := rsOhRow_bound hstep
  have hwb := rsWit_bound hstep
  have hcb := rsChildren_bound (by omega : 1 ≤ w)
  have hoh_step : step * w + w = (step + 1) * w := by rw [Nat.add_mul, Nat.one_mul]
  have hwa_lt : rsWitA Wb w step + (w + 1) ≤ rsWitQ Wb w step := by
    unfold rsWitA rsWitQ; simp only [Nat.add_mul, Nat.one_mul]; omega
  have hwq_lt : rsWitQ Wb w step + (w + 1) ≤ rsWitC Wb w step := by
    unfold rsWitQ rsWitC; simp only [Nat.add_mul, Nat.one_mul]; omega
  have hwc_le : rsWitC Wb w step + (w + 1) ≤ Wb + recSplitWitSize w := by
    unfold rsWitC; omega
  have hW_sub : ∀ R, Wb ≤ R → R + (w + 1) ≤ Wb + recSplitWitSize w →
      Out R (w + 1) (p + rsSubOff w) (findSplitDivisorSize w T) := by
    intro R h1 h2
    unfold Out recSplitSize rsSubSize at hW
    rcases hW with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hOffs : rsOhOff w + (2 * w - 1) * w = rsHistOff w ∧ rsHistOff w + (2 * w - 2) = rsAccOff w ∧
      rsAccOff w + (2 * w - 1) = rsDRegOff w ∧ rsDRegOff w + (w + 1) = rsQRegOff w ∧
      rsQRegOff w + (w + 1) = rsZBitOff w ∧ rsZBitOff w + 1 = rsFireOff w ∧
      rsFireOff w + 1 = rsFinalZeroOff w ∧ rsFinalZeroOff w + 1 = rsSubOff w :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hv1 := findSplitDivisorG_valid (rsNodeReg p w step) (rsWitA Wb w step) (rsWitQ Wb w step)
    (rsWitC Wb w step) (p + rsDRegOff w) w T (p + rsSubOff w) (by omega)
    (Or.inl (by unfold rsNodeReg; omega))
    (hW_sub _ (by unfold rsWitA; omega) (by omega))
    (hW_sub _ (by unfold rsWitQ; omega) (by omega))
    (hW_sub _ (by unfold rsWitC; omega) (by omega))
    (Or.inl (by omega))
  have hv2 := divQuotCleanG_valid (rsNodeReg p w step) (p + rsDRegOff w) (p + rsQRegOff w) w (p + rsSubOff w)
    (Or.inl (by unfold rsNodeReg; omega)) (Or.inl (by omega)) (Or.inl (by omega))
  have hv3 := isZeroG_valid_rs (p + rsDRegOff w) (p + rsZBitOff w) (w + 1) (p + rsSubOff w) (Nat.succ_pos w)
    (Or.inl (by omega)) (Or.inl (by omega))
  have hv4 : Valid [AG.x (p + rsZBitOff w), AG.x (p + rsOhOff w + step * w + (w - 1)),
      AG.ccx (p + rsZBitOff w) (p + rsOhOff w + step * w + (w - 1)) (rsDoSplit p w step),
      AG.x (p + rsOhOff w + step * w + (w - 1)), AG.x (p + rsZBitOff w)] := by
    intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · trivial
    · trivial
    · simp only [AG.ok, rsDoSplit]; omega
    · trivial
    · trivial
  have hv5 := rsWriteChildrenG_valid p (p + rsDRegOff w) (p + rsQRegOff w) (rsDoSplit p w step)
    (p + rsOhOff w + step * w) (p + rsFireOff w) w (w - 1)
    (by omega) (by omega) (by omega) (by unfold rsDoSplit; omega)
    (fun s hs => by omega) (fun s hs => by unfold rsDoSplit; omega)
  have hv6 := rsOhUpdateG_valid (rsDoSplit p w step) (p + rsOhOff w + step * w)
    (p + rsOhOff w + (step + 1) * w) w (by omega) (by omega) (by unfold rsDoSplit; omega)
  exact valid_append (valid_append (valid_append (valid_append (valid_append (valid_append
    (valid_append (valid_append hv1 hv2) hv3) hv4) hv3) hv5) hv6) hv2) hv1

theorem recSplitStepG_touch (Wb w T p step : Nat) (hw : 2 ≤ w) (hstep : step < 2 * w - 2) :
    Touch (fun i =>
      (p ≤ i ∧ i < p + recSplitSize w T) ∨
      (Wb ≤ i ∧ i < Wb + recSplitWitSize w)) (recSplitStepG Wb w T p step) := by
  unfold recSplitStepG
  let P : Nat → Prop := fun i =>
    (p ≤ i ∧ i < p + recSplitSize w T) ∨ (Wb ≤ i ∧ i < Wb + recSplitWitSize w)
  have hnb := rsNode_bound (w := w) (i := step) (by omega)
  have hohb := rsOhRow_bound hstep
  have hwb := rsWit_bound hstep
  have hcb := rsChildren_bound (by omega : 1 ≤ w)
  have hoh_step : step * w + w = (step + 1) * w := by rw [Nat.add_mul, Nat.one_mul]
  have hwa_lt : rsWitA Wb w step + (w + 1) ≤ rsWitQ Wb w step := by
    unfold rsWitA rsWitQ; simp only [Nat.add_mul, Nat.one_mul]; omega
  have hwq_lt : rsWitQ Wb w step + (w + 1) ≤ rsWitC Wb w step := by
    unfold rsWitQ rsWitC; simp only [Nat.add_mul, Nat.one_mul]; omega
  have hwc_le : rsWitC Wb w step + (w + 1) ≤ Wb + recSplitWitSize w := by
    unfold rsWitC; omega
  have hOffs : rsOhOff w + (2 * w - 1) * w = rsHistOff w ∧ rsHistOff w + (2 * w - 2) = rsAccOff w ∧
      rsAccOff w + (2 * w - 1) = rsDRegOff w ∧ rsDRegOff w + (w + 1) = rsQRegOff w ∧
      rsQRegOff w + (w + 1) = rsZBitOff w ∧ rsZBitOff w + 1 = rsFireOff w ∧
      rsFireOff w + 1 = rsFinalZeroOff w ∧ rsFinalZeroOff w + 1 = rsSubOff w ∧
      rsSubOff w + rsSubSize w T = recSplitSize w T :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hsub : findSplitDivisorSize w T ≤ rsSubSize w T ∧ divQuotSize w ≤ rsSubSize w T ∧
      w + 1 ≤ rsSubSize w T := by
    unfold rsSubSize; omega
  have ht1 : Touch P (findSplitDivisorG (rsNodeReg p w step) (rsWitA Wb w step) (rsWitQ Wb w step)
      (rsWitC Wb w step) (p + rsDRegOff w) w T (p + rsSubOff w)) :=
    touch_mono (fun i hi => by
      dsimp only [P]
      rcases hi with h | h | h | h | h | h
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inl ⟨by unfold rsNodeReg at h; omega, by unfold rsNodeReg at h; omega⟩
      · exact Or.inr ⟨by unfold rsWitA at h; omega, by omega⟩
      · exact Or.inr ⟨by unfold rsWitQ at h; omega, by omega⟩
      · exact Or.inr ⟨by unfold rsWitC at h; omega, by omega⟩
      · exact Or.inl ⟨by omega, by omega⟩)
      (findSplitDivisorG_touch _ _ _ _ _ w T _ (by omega))
  have ht2 : Touch P (divQuotCleanG (rsNodeReg p w step) (p + rsDRegOff w) (p + rsQRegOff w) w (p + rsSubOff w)) :=
    touch_mono (fun i hi => by
      dsimp only [P]
      rcases hi with h | h | h | h
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inl ⟨by unfold rsNodeReg at h; omega, by unfold rsNodeReg at h; omega⟩
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inl ⟨by omega, by omega⟩)
      (divQuotCleanG_touch _ _ _ w _)
  have ht3 : Touch P (isZeroG (p + rsDRegOff w) (p + rsZBitOff w) (w + 1) (p + rsSubOff w)) :=
    touch_mono (fun i hi => by
      dsimp only [P]
      rcases hi with h | rfl | h
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inl ⟨by omega, by omega⟩)
      (isZeroG_touch_rs _ _ (w + 1) _)
  have ht4 : Touch P [AG.x (p + rsZBitOff w), AG.x (p + rsOhOff w + step * w + (w - 1)),
      AG.ccx (p + rsZBitOff w) (p + rsOhOff w + step * w + (w - 1)) (rsDoSplit p w step),
      AG.x (p + rsOhOff w + step * w + (w - 1)), AG.x (p + rsZBitOff w)] := by
    intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    dsimp only [P]
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inl ⟨by omega, by omega⟩
    · unfold rsDoSplit; exact ⟨Or.inl ⟨by omega, by omega⟩, Or.inl ⟨by omega, by omega⟩, Or.inl ⟨by omega, by omega⟩⟩
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inl ⟨by omega, by omega⟩
  have ht5 : Touch P (rsWriteChildrenG p (p + rsDRegOff w) (p + rsQRegOff w) (rsDoSplit p w step)
      (p + rsOhOff w + step * w) (p + rsFireOff w) w (w - 1)) :=
    touch_mono (fun i hi => by
      dsimp only [P, rsDoSplit] at hi ⊢
      rcases hi with h | h | h | rfl | h | rfl <;> exact Or.inl ⟨by omega, by omega⟩)
      (rsWriteChildrenG_touch _ _ _ _ _ _ w (w - 1))
  have ht6 : Touch P (rsOhUpdateG (rsDoSplit p w step) (p + rsOhOff w + step * w)
      (p + rsOhOff w + (step + 1) * w) w) :=
    touch_mono (fun i hi => by
      dsimp only [P, rsDoSplit] at hi ⊢
      rcases hi with rfl | h | h <;> exact Or.inl ⟨by omega, by omega⟩)
      (rsOhUpdateG_touch _ _ _ w (by omega))
  exact touch_append (touch_append (touch_append (touch_append (touch_append (touch_append
    (touch_append (touch_append ht1 ht2) ht3) ht4) ht3) ht5) ht6) ht2) ht1

theorem recSplitLoopG_valid (Wb w T p : Nat) (hw : 2 ≤ w)
    (hW : Out Wb (recSplitWitSize w) p (recSplitSize w T)) :
    ∀ steps, steps ≤ 2 * w - 2 → Valid (recSplitLoopG Wb w T p steps)
  | 0, _ => fun _ h => absurd h List.not_mem_nil
  | k + 1, hk =>
    valid_append (recSplitLoopG_valid Wb w T p hw hW k (by omega))
      (recSplitStepG_valid Wb w T p k hw (by omega) hW)

theorem recSplitLoopG_touch (Wb w T p : Nat) (hw : 2 ≤ w) :
    ∀ steps, steps ≤ 2 * w - 2 →
      Touch (fun i =>
        (p ≤ i ∧ i < p + recSplitSize w T) ∨
        (Wb ≤ i ∧ i < Wb + recSplitWitSize w)) (recSplitLoopG Wb w T p steps)
  | 0, _ => fun _ h => absurd h List.not_mem_nil
  | k + 1, hk =>
    touch_append (recSplitLoopG_touch Wb w T p hw k (by omega))
      (recSplitStepG_touch Wb w T p k hw (by omega))

theorem rsCheckLoopG_valid (Nb Kb w T p : Nat) (hw : 2 ≤ w)
    (hN : Out Nb (w + 1) p (recSplitSize w T))
    (hK : Out Kb (w + 1) p (recSplitSize w T)) :
    ∀ m, m ≤ 2 * w - 1 → Valid (rsCheckLoopG Nb Kb w p m)
  | 0, _ => fun _ h => absurd h List.not_mem_nil
  | i + 1, hi => by
    unfold rsCheckLoopG
    have hnb := rsNode_bound (w := w) (i := i) (by omega)
    have hOffs : rsOhOff w ≤ rsAccOff w ∧ rsAccOff w + (2 * w - 1) ≤ rsSubOff w ∧
        rsSubOff w + divCheckSize w ≤ recSplitSize w T := by
      refine ⟨?_, ?_, ?_⟩ <;> (simp only [rsHistOff, rsAccOff, rsDRegOff, rsQRegOff, rsZBitOff, rsFireOff, rsFinalZeroOff, rsSubOff, recSplitSize, rsSubSize]; omega)
    have hv := divCheckG_valid Nb Kb (rsNodeReg p w i) (p + rsAccOff w + i) w (p + rsSubOff w)
      (hN.imp (fun h => by omega) (fun h => by omega))
      (hK.imp (fun h => by omega) (fun h => by omega))
      (Or.inl (by unfold rsNodeReg; omega))
      (Or.inl (by omega))
    exact valid_append (rsCheckLoopG_valid Nb Kb w T p hw hN hK i (by omega)) hv

theorem rsCheckLoopG_touch (Nb Kb w T p : Nat) (hw : 2 ≤ w) :
    ∀ m, m ≤ 2 * w - 1 →
      Touch (fun i =>
        (p ≤ i ∧ i < p + recSplitSize w T) ∨
        (Nb ≤ i ∧ i < Nb + (w + 1)) ∨
        (Kb ≤ i ∧ i < Kb + (w + 1))) (rsCheckLoopG Nb Kb w p m)
  | 0, _ => fun _ h => absurd h List.not_mem_nil
  | i + 1, hi => by
    unfold rsCheckLoopG
    have hnb := rsNode_bound (w := w) (i := i) (by omega)
    have hOffs : rsOhOff w ≤ rsAccOff w ∧ rsAccOff w + (2 * w - 1) ≤ rsSubOff w ∧
        rsSubOff w + divCheckSize w ≤ recSplitSize w T := by
      refine ⟨?_, ?_, ?_⟩ <;> (simp only [rsHistOff, rsAccOff, rsDRegOff, rsQRegOff, rsZBitOff, rsFireOff, rsFinalZeroOff, rsSubOff, recSplitSize, rsSubSize]; omega)
    have ht : Touch (fun j => (p ≤ j ∧ j < p + recSplitSize w T) ∨
        (Nb ≤ j ∧ j < Nb + (w + 1)) ∨ (Kb ≤ j ∧ j < Kb + (w + 1)))
        (divCheckG Nb Kb (rsNodeReg p w i) (p + rsAccOff w + i) w (p + rsSubOff w)) :=
      touch_mono (fun j hj => by
        rcases hj with h | rfl | h | h | h
        · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact Or.inl ⟨by unfold rsNodeReg at h; omega, by unfold rsNodeReg at h; omega⟩)
        (divCheckG_touch_rs Nb Kb (rsNodeReg p w i) (p + rsAccOff w + i) w (p + rsSubOff w))
    exact touch_append (rsCheckLoopG_touch Nb Kb w T p hw i (by omega)) ht

theorem recSplitFwdG_valid (Nb Kb Wb w T p : Nat) (hw : 2 ≤ w)
    (hN : Out Nb (w + 1) p (recSplitSize w T))
    (hK : Out Kb (w + 1) p (recSplitSize w T))
    (hW : Out Wb (recSplitWitSize w) p (recSplitSize w T)) :
    Valid (recSplitFwdG Nb Kb Wb w T p) := by
  unfold recSplitFwdG
  have hOffs : w + 1 ≤ rsOhOff w ∧ rsOhOff w ≤ rsAccOff w ∧
      rsAccOff w + (2 * w - 1) ≤ rsFinalZeroOff w ∧ rsFinalZeroOff w + 1 = rsSubOff w ∧
      rsSubOff w + (2 * w - 1) ≤ recSplitSize w T := by
    have : 1 * (w + 1) ≤ (2 * w - 1) * (w + 1) := Nat.mul_le_mul_right (w + 1) (by omega)
    refine ⟨?_, ?_, ?_, rfl, ?_⟩ <;> (simp only [rsOhOff, rsHistOff, rsAccOff, rsDRegOff, rsQRegOff, rsZBitOff, rsFireOff, rsFinalZeroOff, rsSubOff, recSplitSize, rsSubSize]; omega)
  have hv1 := copyG_valid Nb (rsNodeReg p w 0) (w + 1)
    (by unfold rsNodeReg; simp only [Nat.zero_mul, Nat.add_zero]
        rcases hN with h | h
        · exact Or.inl h
        · exact Or.inr (by omega))
  have hv2 : Valid [AG.x (rsOhReg p w 0 0)] := by intro g hg; simp at hg; subst hg; trivial
  have hv3 := recSplitLoopG_valid Wb w T p hw hW (2 * w - 2) (Nat.le_refl _)
  have hv4 := rsCheckLoopG_valid Nb Kb w T p hw hN hK (2 * w - 1) (Nat.le_refl _)
  have hv5 := isZeroG_valid_rs (p + rsAccOff w) (p + rsFinalZeroOff w) (2 * w - 1) (p + rsSubOff w)
    (by omega) (Or.inl (by omega)) (Or.inl (by omega))
  exact valid_append (valid_append (valid_append (valid_append hv1 hv2) hv3) hv4) hv5

theorem recSplitFwdG_touch (Nb Kb Wb w T p : Nat) (hw : 2 ≤ w) :
    Touch (fun i =>
      (p ≤ i ∧ i < p + recSplitSize w T) ∨
      (Nb ≤ i ∧ i < Nb + (w + 1)) ∨
      (Kb ≤ i ∧ i < Kb + (w + 1)) ∨
      (Wb ≤ i ∧ i < Wb + recSplitWitSize w)) (recSplitFwdG Nb Kb Wb w T p) := by
  unfold recSplitFwdG
  let P : Nat → Prop := fun i =>
    (p ≤ i ∧ i < p + recSplitSize w T) ∨
    (Nb ≤ i ∧ i < Nb + (w + 1)) ∨
    (Kb ≤ i ∧ i < Kb + (w + 1)) ∨
    (Wb ≤ i ∧ i < Wb + recSplitWitSize w)
  have hOffs : w + 1 ≤ rsOhOff w ∧ rsOhOff w + 1 ≤ rsHistOff w ∧ rsHistOff w ≤ rsAccOff w ∧
      rsAccOff w + (2 * w - 1) ≤ rsFinalZeroOff w ∧ rsFinalZeroOff w + 1 = rsSubOff w ∧
      rsSubOff w + (2 * w - 1) ≤ recSplitSize w T := by
    have h1 : 1 * (w + 1) ≤ (2 * w - 1) * (w + 1) := Nat.mul_le_mul_right (w + 1) (by omega)
    have h2 : 1 ≤ (2 * w - 1) * w := Nat.mul_pos (by omega) (by omega)
    refine ⟨?_, ?_, ?_, ?_, rfl, ?_⟩ <;> (simp only [rsOhOff, rsHistOff, rsAccOff, rsDRegOff, rsQRegOff, rsZBitOff, rsFireOff, rsFinalZeroOff, rsSubOff, recSplitSize, rsSubSize]; omega)
  have ht1 : Touch P (copyG Nb (rsNodeReg p w 0) (w + 1)) :=
    touch_mono (fun i hi => by
      dsimp only [P]
      rcases hi with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl ⟨by unfold rsNodeReg at h; omega, by unfold rsNodeReg at h; simp only [Nat.zero_mul, Nat.add_zero] at h; omega⟩)
      (copyG_touch Nb (rsNodeReg p w 0) (w + 1))
  have ht2 : Touch P [AG.x (rsOhReg p w 0 0)] := by
    intro g hg; simp at hg; subst hg; dsimp only [P, rsOhReg]
    exact Or.inl ⟨by omega, by omega⟩
  have ht3 : Touch P (recSplitLoopG Wb w T p (2 * w - 2)) :=
    touch_mono (fun i hi => by
      dsimp only [P]
      rcases hi with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr h)))
      (recSplitLoopG_touch Wb w T p hw (2 * w - 2) (Nat.le_refl _))
  have ht4 : Touch P (rsCheckLoopG Nb Kb w p (2 * w - 1)) :=
    touch_mono (fun i hi => by
      dsimp only [P]
      rcases hi with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h)))
      (rsCheckLoopG_touch Nb Kb w T p hw (2 * w - 1) (Nat.le_refl _))
  have ht5 : Touch P (isZeroG (p + rsAccOff w) (p + rsFinalZeroOff w) (2 * w - 1) (p + rsSubOff w)) :=
    touch_mono (fun i hi => by
      dsimp only [P]
      rcases hi with h | rfl | h <;> exact Or.inl ⟨by omega, by omega⟩)
      (isZeroG_touch_rs _ _ (2 * w - 1) _)
  exact touch_append (touch_append (touch_append (touch_append ht1 ht2) ht3) ht4) ht5

theorem recSplitG_valid (Nb Kb Wb out w T p : Nat) (hw : 2 ≤ w)
    (hN : Out Nb (w + 1) p (recSplitSize w T))
    (hK : Out Kb (w + 1) p (recSplitSize w T))
    (hW : Out Wb (recSplitWitSize w) p (recSplitSize w T))
    (hout : out < p ∨ p + recSplitSize w T ≤ out) :
    Valid (recSplitG Nb Kb Wb out w T p) := by
  unfold recSplitG
  have hvf := recSplitFwdG_valid Nb Kb Wb w T p hw hN hK hW
  have hfz : rsFinalZeroOff w < recSplitSize w T := by
    simp only [rsFinalZeroOff, rsSubOff, recSplitSize]; omega
  have hvm : Valid [AG.x (p + rsFinalZeroOff w), AG.cx (p + rsFinalZeroOff w) out, AG.x (p + rsFinalZeroOff w)] := by
    intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · trivial
    · simp only [AG.ok]; omega
    · trivial
  exact valid_append (valid_append hvf hvm) (valid_reverse hvf)

theorem recSplitG_touch (Nb Kb Wb out w T p : Nat) (hw : 2 ≤ w) :
    Touch (fun i =>
      (p ≤ i ∧ i < p + recSplitSize w T) ∨ i = out ∨
      (Nb ≤ i ∧ i < Nb + (w + 1)) ∨
      (Kb ≤ i ∧ i < Kb + (w + 1)) ∨
      (Wb ≤ i ∧ i < Wb + recSplitWitSize w)) (recSplitG Nb Kb Wb out w T p) := by
  unfold recSplitG
  let P : Nat → Prop := fun i =>
    (p ≤ i ∧ i < p + recSplitSize w T) ∨ i = out ∨
    (Nb ≤ i ∧ i < Nb + (w + 1)) ∨
    (Kb ≤ i ∧ i < Kb + (w + 1)) ∨
    (Wb ≤ i ∧ i < Wb + recSplitWitSize w)
  have hfz : rsFinalZeroOff w < recSplitSize w T := by
    simp only [rsFinalZeroOff, rsSubOff, recSplitSize]; omega
  have htf : Touch P (recSplitFwdG Nb Kb Wb w T p) :=
    touch_mono (fun i hi => by
      dsimp only [P]
      rcases hi with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h))))
      (recSplitFwdG_touch Nb Kb Wb w T p hw)
  have htm : Touch P [AG.x (p + rsFinalZeroOff w), AG.cx (p + rsFinalZeroOff w) out, AG.x (p + rsFinalZeroOff w)] := by
    intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    dsimp only [P]
    rcases hg with rfl | rfl | rfl
    · exact Or.inl ⟨by omega, by omega⟩
    · exact ⟨Or.inl ⟨by omega, by omega⟩, Or.inr (Or.inl rfl)⟩
    · exact Or.inl ⟨by omega, by omega⟩
  exact touch_append (touch_append htf htm) (touch_reverse htf)

/-- Invariant satisfied by the workspace after `steps` BFS steps of `recSplitLoopG`. -/
private def RsLoopInv (_Wb w T p : Nat) (st : RecSplitState) (steps : Nat) (σ : Asg) : Prop :=
  (∀ i, i < 2 * w - 1 → val σ (rsNodeReg p w i) (w + 1) = st.nodes i) ∧
  (∀ s, s < w → σ (rsOhReg p w steps s) = decide (s = st.splits)) ∧
  (∀ step', steps < step' → step' < 2 * w - 1 → ∀ s, s < w → σ (rsOhReg p w step' s) = false) ∧
  (∀ step', steps ≤ step' → step' < 2 * w - 2 → σ (rsDoSplit p w step') = false) ∧
  (∀ i, p + rsAccOff w ≤ i → i < p + recSplitSize w T → σ i = false)

/-- Compute `d`, `q`, and the split flag, restoring `zBit`. -/
private theorem rs_step_flag (Wb w T p step : Nat) (hw : 2 ≤ w) (hstep : step < 2 * w - 2)
    (hW : Out Wb (recSplitWitSize w) p (recSplitSize w T))
    (st : RecSplitState) (σ : Asg)
    (hst_sp : st.splits ≤ w - 1)
    (hst_zero : ∀ j, 2 * st.splits + 1 ≤ j → st.nodes j = 0)
    (hst_le : ∀ j, st.nodes j ≤ 2 ^ w)
    (hQle : val σ (rsWitQ Wb w step) (w + 1) ≤ 2 ^ w)
    (hinv : RsLoopInv Wb w T p st step σ) :
    let nodeM := rsNodeReg p w step
    let dReg := p + rsDRegOff w
    let qReg := p + rsQRegOff w
    let zBit := p + rsZBitOff w
    let doSplit := rsDoSplit p w step
    let ohCur := p + rsOhOff w + step * w
    let sub := p + rsSubOff w
    let witA := rsWitA Wb w step
    let witQ := rsWitQ Wb w step
    let witC := rsWitC Wb w step
    let M := st.nodes step
    let w' := clampWit M (rawWitsOf σ Wb w step)
    let d := findSplitDivisor M w'.a w'.Q w'.c w T
    let q := if d = 0 then 0 else M / d
    let σ1 := run (findSplitDivisorG nodeM witA witQ witC dReg w T sub) σ
    let σ2 := run (divQuotCleanG nodeM dReg qReg w sub) σ1
    let doSplitGates := [AG.x zBit, AG.x (ohCur + (w - 1)), AG.ccx zBit (ohCur + (w - 1)) doSplit,
      AG.x (ohCur + (w - 1)), AG.x zBit]
    let σ5 := run (isZeroG dReg zBit (w + 1) sub)
      (run doSplitGates (run (isZeroG dReg zBit (w + 1) sub) σ2))
    (∀ i, σ1 i = if dReg ≤ i ∧ i < dReg + (w + 1) then natBit d (i - dReg) else σ i) ∧
    (∀ i, σ2 i = if qReg ≤ i ∧ i < qReg + (w + 1) then natBit q (i - qReg) else σ1 i) ∧
    (∀ i, σ5 i = if i = doSplit then decide (d ≠ 0 ∧ st.splits < w - 1) else σ2 i) ∧
    d ≤ 2 ^ w ∧
    val σ1 dReg (w + 1) = d := by
  have hnb := rsNode_bound (w := w) (i := step) (by omega)
  have hohb := rsOhRow_bound hstep
  have hwb := rsWit_bound hstep
  have hcb := rsChildren_bound (by omega : 1 ≤ w)
  have hoh_step : step * w + w = (step + 1) * w := by rw [Nat.add_mul, Nat.one_mul]
  have hwa_lt : rsWitA Wb w step + (w + 1) ≤ rsWitQ Wb w step := by
    unfold rsWitA rsWitQ; simp only [Nat.add_mul, Nat.one_mul]; omega
  have hwq_lt : rsWitQ Wb w step + (w + 1) ≤ rsWitC Wb w step := by
    unfold rsWitQ rsWitC; simp only [Nat.add_mul, Nat.one_mul]; omega
  have hwc_le : rsWitC Wb w step + (w + 1) ≤ Wb + recSplitWitSize w := by
    unfold rsWitC; omega
  have hOffs : rsOhOff w + (2 * w - 1) * w = rsHistOff w ∧ rsHistOff w + (2 * w - 2) = rsAccOff w ∧
      rsAccOff w + (2 * w - 1) = rsDRegOff w ∧ rsDRegOff w + (w + 1) = rsQRegOff w ∧
      rsQRegOff w + (w + 1) = rsZBitOff w ∧ rsZBitOff w + 1 = rsFireOff w ∧
      rsFireOff w + 1 = rsFinalZeroOff w ∧ rsFinalZeroOff w + 1 = rsSubOff w ∧
      rsSubOff w + rsSubSize w T = recSplitSize w T :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hsub : findSplitDivisorSize w T ≤ rsSubSize w T ∧ divQuotSize w ≤ rsSubSize w T ∧
      w + 1 ≤ rsSubSize w T := by
    unfold rsSubSize; omega
  set nodeM := rsNodeReg p w step
  set dReg := p + rsDRegOff w
  set qReg := p + rsQRegOff w
  set zBit := p + rsZBitOff w
  set fireBit := p + rsFireOff w
  set doSplit := rsDoSplit p w step
  set ohCur := p + rsOhOff w + step * w
  set ohNext := p + rsOhOff w + (step + 1) * w
  set sub := p + rsSubOff w
  set witA := rsWitA Wb w step
  set witQ := rsWitQ Wb w step
  set witC := rsWitC Wb w step
  have hW_disj : ∀ R, Wb ≤ R → R + (w + 1) ≤ Wb + recSplitWitSize w →
      (R + (w + 1) ≤ p ∨ p + recSplitSize w T ≤ R) := by
    intro R h1 h2; rcases hW with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hA_disj := hW_disj witA (by unfold witA rsWitA; omega) (by omega)
  have hQ_disj := hW_disj witQ (by unfold witQ rsWitQ; omega) (by omega)
  have hC_disj := hW_disj witC (by unfold witC rsWitC; omega) (by omega)
  have hM_val : val σ nodeM (w + 1) = st.nodes step := hinv.1 step (by omega)
  set M := st.nodes step
  set w' := clampWit M (rawWitsOf σ Wb w step)
  set d := findSplitDivisor M w'.a w'.Q w'.c w T
  set q := if d = 0 then 0 else M / d
  -- Step 1: findSplitDivisorG
  have hf1 := findSplitDivisorG_spec nodeM witA witQ witC dReg w T sub (by omega) σ
    (Or.inl (by unfold nodeM rsNodeReg; omega))
    (hA_disj.imp (fun h => by omega) (fun h => by omega))
    (hQ_disj.imp (fun h => by omega) (fun h => by omega))
    (hC_disj.imp (fun h => by omega) (fun h => by omega))
    (Or.inl (by omega))
    (Or.inr (by unfold nodeM rsNodeReg; omega))
    (hA_disj.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))
    (hQ_disj.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))
    (hC_disj.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))
    (fun i hi1 hi2 => hinv.2.2.2.2 i (by omega) (by omega))
    (by rw [hM_val]; exact hst_le step) hQle
  set σ1 := run (findSplitDivisorG nodeM witA witQ witC dReg w T sub) σ
  have hσ1 : ∀ i, σ1 i = if dReg ≤ i ∧ i < dReg + (w + 1) then natBit d (i - dReg) else σ i := by
    intro i; rw [show σ1 i = _ from congrFun hf1 i]
    by_cases hi : dReg ≤ i ∧ i < dReg + (w + 1)
    · simp only [hi, and_self, ↓reduceIte, hinv.2.2.2.2 i (by omega) (by omega), Bool.false_xor]
      rw [hM_val]; rfl
    · simp only [hi, ↓reduceIte]
  have hd_le : d ≤ 2 ^ w := Nat.le_trans (findSplitDivisor_le M w'.a w'.Q w'.c w T) (hst_le step)
  have hD1 : val σ1 dReg (w + 1) = d := by
    have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
    have hlt : d < 2 ^ (w + 1) := by rw [Nat.pow_succ]; omega
    rw [val_natBit (w + 1) dReg d σ1 (fun k hk => by rw [hσ1 (dReg + k)]; simp [show dReg ≤ dReg + k ∧ dReg + k < dReg + (w + 1) by omega]), Nat.mod_eq_of_lt hlt]
  have hM1 : val σ1 nodeM (w + 1) = M := by
    rw [← hM_val]; exact val_congr (fun i hi1 hi2 => by rw [hσ1 i]; simp [show ¬ (dReg ≤ i ∧ i < dReg + (w + 1)) by unfold nodeM rsNodeReg at hi2; omega])
  -- Step 2: divQuotCleanG
  have hq1 := divQuotCleanG_spec nodeM dReg qReg w sub σ1
    (Or.inl (by unfold nodeM rsNodeReg; omega)) (Or.inl (by omega)) (Or.inl (by omega))
    (Or.inr (by unfold nodeM rsNodeReg; omega)) (Or.inr (by omega))
    (fun i hi1 hi2 => by rw [hσ1 i]; simp [show ¬ (dReg ≤ i ∧ i < dReg + (w + 1)) by omega, hinv.2.2.2.2 i (by omega) (by omega)])
    (by rw [hD1]; exact hd_le)
  set σ2 := run (divQuotCleanG nodeM dReg qReg w sub) σ1
  have hσ2 : ∀ i, σ2 i = if qReg ≤ i ∧ i < qReg + (w + 1) then natBit q (i - qReg) else σ1 i := by
    intro i; rw [show σ2 i = _ from congrFun hq1 i, hM1, hD1]
    by_cases hi : qReg ≤ i ∧ i < qReg + (w + 1)
    · simp only [hi, and_self, ↓reduceIte, hσ1 i, show ¬ (dReg ≤ i ∧ i < dReg + (w + 1)) by omega,
        hinv.2.2.2.2 i (by omega) (by omega), Bool.false_xor]; rfl
    · simp only [hi, ↓reduceIte]
  -- Step 3-5: isZeroG + doSplit + isZeroG
  have hD2 : val σ2 dReg (w + 1) = d := by
    rw [← hD1]; exact val_congr (fun i hi1 hi2 => by rw [hσ2 i]; simp [show ¬ (qReg ≤ i ∧ i < qReg + (w + 1)) by omega])
  have hiz1 := fun i => congrFun (isZeroG_spec dReg zBit (w + 1) sub (Or.inl (by omega)) (Or.inr (by omega))
    (Or.inl (by omega)) σ2 (fun i hi1 hi2 => by
      rw [hσ2 i]; simp only [show ¬ (qReg ≤ i ∧ i < qReg + (w + 1)) by omega, ↓reduceIte,
        hσ1 i, show ¬ (dReg ≤ i ∧ i < dReg + (w + 1)) by omega]
      exact hinv.2.2.2.2 i (by omega) (by omega))) i
  set σ3 := run (isZeroG dReg zBit (w + 1) sub) σ2
  have hσ3 : ∀ i, σ3 i = if i = zBit then decide (d = 0) else σ2 i := by
    intro i; rw [hiz1 i, hD2]
    by_cases hi : i = zBit
    · subst i; simp [hσ2 zBit, show ¬ (qReg ≤ zBit ∧ zBit < qReg + (w + 1)) by omega,
        hσ1 zBit, show ¬ (dReg ≤ zBit ∧ dReg + (w + 1) > zBit) by omega, hinv.2.2.2.2 zBit (by omega) (by omega)]
    · simp [hi]
  set doSplitGates := [AG.x zBit, AG.x (ohCur + (w - 1)), AG.ccx zBit (ohCur + (w - 1)) doSplit,
      AG.x (ohCur + (w - 1)), AG.x zBit]
  set σ4 := run doSplitGates σ3
  have hoh_last : σ3 (ohCur + (w - 1)) = decide (w - 1 = st.splits) := by
    rw [hσ3 _]
    simp only [show ohCur + (w - 1) ≠ zBit by omega, ↓reduceIte, hσ2 _, show ¬ (qReg ≤ ohCur + (w - 1) ∧ ohCur + (w - 1) < qReg + (w + 1)) by omega,
      hσ1 _, show ¬ (dReg ≤ ohCur + (w - 1) ∧ ohCur + (w - 1) < dReg + (w + 1)) by omega]
    exact hinv.2.1 (w - 1) (by omega)
  have hds_zero : σ3 doSplit = false := by
    rw [hσ3 doSplit]
    simp only [show doSplit ≠ zBit by unfold doSplit rsDoSplit; omega, ↓reduceIte, hσ2 doSplit, show ¬ (qReg ≤ doSplit ∧ doSplit < qReg + (w + 1)) by unfold doSplit rsDoSplit; omega,
      hσ1 doSplit, show ¬ (dReg ≤ doSplit ∧ doSplit < dReg + (w + 1)) by unfold doSplit rsDoSplit; omega]
    exact hinv.2.2.2.1 step (Nat.le_refl _) hstep
  have hcond_eq : (!(decide (d = 0)) && !(decide (w - 1 = st.splits))) = decide (d ≠ 0 ∧ st.splits < w - 1) := by
    by_cases h1 : d = 0 <;> by_cases h2 : st.splits < w - 1 <;> simp [h1, h2, show w - 1 = st.splits ↔ ¬ st.splits < w - 1 by omega]
  have hσ4 : ∀ i, σ4 i = if i = doSplit then decide (d ≠ 0 ∧ st.splits < w - 1) else σ3 i := by
    intro i
    simp only [σ4, doSplitGates, run, AG.step, List.foldl_cons, List.foldl_nil]
    have hne1 : zBit ≠ ohCur + (w - 1) := by omega
    have hne2 : zBit ≠ doSplit := by unfold doSplit rsDoSplit; omega
    have hne3 : ohCur + (w - 1) ≠ doSplit := by unfold doSplit rsDoSplit; omega
    by_cases hds : i = doSplit
    · subst i
      by_cases h1 : d = 0 <;> by_cases h2 : st.splits < w - 1 <;>
        simp [hne1, hne1.symm, hne2.symm, hne3.symm, hds_zero, hσ3 zBit, hoh_last, h1, h2, show w - 1 = st.splits ↔ ¬ st.splits < w - 1 by omega]
    · by_cases hz : i = zBit
      · subst i; simp [hne1, hne2]
      · by_cases ho : i = ohCur + (w - 1)
        · subst i; simp [hne1.symm, hne3]
        · simp [hds, hz, ho]
  have hD4 : val σ4 dReg (w + 1) = d := by
    rw [← hD2]; exact val_congr (fun i hi1 hi2 => by
      rw [hσ4 i]
      simp only [show i ≠ doSplit by unfold doSplit rsDoSplit; omega, ↓reduceIte, hσ3 i, show i ≠ zBit by omega])
  have hiz2 := fun i => congrFun (isZeroG_spec dReg zBit (w + 1) sub (Or.inl (by omega)) (Or.inr (by omega))
    (Or.inl (by omega)) σ4 (fun i hi1 hi2 => by
      rw [hσ4 i]
      simp only [show i ≠ doSplit by unfold doSplit rsDoSplit; omega, ↓reduceIte,
        hσ3 i, show i ≠ zBit by omega, hσ2 i, show ¬ (qReg ≤ i ∧ i < qReg + (w + 1)) by omega,
        hσ1 i, show ¬ (dReg ≤ i ∧ i < dReg + (w + 1)) by omega, hinv.2.2.2.2 i (by omega) (by omega)])) i
  set σ5 := run (isZeroG dReg zBit (w + 1) sub) σ4
  have hσ5 : ∀ i, σ5 i = if i = doSplit then decide (d ≠ 0 ∧ st.splits < w - 1) else σ2 i := by
    intro i; rw [hiz2 i, hD4]
    by_cases hz : i = zBit
    · subst i
      rw [hσ4 zBit]
      simp only [show zBit ≠ doSplit by unfold doSplit rsDoSplit; omega, ↓reduceIte, hσ3 zBit, Bool.xor_self]
      exact (by rw [hσ2 zBit]; simp [show ¬ (qReg ≤ zBit ∧ zBit < qReg + (w + 1)) by omega,
        hσ1 zBit, show ¬ (dReg ≤ zBit ∧ zBit < dReg + (w + 1)) by omega, hinv.2.2.2.2 zBit (by omega) (by omega)] : σ2 zBit = false).symm
    · simp only [hz, ↓reduceIte, hσ4 i]
      by_cases hds : i = doSplit
      · simp [hds]
      · simp [hds, hσ3 i, hz]
  exact ⟨hσ1, hσ2, hσ5, hd_le, hD1⟩

/-- Write children and update the one-hot row. -/
private theorem rs_step_write (Wb w T p step : Nat) (hw : 2 ≤ w) (hstep : step < 2 * w - 2)
    (hW : Out Wb (recSplitWitSize w) p (recSplitSize w T))
    (st : RecSplitState) (σ : Asg)
    (hst_sp : st.splits ≤ w - 1)
    (hst_zero : ∀ j, 2 * st.splits + 1 ≤ j → st.nodes j = 0)
    (hst_le : ∀ j, st.nodes j ≤ 2 ^ w)
    (hQle : val σ (rsWitQ Wb w step) (w + 1) ≤ 2 ^ w)
    (hinv : RsLoopInv Wb w T p st step σ)
    (σ1 σ2 σ5 : Asg)
    (hσ1 : ∀ i, σ1 i =
      if (p + rsDRegOff w) ≤ i ∧ i < (p + rsDRegOff w) + (w + 1) then
        natBit (findSplitDivisor (st.nodes step)
          (clampWit (st.nodes step) (rawWitsOf σ Wb w step)).a
          (clampWit (st.nodes step) (rawWitsOf σ Wb w step)).Q
          (clampWit (st.nodes step) (rawWitsOf σ Wb w step)).c w T)
          (i - (p + rsDRegOff w))
      else σ i)
    (hσ2 : ∀ i, σ2 i =
      if (p + rsQRegOff w) ≤ i ∧ i < (p + rsQRegOff w) + (w + 1) then
        natBit (if findSplitDivisor (st.nodes step)
            (clampWit (st.nodes step) (rawWitsOf σ Wb w step)).a
            (clampWit (st.nodes step) (rawWitsOf σ Wb w step)).Q
            (clampWit (st.nodes step) (rawWitsOf σ Wb w step)).c w T = 0 then 0
          else st.nodes step / findSplitDivisor (st.nodes step)
            (clampWit (st.nodes step) (rawWitsOf σ Wb w step)).a
            (clampWit (st.nodes step) (rawWitsOf σ Wb w step)).Q
            (clampWit (st.nodes step) (rawWitsOf σ Wb w step)).c w T)
          (i - (p + rsQRegOff w))
      else σ1 i)
    (hσ5 : ∀ i, σ5 i =
      if i = rsDoSplit p w step then
        decide (findSplitDivisor (st.nodes step)
          (clampWit (st.nodes step) (rawWitsOf σ Wb w step)).a
          (clampWit (st.nodes step) (rawWitsOf σ Wb w step)).Q
          (clampWit (st.nodes step) (rawWitsOf σ Wb w step)).c w T ≠ 0 ∧
          st.splits < w - 1)
      else σ2 i)
    (hD1 : val σ1 (p + rsDRegOff w) (w + 1) =
      findSplitDivisor (st.nodes step)
        (clampWit (st.nodes step) (rawWitsOf σ Wb w step)).a
        (clampWit (st.nodes step) (rawWitsOf σ Wb w step)).Q
        (clampWit (st.nodes step) (rawWitsOf σ Wb w step)).c w T) :
    let dReg := p + rsDRegOff w
    let qReg := p + rsQRegOff w
    let fireBit := p + rsFireOff w
    let doSplit := rsDoSplit p w step
    let ohCur := p + rsOhOff w + step * w
    let ohNext := p + rsOhOff w + (step + 1) * w
    let nodeM := rsNodeReg p w step
    let M := st.nodes step
    let d := findSplitDivisor M (clampWit M (rawWitsOf σ Wb w step)).a
      (clampWit M (rawWitsOf σ Wb w step)).Q
      (clampWit M (rawWitsOf σ Wb w step)).c w T
    let σ6 := run (rsWriteChildrenG p dReg qReg doSplit ohCur fireBit w (w - 1)) σ5
    let σ7 := run (rsOhUpdateG doSplit ohCur ohNext w) σ6
    (∀ i, p + rsOhOff w ≤ i → σ6 i = σ5 i) ∧
    (∀ i, nodeM ≤ i → i < nodeM + (w + 1) → σ7 i = σ i) ∧
    val σ7 nodeM (w + 1) = M ∧
    val σ7 dReg (w + 1) = d ∧
    run (rsWriteChildrenG p dReg qReg doSplit ohCur fireBit w (w - 1)) σ5 =
      (fun i =>
        if σ5 doSplit ∧ st.splits < w - 1 ∧
           p + (2 * st.splits + 1) * (w + 1) ≤ i ∧ i < p + (2 * st.splits + 2) * (w + 1) then
          σ5 i ^^ σ5 (dReg + (i - (p + (2 * st.splits + 1) * (w + 1))))
        else if σ5 doSplit ∧ st.splits < w - 1 ∧
           p + (2 * st.splits + 2) * (w + 1) ≤ i ∧ i < p + (2 * st.splits + 3) * (w + 1) then
          σ5 i ^^ σ5 (qReg + (i - (p + (2 * st.splits + 2) * (w + 1))))
        else σ5 i) ∧
    run (rsOhUpdateG doSplit ohCur ohNext w) σ6 =
      (fun i =>
        if ohNext ≤ i ∧ i < ohNext + w then
          decide (i - ohNext = if σ6 doSplit then st.splits + 1 else st.splits)
        else σ6 i) := by
  have hnb := rsNode_bound (w := w) (i := step) (by omega)
  have hohb := rsOhRow_bound hstep
  have hwb := rsWit_bound hstep
  have hcb := rsChildren_bound (by omega : 1 ≤ w)
  have hoh_step : step * w + w = (step + 1) * w := by rw [Nat.add_mul, Nat.one_mul]
  have hwa_lt : rsWitA Wb w step + (w + 1) ≤ rsWitQ Wb w step := by
    unfold rsWitA rsWitQ; simp only [Nat.add_mul, Nat.one_mul]; omega
  have hwq_lt : rsWitQ Wb w step + (w + 1) ≤ rsWitC Wb w step := by
    unfold rsWitQ rsWitC; simp only [Nat.add_mul, Nat.one_mul]; omega
  have hwc_le : rsWitC Wb w step + (w + 1) ≤ Wb + recSplitWitSize w := by
    unfold rsWitC; omega
  have hOffs : rsOhOff w + (2 * w - 1) * w = rsHistOff w ∧ rsHistOff w + (2 * w - 2) = rsAccOff w ∧
      rsAccOff w + (2 * w - 1) = rsDRegOff w ∧ rsDRegOff w + (w + 1) = rsQRegOff w ∧
      rsQRegOff w + (w + 1) = rsZBitOff w ∧ rsZBitOff w + 1 = rsFireOff w ∧
      rsFireOff w + 1 = rsFinalZeroOff w ∧ rsFinalZeroOff w + 1 = rsSubOff w ∧
      rsSubOff w + rsSubSize w T = recSplitSize w T :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hsub : findSplitDivisorSize w T ≤ rsSubSize w T ∧ divQuotSize w ≤ rsSubSize w T ∧
      w + 1 ≤ rsSubSize w T := by
    unfold rsSubSize; omega
  set nodeM := rsNodeReg p w step
  set dReg := p + rsDRegOff w
  set qReg := p + rsQRegOff w
  set zBit := p + rsZBitOff w
  set fireBit := p + rsFireOff w
  set doSplit := rsDoSplit p w step
  set ohCur := p + rsOhOff w + step * w
  set ohNext := p + rsOhOff w + (step + 1) * w
  set sub := p + rsSubOff w
  set witA := rsWitA Wb w step
  set witQ := rsWitQ Wb w step
  set witC := rsWitC Wb w step
  have hW_disj : ∀ R, Wb ≤ R → R + (w + 1) ≤ Wb + recSplitWitSize w →
      (R + (w + 1) ≤ p ∨ p + recSplitSize w T ≤ R) := by
    intro R h1 h2; rcases hW with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hA_disj := hW_disj witA (by unfold witA rsWitA; omega) (by omega)
  have hQ_disj := hW_disj witQ (by unfold witQ rsWitQ; omega) (by omega)
  have hC_disj := hW_disj witC (by unfold witC rsWitC; omega) (by omega)
  have hM_val : val σ nodeM (w + 1) = st.nodes step := hinv.1 step (by omega)
  set M := st.nodes step
  set w' := clampWit M (rawWitsOf σ Wb w step)
  set d := findSplitDivisor M w'.a w'.Q w'.c w T
  set q := if d = 0 then 0 else M / d
  -- Rebind the abstract states so the original step-6/7 proof applies.
  -- σ1/σ2/σ5 are parameters; the original names are reused below.
  -- Step 6: rsWriteChildrenG
  have hwc := rsWriteChildrenG_spec p dReg qReg doSplit ohCur fireBit w (curS := st.splits) (w - 1) σ5
    (by omega) (by omega) (by unfold doSplit rsDoSplit; omega) (by omega) (by omega)
    (Or.inr (by omega)) (Or.inr (by omega)) (by unfold doSplit rsDoSplit; omega)
    (fun s hs => by omega)
    (by rw [hσ5 fireBit]
        simp only [show fireBit ≠ doSplit by unfold doSplit rsDoSplit; omega, ↓reduceIte, hσ2 fireBit, show ¬ (qReg ≤ fireBit ∧ fireBit < qReg + (w + 1)) by omega,
          hσ1 fireBit, show ¬ (dReg ≤ fireBit ∧ fireBit < dReg + (w + 1)) by omega, hinv.2.2.2.2 fireBit (by omega) (by omega)])
    (fun s hs => by
      rw [hσ5 _]
      simp only [show ohCur + s ≠ doSplit by unfold doSplit rsDoSplit; omega, ↓reduceIte, hσ2 _, show ¬ (qReg ≤ ohCur + s ∧ ohCur + s < qReg + (w + 1)) by omega,
        hσ1 _, show ¬ (dReg ≤ ohCur + s ∧ ohCur + s < dReg + (w + 1)) by omega]
      exact hinv.2.1 s (by omega))
  set σ6 := run (rsWriteChildrenG p dReg qReg doSplit ohCur fireBit w (w - 1)) σ5
  -- Step 7: rsOhUpdateG
  have hσ6_above : ∀ i, p + rsOhOff w ≤ i → σ6 i = σ5 i := by
    intro i hi; rw [show σ6 i = _ from congrFun hwc i]
    by_cases hlt : st.splits < w - 1
    · have h1 : (2 * st.splits + 2) * (w + 1) ≤ rsOhOff w := by
        unfold rsOhOff; exact Nat.mul_le_mul_right (w + 1) (by omega)
      have h2 : (2 * st.splits + 3) * (w + 1) ≤ rsOhOff w := by
        unfold rsOhOff; exact Nat.mul_le_mul_right (w + 1) (by omega)
      simp [show ¬ (σ5 doSplit = true ∧ st.splits < w - 1 ∧ p + (2 * st.splits + 1) * (w + 1) ≤ i ∧ i < p + (2 * st.splits + 2) * (w + 1)) by omega,
            show ¬ (σ5 doSplit = true ∧ st.splits < w - 1 ∧ p + (2 * st.splits + 2) * (w + 1) ≤ i ∧ i < p + (2 * st.splits + 3) * (w + 1)) by omega]
    · simp [hlt]
  have hoh := rsOhUpdateG_spec doSplit ohCur ohNext w st.splits (by omega) (by omega)
    (by unfold doSplit rsDoSplit; omega) σ6
    (fun s hs => by
      rw [hσ6_above _ (by omega), hσ5 _]
      simp only [show ohNext + s ≠ doSplit by unfold doSplit rsDoSplit; omega, ↓reduceIte,
        hσ2 _, show ¬ (qReg ≤ ohNext + s ∧ ohNext + s < qReg + (w + 1)) by omega,
        hσ1 _, show ¬ (dReg ≤ ohNext + s ∧ ohNext + s < dReg + (w + 1)) by omega]
      exact hinv.2.2.1 (step + 1) (by omega) (by omega) s hs)
    (fun s hs => by
      rw [hσ6_above _ (by omega), hσ5 _]
      simp only [show ohCur + s ≠ doSplit by unfold doSplit rsDoSplit; omega, ↓reduceIte,
        hσ2 _, show ¬ (qReg ≤ ohCur + s ∧ ohCur + s < qReg + (w + 1)) by omega,
        hσ1 _, show ¬ (dReg ≤ ohCur + s ∧ ohCur + s < dReg + (w + 1)) by omega]
      exact hinv.2.1 s hs)
  set σ7 := run (rsOhUpdateG doSplit ohCur ohNext w) σ6
  -- Crucial: nodeM was NOT modified by steps 1..7!
  have hnodeM_eq : ∀ i, nodeM ≤ i → i < nodeM + (w + 1) → σ7 i = σ i := by
    intro i hi1 hi2
    rw [show σ7 i = _ from congrFun hoh i]
    have hnotOh : ¬ (ohNext ≤ i ∧ i < ohNext + w) := by unfold nodeM rsNodeReg at hi2; omega
    simp only [hnotOh, ↓reduceIte, show σ6 i = _ from congrFun hwc i]
    have hnotChild : ¬ (σ5 doSplit = true ∧ st.splits < w - 1 ∧
        p + (2 * st.splits + 1) * (w + 1) ≤ i ∧ i < p + (2 * st.splits + 2) * (w + 1)) ∧
        ¬ (σ5 doSplit = true ∧ st.splits < w - 1 ∧
        p + (2 * st.splits + 2) * (w + 1) ≤ i ∧ i < p + (2 * st.splits + 3) * (w + 1)) := by
      have hds5 : σ5 doSplit = decide (d ≠ 0 ∧ st.splits < w - 1) := by rw [hσ5 doSplit]; simp
      constructor
      · rintro ⟨hds, _, hlo, _⟩
        rw [hds5, decide_eq_true_eq] at hds
        have hMne0 : M ≠ 0 := by
          intro h0; exact hds.1 (findSplitDivisor_lt_two M w'.a w'.Q w'.c w T (by omega))
        have hlt_step : step < 2 * st.splits + 1 := by
          by_contra hge; exact hMne0 (hst_zero step (by omega))
        have hmul : (step + 1) * (w + 1) ≤ (2 * st.splits + 1) * (w + 1) :=
          Nat.mul_le_mul_right (w + 1) (by omega)
        unfold nodeM rsNodeReg at hi2
        have hstep1 : step * (w + 1) + (w + 1) = (step + 1) * (w + 1) := by rw [Nat.add_mul, Nat.one_mul]
        omega
      · rintro ⟨hds, _, hlo, _⟩
        rw [hds5, decide_eq_true_eq] at hds
        have hMne0 : M ≠ 0 := by
          intro h0; exact hds.1 (findSplitDivisor_lt_two M w'.a w'.Q w'.c w T (by omega))
        have hlt_step : step < 2 * st.splits + 1 := by
          by_contra hge; exact hMne0 (hst_zero step (by omega))
        have hmul : (step + 1) * (w + 1) ≤ (2 * st.splits + 2) * (w + 1) :=
          Nat.mul_le_mul_right (w + 1) (by omega)
        unfold nodeM rsNodeReg at hi2
        have hstep1 : step * (w + 1) + (w + 1) = (step + 1) * (w + 1) := by rw [Nat.add_mul, Nat.one_mul]
        omega
    simp only [hnotChild.1, hnotChild.2, ↓reduceIte, hσ5 i,
      show i ≠ doSplit by unfold nodeM rsNodeReg at hi2; unfold doSplit rsDoSplit; omega,
      hσ2 i, show ¬ (qReg ≤ i ∧ i < qReg + (w + 1)) by unfold nodeM rsNodeReg at hi2; omega,
      hσ1 i, show ¬ (dReg ≤ i ∧ i < dReg + (w + 1)) by unfold nodeM rsNodeReg at hi2; omega]
  have hM7 : val σ7 nodeM (w + 1) = M := by rw [← hM_val]; exact val_congr hnodeM_eq
  have hD7 : val σ7 dReg (w + 1) = d := by
    rw [← hD1]; exact val_congr (fun i hi1 hi2 => by
      rw [show σ7 i = _ from congrFun hoh i]
      simp only [show ¬ (ohNext ≤ i ∧ i < ohNext + w) by omega, ↓reduceIte, hσ6_above i (by omega), hσ5 i, show i ≠ doSplit by unfold doSplit rsDoSplit; omega,
        hσ2 i, show ¬ (qReg ≤ i ∧ i < qReg + (w + 1)) by omega])
  exact ⟨hσ6_above, hnodeM_eq, hM7, hD7, hwc, hoh⟩

private theorem recSplitStepG_spec (Wb w T p step : Nat) (hw : 2 ≤ w) (hstep : step < 2 * w - 2)
    (hW : Out Wb (recSplitWitSize w) p (recSplitSize w T))
    (st : RecSplitState) (σ : Asg)
    (hst_sp : st.splits ≤ w - 1)
    (hst_zero : ∀ j, 2 * st.splits + 1 ≤ j → st.nodes j = 0)
    (hst_le : ∀ j, st.nodes j ≤ 2 ^ w)
    (hQle : val σ (rsWitQ Wb w step) (w + 1) ≤ 2 ^ w)
    (hinv : RsLoopInv Wb w T p st step σ) :
    let σ' := run (recSplitStepG Wb w T p step) σ
    (∀ i, ¬ (p ≤ i ∧ i < p + recSplitSize w T) → σ' i = σ i) ∧
    RsLoopInv Wb w T p (recSplitStepClamped w T step (rawWitsOf σ Wb w step) st) (step + 1) σ' := by
  intro σ'
  have hnb := rsNode_bound (w := w) (i := step) (by omega)
  have hohb := rsOhRow_bound hstep
  have hwb := rsWit_bound hstep
  have hcb := rsChildren_bound (by omega : 1 ≤ w)
  have hoh_step : step * w + w = (step + 1) * w := by rw [Nat.add_mul, Nat.one_mul]
  have hwa_lt : rsWitA Wb w step + (w + 1) ≤ rsWitQ Wb w step := by
    unfold rsWitA rsWitQ; simp only [Nat.add_mul, Nat.one_mul]; omega
  have hwq_lt : rsWitQ Wb w step + (w + 1) ≤ rsWitC Wb w step := by
    unfold rsWitQ rsWitC; simp only [Nat.add_mul, Nat.one_mul]; omega
  have hwc_le : rsWitC Wb w step + (w + 1) ≤ Wb + recSplitWitSize w := by
    unfold rsWitC; omega
  have hOffs : rsOhOff w + (2 * w - 1) * w = rsHistOff w ∧ rsHistOff w + (2 * w - 2) = rsAccOff w ∧
      rsAccOff w + (2 * w - 1) = rsDRegOff w ∧ rsDRegOff w + (w + 1) = rsQRegOff w ∧
      rsQRegOff w + (w + 1) = rsZBitOff w ∧ rsZBitOff w + 1 = rsFireOff w ∧
      rsFireOff w + 1 = rsFinalZeroOff w ∧ rsFinalZeroOff w + 1 = rsSubOff w ∧
      rsSubOff w + rsSubSize w T = recSplitSize w T :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hsub : findSplitDivisorSize w T ≤ rsSubSize w T ∧ divQuotSize w ≤ rsSubSize w T ∧
      w + 1 ≤ rsSubSize w T := by
    unfold rsSubSize; omega
  set nodeM := rsNodeReg p w step
  set dReg := p + rsDRegOff w
  set qReg := p + rsQRegOff w
  set zBit := p + rsZBitOff w
  set fireBit := p + rsFireOff w
  set doSplit := rsDoSplit p w step
  set ohCur := p + rsOhOff w + step * w
  set ohNext := p + rsOhOff w + (step + 1) * w
  set sub := p + rsSubOff w
  set witA := rsWitA Wb w step
  set witQ := rsWitQ Wb w step
  set witC := rsWitC Wb w step
  have hW_disj : ∀ R, Wb ≤ R → R + (w + 1) ≤ Wb + recSplitWitSize w →
      (R + (w + 1) ≤ p ∨ p + recSplitSize w T ≤ R) := by
    intro R h1 h2; rcases hW with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hA_disj := hW_disj witA (by unfold witA rsWitA; omega) (by omega)
  have hQ_disj := hW_disj witQ (by unfold witQ rsWitQ; omega) (by omega)
  have hC_disj := hW_disj witC (by unfold witC rsWitC; omega) (by omega)
  have hM_val : val σ nodeM (w + 1) = st.nodes step := hinv.1 step (by omega)
  set M := st.nodes step
  set w' := clampWit M (rawWitsOf σ Wb w step)
  set d := findSplitDivisor M w'.a w'.Q w'.c w T
  set q := if d = 0 then 0 else M / d
  obtain ⟨hσ1, hσ2, hσ5, hd_le, hD1⟩ :=
    rs_step_flag Wb w T p step hw hstep hW st σ hst_sp hst_zero hst_le hQle hinv
  set σ1 := run (findSplitDivisorG nodeM witA witQ witC dReg w T sub) σ
  set σ2 := run (divQuotCleanG nodeM dReg qReg w sub) σ1
  set doSplitGates := [AG.x zBit, AG.x (ohCur + (w - 1)), AG.ccx zBit (ohCur + (w - 1)) doSplit,
      AG.x (ohCur + (w - 1)), AG.x zBit]
  set σ5 := run (isZeroG dReg zBit (w + 1) sub)
    (run doSplitGates (run (isZeroG dReg zBit (w + 1) sub) σ2))
  have hσ1 : ∀ i, σ1 i = if dReg ≤ i ∧ i < dReg + (w + 1) then natBit d (i - dReg) else σ i := hσ1
  have hσ2 : ∀ i, σ2 i = if qReg ≤ i ∧ i < qReg + (w + 1) then natBit q (i - qReg) else σ1 i := hσ2
  have hσ5 : ∀ i, σ5 i = if i = doSplit then decide (d ≠ 0 ∧ st.splits < w - 1) else σ2 i := hσ5
  have hD1 : val σ1 dReg (w + 1) = d := hD1
  have hd_le : d ≤ 2 ^ w := hd_le
  obtain ⟨hσ6_above, hnodeM_eq, hM7, hD7, hwc, hoh⟩ :=
    rs_step_write Wb w T p step hw hstep hW st σ hst_sp hst_zero hst_le hQle hinv
      σ1 σ2 σ5 hσ1 hσ2 hσ5 hD1
  set σ6 := run (rsWriteChildrenG p dReg qReg doSplit ohCur fireBit w (w - 1)) σ5
  set σ7 := run (rsOhUpdateG doSplit ohCur ohNext w) σ6
  have hσ6_above : ∀ i, p + rsOhOff w ≤ i → σ6 i = σ5 i := hσ6_above
  have hM7 : val σ7 nodeM (w + 1) = M := hM7
  have hD7 : val σ7 dReg (w + 1) = d := hD7
  have hwc : σ6 = fun i =>
      if σ5 doSplit ∧ st.splits < w - 1 ∧
         p + (2 * st.splits + 1) * (w + 1) ≤ i ∧ i < p + (2 * st.splits + 2) * (w + 1) then
        σ5 i ^^ σ5 (dReg + (i - (p + (2 * st.splits + 1) * (w + 1))))
      else if σ5 doSplit ∧ st.splits < w - 1 ∧
         p + (2 * st.splits + 2) * (w + 1) ≤ i ∧ i < p + (2 * st.splits + 3) * (w + 1) then
        σ5 i ^^ σ5 (qReg + (i - (p + (2 * st.splits + 2) * (w + 1))))
      else σ5 i := hwc
  have hoh : σ7 = fun i =>
      if ohNext ≤ i ∧ i < ohNext + w then
        decide (i - ohNext = if σ6 doSplit then st.splits + 1 else st.splits)
      else σ6 i := hoh
  have hwc6 : σ6 = fun i =>
      if σ5 doSplit ∧ st.splits < w - 1 ∧
         p + (2 * st.splits + 1) * (w + 1) ≤ i ∧ i < p + (2 * st.splits + 2) * (w + 1) then
        σ5 i ^^ σ5 (dReg + (i - (p + (2 * st.splits + 1) * (w + 1))))
      else if σ5 doSplit ∧ st.splits < w - 1 ∧
         p + (2 * st.splits + 2) * (w + 1) ≤ i ∧ i < p + (2 * st.splits + 3) * (w + 1) then
        σ5 i ^^ σ5 (qReg + (i - (p + (2 * st.splits + 2) * (w + 1))))
      else σ5 i := hwc
  have hoh7 : σ7 = fun i =>
      if ohNext ≤ i ∧ i < ohNext + w then
        decide (i - ohNext = if σ6 doSplit then st.splits + 1 else st.splits)
      else σ6 i := hoh
  -- Step 8: uncompute qReg
  have hq2 := divQuotCleanG_spec nodeM dReg qReg w sub σ7
    (Or.inl (by unfold nodeM rsNodeReg; omega)) (Or.inl (by omega)) (Or.inl (by omega))
    (Or.inr (by unfold nodeM rsNodeReg; omega)) (Or.inr (by omega))
    (fun i hi1 hi2 => by
      rw [show σ7 i = _ from congrFun hoh7 i]
      simp only [show ¬ (ohNext ≤ i ∧ i < ohNext + w) by omega, ↓reduceIte, hσ6_above i (by omega), hσ5 i, show i ≠ doSplit by unfold doSplit rsDoSplit; omega,
        hσ2 i, show ¬ (qReg ≤ i ∧ i < qReg + (w + 1)) by omega,
        hσ1 i, show ¬ (dReg ≤ i ∧ i < dReg + (w + 1)) by omega, hinv.2.2.2.2 i (by omega) (by omega)])
    (by rw [hD7]; exact hd_le)
  set σ8 := run (divQuotCleanG nodeM dReg qReg w sub) σ7
  -- Step 9: uncompute dReg
  have hσ8_outW : ∀ i, ¬ (p ≤ i ∧ i < p + recSplitSize w T) → σ8 i = σ i := by
    intro i hi
    rw [show σ8 i = _ from congrFun hq2 i]
    simp only [show ¬ (qReg ≤ i ∧ i < qReg + (w + 1)) by omega, ↓reduceIte, show σ7 i = _ from congrFun hoh7 i, show ¬ (ohNext ≤ i ∧ i < ohNext + w) by omega]
    rw [show σ6 i = _ from congrFun hwc6 i]
    have hn1 : ¬ (σ5 doSplit = true ∧ st.splits < w - 1 ∧ p + (2 * st.splits + 1) * (w + 1) ≤ i ∧ i < p + (2 * st.splits + 2) * (w + 1)) := by
      rintro ⟨_, hlt, hlo, hhi⟩
      have : (2 * st.splits + 2) * (w + 1) ≤ rsOhOff w := by unfold rsOhOff; exact Nat.mul_le_mul_right (w + 1) (by omega)
      omega
    have hn2 : ¬ (σ5 doSplit = true ∧ st.splits < w - 1 ∧ p + (2 * st.splits + 2) * (w + 1) ≤ i ∧ i < p + (2 * st.splits + 3) * (w + 1)) := by
      rintro ⟨_, hlt, hlo, hhi⟩
      have : (2 * st.splits + 3) * (w + 1) ≤ rsOhOff w := by unfold rsOhOff; exact Nat.mul_le_mul_right (w + 1) (by omega)
      omega
    simp only [hn1, hn2, ↓reduceIte, hσ5 i, show i ≠ doSplit by unfold doSplit rsDoSplit; omega,
      hσ2 i, show ¬ (qReg ≤ i ∧ i < qReg + (w + 1)) by omega,
      hσ1 i, show ¬ (dReg ≤ i ∧ i < dReg + (w + 1)) by omega]
  have hM8 : val σ8 nodeM (w + 1) = M := by
    rw [← hM7]; exact val_congr (fun i hi1 hi2 => by
      rw [show σ8 i = _ from congrFun hq2 i]; simp [show ¬ (qReg ≤ i ∧ i < qReg + (w + 1)) by unfold nodeM rsNodeReg at hi2; omega])
  have hA8 : val σ8 witA (w + 1) = val σ witA (w + 1) :=
    val_congr (fun i hi1 hi2 => hσ8_outW i (by rcases hA_disj with h | h <;> omega))
  have hQ8 : val σ8 witQ (w + 1) = val σ witQ (w + 1) :=
    val_congr (fun i hi1 hi2 => hσ8_outW i (by rcases hQ_disj with h | h <;> omega))
  have hC8 : val σ8 witC (w + 1) = val σ witC (w + 1) :=
    val_congr (fun i hi1 hi2 => hσ8_outW i (by rcases hC_disj with h | h <;> omega))
  have hf2 := findSplitDivisorG_spec nodeM witA witQ witC dReg w T sub (by omega) σ8
    (Or.inl (by unfold nodeM rsNodeReg; omega))
    (hA_disj.imp (fun h => by omega) (fun h => by omega))
    (hQ_disj.imp (fun h => by omega) (fun h => by omega))
    (hC_disj.imp (fun h => by omega) (fun h => by omega))
    (Or.inl (by omega))
    (Or.inr (by unfold nodeM rsNodeReg; omega))
    (hA_disj.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))
    (hQ_disj.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))
    (hC_disj.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))
    (fun i hi1 hi2 => by
      rw [show σ8 i = _ from congrFun hq2 i]
      simp only [show ¬ (qReg ≤ i ∧ i < qReg + (w + 1)) by omega, ↓reduceIte, show σ7 i = _ from congrFun hoh7 i, show ¬ (ohNext ≤ i ∧ i < ohNext + w) by omega,
        hσ6_above i (by omega), hσ5 i, show i ≠ doSplit by unfold doSplit rsDoSplit; omega,
        hσ2 i, hσ1 i, show ¬ (dReg ≤ i ∧ i < dReg + (w + 1)) by omega, hinv.2.2.2.2 i (by omega) (by omega)])
    (by rw [hM8]; exact hst_le step) (by rw [hQ8]; exact hQle)
  have hσ'_eq : σ' = run (findSplitDivisorG nodeM witA witQ witC dReg w T sub) σ8 := by
    simp only [σ', recSplitStepG, run_append, σ8, σ7, σ6, σ5, σ2, σ1,
      nodeM, dReg, qReg, zBit, fireBit, doSplit, ohCur, ohNext, sub, witA, witQ, witC, doSplitGates]
  -- Assemble all 6 postconditions!
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Outside [p, p + recSplitSize w T)
    intro i hi
    rw [hσ'_eq]
    simp only [show run _ σ8 i = _ from congrFun hf2 i, show ¬ (dReg ≤ i ∧ i < dReg + (w + 1)) by omega, ↓reduceIte]; exact hσ8_outW i hi
  · -- Nodes updated to recSplitStepClamped
    intro j hj
    have hσ'_node : ∀ i, rsNodeReg p w j ≤ i → i < rsNodeReg p w j + (w + 1) → σ' i = σ6 i := by
      intro i hi1 hi2
      have hnbj := rsNode_bound (w := w) (i := j) hj
      rw [hσ'_eq]
      simp only [show run _ σ8 i = _ from congrFun hf2 i,
          show ¬ (dReg ≤ i ∧ i < dReg + (w + 1)) by unfold rsNodeReg at hi2; omega, ↓reduceIte, show σ8 i = _ from congrFun hq2 i,
        show ¬ (qReg ≤ i ∧ i < qReg + (w + 1)) by unfold rsNodeReg at hi2; omega,
        show σ7 i = _ from congrFun hoh7 i,
        show ¬ (ohNext ≤ i ∧ i < ohNext + w) by unfold rsNodeReg at hi2; omega]
    rw [val_congr hσ'_node]
    have hds5 : σ5 doSplit = decide (d ≠ 0 ∧ st.splits < w - 1) := by rw [hσ5 doSplit]; simp
    simp only [recSplitStepClamped, recSplitStep]
    change val σ6 (rsNodeReg p w j) (w + 1) =
      (if d ≠ 0 ∧ st.splits < w - 1 then
        ⟨fun i => if i = 2 * st.splits + 1 then d else if i = 2 * st.splits + 2 then M / d else st.nodes i, st.splits + 1⟩
       else st).nodes j
    by_cases hcond : d ≠ 0 ∧ st.splits < w - 1
    · rw [ite_eq_left_iff.mpr (fun hn => absurd hcond hn)]
      dsimp only
      have hds_t : σ5 doSplit = true := by rw [hds5, decide_eq_true_eq]; exact hcond
      by_cases hj1 : j = 2 * st.splits + 1
      · subst hj1
        have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
        have hlt : d < 2 ^ (w + 1) := by
          have := hd_le
          rw [Nat.pow_succ]; omega
        rw [val_natBit (w + 1) (rsNodeReg p w (2 * st.splits + 1)) d σ6 (fun k hk => by
          rw [show σ6 _ = _ from congrFun hwc6 _]
          have hlo : p + (2 * st.splits + 1) * (w + 1) ≤ rsNodeReg p w (2 * st.splits + 1) + k := by unfold rsNodeReg; omega
          have hhi : rsNodeReg p w (2 * st.splits + 1) + k < p + (2 * st.splits + 2) * (w + 1) := by
            unfold rsNodeReg; simp only [Nat.add_mul, Nat.one_mul]; omega
          simp only [hds_t, hcond.2, hlo, hhi, and_self, ↓reduceIte]
          have h5_old : σ5 (rsNodeReg p w (2 * st.splits + 1) + k) = false := by
            have hnbj := rsNode_bound (w := w) (i := 2 * st.splits + 1) hj
            rw [hσ5 _]
            simp only [show rsNodeReg p w (2 * st.splits + 1) + k ≠ doSplit by unfold rsNodeReg doSplit rsDoSplit; omega, ↓reduceIte, hσ2 _, show ¬ (qReg ≤ rsNodeReg p w (2 * st.splits + 1) + k ∧ rsNodeReg p w (2 * st.splits + 1) + k < qReg + (w + 1)) by unfold rsNodeReg; omega,
              hσ1 _, show ¬ (dReg ≤ rsNodeReg p w (2 * st.splits + 1) + k ∧ rsNodeReg p w (2 * st.splits + 1) + k < dReg + (w + 1)) by unfold rsNodeReg; omega]
            have hbit := val_bit_rs σ (rsNodeReg p w (2 * st.splits + 1)) (w + 1) k hk
            rw [hinv.1 (2 * st.splits + 1) hj, hst_zero (2 * st.splits + 1) (Nat.le_refl _)] at hbit
            simpa [natBit] using hbit.symm
          have h5_d : σ5 (dReg + (rsNodeReg p w (2 * st.splits + 1) + k - (p + (2 * st.splits + 1) * (w + 1)))) = natBit d k := by
            have hsub0 : rsNodeReg p w (2 * st.splits + 1) + k - (p + (2 * st.splits + 1) * (w + 1)) = k := by unfold rsNodeReg; omega
            rw [hsub0, hσ5 _]
            simp only [show dReg + k ≠ doSplit by unfold doSplit rsDoSplit; omega, ↓reduceIte,
              hσ2 _, show ¬ (qReg ≤ dReg + k ∧ dReg + k < qReg + (w + 1)) by omega,
              hσ1 _, show dReg ≤ dReg + k ∧ dReg + k < dReg + (w + 1) by omega, and_self, Nat.add_sub_cancel_left]
          rw [h5_old, h5_d, Bool.false_xor]), Nat.mod_eq_of_lt hlt]; simp
      · by_cases hj2 : j = 2 * st.splits + 2
        · subst hj2
          have hne1 : 2 * st.splits + 2 ≠ 2 * st.splits + 1 := by omega
          simp only [hne1, ↓reduceIte]
          have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
          have hq_eq : q = M / d := by simp [q, hcond.1]
          have hq_le : M / d ≤ 2 ^ w := Nat.le_trans (Nat.div_le_self M d) (hst_le step)
          have hlt : M / d < 2 ^ (w + 1) := by rw [Nat.pow_succ]; omega
          rw [val_natBit (w + 1) (rsNodeReg p w (2 * st.splits + 2)) (M / d) σ6 (fun k hk => by
            rw [show σ6 _ = _ from congrFun hwc6 _]
            have hnot1 : ¬ (p + (2 * st.splits + 1) * (w + 1) ≤ rsNodeReg p w (2 * st.splits + 2) + k ∧
                rsNodeReg p w (2 * st.splits + 2) + k < p + (2 * st.splits + 2) * (w + 1)) := by
              unfold rsNodeReg; omega
            have hlo : p + (2 * st.splits + 2) * (w + 1) ≤ rsNodeReg p w (2 * st.splits + 2) + k := by unfold rsNodeReg; omega
            have hhi : rsNodeReg p w (2 * st.splits + 2) + k < p + (2 * st.splits + 3) * (w + 1) := by
              unfold rsNodeReg; simp only [Nat.add_mul]; omega
            simp only [hds_t, hcond.2, hnot1, hlo, hhi, and_self, and_false, ↓reduceIte]
            have h5_old : σ5 (rsNodeReg p w (2 * st.splits + 2) + k) = false := by
              have hnbj := rsNode_bound (w := w) (i := 2 * st.splits + 2) hj
              rw [hσ5 _]
              simp only [show rsNodeReg p w (2 * st.splits + 2) + k ≠ doSplit by unfold rsNodeReg doSplit rsDoSplit; omega, ↓reduceIte, hσ2 _, show ¬ (qReg ≤ rsNodeReg p w (2 * st.splits + 2) + k ∧ rsNodeReg p w (2 * st.splits + 2) + k < qReg + (w + 1)) by unfold rsNodeReg; omega,
                hσ1 _, show ¬ (dReg ≤ rsNodeReg p w (2 * st.splits + 2) + k ∧ rsNodeReg p w (2 * st.splits + 2) + k < dReg + (w + 1)) by unfold rsNodeReg; omega]
              have hbit := val_bit_rs σ (rsNodeReg p w (2 * st.splits + 2)) (w + 1) k hk
              rw [hinv.1 (2 * st.splits + 2) hj, hst_zero (2 * st.splits + 2) (by omega)] at hbit
              simpa [natBit] using hbit.symm
            have h5_q : σ5 (qReg + (rsNodeReg p w (2 * st.splits + 2) + k - (p + (2 * st.splits + 2) * (w + 1)))) = natBit (M / d) k := by
              have hsub0 : rsNodeReg p w (2 * st.splits + 2) + k - (p + (2 * st.splits + 2) * (w + 1)) = k := by unfold rsNodeReg; omega
              rw [hsub0, hσ5 _]
              simp only [show qReg + k ≠ doSplit by unfold doSplit rsDoSplit; omega, ↓reduceIte,
                hσ2 _, show qReg ≤ qReg + k ∧ qReg + k < qReg + (w + 1) by omega, and_self, Nat.add_sub_cancel_left, hq_eq]
            rw [h5_old, h5_q, Bool.false_xor]), Nat.mod_eq_of_lt hlt]
        · simp only [hj1, hj2, ↓reduceIte]
          rw [← hinv.1 j hj]
          apply val_congr; intro i hi1 hi2
          have hnbj := rsNode_bound (w := w) (i := j) hj
          rw [show σ6 i = _ from congrFun hwc6 i]
          have hn1 : ¬ (p + (2 * st.splits + 1) * (w + 1) ≤ i ∧ i < p + (2 * st.splits + 2) * (w + 1)) := by
            unfold rsNodeReg at hi1 hi2
            by_cases hlt : j < 2 * st.splits + 1
            · have : (j + 1) * (w + 1) ≤ (2 * st.splits + 1) * (w + 1) := Nat.mul_le_mul_right (w + 1) (by omega)
              have hj1' : j * (w + 1) + (w + 1) = (j + 1) * (w + 1) := by rw [Nat.add_mul, Nat.one_mul]
              omega
            · have : (2 * st.splits + 2) * (w + 1) ≤ j * (w + 1) := Nat.mul_le_mul_right (w + 1) (by omega)
              omega
          have hn2 : ¬ (p + (2 * st.splits + 2) * (w + 1) ≤ i ∧ i < p + (2 * st.splits + 3) * (w + 1)) := by
            unfold rsNodeReg at hi1 hi2
            by_cases hlt : j < 2 * st.splits + 2
            · have : (j + 1) * (w + 1) ≤ (2 * st.splits + 2) * (w + 1) := Nat.mul_le_mul_right (w + 1) (by omega)
              have hj1' : j * (w + 1) + (w + 1) = (j + 1) * (w + 1) := by rw [Nat.add_mul, Nat.one_mul]
              omega
            · have : (2 * st.splits + 3) * (w + 1) ≤ j * (w + 1) := Nat.mul_le_mul_right (w + 1) (by omega)
              omega
          simp only [hn1, hn2, and_false, ↓reduceIte, hσ5 i,
            show i ≠ doSplit by unfold rsNodeReg at hi2; unfold doSplit rsDoSplit; omega,
            hσ2 i, show ¬ (qReg ≤ i ∧ i < qReg + (w + 1)) by unfold rsNodeReg at hi2; omega,
            hσ1 i, show ¬ (dReg ≤ i ∧ i < dReg + (w + 1)) by unfold rsNodeReg at hi2; omega]
    · simp only [hcond, ↓reduceIte]
      have hds_f : σ5 doSplit = false := by rw [hds5, decide_eq_false_iff_not]; exact hcond
      rw [← hinv.1 j hj]
      apply val_congr; intro i hi1 hi2
      have hnbj := rsNode_bound (w := w) (i := j) hj
      rw [show σ6 i = _ from congrFun hwc6 i]
      simp only [hds_f, Bool.false_eq_true, false_and, ↓reduceIte, hσ5 i,
        show i ≠ doSplit by unfold rsNodeReg at hi2; unfold doSplit rsDoSplit; omega,
        hσ2 i, show ¬ (qReg ≤ i ∧ i < qReg + (w + 1)) by unfold rsNodeReg at hi2; omega,
        hσ1 i, show ¬ (dReg ≤ i ∧ i < dReg + (w + 1)) by unfold rsNodeReg at hi2; omega]
  · -- One-hot row at step + 1
    intro s hs
    rw [hσ'_eq]
    simp only [show run _ σ8 _ = _ from congrFun hf2 _,
        show ¬ (dReg ≤ rsOhReg p w (step + 1) s ∧ rsOhReg p w (step + 1) s < dReg + (w + 1)) by unfold rsOhReg; omega, ↓reduceIte, show σ8 _ = _ from congrFun hq2 _,
      show ¬ (qReg ≤ rsOhReg p w (step + 1) s ∧ rsOhReg p w (step + 1) s < qReg + (w + 1)) by unfold rsOhReg; omega,
      show σ7 _ = _ from congrFun hoh7 _]
    have hmem : ohNext ≤ rsOhReg p w (step + 1) s ∧ rsOhReg p w (step + 1) s < ohNext + w := by
      unfold ohNext rsOhReg; omega
    have hsub0 : rsOhReg p w (step + 1) s - ohNext = s := by unfold ohNext rsOhReg; omega
    have hds6 : σ6 doSplit = decide (d ≠ 0 ∧ st.splits < w - 1) := by
      rw [hσ6_above doSplit (by unfold doSplit rsDoSplit; omega), hσ5 doSplit]; simp
    simp only [hmem, and_self, ↓reduceIte, hsub0, hds6]
    simp only [recSplitStepClamped, recSplitStep]
    by_cases hcond : d ≠ 0 ∧ st.splits < w - 1
    · change decide (s = if decide (d ≠ 0 ∧ st.splits < w - 1) = true then st.splits + 1 else st.splits) =
        decide (s = (if d ≠ 0 ∧ st.splits < w - 1 then _ else st).splits)
      simp [hcond]
    · change decide (s = if decide (d ≠ 0 ∧ st.splits < w - 1) = true then st.splits + 1 else st.splits) =
        decide (s = (if d ≠ 0 ∧ st.splits < w - 1 then _ else st).splits)
      simp [hcond]
  · -- Future one-hot rows remain false
    intro step' hgt hlt s hs
    have hmul : (step + 1) * w + w ≤ step' * w := by
      have heq : (step + 1) * w + w = (step + 2) * w := by
        calc (step + 1) * w + w = (step + 1) * w + 1 * w := by rw [Nat.one_mul]
          _ = (step + 2) * w := (Nat.add_mul (step + 1) 1 w).symm
      rw [heq]; exact Nat.mul_le_mul_right w (by omega)
    have hhi : step' * w + s < (2 * w - 1) * w := by
      have : (step' + 1) * w ≤ (2 * w - 1) * w := Nat.mul_le_mul_right w (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    set idx := rsOhReg p w step' s
    rw [hσ'_eq, show run _ σ8 idx = _ from congrFun hf2 idx]
    simp only [show ¬ (dReg ≤ idx ∧ idx < dReg + (w + 1)) by unfold idx rsOhReg; omega, ↓reduceIte,
      show σ8 idx = _ from congrFun hq2 idx,
      show ¬ (qReg ≤ idx ∧ idx < qReg + (w + 1)) by unfold idx rsOhReg; omega,
      show σ7 idx = _ from congrFun hoh7 idx,
      show ¬ (ohNext ≤ idx ∧ idx < ohNext + w) by unfold idx ohNext rsOhReg; omega,
      hσ6_above idx (by unfold idx rsOhReg; omega), hσ5 idx,
      show idx ≠ doSplit by unfold idx rsOhReg doSplit rsDoSplit; omega,
      hσ2 idx, hσ1 idx]
    exact hinv.2.2.1 step' (by omega) hlt s hs
  · -- Future doSplit bits remain false
    intro step' hge hlt
    set idx := rsDoSplit p w step'
    rw [hσ'_eq, show run _ σ8 idx = _ from congrFun hf2 idx]
    simp only [show ¬ (dReg ≤ idx ∧ idx < dReg + (w + 1)) by unfold idx rsDoSplit; omega, ↓reduceIte,
      show σ8 idx = _ from congrFun hq2 idx,
      show ¬ (qReg ≤ idx ∧ idx < qReg + (w + 1)) by unfold idx rsDoSplit; omega,
      show σ7 idx = _ from congrFun hoh7 idx,
      show ¬ (ohNext ≤ idx ∧ idx < ohNext + w) by unfold idx ohNext rsDoSplit; omega,
      hσ6_above idx (by unfold idx rsDoSplit; omega), hσ5 idx,
      show idx ≠ doSplit by unfold idx doSplit rsDoSplit; omega,
      hσ2 idx, hσ1 idx]
    exact hinv.2.2.2.1 step' (by omega) hlt
  · -- Clean region [p + rsAccOff w, p + recSplitSize w T) restored to false
    intro i hi1 hi2
    rw [hσ'_eq, show run _ σ8 i = _ from congrFun hf2 i]
    by_cases hiD : dReg ≤ i ∧ i < dReg + (w + 1)
    · simp only [hiD, and_self, ↓reduceIte, show σ8 i = _ from congrFun hq2 i,
        show ¬ (qReg ≤ i ∧ i < qReg + (w + 1)) by omega,
        show σ7 i = _ from congrFun hoh7 i, show ¬ (ohNext ≤ i ∧ i < ohNext + w) by omega,
        hσ6_above i (by omega), hσ5 i, show i ≠ doSplit by unfold doSplit rsDoSplit; omega,
        hσ2 i, hσ1 i, hM8, hA8, hQ8, hC8]
      exact Bool.xor_self _
    · simp only [hiD, ↓reduceIte, show σ8 i = _ from congrFun hq2 i]
      by_cases hiQ : qReg ≤ i ∧ i < qReg + (w + 1)
      · simp only [hiQ, and_self, ↓reduceIte, show σ7 i = _ from congrFun hoh7 i,
          show ¬ (ohNext ≤ i ∧ i < ohNext + w) by omega,
          hσ6_above i (by omega), hσ5 i, show i ≠ doSplit by unfold doSplit rsDoSplit; omega,
          hσ2 i, hM7, hD7]
        exact Bool.xor_self _
      · simp only [hiQ, ↓reduceIte, show σ7 i = _ from congrFun hoh7 i,
          show ¬ (ohNext ≤ i ∧ i < ohNext + w) by omega,
          hσ6_above i (by omega), hσ5 i, show i ≠ doSplit by unfold doSplit rsDoSplit; omega,
          hσ2 i, hσ1 i, hiD]
        exact hinv.2.2.2.2 i hi1 hi2

private theorem recSplitLoopG_spec (N Wb w T p : Nat) (hw : 2 ≤ w) (hNw : N ≤ 2 ^ w)
    (hW : Out Wb (recSplitWitSize w) p (recSplitSize w T))
    (σ : Asg)
    (hQle : ∀ s, s < 2 * w - 2 → val σ (rsWitQ Wb w s) (w + 1) ≤ 2 ^ w)
    (hinit : RsLoopInv Wb w T p (recSplitInit N) 0 σ) :
    ∀ steps, steps ≤ 2 * w - 2 →
      let σ' := run (recSplitLoopG Wb w T p steps) σ
      (∀ i, ¬ (p ≤ i ∧ i < p + recSplitSize w T) → σ' i = σ i) ∧
      RsLoopInv Wb w T p (recSplitRunClamped N w T (rawWitsOf σ Wb w) steps) steps σ' := by
  intro steps
  induction steps with
  | zero => intro _; exact ⟨fun _ _ => rfl, hinit⟩
  | succ k ih =>
    intro hk
    simp only [recSplitLoopG, run_append]
    have hprev := ih (by omega)
    set σk := run (recSplitLoopG Wb w T p k) σ
    have hbas := recSplitRunClamped_basic N w T (by omega) hNw (rawWitsOf σ Wb w) k
    have hwb := rsWit_bound (w := w) (s := k) (by omega)
    have hW_disj : ∀ R, Wb ≤ R → R + (w + 1) ≤ Wb + recSplitWitSize w →
        ∀ i, R ≤ i → i < R + (w + 1) → σk i = σ i := by
      intro R h1 h2 i hi1 hi2
      exact hprev.1 i (by rcases hW with h | h <;> omega)
    have hwa_lt : rsWitA Wb w k + (w + 1) ≤ rsWitQ Wb w k := by
      unfold rsWitA rsWitQ; simp only [Nat.add_mul, Nat.one_mul]; omega
    have hwq_lt : rsWitQ Wb w k + (w + 1) ≤ rsWitC Wb w k := by
      unfold rsWitQ rsWitC; simp only [Nat.add_mul, Nat.one_mul]; omega
    have hwc_le : rsWitC Wb w k + (w + 1) ≤ Wb + recSplitWitSize w := by
      unfold rsWitC; omega
    have hA_eq : val σk (rsWitA Wb w k) (w + 1) = val σ (rsWitA Wb w k) (w + 1) :=
      val_congr (hW_disj _ (by unfold rsWitA; omega) (by omega))
    have hQ_eq : val σk (rsWitQ Wb w k) (w + 1) = val σ (rsWitQ Wb w k) (w + 1) :=
      val_congr (hW_disj _ (by unfold rsWitQ; omega) (by omega))
    have hC_eq : val σk (rsWitC Wb w k) (w + 1) = val σ (rsWitC Wb w k) (w + 1) :=
      val_congr (hW_disj _ (by unfold rsWitC; omega) (by omega))
    have hstep := recSplitStepG_spec Wb w T p k hw (by omega) hW
      (recSplitRunClamped N w T (rawWitsOf σ Wb w) k) σk
      hbas.1 hbas.2.1 hbas.2.2 (by rw [hQ_eq]; exact hQle k (by omega)) hprev.2
    have hwit_eq : rawWitsOf σk Wb w k = rawWitsOf σ Wb w k := by
      unfold rawWitsOf; rw [hA_eq, hQ_eq, hC_eq]
    rw [hwit_eq] at hstep
    exact ⟨fun i hi => by rw [hstep.1 i hi, hprev.1 i hi], hstep.2⟩

private theorem rsCheckLoopG_spec (Nb Kb w T p : Nat) (hw : 2 ≤ w)
    (hN : Out Nb (w + 1) p (recSplitSize w T))
    (hK : Out Kb (w + 1) p (recSplitSize w T))
    (σ : Asg)
    (hnodes : ∀ i, i < 2 * w - 1 → val σ (rsNodeReg p w i) (w + 1) ≤ 2 ^ w)
    (hz : ∀ i, p + rsAccOff w ≤ i → i < p + recSplitSize w T → σ i = false) :
    ∀ m, m ≤ 2 * w - 1 →
      run (rsCheckLoopG Nb Kb w p m) σ = fun j =>
        if p + rsAccOff w ≤ j ∧ j < p + rsAccOff w + m then
          decide (isDivWitness (val σ Nb (w + 1)) (val σ Kb (w + 1))
            (val σ (rsNodeReg p w (j - (p + rsAccOff w))) (w + 1)))
        else σ j := by
  intro m
  induction m with
  | zero =>
    intro _; funext j; simp only [rsCheckLoopG, run, List.foldl_nil, Nat.add_zero]
    have hnot : ¬ (p + rsAccOff w ≤ j ∧ j < p + rsAccOff w) := by omega
    simp only [hnot, ↓reduceIte]
  | succ i ih =>
    intro hi
    simp only [rsCheckLoopG, run_append]
    have hih := ih (by omega)
    set σ1 := run (rsCheckLoopG Nb Kb w p i) σ
    have hnb := rsNode_bound (w := w) (i := i) (by omega)
    have hOffs : rsOhOff w ≤ rsAccOff w ∧ rsAccOff w + (2 * w - 1) ≤ rsSubOff w ∧
        rsSubOff w + divCheckSize w ≤ recSplitSize w T := by
      refine ⟨?_, ?_, ?_⟩ <;> (simp only [rsHistOff, rsAccOff, rsDRegOff, rsQRegOff, rsZBitOff, rsFireOff, rsFinalZeroOff, rsSubOff, recSplitSize, rsSubSize]; omega)
    have hN1 : val σ1 Nb (w + 1) = val σ Nb (w + 1) := val_congr (fun j hj1 hj2 => by
      rw [show σ1 j = _ from congrFun hih j]; simp [show ¬ (p + rsAccOff w ≤ j ∧ j < p + rsAccOff w + i) by rcases hN with h | h <;> omega])
    have hK1 : val σ1 Kb (w + 1) = val σ Kb (w + 1) := val_congr (fun j hj1 hj2 => by
      rw [show σ1 j = _ from congrFun hih j]; simp [show ¬ (p + rsAccOff w ≤ j ∧ j < p + rsAccOff w + i) by rcases hK with h | h <;> omega])
    have hG1 : val σ1 (rsNodeReg p w i) (w + 1) = val σ (rsNodeReg p w i) (w + 1) := val_congr (fun j hj1 hj2 => by
      rw [show σ1 j = _ from congrFun hih j]; simp [show ¬ (p + rsAccOff w ≤ j ∧ j < p + rsAccOff w + i) by unfold rsNodeReg at hj2; omega])
    have hdc := divCheckG_spec Nb Kb (rsNodeReg p w i) (p + rsAccOff w + i) w (p + rsSubOff w) (by omega)
      (hN.imp (fun h => by omega) (fun h => by omega))
      (hK.imp (fun h => by omega) (fun h => by omega))
      (Or.inl (by unfold rsNodeReg; omega))
      (Or.inl (by omega))
      (hN.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))
      (hK.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))
      (Or.inr (by unfold rsNodeReg; omega))
      σ1 (fun j hj1 hj2 => by
        rw [show σ1 j = _ from congrFun hih j]
        simp [show ¬ (p + rsAccOff w ≤ j ∧ j < p + rsAccOff w + i) by omega, hz j (by omega) (by omega)])
      (by rw [hG1]; exact hnodes i (by omega))
    funext j
    rw [show run (divCheckG _ _ _ _ _ _) σ1 j = _ from congrFun hdc j, hN1, hK1, hG1]
    by_cases heq : j = p + rsAccOff w + i
    · subst j
      rw [show σ1 (p + rsAccOff w + i) = _ from congrFun hih (p + rsAccOff w + i)]
      simp [show p + rsAccOff w + i < p + rsAccOff w + (i + 1) by omega,
        hz (p + rsAccOff w + i) (by omega) (by omega), isDivWitness]
    · simp only [heq, ↓reduceIte, show σ1 j = _ from congrFun hih j]
      by_cases hmem : p + rsAccOff w ≤ j ∧ j < p + rsAccOff w + i
      · have hmem' : p + rsAccOff w ≤ j ∧ j < p + rsAccOff w + (i + 1) := by omega
        simp [hmem, hmem']
      · have hmem' : ¬ (p + rsAccOff w ≤ j ∧ j < p + rsAccOff w + (i + 1)) := by omega
        simp [hmem, hmem']

/-- **PROVED (Functional spec of `recSplitG`).**
    Clean-ancilla Bennett recursive-splitting circuit: XORs
    `decide (recSplitAcceptClamped N k w T (rawWitsOf σ Wb w))` into `out`,
    leaves all inputs (`Nb`, `Kb`, `Wb`) unchanged, and restores all `recSplitSize w T`
    scratch wires to `false`. -/
theorem recSplitG_spec (Nb Kb Wb out w T p : Nat) (hw : 2 ≤ w) (σ : Asg)
    (hN : Out Nb (w + 1) p (recSplitSize w T))
    (hK : Out Kb (w + 1) p (recSplitSize w T))
    (hW : Out Wb (recSplitWitSize w) p (recSplitSize w T))
    (hout : out < p ∨ p + recSplitSize w T ≤ out)
    (houtN : out < Nb ∨ Nb + (w + 1) ≤ out)
    (houtK : out < Kb ∨ Kb + (w + 1) ≤ out)
    (houtW : out < Wb ∨ Wb + recSplitWitSize w ≤ out)
    (hz : ∀ i, p ≤ i → i < p + recSplitSize w T → σ i = false)
    (hNw : val σ Nb (w + 1) ≤ 2 ^ w)
    (hQle : ∀ s, s < 2 * w - 2 → val σ (rsWitQ Wb w s) (w + 1) ≤ 2 ^ w) :
    let N := val σ Nb (w + 1)
    let k := val σ Kb (w + 1)
    let wits := rawWitsOf σ Wb w
    run (recSplitG Nb Kb Wb out w T p) σ = fun i =>
      if i = out then σ out ^^ decide (recSplitAcceptClamped N k w T wits) else σ i := by
  intro N k wits
  set fwd := recSplitFwdG Nb Kb Wb w T p
  set fz := p + rsFinalZeroOff w
  set mid := [AG.x fz, AG.cx fz out, AG.x fz]
  have hvf := recSplitFwdG_valid Nb Kb Wb w T p hw hN hK hW
  have htf : Touch (fun i => ¬ (i = out)) fwd :=
    touch_mono (fun i hi => by
      rcases hi with h | h | h | h
      · rcases hout with ho | ho <;> omega
      · rcases houtN with ho | ho <;> omega
      · rcases houtK with ho | ho <;> omega
      · rcases houtW with ho | ho <;> omega)
      (recSplitFwdG_touch Nb Kb Wb w T p hw)
  have hfz_ne_out : fz ≠ out := by
    have : rsFinalZeroOff w < recSplitSize w T := by simp only [rsFinalZeroOff, rsSubOff, recSplitSize]; omega
    rcases hout with ho | ho <;> omega
  have hmid_at : ∀ (τ : Asg) (i : Nat), run mid τ i =
      if i = out then τ out ^^ !τ fz else τ i := by
    intro τ i
    simp only [mid, run, AG.step, List.foldl_cons, List.foldl_nil]
    by_cases hi : i = out
    · subst i; simp [hfz_ne_out.symm]
    · by_cases hfz' : i = fz
      · subst i; simp [hfz_ne_out]
      · simp [hi, hfz']
  have hben := run_bennett_disjoint (σ := σ) (W := fun i => i = out) fwd mid hvf htf
    (fun i hi => by rw [hmid_at]; simp [hi])
  -- Compute (run fwd σ) fz = !decide (recSplitAcceptClamped N k w T wits)
  have hfwd_fz : run fwd σ fz = !decide (recSplitAcceptClamped N k w T wits) := by
    have hOffs : w + 1 ≤ rsOhOff w ∧ rsOhOff w + (2 * w - 1) * w = rsHistOff w ∧ rsHistOff w + (2 * w - 2) = rsAccOff w ∧
        rsAccOff w + (2 * w - 1) ≤ rsFinalZeroOff w ∧ rsFinalZeroOff w + 1 = rsSubOff w ∧
        rsSubOff w + (2 * w - 1) ≤ recSplitSize w T := by
      have h1 : 1 * (w + 1) ≤ (2 * w - 1) * (w + 1) := Nat.mul_le_mul_right (w + 1) (by omega)
      refine ⟨?_, rfl, rfl, ?_, rfl, ?_⟩ <;> (simp only [rsOhOff, rsHistOff, rsAccOff, rsDRegOff, rsQRegOff, rsZBitOff, rsFireOff, rsFinalZeroOff, rsSubOff, recSplitSize, rsSubSize]; omega)
    -- Step 1: copyG Nb (rsNodeReg p w 0) (w + 1)
    have hcp_disj : Nb + (w + 1) ≤ rsNodeReg p w 0 ∨ rsNodeReg p w 0 + (w + 1) ≤ Nb := by
      unfold rsNodeReg; simp only [Nat.zero_mul, Nat.add_zero]
      rcases hN with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    set σ1 := run (copyG Nb (rsNodeReg p w 0) (w + 1)) σ
    have hσ1 : ∀ i, σ1 i = if p ≤ i ∧ i < p + (w + 1) then σ (Nb + (i - p)) else σ i := by
      intro i
      rw [show σ1 i = _ from copyG_spec Nb (rsNodeReg p w 0) (w + 1) hcp_disj σ i]
      simp only [rsNodeReg, Nat.zero_mul, Nat.add_zero]
      by_cases hi : p ≤ i ∧ i < p + (w + 1)
      · simp [hi, hz i hi.1 (by omega)]
      · simp [hi]
    -- Step 2: [AG.x (rsOhReg p w 0 0)]
    set σ2 := run [AG.x (rsOhReg p w 0 0)] σ1
    have hσ2 : ∀ i, σ2 i = if i = p + rsOhOff w then true else σ1 i := by
      intro i; simp only [σ2, run, AG.step, List.foldl_cons, List.foldl_nil, rsOhReg, Nat.zero_mul, Nat.add_zero]
      by_cases hi : i = p + rsOhOff w
      · subst i
        have hpos : 1 ≤ (2 * w - 1) * w := Nat.mul_pos (by omega) (by omega)
        simp [hσ1 (p + rsOhOff w), show ¬ (rsOhOff w < w + 1) by omega,
          hz (p + rsOhOff w) (by omega) (by omega)]
      · simp [hi]
    have hσ2_out : ∀ i, ¬ (p ≤ i ∧ i < p + recSplitSize w T) → σ2 i = σ i := by
      intro i hi
      rw [hσ2 i]
      simp only [show i ≠ p + rsOhOff w by omega, ↓reduceIte, hσ1 i, show ¬ (p ≤ i ∧ i < p + (w + 1)) by omega]
    have hinit : RsLoopInv Wb w T p (recSplitInit N) 0 σ2 := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro i hi
        cases i with
        | zero =>
          simp only [recSplitInit, ↓reduceIte]
          rw [show N = val σ Nb (w + 1) from rfl]
          have hval : val σ2 (rsNodeReg p w 0) (w + 1) = val σ Nb (w + 1) := by
            apply val_of_bits; intro k hk
            rw [hσ2 _]
            simp only [rsNodeReg, Nat.zero_mul, Nat.add_zero,
              show p + k ≠ p + rsOhOff w by omega, ↓reduceIte, hσ1 _,
              show p ≤ p + k ∧ p + k < p + (w + 1) by omega, and_self, Nat.add_sub_cancel_left]
          exact hval
        | succ i' =>
          simp only [recSplitInit, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
          apply val_zero; intro j hj1 hj2
          have hnb := rsNode_bound (w := w) (i := i' + 1) hi
          have hge : p + (w + 1) ≤ j := by
            unfold rsNodeReg at hj1
            have : 1 * (w + 1) ≤ (i' + 1) * (w + 1) := Nat.mul_le_mul_right (w + 1) (by omega)
            omega
          rw [hσ2 j]
          simp only [show j ≠ p + rsOhOff w by unfold rsNodeReg at hj2; omega, ↓reduceIte, hσ1 j, show ¬ (p ≤ j ∧ j < p + (w + 1)) by omega]
          exact hz j (by omega) (by unfold rsNodeReg at hj2; omega)
      · intro s hs
        rw [hσ2 _, rsOhReg, Nat.zero_mul, Nat.add_zero]
        cases s with
        | zero => simp [recSplitInit]
        | succ s' =>
          have hlt_oh : s' + 1 < (2 * w - 1) * w := Nat.lt_of_lt_of_le hs (Nat.le_mul_of_pos_left w (by omega))
          simp [recSplitInit, hσ1 _,
            show ¬ (p ≤ p + rsOhOff w + (s' + 1) ∧ p + rsOhOff w + (s' + 1) < p + (w + 1)) by omega,
            hz (p + rsOhOff w + (s' + 1)) (by omega) (by omega)]
      · intro step' hgt hlt s hs
        have hpos : 0 < step' * w + s := by
          have : 1 * w ≤ step' * w := Nat.mul_le_mul_right w (by omega); omega
        have hhi : step' * w + s < (2 * w - 1) * w := by
          have : (step' + 1) * w ≤ (2 * w - 1) * w := Nat.mul_le_mul_right w (by omega)
          rw [Nat.add_mul, Nat.one_mul] at this; omega
        rw [hσ2 _]
        simp only [show rsOhReg p w step' s ≠ p + rsOhOff w by unfold rsOhReg; omega, ↓reduceIte, hσ1 _, show ¬ (p ≤ rsOhReg p w step' s ∧ rsOhReg p w step' s < p + (w + 1)) by unfold rsOhReg; omega]
        exact hz _ (by unfold rsOhReg; omega) (by unfold rsOhReg; unfold rsHistOff at hOffs; omega)
      · intro step' _ hlt
        have hpos : 1 ≤ (2 * w - 1) * w := Nat.mul_pos (by omega) (by omega)
        rw [hσ2 (rsDoSplit p w step')]
        simp only [show rsDoSplit p w step' ≠ p + rsOhOff w by unfold rsDoSplit; omega, ↓reduceIte,
          hσ1 (rsDoSplit p w step'), show ¬ (p ≤ rsDoSplit p w step' ∧ rsDoSplit p w step' < p + (w + 1)) by unfold rsDoSplit; omega]
        exact hz (rsDoSplit p w step') (by unfold rsDoSplit; omega) (by unfold rsDoSplit; omega)
      · intro i hi1 hi2
        have hpos : 1 ≤ (2 * w - 1) * w := Nat.mul_pos (by omega) (by omega)
        rw [hσ2 i]
        simp only [show i ≠ p + rsOhOff w by omega, ↓reduceIte, hσ1 i, show ¬ (p ≤ i ∧ i < p + (w + 1)) by omega]
        exact hz i (by omega) hi2
    have hQ2 : ∀ s, s < 2 * w - 2 → val σ2 (rsWitQ Wb w s) (w + 1) ≤ 2 ^ w := by
      intro s hs
      have hwb := rsWit_bound hs
      have hwq_lt : rsWitQ Wb w s + (w + 1) ≤ Wb + recSplitWitSize w := by
        unfold rsWitQ; simp only [Nat.add_mul] at hwb ⊢; omega
      have heq : val σ2 (rsWitQ Wb w s) (w + 1) = val σ (rsWitQ Wb w s) (w + 1) :=
        val_congr (fun i hi1 hi2 => hσ2_out i (by unfold rsWitQ at hi1; rcases hW with h | h <;> omega))
      rw [heq]; exact hQle s hs
    have hwits2 : ∀ s, s < 2 * w - 2 → rawWitsOf σ2 Wb w s = wits s := by
      intro s hs
      have hwb := rsWit_bound hs
      have hwa_lt : rsWitA Wb w s + (w + 1) ≤ Wb + recSplitWitSize w := by
        unfold rsWitA; simp only [Nat.add_mul] at hwb ⊢; omega
      have hwq_lt : rsWitQ Wb w s + (w + 1) ≤ Wb + recSplitWitSize w := by
        unfold rsWitQ; simp only [Nat.add_mul, Nat.one_mul] at hwb ⊢; omega
      have hwc_lt : rsWitC Wb w s + (w + 1) ≤ Wb + recSplitWitSize w := by
        unfold rsWitC; omega
      unfold rawWitsOf wits rawWitsOf
      congr 1
      · exact val_congr (fun i hi1 hi2 => hσ2_out i (by unfold rsWitA at hi1; rcases hW with h | h <;> omega))
      · exact val_congr (fun i hi1 hi2 => hσ2_out i (by unfold rsWitQ at hi1; rcases hW with h | h <;> omega))
      · exact val_congr (fun i hi1 hi2 => hσ2_out i (by unfold rsWitC at hi1; rcases hW with h | h <;> omega))
    -- Step 3: recSplitLoopG
    have hloop := recSplitLoopG_spec N Wb w T p hw hNw hW σ2 hQ2 hinit (2 * w - 2) (Nat.le_refl _)
    set σ3 := run (recSplitLoopG Wb w T p (2 * w - 2)) σ2
    have hrun_congr : ∀ steps, steps ≤ 2 * w - 2 →
        recSplitRunClamped N w T (rawWitsOf σ2 Wb w) steps = recSplitRunClamped N w T wits steps := by
      intro steps
      induction steps with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        simp only [recSplitRunClamped, ih (by omega), hwits2 k (by omega)]
    have hst_eq := hrun_congr (2 * w - 2) (Nat.le_refl _)
    have hbas := recSplitRunClamped_basic N w T (by omega) hNw wits (2 * w - 2)
    have hN3 : val σ3 Nb (w + 1) = N := val_congr (fun i hi1 hi2 => by
      rw [hloop.1 i (by rcases hN with h | h <;> omega), hσ2_out i (by rcases hN with h | h <;> omega)])
    have hK3 : val σ3 Kb (w + 1) = k := val_congr (fun i hi1 hi2 => by
      rw [hloop.1 i (by rcases hK with h | h <;> omega), hσ2_out i (by rcases hK with h | h <;> omega)])
    -- Step 4: rsCheckLoopG
    have hchk := rsCheckLoopG_spec Nb Kb w T p hw hN hK σ3
      (fun i hi => by rw [hloop.2.1 i hi, hst_eq]; exact hbas.2.2 i)
      hloop.2.2.2.2.2 (2 * w - 1) (Nat.le_refl _)
    set σ4 := run (rsCheckLoopG Nb Kb w p (2 * w - 1)) σ3
    -- Step 5: isZeroG
    have hiz := fun i => congrFun (isZeroG_spec (p + rsAccOff w) fz (2 * w - 1) (p + rsSubOff w)
      (Or.inl (by omega)) (Or.inr (by omega)) (Or.inl (by omega)) σ4
      (fun i hi1 hi2 => by
        rw [show σ4 i = _ from congrFun hchk i]
        simp only [show ¬ (p + rsAccOff w ≤ i ∧ i < p + rsAccOff w + (2 * w - 1)) by omega, ↓reduceIte]
        exact hloop.2.2.2.2.2 i (by omega) (by omega))) i
    have hfwd_eq : run fwd σ fz = run (isZeroG (p + rsAccOff w) fz (2 * w - 1) (p + rsSubOff w)) σ4 fz := by
      simp only [fwd, recSplitFwdG, run_append, σ4, σ3, σ2, σ1, fz]
    rw [hfwd_eq, hiz fz]
    simp only [↓reduceIte]
    have hfz4 : σ4 fz = false := by
      rw [show σ4 fz = _ from congrFun hchk fz]
      simp only [show ¬ (p + rsAccOff w ≤ fz ∧ fz < p + rsAccOff w + (2 * w - 1)) by omega, ↓reduceIte]; exact hloop.2.2.2.2.2 fz (by omega) (by omega)
    rw [hfz4, Bool.false_xor]
    -- Show decide (val σ4 (p + rsAccOff w) (2 * w - 1) = 0) = !decide (recSplitAcceptClamped N k w T wits)
    have hval0_iff : val σ4 (p + rsAccOff w) (2 * w - 1) = 0 ↔ ¬ recSplitAcceptClamped N k w T wits := by
      constructor
      · intro hv0 ⟨i, hi, hdw⟩
        have hbit := val_bit_rs σ4 (p + rsAccOff w) (2 * w - 1) i hi
        rw [hv0] at hbit
        have hnat0 : natBit 0 i = false := by simp [natBit]
        rw [hnat0] at hbit
        rw [show σ4 (p + rsAccOff w + i) = _ from congrFun hchk (p + rsAccOff w + i)] at hbit
        simp only [show p + rsAccOff w ≤ p + rsAccOff w + i ∧ p + rsAccOff w + i < p + rsAccOff w + (2 * w - 1) by omega,
          and_self, ↓reduceIte, Nat.add_sub_cancel_left, hN3, hK3, hloop.2.1 i hi, hst_eq] at hbit
        have hdt : decide (isDivWitness N k ((recSplitRunClamped N w T wits (2 * w - 2)).nodes i)) = true :=
          decide_eq_true hdw
        rw [hdt] at hbit; exact Bool.noConfusion hbit
      · intro hno
        apply val_zero; intro j hj1 hj2
        rw [show σ4 j = _ from congrFun hchk j]
        simp only [hj1, hj2, and_self, ↓reduceIte, hN3, hK3,
          hloop.2.1 (j - (p + rsAccOff w)) (by omega), hst_eq, decide_eq_false_iff_not]
        intro hdw; exact hno ⟨j - (p + rsAccOff w), by omega, hdw⟩
    by_cases hacc : recSplitAcceptClamped N k w T wits
    · have hvne : val σ4 (p + rsAccOff w) (2 * w - 1) ≠ 0 := fun h => hval0_iff.mp h hacc
      simp [hacc, hvne]
    · have hv0 : val σ4 (p + rsAccOff w) (2 * w - 1) = 0 := hval0_iff.mpr hacc
      simp [hacc, hv0]
  unfold recSplitG
  change run (fwd ++ mid ++ fwd.reverse) σ = _
  rw [hben]
  funext i
  by_cases hi : i = out
  · subst i
    simp only [↓reduceIte, hmid_at]
    have hσ_out : run fwd σ out = σ out := run_frame (writes_of_touch htf) σ (fun h => h rfl)
    rw [hσ_out, hfwd_fz, Bool.not_not]
  · simp only [hi, ↓reduceIte]

/-- **PROVED (Soundness of `recSplitG` / zero false positives on NO instances).**
    Whenever `recSplitG` flips `out` (from `false` to `true`), `(N, k) ∈ FactoringLang`. -/
theorem recSplitG_sound (Nb Kb Wb out w T p : Nat) (hw : 2 ≤ w) (σ : Asg)
    (hN : Out Nb (w + 1) p (recSplitSize w T))
    (hK : Out Kb (w + 1) p (recSplitSize w T))
    (hW : Out Wb (recSplitWitSize w) p (recSplitSize w T))
    (hout : out < p ∨ p + recSplitSize w T ≤ out)
    (houtN : out < Nb ∨ Nb + (w + 1) ≤ out)
    (houtK : out < Kb ∨ Kb + (w + 1) ≤ out)
    (houtW : out < Wb ∨ Wb + recSplitWitSize w ≤ out)
    (hz : ∀ i, p ≤ i → i < p + recSplitSize w T → σ i = false)
    (hout0 : σ out = false)
    (hNw : val σ Nb (w + 1) ≤ 2 ^ w)
    (hQle : ∀ s, s < 2 * w - 2 → val σ (rsWitQ Wb w s) (w + 1) ≤ 2 ^ w)
    (hacc : run (recSplitG Nb Kb Wb out w T p) σ out = true) :
    FactoringLang (pairBits (val σ Nb (w + 1)) (val σ Kb (w + 1))) := by
  have hspec := recSplitG_spec Nb Kb Wb out w T p hw σ hN hK hW hout houtN houtK houtW hz hNw hQle
  rw [congrFun hspec out] at hacc
  simp only [↓reduceIte, hout0, Bool.false_xor, decide_eq_true_eq] at hacc
  exact recSplitAcceptClamped_sound _ _ _ _ _ hacc

/-- **PROVED (Completeness of `recSplitG` on YES instances).**
    If `(N, k) ∈ FactoringLang` with `N ≤ 2 ^ w`, and the witness block `Wb` encodes valid
    witnesses where every visited odd coprime composite node receives a splitting witness,
    then `recSplitG` flips `out` to `true`. -/
theorem recSplitG_complete (Nb Kb Wb out w T p : Nat) (hw : 2 ≤ w) (σ : Asg)
    (hN : Out Nb (w + 1) p (recSplitSize w T))
    (hK : Out Kb (w + 1) p (recSplitSize w T))
    (hW : Out Wb (recSplitWitSize w) p (recSplitSize w T))
    (hout : out < p ∨ p + recSplitSize w T ≤ out)
    (houtN : out < Nb ∨ Nb + (w + 1) ≤ out)
    (houtK : out < Kb ∨ Kb + (w + 1) ≤ out)
    (houtW : out < Wb ∨ Wb + recSplitWitSize w ≤ out)
    (hz : ∀ i, p ≤ i → i < p + recSplitSize w T → σ i = false)
    (hout0 : σ out = false)
    (hNw : val σ Nb (w + 1) ≤ 2 ^ w)
    (hQle : ∀ s, s < 2 * w - 2 → val σ (rsWitQ Wb w s) (w + 1) ≤ 2 ^ w)
    (hvalid : ∀ s, s < 2 * w - 2 →
      let M := (recSplitRun (val σ Nb (w + 1)) w T (rawWitsOf σ Wb w) s).nodes s
      (2 ≤ M → (rawWitsOf σ Wb w s).a < M) ∧
      2 ≤ (rawWitsOf σ Wb w s).Q ∧ (rawWitsOf σ Wb w s).c < (rawWitsOf σ Wb w s).Q)
    (hyes : FactoringLang (pairBits (val σ Nb (w + 1)) (val σ Kb (w + 1))))
    (hgood : ∀ step, step < 2 * w - 2 →
      let M := (recSplitRun (val σ Nb (w + 1)) w T (rawWitsOf σ Wb w) step).nodes step
      (∃ m1 m2, M = m1 * m2 ∧ 3 ≤ m1 ∧ 3 ≤ m2 ∧ Nat.Coprime m1 m2) →
      findSplitDivisor M (rawWitsOf σ Wb w step).a (rawWitsOf σ Wb w step).Q
        (rawWitsOf σ Wb w step).c w T ≠ 0) :
    run (recSplitG Nb Kb Wb out w T p) σ out = true := by
  have hspec := recSplitG_spec Nb Kb Wb out w T p hw σ hN hK hW hout houtN houtK houtW hz hNw hQle
  rw [congrFun hspec out]
  simp only [↓reduceIte, hout0, Bool.false_xor, decide_eq_true_eq]
  unfold recSplitAcceptClamped
  rw [recSplitRunClamped_eq_of_valid _ w T _ (2 * w - 2) hvalid]
  exact recSplitAccept_complete (val σ Nb (w + 1)) (val σ Kb (w + 1)) w T (rawWitsOf σ Wb w)
    hw hNw hyes hgood

/-! ## Part 5: Explicit polynomial workspace and gate-count bounds (Gap A4 ready) -/

private theorem poly_w_le_cube (w : Nat) : w + 1 ≤ (w + 1) ^ 3 := by
  have h1 : 1 ≤ (w + 1) ^ 2 := Nat.one_le_pow 2 (w + 1) (Nat.succ_pos w)
  calc w + 1 = (w + 1) * 1 := (Nat.mul_one _).symm
    _ ≤ (w + 1) * (w + 1) ^ 2 := Nat.mul_le_mul_left _ h1
    _ = (w + 1) ^ 3 := by rw [Nat.mul_comm]; rfl

private theorem poly_sq_le_cube (w : Nat) : (w + 1) ^ 2 ≤ (w + 1) ^ 3 := by
  calc (w + 1) ^ 2 = (w + 1) ^ 2 * 1 := (Nat.mul_one _).symm
    _ ≤ (w + 1) ^ 2 * (w + 1) := Nat.mul_le_mul_left _ (Nat.succ_pos w)

private theorem nrSize_poly (w : Nat) : nrSize (w + 1) w ≤ 25 * (w + 1) ^ 2 := by
  simp only [nrSize, cpLeSize, cpChainSize, cappedMulSize, cmStepSize, geqSize]
  have h1 : (w + 1) * (w + 1 + 2) ≤ 3 * (w + 1) ^ 2 := by
    calc (w + 1) * (w + 1 + 2) ≤ (w + 1) * (3 * (w + 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 3 * (w + 1) ^ 2 := by rw [Nat.pow_two, Nat.mul_left_comm]
  have hcm : (w + 1) * (4 * (w + 1) + 7) ≤ 11 * (w + 1) ^ 2 := by
    calc (w + 1) * (4 * (w + 1) + 7) ≤ (w + 1) * (11 * (w + 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 11 * (w + 1) ^ 2 := by rw [Nat.pow_two, Nat.mul_left_comm]
  have h2 : w + 1 ≤ (w + 1) ^ 2 := by
    rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos w)
  have h3 : 1 ≤ (w + 1) ^ 2 := Nat.le_trans (Nat.succ_pos w) h2
  omega

private theorem divSize_poly (w : Nat) : divSize w (w + 1) ≤ 8 * (w + 1) ^ 2 := by
  simp only [divSize, divStepSize]
  have hm : (w + 1) * (5 * (w + 1) + 1) ≤ 6 * (w + 1) ^ 2 := by
    calc (w + 1) * (5 * (w + 1) + 1) ≤ (w + 1) * (6 * (w + 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 6 * (w + 1) ^ 2 := by rw [Nat.pow_two, Nat.mul_left_comm]
  have h2 : w + 1 ≤ (w + 1) ^ 2 := by
    rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos w)
  omega

private theorem cfCandSize_poly (w T : Nat) :
    cfCandSize w T ≤ (35 * T + 180) * (w + 1) ^ 3 := by
  unfold cfCandSize cfSize
  have hsh := shorHalfGcdSize_le w
  have heu : euSize w ≤ 35 * (w + 1) ^ 2 := by
    simp only [euSize, stepSize, modaddSize]
    have hd := divSize_poly w
    have hs : (w + 1) * (w + 1 + 2 * (6 * (w + 1) + 2)) ≤ 17 * (w + 1) ^ 2 := by
      calc (w + 1) * (w + 1 + 2 * (6 * (w + 1) + 2))
          ≤ (w + 1) * (17 * (w + 1)) := Nat.mul_le_mul_left _ (by omega)
        _ = 17 * (w + 1) ^ 2 := by rw [Nat.pow_two, Nat.mul_left_comm]
    have h2 : w + 1 ≤ (w + 1) ^ 2 := by
      rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos w)
    have h3 : 1 ≤ (w + 1) ^ 2 := Nat.le_trans (Nat.succ_pos w) h2
    omega
  have hinv : invLoopOff w ≤ 10 * (w + 1) := by
    unfold invLoopOff invStateSize; omega
  have hsq := poly_sq_le_cube w
  have hlin := poly_w_le_cube w
  have hTeu : T * euSize w ≤ 35 * T * (w + 1) ^ 3 := by
    calc T * euSize w ≤ T * (35 * (w + 1) ^ 2) := Nat.mul_le_mul_left T heu
      _ ≤ T * (35 * (w + 1) ^ 3) := Nat.mul_le_mul_left T (Nat.mul_le_mul_left 35 hsq)
      _ = 35 * T * (w + 1) ^ 3 := by ac_rfl
  have hexp : (35 * T + 180) * (w + 1) ^ 3 = 35 * T * (w + 1) ^ 3 + 180 * (w + 1) ^ 3 := by
    rw [Nat.add_mul]
  omega

private theorem tryCandSize_poly (w : Nat) : tryCandSize w ≤ 35 * (w + 1) ^ 2 := by
  simp only [tryCandSize, divCheckSize, dcOffAnd, dcOffFlags, dcOffZ, dcOffDiv, dcOffG3, dcOffG2, dcOffG1, geqSize]
  have hd := divSize_poly w
  have hlin : w + 1 ≤ (w + 1) ^ 2 := by
    rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos w)
  have h1 : 1 ≤ (w + 1) ^ 2 := Nat.le_trans (Nat.succ_pos w) hlin
  omega

/-- **PROVED (Polynomial workspace bound for `findSplitDivisorG`).** -/
theorem findSplitDivisorSize_poly (w T : Nat) :
    findSplitDivisorSize w T ≤ (36 * T + 450) * (w + 1) ^ 3 := by
  have hcl := clampPairSize_le w
  have hgcd := gcdSize_le w
  have hnr := nrSize_poly w
  have hcf := cfCandSize_poly w T
  have htry := tryCandSize_poly w
  have hlin := poly_w_le_cube w
  have hsq := poly_sq_le_cube w
  have h1 : 1 ≤ (w + 1) ^ 3 := Nat.le_trans (Nat.succ_pos w) hlin
  have hT : T ≤ T * (w + 1) ^ 3 := Nat.le_mul_of_pos_right T h1
  have hexp1 : (35 * T + 180) * (w + 1) ^ 3 = 35 * (T * (w + 1) ^ 3) + 180 * (w + 1) ^ 3 := by
    rw [Nat.add_mul, Nat.mul_assoc]
  have hexp2 : (36 * T + 450) * (w + 1) ^ 3 = 36 * (T * (w + 1) ^ 3) + 450 * (w + 1) ^ 3 := by
    rw [Nat.add_mul, Nat.mul_assoc]
  unfold findSplitDivisorSize fsdOffSub fsdSubSize fsdFlagsSize
  omega

private theorem poly_cube_le_pow5 (w : Nat) : (w + 1) ^ 3 ≤ (w + 1) ^ 5 := by
  have h1 : 1 ≤ (w + 1) ^ 2 := Nat.one_le_pow 2 (w + 1) (Nat.succ_pos w)
  calc (w + 1) ^ 3 = (w + 1) ^ 3 * 1 := (Nat.mul_one _).symm
    _ ≤ (w + 1) ^ 3 * (w + 1) ^ 2 := Nat.mul_le_mul_left _ h1
    _ = (w + 1) ^ 5 := by rw [← Nat.pow_add]

private theorem poly_pow5_le_pow6 (w : Nat) : (w + 1) ^ 5 ≤ (w + 1) ^ 6 := by
  calc (w + 1) ^ 5 = (w + 1) ^ 5 * 1 := (Nat.mul_one _).symm
    _ ≤ (w + 1) ^ 5 * (w + 1) := Nat.mul_le_mul_left _ (Nat.succ_pos w)

private theorem length_scanNthRootsG_le (Mb Db Gb flags sub w : Nat) :
    ∀ m, m ≤ w → (scanNthRootsG Mb Db Gb flags sub w m).length ≤ m * (6400 * (w + 1) ^ 4)
  | 0, _ => by simp [scanNthRootsG]
  | 1, _ => by simp [scanNthRootsG]
  | e + 2, hm => by
    unfold scanNthRootsG
    simp only [List.length_append, List.length_reverse]
    have ih := length_scanNthRootsG_le Mb Db Gb flags sub w (e + 1) (by omega)
    have hnr := length_nthRootCleanG_poly Mb Gb (w + 1) (e + 1 + 1) sub
    have htry := length_tryCandStepG_poly Mb Db Gb (flags + 2 + (e + 1 + 1)) w sub
    have hcb : (w + 1 + 1) ^ 3 ≤ 8 * (w + 1) ^ 3 := by
      have h2 : w + 1 + 1 ≤ 2 * (w + 1) := by omega
      calc (w + 1 + 1) ^ 3 ≤ (2 * (w + 1)) ^ 3 := Nat.pow_le_pow_left h2 3
        _ = 8 * (w + 1) ^ 3 := by rw [Nat.mul_pow]
    have hnr_bound : 380 * (e + 2 + 1) * (w + 1 + 1) ^ 3 ≤ 3040 * (w + 1) ^ 4 := by
      calc 380 * (e + 2 + 1) * (w + 1 + 1) ^ 3
          ≤ 380 * (w + 1) * (8 * (w + 1) ^ 3) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 380 (by omega)) hcb
        _ = 3040 * ((w + 1) ^ 3 * (w + 1)) := by rw [show 3040 = 380 * 8 from rfl]; ac_rfl
        _ = 3040 * (w + 1) ^ 4 := by rw [← Nat.pow_succ]
    have hsq4 : (w + 1) ^ 2 ≤ (w + 1) ^ 4 := by
      have h1 : 1 ≤ (w + 1) ^ 2 := Nat.one_le_pow 2 (w + 1) (Nat.succ_pos w)
      calc (w + 1) ^ 2 = (w + 1) ^ 2 * 1 := (Nat.mul_one _).symm
        _ ≤ (w + 1) ^ 2 * (w + 1) ^ 2 := Nat.mul_le_mul_left _ h1
        _ = (w + 1) ^ 4 := by rw [← Nat.pow_add]
    have h14 : 1 ≤ (w + 1) ^ 4 := Nat.one_le_pow 4 (w + 1) (Nat.succ_pos w)
    have hstep : (e + 1) * (6400 * (w + 1) ^ 4) + 6400 * (w + 1) ^ 4 =
        (e + 2) * (6400 * (w + 1) ^ 4) := by
      calc (e + 1) * (6400 * (w + 1) ^ 4) + 6400 * (w + 1) ^ 4
          = (e + 1) * (6400 * (w + 1) ^ 4) + 1 * (6400 * (w + 1) ^ 4) := by rw [Nat.one_mul]
        _ = (e + 2) * (6400 * (w + 1) ^ 4) := (Nat.add_mul (e + 1) 1 _).symm
    have hnr2 : (nthRootCleanG Mb Gb (w + 1) (e + 1 + 1) sub).length ≤ 3040 * (w + 1) ^ 4 :=
      Nat.le_trans hnr hnr_bound
    have htry4 : (tryCandStepG Mb Db Gb (flags + 2 + (e + 1 + 1)) w sub).length ≤ 320 * (w + 1) ^ 4 := by omega
    omega

private theorem length_scanCFCandsG_le (Mb Sm Sa Sq Sc Db Gb flags sub w T : Nat) :
    ∀ t, t ≤ T →
      (scanCFCandsG Mb Sm Sa Sq Sc Db Gb flags sub w t).length ≤
        t * ((3200 * T + 18000) * (w + 1) ^ 3)
  | 0, _ => by simp [scanCFCandsG]
  | t' + 1, ht => by
    unfold scanCFCandsG
    simp only [List.length_append]
    have ih := length_scanCFCandsG_le Mb Sm Sa Sq Sc Db Gb flags sub w T t' (by omega)
    have hcf := length_cfCandCleanG_poly Sm Sa Sc Sq Gb w t' sub
    have htry := length_tryCandStepG_poly Mb Db Gb (flags + 3 + w + t') w sub
    have hsq := poly_sq_le_cube w
    have h1 := Nat.le_trans (Nat.succ_pos w) (poly_w_le_cube w)
    have hcfT : (1600 * t' + 8800) * (w + 1) ^ 3 ≤ (1600 * T + 8800) * (w + 1) ^ 3 :=
      Nat.mul_le_mul_right _ (by omega)
    have hstep : t' * ((3200 * T + 18000) * (w + 1) ^ 3) + (3200 * T + 18000) * (w + 1) ^ 3 =
        (t' + 1) * ((3200 * T + 18000) * (w + 1) ^ 3) := by
      calc t' * ((3200 * T + 18000) * (w + 1) ^ 3) + (3200 * T + 18000) * (w + 1) ^ 3
          = t' * ((3200 * T + 18000) * (w + 1) ^ 3) + 1 * ((3200 * T + 18000) * (w + 1) ^ 3) := by
            rw [Nat.one_mul]
        _ = (t' + 1) * ((3200 * T + 18000) * (w + 1) ^ 3) := (Nat.add_mul t' 1 _).symm
    have hexp1 : (1600 * T + 8800) * (w + 1) ^ 3 = 1600 * (T * (w + 1) ^ 3) + 8800 * (w + 1) ^ 3 := by
      rw [Nat.add_mul, Nat.mul_assoc]
    have hexp2 : (3200 * T + 18000) * (w + 1) ^ 3 = 3200 * (T * (w + 1) ^ 3) + 18000 * (w + 1) ^ 3 := by
      rw [Nat.add_mul, Nat.mul_assoc]
    omega

/-- **PROVED (Polynomial gate-count bound for `findSplitDivisorG`).** -/
theorem length_findSplitDivisorG_poly (Mb Ab Qb Cb OutD w T p : Nat) :
    (findSplitDivisorG Mb Ab Qb Cb OutD w T p).length ≤
      (6400 * T ^ 2 + 36000 * T + 54000) * (w + 1) ^ 5 := by
  unfold findSplitDivisorG findSplitDivisorFwdG
  simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil, length_copyG]
  have hcl1 := length_clampPairG_poly Mb Ab (p + fsdOffSm w) (p + fsdOffSa w) w (p + fsdOffSub w T)
  have hcl2 := length_clampPairG_poly Qb Cb (p + fsdOffSq w) (p + fsdOffSc w) w (p + fsdOffSub w T)
  have htr1 := length_tryCandStepG_poly Mb (p + fsdOffDb w) (p + fsdOffGb w) (p + fsdOffFlags w) w (p + fsdOffSub w T)
  have htr2 := length_tryCandStepG_poly Mb (p + fsdOffDb w) (p + fsdOffGb w) (p + fsdOffFlags w + 1) w (p + fsdOffSub w T)
  have hgcd := length_gcdCleanG_poly (p + fsdOffSa w) (p + fsdOffSm w) (p + fsdOffGb w) w (p + fsdOffSub w T)
  have hnr := length_scanNthRootsG_le Mb (p + fsdOffDb w) (p + fsdOffGb w) (p + fsdOffFlags w) (p + fsdOffSub w T) w w (Nat.le_refl w)
  have hcf := length_scanCFCandsG_le Mb (p + fsdOffSm w) (p + fsdOffSa w) (p + fsdOffSq w) (p + fsdOffSc w)
    (p + fsdOffDb w) (p + fsdOffGb w) (p + fsdOffFlags w) (p + fsdOffSub w T) w T T (Nat.le_refl T)
  have hlin := poly_w_le_cube w
  have hsq := poly_sq_le_cube w
  have h35 := poly_cube_le_pow5 w
  have h1 := Nat.le_trans (Nat.succ_pos w) (Nat.le_trans hlin h35)
  have hnr5 : w * (6400 * (w + 1) ^ 4) ≤ 6400 * (w + 1) ^ 5 := by
    calc w * (6400 * (w + 1) ^ 4) ≤ (w + 1) * (6400 * (w + 1) ^ 4) := Nat.mul_le_mul_right _ (by omega)
      _ = 6400 * ((w + 1) ^ 4 * (w + 1)) := by ac_rfl
      _ = 6400 * (w + 1) ^ 5 := by rw [← Nat.pow_succ]
  have hcf5 : T * ((3200 * T + 18000) * (w + 1) ^ 3) ≤
      (3200 * T ^ 2 + 18000 * T) * (w + 1) ^ 5 := by
    calc T * ((3200 * T + 18000) * (w + 1) ^ 3)
        ≤ T * ((3200 * T + 18000) * (w + 1) ^ 5) :=
          Nat.mul_le_mul_left T (Nat.mul_le_mul_left _ h35)
      _ = (3200 * T ^ 2 + 18000 * T) * (w + 1) ^ 5 := by
          rw [← Nat.mul_assoc, Nat.mul_add, Nat.mul_left_comm T 3200 T, ← Nat.pow_two,
              Nat.mul_comm T 18000]
  have hexp1 : (3200 * T ^ 2 + 18000 * T) * (w + 1) ^ 5 =
      3200 * (T ^ 2 * (w + 1) ^ 5) + 18000 * (T * (w + 1) ^ 5) := by
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
  have hexp2 : (6400 * T ^ 2 + 36000 * T + 54000) * (w + 1) ^ 5 =
      6400 * (T ^ 2 * (w + 1) ^ 5) + 36000 * (T * (w + 1) ^ 5) + 54000 * (w + 1) ^ 5 := by
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
  omega

/-- **PROVED (Polynomial workspace bound for `recSplitG`).** -/
theorem recSplitSize_poly (w T : Nat) :
    recSplitSize w T ≤ (36 * T + 600) * (w + 1) ^ 3 := by
  have hfsd := findSplitDivisorSize_poly w T
  have hdq := divQuotSize_le w
  have hdc : divCheckSize w ≤ 35 * (w + 1) ^ 2 := by
    have := tryCandSize_poly w; unfold tryCandSize at this; omega
  have h1 : (2 * w - 1) * (w + 1) ≤ 2 * (w + 1) ^ 2 := by
    calc (2 * w - 1) * (w + 1) ≤ (2 * (w + 1)) * (w + 1) := Nat.mul_le_mul_right _ (by omega)
      _ = 2 * (w + 1) ^ 2 := by rw [Nat.pow_two, Nat.mul_assoc]
  have h2 : (2 * w - 1) * w ≤ 2 * (w + 1) ^ 2 := by
    calc (2 * w - 1) * w ≤ (2 * (w + 1)) * (w + 1) := Nat.mul_le_mul (by omega) (by omega)
      _ = 2 * (w + 1) ^ 2 := by rw [Nat.pow_two, Nat.mul_assoc]
  have hlin := poly_w_le_cube w
  have hsq := poly_sq_le_cube w
  have h1c : 1 ≤ (w + 1) ^ 3 := Nat.le_trans (Nat.succ_pos w) hlin
  have hexp1 : (36 * T + 450) * (w + 1) ^ 3 = 36 * (T * (w + 1) ^ 3) + 450 * (w + 1) ^ 3 := by
    rw [Nat.add_mul, Nat.mul_assoc]
  have hexp2 : (36 * T + 600) * (w + 1) ^ 3 = 36 * (T * (w + 1) ^ 3) + 600 * (w + 1) ^ 3 := by
    rw [Nat.add_mul, Nat.mul_assoc]
  simp only [recSplitSize, rsSubOff, rsFinalZeroOff, rsFireOff, rsZBitOff, rsQRegOff, rsDRegOff,
    rsAccOff, rsHistOff, rsOhOff, rsSubSize]
  omega

private theorem length_rsWriteChildrenG (nodesBase dReg qReg doSplit ohRow fireBit w : Nat) :
    ∀ m, (rsWriteChildrenG nodesBase dReg qReg doSplit ohRow fireBit w m).length = m * (2 * (w + 1) + 2)
  | 0 => by simp [rsWriteChildrenG]
  | s + 1 => by
    simp only [rsWriteChildrenG, List.length_append, List.length_cons, List.length_nil, length_ccopyG,
      length_rsWriteChildrenG]
    rw [Nat.add_mul, Nat.one_mul]; omega

private theorem length_rsOhStayG (doSplit ohCur ohNext : Nat) :
    ∀ m, (rsOhStayG doSplit ohCur ohNext m).length = m
  | 0 => rfl
  | s + 1 => by simp [rsOhStayG, length_rsOhStayG]

private theorem length_rsOhIncG (doSplit ohCur ohNext : Nat) :
    ∀ m, (rsOhIncG doSplit ohCur ohNext m).length = m
  | 0 => rfl
  | s + 1 => by simp [rsOhIncG, length_rsOhIncG]

private theorem length_recSplitStepG_poly (Wb w T p step : Nat) :
    (recSplitStepG Wb w T p step).length ≤
      (12800 * T ^ 2 + 72000 * T + 110000) * (w + 1) ^ 5 := by
  unfold recSplitStepG rsOhUpdateG
  simp only [List.length_append, List.length_cons, List.length_nil,
    length_rsWriteChildrenG, length_rsOhStayG, length_rsOhIncG]
  have hfsd := length_findSplitDivisorG_poly (rsNodeReg p w step) (rsWitA Wb w step)
    (rsWitQ Wb w step) (rsWitC Wb w step) (p + rsDRegOff w) w T (p + rsSubOff w)
  have hdq := length_divQuotCleanG_poly (rsNodeReg p w step) (p + rsDRegOff w) (p + rsQRegOff w) w (p + rsSubOff w)
  have hiz := length_isZeroG (p + rsDRegOff w) (p + rsZBitOff w) (w + 1) (p + rsSubOff w)
  have hwc : (w - 1) * (2 * (w + 1) + 2) ≤ 4 * (w + 1) ^ 2 := by
    calc (w - 1) * (2 * (w + 1) + 2) ≤ (w + 1) * (4 * (w + 1)) := Nat.mul_le_mul (by omega) (by omega)
      _ = 4 * (w + 1) ^ 2 := by rw [Nat.pow_two, Nat.mul_left_comm]
  have hlin := poly_w_le_cube w
  have hsq := poly_sq_le_cube w
  have h35 := poly_cube_le_pow5 w
  have h1 := Nat.le_trans (Nat.succ_pos w) (Nat.le_trans hlin h35)
  have hexp1 : (6400 * T ^ 2 + 36000 * T + 54000) * (w + 1) ^ 5 =
      6400 * (T ^ 2 * (w + 1) ^ 5) + 36000 * (T * (w + 1) ^ 5) + 54000 * (w + 1) ^ 5 := by
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
  have hexp2 : (12800 * T ^ 2 + 72000 * T + 110000) * (w + 1) ^ 5 =
      12800 * (T ^ 2 * (w + 1) ^ 5) + 72000 * (T * (w + 1) ^ 5) + 110000 * (w + 1) ^ 5 := by
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
  omega

private theorem length_recSplitLoopG_le (Wb w T p : Nat) :
    ∀ steps, (recSplitLoopG Wb w T p steps).length ≤
      steps * ((12800 * T ^ 2 + 72000 * T + 110000) * (w + 1) ^ 5)
  | 0 => by simp [recSplitLoopG]
  | k + 1 => by
    unfold recSplitLoopG; simp only [List.length_append]
    have ih := length_recSplitLoopG_le Wb w T p k
    have hs := length_recSplitStepG_poly Wb w T p k
    rw [Nat.add_mul, Nat.one_mul]; omega

private theorem length_rsCheckLoopG_le (Nb Kb w p : Nat) :
    ∀ m, (rsCheckLoopG Nb Kb w p m).length ≤ m * (150 * (w + 1) ^ 2 + 10)
  | 0 => by simp [rsCheckLoopG]
  | i + 1 => by
    unfold rsCheckLoopG; simp only [List.length_append]
    have ih := length_rsCheckLoopG_le Nb Kb w p i
    have hd := length_divCheckG_poly Nb Kb (rsNodeReg p w i) (p + rsAccOff w + i) w (p + rsSubOff w)
    rw [Nat.add_mul, Nat.one_mul]; omega

/-- **PROVED (Polynomial gate-count bound for `recSplitG`).** -/
theorem length_recSplitG_poly (Nb Kb Wb out w T p : Nat) :
    (recSplitG Nb Kb Wb out w T p).length ≤
      (52000 * T ^ 2 + 290000 * T + 450000) * (w + 1) ^ 6 := by
  unfold recSplitG recSplitFwdG
  simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil, length_copyG]
  have hloop := length_recSplitLoopG_le Wb w T p (2 * w - 2)
  have hchk := length_rsCheckLoopG_le Nb Kb w p (2 * w - 1)
  have hiz := length_isZeroG (p + rsAccOff w) (p + rsFinalZeroOff w) (2 * w - 1) (p + rsSubOff w)
  have hlin := poly_w_le_cube w
  have hsq := poly_sq_le_cube w
  have h35 := poly_cube_le_pow5 w
  have h56 := poly_pow5_le_pow6 w
  have h1 := Nat.le_trans (Nat.succ_pos w) (Nat.le_trans hlin (Nat.le_trans h35 h56))
  have hloop6 : (2 * w - 2) * ((12800 * T ^ 2 + 72000 * T + 110000) * (w + 1) ^ 5) ≤
      (25600 * T ^ 2 + 144000 * T + 220000) * (w + 1) ^ 6 := by
    calc (2 * w - 2) * ((12800 * T ^ 2 + 72000 * T + 110000) * (w + 1) ^ 5)
        ≤ (2 * (w + 1)) * ((12800 * T ^ 2 + 72000 * T + 110000) * (w + 1) ^ 5) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = (2 * (12800 * T ^ 2 + 72000 * T + 110000)) * ((w + 1) ^ 5 * (w + 1)) := by ac_rfl
      _ = (25600 * T ^ 2 + 144000 * T + 220000) * (w + 1) ^ 6 := by
          have h2c : 2 * (12800 * T ^ 2 + 72000 * T + 110000) = 25600 * T ^ 2 + 144000 * T + 220000 := by
            rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc]
          rw [h2c, ← Nat.pow_succ]
  have hchk6 : (2 * w - 1) * (150 * (w + 1) ^ 2 + 10) ≤ 400 * (w + 1) ^ 6 := by
    have h12 : 1 ≤ (w + 1) ^ 2 := Nat.one_le_pow 2 (w + 1) (Nat.succ_pos w)
    calc (2 * w - 1) * (150 * (w + 1) ^ 2 + 10)
        ≤ (2 * (w + 1)) * (200 * (w + 1) ^ 2) := Nat.mul_le_mul (by omega) (by omega)
      _ = 400 * ((w + 1) ^ 2 * (w + 1)) := by rw [show 400 = 2 * 200 from rfl]; ac_rfl
      _ = 400 * (w + 1) ^ 3 := by rw [← Nat.pow_succ]
      _ ≤ 400 * (w + 1) ^ 6 := Nat.mul_le_mul_left 400 (Nat.le_trans h35 h56)
  have hexp1 : (25600 * T ^ 2 + 144000 * T + 220000) * (w + 1) ^ 6 =
      25600 * (T ^ 2 * (w + 1) ^ 6) + 144000 * (T * (w + 1) ^ 6) + 220000 * (w + 1) ^ 6 := by
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
  have hexp2 : (52000 * T ^ 2 + 290000 * T + 450000) * (w + 1) ^ 6 =
      52000 * (T ^ 2 * (w + 1) ^ 6) + 290000 * (T * (w + 1) ^ 6) + 450000 * (w + 1) ^ 6 := by
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
  omega

end RecSplitAG
end Stage4
end PvsBQP
