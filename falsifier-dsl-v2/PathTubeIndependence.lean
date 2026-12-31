/-!
# PathTubeIndependence: Exact Covariance Decomposition and Independence-Gap Counterexample

Formalizes the statistical inference correction identified in our audit of PathTube
(arXiv:2612.44801, Eqs. 9–12, 65-qubit OTOC(2) SNR comparison against Google Willow).

## Mathematical content (land-latch)
For any finite sample of length `n` represented as exact `Int`-scaled vectors (avoiding
floating-point rounding and requiring no Mathlib), define the `n²`-scaled sample covariance:
```
  covScaled n x y = n * (x · y) - (∑ x) * (∑ y)
  varScaled n x   = covScaled n x x
```
(so `covScaled n x y = n² · Cov(x, y)` when `x.length = y.length = n`).

1. **General decomposition (`covScaled_estimates_decomp`):**
   For `est1 = sig + err1` and `est2 = sig + err2` of equal length,
   ```
     Cov(est1, est2) = Var(sig) + Cov(err1, sig) + Cov(err2, sig) + Cov(err1, err2)
   ```
   (in `n²`-scaled exact integer arithmetic), along with `varScaled_estimate_decomp`.
2. **Independence special case (`covScaled_estimates_of_uncorrelated`, `indep_rhoSq_exact`):**
   When `Cov(err1, sig) = Cov(err2, sig) = Cov(err1, err2) = 0`, the cross-covariance
   equals `Var(sig)` and the independence inference rule
   `ρ̂²_indep(est1, sig) := ρ(est1, est2)² / ρ(est2, sig)²`
   recovers the true `ρ(est1, sig)²` identically.
3. **Concrete 4-point counterexample (`ce_indep_overstates_and_flips_ranking`):**
   With zero-mean `sig`, `err1`, `err2` and **zero** signal-error correlation for both
   estimators (`Cov(err1, sig) = 0`, `Cov(err2, sig) = 0`), a modest positive error-error
   correlation (`Cov(err1, err2) = 32`) makes:
   * true `ρ(est1, sig)² = 9/14 ≈ 0.643` < true `ρ(est2, sig)² = 9/13 ≈ 0.692`
     (`est1` is strictly **less** accurate than `est2`),
   * independence-inferred `ρ̂²_indep(est1, sig) = 121/126 ≈ 0.960 < 1`
     (passes the `≤ 1` sanity check, yet massively overstates `est1` and flips the ranking).

## Honest scope
This file corrects an **inference rule** (Eqs. 9–12 under correlated errors). It certifies
neither PathTube's classical simulation nor Google Willow's quantum experiment, and says
nothing about P vs BQP.
-/

namespace PvsBQP
namespace PathTubeIndependence

/-! ## 1. Exact integer vector operations and `n²`-scaled covariance -/

/-- Sum of entries of an integer vector. -/
def sumInt : List Int → Int
  | [] => 0
  | a :: as => a + sumInt as

/-- Dot product of two integer vectors. -/
def dotInt : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + dotInt as bs

/-- Entrywise sum of two integer vectors. -/
def vecAdd : List Int → List Int → List Int
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs => (a + b) :: vecAdd as bs

/-- `n²`-scaled sample covariance: `n * (x · y) - (∑ x) * (∑ y)`. -/
def covScaled (n : Int) (x y : List Int) : Int :=
  n * dotInt x y - sumInt x * sumInt y

/-- `n²`-scaled sample variance: `covScaled n x x`. -/
def varScaled (n : Int) (x : List Int) : Int :=
  covScaled n x x

/-! ## 2. Basic algebraic lemmas -/

theorem sumInt_vecAdd : ∀ (x y : List Int), x.length = y.length →
    sumInt (vecAdd x y) = sumInt x + sumInt y
  | [], [], _ => by simp [vecAdd, sumInt]
  | a :: as, b :: bs, h => by
    simp only [List.length_cons, Nat.succ.injEq] at h
    simp only [vecAdd, sumInt, sumInt_vecAdd as bs h]
    omega

theorem dotInt_symm : ∀ (x y : List Int), dotInt x y = dotInt y x
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by
    simp only [dotInt, Int.mul_comm a b, dotInt_symm as bs]

theorem dotInt_vecAdd_left : ∀ (x₁ x₂ y : List Int),
    x₁.length = x₂.length → x₁.length = y.length →
    dotInt (vecAdd x₁ x₂) y = dotInt x₁ y + dotInt x₂ y
  | [], [], [], _, _ => rfl
  | a₁ :: as₁, a₂ :: as₂, b :: bs, h12, h1y => by
    simp only [List.length_cons, Nat.succ.injEq] at h12 h1y
    simp only [vecAdd, dotInt, dotInt_vecAdd_left as₁ as₂ bs h12 h1y, Int.add_mul]
    omega

theorem dotInt_vecAdd_right : ∀ (x y₁ y₂ : List Int),
    x.length = y₁.length → y₁.length = y₂.length →
    dotInt x (vecAdd y₁ y₂) = dotInt x y₁ + dotInt x y₂
  | [], [], [], _, _ => rfl
  | a :: as, b₁ :: bs₁, b₂ :: bs₂, hxy, hy => by
    simp only [List.length_cons, Nat.succ.injEq] at hxy hy
    simp only [vecAdd, dotInt, dotInt_vecAdd_right as bs₁ bs₂ hxy hy, Int.mul_add]
    omega

theorem covScaled_symm (n : Int) (x y : List Int) :
    covScaled n x y = covScaled n y x := by
  simp only [covScaled, dotInt_symm x y, Int.mul_comm (sumInt x) (sumInt y)]

theorem covScaled_vecAdd_left (n : Int) (x₁ x₂ y : List Int)
    (h12 : x₁.length = x₂.length) (h1y : x₁.length = y.length) :
    covScaled n (vecAdd x₁ x₂) y = covScaled n x₁ y + covScaled n x₂ y := by
  simp only [covScaled, dotInt_vecAdd_left x₁ x₂ y h12 h1y, sumInt_vecAdd x₁ x₂ h12,
    Int.mul_add, Int.add_mul]
  omega

theorem covScaled_vecAdd_right (n : Int) (x y₁ y₂ : List Int)
    (hxy : x.length = y₁.length) (hy : y₁.length = y₂.length) :
    covScaled n x (vecAdd y₁ y₂) = covScaled n x y₁ + covScaled n x y₂ := by
  rw [covScaled_symm, covScaled_vecAdd_left n y₁ y₂ x hy hxy.symm,
    covScaled_symm n y₁ x, covScaled_symm n y₂ x]

theorem vecAdd_length : ∀ (x y : List Int), x.length = y.length →
    (vecAdd x y).length = x.length
  | [], [], _ => rfl
  | _ :: as, _ :: bs, h => by
    simp only [List.length_cons, Nat.succ.injEq] at h
    simp only [vecAdd, List.length_cons, vecAdd_length as bs h]

/-! ## 3. General covariance and variance decomposition theorems -/

/-- **General covariance decomposition:** for `est1 = sig + err1` and `est2 = sig + err2`,
    `Cov(est1, est2) = Var(sig) + Cov(err1, sig) + Cov(err2, sig) + Cov(err1, err2)`
    in exact `n²`-scaled integer arithmetic. -/
theorem covScaled_estimates_decomp (n : Int) (sig err1 err2 : List Int)
    (h1 : sig.length = err1.length) (h2 : sig.length = err2.length) :
    covScaled n (vecAdd sig err1) (vecAdd sig err2) =
      varScaled n sig +
      covScaled n err1 sig +
      covScaled n err2 sig +
      covScaled n err1 err2 := by
  have hl2 : (vecAdd sig err2).length = sig.length := vecAdd_length sig err2 h2
  rw [covScaled_vecAdd_left n sig err1 (vecAdd sig err2) h1 hl2.symm]
  rw [covScaled_vecAdd_right n sig sig err2 rfl h2]
  rw [covScaled_vecAdd_right n err1 sig err2 h1.symm h2]
  rw [covScaled_symm n sig err2]
  unfold varScaled
  omega

/-- Variance decomposition of a single noisy estimate `est = sig + err`. -/
theorem varScaled_estimate_decomp (n : Int) (sig err : List Int)
    (h : sig.length = err.length) :
    varScaled n (vecAdd sig err) =
      varScaled n sig + 2 * covScaled n err sig + varScaled n err := by
  change covScaled n (vecAdd sig err) (vecAdd sig err) = _
  rw [covScaled_estimates_decomp n sig err err h h]
  unfold varScaled
  omega

/-- **Independence special case (PathTube Eqs. 9–12 assumption):**
    when errors are uncorrelated with the signal and with each other,
    `Cov(est1, est2) = Var(sig)`. -/
theorem covScaled_estimates_of_uncorrelated (n : Int) (sig err1 err2 : List Int)
    (h1 : sig.length = err1.length) (h2 : sig.length = err2.length)
    (he1s : covScaled n err1 sig = 0)
    (he2s : covScaled n err2 sig = 0)
    (he12 : covScaled n err1 err2 = 0) :
    covScaled n (vecAdd sig err1) (vecAdd sig err2) = varScaled n sig := by
  rw [covScaled_estimates_decomp n sig err1 err2 h1 h2, he1s, he2s, he12]
  omega

/-- Under uncorrelated errors, the independence-based inferred `ρ̂²_indep(est1, sig)`
    (`Cov(est1, est2)² / (Var(est1) · Var(sig))`) equals the true `ρ(est1, sig)²`
    (`Var(sig) / Var(est1)`), stated in exact cross-multiplied form:
    `Cov(est1, est2)² = Var(sig)²`. -/
theorem indep_rhoSq_exact_of_uncorrelated (n : Int) (sig err1 err2 : List Int)
    (h1 : sig.length = err1.length) (h2 : sig.length = err2.length)
    (he1s : covScaled n err1 sig = 0)
    (he2s : covScaled n err2 sig = 0)
    (he12 : covScaled n err1 err2 = 0) :
    let est1 := vecAdd sig err1
    let est2 := vecAdd sig err2
    covScaled n est1 est2 * covScaled n est1 est2 =
      varScaled n sig * varScaled n sig := by
  simp only [covScaled_estimates_of_uncorrelated n sig err1 err2 h1 h2 he1s he2s he12]

/-! ## 4. Concrete finite counterexample when errors are correlated -/

/-- Exact signal vector (length 4, zero mean, `varScaled 4 = 144`). -/
def ceSig : List Int := [3, -3, 3, -3]

/-- Estimator 1 error (length 4, zero mean, orthogonal to `ceSig`, `varScaled 4 = 80`). -/
def ceErr1 : List Int := [3, -1, -3, 1]

/-- Estimator 2 error (length 4, zero mean, orthogonal to `ceSig`, `varScaled 4 = 64`). -/
def ceErr2 : List Int := [2, 2, -2, -2]

/-- Noisy estimator 1 (e.g. classical surrogate): `ceSig + ceErr1`. -/
def ceEst1 : List Int := vecAdd ceSig ceErr1

/-- Noisy estimator 2 (e.g. quantum device): `ceSig + ceErr2`. -/
def ceEst2 : List Int := vecAdd ceSig ceErr2

theorem ce_zero_means :
    sumInt ceSig = 0 ∧ sumInt ceErr1 = 0 ∧ sumInt ceErr2 = 0 := by decide

theorem ce_signal_error_uncorrelated :
    covScaled 4 ceErr1 ceSig = 0 ∧ covScaled 4 ceErr2 ceSig = 0 := by decide

theorem ce_errors_positively_correlated :
    covScaled 4 ceErr1 ceErr2 = 32 := by decide

theorem ce_variances_and_cov :
    varScaled 4 ceSig = 144 ∧
    varScaled 4 ceErr1 = 80 ∧
    varScaled 4 ceErr2 = 64 ∧
    varScaled 4 ceEst1 = 224 ∧
    varScaled 4 ceEst2 = 208 ∧
    covScaled 4 ceEst1 ceEst2 = 176 := by decide

/-- **True ranking:** `ceEst1` has strictly larger error variance than `ceEst2` (`80 > 64`)
    and strictly smaller true squared correlation with the signal:
    `ρ(est1, sig)² = 144/224 = 9/14 < 9/13 = 144/208 = ρ(est2, sig)²`.
    Cross-multiplied: `Var(sig) · Var(est2) < Var(sig) · Var(est1)`. -/
theorem ce_est1_truly_worse_than_est2 :
    varScaled 4 ceErr2 < varScaled 4 ceErr1 ∧
    varScaled 4 ceSig * varScaled 4 ceEst2 < varScaled 4 ceSig * varScaled 4 ceEst1 := by
  decide

/-- **Independence inference passes the `< 1` sanity check:**
    `ρ̂²_indep(est1, sig) = Cov(est1, est2)² / (Var(est1) · Var(sig)) = 121/126 < 1`.
    Cross-multiplied: `Cov(est1, est2)² < Var(est1) · Var(sig)`. -/
theorem ce_indep_plausible_below_one :
    covScaled 4 ceEst1 ceEst2 * covScaled 4 ceEst1 ceEst2 <
      varScaled 4 ceEst1 * varScaled 4 ceSig := by
  decide

/-- **Independence inference massively overstates `ceEst1`'s accuracy:**
    `ρ̂²_indep(est1, sig) = 121/126 > 9/14 = ρ(est1, sig)²`.
    Cross-multiplied: `Cov(est1, est2)² > Var(sig)²`. -/
theorem ce_indep_overstates_est1 :
    varScaled 4 ceSig * varScaled 4 ceSig <
      covScaled 4 ceEst1 ceEst2 * covScaled 4 ceEst1 ceEst2 := by
  decide

/-- **Independence inference flips the ranking:**
    it claims `ρ̂²_indep(est1, sig) = 121/126 > 9/13 = ρ(est2, sig)²`
    (`ceEst1` beats `ceEst2`), even though `ceEst1` is strictly worse than `ceEst2`.
    Cross-multiplied: `Cov(est1, est2)² · Var(est2) > Var(est1) · Var(sig)²`. -/
theorem ce_indep_flips_ranking :
    varScaled 4 ceEst1 * (varScaled 4 ceSig * varScaled 4 ceSig) <
      (covScaled 4 ceEst1 ceEst2 * covScaled 4 ceEst1 ceEst2) * varScaled 4 ceEst2 := by
  decide

/-- **Combined counterexample headline:**
    Zero-mean signal and errors, zero signal-error correlation for both estimators,
    `ceEst1` strictly less accurate than `ceEst2`, yet the independence-based SNR
    inference produces a plausible (`< 1`) estimate that overstates `ceEst1` and
    falsely ranks `ceEst1` above `ceEst2`. -/
theorem ce_indep_overstates_and_flips_ranking :
    covScaled 4 ceErr1 ceSig = 0 ∧
    covScaled 4 ceErr2 ceSig = 0 ∧
    varScaled 4 ceErr2 < varScaled 4 ceErr1 ∧
    covScaled 4 ceEst1 ceEst2 * covScaled 4 ceEst1 ceEst2 <
      varScaled 4 ceEst1 * varScaled 4 ceSig ∧
    varScaled 4 ceSig * varScaled 4 ceSig <
      covScaled 4 ceEst1 ceEst2 * covScaled 4 ceEst1 ceEst2 ∧
    varScaled 4 ceEst1 * (varScaled 4 ceSig * varScaled 4 ceSig) <
      (covScaled 4 ceEst1 ceEst2 * covScaled 4 ceEst1 ceEst2) * varScaled 4 ceEst2 := by
  decide

#print axioms covScaled_estimates_decomp
#print axioms varScaled_estimate_decomp
#print axioms covScaled_estimates_of_uncorrelated
#print axioms indep_rhoSq_exact_of_uncorrelated
#print axioms ce_est1_truly_worse_than_est2
#print axioms ce_indep_plausible_below_one
#print axioms ce_indep_overstates_est1
#print axioms ce_indep_flips_ranking
#print axioms ce_indep_overstates_and_flips_ranking

end PathTubeIndependence
end PvsBQP
