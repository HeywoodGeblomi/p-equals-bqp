import CoprimeDensity

/-!
# `Stage3AmplifiedOpen` — CLOSED (distribution level)

`stage3_amplified : Stage3AmplifiedOpen`.  For a good base `a`, `N ≤ 2^w`, and ANY exact
`ctrlU a j` implementing controlled-`U_a^{2^j}` (`ImplementsCtrl … (mulInvPerm N a j w)`):
`K = 3 (log₂ N + 1)` INDEPENDENT runs (product law over `K` outcome strings) of the
`stage3_single_run` circuit with `S = 256 (log₂(24 L) + 1)` shots per test contain a run in
`KitSuccess` (hence, by `kitSuccess_factor`, a run whose decoded counts give a convergent of
`s/r` with `gcd(s, r) = 1`, and the good base splits `N`) with probability `≥ 2/3`.

Ingredients: total mass `1` of the circuit's outcome law (`law_mass`, from
`kitaev_composition` + `kitaev_joint_law` + `Σ_os bernProd = 1`); independent repetitions
`kssum_some_success` (`1 - (1 - p)^K`); `coprime_density` (`φ(r) ≥ r/(log₂ r + 1)`), giving the
single-run floor `p ≥ (5/6)/(log₂ N + 1)` (NOT a constant floor); `amplify_arith`.

NOT covered (Stage 4): realising the `K` runs as ONE circuit on fresh registers, a reversible
post-processing that sets an output bit, random base selection, uniformity in `N`, and the
concrete modular-exponentiation `ctrlU`.
-/

set_option linter.unusedSectionVars false

namespace PvsBQP
namespace Kitaev

open Lean.Grind Analytic RealEnc

section AmpAlg
variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F]
  [OrderedRing F]
attribute [local instance] Semiring.natCast Ring.intCast

theorem ssum_add : ∀ (n : Nat) (g h : List Bool → F),
    ssum n (fun os => g os + h os) = ssum n g + ssum n h
  | 0, _, _ => rfl
  | n + 1, g, h => by
    simp only [ssum]
    rw [ssum_add n (fun os => g (false :: os)) (fun os => h (false :: os)),
      ssum_add n (fun os => g (true :: os)) (fun os => h (true :: os))]
    grind

theorem kssum_congr (n : Nat) : ∀ (K : Nat) (g h : List (List Bool) → F),
    (∀ oss, g oss = h oss) → kssum n K g = kssum n K h
  | 0, g, h, H => H []
  | K + 1, g, h, H => by
    show ssum n _ = ssum n _
    exact ssum_congr n _ _ (fun os _ => kssum_congr n K _ _ (fun oss => H (os :: oss)))

theorem kssum_mul_left (n : Nat) (c : F) : ∀ (K : Nat) (g : List (List Bool) → F),
    kssum n K (fun oss => c * g oss) = c * kssum n K g
  | 0, _ => rfl
  | K + 1, g => by
    show ssum n _ = c * ssum n _
    rw [← ssum_mul_left]
    exact ssum_congr n _ _ (fun os _ => kssum_mul_left n c K (fun oss => g (os :: oss)))

theorem kssum_add (n : Nat) : ∀ (K : Nat) (g h : List (List Bool) → F),
    kssum n K (fun oss => g oss + h oss) = kssum n K g + kssum n K h
  | 0, _, _ => rfl
  | K + 1, g, h => by
    show ssum n _ = ssum n _ + ssum n _
    rw [← ssum_add]
    exact ssum_congr n _ _ (fun os _ =>
      kssum_add n K (fun oss => g (os :: oss)) (fun oss => h (os :: oss)))

theorem foldl_mul_eq (a : F) : ∀ xs : List F, xs.foldl (· * ·) a = a * xs.foldl (· * ·) 1
  | [] => by show a = a * 1; grind
  | x :: xs => by
    show xs.foldl (· * ·) (a * x) = a * xs.foldl (· * ·) (1 * x)
    rw [foldl_mul_eq (a * x) xs, foldl_mul_eq (1 * x) xs]; grind

theorem foldl_mul_cons (x : F) (xs : List F) :
    (x :: xs).foldl (· * ·) 1 = x * xs.foldl (· * ·) 1 := by
  show xs.foldl (· * ·) (1 * x) = _
  rw [foldl_mul_eq]; grind

theorem ind_not (P : Prop) : (ind (¬P) : F) = 1 - ind P := by
  by_cases h : P
  · rw [ind_neg (not_not_intro h), ind_pos h]; grind
  · rw [ind_pos h, ind_neg h]; grind

/-- **Independent repetitions (proved).**  For a law `L` on strings of length `n` with total
    mass `1` and success probability `p = Σ L·[Succ]`, `K` independent draws contain at least
    one success with probability `1 - (1 - p)^K`. -/
theorem kssum_some_success (n : Nat) (L : List Bool → F) (Succ : List Bool → Prop)
    (hmass : ssum n L = 1) : ∀ K : Nat,
    kssum n K (fun oss => (oss.map L).foldl (· * ·) 1 * ind (∃ os ∈ oss, Succ os)) =
      1 - (1 - ssum n (fun os => L os * ind (Succ os))) ^ K := by
  have hq : ssum n (fun os => L os * ind (¬ Succ os)) =
      1 - ssum n (fun os => L os * ind (Succ os)) := by
    have := ssum_add n (fun os => L os * ind (¬ Succ os)) (fun os => L os * ind (Succ os))
    rw [ssum_congr n _ L (fun os _ => by rw [ind_not]; grind), hmass] at this
    grind
  have hall : ∀ K : Nat, kssum n K (fun oss => (oss.map L).foldl (· * ·) 1 *
      ind (∀ os ∈ oss, ¬ Succ os)) = (1 - ssum n (fun os => L os * ind (Succ os))) ^ K := by
    intro K
    induction K with
    | zero =>
      show ([].map L).foldl (· * ·) 1 * ind (∀ os ∈ ([] : List (List Bool)), ¬ Succ os) = _
      rw [Semiring.pow_zero, ind_pos (by simp)]; simp; grind
    | succ K ih =>
      show ssum n _ = _
      rw [ssum_congr n _ (fun os => (L os * ind (¬ Succ os)) *
          kssum n K (fun oss => (oss.map L).foldl (· * ·) 1 * ind (∀ os ∈ oss, ¬ Succ os)))
          (fun os _ => by
            rw [← kssum_mul_left]
            apply kssum_congr; intro oss
            dsimp only
            rw [List.map_cons, foldl_mul_cons]
            have e : (∀ x ∈ os :: oss, ¬ Succ x) ↔ (¬ Succ os ∧ ∀ x ∈ oss, ¬ Succ x) :=
              List.forall_mem_cons
            rw [show (ind (∀ x ∈ os :: oss, ¬ Succ x) : F) = ind (¬ Succ os ∧ ∀ x ∈ oss, ¬ Succ x)
              from congrArg ind (propext e), ind_and]
            grind),
        ssum_mul_right, ih, hq, Semiring.pow_succ]
      grind
  have htot : ∀ K : Nat, kssum n K (fun oss => (oss.map L).foldl (· * ·) 1) = 1 := by
    intro K
    induction K with
    | zero => rfl
    | succ K ih =>
      show ssum n _ = _
      rw [ssum_congr n _ (fun os => L os * kssum n K (fun oss => (oss.map L).foldl (· * ·) 1))
          (fun os _ => by
            rw [← kssum_mul_left]
            apply kssum_congr; intro oss
            dsimp only
            rw [List.map_cons, foldl_mul_cons]),
        ih, ssum_congr n _ L (fun os _ => by grind), hmass]
  intro K
  have hsplit := kssum_add n K
    (fun oss => (oss.map L).foldl (· * ·) 1 * ind (∃ os ∈ oss, Succ os))
    (fun oss => (oss.map L).foldl (· * ·) 1 * ind (∀ os ∈ oss, ¬ Succ os))
  rw [kssum_congr n K _ (fun oss => (oss.map L).foldl (· * ·) 1) (fun oss => by
    by_cases h : ∃ os ∈ oss, Succ os
    · rw [ind_pos h, ind_neg (fun h2 => by obtain ⟨x, hx, hs⟩ := h; exact h2 x hx hs)]; grind
    · rw [ind_neg h, ind_pos (fun x hx hs => h ⟨x, hx, hs⟩)]; grind), htot, hall] at hsplit
  grind

theorem ssum_bern_one (T : TrigModel F) (r s : Nat) : ∀ ts : List (Nat × Bool),
    ssum ts.length (fun os => bernProd T r s ts os) = 1
  | [] => bernProd_nil T r s []
  | t :: ts => by
    show ssum ts.length _ + ssum ts.length _ = _
    simp only [bernProd_cons']
    simp only [Bool.false_eq_true, ite_false, ite_true]
    rw [ssum_mul_left, ssum_mul_left, ssum_bern_one T r s ts]
    grind

theorem fsum_one (k : Nat) : fsum (fun _ => (1 : F)) k = (k : F) := by
  induction k with
  | zero => simp only [fsum]; rw [Semiring.natCast_zero]
  | succ k ih => simp only [fsum]; rw [ih, Semiring.natCast_succ]

theorem inv_pos_of_nat {r : Nat} (hr : 0 < r) : (0 : F) < (r : F)⁻¹ :=
  (Field.IsOrdered.inv_pos_iff (a := (r : F))).mpr (OrderedRing.pos_natCast_of_pos r hr)

/-- Per-string law of the composed circuit (from `kitaev_composition` + `kitaev_joint_law`). -/
theorem law_eq (T : TrigModel F) {m : Nat} (gsOf : Nat → List (QGate (m + 1)))
    (πinv : Bits m → Bits m) (x₁ : Bits m) (r : Nat)
    (hinj : ∀ x y, πinv x = πinv y → x = y) (hr0 : 0 < r)
    (hord : ∀ k, 0 < k → k < r → Nat.repeat πinv k x₁ ≠ x₁) (hrep : Nat.repeat πinv r x₁ = x₁)
    (ts : List (Nat × Bool)) (hU : ∀ p ∈ ts, ImplementsCtrl (gsOf p.1) (powInv πinv p.1))
    (os : List Bool) (hl : os.length = ts.length) :
    ((branchWeightK ts.length os
        (evalQGates (buildK gsOf ts) (inputK ts.length (CState.basis x₁))) : Nat) : F) /
      (((2 ^ (evalQGates (buildK gsOf ts) (inputK ts.length (CState.basis x₁))).hadamards : Nat))
        : F) = (1 / (r : F)) * fsum (fun s => bernProd T r s ts os) r := by
  rw [kitaev_composition gsOf πinv ts hU os hl (CState.basis x₁),
    buildK_hadamards gsOf πinv ts hU os hl (CState.basis x₁)]
  have hJ : (cNormSqState (branchState πinv ts os (CState.basis x₁)) : F) /
      ((2 ^ (branchState πinv ts os (CState.basis x₁)).hadamards : Nat) : F) =
      (1 / (r : F)) * ((List.range r).map fun s => bernProd T r s ts os).foldl (· + ·) 0 :=
    kitaev_joint_law T m πinv x₁ r hinj hr0 hord hrep ts os hl
  rw [hJ, foldl_range_eq]

/-- **Total mass `1` (proved).** -/
theorem law_mass (T : TrigModel F) {m : Nat} (gsOf : Nat → List (QGate (m + 1)))
    (πinv : Bits m → Bits m) (x₁ : Bits m) (r : Nat)
    (hinj : ∀ x y, πinv x = πinv y → x = y) (hr0 : 0 < r)
    (hord : ∀ k, 0 < k → k < r → Nat.repeat πinv k x₁ ≠ x₁) (hrep : Nat.repeat πinv r x₁ = x₁)
    (ts : List (Nat × Bool)) (hU : ∀ p ∈ ts, ImplementsCtrl (gsOf p.1) (powInv πinv p.1)) :
    ssum ts.length (fun os =>
      ((branchWeightK ts.length os
        (evalQGates (buildK gsOf ts) (inputK ts.length (CState.basis x₁))) : Nat) : F) /
      (((2 ^ (evalQGates (buildK gsOf ts) (inputK ts.length (CState.basis x₁))).hadamards : Nat))
        : F)) = 1 := by
  rw [ssum_congr ts.length _ _ (fun os hl =>
    law_eq T gsOf πinv x₁ r hinj hr0 hord hrep ts hU os hl), ssum_mul_left, ssum_fsum,
    fsum_congr (g := fun _ => (1 : F)) (fun s _ => ssum_bern_one T r s ts), fsum_one]
  have := inv_pos_of_nat (F := F) hr0
  have h0 : (r : F) ≠ 0 := by
    have := OrderedRing.pos_natCast_of_pos (R := F) r hr0; grind
  rw [Field.div_eq_mul_inv (α := F)]
  have := Field.inv_mul_cancel h0
  grind

theorem law_nonneg (a b : Nat) : (0 : F) ≤ (a : F) / ((2 ^ b : Nat) : F) := by
  rw [Field.div_eq_mul_inv (α := F)]
  have h1 := inv_pos_of_nat (F := F) (r := 2 ^ b) (Nat.two_pow_pos b)
  exact OrderedRing.mul_nonneg OrderedRing.natCast_nonneg (by grind)

theorem fsum_ind_cast (P : Nat → Prop) [DecidablePred P] : ∀ k,
    fsum (fun s => (ind (P s) : F)) k = ((Totient.cnt (fun s => decide (P s)) k : Nat) : F)
  | 0 => by simp only [fsum, Totient.cnt]; rw [Semiring.natCast_zero]
  | k + 1 => by
    simp only [fsum, Totient.cnt]
    rw [fsum_ind_cast P k, Semiring.natCast_add]
    by_cases h : P k
    · rw [ind_pos h]; simp [h]; rw [Semiring.natCast_one]
    · rw [ind_neg h]; simp [h]; rw [Semiring.natCast_zero]

end AmpAlg

section Amplified
attribute [local instance] Semiring.natCast Ring.intCast

/-- **`Stage3AmplifiedOpen` (proved).**  `K = 3 (log₂ N + 1)` independent runs of the
    `stage3_single_run` circuit, `S = 256 (log₂(24 L) + 1)` shots per test: some run lands in
    `KitSuccess` with probability `≥ 2/3`. -/
theorem stage3_amplified : Stage3AmplifiedOpen := by
  intro F _ _ _ _ _ _ T N a w hN hNw hg ctrlU hU
  refine ⟨256 * (Nat.log2 (24 * numLevels N) + 1), 3 * (Nat.log2 N + 1), Nat.le_refl _,
    Nat.le_refl _, ?_⟩
  generalize hμ : Nat.log2 (24 * numLevels N) + 1 = μ
  have hL : 24 * numLevels N ≤ 2 ^ μ := by
    rw [← hμ]; exact Nat.le_of_lt Nat.lt_log2_self
  generalize hS : 256 * μ = S
  generalize hK : 3 * (Nat.log2 N + 1) = K
  have hcop : Nat.Coprime a N := hg.1
  obtain ⟨o1, oN, _, _⟩ := ord_spec hN hcop
  have hord := mulInv_order hN hNw hcop
  have hU' : ∀ p ∈ kitSched S (numLevels N),
      ImplementsCtrl ((fun k => ctrlU a (Nat.log2 k)) p.1) (powInv (mulInvPerm N a 0 w) p.1) := by
    intro p hp
    obtain ⟨j, hj⟩ := mem_kitBlocks 0 _ p (mem_schedTs S _ p hp)
    show ImplementsCtrl (ctrlU a (Nat.log2 p.1)) (powInv (mulInvPerm N a 0 w) p.1)
    rw [hj, Nat.log2_two_pow, ← mulInvPerm_eq_powInv hNw]
    exact hU j
  have hmass : ssum (kitSched S (numLevels N)).length (runLaw (F := F) N a w S ctrlU) = 1 :=
    law_mass T _ _ _ _ (mulInvPerm_inj hN hNw hcop) o1 hord.1 hord.2 _ hU'
  rw [kssum_some_success _ _ _ hmass K]
  -- single-run success probability
  generalize hp : ssum (kitSched S (numLevels N)).length (fun os =>
    runLaw (F := F) N a w S ctrlU os * ind (KitSuccess T (ord a N) S (numLevels N) os)) = p
  have h1 := (stage3_single_run T hN hNw hg ctrlU hU S μ hL (by omega)).1
  have h1' : (5 / 6 : F) * ((1 / (ord a N : F)) *
      fsum (fun s => (ind (0 < s ∧ Nat.gcd s (ord a N) = 1) : F)) (ord a N)) ≤ p := by
    rw [← hp]; exact h1
  rw [fsum_ind_cast] at h1'
  generalize hc : Totient.cnt (fun s => decide (0 < s ∧ Nat.gcd s (ord a N) = 1)) (ord a N) = c
    at h1'
  have hr2 : 2 ≤ ord a N := by have := hg.2.1; omega
  have hcd := coprime_density (ord a N) hr2
  rw [Totient.filter_length_eq, hc] at hcd
  have hcr : c ≤ ord a N := hc ▸ Totient.cnt_le _ _
  have hlog : Nat.log2 (ord a N) ≤ Nat.log2 N :=
    (Nat.le_log2 (by omega)).mpr (Nat.le_trans (Nat.log2_self_le (by omega)) oN)
  have h3 : 3 * ord a N ≤ K * c := by
    rw [← hK]
    have := Nat.mul_le_mul_right c (by omega : Nat.log2 (ord a N) + 1 ≤ Nat.log2 N + 1)
    have := Nat.mul_le_mul_left 3 (Nat.le_trans hcd this)
    rw [Nat.mul_assoc]; exact this
  -- move to `F`
  have h3F : 3 * (ord a N : F) ≤ (K : F) * (c : F) := by
    have := OrderedRing.natCast_le_natCast_of_le (R := F) _ _ h3
    rw [Semiring.natCast_mul, Semiring.natCast_mul] at this
    rwa [show ((3 : Nat) : F) = 3 from Semiring.natCast_eq_ofNat 3] at this
  have hcrF : (c : F) ≤ (ord a N : F) := OrderedRing.natCast_le_natCast_of_le _ _ hcr
  have hRpos : (0 : F) < (ord a N : F) := OrderedRing.pos_natCast_of_pos _ (by omega)
  have hRinv := inv_pos_of_nat (F := F) (r := ord a N) (by omega)
  have hRR : (ord a N : F)⁻¹ * (ord a N : F) = 1 := Field.inv_mul_cancel (by grind)
  have hc0 : (0 : F) ≤ (c : F) := OrderedRing.natCast_nonneg
  generalize hx : (5 / 6 : F) * ((1 / (ord a N : F)) * (c : F)) = x at h1'
  rw [show (1 / (ord a N : F)) = (ord a N : F)⁻¹ from by
    rw [Field.div_eq_mul_inv (α := F), Semiring.one_mul]] at hx
  have hx0 : 0 ≤ x := by
    rw [← hx]; exact OrderedRing.mul_nonneg (by grind) (OrderedRing.mul_nonneg (by grind) hc0)
  have hx1 : x ≤ 1 := by
    have := OrderedRing.mul_le_mul_of_nonneg_left hcrF (Std.le_of_lt hRinv)
    rw [← hx]; grind
  have hKx : 2 ≤ (K : F) * x := by
    have := OrderedRing.mul_le_mul_of_nonneg_left h3F (Std.le_of_lt hRinv)
    rw [← hx]
    have e : (ord a N : F)⁻¹ * (3 * (ord a N : F)) = 3 := by grind
    rw [e] at this
    grind
  have hamp := amplify_arith hx0 hx1 K hKx
  -- `p ≤ 1`
  have hp1 : p ≤ 1 := by
    rw [← hp, ← hmass]
    refine ssum_le _ _ _ (fun os _ => ?_)
    have h0 : (0 : F) ≤ runLaw (F := F) N a w S ctrlU os := law_nonneg _ _
    have := OrderedRing.mul_le_mul_of_nonneg_left (ind_le_one (F := F)
      (KitSuccess T (ord a N) S (numLevels N) os)) h0
    grind
  have hpow : (1 - p) ^ K ≤ (1 - x) ^ K := hpow_le_pow (by grind) (by grind) K
  grind

end Amplified

end Kitaev
end PvsBQP
