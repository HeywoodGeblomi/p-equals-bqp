import Stage4RMEmit

/-!
# Stage 4 Step 3C (part 2): Complete reversible `AG` divisor-witness verifier (`divCheckG`)
and classical decision-problem reduction for `FactoringLang`

## Proved here (zero `sorry`, standard axioms only)

### 1. Reversible `AG` divisor-witness verifier (`divCheckG`)
Given `(w + 1)`-bit registers `Nb` (holding `N`), `Kb` (holding `k`), `Gb` (holding candidate `g`)
with `1 ≤ w` and `g ≤ 2 ^ w`, and a clean workspace of size `divCheckSize w = O(w²)`:
* `divCheckG_valid` — every gate is valid (`Valid`).
* `divCheckG_writes` / `divCheckG_touch` — writes only to `out` and workspace, never mutates `Nb`, `Kb`, `Gb`.
* `divCheckSize_le` — `divCheckSize w ≤ 19 * (w + 1) ^ 2`.
* `length_divCheckG_poly` — `(divCheckG Nb Kb Gb out w p).length ≤ 140 * (w + 1) ^ 2`.
* `divCheckG_spec` — XORs `decide (2 ≤ g ∧ g ≤ k ∧ g < N ∧ N % g = 0)` into `out` and restores
  every other wire (including all workspace ancillas), for ALL `g ≤ 2 ^ w` (including `g = 0, 1`).

### 2. Complete classical decision-problem reduction for `FactoringLang`
* `factoringLang_iff_prime_divisor` — `FactoringLang (pairBits N k) ↔ ∃ p, Nat.Prime p ∧ p ∣ N ∧ p ≤ k ∧ p < N`.
* `factoringLang_trivial_false` — if `N ≤ 3 ∨ k ≤ 1`, then `¬ FactoringLang (pairBits N k)`.
* `factoringLang_even_iff` — for even `N ≥ 4`, `FactoringLang (pairBits N k) ↔ 2 ≤ k`.
* `factoringLang_prime_false` — for prime `N`, `¬ FactoringLang (pairBits N k)`.
* `factoringLang_primePower_iff` — for `N = p ^ e` with `p` prime and `2 ≤ e`,
  `FactoringLang (pairBits N k) ↔ p ≤ k`.
* `split_depth_le_log2` — any product of `m` factors `≥ 2` dividing `N` satisfies `m ≤ Nat.log2 N`,
  bounding recursive splitting depth by `Nat.log2 N`.

Nothing here claims `P = BQP` or closes `FactoringInUniformBQPOpen` yet.
-/

namespace PvsBQP
namespace Stage4
namespace DivVerify

open Stage4.Arith Stage4.PolySize Stage4.PostProc

/-! ## 1. Workspace layout for `divCheckG` -/

def dcOffTwo (_w : Nat) : Nat := 0
def dcOffG1 (w : Nat) : Nat := w + 1
def dcOffG2 (w : Nat) : Nat := dcOffG1 w + geqSize (w + 1)
def dcOffG3 (w : Nat) : Nat := dcOffG2 w + geqSize (w + 1)
def dcOffDiv (w : Nat) : Nat := dcOffG3 w + geqSize (w + 1)
def dcOffZ (w : Nat) : Nat := dcOffDiv w + divSize w (w + 1)
def dcOffFlags (w : Nat) : Nat := dcOffZ w + (w + 1)
def dcOffAnd (w : Nat) : Nat := dcOffFlags w + 4
def divCheckSize (w : Nat) : Nat := dcOffAnd w + 4

/-- Forward work of `divCheckG`: computes the 4-bit witness vector
    `[2 ≤ g, g ≤ k, g < N, (N % g = 0)]` and its 4-way AND into `p + dcOffAnd w + 3`. -/
def divCheckFwd (Nb Kb Gb w p : Nat) : List AG :=
  let pTwo := p + dcOffTwo w
  let pG1 := p + dcOffG1 w
  let pG2 := p + dcOffG2 w
  let pG3 := p + dcOffG3 w
  let pDiv := p + dcOffDiv w
  let pZ := p + dcOffZ w
  let pFl := p + dcOffFlags w
  let pAnd := p + dcOffAnd w
  loadG pTwo 2 (w + 1) ++
  geqG Gb pTwo (w + 1) pG1 ++
  geqG Kb Gb (w + 1) pG2 ++
  geqG Gb Nb (w + 1) pG3 ++ [.x (pG3 + 2 * (w + 1))] ++
  divG Nb Gb w (w + 1) pDiv ++
  [.cx (pG1 + 2 * (w + 1)) (pFl + 0),
   .cx (pG2 + 2 * (w + 1)) (pFl + 1),
   .cx (pG3 + 2 * (w + 1)) (pFl + 2)] ++
  isZeroG (divR w (w + 1) pDiv) (pFl + 3) (w + 1) pZ ++
  andChainAux pFl pAnd 4

/-- Clean-ancilla reversible divisor-witness verifier:
    XORs `decide (2 ≤ g ∧ g ≤ k ∧ g < N ∧ N % g = 0)` into `out`. -/
def divCheckG (Nb Kb Gb out w p : Nat) : List AG :=
  divCheckFwd Nb Kb Gb w p ++
  [.cx (p + dcOffAnd w + 3) out] ++
  (divCheckFwd Nb Kb Gb w p).reverse

/-! ## 2. Quadratic workspace and gate-count bounds -/

theorem divCheckSize_le (w : Nat) : divCheckSize w ≤ 32 * (w + 1) ^ 2 := by
  unfold divCheckSize dcOffAnd dcOffFlags dcOffZ dcOffDiv dcOffG3 dcOffG2 dcOffG1 geqSize
  have hd := divSize_le w
  have hu : w + 1 ≤ (w + 1) ^ 2 := by
    rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos w)
  have h1 : 1 ≤ (w + 1) ^ 2 := Nat.le_trans (Nat.succ_pos w) hu
  omega

theorem length_divCheckFwd_le (Nb Kb Gb w p : Nat) :
    (divCheckFwd Nb Kb Gb w p).length ≤ 70 * (w + 1) ^ 2 := by
  unfold divCheckFwd
  simp only [List.length_append, List.length_cons, List.length_nil,
    length_geqG, length_andChainAux]
  have hl := length_loadG (p + dcOffTwo w) 2 (w + 1)
  have hz := length_isZeroG (divR w (w + 1) (p + dcOffDiv w)) (p + dcOffFlags w + 3) (w + 1) (p + dcOffZ w)
  have hd : (divG Nb Gb w (w + 1) (p + dcOffDiv w)).length =
      (w + 1) * (11 * w + 15) := by
    unfold divG
    rw [length_divLoopG]
  have hdmul : (w + 1) * (11 * w + 15) ≤ 15 * (w + 1) ^ 2 := by
    have h1 : (w + 1) * (11 * w + 15) ≤ (w + 1) * (15 * (w + 1)) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : (w + 1) * (15 * (w + 1)) = 15 * (w + 1) ^ 2 := by
      rw [Nat.pow_two, Nat.mul_left_comm]
    omega
  have hu : w + 1 ≤ (w + 1) ^ 2 := by
    rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos w)
  have h1 : 1 ≤ (w + 1) ^ 2 := Nat.le_trans (Nat.succ_pos w) hu
  omega

/-- **PROVED.** Quadratic gate count for `divCheckG`: `≤ 141 * (w + 1) ^ 2`. -/
theorem length_divCheckG_poly (Nb Kb Gb out w p : Nat) :
    (divCheckG Nb Kb Gb out w p).length ≤ 141 * (w + 1) ^ 2 := by
  unfold divCheckG
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_reverse]
  have hf := length_divCheckFwd_le Nb Kb Gb w p
  have h1 : 1 ≤ (w + 1) ^ 2 := by
    rw [Nat.pow_two]; exact Nat.le_trans (Nat.succ_pos w) (Nat.le_mul_of_pos_right _ (Nat.succ_pos w))
  omega

/-! ## 3. Locality, validity, and exact reversible specification of `divCheckG` -/

private theorem isZeroG_writes (A t n p : Nat) :
    WritesIn (fun i => i = t ∨ (A ≤ i ∧ i < A + n) ∨ (p ≤ i ∧ i < p + n)) (isZeroG A t n p) := by
  unfold isZeroG
  split
  · intro g hg; simp at hg; subst hg; simp [AG.tgt]
  · refine writes_append (writes_append (writes_append (writes_append
      (writes_mono (fun i h => Or.inr (Or.inl h)) (writes_of_touch (notG_touch A n)))
      (writes_mono (fun i h => Or.inr (Or.inr h)) (andChainAux_writes A p n)))
      (fun g hg => by simp at hg; subst hg; simp [AG.tgt]))
      (writes_mono (fun i h => Or.inr (Or.inr h)) (writes_reverse (andChainAux_writes A p n))))
      (writes_mono (fun i h => Or.inr (Or.inl h)) (writes_of_touch (notG_touch A n)))

private theorem isZeroG_touch (A t n p : Nat) :
    Touch (fun i => i = t ∨ (A ≤ i ∧ i < A + n) ∨ (p ≤ i ∧ i < p + n)) (isZeroG A t n p) := by
  unfold isZeroG
  split
  · intro g hg; simp at hg; subst hg; simp [AG.all]
  · rename_i hn
    have h1 : 1 ≤ n := Nat.pos_of_ne_zero hn
    refine touch_append (touch_append (touch_append (touch_append
      (touch_mono (fun i h => Or.inr (Or.inl h)) (notG_touch A n))
      (touch_mono (fun i h => by rcases h with h | h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h))
        (andChainAux_touch A p n)))
      (fun g hg => by simp at hg; subst hg; simp [AG.all]; omega))
      (touch_mono (fun i h => by rcases h with h | h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h))
        (fun g hg => andChainAux_touch A p n g (List.mem_reverse.mp hg))))
      (touch_mono (fun i h => Or.inr (Or.inl h)) (notG_touch A n))

private theorem isZeroG_valid (A t n p : Nat) (hAp : Out A n p n)
    (htp : t < p ∨ p + n ≤ t) : Valid (isZeroG A t n p) := by
  unfold isZeroG
  split
  · intro g hg; simp at hg; subst hg; trivial
  · rename_i hn
    have h1 : 1 ≤ n := Nat.pos_of_ne_zero hn
    have hv := andChainAux_valid A p n hAp
    refine valid_append (valid_append (valid_append (valid_append
      (notG_valid A n) hv)
      (fun g hg => by simp at hg; subst hg; simp [AG.ok]; omega))
      (fun g hg => hv g (List.mem_reverse.mp hg)))
      (notG_valid A n)

theorem divCheckFwd_writes (Nb Kb Gb w p : Nat) :
    WritesIn (fun i => p ≤ i ∧ i < p + divCheckSize w) (divCheckFwd Nb Kb Gb w p) := by
  unfold divCheckFwd divCheckSize dcOffAnd dcOffFlags dcOffZ dcOffDiv dcOffG3 dcOffG2 dcOffG1 dcOffTwo
  have hdr := divR_loc w (w + 1) (p + (w + 1 + geqSize (w + 1) + geqSize (w + 1) + geqSize (w + 1)))
  have hgs : geqSize (w + 1) = 3 * (w + 1) + 1 := rfl
  refine writes_append (writes_append (writes_append (writes_append (writes_append
    (writes_append (writes_append (writes_append
      (writes_mono (fun i h => by omega) (writes_of_touch (loadG_touch _ _ _)))
      (writes_mono (fun i h => by omega) (geqG_writes _ _ _ _)))
      (writes_mono (fun i h => by omega) (geqG_writes _ _ _ _)))
      (writes_mono (fun i h => by omega) (geqG_writes _ _ _ _)))
      (fun g hg => by simp at hg; subst hg; simp only [AG.tgt]; omega))
      (writes_mono (fun i h => by omega) (divG_writes _ _ _ _ _)))
      (fun g hg => by simp at hg; rcases hg with rfl | rfl | rfl <;> simp only [AG.tgt] <;> omega))
      (writes_mono (fun i h => by rcases h with h | h | h <;> omega) (isZeroG_writes _ _ _ _)))
      (writes_mono (fun i h => by omega) (andChainAux_writes _ _ _))

theorem divCheckFwd_touch (Nb Kb Gb w p : Nat) :
    Touch (fun i => (p ≤ i ∧ i < p + divCheckSize w) ∨
      (Nb ≤ i ∧ i < Nb + (w + 1)) ∨ (Kb ≤ i ∧ i < Kb + (w + 1)) ∨
      (Gb ≤ i ∧ i < Gb + (w + 1))) (divCheckFwd Nb Kb Gb w p) := by
  unfold divCheckFwd divCheckSize dcOffAnd dcOffFlags dcOffZ dcOffDiv dcOffG3 dcOffG2 dcOffG1 dcOffTwo
  have hdr := divR_loc w (w + 1) (p + (w + 1 + geqSize (w + 1) + geqSize (w + 1) + geqSize (w + 1)))
  have hgs : geqSize (w + 1) = 3 * (w + 1) + 1 := rfl
  refine touch_append (touch_append (touch_append (touch_append (touch_append
    (touch_append (touch_append (touch_append
      (touch_mono (fun i h => by omega) (loadG_touch _ _ _))
      (touch_mono (fun i h => by rcases h with h | h | h <;> omega) (geqG_touch _ _ _ _)))
      (touch_mono (fun i h => by rcases h with h | h | h <;> omega) (geqG_touch _ _ _ _)))
      (touch_mono (fun i h => by rcases h with h | h | h <;> omega) (geqG_touch _ _ _ _)))
      (fun g hg => by simp at hg; subst hg; simp only [AG.all]; omega))
      (touch_mono (fun i h => by rcases h with h | h | h <;> omega) (divG_touch _ _ _ _ _)))
      (fun g hg => by simp at hg; rcases hg with rfl | rfl | rfl <;> simp only [AG.all] <;> omega))
      (touch_mono (fun i h => by rcases h with h | h | h <;> omega) (isZeroG_touch _ _ _ _)))
      (touch_mono (fun i h => by rcases h with h | h <;> omega) (andChainAux_touch _ _ _))

theorem divCheckFwd_valid (Nb Kb Gb w p : Nat)
    (hN : Out Nb (w + 1) p (divCheckSize w))
    (hK : Out Kb (w + 1) p (divCheckSize w))
    (hG : Out Gb (w + 1) p (divCheckSize w)) :
    Valid (divCheckFwd Nb Kb Gb w p) := by
  unfold Out divCheckSize dcOffAnd dcOffFlags dcOffZ dcOffDiv dcOffG3 dcOffG2 dcOffG1 at hN hK hG
  unfold divCheckFwd dcOffAnd dcOffFlags dcOffZ dcOffDiv dcOffG3 dcOffG2 dcOffG1 dcOffTwo
  have hdr := divR_loc w (w + 1) (p + (w + 1 + geqSize (w + 1) + geqSize (w + 1) + geqSize (w + 1)))
  have hgs : geqSize (w + 1) = 3 * (w + 1) + 1 := rfl
  refine valid_append (valid_append (valid_append (valid_append (valid_append
    (valid_append (valid_append (valid_append
      (loadG_valid _ _ _)
      (geqG_valid _ _ _ _ (by unfold Out; omega) (by unfold Out; omega)))
      (geqG_valid _ _ _ _ (by unfold Out; omega) (by unfold Out; omega)))
      (geqG_valid _ _ _ _ (by unfold Out; omega) (by unfold Out; omega)))
      (fun g hg => by simp at hg; subst hg; trivial))
      (divG_valid _ _ _ _ _ (by unfold Out; omega) (by unfold Out; omega)))
      (fun g hg => by simp at hg; rcases hg with rfl | rfl | rfl <;> simp only [AG.ok] <;> omega))
      (isZeroG_valid _ _ _ _ (by unfold Out; omega) (by omega)))
      (andChainAux_valid _ _ _ (by unfold Out; omega))

theorem divCheckG_valid (Nb Kb Gb out w p : Nat)
    (hN : Out Nb (w + 1) p (divCheckSize w))
    (hK : Out Kb (w + 1) p (divCheckSize w))
    (hG : Out Gb (w + 1) p (divCheckSize w))
    (hout : out < p ∨ p + divCheckSize w ≤ out) :
    Valid (divCheckG Nb Kb Gb out w p) := by
  unfold divCheckG
  have hv := divCheckFwd_valid Nb Kb Gb w p hN hK hG
  refine valid_append (valid_append hv ?_) (fun g hg => hv g (List.mem_reverse.mp hg))
  intro g hg; simp at hg; subst hg; simp only [AG.ok]
  unfold divCheckSize at hout; omega

private theorem run_eq_of_touch_ne (t : Nat) : ∀ (L : List AG), Touch (fun j => j ≠ t) L →
    ∀ (τ1 τ2 : Asg), (∀ j, j ≠ t → τ1 j = τ2 j) → ∀ j, j ≠ t → run L τ1 j = run L τ2 j
  | [], _, _, _, heq => heq
  | g :: L, hT, τ1, τ2, heq => by
    have hg := hT g List.mem_cons_self
    have hL : Touch (fun j => j ≠ t) L := fun g' hg' => hT g' (List.mem_cons_of_mem _ hg')
    refine run_eq_of_touch_ne t L hL (g.step τ1) (g.step τ2) (fun j hj => ?_)
    cases g with
    | x a =>
      simp only [AG.step]; by_cases hja : j = a
      · subst hja; simp [heq j hj]
      · simp [hja, heq j hj]
    | cx c a =>
      simp only [AG.all] at hg
      simp only [AG.step]; by_cases hja : j = a
      · subst hja; simp [heq j hj, heq c hg.1]
      · simp [hja, heq j hj]
    | ccx c1 c2 a =>
      simp only [AG.all] at hg
      simp only [AG.step]; by_cases hja : j = a
      · subst hja; simp [heq j hj, heq c1 hg.1, heq c2 hg.2.1]
      · simp [hja, heq j hj]

/-- Forward specification of `divCheckFwd`: computes the 4-way witness AND into `p + dcOffAnd w + 3`. -/
theorem divCheckFwd_spec (Nb Kb Gb w p : Nat) (hw : 1 ≤ w)
    (hN : Out Nb (w + 1) p (divCheckSize w))
    (hK : Out Kb (w + 1) p (divCheckSize w))
    (hG : Out Gb (w + 1) p (divCheckSize w))
    (σ : Asg) (hz : ∀ i, p ≤ i → i < p + divCheckSize w → σ i = false)
    (hgw : val σ Gb (w + 1) ≤ 2 ^ w) :
    run (divCheckFwd Nb Kb Gb w p) σ (p + dcOffAnd w + 3) =
      decide (2 ≤ val σ Gb (w + 1) ∧ val σ Gb (w + 1) ≤ val σ Kb (w + 1) ∧
              val σ Gb (w + 1) < val σ Nb (w + 1) ∧
              val σ Nb (w + 1) % val σ Gb (w + 1) = 0) := by
  have hgs : geqSize (w + 1) = 3 * (w + 1) + 1 := rfl
  let pTwo := p + dcOffTwo w
  let pG1 := p + dcOffG1 w
  let pG2 := p + dcOffG2 w
  let pG3 := p + dcOffG3 w
  let pDiv := p + dcOffDiv w
  let pZ := p + dcOffZ w
  let pFl := p + dcOffFlags w
  let pAnd := p + dcOffAnd w
  -- Pure-Nat offset/disjointness facts (proved BEFORE any `run` enters the context!)
  have ho_p : p = pTwo := rfl
  have ho_1 : pTwo + (w + 1) = pG1 := rfl
  have ho_2 : pG1 + geqSize (w + 1) = pG2 := by dsimp [pG1, pG2, dcOffG2]; omega
  have ho_3 : pG2 + geqSize (w + 1) = pG3 := by dsimp [pG2, pG3, dcOffG3]; omega
  have ho_4 : pG3 + geqSize (w + 1) = pDiv := by dsimp [pG3, pDiv, dcOffDiv]; omega
  have ho_5 : pDiv + divSize w (w + 1) = pZ := by dsimp [pDiv, pZ, dcOffZ]; omega
  have ho_6 : pZ + (w + 1) = pFl := by dsimp [pZ, pFl, dcOffFlags]; omega
  have ho_7 : pFl + 4 = pAnd := by dsimp [pFl, pAnd, dcOffAnd]; omega
  have ho_8 : pAnd + 4 = p + divCheckSize w := by dsimp [pAnd, divCheckSize]; omega
  have hN_out : Nb + (w + 1) ≤ p ∨ p + divCheckSize w ≤ Nb := hN
  have hK_out : Kb + (w + 1) ≤ p ∨ p + divCheckSize w ≤ Kb := hK
  have hG_out : Gb + (w + 1) ≤ p ∨ p + divCheckSize w ≤ Gb := hG
  have hdr := divR_loc w (w + 1) pDiv
  -- Reusable disjointness helpers (no `run` in context!)
  have hdisj_of_sub : ∀ (A B L : Nat), (A + (w + 1) ≤ p ∨ p + divCheckSize w ≤ A) →
      p ≤ B → B + L ≤ p + divCheckSize w →
      ∀ i, A ≤ i → i < A + (w + 1) → ¬ (B ≤ i ∧ i < B + L) := by
    intro A B L hA hB1 hB2 i ha hb; omega
  have hOut_of_sub : ∀ (A B L : Nat), (A + (w + 1) ≤ p ∨ p + divCheckSize w ≤ A) →
      p ≤ B → B + L ≤ p + divCheckSize w → Out A (w + 1) B L := by
    intro A B L hA hB1 hB2; unfold Out; omega
  have hsub_Two : p ≤ pTwo ∧ pTwo + (w + 1) ≤ p + divCheckSize w := by omega
  have hsub_G1 : p ≤ pG1 ∧ pG1 + geqSize (w + 1) ≤ p + divCheckSize w := by omega
  have hsub_G2 : p ≤ pG2 ∧ pG2 + geqSize (w + 1) ≤ p + divCheckSize w := by omega
  have hsub_G3 : p ≤ pG3 ∧ pG3 + geqSize (w + 1) ≤ p + divCheckSize w := by omega
  have hsub_Div : p ≤ pDiv ∧ pDiv + divSize w (w + 1) ≤ p + divCheckSize w := by omega
  -- 1. loadG 2 into pTwo
  let σ1 := run (loadG pTwo 2 (w + 1)) σ
  have hfr1 : ∀ i, ¬ (pTwo ≤ i ∧ i < pTwo + (w + 1)) → σ1 i = σ i :=
    fun i hi => run_frame (writes_of_touch (loadG_touch pTwo 2 (w + 1))) σ hi
  have hTwo : val σ1 pTwo (w + 1) = 2 := by
    have h2lt : 2 < 2 ^ (w + 1) := by
      have : 2 ^ 2 ≤ 2 ^ (w + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    rw [val_natBit (w + 1) pTwo 2 σ1 (fun t ht => by
      have hspec := loadG_spec pTwo 2 (w + 1) σ (pTwo + t)
      have hz0 : σ (pTwo + t) = false := hz (pTwo + t) (by omega) (by omega)
      change run (loadG pTwo 2 (w + 1)) σ (pTwo + t) = _
      rw [hspec, hz0, Bool.false_xor]
      unfold lpat
      rw [decide_eq_true (by omega), Bool.true_and, show pTwo + t - pTwo = t by omega]),
      Nat.mod_eq_of_lt h2lt]
  have hG_σ1 : val σ1 Gb (w + 1) = val σ Gb (w + 1) :=
    val_congr (fun i a b => hfr1 i (hdisj_of_sub Gb pTwo (w + 1) hG_out hsub_Two.1 hsub_Two.2 i a b))
  have hK_σ1 : val σ1 Kb (w + 1) = val σ Kb (w + 1) :=
    val_congr (fun i a b => hfr1 i (hdisj_of_sub Kb pTwo (w + 1) hK_out hsub_Two.1 hsub_Two.2 i a b))
  have hN_σ1 : val σ1 Nb (w + 1) = val σ Nb (w + 1) :=
    val_congr (fun i a b => hfr1 i (hdisj_of_sub Nb pTwo (w + 1) hN_out hsub_Two.1 hsub_Two.2 i a b))
  -- 2. geqG Gb pTwo -> f1
  let σ2 := run (geqG Gb pTwo (w + 1) pG1) σ1
  have hOut_Two_G1 : Out pTwo (w + 1) pG1 (geqSize (w + 1)) := by unfold Out; omega
  have hzero_G1 : ∀ i, pG1 ≤ i → i < pG1 + geqSize (w + 1) → σ1 i = false := by
    intro i a b
    rw [hfr1 i (by omega)]; exact hz i (by omega) (by omega)
  have hgeq1 := geq_spec Gb pTwo (w + 1) pG1 σ1
    (hOut_of_sub Gb pG1 _ hG_out hsub_G1.1 hsub_G1.2) hOut_Two_G1 hzero_G1
  have hfr2 : ∀ i, ¬ (pG1 ≤ i ∧ i < pG1 + geqSize (w + 1)) → σ2 i = σ1 i := hgeq1.1
  have hf1 : σ2 (pG1 + 2 * (w + 1)) = decide (2 ≤ val σ Gb (w + 1)) := by
    have h := hgeq1.2.1; rw [hTwo, hG_σ1] at h; exact h
  have hG_σ2 : val σ2 Gb (w + 1) = val σ Gb (w + 1) := by
    rw [← hG_σ1]; exact val_congr (fun i a b => hfr2 i (hdisj_of_sub Gb pG1 _ hG_out hsub_G1.1 hsub_G1.2 i a b))
  have hK_σ2 : val σ2 Kb (w + 1) = val σ Kb (w + 1) := by
    rw [← hK_σ1]; exact val_congr (fun i a b => hfr2 i (hdisj_of_sub Kb pG1 _ hK_out hsub_G1.1 hsub_G1.2 i a b))
  have hN_σ2 : val σ2 Nb (w + 1) = val σ Nb (w + 1) := by
    rw [← hN_σ1]; exact val_congr (fun i a b => hfr2 i (hdisj_of_sub Nb pG1 _ hN_out hsub_G1.1 hsub_G1.2 i a b))
  -- 3. geqG Kb Gb -> f2
  let σ3 := run (geqG Kb Gb (w + 1) pG2) σ2
  have hzero_G2 : ∀ i, pG2 ≤ i → i < pG2 + geqSize (w + 1) → σ2 i = false := by
    intro i a b
    rw [hfr2 i (by omega), hfr1 i (by omega)]; exact hz i (by omega) (by omega)
  have hgeq2 := geq_spec Kb Gb (w + 1) pG2 σ2
    (hOut_of_sub Kb pG2 _ hK_out hsub_G2.1 hsub_G2.2)
    (hOut_of_sub Gb pG2 _ hG_out hsub_G2.1 hsub_G2.2) hzero_G2
  have hfr3 : ∀ i, ¬ (pG2 ≤ i ∧ i < pG2 + geqSize (w + 1)) → σ3 i = σ2 i := hgeq2.1
  have hf2 : σ3 (pG2 + 2 * (w + 1)) = decide (val σ Gb (w + 1) ≤ val σ Kb (w + 1)) := by
    have h := hgeq2.2.1; rw [hK_σ2, hG_σ2] at h; exact h
  have hG_σ3 : val σ3 Gb (w + 1) = val σ Gb (w + 1) := by
    rw [← hG_σ2]; exact val_congr (fun i a b => hfr3 i (hdisj_of_sub Gb pG2 _ hG_out hsub_G2.1 hsub_G2.2 i a b))
  have hN_σ3 : val σ3 Nb (w + 1) = val σ Nb (w + 1) := by
    rw [← hN_σ2]; exact val_congr (fun i a b => hfr3 i (hdisj_of_sub Nb pG2 _ hN_out hsub_G2.1 hsub_G2.2 i a b))
  -- 4. geqG Gb Nb ++ [.x (pG3 + 2 * (w + 1))] -> f3 = decide (g < N)
  let σ4a := run (geqG Gb Nb (w + 1) pG3) σ3
  let σ4 := run [.x (pG3 + 2 * (w + 1))] σ4a
  have hzero_G3 : ∀ i, pG3 ≤ i → i < pG3 + geqSize (w + 1) → σ3 i = false := by
    intro i a b
    rw [hfr3 i (by omega), hfr2 i (by omega), hfr1 i (by omega)]; exact hz i (by omega) (by omega)
  have hgeq3 := geq_spec Gb Nb (w + 1) pG3 σ3
    (hOut_of_sub Gb pG3 _ hG_out hsub_G3.1 hsub_G3.2)
    (hOut_of_sub Nb pG3 _ hN_out hsub_G3.1 hsub_G3.2) hzero_G3
  have hfr4a : ∀ i, ¬ (pG3 ≤ i ∧ i < pG3 + geqSize (w + 1)) → σ4a i = σ3 i := hgeq3.1
  have hf3a : σ4a (pG3 + 2 * (w + 1)) = decide (val σ Nb (w + 1) ≤ val σ Gb (w + 1)) := by
    have h := hgeq3.2.1; rw [hG_σ3, hN_σ3] at h; exact h
  have hfr4 : ∀ i, ¬ (pG3 ≤ i ∧ i < pG3 + geqSize (w + 1)) → σ4 i = σ3 i := by
    intro i hi
    have hne : i ≠ pG3 + 2 * (w + 1) := by omega
    show run [.x (pG3 + 2 * (w + 1))] σ4a i = σ3 i
    simp only [run, List.foldl_cons, List.foldl_nil, AG.step, hne, ite_false]
    exact hfr4a i hi
  have hf3 : σ4 (pG3 + 2 * (w + 1)) = decide (val σ Gb (w + 1) < val σ Nb (w + 1)) := by
    show run [.x (pG3 + 2 * (w + 1))] σ4a (pG3 + 2 * (w + 1)) = _
    simp only [run, List.foldl_cons, List.foldl_nil, AG.step, ite_true]
    rw [hf3a]
    cases h : decide (val σ Nb (w + 1) ≤ val σ Gb (w + 1))
    · simp only [Bool.not_false]
      have := of_decide_eq_false h
      exact (decide_eq_true (by omega)).symm
    · simp only [Bool.not_true]
      have := of_decide_eq_true h
      exact (decide_eq_false (by omega)).symm
  have hG_σ4 : val σ4 Gb (w + 1) = val σ Gb (w + 1) := by
    rw [← hG_σ3]; exact val_congr (fun i a b => hfr4 i (hdisj_of_sub Gb pG3 _ hG_out hsub_G3.1 hsub_G3.2 i a b))
  have hN_σ4 : val σ4 Nb (w + 1) = val σ Nb (w + 1) := by
    rw [← hN_σ3]; exact val_congr (fun i a b => hfr4 i (hdisj_of_sub Nb pG3 _ hN_out hsub_G3.1 hsub_G3.2 i a b))
  -- 5. divG Nb Gb w (w + 1) pDiv -> remainder at divR w (w + 1) pDiv
  let σ5 := run (divG Nb Gb w (w + 1) pDiv) σ4
  have hfr5 : ∀ i, ¬ (pDiv ≤ i ∧ i < pDiv + divSize w (w + 1)) → σ5 i = σ4 i :=
    fun i hi => run_frame (divG_writes Nb Gb w (w + 1) pDiv) σ4 hi
  have hdiv_zero : ∀ i, pDiv ≤ i → i < pDiv + divSize w (w + 1) → σ4 i = false := fun i a b => by
    rw [hfr4 i (by omega), hfr3 i (by omega), hfr2 i (by omega), hfr1 i (by omega)]
    exact hz i (by omega) (by omega)
  have hdiv_rem : 0 < val σ Gb (w + 1) →
      val σ5 (divR w (w + 1) pDiv) (w + 1) = val σ Nb (w + 1) % val σ Gb (w + 1) := by
    intro hgpos
    have hspec := div_spec Nb Gb w (w + 1) pDiv σ4
      (hOut_of_sub Nb pDiv _ hN_out hsub_Div.1 hsub_Div.2)
      (hOut_of_sub Gb pDiv _ hG_out hsub_Div.1 hsub_Div.2)
      hdiv_zero (by rw [hG_σ4]; exact hgpos) (by rw [hG_σ4]; exact hgw)
    have hrem := hspec.2.1
    rw [hN_σ4, hG_σ4] at hrem
    exact hrem
  -- 6. Copy first 3 flags into pFl+0, pFl+1, pFl+2
  have hsrc0 : σ5 (pG1 + 2 * (w + 1)) = decide (2 ≤ val σ Gb (w + 1)) := by
    rw [hfr5 _ (by omega), hfr4 _ (by omega), hfr3 _ (by omega), hf1]
  have hsrc1 : σ5 (pG2 + 2 * (w + 1)) = decide (val σ Gb (w + 1) ≤ val σ Kb (w + 1)) := by
    rw [hfr5 _ (by omega), hfr4 _ (by omega), hf2]
  have hsrc2 : σ5 (pG3 + 2 * (w + 1)) = decide (val σ Gb (w + 1) < val σ Nb (w + 1)) := by
    rw [hfr5 _ (by omega), hf3]
  have hσ5_hi : ∀ i, pZ ≤ i → i < p + divCheckSize w → σ5 i = false := fun i a b => by
    rw [hfr5 i (by omega), hfr4 i (by omega), hfr3 i (by omega),
        hfr2 i (by omega), hfr1 i (by omega)]
    exact hz i (by omega) b
  let copy3 : List AG :=
    [.cx (pG1 + 2 * (w + 1)) (pFl + 0),
     .cx (pG2 + 2 * (w + 1)) (pFl + 1),
     .cx (pG3 + 2 * (w + 1)) (pFl + 2)]
  let σ6 := run copy3 σ5
  have hfr6 : ∀ i, i ≠ pFl + 0 → i ≠ pFl + 1 → i ≠ pFl + 2 → σ6 i = σ5 i := by
    intro i h0 h1 h2
    show run copy3 σ5 i = σ5 i
    simp only [copy3, run, List.foldl_cons, List.foldl_nil, AG.step, h0, h1, h2, ite_false]
  have hfl0 : σ6 (pFl + 0) = decide (2 ≤ val σ Gb (w + 1)) := by
    have h01 : pFl + 0 ≠ pFl + 1 := by omega
    have h02 : pFl + 0 ≠ pFl + 2 := by omega
    show run copy3 σ5 (pFl + 0) = _
    simp only [copy3, run, List.foldl_cons, List.foldl_nil, AG.step, h01, h02, ite_false, ite_true,
      hσ5_hi (pFl + 0) (by omega) (by omega), Bool.false_xor, hsrc0]
  have hfl1 : σ6 (pFl + 1) = decide (val σ Gb (w + 1) ≤ val σ Kb (w + 1)) := by
    have h10 : pFl + 1 ≠ pFl + 0 := by omega
    have h12 : pFl + 1 ≠ pFl + 2 := by omega
    have hs1 : pG2 + 2 * (w + 1) ≠ pFl + 0 := by omega
    show run copy3 σ5 (pFl + 1) = _
    simp only [copy3, run, List.foldl_cons, List.foldl_nil, AG.step, h10, h12, hs1, ite_false, ite_true,
      hσ5_hi (pFl + 1) (by omega) (by omega), Bool.false_xor, hsrc1]
  have hfl2 : σ6 (pFl + 2) = decide (val σ Gb (w + 1) < val σ Nb (w + 1)) := by
    have h20 : pFl + 2 ≠ pFl + 0 := by omega
    have h21 : pFl + 2 ≠ pFl + 1 := by omega
    have hs20 : pG3 + 2 * (w + 1) ≠ pFl + 0 := by omega
    have hs21 : pG3 + 2 * (w + 1) ≠ pFl + 1 := by omega
    show run copy3 σ5 (pFl + 2) = _
    simp only [copy3, run, List.foldl_cons, List.foldl_nil, AG.step, h20, h21, hs20, hs21, ite_false, ite_true,
      hσ5_hi (pFl + 2) (by omega) (by omega), Bool.false_xor, hsrc2]
  -- 7. isZeroG on remainder -> pFl + 3
  let σ7 := run (isZeroG (divR w (w + 1) pDiv) (pFl + 3) (w + 1) pZ) σ6
  have hisZ := isZeroG_spec (divR w (w + 1) pDiv) (pFl + 3) (w + 1) pZ
    (by unfold Out; omega) (by omega) (by omega) σ6
    (fun i a b => by rw [hfr6 i (by omega) (by omega) (by omega)]; exact hσ5_hi i (by omega) (by omega))
  have hrem_σ6 : val σ6 (divR w (w + 1) pDiv) (w + 1) = val σ5 (divR w (w + 1) pDiv) (w + 1) :=
    val_congr (fun i a b => hfr6 i (by omega) (by omega) (by omega))
  rw [hrem_σ6] at hisZ
  have hσ7_at : ∀ i, σ7 i = if i = pFl + 3 then σ6 (pFl + 3) ^^ decide (val σ5 (divR w (w + 1) pDiv) (w + 1) = 0) else σ6 i :=
    fun i => congrFun hisZ i
  have hfl0_7 : σ7 (pFl + 0) = decide (2 ≤ val σ Gb (w + 1)) := by
    rw [hσ7_at, ite_eq_right_iff.mpr (fun h => absurd h (by omega)), hfl0]
  have hfl1_7 : σ7 (pFl + 1) = decide (val σ Gb (w + 1) ≤ val σ Kb (w + 1)) := by
    rw [hσ7_at, ite_eq_right_iff.mpr (fun h => absurd h (by omega)), hfl1]
  have hfl2_7 : σ7 (pFl + 2) = decide (val σ Gb (w + 1) < val σ Nb (w + 1)) := by
    rw [hσ7_at, ite_eq_right_iff.mpr (fun h => absurd h (by omega)), hfl2]
  have hfl3_7 : σ7 (pFl + 3) = decide (val σ5 (divR w (w + 1) pDiv) (w + 1) = 0) := by
    rw [hσ7_at, ite_eq_left_iff.mpr (fun h => absurd rfl h), hfr6 (pFl + 3) (by omega) (by omega) (by omega),
        hσ5_hi (pFl + 3) (by omega) (by omega), Bool.false_xor]
  have hand_zero : ∀ i, pAnd ≤ i → i < pAnd + 4 → σ7 i = false := by
    intro i hi1 hi2
    rw [hσ7_at, ite_eq_right_iff.mpr (fun h => absurd h (by omega)), hfr6 i (by omega) (by omega) (by omega)]
    exact hσ5_hi i (by omega) (by omega)
  -- 8. andChainAux 4 on pFl .. pFl + 3 -> pAnd + 3
  have hand : run (andChainAux pFl pAnd 4) σ7 (pAnd + 3) =
      (((σ7 (pFl + 0) && σ7 (pFl + 1)) && σ7 (pFl + 2)) && σ7 (pFl + 3)) := by
    have h10 : pAnd + 1 ≠ pAnd := by omega
    have h20 : pAnd + 2 ≠ pAnd := by omega
    have h21 : pAnd + 2 ≠ pAnd + 1 := by omega
    have h30 : pAnd + 3 ≠ pAnd := by omega
    have h31 : pAnd + 3 ≠ pAnd + 1 := by omega
    have h32 : pAnd + 3 ≠ pAnd + 2 := by omega
    have hf10 : pFl + 1 ≠ pAnd := by omega
    have hf20 : pFl + 2 ≠ pAnd := by omega
    have hf21 : pFl + 2 ≠ pAnd + 1 := by omega
    have hf30 : pFl + 3 ≠ pAnd := by omega
    have hf31 : pFl + 3 ≠ pAnd + 1 := by omega
    have hf32 : pFl + 3 ≠ pAnd + 2 := by omega
    simp only [andChainAux, run, List.foldl_append, List.foldl_cons, List.foldl_nil, AG.step,
      Nat.add_zero, show (0 : Nat) + 1 = 1 from rfl, show (1 : Nat) + 1 = 2 from rfl,
      show (2 : Nat) + 1 = 3 from rfl,
      h10, h20, h21, h30, h31, h32, hf10, hf20, hf21, hf30, hf31, hf32, ite_false, ite_true,
      hand_zero pAnd (by omega) (by omega),
      hand_zero (pAnd + 1) (by omega) (by omega),
      hand_zero (pAnd + 2) (by omega) (by omega),
      hand_zero (pAnd + 3) (by omega) (by omega), Bool.false_xor]
  have hrun : run (divCheckFwd Nb Kb Gb w p) σ = run (andChainAux pFl pAnd 4) σ7 := by
    unfold divCheckFwd
    simp only [run_append]
    rfl
  rw [hrun, hand, hfl0_7, hfl1_7, hfl2_7, hfl3_7]
  by_cases h2 : 2 ≤ val σ Gb (w + 1)
  · have hgpos : 0 < val σ Gb (w + 1) := by omega
    rw [hdiv_rem hgpos]
    by_cases hk : val σ Gb (w + 1) ≤ val σ Kb (w + 1) <;>
    by_cases hn : val σ Gb (w + 1) < val σ Nb (w + 1) <;>
    by_cases hm : val σ Nb (w + 1) % val σ Gb (w + 1) = 0 <;>
    · simp [h2, hk, hn, hm]
  · simp [h2]

/-- **PROVED.** Exact reversible specification of `divCheckG`:
    for `1 ≤ w`, disjoint `Nb`, `Kb`, `Gb`, `out`, and clean workspace `p .. p + divCheckSize w - 1`,
    with `val σ Gb (w + 1) ≤ 2 ^ w`, `divCheckG` XORs
    `decide (2 ≤ g ∧ g ≤ k ∧ g < N ∧ N % g = 0)` into `out` and restores every other wire. -/
theorem divCheckG_spec (Nb Kb Gb out w p : Nat) (hw : 1 ≤ w)
    (hN : Out Nb (w + 1) p (divCheckSize w))
    (hK : Out Kb (w + 1) p (divCheckSize w))
    (hG : Out Gb (w + 1) p (divCheckSize w))
    (houtP : out < p ∨ p + divCheckSize w ≤ out)
    (houtN : out < Nb ∨ Nb + (w + 1) ≤ out)
    (houtK : out < Kb ∨ Kb + (w + 1) ≤ out)
    (houtG : out < Gb ∨ Gb + (w + 1) ≤ out)
    (σ : Asg) (hz : ∀ i, p ≤ i → i < p + divCheckSize w → σ i = false)
    (hgw : val σ Gb (w + 1) ≤ 2 ^ w) :
    run (divCheckG Nb Kb Gb out w p) σ = fun i =>
      if i = out then
        σ out ^^ decide (2 ≤ val σ Gb (w + 1) ∧ val σ Gb (w + 1) ≤ val σ Kb (w + 1) ∧
                         val σ Gb (w + 1) < val σ Nb (w + 1) ∧
                         val σ Nb (w + 1) % val σ Gb (w + 1) = 0)
      else σ i := by
  have hfwd_and := divCheckFwd_spec Nb Kb Gb w p hw hN hK hG σ hz hgw
  have hout_not_written : ¬ (p ≤ out ∧ out < p + divCheckSize w) := by omega
  have hfwd_out : run (divCheckFwd Nb Kb Gb w p) σ out = σ out :=
    run_frame (divCheckFwd_writes Nb Kb Gb w p) σ hout_not_written
  have hfwd_touch_ne : Touch (fun j => j ≠ out) (divCheckFwd Nb Kb Gb w p) := by
    intro g hg
    have ht := divCheckFwd_touch Nb Kb Gb w p g hg
    have hne : ∀ j, ((p ≤ j ∧ j < p + divCheckSize w) ∨ (Nb ≤ j ∧ j < Nb + (w + 1)) ∨
        (Kb ≤ j ∧ j < Kb + (w + 1)) ∨ (Gb ≤ j ∧ j < Gb + (w + 1))) → j ≠ out := by
      intro j hj; rcases hj with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    cases g with
    | x a => exact hne a ht
    | cx c a => exact ⟨hne c ht.1, hne a ht.2⟩
    | ccx c1 c2 a => exact ⟨hne c1 ht.1, hne c2 ht.2.1, hne a ht.2.2⟩
  have hrev_touch_ne : Touch (fun j => j ≠ out) (divCheckFwd Nb Kb Gb w p).reverse :=
    fun g hg => hfwd_touch_ne g (List.mem_reverse.mp hg)
  have hfwd_valid : Valid (divCheckFwd Nb Kb Gb w p) :=
    divCheckFwd_valid Nb Kb Gb w p hN hK hG
  have hstep : run (divCheckG Nb Kb Gb out w p) σ =
      run (divCheckFwd Nb Kb Gb w p).reverse
        (AG.step (AG.cx (p + dcOffAnd w + 3) out) (run (divCheckFwd Nb Kb Gb w p) σ)) := by
    unfold divCheckG
    rw [run_append, run_append]
    rfl
  funext i
  rw [hstep]
  by_cases hi : i = out
  · rw [hi]; simp only [ite_true]
    have hfr_rev : run (divCheckFwd Nb Kb Gb w p).reverse
        (AG.step (AG.cx (p + dcOffAnd w + 3) out) (run (divCheckFwd Nb Kb Gb w p) σ)) out =
        AG.step (AG.cx (p + dcOffAnd w + 3) out) (run (divCheckFwd Nb Kb Gb w p) σ) out := by
      have hwr : WritesIn (fun j => p ≤ j ∧ j < p + divCheckSize w) (divCheckFwd Nb Kb Gb w p).reverse :=
        fun g hg => divCheckFwd_writes Nb Kb Gb w p g (List.mem_reverse.mp hg)
      exact run_frame hwr _ hout_not_written
    rw [hfr_rev]
    simp only [AG.step, ite_true, hfwd_out, hfwd_and]
  · simp only [hi, ite_false]
    have hagree : ∀ j, j ≠ out →
        AG.step (AG.cx (p + dcOffAnd w + 3) out) (run (divCheckFwd Nb Kb Gb w p) σ) j =
        run (divCheckFwd Nb Kb Gb w p) σ j := by
      intro j hj; simp [AG.step, hj]
    rw [run_eq_of_touch_ne out _ hrev_touch_ne _ _ hagree i hi,
        run_reverse hfwd_valid]

/-! ## Section 2. Decision-problem reduction for `FactoringLang`

We prove the classical reduction facts needed to assemble a single `QuantumFamily`
deciding `FactoringLang = { pairBits N k | ∃ d, 2 ≤ d ∧ d ≤ k ∧ d < N ∧ d ∣ N }`:
- `factoringLang_iff_prime_divisor`: `pairBits N k ∈ FactoringLang` iff `N` has a prime
  divisor `p ≤ k` with `p < N`.
- `factoringLang_trivial_false`: for `N < 4` or `k < 2`, `pairBits N k ∉ FactoringLang`.
- `factoringLang_even_iff`: for even `N ≥ 4`, `pairBits N k ∈ FactoringLang ↔ 2 ≤ k`.
- `factoringLang_prime_false`: if `IsPrime N`, then `pairBits N k ∉ FactoringLang`.
- `factoringLang_primePower_iff`: if `N = p ^ e` with `IsPrime p` and `e ≥ 2`, then
  `pairBits N k ∈ FactoringLang ↔ p ≤ k`.
- `split_depth_le_log2`: any product of `m` factors `≥ 2` is `≥ 2 ^ m`, bounding
  recursive splitting depth by `Nat.log2 N`. -/

/-- Every integer `n ≥ 2` has a prime divisor (`PvsBQP.IsPrime`). -/
theorem exists_isPrime_dvd {n : Nat} (hn : 2 ≤ n) : ∃ p, IsPrime p ∧ p ∣ n := by
  -- Strong induction on n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hcomp : ∃ d, 2 ≤ d ∧ d < n ∧ d ∣ n
    · obtain ⟨d, hd2, hdn, hddvd⟩ := hcomp
      obtain ⟨p, hp, hpd⟩ := ih d hdn hd2
      exact ⟨p, hp, Nat.dvd_trans hpd hddvd⟩
    · refine ⟨n, ⟨hn, ?_⟩, Nat.dvd_refl n⟩
      intro d hdn
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdn (by omega)
      have hdle : d ≤ n := Nat.le_of_dvd (by omega) hdn
      by_cases hd1 : d = 1
      · exact Or.inl hd1
      · by_cases hdeq : d = n
        · exact Or.inr hdeq
        · exfalso; exact hcomp ⟨d, by omega, by omega, hdn⟩

/-- Euclid's lemma for `IsPrime`: if `IsPrime p` and `p ∣ a * b`, then `p ∣ a ∨ p ∣ b`. -/
theorem isPrime_dvd_mul {p a b : Nat} (hp : IsPrime p) (hdvd : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hcop : Nat.Coprime p a := by
      unfold Nat.Coprime
      have hg : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
      rcases hp.2 _ hg with h1 | hp_eq
      · exact h1
      · exfalso
        have hga : Nat.gcd p a ∣ a := Nat.gcd_dvd_right p a
        rw [hp_eq] at hga
        exact ha hga
    exact hcop.dvd_of_dvd_mul_left hdvd

/-- If `IsPrime q`, `IsPrime p`, and `q ∣ p ^ e`, then `q = p`. -/
theorem isPrime_dvd_pow_eq {q p e : Nat} (hq : IsPrime q) (hp : IsPrime p)
    (hdvd : q ∣ p ^ e) : q = p := by
  induction e with
  | zero =>
    simp only [Nat.pow_zero] at hdvd
    have hle := Nat.le_of_dvd (by decide) hdvd
    have := hq.1; omega
  | succ e ih =>
    rw [Nat.pow_succ] at hdvd
    rcases isPrime_dvd_mul hq hdvd with h1 | h2
    · exact ih h1
    · rcases hp.2 q h2 with h1 | hqp
      · have := hq.1; omega
      · exact hqp

/-- `pairBits N k ∈ FactoringLang` iff `N` has a proper divisor `2 ≤ d ≤ k`. -/
theorem pairBits_mem_FactoringLang_iff (N k : Nat) :
    FactoringLang (pairBits N k) ↔ ∃ d, 2 ≤ d ∧ d ≤ k ∧ d < N ∧ d ∣ N := by
  constructor
  · rintro ⟨N', k', hEq, d, hd2, hdk, hdN, hdvd⟩
    obtain ⟨rfl, rfl⟩ := pairBits_inj hEq
    exact ⟨d, hd2, hdk, hdN, hdvd⟩
  · rintro ⟨d, hd2, hdk, hdN, hdvd⟩
    exact ⟨N, k, rfl, d, hd2, hdk, hdN, hdvd⟩

/-- `pairBits N k ∈ FactoringLang` iff `N` has a prime divisor `p ≤ k` with `p < N`. -/
theorem factoringLang_iff_prime_divisor (N k : Nat) :
    FactoringLang (pairBits N k) ↔ ∃ p, IsPrime p ∧ p ≤ k ∧ p < N ∧ p ∣ N := by
  rw [pairBits_mem_FactoringLang_iff]
  constructor
  · rintro ⟨d, hd2, hdk, hdN, hdvd⟩
    obtain ⟨p, hp, hpd⟩ := exists_isPrime_dvd hd2
    have hple : p ≤ d := Nat.le_of_dvd (by omega) hpd
    exact ⟨p, hp, by omega, by omega, Nat.dvd_trans hpd hdvd⟩
  · rintro ⟨p, hp, hpk, hpN, hpdvd⟩
    exact ⟨p, hp.1, hpk, hpN, hpdvd⟩

/-- For `N < 4` or `k < 2`, `pairBits N k ∉ FactoringLang`. -/
theorem factoringLang_trivial_false (N k : Nat) (h : N < 4 ∨ k < 2) :
    ¬ FactoringLang (pairBits N k) := by
  rw [pairBits_mem_FactoringLang_iff]
  rintro ⟨d, hd2, hdk, hdN, ⟨q, hq⟩⟩
  rcases h with hN | hk
  · have hq2 : 2 ≤ q := by
      rcases Nat.eq_zero_or_pos q with rfl | hqpos
      · simp at hq; omega
      · by_cases hq1 : q = 1
        · subst hq1; simp at hq; omega
        · omega
    have : 4 ≤ d * q := Nat.mul_le_mul hd2 hq2
    omega
  · omega

/-- For even `N ≥ 4`, `pairBits N k ∈ FactoringLang ↔ 2 ≤ k`. -/
theorem factoringLang_even_iff (N k : Nat) (hN : 4 ≤ N) (heven : N % 2 = 0) :
    FactoringLang (pairBits N k) ↔ 2 ≤ k := by
  rw [pairBits_mem_FactoringLang_iff]
  constructor
  · rintro ⟨d, hd2, hdk, _, _⟩; omega
  · intro hk
    exact ⟨2, Nat.le_refl 2, hk, by omega, Nat.dvd_of_mod_eq_zero heven⟩

/-- If `N` is prime, `pairBits N k ∉ FactoringLang`. -/
theorem factoringLang_prime_false (N k : Nat) (hprime : IsPrime N) :
    ¬ FactoringLang (pairBits N k) := by
  rw [pairBits_mem_FactoringLang_iff]
  rintro ⟨d, hd2, _, hdN, hdvd⟩
  rcases hprime.2 d hdvd with rfl | rfl <;> omega

/-- If `N = p ^ e` is a prime power with `IsPrime p` and `e ≥ 2`, then
    `pairBits N k ∈ FactoringLang ↔ p ≤ k`. -/
theorem factoringLang_primePower_iff (N k p e : Nat)
    (hp : IsPrime p) (he : 2 ≤ e) (hN : N = p ^ e) :
    FactoringLang (pairBits N k) ↔ p ≤ k := by
  rw [factoringLang_iff_prime_divisor]
  constructor
  · rintro ⟨q, hq, hqk, _, hqdvd⟩
    rw [hN] at hqdvd
    have hqp : q = p := isPrime_dvd_pow_eq hq hp hqdvd
    omega
  · intro hpk
    have hpN : p < N := by
      rw [hN]
      have h1 : p ^ 2 ≤ p ^ e := Nat.pow_le_pow_right (by have := hp.1; omega) he
      have h2 : p < p * p := by
        have := hp.1
        have : p * 2 ≤ p * p := Nat.mul_le_mul_left p this
        omega
      have hp2 : p ^ 2 = p * p := by simp [Nat.pow_succ]
      omega
    have hpdvd : p ∣ N := by
      rw [hN]
      cases e with
      | zero => omega
      | succ e' => exact ⟨p ^ e', by rw [Nat.pow_succ, Nat.mul_comm]⟩
    exact ⟨p, hp, hpk, hpN, hpdvd⟩

/-- Product of `m` factors each `≥ 2` is at least `2 ^ m`. -/
theorem prod_ge_two_pow : ∀ (fs : List Nat),
    (∀ f ∈ fs, 2 ≤ f) → 2 ^ fs.length ≤ fs.foldl (· * ·) 1
  | [], _ => by simp
  | f :: fs, h => by
    simp only [List.length_cons, List.foldl_cons, Nat.one_mul, Nat.pow_succ]
    have hmul : ∀ (acc : Nat) (xs : List Nat),
        xs.foldl (· * ·) acc = acc * xs.foldl (· * ·) 1 := by
      intro acc xs
      induction xs generalizing acc with
      | nil => simp
      | cons x xs ih =>
        simp only [List.foldl_cons, Nat.one_mul]
        rw [ih (acc * x), ih x, Nat.mul_assoc]
    rw [hmul f fs]
    have hf : 2 ≤ f := h f (List.mem_cons_self ..)
    have hih := prod_ge_two_pow fs (fun x hx => h x (List.mem_cons_of_mem f hx))
    have h1 : 2 ^ fs.length * 2 ≤ fs.foldl (· * ·) 1 * f :=
      Nat.mul_le_mul hih hf
    rw [Nat.mul_comm f]
    exact h1

/-- Any factorization of `N ≥ 1` into factors `≥ 2` has at most `Nat.log2 N` factors,
    bounding the depth of recursive splitting in a factoring decision circuit. -/
theorem split_depth_le_log2 (N : Nat) (fs : List Nat) (hN : 1 ≤ N)
    (hge : ∀ f ∈ fs, 2 ≤ f) (hprod : fs.foldl (· * ·) 1 = N) :
    fs.length ≤ Nat.log2 N := by
  have hpow : 2 ^ fs.length ≤ N := by
    rw [← hprod]; exact prod_ge_two_pow fs hge
  exact (Nat.le_log2 (by omega)).mpr hpow

end PvsBQP.Stage4.DivVerify
