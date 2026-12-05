import Stage4Arith

/-!
# Stage 4 arithmetic, part 2: a verified modular adder (register inputs `P`, `Q`, `N`)

`modaddG P Q Nr n p` reads three `n`-bit input registers (base wires `P`, `Q`, `Nr`; `N` is
READ FROM A REGISTER, not a constant) and writes, in the fresh region `[p, p + 6n + 2)`,
`R = (P + Q) mod N` at `[p + 5n + 2, p + 6n + 2)` (other region wires are garbage, to be
uncomputed by `bennett`).  `modadd_spec` proves it for `P, Q < N`, `2N ≤ 2^n`.
-/

namespace PvsBQP
namespace Stage4
namespace Arith

open Kitaev

/-! ### Select: `R ⊕= (z ? U : T)` -/

def selG (z u t r n : Nat) : List AG :=
  ccopyG z u r n ++ [.x z] ++ ccopyG z t r n ++ [.x z]

theorem selG_spec (z u t r n : Nat) (hu : u + n ≤ r ∨ r + n ≤ u) (ht : t + n ≤ r ∨ r + n ≤ t)
    (hz : z < r ∨ r + n ≤ z) (hzt : z < t ∨ t + n ≤ z) (σ : Asg) (i : Nat) :
    run (selG z u t r n) σ i =
      if r ≤ i ∧ i < r + n then (σ i ^^ (if σ z then σ (u + (i - r)) else σ (t + (i - r))))
      else σ i := by
  unfold selG
  simp only [run_append, run_cons, run_nil, AG.step]
  have hz2 : ∀ τ : Asg, run (ccopyG z t r n) τ z = τ z := fun τ => by
    rw [ccopyG_spec z t r n ht hz, ite_f (by omega)]
  by_cases hi : r ≤ i ∧ i < r + n
  · have hiz : i ≠ z := by omega
    rw [ite_f hiz, ccopyG_spec z t r n ht hz, ite_t hi, ite_f hiz, ite_f (by omega : t + (i - r) ≠ z),
      ite_t rfl, ccopyG_spec z u r n hu hz, ite_t hi, ite_t hi,
      ccopyG_spec z u r n hu hz, ite_f (by omega : ¬ (r ≤ z ∧ z < r + n)),
      ccopyG_spec z u r n hu hz, ite_f (by omega : ¬ (r ≤ t + (i - r) ∧ t + (i - r) < r + n))]
    cases σ z <;> simp
  · by_cases hiz : i = z
    · subst hiz
      rw [ite_t rfl, hz2, ite_t rfl, ccopyG_spec i u r n hu hz, ite_f hi, ite_f hi]; simp
    · rw [ite_f hiz, ccopyG_spec z t r n ht hz, ite_f hi, ite_f hiz, ccopyG_spec z u r n hu hz,
        ite_f hi, ite_f hi]

theorem selG_touch (z u t r n : Nat) : Touch (fun i => i = z ∨ (u ≤ i ∧ i < u + n) ∨
    (t ≤ i ∧ i < t + n) ∨ (r ≤ i ∧ i < r + n)) (selG z u t r n) := by
  unfold selG
  refine touch_append (touch_append (touch_append ?_ ?_) ?_) ?_
  · exact touch_mono (fun i h => by omega) (ccopyG_touch z u r n)
  · intro g hg; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg; subst hg
    exact Or.inl rfl
  · exact touch_mono (fun i h => by omega) (ccopyG_touch z t r n)
  · intro g hg; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg; subst hg
    exact Or.inl rfl

theorem selG_writes (z u t r n : Nat) : WritesIn (fun i => i = z ∨ (r ≤ i ∧ i < r + n))
    (selG z u t r n) := by
  unfold selG
  refine writes_append (writes_append (writes_append ?_ ?_) ?_) ?_
  · exact writes_mono (fun i h => by omega) (ccopyG_writes z u r n)
  · intro g hg; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg; subst hg
    exact Or.inl rfl
  · exact writes_mono (fun i h => by omega) (ccopyG_writes z t r n)
  · intro g hg; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg; subst hg
    exact Or.inl rfl

theorem selG_valid (z u t r n : Nat) (hu : u + n ≤ r ∨ r + n ≤ u) (ht : t + n ≤ r ∨ r + n ≤ t)
    (hz : z < r ∨ r + n ≤ z) : Valid (selG z u t r n) := by
  unfold selG
  refine valid_append (valid_append (valid_append (ccopyG_valid z u r n hu hz) ?_)
    (ccopyG_valid z t r n ht hz)) ?_ <;>
  · intro g hg; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg; subst hg; trivial

/-! ### The modular adder -/

/-- Region layout at `p` (width `n`): carries₁ `[p, p+n]`, `T = P + Q` at `p+n+1`,
    `Nc = ¬N` at `p+2n+1`, carries₂ `[p+3n+1, p+4n+1]` (carry-in set to `1`, carry-out
    `z = p+4n+1` is `[T ≥ N]`), `U = T - N mod 2^n` at `p+4n+2`, `R = z ? U : T` at `p+5n+2`. -/
def modaddG (P Q Nr n p : Nat) : List AG :=
  addG P Q p (p + n + 1) n ++ (copyG Nr (p + 2 * n + 1) n ++ notG (p + 2 * n + 1) n) ++
    [.x (p + 3 * n + 1)] ++ addG (p + n + 1) (p + 2 * n + 1) (p + 3 * n + 1) (p + 4 * n + 2) n ++
    selG (p + 4 * n + 1) (p + 4 * n + 2) (p + n + 1) (p + 5 * n + 2) n

/-- Size of the region used by `modaddG`. -/
def modaddSize (n : Nat) : Nat := 6 * n + 2

/-- `[b, b+n)` avoids `[p, p+k)`. -/
def Out (b n p k : Nat) : Prop := b + n ≤ p ∨ p + k ≤ b

theorem modaddG_writes (P Q Nr n p : Nat) :
    WritesIn (fun i => p ≤ i ∧ i < p + modaddSize n) (modaddG P Q Nr n p) := by
  unfold modaddG modaddSize
  refine writes_append (writes_append (writes_append (writes_append ?_ ?_) ?_) ?_) ?_
  · exact writes_mono (fun i h => by omega) (addG_writes _ _ _ _ _)
  · exact writes_append (writes_mono (fun i h => by omega) (copyG_writes _ _ _))
      (writes_mono (fun i h => by omega) (writes_of_touch (notG_touch _ _)))
  · intro g hg; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg; subst hg
    simp only [AG.tgt]; omega
  · exact writes_mono (fun i h => by omega) (addG_writes _ _ _ _ _)
  · exact writes_mono (fun i h => by omega) (selG_writes _ _ _ _ _)

theorem modaddG_touch (P Q Nr n p : Nat) :
    Touch (fun i => (p ≤ i ∧ i < p + modaddSize n) ∨ (P ≤ i ∧ i < P + n) ∨ (Q ≤ i ∧ i < Q + n) ∨
      (Nr ≤ i ∧ i < Nr + n)) (modaddG P Q Nr n p) := by
  unfold modaddG modaddSize
  refine touch_append (touch_append (touch_append (touch_append ?_ ?_) ?_) ?_) ?_
  · exact touch_mono (fun i h => by omega) (addG_touch _ _ _ _ _)
  · exact touch_append (touch_mono (fun i h => by omega) (copyG_touch _ _ _))
      (touch_mono (fun i h => by omega) (notG_touch _ _))
  · intro g hg; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg; subst hg
    simp only [AG.all]; omega
  · exact touch_mono (fun i h => by omega) (addG_touch _ _ _ _ _)
  · exact touch_mono (fun i h => by omega) (selG_touch _ _ _ _ _)

theorem modaddG_valid (P Q Nr n p : Nat) (hP : Out P n p (modaddSize n))
    (hQ : Out Q n p (modaddSize n)) (hN : Out Nr n p (modaddSize n)) :
    Valid (modaddG P Q Nr n p) := by
  unfold modaddG
  unfold Out modaddSize at *
  refine valid_append (valid_append (valid_append (valid_append ?_ ?_) ?_) ?_) ?_
  · exact addG_valid _ _ _ _ _ (by unfold DisjAdd; omega)
  · exact valid_append (copyG_valid _ _ _ (by omega)) (notG_valid _ _)
  · intro g hg; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg; subst hg; trivial
  · exact addG_valid _ _ _ _ _ (by unfold DisjAdd; omega)
  · exact selG_valid _ _ _ _ _ (by omega) (by omega) (by omega)

theorem toNat_le_one (b : Bool) : b.toNat ≤ 1 := by cases b <;> simp

/-- **Modular adder (proved).**  Inputs `P, Q, N` in registers outside the (zeroed) region,
    `P, Q < N`, `2N ≤ 2^n`.  Then `R = (P + Q) mod N`, and nothing outside the region changes. -/
theorem modadd_spec (P Q Nr n p : Nat) (hP : Out P n p (modaddSize n))
    (hQ : Out Q n p (modaddSize n)) (hN : Out Nr n p (modaddSize n)) (σ : Asg)
    (hz : ∀ i, p ≤ i → i < p + modaddSize n → σ i = false)
    (hPN : val σ P n < val σ Nr n) (hQN : val σ Q n < val σ Nr n)
    (h2N : 2 * val σ Nr n ≤ 2 ^ n) :
    (∀ i, ¬ (p ≤ i ∧ i < p + modaddSize n) → run (modaddG P Q Nr n p) σ i = σ i) ∧
    val (run (modaddG P Q Nr n p) σ) (p + 5 * n + 2) n = (val σ P n + val σ Q n) % val σ Nr n := by
  refine ⟨fun i hi => run_frame (modaddG_writes P Q Nr n p) σ hi, ?_⟩
  unfold Out modaddSize at *
  generalize hvP : val σ P n = vP at *
  generalize hvQ : val σ Q n = vQ at *
  generalize hvN : val σ Nr n = vN at *
  unfold modaddG
  rw [run_append, run_append, run_append, run_append]
  -- step 1: T = P + Q
  generalize h1 : run (addG P Q p (p + n + 1) n) σ = σ1
  have v1 := addG_val P Q p (p + n + 1) n (by unfold DisjAdd; omega) σ
    (fun i h1 h2 => hz i (by omega) (by omega)) (fun i h1 h2 => hz i (by omega) (by omega))
  rw [h1, hvP, hvQ, hz p (Nat.le_refl _) (by omega)] at v1
  have f1 : ∀ i, ¬ (p < i ∧ i ≤ p + n) → ¬ (p + n + 1 ≤ i ∧ i < p + n + 1 + n) → σ1 i = σ i :=
    fun i a b => by rw [← h1]; exact run_frame (addG_writes _ _ _ _ _) _ (by omega)
  have hT : val σ1 (p + n + 1) n = vP + vQ := by
    have := toNat_le_one (σ1 (p + n))
    have : vP + vQ < 2 ^ n := by omega
    cases hc : σ1 (p + n) <;> rw [hc] at v1 <;> simp at v1 <;> omega
  -- step 2: Nc = ¬N
  generalize h2 : run (copyG Nr (p + 2 * n + 1) n ++ notG (p + 2 * n + 1) n) σ1 = σ2
  have e2 : ∀ i, σ2 i = if p + 2 * n + 1 ≤ i ∧ i < p + 2 * n + 1 + n then
      !(σ1 i ^^ σ1 (Nr + (i - (p + 2 * n + 1)))) else σ1 i := fun i => by
    rw [← h2, run_append, notG_spec, copyG_spec _ _ _ (by omega)]
    by_cases hi : p + 2 * n + 1 ≤ i ∧ i < p + 2 * n + 1 + n <;> simp [hi]
  have hNc : val σ2 (p + 2 * n + 1) n = 2 ^ n - 1 - vN := by
    rw [← hvN]; apply val_not; intro i hi
    rw [e2, ite_t (by omega), f1 _ (by omega) (by omega), hz _ (by omega) (by omega),
      f1 _ (by omega) (by omega)]
    simp [show p + 2 * n + 1 + i - (p + 2 * n + 1) = i by omega]
  have hT2 : val σ2 (p + n + 1) n = vP + vQ := by
    rw [← hT]; exact val_congr (fun i a b => by rw [e2, ite_f (by omega)])
  -- step 3: carry-in
  generalize h3 : run [AG.x (p + 3 * n + 1)] σ2 = σ3
  have e3 : ∀ i, σ3 i = if i = p + 3 * n + 1 then !σ2 i else σ2 i := fun i => by
    rw [← h3]; rfl
  have hc3 : σ3 (p + 3 * n + 1) = true := by
    rw [e3, ite_t rfl, e2, ite_f (by omega), f1 _ (by omega) (by omega),
      hz _ (by omega) (by omega)]; rfl
  -- step 4: U = T + Nc + 1
  generalize h4 : run (addG (p + n + 1) (p + 2 * n + 1) (p + 3 * n + 1) (p + 4 * n + 2) n) σ3 = σ4
  have v4 := addG_val (p + n + 1) (p + 2 * n + 1) (p + 3 * n + 1) (p + 4 * n + 2) n
    (by unfold DisjAdd; omega) σ3
    (fun i a b => by rw [e3, ite_f (by omega), e2, ite_f (by omega), f1 _ (by omega) (by omega)];
                     exact hz i (by omega) (by omega))
    (fun i a b => by rw [e3, ite_f (by omega), e2, ite_f (by omega), f1 _ (by omega) (by omega)];
                     exact hz i (by omega) (by omega))
  have hT3 : val σ3 (p + n + 1) n = vP + vQ := by
    rw [← hT2]; exact val_congr (fun i a b => by rw [e3, ite_f (by omega)])
  have hNc3 : val σ3 (p + 2 * n + 1) n = 2 ^ n - 1 - vN := by
    rw [← hNc]; exact val_congr (fun i a b => by rw [e3, ite_f (by omega)])
  rw [h4, hT3, hNc3, hc3, show p + 3 * n + 1 + n = p + 4 * n + 1 by omega] at v4
  have f4 : ∀ i, ¬ (p + 3 * n + 1 < i ∧ i ≤ p + 3 * n + 1 + n) →
      ¬ (p + 4 * n + 2 ≤ i ∧ i < p + 4 * n + 2 + n) → σ4 i = σ3 i :=
    fun i a b => by rw [← h4]; exact run_frame (addG_writes _ _ _ _ _) _ (by omega)
  -- step 5: select
  have e5 := selG_spec (p + 4 * n + 1) (p + 4 * n + 2) (p + n + 1) (p + 5 * n + 2) n
    (by omega) (by omega) (by omega) (by omega) σ4
  have hR : val (run (selG (p + 4 * n + 1) (p + 4 * n + 2) (p + n + 1) (p + 5 * n + 2) n) σ4)
      (p + 5 * n + 2) n = if σ4 (p + 4 * n + 1) then val σ4 (p + 4 * n + 2) n
        else val σ4 (p + n + 1) n := by
    have hz4 : ∀ i, p + 5 * n + 2 ≤ i → i < p + 5 * n + 2 + n → σ4 i = false := fun i a b => by
      rw [f4 _ (by omega) (by omega), e3, ite_f (by omega), e2, ite_f (by omega),
        f1 _ (by omega) (by omega)]; exact hz i (by omega) (by omega)
    cases hzz : σ4 (p + 4 * n + 1)
    · rw [ite_f (by simp)]
      apply val_of_bits; intro i hi
      rw [e5, ite_t (by omega), hzz, hz4 _ (by omega) (by omega)]
      simp [show p + 5 * n + 2 + i - (p + 5 * n + 2) = i by omega]
    · rw [ite_t rfl]
      apply val_of_bits; intro i hi
      rw [e5, ite_t (by omega), hzz, hz4 _ (by omega) (by omega)]
      simp [show p + 5 * n + 2 + i - (p + 5 * n + 2) = i by omega]
  rw [hR]
  have hT4 : val σ4 (p + n + 1) n = vP + vQ := by
    rw [← hT3]; exact val_congr (fun i a b => f4 i (by omega) (by omega))
  have hUlt := val_lt σ4 (p + 4 * n + 2) n
  have hvN1 : 1 ≤ vN := by omega
  cases hzz : σ4 (p + 4 * n + 1)
  · rw [ite_f (by simp), hT4]
    rw [hzz] at v4; simp at v4
    rw [Nat.mod_eq_of_lt (by omega)]
  · rw [ite_t rfl]
    rw [hzz] at v4; simp at v4
    have hge : vN ≤ vP + vQ := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
    omega

end Arith
end Stage4
end PvsBQP
