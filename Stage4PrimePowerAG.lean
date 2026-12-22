import Stage4DivVerify

/-!
# Stage 4 — Clean-Ancilla Reversible `AG` Prime-Power Factor-Witness Detector

Closes the prime-power residual in reversible `AG` arithmetic (zero `sorry`, standard axioms only):
1. `cappedMulCleanG`: clean-ancilla exact `Nat` multiplication capped at `2 ^ (w + 1)`
   (outputs `(a * b, false)` when `a * b < 2 ^ (w + 1)`, and `(_, true)` on overflow),
   `O(w ^ 2)` gates.
2. `cappedPowLeG`: clean-ancilla exact power comparison `out ← out ⊕ decide (t ^ e ≤ N)`
   using `e` iterations of `cappedMulCleanG` + `geqG`, `O(e * w ^ 2)` gates.
3. `nthRootCleanG`: clean-ancilla `(w + 1)`-step binary search computing `natNthRoot N e w`
   (`⌊N ^ (1 / e)⌋` for `N < 2 ^ (w + 1)`, `1 ≤ e`), `O(e * w ^ 3)` gates.
4. `primePowerWitnessG`: sweeps `e = 2 .. w` with reused workspace, checks `divCheckG` on
   each integer `e`-th root, OR-reduces all flags via `isZeroG`, and Bennett-uncomputes all
   scratch wires (`O(w ^ 5)` gates), proving BOTH:
   - **`primePowerWitnessG_sound`**: any accepted witness proves `FactoringLang (pairBits N k)`.
   - **`primePowerWitnessG_complete`**: for every perfect power `N = b ^ e` with `2 ≤ e`,
     `2 ≤ b ≤ k`, `b < N`, `N ≤ 2 ^ w` (in particular every prime power `N = p ^ e` in
     `FactoringLang`), `primePowerWitnessG` flips `out`.

Zero `sorry`, zero `admit`, zero `native_decide`; axioms ⊆ `{propext, Classical.choice, Quot.sound}`.
-/

namespace PvsBQP.Stage4.PrimePowerAG

open PvsBQP
open PvsBQP.Stage4
open PvsBQP.Stage4.Arith
open PvsBQP.Stage4.PostProc
open PvsBQP.Stage4.DivVerify

/-- Divisibility witness predicate for `FactoringLang (pairBits N k)`. -/
def isDivWitness (N k g : Nat) : Prop :=
  2 ≤ g ∧ g ≤ k ∧ g < N ∧ N % g = 0

instance (N k g : Nat) : Decidable (isDivWitness N k g) :=
  inferInstanceAs (Decidable (2 ≤ g ∧ g ≤ k ∧ g < N ∧ N % g = 0))

private theorem run_reverse_on_disjoint (A : List AG) (hv : Valid A) {P : Nat → Prop}
    (hA : Touch P A) (σ τ : Asg) (hagree : ∀ i, P i → τ i = run A σ i) :
    (∀ i, P i → run A.reverse τ i = σ i) ∧ (∀ i, ¬ P i → run A.reverse τ i = τ i) :=
  ⟨fun i hi => by rw [run_local (touch_reverse hA) hagree i hi, run_reverse hv],
   fun i hi => run_frame (writes_of_touch (touch_reverse hA)) τ hi⟩

private theorem isZeroG_valid_local (A t n p : Nat) (hn : 0 < n)
    (hAp : Out A n p n) (htp : t < p ∨ p + n ≤ t) :
    Valid (isZeroG A t n p) := by
  unfold isZeroG
  simp only [Nat.ne_of_gt hn, ↓reduceIte]
  have h2 := andChainAux_valid A p n hAp
  refine valid_append (valid_append (valid_append (valid_append (notG_valid A n) h2) ?_) (valid_reverse h2)) (notG_valid A n)
  intro g hg; simp only [List.mem_singleton] at hg; subst hg; simp [AG.ok]; omega

private theorem val_eq_zero_iff_all_false (σ : Asg) : ∀ (b n : Nat),
    val σ b n = 0 ↔ ∀ j, j < n → σ (b + j) = false
  | _, 0 => ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ => rfl⟩
  | b, n + 1 => by
    rw [val_top]
    constructor
    · intro h j hj
      have h1 : val σ b n = 0 := by omega
      have h2 : (σ (b + n)).toNat = 0 := by
        have hpos := Nat.two_pow_pos n
        cases hb : σ (b + n)
        · rfl
        · rw [hb] at h; simp at h
      by_cases hjn : j = n
      · subst hjn; cases hb : σ (b + j) <;> simp [hb] at h2 ⊢
      · exact (val_eq_zero_iff_all_false σ b n).mp h1 j (by omega)
    · intro hall
      have h1 : val σ b n = 0 := (val_eq_zero_iff_all_false σ b n).mpr (fun j hj => hall j (by omega))
      have h2 : σ (b + n) = false := hall n (by omega)
      simp [h1, h2]

/-! ## 0. Zero-ancilla 2-input OR gate (`out ← out ⊕ (a ∨ b)`) -/

/-- 6-gate zero-ancilla `AG` OR-XOR: flips `out` iff `σ a || σ b`, leaving `a` and `b` unchanged. -/
def or2G (a b out : Nat) : List AG :=
  [.x a, .x b, .ccx a b out, .x a, .x b, .x out]

theorem length_or2G (a b out : Nat) : (or2G a b out).length = 6 := rfl

theorem or2G_valid (a b out : Nat) (hab : a ≠ b) (hao : a ≠ out) (hbo : b ≠ out) :
    Valid (or2G a b out) := by
  intro g hg
  simp only [or2G, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
  · trivial
  · trivial
  · exact ⟨hao, hbo⟩
  · trivial
  · trivial
  · trivial

theorem or2G_writes (a b out : Nat) :
    WritesIn (fun i => i = a ∨ i = b ∨ i = out) (or2G a b out) := by
  intro g hg
  simp only [or2G, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [AG.tgt]

theorem or2G_touch (a b out : Nat) :
    Touch (fun i => i = a ∨ i = b ∨ i = out) (or2G a b out) := by
  intro g hg
  simp only [or2G, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [AG.all]

theorem or2G_spec (a b out : Nat) (hab : a ≠ b) (hao : a ≠ out) (hbo : b ≠ out) (σ : Asg) :
    run (or2G a b out) σ = fun i => if i = out then σ out ^^ (σ a || σ b) else σ i := by
  funext i
  simp only [or2G, run_cons, run_nil, AG.step]
  by_cases hi : i = out
  · rw [hi]
    simp only [Ne.symm hao, Ne.symm hbo, hab, Ne.symm hab, ↓reduceIte]
    cases σ a <;> cases σ b <;> cases σ out <;> rfl
  · simp only [hi, ↓reduceIte]
    by_cases ha : i = a
    · subst ha; simp [hab]
    · by_cases hb : i = b
      · subst hb; simp [ha]
      · simp [ha, hb]

/-! ## 1. Capped exact `Nat` multiplication (`cappedMulCleanG`) -/

/-- Workspace size of one double-and-add step of capped multiplication at width `W`. -/
def cmStepSize (W : Nat) : Nat := 4 * W + 7

def cmOffOvCopy (W : Nat) : Nat := W + 1
def cmOffOv1 (W : Nat) : Nat := W + 2
def cmOffDo (W : Nat) : Nat := W + 3
def cmOffC (W : Nat) : Nat := W + 4
def cmOffS (W : Nat) : Nat := 2 * W + 5
def cmOffAnd (W : Nat) : Nat := 3 * W + 5
def cmOffOv2 (W : Nat) : Nat := 3 * W + 6
def cmOffR (W : Nat) : Nat := 3 * W + 7

/-- One double-and-add step of capped multiplication at width `W`:
    reads `(Ab[0..W-1], bBit, Rb[0..W-1], ovB)` without modifying them, writes only
    `[p, p + cmStepSize W)`, and places `(R_next, ov_next)` at `(p + cmOffR W, p + cmOffOv2 W)`. -/
def cmStepG (Ab bBit Rb ovB W p : Nat) : List AG :=
  copyG Rb (p + 1) W ++
  [.cx ovB (p + cmOffOvCopy W)] ++
  or2G (p + cmOffOvCopy W) (p + W) (p + cmOffOv1 W) ++
  [.x (p + cmOffOv1 W), .ccx bBit (p + cmOffOv1 W) (p + cmOffDo W), .x (p + cmOffOv1 W)] ++
  addG p Ab (p + cmOffC W) (p + cmOffS W) W ++
  [.ccx (p + cmOffDo W) (p + cmOffC W + W) (p + cmOffAnd W)] ++
  or2G (p + cmOffOv1 W) (p + cmOffAnd W) (p + cmOffOv2 W) ++
  selG (p + cmOffDo W) (p + cmOffS W) p (p + cmOffR W) W

theorem length_cmStepG (Ab bBit Rb ovB W p : Nat) :
    (cmStepG Ab bBit Rb ovB W p).length ≤ 10 * W + 20 := by
  unfold cmStepG selG or2G
  simp only [List.length_append, length_copyG, length_addG, length_ccopyG,
    List.length_cons, List.length_nil]
  omega

theorem cmStepG_writes (Ab bBit Rb ovB W p : Nat) :
    WritesIn (fun i => p ≤ i ∧ i < p + cmStepSize W) (cmStepG Ab bBit Rb ovB W p) := by
  unfold cmStepG cmStepSize cmOffOvCopy cmOffOv1 cmOffDo cmOffC cmOffS cmOffAnd cmOffOv2 cmOffR
  refine writes_append (writes_append (writes_append (writes_append
    (writes_append (writes_append (writes_append ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact writes_mono (fun i h => by omega) (copyG_writes _ _ _)
  · intro g hg; simp only [List.mem_singleton] at hg; subst hg; simp only [AG.tgt]; omega
  · exact writes_mono (fun i h => by rcases h with rfl | rfl | rfl <;> omega) (or2G_writes _ _ _)
  · intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> simp only [AG.tgt] <;> omega
  · exact writes_mono (fun i h => by rcases h with h | h <;> omega) (addG_writes _ _ _ _ _)
  · intro g hg; simp only [List.mem_singleton] at hg; subst hg; simp only [AG.tgt]; omega
  · exact writes_mono (fun i h => by rcases h with rfl | rfl | rfl <;> omega) (or2G_writes _ _ _)
  · exact writes_mono (fun i h => by omega) (selG_writes _ _ _ _ _)

theorem cmStepG_touch (Ab bBit Rb ovB W p : Nat) :
    Touch (fun i => (p ≤ i ∧ i < p + cmStepSize W) ∨ (Ab ≤ i ∧ i < Ab + W) ∨
      i = bBit ∨ (Rb ≤ i ∧ i < Rb + W) ∨ i = ovB) (cmStepG Ab bBit Rb ovB W p) := by
  unfold cmStepG cmStepSize cmOffOvCopy cmOffOv1 cmOffDo cmOffC cmOffS cmOffAnd cmOffOv2 cmOffR
  refine touch_append (touch_append (touch_append (touch_append
    (touch_append (touch_append (touch_append ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact touch_mono (fun i h => by rcases h with h | h; exact Or.inr (Or.inr (Or.inr (Or.inl h))); exact Or.inl ⟨by omega, by omega⟩) (copyG_touch _ _ _)
  · intro g hg; simp only [List.mem_singleton] at hg; subst hg
    exact ⟨Or.inr (Or.inr (Or.inr (Or.inr rfl))), Or.inl ⟨by omega, by omega⟩⟩
  · exact touch_mono (fun i h => by rcases h with rfl | rfl | rfl <;> exact Or.inl ⟨by omega, by omega⟩) (or2G_touch _ _ _)
  · intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact Or.inl ⟨by omega, by omega⟩
    · exact ⟨Or.inr (Or.inr (Or.inl rfl)), Or.inl ⟨by omega, by omega⟩, Or.inl ⟨by omega, by omega⟩⟩
    · exact Or.inl ⟨by omega, by omega⟩
  · exact touch_mono (fun i h => by
      rcases h with h | h | h | h
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inl ⟨by omega, by omega⟩) (addG_touch _ _ _ _ _)
  · intro g hg; simp only [List.mem_singleton] at hg; subst hg
    exact ⟨Or.inl ⟨by omega, by omega⟩, Or.inl ⟨by omega, by omega⟩, Or.inl ⟨by omega, by omega⟩⟩
  · exact touch_mono (fun i h => by rcases h with rfl | rfl | rfl <;> exact Or.inl ⟨by omega, by omega⟩) (or2G_touch _ _ _)
  · exact touch_mono (fun i h => by rcases h with rfl | h | h | h <;> exact Or.inl ⟨by omega, by omega⟩) (selG_touch _ _ _ _ _)

theorem cmStepG_valid (Ab bBit Rb ovB W p : Nat)
    (hA : Out Ab W p (cmStepSize W)) (hb : bBit < p ∨ p + cmStepSize W ≤ bBit)
    (hR : Out Rb W p (cmStepSize W)) (hov : ovB < p ∨ p + cmStepSize W ≤ ovB) :
    Valid (cmStepG Ab bBit Rb ovB W p) := by
  unfold cmStepG cmStepSize cmOffOvCopy cmOffOv1 cmOffDo cmOffC cmOffS cmOffAnd cmOffOv2 cmOffR Out at *
  refine valid_append (valid_append (valid_append (valid_append
    (valid_append (valid_append (valid_append ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact copyG_valid _ _ _ (by omega)
  · intro g hg; simp only [List.mem_singleton] at hg; subst hg; simp only [AG.ok]; omega
  · exact or2G_valid _ _ _ (by omega) (by omega) (by omega)
  · intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · trivial
    · exact ⟨by omega, by omega⟩
    · trivial
  · exact addG_valid _ _ _ _ _ (by unfold DisjAdd; omega)
  · intro g hg; simp only [List.mem_singleton] at hg; subst hg; exact ⟨by omega, by omega⟩
  · exact or2G_valid _ _ _ (by omega) (by omega) (by omega)
  · exact selG_valid _ _ _ _ _ (by omega) (by omega) (by omega)

/-- Helper: value of shifted copy `T[0..W]` when `T[0] = false` and `T[1..W] = Rb[0..W-1]`. -/
private theorem val_shift1_low (σ : Asg) (p Rb W : Nat)
    (h0 : σ p = false) (hcopy : ∀ i, i < W → σ (p + 1 + i) = σ (Rb + i)) :
    val σ p W = (2 * val σ Rb W) % 2 ^ W ∧
    (W > 0 → σ (p + W) = decide (2 ^ W ≤ 2 * val σ Rb W)) := by
  have hfull : val σ p (W + 1) = 2 * val σ Rb W := by
    have hrec : ∀ k, k ≤ W → val σ p (k + 1) = 2 * val σ Rb k := by
      intro k hk
      induction k with
      | zero => simp [val, h0]
      | succ k ih =>
        rw [val_top σ p (k + 1), val_top σ Rb k, ih (by omega)]
        have hc := hcopy k (by omega)
        rw [show p + (k + 1) = p + 1 + k by omega, hc, Nat.pow_succ, Nat.mul_add]
        have hmul : 2 ^ k * 2 * (σ (Rb + k)).toNat = 2 * (2 ^ k * (σ (Rb + k)).toNat) := by
          rw [Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
        omega
    exact hrec W (Nat.le_refl W)
  have hsplit : val σ p (W + 1) = val σ p W + 2 ^ W * (σ (p + W)).toNat := val_top σ p W
  have hlt : val σ p W < 2 ^ W := val_lt σ p W
  constructor
  · rw [← hfull, hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  · intro _
    cases hbit : σ (p + W)
    · simp only [hbit, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at hsplit
      have h1 : 2 * val σ Rb W < 2 ^ W := by omega
      simp [show ¬ (2 ^ W ≤ 2 * val σ Rb W) by omega]
    · simp only [hbit, Bool.toNat_true, Nat.mul_one] at hsplit
      have h1 : 2 ^ W ≤ 2 * val σ Rb W := by omega
      simp [h1]

/-- **PROVED.** Exact semantics of one capped double-and-add step `cmStepG` (for `1 ≤ W`). -/
theorem cmStepG_spec (Ab bBit Rb ovB W p : Nat) (hW : 1 ≤ W)
    (hA : Out Ab W p (cmStepSize W)) (hb : bBit < p ∨ p + cmStepSize W ≤ bBit)
    (hR : Out Rb W p (cmStepSize W)) (hov : ovB < p ∨ p + cmStepSize W ≤ ovB)
    (σ : Asg) (hz : ∀ i, p ≤ i → i < p + cmStepSize W → σ i = false) :
    let σ' := run (cmStepG Ab bBit Rb ovB W p) σ
    let R := val σ Rb W
    let a := val σ Ab W
    let b := (σ bBit).toNat
    (∀ i, ¬ (p ≤ i ∧ i < p + cmStepSize W) → σ' i = σ i) ∧
    (σ ovB = true → σ' (p + cmOffOv2 W) = true) ∧
    (σ ovB = false →
      σ' (p + cmOffOv2 W) = decide (2 ^ W ≤ 2 * R + a * b) ∧
      (2 * R + a * b < 2 ^ W → val σ' (p + cmOffR W) W = 2 * R + a * b)) := by
  intro σ' R a b
  have hframe : ∀ i, ¬ (p ≤ i ∧ i < p + cmStepSize W) → σ' i = σ i :=
    fun i hi => run_frame (cmStepG_writes Ab bBit Rb ovB W p) σ hi
  refine ⟨hframe, ?_⟩
  unfold cmStepSize at hA hb hR hov hz; unfold Out at hA hR
  dsimp only [cmStepSize, cmOffOvCopy, cmOffOv1, cmOffDo, cmOffC, cmOffS, cmOffAnd, cmOffOv2, cmOffR] at *
  -- Step 1: copyG Rb (p + 1) W
  set σ1 := run (copyG Rb (p + 1) W) σ
  have hσ1 : ∀ i, σ1 i = if p + 1 ≤ i ∧ i < p + 1 + W then σ (Rb + (i - (p + 1))) else σ i := by
    intro i; simp only [σ1]; rw [copyG_spec Rb (p + 1) W (by omega) σ]
    split
    · next h => rw [hz i (by omega) (by omega)]; simp
    · rfl
  have hT_shift := val_shift1_low σ1 p Rb W
    (by rw [hσ1 p]; simp [show ¬ (p + 1 ≤ p ∧ p < p + 1 + W) by omega, hz p (by omega) (by omega)])
    (fun i hi => by
      rw [hσ1 (p + 1 + i), hσ1 (Rb + i)]
      simp [show p + 1 ≤ p + 1 + i ∧ p + 1 + i < p + 1 + W by omega,
        show ¬ (p + 1 ≤ Rb + i ∧ Rb + i < p + 1 + W) by omega])
  have hR1 : val σ1 Rb W = R := val_congr (fun i a1 a2 => by
    rw [hσ1 i]; simp [show ¬ (p + 1 ≤ i ∧ i < p + 1 + W) by omega])
  rw [hR1] at hT_shift
  -- Step 2: cx ovB (p + W + 1)
  set σ2 := run [.cx ovB (p + (W + 1))] σ1
  have hσ2 : ∀ i, σ2 i = if i = p + (W + 1) then σ ovB else σ1 i := by
    intro i; simp only [σ2, run_cons, run_nil, AG.step]
    by_cases hi : i = p + (W + 1)
    · subst hi
      simp only [↓reduceIte, hσ1 ovB, hσ1 (p + (W + 1)),
        show ¬ (p + 1 ≤ ovB ∧ ovB < p + 1 + W) by omega,
        show ¬ (p + 1 ≤ p + (W + 1) ∧ p + (W + 1) < p + 1 + W) by omega,
        hz (p + (W + 1)) (by omega) (by omega), Bool.false_xor]
    · simp [Ne.symm hi, hi]
  -- Step 3: or2G (p + W + 1) (p + W) (p + W + 2)
  set σ3 := run (or2G (p + (W + 1)) (p + W) (p + (W + 2))) σ2
  have hσ3_eq := or2G_spec (p + (W + 1)) (p + W) (p + (W + 2)) (by omega) (by omega) (by omega) σ2
  have hσ3 : ∀ i, σ3 i = if i = p + (W + 2) then (σ ovB || σ1 (p + W)) else σ2 i := by
    intro i; simp only [σ3]; rw [congrFun hσ3_eq i]
    split
    · next hi =>
      rw [hσ2 (p + (W + 2)), hσ2 (p + (W + 1)), hσ2 (p + W)]
      simp only [show p + (W + 2) ≠ p + (W + 1) by omega, ↓reduceIte,
        show p + W ≠ p + (W + 1) by omega, hσ1 (p + (W + 2)),
        show ¬ (p + 1 ≤ p + (W + 2) ∧ p + (W + 2) < p + 1 + W) by omega,
        hz (p + (W + 2)) (by omega) (by omega), Bool.false_xor]
    · rfl
  -- Step 4: doAdd = bBit ∧ ¬ov1 at p + (W + 3)
  set σ4 := run [.x (p + (W + 2)), .ccx bBit (p + (W + 2)) (p + (W + 3)), .x (p + (W + 2))] σ3
  have hσ4 : ∀ i, σ4 i = if i = p + (W + 3) then (σ bBit && !(σ ovB || σ1 (p + W))) else σ3 i := by
    intro i; simp only [σ4, run_cons, run_nil, AG.step]
    by_cases hi : i = p + (W + 3)
    · subst hi
      simp only [show p + (W + 3) ≠ p + (W + 2) by omega, ↓reduceIte,
        hσ3 (p + (W + 3)), hσ3 bBit, hσ3 (p + (W + 2)),
        show bBit ≠ p + (W + 2) by omega, hσ2 (p + (W + 3)), hσ2 bBit,
        show p + (W + 3) ≠ p + (W + 1) by omega, show bBit ≠ p + (W + 1) by omega,
        hσ1 (p + (W + 3)), hσ1 bBit,
        show ¬ (p + 1 ≤ p + (W + 3) ∧ p + (W + 3) < p + 1 + W) by omega,
        show ¬ (p + 1 ≤ bBit ∧ bBit < p + 1 + W) by omega,
        hz (p + (W + 3)) (by omega) (by omega), Bool.false_xor]
    · simp only [hi, ↓reduceIte]
      by_cases h2 : i = p + (W + 2)
      · subst h2; simp
      · simp [h2]
  -- Step 5: addG p Ab (p + (W + 4)) (p + (2 * W + 5)) W
  set σ5 := run (addG p Ab (p + (W + 4)) (p + (2 * W + 5)) W) σ4
  have hadd := addG_val p Ab (p + (W + 4)) (p + (2 * W + 5)) W (by unfold DisjAdd; omega) σ4
    (fun i a1 a2 => by
      rw [hσ4 i, hσ3 i, hσ2 i, hσ1 i]
      simp [show i ≠ p + (W + 3) by omega, show i ≠ p + (W + 2) by omega,
        show i ≠ p + (W + 1) by omega, show ¬ (p + 1 ≤ i ∧ i < p + 1 + W) by omega,
        hz i (by omega) (by omega)])
    (fun i a1 a2 => by
      rw [hσ4 i, hσ3 i, hσ2 i, hσ1 i]
      simp [show i ≠ p + (W + 3) by omega, show i ≠ p + (W + 2) by omega,
        show i ≠ p + (W + 1) by omega, show ¬ (p + 1 ≤ i ∧ i < p + 1 + W) by omega,
        hz i (by omega) (by omega)])
  have hc0 : σ4 (p + (W + 4)) = false := by
    rw [hσ4 (p + (W + 4)), hσ3 (p + (W + 4)), hσ2 (p + (W + 4)), hσ1 (p + (W + 4))]
    simp only [show p + (W + 4) ≠ p + (W + 3) by omega, show p + (W + 4) ≠ p + (W + 2) by omega,
      show p + (W + 4) ≠ p + (W + 1) by omega,
      show ¬ (p + 1 ≤ p + (W + 4) ∧ p + (W + 4) < p + 1 + W) by omega, ↓reduceIte]
    exact hz (p + (W + 4)) (by omega) (by omega)
  have hσ5_frame : ∀ i, ¬ ((p + (W + 4) < i ∧ i ≤ p + (W + 4) + W) ∨
      (p + (2 * W + 5) ≤ i ∧ i < p + (2 * W + 5) + W)) → σ5 i = σ4 i :=
    fun i hi => run_frame (addG_writes _ _ _ _ _) σ4 hi
  have hT4 : val σ4 p W = val σ1 p W := val_congr (fun i a1 a2 => by
    rw [hσ4 i, hσ3 i, hσ2 i]
    simp [show i ≠ p + (W + 3) by omega, show i ≠ p + (W + 2) by omega,
      show i ≠ p + (W + 1) by omega])
  have hA4 : val σ4 Ab W = a := val_congr (fun i a1 a2 => by
    rw [hσ4 i, hσ3 i, hσ2 i, hσ1 i]
    simp [show i ≠ p + (W + 3) by omega, show i ≠ p + (W + 2) by omega,
      show i ≠ p + (W + 1) by omega, show ¬ (p + 1 ≤ i ∧ i < p + 1 + W) by omega])
  change val σ5 (p + (2 * W + 5)) W + 2 ^ W * (σ5 (p + (W + 4) + W)).toNat =
    val σ4 p W + val σ4 Ab W + (σ4 (p + (W + 4))).toNat at hadd
  simp only [hT4, hA4, hc0, Bool.toNat_false, Nat.add_zero] at hadd
  have hSum5 : val σ5 (p + (2 * W + 5)) W = (val σ1 p W + a) % 2 ^ W := by
    have hlt := val_lt σ5 (p + (2 * W + 5)) W
    rw [← hadd, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  have hCout5 : σ5 (p + (W + 4) + W) = decide (2 ^ W ≤ val σ1 p W + a) := by
    have hlt := val_lt σ5 (p + (2 * W + 5)) W
    cases hbit : σ5 (p + (W + 4) + W)
    · rw [hbit] at hadd; simp only [Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at hadd
      simp [show ¬ (2 ^ W ≤ val σ1 p W + a) by omega]
    · rw [hbit] at hadd; simp only [Bool.toNat_true, Nat.mul_one] at hadd
      simp [show 2 ^ W ≤ val σ1 p W + a by omega]
  -- Step 6: ccx doAdd cOut andWire
  set σ6 := run [.ccx (p + (W + 3)) (p + (W + 4) + W) (p + (3 * W + 5))] σ5
  have hσ6 : ∀ i, σ6 i = if i = p + (3 * W + 5) then
      ((σ bBit && !(σ ovB || σ1 (p + W))) && decide (2 ^ W ≤ val σ1 p W + a)) else σ5 i := by
    intro i; simp only [σ6, run_cons, run_nil, AG.step]
    by_cases hi : i = p + (3 * W + 5)
    · subst hi
      simp only [↓reduceIte, hσ5_frame (p + (3 * W + 5)) (by omega), hσ4 (p + (3 * W + 5)),
        hσ3 (p + (3 * W + 5)), hσ2 (p + (3 * W + 5)), hσ1 (p + (3 * W + 5)),
        hσ5_frame (p + (W + 3)) (by omega), hσ4 (p + (W + 3)), hCout5,
        show p + (3 * W + 5) ≠ p + (W + 3) by omega,
        show p + (3 * W + 5) ≠ p + (W + 2) by omega,
        show p + (3 * W + 5) ≠ p + (W + 1) by omega,
        show ¬ (p + 1 ≤ p + (3 * W + 5) ∧ p + (3 * W + 5) < p + 1 + W) by omega,
        hz (p + (3 * W + 5)) (by omega) (by omega), Bool.false_xor]
    · simp [Ne.symm hi, hi]
  -- Step 7: or2G ov1 andWire ov2
  set σ7 := run (or2G (p + (W + 2)) (p + (3 * W + 5)) (p + (3 * W + 6))) σ6
  have hσ7_eq := or2G_spec (p + (W + 2)) (p + (3 * W + 5)) (p + (3 * W + 6))
    (by omega) (by omega) (by omega) σ6
  have hOv1_6 : σ6 (p + (W + 2)) = (σ ovB || σ1 (p + W)) := by
    rw [hσ6 (p + (W + 2))]; simp only [show p + (W + 2) ≠ p + (3 * W + 5) by omega, ↓reduceIte]
    rw [hσ5_frame (p + (W + 2)) (by omega), hσ4 (p + (W + 2)), hσ3 (p + (W + 2))]
    simp [show p + (W + 2) ≠ p + (W + 3) by omega]
  have hOv2_7 : σ7 (p + (3 * W + 6)) =
      ((σ ovB || σ1 (p + W)) || ((σ bBit && !(σ ovB || σ1 (p + W))) && decide (2 ^ W ≤ val σ1 p W + a))) := by
    simp only [σ7]; rw [congrFun hσ7_eq (p + (3 * W + 6))]
    simp only [↓reduceIte, hOv1_6, hσ6 (p + (3 * W + 5)), hσ6 (p + (3 * W + 6)),
      show p + (3 * W + 6) ≠ p + (3 * W + 5) by omega]
    rw [hσ5_frame (p + (3 * W + 6)) (by omega), hσ4 (p + (3 * W + 6)),
      hσ3 (p + (3 * W + 6)), hσ2 (p + (3 * W + 6)), hσ1 (p + (3 * W + 6))]
    simp only [show p + (3 * W + 6) ≠ p + (W + 3) by omega,
      show p + (3 * W + 6) ≠ p + (W + 2) by omega,
      show p + (3 * W + 6) ≠ p + (W + 1) by omega,
      show ¬ (p + 1 ≤ p + (3 * W + 6) ∧ p + (3 * W + 6) < p + 1 + W) by omega, ↓reduceIte,
      hz (p + (3 * W + 6)) (by omega) (by omega), Bool.false_xor]
  -- Step 8: selG doAdd sum T (p + (3 * W + 7)) W
  have hσ'_eq : σ' = run (selG (p + (W + 3)) (p + (2 * W + 5)) p (p + (3 * W + 7)) W) σ7 := by
    simp only [σ', cmStepG, cmOffOvCopy, cmOffOv1, cmOffDo, cmOffC, cmOffS, cmOffAnd, cmOffOv2, cmOffR,
      run_append, σ1, σ2, σ3, σ4, σ5, σ6, σ7]
  have hOv2_f : σ' (p + (3 * W + 6)) = σ7 (p + (3 * W + 6)) := by
    rw [hσ'_eq]; exact run_frame (selG_writes _ _ _ _ _) σ7 (by omega)
  have hSel : val σ' (p + (3 * W + 7)) W =
      if σ7 (p + (W + 3)) then val σ7 (p + (2 * W + 5)) W else val σ7 p W := by
    rw [hσ'_eq]
    exact selG_val (p + (W + 3)) (p + (2 * W + 5)) p (p + (3 * W + 7)) W
      (by omega) (by omega) (by omega) (by omega) σ7 (fun i a1 a2 => by
        simp only [σ7]; rw [congrFun hσ7_eq i]; simp only [show i ≠ p + (3 * W + 6) by omega, ↓reduceIte]
        rw [hσ6 i]; simp only [show i ≠ p + (3 * W + 5) by omega, ↓reduceIte]
        rw [hσ5_frame i (by omega), hσ4 i, hσ3 i, hσ2 i, hσ1 i]
        simp [show i ≠ p + (W + 3) by omega, show i ≠ p + (W + 2) by omega,
          show i ≠ p + (W + 1) by omega,
          show ¬ (p + 1 ≤ i ∧ i < p + 1 + W) by omega, hz i (by omega) (by omega)])
  have hDo7 : σ7 (p + (W + 3)) = (σ bBit && !(σ ovB || σ1 (p + W))) := by
    simp only [σ7]; rw [congrFun hσ7_eq (p + (W + 3))]; simp only [show p + (W + 3) ≠ p + (3 * W + 6) by omega, ↓reduceIte]
    rw [hσ6 (p + (W + 3))]; simp only [show p + (W + 3) ≠ p + (3 * W + 5) by omega, ↓reduceIte]
    rw [hσ5_frame (p + (W + 3)) (by omega), hσ4 (p + (W + 3))]; simp
  have hS7 : val σ7 (p + (2 * W + 5)) W = (val σ1 p W + a) % 2 ^ W := by
    rw [← hSum5]
    exact val_congr (fun i a1 a2 => by
      simp only [σ7]; rw [congrFun hσ7_eq i]
      simp only [show i ≠ p + (3 * W + 6) by omega, ↓reduceIte]
      rw [hσ6 i]; simp [show i ≠ p + (3 * W + 5) by omega])
  have hT7 : val σ7 p W = val σ1 p W := by
    rw [← hT4]
    exact val_congr (fun i a1 a2 => by
      simp only [σ7]; rw [congrFun hσ7_eq i]; simp only [show i ≠ p + (3 * W + 6) by omega, ↓reduceIte]
      rw [hσ6 i]; simp only [show i ≠ p + (3 * W + 5) by omega, ↓reduceIte]
      exact hσ5_frame i (by omega))
  -- Combine cases!
  constructor
  · intro hovT; rw [hOv2_f, hOv2_7, hovT]; simp
  · intro hovF
    rw [hOv2_f, hOv2_7, hovF, Bool.false_or, hT_shift.2 (by omega), hT_shift.1]
    by_cases h2R : 2 ^ W ≤ 2 * R
    · simp only [h2R, decide_true, Bool.true_or, true_and]
      have hbig : 2 ^ W ≤ 2 * R + a * b := by omega
      constructor
      · simp [hbig]
      · intro hlt; omega
    · simp only [h2R, decide_false, Bool.false_or, Bool.not_false, Bool.and_true]
      have h2R_lt : 2 * R < 2 ^ W := by omega
      rw [Nat.mod_eq_of_lt h2R_lt]
      cases hbval : σ bBit
      · have hb0 : b = 0 := by simp [b, hbval]
        simp only [Bool.false_and, hb0, Nat.mul_zero, Nat.add_zero]
        constructor
        · simp [h2R]
        · intro _
          rw [hSel, hDo7, hovF, hT_shift.2 (by omega), hbval]
          simp [hT7, hT_shift.1, Nat.mod_eq_of_lt h2R_lt]
      · have hb1 : b = 1 := by simp [b, hbval]
        simp only [Bool.true_and, hb1, Nat.mul_one]
        constructor
        · trivial
        · intro hlt
          rw [hSel, hDo7, hovF, hT_shift.2 (by omega), hbval]
          simp only [h2R, decide_false, Bool.false_or, Bool.not_false, Bool.and_true, ↓reduceIte]
          rw [hS7, hT_shift.1, Nat.mod_eq_of_lt h2R_lt, Nat.mod_eq_of_lt hlt]

/-- `k`-step MSB-first loop of `cmStepG` processing bits `k - 1` down to `0` of `Bb`. -/
def cmLoopG (Ab Bb W : Nat) : Nat → Nat → Nat → Nat → List AG
  | 0, _, _, _ => []
  | k + 1, Rb, ovB, p =>
      cmStepG Ab (Bb + k) Rb ovB W p ++
      cmLoopG Ab Bb W k (p + cmOffR W) (p + cmOffOv2 W) (p + cmStepSize W)

def cmFinalR (W : Nat) : Nat → Nat → Nat → Nat
  | 0, Rb, _ => Rb
  | k + 1, _, p => cmFinalR W k (p + cmOffR W) (p + cmStepSize W)

def cmFinalOv (W : Nat) : Nat → Nat → Nat → Nat
  | 0, ovB, _ => ovB
  | k + 1, _, p => cmFinalOv W k (p + cmOffOv2 W) (p + cmStepSize W)

theorem length_cmLoopG (Ab Bb W : Nat) : ∀ k Rb ovB p,
    (cmLoopG Ab Bb W k Rb ovB p).length ≤ k * (10 * W + 20)
  | 0, _, _, _ => by simp [cmLoopG]
  | k + 1, Rb, ovB, p => by
    simp only [cmLoopG, List.length_append]
    have h1 := length_cmStepG Ab (Bb + k) Rb ovB W p
    have h2 := length_cmLoopG Ab Bb W k (p + cmOffR W) (p + cmOffOv2 W) (p + cmStepSize W)
    rw [Nat.add_mul, Nat.one_mul]; omega

theorem cmLoopG_writes (Ab Bb W : Nat) : ∀ k Rb ovB p,
    WritesIn (fun i => p ≤ i ∧ i < p + k * cmStepSize W) (cmLoopG Ab Bb W k Rb ovB p)
  | 0, _, _, _ => fun _ h => absurd h List.not_mem_nil
  | k + 1, Rb, ovB, p => by
    unfold cmLoopG
    refine writes_append
      (writes_mono (fun i h => by rw [Nat.add_mul, Nat.one_mul]; omega) (cmStepG_writes _ _ _ _ _ _))
      (writes_mono (fun i h => by rw [Nat.add_mul, Nat.one_mul]; omega) (cmLoopG_writes Ab Bb W k _ _ _))

theorem cmLoopG_valid (Ab Bb W : Nat) : ∀ k Rb ovB p,
    Out Ab W p (k * cmStepSize W) → Out Bb k p (k * cmStepSize W) →
    Out Rb W p (k * cmStepSize W) → (ovB < p ∨ p + k * cmStepSize W ≤ ovB) →
    Valid (cmLoopG Ab Bb W k Rb ovB p)
  | 0, _, _, _, _, _, _, _ => fun _ h => absurd h List.not_mem_nil
  | k + 1, Rb, ovB, p, hA, hB, hR, hov => by
    unfold cmLoopG Out at *
    have hmul : (k + 1) * cmStepSize W = k * cmStepSize W + cmStepSize W := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [hmul] at hA hB hR hov
    refine valid_append
      (cmStepG_valid Ab (Bb + k) Rb ovB W p
        (by unfold Out; omega) (by omega) (by unfold Out; omega) (by omega))
      (cmLoopG_valid Ab Bb W k (p + cmOffR W) (p + cmOffOv2 W) (p + cmStepSize W)
        (by unfold Out; omega) (by unfold Out; omega)
        (by unfold Out cmOffR cmStepSize; omega)
        (by unfold cmOffOv2 cmStepSize; omega))

theorem cmLoopG_spec (Ab Bb W : Nat) (hW : 1 ≤ W) : ∀ k Rb ovB p,
    Out Ab W p (k * cmStepSize W) → Out Bb k p (k * cmStepSize W) →
    Out Rb W p (k * cmStepSize W) → (ovB < p ∨ p + k * cmStepSize W ≤ ovB) →
    ∀ σ, (∀ i, p ≤ i → i < p + k * cmStepSize W → σ i = false) →
    let σ' := run (cmLoopG Ab Bb W k Rb ovB p) σ
    let a := val σ Ab W
    let b := val σ Bb k
    let R0 := val σ Rb W
    (∀ i, ¬ (p ≤ i ∧ i < p + k * cmStepSize W) → σ' i = σ i) ∧
    (σ ovB = true → σ' (cmFinalOv W k ovB p) = true) ∧
    (σ ovB = false →
      σ' (cmFinalOv W k ovB p) = decide (2 ^ W ≤ R0 * 2 ^ k + a * b) ∧
      (R0 * 2 ^ k + a * b < 2 ^ W → val σ' (cmFinalR W k Rb p) W = R0 * 2 ^ k + a * b))
  | 0, Rb, ovB, p, _, _, _, _, σ, _ => by
    simp only [cmLoopG, run_nil, cmFinalOv, cmFinalR, Nat.pow_zero, Nat.mul_one, Nat.zero_mul, Nat.add_zero]
    have hB0 : val σ Bb 0 = 0 := rfl
    rw [hB0, Nat.mul_zero, Nat.add_zero]
    refine ⟨fun _ _ => trivial, fun h => h, fun h => ⟨?_, fun _ => rfl⟩⟩
    have hlt : val σ Rb W < 2 ^ W := val_lt σ Rb W
    simp [h, show ¬ (2 ^ W ≤ val σ Rb W) by omega]
  | k + 1, Rb, ovB, p, hA, hB, hR, hov, σ, hz => by
    have hmul : (k + 1) * cmStepSize W = k * cmStepSize W + cmStepSize W := by
      rw [Nat.add_mul, Nat.one_mul]
    unfold Out at hA hB hR
    rw [hmul] at hA hB hR hov hz
    have hstep := cmStepG_spec Ab (Bb + k) Rb ovB W p hW
      (by unfold Out; omega) (by omega) (by unfold Out; omega) (by omega)
      σ (fun i a1 a2 => hz i a1 (by omega))
    set σ1 := run (cmStepG Ab (Bb + k) Rb ovB W p) σ
    have hrec := cmLoopG_spec Ab Bb W hW k (p + cmOffR W) (p + cmOffOv2 W) (p + cmStepSize W)
      (by unfold Out; omega) (by unfold Out; omega)
      (by unfold Out cmOffR cmStepSize; omega) (by unfold cmOffOv2 cmStepSize; omega)
      σ1 (fun i a1 a2 => by
        rw [hstep.1 i (by omega)]; exact hz i (by omega) (by omega))
    have hA1 : val σ1 Ab W = val σ Ab W :=
      val_congr (fun i a1 a2 => hstep.1 i (by omega))
    have hB1 : val σ1 Bb k = val σ Bb k :=
      val_congr (fun i a1 a2 => hstep.1 i (by omega))
    have hBsplit : val σ Bb (k + 1) = val σ Bb k + 2 ^ k * (σ (Bb + k)).toNat := val_top σ Bb k
    have hcomb : val σ Rb W * 2 ^ (k + 1) + val σ Ab W * val σ Bb (k + 1) =
        (2 * val σ Rb W + val σ Ab W * (σ (Bb + k)).toNat) * 2 ^ k + val σ Ab W * val σ Bb k := by
      rw [hBsplit, Nat.pow_succ, Nat.mul_add, Nat.add_mul]
      have h1 : val σ Rb W * (2 ^ k * 2) = 2 * val σ Rb W * 2 ^ k := by
        rw [Nat.mul_comm (2 ^ k) 2, ← Nat.mul_assoc, Nat.mul_comm (val σ Rb W) 2]
      have h2 : val σ Ab W * (2 ^ k * (σ (Bb + k)).toNat) =
          val σ Ab W * (σ (Bb + k)).toNat * 2 ^ k := by
        rw [Nat.mul_comm (2 ^ k), Nat.mul_assoc]
      omega
    simp only [cmLoopG, run_append, cmFinalOv, cmFinalR]
    refine ⟨fun i hi => by
      rw [hmul] at hi
      rw [hrec.1 i (by omega), hstep.1 i (by omega)], ?_, ?_⟩
    · intro hovT
      exact hrec.2.1 (hstep.2.1 hovT)
    · intro hovF
      obtain ⟨hov1, hval1⟩ := hstep.2.2 hovF
      rw [hA1, hB1] at hrec
      by_cases hbig : 2 ^ W ≤ 2 * val σ Rb W + val σ Ab W * (σ (Bb + k)).toNat
      · have hov1T : σ1 (p + cmOffOv2 W) = true := by rw [hov1]; simp [hbig]
        have hpos : 1 ≤ 2 ^ k := Nat.two_pow_pos k
        have hbig2 : 2 ^ W ≤ val σ Rb W * 2 ^ (k + 1) + val σ Ab W * val σ Bb (k + 1) := by
          rw [hcomb]
          have : 2 ^ W ≤ (2 * val σ Rb W + val σ Ab W * (σ (Bb + k)).toNat) * 2 ^ k :=
            Nat.le_trans hbig (Nat.le_mul_of_pos_right _ hpos)
          omega
        exact ⟨by rw [hrec.2.1 hov1T]; simp [hbig2], fun hlt => by omega⟩
      · have hlt1 : 2 * val σ Rb W + val σ Ab W * (σ (Bb + k)).toNat < 2 ^ W := by omega
        have hov1F : σ1 (p + cmOffOv2 W) = false := by rw [hov1]; simp [hbig]
        obtain ⟨hrecOv, hrecVal⟩ := hrec.2.2 hov1F
        rw [hval1 hlt1, ← hcomb] at hrecOv hrecVal
        exact ⟨hrecOv, hrecVal⟩

/-- Workspace size of `cappedMulCleanG` at width `W`: initial zero `(R0, ov0)` + `W` steps. -/
def cappedMulSize (W : Nat) : Nat := (W + 1) + W * cmStepSize W

/-- Clean-ancilla Bennett capped multiplication:
    XORs `(a * b) % 2^W` into `outR` (when `a * b < 2^W`) and `decide (2^W ≤ a * b)` into `outOv`,
    restoring all `cappedMulSize W` scratch wires to `false`. -/
def cappedMulCleanG (Ab Bb outR outOv W p : Nat) : List AG :=
  let fwd := cmLoopG Ab Bb W W p (p + W) (p + (W + 1))
  let fR := cmFinalR W W p (p + (W + 1))
  let fOv := cmFinalOv W W (p + W) (p + (W + 1))
  fwd ++ copyG fR outR W ++ [.cx fOv outOv] ++ fwd.reverse

theorem length_cappedMulCleanG_poly (Ab Bb outR outOv W p : Nat) :
    (cappedMulCleanG Ab Bb outR outOv W p).length ≤ 60 * (W + 1) ^ 2 := by
  unfold cappedMulCleanG
  simp only [List.length_append, List.length_reverse, length_copyG,
    List.length_cons, List.length_nil]
  have hloop := length_cmLoopG Ab Bb W W p (p + W) (p + (W + 1))
  have h1 : W * (10 * W + 20) ≤ 29 * (W + 1) ^ 2 := by
    calc W * (10 * W + 20) ≤ (W + 1) * (29 * (W + 1)) := Nat.mul_le_mul (by omega) (by omega)
      _ = 29 * (W + 1) ^ 2 := by rw [Nat.pow_two, Nat.mul_left_comm]
  have h2 : W + 1 ≤ (W + 1) ^ 2 := by
    rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos W)
  omega

theorem cmFinalR_range (W base : Nat) : ∀ k Rb p,
    base ≤ p → base ≤ Rb → Rb + W ≤ p + k * cmStepSize W →
    base ≤ cmFinalR W k Rb p ∧ cmFinalR W k Rb p + W ≤ p + k * cmStepSize W
  | 0, Rb, p, _, h1, h2 => ⟨h1, by simpa [cmFinalR] using h2⟩
  | k + 1, Rb, p, hbp, _, _ => by
    have hmul : (k + 1) * cmStepSize W = k * cmStepSize W + cmStepSize W := by
      rw [Nat.add_mul, Nat.one_mul]
    have h := cmFinalR_range W base k (p + cmOffR W) (p + cmStepSize W)
      (by omega) (by omega) (by unfold cmOffR cmStepSize; omega)
    simpa [cmFinalR, hmul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

theorem cmFinalOv_range (W base : Nat) : ∀ k ovB p,
    base ≤ p → base ≤ ovB → ovB < p + k * cmStepSize W →
    base ≤ cmFinalOv W k ovB p ∧ cmFinalOv W k ovB p < p + k * cmStepSize W
  | 0, ovB, p, _, h1, h2 => ⟨h1, by simpa [cmFinalOv] using h2⟩
  | k + 1, ovB, p, hbp, _, _ => by
    have hmul : (k + 1) * cmStepSize W = k * cmStepSize W + cmStepSize W := by
      rw [Nat.add_mul, Nat.one_mul]
    have h := cmFinalOv_range W base k (p + cmOffOv2 W) (p + cmStepSize W)
      (by omega) (by omega) (by unfold cmOffOv2 cmStepSize; omega)
    simpa [cmFinalOv, hmul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

theorem cmLoopG_touch (Ab Bb W : Nat) : ∀ k Rb ovB p,
    Touch (fun i => (p ≤ i ∧ i < p + k * cmStepSize W) ∨ (Ab ≤ i ∧ i < Ab + W) ∨
      (Bb ≤ i ∧ i < Bb + k) ∨ (Rb ≤ i ∧ i < Rb + W) ∨ i = ovB) (cmLoopG Ab Bb W k Rb ovB p)
  | 0, _, _, _ => fun _ h => absurd h List.not_mem_nil
  | k + 1, Rb, ovB, p => by
    have hmul : (k + 1) * cmStepSize W = k * cmStepSize W + cmStepSize W := by
      rw [Nat.add_mul, Nat.one_mul]
    unfold cmLoopG
    refine touch_append ?_ ?_
    · exact touch_mono (fun i hi => by
        rcases hi with h | h | rfl | h | rfl
        · exact Or.inl ⟨h.1, by rw [hmul]; omega⟩
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))) (cmStepG_touch _ _ _ _ _ _)
    · exact touch_mono (fun i hi => by
        rcases hi with h | h | h | h | rfl
        · exact Or.inl ⟨by omega, by rw [hmul]; omega⟩
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl ⟨h.1, by omega⟩))
        · unfold cmOffR at h; exact Or.inl ⟨by omega, by unfold cmStepSize at *; rw [hmul]; omega⟩
        · unfold cmOffOv2; exact Or.inl ⟨by omega, by unfold cmStepSize at *; rw [hmul]; omega⟩)
        (cmLoopG_touch Ab Bb W k _ _ _)

theorem cappedMulCleanG_touch (Ab Bb outR outOv W p : Nat) :
    Touch (fun i => (p ≤ i ∧ i < p + cappedMulSize W) ∨ (Ab ≤ i ∧ i < Ab + W) ∨
      (Bb ≤ i ∧ i < Bb + W) ∨ (outR ≤ i ∧ i < outR + W) ∨ i = outOv)
      (cappedMulCleanG Ab Bb outR outOv W p) := by
  have hfr := cmFinalR_range W p W p (p + (W + 1)) (by omega) (Nat.le_refl p) (by omega)
  have hfo := cmFinalOv_range W p W (p + W) (p + (W + 1)) (by omega) (by omega) (by omega)
  unfold cappedMulCleanG cappedMulSize
  have htf : Touch (fun i => (p ≤ i ∧ i < p + ((W + 1) + W * cmStepSize W)) ∨
      (Ab ≤ i ∧ i < Ab + W) ∨ (Bb ≤ i ∧ i < Bb + W) ∨ (outR ≤ i ∧ i < outR + W) ∨ i = outOv)
      (cmLoopG Ab Bb W W p (p + W) (p + (W + 1))) :=
    touch_mono (fun i hi => by
      rcases hi with h | h | h | h | rfl
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inl ⟨by omega, by omega⟩) (cmLoopG_touch _ _ _ _ _ _ _)
  refine touch_append (touch_append (touch_append htf ?_) ?_) (touch_reverse htf)
  · exact touch_mono (fun i hi => by
      rcases hi with h | h
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))) (copyG_touch _ _ _)
  · intro g hg; simp only [List.mem_singleton] at hg; subst hg
    exact ⟨Or.inl ⟨by omega, by omega⟩, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩

theorem cappedMulCleanG_valid (Ab Bb outR outOv W p : Nat)
    (hA : Out Ab W p (cappedMulSize W)) (hB : Out Bb W p (cappedMulSize W))
    (hR : Out outR W p (cappedMulSize W)) (hov : outOv < p ∨ p + cappedMulSize W ≤ outOv) :
    Valid (cappedMulCleanG Ab Bb outR outOv W p) := by
  have hfr := cmFinalR_range W p W p (p + (W + 1)) (by omega) (Nat.le_refl p) (by omega)
  have hfo := cmFinalOv_range W p W (p + W) (p + (W + 1)) (by omega) (by omega) (by omega)
  unfold cappedMulSize at hA hB hR hov; unfold Out at hA hB hR
  have hvf := cmLoopG_valid Ab Bb W W p (p + W) (p + (W + 1))
    (by unfold Out; omega) (by unfold Out; omega) (by unfold Out; omega) (by omega)
  unfold cappedMulCleanG
  refine valid_append (valid_append (valid_append hvf ?_) ?_) (valid_reverse hvf)
  · exact copyG_valid _ _ _ (by omega)
  · intro g hg; simp only [List.mem_singleton] at hg; subst hg; simp only [AG.ok]; omega

theorem cappedMulCleanG_writes (Ab Bb outR outOv W p : Nat) :
    WritesIn (fun i => (p ≤ i ∧ i < p + cappedMulSize W) ∨ (outR ≤ i ∧ i < outR + W) ∨ i = outOv)
      (cappedMulCleanG Ab Bb outR outOv W p) := by
  unfold cappedMulCleanG cappedMulSize
  have hwf : WritesIn (fun i => (p ≤ i ∧ i < p + ((W + 1) + W * cmStepSize W)) ∨ (outR ≤ i ∧ i < outR + W) ∨ i = outOv) (cmLoopG Ab Bb W W p (p + W) (p + (W + 1))) :=
    writes_mono (fun i h => Or.inl ⟨by omega, by omega⟩) (cmLoopG_writes Ab Bb W W p (p + W) (p + (W + 1)))
  refine writes_append (writes_append (writes_append hwf ?_) ?_) (writes_reverse hwf)
  · exact writes_mono (fun i h => Or.inr (Or.inl h)) (copyG_writes _ _ _)
  · intro g hg; simp only [List.mem_singleton] at hg; subst hg; exact Or.inr (Or.inr rfl)

/-- **PROVED.** Clean-ancilla capped multiplication spec. -/
theorem cappedMulCleanG_spec (Ab Bb outR outOv W p : Nat) (hW : 1 ≤ W)
    (hA : Out Ab W p (cappedMulSize W)) (hB : Out Bb W p (cappedMulSize W))
    (hR : Out outR W p (cappedMulSize W)) (hov : outOv < p ∨ p + cappedMulSize W ≤ outOv)
    (hRA : outR + W ≤ Ab ∨ Ab + W ≤ outR) (hRB : outR + W ≤ Bb ∨ Bb + W ≤ outR)
    (hovA : outOv < Ab ∨ Ab + W ≤ outOv) (hovB : outOv < Bb ∨ Bb + W ≤ outOv)
    (hovR : outOv < outR ∨ outR + W ≤ outOv)
    (σ : Asg) (hz : ∀ i, p ≤ i → i < p + cappedMulSize W → σ i = false)
    (hzR : ∀ i, outR ≤ i → i < outR + W → σ i = false) (hzOv : σ outOv = false) :
    let σ' := run (cappedMulCleanG Ab Bb outR outOv W p) σ
    let a := val σ Ab W
    let b := val σ Bb W
    (∀ i, ¬ ((outR ≤ i ∧ i < outR + W) ∨ i = outOv) → σ' i = σ i) ∧
    σ' outOv = decide (2 ^ W ≤ a * b) ∧
    (a * b < 2 ^ W → val σ' outR W = a * b) := by
  intro σ' a b
  have hfr := cmFinalR_range W p W p (p + (W + 1)) (by omega) (Nat.le_refl p) (by omega)
  have hfo := cmFinalOv_range W p W (p + W) (p + (W + 1)) (by omega) (by omega) (by omega)
  unfold cappedMulSize at hA hB hR hov hz; unfold Out at hA hB hR
  set fwd := cmLoopG Ab Bb W W p (p + W) (p + (W + 1))
  set fR := cmFinalR W W p (p + (W + 1))
  set fOv := cmFinalOv W W (p + W) (p + (W + 1))
  have hvf := cmLoopG_valid Ab Bb W W p (p + W) (p + (W + 1))
    (by unfold Out; omega) (by unfold Out; omega) (by unfold Out; omega) (by omega)
  have hfwd := cmLoopG_spec Ab Bb W hW W p (p + W) (p + (W + 1))
    (by unfold Out; omega) (by unfold Out; omega) (by unfold Out; omega) (by omega)
    σ (fun i a1 a2 => hz i (by omega) (by omega))
  have hR0 : val σ p W = 0 := val_zero (fun i a1 a2 => hz i a1 (by omega))
  have hov0 : σ (p + W) = false := hz (p + W) (by omega) (by omega)
  set σ1 := run fwd σ
  obtain ⟨hov1, hval1⟩ := hfwd.2.2 hov0
  rw [hR0, Nat.zero_mul, Nat.zero_add] at hov1 hval1
  set mid := copyG fR outR W ++ [.cx fOv outOv]
  set σ2 := run mid σ1
  have hσ2 : ∀ i, σ2 i =
      if i = outOv then σ1 fOv
      else if outR ≤ i ∧ i < outR + W then σ1 (fR + (i - outR))
      else σ1 i := by
    intro i
    simp only [σ2, mid, run_append, run_cons, run_nil, AG.step]
    have hcp := copyG_spec fR outR W (by omega) σ1
    by_cases hi : i = outOv
    · rw [hi]; simp only [↓reduceIte]
      rw [hcp outOv, hcp fOv]
      simp only [show ¬ (outR ≤ outOv ∧ outOv < outR + W) by omega, ↓reduceIte,
        show ¬ (outR ≤ fOv ∧ fOv < outR + W) by omega]
      rw [show σ1 outOv = σ outOv from hfwd.1 outOv (by omega), hzOv, Bool.false_xor]
    · simp only [hi, Ne.symm hi, ↓reduceIte]
      rw [hcp i]
      by_cases hr : outR ≤ i ∧ i < outR + W
      · simp only [hr, and_self, ↓reduceIte]
        rw [show σ1 i = σ i from hfwd.1 i (by omega), hzR i hr.1 hr.2, Bool.false_xor]
      · simp only [hr, ↓reduceIte]
  have htouch_fwd : Touch (fun i => ¬ ((outR ≤ i ∧ i < outR + W) ∨ i = outOv)) fwd :=
    touch_mono (fun i hi => by rcases hi with h | h | h | h | rfl <;> omega)
      (cmLoopG_touch Ab Bb W W p (p + W) (p + (W + 1)))
  have hrev := run_reverse_on_disjoint fwd hvf htouch_fwd σ σ2
    (fun i hi => by
      rw [hσ2 i]
      by_cases h1 : i = outOv
      · exact absurd (Or.inr h1) hi
      · by_cases h2 : outR ≤ i ∧ i < outR + W
        · exact absurd (Or.inl h2) hi
        · simp [h1, h2]; rfl)
  have hσ'_eq : σ' = run fwd.reverse σ2 := by
    simp only [σ', cappedMulCleanG, run_append, σ2, mid, σ1, fwd, fR, fOv]
  refine ⟨fun i hi => by rw [hσ'_eq, hrev.1 i hi], ?_, ?_⟩
  · rw [hσ'_eq, hrev.2 outOv (fun h => h (Or.inr rfl)), hσ2 outOv]; simp only [↓reduceIte]; exact hov1
  · intro hlt
    rw [← hval1 hlt]
    have hbits : ∀ k, k ≤ W → val σ' outR k = val σ1 fR k := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [val_top, val_top, ih (by omega)]
        congr 2
        rw [hσ'_eq, hrev.2 (outR + k) (fun h => h (Or.inl ⟨by omega, by omega⟩)), hσ2 (outR + k)]
        simp [show outR + k ≠ outOv by omega, show outR ≤ outR + k ∧ outR + k < outR + W by omega,
          show outR + k - outR = k by omega]
    exact hbits W (Nat.le_refl W)

/-! ## 2. Capped exact power comparison `decide (t ^ e ≤ N)` (`cappedPowLeG`) -/

def cpChainSize (W e : Nat) : Nat := (e + 1) * (W + 2) + cappedMulSize W
def cpAcc (W j : Nat) : Nat := j * (W + 2)
def cpOvLoc (W j : Nat) : Nat := j * (W + 2) + W
def cpOv (W j : Nat) : Nat := j * (W + 2) + (W + 1)

def cpLoopG (Tb W p pMul : Nat) : Nat → List AG
  | 0 => [.x p]
  | j + 1 =>
      cpLoopG Tb W p pMul j ++
      cappedMulCleanG (p + cpAcc W j) Tb (p + cpAcc W (j + 1)) (p + cpOvLoc W (j + 1)) W pMul ++
      or2G (p + cpOv W j) (p + cpOvLoc W (j + 1)) (p + cpOv W (j + 1))

theorem length_cpLoopG_le (Tb W p pMul : Nat) : ∀ j,
    (cpLoopG Tb W p pMul j).length ≤ j * (60 * (W + 1) ^ 2 + 6) + 1
  | 0 => by simp [cpLoopG]
  | j + 1 => by
    simp only [cpLoopG, List.length_append, length_or2G]
    have ih := length_cpLoopG_le Tb W p pMul j
    have hm := length_cappedMulCleanG_poly (p + cpAcc W j) Tb (p + cpAcc W (j + 1)) (p + cpOvLoc W (j + 1)) W pMul
    rw [Nat.add_mul, Nat.one_mul]; omega

theorem cpLoopG_writes (Tb W p pMul : Nat) (hp : p ≤ pMul) : ∀ j,
    p + (j + 1) * (W + 2) ≤ pMul →
    WritesIn (fun i => (p ≤ i ∧ i < p + (j + 1) * (W + 2)) ∨ (pMul ≤ i ∧ i < pMul + cappedMulSize W))
      (cpLoopG Tb W p pMul j)
  | 0, _ => fun g hg => by
    simp only [cpLoopG, List.mem_singleton] at hg; subst hg; simp only [AG.tgt]; exact Or.inl ⟨by omega, by omega⟩
  | j + 1, hj => by
    unfold cpLoopG
    have hmul : (j + 1 + 1) * (W + 2) = (j + 1) * (W + 2) + (W + 2) := by rw [Nat.add_mul, Nat.one_mul]
    have hmul1 : (j + 1) * (W + 2) = j * (W + 2) + (W + 2) := by rw [Nat.add_mul, Nat.one_mul]
    refine writes_append (writes_append ?_ ?_) ?_
    · exact writes_mono (fun i h => by rcases h with h | h; exact Or.inl ⟨h.1, by omega⟩; exact Or.inr h)
        (cpLoopG_writes Tb W p pMul hp j (by omega))
    · exact writes_mono (fun i h => by
        unfold cpAcc cpOvLoc at h
        rcases h with h | h | rfl
        · exact Or.inr h
        · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inl ⟨by omega, by omega⟩) (cappedMulCleanG_writes _ _ _ _ _ _)
    · exact writes_mono (fun i h => by
        unfold cpOv cpOvLoc at h
        rcases h with rfl | rfl | rfl <;> exact Or.inl ⟨by omega, by omega⟩) (or2G_writes _ _ _)

theorem cpLoopG_touch (Tb W p pMul : Nat) : ∀ j,
    Touch (fun i => (p ≤ i ∧ i < p + (j + 1) * (W + 2)) ∨ (pMul ≤ i ∧ i < pMul + cappedMulSize W) ∨
      (Tb ≤ i ∧ i < Tb + W)) (cpLoopG Tb W p pMul j)
  | 0 => fun g hg => by
    simp only [cpLoopG, List.mem_singleton] at hg; subst hg; simp only [AG.all]; exact Or.inl ⟨by omega, by omega⟩
  | j + 1 => by
    unfold cpLoopG
    have hmul : (j + 1 + 1) * (W + 2) = (j + 1) * (W + 2) + (W + 2) := by rw [Nat.add_mul, Nat.one_mul]
    have hmul1 : (j + 1) * (W + 2) = j * (W + 2) + (W + 2) := by rw [Nat.add_mul, Nat.one_mul]
    refine touch_append (touch_append ?_ ?_) ?_
    · exact touch_mono (fun i h => by
        rcases h with h | h | h
        · exact Or.inl ⟨h.1, by omega⟩
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)) (cpLoopG_touch Tb W p pMul j)
    · exact touch_mono (fun i h => by
        unfold cpAcc cpOvLoc at h
        rcases h with h | h | h | h | rfl
        · exact Or.inr (Or.inl h)
        · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inr (Or.inr h)
        · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inl ⟨by omega, by omega⟩) (cappedMulCleanG_touch _ _ _ _ _ _)
    · exact touch_mono (fun i h => by
        unfold cpOv cpOvLoc at h
        rcases h with rfl | rfl | rfl <;> exact Or.inl ⟨by omega, by omega⟩) (or2G_touch _ _ _)

theorem cpLoopG_valid (Tb W p pMul e : Nat) (hT : Out Tb W p (cpChainSize W e))
    (hpMul : pMul = p + (e + 1) * (W + 2)) : ∀ j, j ≤ e →
    Valid (cpLoopG Tb W p pMul j)
  | 0, _ => fun g hg => by simp only [cpLoopG, List.mem_singleton] at hg; subst hg; trivial
  | j + 1, hj => by
    subst hpMul
    unfold cpLoopG
    unfold cpChainSize Out at hT
    have hjle : (j + 1 + 1) * (W + 2) ≤ (e + 1) * (W + 2) := Nat.mul_le_mul_right _ (by omega)
    have hmul1 : (j + 1) * (W + 2) = j * (W + 2) + (W + 2) := by rw [Nat.add_mul, Nat.one_mul]
    have hmul2 : (j + 1 + 1) * (W + 2) = (j + 1) * (W + 2) + (W + 2) := by rw [Nat.add_mul, Nat.one_mul]
    refine valid_append (valid_append (cpLoopG_valid Tb W p (p + (e + 1) * (W + 2)) e
      (by unfold cpChainSize Out; exact hT) rfl j (by omega)) ?_) ?_
    · exact cappedMulCleanG_valid _ _ _ _ _ _
        (by unfold Out cpAcc; omega) (by unfold Out; omega)
        (by unfold Out cpAcc; omega) (by unfold cpOvLoc; omega)
    · exact or2G_valid _ _ _ (by unfold cpOv cpOvLoc; omega)
        (by unfold cpOv; omega) (by unfold cpOv cpOvLoc; omega)

theorem cpLoopG_spec (Tb W p pMul e : Nat) (hW : 1 ≤ W) (hT : Out Tb W p (cpChainSize W e))
    (hpMul : pMul = p + (e + 1) * (W + 2)) (σ : Asg)
    (hz : ∀ i, p ≤ i → i < p + cpChainSize W e → σ i = false) :
    ∀ j, j ≤ e →
    let σ' := run (cpLoopG Tb W p pMul j) σ
    let t := val σ Tb W
    (∀ i, ¬ (p ≤ i ∧ i < p + (j + 1) * (W + 2)) → σ' i = σ i) ∧
    σ' (p + cpOv W j) = decide (2 ^ W ≤ t ^ j) ∧
    (t ^ j < 2 ^ W → val σ' (p + cpAcc W j) W = t ^ j)
  | 0, _ => by
    subst hpMul
    have h1lt : 1 < 2 ^ W := by
      have : 2 ^ 1 ≤ 2 ^ W := Nat.pow_le_pow_right (by omega) hW
      omega
    have hval1 : val (run [AG.x p] σ) p W = 1 := by
      have hbit : ∀ i, i < W → run [AG.x p] σ (p + i) = decide (i = 0) := by
        intro i hi; simp only [run_cons, run_nil, AG.step]
        by_cases h0 : i = 0
        · subst h0; simp [hz p (by omega) (by unfold cpChainSize; have hle : W + 2 ≤ (e + 1) * (W + 2) := Nat.le_mul_of_pos_left (W + 2) (Nat.succ_pos e); omega)]
        · simp [show p + i ≠ p by omega, hz (p + i) (by omega) (by unfold cpChainSize; have hle : W + 2 ≤ (e + 1) * (W + 2) := Nat.le_mul_of_pos_left (W + 2) (Nat.succ_pos e); omega), h0]
      have hrec : ∀ k, 1 ≤ k → k ≤ W → val (run [AG.x p] σ) p k = 1 := by
        intro k hk1 hkW
        induction k with
        | zero => omega
        | succ k ih =>
          cases k with
          | zero => rw [val_top, hbit 0 (by omega)]; rfl
          | succ k' =>
            rw [val_top, ih (by omega) (by omega), hbit (k' + 1) (by omega)]
            simp
      exact hrec W hW (Nat.le_refl W)
    refine ⟨fun i hi => by
      simp only [cpLoopG, run_cons, run_nil, AG.step]
      simp [show i ≠ p by omega], ?_, ?_⟩
    · simp only [cpLoopG, cpOv, run_cons, run_nil, AG.step, Nat.zero_mul, Nat.zero_add, Nat.pow_zero]
      simp [show p + (W + 1) ≠ p by omega, hz (p + (W + 1)) (by omega) (by unfold cpChainSize; have hle : W + 2 ≤ (e + 1) * (W + 2) := Nat.le_mul_of_pos_left (W + 2) (Nat.succ_pos e); omega),
        show ¬ (2 ^ W ≤ 1) by omega]
    · intro _; simpa [cpLoopG, cpAcc] using hval1
  | j + 1, hj => by
    subst hpMul
    have hprev := cpLoopG_spec Tb W p (p + (e + 1) * (W + 2)) e hW hT rfl σ hz j (by omega)
    set σ1 := run (cpLoopG Tb W p (p + (e + 1) * (W + 2)) j) σ
    unfold cpChainSize at hT hz; unfold Out at hT
    have hjle : (j + 1 + 1) * (W + 2) ≤ (e + 1) * (W + 2) := Nat.mul_le_mul_right _ (by omega)
    have hmul1 : (j + 1) * (W + 2) = j * (W + 2) + (W + 2) := by rw [Nat.add_mul, Nat.one_mul]
    have hmul2 : (j + 1 + 1) * (W + 2) = (j + 1) * (W + 2) + (W + 2) := by rw [Nat.add_mul, Nat.one_mul]
    have hcm := cappedMulCleanG_spec (p + cpAcc W j) Tb (p + cpAcc W (j + 1)) (p + cpOvLoc W (j + 1))
      W (p + (e + 1) * (W + 2)) hW
      (by unfold Out cpAcc; omega) (by unfold Out; omega)
      (by unfold Out cpAcc; omega) (by unfold cpOvLoc; omega)
      (by unfold cpAcc; omega) (by unfold cpAcc; omega)
      (by unfold cpOvLoc cpAcc; omega) (by unfold cpOvLoc; omega)
      (by unfold cpOvLoc cpAcc; omega) σ1
      (fun i a1 a2 => by rw [hprev.1 i (by omega)]; exact hz i (by omega) (by omega))
      (fun i a1 a2 => by unfold cpAcc at a1 a2; rw [hprev.1 i (by omega)]; exact hz i (by omega) (by omega))
      (by unfold cpOvLoc; rw [hprev.1 _ (by omega)]; exact hz _ (by omega) (by omega))
    set σ2 := run (cappedMulCleanG (p + cpAcc W j) Tb (p + cpAcc W (j + 1)) (p + cpOvLoc W (j + 1))
      W (p + (e + 1) * (W + 2))) σ1
    have hor := or2G_spec (p + cpOv W j) (p + cpOvLoc W (j + 1)) (p + cpOv W (j + 1))
      (by unfold cpOv cpOvLoc; omega) (by unfold cpOv; omega) (by unfold cpOv cpOvLoc; omega) σ2
    set σ3 := run (or2G (p + cpOv W j) (p + cpOvLoc W (j + 1)) (p + cpOv W (j + 1))) σ2
    have hT1 : val σ1 Tb W = val σ Tb W :=
      val_congr (fun i a1 a2 => hprev.1 i (by omega))
    have hσ3_eq : run (cpLoopG Tb W p (p + (e + 1) * (W + 2)) (j + 1)) σ = σ3 := by
      simp only [cpLoopG, run_append, σ3, σ2, σ1]
    rw [hσ3_eq]
    have hframe : ∀ i, ¬ (p ≤ i ∧ i < p + (j + 1 + 1) * (W + 2)) → σ3 i = σ i := by
      intro i hi
      rw [congrFun hor i]
      simp only [show i ≠ p + cpOv W (j + 1) by unfold cpOv; omega, ↓reduceIte]
      rw [hcm.1 i (by unfold cpAcc cpOvLoc; omega), hprev.1 i (by omega)]
    have hov_prev2 : σ2 (p + cpOv W j) = decide (2 ^ W ≤ val σ Tb W ^ j) := by
      rw [hcm.1 _ (by unfold cpOv cpAcc cpOvLoc; omega), hprev.2.1]
    have hov_cur2 : σ2 (p + cpOv W (j + 1)) = false := by
      rw [hcm.1 _ (by unfold cpOv cpAcc cpOvLoc; omega),
        hprev.1 _ (by unfold cpOv; omega), hz _ (by unfold cpOv; omega) (by unfold cpOv; omega)]
    have hov3 : σ3 (p + cpOv W (j + 1)) =
        (decide (2 ^ W ≤ val σ Tb W ^ j) || decide (2 ^ W ≤ val σ1 (p + cpAcc W j) W * val σ Tb W)) := by
      rw [congrFun hor (p + cpOv W (j + 1))]
      simp only [↓reduceIte, hov_cur2, Bool.false_xor, hov_prev2, hcm.2.1, hT1]
    refine ⟨hframe, ?_, ?_⟩
    · by_cases hbig : 2 ^ W ≤ val σ Tb W ^ j
      · have hbig2 : 2 ^ W ≤ val σ Tb W ^ (j + 1) := by
          cases ht : val σ Tb W with
          | zero =>
            cases j with
            | zero => simp [ht] at hbig; have : 2 ^ 1 ≤ 2 ^ W := Nat.pow_le_pow_right (by omega) hW; omega
            | succ j' => simp [ht, Nat.zero_pow (Nat.succ_pos j')] at hbig
          | succ t' =>
            rw [ht] at hbig; rw [Nat.pow_succ]
            exact Nat.le_trans hbig (Nat.le_mul_of_pos_right _ (Nat.succ_pos t'))
        rw [hov3]; simp [hbig, hbig2]
      · have hlt : val σ Tb W ^ j < 2 ^ W := by omega
        rw [hov3, hprev.2.2 hlt, Nat.pow_succ]
        simp [hbig]
    · intro hlt2
      have hlt1 : val σ Tb W ^ j < 2 ^ W := by
        cases ht : val σ Tb W with
        | zero =>
          cases j with
          | zero => have : 2 ^ 1 ≤ 2 ^ W := Nat.pow_le_pow_right (by omega) hW; omega
          | succ j' => simp [Nat.zero_pow (Nat.succ_pos j')]; exact Nat.two_pow_pos W
        | succ t' =>
          rw [ht, Nat.pow_succ] at hlt2
          exact Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.succ_pos t')) hlt2
      have hval2 := hcm.2.2 (by rw [hprev.2.2 hlt1, hT1, ← Nat.pow_succ]; exact hlt2)
      rw [hprev.2.2 hlt1, hT1, ← Nat.pow_succ] at hval2
      rw [← hval2]
      exact val_congr (fun i a1 a2 => by
        rw [congrFun hor i]
        simp [show i ≠ p + cpOv W (j + 1) by unfold cpAcc cpOv at *; omega])

def cpLeSize (W e : Nat) : Nat := cpChainSize W e + geqSize W + 1
def cpLeOffGeq (W e : Nat) : Nat := cpChainSize W e
def cpLeOffNotOv (W e : Nat) : Nat := cpChainSize W e + geqSize W

/-- Clean-ancilla Bennett exact power comparison:
    flips `out` iff `t ^ e ≤ N`, restoring all `cpLeSize W e` scratch wires to `false`. -/
def cappedPowLeG (Tb Nb out W e p : Nat) : List AG :=
  let fwd :=
    cpLoopG Tb W p (p + (e + 1) * (W + 2)) e ++
    geqG Nb (p + cpAcc W e) W (p + cpLeOffGeq W e) ++
    [.cx (p + cpOv W e) (p + cpLeOffNotOv W e), .x (p + cpLeOffNotOv W e)]
  fwd ++ [.ccx (p + cpLeOffNotOv W e) (p + cpLeOffGeq W e + 2 * W) out] ++ fwd.reverse

theorem length_cappedPowLeG_poly (Tb Nb out W e p : Nat) :
    (cappedPowLeG Tb Nb out W e p).length ≤ 180 * (e + 1) * (W + 1) ^ 2 := by
  unfold cappedPowLeG geqG
  simp only [List.length_append, List.length_reverse, length_copyG, length_notG, length_addG,
    List.length_cons, List.length_nil]
  have h1 := length_cpLoopG_le Tb W p (p + (e + 1) * (W + 2)) e
  have hsq : 1 ≤ (W + 1) ^ 2 := by
    rw [Nat.pow_two]; exact Nat.mul_pos (Nat.succ_pos W) (Nat.succ_pos W)
  have hWle : W + 1 ≤ (W + 1) ^ 2 := by
    rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos W)
  have hWleE : (W + 1) ^ 2 ≤ (e + 1) * (W + 1) ^ 2 := Nat.le_mul_of_pos_left _ (Nat.succ_pos e)
  have h2 : e * (60 * (W + 1) ^ 2 + 6) ≤ 66 * ((e + 1) * (W + 1) ^ 2) := by
    calc e * (60 * (W + 1) ^ 2 + 6)
        ≤ (e + 1) * (66 * (W + 1) ^ 2) := Nat.mul_le_mul (by omega) (by omega)
      _ = 66 * ((e + 1) * (W + 1) ^ 2) := by ac_rfl
  have h3 : 12 * W + 30 ≤ 48 * ((e + 1) * (W + 1) ^ 2) := by
    have : 12 * W + 30 ≤ 48 * (W + 1) ^ 2 := by omega
    exact Nat.le_trans this (Nat.mul_le_mul_left 48 hWleE)
  rw [Nat.mul_assoc 180]
  omega

theorem cappedPowLeG_valid (Tb Nb out W e p : Nat)
    (hT : Out Tb W p (cpLeSize W e)) (hN : Out Nb W p (cpLeSize W e))
    (hout : out < p ∨ p + cpLeSize W e ≤ out) :
    Valid (cappedPowLeG Tb Nb out W e p) := by
  unfold cpLeSize at hT hN hout; unfold Out at hT hN
  have hv1 := cpLoopG_valid Tb W p (p + (e + 1) * (W + 2)) e (by unfold Out; omega) rfl e (Nat.le_refl e)
  have hv2 := geqG_valid Nb (p + cpAcc W e) W (p + cpChainSize W e)
    (by unfold Out; omega) (by unfold Out cpAcc cpChainSize; rw [Nat.add_mul, Nat.one_mul]; omega)
  have hvf : Valid (cpLoopG Tb W p (p + (e + 1) * (W + 2)) e ++
      geqG Nb (p + cpAcc W e) W (p + cpChainSize W e) ++
      [.cx (p + cpOv W e) (p + (cpChainSize W e + geqSize W)),
       .x (p + (cpChainSize W e + geqSize W))]) := by
    refine valid_append (valid_append hv1 hv2) ?_
    intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · simp only [AG.ok]; unfold cpOv cpChainSize; rw [Nat.add_mul, Nat.one_mul]; omega
    · trivial
  unfold cappedPowLeG cpLeOffGeq cpLeOffNotOv
  refine valid_append (valid_append hvf ?_) (valid_reverse hvf)
  intro g hg; simp only [List.mem_singleton] at hg; subst hg
  exact ⟨by omega, by unfold geqSize at hout; omega⟩

theorem cappedPowLeG_touch (Tb Nb out W e p : Nat) :
    Touch (fun i => (p ≤ i ∧ i < p + cpLeSize W e) ∨ (Tb ≤ i ∧ i < Tb + W) ∨
      (Nb ≤ i ∧ i < Nb + W) ∨ i = out) (cappedPowLeG Tb Nb out W e p) := by
  unfold cappedPowLeG cpLeSize cpLeOffGeq cpLeOffNotOv
  have htf : Touch (fun i => (p ≤ i ∧ i < p + (cpChainSize W e + geqSize W + 1)) ∨
      (Tb ≤ i ∧ i < Tb + W) ∨ (Nb ≤ i ∧ i < Nb + W) ∨ i = out)
      (cpLoopG Tb W p (p + (e + 1) * (W + 2)) e ++
       geqG Nb (p + cpAcc W e) W (p + cpChainSize W e) ++
       [.cx (p + cpOv W e) (p + (cpChainSize W e + geqSize W)),
        .x (p + (cpChainSize W e + geqSize W))]) := by
    refine touch_append (touch_append ?_ ?_) ?_
    · exact touch_mono (fun i hi => by
        unfold cpChainSize
        rcases hi with h | h | h
        · exact Or.inl ⟨h.1, by omega⟩
        · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inr (Or.inl h)) (cpLoopG_touch _ _ _ _ _)
    · exact touch_mono (fun i hi => by
        rcases hi with h | h | h
        · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inr (Or.inr (Or.inl h))
        · unfold cpAcc at h; exact Or.inl ⟨by omega, by unfold cpChainSize; rw [Nat.add_mul, Nat.one_mul]; omega⟩) (geqG_touch _ _ _ _)
    · intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact ⟨Or.inl ⟨by unfold cpOv; omega, by unfold cpOv cpChainSize; rw [Nat.add_mul, Nat.one_mul]; omega⟩,
               Or.inl ⟨by omega, by omega⟩⟩
      · exact Or.inl ⟨by omega, by omega⟩
  refine touch_append (touch_append htf ?_) (touch_reverse htf)
  intro g hg; simp only [List.mem_singleton] at hg; subst hg
  exact ⟨Or.inl ⟨by omega, by omega⟩, Or.inl ⟨by omega, by unfold geqSize; omega⟩, Or.inr (Or.inr (Or.inr rfl))⟩

theorem cappedPowLeG_spec (Tb Nb out W e p : Nat) (hW : 1 ≤ W)
    (hT : Out Tb W p (cpLeSize W e)) (hN : Out Nb W p (cpLeSize W e))
    (hout : out < p ∨ p + cpLeSize W e ≤ out)
    (houtT : out < Tb ∨ Tb + W ≤ out) (houtN : out < Nb ∨ Nb + W ≤ out)
    (σ : Asg) (hz : ∀ i, p ≤ i → i < p + cpLeSize W e → σ i = false) :
    run (cappedPowLeG Tb Nb out W e p) σ = fun i =>
      if i = out then σ out ^^ decide (val σ Tb W ^ e ≤ val σ Nb W) else σ i := by
  unfold cpLeSize at hT hN hout; unfold Out at hT hN
  set fwd :=
    cpLoopG Tb W p (p + (e + 1) * (W + 2)) e ++
    geqG Nb (p + cpAcc W e) W (p + cpChainSize W e) ++
    [.cx (p + cpOv W e) (p + (cpChainSize W e + geqSize W)),
     .x (p + (cpChainSize W e + geqSize W))]
  have hv1 := cpLoopG_valid Tb W p (p + (e + 1) * (W + 2)) e (by unfold Out; omega) rfl e (Nat.le_refl e)
  have hv2 := geqG_valid Nb (p + cpAcc W e) W (p + cpChainSize W e)
    (by unfold Out; omega) (by unfold Out cpAcc cpChainSize; rw [Nat.add_mul, Nat.one_mul]; omega)
  have hvf : Valid fwd := by
    refine valid_append (valid_append hv1 hv2) ?_
    intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · simp only [AG.ok]; unfold cpOv cpChainSize; rw [Nat.add_mul, Nat.one_mul]; omega
    · trivial
  have hcs : cpChainSize W e = (e + 1) * (W + 2) + cappedMulSize W := rfl
  have hcs_ge : (e + 1) * (W + 2) ≤ cpChainSize W e := by rw [hcs]; omega
  have hcp := cpLoopG_spec Tb W p (p + (e + 1) * (W + 2)) e hW (by unfold Out; omega) rfl
    σ (fun i a1 a2 => hz i a1 (by unfold cpLeSize cpChainSize at *; omega)) e (Nat.le_refl e)
  set σ1 := run (cpLoopG Tb W p (p + (e + 1) * (W + 2)) e) σ
  have hgeq := geq_spec Nb (p + cpAcc W e) W (p + cpChainSize W e) σ1
    (by unfold Out; omega) (by unfold Out cpAcc cpChainSize; rw [Nat.add_mul, Nat.one_mul]; omega)
    (fun i a1 a2 => by rw [hcp.1 i (by omega)]; exact hz i (by omega) (by unfold cpLeSize; omega))
  set σ2 := run (geqG Nb (p + cpAcc W e) W (p + cpChainSize W e)) σ1
  set σ3 := run [.cx (p + cpOv W e) (p + (cpChainSize W e + geqSize W)),
                 .x (p + (cpChainSize W e + geqSize W))] σ2
  have hσ3_eq : run fwd σ = σ3 := by simp only [fwd, run_append, σ3, σ2, σ1]
  have hnotov : σ3 (p + (cpChainSize W e + geqSize W)) = !decide (2 ^ W ≤ val σ Tb W ^ e) := by
    simp only [σ3, run_cons, run_nil, AG.step, ↓reduceIte]
    rw [hgeq.1 (p + (cpChainSize W e + geqSize W)) (by omega),
      hcp.1 (p + (cpChainSize W e + geqSize W)) (by omega),
      hz (p + (cpChainSize W e + geqSize W)) (by omega) (by unfold cpLeSize; omega),
      hgeq.1 (p + cpOv W e) (by unfold cpOv cpChainSize; rw [Nat.add_mul, Nat.one_mul]; omega), hcp.2.1]
    simp
  have hgeq_flag : σ3 (p + cpChainSize W e + 2 * W) =
      decide (val σ1 (p + cpAcc W e) W ≤ val σ Nb W) := by
    have hN1 : val σ1 Nb W = val σ Nb W :=
      val_congr (fun i a1 a2 => hcp.1 i (by unfold cpChainSize at hN; omega))
    simp only [σ3, run_cons, run_nil, AG.step,
      show p + cpChainSize W e + 2 * W ≠ p + (cpChainSize W e + geqSize W) by unfold geqSize; omega,
      ↓reduceIte]
    rw [hgeq.2.1, hN1]
  have hand_eq : (σ3 (p + (cpChainSize W e + geqSize W)) && σ3 (p + cpChainSize W e + 2 * W)) =
      decide (val σ Tb W ^ e ≤ val σ Nb W) := by
    rw [hnotov, hgeq_flag]
    have hNlt : val σ Nb W < 2 ^ W := val_lt σ Nb W
    by_cases hbig : 2 ^ W ≤ val σ Tb W ^ e
    · simp [hbig, show ¬ (val σ Tb W ^ e ≤ val σ Nb W) by omega]
    · have hlt : val σ Tb W ^ e < 2 ^ W := by omega
      rw [hcp.2.2 hlt]
      simp [hbig]
  have htouch : Touch (fun i => i ≠ out) fwd := by
    refine touch_append (touch_append ?_ ?_) ?_
    · exact touch_mono (fun i hi => by
        unfold cpChainSize at hout
        rcases hi with h | h | h <;> omega) (cpLoopG_touch _ _ _ _ _)
    · exact touch_mono (fun i hi => by
        rcases hi with h | h | h
        · omega
        · omega
        · unfold cpAcc at h; have : e * (W + 2) + W ≤ (e + 1) * (W + 2) := by rw [Nat.add_mul, Nat.one_mul]; omega
          omega) (geqG_touch _ _ _ _)
    · intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · constructor
        · unfold cpOv; have : e * (W + 2) + (W + 1) < (e + 1) * (W + 2) := by rw [Nat.add_mul, Nat.one_mul]; omega
          omega
        · omega
      · simp only [AG.all]; omega
  set σ4 := run [.ccx (p + (cpChainSize W e + geqSize W)) (p + cpChainSize W e + 2 * W) out] σ3
  have hσ4 : ∀ i, σ4 i = if i = out then σ out ^^ decide (val σ Tb W ^ e ≤ val σ Nb W) else σ3 i := by
    intro i; simp only [σ4, run_cons, run_nil, AG.step]
    by_cases hi : i = out
    · rw [hi]
      simp only [↓reduceIte, hand_eq]
      have hout3 : σ3 out = σ out := by
        simp only [σ3, run_cons, run_nil, AG.step,
          show out ≠ p + (cpChainSize W e + geqSize W) by omega, ↓reduceIte]
        rw [hgeq.1 out (by omega), hcp.1 out (by omega)]
      rw [hout3]
    · simp [Ne.symm hi, hi]
  have hrev := run_reverse_on_disjoint fwd hvf htouch σ σ4
    (fun i hi => by rw [hσ4 i, hσ3_eq]; simp [hi])
  have htot : run (cappedPowLeG Tb Nb out W e p) σ = run fwd.reverse σ4 := by
    simp only [cappedPowLeG, cpLeOffGeq, cpLeOffNotOv, run_append, σ4, σ3, σ2, σ1, fwd]
  rw [htot]
  funext i
  by_cases hi : i = out
  · rw [hi, hrev.2 out (fun h => h rfl), hσ4 out]; simp
  · simp only [hi, ↓reduceIte]; exact hrev.1 i hi

/-! ## 3. Integer `e`-th root binary search (`nthRootCleanG`) -/

/-- Pure `Nat` binary-search integer `e`-th root on `k` bits (processing `k - 1` down to `0`). -/
def nthRootAux (N e : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
      let t := acc + 2 ^ k
      nthRootAux N e k (if t ^ e ≤ N then t else acc)

/-- Integer `e`-th root of `N` on `W`-bit inputs. -/
def natNthRoot (N e W : Nat) : Nat := nthRootAux N e W 0

theorem nthRootAux_bounds (N e : Nat) (he : 1 ≤ e) : ∀ k acc,
    acc ^ e ≤ N → N < (acc + 2 ^ k) ^ e →
    let r := nthRootAux N e k acc
    r ^ e ≤ N ∧ N < (r + 1) ^ e
  | 0, acc, hlo, hhi => ⟨hlo, by simpa [nthRootAux] using hhi⟩
  | k + 1, acc, hlo, hhi => by
    unfold nthRootAux
    have h2 : acc + 2 ^ (k + 1) = (acc + 2 ^ k) + 2 ^ k := by rw [Nat.pow_succ]; omega
    by_cases ht : (acc + 2 ^ k) ^ e ≤ N
    · simp only [ht, ↓reduceIte]
      exact nthRootAux_bounds N e he k (acc + 2 ^ k) ht (by rw [← h2]; exact hhi)
    · simp only [ht, ↓reduceIte]
      exact nthRootAux_bounds N e he k acc hlo (by omega)

/-- **PROVED.** For `1 ≤ e` and `N < 2 ^ W`, `r = natNthRoot N e W` satisfies `r ^ e ≤ N < (r + 1) ^ e`. -/
theorem natNthRoot_spec (N e W : Nat) (he : 1 ≤ e) (hN : N < 2 ^ W) :
    let r := natNthRoot N e W
    r ^ e ≤ N ∧ N < (r + 1) ^ e := by
  apply nthRootAux_bounds N e he W 0
  · have h0 : (0 : Nat) ^ e = 0 := Nat.zero_pow (by omega); rw [h0]; exact Nat.zero_le _
  · rw [Nat.zero_add]
    have hpow : 2 ^ W ≤ (2 ^ W) ^ e := by
      simpa only [Nat.pow_one] using Nat.pow_le_pow_right (Nat.two_pow_pos W) he
    omega

/-- **PROVED.** Exact root recovery: if `N = b ^ e < 2 ^ W` with `1 ≤ e`, then `natNthRoot N e W = b`. -/
theorem natNthRoot_pow_eq (b e W : Nat) (he : 1 ≤ e) (hN : b ^ e < 2 ^ W) :
    natNthRoot (b ^ e) e W = b := by
  have ⟨hlo, hhi⟩ := natNthRoot_spec (b ^ e) e W he hN
  set r := natNthRoot (b ^ e) e W
  have hle : r ≤ b := by
    by_contra hgt; have hgt := Nat.lt_of_not_ge hgt
    have : (b + 1) ^ e ≤ r ^ e := Nat.pow_le_pow_left (by omega) e
    have : b ^ e < (b + 1) ^ e := Nat.pow_lt_pow_left (by omega) (by omega)
    omega
  have hge : b ≤ r := by
    by_contra hlt; have hlt := Nat.lt_of_not_ge hlt
    have : (r + 1) ^ e ≤ b ^ e := Nat.pow_le_pow_left (by omega) e
    omega
  omega

/-- Forward binary-search pass for `nthRootCleanG`:
    - `p .. p + W - 1`: accumulator `cur` (starts at `0`)
    - `p + W .. p + 2 * W - 1`: `W` per-bit decision flags (so the pass is reversible)
    - `p + 2 * W .. p + 2 * W + cpLeSize W e - 1`: reused `cappedPowLeG` scratch. -/
def nrFwdG (Nb W e p : Nat) : Nat → List AG
  | 0 => []
  | k + 1 =>
      let fl := p + W + k
      [.x (p + k)] ++
      cappedPowLeG p Nb fl W e (p + 2 * W) ++
      [.x fl, .cx fl (p + k), .x fl] ++
      nrFwdG Nb W e p k

def nrSize (W e : Nat) : Nat := 2 * W + cpLeSize W e

/-- Clean-ancilla Bennett integer `e`-th root circuit:
    XORs `natNthRoot N e W` into `Rb` (when `Rb` starts at `0`), restoring all `nrSize W e`
    scratch wires to `false`. -/
def nthRootCleanG (Nb Rb W e p : Nat) : List AG :=
  let fwd := nrFwdG Nb W e p W
  fwd ++ copyG p Rb W ++ fwd.reverse

theorem length_nrFwdG_le (Nb W e p : Nat) : ∀ k,
    (nrFwdG Nb W e p k).length ≤ k * (180 * (e + 1) * (W + 1) ^ 2 + 4)
  | 0 => by simp [nrFwdG]
  | k + 1 => by
    simp only [nrFwdG, List.length_append, List.length_cons, List.length_nil]
    have h1 := length_cappedPowLeG_poly p Nb (p + W + k) W e (p + 2 * W)
    have ih := length_nrFwdG_le Nb W e p k
    rw [Nat.add_mul, Nat.one_mul]; omega

theorem length_nthRootCleanG_poly (Nb Rb W e p : Nat) :
    (nthRootCleanG Nb Rb W e p).length ≤ 380 * (e + 1) * (W + 1) ^ 3 := by
  unfold nthRootCleanG
  simp only [List.length_append, List.length_reverse, length_copyG]
  have h1 := length_nrFwdG_le Nb W e p W
  have hsq1 : 1 ≤ (W + 1) ^ 2 := by
    rw [Nat.pow_two]; exact Nat.mul_pos (Nat.succ_pos W) (Nat.succ_pos W)
  have hsq : W + 1 ≤ (W + 1) ^ 2 := by
    rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos W)
  have hcb : (W + 1) ^ 2 ≤ (W + 1) ^ 3 := by
    rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos W)
  have h2 : W * (180 * (e + 1) * (W + 1) ^ 2 + 4) ≤ 184 * ((e + 1) * (W + 1) ^ 3) := by
    have he1 : 1 ≤ e + 1 := Nat.succ_pos e
    have h4 : 4 ≤ 4 * ((e + 1) * (W + 1) ^ 2) := by
      have : 1 ≤ (e + 1) * (W + 1) ^ 2 := Nat.mul_pos he1 hsq1; omega
    have hsum : 180 * (e + 1) * (W + 1) ^ 2 + 4 ≤ 184 * ((e + 1) * (W + 1) ^ 2) := by
      rw [Nat.mul_assoc 180]; omega
    calc W * (180 * (e + 1) * (W + 1) ^ 2 + 4)
        ≤ (W + 1) * (184 * ((e + 1) * (W + 1) ^ 2)) := Nat.mul_le_mul (by omega) hsum
      _ = 184 * ((e + 1) * ((W + 1) ^ 2 * (W + 1))) := by ac_rfl
      _ = 184 * ((e + 1) * (W + 1) ^ 3) := by rw [← Nat.pow_succ]
  have h3 : W ≤ (e + 1) * (W + 1) ^ 3 :=
    Nat.le_trans (by omega) (Nat.le_mul_of_pos_left _ (Nat.succ_pos e))
  rw [Nat.mul_assoc 380]
  omega

theorem nrFwdG_valid (Nb W e p : Nat) (hN : Out Nb W p (nrSize W e)) :
    ∀ k, k ≤ W → Valid (nrFwdG Nb W e p k)
  | 0, _ => fun _ h => absurd h List.not_mem_nil
  | k + 1, hk => by
    unfold nrFwdG nrSize Out at *
    refine valid_append (valid_append (valid_append ?_ ?_) ?_) (nrFwdG_valid Nb W e p (by unfold nrSize Out; exact hN) k (by omega))
    · intro g hg; simp only [List.mem_singleton] at hg; subst hg; trivial
    · exact cappedPowLeG_valid p Nb (p + W + k) W e (p + 2 * W)
        (by unfold Out; omega) (by unfold Out; omega) (by omega)
    · intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl
      · trivial
      · simp only [AG.ok]; omega
      · trivial

theorem nrFwdG_touch (Nb W e p : Nat) : ∀ k, k ≤ W →
    Touch (fun i => (p ≤ i ∧ i < p + nrSize W e) ∨ (Nb ≤ i ∧ i < Nb + W)) (nrFwdG Nb W e p k)
  | 0, _ => fun _ h => absurd h List.not_mem_nil
  | k + 1, hk => by
    unfold nrFwdG nrSize
    refine touch_append (touch_append (touch_append ?_ ?_) ?_) (nrFwdG_touch Nb W e p k (by omega))
    · intro g hg; simp only [List.mem_singleton] at hg; subst hg; exact Or.inl ⟨by omega, by omega⟩
    · exact touch_mono (fun i hi => by
        rcases hi with h | h | h | rfl
        · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inr h
        · exact Or.inl ⟨by omega, by omega⟩) (cappedPowLeG_touch _ _ _ _ _ _)
    · intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl
      · exact Or.inl ⟨by omega, by omega⟩
      · exact ⟨Or.inl ⟨by omega, by omega⟩, Or.inl ⟨by omega, by omega⟩⟩
      · exact Or.inl ⟨by omega, by omega⟩

theorem nthRootCleanG_valid (Nb Rb W e p : Nat)
    (hN : Out Nb W p (nrSize W e)) (hR : Out Rb W p (nrSize W e)) :
    Valid (nthRootCleanG Nb Rb W e p) := by
  have hvf := nrFwdG_valid Nb W e p hN W (Nat.le_refl W)
  unfold nthRootCleanG
  unfold nrSize Out at hR
  refine valid_append (valid_append hvf ?_) (valid_reverse hvf)
  exact copyG_valid p Rb W (by omega)

theorem nthRootCleanG_touch (Nb Rb W e p : Nat) :
    Touch (fun i => (p ≤ i ∧ i < p + nrSize W e) ∨ (Nb ≤ i ∧ i < Nb + W) ∨ (Rb ≤ i ∧ i < Rb + W))
      (nthRootCleanG Nb Rb W e p) := by
  have htf : Touch (fun i => (p ≤ i ∧ i < p + nrSize W e) ∨ (Nb ≤ i ∧ i < Nb + W) ∨ (Rb ≤ i ∧ i < Rb + W)) (nrFwdG Nb W e p W) :=
    touch_mono (fun i hi => by rcases hi with h | h; exact Or.inl h; exact Or.inr (Or.inl h)) (nrFwdG_touch Nb W e p W (Nat.le_refl W))
  unfold nthRootCleanG
  refine touch_append (touch_append htf ?_) (touch_reverse htf)
  exact touch_mono (fun i hi => by
    rcases hi with h | h
    · exact Or.inl ⟨h.1, by unfold nrSize; omega⟩
    · exact Or.inr (Or.inr h)) (copyG_touch _ _ _)

/-- Helper: flipping bit `k` of a `W`-bit register when bit `k` starts at `false` adds `2 ^ k`. -/
private theorem val_flip_bit_false (σ : Asg) (p W k : Nat) (hk : k < W) (h0 : σ (p + k) = false) :
    val (run [.x (p + k)] σ) p W = val σ p W + 2 ^ k := by
  have hrec : ∀ m, m ≤ W →
      val (run [.x (p + k)] σ) p m = val σ p m + if k < m then 2 ^ k else 0 := by
    intro m hm
    induction m with
    | zero => simp [val]
    | succ m ih =>
      rw [val_top, val_top, ih (by omega)]
      simp only [run_cons, run_nil, AG.step]
      by_cases hkm : k = m
      · subst hkm
        simp only [↓reduceIte, h0, Bool.not_false, Bool.toNat_true, Bool.toNat_false,
          Nat.mul_one, Nat.mul_zero, Nat.add_zero, show ¬ (k < k) by omega,
          show k < k + 1 by omega]
      · simp only [show p + m ≠ p + k by omega, ↓reduceIte]
        by_cases hlt : k < m
        · simp [hlt, show k < m + 1 by omega]; omega
        · simp [hlt, show ¬ (k < m + 1) by omega]
  simpa [hk] using hrec W (Nat.le_refl W)

/-- **PROVED.** Exact forward invariant of `nrFwdG`. -/
theorem nrFwdG_spec (Nb W e p : Nat) (hW : 1 ≤ W) (hN : Out Nb W p (nrSize W e)) :
    ∀ k, k ≤ W → ∀ σ,
      (∀ i, p ≤ i → i < p + k → σ i = false) →
      (∀ i, p + W ≤ i → i < p + W + k → σ i = false) →
      (∀ i, p + 2 * W ≤ i → i < p + nrSize W e → σ i = false) →
      let σ' := run (nrFwdG Nb W e p k) σ
      (∀ i, ¬ (p ≤ i ∧ i < p + nrSize W e) → σ' i = σ i) ∧
      val σ' p W = nthRootAux (val σ Nb W) e k (val σ p W)
  | 0, _, σ, _, _, _ => ⟨fun _ _ => rfl, rfl⟩
  | k + 1, hk, σ, hzLo, hzFl, hzSc => by
    unfold nrSize at hN hzSc; unfold Out at hN
    set σ1 := run [.x (p + k)] σ
    have hval1 : val σ1 p W = val σ p W + 2 ^ k :=
      val_flip_bit_false σ p W k (by omega) (hzLo (p + k) (by omega) (by omega))
    have hN1 : val σ1 Nb W = val σ Nb W := val_congr (fun i a1 a2 => by
      simp [σ1, run_cons, run_nil, AG.step, show i ≠ p + k by omega])
    have hcp := cappedPowLeG_spec p Nb (p + W + k) W e (p + 2 * W) hW
      (by unfold Out; omega) (by unfold Out; omega) (by omega) (by omega) (by omega) σ1
      (fun i a1 a2 => by
        simp only [σ1, run_cons, run_nil, AG.step, show i ≠ p + k by omega, ↓reduceIte]
        exact hzSc i a1 (by omega))
    set σ2 := run (cappedPowLeG p Nb (p + W + k) W e (p + 2 * W)) σ1
    have hfl1 : σ1 (p + W + k) = false := by
      simp only [σ1, run_cons, run_nil, AG.step, show p + W + k ≠ p + k by omega, ↓reduceIte]
      exact hzFl (p + W + k) (by omega) (by omega)
    have hfl2 : σ2 (p + W + k) = decide ((val σ p W + 2 ^ k) ^ e ≤ val σ Nb W) := by
      rw [congrFun hcp (p + W + k)]; simp [hfl1, hval1, hN1]
    set σ3 := run [.x (p + W + k), .cx (p + W + k) (p + k), .x (p + W + k)] σ2
    have hσ3 : ∀ i, σ3 i =
        if i = p + k then decide ((val σ p W + 2 ^ k) ^ e ≤ val σ Nb W)
        else σ2 i := by
      intro i; simp only [σ3, run_cons, run_nil, AG.step]
      by_cases hi : i = p + k
      · subst hi
        simp only [show p + k ≠ p + W + k by omega, ↓reduceIte, hfl2]
        have hpk2 : σ2 (p + k) = true := by
          rw [congrFun hcp (p + k)]
          simp [σ1, run_cons, run_nil, AG.step,
            hzLo (p + k) (by omega) (by omega)]; exact Or.inl (by omega)
        rw [hpk2]
        cases decide ((val σ p W + 2 ^ k) ^ e ≤ val σ Nb W) <;> simp
      · simp only [hi, ↓reduceIte]
        by_cases hfl : i = p + W + k
        · subst hfl; simp
        · simp [hfl]
    have hval3 : val σ3 p W =
        if (val σ p W + 2 ^ k) ^ e ≤ val σ Nb W then val σ p W + 2 ^ k else val σ p W := by
      by_cases ht : (val σ p W + 2 ^ k) ^ e ≤ val σ Nb W
      · simp only [ht, ↓reduceIte]
        rw [← hval1]
        exact val_congr (fun i a1 a2 => by
          rw [hσ3 i]
          by_cases hik : i = p + k
          · rw [hik]; simp [ht, σ1, run_cons, run_nil, AG.step, hzLo (p + k) (by omega) (by omega)]
          · simp only [hik, ↓reduceIte]; rw [congrFun hcp i]; simp [show i ≠ p + W + k by omega])
      · simp only [ht, ↓reduceIte]
        exact val_congr (fun i a1 a2 => by
          rw [hσ3 i]
          by_cases hik : i = p + k
          · rw [hik]; simp [ht, hzLo (p + k) (by omega) (by omega)]
          · simp only [hik, ↓reduceIte]; rw [congrFun hcp i]
            simp [show i ≠ p + W + k by omega, σ1, run_cons, run_nil, AG.step, hik])
    have hN3 : val σ3 Nb W = val σ Nb W := val_congr (fun i a1 a2 => by
      rw [hσ3 i]; simp only [show i ≠ p + k by omega, ↓reduceIte]
      rw [congrFun hcp i]
      simp [show i ≠ p + W + k by omega, σ1, run_cons, run_nil, AG.step, show i ≠ p + k by omega])
    have hrec := nrFwdG_spec Nb W e p hW (by unfold nrSize Out; exact hN) k (by omega) σ3
      (fun i a1 a2 => by
        rw [hσ3 i]; simp only [show i ≠ p + k by omega, ↓reduceIte]
        rw [congrFun hcp i]
        simp [show i ≠ p + W + k by omega, σ1, run_cons, run_nil, AG.step,
          show i ≠ p + k by omega, hzLo i a1 (by omega)])
      (fun i a1 a2 => by
        rw [hσ3 i]; simp only [show i ≠ p + k by omega, ↓reduceIte]
        rw [congrFun hcp i]
        simp [show i ≠ p + W + k by omega, σ1, run_cons, run_nil, AG.step,
          show i ≠ p + k by omega, hzFl i a1 (by omega)])
      (fun i a1 a2 => by
        rw [hσ3 i]; simp only [show i ≠ p + k by omega, ↓reduceIte]
        rw [congrFun hcp i]
        simp [show i ≠ p + W + k by omega, σ1, run_cons, run_nil, AG.step,
          show i ≠ p + k by omega, hzSc i a1 (by unfold nrSize at a2; omega)])
    have htot : run (nrFwdG Nb W e p (k + 1)) σ = run (nrFwdG Nb W e p k) σ3 := by
      simp only [nrFwdG, run_append, σ3, σ2, σ1]
    rw [htot]
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [hrec.1 i hi, hσ3 i]
      unfold nrSize at hi
      simp only [show i ≠ p + k by omega, ↓reduceIte]
      rw [congrFun hcp i]
      simp [show i ≠ p + W + k by omega, σ1, run_cons, run_nil, AG.step,
        show i ≠ p + k by omega]
    · rw [hrec.2, hN3, hval3]; rfl

/-- **PROVED.** Clean-ancilla Bennett integer `e`-th root circuit spec:
    writes `natNthRoot N e W` into `Rb` (starting at `0`) and restores all `nrSize W e` scratch
    wires to `false`. -/
theorem nthRootCleanG_spec (Nb Rb W e p : Nat) (hW : 1 ≤ W)
    (hN : Out Nb W p (nrSize W e)) (hR : Out Rb W p (nrSize W e))
    (hNR : Nb + W ≤ Rb ∨ Rb + W ≤ Nb)
    (σ : Asg) (hz : ∀ i, p ≤ i → i < p + nrSize W e → σ i = false)
    (hzR : ∀ i, Rb ≤ i → i < Rb + W → σ i = false) :
    let σ' := run (nthRootCleanG Nb Rb W e p) σ
    (∀ i, ¬ (Rb ≤ i ∧ i < Rb + W) → σ' i = σ i) ∧
    val σ' Rb W = natNthRoot (val σ Nb W) e W := by
  intro σ'
  have hvf := nrFwdG_valid Nb W e p hN W (Nat.le_refl W)
  have hfwd := nrFwdG_spec Nb W e p hW hN W (Nat.le_refl W) σ
    (fun i a1 a2 => hz i a1 (by unfold nrSize; omega))
    (fun i a1 a2 => hz i (by omega) (by unfold nrSize; omega))
    (fun i a1 a2 => hz i (by omega) a2)
  have hval0 : val σ p W = 0 := val_zero (fun i a1 a2 => hz i a1 (by unfold nrSize; omega))
  set σ1 := run (nrFwdG Nb W e p W) σ
  set σ2 := run (copyG p Rb W) σ1
  unfold nrSize Out at hN hR
  have hσ2 : ∀ i, σ2 i = if Rb ≤ i ∧ i < Rb + W then σ1 (p + (i - Rb)) else σ1 i := by
    intro i; simp only [σ2]; rw [copyG_spec p Rb W (by omega) σ1]
    by_cases hr : Rb ≤ i ∧ i < Rb + W
    · simp only [hr, and_self, ↓reduceIte, hfwd.1 i (by unfold nrSize; omega), hzR i hr.1 hr.2,
        Bool.false_xor]
    · simp [hr]
  have htouch : Touch (fun i => ¬ (Rb ≤ i ∧ i < Rb + W)) (nrFwdG Nb W e p W) :=
    touch_mono (fun i hi => by unfold nrSize at hi; rcases hi with h | h <;> omega)
      (nrFwdG_touch Nb W e p W (Nat.le_refl W))
  have hrev := run_reverse_on_disjoint (nrFwdG Nb W e p W) hvf htouch σ σ2
    (fun i hi => by rw [hσ2 i]; simp [hi, σ1])
  have hσ'_eq : σ' = run (nrFwdG Nb W e p W).reverse σ2 := by
    simp only [σ', nthRootCleanG, run_append, σ2, σ1]
  refine ⟨fun i hi => by rw [hσ'_eq, hrev.1 i hi], ?_⟩
  have hval1 : val σ1 p W = natNthRoot (val σ Nb W) e W := by
    simpa [natNthRoot, hval0] using hfwd.2
  rw [← hval1]
  apply val_of_bits
  intro i hi
  rw [hσ'_eq, hrev.2 (Rb + i) (fun h => h ⟨by omega, by omega⟩), hσ2 (Rb + i)]
  simp [show Rb ≤ Rb + i ∧ Rb + i < Rb + W by omega, show Rb + i - Rb = i by omega]

/-! ## 4. Prime-power / perfect-power witness sweep (`primePowerWitnessG`) -/

/-- Workspace size for one exponent check `e` (width `W = w + 1`):
    - `0 .. w`: root register `r`
    - `w + 1 .. w + 1 + nrSize (w + 1) e - 1`: `nthRootCleanG` scratch
    - `w + 1 + nrSize (w + 1) e ..`: `divCheckG` scratch. -/
def ppStepSize (w e : Nat) : Nat := (w + 1) + nrSize (w + 1) e + divCheckSize w

theorem ppStepSize_mono (w e1 e2 : Nat) (h : e1 ≤ e2) : ppStepSize w e1 ≤ ppStepSize w e2 := by
  unfold ppStepSize nrSize cpLeSize cpChainSize
  have := Nat.mul_le_mul_right ((w + 1) + 2) (Nat.add_le_add_right h 1)
  omega

/-- Clean-ancilla Bennett check for a single exponent `e`:
    flips `out` iff `isDivWitness N k (natNthRoot N e (w + 1))`. -/
def ppStepWitnessG (Nb Kb out w e p : Nat) : List AG :=
  let prep := nthRootCleanG Nb p (w + 1) e (p + (w + 1))
  prep ++ divCheckG Nb Kb p out w (p + (w + 1) + nrSize (w + 1) e) ++ prep.reverse

theorem length_ppStepWitnessG_poly (Nb Kb out w e p : Nat) :
    (ppStepWitnessG Nb Kb out w e p).length ≤ 760 * (e + 1) * (w + 2) ^ 3 + 141 * (w + 1) ^ 2 := by
  unfold ppStepWitnessG
  simp only [List.length_append, List.length_reverse]
  have h1 := length_nthRootCleanG_poly Nb p (w + 1) e (p + (w + 1))
  have h2 := length_divCheckG_poly Nb Kb p out w (p + (w + 1) + nrSize (w + 1) e)
  have hw2 : w + 1 + 1 = w + 2 := rfl
  rw [hw2, Nat.mul_assoc 380] at h1
  rw [Nat.mul_assoc 760]
  omega

theorem ppStepWitnessG_valid (Nb Kb out w e p : Nat)
    (hN : Out Nb (w + 1) p (ppStepSize w e)) (hK : Out Kb (w + 1) p (ppStepSize w e))
    (hout : out < p ∨ p + ppStepSize w e ≤ out) :
    Valid (ppStepWitnessG Nb Kb out w e p) := by
  unfold ppStepSize Out at *
  have hvp := nthRootCleanG_valid Nb p (w + 1) e (p + (w + 1))
    (by unfold Out; omega) (by unfold Out; omega)
  have hvd := divCheckG_valid Nb Kb p out w (p + (w + 1) + nrSize (w + 1) e)
    (by unfold Out; omega) (by unfold Out; omega) (by unfold Out; omega) (by omega)
  unfold ppStepWitnessG
  exact valid_append (valid_append hvp hvd) (valid_reverse hvp)

theorem ppStepWitnessG_spec (Nb Kb out w e p : Nat) (hw : 1 ≤ w) (he : 1 ≤ e)
    (hN : Out Nb (w + 1) p (ppStepSize w e)) (hK : Out Kb (w + 1) p (ppStepSize w e))
    (hout : out < p ∨ p + ppStepSize w e ≤ out)
    (houtN : out < Nb ∨ Nb + (w + 1) ≤ out) (houtK : out < Kb ∨ Kb + (w + 1) ≤ out)
    (σ : Asg) (hz : ∀ i, p ≤ i → i < p + ppStepSize w e → σ i = false)
    (hNw : val σ Nb (w + 1) ≤ 2 ^ w) :
    run (ppStepWitnessG Nb Kb out w e p) σ = fun i =>
      if i = out then σ out ^^ decide (isDivWitness (val σ Nb (w + 1)) (val σ Kb (w + 1))
        (natNthRoot (val σ Nb (w + 1)) e (w + 1))) else σ i := by
  unfold ppStepSize Out at *
  set prep := nthRootCleanG Nb p (w + 1) e (p + (w + 1))
  have hvp := nthRootCleanG_valid Nb p (w + 1) e (p + (w + 1))
    (by unfold Out; omega) (by unfold Out; omega)
  have hprep := nthRootCleanG_spec Nb p (w + 1) e (p + (w + 1)) (by omega)
    (by unfold Out; omega) (by unfold Out; omega) (by omega) σ
    (fun i a1 a2 => hz i (by omega) (by omega))
    (fun i a1 a2 => hz i a1 (by omega))
  set σ1 := run prep σ
  have hN1 : val σ1 Nb (w + 1) = val σ Nb (w + 1) :=
    val_congr (fun i a1 a2 => hprep.1 i (by omega))
  have hK1 : val σ1 Kb (w + 1) = val σ Kb (w + 1) :=
    val_congr (fun i a1 a2 => hprep.1 i (by omega))
  have hroot_le : val σ1 p (w + 1) ≤ 2 ^ w := by
    rw [hprep.2]
    have hNlt : val σ Nb (w + 1) < 2 ^ (w + 1) := val_lt σ Nb (w + 1)
    have hlo := (natNthRoot_spec (val σ Nb (w + 1)) e (w + 1) he hNlt).1
    have hr_le : natNthRoot (val σ Nb (w + 1)) e (w + 1) ≤ natNthRoot (val σ Nb (w + 1)) e (w + 1) ^ e := by
      cases hr : natNthRoot (val σ Nb (w + 1)) e (w + 1) with
      | zero => exact Nat.zero_le _
      | succ r' => simpa only [Nat.pow_one] using Nat.pow_le_pow_right (Nat.succ_pos r') he
    omega
  have hdc := divCheckG_spec Nb Kb p out w (p + (w + 1) + nrSize (w + 1) e) hw
    (by unfold Out; omega) (by unfold Out; omega) (by unfold Out; omega)
    (by omega) houtN houtK (by omega) σ1
    (fun i a1 a2 => by change run prep σ i = false; rw [hprep.1 i (by omega)]; exact hz i (by omega) (by omega))
    hroot_le
  set σ2 := run (divCheckG Nb Kb p out w (p + (w + 1) + nrSize (w + 1) e)) σ1
  have htouch : Touch (fun i => i ≠ out) prep :=
    touch_mono (fun i hi => by rcases hi with h | h | h <;> omega) (nthRootCleanG_touch _ _ _ _ _)
  have hrev := run_reverse_on_disjoint prep hvp htouch σ σ2
    (fun i hi => by rw [congrFun hdc i]; simp [hi, σ1])
  have htot : run (ppStepWitnessG Nb Kb out w e p) σ = run prep.reverse σ2 := by
    simp only [ppStepWitnessG, run_append, σ2, σ1, prep]
  rw [htot]
  funext i
  by_cases hi : i = out
  · rw [hi, hrev.2 out (fun h => h rfl), congrFun hdc out]
    simp only [↓reduceIte, hN1, hK1]
    rw [show σ1 out = σ out from hprep.1 out (by omega),
      show val σ1 p (w + 1) = natNthRoot (val σ Nb (w + 1)) e (w + 1) from hprep.2]
    congr 1
  · simp only [hi, ↓reduceIte]; exact hrev.1 i hi

/-- Sweep workspace for `e = 2 .. w` (`w - 1` exponents, indexed `j = 0 .. w - 2` with `e = j + 2`):
    - `p .. p + (w - 1) - 1`: `w - 1` flags
    - `p + (w - 1) .. p + 2 * (w - 1) - 1`: `isZeroG` scratch (disjoint from flags)
    - `p + (w - 1) .. p + (w - 1) + ppStepSize w w - 1`: reused `ppStepWitnessG` scratch!
    (We size as `2 * w + ppStepSize w w` so both `[p + (w - 1), p + 2*(w - 1))` and `[p + (w - 1), p + (w - 1) + ppStepSize w w)` fit cleanly.) -/
def ppSweepSize (w : Nat) : Nat := w + w + ppStepSize w w

def ppSweepFwd (Nb Kb w p : Nat) : Nat → List AG
  | 0 => []
  | j + 1 =>
      ppSweepFwd Nb Kb w p j ++
      ppStepWitnessG Nb Kb (p + j) w (j + 2) (p + w)

/-- **Clean-ancilla Bennett prime-power / perfect-power factor-witness circuit:**
    sweeps all exponents `e = 2 .. w`, checks `divCheckG` on `natNthRoot N e (w + 1)`,
    OR-reduces the `w - 1` flags into `out`, and Bennett-uncomputes all `ppSweepSize w` scratch wires. -/
def primePowerWitnessG (Nb Kb out w p : Nat) : List AG :=
  let fwd := ppSweepFwd Nb Kb w p (w - 1)
  fwd ++ ([.x out] ++ isZeroG p out (w - 1) (p + w)) ++ fwd.reverse

theorem length_ppSweepFwd_le (Nb Kb w p : Nat) : ∀ m, m ≤ w →
    (ppSweepFwd Nb Kb w p m).length ≤ m * (760 * (w + 2) ^ 4 + 141 * (w + 1) ^ 2)
  | 0, _ => by simp [ppSweepFwd]
  | j + 1, hj => by
    simp only [ppSweepFwd, List.length_append]
    have ih := length_ppSweepFwd_le Nb Kb w p j (by omega)
    have hs := length_ppStepWitnessG_poly Nb Kb (p + j) w (j + 2) (p + w)
    have hpow : (j + 2 + 1) * (w + 2) ^ 3 ≤ (w + 2) ^ 4 := by
      have : j + 2 + 1 ≤ w + 2 := by omega
      calc (j + 2 + 1) * (w + 2) ^ 3 ≤ (w + 2) * (w + 2) ^ 3 := Nat.mul_le_mul_right _ this
        _ = (w + 2) ^ 4 := by rw [Nat.mul_comm, ← Nat.pow_succ]
    have h760 : 760 * (j + 2 + 1) * (w + 2) ^ 3 ≤ 760 * (w + 2) ^ 4 := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 760 hpow
    rw [Nat.add_mul, Nat.one_mul]; omega

/-- **PROVED.** Explicit polynomial `O(w ^ 5)` gate bound for `primePowerWitnessG`. -/
theorem length_primePowerWitnessG_poly (Nb Kb out w p : Nat) :
    (primePowerWitnessG Nb Kb out w p).length ≤ 1600 * (w + 2) ^ 5 + 300 * (w + 1) ^ 3 + 10 * (w + 1) := by
  unfold primePowerWitnessG
  simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil]
  have hf := length_ppSweepFwd_le Nb Kb w p (w - 1) (by omega)
  have hiz := length_isZeroG p out (w - 1) (p + w)
  have h5 : (w - 1) * (760 * (w + 2) ^ 4) ≤ 760 * (w + 2) ^ 5 := by
    calc (w - 1) * (760 * (w + 2) ^ 4)
        ≤ (w + 2) * (760 * (w + 2) ^ 4) := Nat.mul_le_mul_right _ (by omega)
      _ = 760 * (w + 2) ^ 5 := by rw [Nat.mul_left_comm, Nat.mul_comm (w + 2), ← Nat.pow_succ]
  have h3 : (w - 1) * (141 * (w + 1) ^ 2) ≤ 141 * (w + 1) ^ 3 := by
    calc (w - 1) * (141 * (w + 1) ^ 2)
        ≤ (w + 1) * (141 * (w + 1) ^ 2) := Nat.mul_le_mul_right _ (by omega)
      _ = 141 * (w + 1) ^ 3 := by rw [Nat.mul_left_comm, Nat.mul_comm (w + 1), ← Nat.pow_succ]
  rw [Nat.mul_add] at hf
  omega

theorem ppSweepFwd_valid (Nb Kb w p : Nat)
    (hN : Out Nb (w + 1) p (ppSweepSize w)) (hK : Out Kb (w + 1) p (ppSweepSize w)) :
    ∀ m, m ≤ w - 1 → Valid (ppSweepFwd Nb Kb w p m)
  | 0, _ => fun _ h => absurd h List.not_mem_nil
  | j + 1, hj => by
    unfold ppSweepFwd
    unfold ppSweepSize Out at hN hK
    have hmono := ppStepSize_mono w (j + 2) w (by omega)
    exact valid_append (ppSweepFwd_valid Nb Kb w p (by unfold ppSweepSize Out; exact hN)
      (by unfold ppSweepSize Out; exact hK) j (by omega))
      (ppStepWitnessG_valid Nb Kb (p + j) w (j + 2) (p + w)
        (by unfold Out; omega) (by unfold Out; omega) (by omega))

theorem primePowerWitnessG_valid (Nb Kb out w p : Nat) (hw : 2 ≤ w)
    (hN : Out Nb (w + 1) p (ppSweepSize w)) (hK : Out Kb (w + 1) p (ppSweepSize w))
    (hout : out < p ∨ p + ppSweepSize w ≤ out) :
    Valid (primePowerWitnessG Nb Kb out w p) := by
  have hvf := ppSweepFwd_valid Nb Kb w p hN hK (w - 1) (Nat.le_refl _)
  unfold ppSweepSize at hout
  unfold primePowerWitnessG
  refine valid_append (valid_append hvf (valid_append ?_ ?_)) (valid_reverse hvf)
  · intro g hg; simp only [List.mem_singleton] at hg; subst hg; trivial
  · exact isZeroG_valid_local p out (w - 1) (p + w) (by omega) (by unfold Out; omega) (by omega)

theorem ppSweepFwd_touch (Nb Kb w p : Nat) : ∀ m, m ≤ w - 1 →
    Touch (fun i => (p ≤ i ∧ i < p + ppSweepSize w) ∨ (Nb ≤ i ∧ i < Nb + (w + 1)) ∨
      (Kb ≤ i ∧ i < Kb + (w + 1))) (ppSweepFwd Nb Kb w p m)
  | 0, _ => fun _ h => absurd h List.not_mem_nil
  | j + 1, hj => by
    unfold ppSweepFwd
    have hmono : (w + 1) + nrSize (w + 1) (j + 2) + divCheckSize w ≤ ppStepSize w w :=
      ppStepSize_mono w (j + 2) w (by omega)
    refine touch_append (ppSweepFwd_touch Nb Kb w p j (by omega)) ?_
    unfold ppStepWitnessG divCheckG
    have htp : Touch (fun i => (p ≤ i ∧ i < p + ppSweepSize w) ∨
        (Nb ≤ i ∧ i < Nb + (w + 1)) ∨ (Kb ≤ i ∧ i < Kb + (w + 1)))
        (nthRootCleanG Nb (p + w) (w + 1) (j + 2) (p + w + (w + 1))) :=
      touch_mono (fun i hi => by
        unfold ppSweepSize
        rcases hi with h | h | h
        · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inr (Or.inl h)
        · exact Or.inl ⟨by omega, by omega⟩) (nthRootCleanG_touch _ _ _ _ _)
    refine touch_append (touch_append htp ?_) (touch_reverse htp)
    refine touch_append (touch_append ?_ ?_) (touch_reverse ?_)
    · exact touch_mono (fun i hi => by
        unfold ppSweepSize
        rcases hi with h | h | h | h
        · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact Or.inl ⟨by omega, by omega⟩) (divCheckFwd_touch _ _ _ _ _)
    · intro g hg; simp only [List.mem_singleton] at hg; subst hg
      unfold ppSweepSize
      have hdc : dcOffAnd w + 3 < divCheckSize w := by
        unfold divCheckSize dcOffAnd dcOffFlags dcOffZ dcOffDiv dcOffG3 dcOffG2 dcOffG1 geqSize divSize; omega
      exact ⟨Or.inl ⟨by omega, by omega⟩, Or.inl ⟨by omega, by omega⟩⟩
    · exact touch_mono (fun i hi => by
        unfold ppSweepSize
        rcases hi with h | h | h | h
        · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact Or.inl ⟨by omega, by omega⟩) (divCheckFwd_touch _ _ _ _ _)

theorem ppSweepFwd_spec (Nb Kb w p : Nat) (hw : 1 ≤ w)
    (hN : Out Nb (w + 1) p (ppSweepSize w)) (hK : Out Kb (w + 1) p (ppSweepSize w))
    (σ : Asg) (hz : ∀ i, p ≤ i → i < p + ppSweepSize w → σ i = false)
    (hNw : val σ Nb (w + 1) ≤ 2 ^ w) :
    ∀ m, m ≤ w - 1 →
      run (ppSweepFwd Nb Kb w p m) σ = fun i =>
        if p ≤ i ∧ i < p + m then
          decide (isDivWitness (val σ Nb (w + 1)) (val σ Kb (w + 1))
            (natNthRoot (val σ Nb (w + 1)) (i - p + 2) (w + 1)))
        else σ i
  | 0, _ => by
    funext i; simp only [ppSweepFwd, run_nil, show ¬ (p ≤ i ∧ i < p + 0) by omega, ↓reduceIte]
  | j + 1, hj => by
    have ih := ppSweepFwd_spec Nb Kb w p hw hN hK σ hz hNw j (by omega)
    set σ1 := run (ppSweepFwd Nb Kb w p j) σ
    have hσ1 : ∀ i, σ1 i =
        if p ≤ i ∧ i < p + j then
          decide (isDivWitness (val σ Nb (w + 1)) (val σ Kb (w + 1))
            (natNthRoot (val σ Nb (w + 1)) (i - p + 2) (w + 1)))
        else σ i := fun i => congrFun ih i
    unfold ppSweepSize Out at hN hK
    have hmono := ppStepSize_mono w (j + 2) w (by omega)
    have hN1 : val σ1 Nb (w + 1) = val σ Nb (w + 1) := val_congr (fun i a1 a2 => by
      rw [hσ1 i]; simp [show ¬ (p ≤ i ∧ i < p + j) by omega])
    have hK1 : val σ1 Kb (w + 1) = val σ Kb (w + 1) := val_congr (fun i a1 a2 => by
      rw [hσ1 i]; simp [show ¬ (p ≤ i ∧ i < p + j) by omega])
    have hstep := ppStepWitnessG_spec Nb Kb (p + j) w (j + 2) (p + w) hw (by omega)
      (by unfold Out; omega) (by unfold Out; omega) (by omega) (by omega) (by omega) σ1
      (fun i a1 a2 => by
        rw [hσ1 i]; simp only [show ¬ (p ≤ i ∧ i < p + j) by omega, ↓reduceIte]
        exact hz i (by omega) (by unfold ppSweepSize; omega))
      (by rw [hN1]; exact hNw)
    simp only [ppSweepFwd, run_append]
    rw [hstep]
    funext i
    by_cases hi : i = p + j
    · subst hi
      simp [hσ1 (p + j),
        hz (p + j) (by omega) (by unfold ppSweepSize; omega),
        hN1, hK1, show p ≤ p + j ∧ p + j < p + (j + 1) by omega]
    · simp only [hi, ↓reduceIte, hσ1 i]
      by_cases hlt : p ≤ i ∧ i < p + j
      · simp [hlt, show p ≤ i ∧ i < p + (j + 1) by omega]
      · simp [hlt, show ¬ (p ≤ i ∧ i < p + (j + 1)) by omega]

/-- **PROVED.** Clean-ancilla Bennett prime-power / perfect-power witness circuit spec:
    flips `out` iff there exists an exponent `2 ≤ e ≤ w` whose integer `e`-th root
    `natNthRoot N e (w + 1)` is a valid `FactoringLang` divisor witness, restoring all
    `ppSweepSize w` scratch wires to `false`. -/
theorem primePowerWitnessG_spec (Nb Kb out w p : Nat) (hw : 2 ≤ w)
    (hN : Out Nb (w + 1) p (ppSweepSize w)) (hK : Out Kb (w + 1) p (ppSweepSize w))
    (hout : out < p ∨ p + ppSweepSize w ≤ out)
    (houtN : out < Nb ∨ Nb + (w + 1) ≤ out) (houtK : out < Kb ∨ Kb + (w + 1) ≤ out)
    (σ : Asg) (hz : ∀ i, p ≤ i → i < p + ppSweepSize w → σ i = false)
    (hNw : val σ Nb (w + 1) ≤ 2 ^ w) :
    let N := val σ Nb (w + 1)
    let k := val σ Kb (w + 1)
    run (primePowerWitnessG Nb Kb out w p) σ = fun i =>
      if i = out then σ out ^^ decide (∃ e, e < w + 1 ∧ 2 ≤ e ∧ isDivWitness N k (natNthRoot N e (w + 1)))
      else σ i := by
  intro N k
  have hvf := ppSweepFwd_valid Nb Kb w p hN hK (w - 1) (Nat.le_refl _)
  have hfwd := ppSweepFwd_spec Nb Kb w p (by omega) hN hK σ hz hNw (w - 1) (Nat.le_refl _)
  set σ1 := run (ppSweepFwd Nb Kb w p (w - 1)) σ
  have hσ1 : ∀ i, σ1 i =
      if p ≤ i ∧ i < p + (w - 1) then
        decide (isDivWitness N k (natNthRoot N (i - p + 2) (w + 1)))
      else σ i := fun i => congrFun hfwd i
  have hout1 : σ1 out = σ out := by
    rw [hσ1 out]; unfold ppSweepSize at hout
    simp [show ¬ (p ≤ out ∧ out < p + (w - 1)) by omega]
  set σ1' := run [.x out] σ1
  have hσ1' : ∀ i, σ1' i = if i = out then !σ1 out else σ1 i := by
    intro i; simp only [σ1', run_cons, run_nil, AG.step]; split <;> simp [*]
  have hiz := isZeroG_spec p out (w - 1) (p + w) (by unfold Out; omega)
    (by unfold ppSweepSize at hout; omega) (by unfold ppSweepSize at hout; omega) σ1'
    (fun i a1 a2 => by
      rw [hσ1' i]; unfold ppSweepSize at hout
      simp only [show i ≠ out by omega, ↓reduceIte]
      rw [hσ1 i]
      simp only [show ¬ (p ≤ i ∧ i < p + (w - 1)) by omega, ↓reduceIte]
      exact hz i (by omega) (by unfold ppSweepSize; omega))
  have hzero_iff : val σ1' p (w - 1) = 0 ↔
      ¬ (∃ e, e < w + 1 ∧ 2 ≤ e ∧ isDivWitness N k (natNthRoot N e (w + 1))) := by
    rw [val_eq_zero_iff_all_false]
    constructor
    · intro hall ⟨e, hew, he2, hwit⟩
      have h := hall (e - 2) (by omega)
      rw [hσ1' (p + (e - 2))] at h
      unfold ppSweepSize at hout
      simp only [show p + (e - 2) ≠ out by omega, ↓reduceIte, hσ1 (p + (e - 2)),
        show p ≤ p + (e - 2) ∧ p + (e - 2) < p + (w - 1) by omega, and_self,
        show p + (e - 2) - p + 2 = e by omega] at h
      simp [hwit] at h
    · intro hno j hj
      rw [hσ1' (p + j)]
      unfold ppSweepSize at hout
      simp only [show p + j ≠ out by omega, ↓reduceIte, hσ1 (p + j),
        show p ≤ p + j ∧ p + j < p + (w - 1) by omega, and_self,
        show p + j - p + 2 = j + 2 by omega]
      simp [show ¬ isDivWitness N k (natNthRoot N (j + 2) (w + 1)) from
        fun hwit => hno ⟨j + 2, by omega, by omega, hwit⟩]
  set σ2 := run (isZeroG p out (w - 1) (p + w)) σ1'
  have htouch : Touch (fun i => i ≠ out) (ppSweepFwd Nb Kb w p (w - 1)) :=
    touch_mono (fun i hi => by rcases hi with h | h | h <;> omega)
      (ppSweepFwd_touch Nb Kb w p (w - 1) (Nat.le_refl _))
  have hrev := run_reverse_on_disjoint (ppSweepFwd Nb Kb w p (w - 1)) hvf htouch σ σ2
    (fun i hi => by
      rw [congrFun hiz i]; simp only [hi, ↓reduceIte, hσ1' i]; rfl)
  have htot : run (primePowerWitnessG Nb Kb out w p) σ =
      run (ppSweepFwd Nb Kb w p (w - 1)).reverse σ2 := by
    simp only [primePowerWitnessG, run_append, σ2, σ1', σ1]
  rw [htot]
  funext i
  by_cases hi : i = out
  · rw [hi, hrev.2 out (fun h => h rfl), congrFun hiz out]
    simp only [↓reduceIte, hσ1' out, hout1]
    by_cases hex : ∃ e, e < w + 1 ∧ 2 ≤ e ∧ isDivWitness N k (natNthRoot N e (w + 1))
    · have hnz : val σ1' p (w - 1) ≠ 0 := fun h0 => hzero_iff.mp h0 hex
      simp [hex, hnz]
    · have hz0 : val σ1' p (w - 1) = 0 := hzero_iff.mpr hex
      simp [hex, hz0]
  · simp only [hi, ↓reduceIte]; exact hrev.1 i hi

/-- **PROVED (Soundness).** Whenever `primePowerWitnessG` accepts, `FactoringLang (pairBits N k)` holds. -/
theorem primePowerWitnessG_sound (N k w : Nat)
    (h : ∃ e, e < w + 1 ∧ 2 ≤ e ∧ isDivWitness N k (natNthRoot N e (w + 1))) :
    FactoringLang (pairBits N k) := by
  obtain ⟨e, _, _, h2, hgk, hgN, hmod⟩ := h
  exact (pairBits_mem_FactoringLang_iff N k).mpr
    ⟨natNthRoot N e (w + 1), h2, hgk, hgN, Nat.dvd_of_mod_eq_zero hmod⟩

/-- **PROVED (Completeness on all perfect powers, hence all prime powers).**
    For any `N = b ^ e` with `2 ≤ e`, `2 ≤ b ≤ k`, `b < N`, and `N ≤ 2 ^ w`,
    `primePowerWitnessG` finds the exact root `b` and accepts. -/
theorem primePowerWitnessG_complete (b e k w : Nat)
    (hb : 2 ≤ b) (he : 2 ≤ e) (hbk : b ≤ k) (hNw : b ^ e ≤ 2 ^ w) :
    ∃ e', e' < w + 1 ∧ 2 ≤ e' ∧ isDivWitness (b ^ e) k (natNthRoot (b ^ e) e' (w + 1)) := by
  have hew : e ≤ w := by
    have h2e : 2 ^ e ≤ b ^ e := Nat.pow_le_pow_left hb e
    have h2le : 2 ^ e ≤ 2 ^ w := Nat.le_trans h2e hNw
    exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp h2le
  have hNlt : b ^ e < 2 ^ (w + 1) := by
    have : 2 ^ w < 2 ^ (w + 1) := Nat.pow_lt_pow_right (by omega : 1 < 2) (by omega)
    omega
  have hroot : natNthRoot (b ^ e) e (w + 1) = b := natNthRoot_pow_eq b e (w + 1) (by omega) hNlt
  have hbN : b < b ^ e := by
    simpa only [Nat.pow_one] using Nat.pow_lt_pow_right (by omega : 1 < b) (by omega : 1 < e)
  have hdvd : b ∣ b ^ e := by obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩; exact ⟨b ^ e', by rw [Nat.pow_succ, Nat.mul_comm]⟩
  refine ⟨e, by omega, he, ?_⟩
  rw [hroot]
  exact ⟨hb, hbk, hbN, Nat.mod_eq_zero_of_dvd hdvd⟩

end PvsBQP.Stage4.PrimePowerAG
