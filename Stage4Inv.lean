import Stage4EuLoop
import Stage4Pow

/-!
# Stage 4, in-circuit powering, part 2c: modular inverse from registers

Route chosen: **extended Euclid with restoring division** (Stage4Div / Stage4Euclid).
Alternatives rejected: `a^((ord−1)·2^j)` needs `ord` (as hard as the problem);
Euler/Fermat needs `φ(N)` (as hard as factoring).

`invA Ab Nr w p` initializes Euclid state `⟨N, a, 0, 1, true⟩` from registers, runs
`2(w+1)` steps, and writes `a⁻¹ mod N = euOut N (euIter …)` into `invRes`.
Gate list depends only on `w` and positions — no classical precomputation of the inverse.
-/

namespace PvsBQP
namespace Stage4
namespace Arith

open Kitaev

def invSteps (w : Nat) : Nat := 2 * (w + 1)
def invStateSize (w : Nat) : Nat := 4 * (w + 1) + 1
def invLoopOff (w : Nat) : Nat := invStateSize w
def invOutOff (w : Nat) : Nat := invLoopOff w + invSteps w * euSize w
/-- Contiguous region: init block + loop + geq work + result register. -/
def invSize (w : Nat) : Nat := invOutOff w + geqSize (w + 1) + (w + 1)
def invRes (w p : Nat) : Nat := p + invOutOff w + geqSize (w + 1)

/-- Initialize Euclid state `⟨N, a, 0, 1, true⟩` at base `p`. -/
def invInitG (Ab Nr w p : Nat) : List AG :=
  copyG Nr p (w + 1) ++ copyG Ab (p + (w + 1)) (w + 1) ++
    [AG.x (p + 3 * (w + 1)), AG.x (p + 4 * (w + 1))]

theorem invInitG_writes (Ab Nr w p : Nat) :
    WritesIn (fun i => p ≤ i ∧ i < p + invStateSize w) (invInitG Ab Nr w p) := by
  unfold invInitG invStateSize
  refine writes_append (writes_append (writes_mono (fun i h => by omega) (copyG_writes _ _ _))
    (writes_mono (fun i h => by omega) (copyG_writes _ _ _))) ?_
  intro g hg; simp at hg; rcases hg with h | h <;> subst h <;> simp only [AG.tgt] <;> omega

theorem invInitG_touch (Ab Nr w p : Nat) :
    Touch (fun i => (p ≤ i ∧ i < p + invStateSize w) ∨ (Ab ≤ i ∧ i < Ab + (w + 1)) ∨
      (Nr ≤ i ∧ i < Nr + (w + 1))) (invInitG Ab Nr w p) := by
  unfold invInitG invStateSize
  refine touch_append (touch_append (touch_mono (fun i h => by omega) (copyG_touch _ _ _))
    (touch_mono (fun i h => by omega) (copyG_touch _ _ _))) ?_
  intro g hg; simp at hg; rcases hg with h | h <;> subst h <;> simp only [AG.all] <;> omega

theorem invInitG_valid (Ab Nr w p : Nat)
    (hA : Out Ab (w + 1) p (invStateSize w)) (hN : Out Nr (w + 1) p (invStateSize w))
    (hAN : Ab + (w + 1) ≤ Nr ∨ Nr + (w + 1) ≤ Ab) :
    Valid (invInitG Ab Nr w p) := by
  unfold invInitG Out invStateSize at *
  refine valid_append (valid_append (copyG_valid _ _ _ (by omega)) (copyG_valid _ _ _ (by omega))) ?_
  intro g hg; simp at hg; rcases hg with h | h <;> subst h <;> trivial

set_option maxHeartbeats 2000000 in
/-- After `invInitG` on a zeroed block, the state is `euStart N a`. -/
theorem invInit_spec (Ab Nr w p : Nat) (σ : Asg)
    (hA : Out Ab (w + 1) p (invStateSize w)) (hN : Out Nr (w + 1) p (invStateSize w))
    (hAN : Ab + (w + 1) ≤ Nr ∨ Nr + (w + 1) ≤ Ab)
    (hz : ∀ i, p ≤ i → i < p + invStateSize w → σ i = false) :
    (∀ i, ¬ (p ≤ i ∧ i < p + invStateSize w) → run (invInitG Ab Nr w p) σ i = σ i) ∧
    stOf (run (invInitG Ab Nr w p) σ) p w = euStart (val σ Nr (w + 1)) (val σ Ab (w + 1)) := by
  refine ⟨fun i hi => run_frame (invInitG_writes _ _ _ _) σ hi, ?_⟩
  unfold invInitG Out invStateSize at *
  simp only [run_append]
  have c1 := copyG_spec Nr p (w + 1) (by omega) σ
  generalize hσ1 : run (copyG Nr p (w + 1)) σ = σ1 at c1
  have c2 := copyG_spec Ab (p + (w + 1)) (w + 1) (by omega) σ1
  generalize hσ2 : run (copyG Ab (p + (w + 1)) (w + 1)) σ1 = σ2 at c2
  -- two x gates
  have sx3 : ∀ i, run [AG.x (p + 3 * (w + 1))] σ2 i =
      if i = p + 3 * (w + 1) then !σ2 i else σ2 i := fun i => rfl
  generalize hσ3 : run [AG.x (p + 3 * (w + 1))] σ2 = σ3 at sx3
  have sx4 : ∀ i, run [AG.x (p + 4 * (w + 1))] σ3 i =
      if i = p + 4 * (w + 1) then !σ3 i else σ3 i := fun i => rfl
  have zMid : ∀ i, p + 2 * (w + 1) ≤ i → i < p + 4 * (w + 1) + 1 → σ2 i = false :=
    fun i a b => by
      rw [c2, ite_f (by omega), ← hσ1, copyG_spec Nr p (w + 1) (by omega), ite_f (by omega)]
      exact hz i (by omega) (by omega)
  have vN2 : val σ2 p (w + 1) = val σ Nr (w + 1) := by
    have vN1 : val σ1 p (w + 1) = val σ Nr (w + 1) := by
      apply val_of_bits; intro i hi
      rw [c1, ite_t (by omega), hz _ (by omega) (by omega), Nat.add_sub_cancel_left]; simp
    rw [← vN1]; exact val_congr (fun i a b => by rw [c2, ite_f (by omega)])
  have vA1 : val σ1 Ab (w + 1) = val σ Ab (w + 1) :=
    val_congr (fun i a b => by rw [← hσ1, copyG_spec Nr p (w + 1) (by omega), ite_f (by omega)])
  have vA2 : val σ2 (p + (w + 1)) (w + 1) = val σ Ab (w + 1) := by
    rw [← vA1]; apply val_of_bits; intro i hi
    rw [c2, ite_t (by omega), ← hσ1, copyG_spec Nr p (w + 1) (by omega), ite_f (by omega),
      hz _ (by omega) (by omega), Nat.add_sub_cancel_left]; simp
  have zU0 : val σ2 (p + 2 * (w + 1)) (w + 1) = 0 :=
    val_zero (fun i a b => zMid i a (by omega))
  -- lift values across x gates
  have fr3 : ∀ i, i ≠ p + 3 * (w + 1) → σ3 i = σ2 i := fun i h => by rw [sx3, ite_f h]
  have fr4 : ∀ i, i ≠ p + 4 * (w + 1) → run [AG.x (p + 4 * (w + 1))] σ3 i = σ3 i :=
    fun i h => by rw [sx4, ite_f h]
  generalize hσ4 : run [AG.x (p + 4 * (w + 1))] σ3 = σ4 at sx4 fr4
  have vr0 : val σ4 p (w + 1) = val σ Nr (w + 1) := by
    rw [← vN2]
    apply val_congr; intro i a b
    have hi : i ≠ p + 4 * (w + 1) := by omega
    have hj : i ≠ p + 3 * (w + 1) := by omega
    rw [fr4 i hi, fr3 i hj]
  have vr1 : val σ4 (p + (w + 1)) (w + 1) = val σ Ab (w + 1) := by
    rw [← vA2]
    apply val_congr; intro i a b
    have hi : i ≠ p + 4 * (w + 1) := by omega
    have hj : i ≠ p + 3 * (w + 1) := by omega
    rw [fr4 i hi, fr3 i hj]
  have vu0 : val σ4 (p + 2 * (w + 1)) (w + 1) = 0 := by
    rw [← zU0]
    apply val_congr; intro i a b
    have hi : i ≠ p + 4 * (w + 1) := by omega
    have hj : i ≠ p + 3 * (w + 1) := by omega
    rw [fr4 i hi, fr3 i hj]
  have vu1h : val σ3 (p + 3 * (w + 1)) (w + 1) = 1 := by
    show (σ3 (p + 3 * (w + 1))).toNat + 2 * val σ3 (p + 3 * (w + 1) + 1) w = 1
    rw [sx3, ite_t rfl, zMid _ (by omega) (by omega),
      val_zero (fun i a b => by
        have hi : i ≠ p + 3 * (w + 1) := by omega
        rw [sx3, ite_f hi]; exact zMid i (by omega) (by omega))]
    rfl
  have vu1 : val σ4 (p + 3 * (w + 1)) (w + 1) = 1 := by
    refine Eq.trans ?_ vu1h
    apply val_congr; intro i a b
    have hi : i ≠ p + 4 * (w + 1) := by omega
    rw [fr4 i hi]
  have vp : σ4 (p + 4 * (w + 1)) = true := by
    rw [sx4, ite_t rfl, sx3, ite_f (by omega), zMid _ (by omega) (by omega)]; rfl
  have runEq : run [AG.x (p + 3 * (w + 1)), AG.x (p + 4 * (w + 1))] σ2 = σ4 := by
    change run [AG.x (p + 4 * (w + 1))] (run [AG.x (p + 3 * (w + 1))] σ2) = σ4
    rw [hσ3, hσ4]
  rw [runEq, show euStart (val σ Nr (w + 1)) (val σ Ab (w + 1)) =
      (⟨val σ Nr (w + 1), val σ Ab (w + 1), 0, 1, true⟩ : ES) from rfl]
  unfold stOf; simp only [vr0, vr1, vu0, vu1, vp]

/-- Full inverse: init + `2(w+1)` Euclid steps + inverse readout into `invRes`. -/
def invA (Ab Nr w p : Nat) : List AG :=
  invInitG Ab Nr w p ++
    euLoopG Nr w p (invSteps w) (p + invLoopOff w) ++
    invOutG Nr (euBase w p (invSteps w) (p + invLoopOff w) + 2 * (w + 1))
      (euBase w p (invSteps w) (p + invLoopOff w) + 4 * (w + 1))
      (invRes w p) w (p + invOutOff w)

theorem invRes_loc (w p : Nat) :
    p ≤ invRes w p ∧ invRes w p + (w + 1) ≤ p + invSize w := by
  unfold invRes invSize invOutOff; omega

theorem invA_writes (Ab Nr w p : Nat) :
    WritesIn (fun i => p ≤ i ∧ i < p + invSize w) (invA Ab Nr w p) := by
  simp only [invA, invSize, invOutOff, invLoopOff, invSteps, invStateSize, invRes]
  have hE := euBase_loc w p (2 * (w + 1)) (p + (4 * (w + 1) + 1))
  have hBound : p ≤ euBase w p (2 * (w + 1)) (p + (4 * (w + 1) + 1)) ∧
      euBase w p (2 * (w + 1)) (p + (4 * (w + 1) + 1)) + 4 * (w + 1) + 1 ≤
        p + ((4 * (w + 1) + 1) + 2 * (w + 1) * euSize w) := by
    rcases hE with hb | hb
    · rw [hb]; omega
    · omega
  refine writes_append (writes_append
    (writes_mono (fun i h => by unfold invStateSize at h; omega) (invInitG_writes _ _ _ _))
    (writes_mono (fun i h => by omega) (euLoopG_writes _ _ _ _ _)))
    (writes_mono (fun i h => by
      rcases h with h | h | h
      · omega
      · -- i = parity wire of final block
        subst h; exact ⟨by omega, by omega⟩
      · omega) (invOutG_writes _ _ _ _ _ _))

theorem invA_touch (Ab Nr w p : Nat) :
    Touch (fun i => (p ≤ i ∧ i < p + invSize w) ∨ (Ab ≤ i ∧ i < Ab + (w + 1)) ∨
      (Nr ≤ i ∧ i < Nr + (w + 1))) (invA Ab Nr w p) := by
  simp only [invA, invSize, invOutOff, invLoopOff, invSteps, invStateSize, invRes]
  have hE := euBase_loc w p (2 * (w + 1)) (p + (4 * (w + 1) + 1))
  have hBound : p ≤ euBase w p (2 * (w + 1)) (p + (4 * (w + 1) + 1)) ∧
      euBase w p (2 * (w + 1)) (p + (4 * (w + 1) + 1)) + 4 * (w + 1) + 1 ≤
        p + ((4 * (w + 1) + 1) + 2 * (w + 1) * euSize w) := by
    rcases hE with hb | hb
    · rw [hb]; omega
    · omega
  refine touch_append (touch_append
    (touch_mono (fun i h => by
      rcases h with h | h | h
      · unfold invStateSize at h; omega
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)) (invInitG_touch _ _ _ _))
    (touch_mono (fun i h => by
      rcases h with h | h | h
      · omega
      · left; omega
      · exact Or.inr (Or.inr h)) (euLoopG_touch _ _ _ _ _)))
    (touch_mono (fun i h => by
      rcases h with h | h | h | h | h
      · omega
      · exact Or.inr (Or.inr h)
      · left; omega
      · left; subst h; omega
      · left; omega) (invOutG_touch _ _ _ _ _ _))

/-- Helper: init-block size fits in `invSize`. -/
theorem invStateSize_le_invSize (w : Nat) : invStateSize w ≤ invSize w := by
  unfold invSize invOutOff invLoopOff invStateSize invSteps; omega

/-- Helper: loop region sits inside `invSize`. -/
theorem invLoop_region (w p : Nat) :
    p + invLoopOff w + invSteps w * euSize w ≤ p + invSize w := by
  unfold invSize invOutOff invLoopOff invSteps; omega

theorem euBase_bound (w p : Nat) :
    p ≤ euBase w p (invSteps w) (p + invLoopOff w) ∧
    euBase w p (invSteps w) (p + invLoopOff w) + 4 * (w + 1) + 1 ≤ p + invOutOff w := by
  unfold invOutOff invLoopOff invSteps invStateSize
  have hE := euBase_loc w p (2 * (w + 1)) (p + (4 * (w + 1) + 1))
  rcases hE with hb | hb
  · rw [hb]; omega
  · omega

theorem invA_valid (Ab Nr w p : Nat) (hA : Out Ab (w + 1) p (invSize w))
    (hN : Out Nr (w + 1) p (invSize w))
    (hAN : Ab + (w + 1) ≤ Nr ∨ Nr + (w + 1) ≤ Ab) :
    Valid (invA Ab Nr w p) := by
  unfold invA
  have hsle := invStateSize_le_invSize w
  have hlrg := invLoop_region w p
  have hbound := euBase_bound w p
  have v0 : Valid (invInitG Ab Nr w p) :=
    invInitG_valid Ab Nr w p
      (by unfold Out at hA ⊢; omega)
      (by unfold Out at hN ⊢; omega) hAN
  have v1 : Valid (euLoopG Nr w p (invSteps w) (p + invLoopOff w)) := by
    refine euLoopG_valid Nr w p (invSteps w) (p + invLoopOff w)
      (by unfold Out invLoopOff invStateSize; omega) ?_
    unfold Out at hN ⊢
    rcases hN with h | h
    · left; omega
    · right; omega
  have hB := hbound
  -- hB: p ≤ euBase … ∧ euBase … + 4(w+1)+1 ≤ p+invOutOff
  have v2 : Valid (invOutG Nr
      (euBase w p (invSteps w) (p + invLoopOff w) + 2 * (w + 1))
      (euBase w p (invSteps w) (p + invLoopOff w) + 4 * (w + 1))
      (invRes w p) w (p + invOutOff w)) := by
    refine invOutG_valid Nr _ _ _ w _ ?N ?U ?P ?T ?TU ?TP
    case N =>
      change Out Nr (w + 1) (p + invOutOff w) (geqSize (w + 1))
      unfold Out at hN ⊢
      have hex : p + invOutOff w + geqSize (w + 1) ≤ p + invSize w := by
        unfold invSize; omega
      rcases hN with h | h
      · exact Or.inl (Nat.le_trans h (Nat.le_add_right _ _))
      · exact Or.inr (Nat.le_trans hex h)
    case U =>
      change Out (euBase w p (invSteps w) (p + invLoopOff w) + 2 * (w + 1))
        (w + 1) (p + invOutOff w) (geqSize (w + 1))
      -- left: base+3(w+1) ≤ p+invOutOff
      left
      have := hB.2
      omega
    case P =>
      -- Pw < pOut
      left
      have := hB.2
      omega
    case T =>
      change Out (invRes w p) (w + 1) (p + invOutOff w) (geqSize (w + 1))
      -- pOut + geqSize ≤ invRes (definitionally equal)
      right
      show p + invOutOff w + geqSize (w + 1) ≤ invRes w p
      exact Nat.le_of_eq (by unfold invRes; rfl)
    case TU =>
      right
      -- Ub+(w+1) ≤ invRes
      have := hB.2
      unfold invRes
      omega
    case TP =>
      left
      have := hB.2
      unfold invRes
      omega
  exact valid_append (valid_append v0 v1) v2

set_option maxHeartbeats 4000000 in
/-- **In-circuit modular inverse (proved).**  On a zeroed region, with `2 ≤ N ≤ 2^w`,
    `a < N`, `gcd(N,a)=1` held in registers, `invA` leaves `euOut (euIter … (euStart N a))`
    (= `a⁻¹ mod N` by `eu_inverse`) in `invRes` and changes nothing outside its region. -/
theorem invA_spec (Ab Nr w p : Nat) (σ : Asg)
    (hA : Out Ab (w + 1) p (invSize w)) (hN : Out Nr (w + 1) p (invSize w))
    (hAN : Ab + (w + 1) ≤ Nr ∨ Nr + (w + 1) ≤ Ab)
    (hz : ∀ i, p ≤ i → i < p + invSize w → σ i = false)
    (hN2 : 2 ≤ val σ Nr (w + 1)) (hNw : val σ Nr (w + 1) ≤ 2 ^ w)
    (ha : val σ Ab (w + 1) < val σ Nr (w + 1))
    (hg : Nat.gcd (val σ Nr (w + 1)) (val σ Ab (w + 1)) = 1) :
    (∀ i, ¬ (p ≤ i ∧ i < p + invSize w) → run (invA Ab Nr w p) σ i = σ i) ∧
    val (run (invA Ab Nr w p) σ) (invRes w p) (w + 1) =
      euOut (val σ Nr (w + 1))
        (euIter (val σ Nr (w + 1)) (invSteps w)
          (euStart (val σ Nr (w + 1)) (val σ Ab (w + 1)))) := by
  refine ⟨fun i hi => run_frame (invA_writes _ _ _ _) σ hi, ?_⟩
  have hBound := euBase_bound w p
  have hsle := invStateSize_le_invSize w
  have hlrg := invLoop_region w p
  unfold invA
  rw [run_append, run_append]
  -- Phase 1: init
  have hInitA : Out Ab (w + 1) p (invStateSize w) := by
    unfold Out at hA ⊢; have := invStateSize_le_invSize w; omega
  have hInitN : Out Nr (w + 1) p (invStateSize w) := by
    unfold Out at hN ⊢; have := invStateSize_le_invSize w; omega
  obtain ⟨fr1, st1⟩ := invInit_spec Ab Nr w p σ hInitA hInitN hAN
    (fun i a b => hz i a (by have := invStateSize_le_invSize w; omega))
  generalize hσ1 : run (invInitG Ab Nr w p) σ = σ1 at fr1 st1
  have vN1 : val σ1 Nr (w + 1) = val σ Nr (w + 1) := by
    refine val_congr ?_
    intro i (hi1 : Nr ≤ i) (hi2 : i < Nr + (w + 1))
    refine fr1 i ?_
    have hNout : Nr + (w + 1) ≤ p ∨ p + invStateSize w ≤ Nr := by
      simpa [Out] using hInitN
    rcases hNout with hL | hR
    · have hit : i < p := Nat.lt_of_lt_of_le hi2 hL
      exact fun ⟨hp, _⟩ => Nat.not_le_of_gt hit hp
    · have hit : p + invStateSize w ≤ i := Nat.le_trans hR hi1
      exact fun ⟨_, hiu⟩ => Nat.not_lt_of_ge hit hiu
  -- Phase 2: loop
  have hLoopI : Out p (4 * (w + 1) + 1) (p + invLoopOff w) (invSteps w * euSize w) := by
    unfold Out invLoopOff invStateSize; omega
  have hLoopN : Out Nr (w + 1) (p + invLoopOff w) (invSteps w * euSize w) := by
    have hN' : Nr + (w + 1) ≤ p ∨ p + invSize w ≤ Nr := by unfold Out at hN; exact hN
    have hR := invLoop_region w p
    change Nr + (w + 1) ≤ p + invLoopOff w ∨
      p + invLoopOff w + invSteps w * euSize w ≤ Nr
    rcases hN' with h | h
    · left; unfold invLoopOff; omega
    · right; have := invLoop_region w p; omega
  have hr0 : (stOf σ1 p w).r0 ≤ 2 ^ w := by
    rw [st1]; exact hNw
  have hr1 : (stOf σ1 p w).r1 ≤ 2 ^ w := by
    rw [st1]; exact Nat.le_trans (Nat.le_of_lt ha) hNw
  have hu0 : (stOf σ1 p w).u0 < val σ1 Nr (w + 1) := by
    rw [st1, vN1]; change 0 < val σ Nr (w + 1); omega
  have hu1 : (stOf σ1 p w).u1 < val σ1 Nr (w + 1) := by
    rw [st1, vN1]; change 1 < val σ Nr (w + 1); omega
  obtain ⟨fr2, st2⟩ := euLoop_spec Nr w p (invSteps w) (p + invLoopOff w) σ1 hLoopI hLoopN
    (fun i (hi1 : p + invLoopOff w ≤ i)
        (hi2 : i < p + invLoopOff w + invSteps w * euSize w) => by
      have hEq : invLoopOff w = invStateSize w := rfl
      have hine : ¬ (p ≤ i ∧ i < p + invStateSize w) := by omega
      rw [fr1 i hine]
      have hEnd := invLoop_region w p
      exact hz i (by omega) (by omega))
    (by rw [vN1]; exact hNw) hr0 hr1 hu0 hu1
  generalize hσ2 : run (euLoopG Nr w p (invSteps w) (p + invLoopOff w)) σ1 = σ2 at fr2 st2
  have vN2 : val σ2 Nr (w + 1) = val σ Nr (w + 1) := by
    rw [← vN1]
    refine val_congr ?_
    intro i (hi1 : Nr ≤ i) (hi2 : i < Nr + (w + 1))
    refine fr2 i ?_
    have hNout : Nr + (w + 1) ≤ p + invLoopOff w ∨
        p + invLoopOff w + invSteps w * euSize w ≤ Nr := by
      simpa [Out] using hLoopN
    rcases hNout with hL | hR
    · have hit : i < p + invLoopOff w := Nat.lt_of_lt_of_le hi2 hL
      exact fun ⟨hpl, _⟩ => Nat.not_le_of_gt hit hpl
    · have hit : p + invLoopOff w + invSteps w * euSize w ≤ i := Nat.le_trans hR hi1
      exact fun ⟨_, hiu⟩ => Nat.not_lt_of_ge hit hiu
  have st2' : stOf σ2 (euBase w p (invSteps w) (p + invLoopOff w)) w =
      euIter (val σ Nr (w + 1)) (invSteps w)
        (euStart (val σ Nr (w + 1)) (val σ Ab (w + 1))) := by
    rw [st2, st1, vN1]
  have hE0 : EInv (val σ Nr (w + 1)) (val σ Ab (w + 1))
      (euStart (val σ Nr (w + 1)) (val σ Ab (w + 1))) := by
    refine ⟨Nat.lt_of_lt_of_le (by decide : 0 < 2) hN2,
      Nat.lt_of_lt_of_le (by decide : 1 < 2) hN2, hg, Or.inr ha, fun _ => ⟨?_, ?_⟩,
      fun h => absurd h (by simp [euStart])⟩
    · simp [euStart]
    · simp [euStart]
  have hEI := einv_iter (val σ Nr (w + 1)) (val σ Ab (w + 1)) (by omega) (invSteps w) _ hE0
  rw [← st2'] at hEI
  -- abbreviations (local lets, unfolded by rfl)
  let B := euBase w p (invSteps w) (p + invLoopOff w)
  let Ub := B + 2 * (w + 1)
  let Pw := B + 4 * (w + 1)
  let po := p + invOutOff w
  let Tb := invRes w p
  have hBpos := euBase_bound w p
  have hu0N : val σ2 Ub (w + 1) ≤ val σ2 Nr (w + 1) := by
    have : (stOf σ2 B w).u0 < val σ Nr (w + 1) := hEI.1
    show val σ2 (B + 2 * (w + 1)) (w + 1) ≤ val σ2 Nr (w + 1)
    rw [vN2]; exact Nat.le_of_lt this
  have hOutN : Out Nr (w + 1) po (geqSize (w + 1)) := by
    have hN' : Nr + (w + 1) ≤ p ∨ p + invSize w ≤ Nr := by simpa [Out] using hN
    show Nr + (w + 1) ≤ p + invOutOff w ∨ p + invOutOff w + geqSize (w + 1) ≤ Nr
    have hsz : invSize w = invOutOff w + geqSize (w + 1) + (w + 1) := rfl
    rcases hN' with h | h
    · left; omega
    · right; omega
  have hOutU : Out Ub (w + 1) po (geqSize (w + 1)) := by
    show Ub + (w + 1) ≤ p + invOutOff w ∨ p + invOutOff w + geqSize (w + 1) ≤ Ub
    -- Ub = B+2n sits in [p, p+invOutOff)
    have := euBase_bound w p
    omega
  have hOutP : Pw < po ∨ po + geqSize (w + 1) ≤ Pw := by
    show Pw < p + invOutOff w ∨ p + invOutOff w + geqSize (w + 1) ≤ Pw
    have := euBase_bound w p
    omega
  have hOutT : Out Tb (w + 1) po (geqSize (w + 1)) := by
    -- Tb = p+invOutOff+geqSize, so geq region ends where Tb starts
    show invRes w p + (w + 1) ≤ p + invOutOff w ∨
      p + invOutOff w + geqSize (w + 1) ≤ invRes w p
    unfold invRes; omega
  have hTU : Tb + (w + 1) ≤ Ub ∨ Ub + (w + 1) ≤ Tb := by
    -- Ub < po ≤ Tb
    have := euBase_bound w p
    show invRes w p + (w + 1) ≤ Ub ∨ Ub + (w + 1) ≤ invRes w p
    unfold invRes; omega
  have hTP : Pw < Tb ∨ Tb + (w + 1) ≤ Pw := by
    have := euBase_bound w p
    show Pw < invRes w p ∨ invRes w p + (w + 1) ≤ Pw
    unfold invRes; omega
  have hPU : Pw < Ub ∨ Ub + (w + 1) ≤ Pw := by
    -- Pw = B+4n, Ub = B+2n, so Ub+(w+1) = B+3n ≤ B+4n = Pw
    show Pw < Ub ∨ Ub + (w + 1) ≤ Pw
    omega
  have hzOut : ∀ i, po ≤ i → i < po + geqSize (w + 1) → σ2 i = false := by
    intro i a b
    change p + invOutOff w ≤ i at a
    change i < p + invOutOff w + geqSize (w + 1) at b
    have hOff : invOutOff w = invLoopOff w + invSteps w * euSize w := rfl
    have hs : invStateSize w ≤ invOutOff w := by
      unfold invOutOff invLoopOff invStateSize invSteps; omega
    have h2 : ¬ (p + invLoopOff w ≤ i ∧
        i < p + invLoopOff w + invSteps w * euSize w) := by
      intro h; omega
    have h1 : ¬ (p ≤ i ∧ i < p + invStateSize w) := by
      refine fun ⟨_, hiu⟩ => Nat.not_lt_of_ge ?_ hiu
      exact Nat.le_trans (Nat.add_le_add_left hs p) a
    rw [fr2 i h2, fr1 i h1]
    have hsz : invSize w = invOutOff w + geqSize (w + 1) + (w + 1) := rfl
    exact hz i (by omega) (by omega)
  have hzTb : ∀ i, Tb ≤ i → i < Tb + (w + 1) → σ2 i = false := by
    intro i a b
    change invRes w p ≤ i at a
    change i < invRes w p + (w + 1) at b
    have hR : invRes w p = p + invOutOff w + geqSize (w + 1) := rfl
    have hOff : invOutOff w = invLoopOff w + invSteps w * euSize w := rfl
    rw [hR] at a b
    have h2 : ¬ (p + invLoopOff w ≤ i ∧
        i < p + invLoopOff w + invSteps w * euSize w) := by
      intro h; omega
    have h1 : ¬ (p ≤ i ∧ i < p + invStateSize w) := by
      refine fun ⟨_, hiu⟩ => Nat.not_lt_of_ge ?_ hiu
      have hs : invStateSize w ≤ invOutOff w := by
        unfold invOutOff invLoopOff invStateSize invSteps; omega
      have : p + invOutOff w ≤ i := by omega
      exact Nat.le_trans (Nat.add_le_add_left hs _) this
    rw [fr2 i h2, fr1 i h1]
    have hsz : invSize w = invOutOff w + geqSize (w + 1) + (w + 1) := rfl
    exact hz i (by omega) (by omega)
  have hv := invOut_spec Nr Ub Pw Tb w po σ2 hOutN hOutU hOutP hOutT hTU hTP hPU
    hzOut hzTb hu0N
  -- finish
  change val (run (invOutG Nr Ub Pw Tb w po) σ2) Tb (w + 1) = _
  rw [hv]
  change (if σ2 Pw then val σ2 Nr (w + 1) - val σ2 Ub (w + 1) else val σ2 Ub (w + 1)) = _
  have vP : σ2 Pw = (stOf σ2 B w).par := rfl
  have vU : val σ2 Ub (w + 1) = (stOf σ2 B w).u0 := rfl
  rw [vP, vU, vN2]
  -- now: if (stOf σ2 B).par then N - u0 else u0  =  euOut (euIter ...)
  have stEq : stOf σ2 B w =
      euIter (val σ Nr (w + 1)) (invSteps w)
        (euStart (val σ Nr (w + 1)) (val σ Ab (w + 1))) := st2'
  unfold euOut
  rw [show (stOf σ2 B w).par =
        (euIter (val σ Nr (w + 1)) (invSteps w)
          (euStart (val σ Nr (w + 1)) (val σ Ab (w + 1)))).par from by rw [stEq],
      show (stOf σ2 B w).u0 =
        (euIter (val σ Nr (w + 1)) (invSteps w)
          (euStart (val σ Nr (w + 1)) (val σ Ab (w + 1)))).u0 from by rw [stEq]]

/-! ### Gate counts -/

theorem length_invInitG (Ab Nr w p : Nat) :
    (invInitG Ab Nr w p).length = 2 * (w + 1) + 2 := by
  simp only [invInitG, List.length_append, List.length_cons, List.length_nil, length_copyG]
  omega

theorem length_invA (Ab Nr w p : Nat) :
    (invA Ab Nr w p).length =
      2 * (w + 1) + 2 + invSteps w * euStepLen w +
        ((8 * (w + 1) + 1) + (2 * (w + 1) + 2)) := by
  simp only [invA, List.length_append, length_invInitG, length_euLoopG, length_invOutG]


end Arith
end Stage4
end PvsBQP
