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

/-- Open residual: the composite `invA_spec` (value of `invRes` equals `euOut …`) is stated
    below as a precise unused `Prop`.  Closing it needs threading `EInv` / `r0 ≤ 2^w` through
    `euLoop_spec` after `invInit_spec`, then `invOut_spec` with `u0 ≤ N`; the individual
    pieces (`invInit_spec`, `euLoop_spec`, `invOut_spec`, `eu_inverse`) are all proved. -/
def InvASpecOpen : Prop :=
  ∀ (Ab Nr w p : Nat) (σ : Asg),
    Out Ab (w + 1) p (invSize w) → Out Nr (w + 1) p (invSize w) →
    (Ab + (w + 1) ≤ Nr ∨ Nr + (w + 1) ≤ Ab) →
    (∀ i, p ≤ i → i < p + invSize w → σ i = false) →
    2 ≤ val σ Nr (w + 1) → val σ Nr (w + 1) ≤ 2 ^ w →
    val σ Ab (w + 1) < val σ Nr (w + 1) → Nat.gcd (val σ Nr (w + 1)) (val σ Ab (w + 1)) = 1 →
    (∀ i, ¬ (p ≤ i ∧ i < p + invSize w) → run (invA Ab Nr w p) σ i = σ i) ∧
    val (run (invA Ab Nr w p) σ) (invRes w p) (w + 1) =
      euOut (val σ Nr (w + 1))
        (euIter (val σ Nr (w + 1)) (invSteps w)
          (euStart (val σ Nr (w + 1)) (val σ Ab (w + 1))))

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
