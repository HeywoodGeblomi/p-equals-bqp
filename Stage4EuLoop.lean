import Stage4Euclid

/-!
# Stage 4, in-circuit powering, part 2b: the extended-Euclid loop and the inverse read-out

State block at base `Ib` (`n = w + 1`): `r₀ @ Ib`, `r₁ @ Ib+n`, `u₀ @ Ib+2n`, `u₁ @ Ib+3n`,
parity wire `Ib+4n`.  `euLoopG` chains `m` copies of `euStepG`, each reading the previous
step's output block; `euLoop_spec` proves the final block holds `euIter N m s`.
`invOutG` reads the inverse `par ? N - u₀ : u₀` out of a finished block.
-/

namespace PvsBQP
namespace Stage4
namespace Arith

open Kitaev

def euLoopG (Nr w : Nat) : Nat → Nat → Nat → List AG
  | _, 0, _ => []
  | Ib, m + 1, p => euStepG Ib (Ib + (w + 1)) (Ib + 2 * (w + 1)) (Ib + 3 * (w + 1)) (Ib + 4 * (w + 1))
      Nr w p ++ euLoopG Nr w (eS w p) m (p + euSize w)

def euBase (w : Nat) : Nat → Nat → Nat → Nat
  | Ib, 0, _ => Ib
  | _, m + 1, p => euBase w (eS w p) m (p + euSize w)

/-- The state held in a 5-register block. -/
def stOf (σ : Asg) (Ib w : Nat) : ES :=
  ⟨val σ Ib (w + 1), val σ (Ib + (w + 1)) (w + 1), val σ (Ib + 2 * (w + 1)) (w + 1),
    val σ (Ib + 3 * (w + 1)) (w + 1), σ (Ib + 4 * (w + 1))⟩

theorem euBase_loc (w : Nat) : ∀ (Ib m p : Nat),
    euBase w Ib m p = Ib ∨
      (p ≤ euBase w Ib m p ∧ euBase w Ib m p + 4 * (w + 1) + 1 ≤ p + m * euSize w)
  | _, 0, _ => Or.inl rfl
  | Ib, m + 1, p => by
    right
    change p ≤ euBase w (eS w p) m (p + euSize w) ∧
      euBase w (eS w p) m (p + euSize w) + 4 * (w + 1) + 1 ≤ p + (m + 1) * euSize w
    have e : (m + 1) * euSize w = m * euSize w + euSize w := by rw [Nat.add_mul, Nat.one_mul]
    rw [e]
    have hs : eS w p + 4 * (w + 1) + 1 ≤ p + euSize w := by unfold eS eM eD euSize; omega
    rcases euBase_loc w (eS w p) m (p + euSize w) with h | h
    · rw [h]; unfold eS eM eD euSize at *; omega
    · omega

theorem euLoopG_writes (Nr w : Nat) : ∀ (Ib m p : Nat),
    WritesIn (fun i => p ≤ i ∧ i < p + m * euSize w) (euLoopG Nr w Ib m p)
  | _, 0, _ => fun g hg => by simp [euLoopG] at hg
  | Ib, m + 1, p => by
    have e : (m + 1) * euSize w = m * euSize w + euSize w := by rw [Nat.add_mul, Nat.one_mul]
    rw [e]
    exact writes_append (writes_mono (fun i h => by omega) (euStepG_writes _ _ _ _ _ _ _ _))
      (writes_mono (fun i h => by omega) (euLoopG_writes Nr w _ m _))

theorem euLoopG_touch (Nr w : Nat) : ∀ (Ib m p : Nat),
    Touch (fun i => (p ≤ i ∧ i < p + m * euSize w) ∨ (Ib ≤ i ∧ i < Ib + 4 * (w + 1) + 1) ∨
      (Nr ≤ i ∧ i < Nr + (w + 1))) (euLoopG Nr w Ib m p)
  | _, 0, _ => fun g hg => by simp [euLoopG] at hg
  | Ib, m + 1, p => by
    have e : (m + 1) * euSize w = m * euSize w + euSize w := by rw [Nat.add_mul, Nat.one_mul]
    rw [e]
    have hs : p ≤ eS w p ∧ eS w p + 4 * (w + 1) + 1 ≤ p + euSize w := by
      unfold eS eM eD euSize; omega
    exact touch_append (touch_mono (fun i h => by omega) (euStepG_touch _ _ _ _ _ _ _ _))
      (touch_mono (fun i h => by
        rcases h with h | h | h
        · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inr (Or.inr h)) (euLoopG_touch Nr w _ m _))

theorem euLoopG_valid (Nr w : Nat) : ∀ (Ib m p : Nat),
    Out Ib (4 * (w + 1) + 1) p (m * euSize w) → Out Nr (w + 1) p (m * euSize w) →
    Valid (euLoopG Nr w Ib m p)
  | _, 0, _, _, _ => fun g hg => by simp [euLoopG] at hg
  | Ib, m + 1, p, hI, hN => by
    have e : (m + 1) * euSize w = m * euSize w + euSize w := by rw [Nat.add_mul, Nat.one_mul]
    rw [e] at hI hN
    unfold Out at hI hN
    have hs : p ≤ eS w p ∧ eS w p + 4 * (w + 1) + 1 ≤ p + euSize w := by
      unfold eS eM eD euSize; omega
    refine valid_append (euStepG_valid _ _ _ _ _ _ _ _ ?_)
      (euLoopG_valid Nr w _ m _ (by unfold Out; omega) (by unfold Out; omega))
    refine ⟨by unfold Out; omega, by unfold Out; omega, by unfold Out; omega,
      by unfold Out; omega, by omega, by unfold Out; omega⟩

/-- Bound the five state registers after one Euclid step. -/
theorem euStep_bounds (N w : Nat) (s : ES) (hN : 0 < N)
    (hr0 : s.r0 ≤ 2 ^ w) (hr1 : s.r1 ≤ 2 ^ w) (hu0 : s.u0 < N) (hu1 : s.u1 < N) :
    (euStep N s).r0 ≤ 2 ^ w ∧ (euStep N s).r1 ≤ 2 ^ w ∧
    (euStep N s).u0 < N ∧ (euStep N s).u1 < N := by
  unfold euStep
  by_cases h0 : s.r1 = 0
  · rw [ite_t h0]; exact ⟨hr0, hr1, hu0, hu1⟩
  · rw [ite_f h0]
    refine ⟨hr1, Nat.le_trans (Nat.le_of_lt (Nat.mod_lt _ (by omega))) hr1, hu1,
      Nat.mod_lt _ hN⟩

set_option maxHeartbeats 4000000 in
/-- **Extended-Euclid loop (proved).**  Starting from a state block at `Ib` whose five
    registers hold `s`, after `m` steps the block at `euBase` holds `euIter N m s`. -/
theorem euLoop_spec (Nr w : Nat) : ∀ (Ib m p : Nat) (σ : Asg),
    Out Ib (4 * (w + 1) + 1) p (m * euSize w) → Out Nr (w + 1) p (m * euSize w) →
    (∀ i, p ≤ i → i < p + m * euSize w → σ i = false) →
    val σ Nr (w + 1) ≤ 2 ^ w →
    (stOf σ Ib w).r0 ≤ 2 ^ w → (stOf σ Ib w).r1 ≤ 2 ^ w →
    (stOf σ Ib w).u0 < val σ Nr (w + 1) → (stOf σ Ib w).u1 < val σ Nr (w + 1) →
    (∀ i, ¬ (p ≤ i ∧ i < p + m * euSize w) → run (euLoopG Nr w Ib m p) σ i = σ i) ∧
    stOf (run (euLoopG Nr w Ib m p) σ) (euBase w Ib m p) w =
      euIter (val σ Nr (w + 1)) m (stOf σ Ib w)
  | Ib, 0, p, σ, _, _, _, _, _, _, _, _ => by
    refine ⟨fun _ _ => by simp [euLoopG], ?_⟩
    simp [euLoopG, euBase, euIter]
  | Ib, m + 1, p, σ, hI, hN, hz, hNw, hr0, hr1, hu0, hu1 => by
    have e : (m + 1) * euSize w = m * euSize w + euSize w := by rw [Nat.add_mul, Nat.one_mul]
    rw [e] at hI hN hz ⊢
    unfold Out at hI hN
    have hs : eS w p + 4 * (w + 1) + 1 ≤ p + euSize w := by unfold eS eM eD euSize; omega
    have hL : EIn Ib (Ib + (w + 1)) (Ib + 2 * (w + 1)) (Ib + 3 * (w + 1)) (Ib + 4 * (w + 1))
        Nr w p :=
      ⟨by unfold Out; omega, by unfold Out; omega, by unfold Out; omega,
        by unfold Out; omega, by omega, by unfold Out; omega⟩
    unfold stOf at hr0 hr1 hu0 hu1
    obtain ⟨fr, vr0, vr1, vu0, vu1, vpar⟩ := euStep_spec Ib (Ib + (w + 1)) (Ib + 2 * (w + 1))
      (Ib + 3 * (w + 1)) (Ib + 4 * (w + 1)) Nr w p hL σ (fun i a b => hz i a (by omega))
      hNw hr1 hu0 hu1
    unfold euLoopG euBase
    rw [run_append]
    generalize hσ1 : run (euStepG Ib (Ib + (w + 1)) (Ib + 2 * (w + 1)) (Ib + 3 * (w + 1))
      (Ib + 4 * (w + 1)) Nr w p) σ = σ1 at fr vr0 vr1 vu0 vu1 vpar
    have vN1 : val σ1 Nr (w + 1) = val σ Nr (w + 1) :=
      val_congr (fun i a b => fr i (by omega))
    have ⟨br0, br1, bu0, bu1⟩ := euStep_bounds (val σ Nr (w + 1)) w
      ⟨val σ Ib (w + 1), val σ (Ib + (w + 1)) (w + 1), val σ (Ib + 2 * (w + 1)) (w + 1),
        val σ (Ib + 3 * (w + 1)) (w + 1), σ (Ib + 4 * (w + 1))⟩
      (by omega) hr0 hr1 hu0 hu1
    have st1 : stOf σ1 (eS w p) w =
        euStep (val σ Nr (w + 1))
          ⟨val σ Ib (w + 1), val σ (Ib + (w + 1)) (w + 1), val σ (Ib + 2 * (w + 1)) (w + 1),
            val σ (Ib + 3 * (w + 1)) (w + 1), σ (Ib + 4 * (w + 1))⟩ := by
      unfold stOf; simp only [vr0, vr1, vu0, vu1, vpar]
    obtain ⟨frL, hvL⟩ := euLoop_spec Nr w (eS w p) m (p + euSize w) σ1
      (by unfold Out; omega) (by unfold Out; omega)
      (fun i a b => by rw [fr i (by omega)]; exact hz i (by omega) (by omega))
      (by rw [vN1]; exact hNw)
      (by rw [st1]; exact br0) (by rw [st1]; exact br1)
      (by rw [st1, vN1]; exact bu0) (by rw [st1, vN1]; exact bu1)
    refine ⟨fun i hi => by rw [frL i (by omega), fr i (by omega)], ?_⟩
    rw [hvL, st1, vN1]
    rfl

/-! ### Inverse readout: `par ? N − u₀ : u₀` -/

/-- `invOutG` at region `p`: geq(N, u₀) → `N − u₀` in the difference slot; then select on
    the parity wire into `Tb`.  Size = `geqSize (w+1) + (w+1)`. -/
def invOutG (Nr Ub Pw Tb w p : Nat) : List AG :=
  geqG Nr Ub (w + 1) p ++
    selG Pw (p + 2 * (w + 1) + 1) Ub Tb (w + 1)

def invOutSize (w : Nat) : Nat := geqSize (w + 1) + (w + 1)

theorem invOutG_writes (Nr Ub Pw Tb w p : Nat) :
    WritesIn (fun i => (p ≤ i ∧ i < p + geqSize (w + 1)) ∨ i = Pw ∨
      (Tb ≤ i ∧ i < Tb + (w + 1))) (invOutG Nr Ub Pw Tb w p) := by
  unfold invOutG
  exact writes_append (writes_mono (fun i h => by omega) (geqG_writes _ _ _ _))
    (writes_mono (fun i h => by omega) (selG_writes _ _ _ _ _))

theorem invOutG_touch (Nr Ub Pw Tb w p : Nat) :
    Touch (fun i => (p ≤ i ∧ i < p + geqSize (w + 1)) ∨ (Nr ≤ i ∧ i < Nr + (w + 1)) ∨
      (Ub ≤ i ∧ i < Ub + (w + 1)) ∨ i = Pw ∨ (Tb ≤ i ∧ i < Tb + (w + 1)))
      (invOutG Nr Ub Pw Tb w p) := by
  unfold invOutG
  refine touch_append (touch_mono (fun i h => by omega) (geqG_touch _ _ _ _))
    (touch_mono (fun i h => by
      rcases h with h | h | h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · -- diff source sits in geq region
        left; unfold geqSize at *; omega
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))) (selG_touch _ _ _ _ _))

theorem invOutG_valid (Nr Ub Pw Tb w p : Nat)
    (hN : Out Nr (w + 1) p (geqSize (w + 1))) (hU : Out Ub (w + 1) p (geqSize (w + 1)))
    (_hP : Pw < p ∨ p + geqSize (w + 1) ≤ Pw)
    (hT : Out Tb (w + 1) p (geqSize (w + 1)))
    (hTU : Tb + (w + 1) ≤ Ub ∨ Ub + (w + 1) ≤ Tb)
    (hTP : Pw < Tb ∨ Tb + (w + 1) ≤ Pw) :
    Valid (invOutG Nr Ub Pw Tb w p) := by
  unfold invOutG
  -- diff slot sits inside the geq region, so Out Tb implies Tb avoids the diff
  have hDiffT : p + 2 * (w + 1) + 1 + (w + 1) ≤ Tb ∨ Tb + (w + 1) ≤ p + 2 * (w + 1) + 1 := by
    unfold Out geqSize at hT; omega
  refine valid_append (geqG_valid _ _ _ _ hN hU)
    (selG_valid _ _ _ _ _ hDiffT (Or.symm hTU) hTP)

/-- **Inverse readout (proved).**  Given `u₀ ≤ N` and a zeroed target, writes
    `par ? N − u₀ : u₀` into `Tb`.  The geq region is dirtied (use Bennett to clean). -/
theorem invOut_spec (Nr Ub Pw Tb w p : Nat) (σ : Asg)
    (hN : Out Nr (w + 1) p (geqSize (w + 1))) (hU : Out Ub (w + 1) p (geqSize (w + 1)))
    (_hP : Pw < p ∨ p + geqSize (w + 1) ≤ Pw)
    (hT : Out Tb (w + 1) p (geqSize (w + 1)))
    (hTU : Tb + (w + 1) ≤ Ub ∨ Ub + (w + 1) ≤ Tb)
    (hTP : Pw < Tb ∨ Tb + (w + 1) ≤ Pw)
    (hPU : Pw < Ub ∨ Ub + (w + 1) ≤ Pw)
    (hz : ∀ i, p ≤ i → i < p + geqSize (w + 1) → σ i = false)
    (hTz : ∀ i, Tb ≤ i → i < Tb + (w + 1) → σ i = false)
    (hu : val σ Ub (w + 1) ≤ val σ Nr (w + 1)) :
    val (run (invOutG Nr Ub Pw Tb w p) σ) Tb (w + 1) =
      if σ Pw then val σ Nr (w + 1) - val σ Ub (w + 1) else val σ Ub (w + 1) := by
  have hDiffT : p + 2 * (w + 1) + 1 + (w + 1) ≤ Tb ∨ Tb + (w + 1) ≤ p + 2 * (w + 1) + 1 := by
    unfold Out geqSize at hT; omega
  unfold invOutG
  rw [run_append]
  obtain ⟨fr, _, hdiffv⟩ := geq_spec Nr Ub (w + 1) p σ hN hU hz
  have hPv : run (geqG Nr Ub (w + 1) p) σ Pw = σ Pw := fr _ (by omega)
  have hUv : val (run (geqG Nr Ub (w + 1) p) σ) Ub (w + 1) = val σ Ub (w + 1) :=
    val_congr (fun i a b => by unfold Out at hU; exact fr i (by omega))
  have hNv : val (run (geqG Nr Ub (w + 1) p) σ) Nr (w + 1) = val σ Nr (w + 1) :=
    val_congr (fun i a b => by unfold Out at hN; exact fr i (by omega))
  have hTz' : ∀ i, Tb ≤ i → i < Tb + (w + 1) → run (geqG Nr Ub (w + 1) p) σ i = false :=
    fun i a b => by
      have : ¬ (p ≤ i ∧ i < p + geqSize (w + 1)) := by unfold Out at hT; omega
      rw [fr i this]; exact hTz i a b
  have hv := selG_val Pw (p + 2 * (w + 1) + 1) Ub Tb (w + 1)
    hDiffT (Or.symm hTU) hTP hPU (run (geqG Nr Ub (w + 1) p) σ) hTz'
  rw [hPv, hUv] at hv
  rw [hv]
  cases hp : σ Pw
  · rw [ite_f (by simp), ite_f (by simp)]
  · rw [ite_t rfl, ite_t rfl, hdiffv hu]

/-! ### Gate counts -/

theorem length_geqG (A B n p : Nat) : (geqG A B n p).length = 8 * n + 1 := by
  simp only [geqG, List.length_append, List.length_cons, List.length_nil,
    length_copyG, length_notG, length_addG]
  omega

theorem length_selG (z u t r n : Nat) : (selG z u t r n).length = 2 * n + 2 := by
  simp only [selG, List.length_append, List.length_cons, List.length_nil, length_ccopyG]
  omega

/-- Exact gate count of one `euStepG` (independent of register positions). -/
def euStepLen (w : Nat) : Nat :=
  1 + (8 * (w + 1) + 1) + (w + 1) * (11 * w + 15) + (w + 1) * (33 * (w + 1) + 6) +
    4 * (2 * (w + 1) + 2) + 2

theorem length_euStepG (R0b R1b U0b U1b Pw Nr w p : Nat) :
    (euStepG R0b R1b U0b U1b Pw Nr w p).length = euStepLen w := by
  unfold euStepLen
  simp only [euStepG, List.length_append, List.length_cons, List.length_nil,
    length_geqG, length_divLoopG, length_mulLoopG, length_selG, divG]
  omega

theorem length_euLoopG (Nr w : Nat) : ∀ (Ib m p : Nat),
    (euLoopG Nr w Ib m p).length = m * euStepLen w
  | _, 0, _ => by simp [euLoopG]
  | Ib, m + 1, p => by
    simp only [euLoopG, List.length_append, length_euStepG, length_euLoopG Nr w _ m]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem length_invOutG (Nr Ub Pw Tb w p : Nat) :
    (invOutG Nr Ub Pw Tb w p).length = (8 * (w + 1) + 1) + (2 * (w + 1) + 2) := by
  simp only [invOutG, List.length_append, length_geqG, length_selG]

end Arith
end Stage4
end PvsBQP
