import Stage4InCircuit

/-!
# Stage 4 in-circuit ctrl: closing `CtrlUInCircSpecOpen`

Four-part AG stitch (Heywood decomposition):
1. Wire-geometry / offset lemmas
2. `setupInCirc` frame (matches `loadAll` footprint on `(N,C,C⁻¹)`)
3. `core_spec` over spectators (core preserves non-data wires)
4. Bennett uncompute via `run_reverse`

Loads residue `a % N` (fits in `w` bits when `N ≤ 2^w`); only instance bits, no classical
`C`/`C⁻¹`.  Does NOT claim P=BQP.  `CtrlUInCircuitUnboundedOpen` stays deferred.
-/

namespace PvsBQP
namespace Stage4
namespace Arith

open Kitaev

/-! ## Part 1: wire geometry -/

theorem icO_coreWork (w : Nat) : icO w + coreWork w (w + 1) = kW w + 1 := by
  unfold icO kW; omega

theorem icAb_eq_kW (w : Nat) : icAb w = kW w + 1 := rfl

theorem icNr_before_o (w : Nat) : icNr w + (w + 1) ≤ icO w := by
  unfold icNr icO; omega

theorem icCr_before_o (w : Nat) : icCr w + (w + 1) ≤ icO w := by
  unfold icCr icO; omega

theorem icIr_before_o (w : Nat) : icIr w + (w + 1) ≤ icO w := by
  unfold icIr icO; omega

theorem icAb_after_core (w : Nat) : icO w + coreWork w (w + 1) = icAb w := by
  rw [icO_coreWork, icAb_eq_kW]

theorem icPow_after_Ab (w : Nat) : icAb w + w = icPow w := by
  unfold icAb icPow; omega

theorem icInv_after_pow (w : Nat) :
    icPow w + powSize w (jBudget w) = icInv w := by
  unfold icPow icInv; omega

theorem icData_after_inv (w : Nat) :
    icInv w + invSize w = icData w := by
  unfold icInv icData kIC; omega

theorem powSize_mono (w j j' : Nat) (h : j ≤ j') :
    powSize w j ≤ powSize w j' := by
  unfold powSize
  have := Nat.mul_le_mul_right (mulOutSize (w + 1) w) h
  omega

theorem ic_core_layout (w : Nat) :
    CoreLayout 0 (icNr w) (icCr w) (icIr w) (icData w) (icO w) w (w + 1) := by
  unfold CoreLayout Out icNr icCr icIr icData icO kIC kW
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem icData_past_scratch (w : Nat) :
    icAb w + w ≤ icData w ∧
    icPow w + powSize w (jBudget w) ≤ icData w ∧
    icInv w + invSize w ≤ icData w := by
  have h1 := icPow_after_Ab w
  have h2 := icInv_after_pow w
  have h3 := icData_after_inv w
  omega

theorem a_mod_N_lt (N a w : Nat) (hNw : N ≤ 2 ^ w) (hN : 1 ≤ N) :
    a % N < 2 ^ w :=
  Nat.lt_of_lt_of_le (Nat.mod_lt a (by omega)) hNw

theorem a_mod_pow_eq (N a j : Nat) :
    (a % N) ^ (2 ^ j) % N = a ^ (2 ^ j) % N :=
  (Nat.pow_mod a (2 ^ j) N).symm

theorem gcd_N_a_mod (N a : Nat) (hg : Nat.gcd N a = 1) :
    Nat.gcd N (a % N) = 1 := by
  have h : Nat.gcd N a = Nat.gcd (a % N) N := Nat.gcd_rec N a
  rw [h, Nat.gcd_comm] at hg
  exact hg

/-! ## Part 1b: `invClean_spec` -/

set_option maxHeartbeats 4000000 in
theorem invClean_spec (Ab Nr Tb w p : Nat) (σ : Asg)
    (hA : Out Ab (w + 1) p (invSize w)) (hN : Out Nr (w + 1) p (invSize w))
    (hT : Out Tb (w + 1) p (invSize w))
    (hAN : Ab + (w + 1) ≤ Nr ∨ Nr + (w + 1) ≤ Ab)
    (hTA : Tb + (w + 1) ≤ Ab ∨ Ab + (w + 1) ≤ Tb)
    (_hTN : Tb + (w + 1) ≤ Nr ∨ Nr + (w + 1) ≤ Tb)
    (hz : ∀ i, p ≤ i → i < p + invSize w → σ i = false)
    (hTz : ∀ i, Tb ≤ i → i < Tb + (w + 1) → σ i = false)
    (hN2 : 2 ≤ val σ Nr (w + 1)) (hNw : val σ Nr (w + 1) ≤ 2 ^ w)
    (ha : val σ Ab (w + 1) < val σ Nr (w + 1))
    (hg : Nat.gcd (val σ Nr (w + 1)) (val σ Ab (w + 1)) = 1) :
    (∀ i, ¬ (Tb ≤ i ∧ i < Tb + (w + 1)) → run (invCleanG Ab Nr Tb w p) σ i = σ i) ∧
    val (run (invCleanG Ab Nr Tb w p) σ) Tb (w + 1) =
      euOut (val σ Nr (w + 1))
        (euIter (val σ Nr (w + 1)) (invSteps w)
          (euStart (val σ Nr (w + 1)) (val σ Ab (w + 1)))) := by
  have hl := invRes_loc w p
  have b := blk_spec (invRes w p) Tb (w + 1) (invA_touch Ab Nr w p)
    (invA_valid Ab Nr w p hA hN hAN)
    (fun i a b => by
      unfold Out at hT; omega) (fun i a b => by omega) σ
  obtain ⟨_, hv⟩ := invA_spec Ab Nr w p σ hA hN hAN hz hN2 hNw ha hg
  refine ⟨fun i hi => by unfold invCleanG; rw [b, ite_f hi], ?_⟩
  have hinv := eu_inverse (val σ Nr (w + 1)) (val σ Ab (w + 1)) w hN2 hNw ha hg
  have einst : invSteps w = 2 * (w + 1) := rfl
  have hlt : val (run (invA Ab Nr w p) σ) (invRes w p) (w + 1) < 2 ^ (w + 1) := by
    rw [hv, einst]
    have : 2 ^ w < 2 ^ (w + 1) := by rw [Nat.pow_succ]; have := Nat.two_pow_pos w; omega
    have := hinv.1
    omega
  -- Goal: val (run invClean) Tb = euOut ...; rewrite via hv
  unfold invCleanG
  rw [← hv]
  apply val_of_bits; intro i hi
  rw [b, ite_t (by omega), hTz _ (by omega) (by omega), Nat.add_sub_cancel_left]
  simp

end Arith
end Stage4
end PvsBQP
