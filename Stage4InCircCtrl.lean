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


/-! ## Part 2: `setupIC` -/

def powCleanG (Ab Nr Tb w j p : Nat) : List AG :=
  powA Ab Nr w j p ++ copyG (powRes w j p) Tb w ++ (powA Ab Nr w j p).reverse

theorem powRes_in_region (w j p : Nat) :
    p ≤ powRes w j p ∧ powRes w j p + w ≤ p + powSize w j := by
  have hm := mulOutRes_loc (w + 1) w (p + (w + 1))
  unfold powRes powSize
  rcases sqRes_loc w (mulOutRes (w + 1) w (p + (w + 1))) j
      (p + (w + 1) + mulOutSize (w + 1) w) with h | h
  · rw [h]; omega
  · omega

theorem powCleanG_touch (Ab Nr Tb w j p : Nat) :
    Touch (fun i => (p ≤ i ∧ i < p + powSize w j) ∨ (Ab ≤ i ∧ i < Ab + w) ∨
      (Nr ≤ i ∧ i < Nr + (w + 1)) ∨ (Tb ≤ i ∧ i < Tb + w))
      (powCleanG Ab Nr Tb w j p) := by
  unfold powCleanG
  have hpr := powRes_in_region w j p
  refine touch_append (touch_append ?_ ?_) ?_
  · exact touch_mono (fun i h => by
      rcases h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))) (powA_touch Ab Nr w j p)
  · exact touch_mono (fun i h => by
      rcases h with hs | hd
      · exact Or.inl ⟨Nat.le_trans hpr.1 hs.1, Nat.lt_of_lt_of_le hs.2 hpr.2⟩
      · exact Or.inr (Or.inr (Or.inr hd))) (copyG_touch (powRes w j p) Tb w)
  · exact touch_mono (fun i h => by
      rcases h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))) (touch_reverse (powA_touch Ab Nr w j p))

theorem powCleanG_valid (Ab Nr Tb w j p : Nat)
    (hA : Out Ab w p (powSize w j)) (hN : Out Nr (w + 1) p (powSize w j))
    (hT : Out Tb w p (powSize w j)) :
    Valid (powCleanG Ab Nr Tb w j p) := by
  unfold powCleanG
  have hpr := powRes_in_region w j p
  refine valid_append (valid_append (powA_valid Ab Nr w j p hA hN) ?copy) ?rev
  case copy =>
    exact copyG_valid (powRes w j p) Tb w (by
      unfold Out at hT
      rcases hT with hTb | hTb
      · exact Or.inr (Nat.le_trans hTb hpr.1)
      · exact Or.inl (Nat.le_trans hpr.2 hTb))
  case rev =>
    intro g hg
    exact powA_valid Ab Nr w j p hA hN g (List.mem_reverse.mp hg)


def setupIC (N a j w : Nat) : List AG :=
  loadG (icNr w) N (w + 1) ++
  loadG (icAb w) (a % N) w ++
  powCleanG (icAb w) (icNr w) (icCr w) w j (icPow w) ++
  invCleanG (icCr w) (icNr w) (icIr w) w (icInv w)

def mulLIC (N a j w : Nat) : List AG :=
  setupIC N a j w ++
    coreG 0 (icNr w) (icCr w) (icIr w) (icData w) (icO w) w (w + 1) ++
    (setupIC N a j w).reverse

def ctrlUIC (N a j w : Nat) : List (QGate (w + kIC w + 1)) :=
  compile (w + kIC w + 1) (mulLIC N a j w)

theorem ic_pow_Out (w j : Nat) (hj : j ≤ jBudget w) :
    Out (icAb w) w (icPow w) (powSize w j) ∧
    Out (icNr w) (w + 1) (icPow w) (powSize w j) ∧
    Out (icCr w) w (icPow w) (powSize w j) ∧
    (icCr w + w ≤ icAb w ∨ icAb w + w ≤ icCr w) ∧
    (icCr w + w ≤ icNr w ∨ icNr w + (w + 1) ≤ icCr w) := by
  have hps := powSize_mono w j (jBudget w) hj
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold Out; left; exact Nat.le_of_eq (icPow_after_Ab w)
  · unfold Out icNr icPow kW; left; omega
  · unfold Out icCr icPow kW; left; omega
  · left; unfold icCr icAb kW; omega
  · right; unfold icCr icNr; omega

theorem ic_inv_Out (w : Nat) :
    Out (icCr w) (w + 1) (icInv w) (invSize w) ∧
    Out (icNr w) (w + 1) (icInv w) (invSize w) ∧
    Out (icIr w) (w + 1) (icInv w) (invSize w) ∧
    (icCr w + (w + 1) ≤ icNr w ∨ icNr w + (w + 1) ≤ icCr w) ∧
    (icIr w + (w + 1) ≤ icCr w ∨ icCr w + (w + 1) ≤ icIr w) ∧
    (icIr w + (w + 1) ≤ icNr w ∨ icNr w + (w + 1) ≤ icIr w) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Out icCr icInv kW; left; omega
  · unfold Out icNr icInv kW; left; omega
  · unfold Out icIr icInv kW; left; omega
  · right; unfold icCr icNr; omega
  · right; unfold icIr icCr; omega
  · right; unfold icIr icNr; omega

theorem setupIC_valid (N a j w : Nat) (hj : j ≤ jBudget w) :
    Valid (setupIC N a j w) := by
  unfold setupIC
  have houtP := ic_pow_Out w j hj
  have houtI := ic_inv_Out w
  refine valid_append (valid_append (valid_append
    (loadG_valid _ _ _) (loadG_valid _ _ _))
    (powCleanG_valid _ _ _ _ _ _ houtP.1 houtP.2.1 houtP.2.2.1))
    (by
      -- invCleanG valid via invA_valid pieces
      unfold invCleanG
      have hpr := invRes_loc w (icInv w)
      refine valid_append (valid_append
        (invA_valid _ _ _ _ houtI.1 houtI.2.1 houtI.2.2.2.1)
        (copyG_valid _ _ _ (by
          -- invRes in inv region; Ir outside
          unfold Out at houtI
          have hT := houtI.2.2.1
          -- hT : Out Ir
          rcases (show Out (icIr w) (w + 1) (icInv w) (invSize w) from houtI.2.2.1) with h | h
          · exact Or.inr (Nat.le_trans h hpr.1)
          · exact Or.inl (Nat.le_trans hpr.2 h))))
        (fun g hg => invA_valid _ _ _ _ houtI.1 houtI.2.1 houtI.2.2.2.1 g
          (List.mem_reverse.mp hg)))



/-! ## Residuals (Parts 2-frame / 3 / 4) -/

/-- **Open (precise):** setup frame on `inp` — see docstring in module header.
    Blocker: layout/`omega` discharge for load→powClean→invClean chain on concrete
    `ic*` offsets (valid/touch/geometry lemmas above are proved). Unused. -/
def SetupICFrameOpen : Prop :=
  ∀ N a j w (c : Bool) (v : Nat),
    2 ≤ N → N ≤ 2 ^ w → Nat.Coprime a N → j ≤ jBudget w → v < N →
      let σ := run (setupIC N a j w) (envOf (inp w (kIC w) c v))
      val σ (icNr w) (w + 1) = N ∧
      val σ (icCr w) (w + 1) = a ^ (2 ^ j) % N ∧
      val σ (icCr w) (w + 1) * val σ (icIr w) (w + 1) % N = 1 ∧
      σ 0 = c ∧
      val σ (icData w) w = v ∧
      (∀ i, icO w ≤ i → i < icO w + coreWork w (w + 1) → σ i = false)

/-- **Open:** `ModMulCleanSpec` for `ctrlUIC` (`j ≤ jBudget w`).
    Blocker: `SetupICFrameOpen`, then `core_spec` + `run_reverse`. Unused. -/
def CtrlUICSpecOpen : Prop :=
  ∀ N a j w, 2 ≤ N → N ≤ 2 ^ w → Nat.Coprime a N → j ≤ jBudget w →
    ModMulCleanSpec N a w (kIC w) j (ctrlUIC N a j w)

end Arith
end Stage4
end PvsBQP
