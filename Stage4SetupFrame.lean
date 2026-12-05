import Stage4InCircCtrl
import Stage3Clean

/-!
# Stage 4: `setupIC_frame` via Heywood 3-part tactical split

1. Abstract framing lemmas (no `ic*` unfolds)
2. Flat `ic*` ordering table (tiny pairwise inequalities)
3. Chain `s₀ → s₁ → s₂ → s₃` (load → powCleanG → invClean)

Closes `SetupICFrameOpen`. Does NOT claim P=BQP.
-/

namespace PvsBQP
namespace Stage4
namespace Arith

open Kitaev
open Stage4

/-! ### Part 1: abstract framing (NO ic*) -/

theorem loadG_val_zero (b V n : Nat) (σ : Asg) (hV : V < 2 ^ n)
    (hz : ∀ t, t < n → σ (b + t) = false) :
    val (run (loadG b V n) σ) b n = V := by
  rw [val_natBit n b V _ (fun t ht => by
    rw [loadG_spec, hz t ht]; unfold lpat; rw [decide_eq_true (by omega)]; simp)]
  exact Nat.mod_eq_of_lt hV

theorem envOf_inp_anc (w k : Nat) (c : Bool) (v i : Nat) (h0 : i ≠ 0) (hle : i ≤ k) :
    envOf (inp w k c v) i = false := by
  rw [envOf_inp, ite_f h0, ite_t hle]

theorem slice_not_in_right {b1 l1 b2 l2 i : Nat}
    (hord : b1 + l1 ≤ b2) (_hi1 : b1 ≤ i) (hi2 : i < b1 + l1) :
    ¬ (b2 ≤ i ∧ i < b2 + l2) := by
  intro ⟨h1, _⟩
  exact Nat.lt_irrefl i (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hi2 hord) h1)

theorem slice_not_in_left {b1 l1 b2 l2 i : Nat}
    (hord : b1 + l1 ≤ b2) (hi1 : b2 ≤ i) (_hi2 : i < b2 + l2) :
    ¬ (b1 ≤ i ∧ i < b1 + l1) := by
  intro ⟨_, h2⟩
  exact Nat.not_lt_of_ge (Nat.le_trans hord hi1) h2

theorem in_slice_le_end {b l k i : Nat}
    (hend : b + l ≤ k) (_hi1 : b ≤ i) (hi2 : i < b + l) : i ≤ k :=
  Nat.le_trans (Nat.le_of_lt hi2) hend

theorem in_slice_le_pred {b l k i : Nat}
    (hend : b + l = k + 1) (_hi1 : b ≤ i) (hi2 : i < b + l) : i ≤ k := by
  have : i < k + 1 := by rw [← hend]; exact hi2
  exact Nat.le_of_lt_succ this

theorem powCleanG_spec (Ab Nr Tb w j p : Nat) (σ : Asg)
    (hA : Out Ab w p (powSize w j)) (hN : Out Nr (w + 1) p (powSize w j))
    (hT : Out Tb w p (powSize w j))
    (hTA : Tb + w ≤ Ab ∨ Ab + w ≤ Tb) (hTN : Tb + w ≤ Nr ∨ Nr + (w + 1) ≤ Tb)
    (hz : ∀ i, p ≤ i → i < p + powSize w j → σ i = false)
    (hTz : ∀ i, Tb ≤ i → i < Tb + w → σ i = false)
    (hN2 : 2 ≤ val σ Nr (w + 1)) (hNw : val σ Nr (w + 1) ≤ 2 ^ w) :
    (∀ i, ¬ (Tb ≤ i ∧ i < Tb + w) → run (powCleanG Ab Nr Tb w j p) σ i = σ i) ∧
    val (run (powCleanG Ab Nr Tb w j p) σ) Tb w =
      val σ Ab w ^ (2 ^ j) % val σ Nr (w + 1) := by
  unfold powCleanG; exact powClean_spec Ab Nr Tb w j p σ hA hN hT hTA hTN hz hTz hN2 hNw

theorem val_extend_false (σ : Asg) (b w : Nat) (h : σ (b + w) = false) :
    val σ b (w + 1) = val σ b w := by
  rw [val_top, h]; simp

/-! ### Part 2: ordering -/

theorem powSize_pos (w j : Nat) : 1 ≤ powSize w j := by unfold powSize; omega
theorem invSize_pos (w : Nat) : 1 ≤ invSize w := by unfold invSize geqSize; omega
theorem ic_Nr_end_le_Ab (w : Nat) : icNr w + (w + 1) ≤ icAb w := by unfold icNr icAb kW; omega
theorem ic_Cr_end_le_Ab (w : Nat) : icCr w + (w + 1) ≤ icAb w := by unfold icCr icAb kW; omega
theorem ic_Ir_end_le_Ab (w : Nat) : icIr w + (w + 1) ≤ icAb w := by unfold icIr icAb kW; omega
theorem ic_O_end_le_Ab (w : Nat) : icO w + coreWork w (w + 1) ≤ icAb w :=
  Nat.le_of_eq (icAb_after_core w)
theorem ic_Nr_end_le_Cr (w : Nat) : icNr w + (w + 1) ≤ icCr w := by unfold icNr icCr; omega
theorem ic_Ab_end_eq_Pow (w : Nat) : icAb w + w = icPow w := icPow_after_Ab w
theorem ic_Pow_end_eq_Inv (w : Nat) : icPow w + powSize w (jBudget w) = icInv w := icInv_after_pow w
theorem ic_Inv_end_eq_Data (w : Nat) : icInv w + invSize w = icData w := icData_after_inv w
theorem ic_Ab_end_le_Pow (w : Nat) : icAb w + w ≤ icPow w := Nat.le_of_eq (ic_Ab_end_eq_Pow w)
theorem ic_Ab_end_le_Inv (w : Nat) : icAb w + w ≤ icInv w := by
  have e1 := ic_Ab_end_eq_Pow w; have e2 := ic_Pow_end_eq_Inv w
  have := Nat.zero_le (powSize w (jBudget w)); omega
theorem ic_Ab_end_le_Data (w : Nat) : icAb w + w ≤ icData w := by
  have e1 := ic_Ab_end_eq_Pow w; have e2 := ic_Pow_end_eq_Inv w
  have e3 := ic_Inv_end_eq_Data w; omega
theorem ic_Nr_end_le_kIC (w : Nat) : icNr w + (w + 1) ≤ kIC w := by
  have := powSize_pos w (jBudget w); unfold icNr kIC kW; omega
theorem ic_Cr_end_le_kIC (w : Nat) : icCr w + (w + 1) ≤ kIC w := by
  have := powSize_pos w (jBudget w); unfold icCr kIC kW; omega
theorem ic_Ir_end_le_kIC (w : Nat) : icIr w + (w + 1) ≤ kIC w := by
  have := powSize_pos w (jBudget w); unfold icIr kIC kW; omega
theorem ic_O_end_le_kIC (w : Nat) : icO w + coreWork w (w + 1) ≤ kIC w := by
  have := powSize_pos w (jBudget w); rw [icO_coreWork]; unfold kIC; omega
theorem ic_Ab_end_le_kIC (w : Nat) : icAb w + w ≤ kIC w := by
  have := powSize_pos w (jBudget w); have := invSize_pos w; unfold icAb kIC; omega
theorem ic_Pow_end_le_kIC (w : Nat) :
    icPow w + powSize w (jBudget w) ≤ kIC w := by
  have e : icPow w + powSize w (jBudget w) + invSize w = kIC w + 1 := by
    rw [ic_Pow_end_eq_Inv, ic_Inv_end_eq_Data]; rfl
  have := invSize_pos w; omega
theorem ic_Inv_end_eq_kIC_succ (w : Nat) : icInv w + invSize w = kIC w + 1 := by
  rw [ic_Inv_end_eq_Data]; rfl
theorem ic_Nr_end_le_Ir (w : Nat) : icNr w + (w + 1) ≤ icIr w := by unfold icNr icIr; omega
theorem ic_Nr_end_le_Pow (w : Nat) : icNr w + (w + 1) ≤ icPow w := by unfold icNr icPow kW; omega
theorem ic_Nr_end_le_Inv (w : Nat) : icNr w + (w + 1) ≤ icInv w := by unfold icNr icInv kW; omega
theorem ic_Nr_end_le_Data (w : Nat) : icNr w + (w + 1) ≤ icData w := by
  unfold icNr icData kIC kW; omega
theorem ic_Cr_w_end_le_Ab (w : Nat) : icCr w + w ≤ icAb w := by unfold icCr icAb kW; omega
theorem ic_Pow_end_le_Inv (w j : Nat) (hj : j ≤ jBudget w) :
    icPow w + powSize w j ≤ icInv w := by
  have h := powSize_mono w j (jBudget w) hj; have e := ic_Pow_end_eq_Inv w; omega
theorem ic_Cr_end_le_Ir (w : Nat) : icCr w + (w + 1) ≤ icIr w := by unfold icCr icIr; omega

/-! ### Part 3a: load -/

theorem setup_load_phase (N a w : Nat) (c : Bool) (v : Nat)
    (hN2 : 2 ≤ N) (hNw : N ≤ 2 ^ w) (hv : v < 2 ^ w) :
    let σ0 := envOf (inp w (kIC w) c v)
    let σL := run (loadG (icNr w) N (w + 1) ++ loadG (icAb w) (a % N) w) σ0
    val σL (icNr w) (w + 1) = N ∧
    val σL (icAb w) w = a % N ∧
    σL 0 = c ∧
    val σL (icData w) w = v ∧
    (∀ i, icCr w ≤ i → i < icCr w + (w + 1) → σL i = false) ∧
    (∀ i, icIr w ≤ i → i < icIr w + (w + 1) → σL i = false) ∧
    (∀ i, icO w ≤ i → i < icO w + coreWork w (w + 1) → σL i = false) ∧
    (∀ i, icPow w ≤ i → i < icPow w + powSize w (jBudget w) → σL i = false) ∧
    (∀ i, icInv w ≤ i → i < icInv w + invSize w → σL i = false) ∧
    (∀ i, icCr w ≤ i → i < icCr w + w → σL i = false) := by
  intro σ0 σL
  have hNlt : N < 2 ^ (w + 1) :=
    Nat.lt_of_le_of_lt hNw (by rw [Nat.pow_succ]; have := Nat.two_pow_pos w; omega)
  have haLt := a_mod_N_lt N a w hNw (by omega)
  have wN := writes_of_touch (loadG_touch (icNr w) N (w + 1))
  have wA := writes_of_touch (loadG_touch (icAb w) (a % N) w)
  have dAbNr := ic_Nr_end_le_Ab w
  have HAbCr := ic_Cr_end_le_Ab w
  have HAbIr := ic_Ir_end_le_Ab w
  have HAbO := ic_O_end_le_Ab w
  have HNrCr := ic_Nr_end_le_Cr w
  have vN0 : val (run (loadG (icNr w) N (w + 1)) σ0) (icNr w) (w + 1) = N :=
    loadG_val_zero _ _ _ _ hNlt (fun t ht => by
      have hne : icNr w + t ≠ 0 := by unfold icNr; omega
      have hle : icNr w + t ≤ kIC w :=
        in_slice_le_end (ic_Nr_end_le_kIC w) (Nat.le_add_right _ _) (Nat.add_lt_add_left ht _)
      exact envOf_inp_anc w (kIC w) c v _ hne hle)
  have frN : ∀ i, ¬ (icNr w ≤ i ∧ i < icNr w + (w + 1)) →
      run (loadG (icNr w) N (w + 1)) σ0 i = σ0 i :=
    fun i hi => run_frame wN σ0 hi
  have σLeq : σL = run (loadG (icAb w) (a % N) w) (run (loadG (icNr w) N (w + 1)) σ0) := by
    change run (_ ++ _) _ = _; rw [run_append]
  rw [σLeq]
  refine ⟨?vN, ?vA, ?hc, ?hv, ?zCr, ?zIr, ?zO, ?zPow, ?zInv, ?zCrW⟩
  case vN =>
    have : val (run (loadG (icAb w) (a % N) w) (run (loadG (icNr w) N (w + 1)) σ0))
        (icNr w) (w + 1) = val (run (loadG (icNr w) N (w + 1)) σ0) (icNr w) (w + 1) :=
      val_congr (fun i hi1 hi2 => run_frame wA _ (slice_not_in_right (l2 := w) dAbNr hi1 hi2))
    rw [this, vN0]
  case vA =>
    exact loadG_val_zero _ _ _ _ haLt (fun t ht => by
      have hNe : ¬ (icNr w ≤ icAb w + t ∧ icAb w + t < icNr w + (w + 1)) :=
        slice_not_in_left (l2 := w) dAbNr (Nat.le_add_right _ _) (Nat.add_lt_add_left ht _)
      rw [frN _ hNe]
      have hne : icAb w + t ≠ 0 := by unfold icAb kW; omega
      have hle := in_slice_le_end (ic_Ab_end_le_kIC w) (Nat.le_add_right _ _) (Nat.add_lt_add_left ht _)
      exact envOf_inp_anc w (kIC w) c v _ hne hle)
  case hc =>
    have h0 : run (loadG (icNr w) N (w + 1)) σ0 0 = σ0 0 :=
      frN 0 (by unfold icNr; omega)
    have h1 : run (loadG (icAb w) (a % N) w) (run (loadG (icNr w) N (w + 1)) σ0) 0 =
        run (loadG (icNr w) N (w + 1)) σ0 0 :=
      run_frame wA _ (by unfold icAb kW; omega)
    rw [h1, h0]; change envOf (inp w (kIC w) c v) 0 = c; rw [envOf_inp]; rfl
  case hv =>
    have hd0 : val σ0 (icData w) w = v := by
      change val (envOf (inp w (kIC w) c v)) (kIC w + 1) w = v
      rw [val_natBit w (kIC w + 1) v _ (fun t ht => by
        rw [envOf_inp, ite_f (by omega : kIC w + 1 + t ≠ 0),
          ite_f (by omega : ¬ (kIC w + 1 + t ≤ kIC w)),
          ite_t (by omega : kIC w + 1 + t ≤ kIC w + w)]
        simp [show kIC w + 1 + t - kIC w - 1 = t by omega]), Nat.mod_eq_of_lt hv]
    have fr1 : val (run (loadG (icNr w) N (w + 1)) σ0) (icData w) w = val σ0 (icData w) w :=
      val_congr (fun i hi1 hi2 => frN i (slice_not_in_left (ic_Nr_end_le_Data w) hi1 hi2))
    have fr2 : val (run (loadG (icAb w) (a % N) w) (run (loadG (icNr w) N (w + 1)) σ0))
        (icData w) w = val (run (loadG (icNr w) N (w + 1)) σ0) (icData w) w :=
      val_congr (fun i hi1 hi2 => run_frame wA _ (slice_not_in_left (ic_Ab_end_le_Data w) hi1 hi2))
    rw [fr2, fr1, hd0]
  case zCr =>
    intro i hi1 hi2
    have h0 : σ0 i = false :=
      envOf_inp_anc w (kIC w) c v i
        (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by unfold icCr; omega) hi1))
        (in_slice_le_end (ic_Cr_end_le_kIC w) hi1 hi2)
    -- i in Cr (before Ab): not in Ab; i in Cr (after Nr): not in Nr
    rw [run_frame wA _ (slice_not_in_right (l2 := w) HAbCr hi1 hi2),
        frN i (slice_not_in_left HNrCr hi1 hi2), h0]
  case zIr =>
    intro i hi1 hi2
    have h0 : σ0 i = false :=
      envOf_inp_anc w (kIC w) c v i
        (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by unfold icIr; omega) hi1))
        (in_slice_le_end (ic_Ir_end_le_kIC w) hi1 hi2)
    rw [run_frame wA _ (slice_not_in_right (l2 := w) HAbIr hi1 hi2),
        frN i (slice_not_in_left (ic_Nr_end_le_Ir w) hi1 hi2), h0]
  case zO =>
    intro i hi1 hi2
    have hne : i ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (by unfold icO; omega) hi1)
    have h0 : σ0 i = false :=
      envOf_inp_anc w (kIC w) c v i hne
        (in_slice_le_end (ic_O_end_le_kIC w) hi1 hi2)
    rw [run_frame wA _ (slice_not_in_right (l2 := w) HAbO hi1 hi2),
        frN i (slice_not_in_left (icNr_before_o w) hi1 hi2), h0]
  case zPow =>
    intro i hi1 hi2
    have hne : i ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (by unfold icPow kW; omega) hi1)
    have h0 : σ0 i = false :=
      envOf_inp_anc w (kIC w) c v i hne
        (in_slice_le_end (ic_Pow_end_le_kIC w) hi1 hi2)
    rw [run_frame wA _ (slice_not_in_left (ic_Ab_end_le_Pow w) hi1 hi2),
        frN i (slice_not_in_left (ic_Nr_end_le_Pow w) hi1 hi2), h0]
  case zInv =>
    intro i hi1 hi2
    have hne : i ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (by unfold icInv kW; omega) hi1)
    have h0 : σ0 i = false :=
      envOf_inp_anc w (kIC w) c v i hne
        (in_slice_le_pred (ic_Inv_end_eq_kIC_succ w) hi1 hi2)
    rw [run_frame wA _ (slice_not_in_left (ic_Ab_end_le_Inv w) hi1 hi2),
        frN i (slice_not_in_left (ic_Nr_end_le_Inv w) hi1 hi2), h0]
  case zCrW =>
    intro i hi1 hi2
    have hi2' : i < icCr w + (w + 1) := Nat.lt_of_lt_of_le hi2 (Nat.le_succ _)
    have hne : i ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (by unfold icCr; omega) hi1)
    have h0 : σ0 i = false :=
      envOf_inp_anc w (kIC w) c v i hne
        (in_slice_le_end (ic_Cr_end_le_kIC w) hi1 hi2')
    rw [run_frame wA _ (slice_not_in_right (l2 := w) (ic_Cr_w_end_le_Ab w) hi1 hi2),
        frN i (slice_not_in_left HNrCr hi1 hi2'), h0]


theorem ic_Cr_end_le_Data (w : Nat) : icCr w + (w + 1) ≤ icData w := by
  unfold icCr icData kIC kW; omega
theorem ic_Cr_end_le_Inv (w : Nat) : icCr w + (w + 1) ≤ icInv w := by
  unfold icCr icInv kW; omega

/-! ### Part 3b: pow phase -/

theorem setup_pow_phase (N a j w : Nat) (c : Bool) (v : Nat)
    (hN2 : 2 ≤ N) (hNw : N ≤ 2 ^ w) (hj : j ≤ jBudget w) (_hv : v < 2 ^ w)
    (σ1 : Asg)
    (vN : val σ1 (icNr w) (w + 1) = N)
    (vA : val σ1 (icAb w) w = a % N)
    (hc : σ1 0 = c)
    (hvD : val σ1 (icData w) w = v)
    (zCr : ∀ i, icCr w ≤ i → i < icCr w + w → σ1 i = false)
    (zIr : ∀ i, icIr w ≤ i → i < icIr w + (w + 1) → σ1 i = false)
    (zO : ∀ i, icO w ≤ i → i < icO w + coreWork w (w + 1) → σ1 i = false)
    (zPow : ∀ i, icPow w ≤ i → i < icPow w + powSize w (jBudget w) → σ1 i = false)
    (zInv : ∀ i, icInv w ≤ i → i < icInv w + invSize w → σ1 i = false)
    (zCrFull : ∀ i, icCr w ≤ i → i < icCr w + (w + 1) → σ1 i = false) :
    let σ2 := run (powCleanG (icAb w) (icNr w) (icCr w) w j (icPow w)) σ1
    val σ2 (icNr w) (w + 1) = N ∧
    val σ2 (icCr w) w = a ^ (2 ^ j) % N ∧
    val σ2 (icCr w) (w + 1) = a ^ (2 ^ j) % N ∧
    σ2 0 = c ∧
    val σ2 (icData w) w = v ∧
    (∀ i, icIr w ≤ i → i < icIr w + (w + 1) → σ2 i = false) ∧
    (∀ i, icO w ≤ i → i < icO w + coreWork w (w + 1) → σ2 i = false) ∧
    (∀ i, icInv w ≤ i → i < icInv w + invSize w → σ2 i = false) ∧
    σ2 (icCr w + w) = false := by
  intro σ2
  have hout := ic_pow_Out w j hj
  have hzPowj : ∀ i, icPow w ≤ i → i < icPow w + powSize w j → σ1 i = false :=
    fun i a b => zPow i a (Nat.lt_of_lt_of_le b (by
      have := powSize_mono w j (jBudget w) hj; omega))
  obtain ⟨fr, hvC⟩ := powCleanG_spec (icAb w) (icNr w) (icCr w) w j (icPow w) σ1
    hout.1 hout.2.1 hout.2.2.1 (Or.inl (ic_Cr_w_end_le_Ab w)) hout.2.2.2.2
    hzPowj zCr (by rw [vN]; exact hN2) (by rw [vN]; exact hNw)
  -- rewrite σ2 definitionally through the let
  have σ2def : σ2 = run (powCleanG (icAb w) (icNr w) (icCr w) w j (icPow w)) σ1 := rfl
  rw [σ2def]
  have vCw : val (run (powCleanG (icAb w) (icNr w) (icCr w) w j (icPow w)) σ1) (icCr w) w =
      a ^ (2 ^ j) % N := by
    rw [hvC, vA, vN, a_mod_pow_eq]
  have hhi : run (powCleanG (icAb w) (icNr w) (icCr w) w j (icPow w)) σ1 (icCr w + w) =
      σ1 (icCr w + w) := fr _ (by omega)
  have hhi0 : σ1 (icCr w + w) = false :=
    zCrFull _ (Nat.le_add_right _ _) (by omega)
  have vCfull : val (run (powCleanG (icAb w) (icNr w) (icCr w) w j (icPow w)) σ1)
      (icCr w) (w + 1) = a ^ (2 ^ j) % N := by
    rw [val_extend_false _ _ _ (by rw [hhi, hhi0]), vCw]
  refine ⟨?vN, vCw, vCfull, ?hc, ?hv, ?zIr, ?zO, ?zInv, by rw [hhi, hhi0]⟩
  case vN =>
    have : val (run (powCleanG (icAb w) (icNr w) (icCr w) w j (icPow w)) σ1)
        (icNr w) (w + 1) = val σ1 (icNr w) (w + 1) :=
      val_congr (fun i hi1 hi2 =>
        fr i (slice_not_in_right (l2 := w) (ic_Nr_end_le_Cr w) hi1 hi2))
    rw [this, vN]
  case hc =>
    rw [fr 0 (by
      have : 0 < icCr w := by unfold icCr; omega
      intro ⟨h, _⟩; exact Nat.not_le_of_gt this h), hc]
  case hv =>
    have : val (run (powCleanG (icAb w) (icNr w) (icCr w) w j (icPow w)) σ1)
        (icData w) w = val σ1 (icData w) w :=
      val_congr (fun i hi1 hi2 =>
        fr i (slice_not_in_left (by
          have := ic_Cr_end_le_Data w; omega) hi1 hi2))
    rw [this, hvD]
  case zIr =>
    intro i hi1 hi2
    rw [fr i (slice_not_in_left (by have := ic_Cr_end_le_Ir w; omega) hi1 hi2),
        zIr i hi1 hi2]
  case zO =>
    intro i hi1 hi2
    rw [fr i (slice_not_in_left (by have := icCr_before_o w; omega) hi1 hi2),
        zO i hi1 hi2]
  case zInv =>
    intro i hi1 hi2
    rw [fr i (slice_not_in_left (by have := ic_Cr_end_le_Inv w; omega) hi1 hi2),
        zInv i hi1 hi2]


/-! ### Part 3c: inv phase -/

theorem setup_inv_phase (N a j w : Nat) (c : Bool) (v : Nat)
    (hN2 : 2 ≤ N) (hNw : N ≤ 2 ^ w) (hcop : Nat.Coprime a N) (_hj : j ≤ jBudget w)
    (_hv : v < 2 ^ w) (σ2 : Asg)
    (vN : val σ2 (icNr w) (w + 1) = N)
    (vC : val σ2 (icCr w) (w + 1) = a ^ (2 ^ j) % N)
    (hc : σ2 0 = c)
    (hvD : val σ2 (icData w) w = v)
    (zIr : ∀ i, icIr w ≤ i → i < icIr w + (w + 1) → σ2 i = false)
    (zO : ∀ i, icO w ≤ i → i < icO w + coreWork w (w + 1) → σ2 i = false)
    (zInv : ∀ i, icInv w ≤ i → i < icInv w + invSize w → σ2 i = false) :
    let σ3 := run (invCleanG (icCr w) (icNr w) (icIr w) w (icInv w)) σ2
    val σ3 (icNr w) (w + 1) = N ∧
    val σ3 (icCr w) (w + 1) = a ^ (2 ^ j) % N ∧
    val σ3 (icIr w) (w + 1) < N ∧
    val σ3 (icCr w) (w + 1) * val σ3 (icIr w) (w + 1) % N = 1 ∧
    σ3 0 = c ∧
    val σ3 (icData w) w = v ∧
    (∀ i, icO w ≤ i → i < icO w + coreWork w (w + 1) → σ3 i = false) := by
  intro σ3
  have hout := ic_inv_Out w
  have hCval : val σ2 (icCr w) (w + 1) < N := by
    rw [vC]; exact Nat.mod_lt _ (by omega)
  have hC_lt_N : val σ2 (icCr w) (w + 1) < val σ2 (icNr w) (w + 1) := by
    rw [vN]; exact hCval
  have hg : Nat.gcd (val σ2 (icNr w) (w + 1)) (val σ2 (icCr w) (w + 1)) = 1 := by
    rw [vN, vC]
    have hcop' : Nat.Coprime (a ^ (2 ^ j)) N := Nat.Coprime.pow_left _ hcop
    have : Nat.gcd N (a ^ (2 ^ j) % N) = 1 := by
      have e := Nat.gcd_rec N (a ^ (2 ^ j))
      rw [Nat.gcd_comm, ← e, Nat.gcd_comm]
      exact Nat.Coprime.gcd_eq_one hcop'
    exact this
  obtain ⟨fr, hvI⟩ := invClean_spec (icCr w) (icNr w) (icIr w) w (icInv w) σ2
    hout.1 hout.2.1 hout.2.2.1 hout.2.2.2.1 hout.2.2.2.2.1 hout.2.2.2.2.2
    zInv zIr (by rw [vN]; exact hN2) (by rw [vN]; exact hNw) hC_lt_N hg
  have σ3def : σ3 = run (invCleanG (icCr w) (icNr w) (icIr w) w (icInv w)) σ2 := rfl
  rw [σ3def]
  have vC3 : val (run (invCleanG (icCr w) (icNr w) (icIr w) w (icInv w)) σ2)
      (icCr w) (w + 1) = a ^ (2 ^ j) % N := by
    have : val (run (invCleanG (icCr w) (icNr w) (icIr w) w (icInv w)) σ2)
        (icCr w) (w + 1) = val σ2 (icCr w) (w + 1) :=
      val_congr (fun i hi1 hi2 => fr i (slice_not_in_right (l2 := w + 1)
        (ic_Cr_end_le_Ir w) hi1 hi2))
    rw [this, vC]
  have vI3 : val (run (invCleanG (icCr w) (icNr w) (icIr w) w (icInv w)) σ2)
      (icIr w) (w + 1) =
      euOut (val σ2 (icNr w) (w + 1))
        (euIter (val σ2 (icNr w) (w + 1)) (invSteps w)
          (euStart (val σ2 (icNr w) (w + 1)) (val σ2 (icCr w) (w + 1)))) := hvI
  have hinv := eu_inverse (val σ2 (icNr w) (w + 1)) (val σ2 (icCr w) (w + 1)) w
    (by rw [vN]; exact hN2) (by rw [vN]; exact hNw) hC_lt_N hg
  -- invSteps w = 2*(w+1)
  have einst : invSteps w = 2 * (w + 1) := rfl
  have hprod : val (run (invCleanG (icCr w) (icNr w) (icIr w) w (icInv w)) σ2)
        (icCr w) (w + 1) *
      val (run (invCleanG (icCr w) (icNr w) (icIr w) w (icInv w)) σ2)
        (icIr w) (w + 1) % N = 1 := by
    rw [vC3, vI3, vN, vC, einst]
    -- need a^(2^j)%N * euOut N (euIter N (2(w+1)) (euStart N (a^(2^j)%N))) % N = 1
    have := hinv.2
    rw [vN, vC] at this
    -- this : (a^(2^j)%N) * euOut N (...) % N = 1
    -- but mul order: eu_inverse says a * euOut % N = 1 with a = val Ab = C
    exact this
  have hIlt : val (run (invCleanG (icCr w) (icNr w) (icIr w) w (icInv w)) σ2)
      (icIr w) (w + 1) < N := by
    rw [vI3, einst, vN]
    have := hinv.1
    rw [vN] at this
    exact this
  refine ⟨?vN, vC3, hIlt, hprod, ?hc, ?hv, ?zO⟩
  case vN =>
    have : val (run (invCleanG (icCr w) (icNr w) (icIr w) w (icInv w)) σ2)
        (icNr w) (w + 1) = val σ2 (icNr w) (w + 1) :=
      val_congr (fun i hi1 hi2 => fr i (slice_not_in_right (l2 := w + 1)
        (ic_Nr_end_le_Ir w) hi1 hi2))
    rw [this, vN]
  case hc =>
    rw [fr 0 (by
      have : 0 < icIr w := by unfold icIr; omega
      intro ⟨h, _⟩; exact Nat.not_le_of_gt this h), hc]
  case hv =>
    have : val (run (invCleanG (icCr w) (icNr w) (icIr w) w (icInv w)) σ2)
        (icData w) w = val σ2 (icData w) w :=
      val_congr (fun i hi1 hi2 => fr i (slice_not_in_left (by
        have : icIr w + (w + 1) ≤ icData w := by unfold icIr icData kIC kW; omega
        omega) hi1 hi2))
    rw [this, hvD]
  case zO =>
    intro i hi1 hi2
    rw [fr i (slice_not_in_left (by have := icIr_before_o w; omega) hi1 hi2),
        zO i hi1 hi2]


/-! ### Part 3d: full setupIC frame -/

theorem setupIC_frame (N a j w : Nat) (c : Bool) (v : Nat)
    (hN2 : 2 ≤ N) (hNw : N ≤ 2 ^ w) (hcop : Nat.Coprime a N)
    (hj : j ≤ jBudget w) (hv : v < N) :
    let σ := run (setupIC N a j w) (envOf (inp w (kIC w) c v))
    val σ (icNr w) (w + 1) = N ∧
    val σ (icCr w) (w + 1) = a ^ (2 ^ j) % N ∧
    val σ (icIr w) (w + 1) < N ∧
    val σ (icCr w) (w + 1) * val σ (icIr w) (w + 1) % N = 1 ∧
    σ 0 = c ∧
    val σ (icData w) w = v ∧
    (∀ i, icO w ≤ i → i < icO w + coreWork w (w + 1) → σ i = false) := by
  intro σ
  have hv' : v < 2 ^ w := Nat.lt_of_lt_of_le hv hNw
  -- s0 → s1 (load)
  obtain ⟨vN1, vA1, hc1, hv1, zCr1, zIr1, zO1, zPow1, zInv1, zCrW1⟩ :=
    setup_load_phase N a w c v hN2 hNw hv'
  -- setupIC = load ++ pow ++ inv
  have σeq : σ = run (invCleanG (icCr w) (icNr w) (icIr w) w (icInv w))
      (run (powCleanG (icAb w) (icNr w) (icCr w) w j (icPow w))
        (run (loadG (icNr w) N (w + 1) ++ loadG (icAb w) (a % N) w)
          (envOf (inp w (kIC w) c v)))) := by
    change run (setupIC N a j w) _ = _
    unfold setupIC
    simp only [run_append]
  -- s1 → s2 (pow)
  obtain ⟨vN2, vCw2, vC2, hc2, hv2, zIr2, zO2, zInv2, _⟩ :=
    setup_pow_phase N a j w c v hN2 hNw hj hv'
      (run (loadG (icNr w) N (w + 1) ++ loadG (icAb w) (a % N) w)
        (envOf (inp w (kIC w) c v)))
      vN1 vA1 hc1 hv1 zCrW1 zIr1 zO1 zPow1 zInv1 zCr1
  -- s2 → s3 (inv)
  obtain ⟨vN3, vC3, hIlt, hprod, hc3, hv3, zO3⟩ :=
    setup_inv_phase N a j w c v hN2 hNw hcop hj hv'
      (run (powCleanG (icAb w) (icNr w) (icCr w) w j (icPow w))
        (run (loadG (icNr w) N (w + 1) ++ loadG (icAb w) (a % N) w)
          (envOf (inp w (kIC w) c v))))
      vN2 vC2 hc2 hv2 zIr2 zO2 zInv2
  rw [σeq]
  exact ⟨vN3, vC3, hIlt, hprod, hc3, hv3, zO3⟩


theorem SetupICFrameOpen_holds : SetupICFrameOpen :=
  fun N a j w c v hN2 hNw hcop hj hv => by
    obtain ⟨h1, h2, _, h3, h4, h5, h6⟩ := setupIC_frame N a j w c v hN2 hNw hcop hj hv
    exact ⟨h1, h2, h3, h4, h5, h6⟩

theorem setupIC_touch (N a j w : Nat) (hj : j ≤ jBudget w) :
    Touch (fun i =>
      (icNr w ≤ i ∧ i < icNr w + (w + 1)) ∨
      (icAb w ≤ i ∧ i < icAb w + w) ∨
      (icCr w ≤ i ∧ i < icCr w + (w + 1)) ∨
      (icIr w ≤ i ∧ i < icIr w + (w + 1)) ∨
      (icPow w ≤ i ∧ i < icPow w + powSize w j) ∨
      (icInv w ≤ i ∧ i < icInv w + invSize w))
      (setupIC N a j w) := by
  unfold setupIC
  have houtP := ic_pow_Out w j hj
  have hpr := powRes_in_region w j (icPow w)
  refine touch_append (touch_append (touch_append
    (touch_mono (fun i h => Or.inl h) (loadG_touch _ _ _))
    (touch_mono (fun i h => Or.inr (Or.inl h)) (loadG_touch _ _ _)))
    (touch_mono (fun i h => by
      rcases h with h | h | h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl ⟨h.1, Nat.lt_of_lt_of_le h.2 (Nat.le_succ _)⟩)))
      (powCleanG_touch _ _ _ _ _ _)))
    (by
      unfold invCleanG
      refine touch_append (touch_append
        (touch_mono (fun i h => by
          rcases h with h | h | h
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
          · exact Or.inr (Or.inr (Or.inl ⟨h.1, Nat.lt_of_lt_of_le h.2 (by omega)⟩))
          · exact Or.inl h)
          (invA_touch _ _ _ _))
        (touch_mono (fun i h => by
          rcases h with hs | hd
          · have hloc := invRes_loc w (icInv w)
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Nat.le_trans hloc.1 hs.1,
              Nat.lt_of_lt_of_le hs.2 hloc.2⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inl hd))))
          (copyG_touch _ _ _)))
        (touch_mono (fun i h => by
          rcases h with h | h | h
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
          · exact Or.inr (Or.inr (Or.inl ⟨h.1, Nat.lt_of_lt_of_le h.2 (by omega)⟩))
          · exact Or.inl h)
          (touch_reverse (invA_touch _ _ _ _))))


theorem mulLIC_touch (N a j w : Nat) (hj : j ≤ jBudget w) :
    Touch (· < w + kIC w + 1) (mulLIC N a j w) := by
  unfold mulLIC
  have ts := setupIC_touch N a j w hj
  have ts' : Touch (· < w + kIC w + 1) (setupIC N a j w) :=
    touch_mono (fun i h => by
      rcases h with h | h | h | h | h | h
      · have hbound := ic_Nr_end_le_kIC w; omega
      · have hbound := ic_Ab_end_le_kIC w; omega
      · have hbound := ic_Cr_end_le_kIC w; omega
      · have hbound := ic_Ir_end_le_kIC w; omega
      · have hps := powSize_mono w j (jBudget w) hj
        have hbound := ic_Pow_end_le_kIC w; omega
      · have e : icInv w + invSize w = kIC w + 1 := by
          have := icData_after_inv w; unfold icData at this; exact this
        omega)
      ts
  refine touch_append (touch_append ts' ?core) (touch_reverse ts')
  case core =>
    exact touch_mono (fun i h => by
      rcases h with h | h | h | h | h | h
      · omega  -- q = 0
      · have hbound := ic_Nr_end_le_kIC w; omega
      · have hbound := ic_Cr_end_le_kIC w; omega
      · have hbound := ic_Ir_end_le_kIC w; omega
      · -- data: icData = kIC+1, so i < kIC+1+w = w+kIC+1
        change kIC w + 1 ≤ i ∧ i < kIC w + 1 + w at h
        omega
      · have hbound := ic_O_end_le_kIC w; omega)
      (coreG_touch 0 (icNr w) (icCr w) (icIr w) (icData w) (icO w) w (w + 1)
        (Nat.lt_succ_self w))

theorem mulLIC_valid (N a j w : Nat) (hj : j ≤ jBudget w) :
    Valid (mulLIC N a j w) := by
  unfold mulLIC
  refine valid_append (valid_append (setupIC_valid N a j w hj)
    (coreG_valid _ _ _ _ _ _ w (ic_core_layout w)))
    (fun g hg => setupIC_valid N a j w hj g (List.mem_reverse.mp hg))


set_option maxHeartbeats 4000000 in
theorem mulLIC_spec (N a j w : Nat) (c : Bool) (v : Nat)
    (hN : 2 ≤ N) (hNw : N ≤ 2 ^ w) (hcop : Nat.Coprime a N)
    (hj : j ≤ jBudget w) (hv : v < N) :
    forward (compile (w + kIC w + 1) (mulLIC N a j w)) (inp w (kIC w) c v) =
      inp w (kIC w) c (if c then (a ^ (2 ^ j) % N) * v % N else v) := by
  apply bits_ext_envOf
  rw [envOf_forward_compile _ (mulLIC_touch N a j w hj) (mulLIC_valid N a j w hj)]
  funext i
  unfold mulLIC
  rw [run_append, run_append]
  have hsetup := setupIC_frame N a j w c v hN hNw hcop hj hv
  generalize hσ1 : run (setupIC N a j w) (envOf (inp w (kIC w) c v)) = σ1
  rw [hσ1] at hsetup
  obtain ⟨vN, vC, hIlt, hCI, hq, vX, hz⟩ := hsetup
  have hC : val σ1 (icCr w) (w + 1) < val σ1 (icNr w) (w + 1) := by
    rw [vN, vC]; exact Nat.mod_lt _ (by omega)
  have hI : val σ1 (icIr w) (w + 1) < val σ1 (icNr w) (w + 1) := by
    rw [vN]; exact hIlt
  have hCI' : val σ1 (icCr w) (w + 1) * val σ1 (icIr w) (w + 1) %
      val σ1 (icNr w) (w + 1) = 1 := by rw [vN]; exact hCI
  have hx : val σ1 (icData w) w < val σ1 (icNr w) (w + 1) := by
    rw [vN, vX]; exact hv
  obtain ⟨fr, hval⟩ := core_spec 0 (icNr w) (icCr w) (icIr w) (icData w) (icO w) w
    (ic_core_layout w) σ1 hz (by rw [vN]; exact hNw) hC hI hCI' hx
  rw [vC, vN, vX, hq] at hval
  have hvout : (if c then (a ^ (2 ^ j) % N) * v % N else v) < 2 ^ w := by
    cases c
    · simpa using Nat.lt_of_lt_of_le hv hNw
    · simpa using Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hNw
  have hA := setupIC_touch N a j w hj
  have hvA := setupIC_valid N a j w hj
  have hrev : run (setupIC N a j w).reverse σ1 = envOf (inp w (kIC w) c v) := by
    rw [← hσ1]; exact run_reverse hvA _
  set P : Nat → Prop := fun i =>
      (icNr w ≤ i ∧ i < icNr w + (w + 1)) ∨
      (icAb w ≤ i ∧ i < icAb w + w) ∨
      (icCr w ≤ i ∧ i < icCr w + (w + 1)) ∨
      (icIr w ≤ i ∧ i < icIr w + (w + 1)) ∨
      (icPow w ≤ i ∧ i < icPow w + powSize w j) ∨
      (icInv w ≤ i ∧ i < icInv w + invSize w)
  have P_not_data : ∀ t, P t → ¬ (icData w ≤ t ∧ t < icData w + w) := by
    intro t ht ⟨hd1, hd2⟩
    rcases ht with ht | ht | ht | ht | ht | ht
    · have := ic_Nr_end_le_Data w; omega
    · have := ic_Ab_end_le_Data w; omega
    · have := ic_Cr_end_le_Data w; omega
    · have : icIr w + (w + 1) ≤ icData w := by unfold icIr icData kIC kW; omega
      omega
    · have hps := powSize_mono w j (jBudget w) hj
      have e1 := ic_Pow_end_eq_Inv w; have e2 := ic_Inv_end_eq_Data w; omega
    · have e := ic_Inv_end_eq_Data w; omega
  by_cases hX : icData w ≤ i ∧ i < icData w + w
  · have hnotP : ¬ P i := fun h => P_not_data i h hX
    have hfr : run (setupIC N a j w).reverse
        (run (coreG 0 (icNr w) (icCr w) (icIr w) (icData w) (icO w) w (w + 1)) σ1) i =
        run (coreG 0 (icNr w) (icCr w) (icIr w) (icData w) (icO w) w (w + 1)) σ1 i :=
      run_frame (writes_of_touch (touch_reverse hA)) _ hnotP
    have hbit := bits_of_val_eq _
      (icData w) w (if c then (a ^ (2 ^ j) % N) * v % N else v) hvout hval
      (i - icData w) (by omega)
    rw [show icData w + (i - icData w) = i by omega] at hbit
    rw [hfr, hbit, envOf_inp]
    have hid : icData w = kIC w + 1 := rfl
    rw [hid] at hX
    have hne : i ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.succ_pos _) hX.1)
    have hnle : ¬ (i ≤ kIC w) := Nat.not_le_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hX.1)
    have hdata : i ≤ kIC w + w := Nat.le_of_lt_succ (by
      have := hX.2; omega)
    rw [ite_f hne, ite_f hnle, ite_t hdata]
    rfl
  · -- non-data
    have hgoal :
        run (setupIC N a j w).reverse
          (run (coreG 0 (icNr w) (icCr w) (icIr w) (icData w) (icO w) w (w + 1)) σ1) i =
        envOf (inp w (kIC w) c v) i := by
      by_cases hP : P i
      · have agree : ∀ t, P t →
            run (coreG 0 (icNr w) (icCr w) (icIr w) (icData w) (icO w) w (w + 1)) σ1 t = σ1 t :=
          fun t ht => fr t (P_not_data t ht)
        have := run_local (touch_reverse hA) agree i hP
        rw [this]; exact congrArg (· i) hrev
      · have h1 := run_frame (writes_of_touch (touch_reverse hA))
            (run (coreG 0 (icNr w) (icCr w) (icIr w) (icData w) (icO w) w (w + 1)) σ1) hP
        have h2 := fr i hX
        have h3 : σ1 i = envOf (inp w (kIC w) c v) i := by
          rw [← hσ1]
          exact run_frame (writes_of_touch hA) _ hP
        rw [h1, h2, h3]
    rw [hgoal, envOf_inp, envOf_inp]
    have hid : icData w = kIC w + 1 := rfl
    rw [hid] at hX
    repeat' split
    all_goals first | rfl | (exfalso; omega)


theorem ctrlUIC_spec (N a j w : Nat) (hN : 2 ≤ N) (hNw : N ≤ 2 ^ w)
    (hcop : Nat.Coprime a N) (hj : j ≤ jBudget w) :
    ModMulCleanSpec N a w (kIC w) j (ctrlUIC N a j w) := by
  refine ⟨hfree_compile _ _, fun i _ => ⟨?_, ?_⟩⟩
  · unfold ctrlUIC
    change forward (compile (w + kIC w + 1) (mulLIC N a j w))
      (inp w (kIC w) false (a ^ i % N)) = inp w (kIC w) false (a ^ i % N)
    exact mulLIC_spec N a j w false (a ^ i % N) hN hNw hcop hj (Nat.mod_lt _ (by omega))
  · unfold ctrlUIC
    change forward (compile (w + kIC w + 1) (mulLIC N a j w))
      (inp w (kIC w) true (a ^ i % N)) =
      inp w (kIC w) true (a ^ (i + 2 ^ j) % N)
    have := mulLIC_spec N a j w true (a ^ i % N) hN hNw hcop hj (Nat.mod_lt _ (by omega))
    rw [ite_t rfl, ← Nat.mul_mod, ← Nat.pow_add, Nat.add_comm (2 ^ j) i] at this
    exact this

theorem CtrlUICSpecOpen_holds : CtrlUICSpecOpen :=
  fun N a j w hN hNw hcop hj => ctrlUIC_spec N a j w hN hNw hcop hj

-- Alias matching Stage4InCircuit naming
theorem ctrlUInCirc_spec (N a j w : Nat) (hN : 2 ≤ N) (hNw : N ≤ 2 ^ w)
    (hcop : Nat.Coprime a N) (hj : j ≤ jBudget w) :
    ModMulCleanSpec N a w (kIC w) j (ctrlUIC N a j w) :=
  ctrlUIC_spec N a j w hN hNw hcop hj


end Arith

section InCircuitAmp
open Arith RealEnc Kitaev Lean.Grind Analytic
variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F]
  [OrderedRing F]
attribute [local instance] Semiring.natCast Ring.intCast

/-- **Stage 3 amplified with in-circuit ctrl** (no classical precomputed `C`/`C⁻¹`).
    Kit levels satisfy `j < numLevels N ≤ jBudget w`, so `ctrlUIC_spec` applies.
    Does NOT claim P=BQP or that factoring is in BQP. -/
theorem stage3_amplified_inCircuit (T : TrigModel F) {N a w : Nat} (hN : 2 ≤ N)
    (hNw : N ≤ 2 ^ w) (hg : IsGoodBase N a) :
    ∃ S K : Nat, K ≤ 3 * (Nat.log2 N + 1) ∧ S ≤ 256 * (Nat.log2 (24 * numLevels N) + 1) ∧
      (2 / 3 : F) ≤ kssum (kitSched S (numLevels N)).length K (fun oss =>
        (oss.map (runLawClean (F := F) N w (kIC w) S (fun j => ctrlUIC N a j w))).foldl
          (· * ·) 1 *
          ind (∃ os ∈ oss, KitSuccess T (ord a N) S (numLevels N) os)) := by
  have hbud := numLevels_le_jBudget N w hNw
  exact stage3_amplified_clean T hN hNw hg (fun j => ctrlUIC N a j w)
    (fun j hj => ctrlUIC_spec N a j w hN hNw hg.1 (Nat.le_trans (Nat.le_of_lt hj) hbud))

end InCircuitAmp

end Stage4
end PvsBQP
