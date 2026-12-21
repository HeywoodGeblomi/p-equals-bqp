import Stage4SetupFrame

/-!
# Stage 4, Prerequisite (a): Register-sourced `a` for in-circuit controlled modular multiplication

Closes `CtrlUICRegisterSourcedAOpen`.

In `Stage4InCircCtrl` / `Stage4SetupFrame`, `setupIC N a j w` X-loaded classical bits of
`a % N` into `icAb w`.  Because `UniformBQP` has no classical random tape, `a` must instead
come from a pre-initialized quantum register `icAb w` (prepared in uniform superposition via
Hadamards in `Stage4BaseSelect`).  Only the instance modulus `N` remains X-loaded.

PROVED here (zero `sorry`, no new axioms):
* `setupICReg N j w`, `mulLICReg N j w`, `ctrlUICReg N j w` — gate lists depend ONLY on
  `(N, j, w)`, completely independent of classical `a`.
* `padBits`, `ancA`, `inpReg`, `inpRegC` — input layout with `a` pre-initialized in `icAb w`
  and `v` in `icData w`, all other ancillas zero.
* `setupICReg_valid`, `setupICReg_touch`, `mulLICReg_touch`, `mulLICReg_valid`.
* `mulLICReg_no_write_Ab` — no gate in `mulLICReg N j w` writes to any wire in `icAb w`
  (read-only base register on EVERY computational basis state, including non-coprime / out-of-range).
* `setupICReg_frame`, `mulLICReg_spec`, `ctrlUICReg_spec` — full correctness for `a < N`,
  `Nat.Coprime a N`, `j ≤ jBudget w`.
* `stage3_single_run_inCircuit_reg`, `stage3_amplified_inCircuit_reg` — Stage 3 single-run and
  amplified theorems re-proved over the classical-`a`-independent circuit `ctrlUICReg`.

Does NOT claim `P = BQP` or factoring in `BQP`.
-/

namespace PvsBQP
namespace Stage4
namespace Arith

open Kitaev
open Stage4

/-! ### Bit-vector helpers for pre-initialized ancilla registers -/

/-- Prepend an arbitrary `k`-bit ancilla vector in front of `w` data bits. -/
def padBits {w : Nat} : (k : Nat) → Bits k → Bits w → Bits (w + k)
  | 0, .nil, x => x
  | k + 1, .cons b rest, x => .cons b (padBits k rest x)

theorem padMap_padBits {w : Nat} (π : Bits w → Bits w) :
    ∀ (k : Nat) (anc : Bits k) (x : Bits w),
      padMap k π (padBits k anc x) = padBits k anc (π x)
  | 0, .nil, _ => rfl
  | k + 1, .cons b rest, x => by
    show Bits.cons b (padMap k π (padBits k rest x)) = Bits.cons b (padBits k rest (π x))
    rw [padMap_padBits π k rest x]

theorem padBits_inj {w : Nat} :
    ∀ (k : Nat) (anc : Bits k) (x y : Bits w),
      padBits k anc x = padBits k anc y → x = y
  | 0, .nil, _, _, e => e
  | k + 1, .cons _ rest, x, y, e => by
    simp only [padBits, Bits.cons.injEq, true_and] at e
    exact padBits_inj k rest x y e

theorem repeat_padMap_padBits {w : Nat} (π : Bits w → Bits w) (k : Nat) (anc : Bits k)
    (x : Bits w) : ∀ n : Nat,
      Nat.repeat (padMap k π) n (padBits k anc x) = padBits k anc (Nat.repeat π n x)
  | 0 => rfl
  | n + 1 => by
    show padMap k π (Nat.repeat (padMap k π) n (padBits k anc x)) =
      padBits k anc (π (Nat.repeat π n x))
    rw [repeat_padMap_padBits π k anc x n, padMap_padBits]

theorem envOf_padBits {w : Nat} :
    ∀ (k : Nat) (anc : Bits k) (x : Bits w) (i : Nat),
      envOf (padBits k anc x) i = if i < k then envOf anc i else envOf x (i - k)
  | 0, .nil, x, i => by simp [padBits]
  | k + 1, .cons b rest, x, 0 => by
    show envOf (Bits.cons b (padBits k rest x)) 0 = _
    rw [envOf_cons0, ite_t (Nat.zero_lt_succ k), envOf_cons0]
  | k + 1, .cons b rest, x, i + 1 => by
    show envOf (Bits.cons b (padBits k rest x)) (i + 1) = _
    rw [envOf_consS, envOf_padBits k rest x i, envOf_consS]
    by_cases h : i < k
    · rw [ite_t h, ite_t (by omega)]
    · rw [ite_f h, ite_f (by omega), show i + 1 - (k + 1) = i - k by omega]

/-- Build an `n`-bit vector from a Boolean predicate on indices `0, …, n-1`. -/
def mkBits : (n : Nat) → (Nat → Bool) → Bits n
  | 0, _ => .nil
  | n + 1, f => .cons (f 0) (mkBits n (fun i => f (i + 1)))

theorem envOf_mkBits : ∀ (n : Nat) (f : Nat → Bool) (i : Nat),
    envOf (mkBits n f) i = if i < n then f i else false
  | 0, _, _ => by simp [envOf]
  | n + 1, f, 0 => by
    show envOf (Bits.cons (f 0) (mkBits n (fun j => f (j + 1)))) 0 = _
    rw [envOf_cons0, ite_t (Nat.zero_lt_succ n)]
  | n + 1, f, i + 1 => by
    show envOf (Bits.cons (f 0) (mkBits n (fun j => f (j + 1)))) (i + 1) = _
    rw [envOf_consS, envOf_mkBits n (fun j => f (j + 1)) i]
    by_cases h : i < n
    · rw [ite_t h, ite_t (by omega)]
    · rw [ite_f h, ite_f (by omega)]

/-- The `kIC w`-bit ancilla vector with `a` pre-initialized in the `icAb` slot
    (offsets `kW w .. kW w + w - 1`) and `0` everywhere else. -/
def ancA (w a : Nat) : Bits (kIC w) :=
  mkBits (kIC w) (fun i => if kW w ≤ i ∧ i < kW w + w then natBit a (i - kW w) else false)

/-- Data + ancilla state (`w + kIC w` wires): `a` in `icAb`, `v` in `icData`, other ancillas `0`. -/
def inpReg (w a v : Nat) : Bits (w + kIC w) :=
  padBits (kIC w) (ancA w a) (natBits w v)

/-- Controlled input state (`w + kIC w + 1` wires): control `c`, `a` in `icAb`, `v` in `icData`. -/
def inpRegC (w : Nat) (c : Bool) (a v : Nat) : Bits (w + kIC w + 1) :=
  .cons c (inpReg w a v)

theorem envOf_inpRegC (w : Nat) (c : Bool) (a v i : Nat) :
    envOf (inpRegC w c a v) i =
      if i = 0 then c
      else if i ≤ kIC w then
        if icAb w ≤ i ∧ i < icAb w + w then natBit a (i - icAb w) else false
      else if i ≤ kIC w + w then natBit v (i - kIC w - 1)
      else false := by
  unfold inpRegC inpReg ancA
  cases i with
  | zero => rw [envOf_cons0]; simp
  | succ j =>
    rw [envOf_consS, envOf_padBits, envOf_mkBits, envOf_natBits]
    have hne : j + 1 ≠ 0 := Nat.succ_ne_zero j
    rw [ite_f hne]
    by_cases hj : j < kIC w
    · rw [ite_t hj, ite_t hj, ite_t (show j + 1 ≤ kIC w by omega)]
      have hiff : (kW w ≤ j ∧ j < kW w + w) ↔ (icAb w ≤ j + 1 ∧ j + 1 < icAb w + w) := by
        unfold icAb; omega
      by_cases hab : kW w ≤ j ∧ j < kW w + w
      · rw [ite_t hab, ite_t (hiff.mp hab)]
        congr 1; unfold icAb; omega
      · rw [ite_f hab, ite_f (fun h => hab (hiff.mpr h))]
    · rw [ite_f hj, ite_f (show ¬ (j + 1 ≤ kIC w) by omega)]
      by_cases hd : j - kIC w < w
      · rw [ite_t hd, ite_t (show j + 1 ≤ kIC w + w by omega)]
        congr 1; omega
      · rw [ite_f hd, ite_f (show ¬ (j + 1 ≤ kIC w + w) by omega)]

theorem envOf_inpRegC_zero (w : Nat) (c : Bool) (a v i : Nat)
    (h0 : i ≠ 0) (hle : i ≤ kIC w) (hnotAb : ¬ (icAb w ≤ i ∧ i < icAb w + w)) :
    envOf (inpRegC w c a v) i = false := by
  rw [envOf_inpRegC, ite_f h0, ite_t hle, ite_f hnotAb]

/-! ### Classical-`a`-independent circuits -/

/-- Setup without classical `a` load: X-loads ONLY `N`, reads `a` from `icAb w`,
    computes `C = a^(2^j) mod N` and `C⁻¹ mod N` cleanly in-circuit. -/
def setupICReg (N j w : Nat) : List AG :=
  loadG (icNr w) N (w + 1) ++
  powCleanG (icAb w) (icNr w) (icCr w) w j (icPow w) ++
  invCleanG (icCr w) (icNr w) (icIr w) w (icInv w)

/-- Register-sourced in-circuit controlled modular multiplier (independent of classical `a`). -/
def mulLICReg (N j w : Nat) : List AG :=
  setupICReg N j w ++
    coreG 0 (icNr w) (icCr w) (icIr w) (icData w) (icO w) w (w + 1) ++
    (setupICReg N j w).reverse

/-- Compiled controlled-`U^{2^j}` gate list depending ONLY on `(N, j, w)`. -/
def ctrlUICReg (N j w : Nat) : List (QGate (w + kIC w + 1)) :=
  compile (w + kIC w + 1) (mulLICReg N j w)

/-! ### Validity, touch, and read-only `icAb` -/

theorem setupICReg_valid (N j w : Nat) (hj : j ≤ jBudget w) :
    Valid (setupICReg N j w) := by
  unfold setupICReg
  have houtP := ic_pow_Out w j hj
  have houtI := ic_inv_Out w
  refine valid_append (valid_append (loadG_valid _ _ _)
    (powCleanG_valid _ _ _ _ _ _ houtP.1 houtP.2.1 houtP.2.2.1)) ?_
  unfold invCleanG
  have hpr := invRes_loc w (icInv w)
  refine valid_append (valid_append
    (invA_valid _ _ _ _ houtI.1 houtI.2.1 houtI.2.2.2.1)
    (copyG_valid _ _ _ (by
      rcases (show Out (icIr w) (w + 1) (icInv w) (invSize w) from houtI.2.2.1) with h | h
      · exact Or.inr (Nat.le_trans h hpr.1)
      · exact Or.inl (Nat.le_trans hpr.2 h))))
    (fun g hg => invA_valid _ _ _ _ houtI.1 houtI.2.1 houtI.2.2.2.1 g (List.mem_reverse.mp hg))

theorem setupICReg_touch (N j w : Nat) (hj : j ≤ jBudget w) :
    Touch (fun i =>
      (icNr w ≤ i ∧ i < icNr w + (w + 1)) ∨
      (icAb w ≤ i ∧ i < icAb w + w) ∨
      (icCr w ≤ i ∧ i < icCr w + (w + 1)) ∨
      (icIr w ≤ i ∧ i < icIr w + (w + 1)) ∨
      (icPow w ≤ i ∧ i < icPow w + powSize w j) ∨
      (icInv w ≤ i ∧ i < icInv w + invSize w))
      (setupICReg N j w) := by
  unfold setupICReg
  have _ := hj
  refine touch_append (touch_append
    (touch_mono (fun i h => Or.inl h) (loadG_touch _ _ _))
    (touch_mono (fun i h => by
      rcases h with h | h | h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl ⟨h.1, Nat.lt_of_lt_of_le h.2 (Nat.le_succ _)⟩)))
      (powCleanG_touch _ _ _ _ _ _))) ?_
  unfold invCleanG
  refine touch_append (touch_append
    (touch_mono (fun i h => by
      rcases h with h | h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
      · exact Or.inr (Or.inr (Or.inl h))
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
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inl h)
      (touch_reverse (invA_touch _ _ _ _)))

theorem mulLICReg_touch (N j w : Nat) (hj : j ≤ jBudget w) :
    Touch (· < w + kIC w + 1) (mulLICReg N j w) := by
  unfold mulLICReg
  have ts := setupICReg_touch N j w hj
  have ts' : Touch (· < w + kIC w + 1) (setupICReg N j w) :=
    touch_mono (fun i h => by
      rcases h with h | h | h | h | h | h
      · have := ic_Nr_end_le_kIC w; omega
      · have := ic_Ab_end_le_kIC w; omega
      · have := ic_Cr_end_le_kIC w; omega
      · have := ic_Ir_end_le_kIC w; omega
      · have hps := powSize_mono w j (jBudget w) hj
        have := ic_Pow_end_le_kIC w; omega
      · have e : icInv w + invSize w = kIC w + 1 := by
          have := icData_after_inv w; unfold icData at this; exact this
        omega) ts
  refine touch_append (touch_append ts' ?_) (touch_reverse ts')
  exact touch_mono (fun i h => by
    rcases h with h | h | h | h | h | h
    · omega
    · have := ic_Nr_end_le_kIC w; omega
    · have := ic_Cr_end_le_kIC w; omega
    · have := ic_Ir_end_le_kIC w; omega
    · change kIC w + 1 ≤ i ∧ i < kIC w + 1 + w at h; omega
    · have := ic_O_end_le_kIC w; omega)
    (coreG_touch 0 (icNr w) (icCr w) (icIr w) (icData w) (icO w) w (w + 1) (Nat.lt_succ_self w))

theorem mulLICReg_valid (N j w : Nat) (hj : j ≤ jBudget w) :
    Valid (mulLICReg N j w) := by
  unfold mulLICReg
  refine valid_append (valid_append (setupICReg_valid N j w hj)
    (coreG_valid _ _ _ _ _ _ w (ic_core_layout w)))
    (fun g hg => setupICReg_valid N j w hj g (List.mem_reverse.mp hg))

/-- **Read-only `icAb` (syntactic, holds on EVERY basis state).**
    No gate in `setupICReg` ever writes to any wire in `icAb w`. -/
theorem setupICReg_no_write_Ab (N j w : Nat) :
    WritesIn (fun i => ¬ (icAb w ≤ i ∧ i < icAb w + w)) (setupICReg N j w) := by
  unfold setupICReg powCleanG invCleanG
  have hNr := ic_Nr_end_le_Ab w
  have hCr := ic_Cr_end_le_Ab w
  have hIr := ic_Ir_end_le_Ab w
  have hPow := ic_Ab_end_le_Pow w
  have hInv := ic_Ab_end_le_Inv w
  refine writes_append (writes_append
    (writes_mono (fun i h => by omega) (writes_of_touch (loadG_touch _ _ _)))
    (writes_append (writes_append
      (writes_mono (fun i h => by omega) (powA_writes _ _ _ _ _))
      (writes_mono (fun i h => by omega) (copyG_writes _ _ _)))
      (writes_mono (fun i h => by omega) (writes_reverse (powA_writes _ _ _ _ _)))))
    (writes_append (writes_append
      (writes_mono (fun i h => by omega) (invA_writes _ _ _ _))
      (writes_mono (fun i h => by omega) (copyG_writes _ _ _)))
      (writes_mono (fun i h => by omega) (writes_reverse (invA_writes _ _ _ _))))

/-- **Read-only `icAb` across the entire `mulLICReg` circuit.** -/
theorem mulLICReg_no_write_Ab (N j w : Nat) :
    WritesIn (fun i => ¬ (icAb w ≤ i ∧ i < icAb w + w)) (mulLICReg N j w) := by
  unfold mulLICReg
  have ws := setupICReg_no_write_Ab N j w
  have hNr := ic_Nr_end_le_Ab w
  have hCr := ic_Cr_end_le_Ab w
  have hIr := ic_Ir_end_le_Ab w
  have hO := ic_O_end_le_Ab w
  have hD := ic_Ab_end_le_Data w
  have h0 : 0 < icAb w := by unfold icAb kW; omega
  refine writes_append (writes_append ws ?_) (writes_reverse ws)
  exact writes_mono (fun i h => by
    rcases h with h | h | h | h | h | h <;> omega)
    (writes_of_touch (coreG_touch 0 (icNr w) (icCr w) (icIr w) (icData w) (icO w) w (w + 1)
      (Nat.lt_succ_self w)))

/-! ### Frame, spec, and Stage 3 re-proof over register-sourced `a` -/

theorem setupICReg_load_phase (N a w : Nat) (c : Bool) (v : Nat)
    (_hN2 : 2 ≤ N) (hNw : N ≤ 2 ^ w) (ha : a < N) (hv : v < 2 ^ w) :
    let σ0 := envOf (inpRegC w c a v)
    let σ1 := run (loadG (icNr w) N (w + 1)) σ0
    val σ1 (icNr w) (w + 1) = N ∧
    val σ1 (icAb w) w = a % N ∧
    σ1 0 = c ∧
    val σ1 (icData w) w = v ∧
    (∀ i, icCr w ≤ i → i < icCr w + (w + 1) → σ1 i = false) ∧
    (∀ i, icIr w ≤ i → i < icIr w + (w + 1) → σ1 i = false) ∧
    (∀ i, icO w ≤ i → i < icO w + coreWork w (w + 1) → σ1 i = false) ∧
    (∀ i, icPow w ≤ i → i < icPow w + powSize w (jBudget w) → σ1 i = false) ∧
    (∀ i, icInv w ≤ i → i < icInv w + invSize w → σ1 i = false) ∧
    (∀ i, icCr w ≤ i → i < icCr w + w → σ1 i = false) := by
  intro σ0 σ1
  have hNlt : N < 2 ^ (w + 1) :=
    Nat.lt_of_le_of_lt hNw (by rw [Nat.pow_succ]; have := Nat.two_pow_pos w; omega)
  have halt : a < 2 ^ w := Nat.lt_of_lt_of_le ha hNw
  have wN := writes_of_touch (loadG_touch (icNr w) N (w + 1))
  have frN : ∀ i, ¬ (icNr w ≤ i ∧ i < icNr w + (w + 1)) → σ1 i = σ0 i :=
    fun i hi => run_frame wN σ0 hi
  have dAbNr := ic_Nr_end_le_Ab w
  have HAbCr := ic_Cr_end_le_Ab w
  have HAbIr := ic_Ir_end_le_Ab w
  have HAbO := ic_O_end_le_Ab w
  have HNrCr := ic_Nr_end_le_Cr w
  refine ⟨?vN, ?vA, ?hc, ?hv, ?zCr, ?zIr, ?zO, ?zPow, ?zInv, ?zCrW⟩
  case vN =>
    exact loadG_val_zero _ _ _ _ hNlt (fun t ht =>
      envOf_inpRegC_zero w c a v _ (by unfold icNr; omega)
        (in_slice_le_end (ic_Nr_end_le_kIC w) (Nat.le_add_right _ _) (Nat.add_lt_add_left ht _))
        (slice_not_in_right (l2 := w) dAbNr (Nat.le_add_right _ _) (Nat.add_lt_add_left ht _)))
  case vA =>
    have hfr : val σ1 (icAb w) w = val σ0 (icAb w) w :=
      val_congr (fun i hi1 hi2 => frN i (slice_not_in_left dAbNr hi1 hi2))
    rw [hfr, Nat.mod_eq_of_lt ha]
    rw [val_natBit w (icAb w) a σ0 (fun t ht => by
      show envOf (inpRegC w c a v) (icAb w + t) = natBit a t
      rw [envOf_inpRegC]
      have hne : icAb w + t ≠ 0 := by unfold icAb kW; omega
      have hle : icAb w + t ≤ kIC w :=
        in_slice_le_end (ic_Ab_end_le_kIC w) (Nat.le_add_right _ _) (Nat.add_lt_add_left ht _)
      have hab : icAb w ≤ icAb w + t ∧ icAb w + t < icAb w + w :=
        ⟨Nat.le_add_right _ _, Nat.add_lt_add_left ht _⟩
      rw [ite_f hne, ite_t hle, ite_t hab, Nat.add_sub_cancel_left]),
      Nat.mod_eq_of_lt halt]
  case hc =>
    rw [frN 0 (by unfold icNr; omega)]
    show envOf (inpRegC w c a v) 0 = c
    rw [envOf_inpRegC]; rfl
  case hv =>
    have hfr : val σ1 (icData w) w = val σ0 (icData w) w :=
      val_congr (fun i hi1 hi2 => frN i (slice_not_in_left (ic_Nr_end_le_Data w) hi1 hi2))
    rw [hfr]
    change val (envOf (inpRegC w c a v)) (kIC w + 1) w = v
    rw [val_natBit w (kIC w + 1) v _ (fun t ht => by
      rw [envOf_inpRegC, ite_f (by omega : kIC w + 1 + t ≠ 0),
        ite_f (by omega : ¬ (kIC w + 1 + t ≤ kIC w)),
        ite_t (by omega : kIC w + 1 + t ≤ kIC w + w)]
      congr 1; omega), Nat.mod_eq_of_lt hv]
  case zCr =>
    intro i hi1 hi2
    rw [frN i (slice_not_in_left HNrCr hi1 hi2)]
    exact envOf_inpRegC_zero w c a v i
      (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by unfold icCr; omega) hi1))
      (in_slice_le_end (ic_Cr_end_le_kIC w) hi1 hi2)
      (slice_not_in_right (l2 := w) HAbCr hi1 hi2)
  case zIr =>
    intro i hi1 hi2
    rw [frN i (slice_not_in_left (ic_Nr_end_le_Ir w) hi1 hi2)]
    exact envOf_inpRegC_zero w c a v i
      (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by unfold icIr; omega) hi1))
      (in_slice_le_end (ic_Ir_end_le_kIC w) hi1 hi2)
      (slice_not_in_right (l2 := w) HAbIr hi1 hi2)
  case zO =>
    intro i hi1 hi2
    rw [frN i (slice_not_in_left (icNr_before_o w) hi1 hi2)]
    exact envOf_inpRegC_zero w c a v i
      (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by unfold icO; omega) hi1))
      (in_slice_le_end (ic_O_end_le_kIC w) hi1 hi2)
      (slice_not_in_right (l2 := w) HAbO hi1 hi2)
  case zPow =>
    intro i hi1 hi2
    rw [frN i (slice_not_in_left (ic_Nr_end_le_Pow w) hi1 hi2)]
    exact envOf_inpRegC_zero w c a v i
      (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by unfold icPow kW; omega) hi1))
      (in_slice_le_end (ic_Pow_end_le_kIC w) hi1 hi2)
      (slice_not_in_left (ic_Ab_end_le_Pow w) hi1 hi2)
  case zInv =>
    intro i hi1 hi2
    rw [frN i (slice_not_in_left (ic_Nr_end_le_Inv w) hi1 hi2)]
    exact envOf_inpRegC_zero w c a v i
      (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by unfold icInv kW; omega) hi1))
      (in_slice_le_pred (ic_Inv_end_eq_kIC_succ w) hi1 hi2)
      (slice_not_in_left (ic_Ab_end_le_Inv w) hi1 hi2)
  case zCrW =>
    intro i hi1 hi2
    have hi2' : i < icCr w + (w + 1) := Nat.lt_of_lt_of_le hi2 (Nat.le_succ _)
    rw [frN i (slice_not_in_left HNrCr hi1 hi2')]
    exact envOf_inpRegC_zero w c a v i
      (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by unfold icCr; omega) hi1))
      (in_slice_le_end (ic_Cr_end_le_kIC w) hi1 hi2')
      (slice_not_in_right (l2 := w) (ic_Cr_w_end_le_Ab w) hi1 hi2)

/-- **Register-sourced setup frame (proved):** reuses `setup_pow_phase` and `setup_inv_phase`
    directly after `setupICReg_load_phase`. -/
theorem setupICReg_frame (N a j w : Nat) (c : Bool) (v : Nat)
    (hN2 : 2 ≤ N) (hNw : N ≤ 2 ^ w) (hcop : Nat.Coprime a N)
    (hj : j ≤ jBudget w) (ha : a < N) (hv : v < N) :
    let σ := run (setupICReg N j w) (envOf (inpRegC w c a v))
    val σ (icNr w) (w + 1) = N ∧
    val σ (icCr w) (w + 1) = a ^ (2 ^ j) % N ∧
    val σ (icIr w) (w + 1) < N ∧
    val σ (icCr w) (w + 1) * val σ (icIr w) (w + 1) % N = 1 ∧
    σ 0 = c ∧
    val σ (icData w) w = v ∧
    (∀ i, icO w ≤ i → i < icO w + coreWork w (w + 1) → σ i = false) := by
  intro σ
  have hv' : v < 2 ^ w := Nat.lt_of_lt_of_le hv hNw
  obtain ⟨vN1, vA1, hc1, hv1, zCr1, zIr1, zO1, zPow1, zInv1, zCrW1⟩ :=
    setupICReg_load_phase N a w c v hN2 hNw ha hv'
  have σeq : σ = run (invCleanG (icCr w) (icNr w) (icIr w) w (icInv w))
      (run (powCleanG (icAb w) (icNr w) (icCr w) w j (icPow w))
        (run (loadG (icNr w) N (w + 1)) (envOf (inpRegC w c a v)))) := by
    change run (setupICReg N j w) _ = _
    unfold setupICReg
    simp only [run_append]
  obtain ⟨vN2, _, vC2, hc2, hv2, zIr2, zO2, zInv2, _⟩ :=
    setup_pow_phase N a j w c v hN2 hNw hj hv'
      (run (loadG (icNr w) N (w + 1)) (envOf (inpRegC w c a v)))
      vN1 vA1 hc1 hv1 zCrW1 zIr1 zO1 zPow1 zInv1 zCr1
  obtain ⟨vN3, vC3, hIlt, hprod, hc3, hv3, zO3⟩ :=
    setup_inv_phase N a j w c v hN2 hNw hcop hj hv'
      (run (powCleanG (icAb w) (icNr w) (icCr w) w j (icPow w))
        (run (loadG (icNr w) N (w + 1)) (envOf (inpRegC w c a v))))
      vN2 vC2 hc2 hv2 zIr2 zO2 zInv2
  rw [σeq]
  exact ⟨vN3, vC3, hIlt, hprod, hc3, hv3, zO3⟩

set_option maxHeartbeats 4000000 in
/-- **Register-level correctness of `mulLICReg` (proved).** -/
theorem mulLICReg_spec (N a j w : Nat) (c : Bool) (v : Nat)
    (hN : 2 ≤ N) (hNw : N ≤ 2 ^ w) (hcop : Nat.Coprime a N)
    (hj : j ≤ jBudget w) (ha : a < N) (hv : v < N) :
    forward (ctrlUICReg N j w) (inpRegC w c a v) =
      inpRegC w c a (if c then (a ^ (2 ^ j) % N) * v % N else v) := by
  unfold ctrlUICReg
  apply bits_ext_envOf
  rw [envOf_forward_compile _ (mulLICReg_touch N j w hj) (mulLICReg_valid N j w hj)]
  funext i
  unfold mulLICReg
  rw [run_append, run_append]
  have hsetup := setupICReg_frame N a j w c v hN hNw hcop hj ha hv
  generalize hσ1 : run (setupICReg N j w) (envOf (inpRegC w c a v)) = σ1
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
  have hA := setupICReg_touch N j w hj
  have hvA := setupICReg_valid N j w hj
  have hrev : run (setupICReg N j w).reverse σ1 = envOf (inpRegC w c a v) := by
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
    have hfr : run (setupICReg N j w).reverse
        (run (coreG 0 (icNr w) (icCr w) (icIr w) (icData w) (icO w) w (w + 1)) σ1) i =
        run (coreG 0 (icNr w) (icCr w) (icIr w) (icData w) (icO w) w (w + 1)) σ1 i :=
      run_frame (writes_of_touch (touch_reverse hA)) _ hnotP
    have hbit := bits_of_val_eq _
      (icData w) w (if c then (a ^ (2 ^ j) % N) * v % N else v) hvout hval
      (i - icData w) (by omega)
    rw [show icData w + (i - icData w) = i by omega] at hbit
    rw [hfr, hbit, envOf_inpRegC]
    have hid : icData w = kIC w + 1 := rfl
    rw [hid] at hX
    have hne : i ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.succ_pos _) hX.1)
    have hnle : ¬ (i ≤ kIC w) := Nat.not_le_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hX.1)
    have hdata : i ≤ kIC w + w := Nat.le_of_lt_succ (by have := hX.2; omega)
    rw [ite_f hne, ite_f hnle, ite_t hdata]
    rfl
  · have hgoal :
        run (setupICReg N j w).reverse
          (run (coreG 0 (icNr w) (icCr w) (icIr w) (icData w) (icO w) w (w + 1)) σ1) i =
        envOf (inpRegC w c a v) i := by
      by_cases hP : P i
      · have agree : ∀ t, P t →
            run (coreG 0 (icNr w) (icCr w) (icIr w) (icData w) (icO w) w (w + 1)) σ1 t = σ1 t :=
          fun t ht => fr t (P_not_data t ht)
        have := run_local (touch_reverse hA) agree i hP
        rw [this]; exact congrArg (· i) hrev
      · have h1 := run_frame (writes_of_touch (touch_reverse hA))
            (run (coreG 0 (icNr w) (icCr w) (icIr w) (icData w) (icO w) w (w + 1)) σ1) hP
        have h2 := fr i hX
        have h3 : σ1 i = envOf (inpRegC w c a v) i := by
          rw [← hσ1]
          exact run_frame (writes_of_touch hA) _ hP
        rw [h1, h2, h3]
    rw [hgoal, envOf_inpRegC, envOf_inpRegC]
    have hid : icData w = kIC w + 1 := rfl
    rw [hid] at hX
    repeat' split
    all_goals first | rfl | (exfalso; omega)

/-- Clean-ancilla spec for register-sourced `a`: `a` sits in `icAb w` (`inpReg w a _`) and is
    preserved while all other ancillas start and end at `0`. -/
def ModMulCleanSpecReg (N a w j : Nat) (gs : List (QGate (w + kIC w + 1))) : Prop :=
  HFree gs ∧ ∀ i, i < ord a N →
    forward gs (.cons false (inpReg w a (a ^ i % N))) =
        .cons false (inpReg w a (a ^ i % N)) ∧
    forward gs (.cons true (inpReg w a (a ^ i % N))) =
        .cons true (inpReg w a (a ^ (i + 2 ^ j) % N))

/-- **`ModMulCleanSpecReg` for the classical-`a`-independent circuit `ctrlUICReg` (proved).** -/
theorem ctrlUICReg_spec (N a j w : Nat) (hN : 2 ≤ N) (hNw : N ≤ 2 ^ w)
    (hcop : Nat.Coprime a N) (hj : j ≤ jBudget w) (ha : a < N) :
    ModMulCleanSpecReg N a w j (ctrlUICReg N j w) := by
  refine ⟨hfree_compile _ _, fun i _ => ⟨?_, ?_⟩⟩
  · exact mulLICReg_spec N a j w false (a ^ i % N) hN hNw hcop hj ha (Nat.mod_lt _ (by omega))
  · have := mulLICReg_spec N a j w true (a ^ i % N) hN hNw hcop hj ha (Nat.mod_lt _ (by omega))
    rw [ite_t rfl, ← Nat.mul_mod, ← Nat.pow_add, Nat.add_comm (2 ^ j) i] at this
    exact this

theorem orb_inpReg {N a w : Nat} (hN : 2 ≤ N) (hNw : N ≤ 2 ^ w) (i : Nat) :
    orb (padMap (kIC w) (mulInvPerm N a 0 w)) (inpReg w a 1) i =
      inpReg w a (a ^ ((ord a N - 1) * i) % N) := by
  unfold orb inpReg
  rw [repeat_padMap_padBits, mulInv_orbit hN hNw, ← Nat.pow_mul]

theorem modMulReg_to_clean {N a w j : Nat} (hN : 2 ≤ N) (hNw : N ≤ 2 ^ w)
    (hcop : Nat.Coprime a N) (gs : List (QGate (w + kIC w + 1)))
    (h : ModMulCleanSpecReg N a w j gs) :
    CleanCtrlSpec (padMap (kIC w) (mulInvPerm N a 0 w)) (inpReg w a 1) (ord a N) (2 ^ j) gs := by
  obtain ⟨o1, _, o3, _⟩ := ord_spec hN hcop
  obtain ⟨hH, hs⟩ := h
  refine ⟨hH, fun i _ => ?_⟩
  generalize hr : ord a N = r at o1 o3 hs
  have hred := pow_mod_reduce hN o3
  rw [orb_inpReg hN hNw, orb_inpReg hN hNw, hr]
  have hi0 : ((r - 1) * i) % r < r := Nat.mod_lt _ (by omega)
  have hi1 : ((r - 1) * (i + 2 ^ j)) % r < r := Nat.mod_lt _ (by omega)
  refine ⟨?_, ?_⟩
  · rw [hred ((r - 1) * i)]; exact (hs _ hi0).1
  · rw [hred ((r - 1) * (i + 2 ^ j)), (hs _ hi1).2, hred (_ + 2 ^ j), hred ((r - 1) * i)]
    congr 4
    rw [Nat.mod_add_mod, Nat.mul_add, Nat.add_assoc]
    have e : (r - 1) * 2 ^ j + 2 ^ j = 2 ^ j * r := by
      conv => rhs; rw [show r = (r - 1) + 1 by omega]
      rw [Nat.mul_succ, Nat.mul_comm]
    rw [e, Nat.add_mul_mod_self_right]

end Arith

/-! ### Stage 3 single-run and amplified re-proved over classical-`a`-independent `ctrlUICReg` -/

section RegAStage3
open Arith RealEnc Kitaev Lean.Grind Analytic
variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F]
  [OrderedRing F]
attribute [local instance] Semiring.natCast Ring.intCast

/-- Outcome law of one single-run Kitaev circuit using the classical-`a`-independent
    `ctrlUICReg N (Nat.log2 K) w` on register-sourced input `inpReg w a 1`. -/
noncomputable def runLawReg {F : Type} [Field F] (N w S a : Nat) (os : List Bool) : F :=
  letI := Semiring.natCast (α := F)
  ((branchWeightK (kitSched S (numLevels N)).length os
      (evalQGates (buildK (fun K => ctrlUICReg N (Nat.log2 K) w) (kitSched S (numLevels N)))
        (inputK (kitSched S (numLevels N)).length (CState.basis (inpReg w a 1)))) : Nat) : F) /
    (((2 ^ (evalQGates (buildK (fun K => ctrlUICReg N (Nat.log2 K) w) (kitSched S (numLevels N)))
        (inputK (kitSched S (numLevels N)).length
          (CState.basis (inpReg w a 1)))).hadamards : Nat)) : F)

/-- **Stage 3 single run with register-sourced `a` (proved).**
    The circuit `buildK (fun K => ctrlUICReg N (Nat.log2 K) w)` is independent of `a`. -/
theorem stage3_single_run_inCircuit_reg (T : TrigModel F) {N a w : Nat}
    (hN : 2 ≤ N) (hNw : N ≤ 2 ^ w) (ha : a < N) (hg : IsGoodBase N a)
    (S μ : Nat) (hL : 24 * numLevels N ≤ 2 ^ μ) (hS : 256 * μ ≤ S) :
    (5 / 6 : F) * ((1 / (ord a N : F)) *
        fsum (fun s => (ind (0 < s ∧ Nat.gcd s (ord a N) = 1) : F)) (ord a N)) ≤
      ssum (kitSched S (numLevels N)).length (fun os =>
        runLawReg (F := F) N w S a os *
        ind (KitSuccess T (ord a N) S (numLevels N) os)) ∧
    ∀ os, KitSuccess T (ord a N) S (numLevels N) os →
      ∃ s p q : Nat, 0 < s ∧ s < ord a N ∧ Nat.gcd s (ord a N) = 1 ∧ 0 < q ∧ p < q ∧
        (p : Rat) / q = decode (numLevels N) (estsOf S (numLevels N) os) -
          (decode (numLevels N) (estsOf S (numLevels N) os)).floor ∧
        IsConvergent p q s (ord a N) ∧
        (2 ≤ Nat.gcd (a ^ (ord a N / 2) - 1) N ∧ Nat.gcd (a ^ (ord a N / 2) - 1) N < N ∧
          Nat.gcd (a ^ (ord a N / 2) - 1) N ∣ N) := by
  have hcop : Nat.Coprime a N := hg.1
  obtain ⟨o1, _, _, _⟩ := ord_spec hN hcop
  have hS0 : 0 < S := by
    have : 1 ≤ μ := by
      apply Classical.byContradiction; intro h0
      have : μ = 0 := by omega
      subst this; unfold numLevels at hL; simp at hL; omega
    omega
  have hord := mulInv_order hN hNw hcop
  have hinj := padMap_inj (mulInvPerm_inj hN hNw hcop) (kIC w)
  have hrep : Nat.repeat (padMap (kIC w) (mulInvPerm N a 0 w)) (ord a N) (inpReg w a 1) =
      inpReg w a 1 := by
    unfold inpReg; rw [repeat_padMap_padBits, hord.2]
  have hord' : ∀ n, 0 < n → n < ord a N →
      Nat.repeat (padMap (kIC w) (mulInvPerm N a 0 w)) n (inpReg w a 1) ≠
        inpReg w a 1 := by
    intro n h0 h1 e
    unfold inpReg at e
    rw [repeat_padMap_padBits] at e
    exact hord.1 n h0 h1 (padBits_inj (kIC w) (ancA w a) _ _ e)
  have hbud := numLevels_le_jBudget N w hNw
  refine ⟨kitaev_single_run_56_on T (fun K => ctrlUICReg N (Nat.log2 K) w)
    (padMap (kIC w) (mulInvPerm N a 0 w)) (inpReg w a 1) (ord a N) hinj o1 hord' hrep
    S (numLevels N) μ hL hS (fun p hp => ?_), fun os h => kitSuccess_factor T hN hg S hS0 os h⟩
  obtain ⟨j, hj, _, hjlt⟩ := mem_kitBlocks_level 0 _ p (mem_schedTs S _ p hp)
  show ImplementsCtrlOn (ctrlUICReg N (Nat.log2 p.1) w)
    (powInv (padMap (kIC w) (mulInvPerm N a 0 w)) p.1) _
  rw [hj, Nat.log2_two_pow]
  exact implementsCtrlOn_of_clean _ _ hinj o1 hrep (2 ^ j) _
    (modMulReg_to_clean hN hNw hcop _ (ctrlUICReg_spec N a j w hN hNw hcop
      (by omega) ha))

/-- **Single-run inverse-log lower bound for any good base `a` (proved).** -/
theorem stage3_single_run_inCircuit_reg_invlog (T : TrigModel F) {N a w : Nat}
    (hN : 2 ≤ N) (hNw : N ≤ 2 ^ w) (ha : a < N) (hg : IsGoodBase N a)
    (S μ : Nat) (hL : 24 * numLevels N ≤ 2 ^ μ) (hS : 256 * μ ≤ S) :
    (5 / 6 : F) / ((Nat.log2 N + 1 : Nat) : F) ≤
      ssum (kitSched S (numLevels N)).length (fun os =>
        runLawReg (F := F) N w S a os *
        ind (KitSuccess T (ord a N) S (numLevels N) os)) := by
  have h1 := (stage3_single_run_inCircuit_reg (F := F) T hN hNw ha hg S μ hL hS).1
  rw [fsum_ind_cast] at h1
  generalize hc : Totient.cnt (fun s => decide (0 < s ∧ Nat.gcd s (ord a N) = 1)) (ord a N) = c
    at h1
  obtain ⟨o1, oN, _, _⟩ := ord_spec hN hg.1
  have hr2 : 2 ≤ ord a N := by have := hg.2.1; omega
  have hcd := coprime_density (ord a N) hr2
  rw [Totient.filter_length_eq, hc] at hcd
  have hlog : Nat.log2 (ord a N) ≤ Nat.log2 N :=
    (Nat.le_log2 (by omega)).mpr (Nat.le_trans (Nat.log2_self_le (by omega)) oN)
  have hnat : ord a N ≤ (Nat.log2 N + 1) * c :=
    Nat.le_trans hcd (Nat.mul_le_mul_right c (by omega))
  have hF : (ord a N : F) ≤ ((Nat.log2 N + 1 : Nat) : F) * (c : F) := by
    have := OrderedRing.natCast_le_natCast_of_le (R := F) _ _ hnat
    rwa [Semiring.natCast_mul] at this
  have hRpos : (0 : F) < (ord a N : F) := OrderedRing.pos_natCast_of_pos _ (by omega)
  have hLpos : (0 : F) < ((Nat.log2 N + 1 : Nat) : F) :=
    OrderedRing.pos_natCast_of_pos _ (Nat.succ_pos _)
  have hRinv : (0 : F) < (ord a N : F)⁻¹ := (Field.IsOrdered.inv_pos_iff (a := (ord a N : F))).mpr hRpos
  have hLinv : (0 : F) < ((Nat.log2 N + 1 : Nat) : F)⁻¹ :=
    (Field.IsOrdered.inv_pos_iff (a := ((Nat.log2 N + 1 : Nat) : F))).mpr hLpos
  have hRR : (ord a N : F)⁻¹ * (ord a N : F) = 1 := Field.inv_mul_cancel (by grind)
  have hLL : ((Nat.log2 N + 1 : Nat) : F)⁻¹ * ((Nat.log2 N + 1 : Nat) : F) = 1 :=
    Field.inv_mul_cancel (by grind)
  have hstep1 : (1 : F) ≤ (ord a N : F)⁻¹ * (((Nat.log2 N + 1 : Nat) : F) * (c : F)) := by
    have := OrderedRing.mul_le_mul_of_nonneg_left hF (Std.le_of_lt hRinv)
    rwa [hRR] at this
  have hstep2 := OrderedRing.mul_le_mul_of_nonneg_left hstep1 (Std.le_of_lt hLinv)
  have hfrac : ((Nat.log2 N + 1 : Nat) : F)⁻¹ ≤ (1 / (ord a N : F)) * (c : F) := by
    rw [Field.div_eq_mul_inv (α := F), Semiring.one_mul]
    have hL1 : ((Nat.log2 N + 1 : Nat) : F)⁻¹ * (1 : F) = ((Nat.log2 N + 1 : Nat) : F)⁻¹ :=
      Semiring.mul_one _
    have hR2 : ((Nat.log2 N + 1 : Nat) : F)⁻¹ *
        ((ord a N : F)⁻¹ * (((Nat.log2 N + 1 : Nat) : F) * (c : F))) =
        (ord a N : F)⁻¹ * (c : F) := by
      calc ((Nat.log2 N + 1 : Nat) : F)⁻¹ *
            ((ord a N : F)⁻¹ * (((Nat.log2 N + 1 : Nat) : F) * (c : F)))
          = (ord a N : F)⁻¹ * ((((Nat.log2 N + 1 : Nat) : F)⁻¹ *
              ((Nat.log2 N + 1 : Nat) : F)) * (c : F)) := by grind
        _ = (ord a N : F)⁻¹ * ((1 : F) * (c : F)) := by rw [hLL]
        _ = (ord a N : F)⁻¹ * (c : F) := by rw [Semiring.one_mul]
    rw [hL1, hR2] at hstep2
    exact hstep2
  have h56 := OrderedRing.mul_le_mul_of_nonneg_left hfrac (show (0 : F) ≤ (5 / 6 : F) by grind)
  rw [Field.div_eq_mul_inv (α := F)]
  exact Std.le_trans h56 h1

/-- **Stage 3 amplified with register-sourced `a` (proved).**
    Re-proves `stage3_amplified_inCircuit` with the classical-`a`-independent circuit `ctrlUICReg`.
    Does NOT claim `P = BQP` or factoring in `BQP`. -/
theorem stage3_amplified_inCircuit_reg (T : TrigModel F) {N a w : Nat}
    (hN : 2 ≤ N) (hNw : N ≤ 2 ^ w) (ha : a < N) (hg : IsGoodBase N a) :
    ∃ S K : Nat, K ≤ 3 * (Nat.log2 N + 1) ∧ S ≤ 256 * (Nat.log2 (24 * numLevels N) + 1) ∧
      (2 / 3 : F) ≤ kssum (kitSched S (numLevels N)).length K (fun oss =>
        (oss.map (runLawReg (F := F) N w S a)).foldl (· * ·) 1 *
          ind (∃ os ∈ oss, KitSuccess T (ord a N) S (numLevels N) os)) := by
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
  have hinj := padMap_inj (mulInvPerm_inj hN hNw hcop) (kIC w)
  have hrep : Nat.repeat (padMap (kIC w) (mulInvPerm N a 0 w)) (ord a N) (inpReg w a 1) =
      inpReg w a 1 := by unfold inpReg; rw [repeat_padMap_padBits, hord.2]
  have hord' : ∀ n, 0 < n → n < ord a N →
      Nat.repeat (padMap (kIC w) (mulInvPerm N a 0 w)) n (inpReg w a 1) ≠ inpReg w a 1 := by
    intro n h0 h1 e
    unfold inpReg at e; rw [repeat_padMap_padBits] at e
    exact hord.1 n h0 h1 (padBits_inj (kIC w) (ancA w a) _ _ e)
  have hbud := numLevels_le_jBudget N w hNw
  have hU' : ∀ p ∈ kitSched S (numLevels N),
      ImplementsCtrlOn ((fun K => ctrlUICReg N (Nat.log2 K) w) p.1)
        (powInv (padMap (kIC w) (mulInvPerm N a 0 w)) p.1)
        (OffOrb (padMap (kIC w) (mulInvPerm N a 0 w)) (inpReg w a 1) (ord a N)) := by
    intro p hp
    obtain ⟨j, hj, _, hjlt⟩ := mem_kitBlocks_level 0 _ p (mem_schedTs S _ p hp)
    show ImplementsCtrlOn (ctrlUICReg N (Nat.log2 p.1) w) _ _
    rw [hj, Nat.log2_two_pow]
    exact implementsCtrlOn_of_clean _ _ hinj o1 hrep (2 ^ j) _
      (modMulReg_to_clean hN hNw hcop _ (ctrlUICReg_spec N a j w hN hNw hcop
        (by omega) ha))
  have hmass : ssum (kitSched S (numLevels N)).length (runLawReg (F := F) N w S a) = 1 :=
    law_mass_on T _ _ _ _ hinj o1 hord' hrep _ hU'
  rw [kssum_some_success _ _ _ hmass K]
  generalize hp : ssum (kitSched S (numLevels N)).length (fun os =>
    runLawReg (F := F) N w S a os * ind (KitSuccess T (ord a N) S (numLevels N) os)) = p
  have h1 := (stage3_single_run_inCircuit_reg (F := F) T hN hNw ha hg S μ hL (by omega)).1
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
  have hp1 : p ≤ 1 := by
    rw [← hp, ← hmass]
    refine ssum_le _ _ _ (fun os _ => ?_)
    have h0 : (0 : F) ≤ runLawReg (F := F) N w S a os := law_nonneg _ _
    have := OrderedRing.mul_le_mul_of_nonneg_left (ind_le_one (F := F)
      (KitSuccess T (ord a N) S (numLevels N) os)) h0
    grind
  have hpow : (1 - p) ^ K ≤ (1 - x) ^ K := hpow_le_pow (by grind) (by grind) K
  grind

end RegAStage3

end Stage4
end PvsBQP
