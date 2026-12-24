import Stage4RecSplitAG
import Stage4WidthSweep
import CReal

/-!
# Stage 4, Gap A4: Top-Level `QuantumFamily`, `DecidesQuantum`, and `PolyBounded` Bounds

Wires the full Stage 4 quantum + clean-ancilla reversible factoring pipeline into the repo's
top-level `PvsBQP.QuantumFamily`, `DecidesQuantum`, and `PolyBounded` interfaces:

* **Part 1:** Amplified width-sweep round oracle (`roundOracleCircuit n`) over candidate widths
  `w' ∈ [2, n/2]` with `K(w') = 30 * (n + 4) * w'` independent copies per width, giving per-round
  odd-composite factoring probability `≥ 1 - 1 / (6 * (n + 4))` and explicit polynomial wire/gate
  bounds.
* **Part 2:** Range-embedding `embedRange` for `QGate` and the deferred-measurement step
  decomposition theorem `acceptWeight_step_decomp`, reducing `R = 2 * (n + 4) - 2` sequential
  coherent rounds directly to `adaptiveProb` / `recSplit_yes_ge_two_thirds`.
* **Part 3:** Clean-ancilla reversible `AG` round components (`loadRoundOracleG`,
  `extractDivisorG` combining `kitaevDecodeG` + `findSplitDivisorG`, `bfsStepDivG` using
  `divQuotCleanG`, and `finalCheckG` using `divCheckG`).
* **Part 4:** Full `factoringFamily : QuantumFamily` wiring (`n < 6` trivial reject; `n ≥ 6`
  full coherent `R`-round pipeline).
* **Part 5:** Unconditional `DecidesQuantum factoringFamily FactoringLang` (exact `acceptWeight = 0`
  on NO instances; `≥ 2/3` on YES instances via `Analytic.creal_trigModel` over `CReal`).
* **Part 6:** Explicit `PolyBounded` ancilla and gate-count bounds, the clean reduction bridge
  `Uniformity.pUniform.quantum factoringFamily → FactoringInUniformBQPOpen`, and the
  unconditional non-uniform corollary `BQP Uniformity.nonUniform FactoringLang`.
-/

namespace PvsBQP
namespace Stage4
namespace FactoringFamily

open Kitaev
open Arith
open Analytic
open PostProcUnifiedAG
open KitaevDecodeAG
open RecSplitAG
open PrimePowerAG
open BaseSelectNA
open WidthSweep
open PostProc
open DivVerify
open ParseAG
open Lean.Grind

/-! ## Part 1: Amplified Width-Sweep Round Oracle -/

/-- Amplification factor `R_amp = 2 * (n + 4)`, giving per-round failure `≤ 1 / (3 * R_amp) = 1 / (6 * (n + 4))`. -/
def ampR (n : Nat) : Nat := 2 * (n + 4)

/-- Amplified copy count per candidate width `w'` in one round. -/
def sweepKR (n w' : Nat) : Nat := 15 * ampR n * w'

/-- Candidate widths `[2, 3, ..., n / 2]` covering every divisor `M ≤ N < 2 ^ (n / 2)`. -/
def candWidthsHalf (n : Nat) : List Nat := List.range' 2 (n / 2 - 1)

theorem mem_candWidthsHalf {n w' : Nat} :
    w' ∈ candWidthsHalf n ↔ 2 ≤ w' ∧ w' ≤ n / 2 := by
  unfold candWidthsHalf
  rw [List.mem_range']
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨w' - 2, by omega, by omega⟩

theorem candWidthsHalf_nodup (n : Nat) : (candWidthsHalf n).Nodup := by
  unfold candWidthsHalf
  exact List.nodup_range'

theorem candWidthsHalf_le {n w' : Nat} (h : w' ∈ candWidthsHalf n) : w' ≤ n / 2 :=
  (mem_candWidthsHalf.mp h).2

/-- Wire count of one amplified width block `w'` for input length `n`. -/
abbrev blockWiresR (n w' : Nat) : Nat :=
  step1WiresNA w' (sweepL w') (sweepS n) * sweepKR n w'

/-- Gate list of one amplified width block `w'` (depends only on `(n, w')`). -/
def blockCircuitR (n w' : Nat) : List (QGate (blockWiresR n w')) :=
  kRunCircuitNA w' (sweepL w') (sweepS n) (sweepKR n w')

/-- Initial computational basis state of one amplified width block `w'` with `|M⟩` in `icNr w'`. -/
def blockInitR (M n w' : Nat) : QState (blockWiresR n w') :=
  kRunInitNA M w' (sweepL w') (sweepS n) (sweepKR n w')

/-- Final quantum state of one amplified width block `w'`. -/
def blockStateR (M n w' : Nat) : QState (blockWiresR n w') :=
  kRunStateNA M w' (sweepL w') (sweepS n) (sweepKR n w')

/-- Total wires of the amplified blocks for the widths in `ws`. -/
def sweepWiresR (n : Nat) : List Nat → Nat
  | [] => 0
  | w' :: ws => sweepWiresR n ws + blockWiresR n w'

/-- Parallel composition of the amplified blocks for the widths in `ws`. -/
def sweepCircuitR (n : Nat) : (ws : List Nat) → List (QGate (sweepWiresR n ws))
  | [] => []
  | w' :: ws =>
    (blockCircuitR n w').map (embedLeft (sweepWiresR n ws)) ++
      (sweepCircuitR n ws).map (liftN (blockWiresR n w'))

/-- Initial tensor state of the amplified blocks for the widths in `ws`. -/
def sweepInitR (M n : Nat) : (ws : List Nat) → QState (sweepWiresR n ws)
  | [] => { amp := fun _ => 1, hadamards := 0 }
  | w' :: ws => tensorQ (blockInitR M n w') (sweepInitR M n ws)

/-- Final state of the amplified blocks for the widths in `ws`. -/
def sweepStateR (M n : Nat) (ws : List Nat) : QState (sweepWiresR n ws) :=
  evalQGates (sweepCircuitR n ws) (sweepInitR M n ws)

/-- Total wires of one round's amplified width-sweep oracle. -/
abbrev roundOracleWires (n : Nat) : Nat := sweepWiresR n (candWidthsHalf n)

/-- Gate list of one round's amplified width-sweep oracle (depends only on `n`). -/
def roundOracleCircuit (n : Nat) : List (QGate (roundOracleWires n)) :=
  sweepCircuitR n (candWidthsHalf n)

/-- Initial state of one round's amplified width-sweep oracle with `|M⟩` loaded. -/
def roundOracleInit (M n : Nat) : QState (roundOracleWires n) :=
  sweepInitR M n (candWidthsHalf n)

/-- Final state of one round's amplified width-sweep oracle. -/
def roundOracleState (M n : Nat) : QState (roundOracleWires n) :=
  sweepStateR M n (candWidthsHalf n)

theorem sweepStateR_eq_tensor (M n : Nat) : ∀ ws : List Nat,
    sweepStateR M n ws =
      match ws with
      | [] => { amp := fun _ => 1, hadamards := 0 }
      | w' :: ws => tensorQ (blockStateR M n w') (sweepStateR M n ws)
  | [] => rfl
  | w' :: ws => by
    show evalQGates (_ ++ _) (tensorQ _ _) = tensorQ _ _
    rw [evalQGates_tensor]
    rfl

private theorem packState_normSq_local {m : Nat} (st : QState m) :
    ∀ K, stateNormSq (packState st K) = stateNormSq st ^ K
  | 0 => by simp [packState, stateNormSq, sumOver]
  | K + 1 => by
    show stateNormSq (tensorQ st (packState st K)) = stateNormSq st ^ (K + 1)
    rw [stateNormSq_tensor, packState_normSq_local st K, Nat.pow_succ']

private theorem packState_hadamards_local {m : Nat} (st : QState m) :
    ∀ K, (packState st K).hadamards = K * st.hadamards
  | 0 => by simp [packState]
  | K + 1 => by
    show st.hadamards + (packState st K).hadamards = (K + 1) * st.hadamards
    rw [packState_hadamards_local st K, Nat.succ_mul, Nat.add_comm]

theorem blockInitR_normSq (M n w' : Nat) : stateNormSq (blockInitR M n w') = 1 := by
  unfold blockInitR kRunInitNA
  rw [packState_normSq_local]
  have h1 : stateNormSq (baseSelectInitNA M w' (kitSched (sweepS n) (sweepL w')).length) = 1 := by
    obtain ⟨s0, hs0⟩ := baseSelectInitNA_basis M w' (kitSched (sweepS n) (sweepL w')).length
    unfold stateNormSq
    have hfn : (fun bs => ((baseSelectInitNA M w' (kitSched (sweepS n) (sweepL w')).length).amp bs).natAbs ^ 2) =
        (fun bs => if bs = s0 then 1 else 0) := by
      funext bs; rw [hs0 bs]; split <;> rfl
    rw [hfn, sumOver_ite_eq_local s0 1 _ rfl]
  rw [h1, Nat.one_pow]

theorem blockInitR_hadamards (M n w' : Nat) : (blockInitR M n w').hadamards = 0 := by
  unfold blockInitR kRunInitNA
  rw [packState_hadamards_local]
  have h0 : (baseSelectInitNA M w' (kitSched (sweepS n) (sweepL w')).length).hadamards = 0 := by
    unfold baseSelectInitNA
    rw [loadNrLifted_hadamards]
    rfl
  rw [h0, Nat.mul_zero]

theorem blockStateR_normSq (M n w' : Nat) :
    stateNormSq (blockStateR M n w') = 2 ^ (blockStateR M n w').hadamards ∧
    (blockStateR M n w').hadamards = countH (blockCircuitR n w') := by
  have hinit := blockInitR_normSq M n w'
  have hhad0 := blockInitR_hadamards M n w'
  have hns : stateNormSq (blockStateR M n w') = 2 ^ (blockStateR M n w').hadamards := by
    show stateNormSq (evalQGates (blockCircuitR n w') (blockInitR M n w')) =
      2 ^ (evalQGates (blockCircuitR n w') (blockInitR M n w')).hadamards
    rw [evalQGates_stateNormSq, hinit, Nat.mul_one, evalQGates_hadamards, hhad0, Nat.zero_add,
        hCount_eq_countH]
  have hh : (blockStateR M n w').hadamards = countH (blockCircuitR n w') := by
    show (evalQGates (blockCircuitR n w') (blockInitR M n w')).hadamards = _
    rw [evalQGates_hadamards, hhad0, Nat.zero_add, hCount_eq_countH]
  exact ⟨hns, hh⟩

private theorem countH_append_ff {m : Nat} (a b : List (QGate m)) :
    countH (a ++ b) = countH a + countH b := by
  induction a with
  | nil => simp [countH]
  | cons g rest ih => cases g <;> simp [countH, ih, Nat.add_assoc]

private theorem isH_liftN {m : Nat} : ∀ (k : Nat) (g : QGate m), isH (liftN k g) = isH g
  | 0, _ => rfl
  | k + 1, g => by
    have ih := isH_liftN k g
    cases h : liftN k g <;> simp [liftN, h, RealEnc.liftGate, isH] at ih ⊢ <;> exact ih

private theorem countH_map_liftN_ff {m : Nat} (k : Nat) :
    ∀ (gs : List (QGate m)), countH (gs.map (liftN k)) = countH gs
  | [] => rfl
  | g :: gs => by
    simp only [List.map_cons, countH, isH_liftN k g, countH_map_liftN_ff k gs]

private theorem countH_map_embedLeft_ff {m1 : Nat} :
    ∀ (m2 : Nat) (gs : List (QGate m1)), countH (gs.map (embedLeft m2)) = countH gs
  | _, [] => rfl
  | m2, g :: gs => by
    cases g <;> simp [embedLeft, countH, isH, countH_map_embedLeft_ff m2 gs]

theorem sweepStateR_normSq (M n : Nat) : ∀ ws : List Nat,
    stateNormSq (sweepStateR M n ws) = 2 ^ (sweepStateR M n ws).hadamards ∧
    (sweepStateR M n ws).hadamards = countH (sweepCircuitR n ws)
  | [] => by
    simp [sweepStateR, sweepCircuitR, sweepInitR, sweepWiresR, evalQGates, stateNormSq, sumOver, countH]
  | w' :: ws => by
    rw [sweepStateR_eq_tensor]
    have hb := blockStateR_normSq M n w'
    have hws := sweepStateR_normSq M n ws
    have hns : stateNormSq (tensorQ (blockStateR M n w') (sweepStateR M n ws)) =
        2 ^ (tensorQ (blockStateR M n w') (sweepStateR M n ws)).hadamards := by
      rw [stateNormSq_tensor, hb.1, hws.1, ← Nat.pow_add]
      rfl
    have hh : (tensorQ (blockStateR M n w') (sweepStateR M n ws)).hadamards =
        countH (sweepCircuitR n (w' :: ws)) := by
      show (blockStateR M n w').hadamards + (sweepStateR M n ws).hadamards = _
      rw [hb.2, hws.2]
      show countH (blockCircuitR n w') + countH (sweepCircuitR n ws) =
        countH ((blockCircuitR n w').map (embedLeft (sweepWiresR n ws)) ++
          (sweepCircuitR n ws).map (liftN (blockWiresR n w')))
      rw [countH_append_ff, countH_map_embedLeft_ff, countH_map_liftN_ff]
    exact ⟨hns, hh⟩

theorem roundOracleState_normSq (M n : Nat) :
    stateNormSq (roundOracleState M n) = 2 ^ (roundOracleState M n).hadamards ∧
    (roundOracleState M n).hadamards = countH (roundOracleCircuit n) :=
  sweepStateR_normSq M n (candWidthsHalf n)

/-! ### Explicit polynomial wire & gate bounds for `roundOracleCircuit` -/

theorem blockWiresR_le (n w' : Nat) (hw : w' ≤ n) :
    blockWiresR n w' ≤ 2217330 * (n + 4) * (n + 1) ^ 4 := by
  have hbw := blockWires_le n w' hw
  unfold blockWiresR sweepKR ampR
  unfold blockWires sweepK at hbw
  have hmul : 15 * (2 * (n + 4)) * w' = 3 * (n + 4) * (10 * w') := by grind
  rw [hmul, ← Nat.mul_assoc, Nat.mul_comm (step1WiresNA w' (sweepL w') (sweepS n)) (3 * (n + 4)),
      Nat.mul_assoc]
  calc 3 * (n + 4) * (step1WiresNA w' (sweepL w') (sweepS n) * (10 * w'))
      ≤ 3 * (n + 4) * (739110 * (n + 1) ^ 4) := Nat.mul_le_mul_left _ hbw
    _ = 2217330 * (n + 4) * (n + 1) ^ 4 := by
        rw [show 2217330 = 3 * 739110 from rfl]; ac_rfl

theorem sweepWiresR_eq_sum (n : Nat) : ∀ ws : List Nat,
    sweepWiresR n ws = (ws.map (blockWiresR n)).sum
  | [] => rfl
  | w' :: ws => by
    simp only [sweepWiresR, List.map_cons, List.sum_cons, sweepWiresR_eq_sum n ws]
    omega

theorem roundOracleWires_poly (n : Nat) :
    roundOracleWires n ≤ 8869320 * (n + 1) ^ 6 := by
  unfold roundOracleWires
  rw [sweepWiresR_eq_sum]
  have hlen : (candWidthsHalf n).length ≤ n + 1 := by
    unfold candWidthsHalf; rw [List.length_range']; omega
  have hmem : ∀ x ∈ (candWidthsHalf n).map (blockWiresR n),
      x ≤ 2217330 * (n + 4) * (n + 1) ^ 4 := by
    intro x hx
    obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hx
    exact blockWiresR_le n w' (by have := candWidthsHalf_le hw'; omega)
  have hsum : ∀ (l : List Nat) (B : Nat), (∀ x ∈ l, x ≤ B) → l.sum ≤ l.length * B := by
    intro l B hl; induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
      have ha := hl a List.mem_cons_self
      have ht := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      omega
  have hs := hsum _ _ hmem
  rw [List.length_map] at hs
  have h4 : n + 4 ≤ 4 * (n + 1) := by omega
  calc ((candWidthsHalf n).map (blockWiresR n)).sum
      ≤ (candWidthsHalf n).length * (2217330 * (n + 4) * (n + 1) ^ 4) := hs
    _ ≤ (n + 1) * (2217330 * (4 * (n + 1)) * (n + 1) ^ 4) :=
        Nat.mul_le_mul hlen (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h4))
    _ = 8869320 * (n + 1) ^ 6 := by
        rw [show 8869320 = 2217330 * 4 from rfl,
            show (n + 1) ^ 6 = (n + 1) * ((n + 1) * (n + 1) ^ 4) by
              rw [Nat.pow_succ', Nat.pow_succ']]
        ac_rfl

private theorem length_packCircuit_local {m : Nat} (gs : List (QGate m)) :
    ∀ K, (packCircuit gs K).length = K * gs.length
  | 0 => by simp [packCircuit]
  | K + 1 => by
    show (gs.map (embedLeft (m * K)) ++ (packCircuit gs K).map (liftN m)).length = (K + 1) * gs.length
    rw [List.length_append, List.length_map, List.length_map, length_packCircuit_local gs K,
        Nat.succ_mul, Nat.add_comm]

theorem blockCircuitR_length_le_poly (n w' : Nat) (hw : w' ≤ n) :
    (blockCircuitR n w').length ≤ 21525627000 * (n + 1) ^ 7 := by
  have hbc : (blockCircuitR n w').length =
      sweepKR n w' * (baseSelectCircuitNA w' (sweepL w') (sweepS n)).length := by
    unfold blockCircuitR kRunCircuitNA
    exact length_packCircuit_local _ _
  rw [hbc]
  have h1 := blockCircuit_length_le_poly n w' hw
  unfold blockCircuit kRunCircuitNA at h1
  rw [length_packCircuit_local] at h1
  unfold sweepKR ampR
  unfold sweepK at h1
  have hmul : 15 * (2 * (n + 4)) * w' = 3 * (n + 4) * (10 * w') := by grind
  rw [hmul, Nat.mul_assoc]
  have h4 : 3 * (n + 4) ≤ 12 * (n + 1) := by omega
  calc 3 * (n + 4) * (10 * w' * (baseSelectCircuitNA w' (sweepL w') (sweepS n)).length)
      ≤ 12 * (n + 1) * (1793802250 * (n + 1) ^ 6) := Nat.mul_le_mul h4 h1
    _ = 21525627000 * (n + 1) ^ 7 := by
        rw [show 21525627000 = 12 * 1793802250 by omega,
            show (n + 1) ^ 7 = (n + 1) * (n + 1) ^ 6 from Nat.pow_succ']; ac_rfl

theorem sweepCircuitR_length (n : Nat) : ∀ ws : List Nat,
    (sweepCircuitR n ws).length = (ws.map (fun w' => (blockCircuitR n w').length)).sum
  | [] => rfl
  | w' :: ws => by
    show ((blockCircuitR n w').map (embedLeft (sweepWiresR n ws)) ++
          (sweepCircuitR n ws).map (liftN (blockWiresR n w'))).length =
      (blockCircuitR n w').length + (ws.map (fun w' => (blockCircuitR n w').length)).sum
    rw [List.length_append, List.length_map, List.length_map, sweepCircuitR_length n ws]

theorem roundOracleCircuit_length_poly (n : Nat) :
    (roundOracleCircuit n).length ≤ 21525627000 * (n + 1) ^ 8 := by
  unfold roundOracleCircuit
  rw [sweepCircuitR_length]
  have hlen : (candWidthsHalf n).length ≤ n + 1 := by
    unfold candWidthsHalf; rw [List.length_range']; omega
  have hmem : ∀ x ∈ (candWidthsHalf n).map (fun w' => (blockCircuitR n w').length),
      x ≤ 21525627000 * (n + 1) ^ 7 := by
    intro x hx
    obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hx
    exact blockCircuitR_length_le_poly n w' (by have := candWidthsHalf_le hw'; omega)
  have hsum : ∀ (l : List Nat) (B : Nat), (∀ x ∈ l, x ≤ B) → l.sum ≤ l.length * B := by
    intro l B hl; induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
      have ha := hl a List.mem_cons_self
      have ht := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      omega
  have hs := hsum _ _ hmem
  rw [List.length_map] at hs
  calc ((candWidthsHalf n).map (fun w' => (blockCircuitR n w').length)).sum
      ≤ (candWidthsHalf n).length * (21525627000 * (n + 1) ^ 7) := hs
    _ ≤ (n + 1) * (21525627000 * (n + 1) ^ 7) := Nat.mul_le_mul_right _ hlen
    _ = 21525627000 * (n + 1) ^ 8 := by
        rw [show (n + 1) ^ 8 = (n + 1) * (n + 1) ^ 7 from Nat.pow_succ']; ac_rfl


private theorem bits_ext_get {m : Nat} : ∀ {a b : Bits m},
    (∀ i : Fin m, a.get i = b.get i) → a = b
  | .nil, .nil, _ => rfl
  | .cons x xs, .cons y ys, h => by
    have h0 : x = y := h ⟨0, Nat.succ_pos _⟩
    have hrest : xs = ys := bits_ext_get (fun i => h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    rw [h0, hrest]

/-! ## Part 2: Range Embedding & Deferred-Measurement Step Decomposition -/

/-- Embed a gate on `m` wires into `M` wires at offset `off` (`off + m ≤ M`). -/
def embedRange {m : Nat} (off M : Nat) (h : off + m ≤ M) : QGate m → QGate M
  | .x t => .x ⟨off + t.val, by omega⟩
  | .cnot c t hne =>
    .cnot ⟨off + c.val, by omega⟩ ⟨off + t.val, by omega⟩
      (fun heq => hne (Fin.ext (by have := congrArg Fin.val heq; simp at this; omega)))
  | .toffoli c1 c2 t h1 h2 =>
    .toffoli ⟨off + c1.val, by omega⟩ ⟨off + c2.val, by omega⟩ ⟨off + t.val, by omega⟩
      (fun heq => h1 (Fin.ext (by have := congrArg Fin.val heq; simp at this; omega)))
      (fun heq => h2 (Fin.ext (by have := congrArg Fin.val heq; simp at this; omega)))
  | .h t => .h ⟨off + t.val, by omega⟩

theorem countH_embedRange {m : Nat} (off M : Nat) (h : off + m ≤ M) :
    ∀ gs : List (QGate m), countH (gs.map (embedRange off M h)) = countH gs
  | [] => rfl
  | g :: gs => by cases g <;> simp [embedRange, countH, isH, countH_embedRange off M h gs]

/-- Extract the `m`-bit slice starting at `off` from an `M`-bit vector. -/
def sliceBits {M : Nat} (off : Nat) : (m : Nat) → (off + m ≤ M) → Bits M → Bits m
  | 0, _, _ => .nil
  | m + 1, h, bs => .cons (bs.get ⟨off, by omega⟩) (sliceBits (off + 1) m (by omega) bs)

theorem sliceBits_get {M : Nat} : ∀ (off m : Nat) (h : off + m ≤ M) (bs : Bits M) (i : Fin m),
    (sliceBits off m h bs).get i = bs.get ⟨off + i.val, by omega⟩
  | _, 0, _, _, i => Fin.elim0 i
  | off, m + 1, h, bs, ⟨0, _⟩ => rfl
  | off, m + 1, h, bs, ⟨k + 1, hk⟩ => by
    simp only [sliceBits, Bits.get]
    rw [sliceBits_get (off + 1) m (by omega) bs ⟨k, Nat.lt_of_succ_lt_succ hk⟩]
    congr 1; apply Fin.ext; simp; omega

/-- Overwrite the `m`-bit slice starting at `off` in `bs : Bits M` with `ω : Bits m`. -/
def writeSlice {M : Nat} (off : Nat) : {m : Nat} → (off + m ≤ M) → Bits M → Bits m → Bits M
  | 0, _, bs, .nil => bs
  | m + 1, h, bs, .cons b rest =>
    writeSlice (off + 1) (by omega) (bs.set ⟨off, by omega⟩ b) rest

theorem writeSlice_get_in {M : Nat} : ∀ (off m : Nat) (h : off + m ≤ M)
    (bs : Bits M) (ω : Bits m) (i : Fin m),
    (writeSlice off h bs ω).get ⟨off + i.val, by omega⟩ = ω.get i
  | _, 0, _, _, _, i => Fin.elim0 i
  | off, m + 1, h, bs, .cons b rest, ⟨0, _⟩ => by
    simp only [writeSlice, Bits.get, Nat.add_zero]
    have hout : ∀ (off' m' : Nat) (h' : off' + m' ≤ M) (s : Bits M) (v : Bits m') (j : Fin M),
        j.val < off' → (writeSlice off' h' s v).get j = s.get j := by
      intro off' m'
      induction m' generalizing off' with
      | zero => intro _ s v j _; cases v; rfl
      | succ m' ih =>
        intro h' s v j hj
        cases v with
        | cons b' rest' =>
          simp only [writeSlice]
          rw [ih (off' + 1) (by omega) _ rest' j (by omega)]
          exact Bits.get_set_ne s (fun heq => by have := congrArg Fin.val heq; simp at this; omega) b'
    rw [hout (off + 1) m (by omega) _ rest ⟨off, by omega⟩ (by simp)]
    exact Bits.get_set_same bs ⟨off, by omega⟩ b
  | off, m + 1, h, bs, .cons b rest, ⟨k + 1, hk⟩ => by
    simp only [writeSlice, Bits.get]
    have hidx : (⟨off + (k + 1), by omega⟩ : Fin M) = ⟨(off + 1) + k, by omega⟩ := by
      apply Fin.ext; simp; omega
    rw [hidx]
    exact writeSlice_get_in (off + 1) m (by omega) _ rest ⟨k, Nat.lt_of_succ_lt_succ hk⟩

theorem writeSlice_get_out {M : Nat} : ∀ (off m : Nat) (h : off + m ≤ M)
    (bs : Bits M) (ω : Bits m) (j : Fin M),
    (j.val < off ∨ off + m ≤ j.val) → (writeSlice off h bs ω).get j = bs.get j
  | _, 0, _, _, .nil, _, _ => rfl
  | off, m + 1, h, bs, .cons b rest, j, hj => by
    simp only [writeSlice]
    rw [writeSlice_get_out (off + 1) m (by omega) _ rest j (by omega)]
    exact Bits.get_set_ne bs (fun heq => by have := congrArg Fin.val heq; simp at this; omega) b

theorem sliceBits_writeSlice {M : Nat} (off m : Nat) (h : off + m ≤ M) (bs : Bits M) (ω : Bits m) :
    sliceBits off m h (writeSlice off h bs ω) = ω := by
  apply bits_ext_get; intro i
  rw [sliceBits_get, writeSlice_get_in]

theorem writeSlice_sliceBits {M : Nat} (off m : Nat) (h : off + m ≤ M) (bs : Bits M) :
    writeSlice off h bs (sliceBits off m h bs) = bs := by
  apply bits_ext_get; intro j
  by_cases hin : off ≤ j.val ∧ j.val < off + m
  · have hidx : j = ⟨off + (⟨j.val - off, by omega⟩ : Fin m).val, by omega⟩ := by
      apply Fin.ext; simp; omega
    rw [hidx, writeSlice_get_in, sliceBits_get]
  · exact writeSlice_get_out off m h bs _ j (by omega)

/-- Predicate checking that `bs` agrees with `s0` on every wire outside `[off, off + m)`. -/
def agreesOutside {M : Nat} (off m : Nat) (s0 bs : Bits M) : Bool :=
  (List.finRange M).all (fun j => (off ≤ j.val && j.val < off + m) || (bs.get j == s0.get j))

theorem agreesOutside_iff {M : Nat} (off m : Nat) (s0 bs : Bits M) :
    agreesOutside off m s0 bs = true ↔
      ∀ j : Fin M, (j.val < off ∨ off + m ≤ j.val) → bs.get j = s0.get j := by
  unfold agreesOutside
  rw [List.all_eq_true]
  constructor
  · intro hall j hj
    have h := hall j (List.mem_finRange j)
    have hnot : (decide (off ≤ j.val) && decide (j.val < off + m)) = false := by
      rcases hj with h1 | h2
      · simp [show ¬ (off ≤ j.val) by omega]
      · simp [show ¬ (j.val < off + m) by omega]
    simp only [hnot, Bool.false_or, beq_iff_eq] at h
    exact h
  · intro h j _
    by_cases hin : off ≤ j.val ∧ j.val < off + m
    · simp [hin.1, hin.2]
    · simp [h j (by omega)]

theorem agreesOutside_set_in {M : Nat} (off m : Nat) (s0 bs : Bits M) (i : Fin m)
    (h : off + m ≤ M) (v : Bool) :
    agreesOutside off m s0 (bs.set ⟨off + i.val, by omega⟩ v) = agreesOutside off m s0 bs := by
  cases h1 : agreesOutside off m s0 bs
  · rw [Bool.eq_false_iff]; intro h2
    have h2' := (agreesOutside_iff off m s0 _).mp h2
    have : agreesOutside off m s0 bs = true := (agreesOutside_iff off m s0 bs).mpr (fun j hj => by
      have := h2' j hj
      rw [Bits.get_set_ne bs (fun heq => by
        have := congrArg Fin.val heq; simp at this; have := i.isLt; omega) v] at this
      exact this)
    rw [h1] at this; exact Bool.noConfusion this
  · rw [agreesOutside_iff]
    have h1' := (agreesOutside_iff off m s0 bs).mp h1
    intro j hj
    rw [Bits.get_set_ne bs (fun heq => by
      have := congrArg Fin.val heq; simp at this; have := i.isLt; omega) v]
    exact h1' j hj

theorem sliceBits_set_in {M : Nat} (off m : Nat) (h : off + m ≤ M) (bs : Bits M)
    (i : Fin m) (v : Bool) :
    sliceBits off m h (bs.set ⟨off + i.val, by omega⟩ v) = (sliceBits off m h bs).set i v := by
  apply bits_ext_get; intro k
  rw [sliceBits_get]
  by_cases hik : k = i
  · subst hik; rw [Bits.get_set_same, Bits.get_set_same]
  · have hne : (⟨off + i.val, by omega⟩ : Fin M) ≠ ⟨off + k.val, by omega⟩ := fun heq =>
      hik (Fin.ext (by have := congrArg Fin.val heq; simp at this; omega))
    rw [Bits.get_set_ne bs hne v, Bits.get_set_ne _ (Ne.symm hik) v, sliceBits_get]

theorem sliceBits_flip_in {M : Nat} (off m : Nat) (h : off + m ≤ M) (bs : Bits M) (i : Fin m) :
    sliceBits off m h (bs.flip ⟨off + i.val, by omega⟩) = (sliceBits off m h bs).flip i := by
  unfold Bits.flip
  rw [sliceBits_set_in, sliceBits_get]

theorem applyQGate_embedRange {m M : Nat} (off : Nat) (h : off + m ≤ M)
    (g : QGate m) (s0 : Bits M) (st_sub : QState m) (st : QState M)
    (hamp : ∀ bs, st.amp bs = if agreesOutside off m s0 bs then st_sub.amp (sliceBits off m h bs) else 0)
    (hhad : st.hadamards = st_sub.hadamards) :
    (∀ bs, (applyQGate (embedRange off M h g) st).amp bs =
      if agreesOutside off m s0 bs then (applyQGate g st_sub).amp (sliceBits off m h bs) else 0) ∧
    (applyQGate (embedRange off M h g) st).hadamards = (applyQGate g st_sub).hadamards := by
  cases g with
  | x t =>
    refine ⟨fun bs => ?_, hhad⟩
    simp only [embedRange, applyQGate]
    rw [hamp, show agreesOutside off m s0 (bs.flip ⟨off + t.val, by omega⟩) = agreesOutside off m s0 bs
          from agreesOutside_set_in off m s0 bs t h _,
        sliceBits_flip_in]
  | cnot c t hne =>
    refine ⟨fun bs => ?_, hhad⟩
    simp only [embedRange, applyQGate, ← sliceBits_get off m h bs c]
    cases (sliceBits off m h bs).get c
    · simp [hamp]
    · simp only [↓reduceIte]
      rw [hamp, show agreesOutside off m s0 (bs.flip ⟨off + t.val, by omega⟩) = agreesOutside off m s0 bs
            from agreesOutside_set_in off m s0 bs t h _,
          sliceBits_flip_in]
  | toffoli c1 c2 t h1 h2 =>
    refine ⟨fun bs => ?_, hhad⟩
    simp only [embedRange, applyQGate, ← sliceBits_get off m h bs c1, ← sliceBits_get off m h bs c2]
    cases (sliceBits off m h bs).get c1 && (sliceBits off m h bs).get c2
    · simp [hamp]
    · simp only [↓reduceIte]
      rw [hamp, show agreesOutside off m s0 (bs.flip ⟨off + t.val, by omega⟩) = agreesOutside off m s0 bs
            from agreesOutside_set_in off m s0 bs t h _,
          sliceBits_flip_in]
  | h t =>
    refine ⟨fun bs => ?_, by simp [embedRange, applyQGate, hhad]⟩
    simp only [embedRange, applyQGate, ← sliceBits_get off m h bs t]
    rw [hamp, hamp, agreesOutside_set_in off m s0 bs t h, agreesOutside_set_in off m s0 bs t h, sliceBits_set_in, sliceBits_set_in]
    cases agreesOutside off m s0 bs <;> cases (sliceBits off m h bs).get t <;> simp

theorem evalQGates_embedRange {m M : Nat} (off : Nat) (h : off + m ≤ M)
    (gs : List (QGate m)) (s0 : Bits M) :
    ∀ (st_sub : QState m) (st : QState M),
      (∀ bs, st.amp bs = if agreesOutside off m s0 bs then st_sub.amp (sliceBits off m h bs) else 0) →
      st.hadamards = st_sub.hadamards →
      (∀ bs, (evalQGates (gs.map (embedRange off M h)) st).amp bs =
        if agreesOutside off m s0 bs then (evalQGates gs st_sub).amp (sliceBits off m h bs) else 0) ∧
      (evalQGates (gs.map (embedRange off M h)) st).hadamards = (evalQGates gs st_sub).hadamards := by
  induction gs with
  | nil => intro st_sub st hamp hhad; exact ⟨hamp, hhad⟩
  | cons g rest ih =>
    intro st_sub st hamp hhad
    simp only [List.map_cons, evalQGates_cons]
    have hstep := applyQGate_embedRange off h g s0 st_sub st hamp hhad
    exact ih (applyQGate g st_sub) (applyQGate (embedRange off M h g) st) hstep.1 hstep.2

theorem evalQGates_embedRange_basis {m M : Nat} (off : Nat) (h : off + m ≤ M)
    (gs : List (QGate m)) (s0 : Bits M) :
    (∀ bs, (evalQGates (gs.map (embedRange off M h)) (basisState s0)).amp bs =
      if agreesOutside off m s0 bs then
        (evalQGates gs (basisState (sliceBits off m h s0))).amp (sliceBits off m h bs)
      else 0) ∧
    (evalQGates (gs.map (embedRange off M h)) (basisState s0)).hadamards =
      (evalQGates gs (basisState (sliceBits off m h s0))).hadamards := by
  apply evalQGates_embedRange off h gs s0 (basisState (sliceBits off m h s0)) (basisState s0)
  · intro bs
    simp only [basisState]
    by_cases heq : bs = s0
    · subst heq
      have ha : agreesOutside off m bs bs = true :=
        (agreesOutside_iff off m bs bs).mpr (fun _ _ => rfl)
      simp [ha]
    · by_cases ha : agreesOutside off m s0 bs = true
      · simp only [heq, ↓reduceIte, ha]
        have hne : sliceBits off m h bs ≠ sliceBits off m h s0 := by
          intro hsb
          apply heq
          apply bits_ext_get; intro j
          by_cases hin : off ≤ j.val ∧ j.val < off + m
          · have := congrArg (fun v => v.get ⟨j.val - off, by omega⟩) hsb
            rw [sliceBits_get, sliceBits_get] at this
            simpa [show (⟨off + (j.val - off), by omega⟩ : Fin M) = j from
              Fin.ext (by simp; omega)] using this
          · exact (agreesOutside_iff off m s0 bs).mp ha j (by omega)
        simp [hne]
      · simp [heq, ha]
  · rfl

/-- Scale a `QState`'s amplitudes by an integer `c`. -/
def scaleState {M : Nat} (c : Int) (st : QState M) : QState M where
  amp := fun bs => c * st.amp bs
  hadamards := st.hadamards

theorem applyQGate_scaleState {M : Nat} (g : QGate M) (c : Int) (st : QState M) :
    applyQGate g (scaleState c st) = scaleState c (applyQGate g st) := by
  cases g with
  | x t => rfl
  | cnot c' t h =>
    apply QState.ext'
    · intro bs; simp only [applyQGate, scaleState]; split <;> rfl
    · rfl
  | toffoli c1 c2 t h1 h2 =>
    apply QState.ext'
    · intro bs; simp only [applyQGate, scaleState]; split <;> rfl
    · rfl
  | h t =>
    apply QState.ext'
    · intro bs
      simp only [applyQGate, scaleState]
      split
      · exact (Int.mul_sub c _ _).symm
      · exact (Int.mul_add c _ _).symm
    · rfl

theorem evalQGates_scaleState {M : Nat} : ∀ (gs : List (QGate M)) (c : Int) (st : QState M),
    evalQGates gs (scaleState c st) = scaleState c (evalQGates gs st)
  | [], _, _ => rfl
  | g :: gs, c, st => by
    simp only [evalQGates_cons, applyQGate_scaleState, evalQGates_scaleState gs c]

theorem acceptWeight_scaleState {M : Nat} (c : Int) (st : QState M) (out : Fin M) :
    acceptWeight (scaleState c st) out = c.natAbs ^ 2 * acceptWeight st out := by
  unfold acceptWeight scaleState
  rw [← sumOver_mul_left]
  congr 1; funext bs
  split
  · rw [Int.natAbs_mul, Nat.mul_pow]
  · simp

/-- Predicate selecting basis states whose slice `[off, off + m)` equals `ω`. -/
def sliceEq {M m : Nat} (off : Nat) (h : off + m ≤ M) (ω : Bits m) (bs : Bits M) : Bool :=
  decide (sliceBits off m h bs = ω)

/-- A gate list `gs` has no target inside `[off, off + m)`. -/
def NoTargetIn {M : Nat} (off m : Nat) (gs : List (QGate M)) : Prop :=
  ∀ g ∈ gs, (qGateTarget g).val < off ∨ off + m ≤ (qGateTarget g).val

private theorem wireIndep_sliceEq {M m : Nat} (off : Nat) (h : off + m ≤ M) (ω : Bits m)
    (t : Fin M) (ht : t.val < off ∨ off + m ≤ t.val) :
    WireIndep (sliceEq off h ω) t := by
  intro bs v
  unfold sliceEq
  have hsb : sliceBits off m h (bs.set t v) = sliceBits off m h bs := by
    apply bits_ext_get; intro i
    rw [sliceBits_get, sliceBits_get]
    exact Bits.get_set_ne bs (fun heq => by
      have := congrArg Fin.val heq; simp at this; have := i.isLt; omega) v
  rw [hsb]

private theorem respects_sliceEq {M m : Nat} (off : Nat) (h : off + m ≤ M) (ω : Bits m)
    {gs : List (QGate M)} (hnt : NoTargetIn off m gs) :
    Respects gs (sliceEq off h ω) := by
  intro g hg
  have ht := hnt g hg
  cases g with
  | x t => exact wireIndep_sliceEq off h ω t ht
  | cnot _ t _ => exact wireIndep_sliceEq off h ω t ht
  | toffoli _ _ t _ _ => exact wireIndep_sliceEq off h ω t ht
  | h t => exact wireIndep_sliceEq off h ω t ht


theorem sumOver_add : ∀ (m : Nat) (f g : Bits m → Nat),
    sumOver m (fun x => f x + g x) = sumOver m f + sumOver m g
  | 0, _, _ => rfl
  | m + 1, f, g => by
    simp only [sumOver, sumOver_add m]
    omega

theorem sumOver_swap : ∀ (m1 m2 : Nat) (F : Bits m1 → Bits m2 → Nat),
    sumOver m1 (fun x => sumOver m2 (fun y => F x y)) =
      sumOver m2 (fun y => sumOver m1 (fun x => F x y))
  | 0, _, _ => rfl
  | m1 + 1, m2, F => by
    simp only [sumOver]
    rw [sumOver_swap m1 m2 (fun x y => F (.cons false x) y),
        sumOver_swap m1 m2 (fun x y => F (.cons true x) y),
        ← sumOver_add m2]

theorem sumOver_ite_eq_val : ∀ (m : Nat) (v : Bits m) (c : Nat),
    sumOver m (fun ω => if v = ω then c else 0) = c
  | 0, .nil, _ => by simp [sumOver]
  | m + 1, .cons b rest, c => by
    cases b
    · simp only [sumOver, Bits.cons.injEq, true_and, Bool.false_eq_true, false_and, ↓reduceIte]
      rw [sumOver_ite_eq_val m rest c]
      have h0 : ∀ (k : Nat), sumOver k (fun _ => 0) = 0 := by
        intro k; induction k with
        | zero => rfl
        | succ k ih => simp [sumOver, ih]
      rw [h0 m, Nat.add_zero]
    · simp only [sumOver, Bits.cons.injEq, Bool.true_eq_false, false_and, true_and, ↓reduceIte]
      rw [sumOver_ite_eq_val m rest c]
      have h0 : ∀ (k : Nat), sumOver k (fun _ => 0) = 0 := by
        intro k; induction k with
        | zero => rfl
        | succ k ih => simp [sumOver, ih]
      rw [h0 m, Nat.zero_add]

theorem evalQGates_amp_indep_had {M : Nat} : ∀ (gs : List (QGate M)) (a : Bits M → Int) (h1 h2 : Nat),
    (evalQGates gs { amp := a, hadamards := h1 }).amp =
      (evalQGates gs { amp := a, hadamards := h2 }).amp
  | [], _, _, _ => rfl
  | g :: gs, a, h1, h2 => by
    simp only [evalQGates_cons]
    cases g with
    | x t => exact evalQGates_amp_indep_had gs _ h1 h2
    | cnot c t h => exact evalQGates_amp_indep_had gs _ h1 h2
    | toffoli c1 c2 t h1' h2' => exact evalQGates_amp_indep_had gs _ h1 h2
    | h t => exact evalQGates_amp_indep_had gs _ (h1 + 1) (h2 + 1)

/-- **PROVED (Master Deferred-Measurement Step Decomposition).**
    Running an embedded quantum subcircuit `gs_Q` on slice `[off, off + m)` from basis state `s0`,
    followed by any tail circuit `gs_tail` that has no target inside `[off, off + m)`, produces
    exact acceptance weight equal to the weighted sum over all outcomes `ω : Bits m` of the
    tail acceptance weight starting from `writeSlice off h s0 ω`. -/
theorem acceptWeight_step_decomp {m M : Nat} (off : Nat) (h : off + m ≤ M)
    (gs_Q : List (QGate m)) (gs_tail : List (QGate M))
    (hnt : NoTargetIn off m gs_tail) (s0 : Bits M) (out : Fin M) :
    acceptWeight (evalQGates gs_tail (evalQGates (gs_Q.map (embedRange off M h)) (basisState s0))) out =
      sumOver m (fun ω =>
        ((evalQGates gs_Q (basisState (sliceBits off m h s0))).amp ω).natAbs ^ 2 *
        acceptWeight (evalQGates gs_tail (basisState (writeSlice off h s0 ω))) out) := by
  set st1 := evalQGates (gs_Q.map (embedRange off M h)) (basisState s0)
  set stQ := evalQGates gs_Q (basisState (sliceBits off m h s0))
  set stFin := evalQGates gs_tail st1
  have hpart : acceptWeight stFin out =
      sumOver m (fun ω => acceptWeight (proj (sliceEq off h ω) stFin) out) := by
    unfold acceptWeight
    have hpt : (fun bs : Bits M => if bs.get out then (stFin.amp bs).natAbs ^ 2 else 0) =
        (fun bs : Bits M => sumOver m (fun ω =>
          if sliceBits off m h bs = ω then
            (if bs.get out then (stFin.amp bs).natAbs ^ 2 else 0)
          else 0)) := by
      funext bs
      exact (sumOver_ite_eq_val m (sliceBits off m h bs) _).symm
    rw [hpt, sumOver_swap]
    congr 1; funext ω; congr 1; funext bs
    unfold proj sliceEq
    by_cases hω : sliceBits off m h bs = ω
    · simp [hω]
    · simp [hω]
  rw [hpart]
  congr 1; funext ω
  have hproj_comm : proj (sliceEq off h ω) (evalQGates gs_tail st1) =
      evalQGates gs_tail (proj (sliceEq off h ω) st1) :=
    (evalQGates_proj gs_tail (sliceEq off h ω) (respects_sliceEq off h ω hnt) st1).symm
  rw [hproj_comm]
  have hproj_amp : (proj (sliceEq off h ω) st1).amp =
      (scaleState (stQ.amp ω) (basisState (writeSlice off h s0 ω))).amp := by
    funext bs
    unfold proj sliceEq scaleState basisState
    have hemb := (evalQGates_embedRange_basis off h gs_Q s0).1 bs
    show (if decide (sliceBits off m h bs = ω) = true then st1.amp bs else 0) =
      stQ.amp ω * (if bs = writeSlice off h s0 ω then 1 else 0)
    rw [hemb]
    by_cases hω : sliceBits off m h bs = ω
    · simp only [hω, decide_true, ↓reduceIte]
      by_cases hag : agreesOutside off m s0 bs = true
      · simp only [hag, ↓reduceIte]
        have hbs : bs = writeSlice off h s0 ω := by
          apply bits_ext_get; intro j
          by_cases hin : off ≤ j.val ∧ j.val < off + m
          · have hj : j = ⟨off + (⟨j.val - off, by omega⟩ : Fin m).val, by omega⟩ := by
              apply Fin.ext; simp; omega
            rw [hj, writeSlice_get_in, ← hω, sliceBits_get]
          · rw [writeSlice_get_out off m h s0 ω j (by omega)]
            exact (agreesOutside_iff off m s0 bs).mp hag j (by omega)
        simp [hbs]; rfl
      · simp only [hag, Bool.false_eq_true, ↓reduceIte]
        have hne : bs ≠ writeSlice off h s0 ω := by
          intro hbs; subst hbs
          have : agreesOutside off m s0 (writeSlice off h s0 ω) = true :=
            (agreesOutside_iff off m s0 _).mpr (fun j hj => writeSlice_get_out off m h s0 ω j hj)
          rw [this] at hag; exact hag rfl
        simp [hne]
    · simp only [hω, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hne : bs ≠ writeSlice off h s0 ω := by
        intro hbs; subst hbs
        exact hω (sliceBits_writeSlice off m h s0 ω)
      simp [hne]
  have hfin_amp : (evalQGates gs_tail (proj (sliceEq off h ω) st1)).amp =
      (evalQGates gs_tail (scaleState (stQ.amp ω) (basisState (writeSlice off h s0 ω)))).amp := by
    have h1 : proj (sliceEq off h ω) st1 =
        { amp := (scaleState (stQ.amp ω) (basisState (writeSlice off h s0 ω))).amp
          hadamards := (proj (sliceEq off h ω) st1).hadamards } :=
      QState.ext' (congrFun hproj_amp) rfl
    rw [h1]
    exact evalQGates_amp_indep_had gs_tail _ _ _
  have hacc_eq : acceptWeight (evalQGates gs_tail (proj (sliceEq off h ω) st1)) out =
      acceptWeight (evalQGates gs_tail (scaleState (stQ.amp ω) (basisState (writeSlice off h s0 ω)))) out := by
    unfold acceptWeight; rw [hfin_amp]
  rw [hacc_eq, evalQGates_scaleState, acceptWeight_scaleState]

theorem countH_compile (M : Nat) (L : List AG) : countH (compile M L) = 0 := by
  have hf : HFree (compile M L) := hfree_compile M L
  generalize hgs : compile M L = gs at hf ⊢
  clear hgs
  induction gs with
  | nil => rfl
  | cons g rest ih =>
    have hg : isH g = false := hf g List.mem_cons_self
    cases g with
    | x _ => simp [countH, isH]; exact ih (fun g' h' => hf g' (List.mem_cons_of_mem _ h'))
    | cnot _ _ _ => simp [countH, isH]; exact ih (fun g' h' => hf g' (List.mem_cons_of_mem _ h'))
    | toffoli _ _ _ _ _ => simp [countH, isH]; exact ih (fun g' h' => hf g' (List.mem_cons_of_mem _ h'))
    | h _ => simp [isH] at hg


/-- Evaluating a compiled `AG` program on a computational basis state produces the basis state
    of `forward (compile M L) s` with `0` Hadamards. -/
private theorem evalQGates_hfree_basis {M : Nat} : ∀ (gs : List (QGate M)), HFree gs →
    ∀ (s : Bits M), evalQGates gs (basisState s) = basisState (forward gs s)
  | [], _, _ => rfl
  | g :: gs, hf, s => by
    have hg : isH g = false := hf g List.mem_cons_self
    have hrest : HFree gs := fun g' h' => hf g' (List.mem_cons_of_mem _ h')
    simp only [evalQGates_cons, forward, List.foldl_cons]
    have h1 : applyQGate g (basisState s) = basisState (gbit g s) := by
      cases g with
      | x t => exact applyQGate_x_basisState t s
      | toffoli c1 c2 t h1 h2 => exact applyQGate_toffoli_basisState c1 c2 t h1 h2 s
      | cnot c t hne =>
        apply QState.ext'
        · intro bs
          simp only [applyQGate, basisState, gbit]
          by_cases hc : bs.get c = true
          · by_cases hsc : s.get c = true
            · have hiff : bs.flip t = s ↔ bs = s.flip t :=
                ⟨fun h => by rw [← h, Bits.flip_flip], fun h => by rw [h, Bits.flip_flip]⟩
              simp [hc, hsc, hiff]
            · have hne1 : bs.flip t ≠ s := fun heq => by
                have := congrArg (fun v => v.get c) heq
                rw [Bits.flip, Bits.get_set_ne bs (Ne.symm hne)] at this
                rw [hc] at this; exact hsc this.symm
              have hne2 : bs ≠ s := fun heq => by subst heq; exact hsc hc
              simp [hc, hsc, hne1, hne2]
          · by_cases hsc : s.get c = true
            · have hne2 : bs ≠ s.flip t := fun heq => by
                have := congrArg (fun v => v.get c) heq
                rw [Bits.flip, Bits.get_set_ne s (Ne.symm hne)] at this
                rw [hsc] at this; exact hc this
              have hne1 : bs ≠ s := fun heq => by subst heq; exact hc hsc
              simp [hc, hsc, hne1, hne2]
            · simp [hc, hsc]
        · rfl
      | h _ => simp [isH] at hg
    rw [h1]
    exact evalQGates_hfree_basis gs hrest (gbit g s)

theorem evalQGates_compile_basis {M : Nat} (L : List AG) (s : Bits M) :
    evalQGates (compile M L) (basisState s) = basisState (forward (compile M L) s) :=
  evalQGates_hfree_basis (compile M L) (hfree_compile M L) s

theorem noTargetIn_compile {M : Nat} (off m : Nat) (L : List AG)
    (hw : WritesIn (fun i => i < off ∨ off + m ≤ i) L) :
    NoTargetIn off m (compile M L) := by
  intro q hq
  simp only [compile, List.mem_flatMap] at hq
  obtain ⟨g, hg, hq⟩ := hq
  have hwt := hw g hg
  cases g with
  | x t =>
    simp only [AG.toQ] at hq; split at hq <;> simp at hq; subst hq; exact hwt
  | cx c t =>
    simp only [AG.toQ] at hq; split at hq <;> simp at hq; subst hq; exact hwt
  | ccx a b t =>
    simp only [AG.toQ] at hq; split at hq <;> simp at hq; subst hq; exact hwt

theorem noTargetIn_append {M : Nat} (off m : Nat) {a b : List (QGate M)}
    (ha : NoTargetIn off m a) (hb : NoTargetIn off m b) :
    NoTargetIn off m (a ++ b) := by
  intro g hg
  rcases List.mem_append.mp hg with h | h
  · exact ha g h
  · exact hb g h

theorem noTargetIn_embedRange {m M : Nat} (off1 m1 off2 : Nat) (h2 : off2 + m ≤ M)
    (hdisj : off2 + m ≤ off1 ∨ off1 + m1 ≤ off2) (gs : List (QGate m)) :
    NoTargetIn off1 m1 (gs.map (embedRange off2 M h2)) := by
  intro q hq
  obtain ⟨g, _, rfl⟩ := List.mem_map.mp hq
  cases g with
  | x t => simp only [embedRange, qGateTarget]; have := t.isLt; omega
  | cnot _ t _ => simp only [embedRange, qGateTarget]; have := t.isLt; omega
  | toffoli _ _ t _ _ => simp only [embedRange, qGateTarget]; have := t.isLt; omega
  | h t => simp only [embedRange, qGateTarget]; have := t.isLt; omega



/-! ### Part 1b: Basis extraction, `roundOracleInitBits`, and per-round factoring bound -/

/-- Explicit basis bits of `baseSelectInitNA M w' n_sched`. -/
def baseSelectInitBitsNA (M w' n_sched : Nat) : Bits ((w' + kIC w') + 1 + 1 + n_sched) :=
  forward (loadNrLifted M w' n_sched) (initBasisBits w' n_sched 0)

theorem baseSelectInitNA_eq_basisState (M w' n_sched : Nat) :
    baseSelectInitNA M w' n_sched = basisState (baseSelectInitBitsNA M w' n_sched) := by
  unfold baseSelectInitNA baseSelectInitBitsNA
  have h0 : baseSelectInit w' n_sched = basisState (initBasisBits w' n_sched 0) := by
    apply QState.ext'
    · intro bs; exact inputK_basis_amp w' n_sched 0 bs
    · have hpad : ∀ (k m : Nat) (st : QState m), (padState k st).hadamards = st.hadamards := by
        intro k; induction k with
        | zero => intro _ _; rfl
        | succ k ih => intro m st; simp [padState, RealEnc.encode]
      unfold baseSelectInit inputK
      rw [hpad]; rfl
  rw [h0]
  exact evalQGates_hfree_basis (loadNrLifted M w' n_sched) (loadNrLifted_hfree M w' n_sched) _

/-- Pack `K` copies of a basis vector `s : Bits m` into `Bits (m * K)`. -/
def packBits {m : Nat} (s : Bits m) : (K : Nat) → Bits (m * K)
  | 0 => .nil
  | K + 1 => padBits m s (packBits s K)

theorem packState_basisState {m : Nat} (s : Bits m) :
    ∀ K, packState (basisState s) K = basisState (packBits s K)
  | 0 => by
    apply QState.ext'
    · intro bs; cases bs; rfl
    · rfl
  | K + 1 => by
    show tensorQ (basisState s) (packState (basisState s) K) = basisState (padBits m s (packBits s K))
    rw [packState_basisState s K]
    apply QState.ext'
    · intro bs
      simp only [tensorQ, basisState]
      have hiff : (bitsTake m bs = s ∧ bitsDrop m bs = packBits s K) ↔
          bs = padBits m s (packBits s K) := by
        constructor
        · rintro ⟨h1, h2⟩
          rw [← padBits_take_drop m bs, h1, h2]
        · intro h; subst h
          exact ⟨bitsTake_padBits m s _, bitsDrop_padBits m s _⟩
      by_cases h1 : bitsTake m bs = s
      · by_cases h2 : bitsDrop m bs = packBits s K
        · have heq := hiff.mp ⟨h1, h2⟩
          rw [h1, h2, heq]; simp
        · have hne : bs ≠ padBits m s (packBits s K) := fun heq => h2 (hiff.mpr heq).2
          simp [h1, h2, hne]
      · have hne : bs ≠ padBits m s (packBits s K) := fun heq => h1 (hiff.mpr heq).1
        simp [h1, hne]
    · rfl

/-- Explicit basis bits of `blockInitR M n w'`. -/
def blockInitBitsR (M n w' : Nat) : Bits (blockWiresR n w') :=
  packBits (baseSelectInitBitsNA M w' (kitSched (sweepS n) (sweepL w')).length) (sweepKR n w')

theorem blockInitR_eq_basisState (M n w' : Nat) :
    blockInitR M n w' = basisState (blockInitBitsR M n w') := by
  unfold blockInitR kRunInitNA blockInitBitsR
  rw [baseSelectInitNA_eq_basisState, packState_basisState]

/-- Explicit basis bits of `sweepInitR M n ws`. -/
def sweepInitBitsR (M n : Nat) : (ws : List Nat) → Bits (sweepWiresR n ws)
  | [] => .nil
  | w' :: ws => padBits (blockWiresR n w') (blockInitBitsR M n w') (sweepInitBitsR M n ws)

theorem sweepInitR_eq_basisState (M n : Nat) : ∀ ws : List Nat,
    sweepInitR M n ws = basisState (sweepInitBitsR M n ws)
  | [] => by
    apply QState.ext'
    · intro bs; cases bs; rfl
    · rfl
  | w' :: ws => by
    show tensorQ (blockInitR M n w') (sweepInitR M n ws) =
      basisState (padBits (blockWiresR n w') (blockInitBitsR M n w') (sweepInitBitsR M n ws))
    rw [blockInitR_eq_basisState, sweepInitR_eq_basisState M n ws]
    apply QState.ext'
    · intro bs
      simp only [tensorQ, basisState]
      have hiff : (bitsTake (blockWiresR n w') bs = blockInitBitsR M n w' ∧
          bitsDrop (blockWiresR n w') bs = sweepInitBitsR M n ws) ↔
          bs = padBits (blockWiresR n w') (blockInitBitsR M n w') (sweepInitBitsR M n ws) := by
        constructor
        · rintro ⟨h1, h2⟩; rw [← padBits_take_drop (blockWiresR n w') bs, h1, h2]
        · intro h; subst h; exact ⟨bitsTake_padBits _ _ _, bitsDrop_padBits _ _ _⟩
      by_cases h1 : bitsTake (blockWiresR n w') bs = blockInitBitsR M n w'
      · by_cases h2 : bitsDrop (blockWiresR n w') bs = sweepInitBitsR M n ws
        · have heq := hiff.mp ⟨h1, h2⟩; rw [h1, h2, heq]; simp
        · have hne : bs ≠ _ := fun heq => h2 (hiff.mpr heq).2; simp [h1, h2, hne]
      · have hne : bs ≠ _ := fun heq => h1 (hiff.mpr heq).1; simp [h1, hne]
    · rfl

/-- Explicit basis bits of `roundOracleInit M n`. -/
def roundOracleInitBits (M n : Nat) : Bits (roundOracleWires n) :=
  sweepInitBitsR M n (candWidthsHalf n)

theorem roundOracleInit_eq_basisState (M n : Nat) :
    roundOracleInit M n = basisState (roundOracleInitBits M n) :=
  sweepInitR_eq_basisState M n (candWidthsHalf n)

/-- Extract `(a, os)` from a single copy's basis state. -/
def extractCopy (w' L S : Nat) (cpy : Bits (step1WiresNA w' L S)) : Nat × List Bool :=
  let n_sched := (kitSched S L).length
  (val (envOf cpy) (n_sched + 1 + icAb w') w', readBits (envOf cpy) 0 n_sched)

/-- Extract the list of `K` `(a, os)` pairs from a width-`w'` block's basis state. -/
def extractBlock (w' L S : Nat) : (K : Nat) → Bits (step1WiresNA w' L S * K) → List (Nat × List Bool)
  | 0, _ => []
  | K + 1, bs =>
    extractCopy w' L S (bitsTake (step1WiresNA w' L S) bs) ::
      extractBlock w' L S K (bitsDrop (step1WiresNA w' L S) bs)

/-- Extract all `(w', a, os)` triples across all blocks in `ws`. -/
def extractSweep (n : Nat) : (ws : List Nat) → Bits (sweepWiresR n ws) → List (Nat × Nat × List Bool)
  | [], _ => []
  | w' :: ws, bs =>
    (extractBlock w' (sweepL w') (sweepS n) (sweepKR n w') (bitsTake (blockWiresR n w') bs)).map
        (fun p => (w', p.1, p.2)) ++
      extractSweep n ws (bitsDrop (blockWiresR n w') bs)

private theorem val_envOf_inBranchA_iff (w' n_sched a : Nat) (ha : a < 2 ^ w')
    (bs : Bits ((w' + kIC w') + 1 + 1 + n_sched)) :
    val (envOf bs) (n_sched + 1 + icAb w') w' = a ↔ inBranchA w' n_sched a bs := by
  have hbit : ∀ t : Fin w', envOf bs (n_sched + 1 + icAb w' + t.val) = bs.get (aWire w' n_sched t) := by
    intro t
    have hlt : n_sched + 1 + icAb w' + t.val < (w' + kIC w') + 1 + 1 + n_sched := by
      have := t.isLt; unfold icAb kIC; omega
    simp [envOf, hlt, aWire]
  constructor
  · intro hval t
    rw [← hbit t, ← hval]
    have hnat : ∀ (m b k : Nat) (σ : Asg), k < m → natBit (val σ b m) k = σ (b + k) := by
      intro m; induction m with
      | zero => intro _ _ _ hk; omega
      | succ m ih =>
        intro b k σ hk
        cases k with
        | zero =>
          simp only [natBit, Nat.pow_zero, Nat.div_one, Nat.add_zero, val]
          rw [Nat.add_mul_mod_self_left]
          cases σ b <;> decide
        | succ k' =>
          have hdiv : val σ b (m + 1) / 2 = val σ (b + 1) m := by
            simp only [val]; cases σ b <;> simp <;> omega
          unfold natBit
          rw [Nat.pow_succ, Nat.mul_comm (2 ^ k') 2, ← Nat.div_div_eq_div_mul, hdiv]
          have := ih (b + 1) k' σ (by omega)
          rw [show b + 1 + k' = b + (k' + 1) by omega] at this
          exact this
    exact (hnat w' (n_sched + 1 + icAb w') t.val (envOf bs) t.isLt).symm
  · intro hbr
    have hrec : ∀ (m b v : Nat) (σ : Asg), v < 2 ^ m →
        (∀ k, k < m → σ (b + k) = natBit v k) → val σ b m = v := by
      intro m; induction m with
      | zero => intro _ v _ hv _; simp [val] at hv ⊢; omega
      | succ m ih =>
        intro b v σ hv hbits
        simp only [val]
        have h0 := hbits 0 (Nat.succ_pos _)
        simp only [Nat.add_zero, natBit, Nat.pow_zero, Nat.div_one] at h0
        have hhi : val σ (b + 1) m = v / 2 := by
          apply ih (b + 1) (v / 2) σ (by rw [Nat.pow_succ] at hv; omega)
          intro k hk
          have := hbits (k + 1) (by omega)
          rw [show b + (k + 1) = b + 1 + k by omega] at this
          rw [this]; unfold natBit
          rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, ← Nat.div_div_eq_div_mul]
        rw [hhi, h0]
        cases hmod : (v % 2 == 1)
        · simp at hmod ⊢; omega
        · simp at hmod ⊢; omega
    exact hrec w' (n_sched + 1 + icAb w') a (envOf bs) ha
      (fun k hk => by rw [hbit ⟨k, hk⟩]; exact hbr ⟨k, hk⟩)

private theorem sumOver_prefix_match {k : Nat} : ∀ (n : Nat) (os : List Bool) (F : Bits (k + n) → Nat),
    os.length = n →
    sumOver (k + n) (fun bs => if readBits (envOf bs) 0 n = os then F bs else 0) =
      sumOver k (fun x => F (withPrefix os n x))
  | 0, [], F, _ => by
    have : ∀ bs : Bits k, readBits (envOf bs) 0 0 = [] := fun _ => rfl
    simp [this, withPrefix]
  | n + 1, o :: os, F, hlen => by
    simp only [List.length_cons] at hlen
    have hstep : ∀ (b : Bool) (rest : Bits (k + n)),
        readBits (envOf (Bits.cons b rest)) 0 (n + 1) = b :: readBits (envOf rest) 0 n := by
      intro b rest
      have h1 : readBits (envOf (Bits.cons b rest)) 0 (n + 1) =
          envOf (Bits.cons b rest) 0 :: readBits (envOf (Bits.cons b rest)) 1 n := rfl
      rw [h1]
      congr 1
      have hsh : ∀ (off m : Nat),
          readBits (envOf (Bits.cons b rest)) (off + 1) m = readBits (envOf rest) off m := by
        intro off m; induction m generalizing off with
        | zero => rfl
        | succ m ih =>
          simp only [readBits]
          congr 1
          · unfold envOf
            by_cases hlt : off < k + n
            · have hlt2 : off + 1 < k + n + 1 := by omega
              simp only [hlt, hlt2, ↓reduceDIte]; rfl
            · have hlt2 : ¬ (off + 1 < k + n + 1) := by omega
              simp only [hlt, hlt2, ↓reduceDIte]
          · exact ih (off + 1)
      exact hsh 0 n
    simp only [sumOver, hstep, List.cons.injEq]
    have h0 : ∀ (m : Nat), sumOver m (fun _ => 0) = 0 := by
      intro m; induction m with
      | zero => rfl
      | succ m ih => simp [sumOver, ih]
    cases o
    · simp only [true_and, Bool.true_eq_false, false_and, ↓reduceIte, h0, Nat.add_zero]
      exact sumOver_prefix_match n os (fun rest => F (.cons false rest)) (by omega)
    · simp only [Bool.false_eq_true, false_and, true_and, ↓reduceIte, h0, Nat.zero_add]
      exact sumOver_prefix_match n os (fun rest => F (.cons true rest)) (by omega)

theorem kJointWeightL_eq_sumOver_extractBlock (w' L S : Nat) :
    ∀ (K : Nat) (runs : List (Nat × List Bool)) (st : QState (step1WiresNA w' L S * K)),
      runs.length = K →
      (∀ r ∈ runs, r.1 < 2 ^ w' ∧ r.2.length = (kitSched S L).length) →
      kJointWeightL w' L S K runs st =
        sumOver (step1WiresNA w' L S * K) (fun bs =>
          if extractBlock w' L S K bs = runs then (st.amp bs).natAbs ^ 2 else 0)
  | 0, [], st, _, _ => by simp [kJointWeightL, extractBlock, sumOver]
  | K + 1, (a, os) :: runs, st, hlen, hvalid => by
    have ha : a < 2 ^ w' := (hvalid (a, os) List.mem_cons_self).1
    have hos : os.length = (kitSched S L).length := (hvalid (a, os) List.mem_cons_self).2
    have hrest_len : runs.length = K := by simp at hlen; exact hlen
    have hrest_val : ∀ r ∈ runs, r.1 < 2 ^ w' ∧ r.2.length = (kitSched S L).length :=
      fun r hr => hvalid r (List.mem_cons_of_mem _ hr)
    have hsplit : ∀ (m1 m2 : Nat) (F : Bits (m2 + m1) → Nat),
        sumOver (m2 + m1) F = sumOver m1 (fun xs => sumOver m2 (fun ys => F (padBits m1 xs ys))) := by
      intro m1 m2; induction m1 with
      | zero => intro F; simp [sumOver, padBits]
      | succ m1 ih =>
        intro F
        show sumOver (m2 + m1) (fun bs => F (.cons false bs)) +
             sumOver (m2 + m1) (fun bs => F (.cons true bs)) =
          sumOver m1 (fun xs => sumOver m2 (fun ys => F (.cons false (padBits m1 xs ys)))) +
          sumOver m1 (fun xs => sumOver m2 (fun ys => F (.cons true (padBits m1 xs ys))))
        rw [ih (fun bs => F (.cons false bs)), ih (fun bs => F (.cons true bs))]
    show kJointWeightL w' L S (K + 1) ((a, os) :: runs) st =
      sumOver (step1WiresNA w' L S * K + step1WiresNA w' L S) _
    rw [hsplit (step1WiresNA w' L S) (step1WiresNA w' L S * K)]
    have hinner : (fun xs : Bits (step1WiresNA w' L S) =>
        sumOver (step1WiresNA w' L S * K) (fun ys =>
          if extractBlock w' L S (K + 1) (padBits (step1WiresNA w' L S) xs ys) = (a, os) :: runs then
            (st.amp (padBits (step1WiresNA w' L S) xs ys)).natAbs ^ 2
          else 0)) =
        (fun xs : Bits (step1WiresNA w' L S) =>
          if extractCopy w' L S xs = (a, os) then
            kJointWeightL w' L S K runs
              { amp := fun r => st.amp (padBits (step1WiresNA w' L S) xs r), hadamards := st.hadamards }
          else 0) := by
      funext xs
      have hsimp : (fun ys =>
          if extractBlock w' L S (K + 1) (padBits (step1WiresNA w' L S) xs ys) = (a, os) :: runs then
            (st.amp (padBits (step1WiresNA w' L S) xs ys)).natAbs ^ 2
          else 0) =
          (fun ys =>
            if extractCopy w' L S xs = (a, os) then
              (if extractBlock w' L S K ys = runs then
                (st.amp (padBits (step1WiresNA w' L S) xs ys)).natAbs ^ 2
              else 0)
            else 0) := by
        funext ys
        change (if extractCopy w' L S (bitsTake (step1WiresNA w' L S) (padBits (step1WiresNA w' L S) xs ys)) ::
              extractBlock w' L S K (bitsDrop (step1WiresNA w' L S) (padBits (step1WiresNA w' L S) xs ys)) =
              (a, os) :: runs then
            (st.amp (padBits (step1WiresNA w' L S) xs ys)).natAbs ^ 2 else 0) = _
        rw [bitsTake_padBits, bitsDrop_padBits]
        simp only [List.cons.injEq]
        by_cases h1 : extractCopy w' L S xs = (a, os) <;> simp [h1]
      refine Eq.trans (congrArg (sumOver (step1WiresNA w' L S * K)) hsimp) ?_
      by_cases h1 : extractCopy w' L S xs = (a, os)
      · simp only [h1, ↓reduceIte]
        exact (kJointWeightL_eq_sumOver_extractBlock w' L S K runs
          { amp := fun r => st.amp (padBits (step1WiresNA w' L S) xs r), hadamards := st.hadamards }
          hrest_len hrest_val).symm
      · simp only [h1, ↓reduceIte]
        have h0 : ∀ (m : Nat), sumOver m (fun _ => 0) = 0 := by
          intro m; induction m with
          | zero => rfl
          | succ m ih => simp [sumOver, ih]
        exact h0 _
    rw [hinner]
    have hcopy : (fun xs : Bits (step1WiresNA w' L S) =>
        if extractCopy w' L S xs = (a, os) then
          kJointWeightL w' L S K runs
            { amp := fun r => st.amp (padBits (step1WiresNA w' L S) xs r), hadamards := st.hadamards }
        else 0) =
        (fun xs : Bits (step1WiresNA w' L S) =>
          if readBits (envOf xs) 0 (kitSched S L).length = os then
            (if inBranchA w' (kitSched S L).length a xs then
              kJointWeightL w' L S K runs
                { amp := fun r => st.amp (padBits (step1WiresNA w' L S) xs r), hadamards := st.hadamards }
            else 0)
          else 0) := by
      funext xs
      unfold extractCopy
      simp only [Prod.mk.injEq, val_envOf_inBranchA_iff w' (kitSched S L).length a ha xs]
      by_cases h2 : readBits (envOf xs) 0 (kitSched S L).length = os <;>
        by_cases h1 : inBranchA w' (kitSched S L).length a xs <;> simp [h1, h2]
    rw [hcopy]
    rw [sumOver_prefix_match (kitSched S L).length os _ hos]
    rfl

/-- Pure `Nat` version of `kRunSum` for summing natural-number weights over all `K`-run lists. -/
def kRunSumNat (w' n_sched : Nat) : (K : Nat) → (List (Nat × List Bool) → Nat) → Nat
  | 0, f => f []
  | K + 1, f =>
    fsumNat (fun a => ssumNat n_sched (fun os =>
      kRunSumNat w' n_sched K (fun runs => f ((a, os) :: runs)))) (2 ^ w')
where
  fsumNat (g : Nat → Nat) : Nat → Nat
    | 0 => 0
    | m + 1 => fsumNat g m + g m
  ssumNat : Nat → (List Bool → Nat) → Nat
    | 0, g => g []
    | n + 1, g => ssumNat n (fun os => g (false :: os)) + ssumNat n (fun os => g (true :: os))

private theorem fsum_eq_natCast {F : Type} [Field F] (g : Nat → Nat) :
    letI := Semiring.natCast (α := F)
    ∀ m, fsum (fun i => (g i : F)) m = (kRunSumNat.fsumNat g m : F) := by
  letI := Semiring.natCast (α := F)
  intro m; induction m with
  | zero => simp [fsum, kRunSumNat.fsumNat, Semiring.natCast_zero]
  | succ m ih => simp only [fsum, kRunSumNat.fsumNat, ih, Semiring.natCast_add]

private theorem ssum_eq_natCast {F : Type} [Field F] :
    letI := Semiring.natCast (α := F)
    ∀ (n : Nat) (g : List Bool → Nat),
      ssum n (fun os => (g os : F)) = (kRunSumNat.ssumNat n g : F) := by
  letI := Semiring.natCast (α := F)
  intro n; induction n with
  | zero => intro g; rfl
  | succ n ih =>
    intro g
    simp only [ssum, kRunSumNat.ssumNat, ih, Semiring.natCast_add]

theorem kRunSum_eq_natCast {F : Type} [Field F] (w' n_sched : Nat) :
    letI := Semiring.natCast (α := F)
    ∀ (K : Nat) (f : List (Nat × List Bool) → Nat),
      kRunSum w' n_sched K (fun runs => (f runs : F)) = (kRunSumNat w' n_sched K f : F) := by
  letI := Semiring.natCast (α := F)
  intro K; induction K with
  | zero => intro f; rfl
  | succ K ih =>
    intro f
    simp only [kRunSum, kRunSumNat]
    have h1 : (fun a => ssum n_sched (fun os => kRunSum w' n_sched K (fun runs => (f ((a, os) :: runs) : F)))) =
        (fun a => (kRunSumNat.ssumNat n_sched (fun os => kRunSumNat w' n_sched K (fun runs => f ((a, os) :: runs))) : F)) := by
      funext a
      have h2 : (fun os => kRunSum w' n_sched K (fun runs => (f ((a, os) :: runs) : F))) =
          (fun os => (kRunSumNat w' n_sched K (fun runs => f ((a, os) :: runs)) : F)) := by
        funext os; exact ih _
      rw [h2, ssum_eq_natCast]
    rw [h1]
    exact fsum_eq_natCast _ (2 ^ w')

private theorem kRunSumNat_add (w' n_sched : Nat) :
    ∀ (K : Nat) (f g : List (Nat × List Bool) → Nat),
      kRunSumNat w' n_sched K (fun r => f r + g r) =
        kRunSumNat w' n_sched K f + kRunSumNat w' n_sched K g
  | 0, _, _ => rfl
  | K + 1, f, g => by
    simp only [kRunSumNat, kRunSumNat_add w' n_sched K]
    have hs : ∀ (n : Nat) (u v : List Bool → Nat),
        kRunSumNat.ssumNat n (fun os => u os + v os) =
          kRunSumNat.ssumNat n u + kRunSumNat.ssumNat n v := by
      intro n; induction n with
      | zero => intro _ _; rfl
      | succ n ih => intro u v; simp only [kRunSumNat.ssumNat, ih]; omega
    have hf : ∀ (m : Nat) (u v : Nat → Nat),
        kRunSumNat.fsumNat (fun a => u a + v a) m =
          kRunSumNat.fsumNat u m + kRunSumNat.fsumNat v m := by
      intro m; induction m with
      | zero => intro _ _; rfl
      | succ m ih => intro u v; simp only [kRunSumNat.fsumNat, ih]; omega
    have hfun : (fun a => kRunSumNat.ssumNat n_sched (fun os =>
          kRunSumNat w' n_sched K (fun runs => f ((a, os) :: runs)) +
          kRunSumNat w' n_sched K (fun runs => g ((a, os) :: runs)))) =
        (fun a =>
          kRunSumNat.ssumNat n_sched (fun os => kRunSumNat w' n_sched K (fun runs => f ((a, os) :: runs))) +
          kRunSumNat.ssumNat n_sched (fun os => kRunSumNat w' n_sched K (fun runs => g ((a, os) :: runs)))) := by
      funext a; exact hs n_sched _ _
    rw [hfun]; exact hf _ _ _

private theorem kRunSumNat_swap_sumOver (w' n_sched : Nat) :
    ∀ (K m : Nat) (F : List (Nat × List Bool) → Bits m → Nat),
      kRunSumNat w' n_sched K (fun runs => sumOver m (fun bs => F runs bs)) =
        sumOver m (fun bs => kRunSumNat w' n_sched K (fun runs => F runs bs))
  | K, 0, F => by simp [sumOver]
  | K, m + 1, F => by
    simp only [sumOver]
    rw [kRunSumNat_add, kRunSumNat_swap_sumOver w' n_sched K m, kRunSumNat_swap_sumOver w' n_sched K m]

private theorem kRunSumNat_ite_eq (w' n_sched : Nat) :
    ∀ (K : Nat) (target : List (Nat × List Bool)) (c : Nat),
      target.length = K →
      (∀ r ∈ target, r.1 < 2 ^ w' ∧ r.2.length = n_sched) →
      kRunSumNat w' n_sched K (fun runs => if target = runs then c else 0) = c
  | 0, [], c, _, _ => by simp [kRunSumNat]
  | K + 1, (a0, os0) :: rest, c, hlen, hval => by
    have ha0 : a0 < 2 ^ w' := (hval (a0, os0) List.mem_cons_self).1
    have hos0 : os0.length = n_sched := (hval (a0, os0) List.mem_cons_self).2
    have hrest_len : rest.length = K := by simp at hlen; exact hlen
    have hrest_val : ∀ r ∈ rest, r.1 < 2 ^ w' ∧ r.2.length = n_sched :=
      fun r hr => hval r (List.mem_cons_of_mem _ hr)
    simp only [kRunSumNat, List.cons.injEq, Prod.mk.injEq]
    have h0_k : ∀ (k' : Nat), kRunSumNat w' n_sched k' (fun _ => 0) = 0 := by
      intro k'; induction k' with
      | zero => rfl
      | succ k' ih =>
        simp only [kRunSumNat, ih]
        have hs0 : ∀ (n : Nat), kRunSumNat.ssumNat n (fun _ => 0) = 0 := by
          intro n; induction n with
          | zero => rfl
          | succ n ihs => simp [kRunSumNat.ssumNat, ihs]
        have hf0 : ∀ (m : Nat), kRunSumNat.fsumNat (fun _ => 0) m = 0 := by
          intro m; induction m with
          | zero => rfl
          | succ m ihf => simp [kRunSumNat.fsumNat, ihf]
        have hf_eq : (fun _ : Nat => kRunSumNat.ssumNat n_sched (fun _ => 0)) = (fun _ => 0) := by
          funext _; exact hs0 n_sched
        rw [hf_eq]; exact hf0 _
    have hstep1 : (fun a => kRunSumNat.ssumNat n_sched (fun os =>
        kRunSumNat w' n_sched K (fun runs => if (a0 = a ∧ os0 = os) ∧ rest = runs then c else 0))) =
        (fun a => kRunSumNat.ssumNat n_sched (fun os => if a0 = a ∧ os0 = os then c else 0)) := by
      funext a; congr 1; funext os
      by_cases h : a0 = a ∧ os0 = os
      · simp only [h, true_and]
        exact kRunSumNat_ite_eq w' n_sched K rest c hrest_len hrest_val
      · simp only [h, false_and, ↓reduceIte]
        exact h0_k K
    rw [hstep1]
    have hssum_ite : ∀ (n : Nat) (t : List Bool) (v : Nat), t.length = n →
        kRunSumNat.ssumNat n (fun os => if t = os then v else 0) = v := by
      intro n; induction n with
      | zero => intro t v ht; cases t with | nil => rfl | cons _ _ => simp at ht
      | succ n ih =>
        intro t v ht
        cases t with
        | nil => simp at ht
        | cons b tl =>
          simp only [List.length_cons] at ht
          simp only [kRunSumNat.ssumNat, List.cons.injEq]
          have hs0 : ∀ (m : Nat), kRunSumNat.ssumNat m (fun _ => 0) = 0 := by
            intro m; induction m with | zero => rfl | succ m ihs => simp [kRunSumNat.ssumNat, ihs]
          cases b
          · simp only [true_and, Bool.false_eq_true, false_and, ↓reduceIte, hs0, Nat.add_zero]
            exact ih tl v (by omega)
          · simp only [Bool.true_eq_false, false_and, true_and, ↓reduceIte, hs0, Nat.zero_add]
            exact ih tl v (by omega)
    have hstep2 : (fun a => kRunSumNat.ssumNat n_sched (fun os => if a0 = a ∧ os0 = os then c else 0)) =
        (fun a => if a0 = a then c else 0) := by
      funext a
      by_cases ha : a0 = a
      · simp only [ha, true_and]; exact hssum_ite n_sched os0 c hos0
      · simp only [ha, false_and, ↓reduceIte]
        have hs0 : ∀ (m : Nat), kRunSumNat.ssumNat m (fun _ => 0) = 0 := by
          intro m; induction m with | zero => rfl | succ m ihs => simp [kRunSumNat.ssumNat, ihs]
        exact hs0 n_sched
    rw [hstep2]
    have hfsum_ite : ∀ (m : Nat) (t v : Nat), t < m →
        kRunSumNat.fsumNat (fun a => if t = a then v else 0) m = v := by
      intro m; induction m with
      | zero => intro _ _ ht; omega
      | succ m ih =>
        intro t v ht
        simp only [kRunSumNat.fsumNat]
        by_cases htm : t = m
        · subst htm
          simp only [↓reduceIte]
          have hf0 : ∀ (k : Nat), k ≤ t →
              kRunSumNat.fsumNat (fun a => if t = a then v else 0) k = 0 := by
            intro k; induction k with
            | zero => intro _; rfl
            | succ k ihk =>
              intro hk; simp only [kRunSumNat.fsumNat, ihk (by omega), show ¬ (t = k) by omega, ↓reduceIte]
          rw [hf0 t (Nat.le_refl _), Nat.zero_add]
        · simp only [htm, ↓reduceIte, Nat.add_zero]
          exact ih t v (by omega)
    exact hfsum_ite (2 ^ w') a0 c ha0

private theorem extractCopy_valid (w' L S : Nat) (cpy : Bits (step1WiresNA w' L S)) :
    (extractCopy w' L S cpy).1 < 2 ^ w' ∧
    (extractCopy w' L S cpy).2.length = (kitSched S L).length := by
  unfold extractCopy
  constructor
  · exact val_lt (envOf cpy) _ w'
  · have hlen : ∀ (σ : Asg) (b m : Nat), (readBits σ b m).length = m := by
      intro σ b m; induction m generalizing b with
      | zero => rfl
      | succ m ih => simp [readBits, ih]
    exact hlen _ 0 _

private theorem extractBlock_valid (w' L S : Nat) :
    ∀ (K : Nat) (bs : Bits (step1WiresNA w' L S * K)),
      (extractBlock w' L S K bs).length = K ∧
      ∀ r ∈ extractBlock w' L S K bs, r.1 < 2 ^ w' ∧ r.2.length = (kitSched S L).length
  | 0, _ => ⟨rfl, fun _ h => by simp [extractBlock] at h⟩
  | K + 1, bs => by
    have h1 := extractCopy_valid w' L S (bitsTake (step1WiresNA w' L S) bs)
    have h2 := extractBlock_valid w' L S K (bitsDrop (step1WiresNA w' L S) bs)
    refine ⟨by simp [extractBlock, h2.1], ?_⟩
    intro r hr
    simp only [extractBlock, List.mem_cons] at hr
    rcases hr with rfl | hr
    · exact h1
    · exact h2.2 r hr

/-- **Key Bridge:** Summing `kJointWeightL * [P runs]` over all `K`-run lists equals `sumOver`
    the block's basis states satisfying `P (extractBlock ... bs)`. -/
theorem kRunSumNat_kJointWeightL_eq_sumOver (w' L S K : Nat)
    (st : QState (step1WiresNA w' L S * K)) (P : List (Nat × List Bool) → Prop) [DecidablePred P] :
    kRunSumNat w' (kitSched S L).length K (fun runs =>
      if P runs then kJointWeightL w' L S K runs st else 0) =
    sumOver (step1WiresNA w' L S * K) (fun bs =>
      if P (extractBlock w' L S K bs) then (st.amp bs).natAbs ^ 2 else 0) := by
  have hcongr : ∀ (k' : Nat) (f g : List (Nat × List Bool) → Nat),
      (∀ runs, runs.length = k' → (∀ r ∈ runs, r.1 < 2 ^ w' ∧ r.2.length = (kitSched S L).length) →
        f runs = g runs) →
      kRunSumNat w' (kitSched S L).length k' f = kRunSumNat w' (kitSched S L).length k' g := by
    intro k'; induction k' with
    | zero => intro f g h; exact h [] rfl (fun _ hr => by simp at hr)
    | succ k' ih =>
      intro f g h
      simp only [kRunSumNat]
      have hf : ∀ (m : Nat) (u v : Nat → Nat), (∀ a, a < m → u a = v a) →
          kRunSumNat.fsumNat u m = kRunSumNat.fsumNat v m := by
        intro m; induction m with
        | zero => intro _ _ _; rfl
        | succ m ihm =>
          intro u v huv; simp only [kRunSumNat.fsumNat, ihm u v (fun a ha => huv a (by omega)),
            huv m (by omega)]
      have hs : ∀ (n : Nat) (u v : List Bool → Nat), (∀ os, os.length = n → u os = v os) →
          kRunSumNat.ssumNat n u = kRunSumNat.ssumNat n v := by
        intro n; induction n with
        | zero => intro u v huv; exact huv [] rfl
        | succ n ihn =>
          intro u v huv
          simp only [kRunSumNat.ssumNat]
          rw [ihn _ _ (fun os hos => huv (false :: os) (by simp [hos])),
              ihn _ _ (fun os hos => huv (true :: os) (by simp [hos]))]
      apply hf; intro a ha
      apply hs; intro os hos
      apply ih; intro runs hlen hval
      apply h ((a, os) :: runs) (by simp [hlen])
      intro r hr; rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨ha, hos⟩
      · exact hval r hr
  rw [hcongr K _ (fun runs =>
      sumOver (step1WiresNA w' L S * K) (fun bs =>
        if extractBlock w' L S K bs = runs then
          (if P (extractBlock w' L S K bs) then (st.amp bs).natAbs ^ 2 else 0)
        else 0))
    (fun runs hlen hval => by
      rw [kJointWeightL_eq_sumOver_extractBlock w' L S K runs st hlen hval]
      by_cases hP : P runs
      · simp only [hP, ↓reduceIte]
        congr 1; funext bs
        by_cases heq : extractBlock w' L S K bs = runs
        · simp [heq, hP]
        · simp [heq]
      · simp only [hP, ↓reduceIte]
        have h0 : ∀ (m : Nat), sumOver m (fun _ => 0) = 0 := by
          intro m; induction m with | zero => rfl | succ m ih => simp [sumOver, ih]
        symm
        calc sumOver _ _ = sumOver _ (fun _ => 0) := by
              congr 1; funext bs
              by_cases heq : extractBlock w' L S K bs = runs
              · simp [heq, hP]
              · simp [heq]
          _ = 0 := h0 _)]
  rw [kRunSumNat_swap_sumOver]
  congr 1; funext bs
  have hv := extractBlock_valid w' L S K bs
  exact kRunSumNat_ite_eq w' (kitSched S L).length K (extractBlock w' L S K bs) _ hv.1 hv.2

/-- A round oracle outcome `ω` hits a splitting divisor of `M` if some `(w', a, os)` extracted
    from `ω` yields `findSplitDivisor M a (2^(sweepL w' + 3)) (kitaevDecodeNat (sweepS n) (sweepL w') os) w T ≠ 0`. -/
def OracleHit (M n w T : Nat) (ω : Bits (roundOracleWires n)) : Prop :=
  ∃ p ∈ extractSweep n (candWidthsHalf n) ω,
    findSplitDivisor M (safeA M p.2.1) (2 ^ (sweepL p.1 + 3))
      (kitaevDecodeNat (sweepS n) (sweepL p.1) p.2.2) w T ≠ 0

instance (M n w T : Nat) (ω : Bits (roundOracleWires n)) :
    Decidable (OracleHit M n w T ω) := by
  unfold OracleHit; infer_instance

private theorem sumOver_mono {m : Nat} (f g : Bits m → Nat) (h : ∀ bs, f bs ≤ g bs) :
    sumOver m f ≤ sumOver m g := by
  induction m with
  | zero => exact h .nil
  | succ m ih =>
    simp only [sumOver]
    exact Nat.add_le_add (ih _ _ (fun bs => h (.cons false bs))) (ih _ _ (fun bs => h (.cons true bs)))

private theorem sweepStateR_hit_ge_block (M n w T wt : Nat) :
    ∀ (ws : List Nat), wt ∈ ws →
      ∀ (P : List (Nat × List Bool) → Prop) [DecidablePred P],
      (∀ (blk : Bits (blockWiresR n wt)),
        P (extractBlock wt (sweepL wt) (sweepS n) (sweepKR n wt) blk) →
        ∃ r ∈ extractBlock wt (sweepL wt) (sweepS n) (sweepKR n wt) blk,
          findSplitDivisor M (safeA M r.1) (2 ^ (sweepL wt + 3))
            (kitaevDecodeNat (sweepS n) (sweepL wt) r.2) w T ≠ 0) →
      ∃ E : Nat,
        sumOver (blockWiresR n wt) (fun blk =>
          if P (extractBlock wt (sweepL wt) (sweepS n) (sweepKR n wt) blk) then
            ((blockStateR M n wt).amp blk).natAbs ^ 2 else 0) * 2 ^ E ≤
        sumOver (sweepWiresR n ws) (fun ω =>
          if (∃ p ∈ extractSweep n ws ω,
              findSplitDivisor M (safeA M p.2.1) (2 ^ (sweepL p.1 + 3))
                (kitaevDecodeNat (sweepS n) (sweepL p.1) p.2.2) w T ≠ 0) then
            ((sweepStateR M n ws).amp ω).natAbs ^ 2 else 0) ∧
        (sweepStateR M n ws).hadamards = (blockStateR M n wt).hadamards + E
  | [], hmem, _, _, _ => by simp at hmem
  | w' :: ws, hmem, P, _, hP => by
    rw [sweepStateR_eq_tensor]
    have hws_ns := sweepStateR_normSq M n ws
    have hb_ns := blockStateR_normSq M n w'
    rcases List.mem_cons.mp hmem with hwt_eq | hmem'
    · subst hwt_eq
      refine ⟨(sweepStateR M n ws).hadamards, ?_, rfl⟩
      rw [← hws_ns.1]
      unfold stateNormSq
      rw [← sumOver_tensor_mul (m1 := blockWiresR n wt) (m2 := sweepWiresR n ws) _ _ _ rfl]
      apply sumOver_mono; intro ω
      simp only [tensorQ, Int.natAbs_mul, Nat.mul_pow]
      by_cases hp : P (extractBlock wt (sweepL wt) (sweepS n) (sweepKR n wt)
          (bitsTake (blockWiresR n wt) ω))
      · obtain ⟨r, hr, hfsd⟩ := hP _ hp
        have hhit : ∃ p ∈ extractSweep n (wt :: ws) ω,
            findSplitDivisor M (safeA M p.2.1) (2 ^ (sweepL p.1 + 3))
              (kitaevDecodeNat (sweepS n) (sweepL p.1) p.2.2) w T ≠ 0 := by
          refine ⟨(wt, r.1, r.2), ?_, hfsd⟩
          simp only [extractSweep, List.mem_append, List.mem_map]
          exact Or.inl ⟨r, hr, rfl⟩
        simp [hp, hhit]
      · simp [hp]
    · obtain ⟨E, hle, hhad⟩ := sweepStateR_hit_ge_block M n w T wt ws hmem' P hP
      refine ⟨(blockStateR M n w').hadamards + E, ?_, by
        show (blockStateR M n w').hadamards + (sweepStateR M n ws).hadamards = _
        rw [hhad]; omega⟩
      rw [Nat.pow_add, ← Nat.mul_assoc, Nat.mul_comm _ (2 ^ (blockStateR M n w').hadamards),
          Nat.mul_assoc]
      have h1 : 2 ^ (blockStateR M n w').hadamards *
            (sumOver (blockWiresR n wt) (fun blk =>
              if P (extractBlock wt (sweepL wt) (sweepS n) (sweepKR n wt) blk) then
                ((blockStateR M n wt).amp blk).natAbs ^ 2 else 0) * 2 ^ E) ≤
          stateNormSq (blockStateR M n w') *
            sumOver (sweepWiresR n ws) (fun ω' =>
              if (∃ p ∈ extractSweep n ws ω',
                  findSplitDivisor M (safeA M p.2.1) (2 ^ (sweepL p.1 + 3))
                    (kitaevDecodeNat (sweepS n) (sweepL p.1) p.2.2) w T ≠ 0) then
                ((sweepStateR M n ws).amp ω').natAbs ^ 2 else 0) := by
        rw [hb_ns.1]
        exact Nat.mul_le_mul_left _ hle
      refine Nat.le_trans h1 ?_
      unfold stateNormSq
      rw [← sumOver_tensor_mul (m1 := blockWiresR n w') (m2 := sweepWiresR n ws) _ _ _ rfl]
      apply sumOver_mono; intro ω
      simp only [tensorQ, Int.natAbs_mul, Nat.mul_pow]
      by_cases hh : ∃ p ∈ extractSweep n ws (bitsDrop (blockWiresR n w') ω),
          findSplitDivisor M (safeA M p.2.1) (2 ^ (sweepL p.1 + 3))
            (kitaevDecodeNat (sweepS n) (sweepL p.1) p.2.2) w T ≠ 0
      · obtain ⟨p, hp, hfsd⟩ := hh
        have hhit : ∃ p ∈ extractSweep n (w' :: ws) ω,
            findSplitDivisor M (safeA M p.2.1) (2 ^ (sweepL p.1 + 3))
              (kitaevDecodeNat (sweepS n) (sweepL p.1) p.2.2) w T ≠ 0 := by
          refine ⟨p, ?_, hfsd⟩
          simp only [extractSweep, List.mem_append]
          exact Or.inr hp
        simp [hhit, show ∃ p ∈ extractSweep n ws (bitsDrop (blockWiresR n w') ω),
            findSplitDivisor M (safeA M p.2.1) (2 ^ (sweepL p.1 + 3))
              (kitaevDecodeNat (sweepS n) (sweepL p.1) p.2.2) w T ≠ 0 from ⟨p, hp, hfsd⟩]
      · simp [hh]


private theorem kRunSum_kJointLawNA_eq_sumOver {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]
    (M n wt : Nat) (hL : numLevels M = sweepL wt)
    (P : List (Nat × List Bool) → Prop) [DecidablePred P] :
    letI := Semiring.natCast (α := F)
    kRunSum wt (kitSched (sweepS n) (numLevels M)).length (sweepKR n wt) (fun runs =>
      kJointLawNA (F := F) M wt (sweepS n) (sweepKR n wt) runs * ind (P runs)) =
    ((sumOver (blockWiresR n wt) (fun blk =>
        if P (extractBlock wt (sweepL wt) (sweepS n) (sweepKR n wt) blk) then
          ((blockStateR M n wt).amp blk).natAbs ^ 2 else 0) : Nat) : F) /
      ((2 ^ (blockStateR M n wt).hadamards : Nat) : F) := by
  letI := Semiring.natCast (α := F)
  have hcongr_k : ∀ (k' : Nat) (f g : List (Nat × List Bool) → F),
      (∀ runs, f runs = g runs) →
      kRunSum wt (kitSched (sweepS n) (numLevels M)).length k' f =
      kRunSum wt (kitSched (sweepS n) (numLevels M)).length k' g := by
    intro k'; induction k' with
    | zero => intro f g h; exact h []
    | succ k' ih =>
      intro f g h; simp only [kRunSum]
      apply fsum_congr; intro a _; apply ssum_congr; intro os _
      exact ih _ _ (fun runs => h ((a, os) :: runs))
  have hmul_div : ∀ (k' : Nat) (f : List (Nat × List Bool) → F) (c : F),
      kRunSum wt (kitSched (sweepS n) (numLevels M)).length k' (fun runs => f runs / c) =
      kRunSum wt (kitSched (sweepS n) (numLevels M)).length k' f / c := by
    intro k'; induction k' with
    | zero => intro _ _; rfl
    | succ k' ih =>
      intro f c; simp only [kRunSum]
      have hf : ∀ (m : Nat) (u : Nat → F), fsum (fun a => u a / c) m = fsum u m / c := by
        intro m; induction m with
        | zero => intro _; simp [fsum]; rw [Field.div_eq_mul_inv]; grind
        | succ m ihm =>
          intro u; simp only [fsum, ihm]; rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind
      have hs : ∀ (m : Nat) (u : List Bool → F), ssum m (fun os => u os / c) = ssum m u / c := by
        intro m; induction m with
        | zero => intro _; rfl
        | succ m ihm =>
          intro u; simp only [ssum, ihm]; rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv, Field.div_eq_mul_inv]; grind
      have hstep : (fun a => ssum (kitSched (sweepS n) (numLevels M)).length (fun os =>
          kRunSum wt (kitSched (sweepS n) (numLevels M)).length k' (fun runs => f ((a, os) :: runs) / c))) =
          (fun a => ssum (kitSched (sweepS n) (numLevels M)).length (fun os =>
            kRunSum wt (kitSched (sweepS n) (numLevels M)).length k' (fun runs => f ((a, os) :: runs))) / c) := by
        funext a
        have hinner : (fun os => kRunSum wt (kitSched (sweepS n) (numLevels M)).length k' (fun runs => f ((a, os) :: runs) / c)) =
            (fun os => kRunSum wt (kitSched (sweepS n) (numLevels M)).length k' (fun runs => f ((a, os) :: runs)) / c) := by
          funext os; exact ih (fun runs => f ((a, os) :: runs)) c
        rw [hinner, hs]
      rw [hstep, hf]
  have hrewrite : ∀ runs,
      kJointLawNA (F := F) M wt (sweepS n) (sweepKR n wt) runs * ind (P runs) =
      (((if P runs then
          kJointWeightL wt (numLevels M) (sweepS n) (sweepKR n wt) runs
            (kRunStateNA M wt (numLevels M) (sweepS n) (sweepKR n wt))
        else 0) : Nat) : F) /
      ((2 ^ (kRunStateNA M wt (numLevels M) (sweepS n) (sweepKR n wt)).hadamards : Nat) : F) := by
    intro runs
    unfold kJointLawNA ind
    rw [← kJointWeightL_numLevels]
    by_cases hp : P runs
    · simp only [hp, ↓reduceIte]; grind
    · simp only [hp, ↓reduceIte, Semiring.natCast_zero, Field.div_eq_mul_inv]; grind
  rw [hcongr_k _ _ _ hrewrite, hmul_div, kRunSum_eq_natCast, kRunSumNat_kJointWeightL_eq_sumOver]
  generalize hLeq : numLevels M = L_val at hL ⊢
  subst hL
  rfl


private theorem creal_ratio_le_of_mul_le {a b d1 d2 E : Nat}
    (hle : a * 2 ^ E ≤ b) (hd : d2 = d1 + E) :
    letI := Semiring.natCast (α := CReal)
    (a : CReal) / ((2 ^ d1 : Nat) : CReal) ≤ (b : CReal) / ((2 ^ d2 : Nat) : CReal) := by
  letI := Semiring.natCast (α := CReal)
  have h2E_pos : (0 : CReal) < ((2 ^ E : Nat) : CReal) :=
    OrderedRing.pos_natCast_of_pos _ (Nat.two_pow_pos _)
  have h2E_ne : ((2 ^ E : Nat) : CReal) ≠ 0 :=
    fun h => by rw [h] at h2E_pos; exact absurd h2E_pos (Std.lt_irrefl (a := _))
  have hnat_mono : ∀ (x y : Nat), x ≤ y → (x : CReal) ≤ (y : CReal) := by
    intro x y hxy
    have hd' : y = x + (y - x) := (Nat.add_sub_of_le hxy).symm
    rw [hd', Semiring.natCast_add]
    have hnn : (0 : CReal) ≤ ((y - x : Nat) : CReal) := OrderedRing.natCast_nonneg
    grind
  have hle_real : (a : CReal) * ((2 ^ E : Nat) : CReal) ≤ (b : CReal) := by
    rw [← Semiring.natCast_mul]
    exact hnat_mono _ _ hle
  have htot_pos : (0 : CReal) < ((2 ^ d2 : Nat) : CReal) :=
    OrderedRing.pos_natCast_of_pos _ (Nat.two_pow_pos _)
  have htot_ne : ((2 ^ d2 : Nat) : CReal) ≠ 0 :=
    fun h => by rw [h] at htot_pos; exact absurd htot_pos (Std.lt_irrefl (a := _))
  have hinv_nn : (0 : CReal) ≤ (((2 ^ d2 : Nat) : CReal))⁻¹ := by
    rcases Std.IsLinearOrder.le_total (0 : CReal) (((2 ^ d2 : Nat) : CReal))⁻¹ with h | h
    · exact h
    · have hmul := OrderedRing.mul_le_mul_of_nonneg_left h (Std.le_of_lt htot_pos)
      rw [Field.mul_inv_cancel htot_ne, Semiring.mul_zero] at hmul
      have h10 : (0 : CReal) < 1 := OrderedRing.zero_lt_one
      exact False.elim (Std.lt_irrefl (Std.lt_of_lt_of_le h10 hmul))
  have hscale := OrderedRing.mul_le_mul_of_nonneg_right hle_real hinv_nn
  have hb_pos : (0 : CReal) < ((2 ^ d1 : Nat) : CReal) :=
    OrderedRing.pos_natCast_of_pos _ (Nat.two_pow_pos _)
  have hb_ne : ((2 ^ d1 : Nat) : CReal) ≠ 0 :=
    fun h => by rw [h] at hb_pos; exact absurd hb_pos (Std.lt_irrefl (a := _))
  have hhad_cast : ((2 ^ d2 : Nat) : CReal) = ((2 ^ d1 : Nat) : CReal) * ((2 ^ E : Nat) : CReal) := by
    rw [hd, Nat.pow_add, Semiring.natCast_mul]
  have hinv_mul : (((2 ^ d2 : Nat) : CReal))⁻¹ =
      (((2 ^ d1 : Nat) : CReal))⁻¹ * (((2 ^ E : Nat) : CReal))⁻¹ := by
    have h1 : ((2 ^ d2 : Nat) : CReal) *
        ((((2 ^ d1 : Nat) : CReal))⁻¹ * (((2 ^ E : Nat) : CReal))⁻¹) = 1 := by
      rw [hhad_cast]; grind [Field.mul_inv_cancel hb_ne, Field.mul_inv_cancel h2E_ne]
    grind [Field.mul_inv_cancel htot_ne]
  have hlhs : (a : CReal) / ((2 ^ d1 : Nat) : CReal) =
      ((a : CReal) * ((2 ^ E : Nat) : CReal)) * (((2 ^ d2 : Nat) : CReal))⁻¹ := by
    rw [hinv_mul, Field.div_eq_mul_inv]
    grind [Field.mul_inv_cancel h2E_ne]
  rw [hlhs, Field.div_eq_mul_inv]
  exact hscale


private theorem roundOracle_block_ge {n M m1 m2 wt : Nat}
    (hNeq : M = m1 * m2) (hm1 : 3 ≤ m1) (hm2 : 3 ≤ m2) (hcop : Nat.Coprime m1 m2)
    (hMn : M < 2 ^ (n / 2)) (hwt : wt = Nat.log2 M + 1) :
    letI := Semiring.natCast (α := CReal)
    let P : List (Nat × List Bool) → Prop := fun runs =>
      ∃ r ∈ runs, FactorSuccess creal_trigModel M (sweepS n) r.1 r.2
    letI : DecidablePred P := fun _ => Classical.propDecidable _
    wt ∈ candWidthsHalf n ∧ sweepL wt = numLevels M ∧
    (1 : CReal) - 1 / ((6 * (n + 4) : Nat) : CReal) ≤
      ((sumOver (blockWiresR n wt) (fun blk =>
        if P (extractBlock wt (sweepL wt) (sweepS n) (sweepKR n wt) blk) then
          ((blockStateR M n wt).amp blk).natAbs ^ 2 else 0) : Nat) : CReal) /
      ((2 ^ (blockStateR M n wt).hadamards : Nat) : CReal) := by
  letI := Semiring.natCast (α := CReal)
  have hM9 : 9 ≤ M := by
    subst hNeq; exact Nat.le_trans (by omega : 9 ≤ 3 * 3) (Nat.mul_le_mul hm1 hm2)
  have hM0 : M ≠ 0 := by omega
  have hlt : M < 2 ^ wt := hwt ▸ Nat.lt_log2_self
  have hNw : M ≤ 2 ^ wt := Nat.le_of_lt hlt
  have hTight : 2 ^ (wt - 1) < M := by
    have hle : 2 ^ Nat.log2 M ≤ M := Nat.log2_self_le hM0
    have hne : M ≠ 2 ^ Nat.log2 M := by
      intro hpow
      exact ne_two_pow_of_coprime_factors (w := Nat.log2 M) hNeq hm1 hm2 hcop hpow
    have : wt - 1 = Nat.log2 M := by omega
    rw [this]; omega
  have hwt_mem : wt ∈ candWidthsHalf n := by
    rw [mem_candWidthsHalf]
    have h2 : 2 ≤ wt := by
      have : 2 ^ 1 ≤ M := by omega
      have := (Nat.le_log2 hM0).2 this
      omega
    have hle_half : wt ≤ n / 2 := by
      have := (Nat.log2_lt hM0).2 hMn
      omega
    exact ⟨h2, hle_half⟩
  have hwn : wt ≤ n := by have := candWidthsHalf_le hwt_mem; omega
  obtain ⟨_, hlog, hL, _⟩ := tight_params hNeq hm1 hm2 hcop hNw hTight
  obtain ⟨μ, hμL, hμS⟩ := sweepS_spec n wt hwn
  rw [← hL] at hμL
  have hamp := stage4_krunNA_amplified_factoring_R (F := CReal) creal_trigModel
    (R := ampR n) (by unfold ampR; omega) hNeq hm1 hm2 hcop hNw hTight (sweepS n) μ hμL hμS
  have hKeq : 15 * ampR n * (Nat.log2 M + 1) = sweepKR n wt := by
    unfold sweepKR; rw [hlog]
  have h6eq : 3 * ampR n = 6 * (n + 4) := by unfold ampR; omega
  have h1 := hamp.1
  rw [h6eq] at h1
  simp only [hKeq] at h1
  let P : List (Nat × List Bool) → Prop := fun runs =>
    ∃ r ∈ runs, FactorSuccess creal_trigModel M (sweepS n) r.1 r.2
  letI : DecidablePred P := fun _ => Classical.propDecidable _
  have hkeq := kRunSum_kJointLawNA_eq_sumOver (F := CReal) M n wt hL P
  refine ⟨hwt_mem, hL.symm, ?_⟩
  have h1' : (1 : CReal) - 1 / ((6 * (n + 4) : Nat) : CReal) ≤
      kRunSum wt (kitSched (sweepS n) (numLevels M)).length (sweepKR n wt) (fun runs =>
        kJointLawNA (F := CReal) M wt (sweepS n) (sweepKR n wt) runs * ind (P runs)) := h1
  rw [hkeq] at h1'
  exact h1'

/-- **PROVED (Per-round amplified factoring bound over CReal).**
    For any odd non-prime-power composite M = m1 * m2 < 2 ^ (n / 2) with 3 ≤ m1, 3 ≤ m2,
    Nat.Coprime m1 m2, roundOracleState M n hits a genuine splitting divisor of M with
    probability ≥ 1 - 1 / (6 * (n + 4)). -/
theorem roundOracle_factoring_ge {n M m1 m2 : Nat}
    (hNeq : M = m1 * m2) (hm1 : 3 ≤ m1) (hm2 : 3 ≤ m2) (hcop : Nat.Coprime m1 m2)
    (hMn : M < 2 ^ (n / 2)) :
    letI := Semiring.natCast (α := CReal)
    (1 : CReal) - 1 / ((6 * (n + 4) : Nat) : CReal) ≤
      ((sumOver (roundOracleWires n) (fun ω =>
        if OracleHit M n (n + 4) (2 * n + 11) ω then
          ((roundOracleState M n).amp ω).natAbs ^ 2 else 0) : Nat) : CReal) /
      ((2 ^ (roundOracleState M n).hadamards : Nat) : CReal) := by
  letI := Semiring.natCast (α := CReal)
  have hM9 : 9 ≤ M := by
    subst hNeq; exact Nat.le_trans (by omega : 9 ≤ 3 * 3) (Nat.mul_le_mul hm1 hm2)
  obtain ⟨wt, hwt⟩ : ∃ wt, wt = Nat.log2 M + 1 := ⟨Nat.log2 M + 1, rfl⟩
  let P : List (Nat × List Bool) → Prop := fun runs =>
    ∃ r ∈ runs, FactorSuccess creal_trigModel M (sweepS n) r.1 r.2
  letI : DecidablePred P := fun _ => Classical.propDecidable _
  obtain ⟨hwt_mem, hL, h1⟩ := roundOracle_block_ge hNeq hm1 hm2 hcop hMn hwt
  have hSpos : 0 < sweepS n := by unfold sweepS; omega
  have hTcf : 2 * (numLevels M + 4) + 1 ≤ 2 * n + 11 := by
    rw [← hL]; unfold sweepL; have := candWidthsHalf_le hwt_mem; omega
  obtain ⟨E, hle_nat, hhad_eq⟩ := sweepStateR_hit_ge_block M n (n + 4) (2 * n + 11) wt
    (candWidthsHalf n) hwt_mem P (fun blk ⟨r, hr, hfs⟩ => by
      refine ⟨r, hr, ?_⟩
      have hlt_M : r.1 < M := by rcases hfs with h | h <;> exact h.2.1
      have hM2 : 2 ≤ M := by omega
      have hsafe : safeA M r.1 = r.1 := by simp [safeA, safeM, hM2, hlt_M]
      rw [hsafe]
      have hfsd := findSplitDivisor_complete_factorSuccess creal_trigModel (w := n + 4)
        (Tcf := 2 * n + 11) (by omega) hSpos r.2 hTcf hfs
      rwa [← hL] at hfsd)
  have hle_nat' :
      sumOver (blockWiresR n wt) (fun blk =>
        if P (extractBlock wt (sweepL wt) (sweepS n) (sweepKR n wt) blk) then
          ((blockStateR M n wt).amp blk).natAbs ^ 2 else 0) * 2 ^ E ≤
      sumOver (roundOracleWires n) (fun ω =>
        if OracleHit M n (n + 4) (2 * n + 11) ω then
          ((roundOracleState M n).amp ω).natAbs ^ 2 else 0) := by
    refine Nat.le_trans hle_nat ?_
    apply sumOver_mono
    intro ω
    by_cases h : OracleHit M n (n + 4) (2 * n + 11) ω
    · have h' : ∃ p ∈ extractSweep n (candWidthsHalf n) ω,
          findSplitDivisor M (safeA M p.2.1) (2 ^ (sweepL p.1 + 3))
            (kitaevDecodeNat (sweepS n) (sweepL p.1) p.2.2) (n + 4) (2 * n + 11) ≠ 0 := h
      rw [ite_eq_left h', ite_eq_left h]
      exact Nat.le_refl _
    · have h' : ¬ ∃ p ∈ extractSweep n (candWidthsHalf n) ω,
          findSplitDivisor M (safeA M p.2.1) (2 ^ (sweepL p.1 + 3))
            (kitaevDecodeNat (sweepS n) (sweepL p.1) p.2.2) (n + 4) (2 * n + 11) ≠ 0 := h
      rw [ite_eq_right h', ite_eq_right h]
      exact Nat.le_refl _
  have hhad_eq' : (roundOracleState M n).hadamards = (blockStateR M n wt).hadamards + E := hhad_eq
  exact Std.le_trans h1 (creal_ratio_le_of_mul_le hle_nat' hhad_eq')



/-! ## Part 3: Clean-Ancilla Reversible `AG` Round Components -/

/-! ### Part 3a: `loadRoundOracleG` (loads `|M_s⟩` and `|1⟩` into fresh oracle block `Q_s`) -/

/-- Load one single-run copy at offset `cOff`: sets `icData w' + 0 = true` and copies `w' + 1`
    bits from `MsBase` into `icNr w'`. -/
def loadCopyG (MsBase cOff w' L S : Nat) : List AG :=
  let n_sched := (kitSched S L).length
  [AG.x (cOff + n_sched + 1 + icData w')] ++
    copyG MsBase (cOff + n_sched + 1 + icNr w') (w' + 1)

/-- Load `K` consecutive copies of width `w'` starting at `bOff`. -/
def loadBlockG (MsBase bOff w' L S : Nat) : Nat → List AG
  | 0 => []
  | K + 1 =>
    loadCopyG MsBase bOff w' L S ++
      loadBlockG MsBase (bOff + step1WiresNA w' L S) w' L S K

/-- Load all candidate-width blocks in `ws` starting at `sOff`. -/
def loadSweepG (MsBase sOff n : Nat) : List Nat → List AG
  | [] => []
  | w' :: ws =>
    loadBlockG MsBase sOff w' (sweepL w') (sweepS n) (sweepKR n w') ++
      loadSweepG MsBase (sOff + blockWiresR n w') n ws

/-- Load `|M_s⟩` from `MsBase` into all copies of round oracle `Q_s` at offset `qOff`. -/
def loadRoundOracleG (MsBase qOff n : Nat) : List AG :=
  loadSweepG MsBase qOff n (candWidthsHalf n)

theorem length_copyG_local : ∀ s d m, (copyG s d m).length = m
  | _, _, 0 => rfl
  | s, d, m + 1 => by simp [copyG, length_copyG_local (s + 1) (d + 1) m]

theorem length_ccopyG_local : ∀ q s d m, (ccopyG q s d m).length = m
  | _, _, _, 0 => rfl
  | q, s, d, m + 1 => by simp [ccopyG, length_ccopyG_local q (s + 1) (d + 1) m]

theorem length_loadCopyG (MsBase cOff w' L S : Nat) :
    (loadCopyG MsBase cOff w' L S).length = w' + 2 := by
  unfold loadCopyG
  rw [List.length_append, List.length_singleton, length_copyG_local]
  omega

theorem length_loadCopyG_le_wires (MsBase cOff w' L S : Nat) :
    (loadCopyG MsBase cOff w' L S).length ≤ step1WiresNA w' L S := by
  rw [length_loadCopyG]
  unfold step1WiresNA kIC kW; omega

theorem length_loadBlockG_le (MsBase bOff w' L S : Nat) :
    ∀ K, (loadBlockG MsBase bOff w' L S K).length ≤ step1WiresNA w' L S * K
  | 0 => Nat.zero_le _
  | K + 1 => by
    unfold loadBlockG
    rw [List.length_append]
    have h1 := length_loadCopyG_le_wires MsBase bOff w' L S
    have h2 := length_loadBlockG_le MsBase (bOff + step1WiresNA w' L S) w' L S K
    rw [Nat.mul_succ]; omega

theorem length_loadSweepG_le (MsBase sOff n : Nat) :
    ∀ ws, (loadSweepG MsBase sOff n ws).length ≤ sweepWiresR n ws
  | [] => Nat.zero_le _
  | w' :: ws => by
    unfold loadSweepG sweepWiresR
    rw [List.length_append]
    have h1 := length_loadBlockG_le MsBase sOff w' (sweepL w') (sweepS n) (sweepKR n w')
    have h2 := length_loadSweepG_le MsBase (sOff + blockWiresR n w') n ws
    unfold blockWiresR at *; omega

theorem length_loadRoundOracleG_le (MsBase qOff n : Nat) :
    (loadRoundOracleG MsBase qOff n).length ≤ roundOracleWires n :=
  length_loadSweepG_le MsBase qOff n (candWidthsHalf n)

theorem loadCopyG_writes (MsBase cOff w' L S : Nat) (hw' : 1 ≤ w') :
    WritesIn (fun i => cOff ≤ i ∧ i < cOff + step1WiresNA w' L S) (loadCopyG MsBase cOff w' L S) := by
  unfold loadCopyG
  refine writes_append ?_ ?_
  · intro g hg; simp only [List.mem_singleton] at hg; subst hg
    simp only [AG.tgt]; unfold step1WiresNA icData; omega
  · exact writes_mono (fun i hi => by unfold step1WiresNA icNr kIC kW at *; omega)
      (copyG_writes MsBase (cOff + (kitSched S L).length + 1 + icNr w') (w' + 1))

theorem loadCopyG_touch (MsBase cOff w' L S : Nat) (hw' : 1 ≤ w') :
    Touch (fun i => (MsBase ≤ i ∧ i < MsBase + (w' + 1)) ∨
      (cOff ≤ i ∧ i < cOff + step1WiresNA w' L S)) (loadCopyG MsBase cOff w' L S) := by
  unfold loadCopyG
  refine touch_append ?_ ?_
  · intro g hg; simp only [List.mem_singleton] at hg; subst hg
    simp only [AG.all]; exact Or.inr ⟨by omega, by unfold step1WiresNA icData; omega⟩
  · exact touch_mono (fun i hi => by
      rcases hi with h1 | h2
      · exact Or.inl h1
      · exact Or.inr ⟨by omega, by unfold step1WiresNA icNr kIC kW at *; omega⟩)
      (copyG_touch MsBase (cOff + (kitSched S L).length + 1 + icNr w') (w' + 1))

theorem loadCopyG_valid (MsBase cOff w' L S : Nat)
    (hdisj : MsBase + (w' + 1) ≤ cOff ∨ cOff + step1WiresNA w' L S ≤ MsBase) :
    Valid (loadCopyG MsBase cOff w' L S) := by
  unfold loadCopyG
  refine valid_append (fun g hg => by simp at hg; subst hg; trivial) ?_
  apply copyG_valid
  unfold step1WiresNA kIC kW at hdisj
  unfold icNr
  omega

theorem loadBlockG_writes (MsBase bOff w' L S : Nat) (hw' : 1 ≤ w') :
    ∀ K, WritesIn (fun i => bOff ≤ i ∧ i < bOff + step1WiresNA w' L S * K)
      (loadBlockG MsBase bOff w' L S K)
  | 0 => fun _ h => by simp [loadBlockG] at h
  | K + 1 => by
    unfold loadBlockG
    refine writes_append ?_ ?_
    · exact writes_mono (fun i hi => ⟨hi.1, by rw [Nat.mul_succ]; omega⟩)
        (loadCopyG_writes MsBase bOff w' L S hw')
    · exact writes_mono (fun i hi => ⟨by omega, by rw [Nat.mul_succ]; omega⟩)
        (loadBlockG_writes MsBase (bOff + step1WiresNA w' L S) w' L S hw' K)

theorem loadBlockG_touch (MsBase bOff w' L S : Nat) (hw' : 1 ≤ w') :
    ∀ K, Touch (fun i => (MsBase ≤ i ∧ i < MsBase + (w' + 1)) ∨
      (bOff ≤ i ∧ i < bOff + step1WiresNA w' L S * K)) (loadBlockG MsBase bOff w' L S K)
  | 0 => fun _ h => by simp [loadBlockG] at h
  | K + 1 => by
    unfold loadBlockG
    refine touch_append ?_ ?_
    · exact touch_mono (fun i hi => by
        rcases hi with h1 | h2
        · exact Or.inl h1
        · exact Or.inr ⟨h2.1, by rw [Nat.mul_succ]; omega⟩)
        (loadCopyG_touch MsBase bOff w' L S hw')
    · exact touch_mono (fun i hi => by
        rcases hi with h1 | h2
        · exact Or.inl h1
        · exact Or.inr ⟨by omega, by rw [Nat.mul_succ]; omega⟩)
        (loadBlockG_touch MsBase (bOff + step1WiresNA w' L S) w' L S hw' K)

theorem loadBlockG_valid (MsBase bOff w' L S : Nat) :
    ∀ K, (MsBase + (w' + 1) ≤ bOff ∨ bOff + step1WiresNA w' L S * K ≤ MsBase) →
      Valid (loadBlockG MsBase bOff w' L S K)
  | 0, _ => fun _ h => by simp [loadBlockG] at h
  | K + 1, hdisj => by
    unfold loadBlockG
    refine valid_append ?_ ?_
    · exact loadCopyG_valid MsBase bOff w' L S (by rw [Nat.mul_succ] at hdisj; omega)
    · exact loadBlockG_valid MsBase (bOff + step1WiresNA w' L S) w' L S K
        (by rw [Nat.mul_succ] at hdisj; omega)

theorem loadSweepG_writes (MsBase sOff n : Nat) :
    ∀ ws, (∀ w' ∈ ws, 1 ≤ w') →
      WritesIn (fun i => sOff ≤ i ∧ i < sOff + sweepWiresR n ws) (loadSweepG MsBase sOff n ws)
  | [], _ => fun _ h => by simp [loadSweepG] at h
  | w' :: ws, hws => by
    unfold loadSweepG sweepWiresR
    refine writes_append ?_ ?_
    · exact writes_mono (fun i hi => ⟨hi.1, by unfold blockWiresR; omega⟩)
        (loadBlockG_writes MsBase sOff w' (sweepL w') (sweepS n) (hws w' List.mem_cons_self) (sweepKR n w'))
    · exact writes_mono (fun i hi => ⟨by omega, by omega⟩)
        (loadSweepG_writes MsBase (sOff + blockWiresR n w') n ws
          (fun w'' hw'' => hws w'' (List.mem_cons_of_mem _ hw'')))

theorem loadSweepG_touch (MsBase sOff n w : Nat) :
    ∀ ws, (∀ w' ∈ ws, 1 ≤ w' ∧ w' ≤ w) →
      Touch (fun i => (MsBase ≤ i ∧ i < MsBase + (w + 1)) ∨
        (sOff ≤ i ∧ i < sOff + sweepWiresR n ws)) (loadSweepG MsBase sOff n ws)
  | [], _ => fun _ h => by simp [loadSweepG] at h
  | w' :: ws, hws => by
    have hw' := hws w' List.mem_cons_self
    unfold loadSweepG sweepWiresR
    refine touch_append ?_ ?_
    · exact touch_mono (fun i hi => by
        rcases hi with h1 | h2
        · exact Or.inl ⟨h1.1, by omega⟩
        · exact Or.inr ⟨h2.1, by unfold blockWiresR; omega⟩)
        (loadBlockG_touch MsBase sOff w' (sweepL w') (sweepS n) hw'.1 (sweepKR n w'))
    · exact touch_mono (fun i hi => by
        rcases hi with h1 | h2
        · exact Or.inl h1
        · exact Or.inr ⟨by omega, by omega⟩)
        (loadSweepG_touch MsBase (sOff + blockWiresR n w') n w ws
          (fun w'' hw'' => hws w'' (List.mem_cons_of_mem _ hw'')))

theorem loadSweepG_valid (MsBase sOff n w : Nat) :
    ∀ ws, (∀ w' ∈ ws, w' ≤ w) →
      (MsBase + (w + 1) ≤ sOff ∨ sOff + sweepWiresR n ws ≤ MsBase) →
      Valid (loadSweepG MsBase sOff n ws)
  | [], _, _ => fun _ h => by simp [loadSweepG] at h
  | w' :: ws, hws, hdisj => by
    have hw' := hws w' List.mem_cons_self
    unfold loadSweepG
    unfold sweepWiresR at hdisj
    refine valid_append ?_ ?_
    · exact loadBlockG_valid MsBase sOff w' (sweepL w') (sweepS n) (sweepKR n w') (by unfold blockWiresR at hdisj; omega)
    · exact loadSweepG_valid MsBase (sOff + blockWiresR n w') n w ws
        (fun w'' hw'' => hws w'' (List.mem_cons_of_mem _ hw'')) (by omega)

theorem loadRoundOracleG_writes (MsBase qOff n : Nat) :
    WritesIn (fun i => qOff ≤ i ∧ i < qOff + roundOracleWires n) (loadRoundOracleG MsBase qOff n) :=
  loadSweepG_writes MsBase qOff n (candWidthsHalf n) (fun _ hw => by
    have := (mem_candWidthsHalf.mp hw).1; omega)

theorem loadRoundOracleG_touch (MsBase qOff n : Nat) :
    Touch (fun i => (MsBase ≤ i ∧ i < MsBase + (n + 5)) ∨
      (qOff ≤ i ∧ i < qOff + roundOracleWires n)) (loadRoundOracleG MsBase qOff n) :=
  loadSweepG_touch MsBase qOff n (n + 4) (candWidthsHalf n) (fun _ hw => by
    have := mem_candWidthsHalf.mp hw; omega)

theorem loadRoundOracleG_valid (MsBase qOff n : Nat)
    (hdisj : MsBase + (n + 5) ≤ qOff ∨ qOff + roundOracleWires n ≤ MsBase) :
    Valid (loadRoundOracleG MsBase qOff n) :=
  loadSweepG_valid MsBase qOff n (n + 4) (candWidthsHalf n) (fun _ hw => by
    have := mem_candWidthsHalf.mp hw; omega) hdisj

private theorem padBits_get_eq {m1 m2 : Nat} (xs : Bits m1) (ys : Bits m2) (i : Fin (m2 + m1)) :
    (padBits m1 xs ys).get i =
      if h : i.val < m1 then xs.get ⟨i.val, h⟩
      else ys.get ⟨i.val - m1, by have := i.isLt; omega⟩ := by
  induction xs with
  | nil => simp [padBits]
  | @cons n' b rest ih =>
    cases i with
    | mk idx hidx =>
      cases idx with
      | zero => simp only [padBits, Bits.get, Nat.zero_lt_succ, ↓reduceDIte]
      | succ k =>
        simp only [padBits, Bits.get]
        rw [ih ⟨k, Nat.lt_of_succ_lt_succ hidx⟩]
        by_cases hk : k < n'
        · simp [hk, show k + 1 < n' + 1 by omega]
        · simp [hk, show ¬ (k + 1 < n' + 1) by omega]

/-- Exact bit value of `initBasisBits w' n_sched 0` at wire `i`: `true` iff `i = n_sched + 1 + icData w'`. -/
private theorem initBasisBits_zero_get (w' n_sched : Nat) (_hw' : 1 ≤ w')
    (i : Fin ((w' + kIC w') + 1 + 1 + n_sched)) :
    (initBasisBits w' n_sched 0).get i = decide (i.val = n_sched + 1 + icData w') := by
  unfold initBasisBits
  by_cases hlt : i.val < n_sched
  · have hget : ∀ (m : Nat) (x : Bits ((w' + kIC w') + 1 + 1)) (idx : Nat) (hidx : idx < (w' + kIC w') + 1 + 1 + m),
        idx < m → (withPrefix (List.replicate m false) m x).get ⟨idx, hidx⟩ = false := by
      intro m; induction m with
      | zero => intro _ _ _ h; omega
      | succ m ih =>
        intro x idx hidx h
        cases idx with
        | zero => rfl
        | succ k => exact ih x k (Nat.lt_of_succ_lt_succ hidx) (by omega)
    rw [hget n_sched _ i.val i.isLt hlt]
    simp [show i.val ≠ n_sched + 1 + icData w' by omega]
  · have hwith : ∀ (m : Nat) (x : Bits ((w' + kIC w') + 1 + 1)) (j : Fin ((w' + kIC w') + 1 + 1)),
        (withPrefix (List.replicate m false) m x).get ⟨m + j.val, by omega⟩ = x.get j := by
      intro m; induction m with
      | zero => intro x j; simp [withPrefix]
      | succ m ih =>
        intro x j
        have heq : (⟨m + 1 + j.val, by omega⟩ : Fin ((w' + kIC w') + 1 + 1 + (m + 1))) =
            (⟨m + j.val, by omega⟩ : Fin ((w' + kIC w') + 1 + 1 + m)).succ := by
          apply Fin.ext; simp; omega
        rw [heq]; exact ih x j
    have hidx : i = ⟨n_sched + (i.val - n_sched), by omega⟩ := by apply Fin.ext; simp; omega
    rw [hidx, hwith n_sched _ ⟨i.val - n_sched, by omega⟩]
    have htail : ∀ (j : Fin ((w' + kIC w') + 1 + 1)),
        (Bits.cons false (Bits.cons false (inpReg w' 0 1))).get j =
          decide (n_sched + j.val = n_sched + 1 + icData w') := by
      intro ⟨d0, hd0⟩
      cases d0 with
      | zero =>
        change false = decide (n_sched + 0 = n_sched + 1 + icData w')
        symm; exact decide_eq_false (by omega)
      | succ r1 =>
        cases r1 with
        | zero =>
          change false = decide (n_sched + 1 = n_sched + 1 + icData w')
          symm; exact decide_eq_false (by unfold icData; omega)
        | succ r2 =>
          simp only [Bits.get]
          unfold inpReg ancA
          rw [padBits_get_eq]
          by_cases hr2 : r2 < kIC w'
          · simp only [hr2, ↓reduceDIte]
            have hmk : ∀ (a : Nat) (f : Nat → Bool) (j : Fin a), (mkBits a f).get j = f j.val := by
              intro a; induction a with
              | zero => intro _ j; exact Fin.elim0 j
              | succ a ih =>
                intro f ⟨idx, hidx⟩
                cases idx with
                | zero => rfl
                | succ k => exact ih (fun t => f (t + 1)) ⟨k, Nat.lt_of_succ_lt_succ hidx⟩
            rw [hmk]
            have hnat0 : ∀ t, natBit 0 t = false := fun t => by simp [natBit]
            simp only [hnat0, ite_self]
            symm; simp [show n_sched + (r2 + 2) ≠ n_sched + 1 + icData w' by unfold icData; omega]
          · simp only [hr2, ↓reduceDIte]
            have hnatBits : ∀ (a v : Nat) (j : Fin a), (natBits a v).get j = natBit v j.val := by
              intro a; induction a with
              | zero => intro _ j; exact Fin.elim0 j
              | succ a ih =>
                intro v ⟨idx, hidx⟩
                cases idx with
                | zero =>
                  show (v % 2 == 1) = natBit v 0
                  simp [natBit]
                | succ k =>
                  simp only [natBits, Bits.get]
                  rw [ih (v / 2) ⟨k, Nat.lt_of_succ_lt_succ hidx⟩]
                  unfold natBit
                  rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, ← Nat.div_div_eq_div_mul]
            rw [hnatBits]
            have hdiff_eq : natBit 1 (r2 - kIC w') = decide (r2 - kIC w' = 0) := by
              cases (r2 - kIC w') with
              | zero => decide
              | succ d =>
                have hdiv : 1 / 2 ^ (d + 1) = 0 := Nat.div_eq_of_lt (by
                  have : 2 ≤ 2 ^ (d + 1) := by
                    calc 2 = 2 ^ 1 := rfl
                      _ ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by omega) (by omega)
                  omega)
                simp [natBit, hdiv]
            simp only [hdiff_eq]
            have hiff : r2 - kIC w' = 0 ↔ n_sched + (r2 + 2) = n_sched + 1 + icData w' := by
              unfold icData; omega
            exact decide_eq_decide.mpr hiff
    exact htail ⟨i.val - n_sched, by omega⟩

private theorem loadNrLifted_eq_compile (M w' n_sched : Nat) :
    loadNrLifted M w' n_sched =
      compile ((w' + kIC w') + 1 + 1 + n_sched) (loadG (n_sched + 1 + icNr w') M (w' + 1)) := by
  have hgen : ∀ (m : Nat) (b V len : Nat), b + len ≤ m →
      ((compile m (loadG b V len)).map RealEnc.liftGate).map (liftN n_sched) =
        compile (m + 1 + n_sched) (loadG (n_sched + 1 + b) V len) := by
    intro m b V len; induction len generalizing b V with
    | zero => intro _; rfl
    | succ len ih =>
      intro hbl
      have h1 : loadG b V (len + 1) = (if natBit V 0 then [AG.x b] else []) ++ loadG (b + 1) (V / 2) len := rfl
      have h2 : loadG (n_sched + 1 + b) V (len + 1) =
          (if natBit V 0 then [AG.x (n_sched + 1 + b)] else []) ++ loadG (n_sched + 1 + (b + 1)) (V / 2) len := by
        simp [loadG, show n_sched + 1 + b + 1 = n_sched + 1 + (b + 1) by omega]
      rw [h1, h2]
      simp only [compile, List.flatMap_append, List.map_append]
      congr 1
      · by_cases hodd : natBit V 0 = true
        · simp only [hodd, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil]
          simp only [AG.toQ, show b < m by omega, show n_sched + 1 + b < m + 1 + n_sched by omega, ↓reduceDIte,
            List.map_cons, List.map_nil, List.cons.injEq, and_true]
          have hliftX : ∀ (k : Nat) (a : Nat) (t : Fin a),
              liftN k (.x t) = .x ⟨k + t.val, by have := t.isLt; omega⟩ := by
            intro k; induction k with
            | zero => intro _ t; simp [liftN]
            | succ k ihk =>
              intro a t
              change RealEnc.liftGate (liftN k (.x t)) = _
              rw [ihk a t]
              simp only [RealEnc.liftGate, QGate.x.injEq]
              apply Fin.ext; simp; omega
          change liftN n_sched (.x ⟨b + 1, _⟩) = .x ⟨n_sched + 1 + b, _⟩
          rw [hliftX]
          simp only [QGate.x.injEq]
          apply Fin.ext; simp; omega
        · simp [hodd]
      · exact ih (b + 1) (V / 2) (by omega)
  unfold loadNrLifted loadNrQ
  exact hgen (w' + kIC w' + 1) (icNr w') M (w' + 1) (by unfold icNr kIC kW; omega)

private theorem loadG_valid_local (b V : Nat) : ∀ len, Valid (loadG b V len)
  | 0 => fun _ h => by simp [loadG] at h
  | len + 1 => by
    unfold loadG
    refine valid_append ?_ (loadG_valid_local (b + 1) (V / 2) len)
    split
    · intro g hg; simp at hg; subst hg; trivial
    · intro _ h; simp at h

private theorem loadG_touch_local (b V : Nat) :
    ∀ len, Touch (fun i => b ≤ i ∧ i < b + len) (loadG b V len)
  | 0 => fun _ h => by simp [loadG] at h
  | len + 1 => by
    unfold loadG
    refine touch_append ?_ (touch_mono (fun i hi => ⟨by omega, by omega⟩) (loadG_touch_local (b + 1) (V / 2) len))
    split
    · intro g hg; simp at hg; subst hg; exact ⟨Nat.le_refl b, by omega⟩
    · intro _ h; simp at h

/-- Exact bit value of `baseSelectInitBitsNA M w' n_sched` at wire `i`. -/
private theorem baseSelectInitBitsNA_get (M w' n_sched : Nat) (hw' : 1 ≤ w')
    (i : Fin ((w' + kIC w') + 1 + 1 + n_sched)) :
    (baseSelectInitBitsNA M w' n_sched).get i =
      if i.val = n_sched + 1 + icData w' then true
      else if n_sched + 1 + icNr w' ≤ i.val ∧ i.val < n_sched + 1 + icNr w' + (w' + 1) then
        natBit M (i.val - (n_sched + 1 + icNr w'))
      else false := by
  unfold baseSelectInitBitsNA
  rw [loadNrLifted_eq_compile]
  have hlt := i.isLt
  have h1 : (forward (compile ((w' + kIC w') + 1 + 1 + n_sched)
      (loadG (n_sched + 1 + icNr w') M (w' + 1))) (initBasisBits w' n_sched 0)).get i =
      envOf (forward (compile ((w' + kIC w') + 1 + 1 + n_sched)
        (loadG (n_sched + 1 + icNr w') M (w' + 1))) (initBasisBits w' n_sched 0)) i.val := by
    simp [envOf, hlt]
  rw [h1, envOf_forward_compile _
    (touch_mono (fun k hk => by unfold icNr kIC kW at *; omega)
      (loadG_touch_local (n_sched + 1 + icNr w') M (w' + 1)))
    (loadG_valid_local _ _ _)]
  rw [loadG_spec (n_sched + 1 + icNr w') M (w' + 1) _ i.val]
  have hinit : envOf (initBasisBits w' n_sched 0) i.val =
      decide (i.val = n_sched + 1 + icData w') := by
    simp only [envOf, hlt, ↓reduceDIte]
    exact initBasisBits_zero_get w' n_sched hw' i
  rw [hinit]
  have hdisj : ¬ (n_sched + 1 + icNr w' ≤ n_sched + 1 + icData w' ∧
      n_sched + 1 + icData w' < n_sched + 1 + icNr w' + (w' + 1)) := by
    unfold icNr icData kIC kW; omega
  unfold lpat
  by_cases hdata : i.val = n_sched + 1 + icData w'
  · rw [hdata]; simp; left; right; unfold icNr icData kIC kW; omega
  · simp only [hdata, decide_false, ↓reduceIte, Bool.false_xor]
    by_cases hnr : n_sched + 1 + icNr w' ≤ i.val ∧ i.val < n_sched + 1 + icNr w' + (w' + 1)
    · simp [hnr.1, hnr.2]
    · simp [hnr]

private theorem loadCopyG_spec (MsBase cOff w' L S : Nat) (hw' : 1 ≤ w')
    (hdisj : MsBase + (w' + 1) ≤ cOff ∨ cOff + step1WiresNA w' L S ≤ MsBase)
    (σ : Asg) (M : Nat)
    (hM : ∀ j, j < w' + 1 → σ (MsBase + j) = natBit M j)
    (hz : ∀ j, cOff ≤ j → j < cOff + step1WiresNA w' L S → σ j = false) :
    let σ' := run (loadCopyG MsBase cOff w' L S) σ
    (∀ j : Fin (step1WiresNA w' L S),
      σ' (cOff + j.val) = (baseSelectInitBitsNA M w' (kitSched S L).length).get j) ∧
    (∀ i, (i < cOff ∨ cOff + step1WiresNA w' L S ≤ i) → σ' i = σ i) := by
  set n_sched := (kitSched S L).length
  set dWire := cOff + n_sched + 1 + icData w'
  set nrBase := cOff + n_sched + 1 + icNr w'
  have hd_in : cOff ≤ dWire ∧ dWire < cOff + step1WiresNA w' L S := by
    dsimp only [dWire, n_sched]; unfold step1WiresNA icData; omega
  have hd_out_nr : dWire < nrBase ∨ nrBase + (w' + 1) ≤ dWire := by
    dsimp only [dWire, nrBase]; unfold icData icNr kIC kW; omega
  have hd_out_Ms : dWire < MsBase ∨ MsBase + (w' + 1) ≤ dWire := by omega
  have hMs_nr : MsBase + (w' + 1) ≤ nrBase ∨ nrBase + (w' + 1) ≤ MsBase := by
    dsimp only [nrBase, n_sched]; unfold step1WiresNA kIC kW at hdisj; unfold icNr; omega
  constructor
  · intro j
    simp only [loadCopyG, run_append, run_cons, run_nil]
    rw [copyG_spec MsBase nrBase (w' + 1) hMs_nr _ (cOff + j.val)]
    rw [baseSelectInitBitsNA_get M w' n_sched hw' j]
    by_cases h1 : j.val = n_sched + 1 + icData w'
    · have hj_eq : cOff + j.val = dWire := by omega
      have hnot_nr : ¬ (nrBase ≤ dWire ∧ dWire < nrBase + (w' + 1)) := by omega
      rw [hj_eq, ite_eq_right_iff.mpr (fun h => False.elim (hnot_nr h)), ite_eq_left_iff.mpr (fun h => False.elim (h h1))]
      simp only [AG.step, dWire, n_sched, ↓reduceIte,
        hz (cOff + (kitSched S L).length + 1 + icData w') hd_in.1 hd_in.2, Bool.not_false]
    · simp only [h1, ↓reduceIte]
      have hj_ne : cOff + j.val ≠ dWire := by omega
      by_cases h2 : n_sched + 1 + icNr w' ≤ j.val ∧ j.val < n_sched + 1 + icNr w' + (w' + 1)
      · have h2' : nrBase ≤ cOff + j.val ∧ cOff + j.val < nrBase + (w' + 1) := by omega
        have hms_ne : MsBase + (cOff + j.val - nrBase) ≠ dWire := by omega
        simp only [h2, h2', and_self, ↓reduceIte, AG.step,
          show cOff + j.val ≠ cOff + (kitSched S L).length + 1 + icData w' from hj_ne,
          show MsBase + (cOff + j.val - nrBase) ≠ cOff + (kitSched S L).length + 1 + icData w' from hms_ne,
          hz (cOff + j.val) (by omega) (by have := j.isLt; omega), Bool.false_xor]
        have hsub : cOff + j.val - nrBase = j.val - (n_sched + 1 + icNr w') := by omega
        rw [hsub]
        exact hM _ (by omega)
      · have h2' : ¬ (nrBase ≤ cOff + j.val ∧ cOff + j.val < nrBase + (w' + 1)) := by omega
        simp only [h2, h2', ↓reduceIte, AG.step,
          show cOff + j.val ≠ cOff + (kitSched S L).length + 1 + icData w' from hj_ne,
          hz (cOff + j.val) (by omega) (by have := j.isLt; omega)]
  · intro i hi
    have hpres : ∀ (L' : List AG) (Q : Nat → Prop), WritesIn Q L' → ∀ τ, ¬ Q i → run L' τ i = τ i := by
      intro L' Q hQ; induction L' with
      | nil => intro _ _; rfl
      | cons g rest ih =>
        intro τ hni
        rw [run_cons, ih (fun g' h' => hQ g' (List.mem_cons_of_mem _ h')) (g.step τ) hni]
        have hgt := hQ g List.mem_cons_self
        have hne : i ≠ g.tgt := fun heq => hni (heq ▸ hgt)
        cases g <;> simp [AG.step, AG.tgt] at hne ⊢ <;> simp [hne]
    exact hpres _ _ (loadCopyG_writes MsBase cOff w' L S hw') σ (by omega)

private theorem loadBlockG_spec (MsBase bOff w' L S : Nat) (hw' : 1 ≤ w') :
    ∀ (K : Nat) (_hdisj : MsBase + (w' + 1) ≤ bOff ∨ bOff + step1WiresNA w' L S * K ≤ MsBase)
      (σ : Asg) (M : Nat)
      (_hM : ∀ j, j < w' + 1 → σ (MsBase + j) = natBit M j)
      (_hz : ∀ j, bOff ≤ j → j < bOff + step1WiresNA w' L S * K → σ j = false),
      let σ' := run (loadBlockG MsBase bOff w' L S K) σ
      (∀ j : Fin (step1WiresNA w' L S * K),
        σ' (bOff + j.val) = (packBits (baseSelectInitBitsNA M w' (kitSched S L).length) K).get j) ∧
      (∀ i, (i < bOff ∨ bOff + step1WiresNA w' L S * K ≤ i) → σ' i = σ i)
  | 0, _, _, _, _, _ => ⟨fun j => Fin.elim0 j, fun _ _ => rfl⟩
  | K + 1, hdisj, σ, M, hM, hz => by
    set m1 := step1WiresNA w' L S
    have hdisj1 : MsBase + (w' + 1) ≤ bOff ∨ bOff + m1 ≤ MsBase := by rw [Nat.mul_succ] at hdisj; omega
    have hdisj2 : MsBase + (w' + 1) ≤ bOff + m1 ∨ bOff + m1 + m1 * K ≤ MsBase := by
      rw [Nat.mul_succ] at hdisj; omega
    have hc := loadCopyG_spec MsBase bOff w' L S hw' hdisj1 σ M hM
      (fun j h1 h2 => hz j h1 (by rw [Nat.mul_succ]; omega))
    set σ1 := run (loadCopyG MsBase bOff w' L S) σ
    have hM1 : ∀ j, j < w' + 1 → σ1 (MsBase + j) = natBit M j := fun j hj => by
      rw [hc.2 (MsBase + j) (by omega)]; exact hM j hj
    have hz1 : ∀ j, bOff + m1 ≤ j → j < bOff + m1 + m1 * K → σ1 j = false := fun j h1 h2 => by
      rw [hc.2 j (by omega)]; exact hz j (by omega) (by rw [Nat.mul_succ]; omega)
    have hr := loadBlockG_spec MsBase (bOff + m1) w' L S hw' K hdisj2 σ1 M hM1 hz1
    simp only [loadBlockG, run_append]
    constructor
    · intro j
      show run (loadBlockG MsBase (bOff + m1) w' L S K) σ1 (bOff + j.val) =
        (padBits m1 (baseSelectInitBitsNA M w' (kitSched S L).length)
          (packBits (baseSelectInitBitsNA M w' (kitSched S L).length) K)).get j
      rw [padBits_get_eq]
      by_cases hlt : j.val < m1
      · simp only [hlt, ↓reduceDIte]
        rw [hr.2 (bOff + j.val) (by omega)]
        exact hc.1 ⟨j.val, hlt⟩
      · simp only [hlt, ↓reduceDIte]
        have hlt2 : j.val - m1 < m1 * K := by
          have hjlt : j.val < m1 * K + m1 := Nat.lt_of_lt_of_eq j.isLt (Nat.mul_succ m1 K)
          omega
        have hidx : bOff + j.val = (bOff + m1) + (⟨j.val - m1, hlt2⟩ : Fin (m1 * K)).val := by simp; omega
        rw [hidx]
        exact hr.1 ⟨j.val - m1, hlt2⟩
    · intro i hi
      rw [Nat.mul_succ] at hi
      have h1 : i < bOff + m1 ∨ bOff + m1 + step1WiresNA w' L S * K ≤ i := by
        have : m1 * K = step1WiresNA w' L S * K := rfl
        have : m1 = step1WiresNA w' L S := rfl
        omega
      have h2 : i < bOff ∨ bOff + step1WiresNA w' L S ≤ i := by
        have : m1 = step1WiresNA w' L S := rfl
        omega
      rw [hr.2 i h1, hc.2 i h2]

private theorem loadSweepG_spec (MsBase sOff n w : Nat) :
    ∀ (ws : List Nat) (_hws : ∀ w' ∈ ws, 1 ≤ w' ∧ w' ≤ w)
      (_hdisj : MsBase + (w + 1) ≤ sOff ∨ sOff + sweepWiresR n ws ≤ MsBase)
      (σ : Asg) (M : Nat)
      (_hM : ∀ j, j < w + 1 → σ (MsBase + j) = natBit M j)
      (_hz : ∀ j, sOff ≤ j → j < sOff + sweepWiresR n ws → σ j = false),
      let σ' := run (loadSweepG MsBase sOff n ws) σ
      (∀ j : Fin (sweepWiresR n ws), σ' (sOff + j.val) = (sweepInitBitsR M n ws).get j) ∧
      (∀ i, (i < sOff ∨ sOff + sweepWiresR n ws ≤ i) → σ' i = σ i)
  | [], _, _, _, _, _, _ => ⟨fun j => Fin.elim0 j, fun _ _ => rfl⟩
  | w' :: ws, hws, hdisj, σ, M, hM, hz => by
    have hw' := hws w' List.mem_cons_self
    set bw := blockWiresR n w'
    have hsw : sweepWiresR n (w' :: ws) = sweepWiresR n ws + bw := rfl
    have hbw_eq : bw = step1WiresNA w' (sweepL w') (sweepS n) * sweepKR n w' := rfl
    rw [hsw] at hdisj hz
    have hb := loadBlockG_spec MsBase sOff w' (sweepL w') (sweepS n) hw'.1 (sweepKR n w')
      (by omega) σ M (fun j hj => hM j (by omega)) (fun j h1 h2 => hz j h1 (by omega))
    set σ1 := run (loadBlockG MsBase sOff w' (sweepL w') (sweepS n) (sweepKR n w')) σ
    have hM1 : ∀ j, j < w + 1 → σ1 (MsBase + j) = natBit M j := fun j hj => by
      rw [hb.2 (MsBase + j) (by omega)]; exact hM j hj
    have hz1 : ∀ j, sOff + bw ≤ j → j < sOff + bw + sweepWiresR n ws → σ1 j = false := fun j h1 h2 => by
      rw [hb.2 j (by omega)]; exact hz j (by omega) (by omega)
    have hr := loadSweepG_spec MsBase (sOff + bw) n w ws
      (fun w'' h'' => hws w'' (List.mem_cons_of_mem _ h'')) (by omega) σ1 M hM1 hz1
    simp only [loadSweepG, run_append]
    constructor
    · intro j
      have hpad := padBits_get_eq (blockInitBitsR M n w') (sweepInitBitsR M n ws) ⟨j.val, j.isLt⟩
      change run (loadSweepG MsBase (sOff + bw) n ws) σ1 (sOff + j.val) =
        (padBits bw (blockInitBitsR M n w') (sweepInitBitsR M n ws)).get ⟨j.val, j.isLt⟩
      rw [hpad]
      by_cases hlt : j.val < blockWiresR n w'
      · simp only [hlt, ↓reduceDIte]
        rw [hr.2 (sOff + j.val) (by dsimp only [bw]; omega)]
        exact hb.1 ⟨j.val, hlt⟩
      · simp only [hlt, ↓reduceDIte]
        have hlt2 : j.val - blockWiresR n w' < sweepWiresR n ws := by
          have hjlt : j.val < sweepWiresR n ws + blockWiresR n w' := j.isLt
          omega
        have hidx : sOff + j.val = (sOff + bw) + (⟨j.val - blockWiresR n w', hlt2⟩ : Fin (sweepWiresR n ws)).val := by
          change sOff + j.val = (sOff + blockWiresR n w') + (j.val - blockWiresR n w'); omega
        rw [hidx]
        exact hr.1 ⟨j.val - blockWiresR n w', hlt2⟩
    · intro i hi
      rw [hsw] at hi
      rw [hr.2 i (by omega), hb.2 i (by omega)]

/-- **PROVED.** `loadRoundOracleG` loads `roundOracleInitBits M n` into `[qOff, qOff + roundOracleWires n)`
    and leaves every wire outside `[qOff, qOff + roundOracleWires n)` untouched. -/
theorem loadRoundOracleG_spec (MsBase qOff n : Nat)
    (hdisj : MsBase + (n + 5) ≤ qOff ∨ qOff + roundOracleWires n ≤ MsBase)
    (σ : Asg) (M : Nat)
    (hM : val σ MsBase (n + 5) = M)
    (hz : ∀ j, qOff ≤ j → j < qOff + roundOracleWires n → σ j = false) :
    let σ' := run (loadRoundOracleG MsBase qOff n) σ
    (∀ j : Fin (roundOracleWires n), σ' (qOff + j.val) = (roundOracleInitBits M n).get j) ∧
    (∀ i, (i < qOff ∨ qOff + roundOracleWires n ≤ i) → σ' i = σ i) := by
  have hMbits : ∀ j, j < n + 5 → σ (MsBase + j) = natBit M j := by
    intro j hj; rw [← hM]
    have hnat : ∀ (m b k : Nat) (τ : Asg), k < m → natBit (val τ b m) k = τ (b + k) := by
      intro m; induction m with
      | zero => intro _ _ _ hk; omega
      | succ m ih =>
        intro b k τ hk
        cases k with
        | zero =>
          simp only [natBit, Nat.pow_zero, Nat.div_one, Nat.add_zero, val]
          rw [Nat.add_mul_mod_self_left]; cases τ b <;> decide
        | succ k' =>
          have hdiv : val τ b (m + 1) / 2 = val τ (b + 1) m := by
            simp only [val]; cases τ b <;> simp <;> omega
          unfold natBit
          rw [Nat.pow_succ, Nat.mul_comm (2 ^ k') 2, ← Nat.div_div_eq_div_mul, hdiv]
          have := ih (b + 1) k' τ (by omega)
          rw [show b + 1 + k' = b + (k' + 1) by omega] at this
          exact this
    exact (hnat (n + 5) MsBase j σ hj).symm
  exact loadSweepG_spec MsBase qOff n (n + 4) (candWidthsHalf n)
    (fun _ hw => by have := mem_candWidthsHalf.mp hw; omega) hdisj σ M hMbits hz


/-! ### Part 3b: `extractDivisorG`, `bfsStepDivG`, and `finalCheckG` -/

/-- Total number of `(w', j)` copies in one round oracle. -/
def totalCopies (n : Nat) : Nat := ((candWidthsHalf n).map (sweepKR n)).sum

theorem totalCopies_poly (n : Nat) : totalCopies n ≤ 120 * (n + 1) ^ 3 := by
  unfold totalCopies
  have hlen : (candWidthsHalf n).length ≤ n + 1 := by
    unfold candWidthsHalf; rw [List.length_range']; omega
  have hmem : ∀ x ∈ (candWidthsHalf n).map (sweepKR n), x ≤ 120 * (n + 1) ^ 2 := by
    intro x hx
    obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hx
    have hle := candWidthsHalf_le hw'
    unfold sweepKR ampR
    have h1 : 15 * (2 * (n + 4)) ≤ 120 * (n + 1) := by omega
    have h2 : w' ≤ n + 1 := by omega
    calc 15 * (2 * (n + 4)) * w' ≤ (120 * (n + 1)) * (n + 1) := Nat.mul_le_mul h1 h2
      _ = 120 * (n + 1) ^ 2 := by rw [Nat.pow_two]; ac_rfl
  have hsum : ∀ (l : List Nat) (B : Nat), (∀ x ∈ l, x ≤ B) → l.sum ≤ l.length * B := by
    intro l B hl; induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
      have ha := hl a List.mem_cons_self
      have ht := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      omega
  have hs := hsum _ _ hmem
  rw [List.length_map] at hs
  calc ((candWidthsHalf n).map (sweepKR n)).sum
      ≤ (candWidthsHalf n).length * (120 * (n + 1) ^ 2) := hs
    _ ≤ (n + 1) * (120 * (n + 1) ^ 2) := Nat.mul_le_mul_right _ hlen
    _ = 120 * (n + 1) ^ 3 := by
        rw [show (n + 1) ^ 3 = (n + 1) * (n + 1) ^ 2 from Nat.pow_succ']; ac_rfl

/-- Reusable clean scratch offsets for `extractDivisorG`. -/
def extOsW (n : Nat) : Nat := 2 * (n + 1) * sweepS n
def extOsOff : Nat := 0
def extAOff (n : Nat) : Nat := extOsW n
def extQOff (n : Nat) : Nat := extOsW n + (n + 5)
def extCOff (n : Nat) : Nat := extOsW n + 2 * (n + 5)
def extDOff (n : Nat) : Nat := extOsW n + 3 * (n + 5)
def extFZOff (n : Nat) : Nat := extOsW n + 4 * (n + 5)
def extFNzOff (n : Nat) : Nat := extOsW n + 4 * (n + 5) + 1
def extSubOff (n : Nat) : Nat := extOsW n + 4 * (n + 5) + 2

def extSubW (n : Nat) : Nat :=
  max (kitaevDecodeSize (kitaevCounterWidth (sweepS n)))
    (max (findSplitDivisorSize (n + 4) (2 * n + 11)) (n + 5))

def extractWorkSize (n : Nat) : Nat := extSubOff n + extSubW n

theorem extractWorkSize_poly (n : Nat) : extractWorkSize n ≤ 1200000 * (n + 1) ^ 4 := by
  unfold extractWorkSize extSubOff extSubW extOsW
  have hS : sweepS n ≤ 18432 * (n + 1) := by unfold sweepS; omega
  have hos : 2 * (n + 1) * sweepS n ≤ 36864 * (n + 1) ^ 2 := by
    calc 2 * (n + 1) * sweepS n ≤ 2 * (n + 1) * (18432 * (n + 1)) := Nat.mul_le_mul_left _ hS
      _ = 36864 * (n + 1) ^ 2 := by rw [show 36864 = 2 * 18432 by omega, Nat.pow_two]; ac_rfl
  have hcw : kitaevCounterWidth (sweepS n) ≤ 2 * sweepS n + 2 := by
    unfold kitaevCounterWidth
    have := Nat.log2_le_self (2 * sweepS n + 1)
    omega
  have hkd : kitaevDecodeSize (kitaevCounterWidth (sweepS n)) ≤ 260000 * (n + 1) := by
    unfold kitaevDecodeSize; omega
  have hfsd := findSplitDivisorSize_poly (n + 4) (2 * n + 11)
  have hn5 : n + 4 + 1 ≤ 5 * (n + 1) := by omega
  have hT : 36 * (2 * n + 11) + 450 ≤ 850 * (n + 1) := by omega
  have hpow3 : (n + 4 + 1) ^ 3 ≤ 125 * (n + 1) ^ 3 := by
    have h1 := Nat.pow_le_pow_left hn5 3
    rw [Nat.mul_pow] at h1
    simpa [show 5 ^ 3 = 125 by omega] using h1
  have hfsd' : findSplitDivisorSize (n + 4) (2 * n + 11) ≤ 106250 * (n + 1) ^ 4 := by
    calc findSplitDivisorSize (n + 4) (2 * n + 11)
        ≤ (36 * (2 * n + 11) + 450) * (n + 4 + 1) ^ 3 := hfsd
      _ ≤ (850 * (n + 1)) * (125 * (n + 1) ^ 3) := Nat.mul_le_mul hT hpow3
      _ = 106250 * (n + 1) ^ 4 := by
          rw [show 106250 = 850 * 125 by omega,
              show (n + 1) ^ 4 = (n + 1) * (n + 1) ^ 3 from Nat.pow_succ']; ac_rfl
  have hp1 : n + 1 ≤ (n + 1) ^ 4 := by
    have : 1 ≤ (n + 1) ^ 3 := Nat.one_le_pow 3 (n + 1) (Nat.succ_pos n)
    calc n + 1 = (n + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ (n + 1) * (n + 1) ^ 3 := Nat.mul_le_mul_left _ this
      _ = (n + 1) ^ 4 := (Nat.pow_succ').symm
  have hp2 : (n + 1) ^ 2 ≤ (n + 1) ^ 4 := by
    have : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow 2 (n + 1) (Nat.succ_pos n)
    calc (n + 1) ^ 2 = (n + 1) ^ 2 * 1 := (Nat.mul_one _).symm
      _ ≤ (n + 1) ^ 2 * (n + 1) ^ 2 := Nat.mul_le_mul_left _ this
      _ = (n + 1) ^ 4 := by rw [← Nat.pow_add]
  omega

/-- Forward half of one copy's divisor extraction (reads `cOff`, writes only to `p .. p + extractWorkSize n - 1`). -/
def extractCopyFwdG (MsBase cOff w' n p : Nat) : List AG :=
  let S := sweepS n
  let L := sweepL w'
  let cw := kitaevCounterWidth S
  copyG cOff (p + extOsOff) (2 * L * S) ++
  kitaevDecodeG (p + extOsOff) (p + extCOff n) S L cw (p + extSubOff n) ++
  copyG (cOff + 2 * L * S + 1 + icAb w') (p + extAOff n) w' ++
  [AG.x (p + extQOff n + (L + 3))] ++
  findSplitDivisorG MsBase (p + extAOff n) (p + extQOff n) (p + extCOff n) (p + extDOff n)
    (n + 4) (2 * n + 11) (p + extSubOff n)

/-- Middle half of one copy's divisor extraction: if `outD == 0 ∧ dTmp ≠ 0`, sets `fl = true`
    and copies `dTmp` into `outD`, restoring `fOutZ, fDNz, sub` to `false`. -/
def extractCopyMidG (outD fl n p : Nat) : List AG :=
  let fZ := p + extFZOff n
  let fNz := p + extFNzOff n
  let sub := p + extSubOff n
  let dTmp := p + extDOff n
  isZeroG outD fZ (n + 5) sub ++
  isZeroG dTmp fNz (n + 5) sub ++
  [AG.x fNz, AG.ccx fZ fNz fl, AG.x fNz] ++
  (isZeroG dTmp fNz (n + 5) sub).reverse ++
  (isZeroG outD fZ (n + 5) sub).reverse ++
  ccopyG fl dTmp outD (n + 5)

/-- Clean-ancilla divisor extraction from one copy `(w', j)` at offset `cOff` with flag `fl`. -/
def extractCopyG (MsBase cOff outD fl w' n p : Nat) : List AG :=
  extractCopyFwdG MsBase cOff w' n p ++
  extractCopyMidG outD fl n p ++
  (extractCopyFwdG MsBase cOff w' n p).reverse

/-- Scan `K` consecutive copies of width `w'` starting at `bOff`, using flags `rfBase .. rfBase + K - 1`. -/
def extractBlockG (MsBase bOff outD rfBase w' n p : Nat) : Nat → List AG
  | 0 => []
  | K + 1 =>
    extractCopyG MsBase bOff outD rfBase w' n p ++
      extractBlockG MsBase (bOff + step1WiresNA w' (sweepL w') (sweepS n)) outD (rfBase + 1) w' n p K

/-- Scan all candidate-width blocks in `ws`. -/
def extractSweepG (MsBase sOff outD rfBase n p : Nat) : List Nat → List AG
  | [] => []
  | w' :: ws =>
    extractBlockG MsBase sOff outD rfBase w' n p (sweepKR n w') ++
      extractSweepG MsBase (sOff + blockWiresR n w') outD (rfBase + sweepKR n w') n p ws

/-- Clean-ancilla divisor extractor over the entire round oracle `Q_s` at offset `qOff`. -/
def extractDivisorG (MsBase qOff outD rfBase n p : Nat) : List AG :=
  extractSweepG MsBase qOff outD rfBase n p (candWidthsHalf n)

theorem length_extractCopyG_poly (MsBase cOff outD fl w' n p : Nat) (hw' : w' ≤ n / 2) :
    (extractCopyG MsBase cOff outD fl w' n p).length ≤ 60000000000 * (n + 1) ^ 7 := by
  have hS : sweepS n ≤ 18432 * (n + 1) := by unfold sweepS; omega
  have hL : sweepL w' ≤ n + 1 := by unfold sweepL; omega
  have hLpos : 0 < sweepL w' := by unfold sweepL; omega
  have hcw : kitaevCounterWidth (sweepS n) ≤ 36866 * (n + 1) := by
    unfold kitaevCounterWidth; have := Nat.log2_le_self (2 * sweepS n + 1); omega
  have hkd := length_kitaevDecodeG_poly (p + extOsOff) (p + extCOff n) (sweepS n)
    (sweepL w') (kitaevCounterWidth (sweepS n)) (p + extSubOff n) hLpos
  have hfsd := length_findSplitDivisorG_poly MsBase (p + extAOff n) (p + extQOff n)
    (p + extCOff n) (p + extDOff n) (n + 4) (2 * n + 11) (p + extSubOff n)
  have hkd_b : (kitaevDecodeG (p + extOsOff) (p + extCOff n) (sweepS n)
      (sweepL w') (kitaevCounterWidth (sweepS n)) (p + extSubOff n)).length ≤
      9000000000 * (n + 1) ^ 3 := by
    have h1 : 12 * kitaevCounterWidth (sweepS n) + 8 ≤ 450000 * (n + 1) := by omega
    have h2 : sweepS n * (12 * kitaevCounterWidth (sweepS n) + 8) ≤ 8294400000 * (n + 1) ^ 2 := by
      calc sweepS n * (12 * kitaevCounterWidth (sweepS n) + 8)
          ≤ (18432 * (n + 1)) * (450000 * (n + 1)) := Nat.mul_le_mul hS h1
        _ = 8294400000 * (n + 1) ^ 2 := by
            rw [show 8294400000 = 18432 * 450000 by omega, Nat.pow_two]; ac_rfl
    have h3 : 352 * kitaevCounterWidth (sweepS n) + 155 ≤ 13000000 * (n + 1) ^ 2 := by
      have hp : n + 1 ≤ (n + 1) ^ 2 := by
        calc n + 1 = (n + 1) * 1 := (Nat.mul_one _).symm
          _ ≤ (n + 1) * (n + 1) := Nat.mul_le_mul_left _ (Nat.succ_pos n)
          _ = (n + 1) ^ 2 := (Nat.pow_two _).symm
      omega
    calc (kitaevDecodeG _ _ _ _ _ _).length
        ≤ sweepL w' * (sweepS n * (12 * kitaevCounterWidth (sweepS n) + 8) +
            352 * kitaevCounterWidth (sweepS n) + 155) + 1 := hkd
      _ ≤ (n + 1) * (8307400000 * (n + 1) ^ 2) + 1 := by
          have hmid : sweepS n * (12 * kitaevCounterWidth (sweepS n) + 8) +
              352 * kitaevCounterWidth (sweepS n) + 155 ≤ 8307400000 * (n + 1) ^ 2 := by omega
          exact Nat.add_le_add_right (Nat.mul_le_mul hL hmid) 1
      _ ≤ 9000000000 * (n + 1) ^ 3 := by
          have h13 : 1 ≤ (n + 1) ^ 3 := Nat.one_le_pow 3 (n + 1) (Nat.succ_pos n)
          rw [show (n + 1) * (8307400000 * (n + 1) ^ 2) = 8307400000 * (n + 1) ^ 3 by
            rw [show (n + 1) ^ 3 = (n + 1) * (n + 1) ^ 2 from Nat.pow_succ']; ac_rfl]
          omega
  have hfsd_b : (findSplitDivisorG MsBase (p + extAOff n) (p + extQOff n) (p + extCOff n) (p + extDOff n)
      (n + 4) (2 * n + 11) (p + extSubOff n)).length ≤ 5000000000 * (n + 1) ^ 7 := by
    have hn5 : n + 4 + 1 ≤ 5 * (n + 1) := by omega
    have hpow5 : (n + 4 + 1) ^ 5 ≤ 3125 * (n + 1) ^ 5 := by
      have h1 := Nat.pow_le_pow_left hn5 5
      rw [Nat.mul_pow] at h1
      simpa [show 5 ^ 5 = 3125 by omega] using h1
    have hT2 : (2 * n + 11) ^ 2 ≤ 121 * (n + 1) ^ 2 := by
      have h1 := Nat.pow_le_pow_left (show 2 * n + 11 ≤ 11 * (n + 1) by omega) 2
      rw [Nat.mul_pow] at h1
      simpa [show 11 ^ 2 = 121 by omega] using h1
    have hTlin : 36000 * (2 * n + 11) + 54000 ≤ 450000 * (n + 1) ^ 2 := by
      have hp : n + 1 ≤ (n + 1) ^ 2 := by
        calc n + 1 = (n + 1) * 1 := (Nat.mul_one _).symm
          _ ≤ (n + 1) * (n + 1) := Nat.mul_le_mul_left _ (Nat.succ_pos n)
          _ = (n + 1) ^ 2 := (Nat.pow_two _).symm
      omega
    have hTtot : 6400 * (2 * n + 11) ^ 2 + 36000 * (2 * n + 11) + 54000 ≤ 1300000 * (n + 1) ^ 2 := by
      have h64 : 6400 * (2 * n + 11) ^ 2 ≤ 774400 * (n + 1) ^ 2 := by
        calc 6400 * (2 * n + 11) ^ 2 ≤ 6400 * (121 * (n + 1) ^ 2) := Nat.mul_le_mul_left _ hT2
          _ = 774400 * (n + 1) ^ 2 := by rw [← Nat.mul_assoc]
      calc 6400 * (2 * n + 11) ^ 2 + 36000 * (2 * n + 11) + 54000
          = 6400 * (2 * n + 11) ^ 2 + (36000 * (2 * n + 11) + 54000) := Nat.add_assoc _ _ _
        _ ≤ 774400 * (n + 1) ^ 2 + 450000 * (n + 1) ^ 2 := Nat.add_le_add h64 hTlin
        _ = (774400 + 450000) * (n + 1) ^ 2 := (Nat.add_mul _ _ _).symm
        _ ≤ 1300000 * (n + 1) ^ 2 := Nat.mul_le_mul_right _ (Nat.le_of_ble_eq_true rfl)
    calc (findSplitDivisorG _ _ _ _ _ _ _ _).length
        ≤ (6400 * (2 * n + 11) ^ 2 + 36000 * (2 * n + 11) + 54000) * (n + 4 + 1) ^ 5 := hfsd
      _ ≤ (1300000 * (n + 1) ^ 2) * (3125 * (n + 1) ^ 5) := Nat.mul_le_mul hTtot hpow5
      _ = 4062500000 * (n + 1) ^ 7 := by
          rw [show 4062500000 = 1300000 * 3125 by omega,
              show (n + 1) ^ 7 = (n + 1) ^ 2 * (n + 1) ^ 5 by rw [← Nat.pow_add]]; ac_rfl
      _ ≤ 5000000000 * (n + 1) ^ 7 := Nat.mul_le_mul_right _ (Nat.le_of_ble_eq_true rfl)
  have hiz_len : ∀ A out m sub, (isZeroG A out m sub).length ≤ 4 * m + 1 := by
    intro A out m sub; unfold isZeroG
    split
    · simp
    · simp only [List.length_append, List.length_reverse, List.length_singleton]
      have hnot : ∀ k b, (notG b k).length = k := by
        intro k; induction k with | zero => intro _; rfl | succ k ih => intro b; simp [notG, ih]
      have hand : ∀ k a b, (andChainAux a b k).length ≤ k := by
        intro k; induction k with
        | zero => intro _ _; simp [andChainAux]
        | succ k ih =>
          intro a b; cases k with
          | zero => simp [andChainAux]
          | succ k' =>
            simp only [andChainAux, List.length_append, List.length_singleton]
            have := ih a b; omega
      have := hnot m A; have := hand m A sub; omega
  have hcop1 : 2 * sweepL w' * sweepS n ≤ 36864 * (n + 1) ^ 2 := by
    calc 2 * sweepL w' * sweepS n ≤ 2 * (n + 1) * (18432 * (n + 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 hL) hS
      _ = 36864 * (n + 1) ^ 2 := by rw [show 36864 = 2 * 18432 by omega, Nat.pow_two]; ac_rfl
  have hp37 : (n + 1) ^ 3 ≤ (n + 1) ^ 7 := by
    have : 1 ≤ (n + 1) ^ 4 := Nat.one_le_pow 4 (n + 1) (Nat.succ_pos n)
    calc (n + 1) ^ 3 = (n + 1) ^ 3 * 1 := (Nat.mul_one _).symm
      _ ≤ (n + 1) ^ 3 * (n + 1) ^ 4 := Nat.mul_le_mul_left _ this
      _ = (n + 1) ^ 7 := by rw [← Nat.pow_add]
  have hp27 : (n + 1) ^ 2 ≤ (n + 1) ^ 7 := by
    have : 1 ≤ (n + 1) ^ 5 := Nat.one_le_pow 5 (n + 1) (Nat.succ_pos n)
    calc (n + 1) ^ 2 = (n + 1) ^ 2 * 1 := (Nat.mul_one _).symm
      _ ≤ (n + 1) ^ 2 * (n + 1) ^ 5 := Nat.mul_le_mul_left _ this
      _ = (n + 1) ^ 7 := by rw [← Nat.pow_add]
  have hp17 : n + 1 ≤ (n + 1) ^ 7 := by
    have : 1 ≤ (n + 1) ^ 6 := Nat.one_le_pow 6 (n + 1) (Nat.succ_pos n)
    calc n + 1 = (n + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ (n + 1) * (n + 1) ^ 6 := Nat.mul_le_mul_left _ this
      _ = (n + 1) ^ 7 := (Nat.pow_succ').symm
  unfold extractCopyG extractCopyFwdG extractCopyMidG
  simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil,
    length_copyG_local, length_ccopyG_local]
  have hz1 := hiz_len outD (p + extFZOff n) (n + 5) (p + extSubOff n)
  have hz2 := hiz_len (p + extDOff n) (p + extFNzOff n) (n + 5) (p + extSubOff n)
  have h17 : 1 ≤ (n + 1) ^ 7 := Nat.one_le_pow 7 (n + 1) (Nat.succ_pos n)
  omega

theorem length_extractDivisorG_poly (MsBase qOff outD rfBase n p : Nat) :
    (extractDivisorG MsBase qOff outD rfBase n p).length ≤ 7200000000000 * (n + 1) ^ 10 := by
  have hblk : ∀ (bOff rf w' K : Nat), w' ≤ n / 2 →
      (extractBlockG MsBase bOff outD rf w' n p K).length ≤ K * (60000000000 * (n + 1) ^ 7) := by
    intro bOff rf w' K hw'
    induction K generalizing bOff rf with
    | zero => simp [extractBlockG]
    | succ K ih =>
      unfold extractBlockG
      rw [List.length_append, Nat.succ_mul]
      have h1 := length_extractCopyG_poly MsBase bOff outD rf w' n p hw'
      have h2 := ih (bOff + step1WiresNA w' (sweepL w') (sweepS n)) (rf + 1)
      omega
  have hsw : ∀ (ws : List Nat) (sOff rf : Nat), (∀ w' ∈ ws, w' ≤ n / 2) →
      (extractSweepG MsBase sOff outD rf n p ws).length ≤
        (ws.map (sweepKR n)).sum * (60000000000 * (n + 1) ^ 7) := by
    intro ws; induction ws with
    | nil => intro _ _ _; simp [extractSweepG]
    | cons w' ws ih =>
      intro sOff rf hws
      rw [extractSweepG, List.length_append, List.map_cons, List.sum_cons, Nat.add_mul]
      have h1 := hblk sOff rf w' (sweepKR n w') (hws w' List.mem_cons_self)
      have h2 := ih (sOff + blockWiresR n w') (rf + sweepKR n w')
        (fun w'' h'' => hws w'' (List.mem_cons_of_mem _ h''))
      exact Nat.add_le_add h1 h2
  have hmain := hsw (candWidthsHalf n) qOff rfBase (fun _ hw => candWidthsHalf_le hw)
  have htc := totalCopies_poly n
  unfold totalCopies at htc
  unfold extractDivisorG
  calc (extractSweepG MsBase qOff outD rfBase n p (candWidthsHalf n)).length
      ≤ ((candWidthsHalf n).map (sweepKR n)).sum * (60000000000 * (n + 1) ^ 7) := hmain
    _ ≤ (120 * (n + 1) ^ 3) * (60000000000 * (n + 1) ^ 7) := Nat.mul_le_mul_right _ htc
    _ = 7200000000000 * (n + 1) ^ 10 := by
        rw [show 7200000000000 = 120 * 60000000000 by omega,
            show (n + 1) ^ 10 = (n + 1) ^ 3 * (n + 1) ^ 7 by rw [← Nat.pow_add]]; ac_rfl



private theorem run_bennett_disjoint_local {W : Nat → Prop} [DecidablePred W] {σ : Asg}
    (fwd mid : List AG) (hvf : Valid fwd)
    (htf : Touch (fun i => ¬ W i) fwd)
    (hmid_out : ∀ i, ¬ W i → run mid (run fwd σ) i = run fwd σ i) :
    run (fwd ++ mid ++ fwd.reverse) σ = fun i =>
      if W i then run mid (run fwd σ) i else σ i := by
  rw [run_append, run_append]
  have htrev : Touch (fun i => ¬ W i) fwd.reverse := touch_reverse htf
  have hwr_rev : WritesIn (fun i => ¬ W i) fwd.reverse := writes_of_touch htrev
  funext i
  by_cases hi : W i
  · simp only [hi, ↓reduceIte]
    exact run_frame hwr_rev (run mid (run fwd σ)) (fun h => h hi)
  · simp only [hi, ↓reduceIte]
    have hstep : ∀ gs : List AG, Touch (fun j => ¬ W j) gs →
        ∀ σ1 σ2 : Asg, (∀ j, ¬ W j → σ1 j = σ2 j) →
        ∀ j, ¬ W j → run gs σ1 j = run gs σ2 j := by
      intro gs htg
      induction gs with
      | nil => intro σ1 σ2 hag j hj; exact hag j hj
      | cons g rest ih =>
        intro σ1 σ2 hag
        have hg := htg g List.mem_cons_self
        have hrest : Touch (fun j => ¬ W j) rest := fun g' hg' => htg g' (List.mem_cons_of_mem g hg')
        refine ih hrest (g.step σ1) (g.step σ2) (fun j hj => ?_)
        cases g with
        | x t =>
          simp only [AG.step]; by_cases hjt : j = t
          · subst hjt; simp [hag j hj]
          · simp [hjt, hag j hj]
        | cx c t =>
          simp only [AG.step]; by_cases hjt : j = t
          · subst hjt; simp [hag c hg.1, hag j hj]
          · simp [hjt, hag j hj]
        | ccx a b t =>
          simp only [AG.step]; by_cases hjt : j = t
          · subst hjt; simp [hag a hg.1, hag b hg.2.1, hag j hj]
          · simp [hjt, hag j hj]
    have h1 := hstep fwd.reverse htrev (run mid (run fwd σ)) (run fwd σ) hmid_out i hi
    rw [h1, run_reverse hvf σ]

private theorem isZeroG_touch_local (A t m p : Nat) :
    Touch (fun i => (A ≤ i ∧ i < A + m) ∨ i = t ∨ (p ≤ i ∧ i < p + m)) (isZeroG A t m p) := by
  have hnot : ∀ k b, Touch (fun i => b ≤ i ∧ i < b + k) (notG b k) := by
    intro k; induction k with
    | zero => intro _ g hg; simp [notG] at hg
    | succ k ih =>
      intro b g hg; simp only [notG, List.mem_cons] at hg
      rcases hg with rfl | hg
      · exact ⟨Nat.le_refl b, by omega⟩
      · have := ih (b + 1) g hg; exact all_mono this (fun i hi => by omega)
  have hand : ∀ k, Touch (fun i => (A ≤ i ∧ i < A + k) ∨ (p ≤ i ∧ i < p + k)) (andChainAux A p k) := by
    intro k; induction k with
    | zero => intro g hg; simp [andChainAux] at hg
    | succ k ih =>
      cases k with
      | zero =>
        intro g hg; simp only [andChainAux, List.mem_singleton] at hg; subst hg
        exact ⟨Or.inl ⟨Nat.le_refl A, by omega⟩, Or.inr ⟨Nat.le_refl p, by omega⟩⟩
      | succ k' =>
        intro g hg; simp only [andChainAux, List.mem_append, List.mem_singleton] at hg
        rcases hg with hg | rfl
        · exact all_mono (ih g hg) (fun i hi => by rcases hi with h | h <;> first | exact Or.inl ⟨h.1, by omega⟩ | exact Or.inr ⟨h.1, by omega⟩)
        · exact ⟨Or.inr ⟨by omega, by omega⟩, Or.inl ⟨by omega, by omega⟩, Or.inr ⟨by omega, by omega⟩⟩
  unfold isZeroG
  split
  · intro g hg; simp only [List.mem_singleton] at hg; subst hg; exact Or.inr (Or.inl rfl)
  · have h1 : Touch (fun i => (A ≤ i ∧ i < A + m) ∨ i = t ∨ (p ≤ i ∧ i < p + m)) (notG A m) :=
      touch_mono (fun i hi => Or.inl hi) (hnot m A)
    have h2 : Touch (fun i => (A ≤ i ∧ i < A + m) ∨ i = t ∨ (p ≤ i ∧ i < p + m)) (andChainAux A p m) :=
      touch_mono (fun i hi => by
        rcases hi with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)) (hand m)
    have h3 : Touch (fun i => (A ≤ i ∧ i < A + m) ∨ i = t ∨ (p ≤ i ∧ i < p + m)) [AG.cx (p + (m - 1)) t] := by
      intro g hg; simp only [List.mem_singleton] at hg; subst hg
      exact ⟨Or.inr (Or.inr ⟨by omega, by omega⟩), Or.inr (Or.inl rfl)⟩
    exact touch_append (touch_append (touch_append (touch_append h1 h2) h3) (touch_reverse h2)) h1

private theorem isZeroG_valid_local (A t m p : Nat) (hAp : Out A m p m)
    (htp : t < p ∨ p + m ≤ t) : Valid (isZeroG A t m p) := by
  have hnot : ∀ k b, Valid (notG b k) := by
    intro k; induction k with
    | zero => intro _ g hg; simp [notG] at hg
    | succ k ih =>
      intro b g hg; simp only [notG, List.mem_cons] at hg
      rcases hg with rfl | hg
      · trivial
      · exact ih (b + 1) g hg
  have hand : ∀ k, k ≤ m → Valid (andChainAux A p k) := by
    intro k; induction k with
    | zero => intro _ g hg; simp [andChainAux] at hg
    | succ k ih =>
      intro hkm
      cases k with
      | zero =>
        intro g hg; simp only [andChainAux, List.mem_singleton] at hg; subst hg
        simp only [AG.ok]; unfold Out at hAp; omega
      | succ k' =>
        intro g hg; simp only [andChainAux, List.mem_append, List.mem_singleton] at hg
        rcases hg with hg | rfl
        · exact ih (by omega) g hg
        · simp only [AG.ok]; unfold Out at hAp; omega
  unfold isZeroG
  split
  · intro g hg; simp at hg; subst hg; trivial
  · have h1 := hnot m A
    have h2 := hand m (Nat.le_refl m)
    have h3 : Valid [AG.cx (p + (m - 1)) t] := by
      intro g hg; simp at hg; subst hg; simp only [AG.ok]; omega
    exact valid_append (valid_append (valid_append (valid_append h1 h2) h3) (valid_reverse h2)) h1
/-! ### Part 3b proofs: validity, touch, writes, non-targeting, and exact spec -/

private theorem kitaevCounterWidth_sweepS_ge_two (n : Nat) :
    2 ≤ kitaevCounterWidth (sweepS n) := by
  have hpos : 0 < sweepS n := by unfold sweepS; omega
  have hlog : 1 ≤ Nat.log2 (2 * sweepS n + 1) :=
    (Nat.le_log2 (by omega)).2 (by omega : 2 ^ 1 ≤ 2 * sweepS n + 1)
  unfold kitaevCounterWidth; omega

private theorem length_kitSched_local (S L : Nat) : (kitSched S L).length = 2 * L * S :=
  PolySize.length_kitSched S L

private theorem val_extend_zero (σ : Asg) :
    ∀ (k m base : Nat), k ≤ m →
    (∀ j, k ≤ j → j < m → σ (base + j) = false) →
    val σ base m = val σ base k := by
  intro k; induction k with
  | zero =>
    intro m base _ hz
    induction m generalizing base with
    | zero => rfl
    | succ m ih =>
      simp only [val]
      have h0 : σ base = false := by simpa using hz 0 (Nat.zero_le _) (Nat.zero_lt_succ m)
      rw [h0, Bool.toNat_false, Nat.zero_add]
      have hrest := ih (base + 1) (Nat.zero_le m) (fun j _ hj => by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hz (j + 1) (Nat.zero_le _) (Nat.succ_lt_succ hj))
      simp only [val] at hrest
      omega
  | succ k ih =>
    intro m base hkm hz
    cases m with
    | zero => omega
    | succ m =>
      simp only [val]
      congr 1; congr 1
      exact ih m (base + 1) (by omega) (fun j hj1 hj2 => by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hz (j + 1) (by omega) (by omega))

private theorem readBits_eq_of_agrees (σ₁ σ₂ : Asg) (b₁ b₂ len : Nat)
    (h : ∀ j, j < len → σ₁ (b₁ + j) = σ₂ (b₂ + j)) :
    readBits σ₁ b₁ len = readBits σ₂ b₂ len := by
  induction len generalizing b₁ b₂ with
  | zero => rfl
  | succ k ih =>
    simp only [readBits]
    congr 1
    · simpa using h 0 (Nat.zero_lt_succ k)
    · exact ih (b₁ + 1) (b₂ + 1) (fun j hj => by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h (j + 1) (Nat.succ_lt_succ hj))

private theorem val_natBit_eq :
    ∀ (k base v : Nat), v < 2 ^ k → val (fun i => natBit v (i - base)) base k = v := by
  intro k; induction k with
  | zero => intro base v hv; simp [val]; omega
  | succ k ih =>
    intro base v hv
    simp only [val, Nat.sub_self]
    have hshift : val (fun i => natBit v (i - base)) (base + 1) k =
        val (fun i => natBit (v / 2) (i - (base + 1))) (base + 1) k := by
      apply val_congr; intro i hi1 _
      have hsub : i - base = (i - (base + 1)) + 1 := by omega
      rw [hsub]
      unfold natBit
      rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul]
    rw [hshift, ih (base + 1) (v / 2) (by
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < 2)]
      simpa [Nat.pow_succ] using hv)]
    unfold natBit
    simp only [Nat.pow_zero, Nat.div_one]
    have hmod : v % 2 = 0 ∨ v % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · simp [h0]; omega
    · simp [h1]; omega

theorem extractCopyFwdG_touch (MsBase cOff w' n p : Nat) (hw' : w' ≤ n / 2) :
    Touch (fun i =>
      (MsBase ≤ i ∧ i < MsBase + (n + 5)) ∨
      (cOff ≤ i ∧ i < cOff + step1WiresNA w' (sweepL w') (sweepS n)) ∨
      (p ≤ i ∧ i < p + extractWorkSize n))
      (extractCopyFwdG MsBase cOff w' n p) := by
  have hLpos : 0 < sweepL w' := by unfold sweepL; omega
  have hcw2 : 2 ≤ kitaevCounterWidth (sweepS n) := kitaevCounterWidth_sweepS_ge_two n
  have h2LS : 2 * sweepL w' * sweepS n ≤ extOsW n := by
    unfold extOsW sweepL
    exact Nat.mul_le_mul_right (sweepS n) (by omega)
  have hL3 : sweepL w' + 3 < n + 5 := by unfold sweepL; omega
  have hstep : 2 * sweepL w' * sweepS n + 1 + icAb w' + w' ≤
      step1WiresNA w' (sweepL w') (sweepS n) := by
    have hks := length_kitSched_local (sweepS n) (sweepL w')
    unfold step1WiresNA kIC icAb; omega
  have hkd_le : kitaevDecodeSize (kitaevCounterWidth (sweepS n)) ≤ extSubW n := by
    unfold extSubW; exact Nat.le_max_left _ _
  have hfsd_le : findSplitDivisorSize (n + 4) (2 * n + 11) ≤ extSubW n := by
    unfold extSubW; exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  unfold extractCopyFwdG
  refine touch_append (touch_append (touch_append (touch_append ?_ ?_) ?_) ?_) ?_
  · exact touch_mono (fun i hi => by
      rcases hi with h | h
      · exact Or.inr (Or.inl ⟨h.1, by omega⟩)
      · exact Or.inr (Or.inr ⟨by unfold extOsOff at h; omega, by
          unfold extOsOff at h; unfold extractWorkSize extSubOff; omega⟩))
      (copyG_touch cOff (p + extOsOff) (2 * sweepL w' * sweepS n))
  · exact touch_mono (fun i hi => by
      rcases hi with h | h | h
      · exact Or.inr (Or.inr ⟨by unfold extOsOff at h; omega, by
          unfold extOsOff at h; unfold extractWorkSize extSubOff; omega⟩)
      · exact Or.inr (Or.inr ⟨by unfold extCOff at h; omega, by
          unfold extCOff at h; unfold extractWorkSize extSubOff; omega⟩)
      · exact Or.inr (Or.inr ⟨by unfold extSubOff at h; omega, by
          unfold extractWorkSize; omega⟩))
      (kitaevDecodeG_touch (p + extOsOff) (p + extCOff n) (sweepS n) (sweepL w')
        (kitaevCounterWidth (sweepS n)) (p + extSubOff n) hLpos hcw2)
  · exact touch_mono (fun i hi => by
      rcases hi with h | h
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr ⟨by unfold extAOff at h; omega, by
          unfold extAOff at h; unfold extractWorkSize extSubOff; omega⟩))
      (copyG_touch (cOff + 2 * sweepL w' * sweepS n + 1 + icAb w') (p + extAOff n) w')
  · intro g hg; simp only [List.mem_singleton] at hg; subst hg
    exact Or.inr (Or.inr ⟨by unfold extQOff; omega, by
      unfold extractWorkSize extSubOff extQOff; omega⟩)
  · exact touch_mono (fun i hi => by
      rcases hi with h | h | h | h | h | h
      · exact Or.inr (Or.inr ⟨by unfold extSubOff at h; omega, by
          unfold extractWorkSize; omega⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨by unfold extAOff at h; omega, by
          unfold extAOff at h; unfold extractWorkSize extSubOff; omega⟩)
      · exact Or.inr (Or.inr ⟨by unfold extQOff at h; omega, by
          unfold extQOff at h; unfold extractWorkSize extSubOff; omega⟩)
      · exact Or.inr (Or.inr ⟨by unfold extCOff at h; omega, by
          unfold extCOff at h; unfold extractWorkSize extSubOff; omega⟩)
      · exact Or.inr (Or.inr ⟨by unfold extDOff at h; omega, by
          unfold extDOff at h; unfold extractWorkSize extSubOff; omega⟩))
      (findSplitDivisorG_touch MsBase (p + extAOff n) (p + extQOff n) (p + extCOff n)
        (p + extDOff n) (n + 4) (2 * n + 11) (p + extSubOff n) (by omega))

theorem extractCopyFwdG_writes (MsBase cOff w' n p : Nat) (hw' : w' ≤ n / 2) :
    WritesIn (fun i =>
      (MsBase ≤ i ∧ i < MsBase + (n + 5)) ∨
      (p ≤ i ∧ i < p + extractWorkSize n))
      (extractCopyFwdG MsBase cOff w' n p) := by
  have hLpos : 0 < sweepL w' := by unfold sweepL; omega
  have hcw2 : 2 ≤ kitaevCounterWidth (sweepS n) := kitaevCounterWidth_sweepS_ge_two n
  have h2LS : 2 * sweepL w' * sweepS n ≤ extOsW n := by
    unfold extOsW sweepL
    exact Nat.mul_le_mul_right (sweepS n) (by omega)
  have hL3 : sweepL w' + 3 < n + 5 := by unfold sweepL; omega
  have hkd_le : kitaevDecodeSize (kitaevCounterWidth (sweepS n)) ≤ extSubW n := by
    unfold extSubW; exact Nat.le_max_left _ _
  have hfsd_le : findSplitDivisorSize (n + 4) (2 * n + 11) ≤ extSubW n := by
    unfold extSubW; exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  unfold extractCopyFwdG
  refine writes_append (writes_append (writes_append (writes_append ?_ ?_) ?_) ?_) ?_
  · exact writes_mono (fun i hi => Or.inr ⟨by unfold extOsOff at hi; omega,
        by unfold extOsOff at hi; unfold extractWorkSize extSubOff; omega⟩)
      (copyG_writes cOff (p + extOsOff) (2 * sweepL w' * sweepS n))
  · exact writes_mono (fun i hi => by
      rcases hi with h | h | h
      · exact Or.inr ⟨by unfold extOsOff at h; omega, by unfold extOsOff at h; unfold extractWorkSize extSubOff; omega⟩
      · exact Or.inr ⟨by unfold extCOff at h; omega, by unfold extCOff at h; unfold extractWorkSize extSubOff; omega⟩
      · exact Or.inr ⟨by unfold extSubOff at h; omega, by unfold extractWorkSize; omega⟩)
      (writes_of_touch (kitaevDecodeG_touch (p + extOsOff) (p + extCOff n) (sweepS n) (sweepL w')
        (kitaevCounterWidth (sweepS n)) (p + extSubOff n) hLpos hcw2))
  · exact writes_mono (fun i hi => Or.inr ⟨by unfold extAOff at hi; omega,
        by unfold extAOff at hi; unfold extractWorkSize extSubOff; omega⟩)
      (copyG_writes (cOff + 2 * sweepL w' * sweepS n + 1 + icAb w') (p + extAOff n) w')
  · intro g hg; simp only [List.mem_singleton] at hg; subst hg
    simp only [AG.tgt]
    exact Or.inr ⟨by unfold extQOff; omega, by unfold extractWorkSize extSubOff extQOff; omega⟩
  · exact writes_mono (fun i hi => by
      rcases hi with h | h | h | h | h | h
      · exact Or.inr ⟨by unfold extSubOff at h; omega, by unfold extractWorkSize; omega⟩
      · exact Or.inl h
      · exact Or.inr ⟨by unfold extAOff at h; omega, by unfold extAOff at h; unfold extractWorkSize extSubOff; omega⟩
      · exact Or.inr ⟨by unfold extQOff at h; omega, by unfold extQOff at h; unfold extractWorkSize extSubOff; omega⟩
      · exact Or.inr ⟨by unfold extCOff at h; omega, by unfold extCOff at h; unfold extractWorkSize extSubOff; omega⟩
      · exact Or.inr ⟨by unfold extDOff at h; omega, by unfold extDOff at h; unfold extractWorkSize extSubOff; omega⟩)
      (writes_of_touch (findSplitDivisorG_touch MsBase (p + extAOff n) (p + extQOff n) (p + extCOff n)
        (p + extDOff n) (n + 4) (2 * n + 11) (p + extSubOff n) (by omega)))

theorem extractCopyFwdG_valid (MsBase cOff w' n p : Nat) (hw' : w' ≤ n / 2)
    (hMp : Out MsBase (n + 5) p (extractWorkSize n))
    (hCp : Out cOff (step1WiresNA w' (sweepL w') (sweepS n)) p (extractWorkSize n)) :
    Valid (extractCopyFwdG MsBase cOff w' n p) := by
  have hLpos : 0 < sweepL w' := by unfold sweepL; omega
  have hcw2 : 2 ≤ kitaevCounterWidth (sweepS n) := kitaevCounterWidth_sweepS_ge_two n
  have h2LS : 2 * sweepL w' * sweepS n ≤ extOsW n := by
    unfold extOsW sweepL
    exact Nat.mul_le_mul_right (sweepS n) (by omega)
  have hL3 : sweepL w' + 3 < n + 5 := by unfold sweepL; omega
  have hstep : 2 * sweepL w' * sweepS n + 1 + icAb w' + w' ≤
      step1WiresNA w' (sweepL w') (sweepS n) := by
    have hks := length_kitSched_local (sweepS n) (sweepL w')
    unfold step1WiresNA kIC icAb; omega
  have hkd_le : kitaevDecodeSize (kitaevCounterWidth (sweepS n)) ≤ extSubW n := by
    unfold extSubW; exact Nat.le_max_left _ _
  have hfsd_le : findSplitDivisorSize (n + 4) (2 * n + 11) ≤ extSubW n := by
    unfold extSubW; exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  unfold extractCopyFwdG
  refine valid_append (valid_append (valid_append (valid_append ?_ ?_) ?_) ?_) ?_
  · apply copyG_valid
    unfold Out extractWorkSize extSubOff at hCp; unfold extOsOff
    rcases hCp with h | h <;> first | exact Or.inl (by omega) | exact Or.inr (by omega)
  · apply kitaevDecodeG_valid _ _ _ _ _ _ hLpos hcw2
    · unfold Out extOsOff extSubOff; exact Or.inl (by omega)
    · unfold Out extCOff extSubOff; exact Or.inl (by omega)
  · apply copyG_valid
    unfold Out extractWorkSize extSubOff at hCp; unfold extAOff
    rcases hCp with h | h <;> first | exact Or.inl (by omega) | exact Or.inr (by omega)
  · intro g hg; simp at hg; subst hg; trivial
  · apply findSplitDivisorG_valid _ _ _ _ _ _ _ _ (by omega)
    · unfold Out extractWorkSize at hMp; unfold Out
      rcases hMp with h | h
      · exact Or.inl (by unfold extSubOff; omega)
      · exact Or.inr (by unfold extSubOff at h ⊢; omega)
    · unfold Out extAOff extSubOff; exact Or.inl (by omega)
    · unfold Out extQOff extSubOff; exact Or.inl (by omega)
    · unfold Out extCOff extSubOff; exact Or.inl (by omega)
    · unfold Out extDOff extSubOff; exact Or.inl (by omega)

theorem extractCopyMidG_touch (outD fl n p : Nat) :
    Touch (fun i =>
      (outD ≤ i ∧ i < outD + (n + 5)) ∨ i = fl ∨
      (p ≤ i ∧ i < p + extractWorkSize n))
      (extractCopyMidG outD fl n p) := by
  have hsub : n + 5 ≤ extSubW n := by
    unfold extSubW; exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  unfold extractCopyMidG
  have ht1 : Touch (fun i => (outD ≤ i ∧ i < outD + (n + 5)) ∨ i = fl ∨
      (p ≤ i ∧ i < p + extractWorkSize n))
      (isZeroG outD (p + extFZOff n) (n + 5) (p + extSubOff n)) :=
    touch_mono (fun i hi => by
      rcases hi with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨by unfold extFZOff at h; omega, by
          unfold extFZOff at h; unfold extractWorkSize extSubOff; omega⟩)
      · exact Or.inr (Or.inr ⟨by unfold extSubOff at h; omega, by
          unfold extractWorkSize; omega⟩))
      (isZeroG_touch_local outD (p + extFZOff n) (n + 5) (p + extSubOff n))
  have ht2 : Touch (fun i => (outD ≤ i ∧ i < outD + (n + 5)) ∨ i = fl ∨
      (p ≤ i ∧ i < p + extractWorkSize n))
      (isZeroG (p + extDOff n) (p + extFNzOff n) (n + 5) (p + extSubOff n)) :=
    touch_mono (fun i hi => by
      rcases hi with h | h | h
      · exact Or.inr (Or.inr ⟨by unfold extDOff at h; omega, by
          unfold extDOff at h; unfold extractWorkSize extSubOff; omega⟩)
      · exact Or.inr (Or.inr ⟨by unfold extFNzOff at h; omega, by
          unfold extFNzOff at h; unfold extractWorkSize extSubOff; omega⟩)
      · exact Or.inr (Or.inr ⟨by unfold extSubOff at h; omega, by
          unfold extractWorkSize; omega⟩))
      (isZeroG_touch_local (p + extDOff n) (p + extFNzOff n) (n + 5) (p + extSubOff n))
  have ht3 : Touch (fun i => (outD ≤ i ∧ i < outD + (n + 5)) ∨ i = fl ∨
      (p ≤ i ∧ i < p + extractWorkSize n))
      [AG.x (p + extFNzOff n), AG.ccx (p + extFZOff n) (p + extFNzOff n) fl, AG.x (p + extFNzOff n)] := by
    intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact Or.inr (Or.inr ⟨by unfold extFNzOff; omega, by unfold extractWorkSize extSubOff extFNzOff; omega⟩)
    · refine ⟨Or.inr (Or.inr ⟨by unfold extFZOff; omega, by unfold extractWorkSize extSubOff extFZOff; omega⟩),
              Or.inr (Or.inr ⟨by unfold extFNzOff; omega, by unfold extractWorkSize extSubOff extFNzOff; omega⟩),
              Or.inr (Or.inl rfl)⟩
    · exact Or.inr (Or.inr ⟨by unfold extFNzOff; omega, by unfold extractWorkSize extSubOff extFNzOff; omega⟩)
  have ht4 : Touch (fun i => (outD ≤ i ∧ i < outD + (n + 5)) ∨ i = fl ∨
      (p ≤ i ∧ i < p + extractWorkSize n))
      (ccopyG fl (p + extDOff n) outD (n + 5)) :=
    touch_mono (fun i hi => by
      rcases hi with rfl | h | h
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨by unfold extDOff at h; omega, by
          unfold extDOff at h; unfold extractWorkSize extSubOff; omega⟩)
      · exact Or.inl h)
      (ccopyG_touch fl (p + extDOff n) outD (n + 5))
  exact touch_append (touch_append (touch_append (touch_append (touch_append ht1 ht2) ht3)
    (touch_reverse ht2)) (touch_reverse ht1)) ht4

theorem extractCopyMidG_valid (outD fl n p : Nat)
    (hOp : Out outD (n + 5) p (extractWorkSize n))
    (hflO : fl < outD ∨ outD + (n + 5) ≤ fl)
    (hflp : fl < p ∨ p + extractWorkSize n ≤ fl) :
    Valid (extractCopyMidG outD fl n p) := by
  have hsub : n + 5 ≤ extSubW n := by
    unfold extSubW; exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  unfold extractCopyMidG
  have hv1 : Valid (isZeroG outD (p + extFZOff n) (n + 5) (p + extSubOff n)) :=
    isZeroG_valid_local outD (p + extFZOff n) (n + 5) (p + extSubOff n)
      (by
        unfold Out extractWorkSize at hOp; unfold Out
        rcases hOp with h | h
        · exact Or.inl (by omega)
        · exact Or.inr (by omega))
      (by unfold extFZOff extSubOff; omega)
  have hv2 : Valid (isZeroG (p + extDOff n) (p + extFNzOff n) (n + 5) (p + extSubOff n)) :=
    isZeroG_valid_local (p + extDOff n) (p + extFNzOff n) (n + 5) (p + extSubOff n)
      (by unfold Out extDOff extSubOff; exact Or.inl (by omega))
      (by unfold extFNzOff extSubOff; omega)
  have hv3 : Valid [AG.x (p + extFNzOff n), AG.ccx (p + extFZOff n) (p + extFNzOff n) fl, AG.x (p + extFNzOff n)] := by
    intro g hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · trivial
    · simp only [AG.ok]
      unfold extractWorkSize extSubOff at hflp; unfold extFZOff extFNzOff
      omega
    · trivial
  have hv4 : Valid (ccopyG fl (p + extDOff n) outD (n + 5)) :=
    ccopyG_valid fl (p + extDOff n) outD (n + 5)
      (by unfold Out extractWorkSize extSubOff at hOp; unfold extDOff; rcases hOp with h | h <;> first | exact Or.inr (by omega) | exact Or.inl (by omega))
      hflO
  exact valid_append (valid_append (valid_append (valid_append (valid_append hv1 hv2) hv3)
    (valid_reverse hv2)) (valid_reverse hv1)) hv4

theorem extractCopyG_touch (MsBase cOff outD fl w' n p : Nat) (hw' : w' ≤ n / 2) :
    Touch (fun i =>
      (MsBase ≤ i ∧ i < MsBase + (n + 5)) ∨
      (cOff ≤ i ∧ i < cOff + step1WiresNA w' (sweepL w') (sweepS n)) ∨
      (outD ≤ i ∧ i < outD + (n + 5)) ∨ i = fl ∨
      (p ≤ i ∧ i < p + extractWorkSize n))
      (extractCopyG MsBase cOff outD fl w' n p) := by
  unfold extractCopyG
  let Q : Nat → Prop := fun i =>
      (MsBase ≤ i ∧ i < MsBase + (n + 5)) ∨
      (cOff ≤ i ∧ i < cOff + step1WiresNA w' (sweepL w') (sweepS n)) ∨
      (outD ≤ i ∧ i < outD + (n + 5)) ∨ i = fl ∨
      (p ≤ i ∧ i < p + extractWorkSize n)
  have hf : Touch Q (extractCopyFwdG MsBase cOff w' n p) :=
    touch_mono (fun i hi => by
      rcases hi with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr (Or.inr h))))
      (extractCopyFwdG_touch MsBase cOff w' n p hw')
  have hm : Touch Q (extractCopyMidG outD fl n p) :=
    touch_mono (fun i hi => by
      rcases hi with h | h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h))))
      (extractCopyMidG_touch outD fl n p)
  exact touch_append (touch_append hf hm) (touch_reverse hf)

theorem extractCopyG_writes (MsBase cOff outD fl w' n p : Nat) (hw' : w' ≤ n / 2) :
    WritesIn (fun i =>
      (MsBase ≤ i ∧ i < MsBase + (n + 5)) ∨
      (outD ≤ i ∧ i < outD + (n + 5)) ∨ i = fl ∨
      (p ≤ i ∧ i < p + extractWorkSize n))
      (extractCopyG MsBase cOff outD fl w' n p) := by
  unfold extractCopyG
  let Q : Nat → Prop := fun i =>
      (MsBase ≤ i ∧ i < MsBase + (n + 5)) ∨
      (outD ≤ i ∧ i < outD + (n + 5)) ∨ i = fl ∨
      (p ≤ i ∧ i < p + extractWorkSize n)
  have hf : WritesIn Q (extractCopyFwdG MsBase cOff w' n p) :=
    writes_mono (fun i hi => by
      rcases hi with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr h)))
      (extractCopyFwdG_writes MsBase cOff w' n p hw')
  have hm : WritesIn Q (extractCopyMidG outD fl n p) :=
    writes_mono (fun i hi => by
      rcases hi with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h)))
      (writes_of_touch (extractCopyMidG_touch outD fl n p))
  exact writes_append (writes_append hf hm) (writes_reverse hf)

theorem extractCopyG_valid (MsBase cOff outD fl w' n p : Nat) (hw' : w' ≤ n / 2)
    (hMp : Out MsBase (n + 5) p (extractWorkSize n))
    (hCp : Out cOff (step1WiresNA w' (sweepL w') (sweepS n)) p (extractWorkSize n))
    (hOp : Out outD (n + 5) p (extractWorkSize n))
    (hflO : fl < outD ∨ outD + (n + 5) ≤ fl)
    (hflp : fl < p ∨ p + extractWorkSize n ≤ fl) :
    Valid (extractCopyG MsBase cOff outD fl w' n p) := by
  unfold extractCopyG
  have hvf := extractCopyFwdG_valid MsBase cOff w' n p hw' hMp hCp
  have hvm := extractCopyMidG_valid outD fl n p hOp hflO hflp
  exact valid_append (valid_append hvf hvm) (valid_reverse hvf)

/-- Exact functional spec of extractCopyG on a single copy (w', j) at cOff. -/
private theorem val_bit_ff (τ : Asg) : ∀ (b m k : Nat), k < m → natBit (val τ b m) k = τ (b + k) := by
  intro b m; induction m generalizing b with
  | zero => intro k hk; omega
  | succ m ih =>
    intro k hk
    cases k with
    | zero =>
      simp only [natBit, Nat.pow_zero, Nat.div_one, Nat.add_zero, val]
      cases τ b <;> simp
    | succ k =>
      have hdiv : val τ b (m + 1) / 2 ^ (k + 1) = val τ (b + 1) m / 2 ^ k := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, ← Nat.div_div_eq_div_mul]
        congr 1; simp only [val]; cases τ b <;> simp <;> omega
      simpa [natBit, hdiv, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (b + 1) k (by omega)

theorem extractCopyG_spec (MsBase cOff outD fl w' n p : Nat) (hw' : w' ≤ n / 2) (σ : Asg)
    (hMp : Out MsBase (n + 5) p (extractWorkSize n))
    (hCp : Out cOff (step1WiresNA w' (sweepL w') (sweepS n)) p (extractWorkSize n))
    (hOp : Out outD (n + 5) p (extractWorkSize n))
    (hOM : outD + (n + 5) ≤ MsBase ∨ MsBase + (n + 5) ≤ outD)
    (hOC : outD + (n + 5) ≤ cOff ∨ cOff + step1WiresNA w' (sweepL w') (sweepS n) ≤ outD)
    (hflM : fl < MsBase ∨ MsBase + (n + 5) ≤ fl)
    (hflC : fl < cOff ∨ cOff + step1WiresNA w' (sweepL w') (sweepS n) ≤ fl)
    (hflO : fl < outD ∨ outD + (n + 5) ≤ fl)
    (hflp : fl < p ∨ p + extractWorkSize n ≤ fl)
    (hz : ∀ i, p ≤ i → i < p + extractWorkSize n → σ i = false)
    (hfl0 : σ fl = false)
    (hMw : val σ MsBase (n + 5) ≤ 2 ^ (n + 4)) :
    let M := val σ MsBase (n + 5)
    let S := sweepS n
    let L := sweepL w'
    let os := readBits σ cOff (2 * L * S)
    let a := val σ (cOff + 2 * L * S + 1 + icAb w') w'
    let d := findSplitDivisor M (safeA M a) (2 ^ (L + 3)) (kitaevDecodeNat S L os) (n + 4) (2 * n + 11)
    let takeIt := val σ outD (n + 5) = 0 ∧ d ≠ 0
    (∀ i, ¬ (outD ≤ i ∧ i < outD + (n + 5)) → i ≠ fl →
      run (extractCopyG MsBase cOff outD fl w' n p) σ i = σ i) ∧
    val (run (extractCopyG MsBase cOff outD fl w' n p) σ) outD (n + 5) =
      (if takeIt then d else val σ outD (n + 5)) := by
  intro M S L os a d takeIt
  have hLpos : 0 < L := by unfold L sweepL; omega
  have hcw2 : 2 ≤ kitaevCounterWidth S := kitaevCounterWidth_sweepS_ge_two n
  have hcw_pow : 2 * S + 1 < 2 ^ kitaevCounterWidth S := kitaevCounterWidth_spec S
  have h2LS : 2 * L * S ≤ extOsW n := by
    unfold extOsW L sweepL
    exact Nat.mul_le_mul_right S (by omega)
  have hL3 : L + 3 < n + 5 := by unfold L sweepL; omega
  have hL3_le : L + 3 ≤ n + 4 := by omega
  have hstep : 2 * L * S + 1 + icAb w' + w' ≤ step1WiresNA w' L S := by
    have hks := length_kitSched_local S L
    unfold step1WiresNA kIC icAb; omega
  have hCp' : Out cOff (step1WiresNA w' L S) p (extractWorkSize n) := hCp
  have hkd_le : kitaevDecodeSize (kitaevCounterWidth S) ≤ extSubW n := by
    unfold extSubW; exact Nat.le_max_left _ _
  have hfsd_le : findSplitDivisorSize (n + 4) (2 * n + 11) ≤ extSubW n := by
    unfold extSubW; exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hsub_ge : n + 5 ≤ extSubW n := by
    unfold extSubW; exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  set fwd := extractCopyFwdG MsBase cOff w' n p
  set mid := extractCopyMidG outD fl n p
  set σ1 := run (copyG cOff (p + extOsOff) (2 * L * S)) σ
  set σ2 := run (kitaevDecodeG (p + extOsOff) (p + extCOff n) S L (kitaevCounterWidth S) (p + extSubOff n)) σ1
  set σ3 := run (copyG (cOff + 2 * L * S + 1 + icAb w') (p + extAOff n) w') σ2
  set σ4 := run [AG.x (p + extQOff n + (L + 3))] σ3
  set σ5 := run (findSplitDivisorG MsBase (p + extAOff n) (p + extQOff n) (p + extCOff n)
    (p + extDOff n) (n + 4) (2 * n + 11) (p + extSubOff n)) σ4
  have hfwd_eq : run fwd σ = σ5 := by
    unfold fwd extractCopyFwdG; simp only [run_append]; rfl
  have hσ1_spec : ∀ i, σ1 i = if p + extOsOff ≤ i ∧ i < p + extOsOff + 2 * L * S
      then σ i ^^ σ (cOff + (i - (p + extOsOff))) else σ i := by
    intro i; unfold σ1
    rw [copyG_spec cOff (p + extOsOff) (2 * L * S) (by
      unfold Out extractWorkSize extSubOff at hCp'; unfold extOsOff
      rcases hCp' with h | h <;> first | exact Or.inl (by omega) | exact Or.inr (by omega))]
  have hσ1_os : readBits σ1 (p + extOsOff) (2 * L * S) = os := by
    apply readBits_eq_of_agrees
    intro j hj
    rw [hσ1_spec (p + extOsOff + j)]
    have hmem : p + extOsOff ≤ p + extOsOff + j ∧ p + extOsOff + j < p + extOsOff + 2 * L * S :=
      ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hj _⟩
    simp only [hmem, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [hz (p + extOsOff + j) (by unfold extOsOff; omega)
          (by unfold extractWorkSize extSubOff extOsOff; omega)]
    exact Bool.false_xor _
  have hσ1_rest : ∀ i, ¬ (p + extOsOff ≤ i ∧ i < p + extOsOff + 2 * L * S) → σ1 i = σ i := by
    intro i hi; rw [hσ1_spec i]; simp [hi]
  have hσ2_spec := kitaevDecodeG_spec (p + extOsOff) (p + extCOff n) S L (kitaevCounterWidth S)
    (p + extSubOff n) hLpos hcw2 hcw_pow
    (by unfold Out extOsOff extSubOff; exact Or.inl (by omega))
    (by unfold Out extCOff extSubOff; exact Or.inl (by omega))
    (by unfold Out extOsOff extCOff; exact Or.inl (by omega))
    σ1
    (fun i hi1 hi2 => by
      rw [hσ1_rest i (by unfold extSubOff at hi1; unfold extOsOff; omega)]
      exact hz i (by unfold extSubOff at hi1; omega) (by unfold extractWorkSize; omega))
    (fun i hi1 hi2 => by
      rw [hσ1_rest i (by unfold extCOff at hi1; unfold extOsOff; omega)]
      exact hz i (by unfold extCOff at hi1; omega) (by unfold extCOff at hi2; unfold extractWorkSize extSubOff; omega))
  have hσ2_val : val σ2 (p + extCOff n) (L + 3) = kitaevDecodeNat S L os := by
    have h := hσ2_spec.1; rw [hσ1_os] at h; exact h
  have hσ2_rest : ∀ i, ¬ (p + extCOff n ≤ i ∧ i < p + extCOff n + (L + 3)) → σ2 i = σ1 i :=
    hσ2_spec.2
  have hσ3_spec : ∀ i, σ3 i = if p + extAOff n ≤ i ∧ i < p + extAOff n + w'
      then σ2 i ^^ σ2 (cOff + 2 * L * S + 1 + icAb w' + (i - (p + extAOff n))) else σ2 i := by
    intro i; unfold σ3
    rw [copyG_spec (cOff + 2 * L * S + 1 + icAb w') (p + extAOff n) w' (by
      unfold Out extractWorkSize extSubOff at hCp'; unfold extAOff
      rcases hCp' with h | h <;> first | exact Or.inl (by omega) | exact Or.inr (by omega))]
  have hσ3_rest : ∀ i, ¬ (p + extAOff n ≤ i ∧ i < p + extAOff n + w') → σ3 i = σ2 i := by
    intro i hi; rw [hσ3_spec i]; simp [hi]
  have hσ4_spec : ∀ i, σ4 i = if i = p + extQOff n + (L + 3) then !σ3 i else σ3 i := by
    intro i; unfold σ4; simp [run, AG.step]
  have hσ4_rest : ∀ i, i ≠ p + extQOff n + (L + 3) → σ4 i = σ3 i := by
    intro i hi; rw [hσ4_spec i]; simp [hi]
  have hσ4_M : val σ4 MsBase (n + 5) = M := by
    apply val_congr; intro i hi1 hi2
    have h1 : i ≠ p + extQOff n + (L + 3) := by
      unfold Out extractWorkSize extSubOff at hMp; unfold extQOff; rcases hMp with h | h <;> omega
    have h2 : ¬ (p + extAOff n ≤ i ∧ i < p + extAOff n + w') := by
      unfold Out extractWorkSize extSubOff at hMp; unfold extAOff; rcases hMp with h | h <;> omega
    have h3 : ¬ (p + extCOff n ≤ i ∧ i < p + extCOff n + (L + 3)) := by
      unfold Out extractWorkSize extSubOff at hMp; unfold extCOff; rcases hMp with h | h <;> omega
    have h4 : ¬ (p + extOsOff ≤ i ∧ i < p + extOsOff + 2 * L * S) := by
      unfold Out extractWorkSize extSubOff at hMp; unfold extOsOff; rcases hMp with h | h <;> omega
    rw [hσ4_rest _ h1, hσ3_rest _ h2, hσ2_rest _ h3, hσ1_rest _ h4]
  have hσ4_A : val σ4 (p + extAOff n) (n + 5) = a := by
    rw [val_extend_zero σ4 w' (n + 5) (p + extAOff n) (by omega) (fun j hj1 hj2 => by
      rw [hσ4_rest _ (by unfold extAOff extQOff; omega),
          hσ3_rest _ (by omega),
          hσ2_rest _ (by unfold extAOff extCOff; omega),
          hσ1_rest _ (by unfold extAOff extOsOff; omega)]
      exact hz _ (by unfold extAOff; omega) (by unfold extractWorkSize extSubOff extAOff; omega))]
    have hval_shift : ∀ (σa σb : Asg) (ba bb k : Nat),
        (∀ j, j < k → σa (ba + j) = σb (bb + j)) → val σa ba k = val σb bb k := by
      intro σa σb ba bb k; induction k generalizing ba bb with
      | zero => intro _; rfl
      | succ k ih =>
        intro h; simp only [val]
        rw [show σa ba = σb bb by simpa using h 0 (Nat.zero_lt_succ k)]
        rw [ih (ba + 1) (bb + 1) (fun j hj => by
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h (j + 1) (Nat.succ_lt_succ hj))]
    apply hval_shift; intro j hj
    rw [hσ4_rest _ (by unfold extAOff extQOff; omega), hσ3_spec]
    have hmem : p + extAOff n ≤ p + extAOff n + j ∧ p + extAOff n + j < p + extAOff n + w' :=
      ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hj _⟩
    simp only [hmem, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
    have hdst0 : σ2 (p + extAOff n + j) = false := by
      rw [hσ2_rest _ (by unfold extAOff extCOff; omega),
          hσ1_rest _ (by unfold extAOff extOsOff; omega)]
      exact hz _ (by unfold extAOff; omega) (by unfold extractWorkSize extSubOff extAOff; omega)
    have hsrc : σ2 (cOff + 2 * L * S + 1 + icAb w' + j) = σ (cOff + 2 * L * S + 1 + icAb w' + j) := by
      rw [hσ2_rest _ (by unfold Out extractWorkSize extSubOff at hCp'; unfold extCOff; rcases hCp' with h | h <;> omega),
          hσ1_rest _ (by unfold Out extractWorkSize extSubOff at hCp'; unfold extOsOff; rcases hCp' with h | h <;> omega)]
    rw [hdst0, hsrc]; exact Bool.false_xor _
  have hσ4_Q : val σ4 (p + extQOff n) (n + 5) = 2 ^ (L + 3) := by
    have hbit : ∀ j, j < n + 5 → σ4 (p + extQOff n + j) = decide (j = L + 3) := by
      intro j hj
      rw [hσ4_spec]
      by_cases heq : j = L + 3
      · subst heq
        simp only [↓reduceIte, decide_true]
        have h0 : σ3 (p + extQOff n + (L + 3)) = false := by
          rw [hσ3_rest _ (by unfold extQOff extAOff; omega),
              hσ2_rest _ (by unfold extQOff extCOff; omega),
              hσ1_rest _ (by unfold extQOff extOsOff; omega)]
          exact hz _ (by unfold extQOff; omega) (by unfold extractWorkSize extSubOff extQOff; omega)
        rw [h0]; rfl
      · have hne : p + extQOff n + j ≠ p + extQOff n + (L + 3) := by omega
        simp only [hne, ↓reduceIte, decide_eq_false heq]
        rw [hσ3_rest _ (by unfold extQOff extAOff; omega),
            hσ2_rest _ (by unfold extQOff extCOff; omega),
            hσ1_rest _ (by unfold extQOff extOsOff; omega)]
        exact hz _ (by unfold extQOff; omega) (by unfold extractWorkSize extSubOff extQOff; omega)
    have hpow : ∀ (m base t : Nat), (∀ j, j < m → σ4 (base + j) = decide (j = t)) →
        val σ4 base m = if t < m then 2 ^ t else 0 := by
      intro m; induction m with
      | zero => intro _ _ _; simp [val]
      | succ m ih =>
        intro base t hm
        simp only [val]
        cases t with
        | zero =>
          have h0 : σ4 base = true := by simpa using hm 0 (Nat.zero_lt_succ m)
          have hrest : val σ4 (base + 1) m = 0 := by
            have := val_extend_zero σ4 0 m (base + 1) (Nat.zero_le m) (fun j _ hj => by
              have := hm (j + 1) (Nat.succ_lt_succ hj)
              simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this)
            simpa [val] using this
          simp [h0, hrest]
        | succ t =>
          have h0 : σ4 base = false := by simpa using hm 0 (Nat.zero_lt_succ m)
          have hrest := ih (base + 1) t (fun j hj => by
            have := hm (j + 1) (Nat.succ_lt_succ hj)
            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this)
          rw [h0, Bool.toNat_false, Nat.zero_add, hrest]
          by_cases ht : t < m
          · have ht' : t + 1 < m + 1 := Nat.succ_lt_succ ht
            simp [ht, ht', Nat.pow_succ']
          · have ht' : ¬ (t + 1 < m + 1) := by omega
            simp [ht, ht']
    rw [hpow (n + 5) (p + extQOff n) (L + 3) hbit, ite_eq_left hL3]
  have hσ4_C : val σ4 (p + extCOff n) (n + 5) = kitaevDecodeNat S L os := by
    rw [val_extend_zero σ4 (L + 3) (n + 5) (p + extCOff n) (by omega) (fun j hj1 hj2 => by
      rw [hσ4_rest _ (by unfold extCOff extQOff; omega),
          hσ3_rest _ (by unfold extCOff extAOff; omega),
          hσ2_rest _ (by omega),
          hσ1_rest _ (by unfold extCOff extOsOff; omega)]
      exact hz _ (by unfold extCOff; omega) (by unfold extractWorkSize extSubOff extCOff; omega))]
    have h1 : val σ4 (p + extCOff n) (L + 3) = val σ2 (p + extCOff n) (L + 3) := by
      apply val_congr; intro i hi1 hi2
      rw [hσ4_rest _ (by unfold extCOff at hi1 hi2; unfold extQOff; omega),
          hσ3_rest _ (by unfold extCOff at hi1 hi2; unfold extAOff; omega)]
    rw [h1, hσ2_val]
  have hσ4_sub0 : ∀ i, p + extSubOff n ≤ i → i < p + extSubOff n + findSplitDivisorSize (n + 4) (2 * n + 11) → σ4 i = false := by
    intro i hi1 hi2
    rw [hσ4_rest _ (by unfold extSubOff at hi1; unfold extQOff; omega),
        hσ3_rest _ (by unfold extSubOff at hi1; unfold extAOff; omega),
        hσ2_rest _ (by unfold extSubOff at hi1; unfold extCOff; omega),
        hσ1_rest _ (by unfold extSubOff at hi1; unfold extOsOff; omega)]
    exact hz i (by unfold extSubOff at hi1; omega) (by unfold extractWorkSize; omega)
  have hσ4_Qle : val σ4 (p + extQOff n) (n + 5) ≤ 2 ^ (n + 4) := by
    rw [hσ4_Q]; exact Nat.pow_le_pow_right (by omega) hL3_le
  have hσ5_spec := findSplitDivisorG_spec MsBase (p + extAOff n) (p + extQOff n) (p + extCOff n)
    (p + extDOff n) (n + 4) (2 * n + 11) (p + extSubOff n) (by omega) σ4
    (by
      unfold Out extractWorkSize at hMp; unfold Out
      rcases hMp with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega))
    (by unfold Out extAOff extSubOff; exact Or.inl (by omega))
    (by unfold Out extQOff extSubOff; exact Or.inl (by omega))
    (by unfold Out extCOff extSubOff; exact Or.inl (by omega))
    (by unfold Out extDOff extSubOff; exact Or.inl (by omega))
    (by unfold Out extractWorkSize extSubOff at hMp; unfold extDOff; rcases hMp with h | h <;> first | exact Or.inr (by omega) | exact Or.inl (by omega))
    (by unfold extDOff extAOff; exact Or.inr (by omega))
    (by unfold extDOff extQOff; exact Or.inr (by omega))
    (by unfold extDOff extCOff; exact Or.inr (by omega))
    hσ4_sub0 (by rw [hσ4_M]; exact hMw) hσ4_Qle
  have hsafeQ : safeM (2 ^ (L + 3)) = 2 ^ (L + 3) := by
    unfold safeM
    have : 2 ≤ 2 ^ (L + 3) := by
      have : 2 ^ 1 ≤ 2 ^ (L + 3) := Nat.pow_le_pow_right (by omega) (by omega)
      simpa using this
    exact ite_eq_left this
  have hsafeC : safeA (2 ^ (L + 3)) (kitaevDecodeNat S L os) = kitaevDecodeNat S L os := by
    unfold safeA; rw [hsafeQ]; exact ite_eq_left (kitaevDecodeNat_lt S L hLpos os)
  have hσ5_eq : σ5 = fun i =>
      if p + extDOff n ≤ i ∧ i < p + extDOff n + (n + 5) then
        σ4 i ^^ natBit d (i - (p + extDOff n))
      else σ4 i := by
    unfold σ5
    rw [hσ5_spec, hσ4_M, hσ4_A, hσ4_Q, hσ4_C, hsafeQ, hsafeC]
  have hσ5_D : val σ5 (p + extDOff n) (n + 5) = d := by
    have hD0 : ∀ j, j < n + 5 → σ4 (p + extDOff n + j) = false := by
      intro j hj
      rw [hσ4_rest _ (by unfold extDOff extQOff; omega),
          hσ3_rest _ (by unfold extDOff extAOff; omega),
          hσ2_rest _ (by unfold extDOff extCOff; omega),
          hσ1_rest _ (by unfold extDOff extOsOff; omega)]
      exact hz _ (by unfold extDOff; omega) (by unfold extractWorkSize extSubOff extDOff; omega)
    have hd_lt : d < 2 ^ (n + 5) := by
      have hd_le : d ≤ M := findSplitDivisor_le _ _ _ _ _ _
      have hpow : 2 ^ (n + 4) < 2 ^ (n + 5) := Nat.pow_lt_pow_right (by omega) (by omega)
      omega
    have h1 : val σ5 (p + extDOff n) (n + 5) =
        val (fun i => natBit d (i - (p + extDOff n))) (p + extDOff n) (n + 5) := by
      apply val_congr; intro i hi1 hi2
      rw [hσ5_eq]
      have hD0' : σ4 i = false := by
        have := hD0 (i - (p + extDOff n)) (by omega)
        rwa [Nat.add_sub_cancel' hi1] at this
      simp only [hi1, hi2, and_self, ↓reduceIte, hD0', Bool.false_xor]
    rw [h1]
    exact val_natBit_eq (n + 5) (p + extDOff n) d hd_lt
  have hσ5_outside : ∀ i, ¬ (p ≤ i ∧ i < p + extractWorkSize n) → σ5 i = σ i := by
    intro i' hi'
    rw [hσ5_eq]
    have h5 : ¬ (p + extDOff n ≤ i' ∧ i' < p + extDOff n + (n + 5)) := by
      unfold extractWorkSize extSubOff at hi'; unfold extDOff; omega
    have h4 : i' ≠ p + extQOff n + (L + 3) := by
      unfold extractWorkSize extSubOff at hi'; unfold extQOff; omega
    have h3 : ¬ (p + extAOff n ≤ i' ∧ i' < p + extAOff n + w') := by
      unfold extractWorkSize extSubOff at hi'; unfold extAOff; omega
    have h2 : ¬ (p + extCOff n ≤ i' ∧ i' < p + extCOff n + (L + 3)) := by
      unfold extractWorkSize extSubOff at hi'; unfold extCOff; omega
    have h1 : ¬ (p + extOsOff ≤ i' ∧ i' < p + extOsOff + 2 * L * S) := by
      unfold extractWorkSize extSubOff at hi'; unfold extOsOff; omega
    simp only [h5, ↓reduceIte]
    rw [hσ4_rest _ h4, hσ3_rest _ h3, hσ2_rest _ h2, hσ1_rest _ h1]
  have hσ5_outD : val σ5 outD (n + 5) = val σ outD (n + 5) := by
    apply val_congr; intro i hi1 hi2
    exact hσ5_outside i (by unfold Out at hOp; rcases hOp with h | h <;> omega)
  have hσ5_fl : σ5 fl = false := by
    rw [hσ5_outside fl (by omega), hfl0]
  have hσ5_fZ : σ5 (p + extFZOff n) = false := by
    rw [hσ5_eq]
    simp only [show ¬ (p + extDOff n ≤ p + extFZOff n ∧ p + extFZOff n < p + extDOff n + (n + 5)) by
      unfold extDOff extFZOff; omega, ↓reduceIte]
    rw [hσ4_rest _ (by unfold extFZOff extQOff; omega),
        hσ3_rest _ (by unfold extFZOff extAOff; omega),
        hσ2_rest _ (by unfold extFZOff extCOff; omega),
        hσ1_rest _ (by unfold extFZOff extOsOff; omega)]
    exact hz _ (by unfold extFZOff; omega) (by unfold extractWorkSize extSubOff extFZOff; omega)
  have hσ5_fNz : σ5 (p + extFNzOff n) = false := by
    rw [hσ5_eq]
    simp only [show ¬ (p + extDOff n ≤ p + extFNzOff n ∧ p + extFNzOff n < p + extDOff n + (n + 5)) by
      unfold extDOff extFNzOff; omega, ↓reduceIte]
    rw [hσ4_rest _ (by unfold extFNzOff extQOff; omega),
        hσ3_rest _ (by unfold extFNzOff extAOff; omega),
        hσ2_rest _ (by unfold extFNzOff extCOff; omega),
        hσ1_rest _ (by unfold extFNzOff extOsOff; omega)]
    exact hz _ (by unfold extFNzOff; omega) (by unfold extractWorkSize extSubOff extFNzOff; omega)
  have hσ5_sub0 : ∀ i, p + extSubOff n ≤ i → i < p + extSubOff n + (n + 5) → σ5 i = false := by
    intro i hi1 hi2
    rw [hσ5_eq]
    simp only [show ¬ (p + extDOff n ≤ i ∧ i < p + extDOff n + (n + 5)) by
      unfold extSubOff at hi1; unfold extDOff; omega, ↓reduceIte]
    exact hσ4_sub0 i hi1 (by
      have : n + 5 ≤ findSplitDivisorSize (n + 4) (2 * n + 11) := by
        unfold findSplitDivisorSize fsdOffSub fsdSubSize fsdFlagsSize; omega
      omega)
  have hmid_spec : run mid σ5 = fun i =>
      if i = fl then decide takeIt
      else if outD ≤ i ∧ i < outD + (n + 5) then
        if takeIt then σ5 (p + extDOff n + (i - outD)) else σ5 i
      else σ5 i := by
    set g1 := isZeroG outD (p + extFZOff n) (n + 5) (p + extSubOff n)
    set g2 := isZeroG (p + extDOff n) (p + extFNzOff n) (n + 5) (p + extSubOff n)
    set gmid := [AG.x (p + extFNzOff n), AG.ccx (p + extFZOff n) (p + extFNzOff n) fl, AG.x (p + extFNzOff n)]
    set g12 := g1 ++ g2
    have hvg1 : Valid g1 := isZeroG_valid_local outD (p + extFZOff n) (n + 5) (p + extSubOff n)
      (by
        unfold Out extractWorkSize at hOp; unfold Out
        rcases hOp with h | h
        · exact Or.inl (by omega)
        · exact Or.inr (by omega))
      (by unfold extFZOff extSubOff; omega)
    have hvg2 : Valid g2 := isZeroG_valid_local (p + extDOff n) (p + extFNzOff n) (n + 5) (p + extSubOff n)
      (by unfold Out extDOff extSubOff; exact Or.inl (by omega))
      (by unfold extFNzOff extSubOff; omega)
    have hvg12 : Valid g12 := valid_append hvg1 hvg2
    have htg12 : Touch (fun i => i ≠ fl) g12 :=
      touch_append
        (touch_mono (fun i hi => by
          rcases hi with h | h | h
          · omega
          · unfold extractWorkSize extSubOff at hflp; unfold extFZOff at h; omega
          · unfold extractWorkSize extSubOff at hflp; unfold extSubOff at h; omega)
          (isZeroG_touch_local outD (p + extFZOff n) (n + 5) (p + extSubOff n)))
        (touch_mono (fun i hi => by
          rcases hi with h | h | h
          · unfold extractWorkSize extSubOff at hflp; unfold extDOff at h; omega
          · unfold extractWorkSize extSubOff at hflp; unfold extFNzOff at h; omega
          · unfold extractWorkSize extSubOff at hflp; unfold extSubOff at h; omega)
          (isZeroG_touch_local (p + extDOff n) (p + extFNzOff n) (n + 5) (p + extSubOff n)))
    have hgmid_out : ∀ i, i ≠ fl → run gmid (run g12 σ5) i = run g12 σ5 i := by
      intro i hi
      unfold gmid; simp only [run, List.foldl, AG.step]
      have hne_fl : p + extFNzOff n ≠ fl := by
        unfold extractWorkSize extSubOff at hflp; unfold extFNzOff; omega
      by_cases hfnz : i = p + extFNzOff n
      · subst hfnz
        simp [hne_fl]
      · simp [hfnz, hi]
    have hben12 := run_bennett_disjoint_local (σ := σ5) g12 gmid hvg12 htg12 hgmid_out
    have hrev12 : g2.reverse ++ g1.reverse = g12.reverse := by
      simp [g12, List.reverse_append]
    have hmid_eq : run mid σ5 = run (ccopyG fl (p + extDOff n) outD (n + 5)) (run (g12 ++ gmid ++ g12.reverse) σ5) := by
      unfold mid extractCopyMidG
      simp only [run_append]
      have : run (g2.reverse ++ g1.reverse) (run gmid (run g2 (run g1 σ5))) =
          run g12.reverse (run gmid (run g12 σ5)) := by
        rw [hrev12]; simp [g12, run_append]
      simpa [run_append] using congrArg (run (ccopyG fl (p + extDOff n) outD (n + 5))) this
    have hg1_run := isZeroG_spec outD (p + extFZOff n) (n + 5) (p + extSubOff n)
      (by
        unfold Out extractWorkSize at hOp; unfold Out
        rcases hOp with h | h
        · exact Or.inl (by omega)
        · exact Or.inr (by omega))
      (by unfold Out extractWorkSize extSubOff at hOp; unfold extFZOff; rcases hOp with h | h <;> omega)
      (by unfold extFZOff extSubOff; omega) σ5 hσ5_sub0
    have hg1_sub0 : ∀ i, p + extSubOff n ≤ i → i < p + extSubOff n + (n + 5) → run g1 σ5 i = false := by
      intro i hi1 hi2; rw [hg1_run]
      simp only [show i ≠ p + extFZOff n by unfold extSubOff at hi1; unfold extFZOff; omega, ↓reduceIte]
      exact hσ5_sub0 i hi1 hi2
    have hg2_run := isZeroG_spec (p + extDOff n) (p + extFNzOff n) (n + 5) (p + extSubOff n)
      (by unfold Out extDOff extSubOff; exact Or.inl (by omega))
      (by unfold extDOff extFNzOff; omega)
      (by unfold extFNzOff extSubOff; omega) (run g1 σ5) hg1_sub0
    have hg1_D : val (run g1 σ5) (p + extDOff n) (n + 5) = d := by
      rw [← hσ5_D]; apply val_congr; intro i hi1 hi2; rw [hg1_run]
      have hne : i ≠ p + extFZOff n := by
        unfold extDOff at hi1 hi2; unfold extFZOff; omega
      simp [hne]
    have hg12_fZ : run g12 σ5 (p + extFZOff n) = decide (val σ outD (n + 5) = 0) := by
      simp only [g12, run_append]; rw [hg2_run]
      have hne : p + extFZOff n ≠ p + extFNzOff n := by unfold extFZOff extFNzOff; omega
      simp only [hne, ↓reduceIte]
      rw [hg1_run]; simp [hσ5_fZ, hσ5_outD]
    have hg12_fNz : run g12 σ5 (p + extFNzOff n) = decide (d = 0) := by
      simp only [g12, run_append]; rw [hg2_run]
      simp only [↓reduceIte, hg1_D]
      rw [hg1_run]
      have hne : extFNzOff n ≠ extFZOff n := by unfold extFZOff extFNzOff; omega
      simp [hne, hσ5_fNz]
    have hg12_fl : run g12 σ5 fl = false := by
      rw [run_frame (writes_of_touch htg12) σ5 (fun h => h rfl), hσ5_fl]
    have hgmid_fl : run gmid (run g12 σ5) fl = decide takeIt := by
      set τ := run g12 σ5
      unfold gmid; simp only [run, List.foldl, AG.step]
      have hne1 : p + extFZOff n ≠ p + extFNzOff n := by unfold extFZOff extFNzOff; omega
      have hne2 : fl ≠ p + extFNzOff n := by unfold extractWorkSize extSubOff at hflp; unfold extFNzOff; omega
      simp only [hne1, hne2, ↓reduceIte]
      have hτZ : τ (p + extFZOff n) = decide (val σ outD (n + 5) = 0) := hg12_fZ
      have hτNz : τ (p + extFNzOff n) = decide (d = 0) := hg12_fNz
      have hτfl : τ fl = false := hg12_fl
      rw [hτZ, hτNz, hτfl]
      by_cases h1 : val σ outD (n + 5) = 0 <;> by_cases h2 : d = 0 <;> simp [takeIt, h1, h2]
    have hpre_eq : run (g12 ++ gmid ++ g12.reverse) σ5 = fun i => if i = fl then decide takeIt else σ5 i := by
      rw [hben12]; funext i
      by_cases hi : i = fl
      · subst hi; simp [hgmid_fl]
      · simp [hi]
    rw [hmid_eq, hpre_eq]
    funext i
    rw [ccopyG_spec fl (p + extDOff n) outD (n + 5)
      (by unfold Out extractWorkSize extSubOff at hOp; unfold extDOff; rcases hOp with h | h <;> first | exact Or.inr (by omega) | exact Or.inl (by omega))
      hflO]
    simp only [↓reduceIte]
    by_cases hif : i = fl
    · subst hif
      have hnotO : ¬ (outD ≤ i ∧ i < outD + (n + 5)) := by omega
      simp [hnotO]
    · simp only [hif, ↓reduceIte]
      by_cases hiO : outD ≤ i ∧ i < outD + (n + 5)
      · simp only [hiO, and_self, ↓reduceIte]
        have hneD : p + extDOff n + (i - outD) ≠ fl := by
          unfold extractWorkSize extSubOff at hflp; unfold extDOff; omega
        simp only [hneD, ↓reduceIte]
        by_cases ht : takeIt
        · simp only [ht, decide_true, Bool.true_and]
          have hσO0 : σ5 i = false := by
            have hz0 : val σ5 outD (n + 5) = 0 := by rw [hσ5_outD]; exact ht.1
            have hb := val_bit_ff σ5 outD (n + 5) (i - outD) (by omega)
            rw [hz0, Nat.add_sub_cancel' hiO.1] at hb
            simpa [natBit] using hb.symm
          simp [hσO0]
        · simp [ht]
      · simp [hiO]
  have hvf := extractCopyFwdG_valid MsBase cOff w' n p hw' hMp hCp
  let W : Nat → Prop := fun i => (outD ≤ i ∧ i < outD + (n + 5)) ∨ i = fl
  have htf : Touch (fun i => ¬ W i) fwd :=
    touch_mono (fun i hi => by
      intro hW
      rcases hi with h | h | h
      · rcases hW with hW | hW
        · rcases hOM with ho | ho <;> omega
        · omega
      · rcases hW with hW | hW
        · rcases hOC with ho | ho <;> omega
        · omega
      · rcases hW with hW | hW
        · unfold Out at hOp; rcases hOp with ho | ho <;> omega
        · omega)
      (extractCopyFwdG_touch MsBase cOff w' n p hw')
  have hmid_out : ∀ i, ¬ W i → run mid (run fwd σ) i = run fwd σ i := by
    intro i hW
    have hiO : ¬ (outD ≤ i ∧ i < outD + (n + 5)) := fun h => hW (Or.inl h)
    have hif : i ≠ fl := fun h => hW (Or.inr h)
    rw [hfwd_eq, hmid_spec]; simp [hif, hiO]
  have hben := run_bennett_disjoint_local (W := W) (σ := σ) fwd mid hvf htf hmid_out
  have hfull : run (extractCopyG MsBase cOff outD fl w' n p) σ = fun i =>
      if ¬ (outD ≤ i ∧ i < outD + (n + 5)) ∧ i ≠ fl then σ i
      else run mid σ5 i := by
    have hdef : extractCopyG MsBase cOff outD fl w' n p = fwd ++ mid ++ fwd.reverse := rfl
    rw [hdef, hben, hfwd_eq]
    funext i; by_cases hW : W i
    · have hnot : ¬ (¬ (outD ≤ i ∧ i < outD + (n + 5)) ∧ i ≠ fl) := by
        intro ⟨h1, h2⟩; dsimp only [W] at hW; rcases hW with h | h
        · exact h1 h
        · exact h2 h
      rw [ite_eq_left hW, ite_eq_right hnot]
    · have hyes : ¬ (outD ≤ i ∧ i < outD + (n + 5)) ∧ i ≠ fl :=
        ⟨fun h => hW (Or.inl h), fun h => hW (Or.inr h)⟩
      rw [ite_eq_right hW, ite_eq_left hyes]
  constructor
  · intro i hiO hif
    rw [hfull]; simp [hiO, hif]
  · rw [hfull]
    by_cases ht : takeIt
    · simp only [ht, ↓reduceIte]
      rw [← hσ5_D]
      have hval_shift : ∀ (σa σb : Asg) (ba bb k : Nat),
          (∀ j, j < k → σa (ba + j) = σb (bb + j)) → val σa ba k = val σb bb k := by
        intro σa σb ba bb k; induction k generalizing ba bb with
        | zero => intro _; rfl
        | succ k ih =>
          intro h; simp only [val]
          rw [show σa ba = σb bb by simpa using h 0 (Nat.zero_lt_succ k)]
          rw [ih (ba + 1) (bb + 1) (fun j hj => by
            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h (j + 1) (Nat.succ_lt_succ hj))]
      apply hval_shift; intro j hj
      have hmem : outD ≤ outD + j ∧ outD + j < outD + (n + 5) :=
        ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hj _⟩
      have hne : outD + j ≠ fl := by omega
      have hnot : ¬ (¬ (outD ≤ outD + j ∧ outD + j < outD + (n + 5)) ∧ outD + j ≠ fl) :=
        fun h => h.1 hmem
      simp only [hnot, ↓reduceIte]
      rw [hmid_spec]; simp [hne, hmem, ht]
    · simp only [ht, ↓reduceIte]
      apply val_congr; intro i hi1 hi2
      have hmem : outD ≤ i ∧ i < outD + (n + 5) := ⟨hi1, hi2⟩
      have hne : i ≠ fl := by omega
      have hnot : ¬ (¬ (outD ≤ i ∧ i < outD + (n + 5)) ∧ i ≠ fl) :=
        fun h => h.1 hmem
      simp only [hnot, ↓reduceIte]
      rw [hmid_spec]; simp only [hne, hmem, and_self, ht, ↓reduceIte]
      exact hσ5_outside i (by unfold Out at hOp; rcases hOp with h | h <;> omega)

/-! ### Part 3b (cont.): `extractBlockG`, `extractSweepG`, `extractDivisorG` specs & bounds -/

/-- Pure divisor-extraction step matching one `extractCopyG` copy `(w', a, os)`. -/
def extractCopyDiv (M w' n a : Nat) (os : List Bool) (acc : Nat) : Nat :=
  let d := findSplitDivisor M (safeA M a) (2 ^ (sweepL w' + 3))
    (kitaevDecodeNat (sweepS n) (sweepL w') os) (n + 4) (2 * n + 11)
  if acc = 0 ∧ d ≠ 0 then d else acc

/-- Pure scan over a list of `(a, os)` copies of width `w'`. -/
def extractBlockDiv (M w' n : Nat) : List (Nat × List Bool) → Nat → Nat
  | [], acc => acc
  | (a, os) :: rest, acc => extractBlockDiv M w' n rest (extractCopyDiv M w' n a os acc)

/-- Pure scan over all `(w', a, os)` triples from `extractSweep`. -/
def extractSweepDiv (M n : Nat) : List (Nat × Nat × List Bool) → Nat → Nat
  | [], acc => acc
  | (w', a, os) :: rest, acc => extractSweepDiv M n rest (extractCopyDiv M w' n a os acc)

/-- Pure divisor extracted from one round oracle outcome `ω`. -/
def extractDivisor (M n : Nat) (ω : Bits (roundOracleWires n)) : Nat :=
  extractSweepDiv M n (extractSweep n (candWidthsHalf n) ω) 0

private theorem extractSweepDiv_append (M n : Nat) :
    ∀ (xs ys : List (Nat × Nat × List Bool)) (acc : Nat),
      extractSweepDiv M n (xs ++ ys) acc = extractSweepDiv M n ys (extractSweepDiv M n xs acc)
  | [], _, _ => rfl
  | (w', a, os) :: xs, ys, acc => by
    simp only [List.cons_append, extractSweepDiv]
    exact extractSweepDiv_append M n xs ys _

private theorem extractSweepDiv_map (M w' n : Nat) :
    ∀ (xs : List (Nat × List Bool)) (acc : Nat),
      extractSweepDiv M n (xs.map (fun r => (w', r.1, r.2))) acc = extractBlockDiv M w' n xs acc
  | [], _ => rfl
  | (a, os) :: xs, acc => by
    simp only [List.map_cons, extractSweepDiv, extractBlockDiv]
    exact extractSweepDiv_map M w' n xs _

private theorem extractSweepDiv_ne_zero_preserve (M n : Nat) :
    ∀ (xs : List (Nat × Nat × List Bool)) (acc : Nat),
      acc ≠ 0 → extractSweepDiv M n xs acc = acc
  | [], _, _ => rfl
  | (w', a, os) :: xs, acc, hacc => by
    simp only [extractSweepDiv, extractCopyDiv, hacc, false_and, ↓reduceIte]
    exact extractSweepDiv_ne_zero_preserve M n xs acc hacc

theorem extractDivisor_ne_zero_of_oracleHit {M n : Nat} {ω : Bits (roundOracleWires n)}
    (h : OracleHit M n (n + 4) (2 * n + 11) ω) :
    extractDivisor M n ω ≠ 0 := by
  unfold extractDivisor
  have hmem : ∀ (xs : List (Nat × Nat × List Bool)) (acc : Nat),
      (∃ p ∈ xs, findSplitDivisor M (safeA M p.2.1) (2 ^ (sweepL p.1 + 3))
        (kitaevDecodeNat (sweepS n) (sweepL p.1) p.2.2) (n + 4) (2 * n + 11) ≠ 0) →
      extractSweepDiv M n xs acc ≠ 0 := by
    intro xs
    induction xs with
    | nil => intro _ ⟨_, hm, _⟩; simp at hm
    | cons p rest ih =>
      intro acc ⟨q, hq, hqd⟩
      rcases p with ⟨w', a, os⟩
      simp only [extractSweepDiv]
      by_cases hacc : acc = 0
      · subst hacc
        rcases List.mem_cons.mp hq with rfl | hq'
        · dsimp only at hqd
          unfold extractCopyDiv
          rw [ite_eq_left ⟨rfl, hqd⟩, extractSweepDiv_ne_zero_preserve M n rest _ hqd]
          exact hqd
        · by_cases hd : findSplitDivisor M (safeA M a) (2 ^ (sweepL w' + 3))
              (kitaevDecodeNat (sweepS n) (sweepL w') os) (n + 4) (2 * n + 11) = 0
          · unfold extractCopyDiv
            have hcond : ¬ (0 = 0 ∧ findSplitDivisor M (safeA M a) (2 ^ (sweepL w' + 3))
                (kitaevDecodeNat (sweepS n) (sweepL w') os) (n + 4) (2 * n + 11) ≠ 0) :=
              fun h => h.2 hd
            rw [ite_eq_right hcond]
            exact ih 0 ⟨q, hq', hqd⟩
          · unfold extractCopyDiv
            rw [ite_eq_left ⟨rfl, hd⟩, extractSweepDiv_ne_zero_preserve M n rest _ hd]
            exact hd
      · unfold extractCopyDiv
        simp only [hacc, false_and, ↓reduceIte]
        rw [extractSweepDiv_ne_zero_preserve M n rest acc hacc]
        exact hacc
  exact hmem _ 0 h

/-- Witness extracted from a list of `(w', a, os)` triples: picks the first hitting triple,
    or falls back to the head triple (or `⟨0, 2, 0⟩` on empty list). -/
def pickWitnessAux (M n : Nat) (fallback : SplitWitness) :
    List (Nat × Nat × List Bool) → SplitWitness
  | [] => fallback
  | (w', a, os) :: rest =>
    let wit : SplitWitness := ⟨safeA M a, 2 ^ (sweepL w' + 3), kitaevDecodeNat (sweepS n) (sweepL w') os⟩
    if findSplitDivisor M wit.a wit.Q wit.c (n + 4) (2 * n + 11) ≠ 0 then wit
    else pickWitnessAux M n fallback rest

def pickWitness (M n : Nat) (ω : Bits (roundOracleWires n)) : SplitWitness :=
  match extractSweep n (candWidthsHalf n) ω with
  | [] => ⟨0, 2, 0⟩
  | (w', a, os) :: rest =>
    let firstWit : SplitWitness := ⟨safeA M a, 2 ^ (sweepL w' + 3), kitaevDecodeNat (sweepS n) (sweepL w') os⟩
    pickWitnessAux M n firstWit ((w', a, os) :: rest)

theorem extractSweep_nonempty {n : Nat} (hn : 6 ≤ n) (ω : Bits (roundOracleWires n)) :
    extractSweep n (candWidthsHalf n) ω ≠ [] := by
  have hcw : candWidthsHalf n = 2 :: List.range' 3 (n / 2 - 2) := by
    unfold candWidthsHalf
    have : n / 2 - 1 = (n / 2 - 2) + 1 := by omega
    rw [this]; rfl
  intro hemp
  have hlen : (extractSweep n (candWidthsHalf n) ω).length = 0 := by rw [hemp]; rfl
  have hpos : 0 < (extractSweep n (candWidthsHalf n) ω).length := by
    have : ∀ (ws : List Nat) (bs : Bits (sweepWiresR n ws)),
        (extractSweep n ws bs).length = (ws.map (sweepKR n)).sum := by
      intro ws; induction ws with
      | nil => intro _; rfl
      | cons w' ws ih =>
        intro bs
        simp only [extractSweep, List.length_append, List.length_map, List.map_cons, List.sum_cons]
        rw [(extractBlock_valid w' (sweepL w') (sweepS n) (sweepKR n w') _).1, ih]
    rw [this, hcw]; simp only [List.map_cons, List.sum_cons]; unfold sweepKR ampR; omega
  omega

theorem extractDivisor_eq_findSplitDivisor_pickWitness {M n : Nat} (hn : 6 ≤ n)
    (ω : Bits (roundOracleWires n)) :
    extractDivisor M n ω =
      findSplitDivisor M (pickWitness M n ω).a (pickWitness M n ω).Q (pickWitness M n ω).c
        (n + 4) (2 * n + 11) := by
  unfold extractDivisor pickWitness
  have hne := extractSweep_nonempty hn ω
  cases hxs : extractSweep n (candWidthsHalf n) ω with
  | nil => exact absurd hxs hne
  | cons p0 rest0 =>
    rcases p0 with ⟨w0, a0, os0⟩
    set firstWit : SplitWitness := ⟨safeA M a0, 2 ^ (sweepL w0 + 3), kitaevDecodeNat (sweepS n) (sweepL w0) os0⟩
    have haux : ∀ (xs : List (Nat × Nat × List Bool)),
        (findSplitDivisor M firstWit.a firstWit.Q firstWit.c (n + 4) (2 * n + 11) = 0 ∨
         ∃ p ∈ xs, findSplitDivisor M (safeA M p.2.1) (2 ^ (sweepL p.1 + 3))
           (kitaevDecodeNat (sweepS n) (sweepL p.1) p.2.2) (n + 4) (2 * n + 11) ≠ 0) →
        extractSweepDiv M n xs 0 =
          findSplitDivisor M (pickWitnessAux M n firstWit xs).a
            (pickWitnessAux M n firstWit xs).Q
            (pickWitnessAux M n firstWit xs).c (n + 4) (2 * n + 11) := by
      intro xs; induction xs with
      | nil =>
        intro h
        rcases h with h0 | ⟨_, hm, _⟩
        · simp [extractSweepDiv, pickWitnessAux, h0]
        · simp at hm
      | cons p rest ih =>
        intro h
        rcases p with ⟨w', a, os⟩
        simp only [extractSweepDiv, extractCopyDiv, pickWitnessAux]
        by_cases hd : findSplitDivisor M (safeA M a) (2 ^ (sweepL w' + 3))
            (kitaevDecodeNat (sweepS n) (sweepL w') os) (n + 4) (2 * n + 11) = 0
        · simp only [hd, ne_eq, not_true_eq_false, and_false, ↓reduceIte]
          apply ih
          rcases h with h0 | ⟨q, hq, hqd⟩
          · exact Or.inl h0
          · rcases List.mem_cons.mp hq with rfl | hq'
            · exact absurd hd hqd
            · exact Or.inr ⟨q, hq', hqd⟩
        · simp only [hd, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
          exact extractSweepDiv_ne_zero_preserve M n rest _ hd
    apply haux
    by_cases h0 : findSplitDivisor M firstWit.a firstWit.Q firstWit.c (n + 4) (2 * n + 11) = 0
    · exact Or.inl h0
    · exact Or.inr ⟨(w0, a0, os0), List.mem_cons_self, h0⟩

theorem extractDivisor_sound {M n : Nat} (hn : 6 ≤ n) (ω : Bits (roundOracleWires n))
    (h : extractDivisor M n ω ≠ 0) :
    isProperDivisor M (extractDivisor M n ω) := by
  rw [extractDivisor_eq_findSplitDivisor_pickWitness hn ω] at h ⊢
  exact findSplitDivisor_sound M _ _ _ (n + 4) (2 * n + 11) h

theorem extractDivisor_le {M n : Nat} (hn : 6 ≤ n) (hM : M ≤ 2 ^ (n + 4))
    (ω : Bits (roundOracleWires n)) :
    extractDivisor M n ω ≤ 2 ^ (n + 4) := by
  by_cases h0 : extractDivisor M n ω = 0
  · rw [h0]; exact Nat.zero_le _
  · have hp := extractDivisor_sound hn ω h0
    have := hp.2.1; omega

theorem extractDivisor_zero_of_M_zero {n : Nat} (hn : 6 ≤ n) (ω : Bits (roundOracleWires n)) :
    extractDivisor 0 n ω = 0 := by
  by_contra h
  have hp := extractDivisor_sound hn ω h
  have := hp.1; have := hp.2.1; omega

/-! #### `bitsTake` / `bitsDrop` indexing helpers -/

private theorem bitsTake_get_ff {m2 : Nat} : ∀ (m1 : Nat) (bs : Bits (m2 + m1)) (i : Fin m1),
    (bitsTake m1 bs).get i = bs.get ⟨i.val, by omega⟩
  | 0, _, i => Fin.elim0 i
  | m1 + 1, .cons b rest, ⟨0, _⟩ => rfl
  | m1 + 1, .cons b rest, ⟨j + 1, hj⟩ => by
    exact bitsTake_get_ff m1 rest ⟨j, Nat.lt_of_succ_lt_succ hj⟩

private theorem bitsDrop_get_ff {m2 : Nat} : ∀ (m1 : Nat) (bs : Bits (m2 + m1)) (i : Fin m2),
    (bitsDrop m1 bs).get i = bs.get ⟨m1 + i.val, by omega⟩
  | 0, bs, i => by simp [bitsDrop]
  | m1 + 1, .cons b rest, i => by
    simp only [bitsDrop]
    have h := bitsDrop_get_ff m1 rest i
    simpa [Bits.get, Nat.succ_add] using h

private theorem readBits_congr (σ1 σ2 : Asg) (b1 b2 : Nat) :
    ∀ k, (∀ j, j < k → σ1 (b1 + j) = σ2 (b2 + j)) → readBits σ1 b1 k = readBits σ2 b2 k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [readBits, List.cons.injEq]
    constructor
    · simpa using h 0 (Nat.zero_lt_succ k)
    · exact readBits_congr σ1 σ2 (b1 + 1) (b2 + 1) k (fun j hj => by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h (j + 1) (Nat.succ_lt_succ hj))

private theorem val_shift_congr (σ1 σ2 : Asg) (b1 b2 : Nat) :
    ∀ k, (∀ j, j < k → σ1 (b1 + j) = σ2 (b2 + j)) → val σ1 b1 k = val σ2 b2 k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [val]
    rw [show σ1 b1 = σ2 b2 by simpa using h 0 (Nat.zero_lt_succ k)]
    rw [val_shift_congr σ1 σ2 (b1 + 1) (b2 + 1) k (fun j hj => by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h (j + 1) (Nat.succ_lt_succ hj))]

/-! #### `extractBlockG` validity, touch, writes, gate bound, and exact spec -/

theorem extractBlockG_valid (MsBase bOff outD rfBase w' n p : Nat) (hw' : w' ≤ n / 2) :
    ∀ K,
      Out MsBase (n + 5) p (extractWorkSize n) →
      Out bOff (step1WiresNA w' (sweepL w') (sweepS n) * K) p (extractWorkSize n) →
      Out outD (n + 5) p (extractWorkSize n) →
      (rfBase + K ≤ outD ∨ outD + (n + 5) ≤ rfBase) →
      (rfBase + K ≤ p ∨ p + extractWorkSize n ≤ rfBase) →
      Valid (extractBlockG MsBase bOff outD rfBase w' n p K)
  | 0, _, _, _, _, _ => fun _ h => absurd h List.not_mem_nil
  | K + 1, hMp, hBp, hOp, hRO, hRp => by
    unfold extractBlockG
    have htail_eq : step1WiresNA w' (sweepL w') (sweepS n) +
        step1WiresNA w' (sweepL w') (sweepS n) * K =
        step1WiresNA w' (sweepL w') (sweepS n) * (K + 1) := by
      rw [Nat.mul_succ, Nat.add_comm]
    refine valid_append ?_ ?_
    · exact extractCopyG_valid MsBase bOff outD rfBase w' n p hw' hMp
        (by unfold Out at hBp ⊢; rcases hBp with h | h <;> first | exact Or.inl (by omega) | exact Or.inr (by omega))
        hOp
        (by rcases hRO with h | h <;> omega)
        (by rcases hRp with h | h <;> omega)
    · exact extractBlockG_valid MsBase (bOff + step1WiresNA w' (sweepL w') (sweepS n))
        outD (rfBase + 1) w' n p hw' K hMp
        (by unfold Out at hBp ⊢; rcases hBp with h | h <;> first | exact Or.inl (by omega) | exact Or.inr (by omega))
        hOp
        (by rcases hRO with h | h <;> omega)
        (by rcases hRp with h | h <;> omega)

theorem extractBlockG_touch (MsBase bOff outD rfBase w' n p : Nat) (hw' : w' ≤ n / 2) :
    ∀ K,
      Touch (fun i =>
        (MsBase ≤ i ∧ i < MsBase + (n + 5)) ∨
        (bOff ≤ i ∧ i < bOff + step1WiresNA w' (sweepL w') (sweepS n) * K) ∨
        (outD ≤ i ∧ i < outD + (n + 5)) ∨
        (rfBase ≤ i ∧ i < rfBase + K) ∨
        (p ≤ i ∧ i < p + extractWorkSize n))
        (extractBlockG MsBase bOff outD rfBase w' n p K)
  | 0 => fun _ h => absurd h List.not_mem_nil
  | K + 1 => by
    unfold extractBlockG
    have htail_eq : step1WiresNA w' (sweepL w') (sweepS n) +
        step1WiresNA w' (sweepL w') (sweepS n) * K =
        step1WiresNA w' (sweepL w') (sweepS n) * (K + 1) := by
      rw [Nat.mul_succ, Nat.add_comm]
    refine touch_append ?_ ?_
    · exact touch_mono (fun i hi => by
        rcases hi with h | h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨h.1, by omega⟩)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h))))
        (extractCopyG_touch MsBase bOff outD rfBase w' n p hw')
    · exact touch_mono (fun i hi => by
        rcases hi with h | h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h))))
        (extractBlockG_touch MsBase (bOff + step1WiresNA w' (sweepL w') (sweepS n))
          outD (rfBase + 1) w' n p hw' K)

theorem extractBlockG_writes (MsBase bOff outD rfBase w' n p : Nat) (hw' : w' ≤ n / 2) :
    ∀ K,
      WritesIn (fun i =>
        (MsBase ≤ i ∧ i < MsBase + (n + 5)) ∨
        (outD ≤ i ∧ i < outD + (n + 5)) ∨
        (rfBase ≤ i ∧ i < rfBase + K) ∨
        (p ≤ i ∧ i < p + extractWorkSize n))
        (extractBlockG MsBase bOff outD rfBase w' n p K)
  | 0 => fun _ h => absurd h List.not_mem_nil
  | K + 1 => by
    unfold extractBlockG
    refine writes_append ?_ ?_
    · exact writes_mono (fun i hi => by
        rcases hi with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
        · exact Or.inr (Or.inr (Or.inr h)))
        (extractCopyG_writes MsBase bOff outD rfBase w' n p hw')
    · exact writes_mono (fun i hi => by
        rcases hi with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
        · exact Or.inr (Or.inr (Or.inr h)))
        (extractBlockG_writes MsBase (bOff + step1WiresNA w' (sweepL w') (sweepS n))
          outD (rfBase + 1) w' n p hw' K)

theorem length_extractBlockG_le (MsBase bOff outD rfBase w' n p : Nat) (hw' : w' ≤ n / 2) :
    ∀ K, (extractBlockG MsBase bOff outD rfBase w' n p K).length ≤
      K * (60000000000 * (n + 1) ^ 7)
  | 0 => by simp [extractBlockG]
  | K + 1 => by
    unfold extractBlockG
    rw [List.length_append, Nat.succ_mul, Nat.add_comm (K * _)]
    exact Nat.add_le_add (length_extractCopyG_poly MsBase bOff outD rfBase w' n p hw')
      (length_extractBlockG_le MsBase _ outD _ w' n p hw' K)

theorem extractBlockG_spec (MsBase bOff outD rfBase w' n p : Nat) (hw' : w' ≤ n / 2) :
    ∀ (K : Nat) (σ : Asg) (blk : Bits (step1WiresNA w' (sweepL w') (sweepS n) * K)),
      Out MsBase (n + 5) p (extractWorkSize n) →
      Out bOff (step1WiresNA w' (sweepL w') (sweepS n) * K) p (extractWorkSize n) →
      Out outD (n + 5) p (extractWorkSize n) →
      (outD + (n + 5) ≤ MsBase ∨ MsBase + (n + 5) ≤ outD) →
      (outD + (n + 5) ≤ bOff ∨ bOff + step1WiresNA w' (sweepL w') (sweepS n) * K ≤ outD) →
      (rfBase + K ≤ MsBase ∨ MsBase + (n + 5) ≤ rfBase) →
      (rfBase + K ≤ bOff ∨ bOff + step1WiresNA w' (sweepL w') (sweepS n) * K ≤ rfBase) →
      (rfBase + K ≤ outD ∨ outD + (n + 5) ≤ rfBase) →
      (rfBase + K ≤ p ∨ p + extractWorkSize n ≤ rfBase) →
      (∀ i, p ≤ i → i < p + extractWorkSize n → σ i = false) →
      (∀ j, j < K → σ (rfBase + j) = false) →
      val σ MsBase (n + 5) ≤ 2 ^ (n + 4) →
      (∀ i : Fin (step1WiresNA w' (sweepL w') (sweepS n) * K), σ (bOff + i.val) = blk.get i) →
      (∀ i, ¬ (outD ≤ i ∧ i < outD + (n + 5)) → ¬ (rfBase ≤ i ∧ i < rfBase + K) →
        run (extractBlockG MsBase bOff outD rfBase w' n p K) σ i = σ i) ∧
      val (run (extractBlockG MsBase bOff outD rfBase w' n p K) σ) outD (n + 5) =
        extractBlockDiv (val σ MsBase (n + 5)) w' n
          (extractBlock w' (sweepL w') (sweepS n) K blk) (val σ outD (n + 5))
  | 0, σ, blk, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
    simp [extractBlockG, extractBlock, extractBlockDiv, run]
  | K + 1, σ, blk, hMp, hBp, hOp, hOM, hOB, hRM, hRB, hRO, hRp, hz, hrf, hMw, hblk => by
    unfold extractBlockG
    rw [run_append]
    set S := sweepS n
    set L := sweepL w'
    set stepW := step1WiresNA w' L S
    have hstepW_eq : step1WiresNA w' (sweepL w') (sweepS n) = stepW := rfl
    have htail_eq : stepW * K + stepW = stepW * (K + 1) := Nat.mul_succ stepW K
    have hcopy := extractCopyG_spec MsBase bOff outD rfBase w' n p hw' σ
      hMp
      (by unfold Out at hBp ⊢; rcases hBp with h | h <;> first | exact Or.inl (by omega) | exact Or.inr (by omega))
      hOp hOM
      (by rcases hOB with h | h <;> first | exact Or.inl (by omega) | exact Or.inr (by omega))
      (by rcases hRM with h | h <;> omega)
      (by rcases hRB with h | h <;> omega)
      (by rcases hRO with h | h <;> omega)
      (by rcases hRp with h | h <;> omega)
      hz (by simpa using hrf 0 (Nat.zero_lt_succ K)) hMw
    set σ1 := run (extractCopyG MsBase bOff outD rfBase w' n p) σ
    have hσ1_rest : ∀ i, ¬ (outD ≤ i ∧ i < outD + (n + 5)) → i ≠ rfBase → σ1 i = σ i := hcopy.1
    have hσ1_M : val σ1 MsBase (n + 5) = val σ MsBase (n + 5) := by
      apply val_congr; intro i hi1 hi2
      exact hσ1_rest i (by rcases hOM with h | h <;> omega) (by rcases hRM with h | h <;> omega)
    have hσ1_hz : ∀ i, p ≤ i → i < p + extractWorkSize n → σ1 i = false := by
      intro i hi1 hi2
      rw [hσ1_rest i (by unfold Out at hOp; rcases hOp with h | h <;> omega)
        (by rcases hRp with h | h <;> omega)]
      exact hz i hi1 hi2
    have hσ1_rf : ∀ j, j < K → σ1 (rfBase + 1 + j) = false := by
      intro j hj
      rw [hσ1_rest (rfBase + 1 + j) (by rcases hRO with h | h <;> omega) (by omega)]
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrf (j + 1) (Nat.succ_lt_succ hj)
    have hσ1_blk : ∀ i : Fin (stepW * K), σ1 (bOff + stepW + i.val) =
        (bitsDrop stepW blk).get i := by
      intro i
      have hilt := i.isLt
      rw [hσ1_rest (bOff + stepW + i.val)
        (by rcases hOB with h | h <;> omega)
        (by rcases hRB with h | h <;> omega)]
      have hi' : stepW + i.val < stepW * (K + 1) := by have := i.isLt; omega
      rw [Nat.add_assoc, hblk ⟨stepW + i.val, hi'⟩]
      exact (bitsDrop_get_ff (m2 := stepW * K) stepW blk i).symm
    have hih := extractBlockG_spec MsBase (bOff + stepW) outD (rfBase + 1) w' n p hw' K σ1
      (bitsDrop stepW blk) hMp
      (by unfold Out at hBp ⊢; rw [hstepW_eq]; rcases hBp with h | h <;> first | exact Or.inl (by omega) | exact Or.inr (by omega))
      hOp hOM
      (by rw [hstepW_eq]; rcases hOB with h | h <;> first | exact Or.inl (by omega) | exact Or.inr (by omega))
      (by rcases hRM with h | h <;> omega)
      (by rw [hstepW_eq]; rcases hRB with h | h <;> omega)
      (by rcases hRO with h | h <;> omega)
      (by rcases hRp with h | h <;> omega)
      hσ1_hz hσ1_rf (by rw [hσ1_M]; exact hMw) hσ1_blk
    constructor
    · intro i hiO hiR
      rw [hih.1 i hiO (by omega)]
      exact hσ1_rest i hiO (by omega)
    · rw [hih.2, hσ1_M, hcopy.2]
      simp only [extractBlock, extractBlockDiv, extractCopy]
      have hks : (kitSched S L).length = 2 * L * S := length_kitSched_local S L
      have hos_eq : readBits σ bOff (2 * L * S) =
          readBits (envOf (bitsTake stepW blk)) 0 (kitSched S L).length := by
        rw [hks]
        apply readBits_congr
        intro j hj
        have hj1 : j < stepW := by unfold stepW step1WiresNA kIC; omega
        have hj2 : j < stepW * (K + 1) := by omega
        rw [hblk ⟨j, hj2⟩]
        simp only [Nat.zero_add, envOf, hj1, ↓reduceDIte]
        exact (bitsTake_get_ff (m2 := stepW * K) stepW blk ⟨j, hj1⟩).symm
      have ha_eq : val σ (bOff + 2 * L * S + 1 + icAb w') w' =
          val (envOf (bitsTake stepW blk)) ((kitSched S L).length + 1 + icAb w') w' := by
        apply val_shift_congr
        intro j hj
        have hj1 : (kitSched S L).length + 1 + icAb w' + j < stepW := by
          unfold stepW step1WiresNA kIC icAb; omega
        have hj2 : (kitSched S L).length + 1 + icAb w' + j < stepW * (K + 1) := by omega
        have hidx : bOff + 2 * L * S + 1 + icAb w' + j =
            bOff + ((kitSched S L).length + 1 + icAb w' + j) := by omega
        rw [hidx, hblk ⟨(kitSched S L).length + 1 + icAb w' + j, hj2⟩]
        simp only [envOf, hj1, ↓reduceDIte]
        exact (bitsTake_get_ff (m2 := stepW * K) stepW blk ⟨_, hj1⟩).symm
      rw [hos_eq, ha_eq]; rfl

/-! #### `extractSweepG` and `extractDivisorG` validity, touch, writes, gate bound, and exact spec -/

theorem extractSweepG_valid (MsBase sOff outD rfBase n p : Nat) :
    ∀ ws : List Nat,
      (∀ w' ∈ ws, w' ≤ n / 2) →
      Out MsBase (n + 5) p (extractWorkSize n) →
      Out sOff (sweepWiresR n ws) p (extractWorkSize n) →
      Out outD (n + 5) p (extractWorkSize n) →
      (rfBase + (ws.map (sweepKR n)).sum ≤ outD ∨ outD + (n + 5) ≤ rfBase) →
      (rfBase + (ws.map (sweepKR n)).sum ≤ p ∨ p + extractWorkSize n ≤ rfBase) →
      Valid (extractSweepG MsBase sOff outD rfBase n p ws)
  | [], _, _, _, _, _, _ => fun _ h => absurd h List.not_mem_nil
  | w' :: ws, hws, hMp, hSp, hOp, hRO, hRp => by
    unfold extractSweepG
    simp only [sweepWiresR, List.map_cons, List.sum_cons] at hSp hRO hRp
    have hw' : w' ≤ n / 2 := hws w' List.mem_cons_self
    have hws' : ∀ u ∈ ws, u ≤ n / 2 := fun u hu => hws u (List.mem_cons_of_mem w' hu)
    have hbw : blockWiresR n w' = step1WiresNA w' (sweepL w') (sweepS n) * sweepKR n w' := rfl
    refine valid_append ?_ ?_
    · exact extractBlockG_valid MsBase sOff outD rfBase w' n p hw' (sweepKR n w') hMp
        (by unfold Out at hSp ⊢; rw [← hbw]; rcases hSp with h | h <;> first | exact Or.inl (by omega) | exact Or.inr (by omega))
        hOp
        (by rcases hRO with h | h <;> omega)
        (by rcases hRp with h | h <;> omega)
    · exact extractSweepG_valid MsBase (sOff + blockWiresR n w') outD (rfBase + sweepKR n w') n p ws
        hws' hMp
        (by unfold Out at hSp ⊢; rcases hSp with h | h <;> first | exact Or.inl (by omega) | exact Or.inr (by omega))
        hOp
        (by rcases hRO with h | h <;> omega)
        (by rcases hRp with h | h <;> omega)

theorem extractSweepG_touch (MsBase sOff outD rfBase n p : Nat) :
    ∀ ws : List Nat,
      (∀ w' ∈ ws, w' ≤ n / 2) →
      Touch (fun i =>
        (MsBase ≤ i ∧ i < MsBase + (n + 5)) ∨
        (sOff ≤ i ∧ i < sOff + sweepWiresR n ws) ∨
        (outD ≤ i ∧ i < outD + (n + 5)) ∨
        (rfBase ≤ i ∧ i < rfBase + (ws.map (sweepKR n)).sum) ∨
        (p ≤ i ∧ i < p + extractWorkSize n))
        (extractSweepG MsBase sOff outD rfBase n p ws)
  | [], _ => fun _ h => absurd h List.not_mem_nil
  | w' :: ws, hws => by
    unfold extractSweepG
    have hw' : w' ≤ n / 2 := hws w' List.mem_cons_self
    have hws' : ∀ u ∈ ws, u ≤ n / 2 := fun u hu => hws u (List.mem_cons_of_mem w' hu)
    have hbw : blockWiresR n w' = step1WiresNA w' (sweepL w') (sweepS n) * sweepKR n w' := rfl
    simp only [sweepWiresR, List.map_cons, List.sum_cons]
    refine touch_append ?_ ?_
    · exact touch_mono (fun i hi => by
        rcases hi with h | h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨h.1, by rw [← hbw] at h; omega⟩)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, by omega⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h))))
        (extractBlockG_touch MsBase sOff outD rfBase w' n p hw' (sweepKR n w'))
    · exact touch_mono (fun i hi => by
        rcases hi with h | h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h))))
        (extractSweepG_touch MsBase (sOff + blockWiresR n w') outD (rfBase + sweepKR n w') n p ws hws')

theorem extractSweepG_writes (MsBase sOff outD rfBase n p : Nat) :
    ∀ ws : List Nat,
      (∀ w' ∈ ws, w' ≤ n / 2) →
      WritesIn (fun i =>
        (MsBase ≤ i ∧ i < MsBase + (n + 5)) ∨
        (outD ≤ i ∧ i < outD + (n + 5)) ∨
        (rfBase ≤ i ∧ i < rfBase + (ws.map (sweepKR n)).sum) ∨
        (p ≤ i ∧ i < p + extractWorkSize n))
        (extractSweepG MsBase sOff outD rfBase n p ws)
  | [], _ => fun _ h => absurd h List.not_mem_nil
  | w' :: ws, hws => by
    unfold extractSweepG
    have hw' : w' ≤ n / 2 := hws w' List.mem_cons_self
    have hws' : ∀ u ∈ ws, u ≤ n / 2 := fun u hu => hws u (List.mem_cons_of_mem w' hu)
    simp only [List.map_cons, List.sum_cons]
    refine writes_append ?_ ?_
    · exact writes_mono (fun i hi => by
        rcases hi with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl ⟨h.1, by omega⟩))
        · exact Or.inr (Or.inr (Or.inr h)))
        (extractBlockG_writes MsBase sOff outD rfBase w' n p hw' (sweepKR n w'))
    · exact writes_mono (fun i hi => by
        rcases hi with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
        · exact Or.inr (Or.inr (Or.inr h)))
        (extractSweepG_writes MsBase (sOff + blockWiresR n w') outD (rfBase + sweepKR n w') n p ws hws')

theorem extractSweepG_spec (MsBase sOff outD rfBase n p : Nat) :
    ∀ (ws : List Nat) (σ : Asg) (ω : Bits (sweepWiresR n ws)),
      (∀ w' ∈ ws, w' ≤ n / 2) →
      Out MsBase (n + 5) p (extractWorkSize n) →
      Out sOff (sweepWiresR n ws) p (extractWorkSize n) →
      Out outD (n + 5) p (extractWorkSize n) →
      (outD + (n + 5) ≤ MsBase ∨ MsBase + (n + 5) ≤ outD) →
      (outD + (n + 5) ≤ sOff ∨ sOff + sweepWiresR n ws ≤ outD) →
      (rfBase + (ws.map (sweepKR n)).sum ≤ MsBase ∨ MsBase + (n + 5) ≤ rfBase) →
      (rfBase + (ws.map (sweepKR n)).sum ≤ sOff ∨ sOff + sweepWiresR n ws ≤ rfBase) →
      (rfBase + (ws.map (sweepKR n)).sum ≤ outD ∨ outD + (n + 5) ≤ rfBase) →
      (rfBase + (ws.map (sweepKR n)).sum ≤ p ∨ p + extractWorkSize n ≤ rfBase) →
      (∀ i, p ≤ i → i < p + extractWorkSize n → σ i = false) →
      (∀ j, j < (ws.map (sweepKR n)).sum → σ (rfBase + j) = false) →
      val σ MsBase (n + 5) ≤ 2 ^ (n + 4) →
      (∀ i : Fin (sweepWiresR n ws), σ (sOff + i.val) = ω.get i) →
      (∀ i, ¬ (outD ≤ i ∧ i < outD + (n + 5)) →
        ¬ (rfBase ≤ i ∧ i < rfBase + (ws.map (sweepKR n)).sum) →
        run (extractSweepG MsBase sOff outD rfBase n p ws) σ i = σ i) ∧
      val (run (extractSweepG MsBase sOff outD rfBase n p ws) σ) outD (n + 5) =
        extractSweepDiv (val σ MsBase (n + 5)) n (extractSweep n ws ω) (val σ outD (n + 5))
  | [], σ, ω, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
    simp [extractSweepG, extractSweep, extractSweepDiv, run]
  | w' :: ws, σ, ω, hws, hMp, hSp, hOp, hOM, hOS, hRM, hRS, hRO, hRp, hz, hrf, hMw, hω => by
    unfold extractSweepG
    rw [run_append]
    simp only [sweepWiresR, List.map_cons, List.sum_cons] at hSp hOS hRM hRS hRO hRp hrf ⊢
    have hw' : w' ≤ n / 2 := hws w' List.mem_cons_self
    have hws' : ∀ u ∈ ws, u ≤ n / 2 := fun u hu => hws u (List.mem_cons_of_mem w' hu)
    have hbw : blockWiresR n w' = step1WiresNA w' (sweepL w') (sweepS n) * sweepKR n w' := rfl
    have hblk_get : ∀ i : Fin (blockWiresR n w'),
        σ (sOff + i.val) = (bitsTake (blockWiresR n w') ω).get i := by
      intro i
      have hi : i.val < sweepWiresR n ws + blockWiresR n w' := by have := i.isLt; omega
      rw [hω ⟨i.val, hi⟩]
      exact (bitsTake_get_ff (m2 := sweepWiresR n ws) (blockWiresR n w') ω i).symm
    have hb := extractBlockG_spec MsBase sOff outD rfBase w' n p hw' (sweepKR n w') σ
      (bitsTake (blockWiresR n w') ω) hMp
      (by unfold Out at hSp ⊢; rw [← hbw]; rcases hSp with h | h <;> first | exact Or.inl (by omega) | exact Or.inr (by omega))
      hOp hOM
      (by rw [← hbw]; rcases hOS with h | h <;> first | exact Or.inl (by omega) | exact Or.inr (by omega))
      (by rcases hRM with h | h <;> omega)
      (by rw [← hbw]; rcases hRS with h | h <;> omega)
      (by rcases hRO with h | h <;> omega)
      (by rcases hRp with h | h <;> omega)
      hz (fun j hj => hrf j (by omega)) hMw hblk_get
    set σ1 := run (extractBlockG MsBase sOff outD rfBase w' n p (sweepKR n w')) σ
    have hσ1_M : val σ1 MsBase (n + 5) = val σ MsBase (n + 5) := by
      apply val_congr; intro i hi1 hi2
      exact hb.1 i (by rcases hOM with h | h <;> omega) (by rcases hRM with h | h <;> omega)
    have hσ1_hz : ∀ i, p ≤ i → i < p + extractWorkSize n → σ1 i = false := by
      intro i hi1 hi2
      rw [hb.1 i (by unfold Out at hOp; rcases hOp with h | h <;> omega)
        (by rcases hRp with h | h <;> omega)]
      exact hz i hi1 hi2
    have hσ1_rf : ∀ j, j < (ws.map (sweepKR n)).sum → σ1 (rfBase + sweepKR n w' + j) = false := by
      intro j hj
      rw [hb.1 _ (by rcases hRO with h | h <;> omega) (by omega)]
      simpa [Nat.add_assoc] using hrf (sweepKR n w' + j) (by omega)
    have hσ1_ω : ∀ i : Fin (sweepWiresR n ws),
        σ1 (sOff + blockWiresR n w' + i.val) = (bitsDrop (blockWiresR n w') ω).get i := by
      intro i
      have hilt := i.isLt
      rw [hb.1 _
        (by rcases hOS with h | h <;> omega)
        (by rcases hRS with h | h <;> omega)]
      have hi : blockWiresR n w' + i.val < sweepWiresR n ws + blockWiresR n w' := by
        have := i.isLt; omega
      rw [Nat.add_assoc, hω ⟨blockWiresR n w' + i.val, hi⟩]
      exact (bitsDrop_get_ff (m2 := sweepWiresR n ws) (blockWiresR n w') ω i).symm
    have hih := extractSweepG_spec MsBase (sOff + blockWiresR n w') outD (rfBase + sweepKR n w')
      n p ws σ1 (bitsDrop (blockWiresR n w') ω) hws' hMp
      (by unfold Out at hSp ⊢; rcases hSp with h | h <;> first | exact Or.inl (by omega) | exact Or.inr (by omega))
      hOp hOM
      (by rcases hOS with h | h <;> first | exact Or.inl (by omega) | exact Or.inr (by omega))
      (by rcases hRM with h | h <;> omega)
      (by rcases hRS with h | h <;> omega)
      (by rcases hRO with h | h <;> omega)
      (by rcases hRp with h | h <;> omega)
      hσ1_hz hσ1_rf (by rw [hσ1_M]; exact hMw) hσ1_ω
    constructor
    · intro i hiO hiR
      rw [hih.1 i hiO (by omega)]
      exact hb.1 i hiO (by omega)
    · rw [hih.2, hσ1_M, hb.2]
      simp only [extractSweep]
      rw [extractSweepDiv_append, extractSweepDiv_map]

theorem extractDivisorG_valid (MsBase qOff outD rfBase n p : Nat)
    (hMp : Out MsBase (n + 5) p (extractWorkSize n))
    (hQp : Out qOff (roundOracleWires n) p (extractWorkSize n))
    (hOp : Out outD (n + 5) p (extractWorkSize n))
    (hRO : rfBase + totalCopies n ≤ outD ∨ outD + (n + 5) ≤ rfBase)
    (hRp : rfBase + totalCopies n ≤ p ∨ p + extractWorkSize n ≤ rfBase) :
    Valid (extractDivisorG MsBase qOff outD rfBase n p) :=
  extractSweepG_valid MsBase qOff outD rfBase n p (candWidthsHalf n)
    (fun _ hw => candWidthsHalf_le hw) hMp hQp hOp hRO hRp

theorem extractDivisorG_touch (MsBase qOff outD rfBase n p : Nat) :
    Touch (fun i =>
      (MsBase ≤ i ∧ i < MsBase + (n + 5)) ∨
      (qOff ≤ i ∧ i < qOff + roundOracleWires n) ∨
      (outD ≤ i ∧ i < outD + (n + 5)) ∨
      (rfBase ≤ i ∧ i < rfBase + totalCopies n) ∨
      (p ≤ i ∧ i < p + extractWorkSize n))
      (extractDivisorG MsBase qOff outD rfBase n p) :=
  extractSweepG_touch MsBase qOff outD rfBase n p (candWidthsHalf n)
    (fun _ hw => candWidthsHalf_le hw)

theorem extractDivisorG_writes (MsBase qOff outD rfBase n p : Nat) :
    WritesIn (fun i =>
      (MsBase ≤ i ∧ i < MsBase + (n + 5)) ∨
      (outD ≤ i ∧ i < outD + (n + 5)) ∨
      (rfBase ≤ i ∧ i < rfBase + totalCopies n) ∨
      (p ≤ i ∧ i < p + extractWorkSize n))
      (extractDivisorG MsBase qOff outD rfBase n p) :=
  extractSweepG_writes MsBase qOff outD rfBase n p (candWidthsHalf n)
    (fun _ hw => candWidthsHalf_le hw)

theorem extractDivisorG_spec (MsBase qOff outD rfBase n p : Nat) (σ : Asg)
    (ω : Bits (roundOracleWires n))
    (hMp : Out MsBase (n + 5) p (extractWorkSize n))
    (hQp : Out qOff (roundOracleWires n) p (extractWorkSize n))
    (hOp : Out outD (n + 5) p (extractWorkSize n))
    (hOM : outD + (n + 5) ≤ MsBase ∨ MsBase + (n + 5) ≤ outD)
    (hOQ : outD + (n + 5) ≤ qOff ∨ qOff + roundOracleWires n ≤ outD)
    (hRM : rfBase + totalCopies n ≤ MsBase ∨ MsBase + (n + 5) ≤ rfBase)
    (hRQ : rfBase + totalCopies n ≤ qOff ∨ qOff + roundOracleWires n ≤ rfBase)
    (hRO : rfBase + totalCopies n ≤ outD ∨ outD + (n + 5) ≤ rfBase)
    (hRp : rfBase + totalCopies n ≤ p ∨ p + extractWorkSize n ≤ rfBase)
    (hz : ∀ i, p ≤ i → i < p + extractWorkSize n → σ i = false)
    (hrf : ∀ j, j < totalCopies n → σ (rfBase + j) = false)
    (hout0 : val σ outD (n + 5) = 0)
    (hMw : val σ MsBase (n + 5) ≤ 2 ^ (n + 4))
    (hω : ∀ i : Fin (roundOracleWires n), σ (qOff + i.val) = ω.get i) :
    (∀ i, ¬ (outD ≤ i ∧ i < outD + (n + 5)) → ¬ (rfBase ≤ i ∧ i < rfBase + totalCopies n) →
      run (extractDivisorG MsBase qOff outD rfBase n p) σ i = σ i) ∧
    val (run (extractDivisorG MsBase qOff outD rfBase n p) σ) outD (n + 5) =
      extractDivisor (val σ MsBase (n + 5)) n ω := by
  have h := extractSweepG_spec MsBase qOff outD rfBase n p (candWidthsHalf n) σ ω
    (fun _ hw => candWidthsHalf_le hw) hMp hQp hOp hOM hOQ hRM hRQ hRO hRp hz hrf hMw hω
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  rw [hout0] at h2
  exact h2


/-! ### Part 3c: `bfsStepDivG` and `finalCheckG` -/

/-- Pure BFS step transition driven by a pre-extracted divisor `d`. -/
def bfsStepDiv (w step d : Nat) (st : RecSplitState) : RecSplitState :=
  let M := st.nodes step
  if d ≠ 0 ∧ st.splits < w - 1 then
    let q := M / d
    let s := st.splits
    ⟨fun i =>
      if i = 2 * s + 1 then d
      else if i = 2 * s + 2 then q
      else st.nodes i,
     s + 1⟩
  else
    st

theorem bfsStepDiv_eq_recSplitStep (n step : Nat) (hn : 6 ≤ n) (st : RecSplitState)
    (ω : Bits (roundOracleWires n)) :
    bfsStepDiv (n + 4) step (extractDivisor (st.nodes step) n ω) st =
      recSplitStep (n + 4) (2 * n + 11) step (pickWitness (st.nodes step) n ω) st := by
  unfold bfsStepDiv recSplitStep
  rw [extractDivisor_eq_findSplitDivisor_pickWitness hn ω]

/-- Clean-ancilla reversible BFS step given pre-extracted divisor in `dReg`.
    Restores `qReg`, `zBit`, `fireBit`, and `sub` to `false`. -/
def bfsStepDivG (nodesBase dReg qReg zBit fireBit doSplit ohCur ohNext sub w step : Nat) : List AG :=
  let nodeM := nodesBase + step * (w + 1)
  divQuotCleanG nodeM dReg qReg w sub ++
  isZeroG dReg zBit (w + 1) sub ++
  [AG.x zBit, AG.x (ohCur + (w - 1)), AG.ccx zBit (ohCur + (w - 1)) doSplit,
   AG.x (ohCur + (w - 1)), AG.x zBit] ++
  isZeroG dReg zBit (w + 1) sub ++
  rsWriteChildrenG nodesBase dReg qReg doSplit ohCur fireBit w (w - 1) ++
  rsOhUpdateG doSplit ohCur ohNext w ++
  divQuotCleanG nodeM dReg qReg w sub

theorem bfsStepDivG_valid (nodesBase dReg qReg zBit fireBit doSplit ohCur ohNext sub w step : Nat)
    (hw : 2 ≤ w) (hstep : step < 2 * w - 2)
    (hNodesOh : nodesBase + (2 * w - 1) * (w + 1) ≤ ohCur)
    (hOhNext : ohCur + w ≤ ohNext)
    (hNextDo : ohNext + w ≤ doSplit)
    (hDoD : doSplit + 1 ≤ dReg)
    (hDQ : dReg + (w + 1) ≤ qReg)
    (hQZ : qReg + (w + 1) ≤ zBit)
    (hZF : zBit + 1 ≤ fireBit)
    (hFSub : fireBit + 1 ≤ sub) :
    Valid (bfsStepDivG nodesBase dReg qReg zBit fireBit doSplit ohCur ohNext sub w step) := by
  have h2m : 2 * (w - 1) + 1 = 2 * w - 1 := by omega
  have hstep_le : step * (w + 1) + (w + 1) ≤ (2 * w - 1) * (w + 1) := by
    have : (step + 1) * (w + 1) ≤ (2 * w - 1) * (w + 1) := Nat.mul_le_mul_right _ (by omega)
    simpa [Nat.add_mul, Nat.one_mul] using this
  unfold bfsStepDivG
  have hv_dq : Valid (divQuotCleanG (nodesBase + step * (w + 1)) dReg qReg w sub) :=
    divQuotCleanG_valid _ _ _ _ _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
  have hv_iz : Valid (isZeroG dReg zBit (w + 1) sub) :=
    isZeroG_valid_local dReg zBit (w + 1) sub (Or.inl (by omega)) (Or.inl (by omega))
  have hv_mid : Valid [AG.x zBit, AG.x (ohCur + (w - 1)), AG.ccx zBit (ohCur + (w - 1)) doSplit,
      AG.x (ohCur + (w - 1)), AG.x zBit] := by
    intro g hg; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp only [AG.ok] <;> omega
  have hv_wc : Valid (rsWriteChildrenG nodesBase dReg qReg doSplit ohCur fireBit w (w - 1)) :=
    rsWriteChildrenG_valid nodesBase dReg qReg doSplit ohCur fireBit w (w - 1)
      (by rw [h2m]; omega) (by rw [h2m]; omega) (by rw [h2m]; omega)
      (by omega) (fun s hs => by omega) (fun s hs => by omega)
  have hv_oh : Valid (rsOhUpdateG doSplit ohCur ohNext w) :=
    rsOhUpdateG_valid doSplit ohCur ohNext w (by omega) hOhNext hNextDo
  exact valid_append (valid_append (valid_append (valid_append (valid_append (valid_append
    hv_dq hv_iz) hv_mid) hv_iz) hv_wc) hv_oh) hv_dq

theorem bfsStepDivG_touch (nodesBase dReg qReg zBit fireBit doSplit ohCur ohNext sub w step : Nat)
    (hw : 2 ≤ w) (hstep : step < 2 * w - 2) :
    Touch (fun i =>
      (nodesBase ≤ i ∧ i < nodesBase + (2 * w - 1) * (w + 1)) ∨
      (dReg ≤ i ∧ i < dReg + (w + 1)) ∨
      (qReg ≤ i ∧ i < qReg + (w + 1)) ∨
      i = zBit ∨ i = fireBit ∨ i = doSplit ∨
      (ohCur ≤ i ∧ i < ohCur + w) ∨
      (ohNext ≤ i ∧ i < ohNext + w) ∨
      (sub ≤ i ∧ i < sub + max (divQuotSize w) (w + 1)))
      (bfsStepDivG nodesBase dReg qReg zBit fireBit doSplit ohCur ohNext sub w step) := by
  have h2m : 2 * (w - 1) + 1 = 2 * w - 1 := by omega
  have hstep_le : step * (w + 1) + (w + 1) ≤ (2 * w - 1) * (w + 1) := by
    have : (step + 1) * (w + 1) ≤ (2 * w - 1) * (w + 1) := Nat.mul_le_mul_right _ (by omega)
    simpa [Nat.add_mul, Nat.one_mul] using this
  have hle_dq : divQuotSize w ≤ max (divQuotSize w) (w + 1) := Nat.le_max_left _ _
  have hle_iz : w + 1 ≤ max (divQuotSize w) (w + 1) := Nat.le_max_right _ _
  unfold bfsStepDivG
  let P : Nat → Prop := fun i =>
      (nodesBase ≤ i ∧ i < nodesBase + (2 * w - 1) * (w + 1)) ∨
      (dReg ≤ i ∧ i < dReg + (w + 1)) ∨
      (qReg ≤ i ∧ i < qReg + (w + 1)) ∨
      i = zBit ∨ i = fireBit ∨ i = doSplit ∨
      (ohCur ≤ i ∧ i < ohCur + w) ∨
      (ohNext ≤ i ∧ i < ohNext + w) ∨
      (sub ≤ i ∧ i < sub + max (divQuotSize w) (w + 1))
  change Touch P _
  have hP_z : P zBit := Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  have hP_oh : P (ohCur + (w - 1)) := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))))
  have hP_ds : P doSplit := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have ht_dq : Touch P (divQuotCleanG (nodesBase + step * (w + 1)) dReg qReg w sub) :=
    touch_mono (fun i hi => by
      rcases hi with h | h | h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h.1, by omega⟩)))))))
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h)))
      (divQuotCleanG_touch (nodesBase + step * (w + 1)) dReg qReg w sub)
  have ht_iz : Touch P (isZeroG dReg zBit (w + 1) sub) :=
    touch_mono (fun i hi => by
      rcases hi with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h.1, by omega⟩))))))))
      (isZeroG_touch_local dReg zBit (w + 1) sub)
  have ht_mid : Touch P
      [AG.x zBit, AG.x (ohCur + (w - 1)), AG.ccx zBit (ohCur + (w - 1)) doSplit,
       AG.x (ohCur + (w - 1)), AG.x zBit] := by
    intro g hg; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · exact hP_z
    · exact hP_oh
    · exact ⟨hP_z, hP_oh, hP_ds⟩
    · exact hP_oh
    · exact hP_z
  have ht_wc : Touch P (rsWriteChildrenG nodesBase dReg qReg doSplit ohCur fireBit w (w - 1)) :=
    touch_mono (fun i hi => by
      rcases hi with h | h | h | h | h | h
      · exact Or.inl ⟨by omega, by rw [h2m] at h; omega⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, by omega⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      (rsWriteChildrenG_touch nodesBase dReg qReg doSplit ohCur fireBit w (w - 1))
  have ht_oh : Touch P (rsOhUpdateG doSplit ohCur ohNext w) :=
    touch_mono (fun i hi => by
      rcases hi with h | h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
      (rsOhUpdateG_touch doSplit ohCur ohNext w (by omega))
  exact touch_append (touch_append (touch_append (touch_append (touch_append (touch_append
    ht_dq ht_iz) ht_mid) ht_iz) ht_wc) ht_oh) ht_dq

theorem length_bfsStepDivG_poly (nodesBase dReg qReg zBit fireBit doSplit ohCur ohNext sub w step : Nat) :
    (bfsStepDivG nodesBase dReg qReg zBit fireBit doSplit ohCur ohNext sub w step).length ≤
      500 * (w + 1) ^ 2 := by
  unfold bfsStepDivG
  simp only [List.length_append, List.length_cons, List.length_nil]
  have h1 := length_divQuotCleanG_poly (nodesBase + step * (w + 1)) dReg qReg w sub
  have h2 := length_isZeroG dReg zBit (w + 1) sub
  have h3 : ∀ m, (rsWriteChildrenG nodesBase dReg qReg doSplit ohCur fireBit w m).length =
      m * (2 * (w + 1) + 2) := by
    intro m; induction m with
    | zero => simp [rsWriteChildrenG]
    | succ m ih =>
      unfold rsWriteChildrenG
      simp only [List.length_append, List.length_cons, List.length_nil, length_ccopyG, ih, Nat.succ_mul]
      omega
  have h4 : (rsOhUpdateG doSplit ohCur ohNext w).length ≤ 2 * w + 3 := by
    unfold rsOhUpdateG
    have hstay : ∀ m, (rsOhStayG doSplit ohCur ohNext m).length = m := by
      intro m; induction m with
      | zero => rfl
      | succ m ih => simp [rsOhStayG, ih]
    have hinc : ∀ m, (rsOhIncG doSplit ohCur ohNext m).length = m := by
      intro m; induction m with
      | zero => rfl
      | succ m ih => simp [rsOhIncG, ih]
    simp only [List.length_append, List.length_cons, List.length_nil, hstay, hinc]
    omega
  rw [h3]
  have hwc : (w - 1) * (2 * (w + 1) + 2) ≤ 4 * (w + 1) ^ 2 := by
    have : 2 * (w + 1) + 2 ≤ 4 * (w + 1) := by omega
    calc (w - 1) * (2 * (w + 1) + 2) ≤ (w + 1) * (4 * (w + 1)) := Nat.mul_le_mul (by omega) this
      _ = 4 * (w + 1) ^ 2 := by rw [Nat.pow_two]; ac_rfl
  have hlin : w + 1 ≤ (w + 1) ^ 2 := by
    calc w + 1 = (w + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ (w + 1) * (w + 1) := Nat.mul_le_mul_left _ (Nat.succ_pos w)
      _ = (w + 1) ^ 2 := (Nat.pow_two _).symm
  omega

theorem bfsStepDivG_spec (nodesBase dReg qReg zBit fireBit doSplit ohCur ohNext sub w step : Nat)
    (hw : 2 ≤ w) (hstep : step < 2 * w - 2)
    (hNodesOh : nodesBase + (2 * w - 1) * (w + 1) ≤ ohCur)
    (hOhNext : ohCur + w ≤ ohNext)
    (hNextDo : ohNext + w ≤ doSplit)
    (hDoD : doSplit + 1 ≤ dReg)
    (hDQ : dReg + (w + 1) ≤ qReg)
    (hQZ : qReg + (w + 1) ≤ zBit)
    (hZF : zBit + 1 ≤ fireBit)
    (hFSub : fireBit + 1 ≤ sub)
    (σ : Asg) (st : RecSplitState)
    (hnodes : ∀ i, i < 2 * w - 1 → val σ (nodesBase + i * (w + 1)) (w + 1) = st.nodes i)
    (hzero_children : ∀ i, 2 * st.splits + 1 ≤ i → i < 2 * w - 1 →
      ∀ j, j < w + 1 → σ (nodesBase + i * (w + 1) + j) = false)
    (hsplits_le : st.splits ≤ w - 1)
    (hohCur : ∀ s, s < w → σ (ohCur + s) = decide (s = st.splits))
    (hohNext0 : ∀ s, s < w → σ (ohNext + s) = false)
    (hdo0 : σ doSplit = false)
    (hq0 : ∀ j, j < w + 1 → σ (qReg + j) = false)
    (hz0 : σ zBit = false)
    (hf0 : σ fireBit = false)
    (hsub0 : ∀ j, j < max (divQuotSize w) (w + 1) → σ (sub + j) = false)
    (hdw : val σ dReg (w + 1) ≤ 2 ^ w)
    (hMw : st.nodes step ≤ 2 ^ w)
    (hd_lt : val σ dReg (w + 1) ≠ 0 → step < 2 * st.splits + 1) :
    let d := val σ dReg (w + 1)
    let st' := bfsStepDiv w step d st
    let σ' := run (bfsStepDivG nodesBase dReg qReg zBit fireBit doSplit ohCur ohNext sub w step) σ
    (∀ i, ¬ (nodesBase + (w + 1) ≤ i ∧ i < nodesBase + (2 * w - 1) * (w + 1)) →
          ¬ (ohNext ≤ i ∧ i < ohNext + w) → i ≠ doSplit → σ' i = σ i) ∧
    (∀ i, i < 2 * w - 1 → val σ' (nodesBase + i * (w + 1)) (w + 1) = st'.nodes i) ∧
    (∀ i, 2 * st'.splits + 1 ≤ i → i < 2 * w - 1 →
      ∀ j, j < w + 1 → σ' (nodesBase + i * (w + 1) + j) = false) ∧
    (st'.splits ≤ w - 1) ∧
    (∀ s, s < w → σ' (ohNext + s) = decide (s = st'.splits)) := by
  intro d st' σ'
  have h2m : 2 * (w - 1) + 1 = 2 * w - 1 := by omega
  have hstep_lt : step < 2 * w - 1 := by omega
  have hstep_le : step * (w + 1) + (w + 1) ≤ (2 * w - 1) * (w + 1) := by
    have : (step + 1) * (w + 1) ≤ (2 * w - 1) * (w + 1) := Nat.mul_le_mul_right _ (by omega)
    simpa [Nat.add_mul, Nat.one_mul] using this
  have hle_dq : divQuotSize w ≤ max (divQuotSize w) (w + 1) := Nat.le_max_left _ _
  have hle_iz : w + 1 ≤ max (divQuotSize w) (w + 1) := Nat.le_max_right _ _
  set nodeM := nodesBase + step * (w + 1)
  set M := st.nodes step
  set q := if d = 0 then 0 else M / d
  set doFlag : Bool := decide (d ≠ 0 ∧ st.splits < w - 1)
  have hM_val : val σ nodeM (w + 1) = M := hnodes step hstep_lt
  set σ1 := run (divQuotCleanG nodeM dReg qReg w sub) σ
  have hσ1 : ∀ i, σ1 i = if qReg ≤ i ∧ i < qReg + (w + 1) then σ i ^^ natBit q (i - qReg) else σ i := by
    intro i
    have h := divQuotCleanG_spec nodeM dReg qReg w sub σ
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inr (by omega)) (Or.inr (by omega))
      (fun j hj1 hj2 => by simpa [Nat.add_sub_cancel' hj1] using hsub0 (j - sub) (by omega))
      hdw
    rw [hM_val] at h
    exact congrFun h i
  have hσ1_out : ∀ i, ¬ (qReg ≤ i ∧ i < qReg + (w + 1)) → σ1 i = σ i := by
    intro i hi; rw [hσ1 i, ite_eq_right hi]
  have hσ1_q : ∀ j, j < w + 1 → σ1 (qReg + j) = natBit q j := by
    intro j hj; rw [hσ1 (qReg + j)]
    have hmem : qReg ≤ qReg + j ∧ qReg + j < qReg + (w + 1) := ⟨by omega, by omega⟩
    rw [ite_eq_left hmem, Nat.add_sub_cancel_left, hq0 j hj, Bool.false_xor]
  set g_iz := isZeroG dReg zBit (w + 1) sub
  set g_mid := [AG.x zBit, AG.x (ohCur + (w - 1)), AG.ccx zBit (ohCur + (w - 1)) doSplit,
                AG.x (ohCur + (w - 1)), AG.x zBit]
  set σ2 := run g_iz σ1
  have hσ1_d : val σ1 dReg (w + 1) = d := by
    apply val_congr; intro i hi1 hi2; exact hσ1_out i (by omega)
  have hσ2 : ∀ i, σ2 i = if i = zBit then σ1 zBit ^^ decide (d = 0) else σ1 i := by
    intro i
    have h := isZeroG_spec dReg zBit (w + 1) sub (Or.inl (by omega)) (Or.inr (by omega))
      (Or.inl (by omega)) σ1 (fun j hj1 hj2 => by
        rw [hσ1_out j (by omega)]; simpa [Nat.add_sub_cancel' hj1] using hsub0 (j - sub) (by omega))
    rw [hσ1_d] at h
    exact congrFun h i
  set σ3 := run g_mid σ2
  have hσ3 : ∀ i, σ3 i = if i = doSplit then doFlag else σ2 i := by
    intro i; unfold σ3 g_mid; simp only [run, List.foldl, AG.step]
    have h1 : zBit ≠ ohCur + (w - 1) := by omega
    have h2 : doSplit ≠ zBit := by omega
    have h3 : doSplit ≠ ohCur + (w - 1) := by omega
    by_cases hid : i = doSplit
    · rw [hid]
      have hdo1 : σ1 doSplit = false := by rw [hσ1_out doSplit (by omega)]; exact hdo0
      have hz1 : σ1 zBit = false := by rw [hσ1_out zBit (by omega)]; exact hz0
      have hoh1 : σ1 (ohCur + (w - 1)) = decide (w - 1 = st.splits) := by
        rw [hσ1_out _ (by omega)]; exact hohCur (w - 1) (by omega)
      simp only [h2, h3, h1, ↓reduceIte]
      rw [hσ2 doSplit, ite_eq_right h2, hσ2 zBit, ite_eq_left rfl,
          hσ2 (ohCur + (w - 1)), ite_eq_right h1.symm, hdo1, hz1, hoh1]
      by_cases hd0 : d = 0 <;> by_cases hsp : st.splits < w - 1
      · simp [doFlag, hd0, hsp]
      · simp [doFlag, hd0, hsp]
      · have hne : w - 1 ≠ st.splits := by omega
        simp [doFlag, hd0, hsp, hne]
      · have heq : w - 1 = st.splits := by omega
        have hne_z : ohCur + st.splits ≠ zBit := by omega
        simp [doFlag, hd0, heq, hne_z]
    · by_cases hiz : i = zBit
      · rw [hiz]; simp [h2.symm, h1]
      · by_cases hio : i = ohCur + (w - 1)
        · rw [hio]; simp [h3.symm, h1.symm]
        · simp [hid, hiz, hio]
  set σ4 := run g_iz σ3
  have hσ3_d : val σ3 dReg (w + 1) = d := by
    rw [← hσ1_d]; apply val_congr; intro i hi1 hi2
    rw [hσ3 i, ite_eq_right (by omega), hσ2 i, ite_eq_right (by omega)]
  have hσ4 : ∀ i, σ4 i = if i = doSplit then doFlag else σ1 i := by
    intro i
    have h := isZeroG_spec dReg zBit (w + 1) sub (Or.inl (by omega)) (Or.inr (by omega))
      (Or.inl (by omega)) σ3 (fun j hj1 hj2 => by
        rw [hσ3 j, ite_eq_right (by omega), hσ2 j, ite_eq_right (by omega), hσ1_out j (by omega)]
        simpa [Nat.add_sub_cancel' hj1] using hsub0 (j - sub) (by omega))
    rw [hσ3_d] at h
    unfold σ4 g_iz
    rw [congrFun h i]
    by_cases hiz : i = zBit
    · rw [hiz]
      have hne : zBit ≠ doSplit := by omega
      simp [hne, hσ3, hσ2]
    · rw [ite_eq_right hiz, hσ3 i]
      by_cases hid : i = doSplit
      · rw [hid]; simp
      · rw [ite_eq_right hid, ite_eq_right hid, hσ2 i, ite_eq_right hiz]
  set σ5 := run (rsWriteChildrenG nodesBase dReg qReg doSplit ohCur fireBit w (w - 1)) σ4
  have hσ5 : ∀ i, σ5 i =
      if doFlag ∧ st.splits < w - 1 ∧
         nodesBase + (2 * st.splits + 1) * (w + 1) ≤ i ∧ i < nodesBase + (2 * st.splits + 2) * (w + 1) then
        σ4 i ^^ σ4 (dReg + (i - (nodesBase + (2 * st.splits + 1) * (w + 1))))
      else if doFlag ∧ st.splits < w - 1 ∧
         nodesBase + (2 * st.splits + 2) * (w + 1) ≤ i ∧ i < nodesBase + (2 * st.splits + 3) * (w + 1) then
        σ4 i ^^ σ4 (qReg + (i - (nodesBase + (2 * st.splits + 2) * (w + 1))))
      else σ4 i := by
    intro i
    have h := rsWriteChildrenG_spec (curS := st.splits) nodesBase dReg qReg doSplit ohCur fireBit w
      (w - 1) σ4 (by rw [h2m]; omega) (by rw [h2m]; omega) (by rw [h2m]; omega)
      (by rw [h2m]; omega) (by rw [h2m]; omega) (Or.inr (by omega)) (Or.inr (by omega))
      (by omega) (fun s hs => by omega)
      (by rw [hσ4 fireBit, ite_eq_right (by omega), hσ1_out fireBit (by omega)]; exact hf0)
      (fun s hs => by rw [hσ4 (ohCur + s), ite_eq_right (by omega), hσ1_out _ (by omega)]; exact hohCur s (by omega))
    have hdo4 : σ4 doSplit = doFlag := by rw [hσ4 doSplit]; simp
    rw [hdo4] at h
    exact congrFun h i
  have hσ5_outside_nodes : ∀ i, ¬ (nodesBase + (w + 1) ≤ i ∧ i < nodesBase + (2 * w - 1) * (w + 1)) →
      σ5 i = σ4 i := by
    intro i hi; rw [hσ5 i]
    have h1 : ¬ (doFlag ∧ st.splits < w - 1 ∧
        nodesBase + (2 * st.splits + 1) * (w + 1) ≤ i ∧ i < nodesBase + (2 * st.splits + 2) * (w + 1)) := by
      intro ⟨_, hsp, hlo, hhi⟩
      have ha : 1 * (w + 1) ≤ (2 * st.splits + 1) * (w + 1) := Nat.mul_le_mul_right _ (by omega)
      have hb : (2 * st.splits + 2) * (w + 1) ≤ (2 * w - 1) * (w + 1) := Nat.mul_le_mul_right _ (by omega)
      exact hi ⟨by omega, by omega⟩
    have h2 : ¬ (doFlag ∧ st.splits < w - 1 ∧
        nodesBase + (2 * st.splits + 2) * (w + 1) ≤ i ∧ i < nodesBase + (2 * st.splits + 3) * (w + 1)) := by
      intro ⟨_, hsp, hlo, hhi⟩
      have ha : 1 * (w + 1) ≤ (2 * st.splits + 2) * (w + 1) := Nat.mul_le_mul_right _ (by omega)
      have hb : (2 * st.splits + 3) * (w + 1) ≤ (2 * w - 1) * (w + 1) := Nat.mul_le_mul_right _ (by omega)
      exact hi ⟨by omega, by omega⟩
    rw [ite_eq_right h1, ite_eq_right h2]
  set σ6 := run (rsOhUpdateG doSplit ohCur ohNext w) σ5
  have hσ6 : ∀ i, σ6 i =
      if ohNext ≤ i ∧ i < ohNext + w then
        decide (i - ohNext = if doFlag then st.splits + 1 else st.splits)
      else σ5 i := by
    intro i
    have h := rsOhUpdateG_spec doSplit ohCur ohNext w st.splits (by omega) hOhNext hNextDo σ5
      (fun s hs => by rw [hσ5_outside_nodes _ (by omega), hσ4, ite_eq_right (by omega), hσ1_out _ (by omega)]; exact hohNext0 s hs)
      (fun s hs => by rw [hσ5_outside_nodes _ (by omega), hσ4, ite_eq_right (by omega), hσ1_out _ (by omega)]; exact hohCur s hs)
    have hdo5 : σ5 doSplit = doFlag := by rw [hσ5_outside_nodes _ (by omega), hσ4 doSplit]; simp
    rw [hdo5] at h
    exact congrFun h i
  have hσ6_M : val σ6 nodeM (w + 1) = M := by
    rw [← hM_val]; apply val_congr; intro i hi1 hi2
    rw [hσ6 i, ite_eq_right (by omega), hσ5 i]
    by_cases hdo : doFlag = true
    · have hdne : d ≠ 0 := (decide_eq_true_eq.mp hdo).1
      have hslt : step < 2 * st.splits + 1 := hd_lt hdne
      have hlt1 : step * (w + 1) + (w + 1) ≤ (2 * st.splits + 1) * (w + 1) := by
        have : (step + 1) * (w + 1) ≤ (2 * st.splits + 1) * (w + 1) := Nat.mul_le_mul_right _ (by omega)
        simpa [Nat.add_mul, Nat.one_mul] using this
      have hlt2 : (2 * st.splits + 1) * (w + 1) ≤ (2 * st.splits + 2) * (w + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      have hn1 : ¬ (doFlag ∧ st.splits < w - 1 ∧
          nodesBase + (2 * st.splits + 1) * (w + 1) ≤ i ∧ i < nodesBase + (2 * st.splits + 2) * (w + 1)) := by
        intro ⟨_, _, hlo, _⟩; unfold nodeM at hi1 hi2; omega
      have hn2 : ¬ (doFlag ∧ st.splits < w - 1 ∧
          nodesBase + (2 * st.splits + 2) * (w + 1) ≤ i ∧ i < nodesBase + (2 * st.splits + 3) * (w + 1)) := by
        intro ⟨_, _, hlo, _⟩; unfold nodeM at hi1 hi2; omega
      rw [ite_eq_right hn1, ite_eq_right hn2, hσ4 i, ite_eq_right (by omega), hσ1_out i (by omega)]
    · have hn1 : ¬ (doFlag = true ∧ st.splits < w - 1 ∧
          nodesBase + (2 * st.splits + 1) * (w + 1) ≤ i ∧ i < nodesBase + (2 * st.splits + 2) * (w + 1)) :=
        fun h => hdo h.1
      have hn2 : ¬ (doFlag = true ∧ st.splits < w - 1 ∧
          nodesBase + (2 * st.splits + 2) * (w + 1) ≤ i ∧ i < nodesBase + (2 * st.splits + 3) * (w + 1)) :=
        fun h => hdo h.1
      rw [ite_eq_right hn1, ite_eq_right hn2, hσ4 i, ite_eq_right (by omega), hσ1_out i (by omega)]
  have hσ6_d : val σ6 dReg (w + 1) = d := by
    apply val_congr; intro i hi1 hi2
    rw [hσ6 i, ite_eq_right (by omega), hσ5_outside_nodes i (by omega), hσ4 i, ite_eq_right (by omega), hσ1_out i (by omega)]
  have hσ'_eq : ∀ i, σ' i = if qReg ≤ i ∧ i < qReg + (w + 1) then σ i else σ6 i := by
    intro i
    have hstep_run : σ' = run (divQuotCleanG nodeM dReg qReg w sub) σ6 := by
      unfold σ' bfsStepDivG
      simp only [run_append]; rfl
    rw [hstep_run]
    have h := divQuotCleanG_spec nodeM dReg qReg w sub σ6
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inr (by omega)) (Or.inr (by omega))
      (fun j hj1 hj2 => by
        rw [hσ6 j, ite_eq_right (by omega), hσ5_outside_nodes j (by omega), hσ4 j, ite_eq_right (by omega), hσ1_out j (by omega)]
        simpa [Nat.add_sub_cancel' hj1] using hsub0 (j - sub) (by omega))
      (by rw [hσ6_d]; exact hdw)
    rw [hσ6_M, hσ6_d] at h
    rw [congrFun h i]
    by_cases hiq : qReg ≤ i ∧ i < qReg + (w + 1)
    · rw [ite_eq_left hiq, ite_eq_left hiq]
      rw [hσ6 i, ite_eq_right (by omega), hσ5_outside_nodes i (by omega), hσ4 i, ite_eq_right (by omega), hσ1 i, ite_eq_left hiq]
      cases σ i <;> cases natBit q (i - qReg) <;> rfl
    · rw [ite_eq_right hiq, ite_eq_right hiq]
  have hq_le : q ≤ 2 ^ w := by
    unfold q; split
    · exact Nat.zero_le _
    · exact Nat.le_trans (Nat.div_le_self M d) hMw
  have hval_natBit : ∀ (v : Nat) (b : Nat) (τ : Asg),
      v ≤ 2 ^ w → (∀ j, j < w + 1 → τ (b + j) = natBit v j) → val τ b (w + 1) = v := by
    intro v b τ hv hbits
    have hlt : v < 2 ^ (w + 1) := by
      have : 2 ^ w < 2 ^ (w + 1) := by rw [Nat.pow_succ]; have := Nat.two_pow_pos w; omega
      omega
    have hgen : ∀ (k : Nat) (x b' : Nat), x < 2 ^ k →
        (∀ j, j < k → τ (b' + j) = natBit x j) → val τ b' k = x := by
      intro k; induction k with
      | zero => intro x _ hx _; simp [val]; omega
      | succ k ih =>
        intro x b' hx hb
        simp only [val]
        have h0 : τ b' = natBit x 0 := by simpa using hb 0 (Nat.zero_lt_succ k)
        have hhi := ih (x / 2) (b' + 1) (by rw [Nat.pow_succ] at hx; omega) (fun j hj => by
          have := hb (j + 1) (Nat.succ_lt_succ hj)
          have hdiv : natBit x (j + 1) = natBit (x / 2) j := by
            unfold natBit
            rw [Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, ← Nat.div_div_eq_div_mul]
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, hdiv] using this)
        rw [h0, hhi]
        unfold natBit; simp only [Nat.pow_zero, Nat.div_one]
        cases hmod : x % 2 with
        | zero => simp; omega
        | succ m =>
          have : m = 0 := by omega
          subst this; simp; omega
    exact hgen (w + 1) v b hlt hbits
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i hiN hiO hiD
    rw [hσ'_eq i]
    by_cases hiq : qReg ≤ i ∧ i < qReg + (w + 1)
    · rw [ite_eq_left hiq]
    · rw [ite_eq_right hiq, hσ6 i, ite_eq_right hiO, hσ5_outside_nodes i hiN, hσ4 i, ite_eq_right hiD, hσ1_out i hiq]
  · intro i hi
    have hnode_eq : ∀ j, j < w + 1 → σ' (nodesBase + i * (w + 1) + j) = σ5 (nodesBase + i * (w + 1) + j) := by
      intro j hj
      have hhi : i * (w + 1) + j < (2 * w - 1) * (w + 1) := by
        have : (i + 1) * (w + 1) ≤ (2 * w - 1) * (w + 1) := Nat.mul_le_mul_right _ (by omega)
        simp only [Nat.add_mul, Nat.one_mul] at this; omega
      rw [hσ'_eq, ite_eq_right (by omega), hσ6, ite_eq_right (by omega)]
    have hval_eq : val σ' (nodesBase + i * (w + 1)) (w + 1) = val σ5 (nodesBase + i * (w + 1)) (w + 1) := by
      apply val_congr; intro u hu1 hu2
      have := hnode_eq (u - (nodesBase + i * (w + 1))) (by omega)
      rwa [Nat.add_sub_cancel' hu1] at this
    rw [hval_eq]
    unfold st' bfsStepDiv
    by_cases hcond : d ≠ 0 ∧ st.splits < w - 1
    · have hdoT : doFlag = true := decide_eq_true hcond
      rw [ite_eq_left hcond]
      by_cases hi1 : i = 2 * st.splits + 1
      · subst hi1; dsimp only; rw [ite_eq_left rfl]
        apply hval_natBit d _ σ5 hdw
        intro j hj
        rw [hσ5]
        have hm1 : doFlag ∧ st.splits < w - 1 ∧
            nodesBase + (2 * st.splits + 1) * (w + 1) ≤ nodesBase + (2 * st.splits + 1) * (w + 1) + j ∧
            nodesBase + (2 * st.splits + 1) * (w + 1) + j < nodesBase + (2 * st.splits + 2) * (w + 1) := by
          have : (2 * st.splits + 2) * (w + 1) = (2 * st.splits + 1) * (w + 1) + (w + 1) := by
            rw [show 2 * st.splits + 2 = (2 * st.splits + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
          exact ⟨hdoT, hcond.2, by omega, by omega⟩
        rw [ite_eq_left hm1, Nat.add_sub_cancel_left]
        have hhi_i : (2 * st.splits + 1) * (w + 1) + j < (2 * w - 1) * (w + 1) := by
          have h1 : (2 * st.splits + 2) * (w + 1) ≤ (2 * w - 1) * (w + 1) := Nat.mul_le_mul_right _ (by omega)
          have h2 : (2 * st.splits + 2) * (w + 1) = (2 * st.splits + 1) * (w + 1) + (w + 1) := by
            rw [show 2 * st.splits + 2 = (2 * st.splits + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
          omega
        rw [hσ4 _, ite_eq_right (by omega), hσ1_out _ (by omega),
            hzero_children (2 * st.splits + 1) (Nat.le_refl _) (by omega) j hj, Bool.false_xor]
        have hd_lt_q : dReg + j < qReg := by omega
        rw [hσ4 _, ite_eq_right (by omega), hσ1_out _ (by omega)]
        exact (val_bit_ff σ dReg (w + 1) j hj).symm
      · dsimp only; rw [ite_eq_right hi1]
        by_cases hi2 : i = 2 * st.splits + 2
        · subst hi2; rw [ite_eq_left rfl]
          have hq_eq : q = M / d := by unfold q; rw [ite_eq_right hcond.1]
          rw [← hq_eq]
          apply hval_natBit q _ σ5 hq_le
          intro j hj
          rw [hσ5]
          have hmul2 : (2 * st.splits + 3) * (w + 1) = (2 * st.splits + 2) * (w + 1) + (w + 1) := by
            rw [show 2 * st.splits + 3 = (2 * st.splits + 2) + 1 by omega, Nat.add_mul, Nat.one_mul]
          have hn1 : ¬ (doFlag ∧ st.splits < w - 1 ∧
              nodesBase + (2 * st.splits + 1) * (w + 1) ≤ nodesBase + (2 * st.splits + 2) * (w + 1) + j ∧
              nodesBase + (2 * st.splits + 2) * (w + 1) + j < nodesBase + (2 * st.splits + 2) * (w + 1)) := by omega
          have hm2 : doFlag ∧ st.splits < w - 1 ∧
              nodesBase + (2 * st.splits + 2) * (w + 1) ≤ nodesBase + (2 * st.splits + 2) * (w + 1) + j ∧
              nodesBase + (2 * st.splits + 2) * (w + 1) + j < nodesBase + (2 * st.splits + 3) * (w + 1) :=
            ⟨hdoT, hcond.2, by omega, by omega⟩
          rw [ite_eq_right hn1, ite_eq_left hm2, Nat.add_sub_cancel_left]
          have hhi_i : (2 * st.splits + 2) * (w + 1) + j < (2 * w - 1) * (w + 1) := by
            have : (2 * st.splits + 3) * (w + 1) ≤ (2 * w - 1) * (w + 1) := Nat.mul_le_mul_right _ (by omega)
            omega
          rw [hσ4 _, ite_eq_right (by omega), hσ1_out _ (by omega),
              hzero_children (2 * st.splits + 2) (by omega) (by omega) j hj, Bool.false_xor]
          rw [hσ4 _, ite_eq_right (by omega)]
          exact hσ1_q j hj
        · rw [ite_eq_right hi2]
          rw [← hnodes i hi]; apply val_congr; intro u hu1 hu2
          rw [hσ5]
          have hnot_range : ∀ k, i ≠ k → ¬ (nodesBase + k * (w + 1) ≤ u ∧ u < nodesBase + (k + 1) * (w + 1)) := by
            intro k hne ⟨hlo, hhi⟩
            have h1 : i * (w + 1) < (k + 1) * (w + 1) := by omega
            have h2 : k * (w + 1) < (i + 1) * (w + 1) := by
              have : (i + 1) * (w + 1) = i * (w + 1) + (w + 1) := by simp [Nat.add_mul]
              omega
            have := (Nat.mul_lt_mul_right (Nat.succ_pos w)).mp h1
            have := (Nat.mul_lt_mul_right (Nat.succ_pos w)).mp h2
            omega
          have hn1 : ¬ (doFlag ∧ st.splits < w - 1 ∧
              nodesBase + (2 * st.splits + 1) * (w + 1) ≤ u ∧ u < nodesBase + (2 * st.splits + 2) * (w + 1)) :=
            fun ⟨_, _, hlo, hhi⟩ => hnot_range (2 * st.splits + 1) hi1 ⟨hlo, hhi⟩
          have hn2 : ¬ (doFlag ∧ st.splits < w - 1 ∧
              nodesBase + (2 * st.splits + 2) * (w + 1) ≤ u ∧ u < nodesBase + (2 * st.splits + 3) * (w + 1)) :=
            fun ⟨_, _, hlo, hhi⟩ => hnot_range (2 * st.splits + 2) hi2 ⟨hlo, hhi⟩
          have hhi_u : u < nodesBase + (2 * w - 1) * (w + 1) := by
            have : (i + 1) * (w + 1) ≤ (2 * w - 1) * (w + 1) := Nat.mul_le_mul_right _ (by omega)
            simp only [Nat.add_mul, Nat.one_mul] at this; omega
          rw [ite_eq_right hn1, ite_eq_right hn2, hσ4 u, ite_eq_right (by omega), hσ1_out u (by omega)]
    · have hdoF : doFlag = false := decide_eq_false hcond
      rw [ite_eq_right hcond, ← hnodes i hi]; apply val_congr; intro u hu1 hu2
      have hhi_u : u < nodesBase + (2 * w - 1) * (w + 1) := by
        have : (i + 1) * (w + 1) ≤ (2 * w - 1) * (w + 1) := Nat.mul_le_mul_right _ (by omega)
        simp only [Nat.add_mul, Nat.one_mul] at this; omega
      rw [hσ5 u]
      have hn1 : ¬ (doFlag = true ∧ st.splits < w - 1 ∧
          nodesBase + (2 * st.splits + 1) * (w + 1) ≤ u ∧ u < nodesBase + (2 * st.splits + 2) * (w + 1)) := by
        intro h; rw [hdoF] at h; exact Bool.false_ne_true h.1
      have hn2 : ¬ (doFlag = true ∧ st.splits < w - 1 ∧
          nodesBase + (2 * st.splits + 2) * (w + 1) ≤ u ∧ u < nodesBase + (2 * st.splits + 3) * (w + 1)) := by
        intro h; rw [hdoF] at h; exact Bool.false_ne_true h.1
      rw [ite_eq_right hn1, ite_eq_right hn2, hσ4 u, ite_eq_right (by omega), hσ1_out u (by omega)]
  · intro i hi1 hi2 j hj
    have hhi : i * (w + 1) + j < (2 * w - 1) * (w + 1) := by
      have : (i + 1) * (w + 1) ≤ (2 * w - 1) * (w + 1) := Nat.mul_le_mul_right _ (by omega)
      simp only [Nat.add_mul, Nat.one_mul] at this; omega
    rw [hσ'_eq, ite_eq_right (by omega), hσ6, ite_eq_right (by omega), hσ5]
    unfold st' bfsStepDiv at hi1
    by_cases hcond : d ≠ 0 ∧ st.splits < w - 1
    · rw [ite_eq_left hcond] at hi1
      dsimp only at hi1
      have h1 : (2 * st.splits + 2) * (w + 1) ≤ i * (w + 1) := Nat.mul_le_mul_right _ (by omega)
      have h2 : (2 * st.splits + 3) * (w + 1) ≤ i * (w + 1) := Nat.mul_le_mul_right _ (by omega)
      have hn1 : ¬ (doFlag ∧ st.splits < w - 1 ∧
          nodesBase + (2 * st.splits + 1) * (w + 1) ≤ nodesBase + i * (w + 1) + j ∧
          nodesBase + i * (w + 1) + j < nodesBase + (2 * st.splits + 2) * (w + 1)) := by omega
      have hn2 : ¬ (doFlag ∧ st.splits < w - 1 ∧
          nodesBase + (2 * st.splits + 2) * (w + 1) ≤ nodesBase + i * (w + 1) + j ∧
          nodesBase + i * (w + 1) + j < nodesBase + (2 * st.splits + 3) * (w + 1)) := by omega
      rw [ite_eq_right hn1, ite_eq_right hn2, hσ4, ite_eq_right (by omega), hσ1_out _ (by omega)]
      exact hzero_children i (by omega) hi2 j hj
    · rw [ite_eq_right hcond] at hi1
      have hdoF : doFlag = false := decide_eq_false hcond
      have hn1 : ¬ (doFlag = true ∧ st.splits < w - 1 ∧
          nodesBase + (2 * st.splits + 1) * (w + 1) ≤ nodesBase + i * (w + 1) + j ∧
          nodesBase + i * (w + 1) + j < nodesBase + (2 * st.splits + 2) * (w + 1)) := by
        intro h; rw [hdoF] at h; exact Bool.false_ne_true h.1
      have hn2 : ¬ (doFlag = true ∧ st.splits < w - 1 ∧
          nodesBase + (2 * st.splits + 2) * (w + 1) ≤ nodesBase + i * (w + 1) + j ∧
          nodesBase + i * (w + 1) + j < nodesBase + (2 * st.splits + 3) * (w + 1)) := by
        intro h; rw [hdoF] at h; exact Bool.false_ne_true h.1
      rw [ite_eq_right hn1, ite_eq_right hn2, hσ4, ite_eq_right (by omega), hσ1_out _ (by omega)]
      exact hzero_children i hi1 hi2 j hj
  · unfold st' bfsStepDiv; split
    · dsimp only; omega
    · exact hsplits_le
  · intro s hs
    rw [hσ'_eq, ite_eq_right (by omega), hσ6]
    have hmem : ohNext ≤ ohNext + s ∧ ohNext + s < ohNext + w := ⟨by omega, by omega⟩
    rw [ite_eq_left hmem, Nat.add_sub_cancel_left]
    unfold st' bfsStepDiv
    by_cases hcond : d ≠ 0 ∧ st.splits < w - 1
    · have hdoT : doFlag = true := decide_eq_true hcond
      simp [hcond, hdoT]
    · have hdoF : doFlag = false := decide_eq_false hcond
      simp [hcond, hdoF]

/-! #### `finalCheckG`: final divisor-witness scan over all `2 * w - 1` BFS nodes -/

private theorem divCheckG_touch_ff (Nb Kb Gb out w p : Nat) :
    Touch (fun i =>
      (Nb ≤ i ∧ i < Nb + (w + 1)) ∨
      (Kb ≤ i ∧ i < Kb + (w + 1)) ∨
      (Gb ≤ i ∧ i < Gb + (w + 1)) ∨
      i = out ∨
      (p ≤ i ∧ i < p + divCheckSize w)) (divCheckG Nb Kb Gb out w p) := by
  unfold divCheckG
  have hf : Touch (fun i =>
      (Nb ≤ i ∧ i < Nb + (w + 1)) ∨
      (Kb ≤ i ∧ i < Kb + (w + 1)) ∨
      (Gb ≤ i ∧ i < Gb + (w + 1)) ∨
      i = out ∨
      (p ≤ i ∧ i < p + divCheckSize w)) (divCheckFwd Nb Kb Gb w p) :=
    touch_mono (fun i hi => by
      rcases hi with h | h | h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h)))
      (divCheckFwd_touch Nb Kb Gb w p)
  have hm : Touch (fun i =>
      (Nb ≤ i ∧ i < Nb + (w + 1)) ∨
      (Kb ≤ i ∧ i < Kb + (w + 1)) ∨
      (Gb ≤ i ∧ i < Gb + (w + 1)) ∨
      i = out ∨
      (p ≤ i ∧ i < p + divCheckSize w)) [.cx (p + dcOffAnd w + 3) out] := by
    intro g hg; simp only [List.mem_singleton] at hg; subst hg
    refine ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, ?_⟩))), Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
    unfold divCheckSize; omega
  exact touch_append (touch_append hf hm) (touch_reverse hf)

/-- Scan `nodesBase + i*(w+1)` for `i = 0 .. m - 1` with `divCheckG`, writing `accBase + i`. -/
def finalCheckLoopG (Nb Kb nodesBase accBase sub w : Nat) : Nat → List AG
  | 0 => []
  | i + 1 =>
    finalCheckLoopG Nb Kb nodesBase accBase sub w i ++
      divCheckG Nb Kb (nodesBase + i * (w + 1)) (accBase + i) w sub

/-- Final clean-ancilla acceptance gate: XORs `validFlag ∧ ∃ i < 2*w-1, isDivWitness N k (nodes i)`
    into `outWire`. -/
def finalCheckG (Nb Kb validFlag nodesBase accBase finalZero outWire sub w : Nat) : List AG :=
  finalCheckLoopG Nb Kb nodesBase accBase sub w (2 * w - 1) ++
  isZeroG accBase finalZero (2 * w - 1) sub ++
  [AG.x finalZero, AG.ccx validFlag finalZero outWire, AG.x finalZero]

theorem finalCheckLoopG_valid (Nb Kb nodesBase accBase sub w : Nat) :
    ∀ m,
      Out Nb (w + 1) sub (divCheckSize w) →
      Out Kb (w + 1) sub (divCheckSize w) →
      Out nodesBase (m * (w + 1)) sub (divCheckSize w) →
      (accBase + m ≤ sub ∨ sub + divCheckSize w ≤ accBase) →
      Valid (finalCheckLoopG Nb Kb nodesBase accBase sub w m)
  | 0, _, _, _, _ => fun _ h => absurd h List.not_mem_nil
  | i + 1, hN, hK, hNd, hAcc => by
    unfold finalCheckLoopG
    have hmul : (i + 1) * (w + 1) = i * (w + 1) + (w + 1) := by simp [Nat.add_mul]
    refine valid_append ?_ ?_
    · exact finalCheckLoopG_valid Nb Kb nodesBase accBase sub w i hN hK
        (by unfold Out at hNd ⊢; rcases hNd with h | h <;> first | exact Or.inl (by omega) | exact Or.inr (by omega))
        (by rcases hAcc with h | h <;> omega)
    · exact divCheckG_valid Nb Kb (nodesBase + i * (w + 1)) (accBase + i) w sub hN hK
        (by unfold Out at hNd ⊢; rcases hNd with h | h <;> first | exact Or.inl (by omega) | exact Or.inr (by omega))
        (by rcases hAcc with h | h <;> omega)

theorem finalCheckLoopG_touch (Nb Kb nodesBase accBase sub w : Nat) :
    ∀ m,
      Touch (fun i =>
        (Nb ≤ i ∧ i < Nb + (w + 1)) ∨
        (Kb ≤ i ∧ i < Kb + (w + 1)) ∨
        (nodesBase ≤ i ∧ i < nodesBase + m * (w + 1)) ∨
        (accBase ≤ i ∧ i < accBase + m) ∨
        (sub ≤ i ∧ i < sub + divCheckSize w))
        (finalCheckLoopG Nb Kb nodesBase accBase sub w m)
  | 0 => fun _ h => absurd h List.not_mem_nil
  | i + 1 => by
    unfold finalCheckLoopG
    have hmul : (i + 1) * (w + 1) = i * (w + 1) + (w + 1) := by simp [Nat.add_mul]
    refine touch_append ?_ ?_
    · exact touch_mono (fun j hj => by
        rcases hj with h | h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl ⟨h.1, by omega⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, by omega⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h))))
        (finalCheckLoopG_touch Nb Kb nodesBase accBase sub w i)
    · exact touch_mono (fun j hj => by
        rcases hj with h | h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h))))
        (divCheckG_touch_ff Nb Kb (nodesBase + i * (w + 1)) (accBase + i) w sub)

theorem finalCheckG_valid (Nb Kb validFlag nodesBase accBase finalZero outWire sub w : Nat)
    (hN : Out Nb (w + 1) sub (divCheckSize w))
    (hK : Out Kb (w + 1) sub (divCheckSize w))
    (hNd : Out nodesBase ((2 * w - 1) * (w + 1)) sub (divCheckSize w))
    (hAcc : Out accBase (2 * w - 1) sub (max (divCheckSize w) (2 * w - 1)))
    (hfzSub : finalZero < sub ∨ sub + (2 * w - 1) ≤ finalZero)
    (_hvFz : validFlag ≠ finalZero)
    (hvOut : validFlag ≠ outWire)
    (hfzOut : finalZero ≠ outWire) :
    Valid (finalCheckG Nb Kb validFlag nodesBase accBase finalZero outWire sub w) := by
  have hle1 : divCheckSize w ≤ max (divCheckSize w) (2 * w - 1) := Nat.le_max_left _ _
  have hle2 : 2 * w - 1 ≤ max (divCheckSize w) (2 * w - 1) := Nat.le_max_right _ _
  unfold finalCheckG
  refine valid_append (valid_append ?_ ?_) ?_
  · exact finalCheckLoopG_valid Nb Kb nodesBase accBase sub w (2 * w - 1) hN hK hNd
      (by unfold Out at hAcc; rcases hAcc with h | h <;> omega)
  · exact isZeroG_valid_local accBase finalZero (2 * w - 1) sub
      (by unfold Out at hAcc ⊢; rcases hAcc with h | h <;> first | exact Or.inl (by omega) | exact Or.inr (by omega))
      hfzSub
  · intro g hg; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> simp only [AG.ok] <;> omega

theorem finalCheckG_touch (Nb Kb validFlag nodesBase accBase finalZero outWire sub w : Nat) :
    Touch (fun i =>
      (Nb ≤ i ∧ i < Nb + (w + 1)) ∨
      (Kb ≤ i ∧ i < Kb + (w + 1)) ∨
      i = validFlag ∨
      (nodesBase ≤ i ∧ i < nodesBase + (2 * w - 1) * (w + 1)) ∨
      (accBase ≤ i ∧ i < accBase + (2 * w - 1)) ∨
      i = finalZero ∨ i = outWire ∨
      (sub ≤ i ∧ i < sub + max (divCheckSize w) (2 * w - 1)))
      (finalCheckG Nb Kb validFlag nodesBase accBase finalZero outWire sub w) := by
  have hle1 : divCheckSize w ≤ max (divCheckSize w) (2 * w - 1) := Nat.le_max_left _ _
  have hle2 : 2 * w - 1 ≤ max (divCheckSize w) (2 * w - 1) := Nat.le_max_right _ _
  unfold finalCheckG
  refine touch_append (touch_append ?_ ?_) ?_
  · exact touch_mono (fun i hi => by
      rcases hi with h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h.1, by omega⟩)))))))
      (finalCheckLoopG_touch Nb Kb nodesBase accBase sub w (2 * w - 1))
  · exact touch_mono (fun i hi => by
      rcases hi with h | h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h.1, by omega⟩)))))))
      (isZeroG_touch_local accBase finalZero (2 * w - 1) sub)
  · intro g hg; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · refine ⟨Or.inr (Or.inr (Or.inl rfl)),
             Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
             Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))

theorem length_finalCheckG_poly (Nb Kb validFlag nodesBase accBase finalZero outWire sub w : Nat) :
    (finalCheckG Nb Kb validFlag nodesBase accBase finalZero outWire sub w).length ≤
      300 * (w + 1) ^ 3 := by
  unfold finalCheckG
  simp only [List.length_append, List.length_cons, List.length_nil]
  have hloop : ∀ m, (finalCheckLoopG Nb Kb nodesBase accBase sub w m).length ≤
      m * (141 * (w + 1) ^ 2) := by
    intro m; induction m with
    | zero => simp [finalCheckLoopG]
    | succ m ih =>
      unfold finalCheckLoopG; rw [List.length_append, Nat.succ_mul]
      exact Nat.add_le_add ih (length_divCheckG_poly Nb Kb _ _ w sub)
  have hl := hloop (2 * w - 1)
  have hiz := length_isZeroG accBase finalZero (2 * w - 1) sub
  have hl3 : (2 * w - 1) * (141 * (w + 1) ^ 2) ≤ 282 * (w + 1) ^ 3 := by
    calc (2 * w - 1) * (141 * (w + 1) ^ 2)
        ≤ (2 * (w + 1)) * (141 * (w + 1) ^ 2) := Nat.mul_le_mul_right _ (by omega)
      _ = 282 * ((w + 1) * (w + 1) ^ 2) := by rw [show 282 = 2 * 141 from rfl]; ac_rfl
      _ = 282 * (w + 1) ^ 3 := by rw [← Nat.pow_succ']
  have hlin : w + 1 ≤ (w + 1) ^ 3 := by
    calc w + 1 = (w + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ (w + 1) * (w + 1) ^ 2 := Nat.mul_le_mul_left _ (Nat.one_le_pow 2 (w + 1) (Nat.succ_pos w))
      _ = (w + 1) ^ 3 := by rw [show (w + 1) ^ 3 = (w + 1) * (w + 1) ^ 2 from Nat.pow_succ']
  omega

theorem finalCheckLoopG_spec (Nb Kb nodesBase accBase sub w : Nat) (hw : 1 ≤ w) :
    ∀ (m : Nat) (σ : Asg),
      Out Nb (w + 1) sub (divCheckSize w) →
      Out Kb (w + 1) sub (divCheckSize w) →
      Out nodesBase (m * (w + 1)) sub (divCheckSize w) →
      (accBase + m ≤ sub ∨ sub + divCheckSize w ≤ accBase) →
      (accBase + m ≤ Nb ∨ Nb + (w + 1) ≤ accBase) →
      (accBase + m ≤ Kb ∨ Kb + (w + 1) ≤ accBase) →
      (accBase + m ≤ nodesBase ∨ nodesBase + m * (w + 1) ≤ accBase) →
      (∀ j, j < divCheckSize w → σ (sub + j) = false) →
      (∀ i, i < m → val σ (nodesBase + i * (w + 1)) (w + 1) ≤ 2 ^ w) →
      run (finalCheckLoopG Nb Kb nodesBase accBase sub w m) σ = fun j =>
        if accBase ≤ j ∧ j < accBase + m then
          σ j ^^ decide (isDivWitness (val σ Nb (w + 1)) (val σ Kb (w + 1))
            (val σ (nodesBase + (j - accBase) * (w + 1)) (w + 1)))
        else σ j
  | 0, σ, _, _, _, _, _, _, _, _, _ => by
    funext j; simp only [finalCheckLoopG, run]; split
    · omega
    · rfl
  | i + 1, σ, hN, hK, hNd, hAS, hAN, hAK, hANd, hsub0, hnodes_le => by
    unfold finalCheckLoopG
    rw [run_append]
    have hmul : (i + 1) * (w + 1) = i * (w + 1) + (w + 1) := by simp [Nat.add_mul]
    have hih := finalCheckLoopG_spec Nb Kb nodesBase accBase sub w hw i σ hN hK
      (by unfold Out at hNd ⊢; rcases hNd with h | h <;> first | exact Or.inl (by omega) | exact Or.inr (by omega))
      (by rcases hAS with h | h <;> omega)
      (by rcases hAN with h | h <;> omega)
      (by rcases hAK with h | h <;> omega)
      (by rcases hANd with h | h <;> omega)
      hsub0 (fun k hk => hnodes_le k (by omega))
    set σ1 := run (finalCheckLoopG Nb Kb nodesBase accBase sub w i) σ
    have hσ1_out : ∀ j, ¬ (accBase ≤ j ∧ j < accBase + i) → σ1 j = σ j := by
      intro j hj; rw [hih]; simp [hj]
    have hσ1_N : val σ1 Nb (w + 1) = val σ Nb (w + 1) := by
      apply val_congr; intro j hj1 hj2; exact hσ1_out j (by rcases hAN with h | h <;> omega)
    have hσ1_K : val σ1 Kb (w + 1) = val σ Kb (w + 1) := by
      apply val_congr; intro j hj1 hj2; exact hσ1_out j (by rcases hAK with h | h <;> omega)
    have hσ1_G : val σ1 (nodesBase + i * (w + 1)) (w + 1) = val σ (nodesBase + i * (w + 1)) (w + 1) := by
      apply val_congr; intro j hj1 hj2; exact hσ1_out j (by rcases hANd with h | h <;> omega)
    have hdc := divCheckG_spec Nb Kb (nodesBase + i * (w + 1)) (accBase + i) w sub hw
      hN hK
      (by unfold Out at hNd ⊢; rcases hNd with h | h <;> first | exact Or.inl (by omega) | exact Or.inr (by omega))
      (by rcases hAS with h | h <;> omega)
      (by rcases hAN with h | h <;> omega)
      (by rcases hAK with h | h <;> omega)
      (by rcases hANd with h | h <;> omega)
      σ1
      (fun j hj1 hj2 => by
        rw [hσ1_out j (by rcases hAS with h | h <;> omega)]
        simpa [Nat.add_sub_cancel' hj1] using hsub0 (j - sub) (by omega))
      (by rw [hσ1_G]; exact hnodes_le i (Nat.lt_succ_self i))
    rw [hdc, hσ1_N, hσ1_K, hσ1_G]
    funext j
    by_cases hji : j = accBase + i
    · subst hji
      have hmem : accBase ≤ accBase + i ∧ accBase + i < accBase + (i + 1) := ⟨by omega, by omega⟩
      have hnot : ¬ (accBase ≤ accBase + i ∧ accBase + i < accBase + i) := by omega
      simp only [hmem, and_self, ↓reduceIte, Nat.add_sub_cancel_left, hσ1_out _ hnot]
      rfl
    · rw [ite_eq_right hji, hih]
      by_cases hlt : accBase ≤ j ∧ j < accBase + i
      · have hlt' : accBase ≤ j ∧ j < accBase + (i + 1) := ⟨hlt.1, by omega⟩
        simp [hlt, hlt']
      · have hlt' : ¬ (accBase ≤ j ∧ j < accBase + (i + 1)) := by omega
        simp [hlt, hlt']

theorem finalCheckG_spec (Nb Kb validFlag nodesBase accBase finalZero outWire sub w : Nat)
    (hw : 2 ≤ w) (σ : Asg)
    (hN : Out Nb (w + 1) sub (max (divCheckSize w) (2 * w - 1)))
    (hK : Out Kb (w + 1) sub (max (divCheckSize w) (2 * w - 1)))
    (hNd : Out nodesBase ((2 * w - 1) * (w + 1)) sub (max (divCheckSize w) (2 * w - 1)))
    (hAccS : Out accBase (2 * w - 1) sub (max (divCheckSize w) (2 * w - 1)))
    (hAccN : accBase + (2 * w - 1) ≤ Nb ∨ Nb + (w + 1) ≤ accBase)
    (hAccK : accBase + (2 * w - 1) ≤ Kb ∨ Kb + (w + 1) ≤ accBase)
    (hAccNd : accBase + (2 * w - 1) ≤ nodesBase ∨ nodesBase + (2 * w - 1) * (w + 1) ≤ accBase)
    (hAccFz : finalZero < accBase ∨ accBase + (2 * w - 1) ≤ finalZero)
    (hAccV : validFlag < accBase ∨ accBase + (2 * w - 1) ≤ validFlag)
    (hAccOut : outWire < accBase ∨ accBase + (2 * w - 1) ≤ outWire)
    (hFzS : finalZero < sub ∨ sub + max (divCheckSize w) (2 * w - 1) ≤ finalZero)
    (hvFz : validFlag ≠ finalZero)
    (hvOut : validFlag ≠ outWire)
    (hfzOut : finalZero ≠ outWire)
    (hacc0 : ∀ i, i < 2 * w - 1 → σ (accBase + i) = false)
    (hfz0 : σ finalZero = false)
    (hout0 : σ outWire = false)
    (hsub0 : ∀ j, j < max (divCheckSize w) (2 * w - 1) → σ (sub + j) = false)
    (hnodes_le : ∀ i, i < 2 * w - 1 → val σ (nodesBase + i * (w + 1)) (w + 1) ≤ 2 ^ w) :
    run (finalCheckG Nb Kb validFlag nodesBase accBase finalZero outWire sub w) σ outWire =
      (σ validFlag && decide (∃ i, i < 2 * w - 1 ∧
        isDivWitness (val σ Nb (w + 1)) (val σ Kb (w + 1))
          (val σ (nodesBase + i * (w + 1)) (w + 1)))) := by
  have hle1 : divCheckSize w ≤ max (divCheckSize w) (2 * w - 1) := Nat.le_max_left _ _
  have hle2 : 2 * w - 1 ≤ max (divCheckSize w) (2 * w - 1) := Nat.le_max_right _ _
  unfold finalCheckG
  simp only [run_append]
  set σ1 := run (finalCheckLoopG Nb Kb nodesBase accBase sub w (2 * w - 1)) σ
  have hσ1 : ∀ j, σ1 j =
      if accBase ≤ j ∧ j < accBase + (2 * w - 1) then
        σ j ^^ decide (isDivWitness (val σ Nb (w + 1)) (val σ Kb (w + 1))
          (val σ (nodesBase + (j - accBase) * (w + 1)) (w + 1)))
      else σ j :=
    fun j => congrFun (finalCheckLoopG_spec Nb Kb nodesBase accBase sub w (by omega) (2 * w - 1) σ
      (by unfold Out at hN ⊢; rcases hN with h | h <;> first | exact Or.inl (by omega) | exact Or.inr (by omega))
      (by unfold Out at hK ⊢; rcases hK with h | h <;> first | exact Or.inl (by omega) | exact Or.inr (by omega))
      (by unfold Out at hNd ⊢; rcases hNd with h | h <;> first | exact Or.inl (by omega) | exact Or.inr (by omega))
      (by unfold Out at hAccS; rcases hAccS with h | h <;> omega)
      hAccN hAccK hAccNd
      (fun k hk => hsub0 k (by omega)) hnodes_le) j
  set σ2 := run (isZeroG accBase finalZero (2 * w - 1) sub) σ1
  have hσ2 : ∀ j, σ2 j = if j = finalZero then σ1 finalZero ^^ decide (val σ1 accBase (2 * w - 1) = 0) else σ1 j :=
    fun j => congrFun (isZeroG_spec accBase finalZero (2 * w - 1) sub
      (by unfold Out at hAccS ⊢; rcases hAccS with h | h <;> first | exact Or.inl (by omega) | exact Or.inr (by omega))
      hAccFz
      (by rcases hFzS with h | h <;> omega)
      σ1
      (fun k hk1 hk2 => by
        rw [hσ1 k, ite_eq_right (by unfold Out at hAccS; rcases hAccS with h | h <;> omega)]
        simpa [Nat.add_sub_cancel' hk1] using hsub0 (k - sub) (by omega))) j
  have hσ2_v : σ2 validFlag = σ validFlag := by
    rw [hσ2 validFlag, ite_eq_right hvFz, hσ1 validFlag, ite_eq_right (by omega)]
  have hσ2_out : σ2 outWire = false := by
    rw [hσ2 outWire, ite_eq_right hfzOut.symm, hσ1 outWire, ite_eq_right (by omega), hout0]
  have hσ2_fz : σ2 finalZero = decide (val σ1 accBase (2 * w - 1) = 0) := by
    rw [hσ2 finalZero, ite_eq_left rfl, hσ1 finalZero, ite_eq_right (by omega), hfz0, Bool.false_xor]
  have hval_zero_iff : val σ1 accBase (2 * w - 1) = 0 ↔
      ∀ i, i < 2 * w - 1 → σ1 (accBase + i) = false := by
    constructor
    · intro hz i hi
      have hb := val_bit_ff σ1 accBase (2 * w - 1) i hi
      rw [hz] at hb; simpa [natBit] using hb.symm
    · intro hall
      have hgen : ∀ (k b : Nat), (∀ i, i < k → σ1 (b + i) = false) → val σ1 b k = 0 := by
        intro k; induction k with
        | zero => intro _ _; rfl
        | succ k ih =>
          intro b hb
          have h0 : σ1 b = false := by simpa using hb 0 (Nat.zero_lt_succ k)
          simp only [val, h0]
          rw [ih (b + 1) (fun i hi => by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hb (i + 1) (Nat.succ_lt_succ hi))]
          rfl
      exact hgen (2 * w - 1) accBase hall
  have hex_iff : (val σ1 accBase (2 * w - 1) ≠ 0) ↔
      ∃ i, i < 2 * w - 1 ∧
        isDivWitness (val σ Nb (w + 1)) (val σ Kb (w + 1))
          (val σ (nodesBase + i * (w + 1)) (w + 1)) := by
    rw [ne_eq, hval_zero_iff]
    constructor
    · intro hnot
      by_contra hnone
      apply hnot; intro i hi
      rw [hσ1 (accBase + i)]
      have hmem : accBase ≤ accBase + i ∧ accBase + i < accBase + (2 * w - 1) := ⟨by omega, by omega⟩
      rw [ite_eq_left hmem, Nat.add_sub_cancel_left, hacc0 i hi, Bool.false_xor]
      have hni : ¬ isDivWitness (val σ Nb (w + 1)) (val σ Kb (w + 1))
          (val σ (nodesBase + i * (w + 1)) (w + 1)) := fun hw' => hnone ⟨i, hi, hw'⟩
      simp [hni]
    · intro ⟨i, hi, hw'⟩ hall
      have hbi := hall i hi
      rw [hσ1 (accBase + i)] at hbi
      have hmem : accBase ≤ accBase + i ∧ accBase + i < accBase + (2 * w - 1) := ⟨by omega, by omega⟩
      rw [ite_eq_left hmem, Nat.add_sub_cancel_left, hacc0 i hi, Bool.false_xor] at hbi
      simp [hw'] at hbi
  simp only [run, List.foldl, AG.step, hfzOut.symm, hvFz, ↓reduceIte, hσ2_v, hσ2_out, hσ2_fz, Bool.false_xor]
  by_cases h0 : val σ1 accBase (2 * w - 1) = 0
  · have hne : ¬ (val σ1 accBase (2 * w - 1) ≠ 0) := fun h => h h0
    have hnotex : ¬ ∃ i, i < 2 * w - 1 ∧
        isDivWitness (val σ Nb (w + 1)) (val σ Kb (w + 1))
          (val σ (nodesBase + i * (w + 1)) (w + 1)) := fun h => hne (hex_iff.mpr h)
    simp [h0, hnotex]
  · have hex := hex_iff.mp h0
    simp [h0, hex]

/-! ## Part 4: Full Quantum Circuit Family (factoringFamily : QuantumFamily) -/

theorem noTargetIn_compile_writes {M : Nat} (off m : Nat) (L : List AG)
    (hw : WritesIn (fun i => i < off ∨ off + m ≤ i) L) :
    NoTargetIn off m (compile M L) := by
  intro q hq
  simp only [compile, List.mem_flatMap] at hq
  obtain ⟨g, hg, hq⟩ := hq
  have hwt := hw g hg
  cases g with
  | x t =>
    simp only [AG.toQ] at hq; split at hq <;> simp at hq
    subst hq; exact hwt
  | cx c t =>
    simp only [AG.toQ] at hq; split at hq <;> simp at hq
    subst hq; exact hwt
  | ccx a b t =>
    simp only [AG.toQ] at hq; split at hq <;> simp at hq
    subst hq; exact hwt

theorem writesIn_of_touch {P : Nat → Prop} {L : List AG} (ht : Touch P L) : WritesIn P L := by
  intro g hg
  have h := ht g hg
  cases g with
  | x t => exact h
  | cx c t => exact h.2
  | ccx a b t => exact h.2.2

theorem noTargetIn_compile_touch {M : Nat} (off m : Nat) (L : List AG)
    (ht : Touch (fun i => i < off ∨ off + m ≤ i) L) :
    NoTargetIn off m (compile M L) :=
  noTargetIn_compile_writes off m L (writesIn_of_touch ht)

/-- Wire-touch bound for parsePairG. -/
theorem parsePairG_touch (n Nb Kb vOut p : Nat) :
    Touch (fun i => i < n ∨ (Nb ≤ i ∧ i < Nb + n) ∨ (Kb ≤ i ∧ i < Kb + n) ∨
      i = vOut ∨ (p ≤ i ∧ i < p + parsePairSize n))
      (parsePairG n Nb Kb vOut p) := by
  let P : Nat → Prop := fun i =>
    i < n ∨ (Nb ≤ i ∧ i < Nb + n) ∨ (Kb ≤ i ∧ i < Kb + n) ∨
    i = vOut ∨ (p ≤ i ∧ i < p + parsePairSize n)
  change Touch P (parsePairG n Nb Kb vOut p)
  have hodd' : ∀ s, 2 * s + 2 ≤ n →
      Touch P (oddCCopyG (p + n + 4 + (s + 3)) Nb s) := by
    intro s hs
    have hrec : ∀ j, j ≤ s → Touch P (oddCCopyG (p + n + 4 + (s + 3)) Nb j) := by
      intro j
      induction j with
      | zero => intro _ g hg; simp [oddCCopyG] at hg
      | succ k ih =>
        intro hk
        unfold oddCCopyG
        refine touch_append (ih (by omega)) ?_
        intro g hg; simp at hg; subst hg
        dsimp only [AG.all, P]
        exact ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by unfold parsePairSize; omega⟩))),
               Or.inl (by omega),
               Or.inr (Or.inl ⟨by omega, by omega⟩)⟩
    exact hrec s (Nat.le_refl s)
  have hcc : ∀ s, 2 * s + 2 ≤ n →
      Touch P (ccopyG (p + n + 4 + (s + 3)) (2 * s + 2) Kb (n - (2 * s + 2))) := by
    intro s hs
    exact touch_mono (fun i hi => by
      rcases hi with rfl | h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by unfold parsePairSize; omega⟩)))
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
      (ccopyG_touch (p + n + 4 + (s + 3)) (2 * s + 2) Kb (n - (2 * s + 2)))
  have hstep : ∀ s, 2 * s + 2 ≤ n → Touch P (parsePairStepG n s Nb Kb vOut p) := by
    intro s hs
    unfold parsePairStepG parseStepCopy
    have hfwd : Touch P (parseStepFwd n s p) :=
      touch_mono (fun i hi => by
        rcases hi with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr (Or.inr h))))
        (parseStepFwd_touch n s p hs)
    refine touch_append (touch_append hfwd ?_) (touch_reverse hfwd)
    refine touch_append (touch_append ?_ (hodd' s hs)) (hcc s hs)
    intro g hg; simp at hg; subst hg
    dsimp only [AG.all, P]
    exact ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by unfold parsePairSize; omega⟩))),
           Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
  have hloop : ∀ m, 2 * m ≤ n → Touch P (parsePairLoopG n Nb Kb vOut p m) := by
    intro m
    induction m with
    | zero => intro _ g hg; simp [parsePairLoopG] at hg
    | succ k ih =>
      intro hk
      unfold parsePairLoopG
      exact touch_append (ih (by omega)) (hstep k (by omega))
  exact hloop (n / 2) (by omega)

/-! ### Wire Layout for factoringFamily n (n ≥ 6) -/

abbrev ffW (n : Nat) : Nat := n + 4
abbrev ffR (n : Nat) : Nat := 2 * (n + 4) - 2
abbrev ffNodes (n : Nat) : Nat := 2 * (n + 4) - 1
def ffSubSize (n : Nat) : Nat :=
  max (parsePairSize n) (max (divQuotSize (ffW n)) (max (divCheckSize (ffW n)) (ffNodes n)))

def ffNb (n : Nat) : Nat := n
def ffKb (n : Nat) : Nat := ffNb n + (ffW n + 1)
def ffValid (n : Nat) : Nat := ffKb n + (ffW n + 1)
def ffNodesBase (n : Nat) : Nat := ffValid n + 1
def ffOhBase (n : Nat) : Nat := ffNodesBase n + ffNodes n * (ffW n + 1)
def ffDoSplitBase (n : Nat) : Nat := ffOhBase n + (ffR n + 1) * ffW n
def ffDRegBase (n : Nat) : Nat := ffDoSplitBase n + ffR n
def ffQTmp (n : Nat) : Nat := ffDRegBase n + ffR n * (ffW n + 1)
def ffZBit (n : Nat) : Nat := ffQTmp n + (ffW n + 1)
def ffFireBit (n : Nat) : Nat := ffZBit n + 1
def ffAccBase (n : Nat) : Nat := ffFireBit n + 1
def ffFinalZero (n : Nat) : Nat := ffAccBase n + ffNodes n
def ffOutWire (n : Nat) : Nat := ffFinalZero n + 1
def ffRfBase (n : Nat) : Nat := ffOutWire n + 1
def ffQBlockBase (n : Nat) : Nat := ffRfBase n + ffR n * totalCopies n
def ffExtWork (n : Nat) : Nat := ffQBlockBase n + ffR n * roundOracleWires n
def ffSubWork (n : Nat) : Nat := ffExtWork n + extractWorkSize n
def ffTotalWires (n : Nat) : Nat := ffSubWork n + ffSubSize n

def ffNode (n s : Nat) : Nat := ffNodesBase n + s * (ffW n + 1)
def ffOh (n s : Nat) : Nat := ffOhBase n + s * ffW n
def ffDoSplit (n s : Nat) : Nat := ffDoSplitBase n + s
def ffDReg (n s : Nat) : Nat := ffDRegBase n + s * (ffW n + 1)
def ffRf (n s : Nat) : Nat := ffRfBase n + s * totalCopies n
def ffQBlock (n s : Nat) : Nat := ffQBlockBase n + s * roundOracleWires n

theorem ffTotalWires_ge_n (n : Nat) : n ≤ ffTotalWires n := by
  unfold ffTotalWires ffSubWork ffExtWork ffQBlockBase ffRfBase ffOutWire ffFinalZero
    ffAccBase ffFireBit ffZBit ffQTmp ffDRegBase ffDoSplitBase ffOhBase ffNodesBase
    ffValid ffKb ffNb
  omega

theorem ffOutWire_lt (n : Nat) : ffOutWire n < ffTotalWires n := by
  unfold ffTotalWires ffSubWork ffExtWork ffQBlockBase ffRfBase ffOutWire ffSubSize
    parsePairSize
  omega

theorem ffNode_end_le (n s : Nat) (hs : s < ffR n) :
    ffNode n s + (ffW n + 1) ≤ ffOhBase n := by
  have h1 : (s + 1) * (ffW n + 1) ≤ ffNodes n * (ffW n + 1) :=
    Nat.mul_le_mul_right _ (by dsimp only [ffR, ffNodes] at *; omega)
  have h2 : s * (ffW n + 1) + (ffW n + 1) ≤ ffNodes n * (ffW n + 1) := by
    simpa [Nat.add_mul, Nat.one_mul] using h1
  unfold ffNode ffOhBase; omega

theorem ffOh_end_le (n s : Nat) (hs : s ≤ ffR n) :
    ffOh n s + ffW n ≤ ffDoSplitBase n := by
  have h1 : (s + 1) * ffW n ≤ (ffR n + 1) * ffW n :=
    Nat.mul_le_mul_right _ (by omega)
  have h2 : s * ffW n + ffW n ≤ (ffR n + 1) * ffW n := by
    simpa [Nat.add_mul, Nat.one_mul] using h1
  unfold ffOh ffDoSplitBase; omega

theorem ffDReg_end_le (n s : Nat) (hs : s < ffR n) :
    ffDReg n s + (ffW n + 1) ≤ ffQTmp n := by
  have h1 : (s + 1) * (ffW n + 1) ≤ ffR n * (ffW n + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have h2 : s * (ffW n + 1) + (ffW n + 1) ≤ ffR n * (ffW n + 1) := by
    simpa [Nat.add_mul, Nat.one_mul] using h1
  unfold ffDReg ffQTmp; omega

theorem ffRf_end_le (n s : Nat) (hs : s < ffR n) :
    ffRf n s + totalCopies n ≤ ffQBlockBase n := by
  have h1 : (s + 1) * totalCopies n ≤ ffR n * totalCopies n :=
    Nat.mul_le_mul_right _ (by omega)
  have h2 : s * totalCopies n + totalCopies n ≤ ffR n * totalCopies n := by
    simpa [Nat.add_mul, Nat.one_mul] using h1
  unfold ffRf ffQBlockBase; omega

theorem ffQBlock_end_le (n s : Nat) (hs : s < ffR n) :
    ffQBlock n s + roundOracleWires n ≤ ffExtWork n := by
  have h1 : (s + 1) * roundOracleWires n ≤ ffR n * roundOracleWires n :=
    Nat.mul_le_mul_right _ (by omega)
  have h2 : s * roundOracleWires n + roundOracleWires n ≤ ffR n * roundOracleWires n := by
    simpa [Nat.add_mul, Nat.one_mul] using h1
  unfold ffQBlock ffExtWork; omega

theorem ffQBlock_le (n s : Nat) (hs : s < ffR n) :
    ffQBlock n s + roundOracleWires n ≤ ffTotalWires n := by
  have := ffQBlock_end_le n s hs
  unfold ffTotalWires ffSubWork; omega

/-! ### Circuit Components & Full Family Definition -/

def ffPrefixAG (n : Nat) : List AG :=
  parsePairG n (ffNb n) (ffKb n) (ffValid n) (ffSubWork n) ++
  copyG (ffNb n) (ffNodesBase n) (ffW n + 1) ++
  [AG.x (ffOhBase n)]

def ffRoundPreAG (n s : Nat) : List AG :=
  loadRoundOracleG (ffNode n s) (ffQBlock n s) n

def ffRoundPostAG (n s : Nat) : List AG :=
  extractDivisorG (ffNode n s) (ffQBlock n s) (ffDReg n s) (ffRf n s) n (ffExtWork n) ++
  bfsStepDivG (ffNodesBase n) (ffDReg n s) (ffQTmp n) (ffZBit n) (ffFireBit n)
    (ffDoSplit n s) (ffOh n s) (ffOh n (s + 1)) (ffSubWork n) (ffW n) s

def ffRoundQ (n s : Nat) (hs : s < ffR n) : List (QGate (ffTotalWires n)) :=
  (roundOracleCircuit n).map (embedRange (ffQBlock n s) (ffTotalWires n) (ffQBlock_le n s hs))

def ffFinalAG (n : Nat) : List AG :=
  finalCheckG (ffNb n) (ffKb n) (ffValid n) (ffNodesBase n) (ffAccBase n)
    (ffFinalZero n) (ffOutWire n) (ffSubWork n) (ffW n)

def ffRoundsFrom (n : Nat) : (rem s : Nat) → (s + rem ≤ ffR n) → List (QGate (ffTotalWires n))
  | 0, _, _ => compile (ffTotalWires n) (ffFinalAG n)
  | rem + 1, s, h =>
      compile (ffTotalWires n) (ffRoundPreAG n s) ++
      ffRoundQ n s (by omega) ++
      compile (ffTotalWires n) (ffRoundPostAG n s) ++
      ffRoundsFrom n rem (s + 1) (by omega)

def ffFullGates (n : Nat) : List (QGate (ffTotalWires n)) :=
  compile (ffTotalWires n) (ffPrefixAG n) ++ ffRoundsFrom n (ffR n) 0 (by omega)

/-- Construct `Bits m` from a function `Fin m → Bool`. -/
def ofFnBits : {m : Nat} → (Fin m → Bool) → Bits m
  | 0, _ => .nil
  | _ + 1, f => .cons (f ⟨0, Nat.zero_lt_succ _⟩) (ofFnBits (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))

theorem ofFnBits_get : ∀ {m : Nat} (f : Fin m → Bool) (i : Fin m), (ofFnBits f).get i = f i
  | 0, _, i => Fin.elim0 i
  | _ + 1, _, ⟨0, _⟩ => rfl
  | _ + 1, f, ⟨k + 1, h⟩ => ofFnBits_get (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) ⟨k, Nat.lt_of_succ_lt_succ h⟩

/-- Pull back a bit vector along a wire map `π : Fin a → Fin b`. -/
def pullBits {a b : Nat} (π : Fin a → Fin b) (s : Bits b) : Bits a :=
  ofFnBits (fun i => s.get (π i))

theorem pullBits_get {a b : Nat} (π : Fin a → Fin b) (s : Bits b) (i : Fin a) :
    (pullBits π s).get i = s.get (π i) :=
  ofFnBits_get _ i

/-- Reindex a `QGate` along an injective wire map `π : Fin a → Fin b`. -/
def mapQGate {a b : Nat} (π : Fin a → Fin b) (hπ : Function.Injective π) : QGate a → QGate b
  | .x t => .x (π t)
  | .h t => .h (π t)
  | .cnot c t h => .cnot (π c) (π t) (fun heq => h (hπ heq))
  | .toffoli c1 c2 t h1 h2 =>
      .toffoli (π c1) (π c2) (π t) (fun heq => h1 (hπ heq)) (fun heq => h2 (hπ heq))

/-- Wire bijection aligning `ffFullGates n` (input at `0 .. n-1`, ancillas at `n .. M-1`)
    with `Bits.padZeros` (ancillas at `0 .. M-n-1`, input at `M-n .. M-1`). -/
def ffWireMap (n : Nat) (i : Fin (ffTotalWires n)) : Fin (n + (ffTotalWires n - n)) :=
  if h : i.val < n then
    ⟨(ffTotalWires n - n) + i.val, by have := ffTotalWires_ge_n n; omega⟩
  else
    ⟨i.val - n, by have := ffTotalWires_ge_n n; omega⟩

def ffWireInv (n : Nat) (j : Fin (n + (ffTotalWires n - n))) : Fin (ffTotalWires n) :=
  if h : j.val < ffTotalWires n - n then
    ⟨j.val + n, by have := ffTotalWires_ge_n n; omega⟩
  else
    ⟨j.val - (ffTotalWires n - n), by have := ffTotalWires_ge_n n; omega⟩

theorem ffWireInv_wireMap (n : Nat) (i : Fin (ffTotalWires n)) :
    ffWireInv n (ffWireMap n i) = i := by
  have hge := ffTotalWires_ge_n n
  apply Fin.ext
  unfold ffWireMap ffWireInv
  by_cases h : i.val < n
  · rw [dite_eq_left h]; simp only []
    have h2 : ¬ ((ffTotalWires n - n) + i.val < ffTotalWires n - n) := by omega
    rw [dite_eq_right h2]; dsimp; omega
  · rw [dite_eq_right h]; simp only []
    have h2 : i.val - n < ffTotalWires n - n := by omega
    rw [dite_eq_left h2]; dsimp; omega

theorem ffWireMap_wireInv (n : Nat) (j : Fin (n + (ffTotalWires n - n))) :
    ffWireMap n (ffWireInv n j) = j := by
  have hge := ffTotalWires_ge_n n
  apply Fin.ext
  unfold ffWireMap ffWireInv
  by_cases h : j.val < ffTotalWires n - n
  · rw [dite_eq_left h]; simp only []
    have h2 : ¬ (j.val + n < n) := by omega
    rw [dite_eq_right h2]; dsimp; omega
  · rw [dite_eq_right h]; simp only []
    have h2 : j.val - (ffTotalWires n - n) < n := by omega
    rw [dite_eq_left h2]; dsimp; omega

theorem ffWireMap_inj (n : Nat) : Function.Injective (ffWireMap n) := by
  intro a b hab
  have := congrArg (ffWireInv n) hab
  rwa [ffWireInv_wireMap, ffWireInv_wireMap] at this

/-- HEADLINE DEFINITION (Gap A4): Full coherent quantum circuit family deciding
    FactoringLang with one-sided error (acceptWeight = 0 on NO instances,
    acceptWeight / 2^hadamards >= 2/3 on YES instances) and explicit polynomial bounds. -/
def factoringFamily : QuantumFamily := fun n =>
  if h : n < 6 then
    { ancillas := 1
      gates := []
      output := ⟨0, by omega⟩ }
  else
    { ancillas := ffTotalWires n - n
      gates := (ffFullGates n).map (mapQGate (ffWireMap n) (ffWireMap_inj n))
      output := ffWireMap n ⟨ffOutWire n, ffOutWire_lt n⟩ }

/-! ### Validity, Wire Bounds, NoTargetIn, and Hadamard Count -/

theorem ffPrefixAG_valid (n : Nat) : Valid (ffPrefixAG n) := by
  unfold ffPrefixAG
  have hNb : ffNb n = n := rfl
  have hKb : ffNb n + (n + 5) = ffKb n := rfl
  have hV : ffKb n + (n + 5) = ffValid n := rfl
  have hV_sub : ffValid n + 1 ≤ ffSubWork n := by
    unfold ffSubWork ffExtWork ffQBlockBase ffRfBase ffOutWire ffFinalZero ffAccBase
      ffFireBit ffZBit ffQTmp ffDRegBase ffDoSplitBase ffOhBase ffNodesBase; omega
  refine valid_append (valid_append ?_ ?_) ?_
  · apply parsePairG_valid n (ffNb n) (ffKb n) (ffValid n) (ffSubWork n)
    · omega
    · omega
    · omega
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
  · exact copyG_valid (ffNb n) (ffNodesBase n) (ffW n + 1)
      (Or.inl (by unfold ffNodesBase; dsimp only [ffW]; omega))
  · intro g hg; simp at hg; subst hg; trivial

theorem ffPrefixAG_touch (n : Nat) : Touch (· < ffTotalWires n) (ffPrefixAG n) := by
  unfold ffPrefixAG
  have hNb : ffNb n = n := rfl
  have hKb : ffNb n + (n + 5) = ffKb n := rfl
  have hV : ffKb n + (n + 5) = ffValid n := rfl
  have hNodes : ffValid n + 1 = ffNodesBase n := rfl
  have hOh0 : ffOhBase n + 1 ≤ ffDoSplitBase n := by
    have := ffOh_end_le n 0 (by dsimp only [ffR]; omega)
    unfold ffOh at this; dsimp only [ffW] at this; omega
  have hNode0 : ffNodesBase n + (n + 5) ≤ ffOhBase n := by
    have := ffNode_end_le n 0 (by dsimp only [ffR]; omega)
    unfold ffNode at this; dsimp only [ffW] at this; omega
  have hDo_sub : ffDoSplitBase n ≤ ffSubWork n := by
    unfold ffSubWork ffExtWork ffQBlockBase ffRfBase ffOutWire ffFinalZero ffAccBase
      ffFireBit ffZBit ffQTmp ffDRegBase; omega
  have hSub_tot : ffSubWork n + ffSubSize n = ffTotalWires n := rfl
  have hps : parsePairSize n ≤ ffSubSize n := Nat.le_max_left _ _
  refine touch_append (touch_append ?_ ?_) ?_
  · exact touch_mono (fun i hi => by rcases hi with h | h | h | h | h <;> omega)
      (parsePairG_touch n (ffNb n) (ffKb n) (ffValid n) (ffSubWork n))
  · exact touch_mono (fun i hi => by dsimp only [ffW] at hi; rcases hi with h | h <;> omega)
      (copyG_touch (ffNb n) (ffNodesBase n) (ffW n + 1))
  · intro g hg; simp at hg; subst hg; dsimp only [AG.all]; omega

theorem ffRoundPreAG_valid (n s : Nat) (hs : s < ffR n) : Valid (ffRoundPreAG n s) := by
  unfold ffRoundPreAG
  apply loadRoundOracleG_valid
  have h1 := ffNode_end_le n s hs
  have h2 : ffOhBase n ≤ ffQBlock n s := by
    unfold ffQBlock ffQBlockBase ffRfBase ffOutWire ffFinalZero ffAccBase ffFireBit ffZBit
      ffQTmp ffDRegBase ffDoSplitBase; omega
  dsimp only [ffW] at h1
  exact Or.inl (by omega)

theorem ffRoundPreAG_touch_lt (n s : Nat) (hs : s < ffR n) :
    Touch (· < ffTotalWires n) (ffRoundPreAG n s) := by
  unfold ffRoundPreAG
  have h1 := ffNode_end_le n s hs
  have h2 := ffQBlock_le n s hs
  have h3 : ffOhBase n ≤ ffTotalWires n := by
    unfold ffTotalWires ffSubWork ffExtWork ffQBlockBase ffRfBase ffOutWire ffFinalZero
      ffAccBase ffFireBit ffZBit ffQTmp ffDRegBase ffDoSplitBase; omega
  dsimp only [ffW] at h1
  exact touch_mono (fun i hi => by rcases hi with h | h <;> omega)
    (loadRoundOracleG_touch (ffNode n s) (ffQBlock n s) n)

theorem ffRoundPostAG_valid (n s : Nat) (hs : s < ffR n) : Valid (ffRoundPostAG n s) := by
  unfold ffRoundPostAG
  have hN := ffNode_end_le n s hs
  have hOh0 := ffOh_end_le n s (by omega)
  have hOh1 := ffOh_end_le n (s + 1) (by omega)
  have hD := ffDReg_end_le n s hs
  have hR := ffRf_end_le n s hs
  have hQ := ffQBlock_end_le n s hs
  have hOh_Do : ffOhBase n ≤ ffDoSplitBase n := by unfold ffDoSplitBase; omega
  have hDo_s : ffDoSplitBase n ≤ ffDoSplit n s := by unfold ffDoSplit; omega
  have hDo_D : ffDoSplit n s + 1 ≤ ffDReg n s := by
    unfold ffDoSplit ffDReg ffDRegBase; omega
  have hQT_Z : ffQTmp n + (n + 5) = ffZBit n := rfl
  have hZ_F : ffZBit n + 1 = ffFireBit n := rfl
  have hF_Rf : ffFireBit n + 1 ≤ ffRf n s := by
    unfold ffRf ffRfBase ffOutWire ffFinalZero ffAccBase; omega
  have hQB_Ext : ffQBlockBase n ≤ ffExtWork n := by unfold ffExtWork; omega
  have hExt_Sub : ffExtWork n ≤ ffSubWork n := by unfold ffSubWork; omega
  dsimp only [ffW] at hN hD
  refine valid_append ?_ ?_
  · apply extractDivisorG_valid
    · exact Or.inl (by omega)
    · exact Or.inl hQ
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)
  · apply bfsStepDivG_valid (ffNodesBase n) (ffDReg n s) (ffQTmp n) (ffZBit n) (ffFireBit n)
      (ffDoSplit n s) (ffOh n s) (ffOh n (s + 1)) (ffSubWork n) (ffW n) s (by dsimp only [ffW]; omega) hs
    · unfold ffOh ffOhBase ffNodes ffW; omega
    · unfold ffOh; rw [Nat.add_mul, Nat.one_mul]; omega
    · omega
    · exact hDo_D
    · exact hD
    · dsimp only [ffW]; omega
    · omega
    · omega

theorem ffRoundPostAG_touch_lt (n s : Nat) (hs : s < ffR n) :
    Touch (· < ffTotalWires n) (ffRoundPostAG n s) := by
  unfold ffRoundPostAG
  have hN := ffNode_end_le n s hs
  have hOh0 := ffOh_end_le n s (by omega)
  have hOh1 := ffOh_end_le n (s + 1) (by omega)
  have hD := ffDReg_end_le n s hs
  have hR := ffRf_end_le n s hs
  have hQ := ffQBlock_end_le n s hs
  have hsub1 : divQuotSize (ffW n) ≤ ffSubSize n :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hsub2 : ffW n + 1 ≤ ffSubSize n := by
    have : ffNodes n ≤ ffSubSize n :=
      Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
    dsimp only [ffW, ffNodes] at *; omega
  have hOrd1 : ffNodesBase n + (2 * ffW n - 1) * (ffW n + 1) = ffOhBase n := rfl
  have hOrd2 : ffOhBase n ≤ ffDoSplitBase n := by unfold ffDoSplitBase; omega
  have hOrd2b : ffDoSplitBase n ≤ ffDoSplit n s := by unfold ffDoSplit; omega
  have hOrd3 : ffDoSplit n s + 1 ≤ ffDRegBase n := by unfold ffDoSplit ffDRegBase; omega
  have hOrd4 : ffDRegBase n ≤ ffQTmp n := by unfold ffQTmp; omega
  have hOrd5 : ffQTmp n + (ffW n + 1) = ffZBit n := rfl
  have hOrd6 : ffZBit n + 1 = ffFireBit n := rfl
  have hOrd7 : ffFireBit n + 1 ≤ ffQBlockBase n := by
    unfold ffQBlockBase ffRfBase ffOutWire ffFinalZero ffAccBase; omega
  have hOrd8 : ffQBlockBase n ≤ ffExtWork n := by unfold ffExtWork; omega
  have hOrd9 : ffExtWork n + extractWorkSize n = ffSubWork n := rfl
  have hOrd10 : ffSubWork n + ffSubSize n = ffTotalWires n := rfl
  refine touch_append ?_ ?_
  · exact touch_mono (fun i hi => by
      dsimp only [ffW] at hN hD
      rcases hi with h | h | h | h | h <;> omega)
      (extractDivisorG_touch (ffNode n s) (ffQBlock n s) (ffDReg n s) (ffRf n s) n (ffExtWork n))
  · exact touch_mono (fun i hi => by rcases hi with h | h | h | h | h | h | h | h | h <;> omega)
      (bfsStepDivG_touch (ffNodesBase n) (ffDReg n s) (ffQTmp n) (ffZBit n) (ffFireBit n)
        (ffDoSplit n s) (ffOh n s) (ffOh n (s + 1)) (ffSubWork n) (ffW n) s (by dsimp only [ffW]; omega) hs)

theorem ffFinalAG_valid (n : Nat) : Valid (ffFinalAG n) := by
  unfold ffFinalAG
  have h1 : ffNb n + (ffW n + 1) = ffKb n := rfl
  have h2 : ffKb n + (ffW n + 1) = ffValid n := rfl
  have h3 : ffValid n + 1 = ffNodesBase n := rfl
  have h4 : ffNodesBase n + (2 * ffW n - 1) * (ffW n + 1) = ffOhBase n := rfl
  have h5 : ffOhBase n ≤ ffAccBase n := by
    unfold ffAccBase ffFireBit ffZBit ffQTmp ffDRegBase ffDoSplitBase; omega
  have h6 : ffAccBase n + (2 * ffW n - 1) = ffFinalZero n := rfl
  have h7 : ffFinalZero n + 1 = ffOutWire n := rfl
  have h8 : ffOutWire n + 1 ≤ ffSubWork n := by
    unfold ffSubWork ffExtWork ffQBlockBase ffRfBase; omega
  apply finalCheckG_valid (ffNb n) (ffKb n) (ffValid n) (ffNodesBase n) (ffAccBase n)
    (ffFinalZero n) (ffOutWire n) (ffSubWork n) (ffW n)
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · omega
  · omega
  · omega

theorem ffFinalAG_touch_lt (n : Nat) : Touch (· < ffTotalWires n) (ffFinalAG n) := by
  unfold ffFinalAG
  have hsub1 : divCheckSize (ffW n) ≤ ffSubSize n :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  have hsub2 : 2 * ffW n - 1 ≤ ffSubSize n :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  have h1 : ffNb n + (ffW n + 1) = ffKb n := rfl
  have h2 : ffKb n + (ffW n + 1) = ffValid n := rfl
  have h3 : ffValid n + 1 = ffNodesBase n := rfl
  have h4 : ffNodesBase n + (2 * ffW n - 1) * (ffW n + 1) = ffOhBase n := rfl
  have h5 : ffOhBase n ≤ ffAccBase n := by
    unfold ffAccBase ffFireBit ffZBit ffQTmp ffDRegBase ffDoSplitBase; omega
  have h6 : ffAccBase n + (2 * ffW n - 1) = ffFinalZero n := rfl
  have h7 : ffFinalZero n + 1 = ffOutWire n := rfl
  have h8 : ffOutWire n + 1 ≤ ffSubWork n := by
    unfold ffSubWork ffExtWork ffQBlockBase ffRfBase; omega
  have h9 : ffSubWork n + ffSubSize n = ffTotalWires n := rfl
  exact touch_mono (fun i hi => by rcases hi with h | h | h | h | h | h | h | h <;> omega)
    (finalCheckG_touch (ffNb n) (ffKb n) (ffValid n) (ffNodesBase n) (ffAccBase n)
      (ffFinalZero n) (ffOutWire n) (ffSubWork n) (ffW n))

theorem ffRoundPostAG_noTargetIn (n s : Nat) (hs : s < ffR n) :
    NoTargetIn (ffQBlock n s) (roundOracleWires n)
      (compile (ffTotalWires n) (ffRoundPostAG n s)) := by
  unfold ffRoundPostAG compile
  rw [List.flatMap_append]
  have hN := ffNode_end_le n s hs
  have hOh0 := ffOh_end_le n s (by omega)
  have hOh1 := ffOh_end_le n (s + 1) (by omega)
  have hD := ffDReg_end_le n s hs
  have hR := ffRf_end_le n s hs
  have hQ := ffQBlock_end_le n s hs
  have hOrd1 : ffNodesBase n + (2 * ffW n - 1) * (ffW n + 1) = ffOhBase n := rfl
  have hOrd2 : ffOhBase n ≤ ffDoSplitBase n := by unfold ffDoSplitBase; omega
  have hOrd2b : ffDoSplitBase n ≤ ffDoSplit n s := by unfold ffDoSplit; omega
  have hOrd3 : ffDoSplit n s + 1 ≤ ffDRegBase n := by unfold ffDoSplit ffDRegBase; omega
  have hOrd4 : ffDRegBase n ≤ ffQTmp n := by unfold ffQTmp; omega
  have hOrd5 : ffQTmp n + (ffW n + 1) = ffZBit n := rfl
  have hOrd6 : ffZBit n + 1 = ffFireBit n := rfl
  have hOrd7 : ffFireBit n + 1 ≤ ffQBlockBase n := by
    unfold ffQBlockBase ffRfBase ffOutWire ffFinalZero ffAccBase; omega
  have hOrd8 : ffQBlockBase n ≤ ffQBlock n s := by unfold ffQBlock; omega
  have hOrd9 : ffExtWork n ≤ ffSubWork n := by unfold ffSubWork; omega
  refine noTargetIn_append _ _ ?_ ?_
  · apply noTargetIn_compile_writes
    intro g hg
    have hw := extractDivisorG_writes (ffNode n s) (ffQBlock n s) (ffDReg n s) (ffRf n s) n (ffExtWork n) g hg
    dsimp only [ffW] at hN hD
    rcases hw with h | h | h | h <;> omega
  · apply noTargetIn_compile_touch
    exact touch_mono (fun i hi => by rcases hi with h | h | h | h | h | h | h | h | h <;> omega)
      (bfsStepDivG_touch (ffNodesBase n) (ffDReg n s) (ffQTmp n) (ffZBit n) (ffFireBit n)
        (ffDoSplit n s) (ffOh n s) (ffOh n (s + 1)) (ffSubWork n) (ffW n) s (by dsimp only [ffW]; omega) hs)

theorem ffFinalAG_noTargetIn (n s : Nat) (hs : s < ffR n) :
    NoTargetIn (ffQBlock n s) (roundOracleWires n)
      (compile (ffTotalWires n) (ffFinalAG n)) := by
  have hQ := ffQBlock_end_le n s hs
  have h1 : ffNb n + (ffW n + 1) = ffKb n := rfl
  have h2 : ffKb n + (ffW n + 1) = ffValid n := rfl
  have h3 : ffValid n + 1 = ffNodesBase n := rfl
  have h4 : ffNodesBase n + (2 * ffW n - 1) * (ffW n + 1) = ffOhBase n := rfl
  have h5 : ffOhBase n ≤ ffAccBase n := by
    unfold ffAccBase ffFireBit ffZBit ffQTmp ffDRegBase ffDoSplitBase; omega
  have h6 : ffAccBase n + (2 * ffW n - 1) = ffFinalZero n := rfl
  have h7 : ffFinalZero n + 1 = ffOutWire n := rfl
  have h8 : ffOutWire n + 1 ≤ ffQBlock n s := by unfold ffQBlock ffQBlockBase ffRfBase; omega
  have h9 : ffExtWork n ≤ ffSubWork n := by unfold ffSubWork; omega
  apply noTargetIn_compile_touch
  exact touch_mono (fun i hi => by rcases hi with h | h | h | h | h | h | h | h <;> omega)
    (finalCheckG_touch (ffNb n) (ffKb n) (ffValid n) (ffNodesBase n) (ffAccBase n)
      (ffFinalZero n) (ffOutWire n) (ffSubWork n) (ffW n))

theorem ffRoundsFrom_noTargetIn (n s0 : Nat) (hs0 : s0 < ffR n) :
    ∀ (rem s : Nat) (h : s + rem ≤ ffR n), s0 < s →
      NoTargetIn (ffQBlock n s0) (roundOracleWires n) (ffRoundsFrom n rem s h)
  | 0, _, _, _ => ffFinalAG_noTargetIn n s0 hs0
  | rem + 1, s, h, hlt => by
    unfold ffRoundsFrom
    have hdisj : ffQBlock n s0 + roundOracleWires n ≤ ffQBlock n s := by
      unfold ffQBlock
      have h1 : (s0 + 1) * roundOracleWires n ≤ s * roundOracleWires n :=
        Nat.mul_le_mul_right _ (by omega)
      have h2 : s0 * roundOracleWires n + roundOracleWires n ≤ s * roundOracleWires n := by
        simpa [Nat.add_mul, Nat.one_mul] using h1
      omega
    have hN := ffNode_end_le n s (by omega)
    have hOh0 := ffOh_end_le n s (by omega)
    have hOh1 := ffOh_end_le n (s + 1) (by omega)
    have hD := ffDReg_end_le n s (by omega)
    have hR := ffRf_end_le n s (by omega)
    have hQ0 := ffQBlock_end_le n s0 hs0
    have hOrd1 : ffNodesBase n + (2 * ffW n - 1) * (ffW n + 1) = ffOhBase n := rfl
    have hOrd2 : ffOhBase n ≤ ffDoSplitBase n := by unfold ffDoSplitBase; omega
    have hOrd2b : ffDoSplitBase n ≤ ffDoSplit n s := by unfold ffDoSplit; omega
    have hOrd3 : ffDoSplit n s + 1 ≤ ffDRegBase n := by unfold ffDoSplit ffDRegBase; omega
    have hOrd4 : ffDRegBase n ≤ ffQTmp n := by unfold ffQTmp; omega
    have hOrd5 : ffQTmp n + (ffW n + 1) = ffZBit n := rfl
    have hOrd6 : ffZBit n + 1 = ffFireBit n := rfl
    have hOrd7 : ffFireBit n + 1 ≤ ffQBlockBase n := by
      unfold ffQBlockBase ffRfBase ffOutWire ffFinalZero ffAccBase; omega
    have hOrd8 : ffQBlockBase n ≤ ffQBlock n s0 := by unfold ffQBlock; omega
    have hOrd9 : ffExtWork n ≤ ffSubWork n := by unfold ffSubWork; omega
    refine noTargetIn_append _ _ (noTargetIn_append _ _ (noTargetIn_append _ _ ?_ ?_) ?_) ?_
    · apply noTargetIn_compile_touch
      exact touch_mono (fun i hi => by dsimp only [ffW] at hN; rcases hi with h' | h' <;> omega)
        (loadRoundOracleG_touch (ffNode n s) (ffQBlock n s) n)
    · exact noTargetIn_embedRange (ffQBlock n s0) (roundOracleWires n) (ffQBlock n s) (ffQBlock_le n s (by omega))
        (Or.inr hdisj) (roundOracleCircuit n)
    · unfold ffRoundPostAG compile
      rw [List.flatMap_append]
      refine noTargetIn_append _ _ ?_ ?_
      · apply noTargetIn_compile_writes
        intro g hg
        have hw := extractDivisorG_writes (ffNode n s) (ffQBlock n s) (ffDReg n s) (ffRf n s) n (ffExtWork n) g hg
        dsimp only [ffW] at hN hD
        rcases hw with h' | h' | h' | h' <;> omega
      · apply noTargetIn_compile_touch
        exact touch_mono (fun i hi => by rcases hi with h' | h' | h' | h' | h' | h' | h' | h' | h' <;> omega)
          (bfsStepDivG_touch (ffNodesBase n) (ffDReg n s) (ffQTmp n) (ffZBit n) (ffFireBit n)
            (ffDoSplit n s) (ffOh n s) (ffOh n (s + 1)) (ffSubWork n) (ffW n) s (by dsimp only [ffW]; omega) (by dsimp only [ffR, ffW] at *; omega))
    · exact ffRoundsFrom_noTargetIn n s0 hs0 rem (s + 1) (by omega) (by omega)

theorem countH_ffRoundsFrom (n : Nat) :
    ∀ (rem s : Nat) (h : s + rem ≤ ffR n),
      countH (ffRoundsFrom n rem s h) = rem * countH (roundOracleCircuit n)
  | 0, _, _ => by
    simp [ffRoundsFrom, countH_compile]
  | rem + 1, s, h => by
    unfold ffRoundsFrom ffRoundQ
    rw [countH_append_ff, countH_append_ff, countH_append_ff,
        countH_compile, countH_compile, countH_embedRange,
        countH_ffRoundsFrom n rem (s + 1) (by omega)]
    rw [Nat.add_mul, Nat.one_mul]; omega

theorem countH_ffFullGates (n : Nat) :
    countH (ffFullGates n) = ffR n * countH (roundOracleCircuit n) := by
  unfold ffFullGates
  rw [countH_append_ff, countH_compile, countH_ffRoundsFrom, Nat.zero_add]


/-! ## Part 5: Unconditional `DecidesQuantum factoringFamily FactoringLang` -/

/-! ### Wire-Permutation Equivariance for `mapQGate` -/

theorem pullBits_set {a b : Nat} (π : Fin a → Fin b) (hπ : Function.Injective π)
    (s : Bits b) (t : Fin a) (v : Bool) :
    pullBits π (s.set (π t) v) = (pullBits π s).set t v := by
  apply bits_ext_get
  intro i
  rw [pullBits_get]
  by_cases hi : i = t
  · subst hi; rw [Bits.get_set_same, Bits.get_set_same]
  · have hne : π t ≠ π i := fun h => hi (hπ h).symm
    rw [Bits.get_set_ne s hne, Bits.get_set_ne (pullBits π s) (fun h => hi h.symm), pullBits_get]

theorem pullBits_flip {a b : Nat} (π : Fin a → Fin b) (hπ : Function.Injective π)
    (s : Bits b) (t : Fin a) :
    pullBits π (s.flip (π t)) = (pullBits π s).flip t := by
  unfold Bits.flip
  rw [pullBits_set π hπ, pullBits_get]

def pushState {a b : Nat} (π : Fin a → Fin b) (st : QState a) : QState b where
  amp := fun bs => st.amp (pullBits π bs)
  hadamards := st.hadamards

theorem pullBits_comp_inv {a b : Nat} (π : Fin a → Fin b) (πInv : Fin b → Fin a)
    (hRL : ∀ j, π (πInv j) = j) (s : Bits b) :
    pullBits πInv (pullBits π s) = s := by
  apply bits_ext_get
  intro j
  rw [pullBits_get, pullBits_get, hRL]

theorem pullBits_inj {a b : Nat} (π : Fin a → Fin b) (πInv : Fin b → Fin a)
    (hRL : ∀ j, π (πInv j) = j) : Function.Injective (pullBits π) := by
  intro s1 s2 h
  have := congrArg (pullBits πInv) h
  rwa [pullBits_comp_inv π πInv hRL, pullBits_comp_inv π πInv hRL] at this

theorem pushState_basisState {a b : Nat} (π : Fin a → Fin b) (πInv : Fin b → Fin a)
    (hRL : ∀ j, π (πInv j) = j) (s : Bits b) :
    pushState π (basisState (pullBits π s)) = basisState s := by
  apply QState.ext'
  · intro bs
    show (if pullBits π bs = pullBits π s then (1 : Int) else 0) = (if bs = s then 1 else 0)
    have hiff : pullBits π bs = pullBits π s ↔ bs = s :=
      ⟨fun h => pullBits_inj π πInv hRL h, fun h => h ▸ rfl⟩
    simp [hiff]
  · rfl

theorem applyQGate_mapQGate {a b : Nat} (π : Fin a → Fin b) (hπ : Function.Injective π)
    (g : QGate a) (st : QState a) :
    applyQGate (mapQGate π hπ g) (pushState π st) = pushState π (applyQGate g st) := by
  cases g with
  | x t =>
    apply QState.ext'
    · intro bs
      show st.amp (pullBits π (bs.flip (π t))) = st.amp ((pullBits π bs).flip t)
      rw [pullBits_flip π hπ]
    · rfl
  | h t =>
    apply QState.ext'
    · intro bs
      simp only [mapQGate, applyQGate, pushState]
      rw [pullBits_set π hπ, pullBits_set π hπ, pullBits_get]
    · rfl
  | cnot c t h =>
    apply QState.ext'
    · intro bs
      simp only [mapQGate, applyQGate, pushState]
      rw [pullBits_get, pullBits_flip π hπ]
    · rfl
  | toffoli c1 c2 t h1 h2 =>
    apply QState.ext'
    · intro bs
      simp only [mapQGate, applyQGate, pushState]
      rw [pullBits_get, pullBits_get, pullBits_flip π hπ]
    · rfl

theorem evalQGates_mapQGate {a b : Nat} (π : Fin a → Fin b) (πInv : Fin b → Fin a)
    (hπ : Function.Injective π) (hRL : ∀ j, π (πInv j) = j)
    (gs : List (QGate a)) (s : Bits b) :
    evalQGates (gs.map (mapQGate π hπ)) (basisState s) =
      pushState π (evalQGates gs (basisState (pullBits π s))) := by
  have hgen : ∀ (l : List (QGate a)) (st : QState a),
      evalQGates (l.map (mapQGate π hπ)) (pushState π st) = pushState π (evalQGates l st) := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons g rest ih =>
      intro st
      simp only [List.map_cons, evalQGates_cons]
      rw [applyQGate_mapQGate π hπ g st, ih]
  rw [← pushState_basisState π πInv hRL s, hgen]

theorem acceptWeight_pushState {a b : Nat} (π : Fin a → Fin b) (πInv : Fin b → Fin a)
    (hLR : ∀ i, πInv (π i) = i) (hRL : ∀ j, π (πInv j) = j)
    (st : QState a) (out : Fin a) :
    acceptWeight (pushState π st) (π out) = acceptWeight st out := by
  unfold acceptWeight pushState
  let f : Bits a → Nat := fun cs => if cs.get out then (st.amp cs).natAbs ^ 2 else 0
  have h1 : sumOver b (fun bs => if bs.get (π out) then (st.amp (pullBits π bs)).natAbs ^ 2 else 0) =
      sumOver b (fun bs => f (pullBits π bs)) := by
    apply sumOver_congr; intro bs; dsimp only [f]; rw [pullBits_get]
  rw [h1]
  calc sumOver b (fun bs => f (pullBits π bs))
      = sumOver b (fun bs => sumOver a (fun cs => if pullBits π bs = cs then f (pullBits π bs) else 0)) := by
          apply sumOver_congr; intro bs; rw [sumOver_ite_eq_val]
    _ = sumOver b (fun bs => sumOver a (fun cs => if pullBits π bs = cs then f cs else 0)) := by
          apply sumOver_congr; intro bs; apply sumOver_congr; intro cs
          by_cases h : pullBits π bs = cs
          · rw [h]
          · simp [h]
    _ = sumOver a (fun cs => sumOver b (fun bs => if pullBits π bs = cs then f cs else 0)) :=
          sumOver_swap b a _
    _ = sumOver a (fun cs => sumOver b (fun bs => if pullBits πInv cs = bs then f cs else 0)) := by
          apply sumOver_congr; intro cs; apply sumOver_congr; intro bs
          have hiff : pullBits π bs = cs ↔ pullBits πInv cs = bs := by
            constructor
            · intro h; subst h; rw [pullBits_comp_inv π πInv hRL]
            · intro h; subst h; rw [pullBits_comp_inv πInv π hLR]
          simp [hiff]
    _ = sumOver a f := by
          apply sumOver_congr; intro cs; rw [sumOver_ite_eq_val]

theorem bits_get_padZeros_local {m : Nat} (x : Bits m) :
    ∀ (k : Nat) (i : Fin (m + k)),
      (x.padZeros k).get i = if h : i.val < k then false else x.get ⟨i.val - k, by omega⟩
  | 0, ⟨i, hi⟩ => by simp [Bits.padZeros]
  | k + 1, ⟨0, _⟩ => rfl
  | k + 1, ⟨i + 1, hi⟩ => by
    show (x.padZeros k).get ⟨i, by omega⟩ = _
    rw [bits_get_padZeros_local x k ⟨i, by omega⟩]
    dsimp only []
    by_cases h : i < k
    · rw [dite_eq_left h, dite_eq_left (by omega)]
    · rw [dite_eq_right h, dite_eq_right (by omega)]
      congr 1; apply Fin.ext; dsimp; omega

theorem bits_get_ofList_local : ∀ (x : List Bool) (i : Fin x.length),
    (Bits.ofList x).get i = x[i.val]
  | [], i => Fin.elim0 i
  | _ :: _, ⟨0, _⟩ => rfl
  | _ :: xs, ⟨i + 1, hi⟩ => bits_get_ofList_local xs ⟨i, Nat.lt_of_succ_lt_succ hi⟩

theorem envOf_pullBits_padZeros_ofList (x : List Bool) :
    let n := x.length
    let s0 := pullBits (ffWireMap n) ((Bits.ofList x).padZeros (ffTotalWires n - n))
    (∀ i, i < n → envOf s0 i = asgOfList x i) ∧
    (∀ i, n ≤ i → envOf s0 i = false) := by
  intro n s0
  have hge := ffTotalWires_ge_n n
  constructor
  · intro i hi
    have hlt : i < ffTotalWires n := by omega
    simp only [envOf, dite_eq_left hlt, s0, pullBits_get, ffWireMap, dite_eq_left hi,
      bits_get_padZeros_local, asgOfList]
    have hnot : ¬ ((ffTotalWires n - n) + i < ffTotalWires n - n) := by omega
    rw [dite_eq_right hnot, bits_get_ofList_local, dite_eq_left hi]
    simp only [Nat.add_sub_cancel_left]
  · intro i hi
    by_cases hlt : i < ffTotalWires n
    · simp only [envOf, dite_eq_left hlt, s0, pullBits_get, ffWireMap]
      have hnot : ¬ (i < n) := by omega
      rw [dite_eq_right hnot, bits_get_padZeros_local]
      have hlt2 : i - n < ffTotalWires n - n := by omega
      rw [dite_eq_left hlt2]
    · simp only [envOf, dite_eq_right hlt]

/-! ### `CReal → Nat` Conversion of `roundOracle_factoring_ge` -/

theorem nat_le_of_creal_le {a b : Nat}
    (h : (letI := Semiring.natCast (α := CReal); (a : CReal) ≤ (b : CReal))) : a ≤ b := by
  letI := Semiring.natCast (α := CReal)
  by_contra hlt
  have hba : b < a := by omega
  obtain ⟨d, hd⟩ : ∃ d, a = b + (d + 1) := ⟨a - b - 1, by omega⟩
  have hpos : (0 : CReal) < ((d + 1 : Nat) : CReal) :=
    OrderedRing.pos_natCast_of_pos _ (Nat.succ_pos d)
  have h1 : (a : CReal) = (b : CReal) + ((d + 1 : Nat) : CReal) := by
    rw [hd, Semiring.natCast_add]
  rw [h1] at h
  have h2 : ((d + 1 : Nat) : CReal) ≤ (0 : CReal) := by grind
  exact absurd (Std.lt_of_lt_of_le hpos h2) (Std.lt_irrefl (a := _))

theorem roundOracle_factoring_nat {n M m1 m2 : Nat}
    (hNeq : M = m1 * m2) (hm1 : 3 ≤ m1) (hm2 : 3 ≤ m2) (hcop : Nat.Coprime m1 m2)
    (hMn : M < 2 ^ (n / 2)) :
    (6 * (n + 4) - 1) * 2 ^ countH (roundOracleCircuit n) ≤
      6 * (n + 4) * sumOver (roundOracleWires n) (fun ω =>
        if OracleHit M n (n + 4) (2 * n + 11) ω then
          ((roundOracleState M n).amp ω).natAbs ^ 2 else 0) := by
  letI := Semiring.natCast (α := CReal)
  have hge := roundOracle_factoring_ge hNeq hm1 hm2 hcop hMn
  have hns := (roundOracleState_normSq M n).2
  set D : Nat := 6 * (n + 4)
  set P : Nat := 2 ^ countH (roundOracleCircuit n)
  set G : Nat := sumOver (roundOracleWires n) (fun ω =>
    if OracleHit M n (n + 4) (2 * n + 11) ω then
      ((roundOracleState M n).amp ω).natAbs ^ 2 else 0)
  rw [hns] at hge
  have hDpos : (0 : CReal) < (D : CReal) := OrderedRing.pos_natCast_of_pos _ (by omega)
  have hPpos : (0 : CReal) < (P : CReal) := OrderedRing.pos_natCast_of_pos _ (Nat.two_pow_pos _)
  have hDne : (D : CReal) ≠ 0 := fun h => by rw [h] at hDpos; exact absurd hDpos (Std.lt_irrefl (a := _))
  have hPne : (P : CReal) ≠ 0 := fun h => by rw [h] at hPpos; exact absurd hPpos (Std.lt_irrefl (a := _))
  have hDP_nn : (0 : CReal) ≤ (D : CReal) * (P : CReal) :=
    Std.le_of_lt (OrderedRing.mul_pos hDpos hPpos)
  have hmul := OrderedRing.mul_le_mul_of_nonneg_right hge hDP_nn
  have hlhs : ((1 : CReal) - 1 / (D : CReal)) * ((D : CReal) * (P : CReal)) =
      (((D - 1) * P : Nat) : CReal) := by
    have hD1 : ((D - 1 : Nat) : CReal) + 1 = (D : CReal) := by
      have h1 : D - 1 + 1 = D := by omega
      calc ((D - 1 : Nat) : CReal) + 1
          = ((D - 1 : Nat) : CReal) + ((1 : Nat) : CReal) := by rw [Semiring.natCast_one]
        _ = ((D - 1 + 1 : Nat) : CReal) := (Semiring.natCast_add _ _).symm
        _ = (D : CReal) := by rw [h1]
    have hinv : (D : CReal)⁻¹ * (D : CReal) = 1 := Field.inv_mul_cancel hDne
    rw [Semiring.natCast_mul, Field.div_eq_mul_inv, Semiring.one_mul]
    grind
  have hrhs : ((G : CReal) / (P : CReal)) * ((D : CReal) * (P : CReal)) =
      ((D * G : Nat) : CReal) := by
    have hinv : (P : CReal)⁻¹ * (P : CReal) = 1 := Field.inv_mul_cancel hPne
    rw [Semiring.natCast_mul, Field.div_eq_mul_inv]
    grind
  rw [hlhs, hrhs] at hmul
  exact nat_le_of_creal_le hmul


/-! ### Circuit-State Invariant `FFInv` & Round-by-Round Transitions -/

/-- Circuit-state invariant at the start of round `s` (`0 ≤ s ≤ ffR n`). -/
structure FFInv (n N k : Nat) (v : Bool) (s : Nat) (bs : Bits (ffTotalWires n)) (st : RecSplitState) : Prop where
  hNb : val (envOf bs) (ffNb n) (ffW n + 1) = N
  hKb : val (envOf bs) (ffKb n) (ffW n + 1) = k
  hV : envOf bs (ffValid n) = v
  hnodes : ∀ i, i < ffNodes n → val (envOf bs) (ffNode n i) (ffW n + 1) = st.nodes i
  hzero_ch : ∀ i, 2 * st.splits + 1 ≤ i → i < ffNodes n →
    ∀ j, j < ffW n + 1 → envOf bs (ffNode n i + j) = false
  hsplits : st.splits ≤ ffW n - 1
  hohCur : ∀ j, j < ffW n → envOf bs (ffOh n s + j) = decide (j = st.splits)
  hohFut : ∀ t, s < t → t ≤ ffR n → ∀ j, j < ffW n → envOf bs (ffOh n t + j) = false
  hdoFut : ∀ t, s ≤ t → t < ffR n → envOf bs (ffDoSplit n t) = false
  hdFut : ∀ t, s ≤ t → t < ffR n → ∀ j, j < ffW n + 1 → envOf bs (ffDReg n t + j) = false
  hscratch : ∀ i, ffQTmp n ≤ i → i < ffRfBase n → envOf bs i = false
  hrfFut : ∀ t, s ≤ t → t < ffR n → ∀ j, j < totalCopies n → envOf bs (ffRf n t + j) = false
  hqFut : ∀ t, s ≤ t → t < ffR n → ∀ j, j < roundOracleWires n → envOf bs (ffQBlock n t + j) = false
  hwork : ∀ i, ffExtWork n ≤ i → i < ffTotalWires n → envOf bs i = false
  hnodes_le : ∀ i, i < ffNodes n → st.nodes i ≤ 2 ^ ffW n

private theorem val_zero_of_false (σ : Asg) (b : Nat) : ∀ m,
    (∀ j, j < m → σ (b + j) = false) → val σ b m = 0
  | 0, _ => rfl
  | m + 1, h => by
    have h0 : σ b = false := by simpa using h 0 (Nat.zero_lt_succ m)
    simp only [val, h0]
    rw [val_zero_of_false σ (b + 1) m (fun j hj => by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h (j + 1) (Nat.succ_lt_succ hj))]
    rfl

private theorem val_add_zero_hi (σ : Asg) (b : Nat) : ∀ (m k : Nat),
    (∀ j, m ≤ j → j < m + k → σ (b + j) = false) →
    val σ b (m + k) = val σ b m
  | 0, k, h => by
    simp only [Nat.zero_add, val]
    exact val_zero_of_false σ b k (fun j hj => h j (Nat.zero_le _) (by omega))
  | m + 1, k, h => by
    have hEq : m + 1 + k = (m + k) + 1 := by omega
    rw [hEq]
    simp only [val]
    congr 1
    rw [val_add_zero_hi σ (b + 1) m k (fun j hj1 hj2 => by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h (j + 1) (by omega) (by omega))]

private theorem run_untouched_of_touch {P : Nat → Prop} : ∀ (L : List AG),
    Touch P L → ∀ (σ : Asg) (i : Nat), ¬ P i → run L σ i = σ i
  | [], _, _, _, _ => rfl
  | g :: L, ht, σ, i, hi => by
    have hg := ht g List.mem_cons_self
    have hrest : Touch P L := fun g' hg' => ht g' (List.mem_cons_of_mem _ hg')
    show run L (g.step σ) i = σ i
    rw [run_untouched_of_touch L hrest (g.step σ) i hi]
    cases g with
    | x t =>
      have hne : i ≠ t := fun h => hi (h ▸ hg)
      simp [AG.step, hne]
    | cx c t =>
      have hne : i ≠ t := fun h => hi (h ▸ hg.2)
      simp [AG.step, hne]
    | ccx a b t =>
      have hne : i ≠ t := fun h => hi (h ▸ hg.2.2)
      simp [AG.step, hne]

theorem ffPrefix_inv (x : List Bool) (hn : 6 ≤ x.length) :
    let n := x.length
    let s0 := pullBits (ffWireMap n) ((Bits.ofList x).padZeros (ffTotalWires n - n))
    let bs1 := forward (compile (ffTotalWires n) (ffPrefixAG n)) s0
    (∀ N k, x = pairBits N k → FFInv n N k true 0 bs1 (recSplitInit N)) ∧
    (parsePairBits x = none → FFInv n 0 0 false 0 bs1 (recSplitInit 0)) := by
  intro n s0 bs1
  have ⟨hs0_in, hs0_hi⟩ := envOf_pullBits_padZeros_ofList x
  have hrun : envOf bs1 = run (ffPrefixAG n) (envOf s0) :=
    envOf_forward_compile (ffPrefixAG n) (ffPrefixAG_touch n) (ffPrefixAG_valid n) s0
  -- Decompose ffPrefixAG = parsePairG ++ copyG ++ [AG.x (ffOhBase n)]
  set σ0 := envOf s0
  set σ1 := run (parsePairG n (ffNb n) (ffKb n) (ffValid n) (ffSubWork n)) σ0
  set σ2 := run (copyG (ffNb n) (ffNodesBase n) (ffW n + 1)) σ1
  set σ3 := run [AG.x (ffOhBase n)] σ2
  have hσ3 : envOf bs1 = σ3 := by
    rw [hrun]; simp only [ffPrefixAG, run_append]; rfl
  have hNb : ffNb n = n := rfl
  have hKb : ffNb n + (n + 5) = ffKb n := rfl
  have hV : ffKb n + (n + 5) = ffValid n := rfl
  have hNodes : ffValid n + 1 = ffNodesBase n := rfl
  have hOh : ffNodesBase n + ffNodes n * (ffW n + 1) = ffOhBase n := rfl
  have hOh_Do : ffOhBase n + (ffR n + 1) * ffW n = ffDoSplitBase n := rfl
  have hDo_D : ffDoSplitBase n + ffR n = ffDRegBase n := rfl
  have hD_Q : ffDRegBase n + ffR n * (ffW n + 1) = ffQTmp n := rfl
  have hQ_Rf : ffQTmp n ≤ ffRfBase n := by
    unfold ffRfBase ffOutWire ffFinalZero ffAccBase ffFireBit ffZBit; omega
  have hRf_QB : ffRfBase n + ffR n * totalCopies n = ffQBlockBase n := rfl
  have hQB_Ext : ffQBlockBase n + ffR n * roundOracleWires n = ffExtWork n := rfl
  have hExt_Sub : ffExtWork n + extractWorkSize n = ffSubWork n := rfl
  have hSub_Tot : ffSubWork n + ffSubSize n = ffTotalWires n := rfl
  have hps_le : parsePairSize n ≤ ffSubSize n := Nat.le_max_left _ _
  have hV_sub : ffValid n + 1 ≤ ffSubWork n := by
    unfold ffSubWork ffExtWork ffQBlockBase ffRfBase ffOutWire ffFinalZero ffAccBase
      ffFireBit ffZBit ffQTmp ffDRegBase ffDoSplitBase ffOhBase ffNodesBase; omega
  have hp_spec := parsePairG_spec x (ffNb n) (ffKb n) (ffValid n) (ffSubWork n)
    (by omega) (by omega) (by omega) (by omega)
    (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    (Or.inr (by omega)) (Or.inr (by omega))
    σ0 hs0_in (hs0_hi _ (by omega))
    (fun i hi1 _ => hs0_hi i (by omega))
    (fun i hi1 _ => hs0_hi i (by omega))
    (fun i hi1 _ => hs0_hi i (by omega))
  -- Any wire untouched by parsePairG remains equal to σ0 (= false for wires ≥ n)
  have hσ1_untouched : ∀ i, ¬ (i < n) → ¬ (ffNb n ≤ i ∧ i < ffNb n + n) →
      ¬ (ffKb n ≤ i ∧ i < ffKb n + n) → i ≠ ffValid n →
      ¬ (ffSubWork n ≤ i ∧ i < ffSubWork n + parsePairSize n) → σ1 i = σ0 i := by
    intro i h1 h2 h3 h4 h5
    dsimp only [σ1]
    exact run_untouched_of_touch (parsePairG n (ffNb n) (ffKb n) (ffValid n) (ffSubWork n))
      (parsePairG_touch n (ffNb n) (ffKb n) (ffValid n) (ffSubWork n)) σ0 i
      (fun h => by
        rcases h with h | h | h | h | h
        · exact h1 h
        · exact h2 h
        · exact h3 h
        · exact h4 h
        · exact h5 h)
  -- Helper: wires in [ffNodesBase n, ffTotalWires n) are all false in σ1
  have hσ1_ge_nodes : ∀ i, ffNodesBase n ≤ i → i < ffTotalWires n → σ1 i = false := by
    intro i hi1 hi2
    by_cases hsub : ffSubWork n ≤ i ∧ i < ffSubWork n + parsePairSize n
    · exact hp_spec.2.1 i hsub.1 hsub.2
    · rw [hσ1_untouched i (by omega) (by omega) (by omega) (by omega) hsub]
      exact hs0_hi i (by omega)
  -- copyG_spec on σ1
  have hσ2_eq : ∀ i, σ2 i = if ffNodesBase n ≤ i ∧ i < ffNodesBase n + (ffW n + 1) then
      σ1 i ^^ σ1 (ffNb n + (i - ffNodesBase n)) else σ1 i :=
    fun i => copyG_spec (ffNb n) (ffNodesBase n) (ffW n + 1)
      (Or.inl (by unfold ffNodesBase ffValid ffKb; dsimp only [ffW]; omega)) σ1 i
  have hσ3_eq : ∀ i, σ3 i = if i = ffOhBase n then !σ2 i else σ2 i := by
    intro i; simp [σ3, run, AG.step]
  -- Common builder given parsed values (N, k, v)
  have hbuild : ∀ (N k : Nat) (v : Bool),
      σ1 (ffValid n) = v →
      val σ1 (ffNb n) (ffW n + 1) = N →
      val σ1 (ffKb n) (ffW n + 1) = k →
      N ≤ 2 ^ ffW n →
      FFInv n N k v 0 bs1 (recSplitInit N) := by
    intro N k v hv1 hN1 hK1 hNle
    have hNodes0_lt : ffNodesBase n + (ffW n + 1) ≤ ffOhBase n := by
      have := ffNode_end_le n 0 (by dsimp only [ffR]; omega)
      unfold ffNode at this; simpa using this
    have hOh0_lt : ffOhBase n < ffTotalWires n := by
      unfold ffTotalWires ffSubWork ffExtWork ffQBlockBase ffRfBase ffOutWire ffFinalZero ffAccBase
        ffFireBit ffZBit ffQTmp ffDRegBase ffDoSplitBase ffSubSize parsePairSize; omega
    have hσ3_ge_oh : ∀ i, ffOhBase n < i → i < ffTotalWires n → σ3 i = false := by
      intro i hi1 hi2
      rw [hσ3_eq i, ite_eq_right (by omega), hσ2_eq i, ite_eq_right (by omega)]
      exact hσ1_ge_nodes i (by omega) hi2
    have hσ3_lt_nodes : ∀ i, i < ffNodesBase n → σ3 i = σ1 i := by
      intro i hi
      rw [hσ3_eq i, ite_eq_right (by omega), hσ2_eq i, ite_eq_right (by omega)]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hσ3]; rw [val_congr (fun j hj1 hj2 => hσ3_lt_nodes j (by dsimp only [ffW] at hj2; omega))]; exact hN1
    · rw [hσ3]; rw [val_congr (fun j hj1 hj2 => hσ3_lt_nodes j (by dsimp only [ffW] at hj2; omega))]; exact hK1
    · rw [hσ3, hσ3_lt_nodes (ffValid n) (by omega)]; exact hv1
    · intro i hi
      rw [hσ3]
      by_cases hi0 : i = 0
      · subst hi0
        have hcongr : ∀ j, ffNode n 0 ≤ j → j < ffNode n 0 + (ffW n + 1) →
            σ3 j = σ1 (ffNb n + (j - ffNodesBase n)) := by
          intro j hj1 hj2
          unfold ffNode at hj1 hj2; simp only [Nat.zero_mul, Nat.add_zero] at hj1 hj2
          rw [hσ3_eq j, ite_eq_right (by omega), hσ2_eq j, ite_eq_left ⟨hj1, hj2⟩,
              hσ1_ge_nodes j hj1 (by omega), Bool.false_xor]
        have hval : val σ3 (ffNode n 0) (ffW n + 1) = val σ1 (ffNb n) (ffW n + 1) := by
          have hgen : ∀ (m a b : Nat), (∀ j, j < m → σ3 (a + j) = σ1 (b + j)) → val σ3 a m = val σ1 b m := by
            intro m; induction m with
            | zero => intros; rfl
            | succ m ih =>
              intro a b hab
              simp only [val, show σ3 a = σ1 b by simpa using hab 0 (Nat.zero_lt_succ m)]
              rw [ih (a + 1) (b + 1) (fun j hj => by
                simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hab (j + 1) (Nat.succ_lt_succ hj))]
          apply hgen
          intro j hj
          have := hcongr (ffNode n 0 + j) (by omega) (by omega)
          unfold ffNode at this ⊢; simp only [Nat.zero_mul, Nat.add_zero] at this ⊢
          simpa [Nat.add_sub_cancel_left] using this
        rw [hval, hN1]; rfl
      · have hge1 : ffNodesBase n + (ffW n + 1) ≤ ffNode n i := by
          unfold ffNode
          have : 1 * (ffW n + 1) ≤ i * (ffW n + 1) := Nat.mul_le_mul_right _ (by omega)
          omega
        have hlt_oh : ffNode n i + (ffW n + 1) ≤ ffOhBase n := by
          have h1 : (i + 1) * (ffW n + 1) ≤ ffNodes n * (ffW n + 1) := Nat.mul_le_mul_right _ (by omega)
          have h2 : i * (ffW n + 1) + (ffW n + 1) ≤ ffNodes n * (ffW n + 1) := by
            simpa [Nat.add_mul, Nat.one_mul] using h1
          unfold ffNode; omega
        have hz : val σ3 (ffNode n i) (ffW n + 1) = 0 := by
          apply val_zero_of_false; intro j hj
          rw [hσ3_eq _, ite_eq_right (by omega), hσ2_eq _, ite_eq_right (by omega)]
          exact hσ1_ge_nodes _ (by omega) (by omega)
        rw [hz]; simp [recSplitInit, hi0]
    · intro i hi1 hi2 j hj
      rw [hσ3]
      simp only [recSplitInit] at hi1
      have hge1 : ffNodesBase n + (ffW n + 1) ≤ ffNode n i := by
        unfold ffNode
        have : 1 * (ffW n + 1) ≤ i * (ffW n + 1) := Nat.mul_le_mul_right _ (by omega)
        omega
      have hlt_oh : ffNode n i + (ffW n + 1) ≤ ffOhBase n := by
        have h1 : (i + 1) * (ffW n + 1) ≤ ffNodes n * (ffW n + 1) := Nat.mul_le_mul_right _ (by omega)
        have h2 : i * (ffW n + 1) + (ffW n + 1) ≤ ffNodes n * (ffW n + 1) := by
          simpa [Nat.add_mul, Nat.one_mul] using h1
        unfold ffNode; omega
      rw [hσ3_eq _, ite_eq_right (by omega), hσ2_eq _, ite_eq_right (by omega)]
      exact hσ1_ge_nodes _ (by omega) (by omega)
    · simp [recSplitInit]
    · intro j hj
      rw [hσ3]; unfold ffOh; simp only [Nat.zero_mul, Nat.add_zero, recSplitInit]
      by_cases hj0 : j = 0
      · subst hj0
        rw [Nat.add_zero, hσ3_eq _, ite_eq_left rfl, hσ2_eq _, ite_eq_right (by omega),
            hσ1_ge_nodes _ (by omega) hOh0_lt]; rfl
      · have hlt_tot : ffOhBase n + j < ffTotalWires n := by
          have := ffOh_end_le n 0 (by omega)
          unfold ffOh at this; simp only [Nat.zero_mul, Nat.add_zero] at this
          unfold ffTotalWires ffSubWork ffExtWork ffQBlockBase ffRfBase ffOutWire ffFinalZero
            ffAccBase ffFireBit ffZBit ffQTmp ffDRegBase; omega
        rw [hσ3_ge_oh _ (by omega) hlt_tot]; simp [hj0]
    · intro t ht1 ht2 j hj
      rw [hσ3]
      have hgt : ffOhBase n < ffOh n t + j := by
        unfold ffOh
        have h1 : 1 * ffW n ≤ t * ffW n := Nat.mul_le_mul_right _ (by omega)
        have h2 : 1 ≤ ffW n := by dsimp only [ffW]; omega
        omega
      have hlt : ffOh n t + j < ffTotalWires n := by
        have := ffOh_end_le n t ht2
        unfold ffTotalWires ffSubWork ffExtWork ffQBlockBase ffRfBase ffOutWire ffFinalZero
          ffAccBase ffFireBit ffZBit ffQTmp ffDRegBase; omega
      exact hσ3_ge_oh _ hgt hlt
    · intro t _ ht2
      rw [hσ3]
      have hlt : ffDoSplit n t < ffTotalWires n := by
        unfold ffDoSplit ffTotalWires ffSubWork ffExtWork ffQBlockBase ffRfBase ffOutWire
          ffFinalZero ffAccBase ffFireBit ffZBit ffQTmp ffDRegBase; omega
      have hgt : ffOhBase n < ffDoSplit n t := by
        have h1 := ffOh_end_le n 0 (by dsimp only [ffR]; omega)
        unfold ffOh at h1
        have h2 : 1 ≤ ffW n := by dsimp only [ffW]; omega
        unfold ffDoSplit; omega
      exact hσ3_ge_oh _ hgt hlt
    · intro t _ ht2 j hj
      rw [hσ3]
      have h1 := ffDReg_end_le n t ht2
      have hgt : ffOhBase n < ffDReg n t + j := by
        unfold ffDReg ffDRegBase ffDoSplitBase; dsimp only [ffR, ffW]; omega
      have hlt : ffDReg n t + j < ffTotalWires n := by
        unfold ffTotalWires ffSubWork ffExtWork ffQBlockBase ffRfBase ffOutWire ffFinalZero
          ffAccBase ffFireBit ffZBit; omega
      exact hσ3_ge_oh _ hgt hlt
    · intro i hi1 hi2
      rw [hσ3]
      have hgt : ffOhBase n < i := by
        unfold ffQTmp ffDRegBase ffDoSplitBase at hi1; dsimp only [ffR, ffW] at hi1; omega
      have hlt : i < ffTotalWires n := by
        unfold ffTotalWires ffSubWork ffExtWork ffQBlockBase; omega
      exact hσ3_ge_oh _ hgt hlt
    · intro t _ ht2 j hj
      rw [hσ3]
      have h1 := ffRf_end_le n t ht2
      have hgt : ffOhBase n < ffRf n t + j := by
        unfold ffRf ffRfBase ffOutWire ffFinalZero ffAccBase ffFireBit ffZBit ffQTmp
          ffDRegBase ffDoSplitBase; dsimp only [ffR, ffW]; omega
      have hlt : ffRf n t + j < ffTotalWires n := by
        unfold ffTotalWires ffSubWork ffExtWork; omega
      exact hσ3_ge_oh _ hgt hlt
    · intro t _ ht2 j hj
      rw [hσ3]
      have h1 := ffQBlock_le n t ht2
      have hgt : ffOhBase n < ffQBlock n t + j := by
        unfold ffQBlock ffQBlockBase ffRfBase ffOutWire ffFinalZero ffAccBase ffFireBit ffZBit
          ffQTmp ffDRegBase ffDoSplitBase; dsimp only [ffR, ffW]; omega
      exact hσ3_ge_oh _ hgt (by omega)
    · intro i hi1 hi2
      rw [hσ3]
      have hgt : ffOhBase n < i := by
        unfold ffExtWork ffQBlockBase ffRfBase ffOutWire ffFinalZero ffAccBase ffFireBit ffZBit
          ffQTmp ffDRegBase ffDoSplitBase at hi1; dsimp only [ffR, ffW] at hi1; omega
      exact hσ3_ge_oh _ hgt hi2
    · intro i _
      simp only [recSplitInit]
      split
      · exact hNle
      · exact Nat.zero_le _
  constructor
  · intro N k hpair
    have ⟨hv1, hN1_n, hK1_n⟩ := hp_spec.2.2.1 N k hpair
    have ⟨hNbnd, _⟩ := pairBits_bounds hpair
    have hNle : N ≤ 2 ^ ffW n :=
      Nat.le_trans (Nat.le_of_lt hNbnd) (Nat.pow_le_pow_right (by decide) (by dsimp only [ffW]; omega))
    have hN1 : val σ1 (ffNb n) (ffW n + 1) = N := by
      have hhi : ∀ j, n ≤ j → j < n + 5 → σ1 (ffNb n + j) = false := by
        intro j hj1 hj2
        rw [hσ1_untouched _ (by omega) (by omega) (by omega) (by omega)
          (by omega)]
        exact hs0_hi _ (by omega)
      have := val_add_zero_hi σ1 (ffNb n) n 5 hhi
      dsimp only [ffW]; rw [this, hN1_n]
    have hK1 : val σ1 (ffKb n) (ffW n + 1) = k := by
      have hhi : ∀ j, n ≤ j → j < n + 5 → σ1 (ffKb n + j) = false := by
        intro j hj1 hj2
        rw [hσ1_untouched _ (by omega) (by omega) (by omega) (by omega)
          (by omega)]
        exact hs0_hi _ (by omega)
      have := val_add_zero_hi σ1 (ffKb n) n 5 hhi
      dsimp only [ffW]; rw [this, hK1_n]
    exact hbuild N k true hv1 hN1 hK1 hNle
  · intro hnone
    have hσ1_id : σ1 = σ0 := hp_spec.2.2.2 hnone
    have hv1 : σ1 (ffValid n) = false := by rw [hσ1_id]; exact hs0_hi _ (by omega)
    have hN1 : val σ1 (ffNb n) (ffW n + 1) = 0 := by
      rw [hσ1_id]; exact val_zero_of_false σ0 (ffNb n) (ffW n + 1) (fun j _ => hs0_hi _ (by omega))
    have hK1 : val σ1 (ffKb n) (ffW n + 1) = 0 := by
      rw [hσ1_id]; exact val_zero_of_false σ0 (ffKb n) (ffW n + 1) (fun j _ => hs0_hi _ (by omega))
    exact hbuild 0 0 false hv1 hN1 hK1 (Nat.zero_le _)


/-- One round transition: `ffRoundPreAG` loads `roundOracleInitBits (st.nodes s) n`,
    and for every measurement outcome `ω`, `ffRoundPostAG` advances `FFInv` from `s` to `s + 1`
    with `recSplitStep (n + 4) (2 * n + 11) s (pickWitness (st.nodes s) n ω) st`. -/
theorem ffRound_step (n N k : Nat) (v : Bool) (s : Nat) (hn : 6 ≤ n) (hs : s < ffR n)
    (bs : Bits (ffTotalWires n)) (st : RecSplitState) (hinv : FFInv n N k v s bs st) :
    let bs1 := forward (compile (ffTotalWires n) (ffRoundPreAG n s)) bs
    sliceBits (ffQBlock n s) (roundOracleWires n) (ffQBlock_le n s hs) bs1 =
      roundOracleInitBits (st.nodes s) n ∧
    ∀ ω : Bits (roundOracleWires n),
      let bs2 := writeSlice (ffQBlock n s) (ffQBlock_le n s hs) bs1 ω
      let bs3 := forward (compile (ffTotalWires n) (ffRoundPostAG n s)) bs2
      FFInv n N k v (s + 1) bs3
        (recSplitStep (n + 4) (2 * n + 11) s (pickWitness (st.nodes s) n ω) st) := by
  intro bs1
  have hQle := ffQBlock_le n s hs
  have hQend := ffQBlock_end_le n s hs
  have hNend := ffNode_end_le n s hs
  have hOh0 := ffOh_end_le n s (by omega)
  have hOh1 := ffOh_end_le n (s + 1) (by omega)
  have hDend := ffDReg_end_le n s hs
  have hRend := ffRf_end_le n s hs
  have hOrd1 : ffNodesBase n + ffNodes n * (ffW n + 1) = ffOhBase n := rfl
  have hOrd2 : ffOhBase n ≤ ffDoSplitBase n := by unfold ffDoSplitBase; omega
  have hOrd2b : ffDoSplitBase n ≤ ffDoSplit n s := by unfold ffDoSplit; omega
  have hOrd3 : ffDoSplit n s + 1 ≤ ffDRegBase n := by unfold ffDoSplit ffDRegBase; omega
  have hOrd4 : ffDRegBase n ≤ ffQTmp n := by unfold ffQTmp; omega
  have hOrd5 : ffQTmp n + (ffW n + 1) = ffZBit n := rfl
  have hOrd6 : ffZBit n + 1 = ffFireBit n := rfl
  have hOrd7 : ffFireBit n + 1 ≤ ffRfBase n := by
    unfold ffRfBase ffOutWire ffFinalZero ffAccBase; omega
  have hOrd8 : ffRfBase n ≤ ffQBlockBase n := by unfold ffQBlockBase; omega
  have hOrd9 : ffQBlockBase n ≤ ffQBlock n s := by unfold ffQBlock; omega
  have hOrd10 : ffExtWork n + extractWorkSize n = ffSubWork n := rfl
  have hOrd11 : ffSubWork n + ffSubSize n = ffTotalWires n := rfl
  have hrun1 : envOf bs1 = run (ffRoundPreAG n s) (envOf bs) :=
    envOf_forward_compile (ffRoundPreAG n s) (ffRoundPreAG_touch_lt n s hs) (ffRoundPreAG_valid n s hs) bs
  have hs_nodes : s < ffNodes n := by unfold ffR ffNodes at *; omega
  have hM : val (envOf bs) (ffNode n s) (n + 5) = st.nodes s := hinv.hnodes s hs_nodes
  have hq0 : ∀ j, ffQBlock n s ≤ j → j < ffQBlock n s + roundOracleWires n → envOf bs j = false := by
    intro j hj1 hj2
    have := hinv.hqFut s (Nat.le_refl s) hs (j - ffQBlock n s) (by omega)
    rwa [Nat.add_sub_cancel' hj1] at this
  have hload := loadRoundOracleG_spec (ffNode n s) (ffQBlock n s) n
    (Or.inl (by
      have hNend' : ffNode n s + (n + 5) ≤ ffOhBase n := by dsimp only [ffW] at hNend; exact hNend
      omega)) (envOf bs) (st.nodes s) hM hq0
  have hslice : sliceBits (ffQBlock n s) (roundOracleWires n) hQle bs1 =
      roundOracleInitBits (st.nodes s) n := by
    apply bits_ext_get; intro j
    rw [sliceBits_get]
    have h1 : envOf bs1 (ffQBlock n s + j.val) = bs1.get ⟨ffQBlock n s + j.val, by omega⟩ := by
      simp [envOf, show ffQBlock n s + j.val < ffTotalWires n by omega]
    rw [← h1, hrun1]
    exact hload.1 j
  refine ⟨hslice, ?_⟩
  intro ω bs2 bs3
  -- Characterize envOf bs2
  have hbs2_in : ∀ j : Fin (roundOracleWires n), envOf bs2 (ffQBlock n s + j.val) = ω.get j := by
    intro j
    have hlt : ffQBlock n s + j.val < ffTotalWires n := by omega
    simp only [envOf, dite_eq_left hlt, bs2]
    exact writeSlice_get_in (ffQBlock n s) (roundOracleWires n) hQle bs1 ω j
  have hbs2_out : ∀ i, (i < ffQBlock n s ∨ ffQBlock n s + roundOracleWires n ≤ i) →
      envOf bs2 i = envOf bs i := by
    intro i hi
    by_cases hlt : i < ffTotalWires n
    · have h1 : envOf bs2 i = bs2.get ⟨i, hlt⟩ := by simp [envOf, hlt]
      have h2 : bs2.get ⟨i, hlt⟩ = bs1.get ⟨i, hlt⟩ :=
        writeSlice_get_out (ffQBlock n s) (roundOracleWires n) hQle bs1 ω ⟨i, hlt⟩ hi
      have h3 : bs1.get ⟨i, hlt⟩ = envOf bs1 i := by simp [envOf, hlt]
      rw [h1, h2, h3, hrun1]
      exact hload.2 i hi
    · simp [envOf, hlt]
  -- Decompose ffRoundPostAG = extractDivisorG ++ bfsStepDivG
  set σ2 := envOf bs2
  set σext := run (extractDivisorG (ffNode n s) (ffQBlock n s) (ffDReg n s) (ffRf n s) n (ffExtWork n)) σ2
  set σ3 := run (bfsStepDivG (ffNodesBase n) (ffDReg n s) (ffQTmp n) (ffZBit n) (ffFireBit n)
    (ffDoSplit n s) (ffOh n s) (ffOh n (s + 1)) (ffSubWork n) (ffW n) s) σext
  have hrun3 : envOf bs3 = σ3 := by
    rw [envOf_forward_compile (ffRoundPostAG n s) (ffRoundPostAG_touch_lt n s hs) (ffRoundPostAG_valid n s hs) bs2]
    simp only [ffRoundPostAG, run_append]; rfl
  -- Apply extractDivisorG_spec on σ2
  have hM2 : val σ2 (ffNode n s) (n + 5) = st.nodes s := by
    have hNend' : ffNode n s + (n + 5) ≤ ffOhBase n := by dsimp only [ffW] at hNend; exact hNend
    have heq : val σ2 (ffNode n s) (n + 5) = val (envOf bs) (ffNode n s) (n + 5) :=
      val_congr (fun j hj1 hj2 => hbs2_out j (Or.inl (by omega)))
    rw [heq]; exact hM
  have hMw2 : val σ2 (ffNode n s) (n + 5) ≤ 2 ^ (n + 4) := by
    rw [hM2]; exact hinv.hnodes_le s hs_nodes
  have hout0_2 : val σ2 (ffDReg n s) (n + 5) = 0 := by
    apply val_zero_of_false; intro j hj
    rw [hbs2_out _ (Or.inl (by dsimp only [ffW] at hDend; omega))]
    exact hinv.hdFut s (Nat.le_refl s) hs j (by dsimp only [ffW]; omega)
  have hNend' : ffNode n s + (n + 5) ≤ ffOhBase n := by dsimp only [ffW] at hNend; exact hNend
  have hDend' : ffDReg n s + (n + 5) ≤ ffQTmp n := by dsimp only [ffW] at hDend; exact hDend
  have hD_ge0 : ffDRegBase n ≤ ffDReg n s := by unfold ffDReg; omega
  have hRf_ge0 : ffRfBase n ≤ ffRf n s := by unfold ffRf; omega
  have hext := extractDivisorG_spec (ffNode n s) (ffQBlock n s) (ffDReg n s) (ffRf n s) n (ffExtWork n)
    σ2 ω
    (Or.inl (by omega))
    (Or.inl (by omega))
    (Or.inl (by omega))
    (Or.inr (by omega))
    (Or.inl (by omega))
    (Or.inr (by omega))
    (Or.inl (by omega))
    (Or.inr (by omega))
    (Or.inl (by omega))
    (fun i hi1 hi2 => by rw [hbs2_out i (Or.inr (by omega))]; exact hinv.hwork i hi1 (by omega))
    (fun j hj => by rw [hbs2_out _ (Or.inl (by omega))]; exact hinv.hrfFut s (Nat.le_refl s) hs j hj)
    hout0_2 hMw2 hbs2_in
  have hd_eq : val σext (ffDReg n s) (ffW n + 1) = extractDivisor (st.nodes s) n ω := by
    dsimp only [σext, ffW]; rw [hext.2, hM2]
  -- Helper: wires outside [ffDReg n s, ffDReg n s + w + 1) and [ffRf n s, ffRf n s + totalCopies n)
  -- and [ffQBlock n s, ffQBlock n s + roundOracleWires n) equal envOf bs in σext
  have hσext_eq : ∀ i, ¬ (ffDReg n s ≤ i ∧ i < ffDReg n s + (ffW n + 1)) →
      ¬ (ffRf n s ≤ i ∧ i < ffRf n s + totalCopies n) →
      (i < ffQBlock n s ∨ ffQBlock n s + roundOracleWires n ≤ i) →
      σext i = envOf bs i := by
    intro i h1 h2 h3
    dsimp only [σext]
    rw [hext.1 i (by dsimp only [ffW] at h1; exact h1) h2, hbs2_out i h3]
  -- Apply bfsStepDivG_spec on σext
  have hsub_le : max (divQuotSize (ffW n)) (ffW n + 1) ≤ ffSubSize n := by
    have h1 : divQuotSize (ffW n) ≤ ffSubSize n :=
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    have h2 : ffW n + 1 ≤ ffSubSize n := by
      have : ffNodes n ≤ ffSubSize n :=
        Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
      dsimp only [ffW, ffNodes] at *; omega
    exact Nat.max_le.mpr ⟨h1, h2⟩
  have hd_le_pow : val σext (ffDReg n s) (ffW n + 1) ≤ 2 ^ ffW n := by
    rw [hd_eq]; exact extractDivisor_le hn (hinv.hnodes_le s hs_nodes) ω
  have hd_lt : val σext (ffDReg n s) (ffW n + 1) ≠ 0 → s < 2 * st.splits + 1 := by
    intro hne
    by_contra hge
    have hzero_s : st.nodes s = 0 := by
      rw [← hinv.hnodes s hs_nodes]
      exact val_zero_of_false (envOf bs) (ffNode n s) (ffW n + 1)
        (hinv.hzero_ch s (by omega) hs_nodes)
    rw [hd_eq, hzero_s, extractDivisor_zero_of_M_zero hn ω] at hne
    exact hne rfl
  have hbfs := bfsStepDivG_spec (ffNodesBase n) (ffDReg n s) (ffQTmp n) (ffZBit n) (ffFireBit n)
    (ffDoSplit n s) (ffOh n s) (ffOh n (s + 1)) (ffSubWork n) (ffW n) s
    (by dsimp only [ffW]; omega) hs
    (by unfold ffOh ffOhBase ffNodes ffW; omega)
    (by unfold ffOh; rw [Nat.add_mul, Nat.one_mul]; omega)
    (by omega)
    (by omega)
    (by omega) (by omega) (by omega) (by omega)
    σext st
    (fun i hi => by
      have hi' : i < ffNodes n := by unfold ffNodes ffW at *; omega
      have hi_end : ffNode n i + (ffW n + 1) ≤ ffOhBase n := by
        have h1 : (i + 1) * (ffW n + 1) ≤ ffNodes n * (ffW n + 1) := Nat.mul_le_mul_right _ (by omega)
        have h2 : i * (ffW n + 1) + (ffW n + 1) ≤ ffNodes n * (ffW n + 1) := by
          simpa [Nat.add_mul, Nat.one_mul] using h1
        unfold ffNode; omega
      have hvc : val σext (ffNodesBase n + i * (ffW n + 1)) (ffW n + 1) =
          val (envOf bs) (ffNodesBase n + i * (ffW n + 1)) (ffW n + 1) :=
        val_congr (fun j hj1 hj2 => hσext_eq j (by unfold ffNode at hi_end; omega)
          (by unfold ffNode at hi_end; omega) (Or.inl (by unfold ffNode at hi_end; omega)))
      rw [hvc]; exact hinv.hnodes i hi')
    (fun i hi1 hi2 j hj => by
      have hi' : i < ffNodes n := by unfold ffNodes ffW at *; omega
      have hi_end : ffNodesBase n + i * (ffW n + 1) + (ffW n + 1) ≤ ffOhBase n := by
        have h1 : (i + 1) * (ffW n + 1) ≤ ffNodes n * (ffW n + 1) := Nat.mul_le_mul_right _ (by omega)
        have h2 : i * (ffW n + 1) + (ffW n + 1) ≤ ffNodes n * (ffW n + 1) := by
          simpa [Nat.add_mul, Nat.one_mul] using h1
        omega
      rw [hσext_eq _ (by omega) (by omega) (Or.inl (by omega))]
      exact hinv.hzero_ch i hi1 hi' j hj)
    hinv.hsplits
    (fun j hj => by
      rw [hσext_eq _ (by omega) (by omega) (Or.inl (by omega))]
      exact hinv.hohCur j hj)
    (fun j hj => by
      rw [hσext_eq _ (by omega) (by omega) (Or.inl (by omega))]
      exact hinv.hohFut (s + 1) (by omega) (by omega) j hj)
    (by
      rw [hσext_eq _ (by omega) (by omega) (Or.inl (by omega))]
      exact hinv.hdoFut s (Nat.le_refl s) hs)
    (fun j hj => by
      rw [hσext_eq _ (by omega) (by omega) (Or.inl (by omega))]
      exact hinv.hscratch _ (by omega) (by omega))
    (by
      rw [hσext_eq _ (by omega) (by omega) (Or.inl (by omega))]
      exact hinv.hscratch _ (by omega) (by omega))
    (by
      rw [hσext_eq _ (by omega) (by omega) (Or.inl (by omega))]
      exact hinv.hscratch _ (by omega) (by omega))
    (fun j hj => by
      rw [hσext_eq _ (by omega) (by omega) (Or.inr (by omega))]
      exact hinv.hwork _ (by omega) (by omega))
    hd_le_pow (hinv.hnodes_le s hs_nodes) hd_lt
  -- Connect bfsStepDiv to recSplitStep
  set st' := bfsStepDiv (ffW n) s (val σext (ffDReg n s) (ffW n + 1)) st
  have hst'_eq : st' = recSplitStep (n + 4) (2 * n + 11) s (pickWitness (st.nodes s) n ω) st := by
    dsimp only [st']; rw [hd_eq]; exact bfsStepDiv_eq_recSplitStep n s hn st ω
  rw [← hst'_eq]
  -- Helper: wires preserved from envOf bs to envOf bs3
  have hpres : ∀ i,
      ¬ (ffNodesBase n + (ffW n + 1) ≤ i ∧ i < ffOhBase n) →
      ¬ (ffOh n (s + 1) ≤ i ∧ i < ffOh n (s + 1) + ffW n) →
      i ≠ ffDoSplit n s →
      ¬ (ffDReg n s ≤ i ∧ i < ffDReg n s + (ffW n + 1)) →
      ¬ (ffRf n s ≤ i ∧ i < ffRf n s + totalCopies n) →
      (i < ffQBlock n s ∨ ffQBlock n s + roundOracleWires n ≤ i) →
      envOf bs3 i = envOf bs i := by
    intro i h1 h2 h3 h4 h5 h6
    rw [hrun3]; dsimp only [σ3]
    rw [hbfs.1 i (by rw [← hOrd1] at h1; exact h1) h2 h3]
    exact hσext_eq i h4 h5 h6
  have hNb_lt : ffNb n + (ffW n + 1) ≤ ffNodesBase n := by
    unfold ffNodesBase ffValid ffKb; omega
  have hKb_lt : ffKb n + (ffW n + 1) ≤ ffNodesBase n := by
    unfold ffNodesBase ffValid; omega
  have hV_lt : ffValid n < ffNodesBase n := by unfold ffNodesBase; omega
  have hOh_ge : ffOhBase n ≤ ffOh n (s + 1) := by unfold ffOh; omega
  have hD_ge : ffDRegBase n ≤ ffDReg n s := by unfold ffDReg; omega
  have hRf_ge : ffRfBase n ≤ ffRf n s := by unfold ffRf; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have heq : val (envOf bs3) (ffNb n) (ffW n + 1) = val (envOf bs) (ffNb n) (ffW n + 1) :=
      val_congr (fun j hj1 hj2 => hpres j (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)))
    rw [heq]; exact hinv.hNb
  · have heq : val (envOf bs3) (ffKb n) (ffW n + 1) = val (envOf bs) (ffKb n) (ffW n + 1) :=
      val_congr (fun j hj1 hj2 => hpres j (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)))
    rw [heq]; exact hinv.hKb
  · rw [hpres (ffValid n) (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))]
    exact hinv.hV
  · intro i hi; rw [hrun3]; exact hbfs.2.1 i hi
  · intro i hi1 hi2 j hj; rw [hrun3]; exact hbfs.2.2.1 i hi1 hi2 j hj
  · exact hbfs.2.2.2.1
  · intro j hj; rw [hrun3]; exact hbfs.2.2.2.2 j hj
  · intro t ht1 ht2 j hj
    have hdisj_oh : ffOh n (s + 1) + ffW n ≤ ffOh n t := by
      unfold ffOh
      have h1 : ((s + 1) + 1) * ffW n ≤ t * ffW n := Nat.mul_le_mul_right _ (by omega)
      have h2 : (s + 1) * ffW n + ffW n ≤ t * ffW n := by simpa [Nat.add_mul, Nat.one_mul] using h1
      omega
    have ht_end := ffOh_end_le n t ht2
    rw [hpres _ (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))]
    exact hinv.hohFut t (by omega) ht2 j hj
  · intro t ht1 ht2
    have hgt : ffDoSplit n s < ffDoSplit n t := by unfold ffDoSplit; omega
    have hlt : ffDoSplit n t < ffDRegBase n := by unfold ffDoSplit ffDRegBase; omega
    rw [hpres _ (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))]
    exact hinv.hdoFut t (by omega) ht2
  · intro t ht1 ht2 j hj
    have hdisj_d : ffDReg n s + (ffW n + 1) ≤ ffDReg n t := by
      unfold ffDReg
      have h1 : (s + 1) * (ffW n + 1) ≤ t * (ffW n + 1) := Nat.mul_le_mul_right _ (by omega)
      have h2 : s * (ffW n + 1) + (ffW n + 1) ≤ t * (ffW n + 1) := by simpa [Nat.add_mul, Nat.one_mul] using h1
      omega
    have ht_end := ffDReg_end_le n t ht2
    rw [hpres _ (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))]
    exact hinv.hdFut t (by omega) ht2 j hj
  · intro i hi1 hi2
    rw [hpres i (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))]
    exact hinv.hscratch i hi1 hi2
  · intro t ht1 ht2 j hj
    have hdisj_rf : ffRf n s + totalCopies n ≤ ffRf n t := by
      unfold ffRf
      have h1 : (s + 1) * totalCopies n ≤ t * totalCopies n := Nat.mul_le_mul_right _ (by omega)
      have h2 : s * totalCopies n + totalCopies n ≤ t * totalCopies n := by simpa [Nat.add_mul, Nat.one_mul] using h1
      omega
    have ht_end := ffRf_end_le n t ht2
    rw [hpres _ (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))]
    exact hinv.hrfFut t (by omega) ht2 j hj
  · intro t ht1 ht2 j hj
    have hdisj_q : ffQBlock n s + roundOracleWires n ≤ ffQBlock n t := by
      unfold ffQBlock
      have h1 : (s + 1) * roundOracleWires n ≤ t * roundOracleWires n := Nat.mul_le_mul_right _ (by omega)
      have h2 : s * roundOracleWires n + roundOracleWires n ≤ t * roundOracleWires n := by simpa [Nat.add_mul, Nat.one_mul] using h1
      omega
    have ht_end := ffQBlock_end_le n t ht2
    rw [hpres _ (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))]
    exact hinv.hqFut t (by omega) ht2 j hj
  · intro i hi1 hi2
    rw [hpres i (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))]
    exact hinv.hwork i hi1 hi2
  · intro i hi
    dsimp only [st', bfsStepDiv]
    by_cases hcond : val σext (ffDReg n s) (ffW n + 1) ≠ 0 ∧ st.splits < ffW n - 1
    · rw [ite_eq_left hcond]; dsimp only []
      by_cases h1 : i = 2 * st.splits + 1
      · rw [ite_eq_left h1]; exact hd_le_pow
      · rw [ite_eq_right h1]
        by_cases h2 : i = 2 * st.splits + 2
        · rw [ite_eq_left h2]
          exact Nat.le_trans (Nat.div_le_self _ _) (hinv.hnodes_le s hs_nodes)
        · rw [ite_eq_right h2]; exact hinv.hnodes_le i hi
    · rw [ite_eq_right hcond]; exact hinv.hnodes_le i hi

/-- Final check evaluation at `s = ffR n`. -/
theorem ffFinal_spec (n N k : Nat) (v : Bool) (bs : Bits (ffTotalWires n)) (st : RecSplitState)
    (hinv : FFInv n N k v (ffR n) bs st) :
    acceptWeight (evalQGates (compile (ffTotalWires n) (ffFinalAG n)) (basisState bs))
      ⟨ffOutWire n, ffOutWire_lt n⟩ =
      if (v && decide (∃ i, i < ffNodes n ∧ isDivWitness N k (st.nodes i))) then 1 else 0 := by
  rw [evalQGates_compile_basis, acceptWeight_basisState]
  set bsF := forward (compile (ffTotalWires n) (ffFinalAG n)) bs
  have hbit : bsF.get ⟨ffOutWire n, ffOutWire_lt n⟩ = envOf bsF (ffOutWire n) := by
    simp [envOf, ffOutWire_lt n]
  rw [hbit, envOf_forward_compile (ffFinalAG n) (ffFinalAG_touch_lt n) (ffFinalAG_valid n) bs]
  have h1 : ffNb n + (ffW n + 1) = ffKb n := rfl
  have h2 : ffKb n + (ffW n + 1) = ffValid n := rfl
  have h3 : ffValid n + 1 = ffNodesBase n := rfl
  have h4 : ffNodesBase n + (2 * ffW n - 1) * (ffW n + 1) = ffOhBase n := rfl
  have h5 : ffOhBase n ≤ ffQTmp n := by
    unfold ffQTmp ffDRegBase ffDoSplitBase; omega
  have h5b : ffQTmp n ≤ ffAccBase n := by
    unfold ffAccBase ffFireBit ffZBit; omega
  have h6 : ffAccBase n + (2 * ffW n - 1) = ffFinalZero n := rfl
  have h7 : ffFinalZero n + 1 = ffOutWire n := rfl
  have h8 : ffOutWire n + 1 = ffRfBase n := rfl
  have h9 : ffRfBase n ≤ ffExtWork n := by unfold ffExtWork ffQBlockBase; omega
  have h10 : ffExtWork n ≤ ffSubWork n := by unfold ffSubWork; omega
  have h11 : ffSubWork n + ffSubSize n = ffTotalWires n := rfl
  have hsub_le : max (divCheckSize (ffW n)) (2 * ffW n - 1) ≤ ffSubSize n := by
    have ha : divCheckSize (ffW n) ≤ ffSubSize n :=
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
    have hb : 2 * ffW n - 1 ≤ ffSubSize n :=
      Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
    exact Nat.max_le.mpr ⟨ha, hb⟩
  have hfc := finalCheckG_spec (ffNb n) (ffKb n) (ffValid n) (ffNodesBase n) (ffAccBase n)
    (ffFinalZero n) (ffOutWire n) (ffSubWork n) (ffW n) (by dsimp only [ffW]; omega)
    (envOf bs)
    (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))
    (Or.inr (by omega)) (Or.inl (by omega)) (Or.inr (by omega)) (Or.inl (by omega))
    (by omega) (by omega) (by omega)
    (fun i hi => hinv.hscratch (ffAccBase n + i) (by omega) (by omega))
    (hinv.hscratch (ffFinalZero n) (by omega) (by omega))
    (hinv.hscratch (ffOutWire n) (by omega) (by omega))
    (fun j hj => hinv.hwork (ffSubWork n + j) (by omega) (by omega))
    (fun i hi => by
      have hi' : i < ffNodes n := by unfold ffNodes ffW at *; omega
      change val (envOf bs) (ffNode n i) (ffW n + 1) ≤ 2 ^ ffW n
      rw [hinv.hnodes i hi']; exact hinv.hnodes_le i hi')
  unfold ffFinalAG
  rw [hfc, hinv.hV, hinv.hNb, hinv.hKb]
  have hiff : (∃ i, i < 2 * ffW n - 1 ∧ isDivWitness N k (val (envOf bs) (ffNodesBase n + i * (ffW n + 1)) (ffW n + 1))) ↔
      (∃ i, i < ffNodes n ∧ isDivWitness N k (st.nodes i)) := by
    constructor <;> (rintro ⟨i, hi, hw⟩; refine ⟨i, hi, ?_⟩)
    · change isDivWitness N k (val (envOf bs) (ffNode n i) (ffW n + 1)) at hw
      rwa [hinv.hnodes i hi] at hw
    · change isDivWitness N k (val (envOf bs) (ffNode n i) (ffW n + 1))
      rwa [hinv.hnodes i hi]
  rw [decide_eq_decide.mpr hiff]


/-! ### Multi-Round Induction for NO and YES Instances -/

private theorem recSplitRun_agree (N w T : Nat) (w1 w2 : Nat → SplitWitness) :
    ∀ m, (∀ j, j < m → w1 j = w2 j) → recSplitRun N w T w1 m = recSplitRun N w T w2 m
  | 0, _ => rfl
  | m + 1, h => by
    simp only [recSplitRun]
    rw [recSplitRun_agree N w T w1 w2 m (fun j hj => h j (by omega)), h m (Nat.lt_succ_self m)]

private theorem sumOver_eq_zero_of_all {m : Nat} {f : Bits m → Nat} (h : ∀ bs, f bs = 0) :
    sumOver m f = 0 := by
  rw [sumOver_congr h]; exact sumOver_zero

private theorem sumOver_le_of_le {m : Nat} {f g : Bits m → Nat} (h : ∀ bs, f bs ≤ g bs) :
    sumOver m f ≤ sumOver m g := by
  induction m with
  | zero => exact h .nil
  | succ m ih =>
    simp only [sumOver]
    exact Nat.add_le_add (ih (fun bs => h (.cons false bs))) (ih (fun bs => h (.cons true bs)))

private theorem sumOver_mul_left_local {m : Nat} (c : Nat) (f : Bits m → Nat) :
    sumOver m (fun bs => c * f bs) = c * sumOver m f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumOver, ih, Nat.mul_add]

/-- Exact zero acceptance weight on NO instances (either invalid parse `v = false` or
    `¬ FactoringLang (pairBits N k)`). -/
theorem ffRoundsFrom_no_eq_zero (n N k : Nat) (v : Bool) (hn : 6 ≤ n)
    (hno : v = false ∨ ¬ FactoringLang (pairBits N k)) :
    ∀ (rem s : Nat) (h : s + rem = ffR n) (bs : Bits (ffTotalWires n))
      (st : RecSplitState) (wits : Nat → SplitWitness),
      FFInv n N k v s bs st →
      st = recSplitRun N (n + 4) (2 * n + 11) wits s →
      acceptWeight (evalQGates (ffRoundsFrom n rem s (by omega)) (basisState bs))
        ⟨ffOutWire n, ffOutWire_lt n⟩ = 0
  | 0, s, h, bs, st, wits, hinv, hst => by
    have hsEq : s = ffR n := by omega
    subst hsEq
    unfold ffRoundsFrom
    rw [ffFinal_spec n N k v bs st hinv]
    rcases hno with hv | hnoL
    · simp [hv]
    · have hnf : ¬ ∃ i, i < ffNodes n ∧ isDivWitness N k (st.nodes i) := by
        dsimp only [ffNodes]
        dsimp only [ffR] at hst
        rw [hst]
        exact recSplitAccept_no_false N k (n + 4) (2 * n + 11) wits hnoL
      simp [hnf]
  | rem + 1, s, h, bs, st, wits, hinv, hst => by
    have hs : s < ffR n := by omega
    set bs1 := forward (compile (ffTotalWires n) (ffRoundPreAG n s)) bs
    set tail := compile (ffTotalWires n) (ffRoundPostAG n s) ++
      ffRoundsFrom n rem (s + 1) (by omega)
    have hnt : NoTargetIn (ffQBlock n s) (roundOracleWires n) tail :=
      noTargetIn_append _ _ (ffRoundPostAG_noTargetIn n s hs)
        (ffRoundsFrom_noTargetIn n s hs rem (s + 1) (by omega) (by omega))
    have hstep := ffRound_step n N k v s hn hs bs st hinv
    have hdecomp := acceptWeight_step_decomp (ffQBlock n s) (ffQBlock_le n s hs)
      (roundOracleCircuit n) tail hnt bs1 ⟨ffOutWire n, ffOutWire_lt n⟩
    have hsplit : evalQGates (ffRoundsFrom n (rem + 1) s (by omega)) (basisState bs) =
        evalQGates tail
          (evalQGates ((roundOracleCircuit n).map
            (embedRange (ffQBlock n s) (ffTotalWires n) (ffQBlock_le n s hs)))
            (basisState bs1)) := by
      show evalQGates ((compile (ffTotalWires n) (ffRoundPreAG n s) ++
        ffRoundQ n s hs ++ compile (ffTotalWires n) (ffRoundPostAG n s)) ++
        ffRoundsFrom n rem (s + 1) (by omega)) (basisState bs) = _
      rw [evalQGates_append, evalQGates_append, evalQGates_append, evalQGates_compile_basis]
      simp only [tail, ffRoundQ, evalQGates_append, bs1]
    rw [hsplit, hdecomp]
    apply sumOver_eq_zero_of_all
    intro ω
    have htail_eq : evalQGates tail (basisState (writeSlice (ffQBlock n s) (ffQBlock_le n s hs) bs1 ω)) =
        evalQGates (ffRoundsFrom n rem (s + 1) (by omega))
          (basisState (forward (compile (ffTotalWires n) (ffRoundPostAG n s))
            (writeSlice (ffQBlock n s) (ffQBlock_le n s hs) bs1 ω))) := by
      simp [tail, evalQGates_append, evalQGates_compile_basis]
    rw [htail_eq]
    set wits' : Nat → SplitWitness := fun j => if j = s then pickWitness (st.nodes s) n ω else wits j
    have hag : recSplitRun N (n + 4) (2 * n + 11) wits' s = recSplitRun N (n + 4) (2 * n + 11) wits s :=
      recSplitRun_agree N (n + 4) (2 * n + 11) wits' wits s (fun j hj => by simp [wits', show j ≠ s by omega])
    have hst' : recSplitStep (n + 4) (2 * n + 11) s (pickWitness (st.nodes s) n ω) st =
        recSplitRun N (n + 4) (2 * n + 11) wits' (s + 1) := by
      simp only [recSplitRun, hag, ← hst, wits', ↓reduceIte]
    rw [ffRoundsFrom_no_eq_zero n N k v hn hno rem (s + 1) (by omega)
          _ _ wits' (hstep.2 ω) hst', Nat.mul_zero]

/-- Multi-round YES-instance lower bound in pure `Nat` arithmetic:
    `(6 * (n + 4) - rem) * 2 ^ (rem * countH (roundOracleCircuit n)) ≤ 6 * (n + 4) * acceptWeight`. -/
theorem ffRoundsFrom_yes_ge (n N k : Nat) (hn : 6 ≤ n) (hN2 : 2 ≤ N)
    (hNn : N < 2 ^ (n / 2)) (hyes : FactoringLang (pairBits N k)) :
    ∀ (rem s : Nat) (h : s + rem = ffR n) (bs : Bits (ffTotalWires n))
      (st : RecSplitState) (wits : Nat → SplitWitness),
      FFInv n N k true s bs st →
      st = recSplitRun N (n + 4) (2 * n + 11) wits s →
      (∀ j, j < s →
        (∃ m1 m2, (recSplitRun N (n + 4) (2 * n + 11) wits j).nodes j = m1 * m2 ∧
          3 ≤ m1 ∧ 3 ≤ m2 ∧ Nat.Coprime m1 m2) →
        findSplitDivisor ((recSplitRun N (n + 4) (2 * n + 11) wits j).nodes j)
          (wits j).a (wits j).Q (wits j).c (n + 4) (2 * n + 11) ≠ 0) →
      (6 * (n + 4) - rem) * 2 ^ (rem * countH (roundOracleCircuit n)) ≤
        6 * (n + 4) * acceptWeight (evalQGates (ffRoundsFrom n rem s (by omega)) (basisState bs))
          ⟨ffOutWire n, ffOutWire_lt n⟩
  | 0, s, h, bs, st, wits, hinv, hst, hprev => by
    have hsEq : s = ffR n := by omega
    subst hsEq
    unfold ffRoundsFrom
    rw [ffFinal_spec n N k true bs st hinv]
    have hNw : N ≤ 2 ^ (n + 4) :=
      Nat.le_trans (Nat.le_of_lt hNn) (Nat.pow_le_pow_right (by decide) (by omega))
    have hacc : ∃ i, i < ffNodes n ∧ isDivWitness N k (st.nodes i) := by
      dsimp only [ffNodes]
      dsimp only [ffR] at hst
      rw [hst]
      exact recSplitAccept_complete N k (n + 4) (2 * n + 11) wits (by omega) hNw hyes
        (fun step hstep hodd => hprev step hstep hodd)
    simp [hacc]
  | rem + 1, s, h, bs, st, wits, hinv, hst, hprev => by
    have hs : s < ffR n := by omega
    have hrem_lt : rem + 1 < 6 * (n + 4) := by unfold ffR at h; omega
    set D : Nat := 6 * (n + 4)
    set H : Nat := countH (roundOracleCircuit n)
    set P : Nat := 2 ^ H
    have hNw : N ≤ 2 ^ (n + 4) :=
      Nat.le_trans (Nat.le_of_lt hNn) (Nat.pow_le_pow_right (by decide) (by omega))
    set bs1 := forward (compile (ffTotalWires n) (ffRoundPreAG n s)) bs
    set tail := compile (ffTotalWires n) (ffRoundPostAG n s) ++
      ffRoundsFrom n rem (s + 1) (by omega)
    have hnt : NoTargetIn (ffQBlock n s) (roundOracleWires n) tail :=
      noTargetIn_append _ _ (ffRoundPostAG_noTargetIn n s hs)
        (ffRoundsFrom_noTargetIn n s hs rem (s + 1) (by omega) (by omega))
    have hstep := ffRound_step n N k true s hn hs bs st hinv
    have hdecomp := acceptWeight_step_decomp (ffQBlock n s) (ffQBlock_le n s hs)
      (roundOracleCircuit n) tail hnt bs1 ⟨ffOutWire n, ffOutWire_lt n⟩
    have hsplit : evalQGates (ffRoundsFrom n (rem + 1) s (by omega)) (basisState bs) =
        evalQGates tail
          (evalQGates ((roundOracleCircuit n).map
            (embedRange (ffQBlock n s) (ffTotalWires n) (ffQBlock_le n s hs)))
            (basisState bs1)) := by
      show evalQGates ((compile (ffTotalWires n) (ffRoundPreAG n s) ++
        ffRoundQ n s hs ++ compile (ffTotalWires n) (ffRoundPostAG n s)) ++
        ffRoundsFrom n rem (s + 1) (by omega)) (basisState bs) = _
      rw [evalQGates_append, evalQGates_append, evalQGates_append, evalQGates_compile_basis]
      simp only [tail, ffRoundQ, evalQGates_append, bs1]
    rw [hsplit, hdecomp, hstep.1]
    have hstQ : evalQGates (roundOracleCircuit n) (basisState (roundOracleInitBits (st.nodes s) n)) =
        roundOracleState (st.nodes s) n := by
      rw [← roundOracleInit_eq_basisState]; rfl
    rw [hstQ]
    -- Good predicate on ω: either M is not odd non-prime-power composite, or OracleHit holds
    set M := st.nodes s
    have hPowEq : 2 ^ ((rem + 1) * H) = P * 2 ^ (rem * H) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.pow_add, Nat.mul_comm]
    -- For every good ω, IH gives (D - rem) * 2^(rem * H) ≤ D * tailWeight ω
    have hIH_of_hit : ∀ ω : Bits (roundOracleWires n),
        ((∃ m1 m2, M = m1 * m2 ∧ 3 ≤ m1 ∧ 3 ≤ m2 ∧ Nat.Coprime m1 m2) →
          OracleHit M n (n + 4) (2 * n + 11) ω) →
        (D - rem) * 2 ^ (rem * H) ≤
          D * acceptWeight (evalQGates tail (basisState (writeSlice (ffQBlock n s) (ffQBlock_le n s hs) bs1 ω)))
            ⟨ffOutWire n, ffOutWire_lt n⟩ := by
      intro ω hgood
      have htail_eq : evalQGates tail (basisState (writeSlice (ffQBlock n s) (ffQBlock_le n s hs) bs1 ω)) =
          evalQGates (ffRoundsFrom n rem (s + 1) (by omega))
            (basisState (forward (compile (ffTotalWires n) (ffRoundPostAG n s))
              (writeSlice (ffQBlock n s) (ffQBlock_le n s hs) bs1 ω))) := by
        simp [tail, evalQGates_append, evalQGates_compile_basis]
      rw [htail_eq]
      set wits' : Nat → SplitWitness := fun j => if j = s then pickWitness M n ω else wits j
      have hag : ∀ m, m ≤ s → recSplitRun N (n + 4) (2 * n + 11) wits' m =
          recSplitRun N (n + 4) (2 * n + 11) wits m := fun m hm =>
        recSplitRun_agree N (n + 4) (2 * n + 11) wits' wits m (fun j hj => by simp [wits', show j ≠ s by omega])
      have hst' : recSplitStep (n + 4) (2 * n + 11) s (pickWitness M n ω) st =
          recSplitRun N (n + 4) (2 * n + 11) wits' (s + 1) := by
        simp only [recSplitRun, hag s (Nat.le_refl s), ← hst, wits', ↓reduceIte]
      have hprev' : ∀ j, j < s + 1 →
          (∃ m1 m2, (recSplitRun N (n + 4) (2 * n + 11) wits' j).nodes j = m1 * m2 ∧
            3 ≤ m1 ∧ 3 ≤ m2 ∧ Nat.Coprime m1 m2) →
          findSplitDivisor ((recSplitRun N (n + 4) (2 * n + 11) wits' j).nodes j)
            (wits' j).a (wits' j).Q (wits' j).c (n + 4) (2 * n + 11) ≠ 0 := by
        intro j hj hodd
        by_cases hjs : j = s
        · subst hjs
          rw [hag j (Nat.le_refl j), ← hst] at hodd ⊢
          simp only [wits', ↓reduceIte]
          rw [← extractDivisor_eq_findSplitDivisor_pickWitness hn ω]
          exact extractDivisor_ne_zero_of_oracleHit (hgood hodd)
        · have hjlt : j < s := by omega
          rw [hag j (by omega)] at hodd ⊢
          simp only [wits', hjs, ↓reduceIte]
          exact hprev j hjlt hodd
      exact ffRoundsFrom_yes_ge n N k hn hN2 hNn hyes rem (s + 1) (by omega)
        _ _ wits' (hstep.2 ω) hst' hprev'
    by_cases hodd : ∃ m1 m2, M = m1 * m2 ∧ 3 ≤ m1 ∧ 3 ≤ m2 ∧ Nat.Coprime m1 m2
    · obtain ⟨m1, m2, hMeq, hm1, hm2, hcop⟩ := hodd
      -- Prove M < 2 ^ (n / 2) via recSplit_invariant
      have hMn : M < 2 ^ (n / 2) := by
        have hri := recSplit_invariant N (n + 4) (2 * n + 11) wits hN2 hNw (by omega) s
        rw [← hst] at hri
        by_cases hs_lt : s < 2 * st.splits + 1
        · exact Nat.lt_of_le_of_lt (hri.2.1 s hs_lt).2.1 hNn
        · have hM0 : M = 0 := hri.2.2.1 s (by omega)
          have hM9 : 9 ≤ M := by
            rw [hMeq]; exact Nat.le_trans (by omega : 9 ≤ 3 * 3) (Nat.mul_le_mul hm1 hm2)
          omega
      have hround := roundOracle_factoring_nat hMeq hm1 hm2 hcop hMn
      set G : Nat := sumOver (roundOracleWires n) (fun ω =>
        if OracleHit M n (n + 4) (2 * n + 11) ω then
          ((roundOracleState M n).amp ω).natAbs ^ 2 else 0)
      have hsum_ge : (D - rem) * 2 ^ (rem * H) * G ≤
          D * sumOver (roundOracleWires n) (fun ω =>
            ((roundOracleState M n).amp ω).natAbs ^ 2 *
            acceptWeight (evalQGates tail (basisState (writeSlice (ffQBlock n s) (ffQBlock_le n s hs) bs1 ω)))
              ⟨ffOutWire n, ffOutWire_lt n⟩) := by
        rw [← sumOver_mul_left_local, ← sumOver_mul_left_local]
        apply sumOver_le_of_le
        intro ω
        by_cases hhit : OracleHit M n (n + 4) (2 * n + 11) ω
        · rw [ite_eq_left hhit]
          have h1 := hIH_of_hit ω (fun _ => hhit)
          calc (D - rem) * 2 ^ (rem * H) * ((roundOracleState M n).amp ω).natAbs ^ 2
              = ((roundOracleState M n).amp ω).natAbs ^ 2 * ((D - rem) * 2 ^ (rem * H)) := by ac_rfl
            _ ≤ ((roundOracleState M n).amp ω).natAbs ^ 2 *
                  (D * acceptWeight (evalQGates tail (basisState (writeSlice (ffQBlock n s) (ffQBlock_le n s hs) bs1 ω)))
                    ⟨ffOutWire n, ffOutWire_lt n⟩) := Nat.mul_le_mul_left _ h1
            _ = D * (((roundOracleState M n).amp ω).natAbs ^ 2 *
                  acceptWeight (evalQGates tail (basisState (writeSlice (ffQBlock n s) (ffQBlock_le n s hs) bs1 ω)))
                    ⟨ffOutWire n, ffOutWire_lt n⟩) := by ac_rfl
        · rw [ite_eq_right hhit, Nat.mul_zero]; exact Nat.zero_le _
      -- Multiply by D and cancel D > 0
      have hD_pos : 0 < D := by omega
      have hmul_D : D * ((D - (rem + 1)) * 2 ^ ((rem + 1) * H)) ≤
          D * (D * sumOver (roundOracleWires n) (fun ω =>
            ((roundOracleState M n).amp ω).natAbs ^ 2 *
            acceptWeight (evalQGates tail (basisState (writeSlice (ffQBlock n s) (ffQBlock_le n s hs) bs1 ω)))
              ⟨ffOutWire n, ffOutWire_lt n⟩)) := by
        have hstep_alg : D * (D - (rem + 1)) ≤ (D - rem) * (D - 1) := by
          set a := D - (rem + 1)
          have hDr : D - rem = a + 1 := by omega
          have hD : D = a + rem + 1 := by omega
          have hD1 : D - 1 = a + rem := by omega
          rw [hDr, hD1, hD]
          have h1 : (a + rem + 1) * a = a * a + rem * a + a := by
            rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
          have h2 : (a + 1) * (a + rem) = a * a + a * rem + a + rem := by
            rw [Nat.add_mul, Nat.mul_add, Nat.one_mul]; omega
          have h3 : rem * a = a * rem := Nat.mul_comm rem a
          omega
        calc D * ((D - (rem + 1)) * 2 ^ ((rem + 1) * H))
            = (D * (D - (rem + 1))) * (P * 2 ^ (rem * H)) := by rw [hPowEq]; ac_rfl
          _ ≤ ((D - rem) * (D - 1)) * (P * 2 ^ (rem * H)) := Nat.mul_le_mul_right _ hstep_alg
          _ = (D - rem) * 2 ^ (rem * H) * ((D - 1) * P) := by ac_rfl
          _ ≤ (D - rem) * 2 ^ (rem * H) * (D * G) := Nat.mul_le_mul_left _ hround
          _ = D * ((D - rem) * 2 ^ (rem * H) * G) := by ac_rfl
          _ ≤ D * (D * sumOver (roundOracleWires n) (fun ω =>
                ((roundOracleState M n).amp ω).natAbs ^ 2 *
                acceptWeight (evalQGates tail (basisState (writeSlice (ffQBlock n s) (ffQBlock_le n s hs) bs1 ω)))
                  ⟨ffOutWire n, ffOutWire_lt n⟩)) := Nat.mul_le_mul_left _ hsum_ge
      exact Nat.le_of_mul_le_mul_left hmul_D hD_pos
    · -- M is NOT odd non-prime-power composite: every ω is good, total weight = P
      have hns := roundOracleState_normSq M n
      have hnorm : sumOver (roundOracleWires n) (fun ω => ((roundOracleState M n).amp ω).natAbs ^ 2) = P := by
        show stateNormSq (roundOracleState M n) = P
        rw [hns.1, hns.2]
      calc (D - (rem + 1)) * 2 ^ ((rem + 1) * H)
          ≤ (D - rem) * 2 ^ ((rem + 1) * H) := Nat.mul_le_mul_right _ (by omega)
        _ = (D - rem) * 2 ^ (rem * H) * P := by rw [hPowEq]; ac_rfl
        _ = sumOver (roundOracleWires n) (fun ω =>
              (D - rem) * 2 ^ (rem * H) * ((roundOracleState M n).amp ω).natAbs ^ 2) := by
              rw [sumOver_mul_left_local, hnorm]
        _ ≤ sumOver (roundOracleWires n) (fun ω =>
              D * (((roundOracleState M n).amp ω).natAbs ^ 2 *
                acceptWeight (evalQGates tail (basisState (writeSlice (ffQBlock n s) (ffQBlock_le n s hs) bs1 ω)))
                  ⟨ffOutWire n, ffOutWire_lt n⟩)) := by
              apply sumOver_le_of_le; intro ω
              have h1 := hIH_of_hit ω (fun h => absurd h hodd)
              calc (D - rem) * 2 ^ (rem * H) * ((roundOracleState M n).amp ω).natAbs ^ 2
                  = ((roundOracleState M n).amp ω).natAbs ^ 2 * ((D - rem) * 2 ^ (rem * H)) := by ac_rfl
                _ ≤ ((roundOracleState M n).amp ω).natAbs ^ 2 *
                      (D * acceptWeight (evalQGates tail (basisState (writeSlice (ffQBlock n s) (ffQBlock_le n s hs) bs1 ω)))
                        ⟨ffOutWire n, ffOutWire_lt n⟩) := Nat.mul_le_mul_left _ h1
                _ = D * (((roundOracleState M n).amp ω).natAbs ^ 2 *
                      acceptWeight (evalQGates tail (basisState (writeSlice (ffQBlock n s) (ffQBlock_le n s hs) bs1 ω)))
                        ⟨ffOutWire n, ffOutWire_lt n⟩) := by ac_rfl
        _ = D * sumOver (roundOracleWires n) (fun ω =>
              ((roundOracleState M n).amp ω).natAbs ^ 2 *
              acceptWeight (evalQGates tail (basisState (writeSlice (ffQBlock n s) (ffQBlock_le n s hs) bs1 ω)))
                ⟨ffOutWire n, ffOutWire_lt n⟩) := sumOver_mul_left_local D _

private theorem hadamards_evalQGates_eq_countH {M : Nat} :
    ∀ (gs : List (QGate M)) (st : QState M),
      (evalQGates gs st).hadamards = st.hadamards + countH gs
  | [], _ => by simp [evalQGates, countH]
  | g :: gs, st => by
    simp only [evalQGates_cons, hadamards_evalQGates_eq_countH gs]
    cases g <;> simp [applyQGate, countH, isH] <;> omega

/-- **PROVED (One-sided exact zero error on NO instances).**
    For every `x : List Bool` with `¬ FactoringLang x`, `factoringFamily` has
    `acceptWeight = 0`. -/
theorem factoringFamily_no_acceptWeight_zero (x : List Bool) (hno : ¬ FactoringLang x) :
    acceptWeight (runQuantum (factoringFamily x.length) (Bits.ofList x))
      (factoringFamily x.length).output = 0 := by
  set n := x.length
  by_cases hn : n < 6
  · unfold factoringFamily runQuantum
    rw [dite_eq_left hn]
    simp only [evalQGates, List.foldl_nil, acceptWeight_basisState]
    have h0 : ((Bits.ofList x).padZeros 1).get ⟨0, by omega⟩ = false := rfl
    rw [h0]; rfl
  · have hn6 : 6 ≤ n := by omega
    unfold factoringFamily runQuantum
    rw [dite_eq_right hn]
    dsimp only []
    rw [evalQGates_mapQGate (ffWireMap n) (ffWireInv n) (ffWireMap_inj n) (ffWireMap_wireInv n)]
    rw [acceptWeight_pushState (ffWireMap n) (ffWireInv n) (ffWireInv_wireMap n) (ffWireMap_wireInv n)]
    unfold ffFullGates
    rw [evalQGates_append, evalQGates_compile_basis]
    have hpref := ffPrefix_inv x hn6
    cases hparse : parsePairBits x with
    | none =>
      exact ffRoundsFrom_no_eq_zero n 0 0 false hn6 (Or.inl rfl) (ffR n) 0 (by omega)
        _ (recSplitInit 0) (fun _ => ⟨0, 2, 0⟩) (hpref.2 hparse) rfl
    | some p =>
      obtain ⟨N, k⟩ := p
      have hpair : x = pairBits N k := (parsePairBits_eq_some_iff x N k).mp hparse
      have hno' : ¬ FactoringLang (pairBits N k) := by rwa [← hpair]
      exact ffRoundsFrom_no_eq_zero n N k true hn6 (Or.inr hno') (ffR n) 0 (by omega)
        _ (recSplitInit N) (fun _ => ⟨0, 2, 0⟩) (hpref.1 N k hpair) rfl

/-- **HEADLINE THEOREM (Part 5 — Unconditional `DecidesQuantum` for Factoring).**
    `factoringFamily` decides `FactoringLang` with one-sided error (`acceptWeight = 0` on
    NO instances, `3 * acceptWeight ≥ 2 * 2^hadamards` on YES instances). -/
theorem factoringFamily_decides : DecidesQuantum factoringFamily FactoringLang := by
  intro x
  set n := x.length
  constructor
  · intro hyes
    -- Extract N, k and prove 6 ≤ n
    obtain ⟨N, k, hpair, d, hd2, _, hdN, hdvd⟩ := hyes
    have hN4 : 4 ≤ N := by
      have hq : 2 ≤ N / d := by
        have hmul : d * (N / d) = N := Nat.mul_div_cancel' hdvd
        by_contra hlt
        have : N / d ≤ 1 := by omega
        have : d * (N / d) ≤ d * 1 := Nat.mul_le_mul_left d this
        omega
      have hmul : d * (N / d) = N := Nat.mul_div_cancel' hdvd
      have : 2 * 2 ≤ d * (N / d) := Nat.mul_le_mul hd2 hq
      omega
    have ⟨hNn, _⟩ := pairBits_bounds hpair
    have hn6 : 6 ≤ n := by
      by_contra hlt
      have hdiv : n / 2 ≤ 2 := by omega
      have hpow : 2 ^ (n / 2) ≤ 4 := Nat.pow_le_pow_right (by decide) hdiv
      dsimp only [n] at hpow; omega
    have hnNot : ¬ n < 6 := by omega
    unfold accepts factoringFamily runQuantum
    rw [dite_eq_right hnNot]
    dsimp only []
    rw [evalQGates_mapQGate (ffWireMap n) (ffWireInv n) (ffWireMap_inj n) (ffWireMap_wireInv n)]
    rw [acceptWeight_pushState (ffWireMap n) (ffWireInv n) (ffWireInv_wireMap n) (ffWireMap_wireInv n)]
    have hhad : (pushState (ffWireMap n)
        (evalQGates (ffFullGates n)
          (basisState (pullBits (ffWireMap n) ((Bits.ofList x).padZeros (ffTotalWires n - n)))))).hadamards =
        ffR n * countH (roundOracleCircuit n) := by
      show (evalQGates (ffFullGates n) _).hadamards = _
      rw [hadamards_evalQGates_eq_countH, countH_ffFullGates]; simp [basisState]
    rw [hhad]
    unfold ffFullGates
    rw [evalQGates_append, evalQGates_compile_basis]
    have hpref := (ffPrefix_inv x hn6).1 N k hpair
    have hyes' : FactoringLang (pairBits N k) := by rw [← hpair]; exact ⟨N, k, hpair, d, hd2, by assumption, hdN, hdvd⟩
    have hge := ffRoundsFrom_yes_ge n N k hn6 (by omega) hNn hyes'
      (ffR n) 0 (by omega) _ (recSplitInit N) (fun _ => ⟨0, 2, 0⟩) hpref rfl
      (fun _ h => absurd h (Nat.not_lt_zero _))
    -- 6 * (n + 4) - ffR n = 4 * (n + 4) + 2 ≥ 4 * (n + 4)
    have h4 : 4 * (n + 4) ≤ 6 * (n + 4) - ffR n := by unfold ffR; omega
    have hstep : 4 * (n + 4) * 2 ^ (ffR n * countH (roundOracleCircuit n)) ≤
        6 * (n + 4) * acceptWeight
          (evalQGates (ffRoundsFrom n (ffR n) 0 (by omega))
            (basisState (forward (compile (ffTotalWires n) (ffPrefixAG n))
              (pullBits (ffWireMap n) ((Bits.ofList x).padZeros (ffTotalWires n - n))))))
          ⟨ffOutWire n, ffOutWire_lt n⟩ :=
      Nat.le_trans (Nat.mul_le_mul_right _ h4) hge
    have h2pos : 0 < 2 * (n + 4) := by omega
    have hmul2 : (2 * (n + 4)) * (2 * 2 ^ (ffR n * countH (roundOracleCircuit n))) ≤
        (2 * (n + 4)) * (3 * acceptWeight
          (evalQGates (ffRoundsFrom n (ffR n) 0 (by omega))
            (basisState (forward (compile (ffTotalWires n) (ffPrefixAG n))
              (pullBits (ffWireMap n) ((Bits.ofList x).padZeros (ffTotalWires n - n))))))
          ⟨ffOutWire n, ffOutWire_lt n⟩) := by
      calc (2 * (n + 4)) * (2 * 2 ^ (ffR n * countH (roundOracleCircuit n)))
          = 4 * (n + 4) * 2 ^ (ffR n * countH (roundOracleCircuit n)) := by
              rw [show 4 = 2 * 2 from rfl]; ac_rfl
        _ ≤ 6 * (n + 4) * acceptWeight _ _ := hstep
        _ = (2 * (n + 4)) * (3 * acceptWeight _ _) := by
              rw [show 6 = 2 * 3 from rfl]; ac_rfl
    exact Nat.le_of_mul_le_mul_left hmul2 h2pos
  · intro hno
    unfold rejects
    rw [factoringFamily_no_acceptWeight_zero x hno, Nat.mul_zero]
    exact Nat.zero_le _

/-! ## Part 6: Explicit `PolyBounded` Bounds & Top-Level `BQP` Corollaries -/

private theorem pow_le_pow_of_le (n a b : Nat) (hab : a ≤ b) :
    (n + 1) ^ a ≤ (n + 1) ^ b :=
  Nat.pow_le_pow_right (Nat.succ_pos n) hab

private theorem compile_length_le (M : Nat) : ∀ (L : List AG), (compile M L).length ≤ L.length
  | [] => Nat.le_refl 0
  | g :: L => by
    show (g.toQ M ++ compile M L).length ≤ L.length + 1
    rw [List.length_append]
    have hg : (g.toQ M).length ≤ 1 := by
      cases g <;> simp only [AG.toQ] <;> split <;> simp
    have ih := compile_length_le M L
    omega

theorem ffSubSize_poly (n : Nat) : ffSubSize n ≤ 800 * (n + 1) ^ 2 := by
  unfold ffSubSize
  have h1 : parsePairSize n ≤ 800 * (n + 1) ^ 2 := by
    unfold parsePairSize
    have hp : n + 1 ≤ (n + 1) ^ 2 := by simpa [Nat.pow_one] using pow_le_pow_of_le n 1 2 (by omega)
    omega
  have h2 : divQuotSize (ffW n) ≤ 800 * (n + 1) ^ 2 := by
    have hd := divQuotSize_le (ffW n)
    have hsq : (ffW n + 1) ^ 2 ≤ 25 * (n + 1) ^ 2 := by
      have h5 : ffW n + 1 ≤ 5 * (n + 1) := by dsimp only [ffW]; omega
      calc (ffW n + 1) ^ 2 = (ffW n + 1) * (ffW n + 1) := Nat.pow_two _
        _ ≤ (5 * (n + 1)) * (5 * (n + 1)) := Nat.mul_le_mul h5 h5
        _ = 25 * (n + 1) ^ 2 := by rw [Nat.pow_two, show 25 = 5 * 5 from rfl]; ac_rfl
    omega
  have h3 : divCheckSize (ffW n) ≤ 800 * (n + 1) ^ 2 := by
    have hd := divCheckSize_le (ffW n)
    have hsq : (ffW n + 1) ^ 2 ≤ 25 * (n + 1) ^ 2 := by
      have h5 : ffW n + 1 ≤ 5 * (n + 1) := by dsimp only [ffW]; omega
      calc (ffW n + 1) ^ 2 = (ffW n + 1) * (ffW n + 1) := Nat.pow_two _
        _ ≤ (5 * (n + 1)) * (5 * (n + 1)) := Nat.mul_le_mul h5 h5
        _ = 25 * (n + 1) ^ 2 := by rw [Nat.pow_two, show 25 = 5 * 5 from rfl]; ac_rfl
    omega
  have h4 : ffNodes n ≤ 800 * (n + 1) ^ 2 := by
    have hp : n + 1 ≤ (n + 1) ^ 2 := by simpa [Nat.pow_one] using pow_le_pow_of_le n 1 2 (by omega)
    dsimp only [ffNodes]; omega
  exact Nat.max_le.mpr ⟨h1, Nat.max_le.mpr ⟨h2, Nat.max_le.mpr ⟨h3, h4⟩⟩⟩

theorem ffTotalWires_poly (n : Nat) : ffTotalWires n ≤ 80000000 * (n + 1) ^ 7 := by
  unfold ffTotalWires ffSubWork ffExtWork ffQBlockBase ffRfBase ffOutWire ffFinalZero ffAccBase
    ffFireBit ffZBit ffQTmp ffDRegBase ffDoSplitBase ffOhBase ffNodesBase ffValid ffKb ffNb
  have hp1 : n + 1 ≤ (n + 1) ^ 7 := by simpa [Nat.pow_one] using pow_le_pow_of_le n 1 7 (by omega)
  have hp2 : (n + 1) ^ 2 ≤ (n + 1) ^ 7 := pow_le_pow_of_le n 2 7 (by omega)
  have hp4 : (n + 1) ^ 4 ≤ (n + 1) ^ 7 := pow_le_pow_of_le n 4 7 (by omega)
  have hR : ffR n ≤ 8 * (n + 1) := by dsimp only [ffR]; omega
  have hNodes : ffNodes n ≤ 8 * (n + 1) := by dsimp only [ffNodes]; omega
  have hW1 : ffW n + 1 ≤ 5 * (n + 1) := by dsimp only [ffW]; omega
  have hW0 : ffW n ≤ 4 * (n + 1) := by dsimp only [ffW]; omega
  have hN_mul : ffNodes n * (ffW n + 1) ≤ 40 * (n + 1) ^ 2 := by
    calc ffNodes n * (ffW n + 1) ≤ (8 * (n + 1)) * (5 * (n + 1)) := Nat.mul_le_mul hNodes hW1
      _ = 40 * (n + 1) ^ 2 := by rw [Nat.pow_two, show 40 = 8 * 5 from rfl]; ac_rfl
  have hOh_mul : (ffR n + 1) * ffW n ≤ 36 * (n + 1) ^ 2 := by
    have hR1 : ffR n + 1 ≤ 9 * (n + 1) := by dsimp only [ffR]; omega
    calc (ffR n + 1) * ffW n ≤ (9 * (n + 1)) * (4 * (n + 1)) := Nat.mul_le_mul hR1 hW0
      _ = 36 * (n + 1) ^ 2 := by rw [Nat.pow_two, show 36 = 9 * 4 from rfl]; ac_rfl
  have hD_mul : ffR n * (ffW n + 1) ≤ 40 * (n + 1) ^ 2 := by
    calc ffR n * (ffW n + 1) ≤ (8 * (n + 1)) * (5 * (n + 1)) := Nat.mul_le_mul hR hW1
      _ = 40 * (n + 1) ^ 2 := by rw [Nat.pow_two, show 40 = 8 * 5 from rfl]; ac_rfl
  have hRf_mul : ffR n * totalCopies n ≤ 960 * (n + 1) ^ 4 := by
    calc ffR n * totalCopies n ≤ (8 * (n + 1)) * (120 * (n + 1) ^ 3) :=
          Nat.mul_le_mul hR (totalCopies_poly n)
      _ = 960 * ((n + 1) * (n + 1) ^ 3) := by rw [show 960 = 8 * 120 from rfl]; ac_rfl
      _ = 960 * (n + 1) ^ 4 := by rw [← Nat.pow_succ']
  have hQ_mul : ffR n * roundOracleWires n ≤ 70954560 * (n + 1) ^ 7 := by
    calc ffR n * roundOracleWires n ≤ (8 * (n + 1)) * (8869320 * (n + 1) ^ 6) :=
          Nat.mul_le_mul hR (roundOracleWires_poly n)
      _ = 70954560 * ((n + 1) * (n + 1) ^ 6) := by rw [show 70954560 = 8 * 8869320 from rfl]; ac_rfl
      _ = 70954560 * (n + 1) ^ 7 := by rw [← Nat.pow_succ']
  have hExt := extractWorkSize_poly n
  have hSub := ffSubSize_poly n
  omega

/-- **HEADLINE THEOREM (Part 6 — Ancilla Polynomial Bound).** -/
theorem factoringFamily_ancillas_poly : PolyBounded (fun n => (factoringFamily n).ancillas) := by
  refine ⟨80000000, 7, fun n => ?_⟩
  dsimp only []
  unfold factoringFamily
  by_cases hn : n < 6
  · rw [dite_eq_left hn]; dsimp only []
    have : 1 ≤ (n + 1) ^ 7 := Nat.one_le_pow 7 (n + 1) (Nat.succ_pos n)
    omega
  · rw [dite_eq_right hn]; dsimp only []
    have := ffTotalWires_poly n
    omega

theorem ffRoundsFrom_length_poly (n : Nat) :
    ∀ (rem s : Nat) (h : s + rem ≤ ffR n),
      (ffRoundsFrom n rem s h).length ≤
        rem * (7222000000000 * (n + 1) ^ 10) + 37500 * (n + 1) ^ 3
  | 0, _, _ => by
    unfold ffRoundsFrom ffFinalAG
    have h1 := compile_length_le (ffTotalWires n) (finalCheckG (ffNb n) (ffKb n) (ffValid n) (ffNodesBase n) (ffAccBase n) (ffFinalZero n) (ffOutWire n) (ffSubWork n) (ffW n))
    have h2 := length_finalCheckG_poly (ffNb n) (ffKb n) (ffValid n) (ffNodesBase n) (ffAccBase n)
      (ffFinalZero n) (ffOutWire n) (ffSubWork n) (ffW n)
    have hcube : (ffW n + 1) ^ 3 ≤ 125 * (n + 1) ^ 3 := by
      have h5 : ffW n + 1 ≤ 5 * (n + 1) := by dsimp only [ffW]; omega
      calc (ffW n + 1) ^ 3 = (ffW n + 1) * ((ffW n + 1) * (ffW n + 1)) := by
            rw [Nat.pow_succ', Nat.pow_two]
        _ ≤ (5 * (n + 1)) * ((5 * (n + 1)) * (5 * (n + 1))) :=
            Nat.mul_le_mul h5 (Nat.mul_le_mul h5 h5)
        _ = 125 * ((n + 1) * ((n + 1) * (n + 1))) := by rw [show 125 = 5 * (5 * 5) from rfl]; ac_rfl
        _ = 125 * (n + 1) ^ 3 := by rw [Nat.pow_succ', Nat.pow_two]
    simp only [Nat.zero_mul, Nat.zero_add]
    omega
  | rem + 1, s, h => by
    unfold ffRoundsFrom ffRoundQ
    simp only [List.length_append, List.length_map]
    have hpre : (compile (ffTotalWires n) (ffRoundPreAG n s)).length ≤ 8869320 * (n + 1) ^ 6 := by
      exact Nat.le_trans (compile_length_le _ _)
        (Nat.le_trans (length_loadRoundOracleG_le _ _ _) (roundOracleWires_poly n))
    have hq : (roundOracleCircuit n).length ≤ 21525627000 * (n + 1) ^ 8 :=
      roundOracleCircuit_length_poly n
    have hpost : (compile (ffTotalWires n) (ffRoundPostAG n s)).length ≤
        7200000000000 * (n + 1) ^ 10 + 12500 * (n + 1) ^ 2 := by
      refine Nat.le_trans (compile_length_le _ _) ?_
      unfold ffRoundPostAG
      rw [List.length_append]
      have he := length_extractDivisorG_poly (ffNode n s) (ffQBlock n s) (ffDReg n s) (ffRf n s) n (ffExtWork n)
      have hb := length_bfsStepDivG_poly (ffNodesBase n) (ffDReg n s) (ffQTmp n) (ffZBit n) (ffFireBit n)
        (ffDoSplit n s) (ffOh n s) (ffOh n (s + 1)) (ffSubWork n) (ffW n) s
      have hsq : (ffW n + 1) ^ 2 ≤ 25 * (n + 1) ^ 2 := by
        have h5 : ffW n + 1 ≤ 5 * (n + 1) := by dsimp only [ffW]; omega
        calc (ffW n + 1) ^ 2 = (ffW n + 1) * (ffW n + 1) := Nat.pow_two _
          _ ≤ (5 * (n + 1)) * (5 * (n + 1)) := Nat.mul_le_mul h5 h5
          _ = 25 * (n + 1) ^ 2 := by rw [Nat.pow_two, show 25 = 5 * 5 from rfl]; ac_rfl
      omega
    have hih := ffRoundsFrom_length_poly n rem (s + 1) (by omega)
    have hp2 : (n + 1) ^ 2 ≤ (n + 1) ^ 10 := pow_le_pow_of_le n 2 10 (by omega)
    have hp6 : (n + 1) ^ 6 ≤ (n + 1) ^ 10 := pow_le_pow_of_le n 6 10 (by omega)
    have hp8 : (n + 1) ^ 8 ≤ (n + 1) ^ 10 := pow_le_pow_of_le n 8 10 (by omega)
    rw [Nat.add_mul, Nat.one_mul]
    omega

theorem ffFullGates_length_poly (n : Nat) :
    (ffFullGates n).length ≤ 60000000000000 * (n + 1) ^ 11 := by
  unfold ffFullGates
  rw [List.length_append]
  have hpref : (compile (ffTotalWires n) (ffPrefixAG n)).length ≤ 20 * (n + 1) ^ 2 := by
    refine Nat.le_trans (compile_length_le _ _) ?_
    unfold ffPrefixAG
    simp only [List.length_append, List.length_cons, List.length_nil, length_copyG_local]
    have hpp := length_parsePairG_poly n (ffNb n) (ffKb n) (ffValid n) (ffSubWork n)
    have hp1 : n + 1 ≤ (n + 1) ^ 2 := by simpa [Nat.pow_one] using pow_le_pow_of_le n 1 2 (by omega)
    dsimp only [ffW]; omega
  have hrounds := ffRoundsFrom_length_poly n (ffR n) 0 (by omega)
  have hR : ffR n ≤ 8 * (n + 1) := by dsimp only [ffR]; omega
  have hRmul : ffR n * (7222000000000 * (n + 1) ^ 10) ≤ 57776000000000 * (n + 1) ^ 11 := by
    calc ffR n * (7222000000000 * (n + 1) ^ 10)
        ≤ (8 * (n + 1)) * (7222000000000 * (n + 1) ^ 10) := Nat.mul_le_mul_right _ hR
      _ = 57776000000000 * ((n + 1) * (n + 1) ^ 10) := by
            rw [show 57776000000000 = 8 * 7222000000000 from rfl]; ac_rfl
      _ = 57776000000000 * (n + 1) ^ 11 := by rw [← Nat.pow_succ']
  have hp2 : (n + 1) ^ 2 ≤ (n + 1) ^ 11 := pow_le_pow_of_le n 2 11 (by omega)
  have hp3 : (n + 1) ^ 3 ≤ (n + 1) ^ 11 := pow_le_pow_of_le n 3 11 (by omega)
  omega

/-- **HEADLINE THEOREM (Part 6 — Gate-Count Polynomial Bound).** -/
theorem factoringFamily_gates_poly : PolyBounded (fun n => (factoringFamily n).gates.length) := by
  refine ⟨60000000000000, 11, fun n => ?_⟩
  dsimp only []
  unfold factoringFamily
  by_cases hn : n < 6
  · rw [dite_eq_left hn]; exact Nat.zero_le _
  · rw [dite_eq_right hn]; dsimp only []; rw [List.length_map]
    exact ffFullGates_length_poly n

/-- **HEADLINE THEOREM (Part 6 — Clean Reduction Bridge to `FactoringInUniformBQPOpen`).**
    Any proof that `factoringFamily` is P-uniform immediately discharges
    `FactoringInUniformBQPOpen`. -/
theorem factoringFamily_uniform_implies_open
    (hU : Uniformity.pUniform.quantum factoringFamily) :
    FactoringInUniformBQPOpen :=
  ⟨factoringFamily, hU, factoringFamily_ancillas_poly, factoringFamily_gates_poly,
    factoringFamily_decides⟩

/-- **HEADLINE THEOREM (Part 6 — Unconditional Non-Uniform `BQP` Membership).**
    `FactoringLang ∈ BQP/poly` unconditionally, with zero `sorry` and standard axioms only. -/
theorem factoringLang_in_nonUniform_BQP :
    BQP Uniformity.nonUniform FactoringLang :=
  ⟨factoringFamily, trivial, factoringFamily_ancillas_poly, factoringFamily_gates_poly,
    factoringFamily_decides⟩

end FactoringFamily
end Stage4
end PvsBQP
