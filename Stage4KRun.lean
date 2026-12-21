import Stage4BaseSelect
import Stage3Amplified

/-!
# Stage 4 Step 2 (K-Run Amplification): Single-Circuit Packing & `≥ 2/3` Factoring Bound

Packs `K` independent copies of the Step-1 circuit `baseSelectCircuit N w S` onto `K`
disjoint register slices of a **single** `QGate` circuit (`kRunCircuit N w S K`), starting
from a single computational basis state (`kRunInit N w S K`), with zero classical random tape
and zero cross-run interference:

1. **Tensor-product circuit packing (`evalQGates_tensor`, `evalQGates_packCircuit`):**
   - `embedLeft m2 : QGate m1 → QGate (m2 + m1)` acts on wires `0 .. m1 - 1`.
   - `liftN m1 : QGate m2 → QGate (m2 + m1)` acts on wires `m1 .. m1 + m2 - 1`.
   - `evalQGates (gs1.map (embedLeft m2) ++ gs2.map (liftN m1)) (tensorQ st1 st2) =
       tensorQ (evalQGates gs1 st1) (evalQGates gs2 st2)`.
   - By induction on `K`, `kRunCircuit N w S K` on `M * K` wires produces the exact
     `K`-fold tensor product `packState (baseSelectState N w S) K`.
2. **Exact product measurement law (`kJointLaw_eq_prod`):**
   The Born-rule probability of observing `K` disjoint slice outcomes `((a_1, os_1), ..., (a_K, os_K))`
   at the end of `kRunCircuit N w S K` equals `∏_{i=1}^K jointLawA N w S a_i os_i`.
3. **Total mass `1` (`singleRun_mass_eq_one`):**
   `Σ_{a < 2^w} Σ_{os} jointLawA N w S a os = 1` by `jointLawA_eq_unif_mul_runLawReg` and
   `ssum_runLawReg_eq_one`.
4. **Bernoulli amplification (`bernoulli_amplify_two_thirds`):**
   For any `0 ≤ p ≤ 1` and `K` with `2 ≤ (K : F) * p`, `2 / 3 ≤ 1 - (1 - p) ^ K`.
5. **Headline Theorem (`stage4_krun_amplified_factoring`):**
   For every odd composite non-prime-power `N = m * n` (`3 ≤ m`, `3 ≤ n`, `Nat.Coprime m n`),
   tight width `2 ^ (w - 1) < N` with `N ≤ 2 ^ w`, Kitaev parameters
   `24 * numLevels N ≤ 2 ^ μ`, `256 * μ ≤ S`, and explicit repetition count
   `K = 10 * (Nat.log2 N + 1)` (`O(log N)`):
   - The single packed circuit `kRunCircuit N w S K` succeeds (at least one of the `K` runs
     satisfies `FactorSuccess T N S a_i os_i`) with probability **`≥ 2 / 3`**.
   - Every accepting `K`-run outcome yields a nontrivial divisor `g` of `N`
     (`2 ≤ g ∧ g < N ∧ g ∣ N`).

**Explicitly gated for the next milestone (not attempted here):**
- Polynomial-time classical uniformity (`UniformBQP` emitter).
- Does **NOT** claim `P = BQP`.
-/

set_option linter.unusedSectionVars false

namespace PvsBQP
namespace Stage4
namespace Arith

open RealEnc Kitaev Lean.Grind Analytic

/-! ### 1. Disjoint register slices, `Bits` splitting, and `QGate` embeddings -/

/-- Left slice of `Bits (m2 + m1)`: the first `m1` wires (`0 .. m1 - 1`). -/
def bitsTake {m2 : Nat} : ∀ (m1 : Nat), Bits (m2 + m1) → Bits m1
  | 0, _ => .nil
  | m1 + 1, .cons b rest => .cons b (bitsTake m1 rest)

/-- Right slice of `Bits (m2 + m1)`: the remaining `m2` wires (`m1 .. m1 + m2 - 1`). -/
def bitsDrop {m2 : Nat} : ∀ (m1 : Nat), Bits (m2 + m1) → Bits m2
  | 0, bs => bs
  | m1 + 1, .cons _ rest => bitsDrop m1 rest

theorem bitsTake_padBits {m2 : Nat} : ∀ (m1 : Nat) (xs : Bits m1) (ys : Bits m2),
    bitsTake m1 (padBits m1 xs ys) = xs
  | 0, .nil, _ => rfl
  | m1 + 1, .cons b xs, ys => by
    simp only [padBits, bitsTake, bitsTake_padBits m1 xs ys]

theorem bitsDrop_padBits {m2 : Nat} : ∀ (m1 : Nat) (xs : Bits m1) (ys : Bits m2),
    bitsDrop m1 (padBits m1 xs ys) = ys
  | 0, .nil, _ => rfl
  | m1 + 1, .cons _ xs, ys => bitsDrop_padBits m1 xs ys

theorem padBits_take_drop {m2 : Nat} : ∀ (m1 : Nat) (bs : Bits (m2 + m1)),
    padBits m1 (bitsTake m1 bs) (bitsDrop m1 bs) = bs
  | 0, _ => rfl
  | m1 + 1, .cons b rest => by
    simp only [bitsTake, bitsDrop, padBits, padBits_take_drop m1 rest]

/-- Embed a wire index from `Fin m1` into the left slice `0 .. m1 - 1` of `Fin (m2 + m1)`. -/
def finLeft {m1 : Nat} (m2 : Nat) (i : Fin m1) : Fin (m2 + m1) :=
  ⟨i.val, by omega⟩

theorem finLeft_inj {m1 m2 : Nat} {i j : Fin m1} (h : finLeft m2 i = finLeft m2 j) : i = j :=
  Fin.ext (by have := congrArg Fin.val h; simpa [finLeft] using this)

/-- Embed a `QGate m1` onto the left slice `0 .. m1 - 1` of `m2 + m1` wires. -/
def embedLeft {m1 : Nat} (m2 : Nat) : QGate m1 → QGate (m2 + m1)
  | .x t => .x (finLeft m2 t)
  | .cnot c t h => .cnot (finLeft m2 c) (finLeft m2 t) (fun e => h (finLeft_inj e))
  | .toffoli c1 c2 t h1 h2 =>
      .toffoli (finLeft m2 c1) (finLeft m2 c2) (finLeft m2 t)
        (fun e => h1 (finLeft_inj e)) (fun e => h2 (finLeft_inj e))
  | .h t => .h (finLeft m2 t)

private theorem bits_get_finLeft {m2 : Nat} : ∀ (m1 : Nat) (bs : Bits (m2 + m1)) (i : Fin m1),
    bs.get (finLeft m2 i) = (bitsTake m1 bs).get i
  | 0, _, i => Fin.elim0 i
  | m1 + 1, .cons _ _, ⟨0, _⟩ => rfl
  | m1 + 1, .cons _ rest, ⟨i + 1, h⟩ =>
    bits_get_finLeft m1 rest ⟨i, Nat.lt_of_succ_lt_succ h⟩

private theorem bitsTake_set_finLeft {m2 : Nat} :
    ∀ (m1 : Nat) (bs : Bits (m2 + m1)) (i : Fin m1) (b : Bool),
      bitsTake m1 (bs.set (finLeft m2 i) b) = (bitsTake m1 bs).set i b
  | 0, _, i, _ => Fin.elim0 i
  | m1 + 1, .cons _ _, ⟨0, _⟩, _ => rfl
  | m1 + 1, .cons b0 rest, ⟨i + 1, h⟩, b => by
    simp only [finLeft, Bits.set, bitsTake]
    congr 1
    exact bitsTake_set_finLeft m1 rest ⟨i, Nat.lt_of_succ_lt_succ h⟩ b

private theorem bitsDrop_set_finLeft {m2 : Nat} :
    ∀ (m1 : Nat) (bs : Bits (m2 + m1)) (i : Fin m1) (b : Bool),
      bitsDrop m1 (bs.set (finLeft m2 i) b) = bitsDrop m1 bs
  | 0, _, i, _ => Fin.elim0 i
  | m1 + 1, .cons _ _, ⟨0, _⟩, _ => rfl
  | m1 + 1, .cons _ rest, ⟨i + 1, h⟩, b =>
    bitsDrop_set_finLeft m1 rest ⟨i, Nat.lt_of_succ_lt_succ h⟩ b

private theorem bitsTake_flip_finLeft {m1 m2 : Nat} (bs : Bits (m2 + m1)) (i : Fin m1) :
    bitsTake m1 (bs.flip (finLeft m2 i)) = (bitsTake m1 bs).flip i := by
  rw [Bits.flip_eq_set, Bits.flip_eq_set, bitsTake_set_finLeft, bits_get_finLeft]

private theorem bitsDrop_flip_finLeft {m1 m2 : Nat} (bs : Bits (m2 + m1)) (i : Fin m1) :
    bitsDrop m1 (bs.flip (finLeft m2 i)) = bitsDrop m1 bs := by
  rw [Bits.flip_eq_set, bitsDrop_set_finLeft]

/-! ### 2. Tensor product of quantum states and exact circuit-packing theorem -/

/-- Tensor product of two quantum states on disjoint wire blocks `m1` (left) and `m2` (right). -/
def tensorQ {m1 m2 : Nat} (st1 : QState m1) (st2 : QState m2) : QState (m2 + m1) where
  amp := fun bs => st1.amp (bitsTake m1 bs) * st2.amp (bitsDrop m1 bs)
  hadamards := st1.hadamards + st2.hadamards

theorem applyQGate_embedLeft_tensor {m1 m2 : Nat} (g : QGate m1)
    (st1 : QState m1) (st2 : QState m2) :
    applyQGate (embedLeft m2 g) (tensorQ st1 st2) = tensorQ (applyQGate g st1) st2 := by
  apply QState.ext'
  · intro bs
    cases g with
    | x t =>
      simp only [embedLeft, applyQGate, tensorQ, bitsTake_flip_finLeft, bitsDrop_flip_finLeft]
    | cnot c t _ =>
      simp only [embedLeft, applyQGate, tensorQ, bits_get_finLeft,
        bitsTake_flip_finLeft, bitsDrop_flip_finLeft]
      cases (bitsTake m1 bs).get c <;> rfl
    | toffoli c1 c2 t _ _ =>
      simp only [embedLeft, applyQGate, tensorQ, bits_get_finLeft,
        bitsTake_flip_finLeft, bitsDrop_flip_finLeft]
      cases (bitsTake m1 bs).get c1 <;> cases (bitsTake m1 bs).get c2 <;> rfl
    | h t =>
      simp only [embedLeft, applyQGate, tensorQ, bits_get_finLeft,
        bitsTake_set_finLeft, bitsDrop_set_finLeft]
      cases (bitsTake m1 bs).get t <;> simp [Int.sub_mul, Int.add_mul]
  · cases g <;> simp [embedLeft, applyQGate, tensorQ] <;> omega

theorem evalQGates_embedLeft_tensor {m1 m2 : Nat} (gs : List (QGate m1))
    (st1 : QState m1) (st2 : QState m2) :
    evalQGates (gs.map (embedLeft m2)) (tensorQ st1 st2) =
      tensorQ (evalQGates gs st1) st2 := by
  induction gs generalizing st1 with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons, evalQGates, List.foldl_cons]
    rw [applyQGate_embedLeft_tensor]
    exact ih (applyQGate g st1)

private theorem applyQGate_liftGate_cons {m : Nat} (g : QGate m) (st : QState (m + 1)) :
    ∀ (b : Bool) (rest : Bits m),
      (applyQGate (liftGate g) st).amp (.cons b rest) =
        (applyQGate g { amp := fun r => st.amp (.cons b r), hadamards := st.hadamards }).amp rest := by
  intro b rest
  cases g with
  | x t =>
    simp only [liftGate, applyQGate, flip_cons_succ]
  | cnot c t _ =>
    simp only [liftGate, applyQGate, get_cons_succ, flip_cons_succ]
  | toffoli c1 c2 t _ _ =>
    simp only [liftGate, applyQGate, get_cons_succ, flip_cons_succ]
  | h t =>
    simp only [liftGate, applyQGate, get_cons_succ, set_cons_succ]

private def qGateH {m : Nat} : QGate m → Nat
  | .h _ => 1
  | _ => 0

private theorem qGateHadamardInc {m : Nat} (g : QGate m) (st : QState m) :
    (applyQGate g st).hadamards = st.hadamards + qGateH g := by
  cases g <;> rfl

private theorem liftGate_qGateH {m : Nat} (g : QGate m) :
    qGateH (liftGate g) = qGateH g := by
  cases g <;> rfl

private theorem liftN_qGateH {m : Nat} : ∀ (k : Nat) (g : QGate m),
    qGateH (liftN k g) = qGateH g
  | 0, _ => rfl
  | k + 1, g => by simp only [liftN, liftGate_qGateH, liftN_qGateH k g]

theorem applyQGate_liftN_tensor {m2 : Nat} :
    ∀ (m1 : Nat) (g : QGate m2) (st1 : QState m1) (st2 : QState m2),
      applyQGate (liftN m1 g) (tensorQ st1 st2) = tensorQ st1 (applyQGate g st2)
  | 0, g, st1, st2 => by
    apply QState.ext'
    · intro bs
      cases g with
      | x t => simp [liftN, applyQGate, tensorQ, bitsTake, bitsDrop]
      | cnot c t _ =>
        simp only [liftN, applyQGate, tensorQ, bitsTake, bitsDrop]
        cases bs.get c <;> rfl
      | toffoli c1 c2 t _ _ =>
        simp only [liftN, applyQGate, tensorQ, bitsTake, bitsDrop]
        cases bs.get c1 <;> cases bs.get c2 <;> rfl
      | h t =>
        simp only [liftN, applyQGate, tensorQ, bitsTake, bitsDrop]
        cases bs.get t <;> simp [Int.mul_sub, Int.mul_add]
    · simp only [qGateHadamardInc, liftN_qGateH, tensorQ]; omega
  | m1 + 1, g, st1, st2 => by
    apply QState.ext'
    · intro bs
      cases bs with
      | cons b rest =>
        simp only [liftN]
        rw [applyQGate_liftGate_cons]
        set st1' : QState m1 := { amp := fun r => st1.amp (.cons b r), hadamards := st1.hadamards }
        have ih := congrArg (fun st => st.amp rest) (applyQGate_liftN_tensor m1 g st1' st2)
        simpa [st1', tensorQ, bitsTake, bitsDrop] using ih
    · simp only [qGateHadamardInc, liftN_qGateH, tensorQ]; omega

theorem evalQGates_liftN_tensor {m1 m2 : Nat} (gs : List (QGate m2))
    (st1 : QState m1) (st2 : QState m2) :
    evalQGates (gs.map (liftN m1)) (tensorQ st1 st2) =
      tensorQ st1 (evalQGates gs st2) := by
  induction gs generalizing st2 with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons, evalQGates, List.foldl_cons]
    rw [applyQGate_liftN_tensor]
    exact ih (applyQGate g st2)

/-- Disjoint parallel composition of two `QGate` circuits into a single circuit on `m2 + m1` wires. -/
theorem evalQGates_tensor {m1 m2 : Nat} (gs1 : List (QGate m1)) (gs2 : List (QGate m2))
    (st1 : QState m1) (st2 : QState m2) :
    evalQGates (gs1.map (embedLeft m2) ++ gs2.map (liftN m1)) (tensorQ st1 st2) =
      tensorQ (evalQGates gs1 st1) (evalQGates gs2 st2) := by
  have happ : ∀ (l1 l2 : List (QGate (m2 + m1))) (st : QState (m2 + m1)),
      evalQGates (l1 ++ l2) st = evalQGates l2 (evalQGates l1 st) := by
    intro l1 l2 st; simp [evalQGates, List.foldl_append]
  rw [happ, evalQGates_embedLeft_tensor, evalQGates_liftN_tensor]

/-! ### 3. Packing `K` disjoint copies into a single `QGate` circuit -/

/-- `K`-fold tensor product of a state `st0` on `M * K` wires
    (note `M * (K + 1) = M * K + M` is definitional in Lean). -/
def packState {M : Nat} (st0 : QState M) : (K : Nat) → QState (M * K)
  | 0 => { amp := fun _ => 1, hadamards := 0 }
  | K + 1 => tensorQ st0 (packState st0 K)

/-- `K`-fold tensor product of a single computational basis state `s0` is a single basis state. -/
def packBits {M : Nat} (s0 : Bits M) : (K : Nat) → Bits (M * K)
  | 0 => .nil
  | K + 1 => padBits M s0 (packBits s0 K)

theorem packState_basis_amp {M : Nat} (st0 : QState M) (s0 : Bits M)
    (h0 : ∀ bs, st0.amp bs = if bs = s0 then 1 else 0) :
    ∀ (K : Nat) (bs : Bits (M * K)),
      (packState st0 K).amp bs = if bs = packBits s0 K then 1 else 0
  | 0, .nil => rfl
  | K + 1, bs => by
    simp only [packState, tensorQ, packBits]
    rw [h0 (bitsTake M bs), packState_basis_amp st0 s0 h0 K (bitsDrop M bs)]
    by_cases h1 : bitsTake M bs = s0
    · by_cases h2 : bitsDrop M bs = packBits s0 K
      · have heq : bs = padBits M s0 (packBits s0 K) := by
          rw [← h2, ← h1, padBits_take_drop]
        simp [heq, bitsTake_padBits, bitsDrop_padBits]
      · have hne : bs ≠ padBits M s0 (packBits s0 K) := fun heq => by
          apply h2; rw [heq, bitsDrop_padBits]
        simp [h1, h2, hne]
    · have hne : bs ≠ padBits M s0 (packBits s0 K) := fun heq => by
        apply h1; rw [heq, bitsTake_padBits]
      simp [h1, hne]

/-- Single `QGate` circuit packing `K` independent copies of `gs` on `M * K` disjoint wires. -/
def packCircuit {M : Nat} (gs : List (QGate M)) : (K : Nat) → List (QGate (M * K))
  | 0 => []
  | K + 1 => gs.map (embedLeft (M * K)) ++ (packCircuit gs K).map (liftN M)

/-- Exact zero-interference semantics of `packCircuit`: running `K` disjoint copies in one
    circuit produces the exact `K`-fold tensor product of single-run final states. -/
theorem evalQGates_packCircuit {M : Nat} (gs : List (QGate M)) (st0 : QState M) :
    ∀ K : Nat, evalQGates (packCircuit gs K) (packState st0 K) =
      packState (evalQGates gs st0) K
  | 0 => rfl
  | K + 1 => by
    simp only [packCircuit, packState]
    rw [evalQGates_tensor, evalQGates_packCircuit gs st0 K]

/-! ### 4. Concrete `K`-run Stage 4 circuit and exact product Born-rule law -/

/-- Single-run wire count for `baseSelectCircuit N w S`. -/
abbrev step1Wires (N w S : Nat) : Nat :=
  (w + kIC w) + 1 + 1 + (kitSched S (numLevels N)).length

/-- **Stage 4 Step 2 single packed circuit:** `K` independent copies of `baseSelectCircuit N w S`
    on `step1Wires N w S * K` disjoint wires. Depends ONLY on `N, w, S, K` (no classical `a`,
    no classical random tape). -/
def kRunCircuit (N w S K : Nat) : List (QGate (step1Wires N w S * K)) :=
  packCircuit (baseSelectCircuit N w S) K

/-- Initial computational basis state for `kRunCircuit N w S K`. -/
def kRunInit (N w S K : Nat) : QState (step1Wires N w S * K) :=
  packState (baseSelectInit w (kitSched S (numLevels N)).length) K

/-- Final quantum state of the single packed circuit `kRunCircuit N w S K`. -/
def kRunState (N w S K : Nat) : QState (step1Wires N w S * K) :=
  evalQGates (kRunCircuit N w S K) (kRunInit N w S K)

theorem kRunInit_is_basis (N w S K : Nat) (bs : Bits (step1Wires N w S * K)) :
    (kRunInit N w S K).amp bs =
      if bs = packBits (initBasisBits w (kitSched S (numLevels N)).length 0) K then 1 else 0 :=
  packState_basis_amp _ _ (inputK_basis_amp w (kitSched S (numLevels N)).length 0) K bs

theorem kRunState_eq_pack (N w S K : Nat) :
    kRunState N w S K = packState (baseSelectState N w S) K :=
  evalQGates_packCircuit _ _ K

/-- Recursive Born-rule weight of observing `K` slice outcomes `runs` (each `(a_i, os_i)`)
    in a state `st : QState (step1Wires N w S * K)` — defined directly as a sum of squared
    amplitudes `(st.amp bs).natAbs ^ 2` over all basis states `bs` matching `runs`. -/
def kJointWeight (N w S : Nat) :
    (K : Nat) → List (Nat × List Bool) → QState (step1Wires N w S * K) → Nat
  | 0, _, st => (st.amp .nil).natAbs ^ 2
  | _ + 1, [], _ => 0
  | K + 1, (a, os) :: runs, st =>
    sumOver ((w + kIC w) + 1 + 1) (fun x =>
      if inBranchA w (kitSched S (numLevels N)).length a
          (withPrefix os (kitSched S (numLevels N)).length x) then
        kJointWeight N w S K runs
          { amp := fun r => st.amp (padBits (step1Wires N w S)
              (withPrefix os (kitSched S (numLevels N)).length x) r)
            hadamards := st.hadamards }
      else 0)

theorem kJointWeight_packState (N w S : Nat) (st1 : QState (step1Wires N w S)) :
    ∀ (K : Nat) (runs : List (Nat × List Bool)),
      runs.length = K →
      kJointWeight N w S K runs (packState st1 K) =
        (runs.map (fun r => jointWeightA w (kitSched S (numLevels N)).length r.1 r.2 st1)).foldl
          (· * ·) 1
  | 0, [], _ => by simp [kJointWeight, packState]
  | K + 1, (a, os) :: runs, hl => by
    have hl' : runs.length = K := by simpa using hl
    have hscale : ∀ (K' : Nat) (rs : List (Nat × List Bool)) (c : Int)
        (st : QState (step1Wires N w S * K')),
        kJointWeight N w S K' rs { amp := fun r => c * st.amp r, hadamards := st.hadamards } =
          c.natAbs ^ 2 * kJointWeight N w S K' rs st := by
      intro K'
      induction K' with
      | zero =>
        intro rs c st
        simp only [kJointWeight, Int.natAbs_mul, Nat.mul_pow]
      | succ K' ih =>
        intro rs c st
        cases rs with
        | nil => simp [kJointWeight]
        | cons r0 rs' =>
          simp only [kJointWeight]
          have hsum_mul : ∀ (m : Nat) (k : Nat) (f : Bits m → Nat),
              sumOver m (fun x => k * f x) = k * sumOver m f := by
            intro m k f; induction m with
            | zero => rfl
            | succ m ihm => simp only [sumOver, ihm, Nat.mul_add]
          rw [← hsum_mul]
          apply sumOver_congr; intro x
          by_cases h : inBranchA w (kitSched S (numLevels N)).length r0.1
              (withPrefix r0.2 (kitSched S (numLevels N)).length x)
          · simp only [h, ↓reduceIte]
            exact ih rs' c { amp := fun r => st.amp (padBits (step1Wires N w S)
              (withPrefix r0.2 (kitSched S (numLevels N)).length x) r), hadamards := st.hadamards }
          · simp [h]
    have hstep : kJointWeight N w S (K + 1) ((a, os) :: runs) (packState st1 (K + 1)) =
        jointWeightA w (kitSched S (numLevels N)).length a os st1 *
          kJointWeight N w S K runs (packState st1 K) := by
      simp only [kJointWeight, packState, tensorQ]
      have hsum_rmul : ∀ (m : Nat) (k : Nat) (f : Bits m → Nat),
          sumOver m (fun x => f x * k) = sumOver m f * k := by
        intro m k f; induction m with
        | zero => rfl
        | succ m ihm => simp only [sumOver, ihm, Nat.add_mul]
      unfold jointWeightA
      rw [← hsum_rmul]
      apply sumOver_congr; intro x
      by_cases h : inBranchA w (kitSched S (numLevels N)).length a
          (withPrefix os (kitSched S (numLevels N)).length x)
      · simp only [h, ↓reduceIte]
        have heq : (fun r => st1.amp (bitsTake (step1Wires N w S)
              (padBits (step1Wires N w S) (withPrefix os (kitSched S (numLevels N)).length x) r)) *
              (packState st1 K).amp (bitsDrop (step1Wires N w S)
              (padBits (step1Wires N w S) (withPrefix os (kitSched S (numLevels N)).length x) r))) =
            (fun r => st1.amp (withPrefix os (kitSched S (numLevels N)).length x) *
              (packState st1 K).amp r) := by
          funext r; rw [bitsTake_padBits, bitsDrop_padBits]
        have hhad_indep : ∀ (K' : Nat) (rs : List (Nat × List Bool))
            (amp : Bits (step1Wires N w S * K') → Int) (h1 h2 : Nat),
            kJointWeight N w S K' rs ⟨amp, h1⟩ = kJointWeight N w S K' rs ⟨amp, h2⟩ := by
          intro K'
          induction K' with
          | zero => intro _ _ _ _; rfl
          | succ K' ih =>
            intro rs amp h1 h2
            cases rs with
            | nil => rfl
            | cons r0 rs' =>
              simp only [kJointWeight]
              apply sumOver_congr; intro y
              split
              · exact ih rs' _ h1 h2
              · rfl
        rw [heq, hhad_indep K runs _ (st1.hadamards + (packState st1 K).hadamards) (packState st1 K).hadamards]
        exact hscale K runs (st1.amp (withPrefix os (kitSched S (numLevels N)).length x)) (packState st1 K)
      · simp [h]
    rw [hstep, kJointWeight_packState N w S st1 K runs hl']
    simp only [List.map_cons]
    have hfold : ∀ (x : Nat) (xs : List Nat),
        (x :: xs).foldl (· * ·) 1 = x * xs.foldl (· * ·) 1 := by
      intro x xs
      have hgen : ∀ (acc : Nat) (l : List Nat), l.foldl (· * ·) acc = acc * l.foldl (· * ·) 1 := by
        intro acc l; induction l generalizing acc with
        | nil => simp
        | cons y ys ih =>
          simp only [List.foldl_cons, Nat.one_mul]
          rw [ih (acc * y), ih y, Nat.mul_assoc]
      simp only [List.foldl_cons, Nat.one_mul]
      exact hgen x xs
    rw [hfold]

theorem packState_hadamards {M : Nat} (st0 : QState M) :
    ∀ K : Nat, (packState st0 K).hadamards = K * st0.hadamards
  | 0 => by simp [packState]
  | K + 1 => by
    simp only [packState, tensorQ, packState_hadamards st0 K, Nat.succ_mul]
    omega

/-! ### 5. Ordered-field `K`-run probability law, Bernoulli amplification, and `≥ 2/3` theorem -/

section KRunProb
variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F]
  [OrderedRing F]
attribute [local instance] Semiring.natCast Ring.intCast

/-- Exact Born-rule measurement probability of observing the `K`-tuple of slice outcomes `runs`
    at the end of the single packed circuit `kRunCircuit N w S K`. -/
noncomputable def kJointLaw {F : Type} [Field F] (N w S K : Nat)
    (runs : List (Nat × List Bool)) : F :=
  letI := Semiring.natCast (α := F)
  ((kJointWeight N w S K runs (kRunState N w S K) : Nat) : F) /
    ((2 ^ (kRunState N w S K).hadamards : Nat) : F)

/-- Exact zero-interference product law for `kRunCircuit N w S K`:
    the single packed circuit's Born-rule law equals the `K`-fold product of `jointLawA`. -/
theorem kJointLaw_eq_prod (N w S : Nat) :
    ∀ (K : Nat) (runs : List (Nat × List Bool)),
      runs.length = K →
      kJointLaw (F := F) N w S K runs =
        (runs.map (fun r => jointLawA (F := F) N w S r.1 r.2)).foldl (· * ·) 1
  | 0, [], _ => by
    unfold kJointLaw
    rw [kRunState_eq_pack]
    simp [kJointWeight, packState, Semiring.natCast_one]
    grind
  | K + 1, (a, os) :: runs, hl => by
    have hl' : runs.length = K := by simpa using hl
    unfold kJointLaw
    rw [kRunState_eq_pack, kJointWeight_packState N w S (baseSelectState N w S) (K + 1)
          ((a, os) :: runs) hl,
        packState_hadamards]
    simp only [List.map_cons, foldl_mul_cons]
    have hfoldNat : ∀ (x : Nat) (xs : List Nat),
        (x :: xs).foldl (· * ·) 1 = x * xs.foldl (· * ·) 1 := by
      intro x xs
      have hgen : ∀ (acc : Nat) (l : List Nat), l.foldl (· * ·) acc = acc * l.foldl (· * ·) 1 := by
        intro acc l; induction l generalizing acc with
        | nil => simp
        | cons y ys ih =>
          simp only [List.foldl_cons, Nat.one_mul]
          rw [ih (acc * y), ih y, Nat.mul_assoc]
      simp only [List.foldl_cons, Nat.one_mul]
      exact hgen x xs
    rw [hfoldNat, Semiring.natCast_mul, Nat.succ_mul, Nat.pow_add, Semiring.natCast_mul]
    have ih := kJointLaw_eq_prod N w S K runs hl'
    unfold kJointLaw at ih
    rw [kRunState_eq_pack, kJointWeight_packState N w S (baseSelectState N w S) K runs hl',
        packState_hadamards] at ih
    rw [← ih]
    unfold jointLawA
    have hd1 : (0 : F) < ((2 ^ (baseSelectState N w S).hadamards : Nat) : F) :=
      OrderedRing.pos_natCast_of_pos _ (Nat.two_pow_pos _)
    have hdK : (0 : F) < ((2 ^ (K * (baseSelectState N w S).hadamards) : Nat) : F) :=
      OrderedRing.pos_natCast_of_pos _ (Nat.two_pow_pos _)
    grind

/-- Total probability mass of a single Step-1 run (`jointLawA`) over `(a < 2^w, os)` is `1`. -/
theorem singleRun_mass_eq_one (N w S : Nat) :
    fsum (fun a => ssum (kitSched S (numLevels N)).length (fun os =>
      jointLawA (F := F) N w S a os)) (2 ^ w) = 1 := by
  have h1 : ∀ a, ssum (kitSched S (numLevels N)).length (fun os =>
      jointLawA (F := F) N w S a os) = 1 / ((2 ^ w : Nat) : F) := by
    intro a
    rw [ssum_congr _ _ (fun os => (1 / ((2 ^ w : Nat) : F)) * runLawReg (F := F) N w S a os)
          (fun os _ => jointLawA_eq_unif_mul_runLawReg N w S a os),
        ssum_mul_left, ssum_runLawReg_eq_one]
    grind
  rw [fsum_congr (g := fun _ => (1 / ((2 ^ w : Nat) : F))) (fun a _ => h1 a)]
  have hconst : ∀ (m : Nat) (c : F), fsum (fun _ => c) m = (m : F) * c := by
    intro m c; induction m with
    | zero => simp [fsum, Semiring.natCast_zero]; grind
    | succ m ih => simp only [fsum, ih, Semiring.natCast_succ]; grind
  rw [hconst]
  have h2w : (0 : F) < ((2 ^ w : Nat) : F) :=
    OrderedRing.pos_natCast_of_pos _ (Nat.two_pow_pos _)
  grind

/-- Sum over all `K`-tuples of `(a < 2^w, os : List Bool)` of length `n`. -/
def kRunSum (w n : Nat) : (K : Nat) → (List (Nat × List Bool) → F) → F
  | 0, g => g []
  | K + 1, g =>
    fsum (fun a => ssum n (fun os => kRunSum w n K (fun runs => g ((a, os) :: runs)))) (2 ^ w)

private theorem kRunSum_congr (w n : Nat) : ∀ (K : Nat) (g h : List (Nat × List Bool) → F),
    (∀ runs, runs.length = K → g runs = h runs) → kRunSum w n K g = kRunSum w n K h
  | 0, _, _, H => H [] rfl
  | K + 1, _, _, H => by
    simp only [kRunSum]
    apply fsum_congr; intro a _
    apply ssum_congr; intro os _
    exact kRunSum_congr w n K _ _ (fun runs hl => H ((a, os) :: runs) (by simp [hl]))

private theorem kRunSum_mul_left (w n : Nat) (c : F) : ∀ (K : Nat) (g : List (Nat × List Bool) → F),
    kRunSum w n K (fun runs => c * g runs) = c * kRunSum w n K g
  | 0, _ => rfl
  | K + 1, g => by
    simp only [kRunSum]
    have hf : ∀ (m : Nat) (f : Nat → F), fsum (fun a => c * f a) m = c * fsum f m := by
      intro m f; induction m with
      | zero => simp [fsum]; grind
      | succ m ih => simp only [fsum, ih]; grind
    rw [← hf]
    apply fsum_congr; intro a _
    rw [← ssum_mul_left]
    apply ssum_congr; intro os _
    exact kRunSum_mul_left w n c K (fun runs => g ((a, os) :: runs))

private theorem kRunSum_add (w n : Nat) : ∀ (K : Nat) (g h : List (Nat × List Bool) → F),
    kRunSum w n K (fun runs => g runs + h runs) = kRunSum w n K g + kRunSum w n K h
  | 0, _, _ => rfl
  | K + 1, g, h => by
    simp only [kRunSum]
    have hf : ∀ (m : Nat) (f1 f2 : Nat → F),
        fsum (fun a => f1 a + f2 a) m = fsum f1 m + fsum f2 m := by
      intro m f1 f2; induction m with
      | zero => simp [fsum]; grind
      | succ m ih => simp only [fsum, ih]; grind
    rw [← hf]
    apply fsum_congr; intro a _
    rw [← ssum_add]
    apply ssum_congr; intro os _
    exact kRunSum_add w n K (fun runs => g ((a, os) :: runs)) (fun runs => h ((a, os) :: runs))

/-- Exact probability that at least one of the `K` runs in the single packed circuit
    `kRunCircuit N w S K` succeeds (satisfies `Succ`). -/
theorem kRunSum_some_success (w n : Nat) (L : Nat → List Bool → F) (Succ : Nat → List Bool → Prop)
    (hmass : fsum (fun a => ssum n (fun os => L a os)) (2 ^ w) = 1) :
    ∀ K : Nat,
      kRunSum w n K (fun runs =>
        (runs.map (fun r => L r.1 r.2)).foldl (· * ·) 1 *
        ind (∃ r ∈ runs, Succ r.1 r.2)) =
      1 - (1 - fsum (fun a => ssum n (fun os => L a os * ind (Succ a os))) (2 ^ w)) ^ K := by
  have hf_add : ∀ (m : Nat) (f1 f2 : Nat → F),
      fsum (fun a => f1 a + f2 a) m = fsum f1 m + fsum f2 m := by
    intro m f1 f2; induction m with
    | zero => simp [fsum]; grind
    | succ m ih => simp only [fsum, ih]; grind
  have hf_mul_right : ∀ (m : Nat) (f : Nat → F) (c : F),
      fsum (fun a => f a * c) m = fsum f m * c := by
    intro m f c; induction m with
    | zero => simp [fsum]; grind
    | succ m ih => simp only [fsum, ih]; grind
  have hq : fsum (fun a => ssum n (fun os => L a os * ind (¬ Succ a os))) (2 ^ w) =
      1 - fsum (fun a => ssum n (fun os => L a os * ind (Succ a os))) (2 ^ w) := by
    have h1 := hf_add (2 ^ w)
      (fun a => ssum n (fun os => L a os * ind (¬ Succ a os)))
      (fun a => ssum n (fun os => L a os * ind (Succ a os)))
    have h2 : fsum (fun a =>
        ssum n (fun os => L a os * ind (¬ Succ a os)) +
        ssum n (fun os => L a os * ind (Succ a os))) (2 ^ w) = 1 := by
      rw [← hmass]
      apply fsum_congr; intro a _
      rw [← ssum_add]
      exact ssum_congr n _ _ (fun os _ => by rw [ind_not]; grind)
    grind
  have hall : ∀ K : Nat,
      kRunSum w n K (fun runs =>
        (runs.map (fun r => L r.1 r.2)).foldl (· * ·) 1 *
        ind (∀ r ∈ runs, ¬ Succ r.1 r.2)) =
      (1 - fsum (fun a => ssum n (fun os => L a os * ind (Succ a os))) (2 ^ w)) ^ K := by
    intro K
    induction K with
    | zero =>
      simp only [kRunSum, List.map_nil, List.foldl_nil, Semiring.pow_zero]
      rw [ind_pos (by simp)]; grind
    | succ K ih =>
      simp only [kRunSum]
      have hrew : fsum (fun a => ssum n (fun os =>
          kRunSum w n K (fun runs =>
            (((a, os) :: runs).map (fun r => L r.1 r.2)).foldl (· * ·) 1 *
            ind (∀ r ∈ (a, os) :: runs, ¬ Succ r.1 r.2)))) (2 ^ w) =
          fsum (fun a => ssum n (fun os =>
            (L a os * ind (¬ Succ a os)) *
              kRunSum w n K (fun runs =>
                (runs.map (fun r => L r.1 r.2)).foldl (· * ·) 1 *
                ind (∀ r ∈ runs, ¬ Succ r.1 r.2)))) (2 ^ w) := by
        apply fsum_congr; intro a _
        apply ssum_congr; intro os _
        rw [← kRunSum_mul_left]
        apply kRunSum_congr; intro runs _
        rw [List.map_cons, foldl_mul_cons]
        have e : (∀ r ∈ (a, os) :: runs, ¬ Succ r.1 r.2) ↔
            (¬ Succ a os ∧ ∀ r ∈ runs, ¬ Succ r.1 r.2) := List.forall_mem_cons
        rw [show (ind (∀ r ∈ (a, os) :: runs, ¬ Succ r.1 r.2) : F) =
              ind (¬ Succ a os ∧ ∀ r ∈ runs, ¬ Succ r.1 r.2) from congrArg ind (propext e),
            ind_and]
        grind
      rw [hrew]
      have hstep : fsum (fun a => ssum n (fun os =>
          (L a os * ind (¬ Succ a os)) *
            kRunSum w n K (fun runs =>
              (runs.map (fun r => L r.1 r.2)).foldl (· * ·) 1 *
              ind (∀ r ∈ runs, ¬ Succ r.1 r.2)))) (2 ^ w) =
          fsum (fun a => ssum n (fun os => L a os * ind (¬ Succ a os))) (2 ^ w) *
            kRunSum w n K (fun runs =>
              (runs.map (fun r => L r.1 r.2)).foldl (· * ·) 1 *
              ind (∀ r ∈ runs, ¬ Succ r.1 r.2)) := by
        rw [← hf_mul_right]
        apply fsum_congr; intro a _
        exact ssum_mul_right _ n _
      rw [hstep, ih, hq, Semiring.pow_succ]
      grind
  have htot : ∀ K : Nat,
      kRunSum w n K (fun runs => (runs.map (fun r => L r.1 r.2)).foldl (· * ·) 1) = 1 := by
    intro K
    induction K with
    | zero => rfl
    | succ K ih =>
      simp only [kRunSum]
      have hrew : fsum (fun a => ssum n (fun os =>
          kRunSum w n K (fun runs =>
            (((a, os) :: runs).map (fun r => L r.1 r.2)).foldl (· * ·) 1))) (2 ^ w) =
          fsum (fun a => ssum n (fun os =>
            L a os * kRunSum w n K (fun runs =>
              (runs.map (fun r => L r.1 r.2)).foldl (· * ·) 1))) (2 ^ w) := by
        apply fsum_congr; intro a _
        apply ssum_congr; intro os _
        rw [← kRunSum_mul_left]
        apply kRunSum_congr; intro runs _
        rw [List.map_cons, foldl_mul_cons]
      rw [hrew]
      have hfinal : fsum (fun a => ssum n (fun os =>
          L a os * kRunSum w n K (fun runs =>
            (runs.map (fun r => L r.1 r.2)).foldl (· * ·) 1))) (2 ^ w) =
          fsum (fun a => ssum n (fun os => L a os)) (2 ^ w) := by
        apply fsum_congr; intro a _
        rw [ih]; apply ssum_congr; intro os _; exact Semiring.mul_one (L a os)
      rw [hfinal, hmass]
  intro K
  have hsplit := kRunSum_add w n K
    (fun runs => (runs.map (fun r => L r.1 r.2)).foldl (· * ·) 1 * ind (∃ r ∈ runs, Succ r.1 r.2))
    (fun runs => (runs.map (fun r => L r.1 r.2)).foldl (· * ·) 1 * ind (∀ r ∈ runs, ¬ Succ r.1 r.2))
  have hcomb : kRunSum w n K (fun runs =>
      (runs.map (fun r => L r.1 r.2)).foldl (· * ·) 1 * ind (∃ r ∈ runs, Succ r.1 r.2) +
      (runs.map (fun r => L r.1 r.2)).foldl (· * ·) 1 * ind (∀ r ∈ runs, ¬ Succ r.1 r.2)) = 1 := by
    rw [← htot K]
    apply kRunSum_congr; intro runs _
    by_cases h : ∃ r ∈ runs, Succ r.1 r.2
    · rw [ind_pos h, ind_neg (fun h2 => by obtain ⟨r, hr, hs⟩ := h; exact h2 r hr hs)]; grind
    · rw [ind_neg h, ind_pos (fun r hr hs => h ⟨r, hr, hs⟩)]; grind
  rw [hcomb, hall] at hsplit
  grind

/-- Elementary ordered-field Bernoulli amplification:
    for `0 ≤ p ≤ 1` and `2 ≤ (K : F) * p`, `2 / 3 ≤ 1 - (1 - p) ^ K`. -/
theorem bernoulli_amplify_two_thirds {p : F} {K : Nat}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hKp : (2 : F) ≤ (K : F) * p) :
    (2 / 3 : F) ≤ 1 - (1 - p) ^ K := by
  have hbern : ∀ k : Nat, (1 : F) + (k : F) * p ≤ (1 + p) ^ k := by
    intro k; induction k with
    | zero => simp [Semiring.pow_zero, Semiring.natCast_zero]; grind
    | succ k ih =>
      rw [Semiring.pow_succ, Semiring.natCast_succ]
      have h1 : ((1 : F) + (k : F) * p) * (1 + p) ≤ (1 + p) ^ k * (1 + p) :=
        OrderedRing.mul_le_mul_of_nonneg_right ih (by grind)
      have h2 : (0 : F) ≤ (k : F) * (p * p) :=
        OrderedRing.mul_nonneg OrderedRing.natCast_nonneg (OrderedRing.mul_nonneg hp0 hp0)
      have h3 : (1 : F) + ((k : F) + 1) * p ≤ ((1 : F) + (k : F) * p) * (1 + p) := by grind
      exact Std.le_trans h3 h1
  have hpow0_all : ∀ m : Nat, (0 : F) ≤ (1 - p) ^ m := by
    intro m; induction m with
    | zero => simp [Semiring.pow_zero]; grind
    | succ m ihm => rw [Semiring.pow_succ]; exact OrderedRing.mul_nonneg ihm (by grind)
  have hprod : ∀ k : Nat, (1 - p) ^ k * (1 + p) ^ k ≤ (1 : F) := by
    intro k; induction k with
    | zero => simp [Semiring.pow_zero]; grind
    | succ k ih =>
      rw [Semiring.pow_succ, Semiring.pow_succ]
      have hsq : (1 - p) * (1 + p) ≤ (1 : F) := by
        have : (0 : F) ≤ p * p := OrderedRing.mul_nonneg hp0 hp0
        grind
      have h0 : (0 : F) ≤ (1 - p) * (1 + p) :=
        OrderedRing.mul_nonneg (by grind) (by grind)
      have hrearr : (1 - p) ^ k * (1 - p) * ((1 + p) ^ k * (1 + p)) =
          ((1 - p) ^ k * (1 + p) ^ k) * ((1 - p) * (1 + p)) := by grind
      rw [hrearr]
      exact Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_right ih h0) (by grind)
  have h3 : (1 - p) ^ K * (3 : F) ≤ (1 : F) := by
    have hle : (3 : F) ≤ (1 + p) ^ K := Std.le_trans (by grind) (hbern K)
    exact Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_left hle (hpow0_all K)) (hprod K)
  grind

/-- Single-run success probability of `baseSelectCircuit N w S` is at most `1`. -/
private theorem singleRun_succ_le_one (T : TrigModel F) (N w S : Nat) :
    fsum (fun a => ssum (kitSched S (numLevels N)).length (fun os =>
      jointLawA (F := F) N w S a os * ind (FactorSuccess T N S a os))) (2 ^ w) ≤ 1 := by
  rw [← singleRun_mass_eq_one (F := F) N w S]
  have hf_le : ∀ (m : Nat) (f1 f2 : Nat → F), (∀ i < m, f1 i ≤ f2 i) → fsum f1 m ≤ fsum f2 m := by
    intro m f1 f2 h; induction m with
    | zero => exact Std.IsPreorder.le_refl _
    | succ m ih =>
      have h0 := ih (fun i hi => h i (by omega))
      have h1 := h m (by omega)
      simp only [fsum]; grind
  have hs_le : ∀ (n : Nat) (g1 g2 : List Bool → F), (∀ os, g1 os ≤ g2 os) → ssum n g1 ≤ ssum n g2 := by
    intro n; induction n with
    | zero => intro g1 g2 h; exact h []
    | succ n ih =>
      intro g1 g2 h
      have h0 := ih (fun os => g1 (false :: os)) (fun os => g2 (false :: os)) (fun os => h _)
      have h1 := ih (fun os => g1 (true :: os)) (fun os => g2 (true :: os)) (fun os => h _)
      simp only [ssum]; grind
  apply hf_le; intro a _
  apply hs_le; intro os
  have hnn : (0 : F) ≤ jointLawA (F := F) N w S a os := by
    rw [jointLawA_eq_unif_mul_runLawReg]
    have h2 : (0 : F) < ((2 ^ w : Nat) : F) :=
      OrderedRing.pos_natCast_of_pos _ (Nat.two_pow_pos _)
    have h1 : (0 : F) ≤ 1 / ((2 ^ w : Nat) : F) := by
      rw [Field.div_eq_mul_inv, Semiring.one_mul]
      exact Std.le_of_lt ((Field.IsOrdered.inv_pos_iff (a := _)).mpr h2)
    have hr : (0 : F) ≤ runLawReg (F := F) N w S a os := by
      unfold runLawReg
      have hn1 : (0 : F) ≤ ((branchWeightK (kitSched S (numLevels N)).length os
          (evalQGates (buildK (fun K => ctrlUICReg N (Nat.log2 K) w) (kitSched S (numLevels N)))
            (inputK (kitSched S (numLevels N)).length (CState.basis (inpReg w a 1)))) : Nat) : F) :=
        OrderedRing.natCast_nonneg
      have hn2 : (0 : F) < ((2 ^ (evalQGates (buildK (fun K => ctrlUICReg N (Nat.log2 K) w)
          (kitSched S (numLevels N)))
          (inputK (kitSched S (numLevels N)).length (CState.basis (inpReg w a 1)))).hadamards : Nat) : F) :=
        OrderedRing.pos_natCast_of_pos _ (Nat.two_pow_pos _)
      rw [Field.div_eq_mul_inv]
      exact OrderedRing.mul_nonneg hn1
        (Std.le_of_lt ((Field.IsOrdered.inv_pos_iff (a := _)).mpr hn2))
    exact OrderedRing.mul_nonneg h1 hr
  by_cases hs : FactorSuccess T N S a os
  · rw [ind_pos hs]; grind
  · rw [ind_neg hs]; grind

/-- **Stage 4 Step 2 (K-Run Amplification) Headline Theorem (CLOSED):**
    For every odd composite non-prime-power `N = m * n` (`3 ≤ m`, `3 ≤ n`, `Nat.Coprime m n`),
    tight width `2 ^ (w - 1) < N` with `N ≤ 2 ^ w`, Kitaev parameters
    `24 * numLevels N ≤ 2 ^ μ`, `256 * μ ≤ S`, and explicit repetition count
    **`K = 10 * (Nat.log2 N + 1)`** (`O(log N)`):

    1. The **single packed quantum circuit** `kRunCircuit N w S K` (on `step1Wires N w S * K`
       disjoint wires, starting from the single computational basis state `kRunInit N w S K`,
       with zero classical random tape and zero classical `a`) produces at least one
       factor-yielding run with Born-rule probability **`≥ 2 / 3`**.
    2. **Soundness:** Whenever any run `(a, os)` in the measured `K`-tuple satisfies
       `FactorSuccess T N S a os`, there exists a nontrivial divisor `g` of `N`
       (`2 ≤ g ∧ g < N ∧ g ∣ N`).

    (Polynomial-time classical uniformity / `UniformBQP` emitter remains gated for the next
    milestone; does **NOT** claim `P = BQP`.) -/
theorem stage4_krun_amplified_factoring
    (T : TrigModel F) {N m n w : Nat}
    (hNeq : N = m * n) (hm : 3 ≤ m) (hn : 3 ≤ n) (hcop : Nat.Coprime m n)
    (hNw : N ≤ 2 ^ w) (hTight : 2 ^ (w - 1) < N)
    (S μ : Nat) (hL : 24 * numLevels N ≤ 2 ^ μ) (hS : 256 * μ ≤ S) :
    let K := 10 * (Nat.log2 N + 1)
    (2 / 3 : F) ≤
      kRunSum w (kitSched S (numLevels N)).length K (fun runs =>
        kJointLaw (F := F) N w S K runs *
        ind (∃ r ∈ runs, FactorSuccess T N S r.1 r.2)) ∧
    ∀ runs : List (Nat × List Bool), (∃ r ∈ runs, FactorSuccess T N S r.1 r.2) →
      ∃ g, 2 ≤ g ∧ g < N ∧ g ∣ N := by
  have h1 := stage4_random_base_single_run (F := F) T hNeq hm hn hcop hNw hTight S μ hL hS
  set K := 10 * (Nat.log2 N + 1)
  refine ⟨?_, fun runs ⟨r, _, hfs⟩ => h1.2 r.1 r.2 hfs⟩
  have hrew : kRunSum w (kitSched S (numLevels N)).length K (fun runs =>
      kJointLaw (F := F) N w S K runs *
      ind (∃ r ∈ runs, FactorSuccess T N S r.1 r.2)) =
      kRunSum w (kitSched S (numLevels N)).length K (fun runs =>
        (runs.map (fun (r : Nat × List Bool) => jointLawA (F := F) N w S r.1 r.2)).foldl (· * ·) 1 *
        ind (∃ r ∈ runs, FactorSuccess T N S r.1 r.2)) := by
    apply kRunSum_congr; intro runs hl
    rw [kJointLaw_eq_prod N w S K runs hl]
  rw [hrew, kRunSum_some_success w (kitSched S (numLevels N)).length
    (fun a os => jointLawA (F := F) N w S a os)
    (fun a os => FactorSuccess T N S a os)
    (singleRun_mass_eq_one N w S) K]
  set p : F := fsum (fun a => ssum (kitSched S (numLevels N)).length (fun os =>
    jointLawA (F := F) N w S a os * ind (FactorSuccess T N S a os))) (2 ^ w)
  have hLpos : (0 : F) < ((Nat.log2 N + 1 : Nat) : F) :=
    OrderedRing.pos_natCast_of_pos _ (Nat.succ_pos _)
  have hfloor : ((5 / 24 : F) / ((Nat.log2 N + 1 : Nat) : F)) ≤ p := h1.1
  have hp0 : (0 : F) ≤ p := by
    have h0 : (0 : F) ≤ (5 / 24 : F) / ((Nat.log2 N + 1 : Nat) : F) := by
      rw [Field.div_eq_mul_inv]
      exact OrderedRing.mul_nonneg (by grind)
        (Std.le_of_lt ((Field.IsOrdered.inv_pos_iff (a := _)).mpr hLpos))
    exact Std.le_trans h0 hfloor
  have hp1 : p ≤ 1 := singleRun_succ_le_one T N w S
  have hKp : (2 : F) ≤ (K : F) * p := by
    have hKeq : (K : F) = (10 : F) * ((Nat.log2 N + 1 : Nat) : F) := by
      show ((10 * (Nat.log2 N + 1) : Nat) : F) = _
      rw [Semiring.natCast_mul]
      have h10 : ((10 : Nat) : F) = (10 : F) := by grind
      rw [h10]
    have hKnn : (0 : F) ≤ (K : F) := OrderedRing.natCast_nonneg
    have hmul := OrderedRing.mul_le_mul_of_nonneg_left hfloor hKnn
    have h25 : (2 : F) ≤ (K : F) * ((5 / 24 : F) / ((Nat.log2 N + 1 : Nat) : F)) := by
      rw [hKeq]; grind
    exact Std.le_trans h25 hmul
  exact bernoulli_amplify_two_thirds hp0 hp1 hKp

end KRunProb

end Arith
end Stage4
end PvsBQP
