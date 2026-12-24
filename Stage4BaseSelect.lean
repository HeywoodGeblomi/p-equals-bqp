import Stage4RegA
import ShorDensity
import Properties

/-!
# Stage 4 Step 1: Uniform Quantum Base Selection & Single-Run Factoring Lower Bound

Closes all three Stage 4 Step 1 items locally (zero `sorry`, zero `admit`, zero `native_decide`):
1. **Prerequisite (a) (`CtrlUICRegisterSourcedAOpen`) — CLOSED** in `Stage4RegA.lean`:
   `ctrlUICReg N j w` reads `a` from the quantum register `icAb w` (classical `a` removed;
   only `N` is X-loaded), preserves `icAb w` read-only on every computational basis state
   (`mulLICReg_no_write_Ab`), and re-proves `setupICReg_frame`, `ctrlUICReg_spec`,
   `stage3_single_run_inCircuit_reg_invlog`, and `stage3_amplified_inCircuit_reg`.
2. **Prerequisite (b) (`TightWidthHypothesisOpen`) — CLOSED**:
   The tight-width hypothesis `2 ^ (w - 1) < N` (alongside `N ≤ 2 ^ w`) is threaded
   explicitly into the Step 1 theorems (`stage4_random_base_single_run`).
3. **Step 1 (`Stage4RandomBaseSelectOpen`) — CLOSED**:
   - `baseSelectCircuit N w S` prepares a uniform `w`-bit superposition over `a < 2^w`
     via `w` Hadamard gates (`hadamardA w n`) on `icAb w`, followed by the classical-`a`-free
     Kitaev schedule `buildK (fun K => ctrlUICReg N (Nat.log2 K) w) (kitSched S (numLevels N))`.
   - Because `buildK` never writes to `icAb w` (`buildK_no_target_Ab`), branches for different
     `a < 2^w` do not interfere (`jointLawA_eq_unif_mul_runLawReg`).
   - Three-way branch split on `a < 2^w`:
     (i) out-of-range (`a < 2 ∨ N ≤ a`),
     (ii) lucky non-coprime (`2 ≤ a ∧ a < N ∧ Nat.gcd a N ≠ 1`, yielding `g = Nat.gcd a N`
          with probability `1` by unitarity `ssum_runLawReg_eq_one`),
     (iii) coprime (`2 ≤ a ∧ a < N ∧ Nat.gcd a N = 1`, where good bases succeed with
          probability `≥ (5/6) / (Nat.log2 N + 1)` via `stage3_single_run_inCircuit_reg_invlog`).
   - For odd composite non-prime-power `N = m * n` (`3 ≤ m`, `3 ≤ n`, `Nat.Coprime m n`)
     and tight width `2 ^ (w - 1) < N`, `stage4_random_base_single_run` proves the explicit
     single-run factor-finding lower bound `(5 / 24) / (Nat.log2 N + 1)`.

**Explicitly gated for the next milestone (not attempted here):**
- K-run amplification packing into a single circuit with constant success probability `≥ 2/3`.
- Polynomial-time classical uniformity (`UniformBQP`) emitter.
- Does **NOT** claim `P = BQP`.
-/

namespace PvsBQP
namespace Stage4
namespace Arith

open RealEnc Kitaev Lean.Grind Analytic

/-! ### 1. Wire indexing and Hadamard base-preparation circuit -/

/-- Re-export: Stage 2 level count is covered by the in-circuit budget. -/
theorem stage4_jBudget_covers_numLevels (N w : Nat) (hNw : N ≤ 2 ^ w) :
    numLevels N ≤ jBudget w :=
  numLevels_le_jBudget N w hNw

/-- Wire index of bit `t < w` of the `a`-register (`icAb w`) inside the full
    `(w + kIC w) + 1 + 1 + n` Kitaev circuit wire layout:
    `n` control wires (`0 .. n-1`), `I` (`n`), `w_ctrl` (`n+1`), `kW w` leading ancillas,
    then the `w` wires of `icAb w`. -/
def aWire (w n : Nat) (t : Fin w) : Fin ((w + kIC w) + 1 + 1 + n) :=
  ⟨n + 1 + icAb w + t.val, by
    have ht := t.isLt
    unfold icAb kIC; omega⟩

/-- Target wire of a `QGate`. -/
def qGateTarget {m : Nat} : QGate m → Fin m
  | .x t => t
  | .cnot _ t _ => t
  | .toffoli _ _ t _ _ => t
  | .h t => t

theorem qGateTarget_liftGate {m : Nat} (g : QGate m) :
    (qGateTarget (liftGate g)).val = (qGateTarget g).val + 1 := by
  cases g <;> rfl

theorem qGateTarget_liftN {m : Nat} : ∀ (k : Nat) (g : QGate m),
    (qGateTarget (liftN k g)).val = (qGateTarget g).val + k
  | 0, g => by simp [liftN]
  | k + 1, g => by
    simp only [liftN, qGateTarget_liftGate, qGateTarget_liftN k g]
    omega

/-- Apply Hadamard to the first `k` wires of `icAb w`. -/
def hadamardAAux (w n : Nat) : (k : Nat) → k ≤ w → List (QGate ((w + kIC w) + 1 + 1 + n))
  | 0, _ => []
  | k + 1, hk =>
    hadamardAAux w n k (by omega) ++ [.h (aWire w n ⟨k, hk⟩)]

/-- Hadamard preparation on all `w` wires of the `a`-register. -/
def hadamardA (w n : Nat) : List (QGate ((w + kIC w) + 1 + 1 + n)) :=
  hadamardAAux w n w (Nat.le_refl w)

/-- Stage 4 Step 1 circuit: Hadamard superposition on `a`, followed by the
    classical-`a`-independent Kitaev schedule `buildK`. -/
def baseSelectCircuit (N w S : Nat) :
    List (QGate ((w + kIC w) + 1 + 1 + (kitSched S (numLevels N)).length)) :=
  hadamardA w (kitSched S (numLevels N)).length ++
    buildK (fun K => ctrlUICReg N (Nat.log2 K) w) (kitSched S (numLevels N))

/-- Initial computational basis state for `baseSelectCircuit`: all `n` control wires `|0⟩`,
    `I = |0⟩`, `w_ctrl = |0⟩`, `a`-register `|0⟩`, ancillas `|0⟩`, data register `|1⟩`. -/
def baseSelectInit (w n : Nat) : QState ((w + kIC w) + 1 + 1 + n) :=
  inputK n (CState.basis (inpReg w 0 1))

/-- Final quantum state of `baseSelectCircuit N w S`. -/
def baseSelectState (N w S : Nat) :
    QState ((w + kIC w) + 1 + 1 + (kitSched S (numLevels N)).length) :=
  evalQGates (baseSelectCircuit N w S) (baseSelectInit w (kitSched S (numLevels N)).length)

/-! ### 2. Generic slice independence and read-only `icAb` across `buildK` -/

/-- Restrict a quantum state's amplitudes to basis states satisfying `P`. -/
def restrictState {m : Nat} (P : Bits m → Prop) [DecidablePred P] (st : QState m) : QState m where
  amp := fun bs => if P bs then st.amp bs else 0
  hadamards := st.hadamards

theorem Bits.flip_eq_set {m : Nat} (bs : Bits m) (i : Fin m) :
    bs.flip i = bs.set i !(bs.get i) := rfl

theorem applyQGate_restrict {m : Nat} (P : Bits m → Prop) [DecidablePred P]
    (g : QGate m) (st : QState m)
    (hP : ∀ (bs : Bits m) (b : Bool), P (bs.set (qGateTarget g) b) ↔ P bs) :
    applyQGate g (restrictState P st) = restrictState P (applyQGate g st) := by
  have hflip : ∀ bs : Bits m, P (bs.flip (qGateTarget g)) ↔ P bs := fun bs => by
    rw [Bits.flip_eq_set]; exact hP bs !(bs.get (qGateTarget g))
  apply QState.ext'
  · intro bs
    cases g with
    | x t =>
      simp only [applyQGate, restrictState, qGateTarget] at hflip ⊢
      by_cases h : P bs
      · simp [h, (hflip bs).mpr h]
      · simp [h, mt (hflip bs).mp h]
    | cnot c t _ =>
      simp only [applyQGate, restrictState, qGateTarget] at hflip ⊢
      by_cases h : P bs
      · cases bs.get c <;> simp [h, (hflip bs).mpr h]
      · cases bs.get c <;> simp [h, mt (hflip bs).mp h]
    | toffoli c1 c2 t _ _ =>
      simp only [applyQGate, restrictState, qGateTarget] at hflip ⊢
      by_cases h : P bs
      · cases bs.get c1 <;> cases bs.get c2 <;> simp [h, (hflip bs).mpr h]
      · cases bs.get c1 <;> cases bs.get c2 <;> simp [h, mt (hflip bs).mp h]
    | h t =>
      simp only [applyQGate, restrictState, qGateTarget] at hP ⊢
      by_cases h : P bs
      · cases bs.get t <;> simp [h, (hP bs false).mpr h, (hP bs true).mpr h]
      · cases bs.get t <;> simp [h, mt (hP bs false).mp h, mt (hP bs true).mp h]
  · cases g <;> rfl

theorem evalQGates_restrict {m : Nat} (P : Bits m → Prop) [DecidablePred P]
    (gs : List (QGate m)) (st : QState m)
    (hP : ∀ g ∈ gs, ∀ (bs : Bits m) (b : Bool), P (bs.set (qGateTarget g) b) ↔ P bs) :
    evalQGates gs (restrictState P st) = restrictState P (evalQGates gs st) := by
  induction gs generalizing st with
  | nil => rfl
  | cons g gs ih =>
    simp only [evalQGates, List.foldl_cons]
    rw [applyQGate_restrict P g st (hP g (List.mem_cons_self ..))]
    exact ih (applyQGate g st) (fun g' hg' => hP g' (List.mem_cons_of_mem g hg'))

theorem evalQGates_amp_indep_hadamards {m : Nat} (gs : List (QGate m))
    (amp : Bits m → Int) (h1 h2 : Nat) :
    (evalQGates gs ⟨amp, h1⟩).amp = (evalQGates gs ⟨amp, h2⟩).amp := by
  induction gs generalizing amp h1 h2 with
  | nil => rfl
  | cons g gs ih =>
    simp only [evalQGates, List.foldl_cons]
    cases g <;> exact ih _ _ _

theorem evalQGates_hadamards_shift {m : Nat} (gs : List (QGate m))
    (amp : Bits m → Int) (h d : Nat) :
    (evalQGates gs ⟨amp, h + d⟩).hadamards = (evalQGates gs ⟨amp, h⟩).hadamards + d := by
  induction gs generalizing amp h with
  | nil => rfl
  | cons g gs ih =>
    simp only [evalQGates, List.foldl_cons]
    cases g with
    | x t => exact ih _ h
    | cnot c t _ => exact ih _ h
    | toffoli c1 c2 t _ _ => exact ih _ h
    | h t =>
      have e : h + d + 1 = (h + 1) + d := by omega
      simp only [applyQGate, e]
      exact ih _ (h + 1)

private theorem toQ_targets {m : Nat} (g : AG) :
    ∀ q ∈ AG.toQ m g, (qGateTarget q).val = g.tgt := by
  cases g with
  | x t =>
    intro q hq; simp only [AG.toQ] at hq
    split at hq
    · rcases List.mem_singleton.mp hq with rfl; rfl
    · cases hq
  | cx c t =>
    intro q hq; simp only [AG.toQ] at hq
    split at hq
    · rcases List.mem_singleton.mp hq with rfl; rfl
    · cases hq
  | ccx a b t =>
    intro q hq; simp only [AG.toQ] at hq
    split at hq
    · rcases List.mem_singleton.mp hq with rfl; rfl
    · cases hq

private theorem compile_targets {m : Nat} (gs : List AG) :
    ∀ q ∈ compile m gs, ∃ g ∈ gs, (qGateTarget q).val = g.tgt := by
  intro q hq
  obtain ⟨g, hg, hq'⟩ := List.mem_flatMap.mp hq
  exact ⟨g, hg, toQ_targets g q hq'⟩

/-- No gate in `ctrlUICReg N j w` targets any wire in `[icAb w, icAb w + w)`. -/
theorem ctrlUICReg_no_target_Ab (N j w : Nat) :
    ∀ q ∈ ctrlUICReg N j w,
      ¬ (icAb w ≤ (qGateTarget q).val ∧ (qGateTarget q).val < icAb w + w) := by
  intro q hq
  obtain ⟨g, hg, heq⟩ := compile_targets _ q hq
  rw [heq]
  exact mulLICReg_no_write_Ab N j w g hg

private theorem cosTest_no_target {m : Nat} (gs : List (QGate (m + 1))) (lo hi : Nat)
    (hlo : 1 ≤ lo)
    (hgs : ∀ q ∈ gs, ¬ (lo ≤ (qGateTarget q).val ∧ (qGateTarget q).val < hi)) :
    ∀ q ∈ cosTest gs, ¬ (lo ≤ (qGateTarget q).val ∧ (qGateTarget q).val < hi) := by
  intro q hq
  simp only [cosTest, List.mem_append, List.mem_singleton] at hq
  rcases hq with (rfl | hq) | rfl
  · simp [hC, qGateTarget]; omega
  · exact hgs q hq
  · simp [hC, qGateTarget]; omega

private theorem cSdag_target_zero {m : Nat} (c : Fin m) :
    ∀ q ∈ cSdag c, (qGateTarget q).val = 0 := by
  intro q hq
  simp only [cSdag, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> rfl

private theorem sinTest_no_target {m : Nat} (gs : List (QGate (m + 1))) (lo hi : Nat)
    (hlo : 1 ≤ lo)
    (hgs : ∀ q ∈ gs, ¬ (lo ≤ (qGateTarget q).val ∧ (qGateTarget q).val < hi)) :
    ∀ q ∈ sinTest gs, ¬ (lo + 1 ≤ (qGateTarget q).val ∧ (qGateTarget q).val < hi + 1) := by
  have hliftH : (qGateTarget (liftGate (hC m))).val = 1 := by
    rw [qGateTarget_liftGate]; rfl
  intro q hq
  simp only [sinTest, List.mem_append, List.mem_singleton, List.mem_map] at hq
  rcases hq with ((rfl | hq) | ⟨q', hq', rfl⟩) | rfl
  · rw [hliftH]; omega
  · have := cSdag_target_zero _ q hq; omega
  · have := hgs q' hq'
    rw [qGateTarget_liftGate]; omega
  · rw [hliftH]; omega

private theorem testGates_no_target {m : Nat} (gsOf : Nat → List (QGate (m + 1)))
    (t : Nat × Bool) (lo hi : Nat) (hlo : 1 ≤ lo)
    (hgs : ∀ q ∈ gsOf t.1, ¬ (lo ≤ (qGateTarget q).val ∧ (qGateTarget q).val < hi)) :
    ∀ q ∈ testGates gsOf t, ¬ (lo + 1 ≤ (qGateTarget q).val ∧ (qGateTarget q).val < hi + 1) := by
  unfold testGates
  cases t.2 with
  | true => exact sinTest_no_target (gsOf t.1) lo hi hlo hgs
  | false =>
    intro q hq
    obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
    have := cosTest_no_target (gsOf t.1) lo hi hlo hgs q' hq'
    rw [qGateTarget_liftGate]; omega

private theorem wIdx_val (m : Nat) : ∀ n : Nat, (wIdx m n).val = n + 1
  | 0 => rfl
  | n + 1 => by simp [wIdx, wIdx_val m n]

private theorem swapGates_targets (m n : Nat) :
    ∀ q ∈ swapGates m n, (qGateTarget q).val ≤ n + 2 := by
  intro q hq
  simp only [swapGates, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · simp [qGateTarget]
  · simp [qGateTarget, wIdx_val]

/-- No gate in `buildK (fun K => ctrlUICReg N (Nat.log2 K) w) ts` targets any wire of `icAb w`. -/
theorem buildK_no_target_Ab (N w : Nat) : ∀ (ts : List (Nat × Bool)),
    ∀ q ∈ buildK (fun K => ctrlUICReg N (Nat.log2 K) w) ts,
      ¬ (ts.length + 1 + icAb w ≤ (qGateTarget q).val ∧
         (qGateTarget q).val < ts.length + 1 + icAb w + w)
  | [] => by intro q hq; cases hq
  | t :: ts => by
    intro q hq
    simp only [buildK, List.mem_append, List.mem_map] at hq
    simp only [List.length_cons]
    rcases hq with (⟨q', hq', rfl⟩ | hq) | ⟨q', hq', rfl⟩
    · have h1 := testGates_no_target (fun K => ctrlUICReg N (Nat.log2 K) w) t
        (icAb w) (icAb w + w) (by unfold icAb; omega)
        (ctrlUICReg_no_target_Ab N (Nat.log2 t.1) w) q' hq'
      rw [qGateTarget_liftN]
      omega
    · have h2 := swapGates_targets (w + kIC w) ts.length q hq
      have h3 : 2 ≤ icAb w := by unfold icAb kW; omega
      omega
    · have ih := buildK_no_target_Ab N w ts q' hq'
      rw [qGateTarget_liftGate]
      omega

/-! ### 3. Hadamard superposition and exact branch probability identity -/

/-- Basis state predicate: the `w` wires of `icAb w` hold the binary encoding of `a`. -/
def inBranchA (w n a : Nat) (bs : Bits ((w + kIC w) + 1 + 1 + n)) : Prop :=
  ∀ t : Fin w, bs.get (aWire w n t) = natBit a t.val

instance (w n a : Nat) : DecidablePred (inBranchA w n a) := fun bs =>
  inferInstanceAs (Decidable (∀ t : Fin w, bs.get (aWire w n t) = natBit a t.val))

theorem inBranchA_set_outside {w n a : Nat} {i : Fin ((w + kIC w) + 1 + 1 + n)}
    (hi : ¬ (n + 1 + icAb w ≤ i.val ∧ i.val < n + 1 + icAb w + w))
    (bs : Bits ((w + kIC w) + 1 + 1 + n)) (b : Bool) :
    inBranchA w n a (bs.set i b) ↔ inBranchA w n a bs := by
  have hne : ∀ t : Fin w, i ≠ aWire w n t := fun t heq => by
    have hv := congrArg Fin.val heq
    simp only [aWire] at hv
    exact hi ⟨by omega, by omega⟩
  constructor <;> intro h t
  · have := h t; rwa [Bits.get_set_ne bs (hne t)] at this
  · rw [Bits.get_set_ne bs (hne t)]; exact h t

/-- Exact basis state corresponding to `inputK n (CState.basis (inpReg w a 1))`. -/
def initBasisBits (w n a : Nat) : Bits ((w + kIC w) + 1 + 1 + n) :=
  withPrefix (List.replicate n false) n (.cons false (.cons false (inpReg w a 1)))

private theorem withPrefix_get_add {m : Nat} : ∀ (n : Nat) (os : List Bool)
    (x : Bits m) (i : Fin m),
    os.length = n →
    (withPrefix os n x).get ⟨n + i.val, by omega⟩ = x.get i
  | 0, [], x, i, _ => by simp [withPrefix]
  | n + 1, b :: os, x, i, hl => by
    have hl' : os.length = n := by simpa using hl
    have heq : (⟨n + 1 + i.val, by omega⟩ : Fin (m + (n + 1))) =
        (⟨n + i.val, by omega⟩ : Fin (m + n)).succ := by
      apply Fin.ext; simp; omega
    rw [heq]
    simp only [withPrefix]
    exact withPrefix_get_add n os x i hl'

private theorem padBits_get_lt {k m : Nat} : ∀ (xs : Bits k) (ys : Bits m) (i : Fin k),
    (padBits k xs ys).get ⟨i.val, by omega⟩ = xs.get i
  | .nil, _, i => Fin.elim0 i
  | .cons _ _, _, ⟨0, _⟩ => rfl
  | .cons _ xs, ys, ⟨i + 1, h⟩ =>
    padBits_get_lt xs ys ⟨i, Nat.lt_of_succ_lt_succ h⟩

private theorem mkBits_get : ∀ (n : Nat) (f : Nat → Bool) (i : Fin n),
    (mkBits n f).get i = f i.val
  | 0, _, i => Fin.elim0 i
  | _ + 1, _, ⟨0, _⟩ => rfl
  | n + 1, f, ⟨i + 1, h⟩ =>
    mkBits_get n (fun j => f (j + 1)) ⟨i, Nat.lt_of_succ_lt_succ h⟩

private theorem kW_add_lt_kIC (w : Nat) (t : Fin w) : kW w + t.val < kIC w := by
  have := t.isLt; unfold kIC; omega

private theorem inpReg_get_a (w a v : Nat) (t : Fin w) :
    (inpReg w a v).get ⟨kW w + t.val, by have := kW_add_lt_kIC w t; omega⟩ = natBit a t.val := by
  unfold inpReg ancA
  have ht := t.isLt
  have h1 := padBits_get_lt (mkBits (kIC w) (fun i =>
    if kW w ≤ i ∧ i < kW w + w then natBit a (i - kW w) else false))
    (natBits w v) ⟨kW w + t.val, kW_add_lt_kIC w t⟩
  rw [h1, mkBits_get]
  simp [show kW w ≤ kW w + t.val by omega, show kW w + t.val < kW w + w by omega]

theorem initBasisBits_get_a (w n a : Nat) (t : Fin w) :
    (initBasisBits w n a).get (aWire w n t) = natBit a t.val := by
  have hlt := kW_add_lt_kIC w t
  have h1lt : 1 + icAb w + t.val < (w + kIC w) + 1 + 1 := by unfold icAb; omega
  have h2lt : icAb w + t.val < (w + kIC w) + 1 := by unfold icAb; omega
  unfold initBasisBits aWire
  have hidx : (⟨n + 1 + icAb w + t.val, by omega⟩ : Fin ((w + kIC w) + 1 + 1 + n)) =
      ⟨n + (1 + icAb w + t.val), by omega⟩ := by
    apply Fin.ext; simp; omega
  rw [hidx, withPrefix_get_add n _ _ ⟨1 + icAb w + t.val, h1lt⟩ List.length_replicate]
  have h2 : (⟨1 + icAb w + t.val, h1lt⟩ : Fin ((w + kIC w) + 1 + 1)) =
      (⟨icAb w + t.val, h2lt⟩ : Fin ((w + kIC w) + 1)).succ := by
    apply Fin.ext; simp; omega
  have h3 : (⟨icAb w + t.val, h2lt⟩ : Fin ((w + kIC w) + 1)) =
      (⟨kW w + t.val, by omega⟩ : Fin (w + kIC w)).succ := by
    apply Fin.ext; simp [icAb]; omega
  rw [h2]; change (Bits.cons false (inpReg w a 1)).get ⟨icAb w + t.val, h2lt⟩ = natBit a t.val
  rw [h3]; exact inpReg_get_a w a 1 t

theorem initBasisBits_inBranchA (w n a : Nat) :
    inBranchA w n a (initBasisBits w n a) :=
  initBasisBits_get_a w n a

private theorem Bits.ext_get {m : Nat} : ∀ (x y : Bits m),
    (∀ i : Fin m, x.get i = y.get i) → x = y
  | .nil, .nil, _ => rfl
  | .cons a xs, .cons b ys, h => by
    have h0 := h ⟨0, Nat.succ_pos _⟩
    simp only [Bits.get] at h0
    subst h0
    congr 1
    exact Bits.ext_get xs ys (fun i => h i.succ)

private theorem withPrefix_get_lt {m : Nat} : ∀ (n : Nat) (os : List Bool)
    (x : Bits m) (i : Fin n) (hl : os.length = n),
    (withPrefix os n x).get ⟨i.val, by omega⟩ = os.get (i.cast hl.symm)
  | 0, [], _, i, _ => Fin.elim0 i
  | n + 1, b :: os, x, ⟨0, _⟩, _ => rfl
  | n + 1, b :: os, x, ⟨i + 1, h⟩, hl =>
    withPrefix_get_lt n os x ⟨i, Nat.lt_of_succ_lt_succ h⟩ (by simpa using hl)

private theorem padBits_get_ge {m : Nat} : ∀ (k : Nat) (xs : Bits k) (ys : Bits m) (i : Fin m),
    (padBits k xs ys).get ⟨k + i.val, by omega⟩ = ys.get i
  | 0, .nil, ys, i => by simp [padBits]
  | k + 1, .cons b xs, ys, i => by
    have h : (⟨(k + 1) + i.val, by omega⟩ : Fin (m + (k + 1))) =
        (⟨k + i.val, by omega⟩ : Fin (m + k)).succ := by
      apply Fin.ext; simp; omega
    rw [h]; simp only [padBits]
    exact padBits_get_ge k xs ys i

private theorem inpReg_get_outside (w a1 a2 : Nat) (j : Fin (w + kIC w))
    (hj : ¬ (kW w ≤ j.val ∧ j.val < kW w + w)) :
    (inpReg w a1 1).get j = (inpReg w a2 1).get j := by
  unfold inpReg ancA
  by_cases hlt : j.val < kIC w
  · have hjeq : j = ⟨(⟨j.val, hlt⟩ : Fin (kIC w)).val, by omega⟩ := rfl
    rw [hjeq, padBits_get_lt _ _ ⟨j.val, hlt⟩, padBits_get_lt _ _ ⟨j.val, hlt⟩,
        mkBits_get, mkBits_get]
    simp [hj]
  · have hr : j.val - kIC w < w := by omega
    have hjeq : j = ⟨kIC w + (⟨j.val - kIC w, hr⟩ : Fin w).val, by omega⟩ := by
      apply Fin.ext; simp; omega
    rw [hjeq, padBits_get_ge _ _ _ ⟨j.val - kIC w, hr⟩,
        padBits_get_ge _ _ _ ⟨j.val - kIC w, hr⟩]

private theorem cons2_inpReg_get_outside (w a1 a2 : Nat) (j : Fin ((w + kIC w) + 1 + 1))
    (hj : ¬ (1 + icAb w ≤ j.val ∧ j.val < 1 + icAb w + w)) :
    (Bits.cons false (Bits.cons false (inpReg w a1 1))).get j =
      (Bits.cons false (Bits.cons false (inpReg w a2 1))).get j := by
  match j with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨j2 + 2, hj2⟩ =>
    exact inpReg_get_outside w a1 a2 ⟨j2, by omega⟩ (fun ⟨hA, hB⟩ => hj (by
      simp only at hA hB ⊢; unfold icAb; omega))

theorem initBasisBits_get_outside (w n a1 a2 : Nat)
    (i : Fin ((w + kIC w) + 1 + 1 + n))
    (hi : ¬ (n + 1 + icAb w ≤ i.val ∧ i.val < n + 1 + icAb w + w)) :
    (initBasisBits w n a1).get i = (initBasisBits w n a2).get i := by
  unfold initBasisBits
  by_cases hlt : i.val < n
  · have hi_eq : i = ⟨(⟨i.val, hlt⟩ : Fin n).val, by omega⟩ := rfl
    rw [hi_eq, withPrefix_get_lt n _ _ ⟨i.val, hlt⟩ List.length_replicate,
        withPrefix_get_lt n _ _ ⟨i.val, hlt⟩ List.length_replicate]
  · have hjlt : i.val - n < (w + kIC w) + 1 + 1 := by omega
    have hi_eq : i = ⟨n + (⟨i.val - n, hjlt⟩ : Fin ((w + kIC w) + 1 + 1)).val, by omega⟩ := by
      apply Fin.ext; simp; omega
    rw [hi_eq,
        withPrefix_get_add n _ _ ⟨i.val - n, hjlt⟩ List.length_replicate,
        withPrefix_get_add n _ _ ⟨i.val - n, hjlt⟩ List.length_replicate]
    exact cons2_inpReg_get_outside w a1 a2 ⟨i.val - n, hjlt⟩ (fun ⟨hA, hB⟩ => hi (by
      simp only at hA hB; omega))

/-- Exact amplitude formula for `inputK n (CState.basis (inpReg w a 1))`. -/
theorem inputK_basis_amp (w n a : Nat) (bs : Bits ((w + kIC w) + 1 + 1 + n)) :
    (inputK n (CState.basis (inpReg w a 1))).amp bs =
      if bs = initBasisBits w n a then 1 else 0 := by
  unfold inputK initBasisBits
  have hpad : ∀ (k : Nat) (st : QState ((w + kIC w) + 1 + 1)) (s0 : Bits ((w + kIC w) + 1 + 1))
      (_hst : ∀ x, st.amp x = if x = s0 then 1 else 0) (bs : Bits ((w + kIC w) + 1 + 1 + k)),
      (padState k st).amp bs =
        if bs = withPrefix (List.replicate k false) k s0 then 1 else 0 := by
    intro k st s0 hst
    induction k with
    | zero =>
      intro bs; exact hst bs
    | succ k ih =>
      intro bs
      cases bs with
      | cons b rest =>
        cases b with
        | false =>
          simp only [padState, encode, withPrefix, List.replicate_succ]
          rw [ih rest]
          by_cases h : rest = withPrefix (List.replicate k false) k s0 <;> simp [h]
        | true =>
          simp [padState, encode, withPrefix, List.replicate_succ]
  apply hpad n _ (.cons false (.cons false (inpReg w a 1)))
  intro x
  cases x with
  | cons bi r1 =>
    cases r1 with
    | cons bw r2 =>
      cases bi <;> cases bw <;>
        simp [encode, ctrlState, zeroC, CState.basis, basisState]

theorem inputK_basis_hadamards (w n a : Nat) :
    (inputK n (CState.basis (inpReg w a 1))).hadamards = 0 := by
  have hpad : ∀ k (st : QState ((w + kIC w) + 1 + 1)), (padState k st).hadamards = st.hadamards := by
    intro k st; induction k with
    | zero => rfl
    | succ _ _ => simp [padState, encode]
  unfold inputK
  rw [hpad]; rfl

/-- After applying the first `k` Hadamards on `icAb w`, the state has `hadamards = k` and
    amplitude `1` on every basis state matching `initBasisBits w n 0` outside the first `k`
    wires of `icAb w` (and `0` elsewhere). -/
theorem evalQGates_hadamardAAux (w n : Nat) : ∀ (k : Nat) (hk : k ≤ w),
    (evalQGates (hadamardAAux w n k hk) (baseSelectInit w n)).hadamards = k ∧
    ∀ bs : Bits ((w + kIC w) + 1 + 1 + n),
      (evalQGates (hadamardAAux w n k hk) (baseSelectInit w n)).amp bs =
        if (∀ i : Fin ((w + kIC w) + 1 + 1 + n),
              ¬ (n + 1 + icAb w ≤ i.val ∧ i.val < n + 1 + icAb w + k) →
              bs.get i = (initBasisBits w n 0).get i)
        then 1 else 0
  | 0, _ => by
    constructor
    · exact inputK_basis_hadamards w n 0
    · intro bs
      simp only [hadamardAAux, evalQGates, List.foldl_nil, baseSelectInit]
      rw [inputK_basis_amp]
      by_cases h : bs = initBasisBits w n 0
      · subst h; simp
      · have hne : ¬ (∀ i : Fin ((w + kIC w) + 1 + 1 + n),
            ¬ (n + 1 + icAb w ≤ i.val ∧ i.val < n + 1 + icAb w + 0) →
            bs.get i = (initBasisBits w n 0).get i) := by
          intro hall
          exact h (Bits.ext_get bs (initBasisBits w n 0) (fun i => hall i (by omega)))
        simp only [h, hne, ↓reduceIte]
  | k + 1, hk => by
    have ⟨ihH, ihA⟩ := evalQGates_hadamardAAux w n k (by omega)
    have hstep : evalQGates (hadamardAAux w n (k + 1) hk) (baseSelectInit w n) =
        applyQGate (.h (aWire w n ⟨k, hk⟩))
          (evalQGates (hadamardAAux w n k (by omega)) (baseSelectInit w n)) := by
      simp [hadamardAAux, evalQGates, List.foldl_append]
    rw [hstep]
    constructor
    · simp [applyQGate, ihH]
    · intro bs
      set idx := aWire w n ⟨k, hk⟩
      have hidx0 : (initBasisBits w n 0).get idx = false := by
        have h := initBasisBits_get_a w n 0 ⟨k, hk⟩
        simpa [idx, natBit] using h
      have htrue_zero : (evalQGates (hadamardAAux w n k (by omega)) (baseSelectInit w n)).amp
          (bs.set idx true) = 0 := by
        rw [ihA]
        have hnot : ¬ (∀ i : Fin ((w + kIC w) + 1 + 1 + n),
            ¬ (n + 1 + icAb w ≤ i.val ∧ i.val < n + 1 + icAb w + k) →
            (bs.set idx true).get i = (initBasisBits w n 0).get i) := by
          intro hall
          have h1 := hall idx (by simp [idx, aWire])
          rw [Bits.get_set_same, hidx0] at h1
          exact Bool.noConfusion h1
        simp only [hnot, ↓reduceIte]
      have hfalse_iff :
          (∀ i : Fin ((w + kIC w) + 1 + 1 + n),
            ¬ (n + 1 + icAb w ≤ i.val ∧ i.val < n + 1 + icAb w + k) →
            (bs.set idx false).get i = (initBasisBits w n 0).get i) ↔
          (∀ i : Fin ((w + kIC w) + 1 + 1 + n),
            ¬ (n + 1 + icAb w ≤ i.val ∧ i.val < n + 1 + icAb w + (k + 1)) →
            bs.get i = (initBasisBits w n 0).get i) := by
        constructor
        · intro hall i hi
          have hne : idx ≠ i := by
            intro e; subst e; simp [idx, aWire] at hi
          have h1 := hall i (by omega)
          rwa [Bits.get_set_ne bs hne] at h1
        · intro hall i hi
          by_cases hEq : idx = i
          · subst hEq; rw [Bits.get_set_same, hidx0]
          · rw [Bits.get_set_ne bs hEq]
            have hne_val : i.val ≠ n + 1 + icAb w + k := by
              intro e; exact hEq (Fin.ext (by simp [idx, aWire, e]))
            exact hall i (by omega)
      simp only [applyQGate, htrue_zero, Int.sub_zero, Int.add_zero]
      have hbf : (if bs.get idx = true then
          (evalQGates (hadamardAAux w n k (by omega)) (baseSelectInit w n)).amp (bs.set idx false)
        else
          (evalQGates (hadamardAAux w n k (by omega)) (baseSelectInit w n)).amp (bs.set idx false)) =
          (evalQGates (hadamardAAux w n k (by omega)) (baseSelectInit w n)).amp (bs.set idx false) := by
        cases bs.get idx <;> rfl
      rw [hbf, ihA]
      by_cases hp : (∀ i : Fin ((w + kIC w) + 1 + 1 + n),
          ¬ (n + 1 + icAb w ≤ i.val ∧ i.val < n + 1 + icAb w + (k + 1)) →
          bs.get i = (initBasisBits w n 0).get i)
      · have hp' := hfalse_iff.mpr hp
        split
        · rfl
        · contradiction
      · have hp' : ¬ (∀ i : Fin ((w + kIC w) + 1 + 1 + n),
            ¬ (n + 1 + icAb w ≤ i.val ∧ i.val < n + 1 + icAb w + k) →
            (bs.set idx false).get i = (initBasisBits w n 0).get i) := mt hfalse_iff.mp hp
        simp only [hp, hp', ↓reduceIte]

/-- Restricting the Hadamard-prepared state to branch `a` recovers the exact basis state
    `inputK n (CState.basis (inpReg w a 1))` with `hadamards = w`. -/
theorem restrict_hadamardA_eq (w n a : Nat) :
    restrictState (inBranchA w n a) (evalQGates (hadamardA w n) (baseSelectInit w n)) =
      { amp := (inputK n (CState.basis (inpReg w a 1))).amp, hadamards := w } := by
  have ⟨hH, hA⟩ := evalQGates_hadamardAAux w n w (Nat.le_refl w)
  apply QState.ext'
  · intro bs
    simp only [restrictState, hadamardA]
    rw [hA bs, inputK_basis_amp]
    by_cases heq : bs = initBasisBits w n a
    · subst heq
      have h1 : inBranchA w n a (initBasisBits w n a) := initBasisBits_inBranchA w n a
      have h2 : ∀ i : Fin ((w + kIC w) + 1 + 1 + n),
          ¬ (n + 1 + icAb w ≤ i.val ∧ i.val < n + 1 + icAb w + w) →
          (initBasisBits w n a).get i = (initBasisBits w n 0).get i :=
        fun i hi => initBasisBits_get_outside w n a 0 i hi
      simp only [h1, ↓reduceIte]
      split
      · rfl
      · contradiction
    · by_cases h1 : inBranchA w n a bs
      · have h2 : ¬ (∀ i : Fin ((w + kIC w) + 1 + 1 + n),
            ¬ (n + 1 + icAb w ≤ i.val ∧ i.val < n + 1 + icAb w + w) →
            bs.get i = (initBasisBits w n 0).get i) := by
          intro hall
          apply heq
          apply Bits.ext_get
          intro i
          by_cases hin : n + 1 + icAb w ≤ i.val ∧ i.val < n + 1 + icAb w + w
          · set t : Fin w := ⟨i.val - (n + 1 + icAb w), by omega⟩
            have hi_eq : i = aWire w n t := by apply Fin.ext; simp [aWire, t]; omega
            rw [hi_eq, h1 t, initBasisBits_get_a w n a t]
          · rw [hall i hin, initBasisBits_get_outside w n 0 a i hin]
        simp only [heq, h1, h2, ↓reduceIte]
      · simp [heq, h1]
  · simp [restrictState, hadamardA, hH]

/-- Joint measurement weight on the `a`-register (`icAb w = a`) and control outcomes `os`. -/
def jointWeightA (w n a : Nat) (os : List Bool)
    (st : QState ((w + kIC w) + 1 + 1 + n)) : Nat :=
  sumOver ((w + kIC w) + 1 + 1) (fun x =>
    if inBranchA w n a (withPrefix os n x) then
      (st.amp (withPrefix os n x)).natAbs ^ 2
    else 0)

/-! ### 4. Ordered-field probability laws, branch identity, and unitarity -/

section BaseSelectProb
variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F]
  [OrderedRing F]
attribute [local instance] Semiring.natCast Ring.intCast

/-- Joint measurement probability of observing base `a` on `icAb w` and Kitaev outcomes `os`
    at the end of `baseSelectCircuit N w S`. -/
noncomputable def jointLawA {F : Type} [Field F] (N w S a : Nat) (os : List Bool) : F :=
  letI := Semiring.natCast (α := F)
  ((jointWeightA w (kitSched S (numLevels N)).length a os (baseSelectState N w S) : Nat) : F) /
    ((2 ^ (baseSelectState N w S).hadamards : Nat) : F)

/-- Exact zero-interference branch decomposition: for every `a` and every outcome string `os`,
    the joint probability in `baseSelectCircuit` is `(1 / 2^w) * runLawReg`. -/
theorem jointLawA_eq_unif_mul_runLawReg (N w S a : Nat) (os : List Bool) :
    jointLawA (F := F) N w S a os =
      (1 / ((2 ^ w : Nat) : F)) * runLawReg (F := F) N w S a os := by
  set ts := kitSched S (numLevels N)
  set n := ts.length
  set gsK := buildK (fun K => ctrlUICReg N (Nat.log2 K) w) ts
  have hP : ∀ g ∈ gsK, ∀ (bs : Bits ((w + kIC w) + 1 + 1 + n)) (b : Bool),
      inBranchA w n a (bs.set (qGateTarget g) b) ↔ inBranchA w n a bs :=
    fun g hg => inBranchA_set_outside (buildK_no_target_Ab N w ts g hg)
  have hfin : baseSelectState N w S =
      evalQGates gsK (evalQGates (hadamardA w n) (baseSelectInit w n)) := by
    simp [baseSelectState, baseSelectCircuit, evalQGates, List.foldl_append, gsK, n, ts]
  have hres : restrictState (inBranchA w n a) (baseSelectState N w S) =
      evalQGates gsK { amp := (inputK n (CState.basis (inpReg w a 1))).amp, hadamards := w } := by
    rw [hfin, ← evalQGates_restrict (inBranchA w n a) gsK _ hP, restrict_hadamardA_eq]
  have hamp_eq : ∀ bs,
      (if inBranchA w n a bs then (baseSelectState N w S).amp bs else 0) =
        (evalQGates gsK (inputK n (CState.basis (inpReg w a 1)))).amp bs := by
    intro bs
    have h1 := congrArg (fun st => st.amp bs) hres
    simp only [restrictState] at h1
    rw [h1]
    exact congrFun (evalQGates_amp_indep_hadamards gsK
      (inputK n (CState.basis (inpReg w a 1))).amp w
      (inputK n (CState.basis (inpReg w a 1))).hadamards) bs
  have hw_eq : jointWeightA w n a os (baseSelectState N w S) =
      branchWeightK n os (evalQGates gsK (inputK n (CState.basis (inpReg w a 1)))) := by
    unfold jointWeightA branchWeightK
    apply sumOver_congr; intro x
    have hx := hamp_eq (withPrefix os n x)
    by_cases h : inBranchA w n a (withPrefix os n x)
    · simp only [h, ↓reduceIte] at hx ⊢; rw [hx]
    · simp only [h, ↓reduceIte] at hx ⊢; rw [← hx]; simp
  have hhad : (baseSelectState N w S).hadamards =
      (evalQGates gsK (inputK n (CState.basis (inpReg w a 1)))).hadamards + w := by
    have h1 := congrArg QState.hadamards hres
    simp only [restrictState] at h1
    rw [h1]
    have h0 := inputK_basis_hadamards w n a
    have hshift := evalQGates_hadamards_shift gsK
      (inputK n (CState.basis (inpReg w a 1))).amp 0 w
    simp only [Nat.zero_add] at hshift
    rw [hshift]
    have hst : inputK n (CState.basis (inpReg w a 1)) =
        ⟨(inputK n (CState.basis (inpReg w a 1))).amp, 0⟩ := by
      cases hs : inputK n (CState.basis (inpReg w a 1)) with
      | mk amp had =>
        have : had = 0 := by rw [← h0, hs]
        subst this; rfl
    rw [← hst]
  unfold jointLawA runLawReg
  change ((jointWeightA w n a os (baseSelectState N w S) : Nat) : F) /
      ((2 ^ (baseSelectState N w S).hadamards : Nat) : F) =
    (1 / ((2 ^ w : Nat) : F)) *
      (((branchWeightK n os (evalQGates gsK (inputK n (CState.basis (inpReg w a 1)))) : Nat) : F) /
        ((2 ^ (evalQGates gsK (inputK n (CState.basis (inpReg w a 1)))).hadamards : Nat) : F))
  rw [hw_eq, hhad, Nat.pow_add, Semiring.natCast_mul]
  have hd1 : (0 : F) < ((2 ^ (evalQGates gsK (inputK n (CState.basis (inpReg w a 1)))).hadamards : Nat) : F) :=
    OrderedRing.pos_natCast_of_pos _ (Nat.two_pow_pos _)
  have hd2 : (0 : F) < ((2 ^ w : Nat) : F) :=
    OrderedRing.pos_natCast_of_pos _ (Nat.two_pow_pos _)
  grind

private theorem stateNormSq_inputK_basis (w n a : Nat) :
    stateNormSq (inputK n (CState.basis (inpReg w a 1))) = 1 := by
  unfold stateNormSq
  have h : (fun bs : Bits ((w + kIC w) + 1 + 1 + n) =>
      ((inputK n (CState.basis (inpReg w a 1))).amp bs).natAbs ^ 2) =
      (fun bs => if bs = initBasisBits w n a then 1 else 0) := by
    funext bs
    rw [inputK_basis_amp]
    by_cases h : bs = initBasisBits w n a <;> simp [h]
  rw [h, sumOver_ite_eq]

private def ssumNat : Nat → (List Bool → Nat) → Nat
  | 0, g => g []
  | k + 1, g => ssumNat k (fun os => g (false :: os)) + ssumNat k (fun os => g (true :: os))

private theorem sumOver_split_prefix {m : Nat} : ∀ (n : Nat) (f : Bits (m + n) → Nat),
    sumOver (m + n) f = ssumNat n (fun os => sumOver m (fun x => f (withPrefix os n x)))
  | 0, f => by simp [ssumNat, withPrefix]
  | n + 1, f => by
    simp only [sumOver, ssumNat]
    change sumOver (m + n) (fun bs => f (.cons false bs)) +
        sumOver (m + n) (fun bs => f (.cons true bs)) = _
    rw [sumOver_split_prefix n (fun bs => f (.cons false bs)),
        sumOver_split_prefix n (fun bs => f (.cons true bs))]
    rfl

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem ssum_natCast : ∀ (n : Nat) (g : List Bool → Nat),
    ssum (F := F) n (fun os => ((g os : Nat) : F)) = ((ssumNat n g : Nat) : F)
  | 0, g => rfl
  | n + 1, g => by
    simp only [ssum, ssumNat, Semiring.natCast_add]
    rw [ssum_natCast n (fun os => g (false :: os)), ssum_natCast n (fun os => g (true :: os))]

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem ssum_div_const : ∀ (n : Nat) (g : List Bool → F) (c : F),
    ssum n (fun os => g os / c) = ssum n g / c
  | 0, _, _ => rfl
  | n + 1, g, c => by
    simp only [ssum]
    rw [ssum_div_const n _ c, ssum_div_const n _ c]
    grind

/-- For EVERY `a` (even out-of-range or non-coprime!), the Kitaev outcome probabilities
    `runLawReg N w S a os` sum to `1` by unitarity of `evalQGates`. -/
theorem ssum_runLawReg_eq_one (N w S a : Nat) :
    ssum (kitSched S (numLevels N)).length (fun os => runLawReg (F := F) N w S a os) = 1 := by
  set ts := kitSched S (numLevels N)
  set n := ts.length
  set st := evalQGates (buildK (fun K => ctrlUICReg N (Nat.log2 K) w) ts)
    (inputK n (CState.basis (inpReg w a 1)))
  have hnorm : stateNormSq st = 2 ^ st.hadamards := by
    apply evalQGates_norm_preserving
    rw [stateNormSq_inputK_basis, inputK_basis_hadamards]
  have hsplit := sumOver_split_prefix n (fun bs => (st.amp bs).natAbs ^ 2)
  change ssum n (fun os => ((branchWeightK n os st : Nat) : F) / ((2 ^ st.hadamards : Nat) : F)) = 1
  rw [ssum_div_const, ssum_natCast]
  have hsum : ssumNat n (fun os => branchWeightK n os st) = 2 ^ st.hadamards := by
    rw [← hnorm]; unfold stateNormSq branchWeightK; exact hsplit.symm
  rw [hsum]
  have hpos : (0 : F) < ((2 ^ st.hadamards : Nat) : F) :=
    OrderedRing.pos_natCast_of_pos _ (Nat.two_pow_pos _)
  grind

/-! ### 5. Three-way branch outcome split and divisor soundness -/

/-- Three-way factoring success predicate on `(a, os)`:
    - Out-of-range (`a < 2 ∨ N ≤ a`): `False`.
    - Lucky non-coprime (`2 ≤ a ∧ a < N ∧ Nat.gcd a N ≠ 1`): `True` (direct factor `gcd(a, N)`).
    - Coprime (`2 ≤ a ∧ a < N ∧ Nat.gcd a N = 1`): `IsGoodBase N a ∧ KitSuccess ...`. -/
def FactorSuccess (T : TrigModel F) (N S a : Nat) (os : List Bool) : Prop :=
  (2 ≤ a ∧ a < N ∧ Nat.gcd a N ≠ 1) ∨
  (2 ≤ a ∧ a < N ∧ IsGoodBase N a ∧ KitSuccess T (ord a N) S (numLevels N) os)

/-- Soundness: every accepting `(a, os)` yields a nontrivial divisor `g` of `N`. -/
theorem factorSuccess_gives_divisor (T : TrigModel F) {N S a : Nat} {os : List Bool}
    (hN : 2 ≤ N) (hS0 : 0 < S) (hs : FactorSuccess T N S a os) :
    ∃ g, 2 ≤ g ∧ g < N ∧ g ∣ N := by
  rcases hs with ⟨ha2, haN, hng⟩ | ⟨_, _, hg, hkit⟩
  · refine ⟨Nat.gcd a N, ?_, ?_, Nat.gcd_dvd_right a N⟩
    · have hpos : 0 < Nat.gcd a N := Nat.gcd_pos_of_pos_right a (by omega)
      omega
    · exact Nat.lt_of_le_of_lt (Nat.gcd_le_left N (by omega)) haN
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, hfac⟩ := kitSuccess_factor T hN hg S hS0 os hkit
    exact ⟨Nat.gcd (a ^ (ord a N / 2) - 1) N, hfac⟩

/-! ### 6. Good + lucky base density and tight-width counting -/

/-- Number of lucky non-coprime bases `2 ≤ a < N` with `gcd(a, N) ≠ 1`. -/
def luckyCount (N : Nat) : Nat :=
  ((List.range N).filter (fun a => decide (2 ≤ a ∧ Nat.gcd a N ≠ 1))).length

private theorem filter_partition_length {α : Type} (p : α → Bool) :
    ∀ (l : List α), (l.filter p).length + (l.filter (fun x => !p x)).length = l.length
  | [] => rfl
  | x :: xs => by
    cases hp : p x <;> simp [List.filter, hp] <;> have := filter_partition_length p xs <;> omega

private theorem good_ge_two {N a : Nat} (hN : 2 ≤ N) (hg : IsGoodBase N a) : 2 ≤ a := by
  by_contra h
  have hcases : a = 0 ∨ a = 1 := by omega
  rcases hcases with rfl | rfl
  · have := Nat.coprime_iff_gcd_eq_one.mp hg.1
    simp at this; omega
  · have hord : ord 1 N = 1 := by
      obtain ⟨o1, _, _, o4⟩ := ord_spec hN hg.1
      by_contra hne
      have hlt : 1 < ord 1 N := by omega
      exact o4 1 (by omega) hlt (by simp [Nat.mod_eq_of_lt (by omega : 1 < N)])
    have := hg.2.1
    rw [hord] at this; omega

/-- Exact base count bound for odd composite non-prime-power `N = m * n`:
    `N ≤ 2 * (luckyCount N + goodCount N)`. -/
theorem lucky_plus_good_ge_half_N {N m n : Nat}
    (hNeq : N = m * n) (hm : 3 ≤ m) (hn : 3 ≤ n) (hcop : Nat.Coprime m n) :
    N ≤ 2 * (luckyCount N + goodCount N) := by
  have hN9 : 9 ≤ N := by rw [hNeq]; exact Nat.mul_le_mul hm hn
  have hgd : unitCount N ≤ 2 * goodCount N := good_base_density hNeq hm hn hcop
  have hpart := filter_partition_length (fun a => Nat.gcd a N == 1) (List.range N)
  rw [List.length_range] at hpart
  have hnonunit : ((List.range N).filter (fun a => !(Nat.gcd a N == 1))).length =
      luckyCount N + 1 := by
    have hrange : List.range N = 0 :: (List.range (N - 1)).map (· + 1) := by
      cases N with
      | zero => omega
      | succ k => exact List.range_succ_eq_map
    have h0 : (!(Nat.gcd 0 N == 1)) = true := by
      simp [Nat.gcd_zero_left]; omega
    have heq : ((List.range (N - 1)).map (· + 1)).filter (fun a => !(Nat.gcd a N == 1)) =
        ((List.range (N - 1)).map (· + 1)).filter (fun a => decide (2 ≤ a ∧ Nat.gcd a N ≠ 1)) := by
      apply List.filter_congr
      intro a ha
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp ha
      cases k with
      | zero => simp
      | succ k =>
        by_cases h1 : Nat.gcd (k + 1 + 1) N = 1 <;> simp [h1]
    unfold luckyCount
    rw [hrange, List.filter_cons, List.filter_cons]
    simp only [h0, heq]
    simp
  have hsum : unitCount N + luckyCount N + 1 = N := by
    unfold unitCount at *
    omega
  have hmlucky : m ∈ (List.range N).filter (fun a => decide (2 ≤ a ∧ Nat.gcd a N ≠ 1)) := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr ?_, ?_⟩
    · rw [hNeq]
      have h1 : m * 1 < m * n := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      omega
    · have hgm : Nat.gcd m N = m := by
        rw [hNeq]; exact Nat.gcd_eq_left (Nat.dvd_mul_right m n)
      simp [hgm]; omega
  have hl1 : 1 ≤ luckyCount N := by
    unfold luckyCount
    cases hf : (List.range N).filter (fun a => decide (2 ≤ a ∧ Nat.gcd a N ≠ 1)) with
    | nil => rw [hf] at hmlucky; cases hmlucky
    | cons _ _ => simp
  omega

/-- Tight-width bound: `2 ^ (w - 1) < N` and `N ≤ 2 * (luckyCount N + goodCount N)`
    imply `2 ^ w ≤ 4 * (luckyCount N + goodCount N)`. -/
theorem tight_width_density_quarter {N m n w : Nat}
    (hNeq : N = m * n) (hm : 3 ≤ m) (hn : 3 ≤ n) (hcop : Nat.Coprime m n)
    (hNw : N ≤ 2 ^ w) (hTight : 2 ^ (w - 1) < N) :
    2 ^ w ≤ 4 * (luckyCount N + goodCount N) := by
  have hN9 : 9 ≤ N := by rw [hNeq]; exact Nat.mul_le_mul hm hn
  have h2w : 2 ^ w = 2 * 2 ^ (w - 1) := by
    cases w with
    | zero => simp at hNw; omega
    | succ w' => simp [Nat.pow_succ]; omega
  have hhalf := lucky_plus_good_ge_half_N hNeq hm hn hcop
  omega

/-! ### 7. Step 1 main theorem: single-run factor-finding lower bound -/

private theorem fsum_split_le (f : Nat → F) (n M : Nat) (h : n ≤ M) (hnn : ∀ i, 0 ≤ f i) :
    fsum f n ≤ fsum f M := by
  induction M with
  | zero =>
    have : n = 0 := by omega
    subst this; exact Std.IsPreorder.le_refl _
  | succ M ih =>
    by_cases hEq : n = M + 1
    · subst hEq; exact Std.IsPreorder.le_refl _
    · have h1 := ih (by omega)
      have h2 := hnn M
      simp only [fsum]; grind

private theorem ssum_nonneg :
    ∀ (n : Nat) (g : List Bool → F), (∀ os, 0 ≤ g os) → 0 ≤ ssum n g
  | 0, g, h => h []
  | n + 1, g, h => by
    have h0 := ssum_nonneg n (fun os => g (false :: os)) (fun os => h (false :: os))
    have h1 := ssum_nonneg n (fun os => g (true :: os)) (fun os => h (true :: os))
    simp only [ssum]; grind

private theorem ssum_le_ssum :
    ∀ (n : Nat) (g1 g2 : List Bool → F),
      (∀ os, os.length = n → g1 os ≤ g2 os) → ssum n g1 ≤ ssum n g2
  | 0, _, _, h => h [] rfl
  | n + 1, g1, g2, h => by
    have h0 := ssum_le_ssum n (fun os => g1 (false :: os)) (fun os => g2 (false :: os))
      (fun os hl => h (false :: os) (by simp [hl]))
    have h1 := ssum_le_ssum n (fun os => g1 (true :: os)) (fun os => g2 (true :: os))
      (fun os hl => h (true :: os) (by simp [hl]))
    simp only [ssum]; grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem ssum_const_mul :
    ∀ (n : Nat) (c : F) (g : List Bool → F),
      ssum n (fun os => c * g os) = c * ssum n g
  | 0, _, _ => rfl
  | n + 1, c, g => by
    simp only [ssum]
    rw [ssum_const_mul n c _, ssum_const_mul n c _]
    grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem fsum_const_mul (c : F) (f : Nat → F) :
    ∀ n : Nat, fsum (fun i => c * f i) n = c * fsum f n
  | 0 => by simp [fsum]; grind
  | n + 1 => by simp only [fsum]; rw [fsum_const_mul c f n]; grind

private theorem fsum_le_fsum (f1 f2 : Nat → F) :
    ∀ n : Nat, (∀ i < n, f1 i ≤ f2 i) → fsum f1 n ≤ fsum f2 n
  | 0, _ => Std.IsPreorder.le_refl _
  | n + 1, h => by
    have h0 := fsum_le_fsum f1 f2 n (fun i hi => h i (by omega))
    have h1 := h n (by omega)
    simp only [fsum]; grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
private theorem fsum_bool_eq_filter_length (p : Nat → Bool) :
    ∀ n : Nat,
      fsum (fun a => (if p a then (1 : F) else 0)) n =
        (((List.range n).filter p).length : F)
  | 0 => by simp [fsum, Semiring.natCast_zero]
  | n + 1 => by
    simp only [fsum]
    rw [fsum_bool_eq_filter_length p n, List.range_succ, List.filter_append, List.length_append]
    cases hp : p n
    · simp [List.filter, hp]; grind
    · simp [List.filter, hp, Semiring.natCast_add, Semiring.natCast_one]

private theorem runLawReg_nonneg (N w S a : Nat) (os : List Bool) :
    0 ≤ runLawReg (F := F) N w S a os := by
  unfold runLawReg
  have h1 : (0 : F) ≤ ((branchWeightK (kitSched S (numLevels N)).length os
      (evalQGates (buildK (fun K => ctrlUICReg N (Nat.log2 K) w) (kitSched S (numLevels N)))
        (inputK (kitSched S (numLevels N)).length (CState.basis (inpReg w a 1)))) : Nat) : F) :=
    OrderedRing.natCast_nonneg
  have h2 : (0 : F) < ((2 ^ (evalQGates (buildK (fun K => ctrlUICReg N (Nat.log2 K) w)
      (kitSched S (numLevels N)))
      (inputK (kitSched S (numLevels N)).length (CState.basis (inpReg w a 1)))).hadamards : Nat) : F) :=
    OrderedRing.pos_natCast_of_pos _ (Nat.two_pow_pos _)
  rw [Field.div_eq_mul_inv]
  exact OrderedRing.mul_nonneg h1
    (Std.le_of_lt ((Field.IsOrdered.inv_pos_iff (a := _)).mpr h2))

private theorem jointLawA_nonneg (N w S a : Nat) (os : List Bool) :
    0 ≤ jointLawA (F := F) N w S a os := by
  rw [jointLawA_eq_unif_mul_runLawReg]
  have h2 : (0 : F) < ((2 ^ w : Nat) : F) :=
    OrderedRing.pos_natCast_of_pos _ (Nat.two_pow_pos _)
  have h1 : (0 : F) ≤ 1 / ((2 ^ w : Nat) : F) := by
    rw [Field.div_eq_mul_inv, Semiring.one_mul]
    exact Std.le_of_lt ((Field.IsOrdered.inv_pos_iff (a := _)).mpr h2)
  exact OrderedRing.mul_nonneg h1 (runLawReg_nonneg N w S a os)

/-- **Stage 4 Step 1 Main Theorem (CLOSED):**
    Uniform quantum base selection via `w` Hadamards + register-sourced `ctrlUICReg` Kitaev
    circuit (`baseSelectCircuit N w S`), with explicit tight-width hypothesis `2^(w-1) < N`,
    achieves single-run factor-finding probability at least `(5 / 24) / (Nat.log2 N + 1)`
    for every odd composite non-prime-power `N = m * n` (`3 ≤ m`, `3 ≤ n`, `Nat.Coprime m n`),
    and every accepting outcome `(a, os)` yields a nontrivial divisor `g` of `N`.

    (K-run amplification packing and P-uniform circuit emission remain gated for the next
    milestone; does NOT claim `P = BQP`.) -/
theorem stage4_random_base_single_run
    (T : TrigModel F) {N m n w : Nat}
    (hNeq : N = m * n) (hm : 3 ≤ m) (hn : 3 ≤ n) (hcop : Nat.Coprime m n)
    (hNw : N ≤ 2 ^ w) (hTight : 2 ^ (w - 1) < N)
    (S μ : Nat) (hL : 24 * numLevels N ≤ 2 ^ μ) (hS : 256 * μ ≤ S) :
    ((5 / 24 : F) / ((Nat.log2 N + 1 : Nat) : F)) ≤
      fsum (fun a => ssum (kitSched S (numLevels N)).length (fun os =>
        jointLawA (F := F) N w S a os *
        ind (FactorSuccess T N S a os))) (2 ^ w) ∧
    ∀ a os, FactorSuccess T N S a os → ∃ g, 2 ≤ g ∧ g < N ∧ g ∣ N := by
  have hN9 : 9 ≤ N := by rw [hNeq]; exact Nat.mul_le_mul hm hn
  have hN2 : 2 ≤ N := by omega
  have hS0 : 0 < S := by
    have : 1 ≤ μ := by
      apply Classical.byContradiction; intro h0
      have : μ = 0 := by omega
      subst this; unfold numLevels at hL; simp at hL; omega
    omega
  refine ⟨?_, fun _ _ hs => factorSuccess_gives_divisor T hN2 hS0 hs⟩
  set L : F := ((Nat.log2 N + 1 : Nat) : F)
  set c : F := (5 / 6 : F) / L
  have hL1 : (1 : F) ≤ L := by
    have h := OrderedRing.natCast_le_natCast_of_le (R := F) 1 (Nat.log2 N + 1) (by omega)
    rwa [Semiring.natCast_one] at h
  have hLpos : (0 : F) < L := OrderedRing.pos_natCast_of_pos _ (Nat.succ_pos _)
  have hc_le_1 : c ≤ 1 := by
    have hLinv : (0 : F) < L⁻¹ := (Field.IsOrdered.inv_pos_iff (a := L)).mpr hLpos
    have hLinv_le_1 : L⁻¹ ≤ 1 := by
      have hm1 := OrderedRing.mul_le_mul_of_nonneg_right hL1 (Std.le_of_lt hLinv)
      have hLL : L * L⁻¹ = 1 := Field.mul_inv_cancel (by grind)
      grind
    have h56_le_1 : (5 / 6 : F) ≤ 1 := by grind
    have h1 := OrderedRing.mul_le_mul_of_nonneg_right h56_le_1 (Std.le_of_lt hLinv)
    rw [← Field.div_eq_mul_inv, Semiring.one_mul] at h1
    exact Std.le_trans h1 hLinv_le_1
  have hc_nonneg : (0 : F) ≤ c := by
    have hLinv : (0 : F) < L⁻¹ := (Field.IsOrdered.inv_pos_iff (a := L)).mpr hLpos
    rw [show c = (5 / 6 : F) * L⁻¹ from Field.div_eq_mul_inv _ _]
    exact OrderedRing.mul_nonneg (by grind) (Std.le_of_lt hLinv)
  have hdrop : fsum (fun a => ssum (kitSched S (numLevels N)).length (fun os =>
      jointLawA (F := F) N w S a os * ind (FactorSuccess T N S a os))) N ≤
      fsum (fun a => ssum (kitSched S (numLevels N)).length (fun os =>
      jointLawA (F := F) N w S a os * ind (FactorSuccess T N S a os))) (2 ^ w) := by
    apply fsum_split_le _ N (2 ^ w) hNw
    intro a
    apply ssum_nonneg; intro os
    exact OrderedRing.mul_nonneg (jointLawA_nonneg N w S a os) (ind_nonneg _)
  have hfactor : fsum (fun a => ssum (kitSched S (numLevels N)).length (fun os =>
      jointLawA (F := F) N w S a os * ind (FactorSuccess T N S a os))) N =
      (1 / ((2 ^ w : Nat) : F)) *
        fsum (fun a => ssum (kitSched S (numLevels N)).length (fun os =>
          runLawReg (F := F) N w S a os * ind (FactorSuccess T N S a os))) N := by
    rw [← fsum_const_mul]
    congr 1; funext a
    rw [← ssum_const_mul]
    congr 1; funext os
    rw [jointLawA_eq_unif_mul_runLawReg, Semiring.mul_assoc]
  have hpt : ∀ a < N,
      c * (if decide (2 ≤ a ∧ Nat.gcd a N ≠ 1) || isGoodBaseB N a then (1 : F) else 0) ≤
        ssum (kitSched S (numLevels N)).length (fun os =>
          runLawReg (F := F) N w S a os * ind (FactorSuccess T N S a os)) := by
    intro a ha
    by_cases hl : 2 ≤ a ∧ Nat.gcd a N ≠ 1
    · have hb : (decide (2 ≤ a ∧ Nat.gcd a N ≠ 1) || isGoodBaseB N a) = true := by
        simp [hl]
      simp only [hb, ↓reduceIte, Semiring.mul_one]
      have hall : ssum (kitSched S (numLevels N)).length (fun os =>
          runLawReg (F := F) N w S a os * ind (FactorSuccess T N S a os)) = 1 := by
        have heq : (fun os => runLawReg (F := F) N w S a os * ind (FactorSuccess T N S a os)) =
            (fun os => runLawReg (F := F) N w S a os) := by
          funext os
          have hfs : FactorSuccess T N S a os := Or.inl ⟨hl.1, ha, hl.2⟩
          simp [ind, hfs, Semiring.mul_one]
        rw [heq]
        exact ssum_runLawReg_eq_one N w S a
      rw [hall]; exact hc_le_1
    · by_cases hg : IsGoodBase N a
      · have hgb : isGoodBaseB N a = true := (isGoodBaseB_iff N a).mpr hg
        have hb : (decide (2 ≤ a ∧ Nat.gcd a N ≠ 1) || isGoodBaseB N a) = true := by
          simp [hgb]
        simp only [hb, ↓reduceIte, Semiring.mul_one]
        have ha2 : 2 ≤ a := good_ge_two hN2 hg
        have h3 := stage3_single_run_inCircuit_reg_invlog (F := F) T hN2 hNw ha hg S μ hL hS
        refine Std.le_trans h3 (ssum_le_ssum _ _ _ (fun os _ => ?_))
        by_cases hk : KitSuccess T (ord a N) S (numLevels N) os
        · have hfs : FactorSuccess T N S a os := Or.inr ⟨ha2, ha, hg, hk⟩
          simp only [ind, hk, hfs, ↓reduceIte]
          exact Std.IsPreorder.le_refl _
        · simp only [ind, hk, ↓reduceIte, Semiring.mul_zero]
          exact OrderedRing.mul_nonneg (runLawReg_nonneg N w S a os) (ind_nonneg _)
      · have hgb : isGoodBaseB N a = false := by
          cases h : isGoodBaseB N a
          · rfl
          · exact absurd ((isGoodBaseB_iff N a).mp h) hg
        have hlb : decide (2 ≤ a ∧ Nat.gcd a N ≠ 1) = false := by simp [hl]
        simp only [hlb, hgb, Bool.or_false, Bool.false_eq_true, ↓reduceIte, Semiring.mul_zero]
        apply ssum_nonneg; intro os
        exact OrderedRing.mul_nonneg (runLawReg_nonneg N w S a os) (ind_nonneg _)
  have hsum_pt := fsum_le_fsum _ _ N hpt
  rw [fsum_const_mul, fsum_bool_eq_filter_length] at hsum_pt
  have hdisj : ((List.range N).filter (fun a =>
      decide (2 ≤ a ∧ Nat.gcd a N ≠ 1) || isGoodBaseB N a)).length =
      luckyCount N + goodCount N := by
    unfold luckyCount goodCount
    have hgen : ∀ (l : List Nat),
        (l.filter (fun a => decide (2 ≤ a ∧ Nat.gcd a N ≠ 1) || isGoodBaseB N a)).length =
          (l.filter (fun a => decide (2 ≤ a ∧ Nat.gcd a N ≠ 1))).length +
          (l.filter (isGoodBaseB N)).length := by
      intro l; induction l with
      | nil => rfl
      | cons x xs ih =>
        by_cases h1 : 2 ≤ x ∧ Nat.gcd x N ≠ 1
        · have h2 : isGoodBaseB N x = false := by
            cases hb : isGoodBaseB N x
            · rfl
            · have := Nat.coprime_iff_gcd_eq_one.mp ((isGoodBaseB_iff N x).mp hb).1
              exact absurd this h1.2
          have hd1 : decide (2 ≤ x ∧ Nat.gcd x N ≠ 1) = true := decide_eq_true h1
          simp only [List.filter_cons, hd1, h2, Bool.true_or, Bool.false_eq_true, ↓reduceIte,
            List.length_cons]
          omega
        · have hd1 : decide (2 ≤ x ∧ Nat.gcd x N ≠ 1) = false := decide_eq_false h1
          cases h2 : isGoodBaseB N x <;>
            simp only [List.filter_cons, hd1, h2, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
              List.length_cons] <;> omega
    exact hgen (List.range N)
  rw [hdisj] at hsum_pt
  have hq : 2 ^ w ≤ 4 * (luckyCount N + goodCount N) :=
    tight_width_density_quarter hNeq hm hn hcop hNw hTight
  have hqF : ((2 ^ w : Nat) : F) ≤ (4 : F) * ((luckyCount N + goodCount N : Nat) : F) := by
    have h := OrderedRing.natCast_le_natCast_of_le (R := F) _ _ hq
    rw [Semiring.natCast_mul] at h
    have h4 : ((4 : Nat) : F) = (4 : F) := by grind
    rwa [h4] at h
  have h2w_pos : (0 : F) < ((2 ^ w : Nat) : F) :=
    OrderedRing.pos_natCast_of_pos _ (Nat.two_pow_pos _)
  have hquarter : (1 / 4 : F) ≤
      (1 / ((2 ^ w : Nat) : F)) * ((luckyCount N + goodCount N : Nat) : F) := by
    have hinv2 : (0 : F) < ((2 ^ w : Nat) : F)⁻¹ :=
      (Field.IsOrdered.inv_pos_iff (a := _)).mpr h2w_pos
    have hm1 := OrderedRing.mul_le_mul_of_nonneg_left hqF (Std.le_of_lt hinv2)
    have h22 : ((2 ^ w : Nat) : F)⁻¹ * ((2 ^ w : Nat) : F) = 1 := Field.inv_mul_cancel (by grind)
    rw [h22] at hm1
    have hinv4 : (0 : F) ≤ (4 : F)⁻¹ := by grind
    have hm2 := OrderedRing.mul_le_mul_of_nonneg_left hm1 hinv4
    grind
  have hfinal1 : (1 / 4 : F) * c ≤
      (1 / ((2 ^ w : Nat) : F)) *
        (c * ((luckyCount N + goodCount N : Nat) : F)) := by
    have hm := OrderedRing.mul_le_mul_of_nonneg_right hquarter hc_nonneg
    grind
  have hfinal2 : (1 / ((2 ^ w : Nat) : F)) * (c * ((luckyCount N + goodCount N : Nat) : F)) ≤
      fsum (fun a => ssum (kitSched S (numLevels N)).length (fun os =>
        jointLawA (F := F) N w S a os * ind (FactorSuccess T N S a os))) (2 ^ w) := by
    refine Std.le_trans ?_ hdrop
    rw [hfactor]
    have hinv2 : (0 : F) ≤ 1 / ((2 ^ w : Nat) : F) := by
      rw [Field.div_eq_mul_inv, Semiring.one_mul]
      exact Std.le_of_lt ((Field.IsOrdered.inv_pos_iff (a := _)).mpr h2w_pos)
    exact OrderedRing.mul_le_mul_of_nonneg_left hsum_pt hinv2
  have hconst : ((5 / 24 : F) / L) = (1 / 4 : F) * c := by grind
  rw [hconst]
  exact Std.le_trans hfinal1 hfinal2

end BaseSelectProb

end Arith
end Stage4
end PvsBQP
