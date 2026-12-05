import ClassicalSimulation

/-!
# The sparse-Hadamard conjecture

Status labels used below:

* **PROVED**: a theorem in this file or `ClassicalSimulation.lean`, no `sorry`.
* **OPEN (equivalent to P = BQP)**: `SparseHadamardConjecture`. It follows from
  `P_eq_BQP_uniform` (proved here), and implies it via `SimAcceptTMGap` (a polynomial-time
  `MultiTapeDTM` implementing the path-sum simulator). `SimAcceptTMGap` is now a PROVED
  theorem (`LogHUniform.simAcceptTMGap`, in `LogHUniform.lean`, which imports this file), so
  within the repo's model `SparseHadamardConjecture ↔ P_eq_BQP_uniform` holds with no extra
  hypotheses (`LogHUniform.sparseHadamard_iff_P_eq_BQP`). The theorems in this file that take
  a `SimAcceptTMGap` argument keep that hypothesis only because this file precedes the
  construction; it is discharged there. Proving or refuting the conjecture is therefore as
  hard as the open question `P = BQP`. Nothing here proves it.
* **REFUTED**: only the "every deciding family" version
  (`not_all_bqp_families_logHadamard`, in `ClassicalSimulation.lean`).

Restricted gate sets. The repo's model is already `{X, CNOT, Toffoli, H}`; X, CNOT and Toffoli
are classical reversible gates, so "Toffoli + H only" is the same model and does not help.
Toffoli + H is universal for BQP (Shi 2003, Aharonov 2003; literature, not proved here).
Clifford + T is not in the model. Factoring is not known to be BQP-complete; a sparse-Hadamard
family for factoring would put factoring in (circuit-level) classical polynomial time. No
attempt is made to prove that.
-/

namespace PvsBQP

/-! ## (a) The conjecture -/

/-- **OPEN (equivalent to P = BQP, via the now-proved `LogHUniform.simAcceptTMGap`).** Every `UniformBQP` language has
    SOME P-uniform polynomial-size deciding family with `O(log n)` Hadamard gates. -/
def SparseHadamardConjecture : Prop :=
  ∀ L, UniformBQP L → ∃ f : QuantumFamily, Uniformity.pUniform.quantum f ∧
    PolyBounded (fun n => (f n).ancillas) ∧ PolyBounded (fun n => (f n).gates.length) ∧
    DecidesQuantum f L ∧ LogHadamard f

/-- **PROVED.** The conjecture is literally `LogHadamardLemma` from `ClassicalSimulation`. -/
theorem sparseHadamard_iff_logHadamardLemma : SparseHadamardConjecture ↔ LogHadamardLemma :=
  Iff.rfl

/-! ## (b) Relation to `P = BQP` -/

/-- **PROVED.** The classical-to-quantum compiler (`NAND ↦ [Toffoli, X]`) emits no Hadamards. -/
theorem hCount_compileGates {m : Nat} (gs : List (ClassicalGate m)) : hCount (compileGates gs) = 0 := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp only [compileGates, compileGate, List.cons_append, List.nil_append, hCount, ih]

theorem hFree_logHadamard {f : QuantumFamily} (h : ∀ n, hCount (f n).gates = 0) : LogHadamard f :=
  ⟨0, 0, fun n => by rw [h n]; exact Nat.zero_le _⟩

/-- **PROVED.** Every `UniformP` language has a P-uniform, polynomial-size, Hadamard-free
    (hence log-Hadamard) deciding quantum family: the compiled classical family. -/
theorem uniformP_hfree_family {L : Language} (hL : UniformP L) :
    ∃ f : QuantumFamily, Uniformity.pUniform.quantum f ∧
      PolyBounded (fun n => (f n).ancillas) ∧ PolyBounded (fun n => (f n).gates.length) ∧
      DecidesQuantum f L ∧ (∀ n, hCount (f n).gates = 0) := by
  obtain ⟨g, hU, hAnc, hSize, hDec⟩ := hL
  refine ⟨compileFamily g, Uniformity.pUniform.compile_preserves g hU, hAnc, ?_, ?_,
    fun n => hCount_compileGates (g n).gates⟩
  · have hEq : (fun n => (compileFamily g n).gates.length) = (fun n => 2 * (g n).gates.length) := by
      funext n; exact compileGates_length (g n).gates
    rw [hEq]
    exact PolyBounded.scale 2 hSize
  · intro x
    have hW := acceptWeight_compile (g x.length) (Bits.ofList x)
    have hH := hadamards_compile (g x.length) (Bits.ofList x)
    constructor
    · intro hx
      have hOut : evalClassical (g x.length) (Bits.ofList x) = true := (hDec x).mp hx
      show 3 * acceptWeight (runQuantum (compileCircuit (g x.length)) (Bits.ofList x))
        (compileCircuit (g x.length)).output ≥
          2 * 2 ^ (runQuantum (compileCircuit (g x.length)) (Bits.ofList x)).hadamards
      rw [hW, hH, hOut]; decide
    · intro hnx
      have hOut : evalClassical (g x.length) (Bits.ofList x) = false := by
        cases h : evalClassical (g x.length) (Bits.ofList x) with
        | false => rfl
        | true => exact False.elim (hnx ((hDec x).mpr h))
      show 3 * acceptWeight (runQuantum (compileCircuit (g x.length)) (Bits.ofList x))
        (compileCircuit (g x.length)).output ≤
          2 ^ (runQuantum (compileCircuit (g x.length)) (Bits.ofList x)).hadamards
      rw [hW, hH, hOut]; decide

/-- **PROVED.** `P = BQP` (uniform) implies the sparse-Hadamard conjecture. -/
theorem sparseHadamard_of_P_eq_BQP (h : P_eq_BQP_uniform) : SparseHadamardConjecture := by
  intro L hL
  have hP : UniformP L := by
    have : UniformP = UniformBQP := h
    rw [this]; exact hL
  obtain ⟨f, hU, hA, hG, hD, hH⟩ := uniformP_hfree_family hP
  exact ⟨f, hU, hA, hG, hD, hFree_logHadamard hH⟩

/-- **PROVED.** The conjecture gives every `UniformBQP` language a classical decider
    (`simAccept` on a P-uniform family) with polynomial `simCost`. -/
theorem sparseHadamard_classical_decider (h : SparseHadamardConjecture) (L : Language)
    (hL : UniformBQP L) :
    ∃ f : QuantumFamily, Uniformity.pUniform.quantum f ∧
      (∀ x : List Bool, L x ↔ simAccept (f x.length) (Bits.ofList x) = true) ∧
      PolyBounded (fun n => simCost (f n)) :=
  logHadamardLemma_suffices h L hL

/-- **Statement of the former engineering gap; now PROVED** as `LogHUniform.simAcceptTMGap`
    (`LogHUniform.lean`, no extra hypotheses). A P-uniform polynomial-size log-Hadamard family
    deciding `L` puts `L` in `UniformP`. It is not built in this file: the proof goes through
    a quantum-to-classical circuit compiler (`LHC.compile`, correct and polynomial size) emitted
    by a polynomial-time `MultiTapeDTM` (`RM.emitter`), assembled as `LogHUniform.logHCompiler`
    and fed to `simAcceptTMGap_of_compiler` in `SimAcceptGap.lean`. -/
def SimAcceptTMGap : Prop :=
  ∀ (f : QuantumFamily) (L : Language), Uniformity.pUniform.quantum f →
    PolyBounded (fun n => (f n).ancillas) → PolyBounded (fun n => (f n).gates.length) →
    DecidesQuantum f L → LogHadamard f → UniformP L

/-- **PROVED.** The conjecture implies `P = BQP`, given `SimAcceptTMGap` as an argument; that
    argument is now supplied by the proved `LogHUniform.simAcceptTMGap`, giving the
    hypothesis-free `LogHUniform.P_eq_BQP_of_sparseHadamard`. -/
theorem P_eq_BQP_of_sparseHadamard (gap : SimAcceptTMGap) (h : SparseHadamardConjecture) :
    P_eq_BQP_uniform := by
  show UniformP = UniformBQP
  funext L
  apply propext
  constructor
  · exact uniform_p_subset_bqp L
  · intro hL
    obtain ⟨f, hU, hA, hG, hD, hLog⟩ := h L hL
    exact gap f L hU hA hG hD hLog

/-- **PROVED.** Given `SimAcceptTMGap` as an argument (proved unconditionally as
    `LogHUniform.simAcceptTMGap`; see `LogHUniform.sparseHadamard_iff_P_eq_BQP` for the
    hypothesis-free form), the sparse-Hadamard conjecture is equivalent to `P = BQP`: proving
    or refuting it is exactly as hard as the open problem. -/
theorem sparseHadamard_iff_P_eq_BQP (gap : SimAcceptTMGap) :
    SparseHadamardConjecture ↔ P_eq_BQP_uniform :=
  ⟨P_eq_BQP_of_sparseHadamard gap, sparseHadamard_of_P_eq_BQP⟩

/-! ## (c) Hadamard cancellation (`H H = 2 · id` in this model) -/

def isHH {m : Nat} : QGate m → QGate m → Bool
  | .h a, .h b => a == b
  | _, _ => false

theorem isHH_eq {m : Nat} {g₁ g₂ : QGate m} (h : isHH g₁ g₂ = true) : ∃ a, g₁ = .h a ∧ g₂ = .h a := by
  cases g₁ <;> cases g₂ <;> simp [isHH] at h
  subst h
  exact ⟨_, rfl, rfl⟩

/-- Remove adjacent pairs `H_a H_a` (left to right). -/
def cancelHH {m : Nat} : List (QGate m) → List (QGate m)
  | [] => []
  | [g] => [g]
  | g₁ :: g₂ :: rest => if isHH g₁ g₂ then cancelHH rest else g₁ :: cancelHH (g₂ :: rest)
termination_by gs => gs.length

theorem cancelHH_length {m : Nat} : ∀ (gs : List (QGate m)), (cancelHH gs).length ≤ gs.length
  | [] => by simp [cancelHH]
  | [g] => by simp [cancelHH]
  | g₁ :: g₂ :: rest => by
    rw [cancelHH]
    split
    · have := cancelHH_length rest
      simp only [List.length_cons]; omega
    · have := cancelHH_length (g₂ :: rest)
      simp only [List.length_cons] at this ⊢; omega
termination_by gs => gs.length

/-- **PROVED.** Cancelling `k` pairs removes `2k` Hadamards and scales every amplitude by
    `2^k` (for every start state). -/
theorem cancelHH_spec {m : Nat} : ∀ (gs : List (QGate m)), ∃ k,
    hCount gs = hCount (cancelHH gs) + 2 * k ∧
    ∀ (st : QState m) (bs : Bits m), (evalQGates gs st).amp bs = 2 ^ k * (evalQGates (cancelHH gs) st).amp bs
  | [] => ⟨0, by simp [cancelHH, hCount], fun st bs => by simp [cancelHH]⟩
  | [g] => ⟨0, by simp [cancelHH], fun st bs => by simp [cancelHH]⟩
  | g₁ :: g₂ :: rest => by
    rw [cancelHH]
    split
    · rename_i hhh
      obtain ⟨a, rfl, rfl⟩ := isHH_eq hhh
      obtain ⟨k, hk, hamp⟩ := cancelHH_spec rest
      refine ⟨k + 1, ?_, fun st bs => ?_⟩
      · simp only [hCount]; omega
      · rw [evalQGates_cons, evalQGates_cons]
        have hst : (applyQGate (.h a) (applyQGate (.h a) st)).amp = (st.smul 2).amp :=
          funext (applyQGate_hh_amp a st)
        rw [evalQGates_amp_congr _ _ _ hst, evalQGates_smul]
        show 2 * (evalQGates rest st).amp bs = _
        rw [hamp, Int.pow_succ]
        grind
    · obtain ⟨k, hk, hamp⟩ := cancelHH_spec (g₂ :: rest)
      refine ⟨k, ?_, fun st bs => ?_⟩
      · cases g₁ <;> simp only [hCount] <;> omega
      · show (evalQGates (g₂ :: rest) (applyQGate g₁ st)).amp bs =
          2 ^ k * (evalQGates (cancelHH (g₂ :: rest)) (applyQGate g₁ st)).amp bs
        exact hamp _ bs
termination_by gs => gs.length

/-- Normalized circuit: same wires and output, `H H` pairs cancelled. -/
def normCircuit {n : Nat} (c : QuantumCircuit n) : QuantumCircuit n :=
  { ancillas := c.ancillas, gates := cancelHH c.gates, output := c.output }

theorem acceptWeight_scale {m : Nat} (s₁ s₂ : QState m) (out : Fin m) (k : Nat)
    (h : ∀ bs, s₁.amp bs = 2 ^ k * s₂.amp bs) :
    acceptWeight s₁ out = 4 ^ k * acceptWeight s₂ out := by
  unfold acceptWeight
  rw [← sumOver_mul_left]
  apply sumOver_congr
  intro bs
  rw [h, Int.natAbs_mul, Int.natAbs_pow]
  cases bs.get out
  · simp
  · simp only [ite_true]
    rw [Nat.mul_pow, ← Nat.pow_mul, show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_mul, Nat.mul_comm k 2]
    rfl

theorem scale_iff (W P k : Nat) :
    (3 * W ≥ 2 * P ↔ 3 * (4 ^ k * W) ≥ 2 * (4 ^ k * P)) ∧
    (3 * W ≤ P ↔ 3 * (4 ^ k * W) ≤ 4 ^ k * P) := by
  have h4 : 0 < 4 ^ k := Nat.pow_pos (by omega)
  constructor
  · rw [show 3 * (4 ^ k * W) = 4 ^ k * (3 * W) by grind,
      show 2 * (4 ^ k * P) = 4 ^ k * (2 * P) by grind]
    exact (Nat.mul_le_mul_left_iff h4).symm
  · rw [show 3 * (4 ^ k * W) = 4 ^ k * (3 * W) by grind]
    exact (Nat.mul_le_mul_left_iff h4).symm

/-- **PROVED.** H-cancellation preserves acceptance and rejection. -/
theorem normCircuit_accepts_iff {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    (accepts (runQuantum (normCircuit c) x) c.output ↔ accepts (runQuantum c x) c.output) ∧
    (rejects (runQuantum (normCircuit c) x) c.output ↔ rejects (runQuantum c x) c.output) := by
  obtain ⟨k, hk, hamp⟩ := cancelHH_spec c.gates
  have hW := acceptWeight_scale (runQuantum c x) (runQuantum (normCircuit c) x) c.output k
    (fun bs => hamp _ bs)
  have e : 2 ^ (hCount (cancelHH c.gates) + 2 * k) = 4 ^ k * 2 ^ hCount (cancelHH c.gates) := by
    rw [Nat.pow_add, Nat.pow_mul, Nat.mul_comm]
  unfold accepts rejects
  rw [runQuantum_hadamards, runQuantum_hadamards, hW, hk, e]
  exact scale_iff _ _ k

/-- **PROVED.** Normalizing every circuit of a deciding family yields a deciding family of the
    same language, with no more ancillas or gates and no more Hadamards. (P-uniformity of the
    normalized family would again need a TM for `cancelHH`; not done.) -/
theorem normFamily_decides {f : QuantumFamily} {L : Language} (hD : DecidesQuantum f L) :
    DecidesQuantum (fun n => normCircuit (f n)) L := by
  intro x
  have h := normCircuit_accepts_iff (f x.length) (Bits.ofList x)
  exact ⟨fun hx => h.1.mpr ((hD x).1 hx), fun hx => h.2.mpr ((hD x).2 hx)⟩

theorem cancelHH_doubleH {m : Nat} (l : List (Fin m)) :
    cancelHH (l.flatMap fun i => [QGate.h i, QGate.h i]) = [] := by
  induction l with
  | nil => simp [cancelHH]
  | cons i l ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append]
    rw [cancelHH, ite_eq_left (by simp [isHH])]
    exact ih

/-- **PROVED.** The counterexample from `ClassicalSimulation` is not a counterexample to the
    conjecture: `doubleHWall` normalizes to an H-free family deciding the same language. -/
theorem doubleHWall_normalizes :
    DecidesQuantum (fun n => normCircuit (doubleHWall n)) (fun _ => False) ∧
      ∀ n, hCount (normCircuit (doubleHWall n)).gates = 0 := by
  refine ⟨normFamily_decides doubleHWall_decides, fun n => ?_⟩
  show hCount (cancelHH ((List.finRange (n + 1)).flatMap fun i => [QGate.h i, QGate.h i])) = 0
  rw [cancelHH_doubleH]
  rfl

end PvsBQP
