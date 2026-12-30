import MatchgateUniform
import SymSubspaceUniform
import ExcitationUniform
import UnifiedFrontier
import NonTrivialWitnesses

/-!
# Circuit-Equivalence-Invariant Semantic Predicates for Pillars 3, 4, and 6

This module upgrades Pillars 3 (`Matchgate`), 4 (`SymSubspace`), and 6 (`Excitation`)
from canonical syntactic gate-block parsers to intrinsic, circuit-equivalence-invariant
semantic predicates:

1. **Exact dyadic semantic equivalence (`QStateEquiv`, `CircuitSemEquiv`, `FamilySemEquiv`):**
   Two quantum circuits are semantically equivalent when they induce the same unitary
   evolution on all computational basis states up to exact `(√2)^(2k) = 2^k` dyadic
   Hadamard-counter rescaling, preserving `accepts`, `rejects`, and `DecidesQuantum`.
2. **Pillar 3 (`SemMatchgateCircuit`, `SemMatchgateFamily`):**
   Fermionic Gaussian covariance orthogonality: for every computational input `x`,
   the Majorana covariance matrix `C_{a,b} = covMat (runQuantum c x) a b` satisfies
   `C · Cᵀ = (totalWeight (runQuantum c x))² · I_m`.
3. **Pillar 4 (`SemSymSubspaceCircuit`, `SemSymSubspaceFamily`):**
   `S_w × S_{m-w}` bi-symmetry: for every computational basis state `s`, the output
   state `evalQGates c.gates (basisState s)` assigns identical amplitudes to basis
   states with the same `(hwOn s bs, hwOff s bs)` signature.
4. **Pillar 6 (`SemExcitationCircuit`, `SemExcitationFamily`):**
   Bounded-excitation (`≤ 2`) support confinement: for every computational input `x`,
   every basis state at Hamming distance `> 2` from `x.padZeros c.ancillas` has
   amplitude `0` in `runQuantum c x`.

We prove:
- **Equivalence invariance** for all three semantic predicates.
- **Soundness of the syntactic parsers** (`IsMatchgateCircuit → SemMatchgateCircuit`,
  `IsSymSubspaceCircuit → SemSymSubspaceCircuit`, `IsExcitationCircuit → SemExcitationCircuit`).
- **Strict semantic-over-syntactic generalization** via explicit cancelling-gate witnesses.
- **Full 3×3 intrinsic pairwise separations** among Pillars 3, 4, and 6 (for all `n`).
- **Intrinsic non-trivial-language separation**: `parityTreewidthSextupleWitness`
  (deciding `ParityLang`) escapes all three semantic predicates, so no semantically
  equivalent rewrite of it can lie in any of the three pillars.
- **Sealed `SemanticPredicates → UniformP` boundary**: `UniformP` is obtained only
  when a language is decided by a family that has a P-uniform semantically
  equivalent canonical representative accepted by the syntactic parser of
  Pillar 3, 4 or 6 (`semEquiv_matchgate_in_uniformP`,
  `semEquiv_symSubspace_in_uniformP`, `semEquiv_excitation_in_uniformP`,
  `semEquiv_threePillar_in_uniformP`). Semantic membership alone is not a
  `UniformP` inclusion.
-/

namespace PvsBQP
namespace SemanticPredicates

open PvsBQP
open PvsBQP.MatchgateCore
open PvsBQP.SymSubspaceCore
open PvsBQP.ExcitationCore

/-! ## 1. Exact Dyadic State & Circuit Semantic Equivalence -/

/-- Exact dyadic state-vector equivalence: two `QState m` represent the same physical
    vector `amp bs / (√2)^hadamards` up to a power-of-2 Hadamard-counter rescaling. -/
def QStateEquiv {m : Nat} (st₁ st₂ : QState m) : Prop :=
  ∃ k₁ k₂ : Nat,
    st₁.hadamards + 2 * k₁ = st₂.hadamards + 2 * k₂ ∧
    ∀ bs : Bits m, ((2 ^ k₁ : Nat) : Int) * st₁.amp bs = ((2 ^ k₂ : Nat) : Int) * st₂.amp bs

theorem QStateEquiv.refl {m : Nat} (st : QState m) : QStateEquiv st st :=
  ⟨0, 0, rfl, fun _ => rfl⟩

theorem QStateEquiv.symm {m : Nat} {st₁ st₂ : QState m} (h : QStateEquiv st₁ st₂) :
    QStateEquiv st₂ st₁ := by
  obtain ⟨k₁, k₂, hh, ha⟩ := h
  exact ⟨k₂, k₁, hh.symm, fun bs => (ha bs).symm⟩

theorem QStateEquiv.trans {m : Nat} {st₁ st₂ st₃ : QState m}
    (h₁₂ : QStateEquiv st₁ st₂) (h₂₃ : QStateEquiv st₂ st₃) :
    QStateEquiv st₁ st₃ := by
  obtain ⟨a₁, a₂, hh₁, ha₁⟩ := h₁₂
  obtain ⟨b₂, b₃, hh₂, ha₂⟩ := h₂₃
  refine ⟨a₁ + b₂, a₂ + b₃, by omega, fun bs => ?_⟩
  have h1 := ha₁ bs
  have h2 := ha₂ bs
  calc ((2 ^ (a₁ + b₂) : Nat) : Int) * st₁.amp bs
      = ((2 ^ b₂ : Nat) : Int) * (((2 ^ a₁ : Nat) : Int) * st₁.amp bs) := by
          rw [Nat.pow_add, Int.natCast_mul]; ac_rfl
    _ = ((2 ^ b₂ : Nat) : Int) * (((2 ^ a₂ : Nat) : Int) * st₂.amp bs) := by rw [h1]
    _ = ((2 ^ a₂ : Nat) : Int) * (((2 ^ b₂ : Nat) : Int) * st₂.amp bs) := by ac_rfl
    _ = ((2 ^ a₂ : Nat) : Int) * (((2 ^ b₃ : Nat) : Int) * st₃.amp bs) := by rw [h2]
    _ = ((2 ^ (a₂ + b₃) : Nat) : Int) * st₃.amp bs := by
          rw [Nat.pow_add, Int.natCast_mul]; ac_rfl

private theorem pow2_int_ne_zero (k : Nat) : ((2 ^ k : Nat) : Int) ≠ 0 := by
  intro h
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  omega

private theorem int_mul_cancel_pow2 {k : Nat} {x y : Int}
    (h : ((2 ^ k : Nat) : Int) * x = ((2 ^ k : Nat) : Int) * y) : x = y :=
  Int.eq_of_mul_eq_mul_left (pow2_int_ne_zero k) h

theorem QStateEquiv.amp_eq_zero_iff {m : Nat} {st₁ st₂ : QState m}
    (h : QStateEquiv st₁ st₂) (bs : Bits m) :
    st₁.amp bs = 0 ↔ st₂.amp bs = 0 := by
  obtain ⟨k₁, k₂, _, ha⟩ := h
  have hbs := ha bs
  constructor
  · intro hz
    rw [hz, Int.mul_zero] at hbs
    exact int_mul_cancel_pow2 (k := k₂) (by rw [← hbs, Int.mul_zero])
  · intro hz
    rw [hz, Int.mul_zero] at hbs
    exact int_mul_cancel_pow2 (k := k₁) (by rw [hbs, Int.mul_zero])

theorem QStateEquiv.amp_eq_iff {m : Nat} {st₁ st₂ : QState m}
    (h : QStateEquiv st₁ st₂) (bs₁ bs₂ : Bits m) :
    st₁.amp bs₁ = st₁.amp bs₂ ↔ st₂.amp bs₁ = st₂.amp bs₂ := by
  obtain ⟨k₁, k₂, _, ha⟩ := h
  constructor
  · intro heq
    apply int_mul_cancel_pow2 (k := k₂)
    rw [← ha bs₁, ← ha bs₂, heq]
  · intro heq
    apply int_mul_cancel_pow2 (k := k₁)
    rw [ha bs₁, ha bs₂, heq]

theorem QStateEquiv.applyQGate {m : Nat} (g : QGate m) {st₁ st₂ : QState m}
    (h : QStateEquiv st₁ st₂) :
    QStateEquiv (PvsBQP.applyQGate g st₁) (PvsBQP.applyQGate g st₂) := by
  obtain ⟨k₁, k₂, hh, ha⟩ := h
  cases g with
  | x t =>
    exact ⟨k₁, k₂, hh, fun bs => ha (bs.flip t)⟩
  | cnot c t _ =>
    refine ⟨k₁, k₂, hh, fun bs => ?_⟩
    simp only [PvsBQP.applyQGate]
    split
    · exact ha (bs.flip t)
    · exact ha bs
  | toffoli c1 c2 t _ _ =>
    refine ⟨k₁, k₂, hh, fun bs => ?_⟩
    simp only [PvsBQP.applyQGate]
    split
    · exact ha (bs.flip t)
    · exact ha bs
  | h t =>
    refine ⟨k₁, k₂, by simp only [PvsBQP.applyQGate]; omega, fun bs => ?_⟩
    simp only [PvsBQP.applyQGate]
    split
    · rw [Int.mul_sub, Int.mul_sub, ha (bs.set t false), ha (bs.set t true)]
    · rw [Int.mul_add, Int.mul_add, ha (bs.set t false), ha (bs.set t true)]

theorem QStateEquiv.evalQGates {m : Nat} (gs : List (QGate m)) {st₁ st₂ : QState m}
    (h : QStateEquiv st₁ st₂) :
    QStateEquiv (PvsBQP.evalQGates gs st₁) (PvsBQP.evalQGates gs st₂) := by
  induction gs generalizing st₁ st₂ with
  | nil => exact h
  | cons g rest ih =>
    simp only [PvsBQP.evalQGates, List.foldl_cons]
    exact ih (QStateEquiv.applyQGate g h)

private theorem sumOver_mul_left {m : Nat} (c : Nat) (f : Bits m → Nat) :
    sumOver m (fun bs => c * f bs) = c * sumOver m f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumOver, ih, Nat.mul_add]

private theorem sumOver_congr_local {m : Nat} {f g : Bits m → Nat}
    (h : ∀ bs, f bs = g bs) : sumOver m f = sumOver m g := by
  induction m with
  | zero => exact h .nil
  | succ m ih =>
    simp only [sumOver]
    rw [ih (fun bs => h (.cons false bs)), ih (fun bs => h (.cons true bs))]

private theorem acceptWeight_scale_eq {m : Nat} {st₁ st₂ : QState m} {k₁ k₂ : Nat}
    (ha : ∀ bs : Bits m, ((2 ^ k₁ : Nat) : Int) * st₁.amp bs = ((2 ^ k₂ : Nat) : Int) * st₂.amp bs)
    (out : Fin m) :
    4 ^ k₁ * acceptWeight st₁ out = 4 ^ k₂ * acceptWeight st₂ out := by
  unfold acceptWeight
  rw [← sumOver_mul_left, ← sumOver_mul_left]
  apply sumOver_congr_local
  intro bs
  cases bs.get out with
  | false => simp
  | true =>
    simp only [↓reduceIte]
    have habs : 2 ^ k₁ * (st₁.amp bs).natAbs = 2 ^ k₂ * (st₂.amp bs).natAbs := by
      have h := congrArg Int.natAbs (ha bs)
      simpa [Int.natAbs_mul] using h
    have hsq := congrArg (fun z => z ^ 2) habs
    have h4 : ∀ k : Nat, (2 ^ k) ^ 2 = 4 ^ k := fun k => by
      rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
    simpa [Nat.mul_pow, h4] using hsq

theorem QStateEquiv.accepts_iff {m : Nat} {st₁ st₂ : QState m}
    (h : QStateEquiv st₁ st₂) (out : Fin m) :
    accepts st₁ out ↔ accepts st₂ out := by
  obtain ⟨k₁, k₂, hh, ha⟩ := h
  have hw := acceptWeight_scale_eq ha out
  have hp : 4 ^ k₁ * 2 ^ st₁.hadamards = 4 ^ k₂ * 2 ^ st₂.hadamards := by
    have h4 : ∀ k : Nat, 4 ^ k = 2 ^ (2 * k) := fun k => by
      rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_mul]
    rw [h4 k₁, h4 k₂, ← Nat.pow_add, ← Nat.pow_add, Nat.add_comm (2 * k₁),
        Nat.add_comm (2 * k₂), hh]
  unfold accepts
  have h1 : 4 ^ k₁ * (3 * acceptWeight st₁ out) = 4 ^ k₂ * (3 * acceptWeight st₂ out) := by
    calc 4 ^ k₁ * (3 * acceptWeight st₁ out) = 3 * (4 ^ k₁ * acceptWeight st₁ out) := by ac_rfl
      _ = 3 * (4 ^ k₂ * acceptWeight st₂ out) := by rw [hw]
      _ = 4 ^ k₂ * (3 * acceptWeight st₂ out) := by ac_rfl
  have h2 : 4 ^ k₁ * (2 * 2 ^ st₁.hadamards) = 4 ^ k₂ * (2 * 2 ^ st₂.hadamards) := by
    calc 4 ^ k₁ * (2 * 2 ^ st₁.hadamards) = 2 * (4 ^ k₁ * 2 ^ st₁.hadamards) := by ac_rfl
      _ = 2 * (4 ^ k₂ * 2 ^ st₂.hadamards) := by rw [hp]
      _ = 4 ^ k₂ * (2 * 2 ^ st₂.hadamards) := by ac_rfl
  have hpos1 : 0 < 4 ^ k₁ := Nat.pow_pos (by decide)
  have hpos2 : 0 < 4 ^ k₂ := Nat.pow_pos (by decide)
  constructor
  · intro hle
    have hmul : 4 ^ k₁ * (2 * 2 ^ st₁.hadamards) ≤ 4 ^ k₁ * (3 * acceptWeight st₁ out) :=
      Nat.mul_le_mul_left _ hle
    rw [h1, h2] at hmul
    exact Nat.le_of_mul_le_mul_left hmul hpos2
  · intro hle
    have hmul : 4 ^ k₂ * (2 * 2 ^ st₂.hadamards) ≤ 4 ^ k₂ * (3 * acceptWeight st₂ out) :=
      Nat.mul_le_mul_left _ hle
    rw [← h1, ← h2] at hmul
    exact Nat.le_of_mul_le_mul_left hmul hpos1

theorem QStateEquiv.rejects_iff {m : Nat} {st₁ st₂ : QState m}
    (h : QStateEquiv st₁ st₂) (out : Fin m) :
    rejects st₁ out ↔ rejects st₂ out := by
  obtain ⟨k₁, k₂, hh, ha⟩ := h
  have hw := acceptWeight_scale_eq ha out
  have hp : 4 ^ k₁ * 2 ^ st₁.hadamards = 4 ^ k₂ * 2 ^ st₂.hadamards := by
    have h4 : ∀ k : Nat, 4 ^ k = 2 ^ (2 * k) := fun k => by
      rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_mul]
    rw [h4 k₁, h4 k₂, ← Nat.pow_add, ← Nat.pow_add, Nat.add_comm (2 * k₁),
        Nat.add_comm (2 * k₂), hh]
  unfold rejects
  have h1 : 4 ^ k₁ * (3 * acceptWeight st₁ out) = 4 ^ k₂ * (3 * acceptWeight st₂ out) := by
    calc 4 ^ k₁ * (3 * acceptWeight st₁ out) = 3 * (4 ^ k₁ * acceptWeight st₁ out) := by ac_rfl
      _ = 3 * (4 ^ k₂ * acceptWeight st₂ out) := by rw [hw]
      _ = 4 ^ k₂ * (3 * acceptWeight st₂ out) := by ac_rfl
  have hpos1 : 0 < 4 ^ k₁ := Nat.pow_pos (by decide)
  have hpos2 : 0 < 4 ^ k₂ := Nat.pow_pos (by decide)
  constructor
  · intro hle
    have hmul : 4 ^ k₁ * (3 * acceptWeight st₁ out) ≤ 4 ^ k₁ * 2 ^ st₁.hadamards :=
      Nat.mul_le_mul_left _ hle
    rw [h1, hp] at hmul
    exact Nat.le_of_mul_le_mul_left hmul hpos2
  · intro hle
    have hmul : 4 ^ k₂ * (3 * acceptWeight st₂ out) ≤ 4 ^ k₂ * 2 ^ st₂.hadamards :=
      Nat.mul_le_mul_left _ hle
    rw [← h1, ← hp] at hmul
    exact Nat.le_of_mul_le_mul_left hmul hpos1

/-- Exact unitary semantic equivalence between two `QuantumCircuit n` circuits:
    same ancilla count, same output wire, and equivalent state evolution on every
    computational basis state `s : Bits (n + c₁.ancillas)`. -/
def CircuitSemEquiv {n : Nat} (c₁ c₂ : QuantumCircuit n) : Prop :=
  ∃ hanc : c₁.ancillas = c₂.ancillas,
    (hanc ▸ c₁.output) = c₂.output ∧
    ∀ s : Bits (n + c₁.ancillas),
      QStateEquiv (hanc ▸ evalQGates c₁.gates (basisState s))
                  (evalQGates c₂.gates (basisState (hanc ▸ s)))

private theorem CircuitSemEquiv.elim {n : Nat} {c₁ c₂ : QuantumCircuit n}
    (h : CircuitSemEquiv c₁ c₂)
    {P : QuantumCircuit n → QuantumCircuit n → Prop}
    (hp : ∀ (a : Nat) (g₁ g₂ : List (QGate (n + a))) (o : Fin (n + a)),
      (∀ s : Bits (n + a),
        QStateEquiv (evalQGates g₁ (basisState s)) (evalQGates g₂ (basisState s))) →
      P ⟨a, g₁, o⟩ ⟨a, g₂, o⟩) :
    P c₁ c₂ := by
  cases c₁ with
  | mk a₁ g₁ o₁ =>
    cases c₂ with
    | mk a₂ g₂ o₂ =>
      obtain ⟨hanc, hout, heval⟩ := h
      dsimp only at hanc
      subst hanc
      dsimp only at hout heval
      subst hout
      exact hp a₁ g₁ g₂ o₁ heval

theorem CircuitSemEquiv.refl {n : Nat} (c : QuantumCircuit n) : CircuitSemEquiv c c :=
  ⟨rfl, rfl, fun _ => QStateEquiv.refl _⟩

theorem CircuitSemEquiv.symm {n : Nat} {c₁ c₂ : QuantumCircuit n}
    (h : CircuitSemEquiv c₁ c₂) : CircuitSemEquiv c₂ c₁ :=
  h.elim (P := fun x y => CircuitSemEquiv y x) fun _ _ _ _ heval =>
    ⟨rfl, rfl, fun s => (heval s).symm⟩

theorem CircuitSemEquiv.trans {n : Nat} {c₁ c₂ c₃ : QuantumCircuit n}
    (h₁₂ : CircuitSemEquiv c₁ c₂) (h₂₃ : CircuitSemEquiv c₂ c₃) :
    CircuitSemEquiv c₁ c₃ := by
  cases c₁ with | mk a₁ g₁ o₁ =>
  cases c₂ with | mk a₂ g₂ o₂ =>
  cases c₃ with | mk a₃ g₃ o₃ =>
  obtain ⟨h1, ho1, he1⟩ := h₁₂
  obtain ⟨h2, ho2, he2⟩ := h₂₃
  dsimp only at h1 h2
  subst h1
  subst h2
  dsimp only at ho1 ho2 he1 he2
  subst ho1
  subst ho2
  exact ⟨rfl, rfl, fun s => (he1 s).trans (he2 s)⟩

/-- Pointwise semantic equivalence of two quantum circuit families. -/
def FamilySemEquiv (f₁ f₂ : QuantumFamily) : Prop :=
  ∀ n, CircuitSemEquiv (f₁ n) (f₂ n)

theorem FamilySemEquiv.refl (f : QuantumFamily) : FamilySemEquiv f f :=
  fun n => CircuitSemEquiv.refl (f n)

theorem FamilySemEquiv.symm {f₁ f₂ : QuantumFamily} (h : FamilySemEquiv f₁ f₂) :
    FamilySemEquiv f₂ f₁ :=
  fun n => (h n).symm

theorem FamilySemEquiv.trans {f₁ f₂ f₃ : QuantumFamily}
    (h₁₂ : FamilySemEquiv f₁ f₂) (h₂₃ : FamilySemEquiv f₂ f₃) :
    FamilySemEquiv f₁ f₃ :=
  fun n => (h₁₂ n).trans (h₂₃ n)

private theorem CircuitSemEquiv.accepts_rejects_iff {n : Nat} {c₁ c₂ : QuantumCircuit n}
    (h : CircuitSemEquiv c₁ c₂) (x : Bits n) :
    (accepts (runQuantum c₁ x) c₁.output ↔ accepts (runQuantum c₂ x) c₂.output) ∧
    (rejects (runQuantum c₁ x) c₁.output ↔ rejects (runQuantum c₂ x) c₂.output) :=
  h.elim (P := fun d₁ d₂ =>
      (accepts (runQuantum d₁ x) d₁.output ↔ accepts (runQuantum d₂ x) d₂.output) ∧
      (rejects (runQuantum d₁ x) d₁.output ↔ rejects (runQuantum d₂ x) d₂.output))
    fun a _ _ o heval =>
      ⟨(heval (x.padZeros a)).accepts_iff o, (heval (x.padZeros a)).rejects_iff o⟩

theorem FamilySemEquiv.decides_iff {f₁ f₂ : QuantumFamily} {L : Language}
    (h : FamilySemEquiv f₁ f₂) :
    DecidesQuantum f₁ L ↔ DecidesQuantum f₂ L := by
  constructor <;> intro hdec x
  · have har := (h x.length).accepts_rejects_iff (Bits.ofList x)
    exact ⟨fun hx => har.1.mp ((hdec x).1 hx), fun hnx => har.2.mp ((hdec x).2 hnx)⟩
  · have har := (h x.length).accepts_rejects_iff (Bits.ofList x)
    exact ⟨fun hx => har.1.mpr ((hdec x).1 hx), fun hnx => har.2.mpr ((hdec x).2 hnx)⟩

/-- Cancelling `X; X` gate pair is exact identity. -/
theorem evalQGates_xx {m : Nat} (t : Fin m) (st : QState m) :
    evalQGates [.x t, .x t] st = st := by
  cases st with
  | mk amp had =>
    simp only [evalQGates, List.foldl_cons, List.foldl_nil, applyQGate]
    congr 1
    funext bs
    rw [Bits.flip_flip]

/-- Cancelling `H; H` gate pair is semantically equivalent to identity. -/
theorem evalQGates_hh_equiv {m : Nat} (t : Fin m) (st : QState m) :
    QStateEquiv (evalQGates [.h t, .h t] st) st := by
  refine ⟨0, 1, by simp [evalQGates, applyQGate], fun bs => ?_⟩
  simp only [evalQGates, List.foldl_cons, List.foldl_nil, applyQGate, Nat.pow_zero,
             Nat.pow_one, Int.natCast_one, Int.one_mul]
  have h00 : (bs.set t false).set t false = bs.set t false := Bits.set_set_same bs t false false
  have h01 : (bs.set t false).set t true = bs.set t true := Bits.set_set_same bs t false true
  have h10 : (bs.set t true).set t false = bs.set t false := Bits.set_set_same bs t true false
  have h11 : (bs.set t true).set t true = bs.set t true := Bits.set_set_same bs t true true
  have hg0 : (bs.set t false).get t = false := Bits.get_set_same bs t false
  have hg1 : (bs.set t true).get t = true := Bits.get_set_same bs t true
  cases hbt : bs.get t with
  | false =>
    have hbs : bs.set t false = bs := by rw [← hbt, Bits.set_get]
    simp only [hbt, hg1, h10, h11, hbs, Bool.false_eq_true, ↓reduceIte]
    omega
  | true =>
    have hbs : bs.set t true = bs := by rw [← hbt, Bits.set_get]
    simp only [hbt, hg0, h00, h01, hbs, Bool.false_eq_true, ↓reduceIte]
    omega

/-! ## 2. Pillar 3 — Semantic Matchgate (`IsGaussianCov`, `SemMatchgateCircuit`) -/

/-- Sum of an integer function over `0, 1, ..., n - 1`. -/
def sumNatInt : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumNatInt n f + f n

/-- Sum of an integer function over `Fin m`. -/
def sumFin (m : Nat) (f : Fin m → Int) : Int :=
  sumNatInt m (fun k => if h : k < m then f ⟨k, h⟩ else 0)

private theorem sumNatInt_congr {n : Nat} {f g : Nat → Int}
    (h : ∀ k, k < n → f k = g k) : sumNatInt n f = sumNatInt n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumNatInt]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

private theorem sumNatInt_zero (n : Nat) : sumNatInt n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumNatInt, ih]

private theorem sumNatInt_add (n : Nat) (f g : Nat → Int) :
    sumNatInt n (fun k => f k + g k) = sumNatInt n f + sumNatInt n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumNatInt, ih]; omega

private theorem sumNatInt_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumNatInt n (fun k => c * f k) = c * sumNatInt n f := by
  induction n with
  | zero => simp [sumNatInt]
  | succ n ih => simp only [sumNatInt, ih, Int.mul_add]

private theorem sumNatInt_ite_eq (n j : Nat) (v : Int) (hj : j < n) :
    sumNatInt n (fun k => if k = j then v else 0) = v := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumNatInt]
    by_cases hjn : j = n
    · subst hjn
      have hz : sumNatInt j (fun k => if k = j then v else 0) = 0 := by
        rw [sumNatInt_congr (g := fun _ => 0) (fun k hk => by simp [Nat.ne_of_lt hk])]
        exact sumNatInt_zero j
      simp [hz]
    · have hlt : j < n := by omega
      simp [ih hlt, Ne.symm hjn]

theorem sumFin_congr {m : Nat} {f g : Fin m → Int} (h : ∀ k, f k = g k) :
    sumFin m f = sumFin m g := by
  unfold sumFin
  apply sumNatInt_congr
  intro k hk
  simp [hk, h]

theorem sumFin_zero (m : Nat) : sumFin m (fun _ => 0) = 0 := by
  unfold sumFin
  rw [sumNatInt_congr (g := fun _ => 0) (fun k hk => by simp [hk])]
  exact sumNatInt_zero m

theorem sumFin_add {m : Nat} (f g : Fin m → Int) :
    sumFin m (fun k => f k + g k) = sumFin m f + sumFin m g := by
  unfold sumFin
  rw [← sumNatInt_add]
  apply sumNatInt_congr
  intro k hk
  simp [hk]

theorem sumFin_mul_left {m : Nat} (c : Int) (f : Fin m → Int) :
    sumFin m (fun k => c * f k) = c * sumFin m f := by
  unfold sumFin
  rw [← sumNatInt_mul_left]
  apply sumNatInt_congr
  intro k hk
  simp [hk]

theorem sumFin_ite_eq {m : Nat} (j : Fin m) (v : Int) :
    sumFin m (fun k => if k = j then v else 0) = v := by
  unfold sumFin
  rw [sumNatInt_congr (g := fun k => if k = j.val then v else 0) (fun k hk => by
    simp only [hk, ↓reduceDIte]
    by_cases hkj : k = j.val
    · have hfe : (⟨k, hk⟩ : Fin m) = j := Fin.ext hkj
      simp [hkj]
    · have hfe : (⟨k, hk⟩ : Fin m) ≠ j := fun e => hkj (congrArg Fin.val e)
      simp [hkj, hfe])]
  exact sumNatInt_ite_eq m j.val v j.isLt

private theorem sumFin_update_single {m : Nat} (f : Fin m → Int) (u : Fin m) (v : Int) :
    sumFin m (fun k => if k = u then v else f k) = sumFin m f + (v - f u) := by
  have hdiff : ∀ k : Fin m, (if k = u then v else f k) = f k + (if k = u then v - f u else 0) := by
    intro k; by_cases h : k = u <;> simp [h] <;> omega
  rw [sumFin_congr hdiff, sumFin_add, sumFin_ite_eq]

private theorem sumFin_swap2 {m : Nat} (u v : Fin m) (f : Fin m → Int) :
    sumFin m (fun k => f (MatchgateCore.swap2 u v k)) = sumFin m f := by
  by_cases huv : u = v
  · subst huv
    apply sumFin_congr; intro k
    unfold MatchgateCore.swap2
    by_cases h : k = u <;> simp [h]
  · have hstep : ∀ k : Fin m,
        f (MatchgateCore.swap2 u v k) =
          if k = u then f v else (if k = v then f u else f k) := by
      intro k
      unfold MatchgateCore.swap2
      by_cases hku : k = u
      · subst hku; simp
      · by_cases hkv : k = v
        · subst hkv; simp [hku]
        · simp [hku, hkv]
    rw [sumFin_congr hstep]
    let g : Fin m → Int := fun k => if k = v then f u else f k
    have h1 : sumFin m (fun k => if k = u then f v else g k) = sumFin m g + (f v - g u) :=
      sumFin_update_single g u (f v)
    have hgu : g u = f u := by simp [g]
    have h2 : sumFin m g = sumFin m f + (f u - f v) :=
      sumFin_update_single f v (f u)
    rw [h1, hgu, h2]; omega

/-- Fermionic Gaussian covariance orthogonality:
    `C · Cᵀ = (totalWeight st)² · I_m` where `C_{a,b} = covMat st a b`. -/
def IsGaussianCov {m : Nat} (st : QState m) : Prop :=
  ∀ a b : Fin m,
    sumFin m (fun k => MatchgateCore.covMat st a k * MatchgateCore.covMat st b k) =
      if a = b then ((MatchgateCore.totalWeight st : Nat) : Int) ^ 2 else 0

private theorem covMat_scale_eq {m : Nat} {st₁ st₂ : QState m} {k₁ k₂ : Nat}
    (ha : ∀ bs : Bits m, ((2 ^ k₁ : Nat) : Int) * st₁.amp bs = ((2 ^ k₂ : Nat) : Int) * st₂.amp bs)
    (a b : Fin m) :
    ((4 ^ k₁ : Nat) : Int) * MatchgateCore.covMat st₁ a b =
      ((4 ^ k₂ : Nat) : Int) * MatchgateCore.covMat st₂ a b := by
  unfold MatchgateCore.covMat
  rw [← MatchgateCore.sumOverInt_mul_left, ← MatchgateCore.sumOverInt_mul_left]
  apply MatchgateCore.sumOverInt_congr
  intro bs
  unfold MatchgateCore.applyA MatchgateCore.applyB
  have h4 : ∀ k : Nat, ((4 ^ k : Nat) : Int) = ((2 ^ k : Nat) : Int) * ((2 ^ k : Nat) : Int) := by
    intro k
    rw [← Int.natCast_mul, ← Nat.pow_two, ← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
  rw [h4 k₁, h4 k₂]
  have ha1 := ha (bs.flip a)
  have ha2 := ha (bs.flip b)
  calc ((2 ^ k₁ : Nat) : Int) * ((2 ^ k₁ : Nat) : Int) *
        (jwSign a bs * st₁.amp (bs.flip a) *
          (jwSign b bs * (if bs.get b then 1 else -1) * st₁.amp (bs.flip b)))
      = jwSign a bs * (jwSign b bs * (if bs.get b then 1 else -1)) *
          ((((2 ^ k₁ : Nat) : Int) * st₁.amp (bs.flip a)) *
           (((2 ^ k₁ : Nat) : Int) * st₁.amp (bs.flip b))) := by ac_rfl
    _ = jwSign a bs * (jwSign b bs * (if bs.get b then 1 else -1)) *
          ((((2 ^ k₂ : Nat) : Int) * st₂.amp (bs.flip a)) *
           (((2 ^ k₂ : Nat) : Int) * st₂.amp (bs.flip b))) := by rw [ha1, ha2]
    _ = ((2 ^ k₂ : Nat) : Int) * ((2 ^ k₂ : Nat) : Int) *
        (jwSign a bs * st₂.amp (bs.flip a) *
          (jwSign b bs * (if bs.get b then 1 else -1) * st₂.amp (bs.flip b))) := by ac_rfl

private theorem totalWeight_scale_eq {m : Nat} {st₁ st₂ : QState m} {k₁ k₂ : Nat}
    (ha : ∀ bs : Bits m, ((2 ^ k₁ : Nat) : Int) * st₁.amp bs = ((2 ^ k₂ : Nat) : Int) * st₂.amp bs) :
    ((4 ^ k₁ : Nat) : Int) * ((MatchgateCore.totalWeight st₁ : Nat) : Int) =
      ((4 ^ k₂ : Nat) : Int) * ((MatchgateCore.totalWeight st₂ : Nat) : Int) := by
  have hnat : 4 ^ k₁ * MatchgateCore.totalWeight st₁ = 4 ^ k₂ * MatchgateCore.totalWeight st₂ := by
    unfold MatchgateCore.totalWeight
    rw [← sumOver_mul_left, ← sumOver_mul_left]
    apply sumOver_congr_local
    intro bs
    have habs : 2 ^ k₁ * (st₁.amp bs).natAbs = 2 ^ k₂ * (st₂.amp bs).natAbs := by
      have h := congrArg Int.natAbs (ha bs)
      simpa [Int.natAbs_mul] using h
    have hsq := congrArg (fun z => z ^ 2) habs
    have h4 : ∀ k : Nat, (2 ^ k) ^ 2 = 4 ^ k := fun k => by
      rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
    simpa [Nat.mul_pow, h4] using hsq
  exact_mod_cast hnat

private theorem pow16_int_ne_zero (k : Nat) : ((16 ^ k : Nat) : Int) ≠ 0 := by
  intro h
  have hpos : 0 < 16 ^ k := Nat.pow_pos (by decide)
  omega

theorem isGaussianCov_of_equiv {m : Nat} {st₁ st₂ : QState m} (h : QStateEquiv st₁ st₂) :
    IsGaussianCov st₁ ↔ IsGaussianCov st₂ := by
  have hdir : ∀ {s₁ s₂ : QState m}, QStateEquiv s₁ s₂ → IsGaussianCov s₁ → IsGaussianCov s₂ := by
    intro s₁ s₂ heq hg a b
    obtain ⟨k₁, k₂, _, ha⟩ := heq
    have h16 : ∀ k : Nat, ((16 ^ k : Nat) : Int) = ((4 ^ k : Nat) : Int) * ((4 ^ k : Nat) : Int) := by
      intro k
      rw [← Int.natCast_mul, ← Nat.pow_two, ← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
    apply Int.eq_of_mul_eq_mul_left (pow16_int_ne_zero k₂)
    rw [← sumFin_mul_left]
    have hlhs : sumFin m (fun k => ((16 ^ k₂ : Nat) : Int) *
          (MatchgateCore.covMat s₂ a k * MatchgateCore.covMat s₂ b k)) =
        ((16 ^ k₁ : Nat) : Int) *
          sumFin m (fun k => MatchgateCore.covMat s₁ a k * MatchgateCore.covMat s₁ b k) := by
      rw [← sumFin_mul_left]
      apply sumFin_congr; intro k
      rw [h16 k₂, h16 k₁]
      have hc1 := covMat_scale_eq ha a k
      have hc2 := covMat_scale_eq ha b k
      calc ((4 ^ k₂ : Nat) : Int) * ((4 ^ k₂ : Nat) : Int) *
            (MatchgateCore.covMat s₂ a k * MatchgateCore.covMat s₂ b k)
          = (((4 ^ k₂ : Nat) : Int) * MatchgateCore.covMat s₂ a k) *
            (((4 ^ k₂ : Nat) : Int) * MatchgateCore.covMat s₂ b k) := by ac_rfl
        _ = (((4 ^ k₁ : Nat) : Int) * MatchgateCore.covMat s₁ a k) *
            (((4 ^ k₁ : Nat) : Int) * MatchgateCore.covMat s₁ b k) := by rw [← hc1, ← hc2]
        _ = ((4 ^ k₁ : Nat) : Int) * ((4 ^ k₁ : Nat) : Int) *
            (MatchgateCore.covMat s₁ a k * MatchgateCore.covMat s₁ b k) := by ac_rfl
    rw [hlhs, hg a b]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte]
      have htw := totalWeight_scale_eq ha
      have hsq : ∀ z : Int, z ^ 2 = z * z := fun z => by
        rw [show (2 : Nat) = 1 + 1 from rfl, Int.pow_succ, Int.pow_one]
      rw [h16 k₁, h16 k₂, hsq, hsq]
      calc ((4 ^ k₁ : Nat) : Int) * ((4 ^ k₁ : Nat) : Int) *
            (((MatchgateCore.totalWeight s₁ : Nat) : Int) * ((MatchgateCore.totalWeight s₁ : Nat) : Int))
          = (((4 ^ k₁ : Nat) : Int) * ((MatchgateCore.totalWeight s₁ : Nat) : Int)) *
            (((4 ^ k₁ : Nat) : Int) * ((MatchgateCore.totalWeight s₁ : Nat) : Int)) := by ac_rfl
        _ = (((4 ^ k₂ : Nat) : Int) * ((MatchgateCore.totalWeight s₂ : Nat) : Int)) *
            (((4 ^ k₂ : Nat) : Int) * ((MatchgateCore.totalWeight s₂ : Nat) : Int)) := by rw [htw]
        _ = ((4 ^ k₂ : Nat) : Int) * ((4 ^ k₂ : Nat) : Int) *
            (((MatchgateCore.totalWeight s₂ : Nat) : Int) * ((MatchgateCore.totalWeight s₂ : Nat) : Int)) := by ac_rfl
    · simp [hab]
  exact ⟨hdir h, hdir h.symm⟩

/-- Intrinsic semantic Matchgate predicate on a circuit:
    every computational input `x : Bits n` evolves to a fermionic Gaussian state. -/
def SemMatchgateCircuit {n : Nat} (c : QuantumCircuit n) : Prop :=
  ∀ x : Bits n, IsGaussianCov (runQuantum c x)

/-- Family-level semantic Matchgate predicate. -/
def SemMatchgateFamily (f : QuantumFamily) : Prop :=
  ∀ n, SemMatchgateCircuit (f n)

theorem semMatchgateCircuit_of_equiv {n : Nat} {c₁ c₂ : QuantumCircuit n}
    (h : CircuitSemEquiv c₁ c₂) :
    SemMatchgateCircuit c₁ ↔ SemMatchgateCircuit c₂ :=
  h.elim (P := fun d₁ d₂ => SemMatchgateCircuit d₁ ↔ SemMatchgateCircuit d₂) fun a _ _ _ heval => by
    constructor <;> intro hmg x
    · exact (isGaussianCov_of_equiv (heval (x.padZeros a))).mp (hmg x)
    · exact (isGaussianCov_of_equiv (heval (x.padZeros a))).mpr (hmg x)

theorem semMatchgateFamily_of_equiv {f₁ f₂ : QuantumFamily} (h : FamilySemEquiv f₁ f₂) :
    SemMatchgateFamily f₁ ↔ SemMatchgateFamily f₂ := by
  constructor <;> intro hmg n
  · exact (semMatchgateCircuit_of_equiv (h n)).mp (hmg n)
  · exact (semMatchgateCircuit_of_equiv (h n)).mpr (hmg n)

/-! ### Soundness of `MatchgateCore.IsMatchgateCircuit` -/

private theorem two_mul_two_mul (x y : Int) : 2 * x * (2 * y) = 4 * (x * y) := by
  rw [show (4 : Int) = 2 * 2 from rfl]; ac_rfl

private theorem house4Right_orth {m : Nat} (j : Fin m) (hj : j.val + 3 < m)
    (L : Fin m → Fin m → Int) (a b : Fin m) :
    sumFin m (fun k =>
      MatchgateCore.house4Right j hj L a k * MatchgateCore.house4Right j hj L b k) =
    4 * sumFin m (fun k => L a k * L b k) := by
  let j0 : Fin m := j
  let j1 : Fin m := ⟨j.val + 1, by omega⟩
  let j2 : Fin m := ⟨j.val + 2, by omega⟩
  let j3 : Fin m := ⟨j.val + 3, by omega⟩
  let Ta : Int := L a j0 + L a j1 + L a j2 + L a j3
  let Tb : Int := L b j0 + L b j1 + L b j2 + L b j3
  have hterm : ∀ k : Fin m,
      MatchgateCore.house4Right j hj L a k * MatchgateCore.house4Right j hj L b k =
        4 * (L a k * L b k) +
        (if k = j0 then (2 * L a j0 - Ta) * (2 * L b j0 - Tb) - 4 * (L a j0 * L b j0) else 0) +
        (if k = j1 then (2 * L a j1 - Ta) * (2 * L b j1 - Tb) - 4 * (L a j1 * L b j1) else 0) +
        (if k = j2 then (2 * L a j2 - Ta) * (2 * L b j2 - Tb) - 4 * (L a j2 * L b j2) else 0) +
        (if k = j3 then (2 * L a j3 - Ta) * (2 * L b j3 - Tb) - 4 * (L a j3 * L b j3) else 0) := by
    intro k
    unfold MatchgateCore.house4Right
    by_cases hk0 : k = j0
    · subst hk0
      have hne1 : j0 ≠ j1 := fun e => by have := congrArg Fin.val e; dsimp [j0, j1] at this; omega
      have hne2 : j0 ≠ j2 := fun e => by have := congrArg Fin.val e; dsimp [j0, j2] at this; omega
      have hne3 : j0 ≠ j3 := fun e => by have := congrArg Fin.val e; dsimp [j0, j3] at this; omega
      have hin : j0.val ≤ j0.val ∧ j0.val ≤ j0.val + 3 := ⟨Nat.le_refl _, by omega⟩
      simp only [j0, hin, and_self, ↓reduceIte, hne1, hne2, hne3]
      dsimp only [j0, j1, j2, j3, Ta, Tb]; omega
    · by_cases hk1 : k = j1
      · subst hk1
        have hne2 : j1 ≠ j2 := fun e => by have := congrArg Fin.val e; dsimp [j1, j2] at this; omega
        have hne3 : j1 ≠ j3 := fun e => by have := congrArg Fin.val e; dsimp [j1, j3] at this; omega
        have hin : j.val ≤ j1.val ∧ j1.val ≤ j.val + 3 := ⟨by dsimp [j1]; omega, by dsimp [j1]; omega⟩
        simp only [hin, and_self, ↓reduceIte, hk0, hne2, hne3]
        dsimp only [j0, j1, j2, j3, Ta, Tb]; omega
      · by_cases hk2 : k = j2
        · subst hk2
          have hne3 : j2 ≠ j3 := fun e => by have := congrArg Fin.val e; dsimp [j2, j3] at this; omega
          have hin : j.val ≤ j2.val ∧ j2.val ≤ j.val + 3 := ⟨by dsimp [j2]; omega, by dsimp [j2]; omega⟩
          simp only [hin, and_self, ↓reduceIte, hk0, hk1, hne3]
          dsimp only [j0, j1, j2, j3, Ta, Tb]; omega
        · by_cases hk3 : k = j3
          · subst hk3
            have hin : j.val ≤ j3.val ∧ j3.val ≤ j.val + 3 := ⟨by dsimp [j3]; omega, by dsimp [j3]; omega⟩
            simp only [hin, and_self, ↓reduceIte, hk0, hk1, hk2]
            dsimp only [j0, j1, j2, j3, Ta, Tb]; omega
          · have hout : ¬ (j.val ≤ k.val ∧ k.val ≤ j.val + 3) := by
              intro ⟨hlo, hhi⟩
              have hkv : k.val = j.val ∨ k.val = j.val + 1 ∨ k.val = j.val + 2 ∨ k.val = j.val + 3 := by omega
              rcases hkv with h | h | h | h
              · exact hk0 (Fin.ext h)
              · exact hk1 (Fin.ext h)
              · exact hk2 (Fin.ext h)
              · exact hk3 (Fin.ext h)
            simp only [hout, ↓reduceIte, hk0, hk1, hk2, hk3, Int.add_zero]
            exact two_mul_two_mul (L a k) (L b k)
  rw [sumFin_congr hterm, sumFin_add, sumFin_add, sumFin_add, sumFin_add,
      sumFin_mul_left, sumFin_ite_eq, sumFin_ite_eq, sumFin_ite_eq, sumFin_ite_eq]
  have hcancel :
      ((2 * L a j0 - Ta) * (2 * L b j0 - Tb) - 4 * (L a j0 * L b j0)) +
      ((2 * L a j1 - Ta) * (2 * L b j1 - Tb) - 4 * (L a j1 * L b j1)) +
      ((2 * L a j2 - Ta) * (2 * L b j2 - Tb) - 4 * (L a j2 * L b j2)) +
      ((2 * L a j3 - Ta) * (2 * L b j3 - Tb) - 4 * (L a j3 * L b j3)) = 0 := by
    have hexp : ∀ x y : Int, (2 * x - Ta) * (2 * y - Tb) - 4 * (x * y) =
        Ta * Tb - 2 * x * Tb - 2 * Ta * y := by
      intro x y
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, two_mul_two_mul]
      have h2 : Ta * (2 * y) = 2 * Ta * y := by ac_rfl
      rw [h2]; omega
    rw [hexp, hexp, hexp, hexp]
    have hsumA : 2 * L a j0 * Tb + 2 * L a j1 * Tb + 2 * L a j2 * Tb + 2 * L a j3 * Tb = 2 * (Ta * Tb) := by
      dsimp only [Ta]
      simp only [Int.mul_add, Int.add_mul]
      have hassoc : ∀ z : Int, 2 * z * Tb = 2 * (z * Tb) := fun z => Int.mul_assoc 2 z Tb
      rw [hassoc, hassoc, hassoc, hassoc]
    have hsumB : 2 * Ta * L b j0 + 2 * Ta * L b j1 + 2 * Ta * L b j2 + 2 * Ta * L b j3 = 2 * (Ta * Tb) := by
      dsimp only [Tb]
      simp only [Int.mul_add]
      have hassoc : ∀ z : Int, 2 * Ta * z = 2 * (Ta * z) := fun z => Int.mul_assoc 2 Ta z
      rw [hassoc, hassoc, hassoc, hassoc]
    omega
  omega

private theorem house4Left_orth {m : Nat} (j : Fin m) (hj : j.val + 3 < m)
    (M : Fin m → Fin m → Int) (C : Int)
    (hM : ∀ u v : Fin m, sumFin m (fun k => M u k * M v k) = if u = v then C else 0)
    (a b : Fin m) :
    sumFin m (fun k =>
      MatchgateCore.house4Left j hj M a k * MatchgateCore.house4Left j hj M b k) =
    if a = b then 4 * C else 0 := by
  let j0 : Fin m := j
  let j1 : Fin m := ⟨j.val + 1, by omega⟩
  let j2 : Fin m := ⟨j.val + 2, by omega⟩
  let j3 : Fin m := ⟨j.val + 3, by omega⟩
  let S : Fin m → Int := fun k => M j0 k + M j1 k + M j2 k + M j3 k
  have hS_dot : ∀ u : Fin m,
      sumFin m (fun k => S k * M u k) =
        if j.val ≤ u.val ∧ u.val ≤ j.val + 3 then C else 0 := by
    intro u
    have hexp : ∀ k : Fin m, S k * M u k =
        M j0 k * M u k + M j1 k * M u k + M j2 k * M u k + M j3 k * M u k := by
      intro k; dsimp only [S]; simp only [Int.add_mul]
    rw [sumFin_congr hexp, sumFin_add, sumFin_add, sumFin_add,
        hM j0 u, hM j1 u, hM j2 u, hM j3 u]
    by_cases h0 : j0 = u
    · subst h0
      have h1 : j1 ≠ j0 := fun e => by have := congrArg Fin.val e; dsimp [j0, j1] at this; omega
      have h2 : j2 ≠ j0 := fun e => by have := congrArg Fin.val e; dsimp [j0, j2] at this; omega
      have h3 : j3 ≠ j0 := fun e => by have := congrArg Fin.val e; dsimp [j0, j3] at this; omega
      have hin : j.val ≤ j0.val ∧ j0.val ≤ j.val + 3 := ⟨Nat.le_refl _, by omega⟩
      simp [h1, h2, h3, hin]
    · by_cases h1 : j1 = u
      · subst h1
        have h2 : j2 ≠ j1 := fun e => by have := congrArg Fin.val e; dsimp [j1, j2] at this; omega
        have h3 : j3 ≠ j1 := fun e => by have := congrArg Fin.val e; dsimp [j1, j3] at this; omega
        have hin : j.val ≤ j1.val ∧ j1.val ≤ j.val + 3 := ⟨by dsimp [j1]; omega, by dsimp [j1]; omega⟩
        simp [h0, h2, h3, hin]
      · by_cases h2 : j2 = u
        · subst h2
          have h3 : j3 ≠ j2 := fun e => by have := congrArg Fin.val e; dsimp [j2, j3] at this; omega
          have hin : j.val ≤ j2.val ∧ j2.val ≤ j.val + 3 := ⟨by dsimp [j2]; omega, by dsimp [j2]; omega⟩
          simp [h0, h1, h3, hin]
        · by_cases h3 : j3 = u
          · subst h3
            have hin : j.val ≤ j3.val ∧ j3.val ≤ j.val + 3 := ⟨by dsimp [j3]; omega, by dsimp [j3]; omega⟩
            simp [h0, h1, h2, hin]
          · have hout : ¬ (j.val ≤ u.val ∧ u.val ≤ j.val + 3) := by
              intro ⟨hlo, hhi⟩
              have huv : u.val = j.val ∨ u.val = j.val + 1 ∨ u.val = j.val + 2 ∨ u.val = j.val + 3 := by omega
              rcases huv with h | h | h | h
              · exact h0 (Fin.ext h.symm)
              · exact h1 (Fin.ext h.symm)
              · exact h2 (Fin.ext h.symm)
              · exact h3 (Fin.ext h.symm)
            simp [h0, h1, h2, h3, hout]
  have hS_sq : sumFin m (fun k => S k * S k) = 4 * C := by
    have hexp : ∀ k : Fin m, S k * S k =
        S k * M j0 k + S k * M j1 k + S k * M j2 k + S k * M j3 k := by
      intro k; dsimp only [S]; simp only [Int.mul_add]
    rw [sumFin_congr hexp, sumFin_add, sumFin_add, sumFin_add,
        hS_dot j0, hS_dot j1, hS_dot j2, hS_dot j3]
    have h0 : j.val ≤ j0.val ∧ j0.val ≤ j.val + 3 := ⟨Nat.le_refl _, by omega⟩
    have h1 : j.val ≤ j1.val ∧ j1.val ≤ j.val + 3 := ⟨by dsimp [j1]; omega, by dsimp [j1]; omega⟩
    have h2 : j.val ≤ j2.val ∧ j2.val ≤ j.val + 3 := ⟨by dsimp [j2]; omega, by dsimp [j2]; omega⟩
    have h3 : j.val ≤ j3.val ∧ j3.val ≤ j.val + 3 := ⟨by dsimp [j3]; omega, by dsimp [j3]; omega⟩
    simp only [h0, h1, h2, h3, and_self, ↓reduceIte]; omega
  unfold MatchgateCore.house4Left
  by_cases ha : j.val ≤ a.val ∧ a.val ≤ j.val + 3 <;>
  by_cases hb : j.val ≤ b.val ∧ b.val ≤ j.val + 3
  · simp only [ha, hb, and_self, ↓reduceIte]
    have hexp : ∀ k : Fin m,
        (2 * M a k - S k) * (2 * M b k - S k) =
          4 * (M a k * M b k) + (-2) * (S k * M b k) + (-2) * (S k * M a k) + S k * S k := by
      intro k
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, two_mul_two_mul]
      have h2 : 2 * M a k * S k = 2 * (S k * M a k) := by ac_rfl
      have h3 : S k * (2 * M b k) = 2 * (S k * M b k) := by ac_rfl
      rw [h2, h3]; omega
    rw [sumFin_congr hexp, sumFin_add, sumFin_add, sumFin_add,
        sumFin_mul_left, sumFin_mul_left, sumFin_mul_left,
        hM a b, hS_dot b, hS_dot a, hS_sq]
    simp only [ha, hb, and_self, ↓reduceIte]
    by_cases hab : a = b <;> simp [hab] <;> omega
  · simp only [ha, hb, and_self, ↓reduceIte]
    have hab : a ≠ b := fun e => hb (e ▸ ha)
    have hexp : ∀ k : Fin m,
        (2 * M a k - S k) * (2 * M b k) = 4 * (M a k * M b k) + (-2) * (S k * M b k) := by
      intro k
      rw [Int.sub_mul, two_mul_two_mul]
      have h2 : S k * (2 * M b k) = 2 * (S k * M b k) := by ac_rfl
      rw [h2]; omega
    have hcongr : sumFin m (fun k =>
        (2 * M a k - (M j k + M ⟨j.val + 1, by omega⟩ k + M ⟨j.val + 2, by omega⟩ k + M ⟨j.val + 3, by omega⟩ k)) *
        (2 * M b k)) =
      sumFin m (fun k => 4 * (M a k * M b k) + (-2) * (S k * M b k)) :=
      sumFin_congr hexp
    rw [hcongr, sumFin_add, sumFin_mul_left, sumFin_mul_left, hM a b, hS_dot b]
    simp [hab, hb]
  · simp only [ha, hb, and_self, ↓reduceIte]
    have hab : a ≠ b := fun e => ha (e.symm ▸ hb)
    have hexp : ∀ k : Fin m,
        2 * M a k * (2 * M b k - S k) = 4 * (M a k * M b k) + (-2) * (S k * M a k) := by
      intro k
      rw [Int.mul_sub, two_mul_two_mul]
      have h2 : 2 * M a k * S k = 2 * (S k * M a k) := by ac_rfl
      rw [h2]; omega
    have hcongr : sumFin m (fun k =>
        2 * M a k *
        (2 * M b k - (M j k + M ⟨j.val + 1, by omega⟩ k + M ⟨j.val + 2, by omega⟩ k + M ⟨j.val + 3, by omega⟩ k))) =
      sumFin m (fun k => 4 * (M a k * M b k) + (-2) * (S k * M a k)) :=
      sumFin_congr hexp
    rw [hcongr, sumFin_add, sumFin_mul_left, sumFin_mul_left, hM a b, hS_dot a]
    simp [hab, ha]
  · simp only [ha, hb, ↓reduceIte]
    rw [sumFin_congr (fun k => two_mul_two_mul (M a k) (M b k)), sumFin_mul_left, hM a b]
    by_cases hab : a = b <;> simp [hab]

private theorem stepCovMat_orth {m : Nat} (op : MatchgateOp m) (M : Fin m → Fin m → Int) (C : Int)
    (hM : ∀ u v : Fin m, sumFin m (fun k => M u k * M v k) = if u = v then C else 0)
    (a b : Fin m) :
    sumFin m (fun k => MatchgateCore.stepCovMat op M a k * MatchgateCore.stepCovMat op M b k) =
      if a = b then ((16 ^ MatchgateCore.opIsHouse4 op : Nat) : Int) * C else 0 := by
  cases op with
  | mgX j =>
    simp only [MatchgateCore.stepCovMat, MatchgateCore.opIsHouse4, Nat.pow_zero, Int.natCast_one, Int.one_mul]
    have hterm : ∀ k : Fin m,
        ((if j.val < a.val then (-1 : Int) else 1) * (if j.val ≤ k.val then -1 else 1) * M a k) *
        ((if j.val < b.val then (-1 : Int) else 1) * (if j.val ≤ k.val then -1 else 1) * M b k) =
        ((if j.val < a.val then (-1 : Int) else 1) * (if j.val < b.val then -1 else 1)) * (M a k * M b k) := by
      intro k
      by_cases hk : j.val ≤ k.val
      · simp only [hk, ↓reduceIte, Int.mul_neg, Int.neg_mul, Int.mul_one, Int.neg_neg]
        ac_rfl
      · simp only [hk, ↓reduceIte, Int.mul_one]
        ac_rfl
    rw [sumFin_congr hterm, sumFin_mul_left, hM a b]
    by_cases hab : a = b
    · subst hab; by_cases ha : j.val < a.val <;> simp [ha]
    · simp [hab]
  | mgZ j =>
    simp only [MatchgateCore.stepCovMat, MatchgateCore.opIsHouse4, Nat.pow_zero, Int.natCast_one, Int.one_mul]
    have hterm : ∀ k : Fin m,
        ((if a = j then (-1 : Int) else 1) * (if k = j then -1 else 1) * M a k) *
        ((if b = j then (-1 : Int) else 1) * (if k = j then -1 else 1) * M b k) =
        ((if a = j then (-1 : Int) else 1) * (if b = j then -1 else 1)) * (M a k * M b k) := by
      intro k
      by_cases hk : k = j
      · simp only [hk, ↓reduceIte, Int.mul_neg, Int.neg_mul, Int.mul_one, Int.neg_neg]
        ac_rfl
      · simp only [hk, ↓reduceIte, Int.mul_one]
        ac_rfl
    rw [sumFin_congr hterm, sumFin_mul_left, hM a b]
    by_cases hab : a = b
    · subst hab; by_cases ha : a = j <;> simp [ha]
    · simp [hab]
  | mgGHH j hj =>
    simp only [MatchgateCore.stepCovMat, MatchgateCore.opIsHouse4, Nat.pow_zero, Int.natCast_one, Int.one_mul]
    let j1 : Fin m := ⟨j.val + 1, hj⟩
    have hterm : ∀ k : Fin m,
        ((if k = j then (-1 : Int) else 1) * M (MatchgateCore.swap2 j j1 a) k) *
        ((if k = j then (-1 : Int) else 1) * M (MatchgateCore.swap2 j j1 b) k) =
        M (MatchgateCore.swap2 j j1 a) k * M (MatchgateCore.swap2 j j1 b) k := by
      intro k
      by_cases hk : k = j
      · simp only [hk, ↓reduceIte, Int.neg_mul, Int.mul_neg, Int.one_mul, Int.neg_neg]
      · simp only [hk, ↓reduceIte, Int.one_mul]
    rw [sumFin_congr hterm, hM]
    have hiff : MatchgateCore.swap2 j j1 a = MatchgateCore.swap2 j j1 b ↔ a = b := by
      constructor
      · intro h
        have := congrArg (MatchgateCore.swap2 j j1) h
        rwa [MatchgateCore.swap2_invol, MatchgateCore.swap2_invol] at this
      · intro h; rw [h]
    by_cases hab : a = b
    · simp [hab]
    · have hne : MatchgateCore.swap2 j j1 a ≠ MatchgateCore.swap2 j j1 b := fun h => hab (hiff.mp h)
      simp [hab, hne]
  | mgFSWAP j hj =>
    simp only [MatchgateCore.stepCovMat, MatchgateCore.opIsHouse4, Nat.pow_zero, Int.natCast_one, Int.one_mul]
    let j1 : Fin m := ⟨j.val + 1, hj⟩
    rw [sumFin_swap2 j j1 (fun k => M (MatchgateCore.swap2 j j1 a) k * M (MatchgateCore.swap2 j j1 b) k)]
    rw [hM]
    have hiff : MatchgateCore.swap2 j j1 a = MatchgateCore.swap2 j j1 b ↔ a = b := by
      constructor
      · intro h
        have := congrArg (MatchgateCore.swap2 j j1) h
        rwa [MatchgateCore.swap2_invol, MatchgateCore.swap2_invol] at this
      · intro h; rw [h]
    by_cases hab : a = b
    · simp [hab]
    · have hne : MatchgateCore.swap2 j j1 a ≠ MatchgateCore.swap2 j j1 b := fun h => hab (hiff.mp h)
      simp [hab, hne]
  | mgHouse4 j hj =>
    simp only [MatchgateCore.stepCovMat, MatchgateCore.opIsHouse4, Nat.pow_one]
    rw [house4Right_orth j (by omega), house4Left_orth j (by omega) M C hM a b]
    by_cases hab : a = b
    · simp [hab]; omega
    · simp [hab]

private theorem runCovMat_orth {m : Nat} (ops : List (MatchgateOp m)) (M : Fin m → Fin m → Int) (C : Int)
    (hM : ∀ u v : Fin m, sumFin m (fun k => M u k * M v k) = if u = v then C else 0) :
    ∀ a b : Fin m,
      sumFin m (fun k =>
        MatchgateCore.runCovMat ops M a k * MatchgateCore.runCovMat ops M b k) =
      if a = b then ((16 ^ MatchgateCore.opsHouse4Count ops : Nat) : Int) * C else 0 := by
  induction ops generalizing M C with
  | nil =>
    intro a b
    simp [MatchgateCore.runCovMat, MatchgateCore.opsHouse4Count, hM]
  | cons op rest ih =>
    intro a b
    have hrc : MatchgateCore.runCovMat (op :: rest) M =
        MatchgateCore.runCovMat rest (MatchgateCore.stepCovMat op M) := rfl
    rw [hrc]
    simp only [MatchgateCore.opsHouse4Count]
    have hstep := stepCovMat_orth op M C hM
    rw [ih (MatchgateCore.stepCovMat op M) (((16 ^ MatchgateCore.opIsHouse4 op : Nat) : Int) * C) hstep a b]
    by_cases hab : a = b
    · simp only [hab, ↓reduceIte, Nat.pow_add, Int.natCast_mul]
      ac_rfl
    · simp [hab]

private theorem initCovMat_orth {m : Nat} (s : Bits m) (a b : Fin m) :
    sumFin m (fun k =>
      MatchgateCore.initCovMat m s a k * MatchgateCore.initCovMat m s b k) =
    if a = b then 1 else 0 := by
  have hterm : ∀ k : Fin m,
      MatchgateCore.initCovMat m s a k * MatchgateCore.initCovMat m s b k =
        if k = a then (if a = b then 1 else 0) else 0 := by
    intro k
    unfold MatchgateCore.initCovMat
    by_cases hka : k = a
    · subst hka
      by_cases hab : k = b
      · subst hab; cases s.get k <;> simp
      · have hbk : b ≠ k := Ne.symm hab
        simp [hab, hbk]
    · have hak : a ≠ k := Ne.symm hka
      simp [hka, hak]
  rw [sumFin_congr hterm, sumFin_ite_eq]

private def countH {m : Nat} : List (QGate m) → Nat
  | [] => 0
  | .h _ :: r => 1 + countH r
  | _ :: r => countH r

private theorem hadamards_evalQGates_mg {m : Nat} (gs : List (QGate m)) (st : QState m) :
    (evalQGates gs st).hadamards = st.hadamards + countH gs := by
  induction gs generalizing st with
  | nil => simp [evalQGates, countH]
  | cons g r ih =>
    have hstep : evalQGates (g :: r) st = evalQGates r (applyQGate g st) := rfl
    rw [hstep, ih]
    cases g <;> simp [applyQGate, countH] <;> omega

private theorem hCount_opsGates_mg {m : Nat} (ops : List (MatchgateOp m)) :
    countH (MatchgateCore.opsGates ops) = MatchgateCore.opsHCount ops := by
  induction ops with
  | nil => rfl
  | cons op rest ih =>
    have hadd : ∀ l1 l2 : List (QGate m),
        countH (l1 ++ l2) = countH l1 + countH l2 := by
      intro l1 l2
      induction l1 with
      | nil => simp [countH]
      | cons g r ihr =>
        cases g <;> simp [countH, ihr] <;> omega
    change countH (MatchgateCore.opGates op ++ MatchgateCore.opsGates rest) =
      MatchgateCore.opHCount op + MatchgateCore.opsHCount rest
    rw [hadd, ih]
    cases op with
    | mgX _ => rfl
    | mgZ _ => rfl
    | mgGHH _ _ => rfl
    | mgFSWAP _ _ => rfl
    | mgHouse4 j hj =>
      have h1 : countH (MatchgateCore.house4Gates j hj) = 14 := by
        unfold MatchgateCore.house4Gates
        have hmap : ∀ (l : List (QGate 5)),
            countH (l.map (MatchgateCore.liftGate5 (MatchgateCore.house4Wires j hj)
              (MatchgateCore.house4Wires_inj j hj))) = countH l := by
          intro l
          induction l with
          | nil => rfl
          | cons g r ihr =>
            cases g <;> simp [MatchgateCore.liftGate5, countH, ihr]
        rw [hmap]
        rfl
      exact congrArg (· + MatchgateCore.opsHCount rest) h1

/-- **Soundness of Pillar 3 syntactic parser:** every canonical matchgate circuit
    (`MatchgateCore.IsMatchgateCircuit`) satisfies `SemMatchgateCircuit`. -/
theorem semMatchgateCircuit_of_isMatchgateCircuit {n : Nat} {c : QuantumCircuit n}
    (h : MatchgateCore.IsMatchgateCircuit c) :
    SemMatchgateCircuit c := by
  obtain ⟨ops, hgates, hhouse⟩ := h
  intro x a b
  let s := x.padZeros c.ancillas
  have hvalid : 0 < MatchgateCore.opsHouse4Count ops →
      MatchgateCore.ZeroOnFirst (basisState s).amp ∧ MatchgateCore.opsPreservesFirst ops = true := by
    intro hpos
    obtain ⟨hanc, hpres⟩ := hhouse hpos
    refine ⟨?_, hpres⟩
    intro hm bs h0
    simp only [basisState]
    have hne : bs ≠ s := by
      intro heq; subst heq
      have hget : s.get ⟨0, hm⟩ = false :=
        ExcitationCore.Bits.padZeros_get_anc x ⟨0, hm⟩ hanc
      rw [hget] at h0
      exact Bool.noConfusion h0
    simp [hne]
  have hcov : ∀ u v : Fin (n + c.ancillas),
      ((4 ^ MatchgateCore.opsHouse4Count ops : Nat) : Int) *
        MatchgateCore.covMat (runQuantum c x) u v =
      ((2 ^ MatchgateCore.opsHCount ops : Nat) : Int) *
        MatchgateCore.runCovMat ops (MatchgateCore.initCovMat (n + c.ancillas) s) u v := by
    intro u v
    have hrc : runQuantum c x = evalQGates (MatchgateCore.opsGates ops) (basisState s) := by
      unfold runQuantum; rw [hgates]
    rw [hrc]
    have heq := MatchgateCore.runCovMat_eq_covMat ops (basisState s) hvalid u v
    have hinit : MatchgateCore.covMat (basisState s) = MatchgateCore.initCovMat (n + c.ancillas) s := by
      funext p q; exact MatchgateCore.covMat_basisState s p q
    rwa [hinit] at heq
  have htw : MatchgateCore.totalWeight (runQuantum c x) = 2 ^ MatchgateCore.opsHCount ops := by
    rw [MatchgateCore.totalWeight_runQuantum]
    unfold runQuantum
    rw [hadamards_evalQGates_mg, hgates, hCount_opsGates_mg]
    simp [basisState]
  have horth := runCovMat_orth ops (MatchgateCore.initCovMat (n + c.ancillas) s) 1 (initCovMat_orth s) a b
  have h16 : ((16 ^ MatchgateCore.opsHouse4Count ops : Nat) : Int) =
      ((4 ^ MatchgateCore.opsHouse4Count ops : Nat) : Int) *
      ((4 ^ MatchgateCore.opsHouse4Count ops : Nat) : Int) := by
    rw [← Int.natCast_mul, ← Nat.pow_two, ← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
  apply Int.eq_of_mul_eq_mul_left (pow16_int_ne_zero (MatchgateCore.opsHouse4Count ops))
  rw [← sumFin_mul_left]
  have hlhs : sumFin (n + c.ancillas) (fun k =>
        ((16 ^ MatchgateCore.opsHouse4Count ops : Nat) : Int) *
          (MatchgateCore.covMat (runQuantum c x) a k * MatchgateCore.covMat (runQuantum c x) b k)) =
      (((2 ^ MatchgateCore.opsHCount ops : Nat) : Int) ^ 2) *
        sumFin (n + c.ancillas) (fun k =>
          MatchgateCore.runCovMat ops (MatchgateCore.initCovMat (n + c.ancillas) s) a k *
          MatchgateCore.runCovMat ops (MatchgateCore.initCovMat (n + c.ancillas) s) b k) := by
    rw [← sumFin_mul_left]
    apply sumFin_congr; intro k
    have hsq : ∀ z : Int, z ^ 2 = z * z := fun z => by
      rw [show (2 : Nat) = 1 + 1 from rfl, Int.pow_succ, Int.pow_one]
    rw [h16, hsq]
    calc ((4 ^ MatchgateCore.opsHouse4Count ops : Nat) : Int) *
          ((4 ^ MatchgateCore.opsHouse4Count ops : Nat) : Int) *
          (MatchgateCore.covMat (runQuantum c x) a k * MatchgateCore.covMat (runQuantum c x) b k)
        = (((4 ^ MatchgateCore.opsHouse4Count ops : Nat) : Int) * MatchgateCore.covMat (runQuantum c x) a k) *
          (((4 ^ MatchgateCore.opsHouse4Count ops : Nat) : Int) * MatchgateCore.covMat (runQuantum c x) b k) := by ac_rfl
      _ = (((2 ^ MatchgateCore.opsHCount ops : Nat) : Int) *
            MatchgateCore.runCovMat ops (MatchgateCore.initCovMat (n + c.ancillas) s) a k) *
          (((2 ^ MatchgateCore.opsHCount ops : Nat) : Int) *
            MatchgateCore.runCovMat ops (MatchgateCore.initCovMat (n + c.ancillas) s) b k) := by
          rw [hcov a k, hcov b k]
      _ = (((2 ^ MatchgateCore.opsHCount ops : Nat) : Int) * ((2 ^ MatchgateCore.opsHCount ops : Nat) : Int)) *
          (MatchgateCore.runCovMat ops (MatchgateCore.initCovMat (n + c.ancillas) s) a k *
           MatchgateCore.runCovMat ops (MatchgateCore.initCovMat (n + c.ancillas) s) b k) := by ac_rfl
  rw [hlhs, horth, htw]
  by_cases hab : a = b
  · simp only [hab, ↓reduceIte, Int.mul_one]
    exact Int.mul_comm _ _
  · simp [hab]

theorem semMatchgateFamily_of_isMatchgateFamily {f : QuantumFamily}
    (h : MatchgateUniform.IsMatchgateFamily f) :
    SemMatchgateFamily f :=
  fun n => semMatchgateCircuit_of_isMatchgateCircuit (h n)

/-! ## 3. Pillar 4 — Semantic SymSubspace (`IsBiSymState`, `SemSymSubspaceCircuit`) -/

/-- Intrinsic `S_w × S_{m-w}` bi-symmetry of a quantum state relative to reference
    computational basis state `s`: basis states in the same orbit carry identical
    amplitudes. -/
def IsBiSymState {m : Nat} (s : Bits m) (st : QState m) : Prop :=
  ∀ bs₁ bs₂ : Bits m,
    SymSubspaceCore.hwOn s bs₁ = SymSubspaceCore.hwOn s bs₂ →
    SymSubspaceCore.hwOff s bs₁ = SymSubspaceCore.hwOff s bs₂ →
    st.amp bs₁ = st.amp bs₂

theorem isBiSymState_of_equiv {m : Nat} {s : Bits m} {st₁ st₂ : QState m}
    (h : QStateEquiv st₁ st₂) :
    IsBiSymState s st₁ ↔ IsBiSymState s st₂ := by
  constructor <;> intro hbi bs₁ bs₂ hon hoff
  · exact (h.amp_eq_iff bs₁ bs₂).mp (hbi bs₁ bs₂ hon hoff)
  · exact (h.amp_eq_iff bs₁ bs₂).mpr (hbi bs₁ bs₂ hon hoff)

/-- Intrinsic semantic SymSubspace predicate on a circuit:
    every computational basis state `s` evolves into an `S_w × S_{m-w}`-bi-symmetric state. -/
def SemSymSubspaceCircuit {n : Nat} (c : QuantumCircuit n) : Prop :=
  ∀ s : Bits (n + c.ancillas), IsBiSymState s (evalQGates c.gates (basisState s))

/-- Family-level semantic SymSubspace predicate. -/
def SemSymSubspaceFamily (f : QuantumFamily) : Prop :=
  ∀ n, SemSymSubspaceCircuit (f n)

theorem semSymSubspaceCircuit_of_equiv {n : Nat} {c₁ c₂ : QuantumCircuit n}
    (h : CircuitSemEquiv c₁ c₂) :
    SemSymSubspaceCircuit c₁ ↔ SemSymSubspaceCircuit c₂ :=
  h.elim (P := fun d₁ d₂ => SemSymSubspaceCircuit d₁ ↔ SemSymSubspaceCircuit d₂) fun _ _ _ _ heval => by
    constructor <;> intro hsym s
    · exact (isBiSymState_of_equiv (heval s)).mp (hsym s)
    · exact (isBiSymState_of_equiv (heval s)).mpr (hsym s)

theorem semSymSubspaceFamily_of_equiv {f₁ f₂ : QuantumFamily} (h : FamilySemEquiv f₁ f₂) :
    SemSymSubspaceFamily f₁ ↔ SemSymSubspaceFamily f₂ := by
  constructor <;> intro hsym n
  · exact (semSymSubspaceCircuit_of_equiv (h n)).mp (hsym n)
  · exact (semSymSubspaceCircuit_of_equiv (h n)).mpr (hsym n)

/-- **Soundness of Pillar 4 syntactic parser:** every canonical permutation-invariant
    circuit (`SymSubspaceCore.IsSymSubspaceCircuit`) satisfies `SemSymSubspaceCircuit`. -/
theorem semSymSubspaceCircuit_of_isSymSubspaceCircuit {n : Nat} {c : QuantumCircuit n}
    (h : SymSubspaceCore.IsSymSubspaceCircuit c) :
    SemSymSubspaceCircuit c := by
  obtain ⟨ops, hgates, _⟩ := h
  intro s bs₁ bs₂ hon hoff
  rw [hgates]
  have h1 := SymSubspaceCore.runSymOps_eq_evalVec s ops bs₁
  have h2 := SymSubspaceCore.runSymOps_eq_evalVec s ops bs₂
  rw [h1, h2, hon, hoff]

theorem semSymSubspaceFamily_of_isSymSubspaceFamily {f : QuantumFamily}
    (h : SymSubspaceUniform.IsSymSubspaceFamily f) :
    SemSymSubspaceFamily f :=
  fun n => semSymSubspaceCircuit_of_isSymSubspaceCircuit (h n)

/-! ## 4. Pillar 6 — Semantic Excitation (`IsBoundedExcitationState`, `SemExcitationCircuit`) -/

/-- Intrinsic bounded-excitation (`≤ 2`) support confinement relative to initial state `s₀`:
    every basis state at Hamming distance `> 2` from `s₀` has amplitude `0`. -/
def IsBoundedExcitationState {m : Nat} (s₀ : Bits m) (st : QState m) : Prop :=
  ∀ bs : Bits m, 2 < ExcitationCore.hammingDist s₀ bs → st.amp bs = 0

theorem isBoundedExcitationState_of_equiv {m : Nat} {s₀ : Bits m} {st₁ st₂ : QState m}
    (h : QStateEquiv st₁ st₂) :
    IsBoundedExcitationState s₀ st₁ ↔ IsBoundedExcitationState s₀ st₂ := by
  constructor <;> intro hexc bs hdist
  · exact (h.amp_eq_zero_iff bs).mp (hexc bs hdist)
  · exact (h.amp_eq_zero_iff bs).mpr (hexc bs hdist)

/-- Intrinsic semantic Excitation predicate on a circuit:
    every computational input `x : Bits n` evolves within the Hamming-distance-`≤ 2`
    subspace `W₂(x.padZeros c.ancillas)`. -/
def SemExcitationCircuit {n : Nat} (c : QuantumCircuit n) : Prop :=
  ∀ x : Bits n, IsBoundedExcitationState (x.padZeros c.ancillas) (runQuantum c x)

/-- Family-level semantic Excitation predicate. -/
def SemExcitationFamily (f : QuantumFamily) : Prop :=
  ∀ n, SemExcitationCircuit (f n)

theorem semExcitationCircuit_of_equiv {n : Nat} {c₁ c₂ : QuantumCircuit n}
    (h : CircuitSemEquiv c₁ c₂) :
    SemExcitationCircuit c₁ ↔ SemExcitationCircuit c₂ :=
  h.elim (P := fun d₁ d₂ => SemExcitationCircuit d₁ ↔ SemExcitationCircuit d₂) fun a _ _ _ heval => by
    constructor <;> intro hexc x
    · exact (isBoundedExcitationState_of_equiv (heval (x.padZeros a))).mp (hexc x)
    · exact (isBoundedExcitationState_of_equiv (heval (x.padZeros a))).mpr (hexc x)

theorem semExcitationFamily_of_equiv {f₁ f₂ : QuantumFamily} (h : FamilySemEquiv f₁ f₂) :
    SemExcitationFamily f₁ ↔ SemExcitationFamily f₂ := by
  constructor <;> intro hexc n
  · exact (semExcitationCircuit_of_equiv (h n)).mp (hexc n)
  · exact (semExcitationCircuit_of_equiv (h n)).mpr (hexc n)

private theorem evalExcOps_inv {n anc : Nat} (x : Bits n)
    (ops : List (ExcitationCore.ExcOp (n + anc)))
    (tr : ExcitationCore.ExcTrack (n + anc))
    (est : ExcitationCore.ExcState (n + anc))
    (qst : QState (n + anc))
    (hinv : ExcitationCore.ExcInv (x.padZeros anc) tr est qst)
    (hvalid : (ExcitationCore.excTrackRun anc tr ops).isSome = true) :
    ∃ tr', ExcitationCore.ExcInv (x.padZeros anc) tr'
      (ExcitationCore.evalExcOps (x.padZeros anc) ops est)
      (evalQGates (ExcitationCore.opsGates ops) qst) := by
  induction ops generalizing tr est qst with
  | nil => exact ⟨tr, hinv⟩
  | cons op rest ih =>
    simp only [ExcitationCore.excTrackRun] at hvalid
    cases hstep : ExcitationCore.excTrackStep anc tr op with
    | none => simp [hstep] at hvalid
    | some tr1 =>
      rw [hstep] at hvalid
      have hinv1 := ExcitationCore.applyExcOp_step x hstep hinv
      simp only [ExcitationCore.evalExcOps, List.foldl_cons, ExcitationCore.opsGates]
      rw [show evalQGates (op.gates ++ ExcitationCore.opsGates rest) qst =
          evalQGates (ExcitationCore.opsGates rest) (evalQGates op.gates qst) from by
        unfold evalQGates; exact List.foldl_append]
      exact ih tr1 _ _ hinv1 hvalid

/-- **Soundness of Pillar 6 syntactic parser:** every canonical bounded-excitation
    circuit (`ExcitationCore.IsExcitationCircuit`) satisfies `SemExcitationCircuit`. -/
theorem semExcitationCircuit_of_isExcitationCircuit {n : Nat} {c : QuantumCircuit n}
    (h : ExcitationCore.IsExcitationCircuit c) :
    SemExcitationCircuit c := by
  obtain ⟨ops, hgates, hvalid⟩ := h
  intro x
  obtain ⟨_, hinv⟩ := evalExcOps_inv x ops .empty (ExcitationCore.excInit (n + c.ancillas))
    (basisState (x.padZeros c.ancillas)) (ExcitationCore.excInv_init _) hvalid
  have hrc : runQuantum c x = evalQGates (ExcitationCore.opsGates ops) (basisState (x.padZeros c.ancillas)) := by
    unfold runQuantum; rw [hgates]
  rw [hrc]
  exact hinv.2.2.2.2.2.1

theorem semExcitationFamily_of_isExcitationFamily {f : QuantumFamily}
    (h : ExcitationUniform.IsExcitationFamily f) :
    SemExcitationFamily f :=
  fun n => semExcitationCircuit_of_isExcitationCircuit (h n)


/-! ## 5. Strict Semantic-over-Syntactic Generalization (Pillars 3, 4, and 6) -/

/-- Witness circuit semantically equivalent to the identity circuit on `n + 1` qubits,
    obtained by inserting a cancelling `H; H` pair on ancilla 0. -/
abbrev mgStrictWitness (n : Nat) : QuantumCircuit n where
  ancillas := 1
  gates := [.h ⟨0, by omega⟩, .h ⟨0, by omega⟩]
  output := ⟨0, by omega⟩

private abbrev idCircuit1 (n : Nat) : QuantumCircuit n where
  ancillas := 1
  gates := []
  output := ⟨0, by omega⟩

theorem mgStrictWitness_equiv_id (n : Nat) :
    CircuitSemEquiv (mgStrictWitness n) (idCircuit1 n) :=
  ⟨rfl, rfl, fun s => evalQGates_hh_equiv (⟨0, by show 0 < n + 1; omega⟩ : Fin (n + 1)) (basisState s)⟩

/-- **Strict generalization (Pillar 3):** `mgStrictWitness` satisfies `SemMatchgateFamily`
    yet fails the syntactic parser `MatchgateUniform.IsMatchgateFamily`. -/
theorem semMatchgate_strictly_stronger_than_syntactic :
    SemMatchgateFamily mgStrictWitness ∧ ¬ MatchgateUniform.IsMatchgateFamily mgStrictWitness := by
  constructor
  · intro n
    have hid : MatchgateCore.IsMatchgateCircuit (idCircuit1 n) :=
      ⟨[], rfl, fun h => by simp [MatchgateCore.opsHouse4Count] at h⟩
    exact (semMatchgateCircuit_of_equiv (mgStrictWitness_equiv_id n)).mpr
      (semMatchgateCircuit_of_isMatchgateCircuit hid)
  · intro hsyn
    obtain ⟨ops, hgates, _⟩ := hsyn 0
    have hparse := MatchgateCore.parseMatchgate_opsGates ops
    rw [← hgates] at hparse
    have hemp : MatchgateCore.parseMatchgate (mgStrictWitness 0).gates = [] := rfl
    rw [hemp] at hparse
    subst hparse
    dsimp [mgStrictWitness, MatchgateCore.opsGates] at hgates
    cases hgates

/-- Witness circuit semantically equivalent to the identity circuit on `n + 3` qubits,
    obtained by inserting a cancelling `H; H` pair on ancilla 0. -/
abbrev symStrictWitness (n : Nat) : QuantumCircuit n where
  ancillas := 3
  gates := [.h ⟨0, by omega⟩, .h ⟨0, by omega⟩]
  output := ⟨0, by omega⟩

private abbrev idCircuit3 (n : Nat) : QuantumCircuit n where
  ancillas := 3
  gates := []
  output := ⟨0, by omega⟩

theorem symStrictWitness_equiv_id (n : Nat) :
    CircuitSemEquiv (symStrictWitness n) (idCircuit3 n) :=
  ⟨rfl, rfl, fun s => evalQGates_hh_equiv (⟨0, by show 0 < n + 3; omega⟩ : Fin (n + 3)) (basisState s)⟩

/-- **Strict generalization (Pillar 4):** `symStrictWitness` satisfies `SemSymSubspaceFamily`
    yet fails the syntactic parser `SymSubspaceUniform.IsSymSubspaceFamily`. -/
theorem semSymSubspace_strictly_stronger_than_syntactic :
    SemSymSubspaceFamily symStrictWitness ∧ ¬ SymSubspaceUniform.IsSymSubspaceFamily symStrictWitness := by
  constructor
  · intro n
    have hid : SymSubspaceCore.IsSymSubspaceCircuit (idCircuit3 n) :=
      ⟨[], rfl, fun _ h => by cases h⟩
    exact (semSymSubspaceCircuit_of_equiv (symStrictWitness_equiv_id n)).mpr
      (semSymSubspaceCircuit_of_isSymSubspaceCircuit hid)
  · intro hsyn
    obtain ⟨ops, hgates, _⟩ := hsyn 0
    cases ops with
    | nil =>
      dsimp [symStrictWitness, SymSubspaceCore.opsGates] at hgates
      cases hgates
    | cons op rest =>
      have hlen : 3 ≤ (SymSubspaceCore.opsGates (m := 3) (op :: rest)).length := by
        change 3 ≤ (op.gates ++ SymSubspaceCore.opsGates rest).length
        rw [List.length_append]
        have hop : 3 ≤ op.gates.length := by
          cases op <;> decide
        omega
      have h2 : (symStrictWitness 0).gates.length = 2 := rfl
      rw [hgates] at h2
      omega

/-- Witness circuit semantically equivalent to the identity circuit on `n + 1` qubits,
    obtained by inserting a cancelling `X; X` pair on ancilla 0. -/
abbrev excStrictWitness (n : Nat) : QuantumCircuit n where
  ancillas := 1
  gates := [.x ⟨0, by omega⟩, .x ⟨0, by omega⟩]
  output := ⟨0, by omega⟩

theorem excStrictWitness_equiv_id (n : Nat) :
    CircuitSemEquiv (excStrictWitness n) (idCircuit1 n) :=
  ⟨rfl, rfl, fun s => by
    let w0 : Fin (n + 1) := ⟨0, by omega⟩
    change QStateEquiv (evalQGates [.x w0, .x w0] (basisState s)) (basisState s)
    rw [evalQGates_xx]
    exact QStateEquiv.refl _⟩

/-- **Strict generalization (Pillar 6):** `excStrictWitness` satisfies `SemExcitationFamily`
    yet fails the syntactic parser `ExcitationUniform.IsExcitationFamily`. -/
theorem semExcitation_strictly_stronger_than_syntactic :
    SemExcitationFamily excStrictWitness ∧ ¬ ExcitationUniform.IsExcitationFamily excStrictWitness := by
  constructor
  · intro n
    have hid : ExcitationCore.IsExcitationCircuit (idCircuit1 n) :=
      ⟨[], rfl, rfl⟩
    exact (semExcitationCircuit_of_equiv (excStrictWitness_equiv_id n)).mpr
      (semExcitationCircuit_of_isExcitationCircuit hid)
  · intro hsyn
    obtain ⟨ops, hgates, _⟩ := hsyn 0
    cases ops with
    | nil =>
      dsimp [excStrictWitness, ExcitationCore.opsGates] at hgates
      cases hgates
    | cons op rest =>
      cases op <;>
        (dsimp [excStrictWitness, ExcitationCore.opsGates, ExcitationCore.ExcOp.gates] at hgates;
         cases hgates)

/-! ## 6. Full 3×3 Intrinsic Structural Pairwise Separations (Pillars 3, 4, and 6) -/

/-- Zero bitvector of length `m`. -/
def zeroBits : (m : Nat) → Bits m
  | 0 => .nil
  | m + 1 => .cons false (zeroBits m)

private theorem zeroBits_get {m : Nat} (i : Fin m) : (zeroBits m).get i = false := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    cases i with
    | mk idx h =>
      cases idx with
      | zero => rfl
      | succ k => exact ih ⟨k, Nat.lt_of_succ_lt_succ h⟩

private theorem padZeros_zeroBits (n a : Nat) :
    (zeroBits n).padZeros a = zeroBits (n + a) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    change Bits.cons false ((zeroBits n).padZeros a) = Bits.cons false (zeroBits (n + a))
    rw [ih]

private theorem hwOn_zeroBits {m : Nat} (bs : Bits m) :
    SymSubspaceCore.hwOn (zeroBits m) bs = 0 := by
  induction m with
  | zero => cases bs; rfl
  | succ m ih =>
    cases bs with
    | cons b rest => simp [zeroBits, SymSubspaceCore.hwOn, ih rest]

private theorem hwOff_zeroBits {m : Nat} (bs : Bits m) :
    SymSubspaceCore.hwOff (zeroBits m) bs = SymSubspaceCore.hammingWeight bs := by
  induction m with
  | zero => cases bs; rfl
  | succ m ih =>
    cases bs with
    | cons b rest =>
      cases b <;> simp [zeroBits, SymSubspaceCore.hwOff, SymSubspaceCore.hammingWeight, ih rest]

private theorem hammingWeight_zeroBits (m : Nat) :
    SymSubspaceCore.hammingWeight (zeroBits m) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [zeroBits, SymSubspaceCore.hammingWeight, ih]

private theorem hammingWeight_pos_of_get_true {m : Nat} (bs : Bits m) (i : Fin m)
    (h : bs.get i = true) : 1 ≤ SymSubspaceCore.hammingWeight bs := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    cases bs with
    | cons b rest =>
      cases i with
      | mk idx hi =>
        cases idx with
        | zero =>
          change b = true at h
          subst h; simp [SymSubspaceCore.hammingWeight]
        | succ k =>
          have hrest := ih rest ⟨k, Nat.lt_of_succ_lt_succ hi⟩ h
          cases b <;> simp [SymSubspaceCore.hammingWeight] <;> omega

private theorem hammingWeight_flip {m : Nat} (bs : Bits m) (i : Fin m) :
    SymSubspaceCore.hammingWeight (bs.flip i) =
      if bs.get i then SymSubspaceCore.hammingWeight bs - 1
      else SymSubspaceCore.hammingWeight bs + 1 := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    cases bs with
    | cons b rest =>
      cases i with
      | mk idx h =>
        cases idx with
        | zero =>
          cases b
          · change SymSubspaceCore.hammingWeight (.cons true rest) =
              SymSubspaceCore.hammingWeight (.cons false rest) + 1
            simp [SymSubspaceCore.hammingWeight]; omega
          · change SymSubspaceCore.hammingWeight (.cons false rest) =
              SymSubspaceCore.hammingWeight (.cons true rest) - 1
            simp [SymSubspaceCore.hammingWeight]
        | succ k =>
          let ki : Fin m := ⟨k, Nat.lt_of_succ_lt_succ h⟩
          have hih := ih rest ki
          change SymSubspaceCore.hammingWeight (.cons b (rest.flip ki)) =
            if rest.get ki then SymSubspaceCore.hammingWeight (.cons b rest) - 1
            else SymSubspaceCore.hammingWeight (.cons b rest) + 1
          cases hb : rest.get ki with
          | false =>
            simp only [hb, Bool.false_eq_true, ↓reduceIte] at hih ⊢
            cases b <;> simp [SymSubspaceCore.hammingWeight, hih] <;> omega
          | true =>
            simp only [hb, ↓reduceIte] at hih ⊢
            have hpos := hammingWeight_pos_of_get_true rest ki hb
            cases b <;> simp [SymSubspaceCore.hammingWeight, hih] <;> omega

/-! ### 6A. Pillar 3 Witness Escaping Pillars 4 and 6 Intrinsically -/

/-- Canonical Matchgate witness family: `X_0 · X_1 · X_2` on `n + 4` qubits. -/
abbrev semMatchgateSepFamily (n : Nat) : QuantumCircuit n where
  ancillas := 4
  gates := [.x ⟨0, by omega⟩, .x ⟨1, by omega⟩, .x ⟨2, by omega⟩]
  output := ⟨0, by omega⟩

theorem semMatchgateSepFamily_in_matchgate :
    MatchgateUniform.IsMatchgateFamily semMatchgateSepFamily := by
  intro n
  exact ⟨[.mgX ⟨0, by show 0 < n + 4; omega⟩,
          .mgX ⟨1, by show 1 < n + 4; omega⟩,
          .mgX ⟨2, by show 2 < n + 4; omega⟩], rfl,
    fun h => by simp [MatchgateCore.opsHouse4Count, MatchgateCore.opIsHouse4] at h⟩

theorem semMatchgateSepFamily_in_semMatchgate :
    SemMatchgateFamily semMatchgateSepFamily :=
  semMatchgateFamily_of_isMatchgateFamily semMatchgateSepFamily_in_matchgate

/-- For every `n`, `semMatchgateSepFamily n` intrinsically escapes `SemSymSubspaceCircuit`. -/
theorem semMatchgateSepFamily_not_semSymSubspace (n : Nat) :
    ¬ SemSymSubspaceCircuit (semMatchgateSepFamily n) := by
  intro hsym
  let m := n + 4
  let s := zeroBits m
  let w0 : Fin m := ⟨0, by omega⟩
  let w1 : Fin m := ⟨1, by omega⟩
  let w2 : Fin m := ⟨2, by omega⟩
  let w3 : Fin m := ⟨3, by omega⟩
  let bs1 : Bits m := ((s.flip w0).flip w1).flip w2
  let bs2 : Bits m := ((s.flip w1).flip w2).flip w3
  have hw1 : SymSubspaceCore.hammingWeight bs1 = 3 := by
    dsimp only [bs1, s]
    rw [hammingWeight_flip, Bits.get_flip_ne _ (by intro e; have := congrArg Fin.val e; simp [w1, w2] at this),
        Bits.get_flip_ne _ (by intro e; have := congrArg Fin.val e; simp [w0, w2] at this),
        zeroBits_get]
    rw [hammingWeight_flip, Bits.get_flip_ne _ (by intro e; have := congrArg Fin.val e; simp [w0, w1] at this),
        zeroBits_get]
    rw [hammingWeight_flip, zeroBits_get, hammingWeight_zeroBits]
    rfl
  have hw2 : SymSubspaceCore.hammingWeight bs2 = 3 := by
    dsimp only [bs2, s]
    rw [hammingWeight_flip, Bits.get_flip_ne _ (by intro e; have := congrArg Fin.val e; simp [w2, w3] at this),
        Bits.get_flip_ne _ (by intro e; have := congrArg Fin.val e; simp [w1, w3] at this),
        zeroBits_get]
    rw [hammingWeight_flip, Bits.get_flip_ne _ (by intro e; have := congrArg Fin.val e; simp [w1, w2] at this),
        zeroBits_get]
    rw [hammingWeight_flip, zeroBits_get, hammingWeight_zeroBits]
    rfl
  have heq := hsym s bs1 bs2
    (by rw [hwOn_zeroBits, hwOn_zeroBits])
    (by rw [hwOff_zeroBits, hwOff_zeroBits, hw1, hw2])
  have hst : evalQGates (semMatchgateSepFamily n).gates (basisState s) = basisState bs1 := by
    simp only [semMatchgateSepFamily, evalQGates, List.foldl_cons, List.foldl_nil,
      applyQGate_x_basisState]; rfl
  rw [hst] at heq
  have hne : bs2 ≠ bs1 := by
    intro h
    have hg := congrArg (fun b => b.get w0) h
    have hg2 : bs2.get w0 = false := by
      dsimp only [bs2, s]
      rw [Bits.get_flip_ne _ (by intro e; have := congrArg Fin.val e; simp [w3, w0] at this),
          Bits.get_flip_ne _ (by intro e; have := congrArg Fin.val e; simp [w2, w0] at this),
          Bits.get_flip_ne _ (by intro e; have := congrArg Fin.val e; simp [w1, w0] at this),
          zeroBits_get]
    have hg1 : bs1.get w0 = true := by
      dsimp only [bs1, s]
      rw [Bits.get_flip_ne _ (by intro e; have := congrArg Fin.val e; simp [w2, w0] at this),
          Bits.get_flip_ne _ (by intro e; have := congrArg Fin.val e; simp [w1, w0] at this),
          Bits.get_flip_same, zeroBits_get]
      rfl
    rw [hg2, hg1] at hg
    exact Bool.noConfusion hg
  simp only [basisState, ↓reduceIte, hne] at heq
  omega

/-- For every `n`, `semMatchgateSepFamily n` intrinsically escapes `SemExcitationCircuit`. -/
theorem semMatchgateSepFamily_not_semExcitation (n : Nat) :
    ¬ SemExcitationCircuit (semMatchgateSepFamily n) := by
  intro hexc
  let m := n + 4
  let s : Bits m := (zeroBits n).padZeros 4
  let w0 : Fin m := ⟨0, by omega⟩
  let w1 : Fin m := ⟨1, by omega⟩
  let w2 : Fin m := ⟨2, by omega⟩
  let bs : Bits m := ((s.flip w0).flip w1).flip w2
  have hdist : ExcitationCore.hammingDist s bs = 3 := by
    dsimp only [bs]
    rw [ExcitationCore.hammingDist_flip_right,
        Bits.get_flip_ne _ (by intro e; have := congrArg Fin.val e; simp [w1, w2] at this),
        Bits.get_flip_ne _ (by intro e; have := congrArg Fin.val e; simp [w0, w2] at this)]
    simp only [↓reduceIte]
    rw [ExcitationCore.hammingDist_flip2_self s (by intro e; have := congrArg Fin.val e; simp [w0, w1] at this)]
  have hgt : 2 < ExcitationCore.hammingDist s bs := by omega
  have hz := hexc (zeroBits n) bs hgt
  have hst : runQuantum (semMatchgateSepFamily n) (zeroBits n) = basisState bs := by
    simp only [runQuantum, semMatchgateSepFamily, evalQGates, List.foldl_cons, List.foldl_nil,
      applyQGate_x_basisState]; rfl
  rw [hst] at hz
  simp only [basisState, ↓reduceIte] at hz
  omega

/-! ### 6B. Pillar 4 Witness Escaping Pillars 3 and 6 Intrinsically -/

/-- Canonical SymSubspace witness family: `H^{⊗ (n + 3)}` on `n + 3` qubits. -/
abbrev semSymSepFamily (n : Nat) : QuantumCircuit n where
  ancillas := 3
  gates := SymSubspaceCore.opsGates [.symAllH]
  output := ⟨0, by omega⟩

theorem semSymSepFamily_in_symSubspace :
    SymSubspaceUniform.IsSymSubspaceFamily semSymSepFamily := by
  intro n
  exact ⟨[.symAllH], rfl, fun op hop => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
    subst hop; simp [SymSubspaceCore.ValidSymOp]⟩

theorem semSymSepFamily_in_semSymSubspace :
    SemSymSubspaceFamily semSymSepFamily :=
  semSymSubspaceFamily_of_isSymSubspaceFamily semSymSepFamily_in_symSubspace

private theorem evalQGates_map_h_spec {m : Nat} (ws : List (Fin m)) (done : List (Fin m))
    (st : QState m)
    (hst : ∀ bs : Bits m, st.amp bs = if ∀ i : Fin m, i ∉ done → bs.get i = false then 1 else 0)
    (hdisj : ∀ w ∈ ws, w ∉ done) (hnd : ws.Nodup) :
    ∀ bs : Bits m,
      (evalQGates (ws.map QGate.h) st).amp bs =
        if ∀ i : Fin m, i ∉ (ws ++ done) → bs.get i = false then 1 else 0 := by
  induction ws generalizing done st with
  | nil => exact hst
  | cons w rest ih =>
    have hnd_cons := List.nodup_cons.mp hnd
    have hw_not_done : w ∉ done := hdisj w (List.mem_cons_self ..)
    have hst1 : ∀ bs : Bits m,
        (applyQGate (.h w) st).amp bs =
          if ∀ i : Fin m, i ∉ (w :: done) → bs.get i = false then 1 else 0 := by
      intro bs
      simp only [applyQGate, hst]
      have hset0 : (∀ i : Fin m, i ∉ done → (bs.set w false).get i = false) ↔
          (∀ i : Fin m, i ∉ (w :: done) → bs.get i = false) := by
        constructor
        · intro h i hi
          have hiw : i ≠ w := fun e => hi (e ▸ List.mem_cons_self ..)
          have hid : i ∉ done := fun hd => hi (List.mem_cons_of_mem w hd)
          have := h i hid
          rwa [Bits.get_set_ne _ hiw.symm] at this
        · intro h i hid
          by_cases hiw : i = w
          · subst hiw; exact Bits.get_set_same bs i false
          · rw [Bits.get_set_ne _ (Ne.symm hiw)]
            exact h i (fun hc => by
              cases List.mem_cons.mp hc with
              | inl e => exact hiw e
              | inr d => exact hid d)
      have hset1 : ¬ (∀ i : Fin m, i ∉ done → (bs.set w true).get i = false) := by
        intro h
        have := h w hw_not_done
        rw [Bits.get_set_same] at this
        exact Bool.noConfusion this
      cases bs.get w <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · rw [show (if ∀ i : Fin m, i ∉ done → (bs.set w true).get i = false then (1 : Int) else 0) = 0 from
              by split; exact absurd ‹_› hset1; rfl, Int.add_zero]
        split <;> split
        · rfl
        · exact absurd (hset0.mp ‹_›) ‹_›
        · exact absurd (hset0.mpr ‹_›) ‹_›
        · rfl
      · rw [show (if ∀ i : Fin m, i ∉ done → (bs.set w true).get i = false then (1 : Int) else 0) = 0 from
              by split; exact absurd ‹_› hset1; rfl, Int.sub_zero]
        split <;> split
        · rfl
        · exact absurd (hset0.mp ‹_›) ‹_›
        · exact absurd (hset0.mpr ‹_›) ‹_›
        · rfl
    have hrest := ih (w :: done) (applyQGate (.h w) st) hst1
      (fun u hu hmem => by
        cases List.mem_cons.mp hmem with
        | inl e => subst e; exact hnd_cons.1 hu
        | inr d => exact hdisj u (List.mem_cons_of_mem w hu) d)
      hnd_cons.2
    intro bs
    change (evalQGates (rest.map QGate.h) (applyQGate (.h w) st)).amp bs = _
    rw [hrest bs]
    have hiff : (∀ i : Fin m, i ∉ (rest ++ w :: done) → bs.get i = false) ↔
        (∀ i : Fin m, i ∉ ((w :: rest) ++ done) → bs.get i = false) := by
      constructor <;> intro h i hi <;> apply h i <;> intro hm <;> apply hi
      · simp only [List.mem_append, List.mem_cons] at hm ⊢
        rcases hm with hr | rfl | hd
        · exact Or.inl (Or.inr hr)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr hd
      · simp only [List.mem_append, List.mem_cons] at hm ⊢
        rcases hm with (rfl | hr) | hd
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl hr
        · exact Or.inr (Or.inr hd)
    split <;> split
    · rfl
    · exact absurd (hiff.mp ‹_›) ‹_›
    · exact absurd (hiff.mpr ‹_›) ‹_›
    · rfl

private theorem evalQGates_symAllH_zeroBits (m : Nat) (bs : Bits m) :
    (evalQGates (SymSubspaceCore.opsGates (m := m) [.symAllH]) (basisState (zeroBits m))).amp bs = 1 := by
  have hgates : SymSubspaceCore.opsGates (m := m) [.symAllH] = (List.finRange m).map QGate.h := by
    simp [SymSubspaceCore.opsGates, SymSubspaceCore.SymOp.gates]
  rw [hgates]
  have hinit : ∀ b : Bits m, (basisState (zeroBits m)).amp b =
      if ∀ i : Fin m, i ∉ ([] : List (Fin m)) → b.get i = false then 1 else 0 := by
    intro b
    simp only [basisState]
    have hiff : b = zeroBits m ↔ ∀ i : Fin m, i ∉ ([] : List (Fin m)) → b.get i = false := by
      constructor
      · intro h i _; subst h; exact zeroBits_get i
      · intro h; apply ExcitationCore.Bits.ext; intro i; rw [zeroBits_get]; exact h i (by simp)
    split <;> split
    · rfl
    · exact absurd (hiff.mp ‹_›) ‹_›
    · exact absurd (hiff.mpr ‹_›) ‹_›
    · rfl
  rw [evalQGates_map_h_spec (List.finRange m) [] (basisState (zeroBits m)) hinit
        (fun _ _ h => by cases h) (List.nodup_finRange m) bs]
  have hall : ∀ i : Fin m, i ∉ (List.finRange m ++ []) → bs.get i = false := by
    intro i hi
    exact absurd (List.mem_append_left [] (List.mem_finRange i)) hi
  split
  · rfl
  · exact absurd hall ‹_›

private theorem pos_int_sq_ne_zero (w : Nat) (hw : 0 < w) : ((w : Nat) : Int) ^ 2 ≠ 0 := by
  intro h
  have hsq : ((w : Nat) : Int) ^ 2 = ((w * w : Nat) : Int) := by
    rw [show (2 : Nat) = 1 + 1 from rfl, Int.pow_succ, Int.pow_one, Int.natCast_mul]
  rw [hsq] at h
  have hpos : 0 < w * w := Nat.mul_pos hw hw
  omega

/-- For every `n`, `semSymSepFamily n` intrinsically escapes `SemMatchgateCircuit`. -/
theorem semSymSepFamily_not_semMatchgate (n : Nat) :
    ¬ SemMatchgateCircuit (semSymSepFamily n) := by
  intro hmg
  let m := n + 3
  let st : QState m := runQuantum (semSymSepFamily n) (zeroBits n)
  let w0 : Fin m := ⟨0, by omega⟩
  have hamp : ∀ bs : Bits m, st.amp bs = 1 := by
    intro bs
    change (evalQGates (SymSubspaceCore.opsGates [.symAllH]) (basisState ((zeroBits n).padZeros 3))).amp bs = 1
    rw [padZeros_zeroBits]
    exact evalQGates_symAllH_zeroBits m bs
  have hrow0 : ∀ b : Fin m, MatchgateCore.covMat st w0 b = 0 := by
    intro b
    unfold MatchgateCore.covMat
    have hneg :
        MatchgateCore.sumOverInt m (fun bs =>
          MatchgateCore.applyA w0 st bs * MatchgateCore.applyB b st bs) =
        - MatchgateCore.sumOverInt m (fun bs =>
          MatchgateCore.applyA w0 st bs * MatchgateCore.applyB b st bs) := by
      conv => lhs; rw [← MatchgateCore.sumOverInt_flip b]
      have h1 : - MatchgateCore.sumOverInt m (fun bs =>
          MatchgateCore.applyA w0 st bs * MatchgateCore.applyB b st bs) =
        MatchgateCore.sumOverInt m (fun bs =>
          (-1 : Int) * (MatchgateCore.applyA w0 st bs * MatchgateCore.applyB b st bs)) := by
        rw [MatchgateCore.sumOverInt_mul_left]; omega
      rw [h1]
      apply MatchgateCore.sumOverInt_congr
      intro bs
      unfold MatchgateCore.applyA MatchgateCore.applyB
      rw [hamp, hamp, hamp, hamp, MatchgateCore.jwSign_flip_self, Bits.get_flip_same,
          MatchgateCore.jwSign_flip]
      have hnot : ¬ (b.val < w0.val) := Nat.not_lt_zero b.val
      simp only [hnot, ↓reduceIte, Int.mul_one]
      cases bs.get b <;> simp [Int.mul_neg, Int.neg_mul]
    omega
  have hdiag := hmg (zeroBits n) w0 w0
  have hzero : sumFin m (fun k => MatchgateCore.covMat st w0 k * MatchgateCore.covMat st w0 k) = 0 := by
    rw [sumFin_congr (g := fun _ => 0) (fun k => by rw [hrow0 k]; rfl), sumFin_zero]
  change sumFin m (fun k => MatchgateCore.covMat st w0 k * MatchgateCore.covMat st w0 k) =
    if w0 = w0 then ((MatchgateCore.totalWeight st : Nat) : Int) ^ 2 else 0 at hdiag
  rw [hzero] at hdiag
  simp only [↓reduceIte] at hdiag
  have htw : MatchgateCore.totalWeight st = 2 ^ st.hadamards := MatchgateCore.totalWeight_runQuantum _ _
  have hpos : 0 < MatchgateCore.totalWeight st := by rw [htw]; exact Nat.two_pow_pos _
  exact pos_int_sq_ne_zero _ hpos hdiag.symm

/-- Complement of a bitvector (flips every bit). -/
private def invertBits : {m : Nat} → Bits m → Bits m
  | 0, .nil => .nil
  | _ + 1, .cons b rest => .cons (!b) (invertBits rest)

private theorem hammingDist_invertBits {m : Nat} (s : Bits m) :
    ExcitationCore.hammingDist s (invertBits s) = m := by
  induction s with
  | nil => rfl
  | cons b rest ih =>
    cases b <;> simp [invertBits, ExcitationCore.hammingDist, ih] <;> omega

/-- For every `n`, `semSymSepFamily n` intrinsically escapes `SemExcitationCircuit`. -/
theorem semSymSepFamily_not_semExcitation (n : Nat) :
    ¬ SemExcitationCircuit (semSymSepFamily n) := by
  intro hexc
  let m := n + 3
  let s : Bits m := (zeroBits n).padZeros 3
  let bs : Bits m := invertBits s
  have hdist : 2 < ExcitationCore.hammingDist s bs := by
    rw [hammingDist_invertBits]; omega
  have hz := hexc (zeroBits n) bs hdist
  have hamp : (runQuantum (semSymSepFamily n) (zeroBits n)).amp bs = 1 := by
    change (evalQGates (SymSubspaceCore.opsGates [.symAllH]) (basisState ((zeroBits n).padZeros 3))).amp bs = 1
    rw [padZeros_zeroBits]
    exact evalQGates_symAllH_zeroBits m bs
  rw [hamp] at hz
  omega

/-! ### 6C. Pillar 6 Witness Escaping Pillars 3 and 4 Intrinsically -/

/-- Canonical Excitation witness family: a single Hadamard `H_0` on `n + 2` qubits. -/
abbrev semExcSepFamily (n : Nat) : QuantumCircuit n where
  ancillas := 2
  gates := ExcitationCore.opsGates [.h ⟨0, by omega⟩]
  output := ⟨0, by omega⟩

theorem semExcSepFamily_in_excitation :
    ExcitationUniform.IsExcitationFamily semExcSepFamily := by
  intro n
  exact ⟨[.h ⟨0, by show 0 < n + 2; omega⟩], rfl, rfl⟩

theorem semExcSepFamily_in_semExcitation :
    SemExcitationFamily semExcSepFamily :=
  semExcitationFamily_of_isExcitationFamily semExcSepFamily_in_excitation

private theorem applyH0_zeroBits {m : Nat} (hm : 0 < m) (bs : Bits m) :
    (evalQGates [.h ⟨0, hm⟩] (basisState (zeroBits m))).amp bs =
      if bs = zeroBits m ∨ bs = (zeroBits m).flip ⟨0, hm⟩ then 1 else 0 := by
  simp only [evalQGates, List.foldl_cons, List.foldl_nil, applyQGate, basisState]
  have hset0 : bs.set ⟨0, hm⟩ false = zeroBits m ↔ bs = zeroBits m ∨ bs = (zeroBits m).flip ⟨0, hm⟩ := by
    constructor
    · intro h
      cases hb : bs.get ⟨0, hm⟩
      · left
        rw [← h, ← hb, Bits.set_get]
      · right
        apply ExcitationCore.Bits.ext
        intro i
        by_cases hi : i = ⟨0, hm⟩
        · subst hi; rw [hb, Bits.get_flip_same, zeroBits_get]; rfl
        · rw [Bits.get_flip_ne _ (Ne.symm hi)]
          have := congrArg (fun x => x.get i) h
          rwa [Bits.get_set_ne _ (Ne.symm hi)] at this
    · intro h
      rcases h with rfl | rfl
      · rw [← zeroBits_get ⟨0, hm⟩, Bits.set_get]
      · unfold Bits.flip; rw [Bits.set_set_same, ← zeroBits_get ⟨0, hm⟩, Bits.set_get]
  have hset1 : bs.set ⟨0, hm⟩ true ≠ zeroBits m := by
    intro h
    have := congrArg (fun x => x.get ⟨0, hm⟩) h
    rw [Bits.get_set_same, zeroBits_get] at this
    exact Bool.noConfusion this
  cases bs.get ⟨0, hm⟩ <;> simp [hset0, hset1]

/-- For every `n`, `semExcSepFamily n` intrinsically escapes `SemSymSubspaceCircuit`. -/
theorem semExcSepFamily_not_semSymSubspace (n : Nat) :
    ¬ SemSymSubspaceCircuit (semExcSepFamily n) := by
  intro hsym
  let m := n + 2
  let s := zeroBits m
  let w0 : Fin m := ⟨0, by omega⟩
  let w1 : Fin m := ⟨1, by omega⟩
  let bs1 := s.flip w0
  let bs2 := s.flip w1
  have hw1 : SymSubspaceCore.hammingWeight bs1 = 1 := by
    dsimp only [bs1, s]; rw [hammingWeight_flip, zeroBits_get, hammingWeight_zeroBits]; rfl
  have hw2 : SymSubspaceCore.hammingWeight bs2 = 1 := by
    dsimp only [bs2, s]; rw [hammingWeight_flip, zeroBits_get, hammingWeight_zeroBits]; rfl
  have heq := hsym s bs1 bs2
    (by rw [hwOn_zeroBits, hwOn_zeroBits])
    (by rw [hwOff_zeroBits, hwOff_zeroBits, hw1, hw2])
  change (evalQGates [.h w0] (basisState s)).amp bs1 =
         (evalQGates [.h w0] (basisState s)).amp bs2 at heq
  rw [applyH0_zeroBits, applyH0_zeroBits] at heq
  have hne1 : bs2 ≠ s := ExcitationCore.Bits.flip_ne_self s w1
  have hne2 : bs2 ≠ bs1 := by
    intro h
    have := ExcitationCore.Bits.flip_inj_idx s h
    have hv := congrArg Fin.val this
    simp [w0, w1] at hv
  have hfalse : ¬ (bs2 = s ∨ bs2 = bs1) := fun h => h.elim hne1 hne2
  have htrue : bs1 = s ∨ bs1 = bs1 := Or.inr rfl
  have hl : (if bs1 = s ∨ bs1 = s.flip w0 then (1 : Int) else 0) = 1 := by
    split; rfl; exact absurd htrue ‹_›
  have hr : (if bs2 = s ∨ bs2 = s.flip w0 then (1 : Int) else 0) = 0 := by
    split; exact absurd ‹_› hfalse; rfl
  rw [hl, hr] at heq
  omega

/-- For every `n`, `semExcSepFamily n` intrinsically escapes `SemMatchgateCircuit`. -/
theorem semExcSepFamily_not_semMatchgate (n : Nat) :
    ¬ SemMatchgateCircuit (semExcSepFamily n) := by
  intro hmg
  let m := n + 2
  let st : QState m := runQuantum (semExcSepFamily n) (zeroBits n)
  let w0 : Fin m := ⟨0, by omega⟩
  have hamp : ∀ bs : Bits m, st.amp bs = if bs = zeroBits m ∨ bs = (zeroBits m).flip w0 then 1 else 0 := by
    intro bs
    change (evalQGates [.h w0] (basisState ((zeroBits n).padZeros 2))).amp bs = _
    rw [padZeros_zeroBits]
    exact applyH0_zeroBits (by omega) bs
  have hrow0 : ∀ b : Fin m, MatchgateCore.covMat st w0 b = 0 := by
    intro b
    unfold MatchgateCore.covMat
    by_cases hb0 : b = w0
    · subst hb0
      have hneg :
          MatchgateCore.sumOverInt m (fun bs =>
            MatchgateCore.applyA w0 st bs * MatchgateCore.applyB w0 st bs) =
          - MatchgateCore.sumOverInt m (fun bs =>
            MatchgateCore.applyA w0 st bs * MatchgateCore.applyB w0 st bs) := by
        conv => lhs; rw [← MatchgateCore.sumOverInt_flip w0]
        have h1 : - MatchgateCore.sumOverInt m (fun bs =>
            MatchgateCore.applyA w0 st bs * MatchgateCore.applyB w0 st bs) =
          MatchgateCore.sumOverInt m (fun bs =>
            (-1 : Int) * (MatchgateCore.applyA w0 st bs * MatchgateCore.applyB w0 st bs)) := by
          rw [MatchgateCore.sumOverInt_mul_left]; omega
        rw [h1]
        apply MatchgateCore.sumOverInt_congr
        intro bs
        unfold MatchgateCore.applyA MatchgateCore.applyB
        rw [Bits.flip_flip, MatchgateCore.jwSign_flip_self, Bits.get_flip_same]
        have hfl : st.amp bs = st.amp (bs.flip w0) := by
          rw [hamp bs, hamp (bs.flip w0)]
          have hiff : (bs = zeroBits m ∨ bs = (zeroBits m).flip w0) ↔
              (bs.flip w0 = zeroBits m ∨ bs.flip w0 = (zeroBits m).flip w0) := by
            constructor
            · rintro (rfl | rfl)
              · exact Or.inr rfl
              · exact Or.inl (Bits.flip_flip _ _)
            · rintro (h | h)
              · exact Or.inr (by rw [← h, Bits.flip_flip])
              · exact Or.inl (by rw [← Bits.flip_flip bs w0, h, Bits.flip_flip])
          by_cases h : bs = zeroBits m ∨ bs = (zeroBits m).flip w0
          · have h' := hiff.mp h; simp only [h, h', ↓reduceIte]
          · have h' : ¬ (bs.flip w0 = zeroBits m ∨ bs.flip w0 = (zeroBits m).flip w0) :=
              fun hc => h (hiff.mpr hc)
            simp only [h, h', ↓reduceIte]
        rw [← hfl]
        cases bs.get w0 <;> simp [Int.mul_neg, Int.neg_mul]
      omega
    · rw [MatchgateCore.sumOverInt_congr (g := fun _ => 0) (fun bs => by
        unfold MatchgateCore.applyA MatchgateCore.applyB
        rw [hamp (bs.flip w0), hamp (bs.flip b)]
        by_cases h1 : bs.flip w0 = zeroBits m ∨ bs.flip w0 = (zeroBits m).flip w0
        · have hb_false : bs.get b = false := by
            rcases h1 with h | h
            · have := congrArg (fun x => x.get b) h
              rw [Bits.get_flip_ne _ (Ne.symm hb0), zeroBits_get] at this; exact this
            · have := congrArg (fun x => x.get b) h
              rw [Bits.get_flip_ne _ (Ne.symm hb0), Bits.get_flip_ne _ (Ne.symm hb0), zeroBits_get] at this
              exact this
          have h2 : ¬ (bs.flip b = zeroBits m ∨ bs.flip b = (zeroBits m).flip w0) := by
            rintro (h | h)
            · have := congrArg (fun x => x.get b) h
              rw [Bits.get_flip_same, hb_false, zeroBits_get] at this; exact Bool.noConfusion this
            · have := congrArg (fun x => x.get b) h
              rw [Bits.get_flip_same, hb_false, Bits.get_flip_ne _ (Ne.symm hb0), zeroBits_get] at this
              exact Bool.noConfusion this
          simp only [h2, ↓reduceIte, Int.mul_zero]
        · simp only [h1, ↓reduceIte, Int.mul_zero, Int.zero_mul]), MatchgateCore.sumOverInt_zero]
  have hdiag := hmg (zeroBits n) w0 w0
  have hzero : sumFin m (fun k => MatchgateCore.covMat st w0 k * MatchgateCore.covMat st w0 k) = 0 := by
    rw [sumFin_congr (g := fun _ => 0) (fun k => by rw [hrow0 k]; rfl), sumFin_zero]
  change sumFin m (fun k => MatchgateCore.covMat st w0 k * MatchgateCore.covMat st w0 k) =
    if w0 = w0 then ((MatchgateCore.totalWeight st : Nat) : Int) ^ 2 else 0 at hdiag
  rw [hzero] at hdiag
  simp only [↓reduceIte] at hdiag
  have htw : MatchgateCore.totalWeight st = 2 ^ st.hadamards := MatchgateCore.totalWeight_runQuantum _ _
  have hpos : 0 < MatchgateCore.totalWeight st := by rw [htw]; exact Nat.two_pow_pos _
  exact pos_int_sq_ne_zero _ hpos hdiag.symm

/-- **Full 3×3 intrinsic pairwise separations among Pillars 3, 4, and 6:**
    every one of the three pillars contains a canonical family whose semantics
    intrinsically escapes both of the other two semantic predicates (so no semantically
    equivalent rewrite can cross into either other pillar). -/
theorem intrinsic_three_pillar_pairwise_separations :
    (SemMatchgateFamily semMatchgateSepFamily ∧
      (∀ f, FamilySemEquiv f semMatchgateSepFamily → ¬ SemSymSubspaceFamily f ∧ ¬ SemExcitationFamily f)) ∧
    (SemSymSubspaceFamily semSymSepFamily ∧
      (∀ f, FamilySemEquiv f semSymSepFamily → ¬ SemMatchgateFamily f ∧ ¬ SemExcitationFamily f)) ∧
    (SemExcitationFamily semExcSepFamily ∧
      (∀ f, FamilySemEquiv f semExcSepFamily → ¬ SemMatchgateFamily f ∧ ¬ SemSymSubspaceFamily f)) := by
  refine ⟨⟨semMatchgateSepFamily_in_semMatchgate, fun f hf => ⟨?_, ?_⟩⟩,
          ⟨semSymSepFamily_in_semSymSubspace, fun f hf => ⟨?_, ?_⟩⟩,
          ⟨semExcSepFamily_in_semExcitation, fun f hf => ⟨?_, ?_⟩⟩⟩
  · intro h; exact semMatchgateSepFamily_not_semSymSubspace 0 ((semSymSubspaceFamily_of_equiv hf).mp h 0)
  · intro h; exact semMatchgateSepFamily_not_semExcitation 0 ((semExcitationFamily_of_equiv hf).mp h 0)
  · intro h; exact semSymSepFamily_not_semMatchgate 0 ((semMatchgateFamily_of_equiv hf).mp h 0)
  · intro h; exact semSymSepFamily_not_semExcitation 0 ((semExcitationFamily_of_equiv hf).mp h 0)
  · intro h; exact semExcSepFamily_not_semMatchgate 0 ((semMatchgateFamily_of_equiv hf).mp h 0)
  · intro h; exact semExcSepFamily_not_semSymSubspace 0 ((semSymSubspaceFamily_of_equiv hf).mp h 0)

/-! ## 7. Intrinsic Triple Separation for `ParityLang` (`parityTreewidthSextupleWitness`) -/

private theorem applyQGate_h_comm_h {m : Nat} (a b : Fin m) (hab : a ≠ b) (st : QState m) :
    applyQGate (.h a) (applyQGate (.h b) st) = applyQGate (.h b) (applyQGate (.h a) st) := by
  simp only [applyQGate]
  congr 1
  funext bs
  have hset : ∀ v w : Bool, (bs.set a v).set b w = (bs.set b w).set a v := by
    intro v w
    apply ExcitationCore.Bits.ext; intro i
    by_cases hi : i = b
    · subst hi; rw [Bits.get_set_same, Bits.get_set_ne _ hab, Bits.get_set_same]
    · by_cases ha : i = a
      · subst ha; rw [Bits.get_set_ne _ hab.symm, Bits.get_set_same, Bits.get_set_same]
      · rw [Bits.get_set_ne _ (Ne.symm hi), Bits.get_set_ne _ (Ne.symm ha),
            Bits.get_set_ne _ (Ne.symm ha), Bits.get_set_ne _ (Ne.symm hi)]
  have hga : ∀ w, (bs.set b w).get a = bs.get a := fun w => Bits.get_set_ne bs hab.symm w
  have hgb : ∀ v, (bs.set a v).get b = bs.get b := fun v => Bits.get_set_ne bs hab v
  cases hba : bs.get a <;> cases hbb : bs.get b <;>
    simp only [hba, hbb, hga, hgb, hset, Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem applyQGate_h_comm_toffoli {m : Nat} (q c1 c2 t : Fin m)
    (h1 : c1 ≠ t) (h2 : c2 ≠ t) (hq1 : q ≠ c1) (hq2 : q ≠ c2) (hqt : q ≠ t) (st : QState m) :
    applyQGate (.h q) (applyQGate (.toffoli c1 c2 t h1 h2) st) =
    applyQGate (.toffoli c1 c2 t h1 h2) (applyQGate (.h q) st) := by
  simp only [applyQGate]
  congr 1
  funext bs
  have hgc1 : ∀ v, (bs.set q v).get c1 = bs.get c1 := fun v => Bits.get_set_ne bs hq1 v
  have hgc2 : ∀ v, (bs.set q v).get c2 = bs.get c2 := fun v => Bits.get_set_ne bs hq2 v
  have hgq : (bs.flip t).get q = bs.get q := Bits.get_flip_ne bs hqt.symm
  have hfs : ∀ v, (bs.flip t).set q v = (bs.set q v).flip t := by
    intro v
    apply ExcitationCore.Bits.ext; intro i
    by_cases hi : i = q
    · subst hi; rw [Bits.get_set_same, Bits.get_flip_ne _ hqt.symm, Bits.get_set_same]
    · by_cases hit : i = t
      · subst hit; rw [Bits.get_set_ne _ hqt, Bits.get_flip_same, Bits.get_flip_same,
          Bits.get_set_ne _ hqt]
      · rw [Bits.get_set_ne _ (Ne.symm hi), Bits.get_flip_ne _ (Ne.symm hit),
            Bits.get_flip_ne _ (Ne.symm hit), Bits.get_set_ne _ (Ne.symm hi)]
  cases hcc : (bs.get c1 && bs.get c2) with
  | false =>
    simp only [hgc1, hgc2, hcc, Bool.false_eq_true, ↓reduceIte]
  | true =>
    have hcc' : ∀ v, ((bs.set q v).get c1 && (bs.set q v).get c2) = true := fun v => by
      rw [hgc1, hgc2]; exact hcc
    simp only [hcc', hgq, hfs, ↓reduceIte]

private theorem evalQGates_h_comm_parityMid0 (q : Fin 6) (hq : 3 ≤ q.val) (st : QState 6) :
    evalQGates (.h q :: NonTrivialWitnesses.parityMid 0) st =
    evalQGates (NonTrivialWitnesses.parityMid 0 ++ [.h q]) st := by
  have hq0 : q ≠ ⟨0, by omega⟩ := fun e => by have := congrArg Fin.val e; simp at this; omega
  have hq1 : q ≠ ⟨1, by omega⟩ := fun e => by have := congrArg Fin.val e; simp at this; omega
  have hq2 : q ≠ ⟨2, by omega⟩ := fun e => by have := congrArg Fin.val e; simp at this; omega
  simp only [NonTrivialWitnesses.parityMid, CutwidthUniform.cutwidthWitnessBlock,
    List.cons_append, List.nil_append, evalQGates, List.foldl_cons, List.foldl_nil]
  rw [← applyQGate_h_comm_h q ⟨0, by omega⟩ hq0,
      ← applyQGate_h_comm_h q ⟨1, by omega⟩ hq1,
      ← applyQGate_h_comm_toffoli q ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ _ _ hq0 hq1 hq2,
      ← applyQGate_h_comm_h q ⟨0, by omega⟩ hq0,
      ← applyQGate_h_comm_h q ⟨1, by omega⟩ hq1,
      ← applyQGate_h_comm_toffoli q ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ _ _ hq0 hq1 hq2]

/-- The `n = 0` output state of `parityTreewidthSextupleWitness` is semantically
    equivalent to `evalQGates (parityMid 0) (basisState (zeroBits 6))`. -/
private theorem parityWitness0_equiv_mid :
    QStateEquiv
      (runQuantum (NonTrivialWitnesses.parityTreewidthSextupleWitness 0) .nil)
      (evalQGates (NonTrivialWitnesses.parityMid 0) (basisState (zeroBits 6))) := by
  have hrun : runQuantum (NonTrivialWitnesses.parityTreewidthSextupleWitness 0) .nil =
      evalQGates (TreewidthUniform.twPhaseGates 0 ++ NonTrivialWitnesses.parityMid 0 ++
        TreewidthUniform.twPhaseGates 0) (basisState (zeroBits 6)) := by
    unfold runQuantum NonTrivialWitnesses.parityTreewidthSextupleWitness
      NonTrivialWitnesses.parityGadget
    have hzero : (Bits.nil).padZeros 6 = zeroBits 6 := rfl
    rw [hzero]
    have hpg : NonTrivialWitnesses.parityGates 0 = [] := rfl
    rw [hpg, List.nil_append]
    have happ : ∀ (l1 l2 : List (QGate 6)) (st : QState 6),
        evalQGates (l1 ++ l2) st = evalQGates l2 (evalQGates l1 st) := fun l1 l2 st => by
      unfold evalQGates; exact List.foldl_append
    rw [happ, NonTrivialWitnesses.parity_sextuplePairs_eval 0 2]
  rw [hrun]
  have htw : TreewidthUniform.twPhaseGates 0 = [.h ⟨4, by omega⟩, .h ⟨5, by omega⟩] := rfl
  rw [htw]
  have hcomm5 := evalQGates_h_comm_parityMid0 ⟨5, by omega⟩ (by decide)
  have hcomm4 := evalQGates_h_comm_parityMid0 ⟨4, by omega⟩ (by decide)
  have happ : ∀ (l1 l2 : List (QGate 6)) (st : QState 6),
      evalQGates (l1 ++ l2) st = evalQGates l2 (evalQGates l1 st) := fun l1 l2 st => by
    unfold evalQGates; exact List.foldl_append
  have hstep1 :
      evalQGates ([.h ⟨4, by omega⟩, .h ⟨5, by omega⟩] ++ NonTrivialWitnesses.parityMid 0 ++
        [.h ⟨4, by omega⟩, .h ⟨5, by omega⟩]) (basisState (zeroBits 6)) =
      evalQGates [.h ⟨4, by omega⟩, .h ⟨4, by omega⟩, .h ⟨5, by omega⟩, .h ⟨5, by omega⟩]
        (evalQGates (NonTrivialWitnesses.parityMid 0) (basisState (zeroBits 6))) := by
    rw [happ, happ]
    have h1 : evalQGates (NonTrivialWitnesses.parityMid 0)
        (evalQGates [.h ⟨4, by omega⟩, .h ⟨5, by omega⟩] (basisState (zeroBits 6))) =
        evalQGates (NonTrivialWitnesses.parityMid 0 ++ [.h ⟨5, by omega⟩])
          (applyQGate (.h ⟨4, by omega⟩) (basisState (zeroBits 6))) := by
      rw [← hcomm5]; rfl
    rw [h1, happ]
    have h2 : evalQGates (NonTrivialWitnesses.parityMid 0)
        (applyQGate (.h ⟨4, by omega⟩) (basisState (zeroBits 6))) =
        evalQGates (NonTrivialWitnesses.parityMid 0 ++ [.h ⟨4, by omega⟩])
          (basisState (zeroBits 6)) := by
      rw [← hcomm4]; rfl
    rw [h2, happ]
    simp only [evalQGates, List.foldl_cons, List.foldl_nil]
    rw [applyQGate_h_comm_h ⟨4, by omega⟩ ⟨5, by omega⟩ (by decide)]
  rw [hstep1]
  have hpair : ∀ (st : QState 6),
      QStateEquiv (evalQGates [.h ⟨4, by omega⟩, .h ⟨4, by omega⟩, .h ⟨5, by omega⟩, .h ⟨5, by omega⟩] st) st := by
    intro st
    have hsplit : evalQGates [.h ⟨4, by omega⟩, .h ⟨4, by omega⟩, .h ⟨5, by omega⟩, .h ⟨5, by omega⟩] st =
        evalQGates [.h ⟨5, by omega⟩, .h ⟨5, by omega⟩]
          (evalQGates [.h ⟨4, by omega⟩, .h ⟨4, by omega⟩] st) := rfl
    rw [hsplit]
    exact (evalQGates_hh_equiv ⟨5, by omega⟩ _).trans (evalQGates_hh_equiv ⟨4, by omega⟩ st)
  exact hpair _

private def midState0 : QState 6 :=
  evalQGates (NonTrivialWitnesses.parityMid 0) (basisState (zeroBits 6))

/-- Closed-form table of `midState0` amplitudes for fast covariance verification. -/
private def midTable0 : QState 6 where
  amp := fun bs =>
    match bs with
    | .cons false (.cons false (.cons false (.cons false (.cons false (.cons false .nil))))) => 3
    | .cons true  (.cons false (.cons false (.cons false (.cons false (.cons false .nil))))) => 1
    | .cons false (.cons true  (.cons false (.cons false (.cons false (.cons false .nil))))) => 1
    | .cons true  (.cons true  (.cons false (.cons false (.cons false (.cons false .nil))))) => 1
    | .cons false (.cons false (.cons true  (.cons false (.cons false (.cons false .nil))))) => 1
    | .cons true  (.cons false (.cons true  (.cons false (.cons false (.cons false .nil))))) => -1
    | .cons false (.cons true  (.cons true  (.cons false (.cons false (.cons false .nil))))) => -1
    | .cons true  (.cons true  (.cons true  (.cons false (.cons false (.cons false .nil))))) => -1
    | _ => 0
  hadamards := 4

private theorem midState0_eq_table : midState0 = midTable0 := by
  have hh : midState0.hadamards = midTable0.hadamards := rfl
  have ha : midState0.amp = midTable0.amp := by
    funext bs
    rcases bs with _ | ⟨b0, bs⟩
    rcases bs with _ | ⟨b1, bs⟩
    rcases bs with _ | ⟨b2, bs⟩
    rcases bs with _ | ⟨b3, bs⟩
    rcases bs with _ | ⟨b4, bs⟩
    rcases bs with _ | ⟨b5, bs⟩
    cases bs
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl
  cases h1 : midState0 with | mk a1 h1' =>
  cases h2 : midTable0 with | mk a2 h2' =>
  rw [h1, h2] at ha hh
  simp only at ha hh
  subst ha; subst hh; rfl

/-- `parityTreewidthSextupleWitness` (deciding `ParityLang`) intrinsically escapes
    `SemExcitationFamily`. -/
theorem parityTreewidthSextupleWitness_not_semExcitation :
    ¬ SemExcitationFamily NonTrivialWitnesses.parityTreewidthSextupleWitness := by
  intro hexc
  have hmid : IsBoundedExcitationState (zeroBits 6) midState0 :=
    (isBoundedExcitationState_of_equiv parityWitness0_equiv_mid).mp (hexc 0 .nil)
  rw [midState0_eq_table] at hmid
  let bs : Bits 6 := .cons true (.cons true (.cons true (.cons false (.cons false (.cons false .nil)))))
  have hdist : 2 < ExcitationCore.hammingDist (zeroBits 6) bs := by decide
  have hz := hmid bs hdist
  have hne : midTable0.amp bs ≠ 0 := by decide
  exact hne hz

/-- `parityTreewidthSextupleWitness` (deciding `ParityLang`) intrinsically escapes
    `SemSymSubspaceFamily`. -/
theorem parityTreewidthSextupleWitness_not_semSymSubspace :
    ¬ SemSymSubspaceFamily NonTrivialWitnesses.parityTreewidthSextupleWitness := by
  intro hsym
  have hmid : IsBiSymState (zeroBits 6) midState0 :=
    (isBiSymState_of_equiv parityWitness0_equiv_mid).mp (hsym 0 (zeroBits 6))
  rw [midState0_eq_table] at hmid
  let bs1 : Bits 6 := .cons true (.cons false (.cons false (.cons false (.cons false (.cons false .nil)))))
  let bs2 : Bits 6 := .cons false (.cons false (.cons false (.cons true (.cons false (.cons false .nil)))))
  have heq := hmid bs1 bs2 (by decide) (by decide)
  have hne : midTable0.amp bs1 ≠ midTable0.amp bs2 := by decide
  exact hne heq

/-- `parityTreewidthSextupleWitness` (deciding `ParityLang`) intrinsically escapes
    `SemMatchgateFamily`. -/
theorem parityTreewidthSextupleWitness_not_semMatchgate :
    ¬ SemMatchgateFamily NonTrivialWitnesses.parityTreewidthSextupleWitness := by
  intro hmg
  have hmid : IsGaussianCov midState0 :=
    (isGaussianCov_of_equiv parityWitness0_equiv_mid).mp (hmg 0 .nil)
  rw [midState0_eq_table] at hmid
  have hdiag := hmid ⟨0, by omega⟩ ⟨0, by omega⟩
  simp only [↓reduceIte] at hdiag
  have hne :
      sumFin 6 (fun k => MatchgateCore.covMat midTable0 ⟨0, by omega⟩ k *
                         MatchgateCore.covMat midTable0 ⟨0, by omega⟩ k) ≠
      ((MatchgateCore.totalWeight midTable0 : Nat) : Int) ^ 2 := by
    decide
  exact hne hdiag

/-- **Intrinsic non-trivial-language triple escape:** no quantum circuit family
    semantically equivalent to `parityTreewidthSextupleWitness` (which decides the
    non-constant, full-sensitivity language `ParityLang`) can satisfy `SemMatchgateFamily`,
    `SemSymSubspaceFamily`, or `SemExcitationFamily`. -/
theorem parityTreewidthSextupleWitness_intrinsic_triple_escape :
    ∀ f : QuantumFamily,
      FamilySemEquiv f NonTrivialWitnesses.parityTreewidthSextupleWitness →
      DecidesQuantum f NonTrivialWitnesses.ParityLang ∧
      ¬ SemMatchgateFamily f ∧
      ¬ SemSymSubspaceFamily f ∧
      ¬ SemExcitationFamily f := by
  intro f hf
  refine ⟨(hf.decides_iff).mpr NonTrivialWitnesses.parityTreewidthSextupleWitness_decides,
          ?_, ?_, ?_⟩
  · intro h; exact parityTreewidthSextupleWitness_not_semMatchgate ((semMatchgateFamily_of_equiv hf).mp h)
  · intro h; exact parityTreewidthSextupleWitness_not_semSymSubspace ((semSymSubspaceFamily_of_equiv hf).mp h)
  · intro h; exact parityTreewidthSextupleWitness_not_semExcitation ((semExcitationFamily_of_equiv hf).mp h)


/-! ## 8. Sealed `SemanticPredicates → UniformP` Boundary

The semantic predicates `SemMatchgateFamily`, `SemSymSubspaceFamily` and
`SemExcitationFamily` are intrinsic properties of output states. They are
strictly weaker than the syntactic parsers (`semMatchgate_strictly_stronger_than_syntactic`,
`semSymSubspace_strictly_stronger_than_syntactic`,
`semExcitation_strictly_stronger_than_syntactic`): a family can satisfy a
semantic predicate while its own gate list is rejected by the corresponding
parser.

The Pillar 3, 4 and 6 `UniformP` inclusions (`matchgate_in_uniformP`,
`symSubspace_in_uniformP`, `excitation_in_uniformP`) compile a family by
parsing that family's own gate list, and they require the family itself to be
P-uniform. Semantic membership supplies neither a parse of the given gate list
nor a P-uniform emitter. Consequently this module does **not** claim
`UniformP` from `PUniformQuantum f` together with a semantic predicate on
`f`, and it does not claim `UniformP` from a non-constructive existential
semantic predicate.

The inclusion is scoped instead to families that come with a **P-uniform
semantically equivalent canonical representative**: an explicitly supplied
family `g` such that

* `g` is P-uniform (`PUniformQuantum g`) and of polynomial size,
* `FamilySemEquiv f g`, so `g` decides exactly the languages that `f` decides
  (`FamilySemEquiv.decides_iff`), and
* `g` is accepted by the syntactic parser of Pillar 3, 4 or 6.

Under those hypotheses the existing syntactic simulator of `g` places the
language decided by `f` in `UniformP`. The representative `g` carries both
P-uniformity and syntactic canonicity; the semantic predicate on `f` is not
used as a simulation criterion. -/

/-- **Sealed boundary (Pillar 3).** If a language `L` is decided by a family `f`,
    and `g` is a P-uniform polynomial-size family semantically equivalent to `f`
    that is accepted by the syntactic matchgate parser `IsMatchgateFamily`,
    then `L ∈ UniformP`.

    This does not assert `UniformP` from `SemMatchgateFamily f` alone, nor from
    `PUniformQuantum f` together with `SemMatchgateFamily f`: the given family
    may fail the syntactic parser even when it is semantically matchgate. The
    P-uniform canonical representative `g` is what the matchgate simulator
    compiles. -/
theorem semEquiv_matchgate_in_uniformP {L : Language} {f g : QuantumFamily}
    (hU : PUniformQuantum g)
    (hAnc : PolyBounded (fun n => (g n).ancillas))
    (hGates : PolyBounded (fun n => (g n).gates.length))
    (hEq : FamilySemEquiv f g)
    (hDec : DecidesQuantum f L)
    (hMG : MatchgateUniform.IsMatchgateFamily g) :
    UniformP L :=
  MatchgateUniform.matchgate_in_uniformP hU hAnc hGates
    ((FamilySemEquiv.decides_iff hEq).mp hDec) hMG

/-- **Sealed boundary (Pillar 4).** If a language `L` is decided by a family `f`,
    and `g` is a P-uniform polynomial-size family semantically equivalent to `f`
    that is accepted by the syntactic symmetric-subspace parser
    `IsSymSubspaceFamily`, then `L ∈ UniformP`.

    Semantic membership `SemSymSubspaceFamily f` is not itself a `UniformP`
    hypothesis. The P-uniform canonical representative `g` carries uniformity
    and syntactic canonicity. -/
theorem semEquiv_symSubspace_in_uniformP {L : Language} {f g : QuantumFamily}
    (hU : PUniformQuantum g)
    (hAnc : PolyBounded (fun n => (g n).ancillas))
    (hGates : PolyBounded (fun n => (g n).gates.length))
    (hEq : FamilySemEquiv f g)
    (hDec : DecidesQuantum f L)
    (hSym : SymSubspaceUniform.IsSymSubspaceFamily g) :
    UniformP L :=
  SymSubspaceUniform.symSubspace_in_uniformP hU hAnc hGates
    ((FamilySemEquiv.decides_iff hEq).mp hDec) hSym

/-- **Sealed boundary (Pillar 6).** If a language `L` is decided by a family `f`,
    and `g` is a P-uniform polynomial-size family semantically equivalent to `f`
    that is accepted by the syntactic bounded-excitation parser
    `IsExcitationFamily`, then `L ∈ UniformP`.

    Semantic membership `SemExcitationFamily f` is not itself a `UniformP`
    hypothesis. The P-uniform canonical representative `g` carries uniformity
    and syntactic canonicity. -/
theorem semEquiv_excitation_in_uniformP {L : Language} {f g : QuantumFamily}
    (hU : PUniformQuantum g)
    (hAnc : PolyBounded (fun n => (g n).ancillas))
    (hGates : PolyBounded (fun n => (g n).gates.length))
    (hEq : FamilySemEquiv f g)
    (hDec : DecidesQuantum f L)
    (hExc : ExcitationUniform.IsExcitationFamily g) :
    UniformP L :=
  ExcitationUniform.excitation_in_uniformP hU hAnc hGates
    ((FamilySemEquiv.decides_iff hEq).mp hDec) hExc

/-- **Sealed boundary (Pillars 3, 4 and 6 together).** If a language `L` is
    decided by a family `f`, and `g` is a P-uniform polynomial-size family
    semantically equivalent to `f` that is accepted by the syntactic parser of
    Pillar 3, Pillar 4 or Pillar 6, then `L ∈ UniformP`.

    The disjunction is about the supplied representative `g`, not about an
    existential semantic predicate on `f`. -/
theorem semEquiv_threePillar_in_uniformP {L : Language} {f g : QuantumFamily}
    (hU : PUniformQuantum g)
    (hAnc : PolyBounded (fun n => (g n).ancillas))
    (hGates : PolyBounded (fun n => (g n).gates.length))
    (hEq : FamilySemEquiv f g)
    (hDec : DecidesQuantum f L)
    (hPillar :
      MatchgateUniform.IsMatchgateFamily g ∨
      SymSubspaceUniform.IsSymSubspaceFamily g ∨
      ExcitationUniform.IsExcitationFamily g) :
    UniformP L := by
  rcases hPillar with hMG | hSym | hExc
  · exact semEquiv_matchgate_in_uniformP hU hAnc hGates hEq hDec hMG
  · exact semEquiv_symSubspace_in_uniformP hU hAnc hGates hEq hDec hSym
  · exact semEquiv_excitation_in_uniformP hU hAnc hGates hEq hDec hExc

end SemanticPredicates
end PvsBQP
