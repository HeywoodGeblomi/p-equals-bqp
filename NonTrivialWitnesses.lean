import UnifiedFrontier

/-!
# Non-Trivial Sextuple-Separation Witness (NonTrivialWitnesses)

The earlier sextuple witness decides the constant all-accept language. This module constructs a
P-uniform constant-treewidth family that decides odd parity, a language that is nonconstant at
every positive input length and whose value changes whenever any single input bit is flipped.
The family still escapes the other six classical-simulation criteria.
-/

namespace PvsBQP
namespace NonTrivialWitnesses

open PvsBQP.StabRankCore PvsBQP.StabRankUniform
open PvsBQP.CutwidthCore PvsBQP.CutwidthUniform
open PvsBQP.MatchgateUniform PvsBQP.SymSubspaceUniform
open PvsBQP.HeisenbergCore PvsBQP.HeisenbergUniform
open PvsBQP.ExcitationUniform
open PvsBQP.TreewidthCore PvsBQP.TreewidthUniform
open PvsBQP.TableauToffoliCore PvsBQP.InterferenceAttack
open PvsBQP.UnifiedFrontier

/-! ## 1. The Parity Language -/

/-- Parity bit of a bitstring. -/
def parityBit (x : List Bool) : Bool := x.foldl xor false

/-- Bitstrings with an odd number of true bits. -/
def ParityLang (x : List Bool) : Prop := x.foldl xor false = true

private theorem fold_xor_acc (x : List Bool) :
    ∀ b : Bool, x.foldl xor b = xor b (x.foldl xor false) := by
  induction x with
  | nil => intro b; cases b <;> rfl
  | cons a rest ih =>
    intro b
    simp only [List.foldl_cons]
    rw [ih (xor b a), ih (xor false a)]
    cases b <;> cases a <;> cases rest.foldl xor false <;> rfl

private theorem parityBit_cons (a : Bool) (x : List Bool) :
    parityBit (a :: x) = xor a (parityBit x) := by
  simp only [parityBit, List.foldl_cons, Bool.false_xor]
  exact fold_xor_acc x a

private theorem parityBit_false_replicate (n : Nat) :
    parityBit (List.replicate n false) = false := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, parityBit_cons, ih]; rfl

/-- The empty input has even parity. -/
theorem parityLang_nil : ¬ ParityLang [] := by
  intro h
  cases h

/-- At every positive length, parity accepts some inputs and rejects others. -/
theorem parityLang_nonconstant :
    ∀ n : Nat, n ≥ 1 → ∃ x y : List Bool,
      x.length = n ∧ y.length = n ∧ ParityLang x ∧ ¬ ParityLang y := by
  intro n hn
  cases n with
  | zero => omega
  | succ k =>
    refine ⟨true :: List.replicate k false, List.replicate (k + 1) false, by simp, by simp, ?_, ?_⟩
    · change parityBit (true :: List.replicate k false) = true
      rw [parityBit_cons, parityBit_false_replicate]
      rfl
    · change ¬ parityBit (List.replicate (k + 1) false) = true
      rw [parityBit_false_replicate]
      decide

private theorem parityBit_set (x : List Bool) :
    ∀ (i : Nat) (hi : i < x.length),
      parityBit (x.set i (!x[i])) = !(parityBit x) := by
  induction x with
  | nil => intro i hi; simp at hi
  | cons a rest ih =>
    intro i hi
    cases i with
    | zero =>
      simp only [List.set_cons_zero, List.getElem_cons_zero, parityBit_cons]
      cases a <;> cases parityBit rest <;> rfl
    | succ j =>
      have hj : j < rest.length := by simpa using hi
      simp only [List.set_cons_succ, List.getElem_cons_succ, parityBit_cons]
      rw [ih j hj]
      cases a <;> cases parityBit rest <;> rfl

/-- Flipping any single input bit changes membership in the parity language. -/
theorem parityLang_full_sensitivity (x : List Bool) (i : Nat) (hi : i < x.length) :
    ParityLang (x.set i (!x[i])) ↔ ¬ ParityLang x := by
  change parityBit (x.set i (!x[i])) = true ↔ ¬ parityBit x = true
  rw [parityBit_set x i hi]
  cases parityBit x <;> decide

/-- Parity is not determined by the input length alone. -/
theorem parityLang_not_length_only :
    ¬ ∃ p : Nat → Prop, ∀ x : List Bool, ParityLang x ↔ p x.length := by
  rintro ⟨p, hp⟩
  obtain ⟨x, y, hx, hy, hpx, hpy⟩ := parityLang_nonconstant 1 (by decide)
  apply hpy
  rw [hp, hy, ← hx, ← hp]
  exact hpx

/-! ## 2. Circuit Construction -/

/-- Wire carrying input bit i; the first n + 6 wires are ancillas. -/
def inputWire (n : Nat) (i : Fin n) : Fin (n + (n + 6)) :=
  ⟨n + 6 + i.val, by omega⟩

/-- CNOT from input bit i into the output ancilla 3. -/
def parityCNOT (n : Nat) (i : Fin n) : QGate (n + (n + 6)) :=
  .cnot (inputWire n i) ⟨3, by omega⟩ (by
    intro h
    have hv := congrArg Fin.val h
    change n + 6 + i.val = 3 at hv
    omega)

/-- Star of CNOTs accumulating every input bit into output wire 3. -/
def parityGates (n : Nat) : List (QGate (n + (n + 6))) :=
  (List.finRange n).map (parityCNOT n)

/-- The stabilizer-branching middle block on ancillas 0, 1, 2. -/
def parityMid (n : Nat) : List (QGate (n + (n + 6))) :=
  cutwidthWitnessBlock (m := n + (n + 6)) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
    (by intro h; cases h) (by intro h; cases h) (n + 2)

/-- The sextuple-escape gadget without its unconditional output flip. -/
def parityGadget (n : Nat) : List (QGate (n + (n + 6))) :=
  twPhaseGates n ++ parityMid n ++ twPhaseGates n

/-- First accumulate input parity, then run the escape gadget and cancelling Toffoli pairs. -/
abbrev parityTreewidthSextupleWitness (n : Nat) : QuantumCircuit n where
  ancillas := n + 6
  gates := parityGates n ++ parityGadget n ++ sextuplePairs n (n + 2)
  output := ⟨3, by omega⟩

private theorem pairs_length (n k : Nat) : (sextuplePairs n k).length = 2 * k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [sextuplePairs, List.length_cons, ih]; omega

private theorem mid_length (n : Nat) : (parityMid n).length = 3 * (n + 2) := by
  have hlen : ∀ k, (cutwidthWitnessBlock (m := n + (n + 6)) ⟨0, by omega⟩ ⟨1, by omega⟩
      ⟨2, by omega⟩ (by intro h; cases h) (by intro h; cases h) k).length = 3 * k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp only [cutwidthWitnessBlock, List.length_cons, ih]; omega
  exact hlen _

theorem parityTreewidthSextupleWitness_gates_length (n : Nat) :
    (parityTreewidthSextupleWitness n).gates.length = 8 * n + 14 := by
  change (parityGates n ++ (twPhaseGates n ++ parityMid n ++ twPhaseGates n) ++
    sextuplePairs n (n + 2)).length = _
  simp only [List.length_append, pairs_length, mid_length, parityGates, twPhaseGates,
    List.length_map, List.length_finRange]
  omega

/-- The parity witness has polynomially many ancillas and gates. -/
theorem parityTreewidthSextupleWitness_polySize :
    PolyBounded (fun n => (parityTreewidthSextupleWitness n).ancillas) ∧
    PolyBounded (fun n => (parityTreewidthSextupleWitness n).gates.length) := by
  constructor
  · exact ⟨6, 1, fun n => by
      change n + 6 ≤ 6 * (n + 1) ^ 1
      rw [Nat.pow_one]; omega⟩
  · exact ⟨14, 1, fun n => by
      dsimp only; rw [parityTreewidthSextupleWitness_gates_length, Nat.pow_one]; omega⟩

/-! ## 3. Exact Zero-Error Correctness -/

private theorem eval_append {m : Nat} (g1 g2 : List (QGate m)) (st : QState m) :
    evalQGates (g1 ++ g2) st = evalQGates g2 (evalQGates g1 st) :=
  List.foldl_append ..

private theorem toffoli_double {m : Nat} (a b t : Fin m) (ha : a ≠ t) (hb : b ≠ t)
    (st : QState m) :
    applyQGate (.toffoli a b t ha hb) (applyQGate (.toffoli a b t ha hb) st) = st := by
  cases st with
  | mk amp had =>
    simp only [applyQGate, QState.mk.injEq, and_true]
    funext bs
    have fa : (bs.flip t).get a = bs.get a := Bits.get_set_ne bs (Ne.symm ha) _
    have fb : (bs.flip t).get b = bs.get b := Bits.get_set_ne bs (Ne.symm hb) _
    by_cases hc : (bs.get a && bs.get b) = true
    · simp only [hc, fa, fb, ↓reduceIte, Bits.flip_flip]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]

/-- The cancelling Toffoli pairs preserve every quantum state, including every basis state. -/
theorem parity_sextuplePairs_eval (n k : Nat) (st : QState (n + (n + 6))) :
    evalQGates (sextuplePairs n k) st = st := by
  induction k generalizing st with
  | zero => rfl
  | succ k ih =>
    change evalQGates (sextuplePairs n k)
      (applyQGate (sextupleToffoli n) (applyQGate (sextupleToffoli n) st)) = st
    unfold sextupleToffoli
    rw [toffoli_double, ih]

private theorem cnot_accum (n : Nat) (l : List (Fin n)) :
    ∀ s : Bits (n + (n + 6)),
      ∃ s' : Bits (n + (n + 6)),
        evalQGates (l.map (parityCNOT n)) (basisState s) = basisState s' ∧
        s'.get ⟨3, by omega⟩ =
          xor (s.get ⟨3, by omega⟩) (parityBit (l.map fun i => s.get (inputWire n i))) ∧
        (∀ w : Fin (n + (n + 6)), w.val ≠ 3 → s'.get w = s.get w) := by
  induction l with
  | nil =>
    intro s
    refine ⟨s, rfl, ?_, fun _ _ => rfl⟩
    simp [parityBit]
  | cons i rest ih =>
    intro s
    let s1 := cnotBit (inputWire n i) ⟨3, by omega⟩ s
    have hne : inputWire n i ≠ ⟨3, by omega⟩ := by
      intro h
      have hv := congrArg Fin.val h
      change n + 6 + i.val = 3 at hv
      omega
    have hstep : applyQGate (parityCNOT n i) (basisState s) = basisState s1 :=
      applyQGate_cnot_basisState _ _ hne s
    have hother : ∀ w : Fin (n + (n + 6)), w.val ≠ 3 → s1.get w = s.get w := by
      intro w hw
      have h3 : (⟨3, by omega⟩ : Fin (n + (n + 6))) ≠ w := by
        intro h
        exact hw (congrArg Fin.val h).symm
      dsimp only [s1, cnotBit]
      split
      · exact Bits.get_set_ne s h3 _
      · rfl
    have hout : s1.get ⟨3, by omega⟩ =
        xor (s.get ⟨3, by omega⟩) (s.get (inputWire n i)) := by
      dsimp only [s1, cnotBit]
      cases hc : s.get (inputWire n i) with
      | false => simp
      | true =>
        simp only [↓reduceIte, Bits.flip, Bits.get_set_same]
        cases s.get ⟨3, by omega⟩ <;> rfl
    obtain ⟨s', hs', ho', hw'⟩ := ih s1
    refine ⟨s', ?_, ?_, ?_⟩
    · change evalQGates (rest.map (parityCNOT n))
        (applyQGate (parityCNOT n i) (basisState s)) = _
      rw [hstep, hs']
    · have hmap : (rest.map fun j => s1.get (inputWire n j)) =
          (rest.map fun j => s.get (inputWire n j)) := by
        apply List.map_congr_left
        intro j _
        apply hother
        change n + 6 + j.val ≠ 3
        omega
      rw [ho', hout, hmap, List.map_cons, parityBit_cons]
      cases s.get ⟨3, by omega⟩ <;> cases s.get (inputWire n i) <;>
        cases parityBit (rest.map fun j => s.get (inputWire n j)) <;> rfl
    · intro w hw
      exact (hw' w hw).trans (hother w hw)

private theorem input_list (x : List Bool) :
    (List.finRange x.length).map
      (fun i => ((Bits.ofList x).padZeros (x.length + 6)).get (inputWire x.length i)) = x := by
  have hget : ∀ (y : List Bool) (i : Fin y.length), (Bits.ofList y).get i = y[i.val] := by
    intro y
    induction y with
    | nil => intro i; exact Fin.elim0 i
    | cons b rest ih =>
      intro i
      cases i with
      | mk idx h =>
        cases idx with
        | zero => rfl
        | succ k => exact ih ⟨k, Nat.lt_of_succ_lt_succ h⟩
  have hmap : (List.finRange x.length).map
      (fun i => ((Bits.ofList x).padZeros (x.length + 6)).get (inputWire x.length i)) =
      (List.finRange x.length).map (fun i => x[i.val]) := by
    apply List.map_congr_left
    intro i _
    rw [ExcitationCore.Bits.padZeros_get_in _ _ (by change x.length + 6 ≤ x.length + 6 + i.val; omega)]
    rw [hget]
    simp [inputWire]
  rw [hmap]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

/-- After the accumulation stage, the state is a basis state whose output bit is the parity. -/
theorem parityGates_eval (x : List Bool) :
    ∃ s : Bits (x.length + (x.length + 6)),
      evalQGates (parityGates x.length)
        (basisState ((Bits.ofList x).padZeros (x.length + 6))) = basisState s ∧
      s.get ⟨3, by omega⟩ = parityBit x ∧
      (∀ w : Fin (x.length + (x.length + 6)), w.val ≠ 3 →
        s.get w = ((Bits.ofList x).padZeros (x.length + 6)).get w) := by
  obtain ⟨s, hs, ho, hw⟩ :=
    cnot_accum x.length (List.finRange x.length) ((Bits.ofList x).padZeros (x.length + 6))
  refine ⟨s, hs, ?_, hw⟩
  rw [ho, input_list, ExcitationCore.Bits.padZeros_get_anc _ _ (by change 3 < x.length + 6; omega)]
  simp

private theorem untouched_preserves {m : Nat} (o : Fin m) (v : Bool)
    (gs : List (QGate m))
    (hg : ∀ g ∈ gs, CutwidthCore.gateTouches o g = false) :
    ∀ st : QState m,
      (∀ bs, bs.get o ≠ v → st.amp bs = 0) →
      ∀ bs, bs.get o ≠ v → (evalQGates gs st).amp bs = 0 := by
  induction gs with
  | nil => intro st hs; exact hs
  | cons g rest ih =>
    intro st hs
    apply ih (fun g' h' => hg g' (List.mem_cons_of_mem _ h'))
    let z : Fin m → Option Bool := fun w => if w = o then some v else none
    have hz : ZKnownSound z st := by
      intro w b hw bs hne
      dsimp only [z] at hw
      split at hw
      · rename_i hwo
        subst hwo
        cases hw
        exact hs bs hne
      · cases hw
    have hu := updateZKnown_sound hz g
    have hgo := hg g (List.mem_cons_self ..)
    have hkeep : updateZKnown g z o = some v := by
      cases g with
      | x t =>
        have : o ≠ t := by simpa [CutwidthCore.gateTouches] using hgo
        simp [updateZKnown, this, z]
      | h t =>
        have : o ≠ t := by simpa [CutwidthCore.gateTouches] using hgo
        simp [updateZKnown, this, z]
      | cnot c t h =>
        have : o ≠ t := by
          simp only [CutwidthCore.gateTouches, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hgo
          exact hgo.2
        simp [updateZKnown, this, z]
      | toffoli a b t h1 h2 =>
        have : o ≠ t := by
          simp only [CutwidthCore.gateTouches, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hgo
          exact hgo.2
        simp [updateZKnown, this, z]
    exact hu o v hkeep

private theorem mid_touches (n : Nat) :
    ∀ k (g : QGate (n + (n + 6))),
      g ∈ cutwidthWitnessBlock (m := n + (n + 6)) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
        (by intro h; cases h) (by intro h; cases h) k →
      ∀ w, CutwidthCore.gateTouches w g = true → w.val < 3 := by
  intro k
  induction k with
  | zero => intro g h; cases h
  | succ k ih =>
    intro g hg w hw
    simp only [cutwidthWitnessBlock, List.mem_cons] at hg
    rcases hg with rfl | rfl | rfl | hg
    · simp only [CutwidthCore.gateTouches, decide_eq_true_eq] at hw
      subst hw; simp
    · simp only [CutwidthCore.gateTouches, decide_eq_true_eq] at hw
      subst hw; simp
    · simp only [CutwidthCore.gateTouches, Bool.or_eq_true, decide_eq_true_eq] at hw
      rcases hw with (rfl | rfl) | rfl <;> simp
    · exact ih g hg w hw

private theorem pairs_mem (n k : Nat) (g : QGate (n + (n + 6)))
    (hg : g ∈ sextuplePairs n k) : g = sextupleToffoli n := by
  induction k with
  | zero => cases hg
  | succ k ih =>
    simp only [sextuplePairs, List.mem_cons] at hg
    rcases hg with h | h | h
    · exact h
    · exact h
    · exact ih h

/-- Classification of every gate in the parity witness. -/
private theorem gate_cases (n : Nat) (g : QGate (n + (n + 6)))
    (hg : g ∈ (parityTreewidthSextupleWitness n).gates) :
    (∃ i : Fin n, g = parityCNOT n i) ∨
    (∃ i : Fin (n + 2), g = QGate.h ⟨4 + i.val, by omega⟩) ∨
    g ∈ parityMid n ∨ g = sextupleToffoli n := by
  change g ∈ parityGates n ++ (twPhaseGates n ++ parityMid n ++ twPhaseGates n) ++
    sextuplePairs n (n + 2) at hg
  simp only [List.mem_append] at hg
  rcases hg with (hp | ((h1 | hm) | h2)) | ht
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    exact Or.inl ⟨i, rfl⟩
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h1
    exact Or.inr (Or.inl ⟨i, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl hm))
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h2
    exact Or.inr (Or.inl ⟨i, rfl⟩)
  · exact Or.inr (Or.inr (Or.inr (pairs_mem n _ g ht)))

/-- Every basis state in the support of the final state carries the input parity on wire 3. -/
theorem parityTreewidthSextupleWitness_output (x : List Bool)
    (bs : Bits (x.length + (x.length + 6)))
    (hne : bs.get ⟨3, by omega⟩ ≠ parityBit x) :
    (runQuantum (parityTreewidthSextupleWitness x.length) (Bits.ofList x)).amp bs = 0 := by
  obtain ⟨s, hs, ho, _⟩ := parityGates_eval x
  change (evalQGates (parityGates x.length ++ parityGadget x.length ++
      sextuplePairs x.length (x.length + 2))
      (basisState ((Bits.ofList x).padZeros (x.length + 6)))).amp bs = 0
  rw [eval_append, parity_sextuplePairs_eval, eval_append, hs]
  apply untouched_preserves ⟨3, by omega⟩ (parityBit x) (parityGadget x.length)
  · intro g hg
    cases ht : CutwidthCore.gateTouches (⟨3, by omega⟩ : Fin (x.length + (x.length + 6))) g with
    | false => rfl
    | true =>
      exfalso
      unfold parityGadget at hg
      simp only [List.mem_append] at hg
      rcases hg with (h1 | hm) | h2
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h1
        simp only [CutwidthCore.gateTouches, decide_eq_true_eq, Fin.ext_iff] at ht
        omega
      · have := mid_touches x.length _ g hm _ ht
        change 3 < 3 at this
        omega
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h2
        simp only [CutwidthCore.gateTouches, decide_eq_true_eq, Fin.ext_iff] at ht
        omega
  · intro b hb
    simp only [basisState]
    split
    · rename_i he
      subst he
      exact False.elim (hb ho)
    · rfl
  · exact hne

/-- Exact acceptance: odd parity is accepted with probability one; even parity with zero. -/
theorem parityTreewidthSextupleWitness_exact (x : List Bool) :
    (ParityLang x →
      acceptWeight (runQuantum (parityTreewidthSextupleWitness x.length) (Bits.ofList x))
        (parityTreewidthSextupleWitness x.length).output =
      2 ^ (runQuantum (parityTreewidthSextupleWitness x.length) (Bits.ofList x)).hadamards) ∧
    (¬ ParityLang x →
      acceptWeight (runQuantum (parityTreewidthSextupleWitness x.length) (Bits.ofList x))
        (parityTreewidthSextupleWitness x.length).output = 0) := by
  constructor
  · intro hx
    have hp : parityBit x = true := hx
    have hsum :
        acceptWeight (runQuantum (parityTreewidthSextupleWitness x.length) (Bits.ofList x))
          (parityTreewidthSextupleWitness x.length).output =
        stateNormSq (runQuantum (parityTreewidthSextupleWitness x.length) (Bits.ofList x)) := by
      unfold acceptWeight stateNormSq
      apply sumOver_congr
      intro bs
      cases hb : bs.get (parityTreewidthSextupleWitness x.length).output with
      | true => simp
      | false =>
        have hz := parityTreewidthSextupleWitness_output x bs (by
          change bs.get (parityTreewidthSextupleWitness x.length).output ≠ parityBit x
          rw [hb, hp]; decide)
        simp [hz]
    rw [hsum]
    exact evalQGates_norm_preserving _ _ (stateNormSq_basisState _)
  · intro hx
    have hp : parityBit x = false := by
      cases h : parityBit x with
      | false => rfl
      | true => exact False.elim (hx h)
    unfold acceptWeight
    have hz :
        (fun bs : Bits (x.length + (parityTreewidthSextupleWitness x.length).ancillas) =>
          if bs.get (parityTreewidthSextupleWitness x.length).output then
            ((runQuantum (parityTreewidthSextupleWitness x.length) (Bits.ofList x)).amp bs).natAbs ^ 2
          else 0) = fun _ => 0 := by
      funext bs
      cases hb : bs.get (parityTreewidthSextupleWitness x.length).output with
      | false => simp
      | true =>
        have hzero := parityTreewidthSextupleWitness_output x bs (by
          change bs.get (parityTreewidthSextupleWitness x.length).output ≠ parityBit x
          rw [hb, hp]; decide)
        simp [hzero]
    rw [hz]
    exact sumOver_zero

/-- The parity witness decides odd parity. -/
theorem parityTreewidthSextupleWitness_decides :
    DecidesQuantum parityTreewidthSextupleWitness ParityLang := by
  intro x
  constructor
  · intro hx
    unfold accepts
    rw [(parityTreewidthSextupleWitness_exact x).1 hx]
    exact Nat.mul_le_mul_right _ (by decide)
  · intro hx
    unfold rejects
    rw [(parityTreewidthSextupleWitness_exact x).2 hx]
    exact Nat.zero_le _

/-- On the empty input the circuit rejects with certainty. -/
theorem parityTreewidthSextupleWitness_nil :
    acceptWeight (runQuantum (parityTreewidthSextupleWitness 0) (Bits.ofList []))
      (parityTreewidthSextupleWitness 0).output = 0 :=
  (parityTreewidthSextupleWitness_exact []).2 parityLang_nil

/-! ## 4. Constant Treewidth at Most 4 -/

private def preLen (n : Nat) : Nat := (parityGates n ++ parityGadget n).length

private theorem parity_len (n : Nat) : (parityGates n).length = n := by
  simp [parityGates]

private theorem gadget_ancilla (n : Nat) (g : QGate (n + (n + 6)))
    (hg : g ∈ parityGadget n ++ sextuplePairs n (n + 2))
    (w : Fin (n + (n + 6))) (hw : CutwidthCore.gateTouches w g = true) :
    w.val < n + 6 := by
  simp only [parityGadget, List.mem_append] at hg
  rcases hg with ((h1 | hm) | h2) | ht
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h1
    simp only [CutwidthCore.gateTouches, decide_eq_true_eq] at hw
    subst hw; change 4 + i.val < n + 6; omega
  · have := mid_touches n _ g hm w hw
    omega
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h2
    simp only [CutwidthCore.gateTouches, decide_eq_true_eq] at hw
    subst hw; change 4 + i.val < n + 6; omega
  · have he := pairs_mem n _ g ht
    subst he
    simp only [sextupleToffoli, CutwidthCore.gateTouches, Bool.or_eq_true, decide_eq_true_eq] at hw
    rcases hw with (rfl | rfl) | rfl <;> dsimp <;> omega

private theorem parity_get (n t : Nat) (ht : t < n) :
    (parityTreewidthSextupleWitness n).gates[t]? = some (parityCNOT n ⟨t, ht⟩) := by
  change (parityGates n ++ parityGadget n ++ sextuplePairs n (n + 2))[t]? = _
  rw [List.append_assoc, List.getElem?_append_left (by rw [parity_len]; exact ht)]
  simp [parityGates, ht]

private theorem after_parity_get (n t : Nat) (ht : n ≤ t) :
    (parityTreewidthSextupleWitness n).gates[t]? =
      (parityGadget n ++ sextuplePairs n (n + 2))[t - n]? := by
  change (parityGates n ++ parityGadget n ++ sextuplePairs n (n + 2))[t]? = _
  rw [List.append_assoc, List.getElem?_append_right (by rw [parity_len]; exact ht), parity_len]

private theorem input_touch_index (n t : Nat) (g : QGate (n + (n + 6)))
    (hg : (parityTreewidthSextupleWitness n).gates[t]? = some g)
    (w : Fin (n + (n + 6))) (hw : n + 6 ≤ w.val)
    (ht : CutwidthCore.gateTouches w g = true) :
    w.val = n + 6 + t := by
  by_cases htn : t < n
  · rw [parity_get n t htn] at hg
    cases hg
    simp only [parityCNOT, CutwidthCore.gateTouches, Bool.or_eq_true, decide_eq_true_eq] at ht
    rcases ht with h | h
    · rw [h]; rfl
    · rw [h] at hw; change n + 6 ≤ 3 at hw; omega
  · rw [after_parity_get n t (by omega)] at hg
    have := gadget_ancilla n g (List.mem_of_getElem? hg) w ht
    omega

private theorem input_future_untouched (n t : Nat) (w : Fin (n + (n + 6)))
    (hw : w.val = n + 6 + t) :
    CutwidthCore.gatesTouch w ((parityTreewidthSextupleWitness n).gates.drop (t + 1)) = false := by
  change CutwidthCore.gatesTouch w
    ((parityGates n ++ parityGadget n ++ sextuplePairs n (n + 2)).drop (t + 1)) = false
  apply List.any_eq_false.mpr
  intro g hg ht
  obtain ⟨j, hj, hgj⟩ := List.mem_iff_getElem.mp hg
  let L : List (QGate (n + (n + 6))) := parityGates n ++ parityGadget n ++ sextuplePairs n (n + 2)
  have hj' : j < (L.drop (t + 1)).length := hj
  have hlt : t + 1 + j < L.length := by
    simp only [List.length_drop] at hj'
    omega
  have hidx : L[t + 1 + j]? = some g := by
    rw [List.getElem?_eq_getElem hlt]
    have e : (L.drop (t + 1))[j] = L[t + 1 + j] := List.getElem_drop
    exact congrArg some (e.symm.trans hgj)
  have := input_touch_index n (t + 1 + j) g hidx w (by omega) ht
  omega

/-- Input wires never remain active after the single CNOT that reads them. -/
private theorem owner_ancilla (n : Nat) :
    ∀ t (w : Fin (n + (n + 6))) (s : Nat),
      ownerAt (parityTreewidthSextupleWitness n) t w = some s → w.val < n + 6 := by
  intro t
  induction t with
  | zero => intro w s h; simp [ownerAt] at h
  | succ t ih =>
    intro w s h
    by_cases hw : w.val < n + 6
    · exact hw
    · exfalso
      simp only [ownerAt] at h
      cases hg : (parityTreewidthSextupleWitness n).gates[t]? with
      | none =>
        rw [hg] at h
        exact hw (ih w s h)
      | some g =>
        rw [hg] at h
        unfold stepOwner at h
        by_cases hwp : stepWorkPred (ownerAt (parityTreewidthSextupleWitness n) t) g w = true
        · simp only [hwp, ↓reduceIte] at h
          split at h
          · rename_i hsurv
            have htouch : CutwidthCore.gateTouches w g = true := by
              unfold stepWorkPred at hwp
              rcases Bool.or_eq_true _ _ |>.mp hwp with h1 | h2
              · exact h1
              · cases ho : ownerAt (parityTreewidthSextupleWitness n) t w with
                | none => simp [ho] at h2
                | some p => exact False.elim (hw (ih w p ho))
            have he := input_touch_index n t g hg w (by omega) htouch
            have hf := input_future_untouched n t w he
            have hne : w ≠ (parityTreewidthSextupleWitness n).output := by
              intro e
              have := congrArg Fin.val e
              change w.val = 3 at this
              omega
            have hsurv' :
                (decide (w = (⟨3, by omega⟩ : Fin (n + (n + 6)))) ||
                  CutwidthCore.gatesTouch w
                    ((parityGates n ++ parityGadget n ++ sextuplePairs n (n + 2)).drop (t + 1))) = true :=
              hsurv
            rcases (Bool.or_eq_true _ _).mp hsurv' with hs1 | hs2
            · exact hne (of_decide_eq_true hs1)
            · have hf' : CutwidthCore.gatesTouch w
                  ((parityGates n ++ parityGadget n ++ sextuplePairs n (n + 2)).drop (t + 1)) = false := hf
              rw [hf'] at hs2
              cases hs2
          · cases h
        · simp only [Bool.not_eq_true] at hwp
          simp only [hwp, Bool.false_eq_true, ↓reduceIte] at h
          exact hw (ih w s h)

private def fineComp (n : Nat) (w : Fin (n + (n + 6))) : Nat :=
  if w.val < 3 then 0 else w.val

private def coarseComp (n : Nat) (w : Fin (n + (n + 6))) : Nat :=
  if w.val < 4 then 0 else w.val

private def gateComp (n : Nat) (c : Fin (n + (n + 6)) → Nat)
    (g : QGate (n + (n + 6))) : Nat :=
  match g with
  | .x u => c u
  | .cnot _ u _ => c u
  | .toffoli _ _ u _ _ => c u
  | .h u => c u

private theorem fine_coarse (n : Nat) (a b : Fin (n + (n + 6)))
    (h : fineComp n a = fineComp n b) : coarseComp n a = coarseComp n b := by
  unfold fineComp at h
  unfold coarseComp
  split at h <;> split at h <;> split <;> split <;> omega

private theorem before_pairs (n t : Nat) (ht : t < preLen n)
    (g : QGate (n + (n + 6)))
    (hg : (parityTreewidthSextupleWitness n).gates[t]? = some g) :
    g ∈ parityGates n ++ parityGadget n := by
  change (parityGates n ++ parityGadget n ++ sextuplePairs n (n + 2))[t]? = some g at hg
  rw [List.getElem?_append_left ht] at hg
  exact List.mem_of_getElem? hg

private theorem after_pre (n t : Nat) (ht : preLen n ≤ t)
    (g : QGate (n + (n + 6)))
    (hg : (parityTreewidthSextupleWitness n).gates[t]? = some g) :
    g = sextupleToffoli n := by
  change (parityGates n ++ parityGadget n ++ sextuplePairs n (n + 2))[t]? = some g at hg
  rw [List.getElem?_append_right ht] at hg
  exact pairs_mem n _ g (List.mem_of_getElem? hg)

private theorem fine_local (n : Nat) (g : QGate (n + (n + 6)))
    (hg : g ∈ parityGates n ++ parityGadget n)
    (w : Fin (n + (n + 6))) (hw : w.val < n + 6)
    (ht : CutwidthCore.gateTouches w g = true) :
    fineComp n w = gateComp n (fineComp n) g := by
  rcases List.mem_append.mp hg with hp | hgd
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    simp only [parityCNOT, CutwidthCore.gateTouches, Bool.or_eq_true, decide_eq_true_eq] at ht
    rcases ht with h | h
    · rw [h] at hw; change n + 6 + i.val < n + 6 at hw; omega
    · subst h; rfl
  · unfold parityGadget at hgd
    simp only [List.mem_append] at hgd
    rcases hgd with (h1 | h2) | h3
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h1
      simp only [CutwidthCore.gateTouches, decide_eq_true_eq] at ht
      subst ht; rfl
    · have hw3 := mid_touches n _ g h2 w ht
      have aux : ∀ k (g' : QGate (n + (n + 6))),
          g' ∈ cutwidthWitnessBlock (m := n + (n + 6)) ⟨0, by omega⟩ ⟨1, by omega⟩
            ⟨2, by omega⟩ (by intro h; cases h) (by intro h; cases h) k →
          gateComp n (fineComp n) g' = 0 := by
        intro k
        induction k with
        | zero => intro g' h; cases h
        | succ k ih =>
          intro g' h
          simp only [cutwidthWitnessBlock, List.mem_cons] at h
          rcases h with rfl | rfl | rfl | h
          · rfl
          · rfl
          · rfl
          · exact ih g' h
      rw [aux _ g h2]
      simp [fineComp, hw3]
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h3
      simp only [CutwidthCore.gateTouches, decide_eq_true_eq] at ht
      subst ht; rfl

private theorem coarse_local (n : Nat) (g : QGate (n + (n + 6)))
    (hg : g ∈ (parityTreewidthSextupleWitness n).gates)
    (w : Fin (n + (n + 6))) (hw : w.val < n + 6)
    (ht : CutwidthCore.gateTouches w g = true) :
    coarseComp n w = gateComp n (coarseComp n) g := by
  rcases gate_cases n g hg with ⟨i, rfl⟩ | ⟨i, rfl⟩ | hm | rfl
  · exact fine_coarse n _ _ (fine_local n _ (List.mem_append_left _
      (List.mem_map_of_mem (List.mem_finRange i))) w hw ht)
  · simp only [CutwidthCore.gateTouches, decide_eq_true_eq] at ht
    subst ht; rfl
  · have hmem : g ∈ parityGates n ++ parityGadget n := by
      simp [parityGadget, hm]
    have hf := fine_local n g hmem w hw ht
    cases g <;> exact fine_coarse n _ _ hf
  · simp only [sextupleToffoli, CutwidthCore.gateTouches, Bool.or_eq_true, decide_eq_true_eq] at ht
    rcases ht with (rfl | rfl) | rfl <;> rfl

/-- Every ancilla in a working bag belongs to the current gate's component. -/
private theorem work_local (n t : Nat) (c : Fin (n + (n + 6)) → Nat)
    (hown : ∀ w1 w2 s,
      ownerAt (parityTreewidthSextupleWitness n) t w1 = some s →
      ownerAt (parityTreewidthSextupleWitness n) t w2 = some s → c w1 = c w2)
    (g : QGate (n + (n + 6)))
    (hloc : ∀ w, w.val < n + 6 → CutwidthCore.gateTouches w g = true →
      c w = gateComp n c g)
    (w : Fin (n + (n + 6))) (hw : w.val < n + 6)
    (hwp : stepWorkPred (ownerAt (parityTreewidthSextupleWitness n) t) g w = true) :
    c w = gateComp n c g := by
  unfold stepWorkPred at hwp
  rcases Bool.or_eq_true _ _ |>.mp hwp with htouch | hpar
  · exact hloc w hw htouch
  · cases ho : ownerAt (parityTreewidthSextupleWitness n) t w with
    | none => simp [ho] at hpar
    | some p =>
      simp only [ho] at hpar
      obtain ⟨u, htu, hou⟩ := (mem_stepParents_iff _ g p).mp (List.elem_iff.mp hpar)
      exact (hown w u p ho hou).trans (hloc u (owner_ancilla n t u p hou) htu)

private theorem owner_step (n t : Nat) (c : Fin (n + (n + 6)) → Nat)
    (hown : ∀ w1 w2 s,
      ownerAt (parityTreewidthSextupleWitness n) t w1 = some s →
      ownerAt (parityTreewidthSextupleWitness n) t w2 = some s → c w1 = c w2)
    (hloc : ∀ g, (parityTreewidthSextupleWitness n).gates[t]? = some g →
      ∀ w, w.val < n + 6 → CutwidthCore.gateTouches w g = true → c w = gateComp n c g) :
    ∀ w1 w2 s,
      ownerAt (parityTreewidthSextupleWitness n) (t + 1) w1 = some s →
      ownerAt (parityTreewidthSextupleWitness n) (t + 1) w2 = some s → c w1 = c w2 := by
  intro w1 w2 s h1 h2
  simp only [ownerAt] at h1 h2
  cases hg : (parityTreewidthSextupleWitness n).gates[t]? with
  | none =>
    simp only [hg] at h1 h2
    exact hown w1 w2 s h1 h2
  | some g =>
    simp only [hg] at h1 h2
    have hstep : ∀ w, stepOwner (parityTreewidthSextupleWitness n) t
        (ownerAt (parityTreewidthSextupleWitness n) t) g w = some s →
        (s = t ∧ c w = gateComp n c g) ∨
        (s ≠ t ∧ ownerAt (parityTreewidthSextupleWitness n) t w = some s) := by
      intro w hw
      have hnew : ownerAt (parityTreewidthSextupleWitness n) (t + 1) w = some s := by
        simp only [ownerAt, hg]
        exact hw
      have hanc := owner_ancilla n (t + 1) w s hnew
      unfold stepOwner at hw
      by_cases hwp : stepWorkPred (ownerAt (parityTreewidthSextupleWitness n) t) g w = true
      · simp only [hwp, ↓reduceIte] at hw
        split at hw
        · cases hw
          exact Or.inl ⟨rfl, work_local n t c hown g (hloc g hg) w hanc hwp⟩
        · cases hw
      · simp only [Bool.not_eq_true] at hwp
        simp only [hwp, Bool.false_eq_true, ↓reduceIte] at hw
        have hlt := ownerAt_lt (parityTreewidthSextupleWitness n) t w s hw
        exact Or.inr ⟨by omega, hw⟩
    rcases hstep w1 h1 with ⟨rfl, hc1⟩ | ⟨hne1, ho1⟩
    · rcases hstep w2 h2 with ⟨_, hc2⟩ | ⟨hne2, _⟩
      · exact hc1.trans hc2.symm
      · exact False.elim (hne2 rfl)
    · rcases hstep w2 h2 with ⟨rfl, _⟩ | ⟨_, ho2⟩
      · exact False.elim (hne1 rfl)
      · exact hown w1 w2 s ho1 ho2

private theorem owner_coarse (n : Nat) :
    ∀ t w1 w2 s,
      ownerAt (parityTreewidthSextupleWitness n) t w1 = some s →
      ownerAt (parityTreewidthSextupleWitness n) t w2 = some s →
      coarseComp n w1 = coarseComp n w2 := by
  intro t
  induction t with
  | zero => intro w1 w2 s h1; simp [ownerAt] at h1
  | succ t ih =>
    exact owner_step n t (coarseComp n) ih
      (fun g hg w hw ht => coarse_local n g (List.mem_of_getElem? hg) w hw ht)

private theorem owner_fine (n : Nat) :
    ∀ t, t ≤ preLen n → ∀ w1 w2 s,
      ownerAt (parityTreewidthSextupleWitness n) t w1 = some s →
      ownerAt (parityTreewidthSextupleWitness n) t w2 = some s →
      fineComp n w1 = fineComp n w2 := by
  intro t
  induction t with
  | zero => intro _ w1 w2 s h1; simp [ownerAt] at h1
  | succ t ih =>
    intro ht
    exact owner_step n t (fineComp n) (ih (by omega))
      (fun g hg w hw htouch => fine_local n g (before_pairs n t (by omega) g hg) w hw htouch)

/-- The parity witness has contraction treewidth at most 4 for every input length. -/
theorem parityTreewidthSextupleWitness_treewidth_le (n : Nat) :
    treewidth (parityTreewidthSextupleWitness n) ≤ 4 := by
  apply treewidth_le_of_forall
  intro t _
  unfold workBagAt
  cases hg : (parityTreewidthSextupleWitness n).gates[t]? with
  | none => simp
  | some g =>
    have hgMem : g ∈ (parityTreewidthSextupleWitness n).gates := List.mem_of_getElem? hg
    have hnd : (stepWorkBag (ownerAt (parityTreewidthSextupleWitness n) t) g).Nodup :=
      (List.nodup_finRange _).filter _
    -- Any input wire in the working bag must be touched directly by the current gate.
    have hinput : ∀ w : Fin (n + (n + 6)),
        w ∈ stepWorkBag (ownerAt (parityTreewidthSextupleWitness n) t) g →
        ¬ w.val < n + 6 → CutwidthCore.gateTouches w g = true := by
      intro w hw hnot
      have hwp : stepWorkPred (ownerAt (parityTreewidthSextupleWitness n) t) g w = true :=
        (List.mem_filter.mp hw).2
      unfold stepWorkPred at hwp
      rcases Bool.or_eq_true _ _ |>.mp hwp with htouch | hpar
      · exact htouch
      · cases ho : ownerAt (parityTreewidthSextupleWitness n) t w with
        | none => simp [ho] at hpar
        | some p => exact False.elim (hnot (owner_ancilla n t w p ho))
    have hcoarse : ∀ w : Fin (n + (n + 6)),
        w ∈ stepWorkBag (ownerAt (parityTreewidthSextupleWitness n) t) g →
        w.val < n + 6 → coarseComp n w = gateComp n (coarseComp n) g := by
      intro w hw hanc
      have hwp : stepWorkPred (ownerAt (parityTreewidthSextupleWitness n) t) g w = true :=
        (List.mem_filter.mp hw).2
      exact work_local n t (coarseComp n) (owner_coarse n t) g
        (fun u hu ht => coarse_local n g hgMem u hu ht) w hanc hwp
    have hfine : t < preLen n → ∀ w : Fin (n + (n + 6)),
        w ∈ stepWorkBag (ownerAt (parityTreewidthSextupleWitness n) t) g →
        w.val < n + 6 → fineComp n w = gateComp n (fineComp n) g := by
      intro ht w hw hanc
      have hwp : stepWorkPred (ownerAt (parityTreewidthSextupleWitness n) t) g w = true :=
        (List.mem_filter.mp hw).2
      exact work_local n t (fineComp n) (owner_fine n t (by omega)) g
        (fun u hu htouch => fine_local n g (before_pairs n t ht g hg) u hu htouch) w hanc hwp
    rcases gate_cases n g hgMem with ⟨i, rfl⟩ | ⟨i, rfl⟩ | hm | rfl
    · -- A parity CNOT sees only its input wire and the output wire.
      have ht : t < preLen n := by
        by_cases h : t < preLen n
        · exact h
        · have he := after_pre n t (by omega) _ hg
          cases he
      have hf := hfine ht
      let S : List (Fin (n + (parityTreewidthSextupleWitness n).ancillas)) :=
        [inputWire n i, ⟨3, by change 3 < n + (n + 6); omega⟩]
      have hsub : ∀ w ∈ stepWorkBag (ownerAt (parityTreewidthSextupleWitness n) t)
          (parityCNOT n i), w ∈ S := by
        intro w hw
        by_cases hanc : w.val < n + 6
        · have hc := hf w hw hanc
          change fineComp n w = 3 at hc
          unfold fineComp at hc
          have h3 : w.val = 3 := by split at hc <;> omega
          apply List.mem_cons_of_mem
          apply List.mem_singleton.mpr
          exact Fin.ext h3
        · have htch := hinput w hw hanc
          simp only [parityCNOT, CutwidthCore.gateTouches, Bool.or_eq_true, decide_eq_true_eq] at htch
          rcases htch with h | h
          · exact List.mem_cons.mpr (Or.inl h)
          · exact List.mem_cons_of_mem _ (List.mem_singleton.mpr h)
      exact Nat.le_trans (List.Nodup.length_le_of_subset hnd hsub) (by simp [S])
    · have hbound : 4 + i.val < n + (n + 6) := by have := i.isLt; omega
      let S : List (Fin (n + (parityTreewidthSextupleWitness n).ancillas)) :=
        [⟨4 + i.val, hbound⟩]
      have hsub : ∀ w ∈ stepWorkBag (ownerAt (parityTreewidthSextupleWitness n) t)
          (QGate.h ⟨4 + i.val, by omega⟩), w ∈ S := by
        intro w hw
        by_cases hanc : w.val < n + 6
        · have hc := hcoarse w hw hanc
          change coarseComp n w = coarseComp n ⟨4 + i.val, by omega⟩ at hc
          unfold coarseComp at hc
          have hi : ¬ (4 + i.val < 4) := by omega
          simp only [hi, ↓reduceIte] at hc
          have he : w.val = 4 + i.val := by split at hc <;> omega
          simp only [S, List.mem_singleton]
          exact Fin.ext he
        · have htch := hinput w hw hanc
          simp only [CutwidthCore.gateTouches, decide_eq_true_eq] at htch
          subst htch
          change ¬ 4 + i.val < n + 6 at hanc
          omega
      exact Nat.le_trans (List.Nodup.length_le_of_subset hnd hsub) (by simp [S])
    · let S : List (Fin (n + (parityTreewidthSextupleWitness n).ancillas)) :=
        [⟨0, by change 0 < n + (n + 6); omega⟩,
         ⟨1, by change 1 < n + (n + 6); omega⟩,
         ⟨2, by change 2 < n + (n + 6); omega⟩,
         ⟨3, by change 3 < n + (n + 6); omega⟩]
      have hgc : gateComp n (coarseComp n) g = 0 := by
        have aux : ∀ k (g' : QGate (n + (n + 6))),
            g' ∈ cutwidthWitnessBlock (m := n + (n + 6)) ⟨0, by omega⟩ ⟨1, by omega⟩
              ⟨2, by omega⟩ (by intro h; cases h) (by intro h; cases h) k →
            gateComp n (coarseComp n) g' = 0 := by
          intro k
          induction k with
          | zero => intro g' h; cases h
          | succ k ih =>
            intro g' h
            simp only [cutwidthWitnessBlock, List.mem_cons] at h
            rcases h with rfl | rfl | rfl | h
            · rfl
            · rfl
            · rfl
            · exact ih g' h
        exact aux _ g hm
      have hsub : ∀ w ∈ stepWorkBag (ownerAt (parityTreewidthSextupleWitness n) t) g, w ∈ S := by
        intro w hw
        by_cases hanc : w.val < n + 6
        · have hc := (hcoarse w hw hanc).trans hgc
          unfold coarseComp at hc
          have h4 : w.val < 4 := by split at hc <;> omega
          have : w.val = 0 ∨ w.val = 1 ∨ w.val = 2 ∨ w.val = 3 := by omega
          simp only [S, List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff]
          exact this
        · have htch := hinput w hw hanc
          have := mid_touches n _ g hm w htch
          omega
      exact List.Nodup.length_le_of_subset hnd hsub
    · let S : List (Fin (n + (parityTreewidthSextupleWitness n).ancillas)) :=
        [⟨0, by change 0 < n + (n + 6); omega⟩,
         ⟨1, by change 1 < n + (n + 6); omega⟩,
         ⟨2, by change 2 < n + (n + 6); omega⟩,
         ⟨3, by change 3 < n + (n + 6); omega⟩]
      have hsub : ∀ w ∈ stepWorkBag (ownerAt (parityTreewidthSextupleWitness n) t)
          (sextupleToffoli n), w ∈ S := by
        intro w hw
        by_cases hanc : w.val < n + 6
        · have hc := hcoarse w hw hanc
          change coarseComp n w = 0 at hc
          unfold coarseComp at hc
          have h4 : w.val < 4 := by split at hc <;> omega
          have : w.val = 0 ∨ w.val = 1 ∨ w.val = 2 ∨ w.val = 3 := by omega
          simp only [S, List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff]
          exact this
        · have htch := hinput w hw hanc
          simp only [sextupleToffoli, CutwidthCore.gateTouches, Bool.or_eq_true,
            decide_eq_true_eq] at htch
          rcases htch with (rfl | rfl) | rfl <;> dsimp at hanc <;> omega
      exact List.Nodup.length_le_of_subset hnd hsub

/-- The parity witness lies in the bounded-treewidth pillar. -/
theorem parityTreewidthSextupleWitness_logTreewidth :
    LogTreewidth parityTreewidthSextupleWitness :=
  ⟨0, 4, fun n => by simpa using parityTreewidthSextupleWitness_treewidth_le n⟩

/-! ## 5. Escaping the Other Six Criteria -/

private theorem toffoli_append {m : Nat} (a b : List (QGate m)) :
    toffoliCount (a ++ b) = toffoliCount a + toffoliCount b := by
  induction a with
  | nil => simp [toffoliCount]
  | cons g r ih => cases g <;> simp [toffoliCount, ih] <;> omega

private theorem hcount_append {m : Nat} (w : Fin m) (a b : List (QGate m)) :
    hCountOn w (a ++ b) = hCountOn w a + hCountOn w b := by
  induction a with
  | nil => simp [hCountOn]
  | cons g r ih => cases g <;> simp [hCountOn, ih] <;> omega

private theorem mid_counts (n : Nat) :
    ∀ k,
      toffoliCount (cutwidthWitnessBlock (m := n + (n + 6)) ⟨0, by omega⟩ ⟨1, by omega⟩
        ⟨2, by omega⟩ (by intro h; cases h) (by intro h; cases h) k) = k ∧
      hCountOn ⟨0, by omega⟩ (cutwidthWitnessBlock (m := n + (n + 6)) ⟨0, by omega⟩ ⟨1, by omega⟩
        ⟨2, by omega⟩ (by intro h; cases h) (by intro h; cases h) k) ≥ k ∧
      hCountOn ⟨1, by omega⟩ (cutwidthWitnessBlock (m := n + (n + 6)) ⟨0, by omega⟩ ⟨1, by omega⟩
        ⟨2, by omega⟩ (by intro h; cases h) (by intro h; cases h) k) ≥ k := by
  intro k
  induction k with
  | zero => simp [cutwidthWitnessBlock, toffoliCount, hCountOn]
  | succ k ih =>
    refine ⟨?_, ?_, ?_⟩
    · simp only [cutwidthWitnessBlock, toffoliCount, ih.1]
    · simp only [cutwidthWitnessBlock, hCountOn, ↓reduceIte]; have := ih.2.1; omega
    · simp only [cutwidthWitnessBlock, hCountOn, ↓reduceIte]; have := ih.2.2
      split <;> omega

private def controlsWire {m : Nat} (w : Fin m) : QGate m → Bool
  | .toffoli a b _ _ _ => decide (a = w) || decide (b = w)
  | _ => false

/-- Every Toffoli control in the parity witness is wire 0 or wire 1. -/
private theorem control_cases (n : Nat) (w : Fin (n + (n + 6)))
    (ht : isToffoliControl w
      (parityGates n ++ parityGadget n ++ sextuplePairs n (n + 2)) = true) :
    w = ⟨0, by omega⟩ ∨ w = ⟨1, by omega⟩ := by
  obtain ⟨g, hg, hc0⟩ := List.any_eq_true.mp ht
  have hc : controlsWire w g = true := by cases g <;> exact hc0
  rcases gate_cases n g hg with ⟨i, rfl⟩ | ⟨i, rfl⟩ | hm | rfl
  · simp [parityCNOT, controlsWire] at hc
  · simp [controlsWire] at hc
  · have aux : ∀ k (g' : QGate (n + (n + 6))),
        g' ∈ cutwidthWitnessBlock (m := n + (n + 6)) ⟨0, by omega⟩ ⟨1, by omega⟩
          ⟨2, by omega⟩ (by intro h; cases h) (by intro h; cases h) k →
        controlsWire w g' = true →
        w = ⟨0, by omega⟩ ∨ w = ⟨1, by omega⟩ := by
      intro k
      induction k with
      | zero => intro g' h; cases h
      | succ k ih =>
        intro g' h hc'
        simp only [cutwidthWitnessBlock, List.mem_cons] at h
        rcases h with rfl | rfl | rfl | h
        · simp [controlsWire] at hc'
        · simp [controlsWire] at hc'
        · simp only [controlsWire, Bool.or_eq_true, decide_eq_true_eq] at hc'
          rcases hc' with h | h
          · exact Or.inl h.symm
          · exact Or.inr h.symm
        · exact ih g' h hc'
    exact aux _ g hm hc
  · simp only [sextupleToffoli, controlsWire, Bool.or_eq_true, decide_eq_true_eq] at hc
    rcases hc with h | h
    · exact Or.inl h.symm
    · exact Or.inr h.symm

/-- The parity witness has no safe stabilizer-rank split wires. -/
theorem parityTreewidthSextupleWitness_safeSplitWires (n : Nat) :
    safeSplitWires (parityTreewidthSextupleWitness n) = [] := by
  unfold safeSplitWires
  apply List.filter_eq_nil_iff.mpr
  intro w _ hboth
  obtain ⟨hs, ht⟩ := (Bool.and_eq_true _ _).mp hboth
  unfold isSafeSplitWire at hs
  have h1 : hCountOn w (parityTreewidthSextupleWitness n).gates = 1 :=
    of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hs).1).2
  have hm := mid_counts n (n + 2)
  change hCountOn w (parityGates n ++ (twPhaseGates n ++ parityMid n ++ twPhaseGates n) ++
    sextuplePairs n (n + 2)) = 1 at h1
  simp only [hcount_append] at h1
  rcases control_cases n w ht with h | h
  · rw [h] at h1
    have : hCountOn ⟨0, by omega⟩ (parityMid n) ≥ n + 2 := hm.2.1
    omega
  · rw [h] at h1
    have : hCountOn ⟨1, by omega⟩ (parityMid n) ≥ n + 2 := hm.2.2
    omega

theorem parityTreewidthSextupleWitness_not_logStabSplit :
    ¬ LogStabSplit parityTreewidthSextupleWitness := by
  intro h
  have hb := h.2 0 (parityTreewidthSextupleWitness 0) (by
    rw [parityTreewidthSextupleWitness_safeSplitWires]
    simp [condBranches, condGatesBranches])
  have hb' : toffoliCount
      (parityGates 0 ++ (twPhaseGates 0 ++ parityMid 0 ++ twPhaseGates 0) ++
        sextuplePairs 0 (0 + 2)) = 0 := hb
  simp only [toffoli_append] at hb'
  have hmc : toffoliCount (parityMid 0) = 2 := (mid_counts 0 (0 + 2)).1
  omega

private theorem not_log_of_linear {F : Nat → Nat} (hF : ∀ n, n + 2 ≤ F n) :
    ¬ ∃ a b : Nat, ∀ n, F n ≤ a * Nat.log2 n + b := by
  rintro ⟨a, b, hb⟩
  have hquad : ∀ k : Nat, (k + 4) * (k + 4) ≤ 2 ^ (k + 4) := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      have hp : 2 ^ (k + 1 + 4) = 2 * 2 ^ (k + 4) := by
        rw [show k + 1 + 4 = (k + 4) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      have he : (k + 1 + 4) * (k + 1 + 4) = (k + 4) * (k + 4) + (2 * (k + 4) + 1) := by
        rw [show k + 1 + 4 = (k + 4) + 1 by omega, Nat.succ_mul, Nat.mul_succ]; omega
      have hlin : 2 * (k + 4) + 1 ≤ (k + 4) * (k + 4) := by
        have := Nat.mul_le_mul_right (k + 4) (show 4 ≤ k + 4 by omega); omega
      rw [hp, he]; omega
  let k := a + b + 4
  have h1 := hb (2 ^ k)
  have h2 := hF (2 ^ k)
  rw [Nat.log2_two_pow] at h1
  have hq : k * k ≤ 2 ^ k := hquad (a + b)
  have hd : b ≤ b * k := Nat.le_mul_of_pos_right b (by dsimp [k]; omega)
  have hsum : a * k + b * k = (a + b) * k := (Nat.add_mul a b k).symm
  have hlt : (a + b) * k + k = (a + b + 1) * k := by rw [Nat.succ_mul]
  have hle : (a + b + 1) * k ≤ k * k := Nat.mul_le_mul_right k (by dsimp [k]; omega)
  omega

private theorem phase_touch (n : Nat) (i : Fin (n + 2)) :
    CutwidthCore.gatesTouch (⟨4 + i.val, by omega⟩ : Fin (n + (n + 6))) (twPhaseGates n) = true := by
  simp only [twPhaseGates, CutwidthCore.gatesTouch, List.any_eq_true]
  exact ⟨QGate.h ⟨4 + i.val, by omega⟩, List.mem_map_of_mem (List.mem_finRange i),
    by simp [CutwidthCore.gateTouches]⟩

private theorem nodup_map {α β : Type} (f : α → β) (hf : ∀ a b, f a = f b → a = b)
    (l : List α) (hl : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a r ih =>
    obtain ⟨ha, hr⟩ := List.nodup_cons.mp hl
    refine List.nodup_cons.mpr ⟨?_, ih hr⟩
    intro hm
    obtain ⟨b, hb, hab⟩ := List.mem_map.mp hm
    exact ha ((hf b a hab) ▸ hb)

/-- Linear cutwidth lower bound, taken at the cut just after the first Hadamard layer. -/
theorem parityTreewidthSextupleWitness_cutwidth_ge (n : Nat) :
    n + 2 ≤ cutwidth (parityTreewidthSextupleWitness n) := by
  let g1 := parityGates n ++ twPhaseGates n
  let g2 := parityMid n ++ twPhaseGates n ++ sextuplePairs n (n + 2)
  have hgates : (parityTreewidthSextupleWitness n).gates = g1 ++ g2 := by
    change parityGates n ++ (twPhaseGates n ++ parityMid n ++ twPhaseGates n) ++
      sextuplePairs n (n + 2) =
      (parityGates n ++ twPhaseGates n) ++
      (parityMid n ++ twPhaseGates n ++ sextuplePairs n (n + 2))
    simp only [List.append_assoc]
  have hlen1 : g1.length = n + (n + 2) := by simp [g1, parityGates, twPhaseGates]
  have hlt : n + (n + 2) < (parityTreewidthSextupleWitness n).gates.length := by
    rw [parityTreewidthSextupleWitness_gates_length]; omega
  have htake : (parityTreewidthSextupleWitness n).gates.take (n + (n + 2)) = g1 := by
    rw [hgates]; exact List.take_left' hlen1
  have hdrop : (parityTreewidthSextupleWitness n).gates.drop (n + (n + 2)) = g2 := by
    rw [hgates]; exact List.drop_left' hlen1
  let W : List (Fin (n + (parityTreewidthSextupleWitness n).ancillas)) :=
    (List.finRange (n + 2)).map fun i =>
      ⟨4 + i.val, by change 4 + i.val < n + (n + 6); omega⟩
  have hWnd : W.Nodup :=
    nodup_map _ (fun a b hab => by simp only [Fin.ext_iff] at hab; exact Fin.ext (by omega))
      (List.finRange (n + 2)) (List.nodup_finRange _)
  have hWsub : ∀ w ∈ W, w ∈ workFrontier (parityTreewidthSextupleWitness n) (n + (n + 2)) := by
    intro w hw
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
    rw [mem_workFrontier]
    unfold workPred activePred
    simp only [Bool.or_eq_true, Bool.and_eq_true]
    left
    refine ⟨?_, Or.inl ?_⟩
    · rw [htake]
      change CutwidthCore.gatesTouch (⟨4 + i.val, by omega⟩ : Fin (n + (n + 6)))
        (parityGates n ++ twPhaseGates n) = true
      simp only [CutwidthCore.gatesTouch_append, phase_touch n i, Bool.or_true]
    · rw [hdrop]
      change CutwidthCore.gatesTouch (⟨4 + i.val, by omega⟩ : Fin (n + (n + 6)))
        (parityMid n ++ twPhaseGates n ++ sextuplePairs n (n + 2)) = true
      simp only [CutwidthCore.gatesTouch_append, phase_touch n i, Bool.or_true, Bool.true_or]
  have hle := List.Nodup.length_le_of_subset hWnd hWsub
  have hWlen : W.length = n + 2 := by simp [W]
  rw [hWlen] at hle
  exact Nat.le_trans hle (workFrontier_le_cutwidth (parityTreewidthSextupleWitness n) hlt)

theorem parityTreewidthSextupleWitness_not_logCutwidth :
    ¬ LogCutwidth parityTreewidthSextupleWitness :=
  not_log_of_linear parityTreewidthSextupleWitness_cutwidth_ge

open PvsBQP.MatchgateCore PvsBQP.SymSubspaceCore

private theorem phase_prefix (n : Nat) :
    ∃ rest : List (QGate (n + (n + 6))),
      twPhaseGates n = QGate.h ⟨4, by omega⟩ :: QGate.h ⟨5, by omega⟩ :: rest := by
  have hlen : (List.finRange (n + 2)).length = n + 2 := List.length_finRange
  cases h : List.finRange (n + 2) with
  | nil => simp [h] at hlen
  | cons a t =>
    cases t with
    | nil => simp [h] at hlen
    | cons b r =>
      have ha : a = ⟨0, by omega⟩ := by
        have h0 := List.getElem_finRange (n := n + 2) (i := 0) (by omega)
        simp only [h, List.getElem_cons_zero] at h0; exact h0
      have hb : b = ⟨1, by omega⟩ := by
        have h1 := List.getElem_finRange (n := n + 2) (i := 1) (by omega)
        simp only [h, List.getElem_cons_succ, List.getElem_cons_zero] at h1; exact h1
      refine ⟨r.map (fun i => QGate.h ⟨4 + i.val, by omega⟩), ?_⟩
      subst ha; subst hb
      simp [twPhaseGates, h]

/-- For positive lengths the circuit starts with a backward CNOT from an input wire;
    for length zero it starts with two Hadamards on distinct wires. -/
private theorem witness_prefix (n : Nat) :
    (∃ (c t : Fin (n + (n + 6))) (h : c ≠ t) (rest : List (QGate (n + (n + 6)))),
      (parityTreewidthSextupleWitness n).gates = QGate.cnot c t h :: rest ∧ t.val < c.val) ∨
    (∃ rest : List (QGate (n + (n + 6))),
      (parityTreewidthSextupleWitness n).gates =
        QGate.h ⟨4, by omega⟩ :: QGate.h ⟨5, by omega⟩ :: rest) := by
  cases n with
  | zero =>
    right
    obtain ⟨r, hr⟩ := phase_prefix 0
    refine ⟨r ++ (parityMid 0 ++ twPhaseGates 0 ++ sextuplePairs 0 (0 + 2)), ?_⟩
    change [] ++ (twPhaseGates 0 ++ parityMid 0 ++ twPhaseGates 0) ++ sextuplePairs 0 (0 + 2) = _
    rw [hr]
    simp only [List.nil_append, List.cons_append, List.append_assoc]
  | succ k =>
    left
    let i : Fin (k + 1) := ⟨0, by omega⟩
    refine ⟨inputWire (k + 1) i, ⟨3, by omega⟩, ?_,
      ((List.finRange (k + 1)).tail.map (parityCNOT (k + 1))) ++
        parityGadget (k + 1) ++ sextuplePairs (k + 1) (k + 1 + 2), ?_, ?_⟩
    · intro h
      have hv := congrArg Fin.val h
      change k + 1 + 6 + i.val = 3 at hv
      omega
    · change parityGates (k + 1) ++ parityGadget (k + 1) ++ sextuplePairs (k + 1) (k + 1 + 2) = _
      unfold parityGates
      rw [List.finRange_succ]
      simp only [List.map_cons, List.tail_cons, List.cons_append, List.append_assoc]
      rfl
    · change 3 < k + 1 + 6 + i.val
      omega

/-- Every circuit of the parity witness escapes the canonical matchgate criterion. -/
theorem parityTreewidthSextupleWitness_not_matchgate (n : Nat) :
    ¬ MatchgateCore.IsMatchgateCircuit (parityTreewidthSextupleWitness n) := by
  rintro ⟨ops, hgates, _⟩
  cases ops with
  | nil =>
    have hl := parityTreewidthSextupleWitness_gates_length n
    rw [hgates] at hl
    simp [MatchgateCore.opsGates] at hl
  | cons op restOps =>
    have heq : (parityTreewidthSextupleWitness n).gates =
        MatchgateCore.opGates op ++ MatchgateCore.opsGates restOps := hgates
    rcases witness_prefix n with ⟨c, t, hct, rest, hr, hlt⟩ | ⟨rest, hr⟩
    · rw [hr] at heq
      let backward : Option (QGate (n + (n + 6))) → Bool := fun g =>
        match g with
        | some (.cnot c t _) => decide (t.val < c.val)
        | _ => false
      have hb : backward (MatchgateCore.opGates op ++ MatchgateCore.opsGates restOps).head? = true := by
        rw [← heq]
        change decide (t.val < c.val) = true
        exact decide_eq_true hlt
      cases op with
      | mgX j => simp [backward, MatchgateCore.opGates] at hb <;> omega
      | mgZ j => simp [backward, MatchgateCore.opGates] at hb <;> omega
      | mgGHH j hj =>
        simp [backward, MatchgateCore.opGates] at hb <;> omega
      | mgFSWAP j hj =>
        simp [backward, MatchgateCore.opGates] at hb <;> omega
      | mgHouse4 j hj =>
        simp [backward, MatchgateCore.opGates, MatchgateCore.house4Gates, MatchgateCore.house4Gates5,
          MatchgateCore.pAllGates5, MatchgateCore.liftGate5, MatchgateCore.house4Wires] at hb <;> omega
    · rw [hr] at heq
      cases op with
      | mgX j => simp [MatchgateCore.opGates] at heq
      | mgZ j => simp [MatchgateCore.opGates] at heq
      | mgGHH j hj => simp [MatchgateCore.opGates] at heq
      | mgFSWAP j hj => simp [MatchgateCore.opGates] at heq
      | mgHouse4 j hj =>
        simp [MatchgateCore.opGates, MatchgateCore.house4Gates, MatchgateCore.house4Gates5,
          MatchgateCore.pAllGates5, MatchgateCore.liftGate5] at heq

theorem parityTreewidthSextupleWitness_not_isMatchgate :
    ¬ IsMatchgateFamily parityTreewidthSextupleWitness :=
  fun h => parityTreewidthSextupleWitness_not_matchgate 0 (h 0)

/-- Every symmetric operation begins with X or H on one of the first three wires. -/
private theorem sym_head {m : Nat} (hm : 6 ≤ m) (op : SymOp m) (restOps : List (SymOp m)) :
    (SymOp.gates op ++ SymSubspaceCore.opsGates restOps).head? = some (QGate.x ⟨0, by omega⟩) ∨
    (SymOp.gates op ++ SymSubspaceCore.opsGates restOps).head? = some (QGate.h ⟨0, by omega⟩) ∨
    (SymOp.gates op ++ SymSubspaceCore.opsGates restOps).head? = some (QGate.h ⟨1, by omega⟩) ∨
    (SymOp.gates op ++ SymSubspaceCore.opsGates restOps).head? = some (QGate.h ⟨2, by omega⟩) := by
  have hfr : ∃ a b c r', List.finRange m = a :: b :: c :: r' ∧
      a = ⟨0, by omega⟩ ∧ b = ⟨1, by omega⟩ ∧ c = ⟨2, by omega⟩ := by
    have hlen : (List.finRange m).length = m := List.length_finRange
    cases h0 : List.finRange m with
    | nil => simp [h0] at hlen <;> omega
    | cons a t1 =>
      cases t1 with
      | nil => simp [h0] at hlen <;> omega
      | cons b t2 =>
        cases t2 with
        | nil => simp [h0] at hlen <;> omega
        | cons c t3 =>
          have ha : a = ⟨0, by omega⟩ := by
            have hg := List.getElem_finRange (n := m) (i := 0) (by omega)
            simp only [h0, List.getElem_cons_zero] at hg; exact hg
          have hb : b = ⟨1, by omega⟩ := by
            have hg := List.getElem_finRange (n := m) (i := 1) (by omega)
            simp only [h0, List.getElem_cons_succ, List.getElem_cons_zero] at hg; exact hg
          have hc : c = ⟨2, by omega⟩ := by
            have hg := List.getElem_finRange (n := m) (i := 2) (by omega)
            simp only [h0, List.getElem_cons_succ, List.getElem_cons_zero] at hg; exact hg
          exact ⟨a, b, c, t3, rfl, ha, hb, hc⟩
  obtain ⟨a, b, c, r', hfr, rfl, rfl, rfl⟩ := hfr
  cases op with
  | symAllX => left; simp [SymOp.gates, hfr]
  | symAllZ => right; left; simp [SymOp.gates, hfr]
  | symAllH => right; left; simp [SymOp.gates, hfr]
  | symAllCZ =>
    have hp : ∃ restP, orderedPairs (List.finRange m) =
        (⟨0, by omega⟩, ⟨1, by omega⟩) :: restP := by
      rw [hfr]; exact ⟨_, rfl⟩
    obtain ⟨restP, hp⟩ := hp
    have hcz : ∀ (ps : List (Fin m × Fin m)) (hps : ∀ p ∈ ps, p.1 ≠ p.2),
        ps = (⟨0, by omega⟩, ⟨1, by omega⟩) :: restP →
        ((ps.attach.flatMap fun ⟨p, hp⟩ =>
          [QGate.h p.2, QGate.cnot p.1 p.2 (hps p hp), QGate.h p.2]) ++
          SymSubspaceCore.opsGates restOps).head? = some (QGate.h ⟨1, by omega⟩) := by
      rintro _ _ rfl; rfl
    right; right; left
    exact hcz _ (fun p hp => orderedPairs_mem_ne (List.nodup_finRange m) hp) hp
  | symAllCCZ =>
    have ht : ∃ restT, orderedTriples (List.finRange m) =
        (⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩) :: restT := by
      rw [hfr]; exact ⟨_, rfl⟩
    obtain ⟨restT, ht⟩ := ht
    have hccz : ∀ (ts : List (Fin m × Fin m × Fin m))
        (hps : ∀ p ∈ ts, p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2),
        ts = (⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩) :: restT →
        ((ts.attach.flatMap fun ⟨p, hp⟩ =>
          [QGate.h p.2.2, QGate.toffoli p.1 p.2.1 p.2.2 (hps p hp).1 (hps p hp).2,
            QGate.h p.2.2]) ++
          SymSubspaceCore.opsGates restOps).head? = some (QGate.h ⟨2, by omega⟩) := by
      rintro _ _ rfl; rfl
    right; right; right
    exact hccz _ (fun p hp => orderedTriples_mem_ne (List.nodup_finRange m) hp) ht

/-- Every circuit of the parity witness escapes the symmetric-subspace criterion. -/
theorem parityTreewidthSextupleWitness_not_symSubspace (n : Nat) :
    ¬ SymSubspaceCore.IsSymSubspaceCircuit (parityTreewidthSextupleWitness n) := by
  rintro ⟨ops, hgates, _⟩
  cases ops with
  | nil =>
    have hl := parityTreewidthSextupleWitness_gates_length n
    rw [hgates] at hl
    simp [SymSubspaceCore.opsGates] at hl
  | cons op restOps =>
    have hsym := sym_head (m := n + (n + 6)) (by omega) op restOps
    have hhead : (SymOp.gates op ++ SymSubspaceCore.opsGates restOps).head? =
        (parityTreewidthSextupleWitness n).gates.head? := by
      rw [hgates]
      rfl
    rw [hhead] at hsym
    rcases witness_prefix n with ⟨c, t, hct, rest, hr, _⟩ | ⟨rest, hr⟩
    · rw [hr] at hsym
      simp at hsym
    · rw [hr] at hsym
      simp [Fin.ext_iff] at hsym

theorem parityTreewidthSextupleWitness_not_isSymSubspace :
    ¬ IsSymSubspaceFamily parityTreewidthSextupleWitness :=
  fun h => parityTreewidthSextupleWitness_not_symSubspace 0 (h 0)

private theorem exc_reverse_head {m : Nat} :
    ∀ ops : List (ExcitationCore.ExcOp m),
      (ExcitationCore.opsGates ops).reverse = [] ∨
      ∃ g rest, (ExcitationCore.opsGates ops).reverse = g :: rest ∧
        ((∃ q, g = QGate.h q) ∨ (∃ a b h, g = QGate.cnot a b h)) := by
  intro ops
  induction ops with
  | nil => exact Or.inl rfl
  | cons op rest ih =>
    simp only [ExcitationCore.opsGates, List.reverse_append]
    rcases ih with h | ⟨g, r, h, hg⟩
    · rw [h, List.nil_append]
      cases op with
      | z q => exact Or.inr ⟨_, _, rfl, Or.inl ⟨q, rfl⟩⟩
      | cz a b hab => exact Or.inr ⟨_, _, rfl, Or.inl ⟨b, rfl⟩⟩
      | ccz a b c h1 h2 => exact Or.inr ⟨_, _, rfl, Or.inl ⟨c, rfl⟩⟩
      | swap a b hab => exact Or.inr ⟨_, _, rfl, Or.inr ⟨a, b, hab, rfl⟩⟩
      | h q => exact Or.inr ⟨_, _, rfl, Or.inl ⟨q, rfl⟩⟩
    · rw [h]
      exact Or.inr ⟨g, _, rfl, hg⟩

private theorem pairs_last (n k : Nat) :
    ∃ pre : List (QGate (n + (n + 6))),
      sextuplePairs n (k + 1) = pre ++ [sextupleToffoli n] := by
  induction k with
  | zero => exact ⟨[sextupleToffoli n], rfl⟩
  | succ k ih =>
    obtain ⟨pre, hp⟩ := ih
    refine ⟨sextupleToffoli n :: sextupleToffoli n :: pre, ?_⟩
    change sextupleToffoli n :: sextupleToffoli n :: sextuplePairs n (k + 1) = _
    rw [hp]
    rfl

/-- Every circuit ends in a Toffoli gate and therefore escapes the excitation criterion. -/
theorem parityTreewidthSextupleWitness_not_excitation (n : Nat) :
    ¬ ExcitationCore.IsExcitationCircuit (parityTreewidthSextupleWitness n) := by
  rintro ⟨ops, hgates, _⟩
  obtain ⟨pre, hp⟩ := pairs_last n (n + 1)
  have heq : ExcitationCore.opsGates ops =
      (parityGates n ++ parityGadget n ++ pre) ++ [sextupleToffoli n] := by
    rw [← hgates]
    change parityGates n ++ parityGadget n ++ sextuplePairs n (n + 1 + 1) = _
    rw [hp]
    simp only [List.append_assoc]
  have hr := exc_reverse_head ops
  rw [heq] at hr
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append] at hr
  rcases hr with hr | ⟨g, rest, hr, hg⟩
  · cases hr
  · cases hr
    rcases hg with ⟨_, h⟩ | ⟨_, _, _, h⟩ <;> cases h

theorem parityTreewidthSextupleWitness_not_isExcitation :
    ¬ IsExcitationFamily parityTreewidthSextupleWitness :=
  fun h => parityTreewidthSextupleWitness_not_excitation 0 (h 0)

private theorem hp_cons {m : Nat} (g : QGate m) (rest : List (QGate m)) (obs : PauliObs m) :
    heisenbergProp (g :: rest) obs =
      ((heisenbergStep g (heisenbergProp rest obs).1).1,
       (heisenbergProp rest obs).2 + (heisenbergStep g (heisenbergProp rest obs).1).2) := by
  simp only [heisenbergProp]

private theorem hp_append {m : Nat} (g1 g2 : List (QGate m)) (obs : PauliObs m) :
    heisenbergProp (g1 ++ g2) obs =
      ((heisenbergProp g1 (heisenbergProp g2 obs).1).1,
       (heisenbergProp g2 obs).2 + (heisenbergProp g1 (heisenbergProp g2 obs).1).2) := by
  induction g1 with
  | nil => simp [heisenbergProp]
  | cons g rest ih =>
    simp only [List.cons_append, hp_cons, ih]
    congr 1
    omega

private theorem hp_mono_append {m : Nat} (g1 g2 : List (QGate m)) (obs : PauliObs m) :
    (heisenbergProp g2 obs).2 ≤ (heisenbergProp (g1 ++ g2) obs).2 := by
  rw [hp_append]
  exact Nat.le_add_right _ _

private theorem pt_toffoli_step (n : Nat) (obs : PauliObs (n + (n + 6)))
    (hobs : ∃ term ∈ obs, term.2.z ⟨3, by omega⟩ = true) :
    (∃ term ∈ (heisenbergStep (sextupleToffoli n) obs).1, term.2.z ⟨3, by omega⟩ = true) ∧
      (heisenbergStep (sextupleToffoli n) obs).2 = 1 := by
  obtain ⟨term, ht, hz⟩ := hobs
  have h01 : (⟨0, by omega⟩ : Fin (n + (n + 6))) ≠ ⟨1, by omega⟩ := by intro h; cases h
  have h30 : (⟨3, by omega⟩ : Fin (n + (n + 6))) ≠ ⟨0, by omega⟩ := by intro h; cases h
  have h31 : (⟨3, by omega⟩ : Fin (n + (n + 6))) ≠ ⟨1, by omega⟩ := by intro h; cases h
  have hactive : isActiveToffoli (sextupleToffoli n) obs = true := by
    simp only [sextupleToffoli, isActiveToffoli, h01, decide_false, Bool.not_false, Bool.true_and]
    apply List.any_eq_true.mpr
    exact ⟨term, ht, by simp [toffoliCommutesPauli, hz]⟩
  unfold heisenbergStep
  simp only [hactive, ↓reduceIte]
  refine ⟨?_, trivial⟩
  have hdelta : ∀ xa xb zt : Bool, toffoliDelta xa xb zt ≠ [] := by
    intro xa xb zt
    cases xa <;> cases xb <;> cases zt <;> simp [toffoliDelta]
  let a : Fin (n + (n + 6)) := ⟨0, by omega⟩
  let b : Fin (n + (n + 6)) := ⟨1, by omega⟩
  let t : Fin (n + (n + 6)) := ⟨3, by omega⟩
  cases hd : toffoliDelta (term.2.x a) (term.2.x b) (term.2.z t) with
  | nil => exact False.elim (hdelta _ _ _ hd)
  | cons delta rest =>
    let r := applyToffoliDelta a b t term.2 delta
    refine ⟨(term.1 * r.1, r.2), ?_, ?_⟩
    · unfold conjObsGate
      apply List.mem_flatMap.mpr
      refine ⟨term, ht, ?_⟩
      apply List.mem_map.mpr
      refine ⟨r, ?_, rfl⟩
      change r ∈ conjGateBranch (.toffoli a b t _ _) term.2
      simp only [conjGateBranch]
      have hab : ¬ a = b := h01
      simp only [hab, ↓reduceIte, hd, List.map_cons]
      exact List.mem_cons_self
    · simp only [r, applyToffoliDelta]
      change (if t = a then _ else if t = b then _ else term.2.z t) = true
      have hta : ¬ t = a := h30
      have htb : ¬ t = b := h31
      simp only [hta, htb, ↓reduceIte]
      exact hz

private theorem pt_pairs_heisenberg (n k : Nat) :
    ∀ obs : PauliObs (n + (n + 6)),
      (∃ term ∈ obs, term.2.z ⟨3, by omega⟩ = true) →
      (heisenbergProp (sextuplePairs n k) obs).2 = 2 * k := by
  induction k with
  | zero => intro obs _; rfl
  | succ k ih =>
    intro obs hobs
    have hpres : ∀ j (o : PauliObs (n + (n + 6))),
        (∃ term ∈ o, term.2.z ⟨3, by omega⟩ = true) →
        ∃ term ∈ (heisenbergProp (sextuplePairs n j) o).1, term.2.z ⟨3, by omega⟩ = true := by
      intro j
      induction j with
      | zero => intro o ho; exact ho
      | succ j ihj =>
        intro o ho
        simp only [sextuplePairs, hp_cons]
        exact (pt_toffoli_step n _ (pt_toffoli_step n _ (ihj o ho)).1).1
    simp only [sextuplePairs, hp_cons]
    have h1 := pt_toffoli_step n _ (hpres k obs hobs)
    have h2 := pt_toffoli_step n _ h1.1
    rw [ih obs hobs, h1.2, h2.2]
    omega

/-- The parity witness has at least 2 * (n + 2) active Heisenberg splits. -/
theorem parityTreewidthSextupleWitness_heisenbergActiveSplits_ge (n : Nat) :
    2 * (n + 2) ≤ heisenbergActiveSplits (parityTreewidthSextupleWitness n) := by
  change 2 * (n + 2) ≤
    (heisenbergProp ((parityGates n ++ parityGadget n) ++ sextuplePairs n (n + 2))
      [(1, pauliZ ⟨3, by omega⟩)]).2
  have h := hp_mono_append (parityGates n ++ parityGadget n) (sextuplePairs n (n + 2))
    [(1, pauliZ ⟨3, by omega⟩)]
  rw [pt_pairs_heisenberg n (n + 2) _ ⟨(1, pauliZ ⟨3, by omega⟩), by simp, by simp [pauliZ]⟩] at h
  exact h

theorem parityTreewidthSextupleWitness_not_logHeisenbergSplit :
    ¬ LogHeisenbergSplit parityTreewidthSextupleWitness := by
  apply not_log_of_linear
  intro n
  have := parityTreewidthSextupleWitness_heisenbergActiveSplits_ge n
  omega

/-! ## 6. P-Uniformity -/

section UniformEmitter

open RM

private abbrev UR := RM.Regs 7
private abbrev US := RM.Stmt 7

private def ur (n c i : Nat) : UR := fun r =>
  if r.val = 0 then n else if r.val = 1 then c else if r.val = 2 then i else 0

private theorem ur_set1 (n c i v : Nat) : setR (ur n c i) 1 v = ur n v i := by
  funext r
  match r with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ => rfl

private theorem ur_set2 (n c i v : Nat) : setR (ur n c i) 2 v = ur n c v := by
  funext r
  match r with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ => rfl

private theorem ur_set4 (n c i : Nat) : setR (ur n c i) 4 0 = ur n c i := by
  funext r
  match r with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ => rfl

private def uAdd (r : Fin 8) : Nat → US
  | 0 => .skip
  | v + 1 => .seq (.inc r) (uAdd r v)

private theorem uAdd1_spec (n c i v p : Nat) :
    Runs [] (uAdd 1 v) (ur n c i) p (ur n (c + v) i) p v [] := by
  induction v generalizing c with
  | zero => simpa [uAdd] using Runs.skip (w := []) (ur n c i) p
  | succ v ih =>
    have h1 := Runs.inc (w := []) (1 : Fin 8) (ur n c i) p
    have hc : ur n c i 1 = c := rfl
    rw [hc, ur_set1] at h1
    have h2 := ih (c + 1)
    have he : c + 1 + v = c + (v + 1) := by omega
    rw [he] at h2
    exact ((h1.seq h2).mono (by omega)).out (by simp)

private theorem uAdd2_spec (n c i v p : Nat) :
    Runs [] (uAdd 2 v) (ur n c i) p (ur n c (i + v)) p v [] := by
  induction v generalizing i with
  | zero => simpa [uAdd] using Runs.skip (w := []) (ur n c i) p
  | succ v ih =>
    have h1 := Runs.inc (w := []) (2 : Fin 8) (ur n c i) p
    have hc : ur n c i 2 = i := rfl
    rw [hc, ur_set2] at h1
    have h2 := ih (i + 1)
    have he : i + 1 + v = i + (v + 1) := by omega
    rw [he] at h2
    exact ((h1.seq h2).mono (by omega)).out (by simp)

private def uEmitReg (r : Fin 8) : US :=
  .seq (emitNat r 4 5 6 7) (.emit .sep)

private theorem uEmitReg_spec (r : Fin 8) (h4 : r ≠ 4) (h7 : r ≠ 7) (n c i p : Nat) :
    Runs [] (uEmitReg r) (ur n c i) p (ur n c i) p
      (96 * ur n c i r + 9) (encodeNat (ur n c i r) ++ [.sep]) := by
  have h := emitNat_spec (w := []) r 4 5 6 7 h4 h7
    (by decide) (by decide) (by decide) (by decide) (ur n c i) p rfl rfl rfl
  rw [ur_set4] at h
  have hy : ur n c i 4 = 0 := rfl
  rw [hy] at h
  exact (h.seq (Runs.emit .sep _ p)).mono (by omega)

private def uConst (v : Nat) : US :=
  .seq (uAdd 2 v) (.seq (uEmitReg 2) (clear 2))

private theorem uConst_spec (n c v p : Nat) :
    Runs [] (uConst v) (ur n c 0) p (ur n c 0) p (103 * v + 11)
      (encodeNat v ++ [.sep]) := by
  have h1 := uAdd2_spec n c 0 v p
  simp only [Nat.zero_add] at h1
  have h2 := uEmitReg_spec 2 (by decide) (by decide) n c v p
  have h3 := clear_spec (w := []) (2 : Fin 8) (ur n c v) p
  rw [ur_set2] at h3
  have hv : ur n c v 2 = v := rfl
  rw [hv] at h2 h3
  exact ((h1.seq (h2.seq h3)).mono (by omega)).out (by simp)

/-- Fixed-wire instructions emitted by the witness generator. -/
private inductive UE where
  | x (a : Nat)
  | h (a : Nat)
  | t (a b c : Nat)

private def UE.enc : UE → List OutSym
  | .x a => .gX :: (encodeNat a ++ [.sep])
  | .h a => .gH :: (encodeNat a ++ [.sep])
  | .t a b c => .gToffoli :: ((encodeNat a ++ [.sep]) ++
      ((encodeNat b ++ [.sep]) ++ (encodeNat c ++ [.sep])))

private def UE.prog : UE → US
  | .x a => .seq (.emit .gX) (uConst a)
  | .h a => .seq (.emit .gH) (uConst a)
  | .t a b c => .seq (.emit .gToffoli) (.seq (uConst a) (.seq (uConst b) (uConst c)))

private def UE.cost : UE → Nat
  | .x a => 1 + (103 * a + 11)
  | .h a => 1 + (103 * a + 11)
  | .t a b c => 1 + ((103 * a + 11) + ((103 * b + 11) + (103 * c + 11)))

private def uListProg : List UE → US
  | [] => .skip
  | e :: es => .seq e.prog (uListProg es)

private def uListEnc : List UE → List OutSym
  | [] => []
  | e :: es => e.enc ++ uListEnc es

private def uListCost : List UE → Nat
  | [] => 0
  | e :: es => e.cost + uListCost es

private theorem uList_spec (es : List UE) (n c p : Nat) :
    Runs [] (uListProg es) (ur n c 0) p (ur n c 0) p (uListCost es) (uListEnc es) := by
  induction es with
  | nil => exact Runs.skip _ _
  | cons e es ih =>
    have he : Runs [] e.prog (ur n c 0) p (ur n c 0) p e.cost e.enc := by
      cases e with
      | x a =>
        exact ((Runs.emit (w := []) .gX _ p).seq (uConst_spec n c a p)).out (by simp [UE.enc])
      | h a =>
        exact ((Runs.emit (w := []) .gH _ p).seq (uConst_spec n c a p)).out (by simp [UE.enc])
      | t a b c' =>
        exact ((Runs.emit (w := []) .gToffoli _ p).seq
          ((uConst_spec n c a p).seq ((uConst_spec n c b p).seq (uConst_spec n c c' p)))).out
          (by simp [UE.enc])
    exact he.seq ih

private def uLoad (v : Nat) : US :=
  .seq (copy 0 1 3) (uAdd 1 v)

private theorem uLoad_spec (n v p : Nat) :
    Runs [] (uLoad v) (ur n 0 0) p (ur n (n + v) 0) p (15 * n + 4 + v) [] := by
  have h1 := copy_spec (w := []) (0 : Fin 8) 1 3 (by decide) (by decide) (by decide)
    (ur n 0 0) p rfl
  have h0 : ur n 0 0 0 = n := rfl
  have h1' : ur n 0 0 1 = 0 := rfl
  rw [h0, h1', Nat.zero_add, ur_set1] at h1
  exact ((h1.seq (uAdd1_spec n n 0 v p)).mono (by omega)).out (by simp)

private def uRepeat (es : List UE) : US :=
  .seq (uLoad 2) (.whileNZ 1 (.seq (.dec 1) (uListProg es)))

private def uRepeatEnc (es : List UE) : Nat → List OutSym
  | 0 => []
  | k + 1 => uListEnc es ++ uRepeatEnc es k

private theorem uRepeatLoop_spec (es : List UE) (n p : Nat) :
    ∀ k, Runs [] (.whileNZ 1 (.seq (.dec 1) (uListProg es)))
      (ur n k 0) p (ur n 0 0) p (k * (uListCost es + 6) + 2) (uRepeatEnc es k) := by
  intro k
  induction k with
  | zero => exact ⟨2, by simp, Exec.whileZ rfl⟩
  | succ k ih =>
    have hd := Runs.dec (w := []) (1 : Fin 8) (ur n (k + 1) 0) p
    have hc : ur n (k + 1) 0 1 = k + 1 := rfl
    rw [hc, Nat.add_sub_cancel, ur_set1] at hd
    have hb := hd.seq (uList_spec es n k p)
    obtain ⟨c1, hc1, e1⟩ := hb
    obtain ⟨c2, hc2, e2⟩ := ih
    refine ⟨c1 + c2 + 4, ?_, ?_⟩
    · rw [Nat.succ_mul]; omega
    · have hnz : ur n (k + 1) 0 1 ≠ 0 := by rw [hc]; omega
      simpa [uRepeatEnc] using Exec.whileS hnz e1 e2

private theorem uRepeat_spec (es : List UE) (n p : Nat) :
    Runs [] (uRepeat es) (ur n 0 0) p (ur n 0 0) p
      (15 * n + 6 + ((n + 2) * (uListCost es + 6) + 2)) (uRepeatEnc es (n + 2)) := by
  exact ((uLoad_spec n 2 p).seq (uRepeatLoop_spec es n p (n + 2))).out (by simp)

private def uHBody : US :=
  .seq (.emit .gH) (.seq (uEmitReg 2) (.seq (.inc 2) (.dec 1)))

private def uHLayer : US :=
  .seq (uLoad 2) (.seq (uAdd 2 4)
    (.seq (.whileNZ 1 uHBody) (clear 2)))

private def uHEnc (i : Nat) : Nat → List OutSym
  | 0 => []
  | k + 1 => (.gH :: (encodeNat i ++ [.sep])) ++ uHEnc (i + 1) k

private theorem uHLoop_spec (n p B : Nat) :
    ∀ k i, i + k ≤ B →
      Runs [] (.whileNZ 1 uHBody) (ur n k i) p (ur n 0 (i + k)) p
        (k * (96 * B + 17) + 2) (uHEnc i k) := by
  intro k
  induction k with
  | zero =>
    intro i _
    exact ⟨2, by simp, Exec.whileZ rfl⟩
  | succ k ih =>
    intro i hi
    have he := uEmitReg_spec 2 (by decide) (by decide) n (k + 1) i p
    have hinc := Runs.inc (w := []) (2 : Fin 8) (ur n (k + 1) i) p
    have hi2 : ur n (k + 1) i 2 = i := rfl
    rw [hi2, ur_set2] at hinc
    rw [hi2] at he
    have hd := Runs.dec (w := []) (1 : Fin 8) (ur n (k + 1) (i + 1)) p
    have hc : ur n (k + 1) (i + 1) 1 = k + 1 := rfl
    rw [hc, Nat.add_sub_cancel, ur_set1] at hd
    have hb := (Runs.emit (w := []) .gH (ur n (k + 1) i) p).seq (he.seq (hinc.seq hd))
    obtain ⟨c1, hc1, e1⟩ := hb
    obtain ⟨c2, hc2, e2⟩ := ih (i + 1) (by omega)
    have hidx : i + 1 + k = i + (k + 1) := by omega
    rw [hidx] at e2
    refine ⟨c1 + c2 + 4, ?_, ?_⟩
    · rw [Nat.succ_mul]; omega
    · have hnz : ur n (k + 1) i 1 ≠ 0 := by
        change k + 1 ≠ 0
        omega
      simpa [uHBody, uHEnc] using Exec.whileS hnz e1 e2

private theorem uHLayer_spec (n p : Nat) :
    Runs [] uHLayer (ur n 0 0) p (ur n 0 0) p
      (15 * n + 6 + (4 + (((n + 2) * (96 * (n + 6) + 17) + 2) + (6 * (n + 6) + 2))))
      (uHEnc 4 (n + 2)) := by
  have h1 := uLoad_spec n 2 p
  have h2 := uAdd2_spec n (n + 2) 0 4 p
  simp only [Nat.zero_add] at h2
  have h3 := uHLoop_spec n p (n + 6) (n + 2) 4 (by omega)
  have he : 4 + (n + 2) = n + 6 := by omega
  rw [he] at h3
  have h4 := clear_spec (w := []) (2 : Fin 8) (ur n 0 (n + 6)) p
  rw [ur_set2] at h4
  have hv : ur n 0 (n + 6) 2 = n + 6 := rfl
  rw [hv] at h4
  exact ((h1.seq (h2.seq (h3.seq h4))).mono (by omega)).out (by simp)

private def uThree : US :=
  .seq (.emit (.bit true)) (.seq (.emit (.bit true)) (.emit .sep))

private theorem uThree_spec (n c i p : Nat) :
    Runs [] uThree (ur n c i) p (ur n c i) p 3 (encodeNat 3 ++ [.sep]) := by
  have h := (Runs.emit (w := []) (.bit true) (ur n c i) p).seq
    ((Runs.emit (w := []) (.bit true) (ur n c i) p).seq
      (Runs.emit (w := []) .sep (ur n c i) p))
  exact h.out (by decide)

private def uCBody : US :=
  .seq (.emit .gCNOT) (.seq (uEmitReg 2) (.seq uThree (.seq (.inc 2) (.dec 1))))

private def uCLayer : US :=
  .seq (uLoad 0) (.seq (uAdd 2 6) (.seq (copy 0 2 3)
    (.seq (.whileNZ 1 uCBody) (clear 2))))

private def cnotEnc (i : Nat) : List OutSym :=
  .gCNOT :: (encodeNat i ++ .sep :: (encodeNat 3 ++ [.sep]))

private def uCEnc (i : Nat) : Nat → List OutSym
  | 0 => []
  | k + 1 => cnotEnc i ++ uCEnc (i + 1) k

private theorem uCLoop_spec (n p B : Nat) :
    ∀ k i, i + k ≤ B →
      Runs [] (.whileNZ 1 uCBody) (ur n k i) p (ur n 0 (i + k)) p
        (k * (96 * B + 20) + 2) (uCEnc i k) := by
  intro k
  induction k with
  | zero =>
    intro i _
    exact ⟨2, by simp, Exec.whileZ rfl⟩
  | succ k ih =>
    intro i hi
    have he := uEmitReg_spec 2 (by decide) (by decide) n (k + 1) i p
    have h3 := uThree_spec n (k + 1) i p
    have hinc := Runs.inc (w := []) (2 : Fin 8) (ur n (k + 1) i) p
    have hi2 : ur n (k + 1) i 2 = i := rfl
    rw [hi2, ur_set2] at hinc
    rw [hi2] at he
    have hd := Runs.dec (w := []) (1 : Fin 8) (ur n (k + 1) (i + 1)) p
    have hc : ur n (k + 1) (i + 1) 1 = k + 1 := rfl
    rw [hc, Nat.add_sub_cancel, ur_set1] at hd
    have hb := (Runs.emit (w := []) .gCNOT (ur n (k + 1) i) p).seq
      (he.seq (h3.seq (hinc.seq hd)))
    obtain ⟨c1, hc1, e1⟩ := hb
    obtain ⟨c2, hc2, e2⟩ := ih (i + 1) (by omega)
    have hidx : i + 1 + k = i + (k + 1) := by omega
    rw [hidx] at e2
    refine ⟨c1 + c2 + 4, ?_, ?_⟩
    · rw [Nat.succ_mul]; omega
    · have hnz : ur n (k + 1) i 1 ≠ 0 := by
        change k + 1 ≠ 0
        omega
      simpa [uCBody, uCEnc, cnotEnc, List.append_assoc] using Exec.whileS hnz e1 e2

private def uCCost (n : Nat) : Nat :=
  15 * n + 4 + 0 + (6 + ((15 * n + 4) +
    ((n * (96 * (2 * n + 6) + 20) + 2) + (6 * (2 * n + 6) + 2))))

private theorem uCLayer_spec (n p : Nat) :
    Runs [] uCLayer (ur n 0 0) p (ur n 0 0) p (uCCost n) (uCEnc (n + 6) n) := by
  have h1 := uLoad_spec n 0 p
  simp only [Nat.add_zero] at h1
  have h2 := uAdd2_spec n n 0 6 p
  simp only [Nat.zero_add] at h2
  have hc := copy_spec (w := []) (0 : Fin 8) 2 3 (by decide) (by decide) (by decide)
    (ur n n 6) p rfl
  have h0 : ur n n 6 0 = n := rfl
  have h2' : ur n n 6 2 = 6 := rfl
  rw [h0, h2', ur_set2] at hc
  have he6 : 6 + n = n + 6 := by omega
  rw [he6] at hc
  have h3 := uCLoop_spec n p (2 * n + 6) n (n + 6) (by omega)
  have he : n + 6 + n = 2 * n + 6 := by omega
  rw [he] at h3
  have h4 := clear_spec (w := []) (2 : Fin 8) (ur n 0 (2 * n + 6)) p
  rw [ur_set2] at h4
  have hv : ur n 0 (2 * n + 6) 2 = 2 * n + 6 := rfl
  rw [hv] at h4
  exact ((h1.seq (h2.seq (hc.seq (h3.seq h4)))).mono (by unfold uCCost; omega)).out (by simp)

private theorem uCEnc_eq (n : Nat) :
    uCEnc (n + 6) n = encodeQuantumGates (parityGates n) := by
  have aux : ∀ (l : List (Fin n)) (start : Nat),
      (∀ j (hj : j < l.length), (l[j]).val = start + j) →
      uCEnc (n + 6 + start) l.length = encodeQuantumGates (l.map (parityCNOT n)) := by
    intro l
    induction l with
    | nil => intro start _; rfl
    | cons a rest ih =>
      intro start h
      have ha : a.val = start := by have h0 := h 0 (by simp); simpa using h0
      have hr : ∀ j (hj : j < rest.length), rest[j].val = start + 1 + j := by
        intro j hj
        have := h (j + 1) (by simp; omega)
        simp only [List.getElem_cons_succ] at this
        omega
      simp only [List.length_cons, uCEnc, List.map_cons, encodeQuantumGates]
      rw [show n + 6 + start + 1 = n + 6 + (start + 1) by omega, ih (start + 1) hr]
      simp [cnotEnc, encodeQuantumGate, parityCNOT, inputWire, ha]
  simpa [parityGates] using aux (List.finRange n) 0 (by intro j hj; simp)

private def uMid : List UE := [.h 0, .h 1, .t 0 1 2]
private def uPair : List UE := [.t 0 1 3, .t 0 1 3]

private def uHeader : US :=
  .seq (uLoad 6) (.seq (uEmitReg 1) (.seq (clear 1) (uConst 3)))

private theorem uHeader_spec (n p : Nat) :
    Runs [] uHeader (ur n 0 0) p (ur n 0 0) p
      (15 * n + 4 + 6 + ((96 * (n + 6) + 9) + ((6 * (n + 6) + 2) + (103 * 3 + 11))))
      (encodeHeader (n + 6) 3) := by
  have h1 := uLoad_spec n 6 p
  have h2 := uEmitReg_spec 1 (by decide) (by decide) n (n + 6) 0 p
  have h3 := clear_spec (w := []) (1 : Fin 8) (ur n (n + 6) 0) p
  rw [ur_set1] at h3
  have h4 := uConst_spec n 0 3 p
  have hv : ur n (n + 6) 0 1 = n + 6 := rfl
  rw [hv] at h2 h3
  exact (h1.seq (h2.seq (h3.seq h4))).out (by simp [encodeHeader, List.append_assoc])

private def uProgram : US :=
  .seq uHeader (.seq uCLayer (.seq uHLayer (.seq (uRepeat uMid) (.seq uHLayer
    (uRepeat uPair)))))

private theorem enc_append {m : Nat} (g1 g2 : List (QGate m)) :
    encodeQuantumGates (g1 ++ g2) = encodeQuantumGates g1 ++ encodeQuantumGates g2 := by
  induction g1 with
  | nil => rfl
  | cons g rest ih => simp [encodeQuantumGates, ih, List.append_assoc]

private theorem uHEnc_eq (m : Nat) :
    ∀ k i (h : i + k ≤ m),
      uHEnc i k = encodeQuantumGates
        ((List.finRange k).map fun j : Fin k => (QGate.h ⟨i + j.val, by omega⟩ : QGate m)) := by
  intro k
  induction k with
  | zero => intro i h; simp [uHEnc, encodeQuantumGates]
  | succ k ih =>
    intro i h
    rw [List.finRange_succ]
    simp only [List.map_cons, List.map_map, uHEnc, encodeQuantumGates]
    rw [ih (i + 1) (by omega)]
    congr 1
    congr 1
    apply List.map_congr_left
    intro j _
    simp only [Function.comp_apply, Fin.val_succ]
    congr 1
    apply Fin.ext
    dsimp
    omega

private theorem uMid_eq (n k : Nat) :
    uRepeatEnc uMid k = encodeQuantumGates
      (cutwidthWitnessBlock (m := n + (n + 6)) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
        (by intro h; cases h) (by intro h; cases h) k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [uRepeatEnc, ih]
    simp [uMid, uListEnc, UE.enc, cutwidthWitnessBlock,
      encodeQuantumGates, encodeQuantumGate, List.append_assoc]

private theorem uPair_eq (n k : Nat) :
    uRepeatEnc uPair k = encodeQuantumGates (sextuplePairs n k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [uRepeatEnc, ih]
    simp [uPair, uListEnc, UE.enc, sextuplePairs, sextupleToffoli,
      encodeQuantumGates, encodeQuantumGate, List.append_assoc]

private def uCost (n : Nat) : Nat := 40000 * (n + 1) ^ 2

private theorem uCost_bound (n : Nat) :
    (15 * n + 4 + 6 + ((96 * (n + 6) + 9) + ((6 * (n + 6) + 2) + (103 * 3 + 11)))) +
    (uCCost n +
    ((15 * n + 6 + (4 + (((n + 2) * (96 * (n + 6) + 17) + 2) + (6 * (n + 6) + 2)))) +
    ((15 * n + 6 + ((n + 2) * (uListCost uMid + 6) + 2)) +
    ((15 * n + 6 + (4 + (((n + 2) * (96 * (n + 6) + 17) + 2) + (6 * (n + 6) + 2)))) +
    (15 * n + 6 + ((n + 2) * (uListCost uPair + 6) + 2))))))
    ≤ uCost n := by
  have hm : uListCost uMid = 470 := by decide
  have hp : uListCost uPair = 892 := by decide
  rw [hm, hp]
  have h1 : (n + 2) * (96 * (n + 6) + 17) ≤ (2 * (n + 1)) * (593 * (n + 1)) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h2 : (n + 2) * (470 + 6) ≤ (2 * (n + 1)) * 476 := Nat.mul_le_mul_right _ (by omega)
  have h3 : (n + 2) * (892 + 6) ≤ (2 * (n + 1)) * 898 := Nat.mul_le_mul_right _ (by omega)
  have h4 : n * (96 * (2 * n + 6) + 20) ≤ (n + 1) * (596 * (n + 1)) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hs : n + 1 ≤ (n + 1) ^ 2 := by
    rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
  have he : (2 * (n + 1)) * (593 * (n + 1)) = 1186 * (n + 1) ^ 2 := by
    rw [Nat.pow_two]
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  have he4 : (n + 1) * (596 * (n + 1)) = 596 * (n + 1) ^ 2 := by
    rw [Nat.pow_two]
    simp only [Nat.mul_assoc, Nat.mul_comm]
  unfold uCost uCCost
  omega

/-- The parity witness is generated by a polynomial-time register machine. -/
theorem parityTreewidthSextupleWitness_pUniform :
    PUniformQuantum parityTreewidthSextupleWitness := by
  unfold PUniformQuantum
  refine Stage4.PolySize.polyTime_of_rm uProgram
    (fun n => encodeQuantumCircuit (parityTreewidthSextupleWitness n))
    uCost ⟨40000, 2, fun _ => Nat.le_refl _⟩ ?_
  intro n
  have hall := (uHeader_spec n 0).seq ((uCLayer_spec n 0).seq ((uHLayer_spec n 0).seq
    ((uRepeat_spec uMid n 0).seq ((uHLayer_spec n 0).seq (uRepeat_spec uPair n 0)))))
  obtain ⟨c, hc, he⟩ := hall.mono (uCost_bound n)
  have hinit : RM.regs0 7 n = ur n 0 0 := by
    funext r
    match r with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ => rfl
  refine ⟨ur n 0 0, 0, c, hc, ?_⟩
  rw [hinit]
  have hphase : uHEnc 4 (n + 2) = encodeQuantumGates (twPhaseGates n) :=
    uHEnc_eq (n + (n + 6)) (n + 2) 4 (by omega)
  have henc : encodeQuantumCircuit (parityTreewidthSextupleWitness n) =
      encodeHeader (n + 6) 3 ++
      (encodeQuantumGates (parityGates n) ++
      (encodeQuantumGates (twPhaseGates n) ++
      (encodeQuantumGates (parityMid n) ++
      (encodeQuantumGates (twPhaseGates n) ++
      encodeQuantumGates (sextuplePairs n (n + 2)))))) := by
    change encodeHeader (n + 6) 3 ++
      encodeQuantumGates (parityGates n ++ (twPhaseGates n ++ parityMid n ++ twPhaseGates n) ++
        sextuplePairs n (n + 2)) = _
    simp only [enc_append, List.append_assoc]
  rw [henc]
  have hmid : uRepeatEnc uMid (n + 2) = encodeQuantumGates (parityMid n) := uMid_eq n (n + 2)
  rw [hphase, hmid, uPair_eq, uCEnc_eq] at he
  exact he

end UniformEmitter

/-! ## 7. Combined Non-Trivial Sextuple Separation -/

/-- The parity language belongs to uniform polynomial time. -/
theorem parityLang_in_uniformP : UniformP ParityLang :=
  sevenPillar_in_uniformP parityTreewidthSextupleWitness_pUniform
    parityTreewidthSextupleWitness_polySize.1 parityTreewidthSextupleWitness_polySize.2
    parityTreewidthSextupleWitness_decides
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      parityTreewidthSextupleWitness_logTreewidth))))))

/-- **Non-trivial sextuple separation:** a P-uniform polynomial-size family of treewidth at
    most 4 decides odd parity with zero error and escapes the other six simulation criteria. -/
theorem parityTreewidthSextupleWitness_sextuple_separation :
    (∀ n : Nat, n ≥ 1 → ∃ x y : List Bool,
      x.length = n ∧ y.length = n ∧ ParityLang x ∧ ¬ ParityLang y) ∧
    (∀ (x : List Bool) (i : Nat) (hi : i < x.length),
      ParityLang (x.set i (!x[i])) ↔ ¬ ParityLang x) ∧
    PUniformQuantum parityTreewidthSextupleWitness ∧
    PolyBounded (fun n => (parityTreewidthSextupleWitness n).ancillas) ∧
    PolyBounded (fun n => (parityTreewidthSextupleWitness n).gates.length) ∧
    DecidesQuantum parityTreewidthSextupleWitness ParityLang ∧
    (∀ x : List Bool,
      (ParityLang x →
        acceptWeight (runQuantum (parityTreewidthSextupleWitness x.length) (Bits.ofList x))
          (parityTreewidthSextupleWitness x.length).output =
        2 ^ (runQuantum (parityTreewidthSextupleWitness x.length) (Bits.ofList x)).hadamards) ∧
      (¬ ParityLang x →
        acceptWeight (runQuantum (parityTreewidthSextupleWitness x.length) (Bits.ofList x))
          (parityTreewidthSextupleWitness x.length).output = 0)) ∧
    LogTreewidth parityTreewidthSextupleWitness ∧
    (∀ n, treewidth (parityTreewidthSextupleWitness n) ≤ 4) ∧
    ¬ LogStabSplit parityTreewidthSextupleWitness ∧
    ¬ LogCutwidth parityTreewidthSextupleWitness ∧
    ¬ IsMatchgateFamily parityTreewidthSextupleWitness ∧
    ¬ IsSymSubspaceFamily parityTreewidthSextupleWitness ∧
    ¬ LogHeisenbergSplit parityTreewidthSextupleWitness ∧
    ¬ IsExcitationFamily parityTreewidthSextupleWitness ∧
    InAnySevenPillar parityTreewidthSextupleWitness ∧
    UniformP ParityLang :=
  ⟨parityLang_nonconstant,
   parityLang_full_sensitivity,
   parityTreewidthSextupleWitness_pUniform,
   parityTreewidthSextupleWitness_polySize.1,
   parityTreewidthSextupleWitness_polySize.2,
   parityTreewidthSextupleWitness_decides,
   parityTreewidthSextupleWitness_exact,
   parityTreewidthSextupleWitness_logTreewidth,
   parityTreewidthSextupleWitness_treewidth_le,
   parityTreewidthSextupleWitness_not_logStabSplit,
   parityTreewidthSextupleWitness_not_logCutwidth,
   parityTreewidthSextupleWitness_not_isMatchgate,
   parityTreewidthSextupleWitness_not_isSymSubspace,
   parityTreewidthSextupleWitness_not_logHeisenbergSplit,
   parityTreewidthSextupleWitness_not_isExcitation,
   Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
     parityTreewidthSextupleWitness_logTreewidth))))),
   parityLang_in_uniformP⟩

/-- There exists a language that is nonconstant at every positive input length, together with
    a P-uniform logarithmic-treewidth family deciding it while escaping all six other pillars. -/
theorem nonTrivial_sextuple_separation_exists :
    ∃ (L : Language) (f : QuantumFamily),
      (∀ n ≥ 1, (∃ x, x.length = n ∧ L x) ∧ (∃ y, y.length = n ∧ ¬ L y)) ∧
      (∀ (x : List Bool) (i : Nat) (hi : i < x.length), L (x.set i (!x[i])) ↔ ¬ L x) ∧
      PUniformQuantum f ∧
      PolyBounded (fun n => (f n).ancillas) ∧
      PolyBounded (fun n => (f n).gates.length) ∧
      DecidesQuantum f L ∧
      LogTreewidth f ∧
      ¬ LogStabSplit f ∧
      ¬ LogCutwidth f ∧
      ¬ IsMatchgateFamily f ∧
      ¬ IsSymSubspaceFamily f ∧
      ¬ LogHeisenbergSplit f ∧
      ¬ IsExcitationFamily f ∧
      InAnySevenPillar f ∧
      UniformP L := by
  refine ⟨ParityLang, parityTreewidthSextupleWitness, ?_,
    parityLang_full_sensitivity,
    parityTreewidthSextupleWitness_pUniform,
    parityTreewidthSextupleWitness_polySize.1,
    parityTreewidthSextupleWitness_polySize.2,
    parityTreewidthSextupleWitness_decides,
    parityTreewidthSextupleWitness_logTreewidth,
    parityTreewidthSextupleWitness_not_logStabSplit,
    parityTreewidthSextupleWitness_not_logCutwidth,
    parityTreewidthSextupleWitness_not_isMatchgate,
    parityTreewidthSextupleWitness_not_isSymSubspace,
    parityTreewidthSextupleWitness_not_logHeisenbergSplit,
    parityTreewidthSextupleWitness_not_isExcitation,
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      parityTreewidthSextupleWitness_logTreewidth))))),
    parityLang_in_uniformP⟩
  intro n hn
  obtain ⟨x, y, hx, hy, hpx, hpy⟩ := parityLang_nonconstant n hn
  exact ⟨⟨x, hx, hpx⟩, ⟨y, hy, hpy⟩⟩


end NonTrivialWitnesses
end PvsBQP
