import PropBasisCore

/-!
# Exact Non-Adjacent Commuting Self-Inverse Cancellation (`cancelCommuting`) & Composed Normalizer

Generalizes adjacent self-inverse cancellation (`cancelAdjT`) to non-adjacent
commuting cancellation on `QuantumCircuit n`:

- Defines the exact decidable commutation predicate `gatesCommute g1 g2`:
  - Two Hadamards always commute (equal wires trivially; distinct wires by
    independent single-qubit action).
  - A Hadamard `H q` commutes with a classical gate `g` iff `¬ gateTouches g q`.
  - Two classical gates (`X`, `CNOT`, `Toffoli`) commute iff neither gate's target
    is a control of the other (sharing the same target wire is allowed since XOR
    flips commute).
- Proves `applyQGate_commute`.
- Defines `cancelCommutingGates` / `cancelCommuting`: when processing gate `g`
  after surviving gates `acc`, scans backward through `acc`, skipping gates that
  commute with `g`, cancelling `g` against the first matching `sameQGate g' g`,
  and stopping at the first non-commuting gate.
- Proves exact state, acceptance-weight, acceptance/rejection, and decision
  preservation, gate-length monotonicity, and defines the composed normalizers
  `reduceCommuteBasisHT` and `normalizeConeCommute`.
-/

namespace PvsBQP
namespace CommuteCancelCore

open PvsBQP.SparseHadamardAttack
open PvsBQP.InterferenceAttack
open PvsBQP.FinalInterferenceAttack
open PvsBQP.PropBasisCore

/-! ## 1. Commutation Predicate & Exact Semantic Commutation -/

/-- Exact decidable commutation predicate for two quantum gates. -/
def gatesCommute {m : Nat} (g1 g2 : QGate m) : Bool :=
  match g1, g2 with
  | .h _, .h _ => true
  | .h q1, g2 => !gateTouches g2 q1
  | g1, .h q2 => !gateTouches g1 q2
  | .x _, .x _ => true
  | .x t1, .cnot c2 _ _ => decide (t1 ≠ c2)
  | .x t1, .toffoli c2a c2b _ _ _ => decide (t1 ≠ c2a ∧ t1 ≠ c2b)
  | .cnot c1 _ _, .x t2 => decide (t2 ≠ c1)
  | .cnot c1 t1 _, .cnot c2 t2 _ => decide (t1 ≠ c2 ∧ t2 ≠ c1)
  | .cnot c1 t1 _, .toffoli c2a c2b t2 _ _ =>
      decide (t1 ≠ c2a ∧ t1 ≠ c2b ∧ t2 ≠ c1)
  | .toffoli c1a c1b _ _ _, .x t2 => decide (t2 ≠ c1a ∧ t2 ≠ c1b)
  | .toffoli c1a c1b t1 _ _, .cnot c2 t2 _ =>
      decide (t1 ≠ c2 ∧ t2 ≠ c1a ∧ t2 ≠ c1b)
  | .toffoli c1a c1b t1 _ _, .toffoli c2a c2b t2 _ _ =>
      decide (t1 ≠ c2a ∧ t1 ≠ c2b ∧ t2 ≠ c1a ∧ t2 ≠ c1b)

theorem gatesCommute_symm {m : Nat} (g1 g2 : QGate m) :
    gatesCommute g1 g2 = gatesCommute g2 g1 := by
  cases g1 <;> cases g2 <;> simp [gatesCommute, and_comm, and_left_comm, and_assoc]

private theorem bits_flip_comm {m : Nat} (bs : Bits m) (i j : Fin m) :
    (bs.flip i).flip j = (bs.flip j).flip i := by
  by_cases h : i = j
  · subst h; rfl
  · unfold Bits.flip
    rw [Bits.get_set_ne bs h, Bits.get_set_ne bs (Ne.symm h), Bits.set_set_ne bs h]

/-- Basis-state action of a classical gate (`X`, `CNOT`, `Toffoli`); identity on `H`. -/
private def classMap {m : Nat} : QGate m → Bits m → Bits m
  | .x t, bs => bs.flip t
  | .cnot c t _, bs => if bs.get c then bs.flip t else bs
  | .toffoli a b t _ _, bs => if bs.get a && bs.get b then bs.flip t else bs
  | .h _, bs => bs

private theorem applyQGate_classical {m : Nat} (g : QGate m)
    (hnotH : ∀ q, g ≠ .h q) (st : QState m) :
    applyQGate g st = { amp := fun bs => st.amp (classMap g bs), hadamards := st.hadamards } := by
  cases g with
  | x t => rfl
  | cnot c t _ =>
    simp only [applyQGate, classMap]; congr 1; funext bs; split <;> rfl
  | toffoli a b t _ _ =>
    simp only [applyQGate, classMap]; congr 1; funext bs; split <;> rfl
  | h q => exact False.elim (hnotH q rfl)

private theorem classMap_get_untouched {m : Nat} (g : QGate m) (q : Fin m)
    (ht : gateTouches g q = false) (bs : Bits m) :
    (classMap g bs).get q = bs.get q := by
  cases g with
  | x t =>
    simp only [gateTouches, decide_eq_false_iff_not] at ht
    exact Bits.get_flip_ne bs (Ne.symm ht)
  | cnot c t _ =>
    simp only [gateTouches, Bool.or_eq_false_iff, decide_eq_false_iff_not] at ht
    dsimp [classMap]
    split
    · exact Bits.get_flip_ne bs (Ne.symm ht.2)
    · rfl
  | toffoli a b t _ _ =>
    simp only [gateTouches, Bool.or_eq_false_iff, decide_eq_false_iff_not] at ht
    dsimp [classMap]
    split
    · exact Bits.get_flip_ne bs (Ne.symm ht.2)
    · rfl
  | h _ => rfl

private theorem classMap_set_untouched {m : Nat} (g : QGate m) (q : Fin m)
    (ht : gateTouches g q = false) (bs : Bits m) (v : Bool) :
    (classMap g bs).set q v = classMap g (bs.set q v) := by
  cases g with
  | x t =>
    simp only [gateTouches, decide_eq_false_iff_not] at ht
    exact Bits.flip_set_ne bs (Ne.symm ht) v
  | cnot c t _ =>
    simp only [gateTouches, Bool.or_eq_false_iff, decide_eq_false_iff_not] at ht
    dsimp [classMap]
    rw [Bits.get_set_ne bs ht.1 v]
    split
    · exact Bits.flip_set_ne bs (Ne.symm ht.2) v
    · rfl
  | toffoli a b t _ _ =>
    simp only [gateTouches, Bool.or_eq_false_iff, decide_eq_false_iff_not] at ht
    dsimp [classMap]
    rw [Bits.get_set_ne bs ht.1.1 v, Bits.get_set_ne bs ht.1.2 v]
    split
    · exact Bits.flip_set_ne bs (Ne.symm ht.2) v
    · rfl
  | h _ => rfl

private theorem applyQGate_h_commute_classical {m : Nat} (q : Fin m) (g : QGate m)
    (hnotH : ∀ w, g ≠ .h w) (ht : gateTouches g q = false) (st : QState m) :
    applyQGate g (applyQGate (.h q) st) = applyQGate (.h q) (applyQGate g st) := by
  rw [applyQGate_classical g hnotH, applyQGate_classical g hnotH]
  simp only [applyQGate]
  congr 1
  funext bs
  rw [classMap_get_untouched g q ht bs,
      classMap_set_untouched g q ht bs false,
      classMap_set_untouched g q ht bs true]

private theorem applyQGate_h_h_commute {m : Nat} (q1 q2 : Fin m) (st : QState m) :
    applyQGate (.h q2) (applyQGate (.h q1) st) = applyQGate (.h q1) (applyQGate (.h q2) st) := by
  by_cases hq : q1 = q2
  · subst hq; rfl
  · simp only [applyQGate]
    congr 1
    funext bs
    rw [Bits.get_set_ne bs hq false, Bits.get_set_ne bs hq true,
        Bits.get_set_ne bs (Ne.symm hq) false, Bits.get_set_ne bs (Ne.symm hq) true,
        Bits.set_set_ne bs hq false false, Bits.set_set_ne bs hq false true,
        Bits.set_set_ne bs hq true false, Bits.set_set_ne bs hq true true]
    cases bs.get q1 <;> cases bs.get q2 <;> simp <;> omega

private theorem classMap_commute {m : Nat} (g1 g2 : QGate m)
    (hnotH1 : ∀ w, g1 ≠ .h w) (hnotH2 : ∀ w, g2 ≠ .h w)
    (h : gatesCommute g1 g2 = true) (bs : Bits m) :
    classMap g1 (classMap g2 bs) = classMap g2 (classMap g1 bs) := by
  cases g1 with
  | h q => exact False.elim (hnotH1 q rfl)
  | x t1 =>
    cases g2 with
    | h q => exact False.elim (hnotH2 q rfl)
    | x t2 =>
      exact bits_flip_comm bs t2 t1
    | cnot c2 t2 _ =>
      simp only [gatesCommute, decide_eq_true_eq] at h
      dsimp [classMap]
      rw [Bits.get_flip_ne bs h]
      split
      · exact bits_flip_comm bs t2 t1
      · rfl
    | toffoli c2a c2b t2 _ _ =>
      simp only [gatesCommute, decide_eq_true_eq] at h
      dsimp [classMap]
      rw [Bits.get_flip_ne bs h.1, Bits.get_flip_ne bs h.2]
      split
      · exact bits_flip_comm bs t2 t1
      · rfl
  | cnot c1 t1 _ =>
    cases g2 with
    | h q => exact False.elim (hnotH2 q rfl)
    | x t2 =>
      simp only [gatesCommute, decide_eq_true_eq] at h
      dsimp [classMap]
      rw [Bits.get_flip_ne bs h]
      split
      · exact bits_flip_comm bs t2 t1
      · rfl
    | cnot c2 t2 _ =>
      simp only [gatesCommute, decide_eq_true_eq] at h
      dsimp [classMap]
      by_cases hc1 : bs.get c1 = true <;> by_cases hc2 : bs.get c2 = true
      · simp [hc1, hc2, Bits.get_flip_ne bs h.1, Bits.get_flip_ne bs h.2,
              bits_flip_comm bs t2 t1]
      · simp [hc1, hc2, Bits.get_flip_ne bs h.1]
      · simp [hc1, hc2, Bits.get_flip_ne bs h.2]
      · simp [hc1, hc2]
    | toffoli c2a c2b t2 _ _ =>
      simp only [gatesCommute, decide_eq_true_eq] at h
      dsimp [classMap]
      by_cases hc1 : bs.get c1 = true <;> by_cases hc2 : (bs.get c2a && bs.get c2b) = true
      · simp [hc1, hc2, Bits.get_flip_ne bs h.1, Bits.get_flip_ne bs h.2.1,
              Bits.get_flip_ne bs h.2.2, bits_flip_comm bs t2 t1]
      · simp [hc1, hc2, Bits.get_flip_ne bs h.1, Bits.get_flip_ne bs h.2.1]
      · simp [hc1, hc2, Bits.get_flip_ne bs h.2.2]
      · simp [hc1, hc2]
  | toffoli c1a c1b t1 _ _ =>
    cases g2 with
    | h q => exact False.elim (hnotH2 q rfl)
    | x t2 =>
      simp only [gatesCommute, decide_eq_true_eq] at h
      dsimp [classMap]
      rw [Bits.get_flip_ne bs h.1, Bits.get_flip_ne bs h.2]
      split
      · exact bits_flip_comm bs t2 t1
      · rfl
    | cnot c2 t2 _ =>
      simp only [gatesCommute, decide_eq_true_eq] at h
      dsimp [classMap]
      by_cases hc1 : (bs.get c1a && bs.get c1b) = true <;> by_cases hc2 : bs.get c2 = true
      · simp [hc1, hc2, Bits.get_flip_ne bs h.1, Bits.get_flip_ne bs h.2.1,
              Bits.get_flip_ne bs h.2.2, bits_flip_comm bs t2 t1]
      · simp [hc1, hc2, Bits.get_flip_ne bs h.1]
      · simp [hc1, hc2, Bits.get_flip_ne bs h.2.1, Bits.get_flip_ne bs h.2.2]
      · simp [hc1, hc2]
    | toffoli c2a c2b t2 _ _ =>
      simp only [gatesCommute, decide_eq_true_eq] at h
      dsimp [classMap]
      by_cases hc1 : (bs.get c1a && bs.get c1b) = true <;>
        by_cases hc2 : (bs.get c2a && bs.get c2b) = true
      · simp [hc1, hc2, Bits.get_flip_ne bs h.1, Bits.get_flip_ne bs h.2.1,
              Bits.get_flip_ne bs h.2.2.1, Bits.get_flip_ne bs h.2.2.2,
              bits_flip_comm bs t2 t1]
      · simp [hc1, hc2, Bits.get_flip_ne bs h.1, Bits.get_flip_ne bs h.2.1]
      · simp [hc1, hc2, Bits.get_flip_ne bs h.2.2.1, Bits.get_flip_ne bs h.2.2.2]
      · simp [hc1, hc2]

private theorem applyQGate_commute_classical {m : Nat} (g1 g2 : QGate m)
    (hnotH1 : ∀ w, g1 ≠ .h w) (hnotH2 : ∀ w, g2 ≠ .h w)
    (h : gatesCommute g1 g2 = true) (st : QState m) :
    applyQGate g2 (applyQGate g1 st) = applyQGate g1 (applyQGate g2 st) := by
  rw [applyQGate_classical g1 hnotH1, applyQGate_classical g2 hnotH2,
      applyQGate_classical g2 hnotH2, applyQGate_classical g1 hnotH1]
  congr 1; funext bs
  exact congrArg st.amp (classMap_commute g1 g2 hnotH1 hnotH2 h bs)

/-- **EXACT GATE COMMUTATION (PROVED).**
    Whenever `gatesCommute g1 g2 = true`, `applyQGate g1` and `applyQGate g2` commute
    on every quantum state `st`. -/
theorem applyQGate_commute {m : Nat} (g1 g2 : QGate m)
    (h : gatesCommute g1 g2 = true) (st : QState m) :
    applyQGate g2 (applyQGate g1 st) = applyQGate g1 (applyQGate g2 st) := by
  cases g1 with
  | h q1 =>
    cases g2 with
    | h q2 => exact applyQGate_h_h_commute q1 q2 st
    | x t2 =>
      simp only [gatesCommute, Bool.not_eq_true'] at h
      exact applyQGate_h_commute_classical q1 (.x t2) (by intro w hw; cases hw) h st
    | cnot c2 t2 hc2 =>
      simp only [gatesCommute, Bool.not_eq_true'] at h
      exact applyQGate_h_commute_classical q1 (.cnot c2 t2 hc2) (by intro w hw; cases hw) h st
    | toffoli a2 b2 t2 ha2 hb2 =>
      simp only [gatesCommute, Bool.not_eq_true'] at h
      exact applyQGate_h_commute_classical q1 (.toffoli a2 b2 t2 ha2 hb2)
        (by intro w hw; cases hw) h st
  | x t1 =>
    cases g2 with
    | h q2 =>
      simp only [gatesCommute, Bool.not_eq_true'] at h
      exact (applyQGate_h_commute_classical q2 (.x t1) (by intro w hw; cases hw) h st).symm
    | x t2 =>
      exact applyQGate_commute_classical _ _ (by intro w hw; cases hw) (by intro w hw; cases hw) h st
    | cnot c2 t2 hc2 =>
      exact applyQGate_commute_classical _ _ (by intro w hw; cases hw) (by intro w hw; cases hw) h st
    | toffoli a2 b2 t2 ha2 hb2 =>
      exact applyQGate_commute_classical _ _ (by intro w hw; cases hw) (by intro w hw; cases hw) h st
  | cnot c1 t1 hc1 =>
    cases g2 with
    | h q2 =>
      simp only [gatesCommute, Bool.not_eq_true'] at h
      exact (applyQGate_h_commute_classical q2 (.cnot c1 t1 hc1) (by intro w hw; cases hw) h st).symm
    | x t2 =>
      exact applyQGate_commute_classical _ _ (by intro w hw; cases hw) (by intro w hw; cases hw) h st
    | cnot c2 t2 hc2 =>
      exact applyQGate_commute_classical _ _ (by intro w hw; cases hw) (by intro w hw; cases hw) h st
    | toffoli a2 b2 t2 ha2 hb2 =>
      exact applyQGate_commute_classical _ _ (by intro w hw; cases hw) (by intro w hw; cases hw) h st
  | toffoli a1 b1 t1 ha1 hb1 =>
    cases g2 with
    | h q2 =>
      simp only [gatesCommute, Bool.not_eq_true'] at h
      exact (applyQGate_h_commute_classical q2 (.toffoli a1 b1 t1 ha1 hb1)
        (by intro w hw; cases hw) h st).symm
    | x t2 =>
      exact applyQGate_commute_classical _ _ (by intro w hw; cases hw) (by intro w hw; cases hw) h st
    | cnot c2 t2 hc2 =>
      exact applyQGate_commute_classical _ _ (by intro w hw; cases hw) (by intro w hw; cases hw) h st
    | toffoli a2 b2 t2 ha2 hb2 =>
      exact applyQGate_commute_classical _ _ (by intro w hw; cases hw) (by intro w hw; cases hw) h st

/-! ## 2. Non-Adjacent Commuting Self-Inverse Cancellation (`cancelCommuting`) -/

/-- Scan backward through the reversed surviving gate stack `acc`, commuting `g`
    leftward past gates satisfying `gatesCommute g' g = true` to cancel against the
    first matching `sameQGate g' g = true`. Returns `none` if blocked or unfound. -/
def tryCancelComm {m : Nat} (g : QGate m) : List (QGate m) → Option (List (QGate m))
  | [] => none
  | g' :: rest =>
    if sameQGate g' g then
      some rest
    else if gatesCommute g' g then
      match tryCancelComm g rest with
      | some rest' => some (g' :: rest')
      | none => none
    else
      none

/-- Left-to-right non-adjacent commuting self-inverse cancellation pass. -/
def cancelCommutingAux {m : Nat} : List (QGate m) → List (QGate m) → List (QGate m)
  | acc, [] => acc.reverse
  | acc, g :: gs =>
    match tryCancelComm g acc with
    | some acc' => cancelCommutingAux acc' gs
    | none => cancelCommutingAux (g :: acc) gs

/-- Non-adjacent commuting self-inverse cancellation on a gate list. -/
def cancelCommutingGates {m : Nat} (gs : List (QGate m)) : List (QGate m) :=
  cancelCommutingAux [] gs

/-- Circuit-level non-adjacent commuting self-inverse cancellation pass. -/
def cancelCommuting {n : Nat} (c : QuantumCircuit n) : QuantumCircuit n :=
  { ancillas := c.ancillas
    gates := cancelCommutingGates c.gates
    output := c.output }

theorem tryCancelComm_length {m : Nat} (g : QGate m) :
    ∀ (acc acc' : List (QGate m)),
      tryCancelComm g acc = some acc' → acc'.length + 1 = acc.length := by
  intro acc
  induction acc with
  | nil => intro acc' h; simp [tryCancelComm] at h
  | cons g' rest ih =>
    intro acc' h
    simp only [tryCancelComm] at h
    split at h
    · cases h; simp
    · split at h
      · cases hrec : tryCancelComm g rest with
        | none => simp [hrec] at h
        | some rest' =>
          simp only [hrec, Option.some.injEq] at h
          subst h
          have := ih rest' hrec
          simp; omega
      · cases h

theorem cancelCommutingAux_length_le {m : Nat} (acc gs : List (QGate m)) :
    (cancelCommutingAux acc gs).length ≤ acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp [cancelCommutingAux]
  | cons g rest ih =>
    simp only [cancelCommutingAux]
    cases htry : tryCancelComm g acc with
    | none =>
      have := ih (g :: acc)
      simp at this ⊢; omega
    | some acc' =>
      have hlen := tryCancelComm_length g acc acc' htry
      have := ih acc'
      simp at this ⊢; omega

theorem cancelCommuting_gates_le {n : Nat} (c : QuantumCircuit n) :
    (cancelCommuting c).gates.length ≤ c.gates.length := by
  have := cancelCommutingAux_length_le ([] : List (QGate (n + c.ancillas))) c.gates
  simpa [cancelCommuting, cancelCommutingGates] using this

theorem tryCancelComm_evalQGates {m : Nat} (g : QGate m) :
    ∀ (acc acc' : List (QGate m)),
      tryCancelComm g acc = some acc' →
      ∀ st : QState m, evalQGates acc'.reverse st = applyQGate g (evalQGates acc.reverse st) := by
  intro acc
  induction acc with
  | nil => intro acc' h; simp [tryCancelComm] at h
  | cons g' rest ih =>
    intro acc' h st
    simp only [tryCancelComm] at h
    by_cases hsame : sameQGate g' g = true
    · simp only [hsame, ↓reduceIte, Option.some.injEq] at h
      subst h
      rw [List.reverse_cons, evalQGates_append]
      simp only [evalQGates, List.foldl]
      exact (applyQGate_selfInv g' g hsame (evalQGates rest.reverse st)).symm
    · simp only [hsame, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hcomm : gatesCommute g' g = true
      · simp only [hcomm, ↓reduceIte] at h
        cases hrec : tryCancelComm g rest with
        | none => simp [hrec] at h
        | some rest' =>
          simp only [hrec, Option.some.injEq] at h
          subst h
          rw [List.reverse_cons, evalQGates_append, List.reverse_cons, evalQGates_append]
          change applyQGate g' (evalQGates rest'.reverse st) =
            applyQGate g (applyQGate g' (evalQGates rest.reverse st))
          rw [applyQGate_commute g' g hcomm (evalQGates rest.reverse st)]
          rw [← ih rest' hrec st]
      · simp only [hcomm, Bool.false_eq_true, ↓reduceIte] at h
        cases h

theorem cancelCommutingAux_evalQGates {m : Nat} (acc gs : List (QGate m)) (st : QState m) :
    evalQGates (cancelCommutingAux acc gs) st = evalQGates (acc.reverse ++ gs) st := by
  induction gs generalizing acc with
  | nil => simp [cancelCommutingAux]
  | cons g rest ih =>
    simp only [cancelCommutingAux]
    cases htry : tryCancelComm g acc with
    | none =>
      rw [ih (g :: acc)]
      simp [List.reverse_cons, List.append_assoc]
    | some acc' =>
      rw [ih acc', evalQGates_append, evalQGates_append]
      have hstep : evalQGates acc'.reverse st = applyQGate g (evalQGates acc.reverse st) :=
        tryCancelComm_evalQGates g acc acc' htry st
      rw [hstep]
      rfl

theorem cancelCommuting_evalQGates {m : Nat} (gs : List (QGate m)) (st : QState m) :
    evalQGates (cancelCommutingGates gs) st = evalQGates gs st := by
  simpa [cancelCommutingGates] using cancelCommutingAux_evalQGates ([] : List (QGate m)) gs st

theorem cancelCommuting_runQuantum {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    runQuantum (cancelCommuting c) x = runQuantum c x :=
  cancelCommuting_evalQGates c.gates (basisState (x.padZeros c.ancillas))

theorem cancelCommuting_acceptWeight {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    acceptWeight (runQuantum (cancelCommuting c) x) (cancelCommuting c).output =
      acceptWeight (runQuantum c x) c.output := by
  rw [cancelCommuting_runQuantum]; rfl

theorem cancelCommuting_accepts_iff {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    (accepts (runQuantum (cancelCommuting c) x) (cancelCommuting c).output ↔
      accepts (runQuantum c x) c.output) ∧
    (rejects (runQuantum (cancelCommuting c) x) (cancelCommuting c).output ↔
      rejects (runQuantum c x) c.output) := by
  rw [cancelCommuting_runQuantum]; exact ⟨Iff.rfl, Iff.rfl⟩

theorem cancelCommuting_decides {f : QuantumFamily} {L : Language} (hD : DecidesQuantum f L) :
    DecidesQuantum (fun n => cancelCommuting (f n)) L := by
  intro x
  have h1 := cancelCommuting_accepts_iff (f x.length) (Bits.ofList x)
  have h2 := hD x
  exact ⟨fun hL => h1.1.mpr (h2.1 hL), fun hL => h1.2.mpr (h2.2 hL)⟩

/-! ## 3. Composed Normalizers: `reduceCommuteBasisHT` & `normalizeConeCommute` -/

/-- Full forward compiler: known-basis propagation, then non-adjacent commuting
    self-inverse cancellation, then Hadamard reduction (`reduceH`). -/
def reduceCommuteBasisHT {n : Nat} (c : QuantumCircuit n) : QuantumCircuit n :=
  reduceH (cancelCommuting (propBasis c))

/-- Full forward-backward normalizer: `reduceCommuteBasisHT` followed by
    backward output-cone pruning (`pruneBackwardCone`). -/
def normalizeConeCommute {n : Nat} (c : QuantumCircuit n) : QuantumCircuit n :=
  pruneBackwardCone (reduceCommuteBasisHT c)

theorem reduceCommuteBasisHT_gates_le {n : Nat} (c : QuantumCircuit n) :
    (reduceCommuteBasisHT c).gates.length ≤ c.gates.length := by
  unfold reduceCommuteBasisHT
  exact Nat.le_trans (reduceH_gates_le (cancelCommuting (propBasis c)))
    (Nat.le_trans (cancelCommuting_gates_le (propBasis c)) (propBasis_gates_le c))

theorem reduceCommuteBasisHT_accepts_iff {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    (accepts (runQuantum (reduceCommuteBasisHT c) x) (reduceCommuteBasisHT c).output ↔
      accepts (runQuantum c x) c.output) ∧
    (rejects (runQuantum (reduceCommuteBasisHT c) x) (reduceCommuteBasisHT c).output ↔
      rejects (runQuantum c x) c.output) := by
  let c1 := cancelCommuting (propBasis c)
  have hred := reduceH_accepts_iff c1 x
  have hcan := cancelCommuting_accepts_iff (propBasis c) x
  have hprop := propBasis_accepts_iff c x
  exact ⟨(hred.1.trans hcan.1).trans hprop.1, (hred.2.trans hcan.2).trans hprop.2⟩

theorem reduceCommuteBasisHT_decides {f : QuantumFamily} {L : Language} (hD : DecidesQuantum f L) :
    DecidesQuantum (fun n => reduceCommuteBasisHT (f n)) L := by
  intro x
  have h1 := reduceCommuteBasisHT_accepts_iff (f x.length) (Bits.ofList x)
  have h2 := hD x
  exact ⟨fun hL => h1.1.mpr (h2.1 hL), fun hL => h1.2.mpr (h2.2 hL)⟩

theorem normalizeConeCommute_gates_le {n : Nat} (c : QuantumCircuit n) :
    (normalizeConeCommute c).gates.length ≤ c.gates.length :=
  Nat.le_trans (pruneBackwardCone_gates_le (reduceCommuteBasisHT c))
    (reduceCommuteBasisHT_gates_le c)

theorem normalizeConeCommute_acceptWeight {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    acceptWeight (runQuantum (normalizeConeCommute c) x) (normalizeConeCommute c).output *
      2 ^ (runQuantum (reduceCommuteBasisHT c) x).hadamards =
    acceptWeight (runQuantum (reduceCommuteBasisHT c) x) (reduceCommuteBasisHT c).output *
      2 ^ (runQuantum (normalizeConeCommute c) x).hadamards :=
  pruneBackwardCone_acceptWeight (reduceCommuteBasisHT c) x

theorem normalizeConeCommute_accepts_iff {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    (accepts (runQuantum (normalizeConeCommute c) x) (normalizeConeCommute c).output ↔
      accepts (runQuantum c x) c.output) ∧
    (rejects (runQuantum (normalizeConeCommute c) x) (normalizeConeCommute c).output ↔
      rejects (runQuantum c x) c.output) := by
  have h1 := pruneBackwardCone_accepts_iff (reduceCommuteBasisHT c) x
  have h2 := reduceCommuteBasisHT_accepts_iff c x
  exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

theorem normalizeConeCommute_decides {f : QuantumFamily} {L : Language} (hD : DecidesQuantum f L) :
    DecidesQuantum (fun n => normalizeConeCommute (f n)) L :=
  pruneBackwardCone_decides (reduceCommuteBasisHT_decides hD)

end CommuteCancelCore
end PvsBQP
