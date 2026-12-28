import CutwidthCore

/-!
# Markov–Shi Bounded-Treewidth Contraction Core (`TreewidthCore`)

This module formalizes exact **Markov–Shi bounded-treewidth tensor-network contraction**
for universal `{X, CNOT, Toffoli, H}` quantum circuits, strictly generalizing 1D linear
`CutwidthCore` to arbitrary tree-structured entanglement topologies.

## Architecture
1. **Wire-disjoint gate commutation & tensor-product factorization**:
   Disjoint subcircuits commute (`evalQGates_comm_list`), factorize amplitudes
   (`evalQGates_disjoint_amp`), factorize reduced density matrices via Kronecker product
   (`redDMOfState_disjoint_mul`), and factorize acceptance weights
   (`acceptWeight_disjoint_append`).
2. **Step-indexed forest / rooted contraction-tree dynamics**:
   Each gate `t < c.gates.length` merges at most 3 pairwise wire-disjoint active parent
   components (`parentsAt c t`), forms their working bag `workBagAt c t`, and traces out
   eliminated wires down to `outBagAt c t`. The contraction treewidth is
   `treewidth c := max_{t < L} (workBagAt c t).length`, which satisfies
   `treewidth c ≤ cutwidth c` for every quantum circuit `c`.
3. **Exact integer contraction simulator & soundness**:
   `twTableAt c x t` contracts at most 3 child reduced density matrices via `dmMerge`,
   applies `dmGate`, and traces via `dmTrace`. We prove `twTableAt_eq_redDMOfState`,
   exact integer magnitude bounds `(twTableAt c x t a b).natAbs ≤ 2 ^ compHAt c t`,
   `treewidthAcceptWeight_eq`, and `treewidthSimAccept_iff_accepts`.
-/

namespace PvsBQP
namespace TreewidthCore

open PvsBQP
open PvsBQP.CutwidthCore

/-! ## 1. Wire-Disjoint Gate Commutation & Tensor-Product Factorization -/

private theorem bits_get_flip_ne {m : Nat} (bs : Bits m) {i j : Fin m} (h : i ≠ j) :
    (bs.flip i).get j = bs.get j :=
  Bits.get_set_ne bs h _

private theorem bits_set_comm {m : Nat} (bs : Bits m) {i j : Fin m} (h : i ≠ j) (v1 v2 : Bool) :
    (bs.set i v1).set j v2 = (bs.set j v2).set i v1 := by
  apply Bits.ext_get; intro w
  by_cases hwi : w = i
  · subst hwi
    rw [Bits.get_set_ne _ h.symm, Bits.get_set_same, Bits.get_set_same]
  · by_cases hwj : w = j
    · subst hwj
      rw [Bits.get_set_same, Bits.get_set_ne _ h, Bits.get_set_same]
    · rw [Bits.get_set_ne _ (Ne.symm hwj), Bits.get_set_ne _ (Ne.symm hwi),
          Bits.get_set_ne _ (Ne.symm hwi), Bits.get_set_ne _ (Ne.symm hwj)]

private theorem bits_flip_comm {m : Nat} (bs : Bits m) {i j : Fin m} (h : i ≠ j) :
    (bs.flip i).flip j = (bs.flip j).flip i := by
  unfold Bits.flip
  rw [Bits.get_set_ne bs h, Bits.get_set_ne bs h.symm, bits_set_comm bs h]

private theorem bits_flip_set_comm {m : Nat} (bs : Bits m) {i j : Fin m} (h : i ≠ j) (v : Bool) :
    (bs.flip i).set j v = (bs.set j v).flip i := by
  unfold Bits.flip
  rw [Bits.get_set_ne bs h.symm, bits_set_comm bs h]

/-- Two gates are wire-disjoint if no qubit is touched by both. -/
def gateDisjoint {m : Nat} (g1 g2 : QGate m) : Prop :=
  ∀ w : Fin m, gateTouches w g1 = true → gateTouches w g2 = false

theorem gateDisjoint.symm {m : Nat} {g1 g2 : QGate m} (h : gateDisjoint g1 g2) :
    gateDisjoint g2 g1 := by
  intro w hw2
  cases h1 : gateTouches w g1 with
  | false => rfl
  | true => exact absurd (h w h1) (by rw [hw2]; decide)

/-- Mask-combining two bitstrings: takes `bs` where `P w = true` and `init` where `P w = false`. -/
def maskBits {m : Nat} (P : Fin m → Bool) (bs init : Bits m) : Bits m :=
  match m, bs, init with
  | 0, .nil, .nil => .nil
  | _ + 1, .cons b1 r1, .cons b2 r2 =>
    .cons (if P ⟨0, Nat.zero_lt_succ _⟩ then b1 else b2)
      (maskBits (fun i => P i.succ) r1 r2)

theorem get_maskBits {m : Nat} (P : Fin m → Bool) (bs init : Bits m) (w : Fin m) :
    (maskBits P bs init).get w = if P w then bs.get w else init.get w := by
  induction m with
  | zero => exact Fin.elim0 w
  | succ k ih =>
    cases bs with
    | cons b1 r1 =>
      cases init with
      | cons b2 r2 =>
        cases w with
        | mk idx hidx =>
          cases idx with
          | zero => rfl
          | succ j =>
            simpa [maskBits, Bits.get] using ih (fun i => P i.succ) r1 r2 ⟨j, Nat.lt_of_succ_lt_succ hidx⟩

theorem maskBits_eq_self_iff {m : Nat} (P : Fin m → Bool) (bs init : Bits m) :
    bs = init ↔ maskBits P bs init = init ∧ maskBits (fun w => !P w) bs init = init := by
  constructor
  · intro h; subst h
    constructor <;> (apply Bits.ext_get; intro w; rw [get_maskBits]; cases P w <;> rfl)
  · intro ⟨h1, h2⟩
    apply Bits.ext_get; intro w
    have e1 := congrArg (fun x => x.get w) h1
    have e2 := congrArg (fun x => x.get w) h2
    rw [get_maskBits] at e1 e2
    cases hp : P w <;> simp [hp] at e1 e2
    · exact e2
    · exact e1

theorem maskBits_set_true {m : Nat} (P : Fin m → Bool) (bs init : Bits m) (t : Fin m)
    (ht : P t = true) (v : Bool) :
    maskBits P (bs.set t v) init = (maskBits P bs init).set t v := by
  apply Bits.ext_get; intro w
  by_cases hw : w = t
  · subst hw; simp [get_maskBits, ht, Bits.get_set_same]
  · rw [get_maskBits, Bits.get_set_ne _ (Ne.symm hw), Bits.get_set_ne _ (Ne.symm hw), get_maskBits]

theorem maskBits_set_false {m : Nat} (P : Fin m → Bool) (bs init : Bits m) (t : Fin m)
    (ht : P t = false) (v : Bool) :
    maskBits P (bs.set t v) init = maskBits P bs init := by
  apply Bits.ext_get; intro w
  by_cases hw : w = t
  · subst hw; simp [get_maskBits, ht]
  · rw [get_maskBits, Bits.get_set_ne _ (Ne.symm hw), get_maskBits]

theorem maskBits_flip_true {m : Nat} (P : Fin m → Bool) (bs init : Bits m) (t : Fin m)
    (ht : P t = true) :
    maskBits P (bs.flip t) init = (maskBits P bs init).flip t := by
  unfold Bits.flip
  rw [maskBits_set_true P bs init t ht]
  simp [get_maskBits, ht]

theorem maskBits_flip_false {m : Nat} (P : Fin m → Bool) (bs init : Bits m) (t : Fin m)
    (ht : P t = false) :
    maskBits P (bs.flip t) init = maskBits P bs init := by
  unfold Bits.flip
  exact maskBits_set_false P bs init t ht _

/-- Predicate: gate `g` touches only wires where `P w = true`. -/
def gateWithin {m : Nat} (P : Fin m → Bool) (g : QGate m) : Prop :=
  ∀ w : Fin m, gateTouches w g = true → P w = true

/-- Predicate: every gate in `gs` touches only wires where `P w = true`. -/
def gatesWithin {m : Nat} (P : Fin m → Bool) (gs : List (QGate m)) : Prop :=
  ∀ g ∈ gs, gateWithin P g

theorem gatesWithin_nil {m : Nat} (P : Fin m → Bool) : gatesWithin P [] := by
  intro g hg; cases hg

theorem gatesWithin_cons {m : Nat} (P : Fin m → Bool) (g : QGate m) (gs : List (QGate m)) :
    gatesWithin P (g :: gs) ↔ gateWithin P g ∧ gatesWithin P gs := by
  constructor
  · intro h; exact ⟨h g (List.mem_cons_self ..), fun g' hg' => h g' (List.mem_cons_of_mem _ hg')⟩
  · intro ⟨h1, h2⟩ g' hg'
    cases List.mem_cons.mp hg' with
    | inl heq => exact heq ▸ h1
    | inr hmem => exact h2 g' hmem

theorem gatesWithin_append {m : Nat} (P : Fin m → Bool) (l1 l2 : List (QGate m)) :
    gatesWithin P (l1 ++ l2) ↔ gatesWithin P l1 ∧ gatesWithin P l2 := by
  constructor
  · intro h; exact ⟨fun g hg => h g (List.mem_append_left _ hg), fun g hg => h g (List.mem_append_right _ hg)⟩
  · intro ⟨h1, h2⟩ g hg
    cases List.mem_append.mp hg with
    | inl h => exact h1 g h
    | inr h => exact h2 g h

/-- **Gate commutation on disjoint wires.** -/
theorem applyQGate_comm {m : Nat} {g1 g2 : QGate m} (hd : gateDisjoint g1 g2) (st : QState m) :
    applyQGate g1 (applyQGate g2 st) = applyQGate g2 (applyQGate g1 st) := by
  have hne_of : ∀ w1 w2, gateTouches w1 g1 = true → gateTouches w2 g2 = true → w1 ≠ w2 := by
    intro w1 w2 h1 h2 heq; subst heq; exact absurd (hd w1 h1) (by rw [h2]; decide)
  cases g1 with
  | x t1 =>
    have ht1 : gateTouches t1 (.x t1) = true := by simp [gateTouches]
    cases g2 with
    | x t2 =>
      have hne : t1 ≠ t2 := hne_of t1 t2 ht1 (by simp [gateTouches])
      simp only [applyQGate]; congr 1; funext bs; rw [bits_flip_comm bs hne]
    | cnot c2 t2 h2 =>
      have h1 : t1 ≠ c2 := hne_of t1 c2 ht1 (by simp [gateTouches])
      have h2' : t1 ≠ t2 := hne_of t1 t2 ht1 (by simp [gateTouches])
      simp only [applyQGate]; congr 1; funext bs
      rw [bits_get_flip_ne bs h1]
      by_cases hc : bs.get c2 = true <;> simp [hc, bits_flip_comm bs h2']
    | toffoli a2 b2 t2 ha2 hb2 =>
      have h1 : t1 ≠ a2 := hne_of t1 a2 ht1 (by simp [gateTouches])
      have h2 : t1 ≠ b2 := hne_of t1 b2 ht1 (by simp [gateTouches])
      have h3 : t1 ≠ t2 := hne_of t1 t2 ht1 (by simp [gateTouches])
      simp only [applyQGate]; congr 1; funext bs
      rw [bits_get_flip_ne bs h1, bits_get_flip_ne bs h2]
      by_cases hc : (bs.get a2 && bs.get b2) = true <;> simp [hc, bits_flip_comm bs h3]
    | h t2 =>
      have hne : t1 ≠ t2 := hne_of t1 t2 ht1 (by simp [gateTouches])
      simp only [applyQGate]; congr 1; funext bs
      rw [bits_get_flip_ne bs hne]
      cases bs.get t2 <;> simp [bits_flip_set_comm bs hne]
  | cnot c1 t1 hc1 =>
    have hc1t : gateTouches c1 (.cnot c1 t1 hc1) = true := by simp [gateTouches]
    have ht1t : gateTouches t1 (.cnot c1 t1 hc1) = true := by simp [gateTouches]
    cases g2 with
    | x t2 =>
      have h1 : c1 ≠ t2 := hne_of c1 t2 hc1t (by simp [gateTouches])
      have h2 : t1 ≠ t2 := hne_of t1 t2 ht1t (by simp [gateTouches])
      simp only [applyQGate]; congr 1; funext bs
      rw [bits_get_flip_ne bs h1.symm]
      by_cases hc : bs.get c1 = true <;> simp [hc, bits_flip_comm bs h2]
    | cnot c2 t2 hc2 =>
      have h12 : c1 ≠ t2 := hne_of c1 t2 hc1t (by simp [gateTouches])
      have h21 : t1 ≠ c2 := hne_of t1 c2 ht1t (by simp [gateTouches])
      have h22 : t1 ≠ t2 := hne_of t1 t2 ht1t (by simp [gateTouches])
      simp only [applyQGate]; congr 1; funext bs
      by_cases ha : bs.get c1 = true <;> by_cases hb : bs.get c2 = true <;>
        simp [ha, hb, bits_get_flip_ne bs h12.symm, bits_get_flip_ne bs h21, bits_flip_comm bs h22]
    | toffoli a2 b2 t2 ha2 hb2 =>
      have h1t : c1 ≠ t2 := hne_of c1 t2 hc1t (by simp [gateTouches])
      have h2a : t1 ≠ a2 := hne_of t1 a2 ht1t (by simp [gateTouches])
      have h2b : t1 ≠ b2 := hne_of t1 b2 ht1t (by simp [gateTouches])
      have h2t : t1 ≠ t2 := hne_of t1 t2 ht1t (by simp [gateTouches])
      simp only [applyQGate]; congr 1; funext bs
      by_cases ha : bs.get c1 = true <;> by_cases hb : (bs.get a2 && bs.get b2) = true <;>
        simp [ha, hb, bits_get_flip_ne bs h1t.symm, bits_get_flip_ne bs h2a,
              bits_get_flip_ne bs h2b, bits_flip_comm bs h2t]
    | h t2 =>
      have h1 : c1 ≠ t2 := hne_of c1 t2 hc1t (by simp [gateTouches])
      have h2 : t1 ≠ t2 := hne_of t1 t2 ht1t (by simp [gateTouches])
      simp only [applyQGate]; congr 1; funext bs
      by_cases hc : bs.get c1 = true <;> cases ht : bs.get t2 <;>
        simp [hc, ht, Bits.get_set_ne bs h1.symm, bits_get_flip_ne bs h2, bits_flip_set_comm bs h2]
  | toffoli a1 b1 t1 ha1 hb1 =>
    have ha1t : gateTouches a1 (.toffoli a1 b1 t1 ha1 hb1) = true := by simp [gateTouches]
    have hb1t : gateTouches b1 (.toffoli a1 b1 t1 ha1 hb1) = true := by simp [gateTouches]
    have ht1t : gateTouches t1 (.toffoli a1 b1 t1 ha1 hb1) = true := by simp [gateTouches]
    cases g2 with
    | x t2 =>
      have h1 : a1 ≠ t2 := hne_of a1 t2 ha1t (by simp [gateTouches])
      have h2 : b1 ≠ t2 := hne_of b1 t2 hb1t (by simp [gateTouches])
      have h3 : t1 ≠ t2 := hne_of t1 t2 ht1t (by simp [gateTouches])
      simp only [applyQGate]; congr 1; funext bs
      rw [bits_get_flip_ne bs h1.symm, bits_get_flip_ne bs h2.symm]
      by_cases hc : (bs.get a1 && bs.get b1) = true <;> simp [hc, bits_flip_comm bs h3]
    | cnot c2 t2 hc2 =>
      have ha_t : a1 ≠ t2 := hne_of a1 t2 ha1t (by simp [gateTouches])
      have hb_t : b1 ≠ t2 := hne_of b1 t2 hb1t (by simp [gateTouches])
      have ht_c : t1 ≠ c2 := hne_of t1 c2 ht1t (by simp [gateTouches])
      have ht_t : t1 ≠ t2 := hne_of t1 t2 ht1t (by simp [gateTouches])
      simp only [applyQGate]; congr 1; funext bs
      by_cases h1 : (bs.get a1 && bs.get b1) = true <;> by_cases h2 : bs.get c2 = true <;>
        simp [h1, h2, bits_get_flip_ne bs ha_t.symm, bits_get_flip_ne bs hb_t.symm,
              bits_get_flip_ne bs ht_c, bits_flip_comm bs ht_t]
    | toffoli a2 b2 t2 ha2 hb2 =>
      have ha1_t2 : a1 ≠ t2 := hne_of a1 t2 ha1t (by simp [gateTouches])
      have hb1_t2 : b1 ≠ t2 := hne_of b1 t2 hb1t (by simp [gateTouches])
      have ht1_a2 : t1 ≠ a2 := hne_of t1 a2 ht1t (by simp [gateTouches])
      have ht1_b2 : t1 ≠ b2 := hne_of t1 b2 ht1t (by simp [gateTouches])
      have ht1_t2 : t1 ≠ t2 := hne_of t1 t2 ht1t (by simp [gateTouches])
      simp only [applyQGate]; congr 1; funext bs
      by_cases h1 : (bs.get a1 && bs.get b1) = true <;> by_cases h2 : (bs.get a2 && bs.get b2) = true <;>
        simp [h1, h2, bits_get_flip_ne bs ha1_t2.symm, bits_get_flip_ne bs hb1_t2.symm,
              bits_get_flip_ne bs ht1_a2, bits_get_flip_ne bs ht1_b2, bits_flip_comm bs ht1_t2]
    | h t2 =>
      have h1 : a1 ≠ t2 := hne_of a1 t2 ha1t (by simp [gateTouches])
      have h2 : b1 ≠ t2 := hne_of b1 t2 hb1t (by simp [gateTouches])
      have h3 : t1 ≠ t2 := hne_of t1 t2 ht1t (by simp [gateTouches])
      simp only [applyQGate]; congr 1; funext bs
      by_cases hc : (bs.get a1 && bs.get b1) = true <;> cases ht : bs.get t2 <;>
        simp [hc, ht, Bits.get_set_ne bs h1.symm, Bits.get_set_ne bs h2.symm,
              bits_get_flip_ne bs h3, bits_flip_set_comm bs h3]
  | h t1 =>
    have ht1t : gateTouches t1 (.h t1) = true := by simp [gateTouches]
    cases g2 with
    | x t2 =>
      have hne : t1 ≠ t2 := hne_of t1 t2 ht1t (by simp [gateTouches])
      simp only [applyQGate]; congr 1; funext bs
      rw [bits_get_flip_ne bs hne.symm]
      cases bs.get t1 <;> simp [bits_flip_set_comm bs hne.symm]
    | cnot c2 t2 hc2 =>
      have h1 : t1 ≠ c2 := hne_of t1 c2 ht1t (by simp [gateTouches])
      have h2 : t1 ≠ t2 := hne_of t1 t2 ht1t (by simp [gateTouches])
      simp only [applyQGate]; congr 1; funext bs
      by_cases hc : bs.get c2 = true <;> cases ht : bs.get t1 <;>
        simp [hc, ht, Bits.get_set_ne bs h1, bits_get_flip_ne bs h2.symm, bits_flip_set_comm bs h2.symm]
    | toffoli a2 b2 t2 ha2 hb2 =>
      have h1 : t1 ≠ a2 := hne_of t1 a2 ht1t (by simp [gateTouches])
      have h2 : t1 ≠ b2 := hne_of t1 b2 ht1t (by simp [gateTouches])
      have h3 : t1 ≠ t2 := hne_of t1 t2 ht1t (by simp [gateTouches])
      simp only [applyQGate]; congr 1; funext bs
      by_cases hc : (bs.get a2 && bs.get b2) = true <;> cases ht : bs.get t1 <;>
        simp [hc, ht, Bits.get_set_ne bs h1, Bits.get_set_ne bs h2,
              bits_get_flip_ne bs h3.symm, bits_flip_set_comm bs h3.symm]
    | h t2 =>
      have hne : t1 ≠ t2 := hne_of t1 t2 ht1t (by simp [gateTouches])
      simp only [applyQGate]; congr 1
      funext bs
      simp only [Bits.get_set_ne bs hne, Bits.get_set_ne bs hne.symm]
      have hsc : ∀ v1 v2, (bs.set t1 v1).set t2 v2 = (bs.set t2 v2).set t1 v1 := fun v1 v2 =>
        bits_set_comm bs hne v1 v2
      cases bs.get t1 <;> cases bs.get t2 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        rw [hsc false false, hsc false true, hsc true false, hsc true true] <;> omega

theorem evalQGates_append {m : Nat} (l1 l2 : List (QGate m)) (st : QState m) :
    evalQGates (l1 ++ l2) st = evalQGates l2 (evalQGates l1 st) := by
  unfold evalQGates; exact List.foldl_append

theorem evalQGates_comm_gate {m : Nat} (g : QGate m) (gs : List (QGate m))
    (hd : ∀ g' ∈ gs, gateDisjoint g g') (st : QState m) :
    evalQGates gs (applyQGate g st) = applyQGate g (evalQGates gs st) := by
  induction gs generalizing st with
  | nil => rfl
  | cons g' rest ih =>
    simp only [evalQGates, List.foldl_cons]
    rw [applyQGate_comm (hd g' (List.mem_cons_self ..)).symm st]
    exact ih (fun x hx => hd x (List.mem_cons_of_mem _ hx)) (applyQGate g' st)

theorem evalQGates_comm_list {m : Nat} (l1 l2 : List (QGate m))
    (hd : ∀ g1 ∈ l1, ∀ g2 ∈ l2, gateDisjoint g1 g2) (st : QState m) :
    evalQGates (l1 ++ l2) st = evalQGates (l2 ++ l1) st := by
  induction l1 generalizing st with
  | nil => simp [evalQGates]
  | cons g rest ih =>
    rw [List.cons_append, evalQGates, List.foldl_cons]
    have h1 : evalQGates (rest ++ l2) (applyQGate g st) = evalQGates (l2 ++ rest) (applyQGate g st) :=
      ih (fun g1 hg1 g2 hg2 => hd g1 (List.mem_cons_of_mem _ hg1) g2 hg2) (applyQGate g st)
    rw [show List.foldl (fun acc g => applyQGate g acc) (applyQGate g st) (rest ++ l2) =
        evalQGates (rest ++ l2) (applyQGate g st) from rfl, h1]
    rw [evalQGates_append, evalQGates_comm_gate g l2 (fun g2 hg2 => hd g (List.mem_cons_self ..) g2 hg2) st]
    rw [show applyQGate g (evalQGates l2 st) = evalQGates (l2 ++ [g]) st by
      rw [evalQGates_append]; rfl]
    rw [← evalQGates_append, List.append_assoc, List.singleton_append]

private theorem evalQGates_product_left {m : Nat} (P : Fin m → Bool) (init : Bits m)
    (gs : List (QGate m)) (hgs : gatesWithin P gs)
    (st st1 st2 : QState m)
    (hprod : ∀ bs', st.amp bs' = st1.amp (maskBits P bs' init) * st2.amp (maskBits (fun w => !P w) bs' init)) :
    ∀ bs', (evalQGates gs st).amp bs' =
      (evalQGates gs st1).amp (maskBits P bs' init) * st2.amp (maskBits (fun w => !P w) bs' init) := by
  induction gs generalizing st st1 with
  | nil => exact hprod
  | cons g rest ih =>
    rw [gatesWithin_cons] at hgs
    have hg : gateWithin P g := hgs.1
    intro bs'
    simp only [evalQGates, List.foldl_cons]
    apply ih hgs.2 (applyQGate g st) (applyQGate g st1)
    intro b
    cases g with
    | x t =>
      have hpt : P t = true := hg t (by simp [gateTouches])
      have hnt : (!P t) = false := by rw [hpt]; rfl
      simp only [applyQGate, hprod,
        maskBits_flip_true P b init t hpt,
        maskBits_flip_false (fun w => !P w) b init t hnt]
    | cnot c t hct =>
      have hpc : P c = true := hg c (by simp [gateTouches])
      have hpt : P t = true := hg t (by simp [gateTouches])
      have hnt : (!P t) = false := by rw [hpt]; rfl
      simp only [applyQGate, get_maskBits, hpc, ↓reduceIte]
      by_cases hc : b.get c = true
      · simp only [hc, ↓reduceIte, hprod,
          maskBits_flip_true P b init t hpt,
          maskBits_flip_false (fun w => !P w) b init t hnt]
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, hprod]
    | toffoli a b0 t ha hb =>
      have hpa : P a = true := hg a (by simp [gateTouches])
      have hpb : P b0 = true := hg b0 (by simp [gateTouches])
      have hpt : P t = true := hg t (by simp [gateTouches])
      have hnt : (!P t) = false := by rw [hpt]; rfl
      simp only [applyQGate, get_maskBits, hpa, hpb, ↓reduceIte]
      by_cases hc : (b.get a && b.get b0) = true
      · simp only [hc, ↓reduceIte, hprod,
          maskBits_flip_true P b init t hpt,
          maskBits_flip_false (fun w => !P w) b init t hnt]
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, hprod]
    | h t =>
      have hpt : P t = true := hg t (by simp [gateTouches])
      have hnt : (!P t) = false := by rw [hpt]; rfl
      simp only [applyQGate, get_maskBits, hpt, ↓reduceIte,
        maskBits_set_true P b init t hpt,
        maskBits_set_false (fun w => !P w) b init t hnt, hprod]
      cases b.get t <;> simp only [Bool.false_eq_true, ↓reduceIte, Int.add_mul, Int.sub_mul]

/-- **Tensor-product amplitude factorization** for wire-disjoint subcircuits. -/
theorem evalQGates_disjoint_amp {m : Nat} (P : Fin m → Bool)
    (gs1 gs2 : List (QGate m))
    (h1 : gatesWithin P gs1) (h2 : gatesWithin (fun w => !P w) gs2)
    (init bs : Bits m) :
    (evalQGates (gs1 ++ gs2) (basisState init)).amp bs =
      (evalQGates gs1 (basisState init)).amp (maskBits P bs init) *
      (evalQGates gs2 (basisState init)).amp (maskBits (fun w => !P w) bs init) := by
  have hbase : ∀ b, (basisState init).amp b =
      (basisState init).amp (maskBits P b init) *
      (basisState init).amp (maskBits (fun w => !P w) b init) := by
    intro b
    simp only [basisState]
    by_cases heq : b = init
    · have ⟨e1, e2⟩ := (maskBits_eq_self_iff P b init).mp heq
      rw [e1, e2, heq]; simp
    · by_cases e1 : maskBits P b init = init
      · by_cases e2 : maskBits (fun w => !P w) b init = init
        · exact absurd ((maskBits_eq_self_iff P b init).mpr ⟨e1, e2⟩) heq
        · simp [heq, e1, e2]
      · simp [heq, e1]
  have hstep1 := evalQGates_product_left P init gs1 h1 (basisState init) (basisState init) (basisState init) hbase
  have hnotnot : (fun w => !(!P w)) = P := by funext w; exact Bool.not_not (P w)
  have hstep1' : ∀ b, (evalQGates gs1 (basisState init)).amp b =
      (basisState init).amp (maskBits (fun w => !P w) b init) *
      (evalQGates gs1 (basisState init)).amp (maskBits (fun w => !(!P w)) b init) := by
    intro b; rw [hnotnot, Int.mul_comm]; exact hstep1 b
  have hstep2 := evalQGates_product_left (fun w => !P w) init gs2 h2
    (evalQGates gs1 (basisState init)) (basisState init) (evalQGates gs1 (basisState init)) hstep1' bs
  rw [evalQGates_append, hstep2, hnotnot, Int.mul_comm]

/-- Check that `bs` agrees with `init` on all wires where `P w = false`. -/
def agreesOutside {m : Nat} (P : Fin m → Bool) (bs init : Bits m) : Bool :=
  match m, bs, init with
  | 0, .nil, .nil => true
  | _ + 1, .cons b1 r1, .cons b2 r2 =>
    (if P ⟨0, Nat.zero_lt_succ _⟩ then true else b1 == b2) &&
    agreesOutside (fun i => P i.succ) r1 r2

theorem agreesOutside_eq_true {m : Nat} (P : Fin m → Bool) (bs init : Bits m) :
    agreesOutside P bs init = true ↔ ∀ w : Fin m, P w = false → bs.get w = init.get w := by
  induction m with
  | zero =>
    cases bs; cases init; simp [agreesOutside]
  | succ k ih =>
    cases bs with
    | cons b1 r1 =>
      cases init with
      | cons b2 r2 =>
        simp only [agreesOutside, Bool.and_eq_true, ih]
        constructor
        · intro ⟨h0, hr⟩ w hw
          cases w with
          | mk idx hidx =>
            cases idx with
            | zero =>
              have h0' : (if P ⟨0, Nat.zero_lt_succ k⟩ = true then true else b1 == b2) = true := h0
              rw [show P ⟨0, Nat.zero_lt_succ k⟩ = false from hw] at h0'
              simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at h0'
              exact h0'
            | succ j => exact hr ⟨j, Nat.lt_of_succ_lt_succ hidx⟩ hw
        · intro h
          refine ⟨?_, fun w hw => h w.succ hw⟩
          cases hp : P ⟨0, Nat.zero_lt_succ _⟩
          · have h0 := h ⟨0, Nat.zero_lt_succ _⟩ hp; simp only [Bits.get] at h0; simp [h0]
          · simp

/-- **Sum factorization over complementary wire masks.** -/
theorem sumOverInt_mask_factor {m : Nat} (P : Fin m → Bool) (init : Bits m)
    (f1 f2 : Bits m → Int) :
    CutwidthCore.sumOverInt m (fun bs => f1 (maskBits P bs init) * f2 (maskBits (fun w => !P w) bs init)) =
      CutwidthCore.sumOverInt m (fun bs => if agreesOutside P bs init then f1 bs else 0) *
      CutwidthCore.sumOverInt m (fun bs => if agreesOutside (fun w => !P w) bs init then f2 bs else 0) := by
  induction m with
  | zero =>
    cases init
    simp [CutwidthCore.sumOverInt, maskBits, agreesOutside]
  | succ k ih =>
    cases init with
    | cons b0 r0 =>
      simp only [CutwidthCore.sumOverInt, maskBits, agreesOutside]
      cases hp : P ⟨0, Nat.zero_lt_succ _⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and]
        have h1 := ih (fun i => P i.succ) r0 (fun r => f1 (.cons b0 r)) (fun r => f2 (.cons false r))
        have h2 := ih (fun i => P i.succ) r0 (fun r => f1 (.cons b0 r)) (fun r => f2 (.cons true r))
        rw [h1, h2, ← Int.mul_add]
        congr 1
        cases b0 <;> simp [CutwidthCore.sumOverInt_zero]
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, Bool.true_and]
        have h1 := ih (fun i => P i.succ) r0 (fun r => f1 (.cons false r)) (fun r => f2 (.cons b0 r))
        have h2 := ih (fun i => P i.succ) r0 (fun r => f1 (.cons true r)) (fun r => f2 (.cons b0 r))
        rw [h1, h2, ← Int.add_mul]
        congr 1
        cases b0 <;> simp [CutwidthCore.sumOverInt_zero]

/-- An untouched wire stays fixed at `init`, so `evalQGates gs (basisState init)` vanishes
    unless `bs` agrees with `init` outside `P`. -/
theorem evalQGates_amp_zero_outside {m : Nat} (P : Fin m → Bool)
    (gs : List (QGate m)) (hgs : gatesWithin P gs) (init bs : Bits m)
    (hnot : agreesOutside P bs init = false) :
    (evalQGates gs (basisState init)).amp bs = 0 := by
  have hne : ∃ w : Fin m, P w = false ∧ bs.get w ≠ init.get w := by
    apply Classical.byContradiction; intro hall
    have hall' : ∀ w : Fin m, P w = false → bs.get w = init.get w := by
      intro w hw
      apply Classical.byContradiction; intro hne'
      exact hall ⟨w, hw, hne'⟩
    have := (agreesOutside_eq_true P bs init).mpr hall'
    rw [this] at hnot; cases hnot
  obtain ⟨w, hpw, hne⟩ := hne
  have hunt : gatesTouch w gs = false := by
    induction gs with
    | nil => rfl
    | cons g rest ih =>
      rw [gatesWithin_cons] at hgs
      rw [gatesTouch_cons]
      have hg : gateTouches w g = false := by
        cases ht : gateTouches w g
        · rfl
        · have := hgs.1 w ht; rw [hpw] at this; cases this
      rw [hg, Bool.false_or]; exact ih hgs.2
  exact evalQGates_untouched gs init w hunt bs hne

/-- **Kronecker product of reduced density matrices** for two wire-disjoint subcircuits. -/
theorem redDMOfState_disjoint_mul {m : Nat} (P : Fin m → Bool)
    (gs1 gs2 : List (QGate m))
    (h1 : gatesWithin P gs1) (h2 : gatesWithin (fun w => !P w) gs2)
    (init : Bits m)
    (S1 S2 W : List (Fin m)) (hndS1 : S1.Nodup) (hndS2 : S2.Nodup) (hndW : W.Nodup)
    (hS1P : ∀ w ∈ S1, P w = true) (hS2P : ∀ w ∈ S2, P w = false)
    (hS1W : ∀ w ∈ S1, w ∈ W) (hS2W : ∀ w ∈ S2, w ∈ W)
    (hWsub : ∀ w ∈ W, w ∈ S1 ∨ w ∈ S2)
    (a b : Nat) :
    redDMOfState (evalQGates (gs1 ++ gs2) (basisState init)) W a b =
      redDMOfState (evalQGates gs1 (basisState init)) S1 (projBits S1 W a) (projBits S1 W b) *
      redDMOfState (evalQGates gs2 (basisState init)) S2 (projBits S2 W a) (projBits S2 W b) := by
  let st1 := evalQGates gs1 (basisState init)
  let st2 := evalQGates gs2 (basisState init)
  unfold redDMOfState
  have hmatch : ∀ bs : Bits m,
      matchesList W a bs =
        (matchesList S1 (projBits S1 W a) (maskBits P bs init) &&
         matchesList S2 (projBits S2 W a) (maskBits (fun w => !P w) bs init)) := by
    intro bs
    apply Bool.eq_iff_iff.mpr
    rw [Bool.and_eq_true, matchesList_eq_true, matchesList_eq_true, matchesList_eq_true]
    constructor
    · intro hm
      constructor <;> intro j hj
      · rw [testBit_projBits, dite_eq_left hj, get_maskBits, hS1P _ (List.getElem_mem hj), ite_eq_left rfl]
        have hmem := hS1W _ (List.getElem_mem hj)
        simpa [getElem_idxOf hmem] using hm (idxOf W S1[j]) (idxOf_lt_length hmem)
      · rw [testBit_projBits, dite_eq_left hj, get_maskBits, hS2P _ (List.getElem_mem hj), Bool.not_false, ite_eq_left rfl]
        have hmem := hS2W _ (List.getElem_mem hj)
        simpa [getElem_idxOf hmem] using hm (idxOf W S2[j]) (idxOf_lt_length hmem)
    · intro ⟨hm1, hm2⟩ j hj
      have hmem := List.getElem_mem hj
      cases hWsub W[j] hmem with
      | inl h1m =>
        have h1' := hm1 (idxOf S1 W[j]) (idxOf_lt_length h1m)
        rw [testBit_projBits, dite_eq_left (idxOf_lt_length h1m), getElem_idxOf h1m,
            idxOf_getElem hndW hj, get_maskBits, hS1P _ h1m, ite_eq_left rfl] at h1'
        exact h1'
      | inr h2m =>
        have h2' := hm2 (idxOf S2 W[j]) (idxOf_lt_length h2m)
        rw [testBit_projBits, dite_eq_left (idxOf_lt_length h2m), getElem_idxOf h2m,
            idxOf_getElem hndW hj, get_maskBits, hS2P _ h2m, Bool.not_false, ite_eq_left rfl] at h2'
        exact h2'
  have hset1 : ∀ bs : Bits m,
      maskBits P (setList W b bs) init = setList S1 (projBits S1 W b) (maskBits P bs init) := by
    intro bs; apply Bits.ext_get; intro w
    rw [get_maskBits]
    by_cases hw : w ∈ S1
    · have hpw := hS1P w hw
      have hwW := hS1W w hw
      rw [hpw, ite_eq_left rfl]
      have hL : (setList W b bs).get w = b.testBit (idxOf W w) := by
        simpa [getElem_idxOf hwW] using get_setList_mem W hndW b bs (idxOf_lt_length hwW)
      have hR : (setList S1 (projBits S1 W b) (maskBits P bs init)).get w =
          (projBits S1 W b).testBit (idxOf S1 w) := by
        simpa [getElem_idxOf hw] using get_setList_mem S1 hndS1 (projBits S1 W b) (maskBits P bs init) (idxOf_lt_length hw)
      rw [hL, hR, testBit_projBits, dite_eq_left (idxOf_lt_length hw), getElem_idxOf hw]
    · rw [get_setList_not_mem S1 _ _ hw, get_maskBits]
      by_cases hpw : P w = true
      · rw [hpw, ite_eq_left rfl, ite_eq_left rfl]
        have hnotW : w ∉ W := by
          intro hwW
          cases hWsub w hwW with
          | inl h1m => exact hw h1m
          | inr h2m => have := hS2P w h2m; rw [hpw] at this; cases this
        exact get_setList_not_mem W b bs hnotW
      · simp [hpw]
  have hset2 : ∀ bs : Bits m,
      maskBits (fun u => !P u) (setList W b bs) init =
        setList S2 (projBits S2 W b) (maskBits (fun u => !P u) bs init) := by
    intro bs; apply Bits.ext_get; intro w
    rw [get_maskBits]
    by_cases hw : w ∈ S2
    · have hpw := hS2P w hw
      have hwW := hS2W w hw
      rw [hpw, Bool.not_false, ite_eq_left rfl]
      have hL : (setList W b bs).get w = b.testBit (idxOf W w) := by
        simpa [getElem_idxOf hwW] using get_setList_mem W hndW b bs (idxOf_lt_length hwW)
      have hR : (setList S2 (projBits S2 W b) (maskBits (fun u => !P u) bs init)).get w =
          (projBits S2 W b).testBit (idxOf S2 w) := by
        simpa [getElem_idxOf hw] using
          get_setList_mem S2 hndS2 (projBits S2 W b) (maskBits (fun u => !P u) bs init) (idxOf_lt_length hw)
      rw [hL, hR, testBit_projBits, dite_eq_left (idxOf_lt_length hw), getElem_idxOf hw]
    · rw [get_setList_not_mem S2 _ _ hw, get_maskBits]
      by_cases hpw : P w = false
      · rw [hpw, Bool.not_false, ite_eq_left rfl, ite_eq_left rfl]
        have hnotW : w ∉ W := by
          intro hwW
          cases hWsub w hwW with
          | inl h1m => have := hS1P w h1m; rw [hpw] at this; cases this
          | inr h2m => exact hw h2m
        exact get_setList_not_mem W b bs hnotW
      · have hpT : P w = true := by cases hp : P w <;> simp_all
        simp [hpT]
  let f1 : Bits m → Int := fun bs =>
    if matchesList S1 (projBits S1 W a) bs then st1.amp bs * st1.amp (setList S1 (projBits S1 W b) bs) else 0
  let f2 : Bits m → Int := fun bs =>
    if matchesList S2 (projBits S2 W a) bs then st2.amp bs * st2.amp (setList S2 (projBits S2 W b) bs) else 0
  have hterm : ∀ bs : Bits m,
      (if matchesList W a bs then
        (evalQGates (gs1 ++ gs2) (basisState init)).amp bs *
        (evalQGates (gs1 ++ gs2) (basisState init)).amp (setList W b bs)
      else 0) =
      f1 (maskBits P bs init) * f2 (maskBits (fun u => !P u) bs init) := by
    intro bs
    rw [hmatch bs, evalQGates_disjoint_amp P gs1 gs2 h1 h2 init bs,
        evalQGates_disjoint_amp P gs1 gs2 h1 h2 init (setList W b bs),
        hset1 bs, hset2 bs]
    dsimp only [f1, f2, st1, st2]
    cases matchesList S1 (projBits S1 W a) (maskBits P bs init) <;>
    cases matchesList S2 (projBits S2 W a) (maskBits (fun u => !P u) bs init) <;>
    simp only [Bool.false_and, Bool.and_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
               Int.zero_mul, Int.mul_zero]
    rw [Int.mul_assoc, Int.mul_left_comm (st2.amp (maskBits (fun u => !P u) bs init)), ← Int.mul_assoc]
  have htr := CutwidthCore.sumOverInt_congr hterm
  rw [htr, sumOverInt_mask_factor P init f1 f2]
  congr 1
  · apply CutwidthCore.sumOverInt_congr; intro bs
    cases hag : agreesOutside P bs init
    · simp only [Bool.false_eq_true, ↓reduceIte, f1]
      have hz := evalQGates_amp_zero_outside P gs1 h1 init bs hag
      by_cases hm : matchesList S1 (projBits S1 W a) bs = true <;> simp [hm, hz]
    · simp [f1, st1]
  · apply CutwidthCore.sumOverInt_congr; intro bs
    cases hag : agreesOutside (fun u => !P u) bs init
    · simp only [Bool.false_eq_true, ↓reduceIte, f2]
      have hz := evalQGates_amp_zero_outside (fun u => !P u) gs2 h2 init bs hag
      by_cases hm : matchesList S2 (projBits S2 W a) bs = true <;> simp [hm, hz]
    · simp [f2, st2]

/-- **Acceptance-weight factorization** when `gs2` acts on wires disjoint from `gs1` and `out`. -/
theorem acceptWeight_disjoint_append {m : Nat} (P : Fin m → Bool)
    (gs1 gs2 : List (QGate m))
    (h1 : gatesWithin P gs1) (h2 : gatesWithin (fun w => !P w) gs2)
    (init : Bits m) (out : Fin m) (hout : P out = true) :
    acceptWeight (evalQGates (gs1 ++ gs2) (basisState init)) out =
      acceptWeight (evalQGates gs1 (basisState init)) out * 2 ^ hCount gs2 := by
  let st1 := evalQGates gs1 (basisState init)
  let st2 := evalQGates gs2 (basisState init)
  have hsq : ∀ z : Int, ((z.natAbs ^ 2 : Nat) : Int) = z * z := fun z => by
    have := Int.natAbs_mul_self (a := z)
    rw [Nat.pow_two]; exact_mod_cast this
  have hL : (acceptWeight (evalQGates (gs1 ++ gs2) (basisState init)) out : Int) =
      CutwidthCore.sumOverInt m (fun bs =>
        if bs.get out then
          (evalQGates (gs1 ++ gs2) (basisState init)).amp bs *
          (evalQGates (gs1 ++ gs2) (basisState init)).amp bs
        else 0) := by
    unfold acceptWeight
    rw [← CutwidthCore.sumOverInt_ofNat]
    apply CutwidthCore.sumOverInt_congr; intro bs
    cases bs.get out <;> simp [hsq]
  let f1 : Bits m → Int := fun bs => if bs.get out then st1.amp bs * st1.amp bs else 0
  let f2 : Bits m → Int := fun bs => st2.amp bs * st2.amp bs
  have hterm : ∀ bs : Bits m,
      (if bs.get out then
        (evalQGates (gs1 ++ gs2) (basisState init)).amp bs *
        (evalQGates (gs1 ++ gs2) (basisState init)).amp bs
      else 0) =
      f1 (maskBits P bs init) * f2 (maskBits (fun u => !P u) bs init) := by
    intro bs
    rw [evalQGates_disjoint_amp P gs1 gs2 h1 h2 init bs]
    dsimp only [f1, f2, st1, st2]
    rw [get_maskBits, hout, ite_eq_left rfl]
    cases bs.get out <;> simp only [Bool.false_eq_true, ↓reduceIte, Int.zero_mul]
    rw [Int.mul_assoc, Int.mul_left_comm (st2.amp (maskBits (fun u => !P u) bs init)), ← Int.mul_assoc]
  have hF : (acceptWeight (evalQGates (gs1 ++ gs2) (basisState init)) out : Int) =
      (acceptWeight st1 out : Int) * (stateNormSq st2 : Int) := by
    have htr := CutwidthCore.sumOverInt_congr hterm
    rw [hL, htr, sumOverInt_mask_factor P init f1 f2]
    congr 1
    · unfold acceptWeight
      rw [← CutwidthCore.sumOverInt_ofNat]
      apply CutwidthCore.sumOverInt_congr; intro bs
      cases hag : agreesOutside P bs init
      · have hz := evalQGates_amp_zero_outside P gs1 h1 init bs hag
        cases bs.get out <;> simp [f1, st1, hz]
      · cases hb : bs.get out <;> simp [f1, st1, hb, hsq]
    · unfold stateNormSq
      rw [← CutwidthCore.sumOverInt_ofNat]
      apply CutwidthCore.sumOverInt_congr; intro bs
      cases hag : agreesOutside (fun u => !P u) bs init
      · have hz := evalQGates_amp_zero_outside (fun u => !P u) gs2 h2 init bs hag
        simp [f2, st2, hz]
      · simp [f2, st2, hsq]
  rw [stateNormSq_evalQGates_basisState] at hF
  exact Int.ofNat.inj hF

/-! ## 2. Step-Indexed Forest / Contraction-Tree Dynamics & `treewidth ≤ cutwidth` -/

/-- The 1 to 3 wires touched by a gate `g`. -/
def gateWires {m : Nat} : QGate m → List (Fin m)
  | .x t => [t]
  | .h t => [t]
  | .cnot c t _ => [c, t]
  | .toffoli a b t _ _ => [a, b, t]

theorem mem_gateWires_iff {m : Nat} (w : Fin m) (g : QGate m) :
    w ∈ gateWires g ↔ gateTouches w g = true := by
  cases g <;> simp [gateWires, gateTouches, or_assoc]

/-- Deduplicated insertion of an optional parent component index. -/
def addParent (ps : List Nat) : Option Nat → List Nat
  | none => ps
  | some s => if s ∈ ps then ps else ps ++ [s]

theorem mem_addParent {ps : List Nat} {o : Option Nat} {s : Nat} :
    s ∈ addParent ps o ↔ s ∈ ps ∨ o = some s := by
  cases o with
  | none => simp [addParent]
  | some k =>
    unfold addParent
    by_cases hk : k ∈ ps
    · simp only [hk, ↓reduceIte, Option.some.injEq]
      constructor
      · intro h; exact Or.inl h
      · intro h; rcases h with h | rfl; exact h; exact hk
    · simp only [hk, ↓reduceIte, List.mem_append, List.mem_singleton, Option.some.injEq, eq_comm]

theorem addParent_nodup {ps : List Nat} (hnd : ps.Nodup) (o : Option Nat) :
    (addParent ps o).Nodup := by
  cases o with
  | none => exact hnd
  | some k =>
    unfold addParent
    by_cases hk : k ∈ ps
    · simp [hk, hnd]
    · simp only [hk, ↓reduceIte]
      rw [List.nodup_append]
      exact ⟨hnd, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, fun a ha b hb => by
        rw [List.mem_singleton.mp hb]; intro heq; exact hk (heq ▸ ha)⟩

theorem addParent_length_le (ps : List Nat) (o : Option Nat) :
    (addParent ps o).length ≤ ps.length + 1 := by
  cases o with
  | none => simp [addParent]
  | some k => unfold addParent; by_cases hk : k ∈ ps <;> simp [hk]

/-- The at most 3 distinct active parent component steps merged by gate `g`. -/
def stepParents {m : Nat} (own : Fin m → Option Nat) (g : QGate m) : List Nat :=
  (gateWires g).foldl (fun ps w => addParent ps (own w)) []

theorem stepParents_nodup {m : Nat} (own : Fin m → Option Nat) (g : QGate m) :
    (stepParents own g).Nodup := by
  unfold stepParents
  suffices ∀ (ws : List (Fin m)) (acc : List Nat), acc.Nodup →
      (ws.foldl (fun ps w => addParent ps (own w)) acc).Nodup from
    this (gateWires g) [] List.nodup_nil
  intro ws
  induction ws with
  | nil => intro acc h; exact h
  | cons w rest ih => intro acc h; exact ih (addParent acc (own w)) (addParent_nodup h (own w))

theorem mem_stepParents_iff {m : Nat} (own : Fin m → Option Nat) (g : QGate m) (s : Nat) :
    s ∈ stepParents own g ↔ ∃ w : Fin m, gateTouches w g = true ∧ own w = some s := by
  unfold stepParents
  suffices ∀ (ws : List (Fin m)) (acc : List Nat),
      s ∈ ws.foldl (fun ps w => addParent ps (own w)) acc ↔
        s ∈ acc ∨ ∃ w ∈ ws, own w = some s by
    rw [this (gateWires g) []]
    simp only [List.not_mem_nil, false_or]
    constructor
    · rintro ⟨w, hw, ho⟩; exact ⟨w, (mem_gateWires_iff w g).mp hw, ho⟩
    · rintro ⟨w, hw, ho⟩; exact ⟨w, (mem_gateWires_iff w g).mpr hw, ho⟩
  intro ws
  induction ws with
  | nil => intro acc; simp
  | cons w rest ih =>
    intro acc
    simp only [List.foldl_cons, ih, mem_addParent, List.mem_cons]
    constructor
    · rintro ((h | h) | ⟨u, hu, ho⟩)
      · exact Or.inl h
      · exact Or.inr ⟨w, Or.inl rfl, h⟩
      · exact Or.inr ⟨u, Or.inr hu, ho⟩
    · rintro (h | ⟨u, rfl | hu, ho⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ho)
      · exact Or.inr ⟨u, hu, ho⟩

theorem stepParents_length_le {m : Nat} (own : Fin m → Option Nat) (g : QGate m) :
    (stepParents own g).length ≤ 3 := by
  unfold stepParents
  have h1 : ∀ (ws : List (Fin m)) (acc : List Nat),
      (ws.foldl (fun ps w => addParent ps (own w)) acc).length ≤ acc.length + ws.length := by
    intro ws; induction ws with
    | nil => intro acc; simp
    | cons w rest ih =>
      intro acc
      have h := ih (addParent acc (own w))
      have h2 := addParent_length_le acc (own w)
      simp only [List.foldl_cons, List.length_cons] at h ⊢; omega
  have hg : (gateWires g).length ≤ 3 := by cases g <;> simp [gateWires]
  have := h1 (gateWires g) []
  simp only [List.length_nil, Nat.zero_add] at this
  omega

/-- Working-bag wire predicate at a contraction step: touched by `g` or owned by a parent of `g`. -/
def stepWorkPred {m : Nat} (own : Fin m → Option Nat) (g : QGate m) (w : Fin m) : Bool :=
  gateTouches w g || match own w with | none => false | some s => decide (s ∈ stepParents own g)

/-- Working bag of wires active during gate `g`. -/
def stepWorkBag {m : Nat} (own : Fin m → Option Nat) (g : QGate m) : List (Fin m) :=
  (List.finRange m).filter (stepWorkPred own g)

/-- Surviving-boundary predicate after gate `t`: in `workBag` and needed by `output` or gates `> t`. -/
def stepOutPred {n : Nat} (c : QuantumCircuit n) (t : Nat)
    (own : Fin (n + c.ancillas) → Option Nat) (g : QGate (n + c.ancillas))
    (w : Fin (n + c.ancillas)) : Bool :=
  stepWorkPred own g w && (decide (w = c.output) || gatesTouch w (c.gates.drop (t + 1)))

/-- Surviving boundary bag after gate `t`. -/
def stepOutBag {n : Nat} (c : QuantumCircuit n) (t : Nat)
    (own : Fin (n + c.ancillas) → Option Nat) (g : QGate (n + c.ancillas)) : List (Fin (n + c.ancillas)) :=
  (List.finRange (n + c.ancillas)).filter (stepOutPred c t own g)

/-- Updated ownership map after gate `t`. -/
def stepOwner {n : Nat} (c : QuantumCircuit n) (t : Nat)
    (own : Fin (n + c.ancillas) → Option Nat) (g : QGate (n + c.ancillas))
    (w : Fin (n + c.ancillas)) : Option Nat :=
  if stepWorkPred own g w then
    if decide (w = c.output) || gatesTouch w (c.gates.drop (t + 1)) then some t else none
  else own w

/-- Component ownership map before step `t`. -/
def ownerAt {n : Nat} (c : QuantumCircuit n) : Nat → (Fin (n + c.ancillas) → Option Nat)
  | 0 => fun _ => none
  | t + 1 =>
    match c.gates[t]? with
    | none => ownerAt c t
    | some g => stepOwner c t (ownerAt c t) g

/-- Parent component steps merged at step `t`. -/
def parentsAt {n : Nat} (c : QuantumCircuit n) (t : Nat) : List Nat :=
  match c.gates[t]? with
  | none => []
  | some g => stepParents (ownerAt c t) g

/-- Working bag at step `t`. -/
def workBagAt {n : Nat} (c : QuantumCircuit n) (t : Nat) : List (Fin (n + c.ancillas)) :=
  match c.gates[t]? with
  | none => []
  | some g => stepWorkBag (ownerAt c t) g

/-- Surviving boundary bag produced by step `t`. -/
def outBagAt {n : Nat} (c : QuantumCircuit n) (t : Nat) : List (Fin (n + c.ancillas)) :=
  match c.gates[t]? with
  | none => []
  | some g => stepOutBag c t (ownerAt c t) g

/-- **Contraction treewidth** of a quantum circuit: maximum working-bag size over all steps. -/
def treewidth {n : Nat} (c : QuantumCircuit n) : Nat :=
  ((List.range c.gates.length).map (fun t => (workBagAt c t).length)).foldl max 0

theorem workBagAt_nodup {n : Nat} (c : QuantumCircuit n) (t : Nat) :
    (workBagAt c t).Nodup := by
  unfold workBagAt
  cases c.gates[t]? with
  | none => exact List.nodup_nil
  | some g => exact (List.nodup_finRange _).filter _

theorem outBagAt_nodup {n : Nat} (c : QuantumCircuit n) (t : Nat) :
    (outBagAt c t).Nodup := by
  unfold outBagAt
  cases c.gates[t]? with
  | none => exact List.nodup_nil
  | some g => exact (List.nodup_finRange _).filter _

theorem outBagAt_sub_workBagAt {n : Nat} (c : QuantumCircuit n) (t : Nat)
    {w : Fin (n + c.ancillas)} (hw : w ∈ outBagAt c t) :
    w ∈ workBagAt c t := by
  unfold outBagAt workBagAt at *
  cases hg : c.gates[t]? with
  | none => simp [hg] at hw
  | some g =>
    simp only [hg, stepOutBag, stepWorkBag, stepOutPred, List.mem_filter, Bool.and_eq_true] at hw ⊢
    exact ⟨hw.1, hw.2.1⟩

private theorem foldl_max_ge (l : List Nat) (acc : Nat) :
    acc ≤ l.foldl max acc ∧ ∀ x ∈ l, x ≤ l.foldl max acc := by
  induction l generalizing acc with
  | nil => exact ⟨Nat.le_refl _, fun _ h => nomatch h⟩
  | cons a r ih =>
    have ⟨hacc, hmem⟩ := ih (max acc a)
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) hacc, fun x hx => ?_⟩
    cases List.mem_cons.mp hx with
    | inl h => subst h; exact Nat.le_trans (Nat.le_max_right _ _) hacc
    | inr h => exact hmem x h

private theorem foldl_max_le (l : List Nat) (acc K : Nat) (hacc : acc ≤ K) (h : ∀ x ∈ l, x ≤ K) :
    l.foldl max acc ≤ K := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons a r ih =>
    exact ih (max acc a) (Nat.max_le.mpr ⟨hacc, h a (List.mem_cons_self ..)⟩)
      (fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem workBagAt_le_treewidth {n : Nat} (c : QuantumCircuit n) {t : Nat} (ht : t < c.gates.length) :
    (workBagAt c t).length ≤ treewidth c := by
  unfold treewidth
  exact (foldl_max_ge _ 0).2 _ (List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩)

theorem outBagAt_le_treewidth {n : Nat} (c : QuantumCircuit n) {t : Nat} (ht : t < c.gates.length) :
    (outBagAt c t).length ≤ treewidth c := by
  have hle : (outBagAt c t).length ≤ (workBagAt c t).length := by
    unfold outBagAt workBagAt
    cases hg : c.gates[t]? with
    | none => simp
    | some g =>
      simp only [stepOutBag, stepWorkBag]
      have hfilt : ∀ (l : List (Fin (n + c.ancillas))) (p q : Fin (n + c.ancillas) → Bool),
          (∀ x, p x = true → q x = true) → (l.filter p).length ≤ (l.filter q).length := by
        intro l p q hpq
        induction l with
        | nil => simp
        | cons a r ih =>
          simp only [List.filter_cons]
          cases hp : p a
          · cases q a <;> simp <;> omega
          · rw [hpq a hp]; simp [ih]
      exact hfilt _ _ _ (fun w hw => ((Bool.and_eq_true _ _).mp hw).1)
  exact Nat.le_trans hle (workBagAt_le_treewidth c ht)

theorem treewidth_le_of_forall {n : Nat} (c : QuantumCircuit n) (K : Nat)
    (h : ∀ t, t < c.gates.length → (workBagAt c t).length ≤ K) :
    treewidth c ≤ K := by
  unfold treewidth
  apply foldl_max_le _ 0 K (Nat.zero_le K)
  intro x hx
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
  exact h t (List.mem_range.mp ht)

/-- Every wire with an active owner at step `t` is in `activeFrontier c t`. -/
theorem ownerAt_some_mem_activeFrontier {n : Nat} (c : QuantumCircuit n) :
    ∀ t (w : Fin (n + c.ancillas)), (ownerAt c t w).isSome = true → w ∈ activeFrontier c t := by
  intro t
  induction t with
  | zero => intro w hw; simp [ownerAt] at hw
  | succ t ih =>
    intro w hw
    simp only [ownerAt] at hw
    cases hg : c.gates[t]? with
    | none =>
      rw [hg] at hw
      have hge : c.gates.length ≤ t := by
        by_cases hlt : t < c.gates.length
        · have := List.getElem?_eq_getElem hlt; rw [hg] at this; cases this
        · omega
      have hmem := ih w hw
      rw [mem_activeFrontier] at hmem ⊢
      simp only [activePred, List.take_of_length_le hge, List.take_of_length_le (Nat.le_succ_of_le hge),
        List.drop_of_length_le hge, List.drop_of_length_le (Nat.le_succ_of_le hge)] at hmem ⊢
      exact hmem
    | some g =>
      rw [hg] at hw
      have ht : t < c.gates.length := by
        by_cases hlt : t < c.gates.length
        · exact hlt
        · rw [List.getElem?_eq_none (by omega)] at hg; cases hg
      have hgt : c.gates[t] = g := by
        have := List.getElem?_eq_getElem ht; rw [hg] at this; exact Option.some.inj this.symm
      unfold stepOwner at hw
      by_cases hwp : stepWorkPred (ownerAt c t) g w = true
      · simp only [hwp, ↓reduceIte] at hw
        by_cases hfut : (decide (w = c.output) || gatesTouch w (c.gates.drop (t + 1))) = true
        · rw [mem_activeFrontier]
          unfold activePred
          rw [Bool.and_eq_true]
          refine ⟨?_, by rw [Bool.or_comm]; exact hfut⟩
          have htake : c.gates.take (t + 1) = c.gates.take t ++ [g] := by
            rw [List.take_succ_eq_append_getElem ht, hgt]
          rw [htake, gatesTouch_append, gatesTouch_cons, gatesTouch_nil, Bool.or_false, Bool.or_eq_true]
          unfold stepWorkPred at hwp
          rw [Bool.or_eq_true] at hwp
          cases hwp with
          | inl hgt' => exact Or.inr hgt'
          | inr hown =>
            cases ho : ownerAt c t w with
            | none => rw [ho] at hown; cases hown
            | some s =>
              have hact := ih w (by rw [ho]; rfl)
              rw [mem_activeFrontier] at hact
              exact Or.inl ((Bool.and_eq_true _ _).mp hact).1
        · simp [hfut] at hw
      · simp only [hwp, Bool.false_eq_true, ↓reduceIte] at hw
        have hact := ih w hw
        have hne_g : gateTouches w g = false := by
          cases ht' : gateTouches w g
          · rfl
          · exfalso; apply hwp; unfold stepWorkPred; rw [ht']; rfl
        rw [mem_activeFrontier] at hact ⊢
        unfold activePred at hact ⊢
        rw [Bool.and_eq_true] at hact ⊢
        have htake : c.gates.take (t + 1) = c.gates.take t ++ [g] := by
          rw [List.take_succ_eq_append_getElem ht, hgt]
        have hdrop : c.gates.drop t = g :: c.gates.drop (t + 1) := by
          rw [← hgt]; exact List.drop_eq_getElem_cons ht
        refine ⟨?_, ?_⟩
        · rw [htake, gatesTouch_append, hact.1]; rfl
        · rw [hdrop, gatesTouch_cons, hne_g, Bool.false_or] at hact
          exact hact.2

/-- **Strict generalization of 1D linear `Cutwidth`:**
    Every quantum circuit satisfies `treewidth c ≤ cutwidth c`. -/
theorem treewidth_le_cutwidth {n : Nat} (c : QuantumCircuit n) :
    treewidth c ≤ cutwidth c := by
  apply treewidth_le_of_forall
  intro t ht
  have hsub : ∀ w, w ∈ workBagAt c t → w ∈ workFrontier c t := by
    intro w hw
    unfold workBagAt at hw
    rw [List.getElem?_eq_getElem ht] at hw
    simp only [stepWorkBag, List.mem_filter] at hw
    rw [mem_workFrontier]
    unfold workPred
    rw [Bool.or_eq_true]
    unfold stepWorkPred at hw
    rw [Bool.or_eq_true] at hw
    cases hw.2 with
    | inl hgt =>
      have hmem := gateTouches_mem_workFrontier c ht w hgt
      rw [mem_workFrontier] at hmem
      unfold workPred at hmem
      exact (Bool.or_eq_true _ _).mp hmem
    | inr hown =>
      cases ho : ownerAt c t w with
      | none => rw [ho] at hown; cases hown
      | some s =>
        have hact := ownerAt_some_mem_activeFrontier c t w (by rw [ho]; rfl)
        rw [mem_activeFrontier] at hact
        exact Or.inl hact
  have hlen : (workBagAt c t).length ≤ (workFrontier c t).length := by
    unfold workBagAt workFrontier
    rw [List.getElem?_eq_getElem ht]
    simp only [stepWorkBag]
    have hfilt : ∀ (l : List (Fin (n + c.ancillas))) (p q : Fin (n + c.ancillas) → Bool),
        (∀ x ∈ l, p x = true → q x = true) → (l.filter p).length ≤ (l.filter q).length := by
      intro l p q hpq
      induction l with
      | nil => simp
      | cons a r ih =>
        simp only [List.filter_cons]
        cases hp : p a
        · have hrec := ih (fun x hx => hpq x (List.mem_cons_of_mem _ hx))
          cases q a <;> simp <;> omega
        · rw [hpq a (List.mem_cons_self ..) hp]
          simp [ih (fun x hx => hpq x (List.mem_cons_of_mem _ hx))]
    apply hfilt
    intro w _ hw
    have hmem : w ∈ workBagAt c t := by
      unfold workBagAt; rw [List.getElem?_eq_getElem ht]
      exact List.mem_filter.mpr ⟨List.mem_finRange w, hw⟩
    have := hsub w hmem
    rw [mem_workFrontier] at this
    exact this
  exact Nat.le_trans hlen (workFrontier_le_cutwidth c ht)

/-! ## 3. Contraction-Tree Invariants, Component Gate Lists & Commutation Equivalence -/

theorem ownerAt_lt {n : Nat} (c : QuantumCircuit n) :
    ∀ t (w : Fin (n + c.ancillas)) s, ownerAt c t w = some s → s < t := by
  intro t
  induction t with
  | zero => intro w s h; simp [ownerAt] at h
  | succ t ih =>
    intro w s h
    simp only [ownerAt] at h
    cases hg : c.gates[t]? with
    | none => rw [hg] at h; exact Nat.lt_succ_of_lt (ih w s h)
    | some g =>
      rw [hg] at h
      unfold stepOwner at h
      by_cases hwp : stepWorkPred (ownerAt c t) g w = true
      · simp only [hwp, ↓reduceIte] at h
        by_cases hfut : (decide (w = c.output) || gatesTouch w (c.gates.drop (t + 1))) = true
        · simp only [hfut, ↓reduceIte, Option.some.injEq] at h; omega
        · simp [hfut] at h
      · simp only [hwp, Bool.false_eq_true, ↓reduceIte] at h
        exact Nat.lt_succ_of_lt (ih w s h)

theorem parentsAt_lt {n : Nat} (c : QuantumCircuit n) (t s : Nat) (hs : s ∈ parentsAt c t) :
    s < t := by
  unfold parentsAt at hs
  cases hg : c.gates[t]? with
  | none => simp [hg] at hs
  | some g =>
    rw [hg] at hs
    obtain ⟨w, _, ho⟩ := (mem_stepParents_iff (ownerAt c t) g s).mp hs
    exact ownerAt_lt c t w s ho

theorem parentsAt_nodup {n : Nat} (c : QuantumCircuit n) (t : Nat) :
    (parentsAt c t).Nodup := by
  unfold parentsAt
  cases c.gates[t]? with
  | none => exact List.nodup_nil
  | some g => exact stepParents_nodup (ownerAt c t) g

theorem parentsAt_length_le {n : Nat} (c : QuantumCircuit n) (t : Nat) :
    (parentsAt c t).length ≤ 3 := by
  unfold parentsAt
  cases c.gates[t]? with
  | none => simp
  | some g => exact stepParents_length_le (ownerAt c t) g

/-- Component `s` is currently active at step `t` if it still owns at least one wire. -/
def isActive {n : Nat} (c : QuantumCircuit n) (t s : Nat) : Prop :=
  ∃ w : Fin (n + c.ancillas), ownerAt c t w = some s

theorem ownerAt_not_eq_of_mem_parents {n : Nat} (c : QuantumCircuit n) (t s : Nat)
    (hs : s ∈ parentsAt c t) (w : Fin (n + c.ancillas)) :
    ownerAt c (t + 1) w ≠ some s := by
  have hlt : s < t := parentsAt_lt c t s hs
  unfold parentsAt at hs
  cases hg : c.gates[t]? with
  | none => simp [hg] at hs
  | some g =>
    rw [hg] at hs
    simp only [ownerAt, hg, stepOwner]
    by_cases hwp : stepWorkPred (ownerAt c t) g w = true
    · simp only [hwp, ↓reduceIte]
      by_cases hfut : (decide (w = c.output) || gatesTouch w (c.gates.drop (t + 1))) = true
      · simp only [hfut, ↓reduceIte, ne_eq, Option.some.injEq]; omega
      · simp [hfut]
    · simp only [hwp, Bool.false_eq_true, ↓reduceIte]
      intro ho
      apply hwp
      unfold stepWorkPred
      have hs' : s ∈ stepParents (ownerAt c t) g := by simpa [hg] using hs
      simp [ho, hs']

theorem ownerAt_eq_outBag {n : Nat} (c : QuantumCircuit n) :
    ∀ t s, isActive c t s → ∀ w, ownerAt c t w = some s ↔ w ∈ outBagAt c s := by
  intro t
  induction t with
  | zero => intro s ⟨w, hw⟩; simp [ownerAt] at hw
  | succ t ih =>
    intro s hact w
    by_cases hst : s = t
    · subst hst
      obtain ⟨w0, hw0⟩ := hact
      simp only [ownerAt] at hw0 ⊢
      cases hg : c.gates[s]? with
      | none =>
        rw [hg] at hw0
        have := ownerAt_lt c s w0 s hw0
        omega
      | some g =>
        simp only [stepOwner, outBagAt, hg, stepOutBag, stepOutPred, List.mem_filter,
          List.mem_finRange, true_and, Bool.and_eq_true]
        by_cases hwp : stepWorkPred (ownerAt c s) g w = true
        · by_cases hfut : (decide (w = c.output) || gatesTouch w (c.gates.drop (s + 1))) = true
          · simp [hwp, hfut]
          · simp [hwp, hfut]
        · simp only [hwp, Bool.false_eq_true, ↓reduceIte, false_and, iff_false]
          intro ho; have := ownerAt_lt c s w s ho; omega
    · have hnotp : s ∉ parentsAt c t := by
        intro hp
        obtain ⟨w0, hw0⟩ := hact
        exact ownerAt_not_eq_of_mem_parents c t s hp w0 hw0
      have hpres : ∀ u, ownerAt c (t + 1) u = some s ↔ ownerAt c t u = some s := by
        intro u
        simp only [ownerAt]
        cases hg : c.gates[t]? with
        | none => rfl
        | some g =>
          simp only [stepOwner]
          by_cases hwp : stepWorkPred (ownerAt c t) g u = true
          · simp only [hwp, ↓reduceIte]
            constructor
            · intro h
              by_cases hfut : (decide (u = c.output) || gatesTouch u (c.gates.drop (t + 1))) = true
              · simp only [hfut, ↓reduceIte, Option.some.injEq] at h; exact absurd h.symm hst
              · simp [hfut] at h
            · intro ho
              exfalso
              unfold stepWorkPred at hwp
              rw [ho, Bool.or_eq_true] at hwp
              cases hwp with
              | inl hgt =>
                apply hnotp
                unfold parentsAt; rw [hg]
                exact (mem_stepParents_iff (ownerAt c t) g s).mpr ⟨u, hgt, ho⟩
              | inr hmem =>
                apply hnotp
                unfold parentsAt; rw [hg]
                exact of_decide_eq_true hmem
          · simp [hwp]
      have hact' : isActive c t s := by
        obtain ⟨w0, hw0⟩ := hact
        exact ⟨w0, (hpres w0).mp hw0⟩
      rw [hpres w]
      exact ih s hact' w

theorem ownerAt_future_need {n : Nat} (c : QuantumCircuit n) :
    ∀ t w s, ownerAt c t w = some s →
      w = c.output ∨ gatesTouch w (c.gates.drop t) = true := by
  intro t w s ho
  have hact := ownerAt_some_mem_activeFrontier c t w (by rw [ho]; rfl)
  rw [mem_activeFrontier] at hact
  unfold activePred at hact
  have h2 := ((Bool.and_eq_true _ _).mp hact).2
  rw [Bool.or_eq_true, decide_eq_true_eq] at h2
  exact h2.symm

theorem outBagAt_final_eq_singleton {n : Nat} (c : QuantumCircuit n) {t_out : Nat}
    (ho : ownerAt c c.gates.length c.output = some t_out) :
    outBagAt c t_out = [c.output] := by
  have hact : isActive c c.gates.length t_out := ⟨c.output, ho⟩
  have hmem : c.output ∈ outBagAt c t_out := (ownerAt_eq_outBag c c.gates.length t_out hact c.output).mp ho
  have hall : ∀ w ∈ outBagAt c t_out, w = c.output := by
    intro w hw
    have how := (ownerAt_eq_outBag c c.gates.length t_out hact w).mpr hw
    rcases ownerAt_future_need c c.gates.length w t_out how with rfl | hgt
    · rfl
    · rw [List.drop_of_length_le (Nat.le_refl _), gatesTouch_nil] at hgt; cases hgt
  have hnd := outBagAt_nodup c t_out
  cases hb : outBagAt c t_out with
  | nil => rw [hb] at hmem; cases hmem
  | cons a r =>
    have ha : a = c.output := hall a (by rw [hb]; exact List.mem_cons_self ..)
    subst ha
    cases r with
    | nil => rfl
    | cons b r' =>
      rw [hb, List.nodup_cons] at hnd
      have hb_eq : b = c.output := hall b (by rw [hb]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
      exact absurd (hb_eq ▸ List.mem_cons_self ..) hnd.1

/-- Gates belonging to component `t`'s contraction subtree (in contraction order). -/
def compGatesAt {n : Nat} (c : QuantumCircuit n) (t : Nat) : List (QGate (n + c.ancillas)) :=
  match c.gates[t]? with
  | none => []
  | some g =>
    ((parentsAt c t).attach.flatMap fun ⟨s, hs⟩ =>
      have : s < t := parentsAt_lt c t s hs
      compGatesAt c s) ++ [g]
termination_by t

/-- Number of Hadamard gates in component `t`'s contraction subtree. -/
def compHAt {n : Nat} (c : QuantumCircuit n) (t : Nat) : Nat :=
  hCount (compGatesAt c t)

private theorem hCount_append {m : Nat} (l1 l2 : List (QGate m)) :
    hCount (l1 ++ l2) = hCount l1 + hCount l2 := by
  induction l1 with
  | nil => simp [hCount]
  | cons g r ih => cases g <;> simp [hCount, ih] <;> omega

private theorem hCount_flatMap {α : Type} {m : Nat} (l : List α) (f : α → List (QGate m)) :
    hCount (l.flatMap f) = (l.map (fun x => hCount (f x))).sum := by
  induction l with
  | nil => simp [hCount]
  | cons a r ih => simp [List.flatMap_cons, hCount_append, ih]

theorem compGatesAt_eq {n : Nat} (c : QuantumCircuit n) {t : Nat} (ht : t < c.gates.length) :
    compGatesAt c t = (parentsAt c t).flatMap (compGatesAt c) ++ [c.gates[t]] := by
  rw [compGatesAt]
  simp only [List.getElem?_eq_getElem ht]
  congr 1
  have hfm : ∀ (l : List Nat) (h : ∀ s ∈ l, s < t),
      (l.attach.flatMap fun ⟨s, hs⟩ => compGatesAt c s) = l.flatMap (compGatesAt c) := by
    intro l h
    induction l with
    | nil => rfl
    | cons a r ih =>
      simp only [List.attach_cons, List.flatMap_cons, List.flatMap_map]
      exact congrArg (compGatesAt c a ++ ·) (ih (fun s hs => h s (List.mem_cons_of_mem _ hs)))
  exact hfm (parentsAt c t) (fun s hs => parentsAt_lt c t s hs)

theorem compHAt_eq {n : Nat} (c : QuantumCircuit n) {t : Nat} (ht : t < c.gates.length) :
    compHAt c t = ((parentsAt c t).map (compHAt c)).sum +
      (match c.gates[t] with | .h _ => 1 | _ => 0) := by
  unfold compHAt
  rw [compGatesAt_eq c ht, hCount_append, hCount_flatMap]
  cases c.gates[t] <;> simp [hCount]

private theorem gatesTouch_flatMap {α : Type} {m : Nat} (w : Fin m) (l : List α) (f : α → List (QGate m)) :
    gatesTouch w (l.flatMap f) = l.any (fun x => gatesTouch w (f x)) := by
  induction l with
  | nil => rfl
  | cons a r ih => simp [List.flatMap_cons, gatesTouch_append, ih]

/-- Joint inductive invariant on active components at step `t`:
    1. Every wire touched by an active component `s` is either currently owned by `s` or
       permanently eliminated (not `output`, never touched in `c.gates.drop t`, owner `none`).
    2. Distinct active components touch completely disjoint sets of wires. -/
theorem active_comp_inv {n : Nat} (c : QuantumCircuit n) :
    ∀ t,
      (∀ s, isActive c t s → ∀ w, gatesTouch w (compGatesAt c s) = true →
        ownerAt c t w = some s ∨
        (w ≠ c.output ∧ gatesTouch w (c.gates.drop t) = false ∧ ownerAt c t w = none)) ∧
      (∀ s1 s2, s1 ≠ s2 → isActive c t s1 → isActive c t s2 →
        ∀ w, gatesTouch w (compGatesAt c s1) = true → gatesTouch w (compGatesAt c s2) = false) := by
  intro t
  induction t with
  | zero =>
    exact ⟨fun s ⟨w, hw⟩ => by simp [ownerAt] at hw, fun s1 _ _ ⟨w, hw⟩ => by simp [ownerAt] at hw⟩
  | succ t ih =>
    have ⟨ihW, ihD⟩ := ih
    cases hg : c.gates[t]? with
    | none =>
      have hge : c.gates.length ≤ t := by
        by_cases hlt : t < c.gates.length
        · have := List.getElem?_eq_getElem hlt; rw [hg] at this; cases this
        · omega
      have hown : ownerAt c (t + 1) = ownerAt c t := by simp [ownerAt, hg]
      have hdrop : c.gates.drop (t + 1) = c.gates.drop t := by
        rw [List.drop_of_length_le hge, List.drop_of_length_le (Nat.le_succ_of_le hge)]
      exact ⟨by simpa [isActive, hown, hdrop] using ihW, by simpa [isActive, hown, hdrop] using ihD⟩
    | some g =>
      have ht : t < c.gates.length := by
        by_cases hlt : t < c.gates.length
        · exact hlt
        · rw [List.getElem?_eq_none (by omega)] at hg; cases hg
      have hgt : c.gates[t] = g := by
        have := List.getElem?_eq_getElem ht; rw [hg] at this; exact Option.some.inj this.symm
      have hdrop : c.gates.drop t = g :: c.gates.drop (t + 1) := by
        rw [← hgt]; exact List.drop_eq_getElem_cons ht
      have hpres : ∀ s, s ≠ t → isActive c (t + 1) s →
          s ∉ parentsAt c t ∧ isActive c t s ∧
          (∀ u, ownerAt c (t + 1) u = some s ↔ ownerAt c t u = some s) := by
        intro s hne hact
        have hnotp : s ∉ parentsAt c t := by
          intro hp; obtain ⟨w0, hw0⟩ := hact
          exact ownerAt_not_eq_of_mem_parents c t s hp w0 hw0
        have heq : ∀ u, ownerAt c (t + 1) u = some s ↔ ownerAt c t u = some s := by
          intro u
          simp only [ownerAt, hg, stepOwner]
          by_cases hwp : stepWorkPred (ownerAt c t) g u = true
          · simp only [hwp, ↓reduceIte]
            constructor
            · intro h
              by_cases hfut : (decide (u = c.output) || gatesTouch u (c.gates.drop (t + 1))) = true
              · simp only [hfut, ↓reduceIte, Option.some.injEq] at h; exact absurd h.symm hne
              · simp [hfut] at h
            · intro ho; exfalso
              unfold stepWorkPred at hwp; rw [ho, Bool.or_eq_true] at hwp
              cases hwp with
              | inl hgt' =>
                apply hnotp; unfold parentsAt; rw [hg]
                exact (mem_stepParents_iff (ownerAt c t) g s).mpr ⟨u, hgt', ho⟩
              | inr hm =>
                apply hnotp; unfold parentsAt; rw [hg]
                exact of_decide_eq_true hm
          · simp [hwp]
        obtain ⟨w0, hw0⟩ := hact
        exact ⟨hnotp, ⟨w0, (heq w0).mp hw0⟩, heq⟩
      have hpart1 : ∀ s, isActive c (t + 1) s → ∀ w, gatesTouch w (compGatesAt c s) = true →
          ownerAt c (t + 1) w = some s ∨
          (w ≠ c.output ∧ gatesTouch w (c.gates.drop (t + 1)) = false ∧ ownerAt c (t + 1) w = none) := by
        intro s hact w htw
        by_cases hst : s = t
        · subst hst
          rw [compGatesAt_eq c ht, gatesTouch_append, gatesTouch_flatMap, gatesTouch_cons,
              gatesTouch_nil, Bool.or_false, hgt, Bool.or_eq_true] at htw
          have hcase_wp : stepWorkPred (ownerAt c s) g w = true →
              ownerAt c (s + 1) w = some s ∨
              (w ≠ c.output ∧ gatesTouch w (c.gates.drop (s + 1)) = false ∧ ownerAt c (s + 1) w = none) := by
            intro hwp
            simp only [ownerAt, hg, stepOwner, hwp, ↓reduceIte]
            by_cases hfut : (decide (w = c.output) || gatesTouch w (c.gates.drop (s + 1))) = true
            · left; simp [hfut]
            · right
              have hfutF : (decide (w = c.output) || gatesTouch w (c.gates.drop (s + 1))) = false := by
                cases hf : (decide (w = c.output) || gatesTouch w (c.gates.drop (s + 1))) <;> simp_all
              have hne_o : w ≠ c.output := by
                intro heq; subst heq; simp at hfutF
              have hgt_f : gatesTouch w (c.gates.drop (s + 1)) = false := by
                cases hd : gatesTouch w (c.gates.drop (s + 1)) <;> simp [hd] at hfutF ⊢
              exact ⟨hne_o, hgt_f, by simp [hfut]⟩
          cases htw with
          | inl hp =>
            obtain ⟨p, hp_mem, htp⟩ := List.any_eq_true.mp hp
            have hp_act : isActive c s p := by
              unfold parentsAt at hp_mem; rw [hg] at hp_mem; dsimp only at hp_mem
              obtain ⟨u, _, hu⟩ := (mem_stepParents_iff (ownerAt c s) g p).mp hp_mem
              exact ⟨u, hu⟩
            rcases ihW p hp_act w htp with how | ⟨hne_o, hdropF, hnone⟩
            · apply hcase_wp
              unfold stepWorkPred; rw [how]
              have hp' : p ∈ stepParents (ownerAt c s) g := by simpa [parentsAt, hg] using hp_mem
              simp [hp']
            · rw [hdrop, gatesTouch_cons] at hdropF
              have hgtF : gateTouches w g = false := by
                cases h1 : gateTouches w g <;> simp [h1] at hdropF ⊢
              have hdrop1F : gatesTouch w (c.gates.drop (s + 1)) = false := by
                cases h2 : gatesTouch w (c.gates.drop (s + 1)) <;> simp [h2] at hdropF ⊢
              have hwpF : stepWorkPred (ownerAt c s) g w = false := by
                unfold stepWorkPred; rw [hgtF, hnone]; rfl
              right; exact ⟨hne_o, hdrop1F, by simp [ownerAt, hg, stepOwner, hwpF, hnone]⟩
          | inr hgtw =>
            apply hcase_wp; unfold stepWorkPred; rw [hgtw]; rfl
        · have ⟨_, hact_t, heq⟩ := hpres s hst hact
          rcases ihW s hact_t w htw with how | ⟨hne_o, hdropF, hnone⟩
          · left; exact (heq w).mpr how
          · rw [hdrop, gatesTouch_cons] at hdropF
            have hgtF : gateTouches w g = false := by
              cases h1 : gateTouches w g <;> simp [h1] at hdropF ⊢
            have hdrop1F : gatesTouch w (c.gates.drop (t + 1)) = false := by
              cases h2 : gatesTouch w (c.gates.drop (t + 1)) <;> simp [h2] at hdropF ⊢
            have hwpF : stepWorkPred (ownerAt c t) g w = false := by
              unfold stepWorkPred; rw [hgtF, hnone]; rfl
            right; exact ⟨hne_o, hdrop1F, by simp [ownerAt, hg, stepOwner, hwpF, hnone]⟩
      have hpart2 : ∀ s1 s2, s1 ≠ s2 → isActive c (t + 1) s1 → isActive c (t + 1) s2 →
          ∀ w, gatesTouch w (compGatesAt c s1) = true → gatesTouch w (compGatesAt c s2) = false := by
        have hdisj_t_other : ∀ s, s ≠ t → isActive c (t + 1) s →
            ∀ w, gatesTouch w (compGatesAt c t) = true → gatesTouch w (compGatesAt c s) = false := by
          intro s hne hact_s w htw
          have ⟨hnotp, hact_st, _⟩ := hpres s hne hact_s
          cases hts : gatesTouch w (compGatesAt c s) with
          | false => rfl
          | true =>
            exfalso
            rw [compGatesAt_eq c ht, gatesTouch_append, gatesTouch_flatMap, gatesTouch_cons,
                gatesTouch_nil, Bool.or_false, hgt, Bool.or_eq_true] at htw
            cases htw with
            | inl hp =>
              obtain ⟨p, hp_mem, htp⟩ := List.any_eq_true.mp hp
              have hp_ne : p ≠ s := fun heq => hnotp (heq ▸ hp_mem)
              have hp_act : isActive c t p := by
                unfold parentsAt at hp_mem; rw [hg] at hp_mem; dsimp only at hp_mem
                obtain ⟨u, _, hu⟩ := (mem_stepParents_iff (ownerAt c t) g p).mp hp_mem
                exact ⟨u, hu⟩
              have := ihD p s hp_ne hp_act hact_st w htp
              rw [hts] at this; cases this
            | inr hgtw =>
              rcases ihW s hact_st w hts with how | ⟨_, hdropF, _⟩
              · apply hnotp; unfold parentsAt; rw [hg]
                exact (mem_stepParents_iff (ownerAt c t) g s).mpr ⟨w, hgtw, how⟩
              · rw [hdrop, gatesTouch_cons, hgtw] at hdropF; cases hdropF
        intro s1 s2 hne h1 h2 w hw1
        by_cases h1t : s1 = t
        · subst h1t; exact hdisj_t_other s2 hne.symm h2 w hw1
        · by_cases h2t : s2 = t
          · subst h2t
            cases hw2 : gatesTouch w (compGatesAt c s2) with
            | false => rfl
            | true =>
              have := hdisj_t_other s1 h1t h1 w hw2
              rw [hw1] at this; cases this
          · exact ihD s1 s2 hne (hpres s1 h1t h1).2.1 (hpres s2 h2t h2).2.1 w hw1
      exact ⟨hpart1, hpart2⟩

/-- Fresh wires at step `t` (in `workBagAt c t` with `ownerAt c t w = none`) are
    untouched by all parent subcircuits. -/
theorem fresh_wire_untouched_by_parents {n : Nat} (c : QuantumCircuit n) {t : Nat}
    (ht : t < c.gates.length) {w : Fin (n + c.ancillas)}
    (hw : w ∈ workBagAt c t) (hnone : ownerAt c t w = none)
    {p : Nat} (hp : p ∈ parentsAt c t) :
    gatesTouch w (compGatesAt c p) = false := by
  cases htw : gatesTouch w (compGatesAt c p) with
  | false => rfl
  | true =>
    exfalso
    have hp_act : isActive c t p := by
      unfold parentsAt at hp; rw [List.getElem?_eq_getElem ht] at hp
      obtain ⟨u, _, hu⟩ := (mem_stepParents_iff (ownerAt c t) c.gates[t] p).mp hp
      exact ⟨u, hu⟩
    rcases (active_comp_inv c t).1 p hp_act w htw with how | ⟨_, hdropF, _⟩
    · rw [hnone] at how; cases how
    · unfold workBagAt at hw; rw [List.getElem?_eq_getElem ht] at hw
      simp only [stepWorkBag, List.mem_filter, stepWorkPred, hnone, Bool.or_false] at hw
      have hdrop : c.gates.drop t = c.gates[t] :: c.gates.drop (t + 1) := List.drop_eq_getElem_cons ht
      rw [hdrop, gatesTouch_cons, hw.2] at hdropF; cases hdropF

/-- Active component IDs before step `t`. -/
def activeComps {n : Nat} (c : QuantumCircuit n) (t : Nat) : List Nat :=
  (List.range t).filter fun s => (List.finRange (n + c.ancillas)).any fun w => ownerAt c t w == some s

/-- Dead (completely traced-out) component IDs before step `t`. -/
def deadComps {n : Nat} (c : QuantumCircuit n) (t : Nat) : List Nat :=
  (List.range t).filter fun s => (outBagAt c s).isEmpty

theorem mem_activeComps_iff {n : Nat} (c : QuantumCircuit n) (t s : Nat) :
    s ∈ activeComps c t ↔ isActive c t s := by
  unfold activeComps isActive
  simp only [List.mem_filter, List.mem_range, List.any_eq_true, List.mem_finRange, true_and, beq_iff_eq]
  constructor
  · intro ⟨_, w, hw⟩; exact ⟨w, hw⟩
  · intro ⟨w, hw⟩; exact ⟨ownerAt_lt c t w s hw, w, hw⟩

theorem activeComps_nodup {n : Nat} (c : QuantumCircuit n) (t : Nat) :
    (activeComps c t).Nodup :=
  (List.nodup_range).filter _

theorem deadComps_nodup {n : Nat} (c : QuantumCircuit n) (t : Nat) :
    (deadComps c t).Nodup :=
  (List.nodup_range).filter _

private theorem list_gates_disjoint_of_wires {m : Nat} (l1 l2 : List (QGate m))
    (h : ∀ w, gatesTouch w l1 = true → gatesTouch w l2 = false) :
    ∀ g1 ∈ l1, ∀ g2 ∈ l2, gateDisjoint g1 g2 := by
  intro g1 hg1 g2 hg2 w hw1
  have h1 : gatesTouch w l1 = true := by
    unfold gatesTouch; exact List.any_eq_true.mpr ⟨g1, hg1, hw1⟩
  have h2 := h w h1
  cases hw2 : gateTouches w g2 with
  | false => rfl
  | true =>
    have : gatesTouch w l2 = true := by unfold gatesTouch; exact List.any_eq_true.mpr ⟨g2, hg2, hw2⟩
    rw [this] at h2; cases h2

/-- Commutation of `flatMap` over pairwise wire-disjoint lists when permuting elements. -/
private theorem evalQGates_flatMap_perm {m : Nat} (f : Nat → List (QGate m))
    (l1 l2 : List Nat) (hnd1 : l1.Nodup) (hnd2 : l2.Nodup)
    (heq : ∀ x, x ∈ l1 ↔ x ∈ l2)
    (hdisj : ∀ x ∈ l1, ∀ y ∈ l1, x ≠ y → ∀ w, gatesTouch w (f x) = true → gatesTouch w (f y) = false)
    (st : QState m) :
    evalQGates (l1.flatMap f) st = evalQGates (l2.flatMap f) st := by
  induction l1 generalizing l2 st with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons b r => exact absurd ((heq b).mpr (List.mem_cons_self ..)) (List.not_mem_nil)
  | cons a r1 ih =>
    rw [List.nodup_cons] at hnd1
    have ha2 : a ∈ l2 := (heq a).mp (List.mem_cons_self ..)
    obtain ⟨pre, suf, rfl⟩ := List.append_of_mem ha2
    have hnd_ps : (pre ++ suf).Nodup := by
      rw [List.nodup_append] at hnd2 ⊢
      rw [List.nodup_cons] at hnd2
      exact ⟨hnd2.1, hnd2.2.1.2, fun x hx y hy => hnd2.2.2 x hx y (List.mem_cons_of_mem _ hy)⟩
    have ha_not_pre : a ∉ pre := by
      rw [List.nodup_append] at hnd2
      intro h; exact hnd2.2.2 a h a (List.mem_cons_self ..) rfl
    have ha_not_suf : a ∉ suf := by
      rw [List.nodup_append, List.nodup_cons] at hnd2
      exact hnd2.2.1.1
    have heq' : ∀ x, x ∈ r1 ↔ x ∈ pre ++ suf := by
      intro x
      have hx := heq x
      simp only [List.mem_cons, List.mem_append] at hx ⊢
      constructor
      · intro hr
        have hne : x ≠ a := fun e => hnd1.1 (e ▸ hr)
        rcases hx.mp (Or.inr hr) with hp | rfl | hs
        · exact Or.inl hp
        · exact absurd rfl hne
        · exact Or.inr hs
      · intro hps
        have hne : x ≠ a := by
          rintro rfl; rcases hps with hp | hs; exact ha_not_pre hp; exact ha_not_suf hs
        rcases hx.mpr (by rcases hps with hp | hs; exact Or.inl hp; exact Or.inr (Or.inr hs)) with rfl | hr
        · exact absurd rfl hne
        · exact hr
    have hcomm : evalQGates (pre.flatMap f ++ f a) st = evalQGates (f a ++ pre.flatMap f) st := by
      apply evalQGates_comm_list
      apply list_gates_disjoint_of_wires
      intro w hpre
      rw [gatesTouch_flatMap] at hpre
      obtain ⟨x, hx_pre, htx⟩ := List.any_eq_true.mp hpre
      have hx_ne : x ≠ a := fun e => ha_not_pre (e ▸ hx_pre)
      have hx_l1 : x ∈ a :: r1 := (heq x).mpr (List.mem_append_left _ hx_pre)
      exact hdisj x hx_l1 a (List.mem_cons_self ..) hx_ne w htx
    rw [List.flatMap_cons, List.flatMap_append, List.flatMap_cons, evalQGates_append (f a),
        ← List.append_assoc, evalQGates_append (pre.flatMap f ++ f a), hcomm,
        evalQGates_append (f a), ← evalQGates_append (pre.flatMap f), ← List.flatMap_append]
    exact ih (pre ++ suf) hnd1.2 hnd_ps heq'
      (fun x hx y hy hne => hdisj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hne)
      (evalQGates (f a) st)

private theorem hCount_flatMap_perm {m : Nat} (f : Nat → List (QGate m))
    (l1 l2 : List Nat) (hnd1 : l1.Nodup) (hnd2 : l2.Nodup)
    (heq : ∀ x, x ∈ l1 ↔ x ∈ l2) :
    hCount (l1.flatMap f) = hCount (l2.flatMap f) := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons b _ => exact absurd ((heq b).mpr (List.mem_cons_self ..)) List.not_mem_nil
  | cons a r1 ih =>
    rw [List.nodup_cons] at hnd1
    have ha2 : a ∈ l2 := (heq a).mp (List.mem_cons_self ..)
    obtain ⟨pre, suf, rfl⟩ := List.append_of_mem ha2
    have hnd_ps : (pre ++ suf).Nodup := by
      rw [List.nodup_append, List.nodup_cons] at hnd2
      rw [List.nodup_append]
      exact ⟨hnd2.1, hnd2.2.1.2, fun x hx y hy => hnd2.2.2 x hx y (List.mem_cons_of_mem _ hy)⟩
    have ha_not_pre : a ∉ pre := by
      rw [List.nodup_append] at hnd2; intro h; exact hnd2.2.2 a h a (List.mem_cons_self ..) rfl
    have ha_not_suf : a ∉ suf := by
      rw [List.nodup_append, List.nodup_cons] at hnd2; exact hnd2.2.1.1
    have heq' : ∀ x, x ∈ r1 ↔ x ∈ pre ++ suf := by
      intro x
      have hx := heq x
      simp only [List.mem_cons, List.mem_append] at hx ⊢
      constructor
      · intro hr
        have hne : x ≠ a := fun e => hnd1.1 (e ▸ hr)
        rcases hx.mp (Or.inr hr) with hp | rfl | hs
        · exact Or.inl hp
        · exact absurd rfl hne
        · exact Or.inr hs
      · intro hps
        have hne : x ≠ a := by rintro rfl; rcases hps with hp | hs; exact ha_not_pre hp; exact ha_not_suf hs
        rcases hx.mpr (by rcases hps with hp | hs; exact Or.inl hp; exact Or.inr (Or.inr hs)) with rfl | hr
        · exact absurd rfl hne
        · exact hr
    rw [List.flatMap_cons, List.flatMap_append, List.flatMap_cons,
        hCount_append, hCount_append, hCount_append, ih (pre ++ suf) hnd1.2 hnd_ps heq',
        List.flatMap_append, hCount_append]
    omega

/-- **Global commutation equivalence**: for every `t ≤ c.gates.length`, `c.gates.take t`
    evaluates identically to `activeComps ++ deadComps`, with all dead components completely
    eliminated and wire-disjoint from all active components. -/
theorem evalQGates_take_eq_active_dead {n : Nat} (c : QuantumCircuit n) (init : Bits (n + c.ancillas)) :
    ∀ t, t ≤ c.gates.length →
      (∀ s ∈ deadComps c t, ∀ w, gatesTouch w (compGatesAt c s) = true →
        w ≠ c.output ∧ gatesTouch w (c.gates.drop t) = false ∧ ownerAt c t w = none) ∧
      (∀ s1 ∈ activeComps c t, ∀ s2 ∈ deadComps c t,
        ∀ w, gatesTouch w (compGatesAt c s1) = true → gatesTouch w (compGatesAt c s2) = false) ∧
      evalQGates (c.gates.take t) (basisState init) =
        evalQGates ((activeComps c t).flatMap (compGatesAt c) ++ (deadComps c t).flatMap (compGatesAt c)) (basisState init) ∧
      hCount (c.gates.take t) =
        hCount ((activeComps c t).flatMap (compGatesAt c)) + hCount ((deadComps c t).flatMap (compGatesAt c)) := by
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨fun s hs => by simp [deadComps] at hs, fun s1 hs1 => by simp [activeComps] at hs1, ?_, ?_⟩
    · simp [activeComps, deadComps]
    · simp [activeComps, deadComps, hCount]
  | succ t ih =>
    intro ht1
    have ht : t < c.gates.length := Nat.lt_of_succ_le ht1
    have ⟨ihDeadW, ihAD, ihEval, ihH⟩ := ih (Nat.le_of_lt ht)
    have hgt : c.gates[t]? = some c.gates[t] := List.getElem?_eq_getElem ht
    have hdrop : c.gates.drop t = c.gates[t] :: c.gates.drop (t + 1) := List.drop_eq_getElem_cons ht
    have htake : c.gates.take (t + 1) = c.gates.take t ++ [c.gates[t]] := List.take_succ_eq_append_getElem ht
    -- Every parent of step t is active at step t
    have hp_act : ∀ p ∈ parentsAt c t, p ∈ activeComps c t := by
      intro p hp
      rw [mem_activeComps_iff]
      unfold parentsAt at hp; rw [hgt] at hp
      obtain ⟨w, _, ho⟩ := (mem_stepParents_iff (ownerAt c t) c.gates[t] p).mp hp
      exact ⟨w, ho⟩
    -- Non-parent active components at t are exactly the active components < t at t + 1
    let remAct := (activeComps c t).filter (fun s => !decide (s ∈ parentsAt c t))
    have hrem_nd : remAct.Nodup := (activeComps_nodup c t).filter _
    have hp_nd : (parentsAt c t).Nodup := parentsAt_nodup c t
    have hact_split_nd : (remAct ++ parentsAt c t).Nodup := by
      rw [List.nodup_append]
      exact ⟨hrem_nd, hp_nd, fun a ha b hb heq => by
        subst heq; simp only [remAct, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at ha
        exact ha.2 hb⟩
    have hact_split_eq : ∀ x, x ∈ activeComps c t ↔ x ∈ remAct ++ parentsAt c t := by
      intro x
      simp only [List.mem_append, remAct, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
      constructor
      · intro hx; by_cases hp : x ∈ parentsAt c t; exact Or.inr hp; exact Or.inl ⟨hx, hp⟩
      · rintro (⟨hx, _⟩ | hp); exact hx; exact hp_act x hp
    have hact_disj : ∀ x ∈ activeComps c t, ∀ y ∈ activeComps c t, x ≠ y →
        ∀ w, gatesTouch w (compGatesAt c x) = true → gatesTouch w (compGatesAt c y) = false := by
      intro x hx y hy hne w hw
      exact (active_comp_inv c t).2 x y hne ((mem_activeComps_iff c t x).mp hx) ((mem_activeComps_iff c t y).mp hy) w hw
    -- Permute activeComps c t to remAct ++ parentsAt c t
    have hperm_eval := evalQGates_flatMap_perm (compGatesAt c) (activeComps c t) (remAct ++ parentsAt c t)
      (activeComps_nodup c t) hact_split_nd hact_split_eq hact_disj (basisState init)
    have hperm_h := hCount_flatMap_perm (compGatesAt c) (activeComps c t) (remAct ++ parentsAt c t)
      (activeComps_nodup c t) hact_split_nd hact_split_eq
    -- Dead components at t are wire-disjoint from gate t
    have hdead_gt_disj : ∀ g1 ∈ (deadComps c t).flatMap (compGatesAt c), gateDisjoint g1 c.gates[t] := by
      intro g1 hg1 w hw1
      have h1 : gatesTouch w ((deadComps c t).flatMap (compGatesAt c)) = true := by
        unfold gatesTouch; exact List.any_eq_true.mpr ⟨g1, hg1, hw1⟩
      rw [gatesTouch_flatMap] at h1
      obtain ⟨s, hs_dead, hts⟩ := List.any_eq_true.mp h1
      have hdropF := (ihDeadW s hs_dead w hts).2.1
      rw [hdrop, gatesTouch_cons] at hdropF
      cases hg : gateTouches w c.gates[t] <;> simp [hg] at hdropF ⊢
    -- Step t's new component wires (when dead)
    have ht_dead_wires : (outBagAt c t).isEmpty = true →
        ∀ w, gatesTouch w (compGatesAt c t) = true →
          w ≠ c.output ∧ gatesTouch w (c.gates.drop (t + 1)) = false ∧ ownerAt c (t + 1) w = none := by
      intro hemp w htw
      have hno_out : w ∉ outBagAt c t := by
        cases ho : outBagAt c t <;> simp [ho] at hemp ⊢
      have hcase_wp : stepWorkPred (ownerAt c t) c.gates[t] w = true →
          w ≠ c.output ∧ gatesTouch w (c.gates.drop (t + 1)) = false ∧ ownerAt c (t + 1) w = none := by
        intro hwp
        have hfutF : (decide (w = c.output) || gatesTouch w (c.gates.drop (t + 1))) = false := by
          cases hf : (decide (w = c.output) || gatesTouch w (c.gates.drop (t + 1)))
          · rfl
          · exfalso; apply hno_out
            unfold outBagAt; rw [hgt]
            exact List.mem_filter.mpr ⟨List.mem_finRange w, by unfold stepOutPred; rw [hwp, hf]; rfl⟩
        have hne_o : w ≠ c.output := by intro e; subst e; simp at hfutF
        have hgt_f : gatesTouch w (c.gates.drop (t + 1)) = false := by
          cases hd : gatesTouch w (c.gates.drop (t + 1)) <;> simp [hd] at hfutF ⊢
        exact ⟨hne_o, hgt_f, by simp [ownerAt, hgt, stepOwner, hwp, hfutF]⟩
      rw [compGatesAt_eq c ht, gatesTouch_append, gatesTouch_flatMap, gatesTouch_cons,
          gatesTouch_nil, Bool.or_false, Bool.or_eq_true] at htw
      cases htw with
      | inl hp =>
        obtain ⟨p, hp_mem, htp⟩ := List.any_eq_true.mp hp
        rcases (active_comp_inv c t).1 p ((mem_activeComps_iff c t p).mp (hp_act p hp_mem)) w htp with
          how | ⟨hne_o, hdropF, hnone⟩
        · apply hcase_wp; unfold stepWorkPred; rw [how]
          have hp' : p ∈ stepParents (ownerAt c t) c.gates[t] := by simpa [parentsAt, hgt] using hp_mem
          simp [hp']
        · rw [hdrop, gatesTouch_cons] at hdropF
          have hgtF : gateTouches w c.gates[t] = false := by cases h1 : gateTouches w c.gates[t] <;> simp [h1] at hdropF ⊢
          have hdrop1F : gatesTouch w (c.gates.drop (t + 1)) = false := by
            cases h2 : gatesTouch w (c.gates.drop (t + 1)) <;> simp [h2] at hdropF ⊢
          have hwpF : stepWorkPred (ownerAt c t) c.gates[t] w = false := by unfold stepWorkPred; rw [hgtF, hnone]; rfl
          exact ⟨hne_o, hdrop1F, by simp [ownerAt, hgt, stepOwner, hwpF, hnone]⟩
      | inr hgtw => apply hcase_wp; unfold stepWorkPred; rw [hgtw]; rfl
    -- Characterize deadComps c (t + 1) and activeComps c (t + 1)
    have hdead_step : deadComps c (t + 1) =
        deadComps c t ++ (if (outBagAt c t).isEmpty then [t] else []) := by
      unfold deadComps
      rw [List.range_succ, List.filter_append]
      cases hemp : (outBagAt c t).isEmpty <;> simp [hemp]
    have hact_step_eq : ∀ x, x ∈ activeComps c (t + 1) ↔
        x ∈ remAct ++ (if (outBagAt c t).isEmpty then [] else [t]) := by
      intro x
      rw [mem_activeComps_iff, List.mem_append]
      by_cases hxt : x = t
      · subst hxt
        have hx_not_rem : x ∉ remAct := by
          intro h; simp only [remAct, List.mem_filter] at h
          obtain ⟨w, hw⟩ := (mem_activeComps_iff c x x).mp h.1
          have := ownerAt_lt c x w x hw; omega
        simp only [hx_not_rem, false_or]
        cases hemp : (outBagAt c x).isEmpty
        · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_singleton, iff_true]
          cases hb : outBagAt c x with
          | nil => rw [hb] at hemp; cases hemp
          | cons w0 _ =>
            have hw0 : w0 ∈ outBagAt c x := by rw [hb]; exact List.mem_cons_self ..
            unfold outBagAt at hw0; rw [hgt] at hw0
            simp only [stepOutBag, stepOutPred, List.mem_filter, Bool.and_eq_true] at hw0
            exact ⟨w0, by simp [ownerAt, hgt, stepOwner, hw0.2.1, hw0.2.2]⟩
        · simp only [↓reduceIte, List.not_mem_nil, iff_false]
          rintro ⟨w0, hw0⟩
          have hmem := (ownerAt_eq_outBag c (x + 1) x ⟨w0, hw0⟩ w0).mp hw0
          cases hb : outBagAt c x with
          | nil => rw [hb] at hmem; cases hmem
          | cons _ _ => rw [hb] at hemp; cases hemp
      · have hx_not_t : x ∉ (if (outBagAt c t).isEmpty then [] else [t]) := by
          cases (outBagAt c t).isEmpty <;> simp [hxt]
        simp only [hx_not_t, or_false, remAct, List.mem_filter, mem_activeComps_iff,
          Bool.not_eq_true', decide_eq_false_iff_not]
        constructor
        · intro hact
          have hnotp : x ∉ parentsAt c t := by
            intro hp; obtain ⟨w0, hw0⟩ := hact
            exact ownerAt_not_eq_of_mem_parents c t x hp w0 hw0
          obtain ⟨w0, hw0⟩ := hact
          refine ⟨⟨w0, ?_⟩, hnotp⟩
          simp only [ownerAt, hgt, stepOwner] at hw0
          by_cases hwp : stepWorkPred (ownerAt c t) c.gates[t] w0 = true
          · simp only [hwp, ↓reduceIte] at hw0
            by_cases hfut : (decide (w0 = c.output) || gatesTouch w0 (c.gates.drop (t + 1))) = true
            · simp only [hfut, ↓reduceIte, Option.some.injEq] at hw0; exact absurd hw0.symm hxt
            · simp [hfut] at hw0
          · simp only [hwp, Bool.false_eq_true, ↓reduceIte] at hw0; exact hw0
        · intro ⟨⟨w0, hw0⟩, hnotp⟩
          refine ⟨w0, ?_⟩
          simp only [ownerAt, hgt, stepOwner]
          have hwpF : stepWorkPred (ownerAt c t) c.gates[t] w0 = false := by
            cases hwp : stepWorkPred (ownerAt c t) c.gates[t] w0
            · rfl
            · exfalso; unfold stepWorkPred at hwp; rw [hw0, Bool.or_eq_true] at hwp
              cases hwp with
              | inl hgt' =>
                apply hnotp; unfold parentsAt; rw [hgt]
                exact (mem_stepParents_iff (ownerAt c t) c.gates[t] x).mpr ⟨w0, hgt', hw0⟩
              | inr hm =>
                apply hnotp; unfold parentsAt; rw [hgt]; exact of_decide_eq_true hm
          simp [hwpF, hw0]
    -- Part 1: deadComps c (t + 1) wires
    have hPart1 : ∀ s ∈ deadComps c (t + 1), ∀ w, gatesTouch w (compGatesAt c s) = true →
        w ≠ c.output ∧ gatesTouch w (c.gates.drop (t + 1)) = false ∧ ownerAt c (t + 1) w = none := by
      intro s hs w htw
      rw [hdead_step, List.mem_append] at hs
      cases hs with
      | inl hs_old =>
        have ⟨hne_o, hdropF, hnone⟩ := ihDeadW s hs_old w htw
        rw [hdrop, gatesTouch_cons] at hdropF
        have hgtF : gateTouches w c.gates[t] = false := by cases h1 : gateTouches w c.gates[t] <;> simp [h1] at hdropF ⊢
        have hdrop1F : gatesTouch w (c.gates.drop (t + 1)) = false := by
          cases h2 : gatesTouch w (c.gates.drop (t + 1)) <;> simp [h2] at hdropF ⊢
        have hwpF : stepWorkPred (ownerAt c t) c.gates[t] w = false := by unfold stepWorkPred; rw [hgtF, hnone]; rfl
        exact ⟨hne_o, hdrop1F, by simp [ownerAt, hgt, stepOwner, hwpF, hnone]⟩
      | inr hs_new =>
        cases hemp : (outBagAt c t).isEmpty
        · rw [hemp] at hs_new; simp at hs_new
        · rw [hemp] at hs_new; simp only [↓reduceIte, List.mem_singleton] at hs_new; subst hs_new
          exact ht_dead_wires hemp w htw
    -- Part 2: activeComps c (t + 1) disjoint from deadComps c (t + 1)
    have hPart2 : ∀ s1 ∈ activeComps c (t + 1), ∀ s2 ∈ deadComps c (t + 1),
        ∀ w, gatesTouch w (compGatesAt c s1) = true → gatesTouch w (compGatesAt c s2) = false := by
      intro s1 hs1 s2 hs2 w htw1
      rw [hact_step_eq] at hs1
      rw [hdead_step, List.mem_append] at hs2
      cases hs2 with
      | inl hs2_old =>
        rw [List.mem_append] at hs1
        cases hs1 with
        | inl hs1_rem =>
          exact ihAD s1 (List.mem_filter.mp hs1_rem).1 s2 hs2_old w htw1
        | inr hs1_t =>
          cases hemp : (outBagAt c t).isEmpty
          · rw [hemp] at hs1_t; simp only [Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hs1_t; subst s1
            rw [compGatesAt_eq c ht, gatesTouch_append, gatesTouch_flatMap, gatesTouch_cons,
                gatesTouch_nil, Bool.or_false, Bool.or_eq_true] at htw1
            cases htw1 with
            | inl hp =>
              obtain ⟨p, hp_mem, htp⟩ := List.any_eq_true.mp hp
              exact ihAD p (hp_act p hp_mem) s2 hs2_old w htp
            | inr hgtw =>
              cases hts2 : gatesTouch w (compGatesAt c s2) with
              | false => rfl
              | true =>
                have hdropF := (ihDeadW s2 hs2_old w hts2).2.1
                rw [hdrop, gatesTouch_cons, hgtw] at hdropF; cases hdropF
          · rw [hemp] at hs1_t; simp at hs1_t
      | inr hs2_t =>
        cases hemp : (outBagAt c t).isEmpty
        · rw [hemp] at hs2_t; simp at hs2_t
        · rw [hemp] at hs2_t; simp only [↓reduceIte, List.mem_singleton] at hs2_t; subst s2
          rw [hemp] at hs1; simp only [↓reduceIte, List.append_nil] at hs1
          have hs1_act : s1 ∈ activeComps c t := (List.mem_filter.mp hs1).1
          have hs1_notp : s1 ∉ parentsAt c t := by
            have := (List.mem_filter.mp hs1).2; simp at this; exact this
          cases hts2 : gatesTouch w (compGatesAt c t) with
          | false => rfl
          | true =>
            exfalso
            rw [compGatesAt_eq c ht, gatesTouch_append, gatesTouch_flatMap, gatesTouch_cons,
                gatesTouch_nil, Bool.or_false, Bool.or_eq_true] at hts2
            cases hts2 with
            | inl hp =>
              obtain ⟨p, hp_mem, htp⟩ := List.any_eq_true.mp hp
              have hne : s1 ≠ p := fun e => hs1_notp (e ▸ hp_mem)
              have := hact_disj s1 hs1_act p (hp_act p hp_mem) hne w htw1
              rw [htp] at this; cases this
            | inr hgtw =>
              rcases (active_comp_inv c t).1 s1 ((mem_activeComps_iff c t s1).mp hs1_act) w htw1 with
                how | ⟨_, hdropF, _⟩
              · apply hs1_notp; unfold parentsAt; rw [hgt]
                exact (mem_stepParents_iff (ownerAt c t) c.gates[t] s1).mpr ⟨w, hgtw, how⟩
              · rw [hdrop, gatesTouch_cons, hgtw] at hdropF; cases hdropF
    -- Commute gate t past deadComps c t, merge with parentsAt c t into compGatesAt c t!
    have hstep_eval :
        evalQGates (c.gates.take (t + 1)) (basisState init) =
          evalQGates ((remAct.flatMap (compGatesAt c) ++ compGatesAt c t) ++ (deadComps c t).flatMap (compGatesAt c)) (basisState init) := by
      rw [htake, evalQGates_append, ihEval, evalQGates_append, hperm_eval,
          List.flatMap_append, ← evalQGates_append, ← evalQGates_append]
      rw [List.append_assoc, List.append_assoc]
      have hcomm_dead :
          evalQGates ((deadComps c t).flatMap (compGatesAt c) ++ [c.gates[t]])
            (evalQGates (remAct.flatMap (compGatesAt c) ++ (parentsAt c t).flatMap (compGatesAt c)) (basisState init)) =
          evalQGates ([c.gates[t]] ++ (deadComps c t).flatMap (compGatesAt c))
            (evalQGates (remAct.flatMap (compGatesAt c) ++ (parentsAt c t).flatMap (compGatesAt c)) (basisState init)) := by
        apply evalQGates_comm_list
        intro g1 hg1 g2 hg2
        rw [List.mem_singleton.mp hg2]
        exact hdead_gt_disj g1 hg1
      rw [← List.append_assoc, evalQGates_append, hcomm_dead, ← evalQGates_append]
      rw [List.append_assoc, ← List.append_assoc (parentsAt c t |>.flatMap (compGatesAt c)),
          ← compGatesAt_eq c ht, ← List.append_assoc]
    -- Now split on whether outBagAt c t is empty
    have hPart3 : evalQGates (c.gates.take (t + 1)) (basisState init) =
        evalQGates ((activeComps c (t + 1)).flatMap (compGatesAt c) ++ (deadComps c (t + 1)).flatMap (compGatesAt c)) (basisState init) := by
      rw [hstep_eval]
      cases hemp : (outBagAt c t).isEmpty
      · -- Active: t joins activeComps c (t + 1)
        have hnd_rt : (remAct ++ [t]).Nodup := by
          rw [List.nodup_append]
          exact ⟨hrem_nd, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, fun a ha b hb heq => by
            rw [List.mem_singleton.mp hb] at heq
            obtain ⟨w, hw⟩ := (mem_activeComps_iff c t a).mp (List.mem_filter.mp ha).1
            have := ownerAt_lt c t w a hw; omega⟩
        have hact1_eq : ∀ x, x ∈ activeComps c (t + 1) ↔ x ∈ remAct ++ [t] := by
          intro x; simpa [hemp] using hact_step_eq x
        have hact1_disj : ∀ x ∈ activeComps c (t + 1), ∀ y ∈ activeComps c (t + 1), x ≠ y →
            ∀ w, gatesTouch w (compGatesAt c x) = true → gatesTouch w (compGatesAt c y) = false := by
          intro x hx y hy hne w hw
          exact (active_comp_inv c (t + 1)).2 x y hne
            ((mem_activeComps_iff c (t + 1) x).mp hx) ((mem_activeComps_iff c (t + 1) y).mp hy) w hw
        have hperm1 := evalQGates_flatMap_perm (compGatesAt c) (activeComps c (t + 1)) (remAct ++ [t])
          (activeComps_nodup c (t + 1)) hnd_rt hact1_eq hact1_disj (basisState init)
        rw [hdead_step, hemp]; simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
        rw [evalQGates_append, evalQGates_append (activeComps c (t + 1) |>.flatMap (compGatesAt c)),
            hperm1, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      · -- Dead: t joins deadComps c (t + 1), commute compGatesAt c t past deadComps c t!
        have hact1_eq : ∀ x, x ∈ activeComps c (t + 1) ↔ x ∈ remAct := by
          intro x; simpa [hemp] using hact_step_eq x
        have hact1_disj : ∀ x ∈ activeComps c (t + 1), ∀ y ∈ activeComps c (t + 1), x ≠ y →
            ∀ w, gatesTouch w (compGatesAt c x) = true → gatesTouch w (compGatesAt c y) = false := by
          intro x hx y hy hne w hw
          exact (active_comp_inv c (t + 1)).2 x y hne
            ((mem_activeComps_iff c (t + 1) x).mp hx) ((mem_activeComps_iff c (t + 1) y).mp hy) w hw
        have hperm1 := evalQGates_flatMap_perm (compGatesAt c) (activeComps c (t + 1)) remAct
          (activeComps_nodup c (t + 1)) hrem_nd hact1_eq hact1_disj (basisState init)
        have hcomm_td :
            evalQGates (compGatesAt c t ++ (deadComps c t).flatMap (compGatesAt c))
              (evalQGates (remAct.flatMap (compGatesAt c)) (basisState init)) =
            evalQGates ((deadComps c t).flatMap (compGatesAt c) ++ compGatesAt c t)
              (evalQGates (remAct.flatMap (compGatesAt c)) (basisState init)) := by
          apply evalQGates_comm_list
          apply list_gates_disjoint_of_wires
          intro w htw
          cases htd : gatesTouch w ((deadComps c t).flatMap (compGatesAt c)) with
          | false => rfl
          | true =>
            exfalso
            rw [gatesTouch_flatMap] at htd
            obtain ⟨s2, hs2_dead, hts2⟩ := List.any_eq_true.mp htd
            rw [compGatesAt_eq c ht, gatesTouch_append, gatesTouch_flatMap, gatesTouch_cons,
                gatesTouch_nil, Bool.or_false, Bool.or_eq_true] at htw
            cases htw with
            | inl hp =>
              obtain ⟨p, hp_mem, htp⟩ := List.any_eq_true.mp hp
              have := ihAD p (hp_act p hp_mem) s2 hs2_dead w htp
              rw [hts2] at this; cases this
            | inr hgtw =>
              have hdropF := (ihDeadW s2 hs2_dead w hts2).2.1
              rw [hdrop, gatesTouch_cons, hgtw] at hdropF; cases hdropF
        rw [hdead_step, hemp]; simp only [↓reduceIte]
        rw [List.append_assoc, evalQGates_append (remAct.flatMap (compGatesAt c)), hcomm_td,
            ← hperm1, ← evalQGates_append, List.flatMap_append, List.flatMap_cons,
            List.flatMap_nil, List.append_nil]
    have hPart4 : hCount (c.gates.take (t + 1)) =
        hCount ((activeComps c (t + 1)).flatMap (compGatesAt c)) +
        hCount ((deadComps c (t + 1)).flatMap (compGatesAt c)) := by
      rw [htake, hCount_append, ihH, hperm_h, List.flatMap_append, hCount_append]
      have hct : hCount (compGatesAt c t) = hCount ((parentsAt c t).flatMap (compGatesAt c)) + hCount [c.gates[t]] := by
        rw [compGatesAt_eq c ht, hCount_append]
      rw [hdead_step]
      cases hemp : (outBagAt c t).isEmpty
      · have hnd_rt : (remAct ++ [t]).Nodup := by
          rw [List.nodup_append]
          exact ⟨hrem_nd, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, fun a ha b hb heq => by
            rw [List.mem_singleton.mp hb] at heq
            obtain ⟨w, hw⟩ := (mem_activeComps_iff c t a).mp (List.mem_filter.mp ha).1
            have := ownerAt_lt c t w a hw; omega⟩
        have hperm1 := hCount_flatMap_perm (compGatesAt c) (activeComps c (t + 1)) (remAct ++ [t])
          (activeComps_nodup c (t + 1)) hnd_rt (fun x => by simpa [hemp] using hact_step_eq x)
        rw [hperm1, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, hCount_append]
        simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]; omega
      · have hperm1 := hCount_flatMap_perm (compGatesAt c) (activeComps c (t + 1)) remAct
          (activeComps_nodup c (t + 1)) hrem_nd (fun x => by simpa [hemp] using hact_step_eq x)
        rw [hperm1]; simp only [↓reduceIte, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, hCount_append]; omega
    exact ⟨hPart1, hPart2, hPart3, hPart4⟩

/-! ## 4. Exact Treewidth Simulator (`dmMerge`, `twTableAt`) & Soundness -/

/-- Check that every fresh wire in `W` (not in any parent bag) matches `init` on both `a` and `b`. -/
def freshMatch {m : Nat} (init : Bits m) (W : List (Fin m)) (pBags : List (List (Fin m)))
    (a b : Nat) : Bool :=
  W.all fun w =>
    if pBags.any (fun B => decide (w ∈ B)) then true
    else
      let i := idxOf W w
      (a.testBit i == init.get w) && (b.testBit i == init.get w)

/-- Product of parent reduced density matrices evaluated on projections of `(a, b)`. -/
def dmMergeAux {m : Nat} (W : List (Fin m)) (a b : Nat) :
    List (List (Fin m) × RedDM) → Int
  | [] => 1
  | (B, ρ) :: rest => ρ (projBits B W a) (projBits B W b) * dmMergeAux W a b rest

/-- Exact Kronecker-product merge of up to 3 parent reduced density matrices plus fresh wires. -/
def dmMerge {m : Nat} (init : Bits m) (W : List (Fin m))
    (parents : List (List (Fin m) × RedDM)) (a b : Nat) : Int :=
  if freshMatch init W (parents.map Prod.fst) a b then dmMergeAux W a b parents else 0

/-- Exact reduced density matrix on `outBagAt c t` produced by contraction step `t`. -/
def twTableAt {n : Nat} (c : QuantumCircuit n) (x : Bits n) (t : Nat) : RedDM :=
  match c.gates[t]? with
  | none => fun _ _ => 0
  | some g =>
    let W := workBagAt c t
    let ps := (parentsAt c t).attach.map fun ⟨s, hs⟩ =>
      have : s < t := parentsAt_lt c t s hs
      (outBagAt c s, twTableAt c x s)
    let M := dmMerge (x.padZeros c.ancillas) W ps
    let G := dmGate W g M
    dmTrace W (outBagAt c t) G
termination_by t

theorem twTableAt_eq {n : Nat} (c : QuantumCircuit n) (x : Bits n) {t : Nat}
    (ht : t < c.gates.length) :
    twTableAt c x t =
      dmTrace (workBagAt c t) (outBagAt c t)
        (dmGate (workBagAt c t) c.gates[t]
          (dmMerge (x.padZeros c.ancillas) (workBagAt c t)
            ((parentsAt c t).map fun s => (outBagAt c s, twTableAt c x s)))) := by
  rw [twTableAt]
  simp only [List.getElem?_eq_getElem ht]
  have hmap : ∀ (l : List Nat) (h : ∀ s ∈ l, s < t),
      (l.attach.map fun ⟨s, hs⟩ => (outBagAt c s, twTableAt c x s)) =
        l.map (fun s => (outBagAt c s, twTableAt c x s)) := by
    intro l h
    induction l with
    | nil => rfl
    | cons a r ih =>
      simp only [List.attach_cons, List.map_cons, List.map_map]
      exact congrArg ((outBagAt c a, twTableAt c x a) :: ·) (ih (fun s hs => h s (List.mem_cons_of_mem _ hs)))
  rw [hmap (parentsAt c t) (fun s hs => parentsAt_lt c t s hs)]

/-- Multi-parent Kronecker-product soundness for `dmMerge`. -/
theorem dmMerge_eq_redDMOfState {m : Nat} (init : Bits m) (W : List (Fin m)) (hndW : W.Nodup)
    (items : List (List (Fin m) × List (QGate m) × RedDM))
    (hndB : ∀ it ∈ items, it.1.Nodup)
    (hsubW : ∀ it ∈ items, ∀ w ∈ it.1, w ∈ W)
    (hdisjB : items.Pairwise (fun x y => ∀ w ∈ x.1, w ∉ y.1))
    (hdisjG : items.Pairwise (fun x y => ∀ w, gatesTouch w x.2.1 = true → gatesTouch w y.2.1 = false))
    (hdisjBG : items.Pairwise (fun x y =>
      (∀ w ∈ x.1, gatesTouch w y.2.1 = false) ∧ (∀ w ∈ y.1, gatesTouch w x.2.1 = false)))
    (hfresh : ∀ w ∈ W, (∀ it ∈ items, w ∉ it.1) →
      ∀ it ∈ items, gatesTouch w it.2.1 = false)
    (hDM : ∀ it ∈ items, ∀ a b, a < 2 ^ it.1.length → b < 2 ^ it.1.length →
      it.2.2 a b = redDMOfState (evalQGates it.2.1 (basisState init)) it.1 a b)
    (a b : Nat) (_ha : a < 2 ^ W.length) (_hb : b < 2 ^ W.length) :
    dmMerge init W (items.map fun it => (it.1, it.2.2)) a b =
      redDMOfState (evalQGates (items.flatMap fun it => it.2.1) (basisState init)) W a b := by
  -- Step 1: reduce W to U = union of parent bags via dmIntro_eq_redDMOfState!
  let U : List (Fin m) := W.filter (fun w => items.any fun it => decide (w ∈ it.1))
  have hndU : U.Nodup := hndW.filter _
  have hUsubW : ∀ w ∈ U, w ∈ W := fun w hw => (List.mem_filter.mp hw).1
  have hUnt : ∀ w ∈ W, w ∉ U → gatesTouch w (items.flatMap fun it => it.2.1) = false := by
    intro w hw hnotU
    rw [gatesTouch_flatMap]
    cases h : items.any (fun it => gatesTouch w it.2.1) with
    | false => rfl
    | true =>
      obtain ⟨it, hit, htw⟩ := List.any_eq_true.mp h
      have hnotB : ∀ it' ∈ items, w ∉ it'.1 := by
        intro it' hit' hmem
        apply hnotU
        exact List.mem_filter.mpr ⟨hw, List.any_eq_true.mpr ⟨it', hit', decide_eq_true_eq.mpr hmem⟩⟩
      have := hfresh w hw hnotB it hit
      rw [htw] at this; cases this
  -- Show freshMatch matches introMatch for (U, W)!
  have hfm_eq : freshMatch init W ((items.map fun it => (it.1, it.2.2)).map Prod.fst) a b =
      introMatch init U W a b := by
    apply Bool.eq_iff_iff.mpr
    rw [freshMatch, List.all_eq_true, introMatch_eq_true]
    constructor
    · intro h j hj hnotU
      have hw : W[j] ∈ W := List.getElem_mem hj
      have hmemU : W[j] ∈ U ↔ ((items.map fun it => (it.1, it.2.2)).map Prod.fst).any (fun B => decide (W[j] ∈ B)) = true := by
        simp only [U, List.mem_filter, hw, true_and, List.map_map, Function.comp_def, List.any_map]
      have hnot : ((items.map fun it => (it.1, it.2.2)).map Prod.fst).any (fun B => decide (W[j] ∈ B)) = false := by
        cases ha' : ((items.map fun it => (it.1, it.2.2)).map Prod.fst).any (fun B => decide (W[j] ∈ B))
        · rfl
        · exact absurd (hmemU.mpr ha') hnotU
      have h1 := h W[j] hw
      rw [hnot, idxOf_getElem hndW hj] at h1
      simpa [Bool.and_eq_true, beq_iff_eq] using h1
    · intro h w hw
      have hmemU : w ∈ U ↔ ((items.map fun it => (it.1, it.2.2)).map Prod.fst).any (fun B => decide (w ∈ B)) = true := by
        simp only [U, List.mem_filter, hw, true_and, List.map_map, Function.comp_def, List.any_map]
      by_cases hU : w ∈ U
      · rw [hmemU.mp hU]; rfl
      · have hnot : ((items.map fun it => (it.1, it.2.2)).map Prod.fst).any (fun B => decide (w ∈ B)) = false := by
          cases ha' : ((items.map fun it => (it.1, it.2.2)).map Prod.fst).any (fun B => decide (w ∈ B))
          · rfl
          · exact absurd (hmemU.mpr ha') hU
        have h1 := h (idxOf W w) (idxOf_lt_length hw) (by rw [getElem_idxOf hw]; exact hU)
        rw [getElem_idxOf hw] at h1
        rw [hnot]; simp [h1.1, h1.2]
  -- Step 2: prove dmMergeAux on U equals redDMOfState on U by induction on items!
  have haux : ∀ (ls : List (List (Fin m) × List (QGate m) × RedDM)) (V : List (Fin m)),
      V.Nodup →
      (∀ it ∈ ls, it.1.Nodup) →
      (∀ it ∈ ls, ∀ w ∈ it.1, w ∈ V) →
      (∀ w ∈ V, ∃ it ∈ ls, w ∈ it.1) →
      ls.Pairwise (fun x y => ∀ w ∈ x.1, w ∉ y.1) →
      ls.Pairwise (fun x y => ∀ w, gatesTouch w x.2.1 = true → gatesTouch w y.2.1 = false) →
      ls.Pairwise (fun x y =>
        (∀ w ∈ x.1, gatesTouch w y.2.1 = false) ∧ (∀ w ∈ y.1, gatesTouch w x.2.1 = false)) →
      (∀ it ∈ ls, ∀ a0 b0, a0 < 2 ^ it.1.length → b0 < 2 ^ it.1.length →
        it.2.2 a0 b0 = redDMOfState (evalQGates it.2.1 (basisState init)) it.1 a0 b0) →
      ∀ a0 b0, dmMergeAux V a0 b0 (ls.map fun it => (it.1, it.2.2)) =
        redDMOfState (evalQGates (ls.flatMap fun it => it.2.1) (basisState init)) V a0 b0 := by
    intro ls
    induction ls with
    | nil =>
      intro V hndV _ _ hVmem _ _ _ _ a0 b0
      have hVnil : V = [] := by
        cases V with
        | nil => rfl
        | cons v _ => obtain ⟨_, hm, _⟩ := hVmem v (List.mem_cons_self ..); cases hm
      subst hVnil
      simp only [List.map_nil, dmMergeAux, List.flatMap_nil, evalQGates, List.foldl_nil,
        redDMOfState, matchesList, matchesListAux, setList, setListAux, ↓reduceIte, basisState]
      have h1 : ∀ bs : Bits m, (if bs = init then (1 : Int) else 0) * (if bs = init then 1 else 0) =
          if bs = init then 1 else 0 := fun bs => by by_cases h : bs = init <;> simp [h]
      exact ((CutwidthCore.sumOverInt_congr h1).trans (CutwidthCore.sumOverInt_eq_single init 1)).symm
    | cons it rest ih =>
      intro V hndV hndB' hsubV hVmem hdB hdG hdBG hDM' a0 b0
      rw [List.pairwise_cons] at hdB hdG hdBG
      let V2 : List (Fin m) := V.filter (fun w => rest.any fun it' => decide (w ∈ it'.1))
      have hndV2 : V2.Nodup := hndV.filter _
      have hP_def : ∀ w, (decide (w ∈ it.1) || gatesTouch w it.2.1) = true →
          ∀ it' ∈ rest, w ∉ it'.1 ∧ gatesTouch w it'.2.1 = false := by
        intro w hw it' hit'
        rw [Bool.or_eq_true, decide_eq_true_eq] at hw
        cases hw with
        | inl hB => exact ⟨hdB.1 it' hit' w hB, (hdBG.1 it' hit').1 w hB⟩
        | inr hG =>
          refine ⟨fun hmem => ?_, hdG.1 it' hit' w hG⟩
          have := (hdBG.1 it' hit').2 w hmem
          rw [hG] at this; cases this
      let P : Fin m → Bool := fun w => decide (w ∈ it.1) || gatesTouch w it.2.1
      have h1P : gatesWithin P it.2.1 := fun g hg w htw => by
        have : gatesTouch w it.2.1 = true := by unfold gatesTouch; exact List.any_eq_true.mpr ⟨g, hg, htw⟩
        simp [P, this]
      have h2P : gatesWithin (fun w => !P w) (rest.flatMap fun it' => it'.2.1) := by
        intro g hg w htw
        obtain ⟨it', hit', hg'⟩ := List.mem_flatMap.mp hg
        have hgt' : gatesTouch w it'.2.1 = true := by unfold gatesTouch; exact List.any_eq_true.mpr ⟨g, hg', htw⟩
        cases hp : P w with
        | false => simp [hp]
        | true =>
          have := (hP_def w hp it' hit').2
          rw [hgt'] at this; cases this
      have hS1P : ∀ w ∈ it.1, P w = true := fun w hw => by simp [P, hw]
      have hS2P : ∀ w ∈ V2, P w = false := by
        intro w hw
        obtain ⟨_, hany⟩ := List.mem_filter.mp hw
        obtain ⟨it', hit', hmem⟩ := List.any_eq_true.mp hany
        cases hp : P w with
        | false => rfl
        | true => exact absurd (of_decide_eq_true hmem) (hP_def w hp it' hit').1
      have hVsub : ∀ w ∈ V, w ∈ it.1 ∨ w ∈ V2 := by
        intro w hw
        obtain ⟨it0, hit0, hmem⟩ := hVmem w hw
        cases List.mem_cons.mp hit0 with
        | inl heq => exact Or.inl (heq ▸ hmem)
        | inr hrest => exact Or.inr (List.mem_filter.mpr ⟨hw, List.any_eq_true.mpr ⟨it0, hrest, decide_eq_true_eq.mpr hmem⟩⟩)
      rw [List.map_cons, dmMergeAux, List.flatMap_cons]
      rw [redDMOfState_disjoint_mul P it.2.1 (rest.flatMap fun it' => it'.2.1) h1P h2P init
        it.1 V2 V (hndB' it (List.mem_cons_self ..)) hndV2 hndV hS1P hS2P
        (hsubV it (List.mem_cons_self ..)) (fun w hw => (List.mem_filter.mp hw).1) hVsub a0 b0]
      congr 1
      · exact hDM' it (List.mem_cons_self ..) _ _ (projBits_lt _ _ _) (projBits_lt _ _ _)
      · have hproj_comp : ∀ B : List (Fin m), (∀ w ∈ B, w ∈ V2) → ∀ x : Nat,
            projBits B V2 (projBits V2 V x) = projBits B V x := by
          intro B hBV2 x
          apply Nat.eq_of_testBit_eq; intro k
          rw [testBit_projBits, testBit_projBits]
          by_cases hk : k < B.length
          · rw [dite_eq_left hk, dite_eq_left hk]
            have hmV2 : B[k] ∈ V2 := hBV2 B[k] (List.getElem_mem hk)
            rw [testBit_projBits, dite_eq_left (idxOf_lt_length hmV2), getElem_idxOf hmV2]
          · rw [dite_eq_right hk, dite_eq_right hk]
        have haux_eq : dmMergeAux V a0 b0 (rest.map fun it' => (it'.1, it'.2.2)) =
            dmMergeAux V2 (projBits V2 V a0) (projBits V2 V b0) (rest.map fun it' => (it'.1, it'.2.2)) := by
          suffices ∀ l : List (List (Fin m) × List (QGate m) × RedDM),
              (∀ it' ∈ l, ∀ w ∈ it'.1, w ∈ V2) →
              dmMergeAux V a0 b0 (l.map fun it' => (it'.1, it'.2.2)) =
              dmMergeAux V2 (projBits V2 V a0) (projBits V2 V b0) (l.map fun it' => (it'.1, it'.2.2)) from
            this rest (fun it' hit' w hw => List.mem_filter.mpr
              ⟨hsubV it' (List.mem_cons_of_mem _ hit') w hw,
               List.any_eq_true.mpr ⟨it', hit', decide_eq_true_eq.mpr hw⟩⟩)
          intro l hl
          induction l with
          | nil => rfl
          | cons e r ihr =>
            simp only [List.map_cons, dmMergeAux]
            rw [hproj_comp e.1 (hl e (List.mem_cons_self ..)) a0,
                hproj_comp e.1 (hl e (List.mem_cons_self ..)) b0,
                ihr (fun it' hit' => hl it' (List.mem_cons_of_mem _ hit'))]
        rw [haux_eq]
        exact ih V2 hndV2
          (fun it' hit' => hndB' it' (List.mem_cons_of_mem _ hit'))
          (fun it' hit' w hw => List.mem_filter.mpr
            ⟨hsubV it' (List.mem_cons_of_mem _ hit') w hw,
             List.any_eq_true.mpr ⟨it', hit', decide_eq_true_eq.mpr hw⟩⟩)
          (fun w hw => by
            obtain ⟨_, hany⟩ := List.mem_filter.mp hw
            obtain ⟨it', hit', hmem⟩ := List.any_eq_true.mp hany
            exact ⟨it', hit', of_decide_eq_true hmem⟩)
          hdB.2 hdG.2 hdBG.2
          (fun it' hit' => hDM' it' (List.mem_cons_of_mem _ hit'))
          (projBits V2 V a0) (projBits V2 V b0)
  -- Combine Step 1 (dmIntro_eq_redDMOfState) + Step 2 (haux)!
  have hUmem : ∀ w ∈ U, ∃ it ∈ items, w ∈ it.1 := fun w hw => by
    obtain ⟨_, hany⟩ := List.mem_filter.mp hw
    obtain ⟨it, hit, hmem⟩ := List.any_eq_true.mp hany
    exact ⟨it, hit, of_decide_eq_true hmem⟩
  have hsubU : ∀ it ∈ items, ∀ w ∈ it.1, w ∈ U := fun it hit w hw =>
    List.mem_filter.mpr ⟨hsubW it hit w hw, List.any_eq_true.mpr ⟨it, hit, decide_eq_true_eq.mpr hw⟩⟩
  have hproj_aux : dmMergeAux W a b (items.map fun it => (it.1, it.2.2)) =
      dmMergeAux U (projBits U W a) (projBits U W b) (items.map fun it => (it.1, it.2.2)) := by
    have hproj_comp : ∀ B : List (Fin m), (∀ w ∈ B, w ∈ U) → ∀ x : Nat,
        projBits B U (projBits U W x) = projBits B W x := by
      intro B hBU x
      apply Nat.eq_of_testBit_eq; intro k
      rw [testBit_projBits, testBit_projBits]
      by_cases hk : k < B.length
      · rw [dite_eq_left hk, dite_eq_left hk]
        have hmU : B[k] ∈ U := hBU B[k] (List.getElem_mem hk)
        rw [testBit_projBits, dite_eq_left (idxOf_lt_length hmU), getElem_idxOf hmU]
      · rw [dite_eq_right hk, dite_eq_right hk]
    suffices ∀ l : List (List (Fin m) × List (QGate m) × RedDM),
        (∀ it ∈ l, ∀ w ∈ it.1, w ∈ U) →
        dmMergeAux W a b (l.map fun it => (it.1, it.2.2)) =
        dmMergeAux U (projBits U W a) (projBits U W b) (l.map fun it => (it.1, it.2.2)) from
      this items hsubU
    intro l hl
    induction l with
    | nil => rfl
    | cons e r ihr =>
      simp only [List.map_cons, dmMergeAux]
      rw [hproj_comp e.1 (hl e (List.mem_cons_self ..)) a,
          hproj_comp e.1 (hl e (List.mem_cons_self ..)) b,
          ihr (fun it hit => hl it (List.mem_cons_of_mem _ hit))]
  have hintro := dmIntro_eq_redDMOfState (evalQGates (items.flatMap fun it => it.2.1) (basisState init))
    init U W hndU hndW hUsubW
    (fun w hw hnotU bs hne => evalQGates_untouched _ init w (hUnt w hw hnotU) bs hne)
    (fun a0 b0 => redDMOfState (evalQGates (items.flatMap fun it => it.2.1) (basisState init)) U a0 b0)
    (fun _ _ _ _ => rfl) a b
  rw [← hintro]
  unfold dmMerge dmIntro
  rw [hfm_eq]
  cases introMatch init U W a b
  · rfl
  · simp only [↓reduceIte]
    rw [hproj_aux]
    exact haux items U hndU hndB hsubU hUmem hdisjB hdisjG hdisjBG hDM (projBits U W a) (projBits U W b)

/-- **MAIN SOUNDNESS THEOREM FOR `twTableAt`**:
    For every step `t < c.gates.length`, `twTableAt c x t` computes the EXACT integer
    reduced density matrix of `compGatesAt c t` on `outBagAt c t`. -/
theorem twTableAt_eq_redDMOfState {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    ∀ t, t < c.gates.length →
      ∀ a b, a < 2 ^ (outBagAt c t).length → b < 2 ^ (outBagAt c t).length →
        twTableAt c x t a b =
          redDMOfState (evalQGates (compGatesAt c t) (basisState (x.padZeros c.ancillas))) (outBagAt c t) a b := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro ht a b ha hb
    rw [twTableAt_eq c x ht]
    let W := workBagAt c t
    let ps := parentsAt c t
    let items := ps.map fun s => (outBagAt c s, compGatesAt c s, twTableAt c x s)
    have hgt : c.gates[t]? = some c.gates[t] := List.getElem?_eq_getElem ht
    have hp_act : ∀ s ∈ ps, isActive c t s := by
      intro s hs
      unfold ps parentsAt at hs; rw [hgt] at hs; dsimp only at hs
      obtain ⟨w, _, ho⟩ := (mem_stepParents_iff (ownerAt c t) c.gates[t] s).mp hs
      exact ⟨w, ho⟩
    have hmerge : ∀ a0 b0, a0 < 2 ^ W.length → b0 < 2 ^ W.length →
        dmMerge (x.padZeros c.ancillas) W (ps.map fun s => (outBagAt c s, twTableAt c x s)) a0 b0 =
          redDMOfState (evalQGates (ps.flatMap (compGatesAt c)) (basisState (x.padZeros c.ancillas))) W a0 b0 := by
      intro a0 b0 ha0 hb0
      have hmap1 : (items.map fun it => (it.1, it.2.2)) = ps.map fun s => (outBagAt c s, twTableAt c x s) := by
        simp [items, List.map_map, Function.comp_def]
      have hfm1 : (items.flatMap fun it => it.2.1) = ps.flatMap (compGatesAt c) := by
        simp [items, List.flatMap_map]
      rw [← hmap1, ← hfm1]
      apply dmMerge_eq_redDMOfState (x.padZeros c.ancillas) W (workBagAt_nodup c t) items
      · intro it hit; obtain ⟨s, _, rfl⟩ := List.mem_map.mp hit; exact outBagAt_nodup c s
      · intro it hit w hw
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hit
        have how : ownerAt c t w = some s := (ownerAt_eq_outBag c t s (hp_act s hs) w).mpr hw
        unfold W workBagAt; rw [hgt]
        exact List.mem_filter.mpr ⟨List.mem_finRange w, by
          unfold stepWorkPred; rw [how]
          have hs' : s ∈ stepParents (ownerAt c t) c.gates[t] := by simpa [ps, parentsAt, hgt] using hs
          simp [hs']⟩
      · exact List.pairwise_map.mpr ((parentsAt_nodup c t).imp_of_mem fun {s1 s2} hs1 hs2 hne w hw1 hw2 => by
          have h1 := (ownerAt_eq_outBag c t s1 (hp_act s1 hs1) w).mpr hw1
          have h2 := (ownerAt_eq_outBag c t s2 (hp_act s2 hs2) w).mpr hw2
          rw [h1] at h2; exact hne (Option.some.inj h2))
      · exact List.pairwise_map.mpr ((parentsAt_nodup c t).imp_of_mem fun {s1 s2} hs1 hs2 hne w hw1 =>
          (active_comp_inv c t).2 s1 s2 hne (hp_act s1 hs1) (hp_act s2 hs2) w hw1)
      · exact List.pairwise_map.mpr ((parentsAt_nodup c t).imp_of_mem fun {s1 s2} hs1 hs2 hne => by
          constructor
          · intro w hw1
            have ho1 := (ownerAt_eq_outBag c t s1 (hp_act s1 hs1) w).mpr hw1
            cases hw2 : gatesTouch w (compGatesAt c s2) with
            | false => rfl
            | true =>
              rcases (active_comp_inv c t).1 s2 (hp_act s2 hs2) w hw2 with ho2 | ⟨_, _, hnone⟩
              · rw [ho1] at ho2; exact absurd (Option.some.inj ho2) hne
              · rw [ho1] at hnone; cases hnone
          · intro w hw2
            have ho2 := (ownerAt_eq_outBag c t s2 (hp_act s2 hs2) w).mpr hw2
            cases hw1 : gatesTouch w (compGatesAt c s1) with
            | false => rfl
            | true =>
              rcases (active_comp_inv c t).1 s1 (hp_act s1 hs1) w hw1 with ho1 | ⟨_, _, hnone⟩
              · rw [ho2] at ho1; exact absurd (Option.some.inj ho1) hne.symm
              · rw [ho2] at hnone; cases hnone)
      · intro w hw hnotB it hit
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hit
        have hnone : ownerAt c t w = none := by
          cases ho : ownerAt c t w with
          | none => rfl
          | some p =>
            exfalso
            unfold W workBagAt at hw; rw [hgt] at hw
            simp only [stepWorkBag, List.mem_filter, stepWorkPred, ho, Bool.or_eq_true] at hw
            have hp_mem : p ∈ ps := by
              cases hw.2 with
              | inl hgtw =>
                unfold ps parentsAt; rw [hgt]
                exact (mem_stepParents_iff (ownerAt c t) c.gates[t] p).mpr ⟨w, hgtw, ho⟩
              | inr hm =>
                unfold ps parentsAt; rw [hgt]; exact of_decide_eq_true hm
            have hw_out : w ∈ outBagAt c p := (ownerAt_eq_outBag c t p (hp_act p hp_mem) w).mp ho
            exact hnotB (outBagAt c p, compGatesAt c p, twTableAt c x p)
              (List.mem_map.mpr ⟨p, hp_mem, rfl⟩) hw_out
        exact fresh_wire_untouched_by_parents c ht hw hnone hs
      · intro it hit a1 b1 ha1 hb1
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hit
        have hst : s < t := parentsAt_lt c t s hs
        exact ih s hst (Nat.lt_trans hst ht) a1 b1 ha1 hb1
      · exact ha0
      · exact hb0
    have hgate : ∀ a0 b0, a0 < 2 ^ W.length → b0 < 2 ^ W.length →
        dmGate W c.gates[t]
          (dmMerge (x.padZeros c.ancillas) W (ps.map fun s => (outBagAt c s, twTableAt c x s))) a0 b0 =
          redDMOfState (evalQGates (compGatesAt c t) (basisState (x.padZeros c.ancillas))) W a0 b0 := by
      intro a0 b0 ha0 hb0
      have hsub : ∀ w, gateTouches w c.gates[t] = true → w ∈ W := fun w htw => by
        unfold W workBagAt; rw [hgt]
        exact List.mem_filter.mpr ⟨List.mem_finRange w, by unfold stepWorkPred; rw [htw]; rfl⟩
      rw [compGatesAt_eq c ht, evalQGates_append]
      have hstep : evalQGates [c.gates[t]] (evalQGates (ps.flatMap (compGatesAt c)) (basisState (x.padZeros c.ancillas))) =
          applyQGate c.gates[t] (evalQGates (ps.flatMap (compGatesAt c)) (basisState (x.padZeros c.ancillas))) := rfl
      rw [hstep]
      exact dmGate_eq_redDMOfState _ W (workBagAt_nodup c t) c.gates[t] (fun w hw => hsub w hw) _ hmerge ha0 hb0
    exact dmTrace_eq_redDMOfState _ W (outBagAt c t) (workBagAt_nodup c t) (outBagAt_nodup c t)
      (fun w hw => outBagAt_sub_workBagAt c t hw) _ hgate ha hb

/-- Exact integer magnitude bound for every entry of `twTableAt c x t`. -/
theorem twTableAt_natAbs_le {n : Nat} (c : QuantumCircuit n) (x : Bits n)
    {t : Nat} (ht : t < c.gates.length)
    {a b : Nat} (ha : a < 2 ^ (outBagAt c t).length) (hb : b < 2 ^ (outBagAt c t).length) :
    (twTableAt c x t a b).natAbs ≤ 2 ^ compHAt c t := by
  rw [twTableAt_eq_redDMOfState c x t ht a b ha hb]
  exact Nat.le_trans (redDMOfState_natAbs_le _ _ (outBagAt_nodup c t) a b)
    (by rw [stateNormSq_evalQGates_basisState]; exact Nat.le_refl _)

/-- Every component's Hadamard count is bounded by the total circuit Hadamard count. -/
theorem compHAt_le_hCount {n : Nat} (c : QuantumCircuit n) {t : Nat} (ht : t < c.gates.length) :
    compHAt c t ≤ hCount c.gates := by
  let z0 : Bits (n + c.ancillas) := Nat.zero_add (n + c.ancillas) ▸ Bits.nil.padZeros (n + c.ancillas)
  have ⟨_, _, _, hH⟩ := evalQGates_take_eq_active_dead c z0 (t + 1) (Nat.succ_le_of_lt ht)
  have htake_le : hCount (c.gates.take (t + 1)) ≤ hCount c.gates := by
    have : c.gates = c.gates.take (t + 1) ++ c.gates.drop (t + 1) := (List.take_append_drop (t + 1) c.gates).symm
    have h1 := congrArg hCount this
    rw [hCount_append] at h1; omega
  have hmem_le : ∀ (l : List Nat), t ∈ l → compHAt c t ≤ hCount (l.flatMap (compGatesAt c)) := by
    intro l hl
    obtain ⟨pre, suf, rfl⟩ := List.append_of_mem hl
    rw [List.flatMap_append, List.flatMap_cons, hCount_append, hCount_append]
    unfold compHAt; omega
  cases hemp : (outBagAt c t).isEmpty
  · have ht_act : t ∈ activeComps c (t + 1) := by
      rw [mem_activeComps_iff]
      cases hb : outBagAt c t with
      | nil => rw [hb] at hemp; cases hemp
      | cons w0 _ =>
        have hw0 : w0 ∈ outBagAt c t := by rw [hb]; exact List.mem_cons_self ..
        unfold outBagAt at hw0; rw [List.getElem?_eq_getElem ht] at hw0
        simp only [stepOutBag, stepOutPred, List.mem_filter, Bool.and_eq_true] at hw0
        exact ⟨w0, by simp [ownerAt, List.getElem?_eq_getElem ht, stepOwner, hw0.2.1, hw0.2.2]⟩
    have := hmem_le (activeComps c (t + 1)) ht_act
    omega
  · have ht_dead : t ∈ deadComps c (t + 1) := by
      unfold deadComps; exact List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_succ_self t), hemp⟩
    have := hmem_le (deadComps c (t + 1)) ht_dead
    omega

/-- Sum of Hadamard counts of any step's parents is bounded by `hCount c.gates`. -/
theorem parents_compHAt_sum_le {n : Nat} (c : QuantumCircuit n) {t : Nat} (ht : t < c.gates.length) :
    ((parentsAt c t).map (compHAt c)).sum ≤ hCount c.gates := by
  have h1 := compHAt_eq c ht
  have h2 := compHAt_le_hCount c ht
  omega

/-- Magnitude bound for `dmMerge` at step `t`: every entry has `natAbs ≤ 2 ^ hCount c.gates`. -/
theorem dmMerge_natAbs_le {n : Nat} (c : QuantumCircuit n) (x : Bits n)
    {t : Nat} (ht : t < c.gates.length) (a b : Nat) :
    (dmMerge (x.padZeros c.ancillas) (workBagAt c t)
      ((parentsAt c t).map fun s => (outBagAt c s, twTableAt c x s)) a b).natAbs ≤
      2 ^ hCount c.gates := by
  unfold dmMerge
  by_cases hfm : freshMatch (x.padZeros c.ancillas) (workBagAt c t)
      (((parentsAt c t).map fun s => (outBagAt c s, twTableAt c x s)).map Prod.fst) a b = true
  · simp only [hfm, ↓reduceIte]
    have hprod : ∀ l : List Nat, (∀ s ∈ l, s < t) →
        (dmMergeAux (workBagAt c t) a b (l.map fun s => (outBagAt c s, twTableAt c x s))).natAbs ≤
          2 ^ (l.map (compHAt c)).sum := by
      intro l hl
      induction l with
      | nil => simp [dmMergeAux]
      | cons s r ih =>
        simp only [List.map_cons, dmMergeAux, List.sum_cons, Int.natAbs_mul, Nat.pow_add]
        have hs : s < t := hl s (List.mem_cons_self ..)
        exact Nat.mul_le_mul
          (twTableAt_natAbs_le c x (Nat.lt_trans hs ht) (projBits_lt _ _ _) (projBits_lt _ _ _))
          (ih (fun s' hs' => hl s' (List.mem_cons_of_mem _ hs')))
    exact Nat.le_trans (hprod (parentsAt c t) (fun s hs => parentsAt_lt c t s hs))
      (Nat.pow_le_pow_right (by decide) (parents_compHAt_sum_le c ht))
  · simp only [hfm, Bool.false_eq_true, ↓reduceIte, Int.natAbs_zero]; exact Nat.zero_le _

/-- **Exact treewidth acceptance weight** (normalized to `c.output`'s component) and
    **exact treewidth decision procedure**. -/
def treewidthOutH {n : Nat} (c : QuantumCircuit n) : Nat :=
  match ownerAt c c.gates.length c.output with
  | none => 0
  | some t_out => compHAt c t_out

def treewidthAcceptWeight {n : Nat} (c : QuantumCircuit n) (x : Bits n) : Int :=
  match ownerAt c c.gates.length c.output with
  | none => if (x.padZeros c.ancillas).get c.output then 1 else 0
  | some t_out => twTableAt c x t_out 1 1

def treewidthSimAccept {n : Nat} (c : QuantumCircuit n) (x : Bits n) : Bool :=
  decide (3 * treewidthAcceptWeight c x ≥ 2 * (2 ^ treewidthOutH c : Int))

/-- **EXACT ACCEPTANCE WEIGHT THEOREM:**
    `acceptWeight (runQuantum c x) c.output = treewidthAcceptWeight c x * 2 ^ (hCount c.gates - treewidthOutH c)`
    with `treewidthOutH c ≤ hCount c.gates`. -/
theorem treewidthAcceptWeight_eq {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    treewidthOutH c ≤ hCount c.gates ∧
    (acceptWeight (runQuantum c x) c.output : Int) =
      treewidthAcceptWeight c x * (2 ^ (hCount c.gates - treewidthOutH c) : Int) := by
  let L := c.gates.length
  let init := x.padZeros c.ancillas
  have ⟨hDeadW, hAD, hEval, hH⟩ := evalQGates_take_eq_active_dead c init L (Nat.le_refl L)
  have htakeL : c.gates.take L = c.gates := List.take_of_length_le (Nat.le_refl L)
  rw [htakeL] at hEval hH
  unfold runQuantum treewidthOutH treewidthAcceptWeight
  cases ho : ownerAt c L c.output with
  | none =>
    simp only [Nat.zero_le, Nat.sub_zero, true_and]
    -- Every active and dead component is wire-disjoint from c.output!
    have hunt : gatesTouch c.output c.gates = false := by
      cases ht' : gatesTouch c.output c.gates with
      | false => rfl
      | true =>
        exfalso
        -- If c.output was ever touched by any gate in c.gates, it would be owned at L!
        suffices ∀ t, t ≤ L → gatesTouch c.output (c.gates.take t) = true →
            (ownerAt c t c.output).isSome = true by
          have := this L (Nat.le_refl L) (by rw [htakeL]; exact ht')
          rw [ho] at this; cases this
        intro t
        induction t with
        | zero => intro _ h; simp [gatesTouch] at h
        | succ t ih =>
          intro ht1 hgt'
          have ht : t < L := Nat.lt_of_succ_le ht1
          rw [List.take_succ_eq_append_getElem ht, gatesTouch_append, gatesTouch_cons,
              gatesTouch_nil, Bool.or_false, Bool.or_eq_true] at hgt'
          simp only [ownerAt, List.getElem?_eq_getElem ht, stepOwner]
          by_cases hwp : stepWorkPred (ownerAt c t) c.gates[t] c.output = true
          · simp [hwp]
          · simp only [hwp, Bool.false_eq_true, ↓reduceIte]
            cases hgt' with
            | inl hprev => exact ih (Nat.le_of_lt ht) hprev
            | inr hnow => exfalso; apply hwp; unfold stepWorkPred; rw [hnow]; rfl
    have hP : gatesWithin (fun w => !decide (w = c.output)) c.gates := fun g hg w htw => by
      cases hw : decide (w = c.output) with
      | false => simp [hw]
      | true =>
        have heq : w = c.output := of_decide_eq_true hw
        have : gatesTouch c.output c.gates = true := by
          unfold gatesTouch; exact List.any_eq_true.mpr ⟨g, hg, heq ▸ htw⟩
        rw [hunt] at this; cases this
    have hfac := acceptWeight_disjoint_append (fun w => decide (w = c.output)) [] c.gates
      (gatesWithin_nil _) hP init c.output (by simp)
    simp only [List.nil_append, evalQGates, List.foldl_nil] at hfac
    have hbase : acceptWeight (basisState init) c.output = if init.get c.output then 1 else 0 := by
      unfold acceptWeight basisState
      have h1 : ∀ bs : Bits (n + c.ancillas),
          (if bs.get c.output then (if bs = init then (1 : Int) else 0).natAbs ^ 2 else 0) =
          if bs = init then (if init.get c.output then 1 else 0) else 0 := fun bs => by
        by_cases h : bs = init
        · subst h; cases init.get c.output <;> simp
        · cases bs.get c.output <;> simp [h]
      rw [sumOver_congr h1]
      have h2 := CutwidthCore.sumOverInt_eq_single init (if init.get c.output then (1 : Int) else 0)
      have h3 : CutwidthCore.sumOverInt (n + c.ancillas)
          (fun bs => ((if bs = init then (if init.get c.output then (1 : Nat) else 0) else 0 : Nat) : Int)) =
          CutwidthCore.sumOverInt (n + c.ancillas)
          (fun bs => if bs = init then (if init.get c.output then (1 : Int) else 0) else 0) := by
        apply CutwidthCore.sumOverInt_congr; intro bs
        by_cases h : bs = init <;> cases init.get c.output <;> simp [h]
      rw [CutwidthCore.sumOverInt_ofNat] at h3
      have h4 : (sumOver (n + c.ancillas) (fun bs => if bs = init then (if init.get c.output then 1 else 0) else 0) : Int) =
          if init.get c.output then 1 else 0 := h3.trans h2
      cases hb : init.get c.output <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at h4 ⊢ <;> exact Int.ofNat.inj h4
    have hfac' : acceptWeight (evalQGates c.gates (basisState init)) c.output =
        (if init.get c.output then 1 else 0) * 2 ^ hCount c.gates := by
      unfold evalQGates; rw [hfac, hbase]
    rw [hfac']
    cases init.get c.output <;> simp
  | some t_out =>
    have ht_lt : t_out < L := ownerAt_lt c L c.output t_out ho
    have hH_le : compHAt c t_out ≤ hCount c.gates := compHAt_le_hCount c ht_lt
    refine ⟨hH_le, ?_⟩
    have hsing : outBagAt c t_out = [c.output] := outBagAt_final_eq_singleton c ho
    have ht_act : t_out ∈ activeComps c L := (mem_activeComps_iff c L t_out).mpr ⟨c.output, ho⟩
    -- Separate t_out from the other activeComps and deadComps!
    let otherAct := (activeComps c L).filter (fun s => !decide (s = t_out))
    have hnd_oa : otherAct.Nodup := (activeComps_nodup c L).filter _
    have hnd_split : (t_out :: otherAct).Nodup := by
      rw [List.nodup_cons]
      exact ⟨by simp [otherAct], hnd_oa⟩
    have heq_split : ∀ x, x ∈ activeComps c L ↔ x ∈ t_out :: otherAct := by
      intro x; simp only [List.mem_cons, otherAct, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
      constructor
      · intro hx; by_cases h : x = t_out; exact Or.inl h; exact Or.inr ⟨hx, h⟩
      · rintro (rfl | ⟨hx, _⟩); exact ht_act; exact hx
    have hact_disj : ∀ x ∈ activeComps c L, ∀ y ∈ activeComps c L, x ≠ y →
        ∀ w, gatesTouch w (compGatesAt c x) = true → gatesTouch w (compGatesAt c y) = false := by
      intro x hx y hy hne w hw
      exact (active_comp_inv c L).2 x y hne
        ((mem_activeComps_iff c L x).mp hx) ((mem_activeComps_iff c L y).mp hy) w hw
    have hperm := evalQGates_flatMap_perm (compGatesAt c) (activeComps c L) (t_out :: otherAct)
      (activeComps_nodup c L) hnd_split heq_split hact_disj (basisState init)
    have hpermH := hCount_flatMap_perm (compGatesAt c) (activeComps c L) (t_out :: otherAct)
      (activeComps_nodup c L) hnd_split heq_split
    let otherGates := otherAct.flatMap (compGatesAt c) ++ (deadComps c L).flatMap (compGatesAt c)
    have heval_split : evalQGates c.gates (basisState init) =
        evalQGates (compGatesAt c t_out ++ otherGates) (basisState init) := by
      rw [hEval, evalQGates_append, hperm, List.flatMap_cons, ← evalQGates_append, List.append_assoc]
    have hH_split : hCount c.gates = compHAt c t_out + hCount otherGates := by
      rw [hH, hpermH, List.flatMap_cons, hCount_append, hCount_append]; unfold compHAt; omega
    -- Mask P = wires touched by compGatesAt c t_out OR equal to c.output
    let P : Fin (n + c.ancillas) → Bool := fun w => decide (w = c.output) || gatesTouch w (compGatesAt c t_out)
    have h1P : gatesWithin P (compGatesAt c t_out) := fun g hg w htw => by
      have : gatesTouch w (compGatesAt c t_out) = true := by unfold gatesTouch; exact List.any_eq_true.mpr ⟨g, hg, htw⟩
      simp [P, this]
    have h2P : gatesWithin (fun w => !P w) otherGates := by
      intro g hg w htw
      have hnot_out : w ≠ c.output := by
        intro heq
        rw [List.mem_append] at hg
        cases hg with
        | inl h1 =>
          obtain ⟨s, hs, hg'⟩ := List.mem_flatMap.mp h1
          have hts : gatesTouch c.output (compGatesAt c s) = true := by
            unfold gatesTouch; exact List.any_eq_true.mpr ⟨g, hg', heq ▸ htw⟩
          have hs_act := (List.mem_filter.mp hs).1
          have hs_ne : s ≠ t_out := by have := (List.mem_filter.mp hs).2; simp at this; exact this
          rcases (active_comp_inv c L).1 s ((mem_activeComps_iff c L s).mp hs_act) c.output hts with ho' | ⟨hne', _, _⟩
          · rw [ho] at ho'; exact hs_ne (Option.some.inj ho').symm
          · exact hne' rfl
        | inr h2 =>
          obtain ⟨s, hs, hg'⟩ := List.mem_flatMap.mp h2
          have hts : gatesTouch c.output (compGatesAt c s) = true := by
            unfold gatesTouch; exact List.any_eq_true.mpr ⟨g, hg', heq ▸ htw⟩
          exact (hDeadW s hs c.output hts).1 rfl
      have hnot_t : gatesTouch w (compGatesAt c t_out) = false := by
        cases htw' : gatesTouch w (compGatesAt c t_out) with
        | false => rfl
        | true =>
          exfalso
          rw [List.mem_append] at hg
          cases hg with
          | inl h1 =>
            obtain ⟨s, hs, hg'⟩ := List.mem_flatMap.mp h1
            have hts : gatesTouch w (compGatesAt c s) = true := by unfold gatesTouch; exact List.any_eq_true.mpr ⟨g, hg', htw⟩
            have hs_act := (List.mem_filter.mp hs).1
            have hs_ne : t_out ≠ s := by have := (List.mem_filter.mp hs).2; simp at this; exact Ne.symm this
            have := hact_disj t_out ht_act s hs_act hs_ne w htw'
            rw [hts] at this; cases this
          | inr h2 =>
            obtain ⟨s, hs, hg'⟩ := List.mem_flatMap.mp h2
            have hts : gatesTouch w (compGatesAt c s) = true := by unfold gatesTouch; exact List.any_eq_true.mpr ⟨g, hg', htw⟩
            have := hAD t_out ht_act s hs w htw'
            rw [hts] at this; cases this
      simp [P, hnot_out, hnot_t]
    have hfac := acceptWeight_disjoint_append P (compGatesAt c t_out) otherGates h1P h2P init c.output (by simp [P])
    rw [heval_split, hfac]
    -- Show twTableAt c x t_out 1 1 = acceptWeight (evalQGates (compGatesAt c t_out) (basisState init)) c.output
    have htw11 : twTableAt c x t_out 1 1 = (acceptWeight (evalQGates (compGatesAt c t_out) (basisState init)) c.output : Int) := by
      have hlt1 : 1 < 2 ^ (outBagAt c t_out).length := by rw [hsing]; simp
      rw [twTableAt_eq_redDMOfState c x t_out ht_lt 1 1 hlt1 hlt1, hsing]
      unfold redDMOfState acceptWeight
      rw [← CutwidthCore.sumOverInt_ofNat]
      apply CutwidthCore.sumOverInt_congr; intro bs
      simp only [matchesList, matchesListAux, setList, setListAux, Nat.testBit_zero, Bool.and_true]
      cases hb : bs.get c.output
      · simp
      · have hset : bs.set c.output true = bs := by rw [← hb, Bits.set_get]
        have hsq := Int.natAbs_mul_self (a := (evalQGates (compGatesAt c t_out) (basisState init)).amp bs)
        have hpow2 : (((evalQGates (compGatesAt c t_out) (basisState init)).amp bs).natAbs ^ 2 : Nat) =
            ((evalQGates (compGatesAt c t_out) (basisState init)).amp bs).natAbs *
            ((evalQGates (compGatesAt c t_out) (basisState init)).amp bs).natAbs := Nat.pow_two _
        simp only [decide_true, beq_self_eq_true, ↓reduceIte, hset, hpow2]
        exact hsq.symm
    have hsub : hCount c.gates - compHAt c t_out = hCount otherGates := by omega
    dsimp only
    rw [Int.natCast_mul, htw11, hsub, Int.natCast_pow]; rfl

/-- **EXACT DECISION EQUIVALENCE:** `treewidthSimAccept c x = true ↔ accepts (runQuantum c x) c.output`. -/
theorem treewidthSimAccept_iff_accepts {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    treewidthSimAccept c x = true ↔ accepts (runQuantum c x) c.output := by
  have ⟨hH_le, hEq⟩ := treewidthAcceptWeight_eq c x
  unfold treewidthSimAccept accepts
  rw [decide_eq_true_eq]
  have hhad : (runQuantum c x).hadamards = hCount c.gates := by
    unfold runQuantum
    suffices ∀ (gs : List (QGate (n + c.ancillas))) (st : QState (n + c.ancillas)),
        (evalQGates gs st).hadamards = st.hadamards + hCount gs by
      simpa [basisState] using this c.gates (basisState (x.padZeros c.ancillas))
    intro gs
    induction gs with
    | nil => intro st; simp [evalQGates, hCount]
    | cons g r ih =>
      intro st
      rw [show evalQGates (g :: r) st = evalQGates r (applyQGate g st) from rfl, ih]
      cases g <;> simp [applyQGate, hCount] <;> omega
  rw [hhad]
  have hpos : (0 : Int) < (2 ^ (hCount c.gates - treewidthOutH c) : Int) := by
    exact Int.natCast_pos.mpr (Nat.pos_of_ne_zero (Nat.ne_of_gt (Nat.one_le_pow _ 2 (by decide))))
  have hpow : (2 ^ hCount c.gates : Int) =
      (2 ^ treewidthOutH c : Int) * (2 ^ (hCount c.gates - treewidthOutH c) : Int) := by
    have : hCount c.gates = treewidthOutH c + (hCount c.gates - treewidthOutH c) := by omega
    have hpowN : 2 ^ hCount c.gates = 2 ^ treewidthOutH c * 2 ^ (hCount c.gates - treewidthOutH c) := by
      rw [← Nat.pow_add, ← this]
    have hpowZ : ((2 ^ hCount c.gates : Nat) : Int) =
        ((2 ^ treewidthOutH c : Nat) : Int) * ((2 ^ (hCount c.gates - treewidthOutH c) : Nat) : Int) := by
      rw [hpowN, Int.natCast_mul]
    simpa [Int.natCast_pow] using hpowZ
  constructor
  · intro h
    have hmul : 3 * treewidthAcceptWeight c x * (2 ^ (hCount c.gates - treewidthOutH c) : Int) ≥
        2 * (2 ^ treewidthOutH c : Int) * (2 ^ (hCount c.gates - treewidthOutH c) : Int) :=
      Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hpos)
    have h1 : (3 : Int) * (acceptWeight (runQuantum c x) c.output : Int) ≥ 2 * (2 ^ hCount c.gates : Int) := by
      rw [hEq, hpow]
      have hcalc : (2 : Int) * ((2 ^ treewidthOutH c : Int) * (2 ^ (hCount c.gates - treewidthOutH c) : Int)) ≤
          3 * (treewidthAcceptWeight c x * (2 ^ (hCount c.gates - treewidthOutH c) : Int)) := by
        rw [← Int.mul_assoc, ← Int.mul_assoc]; exact hmul
      exact hcalc
    have h1' : ((2 * 2 ^ hCount c.gates : Nat) : Int) ≤ ((3 * acceptWeight (runQuantum c x) c.output : Nat) : Int) := by
      simpa [Int.natCast_mul] using h1
    exact Int.ofNat_le.mp h1'
  · intro h
    have h1 : (2 : Int) * ((2 ^ treewidthOutH c : Int) * (2 ^ (hCount c.gates - treewidthOutH c) : Int)) ≤
        3 * (treewidthAcceptWeight c x * (2 ^ (hCount c.gates - treewidthOutH c) : Int)) := by
      rw [← hpow, ← hEq]
      have h' : ((2 * 2 ^ hCount c.gates : Nat) : Int) ≤ ((3 * acceptWeight (runQuantum c x) c.output : Nat) : Int) :=
        Int.ofNat_le.mpr h
      simpa [Int.natCast_mul] using h'
    have h2 : (2 * (2 ^ treewidthOutH c : Int)) * (2 ^ (hCount c.gates - treewidthOutH c) : Int) ≤
        (3 * treewidthAcceptWeight c x) * (2 ^ (hCount c.gates - treewidthOutH c) : Int) := by
      rw [Int.mul_assoc, Int.mul_assoc]; exact h1
    exact Int.le_of_mul_le_mul_right h2 hpos

theorem treewidthSimAccept_false_of_rejects {n : Nat} (c : QuantumCircuit n) (x : Bits n)
    (hrej : rejects (runQuantum c x) c.output) :
    treewidthSimAccept c x = false := by
  cases h : treewidthSimAccept c x with
  | false => rfl
  | true =>
    exfalso
    have hacc := (treewidthSimAccept_iff_accepts c x).mp h
    dsimp only [PvsBQP.accepts, PvsBQP.rejects] at hacc hrej
    have hpos : 0 < 2 ^ (runQuantum c x).hadamards := Nat.pos_of_ne_zero (Nat.ne_of_gt (Nat.one_le_pow _ 2 (by decide)))
    omega

end TreewidthCore
end PvsBQP
