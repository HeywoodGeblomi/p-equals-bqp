import CascadeCore

/-!
# Exact 4-State Z/X-Basis (`|0⟩` / `|1⟩` / `|+⟩` / `unknown`) Constant Propagation (`propPlus`)

Strengthens `propBasis` (3-state `|0⟩`/`|1⟩`/`unknown`) to 4-state Z/X-basis constant propagation
(`|0⟩` / `|1⟩` / `|+⟩` / `unknown`) on `QuantumCircuit n`:

- Ancilla wires (`i.val < c.ancillas`) start known `|0⟩`; input wires start `unknown`.
- `X t`:
  - `t = |+⟩` → drop gate (exact `+1` eigenstate of `X_t`);
  - otherwise → emit `X t`, flip `|0⟩ ↔ |1⟩` (`unknown ↦ unknown`).
- `H t`:
  - emit `H t`, transition `|0⟩ ↦ |+⟩`, `|+⟩ ↦ |0⟩`, `|1⟩/unknown ↦ unknown`.
- `CNOT c t`:
  - `c = |0⟩` or `t = |+⟩` → drop gate;
  - `c = |1⟩` → emit `X t`, flip known state of `t`;
  - otherwise (`c ∈ {|+⟩, unknown}`, `t ≠ |+⟩`) → emit `CNOT c t`, set `c := unknown`, `t := unknown`.
- `Toffoli a b t`:
  - `a = |0⟩` or `b = |0⟩` or `t = |+⟩` → drop gate;
  - `a = |1⟩, b = |1⟩` → emit `X t`, flip known state of `t`;
  - `a = |1⟩, b ≠ |1⟩` → emit `CNOT b t`, set `b := unknown`, `t := unknown`;
  - `b = |1⟩, a ≠ |1⟩` → emit `CNOT a t`, set `a := unknown`, `t := unknown`;
  - otherwise → emit `Toffoli a b t`, set `a := unknown`, `b := unknown`, `t := unknown`.

Proves exact state, acceptance-weight, acceptance/rejection, and decision preservation,
gate-length monotonicity, and defines the composed normalizers `reducePlusCascade` and
`normalizeConePlus`.
-/

namespace PvsBQP
namespace PropPlusCore

open PvsBQP.SparseHadamardAttack
open PvsBQP.InterferenceAttack
open PvsBQP.FinalInterferenceAttack
open PvsBQP.PropBasisCore
open PvsBQP.CommuteCancelCore
open PvsBQP.CascadeCore

private theorem ite_neg' {α : Sort u} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

private theorem dite_pos' {α : Sort u} {c : Prop} [Decidable c] {a : c → α} {b : ¬ c → α} (h : c) :
    (if hc : c then a hc else b hc) = a h := by simp [h]

private theorem bits_flip_comm {m : Nat} (bs : Bits m) (i j : Fin m) :
    (bs.flip i).flip j = (bs.flip j).flip i := by
  by_cases h : i = j
  · subst h; rfl
  · unfold Bits.flip
    rw [Bits.get_set_ne bs h, Bits.get_set_ne bs (Ne.symm h), Bits.set_set_ne bs h]

private theorem bits_get_set_self {m : Nat} (bs : Bits m) (t : Fin m) (v : Bool) :
    (bs.set t v).get t = v :=
  Bits.get_set_same bs t v

private theorem bits_set_set_self {m : Nat} (bs : Bits m) (t : Fin m) (u v : Bool) :
    (bs.set t u).set t v = bs.set t v := by
  apply Bits.ext
  intro j
  by_cases h : j = t
  · subst h; rw [Bits.get_set_same, Bits.get_set_same]
  · rw [Bits.get_set_ne _ (Ne.symm h), Bits.get_set_ne _ (Ne.symm h), Bits.get_set_ne _ (Ne.symm h)]

private theorem bits_set_flip_self {m : Nat} (bs : Bits m) (t : Fin m) (v : Bool) :
    (bs.flip t).set t v = bs.set t v := by
  unfold Bits.flip
  exact bits_set_set_self bs t (!bs.get t) v

private theorem bits_flip_set_self {m : Nat} (bs : Bits m) (t : Fin m) (v : Bool) :
    (bs.set t v).flip t = bs.set t (!v) := by
  unfold Bits.flip
  rw [bits_get_set_self, bits_set_set_self]

/-! ## 1. 4-State Wire Domain & Mask Operations -/

inductive WireState4 where
  | zero
  | one
  | plus
  | unknown
  deriving DecidableEq, Repr

def WireState4.flip : WireState4 → WireState4
  | .zero => .one
  | .one => .zero
  | .plus => .plus
  | .unknown => .unknown

def WireState4.had : WireState4 → WireState4
  | .zero => .plus
  | .plus => .zero
  | .one => .unknown
  | .unknown => .unknown

def initMask4 (n anc : Nat) : Fin (n + anc) → WireState4 :=
  fun i => if i.val < anc then .zero else .unknown

def updState4 {m : Nat} (s : Fin m → WireState4) (t : Fin m) (v : WireState4) :
    Fin m → WireState4 :=
  fun i => if i = t then v else s i

def flipState4 {m : Nat} (s : Fin m → WireState4) (t : Fin m) : Fin m → WireState4 :=
  updState4 s t (s t).flip

def hadState4 {m : Nat} (s : Fin m → WireState4) (t : Fin m) : Fin m → WireState4 :=
  updState4 s t (s t).had

def dirtyState4 {m : Nat} (s : Fin m → WireState4) (t : Fin m) : Fin m → WireState4 :=
  updState4 s t .unknown

/-! ## 2. Forward 4-State Z/X-Basis Constant Propagation Pass (`propPlus`) -/

def propPlusGates {m : Nat} (s : Fin m → WireState4) : List (QGate m) → List (QGate m)
  | [] => []
  | .x t :: gs =>
    match s t with
    | .plus => propPlusGates s gs
    | _ => .x t :: propPlusGates (flipState4 s t) gs
  | .h t :: gs =>
    .h t :: propPlusGates (hadState4 s t) gs
  | .cnot c t h :: gs =>
    match s t with
    | .plus => propPlusGates s gs
    | _ =>
      match s c with
      | .zero => propPlusGates s gs
      | .one => .x t :: propPlusGates (flipState4 s t) gs
      | .plus => .cnot c t h :: propPlusGates (dirtyState4 (dirtyState4 s c) t) gs
      | .unknown => .cnot c t h :: propPlusGates (dirtyState4 (dirtyState4 s c) t) gs
  | .toffoli a b t ha hb :: gs =>
    match s t with
    | .plus => propPlusGates s gs
    | _ =>
      match s a, s b with
      | .zero, _ => propPlusGates s gs
      | _, .zero => propPlusGates s gs
      | .one, .one => .x t :: propPlusGates (flipState4 s t) gs
      | .one, .plus => .cnot b t hb :: propPlusGates (dirtyState4 (dirtyState4 s b) t) gs
      | .one, .unknown => .cnot b t hb :: propPlusGates (dirtyState4 (dirtyState4 s b) t) gs
      | .plus, .one => .cnot a t ha :: propPlusGates (dirtyState4 (dirtyState4 s a) t) gs
      | .unknown, .one => .cnot a t ha :: propPlusGates (dirtyState4 (dirtyState4 s a) t) gs
      | .plus, .plus =>
          .toffoli a b t ha hb :: propPlusGates (dirtyState4 (dirtyState4 (dirtyState4 s a) b) t) gs
      | .plus, .unknown =>
          .toffoli a b t ha hb :: propPlusGates (dirtyState4 (dirtyState4 (dirtyState4 s a) b) t) gs
      | .unknown, .plus =>
          .toffoli a b t ha hb :: propPlusGates (dirtyState4 (dirtyState4 (dirtyState4 s a) b) t) gs
      | .unknown, .unknown =>
          .toffoli a b t ha hb :: propPlusGates (dirtyState4 (dirtyState4 (dirtyState4 s a) b) t) gs

def propPlus {n : Nat} (c : QuantumCircuit n) : QuantumCircuit n :=
  { ancillas := c.ancillas
    gates := propPlusGates (initMask4 n c.ancillas) c.gates
    output := c.output }

theorem propPlusGates_length_le {m : Nat} (s : Fin m → WireState4) (gs : List (QGate m)) :
    (propPlusGates s gs).length ≤ gs.length := by
  induction gs generalizing s with
  | nil => simp [propPlusGates]
  | cons g rest ih =>
    cases g with
    | x t =>
      unfold propPlusGates
      cases hst : s t <;> simp only [List.length_cons]
      · exact Nat.succ_le_succ (ih _)
      · exact Nat.succ_le_succ (ih _)
      · exact Nat.le_succ_of_le (ih _)
      · exact Nat.succ_le_succ (ih _)
    | h t =>
      simp only [propPlusGates, List.length_cons]
      exact Nat.succ_le_succ (ih _)
    | cnot c t h =>
      unfold propPlusGates
      cases hst : s t <;> simp only []
      · cases hsc : s c <;> simp only [List.length_cons]
        · exact Nat.le_succ_of_le (ih _)
        · exact Nat.succ_le_succ (ih _)
        · exact Nat.succ_le_succ (ih _)
        · exact Nat.succ_le_succ (ih _)
      · cases hsc : s c <;> simp only [List.length_cons]
        · exact Nat.le_succ_of_le (ih _)
        · exact Nat.succ_le_succ (ih _)
        · exact Nat.succ_le_succ (ih _)
        · exact Nat.succ_le_succ (ih _)
      · simp only [List.length_cons]; exact Nat.le_succ_of_le (ih _)
      · cases hsc : s c <;> simp only [List.length_cons]
        · exact Nat.le_succ_of_le (ih _)
        · exact Nat.succ_le_succ (ih _)
        · exact Nat.succ_le_succ (ih _)
        · exact Nat.succ_le_succ (ih _)
    | toffoli a b t ha hb =>
      unfold propPlusGates
      cases hst : s t <;> simp only []
      · cases hsa : s a <;> cases hsb : s b <;> simp only [List.length_cons] <;>
          first | exact Nat.le_succ_of_le (ih _) | exact Nat.succ_le_succ (ih _)
      · cases hsa : s a <;> cases hsb : s b <;> simp only [List.length_cons] <;>
          first | exact Nat.le_succ_of_le (ih _) | exact Nat.succ_le_succ (ih _)
      · simp only [List.length_cons]; exact Nat.le_succ_of_le (ih _)
      · cases hsa : s a <;> cases hsb : s b <;> simp only [List.length_cons] <;>
          first | exact Nat.le_succ_of_le (ih _) | exact Nat.succ_le_succ (ih _)

theorem propPlus_gates_le {n : Nat} (c : QuantumCircuit n) :
    (propPlus c).gates.length ≤ c.gates.length :=
  propPlusGates_length_le (initMask4 n c.ancillas) c.gates

/-! ## 3. Semantic Invariant (`StateConsistent4`) & Exact Soundness -/

/-- Exact 4-state Z/X-basis soundness predicate:
    - `zero`: every nonzero amplitude has bit `i = false`
    - `one`:  every nonzero amplitude has bit `i = true`
    - `plus`: exact `+1` eigenstate of `X_i` (`st.amp (bs.flip i) = st.amp bs`)
    - `unknown`: unconstrained -/
def StateConsistent4 {m : Nat} (s : Fin m → WireState4) (st : QState m) : Prop :=
  ∀ i : Fin m,
    (s i = .zero → ∀ bs : Bits m, st.amp bs ≠ 0 → bs.get i = false) ∧
    (s i = .one  → ∀ bs : Bits m, st.amp bs ≠ 0 → bs.get i = true) ∧
    (s i = .plus → ∀ bs : Bits m, st.amp (bs.flip i) = st.amp bs)

theorem stateConsistent4_init {n : Nat} (x : Bits n) (anc : Nat) :
    StateConsistent4 (initMask4 n anc) (basisState (x.padZeros anc)) := by
  intro i
  refine ⟨?_, ?_, ?_⟩
  · intro hi bs hne
    unfold initMask4 at hi
    have hlt : i.val < anc := by
      by_cases h : i.val < anc
      · exact h
      · simp [h] at hi
    unfold basisState at hne
    have heq : bs = x.padZeros anc := by
      apply Classical.byContradiction
      intro hneq; apply hne; simp [hneq]
    subst heq
    rw [LHC.Bits.get_padZeros x anc i.val i.isLt]
    exact dite_pos' hlt
  · intro hi
    unfold initMask4 at hi
    by_cases h : i.val < anc <;> simp [h] at hi
  · intro hi
    unfold initMask4 at hi
    by_cases h : i.val < anc <;> simp [h] at hi

private theorem amp_zero_of_zero4 {m : Nat} {s : Fin m → WireState4} {st : QState m}
    (hs : StateConsistent4 s st) {c : Fin m} (hc : s c = .zero) {bs : Bits m} (hb : bs.get c = true) :
    st.amp bs = 0 := by
  apply Classical.byContradiction
  intro hne
  have := (hs c).1 hc bs hne
  rw [hb] at this
  cases this

private theorem amp_zero_of_one4 {m : Nat} {s : Fin m → WireState4} {st : QState m}
    (hs : StateConsistent4 s st) {c : Fin m} (hc : s c = .one) {bs : Bits m} (hb : bs.get c = false) :
    st.amp bs = 0 := by
  apply Classical.byContradiction
  intro hne
  have := (hs c).2.1 hc bs hne
  rw [hb] at this
  cases this

theorem stateConsistent4_flip_x {m : Nat} {s : Fin m → WireState4} {st : QState m}
    (hs : StateConsistent4 s st) (t : Fin m) :
    StateConsistent4 (flipState4 s t) (applyQGate (.x t) st) := by
  intro i
  unfold flipState4 updState4
  by_cases hit : i = t
  · subst hit
    simp only [↓reduceIte, applyQGate]
    refine ⟨?_, ?_, ?_⟩
    · intro hfl bs hne
      have h1 : s i = .one := by cases hsi : s i <;> simp [WireState4.flip, hsi] at hfl; rfl
      have hget := (hs i).2.1 h1 (bs.flip i) hne
      rw [LHC.Bits.get_flip] at hget
      simp only [↓reduceIte] at hget
      cases hb : bs.get i <;> simp [hb] at hget ⊢
    · intro hfl bs hne
      have h0 : s i = .zero := by cases hsi : s i <;> simp [WireState4.flip, hsi] at hfl; rfl
      have hget := (hs i).1 h0 (bs.flip i) hne
      rw [LHC.Bits.get_flip] at hget
      simp only [↓reduceIte] at hget
      cases hb : bs.get i <;> simp [hb] at hget ⊢
    · intro hfl bs
      have hp : s i = .plus := by cases hsi : s i <;> simp [WireState4.flip, hsi] at hfl; rfl
      exact (hs i).2.2 hp (bs.flip i)
  · simp only [hit, ↓reduceIte, applyQGate]
    refine ⟨?_, ?_, ?_⟩
    · intro h0 bs hne
      have hget := (hs i).1 h0 (bs.flip t) hne
      rwa [LHC.Bits.get_flip, ite_neg' hit] at hget
    · intro h1 bs hne
      have hget := (hs i).2.1 h1 (bs.flip t) hne
      rwa [LHC.Bits.get_flip, ite_neg' hit] at hget
    · intro hp bs
      rw [bits_flip_comm bs i t]
      exact (hs i).2.2 hp (bs.flip t)

theorem stateConsistent4_had {m : Nat} {s : Fin m → WireState4} {st : QState m}
    (hs : StateConsistent4 s st) (t : Fin m) :
    StateConsistent4 (hadState4 s t) (applyQGate (.h t) st) := by
  intro i
  unfold hadState4 updState4
  by_cases hit : i = t
  · subst hit
    simp only [↓reduceIte, applyQGate]
    refine ⟨?_, ?_, ?_⟩
    · intro hhd bs hne
      have hp : s i = .plus := by cases hsi : s i <;> simp [WireState4.had, hsi] at hhd; rfl
      cases hbi : bs.get i with
      | false => rfl
      | true =>
        simp only [hbi, ↓reduceIte] at hne
        have heq : st.amp (bs.set i true) = st.amp (bs.set i false) := by
          have := (hs i).2.2 hp (bs.set i false)
          rwa [bits_flip_set_self] at this
        rw [heq, Int.sub_self] at hne
        exact absurd rfl hne
    · intro hhd
      cases hsi : s i <;> simp [WireState4.had, hsi] at hhd
    · intro hhd bs
      have h0 : s i = .zero := by cases hsi : s i <;> simp [WireState4.had, hsi] at hhd; rfl
      have hz1 : st.amp (bs.set i true) = 0 :=
        amp_zero_of_zero4 hs h0 (by rw [bits_get_set_self])
      have hz2 : st.amp ((bs.flip i).set i true) = 0 :=
        amp_zero_of_zero4 hs h0 (by rw [bits_get_set_self])
      rw [bits_set_flip_self bs i false, hz1, hz2]
      cases (bs.flip i).get i <;> cases bs.get i <;> simp
  · simp only [hit, ↓reduceIte, applyQGate]
    refine ⟨?_, ?_, ?_⟩
    · intro h0 bs hne
      by_cases hf : st.amp (bs.set t false) ≠ 0
      · have := (hs i).1 h0 (bs.set t false) hf
        rwa [Bits.get_set_ne _ (fun e => hit e.symm)] at this
      · have hf' : st.amp (bs.set t false) = 0 := Classical.not_not.mp hf
        have ht' : st.amp (bs.set t true) ≠ 0 := by
          intro h1'; apply hne; cases bs.get t <;> simp [hf', h1']
        have := (hs i).1 h0 (bs.set t true) ht'
        rwa [Bits.get_set_ne _ (fun e => hit e.symm)] at this
    · intro h1 bs hne
      by_cases hf : st.amp (bs.set t false) ≠ 0
      · have := (hs i).2.1 h1 (bs.set t false) hf
        rwa [Bits.get_set_ne _ (fun e => hit e.symm)] at this
      · have hf' : st.amp (bs.set t false) = 0 := Classical.not_not.mp hf
        have ht' : st.amp (bs.set t true) ≠ 0 := by
          intro h1'; apply hne; cases bs.get t <;> simp [hf', h1']
        have := (hs i).2.1 h1 (bs.set t true) ht'
        rwa [Bits.get_set_ne _ (fun e => hit e.symm)] at this
    · intro hp bs
      rw [Bits.get_flip_ne bs hit,
          Bits.flip_set_ne bs hit false,
          Bits.flip_set_ne bs hit true,
          (hs i).2.2 hp (bs.set t false),
          (hs i).2.2 hp (bs.set t true)]

theorem stateConsistent4_cnot_dirty {m : Nat} {s : Fin m → WireState4} {st : QState m}
    (hs : StateConsistent4 s st) (c t : Fin m) (h : c ≠ t) :
    StateConsistent4 (dirtyState4 (dirtyState4 s c) t) (applyQGate (.cnot c t h) st) := by
  intro i
  unfold dirtyState4 updState4
  by_cases hit : i = t
  · simp [hit]
  · by_cases hic : i = c
    · simp [hic]
    · simp only [hit, hic, ↓reduceIte, applyQGate]
      refine ⟨?_, ?_, ?_⟩
      · intro h0 bs hne
        split at hne
        · have := (hs i).1 h0 (bs.flip t) hne
          rwa [LHC.Bits.get_flip, ite_neg' hit] at this
        · exact (hs i).1 h0 bs hne
      · intro h1 bs hne
        split at hne
        · have := (hs i).2.1 h1 (bs.flip t) hne
          rwa [LHC.Bits.get_flip, ite_neg' hit] at this
        · exact (hs i).2.1 h1 bs hne
      · intro hp bs
        rw [Bits.get_flip_ne bs hic]
        split
        · rw [bits_flip_comm bs i t]
          exact (hs i).2.2 hp (bs.flip t)
        · exact (hs i).2.2 hp bs

theorem stateConsistent4_toffoli_dirty {m : Nat} {s : Fin m → WireState4} {st : QState m}
    (hs : StateConsistent4 s st) (a b t : Fin m) (ha : a ≠ t) (hb : b ≠ t) :
    StateConsistent4 (dirtyState4 (dirtyState4 (dirtyState4 s a) b) t)
      (applyQGate (.toffoli a b t ha hb) st) := by
  intro i
  unfold dirtyState4 updState4
  by_cases hit : i = t
  · simp [hit]
  · by_cases hib : i = b
    · simp [hib]
    · by_cases hia : i = a
      · simp [hia]
      · simp only [hit, hib, hia, ↓reduceIte, applyQGate]
        refine ⟨?_, ?_, ?_⟩
        · intro h0 bs hne
          split at hne
          · have := (hs i).1 h0 (bs.flip t) hne
            rwa [LHC.Bits.get_flip, ite_neg' hit] at this
          · exact (hs i).1 h0 bs hne
        · intro h1 bs hne
          split at hne
          · have := (hs i).2.1 h1 (bs.flip t) hne
            rwa [LHC.Bits.get_flip, ite_neg' hit] at this
          · exact (hs i).2.1 h1 bs hne
        · intro hp bs
          rw [Bits.get_flip_ne bs hia, Bits.get_flip_ne bs hib]
          split
          · rw [bits_flip_comm bs i t]
            exact (hs i).2.2 hp (bs.flip t)
          · exact (hs i).2.2 hp bs

theorem applyQGate_x_plus {m : Nat} {s : Fin m → WireState4} {st : QState m}
    (hs : StateConsistent4 s st) (t : Fin m) (ht : s t = .plus) :
    applyQGate (.x t) st = st := by
  cases st with
  | mk amp had =>
    simp only [applyQGate]
    congr 1
    funext bs
    exact (hs t).2.2 ht bs

theorem applyQGate_cnot_plus {m : Nat} {s : Fin m → WireState4} {st : QState m}
    (hs : StateConsistent4 s st) (c t : Fin m) (h : c ≠ t) (ht : s t = .plus) :
    applyQGate (.cnot c t h) st = st := by
  cases st with
  | mk amp had =>
    simp only [applyQGate]
    congr 1
    funext bs
    split
    · exact (hs t).2.2 ht bs
    · rfl

theorem applyQGate_toffoli_plus {m : Nat} {s : Fin m → WireState4} {st : QState m}
    (hs : StateConsistent4 s st) (a b t : Fin m) (ha : a ≠ t) (hb : b ≠ t) (ht : s t = .plus) :
    applyQGate (.toffoli a b t ha hb) st = st := by
  cases st with
  | mk amp had =>
    simp only [applyQGate]
    congr 1
    funext bs
    split
    · exact (hs t).2.2 ht bs
    · rfl

theorem applyQGate_cnot_zero4 {m : Nat} {s : Fin m → WireState4} {st : QState m}
    (hs : StateConsistent4 s st) (c t : Fin m) (h : c ≠ t) (hc : s c = .zero) :
    applyQGate (.cnot c t h) st = st := by
  cases st with
  | mk amp had =>
    simp only [applyQGate]
    congr 1
    funext bs
    by_cases hbc : bs.get c = true
    · simp only [hbc, ↓reduceIte]
      have h1 : amp (bs.flip t) = 0 :=
        amp_zero_of_zero4 hs hc (by rw [LHC.Bits.get_flip, ite_neg' h, hbc])
      have h2 : amp bs = 0 := amp_zero_of_zero4 hs hc hbc
      rw [h1, h2]
    · simp [hbc]

theorem applyQGate_cnot_one4 {m : Nat} {s : Fin m → WireState4} {st : QState m}
    (hs : StateConsistent4 s st) (c t : Fin m) (h : c ≠ t) (hc : s c = .one) :
    applyQGate (.cnot c t h) st = applyQGate (.x t) st := by
  cases st with
  | mk amp had =>
    simp only [applyQGate]
    congr 1
    funext bs
    cases hbc : bs.get c with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h1 : amp bs = 0 := amp_zero_of_one4 hs hc hbc
      have h2 : amp (bs.flip t) = 0 :=
        amp_zero_of_one4 hs hc (by rw [LHC.Bits.get_flip, ite_neg' h, hbc])
      rw [h1, h2]

theorem applyQGate_toffoli_zero4 {m : Nat} {s : Fin m → WireState4} {st : QState m}
    (hs : StateConsistent4 s st) (a b t : Fin m) (ha : a ≠ t) (hb : b ≠ t)
    (h0 : s a = .zero ∨ s b = .zero) :
    applyQGate (.toffoli a b t ha hb) st = st := by
  cases st with
  | mk amp had =>
    simp only [applyQGate]
    congr 1
    funext bs
    by_cases hbc : (bs.get a && bs.get b) = true
    · simp only [hbc, ↓reduceIte]
      rw [Bool.and_eq_true] at hbc
      rcases h0 with ha0 | hb0
      · have h1 : amp (bs.flip t) = 0 :=
          amp_zero_of_zero4 hs ha0 (by rw [LHC.Bits.get_flip, ite_neg' ha, hbc.1])
        have h2 : amp bs = 0 := amp_zero_of_zero4 hs ha0 hbc.1
        rw [h1, h2]
      · have h1 : amp (bs.flip t) = 0 :=
          amp_zero_of_zero4 hs hb0 (by rw [LHC.Bits.get_flip, ite_neg' hb, hbc.2])
        have h2 : amp bs = 0 := amp_zero_of_zero4 hs hb0 hbc.2
        rw [h1, h2]
    · simp [hbc]

theorem applyQGate_toffoli_oneOne4 {m : Nat} {s : Fin m → WireState4} {st : QState m}
    (hs : StateConsistent4 s st) (a b t : Fin m) (ha : a ≠ t) (hb : b ≠ t)
    (ha1 : s a = .one) (hb1 : s b = .one) :
    applyQGate (.toffoli a b t ha hb) st = applyQGate (.x t) st := by
  cases st with
  | mk amp had =>
    simp only [applyQGate]
    congr 1
    funext bs
    cases hba : bs.get a with
    | false =>
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have h1 : amp bs = 0 := amp_zero_of_one4 hs ha1 hba
      have h2 : amp (bs.flip t) = 0 :=
        amp_zero_of_one4 hs ha1 (by rw [LHC.Bits.get_flip, ite_neg' ha, hba])
      rw [h1, h2]
    | true =>
      cases hbb : bs.get b with
      | true => simp
      | false =>
        simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        have h1 : amp bs = 0 := amp_zero_of_one4 hs hb1 hbb
        have h2 : amp (bs.flip t) = 0 :=
          amp_zero_of_one4 hs hb1 (by rw [LHC.Bits.get_flip, ite_neg' hb, hbb])
        rw [h1, h2]

theorem applyQGate_toffoli_oneLeft4 {m : Nat} {s : Fin m → WireState4} {st : QState m}
    (hs : StateConsistent4 s st) (a b t : Fin m) (ha : a ≠ t) (hb : b ≠ t) (ha1 : s a = .one) :
    applyQGate (.toffoli a b t ha hb) st = applyQGate (.cnot b t hb) st := by
  cases st with
  | mk amp had =>
    simp only [applyQGate]
    congr 1
    funext bs
    cases hba : bs.get a with
    | true => simp
    | false =>
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      cases hbb : bs.get b with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        have h1 : amp bs = 0 := amp_zero_of_one4 hs ha1 hba
        have h2 : amp (bs.flip t) = 0 :=
          amp_zero_of_one4 hs ha1 (by rw [LHC.Bits.get_flip, ite_neg' ha, hba])
        rw [h1, h2]

theorem applyQGate_toffoli_oneRight4 {m : Nat} {s : Fin m → WireState4} {st : QState m}
    (hs : StateConsistent4 s st) (a b t : Fin m) (ha : a ≠ t) (hb : b ≠ t) (hb1 : s b = .one) :
    applyQGate (.toffoli a b t ha hb) st = applyQGate (.cnot a t ha) st := by
  cases st with
  | mk amp had =>
    simp only [applyQGate]
    congr 1
    funext bs
    cases hbb : bs.get b with
    | true => simp
    | false =>
      simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      cases hba : bs.get a with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        have h1 : amp bs = 0 := amp_zero_of_one4 hs hb1 hbb
        have h2 : amp (bs.flip t) = 0 :=
          amp_zero_of_one4 hs hb1 (by rw [LHC.Bits.get_flip, ite_neg' hb, hbb])
        rw [h1, h2]

theorem propPlus_evalQGates {m : Nat} (s : Fin m → WireState4) (gs : List (QGate m))
    (st : QState m) (hs : StateConsistent4 s st) :
    evalQGates (propPlusGates s gs) st = evalQGates gs st := by
  induction gs generalizing s st with
  | nil => rfl
  | cons g rest ih =>
    cases g with
    | x t =>
      unfold propPlusGates
      cases hst : s t
      · simp only [evalQGates, List.foldl_cons] at ih ⊢
        exact ih (flipState4 s t) (applyQGate (.x t) st) (stateConsistent4_flip_x hs t)
      · simp only [evalQGates, List.foldl_cons] at ih ⊢
        exact ih (flipState4 s t) (applyQGate (.x t) st) (stateConsistent4_flip_x hs t)
      · simp only [evalQGates, List.foldl_cons] at ih ⊢
        rw [applyQGate_x_plus hs t hst]
        exact ih s st hs
      · simp only [evalQGates, List.foldl_cons] at ih ⊢
        exact ih (flipState4 s t) (applyQGate (.x t) st) (stateConsistent4_flip_x hs t)
    | h t =>
      simp only [propPlusGates, evalQGates, List.foldl_cons] at ih ⊢
      exact ih (hadState4 s t) (applyQGate (.h t) st) (stateConsistent4_had hs t)
    | cnot c t h =>
      unfold propPlusGates
      cases hst : s t
      · cases hsc : s c <;> simp only [evalQGates, List.foldl_cons] at ih ⊢
        · rw [applyQGate_cnot_zero4 hs c t h hsc]; exact ih s st hs
        · rw [applyQGate_cnot_one4 hs c t h hsc]
          exact ih (flipState4 s t) (applyQGate (.x t) st) (stateConsistent4_flip_x hs t)
        · exact ih _ (applyQGate (.cnot c t h) st) (stateConsistent4_cnot_dirty hs c t h)
        · exact ih _ (applyQGate (.cnot c t h) st) (stateConsistent4_cnot_dirty hs c t h)
      · cases hsc : s c <;> simp only [evalQGates, List.foldl_cons] at ih ⊢
        · rw [applyQGate_cnot_zero4 hs c t h hsc]; exact ih s st hs
        · rw [applyQGate_cnot_one4 hs c t h hsc]
          exact ih (flipState4 s t) (applyQGate (.x t) st) (stateConsistent4_flip_x hs t)
        · exact ih _ (applyQGate (.cnot c t h) st) (stateConsistent4_cnot_dirty hs c t h)
        · exact ih _ (applyQGate (.cnot c t h) st) (stateConsistent4_cnot_dirty hs c t h)
      · simp only [evalQGates, List.foldl_cons] at ih ⊢
        rw [applyQGate_cnot_plus hs c t h hst]; exact ih s st hs
      · cases hsc : s c <;> simp only [evalQGates, List.foldl_cons] at ih ⊢
        · rw [applyQGate_cnot_zero4 hs c t h hsc]; exact ih s st hs
        · rw [applyQGate_cnot_one4 hs c t h hsc]
          exact ih (flipState4 s t) (applyQGate (.x t) st) (stateConsistent4_flip_x hs t)
        · exact ih _ (applyQGate (.cnot c t h) st) (stateConsistent4_cnot_dirty hs c t h)
        · exact ih _ (applyQGate (.cnot c t h) st) (stateConsistent4_cnot_dirty hs c t h)
    | toffoli a b t ha hb =>
      unfold propPlusGates
      have hNonPlus : s t ≠ .plus →
          evalQGates
            (match s a, s b with
             | .zero, _ => propPlusGates s rest
             | _, .zero => propPlusGates s rest
             | .one, .one => .x t :: propPlusGates (flipState4 s t) rest
             | .one, .plus => .cnot b t hb :: propPlusGates (dirtyState4 (dirtyState4 s b) t) rest
             | .one, .unknown => .cnot b t hb :: propPlusGates (dirtyState4 (dirtyState4 s b) t) rest
             | .plus, .one => .cnot a t ha :: propPlusGates (dirtyState4 (dirtyState4 s a) t) rest
             | .unknown, .one => .cnot a t ha :: propPlusGates (dirtyState4 (dirtyState4 s a) t) rest
             | .plus, .plus => .toffoli a b t ha hb :: propPlusGates (dirtyState4 (dirtyState4 (dirtyState4 s a) b) t) rest
             | .plus, .unknown => .toffoli a b t ha hb :: propPlusGates (dirtyState4 (dirtyState4 (dirtyState4 s a) b) t) rest
             | .unknown, .plus => .toffoli a b t ha hb :: propPlusGates (dirtyState4 (dirtyState4 (dirtyState4 s a) b) t) rest
             | .unknown, .unknown => .toffoli a b t ha hb :: propPlusGates (dirtyState4 (dirtyState4 (dirtyState4 s a) b) t) rest) st =
          evalQGates (.toffoli a b t ha hb :: rest) st := by
        intro _
        cases hsa : s a <;> cases hsb : s b <;> simp only [evalQGates, List.foldl_cons] at ih ⊢
        · rw [applyQGate_toffoli_zero4 hs a b t ha hb (Or.inl hsa)]; exact ih s st hs
        · rw [applyQGate_toffoli_zero4 hs a b t ha hb (Or.inl hsa)]; exact ih s st hs
        · rw [applyQGate_toffoli_zero4 hs a b t ha hb (Or.inl hsa)]; exact ih s st hs
        · rw [applyQGate_toffoli_zero4 hs a b t ha hb (Or.inl hsa)]; exact ih s st hs
        · rw [applyQGate_toffoli_zero4 hs a b t ha hb (Or.inr hsb)]; exact ih s st hs
        · rw [applyQGate_toffoli_oneOne4 hs a b t ha hb hsa hsb]
          exact ih (flipState4 s t) (applyQGate (.x t) st) (stateConsistent4_flip_x hs t)
        · rw [applyQGate_toffoli_oneLeft4 hs a b t ha hb hsa]
          exact ih _ (applyQGate (.cnot b t hb) st) (stateConsistent4_cnot_dirty hs b t hb)
        · rw [applyQGate_toffoli_oneLeft4 hs a b t ha hb hsa]
          exact ih _ (applyQGate (.cnot b t hb) st) (stateConsistent4_cnot_dirty hs b t hb)
        · rw [applyQGate_toffoli_zero4 hs a b t ha hb (Or.inr hsb)]; exact ih s st hs
        · rw [applyQGate_toffoli_oneRight4 hs a b t ha hb hsb]
          exact ih _ (applyQGate (.cnot a t ha) st) (stateConsistent4_cnot_dirty hs a t ha)
        · exact ih _ (applyQGate (.toffoli a b t ha hb) st) (stateConsistent4_toffoli_dirty hs a b t ha hb)
        · exact ih _ (applyQGate (.toffoli a b t ha hb) st) (stateConsistent4_toffoli_dirty hs a b t ha hb)
        · rw [applyQGate_toffoli_zero4 hs a b t ha hb (Or.inr hsb)]; exact ih s st hs
        · rw [applyQGate_toffoli_oneRight4 hs a b t ha hb hsb]
          exact ih _ (applyQGate (.cnot a t ha) st) (stateConsistent4_cnot_dirty hs a t ha)
        · exact ih _ (applyQGate (.toffoli a b t ha hb) st) (stateConsistent4_toffoli_dirty hs a b t ha hb)
        · exact ih _ (applyQGate (.toffoli a b t ha hb) st) (stateConsistent4_toffoli_dirty hs a b t ha hb)
      cases hst : s t
      · exact hNonPlus (by rw [hst]; decide)
      · exact hNonPlus (by rw [hst]; decide)
      · simp only [evalQGates, List.foldl_cons] at ih ⊢
        rw [applyQGate_toffoli_plus hs a b t ha hb hst]
        exact ih s st hs
      · exact hNonPlus (by rw [hst]; decide)

theorem propPlus_runQuantum {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    runQuantum (propPlus c) x = runQuantum c x := by
  unfold runQuantum propPlus
  exact propPlus_evalQGates (initMask4 n c.ancillas) c.gates
    (basisState (x.padZeros c.ancillas)) (stateConsistent4_init x c.ancillas)

theorem propPlus_hadamards {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    (runQuantum (propPlus c) x).hadamards = (runQuantum c x).hadamards := by
  rw [propPlus_runQuantum]

theorem propPlus_acceptWeight {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    acceptWeight (runQuantum (propPlus c) x) (propPlus c).output =
    acceptWeight (runQuantum c x) c.output := by
  rw [propPlus_runQuantum]; rfl

theorem propPlus_accepts_iff {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    (accepts (runQuantum (propPlus c) x) (propPlus c).output ↔
      accepts (runQuantum c x) c.output) ∧
    (rejects (runQuantum (propPlus c) x) (propPlus c).output ↔
      rejects (runQuantum c x) c.output) := by
  rw [propPlus_runQuantum]; exact ⟨Iff.rfl, Iff.rfl⟩

theorem propPlus_decides {f : QuantumFamily} {L : Language} (hD : DecidesQuantum f L) :
    DecidesQuantum (fun n => propPlus (f n)) L := by
  intro x
  have h1 := propPlus_accepts_iff (f x.length) (Bits.ofList x)
  have h2 := hD x
  exact ⟨fun hL => h1.1.mpr (h2.1 hL), fun hL => h1.2.mpr (h2.2 hL)⟩

/-! ## 4. Composed Normalizers: `reducePlusCascade` and `normalizeConePlus` -/

def reducePlusCascade {n : Nat} (c : QuantumCircuit n) : QuantumCircuit n :=
  reduceH (cancelCommutingAll (propPlus (cancelCommutingAll (propPlus c))))

def normalizeConePlus {n : Nat} (c : QuantumCircuit n) : QuantumCircuit n :=
  pruneBackwardCone (reducePlusCascade c)

theorem reducePlusCascade_gates_le {n : Nat} (c : QuantumCircuit n) :
    (reducePlusCascade c).gates.length ≤ c.gates.length := by
  unfold reducePlusCascade
  exact Nat.le_trans (reduceH_gates_le _)
    (Nat.le_trans (cancelCommutingAll_gates_le _)
      (Nat.le_trans (propPlus_gates_le _)
        (Nat.le_trans (cancelCommutingAll_gates_le _) (propPlus_gates_le _))))

theorem reducePlusCascade_accepts_iff {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    (accepts (runQuantum (reducePlusCascade c) x) (reducePlusCascade c).output ↔
      accepts (runQuantum c x) c.output) ∧
    (rejects (runQuantum (reducePlusCascade c) x) (reducePlusCascade c).output ↔
      rejects (runQuantum c x) c.output) := by
  unfold reducePlusCascade
  have h1 := reduceH_accepts_iff (cancelCommutingAll (propPlus (cancelCommutingAll (propPlus c)))) x
  have h2 := cancelCommutingAll_accepts_iff (propPlus (cancelCommutingAll (propPlus c))) x
  have h3 := propPlus_accepts_iff (cancelCommutingAll (propPlus c)) x
  have h4 := cancelCommutingAll_accepts_iff (propPlus c) x
  have h5 := propPlus_accepts_iff c x
  exact ⟨(((h1.1.trans h2.1).trans h3.1).trans h4.1).trans h5.1,
         (((h1.2.trans h2.2).trans h3.2).trans h4.2).trans h5.2⟩

theorem reducePlusCascade_decides {f : QuantumFamily} {L : Language} (hD : DecidesQuantum f L) :
    DecidesQuantum (fun n => reducePlusCascade (f n)) L := by
  intro x
  have h1 := reducePlusCascade_accepts_iff (f x.length) (Bits.ofList x)
  have h2 := hD x
  exact ⟨fun hL => h1.1.mpr (h2.1 hL), fun hL => h1.2.mpr (h2.2 hL)⟩

theorem normalizeConePlus_gates_le {n : Nat} (c : QuantumCircuit n) :
    (normalizeConePlus c).gates.length ≤ c.gates.length :=
  Nat.le_trans (pruneBackwardCone_gates_le (reducePlusCascade c)) (reducePlusCascade_gates_le c)

theorem normalizeConePlus_acceptWeight {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    acceptWeight (runQuantum (normalizeConePlus c) x) (normalizeConePlus c).output *
      2 ^ (runQuantum (reducePlusCascade c) x).hadamards =
    acceptWeight (runQuantum (reducePlusCascade c) x) (reducePlusCascade c).output *
      2 ^ (runQuantum (normalizeConePlus c) x).hadamards :=
  pruneBackwardCone_acceptWeight (reducePlusCascade c) x

theorem normalizeConePlus_accepts_iff {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    (accepts (runQuantum (normalizeConePlus c) x) (normalizeConePlus c).output ↔
      accepts (runQuantum c x) c.output) ∧
    (rejects (runQuantum (normalizeConePlus c) x) (normalizeConePlus c).output ↔
      rejects (runQuantum c x) c.output) := by
  have h1 := pruneBackwardCone_accepts_iff (reducePlusCascade c) x
  have h2 := reducePlusCascade_accepts_iff c x
  exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

theorem normalizeConePlus_decides {f : QuantumFamily} {L : Language} (hD : DecidesQuantum f L) :
    DecidesQuantum (fun n => normalizeConePlus (f n)) L :=
  pruneBackwardCone_decides (reducePlusCascade_decides hD)

end PropPlusCore
end PvsBQP
