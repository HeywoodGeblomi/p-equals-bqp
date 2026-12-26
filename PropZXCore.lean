import PropPlusCore

/-!
# Exact 5-State Z/X-Basis (`|0⟩` / `|1⟩` / `|+⟩` / `|-⟩` / `unknown`) Constant Propagation (`propZX`)

Strengthens `propPlus` (4-state `|0⟩`/`|1⟩`/`|+⟩`/`unknown`) to full 5-state Z/X-basis constant
propagation (`|0⟩` / `|1⟩` / `|+⟩` / `|-⟩` / `unknown`) on `QuantumCircuit n`:

- Ancilla wires (`i.val < c.ancillas`) start known `|0⟩`; input wires start `unknown`.
- `X t`:
  - `t = |+⟩` → drop gate (exact `+1` eigenstate of `X_t`);
  - `t = |-⟩` → drop gate (exact `-1` eigenstate of `X_t`, global sign flip `-1` on the state vector);
  - otherwise → emit `X t`, flip `|0⟩ ↔ |1⟩` (`unknown ↦ unknown`).
- `H t`:
  - emit `H t`, transition `|0⟩ ↔ |+⟩`, `|1⟩ ↔ |-⟩`, `unknown ↦ unknown`.
- `CNOT c t` (`c ≠ t`):
  - `c = |0⟩` → drop gate;
  - `c = |1⟩` → lower to `X t` (drop if `t ∈ {|+⟩, |-⟩}` with global sign `-1` for `|-⟩`;
    otherwise emit `X t` and flip `|0⟩ ↔ |1⟩`);
  - `t = |+⟩` → drop gate;
  - otherwise → emit `CNOT c t`, set `c := unknown`, preserve `t = |-⟩` (else `t := unknown`).
- `Toffoli a b t` (`a ≠ t, b ≠ t`):
  - `a = |0⟩` or `b = |0⟩` → drop gate;
  - `a = |1⟩, b = |1⟩` → lower to `X t` (as above);
  - `a = |1⟩, b ≠ |1⟩` → lower to `CNOT b t` (as above);
  - `b = |1⟩, a ≠ |1⟩` → lower to `CNOT a t` (as above);
  - `t = |+⟩` → drop gate;
  - otherwise → emit `Toffoli a b t`, set `a := unknown`, `b := unknown`,
    preserve `t = |-⟩` (else `t := unknown`).

Proves exact global-sign state preservation (`propZX_evalQGates_sign`), Hadamard-count,
acceptance-weight, acceptance/rejection, and decision preservation, gate-length monotonicity,
and defines the composed normalizers `reduceZXCascade` and `normalizeConeZX`.
-/

namespace PvsBQP
namespace PropZXCore

open PvsBQP.SparseHadamardAttack
open PvsBQP.InterferenceAttack
open PvsBQP.FinalInterferenceAttack
open PvsBQP.PropBasisCore
open PvsBQP.CommuteCancelCore
open PvsBQP.CascadeCore
open PvsBQP.PropPlusCore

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

private theorem bits_flip_flip {m : Nat} (bs : Bits m) (t : Fin m) :
    (bs.flip t).flip t = bs := by
  apply Bits.ext
  intro j
  by_cases h : j = t
  · subst h; rw [LHC.Bits.get_flip, LHC.Bits.get_flip]; simp
  · rw [LHC.Bits.get_flip, ite_neg' h, LHC.Bits.get_flip, ite_neg' h]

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

/-! ## 1. Global Sign Operations on `QState` -/

/-- Exact global `-1` phase flip on a state vector. -/
def negState {m : Nat} (st : QState m) : QState m where
  amp := fun bs => - st.amp bs
  hadamards := st.hadamards

/-- Conditional global sign flip (`signState true = negState`, `signState false = id`). -/
def signState {m : Nat} (neg : Bool) (st : QState m) : QState m :=
  if neg then negState st else st

theorem negState_negState {m : Nat} (st : QState m) :
    negState (negState st) = st := by
  cases st with
  | mk amp h =>
    simp only [negState, QState.mk.injEq, and_true]
    funext bs
    exact Int.neg_neg (amp bs)

theorem signState_negState {m : Nat} (neg : Bool) (st : QState m) :
    signState (!neg) (negState st) = signState neg st := by
  cases neg
  · simp [signState, negState_negState]
  · simp [signState]

theorem applyQGate_negState {m : Nat} (g : QGate m) (st : QState m) :
    applyQGate g (negState st) = negState (applyQGate g st) := by
  cases g with
  | x t => rfl
  | cnot c t h =>
    simp only [applyQGate, negState, QState.mk.injEq, and_true]
    funext bs
    cases bs.get c <;> rfl
  | toffoli a b t ha hb =>
    simp only [applyQGate, negState, QState.mk.injEq, and_true]
    funext bs
    cases (bs.get a && bs.get b) <;> rfl
  | h t =>
    simp only [applyQGate, negState, QState.mk.injEq, and_true]
    funext bs
    cases bs.get t <;> simp <;> omega

theorem evalQGates_negState {m : Nat} (gs : List (QGate m)) (st : QState m) :
    evalQGates gs (negState st) = negState (evalQGates gs st) := by
  induction gs generalizing st with
  | nil => rfl
  | cons g rest ih =>
    simp only [evalQGates, List.foldl_cons] at ih ⊢
    rw [applyQGate_negState, ih]

theorem signState_hadamards {m : Nat} (neg : Bool) (st : QState m) :
    (signState neg st).hadamards = st.hadamards := by
  cases neg <;> rfl

theorem signState_acceptWeight {m : Nat} (neg : Bool) (st : QState m) (out : Fin m) :
    acceptWeight (signState neg st) out = acceptWeight st out := by
  cases neg with
  | false => rfl
  | true =>
    unfold acceptWeight signState negState
    simp only [↓reduceIte, Int.natAbs_neg]

/-! ## 2. 5-State Wire Domain & Mask Operations -/

inductive WireState5 where
  | zero
  | one
  | plus
  | minus
  | unknown
  deriving DecidableEq, Repr

def WireState5.flip : WireState5 → WireState5
  | .zero => .one
  | .one => .zero
  | .plus => .plus
  | .minus => .minus
  | .unknown => .unknown

def WireState5.had : WireState5 → WireState5
  | .zero => .plus
  | .plus => .zero
  | .one => .minus
  | .minus => .one
  | .unknown => .unknown

def WireState5.keepMinus : WireState5 → WireState5
  | .minus => .minus
  | _ => .unknown

def initMask5 (n anc : Nat) : Fin (n + anc) → WireState5 :=
  fun i => if i.val < anc then .zero else .unknown

def updState5 {m : Nat} (s : Fin m → WireState5) (t : Fin m) (v : WireState5) :
    Fin m → WireState5 :=
  fun i => if i = t then v else s i

def flipState5 {m : Nat} (s : Fin m → WireState5) (t : Fin m) : Fin m → WireState5 :=
  updState5 s t (s t).flip

def hadState5 {m : Nat} (s : Fin m → WireState5) (t : Fin m) : Fin m → WireState5 :=
  updState5 s t (s t).had

def dirtyState5 {m : Nat} (s : Fin m → WireState5) (t : Fin m) : Fin m → WireState5 :=
  updState5 s t .unknown

def keepMinusState5 {m : Nat} (s : Fin m → WireState5) (t : Fin m) : Fin m → WireState5 :=
  updState5 s t (s t).keepMinus

/-! ## 3. Forward 5-State Z/X-Basis Constant Propagation Pass (`propZX`) -/

def propZXGates {m : Nat} (s : Fin m → WireState5) : List (QGate m) → List (QGate m)
  | [] => []
  | .x t :: gs =>
    match s t with
    | .plus | .minus => propZXGates s gs
    | _ => .x t :: propZXGates (flipState5 s t) gs
  | .h t :: gs =>
    .h t :: propZXGates (hadState5 s t) gs
  | .cnot c t h :: gs =>
    match s c with
    | .zero => propZXGates s gs
    | .one =>
      match s t with
      | .plus | .minus => propZXGates s gs
      | _ => .x t :: propZXGates (flipState5 s t) gs
    | _ =>
      match s t with
      | .plus => propZXGates s gs
      | _ => .cnot c t h :: propZXGates (keepMinusState5 (dirtyState5 s c) t) gs
  | .toffoli a b t ha hb :: gs =>
    match s a, s b with
    | .zero, _ | _, .zero => propZXGates s gs
    | .one, .one =>
      match s t with
      | .plus | .minus => propZXGates s gs
      | _ => .x t :: propZXGates (flipState5 s t) gs
    | .one, _ =>
      match s t with
      | .plus => propZXGates s gs
      | _ => .cnot b t hb :: propZXGates (keepMinusState5 (dirtyState5 s b) t) gs
    | _, .one =>
      match s t with
      | .plus => propZXGates s gs
      | _ => .cnot a t ha :: propZXGates (keepMinusState5 (dirtyState5 s a) t) gs
    | _, _ =>
      match s t with
      | .plus => propZXGates s gs
      | _ =>
        .toffoli a b t ha hb ::
          propZXGates (keepMinusState5 (dirtyState5 (dirtyState5 s a) b) t) gs

def propZX {n : Nat} (c : QuantumCircuit n) : QuantumCircuit n :=
  { ancillas := c.ancillas
    gates := propZXGates (initMask5 n c.ancillas) c.gates
    output := c.output }

theorem propZXGates_length_le {m : Nat} (s : Fin m → WireState5) (gs : List (QGate m)) :
    (propZXGates s gs).length ≤ gs.length := by
  induction gs generalizing s with
  | nil => simp [propZXGates]
  | cons g rest ih =>
    cases g with
    | x t =>
      unfold propZXGates
      cases hst : s t <;> simp only [List.length_cons] <;>
        first | exact Nat.le_succ_of_le (ih _) | exact Nat.succ_le_succ (ih _)
    | h t =>
      simp only [propZXGates, List.length_cons]
      exact Nat.succ_le_succ (ih _)
    | cnot c t h =>
      unfold propZXGates
      cases hsc : s c <;> simp only []
      · exact Nat.le_succ_of_le (ih _)
      · cases hst : s t <;> simp only [List.length_cons] <;>
          first | exact Nat.le_succ_of_le (ih _) | exact Nat.succ_le_succ (ih _)
      · cases hst : s t <;> simp only [List.length_cons] <;>
          first | exact Nat.le_succ_of_le (ih _) | exact Nat.succ_le_succ (ih _)
      · cases hst : s t <;> simp only [List.length_cons] <;>
          first | exact Nat.le_succ_of_le (ih _) | exact Nat.succ_le_succ (ih _)
      · cases hst : s t <;> simp only [List.length_cons] <;>
          first | exact Nat.le_succ_of_le (ih _) | exact Nat.succ_le_succ (ih _)
    | toffoli a b t ha hb =>
      unfold propZXGates
      cases hsa : s a <;> cases hsb : s b <;>
        first
        | exact Nat.le_succ_of_le (ih _)
        | (cases hst : s t <;> simp only [List.length_cons] <;>
            first | exact Nat.le_succ_of_le (ih _) | exact Nat.succ_le_succ (ih _))

theorem propZX_gates_le {n : Nat} (c : QuantumCircuit n) :
    (propZX c).gates.length ≤ c.gates.length :=
  propZXGates_length_le (initMask5 n c.ancillas) c.gates

/-! ## 4. Semantic Invariant (`StateConsistent5`) & Exact Global-Sign Soundness -/

/-- Exact 5-state Z/X-basis soundness predicate:
    - `zero`:  every nonzero amplitude has bit `i = false`
    - `one`:   every nonzero amplitude has bit `i = true`
    - `plus`:  exact `+1` eigenstate of `X_i` (`st.amp (bs.flip i) = st.amp bs`)
    - `minus`: exact `-1` eigenstate of `X_i` (`st.amp (bs.flip i) = - st.amp bs`)
    - `unknown`: unconstrained -/
def StateConsistent5 {m : Nat} (s : Fin m → WireState5) (st : QState m) : Prop :=
  ∀ i : Fin m,
    (s i = .zero  → ∀ bs : Bits m, st.amp bs ≠ 0 → bs.get i = false) ∧
    (s i = .one   → ∀ bs : Bits m, st.amp bs ≠ 0 → bs.get i = true) ∧
    (s i = .plus  → ∀ bs : Bits m, st.amp (bs.flip i) = st.amp bs) ∧
    (s i = .minus → ∀ bs : Bits m, st.amp (bs.flip i) = - st.amp bs)

theorem stateConsistent5_init {n : Nat} (x : Bits n) (anc : Nat) :
    StateConsistent5 (initMask5 n anc) (basisState (x.padZeros anc)) := by
  intro i
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hi bs hne
    unfold initMask5 at hi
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
  · intro hi; unfold initMask5 at hi; by_cases h : i.val < anc <;> simp [h] at hi
  · intro hi; unfold initMask5 at hi; by_cases h : i.val < anc <;> simp [h] at hi
  · intro hi; unfold initMask5 at hi; by_cases h : i.val < anc <;> simp [h] at hi

private theorem amp_zero_of_zero5 {m : Nat} {s : Fin m → WireState5} {st : QState m}
    (hs : StateConsistent5 s st) {c : Fin m} (hc : s c = .zero) {bs : Bits m} (hb : bs.get c = true) :
    st.amp bs = 0 := by
  apply Classical.byContradiction
  intro hne
  have := (hs c).1 hc bs hne
  rw [hb] at this
  cases this

private theorem amp_zero_of_one5 {m : Nat} {s : Fin m → WireState5} {st : QState m}
    (hs : StateConsistent5 s st) {c : Fin m} (hc : s c = .one) {bs : Bits m} (hb : bs.get c = false) :
    st.amp bs = 0 := by
  apply Classical.byContradiction
  intro hne
  have := (hs c).2.1 hc bs hne
  rw [hb] at this
  cases this

theorem stateConsistent5_flip_x {m : Nat} {s : Fin m → WireState5} {st : QState m}
    (hs : StateConsistent5 s st) (t : Fin m) :
    StateConsistent5 (flipState5 s t) (applyQGate (.x t) st) := by
  intro i
  unfold flipState5 updState5
  by_cases hit : i = t
  · subst hit
    simp only [↓reduceIte, applyQGate]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hfl bs hne
      have h1 : s i = .one := by cases hsi : s i <;> simp [WireState5.flip, hsi] at hfl; rfl
      have hget := (hs i).2.1 h1 (bs.flip i) hne
      rw [LHC.Bits.get_flip] at hget
      simp only [↓reduceIte] at hget
      cases hb : bs.get i <;> simp [hb] at hget ⊢
    · intro hfl bs hne
      have h0 : s i = .zero := by cases hsi : s i <;> simp [WireState5.flip, hsi] at hfl; rfl
      have hget := (hs i).1 h0 (bs.flip i) hne
      rw [LHC.Bits.get_flip] at hget
      simp only [↓reduceIte] at hget
      cases hb : bs.get i <;> simp [hb] at hget ⊢
    · intro hfl bs
      have hp : s i = .plus := by cases hsi : s i <;> simp [WireState5.flip, hsi] at hfl; rfl
      exact (hs i).2.2.1 hp (bs.flip i)
    · intro hfl bs
      have hm : s i = .minus := by cases hsi : s i <;> simp [WireState5.flip, hsi] at hfl; rfl
      exact (hs i).2.2.2 hm (bs.flip i)
  · simp only [hit, ↓reduceIte, applyQGate]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h0 bs hne
      have hget := (hs i).1 h0 (bs.flip t) hne
      rwa [LHC.Bits.get_flip, ite_neg' hit] at hget
    · intro h1 bs hne
      have hget := (hs i).2.1 h1 (bs.flip t) hne
      rwa [LHC.Bits.get_flip, ite_neg' hit] at hget
    · intro hp bs
      rw [bits_flip_comm bs i t]
      exact (hs i).2.2.1 hp (bs.flip t)
    · intro hm bs
      rw [bits_flip_comm bs i t]
      exact (hs i).2.2.2 hm (bs.flip t)

theorem stateConsistent5_had {m : Nat} {s : Fin m → WireState5} {st : QState m}
    (hs : StateConsistent5 s st) (t : Fin m) :
    StateConsistent5 (hadState5 s t) (applyQGate (.h t) st) := by
  intro i
  unfold hadState5 updState5
  by_cases hit : i = t
  · subst hit
    simp only [↓reduceIte, applyQGate]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hhd bs hne
      have hp : s i = .plus := by cases hsi : s i <;> simp [WireState5.had, hsi] at hhd; rfl
      cases hbi : bs.get i with
      | false => rfl
      | true =>
        simp only [hbi, ↓reduceIte] at hne
        have heq : st.amp (bs.set i true) = st.amp (bs.set i false) := by
          have := (hs i).2.2.1 hp (bs.set i false)
          rwa [bits_flip_set_self] at this
        rw [heq, Int.sub_self] at hne
        exact absurd rfl hne
    · intro hhd bs hne
      have hm : s i = .minus := by cases hsi : s i <;> simp [WireState5.had, hsi] at hhd; rfl
      cases hbi : bs.get i with
      | true => rfl
      | false =>
        simp only [hbi, Bool.false_eq_true, ↓reduceIte] at hne
        have heq : st.amp (bs.set i true) = - st.amp (bs.set i false) := by
          have := (hs i).2.2.2 hm (bs.set i false)
          rwa [bits_flip_set_self] at this
        rw [heq] at hne
        omega
    · intro hhd bs
      have h0 : s i = .zero := by cases hsi : s i <;> simp [WireState5.had, hsi] at hhd; rfl
      have hz1 : st.amp (bs.set i true) = 0 :=
        amp_zero_of_zero5 hs h0 (by rw [bits_get_set_self])
      have hz2 : st.amp ((bs.flip i).set i true) = 0 :=
        amp_zero_of_zero5 hs h0 (by rw [bits_get_set_self])
      rw [bits_set_flip_self bs i false, hz1, hz2]
      cases (bs.flip i).get i <;> cases bs.get i <;> simp
    · intro hhd bs
      have h1 : s i = .one := by cases hsi : s i <;> simp [WireState5.had, hsi] at hhd; rfl
      have hz1 : st.amp (bs.set i false) = 0 :=
        amp_zero_of_one5 hs h1 (by rw [bits_get_set_self])
      have hz2 : st.amp ((bs.flip i).set i false) = 0 :=
        amp_zero_of_one5 hs h1 (by rw [bits_get_set_self])
      rw [bits_set_flip_self bs i true, hz1, hz2]
      have hgf : (bs.flip i).get i = !bs.get i := by
        rw [LHC.Bits.get_flip]; simp
      rw [hgf]
      cases bs.get i <;> simp
  · simp only [hit, ↓reduceIte, applyQGate]
    refine ⟨?_, ?_, ?_, ?_⟩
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
          (hs i).2.2.1 hp (bs.set t false),
          (hs i).2.2.1 hp (bs.set t true)]
    · intro hm bs
      rw [Bits.get_flip_ne bs hit,
          Bits.flip_set_ne bs hit false,
          Bits.flip_set_ne bs hit true,
          (hs i).2.2.2 hm (bs.set t false),
          (hs i).2.2.2 hm (bs.set t true)]
      cases bs.get t <;> simp <;> omega

theorem stateConsistent5_cnot_keepMinus {m : Nat} {s : Fin m → WireState5} {st : QState m}
    (hs : StateConsistent5 s st) (c t : Fin m) (h : c ≠ t) :
    StateConsistent5 (keepMinusState5 (dirtyState5 s c) t) (applyQGate (.cnot c t h) st) := by
  intro i
  unfold keepMinusState5 dirtyState5 updState5
  by_cases hit : i = t
  · subst hit
    have htc : i ≠ c := fun e => h e.symm
    simp only [↓reduceIte, htc, applyQGate]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hk; cases hsi : s i <;> simp [WireState5.keepMinus, hsi] at hk
    · intro hk; cases hsi : s i <;> simp [WireState5.keepMinus, hsi] at hk
    · intro hk; cases hsi : s i <;> simp [WireState5.keepMinus, hsi] at hk
    · intro hk bs
      have hm : s i = .minus := by cases hsi : s i <;> simp [WireState5.keepMinus, hsi] at hk; rfl
      rw [Bits.get_flip_ne bs htc]
      cases bs.get c with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact (hs i).2.2.2 hm bs
      | true =>
        simp only [↓reduceIte, bits_flip_flip]
        have := (hs i).2.2.2 hm bs
        omega
  · by_cases hic : i = c
    · subst hic
      simp [hit]
    · simp only [hit, hic, ↓reduceIte, applyQGate]
      refine ⟨?_, ?_, ?_, ?_⟩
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
          exact (hs i).2.2.1 hp (bs.flip t)
        · exact (hs i).2.2.1 hp bs
      · intro hm bs
        rw [Bits.get_flip_ne bs hic]
        split
        · rw [bits_flip_comm bs i t]
          exact (hs i).2.2.2 hm (bs.flip t)
        · exact (hs i).2.2.2 hm bs

theorem stateConsistent5_toffoli_keepMinus {m : Nat} {s : Fin m → WireState5} {st : QState m}
    (hs : StateConsistent5 s st) (a b t : Fin m) (ha : a ≠ t) (hb : b ≠ t) :
    StateConsistent5 (keepMinusState5 (dirtyState5 (dirtyState5 s a) b) t)
      (applyQGate (.toffoli a b t ha hb) st) := by
  intro i
  unfold keepMinusState5 dirtyState5 updState5
  by_cases hit : i = t
  · subst hit
    have hta : i ≠ a := fun e => ha e.symm
    have htb : i ≠ b := fun e => hb e.symm
    simp only [↓reduceIte, hta, htb, applyQGate]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hk; cases hsi : s i <;> simp [WireState5.keepMinus, hsi] at hk
    · intro hk; cases hsi : s i <;> simp [WireState5.keepMinus, hsi] at hk
    · intro hk; cases hsi : s i <;> simp [WireState5.keepMinus, hsi] at hk
    · intro hk bs
      have hm : s i = .minus := by cases hsi : s i <;> simp [WireState5.keepMinus, hsi] at hk; rfl
      rw [Bits.get_flip_ne bs hta, Bits.get_flip_ne bs htb]
      cases (bs.get a && bs.get b) with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact (hs i).2.2.2 hm bs
      | true =>
        simp only [↓reduceIte, bits_flip_flip]
        have := (hs i).2.2.2 hm bs
        omega
  · by_cases hib : i = b
    · subst hib; simp [hit]
    · by_cases hia : i = a
      · subst hia; simp [hit, hib]
      · simp only [hit, hib, hia, ↓reduceIte, applyQGate]
        refine ⟨?_, ?_, ?_, ?_⟩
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
            exact (hs i).2.2.1 hp (bs.flip t)
          · exact (hs i).2.2.1 hp bs
        · intro hm bs
          rw [Bits.get_flip_ne bs hia, Bits.get_flip_ne bs hib]
          split
          · rw [bits_flip_comm bs i t]
            exact (hs i).2.2.2 hm (bs.flip t)
          · exact (hs i).2.2.2 hm bs

/-! ### Exact Gate-Simplification Lemmas -/

private theorem applyQGate_x_plus5 {m : Nat} {s : Fin m → WireState5} {st : QState m}
    (hs : StateConsistent5 s st) (t : Fin m) (ht : s t = .plus) :
    applyQGate (.x t) st = st := by
  cases st with
  | mk amp h =>
    simp only [applyQGate, QState.mk.injEq, and_true]
    funext bs
    exact (hs t).2.2.1 ht bs

private theorem applyQGate_x_minus5 {m : Nat} {s : Fin m → WireState5} {st : QState m}
    (hs : StateConsistent5 s st) (t : Fin m) (ht : s t = .minus) :
    applyQGate (.x t) st = negState st := by
  cases st with
  | mk amp h =>
    simp only [applyQGate, negState, QState.mk.injEq, and_true]
    funext bs
    exact (hs t).2.2.2 ht bs

private theorem applyQGate_cnot_plus5 {m : Nat} {s : Fin m → WireState5} {st : QState m}
    (hs : StateConsistent5 s st) (c t : Fin m) (h : c ≠ t) (ht : s t = .plus) :
    applyQGate (.cnot c t h) st = st := by
  cases st with
  | mk amp h' =>
    simp only [applyQGate, QState.mk.injEq, and_true]
    funext bs
    cases bs.get c with
    | false => rfl
    | true => exact (hs t).2.2.1 ht bs

private theorem applyQGate_cnot_zero5 {m : Nat} {s : Fin m → WireState5} {st : QState m}
    (hs : StateConsistent5 s st) (c t : Fin m) (h : c ≠ t) (hc : s c = .zero) :
    applyQGate (.cnot c t h) st = st := by
  cases st with
  | mk amp h' =>
    simp only [applyQGate, QState.mk.injEq, and_true]
    funext bs
    cases hbc : bs.get c with
    | false => simp
    | true =>
      simp only [↓reduceIte]
      have h1 : amp bs = 0 := amp_zero_of_zero5 hs hc hbc
      have h2 : amp (bs.flip t) = 0 :=
        amp_zero_of_zero5 hs hc (by rw [LHC.Bits.get_flip, ite_neg' h, hbc])
      rw [h1, h2]

private theorem applyQGate_cnot_one5 {m : Nat} {s : Fin m → WireState5} {st : QState m}
    (hs : StateConsistent5 s st) (c t : Fin m) (h : c ≠ t) (hc : s c = .one) :
    applyQGate (.cnot c t h) st = applyQGate (.x t) st := by
  cases st with
  | mk amp h' =>
    simp only [applyQGate, QState.mk.injEq, and_true]
    funext bs
    cases hbc : bs.get c with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h1 : amp bs = 0 := amp_zero_of_one5 hs hc hbc
      have h2 : amp (bs.flip t) = 0 :=
        amp_zero_of_one5 hs hc (by rw [LHC.Bits.get_flip, ite_neg' h, hbc])
      rw [h1, h2]

private theorem applyQGate_toffoli_plus5 {m : Nat} {s : Fin m → WireState5} {st : QState m}
    (hs : StateConsistent5 s st) (a b t : Fin m) (ha : a ≠ t) (hb : b ≠ t) (ht : s t = .plus) :
    applyQGate (.toffoli a b t ha hb) st = st := by
  cases st with
  | mk amp h' =>
    simp only [applyQGate, QState.mk.injEq, and_true]
    funext bs
    cases (bs.get a && bs.get b) with
    | false => rfl
    | true => exact (hs t).2.2.1 ht bs

private theorem applyQGate_toffoli_zero_left5 {m : Nat} {s : Fin m → WireState5} {st : QState m}
    (hs : StateConsistent5 s st) (a b t : Fin m) (ha : a ≠ t) (hb : b ≠ t) (ha0 : s a = .zero) :
    applyQGate (.toffoli a b t ha hb) st = st := by
  cases st with
  | mk amp h' =>
    simp only [applyQGate, QState.mk.injEq, and_true]
    funext bs
    cases hba : bs.get a with
    | false => simp
    | true =>
      cases hbb : bs.get b with
      | false => simp
      | true =>
        simp only [Bool.and_self, ↓reduceIte]
        have h1 : amp bs = 0 := amp_zero_of_zero5 hs ha0 hba
        have h2 : amp (bs.flip t) = 0 :=
          amp_zero_of_zero5 hs ha0 (by rw [LHC.Bits.get_flip, ite_neg' ha, hba])
        rw [h1, h2]

private theorem applyQGate_toffoli_zero_right5 {m : Nat} {s : Fin m → WireState5} {st : QState m}
    (hs : StateConsistent5 s st) (a b t : Fin m) (ha : a ≠ t) (hb : b ≠ t) (hb0 : s b = .zero) :
    applyQGate (.toffoli a b t ha hb) st = st := by
  cases st with
  | mk amp h' =>
    simp only [applyQGate, QState.mk.injEq, and_true]
    funext bs
    cases hbb : bs.get b with
    | false => simp
    | true =>
      cases hba : bs.get a with
      | false => simp
      | true =>
        simp only [Bool.and_self, ↓reduceIte]
        have h1 : amp bs = 0 := amp_zero_of_zero5 hs hb0 hbb
        have h2 : amp (bs.flip t) = 0 :=
          amp_zero_of_zero5 hs hb0 (by rw [LHC.Bits.get_flip, ite_neg' hb, hbb])
        rw [h1, h2]

private theorem applyQGate_toffoli_one_one5 {m : Nat} {s : Fin m → WireState5} {st : QState m}
    (hs : StateConsistent5 s st) (a b t : Fin m) (ha : a ≠ t) (hb : b ≠ t)
    (ha1 : s a = .one) (hb1 : s b = .one) :
    applyQGate (.toffoli a b t ha hb) st = applyQGate (.x t) st := by
  cases st with
  | mk amp h' =>
    simp only [applyQGate, QState.mk.injEq, and_true]
    funext bs
    cases hba : bs.get a with
    | false =>
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have h1 : amp bs = 0 := amp_zero_of_one5 hs ha1 hba
      have h2 : amp (bs.flip t) = 0 :=
        amp_zero_of_one5 hs ha1 (by rw [LHC.Bits.get_flip, ite_neg' ha, hba])
      rw [h1, h2]
    | true =>
      cases hbb : bs.get b with
      | true => simp
      | false =>
        simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        have h1 : amp bs = 0 := amp_zero_of_one5 hs hb1 hbb
        have h2 : amp (bs.flip t) = 0 :=
          amp_zero_of_one5 hs hb1 (by rw [LHC.Bits.get_flip, ite_neg' hb, hbb])
        rw [h1, h2]

private theorem applyQGate_toffoli_one_left5 {m : Nat} {s : Fin m → WireState5} {st : QState m}
    (hs : StateConsistent5 s st) (a b t : Fin m) (ha : a ≠ t) (hb : b ≠ t) (ha1 : s a = .one) :
    applyQGate (.toffoli a b t ha hb) st = applyQGate (.cnot b t hb) st := by
  cases st with
  | mk amp h' =>
    simp only [applyQGate, QState.mk.injEq, and_true]
    funext bs
    cases hba : bs.get a with
    | true => simp
    | false =>
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      cases hbb : bs.get b with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        have h1 : amp bs = 0 := amp_zero_of_one5 hs ha1 hba
        have h2 : amp (bs.flip t) = 0 :=
          amp_zero_of_one5 hs ha1 (by rw [LHC.Bits.get_flip, ite_neg' ha, hba])
        rw [h1, h2]

private theorem applyQGate_toffoli_one_right5 {m : Nat} {s : Fin m → WireState5} {st : QState m}
    (hs : StateConsistent5 s st) (a b t : Fin m) (ha : a ≠ t) (hb : b ≠ t) (hb1 : s b = .one) :
    applyQGate (.toffoli a b t ha hb) st = applyQGate (.cnot a t ha) st := by
  cases st with
  | mk amp h' =>
    simp only [applyQGate, QState.mk.injEq, and_true]
    funext bs
    cases hbb : bs.get b with
    | true => simp
    | false =>
      simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      cases hba : bs.get a with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        have h1 : amp bs = 0 := amp_zero_of_one5 hs hb1 hbb
        have h2 : amp (bs.flip t) = 0 :=
          amp_zero_of_one5 hs hb1 (by rw [LHC.Bits.get_flip, ite_neg' hb, hbb])
        rw [h1, h2]

private theorem propZX_step_x {m : Nat} {s : Fin m → WireState5} {st : QState m}
    (hs : StateConsistent5 s st) (t : Fin m) (rest : List (QGate m))
    (ih : ∀ s' st', StateConsistent5 s' st' →
      ∃ neg : Bool, evalQGates (propZXGates s' rest) st' = signState neg (evalQGates rest st')) :
    ∃ neg : Bool,
      evalQGates
        (match s t with
         | .plus | .minus => propZXGates s rest
         | _ => .x t :: propZXGates (flipState5 s t) rest) st =
      signState neg (evalQGates rest (applyQGate (.x t) st)) := by
  cases hst : s t
  · simp only [evalQGates, List.foldl_cons] at ih ⊢
    exact ih (flipState5 s t) (applyQGate (.x t) st) (stateConsistent5_flip_x hs t)
  · simp only [evalQGates, List.foldl_cons] at ih ⊢
    exact ih (flipState5 s t) (applyQGate (.x t) st) (stateConsistent5_flip_x hs t)
  · rw [applyQGate_x_plus5 hs t hst]
    exact ih s st hs
  · rw [applyQGate_x_minus5 hs t hst, evalQGates_negState]
    obtain ⟨neg, hneg⟩ := ih s st hs
    exact ⟨!neg, by rw [signState_negState, hneg]⟩
  · simp only [evalQGates, List.foldl_cons] at ih ⊢
    exact ih (flipState5 s t) (applyQGate (.x t) st) (stateConsistent5_flip_x hs t)

private theorem propZX_step_cnot_nonCtrl {m : Nat} {s : Fin m → WireState5} {st : QState m}
    (hs : StateConsistent5 s st) (c t : Fin m) (h : c ≠ t) (rest : List (QGate m))
    (ih : ∀ s' st', StateConsistent5 s' st' →
      ∃ neg : Bool, evalQGates (propZXGates s' rest) st' = signState neg (evalQGates rest st')) :
    ∃ neg : Bool,
      evalQGates
        (match s t with
         | .plus => propZXGates s rest
         | _ => .cnot c t h :: propZXGates (keepMinusState5 (dirtyState5 s c) t) rest) st =
      signState neg (evalQGates rest (applyQGate (.cnot c t h) st)) := by
  cases hst : s t
  · simp only [evalQGates, List.foldl_cons] at ih ⊢
    exact ih _ (applyQGate (.cnot c t h) st) (stateConsistent5_cnot_keepMinus hs c t h)
  · simp only [evalQGates, List.foldl_cons] at ih ⊢
    exact ih _ (applyQGate (.cnot c t h) st) (stateConsistent5_cnot_keepMinus hs c t h)
  · rw [applyQGate_cnot_plus5 hs c t h hst]
    exact ih s st hs
  · simp only [evalQGates, List.foldl_cons] at ih ⊢
    exact ih _ (applyQGate (.cnot c t h) st) (stateConsistent5_cnot_keepMinus hs c t h)
  · simp only [evalQGates, List.foldl_cons] at ih ⊢
    exact ih _ (applyQGate (.cnot c t h) st) (stateConsistent5_cnot_keepMinus hs c t h)

private theorem propZX_step_toffoli_nonCtrl {m : Nat} {s : Fin m → WireState5} {st : QState m}
    (hs : StateConsistent5 s st) (a b t : Fin m) (ha : a ≠ t) (hb : b ≠ t) (rest : List (QGate m))
    (ih : ∀ s' st', StateConsistent5 s' st' →
      ∃ neg : Bool, evalQGates (propZXGates s' rest) st' = signState neg (evalQGates rest st')) :
    ∃ neg : Bool,
      evalQGates
        (match s t with
         | .plus => propZXGates s rest
         | _ =>
           .toffoli a b t ha hb ::
             propZXGates (keepMinusState5 (dirtyState5 (dirtyState5 s a) b) t) rest) st =
      signState neg (evalQGates rest (applyQGate (.toffoli a b t ha hb) st)) := by
  cases hst : s t
  · simp only [evalQGates, List.foldl_cons] at ih ⊢
    exact ih _ (applyQGate (.toffoli a b t ha hb) st) (stateConsistent5_toffoli_keepMinus hs a b t ha hb)
  · simp only [evalQGates, List.foldl_cons] at ih ⊢
    exact ih _ (applyQGate (.toffoli a b t ha hb) st) (stateConsistent5_toffoli_keepMinus hs a b t ha hb)
  · rw [applyQGate_toffoli_plus5 hs a b t ha hb hst]
    exact ih s st hs
  · simp only [evalQGates, List.foldl_cons] at ih ⊢
    exact ih _ (applyQGate (.toffoli a b t ha hb) st) (stateConsistent5_toffoli_keepMinus hs a b t ha hb)
  · simp only [evalQGates, List.foldl_cons] at ih ⊢
    exact ih _ (applyQGate (.toffoli a b t ha hb) st) (stateConsistent5_toffoli_keepMinus hs a b t ha hb)

theorem propZX_evalQGates_sign {m : Nat} (s : Fin m → WireState5) (gs : List (QGate m))
    (st : QState m) (hs : StateConsistent5 s st) :
    ∃ neg : Bool, evalQGates (propZXGates s gs) st = signState neg (evalQGates gs st) := by
  induction gs generalizing s st with
  | nil => exact ⟨false, rfl⟩
  | cons g rest ih =>
    cases g with
    | x t =>
      simp only [propZXGates, evalQGates, List.foldl_cons] at ih ⊢
      exact propZX_step_x hs t rest ih
    | h t =>
      simp only [propZXGates, evalQGates, List.foldl_cons] at ih ⊢
      exact ih (hadState5 s t) (applyQGate (.h t) st) (stateConsistent5_had hs t)
    | cnot c t h =>
      simp only [propZXGates, evalQGates, List.foldl_cons] at ih ⊢
      cases hsc : s c
      · rw [applyQGate_cnot_zero5 hs c t h hsc]; exact ih s st hs
      · rw [applyQGate_cnot_one5 hs c t h hsc]; exact propZX_step_x hs t rest ih
      · exact propZX_step_cnot_nonCtrl hs c t h rest ih
      · exact propZX_step_cnot_nonCtrl hs c t h rest ih
      · exact propZX_step_cnot_nonCtrl hs c t h rest ih
    | toffoli a b t ha hb =>
      simp only [propZXGates, evalQGates, List.foldl_cons] at ih ⊢
      cases hsa : s a
      · rw [applyQGate_toffoli_zero_left5 hs a b t ha hb hsa]; exact ih s st hs
      · cases hsb : s b
        · rw [applyQGate_toffoli_zero_right5 hs a b t ha hb hsb]; exact ih s st hs
        · rw [applyQGate_toffoli_one_one5 hs a b t ha hb hsa hsb]
          exact propZX_step_x hs t rest ih
        · rw [applyQGate_toffoli_one_left5 hs a b t ha hb hsa]
          exact propZX_step_cnot_nonCtrl hs b t hb rest ih
        · rw [applyQGate_toffoli_one_left5 hs a b t ha hb hsa]
          exact propZX_step_cnot_nonCtrl hs b t hb rest ih
        · rw [applyQGate_toffoli_one_left5 hs a b t ha hb hsa]
          exact propZX_step_cnot_nonCtrl hs b t hb rest ih
      · cases hsb : s b
        · rw [applyQGate_toffoli_zero_right5 hs a b t ha hb hsb]; exact ih s st hs
        · rw [applyQGate_toffoli_one_right5 hs a b t ha hb hsb]
          exact propZX_step_cnot_nonCtrl hs a t ha rest ih
        · exact propZX_step_toffoli_nonCtrl hs a b t ha hb rest ih
        · exact propZX_step_toffoli_nonCtrl hs a b t ha hb rest ih
        · exact propZX_step_toffoli_nonCtrl hs a b t ha hb rest ih
      · cases hsb : s b
        · rw [applyQGate_toffoli_zero_right5 hs a b t ha hb hsb]; exact ih s st hs
        · rw [applyQGate_toffoli_one_right5 hs a b t ha hb hsb]
          exact propZX_step_cnot_nonCtrl hs a t ha rest ih
        · exact propZX_step_toffoli_nonCtrl hs a b t ha hb rest ih
        · exact propZX_step_toffoli_nonCtrl hs a b t ha hb rest ih
        · exact propZX_step_toffoli_nonCtrl hs a b t ha hb rest ih
      · cases hsb : s b
        · rw [applyQGate_toffoli_zero_right5 hs a b t ha hb hsb]; exact ih s st hs
        · rw [applyQGate_toffoli_one_right5 hs a b t ha hb hsb]
          exact propZX_step_cnot_nonCtrl hs a t ha rest ih
        · exact propZX_step_toffoli_nonCtrl hs a b t ha hb rest ih
        · exact propZX_step_toffoli_nonCtrl hs a b t ha hb rest ih
        · exact propZX_step_toffoli_nonCtrl hs a b t ha hb rest ih

theorem propZX_runQuantum_sign {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    ∃ neg : Bool, runQuantum (propZX c) x = signState neg (runQuantum c x) := by
  unfold runQuantum propZX
  exact propZX_evalQGates_sign (initMask5 n c.ancillas) c.gates
    (basisState (x.padZeros c.ancillas)) (stateConsistent5_init x c.ancillas)

theorem propZX_hadamards {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    (runQuantum (propZX c) x).hadamards = (runQuantum c x).hadamards := by
  obtain ⟨neg, hneg⟩ := propZX_runQuantum_sign c x
  rw [hneg, signState_hadamards]

theorem propZX_acceptWeight {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    acceptWeight (runQuantum (propZX c) x) (propZX c).output =
    acceptWeight (runQuantum c x) c.output := by
  obtain ⟨neg, hneg⟩ := propZX_runQuantum_sign c x
  exact (congrArg (fun st => acceptWeight st c.output) hneg).trans
    (signState_acceptWeight neg (runQuantum c x) c.output)

theorem propZX_accepts_iff {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    (accepts (runQuantum (propZX c) x) (propZX c).output ↔
      accepts (runQuantum c x) c.output) ∧
    (rejects (runQuantum (propZX c) x) (propZX c).output ↔
      rejects (runQuantum c x) c.output) := by
  unfold accepts rejects
  rw [propZX_acceptWeight, propZX_hadamards]
  exact ⟨Iff.rfl, Iff.rfl⟩

theorem propZX_decides {f : QuantumFamily} {L : Language} (hD : DecidesQuantum f L) :
    DecidesQuantum (fun n => propZX (f n)) L := by
  intro x
  have h1 := propZX_accepts_iff (f x.length) (Bits.ofList x)
  have h2 := hD x
  exact ⟨fun hL => h1.1.mpr (h2.1 hL), fun hL => h1.2.mpr (h2.2 hL)⟩

/-! ## 5. Composed Normalizers: `reduceZXCascade` and `normalizeConeZX` -/

def reduceZXCascade {n : Nat} (c : QuantumCircuit n) : QuantumCircuit n :=
  reduceH (cancelCommutingAll (propZX (cancelCommutingAll (propZX c))))

def normalizeConeZX {n : Nat} (c : QuantumCircuit n) : QuantumCircuit n :=
  pruneBackwardCone (reduceZXCascade c)

theorem reduceZXCascade_gates_le {n : Nat} (c : QuantumCircuit n) :
    (reduceZXCascade c).gates.length ≤ c.gates.length := by
  unfold reduceZXCascade
  exact Nat.le_trans (reduceH_gates_le _)
    (Nat.le_trans (cancelCommutingAll_gates_le _)
      (Nat.le_trans (propZX_gates_le _)
        (Nat.le_trans (cancelCommutingAll_gates_le _) (propZX_gates_le _))))

theorem reduceZXCascade_accepts_iff {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    (accepts (runQuantum (reduceZXCascade c) x) (reduceZXCascade c).output ↔
      accepts (runQuantum c x) c.output) ∧
    (rejects (runQuantum (reduceZXCascade c) x) (reduceZXCascade c).output ↔
      rejects (runQuantum c x) c.output) := by
  unfold reduceZXCascade
  have h1 := reduceH_accepts_iff (cancelCommutingAll (propZX (cancelCommutingAll (propZX c)))) x
  have h2 := cancelCommutingAll_accepts_iff (propZX (cancelCommutingAll (propZX c))) x
  have h3 := propZX_accepts_iff (cancelCommutingAll (propZX c)) x
  have h4 := cancelCommutingAll_accepts_iff (propZX c) x
  have h5 := propZX_accepts_iff c x
  exact ⟨(((h1.1.trans h2.1).trans h3.1).trans h4.1).trans h5.1,
         (((h1.2.trans h2.2).trans h3.2).trans h4.2).trans h5.2⟩

theorem reduceZXCascade_decides {f : QuantumFamily} {L : Language} (hD : DecidesQuantum f L) :
    DecidesQuantum (fun n => reduceZXCascade (f n)) L := by
  intro x
  have h1 := reduceZXCascade_accepts_iff (f x.length) (Bits.ofList x)
  have h2 := hD x
  exact ⟨fun hL => h1.1.mpr (h2.1 hL), fun hL => h1.2.mpr (h2.2 hL)⟩

theorem normalizeConeZX_gates_le {n : Nat} (c : QuantumCircuit n) :
    (normalizeConeZX c).gates.length ≤ c.gates.length :=
  Nat.le_trans (pruneBackwardCone_gates_le (reduceZXCascade c)) (reduceZXCascade_gates_le c)

theorem normalizeConeZX_acceptWeight {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    acceptWeight (runQuantum (normalizeConeZX c) x) (normalizeConeZX c).output *
      2 ^ (runQuantum (reduceZXCascade c) x).hadamards =
    acceptWeight (runQuantum (reduceZXCascade c) x) (reduceZXCascade c).output *
      2 ^ (runQuantum (normalizeConeZX c) x).hadamards :=
  pruneBackwardCone_acceptWeight (reduceZXCascade c) x

theorem normalizeConeZX_accepts_iff {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    (accepts (runQuantum (normalizeConeZX c) x) (normalizeConeZX c).output ↔
      accepts (runQuantum c x) c.output) ∧
    (rejects (runQuantum (normalizeConeZX c) x) (normalizeConeZX c).output ↔
      rejects (runQuantum c x) c.output) := by
  have h1 := pruneBackwardCone_accepts_iff (reduceZXCascade c) x
  have h2 := reduceZXCascade_accepts_iff c x
  exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

theorem normalizeConeZX_decides {f : QuantumFamily} {L : Language} (hD : DecidesQuantum f L) :
    DecidesQuantum (fun n => normalizeConeZX (f n)) L :=
  pruneBackwardCone_decides (reduceZXCascade_decides hD)

end PropZXCore
end PvsBQP
