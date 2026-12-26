import FinalInterferenceAttackCore

/-!
# Exact Known-Basis (`|0⟩` / `|1⟩`) Constant Propagation (`propBasis`) & Composed Normalizer

Strengthens `elimZeroCtrl` (which only tracked `|0⟩` vs dirty) to full forward
known-basis (`|0⟩` / `|1⟩` / `unknown`) constant propagation on `QuantumCircuit n`:

- Ancilla wires (`i.val < c.ancillas`) start known `|0⟩`; input wires start `unknown`.
- `X t`: keep `X t`, flip known state `|0⟩ ↔ |1⟩` (`unknown ↦ unknown`).
- `CNOT c t`:
  - `c = |0⟩` → drop gate;
  - `c = |1⟩` → emit `X t`, flip known state of `t`;
  - `c = unknown` → emit `CNOT c t`, set `t := unknown`.
- `Toffoli a b t`:
  - `a = |0⟩` or `b = |0⟩` → drop gate;
  - `a = |1⟩, b = |1⟩` → emit `X t`, flip known state of `t`;
  - `a = |1⟩, b = unknown` → emit `CNOT b t`, set `t := unknown`;
  - `a = unknown, b = |1⟩` → emit `CNOT a t`, set `t := unknown`;
  - `a = unknown, b = unknown` → emit `Toffoli a b t`, set `t := unknown`.
- `H t`: emit `H t`, set `t := unknown`.

Proves exact state, acceptance-weight, acceptance/rejection, and decision preservation,
gate-length monotonicity, and defines the composed normalizers `reduceBasisHT` and
`normalizeConeBasisHT`.
-/

namespace PvsBQP
namespace PropBasisCore

open PvsBQP.SparseHadamardAttack
open PvsBQP.InterferenceAttack
open PvsBQP.FinalInterferenceAttack

private theorem ite_neg' {α : Sort u} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

private theorem dite_pos' {α : Sort u} {c : Prop} [Decidable c] {a : c → α} {b : ¬ c → α} (h : c) :
    (if hc : c then a hc else b hc) = a h := by simp [h]

/-! ## 1. Known-Basis Wire State & Mask Operations -/

inductive WireState where
  | zero
  | one
  | unknown
  deriving DecidableEq, Repr

def WireState.flip : WireState → WireState
  | .zero => .one
  | .one => .zero
  | .unknown => .unknown

def initBasisMask (n anc : Nat) : Fin (n + anc) → WireState :=
  fun i => if i.val < anc then .zero else .unknown

def updState {m : Nat} (s : Fin m → WireState) (t : Fin m) (v : WireState) : Fin m → WireState :=
  fun i => if i = t then v else s i

def flipState {m : Nat} (s : Fin m → WireState) (t : Fin m) : Fin m → WireState :=
  updState s t (s t).flip

def dirtyState {m : Nat} (s : Fin m → WireState) (t : Fin m) : Fin m → WireState :=
  updState s t .unknown

/-! ## 2. Forward Known-Basis Constant Propagation Pass (`propBasis`) -/

def propBasisGates {m : Nat} (s : Fin m → WireState) : List (QGate m) → List (QGate m)
  | [] => []
  | .x t :: gs => .x t :: propBasisGates (flipState s t) gs
  | .h t :: gs => .h t :: propBasisGates (dirtyState s t) gs
  | .cnot c t h :: gs =>
    match s c with
    | .zero => propBasisGates s gs
    | .one => .x t :: propBasisGates (flipState s t) gs
    | .unknown => .cnot c t h :: propBasisGates (dirtyState s t) gs
  | .toffoli a b t ha hb :: gs =>
    match s a, s b with
    | .zero, _ => propBasisGates s gs
    | _, .zero => propBasisGates s gs
    | .one, .one => .x t :: propBasisGates (flipState s t) gs
    | .one, .unknown => .cnot b t hb :: propBasisGates (dirtyState s t) gs
    | .unknown, .one => .cnot a t ha :: propBasisGates (dirtyState s t) gs
    | .unknown, .unknown => .toffoli a b t ha hb :: propBasisGates (dirtyState s t) gs

def propBasis {n : Nat} (c : QuantumCircuit n) : QuantumCircuit n :=
  { ancillas := c.ancillas
    gates := propBasisGates (initBasisMask n c.ancillas) c.gates
    output := c.output }

theorem propBasisGates_length_le {m : Nat} (s : Fin m → WireState) (gs : List (QGate m)) :
    (propBasisGates s gs).length ≤ gs.length := by
  induction gs generalizing s with
  | nil => simp [propBasisGates]
  | cons g rest ih =>
    cases g with
    | x t => simp [propBasisGates]; exact ih (flipState s t)
    | h t => simp [propBasisGates]; exact ih (dirtyState s t)
    | cnot c t h =>
      unfold propBasisGates
      cases hsc : s c with
      | zero => have := ih s; simp; omega
      | one => have := ih (flipState s t); simp; omega
      | unknown => have := ih (dirtyState s t); simp; omega
    | toffoli a b t ha hb =>
      unfold propBasisGates
      cases hsa : s a <;> cases hsb : s b
      · have := ih s; simp; omega
      · have := ih s; simp; omega
      · have := ih s; simp; omega
      · have := ih s; simp; omega
      · have := ih (flipState s t); simp; omega
      · have := ih (dirtyState s t); simp; omega
      · have := ih s; simp; omega
      · have := ih (dirtyState s t); simp; omega
      · have := ih (dirtyState s t); simp; omega

theorem propBasis_gates_le {n : Nat} (c : QuantumCircuit n) :
    (propBasis c).gates.length ≤ c.gates.length :=
  propBasisGates_length_le (initBasisMask n c.ancillas) c.gates

/-! ## 3. Semantic Invariant & Exact Soundness -/

/-- A `WireState` mask `s` is valid for quantum state `st` iff every basis state `bs`
    with nonzero amplitude in `st` agrees with `s` on all known `|0⟩` and `|1⟩` wires. -/
def BasisMaskValid {m : Nat} (s : Fin m → WireState) (st : QState m) : Prop :=
  ∀ i : Fin m,
    (s i = .zero → ∀ bs : Bits m, st.amp bs ≠ 0 → bs.get i = false) ∧
    (s i = .one  → ∀ bs : Bits m, st.amp bs ≠ 0 → bs.get i = true)

theorem basisMaskValid_init {n : Nat} (x : Bits n) (anc : Nat) :
    BasisMaskValid (initBasisMask n anc) (basisState (x.padZeros anc)) := by
  intro i
  constructor
  · intro hi bs hne
    unfold initBasisMask at hi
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
    unfold initBasisMask at hi
    by_cases h : i.val < anc <;> simp [h] at hi

theorem basisMaskValid_flip_x {m : Nat} {s : Fin m → WireState} {st : QState m}
    (hs : BasisMaskValid s st) (t : Fin m) :
    BasisMaskValid (flipState s t) (applyQGate (.x t) st) := by
  intro i
  unfold flipState updState
  by_cases hit : i = t
  · subst hit
    simp only [↓reduceIte, applyQGate]
    constructor
    · intro hfl bs hne
      have h1 : s i = .one := by cases hsi : s i <;> simp [WireState.flip, hsi] at hfl; rfl
      have hget := (hs i).2 h1 (bs.flip i) hne
      rw [LHC.Bits.get_flip] at hget
      simp only [↓reduceIte] at hget
      cases hb : bs.get i <;> simp [hb] at hget ⊢
    · intro hfl bs hne
      have h0 : s i = .zero := by cases hsi : s i <;> simp [WireState.flip, hsi] at hfl; rfl
      have hget := (hs i).1 h0 (bs.flip i) hne
      rw [LHC.Bits.get_flip] at hget
      simp only [↓reduceIte] at hget
      cases hb : bs.get i <;> simp [hb] at hget ⊢
  · simp only [hit, ↓reduceIte, applyQGate]
    constructor
    · intro h0 bs hne
      have hget := (hs i).1 h0 (bs.flip t) hne
      rwa [LHC.Bits.get_flip, ite_neg' hit] at hget
    · intro h1 bs hne
      have hget := (hs i).2 h1 (bs.flip t) hne
      rwa [LHC.Bits.get_flip, ite_neg' hit] at hget

theorem basisMaskValid_dirty {m : Nat} {s : Fin m → WireState} {st : QState m}
    (hs : BasisMaskValid s st) (g : QGate m) (t : Fin m)
    (hgt : g = .x t ∨ g = .h t ∨ (∃ c h, g = .cnot c t h) ∨ (∃ a b ha hb, g = .toffoli a b t ha hb)) :
    BasisMaskValid (dirtyState s t) (applyQGate g st) := by
  intro i
  unfold dirtyState updState
  by_cases hit : i = t
  · simp [hit]
  · simp only [hit, ↓reduceIte]
    have hstep : ∀ (b : Bool), (∀ bs, st.amp bs ≠ 0 → bs.get i = b) →
        ∀ bs, (applyQGate g st).amp bs ≠ 0 → bs.get i = b := by
      intro b hb bs hne
      rcases hgt with rfl | rfl | ⟨c, h, rfl⟩ | ⟨a, b', ha, hb', rfl⟩
      · simp only [applyQGate] at hne
        have := hb (bs.flip t) hne
        rwa [LHC.Bits.get_flip, ite_neg' hit] at this
      · simp only [applyQGate] at hne
        by_cases h0 : st.amp (bs.set t false) ≠ 0
        · have := hb (bs.set t false) h0
          rwa [Bits.get_set_ne _ (fun e => hit e.symm)] at this
        · have h0' : st.amp (bs.set t false) = 0 := Classical.not_not.mp h0
          have h1 : st.amp (bs.set t true) ≠ 0 := by
            intro h1'; apply hne; cases bs.get t <;> simp [h0', h1']
          have := hb (bs.set t true) h1
          rwa [Bits.get_set_ne _ (fun e => hit e.symm)] at this
      · simp only [applyQGate] at hne
        split at hne
        · have := hb (bs.flip t) hne
          rwa [LHC.Bits.get_flip, ite_neg' hit] at this
        · exact hb bs hne
      · simp only [applyQGate] at hne
        split at hne
        · have := hb (bs.flip t) hne
          rwa [LHC.Bits.get_flip, ite_neg' hit] at this
        · exact hb bs hne
    exact ⟨fun h0 => hstep false ((hs i).1 h0), fun h1 => hstep true ((hs i).2 h1)⟩

private theorem amp_zero_of_zero {m : Nat} {s : Fin m → WireState} {st : QState m}
    (hs : BasisMaskValid s st) {c : Fin m} (hc : s c = .zero) {bs : Bits m} (hb : bs.get c = true) :
    st.amp bs = 0 := by
  apply Classical.byContradiction
  intro hne
  have := (hs c).1 hc bs hne
  rw [hb] at this
  cases this

private theorem amp_zero_of_one {m : Nat} {s : Fin m → WireState} {st : QState m}
    (hs : BasisMaskValid s st) {c : Fin m} (hc : s c = .one) {bs : Bits m} (hb : bs.get c = false) :
    st.amp bs = 0 := by
  apply Classical.byContradiction
  intro hne
  have := (hs c).2 hc bs hne
  rw [hb] at this
  cases this

theorem applyQGate_cnot_basisZero {m : Nat} {s : Fin m → WireState} {st : QState m}
    (hs : BasisMaskValid s st) (c t : Fin m) (h : c ≠ t) (hc : s c = .zero) :
    applyQGate (.cnot c t h) st = st := by
  cases st with
  | mk amp had =>
    simp only [applyQGate]
    congr 1
    funext bs
    by_cases hbc : bs.get c = true
    · simp only [hbc, ↓reduceIte]
      have h1 : amp (bs.flip t) = 0 :=
        amp_zero_of_zero hs hc (by rw [LHC.Bits.get_flip, ite_neg' h, hbc])
      have h2 : amp bs = 0 := amp_zero_of_zero hs hc hbc
      rw [h1, h2]
    · simp [hbc]

theorem applyQGate_cnot_basisOne {m : Nat} {s : Fin m → WireState} {st : QState m}
    (hs : BasisMaskValid s st) (c t : Fin m) (h : c ≠ t) (hc : s c = .one) :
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
      have h1 : amp bs = 0 := amp_zero_of_one hs hc hbc
      have h2 : amp (bs.flip t) = 0 :=
        amp_zero_of_one hs hc (by rw [LHC.Bits.get_flip, ite_neg' h, hbc])
      rw [h1, h2]

theorem applyQGate_toffoli_basisZero {m : Nat} {s : Fin m → WireState} {st : QState m}
    (hs : BasisMaskValid s st) (a b t : Fin m) (ha : a ≠ t) (hb : b ≠ t)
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
          amp_zero_of_zero hs ha0 (by rw [LHC.Bits.get_flip, ite_neg' ha, hbc.1])
        have h2 : amp bs = 0 := amp_zero_of_zero hs ha0 hbc.1
        rw [h1, h2]
      · have h1 : amp (bs.flip t) = 0 :=
          amp_zero_of_zero hs hb0 (by rw [LHC.Bits.get_flip, ite_neg' hb, hbc.2])
        have h2 : amp bs = 0 := amp_zero_of_zero hs hb0 hbc.2
        rw [h1, h2]
    · simp [hbc]

theorem applyQGate_toffoli_basisOneOne {m : Nat} {s : Fin m → WireState} {st : QState m}
    (hs : BasisMaskValid s st) (a b t : Fin m) (ha : a ≠ t) (hb : b ≠ t)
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
      have h1 : amp bs = 0 := amp_zero_of_one hs ha1 hba
      have h2 : amp (bs.flip t) = 0 :=
        amp_zero_of_one hs ha1 (by rw [LHC.Bits.get_flip, ite_neg' ha, hba])
      rw [h1, h2]
    | true =>
      cases hbb : bs.get b with
      | true => simp
      | false =>
        simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        have h1 : amp bs = 0 := amp_zero_of_one hs hb1 hbb
        have h2 : amp (bs.flip t) = 0 :=
          amp_zero_of_one hs hb1 (by rw [LHC.Bits.get_flip, ite_neg' hb, hbb])
        rw [h1, h2]

theorem applyQGate_toffoli_basisOneLeft {m : Nat} {s : Fin m → WireState} {st : QState m}
    (hs : BasisMaskValid s st) (a b t : Fin m) (ha : a ≠ t) (hb : b ≠ t) (ha1 : s a = .one) :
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
        have h1 : amp bs = 0 := amp_zero_of_one hs ha1 hba
        have h2 : amp (bs.flip t) = 0 :=
          amp_zero_of_one hs ha1 (by rw [LHC.Bits.get_flip, ite_neg' ha, hba])
        rw [h1, h2]

theorem applyQGate_toffoli_basisOneRight {m : Nat} {s : Fin m → WireState} {st : QState m}
    (hs : BasisMaskValid s st) (a b t : Fin m) (ha : a ≠ t) (hb : b ≠ t) (hb1 : s b = .one) :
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
        have h1 : amp bs = 0 := amp_zero_of_one hs hb1 hbb
        have h2 : amp (bs.flip t) = 0 :=
          amp_zero_of_one hs hb1 (by rw [LHC.Bits.get_flip, ite_neg' hb, hbb])
        rw [h1, h2]

theorem propBasis_evalQGates {m : Nat} (s : Fin m → WireState) (gs : List (QGate m))
    (st : QState m) (hs : BasisMaskValid s st) :
    evalQGates (propBasisGates s gs) st = evalQGates gs st := by
  induction gs generalizing s st with
  | nil => rfl
  | cons g rest ih =>
    cases g with
    | x t =>
      simp only [propBasisGates, evalQGates, List.foldl_cons] at ih ⊢
      exact ih (flipState s t) (applyQGate (.x t) st) (basisMaskValid_flip_x hs t)
    | h t =>
      simp only [propBasisGates, evalQGates, List.foldl_cons] at ih ⊢
      exact ih (dirtyState s t) (applyQGate (.h t) st)
        (basisMaskValid_dirty hs (.h t) t (Or.inr (Or.inl rfl)))
    | cnot c t h =>
      unfold propBasisGates
      cases hsc : s c with
      | zero =>
        simp only [evalQGates, List.foldl_cons] at ih ⊢
        rw [applyQGate_cnot_basisZero hs c t h hsc]
        exact ih s st hs
      | one =>
        simp only [evalQGates, List.foldl_cons] at ih ⊢
        rw [applyQGate_cnot_basisOne hs c t h hsc]
        exact ih (flipState s t) (applyQGate (.x t) st) (basisMaskValid_flip_x hs t)
      | unknown =>
        simp only [evalQGates, List.foldl_cons] at ih ⊢
        exact ih (dirtyState s t) (applyQGate (.cnot c t h) st)
          (basisMaskValid_dirty hs (.cnot c t h) t (Or.inr (Or.inr (Or.inl ⟨c, h, rfl⟩))))
    | toffoli a b t ha hb =>
      unfold propBasisGates
      cases hsa : s a <;> cases hsb : s b
      · simp only [evalQGates, List.foldl_cons] at ih ⊢
        rw [applyQGate_toffoli_basisZero hs a b t ha hb (Or.inl hsa)]
        exact ih s st hs
      · simp only [evalQGates, List.foldl_cons] at ih ⊢
        rw [applyQGate_toffoli_basisZero hs a b t ha hb (Or.inl hsa)]
        exact ih s st hs
      · simp only [evalQGates, List.foldl_cons] at ih ⊢
        rw [applyQGate_toffoli_basisZero hs a b t ha hb (Or.inl hsa)]
        exact ih s st hs
      · simp only [evalQGates, List.foldl_cons] at ih ⊢
        rw [applyQGate_toffoli_basisZero hs a b t ha hb (Or.inr hsb)]
        exact ih s st hs
      · simp only [evalQGates, List.foldl_cons] at ih ⊢
        rw [applyQGate_toffoli_basisOneOne hs a b t ha hb hsa hsb]
        exact ih (flipState s t) (applyQGate (.x t) st) (basisMaskValid_flip_x hs t)
      · simp only [evalQGates, List.foldl_cons] at ih ⊢
        rw [applyQGate_toffoli_basisOneLeft hs a b t ha hb hsa]
        exact ih (dirtyState s t) (applyQGate (.cnot b t hb) st)
          (basisMaskValid_dirty hs (.cnot b t hb) t (Or.inr (Or.inr (Or.inl ⟨b, hb, rfl⟩))))
      · simp only [evalQGates, List.foldl_cons] at ih ⊢
        rw [applyQGate_toffoli_basisZero hs a b t ha hb (Or.inr hsb)]
        exact ih s st hs
      · simp only [evalQGates, List.foldl_cons] at ih ⊢
        rw [applyQGate_toffoli_basisOneRight hs a b t ha hb hsb]
        exact ih (dirtyState s t) (applyQGate (.cnot a t ha) st)
          (basisMaskValid_dirty hs (.cnot a t ha) t (Or.inr (Or.inr (Or.inl ⟨a, ha, rfl⟩))))
      · simp only [evalQGates, List.foldl_cons] at ih ⊢
        exact ih (dirtyState s t) (applyQGate (.toffoli a b t ha hb) st)
          (basisMaskValid_dirty hs (.toffoli a b t ha hb) t
            (Or.inr (Or.inr (Or.inr ⟨a, b, ha, hb, rfl⟩))))

theorem propBasis_runQuantum {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    runQuantum (propBasis c) x = runQuantum c x :=
  propBasis_evalQGates (initBasisMask n c.ancillas) c.gates
    (basisState (x.padZeros c.ancillas)) (basisMaskValid_init x c.ancillas)

theorem propBasis_acceptWeight {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    acceptWeight (runQuantum (propBasis c) x) (propBasis c).output =
    acceptWeight (runQuantum c x) c.output := by
  simp only [propBasis_runQuantum]; rfl

theorem propBasis_accepts_iff {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    (accepts (runQuantum (propBasis c) x) (propBasis c).output ↔ accepts (runQuantum c x) c.output) ∧
    (rejects (runQuantum (propBasis c) x) (propBasis c).output ↔ rejects (runQuantum c x) c.output) := by
  rw [propBasis_runQuantum]; exact ⟨Iff.rfl, Iff.rfl⟩

theorem propBasis_decides {f : QuantumFamily} {L : Language} (hD : DecidesQuantum f L) :
    DecidesQuantum (fun n => propBasis (f n)) L := by
  intro x
  have h1 := propBasis_accepts_iff (f x.length) (Bits.ofList x)
  have h2 := hD x
  exact ⟨fun hL => h1.1.mpr (h2.1 hL), fun hL => h1.2.mpr (h2.2 hL)⟩

/-! ## 4. Composed Normalizers: `reduceBasisHT` and `normalizeConeBasisHT` -/

/-- Joint `(Basis, H, Toffoli)` reduction compiler: exact `|0⟩`/`|1⟩` known-basis
    propagation, adjacent self-inverse `X`/`CNOT`/`Toffoli` cancellation, followed by `reduceH`. -/
def reduceBasisHT {n : Nat} (c : QuantumCircuit n) : QuantumCircuit n :=
  reduceH
    { ancillas := c.ancillas
      gates := cancelAdjT (propBasis c).gates
      output := c.output }

/-- Full composed normalizer: `reduceBasisHT` followed by exact backward light-cone pruning. -/
def normalizeConeBasisHT {n : Nat} (c : QuantumCircuit n) : QuantumCircuit n :=
  pruneBackwardCone (reduceBasisHT c)

theorem reduceBasisHT_gates_le {n : Nat} (c : QuantumCircuit n) :
    (reduceBasisHT c).gates.length ≤ c.gates.length := by
  unfold reduceBasisHT
  refine Nat.le_trans (reduceH_gates_le _) ?_
  have h1 := cancelAdjTAux_length_le [] (propBasis c).gates
  simp only [List.length_nil, Nat.zero_add] at h1
  exact Nat.le_trans h1 (propBasis_gates_le c)

theorem reduceBasisHT_accepts_iff {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    (accepts (runQuantum (reduceBasisHT c) x) (reduceBasisHT c).output ↔
      accepts (runQuantum c x) c.output) ∧
    (rejects (runQuantum (reduceBasisHT c) x) (reduceBasisHT c).output ↔
      rejects (runQuantum c x) c.output) := by
  let c1 : QuantumCircuit n :=
    { ancillas := c.ancillas
      gates := cancelAdjT (propBasis c).gates
      output := c.output }
  have hred := reduceH_accepts_iff c1 x
  have hrun : runQuantum c1 x = runQuantum c x := by
    show evalQGates (cancelAdjT (propBasis c).gates) (basisState (x.padZeros c.ancillas)) =
      evalQGates c.gates (basisState (x.padZeros c.ancillas))
    rw [evalQGates_cancelAdjT]
    exact propBasis_runQuantum c x
  have h1 : accepts (runQuantum c1 x) c1.output ↔ accepts (runQuantum c x) c.output := by
    rw [hrun]
  have h2 : rejects (runQuantum c1 x) c1.output ↔ rejects (runQuantum c x) c.output := by
    rw [hrun]
  exact ⟨hred.1.trans h1, hred.2.trans h2⟩

theorem reduceBasisHT_decides {f : QuantumFamily} {L : Language} (hD : DecidesQuantum f L) :
    DecidesQuantum (fun n => reduceBasisHT (f n)) L := by
  intro x
  have h1 := reduceBasisHT_accepts_iff (f x.length) (Bits.ofList x)
  have h2 := hD x
  exact ⟨fun hL => h1.1.mpr (h2.1 hL), fun hL => h1.2.mpr (h2.2 hL)⟩

theorem normalizeConeBasisHT_gates_le {n : Nat} (c : QuantumCircuit n) :
    (normalizeConeBasisHT c).gates.length ≤ c.gates.length :=
  Nat.le_trans (pruneBackwardCone_gates_le (reduceBasisHT c)) (reduceBasisHT_gates_le c)

theorem normalizeConeBasisHT_acceptWeight {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    acceptWeight (runQuantum (normalizeConeBasisHT c) x) (normalizeConeBasisHT c).output *
      2 ^ (runQuantum (reduceBasisHT c) x).hadamards =
    acceptWeight (runQuantum (reduceBasisHT c) x) (reduceBasisHT c).output *
      2 ^ (runQuantum (normalizeConeBasisHT c) x).hadamards :=
  pruneBackwardCone_acceptWeight (reduceBasisHT c) x

theorem normalizeConeBasisHT_accepts_iff {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    (accepts (runQuantum (normalizeConeBasisHT c) x) (normalizeConeBasisHT c).output ↔
      accepts (runQuantum c x) c.output) ∧
    (rejects (runQuantum (normalizeConeBasisHT c) x) (normalizeConeBasisHT c).output ↔
      rejects (runQuantum c x) c.output) := by
  have h1 := pruneBackwardCone_accepts_iff (reduceBasisHT c) x
  have h2 := reduceBasisHT_accepts_iff c x
  exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

theorem normalizeConeBasisHT_decides {f : QuantumFamily} {L : Language} (hD : DecidesQuantum f L) :
    DecidesQuantum (fun n => normalizeConeBasisHT (f n)) L :=
  pruneBackwardCone_decides (reduceBasisHT_decides hD)

end PropBasisCore
end PvsBQP
