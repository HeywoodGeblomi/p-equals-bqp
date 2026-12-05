namespace PvsBQP

/-- Decision language over bitstrings. -/
abbrev Language := List Bool → Prop

/-- Complexity class as a predicate on languages. -/
abbrev ComplexityClass := Language → Prop

instance : HasSubset ComplexityClass := ⟨fun A B => ∀ L, A L → B L⟩

/-- Polynomial upper bound on a natural-number function. -/
def PolyBounded (f : Nat → Nat) : Prop :=
  ∃ c k : Nat, ∀ n, f n ≤ c * (n + 1) ^ k

theorem PolyBounded.scale {f : Nat → Nat} (a : Nat) (hf : PolyBounded f) :
    PolyBounded (fun n => a * f n) := by
  let ⟨c, k, h⟩ := hf
  exact ⟨a * c, k, fun n => by
    calc a * f n ≤ a * (c * (n + 1) ^ k) := Nat.mul_le_mul_left a (h n)
    _ = (a * c) * (n + 1) ^ k := (Nat.mul_assoc a c _).symm⟩

/-- Fixed-length bit vectors representing computational basis states. -/
inductive Bits : Nat → Type where
  | nil : Bits 0
  | cons : Bool → Bits n → Bits (n + 1)
  deriving DecidableEq

def Bits.ofList : (xs : List Bool) → Bits xs.length
  | [] => .nil
  | b :: bs => .cons b (Bits.ofList bs)

def Bits.padZeros : {m : Nat} → Bits m → (k : Nat) → Bits (m + k)
  | _, bs, 0 => bs
  | _, bs, k + 1 => .cons false (bs.padZeros k)

def Bits.get : {m : Nat} → Bits m → Fin m → Bool
  | _ + 1, .cons b _, ⟨0, _⟩ => b
  | _ + 1, .cons _ rest, ⟨i + 1, h⟩ => rest.get ⟨i, Nat.lt_of_succ_lt_succ h⟩

def Bits.set : {m : Nat} → Bits m → Fin m → Bool → Bits m
  | _ + 1, .cons _ rest, ⟨0, _⟩, v => .cons v rest
  | _ + 1, .cons b rest, ⟨i + 1, h⟩, v => .cons b (rest.set ⟨i, Nat.lt_of_succ_lt_succ h⟩ v)

def Bits.flip {m : Nat} (bs : Bits m) (i : Fin m) : Bits m :=
  bs.set i !(bs.get i)

theorem Bits.set_get {m : Nat} (bs : Bits m) (i : Fin m) :
    bs.set i (bs.get i) = bs := by
  induction bs with
  | nil => exact Fin.elim0 i
  | cons b rest ih =>
    cases i with
    | mk idx h =>
      cases idx with
      | zero => rfl
      | succ k => simp [Bits.get, Bits.set, ih]

theorem Bits.get_set_same {m : Nat} (bs : Bits m) (i : Fin m) (v : Bool) :
    (bs.set i v).get i = v := by
  induction bs with
  | nil => exact Fin.elim0 i
  | cons b rest ih =>
    cases i with
    | mk idx h =>
      cases idx with
      | zero => rfl
      | succ k => exact ih ⟨k, Nat.lt_of_succ_lt_succ h⟩

theorem Bits.set_set_same {m : Nat} (bs : Bits m) (i : Fin m) (v w : Bool) :
    (bs.set i v).set i w = bs.set i w := by
  induction bs with
  | nil => exact Fin.elim0 i
  | cons b rest ih =>
    cases i with
    | mk idx h =>
      cases idx with
      | zero => rfl
      | succ k => simp [Bits.set, ih]

theorem Bits.get_set_ne {m : Nat} (bs : Bits m) {i j : Fin m} (h : i ≠ j) (v : Bool) :
    (bs.set i v).get j = bs.get j := by
  induction bs with
  | nil => exact Fin.elim0 i
  | cons b rest ih =>
    cases i with
    | mk i' hi =>
      cases j with
      | mk j' hj =>
        cases i' with
        | zero =>
          cases j' with
          | zero => exact False.elim (h rfl)
          | succ _ => rfl
        | succ k =>
          cases j' with
          | zero => rfl
          | succ l =>
            apply ih
            intro heq
            apply h
            cases heq
            rfl

theorem Bits.flip_flip {m : Nat} (bs : Bits m) (i : Fin m) :
    (bs.flip i).flip i = bs := by
  unfold Bits.flip
  rw [Bits.get_set_same, Bool.not_not, Bits.set_set_same, Bits.set_get]

/-- Exact sum over all `2^m` computational basis states. -/
def sumOver : (m : Nat) → (Bits m → Nat) → Nat
  | 0, f => f .nil
  | m + 1, f =>
    sumOver m (fun bs => f (.cons false bs)) +
    sumOver m (fun bs => f (.cons true bs))

theorem sumOver_zero {m : Nat} : sumOver m (fun _ => 0) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [sumOver, ih]

theorem sumOver_ite_eq {m : Nat} (target : Bits m) (v : Nat) :
    sumOver m (fun bs => if bs = target then v else 0) = v := by
  induction target with
  | nil => rfl
  | cons b rest ih =>
    cases b with
    | false => simp [sumOver, ih, sumOver_zero]
    | true => simp [sumOver, ih, sumOver_zero]

/-! ### Classical Circuit Model -/

/-- Classical gate XORing `!(in1 && in2)` into `out` (exact NAND on a fresh zeroed wire). -/
structure ClassicalGate (m : Nat) where
  in1 : Fin m
  in2 : Fin m
  out : Fin m
  h1 : in1 ≠ out
  h2 : in2 ≠ out

def toffoliBit {m : Nat} (c1 c2 t : Fin m) (s : Bits m) : Bits m :=
  if s.get c1 && s.get c2 then s.flip t else s

theorem toffoliBit_involutive {m : Nat} (c1 c2 t : Fin m)
    (h1 : c1 ≠ t) (h2 : c2 ≠ t) (s : Bits m) :
    toffoliBit c1 c2 t (toffoliBit c1 c2 t s) = s := by
  unfold toffoliBit
  cases hc : (s.get c1 && s.get c2) with
  | false => simp [hc]
  | true =>
    have hget1 : (s.flip t).get c1 = s.get c1 := Bits.get_set_ne s h1.symm _
    have hget2 : (s.flip t).get c2 = s.get c2 := Bits.get_set_ne s h2.symm _
    simp [hget1, hget2, hc, Bits.flip_flip]

def evalClassicalGate {m : Nat} (g : ClassicalGate m) (s : Bits m) : Bits m :=
  (toffoliBit g.in1 g.in2 g.out s).flip g.out

theorem evalClassicalGate_fresh_nand {m : Nat} (g : ClassicalGate m) (s : Bits m)
    (hfresh : s.get g.out = false) :
    (evalClassicalGate g s).get g.out = !(s.get g.in1 && s.get g.in2) := by
  unfold evalClassicalGate toffoliBit
  cases hc : (s.get g.in1 && s.get g.in2) with
  | false => simp [Bits.flip, Bits.get_set_same, hfresh]
  | true => simp [Bits.flip_flip, hfresh]

def evalClassicalGates {m : Nat} (gs : List (ClassicalGate m)) (s : Bits m) : Bits m :=
  gs.foldl (fun acc g => evalClassicalGate g acc) s

structure ClassicalCircuit (n : Nat) where
  ancillas : Nat
  gates : List (ClassicalGate (n + ancillas))
  output : Fin (n + ancillas)

def evalClassical {n : Nat} (c : ClassicalCircuit n) (x : Bits n) : Bool :=
  (evalClassicalGates c.gates (x.padZeros c.ancillas)).get c.output

abbrev ClassicalFamily := (n : Nat) → ClassicalCircuit n

def DecidesClassical (f : ClassicalFamily) (L : Language) : Prop :=
  ∀ x : List Bool, L x ↔ evalClassical (f x.length) (Bits.ofList x) = true

/-! ### Quantum Circuit Model (Universal `{X, CNOT, Toffoli, H}` Gate Set) -/

/-- State vector with exact dyadic amplitude `amp bs / (√2)^hadamards`. -/
structure QState (m : Nat) where
  amp : Bits m → Int
  hadamards : Nat

def basisState {m : Nat} (s : Bits m) : QState m where
  amp := fun bs => if bs = s then 1 else 0
  hadamards := 0

inductive QGate (m : Nat) where
  | x (target : Fin m)
  | cnot (ctrl target : Fin m) (h : ctrl ≠ target)
  | toffoli (c1 c2 target : Fin m) (h1 : c1 ≠ target) (h2 : c2 ≠ target)
  | h (target : Fin m)

def applyQGate {m : Nat} (g : QGate m) (st : QState m) : QState m :=
  match g with
  | .x t =>
    { amp := fun bs => st.amp (bs.flip t), hadamards := st.hadamards }
  | .cnot c t _ =>
    { amp := fun bs => if bs.get c then st.amp (bs.flip t) else st.amp bs
      hadamards := st.hadamards }
  | .toffoli c1 c2 t _ _ =>
    { amp := fun bs => if bs.get c1 && bs.get c2 then st.amp (bs.flip t) else st.amp bs
      hadamards := st.hadamards }
  | .h t =>
    { amp := fun bs =>
        if bs.get t then
          st.amp (bs.set t false) - st.amp (bs.set t true)
        else
          st.amp (bs.set t false) + st.amp (bs.set t true)
      hadamards := st.hadamards + 1 }

def evalQGates {m : Nat} (gs : List (QGate m)) (st : QState m) : QState m :=
  gs.foldl (fun acc g => applyQGate g acc) st

structure QuantumCircuit (n : Nat) where
  ancillas : Nat
  gates : List (QGate (n + ancillas))
  output : Fin (n + ancillas)

def runQuantum {n : Nat} (c : QuantumCircuit n) (x : Bits n) : QState (n + c.ancillas) :=
  evalQGates c.gates (basisState (x.padZeros c.ancillas))

/-- Unnormalized acceptance weight; true acceptance probability is `acceptWeight / 2^hadamards`. -/
def acceptWeight {m : Nat} (st : QState m) (out : Fin m) : Nat :=
  sumOver m (fun bs => if bs.get out then (st.amp bs).natAbs ^ 2 else 0)

/-- Acceptance probability `≥ 2/3`. -/
def accepts {m : Nat} (st : QState m) (out : Fin m) : Prop :=
  3 * acceptWeight st out ≥ 2 * (2 ^ st.hadamards)

/-- Acceptance probability `≤ 1/3`. -/
def rejects {m : Nat} (st : QState m) (out : Fin m) : Prop :=
  3 * acceptWeight st out ≤ 2 ^ st.hadamards

abbrev QuantumFamily := (n : Nat) → QuantumCircuit n

def DecidesQuantum (f : QuantumFamily) (L : Language) : Prop :=
  ∀ x : List Bool,
    (L x → accepts (runQuantum (f x.length) (Bits.ofList x)) (f x.length).output) ∧
    (¬ L x → rejects (runQuantum (f x.length) (Bits.ofList x)) (f x.length).output)

/-! ### Classical-to-Quantum Compilation -/

def compileGate {m : Nat} (g : ClassicalGate m) : List (QGate m) :=
  [.toffoli g.in1 g.in2 g.out g.h1 g.h2, .x g.out]

def compileGates {m : Nat} : List (ClassicalGate m) → List (QGate m)
  | [] => []
  | g :: gs => compileGate g ++ compileGates gs

theorem compileGates_length {m : Nat} (gs : List (ClassicalGate m)) :
    (compileGates gs).length = 2 * gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp [compileGates, compileGate, ih]
    omega

def compileCircuit {n : Nat} (c : ClassicalCircuit n) : QuantumCircuit n where
  ancillas := c.ancillas
  gates := compileGates c.gates
  output := c.output

def compileFamily (f : ClassicalFamily) : QuantumFamily :=
  fun n => compileCircuit (f n)

theorem applyQGate_x_basisState {m : Nat} (t : Fin m) (s : Bits m) :
    applyQGate (.x t) (basisState s) = basisState (s.flip t) := by
  simp only [applyQGate, basisState]
  congr 1
  funext bs
  have hiff : bs.flip t = s ↔ bs = s.flip t := by
    constructor
    · intro h; rw [← h, Bits.flip_flip]
    · intro h; rw [h, Bits.flip_flip]
  simp [hiff]

theorem applyQGate_toffoli_basisState {m : Nat} (c1 c2 t : Fin m)
    (h1 : c1 ≠ t) (h2 : c2 ≠ t) (s : Bits m) :
    applyQGate (.toffoli c1 c2 t h1 h2) (basisState s) =
    basisState (toffoliBit c1 c2 t s) := by
  simp only [applyQGate, basisState]
  congr 1
  funext bs
  have hiff : toffoliBit c1 c2 t bs = s ↔ bs = toffoliBit c1 c2 t s := by
    constructor
    · intro h; rw [← h, toffoliBit_involutive c1 c2 t h1 h2]
    · intro h; rw [h, toffoliBit_involutive c1 c2 t h1 h2]
  have hsplit : (if bs.get c1 && bs.get c2 then (if bs.flip t = s then (1 : Int) else 0)
      else (if bs = s then 1 else 0)) =
      (if toffoliBit c1 c2 t bs = s then 1 else 0) := by
    unfold toffoliBit
    cases bs.get c1 && bs.get c2 <;> rfl
  rw [hsplit]
  simp [hiff]

theorem evalQGate_compileGate {m : Nat} (g : ClassicalGate m) (s : Bits m) :
    applyQGate (.x g.out) (applyQGate (.toffoli g.in1 g.in2 g.out g.h1 g.h2) (basisState s)) =
    basisState (evalClassicalGate g s) := by
  rw [applyQGate_toffoli_basisState, applyQGate_x_basisState]
  rfl

theorem evalQGates_compileGates {m : Nat} (gs : List (ClassicalGate m)) (s : Bits m) :
    evalQGates (compileGates gs) (basisState s) = basisState (evalClassicalGates gs s) := by
  induction gs generalizing s with
  | nil => rfl
  | cons g gs ih =>
    simp only [compileGates, compileGate, evalQGates, evalClassicalGates,
      List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
    rw [evalQGate_compileGate]
    exact ih (evalClassicalGate g s)

theorem acceptWeight_basisState {m : Nat} (s : Bits m) (out : Fin m) :
    acceptWeight (basisState s) out = if s.get out then 1 else 0 := by
  unfold acceptWeight basisState
  have h : (fun bs : Bits m =>
      if bs.get out then (if bs = s then (1 : Int) else 0).natAbs ^ 2 else 0) =
      (fun bs : Bits m => if bs = s then (if s.get out then 1 else 0) else 0) := by
    funext bs
    by_cases heq : bs = s
    · subst heq; simp
    · simp [heq]
  rw [h, sumOver_ite_eq]

/-! ### Uniformity, Complexity Classes, Inclusion, and Open Question -/

/-- Circuit-family uniformity abstraction (P-uniform for `P`/`BQP`; trivial for `P/poly`/`BQP/poly`). -/
structure Uniformity where
  classical : ClassicalFamily → Prop
  quantum : QuantumFamily → Prop
  compile_preserves : ∀ f, classical f → quantum (compileFamily f)

/-- Non-uniform instantiation yielding `P/poly` and `BQP/poly`. -/
def Uniformity.nonUniform : Uniformity where
  classical := fun _ => True
  quantum := fun _ => True
  compile_preserves := fun _ _ => trivial

def P (U : Uniformity) : ComplexityClass := fun L =>
  ∃ f : ClassicalFamily,
    U.classical f ∧
    PolyBounded (fun n => (f n).ancillas) ∧
    PolyBounded (fun n => (f n).gates.length) ∧
    DecidesClassical f L

def BQP (U : Uniformity) : ComplexityClass := fun L =>
  ∃ f : QuantumFamily,
    U.quantum f ∧
    PolyBounded (fun n => (f n).ancillas) ∧
    PolyBounded (fun n => (f n).gates.length) ∧
    DecidesQuantum f L

theorem acceptWeight_compile {n : Nat} (c : ClassicalCircuit n) (x : Bits n) :
    acceptWeight (runQuantum (compileCircuit c) x) (compileCircuit c).output =
      (if evalClassical c x then 1 else 0) := by
  show acceptWeight (evalQGates (compileGates c.gates) (basisState (x.padZeros c.ancillas))) c.output = _
  rw [evalQGates_compileGates, acceptWeight_basisState]; rfl

theorem hadamards_compile {n : Nat} (c : ClassicalCircuit n) (x : Bits n) :
    (runQuantum (compileCircuit c) x).hadamards = 0 := by
  show (evalQGates (compileGates c.gates) (basisState (x.padZeros c.ancillas))).hadamards = 0
  rw [evalQGates_compileGates]; rfl

/-- `P ⊆ BQP` via exact gate-by-gate reversible compilation (`NAND → Toffoli + X`). -/
theorem p_subset_bqp (U : Uniformity) : P U ⊆ BQP U := by
  intro L hL
  let ⟨f, hUnif, hAnc, hSize, hDec⟩ := hL
  refine ⟨compileFamily f, U.compile_preserves f hUnif, hAnc, ?_, ?_⟩
  · have hScale := PolyBounded.scale 2 hSize
    have hEq : (fun n => (compileFamily f n).gates.length) = (fun n => 2 * (f n).gates.length) := by
      funext n
      exact compileGates_length (f n).gates
    rw [hEq]
    exact hScale
  · intro x
    have hW := acceptWeight_compile (f x.length) (Bits.ofList x)
    have hH := hadamards_compile (f x.length) (Bits.ofList x)
    constructor
    · intro hx
      have hOut : evalClassical (f x.length) (Bits.ofList x) = true := (hDec x).mp hx
      show 3 * acceptWeight (runQuantum (compileCircuit (f x.length)) (Bits.ofList x)) (compileCircuit (f x.length)).output ≥ 2 * 2 ^ (runQuantum (compileCircuit (f x.length)) (Bits.ofList x)).hadamards
      rw [hW, hH, hOut]; decide
    · intro hnx
      have hOut : evalClassical (f x.length) (Bits.ofList x) = false := by
        cases h : evalClassical (f x.length) (Bits.ofList x) with
        | false => rfl
        | true => exact False.elim (hnx ((hDec x).mpr h))
      show 3 * acceptWeight (runQuantum (compileCircuit (f x.length)) (Bits.ofList x)) (compileCircuit (f x.length)).output ≤ 2 ^ (runQuantum (compileCircuit (f x.length)) (Bits.ofList x)).hadamards
      rw [hW, hH, hOut]; decide

/-- Open problem statement: `P = BQP`. -/
def P_eq_BQP (U : Uniformity) : Prop :=
  P U = BQP U

/-- Conditional consequence: if `P = BQP` and factoring is in `BQP` (Shor), factoring is in `P`. -/
theorem factoring_in_P_of_p_eq_bqp (U : Uniformity) (Factoring : Language)
    (hShor : BQP U Factoring) (hEq : P_eq_BQP U) : P U Factoring := by
  rw [hEq]
  exact hShor

end PvsBQP