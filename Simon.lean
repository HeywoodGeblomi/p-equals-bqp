import PvsBQP
import Properties
import HTHBarrier

/-!
# Simon's Problem: Exact Exponential Quantum–Classical Query Separation

This module formalizes **Simon's problem** (Simon 1994/1997) in exact dyadic
integer arithmetic over `PvsBQP.QState` and `PvsBQP.QGate`, alongside the
Deutsch–Jozsa and Bernstein–Vazirani separations in `HTHBarrier.lean`.

## Structure
1. **Bitwise XOR, Register Splitting, and Simon's Promise:**
   - `xorBits`, `joinBits`, `fstBits`, `sndBits`, and algebraic lemmas.
   - `IsOneToOne`, `IsTwoToOneWithPeriod`, `IsSimonOracle`, `IsSimonPromise`.
2. **Single-Query Coherent Quantum Simon Subroutine:**
   - `applySimonOracle` on `2n = n + n` qubits: `|x⟩|z⟩ ↦ |x⟩|z ⊕ f(x)⟩`.
   - `hadamardPrefix n n` applies `H^⊗n` to the input register.
   - `simonState n f` prepares `(H^⊗n ⊗ I) · U_f · (H^⊗n ⊗ I) |0^n⟩|0^n⟩`.
   - Exact marginal output weights (`simonWeight n f y`, denominator `2^(2n)`):
     * `simon_single_query_one_to_one`: `P_f(y) = 1 / 2^n` for all `y`.
     * `simon_single_query_two_to_one`: `P_f(y) = 1 / 2^(n-1)` if `y · s = 0`,
       and `P_f(y) = 0` if `y · s = 1`.
3. **O(n)-Query Bounded-Error Quantum Algorithm (Decision & Period Recovery):**
   - Run the single-query subroutine `m = n + 2` independent times.
   - `simon_quantum_decision_two_to_one`: accepts every 2-to-1 oracle with
     probability `1` (exact one-sided error).
   - `simon_quantum_decision_one_to_one`: rejects every 1-to-1 oracle with
     probability `≥ 3/4 > 2/3`.
   - `simon_quantum_period_recovery`: recovers the exact hidden period `s`
     as the unique nonzero orthogonal vector with probability `≥ 3/4 > 2/3`.
4. **Ω(2^(n/2)) Randomized Classical Query Lower Bound & Combined Separation:**
   - Adaptive deterministic query trees `SimonQueryTree` and finite
     randomized mixtures `RandSimonQueryAlg`.
   - Yao minimax / collision bound over uniform random bijections `D_0` and
     uniform random 2-to-1 functions `D_1`, yielding
     `3 * q * (q - 1) ≥ 2 * (2^n - 1)`.
   - `simon_exponential_separation`: combined `O(n)` vs `Ω(2^(n/2))` theorem.
-/

namespace PvsBQP.Simon

open PvsBQP
open PvsBQP.HTHBarrier

/-! ## Section 1: Bitwise XOR, Register Join/Split, and Simon's Promise -/

/-- Bitwise XOR on `Bits n`. -/
def xorBits : {n : Nat} → Bits n → Bits n → Bits n
  | 0, .nil, .nil => .nil
  | _ + 1, .cons a x, .cons b y => .cons (xor a b) (xorBits x y)

theorem xorBits_zero_left {n : Nat} (x : Bits n) : xorBits (zeroBits n) x = x := by
  induction x with
  | nil => rfl
  | cons a rest ih => simp [xorBits, zeroBits, ih]

theorem xorBits_zero_right {n : Nat} (x : Bits n) : xorBits x (zeroBits n) = x := by
  induction x with
  | nil => rfl
  | cons a rest ih => simp [xorBits, zeroBits, ih]

theorem xorBits_self {n : Nat} (x : Bits n) : xorBits x x = zeroBits n := by
  induction x with
  | nil => rfl
  | cons a rest ih => cases a <;> simp [xorBits, zeroBits, ih]

theorem xorBits_comm {n : Nat} (x y : Bits n) : xorBits x y = xorBits y x := by
  induction x with
  | nil => cases y; rfl
  | cons a xr ih =>
    cases y with
    | cons b yr => simp [xorBits, Bool.xor_comm, ih]

theorem xorBits_assoc {n : Nat} (x y z : Bits n) :
    xorBits (xorBits x y) z = xorBits x (xorBits y z) := by
  induction x with
  | nil => cases y; cases z; rfl
  | cons a xr ih =>
    cases y with
    | cons b yr =>
      cases z with
      | cons c zr => simp [xorBits, ih]

theorem xorBits_cancel_left {n : Nat} (x y : Bits n) : xorBits x (xorBits x y) = y := by
  rw [← xorBits_assoc, xorBits_self, xorBits_zero_left]

theorem xorBits_cancel_right {n : Nat} (x y : Bits n) : xorBits (xorBits x y) y = x := by
  rw [xorBits_assoc, xorBits_self, xorBits_zero_right]

theorem xorBits_eq_zero_iff {n : Nat} (x y : Bits n) :
    xorBits x y = zeroBits n ↔ x = y := by
  constructor
  · intro h
    have h1 := congrArg (fun u => xorBits x u) h
    rw [xorBits_cancel_left, xorBits_zero_right] at h1
    exact h1.symm
  · intro h; subst h; exact xorBits_self x

theorem xorBits_eq_iff {n : Nat} (x y z : Bits n) :
    xorBits x y = z ↔ y = xorBits x z := by
  constructor
  · intro h; subst h; exact (xorBits_cancel_left x y).symm
  · intro h; subst h; exact xorBits_cancel_left x z

theorem dotBits_comm {n : Nat} (x y : Bits n) : dotBits x y = dotBits y x := by
  induction x with
  | nil => cases y; rfl
  | cons a xr ih =>
    cases y with
    | cons b yr => simp [dotBits, Bool.and_comm, ih]

theorem dotBits_zero_left {n : Nat} (y : Bits n) : dotBits (zeroBits n) y = false := by
  induction y with
  | nil => rfl
  | cons b yr ih => simp [dotBits, zeroBits, ih]

theorem dotBits_zero_right {n : Nat} (x : Bits n) : dotBits x (zeroBits n) = false := by
  rw [dotBits_comm, dotBits_zero_left]

theorem dotBits_xor_left {n : Nat} (x y z : Bits n) :
    dotBits (xorBits x y) z = xor (dotBits x z) (dotBits y z) := by
  induction x with
  | nil => cases y; cases z; rfl
  | cons a xr ih =>
    cases y with
    | cons b yr =>
      cases z with
      | cons c zr =>
        simp only [xorBits, dotBits, ih]
        cases a <;> cases b <;> cases c <;> cases dotBits xr zr <;> cases dotBits yr zr <;> rfl

theorem dotBits_xor_right {n : Nat} (x y z : Bits n) :
    dotBits x (xorBits y z) = xor (dotBits x y) (dotBits x z) := by
  rw [dotBits_comm, dotBits_xor_left, dotBits_comm y x, dotBits_comm z x]

/-- Join output register `z : Bits a` (high wires `b..a+b-1`) and
    input register `x : Bits b` (low wires `0..b-1`) into `Bits (a + b)`
    with zero casts. -/
def joinBits {a : Nat} : {b : Nat} → Bits a → Bits b → Bits (a + b)
  | 0, z, .nil => z
  | _ + 1, z, .cons bit rest => .cons bit (joinBits z rest)

/-- Extract the low `b` bits (input register) from `Bits (a + b)`. -/
def fstBits {a : Nat} : {b : Nat} → Bits (a + b) → Bits b
  | 0, _ => .nil
  | b + 1, bs => match bs with | .cons bit rest => .cons bit (fstBits (b := b) rest)

/-- Extract the high `a` bits (output register) from `Bits (a + b)`. -/
def sndBits {a : Nat} : {b : Nat} → Bits (a + b) → Bits a
  | 0, bs => bs
  | b + 1, bs => match bs with | .cons _ rest => sndBits (b := b) rest

theorem fstBits_joinBits {a b : Nat} (z : Bits a) (x : Bits b) :
    fstBits (joinBits z x) = x := by
  induction x with
  | nil => rfl
  | cons bit rest ih => simp [joinBits, fstBits, ih]

theorem sndBits_joinBits {a b : Nat} (z : Bits a) (x : Bits b) :
    sndBits (joinBits z x) = z := by
  induction x with
  | nil => rfl
  | cons bit rest ih => simp [joinBits, sndBits, ih]

theorem joinBits_snd_fst {a b : Nat} (bs : Bits (a + b)) :
    joinBits (sndBits bs) (fstBits bs) = bs := by
  induction b with
  | zero => rfl
  | succ b ih =>
    cases bs with
    | cons bit rest => simp [joinBits, fstBits, sndBits, ih]

theorem joinBits_zeroBits (a b : Nat) :
    joinBits (zeroBits a) (zeroBits b) = zeroBits (a + b) := by
  induction b with
  | zero => rfl
  | succ b ih => simp [joinBits, zeroBits, ih]

theorem joinBits_eq_iff {a b : Nat} (z₁ z₂ : Bits a) (x₁ x₂ : Bits b) :
    joinBits z₁ x₁ = joinBits z₂ x₂ ↔ z₁ = z₂ ∧ x₁ = x₂ := by
  constructor
  · intro h
    have hz := congrArg sndBits h
    have hx := congrArg fstBits h
    rw [sndBits_joinBits, sndBits_joinBits] at hz
    rw [fstBits_joinBits, fstBits_joinBits] at hx
    exact ⟨hz, hx⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- Simon's 1-to-1 promise (period `s = 0^n`): `f` is injective. -/
def IsOneToOne {n : Nat} (f : Bits n → Bits n) : Prop :=
  ∀ x y : Bits n, f x = f y → x = y

/-- Simon's 2-to-1 promise with nonzero hidden period `s`. -/
def IsTwoToOneWithPeriod {n : Nat} (s : Bits n) (f : Bits n → Bits n) : Prop :=
  s ≠ zeroBits n ∧ ∀ x y : Bits n, f x = f y ↔ (y = x ∨ y = xorBits x s)

/-- Unified Simon oracle promise with period `s` (`s = 0` iff 1-to-1). -/
def IsSimonOracle {n : Nat} (s : Bits n) (f : Bits n → Bits n) : Prop :=
  ∀ x y : Bits n, f x = f y ↔ (y = x ∨ y = xorBits x s)

/-- A function satisfies Simon's promise if it is a Simon oracle for some period `s`. -/
def IsSimonPromise {n : Nat} (f : Bits n → Bits n) : Prop :=
  ∃ s : Bits n, IsSimonOracle s f

theorem isSimonOracle_zero_iff {n : Nat} (f : Bits n → Bits n) :
    IsSimonOracle (zeroBits n) f ↔ IsOneToOne f := by
  constructor
  · intro h x y hxy
    rcases (h x y).mp hxy with rfl | h2
    · rfl
    · rw [xorBits_zero_right] at h2; exact h2.symm
  · intro h x y
    constructor
    · intro hxy; left; exact (h x y hxy).symm
    · rintro (rfl | h2)
      · rfl
      · rw [xorBits_zero_right] at h2; rw [h2]

theorem isSimonOracle_nonzero_iff {n : Nat} {s : Bits n} (hs : s ≠ zeroBits n)
    (f : Bits n → Bits n) :
    IsSimonOracle s f ↔ IsTwoToOneWithPeriod s f := by
  exact ⟨fun h => ⟨hs, h⟩, fun h => h.2⟩

/-! ## Section 2: Exact Sum Helpers & Single-Query Quantum Simon Subroutine -/

private theorem sumOver_const {n : Nat} (c : Nat) :
    sumOver n (fun _ => c) = c * 2 ^ n := by
  induction n with
  | zero => simp [sumOver]
  | succ n ih =>
    simp only [sumOver, ih, Nat.pow_succ, Nat.mul_succ, Nat.mul_zero, Nat.zero_add, Nat.mul_add]

private theorem sumOver_swap {a b : Nat} (g : Bits a → Bits b → Nat) :
    sumOver a (fun z => sumOver b (fun x => g z x)) =
    sumOver b (fun x => sumOver a (fun z => g z x)) := by
  induction a with
  | zero =>
    simp [sumOver]
  | succ a ih =>
    simp only [sumOver, ih, ← sumOver_add]

private theorem sumOver_ite_eq_symm {n : Nat} (target : Bits n) (v : Nat) :
    sumOver n (fun bs => if target = bs then v else 0) = v := by
  rw [sumOver_congr (g := fun bs => if bs = target then v else 0) (fun bs => by
    by_cases h : target = bs
    · subst h; simp
    · have h' : bs ≠ target := fun h1 => h h1.symm
      simp [h, h'])]
  exact sumOver_ite_eq target v

private theorem sumOverInt_add' {n : Nat} (f g : Bits n → Int) :
    sumOverInt n (fun x => f x + g x) = sumOverInt n f + sumOverInt n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumOverInt, ih]; omega

private theorem sumOverInt_congr' {n : Nat} {f g : Bits n → Int} (h : ∀ x, f x = g x) :
    sumOverInt n f = sumOverInt n g := by
  induction n with
  | zero => exact h .nil
  | succ n ih =>
    simp only [sumOverInt, ih (fun x => h (.cons false x)), ih (fun x => h (.cons true x))]

private theorem sumOverInt_zero' (m : Nat) : sumOverInt m (fun _ => 0) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [sumOverInt, ih]

private theorem sumOverInt_ite_eq {n : Nat} (target : Bits n) (v : Int) :
    sumOverInt n (fun bs => if bs = target then v else 0) = v := by
  induction target with
  | nil => simp [sumOverInt]
  | cons b rest ih =>
    cases b with
    | false =>
      simp only [sumOverInt]
      have h0 : sumOverInt _ (fun bs => if Bits.cons true bs = Bits.cons false rest then v else 0) = 0 := by
        rw [sumOverInt_congr' (g := fun _ => 0) (fun _ => by simp)]
        exact sumOverInt_zero' _
      have h1 : sumOverInt _ (fun bs => if Bits.cons false bs = Bits.cons false rest then v else 0) =
          sumOverInt _ (fun bs => if bs = rest then v else 0) := by
        apply sumOverInt_congr'; intro bs; simp
      rw [h1, h0, ih, Int.add_zero]
    | true =>
      simp only [sumOverInt]
      have h0 : sumOverInt _ (fun bs => if Bits.cons false bs = Bits.cons true rest then v else 0) = 0 := by
        rw [sumOverInt_congr' (g := fun _ => 0) (fun _ => by simp)]
        exact sumOverInt_zero' _
      have h1 : sumOverInt _ (fun bs => if Bits.cons true bs = Bits.cons true rest then v else 0) =
          sumOverInt _ (fun bs => if bs = rest then v else 0) := by
        apply sumOverInt_congr'; intro bs; simp
      rw [h0, h1, ih, Int.zero_add]

private theorem sumOverInt_ite_or_ne {n : Nat} {t₁ t₂ : Bits n} (hne : t₁ ≠ t₂)
    (g : Bits n → Int) :
    sumOverInt n (fun bs => if bs = t₁ ∨ bs = t₂ then g bs else 0) = g t₁ + g t₂ := by
  have hsplit : ∀ bs : Bits n,
      (if bs = t₁ ∨ bs = t₂ then g bs else 0) =
      (if bs = t₁ then g t₁ else 0) + (if bs = t₂ then g t₂ else 0) := by
    intro bs
    by_cases h1 : bs = t₁
    · subst h1; simp [hne]
    · by_cases h2 : bs = t₂
      · subst h2; simp [h1]
      · simp [h1, h2]
  rw [sumOverInt_congr' hsplit, sumOverInt_add', sumOverInt_ite_eq, sumOverInt_ite_eq]

private theorem sumOver_ite_or_ne {n : Nat} {t₁ t₂ : Bits n} (hne : t₁ ≠ t₂)
    (g : Bits n → Nat) :
    sumOver n (fun bs => if bs = t₁ ∨ bs = t₂ then g bs else 0) = g t₁ + g t₂ := by
  have hsplit : ∀ bs : Bits n,
      (if bs = t₁ ∨ bs = t₂ then g bs else 0) =
      (if bs = t₁ then g t₁ else 0) + (if bs = t₂ then g t₂ else 0) := by
    intro bs
    by_cases h1 : bs = t₁
    · subst h1; simp [hne]
    · by_cases h2 : bs = t₂
      · subst h2; simp [h1]
      · simp [h1, h2]
  rw [sumOver_congr hsplit, sumOver_add, sumOver_ite_eq, sumOver_ite_eq]

/-- Coherent Simon oracle `U_f : |x⟩|z⟩ ↦ |x⟩|z ⊕ f(x)⟩` on `2n = n + n` qubits. -/
def applySimonOracle {n : Nat} (f : Bits n → Bits n) (st : QState (n + n)) : QState (n + n) where
  amp := fun bs => st.amp (joinBits (xorBits (sndBits bs) (f (fstBits bs))) (fstBits bs))
  hadamards := st.hadamards

/-- Transversal Hadamard layer `H^⊗b` acting on the low `b` wires `0..b-1`
    of an `(a + b)`-qubit state (leaving the high `a` wires untouched). -/
def hadamardPrefix (a b : Nat) : List (QGate (a + b)) :=
  (List.finRange b).map (fun i => QGate.h ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_left b a)⟩)

private def liftSuccGate' {m : Nat} : QGate m → QGate (m + 1)
  | .h t => .h t.succ
  | .x t => .x t.succ
  | .cnot c t h => .cnot c.succ t.succ (fun heq => h (Fin.succ_inj.mp heq))
  | .toffoli a b t ha hb => .toffoli a.succ b.succ t.succ
      (fun heq => ha (Fin.succ_inj.mp heq)) (fun heq => hb (Fin.succ_inj.mp heq))

private theorem evalQGates_cons_eq' {m : Nat} (g : QGate m) (rest : List (QGate m)) (st : QState m) :
    evalQGates (g :: rest) st = evalQGates rest (applyQGate g st) := rfl

private theorem lift_evalQGates' {m : Nat} (gs : List (QGate m)) (st : QState (m + 1))
    (bit : Bool) (x : Bits m) :
    (evalQGates (gs.map liftSuccGate') st).amp (.cons bit x) =
    (evalQGates gs { amp := fun u => st.amp (.cons bit u), hadamards := st.hadamards }).amp x := by
  induction gs generalizing st with
  | nil => rfl
  | cons g rest ih =>
    rw [List.map_cons, evalQGates_cons_eq', evalQGates_cons_eq']
    rw [ih (applyQGate (liftSuccGate' g) st)]
    congr 1
    cases g with
    | h t => rfl
    | x t => rfl
    | cnot c t h => rfl
    | toffoli a b t ha hb => rfl

private theorem hadamardPrefix_succ (a b : Nat) :
    hadamardPrefix a (b + 1) =
      .h ⟨0, Nat.zero_lt_succ (a + b)⟩ :: (hadamardPrefix a b).map liftSuccGate' := by
  unfold hadamardPrefix
  rw [List.finRange_succ, List.map_cons, List.map_map, List.map_map]
  rfl

private theorem evalQGates_hadamardPrefix_hadamards (a b : Nat) (st : QState (a + b)) :
    (evalQGates (hadamardPrefix a b) st).hadamards = st.hadamards + b := by
  have hlen : ∀ (gs : List (QGate (a + b))) (s : QState (a + b)),
      (∀ g ∈ gs, ∃ t, g = .h t) → (evalQGates gs s).hadamards = s.hadamards + gs.length := by
    intro gs
    induction gs with
    | nil => intro s _; simp [evalQGates]
    | cons g rest ih =>
      intro s hall
      obtain ⟨t, rfl⟩ := hall g (List.mem_cons_self ..)
      rw [evalQGates_cons_eq']
      have h1 := ih (applyQGate (.h t) s) (fun x hx => hall x (List.mem_cons_of_mem _ hx))
      have h2 : (applyQGate (.h t) s).hadamards = s.hadamards + 1 := rfl
      rw [h2] at h1
      simp only [List.length_cons]
      omega
  rw [hlen (hadamardPrefix a b) st (fun g hg => by
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hg; exact ⟨_, rfl⟩)]
  simp [hadamardPrefix]

/-- Exact Walsh–Hadamard action of `hadamardPrefix a b` on the low `b` wires,
    leaving the high `a` wires `z` unchanged. -/
theorem evalQGates_hadamardPrefix_amp (a b : Nat) (st : QState (a + b))
    (z : Bits a) (y : Bits b) :
    (evalQGates (hadamardPrefix a b) st).amp (joinBits z y) =
      sumOverInt b (fun x =>
        if dotBits x y then -st.amp (joinBits z x) else st.amp (joinBits z x)) := by
  induction b with
  | zero =>
    cases y
    simp [hadamardPrefix, evalQGates, joinBits, sumOverInt, dotBits]
  | succ b ih =>
    cases y with
    | cons bit yr =>
      rw [joinBits, hadamardPrefix_succ, evalQGates_cons_eq', lift_evalQGates', ih]
      simp only [applyQGate, Bits.get, Bits.set, sumOverInt, joinBits]
      cases bit with
      | false =>
        rw [← sumOverInt_add']
        apply sumOverInt_congr'
        intro x
        cases hd : dotBits x yr <;> simp [dotBits, hd] <;> omega
      | true =>
        rw [← sumOverInt_add']
        apply sumOverInt_congr'
        intro x
        cases hd : dotBits x yr <;> simp [dotBits, hd] <;> omega

/-- 1-query quantum Simon subroutine state:
    `(H^⊗n ⊗ I) · U_f · (H^⊗n ⊗ I) |0^n⟩|0^n⟩` on `2n = n + n` qubits. -/
def simonState (n : Nat) (f : Bits n → Bits n) : QState (n + n) :=
  evalQGates (hadamardPrefix n n)
    (applySimonOracle f
      (evalQGates (hadamardPrefix n n) (basisState (zeroBits (n + n)))))

private theorem evalQGates_hadamardPrefix_zero (n : Nat) (z x : Bits n) :
    (evalQGates (hadamardPrefix n n) (basisState (zeroBits (n + n)))).amp (joinBits z x) =
      if z = zeroBits n then 1 else 0 := by
  rw [evalQGates_hadamardPrefix_amp]
  have hterm : ∀ u : Bits n,
      (if dotBits u x then -(basisState (zeroBits (n + n))).amp (joinBits z u)
       else (basisState (zeroBits (n + n))).amp (joinBits z u)) =
      if u = zeroBits n then (if z = zeroBits n then 1 else 0) else 0 := by
    intro u
    rw [← joinBits_zeroBits n n]
    simp only [basisState, joinBits_eq_iff]
    by_cases hu : u = zeroBits n
    · subst hu
      rw [dotBits_zero_left]
      by_cases hz : z = zeroBits n <;> simp [hz]
    · simp [hu]
  rw [sumOverInt_congr' hterm, sumOverInt_ite_eq]

/-- Exact dyadic amplitude and Hadamard count of the 1-query Simon state. -/
theorem simonState_amp (n : Nat) (f : Bits n → Bits n) (z y : Bits n) :
    (simonState n f).amp (joinBits z y) =
      sumOverInt n (fun x => if f x = z then (if dotBits x y then -1 else 1) else 0) ∧
    (simonState n f).hadamards = 2 * n := by
  constructor
  · unfold simonState
    rw [evalQGates_hadamardPrefix_amp]
    apply sumOverInt_congr'
    intro x
    simp only [applySimonOracle, fstBits_joinBits, sndBits_joinBits,
      evalQGates_hadamardPrefix_zero]
    by_cases hfx : f x = z
    · cases dotBits x y <;> simp [hfx, xorBits_self]
    · have hxor : xorBits z (f x) ≠ zeroBits n := fun h => hfx ((xorBits_eq_zero_iff z (f x)).mp h).symm
      cases dotBits x y <;> simp [hfx, hxor]
  · unfold simonState
    rw [evalQGates_hadamardPrefix_hadamards]
    simp only [applySimonOracle]
    rw [evalQGates_hadamardPrefix_hadamards]
    simp [basisState]
    omega

/-- Unnormalized marginal probability weight of observing input-register string `y`
    in the 1-query Simon subroutine (true probability is `simonWeight n f y / 2^(2*n)`). -/
def simonWeight (n : Nat) (f : Bits n → Bits n) (y : Bits n) : Nat :=
  sumOver n (fun z => ((simonState n f).amp (joinBits z y)).natAbs ^ 2)

/-- **Single-query Simon distribution (1-to-1 case):**
    When `f` is 1-to-1, every `y : Bits n` has exact weight `2^n`
    (i.e. probability `2^n / 2^(2*n) = 1 / 2^n`, uniform on `{0,1}^n`). -/
theorem simon_single_query_one_to_one {n : Nat} {f : Bits n → Bits n}
    (hf : IsOneToOne f) (y : Bits n) :
    simonWeight n f y = 2 ^ n := by
  unfold simonWeight
  have hpoint : ∀ z : Bits n,
      ((simonState n f).amp (joinBits z y)).natAbs ^ 2 =
      sumOver n (fun x => if f x = z then 1 else 0) := by
    intro z
    rw [(simonState_amp n f z y).1]
    by_cases hex : ∃ x0 : Bits n, f x0 = z
    · obtain ⟨x0, hx0⟩ := hex
      have huniq : ∀ x : Bits n, f x = z ↔ x = x0 := fun x =>
        ⟨fun h => hf x x0 (h.trans hx0.symm), fun h => h ▸ hx0⟩
      rw [sumOverInt_congr' (g := fun x => if x = x0 then (if dotBits x0 y then -1 else 1) else 0) (fun x => by
        by_cases hx : x = x0
        · subst hx; simp [hx0]
        · have hne : f x ≠ z := fun h => hx ((huniq x).mp h)
          simp [hx, hne])]
      rw [sumOverInt_ite_eq]
      rw [sumOver_congr (g := fun x => if x = x0 then 1 else 0) (fun x => by
        by_cases hx : x = x0
        · subst hx; simp [hx0]
        · have hne : f x ≠ z := fun h => hx ((huniq x).mp h)
          simp [hx, hne])]
      rw [sumOver_ite_eq]
      cases dotBits x0 y <;> decide
    · have hnone : ∀ x : Bits n, f x ≠ z := fun x hx => hex ⟨x, hx⟩
      rw [sumOverInt_congr' (g := fun _ => 0) (fun x => by simp [hnone x]), sumOverInt_zero']
      rw [sumOver_congr (g := fun _ => 0) (fun x => by simp [hnone x]), sumOver_zero]
      rfl
  rw [sumOver_congr hpoint, sumOver_swap]
  rw [sumOver_congr (g := fun _ => 1) (fun x => sumOver_ite_eq_symm (f x) 1)]
  rw [sumOver_const, Nat.one_mul]

/-- **Single-query Simon distribution (2-to-1 case):**
    When `f` is 2-to-1 with period `s ≠ 0`, every `y : Bits n` has:
    - weight `2 * 2^n` (probability `1 / 2^(n-1)`) when `y · s = 0`,
    - weight `0` (probability `0`) when `y · s = 1`. -/
theorem simon_single_query_two_to_one {n : Nat} {s : Bits n} {f : Bits n → Bits n}
    (hf : IsTwoToOneWithPeriod s f) (y : Bits n) :
    (dotBits y s = false → simonWeight n f y = 2 * 2 ^ n) ∧
    (dotBits y s = true → simonWeight n f y = 0) := by
  obtain ⟨hs, hper⟩ := hf
  have hpoint_ortho : ∀ (hdot : dotBits y s = false) (z : Bits n),
      ((simonState n f).amp (joinBits z y)).natAbs ^ 2 =
      2 * sumOver n (fun x => if f x = z then 1 else 0) := by
    intro hdot z
    rw [(simonState_amp n f z y).1]
    by_cases hex : ∃ x0 : Bits n, f x0 = z
    · obtain ⟨x0, hx0⟩ := hex
      have hpair : ∀ x : Bits n, f x = z ↔ (x = x0 ∨ x = xorBits x0 s) := by
        intro x
        rw [← hx0]
        constructor
        · intro h; exact (hper x0 x).mp h.symm
        · intro h; exact ((hper x0 x).mpr h).symm
      have hne : x0 ≠ xorBits x0 s := by
        intro h
        have h1 := congrArg (fun u => xorBits x0 u) h
        rw [xorBits_self, xorBits_cancel_left] at h1
        exact hs h1.symm
      rw [sumOverInt_congr' (g := fun x => if x = x0 ∨ x = xorBits x0 s then (if dotBits x y then -1 else 1) else 0) (fun x => by
        by_cases h : x = x0 ∨ x = xorBits x0 s
        · simp [h, (hpair x).mpr h]
        · have hne' : f x ≠ z := fun hx => h ((hpair x).mp hx)
          simp [h, hne'])]
      rw [sumOverInt_ite_or_ne hne]
      rw [sumOver_congr (g := fun x => if x = x0 ∨ x = xorBits x0 s then 1 else 0) (fun x => by
        by_cases h : x = x0 ∨ x = xorBits x0 s
        · simp [h, (hpair x).mpr h]
        · have hne' : f x ≠ z := fun hx => h ((hpair x).mp hx)
          simp [h, hne'])]
      rw [sumOver_ite_or_ne hne]
      rw [dotBits_xor_left, dotBits_comm s y, hdot]
      cases dotBits x0 y <;> decide
    · have hnone : ∀ x : Bits n, f x ≠ z := fun x hx => hex ⟨x, hx⟩
      rw [sumOverInt_congr' (g := fun _ => 0) (fun x => by simp [hnone x]), sumOverInt_zero']
      rw [sumOver_congr (g := fun _ => 0) (fun x => by simp [hnone x]), sumOver_zero]
      rfl
  constructor
  · intro hdot
    unfold simonWeight
    rw [sumOver_congr (hpoint_ortho hdot), sumOver_mul_left, sumOver_swap]
    rw [sumOver_congr (g := fun _ => 1) (fun x => sumOver_ite_eq_symm (f x) 1)]
    rw [sumOver_const, Nat.one_mul]
  · intro hdot
    unfold simonWeight
    have hzero : ∀ z : Bits n, ((simonState n f).amp (joinBits z y)).natAbs ^ 2 = 0 := by
      intro z
      rw [(simonState_amp n f z y).1]
      by_cases hex : ∃ x0 : Bits n, f x0 = z
      · obtain ⟨x0, hx0⟩ := hex
        have hpair : ∀ x : Bits n, f x = z ↔ (x = x0 ∨ x = xorBits x0 s) := by
          intro x
          rw [← hx0]
          exact ⟨fun h => (hper x0 x).mp h.symm, fun h => ((hper x0 x).mpr h).symm⟩
        have hne : x0 ≠ xorBits x0 s := by
          intro h
          have h1 := congrArg (fun u => xorBits x0 u) h
          rw [xorBits_self, xorBits_cancel_left] at h1
          exact hs h1.symm
        rw [sumOverInt_congr' (g := fun x => if x = x0 ∨ x = xorBits x0 s then (if dotBits x y then -1 else 1) else 0) (fun x => by
          by_cases h : x = x0 ∨ x = xorBits x0 s
          · simp [h, (hpair x).mpr h]
          · have hne' : f x ≠ z := fun hx => h ((hpair x).mp hx)
            simp [h, hne'])]
        rw [sumOverInt_ite_or_ne hne]
        rw [dotBits_xor_left, dotBits_comm s y, hdot]
        cases dotBits x0 y <;> decide
      · have hnone : ∀ x : Bits n, f x ≠ z := fun x hx => hex ⟨x, hx⟩
        rw [sumOverInt_congr' (g := fun _ => 0) (fun x => by simp [hnone x]), sumOverInt_zero']
        rfl
    rw [sumOver_congr hzero, sumOver_zero]

/-! ## Section 3: O(n)-Query Bounded-Error Quantum Decision & Period Recovery -/

/-- Exact character-sum orthogonality: `∑_y (-1)^{y · v} = 0` whenever `v ≠ 0^n`. -/
theorem sumOverInt_dotBits_nonzero {n : Nat} {v : Bits n} (hv : v ≠ zeroBits n) :
    sumOverInt n (fun y => if dotBits y v then (-1 : Int) else 1) = 0 := by
  induction v with
  | nil => exact absurd rfl hv
  | cons b vr ih =>
    cases b with
    | true =>
      simp only [sumOverInt, dotBits]
      rw [← sumOverInt_add']
      rw [sumOverInt_congr' (g := fun _ => 0) (fun yr => by cases dotBits yr vr <;> simp)]
      exact sumOverInt_zero' _
    | false =>
      have hvr : vr ≠ zeroBits _ := fun h => hv (by rw [h]; rfl)
      simp only [sumOverInt, dotBits]
      have hsim : ∀ yr : Bits _,
          (if (false && false) ^^ dotBits yr vr then (-1 : Int) else 1) =
          (if dotBits yr vr then (-1 : Int) else 1) := fun _ => by simp
      have hsim2 : ∀ yr : Bits _,
          (if (true && false) ^^ dotBits yr vr then (-1 : Int) else 1) =
          (if dotBits yr vr then (-1 : Int) else 1) := fun _ => by simp
      rw [sumOverInt_congr' hsim, sumOverInt_congr' hsim2, ih hvr]
      rfl

private theorem sumOver_to_sumOverInt {n : Nat} (g : Bits n → Nat) :
    (sumOver n g : Int) = sumOverInt n (fun x => (g x : Int)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumOver, sumOverInt, ih]

private theorem sumOverInt_const_one (n : Nat) :
    sumOverInt n (fun _ => (1 : Int)) = (2 ^ n : Nat) := by
  have h : sumOverInt n (fun _ => ((1 : Nat) : Int)) = (sumOver n (fun _ => 1) : Int) :=
    (sumOver_to_sumOverInt (fun _ => 1)).symm
  rw [sumOver_const, Nat.one_mul] at h
  exact h

/-- Half of `{0,1}^n` is orthogonal to any nonzero `v`:
    `2 * #{y | y · v = 0} = 2^n`. -/
theorem two_mul_count_ortho {n : Nat} {v : Bits n} (hv : v ≠ zeroBits n) :
    2 * sumOver n (fun y => if dotBits y v then 0 else 1) = 2 ^ n := by
  have hint : ((2 * sumOver n (fun y => if dotBits y v then 0 else 1) : Nat) : Int) =
      ((2 ^ n : Nat) : Int) := by
    rw [Int.natCast_mul, sumOver_to_sumOverInt]; change 2 * _ = _
    have hpt : ∀ y : Bits n,
        2 * ((if dotBits y v then (0 : Nat) else 1 : Nat) : Int) =
        1 + (if dotBits y v then (-1 : Int) else 1) := by
      intro y; cases dotBits y v <;> decide
    have hmul : ∀ (k : Nat) (g : Bits k → Int),
        2 * sumOverInt k g = sumOverInt k (fun y => 2 * g y) := by
      intro k g
      induction k with
      | zero => rfl
      | succ k ih => simp only [sumOverInt, Int.mul_add, ih]
    rw [hmul, sumOverInt_congr' hpt, sumOverInt_add', sumOverInt_const_one,
      sumOverInt_dotBits_nonzero hv, Int.add_zero]
  exact Int.ofNat.inj hint

/-- One quarter of `{0,1}^n` is orthogonal to any two distinct nonzero vectors `s, v`:
    `4 * #{y | y · s = 0 ∧ y · v = 0} = 2^n`. -/
theorem four_mul_count_ortho_two {n : Nat} {s v : Bits n}
    (hs : s ≠ zeroBits n) (hv : v ≠ zeroBits n) (hne : v ≠ s) :
    4 * sumOver n (fun y => if !dotBits y s && !dotBits y v then 1 else 0) = 2 ^ n := by
  have hsv : xorBits s v ≠ zeroBits n := by
    intro h
    exact hne ((xorBits_eq_zero_iff s v).mp h).symm
  have hint : ((4 * sumOver n (fun y => if !dotBits y s && !dotBits y v then 1 else 0) : Nat) : Int) =
      ((2 ^ n : Nat) : Int) := by
    rw [Int.natCast_mul, sumOver_to_sumOverInt]; change 4 * _ = _
    have hmul4 : ∀ (k : Nat) (g : Bits k → Int),
        4 * sumOverInt k g = sumOverInt k (fun y => 4 * g y) := by
      intro k g
      induction k with
      | zero => rfl
      | succ k ih => simp only [sumOverInt, Int.mul_add, ih]
    have hpt : ∀ y : Bits n,
        4 * ((if !dotBits y s && !dotBits y v then (1 : Nat) else 0 : Nat) : Int) =
        ((1 + (if dotBits y s then (-1 : Int) else 1)) +
         ((if dotBits y v then (-1 : Int) else 1) +
          (if dotBits y (xorBits s v) then (-1 : Int) else 1))) := by
      intro y
      rw [dotBits_xor_right]
      cases dotBits y s <;> cases dotBits y v <;> decide
    rw [hmul4, sumOverInt_congr' hpt]
    rw [sumOverInt_add', sumOverInt_add', sumOverInt_add']
    rw [sumOverInt_const_one, sumOverInt_dotBits_nonzero hs,
      sumOverInt_dotBits_nonzero hv, sumOverInt_dotBits_nonzero hsv]
    omega
  exact Int.ofNat.inj hint

/-- Exact total weight of the single-query Simon distribution for any Simon oracle. -/
theorem simonWeight_total_one_to_one {n : Nat} {f : Bits n → Bits n} (hf : IsOneToOne f) :
    sumOver n (simonWeight n f) = 2 ^ (2 * n) := by
  rw [sumOver_congr (fun y => simon_single_query_one_to_one hf y), sumOver_const]
  rw [← Nat.pow_add, Nat.two_mul]

theorem simonWeight_total_two_to_one {n : Nat} {s : Bits n} {f : Bits n → Bits n}
    (hf : IsTwoToOneWithPeriod s f) :
    sumOver n (simonWeight n f) = 2 ^ (2 * n) := by
  have hpt : ∀ y : Bits n,
      simonWeight n f y = (2 ^ n) * (2 * (if dotBits y s then 0 else 1)) := by
    intro y
    cases hd : dotBits y s with
    | false =>
      rw [(simon_single_query_two_to_one hf y).1 hd]
      simp [Nat.mul_comm]
    | true =>
      rw [(simon_single_query_two_to_one hf y).2 hd]
      simp
  rw [sumOver_congr hpt, sumOver_mul_left, sumOver_mul_left,
    two_mul_count_ortho hf.1, ← Nat.pow_add, Nat.two_mul]

/-- `m` independent sample vectors `y_1, ..., y_m ∈ {0,1}^n` from `m` runs of the
    1-query Simon subroutine (total quantum query complexity: `m`). -/
inductive Samples (n : Nat) : Nat → Type where
  | nil : Samples n 0
  | cons : Bits n → Samples n m → Samples n (m + 1)

/-- Exact sum over all `(2^n)^m` sample tuples in `Samples n m`. -/
def sumOverSamples (n : Nat) : (m : Nat) → (Samples n m → Nat) → Nat
  | 0, g => g .nil
  | m + 1, g => sumOver n (fun y => sumOverSamples n m (fun rest => g (.cons y rest)))

private theorem sumOverSamples_congr {n m : Nat} {f g : Samples n m → Nat}
    (h : ∀ ys, f ys = g ys) :
    sumOverSamples n m f = sumOverSamples n m g := by
  induction m with
  | zero => exact h .nil
  | succ m ih =>
    simp only [sumOverSamples]
    apply sumOver_congr
    intro y
    exact ih (fun rest => h (.cons y rest))

private theorem sumOverSamples_le {n m : Nat} {f g : Samples n m → Nat}
    (h : ∀ ys, f ys ≤ g ys) :
    sumOverSamples n m f ≤ sumOverSamples n m g := by
  induction m with
  | zero => exact h .nil
  | succ m ih =>
    simp only [sumOverSamples]
    apply sumOver_le
    intro y
    exact ih (fun rest => h (.cons y rest))

private theorem sumOverSamples_add {n m : Nat} (f g : Samples n m → Nat) :
    sumOverSamples n m (fun ys => f ys + g ys) =
    sumOverSamples n m f + sumOverSamples n m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumOverSamples, ih, sumOver_add]

private theorem sumOverSamples_mul_left {n m : Nat} (c : Nat) (g : Samples n m → Nat) :
    sumOverSamples n m (fun ys => c * g ys) = c * sumOverSamples n m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumOverSamples, ih, sumOver_mul_left]

private theorem sumOverSamples_swap_bits {n m : Nat} (g : Bits n → Samples n m → Nat) :
    sumOverSamples n m (fun ys => sumOver n (fun v => g v ys)) =
    sumOver n (fun v => sumOverSamples n m (fun ys => g v ys)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumOverSamples]
    rw [sumOver_congr (fun y => ih (fun v rest => g v (.cons y rest)))]
    exact sumOver_swap (fun y v => sumOverSamples n m (fun rest => g v (.cons y rest)))

/-- Unnormalized product probability weight of `m` independent Simon samples
    (denominator is `(2^(2*n))^m`). -/
def simonSampleWeight {n : Nat} (f : Bits n → Bits n) : {m : Nat} → Samples n m → Nat
  | 0, .nil => 1
  | _ + 1, .cons y rest => simonWeight n f y * simonSampleWeight f rest

/-- Check whether `v` is orthogonal mod 2 to all `m` samples. -/
def allOrtho {n : Nat} (v : Bits n) : {m : Nat} → Samples n m → Bool
  | 0, .nil => true
  | _ + 1, .cons y rest => !(dotBits y v) && allOrtho v rest

/-- Total weight of all `m`-sample outcomes equals `(sumOver n (simonWeight n f))^m`. -/
theorem sumOverSamples_simonSampleWeight {n : Nat} (f : Bits n → Bits n) (m : Nat) :
    sumOverSamples n m (simonSampleWeight f) = (sumOver n (simonWeight n f)) ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumOverSamples, simonSampleWeight]
    rw [sumOver_congr (fun y => by rw [sumOverSamples_mul_left, ih])]
    have hmul_r : ∀ (k : Nat) (g : Bits k → Nat) (c : Nat),
        sumOver k (fun y => g y * c) = sumOver k g * c := by
      intro k g c
      rw [sumOver_congr (fun y => Nat.mul_comm (g y) c), sumOver_mul_left, Nat.mul_comm]
    rw [hmul_r, Nat.pow_succ, Nat.mul_comm]

/-- Factorization of the weight of samples all orthogonal to `v`. -/
theorem sumOverSamples_allOrtho {n : Nat} (f : Bits n → Bits n) (v : Bits n) (m : Nat) :
    sumOverSamples n m (fun ys => if allOrtho v ys then simonSampleWeight f ys else 0) =
      (sumOver n (fun y => if dotBits y v then 0 else simonWeight n f y)) ^ m := by
  induction m with
  | zero => simp [sumOverSamples, allOrtho, simonSampleWeight]
  | succ m ih =>
    simp only [sumOverSamples, allOrtho, simonSampleWeight]
    have hstep : ∀ y : Bits n,
        sumOverSamples n m (fun rest =>
          if (!dotBits y v && allOrtho v rest) = true then
            simonWeight n f y * simonSampleWeight f rest
          else 0) =
        (if dotBits y v then 0 else simonWeight n f y) *
          (sumOver n (fun y' => if dotBits y' v then 0 else simonWeight n f y')) ^ m := by
      intro y
      cases hdy : dotBits y v with
      | true =>
        simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul]
        have hz : ∀ (k : Nat), sumOverSamples n k (fun _ => 0) = 0 := by
          intro k; induction k with
          | zero => rfl
          | succ k ihk => simp [sumOverSamples, ihk, sumOver_zero]
        exact hz m
      | false =>
        simp only [Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
        rw [← ih, ← sumOverSamples_mul_left]
        apply sumOverSamples_congr
        intro rest
        cases allOrtho v rest <;> simp
    rw [sumOver_congr hstep]
    have hmul_r : ∀ (k : Nat) (g : Bits k → Nat) (c : Nat),
        sumOver k (fun y => g y * c) = sumOver k g * c := by
      intro k g c
      rw [sumOver_congr (fun y => Nat.mul_comm (g y) c), sumOver_mul_left, Nat.mul_comm]
    rw [hmul_r, Nat.pow_succ, Nat.mul_comm]

private theorem mem_allBits {n : Nat} (x : Bits n) : x ∈ allBits n := by
  induction x with
  | nil => simp [allBits]
  | cons b rest ih =>
    cases b <;> simp [allBits, ih]

/-- Computable classical post-processing for Simon's decision problem:
    accept ("2-to-1") iff there exists a nonzero vector orthogonal to all `m` samples. -/
def simonDecide {n m : Nat} (ys : Samples n m) : Bool :=
  (allBits n).any (fun v => decide (v ≠ zeroBits n) && allOrtho v ys)

theorem simonDecide_eq_true_iff {n m : Nat} (ys : Samples n m) :
    simonDecide ys = true ↔ ∃ v : Bits n, v ≠ zeroBits n ∧ allOrtho v ys = true := by
  unfold simonDecide
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨v, _, hne, ho⟩; exact ⟨v, hne, ho⟩
  · rintro ⟨v, hne, ho⟩; exact ⟨v, mem_allBits v, hne, ho⟩

/-- Computable classical post-processing for Simon's period recovery:
    returns `some s` when `s` is the unique nonzero vector orthogonal to all `m` samples. -/
def simonRecoverPeriod {n m : Nat} (ys : Samples n m) : Option (Bits n) :=
  match (allBits n).filter (fun v => decide (v ≠ zeroBits n) && allOrtho v ys) with
  | [s] => some s
  | _ => none

private theorem allBits_nodup (n : Nat) : (allBits n).Nodup := by
  induction n with
  | zero => simp [allBits]
  | succ n ih =>
    simp only [allBits, List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · exact List.Pairwise.map (Bits.cons false) (fun a b h heq => h (by injection heq)) ih
    · exact List.Pairwise.map (Bits.cons true) (fun a b h heq => h (by injection heq)) ih
    · intro a ha b hb hab
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
      exact Bool.false_ne_true (by injection hab)

theorem simonRecoverPeriod_eq_some_iff {n m : Nat} (ys : Samples n m) (s : Bits n) :
    simonRecoverPeriod ys = some s ↔
      s ≠ zeroBits n ∧ allOrtho s ys = true ∧
      ∀ v : Bits n, v ≠ zeroBits n → allOrtho v ys = true → v = s := by
  unfold simonRecoverPeriod
  let filt := (allBits n).filter (fun v => decide (v ≠ zeroBits n) && allOrtho v ys)
  have hfilt : filt = (allBits n).filter (fun v => decide (v ≠ zeroBits n) && allOrtho v ys) := rfl
  rw [← hfilt]
  have hmem : ∀ v, v ∈ filt ↔ v ≠ zeroBits n ∧ allOrtho v ys = true := by
    intro v
    simp [hfilt, List.mem_filter, mem_allBits]
  have hnd : filt.Nodup := (allBits_nodup n).filter _
  constructor
  · intro h
    cases hcase : filt with
    | nil => rw [hcase] at h; cases h
    | cons a rest =>
      cases rest with
      | nil =>
        rw [hcase] at h
        injection h with has
        subst has
        have ha : a ∈ filt := by rw [hcase]; exact List.mem_cons_self ..
        obtain ⟨hne, ho⟩ := (hmem a).mp ha
        refine ⟨hne, ho, fun v hv hvo => ?_⟩
        have hvmem : v ∈ filt := (hmem v).mpr ⟨hv, hvo⟩
        rw [hcase] at hvmem
        exact List.mem_singleton.mp hvmem
      | cons b rest' => rw [hcase] at h; cases h
  · rintro ⟨hsne, hso, huniq⟩
    have hsmem : s ∈ filt := (hmem s).mpr ⟨hsne, hso⟩
    cases hcase : filt with
    | nil => rw [hcase] at hsmem; cases hsmem
    | cons a rest =>
      have hamem : a ∈ filt := by rw [hcase]; exact List.mem_cons_self ..
      obtain ⟨hane, hao⟩ := (hmem a).mp hamem
      have has : a = s := huniq a hane hao
      subst has
      cases rest with
      | nil => rfl
      | cons b rest' =>
        have hbmem : b ∈ filt := by
          rw [hcase]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        obtain ⟨hbne, hbo⟩ := (hmem b).mp hbmem
        have hbs : b = a := huniq b hbne hbo
        rw [hcase] at hnd
        have hnot : a ∉ b :: rest' := (List.nodup_cons.mp hnd).1
        exact absurd (hbs ▸ List.mem_cons_self ..) hnot

/-- Acceptance weight of the `m`-query Simon quantum decision algorithm
    (denominator is `(2^(2*n))^m`). -/
def simonQuantumAcceptWeight {n : Nat} (f : Bits n → Bits n) (m : Nat) : Nat :=
  sumOverSamples n m (fun ys => if simonDecide ys then simonSampleWeight f ys else 0)

/-- Period-recovery success weight of the `m`-query Simon quantum algorithm
    (denominator is `(2^(2*n))^m`). -/
def simonQuantumRecoveryWeight {n : Nat} (f : Bits n → Bits n) (s : Bits n) (m : Nat) : Nat :=
  sumOverSamples n m (fun ys =>
    if simonRecoverPeriod ys = some s then simonSampleWeight f ys else 0)

/-- **O(n)-Query Quantum Simon Decision (2-to-1 case, exact one-sided error):**
    For any `m` queries and any 2-to-1 oracle with period `s ≠ 0`,
    the algorithm accepts with probability `1` (weight `= (2^(2*n))^m`). -/
private theorem allOrtho_of_weight_pos {n : Nat} {s : Bits n} {f : Bits n → Bits n}
    (hf : IsTwoToOneWithPeriod s f) :
    ∀ {m : Nat} (ys : Samples n m), simonSampleWeight f ys ≠ 0 → allOrtho s ys = true
  | 0, .nil, _ => rfl
  | _ + 1, .cons y rest, hpos => by
    simp only [simonSampleWeight] at hpos
    have hy : simonWeight n f y ≠ 0 := fun h => hpos (by rw [h, Nat.zero_mul])
    have hr : simonSampleWeight f rest ≠ 0 := fun h => hpos (by rw [h, Nat.mul_zero])
    have hd : dotBits y s = false := by
      cases h : dotBits y s
      · rfl
      · exact absurd ((simon_single_query_two_to_one hf y).2 h) hy
    simp [allOrtho, hd, allOrtho_of_weight_pos hf rest hr]

theorem simon_quantum_decision_two_to_one {n : Nat} {s : Bits n} {f : Bits n → Bits n}
    (hf : IsTwoToOneWithPeriod s f) (m : Nat) :
    simonQuantumAcceptWeight f m = (2 ^ (2 * n)) ^ m := by
  unfold simonQuantumAcceptWeight
  have hpoint : ∀ ys : Samples n m,
      (if simonDecide ys then simonSampleWeight f ys else 0) = simonSampleWeight f ys := by
    intro ys
    by_cases hpos : simonSampleWeight f ys = 0
    · simp [hpos]
    · have hortho : allOrtho s ys = true := by
        induction ys with
        | nil => rfl
        | cons y rest ih =>
          simp only [simonSampleWeight] at hpos
          have hy : simonWeight n f y ≠ 0 := fun h => hpos (by rw [h, Nat.zero_mul])
          have hr : simonSampleWeight f rest ≠ 0 := fun h => hpos (by rw [h, Nat.mul_zero])
          have hd : dotBits y s = false := by
            cases h : dotBits y s
            · rfl
            · exact absurd ((simon_single_query_two_to_one hf y).2 h) hy
          simp [allOrtho, hd, ih hr]
      have hdec : simonDecide ys = true :=
        (simonDecide_eq_true_iff ys).mpr ⟨s, hf.1, hortho⟩
      simp [hdec]
  rw [sumOverSamples_congr hpoint, sumOverSamples_simonSampleWeight,
    simonWeight_total_two_to_one hf]

/-- **O(n)-Query Quantum Simon Decision (1-to-1 case, bounded error ≤ 1/4):**
    With `m = n + 2` quantum queries on any 1-to-1 oracle, the false-positive
    acceptance probability is `< 1/4` (hence rejection probability `> 3/4 ≥ 2/3`). -/
theorem simon_quantum_decision_one_to_one {n : Nat} {f : Bits n → Bits n}
    (hf : IsOneToOne f) :
    4 * simonQuantumAcceptWeight f (n + 2) ≤ (2 ^ (2 * n)) ^ (n + 2) ∧
    3 * simonQuantumAcceptWeight f (n + 2) ≤ (2 ^ (2 * n)) ^ (n + 2) := by
  have hub_gen : ∀ m : Nat,
      2 ^ m * simonQuantumAcceptWeight f m ≤ (2 ^ n - 1) * (2 ^ (2 * n)) ^ m := by
    intro m
    unfold simonQuantumAcceptWeight
    have hpt : ∀ ys : Samples n m,
        (if simonDecide ys then simonSampleWeight f ys else 0) ≤
        sumOver n (fun v =>
          if v ≠ zeroBits n ∧ allOrtho v ys = true then simonSampleWeight f ys else 0) := by
      intro ys
      by_cases hdec : simonDecide ys = true
      · simp only [hdec, ↓reduceIte]
        obtain ⟨v0, hv0ne, hv0o⟩ := (simonDecide_eq_true_iff ys).mp hdec
        calc simonSampleWeight f ys
            = sumOver n (fun v => if v = v0 then simonSampleWeight f ys else 0) :=
              (sumOver_ite_eq v0 _).symm
          _ ≤ sumOver n (fun v =>
                if v ≠ zeroBits n ∧ allOrtho v ys = true then simonSampleWeight f ys else 0) := by
              apply sumOver_le; intro v
              by_cases hv : v = v0
              · subst hv; simp [hv0ne, hv0o]
              · simp [hv]
      · simp [hdec]
    have h1 : simonQuantumAcceptWeight f m ≤
        sumOver n (fun v =>
          if v = zeroBits n then 0
          else sumOverSamples n m (fun ys => if allOrtho v ys then simonSampleWeight f ys else 0)) := by
      calc simonQuantumAcceptWeight f m
          ≤ sumOverSamples n m (fun ys => sumOver n (fun v =>
              if v ≠ zeroBits n ∧ allOrtho v ys = true then simonSampleWeight f ys else 0)) :=
            sumOverSamples_le hpt
        _ = sumOver n (fun v => sumOverSamples n m (fun ys =>
              if v ≠ zeroBits n ∧ allOrtho v ys = true then simonSampleWeight f ys else 0)) :=
            sumOverSamples_swap_bits _
        _ = sumOver n (fun v =>
              if v = zeroBits n then 0
              else sumOverSamples n m (fun ys => if allOrtho v ys then simonSampleWeight f ys else 0)) := by
            apply sumOver_congr; intro v
            by_cases hv : v = zeroBits n
            · subst hv
              simp only [↓reduceIte, ne_eq, not_true_eq_false, false_and]
              have hz : ∀ k, sumOverSamples n k (fun _ => 0) = 0 := by
                intro k; induction k with
                | zero => rfl
                | succ k ihk => simp [sumOverSamples, ihk, sumOver_zero]
              exact hz m
            · simp only [hv, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
    have hterm : ∀ v : Bits n,
        2 ^ m * (if v = zeroBits n then 0
          else sumOverSamples n m (fun ys => if allOrtho v ys then simonSampleWeight f ys else 0)) =
        if v = zeroBits n then 0 else (2 ^ (2 * n)) ^ m := by
      intro v
      by_cases hv : v = zeroBits n
      · simp [hv]
      · simp only [hv, ↓reduceIte]
        rw [sumOverSamples_allOrtho, ← Nat.mul_pow]
        congr 1
        rw [← sumOver_mul_left]
        rw [sumOver_congr (g := fun y => 2 ^ n * (2 * (if dotBits y v then 0 else 1))) (fun y => by
          rw [simon_single_query_one_to_one hf y]
          cases dotBits y v <;> simp [Nat.mul_comm])]
        rw [sumOver_mul_left, sumOver_mul_left, two_mul_count_ortho hv, ← Nat.pow_add, Nat.two_mul]
    have hsum_nz : sumOver n (fun v => if v = zeroBits n then 0 else (2 ^ (2 * n)) ^ m) =
        (2 ^ n - 1) * (2 ^ (2 * n)) ^ m := by
      have hadd := sumOver_add
        (fun v : Bits n => if v = zeroBits n then (2 ^ (2 * n)) ^ m else 0)
        (fun v : Bits n => if v = zeroBits n then 0 else (2 ^ (2 * n)) ^ m)
      have htot : sumOver n (fun v : Bits n =>
          (if v = zeroBits n then (2 ^ (2 * n)) ^ m else 0) +
          (if v = zeroBits n then 0 else (2 ^ (2 * n)) ^ m)) =
          2 ^ n * (2 ^ (2 * n)) ^ m := by
        rw [sumOver_congr (g := fun _ => (2 ^ (2 * n)) ^ m) (fun v => by by_cases hv : v = zeroBits n <;> simp [hv])]
        rw [sumOver_const, Nat.mul_comm]
      rw [htot, sumOver_ite_eq] at hadd
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      have hsub : (2 ^ n - 1) * (2 ^ (2 * n)) ^ m + (2 ^ (2 * n)) ^ m =
          2 ^ n * (2 ^ (2 * n)) ^ m := by
        rw [Nat.sub_mul, Nat.one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hpos)]
      omega
    calc 2 ^ m * simonQuantumAcceptWeight f m
        ≤ 2 ^ m * sumOver n (fun v =>
            if v = zeroBits n then 0
            else sumOverSamples n m (fun ys => if allOrtho v ys then simonSampleWeight f ys else 0)) :=
          Nat.mul_le_mul_left _ h1
      _ = sumOver n (fun v =>
            2 ^ m * (if v = zeroBits n then 0
              else sumOverSamples n m (fun ys => if allOrtho v ys then simonSampleWeight f ys else 0))) :=
          (sumOver_mul_left _ _).symm
      _ = sumOver n (fun v => if v = zeroBits n then 0 else (2 ^ (2 * n)) ^ m) :=
          sumOver_congr hterm
      _ = (2 ^ n - 1) * (2 ^ (2 * n)) ^ m := hsum_nz
  have hbound := hub_gen (n + 2)
  have hpow : 2 ^ (n + 2) = 2 ^ n * 4 := by rw [Nat.pow_add]
  rw [hpow, Nat.mul_assoc] at hbound
  have h4 : 2 ^ n * (4 * simonQuantumAcceptWeight f (n + 2)) ≤
      2 ^ n * (2 ^ (2 * n)) ^ (n + 2) := by
    calc 2 ^ n * (4 * simonQuantumAcceptWeight f (n + 2))
        ≤ (2 ^ n - 1) * (2 ^ (2 * n)) ^ (n + 2) := hbound
      _ ≤ 2 ^ n * (2 ^ (2 * n)) ^ (n + 2) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have h4' := Nat.le_of_mul_le_mul_left h4 (Nat.two_pow_pos n)
  exact ⟨h4', by omega⟩

/-- **O(n)-Query Quantum Simon Period Recovery (bounded error ≤ 1/4):**
    With `m = n + 2` quantum queries on any 2-to-1 oracle with period `s ≠ 0`,
    `simonRecoverPeriod` outputs `some s` with probability `≥ 3/4 > 2/3`. -/
theorem simon_quantum_period_recovery {n : Nat} {s : Bits n} {f : Bits n → Bits n}
    (hf : IsTwoToOneWithPeriod s f) :
    4 * simonQuantumRecoveryWeight f s (n + 2) ≥ 3 * (2 ^ (2 * n)) ^ (n + 2) ∧
    3 * simonQuantumRecoveryWeight f s (n + 2) ≥ 2 * (2 ^ (2 * n)) ^ (n + 2) := by
  set m := n + 2
  let failW := sumOverSamples n m (fun ys =>
    if simonRecoverPeriod ys = some s then 0 else simonSampleWeight f ys)
  have hfailW : failW = sumOverSamples n m (fun ys =>
    if simonRecoverPeriod ys = some s then 0 else simonSampleWeight f ys) := rfl
  have htot : simonQuantumRecoveryWeight f s m + failW = (2 ^ (2 * n)) ^ m := by
    unfold simonQuantumRecoveryWeight
    rw [hfailW, ← sumOverSamples_add]
    rw [sumOverSamples_congr (g := simonSampleWeight f) (fun ys => by
      by_cases h : simonRecoverPeriod ys = some s <;> simp [h])]
    rw [sumOverSamples_simonSampleWeight, simonWeight_total_two_to_one hf]
  have hfail_le : 2 ^ m * failW ≤ (2 ^ n - 2) * (2 ^ (2 * n)) ^ m := by
    have hpt : ∀ ys : Samples n m,
        (if simonRecoverPeriod ys = some s then 0 else simonSampleWeight f ys) ≤
        sumOver n (fun v =>
          if v ≠ zeroBits n ∧ v ≠ s ∧ allOrtho v ys = true then simonSampleWeight f ys else 0) := by
      intro ys
      by_cases hrec : simonRecoverPeriod ys = some s
      · simp [hrec]
      · simp only [hrec, ↓reduceIte]
        by_cases hpos : simonSampleWeight f ys = 0
        · simp [hpos]
        · have hortho_s : allOrtho s ys = true := allOrtho_of_weight_pos hf ys hpos
          have hex : ∃ v0 : Bits n, v0 ≠ zeroBits n ∧ v0 ≠ s ∧ allOrtho v0 ys = true := by
            by_contra hall
            have huniq : ∀ v : Bits n, v ≠ zeroBits n → allOrtho v ys = true → v = s := by
              intro v hv hvo
              by_contra hvs
              exact hall ⟨v, hv, hvs, hvo⟩
            exact hrec ((simonRecoverPeriod_eq_some_iff ys s).mpr ⟨hf.1, hortho_s, huniq⟩)
          obtain ⟨v0, hv0z, hv0s, hv0o⟩ := hex
          calc simonSampleWeight f ys
              = sumOver n (fun v => if v = v0 then simonSampleWeight f ys else 0) :=
                (sumOver_ite_eq v0 _).symm
            _ ≤ sumOver n (fun v =>
                  if v ≠ zeroBits n ∧ v ≠ s ∧ allOrtho v ys = true then simonSampleWeight f ys else 0) := by
                apply sumOver_le; intro v
                by_cases hv : v = v0
                · subst hv; simp [hv0z, hv0s, hv0o]
                · simp [hv]
    have h1 : failW ≤ sumOver n (fun v =>
        if v = zeroBits n ∨ v = s then 0
        else sumOverSamples n m (fun ys => if allOrtho v ys then simonSampleWeight f ys else 0)) := by
      calc failW
          ≤ sumOverSamples n m (fun ys => sumOver n (fun v =>
              if v ≠ zeroBits n ∧ v ≠ s ∧ allOrtho v ys = true then simonSampleWeight f ys else 0)) :=
            sumOverSamples_le hpt
        _ = sumOver n (fun v => sumOverSamples n m (fun ys =>
              if v ≠ zeroBits n ∧ v ≠ s ∧ allOrtho v ys = true then simonSampleWeight f ys else 0)) :=
            sumOverSamples_swap_bits _
        _ = sumOver n (fun v =>
              if v = zeroBits n ∨ v = s then 0
              else sumOverSamples n m (fun ys => if allOrtho v ys then simonSampleWeight f ys else 0)) := by
            apply sumOver_congr; intro v
            by_cases hv : v = zeroBits n ∨ v = s
            · simp only [hv, ↓reduceIte]
              have hcond : ∀ ys : Samples n m, ¬(v ≠ zeroBits n ∧ v ≠ s ∧ allOrtho v ys = true) := by
                intro ys ⟨h1', h2', _⟩; rcases hv with rfl | rfl <;> contradiction
              rw [sumOverSamples_congr (g := fun _ => 0) (fun ys => by simp [hcond ys])]
              have hz : ∀ k, sumOverSamples n k (fun _ => 0) = 0 := by
                intro k; induction k with
                | zero => rfl
                | succ k ihk => simp [sumOverSamples, ihk, sumOver_zero]
              exact hz m
            · have hv1 : v ≠ zeroBits n := fun h => hv (Or.inl h)
              have hv2 : v ≠ s := fun h => hv (Or.inr h)
              simp [hv1, hv2]
    have hterm : ∀ v : Bits n,
        2 ^ m * (if v = zeroBits n ∨ v = s then 0
          else sumOverSamples n m (fun ys => if allOrtho v ys then simonSampleWeight f ys else 0)) =
        if v = zeroBits n ∨ v = s then 0 else (2 ^ (2 * n)) ^ m := by
      intro v
      by_cases hv : v = zeroBits n ∨ v = s
      · simp [hv]
      · have hv1 : v ≠ zeroBits n := fun h => hv (Or.inl h)
        have hv2 : v ≠ s := fun h => hv (Or.inr h)
        simp only [hv, ↓reduceIte]
        rw [sumOverSamples_allOrtho, ← Nat.mul_pow]
        congr 1
        rw [← sumOver_mul_left]
        have hinner : ∀ y : Bits n,
            2 * (if dotBits y v then 0 else simonWeight n f y) =
            2 ^ n * (4 * (if !dotBits y s && !dotBits y v then 1 else 0)) := by
          intro y
          cases hdv : dotBits y v <;> cases hds : dotBits y s
          · rw [(simon_single_query_two_to_one hf y).1 hds]; simp; omega
          · rw [(simon_single_query_two_to_one hf y).2 hds]; simp
          · simp
          · simp
        rw [sumOver_congr hinner, sumOver_mul_left,
          sumOver_mul_left, four_mul_count_ortho_two hf.1 hv1 hv2, ← Nat.pow_add, Nat.two_mul]
    have hsum_nz : sumOver n (fun v => if v = zeroBits n ∨ v = s then 0 else (2 ^ (2 * n)) ^ m) =
        (2 ^ n - 2) * (2 ^ (2 * n)) ^ m := by
      have hadd := sumOver_add
        (fun v : Bits n => if v = zeroBits n ∨ v = s then (2 ^ (2 * n)) ^ m else 0)
        (fun v : Bits n => if v = zeroBits n ∨ v = s then 0 else (2 ^ (2 * n)) ^ m)
      have htot' : sumOver n (fun v : Bits n =>
          (if v = zeroBits n ∨ v = s then (2 ^ (2 * n)) ^ m else 0) +
          (if v = zeroBits n ∨ v = s then 0 else (2 ^ (2 * n)) ^ m)) =
          2 ^ n * (2 ^ (2 * n)) ^ m := by
        rw [sumOver_congr (g := fun _ => (2 ^ (2 * n)) ^ m) (fun v => by by_cases hv : v = zeroBits n ∨ v = s <;> simp [hv])]
        rw [sumOver_const, Nat.mul_comm]
      have htwo : sumOver n (fun v : Bits n =>
          if v = zeroBits n ∨ v = s then (2 ^ (2 * n)) ^ m else 0) =
          2 * (2 ^ (2 * n)) ^ m := by
        rw [sumOver_ite_or_ne hf.1.symm (fun _ => (2 ^ (2 * n)) ^ m)]
        omega
      rw [htot', htwo] at hadd
      have hge2 : 2 ≤ 2 ^ n := by
        cases n with
        | zero =>
          cases s; exact absurd rfl hf.1
        | succ k =>
          have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
          rw [Nat.pow_succ]; omega
      have hsub : (2 ^ n - 2) * (2 ^ (2 * n)) ^ m + 2 * (2 ^ (2 * n)) ^ m =
          2 ^ n * (2 ^ (2 * n)) ^ m := by
        rw [Nat.sub_mul, Nat.sub_add_cancel (Nat.mul_le_mul_right _ hge2)]
      omega
    calc 2 ^ m * failW
        ≤ 2 ^ m * sumOver n (fun v =>
            if v = zeroBits n ∨ v = s then 0
            else sumOverSamples n m (fun ys => if allOrtho v ys then simonSampleWeight f ys else 0)) :=
          Nat.mul_le_mul_left _ h1
      _ = sumOver n (fun v =>
            2 ^ m * (if v = zeroBits n ∨ v = s then 0
              else sumOverSamples n m (fun ys => if allOrtho v ys then simonSampleWeight f ys else 0))) :=
          (sumOver_mul_left _ _).symm
      _ = sumOver n (fun v => if v = zeroBits n ∨ v = s then 0 else (2 ^ (2 * n)) ^ m) :=
          sumOver_congr hterm
      _ = (2 ^ n - 2) * (2 ^ (2 * n)) ^ m := hsum_nz
  have hpow : 2 ^ m = 2 ^ n * 4 := by simp only [m]; rw [Nat.pow_add]
  rw [hpow, Nat.mul_assoc] at hfail_le
  have h4 : 2 ^ n * (4 * failW) ≤ 2 ^ n * (2 ^ (2 * n)) ^ m := by
    calc 2 ^ n * (4 * failW)
        ≤ (2 ^ n - 2) * (2 ^ (2 * n)) ^ m := hfail_le
      _ ≤ 2 ^ n * (2 ^ (2 * n)) ^ m := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have h4' := Nat.le_of_mul_le_mul_left h4 (Nat.two_pow_pos n)
  omega


/-! ## Section 4: Ω(2^(n/2)) Randomized Classical Query Lower Bound -/

/-- Deterministic adaptive classical query tree on `f : Bits n → Bits n`. -/
inductive SimonQueryTree (n : Nat) (α : Type) where
  | leaf (ans : α)
  | query (x : Bits n) (branch : Bits n → SimonQueryTree n α)

/-- Evaluation of a Simon classical query tree on oracle `f : Bits n → Bits n`. -/
def SimonQueryTree.eval {n : Nat} {α : Type} :
    SimonQueryTree n α → (Bits n → Bits n) → α
  | .leaf a, _ => a
  | .query x branch, f => (branch (f x)).eval f

private def listMax : List Nat → Nat
  | [] => 0
  | a :: rest => max a (listMax rest)

private theorem le_listMax_of_mem {a : Nat} {l : List Nat} (h : a ∈ l) : a ≤ listMax l := by
  induction l with
  | nil => cases h
  | cons b rest ih =>
    simp only [listMax]
    rcases List.mem_cons.mp h with rfl | hmem
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hmem) (Nat.le_max_right _ _)

/-- Worst-case query depth of a `SimonQueryTree`. -/
def SimonQueryTree.depth {n : Nat} {α : Type} : SimonQueryTree n α → Nat
  | .leaf _ => 0
  | .query _ branch => 1 + listMax ((allBits n).map (fun z => (branch z).depth))

theorem SimonQueryTree.depth_branch_lt {n : Nat} {α : Type}
    (x : Bits n) (branch : Bits n → SimonQueryTree n α) (z : Bits n) :
    (branch z).depth < (SimonQueryTree.query x branch).depth := by
  simp only [SimonQueryTree.depth]
  have hmem : (branch z).depth ∈ (allBits n).map (fun u => (branch u).depth) :=
    List.mem_map.mpr ⟨z, mem_allBits z, rfl⟩
  have hle := le_listMax_of_mem hmem
  omega

/-- Finite randomized classical query algorithm of worst-case query budget `q`. -/
structure RandSimonQueryAlg (n q : Nat) where
  support : List (Nat × SimonQueryTree n Bool)
  totalWeight_pos : 0 < (support.map Prod.fst).sum
  depth_le : ∀ p ∈ support, p.2.depth ≤ q

/-- Total probability weight of a randomized classical query algorithm. -/
def RandSimonQueryAlg.totalWeight {n q : Nat} (alg : RandSimonQueryAlg n q) : Nat :=
  (alg.support.map Prod.fst).sum

/-- Acceptance weight of a randomized classical query algorithm on oracle `f`. -/
def RandSimonQueryAlg.acceptWeight {n q : Nat} (alg : RandSimonQueryAlg n q)
    (f : Bits n → Bits n) : Nat :=
  (alg.support.map (fun p => if p.2.eval f then p.1 else 0)).sum

/-- Bounded-error classical decision of Simon's problem (success probability `≥ 2/3`
    on every valid 1-to-1 and 2-to-1 Simon oracle). -/
def DecidesSimonClassical {n q : Nat} (alg : RandSimonQueryAlg n q) : Prop :=
  (∀ f : Bits n → Bits n, IsOneToOne f → 3 * alg.acceptWeight f ≤ alg.totalWeight) ∧
  (∀ (s : Bits n) (f : Bits n → Bits n), IsTwoToOneWithPeriod s f →
    3 * alg.acceptWeight f ≥ 2 * alg.totalWeight)

/-! ### Falling Factorials and Uniform Random Oracle Families (D_0 and D_s) -/

/-- Exact falling factorial `M * (M - 1) * ... * (M - k + 1)`. -/
def fallingFact : Nat → Nat → Nat
  | _, 0 => 1
  | M, k + 1 => M * fallingFact (M - 1) k

theorem fallingFact_pos {M k : Nat} (h : k ≤ M) : 0 < fallingFact M k := by
  induction k generalizing M with
  | zero => simp [fallingFact]
  | succ k ih =>
    simp only [fallingFact]
    exact Nat.mul_pos (by omega) (ih (by omega))

theorem fallingFact_succ_right {M k : Nat} (h : k < M) :
    fallingFact M (k + 1) = fallingFact M k * (M - k) := by
  induction k generalizing M with
  | zero => simp [fallingFact]
  | succ k ih =>
    change M * fallingFact (M - 1) (k + 1) = (M * fallingFact (M - 1) k) * (M - (k + 1))
    rw [ih (by omega), Nat.mul_assoc]
    have hsub : M - 1 - k = M - (k + 1) := by omega
    rw [hsub]

private theorem allBits_length (n : Nat) : (allBits n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [allBits, List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

/-- All injective maps from domain list `xs` into codomain list `ys`
    (defaulting to `0^n` outside `xs`). -/
def allInjections {n : Nat} : List (Bits n) → List (Bits n) → List (Bits n → Bits n)
  | [], _ => [fun _ => zeroBits n]
  | x :: xs, ys =>
    ys.flatMap (fun y =>
      (allInjections xs (ys.erase y)).map (fun g u => if u = x then y else g u))

private theorem list_sum_const {α : Type} (l : List α) (c : Nat) :
    (l.map (fun _ => c)).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons _ rest ih => simp [ih, Nat.succ_mul, Nat.add_comm]

private theorem list_length_flatMap {α β : Type} (l : List α) (f : α → List β) :
    (l.flatMap f).length = (l.map (fun a => (f a).length)).sum := by
  induction l with
  | nil => simp
  | cons a rest ih => simp [List.flatMap_cons, List.length_append, ih]

private theorem list_length_filter_flatMap {α β : Type} (l : List α) (f : α → List β)
    (P : β → Bool) :
    ((l.flatMap f).filter P).length =
      (l.map (fun a => ((f a).filter P).length)).sum := by
  induction l with
  | nil => simp
  | cons a rest ih => simp [List.flatMap_cons, List.filter_append, List.length_append, ih]

private theorem list_length_filter_map {α β : Type} (l : List α) (f : α → β) (P : β → Bool) :
    ((l.map f).filter P).length = (l.filter (fun a => P (f a))).length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.filter_cons]
    cases P (f a) <;> simp [ih]

private theorem list_map_sum_congr {α : Type} {l : List α} {f g : α → Nat}
    (h : ∀ a ∈ l, f a = g a) :
    (l.map f).sum = (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h a (List.mem_cons_self ..), ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

private theorem list_map_sum_le {α : Type} {l : List α} {f g : α → Nat}
    (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self ..))
      (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))

private theorem list_map_sum_mul_left {α : Type} (l : List α) (c : Nat) (f : α → Nat) :
    (l.map (fun a => c * f a)).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a rest ih => simp [ih, Nat.mul_add]

private theorem list_map_sum_mul_right {α : Type} (l : List α) (c : Nat) (f : α → Nat) :
    (l.map (fun a => f a * c)).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons a rest ih => simp [ih, Nat.add_mul]

private theorem list_map_sum_add {α : Type} (l : List α) (f g : α → Nat) :
    (l.map (fun a => f a + g a)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a rest ih => simp [ih]; omega

private theorem list_map_sum_swap {α β : Type} (l₁ : List α) (l₂ : List β) (f : α → β → Nat) :
    (l₁.map (fun a => (l₂.map (fun b => f a b)).sum)).sum =
    (l₂.map (fun b => (l₁.map (fun a => f a b)).sum)).sum := by
  induction l₁ with
  | nil =>
    induction l₂ with
    | nil => rfl
    | cons _ rest ih => simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.zero_add]; exact ih
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih, ← list_map_sum_add]

private theorem list_erase_comm {α : Type} [DecidableEq α] (l : List α) (a b : α) :
    (l.erase a).erase b = (l.erase b).erase a := by
  induction l with
  | nil => rfl
  | cons c rest ih =>
    by_cases hca : c = a <;> by_cases hcb : c = b
    · subst hca; subst hcb; rfl
    · subst hca
      have hnb : ¬(c == b) = true := by simp [hcb]
      simp [List.erase_cons_head, List.erase_cons_tail hnb]
    · subst hcb
      have hna : ¬(c == a) = true := by simp [hca]
      simp [List.erase_cons_head, List.erase_cons_tail hna]
    · have hna : ¬(c == a) = true := by simp [hca]
      have hnb : ¬(c == b) = true := by simp [hcb]
      simp [List.erase_cons_tail hna, List.erase_cons_tail hnb, ih]

private theorem list_map_sum_erase {α : Type} [DecidableEq α] {l : List α}
    (hl : l.Nodup) (a : α) (f : α → Nat) :
    ((l.erase a).map f).sum = (l.map (fun b => if b = a then 0 else f b)).sum := by
  induction l with
  | nil => simp
  | cons c rest ih =>
    obtain ⟨hcnot, hrest⟩ := List.nodup_cons.mp hl
    by_cases hca : c = a
    · subst hca
      simp only [List.erase_cons_head, List.map_cons, List.sum_cons, ↓reduceIte, Nat.zero_add]
      apply list_map_sum_congr
      intro b hb
      have hne : b ≠ c := fun h => hcnot (h ▸ hb)
      simp [hne]
    · have hna : ¬(c == a) = true := by simp [hca]
      simp only [List.erase_cons_tail hna, List.map_cons, List.sum_cons, hca, ↓reduceIte]
      rw [ih hrest]

private theorem allInjections_length {n : Nat} (xs ys : List (Bits n))
    (hys : ys.Nodup) (hle : xs.length ≤ ys.length) :
    (allInjections xs ys).length = fallingFact ys.length xs.length := by
  induction xs generalizing ys with
  | nil => simp [allInjections, fallingFact]
  | cons x rest ih =>
    simp only [allInjections, list_length_flatMap, List.length_cons, fallingFact]
    have hpt : ∀ y ∈ ys,
        ((allInjections rest (ys.erase y)).map (fun g u => if u = x then y else g u)).length =
        fallingFact (ys.length - 1) rest.length := by
      intro y hy
      rw [List.length_map, ih (ys.erase y) (hys.erase y)]
      · rw [List.length_erase_of_mem hy]
      · rw [List.length_erase_of_mem hy]; simp at hle; omega
    rw [list_map_sum_congr hpt, list_sum_const]

private theorem allInjections_mem_spec {n : Nat} {xs ys : List (Bits n)}
    (hxs : xs.Nodup) (hys : ys.Nodup) {g : Bits n → Bits n} (hg : g ∈ allInjections xs ys) :
    (∀ x ∈ xs, g x ∈ ys) ∧
    (∀ x₁ ∈ xs, ∀ x₂ ∈ xs, g x₁ = g x₂ → x₁ = x₂) := by
  induction xs generalizing ys g with
  | nil => exact ⟨(fun _ h => by cases h), (fun _ h _ _ _ => by cases h)⟩
  | cons x rest ih =>
    simp only [allInjections, List.mem_flatMap, List.mem_map] at hg
    obtain ⟨y, hy, g', hg', rfl⟩ := hg
    obtain ⟨hxnot, hrest⟩ := List.nodup_cons.mp hxs
    obtain ⟨hmem', hinj'⟩ := ih hrest (hys.erase y) hg'
    constructor
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hurest
      · simp [hy]
      · have hne : u ≠ x := fun h => hxnot (h ▸ hurest)
        simp only [hne, ↓reduceIte]
        exact List.mem_of_mem_erase (hmem' u hurest)
    · intro u₁ hu₁ u₂ hu₂ heq
      rcases List.mem_cons.mp hu₁ with rfl | hu₁r <;>
      rcases List.mem_cons.mp hu₂ with rfl | hu₂r
      · rfl
      · have hne2 : u₂ ≠ u₁ := fun h => hxnot (h ▸ hu₂r)
        simp only [↓reduceIte, hne2] at heq
        have hmem_er : g' u₂ ∈ ys.erase y := hmem' u₂ hu₂r
        rw [← heq] at hmem_er
        exact absurd hmem_er (hys.not_mem_erase)
      · have hne1 : u₁ ≠ u₂ := fun h => hxnot (h ▸ hu₁r)
        simp only [↓reduceIte, hne1] at heq
        have hmem_er : g' u₁ ∈ ys.erase y := hmem' u₁ hu₁r
        rw [heq] at hmem_er
        exact absurd hmem_er (hys.not_mem_erase)
      · have hne1 : u₁ ≠ x := fun h => hxnot (h ▸ hu₁r)
        have hne2 : u₂ ≠ x := fun h => hxnot (h ▸ hu₂r)
        simp only [hne1, hne2, ↓reduceIte] at heq
        exact hinj' u₁ hu₁r u₂ hu₂r heq

/-- Swapping two adjacent distinct domain elements preserves every filter count
    over `allInjections`. -/
private theorem allInjections_swap_count {n : Nat} {x₁ x₂ : Bits n} (hne : x₁ ≠ x₂)
    (xs ys : List (Bits n)) (hys : ys.Nodup) (P : (Bits n → Bits n) → Bool) :
    ((allInjections (x₁ :: x₂ :: xs) ys).filter P).length =
    ((allInjections (x₂ :: x₁ :: xs) ys).filter P).length := by
  simp only [allInjections, list_length_filter_flatMap, list_length_filter_map]
  have hexp1 : ∀ y₁ ∈ ys,
      ((ys.erase y₁).map (fun y₂ =>
        ((allInjections xs ((ys.erase y₁).erase y₂)).filter
          (fun g => P (fun u => if u = x₁ then y₁ else if u = x₂ then y₂ else g u))).length)).sum =
      (ys.map (fun y₂ =>
        if y₂ = y₁ then 0
        else ((allInjections xs ((ys.erase y₁).erase y₂)).filter
          (fun g => P (fun u => if u = x₁ then y₁ else if u = x₂ then y₂ else g u))).length)).sum :=
    fun y₁ _ => list_map_sum_erase hys y₁ _
  have hexp2 : ∀ y₂ ∈ ys,
      ((ys.erase y₂).map (fun y₁ =>
        ((allInjections xs ((ys.erase y₂).erase y₁)).filter
          (fun g => P (fun u => if u = x₂ then y₂ else if u = x₁ then y₁ else g u))).length)).sum =
      (ys.map (fun y₁ =>
        if y₁ = y₂ then 0
        else ((allInjections xs ((ys.erase y₂).erase y₁)).filter
          (fun g => P (fun u => if u = x₂ then y₂ else if u = x₁ then y₁ else g u))).length)).sum :=
    fun y₂ _ => list_map_sum_erase hys y₂ _
  rw [list_map_sum_congr hexp1, list_map_sum_congr hexp2, list_map_sum_swap]
  apply list_map_sum_congr
  intro y₂ _
  apply list_map_sum_congr
  intro y₁ _
  by_cases hy : y₁ = y₂
  · subst hy; simp
  · have hy' : y₂ ≠ y₁ := fun h => hy h.symm
    simp only [hy, hy', ↓reduceIte]
    rw [list_erase_comm ys y₁ y₂]
    congr 1
    apply List.filter_congr
    intro g _
    congr 1
    funext u
    by_cases hu1 : u = x₁
    · subst hu1; simp [hne]
    · by_cases hu2 : u = x₂
      · subst hu2; simp [hu1]
      · simp [hu1, hu2]

/-- Moving any element `x ∈ xs` to the head of `xs` preserves every filter count
    over `allInjections`. -/
private theorem allInjections_move_to_head_count {n : Nat} {xs ys : List (Bits n)}
    (hxs : xs.Nodup) (hys : ys.Nodup) {x : Bits n} (hx : x ∈ xs)
    (P : (Bits n → Bits n) → Bool) :
    ((allInjections xs ys).filter P).length =
    ((allInjections (x :: xs.erase x) ys).filter P).length := by
  induction xs generalizing ys P with
  | nil => cases hx
  | cons a rest ih =>
    obtain ⟨hanot, hrest⟩ := List.nodup_cons.mp hxs
    by_cases hax : a = x
    · subst hax
      simp [List.erase_cons_head]
    · have hxrest : x ∈ rest := (List.mem_cons.mp hx).resolve_left (fun h => hax h.symm)
      have hnx : ¬(a == x) = true := by simp [hax]
      have her : (a :: rest).erase x = a :: rest.erase x :=
        List.erase_cons_tail hnx
      rw [her]
      calc ((allInjections (a :: rest) ys).filter P).length
          = (ys.map (fun y =>
              ((allInjections rest (ys.erase y)).filter
                (fun g => P (fun u => if u = a then y else g u))).length)).sum := by
            simp only [allInjections, list_length_filter_flatMap, list_length_filter_map]
        _ = (ys.map (fun y =>
              ((allInjections (x :: rest.erase x) (ys.erase y)).filter
                (fun g => P (fun u => if u = a then y else g u))).length)).sum := by
            apply list_map_sum_congr
            intro y _
            exact ih hrest (hys.erase y) hxrest (fun g => P (fun u => if u = a then y else g u))
        _ = ((allInjections (a :: x :: rest.erase x) ys).filter P).length := by
            simp only [allInjections, list_length_filter_flatMap, list_length_filter_map]
        _ = ((allInjections (x :: a :: rest.erase x) ys).filter P).length :=
            allInjections_swap_count hax (rest.erase x) ys hys P

/-- Uniform family `D_0` of all `(2^n)!` bijections on `Bits n`. -/
def allBijections (n : Nat) : List (Bits n → Bits n) :=
  allInjections (allBits n) (allBits n)

theorem allBijections_length (n : Nat) :
    (allBijections n).length = fallingFact (2 ^ n) (2 ^ n) := by
  unfold allBijections
  rw [allInjections_length _ _ (allBits_nodup n) (Nat.le_refl _), allBits_length]

theorem allBijections_isOneToOne {n : Nat} {f : Bits n → Bits n} (hf : f ∈ allBijections n) :
    IsOneToOne f := by
  have hspec := allInjections_mem_spec (allBits_nodup n) (allBits_nodup n) hf
  intro x y hxy
  exact hspec.2 x (mem_allBits x) y (mem_allBits y) hxy

/-- First bit index where a nonzero bit vector `s` is `true`. -/
def firstTrueBit : {n : Nat} → (s : Bits n) → s ≠ zeroBits n → Fin n
  | 0, .nil, hs => absurd rfl hs
  | _ + 1, .cons true _, _ => ⟨0, Nat.zero_lt_succ _⟩
  | _ + 1, .cons false rest, hs =>
    (firstTrueBit rest (fun h => hs (by rw [h]; rfl))).succ

theorem get_firstTrueBit {n : Nat} (s : Bits n) (hs : s ≠ zeroBits n) :
    s.get (firstTrueBit s hs) = true := by
  induction s with
  | nil => exact absurd rfl hs
  | cons b rest ih =>
    cases b with
    | true => rfl
    | false => exact ih (fun h => hs (by rw [h]; rfl))

theorem get_xorBits {n : Nat} (x y : Bits n) (i : Fin n) :
    (xorBits x y).get i = xor (x.get i) (y.get i) := by
  induction x with
  | nil => exact Fin.elim0 i
  | cons a xr ih =>
    cases y with
    | cons b yr =>
      cases i with
      | mk idx hi =>
        cases idx with
        | zero => rfl
        | succ k => exact ih yr ⟨k, Nat.lt_of_succ_lt_succ hi⟩

/-- Canonical coset representative of `{u, u ⊕ s}`: the unique element whose
    `firstTrueBit s hs` coordinate is `false`. -/
def cosetRep {n : Nat} (s : Bits n) (hs : s ≠ zeroBits n) (u : Bits n) : Bits n :=
  if u.get (firstTrueBit s hs) then xorBits u s else u

theorem cosetRep_get_false {n : Nat} (s : Bits n) (hs : s ≠ zeroBits n) (u : Bits n) :
    (cosetRep s hs u).get (firstTrueBit s hs) = false := by
  unfold cosetRep
  cases hu : u.get (firstTrueBit s hs) with
  | false => simp [hu]
  | true => simp [get_xorBits, hu, get_firstTrueBit s hs]

theorem cosetRep_xor_self {n : Nat} (s : Bits n) (hs : s ≠ zeroBits n) (u : Bits n) :
    cosetRep s hs (xorBits u s) = cosetRep s hs u := by
  unfold cosetRep
  rw [get_xorBits, get_firstTrueBit s hs]
  cases hu : u.get (firstTrueBit s hs) with
  | false => simp [xorBits_cancel_right]
  | true => simp

theorem cosetRep_eq_iff {n : Nat} (s : Bits n) (hs : s ≠ zeroBits n) (u v : Bits n) :
    cosetRep s hs u = cosetRep s hs v ↔ (v = u ∨ v = xorBits u s) := by
  constructor
  · intro h
    unfold cosetRep at h
    cases hu : u.get (firstTrueBit s hs) <;> cases hv : v.get (firstTrueBit s hs) <;>
      simp [hu, hv] at h
    · left; exact h.symm
    · right
      have h1 := congrArg (fun w => xorBits w s) h
      rw [xorBits_cancel_right] at h1
      exact h1.symm
    · right; exact h.symm
    · left
      have h1 := congrArg (fun w => xorBits w s) h
      rw [xorBits_cancel_right, xorBits_cancel_right] at h1
      exact h1.symm
  · rintro (rfl | rfl)
    · rfl
    · exact cosetRep_xor_self s hs u |>.symm

/-- Canonical list of `2^(n-1)` coset representatives for nonzero period `s`. -/
def cosetReps {n : Nat} (s : Bits n) (hs : s ≠ zeroBits n) : List (Bits n) :=
  (allBits n).filter (fun x => !x.get (firstTrueBit s hs))

theorem cosetReps_nodup {n : Nat} (s : Bits n) (hs : s ≠ zeroBits n) :
    (cosetReps s hs).Nodup :=
  (allBits_nodup n).filter _

theorem mem_cosetReps_iff {n : Nat} (s : Bits n) (hs : s ≠ zeroBits n) (x : Bits n) :
    x ∈ cosetReps s hs ↔ x.get (firstTrueBit s hs) = false := by
  simp [cosetReps, mem_allBits]

theorem cosetRep_mem_cosetReps {n : Nat} (s : Bits n) (hs : s ≠ zeroBits n) (u : Bits n) :
    cosetRep s hs u ∈ cosetReps s hs :=
  (mem_cosetReps_iff s hs _).mpr (cosetRep_get_false s hs u)

private theorem length_filter_allBits_eq_sumOver {n : Nat} (P : Bits n → Bool) :
    ((allBits n).filter P).length = sumOver n (fun x => if P x then 1 else 0) := by
  induction n with
  | zero =>
    simp only [allBits, List.filter_cons, List.filter_nil, sumOver]
    cases P .nil <;> rfl
  | succ n ih =>
    simp only [allBits, List.filter_append, List.length_append, List.filter_map, List.length_map, sumOver]
    rw [ih (P ∘ Bits.cons false), ih (P ∘ Bits.cons true)]
    rfl

theorem cosetReps_length {n : Nat} (s : Bits n) (hs : s ≠ zeroBits n) :
    (cosetReps s hs).length = 2 ^ (n - 1) := by
  have h2 : 2 * (cosetReps s hs).length = 2 ^ n := by
    unfold cosetReps
    rw [length_filter_allBits_eq_sumOver]
    have hflip := sumOver_flip (firstTrueBit s hs) (fun x => if !x.get (firstTrueBit s hs) then 1 else 0)
    have hsum : sumOver n (fun x => if !x.get (firstTrueBit s hs) then 1 else 0) +
        sumOver n (fun x => if !(x.flip (firstTrueBit s hs)).get (firstTrueBit s hs) then 1 else 0) =
        2 ^ n := by
      rw [← sumOver_add]
      rw [sumOver_congr (g := fun _ => 1) (fun x => by
        simp only [Bits.flip, Bits.get_set_same]
        cases x.get (firstTrueBit s hs) <;> rfl)]
      rw [sumOver_const, Nat.one_mul]
    rw [hflip] at hsum
    omega
  cases n with
  | zero => cases s; exact absurd rfl hs
  | succ k =>
    simp only [Nat.add_sub_cancel]
    rw [Nat.pow_succ] at h2
    omega

/-- Lift an injection on coset representatives to a 2-to-1 function with period `s`. -/
def liftTwoToOne {n : Nat} (s : Bits n) (hs : s ≠ zeroBits n)
    (g : Bits n → Bits n) : Bits n → Bits n :=
  fun u => g (cosetRep s hs u)

/-- Uniform family `D_s` of all `P(2^n, 2^(n-1))` 2-to-1 functions with period `s`. -/
def allTwoToOne {n : Nat} (s : Bits n) (hs : s ≠ zeroBits n) : List (Bits n → Bits n) :=
  (allInjections (cosetReps s hs) (allBits n)).map (liftTwoToOne s hs)

theorem allTwoToOne_length {n : Nat} (s : Bits n) (hs : s ≠ zeroBits n) :
    (allTwoToOne s hs).length = fallingFact (2 ^ n) (2 ^ (n - 1)) := by
  unfold allTwoToOne
  rw [List.length_map, allInjections_length _ _ (allBits_nodup n)]
  · rw [allBits_length, cosetReps_length s hs]
  · rw [allBits_length, cosetReps_length s hs]
    exact Nat.pow_le_pow_right (by omega) (Nat.sub_le n 1)

theorem allTwoToOne_isTwoToOne {n : Nat} {s : Bits n} (hs : s ≠ zeroBits n)
    {f : Bits n → Bits n} (hf : f ∈ allTwoToOne s hs) :
    IsTwoToOneWithPeriod s f := by
  unfold allTwoToOne at hf
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
  have hspec := allInjections_mem_spec (cosetReps_nodup s hs) (allBits_nodup n) hg
  refine ⟨hs, fun x y => ?_⟩
  unfold liftTwoToOne
  constructor
  · intro hxy
    have hrep := hspec.2 (cosetRep s hs x) (cosetRep_mem_cosetReps s hs x)
      (cosetRep s hs y) (cosetRep_mem_cosetReps s hs y) hxy
    exact (cosetRep_eq_iff s hs x y).mp hrep
  · intro hor
    have hrep := (cosetRep_eq_iff s hs x y).mpr hor
    rw [hrep]

/-! ### Fixed-Transcript Online Coupling Between `D_0` and `D_s` -/

private def lookupBits {n : Nat} : List (Bits n × Bits n) → Bits n → Option (Bits n)
  | [], _ => none
  | (k, v) :: rest, x => if x = k then some v else lookupBits rest x

private def extendBijection {n : Nat} (known : List (Bits n × Bits n))
    (g : Bits n → Bits n) (u : Bits n) : Bits n :=
  match lookupBits known u with
  | some v => v
  | none => g u

private def extendTwoToOne {n : Nat} (s : Bits n) (hs : s ≠ zeroBits n)
    (known : List (Bits n × Bits n)) (g : Bits n → Bits n) (u : Bits n) : Bits n :=
  match lookupBits known u with
  | some v => v
  | none =>
    match lookupBits known (xorBits u s) with
    | some v => v
    | none => g (cosetRep s hs u)

/-- Exact integer numerator (denominator `fallingFact ys.length d`) for the acceptance
    probability of `T` under `D_0` conditioned on query history `known`. -/
def sim0 {n : Nat} : Nat → SimonQueryTree n Bool → List (Bits n × Bits n) → List (Bits n) → Nat
  | d, .leaf b, _, ys => if b then fallingFact ys.length d else 0
  | 0, .query _ _, _, _ => 0
  | d + 1, .query x branch, known, ys =>
    match lookupBits known x with
    | some y => (ys.length - d) * sim0 d (branch y) known ys
    | none => (ys.map (fun y => sim0 d (branch y) ((x, y) :: known) (ys.erase y))).sum

/-- Exact integer numerator (denominator `fallingFact ys.length d`) for the acceptance
    probability of `T` under `D_s` conditioned on query history `known`. -/
def sim1 {n : Nat} (s : Bits n) :
    Nat → SimonQueryTree n Bool → List (Bits n × Bits n) → List (Bits n) → Nat
  | d, .leaf b, _, ys => if b then fallingFact ys.length d else 0
  | 0, .query _ _, _, _ => 0
  | d + 1, .query x branch, known, ys =>
    match lookupBits known x with
    | some y => (ys.length - d) * sim1 s d (branch y) known ys
    | none =>
      match lookupBits known (xorBits x s) with
      | some y => (ys.length - d) * sim1 s d (branch y) known ys
      | none => (ys.map (fun y => sim1 s d (branch y) ((x, y) :: known) (ys.erase y))).sum

/-- Exact integer numerator (denominator `fallingFact ys.length d`) for the collision
    event `∃ i < j, x_i ⊕ x_j = s` along `T` under `D_0`. -/
def badWeight {n : Nat} (s : Bits n) :
    Nat → SimonQueryTree n Bool → List (Bits n × Bits n) → List (Bits n) → Nat
  | _, .leaf _, _, _ => 0
  | 0, .query _ _, _, _ => 0
  | d + 1, .query x branch, known, ys =>
    match lookupBits known x with
    | some y => (ys.length - d) * badWeight s d (branch y) known ys
    | none =>
      match lookupBits known (xorBits x s) with
      | some _ => fallingFact ys.length (d + 1)
      | none => (ys.map (fun y => badWeight s d (branch y) ((x, y) :: known) (ys.erase y))).sum

/-- Exact correspondence between `allBijections` acceptance count and `sim0`. -/
private theorem count_allInjections_eq_sim0 {n : Nat} :
    ∀ (d : Nat) (T : SimonQueryTree n Bool) (known : List (Bits n × Bits n))
      (xs ys : List (Bits n)),
      T.depth ≤ d →
      xs.Nodup → ys.Nodup →
      d ≤ xs.length → xs.length ≤ ys.length →
      (∀ u : Bits n, lookupBits known u = none → u ∈ xs) →
      ((allInjections xs ys).filter (fun g => T.eval (extendBijection known g))).length *
        fallingFact ys.length d =
      sim0 d T known ys * fallingFact ys.length xs.length
  | d, .leaf b, known, xs, ys, _, _, hys, _, hxy, _ => by
    cases b with
    | false =>
      have hf : (allInjections xs ys).filter (fun _ => false) = [] := by
        induction allInjections xs ys with
        | nil => rfl
        | cons _ _ ih => simp [ih]
      simp [SimonQueryTree.eval, sim0, hf]
    | true =>
      have ht : (allInjections xs ys).filter (fun _ => true) = allInjections xs ys := by
        induction allInjections xs ys with
        | nil => rfl
        | cons _ _ ih => simp [ih]
      simp only [SimonQueryTree.eval, sim0, ↓reduceIte, ht]
      rw [allInjections_length xs ys hys hxy, Nat.mul_comm]
  | 0, .query x branch, _, _, _, hd, _, _, _, _, _ => by
    simp [SimonQueryTree.depth] at hd
  | d + 1, .query x branch, known, xs, ys, hd, hxs, hys, hdx, hxy, hcov => by
    simp only [sim0]
    cases hlk : lookupBits known x with
    | some y =>
      have heval : ∀ g : Bits n → Bits n,
          (SimonQueryTree.query x branch).eval (extendBijection known g) =
          (branch y).eval (extendBijection known g) := by
        intro g; simp [SimonQueryTree.eval, extendBijection, hlk]
      rw [List.filter_congr (fun g _ => heval g)]
      have hbd : (branch y).depth ≤ d := by
        have hlt := SimonQueryTree.depth_branch_lt x branch y
        omega
      have ih := count_allInjections_eq_sim0 d (branch y) known xs ys hbd hxs hys
        (by omega) hxy hcov
      rw [fallingFact_succ_right (by omega), ← Nat.mul_assoc, ih]
      rw [Nat.mul_assoc, Nat.mul_comm (fallingFact ys.length xs.length) (ys.length - d),
        ← Nat.mul_assoc, Nat.mul_comm (sim0 d (branch y) known ys) (ys.length - d)]
    | none =>
      have hxmem : x ∈ xs := hcov x hlk
      rw [allInjections_move_to_head_count hxs hys hxmem]
      simp only [allInjections, list_length_filter_flatMap, list_length_filter_map]
      have hys_pos : 1 ≤ ys.length := by omega
      have hxs_pos : 1 ≤ xs.length := by omega
      have hff_d : fallingFact ys.length (d + 1) = ys.length * fallingFact (ys.length - 1) d := rfl
      have hff_x : fallingFact ys.length xs.length =
          ys.length * fallingFact (ys.length - 1) (xs.length - 1) := by
        cases hxl : xs.length with
        | zero => omega
        | succ k => simp [fallingFact]
      rw [hff_d, hff_x, ← Nat.mul_assoc, Nat.mul_comm _ ys.length, Nat.mul_assoc]
      rw [← list_map_sum_mul_right]
      have hpt : ∀ y ∈ ys,
          ((allInjections (xs.erase x) (ys.erase y)).filter (fun g =>
            (SimonQueryTree.query x branch).eval
              (extendBijection known (fun u => if u = x then y else g u)))).length *
            fallingFact (ys.length - 1) d =
          sim0 d (branch y) ((x, y) :: known) (ys.erase y) *
            fallingFact (ys.length - 1) (xs.length - 1) := by
        intro y hy
        have heq_ext : ∀ g : Bits n → Bits n,
            extendBijection known (fun u => if u = x then y else g u) =
            extendBijection ((x, y) :: known) g := by
          intro g; funext u
          unfold extendBijection
          by_cases hux : u = x
          · subst hux; simp [lookupBits, hlk]
          · simp [lookupBits, hux]
        have hfilt : ∀ g ∈ allInjections (xs.erase x) (ys.erase y),
            (SimonQueryTree.query x branch).eval
              (extendBijection known (fun u => if u = x then y else g u)) =
            (branch y).eval (extendBijection ((x, y) :: known) g) := by
          intro g _
          rw [heq_ext g]
          simp [SimonQueryTree.eval, extendBijection, lookupBits]
        rw [List.filter_congr hfilt]
        have hbd : (branch y).depth ≤ d := by
          have hlt := SimonQueryTree.depth_branch_lt x branch y
          omega
        have hcov' : ∀ u : Bits n, lookupBits ((x, y) :: known) u = none → u ∈ xs.erase x := by
          intro u hu
          simp only [lookupBits] at hu
          by_cases hux : u = x
          · simp [hux] at hu
          · simp only [hux, ↓reduceIte] at hu
            exact (List.mem_erase_of_ne hux).mpr (hcov u hu)
        have ih := count_allInjections_eq_sim0 d (branch y) ((x, y) :: known)
          (xs.erase x) (ys.erase y) hbd (hxs.erase x) (hys.erase y)
          (by rw [List.length_erase_of_mem hxmem]; omega)
          (by rw [List.length_erase_of_mem hxmem, List.length_erase_of_mem hy]; omega)
          hcov'
        rw [List.length_erase_of_mem hy, List.length_erase_of_mem hxmem] at ih
        exact ih
      rw [list_map_sum_congr hpt, list_map_sum_mul_right]
      rw [Nat.mul_comm ys.length _, Nat.mul_assoc]
      congr 1
      exact Nat.mul_comm _ _

/-- Exact correspondence between `allTwoToOne` acceptance count and `sim1`. -/
private theorem count_allTwoToOne_eq_sim1 {n : Nat} (s : Bits n) (hs : s ≠ zeroBits n) :
    ∀ (d : Nat) (T : SimonQueryTree n Bool) (known : List (Bits n × Bits n))
      (xs ys : List (Bits n)),
      T.depth ≤ d →
      xs.Nodup → ys.Nodup →
      d ≤ xs.length → xs.length ≤ ys.length →
      (∀ u : Bits n, lookupBits known u = none → lookupBits known (xorBits u s) = none →
        cosetRep s hs u ∈ xs) →
      ((allInjections xs ys).filter (fun g => T.eval (extendTwoToOne s hs known g))).length *
        fallingFact ys.length d =
      sim1 s d T known ys * fallingFact ys.length xs.length
  | d, .leaf b, known, xs, ys, _, _, hys, _, hxy, _ => by
    cases b with
    | false =>
      have hf : (allInjections xs ys).filter (fun _ => false) = [] := by
        induction allInjections xs ys with
        | nil => rfl
        | cons _ _ ih => simp [ih]
      simp [SimonQueryTree.eval, sim1, hf]
    | true =>
      have ht : (allInjections xs ys).filter (fun _ => true) = allInjections xs ys := by
        induction allInjections xs ys with
        | nil => rfl
        | cons _ _ ih => simp [ih]
      simp only [SimonQueryTree.eval, sim1, ↓reduceIte, ht]
      rw [allInjections_length xs ys hys hxy, Nat.mul_comm]
  | 0, .query x branch, _, _, _, hd, _, _, _, _, _ => by
    simp [SimonQueryTree.depth] at hd
  | d + 1, .query x branch, known, xs, ys, hd, hxs, hys, hdx, hxy, hcov => by
    simp only [sim1]
    cases hlk : lookupBits known x with
    | some y =>
      have heval : ∀ g : Bits n → Bits n,
          (SimonQueryTree.query x branch).eval (extendTwoToOne s hs known g) =
          (branch y).eval (extendTwoToOne s hs known g) := by
        intro g; simp [SimonQueryTree.eval, extendTwoToOne, hlk]
      rw [List.filter_congr (fun g _ => heval g)]
      have hbd : (branch y).depth ≤ d := by
        have hlt := SimonQueryTree.depth_branch_lt x branch y
        omega
      have ih := count_allTwoToOne_eq_sim1 s hs d (branch y) known xs ys hbd hxs hys
        (by omega) hxy hcov
      rw [fallingFact_succ_right (by omega), ← Nat.mul_assoc, ih]
      rw [Nat.mul_assoc, Nat.mul_comm (fallingFact ys.length xs.length) (ys.length - d),
        ← Nat.mul_assoc, Nat.mul_comm (sim1 s d (branch y) known ys) (ys.length - d)]
    | none =>
      cases hlk2 : lookupBits known (xorBits x s) with
      | some y =>
        have heval : ∀ g : Bits n → Bits n,
            (SimonQueryTree.query x branch).eval (extendTwoToOne s hs known g) =
            (branch y).eval (extendTwoToOne s hs known g) := by
          intro g; simp [SimonQueryTree.eval, extendTwoToOne, hlk, hlk2]
        rw [List.filter_congr (fun g _ => heval g)]
        have hbd : (branch y).depth ≤ d := by
          have hlt := SimonQueryTree.depth_branch_lt x branch y
          omega
        have ih := count_allTwoToOne_eq_sim1 s hs d (branch y) known xs ys hbd hxs hys
          (by omega) hxy hcov
        rw [fallingFact_succ_right (by omega), ← Nat.mul_assoc, ih]
        rw [Nat.mul_assoc, Nat.mul_comm (fallingFact ys.length xs.length) (ys.length - d),
          ← Nat.mul_assoc, Nat.mul_comm (sim1 s d (branch y) known ys) (ys.length - d)]
      | none =>
        let r := cosetRep s hs x
        have hrmem : r ∈ xs := hcov x hlk hlk2
        rw [allInjections_move_to_head_count hxs hys hrmem]
        simp only [allInjections, list_length_filter_flatMap, list_length_filter_map]
        have hff_d : fallingFact ys.length (d + 1) = ys.length * fallingFact (ys.length - 1) d := rfl
        have hff_x : fallingFact ys.length xs.length =
            ys.length * fallingFact (ys.length - 1) (xs.length - 1) := by
          cases hxl : xs.length with
          | zero => omega
          | succ k => simp [fallingFact]
        rw [hff_d, hff_x, ← Nat.mul_assoc, Nat.mul_comm _ ys.length, Nat.mul_assoc]
        rw [← list_map_sum_mul_right]
        have hpt : ∀ y ∈ ys,
            ((allInjections (xs.erase r) (ys.erase y)).filter (fun g =>
              (SimonQueryTree.query x branch).eval
                (extendTwoToOne s hs known (fun u => if u = r then y else g u)))).length *
              fallingFact (ys.length - 1) d =
            sim1 s d (branch y) ((x, y) :: known) (ys.erase y) *
              fallingFact (ys.length - 1) (xs.length - 1) := by
          intro y hy
          have heq_ext : ∀ g : Bits n → Bits n,
              extendTwoToOne s hs known (fun u => if u = r then y else g u) =
              extendTwoToOne s hs ((x, y) :: known) g := by
            intro g; funext u
            unfold extendTwoToOne
            by_cases hux : u = x
            · subst hux; simp [lookupBits, hlk, hlk2, r]
            · by_cases huxs : xorBits u s = x
              · have hu_eq : u = xorBits x s := by
                  rw [← huxs, xorBits_cancel_right]
                have hrep : cosetRep s hs u = r := by
                  rw [hu_eq]; exact cosetRep_xor_self s hs x
                rw [hu_eq]
                have hxs_ne : xorBits x s ≠ x := fun h => hux (hu_eq.trans h)
                have hcancel : xorBits (xorBits x s) s = x := xorBits_cancel_right x s
                simp [lookupBits, hxs_ne, hcancel, hlk, hlk2, r, cosetRep_xor_self s hs x]
              · have hrep_ne : cosetRep s hs u ≠ r := by
                  intro hrep
                  rcases (cosetRep_eq_iff s hs x u).mp hrep.symm with h1 | h2
                  · exact hux h1
                  · exact huxs (by rw [h2, xorBits_cancel_right])
                simp [lookupBits, hux, huxs, hrep_ne]
          have hfilt : ∀ g ∈ allInjections (xs.erase r) (ys.erase y),
              (SimonQueryTree.query x branch).eval
                (extendTwoToOne s hs known (fun u => if u = r then y else g u)) =
              (branch y).eval (extendTwoToOne s hs ((x, y) :: known) g) := by
            intro g _
            rw [heq_ext g]
            simp [SimonQueryTree.eval, extendTwoToOne, lookupBits]
          rw [List.filter_congr hfilt]
          have hbd : (branch y).depth ≤ d := by
            have hlt := SimonQueryTree.depth_branch_lt x branch y
            omega
          have hcov' : ∀ u : Bits n,
              lookupBits ((x, y) :: known) u = none →
              lookupBits ((x, y) :: known) (xorBits u s) = none →
              cosetRep s hs u ∈ xs.erase r := by
            intro u hu1 hu2
            simp only [lookupBits] at hu1 hu2
            by_cases hux : u = x
            · simp [hux] at hu1
            · by_cases huxs : xorBits u s = x
              · simp [huxs] at hu2
              · simp only [hux, ↓reduceIte] at hu1
                simp only [huxs, ↓reduceIte] at hu2
                have hrep_ne : cosetRep s hs u ≠ r := by
                  intro hrep
                  rcases (cosetRep_eq_iff s hs x u).mp hrep.symm with h1 | h2
                  · exact hux h1
                  · exact huxs (by rw [h2, xorBits_cancel_right])
                exact (List.mem_erase_of_ne hrep_ne).mpr (hcov u hu1 hu2)
          have ih := count_allTwoToOne_eq_sim1 s hs d (branch y) ((x, y) :: known)
            (xs.erase r) (ys.erase y) hbd (hxs.erase r) (hys.erase y)
            (by rw [List.length_erase_of_mem hrmem]; omega)
            (by rw [List.length_erase_of_mem hrmem, List.length_erase_of_mem hy]; omega)
            hcov'
          rw [List.length_erase_of_mem hy, List.length_erase_of_mem hrmem] at ih
          exact ih
        rw [list_map_sum_congr hpt, list_map_sum_mul_right]
        rw [Nat.mul_comm ys.length _, Nat.mul_assoc]
        congr 1
        exact Nat.mul_comm _ _

/-! ### Coupling Bound and Exact Collision Sum over `s ≠ 0` -/

private theorem sim0_le_fallingFact {n : Nat} :
    ∀ (d : Nat) (T : SimonQueryTree n Bool) (known : List (Bits n × Bits n))
      (ys : List (Bits n)),
      ys.Nodup → d ≤ ys.length →
      sim0 d T known ys ≤ fallingFact ys.length d
  | d, .leaf b, _, ys, _, _ => by cases b <;> simp [sim0]
  | 0, .query _ _, _, _, _, _ => by simp [sim0]
  | d + 1, .query x branch, known, ys, hys, hd => by
    simp only [sim0]
    cases hlk : lookupBits known x with
    | some y =>
      rw [fallingFact_succ_right (by omega), Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (sim0_le_fallingFact d (branch y) known ys hys (by omega))
    | none =>
      simp only [fallingFact]
      calc (ys.map (fun y => sim0 d (branch y) ((x, y) :: known) (ys.erase y))).sum
          ≤ (ys.map (fun _ => fallingFact (ys.length - 1) d)).sum := by
            apply list_map_sum_le
            intro y hy
            have h := sim0_le_fallingFact d (branch y) ((x, y) :: known) (ys.erase y)
              (hys.erase y) (by rw [List.length_erase_of_mem hy]; omega)
            rw [List.length_erase_of_mem hy] at h
            exact h
        _ = ys.length * fallingFact (ys.length - 1) d := list_sum_const ys _

private theorem sim1_le_fallingFact {n : Nat} (s : Bits n) :
    ∀ (d : Nat) (T : SimonQueryTree n Bool) (known : List (Bits n × Bits n))
      (ys : List (Bits n)),
      ys.Nodup → d ≤ ys.length →
      sim1 s d T known ys ≤ fallingFact ys.length d
  | d, .leaf b, _, ys, _, _ => by cases b <;> simp [sim1]
  | 0, .query _ _, _, _, _, _ => by simp [sim1]
  | d + 1, .query x branch, known, ys, hys, hd => by
    simp only [sim1]
    cases hlk : lookupBits known x with
    | some y =>
      rw [fallingFact_succ_right (by omega), Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (sim1_le_fallingFact s d (branch y) known ys hys (by omega))
    | none =>
      cases hlk2 : lookupBits known (xorBits x s) with
      | some y =>
        rw [fallingFact_succ_right (by omega), Nat.mul_comm]
        exact Nat.mul_le_mul_left _ (sim1_le_fallingFact s d (branch y) known ys hys (by omega))
      | none =>
        simp only [fallingFact]
        calc (ys.map (fun y => sim1 s d (branch y) ((x, y) :: known) (ys.erase y))).sum
            ≤ (ys.map (fun _ => fallingFact (ys.length - 1) d)).sum := by
              apply list_map_sum_le
              intro y hy
              have h := sim1_le_fallingFact s d (branch y) ((x, y) :: known) (ys.erase y)
                (hys.erase y) (by rw [List.length_erase_of_mem hy]; omega)
              rw [List.length_erase_of_mem hy] at h
              exact h
          _ = ys.length * fallingFact (ys.length - 1) d := list_sum_const ys _

/-- Pointwise fixed-transcript coupling bound:
    `sim1 s d T known ys ≤ sim0 d T known ys + badWeight s d T known ys`. -/
private theorem sim1_le_sim0_add_badWeight {n : Nat} (s : Bits n) :
    ∀ (d : Nat) (T : SimonQueryTree n Bool) (known : List (Bits n × Bits n))
      (ys : List (Bits n)),
      ys.Nodup → d ≤ ys.length →
      sim1 s d T known ys ≤ sim0 d T known ys + badWeight s d T known ys
  | d, .leaf b, _, ys, _, _ => by cases b <;> simp [sim0, sim1, badWeight]
  | 0, .query _ _, _, _, _, _ => by simp [sim0, sim1, badWeight]
  | d + 1, .query x branch, known, ys, hys, hd => by
    simp only [sim0, sim1, badWeight]
    cases hlk : lookupBits known x with
    | some y =>
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left _
        (sim1_le_sim0_add_badWeight s d (branch y) known ys hys (by omega))
    | none =>
      cases hlk2 : lookupBits known (xorBits x s) with
      | some y =>
        simp only []
        have h1 : (ys.length - d) * sim1 s d (branch y) known ys ≤ fallingFact ys.length (d + 1) := by
          rw [fallingFact_succ_right (by omega), Nat.mul_comm (fallingFact ys.length d)]
          exact Nat.mul_le_mul_left _ (sim1_le_fallingFact s d (branch y) known ys hys (by omega))
        exact Nat.le_trans h1 (Nat.le_add_left _ _)
      | none =>
        rw [← list_map_sum_add]
        apply list_map_sum_le
        intro y hy
        exact sim1_le_sim0_add_badWeight s d (branch y) ((x, y) :: known) (ys.erase y)
          (hys.erase y) (by rw [List.length_erase_of_mem hy]; omega)

private theorem count_lookup_xor_le_length {n : Nat} (x : Bits n)
    (known : List (Bits n × Bits n)) :
    sumOver n (fun s => if s ≠ zeroBits n ∧ (lookupBits known (xorBits x s)).isSome then 1 else 0) ≤
      known.length := by
  induction known with
  | nil =>
    simp only [lookupBits, Option.isSome_none, Bool.false_eq_true, and_false, ↓reduceIte,
      List.length_nil]
    rw [sumOver_zero]
    exact Nat.le_refl 0
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    simp only [List.length_cons]
    have hpt : ∀ s : Bits n,
        (if s ≠ zeroBits n ∧ (lookupBits ((k, v) :: rest) (xorBits x s)).isSome then 1 else 0) ≤
        (if s = xorBits x k then 1 else 0) +
        (if s ≠ zeroBits n ∧ (lookupBits rest (xorBits x s)).isSome then 1 else 0) := by
      intro s
      simp only [lookupBits]
      by_cases hxk : xorBits x s = k
      · have hs : s = xorBits x k := (xorBits_eq_iff x s k).mp hxk
        simp only [hs, ↓reduceIte]
        split <;> split <;> omega
      · simp [hxk]
    calc sumOver n (fun s =>
            if s ≠ zeroBits n ∧ (lookupBits ((k, v) :: rest) (xorBits x s)).isSome then 1 else 0)
        ≤ sumOver n (fun s =>
            (if s = xorBits x k then 1 else 0) +
            (if s ≠ zeroBits n ∧ (lookupBits rest (xorBits x s)).isSome then 1 else 0)) :=
          sumOver_le hpt
      _ = sumOver n (fun s => if s = xorBits x k then 1 else 0) +
          sumOver n (fun s => if s ≠ zeroBits n ∧ (lookupBits rest (xorBits x s)).isSome then 1 else 0) :=
          sumOver_add _ _
      _ = 1 + sumOver n (fun s =>
            if s ≠ zeroBits n ∧ (lookupBits rest (xorBits x s)).isSome then 1 else 0) := by
          rw [sumOver_ite_eq]
      _ ≤ 1 + rest.length := Nat.add_le_add_left ih 1
      _ = rest.length + 1 := Nat.add_comm 1 rest.length

private theorem sumOver_list_map_sum {n : Nat} {α : Type} (l : List α)
    (f : Bits n → α → Nat) :
    sumOver n (fun s => (l.map (fun a => f s a)).sum) =
    (l.map (fun a => sumOver n (fun s => f s a))).sum := by
  induction l with
  | nil => simp [sumOver_zero]
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, sumOver_add, ih]

/-- Exact integer collision-sum bound over all `2^n - 1` nonzero periods `s`:
    `2 * ∑_{s ≠ 0} badWeight s d T known ys ≤ (2 * |known| * d + d * (d - 1)) * fallingFact |ys| d`. -/
private theorem two_mul_sum_badWeight_le {n : Nat} :
    ∀ (d : Nat) (T : SimonQueryTree n Bool) (known : List (Bits n × Bits n))
      (ys : List (Bits n)),
      ys.Nodup → d ≤ ys.length →
      2 * sumOver n (fun s => if s = zeroBits n then 0 else badWeight s d T known ys) ≤
        (2 * known.length * d + d * (d - 1)) * fallingFact ys.length d
  | _, .leaf _, _, _, _, _ => by
    simp only [badWeight, ite_self, sumOver_zero, Nat.mul_zero]
    exact Nat.zero_le _
  | 0, .query _ _, _, _, _, _ => by
    simp only [badWeight, ite_self, sumOver_zero, Nat.mul_zero]
    exact Nat.zero_le _
  | d + 1, .query x branch, known, ys, hys, hd => by
    simp only [badWeight]
    cases hlk : lookupBits known x with
    | some y =>
      have hpull : sumOver n (fun s =>
          if s = zeroBits n then 0 else (ys.length - d) * badWeight s d (branch y) known ys) =
          (ys.length - d) * sumOver n (fun s =>
            if s = zeroBits n then 0 else badWeight s d (branch y) known ys) := by
        rw [← sumOver_mul_left]
        apply sumOver_congr; intro s; by_cases hs : s = zeroBits n <;> simp [hs]
      rw [hpull, ← Nat.mul_assoc, Nat.mul_comm 2 (ys.length - d), Nat.mul_assoc]
      have ih := two_mul_sum_badWeight_le d (branch y) known ys hys (by omega)
      rw [fallingFact_succ_right (by omega)]
      have hmono : 2 * known.length * d + d * (d - 1) ≤
          2 * known.length * (d + 1) + (d + 1) * d := by
        have h1 : d * (d - 1) ≤ (d + 1) * d := by
          calc d * (d - 1) ≤ d * (d + 1) := Nat.mul_le_mul_left d (by omega)
            _ = (d + 1) * d := Nat.mul_comm _ _
        have h2 : 2 * known.length * d ≤ 2 * known.length * (d + 1) :=
          Nat.mul_le_mul_left _ (by omega)
        omega
      calc (ys.length - d) * (2 * sumOver n (fun s =>
              if s = zeroBits n then 0 else badWeight s d (branch y) known ys))
          ≤ (ys.length - d) * ((2 * known.length * d + d * (d - 1)) * fallingFact ys.length d) :=
            Nat.mul_le_mul_left _ ih
        _ = (2 * known.length * d + d * (d - 1)) * (fallingFact ys.length d * (ys.length - d)) := by
            rw [← Nat.mul_assoc, Nat.mul_comm (ys.length - d), Nat.mul_assoc]
            congr 1; exact Nat.mul_comm _ _
        _ ≤ (2 * known.length * (d + 1) + (d + 1) * d) * (fallingFact ys.length d * (ys.length - d)) :=
            Nat.mul_le_mul_right _ hmono
    | none =>
      have hsplit : ∀ s : Bits n,
          (if s = zeroBits n then 0
           else match lookupBits known (xorBits x s) with
             | some _ => fallingFact ys.length (d + 1)
             | none => (ys.map (fun y => badWeight s d (branch y) ((x, y) :: known) (ys.erase y))).sum) ≤
          (if s ≠ zeroBits n ∧ (lookupBits known (xorBits x s)).isSome then fallingFact ys.length (d + 1) else 0) +
          (ys.map (fun y => if s = zeroBits n then 0
            else badWeight s d (branch y) ((x, y) :: known) (ys.erase y))).sum := by
        intro s
        by_cases hs : s = zeroBits n
        · simp [hs]
        · simp only [hs, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
          cases h2 : lookupBits known (xorBits x s) with
          | some _ => simp
          | none =>
            simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
            exact Nat.le_refl _
      have hsum_le : sumOver n (fun s =>
          if s = zeroBits n then 0
          else match lookupBits known (xorBits x s) with
            | some _ => fallingFact ys.length (d + 1)
            | none => (ys.map (fun y => badWeight s d (branch y) ((x, y) :: known) (ys.erase y))).sum) ≤
          sumOver n (fun s =>
            if s ≠ zeroBits n ∧ (lookupBits known (xorBits x s)).isSome then fallingFact ys.length (d + 1) else 0) +
          (ys.map (fun y => sumOver n (fun s =>
            if s = zeroBits n then 0 else badWeight s d (branch y) ((x, y) :: known) (ys.erase y)))).sum := by
        calc _ ≤ sumOver n (fun s =>
                (if s ≠ zeroBits n ∧ (lookupBits known (xorBits x s)).isSome then fallingFact ys.length (d + 1) else 0) +
                (ys.map (fun y => if s = zeroBits n then 0
                  else badWeight s d (branch y) ((x, y) :: known) (ys.erase y))).sum) :=
              sumOver_le hsplit
          _ = _ := by rw [sumOver_add, sumOver_list_map_sum]
      have hterm1 : sumOver n (fun s =>
          if s ≠ zeroBits n ∧ (lookupBits known (xorBits x s)).isSome then fallingFact ys.length (d + 1) else 0) ≤
          known.length * fallingFact ys.length (d + 1) := by
        have hrew : sumOver n (fun s =>
            if s ≠ zeroBits n ∧ (lookupBits known (xorBits x s)).isSome then fallingFact ys.length (d + 1) else 0) =
            fallingFact ys.length (d + 1) * sumOver n (fun s =>
              if s ≠ zeroBits n ∧ (lookupBits known (xorBits x s)).isSome then 1 else 0) := by
          rw [← sumOver_mul_left]
          apply sumOver_congr; intro s
          by_cases h : s ≠ zeroBits n ∧ (lookupBits known (xorBits x s)).isSome <;> simp [h]
        rw [hrew, Nat.mul_comm]
        exact Nat.mul_le_mul_right _ (count_lookup_xor_le_length x known)
      have hterm2 : 2 * (ys.map (fun y => sumOver n (fun s =>
            if s = zeroBits n then 0 else badWeight s d (branch y) ((x, y) :: known) (ys.erase y)))).sum ≤
          (2 * (known.length + 1) * d + d * (d - 1)) * fallingFact ys.length (d + 1) := by
        rw [← list_map_sum_mul_left]
        calc (ys.map (fun y => 2 * sumOver n (fun s =>
                if s = zeroBits n then 0 else badWeight s d (branch y) ((x, y) :: known) (ys.erase y)))).sum
            ≤ (ys.map (fun _ =>
                (2 * (known.length + 1) * d + d * (d - 1)) * fallingFact (ys.length - 1) d)).sum := by
              apply list_map_sum_le
              intro y hy
              have h := two_mul_sum_badWeight_le d (branch y) ((x, y) :: known) (ys.erase y)
                (hys.erase y) (by rw [List.length_erase_of_mem hy]; omega)
              simp only [List.length_cons] at h
              rw [List.length_erase_of_mem hy] at h
              exact h
          _ = ys.length * ((2 * (known.length + 1) * d + d * (d - 1)) * fallingFact (ys.length - 1) d) :=
              list_sum_const ys _
          _ = (2 * (known.length + 1) * d + d * (d - 1)) * fallingFact ys.length (d + 1) := by
              simp only [fallingFact]
              rw [← Nat.mul_assoc, Nat.mul_comm ys.length, Nat.mul_assoc]
      have halg : 2 * known.length + (2 * (known.length + 1) * d + d * (d - 1)) =
          2 * known.length * (d + 1) + (d + 1) * d := by
        have hdd : 2 * d + d * (d - 1) = (d + 1) * d := by
          cases d with
          | zero => rfl
          | succ k =>
            simp only [Nat.add_sub_cancel]
            rw [Nat.add_mul (k + 1) 1 (k + 1), Nat.one_mul, Nat.mul_add (k + 1) k 1, Nat.mul_one]
            omega
        have hk : 2 * (known.length + 1) * d = 2 * known.length * d + 2 * d := by
          rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
        have hk2 : 2 * known.length * (d + 1) = 2 * known.length * d + 2 * known.length := by
          rw [Nat.mul_add, Nat.mul_one]
        omega
      calc 2 * sumOver n (fun s =>
              if s = zeroBits n then 0
              else match lookupBits known (xorBits x s) with
                | some _ => fallingFact ys.length (d + 1)
                | none => (ys.map (fun y => badWeight s d (branch y) ((x, y) :: known) (ys.erase y))).sum)
          ≤ 2 * (sumOver n (fun s =>
              if s ≠ zeroBits n ∧ (lookupBits known (xorBits x s)).isSome then fallingFact ys.length (d + 1) else 0) +
            (ys.map (fun y => sumOver n (fun s =>
              if s = zeroBits n then 0 else badWeight s d (branch y) ((x, y) :: known) (ys.erase y)))).sum) :=
            Nat.mul_le_mul_left 2 hsum_le
        _ = 2 * sumOver n (fun s =>
              if s ≠ zeroBits n ∧ (lookupBits known (xorBits x s)).isSome then fallingFact ys.length (d + 1) else 0) +
            2 * (ys.map (fun y => sumOver n (fun s =>
              if s = zeroBits n then 0 else badWeight s d (branch y) ((x, y) :: known) (ys.erase y)))).sum :=
            Nat.mul_add _ _ _
        _ ≤ 2 * (known.length * fallingFact ys.length (d + 1)) +
            (2 * (known.length + 1) * d + d * (d - 1)) * fallingFact ys.length (d + 1) :=
            Nat.add_le_add (Nat.mul_le_mul_left 2 hterm1) hterm2
        _ = (2 * known.length + (2 * (known.length + 1) * d + d * (d - 1))) * fallingFact ys.length (d + 1) := by
            rw [← Nat.mul_assoc, ← Nat.add_mul]
        _ = (2 * known.length * (d + 1) + (d + 1) * d) * fallingFact ys.length (d + 1) := by
            rw [halg]
        _ = (2 * known.length * (d + 1) + (d + 1) * (d + 1 - 1)) * fallingFact ys.length (d + 1) := by
            simp

/-! ### Yao Minimax Lower Bound for Randomized Classical Query Algorithms -/

/-- **Randomized Classical Query Lower Bound for Simon's Problem (Ω(2^(n/2))):**
    For every `n ≥ 2`, any randomized classical query algorithm `alg` with query
    budget `q` that decides Simon's problem with bounded error `≥ 2/3` on all
    valid Simon oracles must satisfy `3 * q * (q - 1) ≥ 2 * (2^n - 1)`
    (hence `q = Ω(2^(n/2))`). -/
theorem simon_classical_query_lower_bound {n q : Nat} (hn : 2 ≤ n)
    (alg : RandSimonQueryAlg n q) (hdec : DecidesSimonClassical alg) :
    2 * (2 ^ n - 1) ≤ 3 * q * (q - 1) := by
  by_cases hq : q ≤ 2 ^ (n - 1)
  · -- Core case: q ≤ 2^(n-1). Use exact Yao minimax over D_0 and D_s.
    set F := fallingFact (2 ^ n) q
    have hpow_le : 2 ^ (n - 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (Nat.sub_le n 1)
    have hFpos : 0 < F := fallingFact_pos (Nat.le_trans hq hpow_le)
    have hWpos : 0 < alg.totalWeight := alg.totalWeight_pos
    let W0 := (alg.support.map (fun p => p.1 * sim0 q p.2 [] (allBits n))).sum
    let W1 : Bits n → Nat := fun s =>
      (alg.support.map (fun p => p.1 * sim1 s q p.2 [] (allBits n))).sum
    -- Step 1: Average D_0 bound: 3 * W0 ≤ alg.totalWeight * F
    have hD0 : 3 * W0 ≤ alg.totalWeight * F := by
      let N0 := fallingFact (2 ^ n) (2 ^ n)
      have hN0pos : 0 < N0 := fallingFact_pos (Nat.le_refl _)
      have hsum_f : ((allBijections n).map (fun f => 3 * alg.acceptWeight f)).sum ≤
          ((allBijections n).map (fun _ => alg.totalWeight)).sum := by
        apply list_map_sum_le
        intro f hf
        exact hdec.1 f (allBijections_isOneToOne hf)
      have hrhs : ((allBijections n).map (fun _ => alg.totalWeight)).sum = N0 * alg.totalWeight := by
        rw [list_sum_const, allBijections_length]
      have hlhs : ((allBijections n).map (fun f => alg.acceptWeight f)).sum * F = W0 * N0 := by
        unfold RandSimonQueryAlg.acceptWeight
        rw [list_map_sum_swap, ← list_map_sum_mul_right]
        unfold W0
        rw [← list_map_sum_mul_right]
        apply list_map_sum_congr
        intro p hp
        have hcount : ((allBijections n).map (fun f => if p.2.eval f then p.1 else 0)).sum =
            p.1 * ((allBijections n).filter (fun f => p.2.eval f)).length := by
          have hgen : ∀ (l : List (Bits n → Bits n)) (c : Nat) (P : (Bits n → Bits n) → Bool),
              (l.map (fun f => if P f then c else 0)).sum = c * (l.filter P).length := by
            intro l c P
            induction l with
            | nil => simp
            | cons a rest ih =>
              simp only [List.map_cons, List.sum_cons, List.filter_cons]
              cases P a <;> simp [ih, Nat.add_comm, Nat.mul_add]
          exact hgen _ _ _
        rw [hcount, Nat.mul_assoc]
        have hcorr := count_allInjections_eq_sim0 q p.2 [] (allBits n) (allBits n)
          (alg.depth_le p hp) (allBits_nodup n) (allBits_nodup n)
          (by rw [allBits_length]; exact Nat.le_trans hq hpow_le)
          (Nat.le_refl _) (fun u _ => mem_allBits u)
        rw [allBits_length] at hcorr
        unfold allBijections
        change p.1 * (((allInjections (allBits n) (allBits n)).filter (fun f => p.2.eval (extendBijection [] f))).length * fallingFact (2 ^ n) q) =
          p.1 * sim0 q p.2 [] (allBits n) * fallingFact (2 ^ n) (2 ^ n)
        rw [hcorr, ← Nat.mul_assoc]
      rw [list_map_sum_mul_left, hrhs] at hsum_f
      have hmul : 3 * W0 * N0 ≤ alg.totalWeight * F * N0 := by
        calc 3 * W0 * N0 = 3 * (W0 * N0) := Nat.mul_assoc 3 W0 N0
          _ = 3 * (((allBijections n).map (fun f => alg.acceptWeight f)).sum * F) := by rw [hlhs]
          _ = (3 * ((allBijections n).map (fun f => alg.acceptWeight f)).sum) * F :=
              (Nat.mul_assoc _ _ _).symm
          _ ≤ (N0 * alg.totalWeight) * F := Nat.mul_le_mul_right F hsum_f
          _ = alg.totalWeight * F * N0 := by
              rw [Nat.mul_comm N0 alg.totalWeight, Nat.mul_assoc, Nat.mul_comm N0 F, ← Nat.mul_assoc]
      exact Nat.le_of_mul_le_mul_right hmul hN0pos
    -- Step 2: For every nonzero s, D_s bound: 2 * alg.totalWeight * F ≤ 3 * W1 s
    have hDs : ∀ (s : Bits n), s ≠ zeroBits n → 2 * alg.totalWeight * F ≤ 3 * W1 s := by
      intro s hs
      let N1 := fallingFact (2 ^ n) (2 ^ (n - 1))
      have hN1pos : 0 < N1 := fallingFact_pos hpow_le
      have hsum_f : ((allTwoToOne s hs).map (fun _ => 2 * alg.totalWeight)).sum ≤
          ((allTwoToOne s hs).map (fun f => 3 * alg.acceptWeight f)).sum := by
        apply list_map_sum_le
        intro f hf
        exact hdec.2 s f (allTwoToOne_isTwoToOne hs hf)
      have hlhs_f : ((allTwoToOne s hs).map (fun _ => 2 * alg.totalWeight)).sum =
          N1 * (2 * alg.totalWeight) := by
        rw [list_sum_const, allTwoToOne_length]
      have hrhs_f : ((allTwoToOne s hs).map (fun f => alg.acceptWeight f)).sum * F = W1 s * N1 := by
        unfold RandSimonQueryAlg.acceptWeight
        rw [list_map_sum_swap, ← list_map_sum_mul_right]
        unfold W1
        rw [← list_map_sum_mul_right]
        apply list_map_sum_congr
        intro p hp
        have hcount : ((allTwoToOne s hs).map (fun f => if p.2.eval f then p.1 else 0)).sum =
            p.1 * ((allTwoToOne s hs).filter (fun f => p.2.eval f)).length := by
          have hgen : ∀ (l : List (Bits n → Bits n)) (c : Nat) (P : (Bits n → Bits n) → Bool),
              (l.map (fun f => if P f then c else 0)).sum = c * (l.filter P).length := by
            intro l c P
            induction l with
            | nil => simp
            | cons a rest ih =>
              simp only [List.map_cons, List.sum_cons, List.filter_cons]
              cases P a <;> simp [ih, Nat.add_comm, Nat.mul_add]
          exact hgen _ _ _
        rw [hcount, Nat.mul_assoc]
        unfold allTwoToOne
        rw [list_length_filter_map]
        have hext : ∀ g : Bits n → Bits n,
            liftTwoToOne s hs g = extendTwoToOne s hs [] g := by
          intro g; funext u; rfl
        have hfilt : ((allInjections (cosetReps s hs) (allBits n)).filter
            (fun g => p.2.eval (liftTwoToOne s hs g))).length =
            ((allInjections (cosetReps s hs) (allBits n)).filter
              (fun g => p.2.eval (extendTwoToOne s hs [] g))).length := rfl
        rw [hfilt]
        have hcorr := count_allTwoToOne_eq_sim1 s hs q p.2 [] (cosetReps s hs) (allBits n)
          (alg.depth_le p hp) (cosetReps_nodup s hs) (allBits_nodup n)
          (by rw [cosetReps_length s hs]; exact hq)
          (by rw [cosetReps_length s hs, allBits_length]; exact hpow_le)
          (fun u _ _ => cosetRep_mem_cosetReps s hs u)
        rw [allBits_length, cosetReps_length s hs] at hcorr
        change p.1 * (((allInjections (cosetReps s hs) (allBits n)).filter
          (fun g => p.2.eval (extendTwoToOne s hs [] g))).length * F) =
          p.1 * sim1 s q p.2 [] (allBits n) * N1
        rw [hcorr, ← Nat.mul_assoc]
      rw [hlhs_f, list_map_sum_mul_left] at hsum_f
      have hmul : 2 * alg.totalWeight * F * N1 ≤ 3 * W1 s * N1 := by
        calc 2 * alg.totalWeight * F * N1
            = (N1 * (2 * alg.totalWeight)) * F := by
              rw [Nat.mul_comm N1 (2 * alg.totalWeight), Nat.mul_assoc, Nat.mul_comm F N1, ← Nat.mul_assoc]
          _ ≤ (3 * ((allTwoToOne s hs).map (fun f => alg.acceptWeight f)).sum) * F :=
              Nat.mul_le_mul_right F hsum_f
          _ = 3 * (((allTwoToOne s hs).map (fun f => alg.acceptWeight f)).sum * F) :=
              Nat.mul_assoc _ _ _
          _ = 3 * (W1 s * N1) := by rw [hrhs_f]
          _ = 3 * W1 s * N1 := (Nat.mul_assoc _ _ _).symm
      exact Nat.le_of_mul_le_mul_right hmul hN1pos
    -- Step 3: Combine D_0, D_s, and the collision bound over all 2^n - 1 nonzero s
    have hgap_s : ∀ s : Bits n, s ≠ zeroBits n →
        alg.totalWeight * F ≤
          3 * (alg.support.map (fun p => p.1 * badWeight s q p.2 [] (allBits n))).sum := by
      intro s hs
      have h1 := hDs s hs
      have h2f : 2 * alg.totalWeight * F = 2 * (alg.totalWeight * F) := Nat.mul_assoc 2 alg.totalWeight F
      have hW1_le : W1 s ≤ W0 +
          (alg.support.map (fun p => p.1 * badWeight s q p.2 [] (allBits n))).sum := by
        unfold W1 W0
        rw [← list_map_sum_add]
        apply list_map_sum_le
        intro p _
        rw [← Nat.mul_add]
        exact Nat.mul_le_mul_left p.1
          (sim1_le_sim0_add_badWeight s q p.2 [] (allBits n) (allBits_nodup n)
            (by rw [allBits_length]; exact Nat.le_trans hq hpow_le))
      omega
    -- Sum hgap_s over all nonzero s
    have hsum_gap : (2 ^ n - 1) * (alg.totalWeight * F) ≤
        3 * sumOver n (fun s => if s = zeroBits n then 0 else
          (alg.support.map (fun p => p.1 * badWeight s q p.2 [] (allBits n))).sum) := by
      have hsum_nz : sumOver n (fun s => if s = zeroBits n then 0 else alg.totalWeight * F) =
          (2 ^ n - 1) * (alg.totalWeight * F) := by
        have hadd := sumOver_add
          (fun s : Bits n => if s = zeroBits n then alg.totalWeight * F else 0)
          (fun s : Bits n => if s = zeroBits n then 0 else alg.totalWeight * F)
        have htot : sumOver n (fun s : Bits n =>
            (if s = zeroBits n then alg.totalWeight * F else 0) +
            (if s = zeroBits n then 0 else alg.totalWeight * F)) =
            2 ^ n * (alg.totalWeight * F) := by
          rw [sumOver_congr (g := fun _ => alg.totalWeight * F) (fun s => by
            by_cases hs : s = zeroBits n <;> simp [hs])]
          rw [sumOver_const, Nat.mul_comm]
        rw [htot, sumOver_ite_eq] at hadd
        have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
        have hsub : (2 ^ n - 1) * (alg.totalWeight * F) + alg.totalWeight * F =
            2 ^ n * (alg.totalWeight * F) := by
          rw [Nat.sub_mul, Nat.one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hpos)]
        omega
      rw [← hsum_nz, ← sumOver_mul_left]
      apply sumOver_le
      intro s
      by_cases hs : s = zeroBits n
      · simp [hs]
      · simp only [hs, ↓reduceIte]
        exact hgap_s s hs
    -- Bound 2 * sumOver_s (sum_p p.1 * badWeight) ≤ q * (q - 1) * alg.totalWeight * F
    have hsum_bad : 2 * sumOver n (fun s => if s = zeroBits n then 0 else
          (alg.support.map (fun p => p.1 * badWeight s q p.2 [] (allBits n))).sum) ≤
        q * (q - 1) * (alg.totalWeight * F) := by
      have hswap : sumOver n (fun s => if s = zeroBits n then 0 else
            (alg.support.map (fun p => p.1 * badWeight s q p.2 [] (allBits n))).sum) =
          (alg.support.map (fun p => p.1 * sumOver n (fun s =>
            if s = zeroBits n then 0 else badWeight s q p.2 [] (allBits n)))).sum := by
        rw [list_map_sum_congr (g := fun p => sumOver n (fun s =>
          p.1 * (if s = zeroBits n then 0 else badWeight s q p.2 [] (allBits n))))
          (fun p _ => (sumOver_mul_left p.1 _).symm)]
        rw [← sumOver_list_map_sum]
        apply sumOver_congr; intro s
        by_cases hs : s = zeroBits n
        · simp only [hs, ↓reduceIte]
          have hz : ∀ (l : List (Nat × SimonQueryTree n Bool)),
              (l.map (fun p => p.1 * 0)).sum = 0 := by
            intro l; induction l with
            | nil => rfl
            | cons _ _ ih => simp only [List.map_cons, List.sum_cons, Nat.mul_zero, Nat.zero_add]; exact ih
          exact (hz alg.support).symm
        · simp [hs]
      rw [hswap, ← list_map_sum_mul_left]
      calc (alg.support.map (fun p => 2 * (p.1 * sumOver n (fun s =>
              if s = zeroBits n then 0 else badWeight s q p.2 [] (allBits n))))).sum
          ≤ (alg.support.map (fun p => p.1 * (q * (q - 1) * F))).sum := by
            apply list_map_sum_le
            intro p _
            rw [← Nat.mul_assoc, Nat.mul_comm 2 p.1, Nat.mul_assoc]
            apply Nat.mul_le_mul_left p.1
            have hb := two_mul_sum_badWeight_le q p.2 [] (allBits n) (allBits_nodup n)
              (by rw [allBits_length]; exact Nat.le_trans hq hpow_le)
            simp only [List.length_nil, Nat.mul_zero, Nat.zero_mul, Nat.zero_add, allBits_length] at hb
            exact hb
        _ = (alg.support.map (fun p => p.1 * (q * (q - 1) * F))).sum := rfl
        _ = alg.totalWeight * (q * (q - 1) * F) := by
            unfold RandSimonQueryAlg.totalWeight
            rw [list_map_sum_mul_right]
        _ = q * (q - 1) * (alg.totalWeight * F) := by
            rw [← Nat.mul_assoc, Nat.mul_comm alg.totalWeight (q * (q - 1)), Nat.mul_assoc]
    -- Final cancellation of positive factor alg.totalWeight * F
    have hfinal : (2 * (2 ^ n - 1)) * (alg.totalWeight * F) ≤
        (3 * q * (q - 1)) * (alg.totalWeight * F) := by
      calc (2 * (2 ^ n - 1)) * (alg.totalWeight * F)
          = 2 * ((2 ^ n - 1) * (alg.totalWeight * F)) := Nat.mul_assoc _ _ _
        _ ≤ 2 * (3 * sumOver n (fun s => if s = zeroBits n then 0 else
              (alg.support.map (fun p => p.1 * badWeight s q p.2 [] (allBits n))).sum)) :=
            Nat.mul_le_mul_left 2 hsum_gap
        _ = 3 * (2 * sumOver n (fun s => if s = zeroBits n then 0 else
              (alg.support.map (fun p => p.1 * badWeight s q p.2 [] (allBits n))).sum)) := by
            rw [← Nat.mul_assoc, Nat.mul_comm 2 3, Nat.mul_assoc]
        _ ≤ 3 * (q * (q - 1) * (alg.totalWeight * F)) :=
            Nat.mul_le_mul_left 3 hsum_bad
        _ = (3 * q * (q - 1)) * (alg.totalWeight * F) := by
            rw [← Nat.mul_assoc 3 (q * (q - 1)), ← Nat.mul_assoc 3 q (q - 1)]
    exact Nat.le_of_mul_le_mul_right hfinal (Nat.mul_pos hWpos hFpos)
  · -- Trivial case: q > 2^(n-1), so q ≥ 2^(n-1) + 1 and 3*q*(q-1) ≥ 2*(2^n - 1).
    have hq1 : 2 ^ (n - 1) + 1 ≤ q := by omega
    have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := by
      cases n with
      | zero => omega
      | succ k => simp only [Nat.add_sub_cancel, Nat.pow_succ]; omega
    have hge2 : 2 ≤ 2 ^ (n - 1) := by
      have h1 : 1 ≤ n - 1 := by omega
      have hp := Nat.pow_le_pow_right (n := 2) (by omega) h1
      simpa using hp
    have hmul : (2 ^ (n - 1) + 1) * 2 ^ (n - 1) ≤ q * (q - 1) :=
      Nat.mul_le_mul hq1 (by omega)
    have hquad : 2 * 2 ^ (n - 1) ≤ (2 ^ (n - 1) + 1) * 2 ^ (n - 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have h3 : 3 * q * (q - 1) = 3 * (q * (q - 1)) := Nat.mul_assoc 3 q (q - 1)
    omega

/-! ## Section 5: Combined Exponential Quantum–Classical Separation -/

/-- **Simon's Problem Exponential Separation (`O(n)` Quantum vs. `Ω(2^(n/2))` Classical):**
    For every `n ≥ 2`:
    1. (**Quantum Decision, `n + 2` queries**) The `(n + 2)`-query quantum Simon
       algorithm accepts every 2-to-1 oracle with probability `1` and rejects every
       1-to-1 oracle with probability `≥ 3/4 > 2/3`.
    2. (**Quantum Period Recovery, `n + 2` queries**) On every 2-to-1 oracle with
       hidden period `s ≠ 0`, the same `n + 2` quantum queries uniquely recover `s`
       with probability `≥ 3/4 > 2/3`.
    3. (**Randomized Classical Lower Bound, `Ω(2^(n/2))` queries**) Any randomized
       classical query algorithm deciding Simon's problem with bounded error `≥ 2/3`
       requires `3 * q * (q - 1) ≥ 2 * (2^n - 1)`. -/
theorem simon_exponential_separation {n : Nat} (hn : 2 ≤ n) :
    (∀ (s : Bits n) (f : Bits n → Bits n), IsTwoToOneWithPeriod s f →
      simonQuantumAcceptWeight f (n + 2) = (2 ^ (2 * n)) ^ (n + 2)) ∧
    (∀ (f : Bits n → Bits n), IsOneToOne f →
      4 * simonQuantumAcceptWeight f (n + 2) ≤ (2 ^ (2 * n)) ^ (n + 2)) ∧
    (∀ (s : Bits n) (f : Bits n → Bits n), IsTwoToOneWithPeriod s f →
      4 * simonQuantumRecoveryWeight f s (n + 2) ≥ 3 * (2 ^ (2 * n)) ^ (n + 2)) ∧
    (∀ (q : Nat) (alg : RandSimonQueryAlg n q), DecidesSimonClassical alg →
      2 * (2 ^ n - 1) ≤ 3 * q * (q - 1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s f hf; exact simon_quantum_decision_two_to_one hf (n + 2)
  · intro f hf; exact (simon_quantum_decision_one_to_one hf).1
  · intro s f hf; exact (simon_quantum_period_recovery hf).1
  · intro q alg hdec; exact simon_classical_query_lower_bound hn alg hdec

end PvsBQP.Simon
