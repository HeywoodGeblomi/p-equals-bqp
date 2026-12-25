import CliffordSimulation
import ReduceHUniform

/-!
# Exact Heisenberg Pauli-Branching Classical Simulation of `O(log n)`-Toffoli Circuits

What is proved here (core Lean 4.35.0 only, zero `sorry`, standard axioms):

* **Exact Pauli-branching Heisenberg simulator** for the full universal gate set
  `{X, CNOT, Toffoli, H}`:
  * `conjGateBranch`: conjugates any real Pauli string `Z^z X^x` by `X`, `CNOT`, `H`
    (1 term, reusing `CliffordSimulation.conjGate`) or `Toffoli(a, b, t)` (at most 4
    integer-weighted real Pauli terms at uniform integer scale `2`, including the
    degenerate `a = b` CNOT case).
  * `obsExp_conjObsGates`: exact identity
    `2^(toffoliCount gs) * obsExp obs (evalQGates gs st).amp = 2^(hCount gs) * obsExp (conjObsGates gs obs) st.amp`.
  * `logToffoliSimAccept`: exact classical decision procedure for **every**
    `QuantumCircuit n` (arbitrary Hadamard count and arbitrary Toffoli count); the
    `2^(hCount)` Hadamard norm factor cancels completely from the acceptance inequality.
  * `logToffoliSimAccept_iff`: unconditional equivalence
    `logToffoliSimAccept c x = true ↔ accepts (runQuantum c x) c.output`.
* **Polynomial cost on `LogToffoli` families** (strictly generalizing `CliffordSimulation`):
  * `LogToffoli f`: `∃ c d, ∀ n, toffoliCount (f n).gates ≤ c * Nat.log2 n + d`.
  * `toffoliFree_logToffoli`: every Toffoli-free family is `LogToffoli`.
  * `logToffoliSimCost`, `logToffoliSimCost_le`, `logToffoliSimCost_poly`: explicit
    execution-trace cost bound `≤ 4 * (n + ancillas + 1) * (|gates| + 1) * 4^(toffoliCount)`,
    giving `PolyBounded` cost for every polynomial-size `LogToffoli` family (independent
    of Hadamard count).
  * `logToffoli_bqp_classical`: every `BQP U` language decided by a polynomial-size
    `LogToffoli` family is decided by `logToffoliSimAccept` with polynomial
    `logToffoliSimCost`.
* **Structural & complexity-theoretic consequences**:
  * `irreducibleHadamardCompression_iff_P_eq_BQP`: packages the exact equivalence
    `SparseHadamardAttack.IrreducibleHadamardCompressionOpen ↔ P_eq_BQP_uniform`.
  * `LogToffoliConjecture` & `LogToffoliSimGap` & `P_eq_BQP_of_logToffoliConjecture`.
  * **Sharp contrast with `SparseHadamardConjecture` (unconditional refutation)**:
    `innerProd_toffoli_lower_bound` proves that every `{X, CNOT, Toffoli, H}` circuit
    deciding the mod-2 inner-product language `innerProdLang` on length `2 * k` must satisfy
    `2 ^ k ≤ 3 * 2 ^ (toffoliCount c.gates)` (an unconditional `Ω(n)` Toffoli lower bound
    via the Pauli `L1` weight bound `≤ 4^t` and the bent-function Fourier identity),
    yielding `innerProd_not_logToffoli` (no `LogToffoli` family decides `innerProdLang`,
    even non-uniformly).
-/

namespace PvsBQP

private theorem get_cons_zero' {m : Nat} (b : Bool) (bs : Bits m) :
    (Bits.cons b bs).get 0 = b := rfl
private theorem get_cons_succ' {m : Nat} (b : Bool) (bs : Bits m) (j : Fin m) :
    (Bits.cons b bs).get j.succ = bs.get j := rfl
private theorem set_cons_zero' {m : Nat} (b : Bool) (bs : Bits m) (v : Bool) :
    (Bits.cons b bs).set 0 v = .cons v bs := rfl
private theorem set_cons_succ' {m : Nat} (b : Bool) (bs : Bits m) (j : Fin m) (v : Bool) :
    (Bits.cons b bs).set j.succ v = .cons b (bs.set j v) := rfl
private theorem flip_cons_zero' {m : Nat} (b : Bool) (bs : Bits m) :
    (Bits.cons b bs).flip 0 = .cons (!b) bs := rfl

/-! ## 1. Integer sums over `Bits m` and Pauli expectation values -/

/-- Exact integer sum over all `2^m` computational basis states. -/
def sumOverInt : (m : Nat) → (Bits m → Int) → Int
  | 0, f => f .nil
  | m + 1, f =>
    sumOverInt m (fun bs => f (.cons false bs)) +
    sumOverInt m (fun bs => f (.cons true bs))

theorem sumOverInt_congr {m : Nat} {f g : Bits m → Int} (h : ∀ bs, f bs = g bs) :
    sumOverInt m f = sumOverInt m g := by
  induction m with
  | zero => exact h .nil
  | succ m ih =>
    simp only [sumOverInt]
    rw [ih (fun bs => h (.cons false bs)), ih (fun bs => h (.cons true bs))]

theorem sumOverInt_zero {m : Nat} : sumOverInt m (fun _ => 0) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [sumOverInt, ih]

theorem sumOverInt_const {m : Nat} (a : Int) :
    sumOverInt m (fun _ => a) = (2 ^ m : Nat) * a := by
  induction m with
  | zero => simp [sumOverInt]
  | succ m ih =>
    simp only [sumOverInt, ih, Nat.pow_succ, Int.natCast_mul]
    grind

theorem sumOverInt_add {m : Nat} (f g : Bits m → Int) :
    sumOverInt m (fun bs => f bs + g bs) = sumOverInt m f + sumOverInt m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumOverInt, ih]
    omega

theorem sumOverInt_sub {m : Nat} (f g : Bits m → Int) :
    sumOverInt m (fun bs => f bs - g bs) = sumOverInt m f - sumOverInt m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumOverInt, ih]
    omega

theorem sumOverInt_mul_left {m : Nat} (a : Int) (f : Bits m → Int) :
    sumOverInt m (fun bs => a * f bs) = a * sumOverInt m f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumOverInt, ih, Int.mul_add]

theorem sumOverInt_le {m : Nat} {f g : Bits m → Int} (h : ∀ bs, f bs ≤ g bs) :
    sumOverInt m f ≤ sumOverInt m g := by
  induction m with
  | zero => exact h .nil
  | succ m ih =>
    simp only [sumOverInt]
    have h0 := ih (fun bs => h (.cons false bs))
    have h1 := ih (fun bs => h (.cons true bs))
    omega

theorem sumOverInt_ite_eq {m : Nat} (target : Bits m) (v : Int) :
    sumOverInt m (fun bs => if bs = target then v else 0) = v := by
  induction target with
  | nil => rfl
  | cons b rest ih =>
    simp only [sumOverInt]
    cases b with
    | false =>
      have h0 : sumOverInt _ (fun bs => if Bits.cons false bs = Bits.cons false rest then v else 0) = v := by
        rw [sumOverInt_congr (g := fun bs => if bs = rest then v else 0) (fun bs => by simp)]
        exact ih
      have h1 : sumOverInt _ (fun bs => if Bits.cons true bs = Bits.cons false rest then v else 0) = 0 := by
        rw [sumOverInt_congr (g := fun _ => 0) (fun bs => by simp)]
        exact sumOverInt_zero
      rw [h0, h1, Int.add_zero]
    | true =>
      have h0 : sumOverInt _ (fun bs => if Bits.cons false bs = Bits.cons true rest then v else 0) = 0 := by
        rw [sumOverInt_congr (g := fun _ => 0) (fun bs => by simp)]
        exact sumOverInt_zero
      have h1 : sumOverInt _ (fun bs => if Bits.cons true bs = Bits.cons true rest then v else 0) = v := by
        rw [sumOverInt_congr (g := fun bs => if bs = rest then v else 0) (fun bs => by simp)]
        exact ih
      rw [h0, h1, Int.zero_add]

theorem sumOverInt_nat_cast {m : Nat} (f : Bits m → Nat) :
    sumOverInt m (fun bs => (f bs : Int)) = (sumOver m f : Int) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumOverInt, sumOver, ih, Int.natCast_add]

/-- Conditional single-bit flip preserves `sumOverInt` whenever the condition does not
    depend on the flipped bit `t`. Unifies `X`, `CNOT`, and `Toffoli`. -/
theorem sumOverInt_condFlip {m : Nat} (t : Fin m) (cond : Bits m → Bool)
    (hcond : ∀ bs, cond (bs.flip t) = cond bs) (f : Bits m → Int) :
    sumOverInt m (fun bs => f (if cond bs then bs.flip t else bs)) = sumOverInt m f := by
  induction m with
  | zero => exact Fin.elim0 t
  | succ m ih =>
    cases t using Fin.cases with
    | zero =>
      simp only [sumOverInt]
      have heq : ∀ bs : Bits m, cond (.cons true bs) = cond (.cons false bs) := by
        intro bs
        exact hcond (.cons false bs)
      have hsum :
          sumOverInt m (fun bs => f (if cond (.cons false bs) then Bits.flip (.cons false bs) 0 else .cons false bs)) +
          sumOverInt m (fun bs => f (if cond (.cons true bs) then Bits.flip (.cons true bs) 0 else .cons true bs)) =
          sumOverInt m (fun bs => f (.cons false bs)) +
          sumOverInt m (fun bs => f (.cons true bs)) := by
        rw [← sumOverInt_add, ← sumOverInt_add]
        apply sumOverInt_congr
        intro bs
        rw [heq bs]
        cases cond (.cons false bs) with
        | false => rfl
        | true =>
          simp only [↓reduceIte, flip_cons_zero', Bool.not_false, Bool.not_true]
          exact Int.add_comm _ _
      exact hsum
    | succ j =>
      simp only [sumOverInt]
      have h0 : ∀ bs : Bits m,
          cond (.cons false (bs.flip j)) = cond (.cons false bs) := fun bs =>
        hcond (.cons false bs)
      have h1 : ∀ bs : Bits m,
          cond (.cons true (bs.flip j)) = cond (.cons true bs) := fun bs =>
        hcond (.cons true bs)
      have e0 : (fun bs : Bits m =>
          f (if cond (.cons false bs) then Bits.flip (.cons false bs) j.succ else .cons false bs)) =
          (fun bs : Bits m =>
          f (.cons false (if cond (.cons false bs) then bs.flip j else bs))) := by
        funext bs; cases cond (.cons false bs) <;> rfl
      have e1 : (fun bs : Bits m =>
          f (if cond (.cons true bs) then Bits.flip (.cons true bs) j.succ else .cons true bs)) =
          (fun bs : Bits m =>
          f (.cons true (if cond (.cons true bs) then bs.flip j else bs))) := by
        funext bs; cases cond (.cons true bs) <;> rfl
      rw [e0, e1, ih j (fun bs => cond (.cons false bs)) h0 (fun bs => f (.cons false bs)),
          ih j (fun bs => cond (.cons true bs)) h1 (fun bs => f (.cons true bs))]

theorem sumOverInt_flip {m : Nat} (t : Fin m) (f : Bits m → Int) :
    sumOverInt m (fun bs => f (bs.flip t)) = sumOverInt m f := by
  simpa using sumOverInt_condFlip t (fun _ => true) (fun _ => rfl) f

theorem sumOverInt_cnot {m : Nat} (c t : Fin m) (hct : c ≠ t) (f : Bits m → Int) :
    sumOverInt m (fun bs => f (cnotBit c t bs)) = sumOverInt m f := by
  unfold cnotBit
  exact sumOverInt_condFlip t (fun bs => bs.get c)
    (fun bs => by rw [Bits.get_flip]; simp [hct]) f

theorem sumOverInt_toffoli {m : Nat} (c1 c2 t : Fin m) (h1 : c1 ≠ t) (h2 : c2 ≠ t)
    (f : Bits m → Int) :
    sumOverInt m (fun bs => f (toffoliBit c1 c2 t bs)) = sumOverInt m f := by
  unfold toffoliBit
  exact sumOverInt_condFlip t (fun bs => bs.get c1 && bs.get c2)
    (fun bs => by rw [Bits.get_flip, Bits.get_flip]; simp [h1, h2]) f

/-- Unnormalized Hadamard doubles the integer inner product `∑ u(bs) v(bs)`. -/
theorem sumOverInt_hadamard_inner {m : Nat} (t : Fin m) (u v : Bits m → Int) :
    sumOverInt m (fun bs => gateAmp (.h t) u bs * gateAmp (.h t) v bs) =
    2 * sumOverInt m (fun bs => u bs * v bs) := by
  induction m with
  | zero => exact Fin.elim0 t
  | succ m ih =>
    cases t using Fin.cases with
    | zero =>
      simp only [sumOverInt]
      rw [← sumOverInt_add, ← sumOverInt_add, ← sumOverInt_mul_left]
      apply sumOverInt_congr
      intro bs
      simp only [gateAmp, applyQGate, get_cons_zero', set_cons_zero',
        Bool.false_eq_true, ↓reduceIte]
      grind
    | succ j =>
      simp only [sumOverInt]
      have e0 : (fun bs : Bits m =>
          gateAmp (.h j.succ) u (.cons false bs) * gateAmp (.h j.succ) v (.cons false bs)) =
          (fun bs : Bits m =>
          gateAmp (.h j) (fun s => u (.cons false s)) bs *
          gateAmp (.h j) (fun s => v (.cons false s)) bs) := by
        funext bs; simp only [gateAmp, applyQGate, get_cons_succ', set_cons_succ']; rfl
      have e1 : (fun bs : Bits m =>
          gateAmp (.h j.succ) u (.cons true bs) * gateAmp (.h j.succ) v (.cons true bs)) =
          (fun bs : Bits m =>
          gateAmp (.h j) (fun s => u (.cons true s)) bs *
          gateAmp (.h j) (fun s => v (.cons true s)) bs) := by
        funext bs; simp only [gateAmp, applyQGate, get_cons_succ', set_cons_succ']; rfl
      rw [e0, e1, ih j (fun s => u (.cons false s)) (fun s => v (.cons false s)),
          ih j (fun s => u (.cons true s)) (fun s => v (.cons true s)), Int.mul_add]

/-- Unnormalized expectation value `⟨f | P | f⟩ = ∑_{bs} f(bs) · (P f)(bs)`. -/
def pauliExp {m : Nat} (p : Pauli m) (f : Bits m → Int) : Int :=
  sumOverInt m (fun bs => f bs * applyPauli p f bs)

theorem int_mul_self_eq_natAbs_sq (a : Int) : a * a = ((a.natAbs ^ 2 : Nat) : Int) := by
  rw [Nat.pow_two, Int.natCast_mul]
  cases a <;> simp [Int.natAbs] <;> grind

/-- `⟨st | Z_out | st⟩ = ‖st‖² - 2 · acceptWeight(st, out)`. -/
theorem pauliExp_pauliZ {m : Nat} (st : QState m) (out : Fin m) :
    pauliExp (pauliZ out) st.amp =
    (stateNormSq st : Int) - 2 * (acceptWeight st out : Int) := by
  unfold pauliExp stateNormSq acceptWeight
  rw [← sumOverInt_nat_cast, ← sumOverInt_nat_cast, ← sumOverInt_mul_left, ← sumOverInt_sub]
  apply sumOverInt_congr
  intro bs
  simp only [applyPauli, pauliZ, xorBits_false, Bool.false_xor, bitDot_single_left]
  cases bs.get out with
  | false =>
    simp only [sgn_false, Int.one_mul, Bool.false_eq_true, ↓reduceIte, int_mul_self_eq_natAbs_sq]
    omega
  | true =>
    simp only [sgn_true, ↓reduceIte]
    have hmul : st.amp bs * (-1 * st.amp bs) = -(st.amp bs * st.amp bs) := by grind
    rw [hmul, int_mul_self_eq_natAbs_sq]
    omega

/-- Exact expectation `⟨s | P | s⟩ ∈ {-1, 0, +1}` of a Pauli on a computational basis state. -/
def evalPauliBasis {m : Nat} (p : Pauli m) (s : Bits m) : Int :=
  if (List.finRange m).any (fun j => p.x j) then 0
  else sgn (xor p.sign (bitDot p.z s.get))

theorem xorBits_eq_self_iff {m : Nat} (s : Bits m) (x : Fin m → Bool) :
    xorBits s x = s ↔ ∀ j : Fin m, x j = false := by
  constructor
  · intro h j
    have hj := congrArg (fun bs => bs.get j) h
    rw [xorBits_get] at hj
    cases s.get j <;> cases hx : x j <;> simp_all
  · intro h
    apply Bits.ext
    intro j
    rw [xorBits_get, h j, Bool.xor_false]

theorem pauliExp_basisState {m : Nat} (p : Pauli m) (s : Bits m) :
    pauliExp p (basisState s).amp = evalPauliBasis p s := by
  unfold pauliExp evalPauliBasis basisState
  have hfun : (fun bs : Bits m =>
      (if bs = s then (1 : Int) else 0) * applyPauli p (fun u => if u = s then 1 else 0) bs) =
      (fun bs : Bits m => if bs = s then
        sgn (xor p.sign (bitDot p.z s.get)) * (if xorBits s p.x = s then 1 else 0) else 0) := by
    funext bs
    by_cases h : bs = s
    · subst h; simp [applyPauli]
    · simp [h]
  rw [hfun, sumOverInt_ite_eq]
  cases hany : (List.finRange m).any (fun j => p.x j) with
  | true =>
    rw [List.any_eq_true] at hany
    obtain ⟨j, _, hj⟩ := hany
    have hne : xorBits s p.x ≠ s := by
      intro heq
      have hfalse := (xorBits_eq_self_iff s p.x).mp heq j
      rw [hj] at hfalse
      exact Bool.noConfusion hfalse
    simp [hne]
  | false =>
    have hall : ∀ j : Fin m, p.x j = false := by
      intro j
      cases hx : p.x j with
      | false => rfl
      | true =>
        have ht : (List.finRange m).any (fun k => p.x k) = true := by
          rw [List.any_eq_true]; exact ⟨j, List.mem_finRange j, hx⟩
        rw [ht] at hany
        exact Bool.noConfusion hany
    have heq : xorBits s p.x = s := (xorBits_eq_self_iff s p.x).mpr hall
    simp [heq]

/-! ## 2. Exact Pauli-branching conjugation for `{X, CNOT, Toffoli, H}` -/

/-- An integer-weighted real Pauli term `w · P`. -/
abbrev PauliTerm (m : Nat) := Int × Pauli m

/-- A linear combination of real Pauli operators `∑ (w, P) ↦ w · P`. -/
abbrev PauliObs (m : Nat) := List (PauliTerm m)

/-- Expectation value `∑_{(w, P) ∈ obs} w · ⟨f | P | f⟩`. -/
def obsExp {m : Nat} : PauliObs m → (Bits m → Int) → Int
  | [], _ => 0
  | (w, p) :: rest, f => w * pauliExp p f + obsExp rest f

theorem obsExp_append {m : Nat} (o1 o2 : PauliObs m) (f : Bits m → Int) :
    obsExp (o1 ++ o2) f = obsExp o1 f + obsExp o2 f := by
  induction o1 with
  | nil => simp [obsExp]
  | cons term rest ih =>
    simp only [List.cons_append, obsExp, ih]
    omega

theorem obsExp_map_scale {m : Nat} (a : Int) (obs : PauliObs m) (f : Bits m → Int) :
    obsExp (obs.map (fun r => (a * r.1, r.2))) f = a * obsExp obs f := by
  induction obs with
  | nil => simp [obsExp]
  | cons term rest ih =>
    simp only [List.map_cons, obsExp, ih, Int.mul_add, Int.mul_assoc]

/-- Exact 8-row Pauli-branching table for `2 · (T · P · T)` on distinct qubits `(a, b, t)`.
    Each entry `(w, dxt, dza, dzb)` specifies the weight `w ∈ {-1, 1, 2}` and the bits to
    XOR into `(p.x t, p.z a, p.z b)`; all other bits and `p.sign` stay unchanged. -/
def toffoliDelta (xa xb zt : Bool) : List (Int × Bool × Bool × Bool) :=
  match xa, xb, zt with
  | false, false, false => [(2, false, false, false)]
  | false, false, true  =>
      [(1, false, false, false), (1, false, true, false),
       (1, false, false, true), (-1, false, true, true)]
  | false, true,  false =>
      [(1, false, false, false), (1, false, true, false),
       (1, true, false, false), (-1, true, true, false)]
  | false, true,  true  =>
      [(1, false, false, false), (1, false, true, false),
       (1, true, false, true), (-1, true, true, true)]
  | true,  false, false =>
      [(1, false, false, false), (1, false, false, true),
       (1, true, false, false), (-1, true, false, true)]
  | true,  false, true  =>
      [(1, false, false, false), (1, false, false, true),
       (1, true, true, false), (-1, true, true, true)]
  | true,  true,  false =>
      [(1, false, false, false), (-1, false, true, true),
       (1, true, false, false), (1, true, true, true)]
  | true,  true,  true  =>
      [(1, false, false, false), (-1, false, true, true),
       (1, true, true, false), (1, true, false, true)]

theorem toffoliDelta_length (xa xb zt : Bool) :
    (toffoliDelta xa xb zt).length ≤ 4 := by
  cases xa <;> cases xb <;> cases zt <;> decide

/-- Apply a single `toffoliDelta` entry to a Pauli operator `p`. -/
def applyToffoliDelta {m : Nat} (a b t : Fin m) (p : Pauli m)
    (d : Int × Bool × Bool × Bool) : PauliTerm m :=
  (d.1, {
    x := fun i => if i = t then xor (p.x t) d.2.1 else p.x i
    z := fun i => if i = a then xor (p.z a) d.2.2.1
                  else if i = b then xor (p.z b) d.2.2.2
                  else p.z i
    sign := p.sign
  })

/-- Conjugate a single Pauli operator backwards through any gate `g ∈ {X, CNOT, Toffoli, H}`.
    * For `X`, `CNOT`, `H`: returns 1 term (scale `1`, reusing `conjGate`).
    * For `Toffoli`: returns `≤ 4` terms at exact integer scale `2`. -/
def conjGateBranch {m : Nat} (g : QGate m) (p : Pauli m) : PauliObs m :=
  match g with
  | .x t => [(1, conjGate (.x t) p)]
  | .cnot c t h => [(1, conjGate (.cnot c t h) p)]
  | .h t => [(1, conjGate (.h t) p)]
  | .toffoli a b t ha _ =>
    if a = b then
      [(2, conjGate (.cnot a t ha) p)]
    else
      (toffoliDelta (p.x a) (p.x b) (p.z t)).map (applyToffoliDelta a b t p)

/-- Conjugate a Pauli linear combination backwards through one gate `g`. -/
def conjObsGate {m : Nat} (g : QGate m) (obs : PauliObs m) : PauliObs m :=
  obs.flatMap (fun term => (conjGateBranch g term.2).map (fun r => (term.1 * r.1, r.2)))

/-- Conjugate a Pauli linear combination backwards through a gate list `gs`. -/
def conjObsGates {m : Nat} : List (QGate m) → PauliObs m → PauliObs m
  | [], obs => obs
  | g :: rest, obs => conjObsGate g (conjObsGates rest obs)

theorem conjGate_involutive {m : Nat} (g : QGate m) (hg : toffoliCount [g] = 0) (p : Pauli m) :
    conjGate g (conjGate g p) = p := by
  cases g with
  | toffoli _ _ _ _ _ => simp [toffoliCount] at hg
  | x t =>
    cases p with
    | mk px pz ps =>
      simp only [conjGate]
      congr 1
      cases ps <;> cases pz t <;> rfl
  | cnot c t hct =>
    cases p with
    | mk px pz ps =>
      simp only [conjGate]
      congr 1
      · funext i
        by_cases hi : i = t
        · subst hi; simp [hct]
        · simp [hi]
      · funext i
        by_cases hi : i = c
        · subst hi; simp [hct.symm]
        · simp [hi]
  | h t =>
    cases p with
    | mk px pz ps =>
      simp only [conjGate]
      congr 1
      · funext i; by_cases hi : i = t <;> simp [hi]
      · funext i; by_cases hi : i = t <;> simp [hi]
      · cases ps <;> cases px t <;> cases pz t <;> rfl

theorem bitDot_toffoli_right {m : Nat} (u : Fin m → Bool) (a b t : Fin m) (bs : Bits m) :
    bitDot u (toffoliBit a b t bs).get =
    xor (bitDot u bs.get) (u t && (bs.get a && bs.get b)) := by
  unfold toffoliBit
  cases h : bs.get a && bs.get b with
  | false => simp
  | true => simp [bitDot_flip_right]

private theorem toffoliDelta_alg (S f0 f1 : Int) (xa xb zt ba bb : Bool) :
    2 * (S * sgn (zt && (ba && bb)) * (if xor (ba && bb) (xor ba xa && xor bb xb) then f1 else f0)) =
    (toffoliDelta xa xb zt).foldr
      (fun d acc => d.1 * (S * sgn (xor (d.2.2.1 && ba) (d.2.2.2 && bb)) * (if d.2.1 then f1 else f0)) + acc)
      0 := by
  cases xa <;> cases xb <;> cases zt <;> cases ba <;> cases bb <;>
    simp [toffoliDelta, sgn] <;> grind

theorem applyPauli_toffoli_conj {m : Nat} (a b t : Fin m)
    (ha : a ≠ t) (hb : b ≠ t) (hab : a ≠ b) (p : Pauli m) (f : Bits m → Int) (bs : Bits m) :
    2 * applyPauli p (gateAmp (.toffoli a b t ha hb) f) (toffoliBit a b t bs) =
    ((toffoliDelta (p.x a) (p.x b) (p.z t)).map (applyToffoliDelta a b t p)).foldr
      (fun term acc => term.1 * applyPauli term.2 f bs + acc) 0 := by
  have hgate : ∀ v : Bits m, gateAmp (.toffoli a b t ha hb) f v = f (toffoliBit a b t v) := by
    intro v; simp only [gateAmp, applyQGate, toffoliBit]; cases v.get a && v.get b <;> rfl
  rw [applyPauli, hgate, bitDot_toffoli_right]
  let v0 : Bits m := xorBits bs p.x
  let v1 : Bits m := v0.flip t
  let flipT : Bool := xor (bs.get a && bs.get b) (xor (bs.get a) (p.x a) && xor (bs.get b) (p.x b))
  have harg : toffoliBit a b t (xorBits (toffoliBit a b t bs) p.x) = if flipT then v1 else v0 := by
    apply Bits.ext
    intro i
    have htoff_get : ∀ s : Bits m, ∀ j : Fin m,
        (toffoliBit a b t s).get j = if j = t then xor (s.get t) (s.get a && s.get b) else s.get j := by
      intro s j
      unfold toffoliBit
      cases hc : s.get a && s.get b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false]
        by_cases hj : j = t <;> simp [hj]
      | true =>
        simp only [↓reduceIte, Bool.xor_true]
        exact Bits.get_flip s t j
    rw [htoff_get, xorBits_get, xorBits_get, xorBits_get, htoff_get, htoff_get, htoff_get]
    simp only [ha, hb, ↓reduceIte]
    by_cases hi : i = t
    · subst hi
      simp only [↓reduceIte]
      dsimp only [flipT, v1, v0]
      have hflip_bool : ∀ (ba bb bt xa xb xt : Bool),
          xor (xor (xor bt (ba && bb)) xt) (xor ba xa && xor bb xb) =
          if xor (ba && bb) (xor ba xa && xor bb xb) then !(xor bt xt) else xor bt xt := by
        intro ba bb bt xa xb xt
        cases ba <;> cases bb <;> cases bt <;> cases xa <;> cases xb <;> cases xt <;> rfl
      by_cases hft : xor (bs.get a && bs.get b) (xor (bs.get a) (p.x a) && xor (bs.get b) (p.x b)) = true
      · simp only [hft, ↓reduceIte, Bits.get_flip, xorBits_get]
        have := hflip_bool (bs.get a) (bs.get b) (bs.get i) (p.x a) (p.x b) (p.x i)
        rw [hft] at this
        simpa using this
      · have hft' : xor (bs.get a && bs.get b) (xor (bs.get a) (p.x a) && xor (bs.get b) (p.x b)) = false := by
          cases h : xor (bs.get a && bs.get b) (xor (bs.get a) (p.x a) && xor (bs.get b) (p.x b)) <;> simp_all
        simp only [hft', Bool.false_eq_true, ↓reduceIte, xorBits_get]
        have := hflip_bool (bs.get a) (bs.get b) (bs.get i) (p.x a) (p.x b) (p.x i)
        rw [hft'] at this
        simpa using this
    · simp only [hi, ↓reduceIte]
      by_cases hft : flipT = true
      · simp [hft, v1, v0, Bits.get_flip, hi, xorBits_get, htoff_get]
      · have hft' : flipT = false := by cases h : flipT <;> simp_all
        simp [hft', v0, xorBits_get, htoff_get, hi]
  rw [harg]
  have hdelta : ∀ (w : Int) (dxt dza dzb : Bool),
      applyPauli (applyToffoliDelta a b t p (w, dxt, dza, dzb)).2 f bs =
      sgn (xor (xor p.sign (bitDot p.z bs.get)) (xor (dza && bs.get a) (dzb && bs.get b))) *
        f (if dxt then v1 else v0) := by
    intro w dxt dza dzb
    simp only [applyPauli, applyToffoliDelta]
    have hdot :
        bitDot (fun i => if i = a then xor (p.z a) dza else if i = b then xor (p.z b) dzb else p.z i) bs.get =
        xor (bitDot p.z bs.get) (xor (dza && bs.get a) (dzb && bs.get b)) := by
      have hsub : (fun i => if i = a then xor (p.z a) dza else if i = b then xor (p.z b) dzb else p.z i) =
          (fun i => xor (p.z i) (xor (if i = a then dza else false) (if i = b then dzb else false))) := by
        funext i
        by_cases hia : i = a
        · subst hia; simp [hab]
        · by_cases hib : i = b
          · subst hib; simp [hia]
          · simp [hia, hib]
      rw [hsub, bitDot_xor_left, bitDot_xor_left]
      have hsingle : ∀ (k : Fin m) (d : Bool),
          bitDot (fun i => if i = k then d else false) bs.get = (d && bs.get k) := by
        intro k d
        unfold bitDot
        have e : (fun i => (if i = k then d else false) && bs.get i) =
            (fun i => if i = k then d && bs.get k else false) := by
          funext i
          by_cases hi : i = k
          · subst hi; simp
          · simp [hi]
        exact (congrArg (xorFin m) e).trans (xorFin_single k (d && bs.get k))
      rw [hsingle a dza, hsingle b dzb]
    have hxb : xorBits bs (fun i => if i = t then xor (p.x t) dxt else p.x i) =
        if dxt then v1 else v0 := by
      apply Bits.ext; intro i
      rw [xorBits_get]
      by_cases hi : i = t
      · subst hi
        cases dxt with
        | false => simp [v0, xorBits_get]
        | true =>
          simp only [↓reduceIte, Bool.xor_true, v1, v0, Bits.get_flip, xorBits_get]
          cases bs.get i <;> cases p.x i <;> rfl
      · cases dxt <;> simp [v1, v0, Bits.get_flip, xorBits_get, hi]
    rw [hdot, hxb]
    congr 2
    cases p.sign <;> cases bitDot p.z bs.get <;> cases dza <;> cases dzb <;>
      cases bs.get a <;> cases bs.get b <;> rfl
  let S : Int := sgn (xor p.sign (bitDot p.z bs.get))
  have hS : ∀ b' : Bool,
      sgn (xor (xor p.sign (bitDot p.z bs.get)) b') = S * sgn b' := fun b' => sgn_xor _ _
  have hL : sgn (xor p.sign (xor (bitDot p.z bs.get) (p.z t && (bs.get a && bs.get b)))) =
      S * sgn (p.z t && (bs.get a && bs.get b)) := by
    have : xor p.sign (xor (bitDot p.z bs.get) (p.z t && (bs.get a && bs.get b))) =
        xor (xor p.sign (bitDot p.z bs.get)) (p.z t && (bs.get a && bs.get b)) := by
      cases p.sign <;> cases bitDot p.z bs.get <;> cases p.z t <;> cases bs.get a <;> cases bs.get b <;> rfl
    rw [this, hS]
  rw [hL]
  have hfold_map : ∀ (ds : List (Int × Bool × Bool × Bool)),
      (ds.map (applyToffoliDelta a b t p)).foldr
        (fun term acc => term.1 * applyPauli term.2 f bs + acc) 0 =
      ds.foldr
        (fun d acc => d.1 * (S * sgn (xor (d.2.2.1 && bs.get a) (d.2.2.2 && bs.get b)) *
          (if d.2.1 then f v1 else f v0)) + acc) 0 := by
    intro ds
    induction ds with
    | nil => rfl
    | cons d rest ih =>
      rcases d with ⟨w, dxt, dza, dzb⟩
      simp only [List.map_cons, List.foldr_cons, hdelta, hS, ih]
      simp only [applyToffoliDelta]
      cases dxt <;> rfl
  rw [hfold_map]
  have hif : f (if flipT then v1 else v0) = if flipT then f v1 else f v0 := by
    cases flipT <;> rfl
  rw [hif]
  exact toffoliDelta_alg S (f v0) (f v1) (p.x a) (p.x b) (p.z t) (bs.get a) (bs.get b)

theorem foldr_pauli_sum {m : Nat} (obs : PauliObs m) (f : Bits m → Int) :
    sumOverInt m (fun bs => f bs * obs.foldr (fun term acc => term.1 * applyPauli term.2 f bs + acc) 0) =
    obsExp obs f := by
  induction obs with
  | nil =>
    simp only [List.foldr_nil, Int.mul_zero, obsExp]
    exact sumOverInt_zero
  | cons term rest ih =>
    rcases term with ⟨w, p⟩
    simp only [List.foldr_cons, obsExp]
    have hsplit : (fun bs : Bits m =>
        f bs * (w * applyPauli p f bs + rest.foldr (fun t acc => t.1 * applyPauli t.2 f bs + acc) 0)) =
        (fun bs : Bits m =>
        w * (f bs * applyPauli p f bs) +
        f bs * rest.foldr (fun t acc => t.1 * applyPauli t.2 f bs + acc) 0) := by
      funext bs; grind
    rw [hsplit, sumOverInt_add, sumOverInt_mul_left, ih]
    rfl

/-- Per-gate integer scaling factor on the LHS (Toffoli = 2, Clifford = 1). -/
def gateScaleT {m : Nat} : QGate m → Int
  | .toffoli _ _ _ _ _ => 2
  | _ => 1

/-- Per-gate Hadamard scaling factor on the RHS (Hadamard = 2, others = 1). -/
def gateScaleH {m : Nat} : QGate m → Int
  | .h _ => 2
  | _ => 1

/-- Single-gate Heisenberg expectation identity for any `g ∈ {X, CNOT, Toffoli, H}`. -/
theorem pauliExp_conjGateBranch {m : Nat} (g : QGate m) (p : Pauli m) (f : Bits m → Int) :
    gateScaleT g * pauliExp p (gateAmp g f) = gateScaleH g * obsExp (conjGateBranch g p) f := by
  cases g with
  | x t =>
    simp only [gateScaleT, gateScaleH, conjGateBranch, obsExp, Int.one_mul, Int.add_zero]
    have hinv : conjGate (.x t) (conjGate (.x t) p) = p := conjGate_involutive (.x t) rfl p
    have hcomm : applyPauli p (gateAmp (.x t) f) = gateAmp (.x t) (applyPauli (conjGate (.x t) p) f) := by
      conv => lhs; rw [← hinv]
      exact conjGate_applyPauli (.x t) rfl (conjGate (.x t) p) f
    unfold pauliExp
    rw [hcomm]
    exact sumOverInt_flip t (fun bs => f bs * applyPauli (conjGate (.x t) p) f bs)
  | cnot c t hct =>
    simp only [gateScaleT, gateScaleH, conjGateBranch, obsExp, Int.one_mul, Int.add_zero]
    have hinv : conjGate (.cnot c t hct) (conjGate (.cnot c t hct) p) = p :=
      conjGate_involutive (.cnot c t hct) rfl p
    have hcomm : applyPauli p (gateAmp (.cnot c t hct) f) =
        gateAmp (.cnot c t hct) (applyPauli (conjGate (.cnot c t hct) p) f) := by
      conv => lhs; rw [← hinv]
      exact conjGate_applyPauli (.cnot c t hct) rfl (conjGate (.cnot c t hct) p) f
    unfold pauliExp
    rw [hcomm]
    have hga : ∀ (u : Bits m → Int) (bs : Bits m),
        gateAmp (.cnot c t hct) u bs = u (cnotBit c t bs) := by
      intro u bs; simp only [gateAmp, applyQGate, cnotBit]; cases bs.get c <;> rfl
    rw [sumOverInt_congr (g := fun bs =>
        f (cnotBit c t bs) * applyPauli (conjGate (.cnot c t hct) p) f (cnotBit c t bs))
        (fun bs => by rw [hga, hga])]
    exact sumOverInt_cnot c t hct (fun bs => f bs * applyPauli (conjGate (.cnot c t hct) p) f bs)
  | h t =>
    simp only [gateScaleT, gateScaleH, conjGateBranch, obsExp, Int.one_mul, Int.add_zero]
    have hinv : conjGate (.h t) (conjGate (.h t) p) = p := conjGate_involutive (.h t) rfl p
    have hcomm : applyPauli p (gateAmp (.h t) f) =
        gateAmp (.h t) (applyPauli (conjGate (.h t) p) f) := by
      conv => lhs; rw [← hinv]
      exact conjGate_applyPauli (.h t) rfl (conjGate (.h t) p) f
    unfold pauliExp
    rw [hcomm]
    exact sumOverInt_hadamard_inner t f (applyPauli (conjGate (.h t) p) f)
  | toffoli a b t ha hb =>
    simp only [gateScaleT, gateScaleH, conjGateBranch, Int.one_mul]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte, obsExp, Int.add_zero]
      have hgate_eq : gateAmp (.toffoli a a t ha hb) f = gateAmp (.cnot a t ha) f := by
        funext bs
        simp only [gateAmp, applyQGate, Bool.and_self]
      rw [hgate_eq]
      have hcn := pauliExp_conjGateBranch (.cnot a t ha) p f
      simp only [gateScaleT, gateScaleH, conjGateBranch, obsExp, Int.one_mul, Int.add_zero] at hcn
      rw [hcn]
    · simp only [hab, ↓reduceIte]
      unfold pauliExp
      rw [← sumOverInt_mul_left]
      have hga : ∀ bs : Bits m, gateAmp (.toffoli a b t ha hb) f bs = f (toffoliBit a b t bs) := by
        intro bs; simp only [gateAmp, applyQGate, toffoliBit]; cases bs.get a && bs.get b <;> rfl
      have hchg : sumOverInt m (fun bs =>
          2 * (gateAmp (.toffoli a b t ha hb) f bs *
            applyPauli p (gateAmp (.toffoli a b t ha hb) f) bs)) =
          sumOverInt m (fun bs =>
            f bs * (2 * applyPauli p (gateAmp (.toffoli a b t ha hb) f) (toffoliBit a b t bs))) := by
        rw [← sumOverInt_toffoli a b t ha hb (fun bs =>
          2 * (gateAmp (.toffoli a b t ha hb) f bs *
            applyPauli p (gateAmp (.toffoli a b t ha hb) f) bs))]
        apply sumOverInt_congr
        intro bs
        rw [hga, toffoliBit_involutive a b t ha hb]
        grind
      rw [hchg]
      rw [sumOverInt_congr (fun bs => by
        rw [applyPauli_toffoli_conj a b t ha hb hab p f bs])]
      exact foldr_pauli_sum ((toffoliDelta (p.x a) (p.x b) (p.z t)).map (applyToffoliDelta a b t p)) f

theorem obsExp_conjObsGate {m : Nat} (g : QGate m) (obs : PauliObs m) (f : Bits m → Int) :
    gateScaleT g * obsExp obs (gateAmp g f) = gateScaleH g * obsExp (conjObsGate g obs) f := by
  induction obs with
  | nil => simp [conjObsGate, obsExp]
  | cons term rest ih =>
    rcases term with ⟨w, p⟩
    have hcons : conjObsGate g ((w, p) :: rest) =
        (conjGateBranch g p).map (fun r => (w * r.1, r.2)) ++ conjObsGate g rest := rfl
    rw [hcons, obsExp, obsExp_append, obsExp_map_scale]
    have hp := pauliExp_conjGateBranch g p f
    have h1 : gateScaleT g * (w * pauliExp p (gateAmp g f)) =
        w * (gateScaleT g * pauliExp p (gateAmp g f)) := by grind
    rw [Int.mul_add, h1, hp, ih]
    grind

/-- **Multi-gate Heisenberg expectation identity** for arbitrary `{X, CNOT, Toffoli, H}`
    gate sequences. -/
theorem obsExp_conjObsGates {m : Nat} (gs : List (QGate m)) (obs : PauliObs m) (st : QState m) :
    ((2 ^ toffoliCount gs : Nat) : Int) * obsExp obs (evalQGates gs st).amp =
    ((2 ^ hCount gs : Nat) : Int) * obsExp (conjObsGates gs obs) st.amp := by
  induction gs generalizing st with
  | nil =>
    simp [evalQGates, conjObsGates, toffoliCount, hCount]
  | cons g rest ih =>
    simp only [evalQGates, List.foldl_cons, conjObsGates]
    have hstep := obsExp_conjObsGate g (conjObsGates rest obs) st.amp
    have hih := ih (applyQGate g st)
    rw [applyQGate_amp_eq] at hih
    cases g with
    | x t =>
      simp only [toffoliCount, hCount]
      simp only [gateScaleT, gateScaleH, Int.one_mul] at hstep
      rw [← hstep]
      exact hih
    | cnot c t hct =>
      simp only [toffoliCount, hCount]
      simp only [gateScaleT, gateScaleH, Int.one_mul] at hstep
      rw [← hstep]
      exact hih
    | h t =>
      simp only [toffoliCount, hCount, Nat.pow_succ, Int.natCast_mul]
      simp only [gateScaleT, gateScaleH, Int.one_mul] at hstep
      calc ((2 ^ toffoliCount rest : Nat) : Int) * obsExp obs (evalQGates rest (applyQGate (.h t) st)).amp
          = ((2 ^ hCount rest : Nat) : Int) * obsExp (conjObsGates rest obs) (gateAmp (.h t) st.amp) := hih
        _ = ((2 ^ hCount rest : Nat) : Int) * (2 * obsExp (conjObsGate (.h t) (conjObsGates rest obs)) st.amp) := by rw [hstep]
        _ = (((2 ^ hCount rest : Nat) : Int) * 2) * obsExp (conjObsGate (.h t) (conjObsGates rest obs)) st.amp := by grind
    | toffoli a b t ha hb =>
      simp only [toffoliCount, hCount, Nat.pow_succ, Int.natCast_mul]
      simp only [gateScaleT, gateScaleH, Int.one_mul] at hstep
      calc (((2 ^ toffoliCount rest : Nat) : Int) * 2) * obsExp obs (evalQGates rest (applyQGate (.toffoli a b t ha hb) st)).amp
          = 2 * (((2 ^ toffoliCount rest : Nat) : Int) * obsExp obs (evalQGates rest (applyQGate (.toffoli a b t ha hb) st)).amp) := by grind
        _ = 2 * (((2 ^ hCount rest : Nat) : Int) * obsExp (conjObsGates rest obs) (gateAmp (.toffoli a b t ha hb) st.amp)) := by rw [hih]
        _ = ((2 ^ hCount rest : Nat) : Int) * (2 * obsExp (conjObsGates rest obs) (gateAmp (.toffoli a b t ha hb) st.amp)) := by grind
        _ = ((2 ^ hCount rest : Nat) : Int) * obsExp (conjObsGate (.toffoli a b t ha hb) (conjObsGates rest obs)) st.amp := by rw [hstep]

/-! ## 3. Exact classical simulator `logToffoliSimAccept` and correctness -/

/-- Evaluate a Pauli observable directly on a computational basis state `|s⟩`. -/
def evalObsBasis {m : Nat} : PauliObs m → Bits m → Int
  | [], _ => 0
  | (w, p) :: rest, s => w * evalPauliBasis p s + evalObsBasis rest s

theorem evalObsBasis_eq_obsExp {m : Nat} (obs : PauliObs m) (s : Bits m) :
    evalObsBasis obs s = obsExp obs (basisState s).amp := by
  induction obs with
  | nil => rfl
  | cons term rest ih =>
    rcases term with ⟨w, p⟩
    simp only [evalObsBasis, obsExp, pauliExp_basisState, ih]

/-- Scaled Heisenberg expectation `2^(toffoliCount) · ⟨x, 0^a | U† Z_out U | x, 0^a⟩ / 2^h`. -/
def logToffoliSimExp {n : Nat} (c : QuantumCircuit n) (x : Bits n) : Int :=
  evalObsBasis (conjObsGates c.gates [(1, pauliZ c.output)]) (x.padZeros c.ancillas)

/-- Exact classical decision procedure for any `{X, CNOT, Toffoli, H}` quantum circuit. -/
def logToffoliSimAccept {n : Nat} (c : QuantumCircuit n) (x : Bits n) : Bool :=
  decide (3 * logToffoliSimExp c x ≤ -((2 ^ toffoliCount c.gates : Nat) : Int))

theorem runQuantum_hadamards_eq_hCount {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    (runQuantum c x).hadamards = hCount c.gates := by
  unfold runQuantum
  rw [evalQGates_hadamards]
  simp [basisState]

/-- Exact scaling relation between `logToffoliSimExp` and `acceptWeight`. -/
theorem logToffoliSimExp_eq {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    ((2 ^ hCount c.gates : Nat) : Int) * logToffoliSimExp c x =
    ((2 ^ toffoliCount c.gates : Nat) : Int) *
      (((2 ^ hCount c.gates : Nat) : Int) - 2 * (acceptWeight (runQuantum c x) c.output : Int)) := by
  unfold logToffoliSimExp
  rw [evalObsBasis_eq_obsExp]
  have h := obsExp_conjObsGates c.gates [(1, pauliZ c.output)] (basisState (x.padZeros c.ancillas))
  simp only [obsExp, Int.one_mul, Int.add_zero] at h
  change ((2 ^ toffoliCount c.gates : Nat) : Int) * pauliExp (pauliZ c.output) (runQuantum c x).amp =
      ((2 ^ hCount c.gates : Nat) : Int) *
        obsExp (conjObsGates c.gates [(1, pauliZ c.output)]) (basisState (x.padZeros c.ancillas)).amp at h
  rw [pauliExp_pauliZ, stateNormSq_runQuantum, runQuantum_hadamards_eq_hCount] at h
  exact h.symm

/-- **Unconditional exactness of `logToffoliSimAccept`**: holds for EVERY `QuantumCircuit n`,
    with no restriction on Toffoli count or Hadamard count. -/
theorem logToffoliSimAccept_iff {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    logToffoliSimAccept c x = true ↔ accepts (runQuantum c x) c.output := by
  unfold logToffoliSimAccept accepts
  rw [decide_eq_true_iff, runQuantum_hadamards_eq_hCount]
  have hEq := logToffoliSimExp_eq c x
  have h2h : (0 : Int) < ((2 ^ hCount c.gates : Nat) : Int) := by
    have := Nat.two_pow_pos (hCount c.gates); omega
  have h2t : (0 : Int) < ((2 ^ toffoliCount c.gates : Nat) : Int) := by
    have := Nat.two_pow_pos (toffoliCount c.gates); omega
  constructor
  · intro hle
    have hmul : ((2 ^ hCount c.gates : Nat) : Int) * (3 * logToffoliSimExp c x) ≤
        ((2 ^ hCount c.gates : Nat) : Int) * (-((2 ^ toffoliCount c.gates : Nat) : Int)) :=
      Int.mul_le_mul_of_nonneg_left hle (Int.le_of_lt h2h)
    have h1 : 3 * (((2 ^ hCount c.gates : Nat) : Int) * logToffoliSimExp c x) ≤
        -(((2 ^ hCount c.gates : Nat) : Int) * ((2 ^ toffoliCount c.gates : Nat) : Int)) := by
      grind
    rw [hEq] at h1
    have h2 : ((2 ^ toffoliCount c.gates : Nat) : Int) *
        (3 * (((2 ^ hCount c.gates : Nat) : Int) - 2 * (acceptWeight (runQuantum c x) c.output : Int))) ≤
        ((2 ^ toffoliCount c.gates : Nat) : Int) * (-((2 ^ hCount c.gates : Nat) : Int)) := by
      grind
    have h3 : 3 * (((2 ^ hCount c.gates : Nat) : Int) - 2 * (acceptWeight (runQuantum c x) c.output : Int)) ≤
        -((2 ^ hCount c.gates : Nat) : Int) :=
      Int.le_of_mul_le_mul_left h2 h2t
    omega
  · intro hacc
    have h3 : 3 * (((2 ^ hCount c.gates : Nat) : Int) - 2 * (acceptWeight (runQuantum c x) c.output : Int)) ≤
        -((2 ^ hCount c.gates : Nat) : Int) := by
      omega
    have h2 : ((2 ^ toffoliCount c.gates : Nat) : Int) *
        (3 * (((2 ^ hCount c.gates : Nat) : Int) - 2 * (acceptWeight (runQuantum c x) c.output : Int))) ≤
        ((2 ^ toffoliCount c.gates : Nat) : Int) * (-((2 ^ hCount c.gates : Nat) : Int)) :=
      Int.mul_le_mul_of_nonneg_left h3 (Int.le_of_lt h2t)
    have h1 : 3 * (((2 ^ toffoliCount c.gates : Nat) : Int) *
        (((2 ^ hCount c.gates : Nat) : Int) - 2 * (acceptWeight (runQuantum c x) c.output : Int))) ≤
        -(((2 ^ hCount c.gates : Nat) : Int) * ((2 ^ toffoliCount c.gates : Nat) : Int)) := by
      grind
    rw [← hEq] at h1
    have hmul : ((2 ^ hCount c.gates : Nat) : Int) * (3 * logToffoliSimExp c x) ≤
        ((2 ^ hCount c.gates : Nat) : Int) * (-((2 ^ toffoliCount c.gates : Nat) : Int)) := by
      grind
    exact Int.le_of_mul_le_mul_left hmul h2h

/-- Rejection counterpart: if `rejects` holds, `3 * logToffoliSimExp c x ≥ 2^(toffoliCount)`. -/
theorem logToffoliSimExp_of_rejects {n : Nat} (c : QuantumCircuit n) (x : Bits n)
    (hrej : rejects (runQuantum c x) c.output) :
    ((2 ^ toffoliCount c.gates : Nat) : Int) ≤ 3 * logToffoliSimExp c x := by
  unfold rejects at hrej
  rw [runQuantum_hadamards_eq_hCount] at hrej
  have hEq := logToffoliSimExp_eq c x
  have h2h : (0 : Int) < ((2 ^ hCount c.gates : Nat) : Int) := by
    have := Nat.two_pow_pos (hCount c.gates); omega
  have h2t : (0 : Int) < ((2 ^ toffoliCount c.gates : Nat) : Int) := by
    have := Nat.two_pow_pos (toffoliCount c.gates); omega
  have h3 : ((2 ^ hCount c.gates : Nat) : Int) ≤
      3 * (((2 ^ hCount c.gates : Nat) : Int) - 2 * (acceptWeight (runQuantum c x) c.output : Int)) := by
    omega
  have h2 := Int.mul_le_mul_of_nonneg_left h3 (Int.le_of_lt h2t)
  have h1 : ((2 ^ hCount c.gates : Nat) : Int) * ((2 ^ toffoliCount c.gates : Nat) : Int) ≤
      3 * (((2 ^ toffoliCount c.gates : Nat) : Int) *
        (((2 ^ hCount c.gates : Nat) : Int) - 2 * (acceptWeight (runQuantum c x) c.output : Int))) := by
    grind
  rw [← hEq] at h1
  have hmul : ((2 ^ hCount c.gates : Nat) : Int) * ((2 ^ toffoliCount c.gates : Nat) : Int) ≤
      ((2 ^ hCount c.gates : Nat) : Int) * (3 * logToffoliSimExp c x) := by
    grind
  exact Int.le_of_mul_le_mul_left hmul h2h

/-! ## 4. Branching size bound, `LogToffoli`, and polynomial cost model -/

/-- Families whose `n`-th circuit has at most `c · log₂ n + d` Toffoli gates
    (arbitrary Hadamard count). -/
def LogToffoli (f : QuantumFamily) : Prop :=
  ∃ c d : Nat, ∀ n, toffoliCount (f n).gates ≤ c * Nat.log2 n + d

/-- Every Toffoli-free family is `LogToffoli` (so `LogToffoli` strictly generalizes
    `CliffordSimulation`). -/
theorem toffoliFree_logToffoli {f : QuantumFamily}
    (hT : ∀ n, toffoliCount (f n).gates = 0) : LogToffoli f :=
  ⟨0, 0, fun n => by rw [hT n]; exact Nat.zero_le _⟩

/-- Branching factor of a single gate: `4` for `Toffoli`, `1` for `{X, CNOT, H}`. -/
def gateBranchFactor {m : Nat} : QGate m → Nat
  | .toffoli _ _ _ _ _ => 4
  | _ => 1

theorem conjGateBranch_length_le {m : Nat} (g : QGate m) (p : Pauli m) :
    (conjGateBranch g p).length ≤ gateBranchFactor g := by
  cases g with
  | x _ => simp [conjGateBranch, gateBranchFactor]
  | cnot _ _ _ => simp [conjGateBranch, gateBranchFactor]
  | h _ => simp [conjGateBranch, gateBranchFactor]
  | toffoli a b t ha hb =>
    simp only [conjGateBranch, gateBranchFactor]
    by_cases hab : a = b
    · simp [hab]
    · simp only [hab, ↓reduceIte, List.length_map]
      exact toffoliDelta_length (p.x a) (p.x b) (p.z t)

theorem conjObsGate_length_le {m : Nat} (g : QGate m) (obs : PauliObs m) :
    (conjObsGate g obs).length ≤ gateBranchFactor g * obs.length := by
  induction obs with
  | nil => simp [conjObsGate]
  | cons term rest ih =>
    have hcons : conjObsGate g (term :: rest) =
        (conjGateBranch g term.2).map (fun r => (term.1 * r.1, r.2)) ++ conjObsGate g rest := rfl
    rw [hcons, List.length_append, List.length_map, List.length_cons]
    have h1 := conjGateBranch_length_le g term.2
    rw [Nat.mul_succ]
    omega

theorem conjObsGates_length_le {m : Nat} (gs : List (QGate m)) (obs : PauliObs m) :
    (conjObsGates gs obs).length ≤ 4 ^ toffoliCount gs * obs.length := by
  induction gs with
  | nil => simp [conjObsGates, toffoliCount]
  | cons g rest ih =>
    simp only [conjObsGates]
    have h1 := conjObsGate_length_le g (conjObsGates rest obs)
    cases g with
    | x _ =>
      simp only [gateBranchFactor, Nat.one_mul, toffoliCount] at h1 ⊢
      exact Nat.le_trans h1 ih
    | cnot _ _ _ =>
      simp only [gateBranchFactor, Nat.one_mul, toffoliCount] at h1 ⊢
      exact Nat.le_trans h1 ih
    | h _ =>
      simp only [gateBranchFactor, Nat.one_mul, toffoliCount] at h1 ⊢
      exact Nat.le_trans h1 ih
    | toffoli _ _ _ _ _ =>
      simp only [gateBranchFactor, toffoliCount, Nat.pow_succ] at h1 ⊢
      calc (conjObsGate _ (conjObsGates rest obs)).length
          ≤ 4 * (conjObsGates rest obs).length := h1
        _ ≤ 4 * (4 ^ toffoliCount rest * obs.length) := Nat.mul_le_mul_left 4 ih
        _ = 4 ^ toffoliCount rest * 4 * obs.length := by grind

/-- Execution-trace elementary cost of `conjObsGates`: at each gate, updating every Pauli
    term in the live observable costs `m + 1` bit operations. -/
def conjObsCost {m : Nat} : List (QGate m) → PauliObs m → Nat
  | [], obs => (m + 1) * obs.length
  | g :: rest, obs =>
    conjObsCost rest obs + (m + 1) * (conjObsGate g (conjObsGates rest obs)).length

/-- Total elementary bit-operation cost of `logToffoliSimAccept`:
    conjugation trace plus final basis evaluation `evalObsBasis`. -/
def logToffoliSimCost {n : Nat} (c : QuantumCircuit n) : Nat :=
  let m := n + c.ancillas
  conjObsCost c.gates [(1, pauliZ c.output)] +
    (m + 1) * (conjObsGates c.gates [(1, pauliZ c.output)]).length

theorem conjObsCost_le {m : Nat} (gs : List (QGate m)) (obs : PauliObs m) :
    conjObsCost gs obs ≤ (m + 1) * (gs.length + 1) * (4 ^ toffoliCount gs * obs.length) := by
  induction gs with
  | nil =>
    simp only [conjObsCost, List.length_nil, toffoliCount, Nat.pow_zero, Nat.one_mul,
      Nat.zero_add, Nat.mul_one]
    exact Nat.le_refl _
  | cons g rest ih =>
    simp only [conjObsCost, List.length_cons]
    have hstep : (conjObsGate g (conjObsGates rest obs)).length ≤
        4 ^ toffoliCount (g :: rest) * obs.length :=
      conjObsGates_length_le (g :: rest) obs
    have hmono : toffoliCount rest ≤ toffoliCount (g :: rest) := by
      cases g <;> simp [toffoliCount]
    have hpow : 4 ^ toffoliCount rest ≤ 4 ^ toffoliCount (g :: rest) :=
      Nat.pow_le_pow_right (by omega) hmono
    have hih' : conjObsCost rest obs ≤
        (m + 1) * (rest.length + 1) * (4 ^ toffoliCount (g :: rest) * obs.length) :=
      Nat.le_trans ih (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpow))
    have hterm : (m + 1) * (conjObsGate g (conjObsGates rest obs)).length ≤
        (m + 1) * (4 ^ toffoliCount (g :: rest) * obs.length) :=
      Nat.mul_le_mul_left _ hstep
    calc conjObsCost rest obs + (m + 1) * (conjObsGate g (conjObsGates rest obs)).length
        ≤ (m + 1) * (rest.length + 1) * (4 ^ toffoliCount (g :: rest) * obs.length) +
          (m + 1) * (4 ^ toffoliCount (g :: rest) * obs.length) := Nat.add_le_add hih' hterm
      _ = (m + 1) * (rest.length + 1 + 1) * (4 ^ toffoliCount (g :: rest) * obs.length) := by
          grind

/-- Explicit upper bound on `logToffoliSimCost`: polynomial in `m`, `|gates|`, and `4^t`,
    completely independent of Hadamard count. -/
theorem logToffoliSimCost_le {n : Nat} (c : QuantumCircuit n) :
    logToffoliSimCost c ≤ 2 * (n + c.ancillas + 1) * (c.gates.length + 1) * 4 ^ toffoliCount c.gates := by
  unfold logToffoliSimCost
  have h1 := conjObsCost_le c.gates [(1, pauliZ c.output)]
  have h2 := conjObsGates_length_le c.gates [(1, pauliZ c.output)]
  simp only [List.length_singleton, Nat.mul_one] at h1 h2
  have h3 : (n + c.ancillas + 1) * (conjObsGates c.gates [(1, pauliZ c.output)]).length ≤
      (n + c.ancillas + 1) * (c.gates.length + 1) * 4 ^ toffoliCount c.gates := by
    calc (n + c.ancillas + 1) * (conjObsGates c.gates [(1, pauliZ c.output)]).length
        ≤ (n + c.ancillas + 1) * 4 ^ toffoliCount c.gates := Nat.mul_le_mul_left _ h2
      _ ≤ (n + c.ancillas + 1) * (c.gates.length + 1) * 4 ^ toffoliCount c.gates := by
          have : 1 ≤ c.gates.length + 1 := Nat.succ_le_succ (Nat.zero_le _)
          calc (n + c.ancillas + 1) * 4 ^ toffoliCount c.gates
              = (n + c.ancillas + 1) * 1 * 4 ^ toffoliCount c.gates := by rw [Nat.mul_one]
            _ ≤ (n + c.ancillas + 1) * (c.gates.length + 1) * 4 ^ toffoliCount c.gates :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ this)
  have hsum := Nat.add_le_add h1 h3
  grind

/-- **Polynomial simulation cost for `LogToffoli` families** (arbitrary Hadamard count). -/
theorem logToffoliSimCost_poly {f : QuantumFamily}
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hLogT : LogToffoli f) :
    PolyBounded (fun n => logToffoliSimCost (f n)) := by
  obtain ⟨c, d, hcd⟩ := hLogT
  apply PolyBounded.mono (fun n => Nat.le_trans (logToffoliSimCost_le (f n))
    (Nat.mul_le_mul_left _ (four_pow_logHadamard_le (hcd n))))
  have hm : PolyBounded (fun n => n + (f n).ancillas + 1) :=
    PolyBounded.add
      (PolyBounded.add
        (PolyBounded.mono (fun n => by rw [Nat.pow_one]; omega) (PolyBounded.succ_pow 1))
        hAnc)
      (PolyBounded.const 1)
  exact PolyBounded.mul
    (PolyBounded.mul (PolyBounded.scale 2 hm) (PolyBounded.add hGates (PolyBounded.const 1)))
    (PolyBounded.mul (PolyBounded.const (4 ^ d)) (PolyBounded.succ_pow (2 * c)))

/-- **`O(log n)`-Toffoli BQP is classically simulable in polynomial time**: every `BQP U`
    language decided by a polynomial-size `LogToffoli` family is decided by
    `logToffoliSimAccept` with polynomial `logToffoliSimCost` (arbitrary Hadamard count). -/
theorem logToffoli_bqp_classical {U : Uniformity} {L : Language} {f : QuantumFamily}
    (_hU : U.quantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hDec : DecidesQuantum f L)
    (hLogT : LogToffoli f) :
    (∀ x : List Bool, L x ↔ logToffoliSimAccept (f x.length) (Bits.ofList x) = true) ∧
    PolyBounded (fun n => logToffoliSimCost (f n)) := by
  refine ⟨fun x => ?_, logToffoliSimCost_poly hAnc hGates hLogT⟩
  rw [logToffoliSimAccept_iff]
  constructor
  · exact (hDec x).1
  · intro ha
    apply Classical.byContradiction
    intro hn
    exact accepts_not_rejects _ _ ha ((hDec x).2 hn)

/-! ## 5. Packaging the irreducible Hadamard seam and the `LogToffoli` conjecture -/

/-- **PROVED.** With `ReduceHPUniformOpen` closed by `ReduceHUniform.reduceH_pUniform`,
    the single remaining open statement `IrreducibleHadamardCompressionOpen` is
    unconditionally equivalent to `P_eq_BQP_uniform`. -/
theorem irreducibleHadamardCompression_iff_P_eq_BQP :
    SparseHadamardAttack.IrreducibleHadamardCompressionOpen ↔ P_eq_BQP_uniform :=
  ⟨ReduceHUniform.P_eq_BQP_of_irreducible_seam,
   SparseHadamardAttack.irreducibleHadamardCompression_of_P_eq_BQP⟩

/-- The Toffoli analogue of `SparseHadamardConjecture`: every `UniformBQP` language has a
    P-uniform polynomial-size deciding family with `O(log n)` Toffoli gates.
    **Unlike `SparseHadamardConjecture`, this is NOT equivalent to `P = BQP`**: Section 6
    below proves an unconditional `Ω(n)` Toffoli lower bound on the mod-2 inner-product
    language `innerProdLang` (refuting `LogToffoli` universality even non-uniformly). -/
def LogToffoliConjecture : Prop :=
  ∀ L, UniformBQP L → ∃ f : QuantumFamily, Uniformity.pUniform.quantum f ∧
    PolyBounded (fun n => (f n).ancillas) ∧ PolyBounded (fun n => (f n).gates.length) ∧
    DecidesQuantum f L ∧ LogToffoli f

/-- Step-2 uniformity gap (analogue of `SimAcceptTMGap`): lifting `logToffoliSimAccept`
    to a polynomial-time register-machine / Turing-machine emitter puts every P-uniform
    polynomial-size `LogToffoli` language into `UniformP`. -/
def LogToffoliSimGap : Prop :=
  ∀ (f : QuantumFamily) (L : Language), Uniformity.pUniform.quantum f →
    PolyBounded (fun n => (f n).ancillas) → PolyBounded (fun n => (f n).gates.length) →
    DecidesQuantum f L → LogToffoli f → UniformP L

/-- Conditional implication: `LogToffoliSimGap` + `LogToffoliConjecture` would imply
    `P_eq_BQP_uniform`. -/
theorem P_eq_BQP_of_logToffoliConjecture (gap : LogToffoliSimGap)
    (h : LogToffoliConjecture) : P_eq_BQP_uniform := by
  apply funext
  intro L
  apply propext
  constructor
  · exact p_subset_bqp Uniformity.pUniform L
  · intro hL
    obtain ⟨f, hU, hA, hG, hD, hT⟩ := h L hL
    exact gap f L hU hA hG hD hT

/-! ## 6. Unconditional `Ω(n)` Toffoli lower bound for `innerProdLang` (refuting `LogToffoli` universality) -/

/-- `L1` norm `∑_{(w, P) ∈ obs} |w|` of a Pauli observable's integer weights. -/
def obsL1 {m : Nat} : PauliObs m → Nat
  | [] => 0
  | (w, _) :: rest => w.natAbs + obsL1 rest

theorem obsL1_append {m : Nat} (o1 o2 : PauliObs m) :
    obsL1 (o1 ++ o2) = obsL1 o1 + obsL1 o2 := by
  induction o1 with
  | nil => simp [obsL1]
  | cons term rest ih =>
    simp only [List.cons_append, obsL1, ih]
    omega

theorem obsL1_map_scale {m : Nat} (a : Int) (obs : PauliObs m) :
    obsL1 (obs.map (fun r => (a * r.1, r.2))) = a.natAbs * obsL1 obs := by
  induction obs with
  | nil => simp [obsL1]
  | cons term rest ih =>
    simp only [List.map_cons, obsL1, ih, Int.natAbs_mul, Nat.mul_add]

theorem toffoliDelta_L1 (xa xb zt : Bool) :
    ((toffoliDelta xa xb zt).map (fun d => d.1.natAbs)).foldr (· + ·) 0 ≤ 4 := by
  cases xa <;> cases xb <;> cases zt <;> decide

theorem conjGateBranch_L1_le {m : Nat} (g : QGate m) (p : Pauli m) :
    obsL1 (conjGateBranch g p) ≤ gateBranchFactor g := by
  cases g with
  | x _ => simp [conjGateBranch, obsL1, gateBranchFactor]
  | cnot _ _ _ => simp [conjGateBranch, obsL1, gateBranchFactor]
  | h _ => simp [conjGateBranch, obsL1, gateBranchFactor]
  | toffoli a b t ha hb =>
    simp only [conjGateBranch, gateBranchFactor]
    by_cases hab : a = b
    · simp [hab, obsL1]
    · simp only [hab, ↓reduceIte]
      have hfold : ∀ (ds : List (Int × Bool × Bool × Bool)),
          obsL1 (ds.map (applyToffoliDelta a b t p)) =
          (ds.map (fun d => d.1.natAbs)).foldr (· + ·) 0 := by
        intro ds
        induction ds with
        | nil => rfl
        | cons d rest ih => simp [obsL1, applyToffoliDelta, ih]
      rw [hfold]
      exact toffoliDelta_L1 (p.x a) (p.x b) (p.z t)

theorem conjObsGate_L1_le {m : Nat} (g : QGate m) (obs : PauliObs m) :
    obsL1 (conjObsGate g obs) ≤ gateBranchFactor g * obsL1 obs := by
  induction obs with
  | nil => simp [conjObsGate, obsL1]
  | cons term rest ih =>
    rcases term with ⟨w, p⟩
    simp only [conjObsGate, List.flatMap_cons, obsL1, obsL1_append, obsL1_map_scale]
    have h1 := conjGateBranch_L1_le g p
    calc w.natAbs * obsL1 (conjGateBranch g p) + obsL1 (conjObsGate g rest)
        ≤ w.natAbs * gateBranchFactor g + gateBranchFactor g * obsL1 rest :=
          Nat.add_le_add (Nat.mul_le_mul_left _ h1) ih
      _ = gateBranchFactor g * (w.natAbs + obsL1 rest) := by grind

theorem conjObsGates_L1_le {m : Nat} (gs : List (QGate m)) (obs : PauliObs m) :
    obsL1 (conjObsGates gs obs) ≤ 4 ^ toffoliCount gs * obsL1 obs := by
  induction gs with
  | nil => simp [conjObsGates, toffoliCount]
  | cons g rest ih =>
    simp only [conjObsGates]
    have h1 := conjObsGate_L1_le g (conjObsGates rest obs)
    cases g with
    | x _ =>
      simp only [gateBranchFactor, Nat.one_mul, toffoliCount] at h1 ⊢
      exact Nat.le_trans h1 ih
    | cnot _ _ _ =>
      simp only [gateBranchFactor, Nat.one_mul, toffoliCount] at h1 ⊢
      exact Nat.le_trans h1 ih
    | h _ =>
      simp only [gateBranchFactor, Nat.one_mul, toffoliCount] at h1 ⊢
      exact Nat.le_trans h1 ih
    | toffoli _ _ _ _ _ =>
      simp only [gateBranchFactor, toffoliCount, Nat.pow_succ] at h1 ⊢
      calc obsL1 (conjObsGate _ (conjObsGates rest obs))
          ≤ 4 * obsL1 (conjObsGates rest obs) := h1
        _ ≤ 4 * (4 ^ toffoliCount rest * obsL1 obs) := Nat.mul_le_mul_left 4 ih
        _ = 4 ^ toffoliCount rest * 4 * obsL1 obs := by grind

/-- Mod-2 inner product on bitstrings: `(x_0 ∧ x_1) ⊕ (x_2 ∧ x_3) ⊕ …`. -/
def innerProdList : List Bool → Bool
  | a :: b :: rest => xor (a && b) (innerProdList rest)
  | _ => false

/-- The mod-2 inner-product decision language `IP`. -/
def innerProdLang : Language := fun xs => innerProdList xs = true

/-- Mod-2 inner product on fixed-length `Bits (2 * k)`. -/
def innerProdBits : (k : Nat) → Bits (2 * k) → Bool
  | 0, _ => false
  | k + 1, .cons a (.cons b rest) => xor (a && b) (innerProdBits k rest)

def Bits.toList : {m : Nat} → Bits m → List Bool
  | 0, .nil => []
  | _ + 1, .cons b rest => b :: rest.toList

theorem Bits.toList_length {m : Nat} (bs : Bits m) : bs.toList.length = m := by
  induction bs with
  | nil => rfl
  | cons _ _ ih => simp [Bits.toList, ih]

private theorem Bits.cons_cast {a b : Nat} (h : a = b) (x : Bool) (rest : Bits a) :
    Bits.cons x (h ▸ rest) = (congrArg (· + 1) h) ▸ Bits.cons x rest := by
  subst h; rfl

theorem Bits.ofList_toList {m : Nat} (bs : Bits m) :
    Bits.ofList bs.toList = bs.toList_length.symm ▸ bs := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    change Bits.cons b (Bits.ofList rest.toList) = _
    rw [ih, Bits.cons_cast]; rfl

theorem innerProdList_toList {k : Nat} (bs : Bits (2 * k)) :
    innerProdList bs.toList = innerProdBits k bs := by
  induction k with
  | zero =>
    cases bs; rfl
  | succ k ih =>
    cases bs with
    | cons a r1 =>
      cases r1 with
      | cons b rest =>
        simp only [Bits.toList, innerProdList, innerProdBits, ih rest]

/-- Bent-function Fourier identity: every Walsh–Hadamard coefficient of `(-1)^{IP_k}`
    has exact magnitude `2^k`. -/
theorem innerProd_fourier_abs (k : Nat) (u : Fin (2 * k) → Bool) :
    (sumOverInt (2 * k) (fun bs => sgn (xor (innerProdBits k bs) (bitDot u bs.get)))).natAbs =
    2 ^ k := by
  induction k with
  | zero =>
    simp [sumOverInt, innerProdBits, bitDot, xorFin, sgn]
  | succ k ih =>
    let u0 : Bool := u 0
    let u1 : Bool := u 1
    let u' : Fin (2 * k) → Bool := fun i => u i.succ.succ
    have hfactor :
        sumOverInt (2 * (k + 1)) (fun bs => sgn (xor (innerProdBits (k + 1) bs) (bitDot u bs.get))) =
        (sgn (xor (false && false) (xor (u0 && false) (u1 && false))) +
         sgn (xor (false && true)  (xor (u0 && false) (u1 && true))) +
         sgn (xor (true && false)  (xor (u0 && true)  (u1 && false))) +
         sgn (xor (true && true)   (xor (u0 && true)  (u1 && true)))) *
        sumOverInt (2 * k) (fun rest => sgn (xor (innerProdBits k rest) (bitDot u' rest.get))) := by
      simp only [Nat.mul_succ, sumOverInt]
      have hterm : ∀ (a b : Bool),
          sumOverInt (2 * k) (fun rest =>
            sgn (xor (innerProdBits (k + 1) (.cons a (.cons b rest)))
                     (bitDot u (Bits.cons a (.cons b rest)).get))) =
          sgn (xor (a && b) (xor (u0 && a) (u1 && b))) *
          sumOverInt (2 * k) (fun rest => sgn (xor (innerProdBits k rest) (bitDot u' rest.get))) := by
        intro a b
        rw [← sumOverInt_mul_left]
        apply sumOverInt_congr
        intro rest
        simp only [innerProdBits, bitDot]
        rw [← sgn_xor]
        congr 1
        change xor (xor (a && b) (innerProdBits k rest))
            (xor (u0 && a) (xor (u1 && b) (xorFin (2 * k) (fun i => u' i && rest.get i)))) =
          xor (xor (a && b) (xor (u0 && a) (u1 && b)))
            (xor (innerProdBits k rest) (xorFin (2 * k) (fun i => u' i && rest.get i)))
        cases a && b <;> cases innerProdBits k rest <;> cases u0 && a <;>
          cases u1 && b <;> cases xorFin (2 * k) (fun i => u' i && rest.get i) <;> rfl
      rw [hterm false false, hterm false true, hterm true false, hterm true true]
      grind
    rw [hfactor, Int.natAbs_mul, ih u']
    have h4 : (sgn (xor (false && false) (xor (u0 && false) (u1 && false))) +
               sgn (xor (false && true)  (xor (u0 && false) (u1 && true))) +
               sgn (xor (true && false)  (xor (u0 && true)  (u1 && false))) +
               sgn (xor (true && true)   (xor (u0 && true)  (u1 && true)))).natAbs = 2 := by
      cases u0 <;> cases u1 <;> decide
    rw [h4, Nat.pow_succ, Nat.mul_comm]

theorem bitDot_padZeros {n a : Nat} (z : Fin (n + a) → Bool) :
    ∃ z' : Fin n → Bool, ∀ x : Bits n, bitDot z (x.padZeros a).get = bitDot z' x.get := by
  induction a with
  | zero => exact ⟨z, fun _ => rfl⟩
  | succ a ih =>
    obtain ⟨z', hz'⟩ := ih (fun i => z i.succ)
    refine ⟨z', fun x => ?_⟩
    simp only [Bits.padZeros, bitDot, xorFin, get_cons_zero', get_cons_succ', Bool.and_false, Bool.false_xor]
    exact hz' x

theorem innerProd_evalPauliBasis_bound (k a : Nat) (p : Pauli (2 * k + a)) :
    (sumOverInt (2 * k) (fun x =>
      sgn (innerProdBits k x) * evalPauliBasis p (x.padZeros a))).natAbs ≤ 2 ^ k := by
  unfold evalPauliBasis
  cases (List.finRange (2 * k + a)).any (fun j => p.x j) with
  | true =>
    simp only [↓reduceIte, Int.mul_zero, sumOverInt_zero]
    exact Nat.zero_le _
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨z', hz'⟩ := bitDot_padZeros (n := 2 * k) (a := a) p.z
    have hpull : sumOverInt (2 * k) (fun x =>
        sgn (innerProdBits k x) * sgn (xor p.sign (bitDot p.z (x.padZeros a).get))) =
        sgn p.sign * sumOverInt (2 * k) (fun x =>
          sgn (xor (innerProdBits k x) (bitDot z' x.get))) := by
      rw [← sumOverInt_mul_left]
      apply sumOverInt_congr
      intro x
      rw [hz' x, ← sgn_xor, ← sgn_xor]
      congr 1
      cases innerProdBits k x <;> cases p.sign <;> cases bitDot z' x.get <;> rfl
    rw [hpull, Int.natAbs_mul, innerProd_fourier_abs k z']
    have hs : (sgn p.sign).natAbs = 1 := by cases p.sign <;> rfl
    rw [hs, Nat.one_mul]
    exact Nat.le_refl _

theorem innerProd_evalObsBasis_bound (k a : Nat) (obs : PauliObs (2 * k + a)) :
    (sumOverInt (2 * k) (fun x =>
      sgn (innerProdBits k x) * evalObsBasis obs (x.padZeros a))).natAbs ≤
    obsL1 obs * 2 ^ k := by
  induction obs with
  | nil =>
    simp only [evalObsBasis, Int.mul_zero, sumOverInt_zero, obsL1, Nat.zero_mul]
    exact Nat.le_refl _
  | cons term rest ih =>
    rcases term with ⟨w, p⟩
    simp only [evalObsBasis, obsL1]
    have hsplit : (fun x : Bits (2 * k) =>
        sgn (innerProdBits k x) * (w * evalPauliBasis p (x.padZeros a) + evalObsBasis rest (x.padZeros a))) =
        (fun x : Bits (2 * k) =>
        w * (sgn (innerProdBits k x) * evalPauliBasis p (x.padZeros a)) +
        sgn (innerProdBits k x) * evalObsBasis rest (x.padZeros a)) := by
      funext x; grind
    rw [hsplit, sumOverInt_add, sumOverInt_mul_left]
    have htri := Int.natAbs_add_le
      (w * sumOverInt (2 * k) (fun x => sgn (innerProdBits k x) * evalPauliBasis p (x.padZeros a)))
      (sumOverInt (2 * k) (fun x => sgn (innerProdBits k x) * evalObsBasis rest (x.padZeros a)))
    rw [Int.natAbs_mul] at htri
    have hp := innerProd_evalPauliBasis_bound k a p
    calc (w * sumOverInt (2 * k) (fun x => sgn (innerProdBits k x) * evalPauliBasis p (x.padZeros a)) +
          sumOverInt (2 * k) (fun x => sgn (innerProdBits k x) * evalObsBasis rest (x.padZeros a))).natAbs
        ≤ w.natAbs * (sumOverInt (2 * k) (fun x => sgn (innerProdBits k x) * evalPauliBasis p (x.padZeros a))).natAbs +
          (sumOverInt (2 * k) (fun x => sgn (innerProdBits k x) * evalObsBasis rest (x.padZeros a))).natAbs := htri
      _ ≤ w.natAbs * 2 ^ k + obsL1 rest * 2 ^ k := Nat.add_le_add (Nat.mul_le_mul_left _ hp) ih
      _ = (w.natAbs + obsL1 rest) * 2 ^ k := (Nat.add_mul _ _ _).symm

/-- **Unconditional linear Toffoli lower bound for `innerProdLang`**: every
    `{X, CNOT, Toffoli, H}` circuit `c : QuantumCircuit (2 * k)` deciding `innerProdLang`
    on length `2 * k` must satisfy `2 ^ k ≤ 3 * 2 ^ (toffoliCount c.gates)`, regardless
    of ancilla count, total gate count, or Hadamard count. -/
theorem innerProd_toffoli_lower_bound {k : Nat} (c : QuantumCircuit (2 * k))
    (hdec : ∀ x : Bits (2 * k),
      (innerProdBits k x = true → accepts (runQuantum c x) c.output) ∧
      (innerProdBits k x = false → rejects (runQuantum c x) c.output)) :
    2 ^ k ≤ 3 * 2 ^ toffoliCount c.gates := by
  let t := toffoliCount c.gates
  let obs := conjObsGates c.gates [(1, pauliZ c.output)]
  -- Lower bound: for every x, 3 * (-1)^(IP x) * E(x) ≥ 2^t
  have hpoint : ∀ x : Bits (2 * k),
      ((2 ^ t : Nat) : Int) ≤ 3 * (sgn (innerProdBits k x) * logToffoliSimExp c x) := by
    intro x
    cases hip : innerProdBits k x with
    | true =>
      have hacc := (hdec x).1 hip
      have hsim : logToffoliSimAccept c x = true := (logToffoliSimAccept_iff c x).mpr hacc
      unfold logToffoliSimAccept at hsim
      rw [decide_eq_true_iff] at hsim
      simp only [sgn_true]
      dsimp only [t]
      omega
    | false =>
      have hrej := (hdec x).2 hip
      have hsim := logToffoliSimExp_of_rejects c x hrej
      simp only [sgn_false, Int.one_mul]
      exact hsim
  have hlow : ((2 ^ (2 * k) : Nat) : Int) * ((2 ^ t : Nat) : Int) ≤
      3 * sumOverInt (2 * k) (fun x => sgn (innerProdBits k x) * logToffoliSimExp c x) := by
    rw [← sumOverInt_const, ← sumOverInt_mul_left]
    exact sumOverInt_le hpoint
  -- Upper bound: |∑ (-1)^(IP x) * E(x)| ≤ obsL1 obs * 2^k ≤ 4^t * 2^k
  have hupNat : (sumOverInt (2 * k) (fun x => sgn (innerProdBits k x) * logToffoliSimExp c x)).natAbs ≤
      4 ^ t * 2 ^ k := by
    have hb := innerProd_evalObsBasis_bound k c.ancillas obs
    have hl1 := conjObsGates_L1_le c.gates [(1, pauliZ c.output)]
    simp only [obsL1, Int.natAbs_one, Nat.add_zero, Nat.mul_one] at hl1
    exact Nat.le_trans hb (Nat.mul_le_mul_right _ hl1)
  have hlowNat : 2 ^ (2 * k) * 2 ^ t ≤
      3 * (sumOverInt (2 * k) (fun x => sgn (innerProdBits k x) * logToffoliSimExp c x)).natAbs := by
    have hle_abs : sumOverInt (2 * k) (fun x => sgn (innerProdBits k x) * logToffoliSimExp c x) ≤
        ((sumOverInt (2 * k) (fun x => sgn (innerProdBits k x) * logToffoliSimExp c x)).natAbs : Int) :=
      Int.le_natAbs
    omega
  have hcomb : 2 ^ (2 * k) * 2 ^ t ≤ 3 * (4 ^ t * 2 ^ k) :=
    Nat.le_trans hlowNat (Nat.mul_le_mul_left 3 hupNat)
  have hrewrite1 : 2 ^ (2 * k) * 2 ^ t = (2 ^ k * 2 ^ t) * 2 ^ k := by
    rw [Nat.mul_comm 2 k, Nat.pow_mul, Nat.pow_two]; grind
  have hrewrite2 : 3 * (4 ^ t * 2 ^ k) = (2 ^ k * 2 ^ t) * (3 * 2 ^ t) := by
    have h4 : 4 ^ t = 2 ^ t * 2 ^ t := by
      rw [show (4 : Nat) = 2 * 2 from rfl, Nat.mul_pow]
    rw [h4]; grind
  rw [hrewrite1, hrewrite2] at hcomb
  exact Nat.le_of_mul_le_mul_left hcomb (Nat.mul_pos (Nat.two_pow_pos k) (Nat.two_pow_pos t))

private theorem quad_lt_two_pow (t : Nat) : t * (t + 3) < 2 ^ (t + 3) := by
  induction t with
  | zero => decide
  | succ t ih =>
    match t with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | t + 3 =>
      have h1 : (t + 3 + 1) * (t + 3 + 1 + 3) ≤ 2 * ((t + 3) * (t + 3 + 3)) := by grind
      have h2 : 2 ^ (t + 3 + 1 + 3) = 2 * 2 ^ (t + 3 + 3) := by
        rw [show t + 3 + 1 + 3 = (t + 3 + 3) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      omega

private theorem exp_beats_poly (c d : Nat) : ∃ k : Nat, 3 * 2 ^ d * (2 * k + 1) ^ c < 2 ^ k := by
  let A := d + 2 + 2 * c
  let t := A + c + 1
  let s := t + 3
  refine ⟨2 ^ s, ?_⟩
  have h3 : 3 * 2 ^ d ≤ 2 ^ (d + 2) := by
    rw [Nat.pow_add]; omega
  have hk : 2 * 2 ^ s + 1 ≤ 2 ^ (s + 2) := by
    have hpos : 1 ≤ 2 ^ s := Nat.two_pow_pos s
    have h4 : 2 ^ (s + 2) = 4 * 2 ^ s := by
      rw [Nat.pow_add]; omega
    omega
  have hpow : (2 * 2 ^ s + 1) ^ c ≤ 2 ^ (c * (s + 2)) := by
    calc (2 * 2 ^ s + 1) ^ c ≤ (2 ^ (s + 2)) ^ c := Nat.pow_le_pow_left hk c
      _ = 2 ^ ((s + 2) * c) := (Nat.pow_mul 2 (s + 2) c).symm
      _ = 2 ^ (c * (s + 2)) := by rw [Nat.mul_comm]
  have hprod : 3 * 2 ^ d * (2 * 2 ^ s + 1) ^ c ≤ 2 ^ (d + 2 + c * (s + 2)) := by
    calc 3 * 2 ^ d * (2 * 2 ^ s + 1) ^ c
        ≤ 2 ^ (d + 2) * 2 ^ (c * (s + 2)) := Nat.mul_le_mul h3 hpow
      _ = 2 ^ (d + 2 + c * (s + 2)) := (Nat.pow_add 2 _ _).symm
  have hexp : d + 2 + c * (s + 2) < 2 ^ s := by
    have hq : t * (t + 3) < 2 ^ s := quad_lt_two_pow t
    have hlin : d + 2 + c * (s + 2) ≤ t * (t + 3) := by
      dsimp only [t, s, A]; grind
    omega
  exact Nat.lt_of_le_of_lt hprod (Nat.pow_lt_pow_right (by omega) hexp)

/-- **Unconditional refutation of `LogToffoli` universality**: NO `LogToffoli` quantum
    circuit family (even non-uniform, arbitrary ancillas, arbitrary Hadamards) can decide
    `innerProdLang`. -/
theorem innerProd_not_logToffoli :
    ¬ ∃ f : QuantumFamily, DecidesQuantum f innerProdLang ∧ LogToffoli f := by
  rintro ⟨f, hDec, c, d, hcd⟩
  obtain ⟨k, hk⟩ := exp_beats_poly c d
  have hdec_k : ∀ x : Bits (2 * k),
      (innerProdBits k x = true → accepts (runQuantum (f (2 * k)) x) (f (2 * k)).output) ∧
      (innerProdBits k x = false → rejects (runQuantum (f (2 * k)) x) (f (2 * k)).output) := by
    intro x
    have hx := hDec x.toList
    have dec_cast : ∀ {a b : Nat} (h : a = b) (u : Bits a) (v : Bits b), v = h ▸ u →
        (accepts (runQuantum (f b) v) (f b).output ↔ accepts (runQuantum (f a) u) (f a).output) ∧
        (rejects (runQuantum (f b) v) (f b).output ↔ rejects (runQuantum (f a) u) (f a).output) := by
      intro a b h u v hv; subst h; subst hv; exact ⟨Iff.rfl, Iff.rfl⟩
    have htr := dec_cast x.toList_length.symm x (Bits.ofList x.toList) (Bits.ofList_toList x)
    have hout := htr.1
    have houtR := htr.2
    constructor
    · intro ht
      have hL : innerProdLang x.toList := by
        unfold innerProdLang; rw [innerProdList_toList]; exact ht
      exact hout.mp (hx.1 hL)
    · intro hf
      have hnL : ¬ innerProdLang x.toList := by
        unfold innerProdLang; rw [innerProdList_toList, hf]; decide
      exact houtR.mp (hx.2 hnL)
  have hlb := innerProd_toffoli_lower_bound (f (2 * k)) hdec_k
  have hub : 2 ^ toffoliCount (f (2 * k)).gates ≤ 2 ^ d * (2 * k + 1) ^ c := by
    calc 2 ^ toffoliCount (f (2 * k)).gates
        ≤ 2 ^ (c * Nat.log2 (2 * k) + d) := Nat.pow_le_pow_right (by omega) (hcd (2 * k))
      _ = 2 ^ d * (2 ^ Nat.log2 (2 * k)) ^ c := by
          rw [Nat.pow_add, Nat.mul_comm, Nat.mul_comm c, Nat.pow_mul]
      _ ≤ 2 ^ d * (2 * k + 1) ^ c :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (two_pow_log2_le (2 * k)) c)
  have hle : 2 ^ k ≤ 3 * 2 ^ d * (2 * k + 1) ^ c := by
    calc 2 ^ k ≤ 3 * 2 ^ toffoliCount (f (2 * k)).gates := hlb
      _ ≤ 3 * (2 ^ d * (2 * k + 1) ^ c) := Nat.mul_le_mul_left 3 hub
      _ = 3 * 2 ^ d * (2 * k + 1) ^ c := (Nat.mul_assoc 3 _ _).symm
  omega

end PvsBQP
