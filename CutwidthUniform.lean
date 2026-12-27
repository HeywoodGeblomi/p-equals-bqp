import CutwidthCore
import StabRankUniform

/-!
# P-Uniform Bounded-Cutwidth Tensor-Network Simulation (`CutwidthUniform`)

This module lifts the exact Markov–Shi bounded-cutwidth reduced-density-matrix contraction
from `CutwidthCore` to full **P-uniform (`UniformP`)** classical simulation, proves a strict
separation witness defeating `LogHadamard`, `LogToffoli`, `SplitLogToffoli`, and `LogStabSplit`
(with an exponential adaptive stabilizer decomposition), and
establishes the tightened open residual `CutwidthCoreCompressionOpen`.
-/

namespace PvsBQP
namespace CutwidthUniform

open PvsBQP.CutwidthCore
open PvsBQP.StabRankCore
open PvsBQP.StabRankUniform
open PvsBQP.TableauToffoliCore
open PvsBQP.TableauToffoliUniform
open PvsBQP.LogToffoliUniform
open PvsBQP.CliffordUniform
open PvsBQP.SparseHadamardAttack
open PvsBQP.InterferenceAttack
open PvsBQP.FinalInterferenceAttack
open PvsBQP.PropZXCore
open LHC

/-! ## 1. `LogCutwidth` & Two's-Complement Arithmetic Gadgets -/

/-- A quantum circuit family has logarithmic cutwidth if its working frontier size is `O(log n)`. -/
def LogCutwidth (f : QuantumFamily) : Prop :=
  ∃ a b : Nat, ∀ n, cutwidth (f n) ≤ a * Nat.log2 n + b

/-- Canonical `B`-bit unsigned two's-complement representative of an integer `v`. -/
def toTC (B : Nat) (v : Int) : Nat :=
  (v % ((2 ^ B : Nat) : Int)).toNat

theorem toTC_lt (B : Nat) (v : Int) : toTC B v < 2 ^ B := by
  unfold toTC
  have hpos : (0 : Int) < ((2 ^ B : Nat) : Int) :=
    Int.natCast_pos.mpr (Nat.pos_of_ne_zero (Nat.ne_of_gt (Nat.one_le_pow B 2 (by decide))))
  have hlt := Int.emod_lt_of_pos v hpos
  have hnn := Int.emod_nonneg v (Int.ne_of_gt hpos)
  omega

theorem toTC_zero (B : Nat) : toTC B 0 = 0 := by
  unfold toTC; simp

theorem toTC_one {B : Nat} (hB : 1 ≤ B) : toTC B 1 = 1 := by
  unfold toTC
  have h2 : 2 ≤ 2 ^ B := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) hB
  have : (1 : Int) % ((2 ^ B : Nat) : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
  rw [this]; rfl

theorem toTC_ofNat (B k : Nat) : toTC B (k : Int) = k % 2 ^ B := by
  unfold toTC
  rw [← Int.natCast_emod, Int.toNat_natCast]

theorem toTC_add (B : Nat) (u v : Int) :
    toTC B (u + v) = (toTC B u + toTC B v) % 2 ^ B := by
  unfold toTC
  have hpos : (0 : Int) < ((2 ^ B : Nat) : Int) :=
    Int.natCast_pos.mpr (Nat.pos_of_ne_zero (Nat.ne_of_gt (Nat.one_le_pow B 2 (by decide))))
  have hu := Int.emod_nonneg u (Int.ne_of_gt hpos)
  have hv := Int.emod_nonneg v (Int.ne_of_gt hpos)
  have hEq : (u + v) % ((2 ^ B : Nat) : Int) =
      ((u % ((2 ^ B : Nat) : Int)) + (v % ((2 ^ B : Nat) : Int))) % ((2 ^ B : Nat) : Int) := by
    rw [Int.add_emod]
  rw [hEq]
  have hcast : (u % ((2 ^ B : Nat) : Int)) + (v % ((2 ^ B : Nat) : Int)) =
      (((u % ((2 ^ B : Nat) : Int)).toNat + (v % ((2 ^ B : Nat) : Int)).toNat : Nat) : Int) := by
    omega
  rw [hcast, ← Int.natCast_emod, Int.toNat_natCast]

theorem toTC_sub (B : Nat) (u v : Int) :
    toTC B (u - v) = (toTC B u + (2 ^ B - 1 - toTC B v) + 1) % 2 ^ B := by
  unfold toTC
  have hpow : 1 ≤ 2 ^ B := Nat.one_le_pow B 2 (by decide)
  have hpos : (0 : Int) < ((2 ^ B : Nat) : Int) := Int.natCast_pos.mpr (Nat.pos_of_ne_zero (Nat.ne_of_gt hpow))
  have hu0 := Int.emod_nonneg u (Int.ne_of_gt hpos)
  have hv0 := Int.emod_nonneg v (Int.ne_of_gt hpos)
  have hvlt := Int.emod_lt_of_pos v hpos
  have hvnat : (v % ((2 ^ B : Nat) : Int)).toNat < 2 ^ B := by omega
  have hEq : (u - v) % ((2 ^ B : Nat) : Int) =
      ((u % ((2 ^ B : Nat) : Int)) + (((2 ^ B : Nat) : Int) - (v % ((2 ^ B : Nat) : Int)))) % ((2 ^ B : Nat) : Int) := by
    have h1 : (((2 ^ B : Nat) : Int) - v % ((2 ^ B : Nat) : Int)) % ((2 ^ B : Nat) : Int) =
        (-(v % ((2 ^ B : Nat) : Int))) % ((2 ^ B : Nat) : Int) := by
      have : ((2 ^ B : Nat) : Int) - v % ((2 ^ B : Nat) : Int) =
          (-(v % ((2 ^ B : Nat) : Int))) + ((2 ^ B : Nat) : Int) := by omega
      rw [this, Int.add_emod_right]
    have h2 : (-v) % ((2 ^ B : Nat) : Int) = (-(v % ((2 ^ B : Nat) : Int))) % ((2 ^ B : Nat) : Int) := by
      have hd := Int.mul_ediv_add_emod v ((2 ^ B : Nat) : Int)
      have h3 : -v = (-(v % ((2 ^ B : Nat) : Int))) + ((2 ^ B : Nat) : Int) * (-(v / ((2 ^ B : Nat) : Int))) := by
        rw [Int.mul_neg]; omega
      rw [h3, Int.add_mul_emod_self_left]
    rw [Int.sub_eq_add_neg, Int.add_emod, h2, ← h1, ← Int.add_emod, Int.emod_add_emod]
  rw [hEq]
  have hcast : (u % ((2 ^ B : Nat) : Int)) + (((2 ^ B : Nat) : Int) - (v % ((2 ^ B : Nat) : Int))) =
      (((u % ((2 ^ B : Nat) : Int)).toNat + (2 ^ B - 1 - (v % ((2 ^ B : Nat) : Int)).toNat) + 1 : Nat) : Int) := by
    omega
  rw [hcast, ← Int.natCast_emod, Int.toNat_natCast]

theorem testBit_toTC_sub_sign {B : Nat} (hB : 1 ≤ B) {u thr : Nat}
    (hu : u < 2 ^ (B - 1)) (hthr : thr < 2 ^ (B - 1)) :
    (toTC B ((u : Int) - (thr : Int))).testBit (B - 1) = decide (u < thr) := by
  have hpow : 2 ^ B = 2 * 2 ^ (B - 1) := by
    calc 2 ^ B = 2 ^ ((B - 1) + 1) := by congr 1; omega
      _ = 2 ^ (B - 1) * 2 := Nat.pow_succ 2 (B - 1)
      _ = 2 * 2 ^ (B - 1) := Nat.mul_comm _ 2
  have hpos : 0 < 2 ^ (B - 1) := Nat.pos_of_ne_zero (Nat.ne_of_gt (Nat.one_le_pow _ 2 (by decide)))
  unfold toTC
  by_cases hlt : u < thr
  · simp only [hlt, decide_true]
    have hmod : ((u : Int) - (thr : Int)) % ((2 ^ B : Nat) : Int) =
        ((2 ^ B + u - thr : Nat) : Int) := by
      have h1 : (u : Int) - (thr : Int) = ((2 ^ B + u - thr : Nat) : Int) + ((2 ^ B : Nat) : Int) * (-1) := by omega
      rw [h1, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod, Int.toNat_natCast]
    have hlo : 2 ^ (B - 1) ≤ 2 ^ B + u - thr := by omega
    have hhi : 2 ^ B + u - thr < 2 * 2 ^ (B - 1) := by omega
    have hdiv : (2 ^ B + u - thr) / 2 ^ (B - 1) = 1 := by
      have h1 : 1 ≤ (2 ^ B + u - thr) / 2 ^ (B - 1) := (Nat.le_div_iff_mul_le hpos).mpr (by omega)
      have h2 : (2 ^ B + u - thr) / 2 ^ (B - 1) < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)
      omega
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]; rfl
  · simp only [hlt, decide_false]
    have hmod : ((u : Int) - (thr : Int)) % ((2 ^ B : Nat) : Int) = ((u - thr : Nat) : Int) := by
      have h1 : (u : Int) - (thr : Int) = ((u - thr : Nat) : Int) := by omega
      rw [h1]; exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod, Int.toNat_natCast]
    have hdiv : (u - thr) / 2 ^ (B - 1) = 0 := Nat.div_eq_of_lt (by omega)
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]; rfl

theorem testBit_compl_nat {B x j : Nat} (hx : x < 2 ^ B) (hj : j < B) :
    (2 ^ B - 1 - x).testBit j = !(x.testBit j) := by
  have hsum : x + (2 ^ B - 1 - x) = 2 ^ B - 1 := by omega
  have h1 : ∀ (n a b : Nat), a + b = 2 ^ n - 1 → ∀ k < n,
      (a.testBit k ^^ b.testBit k) = true ∧ (a.testBit k && b.testBit k) = false := by
    intro n
    induction n with
    | zero => intro _ _ _ k hk; omega
    | succ n ih =>
      intro a b hab k hk
      have hpow : 2 ^ (n + 1) - 1 = 2 * (2 ^ n - 1) + 1 := by
        have hp : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
        rw [Nat.pow_succ]; omega
      rw [hpow] at hab
      cases k with
      | zero =>
        simp only [Nat.testBit_zero]
        have hm : a % 2 + b % 2 = 1 := by omega
        have ha : a % 2 < 2 := Nat.mod_lt a (by decide)
        have hb : b % 2 < 2 := Nat.mod_lt b (by decide)
        have hm0 : (a % 2 == 1) = false ∨ (a % 2 == 1) = true := by cases (a % 2 == 1) <;> simp
        rcases hm0 with h0 | h1
        · have ha0 : a % 2 = 0 := by
            cases h : a % 2 with | zero => rfl | succ r => simp_all; omega
          have hb1 : b % 2 = 1 := by omega
          simp [ha0, hb1]
        · have ha1 : a % 2 = 1 := by
            cases h : a % 2 with | zero => simp_all | succ r => omega
          have hb0 : b % 2 = 0 := by omega
          simp [ha1, hb0]
      | succ k =>
        rw [Nat.testBit_succ, Nat.testBit_succ]
        exact ih (a / 2) (b / 2) (by omega) k (Nat.lt_of_succ_lt_succ hk)
  have ⟨hx1, _⟩ := h1 B x (2 ^ B - 1 - x) hsum j hj
  cases hx' : x.testBit j <;> cases hc' : (2 ^ B - 1 - x).testBit j <;> simp_all

/-! ### `B`-Bit Ripple-Carry Adder / Subtractor in `LHC.NG` -/

/-- One full-adder bit cell (pure SSA, all outputs start at `0`). -/
def fullAdderBitG (sub : Bool) (xBit yBit outBit cIn yInv pBit gBit cOut : Nat) : List NG :=
  copyG yBit yInv ++
  (if sub then notG yInv else []) ++
  copyG xBit outBit ++
  copyG yInv outBit ++
  copyG cIn outBit ++
  copyG xBit pBit ++
  copyG yInv pBit ++
  andG xBit yInv gBit ++
  copyG gBit cOut ++
  andG pBit cIn cOut

/-- `B`-bit two's-complement adder (`sub = false`) or subtractor (`sub = true`).
    Reads `x` at `[xBase, xBase + B)` and `y` at `[yBase, yBase + B)`.
    Writes result to `[outBase, outBase + B)` and scratch to `[carryBase, carryBase + 4 * B + 1)`. -/
def addSubG (B : Nat) (sub : Bool) (xBase yBase outBase carryBase : Nat) : List NG :=
  (if sub then notG carryBase else []) ++
  (List.range B).flatMap fun j =>
    fullAdderBitG sub (xBase + j) (yBase + j) (outBase + j)
      (carryBase + 4 * j) (carryBase + 4 * j + 1) (carryBase + 4 * j + 2)
      (carryBase + 4 * j + 3) (carryBase + 4 * (j + 1))

/-- Copy `B` bits from `src` into fresh zero wires `dst`. -/
def copyRegG (B src dst : Nat) : List NG :=
  (List.range B).flatMap fun j => copyG (src + j) (dst + j)

/-- Conditionally copy `B` bits from `src` into fresh zero wires `dst` gated by `cond`. -/
def andRegG (B cond src dst : Nat) : List NG :=
  (List.range B).flatMap fun j => andG cond (src + j) (dst + j)

theorem fullAdderBitG_length (sub : Bool) (xBit yBit outBit cIn yInv pBit gBit cOut : Nat) :
    (fullAdderBitG sub xBit yBit outBit cIn yInv pBit gBit cOut).length ≤ 19 := by
  unfold fullAdderBitG
  cases sub <;> simp [copyG, notG, andG]

theorem addSubG_length (B : Nat) (sub : Bool) (xBase yBase outBase carryBase : Nat) :
    (addSubG B sub xBase yBase outBase carryBase).length ≤ 19 * B + 1 := by
  unfold addSubG
  have hfm : ∀ (l : List Nat), ((l.flatMap fun j =>
      fullAdderBitG sub (xBase + j) (yBase + j) (outBase + j)
        (carryBase + 4 * j) (carryBase + 4 * j + 1) (carryBase + 4 * j + 2)
        (carryBase + 4 * j + 3) (carryBase + 4 * (j + 1))).length) ≤ 19 * l.length := by
    intro l; induction l with
    | nil => simp
    | cons a r ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have h1 := fullAdderBitG_length sub (xBase + a) (yBase + a) (outBase + a)
        (carryBase + 4 * a) (carryBase + 4 * a + 1) (carryBase + 4 * a + 2)
        (carryBase + 4 * a + 3) (carryBase + (4 * a + 4))
      rw [Nat.mul_succ]; have := ih; omega
  have h2 := hfm (List.range B)
  rw [List.length_range] at h2
  rw [List.length_append]
  cases sub
  · simp only [Bool.false_eq_true, ↓reduceIte, List.length_nil]; omega
  · simp only [↓reduceIte, notG, List.length_cons, List.length_nil]; omega

theorem copyRegG_length (B src dst : Nat) : (copyRegG B src dst).length = 2 * B := by
  unfold copyRegG
  have hfm : ∀ (l : List Nat), (l.flatMap fun j => copyG (src + j) (dst + j)).length = 2 * l.length := by
    intro l; induction l with
    | nil => simp
    | cons a r ih => rw [List.flatMap_cons, List.length_append, ih, List.length_cons]; simp only [copyG, List.length_cons, List.length_nil]; omega
  rw [hfm, List.length_range]

theorem andRegG_length (B cond src dst : Nat) : (andRegG B cond src dst).length = 2 * B := by
  unfold andRegG
  have hfm : ∀ (l : List Nat), (l.flatMap fun j => andG cond (src + j) (dst + j)).length = 2 * l.length := by
    intro l; induction l with
    | nil => simp
    | cons a r ih => rw [List.flatMap_cons, List.length_append, ih, List.length_cons]; simp only [andG, List.length_cons, List.length_nil]; omega
  rw [hfm, List.length_range]

private theorem fullAdder_arith (xb yb cb : Bool) :
    let s := xb ^^ yb ^^ cb
    let c := (xb && yb) ^^ ((xb ^^ yb) && cb)
    (if s then 1 else 0) + 2 * (if c then 1 else 0) =
    (if xb then 1 else 0) + (if yb then 1 else 0) + (if cb then 1 else 0) := by
  cases xb <;> cases yb <;> cases cb <;> decide

private theorem addSubG_spec_aux {W B : Nat} (sub : Bool) (xBase yBase outBase carryBase : Nat)
    (X Y : Nat) (e : Env)
    (hz : e 0 = false)
    (hxW : xBase + B ≤ W) (hyW : yBase + B ≤ W)
    (hoW : outBase + B ≤ W) (hcW : carryBase + 4 * B + 1 ≤ W)
    (h0o : 0 < outBase) (h0c : 0 < carryBase)
    -- Disjointness: outputs & carries are disjoint from inputs and from each other
    (hxo : xBase + B ≤ outBase ∨ outBase + B ≤ xBase)
    (hyo : yBase + B ≤ outBase ∨ outBase + B ≤ yBase)
    (hxc : xBase + B ≤ carryBase ∨ carryBase + 4 * B + 1 ≤ xBase)
    (hyc : yBase + B ≤ carryBase ∨ carryBase + 4 * B + 1 ≤ yBase)
    (hoc : outBase + B ≤ carryBase ∨ carryBase + 4 * B + 1 ≤ outBase)
    -- Initial values
    (heX : ∀ j < B, e (xBase + j) = X.testBit j)
    (heY : ∀ j < B, e (yBase + j) = Y.testBit j)
    (heO : ∀ j < B, e (outBase + j) = false)
    (heC : ∀ j < 4 * B + 1, e (carryBase + j) = false) :
    let e' := runN W (addSubG B sub xBase yBase outBase carryBase) e
    let Y' := if sub then 2 ^ B - 1 - Y % 2 ^ B else Y % 2 ^ B
    let cin0 := if sub then 1 else 0
    (∀ j < B, e' (outBase + j) = ((X % 2 ^ B + Y' + cin0) % 2 ^ B).testBit j) ∧
    (∀ i, ¬(outBase ≤ i ∧ i < outBase + B) → ¬(carryBase ≤ i ∧ i < carryBase + 4 * B + 1) → e' i = e i) := by
  let Y' := if sub then 2 ^ B - 1 - Y % 2 ^ B else Y % 2 ^ B
  let cin0 := if sub then 1 else 0
  let e0 := runN W (if sub then notG carryBase else []) e
  have he0_eq : ∀ i, e0 i = if i = carryBase then sub else e i := by
    intro i
    cases sub
    · simp only [e0, Bool.false_eq_true, ↓reduceIte, runN_nil]
      by_cases hi : i = carryBase
      · subst hi; simpa using heC 0 (by omega)
      · simp [hi]
    · simp only [e0, ↓reduceIte]
      rw [notG_run e hz (by omega) h0c i]
      by_cases hi : i = carryBase
      · subst hi; simpa using heC 0 (by omega)
      · simp [hi]
  have hY'_bit : ∀ j < B, Y'.testBit j = if sub then !(Y.testBit j) else Y.testBit j := by
    intro j hj
    cases sub
    · simp only [Y', Bool.false_eq_true, ↓reduceIte, Nat.testBit_mod_two_pow, hj, decide_true, Bool.true_and]
    · simp only [Y', ↓reduceIte]
      rw [testBit_compl_nat (Nat.mod_lt Y (Nat.pos_of_ne_zero (Nat.ne_of_gt (Nat.one_le_pow B 2 (by decide))))) hj,
          Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and]
  -- Loop invariant over `k ≤ B`:
  let Inv (k : Nat) (ek : Env) : Prop :=
    ek 0 = false ∧
    (∀ i, ¬(outBase ≤ i ∧ i < outBase + k) → ¬(carryBase ≤ i ∧ i < carryBase + 4 * k + 1) → ek i = e i) ∧
    (∀ j < k, ek (outBase + j) = ((X % 2 ^ B + Y' + cin0) % 2 ^ k).testBit j) ∧
    (ek (carryBase + 4 * k) = decide (2 ^ k ≤ (X % 2 ^ k) + (Y' % 2 ^ k) + cin0))
  have hInv0 : Inv 0 e0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [he0_eq 0]; simp [hz, show (0 : Nat) ≠ carryBase by omega]
    · intro i _ hnc; rw [he0_eq i]; simp [show i ≠ carryBase by omega]
    · intro j hj; omega
    · rw [he0_eq (carryBase + 4 * 0)]; simp only [Nat.mul_zero, Nat.add_zero, ↓reduceIte, Nat.pow_zero, Nat.mod_one, Nat.zero_add, cin0]; cases sub <;> rfl
  have hstep : ∀ (k : Nat) (hk : k < B) (ek : Env), Inv k ek →
      Inv (k + 1) (runN W (fullAdderBitG sub (xBase + k) (yBase + k) (outBase + k)
        (carryBase + 4 * k) (carryBase + 4 * k + 1) (carryBase + 4 * k + 2)
        (carryBase + 4 * k + 3) (carryBase + 4 * (k + 1))) ek) := by
    intro k hk ek ⟨hzk, hframe, hout, hcin⟩
    have hx_eq : ek (xBase + k) = X.testBit k := by
      rw [hframe (xBase + k) (by omega) (by omega), heX k hk]
    have hy_eq : ek (yBase + k) = Y.testBit k := by
      rw [hframe (yBase + k) (by omega) (by omega), heY k hk]
    have ho_eq : ek (outBase + k) = false := by
      rw [hframe (outBase + k) (by omega) (by omega), heO k hk]
    have hyi_eq : ek (carryBase + 4 * k + 1) = false := by
      rw [hframe _ (by omega) (by omega)]; simpa [Nat.add_assoc] using heC (4 * k + 1) (by omega)
    have hp_eq : ek (carryBase + 4 * k + 2) = false := by
      rw [hframe _ (by omega) (by omega)]; simpa [Nat.add_assoc] using heC (4 * k + 2) (by omega)
    have hg_eq : ek (carryBase + 4 * k + 3) = false := by
      rw [hframe _ (by omega) (by omega)]; simpa [Nat.add_assoc] using heC (4 * k + 3) (by omega)
    have hco_eq : ek (carryBase + 4 * (k + 1)) = false := by
      rw [hframe _ (by omega) (by omega), heC (4 * (k + 1)) (by omega)]
    let xb := X.testBit k
    let yb := if sub then !(Y.testBit k) else Y.testBit k
    let cb := ek (carryBase + 4 * k)
    -- Step through the 10 small gadgets in `fullAdderBitG`:
    unfold fullAdderBitG
    simp only [runN_append]
    let e1 := runN W (copyG (yBase + k) (carryBase + 4 * k + 1)) ek
    have he1 : ∀ i, e1 i = if i = carryBase + 4 * k + 1 then Y.testBit k else ek i := fun i => by
      dsimp only [e1]
      rw [copyG_run ek hzk (by omega) (by omega) (by omega) (by omega) i]
      by_cases hi : i = carryBase + 4 * k + 1
      · subst hi; rw [ite_eq_left rfl, ite_eq_left rfl, hyi_eq, hy_eq, Bool.false_xor]
      · rw [ite_eq_right hi, ite_eq_right hi]
    have hz1 : e1 0 = false := by rw [he1 0, ite_eq_right (by omega)]; exact hzk
    let e2 := runN W (if sub then notG (carryBase + 4 * k + 1) else []) e1
    have he2 : ∀ i, e2 i = if i = carryBase + 4 * k + 1 then yb else ek i := fun i => by
      cases sub
      · simp only [e2, Bool.false_eq_true, ↓reduceIte, runN_nil, he1, yb]
      · simp only [e2, ↓reduceIte]
        rw [notG_run e1 hz1 (by omega) (by omega) i, he1 i]
        by_cases hi : i = carryBase + 4 * k + 1
        · subst hi; rw [ite_eq_left rfl, ite_eq_left rfl, he1, ite_eq_left rfl]; rfl
        · rw [ite_eq_right hi, ite_eq_right hi, ite_eq_right hi]
    have hz2 : e2 0 = false := by rw [he2 0, ite_eq_right (by omega)]; exact hzk
    let e3 := runN W (copyG (xBase + k) (outBase + k)) e2
    have he3 : ∀ i, e3 i = if i = outBase + k then xb else e2 i := fun i => by
      dsimp only [e3]
      rw [copyG_run e2 hz2 (by omega) (by omega) (by omega) (by omega) i]
      by_cases hi : i = outBase + k
      · subst hi
        have h1 : e2 (outBase + k) = false := by rw [he2, ite_eq_right (by omega)]; exact ho_eq
        have h2 : e2 (xBase + k) = xb := by rw [he2, ite_eq_right (by omega)]; exact hx_eq
        rw [ite_eq_left rfl, ite_eq_left rfl, h1, h2, Bool.false_xor]
      · rw [ite_eq_right hi, ite_eq_right hi]
    have hz3 : e3 0 = false := by rw [he3 0, ite_eq_right (by omega)]; exact hz2
    let e4 := runN W (copyG (carryBase + 4 * k + 1) (outBase + k)) e3
    have he4 : ∀ i, e4 i = if i = outBase + k then xb ^^ yb else e2 i := fun i => by
      dsimp only [e4]
      rw [copyG_run e3 hz3 (by omega) (by omega) (by omega) (by omega) i]
      by_cases hi : i = outBase + k
      · subst hi
        have h1 : e3 (outBase + k) = xb := by rw [he3, ite_eq_left rfl]
        have h2 : e3 (carryBase + 4 * k + 1) = yb := by
          rw [he3, ite_eq_right (by omega), he2, ite_eq_left rfl]
        rw [ite_eq_left rfl, ite_eq_left rfl, h1, h2]
      · rw [ite_eq_right hi, ite_eq_right hi, he3, ite_eq_right hi]
    have hz4 : e4 0 = false := by rw [he4 0, ite_eq_right (by omega)]; exact hz2
    let e5 := runN W (copyG (carryBase + 4 * k) (outBase + k)) e4
    have he5 : ∀ i, e5 i = if i = outBase + k then xb ^^ yb ^^ cb else e2 i := fun i => by
      dsimp only [e5]
      rw [copyG_run e4 hz4 (by omega) (by omega) (by omega) (by omega) i]
      by_cases hi : i = outBase + k
      · subst hi
        have h1 : e4 (outBase + k) = (xb ^^ yb) := by rw [he4, ite_eq_left rfl]
        have h2 : e4 (carryBase + 4 * k) = cb := by
          rw [he4, ite_eq_right (show carryBase + 4 * k ≠ outBase + k by omega),
              he2, ite_eq_right (show carryBase + 4 * k ≠ carryBase + 4 * k + 1 by omega)]
        rw [ite_eq_left rfl, ite_eq_left rfl, h1, h2]
      · rw [ite_eq_right hi, ite_eq_right hi, he4, ite_eq_right hi]
    have hz5 : e5 0 = false := by rw [he5 0, ite_eq_right (by omega)]; exact hz2
    let e6 := runN W (copyG (xBase + k) (carryBase + 4 * k + 2)) e5
    have he6 : ∀ i, e6 i = if i = carryBase + 4 * k + 2 then xb else e5 i := fun i => by
      dsimp only [e6]
      rw [copyG_run e5 hz5 (by omega) (by omega) (by omega) (by omega) i]
      by_cases hi : i = carryBase + 4 * k + 2
      · subst hi
        have h1 : e5 (carryBase + 4 * k + 2) = false := by
          rw [he5, ite_eq_right (by omega), he2, ite_eq_right (by omega)]; exact hp_eq
        have h2 : e5 (xBase + k) = xb := by
          rw [he5, ite_eq_right (by omega), he2, ite_eq_right (by omega)]; exact hx_eq
        rw [ite_eq_left rfl, ite_eq_left rfl, h1, h2, Bool.false_xor]
      · rw [ite_eq_right hi, ite_eq_right hi]
    have hz6 : e6 0 = false := by rw [he6 0, ite_eq_right (by omega)]; exact hz5
    let e7 := runN W (copyG (carryBase + 4 * k + 1) (carryBase + 4 * k + 2)) e6
    have he7 : ∀ i, e7 i = if i = carryBase + 4 * k + 2 then xb ^^ yb else e5 i := fun i => by
      dsimp only [e7]
      rw [copyG_run e6 hz6 (by omega) (by omega) (by omega) (by omega) i]
      by_cases hi : i = carryBase + 4 * k + 2
      · subst hi
        have h1 : e6 (carryBase + 4 * k + 2) = xb := by rw [he6, ite_eq_left rfl]
        have h2 : e6 (carryBase + 4 * k + 1) = yb := by
          rw [he6, ite_eq_right (by omega), he5, ite_eq_right (by omega), he2, ite_eq_left rfl]
        rw [ite_eq_left rfl, ite_eq_left rfl, h1, h2]
      · rw [ite_eq_right hi, ite_eq_right hi, he6, ite_eq_right hi]
    have hz7 : e7 0 = false := by rw [he7 0, ite_eq_right (by omega)]; exact hz5
    let e8 := runN W (andG (xBase + k) (carryBase + 4 * k + 1) (carryBase + 4 * k + 3)) e7
    have he8 : ∀ i, e8 i = if i = carryBase + 4 * k + 3 then xb && yb else e7 i := fun i => by
      dsimp only [e8]
      rw [andG_run e7 hz7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) i]
      by_cases hi : i = carryBase + 4 * k + 3
      · subst hi
        have h1 : e7 (carryBase + 4 * k + 3) = false := by
          rw [he7, ite_eq_right (by omega), he5, ite_eq_right (by omega), he2, ite_eq_right (by omega)]; exact hg_eq
        have h2 : e7 (xBase + k) = xb := by
          rw [he7, ite_eq_right (by omega), he5, ite_eq_right (by omega), he2, ite_eq_right (by omega)]; exact hx_eq
        have h3 : e7 (carryBase + 4 * k + 1) = yb := by
          rw [he7, ite_eq_right (by omega), he5, ite_eq_right (by omega), he2, ite_eq_left rfl]
        rw [ite_eq_left rfl, ite_eq_left rfl, h1, h2, h3, Bool.false_xor]
      · rw [ite_eq_right hi, ite_eq_right hi]
    have hz8 : e8 0 = false := by rw [he8 0, ite_eq_right (by omega)]; exact hz7
    let e9 := runN W (copyG (carryBase + 4 * k + 3) (carryBase + 4 * (k + 1))) e8
    have he9 : ∀ i, e9 i = if i = carryBase + 4 * (k + 1) then xb && yb else e8 i := fun i => by
      dsimp only [e9]
      rw [copyG_run e8 hz8 (by omega) (by omega) (by omega) (by omega) i]
      by_cases hi : i = carryBase + 4 * (k + 1)
      · subst hi
        have h1 : e8 (carryBase + 4 * (k + 1)) = false := by
          rw [he8, ite_eq_right (show carryBase + 4 * (k + 1) ≠ carryBase + 4 * k + 3 by omega),
              he7, ite_eq_right (show carryBase + 4 * (k + 1) ≠ carryBase + 4 * k + 2 by omega),
              he5, ite_eq_right (show carryBase + 4 * (k + 1) ≠ outBase + k by omega),
              he2, ite_eq_right (show carryBase + 4 * (k + 1) ≠ carryBase + 4 * k + 1 by omega)]
          exact hco_eq
        have h2 : e8 (carryBase + 4 * k + 3) = (xb && yb) := by rw [he8, ite_eq_left rfl]
        rw [ite_eq_left rfl, ite_eq_left rfl, h1, h2, Bool.false_xor]
      · rw [ite_eq_right hi, ite_eq_right hi]
    have hz9 : e9 0 = false := by rw [he9 0, ite_eq_right (by omega)]; exact hz8
    let e10 := runN W (andG (carryBase + 4 * k + 2) (carryBase + 4 * k) (carryBase + 4 * (k + 1))) e9
    have he10 : ∀ i, e10 i =
        if i = carryBase + 4 * (k + 1) then (xb && yb) ^^ ((xb ^^ yb) && cb) else e8 i := fun i => by
      dsimp only [e10]
      rw [andG_run e9 hz9 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) i]
      by_cases hi : i = carryBase + 4 * (k + 1)
      · subst hi
        have h1 : e9 (carryBase + 4 * (k + 1)) = (xb && yb) := by rw [he9, ite_eq_left rfl]
        have h2 : e9 (carryBase + 4 * k + 2) = (xb ^^ yb) := by
          rw [he9, ite_eq_right (show carryBase + 4 * k + 2 ≠ carryBase + 4 * (k + 1) by omega),
              he8, ite_eq_right (show carryBase + 4 * k + 2 ≠ carryBase + 4 * k + 3 by omega),
              he7, ite_eq_left rfl]
        have h3 : e9 (carryBase + 4 * k) = cb := by
          rw [he9, ite_eq_right (show carryBase + 4 * k ≠ carryBase + 4 * (k + 1) by omega),
              he8, ite_eq_right (show carryBase + 4 * k ≠ carryBase + 4 * k + 3 by omega),
              he7, ite_eq_right (show carryBase + 4 * k ≠ carryBase + 4 * k + 2 by omega),
              he5, ite_eq_right (show carryBase + 4 * k ≠ outBase + k by omega),
              he2, ite_eq_right (show carryBase + 4 * k ≠ carryBase + 4 * k + 1 by omega)]
        rw [ite_eq_left rfl, ite_eq_left rfl, h1, h2, h3]
      · rw [ite_eq_right hi, ite_eq_right hi, he9, ite_eq_right hi]
    -- Now verify `Inv (k + 1) e10`:
    have harith := fullAdder_arith xb yb cb
    have hX_split : X % 2 ^ (k + 1) = X % 2 ^ k + (if xb then 1 else 0) * 2 ^ k := by
      have h1 : X % 2 ^ (k + 1) = X % 2 ^ k + 2 ^ k * ((X / 2 ^ k) % 2) := by
        rw [Nat.pow_succ, Nat.mod_mul, Nat.mul_comm]
      have h2 : (X / 2 ^ k) % 2 = if xb then 1 else 0 := by
        simp only [xb, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod]
        have hm : (X / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
        cases h : (X / 2 ^ k) % 2 with
        | zero => simp
        | succ r =>
          have hr : r = 0 := by omega
          subst hr; simp
      rw [h1, h2, Nat.mul_comm]
    have hY_split : Y' % 2 ^ (k + 1) = Y' % 2 ^ k + (if yb then 1 else 0) * 2 ^ k := by
      have h1 : Y' % 2 ^ (k + 1) = Y' % 2 ^ k + 2 ^ k * ((Y' / 2 ^ k) % 2) := by
        rw [Nat.pow_succ, Nat.mod_mul, Nat.mul_comm]
      have h2 : (Y' / 2 ^ k) % 2 = if yb then 1 else 0 := by
        have htb := hY'_bit k hk
        simp only [yb, ← htb, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod]
        have hm : (Y' / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
        cases h : (Y' / 2 ^ k) % 2 with
        | zero => simp
        | succ r =>
          have hr : r = 0 := by omega
          subst hr; simp
      rw [h1, h2, Nat.mul_comm]
    have hlo_lt : (X % 2 ^ k) + (Y' % 2 ^ k) + cin0 < 2 * 2 ^ k := by
      have h1 := Nat.mod_lt X (Nat.pos_of_ne_zero (Nat.ne_of_gt (Nat.one_le_pow k 2 (by decide))))
      have h2 := Nat.mod_lt Y' (Nat.pos_of_ne_zero (Nat.ne_of_gt (Nat.one_le_pow k 2 (by decide))))
      have h3 : cin0 ≤ 1 := by cases sub <;> simp [cin0]
      omega
    have hcarry_val : (X % 2 ^ k + Y' % 2 ^ k + cin0) / 2 ^ k = if cb then 1 else 0 := by
      have hpos : 0 < 2 ^ k := Nat.pos_of_ne_zero (Nat.ne_of_gt (Nat.one_le_pow k 2 (by decide)))
      simp only [cb, hcin]
      by_cases hge : 2 ^ k ≤ X % 2 ^ k + Y' % 2 ^ k + cin0
      · simp only [hge, decide_true, ↓reduceIte]
        have h1 : 1 ≤ (X % 2 ^ k + Y' % 2 ^ k + cin0) / 2 ^ k := (Nat.le_div_iff_mul_le hpos).mpr (by omega)
        have h2 : (X % 2 ^ k + Y' % 2 ^ k + cin0) / 2 ^ k < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)
        omega
      · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact Nat.div_eq_of_lt (by omega)
    have hdiv_mod : X % 2 ^ k + Y' % 2 ^ k + cin0 =
        (X % 2 ^ k + Y' % 2 ^ k + cin0) % 2 ^ k + (if cb then 1 else 0) * 2 ^ k := by
      have := Nat.div_add_mod (X % 2 ^ k + Y' % 2 ^ k + cin0) (2 ^ k)
      rw [hcarry_val, Nat.mul_comm] at this
      omega
    have hsum_k1 : X % 2 ^ (k + 1) + Y' % 2 ^ (k + 1) + cin0 =
        (X % 2 ^ k + Y' % 2 ^ k + cin0) % 2 ^ k +
        ((if xb ^^ yb ^^ cb then 1 else 0) + 2 * (if (xb && yb) ^^ ((xb ^^ yb) && cb) then 1 else 0)) * 2 ^ k := by
      rw [hX_split, hY_split]
      have hA : X % 2 ^ k + (if xb then 1 else 0) * 2 ^ k + (Y' % 2 ^ k + (if yb then 1 else 0) * 2 ^ k) + cin0 =
          (X % 2 ^ k + Y' % 2 ^ k + cin0) + ((if xb then 1 else 0) + (if yb then 1 else 0)) * 2 ^ k := by
        rw [Nat.add_mul]; omega
      have hB' : (if xb then 1 else 0) + (if yb then 1 else 0) + (if cb then 1 else 0) =
          (if xb ^^ yb ^^ cb then 1 else 0) + 2 * (if (xb && yb) ^^ ((xb ^^ yb) && cb) then 1 else 0) := harith.symm
      rw [← hB']
      simp only [Nat.add_mul]
      omega
    have hmod_rem : (X % 2 ^ k + Y' % 2 ^ k + cin0) % 2 ^ k < 2 ^ k :=
      Nat.mod_lt _ (Nat.pos_of_ne_zero (Nat.ne_of_gt (Nat.one_le_pow k 2 (by decide))))
    have hpow_k1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    show Inv (k + 1) e10
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [he10 0, ite_eq_right (by omega)]; exact hz8
    · intro i hno hnc
      rw [he10, ite_eq_right (by omega), he8, ite_eq_right (by omega), he7, ite_eq_right (by omega),
          he5, ite_eq_right (by omega), he2, ite_eq_right (by omega)]
      exact hframe i (by omega) (by omega)
    · intro j hj
      by_cases hjk : j < k
      · rw [he10, ite_eq_right (by omega), he8, ite_eq_right (by omega), he7, ite_eq_right (by omega),
            he5, ite_eq_right (by omega), he2, ite_eq_right (by omega), hout j hjk]
        rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, decide_eq_true hjk,
            decide_eq_true (by omega : j < k + 1)]
      · have hjEq : k = j := by omega
        subst hjEq
        rw [he10, ite_eq_right (by omega), he8, ite_eq_right (by omega), he7, ite_eq_right (by omega), he5, ite_eq_left rfl]
        have hmodEq : (X % 2 ^ B + Y' + cin0) % 2 ^ (k + 1) =
            (X % 2 ^ (k + 1) + Y' % 2 ^ (k + 1) + cin0) % 2 ^ (k + 1) := by
          have hdvd : 2 ^ (k + 1) ∣ 2 ^ B := Nat.pow_dvd_pow 2 (by omega)
          rw [Nat.add_mod, Nat.add_mod (X % 2 ^ B), Nat.mod_mod_of_dvd X hdvd, ← Nat.add_mod]
        rw [hmodEq, hsum_k1]
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod]
        have hpos : 0 < 2 ^ k := Nat.pos_of_ne_zero (Nat.ne_of_gt (Nat.one_le_pow k 2 (by decide)))
        let sB := xb ^^ yb ^^ cb
        let cB := (xb && yb) ^^ ((xb ^^ yb) && cb)
        let rem := (X % 2 ^ k + Y' % 2 ^ k + cin0) % 2 ^ k
        have hmod2 : (rem + ((if sB then 1 else 0) + 2 * (if cB then 1 else 0)) * 2 ^ k) % 2 ^ (k + 1) =
            rem + (if sB then 1 else 0) * 2 ^ k := by
          rw [hpow_k1]
          have h1 : rem + ((if sB then 1 else 0) + 2 * (if cB then 1 else 0)) * 2 ^ k =
              (rem + (if sB then 1 else 0) * 2 ^ k) + (2 * 2 ^ k) * (if cB then 1 else 0) := by
            rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (if cB then 1 else 0) (2 ^ k), ← Nat.mul_assoc, Nat.add_assoc]
          rw [h1, Nat.add_mul_mod_self_left]
          exact Nat.mod_eq_of_lt (by cases sB <;> simp <;> omega)
        rw [hmod2]
        have hdiv : (rem + (if sB then 1 else 0) * 2 ^ k) / 2 ^ k = if sB then 1 else 0 := by
          rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hmod_rem, Nat.zero_add]
        rw [hdiv]
        cases hsB : (xb ^^ yb ^^ cb) <;> simp [sB, hsB]
    · rw [he10, ite_eq_left rfl, hsum_k1, hpow_k1]
      let sB := xb ^^ yb ^^ cb
      let cB := (xb && yb) ^^ ((xb ^^ yb) && cb)
      let rem := (X % 2 ^ k + Y' % 2 ^ k + cin0) % 2 ^ k
      cases hcB : ((xb && yb) ^^ ((xb ^^ yb) && cb)) <;> cases hsB : (xb ^^ yb ^^ cb) <;>
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.one_mul,
          Nat.mul_zero, Nat.mul_one, Nat.add_zero, Nat.zero_add] <;>
        (first | exact (decide_eq_true (by omega)).symm | exact (decide_eq_false (by omega)).symm)
  have hloop := loop_inv (W := W)
    (fun j => fullAdderBitG sub (xBase + j) (yBase + j) (outBase + j)
      (carryBase + 4 * j) (carryBase + 4 * j + 1) (carryBase + 4 * j + 2)
      (carryBase + 4 * j + 3) (carryBase + 4 * (j + 1)))
    Inv B e0 hInv0 (fun k ek hk hik => hstep k hk ek hik)
  rcases hloop with ⟨_, hfr, hout, _⟩
  unfold addSubG
  rw [runN_append]
  exact ⟨hout, fun i hno hnc => hfr i hno hnc⟩

theorem addSubG_spec {W B : Nat} (sub : Bool) (xBase yBase outBase carryBase : Nat)
    (u v : Int) (e : Env)
    (hz : e 0 = false)
    (hxW : xBase + B ≤ W) (hyW : yBase + B ≤ W)
    (hoW : outBase + B ≤ W) (hcW : carryBase + 4 * B + 1 ≤ W)
    (h0o : 0 < outBase) (h0c : 0 < carryBase)
    (hxo : xBase + B ≤ outBase ∨ outBase + B ≤ xBase)
    (hyo : yBase + B ≤ outBase ∨ outBase + B ≤ yBase)
    (hxc : xBase + B ≤ carryBase ∨ carryBase + 4 * B + 1 ≤ xBase)
    (hyc : yBase + B ≤ carryBase ∨ carryBase + 4 * B + 1 ≤ yBase)
    (hoc : outBase + B ≤ carryBase ∨ carryBase + 4 * B + 1 ≤ outBase)
    (heX : ∀ j < B, e (xBase + j) = (toTC B u).testBit j)
    (heY : ∀ j < B, e (yBase + j) = (toTC B v).testBit j)
    (heO : ∀ j < B, e (outBase + j) = false)
    (heC : ∀ j < 4 * B + 1, e (carryBase + j) = false) :
    let e' := runN W (addSubG B sub xBase yBase outBase carryBase) e
    (∀ j < B, e' (outBase + j) = (toTC B (if sub then u - v else u + v)).testBit j) ∧
    (∀ i, ¬(outBase ≤ i ∧ i < outBase + B) → ¬(carryBase ≤ i ∧ i < carryBase + 4 * B + 1) → e' i = e i) := by
  have h := addSubG_spec_aux sub xBase yBase outBase carryBase (toTC B u) (toTC B v) e
    hz hxW hyW hoW hcW h0o h0c hxo hyo hxc hyc hoc heX heY heO heC
  have hu : toTC B u % 2 ^ B = toTC B u := Nat.mod_eq_of_lt (toTC_lt B u)
  have hv : toTC B v % 2 ^ B = toTC B v := Nat.mod_eq_of_lt (toTC_lt B v)
  refine ⟨fun j hj => ?_, h.2⟩
  have h1 := h.1 j hj
  rw [h1, hu, hv]
  cases sub
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, toTC_add]
  · simp only [↓reduceIte, toTC_sub]


theorem copyRegG_spec {W B src dst : Nat} (e : Env)
    (hz : e 0 = false) (hsW : src + B ≤ W) (hdW : dst + B ≤ W) (h0d : 0 < dst)
    (hdisj : src + B ≤ dst ∨ dst + B ≤ src)
    (hd0 : ∀ j < B, e (dst + j) = false) :
    let e' := runN W (copyRegG B src dst) e
    (∀ j < B, e' (dst + j) = e (src + j)) ∧
    (∀ i, ¬(dst ≤ i ∧ i < dst + B) → e' i = e i) := by
  let Inv (k : Nat) (ek : Env) : Prop :=
    ek 0 = false ∧
    (∀ j < k, ek (dst + j) = e (src + j)) ∧
    (∀ i, ¬(dst ≤ i ∧ i < dst + k) → ek i = e i)
  have h0 : Inv 0 e := ⟨hz, fun _ hj => by omega, fun _ _ => rfl⟩
  have hloop := loop_inv (W := W) (fun j => copyG (src + j) (dst + j)) Inv B e h0
    (fun k ek hk ⟨hzk, hdone, hfr⟩ => by
      refine ⟨?_, ?_, ?_⟩
      · rw [copyG_run ek hzk (by omega) (by omega) (by omega) (by omega) 0,
            ite_eq_right (by omega)]; exact hzk
      · intro j hj
        rw [copyG_run ek hzk (by omega) (by omega) (by omega) (by omega) (dst + j)]
        by_cases hjk : j = k
        · subst hjk
          rw [ite_eq_left rfl, hfr (dst + j) (by omega), hd0 j hk, Bool.false_xor,
              hfr (src + j) (by omega)]
        · rw [ite_eq_right (by omega)]; exact hdone j (by omega)
      · intro i hni
        rw [copyG_run ek hzk (by omega) (by omega) (by omega) (by omega) i,
            ite_eq_right (by omega)]
        exact hfr i (by omega))
  exact ⟨hloop.2.1, hloop.2.2⟩

theorem andRegG_spec {W B cond src dst : Nat} (e : Env)
    (hz : e 0 = false) (hcW : cond < W) (hsW : src + B ≤ W) (hdW : dst + B ≤ W) (h0d : 0 < dst)
    (hcd : cond < dst ∨ dst + B ≤ cond)
    (hsd : src + B ≤ dst ∨ dst + B ≤ src)
    (hd0 : ∀ j < B, e (dst + j) = false) :
    let e' := runN W (andRegG B cond src dst) e
    (∀ j < B, e' (dst + j) = (e cond && e (src + j))) ∧
    (∀ i, ¬(dst ≤ i ∧ i < dst + B) → e' i = e i) := by
  let Inv (k : Nat) (ek : Env) : Prop :=
    ek 0 = false ∧
    (∀ j < k, ek (dst + j) = (e cond && e (src + j))) ∧
    (∀ i, ¬(dst ≤ i ∧ i < dst + k) → ek i = e i)
  have h0 : Inv 0 e := ⟨hz, fun _ hj => by omega, fun _ _ => rfl⟩
  have hloop := loop_inv (W := W) (fun j => andG cond (src + j) (dst + j)) Inv B e h0
    (fun k ek hk ⟨hzk, hdone, hfr⟩ => by
      refine ⟨?_, ?_, ?_⟩
      · rw [andG_run ek hzk hcW (by omega) (by omega) (by omega) (by omega) (by omega) 0,
            ite_eq_right (by omega)]; exact hzk
      · intro j hj
        rw [andG_run ek hzk hcW (by omega) (by omega) (by omega) (by omega) (by omega) (dst + j)]
        by_cases hjk : j = k
        · subst hjk
          rw [ite_eq_left rfl, hfr (dst + j) (by omega), hd0 j hk, Bool.false_xor,
              hfr cond (by omega), hfr (src + j) (by omega)]
        · rw [ite_eq_right (by omega)]; exact hdone j (by omega)
      · intro i hni
        rw [andG_run ek hzk hcW (by omega) (by omega) (by omega) (by omega) (by omega) i,
            ite_eq_right (by omega)]
        exact hfr i (by omega))
  exact ⟨hloop.2.1, hloop.2.2⟩

/-! ## 2. Oblivious Bounded-Cutwidth Compiler `compileCutwidth` -/

section CutwidthLayout
variable {n : Nat} (c : QuantumCircuit n)

def Mcw : Nat := n + c.ancillas
def Lcw : Nat := c.gates.length
def Hcw : Nat := hCount c.gates
def Bcw : Nat := Hcw c + 4
def Ccw : Nat := 4 * Bcw c + 1
def Kcw : Nat := cutwidth c
def Dcw : Nat := 2 ^ Kcw c
def CELLScw : Nat := Dcw c * Dcw c
def TBYTEScw : Nat := CELLScw c * Bcw c
def ISCRcw : Nat := 2 * Kcw c + 2
def GSCRcw : Nat := 2 * Bcw c + 3 * Ccw c
def TSCRcw : Nat := (Dcw c + 1) * Bcw c + Dcw c * Ccw c
def STRIDEcw : Nat :=
  TBYTEScw c + TBYTEScw c + CELLScw c * ISCRcw c +
  TBYTEScw c + CELLScw c * GSCRcw c + CELLScw c * TSCRcw c

def tabBase (t : Nat) : Nat := 1 + t * STRIDEcw c
def introBase (t : Nat) : Nat := tabBase c t + TBYTEScw c
def introScr (t : Nat) : Nat := introBase c t + TBYTEScw c
def gateBase (t : Nat) : Nat := introScr c t + CELLScw c * ISCRcw c
def gateScr (t : Nat) : Nat := gateBase c t + TBYTEScw c
def traceScr (t : Nat) : Nat := gateScr c t + CELLScw c * GSCRcw c

def finalBase : Nat := tabBase c (Lcw c) + TBYTEScw c
def t2Base : Nat := finalBase c
def t2Carry : Nat := t2Base c + Bcw c
def t3Base : Nat := t2Carry c + Ccw c
def t3Carry : Nat := t3Base c + Bcw c
def thrBase : Nat := t3Carry c + Ccw c
def diffBase : Nat := thrBase c + Bcw c
def diffCarry : Nat := diffBase c + Bcw c
def OUTcw : Nat := diffCarry c + Ccw c
def Acw : Nat := OUTcw c + 1
def Wcw : Nat := n + Acw c

def cellOff (a b : Nat) : Nat := (a * Dcw c + b) * Bcw c

theorem tabBase_succ (t : Nat) :
    traceScr c t + CELLScw c * TSCRcw c = tabBase c (t + 1) := by
  unfold traceScr gateScr gateBase introScr introBase tabBase STRIDEcw
  rw [Nat.succ_mul]; omega

/-- Intro-stage gates for cell `(a, b)` at step `t`. -/
def introCellNG (t a b : Nat) : List NG :=
  let S := activeFrontier c t
  let W := workFrontier c t
  let cb := introScr c t + (a * Dcw c + b) * ISCRcw c
  let condLoop := (List.range W.length).flatMap fun j =>
    match W[j]? with
    | none => []
    | some w =>
      let cIn := cb + 2 * j
      let nx := cb + 2 * j + 1
      let cOut := cb + 2 * (j + 1)
      if w ∈ S then copyG cIn cOut
      else if w.val < c.ancillas then
        if !(a.testBit j) && !(b.testBit j) then copyG cIn cOut else []
      else
        if a.testBit j != b.testBit j then []
        else if a.testBit j then
          andG cIn (Acw c + (w.val - c.ancillas)) cOut
        else
          notG nx ++ copyG (Acw c + (w.val - c.ancillas)) nx ++ andG cIn nx cOut
  notG cb ++ condLoop ++
  andRegG (Bcw c) (cb + 2 * W.length)
    (tabBase c t + cellOff c (projBits S W a) (projBits S W b))
    (introBase c t + cellOff c a b)

/-- Intro-stage gates for step `t`. -/
def introStageNG (t : Nat) : List NG :=
  let dW := 2 ^ (workFrontier c t).length
  (List.range dW).flatMap fun a =>
    (List.range dW).flatMap fun b =>
      introCellNG c t a b

/-- Gate-stage gates for cell `(a, b)` at step `t`. -/
def gateCellNG (t a b : Nat) : List NG :=
  match c.gates[t]? with
  | none => []
  | some g =>
    let W := workFrontier c t
    let dst := gateBase c t + cellOff c a b
    match g with
    | .x tgt =>
      let it := idxOf W tgt
      copyRegG (Bcw c) (introBase c t + cellOff c (flipBit a it) (flipBit b it)) dst
    | .cnot ctrl tgt _ =>
      let ic := idxOf W ctrl
      let it := idxOf W tgt
      let fa := if a.testBit ic then flipBit a it else a
      let fb := if b.testBit ic then flipBit b it else b
      copyRegG (Bcw c) (introBase c t + cellOff c fa fb) dst
    | .toffoli c1 c2 tgt _ _ =>
      let ic1 := idxOf W c1
      let ic2 := idxOf W c2
      let it := idxOf W tgt
      let fa := if a.testBit ic1 && a.testBit ic2 then flipBit a it else a
      let fb := if b.testBit ic1 && b.testBit ic2 then flipBit b it else b
      copyRegG (Bcw c) (introBase c t + cellOff c fa fb) dst
    | .h tgt =>
      let it := idxOf W tgt
      let a0 := setBitVal a it false
      let a1 := setBitVal a it true
      let b0 := setBitVal b it false
      let b1 := setBitVal b it true
      let sa := a.testBit it
      let sb := b.testBit it
      let scr := gateScr c t + (a * Dcw c + b) * GSCRcw c
      let tmp1 := scr
      let c1 := tmp1 + Bcw c
      let tmp2 := c1 + Ccw c
      let c2 := tmp2 + Bcw c
      let c3 := c2 + Ccw c
      addSubG (Bcw c) sb (introBase c t + cellOff c a0 b0) (introBase c t + cellOff c a0 b1) tmp1 c1 ++
      addSubG (Bcw c) sa tmp1 (introBase c t + cellOff c a1 b0) tmp2 c2 ++
      addSubG (Bcw c) (sa != sb) tmp2 (introBase c t + cellOff c a1 b1) dst c3

/-- Gate-stage gates for step `t`. -/
def gateStageNG (t : Nat) : List NG :=
  let dW := 2 ^ (workFrontier c t).length
  (List.range dW).flatMap fun a =>
    (List.range dW).flatMap fun b =>
      gateCellNG c t a b

/-- Trace-stage gates for cell `(a', b')` at step `t`. -/
def traceCellNG (t a' b' : Nat) : List NG :=
  let W := workFrontier c t
  let S' := activeFrontier c (t + 1)
  let dW := 2 ^ W.length
  let scr := traceScr c t + (a' * Dcw c + b') * TSCRcw c
  let accBase (k : Nat) : Nat := scr + k * Bcw c
  let carBase (k : Nat) : Nat := scr + (Dcw c + 1) * Bcw c + k * Ccw c
  let loop := (List.range dW).flatMap fun a =>
    if projBits S' W a == a' then
      addSubG (Bcw c) false (accBase a) (gateBase c t + cellOff c a (replaceBits S' W a b'))
        (accBase (a + 1)) (carBase a)
    else
      copyRegG (Bcw c) (accBase a) (accBase (a + 1))
  loop ++ copyRegG (Bcw c) (accBase dW) (tabBase c (t + 1) + cellOff c a' b')

/-- Trace-stage gates for step `t`. -/
def traceStageNG (t : Nat) : List NG :=
  let dS' := 2 ^ (activeFrontier c (t + 1)).length
  (List.range dS').flatMap fun a' =>
    (List.range dS').flatMap fun b' =>
      traceCellNG c t a' b'

/-- Full contraction step `t`. -/
def stepNG (t : Nat) : List NG :=
  introStageNG c t ++ gateStageNG c t ++ traceStageNG c t

/-- Final acceptance-threshold readout stage. -/
def finalStageNG : List NG :=
  if gatesTouch c.output c.gates then
    let r := tabBase c (Lcw c) + cellOff c 1 1
    addSubG (Bcw c) false r r (t2Base c) (t2Carry c) ++
    addSubG (Bcw c) false (t2Base c) r (t3Base c) (t3Carry c) ++
    notG (thrBase c + (Hcw c + 1)) ++
    addSubG (Bcw c) true (t3Base c) (thrBase c) (diffBase c) (diffCarry c) ++
    notG (OUTcw c) ++
    copyG (diffBase c + (Bcw c - 1)) (OUTcw c)
  else if c.output.val < c.ancillas then
    []
  else
    copyG (Acw c + (c.output.val - c.ancillas)) (OUTcw c)

/-- Complete `NG` gate list for `compileCutwidth c`. -/
def compileCutwidthNG : List NG :=
  notG 1 ++ (List.range (Lcw c)).flatMap (stepNG c) ++ finalStageNG c

/-- Oblivious classical circuit simulating `c` via exact bounded-cutwidth contraction. -/
def compileCutwidth : ClassicalCircuit n where
  ancillas := Acw c
  gates := (compileCutwidthNG c).filterMap (NG.toCG (Wcw c))
  output := ⟨OUTcw c, by unfold Acw; omega⟩

end CutwidthLayout

/-! ### Exactness Proof: `compileCutwidth_correct` -/

private theorem cellIdx_lt {n : Nat} (c : QuantumCircuit n) {a b : Nat}
    (ha : a < Dcw c) (hb : b < Dcw c) :
    a * Dcw c + b < CELLScw c := by
  unfold CELLScw
  have h1 : (a + 1) * Dcw c ≤ Dcw c * Dcw c := Nat.mul_le_mul_right _ ha
  rw [Nat.succ_mul] at h1; omega

private theorem cellOff_lt_TBYTES {n : Nat} (c : QuantumCircuit n) {a b : Nat}
    (ha : a < Dcw c) (hb : b < Dcw c) :
    cellOff c a b + Bcw c ≤ TBYTEScw c := by
  unfold cellOff TBYTEScw CELLScw
  have h1 : a * Dcw c + b + 1 ≤ Dcw c * Dcw c := by
    have hle : (a + 1) * Dcw c ≤ Dcw c * Dcw c := Nat.mul_le_mul_right (Dcw c) ha
    rw [Nat.succ_mul] at hle
    omega
  calc (a * Dcw c + b) * Bcw c + Bcw c = (a * Dcw c + b + 1) * Bcw c := by rw [Nat.succ_mul]
    _ ≤ Dcw c * Dcw c * Bcw c := Nat.mul_le_mul_right (Bcw c) h1

private theorem idx_lt_CELLS {n : Nat} (c : QuantumCircuit n) {a b : Nat}
    (ha : a < Dcw c) (hb : b < Dcw c) :
    a * Dcw c + b < CELLScw c := by
  unfold CELLScw
  have hle : (a + 1) * Dcw c ≤ Dcw c * Dcw c := Nat.mul_le_mul_right (Dcw c) ha
  rw [Nat.succ_mul] at hle
  omega

private theorem cell_idx_inj {D a1 b1 a2 b2 : Nat} (hb1 : b1 < D) (hb2 : b2 < D)
    (heq : a1 * D + b1 = a2 * D + b2) : a1 = a2 ∧ b1 = b2 := by
  have ha : a1 = a2 := by
    by_cases h1 : a1 < a2
    · have := Nat.mul_le_mul_right D h1; rw [Nat.succ_mul] at this; omega
    · by_cases h2 : a2 < a1
      · have := Nat.mul_le_mul_right D h2; rw [Nat.succ_mul] at this; omega
      · omega
  subst ha
  exact ⟨rfl, by omega⟩

private theorem introCellNG_spec {n : Nat} (c : QuantumCircuit n) (x : Bits n) {t a b : Nat}
    (ht : t < Lcw c) (ha : a < 2 ^ (workFrontier c t).length) (hb : b < 2 ^ (workFrontier c t).length)
    (e : Env) (hz : e 0 = false)
    (hX : ∀ i (hi : i < n), e (Acw c + i) = x.get ⟨i, hi⟩)
    (hTab : ∀ a' b', a' < 2 ^ (activeFrontier c t).length → b' < 2 ^ (activeFrontier c t).length →
      ∀ k < Bcw c, e (tabBase c t + cellOff c a' b' + k) = (toTC (Bcw c) (dmRunAt c x t a' b')).testBit k)
    (hZeroOut : ∀ k < Bcw c, e (introBase c t + cellOff c a b + k) = false)
    (hZeroScr : ∀ k < ISCRcw c, e (introScr c t + (a * Dcw c + b) * ISCRcw c + k) = false) :
    let e' := runN (Wcw c) (introCellNG c t a b) e
    let cb := introScr c t + (a * Dcw c + b) * ISCRcw c
    let dst := introBase c t + cellOff c a b
    (∀ k < Bcw c, e' (dst + k) =
      (toTC (Bcw c) (dmIntro (x.padZeros c.ancillas) (activeFrontier c t) (workFrontier c t) (dmRunAt c x t) a b)).testBit k) ∧
    (∀ i, ¬(dst ≤ i ∧ i < dst + Bcw c) → ¬(cb ≤ i ∧ i < cb + ISCRcw c) → e' i = e i) := by
  have hWle : (workFrontier c t).length ≤ Kcw c := workFrontier_le_cutwidth c ht
  have hdW : 2 ^ (workFrontier c t).length ≤ Dcw c := Nat.pow_le_pow_right (by decide) hWle
  have haD : a < Dcw c := Nat.lt_of_lt_of_le ha hdW
  have hbD : b < Dcw c := Nat.lt_of_lt_of_le hb hdW
  have hcell : a * Dcw c + b < CELLScw c := idx_lt_CELLS c haD hbD
  have hdst_lt : introBase c t + cellOff c a b + Bcw c ≤ introScr c t := by
    unfold introScr; have := cellOff_lt_TBYTES c haD hbD; omega
  have hscr_lt : introScr c t + (a * Dcw c + b) * ISCRcw c + ISCRcw c ≤ gateBase c t := by
    unfold gateBase
    have h1 : (a * Dcw c + b + 1) * ISCRcw c ≤ CELLScw c * ISCRcw c := Nat.mul_le_mul_right _ hcell
    rw [Nat.succ_mul] at h1; omega
  have hgb_lt : gateBase c t ≤ Acw c := by
    have h1 : tabBase c (t + 1) ≤ tabBase c (Lcw c) := by
      unfold tabBase; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ ht) 1
    have h2 : gateBase c t ≤ tabBase c (t + 1) := by
      rw [← tabBase_succ c t]; unfold traceScr gateScr; omega
    unfold Acw OUTcw diffCarry diffBase thrBase t3Carry t3Base t2Carry t2Base finalBase; omega
  have hAcwW : Acw c + n = Wcw c := by unfold Wcw; omega
  let S := activeFrontier c t
  let W := workFrontier c t
  let cb := introScr c t + (a * Dcw c + b) * ISCRcw c
  let dst := introBase c t + cellOff c a b
  have hcb_pos : 0 < cb := by dsimp only [cb]; unfold introScr introBase tabBase; omega
  have hISCR_pos : 0 < ISCRcw c := by unfold ISCRcw; omega
  have hcb_lt : cb + ISCRcw c ≤ Acw c := by dsimp only [cb]; omega
  -- Step 1: `notG cb` sets `cb` to `true`
  let e0 := runN (Wcw c) (notG cb) e
  have he0 : ∀ i, e0 i = if i = cb then true else e i := fun i => by
    dsimp only [e0]
    rw [notG_run e hz (by omega) hcb_pos i]
    by_cases hi : i = cb
    · subst hi; rw [ite_eq_left rfl, ite_eq_left rfl]; simpa using hZeroScr 0 hISCR_pos
    · rw [ite_eq_right hi, ite_eq_right hi]
  -- Step 2: loop over `j < W.length` computing prefix of `introMatch`
  let prefM (k : Nat) : Bool :=
    (List.range k).all fun j =>
      match W[j]? with
      | none => true
      | some w => if w ∈ S then true else
          (a.testBit j == (x.padZeros c.ancillas).get w) &&
          (b.testBit j == (x.padZeros c.ancillas).get w)
  let Inv (k : Nat) (ek : Env) : Prop :=
    ek 0 = false ∧
    ek (cb + 2 * k) = prefM k ∧
    (∀ i, ¬(cb ≤ i ∧ i < cb + 2 * k + 1) → ek i = e i)
  have hInv0 : Inv 0 e0 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [he0 0, ite_eq_right (by omega)]; exact hz
    · rw [he0 (cb + 2 * 0), ite_eq_left (by omega)]; rfl
    · intro i hni; rw [he0 i, ite_eq_right (by omega)]
  let body (j : Nat) : List NG :=
    match W[j]? with
    | none => []
    | some w =>
      let cIn := cb + 2 * j
      let nx := cb + 2 * j + 1
      let cOut := cb + 2 * (j + 1)
      if w ∈ S then copyG cIn cOut
      else if w.val < c.ancillas then
        if !(a.testBit j) && !(b.testBit j) then copyG cIn cOut else []
      else
        if a.testBit j != b.testBit j then []
        else if a.testBit j then
          andG cIn (Acw c + (w.val - c.ancillas)) cOut
        else
          notG nx ++ copyG (Acw c + (w.val - c.ancillas)) nx ++ andG cIn nx cOut
  have hloop := loop_inv (W := Wcw c) body Inv W.length e0 hInv0 (fun j ej hj ⟨hzj, hcj, hfrj⟩ => by
    have hjK : 2 * (j + 1) < ISCRcw c := by unfold ISCRcw; dsimp only [W] at hj; omega
    have hpref_succ : prefM (j + 1) =
        (prefM j && (if W[j] ∈ S then true else
          (a.testBit j == (x.padZeros c.ancillas).get W[j]) &&
          (b.testBit j == (x.padZeros c.ancillas).get W[j]))) := by
      simp only [prefM, List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
        List.getElem?_eq_getElem hj]
    have hnx0 : ej (cb + 2 * j + 1) = false := by
      rw [hfrj _ (by omega)]
      have := hZeroScr (2 * j + 1) (by omega)
      dsimp only [cb]; rw [Nat.add_assoc]; exact this
    have hco0 : ej (cb + 2 * (j + 1)) = false := by
      rw [hfrj _ (by omega)]
      have := hZeroScr (2 * (j + 1)) (by omega)
      exact this
    simp only [body, List.getElem?_eq_getElem hj]
    let w := W[j]
    have hw_init : (x.padZeros c.ancillas).get w =
        if hw : w.val < c.ancillas then false else x.get ⟨w.val - c.ancillas, by have := w.isLt; omega⟩ :=
      Bits.get_padZeros x c.ancillas w.val w.isLt
    by_cases hwS : w ∈ S
    · rw [ite_eq_left hwS]
      refine ⟨?_, ?_, ?_⟩
      · rw [copyG_run ej hzj (by omega) (by omega) (by omega) (by omega) 0, ite_eq_right (by omega)]; exact hzj
      · rw [copyG_run ej hzj (by omega) (by omega) (by omega) (by omega) (cb + 2 * (j + 1)),
            ite_eq_left rfl, hco0, Bool.false_xor, hcj, hpref_succ]; simp [w, hwS]
      · intro i hni
        rw [copyG_run ej hzj (by omega) (by omega) (by omega) (by omega) i, ite_eq_right (by omega)]
        exact hfrj i (by omega)
    · rw [ite_eq_right hwS]
      by_cases hwa : w.val < c.ancillas
      · rw [ite_eq_left hwa]
        have hwi : (x.padZeros c.ancillas).get w = false := by rw [hw_init, dite_eq_left hwa]
        by_cases hab : (!(a.testBit j) && !(b.testBit j)) = true
        · simp only [hab, ↓reduceIte]
          refine ⟨?_, ?_, ?_⟩
          · rw [copyG_run ej hzj (by omega) (by omega) (by omega) (by omega) 0, ite_eq_right (by omega)]; exact hzj
          · rw [copyG_run ej hzj (by omega) (by omega) (by omega) (by omega) (cb + 2 * (j + 1)),
                ite_eq_left rfl, hco0, Bool.false_xor, hcj, hpref_succ]
            have ha0 : a.testBit j = false := by cases h : a.testBit j <;> simp_all
            have hb0 : b.testBit j = false := by cases h : b.testBit j <;> simp_all
            dsimp only [w] at hwS hwi
            simp [hwS, hwi, ha0, hb0]
          · intro i hni
            rw [copyG_run ej hzj (by omega) (by omega) (by omega) (by omega) i, ite_eq_right (by omega)]
            exact hfrj i (by omega)
        · have habf : (!(a.testBit j) && !(b.testBit j)) = false := by cases h : (!(a.testBit j) && !(b.testBit j)) <;> simp_all
          simp only [habf, Bool.false_eq_true, ↓reduceIte, runN_nil]
          refine ⟨hzj, ?_, fun i hni => hfrj i (by omega)⟩
          rw [hco0, hpref_succ]
          have hor : a.testBit j = true ∨ b.testBit j = true := by
            cases ha' : a.testBit j <;> cases hb' : b.testBit j <;> simp_all
          dsimp only [w] at hwS hwi
          rcases hor with h | h <;> simp [hwS, hwi, h]
      · rw [ite_eq_right hwa]
        have hwi : (x.padZeros c.ancillas).get w = x.get ⟨w.val - c.ancillas, by have := w.isLt; omega⟩ := by
          rw [hw_init, dite_eq_right hwa]
        have hxw_lt : w.val - c.ancillas < n := by have := w.isLt; omega
        have heX_w : ej (Acw c + (w.val - c.ancillas)) = (x.padZeros c.ancillas).get w := by
          rw [hfrj _ (by omega), hX _ hxw_lt, hwi]
        by_cases hne : (a.testBit j != b.testBit j) = true
        · simp only [hne, ↓reduceIte, runN_nil]
          refine ⟨hzj, ?_, fun i hni => hfrj i (by omega)⟩
          rw [hco0, hpref_succ]
          dsimp only [w] at hwS ⊢
          cases ha' : a.testBit j <;> cases hb' : b.testBit j <;> cases (x.padZeros c.ancillas).get W[j] <;> simp_all
        · have hnef : (a.testBit j != b.testBit j) = false := by cases h : (a.testBit j != b.testBit j) <;> simp_all
          simp only [hnef, Bool.false_eq_true, ↓reduceIte]
          have heq_ab : a.testBit j = b.testBit j := by
            cases ha' : a.testBit j <;> cases hb' : b.testBit j <;> simp_all
          by_cases ha1 : a.testBit j = true
          · simp only [ha1, ↓reduceIte]
            have hb1 : b.testBit j = true := heq_ab.symm.trans ha1
            refine ⟨?_, ?_, ?_⟩
            · rw [andG_run ej hzj (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) 0,
                  ite_eq_right (by omega)]; exact hzj
            · rw [andG_run ej hzj (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (cb + 2 * (j + 1)),
                  ite_eq_left rfl, hco0, Bool.false_xor, hcj, heX_w, hpref_succ]
              dsimp only [w] at hwS
              cases (x.padZeros c.ancillas).get W[j] <;> simp [hwS, ha1, hb1]
            · intro i hni
              rw [andG_run ej hzj (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) i,
                  ite_eq_right (by omega)]
              exact hfrj i (by omega)
          · have ha0 : a.testBit j = false := by cases h : a.testBit j <;> simp_all
            have hb0 : b.testBit j = false := heq_ab.symm.trans ha0
            simp only [ha0, Bool.false_eq_true, ↓reduceIte, runN_append]
            let ej1 := runN (Wcw c) (notG (cb + 2 * j + 1)) ej
            have hej1 : ∀ i, ej1 i = if i = cb + 2 * j + 1 then true else ej i := fun i => by
              dsimp only [ej1]
              rw [notG_run ej hzj (by omega) (by omega) i]
              by_cases hi : i = cb + 2 * j + 1
              · subst hi; rw [ite_eq_left rfl, ite_eq_left rfl, hnx0]; rfl
              · rw [ite_eq_right hi, ite_eq_right hi]
            have hzj1 : ej1 0 = false := by rw [hej1 0, ite_eq_right (by omega)]; exact hzj
            let ej2 := runN (Wcw c) (copyG (Acw c + (w.val - c.ancillas)) (cb + 2 * j + 1)) ej1
            have hej2 : ∀ i, ej2 i = if i = cb + 2 * j + 1 then !((x.padZeros c.ancillas).get w) else ej i := fun i => by
              dsimp only [ej2]
              rw [copyG_run ej1 hzj1 (by omega) (by omega) (by omega) (by omega) i]
              by_cases hi : i = cb + 2 * j + 1
              · subst hi
                rw [ite_eq_left rfl, ite_eq_left rfl, hej1, ite_eq_left rfl,
                    hej1, ite_eq_right (by omega), heX_w, Bool.true_xor]
              · rw [ite_eq_right hi, ite_eq_right hi, hej1, ite_eq_right hi]
            have hzj2 : ej2 0 = false := by rw [hej2 0, ite_eq_right (by omega)]; exact hzj
            refine ⟨?_, ?_, ?_⟩
            · rw [andG_run ej2 hzj2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) 0,
                  ite_eq_right (by omega)]; exact hzj2
            · rw [andG_run ej2 hzj2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (cb + 2 * (j + 1)),
                  ite_eq_left rfl, hej2, ite_eq_right (by omega), hco0, Bool.false_xor,
                  hej2, ite_eq_right (by omega), hcj, hej2, ite_eq_left rfl, hpref_succ]
              dsimp only [w] at hwS
              cases (x.padZeros c.ancillas).get W[j] <;> simp [hwS, ha0, hb0]
            · intro i hni
              rw [andG_run ej2 hzj2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) i,
                  ite_eq_right (by omega), hej2, ite_eq_right (by omega)]
              exact hfrj i (by omega))
  -- Step 3: show `prefM W.length = introMatch (x.padZeros c.ancillas) S W a b`
  have hmatch_eq : prefM W.length = introMatch (x.padZeros c.ancillas) S W a b := by
    apply Bool.eq_iff_iff.mpr
    rw [introMatch_eq_true]
    simp only [prefM, List.all_eq_true, List.mem_range]
    constructor
    · intro hall j hj hnot
      have h1 := hall j hj
      rw [List.getElem?_eq_getElem hj] at h1; dsimp only at h1
      rw [ite_eq_right hnot, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h1
      exact h1
    · intro hall j hj
      rw [List.getElem?_eq_getElem hj]
      by_cases hmem : W[j] ∈ S
      · simp [hmem]
      · simp only [hmem, ↓reduceIte, Bool.and_eq_true, beq_iff_eq]
        exact hall j hj hmem
  -- Step 4: `andRegG` copies `tabBase[proj a, proj b]` gated by `cb + 2 * W.length` into `dst`
  let eL := runN (Wcw c) ((List.range W.length).flatMap body) e0
  have heL_z : eL 0 = false := hloop.1
  have heL_c : eL (cb + 2 * W.length) = introMatch (x.padZeros c.ancillas) S W a b :=
    hloop.2.1.trans hmatch_eq
  have heL_fr : ∀ i, ¬(cb ≤ i ∧ i < cb + ISCRcw c) → eL i = e i := fun i hni =>
    hloop.2.2 i (by unfold ISCRcw at hni; dsimp only [W]; omega)
  have hpa := projBits_lt S W a
  have hpb := projBits_lt S W b
  have hS_le : 2 ^ S.length ≤ Dcw c :=
    Nat.pow_le_pow_right (by decide) (activeFrontier_le_cutwidth c (Nat.le_of_lt ht))
  have hsrc_lt : tabBase c t + cellOff c (projBits S W a) (projBits S W b) + Bcw c ≤ introBase c t := by
    unfold introBase
    have := cellOff_lt_TBYTES c (Nat.lt_of_lt_of_le hpa hS_le) (Nat.lt_of_lt_of_le hpb hS_le)
    omega
  have h2W_lt : 2 * W.length < ISCRcw c := by unfold ISCRcw; dsimp only [W]; omega
  have hand := andRegG_spec (W := Wcw c) (B := Bcw c)
    (cond := cb + 2 * W.length)
    (src := tabBase c t + cellOff c (projBits S W a) (projBits S W b))
    (dst := dst) eL heL_z (by omega) (by omega) (by omega)
    (by dsimp only [dst]; unfold introBase tabBase; omega)
    (Or.inr (by omega)) (Or.inl (by omega))
    (fun k hk => by rw [heL_fr _ (by omega)]; exact hZeroOut k hk)
  unfold introCellNG
  simp only [runN_append]
  refine ⟨fun k hk => ?_, fun i hnd hnc => ?_⟩
  · have h1 := hand.1 k hk
    rw [heL_c, heL_fr _ (by omega), hTab _ _ hpa hpb k hk] at h1
    unfold dmIntro
    cases him : introMatch (x.padZeros c.ancillas) S W a b
    · rw [him, Bool.false_and] at h1
      simp only [Bool.false_eq_true, ↓reduceIte, toTC_zero, Nat.zero_testBit]
      exact h1
    · rw [him, Bool.true_and] at h1
      simp only [↓reduceIte]
      exact h1
  · rw [hand.2 i hnd, heL_fr i hnc]

private theorem introStageNG_spec {n : Nat} (c : QuantumCircuit n) (x : Bits n) {t : Nat}
    (ht : t < Lcw c) (e : Env) (hz : e 0 = false)
    (hX : ∀ i (hi : i < n), e (Acw c + i) = x.get ⟨i, hi⟩)
    (hTab : ∀ a' b', a' < 2 ^ (activeFrontier c t).length → b' < 2 ^ (activeFrontier c t).length →
      ∀ k < Bcw c, e (tabBase c t + cellOff c a' b' + k) = (toTC (Bcw c) (dmRunAt c x t a' b')).testBit k)
    (hZero : ∀ i, introBase c t ≤ i → i < gateBase c t → e i = false) :
    let e' := runN (Wcw c) (introStageNG c t) e
    (∀ a b, a < 2 ^ (workFrontier c t).length → b < 2 ^ (workFrontier c t).length →
      ∀ k < Bcw c, e' (introBase c t + cellOff c a b + k) =
        (toTC (Bcw c) (dmIntro (x.padZeros c.ancillas) (activeFrontier c t) (workFrontier c t) (dmRunAt c x t) a b)).testBit k) ∧
    (∀ i, ¬(introBase c t ≤ i ∧ i < gateBase c t) → e' i = e i) := by
  let dW := 2 ^ (workFrontier c t).length
  have hdW : dW ≤ Dcw c := Nat.pow_le_pow_right (by decide) (workFrontier_le_cutwidth c ht)
  let InvA (A : Nat) (eA : Env) : Prop :=
    eA 0 = false ∧
    (∀ a b, a < A → b < dW → ∀ k < Bcw c,
      eA (introBase c t + cellOff c a b + k) =
        (toTC (Bcw c) (dmIntro (x.padZeros c.ancillas) (activeFrontier c t) (workFrontier c t) (dmRunAt c x t) a b)).testBit k) ∧
    (∀ a b, A ≤ a → a < dW → b < dW → ∀ k < Bcw c, eA (introBase c t + cellOff c a b + k) = false) ∧
    (∀ a b, A ≤ a → a < dW → b < dW → ∀ k < ISCRcw c, eA (introScr c t + (a * Dcw c + b) * ISCRcw c + k) = false) ∧
    (∀ i, ¬(introBase c t ≤ i ∧ i < gateBase c t) → eA i = e i)
  have hInvA0 : InvA 0 e := by
    refine ⟨hz, fun _ _ h _ => by omega, ?_, ?_, fun _ _ => rfl⟩
    · intro a b _ ha hb k hk
      apply hZero _ (by omega)
      have := cellOff_lt_TBYTES c (Nat.lt_of_lt_of_le ha hdW) (Nat.lt_of_lt_of_le hb hdW)
      unfold gateBase introScr; omega
    · intro a b _ ha hb k hk
      apply hZero _ (by unfold introScr; omega)
      have h1 := idx_lt_CELLS c (Nat.lt_of_lt_of_le ha hdW) (Nat.lt_of_lt_of_le hb hdW)
      have h2 : (a * Dcw c + b + 1) * ISCRcw c ≤ CELLScw c * ISCRcw c := Nat.mul_le_mul_right _ h1
      rw [Nat.succ_mul] at h2
      unfold gateBase; omega
  have hA := loop_inv (W := Wcw c) (fun a => (List.range dW).flatMap fun b => introCellNG c t a b)
    InvA dW e hInvA0 (fun a eA ha ⟨hzA, hdoneA, hzoA, hzsA, hfrA⟩ => by
      let InvB (B' : Nat) (eB : Env) : Prop :=
        eB 0 = false ∧
        (∀ a0 b0, (a0 < a ∧ b0 < dW) ∨ (a0 = a ∧ b0 < B') → ∀ k < Bcw c,
          eB (introBase c t + cellOff c a0 b0 + k) =
            (toTC (Bcw c) (dmIntro (x.padZeros c.ancillas) (activeFrontier c t) (workFrontier c t) (dmRunAt c x t) a0 b0)).testBit k) ∧
        (∀ a0 b0, ((a0 = a ∧ B' ≤ b0) ∨ (a < a0)) → a0 < dW → b0 < dW →
          ∀ k < Bcw c, eB (introBase c t + cellOff c a0 b0 + k) = false) ∧
        (∀ a0 b0, ((a0 = a ∧ B' ≤ b0) ∨ (a < a0)) → a0 < dW → b0 < dW →
          ∀ k < ISCRcw c, eB (introScr c t + (a0 * Dcw c + b0) * ISCRcw c + k) = false) ∧
        (∀ i, ¬(introBase c t ≤ i ∧ i < gateBase c t) → eB i = e i)
      have hInvB0 : InvB 0 eA := ⟨hzA,
        fun a0 b0 h => by rcases h with ⟨h1, h2⟩ | ⟨_, h2⟩; exact hdoneA a0 b0 h1 h2; omega,
        fun a0 b0 h ha0 hb0 => hzoA a0 b0 (by rcases h with ⟨rfl, _⟩ | h1 <;> omega) ha0 hb0,
        fun a0 b0 h ha0 hb0 => hzsA a0 b0 (by rcases h with ⟨rfl, _⟩ | h1 <;> omega) ha0 hb0,
        hfrA⟩
      have hB := loop_inv (W := Wcw c) (fun b => introCellNG c t a b) InvB dW eA hInvB0
        (fun b eB hb ⟨hzB, hdoneB, hzoB, hzsB, hfrB⟩ => by
          have hTabB : ∀ a' b', a' < 2 ^ (activeFrontier c t).length → b' < 2 ^ (activeFrontier c t).length →
              ∀ k < Bcw c, eB (tabBase c t + cellOff c a' b' + k) = (toTC (Bcw c) (dmRunAt c x t a' b')).testBit k := by
            intro a' b' ha' hb' k hk
            have hS_le : 2 ^ (activeFrontier c t).length ≤ Dcw c :=
              Nat.pow_le_pow_right (by decide) (activeFrontier_le_cutwidth c (Nat.le_of_lt ht))
            have hlt := cellOff_lt_TBYTES c (Nat.lt_of_lt_of_le ha' hS_le) (Nat.lt_of_lt_of_le hb' hS_le)
            rw [hfrB _ (by unfold introBase; omega)]
            exact hTab a' b' ha' hb' k hk
          have hXB : ∀ i (hi : i < n), eB (Acw c + i) = x.get ⟨i, hi⟩ := by
            intro i hi
            have hgb_lt : gateBase c t ≤ Acw c := by
              have h1 : tabBase c (t + 1) ≤ tabBase c (Lcw c) := by
                unfold tabBase; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ ht) 1
              have h2 : gateBase c t ≤ tabBase c (t + 1) := by
                rw [← tabBase_succ c t]; unfold traceScr gateScr; omega
              unfold Acw OUTcw diffCarry diffBase thrBase t3Carry t3Base t2Carry t2Base finalBase; omega
            rw [hfrB _ (by omega)]; exact hX i hi
          have hsp := introCellNG_spec c x ht ha hb eB hzB hXB hTabB
            (hzoB a b (Or.inl ⟨rfl, Nat.le_refl _⟩) ha hb)
            (hzsB a b (Or.inl ⟨rfl, Nat.le_refl _⟩) ha hb)
          have hdisjCell : ∀ a0 b0, a0 < dW → b0 < dW → (a0 ≠ a ∨ b0 ≠ b) →
              (∀ k < Bcw c, ¬(introBase c t + cellOff c a b ≤ introBase c t + cellOff c a0 b0 + k ∧
                introBase c t + cellOff c a0 b0 + k < introBase c t + cellOff c a b + Bcw c)) ∧
              (∀ k < ISCRcw c, ¬(introScr c t + (a * Dcw c + b) * ISCRcw c ≤ introScr c t + (a0 * Dcw c + b0) * ISCRcw c + k ∧
                introScr c t + (a0 * Dcw c + b0) * ISCRcw c + k < introScr c t + (a * Dcw c + b) * ISCRcw c + ISCRcw c)) := by
            intro a0 b0 ha0 hb0 hne
            have hidx_ne : a0 * Dcw c + b0 ≠ a * Dcw c + b := fun heq => by
              have ⟨e1, e2⟩ := cell_idx_inj (Nat.lt_of_lt_of_le hb0 hdW) (Nat.lt_of_lt_of_le hb hdW) heq
              rcases hne with h1 | h2
              · exact h1 e1
              · exact h2 e2
            constructor
            · intro k hk
              unfold cellOff
              by_cases hlt : a0 * Dcw c + b0 < a * Dcw c + b
              · have : (a0 * Dcw c + b0 + 1) * Bcw c ≤ (a * Dcw c + b) * Bcw c := Nat.mul_le_mul_right _ hlt
                rw [Nat.succ_mul] at this; omega
              · have hgt : a * Dcw c + b < a0 * Dcw c + b0 := by omega
                have : (a * Dcw c + b + 1) * Bcw c ≤ (a0 * Dcw c + b0) * Bcw c := Nat.mul_le_mul_right _ hgt
                rw [Nat.succ_mul] at this; omega
            · intro k hk
              by_cases hlt : a0 * Dcw c + b0 < a * Dcw c + b
              · have : (a0 * Dcw c + b0 + 1) * ISCRcw c ≤ (a * Dcw c + b) * ISCRcw c := Nat.mul_le_mul_right _ hlt
                rw [Nat.succ_mul] at this; omega
              · have hgt : a * Dcw c + b < a0 * Dcw c + b0 := by omega
                have : (a * Dcw c + b + 1) * ISCRcw c ≤ (a0 * Dcw c + b0) * ISCRcw c := Nat.mul_le_mul_right _ hgt
                rw [Nat.succ_mul] at this; omega
          have hdst_lt : introBase c t + cellOff c a b + Bcw c ≤ introScr c t := by
            unfold introScr; have := cellOff_lt_TBYTES c (Nat.lt_of_lt_of_le ha hdW) (Nat.lt_of_lt_of_le hb hdW); omega
          have hscr_lt : introScr c t + (a * Dcw c + b) * ISCRcw c + ISCRcw c ≤ gateBase c t := by
            unfold gateBase
            have h1 := idx_lt_CELLS c (Nat.lt_of_lt_of_le ha hdW) (Nat.lt_of_lt_of_le hb hdW)
            have h2 : (a * Dcw c + b + 1) * ISCRcw c ≤ CELLScw c * ISCRcw c := Nat.mul_le_mul_right _ h1
            rw [Nat.succ_mul] at h2; omega
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · rw [hsp.2 0 (by unfold introBase tabBase; omega) (by unfold introScr introBase tabBase; omega)]; exact hzB
          · intro a0 b0 h0 k hk
            by_cases heq : a0 = a ∧ b0 = b
            · rcases heq with ⟨rfl, rfl⟩; exact hsp.1 k hk
            · have hne : a0 ≠ a ∨ b0 ≠ b := by
                by_cases h1 : a0 = a
                · exact Or.inr (fun h2 => heq ⟨h1, h2⟩)
                · exact Or.inl h1
              have ha0 : a0 < dW := by rcases h0 with ⟨h1, _⟩ | ⟨rfl, _⟩ <;> omega
              have hb0 : b0 < dW := by rcases h0 with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
              have hcell0 := cellOff_lt_TBYTES c (Nat.lt_of_lt_of_le ha0 hdW) (Nat.lt_of_lt_of_le hb0 hdW)
              rw [hsp.2 _ ((hdisjCell a0 b0 ha0 hb0 hne).1 k hk) (by unfold introScr; omega)]
              have h0' : (a0 < a ∧ b0 < dW) ∨ (a0 = a ∧ b0 < b) := by
                rcases h0 with ⟨h1, h2⟩ | ⟨rfl, h2⟩
                · exact Or.inl ⟨h1, h2⟩
                · exact Or.inr ⟨rfl, by omega⟩
              exact hdoneB a0 b0 h0' k hk
          · intro a0 b0 h0 ha0 hb0 k hk
            have hne : a0 ≠ a ∨ b0 ≠ b := by
              rcases h0 with ⟨rfl, h1⟩ | h1
              · exact Or.inr (by omega)
              · exact Or.inl (by omega)
            have hcell0 := cellOff_lt_TBYTES c (Nat.lt_of_lt_of_le ha0 hdW) (Nat.lt_of_lt_of_le hb0 hdW)
            rw [hsp.2 _ ((hdisjCell a0 b0 ha0 hb0 hne).1 k hk) (by unfold introScr; omega)]
            have h0' : (a0 = a ∧ b ≤ b0) ∨ a < a0 := by
              rcases h0 with ⟨rfl, h1⟩ | h1
              · exact Or.inl ⟨rfl, by omega⟩
              · exact Or.inr h1
            exact hzoB a0 b0 h0' ha0 hb0 k hk
          · intro a0 b0 h0 ha0 hb0 k hk
            have hne : a0 ≠ a ∨ b0 ≠ b := by
              rcases h0 with ⟨rfl, h1⟩ | h1
              · exact Or.inr (by omega)
              · exact Or.inl (by omega)
            rw [hsp.2 _ (by omega) ((hdisjCell a0 b0 ha0 hb0 hne).2 k hk)]
            have h0' : (a0 = a ∧ b ≤ b0) ∨ a < a0 := by
              rcases h0 with ⟨rfl, h1⟩ | h1
              · exact Or.inl ⟨rfl, by omega⟩
              · exact Or.inr h1
            exact hzsB a0 b0 h0' ha0 hb0 k hk
          · intro i hni
            rw [hsp.2 i (by omega) (by omega)]
            exact hfrB i hni)
      refine ⟨hB.1, fun a0 b0 ha0 hb0 => ?_, fun a0 b0 ha0 ha0' hb0 => ?_, fun a0 b0 ha0 ha0' hb0 => ?_, hB.2.2.2.2⟩
      · have h0' : (a0 < a ∧ b0 < dW) ∨ (a0 = a ∧ b0 < dW) := by
          by_cases hlt : a0 < a
          · exact Or.inl ⟨hlt, hb0⟩
          · exact Or.inr ⟨by omega, hb0⟩
        exact hB.2.1 a0 b0 h0'
      · exact hB.2.2.1 a0 b0 (Or.inr (by omega)) ha0' hb0
      · exact hB.2.2.2.1 a0 b0 (Or.inr (by omega)) ha0' hb0)
  exact ⟨hA.2.1, hA.2.2.2.2⟩


private theorem gateCellNG_spec {n : Nat} (c : QuantumCircuit n) (x : Bits n) {t a b : Nat}
    (ht : t < Lcw c) (ha : a < 2 ^ (workFrontier c t).length) (hb : b < 2 ^ (workFrontier c t).length)
    (e : Env) (hz : e 0 = false)
    (hIn : ∀ a0 b0, a0 < 2 ^ (workFrontier c t).length → b0 < 2 ^ (workFrontier c t).length →
      ∀ k < Bcw c, e (introBase c t + cellOff c a0 b0 + k) =
        (toTC (Bcw c) (dmIntro (x.padZeros c.ancillas) (activeFrontier c t) (workFrontier c t) (dmRunAt c x t) a0 b0)).testBit k)
    (hZeroOut : ∀ k < Bcw c, e (gateBase c t + cellOff c a b + k) = false)
    (hZeroScr : ∀ k < GSCRcw c, e (gateScr c t + (a * Dcw c + b) * GSCRcw c + k) = false) :
    let e' := runN (Wcw c) (gateCellNG c t a b) e
    let dst := gateBase c t + cellOff c a b
    let scr := gateScr c t + (a * Dcw c + b) * GSCRcw c
    (∀ k < Bcw c, e' (dst + k) =
      (toTC (Bcw c) (dmGate (workFrontier c t) c.gates[t]
        (dmIntro (x.padZeros c.ancillas) (activeFrontier c t) (workFrontier c t) (dmRunAt c x t)) a b)).testBit k) ∧
    (∀ i, ¬(dst ≤ i ∧ i < dst + Bcw c) → ¬(scr ≤ i ∧ i < scr + GSCRcw c) → e' i = e i) := by
  have hWle : (workFrontier c t).length ≤ Kcw c := workFrontier_le_cutwidth c ht
  have hdW : 2 ^ (workFrontier c t).length ≤ Dcw c := Nat.pow_le_pow_right (by decide) hWle
  have haD : a < Dcw c := Nat.lt_of_lt_of_le ha hdW
  have hbD : b < Dcw c := Nat.lt_of_lt_of_le hb hdW
  have hcell : a * Dcw c + b < CELLScw c := idx_lt_CELLS c haD hbD
  have hdst_lt : gateBase c t + cellOff c a b + Bcw c ≤ gateScr c t := by
    unfold gateScr; have := cellOff_lt_TBYTES c haD hbD; omega
  have hscr_lt : gateScr c t + (a * Dcw c + b) * GSCRcw c + GSCRcw c ≤ traceScr c t := by
    unfold traceScr
    have h1 : (a * Dcw c + b + 1) * GSCRcw c ≤ CELLScw c * GSCRcw c := Nat.mul_le_mul_right _ hcell
    rw [Nat.succ_mul] at h1; omega
  have hts_lt : traceScr c t ≤ Wcw c := by
    have h1 : tabBase c (t + 1) ≤ tabBase c (Lcw c) := by
      unfold tabBase; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ ht) 1
    have h2 : traceScr c t ≤ tabBase c (t + 1) := by rw [← tabBase_succ c t]; omega
    unfold Wcw Acw OUTcw diffCarry diffBase thrBase t3Carry t3Base t2Carry t2Base finalBase; omega
  have hIn_lt_gb : introBase c t + TBYTEScw c ≤ gateBase c t := by unfold gateBase introScr; omega
  have hdst_pos : 0 < gateBase c t + cellOff c a b := by unfold gateBase introScr introBase tabBase; omega
  have hscr_pos : 0 < gateScr c t + (a * Dcw c + b) * GSCRcw c := by unfold gateScr gateBase introScr introBase tabBase; omega
  let W := workFrontier c t
  let ρI := dmIntro (x.padZeros c.ancillas) (activeFrontier c t) W (dmRunAt c x t)
  unfold gateCellNG
  rw [List.getElem?_eq_getElem ht]
  dsimp only
  cases hg : c.gates[t] with
  | x tgt =>
    have htW : tgt ∈ W := gateTouches_mem_workFrontier c ht tgt (by rw [hg]; simp [CutwidthCore.gateTouches])
    have hit := idxOf_lt_length htW
    have hfa := flipBit_lt ha hit
    have hfb := flipBit_lt hb hit
    have hsrc_lt := cellOff_lt_TBYTES c (Nat.lt_of_lt_of_le hfa hdW) (Nat.lt_of_lt_of_le hfb hdW)
    have hcp := copyRegG_spec (W := Wcw c) (B := Bcw c)
      (src := introBase c t + cellOff c (flipBit a (idxOf W tgt)) (flipBit b (idxOf W tgt)))
      (dst := gateBase c t + cellOff c a b) e hz (by omega) (by omega) hdst_pos (Or.inl (by omega)) hZeroOut
    refine ⟨fun k hk => ?_, fun i hnd _ => hcp.2 i hnd⟩
    rw [hcp.1 k hk, hIn _ _ hfa hfb k hk]
    simp [dmGate, W]
  | cnot ctrl tgt hct =>
    have hcW : ctrl ∈ W := gateTouches_mem_workFrontier c ht ctrl (by rw [hg]; simp [CutwidthCore.gateTouches])
    have htW : tgt ∈ W := gateTouches_mem_workFrontier c ht tgt (by rw [hg]; simp [CutwidthCore.gateTouches])
    have hit := idxOf_lt_length htW
    let fa := if a.testBit (idxOf W ctrl) then flipBit a (idxOf W tgt) else a
    let fb := if b.testBit (idxOf W ctrl) then flipBit b (idxOf W tgt) else b
    have hfa : fa < 2 ^ W.length := by dsimp only [fa]; split; exact flipBit_lt ha hit; exact ha
    have hfb : fb < 2 ^ W.length := by dsimp only [fb]; split; exact flipBit_lt hb hit; exact hb
    have hsrc_lt := cellOff_lt_TBYTES c (Nat.lt_of_lt_of_le hfa hdW) (Nat.lt_of_lt_of_le hfb hdW)
    have hcp := copyRegG_spec (W := Wcw c) (B := Bcw c)
      (src := introBase c t + cellOff c fa fb) (dst := gateBase c t + cellOff c a b)
      e hz (by omega) (by omega) hdst_pos (Or.inl (by omega)) hZeroOut
    refine ⟨fun k hk => ?_, fun i hnd _ => hcp.2 i hnd⟩
    rw [hcp.1 k hk, hIn _ _ hfa hfb k hk]
    simp [dmGate, W, fa, fb]
  | toffoli c1 c2 tgt h1t h2t =>
    have htW : tgt ∈ W := gateTouches_mem_workFrontier c ht tgt (by rw [hg]; simp [CutwidthCore.gateTouches])
    have hit := idxOf_lt_length htW
    let fa := if a.testBit (idxOf W c1) && a.testBit (idxOf W c2) then flipBit a (idxOf W tgt) else a
    let fb := if b.testBit (idxOf W c1) && b.testBit (idxOf W c2) then flipBit b (idxOf W tgt) else b
    have hfa : fa < 2 ^ W.length := by dsimp only [fa]; split; exact flipBit_lt ha hit; exact ha
    have hfb : fb < 2 ^ W.length := by dsimp only [fb]; split; exact flipBit_lt hb hit; exact hb
    have hsrc_lt := cellOff_lt_TBYTES c (Nat.lt_of_lt_of_le hfa hdW) (Nat.lt_of_lt_of_le hfb hdW)
    have hcp := copyRegG_spec (W := Wcw c) (B := Bcw c)
      (src := introBase c t + cellOff c fa fb) (dst := gateBase c t + cellOff c a b)
      e hz (by omega) (by omega) hdst_pos (Or.inl (by omega)) hZeroOut
    refine ⟨fun k hk => ?_, fun i hnd _ => hcp.2 i hnd⟩
    rw [hcp.1 k hk, hIn _ _ hfa hfb k hk]
    simp [dmGate, W, fa, fb]
  | h tgt =>
    have htW : tgt ∈ W := gateTouches_mem_workFrontier c ht tgt (by rw [hg]; simp [CutwidthCore.gateTouches])
    have hit := idxOf_lt_length htW
    let a0 := setBitVal a (idxOf W tgt) false
    let a1 := setBitVal a (idxOf W tgt) true
    let b0 := setBitVal b (idxOf W tgt) false
    let b1 := setBitVal b (idxOf W tgt) true
    have ha0 := setBitVal_lt ha hit false
    have ha1 := setBitVal_lt ha hit true
    have hb0 := setBitVal_lt hb hit false
    have hb1 := setBitVal_lt hb hit true
    have h00 : cellOff c a0 b0 + Bcw c ≤ TBYTEScw c := cellOff_lt_TBYTES c (Nat.lt_of_lt_of_le ha0 hdW) (Nat.lt_of_lt_of_le hb0 hdW)
    have h01 : cellOff c a0 b1 + Bcw c ≤ TBYTEScw c := cellOff_lt_TBYTES c (Nat.lt_of_lt_of_le ha0 hdW) (Nat.lt_of_lt_of_le hb1 hdW)
    have h10 : cellOff c a1 b0 + Bcw c ≤ TBYTEScw c := cellOff_lt_TBYTES c (Nat.lt_of_lt_of_le ha1 hdW) (Nat.lt_of_lt_of_le hb0 hdW)
    have h11 : cellOff c a1 b1 + Bcw c ≤ TBYTEScw c := cellOff_lt_TBYTES c (Nat.lt_of_lt_of_le ha1 hdW) (Nat.lt_of_lt_of_le hb1 hdW)
    let sa := a.testBit (idxOf W tgt)
    let sb := b.testBit (idxOf W tgt)
    let scr := gateScr c t + (a * Dcw c + b) * GSCRcw c
    let tmp1 := scr
    let c1 := tmp1 + Bcw c
    let tmp2 := c1 + Ccw c
    let c2 := tmp2 + Bcw c
    let c3 := c2 + Ccw c
    have hGSCR : GSCRcw c = 2 * Bcw c + 3 * Ccw c := rfl
    have hCcw : Ccw c = 4 * Bcw c + 1 := rfl
    have htmp1 : tmp1 = scr := rfl
    have hc1 : c1 = tmp1 + Bcw c := rfl
    have htmp2 : tmp2 = c1 + Ccw c := rfl
    have hc2 : c2 = tmp2 + Bcw c := rfl
    have hc3 : c3 = c2 + Ccw c := rfl
    have hdst_le_scr : gateBase c t + cellOff c a b + Bcw c ≤ scr := by
      have : gateScr c t ≤ scr := Nat.le_add_right _ _
      omega
    have hscr_def : scr = gateScr c t + (a * Dcw c + b) * GSCRcw c := rfl
    have hscr_pos' : 0 < scr := hscr_pos
    have hscr_lt' : scr + GSCRcw c ≤ traceScr c t := hscr_lt
    simp only [runN_append]
    -- Step 1: tmp1 = ρI a0 b0 ±_sb ρI a0 b1
    have hsp1 := addSubG_spec (W := Wcw c) (B := Bcw c) sb
      (introBase c t + cellOff c a0 b0) (introBase c t + cellOff c a0 b1) tmp1 c1
      (ρI a0 b0) (ρI a0 b1) e hz
      (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
      (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega))
      (hIn a0 b0 ha0 hb0) (hIn a0 b1 ha0 hb1)
      (fun k hk => hZeroScr k (by omega))
      (fun k hk => by have := hZeroScr (Bcw c + k) (by omega); dsimp only [c1, tmp1, scr]; rw [Nat.add_assoc]; exact this)
    let e1 := runN (Wcw c) (addSubG (Bcw c) sb (introBase c t + cellOff c a0 b0) (introBase c t + cellOff c a0 b1) tmp1 c1) e
    have hz1 : e1 0 = false := by dsimp only [e1]; rw [hsp1.2 0 (by omega) (by omega)]; exact hz
    -- Step 2: tmp2 = tmp1 ±_sa ρI a1 b0
    have hsp2 := addSubG_spec (W := Wcw c) (B := Bcw c) sa
      tmp1 (introBase c t + cellOff c a1 b0) tmp2 c2
      (if sb then ρI a0 b0 - ρI a0 b1 else ρI a0 b0 + ρI a0 b1) (ρI a1 b0) e1 hz1
      (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
      (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega))
      hsp1.1
      (fun k hk => by dsimp only [e1]; rw [hsp1.2 _ (by omega) (by omega)]; exact hIn a1 b0 ha1 hb0 k hk)
      (fun k hk => by dsimp only [e1]; rw [hsp1.2 _ (by omega) (by omega)]; have heq : tmp2 + k = gateScr c t + (a * Dcw c + b) * GSCRcw c + (Bcw c + Ccw c + k) := (by omega); rw [heq]; exact hZeroScr (Bcw c + Ccw c + k) (by omega))
      (fun k hk => by dsimp only [e1]; rw [hsp1.2 _ (by omega) (by omega)]; have heq : c2 + k = gateScr c t + (a * Dcw c + b) * GSCRcw c + (Bcw c + Ccw c + Bcw c + k) := (by omega); rw [heq]; exact hZeroScr (Bcw c + Ccw c + Bcw c + k) (by omega))
    let e2 := runN (Wcw c) (addSubG (Bcw c) sa tmp1 (introBase c t + cellOff c a1 b0) tmp2 c2) e1
    have hz2 : e2 0 = false := by dsimp only [e2]; rw [hsp2.2 0 (by omega) (by omega)]; exact hz1
    -- Step 3: dst = tmp2 ±_(sa != sb) ρI a1 b1
    let v1 : Int := if sb then ρI a0 b0 - ρI a0 b1 else ρI a0 b0 + ρI a0 b1
    let v2 : Int := if sa then v1 - ρI a1 b0 else v1 + ρI a1 b0
    have hsp3 := addSubG_spec (W := Wcw c) (B := Bcw c) (sa != sb)
      tmp2 (introBase c t + cellOff c a1 b1) (gateBase c t + cellOff c a b) c3
      v2 (ρI a1 b1) e2 hz2
      (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
      (Or.inr (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega))
      hsp2.1
      (fun k hk => by dsimp only [e2]; rw [hsp2.2 _ (by omega) (by omega)]; dsimp only [e1]; rw [hsp1.2 _ (by omega) (by omega)]; exact hIn a1 b1 ha1 hb1 k hk)
      (fun k hk => by dsimp only [e2]; rw [hsp2.2 _ (by omega) (by omega)]; dsimp only [e1]; rw [hsp1.2 _ (by omega) (by omega)]; exact hZeroOut k hk)
      (fun k hk => by dsimp only [e2]; rw [hsp2.2 _ (by omega) (by omega)]; dsimp only [e1]; rw [hsp1.2 _ (by omega) (by omega)]; have heq : c3 + k = gateScr c t + (a * Dcw c + b) * GSCRcw c + (Bcw c + Ccw c + Bcw c + Ccw c + k) := (by omega); rw [heq]; exact hZeroScr (Bcw c + Ccw c + Bcw c + Ccw c + k) (by omega))
    refine ⟨fun k hk => ?_, fun i hnd hns => ?_⟩
    · rw [hsp3.1 k hk]
      congr 2
      dsimp only [dmGate, W, ρI, v2, v1, sa, sb, a0, a1, b0, b1]
      by_cases ha' : a.testBit (idxOf (workFrontier c t) tgt) = true <;>
      by_cases hb' : b.testBit (idxOf (workFrontier c t) tgt) = true <;>
        simp [ha', hb', Int.one_mul, Int.neg_mul, Int.mul_neg, Int.neg_neg] <;> omega
    · rw [hsp3.2 i hnd (by omega)]; dsimp only [e2]; rw [hsp2.2 i (by omega) (by omega)]; dsimp only [e1]; rw [hsp1.2 i (by omega) (by omega)]

private theorem gateStageNG_spec {n : Nat} (c : QuantumCircuit n) (x : Bits n)
    {t : Nat} (ht : t < Lcw c) (e : Env) (hz : e 0 = false)
    (hIn : ∀ a b, a < 2 ^ (workFrontier c t).length → b < 2 ^ (workFrontier c t).length →
      ∀ k < Bcw c, e (introBase c t + cellOff c a b + k) =
        (toTC (Bcw c) (dmIntro (x.padZeros c.ancillas) (activeFrontier c t) (workFrontier c t) (dmRunAt c x t) a b)).testBit k)
    (hZero : ∀ i, gateBase c t ≤ i → i < traceScr c t → e i = false) :
    (∀ a b, a < 2 ^ (workFrontier c t).length → b < 2 ^ (workFrontier c t).length →
      ∀ k < Bcw c, runN (Wcw c) (gateStageNG c t) e (gateBase c t + cellOff c a b + k) =
        (toTC (Bcw c) (dmGate (workFrontier c t) c.gates[t]
          (dmIntro (x.padZeros c.ancillas) (activeFrontier c t) (workFrontier c t) (dmRunAt c x t)) a b)).testBit k) ∧
    (∀ i, (i < gateBase c t ∨ traceScr c t ≤ i) → runN (Wcw c) (gateStageNG c t) e i = e i) := by
  unfold gateStageNG
  let dW := 2 ^ (workFrontier c t).length
  have hdW : dW ≤ Dcw c := Nat.pow_le_pow_right (by decide) (workFrontier_le_cutwidth c ht)
  have hInv : ∀ N ≤ dW,
      (∀ a b, a < N → b < dW → ∀ k < Bcw c,
        runN (Wcw c) ((List.range N).flatMap fun a => (List.range dW).flatMap fun b => gateCellNG c t a b) e (gateBase c t + cellOff c a b + k) =
          (toTC (Bcw c) (dmGate (workFrontier c t) c.gates[t]
            (dmIntro (x.padZeros c.ancillas) (activeFrontier c t) (workFrontier c t) (dmRunAt c x t)) a b)).testBit k) ∧
      (∀ a b, N ≤ a → a < dW → b < dW → ∀ k < Bcw c,
        runN (Wcw c) ((List.range N).flatMap fun a => (List.range dW).flatMap fun b => gateCellNG c t a b) e (gateBase c t + cellOff c a b + k) = false) ∧
      (∀ a b, N ≤ a → a < dW → b < dW → ∀ k < GSCRcw c,
        runN (Wcw c) ((List.range N).flatMap fun a => (List.range dW).flatMap fun b => gateCellNG c t a b) e (gateScr c t + (a * Dcw c + b) * GSCRcw c + k) = false) ∧
      (∀ i, (i < gateBase c t ∨ traceScr c t ≤ i) →
        runN (Wcw c) ((List.range N).flatMap fun a => (List.range dW).flatMap fun b => gateCellNG c t a b) e i = e i) := by
    intro N hN
    induction N with
    | zero =>
      refine ⟨fun a _ ha => by omega, fun a b _ ha hb k hk => ?_, fun a b _ ha hb k hk => ?_, fun _ _ => rfl⟩
      · have hco := cellOff_lt_TBYTES c (Nat.lt_of_lt_of_le ha hdW) (Nat.lt_of_lt_of_le hb hdW)
        exact hZero _ (by omega) (by unfold traceScr gateScr; omega)
      · have hcell := cellIdx_lt c (Nat.lt_of_lt_of_le ha hdW) (Nat.lt_of_lt_of_le hb hdW)
        have hgs : (a * Dcw c + b) * GSCRcw c + GSCRcw c ≤ CELLScw c * GSCRcw c := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hcell
        exact hZero _ (by unfold gateScr; omega) (by unfold traceScr; omega)
    | succ a ih =>
      obtain ⟨hDoneA, hRemOutA, hRemScrA, hFrA⟩ := ih (by omega)
      simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, runN_append]
      let eA := runN (Wcw c) ((List.range a).flatMap fun a0 => (List.range dW).flatMap fun b => gateCellNG c t a0 b) e
      have hInvB : ∀ M ≤ dW,
          (∀ a0 b, a0 < a → b < dW → ∀ k < Bcw c,
            runN (Wcw c) ((List.range M).flatMap fun b => gateCellNG c t a b) eA (gateBase c t + cellOff c a0 b + k) =
              (toTC (Bcw c) (dmGate (workFrontier c t) c.gates[t]
                (dmIntro (x.padZeros c.ancillas) (activeFrontier c t) (workFrontier c t) (dmRunAt c x t)) a0 b)).testBit k) ∧
          (∀ b, b < M → ∀ k < Bcw c,
            runN (Wcw c) ((List.range M).flatMap fun b => gateCellNG c t a b) eA (gateBase c t + cellOff c a b + k) =
              (toTC (Bcw c) (dmGate (workFrontier c t) c.gates[t]
                (dmIntro (x.padZeros c.ancillas) (activeFrontier c t) (workFrontier c t) (dmRunAt c x t)) a b)).testBit k) ∧
          (∀ a0 b, ((a0 = a ∧ M ≤ b) ∨ a + 1 ≤ a0) → a0 < dW → b < dW → ∀ k < Bcw c,
            runN (Wcw c) ((List.range M).flatMap fun b => gateCellNG c t a b) eA (gateBase c t + cellOff c a0 b + k) = false) ∧
          (∀ a0 b, ((a0 = a ∧ M ≤ b) ∨ a + 1 ≤ a0) → a0 < dW → b < dW → ∀ k < GSCRcw c,
            runN (Wcw c) ((List.range M).flatMap fun b => gateCellNG c t a b) eA (gateScr c t + (a0 * Dcw c + b) * GSCRcw c + k) = false) ∧
          (∀ i, (i < gateBase c t ∨ traceScr c t ≤ i) →
            runN (Wcw c) ((List.range M).flatMap fun b => gateCellNG c t a b) eA i = e i) := by
        intro M hM
        induction M with
        | zero =>
          refine ⟨hDoneA, fun _ hb => by omega,
            fun a0 b hcond ha0 hb k hk => hRemOutA a0 b (by rcases hcond with ⟨rfl, _⟩ | h; exact Nat.le_refl _; omega) ha0 hb k hk,
            fun a0 b hcond ha0 hb k hk => hRemScrA a0 b (by rcases hcond with ⟨rfl, _⟩ | h; exact Nat.le_refl _; omega) ha0 hb k hk,
            hFrA⟩
        | succ b ihB =>
          obtain ⟨hDA, hDB, hRO, hRS, hFrB⟩ := ihB (by omega)
          simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, runN_append]
          let eB := runN (Wcw c) ((List.range b).flatMap fun b0 => gateCellNG c t a b0) eA
          have hzB : eB 0 = false := by dsimp only [eB]; rw [hFrB 0 (Or.inl (by unfold gateBase introScr introBase tabBase; omega))]; exact hz
          have hInB : ∀ a0 b0, a0 < dW → b0 < dW → ∀ k < Bcw c,
              eB (introBase c t + cellOff c a0 b0 + k) =
                (toTC (Bcw c) (dmIntro (x.padZeros c.ancillas) (activeFrontier c t) (workFrontier c t) (dmRunAt c x t) a0 b0)).testBit k := fun a0 b0 ha0 hb0 k hk => by
            have hco := cellOff_lt_TBYTES c (Nat.lt_of_lt_of_le ha0 hdW) (Nat.lt_of_lt_of_le hb0 hdW)
            dsimp only [eB]; rw [hFrB _ (Or.inl (by unfold gateBase introScr; omega))]
            exact hIn a0 b0 ha0 hb0 k hk
          have hStep := gateCellNG_spec c x ht (show a < dW by omega) (show b < dW by omega) eB hzB hInB
            (hRO a b (Or.inl ⟨rfl, Nat.le_refl _⟩) (by omega) (by omega))
            (hRS a b (Or.inl ⟨rfl, Nat.le_refl _⟩) (by omega) (by omega))
          have hco_ab := cellOff_lt_TBYTES c (Nat.lt_of_lt_of_le (show a < dW by omega) hdW) (Nat.lt_of_lt_of_le (show b < dW by omega) hdW)
          have hcell_ab := cellIdx_lt c (Nat.lt_of_lt_of_le (show a < dW by omega) hdW) (Nat.lt_of_lt_of_le (show b < dW by omega) hdW)
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · intro a0 b0 ha0 hb0 k hk
            have hco0 := cellOff_lt_TBYTES c (Nat.lt_of_lt_of_le (by omega) hdW) (Nat.lt_of_lt_of_le hb0 hdW)
            have hlt : a0 * Dcw c + b0 < a * Dcw c + b := by
              have h1 : a0 * Dcw c + Dcw c ≤ a * Dcw c := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
              have : b0 < Dcw c := Nat.lt_of_lt_of_le hb0 hdW
              omega
            have hdisj : cellOff c a0 b0 + k < cellOff c a b := by
              unfold cellOff
              have : (a0 * Dcw c + b0 + 1) * Bcw c ≤ (a * Dcw c + b) * Bcw c := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.succ_mul] at this; omega
            rw [hStep.2 _ (by omega) (by unfold gateScr; omega)]
            exact hDA a0 b0 ha0 hb0 k hk
          · intro b0 hb0 k hk
            by_cases heq : b0 = b
            · subst heq; exact hStep.1 k hk
            · have hco0 := cellOff_lt_TBYTES c (Nat.lt_of_lt_of_le (show a < dW by omega) hdW) (Nat.lt_of_lt_of_le (show b0 < dW by omega) hdW)
              have hdisj : cellOff c a b0 + k < cellOff c a b := by
                unfold cellOff
                have : (a * Dcw c + b0 + 1) * Bcw c ≤ (a * Dcw c + b) * Bcw c := Nat.mul_le_mul_right _ (by omega)
                rw [Nat.succ_mul] at this; omega
              rw [hStep.2 _ (by omega) (by unfold gateScr; omega)]
              exact hDB b0 (by omega) k hk
          · intro a0 b0 hcond ha0 hb0 k hk
            have hco0 := cellOff_lt_TBYTES c (Nat.lt_of_lt_of_le ha0 hdW) (Nat.lt_of_lt_of_le hb0 hdW)
            have hgt : a * Dcw c + b < a0 * Dcw c + b0 := by
              rcases hcond with ⟨rfl, hle⟩ | hlt
              · omega
              · have h1 : a * Dcw c + Dcw c ≤ a0 * Dcw c := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hlt
                have : b < Dcw c := Nat.lt_of_lt_of_le (by omega) hdW
                omega
            have hdisj : cellOff c a b + Bcw c ≤ cellOff c a0 b0 := by
              unfold cellOff
              have : (a * Dcw c + b + 1) * Bcw c ≤ (a0 * Dcw c + b0) * Bcw c := Nat.mul_le_mul_right _ hgt
              rw [Nat.succ_mul] at this; omega
            rw [hStep.2 _ (by omega) (by unfold gateScr; omega)]
            exact hRO a0 b0 (by rcases hcond with ⟨rfl, hle⟩ | hlt; exact Or.inl ⟨rfl, by omega⟩; exact Or.inr hlt) ha0 hb0 k hk
          · intro a0 b0 hcond ha0 hb0 k hk
            have hgt : a * Dcw c + b < a0 * Dcw c + b0 := by
              rcases hcond with ⟨rfl, hle⟩ | hlt
              · omega
              · have h1 : a * Dcw c + Dcw c ≤ a0 * Dcw c := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hlt
                have : b < Dcw c := Nat.lt_of_lt_of_le (by omega) hdW
                omega
            have hdisj : (a * Dcw c + b) * GSCRcw c + GSCRcw c ≤ (a0 * Dcw c + b0) * GSCRcw c := by
              rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hgt
            rw [hStep.2 _ (by unfold gateScr; omega) (by omega)]
            exact hRS a0 b0 (by rcases hcond with ⟨rfl, hle⟩ | hlt; exact Or.inl ⟨rfl, by omega⟩; exact Or.inr hlt) ha0 hb0 k hk
          · intro i hi
            have hgs : (a * Dcw c + b) * GSCRcw c + GSCRcw c ≤ CELLScw c * GSCRcw c := by
              rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hcell_ab
            rw [hStep.2 i (by unfold traceScr gateScr at hi; omega) (by unfold traceScr at hi; unfold gateScr at hi ⊢; omega)]
            exact hFrB i hi
      obtain ⟨hDA, hDB, hRO, hRS, hFrB⟩ := hInvB dW (Nat.le_refl _)
      refine ⟨fun a0 b0 ha0 hb0 k hk => ?_,
        fun a0 b0 hle ha0 hb0 k hk => hRO a0 b0 (Or.inr hle) ha0 hb0 k hk,
        fun a0 b0 hle ha0 hb0 k hk => hRS a0 b0 (Or.inr hle) ha0 hb0 k hk, hFrB⟩
      by_cases heq : a0 = a
      · subst heq; exact hDB b0 hb0 k hk
      · exact hDA a0 b0 (by omega) hb0 k hk
  obtain ⟨hDone, _, _, hFr⟩ := hInv dW (Nat.le_refl _)
  exact ⟨hDone, hFr⟩

private theorem traceCellNG_spec {n : Nat} (c : QuantumCircuit n) (x : Bits n)
    {t a' b' : Nat} (ht : t < Lcw c)
    (ha' : a' < 2 ^ (activeFrontier c (t + 1)).length)
    (hb' : b' < 2 ^ (activeFrontier c (t + 1)).length)
    (e : Env) (hz : e 0 = false)
    (hIn : ∀ a b, a < 2 ^ (workFrontier c t).length → b < 2 ^ (workFrontier c t).length →
      ∀ k < Bcw c, e (gateBase c t + cellOff c a b + k) =
        (toTC (Bcw c) (dmGate (workFrontier c t) c.gates[t]
          (dmIntro (x.padZeros c.ancillas) (activeFrontier c t) (workFrontier c t) (dmRunAt c x t)) a b)).testBit k)
    (hZeroOut : ∀ k < Bcw c, e (tabBase c (t + 1) + cellOff c a' b' + k) = false)
    (hZeroScr : ∀ k < TSCRcw c, e (traceScr c t + (a' * Dcw c + b') * TSCRcw c + k) = false) :
    (∀ k < Bcw c, runN (Wcw c) (traceCellNG c t a' b') e (tabBase c (t + 1) + cellOff c a' b' + k) =
      (toTC (Bcw c) (dmRunAt c x (t + 1) a' b')).testBit k) ∧
    (∀ i, (i < tabBase c (t + 1) + cellOff c a' b' ∨ tabBase c (t + 1) + cellOff c a' b' + Bcw c ≤ i) →
      (i < traceScr c t + (a' * Dcw c + b') * TSCRcw c ∨ traceScr c t + (a' * Dcw c + b') * TSCRcw c + TSCRcw c ≤ i) →
      runN (Wcw c) (traceCellNG c t a' b') e i = e i) := by
  unfold traceCellNG
  let W := workFrontier c t
  let S' := activeFrontier c (t + 1)
  let dW := 2 ^ W.length
  let ρG : RedDM := dmGate W c.gates[t] (dmIntro (x.padZeros c.ancillas) (activeFrontier c t) W (dmRunAt c x t))
  let scr := traceScr c t + (a' * Dcw c + b') * TSCRcw c
  let accBase : Nat → Nat := fun k => scr + k * Bcw c
  let carBase : Nat → Nat := fun k => scr + (Dcw c + 1) * Bcw c + k * Ccw c
  have hWle : W.length ≤ Kcw c := workFrontier_le_cutwidth c ht
  have hdW : dW ≤ Dcw c := Nat.pow_le_pow_right (by decide) hWle
  have hS'le : S'.length ≤ Kcw c := activeFrontier_le_cutwidth c ht
  have hdS' : 2 ^ S'.length ≤ Dcw c := Nat.pow_le_pow_right (by decide) hS'le
  have ha'D : a' < Dcw c := Nat.lt_of_lt_of_le ha' hdS'
  have hb'D : b' < Dcw c := Nat.lt_of_lt_of_le hb' hdS'
  have hcell' : a' * Dcw c + b' < CELLScw c := cellIdx_lt c ha'D hb'D
  have hco' := cellOff_lt_TBYTES c ha'D hb'D
  have hscr_le_next : scr + TSCRcw c ≤ tabBase c (t + 1) := by
    have h1 : (a' * Dcw c + b') * TSCRcw c + TSCRcw c ≤ CELLScw c * TSCRcw c := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hcell'
    have h2 : traceScr c t + CELLScw c * TSCRcw c = tabBase c (t + 1) := by
      rw [tabBase_succ]
    dsimp only [scr]; omega
  have hgb_le_scr : gateBase c t + TBYTEScw c ≤ scr := by
    have : gateBase c t + TBYTEScw c ≤ traceScr c t := by unfold traceScr gateScr; omega
    have : traceScr c t ≤ scr := Nat.le_add_right _ _
    omega
  have hdst_lt : tabBase c (t + 1) + cellOff c a' b' + Bcw c ≤ Wcw c := by
    have h1 : tabBase c (t + 1) ≤ tabBase c (Lcw c) := by
      unfold tabBase; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ ht) 1
    unfold Wcw Acw OUTcw diffCarry diffBase thrBase t3Carry t3Base t2Carry t2Base finalBase; omega
  have hscr_pos : 0 < scr := by
    have : 0 < traceScr c t := by unfold traceScr gateScr gateBase introScr introBase tabBase; omega
    have : traceScr c t ≤ scr := Nat.le_add_right _ _
    omega
  have hdst_pos : 0 < tabBase c (t + 1) + cellOff c a' b' := by unfold tabBase; omega
  have hCcw_eq : Ccw c = 4 * Bcw c + 1 := rfl
  have hTSCR_eq : TSCRcw c = (Dcw c + 1) * Bcw c + Dcw c * Ccw c := rfl
  simp only [runN_append]
  let pref : Nat → Int := fun N =>
    (List.range N).foldl (fun acc a =>
      if projBits S' W a == a' then
        acc + ρG a (replaceBits S' W a b')
      else acc) 0
  have hInv : ∀ N ≤ dW,
      let eN := runN (Wcw c) ((List.range N).flatMap fun a =>
        if projBits S' W a == a' then
          addSubG (Bcw c) false (accBase a) (gateBase c t + cellOff c a (replaceBits S' W a b')) (accBase (a + 1)) (carBase a)
        else copyRegG (Bcw c) (accBase a) (accBase (a + 1))) e
      eN 0 = false ∧
      (∀ k < Bcw c, eN (accBase N + k) = (toTC (Bcw c) (pref N)).testBit k) ∧
      (∀ i, (i < accBase 0 ∨ accBase (N + 1) ≤ i) → (i < carBase 0 ∨ carBase N ≤ i) → eN i = e i) := by
    intro N hN
    induction N with
    | zero =>
      refine ⟨hz, fun k hk => ?_, fun _ _ _ => rfl⟩
      dsimp only [pref]
      rw [List.range_zero, List.foldl_nil, toTC_zero, Nat.zero_testBit]
      have : accBase 0 + k = traceScr c t + (a' * Dcw c + b') * TSCRcw c + k := by dsimp only [accBase, scr]; omega
      rw [this]
      exact hZeroScr k (by
        have h1 : Bcw c ≤ (Dcw c + 1) * Bcw c := by
          calc Bcw c = 1 * Bcw c := (Nat.one_mul _).symm
            _ ≤ (Dcw c + 1) * Bcw c := Nat.mul_le_mul_right _ (by omega)
        omega)
    | succ a ih =>
      obtain ⟨hza, hacc, hfra⟩ := ih (by omega)
      simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, runN_append]
      let ea := runN (Wcw c) ((List.range a).flatMap fun a0 =>
        if projBits S' W a0 == a' then
          addSubG (Bcw c) false (accBase a0) (gateBase c t + cellOff c a0 (replaceBits S' W a0 b')) (accBase (a0 + 1)) (carBase a0)
        else copyRegG (Bcw c) (accBase a0) (accBase (a0 + 1))) e
      have haD : a < Dcw c := Nat.lt_of_lt_of_le (by omega) hdW
      have hacc1_eq : accBase (a + 1) = accBase a + Bcw c := by dsimp only [accBase]; rw [Nat.succ_mul]; omega
      have hcar1_eq : carBase (a + 1) = carBase a + Ccw c := by dsimp only [carBase]; rw [Nat.succ_mul a (Ccw c)]; omega
      have hacc_ge : scr ≤ accBase a := Nat.le_add_right _ _
      have hacc_lt : accBase (a + 1) + Bcw c ≤ carBase 0 := by
        dsimp only [accBase, carBase]
        have : (a + 1 + 1) * Bcw c ≤ (Dcw c + 1) * Bcw c := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at this; omega
      have hcar_ge : carBase 0 ≤ carBase a := by dsimp only [carBase]; omega
      have hcar_lt : carBase a + Ccw c ≤ scr + TSCRcw c := by
        dsimp only [carBase]
        have : (a + 1) * Ccw c ≤ Dcw c * Ccw c := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at this; omega
      have hacc_zero : ∀ k < Bcw c, ea (accBase (a + 1) + k) = false := fun k hk => by
        dsimp only [ea]
        rw [hfra _ (Or.inr (Nat.le_add_right _ _)) (Or.inl (by omega))]
        have := hZeroScr ((a + 1) * Bcw c + k) (by
          have : (a + 1 + 1) * Bcw c ≤ (Dcw c + 1) * Bcw c := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.succ_mul] at this; omega)
        have heq : accBase (a + 1) + k = traceScr c t + (a' * Dcw c + b') * TSCRcw c + ((a + 1) * Bcw c + k) := by dsimp only [accBase, scr]; omega
        rw [heq]; exact this
      have hpref_succ : pref (a + 1) =
          if projBits S' W a == a' then pref a + ρG a (replaceBits S' W a b') else pref a := by
        dsimp only [pref]; rw [List.range_succ, List.foldl_append]; rfl
      by_cases hp : (projBits S' W a == a') = true
      · rw [ite_eq_left hp]
        let br := replaceBits S' W a b'
        have hbr : br < dW := replaceBits_lt (activeFrontier_succ_sub_workFrontier c ht) (show a < 2 ^ W.length by omega) b'
        have hbrD : br < Dcw c := Nat.lt_of_lt_of_le hbr hdW
        have hco_ab := cellOff_lt_TBYTES c haD hbrD
        have hcar_zero : ∀ k < Ccw c, ea (carBase a + k) = false := fun k hk => by
          dsimp only [ea]
          rw [hfra _ (Or.inr (by omega)) (Or.inr (Nat.le_add_right _ _))]
          have := hZeroScr ((Dcw c + 1) * Bcw c + a * Ccw c + k) (by
            have : (a + 1) * Ccw c ≤ Dcw c * Ccw c := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.succ_mul] at this; omega)
          have heq : carBase a + k = traceScr c t + (a' * Dcw c + b') * TSCRcw c + ((Dcw c + 1) * Bcw c + a * Ccw c + k) := by dsimp only [carBase, scr]; omega
          rw [heq]; exact this
        have hsp := addSubG_spec (W := Wcw c) (B := Bcw c) false
          (accBase a) (gateBase c t + cellOff c a br) (accBase (a + 1)) (carBase a)
          (pref a) (ρG a br) ea hza
          (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega)
          (Or.inl (by omega)) (Or.inl (by omega))
          (Or.inl (by omega)) (Or.inl (by omega))
          (Or.inl (by omega))
          hacc
          (fun k hk => by
            dsimp only [ea]
            rw [hfra _ (Or.inl (by dsimp only [accBase]; omega)) (Or.inl (by omega))]
            exact hIn a br (by dsimp only [dW, W] at *; omega) hbr k hk)
          hacc_zero hcar_zero
        have hacc0_eq : accBase 0 = scr := by dsimp only [accBase]; simp
        have hacc2_eq : accBase (a + 1 + 1) = accBase (a + 1) + Bcw c := by dsimp only [accBase]; rw [Nat.succ_mul]; omega
        simp only [Bool.false_eq_true, ↓reduceIte] at hsp
        refine ⟨?_, fun k hk => ?_, fun i hna hnc => ?_⟩
        · rw [hsp.2 0 (by omega) (by omega)]; exact hza
        · rw [hsp.1 k hk, hpref_succ, ite_eq_left hp]
        · rw [hsp.2 i (by omega) (by omega)]
          exact hfra i (by omega) (by omega)
      · rw [ite_eq_right hp]
        have hacc0_eq : accBase 0 = scr := by dsimp only [accBase]; simp
        have hacc2_eq : accBase (a + 1 + 1) = accBase (a + 1) + Bcw c := by dsimp only [accBase]; rw [Nat.succ_mul]; omega
        have hcp := copyRegG_spec (W := Wcw c) (B := Bcw c) (src := accBase a) (dst := accBase (a + 1)) ea hza
          (by omega) (by omega) (by omega) (Or.inl (by omega)) hacc_zero
        refine ⟨?_, fun k hk => ?_, fun i hna hnc => ?_⟩
        · rw [hcp.2 0 (by omega)]; exact hza
        · rw [hcp.1 k hk]; dsimp only [ea]; rw [hacc k hk, hpref_succ, ite_eq_right hp]
        · rw [hcp.2 i (by omega)]
          exact hfra i (by omega) (by omega)
  have hloop := hInv dW (Nat.le_refl _)
  let eL := runN (Wcw c) ((List.range dW).flatMap fun a =>
    if projBits S' W a == a' then
      addSubG (Bcw c) false (accBase a) (gateBase c t + cellOff c a (replaceBits S' W a b')) (accBase (a + 1)) (carBase a)
    else copyRegG (Bcw c) (accBase a) (accBase (a + 1))) e
  have haccL_lt : accBase dW + Bcw c ≤ scr + TSCRcw c := by
    dsimp only [accBase]
    have : (dW + 1) * Bcw c ≤ (Dcw c + 1) * Bcw c := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at this; omega
  have heL_fr : ∀ i, (i < scr ∨ scr + TSCRcw c ≤ i) → eL i = e i := fun i hi => by
    apply hloop.2.2 i
    · rcases hi with h1 | h2
      · exact Or.inl (by dsimp only [accBase]; omega)
      · exact Or.inr (by
          dsimp only [accBase]
          have : (dW + 1) * Bcw c ≤ (Dcw c + 1) * Bcw c := Nat.mul_le_mul_right _ (by omega)
          omega)
    · rcases hi with h1 | h2
      · exact Or.inl (by dsimp only [carBase]; omega)
      · exact Or.inr (by
          dsimp only [carBase]
          have : dW * Ccw c ≤ Dcw c * Ccw c := Nat.mul_le_mul_right _ hdW
          omega)
  have hscr_le_W : scr + TSCRcw c ≤ Wcw c := by
    have h1 : tabBase c (t + 1) ≤ tabBase c (Lcw c) := by unfold tabBase; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ ht) 1
    unfold Wcw Acw OUTcw diffCarry diffBase thrBase t3Carry t3Base t2Carry t2Base finalBase; omega
  have hcpOut := copyRegG_spec (W := Wcw c) (B := Bcw c) (src := accBase dW)
    (dst := tabBase c (t + 1) + cellOff c a' b') eL hloop.1 (by omega) hdst_lt hdst_pos (Or.inl (by omega))
    (fun k hk => by rw [heL_fr _ (Or.inr (by omega))]; exact hZeroOut k hk)
  refine ⟨fun k hk => ?_, fun i hnd hns => ?_⟩
  · rw [hcpOut.1 k hk]; dsimp only [eL]; rw [hloop.2.1 k hk]
    congr 2
    have hstep : dmRunAt c x (t + 1) a' b' = dmTrace W S' ρG a' b' := by
      have hget : c.gates[t]? = some c.gates[t] := List.getElem?_eq_getElem ht
      simp only [dmRunAt, dmStep, hget, W, S', ρG]
    rw [hstep]
    unfold dmTrace
    have hsum : ∀ (l : List Nat) (init : Int),
        l.foldl (fun acc a => if projBits S' W a == a' then acc + ρG a (replaceBits S' W a b') else acc) init =
        init + (l.map fun a => if projBits S' W a == a' then ρG a (replaceBits S' W a b') else 0).sum := by
      intro l
      induction l with
      | nil => intro init; simp
      | cons a rest ih =>
        intro init
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        rw [ih]
        cases projBits S' W a == a' <;> simp <;> omega
    simpa [pref] using hsum (List.range dW) 0
  · rw [hcpOut.2 i (by omega), heL_fr i hns]

private theorem traceStageNG_spec {n : Nat} (c : QuantumCircuit n) (x : Bits n)
    {t : Nat} (ht : t < Lcw c) (e : Env) (hz : e 0 = false)
    (hIn : ∀ a b, a < 2 ^ (workFrontier c t).length → b < 2 ^ (workFrontier c t).length →
      ∀ k < Bcw c, e (gateBase c t + cellOff c a b + k) =
        (toTC (Bcw c) (dmGate (workFrontier c t) c.gates[t]
          (dmIntro (x.padZeros c.ancillas) (activeFrontier c t) (workFrontier c t) (dmRunAt c x t)) a b)).testBit k)
    (hZero : ∀ i, traceScr c t ≤ i → i < tabBase c (t + 1) + TBYTEScw c → e i = false) :
    (∀ a' b', a' < 2 ^ (activeFrontier c (t + 1)).length → b' < 2 ^ (activeFrontier c (t + 1)).length →
      ∀ k < Bcw c, runN (Wcw c) (traceStageNG c t) e (tabBase c (t + 1) + cellOff c a' b' + k) =
        (toTC (Bcw c) (dmRunAt c x (t + 1) a' b')).testBit k) ∧
    (∀ i, (i < traceScr c t ∨ tabBase c (t + 1) + TBYTEScw c ≤ i) →
      runN (Wcw c) (traceStageNG c t) e i = e i) := by
  unfold traceStageNG
  let dS' := 2 ^ (activeFrontier c (t + 1)).length
  have hdS' : dS' ≤ Dcw c := Nat.pow_le_pow_right (by decide) (activeFrontier_le_cutwidth c ht)
  have hts_eq : traceScr c t + CELLScw c * TSCRcw c = tabBase c (t + 1) := by
    rw [tabBase_succ]
  have hInv : ∀ N ≤ dS',
      (∀ a' b', a' < N → b' < dS' → ∀ k < Bcw c,
        runN (Wcw c) ((List.range N).flatMap fun a' => (List.range dS').flatMap fun b' => traceCellNG c t a' b') e (tabBase c (t + 1) + cellOff c a' b' + k) =
          (toTC (Bcw c) (dmRunAt c x (t + 1) a' b')).testBit k) ∧
      (∀ a' b', N ≤ a' → a' < dS' → b' < dS' → ∀ k < Bcw c,
        runN (Wcw c) ((List.range N).flatMap fun a' => (List.range dS').flatMap fun b' => traceCellNG c t a' b') e (tabBase c (t + 1) + cellOff c a' b' + k) = false) ∧
      (∀ a' b', N ≤ a' → a' < dS' → b' < dS' → ∀ k < TSCRcw c,
        runN (Wcw c) ((List.range N).flatMap fun a' => (List.range dS').flatMap fun b' => traceCellNG c t a' b') e (traceScr c t + (a' * Dcw c + b') * TSCRcw c + k) = false) ∧
      (∀ i, (i < traceScr c t ∨ tabBase c (t + 1) + TBYTEScw c ≤ i) →
        runN (Wcw c) ((List.range N).flatMap fun a' => (List.range dS').flatMap fun b' => traceCellNG c t a' b') e i = e i) := by
    intro N hN
    induction N with
    | zero =>
      refine ⟨fun a' _ ha' => by omega, fun a' b' _ ha' hb' k hk => ?_, fun a' b' _ ha' hb' k hk => ?_, fun _ _ => rfl⟩
      · have hco := cellOff_lt_TBYTES c (Nat.lt_of_lt_of_le ha' hdS') (Nat.lt_of_lt_of_le hb' hdS')
        exact hZero _ (by omega) (by omega)
      · have hcell := cellIdx_lt c (Nat.lt_of_lt_of_le ha' hdS') (Nat.lt_of_lt_of_le hb' hdS')
        have hts : (a' * Dcw c + b') * TSCRcw c + TSCRcw c ≤ CELLScw c * TSCRcw c := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hcell
        exact hZero _ (by omega) (by omega)
    | succ a' ih =>
      obtain ⟨hDoneA, hRemOutA, hRemScrA, hFrA⟩ := ih (by omega)
      simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, runN_append]
      let eA := runN (Wcw c) ((List.range a').flatMap fun a0 => (List.range dS').flatMap fun b' => traceCellNG c t a0 b') e
      have hInvB : ∀ M ≤ dS',
          (∀ a0 b', a0 < a' → b' < dS' → ∀ k < Bcw c,
            runN (Wcw c) ((List.range M).flatMap fun b' => traceCellNG c t a' b') eA (tabBase c (t + 1) + cellOff c a0 b' + k) =
              (toTC (Bcw c) (dmRunAt c x (t + 1) a0 b')).testBit k) ∧
          (∀ b', b' < M → ∀ k < Bcw c,
            runN (Wcw c) ((List.range M).flatMap fun b' => traceCellNG c t a' b') eA (tabBase c (t + 1) + cellOff c a' b' + k) =
              (toTC (Bcw c) (dmRunAt c x (t + 1) a' b')).testBit k) ∧
          (∀ a0 b', ((a0 = a' ∧ M ≤ b') ∨ a' + 1 ≤ a0) → a0 < dS' → b' < dS' → ∀ k < Bcw c,
            runN (Wcw c) ((List.range M).flatMap fun b' => traceCellNG c t a' b') eA (tabBase c (t + 1) + cellOff c a0 b' + k) = false) ∧
          (∀ a0 b', ((a0 = a' ∧ M ≤ b') ∨ a' + 1 ≤ a0) → a0 < dS' → b' < dS' → ∀ k < TSCRcw c,
            runN (Wcw c) ((List.range M).flatMap fun b' => traceCellNG c t a' b') eA (traceScr c t + (a0 * Dcw c + b') * TSCRcw c + k) = false) ∧
          (∀ i, (i < traceScr c t ∨ tabBase c (t + 1) + TBYTEScw c ≤ i) →
            runN (Wcw c) ((List.range M).flatMap fun b' => traceCellNG c t a' b') eA i = e i) := by
        intro M hM
        induction M with
        | zero =>
          refine ⟨hDoneA, fun _ hb' => by omega,
            fun a0 b' hcond ha0 hb' k hk => hRemOutA a0 b' (by rcases hcond with ⟨rfl, _⟩ | h; exact Nat.le_refl _; omega) ha0 hb' k hk,
            fun a0 b' hcond ha0 hb' k hk => hRemScrA a0 b' (by rcases hcond with ⟨rfl, _⟩ | h; exact Nat.le_refl _; omega) ha0 hb' k hk,
            hFrA⟩
        | succ b' ihB =>
          obtain ⟨hDA, hDB, hRO, hRS, hFrB⟩ := ihB (by omega)
          simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, runN_append]
          let eB := runN (Wcw c) ((List.range b').flatMap fun b0 => traceCellNG c t a' b0) eA
          have hzB : eB 0 = false := by dsimp only [eB]; rw [hFrB 0 (Or.inl (by unfold traceScr gateScr gateBase introScr introBase tabBase; omega))]; exact hz
          have hInB : ∀ a b, a < 2 ^ (workFrontier c t).length → b < 2 ^ (workFrontier c t).length → ∀ k < Bcw c,
              eB (gateBase c t + cellOff c a b + k) =
                (toTC (Bcw c) (dmGate (workFrontier c t) c.gates[t]
                  (dmIntro (x.padZeros c.ancillas) (activeFrontier c t) (workFrontier c t) (dmRunAt c x t)) a b)).testBit k := fun a b ha hb k hk => by
            have hdW : 2 ^ (workFrontier c t).length ≤ Dcw c := Nat.pow_le_pow_right (by decide) (workFrontier_le_cutwidth c ht)
            have hco := cellOff_lt_TBYTES c (Nat.lt_of_lt_of_le ha hdW) (Nat.lt_of_lt_of_le hb hdW)
            dsimp only [eB]; rw [hFrB _ (Or.inl (by unfold traceScr gateScr; omega))]
            exact hIn a b ha hb k hk
          have hStep := traceCellNG_spec c x ht (show a' < dS' by omega) (show b' < dS' by omega) eB hzB hInB
            (hRO a' b' (Or.inl ⟨rfl, Nat.le_refl _⟩) (by omega) (by omega))
            (hRS a' b' (Or.inl ⟨rfl, Nat.le_refl _⟩) (by omega) (by omega))
          have hco_ab := cellOff_lt_TBYTES c (Nat.lt_of_lt_of_le (show a' < dS' by omega) hdS') (Nat.lt_of_lt_of_le (show b' < dS' by omega) hdS')
          have hcell_ab := cellIdx_lt c (Nat.lt_of_lt_of_le (show a' < dS' by omega) hdS') (Nat.lt_of_lt_of_le (show b' < dS' by omega) hdS')
          have hts_ab : (a' * Dcw c + b') * TSCRcw c + TSCRcw c ≤ CELLScw c * TSCRcw c := by
            rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hcell_ab
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · intro a0 b0 ha0 hb0 k hk
            have hlt : a0 * Dcw c + b0 < a' * Dcw c + b' := by
              have h1 : a0 * Dcw c + Dcw c ≤ a' * Dcw c := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
              have : b0 < Dcw c := Nat.lt_of_lt_of_le hb0 hdS'
              omega
            have hdisj : cellOff c a0 b0 + k < cellOff c a' b' := by
              unfold cellOff
              have : (a0 * Dcw c + b0 + 1) * Bcw c ≤ (a' * Dcw c + b') * Bcw c := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.succ_mul] at this; omega
            rw [hStep.2 _ (Or.inl (by omega)) (Or.inr (by omega))]
            exact hDA a0 b0 ha0 hb0 k hk
          · intro b0 hb0 k hk
            by_cases heq : b0 = b'
            · subst heq; exact hStep.1 k hk
            · have hdisj : cellOff c a' b0 + k < cellOff c a' b' := by
                unfold cellOff
                have : (a' * Dcw c + b0 + 1) * Bcw c ≤ (a' * Dcw c + b') * Bcw c := Nat.mul_le_mul_right _ (by omega)
                rw [Nat.succ_mul] at this; omega
              rw [hStep.2 _ (Or.inl (by omega)) (Or.inr (by omega))]
              exact hDB b0 (by omega) k hk
          · intro a0 b0 hcond ha0 hb0 k hk
            have hgt : a' * Dcw c + b' < a0 * Dcw c + b0 := by
              rcases hcond with ⟨rfl, hle⟩ | hlt
              · omega
              · have h1 : a' * Dcw c + Dcw c ≤ a0 * Dcw c := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hlt
                have : b' < Dcw c := Nat.lt_of_lt_of_le (by omega) hdS'
                omega
            have hdisj : cellOff c a' b' + Bcw c ≤ cellOff c a0 b0 := by
              unfold cellOff
              have : (a' * Dcw c + b' + 1) * Bcw c ≤ (a0 * Dcw c + b0) * Bcw c := Nat.mul_le_mul_right _ hgt
              rw [Nat.succ_mul] at this; omega
            rw [hStep.2 _ (Or.inr (by omega)) (Or.inr (by omega))]
            exact hRO a0 b0 (by rcases hcond with ⟨rfl, hle⟩ | hlt; exact Or.inl ⟨rfl, by omega⟩; exact Or.inr hlt) ha0 hb0 k hk
          · intro a0 b0 hcond ha0 hb0 k hk
            have hgt : a' * Dcw c + b' < a0 * Dcw c + b0 := by
              rcases hcond with ⟨rfl, hle⟩ | hlt
              · omega
              · have h1 : a' * Dcw c + Dcw c ≤ a0 * Dcw c := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hlt
                have : b' < Dcw c := Nat.lt_of_lt_of_le (by omega) hdS'
                omega
            have hdisj : (a' * Dcw c + b') * TSCRcw c + TSCRcw c ≤ (a0 * Dcw c + b0) * TSCRcw c := by
              rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hgt
            have hts0 : (a0 * Dcw c + b0) * TSCRcw c + k < CELLScw c * TSCRcw c := by
              have hc0 := cellIdx_lt c (Nat.lt_of_lt_of_le ha0 hdS') (Nat.lt_of_lt_of_le hb0 hdS')
              have : (a0 * Dcw c + b0 + 1) * TSCRcw c ≤ CELLScw c * TSCRcw c := Nat.mul_le_mul_right _ hc0
              rw [Nat.succ_mul] at this; omega
            rw [hStep.2 _ (Or.inl (by omega)) (Or.inr (by omega))]
            exact hRS a0 b0 (by rcases hcond with ⟨rfl, hle⟩ | hlt; exact Or.inl ⟨rfl, by omega⟩; exact Or.inr hlt) ha0 hb0 k hk
          · intro i hi
            rw [hStep.2 i (by rcases hi with h1 | h2; exact Or.inl (by omega); exact Or.inr (by omega))
                          (by rcases hi with h1 | h2; exact Or.inl (by omega); exact Or.inr (by omega))]
            exact hFrB i hi
      obtain ⟨hDA, hDB, hRO, hRS, hFrB⟩ := hInvB dS' (Nat.le_refl _)
      refine ⟨fun a0 b0 ha0 hb0 k hk => ?_,
        fun a0 b0 hle ha0 hb0 k hk => hRO a0 b0 (Or.inr hle) ha0 hb0 k hk,
        fun a0 b0 hle ha0 hb0 k hk => hRS a0 b0 (Or.inr hle) ha0 hb0 k hk, hFrB⟩
      by_cases heq : a0 = a'
      · subst heq; exact hDB b0 hb0 k hk
      · exact hDA a0 b0 (by omega) hb0 k hk
  obtain ⟨hDone, _, _, hFr⟩ := hInv dS' (Nat.le_refl _)
  exact ⟨hDone, hFr⟩

/-- Exact correctness of compileCutwidth: it agrees with cutwidthSimAccept c x on every input x. -/
theorem compileCutwidth_correct {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    evalClassical (compileCutwidth c) x = cutwidthSimAccept c x := by
  have hev : evalClassical (compileCutwidth c) x =
      runN (Wcw c) (compileCutwidthNG c) (envOf (x.padZeros (Acw c))) (OUTcw c) := by
    unfold evalClassical compileCutwidth
    have hbr := envOf_bridge (W := Wcw c) (compileCutwidthNG c) (x.padZeros (Acw c))
    have hout : OUTcw c < Wcw c := by unfold Wcw Acw; omega
    have h1 := congrFun hbr (OUTcw c)
    simp only [envOf, dite_eq_left hout] at h1
    exact h1
  rw [hev]
  unfold compileCutwidthNG
  simp only [runN_append]
  let eInit := envOf (x.padZeros (Acw c))
  have heInit_z : eInit 0 = false := by
    have h0 : 0 < Wcw c := by unfold Wcw Acw; omega
    have h0' : 0 < n + Acw c := h0
    have h : eInit 0 = (x.padZeros (Acw c)).get ⟨0, h0'⟩ := by
      dsimp only [eInit, envOf]; rw [dite_eq_left h0']
    rw [h, Bits.get_padZeros x (Acw c) 0 h0', dite_eq_left (show 0 < Acw c by unfold Acw; omega)]
  have heInit_zero : ∀ i, i < Acw c → eInit i = false := fun i hi => by
    have hlt : i < n + Acw c := by omega
    have h : eInit i = (x.padZeros (Acw c)).get ⟨i, hlt⟩ := by
      dsimp only [eInit, envOf]; rw [dite_eq_left hlt]
    rw [h, Bits.get_padZeros x (Acw c) i hlt, dite_eq_left hi]
  have heInit_X : ∀ i (hi : i < n), eInit (Acw c + i) = x.get ⟨i, hi⟩ := fun i hi => by
    have hlt : Acw c + i < n + Acw c := by omega
    have h : eInit (Acw c + i) = (x.padZeros (Acw c)).get ⟨Acw c + i, hlt⟩ := by
      dsimp only [eInit, envOf]; rw [dite_eq_left hlt]
    rw [h, Bits.get_padZeros x (Acw c) (Acw c + i) hlt, dite_eq_right (by omega)]
    congr 1; apply Fin.ext; simp
  let e0 := runN (Wcw c) (notG 1) eInit
  have he0_eq : ∀ i, e0 i = if i = 1 then true else eInit i := fun i => by
    dsimp only [e0]
    rw [notG_run eInit heInit_z (by unfold Wcw Acw OUTcw diffCarry diffBase thrBase t3Carry t3Base t2Carry t2Base finalBase tabBase; omega) (by decide) i]
    by_cases hi : i = 1
    · subst hi; rw [ite_eq_left rfl, ite_eq_left rfl, heInit_zero 1 (by unfold Acw OUTcw diffCarry diffBase thrBase t3Carry t3Base t2Carry t2Base finalBase tabBase; omega)]; rfl
    · rw [ite_eq_right hi, ite_eq_right hi]
  have hStepInv : ∀ t ≤ Lcw c,
      let et := runN (Wcw c) ((List.range t).flatMap fun s => stepNG c s) e0
      et 0 = false ∧
      (∀ i (hi : i < n), et (Acw c + i) = x.get ⟨i, hi⟩) ∧
      (∀ i, tabBase c t + TBYTEScw c ≤ i → i < Acw c → et i = false) ∧
      (∀ a b, a < 2 ^ (activeFrontier c t).length → b < 2 ^ (activeFrontier c t).length →
        ∀ k < Bcw c, et (tabBase c t + cellOff c a b + k) = (toTC (Bcw c) (dmRunAt c x t a b)).testBit k) := by
    intro t ht
    induction t with
    | zero =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [List.range_zero, List.flatMap_nil, runN_nil]
        rw [he0_eq 0, ite_eq_right (by decide)]; exact heInit_z
      · intro i hi
        simp only [List.range_zero, List.flatMap_nil, runN_nil]
        rw [he0_eq (Acw c + i), ite_eq_right (by unfold Acw OUTcw diffCarry diffBase thrBase t3Carry t3Base t2Carry t2Base finalBase tabBase; omega)]
        exact heInit_X i hi
      · intro i hlo hhi
        have h1 : 1 < tabBase c 0 + TBYTEScw c := by
          unfold tabBase TBYTEScw CELLScw Dcw Bcw
          have h1' : 1 ≤ 2 ^ Kcw c := Nat.one_le_pow _ 2 (by decide)
          have h2' : 1 ≤ 2 ^ Kcw c * 2 ^ Kcw c := Nat.mul_le_mul h1' h1'
          have h3' : 4 ≤ 2 ^ Kcw c * 2 ^ Kcw c * (Hcw c + 4) := by
            calc 4 = 1 * 4 := by decide
              _ ≤ 2 ^ Kcw c * 2 ^ Kcw c * (Hcw c + 4) := Nat.mul_le_mul h2' (by omega)
          omega
        simp only [List.range_zero, List.flatMap_nil, runN_nil]
        rw [he0_eq i, ite_eq_right (by omega)]
        exact heInit_zero i hhi
      · intro a b ha hb k hk
        rw [activeFrontier_zero] at ha hb
        simp only [List.length_nil, Nat.pow_zero] at ha hb
        have ha0 : a = 0 := by omega
        have hb0 : b = 0 := by omega
        subst ha0; subst hb0
        have hdm : dmRunAt c x 0 0 0 = 1 := by simp [dmRunAt, dmInit]
        rw [hdm, toTC_one (by unfold Bcw; omega)]
        simp only [List.range_zero, List.flatMap_nil, runN_nil]
        have hco0 : tabBase c 0 + cellOff c 0 0 = 1 := by unfold tabBase cellOff; simp
        rw [hco0, he0_eq (1 + k)]
        cases k with
        | zero => simp
        | succ k' =>
          rw [ite_eq_right (by omega)]
          have hlt : 1 + (k' + 1) < Acw c := by
            have h1 : Bcw c ≤ TBYTEScw c := by
              unfold TBYTEScw CELLScw Dcw
              have h1' : 1 ≤ 2 ^ Kcw c := Nat.one_le_pow _ 2 (by decide)
              have h2' : 1 ≤ 2 ^ Kcw c * 2 ^ Kcw c := Nat.mul_le_mul h1' h1'
              calc Bcw c = 1 * Bcw c := (Nat.one_mul _).symm
                _ ≤ 2 ^ Kcw c * 2 ^ Kcw c * Bcw c := Nat.mul_le_mul_right _ h2'
            have h2 : tabBase c 0 ≤ tabBase c (Lcw c) := by unfold tabBase; omega
            unfold Acw OUTcw diffCarry diffBase thrBase t3Carry t3Base t2Carry t2Base finalBase; omega
          rw [heInit_zero _ hlt]
          have h0 : 1 >>> (k' + 1) = 0 := by
            rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))
          simp [Nat.testBit, h0]
    | succ t ih =>
      obtain ⟨hzt, hXt, hzerot, hTabt⟩ := ih (by omega)
      simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, runN_append]
      let et := runN (Wcw c) ((List.range t).flatMap fun s => stepNG c s) e0
      unfold stepNG
      simp only [runN_append]
      have htab_le : tabBase c (t + 1) + TBYTEScw c ≤ Acw c := by
        have h1 : tabBase c (t + 1) ≤ tabBase c (Lcw c) := by
          unfold tabBase; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ ht) 1
        unfold Acw OUTcw diffCarry diffBase thrBase t3Carry t3Base t2Carry t2Base finalBase; omega
      have hgb_lt : gateBase c t ≤ tabBase c (t + 1) := by
        rw [← tabBase_succ]; unfold traceScr gateScr; omega
      have hts_lt : traceScr c t ≤ tabBase c (t + 1) := by
        rw [← tabBase_succ]; omega
      have hib_eq : introBase c t = tabBase c t + TBYTEScw c := rfl
      have hgb_ge : introBase c t ≤ gateBase c t := by unfold gateBase introScr; omega
      have hts_ge : gateBase c t ≤ traceScr c t := by unfold traceScr gateScr; omega
      have hI := introStageNG_spec c x ht et hzt hXt hTabt
        (fun i hlo hhi => hzerot i hlo (by omega))
      let eI := runN (Wcw c) (introStageNG c t) et
      have hzI : eI 0 = false := by dsimp only [eI]; rw [hI.2 0 (by unfold introBase tabBase; omega)]; exact hzt
      have hG := gateStageNG_spec c x ht eI hzI hI.1
        (fun i hlo hhi => by dsimp only [eI]; rw [hI.2 i (by omega)]; exact hzerot i (by omega) (by omega))
      let eG := runN (Wcw c) (gateStageNG c t) eI
      have hzG : eG 0 = false := by dsimp only [eG]; rw [hG.2 0 (Or.inl (by unfold gateBase introScr introBase tabBase; omega))]; exact hzI
      have hT := traceStageNG_spec c x ht eG hzG hG.1
        (fun i hlo hhi => by
          dsimp only [eG]; rw [hG.2 i (Or.inr (by omega))]
          dsimp only [eI]; rw [hI.2 i (by omega)]
          exact hzerot i (by omega) (by omega))
      refine ⟨?_, ?_, ?_, hT.1⟩
      · change runN (Wcw c) (traceStageNG c t) eG 0 = false
        rw [hT.2 0 (Or.inl (by unfold traceScr gateScr gateBase introScr introBase tabBase; omega))]; exact hzG
      · intro i hi
        change runN (Wcw c) (traceStageNG c t) eG (Acw c + i) = x.get ⟨i, hi⟩
        rw [hT.2 _ (Or.inr (by omega))]; dsimp only [eG]; rw [hG.2 _ (Or.inr (by omega))]; dsimp only [eI]; rw [hI.2 _ (by omega)]
        exact hXt i hi
      · intro i hlo hhi
        change runN (Wcw c) (traceStageNG c t) eG i = false
        rw [hT.2 i (Or.inr hlo)]; dsimp only [eG]; rw [hG.2 i (Or.inr (by omega))]; dsimp only [eI]; rw [hI.2 i (by omega)]
        exact hzerot i (by omega) hhi
  obtain ⟨hzL, hXL, hzeroL, hTabL⟩ := hStepInv (Lcw c) (Nat.le_refl _)
  let eL := runN (Wcw c) ((List.range (Lcw c)).flatMap fun t => stepNG c t) e0
  unfold finalStageNG cutwidthSimAccept cutwidthAcceptWeight
  by_cases hgt : gatesTouch c.output c.gates = true
  · rw [ite_eq_left hgt, ite_eq_left hgt]
    simp only [runN_append]
    have hSL : activeFrontier c (Lcw c) = [c.output] := activeFrontier_end_touched c hgt
    have h1lt : 1 < 2 ^ (activeFrontier c (Lcw c)).length := by rw [hSL]; simp
    have h1D : 1 < Dcw c := by
      have : 2 ^ (activeFrontier c (Lcw c)).length ≤ Dcw c := by
        unfold Dcw Kcw
        have hlen : (activeFrontier c (Lcw c)).length = 1 := by rw [hSL]; rfl
        have hge : 1 ≤ cutwidth c := by
          have hposG : 0 < c.gates.length := by
            cases hgs : c.gates with
            | nil => rw [hgs] at hgt; simp [gatesTouch] at hgt
            | cons _ _ => simp
          have h1 := activeFrontier_le_cutwidth c (show c.gates.length - 1 < c.gates.length by omega)
          have hEq : (c.gates.length - 1).succ = c.gates.length := by omega
          rw [hEq] at h1; change (activeFrontier c (Lcw c)).length ≤ cutwidth c at h1; rw [hlen] at h1; exact h1
        rw [hlen]; exact Nat.pow_le_pow_right (by decide) hge
      omega
    have hco11 := cellOff_lt_TBYTES c h1D h1D
    have hCcw : Ccw c = 4 * Bcw c + 1 := rfl
    have hBcw_ge : 4 ≤ Bcw c := by unfold Bcw; omega
    have hfb_eq : finalBase c = tabBase c (Lcw c) + TBYTEScw c := rfl
    have ht2b : t2Base c = finalBase c := rfl
    have ht2c : t2Carry c = t2Base c + Bcw c := rfl
    have ht3b : t3Base c = t2Carry c + Ccw c := rfl
    have ht3c : t3Carry c = t3Base c + Bcw c := rfl
    have hthrb : thrBase c = t3Carry c + Ccw c := rfl
    have hdiffb : diffBase c = thrBase c + Bcw c := rfl
    have hdiffc : diffCarry c = diffBase c + Bcw c := rfl
    have houtcw : OUTcw c = diffCarry c + Ccw c := rfl
    have hAcw : Acw c = OUTcw c + 1 := rfl
    have hWcw : Wcw c = n + Acw c := rfl
    have hfb_pos : 0 < finalBase c := by unfold finalBase tabBase; omega
    have hAW_eq : dmRunAt c x (Lcw c) 1 1 = (acceptWeight (runQuantum c x) c.output : Int) := by
      have h := cutwidthAcceptWeight_eq c x
      unfold cutwidthAcceptWeight at h
      rw [ite_eq_left hgt] at h
      exact h
    let W_acc : Nat := acceptWeight (runQuantum c x) c.output
    have hW_le : W_acc ≤ 2 ^ Hcw c := by
      have h1 := dmRunAt_natAbs_le c x (Nat.le_refl c.gates.length) h1lt h1lt
      change (dmRunAt c x (Lcw c) 1 1).natAbs ≤ 2 ^ Hcw c at h1
      rw [hAW_eq] at h1
      simpa [W_acc] using h1
    have hsp1 := addSubG_spec (W := Wcw c) (B := Bcw c) false
      (tabBase c (Lcw c) + cellOff c 1 1) (tabBase c (Lcw c) + cellOff c 1 1)
      (t2Base c) (t2Carry c) (W_acc : Int) (W_acc : Int) eL hzL
      (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
      (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega))
      (fun k hk => by rw [← hAW_eq]; exact hTabL 1 1 h1lt h1lt k hk)
      (fun k hk => by rw [← hAW_eq]; exact hTabL 1 1 h1lt h1lt k hk)
      (fun k hk => hzeroL _ (by omega) (by omega))
      (fun k hk => hzeroL _ (by omega) (by omega))
    let e1 := runN (Wcw c) (addSubG (Bcw c) false (tabBase c (Lcw c) + cellOff c 1 1) (tabBase c (Lcw c) + cellOff c 1 1) (t2Base c) (t2Carry c)) eL
    have hz1 : e1 0 = false := by dsimp only [e1]; rw [hsp1.2 0 (by omega) (by omega)]; exact hzL
    have hsp2 := addSubG_spec (W := Wcw c) (B := Bcw c) false
      (t2Base c) (tabBase c (Lcw c) + cellOff c 1 1)
      (t3Base c) (t3Carry c) ((W_acc : Int) + (W_acc : Int)) (W_acc : Int) e1 hz1
      (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
      (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega))
      (by simpa using hsp1.1)
      (fun k hk => by dsimp only [e1]; rw [hsp1.2 _ (by omega) (by omega), ← hAW_eq]; exact hTabL 1 1 h1lt h1lt k hk)
      (fun k hk => by dsimp only [e1]; rw [hsp1.2 _ (by omega) (by omega)]; exact hzeroL _ (by omega) (by omega))
      (fun k hk => by dsimp only [e1]; rw [hsp1.2 _ (by omega) (by omega)]; exact hzeroL _ (by omega) (by omega))
    let e2 := runN (Wcw c) (addSubG (Bcw c) false (t2Base c) (tabBase c (Lcw c) + cellOff c 1 1) (t3Base c) (t3Carry c)) e1
    have hz2 : e2 0 = false := by dsimp only [e2]; rw [hsp2.2 0 (by omega) (by omega)]; exact hz1
    let e3 := runN (Wcw c) (notG (thrBase c + (Hcw c + 1))) e2
    have hH1_lt_B : Hcw c + 1 < Bcw c := by unfold Bcw; omega
    have he3_eq : ∀ i, e3 i = if i = thrBase c + (Hcw c + 1) then true else e2 i := fun i => by
      dsimp only [e3]
      rw [notG_run e2 hz2 (by omega) (by omega) i]
      by_cases hi : i = thrBase c + (Hcw c + 1)
      · subst hi
        have hz_thr : e2 (thrBase c + (Hcw c + 1)) = false := by
          dsimp only [e2]; rw [hsp2.2 _ (by omega) (by omega)]
          dsimp only [e1]; rw [hsp1.2 _ (by omega) (by omega)]
          exact hzeroL _ (by omega) (by omega)
        rw [ite_eq_left rfl, ite_eq_left rfl, hz_thr]; rfl
      · rw [ite_eq_right hi, ite_eq_right hi]
    have hz3 : e3 0 = false := by rw [he3_eq 0, ite_eq_right (by omega)]; exact hz2
    have he3_thr : ∀ k < Bcw c, e3 (thrBase c + k) = (toTC (Bcw c) ((2 * 2 ^ Hcw c : Nat) : Int)).testBit k := fun k hk => by
      rw [toTC_ofNat]
      have hpow_eq : 2 * 2 ^ Hcw c = 2 ^ (Hcw c + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      have hlt_B : 2 ^ (Hcw c + 1) < 2 ^ Bcw c := Nat.pow_lt_pow_right (by decide) hH1_lt_B
      rw [hpow_eq, Nat.mod_eq_of_lt hlt_B, he3_eq]
      have htb : (2 ^ (Hcw c + 1)).testBit k = decide (k = Hcw c + 1) := by
        have hsh : 2 ^ (Hcw c + 1) = 1 <<< (Hcw c + 1) := by rw [Nat.shiftLeft_eq, Nat.one_mul]
        rw [hsh, Nat.testBit_shiftLeft]
        by_cases heq : k = Hcw c + 1
        · subst heq; simp
        · by_cases hle : Hcw c + 1 ≤ k
          · cases hm : k - (Hcw c + 1) with
            | zero => omega
            | succ r =>
              have h0 : 1 >>> (r + 1) = 0 := by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))
              simp [heq, hle, Nat.testBit, h0]
          · simp [heq, hle]
      rw [htb]
      by_cases heq : k = Hcw c + 1
      · subst heq; rw [ite_eq_left rfl]; simp
      · rw [ite_eq_right (by omega)]
        dsimp only [e2]; rw [hsp2.2 _ (by omega) (by omega)]
        dsimp only [e1]; rw [hsp1.2 _ (by omega) (by omega)]
        dsimp only [eL]; rw [hzeroL _ (by omega) (by omega)]
        simp [heq]
    have hsp3 := addSubG_spec (W := Wcw c) (B := Bcw c) true
      (t3Base c) (thrBase c) (diffBase c) (diffCarry c)
      ((3 * W_acc : Nat) : Int) ((2 * 2 ^ Hcw c : Nat) : Int) e3 hz3
      (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
      (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega))
      (fun k hk => by
        rw [he3_eq, ite_eq_right (by omega)]
        have h1 := hsp2.1 k hk
        have h3eq : ((W_acc : Int) + (W_acc : Int) + (W_acc : Int)) = ((3 * W_acc : Nat) : Int) := by omega
        simpa [h3eq] using h1)
      he3_thr
      (fun k hk => by
        rw [he3_eq, ite_eq_right (by omega)]
        dsimp only [e2]; rw [hsp2.2 _ (by omega) (by omega)]
        dsimp only [e1]; rw [hsp1.2 _ (by omega) (by omega)]
        exact hzeroL _ (by omega) (by omega))
      (fun k hk => by
        rw [he3_eq, ite_eq_right (by omega)]
        dsimp only [e2]; rw [hsp2.2 _ (by omega) (by omega)]
        dsimp only [e1]; rw [hsp1.2 _ (by omega) (by omega)]
        exact hzeroL _ (by omega) (by omega))
    let e4 := runN (Wcw c) (addSubG (Bcw c) true (t3Base c) (thrBase c) (diffBase c) (diffCarry c)) e3
    have hz4 : e4 0 = false := by dsimp only [e4]; rw [hsp3.2 0 (by omega) (by omega)]; exact hz3
    have hout4 : e4 (OUTcw c) = false := by
      dsimp only [e4]; rw [hsp3.2 _ (by omega) (by omega), he3_eq, ite_eq_right (by omega)]
      dsimp only [e2]; rw [hsp2.2 _ (by omega) (by omega)]
      dsimp only [e1]; rw [hsp1.2 _ (by omega) (by omega)]
      exact hzeroL _ (by omega) (by omega)
    let e5 := runN (Wcw c) (notG (OUTcw c)) e4
    have he5 : ∀ i, e5 i = if i = OUTcw c then true else e4 i := fun i => by
      dsimp only [e5]
      rw [notG_run e4 hz4 (by omega) (by omega) i]
      by_cases hi : i = OUTcw c
      · subst hi; rw [ite_eq_left rfl, ite_eq_left rfl, hout4]; rfl
      · rw [ite_eq_right hi, ite_eq_right hi]
    have hz5 : e5 0 = false := by rw [he5 0, ite_eq_right (by omega)]; exact hz4
    rw [copyG_run e5 hz5 (by omega) (by omega) (by omega) (by omega) (OUTcw c)]
    rw [ite_eq_left rfl, he5 (OUTcw c), ite_eq_left rfl, he5 _, ite_eq_right (by omega), Bool.true_xor]
    have hsign := hsp3.1 (Bcw c - 1) (by omega)
    simp only [↓reduceIte] at hsign
    have hpow8 : 2 ^ (Bcw c - 1) = 8 * 2 ^ Hcw c := by
      have hB1 : Bcw c - 1 = Hcw c + 3 := by unfold Bcw; omega
      rw [hB1, Nat.pow_add, Nat.mul_comm]
    have hposH : 0 < 2 ^ Hcw c := Nat.pos_of_ne_zero (Nat.ne_of_gt (Nat.one_le_pow _ 2 (by decide)))
    have hB_pow : 3 * W_acc < 2 ^ (Bcw c - 1) := by omega
    have hB_pow2 : 2 * 2 ^ Hcw c < 2 ^ (Bcw c - 1) := by omega
    dsimp only [e4]; rw [hsign, testBit_toTC_sub_sign (by omega) hB_pow hB_pow2]
    have hAW_eq' : dmRunAt c x c.gates.length 1 1 = (W_acc : Int) := hAW_eq
    rw [hAW_eq']
    by_cases hge : 2 * 2 ^ Hcw c ≤ 3 * W_acc
    · have hnot : ¬(3 * W_acc < 2 * 2 ^ Hcw c) := by omega
      simp only [hnot, decide_false, Bool.not_false]
      symm; exact decide_eq_true (by dsimp only [W_acc, Hcw] at hge; omega)
    · have hlt : 3 * W_acc < 2 * 2 ^ Hcw c := by omega
      simp only [hlt, decide_true, Bool.not_true]
      symm; exact decide_eq_false (by dsimp only [W_acc, Hcw] at hlt; omega)
  · rw [ite_eq_right hgt, ite_eq_right hgt]
    have hpos : 0 < 2 ^ hCount c.gates := Nat.pos_of_ne_zero (Nat.ne_of_gt (Nat.one_le_pow _ 2 (by decide)))
    have hinit := Bits.get_padZeros x c.ancillas c.output.val c.output.isLt
    by_cases hanc : c.output.val < c.ancillas
    · rw [ite_eq_left hanc, runN_nil, hinit, dite_eq_left hanc]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hzeroL (OUTcw c) (by unfold OUTcw diffCarry diffBase thrBase t3Carry t3Base t2Carry t2Base finalBase; omega) (by unfold Acw; omega)]
      symm; exact decide_eq_false (by omega)
    · rw [ite_eq_right hanc, hinit, dite_eq_right hanc]
      have hout0 : eL (OUTcw c) = false :=
        hzeroL (OUTcw c) (by unfold OUTcw diffCarry diffBase thrBase t3Carry t3Base t2Carry t2Base finalBase; omega) (by unfold Acw; omega)
      have hxlt : c.output.val - c.ancillas < n := by have := c.output.isLt; omega
      rw [copyG_run _ hzL (by unfold Wcw; omega) (by unfold Wcw Acw; omega) (by unfold Acw; omega) (by unfold OUTcw diffCarry diffBase thrBase t3Carry t3Base t2Carry t2Base finalBase tabBase; omega) (OUTcw c)]
      dsimp only [eL] at hout0; rw [ite_eq_left rfl, hout0, Bool.false_xor, hXL _ hxlt]
      cases x.get ⟨c.output.val - c.ancillas, hxlt⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        symm; exact decide_eq_false (by omega)
      · simp only [↓reduceIte]
        symm; exact decide_eq_true (by omega)

/-! ### Polynomial Size Bound: `compileCutwidth_size_poly` -/

private theorem two_pow_logCutwidth_poly (f : QuantumFamily) (hLog : LogCutwidth f) :
    PolyBounded (fun n => Dcw (f n)) := by
  obtain ⟨a, b, hbd⟩ := hLog
  refine ⟨2 ^ b, a, fun n => ?_⟩
  unfold Dcw Kcw
  have h1 : 2 ^ cutwidth (f n) ≤ 2 ^ (a * Nat.log2 n + b) :=
    Nat.pow_le_pow_right (by decide) (hbd n)
  have h2 : 2 ^ (a * Nat.log2 n + b) = 2 ^ b * (2 ^ Nat.log2 n) ^ a := by
    rw [Nat.pow_add, Nat.mul_comm a, Nat.pow_mul, Nat.mul_comm]
  have h3 : 2 ^ Nat.log2 n ≤ n + 1 := by
    by_cases hn : n = 0
    · subst hn; decide
    · exact Nat.le_trans ((Nat.le_log2 hn).mp (Nat.le_refl _)) (Nat.le_succ n)
  have h4 : (2 ^ Nat.log2 n) ^ a ≤ (n + 1) ^ a := Nat.pow_le_pow_left h3 a
  calc 2 ^ cutwidth (f n) ≤ 2 ^ b * (2 ^ Nat.log2 n) ^ a := by rw [← h2]; exact h1
    _ ≤ 2 ^ b * (n + 1) ^ a := Nat.mul_le_mul_left _ h4

private theorem hCount_le_length {m : Nat} (gs : List (QGate m)) : hCount gs ≤ gs.length := by
  induction gs with
  | nil => simp [hCount]
  | cons g r ih => cases g <;> simp [hCount] <;> omega

private theorem cutwidth_le_m {n : Nat} (c : QuantumCircuit n) : Kcw c ≤ Mcw c := by
  unfold Kcw Mcw
  apply cutwidth_le_of_forall; intro t _
  unfold workFrontier
  exact Nat.le_trans (List.length_filter_le _ _) (by simp [List.length_finRange])

private theorem flatMap_length_le {α β : Type} (l : List α) (f : α → List β) (M : Nat)
    (h : ∀ x ∈ l, (f x).length ≤ M) :
    (l.flatMap f).length ≤ l.length * M := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have h1 := h x (List.mem_cons_self ..)
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    omega

theorem compileCutwidthNG_length_le {n : Nat} (c : QuantumCircuit n) :
    (compileCutwidthNG c).length ≤
      2 + Lcw c * (CELLScw c * (1 + 5 * Kcw c + 2 * Bcw c) +
        CELLScw c * (60 * Bcw c + 4) +
        CELLScw c * (Dcw c * (20 * Bcw c + 2) + 2 * Bcw c)) +
      (60 * Bcw c + 10) := by
  unfold compileCutwidthNG
  have h1 : (notG 1).length = 1 := rfl
  have hfin : (finalStageNG c).length ≤ 60 * Bcw c + 10 := by
    unfold finalStageNG
    by_cases hgt : gatesTouch c.output c.gates = true
    · simp only [hgt, ↓reduceIte, List.length_append]
      have a1 := addSubG_length (Bcw c) false (tabBase c (Lcw c) + cellOff c 1 1) (tabBase c (Lcw c) + cellOff c 1 1) (t2Base c) (t2Carry c)
      have a2 := addSubG_length (Bcw c) false (t2Base c) (tabBase c (Lcw c) + cellOff c 1 1) (t3Base c) (t3Carry c)
      have a3 := addSubG_length (Bcw c) true (t3Base c) (thrBase c) (diffBase c) (diffCarry c)
      simp only [notG, copyG, List.length_cons, List.length_nil] at a1 a2 a3 ⊢
      omega
    · rw [ite_eq_right hgt]
      by_cases hanc : c.output.val < c.ancillas
      · rw [ite_eq_left hanc]; simp
      · rw [ite_eq_right hanc]; simp [copyG]
  have hstep : ∀ t ∈ List.range (Lcw c),
      (stepNG c t).length ≤
        CELLScw c * (1 + 5 * Kcw c + 2 * Bcw c) +
        CELLScw c * (60 * Bcw c + 4) +
        CELLScw c * (Dcw c * (20 * Bcw c + 2) + 2 * Bcw c) := by
    intro t ht
    have htLt : t < Lcw c := List.mem_range.mp ht
    have hWle : (workFrontier c t).length ≤ Kcw c := workFrontier_le_cutwidth c htLt
    have hdW : 2 ^ (workFrontier c t).length ≤ Dcw c := Nat.pow_le_pow_right (by decide) hWle
    have hdS' : 2 ^ (activeFrontier c (t + 1)).length ≤ Dcw c := Nat.pow_le_pow_right (by decide) (activeFrontier_le_cutwidth c htLt)
    unfold stepNG
    simp only [List.length_append]
    have hi : (introStageNG c t).length ≤ CELLScw c * (1 + 5 * Kcw c + 2 * Bcw c) := by
      unfold introStageNG
      have hcell : ∀ a b, (introCellNG c t a b).length ≤ 1 + 5 * Kcw c + 2 * Bcw c := by
        intro a b; unfold introCellNG
        simp only [List.length_append, notG, List.length_cons, List.length_nil, andRegG_length]
        have hfm : ((List.range (workFrontier c t).length).flatMap fun j =>
            match (workFrontier c t)[j]? with
            | none => []
            | some w =>
              let cb := introScr c t + (a * Dcw c + b) * ISCRcw c
              let prev := cb + 2 * j
              let cur := cb + 2 * (j + 1)
              let tmp := cb + 2 * j + 1
              if w ∈ activeFrontier c t then copyG prev cur
              else if w.val < c.ancillas then
                if !(a.testBit j) && !(b.testBit j) then copyG prev cur else []
              else if a.testBit j != b.testBit j then []
              else if a.testBit j then andG prev (Acw c + (w.val - c.ancillas)) cur
              else notG tmp ++ copyG (Acw c + (w.val - c.ancillas)) tmp ++ andG prev tmp cur).length ≤
            (List.range (workFrontier c t).length).length * 5 :=
          flatMap_length_le _ _ 5 (fun j _ => by
            cases (workFrontier c t)[j]? with
            | none => simp
            | some w =>
              dsimp only
              split
              · simp [copyG]
              · split
                · split <;> simp [copyG]
                · split
                  · simp
                  · split <;> simp [andG, notG, copyG])
        rw [List.length_range] at hfm
        have hle : (workFrontier c t).length * 5 ≤ 5 * Kcw c := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left 5 hWle
        have hfm' : ((List.range (workFrontier c t).length).flatMap fun j =>
            match (workFrontier c t)[j]? with
            | none => []
            | some w =>
              let cb := introScr c t + (a * Dcw c + b) * ISCRcw c
              let prev := cb + 2 * j
              let cur := cb + 2 * (j + 1)
              let tmp := cb + 2 * j + 1
              if w ∈ activeFrontier c t then copyG prev cur
              else if w.val < c.ancillas then
                if !(a.testBit j) && !(b.testBit j) then copyG prev cur else []
              else if a.testBit j != b.testBit j then []
              else if a.testBit j then andG prev (Acw c + (w.val - c.ancillas)) cur
              else notG tmp ++ copyG (Acw c + (w.val - c.ancillas)) tmp ++ andG prev tmp cur).length ≤ 5 * Kcw c :=
          Nat.le_trans hfm hle
        exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left hfm' 1) (2 * Bcw c)) (Nat.le_refl _)
      have h2 := flatMap_length_le (List.range (2 ^ (workFrontier c t).length))
        (fun a => (List.range (2 ^ (workFrontier c t).length)).flatMap fun b => introCellNG c t a b)
        (Dcw c * (1 + 5 * Kcw c + 2 * Bcw c))
        (fun a _ => Nat.le_trans
          (flatMap_length_le _ _ _ (fun b _ => hcell a b))
          (by rw [List.length_range]; exact Nat.mul_le_mul_right _ hdW))
      rw [List.length_range] at h2
      have h3 : 2 ^ (workFrontier c t).length * (Dcw c * (1 + 5 * Kcw c + 2 * Bcw c)) ≤
          CELLScw c * (1 + 5 * Kcw c + 2 * Bcw c) := by
        unfold CELLScw; rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hdW)
      exact Nat.le_trans h2 h3
    have hg : (gateStageNG c t).length ≤ CELLScw c * (60 * Bcw c + 4) := by
      unfold gateStageNG
      have hcell : ∀ a b, (gateCellNG c t a b).length ≤ 60 * Bcw c + 4 := by
        intro a b; unfold gateCellNG
        cases c.gates[t]? with
        | none => simp
        | some g =>
          dsimp only
          cases g with
          | x _ => rw [copyRegG_length]; omega
          | cnot _ _ _ => rw [copyRegG_length]; omega
          | toffoli _ _ _ _ _ => rw [copyRegG_length]; omega
          | h tgt =>
            simp only [List.length_append]
            have h1 := addSubG_length (Bcw c) (b.testBit (idxOf (workFrontier c t) tgt))
              (introBase c t + cellOff c (setBitVal a (idxOf (workFrontier c t) tgt) false) (setBitVal b (idxOf (workFrontier c t) tgt) false))
              (introBase c t + cellOff c (setBitVal a (idxOf (workFrontier c t) tgt) false) (setBitVal b (idxOf (workFrontier c t) tgt) true))
              (gateScr c t + (a * Dcw c + b) * GSCRcw c) (gateScr c t + (a * Dcw c + b) * GSCRcw c + Bcw c)
            have h2 := addSubG_length (Bcw c) (a.testBit (idxOf (workFrontier c t) tgt))
              (gateScr c t + (a * Dcw c + b) * GSCRcw c)
              (introBase c t + cellOff c (setBitVal a (idxOf (workFrontier c t) tgt) true) (setBitVal b (idxOf (workFrontier c t) tgt) false))
              (gateScr c t + (a * Dcw c + b) * GSCRcw c + Bcw c + Ccw c) (gateScr c t + (a * Dcw c + b) * GSCRcw c + Bcw c + Ccw c + Bcw c)
            have h3 := addSubG_length (Bcw c) (a.testBit (idxOf (workFrontier c t) tgt) != b.testBit (idxOf (workFrontier c t) tgt))
              (gateScr c t + (a * Dcw c + b) * GSCRcw c + Bcw c + Ccw c)
              (introBase c t + cellOff c (setBitVal a (idxOf (workFrontier c t) tgt) true) (setBitVal b (idxOf (workFrontier c t) tgt) true))
              (gateBase c t + cellOff c a b) (gateScr c t + (a * Dcw c + b) * GSCRcw c + Bcw c + Ccw c + Bcw c + Ccw c)
            omega
      have h2 := flatMap_length_le (List.range (2 ^ (workFrontier c t).length))
        (fun a => (List.range (2 ^ (workFrontier c t).length)).flatMap fun b => gateCellNG c t a b)
        (Dcw c * (60 * Bcw c + 4))
        (fun a _ => Nat.le_trans
          (flatMap_length_le _ _ _ (fun b _ => hcell a b))
          (by rw [List.length_range]; exact Nat.mul_le_mul_right _ hdW))
      rw [List.length_range] at h2
      have h3 : 2 ^ (workFrontier c t).length * (Dcw c * (60 * Bcw c + 4)) ≤ CELLScw c * (60 * Bcw c + 4) := by
        unfold CELLScw; rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hdW)
      exact Nat.le_trans h2 h3
    have htr : (traceStageNG c t).length ≤ CELLScw c * (Dcw c * (20 * Bcw c + 2) + 2 * Bcw c) := by
      unfold traceStageNG
      have hcell : ∀ a' b', (traceCellNG c t a' b').length ≤ Dcw c * (20 * Bcw c + 2) + 2 * Bcw c := by
        intro a' b'; unfold traceCellNG
        simp only [List.length_append, copyRegG_length]
        let scr := traceScr c t + (a' * Dcw c + b') * TSCRcw c
        have hfm := flatMap_length_le (List.range (2 ^ (workFrontier c t).length))
          (fun a => if projBits (activeFrontier c (t + 1)) (workFrontier c t) a == a' then
              addSubG (Bcw c) false (scr + a * Bcw c)
                (gateBase c t + cellOff c a (replaceBits (activeFrontier c (t + 1)) (workFrontier c t) a b'))
                (scr + (a + 1) * Bcw c) (scr + (Dcw c + 1) * Bcw c + a * Ccw c)
            else copyRegG (Bcw c) (scr + a * Bcw c) (scr + (a + 1) * Bcw c))
          (20 * Bcw c + 2)
          (fun a _ => by
            split
            · exact Nat.le_trans (addSubG_length _ _ _ _ _ _) (by omega)
            · rw [copyRegG_length]; omega)
        rw [List.length_range] at hfm
        have hle := Nat.mul_le_mul_right (20 * Bcw c + 2) hdW
        have hfm' := Nat.le_trans hfm hle
        exact Nat.add_le_add_right (Nat.le_trans hfm' (Nat.le_refl _)) (2 * Bcw c)
      have h2 := flatMap_length_le (List.range (2 ^ (activeFrontier c (t + 1)).length))
        (fun a' => (List.range (2 ^ (activeFrontier c (t + 1)).length)).flatMap fun b' => traceCellNG c t a' b')
        (Dcw c * (Dcw c * (20 * Bcw c + 2) + 2 * Bcw c))
        (fun a' _ => Nat.le_trans
          (flatMap_length_le _ _ _ (fun b' _ => hcell a' b'))
          (by rw [List.length_range]; exact Nat.mul_le_mul_right _ hdS'))
      rw [List.length_range] at h2
      have h3 : 2 ^ (activeFrontier c (t + 1)).length * (Dcw c * (Dcw c * (20 * Bcw c + 2) + 2 * Bcw c)) ≤
          CELLScw c * (Dcw c * (20 * Bcw c + 2) + 2 * Bcw c) := by
        unfold CELLScw; rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hdS')
      exact Nat.le_trans h2 h3
    omega
  have hall := flatMap_length_le (List.range (Lcw c)) (stepNG c) _ hstep
  rw [List.length_range] at hall
  simp only [List.length_append, h1]
  omega

/-- **POLYNOMIAL SIZE THEOREM.** Under polynomial ancillas, polynomial gates, and `LogCutwidth f`,
    `compileCutwidth (f n)` has polynomial ancillas and polynomial gate count. -/
theorem compileCutwidth_size_poly (f : QuantumFamily)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hLog : LogCutwidth f) :
    PolyBounded (fun n => (compileCutwidth (f n)).ancillas) ∧
    PolyBounded (fun n => (compileCutwidth (f n)).gates.length) := by
  have hn : PolyBounded (fun n => n) :=
    PolyBounded.mono (fun n => by rw [Nat.pow_one]; omega) (PolyBounded.succ_pow 1)
  have hM : PolyBounded (fun n => Mcw (f n)) := PolyBounded.add hn hAnc
  have hL : PolyBounded (fun n => Lcw (f n)) := hGates
  have hH : PolyBounded (fun n => Hcw (f n)) := PolyBounded.mono (fun n => hCount_le_length (f n).gates) hL
  have hB : PolyBounded (fun n => Bcw (f n)) := PolyBounded.add hH (PolyBounded.const 4)
  have hC : PolyBounded (fun n => Ccw (f n)) := PolyBounded.add (PolyBounded.scale 4 hB) (PolyBounded.const 1)
  have hK : PolyBounded (fun n => Kcw (f n)) := PolyBounded.mono (fun n => cutwidth_le_m (f n)) hM
  have hD : PolyBounded (fun n => Dcw (f n)) := two_pow_logCutwidth_poly f hLog
  have hCELLS : PolyBounded (fun n => CELLScw (f n)) := PolyBounded.mul hD hD
  have hTBYTES : PolyBounded (fun n => TBYTEScw (f n)) := PolyBounded.mul hCELLS hB
  have hISCR : PolyBounded (fun n => ISCRcw (f n)) := PolyBounded.add (PolyBounded.scale 2 hK) (PolyBounded.const 2)
  have hGSCR : PolyBounded (fun n => GSCRcw (f n)) := PolyBounded.add (PolyBounded.scale 2 hB) (PolyBounded.scale 3 hC)
  have hTSCR : PolyBounded (fun n => TSCRcw (f n)) :=
    PolyBounded.add (PolyBounded.mul (PolyBounded.add hD (PolyBounded.const 1)) hB) (PolyBounded.mul hD hC)
  have hSTRIDE : PolyBounded (fun n => STRIDEcw (f n)) :=
    PolyBounded.add (PolyBounded.add (PolyBounded.add (PolyBounded.add (PolyBounded.add
      hTBYTES hTBYTES) (PolyBounded.mul hCELLS hISCR)) hTBYTES)
      (PolyBounded.mul hCELLS hGSCR)) (PolyBounded.mul hCELLS hTSCR)
  have hA : PolyBounded (fun n => Acw (f n)) := by
    have hfb : PolyBounded (fun n => finalBase (f n)) :=
      PolyBounded.add (PolyBounded.add (PolyBounded.const 1) (PolyBounded.mul hL hSTRIDE)) hTBYTES
    have hrest : PolyBounded (fun n => 4 * Bcw (f n) + 3 * Ccw (f n) + 1) :=
      PolyBounded.add (PolyBounded.add (PolyBounded.scale 4 hB) (PolyBounded.scale 3 hC)) (PolyBounded.const 1)
    exact PolyBounded.mono (fun n => by
      show Acw (f n) ≤ finalBase (f n) + (4 * Bcw (f n) + 3 * Ccw (f n) + 1)
      unfold Acw OUTcw diffCarry diffBase thrBase t3Carry t3Base t2Carry t2Base; omega)
      (PolyBounded.add hfb hrest)
  have hG : PolyBounded (fun n => (compileCutwidth (f n)).gates.length) := by
    have hbound : PolyBounded (fun n =>
        2 + Lcw (f n) * (CELLScw (f n) * (1 + 5 * Kcw (f n) + 2 * Bcw (f n)) +
          CELLScw (f n) * (60 * Bcw (f n) + 4) +
          CELLScw (f n) * (Dcw (f n) * (20 * Bcw (f n) + 2) + 2 * Bcw (f n))) +
        (60 * Bcw (f n) + 10)) :=
      PolyBounded.add (PolyBounded.add (PolyBounded.const 2)
        (PolyBounded.mul hL
          (PolyBounded.add (PolyBounded.add
            (PolyBounded.mul hCELLS (PolyBounded.add (PolyBounded.add (PolyBounded.const 1) (PolyBounded.scale 5 hK)) (PolyBounded.scale 2 hB)))
            (PolyBounded.mul hCELLS (PolyBounded.add (PolyBounded.scale 60 hB) (PolyBounded.const 4))))
            (PolyBounded.mul hCELLS (PolyBounded.add (PolyBounded.mul hD (PolyBounded.add (PolyBounded.scale 20 hB) (PolyBounded.const 2))) (PolyBounded.scale 2 hB))))))
        (PolyBounded.add (PolyBounded.scale 60 hB) (PolyBounded.const 10))
    exact PolyBounded.mono (fun n => by
      show (compileCutwidth (f n)).gates.length ≤ _
      unfold compileCutwidth
      exact Nat.le_trans (List.length_filterMap_le _ _) (compileCutwidthNG_length_le (f n))) hbound
  exact ⟨hA, hG⟩


/-! ## 3. P-Uniform `RM.Stmt NR` Emitter for `compileCutwidth` -/

section CutwidthEmitter

open RM CliffordUniform LogToffoliUniform

-- Global layout registers (0..19, set once in cwSetup, never modified thereafter):
-- rN = 0, rANC = 1, rOQ = 2, rH = 3, rM = 4, rW = 14 (from RMEmit / RMGate)
abbrev cwL      : Rg := 5
abbrev cwB      : Rg := 6
abbrev cwC      : Rg := 7
abbrev cwK      : Rg := 8
abbrev cwD      : Rg := 9
abbrev cwCELLS  : Rg := 10
abbrev cwTBYTES : Rg := 11
abbrev cwSTRIDE : Rg := 12
abbrev cwA      : Rg := 13
abbrev cwOUT    : Rg := 15
abbrev cwISCR   : Rg := 16
abbrev cwGSCR   : Rg := 17
abbrev cwTSCR   : Rg := 18
abbrev cwFB     : Rg := 19

-- Working registers (40..54, 59..63; disjoint from scratch = 20..39 and scan = 55..58):
abbrev cwT    : Rg := 40
abbrev cwTC   : Rg := 41
abbrev cwTB   : Rg := 42
abbrev cwDW   : Rg := 43
abbrev cwAIdx : Rg := 44
abbrev cwAC   : Rg := 45
abbrev cwBIdx : Rg := 46
abbrev cwBC   : Rg := 47
abbrev cwW    : Rg := 48
abbrev cwWC   : Rg := 49
abbrev cwX1   : Rg := 50
abbrev cwX2   : Rg := 51
abbrev cwX3   : Rg := 52
abbrev cwX4   : Rg := 53
abbrev cwX5   : Rg := 54
abbrev cwQ1   : Rg := 59
abbrev cwQ2   : Rg := 60
abbrev cwQ3   : Rg := 61
abbrev cwQ4   : Rg := 62
abbrev cwQ5   : Rg := 63

/-- Global layout register file `CWG c` for `compileCutwidth c`. -/
def CWG {n : Nat} (c : QuantumCircuit n) : Regs NR :=
  fun r =>
    match r.val with
    | 0 => n
    | 1 => c.ancillas
    | 2 => c.output.val
    | 3 => Hcw c
    | 4 => Mcw c
    | 5 => Lcw c
    | 6 => Bcw c
    | 7 => Ccw c
    | 8 => Kcw c
    | 9 => Dcw c
    | 10 => CELLScw c
    | 11 => TBYTEScw c
    | 12 => STRIDEcw c
    | 13 => Acw c
    | 14 => Wcw c
    | 15 => OUTcw c
    | 16 => ISCRcw c
    | 17 => GSCRcw c
    | 18 => TSCRcw c
    | 19 => finalBase c
    | _ => 0

theorem CWG_hi {n : Nat} (c : QuantumCircuit n) (r : Rg) (h : 20 ≤ r.val) : CWG c r = 0 := by
  unfold CWG
  rcases r with ⟨v, hv⟩
  dsimp only at h ⊢
  match v with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 => omega
  | n + 20 => rfl

theorem CWG_clean {n : Nat} (c : QuantumCircuit n) : Clean (CWG c) :=
  fun s hs => CWG_hi c s (by revert s; decide)

theorem cw_layout_le {n : Nat} (c : QuantumCircuit n) (r : Rg) :
    CWG c r ≤ n + c.ancillas + Acw c + c.gates.length + 100 := by
  have hB : 4 ≤ Bcw c := by unfold Bcw; omega
  have hD : 1 ≤ Dcw c := Nat.one_le_pow _ _ (by decide)
  have hCELLS : 1 ≤ CELLScw c := by unfold CELLScw; exact Nat.mul_pos hD hD
  have hTBYTES : Bcw c ≤ TBYTEScw c := by
    unfold TBYTEScw; exact Nat.le_mul_of_pos_left _ hCELLS
  have hfb_ge : 1 + Lcw c * STRIDEcw c + TBYTEScw c = finalBase c := by
    unfold finalBase tabBase; rfl
  have hout_ge : finalBase c + 4 * Bcw c + 3 * Ccw c = OUTcw c := by
    unfold OUTcw diffCarry diffBase thrBase t3Carry t3Base t2Carry t2Base; omega
  have hAcw : OUTcw c + 1 = Acw c := rfl
  have hWcw : n + Acw c = Wcw c := rfl
  have hK_le_D : Kcw c ≤ Dcw c := by
    unfold Dcw; exact Nat.le_of_lt Nat.lt_two_pow_self
  have hD_le_CELLS : Dcw c ≤ CELLScw c := by
    unfold CELLScw; exact Nat.le_mul_of_pos_right _ hD
  have hCELLS_le_TBYTES : CELLScw c ≤ TBYTEScw c := by
    unfold TBYTEScw; exact Nat.le_mul_of_pos_right _ (by omega)
  have hStride : STRIDEcw c ≤ Acw c + 100 := by
    by_cases hL : Lcw c = 0
    · have hnil : c.gates = [] := List.eq_nil_of_length_eq_zero hL
      have hH0 : Hcw c = 0 := by unfold Hcw; rw [hnil]; rfl
      have hK0 : Kcw c = 0 := by unfold Kcw cutwidth; rw [hnil]; rfl
      have hB4 : Bcw c = 4 := by unfold Bcw; omega
      have hC17 : Ccw c = 17 := by unfold Ccw; omega
      have hD1 : Dcw c = 1 := by unfold Dcw; rw [hK0]
      have hCL1 : CELLScw c = 1 := by unfold CELLScw; rw [hD1]
      have hTB4 : TBYTEScw c = 4 := by unfold TBYTEScw; rw [hCL1, hB4]
      have hIS2 : ISCRcw c = 2 := by unfold ISCRcw; rw [hK0]
      have hGS59 : GSCRcw c = 59 := by unfold GSCRcw; rw [hB4, hC17]
      have hTS25 : TSCRcw c = 25 := by unfold TSCRcw; rw [hD1, hB4, hC17]
      have hST98 : STRIDEcw c = 98 := by unfold STRIDEcw; rw [hTB4, hCL1, hIS2, hGS59, hTS25]
      omega
    · have h1 : STRIDEcw c ≤ Lcw c * STRIDEcw c := Nat.le_mul_of_pos_left _ (by omega)
      omega
  have hISCR : ISCRcw c ≤ STRIDEcw c := by
    unfold STRIDEcw
    have : ISCRcw c ≤ CELLScw c * ISCRcw c := Nat.le_mul_of_pos_left _ hCELLS
    omega
  have hGSCR : GSCRcw c ≤ STRIDEcw c := by
    unfold STRIDEcw
    have : GSCRcw c ≤ CELLScw c * GSCRcw c := Nat.le_mul_of_pos_left _ hCELLS
    omega
  have hTSCR : TSCRcw c ≤ STRIDEcw c := by
    unfold STRIDEcw
    have : TSCRcw c ≤ CELLScw c * TSCRcw c := Nat.le_mul_of_pos_left _ hCELLS
    omega
  have hOut : c.output.val < n + c.ancillas := c.output.isLt
  unfold CWG
  rcases r with ⟨v, hv⟩
  match v with
  | 0 => simp only; omega
  | 1 => simp only; omega
  | 2 => simp only; omega
  | 3 => simp only; have hHB : Hcw c ≤ Bcw c := by unfold Bcw; omega
         omega
  | 4 => simp only; unfold Mcw; omega
  | 5 => simp only; unfold Lcw; omega
  | 6 => simp only; omega
  | 7 => simp only; omega
  | 8 => simp only; omega
  | 9 => simp only; omega
  | 10 => simp only; omega
  | 11 => simp only; omega
  | 12 => simp only; omega
  | 13 => simp only; omega
  | 14 => simp only; omega
  | 15 => simp only; omega
  | 16 => simp only; omega
  | 17 => simp only; omega
  | 18 => simp only; omega
  | 19 => simp only; omega
  | _ + 20 => simp only; omega

/-! ### Expression & Bitwise Subroutines -/

private theorem good_reg (r : Rg) (hr : r ∉ scratch) : Good (.reg r) :=
  ⟨fun u hu => by simp [Ex.regs] at hu; subst hu; exact hr, by simp [Ex.need]⟩

private theorem small_reg (r : Rg) (hr : r ∉ scratch) : Small (.reg r) :=
  ⟨by simp [Ex.cc], by simp [Ex.dd], good_reg r hr⟩

private theorem small_add_reg (r1 r2 : Rg) (h1 : r1 ∉ scratch) (h2 : r2 ∉ scratch) :
    Small (.add (.reg r1) (.reg r2)) :=
  ⟨by simp [Ex.cc], by simp [Ex.dd],
   fun u hu => by simp [Ex.regs] at hu; rcases hu with rfl | rfl <;> assumption,
   by simp [Ex.need]⟩

private theorem small_add_const (r : Rg) (hr : r ∉ scratch) (k : Nat) (hk : k ≤ 500) :
    Small (.add (.reg r) (.const k)) :=
  ⟨by simp [Ex.cc]; omega, by simp [Ex.dd],
   fun u hu => by simp [Ex.regs] at hu; subst hu; exact hr,
   by simp [Ex.need]⟩

private theorem not_mem_cf_tmps {r : Rg} (hr : r ∉ scratch) : r ∉ rCF :: tmps := by
  intro hm; apply hr
  simp only [List.mem_cons] at hm
  rcases hm with rfl | hm
  · decide
  · exact tmps_sub r hm

/-- Compute `2 ^ (ρ rIn)` into `rOut` (starts at 0), using `cwQ4, cwQ5` (start & end at 0). -/
def cwPow2 (rIn rOut : Rg) : Stmt NR :=
  .seq (.inc rOut)
    (.seq (setE cwQ4 (.reg rIn))
      (.whileNZ cwQ4
        (.seq (.dec cwQ4)
          (.seq (setE cwQ5 (.reg rOut))
            (.seq (move cwQ5 rOut) (clear cwQ5))))))

theorem cwPow2_spec {w : List OutSym} (B : Nat) (rIn rOut : Rg)
    (hIn : rIn ∉ scratch) (hOut : rOut ∉ scratch)
    (hOut4 : rOut ≠ cwQ4) (hOut5 : rOut ≠ cwQ5)
    (hInOut : rIn ≠ rOut)
    (σ : Regs NR) (p : Nat) (hc : Clean σ)
    (hOut0 : σ rOut = 0) (hQ4 : σ cwQ4 = 0) (hQ5 : σ cwQ5 = 0)
    (hInB : σ rIn ≤ B) (hPowB : 2 ^ (σ rIn) ≤ B) :
    Runs w (cwPow2 rIn rOut) σ p (setR σ rOut (2 ^ (σ rIn))) p (cb B 1500 3) [] := by
  have hinc := Runs.inc (w := w) rOut σ p
  rw [hOut0] at hinc
  let σ1 := setR σ rOut 1
  have hc1 : Clean σ1 := hc.setR rOut hOut 1
  have hs1 := setE_to (w := w) B cwQ4 (by decide) (.reg rIn) (good_reg rIn hIn)
    σ1 p hc1 (by simp [Ex.AllLe, σ1, setR_other _ _ hInOut, hInB])
    (by simp [σ1, setR_other _ _ (Ne.symm hOut4), hQ4]) (σ rIn)
    (by simp [Ex.eval, σ1, setR_other _ _ hInOut]) (by simp [Ex.cc, Ex.dd])
  have hloop : ∀ (k v : Nat), v * 2 ^ k ≤ B →
      Runs w (.whileNZ cwQ4 (.seq (.dec cwQ4) (.seq (setE cwQ5 (.reg rOut)) (.seq (move cwQ5 rOut) (clear cwQ5)))))
        (setR (setR σ rOut v) cwQ4 k) p
        (setR (setR σ rOut (v * 2 ^ k)) cwQ4 0) p
        (k * (cb B 700 2 + 4) + 2) [] := by
    intro k; induction k with
    | zero =>
      intro v _
      simp only [Nat.pow_zero, Nat.mul_one, Nat.zero_mul, Nat.zero_add]
      exact ⟨2, by omega, Exec.whileZ (by simp [setR_same])⟩
    | succ k ih =>
      intro v hv
      have hvB : v ≤ B := Nat.le_trans (Nat.le_mul_of_pos_right v (Nat.one_le_pow _ _ (by decide))) hv
      let ρ := setR (setR σ rOut v) cwQ4 (k + 1)
      have hNZ : ρ cwQ4 ≠ 0 := by simp [ρ, setR_same]
      have hd := Runs.dec (w := w) cwQ4 ρ p
      have hdEq : setR ρ cwQ4 (ρ cwQ4 - 1) = setR (setR σ rOut v) cwQ4 k := by
        simp only [ρ, setR_same, Nat.add_sub_cancel]
        funext u; by_cases h : u = cwQ4 <;> simp [h, setR]
      rw [hdEq] at hd
      let ρ1 := setR (setR σ rOut v) cwQ4 k
      have hcρ1 : Clean ρ1 := (hc.setR rOut hOut v).setR cwQ4 (by decide) k
      have hset := setE_to (w := w) B cwQ5 (by decide) (.reg rOut) (good_reg rOut hOut)
        ρ1 p hcρ1
        (by simp [Ex.AllLe, ρ1, setR_other _ _ hOut4, setR_same, hvB])
        (by simp [ρ1, setR_other _ _ (Ne.symm hOut5), setR_other _ _ (show cwQ5 ≠ cwQ4 by decide), hQ5])
        v (by simp [Ex.eval, ρ1, setR_other _ _ hOut4, setR_same]) (by simp [Ex.cc, Ex.dd])
      let ρ2 := setR ρ1 cwQ5 v
      have hmov := move_spec (w := w) cwQ5 rOut (Ne.symm hOut5) ρ2 p
      have hρ25 : ρ2 cwQ5 = v := by simp [ρ2, setR_same]
      have hρ2O : ρ2 rOut = v := by simp [ρ2, ρ1, setR_other _ _ hOut5, setR_other _ _ hOut4, setR_same]
      rw [hρ25, hρ2O] at hmov
      let ρ3 := setR (setR ρ2 cwQ5 0) rOut (v + v)
      have hcl := clear_spec (w := w) cwQ5 ρ3 p
      have hρ35 : ρ3 cwQ5 = 0 := by simp [ρ3, setR_other _ _ (Ne.symm hOut5), setR_same]
      rw [hρ35] at hcl
      have hStepEq : setR ρ3 cwQ5 0 = setR (setR σ rOut (2 * v)) cwQ4 k := by
        funext u
        by_cases h5 : u = cwQ5
        · subst h5; simp [setR_same, setR_other _ _ (show cwQ5 ≠ cwQ4 by decide),
            setR_other _ _ (Ne.symm hOut5), hQ5]
        by_cases hO : u = rOut
        · subst hO; simp [ρ3, setR_other _ _ hOut5, setR_same, setR_other _ _ hOut4]; omega
        by_cases h4 : u = cwQ4
        · subst h4; simp [ρ3, ρ2, ρ1, setR_other _ _ h5, setR_other _ _ hO, setR_same]
        · simp [ρ3, ρ2, ρ1, setR_other _ _ h5, setR_other _ _ hO, setR_other _ _ h4]
      rw [hStepEq] at hcl
      have hstep := (hd.seq (hset.seq (hmov.seq hcl))).mono (C' := cb B 700 2) (by
        have hlin : 6 * v + 2 ≤ cb B 10 2 := Nat.le_trans (cb_lin (B := B) 6 2 hvB) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
        have h1 : 2 + 2 ≤ cb B 4 2 := le_cb B 4 2
        unfold cb at *; omega)
      have hih := ih (2 * v) (by rw [Nat.pow_succ] at hv; rw [Nat.mul_comm 2 v, Nat.mul_assoc, Nat.mul_comm 2 (2 ^ k)]; exact hv)
      have heq : 2 * v * 2 ^ k = v * 2 ^ (k + 1) := by
        rw [Nat.pow_succ]; rw [Nat.mul_comm 2 v, Nat.mul_assoc, Nat.mul_comm 2 (2 ^ k)]
      rw [heq] at hih
      obtain ⟨c1, hc1, he1⟩ := hstep
      obtain ⟨c2, hc2, he2⟩ := hih
      refine ⟨c1 + c2 + 4, ?_, .whileS hNZ he1 he2⟩
      rw [Nat.succ_mul]; omega
  have hL := hloop (σ rIn) 1 (by simpa using hPowB)
  rw [Nat.one_mul] at hL
  have hFin : setR (setR σ rOut (2 ^ σ rIn)) cwQ4 0 = setR σ rOut (2 ^ σ rIn) := by
    funext u; by_cases h4 : u = cwQ4
    · subst h4; simp [setR_same, setR_other _ _ (Ne.symm hOut4), hQ4]
    · simp [setR_other _ _ h4]
  rw [hFin] at hL
  refine ((hinc.seq (hs1.seq hL)).mono ?_).out (by simp)
  have hcb : σ rIn * (cb B 700 2 + 4) + 2 ≤ cb B 706 3 := cb_loop (B := B) (m := σ rIn) 700 2 hInB
  have h620 : cb B 620 2 ≤ cb B 620 3 := cb_d (by omega)
  have h1 : 1 ≤ cb B 1 3 := le_cb B 1 3
  unfold cb at *; omega

/-- Extract bit `(ρ rIdx)` of `(ρ rVal)` into `rOut` (starts at 0), using `cwQ2..cwQ5` (start & end at 0). -/
def cwExtractBit (rVal rIdx rOut : Rg) : Stmt NR :=
  .seq (setE cwQ2 (.reg rVal))
    (.seq (setE cwQ5 (.reg rIdx))
      (.seq (.whileNZ cwQ5
        (.seq (.dec cwQ5) (.seq (halve cwQ2 cwQ3 cwQ4) (.seq (move cwQ3 cwQ2) (clear cwQ4)))))
        (.seq (halve cwQ2 cwQ3 rOut) (clear cwQ3))))

theorem cwExtractBit_spec {w : List OutSym} (B : Nat) (rVal rIdx rOut : Rg)
    (hVal : rVal ∉ scratch) (hIdx : rIdx ∉ scratch)
    (hI2 : rIdx ≠ cwQ2)
    (hO2 : rOut ≠ cwQ2) (hO3 : rOut ≠ cwQ3) (hO5 : rOut ≠ cwQ5)
    (σ : Regs NR) (p : Nat) (hc : Clean σ)
    (hOut0 : σ rOut = 0) (hQ2 : σ cwQ2 = 0) (hQ3 : σ cwQ3 = 0) (hQ4 : σ cwQ4 = 0) (hQ5 : σ cwQ5 = 0)
    (hValB : σ rVal ≤ B) (hIdxB : σ rIdx ≤ B) :
    Runs w (cwExtractBit rVal rIdx rOut) σ p
      (setR σ rOut (if (σ rVal).testBit (σ rIdx) then 1 else 0)) p (cb B 2000 2) [] := by
  have hs1 := setE_to (w := w) B cwQ2 (by decide) (.reg rVal) (good_reg rVal hVal) σ p hc
    (by simp [Ex.AllLe, hValB]) hQ2 (σ rVal) (by simp [Ex.eval]) (by simp [Ex.cc, Ex.dd])
  let σ1 := setR σ cwQ2 (σ rVal)
  have hc1 : Clean σ1 := hc.setR cwQ2 (by decide) (σ rVal)
  have hs2 := setE_to (w := w) B cwQ5 (by decide) (.reg rIdx) (good_reg rIdx hIdx) σ1 p hc1
    (by simp [Ex.AllLe, σ1, setR_other _ _ hI2, hIdxB])
    (by simp [σ1, setR_other _ _ (show cwQ5 ≠ cwQ2 by decide), hQ5]) (σ rIdx)
    (by simp [Ex.eval, σ1, setR_other _ _ hI2]) (by simp [Ex.cc, Ex.dd])
  have hloop : ∀ (rem v : Nat), v ≤ B →
      Runs w (.whileNZ cwQ5
        (.seq (.dec cwQ5) (.seq (halve cwQ2 cwQ3 cwQ4) (.seq (move cwQ3 cwQ2) (clear cwQ4)))))
        (setR (setR σ cwQ2 v) cwQ5 rem) p
        (setR (setR σ cwQ2 (v / 2 ^ rem)) cwQ5 0) p
        (rem * (30 * B + 20) + 2) [] := by
    intro rem; induction rem with
    | zero =>
      intro v _
      simp only [Nat.pow_zero, Nat.div_one, Nat.zero_mul, Nat.zero_add]
      exact ⟨2, by omega, Exec.whileZ (by simp [setR_same])⟩
    | succ rem ih =>
      intro v hv
      let ρ := setR (setR σ cwQ2 v) cwQ5 (rem + 1)
      have hNZ : ρ cwQ5 ≠ 0 := by simp [ρ, setR_same]
      have hd := Runs.dec (w := w) cwQ5 ρ p
      have hdEq : setR ρ cwQ5 (ρ cwQ5 - 1) = setR (setR σ cwQ2 v) cwQ5 rem := by
        simp only [ρ, setR_same, Nat.add_sub_cancel]
        funext u; by_cases h : u = cwQ5 <;> simp [h, setR]
      rw [hdEq] at hd
      let ρ1 := setR (setR σ cwQ2 v) cwQ5 rem
      have hhal := halve_spec (w := w) cwQ2 cwQ3 cwQ4 (by decide) (by decide) (by decide) ρ1 p
        (by simp (disch := decide) only [ρ1, setR_other, hQ3])
        (by simp (disch := decide) only [ρ1, setR_other, hQ4])
      have hρ12 : ρ1 cwQ2 = v := by simp (disch := decide) only [ρ1, setR_other, setR_same]
      rw [hρ12] at hhal
      let ρ2 := setR (setR (setR ρ1 cwQ2 0) cwQ3 (v / 2)) cwQ4 (v % 2)
      have hmov := move_spec (w := w) cwQ3 cwQ2 (by decide) ρ2 p
      have hρ22 : ρ2 cwQ2 = 0 := by simp (disch := decide) only [ρ2, setR_other, setR_same]
      have hρ23 : ρ2 cwQ3 = v / 2 := by simp (disch := decide) only [ρ2, setR_other, setR_same]
      rw [hρ22, hρ23, Nat.zero_add] at hmov
      let ρ3 := setR (setR ρ2 cwQ3 0) cwQ2 (v / 2)
      have hcl := clear_spec (w := w) cwQ4 ρ3 p
      have hρ34 : ρ3 cwQ4 = v % 2 := by simp (disch := decide) only [ρ3, ρ2, setR_other, setR_same]
      rw [hρ34] at hcl
      have hStepEq : setR ρ3 cwQ4 0 = setR (setR σ cwQ2 (v / 2)) cwQ5 rem := by
        funext u
        by_cases h4 : u = cwQ4; · subst h4; simp (disch := decide) only [setR_same, setR_other, hQ4]
        by_cases h2 : u = cwQ2; · subst h2; simp (disch := decide) only [ρ3, setR_same, setR_other]
        by_cases h3 : u = cwQ3; · subst h3; simp (disch := decide) only [ρ3, setR_same, setR_other, hQ3]
        by_cases h5 : u = cwQ5; · subst h5; simp (disch := decide) only [ρ3, ρ2, ρ1, setR_same, setR_other]
        simp [ρ3, ρ2, ρ1, setR_other _ _ h4, setR_other _ _ h2, setR_other _ _ h3, setR_other _ _ h5]
      rw [hStepEq] at hcl
      have hstep := hd.seq (hhal.seq (hmov.seq hcl))
      have hih := ih (v / 2) (Nat.le_trans (Nat.div_le_self v 2) hv)
      have hdiv : v / 2 / 2 ^ rem = v / 2 ^ (rem + 1) := by
        rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
      rw [hdiv] at hih
      obtain ⟨c1, hc1, he1⟩ := hstep
      obtain ⟨c2, hc2, he2⟩ := hih
      refine ⟨c1 + c2 + 4, ?_, .whileS hNZ he1 he2⟩
      have hv2 : v / 2 ≤ B := Nat.le_trans (Nat.div_le_self v 2) hv
      have hmod : v % 2 ≤ 1 := by omega
      rw [Nat.succ_mul]; omega
  have hL := hloop (σ rIdx) (σ rVal) hValB
  let q := σ rVal / 2 ^ σ rIdx
  let ρ4 := setR (setR σ cwQ2 q) cwQ5 0
  have hhal2 := halve_spec (w := w) cwQ2 cwQ3 rOut (by decide) (Ne.symm hO2) (Ne.symm hO3) ρ4 p
    (by simp (disch := decide) only [ρ4, setR_other, hQ3])
    (by simp [ρ4, setR_other _ _ hO5, setR_other _ _ hO2, hOut0])
  have hρ42 : ρ4 cwQ2 = q := by simp (disch := decide) only [ρ4, setR_other, setR_same]
  rw [hρ42] at hhal2
  let ρ5 := setR (setR (setR ρ4 cwQ2 0) cwQ3 (q / 2)) rOut (q % 2)
  have hcl2 := clear_spec (w := w) cwQ3 ρ5 p
  have hρ53 : ρ5 cwQ3 = q / 2 := by simp [ρ5, setR_other _ _ (Ne.symm hO3), setR_same]
  rw [hρ53] at hcl2
  have hBit : q % 2 = (if (σ rVal).testBit (σ rIdx) then 1 else 0) := by
    simp only [q, Nat.testBit, Nat.shiftRight_eq_div_pow]
    rw [Nat.and_comm, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (σ rVal / 2 ^ σ rIdx) with h0 | h1
    · simp [h0]
    · simp [h1]
  have hFin : setR ρ5 cwQ3 0 = setR σ rOut (if (σ rVal).testBit (σ rIdx) then 1 else 0) := by
    rw [← hBit]; funext u
    by_cases h3 : u = cwQ3; · subst h3; simp [setR_same, setR_other _ _ (Ne.symm hO3), hQ3]
    by_cases hO : u = rOut; · subst hO; simp [ρ5, setR_other _ _ h3, setR_same]
    by_cases h2 : u = cwQ2; · subst h2; simp [ρ5, setR_other _ _ h3, setR_other _ _ hO, setR_same, hQ2]
    by_cases h5 : u = cwQ5; · subst h5; simp [ρ5, ρ4, setR_other _ _ h3, setR_other _ _ hO, setR_other _ _ h2, setR_same, hQ5]
    simp [ρ5, ρ4, setR_other _ _ h3, setR_other _ _ hO, setR_other _ _ h2, setR_other _ _ h5]
  rw [hFin] at hcl2
  refine ((hs1.seq (hs2.seq (hL.seq (hhal2.seq hcl2)))).mono ?_).out (by simp)
  have hqB : q ≤ B := Nat.le_trans (Nat.div_le_self _ _) hValB
  have hq2B : q / 2 ≤ B := Nat.le_trans (Nat.div_le_self _ _) hqB
  have hmul : σ rIdx * (30 * B + 20) ≤ B * (30 * B + 20) := Nat.mul_le_mul_right _ hIdxB
  have hcb620 : cb B 620 2 = 620 * ((B + 1) * (B + 1)) := by unfold cb; rw [Nat.pow_two]
  have hcb2000 : cb B 2000 2 = 2000 * ((B + 1) * (B + 1)) := by unfold cb; rw [Nat.pow_two]
  have hsq : B * (30 * B + 20) ≤ 30 * ((B + 1) * (B + 1)) := by
    have h1 : (B + 1) * (B + 1) = B * B + 2 * B + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
    have h2 : B * (30 * B + 20) = 30 * (B * B) + 20 * B := by
      rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm B 30, Nat.mul_assoc, Nat.mul_comm B 20]
    rw [h1, h2]; omega
  have hlin : B + 1 ≤ (B + 1) * (B + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos B)
  omega

/-- Emit `copyRegG (ρ cwB) (ρ rSrc) (ρ rDst)` using `cwQ2, cwQ3` (start & end at 0). -/
def cwEmitCopyReg (rSrc rDst : Rg) : Stmt NR :=
  loopE cwQ2 cwQ3 (.reg cwB)
    (copyM (.add (.reg rSrc) (.reg cwQ2)) (.add (.reg rDst) (.reg cwQ2)))

theorem cwEmitCopyReg_spec {w : List OutSym} (B : Nat) (rSrc rDst : Rg)
    (hS : rSrc ∉ scratch) (hD : rDst ∉ scratch)
    (hS2 : rSrc ≠ cwQ2) (hS3 : rSrc ≠ cwQ3) (hD2 : rDst ≠ cwQ2) (hD3 : rDst ≠ cwQ3)
    (σ : Regs NR) (p : Nat) (hc : Clean σ)
    (hQ2 : σ cwQ2 = 0) (hQ3 : σ cwQ3 = 0)
    (hBB : σ cwB ≤ B)
    (hbd : 2 * (σ rSrc + σ cwB) + (σ rDst + σ cwB) + σ rW + 3 ≤ B) :
    Runs w (cwEmitCopyReg rSrc rDst) σ p σ p (cb B 6200 3)
      (E (σ rW) (copyRegG (σ cwB) (σ rSrc) (σ rDst))) := by
  have hL := loopE_spec (w := w) B cwQ2 cwQ3 (by decide) (by decide) (by decide)
    (.reg cwB) (by decide)
    (copyM (.add (.reg rSrc) (.reg cwQ2)) (.add (.reg rDst) (.reg cwQ2)))
    σ p hc hQ2 hQ3 (by simp [Ex.AllLe, hBB]) 6000 2 (by decide)
    (fun j => E (σ rW) (copyG (σ rSrc + j) (σ rDst + j)))
    (fun j hj => by
      simp only [Ex.eval] at hj
      let ρ := setR (setR σ cwQ2 j) cwQ3 (σ cwB - j)
      have hcρ : Clean ρ := (hc.setR cwQ2 (by decide) j).setR cwQ3 (by decide) (σ cwB - j)
      have hρW : ρ rW = σ rW := by simp (disch := decide) only [ρ, setR_other]
      have hρS : ρ rSrc = σ rSrc := by simp [ρ, setR_other _ _ hS3, setR_other _ _ hS2]
      have hρD : ρ rDst = σ rDst := by simp [ρ, setR_other _ _ hD3, setR_other _ _ hD2]
      have hρ2 : ρ cwQ2 = j := by simp (disch := decide) only [ρ, setR_other, setR_same]
      have hm := copyM_spec (w := w) B (.add (.reg rSrc) (.reg cwQ2)) (.add (.reg rDst) (.reg cwQ2))
        (small_add_reg rSrc cwQ2 hS (by decide)) (small_add_reg rDst cwQ2 hD (by decide)) ρ p hcρ
        (by simp [Ex.AllLe, Ex.eval, hρS, hρ2]; omega)
        (by simp [Ex.AllLe, Ex.eval, hρD, hρ2]; omega)
        (by simp [Ex.eval, hρS, hρD, hρ2, hρW]; omega)
      simpa [Ex.eval, hρS, hρD, hρ2, hρW] using hm)
  refine (hL.mono (cb_c (by decide))).out ?_
  simp only [Ex.eval, copyRegG, E_flatMap]

/-- Emit `andRegG (ρ cwB) (ρ rCond) (ρ rSrc) (ρ rDst)` using `cwQ2, cwQ3` (start & end at 0). -/
def cwEmitAndReg (rCond rSrc rDst : Rg) : Stmt NR :=
  loopE cwQ2 cwQ3 (.reg cwB)
    (andM (.reg rCond) (.add (.reg rSrc) (.reg cwQ2)) (.add (.reg rDst) (.reg cwQ2)))

theorem cwEmitAndReg_spec {w : List OutSym} (B : Nat) (rCond rSrc rDst : Rg)
    (hC : rCond ∉ scratch) (hS : rSrc ∉ scratch) (hD : rDst ∉ scratch)
    (hC2 : rCond ≠ cwQ2) (hC3 : rCond ≠ cwQ3)
    (hS2 : rSrc ≠ cwQ2) (hS3 : rSrc ≠ cwQ3)
    (hD2 : rDst ≠ cwQ2) (hD3 : rDst ≠ cwQ3)
    (σ : Regs NR) (p : Nat) (hc : Clean σ)
    (hQ2 : σ cwQ2 = 0) (hQ3 : σ cwQ3 = 0)
    (hBB : σ cwB ≤ B)
    (hbd : σ rCond + (σ rSrc + σ cwB) + (σ rDst + σ cwB) + σ rW + 3 ≤ B) :
    Runs w (cwEmitAndReg rCond rSrc rDst) σ p σ p (cb B 6200 3)
      (E (σ rW) (andRegG (σ cwB) (σ rCond) (σ rSrc) (σ rDst))) := by
  have hL := loopE_spec (w := w) B cwQ2 cwQ3 (by decide) (by decide) (by decide)
    (.reg cwB) (by decide)
    (andM (.reg rCond) (.add (.reg rSrc) (.reg cwQ2)) (.add (.reg rDst) (.reg cwQ2)))
    σ p hc hQ2 hQ3 (by simp [Ex.AllLe, hBB]) 6000 2 (by decide)
    (fun j => E (σ rW) (andG (σ rCond) (σ rSrc + j) (σ rDst + j)))
    (fun j hj => by
      simp only [Ex.eval] at hj
      let ρ := setR (setR σ cwQ2 j) cwQ3 (σ cwB - j)
      have hcρ : Clean ρ := (hc.setR cwQ2 (by decide) j).setR cwQ3 (by decide) (σ cwB - j)
      have hρW : ρ rW = σ rW := by simp (disch := decide) only [ρ, setR_other]
      have hρC : ρ rCond = σ rCond := by simp [ρ, setR_other _ _ hC3, setR_other _ _ hC2]
      have hρS : ρ rSrc = σ rSrc := by simp [ρ, setR_other _ _ hS3, setR_other _ _ hS2]
      have hρD : ρ rDst = σ rDst := by simp [ρ, setR_other _ _ hD3, setR_other _ _ hD2]
      have hρ2 : ρ cwQ2 = j := by simp (disch := decide) only [ρ, setR_other, setR_same]
      have hm := andM_spec (w := w) B (.reg rCond) (.add (.reg rSrc) (.reg cwQ2)) (.add (.reg rDst) (.reg cwQ2))
        (small_reg rCond hC) (small_add_reg rSrc cwQ2 hS (by decide)) (small_add_reg rDst cwQ2 hD (by decide))
        ρ p hcρ
        (by simp [Ex.AllLe, hρC]; omega)
        (by simp [Ex.AllLe, Ex.eval, hρS, hρ2]; omega)
        (by simp [Ex.AllLe, Ex.eval, hρD, hρ2]; omega)
        (by simp [Ex.eval, hρC, hρS, hρD, hρ2, hρW]; omega)
      simpa [Ex.eval, hρC, hρS, hρD, hρ2, hρW] using hm)
  refine (hL.mono (cb_c (by decide))).out ?_
  simp only [Ex.eval, andRegG, E_flatMap]

/-- One full-adder bit cell emitted with `cwQ4 = carryBase + 4 * j` already set. -/
def cwEmitFullAdderBit (rSub rX rY rOut : Rg) : Stmt NR :=
  let eX : Ex NR := .add (.reg rX) (.reg cwQ2)
  let eY : Ex NR := .add (.reg rY) (.reg cwQ2)
  let eO : Ex NR := .add (.reg rOut) (.reg cwQ2)
  let eC0 : Ex NR := .reg cwQ4
  let eC1 : Ex NR := .add (.reg cwQ4) (.const 1)
  let eC2 : Ex NR := .add (.reg cwQ4) (.const 2)
  let eC3 : Ex NR := .add (.reg cwQ4) (.const 3)
  let eC4 : Ex NR := .add (.reg cwQ4) (.const 4)
  .seq (copyM eY eC1)
    (.seq (ifE (.reg rSub) .skip (notM eC1))
      (.seq (copyM eX eO)
        (.seq (copyM eC1 eO)
          (.seq (copyM eC0 eO)
            (.seq (copyM eX eC2)
              (.seq (copyM eC1 eC2)
                (.seq (andM eX eC1 eC3)
                  (.seq (copyM eC3 eC4) (andM eC2 eC0 eC4)))))))))

theorem cwEmitFullAdderBit_spec {w : List OutSym} (B : Nat) (rSub rX rY rOut : Rg)
    (hSub : rSub ∉ scratch) (hX : rX ∉ scratch) (hY : rY ∉ scratch) (hO : rOut ∉ scratch)
    (ρ : Regs NR) (p : Nat) (hc : Clean ρ)
    (hSubB : ρ rSub ≤ B)
    (hbd : 3 * (ρ rX + ρ rY + ρ rOut + ρ cwQ2 + ρ cwQ4 + 10) + ρ rW + 10 ≤ B) :
    Runs w (cwEmitFullAdderBit rSub rX rY rOut) ρ p ρ p (cb B 60000 2)
      (E (ρ rW) (fullAdderBitG (decide (ρ rSub ≠ 0))
        (ρ rX + ρ cwQ2) (ρ rY + ρ cwQ2) (ρ rOut + ρ cwQ2)
        (ρ cwQ4) (ρ cwQ4 + 1) (ρ cwQ4 + 2) (ρ cwQ4 + 3) (ρ cwQ4 + 4))) := by
  have smX := small_add_reg rX cwQ2 hX (by decide)
  have smY := small_add_reg rY cwQ2 hY (by decide)
  have smO := small_add_reg rOut cwQ2 hO (by decide)
  have smC0 := small_reg cwQ4 (by decide)
  have smC1 := small_add_const cwQ4 (by decide) 1 (by decide)
  have smC2 := small_add_const cwQ4 (by decide) 2 (by decide)
  have smC3 := small_add_const cwQ4 (by decide) 3 (by decide)
  have smC4 := small_add_const cwQ4 (by decide) 4 (by decide)
  have g1 := copyM_spec (w := w) B _ _ smY smC1 ρ p hc
    (by simp [Ex.AllLe, Ex.eval]; omega) (by simp [Ex.AllLe, Ex.eval]; omega) (by simp [Ex.eval]; omega)
  have g2 : Runs w (ifE (.reg rSub) .skip (notM (.add (.reg cwQ4) (.const 1)))) ρ p ρ p (cb B 3500 2)
      (E (ρ rW) (if decide (ρ rSub ≠ 0) then notG (ρ cwQ4 + 1) else [])) := by
    have hif := ifE_spec (w := w) B (.reg rSub) .skip (notM (.add (.reg cwQ4) (.const 1))) ρ ρ p p
      (cb B 3000 2) (E (ρ rW) (if decide (ρ rSub ≠ 0) then notG (ρ cwQ4 + 1) else []))
      (hc rCF (by decide)) hc.tz (fun u hu => by simp [Ex.regs] at hu; subst hu; exact not_mem_cf_tmps hSub)
      (by simp [Ex.need]) (by simp [Ex.AllLe, hSubB])
      (fun hz => by
        simp only [Ex.eval] at hz
        simp only [hz, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, E_nil]
        exact (Runs.skip ρ p).mono (Nat.zero_le _))
      (fun hnz => by
        simp only [Ex.eval] at hnz
        simp only [hnz, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
        simpa [Ex.eval] using notM_spec (w := w) B _ smC1 ρ p hc
          (by simp [Ex.AllLe, Ex.eval]; omega) (by simp [Ex.eval]; omega))
    refine hif.mono ?_
    have h1 : cb B (Ex.reg rSub).cc (Ex.reg rSub).dd ≤ cb B 20 2 :=
      Nat.le_trans (cb_c (by simp [Ex.cc])) (cb_d (by simp [Ex.dd]))
    have h2 : 6 * B + 6 ≤ cb B 12 2 := Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (cb_d (by decide))
    unfold cb at *; omega
  have g3 := copyM_spec (w := w) B _ _ smX smO ρ p hc
    (by simp [Ex.AllLe, Ex.eval]; omega) (by simp [Ex.AllLe, Ex.eval]; omega) (by simp [Ex.eval]; omega)
  have g4 := copyM_spec (w := w) B _ _ smC1 smO ρ p hc
    (by simp [Ex.AllLe, Ex.eval]; omega) (by simp [Ex.AllLe, Ex.eval]; omega) (by simp [Ex.eval]; omega)
  have g5 := copyM_spec (w := w) B _ _ smC0 smO ρ p hc
    (by simp [Ex.AllLe]; omega) (by simp [Ex.AllLe, Ex.eval]; omega) (by simp [Ex.eval]; omega)
  have g6 := copyM_spec (w := w) B _ _ smX smC2 ρ p hc
    (by simp [Ex.AllLe, Ex.eval]; omega) (by simp [Ex.AllLe, Ex.eval]; omega) (by simp [Ex.eval]; omega)
  have g7 := copyM_spec (w := w) B _ _ smC1 smC2 ρ p hc
    (by simp [Ex.AllLe, Ex.eval]; omega) (by simp [Ex.AllLe, Ex.eval]; omega) (by simp [Ex.eval]; omega)
  have g8 := andM_spec (w := w) B _ _ _ smX smC1 smC3 ρ p hc
    (by simp [Ex.AllLe, Ex.eval]; omega) (by simp [Ex.AllLe, Ex.eval]; omega)
    (by simp [Ex.AllLe, Ex.eval]; omega) (by simp [Ex.eval]; omega)
  have g9 := copyM_spec (w := w) B _ _ smC3 smC4 ρ p hc
    (by simp [Ex.AllLe, Ex.eval]; omega) (by simp [Ex.AllLe, Ex.eval]; omega) (by simp [Ex.eval]; omega)
  have g10 := andM_spec (w := w) B _ _ _ smC2 smC0 smC4 ρ p hc
    (by simp [Ex.AllLe, Ex.eval]; omega) (by simp [Ex.AllLe]; omega)
    (by simp [Ex.AllLe, Ex.eval]; omega) (by simp [Ex.eval]; omega)
  refine ((g1.seq (g2.seq (g3.seq (g4.seq (g5.seq (g6.seq (g7.seq (g8.seq (g9.seq g10))))))))).mono ?_).out ?_
  · unfold cb; omega
  · simp only [Ex.eval, fullAdderBitG, E_append, List.append_assoc]

/-- Emit `addSubG (ρ cwB) (ρ rSub ≠ 0) (ρ rX) (ρ rY) (ρ rOut) (ρ rCar)` using `cwQ2, cwQ3, cwQ4`. -/
def cwEmitAddSub (rSub rX rY rOut rCar : Rg) : Stmt NR :=
  .seq (ifE (.reg rSub) .skip (notM (.reg rCar)))
    (loopE cwQ2 cwQ3 (.reg cwB)
      (.seq (setE cwQ4 (.add (.reg rCar) (.mul (.const 4) (.reg cwQ2))))
        (.seq (cwEmitFullAdderBit rSub rX rY rOut) (clear cwQ4))))

theorem cwEmitAddSub_spec {w : List OutSym} (B : Nat) (rSub rX rY rOut rCar : Rg)
    (hSub : rSub ∉ scratch) (hX : rX ∉ scratch) (hY : rY ∉ scratch)
    (hO : rOut ∉ scratch) (hCar : rCar ∉ scratch)
    (hSubQ : rSub ≠ cwQ2 ∧ rSub ≠ cwQ3 ∧ rSub ≠ cwQ4)
    (hXQ : rX ≠ cwQ2 ∧ rX ≠ cwQ3 ∧ rX ≠ cwQ4)
    (hYQ : rY ≠ cwQ2 ∧ rY ≠ cwQ3 ∧ rY ≠ cwQ4)
    (hOQ : rOut ≠ cwQ2 ∧ rOut ≠ cwQ3 ∧ rOut ≠ cwQ4)
    (hCarQ : rCar ≠ cwQ2 ∧ rCar ≠ cwQ3 ∧ rCar ≠ cwQ4)
    (σ : Regs NR) (p : Nat) (hc : Clean σ)
    (hQ2 : σ cwQ2 = 0) (hQ3 : σ cwQ3 = 0) (hQ4 : σ cwQ4 = 0)
    (hSubB : σ rSub ≤ B) (hBB : σ cwB ≤ B)
    (hbd : 3 * (σ rX + σ rY + σ rOut + σ rCar + 5 * σ cwB + 10) + σ rW + 10 ≤ B) :
    Runs w (cwEmitAddSub rSub rX rY rOut rCar) σ p σ p (cb B 65000 3)
      (E (σ rW) (addSubG (σ cwB) (decide (σ rSub ≠ 0)) (σ rX) (σ rY) (σ rOut) (σ rCar))) := by
  have hGoodCar : Good (.add (.reg rCar) (.mul (.const 4) (.reg cwQ2))) :=
    ⟨fun u hu => by simp [Ex.regs] at hu; rcases hu with rfl | rfl; exact hCar; decide,
     by simp [Ex.need]⟩
  have hPre : Runs w (ifE (.reg rSub) .skip (notM (.reg rCar))) σ p σ p (cb B 3500 2)
      (E (σ rW) (if decide (σ rSub ≠ 0) then notG (σ rCar) else [])) := by
    have hif := ifE_spec (w := w) B (.reg rSub) .skip (notM (.reg rCar)) σ σ p p (cb B 3000 2)
      (E (σ rW) (if decide (σ rSub ≠ 0) then notG (σ rCar) else []))
      (hc rCF (by decide)) hc.tz (fun u hu => by simp [Ex.regs] at hu; subst hu; exact not_mem_cf_tmps hSub)
      (by simp [Ex.need]) (by simp [Ex.AllLe, hSubB])
      (fun hz => by
        simp only [Ex.eval] at hz
        simp only [hz, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, E_nil]
        exact (Runs.skip σ p).mono (Nat.zero_le _))
      (fun hnz => by
        simp only [Ex.eval] at hnz
        simp only [hnz, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
        exact notM_spec B (.reg rCar) (small_reg rCar hCar) σ p hc
          (by simp [Ex.AllLe]; omega) (by simp [Ex.eval]; omega))
    refine hif.mono ?_
    have h1 : cb B (Ex.reg rSub).cc (Ex.reg rSub).dd ≤ cb B 20 2 :=
      Nat.le_trans (cb_c (by simp [Ex.cc])) (cb_d (by simp [Ex.dd]))
    have h2 : 6 * B + 6 ≤ cb B 12 2 := Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (cb_d (by decide))
    unfold cb at *; omega
  have hLoop := loopE_spec (w := w) B cwQ2 cwQ3 (by decide) (by decide) (by decide)
    (.reg cwB) (by decide) _ σ p hc hQ2 hQ3 (by simp [Ex.AllLe, hBB]) 61000 2 (by decide)
    (fun j => E (σ rW) (fullAdderBitG (decide (σ rSub ≠ 0)) (σ rX + j) (σ rY + j) (σ rOut + j)
      (σ rCar + 4 * j) (σ rCar + 4 * j + 1) (σ rCar + 4 * j + 2)
      (σ rCar + 4 * j + 3) (σ rCar + 4 * (j + 1))))
    (fun j hj => by
      simp only [Ex.eval] at hj
      let ρ := setR (setR σ cwQ2 j) cwQ3 (σ cwB - j)
      have hcρ : Clean ρ := (hc.setR cwQ2 (by decide) j).setR cwQ3 (by decide) (σ cwB - j)
      have hρW : ρ rW = σ rW := by simp (disch := decide) only [ρ, setR_other]
      have hρSub : ρ rSub = σ rSub := by simp [ρ, setR_other _ _ hSubQ.2.1, setR_other _ _ hSubQ.1]
      have hρX : ρ rX = σ rX := by simp [ρ, setR_other _ _ hXQ.2.1, setR_other _ _ hXQ.1]
      have hρY : ρ rY = σ rY := by simp [ρ, setR_other _ _ hYQ.2.1, setR_other _ _ hYQ.1]
      have hρO : ρ rOut = σ rOut := by simp [ρ, setR_other _ _ hOQ.2.1, setR_other _ _ hOQ.1]
      have hρCar : ρ rCar = σ rCar := by simp [ρ, setR_other _ _ hCarQ.2.1, setR_other _ _ hCarQ.1]
      have hρ2 : ρ cwQ2 = j := by simp (disch := decide) only [ρ, setR_other, setR_same]
      have hρ4 : ρ cwQ4 = 0 := by simp (disch := decide) only [ρ, setR_other, hQ4]
      let cJ := σ rCar + 4 * j
      have hset := setE_to (w := w) B cwQ4 (by decide) (.add (.reg rCar) (.mul (.const 4) (.reg cwQ2)))
        hGoodCar ρ p hcρ
        (by simp [Ex.AllLe, Ex.eval, hρCar, hρ2]; omega) hρ4 cJ
        (by simp [Ex.eval, hρCar, hρ2, cJ]) (by simp [Ex.cc, Ex.dd])
      let ρ1 := setR ρ cwQ4 cJ
      have hc1 : Clean ρ1 := hcρ.setR cwQ4 (by decide) cJ
      have h1W : ρ1 rW = σ rW := by simp (disch := decide) only [ρ1, setR_other, hρW]
      have h1Sub : ρ1 rSub = σ rSub := by simp [ρ1, setR_other _ _ hSubQ.2.2, hρSub]
      have h1X : ρ1 rX = σ rX := by simp [ρ1, setR_other _ _ hXQ.2.2, hρX]
      have h1Y : ρ1 rY = σ rY := by simp [ρ1, setR_other _ _ hYQ.2.2, hρY]
      have h1O : ρ1 rOut = σ rOut := by simp [ρ1, setR_other _ _ hOQ.2.2, hρO]
      have h12 : ρ1 cwQ2 = j := by simp (disch := decide) only [ρ1, setR_other, hρ2]
      have h14 : ρ1 cwQ4 = cJ := by simp [ρ1, setR_same]
      have hfa := cwEmitFullAdderBit_spec (w := w) B rSub rX rY rOut hSub hX hY hO ρ1 p hc1
        (by rw [h1Sub]; exact hSubB) (by rw [h1X, h1Y, h1O, h12, h14, h1W]; dsimp [cJ]; omega)
      have hcl := clear_spec (w := w) cwQ4 ρ1 p
      rw [h14] at hcl
      have hRestore : setR ρ1 cwQ4 0 = ρ := by
        funext u; by_cases h : u = cwQ4
        · subst h; simp [setR_same, hρ4]
        · simp [ρ1, setR_other _ _ h]
      rw [hRestore] at hcl
      refine ((hset.seq (hfa.seq hcl)).mono ?_).out ?_
      · have hclB : 6 * cJ + 2 ≤ cb B 10 2 := Nat.le_trans (cb_lin (B := B) 6 2 (by omega)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
        unfold cb at *; omega
      · simp only [List.nil_append, List.append_nil, h1W, h1Sub, h1X, h1Y, h1O, h12, h14]
        have h4 : cJ + 4 = σ rCar + 4 * (j + 1) := by dsimp [cJ]; omega
        rw [h4])
  refine ((hPre.seq hLoop).mono ?_).out ?_
  · have h1 : cb B 3500 2 ≤ cb B 3500 3 := cb_d (by omega)
    have h2 : cb B (61000 + (Ex.reg cwB).cc + 40) (2 + 1) ≤ cb B 61100 3 := cb_c (by simp [Ex.cc])
    unfold cb at *; omega
  · simp only [Ex.eval, addSubG, E_append, E_flatMap]


/-! ### Tape-Scanning Subroutines: `cwSkipHdr`, `cwScanWire`, `cwFetchGate` -/

def cwDiff (a b : Rg) : Ex NR := .add (.sub (.reg a) (.reg b)) (.sub (.reg b) (.reg a))

private theorem cwDiff_good (a b : Rg) (ha : a ∉ scratch) (hb : b ∉ scratch) :
    Good (cwDiff a b) :=
  ⟨fun u hu => by simp [cwDiff, Ex.regs] at hu; rcases hu with (rfl | rfl) | (rfl | rfl) <;> assumption,
   by simp [cwDiff, Ex.need]⟩

private theorem cwDiff_eval (a b : Rg) (ρ : Regs NR) :
    (cwDiff a b).eval ρ = 0 ↔ ρ a = ρ b := by
  simp only [cwDiff, Ex.eval]; omega

/-- Skip the 2-field quantum circuit header (`ancillas` and `output`) from tape position 0. -/
def cwSkipHdr : Stmt NR :=
  .seq (readN cwQ1) (.seq (clear cwQ1) (.seq (readN cwQ1) (clear cwQ1)))

theorem cwSkipHdr_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (σ : Regs NR) (hc : Clean σ) (hQ1 : σ cwQ1 = 0)
    (hB : c.ancillas + c.output.val + 10 ≤ B) :
    Runs (encodeQuantumCircuit c) cwSkipHdr σ 0 σ (encodeHeader c.ancillas c.output.val).length
      (cb B 750 2) [] := by
  have hw : encodeQuantumCircuit c =
      encodeNat c.ancillas ++ .sep :: (encodeNat c.output.val ++ .sep :: encodeQuantumGates c.gates) := by
    simp [encodeQuantumCircuit, encodeHeader, List.append_assoc]
  have h1 := readN_spec (w := encodeQuantumCircuit c) B cwQ1 (by decide) σ hc hQ1 []
    (encodeNat c.output.val ++ OutSym.sep :: encodeQuantumGates c.gates) c.ancillas
    (by simp [hw]) (by omega)
  have hp1 : ([] : List OutSym).length + (encodeNat c.ancillas).length + 1 =
      (encodeNat c.ancillas ++ [OutSym.sep]).length := by simp
  rw [hp1] at h1
  have h2 := clear_spec (w := encodeQuantumCircuit c) cwQ1 (setR σ cwQ1 c.ancillas)
    (encodeNat c.ancillas ++ [OutSym.sep]).length
  rw [setR_same, setR_setR, setR_of_eq _ _ _ hQ1] at h2
  have h3 := readN_spec (w := encodeQuantumCircuit c) B cwQ1 (by decide) σ hc hQ1
    (encodeNat c.ancillas ++ [OutSym.sep]) (encodeQuantumGates c.gates) c.output.val
    (by simp [hw, List.append_assoc]) (by omega)
  have hp2 : (encodeNat c.ancillas ++ [OutSym.sep]).length + (encodeNat c.output.val).length + 1 =
      (encodeHeader c.ancillas c.output.val).length := by
    simp [encodeHeader]; omega
  rw [hp2] at h3
  have h4 := clear_spec (w := encodeQuantumCircuit c) cwQ1 (setR σ cwQ1 c.output.val)
    (encodeHeader c.ancillas c.output.val).length
  rw [setR_same, setR_setR, setR_of_eq _ _ _ hQ1] at h4
  refine ((h1.seq (h2.seq (h3.seq h4))).mono ?_).out (by simp)
  have hca : 6 * c.ancillas + 2 ≤ cb B 10 2 :=
    Nat.le_trans (cb_lin (B := B) 6 2 (by omega)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
  have hco : 6 * c.output.val + 2 ≤ cb B 10 2 :=
    Nat.le_trans (cb_lin (B := B) 6 2 (by omega)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
  unfold cb at *; omega

/-- Action when the current gate at index `cwQ4` touches wire `rU`:
    increments `cwQ1` if `cwQ4 < rT`, `cwQ2` if `cwQ4 = rT`, `cwQ3` if `cwQ4 ≥ rT`. -/
def cwTouchAct (rT : Rg) : Stmt NR :=
  .seq (ifE (.sub (.reg rT) (.reg cwQ4)) (.inc cwQ3) (.inc cwQ1))
    (ifE (cwDiff cwQ4 rT) (.inc cwQ2) .skip)

/-- Scan `c.gates` once from `rewind`, counting touches of wire `rU` relative to cut `rT`
    into `(cwQ1, cwQ2, cwQ3)` (which must start at 0), using `cwQ4` (starts & ends at 0). -/
def cwScanWire (rT rU : Rg) : Stmt NR :=
  let act := cwTouchAct rT
  .seq .rewind
    (.seq cwSkipHdr
      (.seq
        (scan
          (.seq (ifE (cwDiff rU rG3) act .skip) (.inc cwQ4))
          (.seq (ifE (cwDiff rU rG1) act (ifE (cwDiff rU rG3) act .skip)) (.inc cwQ4))
          (.seq (ifE (cwDiff rU rG1) act (ifE (cwDiff rU rG2) act (ifE (cwDiff rU rG3) act .skip))) (.inc cwQ4))
          (.seq (ifE (cwDiff rU rG3) act .skip) (.inc cwQ4)))
        (clear cwQ4)))

private def nxTouch {m : Nat} (t : Nat) (u : Fin m) (g : QGate m)
    (st : Nat × Nat × Nat × Nat) : Nat × Nat × Nat × Nat :=
  let (k, b, a, f) := st
  if gateTouches u g then
    (k + 1, if k < t then b + 1 else b, if k = t then a + 1 else a, if t ≤ k then f + 1 else f)
  else (k + 1, b, a, f)

private theorem scanFold_nxTouch {m : Nat} (t : Nat) (u : Fin m) :
    ∀ (gs : List (QGate m)) (k b a f : Nat),
      let r := scanFold (nxTouch t u) gs (k, b, a, f)
      r.1 = k + gs.length ∧
      (r.2.1 > 0 ↔ b > 0 ∨ gatesTouch u (gs.take (t - k)) = true) ∧
      (r.2.2.1 > 0 ↔ a > 0 ∨ (k ≤ t ∧ match gs[t - k]? with | some g => gateTouches u g = true | none => False)) ∧
      (r.2.2.2 > 0 ↔ f > 0 ∨ gatesTouch u (gs.drop (t - k)) = true) ∧
      r.2.1 ≤ b + gs.length ∧ r.2.2.1 ≤ a + gs.length ∧ r.2.2.2 ≤ f + gs.length := by
  intro gs; induction gs with
  | nil =>
    intro k b a f
    simp [scanFold, gatesTouch_nil]
  | cons g rest ih =>
    intro k b a f
    simp only [scanFold, List.length_cons]
    have hstep := ih (k + 1)
      (if gateTouches u g then (if k < t then b + 1 else b) else b)
      (if gateTouches u g then (if k = t then a + 1 else a) else a)
      (if gateTouches u g then (if t ≤ k then f + 1 else f) else f)
    have hnx : nxTouch t u g (k, b, a, f) =
        (k + 1,
         if gateTouches u g then (if k < t then b + 1 else b) else b,
         if gateTouches u g then (if k = t then a + 1 else a) else a,
         if gateTouches u g then (if t ≤ k then f + 1 else f) else f) := by
      unfold nxTouch; cases gateTouches u g <;> rfl
    rw [hnx]
    rcases hstep with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h2]
      by_cases hkt : k < t
      · have hsub : t - k = (t - (k + 1)) + 1 := by omega
        rw [hsub, List.take_succ_cons, gatesTouch_cons]
        cases hgt : gateTouches u g <;> simp [hkt]
      · have hsub0 : t - k = 0 := by omega
        have hsub1 : t - (k + 1) = 0 := by omega
        rw [hsub0, hsub1]; simp [hkt, gatesTouch]
    · rw [h3]
      by_cases hkt : k < t
      · have hsub : t - k = (t - (k + 1)) + 1 := by omega
        have hne : k ≠ t := by omega
        have hle1 : k + 1 ≤ t := by omega
        have hle0 : k ≤ t := by omega
        rw [hsub, List.getElem?_cons_succ]
        cases gateTouches u g <;> simp [hne, hle1, hle0]
      · by_cases heq : k = t
        · subst heq
          have hsub0 : k - k = 0 := Nat.sub_self k
          rw [hsub0, List.getElem?_cons_zero]
          have hnot : ¬(k + 1 ≤ k) := by omega
          cases hgt : CutwidthCore.gateTouches u g
          · simp [hnot, hgt]
          · simp [hnot, hgt]
        · have hnot0 : ¬(k ≤ t) := by omega
          have hnot1 : ¬(k + 1 ≤ t) := by omega
          cases gateTouches u g <;> simp [heq, hnot0, hnot1]
    · rw [h4]
      by_cases hkt : k < t
      · have hsub : t - k = (t - (k + 1)) + 1 := by omega
        have hnot : ¬(t ≤ k) := by omega
        rw [hsub, List.drop_succ_cons]
        cases gateTouches u g <;> simp [hnot]
      · have hsub0 : t - k = 0 := by omega
        have hsub1 : t - (k + 1) = 0 := by omega
        have hle : t ≤ k := by omega
        rw [hsub0, hsub1, List.drop_zero, List.drop_zero, gatesTouch_cons]
        cases gateTouches u g <;> simp [hle]
    · cases hgt : CutwidthCore.gateTouches u g
      · simp only [hgt, Bool.false_eq_true, ↓reduceIte] at h5 ⊢; omega
      · simp only [hgt, ↓reduceIte] at h5 ⊢; by_cases hlt : k < t <;> simp only [hlt, ↓reduceIte] at h5 ⊢ <;> omega
    · cases hgt : CutwidthCore.gateTouches u g
      · simp only [hgt, Bool.false_eq_true, ↓reduceIte] at h6 ⊢; omega
      · simp only [hgt, ↓reduceIte] at h6 ⊢; by_cases heq : k = t <;> simp only [heq, ↓reduceIte] at h6 ⊢ <;> omega
    · cases hgt : CutwidthCore.gateTouches u g
      · simp only [hgt, Bool.false_eq_true, ↓reduceIte] at h7 ⊢; omega
      · simp only [hgt, ↓reduceIte] at h7 ⊢; by_cases hge : t ≤ k <;> simp only [hge, ↓reduceIte] at h7 ⊢ <;> omega

private theorem cwTouchAct_spec {w : List OutSym} (B : Nat) (rT : Rg)
    (hT : rT ∉ scratch) (hT1 : rT ≠ cwQ1) (hT2 : rT ≠ cwQ2) (hT3 : rT ≠ cwQ3) (hT4 : rT ≠ cwQ4)
    (ρ : Regs NR) (p : Nat) (hc : Clean ρ)
    (hTB : ρ rT ≤ B) (hQ4B : ρ cwQ4 ≤ B) :
    Runs w (cwTouchAct rT) ρ p
      (setR (setR (setR ρ cwQ1 (if ρ cwQ4 < ρ rT then ρ cwQ1 + 1 else ρ cwQ1))
        cwQ2 (if ρ cwQ4 = ρ rT then ρ cwQ2 + 1 else ρ cwQ2))
        cwQ3 (if ρ rT ≤ ρ cwQ4 then ρ cwQ3 + 1 else ρ cwQ3)) p (cb B 250 2) [] := by
  have hSubGood : Good (.sub (.reg rT) (.reg cwQ4)) :=
    ⟨fun u hu => by simp [Ex.regs] at hu; rcases hu with rfl | rfl; exact hT; decide,
     by simp [Ex.need]⟩
  let ρ1 := if ρ cwQ4 < ρ rT then setR ρ cwQ1 (ρ cwQ1 + 1) else setR ρ cwQ3 (ρ cwQ3 + 1)
  have h1 : Runs w (ifE (.sub (.reg rT) (.reg cwQ4)) (.inc cwQ3) (.inc cwQ1)) ρ p ρ1 p (cb B 90 2) [] := by
    have hif := ifE_spec (w := w) B (.sub (.reg rT) (.reg cwQ4)) (.inc cwQ3) (.inc cwQ1) ρ ρ1 p p 1 []
      (hc rCF (by decide)) hc.tz (fun u hu => not_mem_cf_tmps (hSubGood.1 u hu))
      hSubGood.2 (by simp [Ex.AllLe, hTB, hQ4B])
      (fun hz => by
        simp only [Ex.eval] at hz
        have hlt : ¬(ρ cwQ4 < ρ rT) := by omega
        simp only [ρ1, hlt, ↓reduceIte]
        exact Runs.inc cwQ3 ρ p)
      (fun hnz => by
        simp only [Ex.eval] at hnz
        have hlt : ρ cwQ4 < ρ rT := by omega
        simp only [ρ1, hlt, ↓reduceIte]
        exact Runs.inc cwQ1 ρ p)
    refine hif.mono ?_
    have hcc : cb B (Ex.sub (.reg rT) (.reg cwQ4)).cc (Ex.sub (.reg rT) (.reg cwQ4)).dd ≤ cb B 60 2 :=
      Nat.le_trans (cb_c (by simp [Ex.cc])) (cb_d (by simp [Ex.dd]))
    have hlin : 6 * B + 6 + 1 ≤ cb B 15 2 :=
      Nat.le_trans (cb_lin (B := B) 6 7 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
    unfold cb at *; omega
  have hc1 : Clean ρ1 := by
    dsimp [ρ1]; split
    · exact hc.setR cwQ1 (by decide) _
    · exact hc.setR cwQ3 (by decide) _
  have h1T : ρ1 rT = ρ rT := by
    dsimp [ρ1]; split <;> simp [setR_other _ _ hT1, setR_other _ _ hT3]
  have h14 : ρ1 cwQ4 = ρ cwQ4 := by
    dsimp [ρ1]; split <;> simp (disch := decide) only [setR_other]
  let ρ2 := if ρ cwQ4 = ρ rT then setR ρ1 cwQ2 (ρ1 cwQ2 + 1) else ρ1
  have h2 : Runs w (ifE (cwDiff cwQ4 rT) (.inc cwQ2) .skip) ρ1 p ρ2 p (cb B 150 2) [] := by
    have hdg := cwDiff_good cwQ4 rT (by decide) hT
    have hif := ifE_spec (w := w) B (cwDiff cwQ4 rT) (.inc cwQ2) .skip ρ1 ρ2 p p 1 []
      (hc1 rCF (by decide)) hc1.tz (fun u hu => not_mem_cf_tmps (hdg.1 u hu))
      hdg.2 (by simp [cwDiff, Ex.AllLe, Ex.eval, h1T, h14]; omega)
      (fun hz => by
        rw [cwDiff_eval, h14, h1T] at hz
        simp only [ρ2, hz, ↓reduceIte]
        exact Runs.inc cwQ2 ρ1 p)
      (fun hnz => by
        have hne : ρ cwQ4 ≠ ρ rT := fun heq => hnz ((cwDiff_eval cwQ4 rT ρ1).mpr (by rw [h14, h1T, heq]))
        simp only [ρ2, hne, ↓reduceIte]
        exact (Runs.skip ρ1 p).mono (by omega))
    refine hif.mono ?_
    have hcc : cb B (cwDiff cwQ4 rT).cc (cwDiff cwQ4 rT).dd ≤ cb B 130 2 :=
      Nat.le_trans (cb_c (by simp [cwDiff, Ex.cc])) (cb_d (by simp [cwDiff, Ex.dd]))
    have hlin : 6 * B + 6 + 1 ≤ cb B 15 2 :=
      Nat.le_trans (cb_lin (B := B) 6 7 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
    unfold cb at *; omega
  have hEq : ρ2 = setR (setR (setR ρ cwQ1 (if ρ cwQ4 < ρ rT then ρ cwQ1 + 1 else ρ cwQ1))
      cwQ2 (if ρ cwQ4 = ρ rT then ρ cwQ2 + 1 else ρ cwQ2))
      cwQ3 (if ρ rT ≤ ρ cwQ4 then ρ cwQ3 + 1 else ρ cwQ3) := by
    funext u
    by_cases hlt : ρ cwQ4 < ρ rT
    · have hne : ρ cwQ4 ≠ ρ rT := by omega
      have hge : ¬(ρ rT ≤ ρ cwQ4) := by omega
      dsimp [ρ2, ρ1]; simp only [hlt, hne, hge, ↓reduceIte]
      by_cases h3 : u = cwQ3; · subst h3; simp (disch := decide) only [setR_same, setR_other]
      by_cases h2' : u = cwQ2; · subst h2'; simp (disch := decide) only [setR_same, setR_other]
      by_cases h1' : u = cwQ1; · subst h1'; simp (disch := decide) only [setR_same, setR_other]
      simp [setR_other _ _ h3, setR_other _ _ h2', setR_other _ _ h1']
    · have hge : ρ rT ≤ ρ cwQ4 := by omega
      by_cases heq : ρ cwQ4 = ρ rT
      · dsimp [ρ2, ρ1]; simp only [heq, Nat.lt_irrefl, Nat.le_refl, ↓reduceIte]
        by_cases h3 : u = cwQ3; · subst h3; simp (disch := decide) only [setR_same, setR_other]
        by_cases h2' : u = cwQ2; · subst h2'; simp (disch := decide) only [setR_same, setR_other]
        by_cases h1' : u = cwQ1; · subst h1'; simp (disch := decide) only [setR_same, setR_other]
        simp [setR_other _ _ h3, setR_other _ _ h2', setR_other _ _ h1']
      · dsimp [ρ2, ρ1]; simp only [hlt, heq, hge, ↓reduceIte]
        by_cases h3 : u = cwQ3; · subst h3; simp (disch := decide) only [setR_same]
        by_cases h2' : u = cwQ2; · subst h2'; simp (disch := decide) only [setR_same, setR_other]
        by_cases h1' : u = cwQ1; · subst h1'; simp (disch := decide) only [setR_same, setR_other]
        simp [setR_other _ _ h3, setR_other _ _ h2', setR_other _ _ h1']
  rw [hEq] at h2
  refine ((h1.seq h2).mono ?_).out (by simp)
  unfold cb; omega

theorem cwScanWire_spec {n : Nat} (c : QuantumCircuit n) (B : Nat) (rT rU : Rg)
    (hT : rT ∉ scratch) (hU : rU ∉ scratch)
    (hTQ : rT ≠ cwQ1 ∧ rT ≠ cwQ2 ∧ rT ≠ cwQ3 ∧ rT ≠ cwQ4 ∧ rT ≠ rFL ∧ rT ≠ rG1 ∧ rT ≠ rG2 ∧ rT ≠ rG3)
    (hUQ : rU ≠ cwQ1 ∧ rU ≠ cwQ2 ∧ rU ≠ cwQ3 ∧ rU ≠ cwQ4 ∧ rU ≠ rFL ∧ rU ≠ rG1 ∧ rU ≠ rG2 ∧ rU ≠ rG3)
    (σ : Regs NR) (p : Nat) (hc : Clean σ)
    (hScan0 : σ rFL = 0 ∧ σ rG1 = 0 ∧ σ rG2 = 0 ∧ σ rG3 = 0)
    (hQ0 : σ cwQ1 = 0 ∧ σ cwQ2 = 0 ∧ σ cwQ3 = 0 ∧ σ cwQ4 = 0)
    (hp : p ≤ B) (hu : σ rU < n + c.ancillas)
    (hB : 2 * (n + c.ancillas) + c.gates.length + σ rT + (encodeQuantumCircuit c).length + 20 ≤ B) :
    ∃ v1 v2 v3,
      (v1 > 0 ↔ gatesTouch ⟨σ rU, hu⟩ (c.gates.take (σ rT)) = true) ∧
      (v2 > 0 ↔ match c.gates[σ rT]? with | some g => gateTouches ⟨σ rU, hu⟩ g = true | none => False) ∧
      (v3 > 0 ↔ gatesTouch ⟨σ rU, hu⟩ (c.gates.drop (σ rT)) = true) ∧
      v1 ≤ c.gates.length ∧ v2 ≤ c.gates.length ∧ v3 ≤ c.gates.length ∧
      Runs (encodeQuantumCircuit c) (cwScanWire rT rU) σ p
        (setR (setR (setR σ cwQ1 v1) cwQ2 v2) cwQ3 v3) (encodeQuantumCircuit c).length
        (cb B 2500 3) [] := by
  let uFin : Fin (n + c.ancillas) := ⟨σ rU, hu⟩
  let St : Nat × Nat × Nat × Nat → Regs NR := fun st =>
    setR (setR (setR (setR σ cwQ4 st.1) cwQ1 st.2.1) cwQ2 st.2.2.1) cwQ3 st.2.2.2
  have hStC : ∀ st, Clean (St st) := fun st =>
    (((hc.setR cwQ4 (by decide) _).setR cwQ1 (by decide) _).setR cwQ2 (by decide) _).setR cwQ3 (by decide) _
  have hSt0 : ∀ st, St st rFL = 0 ∧ St st rG1 = 0 ∧ St st rG2 = 0 ∧ St st rG3 = 0 := fun st =>
    ⟨by simp (disch := decide) only [St, setR_other, hScan0.1],
     by simp (disch := decide) only [St, setR_other, hScan0.2.1],
     by simp (disch := decide) only [St, setR_other, hScan0.2.2.1],
     by simp (disch := decide) only [St, setR_other, hScan0.2.2.2]⟩
  have hStT : ∀ st, St st rT = σ rT := fun st => by
    simp [St, setR_other _ _ hTQ.2.2.2.1, setR_other _ _ hTQ.2.2.1, setR_other _ _ hTQ.2.1, setR_other _ _ hTQ.1]
  have hStU : ∀ st, St st rU = σ rU := fun st => by
    simp [St, setR_other _ _ hUQ.2.2.2.1, setR_other _ _ hUQ.2.2.1, setR_other _ _ hUQ.2.1, setR_other _ _ hUQ.1]
  have hStInit : St (0, 0, 0, 0) = σ := by
    funext r
    by_cases h3 : r = cwQ3; · subst h3; simp [St, setR_same, hQ0.2.2.1]
    by_cases h2 : r = cwQ2; · subst h2; simp (disch := decide) only [St, setR_other, setR_same, hQ0.2.1]
    by_cases h1 : r = cwQ1; · subst h1; simp (disch := decide) only [St, setR_other, setR_same, hQ0.1]
    by_cases h4 : r = cwQ4; · subst h4; simp (disch := decide) only [St, setR_other, setR_same, hQ0.2.2.2]
    simp [St, setR_other _ _ h3, setR_other _ _ h2, setR_other _ _ h1, setR_other _ _ h4]
  let ok : List (QGate (n + c.ancillas)) → Nat × Nat × Nat × Nat → Prop :=
    fun gs st => st.1 + gs.length ≤ c.gates.length
  have hActHelper : ∀ (ρ : Regs NR) (q : Nat) (st : Nat × Nat × Nat × Nat) (g : QGate (n + c.ancillas)),
      Clean ρ → ρ rT = σ rT → ρ cwQ4 = st.1 → ρ cwQ1 = st.2.1 → ρ cwQ2 = st.2.2.1 → ρ cwQ3 = st.2.2.2 →
      st.1 ≤ c.gates.length →
      (∀ (cond : Bool),
        let body : Stmt NR := if cond then cwTouchAct rT else .skip
        Runs (encodeQuantumCircuit c) body ρ q
          (setR (setR (setR ρ cwQ1 (if cond then (if st.1 < σ rT then st.2.1 + 1 else st.2.1) else st.2.1))
            cwQ2 (if cond then (if st.1 = σ rT then st.2.2.1 + 1 else st.2.2.1) else st.2.2.1))
            cwQ3 (if cond then (if σ rT ≤ st.1 then st.2.2.2 + 1 else st.2.2.2) else st.2.2.2)) q
          (cb B 250 2) []) := by
    intro ρ q st _ hcρ hρT hρ4 hρ1 hρ2 hρ3 hst1 cond
    cases cond
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hId : setR (setR (setR ρ cwQ1 st.2.1) cwQ2 st.2.2.1) cwQ3 st.2.2.2 = ρ := by
        rw [setR_of_eq _ cwQ1 st.2.1 hρ1, setR_of_eq _ cwQ2 st.2.2.1 hρ2, setR_of_eq _ cwQ3 st.2.2.2 hρ3]
      rw [hId]; exact (Runs.skip ρ q).mono (Nat.zero_le _)
    · simp only [↓reduceIte]
      have ha := cwTouchAct_spec (w := encodeQuantumCircuit c) B rT hT hTQ.1 hTQ.2.1 hTQ.2.2.1 hTQ.2.2.2.1
        ρ q hcρ (by omega) (by omega)
      simpa [hρT, hρ4, hρ1, hρ2, hρ3] using ha
  have hIfDiff : ∀ (rG : Rg) (hG : rG ∉ scratch) (hGU : rU ≠ rG) (sA sB : Stmt NR)
      (ρ ρ' : Regs NR) (q : Nat) (C : Nat),
      Clean ρ → ρ rU ≤ B → ρ rG ≤ B →
      (ρ rU = ρ rG → Runs (encodeQuantumCircuit c) sA ρ q ρ' q (cb B C 2) []) →
      (ρ rU ≠ ρ rG → Runs (encodeQuantumCircuit c) sB ρ q ρ' q (cb B C 2) []) →
      Runs (encodeQuantumCircuit c) (ifE (cwDiff rU rG) sA sB) ρ q ρ' q (cb B (C + 150) 2) [] := by
    intro rG hG _ sA sB ρ ρ' q C hcρ hρU hρG hEq hNe
    have hdg := cwDiff_good rU rG hU hG
    have hif := ifE_spec (w := encodeQuantumCircuit c) B (cwDiff rU rG) sA sB ρ ρ' q q (cb B C 2) []
      (hcρ rCF (by decide)) hcρ.tz (fun u hu => not_mem_cf_tmps (hdg.1 u hu))
      hdg.2 (by simp [cwDiff, Ex.AllLe, Ex.eval]; omega)
      (fun hz => hEq ((cwDiff_eval rU rG ρ).mp hz))
      (fun hnz => hNe (fun heq => hnz ((cwDiff_eval rU rG ρ).mpr heq)))
    refine hif.mono ?_
    have hcc : cb B (cwDiff rU rG).cc (cwDiff rU rG).dd ≤ cb B 130 2 :=
      Nat.le_trans (cb_c (by simp [cwDiff, Ex.cc])) (cb_d (by simp [cwDiff, Ex.dd]))
    have hlin : 6 * B + 6 ≤ cb B 15 2 :=
      Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
    have hC : cb B C 2 + cb B 150 2 = cb B (C + 150) 2 := cb_add B C 150 2
    unfold cb at *; omega
  have hStep : ∀ (ρ : Regs NR) (q : Nat) (st : Nat × Nat × Nat × Nat) (g : QGate (n + c.ancillas))
      (actStmt : Stmt NR),
      Runs (encodeQuantumCircuit c) actStmt ρ q
        (setR (setR (setR ρ cwQ1 (if gateTouches uFin g then (if st.1 < σ rT then st.2.1 + 1 else st.2.1) else st.2.1))
          cwQ2 (if gateTouches uFin g then (if st.1 = σ rT then st.2.2.1 + 1 else st.2.2.1) else st.2.2.1))
          cwQ3 (if gateTouches uFin g then (if σ rT ≤ st.1 then st.2.2.2 + 1 else st.2.2.2) else st.2.2.2)) q
        (cb B 750 2) [] →
      ρ cwQ4 = st.1 →
      Runs (encodeQuantumCircuit c) (.seq actStmt (.inc cwQ4)) ρ q
        (setR (setR (setR (setR ρ cwQ4 (st.1 + 1))
          cwQ1 (if gateTouches uFin g then (if st.1 < σ rT then st.2.1 + 1 else st.2.1) else st.2.1))
          cwQ2 (if gateTouches uFin g then (if st.1 = σ rT then st.2.2.1 + 1 else st.2.2.1) else st.2.2.1))
          cwQ3 (if gateTouches uFin g then (if σ rT ≤ st.1 then st.2.2.2 + 1 else st.2.2.2) else st.2.2.2)) q
        (cb B 800 2) [] := by
    intro ρ q st g actStmt hAct hρ4
    have hinc := Runs.inc (w := encodeQuantumCircuit c) cwQ4
      (setR (setR (setR ρ cwQ1 (if gateTouches uFin g then (if st.1 < σ rT then st.2.1 + 1 else st.2.1) else st.2.1))
        cwQ2 (if gateTouches uFin g then (if st.1 = σ rT then st.2.2.1 + 1 else st.2.2.1) else st.2.2.1))
        cwQ3 (if gateTouches uFin g then (if σ rT ≤ st.1 then st.2.2.2 + 1 else st.2.2.2) else st.2.2.2)) q
    have h4val : (setR (setR (setR ρ cwQ1 (if gateTouches uFin g then (if st.1 < σ rT then st.2.1 + 1 else st.2.1) else st.2.1))
        cwQ2 (if gateTouches uFin g then (if st.1 = σ rT then st.2.2.1 + 1 else st.2.2.1) else st.2.2.1))
        cwQ3 (if gateTouches uFin g then (if σ rT ≤ st.1 then st.2.2.2 + 1 else st.2.2.2) else st.2.2.2)) cwQ4 = st.1 := by
      simp (disch := decide) only [setR_other, hρ4]
    rw [h4val] at hinc
    have hcomm : setR (setR (setR (setR ρ cwQ1 (if gateTouches uFin g then (if st.1 < σ rT then st.2.1 + 1 else st.2.1) else st.2.1))
        cwQ2 (if gateTouches uFin g then (if st.1 = σ rT then st.2.2.1 + 1 else st.2.2.1) else st.2.2.1))
        cwQ3 (if gateTouches uFin g then (if σ rT ≤ st.1 then st.2.2.2 + 1 else st.2.2.2) else st.2.2.2)) cwQ4 (st.1 + 1) =
        setR (setR (setR (setR ρ cwQ4 (st.1 + 1))
          cwQ1 (if gateTouches uFin g then (if st.1 < σ rT then st.2.1 + 1 else st.2.1) else st.2.1))
          cwQ2 (if gateTouches uFin g then (if st.1 = σ rT then st.2.2.1 + 1 else st.2.2.1) else st.2.2.1))
          cwQ3 (if gateTouches uFin g then (if σ rT ≤ st.1 then st.2.2.2 + 1 else st.2.2.2) else st.2.2.2) := by
      funext r
      by_cases h3 : r = cwQ3; · subst h3; simp (disch := decide) only [setR_other, setR_same]
      by_cases h2 : r = cwQ2; · subst h2; simp (disch := decide) only [setR_other, setR_same]
      by_cases h1 : r = cwQ1; · subst h1; simp (disch := decide) only [setR_other, setR_same]
      by_cases h4 : r = cwQ4; · subst h4; simp (disch := decide) only [setR_other, setR_same]
      simp [setR_other _ _ h3, setR_other _ _ h2, setR_other _ _ h1, setR_other _ _ h4]
    rw [hcomm] at hinc
    refine ((hAct.seq hinc).mono ?_).out (by simp)
    have h1 : 50 ≤ cb B 50 2 := le_cb B 50 2
    unfold cb at *; omega
  have hStUpd : ∀ (st : Nat × Nat × Nat × Nat) (g : QGate (n + c.ancillas)),
      setR (setR (setR (setR (St st) cwQ4 (st.1 + 1))
        cwQ1 (if gateTouches uFin g then (if st.1 < σ rT then st.2.1 + 1 else st.2.1) else st.2.1))
        cwQ2 (if gateTouches uFin g then (if st.1 = σ rT then st.2.2.1 + 1 else st.2.2.1) else st.2.2.1))
        cwQ3 (if gateTouches uFin g then (if σ rT ≤ st.1 then st.2.2.2 + 1 else st.2.2.2) else st.2.2.2) =
      St (nxTouch (σ rT) uFin g st) := by
    intro st g; funext r; unfold St nxTouch
    cases hgt : CutwidthCore.gateTouches uFin g <;> (
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : r = cwQ3; · subst h3; simp only [setR_same]
      by_cases h2 : r = cwQ2; · subst h2; simp (disch := decide) only [setR_other, setR_same]
      by_cases h1 : r = cwQ1; · subst h1; simp (disch := decide) only [setR_other, setR_same]
      by_cases h4 : r = cwQ4; · subst h4; simp (disch := decide) only [setR_other, setR_same]
      simp [setR_other _ _ h3, setR_other _ _ h2, setR_other _ _ h1, setR_other _ _ h4])
  have hScan := scan_spec (w := encodeQuantumCircuit c) (m := n + c.ancillas) B 800 2 (by decide)
    (.seq (ifE (cwDiff rU rG3) (cwTouchAct rT) .skip) (.inc cwQ4))
    (.seq (ifE (cwDiff rU rG1) (cwTouchAct rT) (ifE (cwDiff rU rG3) (cwTouchAct rT) .skip)) (.inc cwQ4))
    (.seq (ifE (cwDiff rU rG1) (cwTouchAct rT) (ifE (cwDiff rU rG2) (cwTouchAct rT) (ifE (cwDiff rU rG3) (cwTouchAct rT) .skip))) (.inc cwQ4))
    (.seq (ifE (cwDiff rU rG3) (cwTouchAct rT) .skip) (.inc cwQ4))
    St (nxTouch (σ rT) uFin) (fun _ _ => []) hStC hSt0 (by omega) ok
    (fun g gs st hok => by
      simp only [ok, List.length_cons] at hok ⊢
      have : (nxTouch (σ rT) uFin g st).1 = st.1 + 1 := by unfold nxTouch; cases gateTouches uFin g <;> rfl
      omega)
    -- X gate
    (fun gs st t q hok => by
      let ρ := setR (setR (St st) rFL 1) rG3 t.val
      have hcρ : Clean ρ := ((hStC st).setR rFL (by decide) 1).setR rG3 (by decide) t.val
      have hρU : ρ rU = σ rU := by simp [ρ, setR_other _ _ hUQ.2.2.2.2.2.2.2, setR_other _ _ hUQ.2.2.2.2.1, hStU]
      have hρG3 : ρ rG3 = t.val := by simp [ρ, setR_same]
      have hρT : ρ rT = σ rT := by simp [ρ, setR_other _ _ hTQ.2.2.2.2.2.2.2, setR_other _ _ hTQ.2.2.2.2.1, hStT]
      have hρ4 : ρ cwQ4 = st.1 := by simp (disch := decide) only [ρ, St, setR_other, setR_same]
      have hρ1 : ρ cwQ1 = st.2.1 := by simp (disch := decide) only [ρ, St, setR_other, setR_same]
      have hρ2 : ρ cwQ2 = st.2.2.1 := by simp (disch := decide) only [ρ, St, setR_other, setR_same]
      have hρ3 : ρ cwQ3 = st.2.2.2 := by simp (disch := decide) only [ρ, St, setR_other, setR_same]
      let ρ' := setR (setR (setR ρ cwQ1 (if gateTouches uFin (.x t) then (if st.1 < σ rT then st.2.1 + 1 else st.2.1) else st.2.1))
          cwQ2 (if gateTouches uFin (.x t) then (if st.1 = σ rT then st.2.2.1 + 1 else st.2.2.1) else st.2.2.1))
          cwQ3 (if gateTouches uFin (.x t) then (if σ rT ≤ st.1 then st.2.2.2 + 1 else st.2.2.2) else st.2.2.2)
      have hAct := hIfDiff rG3 (by decide) hUQ.2.2.2.2.2.2.2 (cwTouchAct rT) .skip ρ ρ' q 250 hcρ
        (by rw [hρU]; omega) (by rw [hρG3]; have := t.isLt; omega)
        (fun heq => by
          have hgt : gateTouches uFin (.x t) = true := by
            simp only [CutwidthCore.gateTouches, decide_eq_true_eq]; apply Fin.ext; change σ rU = _; rw [← hρU, heq, hρG3]
          dsimp [ρ']; rw [hgt]
          exact hActHelper ρ q st (.x t) hcρ hρT hρ4 hρ1 hρ2 hρ3 (by simp [ok] at hok; omega) true)
        (fun hne => by
          have hgt : gateTouches uFin (.x t) = false := by
            simp only [CutwidthCore.gateTouches, decide_eq_false_iff_not]; intro heq
            exact hne (by rw [hρU, hρG3]; exact congrArg Fin.val heq)
          dsimp [ρ']; rw [hgt]
          exact hActHelper ρ q st (.x t) hcρ hρT hρ4 hρ1 hρ2 hρ3 (by simp [ok] at hok; omega) false)
      have hs := hStep ρ q st (.x t) _ (hAct.mono (cb_c (by decide))) hρ4
      have hEqSt : setR (setR (setR (setR ρ cwQ4 (st.1 + 1))
            cwQ1 (if gateTouches uFin (.x t) then (if st.1 < σ rT then st.2.1 + 1 else st.2.1) else st.2.1))
            cwQ2 (if gateTouches uFin (.x t) then (if st.1 = σ rT then st.2.2.1 + 1 else st.2.2.1) else st.2.2.1))
            cwQ3 (if gateTouches uFin (.x t) then (if σ rT ≤ st.1 then st.2.2.2 + 1 else st.2.2.2) else st.2.2.2) =
          setR (setR (St (nxTouch (σ rT) uFin (.x t) st)) rFL 1) rG3 t.val := by
        rw [← hStUpd st (.x t)]; dsimp [ρ]
        funext r
        by_cases h3 : r = rG3; · subst h3; simp (disch := decide) only [setR_same, setR_other]
        by_cases hf : r = rFL; · subst hf; simp (disch := decide) only [setR_same, setR_other]
        by_cases q3 : r = cwQ3; · subst q3; simp (disch := decide) only [setR_same, setR_other]
        by_cases q2 : r = cwQ2; · subst q2; simp (disch := decide) only [setR_same, setR_other]
        by_cases q1 : r = cwQ1; · subst q1; simp (disch := decide) only [setR_same, setR_other]
        by_cases q4 : r = cwQ4; · subst q4; simp (disch := decide) only [setR_same, setR_other]
        simp [setR_other _ _ h3, setR_other _ _ hf, setR_other _ _ q3, setR_other _ _ q2, setR_other _ _ q1, setR_other _ _ q4]
      rw [hEqSt] at hs; exact hs)
    -- CNOT gate
    (fun gs st c1 t hct q hok => by
      let ρ := setR (setR (setR (St st) rFL 1) rG1 c1.val) rG3 t.val
      have hcρ : Clean ρ := (((hStC st).setR rFL (by decide) 1).setR rG1 (by decide) c1.val).setR rG3 (by decide) t.val
      have hρU : ρ rU = σ rU := by simp [ρ, setR_other _ _ hUQ.2.2.2.2.2.2.2, setR_other _ _ hUQ.2.2.2.2.2.1, setR_other _ _ hUQ.2.2.2.2.1, hStU]
      have hρG1 : ρ rG1 = c1.val := by simp (disch := decide) only [ρ, setR_other, setR_same]
      have hρG3 : ρ rG3 = t.val := by simp [ρ, setR_same]
      have hρT : ρ rT = σ rT := by simp [ρ, setR_other _ _ hTQ.2.2.2.2.2.2.2, setR_other _ _ hTQ.2.2.2.2.2.1, setR_other _ _ hTQ.2.2.2.2.1, hStT]
      have hρ4 : ρ cwQ4 = st.1 := by simp (disch := decide) only [ρ, St, setR_other, setR_same]
      have hρ1 : ρ cwQ1 = st.2.1 := by simp (disch := decide) only [ρ, St, setR_other, setR_same]
      have hρ2 : ρ cwQ2 = st.2.2.1 := by simp (disch := decide) only [ρ, St, setR_other, setR_same]
      have hρ3 : ρ cwQ3 = st.2.2.2 := by simp (disch := decide) only [ρ, St, setR_other, setR_same]
      let ρ' := setR (setR (setR ρ cwQ1 (if gateTouches uFin (.cnot c1 t hct) then (if st.1 < σ rT then st.2.1 + 1 else st.2.1) else st.2.1))
          cwQ2 (if gateTouches uFin (.cnot c1 t hct) then (if st.1 = σ rT then st.2.2.1 + 1 else st.2.2.1) else st.2.2.1))
          cwQ3 (if gateTouches uFin (.cnot c1 t hct) then (if σ rT ≤ st.1 then st.2.2.2 + 1 else st.2.2.2) else st.2.2.2)
      have hAct := hIfDiff rG1 (by decide) hUQ.2.2.2.2.2.1 (cwTouchAct rT)
        (ifE (cwDiff rU rG3) (cwTouchAct rT) .skip) ρ ρ' q 400 hcρ
        (by rw [hρU]; omega) (by rw [hρG1]; have := c1.isLt; omega)
        (fun heq => by
          have hgt : gateTouches uFin (.cnot c1 t hct) = true := by
            simp only [CutwidthCore.gateTouches, Bool.or_eq_true, decide_eq_true_eq]
            left; apply Fin.ext; change σ rU = _; rw [← hρU, heq, hρG1]
          dsimp [ρ']; rw [hgt]
          exact (hActHelper ρ q st (.cnot c1 t hct) hcρ hρT hρ4 hρ1 hρ2 hρ3 (by simp [ok] at hok; omega) true).mono (cb_c (by decide)))
        (fun hne1 =>
          hIfDiff rG3 (by decide) hUQ.2.2.2.2.2.2.2 (cwTouchAct rT) .skip ρ ρ' q 250 hcρ
            (by rw [hρU]; omega) (by rw [hρG3]; have := t.isLt; omega)
            (fun heq3 => by
              have hgt : gateTouches uFin (.cnot c1 t hct) = true := by
                simp only [CutwidthCore.gateTouches, Bool.or_eq_true, decide_eq_true_eq]
                right; apply Fin.ext; change σ rU = _; rw [← hρU, heq3, hρG3]
              dsimp [ρ']; rw [hgt]
              exact hActHelper ρ q st (.cnot c1 t hct) hcρ hρT hρ4 hρ1 hρ2 hρ3 (by simp [ok] at hok; omega) true)
            (fun hne3 => by
              have hgt : gateTouches uFin (.cnot c1 t hct) = false := by
                simp only [CutwidthCore.gateTouches, Bool.or_eq_false_iff, decide_eq_false_iff_not]
                exact ⟨fun h => hne1 (by rw [hρU, hρG1]; exact congrArg Fin.val h),
                       fun h => hne3 (by rw [hρU, hρG3]; exact congrArg Fin.val h)⟩
              dsimp [ρ']; rw [hgt]
              exact hActHelper ρ q st (.cnot c1 t hct) hcρ hρT hρ4 hρ1 hρ2 hρ3 (by simp [ok] at hok; omega) false))
      have hs := hStep ρ q st (.cnot c1 t hct) _ (hAct.mono (cb_c (by decide))) hρ4
      have hEqSt : setR (setR (setR (setR ρ cwQ4 (st.1 + 1))
            cwQ1 (if gateTouches uFin (.cnot c1 t hct) then (if st.1 < σ rT then st.2.1 + 1 else st.2.1) else st.2.1))
            cwQ2 (if gateTouches uFin (.cnot c1 t hct) then (if st.1 = σ rT then st.2.2.1 + 1 else st.2.2.1) else st.2.2.1))
            cwQ3 (if gateTouches uFin (.cnot c1 t hct) then (if σ rT ≤ st.1 then st.2.2.2 + 1 else st.2.2.2) else st.2.2.2) =
          setR (setR (setR (St (nxTouch (σ rT) uFin (.cnot c1 t hct) st)) rFL 1) rG1 c1.val) rG3 t.val := by
        rw [← hStUpd st (.cnot c1 t hct)]; dsimp [ρ]
        funext r
        by_cases h3 : r = rG3; · subst h3; simp (disch := decide) only [setR_same, setR_other]
        by_cases h1 : r = rG1; · subst h1; simp (disch := decide) only [setR_same, setR_other]
        by_cases hf : r = rFL; · subst hf; simp (disch := decide) only [setR_same, setR_other]
        by_cases q3 : r = cwQ3; · subst q3; simp (disch := decide) only [setR_same, setR_other]
        by_cases q2 : r = cwQ2; · subst q2; simp (disch := decide) only [setR_same, setR_other]
        by_cases q1 : r = cwQ1; · subst q1; simp (disch := decide) only [setR_same, setR_other]
        by_cases q4 : r = cwQ4; · subst q4; simp (disch := decide) only [setR_same, setR_other]
        simp [setR_other _ _ h3, setR_other _ _ h1, setR_other _ _ hf, setR_other _ _ q3, setR_other _ _ q2, setR_other _ _ q1, setR_other _ _ q4]
      rw [hEqSt] at hs; exact hs)
    -- Toffoli gate
    (fun gs st c1 c2 t h1t h2t q hok => by
      let ρ := setR (setR (setR (setR (St st) rFL 1) rG1 c1.val) rG2 c2.val) rG3 t.val
      have hcρ : Clean ρ := ((((hStC st).setR rFL (by decide) 1).setR rG1 (by decide) c1.val).setR rG2 (by decide) c2.val).setR rG3 (by decide) t.val
      have hρU : ρ rU = σ rU := by simp [ρ, setR_other _ _ hUQ.2.2.2.2.2.2.2, setR_other _ _ hUQ.2.2.2.2.2.2.1, setR_other _ _ hUQ.2.2.2.2.2.1, setR_other _ _ hUQ.2.2.2.2.1, hStU]
      have hρG1 : ρ rG1 = c1.val := by simp (disch := decide) only [ρ, setR_other, setR_same]
      have hρG2 : ρ rG2 = c2.val := by simp (disch := decide) only [ρ, setR_other, setR_same]
      have hρG3 : ρ rG3 = t.val := by simp [ρ, setR_same]
      have hρT : ρ rT = σ rT := by simp [ρ, setR_other _ _ hTQ.2.2.2.2.2.2.2, setR_other _ _ hTQ.2.2.2.2.2.2.1, setR_other _ _ hTQ.2.2.2.2.2.1, setR_other _ _ hTQ.2.2.2.2.1, hStT]
      have hρ4 : ρ cwQ4 = st.1 := by simp (disch := decide) only [ρ, St, setR_other, setR_same]
      have hρ1 : ρ cwQ1 = st.2.1 := by simp (disch := decide) only [ρ, St, setR_other, setR_same]
      have hρ2 : ρ cwQ2 = st.2.2.1 := by simp (disch := decide) only [ρ, St, setR_other, setR_same]
      have hρ3 : ρ cwQ3 = st.2.2.2 := by simp (disch := decide) only [ρ, St, setR_other, setR_same]
      let ρ' := setR (setR (setR ρ cwQ1 (if gateTouches uFin (.toffoli c1 c2 t h1t h2t) then (if st.1 < σ rT then st.2.1 + 1 else st.2.1) else st.2.1))
          cwQ2 (if gateTouches uFin (.toffoli c1 c2 t h1t h2t) then (if st.1 = σ rT then st.2.2.1 + 1 else st.2.2.1) else st.2.2.1))
          cwQ3 (if gateTouches uFin (.toffoli c1 c2 t h1t h2t) then (if σ rT ≤ st.1 then st.2.2.2 + 1 else st.2.2.2) else st.2.2.2)
      have hAct := hIfDiff rG1 (by decide) hUQ.2.2.2.2.2.1 (cwTouchAct rT)
        (ifE (cwDiff rU rG2) (cwTouchAct rT) (ifE (cwDiff rU rG3) (cwTouchAct rT) .skip)) ρ ρ' q 550 hcρ
        (by rw [hρU]; omega) (by rw [hρG1]; have := c1.isLt; omega)
        (fun heq1 => by
          have hgt : gateTouches uFin (.toffoli c1 c2 t h1t h2t) = true := by
            simp only [CutwidthCore.gateTouches, Bool.or_eq_true, decide_eq_true_eq]
            left; left; apply Fin.ext; change σ rU = _; rw [← hρU, heq1, hρG1]
          dsimp [ρ']; rw [hgt]
          exact (hActHelper ρ q st (.toffoli c1 c2 t h1t h2t) hcρ hρT hρ4 hρ1 hρ2 hρ3 (by simp [ok] at hok; omega) true).mono (cb_c (by decide)))
        (fun hne1 =>
          hIfDiff rG2 (by decide) hUQ.2.2.2.2.2.2.1 (cwTouchAct rT)
            (ifE (cwDiff rU rG3) (cwTouchAct rT) .skip) ρ ρ' q 400 hcρ
            (by rw [hρU]; omega) (by rw [hρG2]; have := c2.isLt; omega)
            (fun heq2 => by
              have hgt : gateTouches uFin (.toffoli c1 c2 t h1t h2t) = true := by
                simp only [CutwidthCore.gateTouches, Bool.or_eq_true, decide_eq_true_eq]
                left; right; apply Fin.ext; change σ rU = _; rw [← hρU, heq2, hρG2]
              dsimp [ρ']; rw [hgt]
              exact (hActHelper ρ q st (.toffoli c1 c2 t h1t h2t) hcρ hρT hρ4 hρ1 hρ2 hρ3 (by simp [ok] at hok; omega) true).mono (cb_c (by decide)))
            (fun hne2 =>
              hIfDiff rG3 (by decide) hUQ.2.2.2.2.2.2.2 (cwTouchAct rT) .skip ρ ρ' q 250 hcρ
                (by rw [hρU]; omega) (by rw [hρG3]; have := t.isLt; omega)
                (fun heq3 => by
                  have hgt : gateTouches uFin (.toffoli c1 c2 t h1t h2t) = true := by
                    simp only [CutwidthCore.gateTouches, Bool.or_eq_true, decide_eq_true_eq]
                    right; apply Fin.ext; change σ rU = _; rw [← hρU, heq3, hρG3]
                  dsimp [ρ']; rw [hgt]
                  exact hActHelper ρ q st (.toffoli c1 c2 t h1t h2t) hcρ hρT hρ4 hρ1 hρ2 hρ3 (by simp [ok] at hok; omega) true)
                (fun hne3 => by
                  have hgt : gateTouches uFin (.toffoli c1 c2 t h1t h2t) = false := by
                    simp only [CutwidthCore.gateTouches, Bool.or_eq_false_iff, decide_eq_false_iff_not]
                    exact ⟨⟨fun h => hne1 (by rw [hρU, hρG1]; exact congrArg Fin.val h),
                            fun h => hne2 (by rw [hρU, hρG2]; exact congrArg Fin.val h)⟩,
                           fun h => hne3 (by rw [hρU, hρG3]; exact congrArg Fin.val h)⟩
                  dsimp [ρ']; rw [hgt]
                  exact hActHelper ρ q st (.toffoli c1 c2 t h1t h2t) hcρ hρT hρ4 hρ1 hρ2 hρ3 (by simp [ok] at hok; omega) false)))
      have hs := hStep ρ q st (.toffoli c1 c2 t h1t h2t) _ (hAct.mono (cb_c (by decide))) hρ4
      have hEqSt : setR (setR (setR (setR ρ cwQ4 (st.1 + 1))
            cwQ1 (if gateTouches uFin (.toffoli c1 c2 t h1t h2t) then (if st.1 < σ rT then st.2.1 + 1 else st.2.1) else st.2.1))
            cwQ2 (if gateTouches uFin (.toffoli c1 c2 t h1t h2t) then (if st.1 = σ rT then st.2.2.1 + 1 else st.2.2.1) else st.2.2.1))
            cwQ3 (if gateTouches uFin (.toffoli c1 c2 t h1t h2t) then (if σ rT ≤ st.1 then st.2.2.2 + 1 else st.2.2.2) else st.2.2.2) =
          setR (setR (setR (setR (St (nxTouch (σ rT) uFin (.toffoli c1 c2 t h1t h2t) st)) rFL 1) rG1 c1.val) rG2 c2.val) rG3 t.val := by
        rw [← hStUpd st (.toffoli c1 c2 t h1t h2t)]; dsimp [ρ]
        funext r
        by_cases h3 : r = rG3; · subst h3; simp (disch := decide) only [setR_same, setR_other]
        by_cases h2 : r = rG2; · subst h2; simp (disch := decide) only [setR_same, setR_other]
        by_cases h1 : r = rG1; · subst h1; simp (disch := decide) only [setR_same, setR_other]
        by_cases hf : r = rFL; · subst hf; simp (disch := decide) only [setR_same, setR_other]
        by_cases q3 : r = cwQ3; · subst q3; simp (disch := decide) only [setR_same, setR_other]
        by_cases q2 : r = cwQ2; · subst q2; simp (disch := decide) only [setR_same, setR_other]
        by_cases q1 : r = cwQ1; · subst q1; simp (disch := decide) only [setR_same, setR_other]
        by_cases q4 : r = cwQ4; · subst q4; simp (disch := decide) only [setR_same, setR_other]
        simp [setR_other _ _ h3, setR_other _ _ h2, setR_other _ _ h1, setR_other _ _ hf, setR_other _ _ q3, setR_other _ _ q2, setR_other _ _ q1, setR_other _ _ q4]
      rw [hEqSt] at hs; exact hs)
    -- H gate
    (fun gs st t q hok => by
      let ρ := setR (setR (St st) rFL 1) rG3 t.val
      have hcρ : Clean ρ := ((hStC st).setR rFL (by decide) 1).setR rG3 (by decide) t.val
      have hρU : ρ rU = σ rU := by simp [ρ, setR_other _ _ hUQ.2.2.2.2.2.2.2, setR_other _ _ hUQ.2.2.2.2.1, hStU]
      have hρG3 : ρ rG3 = t.val := by simp [ρ, setR_same]
      have hρT : ρ rT = σ rT := by simp [ρ, setR_other _ _ hTQ.2.2.2.2.2.2.2, setR_other _ _ hTQ.2.2.2.2.1, hStT]
      have hρ4 : ρ cwQ4 = st.1 := by simp (disch := decide) only [ρ, St, setR_other, setR_same]
      have hρ1 : ρ cwQ1 = st.2.1 := by simp (disch := decide) only [ρ, St, setR_other, setR_same]
      have hρ2 : ρ cwQ2 = st.2.2.1 := by simp (disch := decide) only [ρ, St, setR_other, setR_same]
      have hρ3 : ρ cwQ3 = st.2.2.2 := by simp (disch := decide) only [ρ, St, setR_other, setR_same]
      let ρ' := setR (setR (setR ρ cwQ1 (if gateTouches uFin (.h t) then (if st.1 < σ rT then st.2.1 + 1 else st.2.1) else st.2.1))
          cwQ2 (if gateTouches uFin (.h t) then (if st.1 = σ rT then st.2.2.1 + 1 else st.2.2.1) else st.2.2.1))
          cwQ3 (if gateTouches uFin (.h t) then (if σ rT ≤ st.1 then st.2.2.2 + 1 else st.2.2.2) else st.2.2.2)
      have hAct := hIfDiff rG3 (by decide) hUQ.2.2.2.2.2.2.2 (cwTouchAct rT) .skip ρ ρ' q 250 hcρ
        (by rw [hρU]; omega) (by rw [hρG3]; have := t.isLt; omega)
        (fun heq => by
          have hgt : gateTouches uFin (.h t) = true := by
            simp only [CutwidthCore.gateTouches, decide_eq_true_eq]; apply Fin.ext; change σ rU = _; rw [← hρU, heq, hρG3]
          dsimp [ρ']; rw [hgt]
          exact hActHelper ρ q st (.h t) hcρ hρT hρ4 hρ1 hρ2 hρ3 (by simp [ok] at hok; omega) true)
        (fun hne => by
          have hgt : gateTouches uFin (.h t) = false := by
            simp only [CutwidthCore.gateTouches, decide_eq_false_iff_not]; intro heq
            exact hne (by rw [hρU, hρG3]; exact congrArg Fin.val heq)
          dsimp [ρ']; rw [hgt]
          exact hActHelper ρ q st (.h t) hcρ hρT hρ4 hρ1 hρ2 hρ3 (by simp [ok] at hok; omega) false)
      have hs := hStep ρ q st (.h t) _ (hAct.mono (cb_c (by decide))) hρ4
      have hEqSt : setR (setR (setR (setR ρ cwQ4 (st.1 + 1))
            cwQ1 (if gateTouches uFin (.h t) then (if st.1 < σ rT then st.2.1 + 1 else st.2.1) else st.2.1))
            cwQ2 (if gateTouches uFin (.h t) then (if st.1 = σ rT then st.2.2.1 + 1 else st.2.2.1) else st.2.2.1))
            cwQ3 (if gateTouches uFin (.h t) then (if σ rT ≤ st.1 then st.2.2.2 + 1 else st.2.2.2) else st.2.2.2) =
          setR (setR (St (nxTouch (σ rT) uFin (.h t) st)) rFL 1) rG3 t.val := by
        rw [← hStUpd st (.h t)]; dsimp [ρ]
        funext r
        by_cases h3 : r = rG3; · subst h3; simp (disch := decide) only [setR_same, setR_other]
        by_cases hf : r = rFL; · subst hf; simp (disch := decide) only [setR_same, setR_other]
        by_cases q3 : r = cwQ3; · subst q3; simp (disch := decide) only [setR_same, setR_other]
        by_cases q2 : r = cwQ2; · subst q2; simp (disch := decide) only [setR_same, setR_other]
        by_cases q1 : r = cwQ1; · subst q1; simp (disch := decide) only [setR_same, setR_other]
        by_cases q4 : r = cwQ4; · subst q4; simp (disch := decide) only [setR_same, setR_other]
        simp [setR_other _ _ h3, setR_other _ _ hf, setR_other _ _ q3, setR_other _ _ q2, setR_other _ _ q1, setR_other _ _ q4]
      rw [hEqSt] at hs; exact hs)
    c.gates (0, 0, 0, 0) (encodeHeader c.ancillas c.output.val) rfl (by omega) (by simp [ok])
  rw [hStInit] at hScan
  rcases scanFold_nxTouch (σ rT) uFin c.gates 0 0 0 0 with ⟨hf1, hf2, hf3, hf4, hf5, hf6, hf7⟩
  let res := scanFold (nxTouch (σ rT) uFin) c.gates (0, 0, 0, 0)
  have hnilOut : scanOut (fun _ _ => []) (nxTouch (σ rT) uFin) c.gates (0, 0, 0, 0) = [] := by
    have : ∀ gs st, scanOut (fun _ _ => []) (nxTouch (σ rT) uFin) gs st = [] := by
      intro gs; induction gs with | nil => intro _; rfl | cons g rest ih => intro st; simp [scanOut, ih]
    exact this _ _
  rw [hnilOut] at hScan
  have hrew : Runs (encodeQuantumCircuit c) .rewind σ p σ 0 (p + 2) [] :=
    ⟨p + 2, Nat.le_refl _, Exec.rewind σ p⟩
  have hskip := cwSkipHdr_spec c B σ hc hQ0.1 (by have := c.output.isLt; omega)
  have hcl := clear_spec (w := encodeQuantumCircuit c) cwQ4 (St res) (encodeQuantumCircuit c).length
  have hSt4 : St res cwQ4 = res.1 := by simp (disch := decide) only [St, setR_other, setR_same]
  rw [hSt4] at hcl
  have hFinSt : setR (St res) cwQ4 0 = setR (setR (setR σ cwQ1 res.2.1) cwQ2 res.2.2.1) cwQ3 res.2.2.2 := by
    funext r
    by_cases h4 : r = cwQ4; · subst h4; simp (disch := decide) only [setR_same, setR_other, hQ0.2.2.2]
    by_cases h3 : r = cwQ3; · subst h3; simp (disch := decide) only [St, setR_other, setR_same]
    by_cases h2 : r = cwQ2; · subst h2; simp (disch := decide) only [St, setR_other, setR_same]
    by_cases h1 : r = cwQ1; · subst h1; simp (disch := decide) only [St, setR_other, setR_same]
    simp [St, setR_other _ _ h4, setR_other _ _ h3, setR_other _ _ h2, setR_other _ _ h1]
  rw [hFinSt] at hcl
  refine ⟨res.2.1, res.2.2.1, res.2.2.2, ?_, ?_, ?_, by dsimp [res]; omega, by dsimp [res]; omega, by dsimp [res]; omega, ?_⟩
  · simpa [res] using hf2
  · cases hget : c.gates[σ rT]? <;> simpa [res, uFin, hget] using hf3
  · simpa [res] using hf4
  · refine ((hrew.seq (hskip.seq (hScan.seq hcl))).mono ?_).out (by simp)
    have hpB : p + 2 ≤ cb B 3 3 := by
      have h1 : 1 * p + 2 ≤ cb B (1 + 2) 1 := cb_lin (B := B) 1 2 hp
      rw [Nat.one_mul] at h1
      exact Nat.le_trans h1 (cb_d (by decide))
    have hsk : cb B 600 2 ≤ cb B 600 3 := cb_d (by decide)
    have hsc : cb B (800 + 900) (2 + 1) = cb B 1700 3 := rfl
    have hres1 : res.1 ≤ B := by dsimp [res]; omega
    have hclB : 6 * res.1 + 2 ≤ cb B 10 3 :=
      Nat.le_trans (cb_lin (B := B) 6 2 hres1) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
    unfold cb at *; omega


/-! ### Frontier & Gate Oracles: `cwCheckPred`, `cwFetchGate`, `cwFrontierLen`, `cwIdxOf` -/

/-- Compute `activePred c (ρ rT) (ρ rU)` into `rAct` and `workPred c (ρ rT) (ρ rU)` into `rWrk`
    (both 0/1, starting at 0), clearing `cwQ1..cwQ3`. -/
def cwCheckPred (rT rU rAct rWrk : Rg) : Stmt NR :=
  .seq (cwScanWire rT rU)
    (.seq (ifE (.reg cwQ1) .skip (ifE (.reg cwQ3) (ifE (cwDiff rU rOQ) (.inc rAct) .skip) (.inc rAct)))
      (.seq (ifE (.reg rAct) (ifE (.reg cwQ2) .skip (.inc rWrk)) (.inc rWrk))
        (.seq (clear cwQ1) (.seq (clear cwQ2) (clear cwQ3)))))

theorem cwCheckPred_spec {n : Nat} (c : QuantumCircuit n) (B : Nat) (rT rU rAct rWrk : Rg)
    (hT : rT ∉ scratch) (hU : rU ∉ scratch) (hA : rAct ∉ scratch) (hWk : rWrk ∉ scratch)
    (hTQ : rT ≠ cwQ1 ∧ rT ≠ cwQ2 ∧ rT ≠ cwQ3 ∧ rT ≠ cwQ4 ∧ rT ≠ rFL ∧ rT ≠ rG1 ∧ rT ≠ rG2 ∧ rT ≠ rG3)
    (hUQ : rU ≠ cwQ1 ∧ rU ≠ cwQ2 ∧ rU ≠ cwQ3 ∧ rU ≠ cwQ4 ∧ rU ≠ rFL ∧ rU ≠ rG1 ∧ rU ≠ rG2 ∧ rU ≠ rG3)
    (hAQ : rAct ≠ cwQ1 ∧ rAct ≠ cwQ2 ∧ rAct ≠ cwQ3 ∧ rAct ≠ cwQ4)
    (hWkQ : rWrk ≠ cwQ1 ∧ rWrk ≠ cwQ2 ∧ rWrk ≠ cwQ3 ∧ rWrk ≠ cwQ4)
    (hAW : rAct ≠ rWrk)
    (σ : Regs NR) (p : Nat) (hc : Clean σ)
    (hOQ : σ rOQ = c.output.val)
    (hScan0 : σ rFL = 0 ∧ σ rG1 = 0 ∧ σ rG2 = 0 ∧ σ rG3 = 0)
    (hQ0 : σ cwQ1 = 0 ∧ σ cwQ2 = 0 ∧ σ cwQ3 = 0 ∧ σ cwQ4 = 0)
    (hA0 : σ rAct = 0) (hWk0 : σ rWrk = 0)
    (hp : p ≤ B) (hu : σ rU < n + c.ancillas)
    (hB : 2 * (n + c.ancillas) + c.gates.length + σ rT + (encodeQuantumCircuit c).length + 20 ≤ B) :
    Runs (encodeQuantumCircuit c) (cwCheckPred rT rU rAct rWrk) σ p
      (setR (setR σ rAct (if activePred c (σ rT) ⟨σ rU, hu⟩ then 1 else 0))
        rWrk (if workPred c (σ rT) ⟨σ rU, hu⟩ then 1 else 0))
      (encodeQuantumCircuit c).length (cb B 3200 3) [] := by
  let uFin : Fin (n + c.ancillas) := ⟨σ rU, hu⟩
  obtain ⟨v1, v2, v3, hv1, hv2, hv3, hv1L, hv2L, hv3L, hScan⟩ :=
    cwScanWire_spec c B rT rU hT hU hTQ hUQ σ p hc hScan0 hQ0 hp hu hB
  let q := (encodeQuantumCircuit c).length
  let ρ1 := setR (setR (setR σ cwQ1 v1) cwQ2 v2) cwQ3 v3
  have hc1 : Clean ρ1 := ((hc.setR cwQ1 (by decide) _).setR cwQ2 (by decide) _).setR cwQ3 (by decide) _
  have h1Q1 : ρ1 cwQ1 = v1 := by simp (disch := decide) only [ρ1, setR_other, setR_same]
  have h1Q2 : ρ1 cwQ2 = v2 := by simp (disch := decide) only [ρ1, setR_other, setR_same]
  have h1Q3 : ρ1 cwQ3 = v3 := by simp only [ρ1, setR_same]
  have h1U : ρ1 rU = σ rU := by simp [ρ1, setR_other _ _ hUQ.2.2.1, setR_other _ _ hUQ.2.1, setR_other _ _ hUQ.1]
  have h1OQ : ρ1 rOQ = c.output.val := by simp (disch := decide) only [ρ1, setR_other, hOQ]
  have h1A : ρ1 rAct = 0 := by simp [ρ1, setR_other _ _ hAQ.2.2.1, setR_other _ _ hAQ.2.1, setR_other _ _ hAQ.1, hA0]
  let aVal := if activePred c (σ rT) uFin then 1 else 0
  let ρ2 := setR ρ1 rAct aVal
  have hActIff : activePred c (σ rT) uFin = true ↔ v1 > 0 ∧ (v3 > 0 ∨ σ rU = c.output.val) := by
    unfold activePred
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    rw [← hv1, ← hv3]
    constructor
    · rintro ⟨h1, h3 | heq⟩
      · exact ⟨h1, Or.inl h3⟩
      · exact ⟨h1, Or.inr (congrArg Fin.val heq)⟩
    · rintro ⟨h1, h3 | heq⟩
      · exact ⟨h1, Or.inl h3⟩
      · exact ⟨h1, Or.inr (Fin.ext heq)⟩
  have hActRun : Runs (encodeQuantumCircuit c)
      (ifE (.reg cwQ1) .skip (ifE (.reg cwQ3) (ifE (cwDiff rU rOQ) (.inc rAct) .skip) (.inc rAct)))
      ρ1 q ρ2 q (cb B 300 2) [] := by
    have hif1 := ifE_spec (w := encodeQuantumCircuit c) B (.reg cwQ1) .skip
      (ifE (.reg cwQ3) (ifE (cwDiff rU rOQ) (.inc rAct) .skip) (.inc rAct)) ρ1 ρ2 q q (cb B 250 2) []
      (hc1 rCF (by decide)) hc1.tz (fun u hu' => not_mem_cf_tmps ((good_reg cwQ1 (by decide)).1 u hu'))
      (by simp [Ex.need]) (by simp [Ex.AllLe, h1Q1]; omega)
      (fun hz => by
        simp only [Ex.eval, h1Q1] at hz
        have hfalse : activePred c (σ rT) uFin = false := by
          cases h : activePred c (σ rT) uFin
          · rfl
          · have := hActIff.mp h; omega
        have hEq : ρ2 = ρ1 := by dsimp [ρ2, aVal]; rw [hfalse]; simp only [Bool.false_eq_true, ↓reduceIte]; exact setR_of_eq _ rAct 0 h1A
        rw [hEq]; exact (Runs.skip ρ1 q).mono (Nat.zero_le _))
      (fun hnz => by
        simp only [Ex.eval, h1Q1] at hnz
        have hif3 := ifE_spec (w := encodeQuantumCircuit c) B (.reg cwQ3)
          (ifE (cwDiff rU rOQ) (.inc rAct) .skip) (.inc rAct) ρ1 ρ2 q q (cb B 200 2) []
          (hc1 rCF (by decide)) hc1.tz (fun u hu' => not_mem_cf_tmps ((good_reg cwQ3 (by decide)).1 u hu'))
          (by simp [Ex.need]) (by simp [Ex.AllLe, h1Q3]; omega)
          (fun hz3 => by
            simp only [Ex.eval, h1Q3] at hz3
            have hdg := cwDiff_good rU rOQ hU (by decide)
            have hifO := ifE_spec (w := encodeQuantumCircuit c) B (cwDiff rU rOQ) (.inc rAct) .skip ρ1 ρ2 q q 1 []
              (hc1 rCF (by decide)) hc1.tz (fun u hu' => not_mem_cf_tmps (hdg.1 u hu'))
              hdg.2 (by simp [cwDiff, Ex.AllLe, Ex.eval, h1U, h1OQ]; have := c.output.isLt; omega)
              (fun hzo => by
                rw [cwDiff_eval, h1U, h1OQ] at hzo
                have htrue : activePred c (σ rT) uFin = true := hActIff.mpr ⟨by omega, Or.inr hzo⟩
                have hEq : ρ2 = setR ρ1 rAct (ρ1 rAct + 1) := by dsimp [ρ2, aVal]; rw [htrue, h1A]; rfl
                rw [hEq]; exact Runs.inc rAct ρ1 q)
              (fun hnzo => by
                have hne : σ rU ≠ c.output.val := fun heq => hnzo ((cwDiff_eval rU rOQ ρ1).mpr (by rw [h1U, h1OQ, heq]))
                have hfalse : activePred c (σ rT) uFin = false := by
                  cases h : activePred c (σ rT) uFin
                  · rfl
                  · have := hActIff.mp h; omega
                have hEq : ρ2 = ρ1 := by dsimp [ρ2, aVal]; rw [hfalse]; simp only [Bool.false_eq_true, ↓reduceIte]; exact setR_of_eq _ rAct 0 h1A
                rw [hEq]; exact (Runs.skip ρ1 q).mono (by omega))
            refine hifO.mono ?_
            have hcc : cb B (cwDiff rU rOQ).cc (cwDiff rU rOQ).dd ≤ cb B 130 2 :=
              Nat.le_trans (cb_c (by simp [cwDiff, Ex.cc])) (cb_d (by simp [cwDiff, Ex.dd]))
            have hlin : 6 * B + 6 + 1 ≤ cb B 15 2 :=
              Nat.le_trans (cb_lin (B := B) 6 7 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
            unfold cb at *; omega)
          (fun hnz3 => by
            simp only [Ex.eval, h1Q3] at hnz3
            have htrue : activePred c (σ rT) uFin = true := hActIff.mpr ⟨by omega, Or.inl (by omega)⟩
            have hEq : ρ2 = setR ρ1 rAct (ρ1 rAct + 1) := by dsimp [ρ2, aVal]; rw [htrue, h1A]; rfl
            rw [hEq]; exact (Runs.inc rAct ρ1 q).mono (by have := le_cb B 200 2; omega))
        refine hif3.mono ?_
        have hcc : cb B (Ex.reg cwQ3).cc (Ex.reg cwQ3).dd ≤ cb B 20 2 :=
          Nat.le_trans (cb_c (by simp [Ex.cc])) (cb_d (by simp [Ex.dd]))
        have hlin : 6 * B + 6 ≤ cb B 15 2 :=
          Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
        unfold cb at *; omega)
    refine hif1.mono ?_
    have hcc : cb B (Ex.reg cwQ1).cc (Ex.reg cwQ1).dd ≤ cb B 20 2 :=
      Nat.le_trans (cb_c (by simp [Ex.cc])) (cb_d (by simp [Ex.dd]))
    have hlin : 6 * B + 6 ≤ cb B 15 2 :=
      Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
    unfold cb at *; omega
  have hc2 : Clean ρ2 := hc1.setR rAct hA aVal
  have h2A : ρ2 rAct = aVal := by simp [ρ2, setR_same]
  have h2Q2 : ρ2 cwQ2 = v2 := by simp [ρ2, setR_other _ _ (Ne.symm hAQ.2.1), h1Q2]
  have h2W : ρ2 rWrk = 0 := by simp [ρ2, ρ1, setR_other _ _ (Ne.symm hAW), setR_other _ _ hWkQ.2.2.1, setR_other _ _ hWkQ.2.1, setR_other _ _ hWkQ.1, hWk0]
  let wVal := if workPred c (σ rT) uFin then 1 else 0
  let ρ3 := setR ρ2 rWrk wVal
  have hWrkIff : workPred c (σ rT) uFin = true ↔ aVal ≠ 0 ∨ v2 > 0 := by
    unfold workPred
    rw [Bool.or_eq_true]
    constructor
    · rintro (ha | hg)
      · left; dsimp [aVal]; rw [ha]; decide
      · right; cases hget : c.gates[σ rT]? with
        | none => rw [hget] at hg; cases hg
        | some g => rw [hget] at hv2 hg; exact hv2.mpr hg
    · rintro (ha | hv)
      · left; cases h : activePred c (σ rT) uFin
        · dsimp [aVal] at ha; rw [h] at ha; exact absurd rfl ha
        · rfl
      · right; cases hget : c.gates[σ rT]? with
        | none => rw [hget] at hv2; exact False.elim (hv2.mp hv)
        | some g => rw [hget] at hv2; exact hv2.mp hv
  have hWrkRun : Runs (encodeQuantumCircuit c)
      (ifE (.reg rAct) (ifE (.reg cwQ2) .skip (.inc rWrk)) (.inc rWrk))
      ρ2 q ρ3 q (cb B 100 2) [] := by
    have hifA := ifE_spec (w := encodeQuantumCircuit c) B (.reg rAct)
      (ifE (.reg cwQ2) .skip (.inc rWrk)) (.inc rWrk) ρ2 ρ3 q q (cb B 50 2) []
      (hc2 rCF (by decide)) hc2.tz (fun u hu' => not_mem_cf_tmps ((good_reg rAct hA).1 u hu'))
      (by simp [Ex.need]) (by simp [Ex.AllLe, h2A]; dsimp [aVal]; split <;> omega)
      (fun hzA => by
        simp only [Ex.eval, h2A] at hzA
        have hif2 := ifE_spec (w := encodeQuantumCircuit c) B (.reg cwQ2) .skip (.inc rWrk) ρ2 ρ3 q q 1 []
          (hc2 rCF (by decide)) hc2.tz (fun u hu' => not_mem_cf_tmps ((good_reg cwQ2 (by decide)).1 u hu'))
          (by simp [Ex.need]) (by simp [Ex.AllLe, h2Q2]; omega)
          (fun hz2 => by
            simp only [Ex.eval, h2Q2] at hz2
            have hfalse : workPred c (σ rT) uFin = false := by
              cases h : workPred c (σ rT) uFin
              · rfl
              · have := hWrkIff.mp h; omega
            have hEq : ρ3 = ρ2 := by dsimp [ρ3, wVal]; rw [hfalse]; simp only [Bool.false_eq_true, ↓reduceIte]; exact setR_of_eq _ rWrk 0 h2W
            rw [hEq]; exact (Runs.skip ρ2 q).mono (by omega))
          (fun hnz2 => by
            simp only [Ex.eval, h2Q2] at hnz2
            have htrue : workPred c (σ rT) uFin = true := hWrkIff.mpr (Or.inr (by omega))
            have hEq : ρ3 = setR ρ2 rWrk (ρ2 rWrk + 1) := by dsimp [ρ3, wVal]; rw [htrue, h2W]; rfl
            rw [hEq]; exact Runs.inc rWrk ρ2 q)
        refine hif2.mono ?_
        have hcc : cb B (Ex.reg cwQ2).cc (Ex.reg cwQ2).dd ≤ cb B 20 2 :=
          Nat.le_trans (cb_c (by simp [Ex.cc])) (cb_d (by simp [Ex.dd]))
        have hlin : 6 * B + 6 + 1 ≤ cb B 15 2 :=
          Nat.le_trans (cb_lin (B := B) 6 7 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
        unfold cb at *; omega)
      (fun hnzA => by
        simp only [Ex.eval, h2A] at hnzA
        have htrue : workPred c (σ rT) uFin = true := hWrkIff.mpr (Or.inl hnzA)
        have hEq : ρ3 = setR ρ2 rWrk (ρ2 rWrk + 1) := by dsimp [ρ3, wVal]; rw [htrue, h2W]; rfl
        rw [hEq]; exact (Runs.inc rWrk ρ2 q).mono (by have := le_cb B 50 2; omega))
    refine hifA.mono ?_
    have hcc : cb B (Ex.reg rAct).cc (Ex.reg rAct).dd ≤ cb B 20 2 :=
      Nat.le_trans (cb_c (by simp [Ex.cc])) (cb_d (by simp [Ex.dd]))
    have hlin : 6 * B + 6 ≤ cb B 15 2 :=
      Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
    unfold cb at *; omega
  have hcl1 := clear_spec (w := encodeQuantumCircuit c) cwQ1 ρ3 q
  have h3Q1 : ρ3 cwQ1 = v1 := by simp [ρ3, ρ2, setR_other _ _ (Ne.symm hWkQ.1), setR_other _ _ (Ne.symm hAQ.1), h1Q1]
  rw [h3Q1] at hcl1
  have hcl2 := clear_spec (w := encodeQuantumCircuit c) cwQ2 (setR ρ3 cwQ1 0) q
  have h4Q2 : (setR ρ3 cwQ1 0) cwQ2 = v2 := by simp [ρ3, ρ2, setR_other _ _ (show cwQ2 ≠ cwQ1 by decide), setR_other _ _ (Ne.symm hWkQ.2.1), setR_other _ _ (Ne.symm hAQ.2.1), h1Q2]
  rw [h4Q2] at hcl2
  have hcl3 := clear_spec (w := encodeQuantumCircuit c) cwQ3 (setR (setR ρ3 cwQ1 0) cwQ2 0) q
  have h5Q3 : (setR (setR ρ3 cwQ1 0) cwQ2 0) cwQ3 = v3 := by
    simp [ρ3, ρ2, setR_other _ _ (show cwQ3 ≠ cwQ2 by decide), setR_other _ _ (show cwQ3 ≠ cwQ1 by decide),
          setR_other _ _ (Ne.symm hWkQ.2.2.1), setR_other _ _ (Ne.symm hAQ.2.2.1), h1Q3]
  rw [h5Q3] at hcl3
  have hFin : setR (setR (setR ρ3 cwQ1 0) cwQ2 0) cwQ3 0 = setR (setR σ rAct aVal) rWrk wVal := by
    funext r
    by_cases h3 : r = cwQ3; · subst h3; simp [setR_same, setR_other _ _ (Ne.symm hWkQ.2.2.1), setR_other _ _ (Ne.symm hAQ.2.2.1), hQ0.2.2.1]
    by_cases h2 : r = cwQ2; · subst h2; simp [setR_other _ _ h3, setR_same, setR_other _ _ (Ne.symm hWkQ.2.1), setR_other _ _ (Ne.symm hAQ.2.1), hQ0.2.1]
    by_cases h1 : r = cwQ1; · subst h1; simp [setR_other _ _ h3, setR_other _ _ h2, setR_same, setR_other _ _ (Ne.symm hWkQ.1), setR_other _ _ (Ne.symm hAQ.1), hQ0.1]
    by_cases hW : r = rWrk; · subst hW; simp [ρ3, setR_other _ _ h3, setR_other _ _ h2, setR_other _ _ h1, setR_same]
    by_cases hAc : r = rAct; · subst hAc; simp [ρ3, ρ2, setR_other _ _ h3, setR_other _ _ h2, setR_other _ _ h1, setR_other _ _ hW, setR_same]
    simp [ρ3, ρ2, ρ1, setR_other _ _ h3, setR_other _ _ h2, setR_other _ _ h1, setR_other _ _ hW, setR_other _ _ hAc]
  rw [hFin] at hcl3
  refine ((hScan.seq (hActRun.seq (hWrkRun.seq (hcl1.seq (hcl2.seq hcl3))))).mono ?_).out (by simp)
  have h1 : cb B 300 2 ≤ cb B 300 3 := cb_d (by decide)
  have h2 : cb B 100 2 ≤ cb B 100 3 := cb_d (by decide)
  have hc1B : 6 * v1 + 2 ≤ cb B 10 3 := Nat.le_trans (cb_lin (B := B) 6 2 (by omega)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
  have hc2B : 6 * v2 + 2 ≤ cb B 10 3 := Nat.le_trans (cb_lin (B := B) 6 2 (by omega)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
  have hc3B : 6 * v3 + 2 ≤ cb B 10 3 := Nat.le_trans (cb_lin (B := B) 6 2 (by omega)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
  unfold cb at *; omega

/-! ### Concrete Gate Fetch (`cwFetchGate`) & `finRange` Combinator Lemmas -/

/-- Fetch gate `c.gates[ρ cwT]` into `(cwX1, cwX2, cwX3, cwX4)` (tag, a1, a2, a3; all start at 0),
    using `cwQ4` (starts & ends at 0). -/
def cwFetchGate : Stmt NR :=
  .seq .rewind
    (.seq cwSkipHdr
      (.seq
        (scan
          (.seq (ifE (cwDiff cwQ4 cwT)
            (.seq (.inc cwX1) (setE cwX4 (.reg rG3))) .skip) (.inc cwQ4))
          (.seq (ifE (cwDiff cwQ4 cwT)
            (.seq (.inc cwX1) (.seq (.inc cwX1)
              (.seq (setE cwX2 (.reg rG1)) (setE cwX4 (.reg rG3))))) .skip) (.inc cwQ4))
          (.seq (ifE (cwDiff cwQ4 cwT)
            (.seq (.inc cwX1) (.seq (.inc cwX1) (.seq (.inc cwX1)
              (.seq (setE cwX2 (.reg rG1)) (.seq (setE cwX3 (.reg rG2)) (setE cwX4 (.reg rG3))))))) .skip) (.inc cwQ4))
          (.seq (ifE (cwDiff cwQ4 cwT)
            (.seq (.inc cwX1) (.seq (.inc cwX1) (.seq (.inc cwX1) (.seq (.inc cwX1)
              (setE cwX4 (.reg rG3)))))) .skip) (.inc cwQ4)))
        (clear cwQ4)))

private def cwGateTag {m : Nat} : QGate m → Nat
  | .x _ => 1 | .cnot _ _ _ => 2 | .toffoli _ _ _ _ _ => 3 | .h _ => 4

private def cwGateA1 {m : Nat} : QGate m → Nat
  | .x _ => 0 | .cnot c _ _ => c.val | .toffoli a _ _ _ _ => a.val | .h _ => 0

private def cwGateA2 {m : Nat} : QGate m → Nat
  | .x _ => 0 | .cnot _ _ _ => 0 | .toffoli _ b _ _ _ => b.val | .h _ => 0

private def cwGateA3 {m : Nat} : QGate m → Nat
  | .x t => t.val | .cnot _ t _ => t.val | .toffoli _ _ t _ _ => t.val | .h t => t.val

private def nxFetchCW {m : Nat} (rem : Nat) (g : QGate m) (st : Nat × Nat × Nat × Nat × Nat) :
    Nat × Nat × Nat × Nat × Nat :=
  if st.1 = rem then (st.1 + 1, cwGateTag g, cwGateA1 g, cwGateA2 g, cwGateA3 g)
  else (st.1 + 1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2)

private theorem scanFold_nxFetchCW {m : Nat} (rem : Nat) :
    ∀ (gs : List (QGate m)) (cur t a1 a2 a3 : Nat),
      scanFold (nxFetchCW rem) gs (cur, t, a1, a2, a3) =
        if h : cur ≤ rem ∧ rem < cur + gs.length then
          let g := gs[rem - cur]'(by omega)
          (cur + gs.length, cwGateTag g, cwGateA1 g, cwGateA2 g, cwGateA3 g)
        else
          (cur + gs.length, t, a1, a2, a3) := by
  intro gs; induction gs with
  | nil =>
    intro cur t a1 a2 a3
    simp only [scanFold, List.length_nil, Nat.add_zero]
    rw [dite_eq_right (by omega)]
  | cons g rest ih =>
    intro cur t a1 a2 a3
    simp only [scanFold, nxFetchCW, List.length_cons]
    by_cases hcr : cur = rem
    · subst hcr
      simp only [↓reduceIte, ih]
      have hnot : ¬(cur + 1 ≤ cur ∧ cur < cur + 1 + rest.length) := by omega
      have hyes : cur ≤ cur ∧ cur < cur + (rest.length + 1) := by omega
      simp only [hnot, hyes, ↓reduceDIte, Nat.sub_self, List.getElem_cons_zero]
      congr 1; omega
    · simp only [hcr, ↓reduceIte, ih]
      by_cases h1 : cur + 1 ≤ rem ∧ rem < cur + 1 + rest.length
      · have h2 : cur ≤ rem ∧ rem < cur + (rest.length + 1) := by omega
        rw [dite_eq_left h1, dite_eq_left h2]
        have hidx : rem - cur = (rem - (cur + 1)) + 1 := by omega
        have hget : (g :: rest)[rem - cur]'(by simp; omega) = rest[rem - (cur + 1)]'(by omega) := by
          simp [hidx]
        rw [hget]; congr 1; omega
      · have h2 : ¬(cur ≤ rem ∧ rem < cur + (rest.length + 1)) := by omega
        rw [dite_eq_right h1, dite_eq_right h2]
        congr 1; omega

theorem cwFetchGate_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (σ : Regs NR) (p : Nat) (hc : Clean σ)
    (hScan0 : σ rFL = 0 ∧ σ rG1 = 0 ∧ σ rG2 = 0 ∧ σ rG3 = 0)
    (hQ0 : σ cwQ1 = 0 ∧ σ cwQ4 = 0)
    (hOut0 : σ cwX1 = 0 ∧ σ cwX2 = 0 ∧ σ cwX3 = 0 ∧ σ cwX4 = 0)
    (hp : p ≤ B) (ht : σ cwT < c.gates.length)
    (hB : 2 * (n + c.ancillas) + c.gates.length + (encodeQuantumCircuit c).length + 20 ≤ B) :
    let g := c.gates[σ cwT]
    Runs (encodeQuantumCircuit c) cwFetchGate σ p
      (setR (setR (setR (setR σ cwX1 (cwGateTag g)) cwX2 (cwGateA1 g)) cwX3 (cwGateA2 g)) cwX4 (cwGateA3 g))
      (encodeQuantumCircuit c).length (cb B 4000 3) [] := by
  let St : Nat × Nat × Nat × Nat × Nat → Regs NR := fun st =>
    setR (setR (setR (setR (setR σ cwQ4 st.1) cwX1 st.2.1) cwX2 st.2.2.1) cwX3 st.2.2.2.1) cwX4 st.2.2.2.2
  have hStC : ∀ st, Clean (St st) := fun st =>
    ((((hc.setR cwQ4 (by decide) _).setR cwX1 (by decide) _).setR cwX2 (by decide) _).setR cwX3 (by decide) _).setR cwX4 (by decide) _
  have hSt0 : ∀ st, St st rFL = 0 ∧ St st rG1 = 0 ∧ St st rG2 = 0 ∧ St st rG3 = 0 := fun st =>
    ⟨by simp (disch := decide) only [St, setR_other, hScan0.1],
     by simp (disch := decide) only [St, setR_other, hScan0.2.1],
     by simp (disch := decide) only [St, setR_other, hScan0.2.2.1],
     by simp (disch := decide) only [St, setR_other, hScan0.2.2.2]⟩
  have hStInit : St (0, 0, 0, 0, 0) = σ := by
    funext r
    by_cases h4 : r = cwX4; · subst h4; simp [St, setR_same, hOut0.2.2.2]
    by_cases h3 : r = cwX3; · subst h3; simp (disch := decide) only [St, setR_other, setR_same, hOut0.2.2.1]
    by_cases h2 : r = cwX2; · subst h2; simp (disch := decide) only [St, setR_other, setR_same, hOut0.2.1]
    by_cases h1 : r = cwX1; · subst h1; simp (disch := decide) only [St, setR_other, setR_same, hOut0.1]
    by_cases hq : r = cwQ4; · subst hq; simp (disch := decide) only [St, setR_other, setR_same, hQ0.2]
    simp [St, setR_other _ _ h4, setR_other _ _ h3, setR_other _ _ h2, setR_other _ _ h1, setR_other _ _ hq]
  let ok : List (QGate (n + c.ancillas)) → Nat × Nat × Nat × Nat × Nat → Prop :=
    fun gs st => st.1 + gs.length ≤ c.gates.length ∧ (st.1 ≤ σ cwT → st.2 = (0, 0, 0, 0))
  have hWrap : ∀ (body : Stmt NR) (ρ ρEq : Regs NR) (q : Nat) (st : Nat × Nat × Nat × Nat × Nat),
      Clean ρ → ρ cwQ4 = st.1 → ρ cwT = σ cwT → st.1 ≤ c.gates.length →
      (st.1 = σ cwT → Runs (encodeQuantumCircuit c) body ρ q ρEq q (cb B 2000 2) []) →
      Runs (encodeQuantumCircuit c) (.seq (ifE (cwDiff cwQ4 cwT) body .skip) (.inc cwQ4)) ρ q
        (setR (if st.1 = σ cwT then ρEq else ρ) cwQ4 ((if st.1 = σ cwT then ρEq else ρ) cwQ4 + 1)) q
        (cb B 2200 2) [] := by
    intro body ρ ρEq q st hcρ hρ4 hρT hst1 hBody
    have hdg := cwDiff_good cwQ4 cwT (by decide) (by decide)
    have hif := ifE_spec (w := encodeQuantumCircuit c) B (cwDiff cwQ4 cwT) body .skip ρ
      (if st.1 = σ cwT then ρEq else ρ) q q (cb B 2000 2) []
      (hcρ rCF (by decide)) hcρ.tz (fun u hu => not_mem_cf_tmps (hdg.1 u hu))
      hdg.2 (by simp [cwDiff, Ex.AllLe, Ex.eval, hρ4, hρT]; omega)
      (fun hz => by
        rw [cwDiff_eval, hρ4, hρT] at hz
        simp only [hz, ↓reduceIte]; exact hBody hz)
      (fun hnz => by
        have hne : st.1 ≠ σ cwT := fun heq => hnz ((cwDiff_eval cwQ4 cwT ρ).mpr (by rw [hρ4, hρT, heq]))
        simp only [hne, ↓reduceIte]; exact (Runs.skip ρ q).mono (Nat.zero_le _))
    have hinc := Runs.inc (w := encodeQuantumCircuit c) cwQ4 (if st.1 = σ cwT then ρEq else ρ) q
    refine ((hif.seq hinc).mono ?_).out (by simp)
    have hcc : cb B (cwDiff cwQ4 cwT).cc (cwDiff cwQ4 cwT).dd ≤ cb B 130 2 :=
      Nat.le_trans (cb_c (by simp [cwDiff, Ex.cc])) (cb_d (by simp [cwDiff, Ex.dd]))
    have hlin : 6 * B + 6 + 1 ≤ cb B 15 2 :=
      Nat.le_trans (cb_lin (B := B) 6 7 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
    unfold cb at *; omega
  have hScan := scan_spec (w := encodeQuantumCircuit c) (m := n + c.ancillas) B 2200 2 (by decide)
    (.seq (ifE (cwDiff cwQ4 cwT) (.seq (.inc cwX1) (setE cwX4 (.reg rG3))) .skip) (.inc cwQ4))
    (.seq (ifE (cwDiff cwQ4 cwT) (.seq (.inc cwX1) (.seq (.inc cwX1) (.seq (setE cwX2 (.reg rG1)) (setE cwX4 (.reg rG3))))) .skip) (.inc cwQ4))
    (.seq (ifE (cwDiff cwQ4 cwT) (.seq (.inc cwX1) (.seq (.inc cwX1) (.seq (.inc cwX1) (.seq (setE cwX2 (.reg rG1)) (.seq (setE cwX3 (.reg rG2)) (setE cwX4 (.reg rG3))))))) .skip) (.inc cwQ4))
    (.seq (ifE (cwDiff cwQ4 cwT) (.seq (.inc cwX1) (.seq (.inc cwX1) (.seq (.inc cwX1) (.seq (.inc cwX1) (setE cwX4 (.reg rG3)))))) .skip) (.inc cwQ4))
    St (nxFetchCW (σ cwT)) (fun _ _ => []) hStC hSt0 (by omega) ok
    (fun g gs st ⟨h1', h2'⟩ => by
      simp only [ok, List.length_cons, nxFetchCW] at h1' h2' ⊢
      by_cases heq : st.1 = σ cwT
      · simp only [heq, ↓reduceIte]; exact ⟨by omega, fun h => by omega⟩
      · simp only [heq, ↓reduceIte]; exact ⟨by omega, fun h => h2' (by omega)⟩)
    -- X gate
    (fun gs st t q ⟨hok1, hok2⟩ => by
      let ρ := setR (setR (St st) rFL 1) rG3 t.val
      have hcρ : Clean ρ := ((hStC st).setR rFL (by decide) 1).setR rG3 (by decide) t.val
      have hρ4 : ρ cwQ4 = st.1 := by simp (disch := decide) only [ρ, St, setR_other, setR_same]
      have hρT : ρ cwT = σ cwT := by simp (disch := decide) only [ρ, St, setR_other]
      let ρEq := setR (setR ρ cwX1 1) cwX4 t.val
      have hW := hWrap _ ρ ρEq q st hcρ hρ4 hρT (by simp at hok1; omega) (fun heq => by
        have h0 := hok2 (by omega)
        have hx1 : ρ cwX1 = 0 := by simp (disch := decide) only [ρ, St, setR_other, setR_same, h0]
        have hx4 : ρ cwX4 = 0 := by simp (disch := decide) only [ρ, St, setR_other, setR_same, h0]
        have hi1 := Runs.inc (w := encodeQuantumCircuit c) cwX1 ρ q; rw [hx1] at hi1
        have hs4 := setE_to (w := encodeQuantumCircuit c) B cwX4 (by decide) (.reg rG3) (good_reg rG3 (by decide))
          (setR ρ cwX1 1) q (hcρ.setR cwX1 (by decide) 1)
          (by simp (disch := decide) only [Ex.AllLe, ρ, setR_other, setR_same]; have := t.isLt; omega)
          (by simp (disch := decide) only [setR_other, hx4]) t.val
          (by simp (disch := decide) only [Ex.eval, ρ, setR_other, setR_same]) (by simp [Ex.cc, Ex.dd])
        refine ((hi1.seq hs4).mono ?_).out (by simp)
        have h1' : 1 ≤ cb B 1 2 := le_cb B 1 2; unfold cb at *; omega)
      have hEq : setR (if st.1 = σ cwT then ρEq else ρ) cwQ4 ((if st.1 = σ cwT then ρEq else ρ) cwQ4 + 1) =
          setR (setR (St (nxFetchCW (σ cwT) (.x t) st)) rFL 1) rG3 t.val := by
        by_cases heq : st.1 = σ cwT
        · have h0 := hok2 (by omega)
          have hEq4 : ρEq cwQ4 = st.1 := by simp (disch := decide) only [ρEq, setR_other, hρ4]
          simp only [heq, ↓reduceIte, hEq4, nxFetchCW, cwGateTag, cwGateA1, cwGateA2, cwGateA3]
          funext r
          by_cases hg3 : r = rG3; · subst hg3; simp (disch := decide) only [ρEq, ρ, St, setR_other, setR_same]
          by_cases hfl : r = rFL; · subst hfl; simp (disch := decide) only [ρEq, ρ, St, setR_other, setR_same]
          by_cases hx4 : r = cwX4; · subst hx4; simp (disch := decide) only [ρEq, St, setR_other, setR_same]
          by_cases hx3 : r = cwX3; · subst hx3; simp (disch := decide) only [ρEq, ρ, St, setR_other, setR_same, h0]
          by_cases hx2 : r = cwX2; · subst hx2; simp (disch := decide) only [ρEq, ρ, St, setR_other, setR_same, h0]
          by_cases hx1 : r = cwX1; · subst hx1; simp (disch := decide) only [ρEq, St, setR_other, setR_same]
          by_cases hq4 : r = cwQ4; · subst hq4; simp (disch := decide) only [St, setR_other, setR_same]
          simp [ρEq, ρ, St, setR_other _ _ hg3, setR_other _ _ hfl, setR_other _ _ hx4, setR_other _ _ hx3, setR_other _ _ hx2, setR_other _ _ hx1, setR_other _ _ hq4]
        · simp only [heq, ↓reduceIte, hρ4, nxFetchCW]
          funext r
          by_cases hg3 : r = rG3; · subst hg3; simp (disch := decide) only [ρ, setR_other, setR_same]
          by_cases hfl : r = rFL; · subst hfl; simp (disch := decide) only [ρ, setR_other, setR_same]
          by_cases hq4 : r = cwQ4; · subst hq4; simp (disch := decide) only [St, setR_other, setR_same]
          by_cases hx4 : r = cwX4; · subst hx4; simp (disch := decide) only [ρ, St, setR_other, setR_same]
          by_cases hx3 : r = cwX3; · subst hx3; simp (disch := decide) only [ρ, St, setR_other, setR_same]
          by_cases hx2 : r = cwX2; · subst hx2; simp (disch := decide) only [ρ, St, setR_other, setR_same]
          by_cases hx1 : r = cwX1; · subst hx1; simp (disch := decide) only [ρ, St, setR_other, setR_same]
          simp [ρ, St, setR_other _ _ hg3, setR_other _ _ hfl, setR_other _ _ hq4, setR_other _ _ hx4, setR_other _ _ hx3, setR_other _ _ hx2, setR_other _ _ hx1]
      rw [hEq] at hW; exact hW)
    -- CNOT gate
    (fun gs st c1 t hct q ⟨hok1, hok2⟩ => by
      let ρ := setR (setR (setR (St st) rFL 1) rG1 c1.val) rG3 t.val
      have hcρ : Clean ρ := (((hStC st).setR rFL (by decide) 1).setR rG1 (by decide) c1.val).setR rG3 (by decide) t.val
      have hρ4 : ρ cwQ4 = st.1 := by simp (disch := decide) only [ρ, St, setR_other, setR_same]
      have hρT : ρ cwT = σ cwT := by simp (disch := decide) only [ρ, St, setR_other]
      let ρEq := setR (setR (setR ρ cwX1 2) cwX2 c1.val) cwX4 t.val
      have hW := hWrap _ ρ ρEq q st hcρ hρ4 hρT (by simp at hok1; omega) (fun heq => by
        have h0 := hok2 (by omega)
        have hx1 : ρ cwX1 = 0 := by simp (disch := decide) only [ρ, St, setR_other, setR_same, h0]
        have hx2 : ρ cwX2 = 0 := by simp (disch := decide) only [ρ, St, setR_other, setR_same, h0]
        have hx4 : ρ cwX4 = 0 := by simp (disch := decide) only [ρ, St, setR_other, setR_same, h0]
        have hi1 := Runs.inc (w := encodeQuantumCircuit c) cwX1 ρ q; rw [hx1] at hi1
        have hi2 := Runs.inc (w := encodeQuantumCircuit c) cwX1 (setR ρ cwX1 1) q; rw [setR_same, setR_setR] at hi2
        have hs2 := setE_to (w := encodeQuantumCircuit c) B cwX2 (by decide) (.reg rG1) (good_reg rG1 (by decide))
          (setR ρ cwX1 2) q (hcρ.setR cwX1 (by decide) 2)
          (by simp (disch := decide) only [Ex.AllLe, ρ, setR_other, setR_same]; have := c1.isLt; omega)
          (by simp (disch := decide) only [setR_other, hx2]) c1.val
          (by simp (disch := decide) only [Ex.eval, ρ, setR_other, setR_same]) (by simp [Ex.cc, Ex.dd])
        have hs4 := setE_to (w := encodeQuantumCircuit c) B cwX4 (by decide) (.reg rG3) (good_reg rG3 (by decide))
          (setR (setR ρ cwX1 2) cwX2 c1.val) q ((hcρ.setR cwX1 (by decide) 2).setR cwX2 (by decide) c1.val)
          (by simp (disch := decide) only [Ex.AllLe, ρ, setR_other, setR_same]; have := t.isLt; omega)
          (by simp (disch := decide) only [setR_other, hx4]) t.val
          (by simp (disch := decide) only [Ex.eval, ρ, setR_other, setR_same]) (by simp [Ex.cc, Ex.dd])
        refine ((hi1.seq (hi2.seq (hs2.seq hs4))).mono ?_).out (by simp)
        have h1' : 2 ≤ cb B 2 2 := le_cb B 2 2; unfold cb at *; omega)
      have hEq : setR (if st.1 = σ cwT then ρEq else ρ) cwQ4 ((if st.1 = σ cwT then ρEq else ρ) cwQ4 + 1) =
          setR (setR (setR (St (nxFetchCW (σ cwT) (.cnot c1 t hct) st)) rFL 1) rG1 c1.val) rG3 t.val := by
        by_cases heq : st.1 = σ cwT
        · have h0 := hok2 (by omega)
          have hEq4 : ρEq cwQ4 = st.1 := by simp (disch := decide) only [ρEq, setR_other, hρ4]
          simp only [heq, ↓reduceIte, hEq4, nxFetchCW, cwGateTag, cwGateA1, cwGateA2, cwGateA3]
          funext r
          by_cases hg3 : r = rG3; · subst hg3; simp (disch := decide) only [ρEq, ρ, St, setR_other, setR_same]
          by_cases hg1 : r = rG1; · subst hg1; simp (disch := decide) only [ρEq, ρ, St, setR_other, setR_same]
          by_cases hfl : r = rFL; · subst hfl; simp (disch := decide) only [ρEq, ρ, St, setR_other, setR_same]
          by_cases hx4 : r = cwX4; · subst hx4; simp (disch := decide) only [ρEq, St, setR_other, setR_same]
          by_cases hx3 : r = cwX3; · subst hx3; simp (disch := decide) only [ρEq, ρ, St, setR_other, setR_same, h0]
          by_cases hx2 : r = cwX2; · subst hx2; simp (disch := decide) only [ρEq, St, setR_other, setR_same]
          by_cases hx1 : r = cwX1; · subst hx1; simp (disch := decide) only [ρEq, St, setR_other, setR_same]
          by_cases hq4 : r = cwQ4; · subst hq4; simp (disch := decide) only [St, setR_other, setR_same]
          simp [ρEq, ρ, St, setR_other _ _ hg3, setR_other _ _ hg1, setR_other _ _ hfl, setR_other _ _ hx4, setR_other _ _ hx3, setR_other _ _ hx2, setR_other _ _ hx1, setR_other _ _ hq4]
        · simp only [heq, ↓reduceIte, hρ4, nxFetchCW]
          funext r
          by_cases hg3 : r = rG3; · subst hg3; simp (disch := decide) only [ρ, setR_other, setR_same]
          by_cases hg1 : r = rG1; · subst hg1; simp (disch := decide) only [ρ, setR_other, setR_same]
          by_cases hfl : r = rFL; · subst hfl; simp (disch := decide) only [ρ, setR_other, setR_same]
          by_cases hq4 : r = cwQ4; · subst hq4; simp (disch := decide) only [St, setR_other, setR_same]
          by_cases hx4 : r = cwX4; · subst hx4; simp (disch := decide) only [ρ, St, setR_other, setR_same]
          by_cases hx3 : r = cwX3; · subst hx3; simp (disch := decide) only [ρ, St, setR_other, setR_same]
          by_cases hx2 : r = cwX2; · subst hx2; simp (disch := decide) only [ρ, St, setR_other, setR_same]
          by_cases hx1 : r = cwX1; · subst hx1; simp (disch := decide) only [ρ, St, setR_other, setR_same]
          simp [ρ, St, setR_other _ _ hg3, setR_other _ _ hg1, setR_other _ _ hfl, setR_other _ _ hq4, setR_other _ _ hx4, setR_other _ _ hx3, setR_other _ _ hx2, setR_other _ _ hx1]
      rw [hEq] at hW; exact hW)
    -- Toffoli gate
    (fun gs st c1 c2 t h1t h2t q ⟨hok1, hok2⟩ => by
      let ρ := setR (setR (setR (setR (St st) rFL 1) rG1 c1.val) rG2 c2.val) rG3 t.val
      have hcρ : Clean ρ := ((((hStC st).setR rFL (by decide) 1).setR rG1 (by decide) c1.val).setR rG2 (by decide) c2.val).setR rG3 (by decide) t.val
      have hρ4 : ρ cwQ4 = st.1 := by simp (disch := decide) only [ρ, St, setR_other, setR_same]
      have hρT : ρ cwT = σ cwT := by simp (disch := decide) only [ρ, St, setR_other]
      let ρEq := setR (setR (setR (setR ρ cwX1 3) cwX2 c1.val) cwX3 c2.val) cwX4 t.val
      have hW := hWrap _ ρ ρEq q st hcρ hρ4 hρT (by simp at hok1; omega) (fun heq => by
        have h0 := hok2 (by omega)
        have hx1 : ρ cwX1 = 0 := by simp (disch := decide) only [ρ, St, setR_other, setR_same, h0]
        have hx2 : ρ cwX2 = 0 := by simp (disch := decide) only [ρ, St, setR_other, setR_same, h0]
        have hx3 : ρ cwX3 = 0 := by simp (disch := decide) only [ρ, St, setR_other, setR_same, h0]
        have hx4 : ρ cwX4 = 0 := by simp (disch := decide) only [ρ, St, setR_other, setR_same, h0]
        have hi1 := Runs.inc (w := encodeQuantumCircuit c) cwX1 ρ q; rw [hx1] at hi1
        have hi2 := Runs.inc (w := encodeQuantumCircuit c) cwX1 (setR ρ cwX1 1) q; rw [setR_same, setR_setR] at hi2
        have hi3 := Runs.inc (w := encodeQuantumCircuit c) cwX1 (setR ρ cwX1 2) q; rw [setR_same, setR_setR] at hi3
        have hs2 := setE_to (w := encodeQuantumCircuit c) B cwX2 (by decide) (.reg rG1) (good_reg rG1 (by decide))
          (setR ρ cwX1 3) q (hcρ.setR cwX1 (by decide) 3)
          (by simp (disch := decide) only [Ex.AllLe, ρ, setR_other, setR_same]; have := c1.isLt; omega)
          (by simp (disch := decide) only [setR_other, hx2]) c1.val
          (by simp (disch := decide) only [Ex.eval, ρ, setR_other, setR_same]) (by simp [Ex.cc, Ex.dd])
        have hs3 := setE_to (w := encodeQuantumCircuit c) B cwX3 (by decide) (.reg rG2) (good_reg rG2 (by decide))
          (setR (setR ρ cwX1 3) cwX2 c1.val) q ((hcρ.setR cwX1 (by decide) 3).setR cwX2 (by decide) c1.val)
          (by simp (disch := decide) only [Ex.AllLe, ρ, setR_other, setR_same]; have := c2.isLt; omega)
          (by simp (disch := decide) only [setR_other, hx3]) c2.val
          (by simp (disch := decide) only [Ex.eval, ρ, setR_other, setR_same]) (by simp [Ex.cc, Ex.dd])
        have hs4 := setE_to (w := encodeQuantumCircuit c) B cwX4 (by decide) (.reg rG3) (good_reg rG3 (by decide))
          (setR (setR (setR ρ cwX1 3) cwX2 c1.val) cwX3 c2.val) q (((hcρ.setR cwX1 (by decide) 3).setR cwX2 (by decide) c1.val).setR cwX3 (by decide) c2.val)
          (by simp (disch := decide) only [Ex.AllLe, ρ, setR_other, setR_same]; have := t.isLt; omega)
          (by simp (disch := decide) only [setR_other, hx4]) t.val
          (by simp (disch := decide) only [Ex.eval, ρ, setR_other, setR_same]) (by simp [Ex.cc, Ex.dd])
        refine ((hi1.seq (hi2.seq (hi3.seq (hs2.seq (hs3.seq hs4))))).mono ?_).out (by simp)
        have h1' : 3 ≤ cb B 3 2 := le_cb B 3 2; unfold cb at *; omega)
      have hEq : setR (if st.1 = σ cwT then ρEq else ρ) cwQ4 ((if st.1 = σ cwT then ρEq else ρ) cwQ4 + 1) =
          setR (setR (setR (setR (St (nxFetchCW (σ cwT) (.toffoli c1 c2 t h1t h2t) st)) rFL 1) rG1 c1.val) rG2 c2.val) rG3 t.val := by
        by_cases heq : st.1 = σ cwT
        · have hEq4 : ρEq cwQ4 = st.1 := by simp (disch := decide) only [ρEq, setR_other, hρ4]
          simp only [heq, ↓reduceIte, hEq4, nxFetchCW, cwGateTag, cwGateA1, cwGateA2, cwGateA3]
          funext r
          by_cases hg3 : r = rG3; · subst hg3; simp (disch := decide) only [ρEq, ρ, St, setR_other, setR_same]
          by_cases hg2 : r = rG2; · subst hg2; simp (disch := decide) only [ρEq, ρ, St, setR_other, setR_same]
          by_cases hg1 : r = rG1; · subst hg1; simp (disch := decide) only [ρEq, ρ, St, setR_other, setR_same]
          by_cases hfl : r = rFL; · subst hfl; simp (disch := decide) only [ρEq, ρ, St, setR_other, setR_same]
          by_cases hx4 : r = cwX4; · subst hx4; simp (disch := decide) only [ρEq, St, setR_other, setR_same]
          by_cases hx3 : r = cwX3; · subst hx3; simp (disch := decide) only [ρEq, St, setR_other, setR_same]
          by_cases hx2 : r = cwX2; · subst hx2; simp (disch := decide) only [ρEq, St, setR_other, setR_same]
          by_cases hx1 : r = cwX1; · subst hx1; simp (disch := decide) only [ρEq, St, setR_other, setR_same]
          by_cases hq4 : r = cwQ4; · subst hq4; simp (disch := decide) only [St, setR_other, setR_same]
          simp [ρEq, ρ, St, setR_other _ _ hg3, setR_other _ _ hg2, setR_other _ _ hg1, setR_other _ _ hfl, setR_other _ _ hx4, setR_other _ _ hx3, setR_other _ _ hx2, setR_other _ _ hx1, setR_other _ _ hq4]
        · simp only [heq, ↓reduceIte, hρ4, nxFetchCW]
          funext r
          by_cases hg3 : r = rG3; · subst hg3; simp (disch := decide) only [ρ, setR_other, setR_same]
          by_cases hg2 : r = rG2; · subst hg2; simp (disch := decide) only [ρ, setR_other, setR_same]
          by_cases hg1 : r = rG1; · subst hg1; simp (disch := decide) only [ρ, setR_other, setR_same]
          by_cases hfl : r = rFL; · subst hfl; simp (disch := decide) only [ρ, setR_other, setR_same]
          by_cases hq4 : r = cwQ4; · subst hq4; simp (disch := decide) only [St, setR_other, setR_same]
          by_cases hx4 : r = cwX4; · subst hx4; simp (disch := decide) only [ρ, St, setR_other, setR_same]
          by_cases hx3 : r = cwX3; · subst hx3; simp (disch := decide) only [ρ, St, setR_other, setR_same]
          by_cases hx2 : r = cwX2; · subst hx2; simp (disch := decide) only [ρ, St, setR_other, setR_same]
          by_cases hx1 : r = cwX1; · subst hx1; simp (disch := decide) only [ρ, St, setR_other, setR_same]
          simp [ρ, St, setR_other _ _ hg3, setR_other _ _ hg2, setR_other _ _ hg1, setR_other _ _ hfl, setR_other _ _ hq4, setR_other _ _ hx4, setR_other _ _ hx3, setR_other _ _ hx2, setR_other _ _ hx1]
      rw [hEq] at hW; exact hW)
    -- H gate
    (fun gs st t q ⟨hok1, hok2⟩ => by
      let ρ := setR (setR (St st) rFL 1) rG3 t.val
      have hcρ : Clean ρ := ((hStC st).setR rFL (by decide) 1).setR rG3 (by decide) t.val
      have hρ4 : ρ cwQ4 = st.1 := by simp (disch := decide) only [ρ, St, setR_other, setR_same]
      have hρT : ρ cwT = σ cwT := by simp (disch := decide) only [ρ, St, setR_other]
      let ρEq := setR (setR ρ cwX1 4) cwX4 t.val
      have hW := hWrap _ ρ ρEq q st hcρ hρ4 hρT (by simp at hok1; omega) (fun heq => by
        have h0 := hok2 (by omega)
        have hx1 : ρ cwX1 = 0 := by simp (disch := decide) only [ρ, St, setR_other, setR_same, h0]
        have hx4 : ρ cwX4 = 0 := by simp (disch := decide) only [ρ, St, setR_other, setR_same, h0]
        have hi1 := Runs.inc (w := encodeQuantumCircuit c) cwX1 ρ q; rw [hx1] at hi1
        have hi2 := Runs.inc (w := encodeQuantumCircuit c) cwX1 (setR ρ cwX1 1) q; rw [setR_same, setR_setR] at hi2
        have hi3 := Runs.inc (w := encodeQuantumCircuit c) cwX1 (setR ρ cwX1 2) q; rw [setR_same, setR_setR] at hi3
        have hi4 := Runs.inc (w := encodeQuantumCircuit c) cwX1 (setR ρ cwX1 3) q; rw [setR_same, setR_setR] at hi4
        have hs4 := setE_to (w := encodeQuantumCircuit c) B cwX4 (by decide) (.reg rG3) (good_reg rG3 (by decide))
          (setR ρ cwX1 4) q (hcρ.setR cwX1 (by decide) 4)
          (by simp (disch := decide) only [Ex.AllLe, ρ, setR_other, setR_same]; have := t.isLt; omega)
          (by simp (disch := decide) only [setR_other, hx4]) t.val
          (by simp (disch := decide) only [Ex.eval, ρ, setR_other, setR_same]) (by simp [Ex.cc, Ex.dd])
        refine ((hi1.seq (hi2.seq (hi3.seq (hi4.seq hs4)))).mono ?_).out (by simp)
        have h1' : 4 ≤ cb B 4 2 := le_cb B 4 2; unfold cb at *; omega)
      have hEq : setR (if st.1 = σ cwT then ρEq else ρ) cwQ4 ((if st.1 = σ cwT then ρEq else ρ) cwQ4 + 1) =
          setR (setR (St (nxFetchCW (σ cwT) (.h t) st)) rFL 1) rG3 t.val := by
        by_cases heq : st.1 = σ cwT
        · have h0 := hok2 (by omega)
          have hEq4 : ρEq cwQ4 = st.1 := by simp (disch := decide) only [ρEq, setR_other, hρ4]
          simp only [heq, ↓reduceIte, hEq4, nxFetchCW, cwGateTag, cwGateA1, cwGateA2, cwGateA3]
          funext r
          by_cases hg3 : r = rG3; · subst hg3; simp (disch := decide) only [ρEq, ρ, St, setR_other, setR_same]
          by_cases hfl : r = rFL; · subst hfl; simp (disch := decide) only [ρEq, ρ, St, setR_other, setR_same]
          by_cases hx4 : r = cwX4; · subst hx4; simp (disch := decide) only [ρEq, St, setR_other, setR_same]
          by_cases hx3 : r = cwX3; · subst hx3; simp (disch := decide) only [ρEq, ρ, St, setR_other, setR_same, h0]
          by_cases hx2 : r = cwX2; · subst hx2; simp (disch := decide) only [ρEq, ρ, St, setR_other, setR_same, h0]
          by_cases hx1 : r = cwX1; · subst hx1; simp (disch := decide) only [ρEq, St, setR_other, setR_same]
          by_cases hq4 : r = cwQ4; · subst hq4; simp (disch := decide) only [St, setR_other, setR_same]
          simp [ρEq, ρ, St, setR_other _ _ hg3, setR_other _ _ hfl, setR_other _ _ hx4, setR_other _ _ hx3, setR_other _ _ hx2, setR_other _ _ hx1, setR_other _ _ hq4]
        · simp only [heq, ↓reduceIte, hρ4, nxFetchCW]
          funext r
          by_cases hg3 : r = rG3; · subst hg3; simp (disch := decide) only [ρ, setR_other, setR_same]
          by_cases hfl : r = rFL; · subst hfl; simp (disch := decide) only [ρ, setR_other, setR_same]
          by_cases hq4 : r = cwQ4; · subst hq4; simp (disch := decide) only [St, setR_other, setR_same]
          by_cases hx4 : r = cwX4; · subst hx4; simp (disch := decide) only [ρ, St, setR_other, setR_same]
          by_cases hx3 : r = cwX3; · subst hx3; simp (disch := decide) only [ρ, St, setR_other, setR_same]
          by_cases hx2 : r = cwX2; · subst hx2; simp (disch := decide) only [ρ, St, setR_other, setR_same]
          by_cases hx1 : r = cwX1; · subst hx1; simp (disch := decide) only [ρ, St, setR_other, setR_same]
          simp [ρ, St, setR_other _ _ hg3, setR_other _ _ hfl, setR_other _ _ hq4, setR_other _ _ hx4, setR_other _ _ hx3, setR_other _ _ hx2, setR_other _ _ hx1]
      rw [hEq] at hW; exact hW)
    c.gates (0, 0, 0, 0, 0) (encodeHeader c.ancillas c.output.val) rfl (by omega) ⟨by omega, fun _ => rfl⟩
  rw [hStInit] at hScan
  have hfold := scanFold_nxFetchCW (σ cwT) c.gates 0 0 0 0 0
  have hcond : 0 ≤ σ cwT ∧ σ cwT < 0 + c.gates.length := ⟨Nat.zero_le _, by omega⟩
  rw [dite_eq_left hcond] at hfold
  simp only [Nat.zero_add, Nat.sub_zero] at hfold
  rw [hfold] at hScan
  have hnilOut : scanOut (fun _ _ => []) (nxFetchCW (σ cwT)) c.gates (0, 0, 0, 0, 0) = [] := by
    have : ∀ (gs : List (QGate (n + c.ancillas))) st, scanOut (fun _ _ => []) (nxFetchCW (σ cwT)) gs st = [] := by
      intro gs; induction gs with | nil => intro _; rfl | cons g rest ih => intro st; simp [scanOut, ih]
    exact this _ _
  rw [hnilOut] at hScan
  have hrew : Runs (encodeQuantumCircuit c) .rewind σ p σ 0 (p + 2) [] :=
    ⟨p + 2, Nat.le_refl _, Exec.rewind σ p⟩
  have hskip := cwSkipHdr_spec c B σ hc hQ0.1 (by have := c.output.isLt; omega)
  have hcl := clear_spec (w := encodeQuantumCircuit c) cwQ4 (St (c.gates.length, cwGateTag c.gates[σ cwT], cwGateA1 c.gates[σ cwT], cwGateA2 c.gates[σ cwT], cwGateA3 c.gates[σ cwT])) (encodeQuantumCircuit c).length
  have hSt4 : St (c.gates.length, cwGateTag c.gates[σ cwT], cwGateA1 c.gates[σ cwT], cwGateA2 c.gates[σ cwT], cwGateA3 c.gates[σ cwT]) cwQ4 = c.gates.length := by
    simp (disch := decide) only [St, setR_other, setR_same]
  rw [hSt4] at hcl
  have hFin : setR (St (c.gates.length, cwGateTag c.gates[σ cwT], cwGateA1 c.gates[σ cwT], cwGateA2 c.gates[σ cwT], cwGateA3 c.gates[σ cwT])) cwQ4 0 =
      setR (setR (setR (setR σ cwX1 (cwGateTag c.gates[σ cwT])) cwX2 (cwGateA1 c.gates[σ cwT])) cwX3 (cwGateA2 c.gates[σ cwT])) cwX4 (cwGateA3 c.gates[σ cwT]) := by
    funext r
    by_cases hq4 : r = cwQ4; · subst hq4; simp (disch := decide) only [setR_same, setR_other, hQ0.2]
    by_cases hx4 : r = cwX4; · subst hx4; simp (disch := decide) only [St, setR_other, setR_same]
    by_cases hx3 : r = cwX3; · subst hx3; simp (disch := decide) only [St, setR_other, setR_same]
    by_cases hx2 : r = cwX2; · subst hx2; simp (disch := decide) only [St, setR_other, setR_same]
    by_cases hx1 : r = cwX1; · subst hx1; simp (disch := decide) only [St, setR_other, setR_same]
    simp [St, setR_other _ _ hq4, setR_other _ _ hx4, setR_other _ _ hx3, setR_other _ _ hx2, setR_other _ _ hx1]
  rw [hFin] at hcl
  refine ((hrew.seq (hskip.seq (hScan.seq hcl))).mono ?_).out (by simp)
  have hpB : p + 2 ≤ cb B 3 3 := by
    have h1' : 1 * p + 2 ≤ cb B (1 + 2) 1 := cb_lin (B := B) 1 2 hp
    rw [Nat.one_mul] at h1'; exact Nat.le_trans h1' (cb_d (by decide))
  have hsk : cb B 600 2 ≤ cb B 600 3 := cb_d (by decide)
  have hsc : cb B (2200 + 900) (2 + 1) = cb B 3100 3 := rfl
  have hclB : 6 * c.gates.length + 2 ≤ cb B 10 3 :=
    Nat.le_trans (cb_lin (B := B) 6 2 (by omega)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
  unfold cb at *; omega

/-! ### Single-Output Predicate, Counting, `projBits`, and `replaceBits` Subroutines -/

/-- Compute `(if isWork then workPred else activePred) c (ρ rT) (ρ rU)` into `rOut` (0/1, starts at 0). -/
def cwCheckSingle (isWork : Bool) (rT rU rOut : Rg) : Stmt NR :=
  .seq (cwScanWire rT rU)
    (.seq
      (if isWork then
        ifE (.reg cwQ2)
          (ifE (.reg cwQ1) .skip (ifE (.reg cwQ3) (ifE (cwDiff rU rOQ) (.inc rOut) .skip) (.inc rOut)))
          (.inc rOut)
       else
        ifE (.reg cwQ1) .skip (ifE (.reg cwQ3) (ifE (cwDiff rU rOQ) (.inc rOut) .skip) (.inc rOut)))
      (.seq (clear cwQ1) (.seq (clear cwQ2) (clear cwQ3))))

theorem cwCheckSingle_spec {n : Nat} (c : QuantumCircuit n) (B : Nat) (isWork : Bool) (rT rU rOut : Rg)
    (hT : rT ∉ scratch) (hU : rU ∉ scratch) (hO : rOut ∉ scratch)
    (hTQ : rT ≠ cwQ1 ∧ rT ≠ cwQ2 ∧ rT ≠ cwQ3 ∧ rT ≠ cwQ4 ∧ rT ≠ rFL ∧ rT ≠ rG1 ∧ rT ≠ rG2 ∧ rT ≠ rG3)
    (hUQ : rU ≠ cwQ1 ∧ rU ≠ cwQ2 ∧ rU ≠ cwQ3 ∧ rU ≠ cwQ4 ∧ rU ≠ rFL ∧ rU ≠ rG1 ∧ rU ≠ rG2 ∧ rU ≠ rG3)
    (hOQ_ne : rOut ≠ cwQ1 ∧ rOut ≠ cwQ2 ∧ rOut ≠ cwQ3 ∧ rOut ≠ cwQ4)
    (σ : Regs NR) (p : Nat) (hc : Clean σ)
    (hOQ : σ rOQ = c.output.val)
    (hScan0 : σ rFL = 0 ∧ σ rG1 = 0 ∧ σ rG2 = 0 ∧ σ rG3 = 0)
    (hQ0 : σ cwQ1 = 0 ∧ σ cwQ2 = 0 ∧ σ cwQ3 = 0 ∧ σ cwQ4 = 0)
    (hOut0 : σ rOut = 0)
    (hp : p ≤ B) (hu : σ rU < n + c.ancillas)
    (hB : 2 * (n + c.ancillas) + c.gates.length + σ rT + (encodeQuantumCircuit c).length + 20 ≤ B) :
    Runs (encodeQuantumCircuit c) (cwCheckSingle isWork rT rU rOut) σ p
      (setR σ rOut (if (if isWork then workPred c (σ rT) ⟨σ rU, hu⟩ else activePred c (σ rT) ⟨σ rU, hu⟩) then 1 else 0))
      (encodeQuantumCircuit c).length (cb B 3200 3) [] := by
  let uFin : Fin (n + c.ancillas) := ⟨σ rU, hu⟩
  obtain ⟨v1, v2, v3, hv1, hv2, hv3, hv1L, hv2L, hv3L, hScan⟩ :=
    cwScanWire_spec c B rT rU hT hU hTQ hUQ σ p hc hScan0 hQ0 hp hu hB
  let q := (encodeQuantumCircuit c).length
  let ρ1 := setR (setR (setR σ cwQ1 v1) cwQ2 v2) cwQ3 v3
  have hc1 : Clean ρ1 := ((hc.setR cwQ1 (by decide) _).setR cwQ2 (by decide) _).setR cwQ3 (by decide) _
  have h1Q1 : ρ1 cwQ1 = v1 := by simp (disch := decide) only [ρ1, setR_other, setR_same]
  have h1Q2 : ρ1 cwQ2 = v2 := by simp (disch := decide) only [ρ1, setR_other, setR_same]
  have h1Q3 : ρ1 cwQ3 = v3 := by simp only [ρ1, setR_same]
  have h1U : ρ1 rU = σ rU := by simp [ρ1, setR_other _ _ hUQ.2.2.1, setR_other _ _ hUQ.2.1, setR_other _ _ hUQ.1]
  have h1OQ : ρ1 rOQ = c.output.val := by simp (disch := decide) only [ρ1, setR_other, hOQ]
  have h1O : ρ1 rOut = 0 := by simp [ρ1, setR_other _ _ hOQ_ne.2.2.1, setR_other _ _ hOQ_ne.2.1, setR_other _ _ hOQ_ne.1, hOut0]
  have hActIff : activePred c (σ rT) uFin = true ↔ v1 > 0 ∧ (v3 > 0 ∨ σ rU = c.output.val) := by
    unfold activePred; simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    rw [← hv1, ← hv3]; constructor
    · rintro ⟨h1, h3 | heq⟩
      · exact ⟨h1, Or.inl h3⟩
      · exact ⟨h1, Or.inr (congrArg Fin.val heq)⟩
    · rintro ⟨h1, h3 | heq⟩
      · exact ⟨h1, Or.inl h3⟩
      · exact ⟨h1, Or.inr (Fin.ext heq)⟩
  have hActRun : Runs (encodeQuantumCircuit c)
      (ifE (.reg cwQ1) .skip (ifE (.reg cwQ3) (ifE (cwDiff rU rOQ) (.inc rOut) .skip) (.inc rOut)))
      ρ1 q (setR ρ1 rOut (if activePred c (σ rT) uFin then 1 else 0)) q (cb B 300 2) [] := by
    have hif1 := ifE_spec (w := encodeQuantumCircuit c) B (.reg cwQ1) .skip
      (ifE (.reg cwQ3) (ifE (cwDiff rU rOQ) (.inc rOut) .skip) (.inc rOut)) ρ1
      (setR ρ1 rOut (if activePred c (σ rT) uFin then 1 else 0)) q q (cb B 250 2) []
      (hc1 rCF (by decide)) hc1.tz (fun u hu' => not_mem_cf_tmps ((good_reg cwQ1 (by decide)).1 u hu'))
      (by simp [Ex.need]) (by simp [Ex.AllLe, h1Q1]; omega)
      (fun hz => by
        simp only [Ex.eval, h1Q1] at hz
        have hf : activePred c (σ rT) uFin = false := by
          cases h : activePred c (σ rT) uFin
          · rfl
          · have := hActIff.mp h; omega
        rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte, setR_of_eq _ rOut 0 h1O]
        exact (Runs.skip ρ1 q).mono (Nat.zero_le _))
      (fun hnz => by
        simp only [Ex.eval, h1Q1] at hnz
        have hif3 := ifE_spec (w := encodeQuantumCircuit c) B (.reg cwQ3)
          (ifE (cwDiff rU rOQ) (.inc rOut) .skip) (.inc rOut) ρ1
          (setR ρ1 rOut (if activePred c (σ rT) uFin then 1 else 0)) q q (cb B 200 2) []
          (hc1 rCF (by decide)) hc1.tz (fun u hu' => not_mem_cf_tmps ((good_reg cwQ3 (by decide)).1 u hu'))
          (by simp [Ex.need]) (by simp [Ex.AllLe, h1Q3]; omega)
          (fun hz3 => by
            simp only [Ex.eval, h1Q3] at hz3
            have hdg := cwDiff_good rU rOQ hU (by decide)
            have hifO := ifE_spec (w := encodeQuantumCircuit c) B (cwDiff rU rOQ) (.inc rOut) .skip ρ1
              (setR ρ1 rOut (if activePred c (σ rT) uFin then 1 else 0)) q q 1 []
              (hc1 rCF (by decide)) hc1.tz (fun u hu' => not_mem_cf_tmps (hdg.1 u hu'))
              hdg.2 (by simp [cwDiff, Ex.AllLe, Ex.eval, h1U, h1OQ]; have := c.output.isLt; omega)
              (fun hzo => by
                rw [cwDiff_eval, h1U, h1OQ] at hzo
                have ht : activePred c (σ rT) uFin = true := hActIff.mpr ⟨by omega, Or.inr hzo⟩
                have hEq1 : setR ρ1 rOut (if activePred c (σ rT) uFin = true then 1 else 0) = setR ρ1 rOut (ρ1 rOut + 1) := by rw [ht, h1O]; rfl
                rw [hEq1]
                exact Runs.inc rOut ρ1 q)
              (fun hnzo => by
                have hne : σ rU ≠ c.output.val := fun heq => hnzo ((cwDiff_eval rU rOQ ρ1).mpr (by rw [h1U, h1OQ, heq]))
                have hf : activePred c (σ rT) uFin = false := by
                  cases h : activePred c (σ rT) uFin
                  · rfl
                  · have := hActIff.mp h; omega
                rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte, setR_of_eq _ rOut 0 h1O]
                exact (Runs.skip ρ1 q).mono (by omega))
            refine hifO.mono ?_
            have hcc : cb B (cwDiff rU rOQ).cc (cwDiff rU rOQ).dd ≤ cb B 130 2 :=
              Nat.le_trans (cb_c (by simp [cwDiff, Ex.cc])) (cb_d (by simp [cwDiff, Ex.dd]))
            have hlin : 6 * B + 6 + 1 ≤ cb B 15 2 :=
              Nat.le_trans (cb_lin (B := B) 6 7 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
            unfold cb at *; omega)
          (fun hnz3 => by
            dsimp [Ex.eval] at hnz3; rw [h1Q3] at hnz3
            have ht : activePred c (σ rT) uFin = true := hActIff.mpr ⟨by omega, Or.inl (by omega)⟩
            have hEq1 : setR ρ1 rOut (if activePred c (σ rT) uFin = true then 1 else 0) = setR ρ1 rOut (ρ1 rOut + 1) := by rw [ht, h1O]; rfl
            rw [hEq1]
            exact (Runs.inc rOut ρ1 q).mono (by have := le_cb B 200 2; omega))
        refine hif3.mono ?_
        have hcc : cb B (Ex.reg cwQ3).cc (Ex.reg cwQ3).dd ≤ cb B 20 2 :=
          Nat.le_trans (cb_c (by simp [Ex.cc])) (cb_d (by simp [Ex.dd]))
        have hlin : 6 * B + 6 ≤ cb B 15 2 :=
          Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
        unfold cb at *; omega)
    refine hif1.mono ?_
    have hcc : cb B (Ex.reg cwQ1).cc (Ex.reg cwQ1).dd ≤ cb B 20 2 :=
      Nat.le_trans (cb_c (by simp [Ex.cc])) (cb_d (by simp [Ex.dd]))
    have hlin : 6 * B + 6 ≤ cb B 15 2 :=
      Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
    unfold cb at *; omega
  let outV := if (if isWork then workPred c (σ rT) uFin else activePred c (σ rT) uFin) then 1 else 0
  have hMid : Runs (encodeQuantumCircuit c)
      (if isWork then
        ifE (.reg cwQ2)
          (ifE (.reg cwQ1) .skip (ifE (.reg cwQ3) (ifE (cwDiff rU rOQ) (.inc rOut) .skip) (.inc rOut)))
          (.inc rOut)
       else
        ifE (.reg cwQ1) .skip (ifE (.reg cwQ3) (ifE (cwDiff rU rOQ) (.inc rOut) .skip) (.inc rOut)))
      ρ1 q (setR ρ1 rOut outV) q (cb B 360 2) [] := by
    cases isWork
    · exact hActRun.mono (cb_c (by decide))
    · simp only [↓reduceIte]
      have hif2 := ifE_spec (w := encodeQuantumCircuit c) B (.reg cwQ2)
        (ifE (.reg cwQ1) .skip (ifE (.reg cwQ3) (ifE (cwDiff rU rOQ) (.inc rOut) .skip) (.inc rOut)))
        (.inc rOut) ρ1 (setR ρ1 rOut outV) q q (cb B 300 2) []
        (hc1 rCF (by decide)) hc1.tz (fun u hu' => not_mem_cf_tmps ((good_reg cwQ2 (by decide)).1 u hu'))
        (by simp [Ex.need]) (by simp [Ex.AllLe, h1Q2]; omega)
        (fun hz2 => by
          simp only [Ex.eval, h1Q2] at hz2
          have hweq : workPred c (σ rT) uFin = activePred c (σ rT) uFin := by
            unfold workPred
            cases hget : c.gates[σ rT]? with
            | none => simp
            | some g =>
              have hgf : CutwidthCore.gateTouches uFin g = false := by
                cases hg : CutwidthCore.gateTouches uFin g
                · rfl
                · rw [hget] at hv2; have := hv2.mpr hg; omega
              simp [hgf]
          have houtEq : outV = (if activePred c (σ rT) uFin then 1 else 0) := by dsimp [outV]; rw [hweq]
          rw [houtEq]; exact hActRun)
        (fun hnz2 => by
          simp only [Ex.eval, h1Q2] at hnz2
          have hwt : workPred c (σ rT) uFin = true := by
            unfold workPred; rw [Bool.or_eq_true]; right
            cases hget : c.gates[σ rT]? with
            | none => rw [hget] at hv2; exact False.elim (hv2.mp (by omega))
            | some g => rw [hget] at hv2; exact hv2.mp (by omega)
          have houtEq : outV = ρ1 rOut + 1 := by dsimp [outV]; rw [hwt, h1O]; rfl
          rw [houtEq]; exact (Runs.inc rOut ρ1 q).mono (by have := le_cb B 300 2; omega))
      refine hif2.mono ?_
      have hcc : cb B (Ex.reg cwQ2).cc (Ex.reg cwQ2).dd ≤ cb B 20 2 :=
        Nat.le_trans (cb_c (by simp [Ex.cc])) (cb_d (by simp [Ex.dd]))
      have hlin : 6 * B + 6 ≤ cb B 15 2 :=
        Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
      unfold cb at *; omega
  let ρ2 := setR ρ1 rOut outV
  have hcl1 := clear_spec (w := encodeQuantumCircuit c) cwQ1 ρ2 q
  have h2Q1 : ρ2 cwQ1 = v1 := by simp [ρ2, setR_other _ _ (Ne.symm hOQ_ne.1), h1Q1]
  rw [h2Q1] at hcl1
  have hcl2 := clear_spec (w := encodeQuantumCircuit c) cwQ2 (setR ρ2 cwQ1 0) q
  have h3Q2 : (setR ρ2 cwQ1 0) cwQ2 = v2 := by simp [ρ2, setR_other _ _ (show cwQ2 ≠ cwQ1 by decide), setR_other _ _ (Ne.symm hOQ_ne.2.1), h1Q2]
  rw [h3Q2] at hcl2
  have hcl3 := clear_spec (w := encodeQuantumCircuit c) cwQ3 (setR (setR ρ2 cwQ1 0) cwQ2 0) q
  have h4Q3 : (setR (setR ρ2 cwQ1 0) cwQ2 0) cwQ3 = v3 := by
    simp [ρ2, setR_other _ _ (show cwQ3 ≠ cwQ2 by decide), setR_other _ _ (show cwQ3 ≠ cwQ1 by decide),
          setR_other _ _ (Ne.symm hOQ_ne.2.2.1), h1Q3]
  rw [h4Q3] at hcl3
  have hFin : setR (setR (setR ρ2 cwQ1 0) cwQ2 0) cwQ3 0 = setR σ rOut outV := by
    funext r
    by_cases h3 : r = cwQ3; · subst h3; simp [setR_same, setR_other _ _ (Ne.symm hOQ_ne.2.2.1), hQ0.2.2.1]
    by_cases h2 : r = cwQ2; · subst h2; simp [setR_other _ _ h3, setR_same, setR_other _ _ (Ne.symm hOQ_ne.2.1), hQ0.2.1]
    by_cases h1 : r = cwQ1; · subst h1; simp [setR_other _ _ h3, setR_other _ _ h2, setR_same, setR_other _ _ (Ne.symm hOQ_ne.1), hQ0.1]
    by_cases hO' : r = rOut; · subst hO'; simp [ρ2, setR_other _ _ h3, setR_other _ _ h2, setR_other _ _ h1, setR_same]
    simp [ρ2, ρ1, setR_other _ _ h3, setR_other _ _ h2, setR_other _ _ h1, setR_other _ _ hO']
  rw [hFin] at hcl3
  refine ((hScan.seq (hMid.seq (hcl1.seq (hcl2.seq hcl3)))).mono ?_).out (by simp)
  have h1 : cb B 360 2 ≤ cb B 360 3 := cb_d (by decide)
  have hc1B : 6 * v1 + 2 ≤ cb B 10 3 := Nat.le_trans (cb_lin (B := B) 6 2 (by omega)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
  have hc2B : 6 * v2 + 2 ≤ cb B 10 3 := Nat.le_trans (cb_lin (B := B) 6 2 (by omega)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
  have hc3B : 6 * v3 + 2 ≤ cb B 10 3 := Nat.le_trans (cb_lin (B := B) 6 2 (by omega)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
  unfold cb at *; omega

private theorem filter_finRange_take_succ {m : Nat} (p : Fin m → Bool) {k : Nat} (hk : k < m) :
    ((List.finRange m).take (k + 1)).filter p =
      ((List.finRange m).take k).filter p ++ (if p ⟨k, hk⟩ then [⟨k, hk⟩] else []) := by
  have htake : (List.finRange m).take (k + 1) = (List.finRange m).take k ++ [⟨k, hk⟩] := by
    apply List.ext_getElem
    · simp; omega
    · intro i hi1 hi2
      rw [List.getElem_take]
      by_cases hik : i < k
      · rw [List.getElem_append_left (by simp; omega), List.getElem_take]
      · have hEq : i = k := by simp at hi1; omega
        subst hEq
        rw [List.getElem_append_right (by simp; omega)]
        simp [List.getElem_finRange]
  rw [htake, List.filter_append]
  cases hpk : p ⟨k, hk⟩ <;> simp [hpk]

private theorem idxOf_filter_finRange {m : Nat} (p : Fin m → Bool) (u : Fin m) (hu : p u = true) :
    idxOf ((List.finRange m).filter p) u = (((List.finRange m).take u.val).filter p).length := by
  have hsplit : List.finRange m = (List.finRange m).take u.val ++ u :: (List.finRange m).drop (u.val + 1) := by
    calc List.finRange m = (List.finRange m).take u.val ++ (List.finRange m).drop u.val := (List.take_append_drop _ _).symm
      _ = (List.finRange m).take u.val ++ u :: (List.finRange m).drop (u.val + 1) := by
            rw [List.drop_eq_getElem_cons (by simp)]; simp
  have hnotmem : u ∉ ((List.finRange m).take u.val).filter p := by
    intro hmem
    have hmem2 := (List.mem_filter.mp hmem).1
    obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hmem2
    rw [List.getElem_take, List.getElem_finRange] at hget
    have hjlt : j < u.val := by simp at hj; omega
    have hval : j = u.val := congrArg Fin.val hget
    omega
  have haux : ∀ (l1 l2 : List (Fin m)), u ∉ l1 → idxOf (l1 ++ u :: l2) u = l1.length := by
    intro l1; induction l1 with
    | nil => intro l2 _; simp [idxOf]
    | cons x xs ih =>
      intro l2 hnm
      have hne : x ≠ u := fun h => hnm (by simp [h])
      have hnm' : u ∉ xs := fun h => hnm (by simp [h])
      simp [idxOf, hne, ih l2 hnm']
  have hLHS : (List.finRange m).filter p =
      ((List.finRange m).take u.val).filter p ++ u :: ((List.finRange m).drop (u.val + 1)).filter p :=
    calc (List.finRange m).filter p
        = ((List.finRange m).take u.val ++ u :: (List.finRange m).drop (u.val + 1)).filter p :=
            congrArg (List.filter p) hsplit
      _ = ((List.finRange m).take u.val).filter p ++ u :: ((List.finRange m).drop (u.val + 1)).filter p := by
            rw [List.filter_append, List.filter_cons, hu]; simp
  rw [hLHS]
  exact haux _ _ hnotmem

/-- Count wires `w < ρ rLim` satisfying `(if isWork then workPred else activePred) c (ρ cwT) w`
    into `rOut` (starts at 0), using `cwX1, cwX2, cwQ5` (start & end at 0). -/
def cwCountPred (isWork : Bool) (rLim rOut : Rg) : Stmt NR :=
  .seq (setE cwX2 (.reg rLim))
    (.seq (.whileNZ cwX2
      (.seq (.dec cwX2)
        (.seq (cwCheckSingle isWork cwT cwX1 cwQ5)
          (.seq (ifE (.reg cwQ5) .skip (.seq (clear cwQ5) (.inc rOut))) (.inc cwX1)))))
      (clear cwX1))

theorem cwCountPred_spec {n : Nat} (c : QuantumCircuit n) (B : Nat) (isWork : Bool) (rLim rOut : Rg)
    (hLim : rLim ∉ scratch) (hOut : rOut ∉ scratch)
    (_hLimDisj : rLim ≠ cwX1 ∧ rLim ≠ cwX2 ∧ rLim ≠ cwQ5)
    (hOutDisj : rOut ≠ cwT ∧ rOut ≠ cwX1 ∧ rOut ≠ cwX2 ∧ rOut ≠ cwQ1 ∧ rOut ≠ cwQ2 ∧ rOut ≠ cwQ3 ∧ rOut ≠ cwQ4 ∧ rOut ≠ cwQ5 ∧ rOut ≠ rFL ∧ rOut ≠ rG1 ∧ rOut ≠ rG2 ∧ rOut ≠ rG3 ∧ rOut ≠ rOQ)
    (σ : Regs NR) (p : Nat) (hc : Clean σ)
    (hOQ : σ rOQ = c.output.val)
    (hScan0 : σ rFL = 0 ∧ σ rG1 = 0 ∧ σ rG2 = 0 ∧ σ rG3 = 0)
    (hQ0 : σ cwQ1 = 0 ∧ σ cwQ2 = 0 ∧ σ cwQ3 = 0 ∧ σ cwQ4 = 0 ∧ σ cwQ5 = 0)
    (hX0 : σ cwX1 = 0 ∧ σ cwX2 = 0)
    (hOut0 : σ rOut = 0)
    (hp : p = (encodeQuantumCircuit c).length)
    (hLimM : σ rLim ≤ n + c.ancillas)
    (hB : 2 * (n + c.ancillas) + c.gates.length + σ cwT + (encodeQuantumCircuit c).length + 20 ≤ B) :
    let pred := if isWork then workPred c (σ cwT) else activePred c (σ cwT)
    Runs (encodeQuantumCircuit c) (cwCountPred isWork rLim rOut) σ p
      (setR σ rOut (((List.finRange (n + c.ancillas)).take (σ rLim)).filter pred).length)
      p (cb B 4500 4) [] := by
  let pred := if isWork then workPred c (σ cwT) else activePred c (σ cwT)
  have hs := setE_to (w := encodeQuantumCircuit c) B cwX2 (by decide) (.reg rLim) (good_reg rLim hLim)
    σ p hc (by simp [Ex.AllLe]; omega) hX0.2 (σ rLim) (by simp [Ex.eval]) (by simp [Ex.cc, Ex.dd])
  have hloop : ∀ (rem k : Nat), k + rem = σ rLim →
      Runs (encodeQuantumCircuit c)
        (.whileNZ cwX2 (.seq (.dec cwX2) (.seq (cwCheckSingle isWork cwT cwX1 cwQ5)
          (.seq (ifE (.reg cwQ5) .skip (.seq (clear cwQ5) (.inc rOut))) (.inc cwX1)))))
        (setR (setR (setR σ cwX1 k) cwX2 rem) rOut (((List.finRange (n + c.ancillas)).take k).filter pred).length) p
        (setR (setR (setR σ cwX1 (σ rLim)) cwX2 0) rOut (((List.finRange (n + c.ancillas)).take (σ rLim)).filter pred).length) p
        (rem * (cb B 3500 3 + 4) + 2) [] := by
    intro rem; induction rem with
    | zero =>
      intro k hk
      have hkEq : k = σ rLim := by omega
      subst hkEq
      simp only [Nat.zero_mul, Nat.zero_add]
      exact ⟨2, by omega, Exec.whileZ (by simp [setR_other _ _ hOutDisj.2.2.1.symm, setR_same])⟩
    | succ rem ih =>
      intro k hk
      have hkM : k < n + c.ancillas := by omega
      let cnt := (((List.finRange (n + c.ancillas)).take k).filter pred).length
      let ρ := setR (setR (setR σ cwX1 k) cwX2 (rem + 1)) rOut cnt
      have hNZ : ρ cwX2 ≠ 0 := by simp [ρ, setR_other _ _ hOutDisj.2.2.1.symm, setR_same]
      have hd := Runs.dec (w := encodeQuantumCircuit c) cwX2 ρ p
      have hρ2 : ρ cwX2 = rem + 1 := by simp [ρ, setR_other _ _ hOutDisj.2.2.1.symm, setR_same]
      rw [hρ2] at hd
      let ρ1 := setR (setR (setR σ cwX1 k) cwX2 rem) rOut cnt
      have hdEq : setR ρ cwX2 (rem + 1 - 1) = ρ1 := by
        simp only [Nat.add_sub_cancel]
        funext r
        by_cases hO' : r = rOut; · subst hO'; simp [ρ, ρ1, setR_other _ _ hOutDisj.2.2.1, setR_same]
        by_cases h2 : r = cwX2; · subst h2; simp [ρ1, setR_other _ _ hO', setR_same]
        simp [ρ, ρ1, setR_other _ _ hO', setR_other _ _ h2]
      rw [hdEq] at hd
      have hc1 : Clean ρ1 := ((hc.setR cwX1 (by decide) _).setR cwX2 (by decide) _).setR rOut hOut _
      have hChk := cwCheckSingle_spec c B isWork cwT cwX1 cwQ5 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) ρ1 p hc1
        (by simp [ρ1, setR_other _ _ hOutDisj.2.2.2.2.2.2.2.2.2.2.2.2.symm, setR_other _ _ (show rOQ ≠ cwX2 by decide), setR_other _ _ (show rOQ ≠ cwX1 by decide), hOQ])
        ⟨by simp [ρ1, setR_other _ _ hOutDisj.2.2.2.2.2.2.2.2.1.symm, setR_other _ _ (show rFL ≠ cwX2 by decide), setR_other _ _ (show rFL ≠ cwX1 by decide), hScan0.1],
         by simp [ρ1, setR_other _ _ hOutDisj.2.2.2.2.2.2.2.2.2.1.symm, setR_other _ _ (show rG1 ≠ cwX2 by decide), setR_other _ _ (show rG1 ≠ cwX1 by decide), hScan0.2.1],
         by simp [ρ1, setR_other _ _ hOutDisj.2.2.2.2.2.2.2.2.2.2.1.symm, setR_other _ _ (show rG2 ≠ cwX2 by decide), setR_other _ _ (show rG2 ≠ cwX1 by decide), hScan0.2.2.1],
         by simp [ρ1, setR_other _ _ hOutDisj.2.2.2.2.2.2.2.2.2.2.2.1.symm, setR_other _ _ (show rG3 ≠ cwX2 by decide), setR_other _ _ (show rG3 ≠ cwX1 by decide), hScan0.2.2.2]⟩
        ⟨by simp [ρ1, setR_other _ _ hOutDisj.2.2.2.1.symm, setR_other _ _ (show cwQ1 ≠ cwX2 by decide), setR_other _ _ (show cwQ1 ≠ cwX1 by decide), hQ0.1],
         by simp [ρ1, setR_other _ _ hOutDisj.2.2.2.2.1.symm, setR_other _ _ (show cwQ2 ≠ cwX2 by decide), setR_other _ _ (show cwQ2 ≠ cwX1 by decide), hQ0.2.1],
         by simp [ρ1, setR_other _ _ hOutDisj.2.2.2.2.2.1.symm, setR_other _ _ (show cwQ3 ≠ cwX2 by decide), setR_other _ _ (show cwQ3 ≠ cwX1 by decide), hQ0.2.2.1],
         by simp [ρ1, setR_other _ _ hOutDisj.2.2.2.2.2.2.1.symm, setR_other _ _ (show cwQ4 ≠ cwX2 by decide), setR_other _ _ (show cwQ4 ≠ cwX1 by decide), hQ0.2.2.2.1]⟩
        (by simp [ρ1, setR_other _ _ hOutDisj.2.2.2.2.2.2.2.1.symm, setR_other _ _ (show cwQ5 ≠ cwX2 by decide), setR_other _ _ (show cwQ5 ≠ cwX1 by decide), hQ0.2.2.2.2])
        (by omega) (by simp [ρ1, setR_other _ _ hOutDisj.2.1.symm, setR_other _ _ (show cwX1 ≠ cwX2 by decide), setR_same]; exact hkM)
        (by simp [ρ1, setR_other _ _ hOutDisj.1.symm, setR_other _ _ (show cwT ≠ cwX2 by decide), setR_other _ _ (show cwT ≠ cwX1 by decide)]; omega)
      rw [← hp] at hChk
      have h1T : ρ1 cwT = σ cwT := by simp [ρ1, setR_other _ _ hOutDisj.1.symm, setR_other _ _ (show cwT ≠ cwX2 by decide), setR_other _ _ (show cwT ≠ cwX1 by decide)]
      have h1X1 : ρ1 cwX1 = k := by simp [ρ1, setR_other _ _ hOutDisj.2.1.symm, setR_other _ _ (show cwX1 ≠ cwX2 by decide), setR_same]
      have hPv : (if isWork then workPred c (ρ1 cwT) ⟨ρ1 cwX1, by rw [h1X1]; exact hkM⟩
                  else activePred c (ρ1 cwT) ⟨ρ1 cwX1, by rw [h1X1]; exact hkM⟩) = pred ⟨k, hkM⟩ := by
        cases isWork <;> simp [pred, h1T, h1X1]
      let pBit := if pred ⟨k, hkM⟩ then 1 else 0
      have hChk' : Runs (encodeQuantumCircuit c) (cwCheckSingle isWork cwT cwX1 cwQ5) ρ1 p (setR ρ1 cwQ5 pBit) p (cb B 3200 3) [] := by
        simpa [hPv, pBit] using hChk
      let ρ2 := setR ρ1 cwQ5 pBit
      have hc2 : Clean ρ2 := hc1.setR cwQ5 (by decide) pBit
      let cnt' := (((List.finRange (n + c.ancillas)).take (k + 1)).filter pred).length
      have hcnt' : cnt' = cnt + pBit := by
        dsimp [cnt', cnt, pBit]; rw [filter_finRange_take_succ pred hkM, List.length_append]
        cases pred ⟨k, hkM⟩ <;> simp
      let ρ3 := setR (setR (setR σ cwX1 k) cwX2 rem) rOut cnt'
      have hIf : Runs (encodeQuantumCircuit c) (ifE (.reg cwQ5) .skip (.seq (clear cwQ5) (.inc rOut))) ρ2 p ρ3 p (cb B 100 2) [] := by
        have hif := ifE_spec (w := encodeQuantumCircuit c) B (.reg cwQ5) .skip (.seq (clear cwQ5) (.inc rOut))
          ρ2 ρ3 p p (cb B 50 2) [] (hc2 rCF (by decide)) hc2.tz
          (fun u hu' => not_mem_cf_tmps ((good_reg cwQ5 (by decide)).1 u hu'))
          (by simp [Ex.need]) (by simp [Ex.AllLe, ρ2, setR_same]; dsimp [pBit]; split <;> omega)
          (fun hz => by
            simp only [Ex.eval, ρ2, setR_same] at hz
            have hEq : ρ3 = ρ2 := by
              have hpb0 : pBit = 0 := hz
              have hcntEq : cnt' = cnt := by omega
              funext r; dsimp [ρ3, ρ2, ρ1]; rw [hcntEq, hpb0]
              by_cases h5 : r = cwQ5; · subst h5; simp [setR_same, setR_other _ _ hOutDisj.2.2.2.2.2.2.2.1.symm, setR_other _ _ (show cwQ5 ≠ cwX2 by decide), setR_other _ _ (show cwQ5 ≠ cwX1 by decide), hQ0.2.2.2.2]
              simp [setR_other _ _ h5]
            rw [hEq]; exact (Runs.skip ρ2 p).mono (Nat.zero_le _))
          (fun hnz => by
            simp only [Ex.eval, ρ2, setR_same] at hnz
            have hpb1 : pBit = 1 := by dsimp [pBit] at hnz ⊢; split <;> simp_all
            have hcl5 := clear_spec (w := encodeQuantumCircuit c) cwQ5 ρ2 p
            rw [show ρ2 cwQ5 = 1 by simp [ρ2, setR_same, hpb1]] at hcl5
            have hcl5Eq : setR ρ2 cwQ5 0 = ρ1 := by
              funext r; by_cases h5 : r = cwQ5
              · subst h5; simp [setR_same, ρ1, setR_other _ _ hOutDisj.2.2.2.2.2.2.2.1.symm, setR_other _ _ (show cwQ5 ≠ cwX2 by decide), setR_other _ _ (show cwQ5 ≠ cwX1 by decide), hQ0.2.2.2.2]
              · simp [ρ2, setR_other _ _ h5]
            rw [hcl5Eq] at hcl5
            have hinc := Runs.inc (w := encodeQuantumCircuit c) rOut ρ1 p
            have hincEq : setR ρ1 rOut (ρ1 rOut + 1) = ρ3 := by
              simp only [ρ1, setR_same, setR_setR, ρ3]; congr 1
              rw [hcnt', hpb1]
            rw [hincEq] at hinc
            exact ((hcl5.seq hinc).mono (by have := le_cb B 50 2; omega)).out (by simp))
        refine hif.mono ?_
        have hcc : cb B (Ex.reg cwQ5).cc (Ex.reg cwQ5).dd ≤ cb B 20 2 :=
          Nat.le_trans (cb_c (by simp [Ex.cc])) (cb_d (by simp [Ex.dd]))
        have hlin : 6 * B + 6 ≤ cb B 15 2 :=
          Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
        unfold cb at *; omega
      have hincX := Runs.inc (w := encodeQuantumCircuit c) cwX1 ρ3 p
      have h3X1 : ρ3 cwX1 = k := by simp [ρ3, setR_other _ _ hOutDisj.2.1.symm, setR_other _ _ (show cwX1 ≠ cwX2 by decide), setR_same]
      rw [h3X1] at hincX
      have hFinStep : setR ρ3 cwX1 (k + 1) = setR (setR (setR σ cwX1 (k + 1)) cwX2 rem) rOut cnt' := by
        funext r
        by_cases hO' : r = rOut; · subst hO'; simp [ρ3, setR_other _ _ hOutDisj.2.1, setR_same]
        by_cases h2 : r = cwX2; · subst h2; simp [ρ3, setR_other _ _ (show cwX2 ≠ cwX1 by decide), setR_other _ _ hO', setR_same]
        by_cases h1 : r = cwX1; · subst h1; simp [setR_same, setR_other _ _ hO', setR_other _ _ h2]
        simp [ρ3, setR_other _ _ h1, setR_other _ _ hO', setR_other _ _ h2]
      rw [hFinStep] at hincX
      have hstep := (hd.seq (hChk'.seq (hIf.seq hincX))).mono (C' := cb B 3500 3) (by
        have h100 : cb B 100 2 ≤ cb B 100 3 := cb_d (by decide)
        have h3 : 3 ≤ cb B 3 3 := le_cb B 3 3
        unfold cb at *; omega)
      have hih := ih (k + 1) (by omega)
      obtain ⟨c1, hc1', he1⟩ := hstep
      obtain ⟨c2, hc2', he2⟩ := hih
      refine ⟨c1 + c2 + 4, ?_, .whileS hNZ he1 he2⟩
      rw [Nat.succ_mul]; omega
  have hL := hloop (σ rLim) 0 (by omega)
  have hInitEq : setR (setR (setR σ cwX1 0) cwX2 (σ rLim)) rOut (((List.finRange (n + c.ancillas)).take 0).filter pred).length =
      setR σ cwX2 (σ rLim) := by
    simp only [List.take_zero, List.filter_nil, List.length_nil]
    rw [setR_of_eq _ cwX1 0 hX0.1]
    exact setR_of_eq _ rOut 0 (by simp [setR_other _ _ hOutDisj.2.2.1, hOut0])
  rw [hInitEq] at hL
  have hcl := clear_spec (w := encodeQuantumCircuit c) cwX1
    (setR (setR (setR σ cwX1 (σ rLim)) cwX2 0) rOut (((List.finRange (n + c.ancillas)).take (σ rLim)).filter pred).length) p
  have hEndX1 : (setR (setR (setR σ cwX1 (σ rLim)) cwX2 0) rOut (((List.finRange (n + c.ancillas)).take (σ rLim)).filter pred).length) cwX1 = σ rLim := by
    simp [setR_other _ _ hOutDisj.2.1.symm, setR_other _ _ (show cwX1 ≠ cwX2 by decide), setR_same]
  rw [hEndX1] at hcl
  have hFinEq : setR (setR (setR (setR σ cwX1 (σ rLim)) cwX2 0) rOut (((List.finRange (n + c.ancillas)).take (σ rLim)).filter pred).length) cwX1 0 =
      setR σ rOut (((List.finRange (n + c.ancillas)).take (σ rLim)).filter pred).length := by
    funext r
    by_cases h1 : r = cwX1; · subst h1; simp [setR_same, setR_other _ _ hOutDisj.2.1.symm, hX0.1]
    by_cases hO' : r = rOut; · subst hO'; simp [setR_other _ _ h1, setR_same]
    by_cases h2 : r = cwX2; · subst h2; simp [setR_other _ _ h1, setR_other _ _ hO', setR_same, hX0.2]
    simp [setR_other _ _ h1, setR_other _ _ hO', setR_other _ _ h2]
  rw [hFinEq] at hcl
  refine ((hs.seq (hL.seq hcl)).mono ?_).out (by simp)
  have hLimB : σ rLim ≤ B := by omega
  have hcb : σ rLim * (cb B 3500 3 + 4) + 2 ≤ cb B 3506 4 := cb_loop (B := B) 3500 3 hLimB
  have h620 : cb B 620 2 ≤ cb B 620 4 := cb_d (by decide)
  have hclB : 6 * σ rLim + 2 ≤ cb B 10 4 :=
    Nat.le_trans (cb_lin (B := B) 6 2 (by omega)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
  unfold cb at *; omega

/-! #### Bit-manipulation helpers: `cwFlipBit`, `cwSetBitVal`, `cwProjBits`, `cwReplaceBits` -/

private theorem testBit_add_two_pow_of_false {a j : Nat} (hf : a.testBit j = false) (m : Nat) :
    (a + 2 ^ j).testBit m = if m = j then true else a.testBit m := by
  have hpow_pos : ∀ k, 0 < 2 ^ k := fun k => Nat.one_le_pow k 2 (by decide)
  by_cases hmj : m = j
  · subst hmj
    simp only [↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
    have hdiv : (a + 2 ^ m) / 2 ^ m = a / 2 ^ m + 1 := Nat.add_div_right a (hpow_pos m)
    have hmod0 : a / 2 ^ m % 2 = 0 := by
      simp only [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at hf
      omega
    rw [hdiv]; simp only [decide_eq_true_eq]; omega
  · simp only [hmj, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
    by_cases hlt : m < j
    · obtain ⟨d, hd⟩ : ∃ d, j = m + (d + 1) := ⟨j - m - 1, by omega⟩
      have hsplit : 2 ^ j = 2 ^ m * (2 * 2 ^ d) := by
        rw [hd, Nat.pow_add, Nat.pow_succ, Nat.mul_comm (2 ^ d) 2]
      have hdiv : (a + 2 ^ j) / 2 ^ m = a / 2 ^ m + 2 * 2 ^ d := by
        rw [hsplit, Nat.add_mul_div_left _ _ (hpow_pos m)]
      rw [hdiv]; have hmod : (a / 2 ^ m + 2 * 2 ^ d) % 2 = a / 2 ^ m % 2 := by omega
      rw [hmod]
    · obtain ⟨d, hd⟩ : ∃ d, m = j + (d + 1) := ⟨m - j - 1, by omega⟩
      have hmod0 : a / 2 ^ j % 2 = 0 := by
        simp only [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at hf
        omega
      have hdiv_eq : (a + 2 ^ j) / 2 ^ (j + 1) = a / 2 ^ (j + 1) := by
        rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
            Nat.add_div_right a (hpow_pos j)]
        omega
      have hdiv_m : (a + 2 ^ j) / 2 ^ m = a / 2 ^ m := by
        have hpm : 2 ^ m = 2 ^ (j + 1) * 2 ^ d := by
          rw [hd, show j + (d + 1) = (j + 1) + d by omega, Nat.pow_add]
        rw [hpm, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv_eq]
      rw [hdiv_m]

private theorem testBit_add_two_pow_of_lt {x i : Nat} (hx : x < 2 ^ i) (m : Nat) :
    (x + 2 ^ i).testBit m = if m = i then true else x.testBit m :=
  testBit_add_two_pow_of_false (Nat.testBit_lt_two_pow hx) m

private theorem flipBit_eq_add_sub (a j : Nat) :
    flipBit a j = if a.testBit j then a - 2 ^ j else a + 2 ^ j := by
  cases h : a.testBit j
  · simp only [Bool.false_eq_true, ↓reduceIte]
    apply Nat.eq_of_testBit_eq; intro k
    rw [testBit_flipBit, testBit_add_two_pow_of_false h]
    by_cases hkj : k = j
    · subst hkj; simp [h]
    · simp [hkj]
  · simp only [↓reduceIte]
    have hfl : (flipBit a j).testBit j = false := by rw [testBit_flipBit]; simp [h]
    have hadd : flipBit a j + 2 ^ j = a := by
      apply Nat.eq_of_testBit_eq; intro k
      rw [testBit_add_two_pow_of_false hfl, testBit_flipBit]
      by_cases hkj : k = j
      · subst hkj; simp [h]
      · simp [hkj]
    omega

private theorem setBitVal_eq_add_sub (a j : Nat) (v : Bool) :
    setBitVal a j v =
      match v with
      | false => if a.testBit j then a - 2 ^ j else a
      | true => if a.testBit j then a else a + 2 ^ j := by
  cases v
  · cases h : a.testBit j
    · simp only [Bool.false_eq_true, ↓reduceIte]
      apply Nat.eq_of_testBit_eq; intro k; rw [testBit_setBitVal]
      by_cases hkj : k = j
      · subst hkj; simp [h]
      · simp [hkj]
    · simp only [↓reduceIte]
      have hEq : setBitVal a j false = flipBit a j := by
        apply Nat.eq_of_testBit_eq; intro k; rw [testBit_setBitVal, testBit_flipBit]
        by_cases hkj : k = j
        · subst hkj; simp [h]
        · simp [hkj]
      rw [hEq, flipBit_eq_add_sub, h]; simp
  · cases h : a.testBit j
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hEq : setBitVal a j true = flipBit a j := by
        apply Nat.eq_of_testBit_eq; intro k; rw [testBit_setBitVal, testBit_flipBit]
        by_cases hkj : k = j
        · subst hkj; simp [h]
        · simp [hkj]
      rw [hEq, flipBit_eq_add_sub, h]; simp
    · simp only [↓reduceIte]
      apply Nat.eq_of_testBit_eq; intro k; rw [testBit_setBitVal]
      by_cases hkj : k = j
      · subst hkj; simp [h]
      · simp [hkj]

/-- Compute `flipBit (ρ rVal) (ρ rIdx)` into `rOut` (starts at 0), using `cwQ1..cwQ5` (start & end at 0). -/
def cwFlipBit (rVal rIdx rOut : Rg) : Stmt NR :=
  .seq (cwExtractBit rVal rIdx cwQ1)
    (.seq (cwPow2 rIdx cwQ2)
      (.seq (ifE (.reg cwQ1)
          (setE rOut (.add (.reg rVal) (.reg cwQ2)))
          (setE rOut (.sub (.reg rVal) (.reg cwQ2))))
        (.seq (clear cwQ1) (clear cwQ2))))

theorem cwFlipBit_spec {w : List OutSym} (B : Nat) (rVal rIdx rOut : Rg)
    (hV : rVal ∉ scratch) (hI : rIdx ∉ scratch) (hO : rOut ∉ scratch)
    (hVQ : rVal ≠ cwQ1 ∧ rVal ≠ cwQ2 ∧ rVal ≠ cwQ3 ∧ rVal ≠ cwQ4 ∧ rVal ≠ cwQ5)
    (hIQ : rIdx ≠ cwQ1 ∧ rIdx ≠ cwQ2 ∧ rIdx ≠ cwQ3 ∧ rIdx ≠ cwQ4 ∧ rIdx ≠ cwQ5)
    (hOQ : rOut ≠ cwQ1 ∧ rOut ≠ cwQ2 ∧ rOut ≠ cwQ3 ∧ rOut ≠ cwQ4 ∧ rOut ≠ cwQ5)
    (hOV : rOut ≠ rVal) (hOI : rOut ≠ rIdx)
    (σ : Regs NR) (p : Nat) (hc : Clean σ)
    (hQ0 : σ cwQ1 = 0 ∧ σ cwQ2 = 0 ∧ σ cwQ3 = 0 ∧ σ cwQ4 = 0 ∧ σ cwQ5 = 0)
    (hOut0 : σ rOut = 0)
    (hVB : σ rVal ≤ B) (hPowB : 2 ^ σ rIdx ≤ B) (hSumB : σ rVal + 2 ^ σ rIdx ≤ B) :
    Runs w (cwFlipBit rVal rIdx rOut) σ p
      (setR σ rOut (flipBit (σ rVal) (σ rIdx))) p (cb B 4500 3) [] := by
  have h1B : 1 ≤ B := Nat.le_trans (Nat.one_le_pow _ 2 (by decide)) hPowB
  have hIB : σ rIdx ≤ B := Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) hPowB
  have hEx := cwExtractBit_spec (w := w) B rVal rIdx cwQ1 hV hI hIQ.2.1
    (by decide) (by decide) (by decide)
    σ p hc hQ0.1 hQ0.2.1 hQ0.2.2.1 hQ0.2.2.2.1 hQ0.2.2.2.2 hVB hIB
  let bit := if (σ rVal).testBit (σ rIdx) then 1 else 0
  let ρ1 := setR σ cwQ1 bit
  have hc1 : Clean ρ1 := hc.setR cwQ1 (by decide) bit
  have hPow := cwPow2_spec (w := w) B rIdx cwQ2 hI (by decide)
    (by decide) (by decide) hIQ.2.1 ρ1 p hc1
    (by simp [ρ1, setR_other _ _ (by decide : cwQ2 ≠ cwQ1), hQ0.2.1])
    (by simp [ρ1, setR_other _ _ (by decide : cwQ4 ≠ cwQ1), hQ0.2.2.2.1])
    (by simp [ρ1, setR_other _ _ (by decide : cwQ5 ≠ cwQ1), hQ0.2.2.2.2])
    (by simp [ρ1, setR_other _ _ hIQ.1, hIB])
    (by simp [ρ1, setR_other _ _ hIQ.1, hPowB])
  rw [show ρ1 rIdx = σ rIdx by simp [ρ1, setR_other _ _ hIQ.1]] at hPow
  let ρ2 := setR ρ1 cwQ2 (2 ^ σ rIdx)
  have hc2 : Clean ρ2 := hc1.setR cwQ2 (by decide) (2 ^ σ rIdx)
  have h2V : ρ2 rVal = σ rVal := by simp [ρ2, ρ1, setR_other _ _ hVQ.2.1, setR_other _ _ hVQ.1]
  have h2Q1 : ρ2 cwQ1 = bit := by simp [ρ2, ρ1, setR_other _ _ (by decide : cwQ1 ≠ cwQ2), setR_same]
  have h2Q2 : ρ2 cwQ2 = 2 ^ σ rIdx := by simp [ρ2, setR_same]
  have h2O : ρ2 rOut = 0 := by simp [ρ2, ρ1, setR_other _ _ hOQ.2.1, setR_other _ _ hOQ.1, hOut0]
  let ρ3 := setR ρ2 rOut (flipBit (σ rVal) (σ rIdx))
  have hIf : Runs w (ifE (.reg cwQ1)
      (setE rOut (.add (.reg rVal) (.reg cwQ2)))
      (setE rOut (.sub (.reg rVal) (.reg cwQ2)))) ρ2 p ρ3 p (cb B 700 2) [] := by
    have hif := ifE_spec (w := w) B (.reg cwQ1)
      (setE rOut (.add (.reg rVal) (.reg cwQ2)))
      (setE rOut (.sub (.reg rVal) (.reg cwQ2)))
      ρ2 ρ3 p p (cb B 650 2) [] (hc2 rCF (by decide)) hc2.tz
      (fun u hu => not_mem_cf_tmps ((good_reg cwQ1 (by decide)).1 u hu))
      (by simp [Ex.need]) (by simp [Ex.AllLe, h2Q1]; dsimp [bit]; split <;> omega)
      (fun hz => by
        simp only [Ex.eval, h2Q1] at hz
        have hbf : (σ rVal).testBit (σ rIdx) = false := by
          dsimp [bit] at hz; cases h : (σ rVal).testBit (σ rIdx) <;> simp_all
        have hs := setE_to (w := w) B rOut hO (.add (.reg rVal) (.reg cwQ2))
          ⟨fun u hu => by simp [Ex.regs] at hu; rcases hu with rfl | rfl; exact hV; decide, by simp [Ex.need]⟩
          ρ2 p hc2 (by simp [Ex.AllLe, Ex.eval, h2V, h2Q2]; omega) h2O
          (flipBit (σ rVal) (σ rIdx))
          (by simp [Ex.eval, h2V, h2Q2, flipBit_eq_add_sub, hbf])
          (by simp [Ex.cc, Ex.dd])
        exact hs.mono (cb_c (by decide)))
      (fun hnz => by
        simp only [Ex.eval, h2Q1] at hnz
        have hbt : (σ rVal).testBit (σ rIdx) = true := by
          dsimp [bit] at hnz; cases h : (σ rVal).testBit (σ rIdx) <;> simp_all
        have hs := setE_to (w := w) B rOut hO (.sub (.reg rVal) (.reg cwQ2))
          ⟨fun u hu => by simp [Ex.regs] at hu; rcases hu with rfl | rfl; exact hV; decide, by simp [Ex.need]⟩
          ρ2 p hc2 (by simp [Ex.AllLe, h2V, h2Q2]; omega) h2O
          (flipBit (σ rVal) (σ rIdx))
          (by simp [Ex.eval, h2V, h2Q2, flipBit_eq_add_sub, hbt])
          (by simp [Ex.cc, Ex.dd])
        exact hs.mono (cb_c (by decide)))
    refine hif.mono ?_
    have hlin : 6 * B + 6 ≤ cb B 15 2 :=
      Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
    have hcc : cb B (Ex.reg cwQ1).cc (Ex.reg cwQ1).dd ≤ cb B 20 2 := by
      simp only [Ex.cc, Ex.dd]
      exact Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
    unfold cb at *; omega
  have hcl1 := clear_spec (w := w) cwQ1 ρ3 p
  have hcl2 := clear_spec (w := w) cwQ2 (setR ρ3 cwQ1 0) p
  have hEnd : setR (setR ρ3 cwQ1 0) cwQ2 0 = setR σ rOut (flipBit (σ rVal) (σ rIdx)) := by
    funext r
    by_cases h2 : r = cwQ2
    · subst h2; simp [setR_same, setR_other _ _ hOQ.2.1.symm, hQ0.2.1]
    · by_cases h1 : r = cwQ1
      · subst h1; simp [setR_other _ _ h2, setR_same, setR_other _ _ hOQ.1.symm, hQ0.1]
      · by_cases ho : r = rOut
        · subst ho; simp [setR_other _ _ h2, setR_other _ _ h1, ρ3, setR_same]
        · simp [setR_other _ _ h2, setR_other _ _ h1, ρ3, ρ2, ρ1, setR_other _ _ ho]
  rw [hEnd] at hcl2
  have hclB : (6 * ρ3 cwQ1 + 2) + (6 * (setR ρ3 cwQ1 0) cwQ2 + 2) ≤ cb B 20 2 := by
    have h31 : ρ3 cwQ1 ≤ 1 := by
      simp only [ρ3, setR_other _ _ hOQ.1.symm, h2Q1]; dsimp [bit]; split <;> omega
    have h32 : (setR ρ3 cwQ1 0) cwQ2 = 2 ^ σ rIdx := by
      simp [ρ3, setR_other _ _ (by decide : cwQ2 ≠ cwQ1), setR_other _ _ hOQ.2.1.symm, h2Q2]
    rw [h32]
    have hlin := Nat.le_trans (cb_lin (B := B) 6 10 hPowB) (Nat.le_trans (cb_c (c' := 20) (by decide)) (cb_d (d' := 2) (by decide)))
    omega
  refine ((hEx.seq (hPow.seq (hIf.seq (hcl1.seq hcl2)))).mono ?_).out (by simp)
  have h1 := cb_d (B := B) (c := 2000) (d := 2) (d' := 3) (by decide)
  have h2 := cb_d (B := B) (c := 700) (d := 2) (d' := 3) (by decide)
  have h3 := cb_d (B := B) (c := 20) (d := 2) (d' := 3) (by decide)
  unfold cb at *; omega

/-- Compute `setBitVal (ρ rVal) (ρ rIdx) v` into `rOut` (starts at 0), using `cwQ1..cwQ5`. -/
def cwSetBitVal (v : Bool) (rVal rIdx rOut : Rg) : Stmt NR :=
  .seq (cwExtractBit rVal rIdx cwQ1)
    (.seq (cwPow2 rIdx cwQ2)
      (.seq (ifE (.reg cwQ1)
          (if v then setE rOut (.add (.reg rVal) (.reg cwQ2)) else setE rOut (.reg rVal))
          (if v then setE rOut (.reg rVal) else setE rOut (.sub (.reg rVal) (.reg cwQ2))))
        (.seq (clear cwQ1) (clear cwQ2))))

theorem cwSetBitVal_spec {w : List OutSym} (B : Nat) (v : Bool) (rVal rIdx rOut : Rg)
    (hV : rVal ∉ scratch) (hI : rIdx ∉ scratch) (hO : rOut ∉ scratch)
    (hVQ : rVal ≠ cwQ1 ∧ rVal ≠ cwQ2 ∧ rVal ≠ cwQ3 ∧ rVal ≠ cwQ4 ∧ rVal ≠ cwQ5)
    (hIQ : rIdx ≠ cwQ1 ∧ rIdx ≠ cwQ2 ∧ rIdx ≠ cwQ3 ∧ rIdx ≠ cwQ4 ∧ rIdx ≠ cwQ5)
    (hOQ : rOut ≠ cwQ1 ∧ rOut ≠ cwQ2 ∧ rOut ≠ cwQ3 ∧ rOut ≠ cwQ4 ∧ rOut ≠ cwQ5)
    (hOV : rOut ≠ rVal) (hOI : rOut ≠ rIdx)
    (σ : Regs NR) (p : Nat) (hc : Clean σ)
    (hQ0 : σ cwQ1 = 0 ∧ σ cwQ2 = 0 ∧ σ cwQ3 = 0 ∧ σ cwQ4 = 0 ∧ σ cwQ5 = 0)
    (hOut0 : σ rOut = 0)
    (hVB : σ rVal ≤ B) (hPowB : 2 ^ σ rIdx ≤ B) (hSumB : σ rVal + 2 ^ σ rIdx ≤ B) :
    Runs w (cwSetBitVal v rVal rIdx rOut) σ p
      (setR σ rOut (setBitVal (σ rVal) (σ rIdx) v)) p (cb B 4500 3) [] := by
  have h1B : 1 ≤ B := Nat.le_trans (Nat.one_le_pow _ 2 (by decide)) hPowB
  have hIB : σ rIdx ≤ B := Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) hPowB
  have hEx := cwExtractBit_spec (w := w) B rVal rIdx cwQ1 hV hI hIQ.2.1
    (by decide) (by decide) (by decide)
    σ p hc hQ0.1 hQ0.2.1 hQ0.2.2.1 hQ0.2.2.2.1 hQ0.2.2.2.2 hVB hIB
  let bit := if (σ rVal).testBit (σ rIdx) then 1 else 0
  let ρ1 := setR σ cwQ1 bit
  have hc1 : Clean ρ1 := hc.setR cwQ1 (by decide) bit
  have hPow := cwPow2_spec (w := w) B rIdx cwQ2 hI (by decide)
    (by decide) (by decide) hIQ.2.1 ρ1 p hc1
    (by simp [ρ1, setR_other _ _ (by decide : cwQ2 ≠ cwQ1), hQ0.2.1])
    (by simp [ρ1, setR_other _ _ (by decide : cwQ4 ≠ cwQ1), hQ0.2.2.2.1])
    (by simp [ρ1, setR_other _ _ (by decide : cwQ5 ≠ cwQ1), hQ0.2.2.2.2])
    (by simp [ρ1, setR_other _ _ hIQ.1, hIB])
    (by simp [ρ1, setR_other _ _ hIQ.1, hPowB])
  rw [show ρ1 rIdx = σ rIdx by simp [ρ1, setR_other _ _ hIQ.1]] at hPow
  let ρ2 := setR ρ1 cwQ2 (2 ^ σ rIdx)
  have hc2 : Clean ρ2 := hc1.setR cwQ2 (by decide) (2 ^ σ rIdx)
  have h2V : ρ2 rVal = σ rVal := by simp [ρ2, ρ1, setR_other _ _ hVQ.2.1, setR_other _ _ hVQ.1]
  have h2Q1 : ρ2 cwQ1 = bit := by simp [ρ2, ρ1, setR_other _ _ (by decide : cwQ1 ≠ cwQ2), setR_same]
  have h2Q2 : ρ2 cwQ2 = 2 ^ σ rIdx := by simp [ρ2, setR_same]
  have h2O : ρ2 rOut = 0 := by simp [ρ2, ρ1, setR_other _ _ hOQ.2.1, setR_other _ _ hOQ.1, hOut0]
  let ρ3 := setR ρ2 rOut (setBitVal (σ rVal) (σ rIdx) v)
  have hIf : Runs w (ifE (.reg cwQ1)
      (if v then setE rOut (.add (.reg rVal) (.reg cwQ2)) else setE rOut (.reg rVal))
      (if v then setE rOut (.reg rVal) else setE rOut (.sub (.reg rVal) (.reg cwQ2))))
      ρ2 p ρ3 p (cb B 700 2) [] := by
    have hif := ifE_spec (w := w) B (.reg cwQ1)
      (if v then setE rOut (.add (.reg rVal) (.reg cwQ2)) else setE rOut (.reg rVal))
      (if v then setE rOut (.reg rVal) else setE rOut (.sub (.reg rVal) (.reg cwQ2)))
      ρ2 ρ3 p p (cb B 650 2) [] (hc2 rCF (by decide)) hc2.tz
      (fun u hu => not_mem_cf_tmps ((good_reg cwQ1 (by decide)).1 u hu))
      (by simp [Ex.need]) (by simp [Ex.AllLe, h2Q1]; dsimp [bit]; split <;> omega)
      (fun hz => by
        simp only [Ex.eval, h2Q1] at hz
        have hbf : (σ rVal).testBit (σ rIdx) = false := by
          dsimp [bit] at hz; cases h : (σ rVal).testBit (σ rIdx) <;> simp_all
        cases v
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hs := setE_to (w := w) B rOut hO (.reg rVal) (good_reg rVal hV)
            ρ2 p hc2 (by simp [Ex.AllLe, h2V]; omega) h2O
            (setBitVal (σ rVal) (σ rIdx) false)
            (by simp [Ex.eval, h2V, setBitVal_eq_add_sub, hbf])
            (by simp [Ex.cc, Ex.dd])
          exact hs.mono (cb_c (by decide))
        · simp only [↓reduceIte]
          have hs := setE_to (w := w) B rOut hO (.add (.reg rVal) (.reg cwQ2))
            ⟨fun u hu => by simp [Ex.regs] at hu; rcases hu with rfl | rfl; exact hV; decide, by simp [Ex.need]⟩
            ρ2 p hc2 (by simp [Ex.AllLe, Ex.eval, h2V, h2Q2]; omega) h2O
            (setBitVal (σ rVal) (σ rIdx) true)
            (by simp [Ex.eval, h2V, h2Q2, setBitVal_eq_add_sub, hbf])
            (by simp [Ex.cc, Ex.dd])
          exact hs.mono (cb_c (by decide)))
      (fun hnz => by
        simp only [Ex.eval, h2Q1] at hnz
        have hbt : (σ rVal).testBit (σ rIdx) = true := by
          dsimp [bit] at hnz; cases h : (σ rVal).testBit (σ rIdx) <;> simp_all
        cases v
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hs := setE_to (w := w) B rOut hO (.sub (.reg rVal) (.reg cwQ2))
            ⟨fun u hu => by simp [Ex.regs] at hu; rcases hu with rfl | rfl; exact hV; decide, by simp [Ex.need]⟩
            ρ2 p hc2 (by simp [Ex.AllLe, h2V, h2Q2]; omega) h2O
            (setBitVal (σ rVal) (σ rIdx) false)
            (by simp [Ex.eval, h2V, h2Q2, setBitVal_eq_add_sub, hbt])
            (by simp [Ex.cc, Ex.dd])
          exact hs.mono (cb_c (by decide))
        · simp only [↓reduceIte]
          have hs := setE_to (w := w) B rOut hO (.reg rVal) (good_reg rVal hV)
            ρ2 p hc2 (by simp [Ex.AllLe, h2V]; omega) h2O
            (setBitVal (σ rVal) (σ rIdx) true)
            (by simp [Ex.eval, h2V, setBitVal_eq_add_sub, hbt])
            (by simp [Ex.cc, Ex.dd])
          exact hs.mono (cb_c (by decide)))
    refine hif.mono ?_
    have hlin : 6 * B + 6 ≤ cb B 15 2 :=
      Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
    have hcc : cb B (Ex.reg cwQ1).cc (Ex.reg cwQ1).dd ≤ cb B 20 2 := by
      simp only [Ex.cc, Ex.dd]
      exact Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
    unfold cb at *; omega
  have hcl1 := clear_spec (w := w) cwQ1 ρ3 p
  have hcl2 := clear_spec (w := w) cwQ2 (setR ρ3 cwQ1 0) p
  have hEnd : setR (setR ρ3 cwQ1 0) cwQ2 0 = setR σ rOut (setBitVal (σ rVal) (σ rIdx) v) := by
    funext r
    by_cases h2 : r = cwQ2
    · subst h2; simp [setR_same, setR_other _ _ hOQ.2.1.symm, hQ0.2.1]
    · by_cases h1 : r = cwQ1
      · subst h1; simp [setR_other _ _ h2, setR_same, setR_other _ _ hOQ.1.symm, hQ0.1]
      · by_cases ho : r = rOut
        · subst ho; simp [setR_other _ _ h2, setR_other _ _ h1, ρ3, setR_same]
        · simp [setR_other _ _ h2, setR_other _ _ h1, ρ3, ρ2, ρ1, setR_other _ _ ho]
  rw [hEnd] at hcl2
  have hclB : (6 * ρ3 cwQ1 + 2) + (6 * (setR ρ3 cwQ1 0) cwQ2 + 2) ≤ cb B 20 2 := by
    have h31 : ρ3 cwQ1 ≤ 1 := by
      simp only [ρ3, setR_other _ _ hOQ.1.symm, h2Q1]; dsimp [bit]; split <;> omega
    have h32 : (setR ρ3 cwQ1 0) cwQ2 = 2 ^ σ rIdx := by
      simp [ρ3, setR_other _ _ (by decide : cwQ2 ≠ cwQ1), setR_other _ _ hOQ.2.1.symm, h2Q2]
    rw [h32]
    have hlin := Nat.le_trans (cb_lin (B := B) 6 10 hPowB) (Nat.le_trans (cb_c (c' := 20) (by decide)) (cb_d (d' := 2) (by decide)))
    omega
  refine ((hEx.seq (hPow.seq (hIf.seq (hcl1.seq hcl2)))).mono ?_).out (by simp)
  have h1 := cb_d (B := B) (c := 2000) (d := 2) (d' := 3) (by decide)
  have h2 := cb_d (B := B) (c := 700) (d := 2) (d' := 3) (by decide)
  have h3 := cb_d (B := B) (c := 20) (d := 2) (d' := 3) (by decide)
  unfold cb at *; omega


/-! #### Bit-projection & bit-replacement helpers: `cwProjBits`, `cwReplaceBits` -/

private theorem finRange_take_succ {m k : Nat} (hk : k < m) :
    (List.finRange m).take (k + 1) = (List.finRange m).take k ++ [⟨k, hk⟩] := by
  have hlen : k < (List.finRange m).length := by simp [hk]
  rw [List.take_succ_eq_append_getElem hlen]
  simp

private def projScan {m : Nat} (pS pW : Fin m → Bool) (val : Nat) : Nat → Nat × Nat × Nat
  | 0 => (0, 0, 0)
  | k + 1 =>
    let (iW, iS, acc) := projScan pS pW val k
    if hk : k < m then
      let u : Fin m := ⟨k, hk⟩
      if pW u then
        if pS u then
          (iW + 1, iS + 1, if val.testBit iW then acc + 2 ^ iS else acc)
        else (iW + 1, iS, acc)
      else (iW, iS, acc)
    else (iW, iS, acc)

private theorem projScan_props {m : Nat} (pS pW : Fin m → Bool)
    (hsub : ∀ u, pS u = true → pW u = true) (val : Nat) :
    ∀ k, k ≤ m →
      (projScan pS pW val k).1 = (((List.finRange m).take k).filter pW).length ∧
      (projScan pS pW val k).2.1 = (((List.finRange m).take k).filter pS).length ∧
      (projScan pS pW val k).2.2 < 2 ^ (projScan pS pW val k).2.1 ∧
      (∀ j, (projScan pS pW val k).2.2.testBit j =
        match (((List.finRange m).take k).filter pS)[j]? with
        | some w => val.testBit (idxOf ((List.finRange m).filter pW) w)
        | none => false) := by
  intro k; induction k with
  | zero =>
    intro _; refine ⟨rfl, rfl, by simp [projScan], fun j => by simp [projScan]⟩
  | succ k ih =>
    intro hk
    obtain ⟨h1, h2, hlt, htb⟩ := ih (by omega)
    rcases hps : projScan pS pW val k with ⟨iW, iS, acc⟩
    rw [hps] at h1 h2 hlt htb; simp only at h1 h2 hlt htb
    have hkm : k < m := by omega
    let u : Fin m := ⟨k, hkm⟩
    have htake : (List.finRange m).take (k + 1) = (List.finRange m).take k ++ [u] :=
      finRange_take_succ hkm
    have hpW_len : (((List.finRange m).take (k + 1)).filter pW).length =
        (((List.finRange m).take k).filter pW).length + if pW u then 1 else 0 := by
      rw [htake, List.filter_append]; cases h : pW u <;> simp [h]
    have hpS_len : (((List.finRange m).take (k + 1)).filter pS).length =
        (((List.finRange m).take k).filter pS).length + if pS u then 1 else 0 := by
      rw [htake, List.filter_append]; cases h : pS u <;> simp [h]
    unfold projScan
    rw [hps]
    simp only [hkm, ↓reduceDIte]
    cases hW : pW u
    · have hS : pS u = false := by
        cases hs : pS u
        · rfl
        · exact False.elim (by have := hsub u hs; rw [hW] at this; exact Bool.noConfusion this)
      simp only [hW, hS, Bool.false_eq_true, ↓reduceIte] at hpW_len hpS_len ⊢
      refine ⟨by omega, by omega, hlt, fun j => ?_⟩
      rw [htb j, htake, List.filter_append]; simp [hS]
    · simp only [hW, ↓reduceIte] at hpW_len ⊢
      cases hS : pS u
      · simp only [hS, Bool.false_eq_true, ↓reduceIte] at hpS_len ⊢
        refine ⟨by omega, by omega, hlt, fun j => ?_⟩
        rw [htb j, htake, List.filter_append]; simp [hS]
      · simp only [hS, ↓reduceIte] at hpS_len ⊢
        have hidxU : idxOf ((List.finRange m).filter pW) u = iW := by
          rw [idxOf_filter_finRange pW u hW]; exact h1.symm
        have hpow_succ : 2 ^ (iS + 1) = 2 ^ iS + 2 ^ iS := by rw [Nat.pow_succ]; omega
        refine ⟨by omega, by omega, ?_, fun j => ?_⟩
        · split <;> omega
        · rw [htake, List.filter_append]; simp only [List.filter_cons, hS, ↓reduceIte, List.filter_nil]
          by_cases hj : j < (((List.finRange m).take k).filter pS).length
          · rw [List.getElem?_append_left hj]
            split
            · rw [testBit_add_two_pow_of_lt hlt, ite_eq_right (by omega), htb j]
            · exact htb j
          · by_cases hjeq : j = (((List.finRange m).take k).filter pS).length
            · rw [hjeq, List.getElem?_append_right (Nat.le_refl _)]
              simp only [Nat.sub_self, List.getElem?_cons_zero, hidxU]
              cases hv : val.testBit iW
              · simp only [Bool.false_eq_true, ↓reduceIte]
                rw [Nat.testBit_lt_two_pow (by rw [← h2]; exact hlt)]
              · simp only [↓reduceIte]
                rw [testBit_add_two_pow_of_lt hlt, ite_eq_left h2.symm]
            · rw [List.getElem?_append_right (by omega)]
              have hnone : ([u] : List (Fin m))[j - (((List.finRange m).take k).filter pS).length]? = none :=
                List.getElem?_eq_none (by simp; omega)
              rw [hnone]
              split
              · rw [testBit_add_two_pow_of_lt hlt, ite_eq_right (by omega),
                    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))]
              · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))]

private theorem projScan_eq_projBits {m : Nat} (pS pW : Fin m → Bool)
    (hsub : ∀ u, pS u = true → pW u = true) (val : Nat) :
    (projScan pS pW val m).2.2 = projBits ((List.finRange m).filter pS) ((List.finRange m).filter pW) val := by
  have h := (projScan_props pS pW hsub val m (Nat.le_refl m)).2.2.2
  have htm : (List.finRange m).take m = List.finRange m := by
    rw [List.take_of_length_le]; simp
  apply Nat.eq_of_testBit_eq; intro j
  rw [h j, htm, testBit_projBits]
  by_cases hj : j < ((List.finRange m).filter pS).length
  · rw [List.getElem?_eq_getElem hj, dite_eq_left hj]
  · rw [List.getElem?_eq_none (by omega), dite_eq_right hj]

private def replaceScan {m : Nat} (pS pW : Fin m → Bool) (a b' : Nat) : Nat → Nat × Nat × Nat
  | 0 => (0, 0, 0)
  | k + 1 =>
    let (iW, iS, acc) := replaceScan pS pW a b' k
    if hk : k < m then
      let u : Fin m := ⟨k, hk⟩
      if pW u then
        if pS u then
          (iW + 1, iS + 1, if b'.testBit iS then acc + 2 ^ iW else acc)
        else
          (iW + 1, iS, if a.testBit iW then acc + 2 ^ iW else acc)
      else (iW, iS, acc)
    else (iW, iS, acc)

private theorem replaceScan_props {m : Nat} (pS pW : Fin m → Bool)
    (hsub : ∀ u, pS u = true → pW u = true) (a b' : Nat) :
    ∀ k, k ≤ m →
      (replaceScan pS pW a b' k).1 = (((List.finRange m).take k).filter pW).length ∧
      (replaceScan pS pW a b' k).2.1 = (((List.finRange m).take k).filter pS).length ∧
      (replaceScan pS pW a b' k).2.2 < 2 ^ (replaceScan pS pW a b' k).1 ∧
      (∀ j, (replaceScan pS pW a b' k).2.2.testBit j =
        match (((List.finRange m).take k).filter pW)[j]? with
        | some w =>
          if pS w then b'.testBit (idxOf ((List.finRange m).filter pS) w)
          else a.testBit j
        | none => false) := by
  intro k; induction k with
  | zero =>
    intro _; refine ⟨rfl, rfl, by simp [replaceScan], fun j => by simp [replaceScan]⟩
  | succ k ih =>
    intro hk
    obtain ⟨h1, h2, hlt, htb⟩ := ih (by omega)
    rcases hps : replaceScan pS pW a b' k with ⟨iW, iS, acc⟩
    rw [hps] at h1 h2 hlt htb; simp only at h1 h2 hlt htb
    have hkm : k < m := by omega
    let u : Fin m := ⟨k, hkm⟩
    have htake : (List.finRange m).take (k + 1) = (List.finRange m).take k ++ [u] :=
      finRange_take_succ hkm
    have hpW_len : (((List.finRange m).take (k + 1)).filter pW).length =
        (((List.finRange m).take k).filter pW).length + if pW u then 1 else 0 := by
      rw [htake, List.filter_append]; cases h : pW u <;> simp [h]
    have hpS_len : (((List.finRange m).take (k + 1)).filter pS).length =
        (((List.finRange m).take k).filter pS).length + if pS u then 1 else 0 := by
      rw [htake, List.filter_append]; cases h : pS u <;> simp [h]
    unfold replaceScan
    rw [hps]
    simp only [hkm, ↓reduceDIte]
    cases hW : pW u
    · have hS : pS u = false := by
        cases hs : pS u
        · rfl
        · exact False.elim (by have := hsub u hs; rw [hW] at this; exact Bool.noConfusion this)
      simp only [hW, hS, Bool.false_eq_true, ↓reduceIte] at hpW_len hpS_len ⊢
      refine ⟨by omega, by omega, hlt, fun j => ?_⟩
      rw [htb j, htake, List.filter_append]; simp [hW]
    · simp only [hW, ↓reduceIte] at hpW_len ⊢
      have hpow_succ : 2 ^ (iW + 1) = 2 ^ iW + 2 ^ iW := by rw [Nat.pow_succ]; omega
      cases hS : pS u
      · simp only [hS, Bool.false_eq_true, ↓reduceIte] at hpS_len ⊢
        refine ⟨by omega, by omega, ?_, fun j => ?_⟩
        · split <;> omega
        · rw [htake, List.filter_append]; simp only [List.filter_cons, hW, ↓reduceIte, List.filter_nil]
          by_cases hj : j < (((List.finRange m).take k).filter pW).length
          · rw [List.getElem?_append_left hj]
            split
            · rw [testBit_add_two_pow_of_lt hlt, ite_eq_right (by omega), htb j]
            · exact htb j
          · by_cases hjeq : j = (((List.finRange m).take k).filter pW).length
            · rw [hjeq, List.getElem?_append_right (Nat.le_refl _)]
              simp only [Nat.sub_self, List.getElem?_cons_zero, hS, Bool.false_eq_true, ↓reduceIte, ← h1]
              cases ha : a.testBit iW
              · simp only [Bool.false_eq_true, ↓reduceIte]
                rw [Nat.testBit_lt_two_pow hlt]
              · simp only [↓reduceIte]
                rw [testBit_add_two_pow_of_lt hlt, ite_eq_left rfl]
            · rw [List.getElem?_append_right (by omega)]
              have hnone : ([u] : List (Fin m))[j - (((List.finRange m).take k).filter pW).length]? = none :=
                List.getElem?_eq_none (by simp; omega)
              rw [hnone]
              split
              · rw [testBit_add_two_pow_of_lt hlt, ite_eq_right (by omega),
                    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))]
              · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))]
      · simp only [hS, ↓reduceIte] at hpS_len ⊢
        have hidxU : idxOf ((List.finRange m).filter pS) u = iS := by
          rw [idxOf_filter_finRange pS u hS]; exact h2.symm
        refine ⟨by omega, by omega, ?_, fun j => ?_⟩
        · split <;> omega
        · rw [htake, List.filter_append]; simp only [List.filter_cons, hW, ↓reduceIte, List.filter_nil]
          by_cases hj : j < (((List.finRange m).take k).filter pW).length
          · rw [List.getElem?_append_left hj]
            split
            · rw [testBit_add_two_pow_of_lt hlt, ite_eq_right (by omega), htb j]
            · exact htb j
          · by_cases hjeq : j = (((List.finRange m).take k).filter pW).length
            · rw [hjeq, List.getElem?_append_right (Nat.le_refl _)]
              simp only [Nat.sub_self, List.getElem?_cons_zero, hS, ↓reduceIte, hidxU]
              cases hb : b'.testBit iS
              · simp only [Bool.false_eq_true, ↓reduceIte]
                rw [Nat.testBit_lt_two_pow (by rw [← h1]; exact hlt)]
              · simp only [↓reduceIte]
                rw [testBit_add_two_pow_of_lt hlt, ite_eq_left h1.symm]
            · rw [List.getElem?_append_right (by omega)]
              have hnone : ([u] : List (Fin m))[j - (((List.finRange m).take k).filter pW).length]? = none :=
                List.getElem?_eq_none (by simp; omega)
              rw [hnone]
              split
              · rw [testBit_add_two_pow_of_lt hlt, ite_eq_right (by omega),
                    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))]
              · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))]

private theorem replaceScan_eq_replaceBits {m : Nat} (pS pW : Fin m → Bool)
    (hsub : ∀ u, pS u = true → pW u = true) {a b' : Nat}
    (ha : a < 2 ^ ((List.finRange m).filter pW).length) :
    (replaceScan pS pW a b' m).2.2 =
      replaceBits ((List.finRange m).filter pS) ((List.finRange m).filter pW) a b' := by
  let S := (List.finRange m).filter pS
  let W := (List.finRange m).filter pW
  have hsubL : ∀ w ∈ S, w ∈ W := fun w hw => by
    simp only [S, W, List.mem_filter] at hw ⊢
    exact ⟨hw.1, hsub w hw.2⟩
  have hndS : S.Nodup := (List.nodup_finRange m).filter pS
  have hndW : W.Nodup := (List.nodup_finRange m).filter pW
  have h := (replaceScan_props pS pW hsub a b' m (Nat.le_refl m)).2.2.2
  have htm : (List.finRange m).take m = List.finRange m := by
    rw [List.take_of_length_le]; simp
  apply Nat.eq_of_testBit_eq; intro j
  rw [h j, htm]
  change (match W[j]? with
    | some w => if pS w then b'.testBit (idxOf S w) else a.testBit j
    | none => false) = (replaceBits S W a b').testBit j
  by_cases hj : j < W.length
  · rw [List.getElem?_eq_getElem hj]
    let w := W[j]
    have hidxW : idxOf W w = j := idxOf_getElem hndW hj
    cases hs : pS w
    · simp only [w, hs, Bool.false_eq_true, ↓reduceIte]
      have hwNotS : w ∉ S := by simp [S, w, hs]
      have hnot : ∀ u ∈ S, j ≠ idxOf W u := by
        intro u hu hjeq
        have huW : u ∈ W := hsubL u hu
        have hget : W[idxOf W u]'(idxOf_lt_length huW) = u := getElem_idxOf huW
        have hwu : w = u := by simp only [w, hjeq, hget]
        exact hwNotS (hwu ▸ hu)
      exact (testBit_replaceBitsAux_not_mem W b' S 0 a j hnot).symm
    · simp only [w, hs, ↓reduceIte]
      have hwS : w ∈ S := List.mem_filter.mpr ⟨List.mem_finRange w, hs⟩
      have hidxS_lt : idxOf S w < S.length := idxOf_lt_length hwS
      have hgetS : S[idxOf S w]'hidxS_lt = w := getElem_idxOf hwS
      have hmem := testBit_replaceBitsAux_mem hsubL hndS b' 0 a hidxS_lt
      rw [hgetS, hidxW, Nat.zero_add] at hmem
      exact hmem.symm
  · rw [List.getElem?_eq_none (by omega)]
    have hlt := replaceBits_lt hsubL ha b'
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))).symm

/-- Compute `projBits S W (ρ rVal)` into `cwX5` (starts at 0), where
    `S = activeFrontier c (if nextStep then t+1 else t)`, `W = workFrontier c t`.
    Uses `cwX1..cwX4, cwQ1..cwQ5` (all start & end at 0). -/
def cwProjBits (nextStep : Bool) (rVal : Rg) : Stmt NR :=
  .seq (setE cwX2 (.reg rM))
    (.seq (.whileNZ cwX2
      (.seq (.dec cwX2)
        (.seq (cwCheckSingle true cwT cwX1 cwQ5)
          (.seq (ifE (.reg cwQ5) .skip
            (.seq (clear cwQ5)
              (.seq (if nextStep then .seq (.inc cwT) (.seq (cwCheckSingle false cwT cwX1 cwQ5) (.dec cwT))
                     else cwCheckSingle false cwT cwX1 cwQ5)
                (.seq (ifE (.reg cwQ5) .skip
                  (.seq (clear cwQ5)
                    (.seq (cwExtractBit rVal cwX3 cwQ1)
                      (.seq (ifE (.reg cwQ1) .skip
                        (.seq (clear cwQ1)
                          (.seq (cwPow2 cwX4 cwQ2) (move cwQ2 cwX5))))
                        (.inc cwX4)))))
                  (.inc cwX3)))))
            (.inc cwX1)))))
      (.seq (clear cwX1) (.seq (clear cwX3) (clear cwX4))))

/-- Compute `replaceBits S' W (ρ rA) (ρ rBp)` into `cwX5` (starts at 0), where
    `S' = activeFrontier c (t+1)`, `W = workFrontier c t`.
    Uses `cwX1..cwX4, cwQ1..cwQ5` (all start & end at 0). -/
def cwReplaceBits (rA rBp : Rg) : Stmt NR :=
  .seq (setE cwX2 (.reg rM))
    (.seq (.whileNZ cwX2
      (.seq (.dec cwX2)
        (.seq (cwCheckSingle true cwT cwX1 cwQ5)
          (.seq (ifE (.reg cwQ5) .skip
            (.seq (clear cwQ5)
              (.seq (.seq (.inc cwT) (.seq (cwCheckSingle false cwT cwX1 cwQ5) (.dec cwT)))
                (.seq (ifE (.reg cwQ5)
                  (.seq (cwExtractBit rA cwX3 cwQ1)
                    (ifE (.reg cwQ1) .skip
                      (.seq (clear cwQ1) (.seq (cwPow2 cwX3 cwQ2) (move cwQ2 cwX5)))))
                  (.seq (clear cwQ5)
                    (.seq (cwExtractBit rBp cwX4 cwQ1)
                      (.seq (ifE (.reg cwQ1) .skip
                        (.seq (clear cwQ1) (.seq (cwPow2 cwX3 cwQ2) (move cwQ2 cwX5))))
                        (.inc cwX4)))))
                  (.inc cwX3)))))
            (.inc cwX1)))))
      (.seq (clear cwX1) (.seq (clear cwX3) (clear cwX4))))


theorem cwProjBits_spec {n : Nat} (c : QuantumCircuit n) (B : Nat) (nextStep : Bool) (rVal : Rg)
    (hV : rVal ∉ scratch)
    (hVDisj : rVal ≠ cwT ∧ rVal ≠ cwX1 ∧ rVal ≠ cwX2 ∧ rVal ≠ cwX3 ∧ rVal ≠ cwX4 ∧ rVal ≠ cwX5 ∧
              rVal ≠ cwQ1 ∧ rVal ≠ cwQ2 ∧ rVal ≠ cwQ3 ∧ rVal ≠ cwQ4 ∧ rVal ≠ cwQ5 ∧
              rVal ≠ rFL ∧ rVal ≠ rG1 ∧ rVal ≠ rG2 ∧ rVal ≠ rG3 ∧ rVal ≠ rM ∧ rVal ≠ rOQ)
    (σ : Regs NR) (p : Nat) (hc : Clean σ)
    (hM : σ rM = n + c.ancillas) (hOQ : σ rOQ = c.output.val)
    (hScan0 : σ rFL = 0 ∧ σ rG1 = 0 ∧ σ rG2 = 0 ∧ σ rG3 = 0)
    (hQ0 : σ cwQ1 = 0 ∧ σ cwQ2 = 0 ∧ σ cwQ3 = 0 ∧ σ cwQ4 = 0 ∧ σ cwQ5 = 0)
    (hX0 : σ cwX1 = 0 ∧ σ cwX2 = 0 ∧ σ cwX3 = 0 ∧ σ cwX4 = 0 ∧ σ cwX5 = 0)
    (hp : p = (encodeQuantumCircuit c).length)
    (hVB : σ rVal ≤ B)
    (htL : σ cwT < c.gates.length)
    (hB : 2 * (n + c.ancillas) + c.gates.length + σ cwT + 2 ^ cutwidth c + (encodeQuantumCircuit c).length + 30 ≤ B) :
    let S := activeFrontier c (if nextStep then σ cwT + 1 else σ cwT)
    let W := workFrontier c (σ cwT)
    Runs (encodeQuantumCircuit c) (cwProjBits nextStep rVal) σ p
      (setR σ cwX5 (projBits S W (σ rVal))) p (cb B 16000 4) [] := by
  let t := σ cwT
  let tS := if nextStep then t + 1 else t
  let pS := activePred c tS
  let pW := workPred c t
  have hsub : ∀ u, pS u = true → pW u = true := fun u hu => by
    cases nextStep
    · exact (mem_workFrontier c t u).mp (activeFrontier_sub_workFrontier c t u ((mem_activeFrontier c t u).mpr hu))
    · exact (mem_workFrontier c t u).mp (activeFrontier_succ_sub_workFrontier c htL u ((mem_activeFrontier c (t + 1) u).mpr hu))
  have hWleK : (workFrontier c t).length ≤ cutwidth c := workFrontier_le_cutwidth c htL
  have hpowK : 2 ^ (workFrontier c t).length ≤ 2 ^ cutwidth c := Nat.pow_le_pow_right (by decide) hWleK
  have hKpos : 1 ≤ 2 ^ cutwidth c := Nat.one_le_pow _ 2 (by decide)
  have hKle : cutwidth c ≤ 2 ^ cutwidth c := Nat.le_of_lt Nat.lt_two_pow_self
  have hs := setE_to (w := encodeQuantumCircuit c) B cwX2 (by decide) (.reg rM) (good_reg rM (by decide))
    σ p hc (by simp [Ex.AllLe, hM]; omega) hX0.2.1 (n + c.ancillas) (by simp [Ex.eval, hM]) (by simp [Ex.cc, Ex.dd])
  have hloop : ∀ (rem k : Nat), k + rem = n + c.ancillas →
      let st := projScan pS pW (σ rVal) k
      let ρ := setR (setR (setR (setR (setR σ cwX1 k) cwX2 rem) cwX3 st.1) cwX4 st.2.1) cwX5 st.2.2
      let stEnd := projScan pS pW (σ rVal) (n + c.ancillas)
      let ρEnd := setR (setR (setR (setR (setR σ cwX1 (n + c.ancillas)) cwX2 0) cwX3 stEnd.1) cwX4 stEnd.2.1) cwX5 stEnd.2.2
      Runs (encodeQuantumCircuit c)
        (.whileNZ cwX2 (.seq (.dec cwX2)
          (.seq (cwCheckSingle true cwT cwX1 cwQ5)
            (.seq (ifE (.reg cwQ5) .skip
              (.seq (clear cwQ5)
                (.seq (if nextStep then .seq (.inc cwT) (.seq (cwCheckSingle false cwT cwX1 cwQ5) (.dec cwT))
                       else cwCheckSingle false cwT cwX1 cwQ5)
                  (.seq (ifE (.reg cwQ5) .skip
                    (.seq (clear cwQ5)
                      (.seq (cwExtractBit rVal cwX3 cwQ1)
                        (.seq (ifE (.reg cwQ1) .skip
                          (.seq (clear cwQ1)
                            (.seq (cwPow2 cwX4 cwQ2) (move cwQ2 cwX5))))
                          (.inc cwX4)))))
                    (.inc cwX3)))))
              (.inc cwX1)))))
        ρ p ρEnd p (rem * (cb B 14000 3 + 4) + 2) [] := by
    intro rem; induction rem with
    | zero =>
      intro k hk
      have hkeq : k = n + c.ancillas := by omega
      subst hkeq; simp only [Nat.zero_mul, Nat.zero_add]
      exact ⟨2, by omega, Exec.whileZ (by simp (disch := decide) only [setR_other, setR_same])⟩
    | succ rem ih =>
      intro k hk
      have hkm : k < n + c.ancillas := by omega
      obtain ⟨h1, h2, hlt, _⟩ := projScan_props pS pW hsub (σ rVal) k (by omega)
      rcases hps : projScan pS pW (σ rVal) k with ⟨iW, iS, acc⟩
      rw [hps] at h1 h2 hlt; simp only at h1 h2 hlt
      have hiW_le : iW ≤ (workFrontier c t).length := by
        rw [h1]; exact List.Sublist.length_le ((List.take_sublist k _).filter pW)
      have hiS_le : iS ≤ (activeFrontier c tS).length := by
        rw [h2]; exact List.Sublist.length_le ((List.take_sublist k _).filter pS)
      have hS_le_W : (activeFrontier c tS).length ≤ (workFrontier c t).length := by
        have hlen := (projScan_props pS pW hsub (σ rVal) (n + c.ancillas) (Nat.le_refl _))
        have htm : (List.finRange (n + c.ancillas)).take (n + c.ancillas) = List.finRange (n + c.ancillas) := by
          rw [List.take_of_length_le]; simp
        have hsubL : ∀ w ∈ activeFrontier c tS, w ∈ workFrontier c t := fun w hw => by
          simp only [activeFrontier, workFrontier, List.mem_filter] at hw ⊢
          exact ⟨hw.1, hsub w hw.2⟩
        exact List.Nodup.length_le_of_subset ((List.nodup_finRange _).filter _) hsubL
      let ρ := setR (setR (setR (setR (setR σ cwX1 k) cwX2 (rem + 1)) cwX3 iW) cwX4 iS) cwX5 acc
      have hNZ : ρ cwX2 ≠ 0 := by simp (disch := decide) only [ρ, setR_other, setR_same]; omega
      have hdec := Runs.dec (w := encodeQuantumCircuit c) cwX2 ρ p
      have hρ2 : ρ cwX2 = rem + 1 := by simp (disch := decide) only [ρ, setR_other, setR_same]
      rw [hρ2, Nat.add_sub_cancel] at hdec
      let ρ1 := setR (setR (setR (setR (setR σ cwX1 k) cwX2 rem) cwX3 iW) cwX4 iS) cwX5 acc
      have hdEq : setR ρ cwX2 rem = ρ1 := by
        funext r
        by_cases h5 : r = cwX5; · subst h5; simp (disch := decide) only [ρ, ρ1, setR_other, setR_same]
        by_cases h4 : r = cwX4; · subst h4; simp (disch := decide) only [ρ, ρ1, setR_other, setR_same]
        by_cases h3 : r = cwX3; · subst h3; simp (disch := decide) only [ρ, ρ1, setR_other, setR_same]
        by_cases h2' : r = cwX2; · subst h2'; simp [ρ1, setR_other _ _ h5, setR_other _ _ h4, setR_other _ _ h3, setR_same]
        simp [ρ, ρ1, setR_other _ _ h5, setR_other _ _ h4, setR_other _ _ h3, setR_other _ _ h2']
      rw [hdEq] at hdec
      have hc1 : Clean ρ1 :=
        ((((hc.setR cwX1 (by decide) _).setR cwX2 (by decide) _).setR cwX3 (by decide) _).setR cwX4 (by decide) _).setR cwX5 (by decide) _
      have hChkW := cwCheckSingle_spec c B true cwT cwX1 cwQ5 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) ρ1 p hc1
        (by simp (disch := decide) only [ρ1, setR_other, hOQ])
        ⟨by simp (disch := decide) only [ρ1, setR_other, hScan0.1],
         by simp (disch := decide) only [ρ1, setR_other, hScan0.2.1],
         by simp (disch := decide) only [ρ1, setR_other, hScan0.2.2.1],
         by simp (disch := decide) only [ρ1, setR_other, hScan0.2.2.2]⟩
        ⟨by simp (disch := decide) only [ρ1, setR_other, hQ0.1],
         by simp (disch := decide) only [ρ1, setR_other, hQ0.2.1],
         by simp (disch := decide) only [ρ1, setR_other, hQ0.2.2.1],
         by simp (disch := decide) only [ρ1, setR_other, hQ0.2.2.2.1]⟩
        (by simp (disch := decide) only [ρ1, setR_other, hQ0.2.2.2.2])
        (by omega) (by simp (disch := decide) only [ρ1, setR_other, setR_same]; exact hkm)
        (by simp (disch := decide) only [ρ1, setR_other]; omega)
      have h1T : ρ1 cwT = t := by simp (disch := decide) only [ρ1, setR_other]; rfl
      have h1X1 : ρ1 cwX1 = k := by simp (disch := decide) only [ρ1, setR_other, setR_same]
      simp only [↓reduceIte, h1T, h1X1, ← hp] at hChkW
      let u : Fin (n + c.ancillas) := ⟨k, hkm⟩
      have hstep : Runs (encodeQuantumCircuit c)
          (ifE (.reg cwQ5) .skip
            (.seq (clear cwQ5)
              (.seq (if nextStep then .seq (.inc cwT) (.seq (cwCheckSingle false cwT cwX1 cwQ5) (.dec cwT))
                     else cwCheckSingle false cwT cwX1 cwQ5)
                (.seq (ifE (.reg cwQ5) .skip
                  (.seq (clear cwQ5)
                    (.seq (cwExtractBit rVal cwX3 cwQ1)
                      (.seq (ifE (.reg cwQ1) .skip
                        (.seq (clear cwQ1)
                          (.seq (cwPow2 cwX4 cwQ2) (move cwQ2 cwX5))))
                        (.inc cwX4)))))
                  (.inc cwX3)))))
          (setR ρ1 cwQ5 (if pW u then 1 else 0)) p
          (let st1 := projScan pS pW (σ rVal) (k + 1)
           setR (setR (setR (setR (setR σ cwX1 k) cwX2 rem) cwX3 st1.1) cwX4 st1.2.1) cwX5 st1.2.2)
          p (cb B 10000 3) [] := by
        let ρ2 := setR ρ1 cwQ5 (if pW u then 1 else 0)
        have hc2 : Clean ρ2 := hc1.setR cwQ5 (by decide) _
        let st1 := projScan pS pW (σ rVal) (k + 1)
        let ρOut := setR (setR (setR (setR (setR σ cwX1 k) cwX2 rem) cwX3 st1.1) cwX4 st1.2.1) cwX5 st1.2.2
        have hifW := ifE_spec (w := encodeQuantumCircuit c) B (.reg cwQ5) .skip
          (.seq (clear cwQ5)
            (.seq (if nextStep then .seq (.inc cwT) (.seq (cwCheckSingle false cwT cwX1 cwQ5) (.dec cwT))
                   else cwCheckSingle false cwT cwX1 cwQ5)
              (.seq (ifE (.reg cwQ5) .skip
                (.seq (clear cwQ5)
                  (.seq (cwExtractBit rVal cwX3 cwQ1)
                    (.seq (ifE (.reg cwQ1) .skip
                      (.seq (clear cwQ1)
                        (.seq (cwPow2 cwX4 cwQ2) (move cwQ2 cwX5))))
                      (.inc cwX4)))))
                (.inc cwX3))))
          ρ2 ρOut p p (cb B 9900 3) [] (hc2 rCF (by decide)) hc2.tz
          (fun r hr => not_mem_cf_tmps ((good_reg cwQ5 (by decide)).1 r hr))
          (by simp [Ex.need]) (by simp [Ex.AllLe, ρ2, setR_same]; split <;> omega)
          (fun hz => by
            simp only [Ex.eval, ρ2, setR_same] at hz
            have hWf : pW u = false := by cases h : pW u <;> simp_all
            have hEq : ρ2 = ρOut := by
              have hst1 : st1 = (iW, iS, acc) := by
                dsimp only [st1, projScan]; rw [hps]; simp [hkm, u, pW, hWf]
              dsimp only [ρOut]; rw [hst1]
              funext r
              by_cases h5 : r = cwQ5
              · subst h5; simp [ρ2, ρ1, setR_same, hWf]; simp (disch := decide) only [setR_other, hQ0.2.2.2.2]
              · simp [ρ2, ρ1, setR_other _ _ h5]
            rw [hEq]; exact (Runs.skip ρOut p).mono (Nat.zero_le _))
          (fun hnz => by
            simp only [Ex.eval, ρ2, setR_same] at hnz
            have hWt : pW u = true := by cases h : pW u <;> simp_all
            have hcl5 := clear_spec (w := encodeQuantumCircuit c) cwQ5 ρ2 p
            have h2Q5 : ρ2 cwQ5 = 1 := by simp [ρ2, setR_same, hWt]
            rw [h2Q5] at hcl5
            have hclEq : setR ρ2 cwQ5 0 = ρ1 := by
              funext r; by_cases h5 : r = cwQ5
              · subst h5; simp [setR_same]; simp (disch := decide) only [ρ1, setR_other, hQ0.2.2.2.2]
              · simp [ρ2, setR_other _ _ h5]
            rw [hclEq] at hcl5
            -- Check activePred at tS
            have hChkS : Runs (encodeQuantumCircuit c)
                (if nextStep then .seq (.inc cwT) (.seq (cwCheckSingle false cwT cwX1 cwQ5) (.dec cwT))
                 else cwCheckSingle false cwT cwX1 cwQ5)
                ρ1 p (setR ρ1 cwQ5 (if pS u then 1 else 0)) p (cb B 3500 3) [] := by
              cases nextStep
              · simp only [Bool.false_eq_true, ↓reduceIte]
                have hcS := cwCheckSingle_spec c B false cwT cwX1 cwQ5 (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) ρ1 p hc1
                  (by simp (disch := decide) only [ρ1, setR_other, hOQ])
                  ⟨by simp (disch := decide) only [ρ1, setR_other, hScan0.1],
                   by simp (disch := decide) only [ρ1, setR_other, hScan0.2.1],
                   by simp (disch := decide) only [ρ1, setR_other, hScan0.2.2.1],
                   by simp (disch := decide) only [ρ1, setR_other, hScan0.2.2.2]⟩
                  ⟨by simp (disch := decide) only [ρ1, setR_other, hQ0.1],
                   by simp (disch := decide) only [ρ1, setR_other, hQ0.2.1],
                   by simp (disch := decide) only [ρ1, setR_other, hQ0.2.2.1],
                   by simp (disch := decide) only [ρ1, setR_other, hQ0.2.2.2.1]⟩
                  (by simp (disch := decide) only [ρ1, setR_other, hQ0.2.2.2.2])
                  (by omega) (by simp [h1X1]; exact hkm) (by simp [h1T]; omega)
                simp only [Bool.false_eq_true, ↓reduceIte, h1T, h1X1, ← hp] at hcS
                exact hcS.mono (cb_c (c' := 3500) (by decide))
              · simp only [↓reduceIte]
                have hincT := Runs.inc (w := encodeQuantumCircuit c) cwT ρ1 p
                rw [h1T] at hincT
                let ρ1T := setR ρ1 cwT (t + 1)
                have hc1T : Clean ρ1T := hc1.setR cwT (by decide) _
                have hcS := cwCheckSingle_spec c B false cwT cwX1 cwQ5 (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) ρ1T p hc1T
                  (by simp (disch := decide) only [ρ1T, ρ1, setR_other, hOQ])
                  ⟨by simp (disch := decide) only [ρ1T, ρ1, setR_other, hScan0.1],
                   by simp (disch := decide) only [ρ1T, ρ1, setR_other, hScan0.2.1],
                   by simp (disch := decide) only [ρ1T, ρ1, setR_other, hScan0.2.2.1],
                   by simp (disch := decide) only [ρ1T, ρ1, setR_other, hScan0.2.2.2]⟩
                  ⟨by simp (disch := decide) only [ρ1T, ρ1, setR_other, hQ0.1],
                   by simp (disch := decide) only [ρ1T, ρ1, setR_other, hQ0.2.1],
                   by simp (disch := decide) only [ρ1T, ρ1, setR_other, hQ0.2.2.1],
                   by simp (disch := decide) only [ρ1T, ρ1, setR_other, hQ0.2.2.2.1]⟩
                  (by simp (disch := decide) only [ρ1T, ρ1, setR_other, hQ0.2.2.2.2])
                  (by omega) (by simp (disch := decide) only [ρ1T, setR_other, h1X1]; exact hkm)
                  (by simp [ρ1T, setR_same]; omega)
                simp only [Bool.false_eq_true, ↓reduceIte, ρ1T, setR_same, setR_other _ _ (show cwX1 ≠ cwT by decide), h1X1, ← hp] at hcS
                have hdecT := Runs.dec (w := encodeQuantumCircuit c) cwT (setR ρ1T cwQ5 (if pS u then 1 else 0)) p
                have hdecEq : setR (setR ρ1T cwQ5 (if pS u then 1 else 0)) cwT
                    (setR ρ1T cwQ5 (if pS u then 1 else 0) cwT - 1) = setR ρ1 cwQ5 (if pS u then 1 else 0) := by
                  funext r
                  by_cases ht' : r = cwT
                  · subst ht'; simp [ρ1T, setR_same, setR_other _ _ (show cwT ≠ cwQ5 by decide), h1T]
                  · by_cases h5 : r = cwQ5
                    · subst h5; simp [setR_other _ _ ht', setR_same]
                    · simp [ρ1T, setR_other _ _ ht', setR_other _ _ h5]
                rw [hdecEq] at hdecT
                refine ((hincT.seq (hcS.seq hdecT)).mono ?_).out (by simp)
                have h1 := le_cb B 10 3
                unfold cb at *; omega
            -- Branch on activePred
            let ρ3 := setR ρ1 cwQ5 (if pS u then 1 else 0)
            have hc3 : Clean ρ3 := hc1.setR cwQ5 (by decide) _
            let ρMid := setR (setR (setR (setR (setR σ cwX1 k) cwX2 rem) cwX3 iW) cwX4 st1.2.1) cwX5 st1.2.2
            have hifS := ifE_spec (w := encodeQuantumCircuit c) B (.reg cwQ5) .skip
              (.seq (clear cwQ5)
                (.seq (cwExtractBit rVal cwX3 cwQ1)
                  (.seq (ifE (.reg cwQ1) .skip
                    (.seq (clear cwQ1) (.seq (cwPow2 cwX4 cwQ2) (move cwQ2 cwX5))))
                    (.inc cwX4))))
              ρ3 ρMid p p (cb B 6000 3) [] (hc3 rCF (by decide)) hc3.tz
              (fun r hr => not_mem_cf_tmps ((good_reg cwQ5 (by decide)).1 r hr))
              (by simp [Ex.need]) (by simp [Ex.AllLe, ρ3, setR_same]; split <;> omega)
              (fun hzS => by
                simp only [Ex.eval, ρ3, setR_same] at hzS
                have hSf : pS u = false := by cases h : pS u <;> simp_all
                have hst1 : st1 = (iW + 1, iS, acc) := by
                  dsimp only [st1, projScan]; rw [hps]; simp [hkm, u, pW, pS, hWt, hSf]
                have hEq : ρ3 = ρMid := by
                  dsimp only [ρMid]; rw [hst1]
                  funext r
                  by_cases h5 : r = cwQ5
                  · subst h5; simp [ρ3, ρ1, setR_same, hSf]; simp (disch := decide) only [setR_other, hQ0.2.2.2.2]
                  · simp [ρ3, ρ1, setR_other _ _ h5]
                rw [hEq]; exact (Runs.skip ρMid p).mono (Nat.zero_le _))
              (fun hnzS => by
                simp only [Ex.eval, ρ3, setR_same] at hnzS
                have hSt : pS u = true := by cases h : pS u <;> simp_all
                have hst1 : st1 = (iW + 1, iS + 1, if (σ rVal).testBit iW then acc + 2 ^ iS else acc) := by
                  dsimp only [st1, projScan]; rw [hps]; simp [hkm, u, pW, pS, hWt, hSt]
                have hcl5' := clear_spec (w := encodeQuantumCircuit c) cwQ5 ρ3 p
                have h3Q5 : ρ3 cwQ5 = 1 := by simp [ρ3, setR_same, hSt]
                rw [h3Q5] at hcl5'
                have hclEq' : setR ρ3 cwQ5 0 = ρ1 := by
                  funext r; by_cases h5 : r = cwQ5
                  · subst h5; simp [setR_same]; simp (disch := decide) only [ρ1, setR_other, hQ0.2.2.2.2]
                  · simp [ρ3, setR_other _ _ h5]
                rw [hclEq'] at hcl5'
                have h1V : ρ1 rVal = σ rVal := by
                  simp [ρ1, setR_other _ _ hVDisj.2.2.2.2.2.1, setR_other _ _ hVDisj.2.2.2.2.1,
                        setR_other _ _ hVDisj.2.2.2.1, setR_other _ _ hVDisj.2.2.1, setR_other _ _ hVDisj.2.1]
                have h1X3 : ρ1 cwX3 = iW := by simp (disch := decide) only [ρ1, setR_other, setR_same]
                have hEx := cwExtractBit_spec (w := encodeQuantumCircuit c) B rVal cwX3 cwQ1
                  hV (by decide) (by decide) (by decide) (by decide) (by decide)
                  ρ1 p hc1
                  (by simp (disch := decide) only [ρ1, setR_other, hQ0.1])
                  (by simp (disch := decide) only [ρ1, setR_other, hQ0.2.1])
                  (by simp (disch := decide) only [ρ1, setR_other, hQ0.2.2.1])
                  (by simp (disch := decide) only [ρ1, setR_other, hQ0.2.2.2.1])
                  (by simp (disch := decide) only [ρ1, setR_other, hQ0.2.2.2.2])
                  (by rw [h1V]; exact hVB) (by rw [h1X3]; omega)
                rw [h1V, h1X3] at hEx
                let bit := if (σ rVal).testBit iW then 1 else 0
                let ρ4 := setR ρ1 cwQ1 bit
                have hc4 : Clean ρ4 := hc1.setR cwQ1 (by decide) _
                let acc' := if (σ rVal).testBit iW then acc + 2 ^ iS else acc
                let ρ5 := setR (setR (setR (setR (setR σ cwX1 k) cwX2 rem) cwX3 iW) cwX4 iS) cwX5 acc'
                have hiS_lt : iS < (activeFrontier c tS).length := by
                  have : (((List.finRange (n + c.ancillas)).take (k + 1)).filter pS).length ≤
                      (activeFrontier c tS).length :=
                    List.Sublist.length_le ((List.take_sublist (k + 1) _).filter pS)
                  rw [finRange_take_succ hkm, List.filter_append] at this
                  have hst' : pS ⟨k, hkm⟩ = true := hSt
                  simp only [List.filter_cons, hst', ↓reduceIte, List.filter_nil, List.length_append, List.length_cons, List.length_nil] at this
                  omega
                have h2iS_le : 2 ^ iS ≤ B := by
                  have : 2 ^ iS ≤ 2 ^ cutwidth c := Nat.pow_le_pow_right (by decide) (by omega)
                  omega
                have hifBit := ifE_spec (w := encodeQuantumCircuit c) B (.reg cwQ1) .skip
                  (.seq (clear cwQ1) (.seq (cwPow2 cwX4 cwQ2) (move cwQ2 cwX5)))
                  ρ4 ρ5 p p (cb B 2000 3) [] (hc4 rCF (by decide)) hc4.tz
                  (fun r hr => not_mem_cf_tmps ((good_reg cwQ1 (by decide)).1 r hr))
                  (by simp [Ex.need]) (by simp [Ex.AllLe, ρ4, setR_same]; dsimp [bit]; split <;> omega)
                  (fun hzB => by
                    simp only [Ex.eval, ρ4, setR_same] at hzB
                    have hbf : (σ rVal).testBit iW = false := by
                      dsimp [bit] at hzB; cases h : (σ rVal).testBit iW <;> simp_all
                    have hEq : ρ4 = ρ5 := by
                      funext r; by_cases h1' : r = cwQ1
                      · subst h1'; simp [ρ4, ρ5, setR_same, bit, hbf]; simp (disch := decide) only [setR_other, hQ0.1]
                      · simp [ρ4, ρ5, ρ1, setR_other _ _ h1', acc', hbf]
                    rw [hEq]; exact (Runs.skip ρ5 p).mono (Nat.zero_le _))
                  (fun hnzB => by
                    simp only [Ex.eval, ρ4, setR_same] at hnzB
                    have hbt : (σ rVal).testBit iW = true := by
                      dsimp [bit] at hnzB; cases h : (σ rVal).testBit iW <;> simp_all
                    have hcl1 := clear_spec (w := encodeQuantumCircuit c) cwQ1 ρ4 p
                    have h4Q1 : ρ4 cwQ1 = 1 := by simp [ρ4, setR_same, bit, hbt]
                    rw [h4Q1] at hcl1
                    have hcl1Eq : setR ρ4 cwQ1 0 = ρ1 := by
                      funext r; by_cases h1' : r = cwQ1
                      · subst h1'; simp [setR_same]; simp (disch := decide) only [ρ1, setR_other, hQ0.1]
                      · simp [ρ4, setR_other _ _ h1']
                    rw [hcl1Eq] at hcl1
                    have h1X4 : ρ1 cwX4 = iS := by simp (disch := decide) only [ρ1, setR_other, setR_same]
                    have hPow := cwPow2_spec (w := encodeQuantumCircuit c) B cwX4 cwQ2
                      (by decide) (by decide) (by decide) (by decide) (by decide) ρ1 p hc1
                      (by simp (disch := decide) only [ρ1, setR_other, hQ0.2.1])
                      (by simp (disch := decide) only [ρ1, setR_other, hQ0.2.2.2.1])
                      (by simp (disch := decide) only [ρ1, setR_other, hQ0.2.2.2.2])
                      (by rw [h1X4]; omega) (by rw [h1X4]; exact h2iS_le)
                    rw [h1X4] at hPow
                    have hmov := move_spec (w := encodeQuantumCircuit c) cwQ2 cwX5 (by decide)
                      (setR ρ1 cwQ2 (2 ^ iS)) p
                    have hmEq : setR (setR (setR ρ1 cwQ2 (2 ^ iS)) cwQ2 0) cwX5
                        (setR ρ1 cwQ2 (2 ^ iS) cwX5 + setR ρ1 cwQ2 (2 ^ iS) cwQ2) = ρ5 := by
                      funext r
                      by_cases h5 : r = cwX5
                      · subst h5
                        simp only [setR_same, setR_other _ _ (show cwX5 ≠ cwQ2 by decide), ρ5, ρ1, acc', hbt, ↓reduceIte]
                      · by_cases h2' : r = cwQ2
                        · subst h2'; simp [setR_other _ _ h5, setR_same]; simp (disch := decide) only [ρ5, setR_other, hQ0.2.1]
                        · simp [ρ5, ρ1, setR_other _ _ h5, setR_other _ _ h2']
                    rw [hmEq] at hmov
                    refine ((hcl1.seq (hPow.seq hmov)).mono ?_).out (by simp)
                    have hmovB : 6 * setR ρ1 cwQ2 (2 ^ iS) cwQ2 + 2 ≤ cb B 10 3 := by
                      rw [setR_same]
                      exact Nat.le_trans (cb_lin (B := B) 6 2 h2iS_le) (Nat.le_trans (cb_c (c' := 10) (by decide)) (cb_d (d' := 3) (by decide)))
                    have h8 : 6 * 1 + 2 ≤ cb B 10 3 := Nat.le_trans (by decide) (le_cb B 10 3)
                    unfold cb at *; omega)
                have hinc4 := Runs.inc (w := encodeQuantumCircuit c) cwX4 ρ5 p
                have h54 : setR ρ5 cwX4 (ρ5 cwX4 + 1) = ρMid := by
                  dsimp only [ρMid]; rw [hst1]; simp only
                  funext r
                  by_cases h5 : r = cwX5; · subst h5; simp [ρ5, setR_other _ _ (show cwX5 ≠ cwX4 by decide), setR_same, acc']
                  by_cases h4 : r = cwX4; · subst h4; simp [ρ5, setR_other _ _ (show cwX4 ≠ cwX5 by decide), setR_same]
                  simp [ρ5, setR_other _ _ h5, setR_other _ _ h4]
                rw [h54] at hinc4
                refine ((hcl5'.seq (hEx.seq (hifBit.seq hinc4))).mono ?_).out (by simp)
                have hExD : cb B 2000 2 ≤ cb B 2000 3 := cb_d (by decide)
                have hcc : cb B (Ex.reg cwQ1).cc (Ex.reg cwQ1).dd ≤ cb B 20 3 := by
                  simp only [Ex.cc, Ex.dd]; exact Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
                have hlin : 6 * B + 16 ≤ cb B 25 3 :=
                  Nat.le_trans (cb_lin (B := B) 6 16 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
                unfold cb at *; omega)
            have hinc3 := Runs.inc (w := encodeQuantumCircuit c) cwX3 ρMid p
            have h3Eq : setR ρMid cwX3 (ρMid cwX3 + 1) = ρOut := by
              have hst1_1 : st1.1 = iW + 1 := by
                dsimp only [st1, projScan]; rw [hps]; simp [hkm, u, pW, hWt]; split <;> rfl
              dsimp only [ρOut]; rw [hst1_1]
              funext r
              by_cases h5 : r = cwX5; · subst h5; simp (disch := decide) only [ρMid, setR_other, setR_same]
              by_cases h4 : r = cwX4; · subst h4; simp (disch := decide) only [ρMid, setR_other, setR_same]
              by_cases h3 : r = cwX3; · subst h3; simp (disch := decide) only [ρMid, setR_other, setR_same]
              simp [ρMid, setR_other _ _ h5, setR_other _ _ h4, setR_other _ _ h3]
            rw [h3Eq] at hinc3
            refine ((hcl5.seq (hChkS.seq (hifS.seq hinc3))).mono ?_).out (by simp)
            have hcc : cb B (Ex.reg cwQ5).cc (Ex.reg cwQ5).dd ≤ cb B 20 3 := by
              simp only [Ex.cc, Ex.dd]; exact Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
            have hlin : 6 * B + 16 ≤ cb B 25 3 :=
              Nat.le_trans (cb_lin (B := B) 6 16 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
            unfold cb at *; omega)
        refine hifW.mono ?_
        have hcc : cb B (Ex.reg cwQ5).cc (Ex.reg cwQ5).dd ≤ cb B 20 3 := by
          simp only [Ex.cc, Ex.dd]; exact Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
        have hlin : 6 * B + 16 ≤ cb B 25 3 :=
          Nat.le_trans (cb_lin (B := B) 6 16 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
        unfold cb at *; omega
      let st1 := projScan pS pW (σ rVal) (k + 1)
      let ρOut := setR (setR (setR (setR (setR σ cwX1 k) cwX2 rem) cwX3 st1.1) cwX4 st1.2.1) cwX5 st1.2.2
      have hinc1 := Runs.inc (w := encodeQuantumCircuit c) cwX1 ρOut p
      have h1Eq : setR ρOut cwX1 (ρOut cwX1 + 1) =
          setR (setR (setR (setR (setR σ cwX1 (k + 1)) cwX2 rem) cwX3 st1.1) cwX4 st1.2.1) cwX5 st1.2.2 := by
        funext r
        by_cases h5 : r = cwX5; · subst h5; simp [ρOut, setR_other _ _ (show cwX5 ≠ cwX1 by decide), setR_same]
        by_cases h4 : r = cwX4; · subst h4; simp [ρOut, setR_other _ _ (show cwX4 ≠ cwX1 by decide), setR_other _ _ (show cwX4 ≠ cwX5 by decide), setR_same]
        by_cases h3 : r = cwX3; · subst h3; simp [ρOut, setR_other _ _ (show cwX3 ≠ cwX1 by decide), setR_other _ _ (show cwX3 ≠ cwX5 by decide), setR_other _ _ (show cwX3 ≠ cwX4 by decide), setR_same]
        by_cases h2' : r = cwX2; · subst h2'; simp [ρOut, setR_other _ _ (show cwX2 ≠ cwX1 by decide), setR_other _ _ (show cwX2 ≠ cwX5 by decide), setR_other _ _ (show cwX2 ≠ cwX4 by decide), setR_other _ _ (show cwX2 ≠ cwX3 by decide), setR_same]
        by_cases h1' : r = cwX1; · subst h1'; simp [ρOut, setR_other _ _ (show cwX1 ≠ cwX5 by decide), setR_other _ _ (show cwX1 ≠ cwX4 by decide), setR_other _ _ (show cwX1 ≠ cwX3 by decide), setR_other _ _ (show cwX1 ≠ cwX2 by decide), setR_same]
        simp [ρOut, setR_other _ _ h5, setR_other _ _ h4, setR_other _ _ h3, setR_other _ _ h2', setR_other _ _ h1']
      rw [h1Eq] at hinc1
      have hbody := (((hdec.seq (hChkW.seq (hstep.seq hinc1))).mono (C' := cb B 14000 3) (by
        have h1 := le_cb B 10 3
        unfold cb at *; omega)).out (show [] ++ ([] ++ ([] ++ [])) = [] by rfl))
      have hih := ih (k + 1) (by omega)
      obtain ⟨c1, hc1', he1⟩ := hbody
      obtain ⟨c2, hc2', he2⟩ := hih
      refine ⟨c1 + c2 + 4, ?_, .whileS hNZ he1 he2⟩
      rw [Nat.succ_mul]; omega
  -- Combine setE + hloop + clears
  have hL := hloop (n + c.ancillas) 0 (by omega)
  have hInitEq : setR (setR (setR (setR (setR σ cwX1 0) cwX2 (n + c.ancillas)) cwX3 (projScan pS pW (σ rVal) 0).1)
      cwX4 (projScan pS pW (σ rVal) 0).2.1) cwX5 (projScan pS pW (σ rVal) 0).2.2 = setR σ cwX2 (n + c.ancillas) := by
    funext r
    by_cases h5 : r = cwX5; · subst h5; simp [projScan, setR_same, setR_other _ _ (show cwX5 ≠ cwX2 by decide), hX0.2.2.2.2]
    by_cases h4 : r = cwX4; · subst h4; simp [projScan, setR_other _ _ h5, setR_same, setR_other _ _ (show cwX4 ≠ cwX2 by decide), hX0.2.2.2.1]
    by_cases h3 : r = cwX3; · subst h3; simp [projScan, setR_other _ _ h5, setR_other _ _ h4, setR_same, setR_other _ _ (show cwX3 ≠ cwX2 by decide), hX0.2.2.1]
    by_cases h2 : r = cwX2; · subst h2; simp [setR_other _ _ h5, setR_other _ _ h4, setR_other _ _ h3, setR_same]
    by_cases h1 : r = cwX1; · subst h1; simp [setR_other _ _ h5, setR_other _ _ h4, setR_other _ _ h3, setR_other _ _ h2, setR_same, hX0.1]
    simp [setR_other _ _ h5, setR_other _ _ h4, setR_other _ _ h3, setR_other _ _ h2, setR_other _ _ h1]
  dsimp only at hL; rw [hInitEq] at hL
  let stEnd := projScan pS pW (σ rVal) (n + c.ancillas)
  let ρE := setR (setR (setR (setR (setR σ cwX1 (n + c.ancillas)) cwX2 0) cwX3 stEnd.1) cwX4 stEnd.2.1) cwX5 stEnd.2.2
  have hcl1 := clear_spec (w := encodeQuantumCircuit c) cwX1 ρE p
  have hcl3 := clear_spec (w := encodeQuantumCircuit c) cwX3 (setR ρE cwX1 0) p
  have hcl4 := clear_spec (w := encodeQuantumCircuit c) cwX4 (setR (setR ρE cwX1 0) cwX3 0) p
  have hstEnd_eq : stEnd.2.2 = projBits (activeFrontier c tS) (workFrontier c t) (σ rVal) :=
    projScan_eq_projBits pS pW hsub (σ rVal)
  have hEndEq : setR (setR (setR ρE cwX1 0) cwX3 0) cwX4 0 =
      setR σ cwX5 (projBits (activeFrontier c tS) (workFrontier c t) (σ rVal)) := by
    funext r
    by_cases h4 : r = cwX4; · subst h4; simp [setR_same, setR_other _ _ (show cwX4 ≠ cwX5 by decide), hX0.2.2.2.1]
    by_cases h3 : r = cwX3; · subst h3; simp [setR_other _ _ h4, setR_same, setR_other _ _ (show cwX3 ≠ cwX5 by decide), hX0.2.2.1]
    by_cases h1 : r = cwX1; · subst h1; simp [setR_other _ _ h4, setR_other _ _ h3, setR_same, setR_other _ _ (show cwX1 ≠ cwX5 by decide), hX0.1]
    by_cases h5 : r = cwX5; · subst h5; simp [setR_other _ _ h4, setR_other _ _ h3, setR_other _ _ h1, ρE, setR_same, hstEnd_eq]
    by_cases h2 : r = cwX2; · subst h2; simp [setR_other _ _ h4, setR_other _ _ h3, setR_other _ _ h1, ρE, setR_other _ _ h5, setR_same, hX0.2.1]
    simp [setR_other _ _ h4, setR_other _ _ h3, setR_other _ _ h1, ρE, setR_other _ _ h5, setR_other _ _ h2]
  rw [hEndEq] at hcl4
  have hstProps := projScan_props pS pW hsub (σ rVal) (n + c.ancillas) (Nat.le_refl _)
  have hE1 : ρE cwX1 = n + c.ancillas := by
    simp [ρE, setR_other _ _ (show cwX1 ≠ cwX5 by decide), setR_other _ _ (show cwX1 ≠ cwX4 by decide), setR_other _ _ (show cwX1 ≠ cwX3 by decide), setR_other _ _ (show cwX1 ≠ cwX2 by decide), setR_same]
  have hE3 : setR ρE cwX1 0 cwX3 ≤ n + c.ancillas := by
    rw [setR_other _ _ (show cwX3 ≠ cwX1 by decide)]
    simp only [ρE, setR_other _ _ (show cwX3 ≠ cwX5 by decide), setR_other _ _ (show cwX3 ≠ cwX4 by decide), setR_same]
    rw [hstProps.1]; exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  have hE4 : setR (setR ρE cwX1 0) cwX3 0 cwX4 ≤ n + c.ancillas := by
    rw [setR_other _ _ (show cwX4 ≠ cwX3 by decide), setR_other _ _ (show cwX4 ≠ cwX1 by decide)]
    simp only [ρE, setR_other _ _ (show cwX4 ≠ cwX5 by decide), setR_same]
    rw [hstProps.2.1]; exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  refine ((hs.seq (hL.seq (hcl1.seq (hcl3.seq hcl4)))).mono ?_).out (by simp)
  have hmul : (n + c.ancillas) * (cb B 14000 3 + 4) + 2 ≤ cb B 14500 4 := by
    have h4 : 4 ≤ cb B 4 3 := le_cb B 4 3
    have hle1 : cb B 14000 3 + 4 ≤ cb B 14004 3 := by unfold cb at *; omega
    have hle1m : (n + c.ancillas) * (cb B 14000 3 + 4) ≤ (n + c.ancillas) * cb B 14004 3 :=
      Nat.mul_le_mul_left _ hle1
    have hle2 : (n + c.ancillas) * cb B 14004 3 ≤ cb B 14004 4 := by
      calc (n + c.ancillas) * cb B 14004 3
          ≤ (B + 1) * (14004 * (B + 1) ^ 3) := Nat.mul_le_mul_right _ (by omega)
        _ = 14004 * ((B + 1) ^ 3 * (B + 1)) := by rw [Nat.mul_left_comm, Nat.mul_comm (B + 1) ((B + 1) ^ 3)]
        _ = cb B 14004 4 := by unfold cb; rw [Nat.pow_succ (B + 1) 3]
    have h2 : 2 ≤ cb B 2 4 := le_cb B 2 4
    unfold cb at hle1m hle2 h2 ⊢; omega
  have hsD : cb B 620 2 ≤ cb B 620 4 := cb_d (by decide)
  have hclB : (6 * ρE cwX1 + 2) + ((6 * setR ρE cwX1 0 cwX3 + 2) + (6 * setR (setR ρE cwX1 0) cwX3 0 cwX4 + 2)) ≤ cb B 30 4 := by
    have hlin := Nat.le_trans (cb_lin (B := B) 18 6 (show n + c.ancillas ≤ B by omega))
      (Nat.le_trans (cb_c (c' := 30) (by decide)) (cb_d (d' := 4) (by decide)))
    omega
  unfold cb at *; omega


theorem cwReplaceBits_spec {n : Nat} (c : QuantumCircuit n) (B : Nat) (rA rBp : Rg)
    (hA : rA ∉ scratch) (hBp : rBp ∉ scratch)
    (hADisj : rA ≠ cwT ∧ rA ≠ cwX1 ∧ rA ≠ cwX2 ∧ rA ≠ cwX3 ∧ rA ≠ cwX4 ∧ rA ≠ cwX5 ∧
              rA ≠ cwQ1 ∧ rA ≠ cwQ2 ∧ rA ≠ cwQ3 ∧ rA ≠ cwQ4 ∧ rA ≠ cwQ5 ∧
              rA ≠ rFL ∧ rA ≠ rG1 ∧ rA ≠ rG2 ∧ rA ≠ rG3 ∧ rA ≠ rM ∧ rA ≠ rOQ)
    (hBDisj : rBp ≠ cwT ∧ rBp ≠ cwX1 ∧ rBp ≠ cwX2 ∧ rBp ≠ cwX3 ∧ rBp ≠ cwX4 ∧ rBp ≠ cwX5 ∧
              rBp ≠ cwQ1 ∧ rBp ≠ cwQ2 ∧ rBp ≠ cwQ3 ∧ rBp ≠ cwQ4 ∧ rBp ≠ cwQ5 ∧
              rBp ≠ rFL ∧ rBp ≠ rG1 ∧ rBp ≠ rG2 ∧ rBp ≠ rG3 ∧ rBp ≠ rM ∧ rBp ≠ rOQ)
    (σ : Regs NR) (p : Nat) (hc : Clean σ)
    (hM : σ rM = n + c.ancillas) (hOQ : σ rOQ = c.output.val)
    (hScan0 : σ rFL = 0 ∧ σ rG1 = 0 ∧ σ rG2 = 0 ∧ σ rG3 = 0)
    (hQ0 : σ cwQ1 = 0 ∧ σ cwQ2 = 0 ∧ σ cwQ3 = 0 ∧ σ cwQ4 = 0 ∧ σ cwQ5 = 0)
    (hX0 : σ cwX1 = 0 ∧ σ cwX2 = 0 ∧ σ cwX3 = 0 ∧ σ cwX4 = 0 ∧ σ cwX5 = 0)
    (hp : p = (encodeQuantumCircuit c).length)
    (hAlt : σ rA < 2 ^ (workFrontier c (σ cwT)).length)
    (hAB : σ rA ≤ B) (hBpB : σ rBp ≤ B)
    (htL : σ cwT < c.gates.length)
    (hB : 2 * (n + c.ancillas) + c.gates.length + σ cwT + 2 ^ cutwidth c + (encodeQuantumCircuit c).length + 30 ≤ B) :
    let S' := activeFrontier c (σ cwT + 1)
    let W := workFrontier c (σ cwT)
    Runs (encodeQuantumCircuit c) (cwReplaceBits rA rBp) σ p
      (setR σ cwX5 (replaceBits S' W (σ rA) (σ rBp))) p (cb B 16000 4) [] := by
  let t := σ cwT
  let pS := activePred c (t + 1)
  let pW := workPred c t
  have hsub : ∀ u, pS u = true → pW u = true := fun u hu =>
    (mem_workFrontier c t u).mp (activeFrontier_succ_sub_workFrontier c htL u ((mem_activeFrontier c (t + 1) u).mpr hu))
  have hWleK : (workFrontier c t).length ≤ cutwidth c := workFrontier_le_cutwidth c htL
  have hpowK : 2 ^ (workFrontier c t).length ≤ 2 ^ cutwidth c := Nat.pow_le_pow_right (by decide) hWleK
  have hKpos : 1 ≤ 2 ^ cutwidth c := Nat.one_le_pow _ 2 (by decide)
  have hKle : cutwidth c ≤ 2 ^ cutwidth c := Nat.le_of_lt Nat.lt_two_pow_self
  have hs := setE_to (w := encodeQuantumCircuit c) B cwX2 (by decide) (.reg rM) (good_reg rM (by decide))
    σ p hc (by simp [Ex.AllLe, hM]; omega) hX0.2.1 (n + c.ancillas) (by simp [Ex.eval, hM]) (by simp [Ex.cc, Ex.dd])
  have hloop : ∀ (rem k : Nat), k + rem = n + c.ancillas →
      let st := replaceScan pS pW (σ rA) (σ rBp) k
      let ρ := setR (setR (setR (setR (setR σ cwX1 k) cwX2 rem) cwX3 st.1) cwX4 st.2.1) cwX5 st.2.2
      let stEnd := replaceScan pS pW (σ rA) (σ rBp) (n + c.ancillas)
      let ρEnd := setR (setR (setR (setR (setR σ cwX1 (n + c.ancillas)) cwX2 0) cwX3 stEnd.1) cwX4 stEnd.2.1) cwX5 stEnd.2.2
      Runs (encodeQuantumCircuit c)
        (.whileNZ cwX2 (.seq (.dec cwX2)
          (.seq (cwCheckSingle true cwT cwX1 cwQ5)
            (.seq (ifE (.reg cwQ5) .skip
              (.seq (clear cwQ5)
                (.seq (.seq (.inc cwT) (.seq (cwCheckSingle false cwT cwX1 cwQ5) (.dec cwT)))
                  (.seq (ifE (.reg cwQ5)
                    (.seq (cwExtractBit rA cwX3 cwQ1)
                      (ifE (.reg cwQ1) .skip
                        (.seq (clear cwQ1) (.seq (cwPow2 cwX3 cwQ2) (move cwQ2 cwX5)))))
                    (.seq (clear cwQ5)
                      (.seq (cwExtractBit rBp cwX4 cwQ1)
                        (.seq (ifE (.reg cwQ1) .skip
                          (.seq (clear cwQ1) (.seq (cwPow2 cwX3 cwQ2) (move cwQ2 cwX5))))
                          (.inc cwX4)))))
                    (.inc cwX3)))))
              (.inc cwX1)))))
        ρ p ρEnd p (rem * (cb B 14000 3 + 4) + 2) [] := by
    intro rem; induction rem with
    | zero =>
      intro k hk
      have hkeq : k = n + c.ancillas := by omega
      subst hkeq; simp only [Nat.zero_mul, Nat.zero_add]
      exact ⟨2, by omega, Exec.whileZ (by simp (disch := decide) only [setR_other, setR_same])⟩
    | succ rem ih =>
      intro k hk
      have hkm : k < n + c.ancillas := by omega
      obtain ⟨h1, h2, hlt, _⟩ := replaceScan_props pS pW hsub (σ rA) (σ rBp) k (by omega)
      rcases hps : replaceScan pS pW (σ rA) (σ rBp) k with ⟨iW, iS, acc⟩
      rw [hps] at h1 h2 hlt; simp only at h1 h2 hlt
      have hiW_le : iW ≤ (workFrontier c t).length := by
        rw [h1]; exact List.Sublist.length_le ((List.take_sublist k _).filter pW)
      have hiS_le : iS ≤ (activeFrontier c (t + 1)).length := by
        rw [h2]; exact List.Sublist.length_le ((List.take_sublist k _).filter pS)
      have hS_le_W : (activeFrontier c (t + 1)).length ≤ (workFrontier c t).length :=
        List.Nodup.length_le_of_subset ((List.nodup_finRange _).filter _)
          (fun w hw => activeFrontier_succ_sub_workFrontier c htL w hw)
      let ρ := setR (setR (setR (setR (setR σ cwX1 k) cwX2 (rem + 1)) cwX3 iW) cwX4 iS) cwX5 acc
      have hNZ : ρ cwX2 ≠ 0 := by simp (disch := decide) only [ρ, setR_other, setR_same]; omega
      have hdec := Runs.dec (w := encodeQuantumCircuit c) cwX2 ρ p
      have hρ2 : ρ cwX2 = rem + 1 := by simp (disch := decide) only [ρ, setR_other, setR_same]
      rw [hρ2, Nat.add_sub_cancel] at hdec
      let ρ1 := setR (setR (setR (setR (setR σ cwX1 k) cwX2 rem) cwX3 iW) cwX4 iS) cwX5 acc
      have hdEq : setR ρ cwX2 rem = ρ1 := by
        funext r
        by_cases h5 : r = cwX5; · subst h5; simp (disch := decide) only [ρ, ρ1, setR_other, setR_same]
        by_cases h4 : r = cwX4; · subst h4; simp (disch := decide) only [ρ, ρ1, setR_other, setR_same]
        by_cases h3 : r = cwX3; · subst h3; simp (disch := decide) only [ρ, ρ1, setR_other, setR_same]
        by_cases h2' : r = cwX2; · subst h2'; simp [ρ1, setR_other _ _ h5, setR_other _ _ h4, setR_other _ _ h3, setR_same]
        simp [ρ, ρ1, setR_other _ _ h5, setR_other _ _ h4, setR_other _ _ h3, setR_other _ _ h2']
      rw [hdEq] at hdec
      have hc1 : Clean ρ1 :=
        ((((hc.setR cwX1 (by decide) _).setR cwX2 (by decide) _).setR cwX3 (by decide) _).setR cwX4 (by decide) _).setR cwX5 (by decide) _
      have h1T : ρ1 cwT = t := by simp (disch := decide) only [ρ1, setR_other]; rfl
      have h1X1 : ρ1 cwX1 = k := by simp (disch := decide) only [ρ1, setR_other, setR_same]
      have h1X3 : ρ1 cwX3 = iW := by simp (disch := decide) only [ρ1, setR_other, setR_same]
      have h1X4 : ρ1 cwX4 = iS := by simp (disch := decide) only [ρ1, setR_other, setR_same]
      have hChkW := cwCheckSingle_spec c B true cwT cwX1 cwQ5 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) ρ1 p hc1
        (by simp (disch := decide) only [ρ1, setR_other, hOQ])
        ⟨by simp (disch := decide) only [ρ1, setR_other, hScan0.1],
         by simp (disch := decide) only [ρ1, setR_other, hScan0.2.1],
         by simp (disch := decide) only [ρ1, setR_other, hScan0.2.2.1],
         by simp (disch := decide) only [ρ1, setR_other, hScan0.2.2.2]⟩
        ⟨by simp (disch := decide) only [ρ1, setR_other, hQ0.1],
         by simp (disch := decide) only [ρ1, setR_other, hQ0.2.1],
         by simp (disch := decide) only [ρ1, setR_other, hQ0.2.2.1],
         by simp (disch := decide) only [ρ1, setR_other, hQ0.2.2.2.1]⟩
        (by simp (disch := decide) only [ρ1, setR_other, hQ0.2.2.2.2])
        (by omega) (by rw [h1X1]; exact hkm) (by rw [h1T]; omega)
      simp only [↓reduceIte, h1T, h1X1, ← hp] at hChkW
      let u : Fin (n + c.ancillas) := ⟨k, hkm⟩
      let st1 := replaceScan pS pW (σ rA) (σ rBp) (k + 1)
      let ρOut := setR (setR (setR (setR (setR σ cwX1 k) cwX2 rem) cwX3 st1.1) cwX4 st1.2.1) cwX5 st1.2.2
      have hstep : Runs (encodeQuantumCircuit c)
          (ifE (.reg cwQ5) .skip
            (.seq (clear cwQ5)
              (.seq (.seq (.inc cwT) (.seq (cwCheckSingle false cwT cwX1 cwQ5) (.dec cwT)))
                (.seq (ifE (.reg cwQ5)
                  (.seq (cwExtractBit rA cwX3 cwQ1)
                    (ifE (.reg cwQ1) .skip
                      (.seq (clear cwQ1) (.seq (cwPow2 cwX3 cwQ2) (move cwQ2 cwX5)))))
                  (.seq (clear cwQ5)
                    (.seq (cwExtractBit rBp cwX4 cwQ1)
                      (.seq (ifE (.reg cwQ1) .skip
                        (.seq (clear cwQ1) (.seq (cwPow2 cwX3 cwQ2) (move cwQ2 cwX5))))
                        (.inc cwX4)))))
                  (.inc cwX3)))))
          (setR ρ1 cwQ5 (if pW u then 1 else 0)) p ρOut p (cb B 10000 3) [] := by
        let ρ2 := setR ρ1 cwQ5 (if pW u then 1 else 0)
        have hc2 : Clean ρ2 := hc1.setR cwQ5 (by decide) _
        have hifW := ifE_spec (w := encodeQuantumCircuit c) B (.reg cwQ5) .skip
          (.seq (clear cwQ5)
            (.seq (.seq (.inc cwT) (.seq (cwCheckSingle false cwT cwX1 cwQ5) (.dec cwT)))
              (.seq (ifE (.reg cwQ5)
                (.seq (cwExtractBit rA cwX3 cwQ1)
                  (ifE (.reg cwQ1) .skip
                    (.seq (clear cwQ1) (.seq (cwPow2 cwX3 cwQ2) (move cwQ2 cwX5)))))
                (.seq (clear cwQ5)
                  (.seq (cwExtractBit rBp cwX4 cwQ1)
                    (.seq (ifE (.reg cwQ1) .skip
                      (.seq (clear cwQ1) (.seq (cwPow2 cwX3 cwQ2) (move cwQ2 cwX5))))
                      (.inc cwX4)))))
                (.inc cwX3))))
          ρ2 ρOut p p (cb B 9900 3) [] (hc2 rCF (by decide)) hc2.tz
          (fun r hr => not_mem_cf_tmps ((good_reg cwQ5 (by decide)).1 r hr))
          (by simp [Ex.need]) (by simp [Ex.AllLe, ρ2, setR_same]; split <;> omega)
          (fun hz => by
            simp only [Ex.eval, ρ2, setR_same] at hz
            have hWf : pW u = false := by cases h : pW u <;> simp_all
            have hst1 : st1 = (iW, iS, acc) := by
              dsimp only [st1, replaceScan]; rw [hps]; simp [hkm, u, pW, hWf]
            have hEq : ρ2 = ρOut := by
              dsimp only [ρOut]; rw [hst1]; simp only
              funext r; by_cases h5 : r = cwQ5
              · subst h5; simp [ρ2, ρ1, setR_same, hWf]; simp (disch := decide) only [setR_other, hQ0.2.2.2.2]
              · simp [ρ2, ρ1, setR_other _ _ h5]
            rw [hEq]; exact (Runs.skip ρOut p).mono (Nat.zero_le _))
          (fun hnz => by
            simp only [Ex.eval, ρ2, setR_same] at hnz
            have hWt : pW u = true := by cases h : pW u <;> simp_all
            have hiW_lt : iW < (workFrontier c t).length := by
              have : (((List.finRange (n + c.ancillas)).take (k + 1)).filter pW).length ≤
                  (workFrontier c t).length :=
                List.Sublist.length_le ((List.take_sublist (k + 1) _).filter pW)
              rw [finRange_take_succ hkm, List.filter_append] at this
              have hwt' : pW ⟨k, hkm⟩ = true := hWt
              simp only [List.filter_cons, hwt', ↓reduceIte, List.filter_nil, List.length_append, List.length_cons, List.length_nil] at this
              omega
            have h2iW_le : 2 ^ iW ≤ B := by
              have : 2 ^ iW ≤ 2 ^ cutwidth c := Nat.pow_le_pow_right (by decide) (by omega)
              omega
            have hcl5 := clear_spec (w := encodeQuantumCircuit c) cwQ5 ρ2 p
            have h2Q5 : ρ2 cwQ5 = 1 := by simp [ρ2, setR_same, hWt]
            rw [h2Q5] at hcl5
            have hclEq : setR ρ2 cwQ5 0 = ρ1 := by
              funext r; by_cases h5 : r = cwQ5
              · subst h5; simp [setR_same]; simp (disch := decide) only [ρ1, setR_other, hQ0.2.2.2.2]
              · simp [ρ2, setR_other _ _ h5]
            rw [hclEq] at hcl5
            have hincT := Runs.inc (w := encodeQuantumCircuit c) cwT ρ1 p
            rw [h1T] at hincT
            let ρ1T := setR ρ1 cwT (t + 1)
            have hc1T : Clean ρ1T := hc1.setR cwT (by decide) _
            have hcS := cwCheckSingle_spec c B false cwT cwX1 cwQ5 (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) ρ1T p hc1T
              (by simp (disch := decide) only [ρ1T, ρ1, setR_other, hOQ])
              ⟨by simp (disch := decide) only [ρ1T, ρ1, setR_other, hScan0.1],
               by simp (disch := decide) only [ρ1T, ρ1, setR_other, hScan0.2.1],
               by simp (disch := decide) only [ρ1T, ρ1, setR_other, hScan0.2.2.1],
               by simp (disch := decide) only [ρ1T, ρ1, setR_other, hScan0.2.2.2]⟩
              ⟨by simp (disch := decide) only [ρ1T, ρ1, setR_other, hQ0.1],
               by simp (disch := decide) only [ρ1T, ρ1, setR_other, hQ0.2.1],
               by simp (disch := decide) only [ρ1T, ρ1, setR_other, hQ0.2.2.1],
               by simp (disch := decide) only [ρ1T, ρ1, setR_other, hQ0.2.2.2.1]⟩
              (by simp (disch := decide) only [ρ1T, ρ1, setR_other, hQ0.2.2.2.2])
              (by omega) (by simp (disch := decide) only [ρ1T, setR_other, h1X1]; exact hkm)
              (by simp [ρ1T, setR_same]; omega)
            simp only [Bool.false_eq_true, ↓reduceIte, ρ1T, setR_same, setR_other _ _ (show cwX1 ≠ cwT by decide), h1X1, ← hp] at hcS
            have hdecT := Runs.dec (w := encodeQuantumCircuit c) cwT (setR ρ1T cwQ5 (if pS u then 1 else 0)) p
            have hdecEq : setR (setR ρ1T cwQ5 (if pS u then 1 else 0)) cwT
                (setR ρ1T cwQ5 (if pS u then 1 else 0) cwT - 1) = setR ρ1 cwQ5 (if pS u then 1 else 0) := by
              funext r
              by_cases ht' : r = cwT
              · subst ht'; simp [ρ1T, setR_same, setR_other _ _ (show cwT ≠ cwQ5 by decide), h1T]
              · by_cases h5 : r = cwQ5
                · subst h5; simp [setR_other _ _ ht', setR_same]
                · simp [ρ1T, setR_other _ _ ht', setR_other _ _ h5]
            rw [hdecEq] at hdecT
            have hChkS : Runs (encodeQuantumCircuit c)
                (.seq (.inc cwT) (.seq (cwCheckSingle false cwT cwX1 cwQ5) (.dec cwT)))
                ρ1 p (setR ρ1 cwQ5 (if pS u then 1 else 0)) p (cb B 3500 3) [] := by
              refine ((hincT.seq (hcS.seq hdecT)).mono ?_).out (by simp)
              have h1 := le_cb B 10 3
              unfold cb at *; omega
            let ρ3 := setR ρ1 cwQ5 (if pS u then 1 else 0)
            have hc3 : Clean ρ3 := hc1.setR cwQ5 (by decide) _
            let ρMid := setR (setR (setR (setR (setR σ cwX1 k) cwX2 rem) cwX3 iW) cwX4 st1.2.1) cwX5 st1.2.2
            have h1A : ρ1 rA = σ rA := by
              simp [ρ1, setR_other _ _ hADisj.2.2.2.2.2.1, setR_other _ _ hADisj.2.2.2.2.1,
                    setR_other _ _ hADisj.2.2.2.1, setR_other _ _ hADisj.2.2.1, setR_other _ _ hADisj.2.1]
            have h1Bp : ρ1 rBp = σ rBp := by
              simp [ρ1, setR_other _ _ hBDisj.2.2.2.2.2.1, setR_other _ _ hBDisj.2.2.2.2.1,
                    setR_other _ _ hBDisj.2.2.2.1, setR_other _ _ hBDisj.2.2.1, setR_other _ _ hBDisj.2.1]
            have hifS := ifE_spec (w := encodeQuantumCircuit c) B (.reg cwQ5)
              (.seq (cwExtractBit rA cwX3 cwQ1)
                (ifE (.reg cwQ1) .skip
                  (.seq (clear cwQ1) (.seq (cwPow2 cwX3 cwQ2) (move cwQ2 cwX5)))))
              (.seq (clear cwQ5)
                (.seq (cwExtractBit rBp cwX4 cwQ1)
                  (.seq (ifE (.reg cwQ1) .skip
                    (.seq (clear cwQ1) (.seq (cwPow2 cwX3 cwQ2) (move cwQ2 cwX5))))
                    (.inc cwX4))))
              ρ3 ρMid p p (cb B 6000 3) [] (hc3 rCF (by decide)) hc3.tz
              (fun r hr => not_mem_cf_tmps ((good_reg cwQ5 (by decide)).1 r hr))
              (by simp [Ex.need]) (by simp [Ex.AllLe, ρ3, setR_same]; split <;> omega)
              (fun hzS => by
                simp only [Ex.eval, ρ3, setR_same] at hzS
                have hSf : pS u = false := by cases h : pS u <;> simp_all
                have hst1 : st1 = (iW + 1, iS, if (σ rA).testBit iW then acc + 2 ^ iW else acc) := by
                  dsimp only [st1, replaceScan]; rw [hps]; simp [hkm, u, pW, pS, hWt, hSf]
                have h3eq1 : ρ3 = ρ1 := by
                  funext r; by_cases h5 : r = cwQ5
                  · subst h5; simp [ρ3, setR_same, hSf]; simp (disch := decide) only [ρ1, setR_other, hQ0.2.2.2.2]
                  · simp [ρ3, setR_other _ _ h5]
                rw [h3eq1]
                have hEx := cwExtractBit_spec (w := encodeQuantumCircuit c) B rA cwX3 cwQ1
                  hA (by decide) (by decide) (by decide) (by decide) (by decide)
                  ρ1 p hc1
                  (by simp (disch := decide) only [ρ1, setR_other, hQ0.1])
                  (by simp (disch := decide) only [ρ1, setR_other, hQ0.2.1])
                  (by simp (disch := decide) only [ρ1, setR_other, hQ0.2.2.1])
                  (by simp (disch := decide) only [ρ1, setR_other, hQ0.2.2.2.1])
                  (by simp (disch := decide) only [ρ1, setR_other, hQ0.2.2.2.2])
                  (by rw [h1A]; exact hAB) (by rw [h1X3]; omega)
                rw [h1A, h1X3] at hEx
                let bit := if (σ rA).testBit iW then 1 else 0
                let ρ4 := setR ρ1 cwQ1 bit
                have hc4 : Clean ρ4 := hc1.setR cwQ1 (by decide) _
                have hifBit := ifE_spec (w := encodeQuantumCircuit c) B (.reg cwQ1) .skip
                  (.seq (clear cwQ1) (.seq (cwPow2 cwX3 cwQ2) (move cwQ2 cwX5)))
                  ρ4 ρMid p p (cb B 2000 3) [] (hc4 rCF (by decide)) hc4.tz
                  (fun r hr => not_mem_cf_tmps ((good_reg cwQ1 (by decide)).1 r hr))
                  (by simp [Ex.need]) (by simp [Ex.AllLe, ρ4, setR_same]; dsimp [bit]; split <;> omega)
                  (fun hzB => by
                    simp only [Ex.eval, ρ4, setR_same] at hzB
                    have hbf : (σ rA).testBit iW = false := by
                      dsimp [bit] at hzB; cases h : (σ rA).testBit iW <;> simp_all
                    have hEq : ρ4 = ρMid := by
                      dsimp only [ρMid]; rw [hst1]; simp only [hbf, Bool.false_eq_true, ↓reduceIte]
                      funext r; by_cases h1' : r = cwQ1
                      · subst h1'; simp [ρ4, setR_same, bit, hbf]; simp (disch := decide) only [setR_other, hQ0.1]
                      · simp [ρ4, ρ1, setR_other _ _ h1']
                    rw [hEq]; exact (Runs.skip ρMid p).mono (Nat.zero_le _))
                  (fun hnzB => by
                    simp only [Ex.eval, ρ4, setR_same] at hnzB
                    have hbt : (σ rA).testBit iW = true := by
                      dsimp [bit] at hnzB; cases h : (σ rA).testBit iW <;> simp_all
                    have hcl1 := clear_spec (w := encodeQuantumCircuit c) cwQ1 ρ4 p
                    have h4Q1 : ρ4 cwQ1 = 1 := by simp [ρ4, setR_same, bit, hbt]
                    rw [h4Q1] at hcl1
                    have hcl1Eq : setR ρ4 cwQ1 0 = ρ1 := by
                      funext r; by_cases h1' : r = cwQ1
                      · subst h1'; simp [setR_same]; simp (disch := decide) only [ρ1, setR_other, hQ0.1]
                      · simp [ρ4, setR_other _ _ h1']
                    rw [hcl1Eq] at hcl1
                    have hPow := cwPow2_spec (w := encodeQuantumCircuit c) B cwX3 cwQ2
                      (by decide) (by decide) (by decide) (by decide) (by decide) ρ1 p hc1
                      (by simp (disch := decide) only [ρ1, setR_other, hQ0.2.1])
                      (by simp (disch := decide) only [ρ1, setR_other, hQ0.2.2.2.1])
                      (by simp (disch := decide) only [ρ1, setR_other, hQ0.2.2.2.2])
                      (by rw [h1X3]; omega) (by rw [h1X3]; exact h2iW_le)
                    rw [h1X3] at hPow
                    have hmov := move_spec (w := encodeQuantumCircuit c) cwQ2 cwX5 (by decide)
                      (setR ρ1 cwQ2 (2 ^ iW)) p
                    have hmEq : setR (setR (setR ρ1 cwQ2 (2 ^ iW)) cwQ2 0) cwX5
                        (setR ρ1 cwQ2 (2 ^ iW) cwX5 + setR ρ1 cwQ2 (2 ^ iW) cwQ2) = ρMid := by
                      dsimp only [ρMid]; rw [hst1]; simp only [hbt, ↓reduceIte]
                      funext r
                      by_cases h5 : r = cwX5
                      · subst h5; simp only [setR_same, setR_other _ _ (show cwX5 ≠ cwQ2 by decide), ρ1]
                      · by_cases h2' : r = cwQ2
                        · subst h2'; simp [setR_other _ _ h5, setR_same]; simp (disch := decide) only [setR_other, hQ0.2.1]
                        · simp [ρ1, setR_other _ _ h5, setR_other _ _ h2']
                    rw [hmEq] at hmov
                    refine ((hcl1.seq (hPow.seq hmov)).mono ?_).out (by simp)
                    have hmovB : 6 * setR ρ1 cwQ2 (2 ^ iW) cwQ2 + 2 ≤ cb B 10 3 := by
                      rw [setR_same]
                      exact Nat.le_trans (cb_lin (B := B) 6 2 h2iW_le) (Nat.le_trans (cb_c (c' := 10) (by decide)) (cb_d (d' := 3) (by decide)))
                    have h8 : 6 * 1 + 2 ≤ cb B 10 3 := Nat.le_trans (by decide) (le_cb B 10 3)
                    unfold cb at *; omega)
                refine ((hEx.seq hifBit).mono ?_).out (by simp)
                have hExD : cb B 2000 2 ≤ cb B 2000 3 := cb_d (by decide)
                have hcc : cb B (Ex.reg cwQ1).cc (Ex.reg cwQ1).dd ≤ cb B 20 3 := by
                  simp only [Ex.cc, Ex.dd]; exact Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
                have hlin : 6 * B + 16 ≤ cb B 25 3 :=
                  Nat.le_trans (cb_lin (B := B) 6 16 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
                unfold cb at *; omega)
              (fun hnzS => by
                simp only [Ex.eval, ρ3, setR_same] at hnzS
                have hSt : pS u = true := by cases h : pS u <;> simp_all
                have hst1 : st1 = (iW + 1, iS + 1, if (σ rBp).testBit iS then acc + 2 ^ iW else acc) := by
                  dsimp only [st1, replaceScan]; rw [hps]; simp [hkm, u, pW, pS, hWt, hSt]
                have hcl5' := clear_spec (w := encodeQuantumCircuit c) cwQ5 ρ3 p
                have h3Q5 : ρ3 cwQ5 = 1 := by simp [ρ3, setR_same, hSt]
                rw [h3Q5] at hcl5'
                have hclEq' : setR ρ3 cwQ5 0 = ρ1 := by
                  funext r; by_cases h5 : r = cwQ5
                  · subst h5; simp [setR_same]; simp (disch := decide) only [ρ1, setR_other, hQ0.2.2.2.2]
                  · simp [ρ3, setR_other _ _ h5]
                rw [hclEq'] at hcl5'
                have hEx := cwExtractBit_spec (w := encodeQuantumCircuit c) B rBp cwX4 cwQ1
                  hBp (by decide) (by decide) (by decide) (by decide) (by decide)
                  ρ1 p hc1
                  (by simp (disch := decide) only [ρ1, setR_other, hQ0.1])
                  (by simp (disch := decide) only [ρ1, setR_other, hQ0.2.1])
                  (by simp (disch := decide) only [ρ1, setR_other, hQ0.2.2.1])
                  (by simp (disch := decide) only [ρ1, setR_other, hQ0.2.2.2.1])
                  (by simp (disch := decide) only [ρ1, setR_other, hQ0.2.2.2.2])
                  (by rw [h1Bp]; exact hBpB) (by rw [h1X4]; omega)
                rw [h1Bp, h1X4] at hEx
                let bit := if (σ rBp).testBit iS then 1 else 0
                let ρ4 := setR ρ1 cwQ1 bit
                have hc4 : Clean ρ4 := hc1.setR cwQ1 (by decide) _
                let acc' := if (σ rBp).testBit iS then acc + 2 ^ iW else acc
                let ρ5 := setR (setR (setR (setR (setR σ cwX1 k) cwX2 rem) cwX3 iW) cwX4 iS) cwX5 acc'
                have hifBit := ifE_spec (w := encodeQuantumCircuit c) B (.reg cwQ1) .skip
                  (.seq (clear cwQ1) (.seq (cwPow2 cwX3 cwQ2) (move cwQ2 cwX5)))
                  ρ4 ρ5 p p (cb B 2000 3) [] (hc4 rCF (by decide)) hc4.tz
                  (fun r hr => not_mem_cf_tmps ((good_reg cwQ1 (by decide)).1 r hr))
                  (by simp [Ex.need]) (by simp [Ex.AllLe, ρ4, setR_same]; dsimp [bit]; split <;> omega)
                  (fun hzB => by
                    simp only [Ex.eval, ρ4, setR_same] at hzB
                    have hbf : (σ rBp).testBit iS = false := by
                      dsimp [bit] at hzB; cases h : (σ rBp).testBit iS <;> simp_all
                    have hEq : ρ4 = ρ5 := by
                      funext r; by_cases h1' : r = cwQ1
                      · subst h1'; simp [ρ4, ρ5, setR_same, bit, hbf]; simp (disch := decide) only [setR_other, hQ0.1]
                      · simp [ρ4, ρ5, ρ1, setR_other _ _ h1', acc', hbf]
                    rw [hEq]; exact (Runs.skip ρ5 p).mono (Nat.zero_le _))
                  (fun hnzB => by
                    simp only [Ex.eval, ρ4, setR_same] at hnzB
                    have hbt : (σ rBp).testBit iS = true := by
                      dsimp [bit] at hnzB; cases h : (σ rBp).testBit iS <;> simp_all
                    have hcl1 := clear_spec (w := encodeQuantumCircuit c) cwQ1 ρ4 p
                    have h4Q1 : ρ4 cwQ1 = 1 := by simp [ρ4, setR_same, bit, hbt]
                    rw [h4Q1] at hcl1
                    have hcl1Eq : setR ρ4 cwQ1 0 = ρ1 := by
                      funext r; by_cases h1' : r = cwQ1
                      · subst h1'; simp [setR_same]; simp (disch := decide) only [ρ1, setR_other, hQ0.1]
                      · simp [ρ4, setR_other _ _ h1']
                    rw [hcl1Eq] at hcl1
                    have hPow := cwPow2_spec (w := encodeQuantumCircuit c) B cwX3 cwQ2
                      (by decide) (by decide) (by decide) (by decide) (by decide) ρ1 p hc1
                      (by simp (disch := decide) only [ρ1, setR_other, hQ0.2.1])
                      (by simp (disch := decide) only [ρ1, setR_other, hQ0.2.2.2.1])
                      (by simp (disch := decide) only [ρ1, setR_other, hQ0.2.2.2.2])
                      (by rw [h1X3]; omega) (by rw [h1X3]; exact h2iW_le)
                    rw [h1X3] at hPow
                    have hmov := move_spec (w := encodeQuantumCircuit c) cwQ2 cwX5 (by decide)
                      (setR ρ1 cwQ2 (2 ^ iW)) p
                    have hmEq : setR (setR (setR ρ1 cwQ2 (2 ^ iW)) cwQ2 0) cwX5
                        (setR ρ1 cwQ2 (2 ^ iW) cwX5 + setR ρ1 cwQ2 (2 ^ iW) cwQ2) = ρ5 := by
                      funext r
                      by_cases h5 : r = cwX5
                      · subst h5; simp only [setR_same, setR_other _ _ (show cwX5 ≠ cwQ2 by decide), ρ5, ρ1, acc', hbt, ↓reduceIte]
                      · by_cases h2' : r = cwQ2
                        · subst h2'; simp [setR_other _ _ h5, setR_same]; simp (disch := decide) only [ρ5, setR_other, hQ0.2.1]
                        · simp [ρ5, ρ1, setR_other _ _ h5, setR_other _ _ h2']
                    rw [hmEq] at hmov
                    refine ((hcl1.seq (hPow.seq hmov)).mono ?_).out (by simp)
                    have hmovB : 6 * setR ρ1 cwQ2 (2 ^ iW) cwQ2 + 2 ≤ cb B 10 3 := by
                      rw [setR_same]
                      exact Nat.le_trans (cb_lin (B := B) 6 2 h2iW_le) (Nat.le_trans (cb_c (c' := 10) (by decide)) (cb_d (d' := 3) (by decide)))
                    have h8 : 6 * 1 + 2 ≤ cb B 10 3 := Nat.le_trans (by decide) (le_cb B 10 3)
                    unfold cb at *; omega)
                have hinc4 := Runs.inc (w := encodeQuantumCircuit c) cwX4 ρ5 p
                have h54 : setR ρ5 cwX4 (ρ5 cwX4 + 1) = ρMid := by
                  dsimp only [ρMid]; rw [hst1]; simp only
                  funext r
                  by_cases h5 : r = cwX5; · subst h5; simp [ρ5, setR_other _ _ (show cwX5 ≠ cwX4 by decide), setR_same, acc']
                  by_cases h4 : r = cwX4; · subst h4; simp [ρ5, setR_other _ _ (show cwX4 ≠ cwX5 by decide), setR_same]
                  simp [ρ5, setR_other _ _ h5, setR_other _ _ h4]
                rw [h54] at hinc4
                refine ((hcl5'.seq (hEx.seq (hifBit.seq hinc4))).mono ?_).out (by simp)
                have hExD : cb B 2000 2 ≤ cb B 2000 3 := cb_d (by decide)
                have hcc : cb B (Ex.reg cwQ1).cc (Ex.reg cwQ1).dd ≤ cb B 20 3 := by
                  simp only [Ex.cc, Ex.dd]; exact Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
                have hlin : 6 * B + 16 ≤ cb B 25 3 :=
                  Nat.le_trans (cb_lin (B := B) 6 16 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
                unfold cb at *; omega)
            have hinc3 := Runs.inc (w := encodeQuantumCircuit c) cwX3 ρMid p
            have h3Eq : setR ρMid cwX3 (ρMid cwX3 + 1) = ρOut := by
              have hst1_1 : st1.1 = iW + 1 := by
                dsimp only [st1, replaceScan]; rw [hps]; simp [hkm, u, pW, hWt]; split <;> rfl
              dsimp only [ρOut]; rw [hst1_1]
              funext r
              by_cases h5 : r = cwX5; · subst h5; simp (disch := decide) only [ρMid, setR_other, setR_same]
              by_cases h4 : r = cwX4; · subst h4; simp (disch := decide) only [ρMid, setR_other, setR_same]
              by_cases h3 : r = cwX3; · subst h3; simp (disch := decide) only [ρMid, setR_other, setR_same]
              simp [ρMid, setR_other _ _ h5, setR_other _ _ h4, setR_other _ _ h3]
            rw [h3Eq] at hinc3
            refine ((hcl5.seq (hChkS.seq (hifS.seq hinc3))).mono ?_).out (by simp)
            have hcc : cb B (Ex.reg cwQ5).cc (Ex.reg cwQ5).dd ≤ cb B 20 3 := by
              simp only [Ex.cc, Ex.dd]; exact Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
            have hlin : 6 * B + 16 ≤ cb B 25 3 :=
              Nat.le_trans (cb_lin (B := B) 6 16 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
            unfold cb at *; omega)
        refine hifW.mono ?_
        have hcc : cb B (Ex.reg cwQ5).cc (Ex.reg cwQ5).dd ≤ cb B 20 3 := by
          simp only [Ex.cc, Ex.dd]; exact Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
        have hlin : 6 * B + 16 ≤ cb B 25 3 :=
          Nat.le_trans (cb_lin (B := B) 6 16 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
        unfold cb at *; omega
      have hinc1 := Runs.inc (w := encodeQuantumCircuit c) cwX1 ρOut p
      have h1Eq : setR ρOut cwX1 (ρOut cwX1 + 1) =
          setR (setR (setR (setR (setR σ cwX1 (k + 1)) cwX2 rem) cwX3 st1.1) cwX4 st1.2.1) cwX5 st1.2.2 := by
        funext r
        by_cases h5 : r = cwX5; · subst h5; simp [ρOut, setR_other _ _ (show cwX5 ≠ cwX1 by decide), setR_same]
        by_cases h4 : r = cwX4; · subst h4; simp [ρOut, setR_other _ _ (show cwX4 ≠ cwX1 by decide), setR_other _ _ (show cwX4 ≠ cwX5 by decide), setR_same]
        by_cases h3 : r = cwX3; · subst h3; simp [ρOut, setR_other _ _ (show cwX3 ≠ cwX1 by decide), setR_other _ _ (show cwX3 ≠ cwX5 by decide), setR_other _ _ (show cwX3 ≠ cwX4 by decide), setR_same]
        by_cases h2' : r = cwX2; · subst h2'; simp [ρOut, setR_other _ _ (show cwX2 ≠ cwX1 by decide), setR_other _ _ (show cwX2 ≠ cwX5 by decide), setR_other _ _ (show cwX2 ≠ cwX4 by decide), setR_other _ _ (show cwX2 ≠ cwX3 by decide), setR_same]
        by_cases h1' : r = cwX1; · subst h1'; simp [ρOut, setR_other _ _ (show cwX1 ≠ cwX5 by decide), setR_other _ _ (show cwX1 ≠ cwX4 by decide), setR_other _ _ (show cwX1 ≠ cwX3 by decide), setR_other _ _ (show cwX1 ≠ cwX2 by decide), setR_same]
        simp [ρOut, setR_other _ _ h5, setR_other _ _ h4, setR_other _ _ h3, setR_other _ _ h2', setR_other _ _ h1']
      rw [h1Eq] at hinc1
      have hbody := (((hdec.seq (hChkW.seq (hstep.seq hinc1))).mono (C' := cb B 14000 3) (by
        have h1 := le_cb B 10 3
        unfold cb at *; omega)).out (show [] ++ ([] ++ ([] ++ [])) = [] by rfl))
      have hih := ih (k + 1) (by omega)
      obtain ⟨c1, hc1', he1⟩ := hbody
      obtain ⟨c2, hc2', he2⟩ := hih
      refine ⟨c1 + c2 + 4, ?_, .whileS hNZ he1 he2⟩
      rw [Nat.succ_mul]; omega
  have hL := hloop (n + c.ancillas) 0 (by omega)
  have hInitEq : setR (setR (setR (setR (setR σ cwX1 0) cwX2 (n + c.ancillas)) cwX3 (replaceScan pS pW (σ rA) (σ rBp) 0).1)
      cwX4 (replaceScan pS pW (σ rA) (σ rBp) 0).2.1) cwX5 (replaceScan pS pW (σ rA) (σ rBp) 0).2.2 = setR σ cwX2 (n + c.ancillas) := by
    funext r
    by_cases h5 : r = cwX5; · subst h5; simp [replaceScan, setR_same, setR_other _ _ (show cwX5 ≠ cwX2 by decide), hX0.2.2.2.2]
    by_cases h4 : r = cwX4; · subst h4; simp [replaceScan, setR_other _ _ h5, setR_same, setR_other _ _ (show cwX4 ≠ cwX2 by decide), hX0.2.2.2.1]
    by_cases h3 : r = cwX3; · subst h3; simp [replaceScan, setR_other _ _ h5, setR_other _ _ h4, setR_same, setR_other _ _ (show cwX3 ≠ cwX2 by decide), hX0.2.2.1]
    by_cases h2 : r = cwX2; · subst h2; simp [setR_other _ _ h5, setR_other _ _ h4, setR_other _ _ h3, setR_same]
    by_cases h1 : r = cwX1; · subst h1; simp [setR_other _ _ h5, setR_other _ _ h4, setR_other _ _ h3, setR_other _ _ h2, setR_same, hX0.1]
    simp [setR_other _ _ h5, setR_other _ _ h4, setR_other _ _ h3, setR_other _ _ h2, setR_other _ _ h1]
  dsimp only at hL; rw [hInitEq] at hL
  let stEnd := replaceScan pS pW (σ rA) (σ rBp) (n + c.ancillas)
  let ρE := setR (setR (setR (setR (setR σ cwX1 (n + c.ancillas)) cwX2 0) cwX3 stEnd.1) cwX4 stEnd.2.1) cwX5 stEnd.2.2
  have hcl1 := clear_spec (w := encodeQuantumCircuit c) cwX1 ρE p
  have hcl3 := clear_spec (w := encodeQuantumCircuit c) cwX3 (setR ρE cwX1 0) p
  have hcl4 := clear_spec (w := encodeQuantumCircuit c) cwX4 (setR (setR ρE cwX1 0) cwX3 0) p
  have hstEnd_eq : stEnd.2.2 = replaceBits (activeFrontier c (t + 1)) (workFrontier c t) (σ rA) (σ rBp) :=
    replaceScan_eq_replaceBits pS pW hsub hAlt
  have hEndEq : setR (setR (setR ρE cwX1 0) cwX3 0) cwX4 0 =
      setR σ cwX5 (replaceBits (activeFrontier c (t + 1)) (workFrontier c t) (σ rA) (σ rBp)) := by
    funext r
    by_cases h4 : r = cwX4; · subst h4; simp [setR_same, setR_other _ _ (show cwX4 ≠ cwX5 by decide), hX0.2.2.2.1]
    by_cases h3 : r = cwX3; · subst h3; simp [setR_other _ _ h4, setR_same, setR_other _ _ (show cwX3 ≠ cwX5 by decide), hX0.2.2.1]
    by_cases h1 : r = cwX1; · subst h1; simp [setR_other _ _ h4, setR_other _ _ h3, setR_same, setR_other _ _ (show cwX1 ≠ cwX5 by decide), hX0.1]
    by_cases h5 : r = cwX5; · subst h5; simp [setR_other _ _ h4, setR_other _ _ h3, setR_other _ _ h1, ρE, setR_same, hstEnd_eq]
    by_cases h2 : r = cwX2; · subst h2; simp [setR_other _ _ h4, setR_other _ _ h3, setR_other _ _ h1, ρE, setR_other _ _ h5, setR_same, hX0.2.1]
    simp [setR_other _ _ h4, setR_other _ _ h3, setR_other _ _ h1, ρE, setR_other _ _ h5, setR_other _ _ h2]
  rw [hEndEq] at hcl4
  have hstProps := replaceScan_props pS pW hsub (σ rA) (σ rBp) (n + c.ancillas) (Nat.le_refl _)
  have hE1 : ρE cwX1 = n + c.ancillas := by
    simp [ρE, setR_other _ _ (show cwX1 ≠ cwX5 by decide), setR_other _ _ (show cwX1 ≠ cwX4 by decide), setR_other _ _ (show cwX1 ≠ cwX3 by decide), setR_other _ _ (show cwX1 ≠ cwX2 by decide), setR_same]
  have hE3 : setR ρE cwX1 0 cwX3 ≤ n + c.ancillas := by
    rw [setR_other _ _ (show cwX3 ≠ cwX1 by decide)]
    simp only [ρE, setR_other _ _ (show cwX3 ≠ cwX5 by decide), setR_other _ _ (show cwX3 ≠ cwX4 by decide), setR_same]
    rw [hstProps.1]; exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  have hE4 : setR (setR ρE cwX1 0) cwX3 0 cwX4 ≤ n + c.ancillas := by
    rw [setR_other _ _ (show cwX4 ≠ cwX3 by decide), setR_other _ _ (show cwX4 ≠ cwX1 by decide)]
    simp only [ρE, setR_other _ _ (show cwX4 ≠ cwX5 by decide), setR_same]
    rw [hstProps.2.1]; exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  refine ((hs.seq (hL.seq (hcl1.seq (hcl3.seq hcl4)))).mono ?_).out (by simp)
  have hmul : (n + c.ancillas) * (cb B 14000 3 + 4) + 2 ≤ cb B 14500 4 := by
    have h4 : 4 ≤ cb B 4 3 := le_cb B 4 3
    have hle1 : cb B 14000 3 + 4 ≤ cb B 14004 3 := by unfold cb at *; omega
    have hle1m : (n + c.ancillas) * (cb B 14000 3 + 4) ≤ (n + c.ancillas) * cb B 14004 3 :=
      Nat.mul_le_mul_left _ hle1
    have hle2 : (n + c.ancillas) * cb B 14004 3 ≤ cb B 14004 4 := by
      calc (n + c.ancillas) * cb B 14004 3
          ≤ (B + 1) * (14004 * (B + 1) ^ 3) := Nat.mul_le_mul_right _ (by omega)
        _ = 14004 * ((B + 1) ^ 3 * (B + 1)) := by rw [Nat.mul_left_comm, Nat.mul_comm (B + 1) ((B + 1) ^ 3)]
        _ = cb B 14004 4 := by unfold cb; rw [Nat.pow_succ (B + 1) 3]
    have h2 : 2 ≤ cb B 2 4 := le_cb B 2 4
    unfold cb at hle1m hle2 h2 ⊢; omega
  have hsD : cb B 620 2 ≤ cb B 620 4 := cb_d (by decide)
  have hclB : (6 * ρE cwX1 + 2) + ((6 * setR ρE cwX1 0 cwX3 + 2) + (6 * setR (setR ρE cwX1 0) cwX3 0 cwX4 + 2)) ≤ cb B 30 4 := by
    have hlin := Nat.le_trans (cb_lin (B := B) 18 6 (show n + c.ancillas ≤ B by omega))
      (Nat.le_trans (cb_c (c' := 30) (by decide)) (cb_d (d' := 4) (by decide)))
    omega
  unfold cb at *; omega


/-! #### Global register accessors & Intro-stage emitter -/

private theorem CWG_N      {n : Nat} (c : QuantumCircuit n) : CWG c rN = n := rfl
private theorem CWG_ANC    {n : Nat} (c : QuantumCircuit n) : CWG c rANC = c.ancillas := rfl
private theorem CWG_OQ     {n : Nat} (c : QuantumCircuit n) : CWG c rOQ = c.output.val := rfl
private theorem CWG_H      {n : Nat} (c : QuantumCircuit n) : CWG c rH = Hcw c := rfl
private theorem CWG_M      {n : Nat} (c : QuantumCircuit n) : CWG c rM = Mcw c := rfl
private theorem CWG_L      {n : Nat} (c : QuantumCircuit n) : CWG c cwL = Lcw c := rfl
private theorem CWG_B      {n : Nat} (c : QuantumCircuit n) : CWG c cwB = Bcw c := rfl
private theorem CWG_C      {n : Nat} (c : QuantumCircuit n) : CWG c cwC = Ccw c := rfl
private theorem CWG_K      {n : Nat} (c : QuantumCircuit n) : CWG c cwK = Kcw c := rfl
private theorem CWG_D      {n : Nat} (c : QuantumCircuit n) : CWG c cwD = Dcw c := rfl
private theorem CWG_CELLS  {n : Nat} (c : QuantumCircuit n) : CWG c cwCELLS = CELLScw c := rfl
private theorem CWG_TBYTES {n : Nat} (c : QuantumCircuit n) : CWG c cwTBYTES = TBYTEScw c := rfl
private theorem CWG_STRIDE {n : Nat} (c : QuantumCircuit n) : CWG c cwSTRIDE = STRIDEcw c := rfl
private theorem CWG_A      {n : Nat} (c : QuantumCircuit n) : CWG c cwA = Acw c := rfl
private theorem CWG_W      {n : Nat} (c : QuantumCircuit n) : CWG c rW = Wcw c := rfl
private theorem CWG_OUT    {n : Nat} (c : QuantumCircuit n) : CWG c cwOUT = OUTcw c := rfl
private theorem CWG_ISCR   {n : Nat} (c : QuantumCircuit n) : CWG c cwISCR = ISCRcw c := rfl
private theorem CWG_GSCR   {n : Nat} (c : QuantumCircuit n) : CWG c cwGSCR = GSCRcw c := rfl
private theorem CWG_TSCR   {n : Nat} (c : QuantumCircuit n) : CWG c cwTSCR = TSCRcw c := rfl
private theorem CWG_FB     {n : Nat} (c : QuantumCircuit n) : CWG c cwFB = finalBase c := rfl

private def eIntroBase : Ex NR := .add (.reg cwTB) (.reg cwTBYTES)
private def eIntroScr  : Ex NR := .add (.reg cwTB) (.mul (.const 2) (.reg cwTBYTES))
private def eGateBase  : Ex NR := .add eIntroScr (.mul (.reg cwCELLS) (.reg cwISCR))
private def eGateScr   : Ex NR := .add eGateBase (.reg cwTBYTES)
private def eTraceScr  : Ex NR := .add eGateScr (.mul (.reg cwCELLS) (.reg cwGSCR))
private def eCellOff (rA rB : Rg) : Ex NR :=
  .mul (.add (.mul (.reg rA) (.reg cwD)) (.reg rB)) (.reg cwB)

private theorem eIntroBase_good : Good eIntroBase := by decide
private theorem eIntroScr_good  : Good eIntroScr  := by decide
private theorem eGateBase_good  : Good eGateBase  := by decide
private theorem eGateScr_good   : Good eGateScr   := by decide
private theorem eTraceScr_good  : Good eTraceScr  := by decide

/-- Base register file at step `t` with `cwT=t, cwTC=L-t, cwTB=tabBase c t, cwDW=dW`. -/
def CWStepBase {n : Nat} (c : QuantumCircuit n) (t dW : Nat) : Regs NR :=
  setR (setR (setR (setR (CWG c) cwT t) cwTC (Lcw c - t)) cwTB (tabBase c t)) cwDW dW

/-- Base register file at step `t`, cell `(a, b)` with loop bound `dL`. -/
def CWCellBase {n : Nat} (c : QuantumCircuit n) (t dW dL a b : Nat) : Regs NR :=
  setR (setR (setR (setR (CWStepBase c t dW) cwAIdx a) cwAC (dL - a)) cwBIdx b) cwBC (dL - b)

private theorem CWStepBase_clean {n : Nat} (c : QuantumCircuit n) (t dW : Nat) :
    Clean (CWStepBase c t dW) :=
  ((((CWG_clean c).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _

private theorem CWCellBase_clean {n : Nat} (c : QuantumCircuit n) (t dW dL a b : Nat) :
    Clean (CWCellBase c t dW dL a b) :=
  ((((CWStepBase_clean c t dW).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _

private theorem CWCellBase_g {n : Nat} (c : QuantumCircuit n) (t dW dL a b : Nat) (r : Rg) (hr : r.val < 20) :
    CWCellBase c t dW dL a b r = CWG c r := by
  have hne : ∀ s : Rg, 40 ≤ s.val → r ≠ s := fun s hs heq => by rw [heq] at hr; omega
  simp only [CWCellBase, CWStepBase,
    setR_other _ _ (hne cwBC (by decide)), setR_other _ _ (hne cwBIdx (by decide)),
    setR_other _ _ (hne cwAC (by decide)), setR_other _ _ (hne cwAIdx (by decide)),
    setR_other _ _ (hne cwDW (by decide)), setR_other _ _ (hne cwTB (by decide)),
    setR_other _ _ (hne cwTC (by decide)), setR_other _ _ (hne cwT (by decide))]

private theorem CWCellBase_hi {n : Nat} (c : QuantumCircuit n) (t dW dL a b : Nat) (r : Rg) (hr : 48 ≤ r.val) :
    CWCellBase c t dW dL a b r = 0 := by
  have hne : ∀ s : Rg, s.val < 48 → r ≠ s := fun s hs heq => by rw [heq] at hr; omega
  simp only [CWCellBase, CWStepBase,
    setR_other _ _ (hne cwBC (by decide)), setR_other _ _ (hne cwBIdx (by decide)),
    setR_other _ _ (hne cwAC (by decide)), setR_other _ _ (hne cwAIdx (by decide)),
    setR_other _ _ (hne cwDW (by decide)), setR_other _ _ (hne cwTB (by decide)),
    setR_other _ _ (hne cwTC (by decide)), setR_other _ _ (hne cwT (by decide))]
  exact CWG_hi c r (by omega)

private theorem cw_step_addr_le {n : Nat} (c : QuantumCircuit n) {t : Nat} (ht : t < Lcw c) :
    tabBase c (t + 1) ≤ Acw c ∧
    introBase c t + TBYTEScw c ≤ Acw c ∧
    introScr c t + CELLScw c * ISCRcw c ≤ Acw c ∧
    gateBase c t + TBYTEScw c ≤ Acw c ∧
    gateScr c t + CELLScw c * GSCRcw c ≤ Acw c ∧
    traceScr c t + CELLScw c * TSCRcw c ≤ Acw c := by
  have h1 : tabBase c (t + 1) ≤ finalBase c := by
    unfold finalBase tabBase
    have hmul : (t + 1) * STRIDEcw c ≤ Lcw c * STRIDEcw c := Nat.mul_le_mul_right _ ht
    omega
  have h2 : finalBase c ≤ Acw c := by
    unfold Acw OUTcw diffCarry diffBase thrBase t3Carry t3Base t2Carry t2Base; omega
  have h3 := tabBase_succ c t
  have h4 : tabBase c (t + 1) ≤ Acw c := Nat.le_trans h1 h2
  unfold traceScr gateScr gateBase introScr introBase at h3 ⊢
  omega

private theorem cw_D_le_A {n : Nat} (c : QuantumCircuit n) : Dcw c ≤ Acw c := by
  have hDpos : 1 ≤ Dcw c := Nat.one_le_pow _ _ (by decide)
  have hB4 : 4 ≤ Bcw c := by unfold Bcw; omega
  have h1 : Dcw c ≤ Dcw c * Dcw c := Nat.le_mul_of_pos_right _ hDpos
  have h2 : Dcw c * Dcw c ≤ Dcw c * Dcw c * Bcw c := Nat.le_mul_of_pos_right _ (by omega)
  unfold Acw OUTcw diffCarry diffBase thrBase t3Carry t3Base t2Carry t2Base finalBase tabBase TBYTEScw CELLScw; omega

private def eCIn  : Ex NR := .add (.reg cwX2) (.mul (.const 2) (.reg cwX1))
private def eNX   : Ex NR := .add (.add (.reg cwX2) (.mul (.const 2) (.reg cwX1))) (.const 1)
private def eCOut : Ex NR := .add (.add (.reg cwX2) (.mul (.const 2) (.reg cwX1))) (.const 2)
private def eInW  : Ex NR := .add (.reg cwA) (.sub (.reg cwW) (.reg rANC))

private def cwIntroNotS : Stmt NR :=
  .seq (cwExtractBit cwAIdx cwX1 cwX3)
    (.seq (cwExtractBit cwBIdx cwX1 cwX4)
      (.seq (ifE (.sub (.reg rANC) (.reg cwW))
        (ifE (cwDiff cwX3 cwX4)
          (ifE (.reg cwX3)
            (.seq (notM eNX) (.seq (copyM eInW eNX) (andM eCIn eNX eCOut)))
            (andM eCIn eInW eCOut))
          .skip)
        (ifE (.add (.reg cwX3) (.reg cwX4)) (copyM eCIn eCOut) .skip))
        (.seq (clear cwX3) (clear cwX4))))

private def cwIntroWireBody : Stmt NR :=
  .seq (.dec cwWC)
    (.seq (cwCheckSingle true cwT cwW cwQ5)
      (.seq (ifE (.reg cwQ5) .skip
        (.seq (clear cwQ5)
          (.seq (cwCheckSingle false cwT cwW cwQ5)
            (.seq (ifE (.reg cwQ5) cwIntroNotS (.seq (clear cwQ5) (copyM eCIn eCOut)))
              (.inc cwX1)))))
        (.inc cwW)))

/-- Emit `introCellNG c t a b` with `cwT=t, cwTB=tabBase c t, cwAIdx=a, cwBIdx=b`. -/
def cwIntroCell : Stmt NR :=
  let eCB : Ex NR := .add eIntroScr (.mul (.add (.mul (.reg cwAIdx) (.reg cwD)) (.reg cwBIdx)) (.reg cwISCR))
  .seq (setE cwX2 eCB)
    (.seq (notM (.reg cwX2))
      (.seq (setE cwWC (.reg rM))
        (.seq (.whileNZ cwWC cwIntroWireBody)
          (.seq (clear cwW)
            (.seq (setE cwW (.add (.reg cwX2) (.mul (.const 2) (.reg cwX1))))
              (.seq (clear cwX1)
                (.seq (clear cwX2)
                  (.seq (cwProjBits false cwAIdx)
                    (.seq (move cwX5 cwWC)
                      (.seq (cwProjBits false cwBIdx)
                        (.seq (setE cwX1 (.add (.reg cwTB) (eCellOff cwWC cwX5)))
                          (.seq (setE cwX2 (.add eIntroBase (eCellOff cwAIdx cwBIdx)))
                            (.seq (cwEmitAndReg cwW cwX1 cwX2)
                              (.seq (clear cwX1)
                                (.seq (clear cwX2)
                                  (.seq (clear cwX5)
                                    (.seq (clear cwWC) (clear cwW))))))))))))))))))

private def introCondWire {n : Nat} (c : QuantumCircuit n) (t a b cb k j : Nat)
    (hk : k < n + c.ancillas) : List NG :=
  let u : Fin (n + c.ancillas) := ⟨k, hk⟩
  if workPred c t u then
    let cIn := cb + 2 * j
    let nx := cb + 2 * j + 1
    let cOut := cb + 2 * (j + 1)
    if activePred c t u then copyG cIn cOut
    else if k < c.ancillas then
      if !(a.testBit j) && !(b.testBit j) then copyG cIn cOut else []
    else
      if a.testBit j != b.testBit j then []
      else if a.testBit j then
        andG cIn (Acw c + (k - c.ancillas)) cOut
      else
        notG nx ++ copyG (Acw c + (k - c.ancillas)) nx ++ andG cIn nx cOut
  else []

private def introCondPrefix {n : Nat} (c : QuantumCircuit n) (t a b cb : Nat) (k : Nat) : List NG :=
  let S := activeFrontier c t
  let Wk := ((List.finRange (n + c.ancillas)).take k).filter (workPred c t)
  (List.range Wk.length).flatMap fun j =>
    match Wk[j]? with
    | none => []
    | some w =>
      let cIn := cb + 2 * j
      let nx := cb + 2 * j + 1
      let cOut := cb + 2 * (j + 1)
      if w ∈ S then copyG cIn cOut
      else if w.val < c.ancillas then
        if !(a.testBit j) && !(b.testBit j) then copyG cIn cOut else []
      else
        if a.testBit j != b.testBit j then []
        else if a.testBit j then
          andG cIn (Acw c + (w.val - c.ancillas)) cOut
        else
          notG nx ++ copyG (Acw c + (w.val - c.ancillas)) nx ++ andG cIn nx cOut

private theorem list_flatMap_congr {α β : Type} {l : List α} {f g : α → List β}
    (h : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.flatMap_cons]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem introCondPrefix_succ {n : Nat} (c : QuantumCircuit n) (t a b cb k : Nat)
    (hk : k < n + c.ancillas) :
    introCondPrefix c t a b cb (k + 1) =
      introCondPrefix c t a b cb k ++
      introCondWire c t a b cb k (((List.finRange (n + c.ancillas)).take k).filter (workPred c t)).length hk := by
  dsimp only [introCondPrefix, introCondWire]
  have htake : (List.finRange (n + c.ancillas)).take (k + 1) =
      (List.finRange (n + c.ancillas)).take k ++ [⟨k, hk⟩] := finRange_take_succ hk
  rw [htake, List.filter_append]
  cases hW : workPred c t ⟨k, hk⟩
  · simp [hW]
  · simp only [List.filter_cons, hW, ↓reduceIte, List.filter_nil, List.length_append, List.length_cons,
      List.length_nil, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    congr 1
    · apply list_flatMap_congr; intro i hi
      rw [List.mem_range] at hi
      rw [List.getElem?_append_left hi]
    · rw [List.getElem?_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem?_cons_zero, mem_activeFrontier]

private theorem introCondPrefix_full {n : Nat} (c : QuantumCircuit n) (t a b cb : Nat) :
    introCondPrefix c t a b cb (n + c.ancillas) =
      let S := activeFrontier c t
      let W := workFrontier c t
      (List.range W.length).flatMap fun j =>
        match W[j]? with
        | none => []
        | some w =>
          let cIn := cb + 2 * j
          let nx := cb + 2 * j + 1
          let cOut := cb + 2 * (j + 1)
          if w ∈ S then copyG cIn cOut
          else if w.val < c.ancillas then
            if !(a.testBit j) && !(b.testBit j) then copyG cIn cOut else []
          else
            if a.testBit j != b.testBit j then []
            else if a.testBit j then
              andG cIn (Acw c + (w.val - c.ancillas)) cOut
            else
              notG nx ++ copyG (Acw c + (w.val - c.ancillas)) nx ++ andG cIn nx cOut := by
  unfold introCondPrefix workFrontier
  have htm : (List.finRange (n + c.ancillas)).take (n + c.ancillas) = List.finRange (n + c.ancillas) := by
    rw [List.take_of_length_le]; simp
  rw [htm]

private theorem cwIntroNotS_spec {n : Nat} (c : QuantumCircuit n) (B a b cbVal k j : Nat)
    (hk : k < n + c.ancillas) (haB : a ≤ B) (hbB : b ≤ B) (hjB : j ≤ B)
    (hcb : cbVal + 2 * j + 2 ≤ Acw c)
    (hB : 20 * (n + c.ancillas + Acw c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B)
    (ρ : Regs NR) (p : Nat) (hc : Clean ρ)
    (hW : ρ cwW = k) (hX1 : ρ cwX1 = j) (hX2 : ρ cwX2 = cbVal)
    (hA : ρ cwAIdx = a) (hB' : ρ cwBIdx = b)
    (hANC : ρ rANC = c.ancillas) (hAcw : ρ cwA = Acw c) (hWcw : ρ rW = Wcw c)
    (hZ : ρ cwX3 = 0 ∧ ρ cwX4 = 0 ∧ ρ cwQ2 = 0 ∧ ρ cwQ3 = 0 ∧ ρ cwQ4 = 0 ∧ ρ cwQ5 = 0) :
    let outG : List NG :=
      let cIn := cbVal + 2 * j
      let nx := cbVal + 2 * j + 1
      let cOut := cbVal + 2 * (j + 1)
      if k < c.ancillas then
        if !(a.testBit j) && !(b.testBit j) then copyG cIn cOut else []
      else
        if a.testBit j != b.testBit j then []
        else if a.testBit j then andG cIn (Acw c + (k - c.ancillas)) cOut
        else notG nx ++ copyG (Acw c + (k - c.ancillas)) nx ++ andG cIn nx cOut
    Runs (encodeQuantumCircuit c) cwIntroNotS ρ p ρ p (cb B 24000 3) (E (Wcw c) outG) := by
  intro outG
  have hSmIn : Small eCIn := by decide
  have hSmNX : Small eNX := by decide
  have hSmOut : Small eCOut := by decide
  have hSmInW : Small eInW := by decide
  have hExA := cwExtractBit_spec (w := encodeQuantumCircuit c) B cwAIdx cwX1 cwX3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ p hc hZ.1 hZ.2.2.1 hZ.2.2.2.1 hZ.2.2.2.2.1 hZ.2.2.2.2.2
    (by rw [hA]; exact haB) (by rw [hX1]; exact hjB)
  rw [hA, hX1] at hExA
  let ba := if a.testBit j then 1 else 0
  let ρ3 := setR ρ cwX3 ba
  have hc3 : Clean ρ3 := hc.setR cwX3 (by decide) _
  have hExB := cwExtractBit_spec (w := encodeQuantumCircuit c) B cwBIdx cwX1 cwX4
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ3 p hc3
    (by simp [ρ3, setR_other _ _ (show cwX4 ≠ cwX3 by decide), hZ.2.1])
    (by simp [ρ3, setR_other _ _ (show cwQ2 ≠ cwX3 by decide), hZ.2.2.1])
    (by simp [ρ3, setR_other _ _ (show cwQ3 ≠ cwX3 by decide), hZ.2.2.2.1])
    (by simp [ρ3, setR_other _ _ (show cwQ4 ≠ cwX3 by decide), hZ.2.2.2.2.1])
    (by simp [ρ3, setR_other _ _ (show cwQ5 ≠ cwX3 by decide), hZ.2.2.2.2.2])
    (by simp [ρ3, setR_other _ _ (show cwBIdx ≠ cwX3 by decide), hB']; exact hbB)
    (by simp [ρ3, setR_other _ _ (show cwX1 ≠ cwX3 by decide), hX1]; exact hjB)
  rw [show ρ3 cwBIdx = b by simp [ρ3, setR_other _ _ (show cwBIdx ≠ cwX3 by decide), hB'],
      show ρ3 cwX1 = j by simp [ρ3, setR_other _ _ (show cwX1 ≠ cwX3 by decide), hX1]] at hExB
  let bb := if b.testBit j then 1 else 0
  let ρ4 := setR ρ3 cwX4 bb
  have hc4 : Clean ρ4 := hc3.setR cwX4 (by decide) _
  have h4X1 : ρ4 cwX1 = j := by simp (disch := decide) only [ρ4, ρ3, setR_other, hX1]
  have h4X2 : ρ4 cwX2 = cbVal := by simp (disch := decide) only [ρ4, ρ3, setR_other, hX2]
  have h4X3 : ρ4 cwX3 = ba := by simp (disch := decide) only [ρ4, ρ3, setR_other, setR_same]
  have h4X4 : ρ4 cwX4 = bb := by simp only [ρ4, setR_same]
  have h4W : ρ4 cwW = k := by simp (disch := decide) only [ρ4, ρ3, setR_other, hW]
  have h4ANC : ρ4 rANC = c.ancillas := by simp (disch := decide) only [ρ4, ρ3, setR_other, hANC]
  have h4Acw : ρ4 cwA = Acw c := by simp (disch := decide) only [ρ4, ρ3, setR_other, hAcw]
  have h4Wcw : ρ4 rW = Wcw c := by simp (disch := decide) only [ρ4, ρ3, setR_other, hWcw]
  have h4ba : ba ≤ 1 := by dsimp [ba]; split <;> omega
  have h4bb : bb ≤ 1 := by dsimp [bb]; split <;> omega
  have hifAnc := ifE_spec (w := encodeQuantumCircuit c) B (.sub (.reg rANC) (.reg cwW))
    (ifE (cwDiff cwX3 cwX4)
      (ifE (.reg cwX3)
        (.seq (notM eNX) (.seq (copyM eInW eNX) (andM eCIn eNX eCOut)))
        (andM eCIn eInW eCOut))
      .skip)
    (ifE (.add (.reg cwX3) (.reg cwX4)) (copyM eCIn eCOut) .skip)
    ρ4 ρ4 p p (cb B 19000 3) (E (Wcw c) outG) (hc4 rCF (by decide)) hc4.tz
    (by decide) (by simp [Ex.need]) (by simp [Ex.AllLe, h4ANC, h4W]; omega)
    (fun hzA => by
      simp only [Ex.eval, h4ANC, h4W] at hzA
      have hge : ¬(k < c.ancillas) := by omega
      have hifDiff := ifE_spec (w := encodeQuantumCircuit c) B (cwDiff cwX3 cwX4)
        (ifE (.reg cwX3)
          (.seq (notM eNX) (.seq (copyM eInW eNX) (andM eCIn eNX eCOut)))
          (andM eCIn eInW eCOut))
        .skip ρ4 ρ4 p p (cb B 18500 3) (E (Wcw c) outG) (hc4 rCF (by decide)) hc4.tz
        (by decide) (by simp [cwDiff, Ex.need])
        (by simp [cwDiff, Ex.AllLe, Ex.eval, h4X3, h4X4]; omega)
        (fun hzD => by
          rw [cwDiff_eval, h4X3, h4X4] at hzD
          have hba_eq_bb : a.testBit j = b.testBit j := by
            dsimp [ba, bb] at hzD; cases ha' : a.testBit j <;> cases hb' : b.testBit j <;> simp_all
          have hifBa := ifE_spec (w := encodeQuantumCircuit c) B (.reg cwX3)
            (.seq (notM eNX) (.seq (copyM eInW eNX) (andM eCIn eNX eCOut)))
            (andM eCIn eInW eCOut)
            ρ4 ρ4 p p (cb B 18000 2) (E (Wcw c) outG) (hc4 rCF (by decide)) hc4.tz
            (by decide) (by simp [Ex.need]) (by simp [Ex.AllLe, h4X3]; omega)
            (fun hz3 => by
              simp only [Ex.eval, h4X3] at hz3
              have haf : a.testBit j = false := by dsimp [ba] at hz3; cases h : a.testBit j <;> simp_all
              have hm1 := notM_spec (w := encodeQuantumCircuit c) B eNX hSmNX ρ4 p hc4
                (by simp [eNX, Ex.AllLe, Ex.eval, h4X2, h4X1]; omega)
                (by simp [eNX, Ex.eval, h4X2, h4X1, h4Wcw]; unfold Wcw; omega)
              have hm2 := copyM_spec (w := encodeQuantumCircuit c) B eInW eNX hSmInW hSmNX ρ4 p hc4
                (by simp [eInW, Ex.AllLe, Ex.eval, h4Acw, h4W, h4ANC]; omega)
                (by simp [eNX, Ex.AllLe, Ex.eval, h4X2, h4X1]; omega)
                (by simp [eInW, eNX, Ex.eval, h4Acw, h4W, h4ANC, h4X2, h4X1, h4Wcw]; unfold Wcw; omega)
              have hm3 := andM_spec (w := encodeQuantumCircuit c) B eCIn eNX eCOut hSmIn hSmNX hSmOut ρ4 p hc4
                (by simp [eCIn, Ex.AllLe, Ex.eval, h4X2, h4X1]; omega)
                (by simp [eNX, Ex.AllLe, Ex.eval, h4X2, h4X1]; omega)
                (by simp [eCOut, Ex.AllLe, Ex.eval, h4X2, h4X1]; omega)
                (by simp [eCIn, eNX, eCOut, Ex.eval, h4X2, h4X1, h4Wcw]; unfold Wcw; omega)
              refine ((hm1.seq (hm2.seq hm3)).mono (by unfold cb; omega)).out ?_
              have hbf : b.testBit j = false := by rw [← hba_eq_bb, haf]
              simp only [outG, hge, haf, hbf, bne_self_eq_false,
                Bool.false_eq_true, ↓reduceIte, eCIn, eNX, eCOut, eInW, Ex.eval,
                h4X2, h4X1, h4Acw, h4W, h4ANC, h4Wcw, E_append, List.append_assoc]
              rw [show cbVal + 2 * j + 2 = cbVal + 2 * (j + 1) by omega])
            (fun hnz3 => by
              simp only [Ex.eval, h4X3] at hnz3
              have hat : a.testBit j = true := by dsimp [ba] at hnz3; cases h : a.testBit j <;> simp_all
              have hm := andM_spec (w := encodeQuantumCircuit c) B eCIn eInW eCOut hSmIn hSmInW hSmOut ρ4 p hc4
                (by simp [eCIn, Ex.AllLe, Ex.eval, h4X2, h4X1]; omega)
                (by simp [eInW, Ex.AllLe, Ex.eval, h4Acw, h4W, h4ANC]; omega)
                (by simp [eCOut, Ex.AllLe, Ex.eval, h4X2, h4X1]; omega)
                (by simp [eCIn, eInW, eCOut, Ex.eval, h4X2, h4X1, h4Acw, h4W, h4ANC, h4Wcw]; unfold Wcw; omega)
              refine (hm.mono (by unfold cb; omega)).out ?_
              have hbt : b.testBit j = true := by rw [← hba_eq_bb, hat]
              simp only [outG, hge, hat, hbt, bne_self_eq_false,
                Bool.false_eq_true, ↓reduceIte, eCIn, eCOut, eInW, Ex.eval,
                h4X2, h4X1, h4Acw, h4W, h4ANC, h4Wcw]
              rw [show cbVal + 2 * j + 2 = cbVal + 2 * (j + 1) by omega])
          refine hifBa.mono ?_
          have hd1 := cb_d (B := B) (c := 18000) (d := 2) (d' := 3) (by decide)
          have hcc : cb B (Ex.reg cwX3).cc (Ex.reg cwX3).dd ≤ cb B 20 3 := by
            simp only [Ex.cc, Ex.dd]; exact Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
          have hlin : 6 * B + 6 ≤ cb B 20 3 :=
            Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
          unfold cb at *; omega)
        (fun hnzD => by
          have hne0 : ba ≠ bb := by
            intro h; apply hnzD; rw [cwDiff_eval, h4X3, h4X4]; exact h
          have hne : (a.testBit j != b.testBit j) = true := by
            dsimp [ba, bb] at hne0; cases ha' : a.testBit j <;> cases hb' : b.testBit j <;> simp_all
          exact ((Runs.skip ρ4 p).mono (Nat.zero_le _)).out
            (by simp [outG, hge, hne, E, encodeClassicalGates]))
      refine hifDiff.mono ?_
      have hcc : cb B (cwDiff cwX3 cwX4).cc (cwDiff cwX3 cwX4).dd ≤ cb B 200 3 := by
        simp only [cwDiff, Ex.cc, Ex.dd]; exact Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
      have hlin : 6 * B + 6 ≤ cb B 20 3 :=
        Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
      unfold cb at *; omega)
    (fun hnzA => by
      simp only [Ex.eval, h4ANC, h4W] at hnzA
      have hltA : k < c.ancillas := by omega
      have hifSum := ifE_spec (w := encodeQuantumCircuit c) B (.add (.reg cwX3) (.reg cwX4))
        (copyM eCIn eCOut) .skip ρ4 ρ4 p p (cb B 6500 2) (E (Wcw c) outG)
        (hc4 rCF (by decide)) hc4.tz (by decide) (by simp [Ex.need])
        (by simp [Ex.AllLe, Ex.eval, h4X3, h4X4]; omega)
        (fun hzS' => by
          simp only [Ex.eval, h4X3, h4X4] at hzS'
          have hab : (!(a.testBit j) && !(b.testBit j)) = true := by
            dsimp [ba, bb] at hzS'; cases ha' : a.testBit j <;> cases hb' : b.testBit j <;> simp_all
          have hm := copyM_spec (w := encodeQuantumCircuit c) B eCIn eCOut hSmIn hSmOut ρ4 p hc4
            (by simp [eCIn, Ex.AllLe, Ex.eval, h4X2, h4X1]; omega)
            (by simp [eCOut, Ex.AllLe, Ex.eval, h4X2, h4X1]; omega)
            (by simp [eCIn, eCOut, Ex.eval, h4X2, h4X1, h4Wcw]; unfold Wcw; omega)
          refine (hm.mono (by unfold cb; omega)).out ?_
          simp only [outG, hltA, hab, ↓reduceIte, eCIn, eCOut, Ex.eval, h4X2, h4X1, h4Wcw]
          rw [show cbVal + 2 * j + 2 = cbVal + 2 * (j + 1) by omega])
        (fun hnzS' => by
          simp only [Ex.eval, h4X3, h4X4] at hnzS'
          have hab : (!(a.testBit j) && !(b.testBit j)) = false := by
            dsimp [ba, bb] at hnzS'; cases ha' : a.testBit j <;> cases hb' : b.testBit j <;> simp_all
          exact ((Runs.skip ρ4 p).mono (Nat.zero_le _)).out
            (by simp [outG, hltA, hab, E, encodeClassicalGates]))
      refine hifSum.mono ?_
      have hd1 := cb_d (B := B) (c := 6500) (d := 2) (d' := 3) (by decide)
      have hcc : cb B (Ex.add (.reg cwX3) (.reg cwX4)).cc (Ex.add (.reg cwX3) (.reg cwX4)).dd ≤ cb B 100 3 := by
        simp only [Ex.cc, Ex.dd]; exact Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
      have hlin : 6 * B + 6 ≤ cb B 20 3 :=
        Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
      unfold cb at *; omega)
  have hcl3 := clear_spec (w := encodeQuantumCircuit c) cwX3 ρ4 p
  have hcl4 := clear_spec (w := encodeQuantumCircuit c) cwX4 (setR ρ4 cwX3 0) p
  have hclEq : setR (setR ρ4 cwX3 0) cwX4 0 = ρ := by
    funext r
    by_cases h4' : r = cwX4; · subst h4'; simp [setR_same, hZ.2.1]
    by_cases h3' : r = cwX3; · subst h3'; simp [setR_other _ _ h4', setR_same, hZ.1]
    simp [ρ4, ρ3, setR_other _ _ h4', setR_other _ _ h3']
  rw [hclEq] at hcl4
  refine ((hExA.seq (hExB.seq (hifAnc.seq (hcl3.seq hcl4)))).mono ?_).out (by simp)
  have hd1 := cb_d (B := B) (c := 2000) (d := 2) (d' := 3) (by decide)
  have hcc : cb B (Ex.sub (.reg rANC) (.reg cwW)).cc (Ex.sub (.reg rANC) (.reg cwW)).dd ≤ cb B 100 3 := by
    simp only [Ex.cc, Ex.dd]; exact Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
  have hlin : 6 * B + 6 ≤ cb B 20 3 :=
    Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
  have hclB : (6 * ρ4 cwX3 + 2) + (6 * setR ρ4 cwX3 0 cwX4 + 2) ≤ cb B 20 3 := by
    rw [h4X3, setR_other _ _ (show cwX4 ≠ cwX3 by decide), h4X4]
    exact Nat.le_trans (by omega) (le_cb B 20 3)
  unfold cb at *; omega


private theorem cwIntroWireBody_spec {n : Nat} (c : QuantumCircuit n) (B t a b cbVal rem k : Nat)
    (ht : t < Lcw c) (ha : a < 2 ^ (workFrontier c t).length) (hb : b < 2 ^ (workFrontier c t).length)
    (hk : k + (rem + 1) = n + c.ancillas)
    (hcb : cbVal + 2 * (workFrontier c t).length + 2 ≤ Acw c)
    (hB : 20 * (n + c.ancillas + Acw c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    let dW := 2 ^ (workFrontier c t).length
    let ρ1 := setR (CWCellBase c t dW dW a b) cwX2 cbVal
    let j := (((List.finRange (n + c.ancillas)).take k).filter (workPred c t)).length
    let j1 := (((List.finRange (n + c.ancillas)).take (k + 1)).filter (workPred c t)).length
    let ρ := setR (setR (setR ρ1 cwW k) cwWC (rem + 1)) cwX1 j
    let ρ' := setR (setR (setR ρ1 cwW (k + 1)) cwWC rem) cwX1 j1
    let p := (encodeQuantumCircuit c).length
    Runs (encodeQuantumCircuit c) cwIntroWireBody ρ p ρ' p (cb B 32000 3)
      (E (Wcw c) (introCondWire c t a b cbVal k j (by omega))) := by
  intro dW ρ1 j j1 ρ ρ' p
  have hkm : k < n + c.ancillas := by omega
  have hWleK : (workFrontier c t).length ≤ cutwidth c := workFrontier_le_cutwidth c ht
  have hdWleD : dW ≤ Dcw c := Nat.pow_le_pow_right (by decide) hWleK
  have hDleA : Dcw c ≤ Acw c := cw_D_le_A c
  have hKle : cutwidth c ≤ Dcw c := Nat.le_of_lt Nat.lt_two_pow_self
  have hjle : j ≤ (workFrontier c t).length :=
    List.Sublist.length_le ((List.take_sublist k _).filter _)
  have hc1 : Clean ρ1 := (CWCellBase_clean c t dW dW a b).setR cwX2 (by decide) _
  have hσ_g : ∀ r : Rg, r.val < 20 → CWCellBase c t dW dW a b r = CWG c r := CWCellBase_g c t dW dW a b
  have hσ_hi : ∀ r : Rg, 48 ≤ r.val → CWCellBase c t dW dW a b r = 0 := CWCellBase_hi c t dW dW a b
  have hdec := Runs.dec (w := encodeQuantumCircuit c) cwWC ρ p
  have hρWC : ρ cwWC = rem + 1 := by simp (disch := decide) only [ρ, setR_other, setR_same]
  rw [hρWC, Nat.add_sub_cancel] at hdec
  let ρa := setR (setR (setR ρ1 cwW k) cwWC rem) cwX1 j
  have hdEq : setR ρ cwWC rem = ρa := by
    funext r
    by_cases h1 : r = cwX1; · subst h1; simp (disch := decide) only [ρ, ρa, setR_other, setR_same]
    by_cases h2 : r = cwWC; · subst h2; simp [ρa, setR_other _ _ h1, setR_same]
    simp [ρ, ρa, setR_other _ _ h1, setR_other _ _ h2]
  rw [hdEq] at hdec
  have hca : Clean ρa := ((hc1.setR cwW (by decide) _).setR cwWC (by decide) _).setR cwX1 (by decide) _
  have haT : ρa cwT = t := by simp (disch := decide) only [ρa, ρ1, CWCellBase, CWStepBase, setR_other, setR_same]
  have haW : ρa cwW = k := by simp (disch := decide) only [ρa, setR_other, setR_same]
  have haX1 : ρa cwX1 = j := by simp only [ρa, setR_same]
  have haX2 : ρa cwX2 = cbVal := by simp (disch := decide) only [ρa, ρ1, setR_other, setR_same]
  have haA : ρa cwAIdx = a := by simp (disch := decide) only [ρa, ρ1, CWCellBase, CWStepBase, setR_other, setR_same]
  have haB : ρa cwBIdx = b := by simp (disch := decide) only [ρa, ρ1, CWCellBase, CWStepBase, setR_other, setR_same]
  have haANC : ρa rANC = c.ancillas := by simp (disch := decide) only [ρa, ρ1, setR_other, hσ_g rANC (by decide), CWG_ANC]
  have haAcw : ρa cwA = Acw c := by simp (disch := decide) only [ρa, ρ1, setR_other, hσ_g cwA (by decide), CWG_A]
  have haWcw : ρa rW = Wcw c := by simp (disch := decide) only [ρa, ρ1, setR_other, hσ_g rW (by decide), CWG_W]
  have hChkW := cwCheckSingle_spec c B true cwT cwW cwQ5 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ρa p hca
    (by simp (disch := decide) only [ρa, ρ1, setR_other, hσ_g rOQ (by decide), CWG_OQ])
    ⟨by simp (disch := decide) only [ρa, ρ1, setR_other, hσ_hi rFL (by decide)],
     by simp (disch := decide) only [ρa, ρ1, setR_other, hσ_hi rG1 (by decide)],
     by simp (disch := decide) only [ρa, ρ1, setR_other, hσ_hi rG2 (by decide)],
     by simp (disch := decide) only [ρa, ρ1, setR_other, hσ_hi rG3 (by decide)]⟩
    ⟨by simp (disch := decide) only [ρa, ρ1, setR_other, hσ_hi cwQ1 (by decide)],
     by simp (disch := decide) only [ρa, ρ1, setR_other, hσ_hi cwQ2 (by decide)],
     by simp (disch := decide) only [ρa, ρ1, setR_other, hσ_hi cwQ3 (by decide)],
     by simp (disch := decide) only [ρa, ρ1, setR_other, hσ_hi cwQ4 (by decide)]⟩
    (by simp (disch := decide) only [ρa, ρ1, setR_other, hσ_hi cwQ5 (by decide)])
    (by omega) (by rw [haW]; exact hkm) (by rw [haT]; unfold Lcw at ht; omega)
  simp only [↓reduceIte, haT, haW] at hChkW
  let u : Fin (n + c.ancillas) := ⟨k, hkm⟩
  let ρb := setR (setR (setR ρ1 cwW k) cwWC rem) cwX1 j1
  let ρa1 := setR ρa cwQ5 (if workPred c t u then 1 else 0)
  have hca1 : Clean ρa1 := hca.setR cwQ5 (by decide) _
  have hIfW : Runs (encodeQuantumCircuit c)
      (ifE (.reg cwQ5) .skip
        (.seq (clear cwQ5)
          (.seq (cwCheckSingle false cwT cwW cwQ5)
            (.seq (ifE (.reg cwQ5) cwIntroNotS (.seq (clear cwQ5) (copyM eCIn eCOut)))
              (.inc cwX1)))))
      ρa1 p ρb p (cb B 28000 3) (E (Wcw c) (introCondWire c t a b cbVal k j hkm)) := by
    have hif := ifE_spec (w := encodeQuantumCircuit c) B (.reg cwQ5) .skip
      (.seq (clear cwQ5)
        (.seq (cwCheckSingle false cwT cwW cwQ5)
          (.seq (ifE (.reg cwQ5) cwIntroNotS (.seq (clear cwQ5) (copyM eCIn eCOut)))
            (.inc cwX1))))
      ρa1 ρb p p (cb B 27800 3) (E (Wcw c) (introCondWire c t a b cbVal k j hkm))
      (hca1 rCF (by decide)) hca1.tz
      (fun r hr => not_mem_cf_tmps ((good_reg cwQ5 (by decide)).1 r hr))
      (by simp [Ex.need]) (by simp [Ex.AllLe, ρa1, setR_same]; split <;> omega)
      (fun hz => by
        simp only [Ex.eval, ρa1, setR_same] at hz
        have hWf : workPred c t u = false := by cases h : workPred c t u <;> simp_all
        have hj1eq : j1 = j := by
          dsimp only [j1, j]; rw [finRange_take_succ hkm, List.filter_append]; simp [u, hWf]
        have hEq : ρa1 = ρb := by
          dsimp only [ρb]; rw [hj1eq]
          funext r; by_cases h5 : r = cwQ5
          · subst h5; simp [ρa1, ρa, ρ1, setR_same, hWf]; simp (disch := decide) only [setR_other, hσ_hi cwQ5 (by decide)]
          · simp [ρa1, ρa, setR_other _ _ h5]
        rw [hEq]
        exact ((Runs.skip ρb p).mono (Nat.zero_le _)).out (by simp [introCondWire, u, hWf, E, encodeClassicalGates]))
      (fun hnz => by
        simp only [Ex.eval, ρa1, setR_same] at hnz
        have hWt : workPred c t u = true := by cases h : workPred c t u <;> simp_all
        have hj1eq : j1 = j + 1 := by
          dsimp only [j1, j]; rw [finRange_take_succ hkm, List.filter_append]
          have : workPred c t ⟨k, hkm⟩ = true := hWt
          simp [this]
        have hcl5 := clear_spec (w := encodeQuantumCircuit c) cwQ5 ρa1 p
        have h1Q5 : ρa1 cwQ5 = 1 := by simp [ρa1, setR_same, hWt]
        rw [h1Q5] at hcl5
        have hcl5Eq : setR ρa1 cwQ5 0 = ρa := by
          funext r; by_cases h5 : r = cwQ5
          · subst h5; simp [setR_same]; simp (disch := decide) only [ρa, ρ1, setR_other, hσ_hi cwQ5 (by decide)]
          · simp [ρa1, setR_other _ _ h5]
        rw [hcl5Eq] at hcl5
        have hChkS := cwCheckSingle_spec c B false cwT cwW cwQ5 (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) ρa p hca
          (by simp (disch := decide) only [ρa, ρ1, setR_other, hσ_g rOQ (by decide), CWG_OQ])
          ⟨by simp (disch := decide) only [ρa, ρ1, setR_other, hσ_hi rFL (by decide)],
           by simp (disch := decide) only [ρa, ρ1, setR_other, hσ_hi rG1 (by decide)],
           by simp (disch := decide) only [ρa, ρ1, setR_other, hσ_hi rG2 (by decide)],
           by simp (disch := decide) only [ρa, ρ1, setR_other, hσ_hi rG3 (by decide)]⟩
          ⟨by simp (disch := decide) only [ρa, ρ1, setR_other, hσ_hi cwQ1 (by decide)],
           by simp (disch := decide) only [ρa, ρ1, setR_other, hσ_hi cwQ2 (by decide)],
           by simp (disch := decide) only [ρa, ρ1, setR_other, hσ_hi cwQ3 (by decide)],
           by simp (disch := decide) only [ρa, ρ1, setR_other, hσ_hi cwQ4 (by decide)]⟩
          (by simp (disch := decide) only [ρa, ρ1, setR_other, hσ_hi cwQ5 (by decide)])
          (by omega) (by rw [haW]; exact hkm) (by rw [haT]; unfold Lcw at ht; omega)
        simp only [Bool.false_eq_true, ↓reduceIte, haT, haW] at hChkS
        let ρa2 := setR ρa cwQ5 (if activePred c t u then 1 else 0)
        have hca2 : Clean ρa2 := hca.setR cwQ5 (by decide) _
        have hifS := ifE_spec (w := encodeQuantumCircuit c) B (.reg cwQ5)
          cwIntroNotS (.seq (clear cwQ5) (copyM eCIn eCOut))
          ρa2 ρa p p (cb B 24200 3) (E (Wcw c) (introCondWire c t a b cbVal k j hkm))
          (hca2 rCF (by decide)) hca2.tz
          (fun r hr => not_mem_cf_tmps ((good_reg cwQ5 (by decide)).1 r hr))
          (by simp [Ex.need]) (by simp [Ex.AllLe, ρa2, setR_same]; split <;> omega)
          (fun hzS => by
            simp only [Ex.eval, ρa2, setR_same] at hzS
            have hSf : activePred c t u = false := by cases h : activePred c t u <;> simp_all
            have h2eq : ρa2 = ρa := by
              funext r; by_cases h5 : r = cwQ5
              · subst h5; simp [ρa2, setR_same, hSf]; simp (disch := decide) only [ρa, ρ1, setR_other, hσ_hi cwQ5 (by decide)]
              · simp [ρa2, setR_other _ _ h5]
            rw [h2eq]
            have hns := cwIntroNotS_spec c B a b cbVal k j hkm (by omega) (by omega) (by omega) (by omega) hB
              ρa p hca haW haX1 haX2 haA haB haANC haAcw haWcw
              ⟨by simp (disch := decide) only [ρa, ρ1, setR_other, hσ_hi cwX3 (by decide)],
               by simp (disch := decide) only [ρa, ρ1, setR_other, hσ_hi cwX4 (by decide)],
               by simp (disch := decide) only [ρa, ρ1, setR_other, hσ_hi cwQ2 (by decide)],
               by simp (disch := decide) only [ρa, ρ1, setR_other, hσ_hi cwQ3 (by decide)],
               by simp (disch := decide) only [ρa, ρ1, setR_other, hσ_hi cwQ4 (by decide)],
               by simp (disch := decide) only [ρa, ρ1, setR_other, hσ_hi cwQ5 (by decide)]⟩
            exact (hns.mono (cb_c (by decide))).out (by simp only [introCondWire, u, hWt, hSf, Bool.false_eq_true, ↓reduceIte]))
          (fun hnzS => by
            simp only [Ex.eval, ρa2, setR_same] at hnzS
            have hSt : activePred c t u = true := by cases h : activePred c t u <;> simp_all
            have hcl5' := clear_spec (w := encodeQuantumCircuit c) cwQ5 ρa2 p
            have h2Q5 : ρa2 cwQ5 = 1 := by simp [ρa2, setR_same, hSt]
            rw [h2Q5] at hcl5'
            have hcl5'Eq : setR ρa2 cwQ5 0 = ρa := by
              funext r; by_cases h5 : r = cwQ5
              · subst h5; simp [setR_same]; simp (disch := decide) only [ρa, ρ1, setR_other, hσ_hi cwQ5 (by decide)]
              · simp [ρa2, setR_other _ _ h5]
            rw [hcl5'Eq] at hcl5'
            have hm := copyM_spec (w := encodeQuantumCircuit c) B eCIn eCOut (by decide) (by decide) ρa p hca
              (by simp [eCIn, Ex.AllLe, Ex.eval, haX2, haX1]; omega)
              (by simp [eCOut, Ex.AllLe, Ex.eval, haX2, haX1]; omega)
              (by simp [eCIn, eCOut, Ex.eval, haX2, haX1, haWcw]; unfold Wcw; omega)
            refine ((hcl5'.seq hm).mono ?_).out ?_
            · have hd1 := cb_d (B := B) (c := 6000) (d := 2) (d' := 3) (by decide)
              have h8 : 6 * 1 + 2 ≤ cb B 10 3 := Nat.le_trans (by decide) (le_cb B 10 3)
              unfold cb at *; omega
            · simp only [List.nil_append, introCondWire, u, hWt, hSt, ↓reduceIte, eCIn, eCOut, Ex.eval, haX2, haX1, haWcw]
              rw [show cbVal + 2 * j + 2 = cbVal + 2 * (j + 1) by omega])
        have hinc1 := Runs.inc (w := encodeQuantumCircuit c) cwX1 ρa p
        have hinc1Eq : setR ρa cwX1 (ρa cwX1 + 1) = ρb := by
          rw [haX1]; dsimp only [ρb]; rw [hj1eq]
          funext r; by_cases h1 : r = cwX1
          · subst h1; simp [setR_same]
          · simp [ρa, setR_other _ _ h1]
        rw [hinc1Eq] at hinc1
        refine ((hcl5.seq (hChkS.seq (hifS.seq hinc1))).mono ?_).out (by simp)
        have hcc : cb B (Ex.reg cwQ5).cc (Ex.reg cwQ5).dd ≤ cb B 20 3 := by
          simp only [Ex.cc, Ex.dd]; exact Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
        have hlin : 6 * B + 16 ≤ cb B 25 3 :=
          Nat.le_trans (cb_lin (B := B) 6 16 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
        unfold cb at *; omega)
    refine hif.mono ?_
    have hcc : cb B (Ex.reg cwQ5).cc (Ex.reg cwQ5).dd ≤ cb B 20 3 := by
      simp only [Ex.cc, Ex.dd]; exact Nat.le_trans (cb_c (by decide)) (cb_d (by decide))
    have hlin : 6 * B + 16 ≤ cb B 25 3 :=
      Nat.le_trans (cb_lin (B := B) 6 16 (Nat.le_refl B)) (Nat.le_trans (cb_c (by decide)) (cb_d (by decide)))
    unfold cb at *; omega
  have hincW := Runs.inc (w := encodeQuantumCircuit c) cwW ρb p
  have hincWEq : setR ρb cwW (ρb cwW + 1) = ρ' := by
    funext r
    by_cases h1 : r = cwX1; · subst h1; simp [ρb, ρ', setR_other _ _ (show cwX1 ≠ cwW by decide), setR_same]
    by_cases h2 : r = cwWC; · subst h2; simp [ρb, ρ', setR_other _ _ (show cwWC ≠ cwW by decide), setR_other _ _ (show cwWC ≠ cwX1 by decide), setR_same]
    by_cases hW : r = cwW; · subst hW; simp [ρb, ρ', setR_other _ _ (show cwW ≠ cwX1 by decide), setR_other _ _ (show cwW ≠ cwWC by decide), setR_same]
    simp [ρb, ρ', setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ hW]
  rw [hincWEq] at hincW
  refine ((hdec.seq (hChkW.seq (hIfW.seq hincW))).mono ?_).out (by simp)
  have h1 : 2 + 2 ≤ cb B 4 3 := Nat.le_trans (by decide) (le_cb B 4 3)
  unfold cb at *; omega

/-- Emit `introStageNG c t` with `cwT=t, cwTB=tabBase c t, cwDW=2^(workFrontier c t).length`. -/
def cwIntroStage : Stmt NR :=
  loopE cwAIdx cwAC (.reg cwDW)
    (loopE cwBIdx cwBC (.reg cwDW) cwIntroCell)

theorem cwIntroCell_spec {n : Nat} (c : QuantumCircuit n) (B t a b : Nat)
    (ht : t < Lcw c)
    (ha : a < 2 ^ (workFrontier c t).length) (hb : b < 2 ^ (workFrontier c t).length)
    (hB : 20 * (n + c.ancillas + Acw c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    let dW := 2 ^ (workFrontier c t).length
    let σ := CWCellBase c t dW dW a b
    let p := (encodeQuantumCircuit c).length
    Runs (encodeQuantumCircuit c) cwIntroCell σ p σ p (cb B 80000 4)
      (E (Wcw c) (introCellNG c t a b)) := by
  intro dW σ p
  have hWleK : (workFrontier c t).length ≤ cutwidth c := workFrontier_le_cutwidth c ht
  have hdWleD : dW ≤ Dcw c := Nat.pow_le_pow_right (by decide) hWleK
  have haD : a < Dcw c := Nat.lt_of_lt_of_le ha hdWleD
  have hbD : b < Dcw c := Nat.lt_of_lt_of_le hb hdWleD
  have hidx : a * Dcw c + b < CELLScw c := cellIdx_lt c haD hbD
  have hAddr := cw_step_addr_le c ht
  have hDpos : 1 ≤ Dcw c := Nat.one_le_pow _ _ (by decide)
  have hKle : cutwidth c ≤ Dcw c := Nat.le_of_lt Nat.lt_two_pow_self
  have hDleA : Dcw c ≤ Acw c := cw_D_le_A c
  have hCL_le : CELLScw c ≤ Acw c := by
    have hB4 : 4 ≤ Bcw c := by unfold Bcw; omega
    have h1 : CELLScw c ≤ CELLScw c * Bcw c := Nat.le_mul_of_pos_right _ (by omega)
    have := hAddr.2.1; unfold TBYTEScw introBase at *; omega
  have hcσ : Clean σ := CWCellBase_clean c t dW dW a b
  have hσ_g : ∀ r : Rg, r.val < 20 → σ r = CWG c r := CWCellBase_g c t dW dW a b
  have hσ_hi : ∀ r : Rg, 48 ≤ r.val → σ r = 0 := CWCellBase_hi c t dW dW a b
  have hσT : σ cwT = t := by simp (disch := decide) only [σ, CWCellBase, CWStepBase, setR_other, setR_same]
  have hσTB : σ cwTB = tabBase c t := by simp (disch := decide) only [σ, CWCellBase, CWStepBase, setR_other, setR_same]
  have hσA : σ cwAIdx = a := by simp (disch := decide) only [σ, CWCellBase, CWStepBase, setR_other, setR_same]
  have hσB : σ cwBIdx = b := by simp (disch := decide) only [σ, CWCellBase, CWStepBase, setR_other, setR_same]
  let cbVal := introScr c t + (a * Dcw c + b) * ISCRcw c
  have hcb_end : cbVal + ISCRcw c ≤ Acw c := by
    have h1 : (a * Dcw c + b + 1) * ISCRcw c ≤ CELLScw c * ISCRcw c := Nat.mul_le_mul_right _ hidx
    rw [Nat.succ_mul] at h1; omega
  have hcb_le : cbVal + 2 * (workFrontier c t).length + 2 ≤ Acw c := by
    have : 2 * (workFrontier c t).length + 2 ≤ ISCRcw c := by unfold ISCRcw Kcw; omega
    omega
  -- 1. setE cwX2 eCB
  let eCB : Ex NR := .add eIntroScr (.mul (.add (.mul (.reg cwAIdx) (.reg cwD)) (.reg cwBIdx)) (.reg cwISCR))
  have hCB_eval : eCB.eval σ = cbVal := by
    simp only [eCB, eIntroScr, Ex.eval, hσTB, hσA, hσB, hσ_g cwTBYTES (by decide),
      hσ_g cwD (by decide), hσ_g cwISCR (by decide), CWG_TBYTES, CWG_D, CWG_ISCR, cbVal, introScr, introBase]
    omega
  have hCB_all : eCB.AllLe σ B := by
    simp only [eCB, eIntroScr, Ex.AllLe, Ex.eval, hσTB, hσA, hσB,
      hσ_g cwTBYTES (by decide), hσ_g cwD (by decide), hσ_g cwISCR (by decide), CWG_TBYTES, CWG_D, CWG_ISCR]
    have h2 : a * Dcw c ≤ CELLScw c := by omega
    have h3 : (a * Dcw c + b) * ISCRcw c ≤ CELLScw c * ISCRcw c := Nat.mul_le_mul_right _ (by omega)
    have h4 : tabBase c t + 2 * TBYTEScw c = introScr c t := by unfold introScr introBase; omega
    have h6 : TBYTEScw c ≤ Acw c := by have := hAddr.2.1; unfold introBase at this; omega
    have h7 : ISCRcw c ≤ Acw c := by
      have hCELLS : 1 ≤ CELLScw c := by unfold CELLScw; exact Nat.mul_pos hDpos hDpos
      have : ISCRcw c ≤ CELLScw c * ISCRcw c := Nat.le_mul_of_pos_left _ hCELLS
      omega
    omega
  have hs1 := setE_to (w := encodeQuantumCircuit c) B cwX2 (by decide) eCB (by decide)
    σ p hcσ hCB_all (hσ_hi cwX2 (by decide)) cbVal hCB_eval (by decide)
  let ρ1 := setR σ cwX2 cbVal
  have hc1 : Clean ρ1 := hcσ.setR cwX2 (by decide) _
  -- 2. notM (.reg cwX2)
  have hnot := notM_spec (w := encodeQuantumCircuit c) B (.reg cwX2) (small_reg cwX2 (by decide)) ρ1 p hc1
    (by simp [Ex.AllLe, ρ1, setR_same]; omega)
    (by simp [Ex.eval, ρ1, setR_same, setR_other _ _ (show rW ≠ cwX2 by decide), hσ_g rW (by decide), CWG_W]; unfold Wcw; omega)
  rw [show ρ1 rW = Wcw c by simp [ρ1, setR_other _ _ (show rW ≠ cwX2 by decide), hσ_g rW (by decide), CWG_W],
      show (Ex.reg cwX2).eval ρ1 = cbVal by simp [Ex.eval, ρ1, setR_same]] at hnot
  -- 3. setE cwWC (.reg rM)
  have hsM := setE_to (w := encodeQuantumCircuit c) B cwWC (by decide) (.reg rM) (good_reg rM (by decide))
    ρ1 p hc1 (by simp [Ex.AllLe, ρ1, setR_other _ _ (show rM ≠ cwX2 by decide), hσ_g rM (by decide), CWG_M, Mcw]; omega)
    (by simp [ρ1, setR_other _ _ (show cwWC ≠ cwX2 by decide), hσ_hi cwWC (by decide)])
    (n + c.ancillas)
    (by simp [Ex.eval, ρ1, setR_other _ _ (show rM ≠ cwX2 by decide), hσ_g rM (by decide), CWG_M, Mcw])
    (by decide)
  -- 4. whileNZ cwWC cwIntroWireBody
  have hloop : ∀ (rem k : Nat), k + rem = n + c.ancillas →
      let j := (((List.finRange (n + c.ancillas)).take k).filter (workPred c t)).length
      let ρ := setR (setR (setR ρ1 cwW k) cwWC rem) cwX1 j
      let ρEnd := setR (setR (setR ρ1 cwW (n + c.ancillas)) cwWC 0) cwX1 (workFrontier c t).length
      Runs (encodeQuantumCircuit c) (.whileNZ cwWC cwIntroWireBody)
        ρ p ρEnd p (rem * (cb B 32000 3 + 4) + 2)
        (E (Wcw c) ((introCondPrefix c t a b cbVal (n + c.ancillas)).drop (introCondPrefix c t a b cbVal k).length)) := by
    intro rem; induction rem with
    | zero =>
      intro k hk
      have hkeq : k = n + c.ancillas := by omega
      subst hkeq; simp only [Nat.zero_mul, Nat.zero_add, List.drop_length]
      have htm : (List.finRange (n + c.ancillas)).take (n + c.ancillas) = List.finRange (n + c.ancillas) := by
        rw [List.take_of_length_le]; simp
      have hjeq : (((List.finRange (n + c.ancillas)).take (n + c.ancillas)).filter (workPred c t)).length =
          (workFrontier c t).length := by rw [htm]; rfl
      rw [hjeq]
      exact ⟨2, by omega, Exec.whileZ (by simp (disch := decide) only [setR_other, setR_same])⟩
    | succ rem ih =>
      intro k hk
      have hkm : k < n + c.ancillas := by omega
      have hbody := cwIntroWireBody_spec c B t a b cbVal rem k ht ha hb hk hcb_le hB
      dsimp only at hbody
      have hih := ih (k + 1) (by omega)
      have hNZ : (setR (setR (setR ρ1 cwW k) cwWC (rem + 1)) cwX1
          (((List.finRange (n + c.ancillas)).take k).filter (workPred c t)).length) cwWC ≠ 0 := by
        simp (disch := decide) only [setR_other, setR_same]; omega
      obtain ⟨c1, hc1', he1⟩ := hbody
      obtain ⟨c2, hc2', he2⟩ := hih
      refine ⟨c1 + c2 + 4, by rw [Nat.succ_mul]; omega, ?_⟩
      have hdrop : E (Wcw c) (introCondWire c t a b cbVal k
            (((List.finRange (n + c.ancillas)).take k).filter (workPred c t)).length hkm) ++
          E (Wcw c) ((introCondPrefix c t a b cbVal (n + c.ancillas)).drop (introCondPrefix c t a b cbVal (k + 1)).length) =
          E (Wcw c) ((introCondPrefix c t a b cbVal (n + c.ancillas)).drop (introCondPrefix c t a b cbVal k).length) := by
        rw [← E_append]; congr 1
        have hpre : ∀ m, m ≤ n + c.ancillas →
            ∃ rest, introCondPrefix c t a b cbVal (n + c.ancillas) = introCondPrefix c t a b cbVal m ++ rest := by
          intro m hm
          suffices ∀ d, m + d ≤ n + c.ancillas →
              ∃ rest, introCondPrefix c t a b cbVal (m + d) = introCondPrefix c t a b cbVal m ++ rest by
            simpa [show m + (n + c.ancillas - m) = n + c.ancillas by omega] using this (n + c.ancillas - m) (by omega)
          intro d; induction d with
          | zero => intro _; exact ⟨[], by simp⟩
          | succ d ihd =>
            intro hmd
            obtain ⟨r, hr⟩ := ihd (by omega)
            rw [show m + (d + 1) = (m + d) + 1 by omega, introCondPrefix_succ c t a b cbVal (m + d) (by omega)]
            exact ⟨r ++ _, by rw [hr, List.append_assoc]⟩
        obtain ⟨r2, hr2⟩ := hpre (k + 1) (by omega)
        have hsucc := introCondPrefix_succ c t a b cbVal k hkm
        rw [hr2, hsucc, List.append_assoc]; simp
      rw [← hdrop]
      exact .whileS hNZ he1 he2
  -- Combine loop + projBits + andRegG
  have hL := hloop (n + c.ancillas) 0 (by omega)
  have hLInit : setR (setR (setR ρ1 cwW 0) cwWC (n + c.ancillas)) cwX1
      (((List.finRange (n + c.ancillas)).take 0).filter (workPred c t)).length = setR ρ1 cwWC (n + c.ancillas) := by
    funext r
    by_cases h1 : r = cwX1; · subst h1; simp [setR_same, ρ1, setR_other _ _ (show cwX1 ≠ cwX2 by decide), setR_other _ _ (show cwX1 ≠ cwWC by decide), hσ_hi cwX1 (by decide)]
    by_cases h2 : r = cwWC; · subst h2; simp [setR_other _ _ h1, setR_same]
    by_cases hW : r = cwW; · subst hW; simp [setR_other _ _ h1, setR_other _ _ h2, setR_same, ρ1, setR_other _ _ (show cwW ≠ cwX2 by decide), hσ_hi cwW (by decide)]
    simp [setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ hW]
  dsimp only at hL; rw [hLInit] at hL
  have hDrop0 : (introCondPrefix c t a b cbVal (n + c.ancillas)).drop (introCondPrefix c t a b cbVal 0).length =
      introCondPrefix c t a b cbVal (n + c.ancillas) := by simp [introCondPrefix]
  rw [hDrop0] at hL
  let ρE := setR (setR (setR ρ1 cwW (n + c.ancillas)) cwWC 0) cwX1 (workFrontier c t).length
  have hclW := clear_spec (w := encodeQuantumCircuit c) cwW ρE p
  let ρE1 := setR ρE cwW 0
  have hcE1 : Clean ρE1 := (((hc1.setR cwW (by decide) _).setR cwWC (by decide) _).setR cwX1 (by decide) _).setR cwW (by decide) _
  let condW := cbVal + 2 * (workFrontier c t).length
  have hsCW := setE_to (w := encodeQuantumCircuit c) B cwW (by decide)
    (.add (.reg cwX2) (.mul (.const 2) (.reg cwX1))) (by decide) ρE1 p hcE1
    (by simp [Ex.AllLe, Ex.eval, ρE1, ρE, ρ1, setR_other _ _ (show cwX2 ≠ cwW by decide),
              setR_other _ _ (show cwX2 ≠ cwX1 by decide), setR_other _ _ (show cwX2 ≠ cwWC by decide),
              setR_other _ _ (show cwX1 ≠ cwW by decide), setR_same]; omega)
    (by simp [ρE1, setR_same]) condW
    (by simp [Ex.eval, ρE1, ρE, ρ1, setR_other _ _ (show cwX2 ≠ cwW by decide),
              setR_other _ _ (show cwX2 ≠ cwX1 by decide), setR_other _ _ (show cwX2 ≠ cwWC by decide),
              setR_other _ _ (show cwX1 ≠ cwW by decide), setR_same, condW])
    (by decide)
  let ρE2 := setR ρE1 cwW condW
  have hcl1 := clear_spec (w := encodeQuantumCircuit c) cwX1 ρE2 p
  have hcl2 := clear_spec (w := encodeQuantumCircuit c) cwX2 (setR ρE2 cwX1 0) p
  have hE2Eq : setR (setR ρE2 cwX1 0) cwX2 0 = setR σ cwW condW := by
    funext r
    by_cases h2 : r = cwX2; · subst h2; simp [setR_same, setR_other _ _ (show cwX2 ≠ cwW by decide), hσ_hi cwX2 (by decide)]
    by_cases h1 : r = cwX1; · subst h1; simp [setR_other _ _ h2, setR_same, setR_other _ _ (show cwX1 ≠ cwW by decide), hσ_hi cwX1 (by decide)]
    by_cases hW : r = cwW; · subst hW; simp [setR_other _ _ h2, setR_other _ _ h1, ρE2, setR_same]
    by_cases hWC : r = cwWC; · subst hWC; simp [setR_other _ _ h2, setR_other _ _ h1, ρE2, ρE1, ρE, setR_other _ _ hW, setR_same, hσ_hi cwWC (by decide)]
    simp [setR_other _ _ h2, setR_other _ _ h1, ρE2, ρE1, ρE, ρ1, setR_other _ _ hW, setR_other _ _ hWC]
  rw [hE2Eq] at hcl2
  let ρP0 := setR σ cwW condW
  have hcP0 : Clean ρP0 := hcσ.setR cwW (by decide) _
  let pa := projBits (activeFrontier c t) (workFrontier c t) a
  let pb := projBits (activeFrontier c t) (workFrontier c t) b
  have hpa_lt : pa < Dcw c :=
    Nat.lt_of_lt_of_le (projBits_lt _ _ a) (Nat.pow_le_pow_right (by decide) (activeFrontier_le_cutwidth c (by unfold Lcw at ht; omega)))
  have hpb_lt : pb < Dcw c :=
    Nat.lt_of_lt_of_le (projBits_lt _ _ b) (Nat.pow_le_pow_right (by decide) (activeFrontier_le_cutwidth c (by unfold Lcw at ht; omega)))
  have hPA := cwProjBits_spec c B false cwAIdx (by decide) (by decide) ρP0 p hcP0
    (by simp [ρP0, setR_other _ _ (show rM ≠ cwW by decide), hσ_g rM (by decide), CWG_M, Mcw])
    (by simp [ρP0, setR_other _ _ (show rOQ ≠ cwW by decide), hσ_g rOQ (by decide), CWG_OQ])
    ⟨by simp [ρP0, setR_other _ _ (show rFL ≠ cwW by decide), hσ_hi rFL (by decide)],
     by simp [ρP0, setR_other _ _ (show rG1 ≠ cwW by decide), hσ_hi rG1 (by decide)],
     by simp [ρP0, setR_other _ _ (show rG2 ≠ cwW by decide), hσ_hi rG2 (by decide)],
     by simp [ρP0, setR_other _ _ (show rG3 ≠ cwW by decide), hσ_hi rG3 (by decide)]⟩
    ⟨by simp [ρP0, setR_other _ _ (show cwQ1 ≠ cwW by decide), hσ_hi cwQ1 (by decide)],
     by simp [ρP0, setR_other _ _ (show cwQ2 ≠ cwW by decide), hσ_hi cwQ2 (by decide)],
     by simp [ρP0, setR_other _ _ (show cwQ3 ≠ cwW by decide), hσ_hi cwQ3 (by decide)],
     by simp [ρP0, setR_other _ _ (show cwQ4 ≠ cwW by decide), hσ_hi cwQ4 (by decide)],
     by simp [ρP0, setR_other _ _ (show cwQ5 ≠ cwW by decide), hσ_hi cwQ5 (by decide)]⟩
    ⟨by simp [ρP0, setR_other _ _ (show cwX1 ≠ cwW by decide), hσ_hi cwX1 (by decide)],
     by simp [ρP0, setR_other _ _ (show cwX2 ≠ cwW by decide), hσ_hi cwX2 (by decide)],
     by simp [ρP0, setR_other _ _ (show cwX3 ≠ cwW by decide), hσ_hi cwX3 (by decide)],
     by simp [ρP0, setR_other _ _ (show cwX4 ≠ cwW by decide), hσ_hi cwX4 (by decide)],
     by simp [ρP0, setR_other _ _ (show cwX5 ≠ cwW by decide), hσ_hi cwX5 (by decide)]⟩
    rfl (by simp [ρP0, setR_other _ _ (show cwAIdx ≠ cwW by decide), hσA]; omega)
    (by simp [ρP0, setR_other _ _ (show cwT ≠ cwW by decide), hσT]; exact ht)
    (by simp [ρP0, setR_other _ _ (show cwT ≠ cwW by decide), hσT]; unfold Dcw Kcw at hDleA; unfold Lcw at ht; omega)
  simp only [Bool.false_eq_true, ↓reduceIte, ρP0, setR_other _ _ (show cwT ≠ cwW by decide),
    setR_other _ _ (show cwAIdx ≠ cwW by decide), hσT, hσA] at hPA
  have hmovPA := move_spec (w := encodeQuantumCircuit c) cwX5 cwWC (by decide) (setR ρP0 cwX5 pa) p
  have hmovEq : setR (setR (setR ρP0 cwX5 pa) cwX5 0) cwWC
      (setR ρP0 cwX5 pa cwWC + setR ρP0 cwX5 pa cwX5) = setR ρP0 cwWC pa := by
    funext r
    by_cases hWC : r = cwWC; · subst hWC; simp [setR_same, ρP0, setR_other _ _ (show cwWC ≠ cwX5 by decide), setR_other _ _ (show cwWC ≠ cwW by decide), hσ_hi cwWC (by decide)]
    by_cases h5 : r = cwX5; · subst h5; simp [setR_other _ _ hWC, setR_same, ρP0, setR_other _ _ (show cwX5 ≠ cwW by decide), hσ_hi cwX5 (by decide)]
    simp [setR_other _ _ hWC, setR_other _ _ h5]
  rw [hmovEq] at hmovPA
  let ρP1 := setR ρP0 cwWC pa
  have hcP1 : Clean ρP1 := hcP0.setR cwWC (by decide) _
  have hPB := cwProjBits_spec c B false cwBIdx (by decide) (by decide) ρP1 p hcP1
    (by simp (disch := decide) only [ρP1, ρP0, setR_other, hσ_g rM (by decide), CWG_M, Mcw])
    (by simp (disch := decide) only [ρP1, ρP0, setR_other, hσ_g rOQ (by decide), CWG_OQ])
    ⟨by simp (disch := decide) only [ρP1, ρP0, setR_other, hσ_hi rFL (by decide)],
     by simp (disch := decide) only [ρP1, ρP0, setR_other, hσ_hi rG1 (by decide)],
     by simp (disch := decide) only [ρP1, ρP0, setR_other, hσ_hi rG2 (by decide)],
     by simp (disch := decide) only [ρP1, ρP0, setR_other, hσ_hi rG3 (by decide)]⟩
    ⟨by simp (disch := decide) only [ρP1, ρP0, setR_other, hσ_hi cwQ1 (by decide)],
     by simp (disch := decide) only [ρP1, ρP0, setR_other, hσ_hi cwQ2 (by decide)],
     by simp (disch := decide) only [ρP1, ρP0, setR_other, hσ_hi cwQ3 (by decide)],
     by simp (disch := decide) only [ρP1, ρP0, setR_other, hσ_hi cwQ4 (by decide)],
     by simp (disch := decide) only [ρP1, ρP0, setR_other, hσ_hi cwQ5 (by decide)]⟩
    ⟨by simp (disch := decide) only [ρP1, ρP0, setR_other, hσ_hi cwX1 (by decide)],
     by simp (disch := decide) only [ρP1, ρP0, setR_other, hσ_hi cwX2 (by decide)],
     by simp (disch := decide) only [ρP1, ρP0, setR_other, hσ_hi cwX3 (by decide)],
     by simp (disch := decide) only [ρP1, ρP0, setR_other, hσ_hi cwX4 (by decide)],
     by simp (disch := decide) only [ρP1, ρP0, setR_other, hσ_hi cwX5 (by decide)]⟩
    rfl (by simp (disch := decide) only [ρP1, ρP0, setR_other, hσB]; omega)
    (by simp (disch := decide) only [ρP1, ρP0, setR_other, hσT]; exact ht)
    (by simp (disch := decide) only [ρP1, ρP0, setR_other, hσT]; unfold Dcw Kcw at hDleA; unfold Lcw at ht; omega)
  simp only [Bool.false_eq_true, ↓reduceIte, ρP1, ρP0, setR_other _ _ (show cwT ≠ cwWC by decide),
    setR_other _ _ (show cwT ≠ cwW by decide), setR_other _ _ (show cwBIdx ≠ cwWC by decide),
    setR_other _ _ (show cwBIdx ≠ cwW by decide), hσT, hσB] at hPB
  let ρP2 := setR ρP1 cwX5 pb
  have hcP2 : Clean ρP2 := hcP1.setR cwX5 (by decide) _
  let srcAddr := tabBase c t + cellOff c pa pb
  let dstAddr := introBase c t + cellOff c a b
  have hsrc_end : srcAddr + Bcw c ≤ Acw c := by
    have hidxP := cellIdx_lt c hpa_lt hpb_lt
    have h1 : (pa * Dcw c + pb + 1) * Bcw c ≤ CELLScw c * Bcw c := Nat.mul_le_mul_right _ hidxP
    rw [Nat.succ_mul] at h1
    have := hAddr.2.1; unfold srcAddr cellOff introBase TBYTEScw at *; omega
  have hdst_end : dstAddr + Bcw c ≤ Acw c := by
    have h1 : (a * Dcw c + b + 1) * Bcw c ≤ CELLScw c * Bcw c := Nat.mul_le_mul_right _ hidx
    rw [Nat.succ_mul] at h1
    have := hAddr.2.1; unfold dstAddr cellOff TBYTEScw at *; omega
  have hsSrc := setE_to (w := encodeQuantumCircuit c) B cwX1 (by decide)
    (.add (.reg cwTB) (eCellOff cwWC cwX5)) (by decide) ρP2 p hcP2
    (by simp (disch := decide) only [eCellOff, Ex.AllLe, Ex.eval, ρP2, ρP1, ρP0, setR_other, setR_same, hσTB, hσ_g cwD (by decide), hσ_g cwB (by decide), CWG_D, CWG_B]
        have hidxP := cellIdx_lt c hpa_lt hpb_lt
        have h1 : pa * Dcw c ≤ CELLScw c := by omega
        have h2 : pa * Dcw c + pb ≤ CELLScw c := by omega
        have h3 : (pa * Dcw c + pb) * Bcw c ≤ TBYTEScw c := Nat.mul_le_mul_right _ h2
        have hB_le : Bcw c ≤ Acw c := by unfold Acw OUTcw diffCarry diffBase thrBase t3Carry t3Base t2Carry t2Base; omega
        have hTB_le : TBYTEScw c ≤ Acw c := by have := hAddr.2.1; unfold introBase at this; omega
        unfold srcAddr cellOff at hsrc_end; omega)
    (by simp (disch := decide) only [ρP2, ρP1, ρP0, setR_other, hσ_hi cwX1 (by decide)])
    srcAddr
    (by simp (disch := decide) only [eCellOff, Ex.eval, ρP2, ρP1, ρP0, setR_other, setR_same, hσTB, hσ_g cwD (by decide), hσ_g cwB (by decide), CWG_D, CWG_B]; rfl)
    (by decide)
  let ρP3 := setR ρP2 cwX1 srcAddr
  have hcP3 : Clean ρP3 := hcP2.setR cwX1 (by decide) _
  have hsDst := setE_to (w := encodeQuantumCircuit c) B cwX2 (by decide)
    (.add eIntroBase (eCellOff cwAIdx cwBIdx)) (by decide) ρP3 p hcP3
    (by simp (disch := decide) only [eIntroBase, eCellOff, Ex.AllLe, Ex.eval, ρP3, ρP2, ρP1, ρP0, setR_other, hσTB, hσA, hσB, hσ_g cwTBYTES (by decide), hσ_g cwD (by decide), hσ_g cwB (by decide), CWG_TBYTES, CWG_D, CWG_B]
        have h1 : a * Dcw c ≤ CELLScw c := by omega
        have h2 : a * Dcw c + b ≤ CELLScw c := by omega
        have h3 : (a * Dcw c + b) * Bcw c ≤ TBYTEScw c := Nat.mul_le_mul_right _ h2
        have hTB_le : TBYTEScw c ≤ Acw c := by have := hAddr.2.1; unfold introBase at this; omega
        have hB_le : Bcw c ≤ Acw c := by unfold Acw OUTcw diffCarry diffBase thrBase t3Carry t3Base t2Carry t2Base; omega
        have h4 : tabBase c t + TBYTEScw c ≤ Acw c := by have := hAddr.2.1; unfold introBase at this; omega
        unfold dstAddr cellOff introBase at hdst_end; omega)
    (by simp (disch := decide) only [ρP3, ρP2, ρP1, ρP0, setR_other, hσ_hi cwX2 (by decide)])
    dstAddr
    (by simp (disch := decide) only [eIntroBase, eCellOff, Ex.eval, ρP3, ρP2, ρP1, ρP0, setR_other, hσTB, hσA, hσB, hσ_g cwTBYTES (by decide), hσ_g cwD (by decide), hσ_g cwB (by decide), CWG_TBYTES, CWG_D, CWG_B]; rfl)
    (by decide)
  let ρP4 := setR ρP3 cwX2 dstAddr
  have hcP4 : Clean ρP4 := hcP3.setR cwX2 (by decide) _
  have hAnd := cwEmitAndReg_spec (w := encodeQuantumCircuit c) B cwW cwX1 cwX2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρP4 p hcP4
    (by simp (disch := decide) only [ρP4, ρP3, ρP2, ρP1, ρP0, setR_other, hσ_hi cwQ2 (by decide)])
    (by simp (disch := decide) only [ρP4, ρP3, ρP2, ρP1, ρP0, setR_other, hσ_hi cwQ3 (by decide)])
    (by simp (disch := decide) only [ρP4, ρP3, ρP2, ρP1, ρP0, setR_other, hσ_g cwB (by decide), CWG_B]
        have : Bcw c ≤ Acw c := by unfold Acw OUTcw diffCarry diffBase thrBase t3Carry t3Base t2Carry t2Base; omega
        omega)
    (by simp (disch := decide) only [ρP4, ρP3, ρP2, ρP1, ρP0, setR_other, setR_same, hσ_g cwB (by decide), hσ_g rW (by decide), CWG_B, CWG_W]
        unfold Wcw; omega)
  simp (disch := decide) only [ρP4, ρP3, ρP2, ρP1, ρP0, setR_other, setR_same, hσ_g cwB (by decide), hσ_g rW (by decide), CWG_B, CWG_W] at hAnd
  have hcX1 := clear_spec (w := encodeQuantumCircuit c) cwX1 ρP4 p
  have hcX2 := clear_spec (w := encodeQuantumCircuit c) cwX2 (setR ρP4 cwX1 0) p
  have hcX5 := clear_spec (w := encodeQuantumCircuit c) cwX5 (setR (setR ρP4 cwX1 0) cwX2 0) p
  have hcWC := clear_spec (w := encodeQuantumCircuit c) cwWC (setR (setR (setR ρP4 cwX1 0) cwX2 0) cwX5 0) p
  have hcW  := clear_spec (w := encodeQuantumCircuit c) cwW (setR (setR (setR (setR ρP4 cwX1 0) cwX2 0) cwX5 0) cwWC 0) p
  have hFinalEq : setR (setR (setR (setR (setR ρP4 cwX1 0) cwX2 0) cwX5 0) cwWC 0) cwW 0 = σ := by
    funext r
    by_cases hW : r = cwW; · subst hW; simp [setR_same, hσ_hi cwW (by decide)]
    by_cases hWC : r = cwWC; · subst hWC; simp [setR_other _ _ hW, setR_same, hσ_hi cwWC (by decide)]
    by_cases h5 : r = cwX5; · subst h5; simp [setR_other _ _ hW, setR_other _ _ hWC, setR_same, hσ_hi cwX5 (by decide)]
    by_cases h2 : r = cwX2; · subst h2; simp [setR_other _ _ hW, setR_other _ _ hWC, setR_other _ _ h5, setR_same, hσ_hi cwX2 (by decide)]
    by_cases h1 : r = cwX1; · subst h1; simp [setR_other _ _ hW, setR_other _ _ hWC, setR_other _ _ h5, setR_other _ _ h2, setR_same, hσ_hi cwX1 (by decide)]
    simp [ρP4, ρP3, ρP2, ρP1, ρP0, setR_other _ _ hW, setR_other _ _ hWC, setR_other _ _ h5, setR_other _ _ h2, setR_other _ _ h1]
  rw [hFinalEq] at hcW
  have hmul : (n + c.ancillas) * (cb B 32000 3 + 4) + 2 ≤ cb B 32500 4 := by
    have h4 : 4 ≤ cb B 4 3 := le_cb B 4 3
    have hle1 : cb B 32000 3 + 4 ≤ cb B 32004 3 := by unfold cb at *; omega
    have hle1m : (n + c.ancillas) * (cb B 32000 3 + 4) ≤ (n + c.ancillas) * cb B 32004 3 :=
      Nat.mul_le_mul_left _ hle1
    have hle2 : (n + c.ancillas) * cb B 32004 3 ≤ cb B 32004 4 := by
      calc (n + c.ancillas) * cb B 32004 3
          ≤ (B + 1) * (32004 * (B + 1) ^ 3) := Nat.mul_le_mul_right _ (by omega)
        _ = 32004 * ((B + 1) ^ 3 * (B + 1)) := by rw [Nat.mul_left_comm, Nat.mul_comm (B + 1) ((B + 1) ^ 3)]
        _ = cb B 32004 4 := by unfold cb; rw [Nat.pow_succ (B + 1) 3]
    have h2 : 2 ≤ cb B 2 4 := le_cb B 2 4
    unfold cb at hle1m hle2 h2 ⊢; omega
  have hD2 : cb B 3000 2 ≤ cb B 3000 4 := cb_d (by decide)
  have hD3a : cb B 620 2 ≤ cb B 620 4 := cb_d (by decide)
  have hD3b : cb B 6200 3 ≤ cb B 6200 4 := cb_d (by decide)
  have hD3c : cb B 620 3 ≤ cb B 620 4 := cb_d (by decide)
  have hv1 : ρE cwW ≤ B := by simp (disch := decide) only [ρE, setR_other, setR_same]; omega
  have hv2 : ρE2 cwX1 ≤ B := by simp (disch := decide) only [ρE2, ρE1, ρE, setR_other, setR_same]; omega
  have hv3 : setR ρE2 cwX1 0 cwX2 ≤ B := by simp (disch := decide) only [ρE2, ρE1, ρE, ρ1, setR_other, setR_same]; omega
  have hv4 : setR ρP0 cwX5 pa cwX5 ≤ B := by simp only [setR_same]; omega
  have hv5 : ρP4 cwX1 ≤ B := by simp (disch := decide) only [ρP4, ρP3, setR_other, setR_same]; omega
  have hv6 : setR ρP4 cwX1 0 cwX2 ≤ B := by simp (disch := decide) only [ρP4, setR_other, setR_same]; omega
  have hv7 : setR (setR ρP4 cwX1 0) cwX2 0 cwX5 ≤ B := by simp (disch := decide) only [ρP4, ρP3, ρP2, setR_other, setR_same]; omega
  have hv8 : setR (setR (setR ρP4 cwX1 0) cwX2 0) cwX5 0 cwWC ≤ B := by simp (disch := decide) only [ρP4, ρP3, ρP2, ρP1, setR_other, setR_same]; omega
  have hv9 : setR (setR (setR (setR ρP4 cwX1 0) cwX2 0) cwX5 0) cwWC 0 cwW ≤ B := by simp (disch := decide) only [ρP4, ρP3, ρP2, ρP1, ρP0, setR_other, setR_same]; omega
  have hcl_end : Runs (encodeQuantumCircuit c)
      (.seq (clear cwX1) (.seq (clear cwX2) (.seq (clear cwX5) (.seq (clear cwWC) (clear cwW)))))
      ρP4 p σ p (cb B 60 4) [] :=
    ((hcX1.seq (hcX2.seq (hcX5.seq (hcWC.seq hcW)))).mono (by
      have hlin := Nat.le_trans (cb_lin (B := B) 30 10 (Nat.le_refl B))
        (Nat.le_trans (cb_c (c' := 60) (by decide)) (cb_d (d' := 4) (by decide)))
      omega)).out (by simp)
  have htail : Runs (encodeQuantumCircuit c)
      (.seq (cwProjBits false cwAIdx) (.seq (move cwX5 cwWC) (.seq (cwProjBits false cwBIdx)
        (.seq (setE cwX1 (.add (.reg cwTB) (eCellOff cwWC cwX5)))
          (.seq (setE cwX2 (.add eIntroBase (eCellOff cwAIdx cwBIdx)))
            (.seq (cwEmitAndReg cwW cwX1 cwX2)
              (.seq (clear cwX1) (.seq (clear cwX2) (.seq (clear cwX5) (.seq (clear cwWC) (clear cwW)))))))))))
      ρP0 p σ p (cb B 40000 4) (E (Wcw c) (andRegG (Bcw c) condW srcAddr dstAddr)) :=
    ((hPA.seq (hmovPA.seq (hPB.seq (hsSrc.seq (hsDst.seq (hAnd.seq hcl_end)))))).mono (by
      have hlin := Nat.le_trans (cb_lin (B := B) 6 2 hv4)
        (Nat.le_trans (cb_c (c' := 20) (by decide)) (cb_d (d' := 4) (by decide)))
      unfold cb at *; omega)).out (by simp)
  have hmid : Runs (encodeQuantumCircuit c)
      (.seq (clear cwW) (.seq (setE cwW (.add (.reg cwX2) (.mul (.const 2) (.reg cwX1))))
        (.seq (clear cwX1) (.seq (clear cwX2)
          (.seq (cwProjBits false cwAIdx) (.seq (move cwX5 cwWC) (.seq (cwProjBits false cwBIdx)
            (.seq (setE cwX1 (.add (.reg cwTB) (eCellOff cwWC cwX5)))
              (.seq (setE cwX2 (.add eIntroBase (eCellOff cwAIdx cwBIdx)))
                (.seq (cwEmitAndReg cwW cwX1 cwX2)
                  (.seq (clear cwX1) (.seq (clear cwX2) (.seq (clear cwX5) (.seq (clear cwWC) (clear cwW)))))))))))))))
      ρE p σ p (cb B 41000 4) (E (Wcw c) (andRegG (Bcw c) condW srcAddr dstAddr)) :=
    ((hclW.seq (hsCW.seq (hcl1.seq (hcl2.seq htail)))).mono (by
      have hlin := Nat.le_trans (cb_lin (B := B) 18 6 (Nat.le_refl B))
        (Nat.le_trans (cb_c (c' := 40) (by decide)) (cb_d (d' := 4) (by decide)))
      unfold cb at *; omega)).out (by simp)
  refine ((hs1.seq (hnot.seq (hsM.seq (hL.seq hmid)))).mono (by unfold cb at *; omega)).out ?_
  simp only [List.nil_append, introCellNG, E_append, List.append_assoc, introCondPrefix_full]
  rfl

theorem cwIntroStage_spec {n : Nat} (c : QuantumCircuit n) (B t : Nat) (ht : t < Lcw c)
    (hB : 20 * (n + c.ancillas + Acw c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    let dW := 2 ^ (workFrontier c t).length
    let σ := CWStepBase c t dW
    let p := (encodeQuantumCircuit c).length
    Runs (encodeQuantumCircuit c) cwIntroStage σ p σ p (cb B 85000 6)
      (E (Wcw c) (introStageNG c t)) := by
  intro dW σ p
  have hWleK : (workFrontier c t).length ≤ cutwidth c := workFrontier_le_cutwidth c ht
  have hdWleD : dW ≤ Dcw c := Nat.pow_le_pow_right (by decide) hWleK
  have hDleA : Dcw c ≤ Acw c := cw_D_le_A c
  have hOuter := loopE_spec (w := encodeQuantumCircuit c) B cwAIdx cwAC (by decide) (by decide) (by decide)
    (.reg cwDW) (by decide) (loopE cwBIdx cwBC (.reg cwDW) cwIntroCell)
    σ p (CWStepBase_clean c t dW)
    (by simp (disch := decide) only [σ, CWStepBase, setR_other, CWG_hi c cwAIdx (by decide)])
    (by simp (disch := decide) only [σ, CWStepBase, setR_other, CWG_hi c cwAC (by decide)])
    (by simp [Ex.AllLe, σ, CWStepBase, setR_same]; omega)
    82000 5 (by decide)
    (fun a => E (Wcw c) ((List.range dW).flatMap fun b => introCellNG c t a b))
    (fun a ha => by
      simp only [Ex.eval, σ, CWStepBase, setR_same] at ha
      let ρa := setR (setR σ cwAIdx a) cwAC (dW - a)
      have hInner := loopE_spec (w := encodeQuantumCircuit c) B cwBIdx cwBC (by decide) (by decide) (by decide)
        (.reg cwDW) (by decide) cwIntroCell ρa p
        (((CWStepBase_clean c t dW).setR _ (by decide) _).setR _ (by decide) _)
        (by simp (disch := decide) only [ρa, σ, CWStepBase, setR_other, CWG_hi c cwBIdx (by decide)])
        (by simp (disch := decide) only [ρa, σ, CWStepBase, setR_other, CWG_hi c cwBC (by decide)])
        (by simp (disch := decide) only [Ex.AllLe, ρa, σ, CWStepBase, setR_other, setR_same]; omega)
        80000 4 (by decide)
        (fun b => E (Wcw c) (introCellNG c t a b))
        (fun b hb => by
          simp (disch := decide) only [Ex.eval, ρa, σ, CWStepBase, setR_other, setR_same] at hb
          exact cwIntroCell_spec c B t a b ht ha hb hB)
      simp (disch := decide) only [Ex.eval, ρa, σ, CWStepBase, setR_other, setR_same] at hInner
      exact (hInner.mono (cb_c (by decide))).out (by simp [E_flatMap]))
  simp only [Ex.eval, σ, CWStepBase, setR_same] at hOuter
  exact (hOuter.mono (cb_c (by decide))).out (by simp [introStageNG, dW, E_flatMap])


/-! #### Gate-stage emitter: `cwGateCell`, `cwGateStage` -/

private def cwEmitIntroToGate : Stmt NR :=
  .seq (setE cwX3 (.add eIntroBase (eCellOff cwX1 cwX2)))
    (.seq (setE cwX4 (.add eGateBase (eCellOff cwAIdx cwBIdx)))
      (.seq (cwEmitCopyReg cwX3 cwX4)
        (.seq (clear cwX3) (.seq (clear cwX4) (.seq (clear cwX1) (clear cwX2))))))

private def eGateScrCell : Ex NR :=
  .add eGateScr (.mul (.add (.mul (.reg cwAIdx) (.reg cwD)) (.reg cwBIdx)) (.reg cwGSCR))

private def cwGateH1 : Stmt NR :=
  .seq (cwSetBitVal false cwAIdx cwX5 cwW)
    (.seq (cwSetBitVal false cwBIdx cwX5 cwWC)
      (.seq (cwSetBitVal true cwBIdx cwX5 cwX1)
        (.seq (setE cwX2 (.add eIntroBase (eCellOff cwW cwWC)))
          (.seq (setE cwX3 (.add eIntroBase (eCellOff cwW cwX1)))
            (.seq (clear cwW)
              (.seq (clear cwWC)
                (.seq (clear cwX1)
                  (.seq (setE cwX4 eGateScrCell)
                    (.seq (setE cwW (.add (.reg cwX4) (.reg cwB)))
                      (.seq (cwExtractBit cwBIdx cwX5 cwQ1)
                        (.seq (cwEmitAddSub cwQ1 cwX2 cwX3 cwX4 cwW)
                          (.seq (clear cwQ1)
                            (.seq (clear cwX2)
                              (.seq (clear cwX3)
                                (.seq (clear cwX4) (clear cwW))))))))))))))))

private def cwGateH2 : Stmt NR :=
  .seq (cwSetBitVal true cwAIdx cwX5 cwW)
    (.seq (cwSetBitVal false cwBIdx cwX5 cwWC)
      (.seq (setE cwX3 (.add eIntroBase (eCellOff cwW cwWC)))
        (.seq (clear cwW)
          (.seq (clear cwWC)
            (.seq (setE cwX2 eGateScrCell)
              (.seq (setE cwX4 (.add (.add (.reg cwX2) (.reg cwB)) (.reg cwC)))
                (.seq (setE cwW (.add (.reg cwX4) (.reg cwB)))
                  (.seq (cwExtractBit cwAIdx cwX5 cwQ1)
                    (.seq (cwEmitAddSub cwQ1 cwX2 cwX3 cwX4 cwW)
                      (.seq (clear cwQ1)
                        (.seq (clear cwX2)
                          (.seq (clear cwX3)
                            (.seq (clear cwX4) (clear cwW))))))))))))))

private def cwGateH3 : Stmt NR :=
  .seq (cwSetBitVal true cwAIdx cwX5 cwW)
    (.seq (cwSetBitVal true cwBIdx cwX5 cwWC)
      (.seq (setE cwX3 (.add eIntroBase (eCellOff cwW cwWC)))
        (.seq (clear cwW)
          (.seq (clear cwWC)
            (.seq (setE cwX1 eGateScrCell)
              (.seq (setE cwX2 (.add (.add (.reg cwX1) (.reg cwB)) (.reg cwC)))
                (.seq (clear cwX1)
                  (.seq (setE cwX4 (.add eGateBase (eCellOff cwAIdx cwBIdx)))
                    (.seq (setE cwW (.add (.add (.reg cwX2) (.reg cwB)) (.reg cwC)))
                      (.seq (cwExtractBit cwAIdx cwX5 cwX1)
                        (.seq (cwExtractBit cwBIdx cwX5 cwWC)
                          (.seq (setE cwQ1 (cwDiff cwX1 cwWC))
                            (.seq (clear cwX1)
                              (.seq (clear cwWC)
                                (.seq (cwEmitAddSub cwQ1 cwX2 cwX3 cwX4 cwW)
                                  (.seq (clear cwQ1)
                                    (.seq (clear cwX2)
                                      (.seq (clear cwX3)
                                        (.seq (clear cwX4) (clear cwW))))))))))))))))))))

private def cwGateCNOT : Stmt NR :=
  .seq (cwCountPred true cwWC cwX4)
    (.seq (clear cwWC)
      (.seq (cwExtractBit cwAIdx cwX4 cwQ1)
        (.seq (ifE (.reg cwQ1) (setE cwX1 (.reg cwAIdx)) (.seq (clear cwQ1) (cwFlipBit cwAIdx cwX5 cwX1)))
          (.seq (cwExtractBit cwBIdx cwX4 cwQ1)
            (.seq (ifE (.reg cwQ1) (setE cwX2 (.reg cwBIdx)) (.seq (clear cwQ1) (cwFlipBit cwBIdx cwX5 cwX2)))
              (.seq (clear cwX4) cwEmitIntroToGate))))))

private def cwGateToff : Stmt NR :=
  .seq (cwCountPred true cwWC cwX4)
    (.seq (clear cwWC)
      (.seq (cwCountPred true cwX3 cwWC)
        (.seq (clear cwX3)
          (.seq (cwExtractBit cwAIdx cwX4 cwW)
            (.seq (cwExtractBit cwAIdx cwWC cwX3)
              (.seq (ifE (.mul (.reg cwW) (.reg cwX3))
                  (setE cwX1 (.reg cwAIdx))
                  (cwFlipBit cwAIdx cwX5 cwX1))
                (.seq (clear cwW)
                  (.seq (clear cwX3)
                    (.seq (cwExtractBit cwBIdx cwX4 cwW)
                      (.seq (cwExtractBit cwBIdx cwWC cwX3)
                        (.seq (ifE (.mul (.reg cwW) (.reg cwX3))
                            (setE cwX2 (.reg cwBIdx))
                            (cwFlipBit cwBIdx cwX5 cwX2))
                          (.seq (clear cwW)
                            (.seq (clear cwX3)
                              (.seq (clear cwX4)
                                (.seq (clear cwWC) cwEmitIntroToGate)))))))))))))))

/-- Emit `gateCellNG c t a b` with `cwT=t, cwTB=tabBase c t, cwAIdx=a, cwBIdx=b`. -/
def cwGateCell : Stmt NR :=
  .seq cwFetchGate
    (.seq (move cwX1 cwW)
      (.seq (move cwX2 cwWC)
        (.seq (cwCountPred true cwX4 cwX5)
          (.seq (clear cwX4)
            (.seq (.dec cwW)
              (.seq (ifE (.reg cwW)
                -- tag 1: X
                (.seq (cwFlipBit cwAIdx cwX5 cwX1)
                  (.seq (cwFlipBit cwBIdx cwX5 cwX2) cwEmitIntroToGate))
                (.seq (.dec cwW)
                  (ifE (.reg cwW)
                    -- tag 2: CNOT
                    cwGateCNOT
                    (.seq (.dec cwW)
                      (ifE (.reg cwW)
                        -- tag 3: Toffoli
                        cwGateToff
                        -- tag 4: H
                        (.seq (.dec cwW) (.seq cwGateH1 (.seq cwGateH2 cwGateH3))))))))
                (clear cwX5)))))))

/-- Emit `gateStageNG c t` with `cwT=t, cwTB=tabBase c t, cwDW=2^(workFrontier c t).length`. -/
def cwGateStage : Stmt NR :=
  loopE cwAIdx cwAC (.reg cwDW)
    (loopE cwBIdx cwBC (.reg cwDW) cwGateCell)

private theorem cwEmitIntroToGate_spec {n : Nat} (c : QuantumCircuit n) (B t a b fa fb : Nat)
    (ht : t < Lcw c)
    (ha : a < 2 ^ (workFrontier c t).length) (hb : b < 2 ^ (workFrontier c t).length)
    (hfa : fa < Dcw c) (hfb : fb < Dcw c)
    (hB : 20 * (n + c.ancillas + Acw c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B)
    (it : Nat) :
    let dW := 2 ^ (workFrontier c t).length
    let σ := setR (CWCellBase c t dW dW a b) cwX5 it
    let ρ := setR (setR σ cwX1 fa) cwX2 fb
    let p := (encodeQuantumCircuit c).length
    Runs (encodeQuantumCircuit c) cwEmitIntroToGate ρ p σ p (cb B 9000 3)
      (E (Wcw c) (copyRegG (Bcw c) (introBase c t + cellOff c fa fb) (gateBase c t + cellOff c a b))) := by
  intro dW σ ρ p
  have hWleK : (workFrontier c t).length ≤ cutwidth c := workFrontier_le_cutwidth c ht
  have hdWleD : dW ≤ Dcw c := Nat.pow_le_pow_right (by decide) hWleK
  have haD : a < Dcw c := Nat.lt_of_lt_of_le ha hdWleD
  have hbD : b < Dcw c := Nat.lt_of_lt_of_le hb hdWleD
  have hAddr := cw_step_addr_le c ht
  have hDpos : 1 ≤ Dcw c := Nat.one_le_pow _ _ (by decide)
  have hDleA : Dcw c ≤ Acw c := cw_D_le_A c
  have hCL_le : CELLScw c ≤ Acw c := by
    have hB4 : 4 ≤ Bcw c := by unfold Bcw; omega
    have h1 : CELLScw c ≤ CELLScw c * Bcw c := Nat.le_mul_of_pos_right _ (by omega)
    have := hAddr.2.1; unfold TBYTEScw introBase at *; omega
  have hB_le : Bcw c ≤ Acw c := by unfold Acw OUTcw diffCarry diffBase thrBase t3Carry t3Base t2Carry t2Base; omega
  have hTB_le : TBYTEScw c ≤ Acw c := by have := hAddr.2.1; unfold introBase at this; omega
  have hidx_f := cellIdx_lt c hfa hfb
  have hidx_ab := cellIdx_lt c haD hbD
  let src := introBase c t + cellOff c fa fb
  let dst := gateBase c t + cellOff c a b
  have hsrc_end : src + Bcw c ≤ Acw c := by
    have h1 : (fa * Dcw c + fb + 1) * Bcw c ≤ CELLScw c * Bcw c := Nat.mul_le_mul_right _ hidx_f
    rw [Nat.succ_mul] at h1; have := hAddr.2.1; unfold src cellOff TBYTEScw at *; omega
  have hdst_end : dst + Bcw c ≤ Acw c := by
    have h1 : (a * Dcw c + b + 1) * Bcw c ≤ CELLScw c * Bcw c := Nat.mul_le_mul_right _ hidx_ab
    rw [Nat.succ_mul] at h1; have := hAddr.2.2.2.1; unfold dst cellOff TBYTEScw at *; omega
  have hcρ : Clean ρ := (((CWCellBase_clean c t dW dW a b).setR cwX5 (by decide) _).setR cwX1 (by decide) _).setR cwX2 (by decide) _
  have hσ_g : ∀ r : Rg, r.val < 20 → CWCellBase c t dW dW a b r = CWG c r := CWCellBase_g c t dW dW a b
  have hσ_hi : ∀ r : Rg, 48 ≤ r.val → CWCellBase c t dW dW a b r = 0 := CWCellBase_hi c t dW dW a b
  have hσTB : CWCellBase c t dW dW a b cwTB = tabBase c t := by simp (disch := decide) only [CWCellBase, CWStepBase, setR_other, setR_same]
  have hσA : CWCellBase c t dW dW a b cwAIdx = a := by simp (disch := decide) only [CWCellBase, CWStepBase, setR_other, setR_same]
  have hσB : CWCellBase c t dW dW a b cwBIdx = b := by simp (disch := decide) only [CWCellBase, CWStepBase, setR_other, setR_same]
  have hsSrc := setE_to (w := encodeQuantumCircuit c) B cwX3 (by decide)
    (.add eIntroBase (eCellOff cwX1 cwX2)) (by decide) ρ p hcρ
    (by simp (disch := decide) only [eIntroBase, eCellOff, Ex.AllLe, Ex.eval, ρ, σ, setR_other, setR_same, hσTB, hσ_g cwTBYTES (by decide), hσ_g cwD (by decide), hσ_g cwB (by decide), CWG_TBYTES, CWG_D, CWG_B]
        have h1 : fa * Dcw c ≤ CELLScw c := by omega
        have h2 : (fa * Dcw c + fb) * Bcw c ≤ TBYTEScw c := Nat.mul_le_mul_right _ (by omega)
        have h3 : tabBase c t + TBYTEScw c ≤ Acw c := by have := hAddr.2.1; unfold introBase at this; omega
        unfold src cellOff introBase at hsrc_end; omega)
    (by simp (disch := decide) only [ρ, σ, setR_other, hσ_hi cwX3 (by decide)])
    src
    (by simp (disch := decide) only [eIntroBase, eCellOff, Ex.eval, ρ, σ, setR_other, setR_same, hσTB, hσ_g cwTBYTES (by decide), hσ_g cwD (by decide), hσ_g cwB (by decide), CWG_TBYTES, CWG_D, CWG_B]; rfl)
    (by decide)
  let ρ1 := setR ρ cwX3 src
  have hc1 : Clean ρ1 := hcρ.setR cwX3 (by decide) _
  have hsDst := setE_to (w := encodeQuantumCircuit c) B cwX4 (by decide)
    (.add eGateBase (eCellOff cwAIdx cwBIdx)) (by decide) ρ1 p hc1
    (by simp (disch := decide) only [eGateBase, eIntroScr, eCellOff, Ex.AllLe, Ex.eval, ρ1, ρ, σ, setR_other, hσTB, hσA, hσB, hσ_g cwTBYTES (by decide), hσ_g cwCELLS (by decide), hσ_g cwISCR (by decide), hσ_g cwD (by decide), hσ_g cwB (by decide), CWG_TBYTES, CWG_CELLS, CWG_ISCR, CWG_D, CWG_B]
        have h1 : a * Dcw c ≤ CELLScw c := by omega
        have h2 : (a * Dcw c + b) * Bcw c ≤ TBYTEScw c := Nat.mul_le_mul_right _ (by omega)
        have h3 : tabBase c t + 2 * TBYTEScw c = introScr c t := by unfold introScr introBase; omega
        have h4 : introScr c t + CELLScw c * ISCRcw c = gateBase c t := rfl
        have h5 : ISCRcw c ≤ Acw c := by
          have hCELLS : 1 ≤ CELLScw c := by unfold CELLScw; exact Nat.mul_pos hDpos hDpos
          have : ISCRcw c ≤ CELLScw c * ISCRcw c := Nat.le_mul_of_pos_left _ hCELLS
          omega
        unfold dst cellOff at hdst_end; omega)
    (by simp (disch := decide) only [ρ1, ρ, σ, setR_other, hσ_hi cwX4 (by decide)])
    dst
    (by simp (disch := decide) only [eGateBase, eIntroScr, eCellOff, Ex.eval, ρ1, ρ, σ, setR_other, hσTB, hσA, hσB, hσ_g cwTBYTES (by decide), hσ_g cwCELLS (by decide), hσ_g cwISCR (by decide), hσ_g cwD (by decide), hσ_g cwB (by decide), CWG_TBYTES, CWG_CELLS, CWG_ISCR, CWG_D, CWG_B]
        unfold dst gateBase introScr introBase cellOff; omega)
    (by decide)
  let ρ2 := setR ρ1 cwX4 dst
  have hc2 : Clean ρ2 := hc1.setR cwX4 (by decide) _
  have hCopy := cwEmitCopyReg_spec (w := encodeQuantumCircuit c) B cwX3 cwX4
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ρ2 p hc2
    (by simp (disch := decide) only [ρ2, ρ1, ρ, σ, setR_other, hσ_hi cwQ2 (by decide)])
    (by simp (disch := decide) only [ρ2, ρ1, ρ, σ, setR_other, hσ_hi cwQ3 (by decide)])
    (by simp (disch := decide) only [ρ2, ρ1, ρ, σ, setR_other, hσ_g cwB (by decide), CWG_B]; omega)
    (by simp (disch := decide) only [ρ2, ρ1, ρ, σ, setR_other, setR_same, hσ_g cwB (by decide), hσ_g rW (by decide), CWG_B, CWG_W]; unfold Wcw; omega)
  simp (disch := decide) only [ρ2, ρ1, ρ, σ, setR_other, setR_same, hσ_g cwB (by decide), hσ_g rW (by decide), CWG_B, CWG_W] at hCopy
  have hc3 := clear_spec (w := encodeQuantumCircuit c) cwX3 ρ2 p
  have hc4 := clear_spec (w := encodeQuantumCircuit c) cwX4 (setR ρ2 cwX3 0) p
  have hc1' := clear_spec (w := encodeQuantumCircuit c) cwX1 (setR (setR ρ2 cwX3 0) cwX4 0) p
  have hc2' := clear_spec (w := encodeQuantumCircuit c) cwX2 (setR (setR (setR ρ2 cwX3 0) cwX4 0) cwX1 0) p
  have hEndEq : setR (setR (setR (setR ρ2 cwX3 0) cwX4 0) cwX1 0) cwX2 0 = σ := by
    funext r
    by_cases h2 : r = cwX2; · subst h2; simp [setR_same, σ, setR_other _ _ (show cwX2 ≠ cwX5 by decide), hσ_hi cwX2 (by decide)]
    by_cases h1 : r = cwX1; · subst h1; simp [setR_other _ _ h2, setR_same, σ, setR_other _ _ (show cwX1 ≠ cwX5 by decide), hσ_hi cwX1 (by decide)]
    by_cases h4 : r = cwX4; · subst h4; simp [setR_other _ _ h2, setR_other _ _ h1, setR_same, σ, setR_other _ _ (show cwX4 ≠ cwX5 by decide), hσ_hi cwX4 (by decide)]
    by_cases h3 : r = cwX3; · subst h3; simp [setR_other _ _ h2, setR_other _ _ h1, setR_other _ _ h4, setR_same, σ, setR_other _ _ (show cwX3 ≠ cwX5 by decide), hσ_hi cwX3 (by decide)]
    simp [ρ2, ρ1, ρ, setR_other _ _ h2, setR_other _ _ h1, setR_other _ _ h4, setR_other _ _ h3]
  rw [hEndEq] at hc2'
  have hcl : Runs (encodeQuantumCircuit c)
      (.seq (clear cwX3) (.seq (clear cwX4) (.seq (clear cwX1) (clear cwX2)))) ρ2 p σ p (cb B 60 3) [] :=
    ((hc3.seq (hc4.seq (hc1'.seq hc2'))).mono (by
      have hv3 : ρ2 cwX3 ≤ B := by simp (disch := decide) only [ρ2, ρ1, setR_other, setR_same]; omega
      have hv4 : setR ρ2 cwX3 0 cwX4 ≤ B := by simp (disch := decide) only [ρ2, setR_other, setR_same]; omega
      have hv1 : setR (setR ρ2 cwX3 0) cwX4 0 cwX1 ≤ B := by simp (disch := decide) only [ρ2, ρ1, ρ, setR_other, setR_same]; omega
      have hv2 : setR (setR (setR ρ2 cwX3 0) cwX4 0) cwX1 0 cwX2 ≤ B := by simp (disch := decide) only [ρ2, ρ1, ρ, setR_other, setR_same]; omega
      have hlin := Nat.le_trans (cb_lin (B := B) 24 8 (Nat.le_refl B))
        (Nat.le_trans (cb_c (c' := 60) (by decide)) (cb_d (d' := 3) (by decide)))
      omega)).out (by simp)
  refine ((hsSrc.seq (hsDst.seq (hCopy.seq hcl))).mono ?_).out (by simp [src, dst])
  have hd1 := cb_d (B := B) (c := 620) (d := 2) (d' := 3) (by decide)
  unfold cb at *; omega


private theorem cw_gateScr_bounds {n : Nat} (c : QuantumCircuit n) {t a b : Nat}
    (ht : t < Lcw c) (haD : a < Dcw c) (hbD : b < Dcw c) :
    let scr := gateScr c t + (a * Dcw c + b) * GSCRcw c
    scr + GSCRcw c ≤ Acw c ∧
    scr + Bcw c + Ccw c + Bcw c + Ccw c + Ccw c = scr + GSCRcw c := by
  have hAddr := cw_step_addr_le c ht
  have hidx := cellIdx_lt c haD hbD
  have h1 : (a * Dcw c + b + 1) * GSCRcw c ≤ CELLScw c * GSCRcw c := Nat.mul_le_mul_right _ hidx
  rw [Nat.succ_mul] at h1
  refine ⟨by omega, by unfold GSCRcw; omega⟩

private theorem cwGateH1_spec {n : Nat} (c : QuantumCircuit n) (B t a b it : Nat)
    (ht : t < Lcw c)
    (ha : a < 2 ^ (workFrontier c t).length) (hb : b < 2 ^ (workFrontier c t).length)
    (hit : it < (workFrontier c t).length)
    (hB : 20 * (n + c.ancillas + Acw c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    let dW := 2 ^ (workFrontier c t).length
    let σ := setR (CWCellBase c t dW dW a b) cwX5 it
    let p := (encodeQuantumCircuit c).length
    let a0 := setBitVal a it false
    let b0 := setBitVal b it false
    let b1 := setBitVal b it true
    let scr := gateScr c t + (a * Dcw c + b) * GSCRcw c
    Runs (encodeQuantumCircuit c) cwGateH1 σ p σ p (cb B 95000 3)
      (E (Wcw c) (addSubG (Bcw c) (b.testBit it) (introBase c t + cellOff c a0 b0)
        (introBase c t + cellOff c a0 b1) scr (scr + Bcw c))) := by
  intro dW σ p a0 b0 b1 scr
  have hWleK : (workFrontier c t).length ≤ cutwidth c := workFrontier_le_cutwidth c ht
  have hdWleD : dW ≤ Dcw c := Nat.pow_le_pow_right (by decide) hWleK
  have haD : a < Dcw c := Nat.lt_of_lt_of_le ha hdWleD
  have hbD : b < Dcw c := Nat.lt_of_lt_of_le hb hdWleD
  have h2it : 2 ^ it < Dcw c := Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) hit) hdWleD
  have hAddr := cw_step_addr_le c ht
  have hDpos : 1 ≤ Dcw c := Nat.one_le_pow _ _ (by decide)
  have hDleA : Dcw c ≤ Acw c := cw_D_le_A c
  have hCL_le : CELLScw c ≤ Acw c := by
    have hB4 : 4 ≤ Bcw c := by unfold Bcw; omega
    have h1 : CELLScw c ≤ CELLScw c * Bcw c := Nat.le_mul_of_pos_right _ (by omega)
    have := hAddr.2.1; unfold TBYTEScw introBase at *; omega
  have hB_le : Bcw c ≤ Acw c := by unfold Acw OUTcw diffCarry diffBase thrBase t3Carry t3Base t2Carry t2Base; omega
  have hTB_le : TBYTEScw c ≤ Acw c := by have := hAddr.2.1; unfold introBase at this; omega
  have hGS := cw_gateScr_bounds c ht haD hbD
  have ha0D : a0 < Dcw c := Nat.lt_of_lt_of_le (setBitVal_lt ha hit false) hdWleD
  have hb0D : b0 < Dcw c := Nat.lt_of_lt_of_le (setBitVal_lt hb hit false) hdWleD
  have hb1D : b1 < Dcw c := Nat.lt_of_lt_of_le (setBitVal_lt hb hit true) hdWleD
  have hcσ : Clean σ := (CWCellBase_clean c t dW dW a b).setR cwX5 (by decide) _
  have hσ_g : ∀ r : Rg, r.val < 20 → CWCellBase c t dW dW a b r = CWG c r := CWCellBase_g c t dW dW a b
  have hσ_hi : ∀ r : Rg, 48 ≤ r.val → CWCellBase c t dW dW a b r = 0 := CWCellBase_hi c t dW dW a b
  have hσTB : CWCellBase c t dW dW a b cwTB = tabBase c t := by simp (disch := decide) only [CWCellBase, CWStepBase, setR_other, setR_same]
  have hσA : CWCellBase c t dW dW a b cwAIdx = a := by simp (disch := decide) only [CWCellBase, CWStepBase, setR_other, setR_same]
  have hσB : CWCellBase c t dW dW a b cwBIdx = b := by simp (disch := decide) only [CWCellBase, CWStepBase, setR_other, setR_same]
  have hQ0 : σ cwQ1 = 0 ∧ σ cwQ2 = 0 ∧ σ cwQ3 = 0 ∧ σ cwQ4 = 0 ∧ σ cwQ5 = 0 :=
    ⟨by simp (disch := decide) only [σ, setR_other, hσ_hi cwQ1 (by decide)],
     by simp (disch := decide) only [σ, setR_other, hσ_hi cwQ2 (by decide)],
     by simp (disch := decide) only [σ, setR_other, hσ_hi cwQ3 (by decide)],
     by simp (disch := decide) only [σ, setR_other, hσ_hi cwQ4 (by decide)],
     by simp (disch := decide) only [σ, setR_other, hσ_hi cwQ5 (by decide)]⟩
  have hs1 := cwSetBitVal_spec (w := encodeQuantumCircuit c) B false cwAIdx cwX5 cwW
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    σ p hcσ hQ0 (by simp (disch := decide) only [σ, setR_other, hσ_hi cwW (by decide)])
    (by simp (disch := decide) only [σ, setR_other, hσA]; omega)
    (by simp only [σ, setR_same]; omega) (by simp (disch := decide) only [σ, setR_other, setR_same, hσA]; omega)
  simp (disch := decide) only [σ, setR_other, setR_same, hσA] at hs1
  let ρ1 := setR σ cwW a0
  have hc1 : Clean ρ1 := hcσ.setR cwW (by decide) _
  have hs2 := cwSetBitVal_spec (w := encodeQuantumCircuit c) B false cwBIdx cwX5 cwWC
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ1 p hc1
    ⟨by simp (disch := decide) only [ρ1, setR_other, hQ0.1],
     by simp (disch := decide) only [ρ1, setR_other, hQ0.2.1],
     by simp (disch := decide) only [ρ1, setR_other, hQ0.2.2.1],
     by simp (disch := decide) only [ρ1, setR_other, hQ0.2.2.2.1],
     by simp (disch := decide) only [ρ1, setR_other, hQ0.2.2.2.2]⟩
    (by simp (disch := decide) only [ρ1, σ, setR_other, hσ_hi cwWC (by decide)])
    (by simp (disch := decide) only [ρ1, σ, setR_other, hσB]; omega)
    (by simp (disch := decide) only [ρ1, σ, setR_other, setR_same]; omega)
    (by simp (disch := decide) only [ρ1, σ, setR_other, setR_same, hσB]; omega)
  simp (disch := decide) only [ρ1, σ, setR_other, setR_same, hσB] at hs2
  let ρ2 := setR ρ1 cwWC b0
  have hc2 : Clean ρ2 := hc1.setR cwWC (by decide) _
  have hs3 := cwSetBitVal_spec (w := encodeQuantumCircuit c) B true cwBIdx cwX5 cwX1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ2 p hc2
    ⟨by simp (disch := decide) only [ρ2, ρ1, setR_other, hQ0.1],
     by simp (disch := decide) only [ρ2, ρ1, setR_other, hQ0.2.1],
     by simp (disch := decide) only [ρ2, ρ1, setR_other, hQ0.2.2.1],
     by simp (disch := decide) only [ρ2, ρ1, setR_other, hQ0.2.2.2.1],
     by simp (disch := decide) only [ρ2, ρ1, setR_other, hQ0.2.2.2.2]⟩
    (by simp (disch := decide) only [ρ2, ρ1, σ, setR_other, hσ_hi cwX1 (by decide)])
    (by simp (disch := decide) only [ρ2, ρ1, σ, setR_other, hσB]; omega)
    (by simp (disch := decide) only [ρ2, ρ1, σ, setR_other, setR_same]; omega)
    (by simp (disch := decide) only [ρ2, ρ1, σ, setR_other, setR_same, hσB]; omega)
  simp (disch := decide) only [ρ2, ρ1, σ, setR_other, setR_same, hσB] at hs3
  let ρ3 := setR ρ2 cwX1 b1
  have hc3 : Clean ρ3 := hc2.setR cwX1 (by decide) _
  let xAddr := introBase c t + cellOff c a0 b0
  let yAddr := introBase c t + cellOff c a0 b1
  have hx_end : xAddr + Bcw c ≤ Acw c := by
    have h1 : (a0 * Dcw c + b0 + 1) * Bcw c ≤ CELLScw c * Bcw c := Nat.mul_le_mul_right _ (cellIdx_lt c ha0D hb0D)
    rw [Nat.succ_mul] at h1; have := hAddr.2.1; unfold xAddr cellOff TBYTEScw at *; omega
  have hy_end : yAddr + Bcw c ≤ Acw c := by
    have h1 : (a0 * Dcw c + b1 + 1) * Bcw c ≤ CELLScw c * Bcw c := Nat.mul_le_mul_right _ (cellIdx_lt c ha0D hb1D)
    rw [Nat.succ_mul] at h1; have := hAddr.2.1; unfold yAddr cellOff TBYTEScw at *; omega
  have hs4 := setE_to (w := encodeQuantumCircuit c) B cwX2 (by decide)
    (.add eIntroBase (eCellOff cwW cwWC)) (by decide) ρ3 p hc3
    (by simp (disch := decide) only [eIntroBase, eCellOff, Ex.AllLe, Ex.eval, ρ3, ρ2, ρ1, σ, setR_other, setR_same, hσTB, hσ_g cwTBYTES (by decide), hσ_g cwD (by decide), hσ_g cwB (by decide), CWG_TBYTES, CWG_D, CWG_B]
        have hidx0 := cellIdx_lt c ha0D hb0D
        have h1 : a0 * Dcw c ≤ CELLScw c := by omega
        have h2 : (a0 * Dcw c + b0) * Bcw c ≤ TBYTEScw c := Nat.mul_le_mul_right _ (by omega)
        have h3 : tabBase c t + TBYTEScw c ≤ Acw c := by have := hAddr.2.1; unfold introBase at this; omega
        unfold xAddr cellOff introBase at hx_end; omega)
    (by simp (disch := decide) only [ρ3, ρ2, ρ1, σ, setR_other, hσ_hi cwX2 (by decide)])
    xAddr
    (by simp (disch := decide) only [eIntroBase, eCellOff, Ex.eval, ρ3, ρ2, ρ1, σ, setR_other, setR_same, hσTB, hσ_g cwTBYTES (by decide), hσ_g cwD (by decide), hσ_g cwB (by decide), CWG_TBYTES, CWG_D, CWG_B]; rfl)
    (by decide)
  let ρ4 := setR ρ3 cwX2 xAddr
  have hc4 : Clean ρ4 := hc3.setR cwX2 (by decide) _
  have hs5 := setE_to (w := encodeQuantumCircuit c) B cwX3 (by decide)
    (.add eIntroBase (eCellOff cwW cwX1)) (by decide) ρ4 p hc4
    (by simp (disch := decide) only [eIntroBase, eCellOff, Ex.AllLe, Ex.eval, ρ4, ρ3, ρ2, ρ1, σ, setR_other, setR_same, hσTB, hσ_g cwTBYTES (by decide), hσ_g cwD (by decide), hσ_g cwB (by decide), CWG_TBYTES, CWG_D, CWG_B]
        have hidx1 := cellIdx_lt c ha0D hb1D
        have h1 : a0 * Dcw c ≤ CELLScw c := by omega
        have h2 : (a0 * Dcw c + b1) * Bcw c ≤ TBYTEScw c := Nat.mul_le_mul_right _ (by omega)
        have h3 : tabBase c t + TBYTEScw c ≤ Acw c := by have := hAddr.2.1; unfold introBase at this; omega
        unfold yAddr cellOff introBase at hy_end; omega)
    (by simp (disch := decide) only [ρ4, ρ3, ρ2, ρ1, σ, setR_other, hσ_hi cwX3 (by decide)])
    yAddr
    (by simp (disch := decide) only [eIntroBase, eCellOff, Ex.eval, ρ4, ρ3, ρ2, ρ1, σ, setR_other, setR_same, hσTB, hσ_g cwTBYTES (by decide), hσ_g cwD (by decide), hσ_g cwB (by decide), CWG_TBYTES, CWG_D, CWG_B]; rfl)
    (by decide)
  let ρ5 := setR ρ4 cwX3 yAddr
  have hclW := clear_spec (w := encodeQuantumCircuit c) cwW ρ5 p
  have hclWC := clear_spec (w := encodeQuantumCircuit c) cwWC (setR ρ5 cwW 0) p
  have hclX1 := clear_spec (w := encodeQuantumCircuit c) cwX1 (setR (setR ρ5 cwW 0) cwWC 0) p
  let ρ6 := setR (setR σ cwX2 xAddr) cwX3 yAddr
  have h6Eq : setR (setR (setR ρ5 cwW 0) cwWC 0) cwX1 0 = ρ6 := by
    funext r
    by_cases h1 : r = cwX1; · subst h1; simp [setR_same, ρ6, σ, setR_other _ _ (show cwX1 ≠ cwX3 by decide), setR_other _ _ (show cwX1 ≠ cwX2 by decide), setR_other _ _ (show cwX1 ≠ cwX5 by decide), hσ_hi cwX1 (by decide)]
    by_cases hWC : r = cwWC; · subst hWC; simp [setR_other _ _ h1, setR_same, ρ6, σ, setR_other _ _ (show cwWC ≠ cwX3 by decide), setR_other _ _ (show cwWC ≠ cwX2 by decide), setR_other _ _ (show cwWC ≠ cwX5 by decide), hσ_hi cwWC (by decide)]
    by_cases hW : r = cwW; · subst hW; simp [setR_other _ _ h1, setR_other _ _ hWC, setR_same, ρ6, σ, setR_other _ _ (show cwW ≠ cwX3 by decide), setR_other _ _ (show cwW ≠ cwX2 by decide), setR_other _ _ (show cwW ≠ cwX5 by decide), hσ_hi cwW (by decide)]
    by_cases h3 : r = cwX3; · subst h3; simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other _ _ h1, setR_other _ _ hWC, setR_other _ _ hW, setR_same]
    by_cases h2 : r = cwX2; · subst h2; simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other _ _ h1, setR_other _ _ hWC, setR_other _ _ hW, setR_other _ _ h3, setR_same]
    simp [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other _ _ h1, setR_other _ _ hWC, setR_other _ _ hW, setR_other _ _ h3, setR_other _ _ h2]
  rw [h6Eq] at hclX1
  have hc6 : Clean ρ6 := (hcσ.setR cwX2 (by decide) _).setR cwX3 (by decide) _
  have hs6 := setE_to (w := encodeQuantumCircuit c) B cwX4 (by decide) eGateScrCell (by decide) ρ6 p hc6
    (by simp (disch := decide) only [eGateScrCell, eGateScr, eGateBase, eIntroScr, Ex.AllLe, Ex.eval, ρ6, σ, setR_other, hσTB, hσA, hσB, hσ_g cwTBYTES (by decide), hσ_g cwCELLS (by decide), hσ_g cwISCR (by decide), hσ_g cwD (by decide), hσ_g cwGSCR (by decide), CWG_TBYTES, CWG_CELLS, CWG_ISCR, CWG_D, CWG_GSCR]
        have hidx := cellIdx_lt c haD hbD
        have h1 : a * Dcw c ≤ CELLScw c := by omega
        have h2 : (a * Dcw c + b) * GSCRcw c ≤ CELLScw c * GSCRcw c := Nat.mul_le_mul_right _ (by omega)
        have h3 : tabBase c t + 2 * TBYTEScw c = introScr c t := by unfold introScr introBase; omega
        have h4 : introScr c t + CELLScw c * ISCRcw c = gateBase c t := rfl
        have h5 : gateBase c t + TBYTEScw c = gateScr c t := rfl
        have hCELLS : 1 ≤ CELLScw c := by unfold CELLScw; exact Nat.mul_pos hDpos hDpos
        have h6 : ISCRcw c ≤ CELLScw c * ISCRcw c := Nat.le_mul_of_pos_left _ hCELLS
        have h7 : GSCRcw c ≤ CELLScw c * GSCRcw c := Nat.le_mul_of_pos_left _ hCELLS
        have hGS1 : scr + GSCRcw c ≤ Acw c := hGS.1
        unfold scr at hGS1; omega)
    (by simp (disch := decide) only [ρ6, σ, setR_other, hσ_hi cwX4 (by decide)])
    scr
    (by simp (disch := decide) only [eGateScrCell, eGateScr, eGateBase, eIntroScr, Ex.eval, ρ6, σ, setR_other, hσTB, hσA, hσB, hσ_g cwTBYTES (by decide), hσ_g cwCELLS (by decide), hσ_g cwISCR (by decide), hσ_g cwD (by decide), hσ_g cwGSCR (by decide), CWG_TBYTES, CWG_CELLS, CWG_ISCR, CWG_D, CWG_GSCR]
        unfold scr gateScr gateBase introScr introBase; omega)
    (by decide)
  let ρ7 := setR ρ6 cwX4 scr
  have hc7 : Clean ρ7 := hc6.setR cwX4 (by decide) _
  have hs7 := setE_to (w := encodeQuantumCircuit c) B cwW (by decide) (.add (.reg cwX4) (.reg cwB)) (by decide) ρ7 p hc7
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ7, ρ6, σ, setR_other, setR_same, hσ_g cwB (by decide), CWG_B]; omega)
    (by simp (disch := decide) only [ρ7, ρ6, σ, setR_other, hσ_hi cwW (by decide)])
    (scr + Bcw c)
    (by simp (disch := decide) only [Ex.eval, ρ7, ρ6, σ, setR_other, setR_same, hσ_g cwB (by decide), CWG_B])
    (by decide)
  let ρ8 := setR ρ7 cwW (scr + Bcw c)
  have hc8 : Clean ρ8 := hc7.setR cwW (by decide) _
  have hEx := cwExtractBit_spec (w := encodeQuantumCircuit c) B cwBIdx cwX5 cwQ1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ρ8 p hc8
    (by simp (disch := decide) only [ρ8, ρ7, ρ6, setR_other, hQ0.1])
    (by simp (disch := decide) only [ρ8, ρ7, ρ6, setR_other, hQ0.2.1])
    (by simp (disch := decide) only [ρ8, ρ7, ρ6, setR_other, hQ0.2.2.1])
    (by simp (disch := decide) only [ρ8, ρ7, ρ6, setR_other, hQ0.2.2.2.1])
    (by simp (disch := decide) only [ρ8, ρ7, ρ6, setR_other, hQ0.2.2.2.2])
    (by simp (disch := decide) only [ρ8, ρ7, ρ6, σ, setR_other, hσB]; omega)
    (by simp (disch := decide) only [ρ8, ρ7, ρ6, σ, setR_other, setR_same]; have : it < Dcw c := Nat.lt_trans (Nat.lt_two_pow_self) h2it; omega)
  simp (disch := decide) only [ρ8, ρ7, ρ6, σ, setR_other, setR_same, hσB] at hEx
  let sb := if b.testBit it then 1 else 0
  let ρ9 := setR ρ8 cwQ1 sb
  have hc9 : Clean ρ9 := hc8.setR cwQ1 (by decide) _
  have hAdd := cwEmitAddSub_spec (w := encodeQuantumCircuit c) B cwQ1 cwX2 cwX3 cwX4 cwW
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) ρ9 p hc9
    (by simp (disch := decide) only [ρ9, ρ8, ρ7, ρ6, setR_other, hQ0.2.1])
    (by simp (disch := decide) only [ρ9, ρ8, ρ7, ρ6, setR_other, hQ0.2.2.1])
    (by simp (disch := decide) only [ρ9, ρ8, ρ7, ρ6, setR_other, hQ0.2.2.2.1])
    (by simp only [ρ9, setR_same, sb]; split <;> omega)
    (by simp (disch := decide) only [ρ9, ρ8, ρ7, ρ6, σ, setR_other, hσ_g cwB (by decide), CWG_B]; omega)
    (by simp (disch := decide) only [ρ9, ρ8, ρ7, ρ6, σ, setR_other, setR_same, hσ_g cwB (by decide), hσ_g rW (by decide), CWG_B, CWG_W]
        unfold Wcw; omega)
  simp (disch := decide) only [ρ9, ρ8, ρ7, ρ6, σ, setR_other, setR_same, hσ_g cwB (by decide), hσ_g rW (by decide), CWG_B, CWG_W] at hAdd
  have hsb_dec : decide (sb ≠ 0) = b.testBit it := by cases h : b.testBit it <;> simp [sb, h]
  have hAdd' := hAdd.out (by rw [hsb_dec])
  have hcQ1 := clear_spec (w := encodeQuantumCircuit c) cwQ1 ρ9 p
  have hcX2 := clear_spec (w := encodeQuantumCircuit c) cwX2 (setR ρ9 cwQ1 0) p
  have hcX3 := clear_spec (w := encodeQuantumCircuit c) cwX3 (setR (setR ρ9 cwQ1 0) cwX2 0) p
  have hcX4 := clear_spec (w := encodeQuantumCircuit c) cwX4 (setR (setR (setR ρ9 cwQ1 0) cwX2 0) cwX3 0) p
  have hcW  := clear_spec (w := encodeQuantumCircuit c) cwW (setR (setR (setR (setR ρ9 cwQ1 0) cwX2 0) cwX3 0) cwX4 0) p
  have hEndEq : setR (setR (setR (setR (setR ρ9 cwQ1 0) cwX2 0) cwX3 0) cwX4 0) cwW 0 = σ := by
    funext r
    by_cases hW : r = cwW; · subst hW; simp [setR_same, σ, setR_other _ _ (show cwW ≠ cwX5 by decide), hσ_hi cwW (by decide)]
    by_cases h4 : r = cwX4; · subst h4; simp [setR_other _ _ hW, setR_same, σ, setR_other _ _ (show cwX4 ≠ cwX5 by decide), hσ_hi cwX4 (by decide)]
    by_cases h3 : r = cwX3; · subst h3; simp [setR_other _ _ hW, setR_other _ _ h4, setR_same, σ, setR_other _ _ (show cwX3 ≠ cwX5 by decide), hσ_hi cwX3 (by decide)]
    by_cases h2 : r = cwX2; · subst h2; simp [setR_other _ _ hW, setR_other _ _ h4, setR_other _ _ h3, setR_same, σ, setR_other _ _ (show cwX2 ≠ cwX5 by decide), hσ_hi cwX2 (by decide)]
    by_cases h1 : r = cwQ1; · subst h1; simp [setR_other _ _ hW, setR_other _ _ h4, setR_other _ _ h3, setR_other _ _ h2, setR_same, hQ0.1]
    simp [ρ9, ρ8, ρ7, ρ6, setR_other _ _ hW, setR_other _ _ h4, setR_other _ _ h3, setR_other _ _ h2, setR_other _ _ h1]
  rw [hEndEq] at hcW
  have hP3 : Runs (encodeQuantumCircuit c)
      (.seq (clear cwQ1) (.seq (clear cwX2) (.seq (clear cwX3) (.seq (clear cwX4) (clear cwW)))))
      ρ9 p σ p (cb B 60 3) [] :=
    ((hcQ1.seq (hcX2.seq (hcX3.seq (hcX4.seq hcW)))).mono (by
      have hv1 : ρ9 cwQ1 ≤ B := by simp only [ρ9, setR_same, sb]; split <;> omega
      have hv2 : setR ρ9 cwQ1 0 cwX2 ≤ B := by simp (disch := decide) only [ρ9, ρ8, ρ7, ρ6, setR_other, setR_same]; omega
      have hv3 : setR (setR ρ9 cwQ1 0) cwX2 0 cwX3 ≤ B := by simp (disch := decide) only [ρ9, ρ8, ρ7, ρ6, setR_other, setR_same]; omega
      have hv4 : setR (setR (setR ρ9 cwQ1 0) cwX2 0) cwX3 0 cwX4 ≤ B := by simp (disch := decide) only [ρ9, ρ8, ρ7, setR_other, setR_same]; omega
      have hv5 : setR (setR (setR (setR ρ9 cwQ1 0) cwX2 0) cwX3 0) cwX4 0 cwW ≤ B := by simp (disch := decide) only [ρ9, ρ8, setR_other, setR_same]; omega
      have hlin := Nat.le_trans (cb_lin (B := B) 30 10 (Nat.le_refl B))
        (Nat.le_trans (cb_c (c' := 60) (by decide)) (cb_d (d' := 3) (by decide)))
      omega)).out (by simp)
  have hP2 : Runs (encodeQuantumCircuit c)
      (.seq (setE cwX4 eGateScrCell) (.seq (setE cwW (.add (.reg cwX4) (.reg cwB)))
        (.seq (cwExtractBit cwBIdx cwX5 cwQ1) (.seq (cwEmitAddSub cwQ1 cwX2 cwX3 cwX4 cwW)
          (.seq (clear cwQ1) (.seq (clear cwX2) (.seq (clear cwX3) (.seq (clear cwX4) (clear cwW)))))))))
      ρ6 p σ p (cb B 70000 3) (E (Wcw c) (addSubG (Bcw c) (b.testBit it) xAddr yAddr scr (scr + Bcw c))) :=
    ((hs6.seq (hs7.seq (hEx.seq (hAdd'.seq hP3)))).mono (by
      have hd1 := cb_d (B := B) (c := 2000) (d := 2) (d' := 3) (by decide)
      have hd2 := cb_d (B := B) (c := 620) (d := 2) (d' := 3) (by decide)
      unfold cb at *; omega)).out (by simp)
  exact ((hs1.seq (hs2.seq (hs3.seq (hs4.seq (hs5.seq (hclW.seq (hclWC.seq (hclX1.seq hP2)))))))).mono (by
    have hvW : ρ5 cwW ≤ B := by simp (disch := decide) only [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, setR_same]; omega
    have hvWC : setR ρ5 cwW 0 cwWC ≤ B := by simp (disch := decide) only [ρ5, ρ4, ρ3, ρ2, setR_other, setR_same]; omega
    have hvX1 : setR (setR ρ5 cwW 0) cwWC 0 cwX1 ≤ B := by simp (disch := decide) only [ρ5, ρ4, ρ3, setR_other, setR_same]; omega
    have hlin := Nat.le_trans (cb_lin (B := B) 18 6 (Nat.le_refl B))
      (Nat.le_trans (cb_c (c' := 40) (by decide)) (cb_d (d' := 3) (by decide)))
    have hd620 := cb_d (B := B) (c := 620) (d := 2) (d' := 3) (by decide)
    unfold cb at *; omega)).out (by simp [xAddr, yAddr, scr])


private theorem cwGateH2_spec {n : Nat} (c : QuantumCircuit n) (B t a b it : Nat)
    (ht : t < Lcw c)
    (ha : a < 2 ^ (workFrontier c t).length) (hb : b < 2 ^ (workFrontier c t).length)
    (hit : it < (workFrontier c t).length)
    (hB : 20 * (n + c.ancillas + Acw c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    let dW := 2 ^ (workFrontier c t).length
    let σ := setR (CWCellBase c t dW dW a b) cwX5 it
    let p := (encodeQuantumCircuit c).length
    let a1 := setBitVal a it true
    let b0 := setBitVal b it false
    let scr := gateScr c t + (a * Dcw c + b) * GSCRcw c
    Runs (encodeQuantumCircuit c) cwGateH2 σ p σ p (cb B 95000 3)
      (E (Wcw c) (addSubG (Bcw c) (a.testBit it) scr (introBase c t + cellOff c a1 b0)
        (scr + Bcw c + Ccw c) (scr + Bcw c + Ccw c + Bcw c))) := by
  intro dW σ p a1 b0 scr
  have hWleK : (workFrontier c t).length ≤ cutwidth c := workFrontier_le_cutwidth c ht
  have hdWleD : dW ≤ Dcw c := Nat.pow_le_pow_right (by decide) hWleK
  have haD : a < Dcw c := Nat.lt_of_lt_of_le ha hdWleD
  have hbD : b < Dcw c := Nat.lt_of_lt_of_le hb hdWleD
  have h2it : 2 ^ it < Dcw c := Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) hit) hdWleD
  have hAddr := cw_step_addr_le c ht
  have hDpos : 1 ≤ Dcw c := Nat.one_le_pow _ _ (by decide)
  have hDleA : Dcw c ≤ Acw c := cw_D_le_A c
  have hCL_le : CELLScw c ≤ Acw c := by
    have hB4 : 4 ≤ Bcw c := by unfold Bcw; omega
    have h1 : CELLScw c ≤ CELLScw c * Bcw c := Nat.le_mul_of_pos_right _ (by omega)
    have := hAddr.2.1; unfold TBYTEScw introBase at *; omega
  have hB_le : Bcw c ≤ Acw c := by unfold Acw OUTcw diffCarry diffBase thrBase t3Carry t3Base t2Carry t2Base; omega
  have hTB_le : TBYTEScw c ≤ Acw c := by have := hAddr.2.1; unfold introBase at this; omega
  have hGS := cw_gateScr_bounds c ht haD hbD
  have hGS1 : scr + GSCRcw c ≤ Acw c := hGS.1
  have hGS2 : scr + Bcw c + Ccw c + Bcw c + Ccw c + Ccw c = scr + GSCRcw c := hGS.2
  have ha1D : a1 < Dcw c := Nat.lt_of_lt_of_le (setBitVal_lt ha hit true) hdWleD
  have hb0D : b0 < Dcw c := Nat.lt_of_lt_of_le (setBitVal_lt hb hit false) hdWleD
  have hcσ : Clean σ := (CWCellBase_clean c t dW dW a b).setR cwX5 (by decide) _
  have hσ_g : ∀ r : Rg, r.val < 20 → CWCellBase c t dW dW a b r = CWG c r := CWCellBase_g c t dW dW a b
  have hσ_hi : ∀ r : Rg, 48 ≤ r.val → CWCellBase c t dW dW a b r = 0 := CWCellBase_hi c t dW dW a b
  have hσTB : CWCellBase c t dW dW a b cwTB = tabBase c t := by simp (disch := decide) only [CWCellBase, CWStepBase, setR_other, setR_same]
  have hσA : CWCellBase c t dW dW a b cwAIdx = a := by simp (disch := decide) only [CWCellBase, CWStepBase, setR_other, setR_same]
  have hσB : CWCellBase c t dW dW a b cwBIdx = b := by simp (disch := decide) only [CWCellBase, CWStepBase, setR_other, setR_same]
  have hQ0 : σ cwQ1 = 0 ∧ σ cwQ2 = 0 ∧ σ cwQ3 = 0 ∧ σ cwQ4 = 0 ∧ σ cwQ5 = 0 :=
    ⟨by simp (disch := decide) only [σ, setR_other, hσ_hi cwQ1 (by decide)],
     by simp (disch := decide) only [σ, setR_other, hσ_hi cwQ2 (by decide)],
     by simp (disch := decide) only [σ, setR_other, hσ_hi cwQ3 (by decide)],
     by simp (disch := decide) only [σ, setR_other, hσ_hi cwQ4 (by decide)],
     by simp (disch := decide) only [σ, setR_other, hσ_hi cwQ5 (by decide)]⟩
  have hs1 := cwSetBitVal_spec (w := encodeQuantumCircuit c) B true cwAIdx cwX5 cwW
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    σ p hcσ hQ0 (by simp (disch := decide) only [σ, setR_other, hσ_hi cwW (by decide)])
    (by simp (disch := decide) only [σ, setR_other, hσA]; omega)
    (by simp only [σ, setR_same]; omega) (by simp (disch := decide) only [σ, setR_other, setR_same, hσA]; omega)
  simp (disch := decide) only [σ, setR_other, setR_same, hσA] at hs1
  let ρ1 := setR σ cwW a1
  have hc1 : Clean ρ1 := hcσ.setR cwW (by decide) _
  have hs2 := cwSetBitVal_spec (w := encodeQuantumCircuit c) B false cwBIdx cwX5 cwWC
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ1 p hc1
    ⟨by simp (disch := decide) only [ρ1, setR_other, hQ0.1],
     by simp (disch := decide) only [ρ1, setR_other, hQ0.2.1],
     by simp (disch := decide) only [ρ1, setR_other, hQ0.2.2.1],
     by simp (disch := decide) only [ρ1, setR_other, hQ0.2.2.2.1],
     by simp (disch := decide) only [ρ1, setR_other, hQ0.2.2.2.2]⟩
    (by simp (disch := decide) only [ρ1, σ, setR_other, hσ_hi cwWC (by decide)])
    (by simp (disch := decide) only [ρ1, σ, setR_other, hσB]; omega)
    (by simp (disch := decide) only [ρ1, σ, setR_other, setR_same]; omega)
    (by simp (disch := decide) only [ρ1, σ, setR_other, setR_same, hσB]; omega)
  simp (disch := decide) only [ρ1, σ, setR_other, setR_same, hσB] at hs2
  let ρ2 := setR ρ1 cwWC b0
  have hc2 : Clean ρ2 := hc1.setR cwWC (by decide) _
  let yAddr := introBase c t + cellOff c a1 b0
  have hy_end : yAddr + Bcw c ≤ Acw c := by
    have h1 : (a1 * Dcw c + b0 + 1) * Bcw c ≤ CELLScw c * Bcw c := Nat.mul_le_mul_right _ (cellIdx_lt c ha1D hb0D)
    rw [Nat.succ_mul] at h1; have := hAddr.2.1; unfold yAddr cellOff TBYTEScw at *; omega
  have hs3 := setE_to (w := encodeQuantumCircuit c) B cwX3 (by decide)
    (.add eIntroBase (eCellOff cwW cwWC)) (by decide) ρ2 p hc2
    (by simp (disch := decide) only [eIntroBase, eCellOff, Ex.AllLe, Ex.eval, ρ2, ρ1, σ, setR_other, setR_same, hσTB, hσ_g cwTBYTES (by decide), hσ_g cwD (by decide), hσ_g cwB (by decide), CWG_TBYTES, CWG_D, CWG_B]
        have hidx := cellIdx_lt c ha1D hb0D
        have h1 : a1 * Dcw c ≤ CELLScw c := by omega
        have h2 : (a1 * Dcw c + b0) * Bcw c ≤ TBYTEScw c := Nat.mul_le_mul_right _ (by omega)
        have h3 : tabBase c t + TBYTEScw c ≤ Acw c := by have := hAddr.2.1; unfold introBase at this; omega
        unfold yAddr cellOff introBase at hy_end; omega)
    (by simp (disch := decide) only [ρ2, ρ1, σ, setR_other, hσ_hi cwX3 (by decide)])
    yAddr
    (by simp (disch := decide) only [eIntroBase, eCellOff, Ex.eval, ρ2, ρ1, σ, setR_other, setR_same, hσTB, hσ_g cwTBYTES (by decide), hσ_g cwD (by decide), hσ_g cwB (by decide), CWG_TBYTES, CWG_D, CWG_B]; rfl)
    (by decide)
  let ρ3 := setR ρ2 cwX3 yAddr
  have hclW := clear_spec (w := encodeQuantumCircuit c) cwW ρ3 p
  have hclWC := clear_spec (w := encodeQuantumCircuit c) cwWC (setR ρ3 cwW 0) p
  let ρ4 := setR σ cwX3 yAddr
  have h4Eq : setR (setR ρ3 cwW 0) cwWC 0 = ρ4 := by
    funext r
    by_cases hWC : r = cwWC; · subst hWC; simp [setR_same, ρ4, σ, setR_other _ _ (show cwWC ≠ cwX3 by decide), setR_other _ _ (show cwWC ≠ cwX5 by decide), hσ_hi cwWC (by decide)]
    by_cases hW : r = cwW; · subst hW; simp [setR_other _ _ hWC, setR_same, ρ4, σ, setR_other _ _ (show cwW ≠ cwX3 by decide), setR_other _ _ (show cwW ≠ cwX5 by decide), hσ_hi cwW (by decide)]
    by_cases h3 : r = cwX3; · subst h3; simp [ρ4, ρ3, ρ2, ρ1, setR_other _ _ hWC, setR_other _ _ hW, setR_same]
    simp [ρ4, ρ3, ρ2, ρ1, setR_other _ _ hWC, setR_other _ _ hW, setR_other _ _ h3]
  rw [h4Eq] at hclWC
  have hc4 : Clean ρ4 := hcσ.setR cwX3 (by decide) _
  have hs4 := setE_to (w := encodeQuantumCircuit c) B cwX2 (by decide) eGateScrCell (by decide) ρ4 p hc4
    (by simp (disch := decide) only [eGateScrCell, eGateScr, eGateBase, eIntroScr, Ex.AllLe, Ex.eval, ρ4, σ, setR_other, hσTB, hσA, hσB, hσ_g cwTBYTES (by decide), hσ_g cwCELLS (by decide), hσ_g cwISCR (by decide), hσ_g cwD (by decide), hσ_g cwGSCR (by decide), CWG_TBYTES, CWG_CELLS, CWG_ISCR, CWG_D, CWG_GSCR]
        have hidx := cellIdx_lt c haD hbD
        have h1 : a * Dcw c ≤ CELLScw c := by omega
        have h2 : (a * Dcw c + b) * GSCRcw c ≤ CELLScw c * GSCRcw c := Nat.mul_le_mul_right _ (by omega)
        have h3 : tabBase c t + 2 * TBYTEScw c = introScr c t := by unfold introScr introBase; omega
        have h4 : introScr c t + CELLScw c * ISCRcw c = gateBase c t := rfl
        have h5 : gateBase c t + TBYTEScw c = gateScr c t := rfl
        have hCELLS : 1 ≤ CELLScw c := by unfold CELLScw; exact Nat.mul_pos hDpos hDpos
        have h6 : ISCRcw c ≤ CELLScw c * ISCRcw c := Nat.le_mul_of_pos_left _ hCELLS
        have h7 : GSCRcw c ≤ CELLScw c * GSCRcw c := Nat.le_mul_of_pos_left _ hCELLS
        unfold scr at hGS1; omega)
    (by simp (disch := decide) only [ρ4, σ, setR_other, hσ_hi cwX2 (by decide)])
    scr
    (by simp (disch := decide) only [eGateScrCell, eGateScr, eGateBase, eIntroScr, Ex.eval, ρ4, σ, setR_other, hσTB, hσA, hσB, hσ_g cwTBYTES (by decide), hσ_g cwCELLS (by decide), hσ_g cwISCR (by decide), hσ_g cwD (by decide), hσ_g cwGSCR (by decide), CWG_TBYTES, CWG_CELLS, CWG_ISCR, CWG_D, CWG_GSCR]
        unfold scr gateScr gateBase introScr introBase; omega)
    (by decide)
  let ρ5 := setR ρ4 cwX2 scr
  have hc5 : Clean ρ5 := hc4.setR cwX2 (by decide) _
  let tmp2 := scr + Bcw c + Ccw c
  have hs5 := setE_to (w := encodeQuantumCircuit c) B cwX4 (by decide)
    (.add (.add (.reg cwX2) (.reg cwB)) (.reg cwC)) (by decide) ρ5 p hc5
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ5, ρ4, σ, setR_other, setR_same, hσ_g cwB (by decide), hσ_g cwC (by decide), CWG_B, CWG_C]; omega)
    (by simp (disch := decide) only [ρ5, ρ4, σ, setR_other, hσ_hi cwX4 (by decide)])
    tmp2
    (by simp (disch := decide) only [Ex.eval, ρ5, ρ4, σ, setR_other, setR_same, hσ_g cwB (by decide), hσ_g cwC (by decide), CWG_B, CWG_C]; rfl)
    (by decide)
  let ρ6 := setR ρ5 cwX4 tmp2
  have hc6 : Clean ρ6 := hc5.setR cwX4 (by decide) _
  have hs6 := setE_to (w := encodeQuantumCircuit c) B cwW (by decide) (.add (.reg cwX4) (.reg cwB)) (by decide) ρ6 p hc6
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ6, ρ5, ρ4, σ, setR_other, setR_same, hσ_g cwB (by decide), CWG_B]; omega)
    (by simp (disch := decide) only [ρ6, ρ5, ρ4, σ, setR_other, hσ_hi cwW (by decide)])
    (tmp2 + Bcw c)
    (by simp (disch := decide) only [Ex.eval, ρ6, ρ5, ρ4, σ, setR_other, setR_same, hσ_g cwB (by decide), CWG_B])
    (by decide)
  let ρ7 := setR ρ6 cwW (tmp2 + Bcw c)
  have hc7 : Clean ρ7 := hc6.setR cwW (by decide) _
  have hEx := cwExtractBit_spec (w := encodeQuantumCircuit c) B cwAIdx cwX5 cwQ1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ρ7 p hc7
    (by simp (disch := decide) only [ρ7, ρ6, ρ5, ρ4, setR_other, hQ0.1])
    (by simp (disch := decide) only [ρ7, ρ6, ρ5, ρ4, setR_other, hQ0.2.1])
    (by simp (disch := decide) only [ρ7, ρ6, ρ5, ρ4, setR_other, hQ0.2.2.1])
    (by simp (disch := decide) only [ρ7, ρ6, ρ5, ρ4, setR_other, hQ0.2.2.2.1])
    (by simp (disch := decide) only [ρ7, ρ6, ρ5, ρ4, setR_other, hQ0.2.2.2.2])
    (by simp (disch := decide) only [ρ7, ρ6, ρ5, ρ4, σ, setR_other, hσA]; omega)
    (by simp (disch := decide) only [ρ7, ρ6, ρ5, ρ4, σ, setR_other, setR_same]; have : it < Dcw c := Nat.lt_trans (Nat.lt_two_pow_self) h2it; omega)
  simp (disch := decide) only [ρ7, ρ6, ρ5, ρ4, σ, setR_other, setR_same, hσA] at hEx
  let sa := if a.testBit it then 1 else 0
  let ρ8 := setR ρ7 cwQ1 sa
  have hc8 : Clean ρ8 := hc7.setR cwQ1 (by decide) _
  have hAdd := cwEmitAddSub_spec (w := encodeQuantumCircuit c) B cwQ1 cwX2 cwX3 cwX4 cwW
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) ρ8 p hc8
    (by simp (disch := decide) only [ρ8, ρ7, ρ6, ρ5, ρ4, setR_other, hQ0.2.1])
    (by simp (disch := decide) only [ρ8, ρ7, ρ6, ρ5, ρ4, setR_other, hQ0.2.2.1])
    (by simp (disch := decide) only [ρ8, ρ7, ρ6, ρ5, ρ4, setR_other, hQ0.2.2.2.1])
    (by simp only [ρ8, setR_same, sa]; split <;> omega)
    (by simp (disch := decide) only [ρ8, ρ7, ρ6, ρ5, ρ4, σ, setR_other, hσ_g cwB (by decide), CWG_B]; omega)
    (by simp (disch := decide) only [ρ8, ρ7, ρ6, ρ5, ρ4, σ, setR_other, setR_same, hσ_g cwB (by decide), hσ_g rW (by decide), CWG_B, CWG_W]
        unfold Wcw; omega)
  simp (disch := decide) only [ρ8, ρ7, ρ6, ρ5, ρ4, σ, setR_other, setR_same, hσ_g cwB (by decide), hσ_g rW (by decide), CWG_B, CWG_W] at hAdd
  have hsa_dec : decide (sa ≠ 0) = a.testBit it := by cases h : a.testBit it <;> simp [sa, h]
  have hAdd' := hAdd.out (by rw [hsa_dec])
  have hcQ1 := clear_spec (w := encodeQuantumCircuit c) cwQ1 ρ8 p
  have hcX2 := clear_spec (w := encodeQuantumCircuit c) cwX2 (setR ρ8 cwQ1 0) p
  have hcX3 := clear_spec (w := encodeQuantumCircuit c) cwX3 (setR (setR ρ8 cwQ1 0) cwX2 0) p
  have hcX4 := clear_spec (w := encodeQuantumCircuit c) cwX4 (setR (setR (setR ρ8 cwQ1 0) cwX2 0) cwX3 0) p
  have hcW  := clear_spec (w := encodeQuantumCircuit c) cwW (setR (setR (setR (setR ρ8 cwQ1 0) cwX2 0) cwX3 0) cwX4 0) p
  have hEndEq : setR (setR (setR (setR (setR ρ8 cwQ1 0) cwX2 0) cwX3 0) cwX4 0) cwW 0 = σ := by
    funext r
    by_cases hW : r = cwW; · subst hW; simp [setR_same, σ, setR_other _ _ (show cwW ≠ cwX5 by decide), hσ_hi cwW (by decide)]
    by_cases h4 : r = cwX4; · subst h4; simp [setR_other _ _ hW, setR_same, σ, setR_other _ _ (show cwX4 ≠ cwX5 by decide), hσ_hi cwX4 (by decide)]
    by_cases h3 : r = cwX3; · subst h3; simp [setR_other _ _ hW, setR_other _ _ h4, setR_same, σ, setR_other _ _ (show cwX3 ≠ cwX5 by decide), hσ_hi cwX3 (by decide)]
    by_cases h2 : r = cwX2; · subst h2; simp [setR_other _ _ hW, setR_other _ _ h4, setR_other _ _ h3, setR_same, σ, setR_other _ _ (show cwX2 ≠ cwX5 by decide), hσ_hi cwX2 (by decide)]
    by_cases h1 : r = cwQ1; · subst h1; simp [setR_other _ _ hW, setR_other _ _ h4, setR_other _ _ h3, setR_other _ _ h2, setR_same, hQ0.1]
    simp [ρ8, ρ7, ρ6, ρ5, ρ4, setR_other _ _ hW, setR_other _ _ h4, setR_other _ _ h3, setR_other _ _ h2, setR_other _ _ h1]
  rw [hEndEq] at hcW
  have hP3 : Runs (encodeQuantumCircuit c)
      (.seq (clear cwQ1) (.seq (clear cwX2) (.seq (clear cwX3) (.seq (clear cwX4) (clear cwW)))))
      ρ8 p σ p (cb B 60 3) [] :=
    ((hcQ1.seq (hcX2.seq (hcX3.seq (hcX4.seq hcW)))).mono (by
      have hv1 : ρ8 cwQ1 ≤ B := by simp only [ρ8, setR_same, sa]; split <;> omega
      have hv2 : setR ρ8 cwQ1 0 cwX2 ≤ B := by simp (disch := decide) only [ρ8, ρ7, ρ6, ρ5, setR_other, setR_same]; omega
      have hv3 : setR (setR ρ8 cwQ1 0) cwX2 0 cwX3 ≤ B := by simp (disch := decide) only [ρ8, ρ7, ρ6, ρ5, ρ4, setR_other, setR_same]; omega
      have hv4 : setR (setR (setR ρ8 cwQ1 0) cwX2 0) cwX3 0 cwX4 ≤ B := by simp (disch := decide) only [ρ8, ρ7, ρ6, setR_other, setR_same]; omega
      have hv5 : setR (setR (setR (setR ρ8 cwQ1 0) cwX2 0) cwX3 0) cwX4 0 cwW ≤ B := by simp (disch := decide) only [ρ8, ρ7, setR_other, setR_same]; omega
      have hlin := Nat.le_trans (cb_lin (B := B) 30 10 (Nat.le_refl B))
        (Nat.le_trans (cb_c (c' := 60) (by decide)) (cb_d (d' := 3) (by decide)))
      omega)).out (by simp)
  have hP2 : Runs (encodeQuantumCircuit c)
      (.seq (setE cwX2 eGateScrCell) (.seq (setE cwX4 (.add (.add (.reg cwX2) (.reg cwB)) (.reg cwC)))
        (.seq (setE cwW (.add (.reg cwX4) (.reg cwB))) (.seq (cwExtractBit cwAIdx cwX5 cwQ1)
          (.seq (cwEmitAddSub cwQ1 cwX2 cwX3 cwX4 cwW)
            (.seq (clear cwQ1) (.seq (clear cwX2) (.seq (clear cwX3) (.seq (clear cwX4) (clear cwW))))))))))
      ρ4 p σ p (cb B 75000 3) (E (Wcw c) (addSubG (Bcw c) (a.testBit it) scr yAddr tmp2 (tmp2 + Bcw c))) :=
    ((hs4.seq (hs5.seq (hs6.seq (hEx.seq (hAdd'.seq hP3))))).mono (by
      have hd1 := cb_d (B := B) (c := 2000) (d := 2) (d' := 3) (by decide)
      have hd2 := cb_d (B := B) (c := 620) (d := 2) (d' := 3) (by decide)
      unfold cb at *; omega)).out (by simp)
  exact ((hs1.seq (hs2.seq (hs3.seq (hclW.seq (hclWC.seq hP2))))).mono (by
    have hvW : ρ3 cwW ≤ B := by simp (disch := decide) only [ρ3, ρ2, ρ1, setR_other, setR_same]; omega
    have hvWC : setR ρ3 cwW 0 cwWC ≤ B := by simp (disch := decide) only [ρ3, ρ2, setR_other, setR_same]; omega
    have hlin := Nat.le_trans (cb_lin (B := B) 12 4 (Nat.le_refl B))
      (Nat.le_trans (cb_c (c' := 30) (by decide)) (cb_d (d' := 3) (by decide)))
    have hd620 := cb_d (B := B) (c := 620) (d := 2) (d' := 3) (by decide)
    unfold cb at *; omega)).out (by simp [yAddr, tmp2, scr])

private theorem cwGateH3_spec {n : Nat} (c : QuantumCircuit n) (B t a b it : Nat)
    (ht : t < Lcw c)
    (ha : a < 2 ^ (workFrontier c t).length) (hb : b < 2 ^ (workFrontier c t).length)
    (hit : it < (workFrontier c t).length)
    (hB : 20 * (n + c.ancillas + Acw c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    let dW := 2 ^ (workFrontier c t).length
    let σ := setR (CWCellBase c t dW dW a b) cwX5 it
    let p := (encodeQuantumCircuit c).length
    let a1 := setBitVal a it true
    let b1 := setBitVal b it true
    let scr := gateScr c t + (a * Dcw c + b) * GSCRcw c
    let tmp2 := scr + Bcw c + Ccw c
    Runs (encodeQuantumCircuit c) cwGateH3 σ p σ p (cb B 95000 3)
      (E (Wcw c) (addSubG (Bcw c) (a.testBit it != b.testBit it) tmp2 (introBase c t + cellOff c a1 b1)
        (gateBase c t + cellOff c a b) (tmp2 + Bcw c + Ccw c))) := by
  intro dW σ p a1 b1 scr tmp2
  have hWleK : (workFrontier c t).length ≤ cutwidth c := workFrontier_le_cutwidth c ht
  have hdWleD : dW ≤ Dcw c := Nat.pow_le_pow_right (by decide) hWleK
  have haD : a < Dcw c := Nat.lt_of_lt_of_le ha hdWleD
  have hbD : b < Dcw c := Nat.lt_of_lt_of_le hb hdWleD
  have h2it : 2 ^ it < Dcw c := Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) hit) hdWleD
  have hAddr := cw_step_addr_le c ht
  have hDpos : 1 ≤ Dcw c := Nat.one_le_pow _ _ (by decide)
  have hDleA : Dcw c ≤ Acw c := cw_D_le_A c
  have hCL_le : CELLScw c ≤ Acw c := by
    have hB4 : 4 ≤ Bcw c := by unfold Bcw; omega
    have h1 : CELLScw c ≤ CELLScw c * Bcw c := Nat.le_mul_of_pos_right _ (by omega)
    have := hAddr.2.1; unfold TBYTEScw introBase at *; omega
  have hB_le : Bcw c ≤ Acw c := by unfold Acw OUTcw diffCarry diffBase thrBase t3Carry t3Base t2Carry t2Base; omega
  have hTB_le : TBYTEScw c ≤ Acw c := by have := hAddr.2.1; unfold introBase at this; omega
  have hGS := cw_gateScr_bounds c ht haD hbD
  have hGS1 : scr + GSCRcw c ≤ Acw c := hGS.1
  have hGS2 : scr + Bcw c + Ccw c + Bcw c + Ccw c + Ccw c = scr + GSCRcw c := hGS.2
  have ha1D : a1 < Dcw c := Nat.lt_of_lt_of_le (setBitVal_lt ha hit true) hdWleD
  have hb1D : b1 < Dcw c := Nat.lt_of_lt_of_le (setBitVal_lt hb hit true) hdWleD
  have hcσ : Clean σ := (CWCellBase_clean c t dW dW a b).setR cwX5 (by decide) _
  have hσ_g : ∀ r : Rg, r.val < 20 → CWCellBase c t dW dW a b r = CWG c r := CWCellBase_g c t dW dW a b
  have hσ_hi : ∀ r : Rg, 48 ≤ r.val → CWCellBase c t dW dW a b r = 0 := CWCellBase_hi c t dW dW a b
  have hσTB : CWCellBase c t dW dW a b cwTB = tabBase c t := by simp (disch := decide) only [CWCellBase, CWStepBase, setR_other, setR_same]
  have hσA : CWCellBase c t dW dW a b cwAIdx = a := by simp (disch := decide) only [CWCellBase, CWStepBase, setR_other, setR_same]
  have hσB : CWCellBase c t dW dW a b cwBIdx = b := by simp (disch := decide) only [CWCellBase, CWStepBase, setR_other, setR_same]
  have hQ0 : σ cwQ1 = 0 ∧ σ cwQ2 = 0 ∧ σ cwQ3 = 0 ∧ σ cwQ4 = 0 ∧ σ cwQ5 = 0 :=
    ⟨by simp (disch := decide) only [σ, setR_other, hσ_hi cwQ1 (by decide)],
     by simp (disch := decide) only [σ, setR_other, hσ_hi cwQ2 (by decide)],
     by simp (disch := decide) only [σ, setR_other, hσ_hi cwQ3 (by decide)],
     by simp (disch := decide) only [σ, setR_other, hσ_hi cwQ4 (by decide)],
     by simp (disch := decide) only [σ, setR_other, hσ_hi cwQ5 (by decide)]⟩
  have hs1 := cwSetBitVal_spec (w := encodeQuantumCircuit c) B true cwAIdx cwX5 cwW
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    σ p hcσ hQ0 (by simp (disch := decide) only [σ, setR_other, hσ_hi cwW (by decide)])
    (by simp (disch := decide) only [σ, setR_other, hσA]; omega)
    (by simp only [σ, setR_same]; omega) (by simp (disch := decide) only [σ, setR_other, setR_same, hσA]; omega)
  simp (disch := decide) only [σ, setR_other, setR_same, hσA] at hs1
  let ρ1 := setR σ cwW a1
  have hc1 : Clean ρ1 := hcσ.setR cwW (by decide) _
  have hs2 := cwSetBitVal_spec (w := encodeQuantumCircuit c) B true cwBIdx cwX5 cwWC
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ1 p hc1
    ⟨by simp (disch := decide) only [ρ1, setR_other, hQ0.1],
     by simp (disch := decide) only [ρ1, setR_other, hQ0.2.1],
     by simp (disch := decide) only [ρ1, setR_other, hQ0.2.2.1],
     by simp (disch := decide) only [ρ1, setR_other, hQ0.2.2.2.1],
     by simp (disch := decide) only [ρ1, setR_other, hQ0.2.2.2.2]⟩
    (by simp (disch := decide) only [ρ1, σ, setR_other, hσ_hi cwWC (by decide)])
    (by simp (disch := decide) only [ρ1, σ, setR_other, hσB]; omega)
    (by simp (disch := decide) only [ρ1, σ, setR_other, setR_same]; omega)
    (by simp (disch := decide) only [ρ1, σ, setR_other, setR_same, hσB]; omega)
  simp (disch := decide) only [ρ1, σ, setR_other, setR_same, hσB] at hs2
  let ρ2 := setR ρ1 cwWC b1
  have hc2 : Clean ρ2 := hc1.setR cwWC (by decide) _
  let yAddr := introBase c t + cellOff c a1 b1
  have hy_end : yAddr + Bcw c ≤ Acw c := by
    have h1 : (a1 * Dcw c + b1 + 1) * Bcw c ≤ CELLScw c * Bcw c := Nat.mul_le_mul_right _ (cellIdx_lt c ha1D hb1D)
    rw [Nat.succ_mul] at h1; have := hAddr.2.1; unfold yAddr cellOff TBYTEScw at *; omega
  have hs3 := setE_to (w := encodeQuantumCircuit c) B cwX3 (by decide)
    (.add eIntroBase (eCellOff cwW cwWC)) (by decide) ρ2 p hc2
    (by simp (disch := decide) only [eIntroBase, eCellOff, Ex.AllLe, Ex.eval, ρ2, ρ1, σ, setR_other, setR_same, hσTB, hσ_g cwTBYTES (by decide), hσ_g cwD (by decide), hσ_g cwB (by decide), CWG_TBYTES, CWG_D, CWG_B]
        have hidx := cellIdx_lt c ha1D hb1D
        have h1 : a1 * Dcw c ≤ CELLScw c := by omega
        have h2 : (a1 * Dcw c + b1) * Bcw c ≤ TBYTEScw c := Nat.mul_le_mul_right _ (by omega)
        have h3 : tabBase c t + TBYTEScw c ≤ Acw c := by have := hAddr.2.1; unfold introBase at this; omega
        unfold yAddr cellOff introBase at hy_end; omega)
    (by simp (disch := decide) only [ρ2, ρ1, σ, setR_other, hσ_hi cwX3 (by decide)])
    yAddr
    (by simp (disch := decide) only [eIntroBase, eCellOff, Ex.eval, ρ2, ρ1, σ, setR_other, setR_same, hσTB, hσ_g cwTBYTES (by decide), hσ_g cwD (by decide), hσ_g cwB (by decide), CWG_TBYTES, CWG_D, CWG_B]; rfl)
    (by decide)
  let ρ3 := setR ρ2 cwX3 yAddr
  have hclW := clear_spec (w := encodeQuantumCircuit c) cwW ρ3 p
  have hclWC := clear_spec (w := encodeQuantumCircuit c) cwWC (setR ρ3 cwW 0) p
  let ρ4 := setR σ cwX3 yAddr
  have h4Eq : setR (setR ρ3 cwW 0) cwWC 0 = ρ4 := by
    funext r
    by_cases hWC : r = cwWC; · subst hWC; simp [setR_same, ρ4, σ, setR_other _ _ (show cwWC ≠ cwX3 by decide), setR_other _ _ (show cwWC ≠ cwX5 by decide), hσ_hi cwWC (by decide)]
    by_cases hW : r = cwW; · subst hW; simp [setR_other _ _ hWC, setR_same, ρ4, σ, setR_other _ _ (show cwW ≠ cwX3 by decide), setR_other _ _ (show cwW ≠ cwX5 by decide), hσ_hi cwW (by decide)]
    by_cases h3 : r = cwX3; · subst h3; simp [ρ4, ρ3, ρ2, ρ1, setR_other _ _ hWC, setR_other _ _ hW, setR_same]
    simp [ρ4, ρ3, ρ2, ρ1, setR_other _ _ hWC, setR_other _ _ hW, setR_other _ _ h3]
  rw [h4Eq] at hclWC
  have hc4 : Clean ρ4 := hcσ.setR cwX3 (by decide) _
  have hs4 := setE_to (w := encodeQuantumCircuit c) B cwX1 (by decide) eGateScrCell (by decide) ρ4 p hc4
    (by simp (disch := decide) only [eGateScrCell, eGateScr, eGateBase, eIntroScr, Ex.AllLe, Ex.eval, ρ4, σ, setR_other, hσTB, hσA, hσB, hσ_g cwTBYTES (by decide), hσ_g cwCELLS (by decide), hσ_g cwISCR (by decide), hσ_g cwD (by decide), hσ_g cwGSCR (by decide), CWG_TBYTES, CWG_CELLS, CWG_ISCR, CWG_D, CWG_GSCR]
        have hidx := cellIdx_lt c haD hbD
        have h1 : a * Dcw c ≤ CELLScw c := by omega
        have h2 : (a * Dcw c + b) * GSCRcw c ≤ CELLScw c * GSCRcw c := Nat.mul_le_mul_right _ (by omega)
        have h3 : tabBase c t + 2 * TBYTEScw c = introScr c t := by unfold introScr introBase; omega
        have h4 : introScr c t + CELLScw c * ISCRcw c = gateBase c t := rfl
        have h5 : gateBase c t + TBYTEScw c = gateScr c t := rfl
        have hCELLS : 1 ≤ CELLScw c := by unfold CELLScw; exact Nat.mul_pos hDpos hDpos
        have h6 : ISCRcw c ≤ CELLScw c * ISCRcw c := Nat.le_mul_of_pos_left _ hCELLS
        have h7 : GSCRcw c ≤ CELLScw c * GSCRcw c := Nat.le_mul_of_pos_left _ hCELLS
        unfold scr at hGS1; omega)
    (by simp (disch := decide) only [ρ4, σ, setR_other, hσ_hi cwX1 (by decide)])
    scr
    (by simp (disch := decide) only [eGateScrCell, eGateScr, eGateBase, eIntroScr, Ex.eval, ρ4, σ, setR_other, hσTB, hσA, hσB, hσ_g cwTBYTES (by decide), hσ_g cwCELLS (by decide), hσ_g cwISCR (by decide), hσ_g cwD (by decide), hσ_g cwGSCR (by decide), CWG_TBYTES, CWG_CELLS, CWG_ISCR, CWG_D, CWG_GSCR]
        unfold scr gateScr gateBase introScr introBase; omega)
    (by decide)
  let ρ5 := setR ρ4 cwX1 scr
  have hc5 : Clean ρ5 := hc4.setR cwX1 (by decide) _
  have hs5 := setE_to (w := encodeQuantumCircuit c) B cwX2 (by decide)
    (.add (.add (.reg cwX1) (.reg cwB)) (.reg cwC)) (by decide) ρ5 p hc5
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ5, ρ4, σ, setR_other, setR_same, hσ_g cwB (by decide), hσ_g cwC (by decide), CWG_B, CWG_C]; omega)
    (by simp (disch := decide) only [ρ5, ρ4, σ, setR_other, hσ_hi cwX2 (by decide)])
    tmp2
    (by simp (disch := decide) only [Ex.eval, ρ5, ρ4, σ, setR_other, setR_same, hσ_g cwB (by decide), hσ_g cwC (by decide), CWG_B, CWG_C]; rfl)
    (by decide)
  have hcl1 := clear_spec (w := encodeQuantumCircuit c) cwX1 (setR ρ5 cwX2 tmp2) p
  let ρ6 := setR ρ4 cwX2 tmp2
  have h6Eq : setR (setR ρ5 cwX2 tmp2) cwX1 0 = ρ6 := by
    funext r
    by_cases h1 : r = cwX1; · subst h1; simp [setR_same, ρ6, ρ4, σ, setR_other _ _ (show cwX1 ≠ cwX2 by decide), setR_other _ _ (show cwX1 ≠ cwX3 by decide), setR_other _ _ (show cwX1 ≠ cwX5 by decide), hσ_hi cwX1 (by decide)]
    by_cases h2 : r = cwX2; · subst h2; simp [setR_other _ _ h1, setR_same, ρ6]
    simp [ρ6, ρ5, setR_other _ _ h1, setR_other _ _ h2]
  rw [h6Eq] at hcl1
  have hc6 : Clean ρ6 := hc4.setR cwX2 (by decide) _
  let dst := gateBase c t + cellOff c a b
  have hdst_end : dst + Bcw c ≤ Acw c := by
    have h1 : (a * Dcw c + b + 1) * Bcw c ≤ CELLScw c * Bcw c := Nat.mul_le_mul_right _ (cellIdx_lt c haD hbD)
    rw [Nat.succ_mul] at h1; have := hAddr.2.2.2.1; unfold dst cellOff TBYTEScw at *; omega
  have hs6 := setE_to (w := encodeQuantumCircuit c) B cwX4 (by decide)
    (.add eGateBase (eCellOff cwAIdx cwBIdx)) (by decide) ρ6 p hc6
    (by simp (disch := decide) only [eGateBase, eIntroScr, eCellOff, Ex.AllLe, Ex.eval, ρ6, ρ4, σ, setR_other, hσTB, hσA, hσB, hσ_g cwTBYTES (by decide), hσ_g cwCELLS (by decide), hσ_g cwISCR (by decide), hσ_g cwD (by decide), hσ_g cwB (by decide), CWG_TBYTES, CWG_CELLS, CWG_ISCR, CWG_D, CWG_B]
        have hidx := cellIdx_lt c haD hbD
        have h1 : a * Dcw c ≤ CELLScw c := by omega
        have h2 : (a * Dcw c + b) * Bcw c ≤ TBYTEScw c := Nat.mul_le_mul_right _ (by omega)
        have h3 : tabBase c t + 2 * TBYTEScw c = introScr c t := by unfold introScr introBase; omega
        have h4 : introScr c t + CELLScw c * ISCRcw c = gateBase c t := rfl
        have hCELLS : 1 ≤ CELLScw c := by unfold CELLScw; exact Nat.mul_pos hDpos hDpos
        have h5 : ISCRcw c ≤ CELLScw c * ISCRcw c := Nat.le_mul_of_pos_left _ hCELLS
        unfold dst cellOff at hdst_end; omega)
    (by simp (disch := decide) only [ρ6, ρ4, σ, setR_other, hσ_hi cwX4 (by decide)])
    dst
    (by simp (disch := decide) only [eGateBase, eIntroScr, eCellOff, Ex.eval, ρ6, ρ4, σ, setR_other, hσTB, hσA, hσB, hσ_g cwTBYTES (by decide), hσ_g cwCELLS (by decide), hσ_g cwISCR (by decide), hσ_g cwD (by decide), hσ_g cwB (by decide), CWG_TBYTES, CWG_CELLS, CWG_ISCR, CWG_D, CWG_B]
        unfold dst gateBase introScr introBase cellOff; omega)
    (by decide)
  let ρ7 := setR ρ6 cwX4 dst
  have hc7 : Clean ρ7 := hc6.setR cwX4 (by decide) _
  have hs7 := setE_to (w := encodeQuantumCircuit c) B cwW (by decide)
    (.add (.add (.reg cwX2) (.reg cwB)) (.reg cwC)) (by decide) ρ7 p hc7
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ7, ρ6, ρ4, σ, setR_other, setR_same, hσ_g cwB (by decide), hσ_g cwC (by decide), CWG_B, CWG_C]; omega)
    (by simp (disch := decide) only [ρ7, ρ6, ρ4, σ, setR_other, hσ_hi cwW (by decide)])
    (tmp2 + Bcw c + Ccw c)
    (by simp (disch := decide) only [Ex.eval, ρ7, ρ6, ρ4, σ, setR_other, setR_same, hσ_g cwB (by decide), hσ_g cwC (by decide), CWG_B, CWG_C])
    (by decide)
  let ρ8 := setR ρ7 cwW (tmp2 + Bcw c + Ccw c)
  have hc8 : Clean ρ8 := hc7.setR cwW (by decide) _
  have hExA := cwExtractBit_spec (w := encodeQuantumCircuit c) B cwAIdx cwX5 cwX1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ρ8 p hc8
    (by simp (disch := decide) only [ρ8, ρ7, ρ6, ρ4, σ, setR_other, hσ_hi cwX1 (by decide)])
    (by simp (disch := decide) only [ρ8, ρ7, ρ6, ρ4, setR_other, hQ0.2.1])
    (by simp (disch := decide) only [ρ8, ρ7, ρ6, ρ4, setR_other, hQ0.2.2.1])
    (by simp (disch := decide) only [ρ8, ρ7, ρ6, ρ4, setR_other, hQ0.2.2.2.1])
    (by simp (disch := decide) only [ρ8, ρ7, ρ6, ρ4, setR_other, hQ0.2.2.2.2])
    (by simp (disch := decide) only [ρ8, ρ7, ρ6, ρ4, σ, setR_other, hσA]; omega)
    (by simp (disch := decide) only [ρ8, ρ7, ρ6, ρ4, σ, setR_other, setR_same]; have : it < Dcw c := Nat.lt_trans (Nat.lt_two_pow_self) h2it; omega)
  simp (disch := decide) only [ρ8, ρ7, ρ6, ρ4, σ, setR_other, setR_same, hσA] at hExA
  let sa := if a.testBit it then 1 else 0
  let ρ9 := setR ρ8 cwX1 sa
  have hc9 : Clean ρ9 := hc8.setR cwX1 (by decide) _
  have hExB := cwExtractBit_spec (w := encodeQuantumCircuit c) B cwBIdx cwX5 cwWC
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ρ9 p hc9
    (by simp (disch := decide) only [ρ9, ρ8, ρ7, ρ6, ρ4, σ, setR_other, hσ_hi cwWC (by decide)])
    (by simp (disch := decide) only [ρ9, ρ8, ρ7, ρ6, ρ4, setR_other, hQ0.2.1])
    (by simp (disch := decide) only [ρ9, ρ8, ρ7, ρ6, ρ4, setR_other, hQ0.2.2.1])
    (by simp (disch := decide) only [ρ9, ρ8, ρ7, ρ6, ρ4, setR_other, hQ0.2.2.2.1])
    (by simp (disch := decide) only [ρ9, ρ8, ρ7, ρ6, ρ4, setR_other, hQ0.2.2.2.2])
    (by simp (disch := decide) only [ρ9, ρ8, ρ7, ρ6, ρ4, σ, setR_other, hσB]; omega)
    (by simp (disch := decide) only [ρ9, ρ8, ρ7, ρ6, ρ4, σ, setR_other, setR_same]; have : it < Dcw c := Nat.lt_trans (Nat.lt_two_pow_self) h2it; omega)
  simp (disch := decide) only [ρ9, ρ8, ρ7, ρ6, ρ4, σ, setR_other, setR_same, hσB] at hExB
  let sb := if b.testBit it then 1 else 0
  let ρ10 := setR ρ9 cwWC sb
  have hc10 : Clean ρ10 := hc9.setR cwWC (by decide) _
  let df := (sa - sb) + (sb - sa)
  have hsDiff := setE_to (w := encodeQuantumCircuit c) B cwQ1 (by decide)
    (cwDiff cwX1 cwWC) (cwDiff_good cwX1 cwWC (by decide) (by decide)) ρ10 p hc10
    (by simp (disch := decide) only [cwDiff, Ex.AllLe, Ex.eval, ρ10, ρ9, setR_other, setR_same, sa, sb]; split <;> split <;> omega)
    (by simp (disch := decide) only [ρ10, ρ9, ρ8, ρ7, ρ6, ρ4, setR_other, hQ0.1])
    df
    (by simp (disch := decide) only [cwDiff, Ex.eval, ρ10, ρ9, setR_other, setR_same]; rfl)
    (by decide)
  let ρ11 := setR ρ10 cwQ1 df
  have hclX1 := clear_spec (w := encodeQuantumCircuit c) cwX1 ρ11 p
  have hclWC2 := clear_spec (w := encodeQuantumCircuit c) cwWC (setR ρ11 cwX1 0) p
  let ρ12 := setR ρ8 cwQ1 df
  have h12Eq : setR (setR ρ11 cwX1 0) cwWC 0 = ρ12 := by
    funext r
    by_cases hWC : r = cwWC; · subst hWC; simp [setR_same, ρ12, ρ8, ρ7, ρ6, ρ4, σ, setR_other _ _ (show cwWC ≠ cwQ1 by decide), setR_other _ _ (show cwWC ≠ cwW by decide), setR_other _ _ (show cwWC ≠ cwX4 by decide), setR_other _ _ (show cwWC ≠ cwX2 by decide), setR_other _ _ (show cwWC ≠ cwX3 by decide), setR_other _ _ (show cwWC ≠ cwX5 by decide), hσ_hi cwWC (by decide)]
    by_cases h1 : r = cwX1; · subst h1; simp [setR_other _ _ hWC, setR_same, ρ12, ρ8, ρ7, ρ6, ρ4, σ, setR_other _ _ (show cwX1 ≠ cwQ1 by decide), setR_other _ _ (show cwX1 ≠ cwW by decide), setR_other _ _ (show cwX1 ≠ cwX4 by decide), setR_other _ _ (show cwX1 ≠ cwX2 by decide), setR_other _ _ (show cwX1 ≠ cwX3 by decide), setR_other _ _ (show cwX1 ≠ cwX5 by decide), hσ_hi cwX1 (by decide)]
    by_cases hq : r = cwQ1; · subst hq; simp [ρ12, ρ11, setR_other _ _ hWC, setR_other _ _ h1, setR_same]
    simp [ρ12, ρ11, ρ10, ρ9, setR_other _ _ hWC, setR_other _ _ h1, setR_other _ _ hq]
  rw [h12Eq] at hclWC2
  have hc12 : Clean ρ12 := hc8.setR cwQ1 (by decide) _
  have hAdd := cwEmitAddSub_spec (w := encodeQuantumCircuit c) B cwQ1 cwX2 cwX3 cwX4 cwW
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) ρ12 p hc12
    (by simp (disch := decide) only [ρ12, ρ8, ρ7, ρ6, ρ4, setR_other, hQ0.2.1])
    (by simp (disch := decide) only [ρ12, ρ8, ρ7, ρ6, ρ4, setR_other, hQ0.2.2.1])
    (by simp (disch := decide) only [ρ12, ρ8, ρ7, ρ6, ρ4, setR_other, hQ0.2.2.2.1])
    (by simp only [ρ12, setR_same, df, sa, sb]; split <;> split <;> omega)
    (by simp (disch := decide) only [ρ12, ρ8, ρ7, ρ6, ρ4, σ, setR_other, hσ_g cwB (by decide), CWG_B]; omega)
    (by simp (disch := decide) only [ρ12, ρ8, ρ7, ρ6, ρ4, σ, setR_other, setR_same, hσ_g cwB (by decide), hσ_g rW (by decide), CWG_B, CWG_W]
        unfold Wcw; omega)
  simp (disch := decide) only [ρ12, ρ8, ρ7, ρ6, ρ4, σ, setR_other, setR_same, hσ_g cwB (by decide), hσ_g rW (by decide), CWG_B, CWG_W] at hAdd
  have hdf_dec : decide (df ≠ 0) = (a.testBit it != b.testBit it) := by
    cases ha' : a.testBit it <;> cases hb' : b.testBit it <;> simp [df, sa, sb, ha', hb']
  have hAdd' := hAdd.out (by rw [hdf_dec])
  have hcQ1 := clear_spec (w := encodeQuantumCircuit c) cwQ1 ρ12 p
  have hcX2 := clear_spec (w := encodeQuantumCircuit c) cwX2 (setR ρ12 cwQ1 0) p
  have hcX3 := clear_spec (w := encodeQuantumCircuit c) cwX3 (setR (setR ρ12 cwQ1 0) cwX2 0) p
  have hcX4 := clear_spec (w := encodeQuantumCircuit c) cwX4 (setR (setR (setR ρ12 cwQ1 0) cwX2 0) cwX3 0) p
  have hcW  := clear_spec (w := encodeQuantumCircuit c) cwW (setR (setR (setR (setR ρ12 cwQ1 0) cwX2 0) cwX3 0) cwX4 0) p
  have hEndEq : setR (setR (setR (setR (setR ρ12 cwQ1 0) cwX2 0) cwX3 0) cwX4 0) cwW 0 = σ := by
    funext r
    by_cases hW : r = cwW; · subst hW; simp [setR_same, σ, setR_other _ _ (show cwW ≠ cwX5 by decide), hσ_hi cwW (by decide)]
    by_cases h4 : r = cwX4; · subst h4; simp [setR_other _ _ hW, setR_same, σ, setR_other _ _ (show cwX4 ≠ cwX5 by decide), hσ_hi cwX4 (by decide)]
    by_cases h3 : r = cwX3; · subst h3; simp [setR_other _ _ hW, setR_other _ _ h4, setR_same, σ, setR_other _ _ (show cwX3 ≠ cwX5 by decide), hσ_hi cwX3 (by decide)]
    by_cases h2 : r = cwX2; · subst h2; simp [setR_other _ _ hW, setR_other _ _ h4, setR_other _ _ h3, setR_same, σ, setR_other _ _ (show cwX2 ≠ cwX5 by decide), hσ_hi cwX2 (by decide)]
    by_cases h1 : r = cwQ1; · subst h1; simp [setR_other _ _ hW, setR_other _ _ h4, setR_other _ _ h3, setR_other _ _ h2, setR_same, hQ0.1]
    simp [ρ12, ρ8, ρ7, ρ6, ρ4, setR_other _ _ hW, setR_other _ _ h4, setR_other _ _ h3, setR_other _ _ h2, setR_other _ _ h1]
  rw [hEndEq] at hcW
  have hP4 : Runs (encodeQuantumCircuit c)
      (.seq (cwEmitAddSub cwQ1 cwX2 cwX3 cwX4 cwW)
        (.seq (clear cwQ1) (.seq (clear cwX2) (.seq (clear cwX3) (.seq (clear cwX4) (clear cwW))))))
      ρ12 p σ p (cb B 70000 3) (E (Wcw c) (addSubG (Bcw c) (a.testBit it != b.testBit it) tmp2 yAddr dst (tmp2 + Bcw c + Ccw c))) :=
    ((hAdd'.seq (hcQ1.seq (hcX2.seq (hcX3.seq (hcX4.seq hcW))))).mono (by
      have hv1 : ρ12 cwQ1 ≤ B := by simp only [ρ12, setR_same, df, sa, sb]; split <;> split <;> omega
      have hv2 : setR ρ12 cwQ1 0 cwX2 ≤ B := by simp (disch := decide) only [ρ12, ρ8, ρ7, ρ6, setR_other, setR_same]; omega
      have hv3 : setR (setR ρ12 cwQ1 0) cwX2 0 cwX3 ≤ B := by simp (disch := decide) only [ρ12, ρ8, ρ7, ρ6, ρ4, setR_other, setR_same]; omega
      have hv4 : setR (setR (setR ρ12 cwQ1 0) cwX2 0) cwX3 0 cwX4 ≤ B := by simp (disch := decide) only [ρ12, ρ8, ρ7, setR_other, setR_same]; omega
      have hv5 : setR (setR (setR (setR ρ12 cwQ1 0) cwX2 0) cwX3 0) cwX4 0 cwW ≤ B := by simp (disch := decide) only [ρ12, ρ8, setR_other, setR_same]; omega
      have hlin := Nat.le_trans (cb_lin (B := B) 30 10 (Nat.le_refl B))
        (Nat.le_trans (cb_c (c' := 60) (by decide)) (cb_d (d' := 3) (by decide)))
      unfold cb at *; omega)).out (by simp)
  have hP34 := ((hExA.seq (hExB.seq (hsDiff.seq (hclX1.seq (hclWC2.seq hP4))))).mono (C' := cb B 76000 3) (by
    have hv1 : ρ11 cwX1 ≤ B := by simp (disch := decide) only [ρ11, ρ10, ρ9, setR_other, setR_same, sa]; split <;> omega
    have hv2 : setR ρ11 cwX1 0 cwWC ≤ B := by simp (disch := decide) only [ρ11, ρ10, setR_other, setR_same, sb]; split <;> omega
    have hlin := Nat.le_trans (cb_lin (B := B) 12 4 (Nat.le_refl B))
      (Nat.le_trans (cb_c (c' := 30) (by decide)) (cb_d (d' := 3) (by decide)))
    have hd2000 := cb_d (B := B) (c := 2000) (d := 2) (d' := 3) (by decide)
    have hd620 := cb_d (B := B) (c := 620) (d := 2) (d' := 3) (by decide)
    unfold cb at *; omega))
  have hP234 := ((hs4.seq (hs5.seq (hcl1.seq (hs6.seq (hs7.seq hP34))))).mono (C' := cb B 80000 3) (by
    have hv1 : setR ρ5 cwX2 tmp2 cwX1 ≤ B := by simp (disch := decide) only [ρ5, setR_other, setR_same]; omega
    have hlin := Nat.le_trans (cb_lin (B := B) 6 2 (Nat.le_refl B))
      (Nat.le_trans (cb_c (c' := 20) (by decide)) (cb_d (d' := 3) (by decide)))
    have hd620 := cb_d (B := B) (c := 620) (d := 2) (d' := 3) (by decide)
    unfold cb at *; omega))
  exact ((hs1.seq (hs2.seq (hs3.seq (hclW.seq (hclWC.seq hP234))))).mono (by
    have hvW : ρ3 cwW ≤ B := by simp (disch := decide) only [ρ3, ρ2, ρ1, setR_other, setR_same]; omega
    have hvWC : setR ρ3 cwW 0 cwWC ≤ B := by simp (disch := decide) only [ρ3, ρ2, setR_other, setR_same]; omega
    have hlin := Nat.le_trans (cb_lin (B := B) 12 4 (Nat.le_refl B))
      (Nat.le_trans (cb_c (c' := 30) (by decide)) (cb_d (d' := 3) (by decide)))
    have hd620 := cb_d (B := B) (c := 620) (d := 2) (d' := 3) (by decide)
    unfold cb at *; omega)).out (by simp [yAddr, dst, tmp2, scr])


private theorem idxOf_append_cons {α : Type} [DecidableEq α] (l1 l2 : List α) (x : α)
    (hnot : x ∉ l1) : idxOf (l1 ++ x :: l2) x = l1.length := by
  induction l1 with
  | nil => simp [idxOf]
  | cons a t ih =>
    have hne : a ≠ x := fun h => hnot (by simp [h])
    have hnt : x ∉ t := fun h => hnot (by simp [h])
    simp [idxOf, hne, ih hnt]

private theorem finRange_take_filter_length_eq_idxOf {m : Nat} (pred : Fin m → Bool)
    (q : Fin m) (hq : pred q = true) :
    (((List.finRange m).take q.val).filter pred).length =
      idxOf ((List.finRange m).filter pred) q := by
  have hlen : (List.finRange m).length = m := List.length_finRange
  have hsplit : List.finRange m =
      (List.finRange m).take q.val ++ q :: (List.finRange m).drop (q.val + 1) := by
    have h2 : (List.finRange m).drop q.val =
        (List.finRange m)[q.val]'(by rw [hlen]; exact q.isLt) :: (List.finRange m).drop (q.val + 1) :=
      List.drop_eq_getElem_cons (by rw [hlen]; exact q.isLt)
    have h3 : (List.finRange m)[q.val]'(by rw [hlen]; exact q.isLt) = q := by
      ext; simp
    rw [h3] at h2
    calc List.finRange m = (List.finRange m).take q.val ++ (List.finRange m).drop q.val :=
            (List.take_append_drop q.val (List.finRange m)).symm
      _ = (List.finRange m).take q.val ++ q :: (List.finRange m).drop (q.val + 1) := by rw [h2]
  have hnot : q ∉ ((List.finRange m).take q.val).filter pred := by
    intro hmem
    have hmem' := (List.mem_filter.mp hmem).1
    rw [List.mem_iff_getElem] at hmem'
    rcases hmem' with ⟨i, hi, hget⟩
    have hi' : i < q.val := by
      rw [List.length_take, hlen] at hi; omega
    have hval : (((List.finRange m).take q.val)[i]'hi).val = i := by
      rw [List.getElem_take]; simp
    rw [hget] at hval; omega
  have hfilt : (List.finRange m).filter pred =
      ((List.finRange m).take q.val).filter pred ++ q :: ((List.finRange m).drop (q.val + 1)).filter pred := by
    have h := congrArg (List.filter pred) hsplit
    simpa [List.filter_append, List.filter_cons, hq] using h
  rw [hfilt]
  exact (idxOf_append_cons _ _ _ hnot).symm

private theorem cwGateCNOT_spec {n : Nat} (c : QuantumCircuit n) (B t a b it : Nat)
    (ctrl : Fin (n + c.ancillas))
    (ht : t < Lcw c)
    (ha : a < 2 ^ (workFrontier c t).length) (hb : b < 2 ^ (workFrontier c t).length)
    (hit : it < (workFrontier c t).length)
    (hctrlW : workPred c t ctrl = true)
    (hB : 20 * (n + c.ancillas + Acw c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    let dW := 2 ^ (workFrontier c t).length
    let σ0 := setR (CWCellBase c t dW dW a b) cwX5 it
    let σ := setR σ0 cwWC ctrl.val
    let p := (encodeQuantumCircuit c).length
    let ic := idxOf (workFrontier c t) ctrl
    let fa := if a.testBit ic then flipBit a it else a
    let fb := if b.testBit ic then flipBit b it else b
    Runs (encodeQuantumCircuit c) cwGateCNOT σ p σ0 p (cb B 35000 4)
      (E (Wcw c) (copyRegG (Bcw c) (introBase c t + cellOff c fa fb) (gateBase c t + cellOff c a b))) := by
  intro dW σ0 σ p ic fa fb
  have hWleK : (workFrontier c t).length ≤ cutwidth c := workFrontier_le_cutwidth c ht
  have hdWleD : dW ≤ Dcw c := Nat.pow_le_pow_right (by decide) hWleK
  have haD : a < Dcw c := Nat.lt_of_lt_of_le ha hdWleD
  have hbD : b < Dcw c := Nat.lt_of_lt_of_le hb hdWleD
  have h2it : 2 ^ it < Dcw c := Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) hit) hdWleD
  have hDleA : Dcw c ≤ Acw c := cw_D_le_A c
  have hic_lt : ic < (workFrontier c t).length :=
    idxOf_lt_length (List.mem_filter.mpr ⟨List.mem_finRange ctrl, hctrlW⟩)
  have h2ic : 2 ^ ic < Dcw c := Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) hic_lt) hdWleD
  have hfaD : fa < Dcw c := by
    dsimp [fa]; split
    · exact Nat.lt_of_lt_of_le (flipBit_lt ha hit) hdWleD
    · exact haD
  have hfbD : fb < Dcw c := by
    dsimp [fb]; split
    · exact Nat.lt_of_lt_of_le (flipBit_lt hb hit) hdWleD
    · exact hbD
  have hcσ0 : Clean σ0 := (CWCellBase_clean c t dW dW a b).setR cwX5 (by decide) _
  have hcσ : Clean σ := hcσ0.setR cwWC (by decide) _
  have hσ_g : ∀ r : Rg, r.val < 20 → CWCellBase c t dW dW a b r = CWG c r := CWCellBase_g c t dW dW a b
  have hσ_hi : ∀ r : Rg, 48 ≤ r.val → CWCellBase c t dW dW a b r = 0 := CWCellBase_hi c t dW dW a b
  have hσT : CWCellBase c t dW dW a b cwT = t := by simp (disch := decide) only [CWCellBase, CWStepBase, setR_other, setR_same]
  have hσA : CWCellBase c t dW dW a b cwAIdx = a := by simp (disch := decide) only [CWCellBase, CWStepBase, setR_other, setR_same]
  have hσB : CWCellBase c t dW dW a b cwBIdx = b := by simp (disch := decide) only [CWCellBase, CWStepBase, setR_other, setR_same]
  have hQ0 : σ0 cwQ1 = 0 ∧ σ0 cwQ2 = 0 ∧ σ0 cwQ3 = 0 ∧ σ0 cwQ4 = 0 ∧ σ0 cwQ5 = 0 :=
    ⟨by simp (disch := decide) only [σ0, setR_other, hσ_hi cwQ1 (by decide)],
     by simp (disch := decide) only [σ0, setR_other, hσ_hi cwQ2 (by decide)],
     by simp (disch := decide) only [σ0, setR_other, hσ_hi cwQ3 (by decide)],
     by simp (disch := decide) only [σ0, setR_other, hσ_hi cwQ4 (by decide)],
     by simp (disch := decide) only [σ0, setR_other, hσ_hi cwQ5 (by decide)]⟩
  have hCnt := cwCountPred_spec c B true cwWC cwX4 (by decide) (by decide) (by decide) (by decide)
    σ p hcσ
    (by simp (disch := decide) only [σ, σ0, setR_other, hσ_g rOQ (by decide), CWG_OQ])
    ⟨by simp (disch := decide) only [σ, σ0, setR_other, hσ_hi rFL (by decide)],
     by simp (disch := decide) only [σ, σ0, setR_other, hσ_hi rG1 (by decide)],
     by simp (disch := decide) only [σ, σ0, setR_other, hσ_hi rG2 (by decide)],
     by simp (disch := decide) only [σ, σ0, setR_other, hσ_hi rG3 (by decide)]⟩
    ⟨by simp (disch := decide) only [σ, setR_other, hQ0.1],
     by simp (disch := decide) only [σ, setR_other, hQ0.2.1],
     by simp (disch := decide) only [σ, setR_other, hQ0.2.2.1],
     by simp (disch := decide) only [σ, setR_other, hQ0.2.2.2.1],
     by simp (disch := decide) only [σ, setR_other, hQ0.2.2.2.2]⟩
    ⟨by simp (disch := decide) only [σ, σ0, setR_other, hσ_hi cwX1 (by decide)],
     by simp (disch := decide) only [σ, σ0, setR_other, hσ_hi cwX2 (by decide)]⟩
    (by simp (disch := decide) only [σ, σ0, setR_other, hσ_hi cwX4 (by decide)])
    rfl
    (by simp only [σ, setR_same]; exact Nat.le_of_lt ctrl.isLt)
    (by simp (disch := decide) only [σ, σ0, setR_other, hσT]; unfold Lcw at ht; omega)
  simp (disch := decide) only [σ, σ0, setR_other, setR_same, hσT, ↓reduceIte] at hCnt
  have hicEq : (((List.finRange (n + c.ancillas)).take ctrl.val).filter (workPred c t)).length = ic :=
    finRange_take_filter_length_eq_idxOf (workPred c t) ctrl hctrlW
  rw [hicEq] at hCnt
  have hclWC := clear_spec (w := encodeQuantumCircuit c) cwWC (setR σ cwX4 ic) p
  let ρ1 := setR σ0 cwX4 ic
  have h1Eq : setR (setR σ cwX4 ic) cwWC 0 = ρ1 := by
    funext r
    by_cases hWC : r = cwWC; · subst hWC; simp [setR_same, ρ1, σ0, setR_other _ _ (show cwWC ≠ cwX4 by decide), setR_other _ _ (show cwWC ≠ cwX5 by decide), hσ_hi cwWC (by decide)]
    by_cases h4 : r = cwX4; · subst h4; simp [setR_other _ _ hWC, setR_same, ρ1]
    simp [ρ1, σ, setR_other _ _ hWC, setR_other _ _ h4]
  rw [h1Eq] at hclWC
  have hc1 : Clean ρ1 := hcσ0.setR cwX4 (by decide) _
  have hExA := cwExtractBit_spec (w := encodeQuantumCircuit c) B cwAIdx cwX4 cwQ1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ρ1 p hc1
    (by simp (disch := decide) only [ρ1, setR_other, hQ0.1])
    (by simp (disch := decide) only [ρ1, setR_other, hQ0.2.1])
    (by simp (disch := decide) only [ρ1, setR_other, hQ0.2.2.1])
    (by simp (disch := decide) only [ρ1, setR_other, hQ0.2.2.2.1])
    (by simp (disch := decide) only [ρ1, setR_other, hQ0.2.2.2.2])
    (by simp (disch := decide) only [ρ1, σ0, setR_other, hσA]; omega)
    (by simp only [ρ1, setR_same]; have : ic < Dcw c := Nat.lt_trans Nat.lt_two_pow_self h2ic; omega)
  simp (disch := decide) only [ρ1, σ0, setR_other, setR_same, hσA] at hExA
  let ρ2 := setR ρ1 cwX1 fa
  have hc2 : Clean ρ2 := hc1.setR cwX1 (by decide) _
  have hIfA : Runs (encodeQuantumCircuit c)
      (ifE (.reg cwQ1) (setE cwX1 (.reg cwAIdx)) (.seq (clear cwQ1) (cwFlipBit cwAIdx cwX5 cwX1)))
      (setR ρ1 cwQ1 (if a.testBit ic then 1 else 0)) p ρ2 p (cb B 5000 3) [] := by
    have hc1q : Clean (setR ρ1 cwQ1 (if a.testBit ic then 1 else 0)) := hc1.setR cwQ1 (by decide) _
    have hif := ifE_spec (w := encodeQuantumCircuit c) B (.reg cwQ1)
      (setE cwX1 (.reg cwAIdx)) (.seq (clear cwQ1) (cwFlipBit cwAIdx cwX5 cwX1))
      (setR ρ1 cwQ1 (if a.testBit ic then 1 else 0)) ρ2 p p
      (cb B 4600 3) [] (hc1q rCF (by decide)) hc1q.tz
      (fun u hu => by simp [Ex.regs] at hu; subst hu; decide) (by simp [Ex.need])
      (by simp [Ex.AllLe, setR_same]; split <;> omega)
      (fun hz => by
        simp only [Ex.eval, setR_same] at hz
        have hbt : a.testBit ic = false := by cases h : a.testBit ic <;> simp [h] at hz ⊢
        have hfaEq : fa = a := by simp [fa, hbt]
        have hρ1Eq : setR ρ1 cwQ1 (if a.testBit ic then 1 else 0) = ρ1 := by
          funext r; by_cases hq : r = cwQ1
          · subst hq; simp [hbt, setR_same, ρ1, setR_other _ _ (show cwQ1 ≠ cwX4 by decide), hQ0.1]
          · simp [setR_other _ _ hq]
        rw [hρ1Eq, show ρ2 = setR ρ1 cwX1 a by simp [ρ2, hfaEq]]
        have hs := setE_to (w := encodeQuantumCircuit c) B cwX1 (by decide) (.reg cwAIdx) (by decide)
          ρ1 p hc1 (by simp (disch := decide) only [Ex.AllLe, ρ1, σ0, setR_other, hσA]; omega)
          (by simp (disch := decide) only [ρ1, σ0, setR_other, hσ_hi cwX1 (by decide)])
          a (by simp (disch := decide) only [Ex.eval, ρ1, σ0, setR_other, hσA]) (by decide)
        exact hs.mono (Nat.le_trans (cb_c (by decide)) (cb_d (d' := 3) (by decide))))
      (fun hnz => by
        simp only [Ex.eval, setR_same] at hnz
        have hbt : a.testBit ic = true := by cases h : a.testBit ic <;> simp [h] at hnz ⊢
        have hfaEq : fa = flipBit a it := by simp [fa, hbt]
        have hcl := clear_spec (w := encodeQuantumCircuit c) cwQ1 (setR ρ1 cwQ1 (if a.testBit ic then 1 else 0)) p
        have hclEq : setR (setR ρ1 cwQ1 (if a.testBit ic then 1 else 0)) cwQ1 0 = ρ1 := by
          funext r; by_cases hq : r = cwQ1
          · subst hq; simp [setR_same, ρ1, setR_other _ _ (show cwQ1 ≠ cwX4 by decide), hQ0.1]
          · simp [setR_other _ _ hq]
        rw [hclEq] at hcl
        have hfl := cwFlipBit_spec (w := encodeQuantumCircuit c) B cwAIdx cwX5 cwX1
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          ρ1 p hc1
          ⟨by simp (disch := decide) only [ρ1, setR_other, hQ0.1],
           by simp (disch := decide) only [ρ1, setR_other, hQ0.2.1],
           by simp (disch := decide) only [ρ1, setR_other, hQ0.2.2.1],
           by simp (disch := decide) only [ρ1, setR_other, hQ0.2.2.2.1],
           by simp (disch := decide) only [ρ1, setR_other, hQ0.2.2.2.2]⟩
          (by simp (disch := decide) only [ρ1, σ0, setR_other, hσ_hi cwX1 (by decide)])
          (by simp (disch := decide) only [ρ1, σ0, setR_other, hσA]; omega)
          (by simp (disch := decide) only [ρ1, σ0, setR_other, setR_same]; omega)
          (by simp (disch := decide) only [ρ1, σ0, setR_other, setR_same, hσA]; omega)
        simp (disch := decide) only [ρ1, σ0, setR_other, setR_same, hσA] at hfl
        rw [show ρ2 = setR ρ1 cwX1 (flipBit a it) by simp [ρ2, hfaEq]]
        exact ((hcl.seq hfl).mono (by
          simp only [setR_same, hbt, ↓reduceIte]
          have hlin := Nat.le_trans (cb_lin (B := B) 0 8 (Nat.le_refl B))
            (Nat.le_trans (cb_c (c' := 10) (by decide)) (cb_d (d' := 3) (by decide)))
          unfold cb at *; omega)).out (by simp))
    exact hif.mono (by
      have hd1 := cb_d (B := B) (c := 100) (d := 1) (d' := 3) (by decide)
      have hlin := Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B))
        (Nat.le_trans (cb_c (c' := 20) (by decide)) (cb_d (d' := 3) (by decide)))
      simp only [Ex.cc, Ex.dd]
      unfold cb at *; omega)
  have hExB := cwExtractBit_spec (w := encodeQuantumCircuit c) B cwBIdx cwX4 cwQ1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ρ2 p hc2
    (by simp (disch := decide) only [ρ2, ρ1, setR_other, hQ0.1])
    (by simp (disch := decide) only [ρ2, ρ1, setR_other, hQ0.2.1])
    (by simp (disch := decide) only [ρ2, ρ1, setR_other, hQ0.2.2.1])
    (by simp (disch := decide) only [ρ2, ρ1, setR_other, hQ0.2.2.2.1])
    (by simp (disch := decide) only [ρ2, ρ1, setR_other, hQ0.2.2.2.2])
    (by simp (disch := decide) only [ρ2, ρ1, σ0, setR_other, hσB]; omega)
    (by simp (disch := decide) only [ρ2, ρ1, setR_other, setR_same]; have : ic < Dcw c := Nat.lt_trans Nat.lt_two_pow_self h2ic; omega)
  simp (disch := decide) only [ρ2, ρ1, σ0, setR_other, setR_same, hσB] at hExB
  let ρ3 := setR ρ2 cwX2 fb
  have hIfB : Runs (encodeQuantumCircuit c)
      (ifE (.reg cwQ1) (setE cwX2 (.reg cwBIdx)) (.seq (clear cwQ1) (cwFlipBit cwBIdx cwX5 cwX2)))
      (setR ρ2 cwQ1 (if b.testBit ic then 1 else 0)) p ρ3 p (cb B 5000 3) [] := by
    have hc2q : Clean (setR ρ2 cwQ1 (if b.testBit ic then 1 else 0)) := hc2.setR cwQ1 (by decide) _
    have hif := ifE_spec (w := encodeQuantumCircuit c) B (.reg cwQ1)
      (setE cwX2 (.reg cwBIdx)) (.seq (clear cwQ1) (cwFlipBit cwBIdx cwX5 cwX2))
      (setR ρ2 cwQ1 (if b.testBit ic then 1 else 0)) ρ3 p p
      (cb B 4600 3) [] (hc2q rCF (by decide)) hc2q.tz
      (fun u hu => by simp [Ex.regs] at hu; subst hu; decide) (by simp [Ex.need])
      (by simp [Ex.AllLe, setR_same]; split <;> omega)
      (fun hz => by
        simp only [Ex.eval, setR_same] at hz
        have hbt : b.testBit ic = false := by cases h : b.testBit ic <;> simp [h] at hz ⊢
        have hfbEq : fb = b := by simp [fb, hbt]
        have hρ2Eq : setR ρ2 cwQ1 (if b.testBit ic then 1 else 0) = ρ2 := by
          funext r; by_cases hq : r = cwQ1
          · subst hq; simp [hbt, setR_same, ρ2, ρ1, setR_other _ _ (show cwQ1 ≠ cwX1 by decide), setR_other _ _ (show cwQ1 ≠ cwX4 by decide), hQ0.1]
          · simp [setR_other _ _ hq]
        rw [hρ2Eq, show ρ3 = setR ρ2 cwX2 b by simp [ρ3, hfbEq]]
        have hs := setE_to (w := encodeQuantumCircuit c) B cwX2 (by decide) (.reg cwBIdx) (by decide)
          ρ2 p hc2 (by simp (disch := decide) only [Ex.AllLe, ρ2, ρ1, σ0, setR_other, hσB]; omega)
          (by simp (disch := decide) only [ρ2, ρ1, σ0, setR_other, hσ_hi cwX2 (by decide)])
          b (by simp (disch := decide) only [Ex.eval, ρ2, ρ1, σ0, setR_other, hσB]) (by decide)
        exact hs.mono (Nat.le_trans (cb_c (by decide)) (cb_d (d' := 3) (by decide))))
      (fun hnz => by
        simp only [Ex.eval, setR_same] at hnz
        have hbt : b.testBit ic = true := by cases h : b.testBit ic <;> simp [h] at hnz ⊢
        have hfbEq : fb = flipBit b it := by simp [fb, hbt]
        have hcl := clear_spec (w := encodeQuantumCircuit c) cwQ1 (setR ρ2 cwQ1 (if b.testBit ic then 1 else 0)) p
        have hclEq : setR (setR ρ2 cwQ1 (if b.testBit ic then 1 else 0)) cwQ1 0 = ρ2 := by
          funext r; by_cases hq : r = cwQ1
          · subst hq; simp [setR_same, ρ2, ρ1, setR_other _ _ (show cwQ1 ≠ cwX1 by decide), setR_other _ _ (show cwQ1 ≠ cwX4 by decide), hQ0.1]
          · simp [setR_other _ _ hq]
        rw [hclEq] at hcl
        have hfl := cwFlipBit_spec (w := encodeQuantumCircuit c) B cwBIdx cwX5 cwX2
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          ρ2 p hc2
          ⟨by simp (disch := decide) only [ρ2, ρ1, setR_other, hQ0.1],
           by simp (disch := decide) only [ρ2, ρ1, setR_other, hQ0.2.1],
           by simp (disch := decide) only [ρ2, ρ1, setR_other, hQ0.2.2.1],
           by simp (disch := decide) only [ρ2, ρ1, setR_other, hQ0.2.2.2.1],
           by simp (disch := decide) only [ρ2, ρ1, setR_other, hQ0.2.2.2.2]⟩
          (by simp (disch := decide) only [ρ2, ρ1, σ0, setR_other, hσ_hi cwX2 (by decide)])
          (by simp (disch := decide) only [ρ2, ρ1, σ0, setR_other, hσB]; omega)
          (by simp (disch := decide) only [ρ2, ρ1, σ0, setR_other, setR_same]; omega)
          (by simp (disch := decide) only [ρ2, ρ1, σ0, setR_other, setR_same, hσB]; omega)
        simp (disch := decide) only [ρ2, ρ1, σ0, setR_other, setR_same, hσB] at hfl
        rw [show ρ3 = setR ρ2 cwX2 (flipBit b it) by simp [ρ3, hfbEq]]
        exact ((hcl.seq hfl).mono (by
          simp only [setR_same, hbt, ↓reduceIte]
          have hlin := Nat.le_trans (cb_lin (B := B) 0 8 (Nat.le_refl B))
            (Nat.le_trans (cb_c (c' := 10) (by decide)) (cb_d (d' := 3) (by decide)))
          unfold cb at *; omega)).out (by simp))
    exact hif.mono (by
      have hd1 := cb_d (B := B) (c := 100) (d := 1) (d' := 3) (by decide)
      have hlin := Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B))
        (Nat.le_trans (cb_c (c' := 20) (by decide)) (cb_d (d' := 3) (by decide)))
      simp only [Ex.cc, Ex.dd]
      unfold cb at *; omega)
  have hclX4 := clear_spec (w := encodeQuantumCircuit c) cwX4 ρ3 p
  have h3Eq : setR ρ3 cwX4 0 = setR (setR σ0 cwX1 fa) cwX2 fb := by
    funext r
    by_cases h4 : r = cwX4; · subst h4; simp [setR_same, σ0, setR_other _ _ (show cwX4 ≠ cwX2 by decide), setR_other _ _ (show cwX4 ≠ cwX1 by decide), setR_other _ _ (show cwX4 ≠ cwX5 by decide), hσ_hi cwX4 (by decide)]
    by_cases h2 : r = cwX2; · subst h2; simp [ρ3, setR_other _ _ h4, setR_same]
    by_cases h1 : r = cwX1; · subst h1; simp [ρ3, ρ2, setR_other _ _ h4, setR_other _ _ h2, setR_same]
    simp [ρ3, ρ2, ρ1, setR_other _ _ h4, setR_other _ _ h2, setR_other _ _ h1]
  rw [h3Eq] at hclX4
  have hEmit := cwEmitIntroToGate_spec c B t a b fa fb ht ha hb hfaD hfbD hB it
  exact ((hCnt.seq (hclWC.seq (hExA.seq (hIfA.seq (hExB.seq (hIfB.seq (hclX4.seq hEmit))))))).mono (by
    have hvWC : setR σ cwX4 ic cwWC ≤ B := by simp (disch := decide) only [σ, setR_other, setR_same]; have := ctrl.isLt; omega
    have hvX4 : ρ3 cwX4 ≤ B := by simp (disch := decide) only [ρ3, ρ2, ρ1, setR_other, setR_same]; have : ic < Dcw c := Nat.lt_trans Nat.lt_two_pow_self h2ic; omega
    have hlin := Nat.le_trans (cb_lin (B := B) 12 4 (Nat.le_refl B))
      (Nat.le_trans (cb_c (c' := 30) (by decide)) (cb_d (d' := 4) (by decide)))
    have hd2 := cb_d (B := B) (c := 2000) (d := 2) (d' := 4) (by decide)
    have hd3 := cb_d (B := B) (c := 5000) (d := 3) (d' := 4) (by decide)
    have hd9 := cb_d (B := B) (c := 9000) (d := 3) (d' := 4) (by decide)
    unfold cb at *; omega)).out (by simp)


private theorem cwGateToff_spec {n : Nat} (c : QuantumCircuit n) (B t a b it : Nat)
    (c1 c2 : Fin (n + c.ancillas))
    (ht : t < Lcw c)
    (ha : a < 2 ^ (workFrontier c t).length) (hb : b < 2 ^ (workFrontier c t).length)
    (hit : it < (workFrontier c t).length)
    (hc1W : workPred c t c1 = true) (hc2W : workPred c t c2 = true)
    (hB : 20 * (n + c.ancillas + Acw c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    let dW := 2 ^ (workFrontier c t).length
    let σ0 := setR (CWCellBase c t dW dW a b) cwX5 it
    let σ := setR (setR σ0 cwWC c1.val) cwX3 c2.val
    let p := (encodeQuantumCircuit c).length
    let ic1 := idxOf (workFrontier c t) c1
    let ic2 := idxOf (workFrontier c t) c2
    let fa := if a.testBit ic1 && a.testBit ic2 then flipBit a it else a
    let fb := if b.testBit ic1 && b.testBit ic2 then flipBit b it else b
    Runs (encodeQuantumCircuit c) cwGateToff σ p σ0 p (cb B 50000 4)
      (E (Wcw c) (copyRegG (Bcw c) (introBase c t + cellOff c fa fb) (gateBase c t + cellOff c a b))) := by
  intro dW σ0 σ p ic1 ic2 fa fb
  have hWleK : (workFrontier c t).length ≤ cutwidth c := workFrontier_le_cutwidth c ht
  have hdWleD : dW ≤ Dcw c := Nat.pow_le_pow_right (by decide) hWleK
  have haD : a < Dcw c := Nat.lt_of_lt_of_le ha hdWleD
  have hbD : b < Dcw c := Nat.lt_of_lt_of_le hb hdWleD
  have h2it : 2 ^ it < Dcw c := Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) hit) hdWleD
  have hDleA : Dcw c ≤ Acw c := cw_D_le_A c
  have hic1_lt : ic1 < (workFrontier c t).length :=
    idxOf_lt_length (List.mem_filter.mpr ⟨List.mem_finRange c1, hc1W⟩)
  have hic2_lt : ic2 < (workFrontier c t).length :=
    idxOf_lt_length (List.mem_filter.mpr ⟨List.mem_finRange c2, hc2W⟩)
  have h2ic1 : 2 ^ ic1 < Dcw c := Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) hic1_lt) hdWleD
  have h2ic2 : 2 ^ ic2 < Dcw c := Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) hic2_lt) hdWleD
  have hfaD : fa < Dcw c := by
    dsimp [fa]; split
    · exact Nat.lt_of_lt_of_le (flipBit_lt ha hit) hdWleD
    · exact haD
  have hfbD : fb < Dcw c := by
    dsimp [fb]; split
    · exact Nat.lt_of_lt_of_le (flipBit_lt hb hit) hdWleD
    · exact hbD
  have hcσ0 : Clean σ0 := (CWCellBase_clean c t dW dW a b).setR cwX5 (by decide) _
  have hcσ : Clean σ := (hcσ0.setR cwWC (by decide) _).setR cwX3 (by decide) _
  have hσ_g : ∀ r : Rg, r.val < 20 → CWCellBase c t dW dW a b r = CWG c r := CWCellBase_g c t dW dW a b
  have hσ_hi : ∀ r : Rg, 48 ≤ r.val → CWCellBase c t dW dW a b r = 0 := CWCellBase_hi c t dW dW a b
  have hσT : CWCellBase c t dW dW a b cwT = t := by simp (disch := decide) only [CWCellBase, CWStepBase, setR_other, setR_same]
  have hσA : CWCellBase c t dW dW a b cwAIdx = a := by simp (disch := decide) only [CWCellBase, CWStepBase, setR_other, setR_same]
  have hσB : CWCellBase c t dW dW a b cwBIdx = b := by simp (disch := decide) only [CWCellBase, CWStepBase, setR_other, setR_same]
  have hQ0 : σ0 cwQ1 = 0 ∧ σ0 cwQ2 = 0 ∧ σ0 cwQ3 = 0 ∧ σ0 cwQ4 = 0 ∧ σ0 cwQ5 = 0 :=
    ⟨by simp (disch := decide) only [σ0, setR_other, hσ_hi cwQ1 (by decide)],
     by simp (disch := decide) only [σ0, setR_other, hσ_hi cwQ2 (by decide)],
     by simp (disch := decide) only [σ0, setR_other, hσ_hi cwQ3 (by decide)],
     by simp (disch := decide) only [σ0, setR_other, hσ_hi cwQ4 (by decide)],
     by simp (disch := decide) only [σ0, setR_other, hσ_hi cwQ5 (by decide)]⟩
  have hCnt1 := cwCountPred_spec c B true cwWC cwX4 (by decide) (by decide) (by decide) (by decide)
    σ p hcσ
    (by simp (disch := decide) only [σ, σ0, setR_other, hσ_g rOQ (by decide), CWG_OQ])
    ⟨by simp (disch := decide) only [σ, σ0, setR_other, hσ_hi rFL (by decide)],
     by simp (disch := decide) only [σ, σ0, setR_other, hσ_hi rG1 (by decide)],
     by simp (disch := decide) only [σ, σ0, setR_other, hσ_hi rG2 (by decide)],
     by simp (disch := decide) only [σ, σ0, setR_other, hσ_hi rG3 (by decide)]⟩
    ⟨by simp (disch := decide) only [σ, setR_other, hQ0.1],
     by simp (disch := decide) only [σ, setR_other, hQ0.2.1],
     by simp (disch := decide) only [σ, setR_other, hQ0.2.2.1],
     by simp (disch := decide) only [σ, setR_other, hQ0.2.2.2.1],
     by simp (disch := decide) only [σ, setR_other, hQ0.2.2.2.2]⟩
    ⟨by simp (disch := decide) only [σ, σ0, setR_other, hσ_hi cwX1 (by decide)],
     by simp (disch := decide) only [σ, σ0, setR_other, hσ_hi cwX2 (by decide)]⟩
    (by simp (disch := decide) only [σ, σ0, setR_other, hσ_hi cwX4 (by decide)])
    rfl
    (by simp (disch := decide) only [σ, setR_other, setR_same]; exact Nat.le_of_lt c1.isLt)
    (by simp (disch := decide) only [σ, σ0, setR_other, hσT]; unfold Lcw at ht; omega)
  simp (disch := decide) only [σ, σ0, setR_other, setR_same, hσT, ↓reduceIte] at hCnt1
  rw [finRange_take_filter_length_eq_idxOf (workPred c t) c1 hc1W] at hCnt1
  have hclWC1 := clear_spec (w := encodeQuantumCircuit c) cwWC (setR σ cwX4 ic1) p
  let ρ1 := setR (setR σ0 cwX3 c2.val) cwX4 ic1
  have h1Eq : setR (setR σ cwX4 ic1) cwWC 0 = ρ1 := by
    funext r
    by_cases hWC : r = cwWC; · subst hWC; simp [setR_same, ρ1, σ0, setR_other _ _ (show cwWC ≠ cwX4 by decide), setR_other _ _ (show cwWC ≠ cwX3 by decide), setR_other _ _ (show cwWC ≠ cwX5 by decide), hσ_hi cwWC (by decide)]
    by_cases h4 : r = cwX4; · subst h4; simp [setR_other _ _ hWC, setR_same, ρ1]
    by_cases h3 : r = cwX3; · subst h3; simp [ρ1, σ, setR_other _ _ hWC, setR_other _ _ h4, setR_same]
    simp [ρ1, σ, setR_other _ _ hWC, setR_other _ _ h4, setR_other _ _ h3]
  rw [h1Eq] at hclWC1
  have hc1 : Clean ρ1 := (hcσ0.setR cwX3 (by decide) _).setR cwX4 (by decide) _
  have hCnt2 := cwCountPred_spec c B true cwX3 cwWC (by decide) (by decide) (by decide) (by decide)
    ρ1 p hc1
    (by simp (disch := decide) only [ρ1, σ0, setR_other, hσ_g rOQ (by decide), CWG_OQ])
    ⟨by simp (disch := decide) only [ρ1, σ0, setR_other, hσ_hi rFL (by decide)],
     by simp (disch := decide) only [ρ1, σ0, setR_other, hσ_hi rG1 (by decide)],
     by simp (disch := decide) only [ρ1, σ0, setR_other, hσ_hi rG2 (by decide)],
     by simp (disch := decide) only [ρ1, σ0, setR_other, hσ_hi rG3 (by decide)]⟩
    ⟨by simp (disch := decide) only [ρ1, setR_other, hQ0.1],
     by simp (disch := decide) only [ρ1, setR_other, hQ0.2.1],
     by simp (disch := decide) only [ρ1, setR_other, hQ0.2.2.1],
     by simp (disch := decide) only [ρ1, setR_other, hQ0.2.2.2.1],
     by simp (disch := decide) only [ρ1, setR_other, hQ0.2.2.2.2]⟩
    ⟨by simp (disch := decide) only [ρ1, σ0, setR_other, hσ_hi cwX1 (by decide)],
     by simp (disch := decide) only [ρ1, σ0, setR_other, hσ_hi cwX2 (by decide)]⟩
    (by simp (disch := decide) only [ρ1, σ0, setR_other, hσ_hi cwWC (by decide)])
    rfl
    (by simp (disch := decide) only [ρ1, setR_other, setR_same]; exact Nat.le_of_lt c2.isLt)
    (by simp (disch := decide) only [ρ1, σ0, setR_other, hσT]; unfold Lcw at ht; omega)
  simp (disch := decide) only [ρ1, σ0, setR_other, setR_same, hσT, ↓reduceIte] at hCnt2
  rw [finRange_take_filter_length_eq_idxOf (workPred c t) c2 hc2W] at hCnt2
  have hclX3 := clear_spec (w := encodeQuantumCircuit c) cwX3 (setR ρ1 cwWC ic2) p
  let ρ2 := setR (setR σ0 cwX4 ic1) cwWC ic2
  have h2Eq : setR (setR ρ1 cwWC ic2) cwX3 0 = ρ2 := by
    funext r
    by_cases h3 : r = cwX3; · subst h3; simp [setR_same, ρ2, σ0, setR_other _ _ (show cwX3 ≠ cwWC by decide), setR_other _ _ (show cwX3 ≠ cwX4 by decide), setR_other _ _ (show cwX3 ≠ cwX5 by decide), hσ_hi cwX3 (by decide)]
    by_cases hWC : r = cwWC; · subst hWC; simp [setR_other _ _ h3, setR_same, ρ2]
    by_cases h4 : r = cwX4; · subst h4; simp [ρ2, ρ1, setR_other _ _ h3, setR_other _ _ hWC, setR_same]
    simp [ρ2, ρ1, setR_other _ _ h3, setR_other _ _ hWC, setR_other _ _ h4]
  rw [h2Eq] at hclX3
  have hc2 : Clean ρ2 := (hcσ0.setR cwX4 (by decide) _).setR cwWC (by decide) _
  have hExA1 := cwExtractBit_spec (w := encodeQuantumCircuit c) B cwAIdx cwX4 cwW
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ρ2 p hc2
    (by simp (disch := decide) only [ρ2, σ0, setR_other, hσ_hi cwW (by decide)])
    (by simp (disch := decide) only [ρ2, setR_other, hQ0.2.1])
    (by simp (disch := decide) only [ρ2, setR_other, hQ0.2.2.1])
    (by simp (disch := decide) only [ρ2, setR_other, hQ0.2.2.2.1])
    (by simp (disch := decide) only [ρ2, setR_other, hQ0.2.2.2.2])
    (by simp (disch := decide) only [ρ2, σ0, setR_other, hσA]; omega)
    (by simp (disch := decide) only [ρ2, setR_other, setR_same]; have : ic1 < Dcw c := Nat.lt_trans Nat.lt_two_pow_self h2ic1; omega)
  simp (disch := decide) only [ρ2, σ0, setR_other, setR_same, hσA] at hExA1
  let sa1 := if a.testBit ic1 then 1 else 0
  let ρ2a := setR ρ2 cwW sa1
  have hc2a : Clean ρ2a := hc2.setR cwW (by decide) _
  have hExA2 := cwExtractBit_spec (w := encodeQuantumCircuit c) B cwAIdx cwWC cwX3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ρ2a p hc2a
    (by simp (disch := decide) only [ρ2a, ρ2, σ0, setR_other, hσ_hi cwX3 (by decide)])
    (by simp (disch := decide) only [ρ2a, ρ2, setR_other, hQ0.2.1])
    (by simp (disch := decide) only [ρ2a, ρ2, setR_other, hQ0.2.2.1])
    (by simp (disch := decide) only [ρ2a, ρ2, setR_other, hQ0.2.2.2.1])
    (by simp (disch := decide) only [ρ2a, ρ2, setR_other, hQ0.2.2.2.2])
    (by simp (disch := decide) only [ρ2a, ρ2, σ0, setR_other, hσA]; omega)
    (by simp (disch := decide) only [ρ2a, ρ2, setR_other, setR_same]; have : ic2 < Dcw c := Nat.lt_trans Nat.lt_two_pow_self h2ic2; omega)
  simp (disch := decide) only [ρ2a, ρ2, σ0, setR_other, setR_same, hσA] at hExA2
  let sa2 := if a.testBit ic2 then 1 else 0
  let ρ2b := setR ρ2a cwX3 sa2
  have hc2b : Clean ρ2b := hc2a.setR cwX3 (by decide) _
  let ρ2c := setR ρ2b cwX1 fa
  have hIfA : Runs (encodeQuantumCircuit c)
      (ifE (.mul (.reg cwW) (.reg cwX3)) (setE cwX1 (.reg cwAIdx)) (cwFlipBit cwAIdx cwX5 cwX1))
      ρ2b p ρ2c p (cb B 5200 3) [] := by
    have hif := ifE_spec (w := encodeQuantumCircuit c) B (.mul (.reg cwW) (.reg cwX3))
      (setE cwX1 (.reg cwAIdx)) (cwFlipBit cwAIdx cwX5 cwX1) ρ2b ρ2c p p
      (cb B 4600 3) [] (hc2b rCF (by decide)) hc2b.tz
      (fun u hu => by simp [Ex.regs] at hu; rcases hu with rfl | rfl <;> decide) (by simp [Ex.need])
      (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ2b, ρ2a, setR_other, setR_same, sa1, sa2]; split <;> split <;> omega)
      (fun hz => by
        simp (disch := decide) only [Ex.eval, ρ2b, ρ2a, setR_other, setR_same, sa1, sa2] at hz
        have hbt : (a.testBit ic1 && a.testBit ic2) = false := by
          cases h1 : a.testBit ic1 <;> cases h2 : a.testBit ic2 <;> simp [h1, h2] at hz ⊢
        have hfaEq : fa = a := by simp [fa, hbt]
        rw [show ρ2c = setR ρ2b cwX1 a by simp [ρ2c, hfaEq]]
        have hs := setE_to (w := encodeQuantumCircuit c) B cwX1 (by decide) (.reg cwAIdx) (by decide)
          ρ2b p hc2b (by simp (disch := decide) only [Ex.AllLe, ρ2b, ρ2a, ρ2, σ0, setR_other, hσA]; omega)
          (by simp (disch := decide) only [ρ2b, ρ2a, ρ2, σ0, setR_other, hσ_hi cwX1 (by decide)])
          a (by simp (disch := decide) only [Ex.eval, ρ2b, ρ2a, ρ2, σ0, setR_other, hσA]) (by decide)
        exact hs.mono (Nat.le_trans (cb_c (by decide)) (cb_d (d' := 3) (by decide))))
      (fun hnz => by
        simp (disch := decide) only [Ex.eval, ρ2b, ρ2a, setR_other, setR_same, sa1, sa2] at hnz
        have hbt : (a.testBit ic1 && a.testBit ic2) = true := by
          cases h1 : a.testBit ic1 <;> cases h2 : a.testBit ic2 <;> simp [h1, h2] at hnz ⊢
        have hfaEq : fa = flipBit a it := by simp [fa, hbt]
        have hfl := cwFlipBit_spec (w := encodeQuantumCircuit c) B cwAIdx cwX5 cwX1
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          ρ2b p hc2b
          ⟨by simp (disch := decide) only [ρ2b, ρ2a, ρ2, setR_other, hQ0.1],
           by simp (disch := decide) only [ρ2b, ρ2a, ρ2, setR_other, hQ0.2.1],
           by simp (disch := decide) only [ρ2b, ρ2a, ρ2, setR_other, hQ0.2.2.1],
           by simp (disch := decide) only [ρ2b, ρ2a, ρ2, setR_other, hQ0.2.2.2.1],
           by simp (disch := decide) only [ρ2b, ρ2a, ρ2, setR_other, hQ0.2.2.2.2]⟩
          (by simp (disch := decide) only [ρ2b, ρ2a, ρ2, σ0, setR_other, hσ_hi cwX1 (by decide)])
          (by simp (disch := decide) only [ρ2b, ρ2a, ρ2, σ0, setR_other, hσA]; omega)
          (by simp (disch := decide) only [ρ2b, ρ2a, ρ2, σ0, setR_other, setR_same]; omega)
          (by simp (disch := decide) only [ρ2b, ρ2a, ρ2, σ0, setR_other, setR_same, hσA]; omega)
        simp (disch := decide) only [ρ2b, ρ2a, ρ2, σ0, setR_other, setR_same, hσA] at hfl
        rw [show ρ2c = setR ρ2b cwX1 (flipBit a it) by simp [ρ2c, hfaEq]]
        exact hfl.mono (cb_c (by decide)))
    exact hif.mono (by
      have hd2 := cb_d (B := B) (c := 500) (d := 2) (d' := 3) (by decide)
      have hlin := Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B))
        (Nat.le_trans (cb_c (c' := 20) (by decide)) (cb_d (d' := 3) (by decide)))
      have hcc : Ex.cc (.mul (.reg cwW) (.reg cwX3)) ≤ 200 := by decide
      have hdd : Ex.dd (.mul (.reg cwW) (.reg cwX3)) = 2 := by decide
      have hmul := Nat.mul_le_mul_right ((B + 1) ^ 2) hcc
      rw [hdd]
      unfold cb at *; omega)
  have hclWA := clear_spec (w := encodeQuantumCircuit c) cwW ρ2c p
  have hclX3A := clear_spec (w := encodeQuantumCircuit c) cwX3 (setR ρ2c cwW 0) p
  let ρ3 := setR ρ2 cwX1 fa
  have h3Eq : setR (setR ρ2c cwW 0) cwX3 0 = ρ3 := by
    funext r
    by_cases h3 : r = cwX3; · subst h3; simp [setR_same, ρ3, ρ2, σ0, setR_other _ _ (show cwX3 ≠ cwX1 by decide), setR_other _ _ (show cwX3 ≠ cwWC by decide), setR_other _ _ (show cwX3 ≠ cwX4 by decide), setR_other _ _ (show cwX3 ≠ cwX5 by decide), hσ_hi cwX3 (by decide)]
    by_cases hW : r = cwW; · subst hW; simp [setR_other _ _ h3, setR_same, ρ3, ρ2, σ0, setR_other _ _ (show cwW ≠ cwX1 by decide), setR_other _ _ (show cwW ≠ cwWC by decide), setR_other _ _ (show cwW ≠ cwX4 by decide), setR_other _ _ (show cwW ≠ cwX5 by decide), hσ_hi cwW (by decide)]
    by_cases h1 : r = cwX1; · subst h1; simp [ρ3, ρ2c, setR_other _ _ h3, setR_other _ _ hW, setR_same]
    simp [ρ3, ρ2c, ρ2b, ρ2a, setR_other _ _ h3, setR_other _ _ hW, setR_other _ _ h1]
  rw [h3Eq] at hclX3A
  have hc3 : Clean ρ3 := hc2.setR cwX1 (by decide) _
  have hExB1 := cwExtractBit_spec (w := encodeQuantumCircuit c) B cwBIdx cwX4 cwW
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ρ3 p hc3
    (by simp (disch := decide) only [ρ3, ρ2, σ0, setR_other, hσ_hi cwW (by decide)])
    (by simp (disch := decide) only [ρ3, ρ2, setR_other, hQ0.2.1])
    (by simp (disch := decide) only [ρ3, ρ2, setR_other, hQ0.2.2.1])
    (by simp (disch := decide) only [ρ3, ρ2, setR_other, hQ0.2.2.2.1])
    (by simp (disch := decide) only [ρ3, ρ2, setR_other, hQ0.2.2.2.2])
    (by simp (disch := decide) only [ρ3, ρ2, σ0, setR_other, hσB]; omega)
    (by simp (disch := decide) only [ρ3, ρ2, setR_other, setR_same]; have : ic1 < Dcw c := Nat.lt_trans Nat.lt_two_pow_self h2ic1; omega)
  simp (disch := decide) only [ρ3, ρ2, σ0, setR_other, setR_same, hσB] at hExB1
  let sb1 := if b.testBit ic1 then 1 else 0
  let ρ3a := setR ρ3 cwW sb1
  have hc3a : Clean ρ3a := hc3.setR cwW (by decide) _
  have hExB2 := cwExtractBit_spec (w := encodeQuantumCircuit c) B cwBIdx cwWC cwX3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ρ3a p hc3a
    (by simp (disch := decide) only [ρ3a, ρ3, ρ2, σ0, setR_other, hσ_hi cwX3 (by decide)])
    (by simp (disch := decide) only [ρ3a, ρ3, ρ2, setR_other, hQ0.2.1])
    (by simp (disch := decide) only [ρ3a, ρ3, ρ2, setR_other, hQ0.2.2.1])
    (by simp (disch := decide) only [ρ3a, ρ3, ρ2, setR_other, hQ0.2.2.2.1])
    (by simp (disch := decide) only [ρ3a, ρ3, ρ2, setR_other, hQ0.2.2.2.2])
    (by simp (disch := decide) only [ρ3a, ρ3, ρ2, σ0, setR_other, hσB]; omega)
    (by simp (disch := decide) only [ρ3a, ρ3, ρ2, setR_other, setR_same]; have : ic2 < Dcw c := Nat.lt_trans Nat.lt_two_pow_self h2ic2; omega)
  simp (disch := decide) only [ρ3a, ρ3, ρ2, σ0, setR_other, setR_same, hσB] at hExB2
  let sb2 := if b.testBit ic2 then 1 else 0
  let ρ3b := setR ρ3a cwX3 sb2
  have hc3b : Clean ρ3b := hc3a.setR cwX3 (by decide) _
  let ρ3c := setR ρ3b cwX2 fb
  have hIfB : Runs (encodeQuantumCircuit c)
      (ifE (.mul (.reg cwW) (.reg cwX3)) (setE cwX2 (.reg cwBIdx)) (cwFlipBit cwBIdx cwX5 cwX2))
      ρ3b p ρ3c p (cb B 5200 3) [] := by
    have hif := ifE_spec (w := encodeQuantumCircuit c) B (.mul (.reg cwW) (.reg cwX3))
      (setE cwX2 (.reg cwBIdx)) (cwFlipBit cwBIdx cwX5 cwX2) ρ3b ρ3c p p
      (cb B 4600 3) [] (hc3b rCF (by decide)) hc3b.tz
      (fun u hu => by simp [Ex.regs] at hu; rcases hu with rfl | rfl <;> decide) (by simp [Ex.need])
      (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ3b, ρ3a, setR_other, setR_same, sb1, sb2]; split <;> split <;> omega)
      (fun hz => by
        simp (disch := decide) only [Ex.eval, ρ3b, ρ3a, setR_other, setR_same, sb1, sb2] at hz
        have hbt : (b.testBit ic1 && b.testBit ic2) = false := by
          cases h1 : b.testBit ic1 <;> cases h2 : b.testBit ic2 <;> simp [h1, h2] at hz ⊢
        have hfbEq : fb = b := by simp [fb, hbt]
        rw [show ρ3c = setR ρ3b cwX2 b by simp [ρ3c, hfbEq]]
        have hs := setE_to (w := encodeQuantumCircuit c) B cwX2 (by decide) (.reg cwBIdx) (by decide)
          ρ3b p hc3b (by simp (disch := decide) only [Ex.AllLe, ρ3b, ρ3a, ρ3, ρ2, σ0, setR_other, hσB]; omega)
          (by simp (disch := decide) only [ρ3b, ρ3a, ρ3, ρ2, σ0, setR_other, hσ_hi cwX2 (by decide)])
          b (by simp (disch := decide) only [Ex.eval, ρ3b, ρ3a, ρ3, ρ2, σ0, setR_other, hσB]) (by decide)
        exact hs.mono (Nat.le_trans (cb_c (by decide)) (cb_d (d' := 3) (by decide))))
      (fun hnz => by
        simp (disch := decide) only [Ex.eval, ρ3b, ρ3a, setR_other, setR_same, sb1, sb2] at hnz
        have hbt : (b.testBit ic1 && b.testBit ic2) = true := by
          cases h1 : b.testBit ic1 <;> cases h2 : b.testBit ic2 <;> simp [h1, h2] at hnz ⊢
        have hfbEq : fb = flipBit b it := by simp [fb, hbt]
        have hfl := cwFlipBit_spec (w := encodeQuantumCircuit c) B cwBIdx cwX5 cwX2
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          ρ3b p hc3b
          ⟨by simp (disch := decide) only [ρ3b, ρ3a, ρ3, ρ2, setR_other, hQ0.1],
           by simp (disch := decide) only [ρ3b, ρ3a, ρ3, ρ2, setR_other, hQ0.2.1],
           by simp (disch := decide) only [ρ3b, ρ3a, ρ3, ρ2, setR_other, hQ0.2.2.1],
           by simp (disch := decide) only [ρ3b, ρ3a, ρ3, ρ2, setR_other, hQ0.2.2.2.1],
           by simp (disch := decide) only [ρ3b, ρ3a, ρ3, ρ2, setR_other, hQ0.2.2.2.2]⟩
          (by simp (disch := decide) only [ρ3b, ρ3a, ρ3, ρ2, σ0, setR_other, hσ_hi cwX2 (by decide)])
          (by simp (disch := decide) only [ρ3b, ρ3a, ρ3, ρ2, σ0, setR_other, hσB]; omega)
          (by simp (disch := decide) only [ρ3b, ρ3a, ρ3, ρ2, σ0, setR_other, setR_same]; omega)
          (by simp (disch := decide) only [ρ3b, ρ3a, ρ3, ρ2, σ0, setR_other, setR_same, hσB]; omega)
        simp (disch := decide) only [ρ3b, ρ3a, ρ3, ρ2, σ0, setR_other, setR_same, hσB] at hfl
        rw [show ρ3c = setR ρ3b cwX2 (flipBit b it) by simp [ρ3c, hfbEq]]
        exact hfl.mono (cb_c (by decide)))
    exact hif.mono (by
      have hd2 := cb_d (B := B) (c := 500) (d := 2) (d' := 3) (by decide)
      have hlin := Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B))
        (Nat.le_trans (cb_c (c' := 20) (by decide)) (cb_d (d' := 3) (by decide)))
      have hcc : Ex.cc (.mul (.reg cwW) (.reg cwX3)) ≤ 200 := by decide
      have hdd : Ex.dd (.mul (.reg cwW) (.reg cwX3)) = 2 := by decide
      have hmul := Nat.mul_le_mul_right ((B + 1) ^ 2) hcc
      rw [hdd]
      unfold cb at *; omega)
  have hclWB := clear_spec (w := encodeQuantumCircuit c) cwW ρ3c p
  have hclX3B := clear_spec (w := encodeQuantumCircuit c) cwX3 (setR ρ3c cwW 0) p
  have hclX4 := clear_spec (w := encodeQuantumCircuit c) cwX4 (setR (setR ρ3c cwW 0) cwX3 0) p
  have hclWC2 := clear_spec (w := encodeQuantumCircuit c) cwWC (setR (setR (setR ρ3c cwW 0) cwX3 0) cwX4 0) p
  have hEndEq : setR (setR (setR (setR ρ3c cwW 0) cwX3 0) cwX4 0) cwWC 0 = setR (setR σ0 cwX1 fa) cwX2 fb := by
    funext r
    by_cases hWC : r = cwWC; · subst hWC; simp [setR_same, σ0, setR_other _ _ (show cwWC ≠ cwX2 by decide), setR_other _ _ (show cwWC ≠ cwX1 by decide), setR_other _ _ (show cwWC ≠ cwX5 by decide), hσ_hi cwWC (by decide)]
    by_cases h4 : r = cwX4; · subst h4; simp [setR_other _ _ hWC, setR_same, σ0, setR_other _ _ (show cwX4 ≠ cwX2 by decide), setR_other _ _ (show cwX4 ≠ cwX1 by decide), setR_other _ _ (show cwX4 ≠ cwX5 by decide), hσ_hi cwX4 (by decide)]
    by_cases h3 : r = cwX3; · subst h3; simp [setR_other _ _ hWC, setR_other _ _ h4, setR_same, σ0, setR_other _ _ (show cwX3 ≠ cwX2 by decide), setR_other _ _ (show cwX3 ≠ cwX1 by decide), setR_other _ _ (show cwX3 ≠ cwX5 by decide), hσ_hi cwX3 (by decide)]
    by_cases hW : r = cwW; · subst hW; simp [setR_other _ _ hWC, setR_other _ _ h4, setR_other _ _ h3, setR_same, σ0, setR_other _ _ (show cwW ≠ cwX2 by decide), setR_other _ _ (show cwW ≠ cwX1 by decide), setR_other _ _ (show cwW ≠ cwX5 by decide), hσ_hi cwW (by decide)]
    by_cases h2 : r = cwX2; · subst h2; simp [ρ3c, setR_other _ _ hWC, setR_other _ _ h4, setR_other _ _ h3, setR_other _ _ hW, setR_same]
    by_cases h1 : r = cwX1; · subst h1; simp [ρ3c, ρ3b, ρ3a, ρ3, setR_other _ _ hWC, setR_other _ _ h4, setR_other _ _ h3, setR_other _ _ hW, setR_other _ _ h2, setR_same]
    simp [ρ3c, ρ3b, ρ3a, ρ3, ρ2, setR_other _ _ hWC, setR_other _ _ h4, setR_other _ _ h3, setR_other _ _ hW, setR_other _ _ h2, setR_other _ _ h1]
  rw [hEndEq] at hclWC2
  have hEmit := cwEmitIntroToGate_spec c B t a b fa fb ht ha hb hfaD hfbD hB it
  have hTail := ((hExB1.seq (hExB2.seq (hIfB.seq (hclWB.seq (hclX3B.seq (hclX4.seq (hclWC2.seq hEmit))))))).mono (C' := cb B 20000 4) (by
    have hv1 : ρ3c cwW ≤ B := by simp (disch := decide) only [ρ3c, ρ3b, ρ3a, setR_other, setR_same, sb1]; split <;> omega
    have hv2 : setR ρ3c cwW 0 cwX3 ≤ B := by simp (disch := decide) only [ρ3c, ρ3b, setR_other, setR_same, sb2]; split <;> omega
    have hv3 : setR (setR ρ3c cwW 0) cwX3 0 cwX4 ≤ B := by simp (disch := decide) only [ρ3c, ρ3b, ρ3a, ρ3, ρ2, setR_other, setR_same]; have : ic1 < Dcw c := Nat.lt_trans Nat.lt_two_pow_self h2ic1; omega
    have hv4 : setR (setR (setR ρ3c cwW 0) cwX3 0) cwX4 0 cwWC ≤ B := by simp (disch := decide) only [ρ3c, ρ3b, ρ3a, ρ3, ρ2, setR_other, setR_same]; have : ic2 < Dcw c := Nat.lt_trans Nat.lt_two_pow_self h2ic2; omega
    have hlin := Nat.le_trans (cb_lin (B := B) 24 8 (Nat.le_refl B))
      (Nat.le_trans (cb_c (c' := 60) (by decide)) (cb_d (d' := 4) (by decide)))
    have hd2 := cb_d (B := B) (c := 2000) (d := 2) (d' := 4) (by decide)
    have hd5 := cb_d (B := B) (c := 5200) (d := 3) (d' := 4) (by decide)
    have hd9 := cb_d (B := B) (c := 9000) (d := 3) (d' := 4) (by decide)
    unfold cb at *; omega))
  exact ((hCnt1.seq (hclWC1.seq (hCnt2.seq (hclX3.seq (hExA1.seq (hExA2.seq (hIfA.seq (hclWA.seq (hclX3A.seq hTail))))))))).mono (by
    have hvWC1 : setR σ cwX4 ic1 cwWC ≤ B := by simp (disch := decide) only [σ, setR_other, setR_same]; have := c1.isLt; omega
    have hvX3 : setR ρ1 cwWC ic2 cwX3 ≤ B := by simp (disch := decide) only [ρ1, setR_other, setR_same]; have := c2.isLt; omega
    have hvWA : ρ2c cwW ≤ B := by simp (disch := decide) only [ρ2c, ρ2b, ρ2a, setR_other, setR_same, sa1]; split <;> omega
    have hvX3A : setR ρ2c cwW 0 cwX3 ≤ B := by simp (disch := decide) only [ρ2c, ρ2b, setR_other, setR_same, sa2]; split <;> omega
    have hlin := Nat.le_trans (cb_lin (B := B) 24 8 (Nat.le_refl B))
      (Nat.le_trans (cb_c (c' := 60) (by decide)) (cb_d (d' := 4) (by decide)))
    have hd2 := cb_d (B := B) (c := 2000) (d := 2) (d' := 4) (by decide)
    have hd5 := cb_d (B := B) (c := 5200) (d := 3) (d' := 4) (by decide)
    unfold cb at *; omega)).out (by simp)


private theorem workPred_of_gateTouches {n : Nat} (c : QuantumCircuit n) {t : Nat}
    (ht : t < Lcw c) {w : Fin (n + c.ancillas)}
    (hg : gateTouches w (c.gates[t]'(by unfold Lcw at ht; exact ht)) = true) :
    workPred c t w = true := by
  have hget : c.gates[t]? = some (c.gates[t]'(by unfold Lcw at ht; exact ht)) :=
    List.getElem?_eq_getElem (by unfold Lcw at ht; exact ht)
  simp [workPred, hget, hg]

theorem cwGateCell_spec {n : Nat} (c : QuantumCircuit n) (B t a b : Nat)
    (ht : t < Lcw c)
    (ha : a < 2 ^ (workFrontier c t).length) (hb : b < 2 ^ (workFrontier c t).length)
    (hB : 20 * (n + c.ancillas + Acw c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    let dW := 2 ^ (workFrontier c t).length
    let σ := CWCellBase c t dW dW a b
    let p := (encodeQuantumCircuit c).length
    Runs (encodeQuantumCircuit c) cwGateCell σ p σ p (cb B 350000 4)
      (E (Wcw c) (gateCellNG c t a b)) := by
  intro dW σ p
  have ht' : t < c.gates.length := by unfold Lcw at ht; exact ht
  have hget : c.gates[t]? = some (c.gates[t]'ht') := List.getElem?_eq_getElem ht'
  let g := c.gates[t]'ht'
  have hWleK : (workFrontier c t).length ≤ cutwidth c := workFrontier_le_cutwidth c ht
  have hdWleD : dW ≤ Dcw c := Nat.pow_le_pow_right (by decide) hWleK
  have haD : a < Dcw c := Nat.lt_of_lt_of_le ha hdWleD
  have hbD : b < Dcw c := Nat.lt_of_lt_of_le hb hdWleD
  have hDleA : Dcw c ≤ Acw c := cw_D_le_A c
  have hcσ : Clean σ := CWCellBase_clean c t dW dW a b
  have hσ_g : ∀ r : Rg, r.val < 20 → σ r = CWG c r := CWCellBase_g c t dW dW a b
  have hσ_hi : ∀ r : Rg, 48 ≤ r.val → σ r = 0 := CWCellBase_hi c t dW dW a b
  have hσT : σ cwT = t := by simp (disch := decide) only [σ, CWCellBase, CWStepBase, setR_other, setR_same]
  have hσA : σ cwAIdx = a := by simp (disch := decide) only [σ, CWCellBase, CWStepBase, setR_other, setR_same]
  have hσB : σ cwBIdx = b := by simp (disch := decide) only [σ, CWCellBase, CWStepBase, setR_other, setR_same]
  have hFetch := cwFetchGate_spec c B σ p hcσ
    ⟨hσ_hi rFL (by decide), hσ_hi rG1 (by decide), hσ_hi rG2 (by decide), hσ_hi rG3 (by decide)⟩
    ⟨hσ_hi cwQ1 (by decide), hσ_hi cwQ4 (by decide)⟩
    ⟨hσ_hi cwX1 (by decide), hσ_hi cwX2 (by decide), hσ_hi cwX3 (by decide), hσ_hi cwX4 (by decide)⟩
    (by omega) (by rw [hσT]; exact ht') (by omega)
  simp only [hσT] at hFetch
  let ρ1 := setR (setR (setR (setR σ cwX1 (cwGateTag g)) cwX2 (cwGateA1 g)) cwX3 (cwGateA2 g)) cwX4 (cwGateA3 g)
  have hMv1 := move_spec (w := encodeQuantumCircuit c) cwX1 cwW (by decide) ρ1 p
  let ρ2 := setR (setR ρ1 cwW (cwGateTag g)) cwX1 0
  have hMv1Eq : setR (setR ρ1 cwX1 0) cwW (ρ1 cwW + ρ1 cwX1) = ρ2 := by
    funext r
    by_cases h1 : r = cwX1; · subst h1; simp [ρ2, setR_other _ _ (show cwX1 ≠ cwW by decide), setR_same]
    by_cases hW : r = cwW; · subst hW; simp (disch := decide) only [ρ2, ρ1, setR_other, setR_same, hσ_hi cwW (by decide), Nat.zero_add]
    simp [ρ2, setR_other _ _ h1, setR_other _ _ hW]
  rw [hMv1Eq] at hMv1
  have hMv2 := move_spec (w := encodeQuantumCircuit c) cwX2 cwWC (by decide) ρ2 p
  let ρ3 := setR (setR ρ2 cwWC (cwGateA1 g)) cwX2 0
  have hMv2Eq : setR (setR ρ2 cwX2 0) cwWC (ρ2 cwWC + ρ2 cwX2) = ρ3 := by
    funext r
    by_cases h2 : r = cwX2; · subst h2; simp [ρ3, setR_other _ _ (show cwX2 ≠ cwWC by decide), setR_same]
    by_cases hWC : r = cwWC; · subst hWC; simp (disch := decide) only [ρ3, ρ2, ρ1, setR_other, setR_same, hσ_hi cwWC (by decide), Nat.zero_add]
    simp [ρ3, setR_other _ _ h2, setR_other _ _ hWC]
  rw [hMv2Eq] at hMv2
  have hc3 : Clean ρ3 :=
    (((((((hcσ.setR cwX1 (by decide) _).setR cwX2 (by decide) _).setR cwX3 (by decide) _).setR cwX4 (by decide) _).setR cwW (by decide) _).setR cwX1 (by decide) _).setR cwWC (by decide) _).setR cwX2 (by decide) _
  have hA3_lt : cwGateA3 g < n + c.ancillas := by
    cases g with
    | x tgt => exact tgt.isLt
    | cnot _ tgt _ => exact tgt.isLt
    | toffoli _ _ tgt _ _ => exact tgt.isLt
    | h tgt => exact tgt.isLt
  have hCnt := cwCountPred_spec c B true cwX4 cwX5 (by decide) (by decide) (by decide) (by decide)
    ρ3 p hc3
    (by simp (disch := decide) only [ρ3, ρ2, ρ1, setR_other, hσ_g rOQ (by decide), CWG_OQ])
    ⟨by simp (disch := decide) only [ρ3, ρ2, ρ1, setR_other, hσ_hi rFL (by decide)],
     by simp (disch := decide) only [ρ3, ρ2, ρ1, setR_other, hσ_hi rG1 (by decide)],
     by simp (disch := decide) only [ρ3, ρ2, ρ1, setR_other, hσ_hi rG2 (by decide)],
     by simp (disch := decide) only [ρ3, ρ2, ρ1, setR_other, hσ_hi rG3 (by decide)]⟩
    ⟨by simp (disch := decide) only [ρ3, ρ2, ρ1, setR_other, hσ_hi cwQ1 (by decide)],
     by simp (disch := decide) only [ρ3, ρ2, ρ1, setR_other, hσ_hi cwQ2 (by decide)],
     by simp (disch := decide) only [ρ3, ρ2, ρ1, setR_other, hσ_hi cwQ3 (by decide)],
     by simp (disch := decide) only [ρ3, ρ2, ρ1, setR_other, hσ_hi cwQ4 (by decide)],
     by simp (disch := decide) only [ρ3, ρ2, ρ1, setR_other, hσ_hi cwQ5 (by decide)]⟩
    ⟨by simp (disch := decide) only [ρ3, ρ2, setR_other, setR_same],
     by simp (disch := decide) only [ρ3, setR_same]⟩
    (by simp (disch := decide) only [ρ3, ρ2, ρ1, setR_other, hσ_hi cwX5 (by decide)])
    rfl
    (by simp (disch := decide) only [ρ3, ρ2, ρ1, setR_other, setR_same]; exact Nat.le_of_lt hA3_lt)
    (by simp (disch := decide) only [ρ3, ρ2, ρ1, setR_other, hσT]; omega)
  simp (disch := decide) only [ρ3, ρ2, ρ1, setR_other, setR_same, hσT, ↓reduceIte] at hCnt
  let it := (((List.finRange (n + c.ancillas)).take (cwGateA3 g)).filter (workPred c t)).length
  have hclX4 := clear_spec (w := encodeQuantumCircuit c) cwX4 (setR ρ3 cwX5 it) p
  let ρ4 := setR (setR (setR (setR σ cwX5 it) cwW (cwGateTag g)) cwWC (cwGateA1 g)) cwX3 (cwGateA2 g)
  have h4Eq : setR (setR ρ3 cwX5 it) cwX4 0 = ρ4 := by
    funext r
    by_cases h4 : r = cwX4; · subst h4; simp [setR_same, ρ4, setR_other _ _ (show cwX4 ≠ cwX3 by decide), setR_other _ _ (show cwX4 ≠ cwWC by decide), setR_other _ _ (show cwX4 ≠ cwW by decide), setR_other _ _ (show cwX4 ≠ cwX5 by decide), hσ_hi cwX4 (by decide)]
    by_cases h5 : r = cwX5; · subst h5; simp [ρ4, setR_other _ _ h4, setR_same, setR_other _ _ (show cwX5 ≠ cwX3 by decide), setR_other _ _ (show cwX5 ≠ cwWC by decide), setR_other _ _ (show cwX5 ≠ cwW by decide)]
    by_cases h2 : r = cwX2; · subst h2; simp [ρ4, ρ3, setR_other _ _ h4, setR_other _ _ h5, setR_same, setR_other _ _ (show cwX2 ≠ cwX3 by decide), setR_other _ _ (show cwX2 ≠ cwWC by decide), setR_other _ _ (show cwX2 ≠ cwW by decide), hσ_hi cwX2 (by decide)]
    by_cases hWC : r = cwWC; · subst hWC; simp [ρ4, ρ3, setR_other _ _ h4, setR_other _ _ h5, setR_other _ _ h2, setR_same, setR_other _ _ (show cwWC ≠ cwX3 by decide)]
    by_cases h1 : r = cwX1; · subst h1; simp [ρ4, ρ3, ρ2, setR_other _ _ h4, setR_other _ _ h5, setR_other _ _ h2, setR_other _ _ hWC, setR_same, setR_other _ _ (show cwX1 ≠ cwX3 by decide), setR_other _ _ (show cwX1 ≠ cwW by decide), hσ_hi cwX1 (by decide)]
    by_cases hW : r = cwW; · subst hW; simp [ρ4, ρ3, ρ2, setR_other _ _ h4, setR_other _ _ h5, setR_other _ _ h2, setR_other _ _ hWC, setR_other _ _ h1, setR_same, setR_other _ _ (show cwW ≠ cwX3 by decide)]
    by_cases h3 : r = cwX3; · subst h3; simp [ρ4, ρ3, ρ2, ρ1, setR_other _ _ h4, setR_other _ _ h5, setR_other _ _ h2, setR_other _ _ hWC, setR_other _ _ h1, setR_other _ _ hW, setR_same]
    simp [ρ4, ρ3, ρ2, ρ1, setR_other _ _ h4, setR_other _ _ h5, setR_other _ _ h2, setR_other _ _ hWC, setR_other _ _ h1, setR_other _ _ hW, setR_other _ _ h3]
  rw [h4Eq] at hclX4
  have hDec1 : Runs (encodeQuantumCircuit c) (.dec cwW) ρ4 p (setR ρ4 cwW (cwGateTag g - 1)) p 2 [] := by
    refine ⟨2, Nat.le_refl _, ?_⟩
    have := Exec.dec (w := encodeQuantumCircuit c) (r := cwW) (ρ := ρ4) (p := p)
    simpa (disch := decide) only [ρ4, setR_other, setR_same] using this
  let ρ5 := setR ρ4 cwW (cwGateTag g - 1)
  have hc5 : Clean ρ5 :=
    ((((hcσ.setR cwX5 (by decide) _).setR cwW (by decide) _).setR cwWC (by decide) _).setR cwX3 (by decide) _).setR cwW (by decide) _
  let σX5 := setR σ cwX5 it
  have hDispatch : Runs (encodeQuantumCircuit c)
      (ifE (.reg cwW)
        (.seq (cwFlipBit cwAIdx cwX5 cwX1) (.seq (cwFlipBit cwBIdx cwX5 cwX2) cwEmitIntroToGate))
        (.seq (.dec cwW)
          (ifE (.reg cwW) cwGateCNOT
            (.seq (.dec cwW)
              (ifE (.reg cwW) cwGateToff
                (.seq (.dec cwW) (.seq cwGateH1 (.seq cwGateH2 cwGateH3))))))))
      ρ5 p σX5 p (cb B 320000 4) (E (Wcw c) (gateCellNG c t a b)) := by
    have htagLe : cwGateTag g - 1 ≤ B := by
      cases g <;> simp [cwGateTag] <;> omega
    have hif1 := ifE_spec (w := encodeQuantumCircuit c) B (.reg cwW)
      (.seq (cwFlipBit cwAIdx cwX5 cwX1) (.seq (cwFlipBit cwBIdx cwX5 cwX2) cwEmitIntroToGate))
      (.seq (.dec cwW) (ifE (.reg cwW) cwGateCNOT
        (.seq (.dec cwW) (ifE (.reg cwW) cwGateToff
          (.seq (.dec cwW) (.seq cwGateH1 (.seq cwGateH2 cwGateH3)))))))
      ρ5 σX5 p p (cb B 310000 4) (E (Wcw c) (gateCellNG c t a b))
      (hc5 rCF (by decide)) hc5.tz
      (fun u hu => by simp [Ex.regs] at hu; subst hu; decide) (by simp [Ex.need])
      (by simp (disch := decide) only [Ex.AllLe, ρ5, setR_same]; exact htagLe)
      (fun hz1 => by
        simp only [Ex.eval, ρ5, setR_same] at hz1
        cases hg : g with
        | cnot _ _ _ => simp [hg, cwGateTag] at hz1
        | toffoli _ _ _ _ _ => simp [hg, cwGateTag] at hz1
        | h _ => simp [hg, cwGateTag] at hz1
        | x tgt =>
          have htW : workPred c t tgt = true := workPred_of_gateTouches c ht (by change CutwidthCore.gateTouches tgt g = true; rw [hg]; simp [CutwidthCore.gateTouches])
          have hitEq : it = idxOf (workFrontier c t) tgt := by
            simpa [it, hg, cwGateA3, workFrontier] using finRange_take_filter_length_eq_idxOf (workPred c t) tgt htW
          have hit_lt : it < (workFrontier c t).length := by
            rw [hitEq]; exact idxOf_lt_length (List.mem_filter.mpr ⟨List.mem_finRange tgt, htW⟩)
          have h2it : 2 ^ it < Dcw c := Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) hit_lt) hdWleD
          have hρ5Eq : ρ5 = σX5 := by
            funext r
            by_cases hW : r = cwW; · subst hW; simp [ρ5, σX5, hg, cwGateTag, setR_same, setR_other _ _ (show cwW ≠ cwX5 by decide), hσ_hi cwW (by decide)]
            by_cases h3 : r = cwX3; · subst h3; simp [ρ5, ρ4, σX5, hg, cwGateA2, setR_other _ _ hW, setR_same, setR_other _ _ (show cwX3 ≠ cwX5 by decide), hσ_hi cwX3 (by decide)]
            by_cases hWC : r = cwWC; · subst hWC; simp [ρ5, ρ4, σX5, hg, cwGateA1, setR_other _ _ hW, setR_other _ _ h3, setR_same, setR_other _ _ (show cwWC ≠ cwX5 by decide), hσ_hi cwWC (by decide)]
            simp [ρ5, ρ4, σX5, setR_other _ _ hW, setR_other _ _ h3, setR_other _ _ hWC]
          rw [hρ5Eq]
          have hcX5 : Clean σX5 := hcσ.setR cwX5 (by decide) _
          have hflA := cwFlipBit_spec (w := encodeQuantumCircuit c) B cwAIdx cwX5 cwX1
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            σX5 p hcX5
            ⟨by simp (disch := decide) only [σX5, setR_other, hσ_hi cwQ1 (by decide)],
             by simp (disch := decide) only [σX5, setR_other, hσ_hi cwQ2 (by decide)],
             by simp (disch := decide) only [σX5, setR_other, hσ_hi cwQ3 (by decide)],
             by simp (disch := decide) only [σX5, setR_other, hσ_hi cwQ4 (by decide)],
             by simp (disch := decide) only [σX5, setR_other, hσ_hi cwQ5 (by decide)]⟩
            (by simp (disch := decide) only [σX5, setR_other, hσ_hi cwX1 (by decide)])
            (by simp (disch := decide) only [σX5, setR_other, hσA]; omega)
            (by simp only [σX5, setR_same]; omega)
            (by simp (disch := decide) only [σX5, setR_other, setR_same, hσA]; omega)
          simp (disch := decide) only [σX5, setR_other, setR_same, hσA] at hflA
          let σX5a := setR σX5 cwX1 (flipBit a it)
          have hflB := cwFlipBit_spec (w := encodeQuantumCircuit c) B cwBIdx cwX5 cwX2
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            σX5a p (hcX5.setR cwX1 (by decide) _)
            ⟨by simp (disch := decide) only [σX5a, σX5, setR_other, hσ_hi cwQ1 (by decide)],
             by simp (disch := decide) only [σX5a, σX5, setR_other, hσ_hi cwQ2 (by decide)],
             by simp (disch := decide) only [σX5a, σX5, setR_other, hσ_hi cwQ3 (by decide)],
             by simp (disch := decide) only [σX5a, σX5, setR_other, hσ_hi cwQ4 (by decide)],
             by simp (disch := decide) only [σX5a, σX5, setR_other, hσ_hi cwQ5 (by decide)]⟩
            (by simp (disch := decide) only [σX5a, σX5, setR_other, hσ_hi cwX2 (by decide)])
            (by simp (disch := decide) only [σX5a, σX5, setR_other, hσB]; omega)
            (by simp (disch := decide) only [σX5a, σX5, setR_other, setR_same]; omega)
            (by simp (disch := decide) only [σX5a, σX5, setR_other, setR_same, hσB]; omega)
          simp (disch := decide) only [σX5a, σX5, setR_other, setR_same, hσB] at hflB
          have hEmit := cwEmitIntroToGate_spec c B t a b (flipBit a it) (flipBit b it) ht ha hb
            (Nat.lt_of_lt_of_le (flipBit_lt ha hit_lt) hdWleD)
            (Nat.lt_of_lt_of_le (flipBit_lt hb hit_lt) hdWleD) hB it
          have hGateEq : gateCellNG c t a b =
              copyRegG (Bcw c) (introBase c t + cellOff c (flipBit a it) (flipBit b it)) (gateBase c t + cellOff c a b) := by
            simp [gateCellNG, hget, show c.gates[t]'ht' = .x tgt from hg, hitEq]
          rw [hGateEq]
          exact ((hflA.seq (hflB.seq hEmit)).mono (by
            have hd1 := cb_d (B := B) (c := 4500) (d := 3) (d' := 4) (by decide)
            have hd2 := cb_d (B := B) (c := 9000) (d := 3) (d' := 4) (by decide)
            unfold cb at *; omega)).out (by simp))
      (fun hnz1 => by
        simp only [Ex.eval, ρ5, setR_same] at hnz1
        have hDec2 : Runs (encodeQuantumCircuit c) (.dec cwW) ρ5 p (setR ρ5 cwW (cwGateTag g - 2)) p 2 [] := by
          refine ⟨2, Nat.le_refl _, ?_⟩
          have := Exec.dec (w := encodeQuantumCircuit c) (r := cwW) (ρ := ρ5) (p := p)
          simpa (disch := decide) only [ρ5, setR_same, Nat.sub_sub] using this
        let ρ6 := setR ρ5 cwW (cwGateTag g - 2)
        have hc6 : Clean ρ6 := hc5.setR cwW (by decide) _
        have hif2 := ifE_spec (w := encodeQuantumCircuit c) B (.reg cwW)
          cwGateCNOT
          (.seq (.dec cwW) (ifE (.reg cwW) cwGateToff
            (.seq (.dec cwW) (.seq cwGateH1 (.seq cwGateH2 cwGateH3)))))
          ρ6 σX5 p p (cb B 300000 4) (E (Wcw c) (gateCellNG c t a b))
          (hc6 rCF (by decide)) hc6.tz
          (fun u hu => by simp [Ex.regs] at hu; subst hu; decide) (by simp [Ex.need])
          (by simp (disch := decide) only [Ex.AllLe, ρ6, setR_same]; omega)
          (fun hz2 => by
            simp only [Ex.eval, ρ6, setR_same] at hz2
            cases hg : g with
            | x _ => simp [hg, cwGateTag] at hnz1
            | toffoli _ _ _ _ _ => simp [hg, cwGateTag] at hz2
            | h _ => simp [hg, cwGateTag] at hz2
            | cnot ctrl tgt _ =>
              have htW : workPred c t tgt = true := workPred_of_gateTouches c ht (by change CutwidthCore.gateTouches _ g = true; rw [hg]; simp [CutwidthCore.gateTouches])
              have hcW : workPred c t ctrl = true := workPred_of_gateTouches c ht (by change CutwidthCore.gateTouches _ g = true; rw [hg]; simp [CutwidthCore.gateTouches])
              have hitEq : it = idxOf (workFrontier c t) tgt := by
                simpa [it, hg, cwGateA3, workFrontier] using finRange_take_filter_length_eq_idxOf (workPred c t) tgt htW
              have hit_lt : it < (workFrontier c t).length := by
                rw [hitEq]; exact idxOf_lt_length (List.mem_filter.mpr ⟨List.mem_finRange tgt, htW⟩)
              have hρ6Eq : ρ6 = setR σX5 cwWC ctrl.val := by
                funext r
                by_cases hW : r = cwW; · subst hW; simp [ρ6, σX5, hg, cwGateTag, setR_same, setR_other _ _ (show cwW ≠ cwWC by decide), setR_other _ _ (show cwW ≠ cwX5 by decide), hσ_hi cwW (by decide)]
                by_cases h3 : r = cwX3; · subst h3; simp [ρ6, ρ5, ρ4, σX5, hg, cwGateA2, setR_other _ _ hW, setR_same, setR_other _ _ (show cwX3 ≠ cwWC by decide), setR_other _ _ (show cwX3 ≠ cwX5 by decide), hσ_hi cwX3 (by decide)]
                by_cases hWC : r = cwWC; · subst hWC; simp [ρ6, ρ5, ρ4, σX5, hg, cwGateA1, setR_other _ _ hW, setR_other _ _ h3, setR_same]
                simp [ρ6, ρ5, ρ4, σX5, setR_other _ _ hW, setR_other _ _ h3, setR_other _ _ hWC]
              rw [hρ6Eq]
              have hCN := cwGateCNOT_spec c B t a b it ctrl ht ha hb hit_lt hcW hB
              have hGateEq : gateCellNG c t a b =
                  copyRegG (Bcw c) (introBase c t + cellOff c
                    (if a.testBit (idxOf (workFrontier c t) ctrl) then flipBit a it else a)
                    (if b.testBit (idxOf (workFrontier c t) ctrl) then flipBit b it else b))
                    (gateBase c t + cellOff c a b) := by
                simp [gateCellNG, hget, show c.gates[t]'ht' = .cnot ctrl tgt _ from hg, hitEq]
              rw [hGateEq]
              exact hCN.mono (cb_c (by decide)))
          (fun hnz2 => by
            simp only [Ex.eval, ρ6, setR_same] at hnz2
            have hDec3 : Runs (encodeQuantumCircuit c) (.dec cwW) ρ6 p (setR ρ6 cwW (cwGateTag g - 3)) p 2 [] := by
              refine ⟨2, Nat.le_refl _, ?_⟩
              have := Exec.dec (w := encodeQuantumCircuit c) (r := cwW) (ρ := ρ6) (p := p)
              simpa (disch := decide) only [ρ6, setR_same, Nat.sub_sub] using this
            let ρ7 := setR ρ6 cwW (cwGateTag g - 3)
            have hc7 : Clean ρ7 := hc6.setR cwW (by decide) _
            have hif3 := ifE_spec (w := encodeQuantumCircuit c) B (.reg cwW)
              cwGateToff
              (.seq (.dec cwW) (.seq cwGateH1 (.seq cwGateH2 cwGateH3)))
              ρ7 σX5 p p (cb B 290000 4) (E (Wcw c) (gateCellNG c t a b))
              (hc7 rCF (by decide)) hc7.tz
              (fun u hu => by simp [Ex.regs] at hu; subst hu; decide) (by simp [Ex.need])
              (by simp (disch := decide) only [Ex.AllLe, ρ7, setR_same]; omega)
              (fun hz3 => by
                simp only [Ex.eval, ρ7, setR_same] at hz3
                cases hg : g with
                | x _ => simp [hg, cwGateTag] at hnz1
                | cnot _ _ _ => simp [hg, cwGateTag] at hnz2
                | h _ => simp [hg, cwGateTag] at hz3
                | toffoli c1 c2 tgt _ _ =>
                  have htW : workPred c t tgt = true := workPred_of_gateTouches c ht (by change CutwidthCore.gateTouches _ g = true; rw [hg]; simp [CutwidthCore.gateTouches])
                  have hc1W : workPred c t c1 = true := workPred_of_gateTouches c ht (by change CutwidthCore.gateTouches _ g = true; rw [hg]; simp [CutwidthCore.gateTouches])
                  have hc2W : workPred c t c2 = true := workPred_of_gateTouches c ht (by change CutwidthCore.gateTouches _ g = true; rw [hg]; simp [CutwidthCore.gateTouches])
                  have hitEq : it = idxOf (workFrontier c t) tgt := by
                    simpa [it, hg, cwGateA3, workFrontier] using finRange_take_filter_length_eq_idxOf (workPred c t) tgt htW
                  have hit_lt : it < (workFrontier c t).length := by
                    rw [hitEq]; exact idxOf_lt_length (List.mem_filter.mpr ⟨List.mem_finRange tgt, htW⟩)
                  have hρ7Eq : ρ7 = setR (setR σX5 cwWC c1.val) cwX3 c2.val := by
                    funext r
                    by_cases hW : r = cwW; · subst hW; simp [ρ7, σX5, hg, cwGateTag, setR_same, setR_other _ _ (show cwW ≠ cwX3 by decide), setR_other _ _ (show cwW ≠ cwWC by decide), setR_other _ _ (show cwW ≠ cwX5 by decide), hσ_hi cwW (by decide)]
                    by_cases h3 : r = cwX3; · subst h3; simp [ρ7, ρ6, ρ5, ρ4, σX5, hg, cwGateA2, setR_other _ _ hW, setR_same]
                    by_cases hWC : r = cwWC; · subst hWC; simp [ρ7, ρ6, ρ5, ρ4, σX5, hg, cwGateA1, setR_other _ _ hW, setR_other _ _ h3, setR_same]
                    simp [ρ7, ρ6, ρ5, ρ4, σX5, setR_other _ _ hW, setR_other _ _ h3, setR_other _ _ hWC]
                  rw [hρ7Eq]
                  have hTf := cwGateToff_spec c B t a b it c1 c2 ht ha hb hit_lt hc1W hc2W hB
                  have hGateEq : gateCellNG c t a b =
                      copyRegG (Bcw c) (introBase c t + cellOff c
                        (if a.testBit (idxOf (workFrontier c t) c1) && a.testBit (idxOf (workFrontier c t) c2) then flipBit a it else a)
                        (if b.testBit (idxOf (workFrontier c t) c1) && b.testBit (idxOf (workFrontier c t) c2) then flipBit b it else b))
                        (gateBase c t + cellOff c a b) := by
                    simp [gateCellNG, hget, show c.gates[t]'ht' = .toffoli c1 c2 tgt _ _ from hg, hitEq]
                  rw [hGateEq]
                  exact hTf.mono (cb_c (by decide)))
              (fun hnz3 => by
                simp only [Ex.eval, ρ7, setR_same] at hnz3
                cases hg : g with
                | x _ => simp [hg, cwGateTag] at hnz1
                | cnot _ _ _ => simp [hg, cwGateTag] at hnz2
                | toffoli _ _ _ _ _ => simp [hg, cwGateTag] at hnz3
                | h tgt =>
                  have htW : workPred c t tgt = true := workPred_of_gateTouches c ht (by change CutwidthCore.gateTouches tgt g = true; rw [hg]; simp [CutwidthCore.gateTouches])
                  have hitEq : it = idxOf (workFrontier c t) tgt := by
                    simpa [it, hg, cwGateA3, workFrontier] using finRange_take_filter_length_eq_idxOf (workPred c t) tgt htW
                  have hit_lt : it < (workFrontier c t).length := by
                    rw [hitEq]; exact idxOf_lt_length (List.mem_filter.mpr ⟨List.mem_finRange tgt, htW⟩)
                  have hDec4 : Runs (encodeQuantumCircuit c) (.dec cwW) ρ7 p σX5 p 2 [] := by
                    refine ⟨2, Nat.le_refl _, ?_⟩
                    have hEq : setR ρ7 cwW (ρ7 cwW - 1) = σX5 := by
                      funext r
                      by_cases hW : r = cwW; · subst hW; simp [ρ7, σX5, hg, cwGateTag, setR_same, setR_other _ _ (show cwW ≠ cwX5 by decide), hσ_hi cwW (by decide)]
                      by_cases h3 : r = cwX3; · subst h3; simp [ρ7, ρ6, ρ5, ρ4, σX5, hg, cwGateA2, setR_other _ _ hW, setR_same, setR_other _ _ (show cwX3 ≠ cwX5 by decide), hσ_hi cwX3 (by decide)]
                      by_cases hWC : r = cwWC; · subst hWC; simp [ρ7, ρ6, ρ5, ρ4, σX5, hg, cwGateA1, setR_other _ _ hW, setR_other _ _ h3, setR_same, setR_other _ _ (show cwWC ≠ cwX5 by decide), hσ_hi cwWC (by decide)]
                      simp [ρ7, ρ6, ρ5, ρ4, σX5, setR_other _ _ hW, setR_other _ _ h3, setR_other _ _ hWC]
                    rw [← hEq]; exact Exec.dec cwW ρ7 p
                  have hH1 := cwGateH1_spec c B t a b it ht ha hb hit_lt hB
                  have hH2 := cwGateH2_spec c B t a b it ht ha hb hit_lt hB
                  have hH3 := cwGateH3_spec c B t a b it ht ha hb hit_lt hB
                  have hGateEq : gateCellNG c t a b =
                      let a0 := setBitVal a it false
                      let a1 := setBitVal a it true
                      let b0 := setBitVal b it false
                      let b1 := setBitVal b it true
                      let scr := gateScr c t + (a * Dcw c + b) * GSCRcw c
                      let tmp2 := scr + Bcw c + Ccw c
                      addSubG (Bcw c) (b.testBit it) (introBase c t + cellOff c a0 b0) (introBase c t + cellOff c a0 b1) scr (scr + Bcw c) ++
                      addSubG (Bcw c) (a.testBit it) scr (introBase c t + cellOff c a1 b0) tmp2 (tmp2 + Bcw c) ++
                      addSubG (Bcw c) (a.testBit it != b.testBit it) tmp2 (introBase c t + cellOff c a1 b1) (gateBase c t + cellOff c a b) (tmp2 + Bcw c + Ccw c) := by
                    simp [gateCellNG, hget, show c.gates[t]'ht' = .h tgt from hg, hitEq]
                  rw [hGateEq]
                  exact ((hDec4.seq (hH1.seq (hH2.seq hH3))).mono (by
                    have hd := cb_d (B := B) (c := 95000) (d := 3) (d' := 4) (by decide)
                    have h1 := Nat.le_trans (cb_lin (B := B) 0 2 (Nat.le_refl B))
                      (Nat.le_trans (cb_c (c' := 10) (by decide)) (cb_d (d' := 4) (by decide)))
                    unfold cb at *; omega)).out (by simp [E_append, List.append_assoc]))
            exact ((hDec3.seq hif3).mono (by
              have hd := cb_d (B := B) (c := 100) (d := 1) (d' := 4) (by decide)
              have hlin := Nat.le_trans (cb_lin (B := B) 6 8 (Nat.le_refl B))
                (Nat.le_trans (cb_c (c' := 20) (by decide)) (cb_d (d' := 4) (by decide)))
              simp only [Ex.cc, Ex.dd]; unfold cb at *; omega)).out (by simp))
        exact ((hDec2.seq hif2).mono (by
          have hd := cb_d (B := B) (c := 100) (d := 1) (d' := 4) (by decide)
          have hlin := Nat.le_trans (cb_lin (B := B) 6 8 (Nat.le_refl B))
            (Nat.le_trans (cb_c (c' := 20) (by decide)) (cb_d (d' := 4) (by decide)))
          simp only [Ex.cc, Ex.dd]; unfold cb at *; omega)).out (by simp))
    exact hif1.mono (by
      have hd := cb_d (B := B) (c := 100) (d := 1) (d' := 4) (by decide)
      have hlin := Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B))
        (Nat.le_trans (cb_c (c' := 20) (by decide)) (cb_d (d' := 4) (by decide)))
      simp only [Ex.cc, Ex.dd]; unfold cb at *; omega)
  have hclX5 := clear_spec (w := encodeQuantumCircuit c) cwX5 σX5 p
  have hEndEq : setR σX5 cwX5 0 = σ := by
    funext r; by_cases h5 : r = cwX5
    · subst h5; simp [setR_same, hσ_hi cwX5 (by decide)]
    · simp [σX5, setR_other _ _ h5]
  rw [hEndEq] at hclX5
  have hTail := ((hDispatch.seq hclX5).mono (C' := cb B 325000 4) (by
    have hvit : σX5 cwX5 ≤ B := by
      simp only [σX5, setR_same, it]
      have : (((List.finRange (n + c.ancillas)).take (cwGateA3 g)).filter (workPred c t)).length ≤ n + c.ancillas :=
        Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_take, List.length_finRange]; omega)
      omega
    have hlin := Nat.le_trans (cb_lin (B := B) 6 2 (Nat.le_refl B))
      (Nat.le_trans (cb_c (c' := 20) (by decide)) (cb_d (d' := 4) (by decide)))
    unfold cb at *; omega))
  exact ((hFetch.seq (hMv1.seq (hMv2.seq (hCnt.seq (hclX4.seq (hDec1.seq hTail)))))).mono (by
    have hv1 : ρ1 cwX1 ≤ B := by simp (disch := decide) only [ρ1, setR_other, setR_same]; cases g <;> simp [cwGateTag] <;> omega
    have hv2 : ρ2 cwX2 ≤ B := by
      simp (disch := decide) only [ρ2, ρ1, setR_other, setR_same]
      cases g with
      | x _ => simp [cwGateA1]
      | cnot ctrl _ _ => simp [cwGateA1]; have := ctrl.isLt; omega
      | toffoli c1 _ _ _ _ => simp [cwGateA1]; have := c1.isLt; omega
      | h _ => simp [cwGateA1]
    have hv4 : setR ρ3 cwX5 it cwX4 ≤ B := by simp (disch := decide) only [ρ3, ρ2, ρ1, setR_other, setR_same]; omega
    have hlin := Nat.le_trans (cb_lin (B := B) 18 8 (Nat.le_refl B))
      (Nat.le_trans (cb_c (c' := 40) (by decide)) (cb_d (d' := 4) (by decide)))
    have hd3 := cb_d (B := B) (c := 4000) (d := 3) (d' := 4) (by decide)
    unfold cb at *; omega)).out (by simp)

theorem cwGateStage_spec {n : Nat} (c : QuantumCircuit n) (B t : Nat) (ht : t < Lcw c)
    (hB : 20 * (n + c.ancillas + Acw c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    let dW := 2 ^ (workFrontier c t).length
    let σ := CWStepBase c t dW
    let p := (encodeQuantumCircuit c).length
    Runs (encodeQuantumCircuit c) cwGateStage σ p σ p (cb B 360000 6)
      (E (Wcw c) (gateStageNG c t)) := by
  intro dW σ p
  have hWleK : (workFrontier c t).length ≤ cutwidth c := workFrontier_le_cutwidth c ht
  have hdWleD : dW ≤ Dcw c := Nat.pow_le_pow_right (by decide) hWleK
  have hDleA : Dcw c ≤ Acw c := cw_D_le_A c
  have hOuter := loopE_spec (w := encodeQuantumCircuit c) B cwAIdx cwAC (by decide) (by decide) (by decide)
    (.reg cwDW) (by decide) (loopE cwBIdx cwBC (.reg cwDW) cwGateCell)
    σ p (CWStepBase_clean c t dW)
    (by simp (disch := decide) only [σ, CWStepBase, setR_other, CWG_hi c cwAIdx (by decide)])
    (by simp (disch := decide) only [σ, CWStepBase, setR_other, CWG_hi c cwAC (by decide)])
    (by simp [Ex.AllLe, σ, CWStepBase, setR_same]; omega)
    355000 5 (by decide)
    (fun a => E (Wcw c) ((List.range dW).flatMap fun b => gateCellNG c t a b))
    (fun a ha => by
      simp only [Ex.eval, σ, CWStepBase, setR_same] at ha
      let ρa := setR (setR σ cwAIdx a) cwAC (dW - a)
      have hInner := loopE_spec (w := encodeQuantumCircuit c) B cwBIdx cwBC (by decide) (by decide) (by decide)
        (.reg cwDW) (by decide) cwGateCell ρa p
        (((CWStepBase_clean c t dW).setR _ (by decide) _).setR _ (by decide) _)
        (by simp (disch := decide) only [ρa, σ, CWStepBase, setR_other, CWG_hi c cwBIdx (by decide)])
        (by simp (disch := decide) only [ρa, σ, CWStepBase, setR_other, CWG_hi c cwBC (by decide)])
        (by simp (disch := decide) only [Ex.AllLe, ρa, σ, CWStepBase, setR_other, setR_same]; omega)
        350000 4 (by decide)
        (fun b => E (Wcw c) (gateCellNG c t a b))
        (fun b hb => by
          simp (disch := decide) only [Ex.eval, ρa, σ, CWStepBase, setR_other, setR_same] at hb
          exact cwGateCell_spec c B t a b ht ha hb hB)
      simp (disch := decide) only [Ex.eval, ρa, σ, CWStepBase, setR_other, setR_same] at hInner
      exact (hInner.mono (cb_c (by decide))).out (by simp [E_flatMap]))
  simp only [Ex.eval, σ, CWStepBase, setR_same] at hOuter
  exact (hOuter.mono (cb_c (by decide))).out (by simp [gateStageNG, dW, E_flatMap])


/-! #### Trace-stage emitter: cwTraceIter, cwTraceCell, cwTraceStage -/

private def eTraceScrCell : Ex NR :=
  .add eTraceScr (.mul (.add (.mul (.reg cwAIdx) (.reg cwD)) (.reg cwBIdx)) (.reg cwTSCR))

private theorem eTraceScrCell_good : Good eTraceScrCell := by decide

private def cwTraceIter : Stmt NR :=
  .seq (cwProjBits true cwW)
    (ifE (cwDiff cwX5 cwAIdx)
      -- projBits S' W a == a'
      (.seq (clear cwX5)
        (.seq (cwReplaceBits cwW cwBIdx)
          (.seq (setE cwX1 eTraceScrCell)
            (.seq (setE cwX2 (.add (.reg cwX1) (.mul (.reg cwW) (.reg cwB))))
              (.seq (setE cwX3 (.add eGateBase (eCellOff cwW cwX5)))
                (.seq (clear cwX5)
                  (.seq (setE cwX4 (.add (.reg cwX2) (.reg cwB)))
                    (.seq (setE cwX5 (.add (.add (.reg cwX1) (.mul (.add (.reg cwD) (.const 1)) (.reg cwB)))
                                           (.mul (.reg cwW) (.reg cwC))))
                      (.seq (clear cwX1)
                        (.seq (cwEmitAddSub cwQ1 cwX2 cwX3 cwX4 cwX5)
                          (.seq (clear cwX2) (.seq (clear cwX3) (.seq (clear cwX4) (clear cwX5))))))))))))))
      -- projBits S' W a != a'
      (.seq (clear cwX5)
        (.seq (setE cwX1 eTraceScrCell)
          (.seq (setE cwX2 (.add (.reg cwX1) (.mul (.reg cwW) (.reg cwB))))
            (.seq (setE cwX3 (.add (.reg cwX2) (.reg cwB)))
              (.seq (clear cwX1)
                (.seq (cwEmitCopyReg cwX2 cwX3)
                  (.seq (clear cwX2) (clear cwX3)))))))))

/-- Emit traceCellNG c t a' b' with cwT=t, cwTB=tabBase c t, cwDW=dW, cwAIdx=a', cwBIdx=b'. -/
def cwTraceCell : Stmt NR :=
  .seq (loopE cwW cwWC (.reg cwDW) cwTraceIter)
    (.seq (setE cwX1 eTraceScrCell)
      (.seq (setE cwX2 (.add (.reg cwX1) (.mul (.reg cwDW) (.reg cwB))))
        (.seq (clear cwX1)
          (.seq (setE cwX3 (.add (.add (.reg cwTB) (.reg cwSTRIDE)) (eCellOff cwAIdx cwBIdx)))
            (.seq (cwEmitCopyReg cwX2 cwX3)
              (.seq (clear cwX2) (clear cwX3)))))))

/-- Emit traceStageNG c t with cwT=t, cwTB=tabBase c t, cwDW=dW. -/
def cwTraceStage : Stmt NR :=
  .seq (.inc cwT)
    (.seq (cwCountPred false rM cwX4)
      (.seq (.dec cwT)
        (.seq (cwPow2 cwX4 cwX5)
          (.seq (clear cwX4)
            (.seq (setE cwAC (.reg cwX5))
              (.seq (clear cwX5)
                (.seq (.whileNZ cwAC
                  (.seq (loopE cwBIdx cwBC (.add (.reg cwAIdx) (.reg cwAC)) cwTraceCell)
                    (.seq (.inc cwAIdx) (.dec cwAC))))
                  (clear cwAIdx))))))))

private theorem cw_traceScr_bounds {n : Nat} (c : QuantumCircuit n) {t a' b' : Nat}
    (ht : t < Lcw c) (haD : a' < Dcw c) (hbD : b' < Dcw c) :
    let scr := traceScr c t + (a' * Dcw c + b') * TSCRcw c
    scr + TSCRcw c ≤ Acw c ∧
    scr + (Dcw c + 1) * Bcw c + Dcw c * Ccw c = scr + TSCRcw c := by
  have hAddr := cw_step_addr_le c ht
  have hidx := cellIdx_lt c haD hbD
  have h1 : (a' * Dcw c + b' + 1) * TSCRcw c ≤ CELLScw c * TSCRcw c := Nat.mul_le_mul_right _ hidx
  rw [Nat.succ_mul] at h1
  refine ⟨by omega, by unfold TSCRcw; omega⟩

private theorem filter_length_le_of_imp {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ x, p x = true → q x = true) : (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter_cons]
    cases hp : p a
    · cases hq : q a <;> simp <;> omega
    · simp [h a hp]; omega

private theorem cwTraceIter_spec {n : Nat} (c : QuantumCircuit n) (B t a' b' a : Nat)
    (ht : t < Lcw c)
    (ha' : a' < 2 ^ (activeFrontier c (t + 1)).length)
    (hb' : b' < 2 ^ (activeFrontier c (t + 1)).length)
    (ha : a < 2 ^ (workFrontier c t).length)
    (hB : 20 * (n + c.ancillas + Acw c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    let dW := 2 ^ (workFrontier c t).length
    let dS' := 2 ^ (activeFrontier c (t + 1)).length
    let σ := setR (setR (CWCellBase c t dW dS' a' b') cwW a) cwWC (dW - a)
    let p := (encodeQuantumCircuit c).length
    let scr := traceScr c t + (a' * Dcw c + b') * TSCRcw c
    let accBase (k : Nat) : Nat := scr + k * Bcw c
    let carBase (k : Nat) : Nat := scr + (Dcw c + 1) * Bcw c + k * Ccw c
    Runs (encodeQuantumCircuit c) cwTraceIter σ p σ p (cb B 130000 4)
      (E (Wcw c) (if projBits (activeFrontier c (t + 1)) (workFrontier c t) a == a' then
        addSubG (Bcw c) false (accBase a)
          (gateBase c t + cellOff c a (replaceBits (activeFrontier c (t + 1)) (workFrontier c t) a b'))
          (accBase (a + 1)) (carBase a)
      else
        copyRegG (Bcw c) (accBase a) (accBase (a + 1)))) := by
  intro dW dS' σ p scr accBase carBase
  have ht' : t < c.gates.length := by unfold Lcw at ht; exact ht
  have hWleK : (workFrontier c t).length ≤ cutwidth c := workFrontier_le_cutwidth c ht
  have hS'leW : (activeFrontier c (t + 1)).length ≤ (workFrontier c t).length :=
    filter_length_le_of_imp (List.finRange (n + c.ancillas)) (activePred c (t + 1)) (workPred c t) (fun u hu => (mem_workFrontier c t u).mp (activeFrontier_succ_sub_workFrontier c ht' u ((mem_activeFrontier c (t + 1) u).mpr hu)))
  have hdWleD : dW ≤ Dcw c := Nat.pow_le_pow_right (by decide) hWleK
  have hdS'leD : dS' ≤ Dcw c := Nat.pow_le_pow_right (by decide) (Nat.le_trans hS'leW hWleK)
  have ha'D : a' < Dcw c := Nat.lt_of_lt_of_le ha' hdS'leD
  have hb'D : b' < Dcw c := Nat.lt_of_lt_of_le hb' hdS'leD
  have haD : a < Dcw c := Nat.lt_of_lt_of_le ha hdWleD
  have hAddr := cw_step_addr_le c ht
  have hDpos : 1 ≤ Dcw c := Nat.one_le_pow _ _ (by decide)
  have hDleA : Dcw c ≤ Acw c := cw_D_le_A c
  have hCL_le : CELLScw c ≤ Acw c := by
    have hB4 : 4 ≤ Bcw c := by unfold Bcw; omega
    have h1 : CELLScw c ≤ CELLScw c * Bcw c := Nat.le_mul_of_pos_right _ (by omega)
    have := hAddr.2.1; unfold TBYTEScw introBase at *; omega
  have hB_le : Bcw c ≤ Acw c := by unfold Acw OUTcw diffCarry diffBase thrBase t3Carry t3Base t2Carry t2Base; omega
  have hTB_le : TBYTEScw c ≤ Acw c := by have := hAddr.2.1; unfold introBase at this; omega
  have hTS := cw_traceScr_bounds c ht ha'D hb'D
  have hTS1 : scr + TSCRcw c ≤ Acw c := hTS.1
  have hTS2 : scr + (Dcw c + 1) * Bcw c + Dcw c * Ccw c = scr + TSCRcw c := hTS.2
  have hacc_le : accBase (a + 1) ≤ scr + (Dcw c + 1) * Bcw c := by
    have h1 : (a + 1) * Bcw c ≤ (Dcw c + 1) * Bcw c := Nat.mul_le_mul_right _ (by omega)
    unfold accBase; omega
  have hacc_a : accBase a + Bcw c = accBase (a + 1) := by unfold accBase; rw [Nat.succ_mul]; omega
  have hcar_end : carBase a + Ccw c ≤ Acw c := by
    have h1 : (a + 1) * Ccw c ≤ Dcw c * Ccw c := Nat.mul_le_mul_right _ haD
    rw [Nat.succ_mul] at h1; unfold carBase; omega
  have hcσ : Clean σ := ((CWCellBase_clean c t dW dS' a' b').setR cwW (by decide) _).setR cwWC (by decide) _
  have hσ_g : ∀ r : Rg, r.val < 20 → CWCellBase c t dW dS' a' b' r = CWG c r := CWCellBase_g c t dW dS' a' b'
  have hσ_hi : ∀ r : Rg, 48 ≤ r.val → CWCellBase c t dW dS' a' b' r = 0 := CWCellBase_hi c t dW dS' a' b'
  have hσT : CWCellBase c t dW dS' a' b' cwT = t := by simp (disch := decide) only [CWCellBase, CWStepBase, setR_other, setR_same]
  have hσTB : CWCellBase c t dW dS' a' b' cwTB = tabBase c t := by simp (disch := decide) only [CWCellBase, CWStepBase, setR_other, setR_same]
  have hσA : CWCellBase c t dW dS' a' b' cwAIdx = a' := by simp (disch := decide) only [CWCellBase, CWStepBase, setR_other, setR_same]
  have hσB : CWCellBase c t dW dS' a' b' cwBIdx = b' := by simp (disch := decide) only [CWCellBase, CWStepBase, setR_other, setR_same]
  have hProj := cwProjBits_spec c B true cwW (by decide) (by decide) σ p hcσ
    (by simp (disch := decide) only [σ, setR_other, hσ_g rM (by decide), CWG_M, Mcw])
    (by simp (disch := decide) only [σ, setR_other, hσ_g rOQ (by decide), CWG_OQ])
    ⟨by simp (disch := decide) only [σ, setR_other, hσ_hi rFL (by decide)],
     by simp (disch := decide) only [σ, setR_other, hσ_hi rG1 (by decide)],
     by simp (disch := decide) only [σ, setR_other, hσ_hi rG2 (by decide)],
     by simp (disch := decide) only [σ, setR_other, hσ_hi rG3 (by decide)]⟩
    ⟨by simp (disch := decide) only [σ, setR_other, hσ_hi cwQ1 (by decide)],
     by simp (disch := decide) only [σ, setR_other, hσ_hi cwQ2 (by decide)],
     by simp (disch := decide) only [σ, setR_other, hσ_hi cwQ3 (by decide)],
     by simp (disch := decide) only [σ, setR_other, hσ_hi cwQ4 (by decide)],
     by simp (disch := decide) only [σ, setR_other, hσ_hi cwQ5 (by decide)]⟩
    ⟨by simp (disch := decide) only [σ, setR_other, hσ_hi cwX1 (by decide)],
     by simp (disch := decide) only [σ, setR_other, hσ_hi cwX2 (by decide)],
     by simp (disch := decide) only [σ, setR_other, hσ_hi cwX3 (by decide)],
     by simp (disch := decide) only [σ, setR_other, hσ_hi cwX4 (by decide)],
     by simp (disch := decide) only [σ, setR_other, hσ_hi cwX5 (by decide)]⟩
    rfl
    (by simp (disch := decide) only [σ, setR_other, setR_same]; omega)
    (by simp (disch := decide) only [σ, setR_other, hσT]; exact ht')
    (by simp (disch := decide) only [σ, setR_other, hσT]; change _ ≤ B; unfold Dcw Kcw at hDleA; omega)
  simp (disch := decide) only [σ, setR_other, setR_same, hσT, ↓reduceIte] at hProj
  let pv := projBits (activeFrontier c (t + 1)) (workFrontier c t) a
  have hpv_lt : pv < Dcw c := Nat.lt_of_lt_of_le (projBits_lt _ _ a) hdS'leD
  let ρ1 := setR σ cwX5 pv
  have hc1 : Clean ρ1 := hcσ.setR cwX5 (by decide) _
  have hcl5 : Runs (encodeQuantumCircuit c) (clear cwX5) ρ1 p σ p (6 * pv + 2) [] := by
    have hc := clear_spec (w := encodeQuantumCircuit c) cwX5 ρ1 p
    have hEq : setR ρ1 cwX5 0 = σ := by
      funext r; by_cases h5 : r = cwX5
      · subst h5; simp [setR_same, σ, setR_other _ _ (show cwX5 ≠ cwWC by decide), setR_other _ _ (show cwX5 ≠ cwW by decide), hσ_hi cwX5 (by decide)]
      · simp [ρ1, setR_other _ _ h5]
    rw [hEq] at hc
    simpa [ρ1, setR_same] using hc
  have hSetScr : Runs (encodeQuantumCircuit c) (setE cwX1 eTraceScrCell) σ p (setR σ cwX1 scr) p (cb B 620 2) [] :=
    setE_to (w := encodeQuantumCircuit c) B cwX1 (by decide) eTraceScrCell eTraceScrCell_good σ p hcσ
      (by simp (disch := decide) only [eTraceScrCell, eTraceScr, eGateScr, eGateBase, eIntroScr, Ex.AllLe, Ex.eval, σ, setR_other, hσTB, hσA, hσB, hσ_g cwTBYTES (by decide), hσ_g cwCELLS (by decide), hσ_g cwISCR (by decide), hσ_g cwGSCR (by decide), hσ_g cwTSCR (by decide), hσ_g cwD (by decide), CWG_TBYTES, CWG_CELLS, CWG_ISCR, CWG_GSCR, CWG_TSCR, CWG_D]
          have hidx := cellIdx_lt c ha'D hb'D
          have h1 : a' * Dcw c ≤ CELLScw c := by omega
          have h2 : (a' * Dcw c + b') * TSCRcw c ≤ CELLScw c * TSCRcw c := Nat.mul_le_mul_right _ (by omega)
          have h3 : tabBase c t + 2 * TBYTEScw c = introScr c t := by unfold introScr introBase; omega
          have h4 : introScr c t + CELLScw c * ISCRcw c = gateBase c t := rfl
          have h5 : gateBase c t + TBYTEScw c = gateScr c t := rfl
          have h6 : gateScr c t + CELLScw c * GSCRcw c = traceScr c t := rfl
          have hCELLS : 1 ≤ CELLScw c := by unfold CELLScw; exact Nat.mul_pos hDpos hDpos
          have h7 : ISCRcw c ≤ CELLScw c * ISCRcw c := Nat.le_mul_of_pos_left _ hCELLS
          have h8 : GSCRcw c ≤ CELLScw c * GSCRcw c := Nat.le_mul_of_pos_left _ hCELLS
          have h9 : TSCRcw c ≤ CELLScw c * TSCRcw c := Nat.le_mul_of_pos_left _ hCELLS
          unfold scr at hTS1; omega)
      (by simp (disch := decide) only [σ, setR_other, hσ_hi cwX1 (by decide)])
      scr
      (by simp (disch := decide) only [eTraceScrCell, eTraceScr, eGateScr, eGateBase, eIntroScr, Ex.eval, σ, setR_other, hσTB, hσA, hσB, hσ_g cwTBYTES (by decide), hσ_g cwCELLS (by decide), hσ_g cwISCR (by decide), hσ_g cwGSCR (by decide), hσ_g cwTSCR (by decide), hσ_g cwD (by decide), CWG_TBYTES, CWG_CELLS, CWG_ISCR, CWG_GSCR, CWG_TSCR, CWG_D]
          unfold scr traceScr gateScr gateBase introScr introBase; omega)
      (by decide)
  have hIf := ifE_spec (w := encodeQuantumCircuit c) B (cwDiff cwX5 cwAIdx)
    (.seq (clear cwX5) (.seq (cwReplaceBits cwW cwBIdx) (.seq (setE cwX1 eTraceScrCell)
      (.seq (setE cwX2 (.add (.reg cwX1) (.mul (.reg cwW) (.reg cwB))))
        (.seq (setE cwX3 (.add eGateBase (eCellOff cwW cwX5)))
          (.seq (clear cwX5) (.seq (setE cwX4 (.add (.reg cwX2) (.reg cwB)))
            (.seq (setE cwX5 (.add (.add (.reg cwX1) (.mul (.add (.reg cwD) (.const 1)) (.reg cwB))) (.mul (.reg cwW) (.reg cwC))))
              (.seq (clear cwX1) (.seq (cwEmitAddSub cwQ1 cwX2 cwX3 cwX4 cwX5)
                (.seq (clear cwX2) (.seq (clear cwX3) (.seq (clear cwX4) (clear cwX5))))))))))))))
    (.seq (clear cwX5) (.seq (setE cwX1 eTraceScrCell)
      (.seq (setE cwX2 (.add (.reg cwX1) (.mul (.reg cwW) (.reg cwB))))
        (.seq (setE cwX3 (.add (.reg cwX2) (.reg cwB)))
          (.seq (clear cwX1) (.seq (cwEmitCopyReg cwX2 cwX3) (.seq (clear cwX2) (clear cwX3))))))))
    ρ1 σ p p (cb B 105000 4)
    (E (Wcw c) (if pv == a' then
      addSubG (Bcw c) false (accBase a)
        (gateBase c t + cellOff c a (replaceBits (activeFrontier c (t + 1)) (workFrontier c t) a b'))
        (accBase (a + 1)) (carBase a)
    else
      copyRegG (Bcw c) (accBase a) (accBase (a + 1))))
    (hc1 rCF (by decide)) hc1.tz
    (fun u hu => by simp [cwDiff, Ex.regs] at hu; rcases hu with (rfl | rfl) | (rfl | rfl) <;> decide)
    (by simp [cwDiff, Ex.need])
    (by simp (disch := decide) only [cwDiff, Ex.AllLe, Ex.eval, ρ1, σ, setR_other, setR_same, hσA]; omega)
    (fun hz => by
      simp (disch := decide) only [cwDiff, Ex.eval, ρ1, σ, setR_other, setR_same, hσA] at hz
      have hpvEq : (pv == a') = true := by simp; omega
      simp only [hpvEq, ↓reduceIte]
      have hRep := cwReplaceBits_spec c B cwW cwBIdx (by decide) (by decide) (by decide) (by decide) σ p hcσ
        (by simp (disch := decide) only [σ, setR_other, hσ_g rM (by decide), CWG_M, Mcw])
        (by simp (disch := decide) only [σ, setR_other, hσ_g rOQ (by decide), CWG_OQ])
        ⟨by simp (disch := decide) only [σ, setR_other, hσ_hi rFL (by decide)],
         by simp (disch := decide) only [σ, setR_other, hσ_hi rG1 (by decide)],
         by simp (disch := decide) only [σ, setR_other, hσ_hi rG2 (by decide)],
         by simp (disch := decide) only [σ, setR_other, hσ_hi rG3 (by decide)]⟩
        ⟨by simp (disch := decide) only [σ, setR_other, hσ_hi cwQ1 (by decide)],
         by simp (disch := decide) only [σ, setR_other, hσ_hi cwQ2 (by decide)],
         by simp (disch := decide) only [σ, setR_other, hσ_hi cwQ3 (by decide)],
         by simp (disch := decide) only [σ, setR_other, hσ_hi cwQ4 (by decide)],
         by simp (disch := decide) only [σ, setR_other, hσ_hi cwQ5 (by decide)]⟩
        ⟨by simp (disch := decide) only [σ, setR_other, hσ_hi cwX1 (by decide)],
         by simp (disch := decide) only [σ, setR_other, hσ_hi cwX2 (by decide)],
         by simp (disch := decide) only [σ, setR_other, hσ_hi cwX3 (by decide)],
         by simp (disch := decide) only [σ, setR_other, hσ_hi cwX4 (by decide)],
         by simp (disch := decide) only [σ, setR_other, hσ_hi cwX5 (by decide)]⟩
        rfl
        (by simp (disch := decide) only [σ, setR_other, setR_same, hσT]; exact ha)
        (by simp (disch := decide) only [σ, setR_other, setR_same]; omega)
        (by simp (disch := decide) only [σ, setR_other, hσB]; omega)
        (by simp (disch := decide) only [σ, setR_other, hσT]; exact ht')
        (by simp (disch := decide) only [σ, setR_other, hσT]; change _ ≤ B; unfold Dcw Kcw at hDleA; omega)
      simp (disch := decide) only [σ, setR_other, setR_same, hσT, hσB] at hRep
      let br := replaceBits (activeFrontier c (t + 1)) (workFrontier c t) a b'
      have hbrD : br < Dcw c :=
        Nat.lt_of_lt_of_le (replaceBits_lt (activeFrontier_succ_sub_workFrontier c ht') ha b') hdWleD
      let τ1 := setR σ cwX5 br
      have hcτ1 : Clean τ1 := hcσ.setR cwX5 (by decide) _
      have hs1 := setE_to (w := encodeQuantumCircuit c) B cwX1 (by decide) eTraceScrCell eTraceScrCell_good τ1 p hcτ1
        (by simp (disch := decide) only [eTraceScrCell, eTraceScr, eGateScr, eGateBase, eIntroScr, Ex.AllLe, Ex.eval, τ1, σ, setR_other, hσTB, hσA, hσB, hσ_g cwTBYTES (by decide), hσ_g cwCELLS (by decide), hσ_g cwISCR (by decide), hσ_g cwGSCR (by decide), hσ_g cwTSCR (by decide), hσ_g cwD (by decide), CWG_TBYTES, CWG_CELLS, CWG_ISCR, CWG_GSCR, CWG_TSCR, CWG_D]
            have hidx := cellIdx_lt c ha'D hb'D
            have h1 : a' * Dcw c ≤ CELLScw c := by omega
            have h2 : (a' * Dcw c + b') * TSCRcw c ≤ CELLScw c * TSCRcw c := Nat.mul_le_mul_right _ (by omega)
            have h3 : tabBase c t + 2 * TBYTEScw c = introScr c t := by unfold introScr introBase; omega
            have h4 : introScr c t + CELLScw c * ISCRcw c = gateBase c t := rfl
            have h5 : gateBase c t + TBYTEScw c = gateScr c t := rfl
            have h6 : gateScr c t + CELLScw c * GSCRcw c = traceScr c t := rfl
            have hCELLS : 1 ≤ CELLScw c := by unfold CELLScw; exact Nat.mul_pos hDpos hDpos
            have h7 : ISCRcw c ≤ CELLScw c * ISCRcw c := Nat.le_mul_of_pos_left _ hCELLS
            have h8 : GSCRcw c ≤ CELLScw c * GSCRcw c := Nat.le_mul_of_pos_left _ hCELLS
            have h9 : TSCRcw c ≤ CELLScw c * TSCRcw c := Nat.le_mul_of_pos_left _ hCELLS
            unfold scr at hTS1; omega)
        (by simp (disch := decide) only [τ1, σ, setR_other, hσ_hi cwX1 (by decide)])
        scr
        (by simp (disch := decide) only [eTraceScrCell, eTraceScr, eGateScr, eGateBase, eIntroScr, Ex.eval, τ1, σ, setR_other, hσTB, hσA, hσB, hσ_g cwTBYTES (by decide), hσ_g cwCELLS (by decide), hσ_g cwISCR (by decide), hσ_g cwGSCR (by decide), hσ_g cwTSCR (by decide), hσ_g cwD (by decide), CWG_TBYTES, CWG_CELLS, CWG_ISCR, CWG_GSCR, CWG_TSCR, CWG_D]
            unfold scr traceScr gateScr gateBase introScr introBase; omega)
        (by decide)
      let τ2 := setR τ1 cwX1 scr
      have hcτ2 : Clean τ2 := hcτ1.setR cwX1 (by decide) _
      have hs2 := setE_to (w := encodeQuantumCircuit c) B cwX2 (by decide)
        (.add (.reg cwX1) (.mul (.reg cwW) (.reg cwB))) (by decide) τ2 p hcτ2
        (by simp (disch := decide) only [Ex.AllLe, Ex.eval, τ2, τ1, σ, setR_other, setR_same, hσ_g cwB (by decide), CWG_B]
            unfold accBase at hacc_le hacc_a; omega)
        (by simp (disch := decide) only [τ2, τ1, σ, setR_other, hσ_hi cwX2 (by decide)])
        (accBase a)
        (by simp (disch := decide) only [Ex.eval, τ2, τ1, σ, setR_other, setR_same, hσ_g cwB (by decide), CWG_B]; rfl)
        (by decide)
      let τ3 := setR τ2 cwX2 (accBase a)
      have hcτ3 : Clean τ3 := hcτ2.setR cwX2 (by decide) _
      let yAddr := gateBase c t + cellOff c a br
      have hy_end : yAddr + Bcw c ≤ Acw c := by
        have h1 : (a * Dcw c + br + 1) * Bcw c ≤ CELLScw c * Bcw c := Nat.mul_le_mul_right _ (cellIdx_lt c haD hbrD)
        rw [Nat.succ_mul] at h1; have := hAddr.2.2.2.1; unfold yAddr cellOff TBYTEScw at *; omega
      have hs3 := setE_to (w := encodeQuantumCircuit c) B cwX3 (by decide)
        (.add eGateBase (eCellOff cwW cwX5)) (by decide) τ3 p hcτ3
        (by simp (disch := decide) only [eGateBase, eIntroScr, eCellOff, Ex.AllLe, Ex.eval, τ3, τ2, τ1, σ, setR_other, setR_same, hσTB, hσ_g cwTBYTES (by decide), hσ_g cwCELLS (by decide), hσ_g cwISCR (by decide), hσ_g cwD (by decide), hσ_g cwB (by decide), CWG_TBYTES, CWG_CELLS, CWG_ISCR, CWG_D, CWG_B]
            have hidx := cellIdx_lt c haD hbrD
            have h1 : a * Dcw c ≤ CELLScw c := by omega
            have h2 : (a * Dcw c + br) * Bcw c ≤ TBYTEScw c := Nat.mul_le_mul_right _ (by omega)
            have h3 : tabBase c t + 2 * TBYTEScw c = introScr c t := by unfold introScr introBase; omega
            have h4 : introScr c t + CELLScw c * ISCRcw c = gateBase c t := rfl
            have hCELLS : 1 ≤ CELLScw c := by unfold CELLScw; exact Nat.mul_pos hDpos hDpos
            have h5 : ISCRcw c ≤ CELLScw c * ISCRcw c := Nat.le_mul_of_pos_left _ hCELLS
            unfold yAddr cellOff at hy_end; omega)
        (by simp (disch := decide) only [τ3, τ2, τ1, σ, setR_other, hσ_hi cwX3 (by decide)])
        yAddr
        (by simp (disch := decide) only [eGateBase, eIntroScr, eCellOff, Ex.eval, τ3, τ2, τ1, σ, setR_other, setR_same, hσTB, hσ_g cwTBYTES (by decide), hσ_g cwCELLS (by decide), hσ_g cwISCR (by decide), hσ_g cwD (by decide), hσ_g cwB (by decide), CWG_TBYTES, CWG_CELLS, CWG_ISCR, CWG_D, CWG_B]
            unfold yAddr gateBase introScr introBase cellOff; omega)
        (by decide)
      let τ4 := setR τ3 cwX3 yAddr
      have hclX5b := clear_spec (w := encodeQuantumCircuit c) cwX5 τ4 p
      let τ5 := setR (setR (setR σ cwX1 scr) cwX2 (accBase a)) cwX3 yAddr
      have h5Eq : setR τ4 cwX5 0 = τ5 := by
        funext r
        by_cases h5 : r = cwX5; · subst h5; simp [setR_same, τ5, σ, setR_other _ _ (show cwX5 ≠ cwX3 by decide), setR_other _ _ (show cwX5 ≠ cwX2 by decide), setR_other _ _ (show cwX5 ≠ cwX1 by decide), setR_other _ _ (show cwX5 ≠ cwWC by decide), setR_other _ _ (show cwX5 ≠ cwW by decide), hσ_hi cwX5 (by decide)]
        by_cases h3 : r = cwX3; · subst h3; simp [τ5, τ4, setR_other _ _ h5, setR_same]
        by_cases h2 : r = cwX2; · subst h2; simp [τ5, τ4, τ3, setR_other _ _ h5, setR_other _ _ h3, setR_same]
        by_cases h1 : r = cwX1; · subst h1; simp [τ5, τ4, τ3, τ2, setR_other _ _ h5, setR_other _ _ h3, setR_other _ _ h2, setR_same]
        simp [τ5, τ4, τ3, τ2, τ1, setR_other _ _ h5, setR_other _ _ h3, setR_other _ _ h2, setR_other _ _ h1]
      rw [h5Eq] at hclX5b
      have hcτ5 : Clean τ5 := ((hcσ.setR cwX1 (by decide) _).setR cwX2 (by decide) _).setR cwX3 (by decide) _
      have hs4 := setE_to (w := encodeQuantumCircuit c) B cwX4 (by decide)
        (.add (.reg cwX2) (.reg cwB)) (by decide) τ5 p hcτ5
        (by simp (disch := decide) only [Ex.AllLe, Ex.eval, τ5, σ, setR_other, setR_same, hσ_g cwB (by decide), CWG_B]; omega)
        (by simp (disch := decide) only [τ5, σ, setR_other, hσ_hi cwX4 (by decide)])
        (accBase (a + 1))
        (by simp (disch := decide) only [Ex.eval, τ5, σ, setR_other, setR_same, hσ_g cwB (by decide), CWG_B]; exact hacc_a)
        (by decide)
      let τ6 := setR τ5 cwX4 (accBase (a + 1))
      have hcτ6 : Clean τ6 := hcτ5.setR cwX4 (by decide) _
      have hs5 := setE_to (w := encodeQuantumCircuit c) B cwX5 (by decide)
        (.add (.add (.reg cwX1) (.mul (.add (.reg cwD) (.const 1)) (.reg cwB))) (.mul (.reg cwW) (.reg cwC))) (by decide) τ6 p hcτ6
        (by simp (disch := decide) only [Ex.AllLe, Ex.eval, τ6, τ5, σ, setR_other, setR_same, hσ_g cwD (by decide), hσ_g cwB (by decide), hσ_g cwC (by decide), CWG_D, CWG_B, CWG_C]
            have h1 : a * Ccw c ≤ Dcw c * Ccw c := Nat.mul_le_mul_right _ (Nat.le_of_lt haD)
            unfold carBase at hcar_end; omega)
        (by simp (disch := decide) only [τ6, τ5, σ, setR_other, hσ_hi cwX5 (by decide)])
        (carBase a)
        (by simp (disch := decide) only [Ex.eval, τ6, τ5, σ, setR_other, setR_same, hσ_g cwD (by decide), hσ_g cwB (by decide), hσ_g cwC (by decide), CWG_D, CWG_B, CWG_C]; rfl)
        (by decide)
      let τ7 := setR τ6 cwX5 (carBase a)
      have hclX1 := clear_spec (w := encodeQuantumCircuit c) cwX1 τ7 p
      let τ8 := setR (setR (setR (setR σ cwX2 (accBase a)) cwX3 yAddr) cwX4 (accBase (a + 1))) cwX5 (carBase a)
      have h8Eq : setR τ7 cwX1 0 = τ8 := by
        funext r
        by_cases h1 : r = cwX1; · subst h1; simp [setR_same, τ8, σ, setR_other _ _ (show cwX1 ≠ cwX5 by decide), setR_other _ _ (show cwX1 ≠ cwX4 by decide), setR_other _ _ (show cwX1 ≠ cwX3 by decide), setR_other _ _ (show cwX1 ≠ cwX2 by decide), setR_other _ _ (show cwX1 ≠ cwWC by decide), setR_other _ _ (show cwX1 ≠ cwW by decide), hσ_hi cwX1 (by decide)]
        by_cases h5 : r = cwX5; · subst h5; simp [τ8, τ7, setR_other _ _ h1, setR_same]
        by_cases h4 : r = cwX4; · subst h4; simp [τ8, τ7, τ6, setR_other _ _ h1, setR_other _ _ h5, setR_same]
        by_cases h3 : r = cwX3; · subst h3; simp [τ8, τ7, τ6, τ5, setR_other _ _ h1, setR_other _ _ h5, setR_other _ _ h4, setR_same]
        by_cases h2 : r = cwX2; · subst h2; simp [τ8, τ7, τ6, τ5, setR_other _ _ h1, setR_other _ _ h5, setR_other _ _ h4, setR_other _ _ h3, setR_same]
        simp [τ8, τ7, τ6, τ5, setR_other _ _ h1, setR_other _ _ h5, setR_other _ _ h4, setR_other _ _ h3, setR_other _ _ h2]
      rw [h8Eq] at hclX1
      have hcτ8 : Clean τ8 := (((hcσ.setR cwX2 (by decide) _).setR cwX3 (by decide) _).setR cwX4 (by decide) _).setR cwX5 (by decide) _
      have hacc1_end : accBase (a + 1) + Bcw c ≤ Acw c := by
        have h1 : (a + 2) * Bcw c ≤ (Dcw c + 1) * Bcw c := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at h1; unfold accBase; omega
      have hAdd := cwEmitAddSub_spec (w := encodeQuantumCircuit c) B cwQ1 cwX2 cwX3 cwX4 cwX5
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) τ8 p hcτ8
        (by simp (disch := decide) only [τ8, σ, setR_other, hσ_hi cwQ2 (by decide)])
        (by simp (disch := decide) only [τ8, σ, setR_other, hσ_hi cwQ3 (by decide)])
        (by simp (disch := decide) only [τ8, σ, setR_other, hσ_hi cwQ4 (by decide)])
        (by simp (disch := decide) only [τ8, σ, setR_other, hσ_hi cwQ1 (by decide)]; omega)
        (by simp (disch := decide) only [τ8, σ, setR_other, hσ_g cwB (by decide), CWG_B]; omega)
        (by simp (disch := decide) only [τ8, σ, setR_other, setR_same, hσ_g cwB (by decide), hσ_g rW (by decide), CWG_B, CWG_W]
            unfold Wcw; omega)
      simp (disch := decide) only [τ8, σ, setR_other, setR_same, hσ_hi cwQ1 (by decide), hσ_g cwB (by decide), hσ_g rW (by decide), CWG_B, CWG_W, ne_eq, not_true_eq_false, decide_false] at hAdd
      have hc2 := clear_spec (w := encodeQuantumCircuit c) cwX2 τ8 p
      have hc3 := clear_spec (w := encodeQuantumCircuit c) cwX3 (setR τ8 cwX2 0) p
      have hc4 := clear_spec (w := encodeQuantumCircuit c) cwX4 (setR (setR τ8 cwX2 0) cwX3 0) p
      have hc5 := clear_spec (w := encodeQuantumCircuit c) cwX5 (setR (setR (setR τ8 cwX2 0) cwX3 0) cwX4 0) p
      have hEndEq : setR (setR (setR (setR τ8 cwX2 0) cwX3 0) cwX4 0) cwX5 0 = σ := by
        funext r
        by_cases h5 : r = cwX5; · subst h5; simp [setR_same, σ, setR_other _ _ (show cwX5 ≠ cwWC by decide), setR_other _ _ (show cwX5 ≠ cwW by decide), hσ_hi cwX5 (by decide)]
        by_cases h4 : r = cwX4; · subst h4; simp [setR_other _ _ h5, setR_same, σ, setR_other _ _ (show cwX4 ≠ cwWC by decide), setR_other _ _ (show cwX4 ≠ cwW by decide), hσ_hi cwX4 (by decide)]
        by_cases h3 : r = cwX3; · subst h3; simp [setR_other _ _ h5, setR_other _ _ h4, setR_same, σ, setR_other _ _ (show cwX3 ≠ cwWC by decide), setR_other _ _ (show cwX3 ≠ cwW by decide), hσ_hi cwX3 (by decide)]
        by_cases h2 : r = cwX2; · subst h2; simp [setR_other _ _ h5, setR_other _ _ h4, setR_other _ _ h3, setR_same, σ, setR_other _ _ (show cwX2 ≠ cwWC by decide), setR_other _ _ (show cwX2 ≠ cwW by decide), hσ_hi cwX2 (by decide)]
        simp [τ8, setR_other _ _ h5, setR_other _ _ h4, setR_other _ _ h3, setR_other _ _ h2]
      rw [hEndEq] at hc5
      have hTail := ((hs4.seq (hs5.seq (hclX1.seq (hAdd.seq (hc2.seq (hc3.seq (hc4.seq hc5))))))).mono (C' := cb B 75000 4) (by
        have hv1 : τ7 cwX1 ≤ B := by simp (disch := decide) only [τ7, τ6, τ5, setR_other, setR_same]; omega
        have hv2 : τ8 cwX2 ≤ B := by simp (disch := decide) only [τ8, setR_other, setR_same]; omega
        have hv3 : setR τ8 cwX2 0 cwX3 ≤ B := by simp (disch := decide) only [τ8, setR_other, setR_same]; omega
        have hv4 : setR (setR τ8 cwX2 0) cwX3 0 cwX4 ≤ B := by simp (disch := decide) only [τ8, setR_other, setR_same]; omega
        have hv5 : setR (setR (setR τ8 cwX2 0) cwX3 0) cwX4 0 cwX5 ≤ B := by simp (disch := decide) only [τ8, setR_other, setR_same]; omega
        have hlin := Nat.le_trans (cb_lin (B := B) 30 10 (Nat.le_refl B))
          (Nat.le_trans (cb_c (c' := 60) (by decide)) (cb_d (d' := 4) (by decide)))
        have hd2 := cb_d (B := B) (c := 620) (d := 2) (d' := 4) (by decide)
        have hd3 := cb_d (B := B) (c := 65000) (d := 3) (d' := 4) (by decide)
        unfold cb at *; omega))
      exact ((hcl5.seq (hRep.seq (hs1.seq (hs2.seq (hs3.seq (hclX5b.seq hTail)))))).mono (by
        have hv5b : τ4 cwX5 ≤ B := by simp (disch := decide) only [τ4, τ3, τ2, τ1, setR_other, setR_same]; omega
        have hlin := Nat.le_trans (cb_lin (B := B) 12 4 (Nat.le_refl B))
          (Nat.le_trans (cb_c (c' := 30) (by decide)) (cb_d (d' := 4) (by decide)))
        have hd2 := cb_d (B := B) (c := 620) (d := 2) (d' := 4) (by decide)
        unfold cb at *; omega)).out (by simp [yAddr, br]))
    (fun hnz => by
      simp (disch := decide) only [cwDiff, Ex.eval, ρ1, σ, setR_other, setR_same, hσA] at hnz
      have hpvNe : (pv == a') = false := by simp; omega
      simp only [hpvNe, Bool.false_eq_true, ↓reduceIte]
      let τ1 := setR σ cwX1 scr
      have hcτ1 : Clean τ1 := hcσ.setR cwX1 (by decide) _
      have hs2 := setE_to (w := encodeQuantumCircuit c) B cwX2 (by decide)
        (.add (.reg cwX1) (.mul (.reg cwW) (.reg cwB))) (by decide) τ1 p hcτ1
        (by simp (disch := decide) only [Ex.AllLe, Ex.eval, τ1, σ, setR_other, setR_same, hσ_g cwB (by decide), CWG_B]
            unfold accBase at hacc_le hacc_a; omega)
        (by simp (disch := decide) only [τ1, σ, setR_other, hσ_hi cwX2 (by decide)])
        (accBase a)
        (by simp (disch := decide) only [Ex.eval, τ1, σ, setR_other, setR_same, hσ_g cwB (by decide), CWG_B]; rfl)
        (by decide)
      let τ2 := setR τ1 cwX2 (accBase a)
      have hcτ2 : Clean τ2 := hcτ1.setR cwX2 (by decide) _
      have hs3 := setE_to (w := encodeQuantumCircuit c) B cwX3 (by decide)
        (.add (.reg cwX2) (.reg cwB)) (by decide) τ2 p hcτ2
        (by simp (disch := decide) only [Ex.AllLe, Ex.eval, τ2, τ1, σ, setR_other, setR_same, hσ_g cwB (by decide), CWG_B]; omega)
        (by simp (disch := decide) only [τ2, τ1, σ, setR_other, hσ_hi cwX3 (by decide)])
        (accBase (a + 1))
        (by simp (disch := decide) only [Ex.eval, τ2, τ1, σ, setR_other, setR_same, hσ_g cwB (by decide), CWG_B]; exact hacc_a)
        (by decide)
      let τ3 := setR τ2 cwX3 (accBase (a + 1))
      have hclX1 := clear_spec (w := encodeQuantumCircuit c) cwX1 τ3 p
      let τ4 := setR (setR σ cwX2 (accBase a)) cwX3 (accBase (a + 1))
      have h4Eq : setR τ3 cwX1 0 = τ4 := by
        funext r
        by_cases h1 : r = cwX1; · subst h1; simp [setR_same, τ4, σ, setR_other _ _ (show cwX1 ≠ cwX3 by decide), setR_other _ _ (show cwX1 ≠ cwX2 by decide), setR_other _ _ (show cwX1 ≠ cwWC by decide), setR_other _ _ (show cwX1 ≠ cwW by decide), hσ_hi cwX1 (by decide)]
        by_cases h3 : r = cwX3; · subst h3; simp [τ4, τ3, setR_other _ _ h1, setR_same]
        by_cases h2 : r = cwX2; · subst h2; simp [τ4, τ3, τ2, setR_other _ _ h1, setR_other _ _ h3, setR_same]
        simp [τ4, τ3, τ2, τ1, setR_other _ _ h1, setR_other _ _ h3, setR_other _ _ h2]
      rw [h4Eq] at hclX1
      have hcτ4 : Clean τ4 := (hcσ.setR cwX2 (by decide) _).setR cwX3 (by decide) _
      have hCopy := cwEmitCopyReg_spec (w := encodeQuantumCircuit c) B cwX2 cwX3
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) τ4 p hcτ4
        (by simp (disch := decide) only [τ4, σ, setR_other, hσ_hi cwQ2 (by decide)])
        (by simp (disch := decide) only [τ4, σ, setR_other, hσ_hi cwQ3 (by decide)])
        (by simp (disch := decide) only [τ4, σ, setR_other, hσ_g cwB (by decide), CWG_B]; omega)
        (by simp (disch := decide) only [τ4, σ, setR_other, setR_same, hσ_g cwB (by decide), hσ_g rW (by decide), CWG_B, CWG_W]
            unfold Wcw; omega)
      simp (disch := decide) only [τ4, σ, setR_other, setR_same, hσ_g cwB (by decide), hσ_g rW (by decide), CWG_B, CWG_W] at hCopy
      have hc2 := clear_spec (w := encodeQuantumCircuit c) cwX2 τ4 p
      have hc3 := clear_spec (w := encodeQuantumCircuit c) cwX3 (setR τ4 cwX2 0) p
      have hEndEq : setR (setR τ4 cwX2 0) cwX3 0 = σ := by
        funext r
        by_cases h3 : r = cwX3; · subst h3; simp [setR_same, σ, setR_other _ _ (show cwX3 ≠ cwWC by decide), setR_other _ _ (show cwX3 ≠ cwW by decide), hσ_hi cwX3 (by decide)]
        by_cases h2 : r = cwX2; · subst h2; simp [setR_other _ _ h3, setR_same, σ, setR_other _ _ (show cwX2 ≠ cwWC by decide), setR_other _ _ (show cwX2 ≠ cwW by decide), hσ_hi cwX2 (by decide)]
        simp [τ4, setR_other _ _ h3, setR_other _ _ h2]
      rw [hEndEq] at hc3
      exact ((hcl5.seq (hSetScr.seq (hs2.seq (hs3.seq (hclX1.seq (hCopy.seq (hc2.seq hc3))))))).mono (by
        have hv1 : τ3 cwX1 ≤ B := by simp (disch := decide) only [τ3, τ2, τ1, setR_other, setR_same]; omega
        have hv2 : τ4 cwX2 ≤ B := by simp (disch := decide) only [τ4, setR_other, setR_same]; omega
        have hv3 : setR τ4 cwX2 0 cwX3 ≤ B := by simp (disch := decide) only [τ4, setR_other, setR_same]; omega
        have hlin := Nat.le_trans (cb_lin (B := B) 24 8 (Nat.le_refl B))
          (Nat.le_trans (cb_c (c' := 60) (by decide)) (cb_d (d' := 4) (by decide)))
        have hd2 := cb_d (B := B) (c := 620) (d := 2) (d' := 4) (by decide)
        have hd3 := cb_d (B := B) (c := 6200) (d := 3) (d' := 4) (by decide)
        unfold cb at *; omega)).out (by simp))
  exact ((hProj.seq hIf).mono (by
    have hcc : Ex.cc (cwDiff cwX5 cwAIdx) ≤ 200 := by decide
    have hdd : Ex.dd (cwDiff cwX5 cwAIdx) = 1 := by decide
    have hmul := Nat.mul_le_mul_right ((B + 1) ^ 1) hcc
    have hd1 := cb_d (B := B) (c := 200) (d := 1) (d' := 4) (by decide)
    have hlin := Nat.le_trans (cb_lin (B := B) 6 6 (Nat.le_refl B))
      (Nat.le_trans (cb_c (c' := 20) (by decide)) (cb_d (d' := 4) (by decide)))
    rw [hdd]; unfold cb at *; omega)).out (by simp [pv])

theorem cwTraceCell_spec {n : Nat} (c : QuantumCircuit n) (B t a' b' : Nat)
    (ht : t < Lcw c)
    (ha' : a' < 2 ^ (activeFrontier c (t + 1)).length)
    (hb' : b' < 2 ^ (activeFrontier c (t + 1)).length)
    (hB : 20 * (n + c.ancillas + Acw c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    let dW := 2 ^ (workFrontier c t).length
    let dS' := 2 ^ (activeFrontier c (t + 1)).length
    let σ := CWCellBase c t dW dS' a' b'
    let p := (encodeQuantumCircuit c).length
    Runs (encodeQuantumCircuit c) cwTraceCell σ p σ p (cb B 160000 5)
      (E (Wcw c) (traceCellNG c t a' b')) := by
  intro dW dS' σ p
  have ht' : t < c.gates.length := by unfold Lcw at ht; exact ht
  have hWleK : (workFrontier c t).length ≤ cutwidth c := workFrontier_le_cutwidth c ht
  have hS'leW : (activeFrontier c (t + 1)).length ≤ (workFrontier c t).length :=
    filter_length_le_of_imp (List.finRange (n + c.ancillas)) (activePred c (t + 1)) (workPred c t) (fun u hu => (mem_workFrontier c t u).mp (activeFrontier_succ_sub_workFrontier c ht' u ((mem_activeFrontier c (t + 1) u).mpr hu)))
  have hdWleD : dW ≤ Dcw c := Nat.pow_le_pow_right (by decide) hWleK
  have hdS'leD : dS' ≤ Dcw c := Nat.pow_le_pow_right (by decide) (Nat.le_trans hS'leW hWleK)
  have ha'D : a' < Dcw c := Nat.lt_of_lt_of_le ha' hdS'leD
  have hb'D : b' < Dcw c := Nat.lt_of_lt_of_le hb' hdS'leD
  have hAddr := cw_step_addr_le c ht
  have hDpos : 1 ≤ Dcw c := Nat.one_le_pow _ _ (by decide)
  have hDleA : Dcw c ≤ Acw c := cw_D_le_A c
  have hCL_le : CELLScw c ≤ Acw c := by
    have hB4 : 4 ≤ Bcw c := by unfold Bcw; omega
    have h1 : CELLScw c ≤ CELLScw c * Bcw c := Nat.le_mul_of_pos_right _ (by omega)
    have := hAddr.2.1; unfold TBYTEScw introBase at *; omega
  have hB_le : Bcw c ≤ Acw c := by unfold Acw OUTcw diffCarry diffBase thrBase t3Carry t3Base t2Carry t2Base; omega
  have hTB_le : TBYTEScw c ≤ Acw c := by have := hAddr.2.1; unfold introBase at this; omega
  have hTS := cw_traceScr_bounds c ht ha'D hb'D
  let scr := traceScr c t + (a' * Dcw c + b') * TSCRcw c
  have hTS1 : scr + TSCRcw c ≤ Acw c := hTS.1
  have hTS2 : scr + (Dcw c + 1) * Bcw c + Dcw c * Ccw c = scr + TSCRcw c := hTS.2
  have hcσ : Clean σ := CWCellBase_clean c t dW dS' a' b'
  have hσ_g : ∀ r : Rg, r.val < 20 → σ r = CWG c r := CWCellBase_g c t dW dS' a' b'
  have hσ_hi : ∀ r : Rg, 48 ≤ r.val → σ r = 0 := CWCellBase_hi c t dW dS' a' b'
  have hσTB : σ cwTB = tabBase c t := by simp (disch := decide) only [σ, CWCellBase, CWStepBase, setR_other, setR_same]
  have hσDW : σ cwDW = dW := by simp (disch := decide) only [σ, CWCellBase, CWStepBase, setR_other, setR_same]
  have hσA : σ cwAIdx = a' := by simp (disch := decide) only [σ, CWCellBase, CWStepBase, setR_other, setR_same]
  have hσB : σ cwBIdx = b' := by simp (disch := decide) only [σ, CWCellBase, CWStepBase, setR_other, setR_same]
  have hLoop := loopE_spec (w := encodeQuantumCircuit c) B cwW cwWC (by decide) (by decide) (by decide)
    (.reg cwDW) (by decide) cwTraceIter σ p hcσ
    (hσ_hi cwW (by decide)) (hσ_hi cwWC (by decide))
    (by simp [Ex.AllLe, hσDW]; omega)
    130000 4 (by decide)
    (fun a => E (Wcw c) (if projBits (activeFrontier c (t + 1)) (workFrontier c t) a == a' then
      addSubG (Bcw c) false (scr + a * Bcw c)
        (gateBase c t + cellOff c a (replaceBits (activeFrontier c (t + 1)) (workFrontier c t) a b'))
        (scr + (a + 1) * Bcw c) (scr + (Dcw c + 1) * Bcw c + a * Ccw c)
    else
      copyRegG (Bcw c) (scr + a * Bcw c) (scr + (a + 1) * Bcw c)))
    (fun a ha => by
      simp only [Ex.eval, hσDW] at ha
      exact cwTraceIter_spec c B t a' b' a ht ha' hb' ha hB)
  simp only [Ex.eval, hσDW] at hLoop
  have hLoop' := hLoop.mono (C' := cb B 140000 5) (cb_c (by decide))
  have hs1 := setE_to (w := encodeQuantumCircuit c) B cwX1 (by decide) eTraceScrCell eTraceScrCell_good σ p hcσ
    (by simp (disch := decide) only [eTraceScrCell, eTraceScr, eGateScr, eGateBase, eIntroScr, Ex.AllLe, Ex.eval, hσTB, hσA, hσB, hσ_g cwTBYTES (by decide), hσ_g cwCELLS (by decide), hσ_g cwISCR (by decide), hσ_g cwGSCR (by decide), hσ_g cwTSCR (by decide), hσ_g cwD (by decide), CWG_TBYTES, CWG_CELLS, CWG_ISCR, CWG_GSCR, CWG_TSCR, CWG_D]
        have hidx := cellIdx_lt c ha'D hb'D
        have h1 : a' * Dcw c ≤ CELLScw c := by omega
        have h2 : (a' * Dcw c + b') * TSCRcw c ≤ CELLScw c * TSCRcw c := Nat.mul_le_mul_right _ (by omega)
        have h3 : tabBase c t + 2 * TBYTEScw c = introScr c t := by unfold introScr introBase; omega
        have h4 : introScr c t + CELLScw c * ISCRcw c = gateBase c t := rfl
        have h5 : gateBase c t + TBYTEScw c = gateScr c t := rfl
        have h6 : gateScr c t + CELLScw c * GSCRcw c = traceScr c t := rfl
        have hCELLS : 1 ≤ CELLScw c := by unfold CELLScw; exact Nat.mul_pos hDpos hDpos
        have h7 : ISCRcw c ≤ CELLScw c * ISCRcw c := Nat.le_mul_of_pos_left _ hCELLS
        have h8 : GSCRcw c ≤ CELLScw c * GSCRcw c := Nat.le_mul_of_pos_left _ hCELLS
        have h9 : TSCRcw c ≤ CELLScw c * TSCRcw c := Nat.le_mul_of_pos_left _ hCELLS
        unfold scr at hTS1; omega)
    (hσ_hi cwX1 (by decide)) scr
    (by simp (disch := decide) only [eTraceScrCell, eTraceScr, eGateScr, eGateBase, eIntroScr, Ex.eval, hσTB, hσA, hσB, hσ_g cwTBYTES (by decide), hσ_g cwCELLS (by decide), hσ_g cwISCR (by decide), hσ_g cwGSCR (by decide), hσ_g cwTSCR (by decide), hσ_g cwD (by decide), CWG_TBYTES, CWG_CELLS, CWG_ISCR, CWG_GSCR, CWG_TSCR, CWG_D]
        unfold scr traceScr gateScr gateBase introScr introBase; omega)
    (by decide)
  let ρ1 := setR σ cwX1 scr
  have hc1 : Clean ρ1 := hcσ.setR cwX1 (by decide) _
  have hdWB_le : dW * Bcw c + Bcw c ≤ (Dcw c + 1) * Bcw c := by
    have := Nat.mul_le_mul_right (Bcw c) hdWleD; rw [Nat.succ_mul]; omega
  have hs2 := setE_to (w := encodeQuantumCircuit c) B cwX2 (by decide)
    (.add (.reg cwX1) (.mul (.reg cwDW) (.reg cwB))) (by decide) ρ1 p hc1
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ1, setR_other, setR_same, hσDW, hσ_g cwB (by decide), CWG_B]; omega)
    (by simp (disch := decide) only [ρ1, setR_other, hσ_hi cwX2 (by decide)])
    (scr + dW * Bcw c)
    (by simp (disch := decide) only [Ex.eval, ρ1, setR_other, setR_same, hσDW, hσ_g cwB (by decide), CWG_B])
    (by decide)
  have hclX1 := clear_spec (w := encodeQuantumCircuit c) cwX1 (setR ρ1 cwX2 (scr + dW * Bcw c)) p
  let ρ2 := setR σ cwX2 (scr + dW * Bcw c)
  have h2Eq : setR (setR ρ1 cwX2 (scr + dW * Bcw c)) cwX1 0 = ρ2 := by
    funext r
    by_cases h1 : r = cwX1; · subst h1; simp [setR_same, ρ2, setR_other _ _ (show cwX1 ≠ cwX2 by decide), hσ_hi cwX1 (by decide)]
    by_cases h2 : r = cwX2; · subst h2; simp [setR_other _ _ h1, setR_same, ρ2]
    simp [ρ2, ρ1, setR_other _ _ h1, setR_other _ _ h2]
  rw [h2Eq] at hclX1
  have hc2 : Clean ρ2 := hcσ.setR cwX2 (by decide) _
  let dst := tabBase c (t + 1) + cellOff c a' b'
  have hdst_end : dst + Bcw c ≤ Acw c := by
    have h1 : (a' * Dcw c + b' + 1) * Bcw c ≤ CELLScw c * Bcw c := Nat.mul_le_mul_right _ (cellIdx_lt c ha'D hb'D)
    rw [Nat.succ_mul] at h1
    have h2 : tabBase c (t + 1) + TBYTEScw c ≤ tabBase c (Lcw c) + TBYTEScw c := by
      have := Nat.mul_le_mul_right (STRIDEcw c) (show t + 1 ≤ Lcw c by omega)
      unfold tabBase; omega
    have h3 : tabBase c (Lcw c) + TBYTEScw c ≤ Acw c := by
      unfold Acw OUTcw diffCarry diffBase thrBase t3Carry t3Base t2Carry t2Base finalBase; omega
    unfold dst cellOff TBYTEScw at *; omega
  have hTabNext : tabBase c t + STRIDEcw c = tabBase c (t + 1) := by
    unfold tabBase; rw [Nat.succ_mul]; omega
  have hSTRIDE_le : STRIDEcw c ≤ Acw c := by
    have := hAddr.1; rw [← hTabNext] at this; omega
  have hs3 := setE_to (w := encodeQuantumCircuit c) B cwX3 (by decide)
    (.add (.add (.reg cwTB) (.reg cwSTRIDE)) (eCellOff cwAIdx cwBIdx)) (by decide) ρ2 p hc2
    (by simp (disch := decide) only [eCellOff, Ex.AllLe, Ex.eval, ρ2, setR_other, hσTB, hσA, hσB, hσ_g cwSTRIDE (by decide), hσ_g cwD (by decide), hσ_g cwB (by decide), CWG_STRIDE, CWG_D, CWG_B]
        have hidx := cellIdx_lt c ha'D hb'D
        have h1 : a' * Dcw c ≤ CELLScw c := by omega
        have h2 : (a' * Dcw c + b') * Bcw c ≤ TBYTEScw c := Nat.mul_le_mul_right _ (by omega)
        have htb_le : tabBase c t + STRIDEcw c ≤ Acw c := by rw [hTabNext]; exact hAddr.1
        have hdst_le : tabBase c t + STRIDEcw c + (a' * Dcw c + b') * Bcw c ≤ Acw c := by
          rw [hTabNext]; unfold dst cellOff at hdst_end; omega
        omega)
    (by simp (disch := decide) only [ρ2, setR_other, hσ_hi cwX3 (by decide)])
    dst
    (by simp (disch := decide) only [eCellOff, Ex.eval, ρ2, setR_other, hσTB, hσA, hσB, hσ_g cwSTRIDE (by decide), hσ_g cwD (by decide), hσ_g cwB (by decide), CWG_STRIDE, CWG_D, CWG_B]
        unfold dst cellOff; rw [← hTabNext])
    (by decide)
  let ρ3 := setR ρ2 cwX3 dst
  have hc3 : Clean ρ3 := hc2.setR cwX3 (by decide) _
  have hCopy := cwEmitCopyReg_spec (w := encodeQuantumCircuit c) B cwX2 cwX3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ρ3 p hc3
    (by simp (disch := decide) only [ρ3, ρ2, setR_other, hσ_hi cwQ2 (by decide)])
    (by simp (disch := decide) only [ρ3, ρ2, setR_other, hσ_hi cwQ3 (by decide)])
    (by simp (disch := decide) only [ρ3, ρ2, setR_other, hσ_g cwB (by decide), CWG_B]; omega)
    (by simp (disch := decide) only [ρ3, ρ2, setR_other, setR_same, hσ_g cwB (by decide), hσ_g rW (by decide), CWG_B, CWG_W]
        unfold Wcw; omega)
  simp (disch := decide) only [ρ3, ρ2, setR_other, setR_same, hσ_g cwB (by decide), hσ_g rW (by decide), CWG_B, CWG_W] at hCopy
  have hc2' := clear_spec (w := encodeQuantumCircuit c) cwX2 ρ3 p
  have hc3' := clear_spec (w := encodeQuantumCircuit c) cwX3 (setR ρ3 cwX2 0) p
  have hEndEq : setR (setR ρ3 cwX2 0) cwX3 0 = σ := by
    funext r
    by_cases h3 : r = cwX3; · subst h3; simp [setR_same, hσ_hi cwX3 (by decide)]
    by_cases h2 : r = cwX2; · subst h2; simp [setR_other _ _ h3, setR_same, hσ_hi cwX2 (by decide)]
    simp [ρ3, ρ2, setR_other _ _ h3, setR_other _ _ h2]
  rw [hEndEq] at hc3'
  exact ((hLoop'.seq (hs1.seq (hs2.seq (hclX1.seq (hs3.seq (hCopy.seq (hc2'.seq hc3'))))))).mono (by
    have hv1 : setR ρ1 cwX2 (scr + dW * Bcw c) cwX1 ≤ B := by simp (disch := decide) only [ρ1, setR_other, setR_same]; omega
    have hv2 : ρ3 cwX2 ≤ B := by simp (disch := decide) only [ρ3, ρ2, setR_other, setR_same]; omega
    have hv3 : setR ρ3 cwX2 0 cwX3 ≤ B := by simp (disch := decide) only [ρ3, setR_other, setR_same]; omega
    have hlin := Nat.le_trans (cb_lin (B := B) 18 6 (Nat.le_refl B))
      (Nat.le_trans (cb_c (c' := 40) (by decide)) (cb_d (d' := 5) (by decide)))
    have hd2 := cb_d (B := B) (c := 620) (d := 2) (d' := 5) (by decide)
    have hd3 := cb_d (B := B) (c := 6200) (d := 3) (d' := 5) (by decide)
    unfold cb at *; omega)).out (by simp [traceCellNG, dW, scr, dst, E_append, E_flatMap])

theorem cwTraceStage_spec {n : Nat} (c : QuantumCircuit n) (B t : Nat) (ht : t < Lcw c)
    (hB : 20 * (n + c.ancillas + Acw c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    let dW := 2 ^ (workFrontier c t).length
    let σ := CWStepBase c t dW
    let p := (encodeQuantumCircuit c).length
    Runs (encodeQuantumCircuit c) cwTraceStage σ p σ p (cb B 195000 7)
      (E (Wcw c) (traceStageNG c t)) := by
  intro dW σ p
  have ht' : t < c.gates.length := by unfold Lcw at ht; exact ht
  have hWleK : (workFrontier c t).length ≤ cutwidth c := workFrontier_le_cutwidth c ht
  have hS'leW : (activeFrontier c (t + 1)).length ≤ (workFrontier c t).length :=
    filter_length_le_of_imp (List.finRange (n + c.ancillas)) (activePred c (t + 1)) (workPred c t) (fun u hu => (mem_workFrontier c t u).mp (activeFrontier_succ_sub_workFrontier c ht' u ((mem_activeFrontier c (t + 1) u).mpr hu)))
  let dS' := 2 ^ (activeFrontier c (t + 1)).length
  have hdWleD : dW ≤ Dcw c := Nat.pow_le_pow_right (by decide) hWleK
  have hdS'leD : dS' ≤ Dcw c := Nat.pow_le_pow_right (by decide) (Nat.le_trans hS'leW hWleK)
  have hDleA : Dcw c ≤ Acw c := cw_D_le_A c
  have hcσ : Clean σ := CWStepBase_clean c t dW
  have hσ_g : ∀ r : Rg, r.val < 20 → σ r = CWG c r := fun r hr => by
    have h1 : r ≠ cwDW := fun h => by subst h; simp at hr
    have h2 : r ≠ cwTB := fun h => by subst h; simp at hr
    have h3 : r ≠ cwTC := fun h => by subst h; simp at hr
    have h4 : r ≠ cwT  := fun h => by subst h; simp at hr
    simp [σ, CWStepBase, setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3, setR_other _ _ h4]
  have hσ_hi : ∀ r : Rg, 44 ≤ r.val → σ r = 0 := fun r hr => by
    have h1 : r ≠ cwDW := fun h => by subst h; simp at hr
    have h2 : r ≠ cwTB := fun h => by subst h; simp at hr
    have h3 : r ≠ cwTC := fun h => by subst h; simp at hr
    have h4 : r ≠ cwT  := fun h => by subst h; simp at hr
    simp [σ, CWStepBase, setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3, setR_other _ _ h4, CWG_hi c r (by omega)]
  have hσT : σ cwT = t := by simp (disch := decide) only [σ, CWStepBase, setR_other, setR_same]
  have hIncT : Runs (encodeQuantumCircuit c) (.inc cwT) σ p (setR σ cwT (t + 1)) p 1 [] := by
    refine ⟨1, Nat.le_refl _, ?_⟩
    have := Exec.inc (w := encodeQuantumCircuit c) cwT σ p
    simpa only [hσT] using this
  let ρ1 := setR σ cwT (t + 1)
  have hc1 : Clean ρ1 := hcσ.setR cwT (by decide) _
  have hCnt := cwCountPred_spec c B false rM cwX4 (by decide) (by decide) (by decide) (by decide)
    ρ1 p hc1
    (by simp (disch := decide) only [ρ1, setR_other, hσ_g rOQ (by decide), CWG_OQ])
    ⟨by simp (disch := decide) only [ρ1, setR_other, hσ_hi rFL (by decide)],
     by simp (disch := decide) only [ρ1, setR_other, hσ_hi rG1 (by decide)],
     by simp (disch := decide) only [ρ1, setR_other, hσ_hi rG2 (by decide)],
     by simp (disch := decide) only [ρ1, setR_other, hσ_hi rG3 (by decide)]⟩
    ⟨by simp (disch := decide) only [ρ1, setR_other, hσ_hi cwQ1 (by decide)],
     by simp (disch := decide) only [ρ1, setR_other, hσ_hi cwQ2 (by decide)],
     by simp (disch := decide) only [ρ1, setR_other, hσ_hi cwQ3 (by decide)],
     by simp (disch := decide) only [ρ1, setR_other, hσ_hi cwQ4 (by decide)],
     by simp (disch := decide) only [ρ1, setR_other, hσ_hi cwQ5 (by decide)]⟩
    ⟨by simp (disch := decide) only [ρ1, setR_other, hσ_hi cwX1 (by decide)],
     by simp (disch := decide) only [ρ1, setR_other, hσ_hi cwX2 (by decide)]⟩
    (by simp (disch := decide) only [ρ1, setR_other, hσ_hi cwX4 (by decide)])
    rfl
    (by simp (disch := decide) only [ρ1, setR_other, hσ_g rM (by decide), CWG_M, Mcw]; omega)
    (by simp (disch := decide) only [ρ1, setR_same]; unfold Lcw at ht; omega)
  simp (disch := decide) only [ρ1, setR_other, setR_same, hσ_g rM (by decide), CWG_M, Mcw, Bool.false_eq_true, ↓reduceIte] at hCnt
  have hTakeAll : (List.finRange (n + c.ancillas)).take (n + c.ancillas) = List.finRange (n + c.ancillas) :=
    List.take_of_length_le (by rw [List.length_finRange]; exact Nat.le_refl _)
  rw [hTakeAll] at hCnt
  change Runs (encodeQuantumCircuit c) (cwCountPred false rM cwX4) ρ1 p (setR ρ1 cwX4 (activeFrontier c (t + 1)).length) p (cb B 4500 4) [] at hCnt
  have hDecT : Runs (encodeQuantumCircuit c) (.dec cwT)
      (setR ρ1 cwX4 (activeFrontier c (t + 1)).length) p
      (setR σ cwX4 (activeFrontier c (t + 1)).length) p 2 [] := by
    refine ⟨2, Nat.le_refl _, ?_⟩
    have hEq : setR (setR ρ1 cwX4 (activeFrontier c (t + 1)).length) cwT
        ((setR ρ1 cwX4 (activeFrontier c (t + 1)).length) cwT - 1) =
        setR σ cwX4 (activeFrontier c (t + 1)).length := by
      funext r
      by_cases hT : r = cwT; · subst hT; simp [ρ1, setR_other _ _ (show cwT ≠ cwX4 by decide), setR_same, hσT]
      by_cases h4 : r = cwX4; · subst h4; simp [setR_other _ _ hT, setR_same]
      simp [ρ1, setR_other _ _ hT, setR_other _ _ h4]
    rw [← hEq]; exact Exec.dec cwT _ p
  let ρ2 := setR σ cwX4 (activeFrontier c (t + 1)).length
  have hc2 : Clean ρ2 := hcσ.setR cwX4 (by decide) _
  have hPow := cwPow2_spec (w := encodeQuantumCircuit c) B cwX4 cwX5
    (by decide) (by decide) (by decide) (by decide) (by decide) ρ2 p hc2
    (by simp (disch := decide) only [ρ2, setR_other, hσ_hi cwX5 (by decide)])
    (by simp (disch := decide) only [ρ2, setR_other, hσ_hi cwQ4 (by decide)])
    (by simp (disch := decide) only [ρ2, setR_other, hσ_hi cwQ5 (by decide)])
    (by simp only [ρ2, setR_same]; have : (activeFrontier c (t + 1)).length < dS' := Nat.lt_two_pow_self; omega)
    (by simp only [ρ2, setR_same]; change dS' ≤ B; omega)
  simp only [ρ2, setR_same] at hPow
  change Runs (encodeQuantumCircuit c) (cwPow2 cwX4 cwX5) ρ2 p (setR ρ2 cwX5 dS') p (cb B 1500 3) [] at hPow
  have hcl4 := clear_spec (w := encodeQuantumCircuit c) cwX4 (setR ρ2 cwX5 dS') p
  let ρ3 := setR σ cwX5 dS'
  have h3Eq : setR (setR ρ2 cwX5 dS') cwX4 0 = ρ3 := by
    funext r
    by_cases h4 : r = cwX4; · subst h4; simp [setR_same, ρ3, setR_other _ _ (show cwX4 ≠ cwX5 by decide), hσ_hi cwX4 (by decide)]
    by_cases h5 : r = cwX5; · subst h5; simp [setR_other _ _ h4, setR_same, ρ3]
    simp [ρ3, ρ2, setR_other _ _ h4, setR_other _ _ h5]
  rw [h3Eq] at hcl4
  have hsAC := setE_to (w := encodeQuantumCircuit c) B cwAC (by decide) (.reg cwX5) (by decide)
    ρ3 p (hcσ.setR cwX5 (by decide) _)
    (by simp [Ex.AllLe, ρ3, setR_same]; omega)
    (by simp (disch := decide) only [ρ3, setR_other, hσ_hi cwAC (by decide)])
    dS' (by simp [Ex.eval, ρ3, setR_same]) (by decide)
  have hcl5 := clear_spec (w := encodeQuantumCircuit c) cwX5 (setR ρ3 cwAC dS') p
  let ρ4 := setR σ cwAC dS'
  have h4Eq : setR (setR ρ3 cwAC dS') cwX5 0 = ρ4 := by
    funext r
    by_cases h5 : r = cwX5; · subst h5; simp [setR_same, ρ4, setR_other _ _ (show cwX5 ≠ cwAC by decide), hσ_hi cwX5 (by decide)]
    by_cases hAC : r = cwAC; · subst hAC; simp [setR_other _ _ h5, setR_same, ρ4]
    simp [ρ4, ρ3, setR_other _ _ h5, setR_other _ _ hAC]
  rw [h4Eq] at hcl5
  have hOuter : ∀ (rem a' : Nat), a' + rem = dS' →
      Runs (encodeQuantumCircuit c)
        (.whileNZ cwAC (.seq (loopE cwBIdx cwBC (.add (.reg cwAIdx) (.reg cwAC)) cwTraceCell)
          (.seq (.inc cwAIdx) (.dec cwAC))))
        (setR (setR σ cwAIdx a') cwAC rem) p
        (setR (setR σ cwAIdx dS') cwAC 0) p
        (rem * (cb B 175000 6 + 6) + 2)
        (E (Wcw c) ((List.range rem).flatMap fun i =>
          (List.range dS').flatMap fun b' => traceCellNG c t (a' + i) b')) := by
    intro rem; induction rem with
    | zero =>
      intro a' ha'
      have hEq : a' = dS' := by omega
      subst hEq
      refine ⟨2, by omega, ?_⟩
      have hz : (setR (setR σ cwAIdx dS') cwAC 0) cwAC = 0 := by simp [setR_same]
      have he := Exec.whileZ (w := encodeQuantumCircuit c) (r := cwAC)
        (body := .seq (loopE cwBIdx cwBC (.add (.reg cwAIdx) (.reg cwAC)) cwTraceCell) (.seq (.inc cwAIdx) (.dec cwAC)))
        (ρ := setR (setR σ cwAIdx dS') cwAC 0) (p := p) hz
      simpa only [List.range_zero, List.flatMap_nil, E_nil] using he
    | succ rem ih =>
      intro a' ha'
      let ρa := setR (setR σ cwAIdx a') cwAC (rem + 1)
      have ha'Lt : a' < dS' := by omega
      have hremEq : rem + 1 = dS' - a' := by omega
      have hInner := loopE_spec (w := encodeQuantumCircuit c) B cwBIdx cwBC (by decide) (by decide) (by decide)
        (.add (.reg cwAIdx) (.reg cwAC)) (by decide) cwTraceCell ρa p
        ((hcσ.setR cwAIdx (by decide) _).setR cwAC (by decide) _)
        (by simp (disch := decide) only [ρa, setR_other, hσ_hi cwBIdx (by decide)])
        (by simp (disch := decide) only [ρa, setR_other, hσ_hi cwBC (by decide)])
        (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρa, setR_other, setR_same]; omega)
        160000 5 (by decide)
        (fun b' => E (Wcw c) (traceCellNG c t a' b'))
        (fun b' hb' => by
          simp (disch := decide) only [Ex.eval, ρa, setR_other, setR_same] at hb' ⊢
          rw [ha'] at hb' ⊢
          have hBaseEq : setR (setR ρa cwBIdx b') cwBC (dS' - b') = CWCellBase c t dW dS' a' b' := by
            dsimp only [ρa, CWCellBase, σ]; rw [hremEq]
          rw [hBaseEq]
          exact cwTraceCell_spec c B t a' b' ht ha'Lt hb' hB)
      simp (disch := decide) only [Ex.eval, ρa, setR_other, setR_same, ha'] at hInner
      have hIncA : Runs (encodeQuantumCircuit c) (.inc cwAIdx) ρa p (setR ρa cwAIdx (a' + 1)) p 1 [] := by
        refine ⟨1, Nat.le_refl _, ?_⟩
        have := Exec.inc (w := encodeQuantumCircuit c) cwAIdx ρa p
        simpa (disch := decide) only [ρa, setR_other, setR_same] using this
      have hDecAC : Runs (encodeQuantumCircuit c) (.dec cwAC) (setR ρa cwAIdx (a' + 1)) p
          (setR (setR σ cwAIdx (a' + 1)) cwAC rem) p 2 [] := by
        refine ⟨2, Nat.le_refl _, ?_⟩
        have hEq : setR (setR ρa cwAIdx (a' + 1)) cwAC ((setR ρa cwAIdx (a' + 1)) cwAC - 1) =
            setR (setR σ cwAIdx (a' + 1)) cwAC rem := by
          funext r
          by_cases hAC : r = cwAC; · subst hAC; simp [ρa, setR_other _ _ (show cwAC ≠ cwAIdx by decide), setR_same]
          by_cases hA : r = cwAIdx; · subst hA; simp [setR_other _ _ hAC, setR_same]
          simp [ρa, setR_other _ _ hAC, setR_other _ _ hA]
        rw [← hEq]; exact Exec.dec cwAC _ p
      have hInner' := hInner.mono (C' := cb B 170000 6) (cb_c (by decide))
      have hBody : Runs (encodeQuantumCircuit c)
          (.seq (loopE cwBIdx cwBC (.add (.reg cwAIdx) (.reg cwAC)) cwTraceCell) (.seq (.inc cwAIdx) (.dec cwAC)))
          ρa p (setR (setR σ cwAIdx (a' + 1)) cwAC rem) p (cb B 175000 6 + 2)
          (E (Wcw c) ((List.range dS').flatMap fun b' => traceCellNG c t a' b')) :=
        ((hInner'.seq (hIncA.seq hDecAC)).mono (by have := Nat.one_le_pow 6 (B + 1) (by omega); unfold cb at *; omega)).out (by simp [E_flatMap])
      have hRest := ih (a' + 1) (by omega)
      rcases hBody with ⟨c1, hc1, he1⟩
      rcases hRest with ⟨c2, hc2, he2⟩
      refine ⟨c1 + c2 + 4, ?_, ?_⟩
      · rw [Nat.succ_mul]; omega
      · have hnz : ρa cwAC ≠ 0 := by simp [ρa, setR_same]
        have he := Exec.whileS hnz he1 he2
        have hOutEq : E (Wcw c) ((List.range dS').flatMap fun b' => traceCellNG c t a' b') ++
            E (Wcw c) ((List.range rem).flatMap fun i => (List.range dS').flatMap fun b' => traceCellNG c t (a' + 1 + i) b') =
            E (Wcw c) ((List.range (rem + 1)).flatMap fun i => (List.range dS').flatMap fun b' => traceCellNG c t (a' + i) b') := by
          rw [← E_append, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
          congr 1; simp [Nat.add_comm, Nat.add_left_comm]
        rw [← hOutEq]; exact he
  have hOuter0 := hOuter dS' 0 (by omega)
  have hInitEq : setR (setR σ cwAIdx 0) cwAC dS' = ρ4 := by
    funext r
    by_cases hAC : r = cwAC; · subst hAC; simp [ρ4, setR_same]
    by_cases hA : r = cwAIdx; · subst hA; simp [ρ4, setR_other _ _ hAC, setR_same, hσ_hi cwAIdx (by decide)]
    simp [ρ4, setR_other _ _ hAC, setR_other _ _ hA]
  rw [hInitEq] at hOuter0
  have hclA := clear_spec (w := encodeQuantumCircuit c) cwAIdx (setR (setR σ cwAIdx dS') cwAC 0) p
  have hEndEq : setR (setR (setR σ cwAIdx dS') cwAC 0) cwAIdx 0 = σ := by
    funext r
    by_cases hA : r = cwAIdx; · subst hA; simp [setR_same, hσ_hi cwAIdx (by decide)]
    by_cases hAC : r = cwAC; · subst hAC; simp [setR_other _ _ hA, setR_same, hσ_hi cwAC (by decide)]
    simp [setR_other _ _ hA, setR_other _ _ hAC]
  rw [hEndEq] at hclA
  have hLoopBound : dS' * (cb B 175000 6 + 6) + 2 ≤ cb B 180000 7 := by
    have h1 : dS' * (cb B 175000 6 + 6) ≤ B * (cb B 175000 6 + 6) := Nat.mul_le_mul_right _ (by omega)
    have h1' : B * (cb B 175000 6 + 6) = B * cb B 175000 6 + 6 * B := by rw [Nat.mul_add, Nat.mul_comm B 6]
    have h2 : B * cb B 175000 6 ≤ cb B 175000 7 := by
      unfold cb; rw [Nat.pow_succ]
      have : B ≤ B + 1 := Nat.le_succ B
      have hmul := Nat.mul_le_mul_left (175000 * (B + 1) ^ 6) this
      calc B * (175000 * (B + 1) ^ 6) = 175000 * (B + 1) ^ 6 * B := by rw [Nat.mul_comm]
        _ ≤ 175000 * (B + 1) ^ 6 * (B + 1) := hmul
        _ = 175000 * ((B + 1) ^ 6 * (B + 1)) := by rw [Nat.mul_assoc]
    have hlin := Nat.le_trans (cb_lin (B := B) 6 2 (Nat.le_refl B))
      (Nat.le_trans (cb_c (c' := 20) (by decide)) (cb_d (d' := 7) (by decide)))
    unfold cb at *; omega
  exact ((hIncT.seq (hCnt.seq (hDecT.seq (hPow.seq (hcl4.seq (hsAC.seq (hcl5.seq (hOuter0.seq hclA)))))))).mono (by
    have hv4 : setR ρ2 cwX5 dS' cwX4 ≤ B := by simp (disch := decide) only [ρ2, setR_other, setR_same]; have : (activeFrontier c (t + 1)).length < dS' := Nat.lt_two_pow_self; omega
    have hv5 : setR ρ3 cwAC dS' cwX5 ≤ B := by simp (disch := decide) only [ρ3, setR_other, setR_same]; omega
    have hvA : setR (setR σ cwAIdx dS') cwAC 0 cwAIdx ≤ B := by simp (disch := decide) only [setR_other, setR_same]; omega
    have hlin := Nat.le_trans (cb_lin (B := B) 18 10 (Nat.le_refl B))
      (Nat.le_trans (cb_c (c' := 40) (by decide)) (cb_d (d' := 7) (by decide)))
    have hd2 := cb_d (B := B) (c := 620) (d := 2) (d' := 7) (by decide)
    have hd3 := cb_d (B := B) (c := 1500) (d := 3) (d' := 7) (by decide)
    have hd4 := cb_d (B := B) (c := 4500) (d := 4) (d' := 7) (by decide)
    unfold cb at *; omega)).out (by simp [traceStageNG, dS', E_flatMap])

/-- Full contraction step `t` emitter: computes `cwDW = 2 ^ |workFrontier c t|`,
    runs `cwIntroStage`, `cwGateStage`, `cwTraceStage`, and clears `cwDW`. -/
def cwStep : Stmt NR :=
  .seq (cwCountPred true rM cwX4)
    (.seq (cwPow2 cwX4 cwDW)
      (.seq (clear cwX4)
        (.seq cwIntroStage
          (.seq cwGateStage
            (.seq cwTraceStage (clear cwDW))))))

theorem cwStep_spec {n : Nat} (c : QuantumCircuit n) (B t : Nat) (ht : t < Lcw c)
    (hB : 20 * (n + c.ancillas + Acw c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    let σ0 := setR (setR (setR (CWG c) cwT t) cwTC (Lcw c - t)) cwTB (tabBase c t)
    let p := (encodeQuantumCircuit c).length
    Runs (encodeQuantumCircuit c) cwStep σ0 p σ0 p (cb B 660000 7)
      (E (Wcw c) (stepNG c t)) := by
  intro σ0 p
  have hWleK : (workFrontier c t).length ≤ cutwidth c := workFrontier_le_cutwidth c ht
  let dW := 2 ^ (workFrontier c t).length
  have hdWleD : dW ≤ Dcw c := Nat.pow_le_pow_right (by decide) hWleK
  have hDleA : Dcw c ≤ Acw c := cw_D_le_A c
  have hWlt : (workFrontier c t).length < dW := Nat.lt_two_pow_self
  have hc0 : Clean σ0 :=
    (((CWG_clean c).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _
  have hσ0_hi : ∀ r : Rg, 20 ≤ r.val → r ≠ cwT → r ≠ cwTC → r ≠ cwTB → σ0 r = 0 := by
    intro r hr h1 h2 h3
    simp only [σ0, setR_other _ _ h3, setR_other _ _ h2, setR_other _ _ h1, CWG_hi c r hr]
  have hCnt := cwCountPred_spec c B true rM cwX4 (by decide) (by decide)
    (by decide) (by decide) σ0 p hc0
    (by simp (disch := decide) only [σ0, setR_other, CWG_OQ])
    ⟨hσ0_hi rFL (by decide) (by decide) (by decide) (by decide),
     hσ0_hi rG1 (by decide) (by decide) (by decide) (by decide),
     hσ0_hi rG2 (by decide) (by decide) (by decide) (by decide),
     hσ0_hi rG3 (by decide) (by decide) (by decide) (by decide)⟩
    ⟨hσ0_hi cwQ1 (by decide) (by decide) (by decide) (by decide),
     hσ0_hi cwQ2 (by decide) (by decide) (by decide) (by decide),
     hσ0_hi cwQ3 (by decide) (by decide) (by decide) (by decide),
     hσ0_hi cwQ4 (by decide) (by decide) (by decide) (by decide),
     hσ0_hi cwQ5 (by decide) (by decide) (by decide) (by decide)⟩
    ⟨hσ0_hi cwX1 (by decide) (by decide) (by decide) (by decide),
     hσ0_hi cwX2 (by decide) (by decide) (by decide) (by decide)⟩
    (hσ0_hi cwX4 (by decide) (by decide) (by decide) (by decide))
    rfl (by simp (disch := decide) only [σ0, setR_other, CWG_M]; unfold Mcw; omega)
    (by simp (disch := decide) only [σ0, setR_other, setR_same]; unfold Lcw at ht; omega)
  have hCntEq : ((List.finRange (n + c.ancillas)).take (σ0 rM)).filter (workPred c (σ0 cwT)) = workFrontier c t := by
    have hM : σ0 rM = n + c.ancillas := by simp (disch := decide) only [σ0, setR_other, CWG_M]; rfl
    have hT : σ0 cwT = t := by simp (disch := decide) only [σ0, setR_other, setR_same]
    rw [hM, hT, List.take_of_length_le (by simp)]; rfl
  simp only [↓reduceIte, hCntEq] at hCnt
  let ρ1 := setR σ0 cwX4 (workFrontier c t).length
  have hPow := cwPow2_spec (w := encodeQuantumCircuit c) B cwX4 cwDW (by decide) (by decide)
    (by decide) (by decide) (by decide) ρ1 p (hc0.setR _ (by decide) _)
    (by simp (disch := decide) only [ρ1, setR_other]; exact hσ0_hi cwDW (by decide) (by decide) (by decide) (by decide))
    (by simp (disch := decide) only [ρ1, setR_other]; exact hσ0_hi cwQ4 (by decide) (by decide) (by decide) (by decide))
    (by simp (disch := decide) only [ρ1, setR_other]; exact hσ0_hi cwQ5 (by decide) (by decide) (by decide) (by decide))
    (by simp only [ρ1, setR_same]; omega)
    (by simp only [ρ1, setR_same]; change dW ≤ B; omega)
  simp only [ρ1, setR_same] at hPow
  let ρ2 := setR ρ1 cwDW dW
  have hcl4 := clear_spec (w := encodeQuantumCircuit c) cwX4 ρ2 p
  have hStepEq : setR ρ2 cwX4 0 = CWStepBase c t dW := by
    funext r
    by_cases h4 : r = cwX4
    · subst h4; simp [setR_same, CWStepBase, setR_other _ _ (show cwX4 ≠ cwDW by decide),
        setR_other _ _ (show cwX4 ≠ cwTB by decide), setR_other _ _ (show cwX4 ≠ cwTC by decide),
        setR_other _ _ (show cwX4 ≠ cwT by decide), CWG_hi c cwX4 (by decide)]
    · by_cases hd : r = cwDW
      · subst hd; simp [ρ2, setR_other _ _ h4, setR_same, CWStepBase]
      · simp [ρ2, ρ1, σ0, setR_other _ _ h4, setR_other _ _ hd, CWStepBase]
  rw [hStepEq] at hcl4
  have hIntro := cwIntroStage_spec c B t ht hB
  have hGate := cwGateStage_spec c B t ht hB
  have hTrace := cwTraceStage_spec c B t ht hB
  have hclDW := clear_spec (w := encodeQuantumCircuit c) cwDW (CWStepBase c t dW) p
  have hEndEq : setR (CWStepBase c t dW) cwDW 0 = σ0 := by
    funext r
    by_cases hd : r = cwDW
    · subst hd; simp [setR_same, hσ0_hi cwDW (by decide) (by decide) (by decide) (by decide)]
    · simp [CWStepBase, σ0, setR_other _ _ hd]
  rw [hEndEq] at hclDW
  exact ((hCnt.seq (hPow.seq (hcl4.seq (hIntro.seq (hGate.seq (hTrace.seq hclDW)))))).mono (by
    have hv4 : ρ2 cwX4 ≤ B := by
      simp (disch := decide) only [ρ2, ρ1, setR_other, setR_same]; omega
    have hvDW : CWStepBase c t dW cwDW ≤ B := by simp only [CWStepBase, setR_same]; omega
    have hlin := Nat.le_trans (cb_lin (B := B) 12 4 (Nat.le_refl B))
      (Nat.le_trans (cb_c (c' := 20) (by decide)) (cb_d (d' := 7) (by decide)))
    have hd3 := cb_d (B := B) (c := 1500) (d := 3) (d' := 7) (by decide)
    have hd4 := cb_d (B := B) (c := 4500) (d := 4) (d' := 7) (by decide)
    have hd6a := cb_d (B := B) (c := 85000) (d := 6) (d' := 7) (by decide)
    have hd6b := cb_d (B := B) (c := 360000) (d := 6) (d' := 7) (by decide)
    unfold cb at *; omega)).out (by simp [stepNG, E_append, List.append_assoc])

/-- Loop over all `Lcw c` contraction steps `t = 0, ..., Lcw c - 1`. -/
def cwAllSteps : Stmt NR :=
  .seq (setE cwTC (.reg cwL))
    (.seq (setE cwTB (.const 1))
      (.seq (.whileNZ cwTC
        (.seq cwStep
          (.seq (.inc cwT)
            (.seq (.dec cwTC)
              (.seq (setE cwX1 (.reg cwSTRIDE))
                (move cwX1 cwTB))))))
        (.seq (clear cwT) (clear cwTB))))

theorem cwAllSteps_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (hB : 20 * (n + c.ancillas + Acw c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    let p := (encodeQuantumCircuit c).length
    Runs (encodeQuantumCircuit c) cwAllSteps (CWG c) p (CWG c) p (cb B 670000 8)
      (E (Wcw c) ((List.range (Lcw c)).flatMap (stepNG c))) := by
  intro p
  have hL_le : Lcw c ≤ B := by unfold Lcw; omega
  have hSt_le : STRIDEcw c ≤ B := by
    have := cw_layout_le c cwSTRIDE; rw [CWG_STRIDE] at this; omega
  have hsTC := setE_to (w := encodeQuantumCircuit c) B cwTC (by decide) (.reg cwL) (by decide)
    (CWG c) p (CWG_clean c)
    (by simp only [Ex.AllLe, CWG_L]; exact hL_le)
    (CWG_hi c cwTC (by decide)) (Lcw c) (by simp only [Ex.eval, CWG_L]) (by decide)
  let ρ1 := setR (CWG c) cwTC (Lcw c)
  have hsTB := setE_to (w := encodeQuantumCircuit c) B cwTB (by decide) (.const 1) (by decide)
    ρ1 p ((CWG_clean c).setR _ (by decide) _)
    (by simp only [Ex.AllLe]; omega)
    (by simp (disch := decide) only [ρ1, setR_other, CWG_hi c cwTB (by decide)])
    1 (by simp only [Ex.eval]) (by decide)
  let ρ2 := setR ρ1 cwTB 1
  let St : Nat → Regs NR := fun t =>
    setR (setR (setR (CWG c) cwT t) cwTC (Lcw c - t)) cwTB (tabBase c t)
  have hloop : ∀ (rem t : Nat), t + rem = Lcw c →
      Runs (encodeQuantumCircuit c)
        (.whileNZ cwTC (.seq cwStep (.seq (.inc cwT) (.seq (.dec cwTC) (.seq (setE cwX1 (.reg cwSTRIDE)) (move cwX1 cwTB))))))
        (St t) p (St (Lcw c)) p (rem * (cb B 665000 7 + 8) + 2)
        (E (Wcw c) ((List.range rem).flatMap fun i => stepNG c (t + i))) := by
    intro rem; induction rem with
    | zero =>
      intro t ht
      have hEq : t = Lcw c := by omega
      subst hEq
      refine ⟨2, by omega, ?_⟩
      have hz : St (Lcw c) cwTC = 0 := by simp (disch := decide) only [St, setR_other, setR_same, Nat.sub_self]
      simpa only [List.range_zero, List.flatMap_nil, E_nil] using
        Exec.whileZ (w := encodeQuantumCircuit c) (r := cwTC)
          (body := .seq cwStep (.seq (.inc cwT) (.seq (.dec cwTC) (.seq (setE cwX1 (.reg cwSTRIDE)) (move cwX1 cwTB)))))
          (ρ := St (Lcw c)) (p := p) hz
    | succ rem ih =>
      intro t ht
      have htLt : t < Lcw c := by omega
      have hStStep := cwStep_spec c B t htLt hB
      have hIncT : Runs (encodeQuantumCircuit c) (.inc cwT) (St t) p (setR (St t) cwT (t + 1)) p 1 [] := by
        refine ⟨1, Nat.le_refl _, ?_⟩
        have := Exec.inc (w := encodeQuantumCircuit c) cwT (St t) p
        simpa (disch := decide) only [St, setR_other, setR_same] using this
      let ρa := setR (St t) cwT (t + 1)
      have hDecTC : Runs (encodeQuantumCircuit c) (.dec cwTC) ρa p (setR ρa cwTC rem) p 2 [] := by
        refine ⟨2, Nat.le_refl _, ?_⟩
        have hval : ρa cwTC - 1 = rem := by
          simp (disch := decide) only [ρa, St, setR_other, setR_same]; omega
        rw [← hval]; exact Exec.dec cwTC ρa p
      let ρb := setR ρa cwTC rem
      have hcb : Clean ρb := ((((((CWG_clean c).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _)
      have hsX1 := setE_to (w := encodeQuantumCircuit c) B cwX1 (by decide) (.reg cwSTRIDE) (by decide)
        ρb p hcb
        (by simp (disch := decide) only [Ex.AllLe, ρb, ρa, St, setR_other, CWG_STRIDE]; exact hSt_le)
        (by simp (disch := decide) only [ρb, ρa, St, setR_other, CWG_hi c cwX1 (by decide)])
        (STRIDEcw c) (by simp (disch := decide) only [Ex.eval, ρb, ρa, St, setR_other, CWG_STRIDE]) (by decide)
      let ρc := setR ρb cwX1 (STRIDEcw c)
      have hMov := move_spec (w := encodeQuantumCircuit c) cwX1 cwTB (by decide) ρc p
      have hMovEq : setR (setR ρc cwX1 0) cwTB (ρc cwTB + ρc cwX1) = St (t + 1) := by
        have hTBval : ρc cwTB = tabBase c t := by simp (disch := decide) only [ρc, ρb, ρa, St, setR_other, setR_same]
        have hX1val : ρc cwX1 = STRIDEcw c := by simp only [ρc, setR_same]
        have hNext : tabBase c t + STRIDEcw c = tabBase c (t + 1) := by
          unfold tabBase; rw [Nat.succ_mul]; omega
        funext r
        by_cases hTB : r = cwTB
        · subst hTB; simp only [setR_same, hTBval, hX1val, hNext, St]
        by_cases hX1 : r = cwX1
        · subst hX1; simp (disch := decide) only [setR_other _ _ hTB, setR_same, St, setR_other, CWG_hi c cwX1 (by decide)]
        by_cases hTC : r = cwTC
        · subst hTC
          have hrem : Lcw c - (t + 1) = rem := by omega
          simp (disch := decide) only [ρc, ρb, setR_other _ _ hTB, setR_other _ _ hX1, setR_same, St, setR_other, hrem]
        by_cases hT : r = cwT
        · subst hT; simp (disch := decide) only [ρc, ρb, ρa, setR_other _ _ hTB, setR_other _ _ hX1, setR_other _ _ hTC, setR_same, St, setR_other]
        simp only [ρc, ρb, ρa, St, setR_other _ _ hTB, setR_other _ _ hX1, setR_other _ _ hTC, setR_other _ _ hT]
      rw [hMovEq] at hMov
      have hBody : Runs (encodeQuantumCircuit c)
          (.seq cwStep (.seq (.inc cwT) (.seq (.dec cwTC) (.seq (setE cwX1 (.reg cwSTRIDE)) (move cwX1 cwTB)))))
          (St t) p (St (t + 1)) p (cb B 665000 7 + 4) (E (Wcw c) (stepNG c t)) :=
        ((hStStep.seq (hIncT.seq (hDecTC.seq (hsX1.seq hMov)))).mono (by
          have hvX1 : ρc cwX1 ≤ B := by simp only [ρc, setR_same]; exact hSt_le
          have hlin := Nat.le_trans (cb_lin (B := B) 6 2 (Nat.le_refl B))
            (Nat.le_trans (cb_c (c' := 20) (by decide)) (cb_d (d' := 7) (by decide)))
          have hd2 := cb_d (B := B) (c := 620) (d := 2) (d' := 7) (by decide)
          have h1 := Nat.one_le_pow 7 (B + 1) (by omega)
          unfold cb at *; omega)).out (by simp)
      have hRest := ih (t + 1) (by omega)
      rcases hBody with ⟨c1, hc1, he1⟩
      rcases hRest with ⟨c2, hc2, he2⟩
      refine ⟨c1 + c2 + 4, ?_, ?_⟩
      · rw [Nat.succ_mul]; omega
      · have hnz : St t cwTC ≠ 0 := by simp (disch := decide) only [St, setR_other, setR_same]; omega
        have he := Exec.whileS hnz he1 he2
        have hOutEq : E (Wcw c) (stepNG c t) ++
            E (Wcw c) ((List.range rem).flatMap fun i => stepNG c (t + 1 + i)) =
            E (Wcw c) ((List.range (rem + 1)).flatMap fun i => stepNG c (t + i)) := by
          rw [← E_append, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
          congr 1; simp [Nat.add_comm, Nat.add_left_comm]
        rw [← hOutEq]; exact he
  have hloop0 := hloop (Lcw c) 0 (by omega)
  have hInitEq : St 0 = ρ2 := by
    funext r
    by_cases hTB : r = cwTB; · subst hTB; simp [St, ρ2, tabBase, setR_same]
    by_cases hTC : r = cwTC; · subst hTC; simp [St, ρ2, ρ1, setR_other _ _ hTB, setR_same]
    by_cases hT : r = cwT; · subst hT; simp [St, ρ2, ρ1, setR_other _ _ hTB, setR_other _ _ hTC, setR_same, CWG_hi c cwT (by decide)]
    simp [St, ρ2, ρ1, setR_other _ _ hTB, setR_other _ _ hTC, setR_other _ _ hT]
  rw [hInitEq] at hloop0
  have hclT := clear_spec (w := encodeQuantumCircuit c) cwT (St (Lcw c)) p
  have hclTB := clear_spec (w := encodeQuantumCircuit c) cwTB (setR (St (Lcw c)) cwT 0) p
  have hEndEq : setR (setR (St (Lcw c)) cwT 0) cwTB 0 = CWG c := by
    funext r
    by_cases hTB : r = cwTB; · subst hTB; simp [setR_same, CWG_hi c cwTB (by decide)]
    by_cases hT : r = cwT; · subst hT; simp [setR_other _ _ hTB, setR_same, CWG_hi c cwT (by decide)]
    by_cases hTC : r = cwTC; · subst hTC; simp [St, setR_other _ _ hTB, setR_other _ _ hT, setR_same, CWG_hi c cwTC (by decide)]
    simp [St, setR_other _ _ hTB, setR_other _ _ hT, setR_other _ _ hTC]
  rw [hEndEq] at hclTB
  have hLoopBound : Lcw c * (cb B 665000 7 + 8) + 2 ≤ cb B 666000 8 := by
    have h1 : Lcw c * (cb B 665000 7 + 8) ≤ B * (cb B 665000 7 + 8) := Nat.mul_le_mul_right _ hL_le
    have h1' : B * (cb B 665000 7 + 8) = B * cb B 665000 7 + 8 * B := by rw [Nat.mul_add, Nat.mul_comm B 8]
    have h2 : B * cb B 665000 7 ≤ cb B 665000 8 := by
      unfold cb; rw [Nat.pow_succ]
      calc B * (665000 * (B + 1) ^ 7) = 665000 * (B + 1) ^ 7 * B := by rw [Nat.mul_comm]
        _ ≤ 665000 * (B + 1) ^ 7 * (B + 1) := Nat.mul_le_mul_left _ (Nat.le_succ B)
        _ = 665000 * ((B + 1) ^ 7 * (B + 1)) := by rw [Nat.mul_assoc]
    have hlin := Nat.le_trans (cb_lin (B := B) 8 2 (Nat.le_refl B))
      (Nat.le_trans (cb_c (c' := 20) (by decide)) (cb_d (d' := 8) (by decide)))
    unfold cb at *; omega
  exact ((hsTC.seq (hsTB.seq (hloop0.seq (hclT.seq hclTB)))).mono (by
    have hvT : St (Lcw c) cwT ≤ B := by simp (disch := decide) only [St, setR_other, setR_same]; exact hL_le
    have hvTB : setR (St (Lcw c)) cwT 0 cwTB ≤ B := by
      simp (disch := decide) only [St, setR_other, setR_same]
      have hfb : tabBase c (Lcw c) ≤ finalBase c := by unfold finalBase; omega
      have hfbB := cw_layout_le c cwFB; rw [CWG_FB] at hfbB; omega
    have hlin := Nat.le_trans (cb_lin (B := B) 12 4 (Nat.le_refl B))
      (Nat.le_trans (cb_c (c' := 20) (by decide)) (cb_d (d' := 8) (by decide)))
    have hd2 := cb_d (B := B) (c := 620) (d := 2) (d' := 8) (by decide)
    unfold cb at *; omega)).out (by simp)

/-- Final acceptance-threshold readout emitter, part A (first two `addSubG` calls). -/
def cwFinalTouchedA : Stmt NR :=
  .seq (clear cwQ3)
    (.seq (setE cwX1 (.add (.const 1) (.mul (.reg cwL) (.reg cwSTRIDE))))
      (.seq (setE cwX2 (.mul (.add (.reg cwD) (.const 1)) (.reg cwB)))
        (.seq (move cwX2 cwX1)
          (.seq (setE cwX2 (.reg cwFB))
            (.seq (setE cwX3 (.add (.reg cwFB) (.reg cwB)))
              (.seq (cwEmitAddSub cwX4 cwX1 cwX1 cwX2 cwX3)
                (.seq (setE cwX5 (.add (.reg cwX3) (.reg cwC)))
                  (.seq (clear cwX3)
                    (.seq (setE cwX3 (.add (.reg cwX5) (.reg cwB)))
                      (.seq (cwEmitAddSub cwX4 cwX2 cwX1 cwX5 cwX3)
                        (.seq (clear cwX1) (clear cwX2))))))))))))

/-- Final acceptance-threshold readout emitter, part B (threshold, 3rd `addSubG`, output, clears). -/
def cwFinalTouchedB : Stmt NR :=
  .seq (setE cwX1 (.add (.reg cwX3) (.reg cwC)))
    (.seq (notM (.add (.reg cwX1) (.add (.reg rH) (.const 1))))
      (.seq (setE cwX2 (.add (.reg cwX1) (.reg cwB)))
        (.seq (clear cwX3)
          (.seq (setE cwX3 (.add (.reg cwX2) (.reg cwB)))
            (.seq (.inc cwX4)
              (.seq (cwEmitAddSub cwX4 cwX5 cwX1 cwX2 cwX3)
                (.seq (notM (.reg cwOUT))
                  (.seq (copyM (.add (.reg cwX2) (.sub (.reg cwB) (.const 1))) (.reg cwOUT))
                    (.seq (clear cwX1)
                      (.seq (clear cwX2)
                        (.seq (clear cwX3)
                          (.seq (clear cwX4) (clear cwX5)))))))))))))

def cwFinalTouched : Stmt NR := .seq cwFinalTouchedA cwFinalTouchedB

private theorem cwFinalTouchedA_spec {n : Nat} (c : QuantumCircuit n) (B v3 p : Nat)
    (htch : gatesTouch c.output c.gates = true) (hv3L : v3 ≤ c.gates.length)
    (hB : 20 * (n + c.ancillas + Acw c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    let rVal := tabBase c (Lcw c) + cellOff c 1 1
    Runs (encodeQuantumCircuit c) cwFinalTouchedA (setR (CWG c) cwQ3 v3) p
      (setR (setR (CWG c) cwX5 (t3Base c)) cwX3 (t3Carry c)) p (cb B 140000 3)
      (E (Wcw c) (addSubG (Bcw c) false rVal rVal (t2Base c) (t2Carry c) ++
        addSubG (Bcw c) false (t2Base c) rVal (t3Base c) (t3Carry c))) := by
  intro rVal
  have hD2 : 2 ≤ Dcw c := by
    have hpos : 0 < cutwidth c := by
      obtain ⟨g, hgm, hgt⟩ := List.any_eq_true.mp htch
      obtain ⟨k, hk, hkg⟩ := List.mem_iff_getElem.mp hgm
      have hmem : c.output ∈ workFrontier c k := by
        rw [mem_workFrontier]; unfold workPred
        simp only [hk, getElem?_pos, hkg, hgt, Bool.or_true]
      have hlen : 1 ≤ (workFrontier c k).length := List.length_pos_of_mem hmem
      have hle := workFrontier_le_cutwidth c (show k < Lcw c from hk)
      omega
    unfold Dcw Kcw
    exact Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hpos)
  have hCell11 : (Dcw c + 1) * Bcw c ≤ TBYTEScw c := by
    unfold TBYTEScw CELLScw
    apply Nat.mul_le_mul_right
    have : 2 * Dcw c ≤ Dcw c * Dcw c := Nat.mul_le_mul_right _ hD2
    omega
  have hrVal_le : rVal ≤ finalBase c := by
    unfold rVal finalBase cellOff; simp only [Nat.one_mul]; omega
  have hfb_le : finalBase c ≤ Acw c := by
    unfold Acw OUTcw diffCarry diffBase thrBase t3Carry t3Base t2Carry t2Base; omega
  have h16B : 16 * Bcw c ≤ Acw c := by
    unfold Acw OUTcw diffCarry diffBase thrBase t3Carry t3Base t2Carry t2Base Ccw; omega
  have hB_le : Bcw c ≤ Acw c := by omega
  have hC_le : Ccw c ≤ Acw c := by
    unfold Acw OUTcw diffCarry diffBase thrBase t3Carry t3Base t2Carry t2Base; omega
  have hT2_le : t2Base c ≤ Acw c := hfb_le
  have hT2C_le : t2Carry c ≤ Acw c := by unfold Acw OUTcw diffCarry diffBase thrBase t3Carry t3Base t2Carry t2Base; omega
  have hT3_le : t3Base c ≤ Acw c := by unfold Acw OUTcw diffCarry diffBase thrBase t3Carry t3Base t2Carry t2Base; omega
  have hT3C_le : t3Carry c ≤ Acw c := by unfold Acw OUTcw diffCarry diffBase thrBase t3Carry t3Base t2Carry t2Base; omega
  have hW_le : Wcw c ≤ n + Acw c := Nat.le_refl _
  let ρ2 := setR (CWG c) cwQ3 v3
  have hcl3 := clear_spec (w := encodeQuantumCircuit c) cwQ3 ρ2 p
  have hcl3Eq : setR ρ2 cwQ3 0 = CWG c := by
    funext r; by_cases h3 : r = cwQ3
    · subst h3; simp [setR_same, CWG_hi c cwQ3 (by decide)]
    · simp [ρ2, setR_other _ _ h3]
  rw [hcl3Eq] at hcl3
  have s1 := setE_to (w := encodeQuantumCircuit c) B cwX1 (by decide)
    (.add (.const 1) (.mul (.reg cwL) (.reg cwSTRIDE))) (by decide) (CWG c) p (CWG_clean c)
    (by simp only [Ex.AllLe, Ex.eval, CWG_L, CWG_STRIDE]
        have h1 : Lcw c * STRIDEcw c ≤ finalBase c := by unfold finalBase tabBase; omega
        have h2 := cw_layout_le c cwSTRIDE; rw [CWG_STRIDE] at h2; unfold Lcw at h1 ⊢; omega)
    (CWG_hi c cwX1 (by decide)) (tabBase c (Lcw c)) (by simp only [Ex.eval, CWG_L, CWG_STRIDE, tabBase]) (by decide)
  let τ1 := setR (CWG c) cwX1 (tabBase c (Lcw c))
  have s2 := setE_to (w := encodeQuantumCircuit c) B cwX2 (by decide)
    (.mul (.add (.reg cwD) (.const 1)) (.reg cwB)) (by decide) τ1 p ((CWG_clean c).setR _ (by decide) _)
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, τ1, setR_other, CWG_D, CWG_B]
        have hD := cw_D_le_A c; have hTB : TBYTEScw c ≤ Acw c := by unfold finalBase at hfb_le; omega
        omega)
    (by simp (disch := decide) only [τ1, setR_other, CWG_hi c cwX2 (by decide)])
    ((Dcw c + 1) * Bcw c) (by simp (disch := decide) only [Ex.eval, τ1, setR_other, CWG_D, CWG_B]) (by decide)
  let τ2 := setR τ1 cwX2 ((Dcw c + 1) * Bcw c)
  have s3 := move_spec (w := encodeQuantumCircuit c) cwX2 cwX1 (by decide) τ2 p
  have s3Eq : setR (setR τ2 cwX2 0) cwX1 (τ2 cwX1 + τ2 cwX2) = setR (CWG c) cwX1 rVal := by
    funext r
    by_cases h1 : r = cwX1
    · subst h1; simp [τ2, τ1, setR_same, setR_other _ _ (show cwX1 ≠ cwX2 by decide), rVal, tabBase, cellOff]
    by_cases h2 : r = cwX2
    · subst h2; simp [setR_other _ _ h1, setR_same, CWG_hi c cwX2 (by decide)]
    simp [τ2, τ1, setR_other _ _ h1, setR_other _ _ h2]
  rw [s3Eq] at s3
  let τ3 := setR (CWG c) cwX1 rVal
  have s4 := setE_to (w := encodeQuantumCircuit c) B cwX2 (by decide) (.reg cwFB) (by decide) τ3 p
    ((CWG_clean c).setR _ (by decide) _)
    (by simp (disch := decide) only [Ex.AllLe, τ3, setR_other, CWG_FB]; omega)
    (by simp (disch := decide) only [τ3, setR_other, CWG_hi c cwX2 (by decide)])
    (t2Base c) (by simp (disch := decide) only [Ex.eval, τ3, setR_other, CWG_FB, t2Base]) (by decide)
  let τ4 := setR τ3 cwX2 (t2Base c)
  have s5 := setE_to (w := encodeQuantumCircuit c) B cwX3 (by decide) (.add (.reg cwFB) (.reg cwB)) (by decide) τ4 p
    (((CWG_clean c).setR _ (by decide) _).setR _ (by decide) _)
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, τ4, τ3, setR_other, CWG_FB, CWG_B]; omega)
    (by simp (disch := decide) only [τ4, τ3, setR_other, CWG_hi c cwX3 (by decide)])
    (t2Carry c) (by simp (disch := decide) only [Ex.eval, τ4, τ3, setR_other, CWG_FB, CWG_B, t2Carry, t2Base]) (by decide)
  let τ5 := setR τ4 cwX3 (t2Carry c)
  have hc5 : Clean τ5 := ((((CWG_clean c).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _)
  have s6 := cwEmitAddSub_spec (w := encodeQuantumCircuit c) B cwX4 cwX1 cwX1 cwX2 cwX3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) τ5 p hc5
    (by simp (disch := decide) only [τ5, τ4, τ3, setR_other, CWG_hi c cwQ2 (by decide)])
    (by simp (disch := decide) only [τ5, τ4, τ3, setR_other, CWG_hi c cwQ3 (by decide)])
    (by simp (disch := decide) only [τ5, τ4, τ3, setR_other, CWG_hi c cwQ4 (by decide)])
    (by simp (disch := decide) only [τ5, τ4, τ3, setR_other, CWG_hi c cwX4 (by decide)]; omega)
    (by simp (disch := decide) only [τ5, τ4, τ3, setR_other, CWG_B]; omega)
    (by simp (disch := decide) only [τ5, τ4, τ3, setR_other, setR_same, CWG_B, CWG_W]; omega)
  simp (disch := decide) only [τ5, τ4, τ3, setR_other, setR_same, CWG_B, CWG_W, CWG_hi c cwX4 (by decide), ne_eq, not_true_eq_false, decide_false] at s6
  have s7 := setE_to (w := encodeQuantumCircuit c) B cwX5 (by decide) (.add (.reg cwX3) (.reg cwC)) (by decide) τ5 p hc5
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, τ5, τ4, τ3, setR_other, setR_same, CWG_C]; omega)
    (by simp (disch := decide) only [τ5, τ4, τ3, setR_other, CWG_hi c cwX5 (by decide)])
    (t3Base c) (by simp (disch := decide) only [Ex.eval, τ5, τ4, τ3, setR_other, setR_same, CWG_C, t3Base]) (by decide)
  let τ6 := setR τ5 cwX5 (t3Base c)
  have s8 := clear_spec (w := encodeQuantumCircuit c) cwX3 τ6 p
  let τ7 := setR τ6 cwX3 0
  have s9 := setE_to (w := encodeQuantumCircuit c) B cwX3 (by decide) (.add (.reg cwX5) (.reg cwB)) (by decide) τ7 p
    ((hc5.setR _ (by decide) _).setR _ (by decide) _)
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, τ7, τ6, τ5, τ4, τ3, setR_other, setR_same, CWG_B]; omega)
    (by simp only [τ7, setR_same])
    (t3Carry c) (by simp (disch := decide) only [Ex.eval, τ7, τ6, τ5, τ4, τ3, setR_other, setR_same, CWG_B, t3Carry]) (by decide)
  let τ8 := setR τ7 cwX3 (t3Carry c)
  have hc8 : Clean τ8 := (((hc5.setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _)
  have s10 := cwEmitAddSub_spec (w := encodeQuantumCircuit c) B cwX4 cwX2 cwX1 cwX5 cwX3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) τ8 p hc8
    (by simp (disch := decide) only [τ8, τ7, τ6, τ5, τ4, τ3, setR_other, CWG_hi c cwQ2 (by decide)])
    (by simp (disch := decide) only [τ8, τ7, τ6, τ5, τ4, τ3, setR_other, CWG_hi c cwQ3 (by decide)])
    (by simp (disch := decide) only [τ8, τ7, τ6, τ5, τ4, τ3, setR_other, CWG_hi c cwQ4 (by decide)])
    (by simp (disch := decide) only [τ8, τ7, τ6, τ5, τ4, τ3, setR_other, CWG_hi c cwX4 (by decide)]; omega)
    (by simp (disch := decide) only [τ8, τ7, τ6, τ5, τ4, τ3, setR_other, CWG_B]; omega)
    (by simp (disch := decide) only [τ8, τ7, τ6, τ5, τ4, τ3, setR_other, setR_same, CWG_B, CWG_W]; omega)
  simp (disch := decide) only [τ8, τ7, τ6, τ5, τ4, τ3, setR_other, setR_same, CWG_B, CWG_W, CWG_hi c cwX4 (by decide), ne_eq, not_true_eq_false, decide_false] at s10
  have s11 := clear_spec (w := encodeQuantumCircuit c) cwX1 τ8 p
  have s12 := clear_spec (w := encodeQuantumCircuit c) cwX2 (setR τ8 cwX1 0) p
  have hEndA : setR (setR τ8 cwX1 0) cwX2 0 = setR (setR (CWG c) cwX5 (t3Base c)) cwX3 (t3Carry c) := by
    funext r
    by_cases h2 : r = cwX2; · subst h2; simp [setR_same, setR_other _ _ (show cwX2 ≠ cwX3 by decide), setR_other _ _ (show cwX2 ≠ cwX5 by decide), CWG_hi c cwX2 (by decide)]
    by_cases h1 : r = cwX1; · subst h1; simp [setR_other _ _ h2, setR_same, setR_other _ _ (show cwX1 ≠ cwX3 by decide), setR_other _ _ (show cwX1 ≠ cwX5 by decide), CWG_hi c cwX1 (by decide)]
    by_cases h3 : r = cwX3; · subst h3; simp [τ8, setR_other _ _ h2, setR_other _ _ h1, setR_same]
    by_cases h5 : r = cwX5; · subst h5; simp [τ8, τ7, τ6, setR_other _ _ h2, setR_other _ _ h1, setR_other _ _ h3, setR_same]
    simp [τ8, τ7, τ6, τ5, τ4, τ3, setR_other _ _ h2, setR_other _ _ h1, setR_other _ _ h3, setR_other _ _ h5]
  rw [hEndA] at s12
  exact ((hcl3.seq (s1.seq (s2.seq (s3.seq (s4.seq (s5.seq (s6.seq (s7.seq (s8.seq (s9.seq (s10.seq (s11.seq s12)))))))))))).mono (by
    have hvq3 : ρ2 cwQ3 ≤ B := by simp only [ρ2, setR_same]; omega
    have hvt2 : τ2 cwX2 ≤ B := by simp only [τ2, setR_same]; have hTB : TBYTEScw c ≤ Acw c := by unfold finalBase at hfb_le; omega
                                  omega
    have hvt6 : τ6 cwX3 ≤ B := by simp (disch := decide) only [τ6, τ5, setR_other, setR_same]; omega
    have hvt8a : τ8 cwX1 ≤ B := by simp (disch := decide) only [τ8, τ7, τ6, τ5, τ4, τ3, setR_other, setR_same]; omega
    have hvt9b : setR τ8 cwX1 0 cwX2 ≤ B := by simp (disch := decide) only [τ8, τ7, τ6, τ5, τ4, τ3, setR_other, setR_same]; omega
    have hlin := Nat.le_trans (cb_lin (B := B) 30 20 (Nat.le_refl B))
      (Nat.le_trans (cb_c (c' := 60) (by decide)) (cb_d (d' := 3) (by decide)))
    have hd2 := cb_d (B := B) (c := 620) (d := 2) (d' := 3) (by decide)
    unfold cb at *; omega)).out (by simp [E_append])

private theorem cwFinalTouchedB_spec {n : Nat} (c : QuantumCircuit n) (B p : Nat)
    (hB : 20 * (n + c.ancillas + Acw c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    Runs (encodeQuantumCircuit c) cwFinalTouchedB
      (setR (setR (CWG c) cwX5 (t3Base c)) cwX3 (t3Carry c)) p (CWG c) p (cb B 85000 3)
      (E (Wcw c) (notG (thrBase c + (Hcw c + 1)) ++
        addSubG (Bcw c) true (t3Base c) (thrBase c) (diffBase c) (diffCarry c) ++
        notG (OUTcw c) ++
        copyG (diffBase c + (Bcw c - 1)) (OUTcw c))) := by
  have h16B : 16 * Bcw c ≤ Acw c := by
    unfold Acw OUTcw diffCarry diffBase thrBase t3Carry t3Base t2Carry t2Base Ccw; omega
  have hB_le : Bcw c ≤ Acw c := by omega
  have hC_le : Ccw c ≤ Acw c := by
    unfold Acw OUTcw diffCarry diffBase thrBase t3Carry t3Base t2Carry t2Base; omega
  have hT3_le : t3Base c ≤ Acw c := by unfold Acw OUTcw diffCarry diffBase thrBase t3Carry t3Base t2Carry t2Base; omega
  have hT3C_le : t3Carry c ≤ Acw c := by unfold Acw OUTcw diffCarry diffBase thrBase t3Carry t3Base t2Carry t2Base; omega
  have hThr_le : thrBase c ≤ Acw c := by unfold Acw OUTcw diffCarry diffBase thrBase t3Carry t3Base t2Carry t2Base; omega
  have hDiff_le : diffBase c ≤ Acw c := by unfold Acw OUTcw diffCarry diffBase thrBase t3Carry t3Base t2Carry t2Base; omega
  have hDiffC_le : diffCarry c ≤ Acw c := by unfold Acw OUTcw diffCarry diffBase thrBase t3Carry t3Base t2Carry t2Base; omega
  have hOUT_le : OUTcw c ≤ Acw c := by unfold Acw; omega
  have hW_le : Wcw c ≤ n + Acw c := Nat.le_refl _
  let τ0 := setR (setR (CWG c) cwX5 (t3Base c)) cwX3 (t3Carry c)
  have hc0 : Clean τ0 := ((CWG_clean c).setR _ (by decide) _).setR _ (by decide) _
  have s13 := setE_to (w := encodeQuantumCircuit c) B cwX1 (by decide) (.add (.reg cwX3) (.reg cwC)) (by decide) τ0 p hc0
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, τ0, setR_other, setR_same, CWG_C]; omega)
    (by simp (disch := decide) only [τ0, setR_other, CWG_hi c cwX1 (by decide)])
    (thrBase c) (by simp (disch := decide) only [Ex.eval, τ0, setR_other, setR_same, CWG_C, thrBase]) (by decide)
  let τ1 := setR τ0 cwX1 (thrBase c)
  have hc1 : Clean τ1 := hc0.setR _ (by decide) _
  have s14 := notM_spec (w := encodeQuantumCircuit c) B (.add (.reg cwX1) (.add (.reg rH) (.const 1))) (by decide) τ1 p hc1
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, τ1, τ0, setR_other, setR_same, CWG_H]
        have hHB : Hcw c ≤ Bcw c := by unfold Bcw; omega
        omega)
    (by simp (disch := decide) only [Ex.eval, τ1, τ0, setR_other, setR_same, CWG_H, CWG_W]
        have hHB : Hcw c + 1 < Bcw c := by unfold Bcw; omega
        unfold Wcw Acw OUTcw diffCarry diffBase thrBase; omega)
  simp (disch := decide) only [Ex.eval, τ1, τ0, setR_other, setR_same, CWG_H, CWG_W] at s14
  have s15 := setE_to (w := encodeQuantumCircuit c) B cwX2 (by decide) (.add (.reg cwX1) (.reg cwB)) (by decide) τ1 p hc1
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, τ1, τ0, setR_other, setR_same, CWG_B]; omega)
    (by simp (disch := decide) only [τ1, τ0, setR_other, CWG_hi c cwX2 (by decide)])
    (diffBase c) (by simp (disch := decide) only [Ex.eval, τ1, τ0, setR_other, setR_same, CWG_B, diffBase]) (by decide)
  let τ2 := setR τ1 cwX2 (diffBase c)
  have s16 := clear_spec (w := encodeQuantumCircuit c) cwX3 τ2 p
  let τ3 := setR τ2 cwX3 0
  have s17 := setE_to (w := encodeQuantumCircuit c) B cwX3 (by decide) (.add (.reg cwX2) (.reg cwB)) (by decide) τ3 p
    ((hc1.setR _ (by decide) _).setR _ (by decide) _)
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, τ3, τ2, τ1, τ0, setR_other, setR_same, CWG_B]; omega)
    (by simp only [τ3, setR_same])
    (diffCarry c) (by simp (disch := decide) only [Ex.eval, τ3, τ2, τ1, τ0, setR_other, setR_same, CWG_B, diffCarry]) (by decide)
  let τ4 := setR τ3 cwX3 (diffCarry c)
  have s18 : Runs (encodeQuantumCircuit c) (.inc cwX4) τ4 p (setR τ4 cwX4 1) p 1 [] := by
    refine ⟨1, Nat.le_refl _, ?_⟩
    have := Exec.inc (w := encodeQuantumCircuit c) cwX4 τ4 p
    simpa (disch := decide) only [τ4, τ3, τ2, τ1, τ0, setR_other, CWG_hi c cwX4 (by decide)] using this
  let τ5 := setR τ4 cwX4 1
  have hc5 : Clean τ5 := ((((hc1.setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _)
  have s19 := cwEmitAddSub_spec (w := encodeQuantumCircuit c) B cwX4 cwX5 cwX1 cwX2 cwX3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) τ5 p hc5
    (by simp (disch := decide) only [τ5, τ4, τ3, τ2, τ1, τ0, setR_other, CWG_hi c cwQ2 (by decide)])
    (by simp (disch := decide) only [τ5, τ4, τ3, τ2, τ1, τ0, setR_other, CWG_hi c cwQ3 (by decide)])
    (by simp (disch := decide) only [τ5, τ4, τ3, τ2, τ1, τ0, setR_other, CWG_hi c cwQ4 (by decide)])
    (by simp only [τ5, setR_same]; omega)
    (by simp (disch := decide) only [τ5, τ4, τ3, τ2, τ1, τ0, setR_other, CWG_B]; omega)
    (by simp (disch := decide) only [τ5, τ4, τ3, τ2, τ1, τ0, setR_other, setR_same, CWG_B, CWG_W]; omega)
  simp (disch := decide) only [τ5, τ4, τ3, τ2, τ1, τ0, setR_other, setR_same, CWG_B, CWG_W, ne_eq, Nat.one_ne_zero, not_false_eq_true, decide_true] at s19
  have s20 := notM_spec (w := encodeQuantumCircuit c) B (.reg cwOUT) (by decide) τ5 p hc5
    (by simp (disch := decide) only [Ex.AllLe, τ5, τ4, τ3, τ2, τ1, τ0, setR_other, CWG_OUT]; omega)
    (by simp (disch := decide) only [Ex.eval, τ5, τ4, τ3, τ2, τ1, τ0, setR_other, CWG_OUT, CWG_W]; omega)
  simp (disch := decide) only [Ex.eval, τ5, τ4, τ3, τ2, τ1, τ0, setR_other, CWG_OUT, CWG_W] at s20
  have s21 := copyM_spec (w := encodeQuantumCircuit c) B
    (.add (.reg cwX2) (.sub (.reg cwB) (.const 1))) (.reg cwOUT)
    (by decide) (by decide) τ5 p hc5
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, τ5, τ4, τ3, τ2, τ1, τ0, setR_other, setR_same, CWG_B]; omega)
    (by simp (disch := decide) only [Ex.AllLe, τ5, τ4, τ3, τ2, τ1, τ0, setR_other, CWG_OUT]; omega)
    (by simp (disch := decide) only [Ex.eval, τ5, τ4, τ3, τ2, τ1, τ0, setR_other, setR_same, CWG_B, CWG_OUT, CWG_W]; omega)
  simp (disch := decide) only [Ex.eval, τ5, τ4, τ3, τ2, τ1, τ0, setR_other, setR_same, CWG_B, CWG_OUT, CWG_W] at s21
  have c1 := clear_spec (w := encodeQuantumCircuit c) cwX1 τ5 p
  have c2 := clear_spec (w := encodeQuantumCircuit c) cwX2 (setR τ5 cwX1 0) p
  have c3 := clear_spec (w := encodeQuantumCircuit c) cwX3 (setR (setR τ5 cwX1 0) cwX2 0) p
  have c4 := clear_spec (w := encodeQuantumCircuit c) cwX4 (setR (setR (setR τ5 cwX1 0) cwX2 0) cwX3 0) p
  have c5 := clear_spec (w := encodeQuantumCircuit c) cwX5 (setR (setR (setR (setR τ5 cwX1 0) cwX2 0) cwX3 0) cwX4 0) p
  have hc5Eq : setR (setR (setR (setR (setR τ5 cwX1 0) cwX2 0) cwX3 0) cwX4 0) cwX5 0 = CWG c := by
    funext r
    by_cases h5 : r = cwX5; · subst h5; simp [setR_same, CWG_hi c cwX5 (by decide)]
    by_cases h4 : r = cwX4; · subst h4; simp [setR_other _ _ h5, setR_same, CWG_hi c cwX4 (by decide)]
    by_cases h3 : r = cwX3; · subst h3; simp [setR_other _ _ h5, setR_other _ _ h4, setR_same, CWG_hi c cwX3 (by decide)]
    by_cases h2 : r = cwX2; · subst h2; simp [setR_other _ _ h5, setR_other _ _ h4, setR_other _ _ h3, setR_same, CWG_hi c cwX2 (by decide)]
    by_cases h1 : r = cwX1; · subst h1; simp [setR_other _ _ h5, setR_other _ _ h4, setR_other _ _ h3, setR_other _ _ h2, setR_same, CWG_hi c cwX1 (by decide)]
    simp [τ5, τ4, τ3, τ2, τ1, τ0,
      setR_other _ _ h5, setR_other _ _ h4, setR_other _ _ h3, setR_other _ _ h2, setR_other _ _ h1]
  rw [hc5Eq] at c5
  exact ((s13.seq (s14.seq (s15.seq (s16.seq (s17.seq (s18.seq (s19.seq (s20.seq (s21.seq
    (c1.seq (c2.seq (c3.seq (c4.seq c5))))))))))))).mono (by
      have hvt2 : τ2 cwX3 ≤ B := by simp (disch := decide) only [τ2, τ1, τ0, setR_other, setR_same]; omega
      have hvc1 : τ5 cwX1 ≤ B := by simp (disch := decide) only [τ5, τ4, τ3, τ2, τ1, setR_other, setR_same]; omega
      have hvc2 : setR τ5 cwX1 0 cwX2 ≤ B := by simp (disch := decide) only [τ5, τ4, τ3, τ2, setR_other, setR_same]; omega
      have hvc3 : setR (setR τ5 cwX1 0) cwX2 0 cwX3 ≤ B := by simp (disch := decide) only [τ5, τ4, setR_other, setR_same]; omega
      have hvc4 : setR (setR (setR τ5 cwX1 0) cwX2 0) cwX3 0 cwX4 ≤ B := by simp (disch := decide) only [τ5, setR_other, setR_same]; omega
      have hvc5 : setR (setR (setR (setR τ5 cwX1 0) cwX2 0) cwX3 0) cwX4 0 cwX5 ≤ B := by simp (disch := decide) only [τ5, τ4, τ3, τ2, τ1, τ0, setR_other, setR_same]; omega
      have hlin := Nat.le_trans (cb_lin (B := B) 40 20 (Nat.le_refl B))
        (Nat.le_trans (cb_c (c' := 60) (by decide)) (cb_d (d' := 3) (by decide)))
      have hd2a := cb_d (B := B) (c := 620) (d := 2) (d' := 3) (by decide)
      have hd2b := cb_d (B := B) (c := 3000) (d := 2) (d' := 3) (by decide)
      have hd2c := cb_d (B := B) (c := 6000) (d := 2) (d' := 3) (by decide)
      unfold cb at *; omega)).out (by simp [E_append, List.append_assoc])

def cwFinalStage : Stmt NR :=
  .seq (cwScanWire cwT rOQ)
    (.seq (clear cwQ1)
      (.seq (clear cwQ2)
        (ifE (.reg cwQ3)
          (ifE (.sub (.reg rANC) (.reg rOQ))
            (copyM (.add (.reg cwA) (.sub (.reg rOQ) (.reg rANC))) (.reg cwOUT))
            .skip)
          cwFinalTouched)))

theorem cwFinalStage_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (hB : 20 * (n + c.ancillas + Acw c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    let p := (encodeQuantumCircuit c).length
    Runs (encodeQuantumCircuit c) cwFinalStage (CWG c) p (CWG c) p (cb B 250000 3)
      (E (Wcw c) (finalStageNG c)) := by
  intro p
  have hOUT_le : OUTcw c ≤ Acw c := by unfold Acw; omega
  have hScan := cwScanWire_spec c B cwT rOQ (by decide) (by decide) (by decide) (by decide)
    (CWG c) p (CWG_clean c)
    ⟨CWG_hi c rFL (by decide), CWG_hi c rG1 (by decide), CWG_hi c rG2 (by decide), CWG_hi c rG3 (by decide)⟩
    ⟨CWG_hi c cwQ1 (by decide), CWG_hi c cwQ2 (by decide), CWG_hi c cwQ3 (by decide), CWG_hi c cwQ4 (by decide)⟩
    (by omega) c.output.isLt
    (by simp only [CWG_hi c cwT (by decide)]; omega)
  rcases hScan with ⟨v1, v2, v3, _, _, hv3, hv1L, hv2L, hv3L, hScanR⟩
  have hT0 : CWG c cwT = 0 := CWG_hi c cwT (by decide)
  have hDrop0 : c.gates.drop (CWG c cwT) = c.gates := by rw [hT0]; simp
  have hOQeq : (⟨CWG c rOQ, c.output.isLt⟩ : Fin (n + c.ancillas)) = c.output := Fin.ext rfl
  rw [hDrop0, hOQeq] at hv3
  let ρ1 := setR (setR (setR (CWG c) cwQ1 v1) cwQ2 v2) cwQ3 v3
  have hcl1 := clear_spec (w := encodeQuantumCircuit c) cwQ1 ρ1 p
  have hcl2 := clear_spec (w := encodeQuantumCircuit c) cwQ2 (setR ρ1 cwQ1 0) p
  have hρ2Eq : setR (setR ρ1 cwQ1 0) cwQ2 0 = setR (CWG c) cwQ3 v3 := by
    funext r
    by_cases h2 : r = cwQ2; · subst h2; simp [setR_same, setR_other _ _ (show cwQ2 ≠ cwQ3 by decide), CWG_hi c cwQ2 (by decide)]
    by_cases h1 : r = cwQ1; · subst h1; simp [setR_other _ _ h2, setR_same, setR_other _ _ (show cwQ1 ≠ cwQ3 by decide), CWG_hi c cwQ1 (by decide)]
    by_cases h3 : r = cwQ3; · subst h3; simp [ρ1, setR_other _ _ h2, setR_other _ _ h1, setR_same]
    simp [ρ1, setR_other _ _ h2, setR_other _ _ h1, setR_other _ _ h3]
  rw [hρ2Eq] at hcl2
  let ρ2 := setR (CWG c) cwQ3 v3
  have hc2 : Clean ρ2 := (CWG_clean c).setR _ (by decide) _
  have hBranch := ifE_spec (w := encodeQuantumCircuit c) B (.reg cwQ3)
    (ifE (.sub (.reg rANC) (.reg rOQ))
      (copyM (.add (.reg cwA) (.sub (.reg rOQ) (.reg rANC))) (.reg cwOUT))
      .skip)
    cwFinalTouched ρ2 (CWG c) p p (cb B 230000 3) (E (Wcw c) (finalStageNG c))
    (hc2 rCF (by decide)) hc2.tz (by decide) (by decide)
    (by simp only [Ex.AllLe, ρ2, setR_same]; omega)
    (fun h0 => by
      simp only [Ex.eval, ρ2, setR_same] at h0
      have hnt : gatesTouch c.output c.gates = false := by
        cases h : gatesTouch c.output c.gates
        · rfl
        · have := hv3.mpr h; omega
      have hρ2CWG : ρ2 = CWG c := by
        funext r; by_cases h3 : r = cwQ3
        · subst h3; simp [ρ2, setR_same, h0, CWG_hi c cwQ3 (by decide)]
        · simp [ρ2, setR_other _ _ h3]
      rw [hρ2CWG]
      have hInner := ifE_spec (w := encodeQuantumCircuit c) B (.sub (.reg rANC) (.reg rOQ))
        (copyM (.add (.reg cwA) (.sub (.reg rOQ) (.reg rANC))) (.reg cwOUT))
        .skip (CWG c) (CWG c) p p (cb B 10000 2) (E (Wcw c) (finalStageNG c))
        ((CWG_clean c) rCF (by decide)) (CWG_clean c).tz (by decide) (by decide)
        (by simp only [Ex.AllLe, CWG_ANC, CWG_OQ]; have := c.output.isLt; omega)
        (fun hge => by
          simp only [Ex.eval, CWG_ANC, CWG_OQ] at hge
          have hge' : ¬ c.output.val < c.ancillas := by omega
          have hcp := copyM_spec (w := encodeQuantumCircuit c) B
            (.add (.reg cwA) (.sub (.reg rOQ) (.reg rANC))) (.reg cwOUT)
            (by decide) (by decide) (CWG c) p (CWG_clean c)
            (by simp only [Ex.AllLe, Ex.eval, CWG_A, CWG_OQ, CWG_ANC]; have := c.output.isLt; omega)
            (by simp only [Ex.AllLe, CWG_OUT]; omega)
            (by simp only [Ex.eval, CWG_A, CWG_OQ, CWG_ANC, CWG_OUT, CWG_W]; unfold Wcw; have := c.output.isLt; omega)
          exact (hcp.mono (cb_c (by decide))).out (by
            simp only [finalStageNG, hnt, hge', Bool.false_eq_true, ↓reduceIte, Ex.eval, CWG_A, CWG_OQ, CWG_ANC, CWG_OUT, CWG_W]))
        (fun hlt => by
          simp only [Ex.eval, CWG_ANC, CWG_OQ] at hlt
          have hlt' : c.output.val < c.ancillas := by omega
          exact ((Runs.skip (CWG c) p).mono (Nat.zero_le _)).out (by
            simp only [finalStageNG, hnt, hlt', Bool.false_eq_true, ↓reduceIte, E_nil]))
      exact hInner.mono (by
        simp only [Ex.cc, Ex.dd, Nat.max_self]
        have hd1 := cb_d (B := B) (c := 48) (d := 1) (d' := 3) (by decide)
        have hd2 := cb_d (B := B) (c := 10500) (d := 2) (d' := 3) (by decide)
        have hlin := Nat.le_trans (cb_lin (B := B) 6 10 (Nat.le_refl B))
          (Nat.le_trans (cb_c (c' := 20) (by decide)) (cb_d (d' := 3) (by decide)))
        unfold cb at *; omega))
    (fun hnz => by
      simp only [Ex.eval, ρ2, setR_same] at hnz
      have hA := cwFinalTouchedA_spec c B v3 p (hv3.mp (by omega)) hv3L hB
      have hB' := cwFinalTouchedB_spec c B p hB
      exact ((hA.seq hB').mono (by unfold cb at *; omega)).out (by
        simp only [finalStageNG, hv3.mp (by omega), ↓reduceIte, E_append, List.append_assoc]))
  exact ((hScanR.seq (hcl1.seq (hcl2.seq hBranch))).mono (by
    simp only [Ex.cc, Ex.dd]
    have hv1 : ρ1 cwQ1 ≤ B := by simp (disch := decide) only [ρ1, setR_other, setR_same]; omega
    have hv2 : setR ρ1 cwQ1 0 cwQ2 ≤ B := by simp (disch := decide) only [ρ1, setR_other, setR_same]; omega
    have hlin := Nat.le_trans (cb_lin (B := B) 24 20 (Nat.le_refl B))
      (Nat.le_trans (cb_c (c' := 50) (by decide)) (cb_d (d' := 3) (by decide)))
    have hd1 := cb_d (B := B) (c := 50) (d := 1) (d' := 3) (by decide)
    unfold cb at *; omega)).out (by simp)

/-! ### Top-Level Setup, Header, Full Emitter, and P-Uniformity -/

/-- Phase 1 of setup: rewind, parse `rANC, rOQ`, set `rM`, and scan gates to count `cwL, rH`. -/
def cwReadHdr : Stmt NR :=
  .seq .rewind
    (.seq (readN rANC)
      (.seq (readN rOQ)
        (.seq (setE rM (.add (.reg rN) (.reg rANC)))
          (scan (.inc cwL) (.inc cwL) (.inc cwL) (.seq (.inc cwL) (.inc rH))))))

private def cwBase0 {n : Nat} (c : QuantumCircuit n) : Regs NR :=
  setR (setR (setR (setR (setR (init0 n) rANC c.ancillas) rOQ c.output.val) rM (Mcw c)) cwL (Lcw c)) rH (Hcw c)

private theorem cwReadHdr_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (hB : 20 * (n + c.ancillas + Acw c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    let w := encodeQuantumCircuit c
    Runs w cwReadHdr (init0 n) w.length (cwBase0 c) w.length (cb B 6000 3) [] := by
  intro w
  have hc0 : Clean (init0 n) := fun s hs => by
    unfold init0
    have : s.val ≠ 0 := by intro e; have : s = rN := Fin.ext e; rw [this] at hs; revert hs; decide
    simp [this]
  have hz0 : ∀ r : Rg, r ≠ rN → init0 n r = 0 := fun r hr => by
    unfold init0; have : r.val ≠ 0 := fun e => hr (Fin.ext e); simp [this]
  have r0 := Runs.rewind (w := w) (init0 n) w.length
  have r1 := readN_spec (w := w) B rANC (by decide) (init0 n) hc0 (hz0 rANC (by decide)) []
    (encodeNat c.output.val ++ .sep :: encodeQuantumGates c.gates) c.ancillas
    (by simp [w, encodeQuantumCircuit, encodeHeader]) (by omega)
  let p1 := (encodeNat c.ancillas ++ [OutSym.sep]).length
  rw [show ([] : List OutSym).length + (encodeNat c.ancillas).length + 1 = p1 by simp [p1]] at r1
  let ρ1 := setR (init0 n) rANC c.ancillas
  have hc1 : Clean ρ1 := hc0.setR rANC (by decide) _
  have r2 := readN_spec (w := w) B rOQ (by decide) ρ1 hc1
    (by simp (disch := decide) only [ρ1, setR_other]; exact hz0 rOQ (by decide))
    (encodeNat c.ancillas ++ [OutSym.sep]) (encodeQuantumGates c.gates) c.output.val
    (by simp [w, encodeQuantumCircuit, encodeHeader]) (by have := c.output.isLt; omega)
  let ph := (encodeHeader c.ancillas c.output.val).length
  rw [show p1 + (encodeNat c.output.val).length + 1 = ph by simp [ph, p1, encodeHeader]; omega] at r2
  let ρ2 := setR ρ1 rOQ c.output.val
  have hc2 : Clean ρ2 := hc1.setR rOQ (by decide) _
  have hSetM := setE_to (w := w) B rM (by decide) (.add (.reg rN) (.reg rANC)) (by decide) ρ2 ph hc2
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ2, ρ1, setR_other, setR_same]; unfold init0; simp; omega)
    (by simp (disch := decide) only [ρ2, ρ1, setR_other]; exact hz0 rM (by decide))
    (Mcw c) (by simp (disch := decide) only [Ex.eval, ρ2, ρ1, setR_other, setR_same]; rfl) (by decide)
  let ρ3 := setR ρ2 rM (Mcw c)
  have hc3 : Clean ρ3 := hc2.setR rM (by decide) _
  let St : Nat × Nat → Regs NR := fun st => setR (setR ρ3 cwL st.1) rH st.2
  let nx : QGate (n + c.ancillas) → Nat × Nat → Nat × Nat := fun g st =>
    match g with
    | .h _ => (st.1 + 1, st.2 + 1)
    | _ => (st.1 + 1, st.2)
  have hFold : ∀ (gs : List (QGate (n + c.ancillas))) (l h : Nat),
      scanFold nx gs (l, h) = (l + gs.length, h + hCount gs) := by
    intro gs; induction gs with
    | nil => intro l h; simp [scanFold, hCount]
    | cons g rest ih =>
      intro l h; cases g <;> (simp [scanFold, nx, hCount, ih]; omega)
  have hStC : ∀ st, Clean (St st) := fun st => (hc3.setR _ (by decide) _).setR _ (by decide) _
  have hSt0 : ∀ st, St st rFL = 0 ∧ St st rG1 = 0 ∧ St st rG2 = 0 ∧ St st rG3 = 0 := fun st =>
    ⟨by simp (disch := decide) only [St, ρ3, ρ2, ρ1, setR_other]; exact hz0 rFL (by decide),
     by simp (disch := decide) only [St, ρ3, ρ2, ρ1, setR_other]; exact hz0 rG1 (by decide),
     by simp (disch := decide) only [St, ρ3, ρ2, ρ1, setR_other]; exact hz0 rG2 (by decide),
     by simp (disch := decide) only [St, ρ3, ρ2, ρ1, setR_other]; exact hz0 rG3 (by decide)⟩
  have hScan := scan_spec (w := w) (m := n + c.ancillas) B 10 2 (by decide)
    (.inc cwL) (.inc cwL) (.inc cwL) (.seq (.inc cwL) (.inc rH))
    St nx (fun _ _ => []) hStC hSt0 (by omega) (fun _ _ => True)
    (fun _ _ _ _ => trivial)
    -- X gate
    (fun _ st a p _ => by
      let τ := setR (setR (St st) rFL 1) rG3 a.val
      have h : Runs w (.inc cwL) τ p (setR τ cwL (τ cwL + 1)) p 1 [] := ⟨1, Nat.le_refl _, Exec.inc cwL τ p⟩
      have hEq : setR τ cwL (τ cwL + 1) = setR (setR (St (nx (.x a) st)) rFL 1) rG3 a.val := by
        funext u
        by_cases h3 : u = rG3; · subst h3; simp (disch := decide) only [τ, setR_other, setR_same]
        by_cases hf : u = rFL; · subst hf; simp (disch := decide) only [τ, setR_other, setR_same]
        by_cases hl : u = cwL; · subst hl; simp (disch := decide) only [τ, St, nx, setR_other, setR_same]
        by_cases hh : u = rH; · subst hh; simp (disch := decide) only [τ, St, nx, setR_other, setR_same]
        simp [τ, St, nx, setR_other _ _ h3, setR_other _ _ hf, setR_other _ _ hl, setR_other _ _ hh]
      rw [hEq] at h; exact h.mono (by have := Nat.one_le_pow 2 (B + 1) (by omega); unfold cb; omega))
    -- CNOT gate
    (fun _ st a b hne p _ => by
      let τ := setR (setR (setR (St st) rFL 1) rG1 a.val) rG3 b.val
      have h : Runs w (.inc cwL) τ p (setR τ cwL (τ cwL + 1)) p 1 [] := ⟨1, Nat.le_refl _, Exec.inc cwL τ p⟩
      have hEq : setR τ cwL (τ cwL + 1) = setR (setR (setR (St (nx (.cnot a b hne) st)) rFL 1) rG1 a.val) rG3 b.val := by
        funext u
        by_cases h3 : u = rG3; · subst h3; simp (disch := decide) only [τ, setR_other, setR_same]
        by_cases h1 : u = rG1; · subst h1; simp (disch := decide) only [τ, setR_other, setR_same]
        by_cases hf : u = rFL; · subst hf; simp (disch := decide) only [τ, setR_other, setR_same]
        by_cases hl : u = cwL; · subst hl; simp (disch := decide) only [τ, St, nx, setR_other, setR_same]
        by_cases hh : u = rH; · subst hh; simp (disch := decide) only [τ, St, nx, setR_other, setR_same]
        simp [τ, St, nx, setR_other _ _ h3, setR_other _ _ h1, setR_other _ _ hf, setR_other _ _ hl, setR_other _ _ hh]
      rw [hEq] at h; exact h.mono (by have := Nat.one_le_pow 2 (B + 1) (by omega); unfold cb; omega))
    -- Toffoli gate
    (fun _ st a b d h12 h13 p _ => by
      let τ := setR (setR (setR (setR (St st) rFL 1) rG1 a.val) rG2 b.val) rG3 d.val
      have h : Runs w (.inc cwL) τ p (setR τ cwL (τ cwL + 1)) p 1 [] := ⟨1, Nat.le_refl _, Exec.inc cwL τ p⟩
      have hEq : setR τ cwL (τ cwL + 1) = setR (setR (setR (setR (St (nx (.toffoli a b d h12 h13) st)) rFL 1) rG1 a.val) rG2 b.val) rG3 d.val := by
        funext u
        by_cases h3 : u = rG3; · subst h3; simp (disch := decide) only [τ, setR_other, setR_same]
        by_cases h2 : u = rG2; · subst h2; simp (disch := decide) only [τ, setR_other, setR_same]
        by_cases h1 : u = rG1; · subst h1; simp (disch := decide) only [τ, setR_other, setR_same]
        by_cases hf : u = rFL; · subst hf; simp (disch := decide) only [τ, setR_other, setR_same]
        by_cases hl : u = cwL; · subst hl; simp (disch := decide) only [τ, St, nx, setR_other, setR_same]
        by_cases hh : u = rH; · subst hh; simp (disch := decide) only [τ, St, nx, setR_other, setR_same]
        simp [τ, St, nx, setR_other _ _ h3, setR_other _ _ h2, setR_other _ _ h1, setR_other _ _ hf, setR_other _ _ hl, setR_other _ _ hh]
      rw [hEq] at h; exact h.mono (by have := Nat.one_le_pow 2 (B + 1) (by omega); unfold cb; omega))
    -- Hadamard gate
    (fun _ st a p _ => by
      let τ := setR (setR (St st) rFL 1) rG3 a.val
      have h1 : Runs w (.inc cwL) τ p (setR τ cwL (τ cwL + 1)) p 1 [] := ⟨1, Nat.le_refl _, Exec.inc cwL τ p⟩
      have h2 : Runs w (.inc rH) (setR τ cwL (τ cwL + 1)) p
          (setR (setR τ cwL (τ cwL + 1)) rH ((setR τ cwL (τ cwL + 1)) rH + 1)) p 1 [] :=
        ⟨1, Nat.le_refl _, Exec.inc rH _ p⟩
      have h := (h1.seq h2).mono (C' := cb B 10 2) (by have := Nat.one_le_pow 2 (B + 1) (by omega); unfold cb; omega)
      have hEq : setR (setR τ cwL (τ cwL + 1)) rH ((setR τ cwL (τ cwL + 1)) rH + 1) =
          setR (setR (St (nx (.h a) st)) rFL 1) rG3 a.val := by
        funext u
        by_cases h3 : u = rG3; · subst h3; simp (disch := decide) only [τ, setR_other, setR_same]
        by_cases hf : u = rFL; · subst hf; simp (disch := decide) only [τ, setR_other, setR_same]
        by_cases hh : u = rH; · subst hh; simp (disch := decide) only [τ, St, nx, setR_other, setR_same]
        by_cases hl : u = cwL; · subst hl; simp (disch := decide) only [τ, St, nx, setR_other, setR_same]
        simp [τ, St, nx, setR_other _ _ h3, setR_other _ _ hf, setR_other _ _ hh, setR_other _ _ hl]
      rw [hEq] at h; exact h.out (by simp))
    c.gates (0, 0) (encodeHeader c.ancillas c.output.val) (by simp [w, encodeQuantumCircuit]) (by omega) trivial
  have hInitSt : St (0, 0) = ρ3 := by
    funext u
    by_cases hh : u = rH; · subst hh; simp (disch := decide) only [St, ρ3, ρ2, ρ1, setR_other, setR_same]; exact (hz0 rH (by decide)).symm
    by_cases hl : u = cwL; · subst hl; simp (disch := decide) only [St, ρ3, ρ2, ρ1, setR_other, setR_same]; exact (hz0 cwL (by decide)).symm
    simp [St, setR_other _ _ hh, setR_other _ _ hl]
  have hEndSt : St (scanFold nx c.gates (0, 0)) = cwBase0 c := by
    rw [hFold c.gates 0 0]; simp only [Nat.zero_add]; rfl
  have hScanOut : scanOut (fun _ _ => []) nx c.gates (0, 0) = [] := by
    clear hScan; generalize (0, 0) = s0; induction c.gates generalizing s0 with
    | nil => rfl
    | cons g rest ih => simp [scanOut, ih]
  rw [hInitSt, hEndSt, hScanOut] at hScan
  refine ((r0.seq (r1.seq (r2.seq (hSetM.seq hScan)))).mono ?_).out (by simp)
  have hrew : w.length + 2 ≤ cb B 3 3 :=
    Nat.le_trans (by omega) (Nat.le_trans (cb_lin (B := B) 1 2 (show w.length ≤ B by unfold w; omega)) (cb_d (by omega)))
  have h3 : (2 + 1 : Nat) = 3 := rfl
  have h200 := cb_d (B := B) (c := 200) (d := 2) (d' := 3) (by decide)
  have h620 := cb_d (B := B) (c := 620) (d := 2) (d' := 3) (by decide)
  unfold cb at *; rw [h3]; omega

/-- Phase 2 of setup: compute `cwK = cutwidth c` by looping `cwT = 0 .. Lcw c - 1`. -/
def cwComputeCutwidth : Stmt NR :=
  .seq (setE cwTC (.reg cwL))
    (.seq (.whileNZ cwTC
      (.seq (cwCountPred true rM cwX4)
        (.seq (ifE (.sub (.reg cwX4) (.reg cwK)) .skip (.seq (clear cwK) (setE cwK (.reg cwX4))))
          (.seq (clear cwX4) (.seq (.inc cwT) (.dec cwTC))))))
      (clear cwT))

private theorem cwComputeCutwidth_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (hB : 20 * (n + c.ancillas + Acw c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    let p := (encodeQuantumCircuit c).length
    Runs (encodeQuantumCircuit c) cwComputeCutwidth (cwBase0 c) p (setR (cwBase0 c) cwK (Kcw c)) p (cb B 10000 5) [] := by
  intro p
  have hc0 : Clean (cwBase0 c) := by
    have hinit : Clean (init0 n) := fun s hs => by
      unfold init0
      have : s.val ≠ 0 := by intro e; have : s = rN := Fin.ext e; rw [this] at hs; revert hs; decide
      simp [this]
    exact ((((hinit.setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _
  have hBase0_hi : ∀ r : Rg, 6 ≤ r.val → cwBase0 c r = 0 := by
    intro r hr
    have h1 : r ≠ rH := fun e => by rw [e] at hr; revert hr; decide
    have h2 : r ≠ cwL := fun e => by rw [e] at hr; revert hr; decide
    have h3 : r ≠ rM := fun e => by rw [e] at hr; revert hr; decide
    have h4 : r ≠ rOQ := fun e => by rw [e] at hr; revert hr; decide
    have h5 : r ≠ rANC := fun e => by rw [e] at hr; revert hr; decide
    have h6 : r.val ≠ 0 := by omega
    simp only [cwBase0, setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3,
      setR_other _ _ h4, setR_other _ _ h5, init0, h6, ↓reduceIte]
  have hsTC := setE_to (w := encodeQuantumCircuit c) B cwTC (by decide) (.reg cwL) (by decide)
    (cwBase0 c) p hc0
    (by simp (disch := decide) only [Ex.AllLe, cwBase0, setR_other, setR_same]; unfold Lcw; omega)
    (hBase0_hi cwTC (by decide)) (Lcw c)
    (by simp (disch := decide) only [Ex.eval, cwBase0, setR_other, setR_same]) (by decide)
  let St : Nat → Nat → Regs NR := fun t acc =>
    setR (setR (setR (cwBase0 c) cwK acc) cwT t) cwTC (Lcw c - t)
  have hloop : ∀ (rem t acc : Nat), t + rem = Lcw c → acc ≤ n + c.ancillas →
      Runs (encodeQuantumCircuit c)
        (.whileNZ cwTC
          (.seq (cwCountPred true rM cwX4)
            (.seq (ifE (.sub (.reg cwX4) (.reg cwK)) .skip (.seq (clear cwK) (setE cwK (.reg cwX4))))
              (.seq (clear cwX4) (.seq (.inc cwT) (.dec cwTC))))))
        (St t acc) p
        (St (Lcw c) ((List.range rem).foldl (fun a i => max a (workFrontier c (t + i)).length) acc)) p
        (rem * (cb B 7000 4 + 8) + 2) [] := by
    intro rem; induction rem with
    | zero =>
      intro t acc ht _
      have hEq : t = Lcw c := by omega
      subst hEq
      refine ⟨2, by omega, ?_⟩
      have hz : St (Lcw c) acc cwTC = 0 := by simp [St, setR_same]
      simpa only [List.range_zero, List.foldl_nil] using
        Exec.whileZ (w := encodeQuantumCircuit c) (r := cwTC) (ρ := St (Lcw c) acc) (p := p) hz
    | succ rem ih =>
      intro t acc ht hacc
      have hcSt : Clean (St t acc) := ((hc0.setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _
      have hSt_hi : ∀ r : Rg, 6 ≤ r.val → r ≠ cwK → r ≠ cwT → r ≠ cwTC → St t acc r = 0 := by
        intro r hr h1 h2 h3
        simp only [St, setR_other _ _ h3, setR_other _ _ h2, setR_other _ _ h1, hBase0_hi r hr]
      have hCnt := cwCountPred_spec c B true rM cwX4 (by decide) (by decide)
        (by decide) (by decide) (St t acc) p hcSt
        (by simp (disch := decide) only [St, cwBase0, setR_other, setR_same])
        ⟨hSt_hi rFL (by decide) (by decide) (by decide) (by decide),
         hSt_hi rG1 (by decide) (by decide) (by decide) (by decide),
         hSt_hi rG2 (by decide) (by decide) (by decide) (by decide),
         hSt_hi rG3 (by decide) (by decide) (by decide) (by decide)⟩
        ⟨hSt_hi cwQ1 (by decide) (by decide) (by decide) (by decide),
         hSt_hi cwQ2 (by decide) (by decide) (by decide) (by decide),
         hSt_hi cwQ3 (by decide) (by decide) (by decide) (by decide),
         hSt_hi cwQ4 (by decide) (by decide) (by decide) (by decide),
         hSt_hi cwQ5 (by decide) (by decide) (by decide) (by decide)⟩
        ⟨hSt_hi cwX1 (by decide) (by decide) (by decide) (by decide),
         hSt_hi cwX2 (by decide) (by decide) (by decide) (by decide)⟩
        (hSt_hi cwX4 (by decide) (by decide) (by decide) (by decide))
        rfl (by simp (disch := decide) only [St, cwBase0, setR_other, setR_same]; unfold Mcw; omega)
        (by simp (disch := decide) only [St, setR_other, setR_same]; unfold Lcw at ht; omega)
      have hCntEq : ((List.finRange (n + c.ancillas)).take (St t acc rM)).filter (workPred c (St t acc cwT)) = workFrontier c t := by
        have hM : St t acc rM = n + c.ancillas := by simp (disch := decide) only [St, cwBase0, setR_other, setR_same]; rfl
        have hT : St t acc cwT = t := by simp (disch := decide) only [St, setR_other, setR_same]
        rw [hM, hT, List.take_of_length_le (by simp)]; rfl
      simp only [↓reduceIte, hCntEq] at hCnt
      let wlen := (workFrontier c t).length
      have hwlen_le : wlen ≤ n + c.ancillas := by
        unfold wlen workFrontier
        exact Nat.le_trans (List.length_filter_le _ _) (by simp)
      let ρ1 := setR (St t acc) cwX4 wlen
      have hc1 : Clean ρ1 := hcSt.setR _ (by decide) _
      let acc' := max acc wlen
      have hMax := ifE_spec (w := encodeQuantumCircuit c) B (.sub (.reg cwX4) (.reg cwK))
        .skip (.seq (clear cwK) (setE cwK (.reg cwX4)))
        ρ1 (setR ρ1 cwK acc') p p (cb B 1000 2) []
        (hc1 rCF (by decide)) hc1.tz (by decide) (by decide)
        (by simp (disch := decide) only [Ex.AllLe, ρ1, St, setR_other, setR_same]; omega)
        (fun h0 => by
          simp (disch := decide) only [Ex.eval, ρ1, St, setR_other, setR_same] at h0
          have heq : acc' = acc := by unfold acc'; omega
          have hStEq : setR ρ1 cwK acc' = ρ1 := by
            funext u; by_cases hk : u = cwK
            · subst hk; simp (disch := decide) only [ρ1, St, setR_other, setR_same, heq]
            · simp [setR_other _ _ hk]
          rw [hStEq]; exact (Runs.skip ρ1 p).mono (Nat.zero_le _))
        (fun hnz => by
          simp (disch := decide) only [Ex.eval, ρ1, St, setR_other, setR_same] at hnz
          have heq : acc' = wlen := by unfold acc'; omega
          have hcl := clear_spec (w := encodeQuantumCircuit c) cwK ρ1 p
          have hset := setE_to (w := encodeQuantumCircuit c) B cwK (by decide) (.reg cwX4) (by decide)
            (setR ρ1 cwK 0) p (hc1.setR _ (by decide) _)
            (by simp (disch := decide) only [Ex.AllLe, ρ1, setR_other, setR_same]; omega)
            (by simp only [setR_same]) wlen
            (by simp (disch := decide) only [Ex.eval, ρ1, setR_other, setR_same]) (by decide)
          have hEq : setR (setR ρ1 cwK 0) cwK wlen = setR ρ1 cwK acc' := by
            funext u; by_cases hk : u = cwK
            · subst hk; simp [setR_same, heq]
            · simp [setR_other _ _ hk]
          rw [hEq] at hset
          exact ((hcl.seq hset).mono (by
            have hvK : ρ1 cwK ≤ B := by simp (disch := decide) only [ρ1, St, setR_other, setR_same]; omega
            have hlin := Nat.le_trans (cb_lin (B := B) 6 2 (Nat.le_refl B))
              (Nat.le_trans (cb_c (c' := 20) (by decide)) (cb_d (d' := 2) (by decide)))
            unfold cb at *; omega)).out (by simp))
      let ρ2 := setR ρ1 cwK acc'
      have hcl4 := clear_spec (w := encodeQuantumCircuit c) cwX4 ρ2 p
      have hρ3Eq : setR ρ2 cwX4 0 = St t acc' := by
        funext u
        by_cases h4 : u = cwX4; · subst h4; simp (disch := decide) only [St, setR_other, setR_same, hBase0_hi cwX4 (by decide)]
        by_cases hk : u = cwK; · subst hk; simp (disch := decide) only [ρ2, St, setR_other, setR_same]
        by_cases hTC : u = cwTC; · subst hTC; simp (disch := decide) only [ρ2, ρ1, St, setR_other, setR_same]
        by_cases hT : u = cwT; · subst hT; simp (disch := decide) only [ρ2, ρ1, St, setR_other, setR_same]
        simp [ρ2, ρ1, St, setR_other _ _ h4, setR_other _ _ hk, setR_other _ _ hTC, setR_other _ _ hT]
      rw [hρ3Eq] at hcl4
      have hIncT : Runs (encodeQuantumCircuit c) (.inc cwT) (St t acc') p (setR (St t acc') cwT (t + 1)) p 1 [] := by
        refine ⟨1, Nat.le_refl _, ?_⟩
        have := Exec.inc (w := encodeQuantumCircuit c) cwT (St t acc') p
        simpa (disch := decide) only [St, setR_other, setR_same] using this
      have hDecTC : Runs (encodeQuantumCircuit c) (.dec cwTC) (setR (St t acc') cwT (t + 1)) p (St (t + 1) acc') p 2 [] := by
        refine ⟨2, Nat.le_refl _, ?_⟩
        have hEq : setR (setR (St t acc') cwT (t + 1)) cwTC ((setR (St t acc') cwT (t + 1)) cwTC - 1) = St (t + 1) acc' := by
          funext u
          by_cases hTC : u = cwTC
          · subst hTC
            have : Lcw c - t - 1 = Lcw c - (t + 1) := by omega
            simp (disch := decide) only [St, setR_other, setR_same, this]
          by_cases hT : u = cwT
          · subst hT; simp (disch := decide) only [St, setR_other _ _ hTC, setR_same, setR_other]
          simp [St, setR_other _ _ hTC, setR_other _ _ hT]
        rw [← hEq]; exact Exec.dec cwTC _ p
      have hBody : Runs (encodeQuantumCircuit c)
          (.seq (cwCountPred true rM cwX4)
            (.seq (ifE (.sub (.reg cwX4) (.reg cwK)) .skip (.seq (clear cwK) (setE cwK (.reg cwX4))))
              (.seq (clear cwX4) (.seq (.inc cwT) (.dec cwTC)))))
          (St t acc) p (St (t + 1) acc') p (cb B 7000 4 + 4) [] :=
        ((hCnt.seq (hMax.seq (hcl4.seq (hIncT.seq hDecTC)))).mono (by
          simp only [Ex.cc, Ex.dd, Nat.max_self]
          have hv4 : ρ2 cwX4 ≤ B := by simp (disch := decide) only [ρ2, ρ1, setR_other, setR_same]; omega
          have hd1 := cb_d (B := B) (c := 1) (d := 1) (d' := 4) (by decide)
          have hd2 := cb_d (B := B) (c := 1000) (d := 2) (d' := 4) (by decide)
          have hlin := Nat.le_trans (cb_lin (B := B) 20 20 (Nat.le_refl B))
            (Nat.le_trans (cb_c (c' := 50) (by decide)) (cb_d (d' := 4) (by decide)))
          have h1 := Nat.one_le_pow 4 (B + 1) (by omega)
          unfold cb at *; omega)).out (by simp)
      have hRest := ih (t + 1) acc' (by omega) (by unfold acc'; omega)
      rcases hBody with ⟨c1, hc1, he1⟩
      rcases hRest with ⟨c2, hc2, he2⟩
      refine ⟨c1 + c2 + 4, ?_, ?_⟩
      · rw [Nat.succ_mul]; omega
      · have hnz : St t acc cwTC ≠ 0 := by dsimp only [St]; rw [setR_same]; omega
        have he := Exec.whileS hnz he1 he2
        have hFoldEq : (List.range rem).foldl (fun a i => max a (workFrontier c (t + 1 + i)).length) acc' =
            (List.range (rem + 1)).foldl (fun a i => max a (workFrontier c (t + i)).length) acc := by
          rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
          congr 1; funext a i; simp [Nat.add_comm, Nat.add_left_comm]
        rw [← hFoldEq]; exact he
  have hloop0 := hloop (Lcw c) 0 0 (by omega) (Nat.zero_le _)
  have hInitEq : St 0 0 = setR (cwBase0 c) cwTC (Lcw c) := by
    funext u
    by_cases hTC : u = cwTC; · subst hTC; simp [St, setR_same]
    by_cases hT : u = cwT; · subst hT; simp [St, setR_other _ _ hTC, setR_same, hBase0_hi cwT (by decide)]
    by_cases hK : u = cwK; · subst hK; simp [St, setR_other _ _ hTC, setR_other _ _ hT, setR_same, hBase0_hi cwK (by decide)]
    simp [St, setR_other _ _ hTC, setR_other _ _ hT, setR_other _ _ hK]
  have hKeq : (List.range (Lcw c)).foldl (fun a i => max a (workFrontier c (0 + i)).length) 0 = Kcw c := by
    unfold Kcw cutwidth Lcw; simp
  rw [hInitEq, hKeq] at hloop0
  have hclT := clear_spec (w := encodeQuantumCircuit c) cwT (St (Lcw c) (Kcw c)) p
  have hEndEq : setR (St (Lcw c) (Kcw c)) cwT 0 = setR (cwBase0 c) cwK (Kcw c) := by
    funext u
    by_cases hT : u = cwT; · subst hT; simp [setR_same, setR_other _ _ (show cwT ≠ cwK by decide), hBase0_hi cwT (by decide)]
    by_cases hTC : u = cwTC; · subst hTC; simp [St, setR_other _ _ hT, setR_same, setR_other _ _ (show cwTC ≠ cwK by decide), hBase0_hi cwTC (by decide)]
    by_cases hK : u = cwK; · subst hK; simp [St, setR_other _ _ hT, setR_other _ _ hTC, setR_same]
    simp [St, setR_other _ _ hT, setR_other _ _ hTC, setR_other _ _ hK]
  rw [hEndEq] at hclT
  exact ((hsTC.seq (hloop0.seq hclT)).mono (by
    have hL_le : Lcw c ≤ B := by unfold Lcw; omega
    have h1 : Lcw c * (cb B 7000 4 + 8) ≤ B * (cb B 7000 4 + 8) := Nat.mul_le_mul_right _ hL_le
    have h1' : B * (cb B 7000 4 + 8) = B * cb B 7000 4 + 8 * B := by rw [Nat.mul_add, Nat.mul_comm B 8]
    have h2 : B * cb B 7000 4 ≤ cb B 7000 5 := by
      unfold cb; rw [Nat.pow_succ]
      calc B * (7000 * (B + 1) ^ 4) = 7000 * (B + 1) ^ 4 * B := by rw [Nat.mul_comm]
        _ ≤ 7000 * (B + 1) ^ 4 * (B + 1) := Nat.mul_le_mul_left _ (Nat.le_succ B)
        _ = 7000 * ((B + 1) ^ 4 * (B + 1)) := by rw [Nat.mul_assoc]
    have hvT : St (Lcw c) (Kcw c) cwT ≤ B := by simp (disch := decide) only [St, setR_other, setR_same]; exact hL_le
    have hlin := Nat.le_trans (cb_lin (B := B) 20 10 (Nat.le_refl B))
      (Nat.le_trans (cb_c (c' := 40) (by decide)) (cb_d (d' := 5) (by decide)))
    have hd2 := cb_d (B := B) (c := 620) (d := 2) (d' := 5) (by decide)
    unfold cb at *; omega)).out (by simp)

/-- Phase 3A of setup: compute `cwB, cwC, cwD, cwCELLS, cwTBYTES, cwISCR, cwGSCR, cwTSCR`. -/
def cwLayoutA : Stmt NR :=
  .seq (setE cwB (.add (.reg rH) (.const 4)))
    (.seq (setE cwC (.add (.mul (.const 4) (.reg cwB)) (.const 1)))
      (.seq (cwPow2 cwK cwD)
        (.seq (setE cwCELLS (.mul (.reg cwD) (.reg cwD)))
          (.seq (setE cwTBYTES (.mul (.reg cwCELLS) (.reg cwB)))
            (.seq (setE cwISCR (.add (.mul (.const 2) (.reg cwK)) (.const 2)))
              (.seq (setE cwGSCR (.add (.mul (.const 2) (.reg cwB)) (.mul (.const 3) (.reg cwC))))
                (setE cwTSCR (.add (.mul (.add (.reg cwD) (.const 1)) (.reg cwB)) (.mul (.reg cwD) (.reg cwC))))))))))

/-- Phase 3B of setup: compute `cwSTRIDE, cwFB, cwOUT, cwA, rW`. -/
def cwLayoutB : Stmt NR :=
  .seq (setE cwSTRIDE (.mul (.const 3) (.reg cwTBYTES)))
    (.seq (setE cwX1 (.mul (.reg cwCELLS) (.reg cwISCR)))
      (.seq (move cwX1 cwSTRIDE)
        (.seq (setE cwX1 (.mul (.reg cwCELLS) (.reg cwGSCR)))
          (.seq (move cwX1 cwSTRIDE)
            (.seq (setE cwX1 (.mul (.reg cwCELLS) (.reg cwTSCR)))
              (.seq (move cwX1 cwSTRIDE)
                (.seq (setE cwFB (.add (.add (.const 1) (.mul (.reg cwL) (.reg cwSTRIDE))) (.reg cwTBYTES)))
                  (.seq (setE cwOUT (.add (.reg cwFB) (.add (.mul (.const 4) (.reg cwB)) (.mul (.const 3) (.reg cwC)))))
                    (.seq (setE cwA (.add (.reg cwOUT) (.const 1)))
                      (setE rW (.add (.reg rN) (.reg cwA))))))))))))

def cwSetup : Stmt NR :=
  .seq cwReadHdr (.seq cwComputeCutwidth (.seq cwLayoutA cwLayoutB))

private def cwMid {n : Nat} (c : QuantumCircuit n) : Regs NR :=
  fun r =>
    match r.val with
    | 0 => n | 1 => c.ancillas | 2 => c.output.val | 3 => Hcw c | 4 => Mcw c | 5 => Lcw c
    | 6 => Bcw c | 7 => Ccw c | 8 => Kcw c | 9 => Dcw c | 10 => CELLScw c | 11 => TBYTEScw c
    | 16 => ISCRcw c | 17 => GSCRcw c | 18 => TSCRcw c
    | _ => 0

private theorem cwLayoutA_spec {n : Nat} (c : QuantumCircuit n) (B p : Nat)
    (hB : 20 * (n + c.ancillas + Acw c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    Runs (encodeQuantumCircuit c) cwLayoutA (setR (cwBase0 c) cwK (Kcw c)) p (cwMid c) p (cb B 8000 3) [] := by
  have hle : ∀ r : Rg, CWG c r ≤ n + c.ancillas + Acw c + c.gates.length + 100 := cw_layout_le c
  have hH_le : Hcw c ≤ B := by have := hle rH; rw [CWG_H] at this; omega
  have hB_le : Bcw c ≤ B := by have := hle cwB; rw [CWG_B] at this; omega
  have hC_le : Ccw c ≤ B := by have := hle cwC; rw [CWG_C] at this; omega
  have hK_le : Kcw c ≤ B := by have := hle cwK; rw [CWG_K] at this; omega
  have hD_le : Dcw c ≤ B := by have := hle cwD; rw [CWG_D] at this; omega
  have hCL_le : CELLScw c ≤ B := by have := hle cwCELLS; rw [CWG_CELLS] at this; omega
  have hTB_le : TBYTEScw c ≤ B := by have := hle cwTBYTES; rw [CWG_TBYTES] at this; omega
  have hIS_le : ISCRcw c ≤ B := by have := hle cwISCR; rw [CWG_ISCR] at this; omega
  have hGS_le : GSCRcw c ≤ B := by have := hle cwGSCR; rw [CWG_GSCR] at this; omega
  have hTS_le : TSCRcw c ≤ B := by have := hle cwTSCR; rw [CWG_TSCR] at this; omega
  have hc0 : Clean (setR (cwBase0 c) cwK (Kcw c)) := by
    have hinit : Clean (init0 n) := fun s hs => by
      unfold init0
      have : s.val ≠ 0 := by intro e; have : s = rN := Fin.ext e; rw [this] at hs; revert hs; decide
      simp [this]
    exact (((((hinit.setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _
  have hBase_hi : ∀ r : Rg, 6 ≤ r.val → r ≠ cwK → setR (cwBase0 c) cwK (Kcw c) r = 0 := by
    intro r hr hk
    have h1 : r ≠ rH := fun e => by rw [e] at hr; revert hr; decide
    have h2 : r ≠ cwL := fun e => by rw [e] at hr; revert hr; decide
    have h3 : r ≠ rM := fun e => by rw [e] at hr; revert hr; decide
    have h4 : r ≠ rOQ := fun e => by rw [e] at hr; revert hr; decide
    have h5 : r ≠ rANC := fun e => by rw [e] at hr; revert hr; decide
    have h6 : r.val ≠ 0 := by omega
    simp only [cwBase0, setR_other _ _ hk, setR_other _ _ h1, setR_other _ _ h2, setR_other _ _ h3,
      setR_other _ _ h4, setR_other _ _ h5, init0, h6, ↓reduceIte]
  let ρ0 := setR (cwBase0 c) cwK (Kcw c)
  have s1 := setE_to (w := encodeQuantumCircuit c) B cwB (by decide) (.add (.reg rH) (.const 4)) (by decide) ρ0 p hc0
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ0, cwBase0, setR_other, setR_same]; unfold Bcw at hB_le; omega)
    (hBase_hi cwB (by decide) (by decide)) (Bcw c)
    (by simp (disch := decide) only [Ex.eval, ρ0, cwBase0, setR_other, setR_same]; rfl) (by decide)
  let ρ1 := setR ρ0 cwB (Bcw c)
  have s2 := setE_to (w := encodeQuantumCircuit c) B cwC (by decide) (.add (.mul (.const 4) (.reg cwB)) (.const 1)) (by decide) ρ1 p
    (hc0.setR _ (by decide) _)
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ1, setR_same]; unfold Ccw at hC_le; omega)
    (by simp (disch := decide) only [ρ1, setR_other]; exact hBase_hi cwC (by decide) (by decide)) (Ccw c)
    (by simp (disch := decide) only [Ex.eval, ρ1, setR_same]; rfl) (by decide)
  let ρ2 := setR ρ1 cwC (Ccw c)
  have s3 := cwPow2_spec (w := encodeQuantumCircuit c) B cwK cwD (by decide) (by decide) (by decide) (by decide) (by decide)
    ρ2 p ((hc0.setR _ (by decide) _).setR _ (by decide) _)
    (by simp (disch := decide) only [ρ2, ρ1, setR_other]; exact hBase_hi cwD (by decide) (by decide))
    (by simp (disch := decide) only [ρ2, ρ1, setR_other]; exact hBase_hi cwQ4 (by decide) (by decide))
    (by simp (disch := decide) only [ρ2, ρ1, setR_other]; exact hBase_hi cwQ5 (by decide) (by decide))
    (by simp (disch := decide) only [ρ2, ρ1, ρ0, setR_other, setR_same]; exact hK_le)
    (by simp (disch := decide) only [ρ2, ρ1, ρ0, setR_other, setR_same]; exact hD_le)
  simp (disch := decide) only [ρ2, ρ1, ρ0, setR_other, setR_same] at s3
  let ρ3 := setR ρ2 cwD (Dcw c)
  have hc3 : Clean ρ3 := (((hc0.setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _)
  have s4 := setE_to (w := encodeQuantumCircuit c) B cwCELLS (by decide) (.mul (.reg cwD) (.reg cwD)) (by decide) ρ3 p hc3
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ3, setR_same]; unfold CELLScw at hCL_le; omega)
    (by simp (disch := decide) only [ρ3, ρ2, ρ1, setR_other]; exact hBase_hi cwCELLS (by decide) (by decide)) (CELLScw c)
    (by simp (disch := decide) only [Ex.eval, ρ3, setR_same]; rfl) (by decide)
  let ρ4 := setR ρ3 cwCELLS (CELLScw c)
  have s5 := setE_to (w := encodeQuantumCircuit c) B cwTBYTES (by decide) (.mul (.reg cwCELLS) (.reg cwB)) (by decide) ρ4 p
    (hc3.setR _ (by decide) _)
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ4, ρ3, ρ2, ρ1, setR_other, setR_same]; unfold TBYTEScw at hTB_le; omega)
    (by simp (disch := decide) only [ρ4, ρ3, ρ2, ρ1, setR_other]; exact hBase_hi cwTBYTES (by decide) (by decide)) (TBYTEScw c)
    (by simp (disch := decide) only [Ex.eval, ρ4, ρ3, ρ2, ρ1, setR_other, setR_same]; rfl) (by decide)
  let ρ5 := setR ρ4 cwTBYTES (TBYTEScw c)
  have s6 := setE_to (w := encodeQuantumCircuit c) B cwISCR (by decide) (.add (.mul (.const 2) (.reg cwK)) (.const 2)) (by decide) ρ5 p
    ((hc3.setR _ (by decide) _).setR _ (by decide) _)
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same]; unfold ISCRcw at hIS_le; omega)
    (by simp (disch := decide) only [ρ5, ρ4, ρ3, ρ2, ρ1, setR_other]; exact hBase_hi cwISCR (by decide) (by decide)) (ISCRcw c)
    (by simp (disch := decide) only [Ex.eval, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, setR_other, setR_same]; rfl) (by decide)
  let ρ6 := setR ρ5 cwISCR (ISCRcw c)
  have s7 := setE_to (w := encodeQuantumCircuit c) B cwGSCR (by decide) (.add (.mul (.const 2) (.reg cwB)) (.mul (.const 3) (.reg cwC))) (by decide) ρ6 p
    (((hc3.setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _)
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, setR_same]; unfold GSCRcw at hGS_le; omega)
    (by simp (disch := decide) only [ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other]; exact hBase_hi cwGSCR (by decide) (by decide)) (GSCRcw c)
    (by simp (disch := decide) only [Ex.eval, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, setR_same]; rfl) (by decide)
  let ρ7 := setR ρ6 cwGSCR (GSCRcw c)
  have s8 := setE_to (w := encodeQuantumCircuit c) B cwTSCR (by decide)
    (.add (.mul (.add (.reg cwD) (.const 1)) (.reg cwB)) (.mul (.reg cwD) (.reg cwC))) (by decide) ρ7 p
    ((((hc3.setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _)
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, setR_same]; have hBpos : 1 ≤ Bcw c := by unfold Bcw; omega
        have hD1 : Dcw c + 1 ≤ (Dcw c + 1) * Bcw c := Nat.le_mul_of_pos_right _ hBpos
        unfold TSCRcw at hTS_le; omega)
    (by simp (disch := decide) only [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other]; exact hBase_hi cwTSCR (by decide) (by decide)) (TSCRcw c)
    (by simp (disch := decide) only [Ex.eval, ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, setR_other, setR_same]; rfl) (by decide)
  have hEnd : setR ρ7 cwTSCR (TSCRcw c) = cwMid c := by
    funext ⟨v, hv⟩
    match v with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 =>
      simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, cwBase0, cwMid, setR, init0, Fin.ext_iff]
    | v' + 20 =>
      simp [ρ7, ρ6, ρ5, ρ4, ρ3, ρ2, ρ1, ρ0, cwBase0, cwMid, setR, init0, Fin.ext_iff]
  rw [hEnd] at s8
  exact ((s1.seq (s2.seq (s3.seq (s4.seq (s5.seq (s6.seq (s7.seq s8))))))).mono (by
    have hd2 := cb_d (B := B) (c := 620) (d := 2) (d' := 3) (by decide)
    unfold cb at *; omega)).out (by simp)

private theorem cwLayoutB_spec {n : Nat} (c : QuantumCircuit n) (B p : Nat)
    (hB : 20 * (n + c.ancillas + Acw c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    Runs (encodeQuantumCircuit c) cwLayoutB (cwMid c) p (CWG c) p (cb B 8000 3) [] := by
  have hle : ∀ r : Rg, CWG c r ≤ n + c.ancillas + Acw c + c.gates.length + 100 := cw_layout_le c
  have hL_le : Lcw c ≤ B := by unfold Lcw; omega
  have hB_le : Bcw c ≤ B := by have := hle cwB; rw [CWG_B] at this; omega
  have hC_le : Ccw c ≤ B := by have := hle cwC; rw [CWG_C] at this; omega
  have hCL_le : CELLScw c ≤ B := by have := hle cwCELLS; rw [CWG_CELLS] at this; omega
  have hTB_le : TBYTEScw c ≤ B := by have := hle cwTBYTES; rw [CWG_TBYTES] at this; omega
  have hIS_le : ISCRcw c ≤ B := by have := hle cwISCR; rw [CWG_ISCR] at this; omega
  have hGS_le : GSCRcw c ≤ B := by have := hle cwGSCR; rw [CWG_GSCR] at this; omega
  have hTS_le : TSCRcw c ≤ B := by have := hle cwTSCR; rw [CWG_TSCR] at this; omega
  have hST_le : STRIDEcw c ≤ B := by have := hle cwSTRIDE; rw [CWG_STRIDE] at this; omega
  have hFB_le : finalBase c ≤ B := by have := hle cwFB; rw [CWG_FB] at this; omega
  have hOUT_le : OUTcw c ≤ B := by have := hle cwOUT; rw [CWG_OUT] at this; omega
  have hA_le : Acw c ≤ B := by omega
  have hW_le : Wcw c ≤ B := by unfold Wcw; omega
  have hc0 : Clean (cwMid c) := fun s hs => by
    have hge : 20 ≤ s.val := by revert s hs; decide
    unfold cwMid; rcases s with ⟨v, hv⟩; dsimp only at hge ⊢
    match v with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 => omega
    | _ + 20 => rfl
  have hmN : cwMid c rN = n := rfl
  have hmL : cwMid c cwL = Lcw c := rfl
  have hmB : cwMid c cwB = Bcw c := rfl
  have hmC : cwMid c cwC = Ccw c := rfl
  have hmCL : cwMid c cwCELLS = CELLScw c := rfl
  have hmTB : cwMid c cwTBYTES = TBYTEScw c := rfl
  have hmIS : cwMid c cwISCR = ISCRcw c := rfl
  have hmGS : cwMid c cwGSCR = GSCRcw c := rfl
  have hmTS : cwMid c cwTSCR = TSCRcw c := rfl
  have hmST : cwMid c cwSTRIDE = 0 := rfl
  have hmFB : cwMid c cwFB = 0 := rfl
  have hmOUT : cwMid c cwOUT = 0 := rfl
  have hmA : cwMid c cwA = 0 := rfl
  have hmW : cwMid c rW = 0 := rfl
  have hmX1 : cwMid c cwX1 = 0 := rfl
  have h3TB : 3 * TBYTEScw c ≤ STRIDEcw c := by unfold STRIDEcw; omega
  have hCI : CELLScw c * ISCRcw c ≤ STRIDEcw c := by unfold STRIDEcw; omega
  have hCG : CELLScw c * GSCRcw c ≤ STRIDEcw c := by unfold STRIDEcw; omega
  have hCT : CELLScw c * TSCRcw c ≤ STRIDEcw c := by unfold STRIDEcw; omega
  have s1 := setE_to (w := encodeQuantumCircuit c) B cwSTRIDE (by decide) (.mul (.const 3) (.reg cwTBYTES)) (by decide)
    (cwMid c) p hc0 (by simp only [Ex.AllLe, Ex.eval, hmTB]; omega) hmST (3 * TBYTEScw c)
    (by simp only [Ex.eval, hmTB]) (by decide)
  let ρ1 := setR (cwMid c) cwSTRIDE (3 * TBYTEScw c)
  have s2 := setE_to (w := encodeQuantumCircuit c) B cwX1 (by decide) (.mul (.reg cwCELLS) (.reg cwISCR)) (by decide)
    ρ1 p (hc0.setR _ (by decide) _)
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ1, setR_other, hmCL, hmIS]; omega)
    (by simp (disch := decide) only [ρ1, setR_other, hmX1]) (CELLScw c * ISCRcw c)
    (by simp (disch := decide) only [Ex.eval, ρ1, setR_other, hmCL, hmIS]) (by decide)
  have s3 := move_spec (w := encodeQuantumCircuit c) cwX1 cwSTRIDE (by decide) (setR ρ1 cwX1 (CELLScw c * ISCRcw c)) p
  have h3Eq : setR (setR (setR ρ1 cwX1 (CELLScw c * ISCRcw c)) cwX1 0) cwSTRIDE
      ((setR ρ1 cwX1 (CELLScw c * ISCRcw c)) cwSTRIDE + (setR ρ1 cwX1 (CELLScw c * ISCRcw c)) cwX1) =
      setR (cwMid c) cwSTRIDE (3 * TBYTEScw c + CELLScw c * ISCRcw c) := by
    funext u
    by_cases hS : u = cwSTRIDE; · subst hS; simp (disch := decide) only [ρ1, setR_other, setR_same]
    by_cases hX : u = cwX1; · subst hX; simp [setR_other _ _ hS, setR_same, hmX1]
    simp [ρ1, setR_other _ _ hS, setR_other _ _ hX]
  rw [h3Eq] at s3
  let ρ2 := setR (cwMid c) cwSTRIDE (3 * TBYTEScw c + CELLScw c * ISCRcw c)
  have s4 := setE_to (w := encodeQuantumCircuit c) B cwX1 (by decide) (.mul (.reg cwCELLS) (.reg cwGSCR)) (by decide)
    ρ2 p (hc0.setR _ (by decide) _)
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ2, setR_other, hmCL, hmGS]; omega)
    (by simp (disch := decide) only [ρ2, setR_other, hmX1]) (CELLScw c * GSCRcw c)
    (by simp (disch := decide) only [Ex.eval, ρ2, setR_other, hmCL, hmGS]) (by decide)
  have s5 := move_spec (w := encodeQuantumCircuit c) cwX1 cwSTRIDE (by decide) (setR ρ2 cwX1 (CELLScw c * GSCRcw c)) p
  have h5Eq : setR (setR (setR ρ2 cwX1 (CELLScw c * GSCRcw c)) cwX1 0) cwSTRIDE
      ((setR ρ2 cwX1 (CELLScw c * GSCRcw c)) cwSTRIDE + (setR ρ2 cwX1 (CELLScw c * GSCRcw c)) cwX1) =
      setR (cwMid c) cwSTRIDE (3 * TBYTEScw c + CELLScw c * ISCRcw c + CELLScw c * GSCRcw c) := by
    funext u
    by_cases hS : u = cwSTRIDE; · subst hS; simp (disch := decide) only [ρ2, setR_other, setR_same]
    by_cases hX : u = cwX1; · subst hX; simp [setR_other _ _ hS, setR_same, hmX1]
    simp [ρ2, setR_other _ _ hS, setR_other _ _ hX]
  rw [h5Eq] at s5
  let ρ3 := setR (cwMid c) cwSTRIDE (3 * TBYTEScw c + CELLScw c * ISCRcw c + CELLScw c * GSCRcw c)
  have s6 := setE_to (w := encodeQuantumCircuit c) B cwX1 (by decide) (.mul (.reg cwCELLS) (.reg cwTSCR)) (by decide)
    ρ3 p (hc0.setR _ (by decide) _)
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ3, setR_other, hmCL, hmTS]; omega)
    (by simp (disch := decide) only [ρ3, setR_other, hmX1]) (CELLScw c * TSCRcw c)
    (by simp (disch := decide) only [Ex.eval, ρ3, setR_other, hmCL, hmTS]) (by decide)
  have s7 := move_spec (w := encodeQuantumCircuit c) cwX1 cwSTRIDE (by decide) (setR ρ3 cwX1 (CELLScw c * TSCRcw c)) p
  have h7Eq : setR (setR (setR ρ3 cwX1 (CELLScw c * TSCRcw c)) cwX1 0) cwSTRIDE
      ((setR ρ3 cwX1 (CELLScw c * TSCRcw c)) cwSTRIDE + (setR ρ3 cwX1 (CELLScw c * TSCRcw c)) cwX1) =
      setR (cwMid c) cwSTRIDE (STRIDEcw c) := by
    funext u
    by_cases hS : u = cwSTRIDE; · subst hS; simp (disch := decide) only [ρ3, setR_other, setR_same]; unfold STRIDEcw; omega
    by_cases hX : u = cwX1; · subst hX; simp [setR_other _ _ hS, setR_same, hmX1]
    simp [ρ3, setR_other _ _ hS, setR_other _ _ hX]
  rw [h7Eq] at s7
  let ρ4 := setR (cwMid c) cwSTRIDE (STRIDEcw c)
  have s8 := setE_to (w := encodeQuantumCircuit c) B cwFB (by decide)
    (.add (.add (.const 1) (.mul (.reg cwL) (.reg cwSTRIDE))) (.reg cwTBYTES)) (by decide)
    ρ4 p (hc0.setR _ (by decide) _)
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ4, setR_other, setR_same, hmL, hmTB]
        unfold finalBase tabBase at hFB_le; omega)
    (by simp (disch := decide) only [ρ4, setR_other, hmFB]) (finalBase c)
    (by simp (disch := decide) only [Ex.eval, ρ4, setR_other, setR_same, hmL, hmTB]; rfl) (by decide)
  let ρ5 := setR ρ4 cwFB (finalBase c)
  have s9 := setE_to (w := encodeQuantumCircuit c) B cwOUT (by decide)
    (.add (.reg cwFB) (.add (.mul (.const 4) (.reg cwB)) (.mul (.const 3) (.reg cwC)))) (by decide)
    ρ5 p ((hc0.setR _ (by decide) _).setR _ (by decide) _)
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ5, ρ4, setR_other, setR_same, hmB, hmC]
        have hOutEq : finalBase c + (4 * Bcw c + 3 * Ccw c) = OUTcw c := by
          unfold OUTcw diffCarry diffBase thrBase t3Carry t3Base t2Carry t2Base; omega
        omega)
    (by simp (disch := decide) only [ρ5, ρ4, setR_other, hmOUT]) (OUTcw c)
    (by simp (disch := decide) only [Ex.eval, ρ5, ρ4, setR_other, setR_same, hmB, hmC]
        unfold OUTcw diffCarry diffBase thrBase t3Carry t3Base t2Carry t2Base; omega) (by decide)
  let ρ6 := setR ρ5 cwOUT (OUTcw c)
  have s10 := setE_to (w := encodeQuantumCircuit c) B cwA (by decide) (.add (.reg cwOUT) (.const 1)) (by decide)
    ρ6 p (((hc0.setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _)
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ6, setR_same]; unfold Acw at hA_le; omega)
    (by simp (disch := decide) only [ρ6, ρ5, ρ4, setR_other, hmA]) (Acw c)
    (by simp (disch := decide) only [Ex.eval, ρ6, setR_same]; rfl) (by decide)
  let ρ7 := setR ρ6 cwA (Acw c)
  have s11 := setE_to (w := encodeQuantumCircuit c) B rW (by decide) (.add (.reg rN) (.reg cwA)) (by decide)
    ρ7 p ((((hc0.setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _).setR _ (by decide) _)
    (by simp (disch := decide) only [Ex.AllLe, Ex.eval, ρ7, ρ6, ρ5, ρ4, setR_other, setR_same, hmN]; unfold Wcw at hW_le; omega)
    (by simp (disch := decide) only [ρ7, ρ6, ρ5, ρ4, setR_other, hmW]) (Wcw c)
    (by simp (disch := decide) only [Ex.eval, ρ7, ρ6, ρ5, ρ4, setR_other, setR_same, hmN]; rfl) (by decide)
  have hEnd : setR ρ7 rW (Wcw c) = CWG c := by
    funext ⟨v, hv⟩
    match v with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 =>
      simp [ρ7, ρ6, ρ5, ρ4, cwMid, CWG, setR, Fin.ext_iff]
    | v' + 20 =>
      simp [ρ7, ρ6, ρ5, ρ4, cwMid, CWG, setR, Fin.ext_iff]
  rw [hEnd] at s11
  exact ((s1.seq (s2.seq (s3.seq (s4.seq (s5.seq (s6.seq (s7.seq (s8.seq (s9.seq (s10.seq s11)))))))))).mono (by
    have hv1 : setR ρ1 cwX1 (CELLScw c * ISCRcw c) cwX1 ≤ B := by simp only [setR_same]; omega
    have hv2 : setR ρ2 cwX1 (CELLScw c * GSCRcw c) cwX1 ≤ B := by simp only [setR_same]; omega
    have hv3 : setR ρ3 cwX1 (CELLScw c * TSCRcw c) cwX1 ≤ B := by simp only [setR_same]; omega
    have hlin := Nat.le_trans (cb_lin (B := B) 24 20 (Nat.le_refl B))
      (Nat.le_trans (cb_c (c' := 50) (by decide)) (cb_d (d' := 3) (by decide)))
    have hd2 := cb_d (B := B) (c := 620) (d := 2) (d' := 3) (by decide)
    unfold cb at *; omega)).out (by simp)

theorem cwSetup_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (hB : 20 * (n + c.ancillas + Acw c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    let w := encodeQuantumCircuit c
    Runs w cwSetup (init0 n) w.length (CWG c) w.length (cb B 35000 5) [] := by
  have s1 := cwReadHdr_spec c B hB
  have s2 := cwComputeCutwidth_spec c B hB
  have s3 := cwLayoutA_spec c B (encodeQuantumCircuit c).length hB
  have s4 := cwLayoutB_spec c B (encodeQuantumCircuit c).length hB
  exact ((s1.seq (s2.seq (s3.seq s4))).mono (by
    have hd3a := cb_d (B := B) (c := 6000) (d := 3) (d' := 5) (by decide)
    have hd3b := cb_d (B := B) (c := 8000) (d := 3) (d' := 5) (by decide)
    unfold cb at *; omega)).out (by simp)

/-- Header emitter for `compileCutwidth c`. -/
def cwHeader : Stmt NR :=
  .seq (emitN cwA) (.seq (.emit .sep) (.seq (emitN cwOUT) (.emit .sep)))

theorem cwHeader_spec {n : Nat} (c : QuantumCircuit n) (B p : Nat)
    (hB : 20 * (n + c.ancillas + Acw c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    Runs (encodeQuantumCircuit c) cwHeader (CWG c) p (CWG c) p (cb B 4000 2)
      (encodeHeader (Acw c) (OUTcw c)) := by
  have hz := CWG_clean c
  have hOUT_le : OUTcw c ≤ Acw c := by unfold Acw; omega
  have e1 := emitN_spec (w := encodeQuantumCircuit c) B cwA (by decide) (by decide) (CWG c) p
    (hz _ (by decide)) (hz _ (by decide)) (hz _ (by decide)) (hz _ (by decide)) (by rw [CWG_A]; omega)
  have e2 := Runs.emit (w := encodeQuantumCircuit c) .sep (CWG c) p
  have e3 := emitN_spec (w := encodeQuantumCircuit c) B cwOUT (by decide) (by decide) (CWG c) p
    (hz _ (by decide)) (hz _ (by decide)) (hz _ (by decide)) (hz _ (by decide)) (by rw [CWG_OUT]; omega)
  have e4 := Runs.emit (w := encodeQuantumCircuit c) .sep (CWG c) p
  exact ((e1.seq (e2.seq (e3.seq e4))).mono (by
    have h1 := le_cb B 10 2
    have hd1 := cb_d (B := B) (c := 1) (d := 1) (d' := 2) (by decide)
    unfold cb at *; omega)).out (by simp [CWG_A, CWG_OUT, encodeHeader])

/-- Initial constant-1 wire emitter (`notG 1`). -/
def cwInitOne : Stmt NR := notM (.const 1)

theorem cwInitOne_spec {n : Nat} (c : QuantumCircuit n) (B p : Nat)
    (hB : 20 * (n + c.ancillas + Acw c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    Runs (encodeQuantumCircuit c) cwInitOne (CWG c) p (CWG c) p (cb B 3000 2)
      (E (Wcw c) (notG 1)) := by
  have h := notM_spec (w := encodeQuantumCircuit c) B (.const 1) (by decide) (CWG c) p (CWG_clean c)
    (by simp only [Ex.AllLe]; omega)
    (by simp only [Ex.eval, CWG_W]; unfold Wcw; omega)
  unfold cwInitOne; simpa only [Ex.eval, CWG_W] using h

/-- **The full P-uniform register-machine emitter for `compileCutwidth`.** -/
def cwEmitter : Stmt NR :=
  .seq cwSetup (.seq cwHeader (.seq cwInitOne (.seq cwAllSteps cwFinalStage)))

/-- **FULL EMITTER SPECIFICATION.** `cwEmitter` computes `encodeClassicalCircuit (compileCutwidth c)`
    from `encodeQuantumCircuit c` in `O(B^8)` register-machine steps. -/
theorem cwEmitter_spec {n : Nat} (c : QuantumCircuit n) (B : Nat)
    (hB : 20 * (n + c.ancillas + Acw c + c.gates.length + (encodeQuantumCircuit c).length + 100) ≤ B) :
    Runs (encodeQuantumCircuit c) cwEmitter (init0 n) (encodeQuantumCircuit c).length
      (CWG c) (encodeQuantumCircuit c).length (cb B 1000000 8)
      (encodeClassicalCircuit (compileCutwidth c)) := by
  let L := (encodeQuantumCircuit c).length
  have s1 := cwSetup_spec c B hB
  have s2 := cwHeader_spec c B L hB
  have s3 := cwInitOne_spec c B L hB
  have s4 := cwAllSteps_spec c B hB
  have s5 := cwFinalStage_spec c B hB
  refine ((s1.seq (s2.seq (s3.seq (s4.seq s5)))).mono ?_).out ?_
  · have a1 := cb_d (B := B) (c := 35000) (d := 5) (d' := 8) (by decide)
    have a2 := cb_d (B := B) (c := 4000) (d := 2) (d' := 8) (by decide)
    have a3 := cb_d (B := B) (c := 3000) (d := 2) (d' := 8) (by decide)
    have a5 := cb_d (B := B) (c := 250000) (d := 3) (d' := 8) (by decide)
    unfold cb at *; omega
  · show [] ++ (encodeHeader (Acw c) (OUTcw c) ++ (E (Wcw c) (notG 1) ++
        (E (Wcw c) ((List.range (Lcw c)).flatMap (stepNG c)) ++ E (Wcw c) (finalStageNG c)))) =
        encodeHeader (Acw c) (OUTcw c) ++ E (Wcw c) (compileCutwidthNG c)
    simp only [compileCutwidthNG, E_append, List.nil_append, List.append_assoc]

end CutwidthEmitter

/-! ## 4. Top-Level P-Uniformity & `UniformP` Inclusion -/

private theorem PolyBounded.pow8 {f : Nat → Nat} (hf : PolyBounded f) :
    PolyBounded (fun n => f n ^ 8) := by
  have h4 := CliffordUniform.PolyBounded.pow4 hf
  have h8 := PolyBounded.mul h4 h4
  exact PolyBounded.mono (fun n => by
    show f n ^ 8 ≤ f n ^ 4 * f n ^ 4
    rw [← Nat.pow_add]; exact Nat.le_refl _) h8

/-- **PROVED.** `compileCutwidth` preserves P-uniformity on every polynomial-size
    `LogCutwidth` quantum circuit family (with arbitrary Hadamard count, arbitrary
    Toffoli count, and arbitrary stabilizer rank). -/
theorem compileCutwidth_pUniform (f : QuantumFamily) (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hLog : LogCutwidth f) :
    PUniformClassical (fun n => compileCutwidth (f n)) := by
  obtain ⟨Lb, hLb, hlen⟩ := RM.PolyTimeComputable.length_bound hU
  have hn : PolyBounded (fun n => n) :=
    PolyBounded.mono (fun n => by rw [Nat.pow_one]; omega) (PolyBounded.succ_pow 1)
  have hA : PolyBounded (fun n => Acw (f n)) :=
    (compileCutwidth_size_poly f hAnc hGates hLog).1
  let Bf : Nat → Nat := fun n => 20 * (n + (f n).ancillas + Acw (f n) + (f n).gates.length + Lb n + 100)
  have hBf1 : PolyBounded (fun n => Bf n + 1) :=
    PolyBounded.add
      (PolyBounded.scale 20 (PolyBounded.add (PolyBounded.add (PolyBounded.add (PolyBounded.add
        (PolyBounded.add hn hAnc) hA) hGates) hLb) (PolyBounded.const 100)))
      (PolyBounded.const 1)
  have hcost : PolyBounded (fun n => RM.cb (Bf n) 1000000 8) :=
    PolyBounded.mono (fun n => Nat.le_refl _) (PolyBounded.scale 1000000 (PolyBounded.pow8 hBf1))
  unfold PUniformClassical
  refine RM.polyTime_compose hU cwEmitter
    (fun n => encodeClassicalCircuit (compileCutwidth (f n))) _ hcost ?_
  intro n
  obtain ⟨cost, hle, hexec⟩ :=
    cwEmitter_spec (f n) (Bf n) (by have := hlen n; dsimp only [Bf]; omega)
  exact ⟨CWG (f n), _, cost, hle, hexec⟩

/-- **PROVED (unconditional).** Every language decided by a P-uniform polynomial-size
    `LogCutwidth` quantum circuit family belongs to `UniformP`. -/
theorem logCutwidth_in_uniformP {L : Language} {f : QuantumFamily}
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hDec : DecidesQuantum f L)
    (hLog : LogCutwidth f) :
    UniformP L := by
  have hSize := compileCutwidth_size_poly f hAnc hGates hLog
  refine ⟨fun n => compileCutwidth (f n),
    compileCutwidth_pUniform f hU hAnc hGates hLog,
    hSize.1, hSize.2, ?_⟩
  intro x
  have hcorr := compileCutwidth_correct (f x.length) (Bits.ofList x)
  constructor
  · intro hL
    rw [hcorr]
    exact (CutwidthCore.cutwidthSimAccept_iff_accepts (f x.length) (Bits.ofList x)).mpr ((hDec x).1 hL)
  · intro ha
    apply Classical.byContradiction
    intro hn
    have hf := CutwidthCore.cutwidthSimAccept_false_of_rejects (f x.length) (Bits.ofList x) ((hDec x).2 hn)
    rw [hcorr, hf] at ha; cases ha

/-- **PROVED (composed with `normalizeConeTableau`).** Every language decided by a P-uniform
    polynomial-size quantum circuit family whose `normalizeConeTableau` normal form satisfies
    `LogCutwidth` belongs to `UniformP`. -/
theorem normalizeConeTableau_logCutwidth_in_uniformP {L : Language} {f : QuantumFamily}
    (hU : PUniformQuantum f)
    (hAnc : PolyBounded (fun n => (f n).ancillas))
    (hGates : PolyBounded (fun n => (f n).gates.length))
    (hDec : DecidesQuantum f L)
    (hLog : LogCutwidth (fun n => normalizeConeTableau (f n))) :
    UniformP L := by
  refine logCutwidth_in_uniformP
    (TableauToffoliUniform.normalizeConeTableau_pUniform f hU hAnc hGates)
    hAnc
    (PolyBounded.mono (fun n => TableauToffoliCore.normalizeConeTableau_gates_le (f n)) hGates)
    (TableauToffoliCore.normalizeConeTableau_decides hDec)
    hLog

/-! ## 5. Strict-Separation Witness `cutwidthWitnessFamily` -/

/-- Repeat `[.h a, .h b, .toffoli a b c]` exactly `k` times. -/
def cutwidthWitnessBlock {m : Nat} (a b c : Fin m) (ha : a ≠ c) (hb : b ≠ c) :
    Nat → List (QGate m)
  | 0 => []
  | k + 1 => .h a :: .h b :: .toffoli a b c ha hb :: cutwidthWitnessBlock a b c ha hb k

private theorem cwFin_ne {m i j : Nat} (hi : i < m) (hj : j < m) (h : i ≠ j) :
    (⟨i, hi⟩ : Fin m) ≠ ⟨j, hj⟩ :=
  fun heq => h (congrArg Fin.val heq)

/-- Four ancillas: the separate output ancilla `3` is flipped to `1`, while ancillas
    `0, 1, 2` repeatedly branch the stabilizer decomposition. -/
def cutwidthWitnessFamily : QuantumFamily := fun n =>
  { ancillas := 4
    gates := .x ⟨3, by omega⟩ ::
      cutwidthWitnessBlock (m := n + 4) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
        (cwFin_ne _ _ (by decide)) (cwFin_ne _ _ (by decide)) (n + 2)
    output := ⟨3, by omega⟩ }

/-- Language decided by `cutwidthWitnessFamily` (all-accept). -/
def cutwidthWitnessLang : Language := fun _ => True

private theorem cwBlock_counts {m : Nat} (a b c : Fin m) (ha : a ≠ c) (hb : b ≠ c) :
    ∀ k,
      (cutwidthWitnessBlock a b c ha hb k).length = 3 * k ∧
      hCount (cutwidthWitnessBlock a b c ha hb k) = 2 * k ∧
      toffoliCount (cutwidthWitnessBlock a b c ha hb k) = k ∧
      hCountOn a (cutwidthWitnessBlock a b c ha hb k) ≥ k ∧
      hCountOn b (cutwidthWitnessBlock a b c ha hb k) ≥ k := by
  intro k
  induction k with
  | zero => simp [cutwidthWitnessBlock, hCount, toffoliCount, hCountOn]
  | succ k ih =>
    simp only [cutwidthWitnessBlock, List.length_cons, hCount, toffoliCount, hCountOn,
      ↓reduceIte]
    split <;> split <;> omega

theorem cutwidthWitnessFamily_counts (n : Nat) :
    (cutwidthWitnessFamily n).gates.length = 3 * (n + 2) + 1 ∧
    hCount (cutwidthWitnessFamily n).gates = 2 * (n + 2) ∧
    toffoliCount (cutwidthWitnessFamily n).gates = n + 2 ∧
    postHToffoliCount (cutwidthWitnessFamily n) = n + 2 := by
  have hc := cwBlock_counts (m := n + 4) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
    (cwFin_ne _ _ (by decide)) (cwFin_ne _ _ (by decide)) (n + 2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [cutwidthWitnessFamily, List.length_cons, hc.1]
  · simp only [cutwidthWitnessFamily, hCount, hc.2.1]
  · simp only [cutwidthWitnessFamily, toffoliCount, hc.2.2.1]
  · change toffoliCount (cutwidthWitnessBlock (m := n + 4) ⟨0, by omega⟩ ⟨1, by omega⟩
        ⟨2, by omega⟩ (cwFin_ne _ _ (by decide)) (cwFin_ne _ _ (by decide)) (n + 2)) = n + 2
    exact hc.2.2.1

theorem cutwidthWitnessFamily_poly :
    PolyBounded (fun n => (cutwidthWitnessFamily n).ancillas) ∧
    PolyBounded (fun n => (cutwidthWitnessFamily n).gates.length) := by
  refine ⟨PolyBounded.const 4, ⟨7, 1, fun n => ?_⟩⟩
  show (cutwidthWitnessFamily n).gates.length ≤ 7 * (n + 1) ^ 1
  rw [(cutwidthWitnessFamily_counts n).1, Nat.pow_one]
  omega

private theorem cwBlock_support {m : Nat} (a b c w : Fin m) (ha : a ≠ c) (hb : b ≠ c) :
    ∀ k, gatesTouch w (cutwidthWitnessBlock a b c ha hb k) = true →
      w = a ∨ w = b ∨ w = c := by
  intro k
  induction k with
  | zero => intro h; simp [cutwidthWitnessBlock, gatesTouch] at h
  | succ k ih =>
    intro h
    simp only [cutwidthWitnessBlock, gatesTouch_cons, CutwidthCore.gateTouches,
      Bool.or_eq_true, decide_eq_true_eq] at h
    grind

private theorem cwTouch_of_sublist {m : Nat} (w : Fin m) {l1 l2 : List (QGate m)}
    (hs : l1.Sublist l2) (h : gatesTouch w l1 = true) : gatesTouch w l2 = true := by
  unfold gatesTouch at h ⊢
  obtain ⟨g, hg, ht⟩ := List.any_eq_true.mp h
  exact List.any_eq_true.mpr ⟨g, hs.subset hg, ht⟩

/-- The witness family has constant cutwidth at most `4`, independently of `n`. -/
theorem cutwidthWitnessFamily_cutwidth_le (n : Nat) :
    cutwidth (cutwidthWitnessFamily n) ≤ 4 := by
  apply cutwidth_le_of_forall
  intro t _
  let S : List (Fin (n + 4)) :=
    [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩]
  have hsupport : ∀ w : Fin (n + 4),
      gatesTouch w (cutwidthWitnessFamily n).gates = true → w ∈ S := by
    intro w hw
    change (CutwidthCore.gateTouches w (.x ⟨3, by omega⟩) ||
      gatesTouch w (cutwidthWitnessBlock (m := n + 4) ⟨0, by omega⟩ ⟨1, by omega⟩
        ⟨2, by omega⟩ (cwFin_ne _ _ (by decide)) (cwFin_ne _ _ (by decide)) (n + 2))) = true at hw
    rw [Bool.or_eq_true] at hw
    rcases hw with hw | hw
    · have he : w = ⟨3, by omega⟩ := of_decide_eq_true hw
      simp [S, he]
    · rcases cwBlock_support _ _ _ w _ _ _ hw with h | h | h <;> simp [S, h]
  have hsub : ∀ w ∈ workFrontier (cutwidthWitnessFamily n) t, w ∈ S := by
    intro w hw
    rw [mem_workFrontier] at hw
    apply hsupport
    unfold workPred activePred at hw
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hw
    rcases hw with ⟨hpre, _⟩ | hcur
    · exact cwTouch_of_sublist w (List.take_sublist _ _) hpre
    · cases hg : (cutwidthWitnessFamily n).gates[t]? with
      | none => simp [hg] at hcur
      | some g =>
        simp only [hg] at hcur
        unfold gatesTouch
        exact List.any_eq_true.mpr ⟨g, List.mem_of_getElem? hg, hcur⟩
  exact List.Nodup.length_le_of_subset (workFrontier_nodup _ _) hsub

theorem cutwidthWitnessFamily_logCutwidth : LogCutwidth cutwidthWitnessFamily :=
  ⟨0, 4, fun n => by simpa using cutwidthWitnessFamily_cutwidth_le n⟩

private theorem cwSafe_hCountOn {n : Nat} (c : QuantumCircuit n)
    (w : Fin (n + c.ancillas)) (hs : isSafeSplitWire c w = true) :
    hCountOn w c.gates = 1 := by
  unfold isSafeSplitWire at hs
  have hs1 := ((Bool.and_eq_true _ _).mp hs).1
  exact of_decide_eq_true ((Bool.and_eq_true _ _).mp hs1).2

private theorem cwBlock_control {m : Nat} (a b c v : Fin m) (ha : a ≠ c) (hb : b ≠ c) :
    ∀ k, isToffoliControl v (cutwidthWitnessBlock a b c ha hb k) = true → v = a ∨ v = b := by
  intro k
  induction k with
  | zero => intro h; simp [cutwidthWitnessBlock, isToffoliControl] at h
  | succ k ih =>
    intro h
    simp only [cutwidthWitnessBlock, isToffoliControl, List.any_cons, Bool.false_or,
      Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with (h | h) | h
    · exact Or.inl h.symm
    · exact Or.inr h.symm
    · exact ih h

private theorem cwGeneric_safeSplit {n : Nat} (c : QuantumCircuit n)
    (a b d o : Fin (n + c.ancillas)) (ha : a ≠ d) (hb : b ≠ d) (k : Nat)
    (hg : c.gates = .x o :: cutwidthWitnessBlock a b d ha hb (k + 2)) :
    safeSplitWires c = [] := by
  unfold safeSplitWires
  apply List.filter_eq_nil_iff.mpr
  intro w _ hboth
  obtain ⟨hs, ht⟩ := (Bool.and_eq_true _ _).mp hboth
  have h1 := cwSafe_hCountOn c w hs
  have hc := cwBlock_counts a b d ha hb (k + 2)
  rw [hg] at h1 ht
  simp only [hCountOn] at h1
  simp only [isToffoliControl, List.any_cons, Bool.false_or] at ht
  rcases cwBlock_control a b d w ha hb (k + 2) ht with hw | hw
  · subst hw
    have := hc.2.2.2.1
    omega
  · subst hw
    have := hc.2.2.2.2
    omega

/-- No wire of the witness is a safe stabilizer split wire. -/
theorem cutwidthWitnessFamily_safeSplitWires (n : Nat) :
    safeSplitWires (cutwidthWitnessFamily n) = [] :=
  cwGeneric_safeSplit (cutwidthWitnessFamily n) _ _ _ _ _ _ n rfl

theorem cutwidthWitnessFamily_not_logStabSplit : ¬ LogStabSplit cutwidthWitnessFamily := by
  intro h
  have hb := h.2 0 (cutwidthWitnessFamily 0) (by
    rw [cutwidthWitnessFamily_safeSplitWires]
    simp [condBranches, condGatesBranches])
  rw [(cutwidthWitnessFamily_counts 0).2.2.1] at hb
  omega

private theorem cwFlatMap_length_eq {α β : Type} (l : List α) (f : α → List β) (k : Nat)
    (h : ∀ x ∈ l, (f x).length = k) : (l.flatMap f).length = k * l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem _ hy)),
      Nat.mul_succ]
    omega

private theorem cwBlock_stabRank {m : Nat} (a b c : Fin m)
    (hab : a ≠ b) (ha : a ≠ c) (hb : b ≠ c) :
    ∀ k (brs : List (StabBranch m)),
      (stabRankLoop (cutwidthWitnessBlock a b c ha hb k) brs).length = 2 ^ k * brs.length := by
  intro k
  induction k with
  | zero => intro brs; simp [cutwidthWitnessBlock, stabRankLoop]
  | succ k ih =>
    intro brs
    let step1 := brs.flatMap (StabRankCore.stepBranch (.h a))
    let step2 := step1.flatMap (StabRankCore.stepBranch (.h b))
    have h1 : step1.length = brs.length := by
      simpa [step1] using cwFlatMap_length_eq brs (StabRankCore.stepBranch (.h a)) 1
        (fun _ _ => rfl)
    have h2 : step2.length = step1.length := by
      simpa [step2] using cwFlatMap_length_eq step1 (StabRankCore.stepBranch (.h b)) 1
        (fun _ _ => rfl)
    have hunknown : ∀ br ∈ step2, br.zKnown a = none ∧ br.zKnown b = none := by
      intro br hbr
      obtain ⟨br1, hbr1, hbr⟩ := List.mem_flatMap.mp hbr
      obtain ⟨br0, _, hbr1⟩ := List.mem_flatMap.mp hbr1
      simp only [StabRankCore.stepBranch, List.mem_singleton] at hbr hbr1
      subst hbr
      subst hbr1
      simp [updateZKnown, hab]
    have h3 : (step2.flatMap (StabRankCore.stepBranch (.toffoli a b c ha hb))).length =
        2 * step2.length := by
      apply cwFlatMap_length_eq
      intro br hbr
      obtain ⟨hua, hub⟩ := hunknown br hbr
      simp [StabRankCore.stepBranch, hua, hub]
    change (stabRankLoop (cutwidthWitnessBlock a b c ha hb k)
      (step2.flatMap (StabRankCore.stepBranch (.toffoli a b c ha hb)))).length = _
    rw [ih, h3, h2, h1, Nat.pow_succ, Nat.mul_assoc]

/-- The adaptive stabilizer-rank decomposition of the witness has exactly `2 ^ (n + 2)` branches. -/
theorem cutwidthWitnessFamily_stabRank (n : Nat) :
    (stabRankDecomp (cutwidthWitnessFamily n)).length = 2 ^ (n + 2) := by
  unfold stabRankDecomp cutwidthWitnessFamily
  simp only [stabRankLoop, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [cwBlock_stabRank _ _ _ (cwFin_ne _ _ (by decide))]
  simp [StabRankCore.stepBranch]

private theorem cwBlock_output_known {m : Nat} (a b c o : Fin m)
    (ha : a ≠ c) (hb : b ≠ c) (hao : o ≠ a) (hbo : o ≠ b) (hco : o ≠ c) :
    ∀ k (z : Fin m → Option Bool) (st : QState m),
      ZKnownSound z st → z o = some true →
      ∃ z', ZKnownSound z' (evalQGates (cutwidthWitnessBlock a b c ha hb k) st) ∧
        z' o = some true := by
  intro k
  induction k with
  | zero => intro z st hs hz; exact ⟨z, hs, hz⟩
  | succ k ih =>
    intro z st hs hz
    let z1 := updateZKnown (.h a) z
    let z2 := updateZKnown (.h b) z1
    let z3 := updateZKnown (.toffoli a b c ha hb) z2
    have hs1 := updateZKnown_sound hs (.h a)
    have hs2 := updateZKnown_sound hs1 (.h b)
    have hs3 := updateZKnown_sound hs2 (.toffoli a b c ha hb)
    apply ih z3 _ hs3
    simp [z3, z2, z1, updateZKnown, hao, hbo, hco, hz]

private theorem cwRun_norm {n : Nat} (c : QuantumCircuit n) (x : Bits n) :
    stateNormSq (runQuantum c x) = 2 ^ (runQuantum c x).hadamards :=
  evalQGates_norm_preserving _ _ (by rw [stateNormSq_basisState]; rfl)

/-- The witness decides the all-accept language with probability `1`. -/
theorem cutwidthWitnessFamily_decides :
    DecidesQuantum cutwidthWitnessFamily cutwidthWitnessLang := by
  intro x
  constructor
  · intro _
    let n := x.length
    let st0 := basisState ((Bits.ofList x).padZeros 4)
    let o : Fin (n + 4) := ⟨3, by omega⟩
    have hs0 : ZKnownSound (initZKnown 4) st0 := initZKnown_sound (Bits.ofList x)
    have hs1 := updateZKnown_sound hs0 (.x o)
    have hz1 : updateZKnown (.x o) (initZKnown (m := n + 4) 4) o = some true := by
      simp [updateZKnown, initZKnown, o]
    obtain ⟨z, hz, hzo⟩ := cwBlock_output_known (m := n + 4)
      ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ o
      (cwFin_ne _ _ (by decide)) (cwFin_ne _ _ (by decide))
      (cwFin_ne _ _ (by decide)) (cwFin_ne _ _ (by decide)) (cwFin_ne _ _ (by decide))
      (n + 2) _ _ hs1 hz1
    let stF : QState (n + 4) := runQuantum (cutwidthWitnessFamily n) (Bits.ofList x)
    have hfinal : ZKnownSound z stF := hz
    have hsum : acceptWeight stF o = stateNormSq stF := by
      unfold acceptWeight stateNormSq
      apply sumOver_congr
      intro bs
      cases hbs : bs.get o with
      | true => simp
      | false =>
        have hne : bs.get o ≠ true := by rw [hbs]; decide
        have hzero := hfinal o true hzo bs hne
        simp [hzero]
    have hnorm : stateNormSq stF = 2 ^ stF.hadamards :=
      cwRun_norm (cutwidthWitnessFamily n) (Bits.ofList x)
    change 3 * acceptWeight stF o ≥ 2 * 2 ^ stF.hadamards
    rw [hsum, hnorm]
    omega
  · intro h; exact False.elim (h trivial)

private theorem cw_not_log (g : Nat → Nat) (hg : ∀ n, n ≤ g n) :
    ¬ ∃ c d : Nat, ∀ n, g n ≤ c * Nat.log2 n + d := by
  rintro ⟨c, d, h⟩
  have hquad : ∀ k : Nat, (k + 4) * (k + 4) ≤ 2 ^ (k + 4) := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      have hp : 2 ^ (k + 1 + 4) = 2 * 2 ^ (k + 4) := by
        rw [show k + 1 + 4 = (k + 4) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      have he : (k + 1 + 4) * (k + 1 + 4) = (k + 4) * (k + 4) + (2 * (k + 4) + 1) := by
        rw [show k + 1 + 4 = (k + 4) + 1 by omega, Nat.succ_mul, Nat.mul_succ]
        omega
      have hlin : 2 * (k + 4) + 1 ≤ (k + 4) * (k + 4) := by
        have := Nat.mul_le_mul_right (k + 4) (show 4 ≤ k + 4 by omega)
        omega
      rw [hp, he]
      omega
  let k := c + d + 4
  have h1 := h (2 ^ k)
  have h2 := hg (2 ^ k)
  rw [Nat.log2_two_pow] at h1
  have hq : k * k ≤ 2 ^ k := hquad (c + d)
  have hd : d ≤ d * k := Nat.le_mul_of_pos_right d (by dsimp [k]; omega)
  have hsum : c * k + d * k = (c + d) * k := (Nat.add_mul c d k).symm
  have hlt : (c + d) * k + k = (c + d + 1) * k := by rw [Nat.succ_mul]
  have hle : (c + d + 1) * k ≤ k * k := Nat.mul_le_mul_right k (by dsimp [k]; omega)
  have hk : 0 < k := by dsimp [k]; omega
  omega

/-- **STRICT SEPARATION (PROVED).** The witness has constant cutwidth and decides an
    all-accept language, yet escapes `LogHadamard`, `LogToffoli`, `SplitLogToffoli`, and
    `LogStabSplit`, and its adaptive stabilizer decomposition has exponentially many branches.
    This is a syntactic separation between the indicated simulation criteria. -/
theorem cutwidthWitnessFamily_strict_separation :
    PolyBounded (fun n => (cutwidthWitnessFamily n).ancillas) ∧
    PolyBounded (fun n => (cutwidthWitnessFamily n).gates.length) ∧
    DecidesQuantum cutwidthWitnessFamily cutwidthWitnessLang ∧
    LogCutwidth cutwidthWitnessFamily ∧
    ¬ LogHadamard cutwidthWitnessFamily ∧
    ¬ LogToffoli cutwidthWitnessFamily ∧
    ¬ SplitLogToffoli cutwidthWitnessFamily ∧
    ¬ LogStabSplit cutwidthWitnessFamily ∧
    (∀ n, (stabRankDecomp (cutwidthWitnessFamily n)).length = 2 ^ (n + 2)) := by
  refine ⟨cutwidthWitnessFamily_poly.1, cutwidthWitnessFamily_poly.2,
    cutwidthWitnessFamily_decides, cutwidthWitnessFamily_logCutwidth, ?_, ?_, ?_,
    cutwidthWitnessFamily_not_logStabSplit, cutwidthWitnessFamily_stabRank⟩
  · exact cw_not_log _ (fun n => by rw [(cutwidthWitnessFamily_counts n).2.1]; omega)
  · exact cw_not_log _ (fun n => by rw [(cutwidthWitnessFamily_counts n).2.2.1]; omega)
  · exact cw_not_log _ (fun n => by rw [(cutwidthWitnessFamily_counts n).2.2.2]; omega)

/-! ## 6. Tightened Open Residual: `CutwidthCoreCompressionOpen` -/

/-- **OPEN RESIDUAL.**
    Every P-uniform poly-size quantum family whose `normalizeConeTableau` normal form
    still fails `SplitLogToffoli`, `LogHadamard`, `LogStabSplit`, AND `LogCutwidth` can be
    compressed to a P-uniform poly-size `SplitLogToffoli` family deciding the same language.
    This proposition is not proved here; `P_eq_BQP_uniform` remains honestly open. -/
def CutwidthCoreCompressionOpen : Prop :=
  ∀ (L : Language) (f : QuantumFamily),
    PUniformQuantum f →
    PolyBounded (fun n => (f n).ancillas) →
    PolyBounded (fun n => (f n).gates.length) →
    DecidesQuantum f L →
    ¬ SplitLogToffoli (fun n => normalizeConeTableau (f n)) →
    ¬ LogHadamard (fun n => normalizeConeTableau (f n)) →
    ¬ LogStabSplit (fun n => normalizeConeTableau (f n)) →
    ¬ LogCutwidth (fun n => normalizeConeTableau (f n)) →
    ∃ f' : QuantumFamily,
      PUniformQuantum f' ∧
      PolyBounded (fun n => (f' n).ancillas) ∧
      PolyBounded (fun n => (f' n).gates.length) ∧
      DecidesQuantum f' L ∧
      SplitLogToffoli f'

/-- **EXACT BICONDITIONAL (PROVED).**
    `CutwidthCoreCompressionOpen ↔ StabRankCoreCompressionOpen`. -/
theorem cutwidthCoreCompression_iff_stabRankCoreCompression :
    CutwidthCoreCompressionOpen ↔ StabRankCoreCompressionOpen := by
  constructor
  · intro hCore L f hunif hanc hsz hdec hSplit hLogH hLogS
    by_cases hCut : LogCutwidth (fun n => normalizeConeTableau (f n))
    · obtain ⟨g, hU, hA, hG, hD, hH⟩ :=
        uniformP_hfree_family
          (normalizeConeTableau_logCutwidth_in_uniformP hunif hanc hsz hdec hCut)
      exact ⟨g, hU, hA, hG, hD, splitLogToffoli_of_hFree hH⟩
    · exact hCore L f hunif hanc hsz hdec hSplit hLogH hLogS hCut
  · intro hStab L f hunif hanc hsz hdec hSplit hLogH hLogS _
    exact hStab L f hunif hanc hsz hdec hSplit hLogH hLogS

/-- **EXACT BICONDITIONAL (PROVED).**
    `CutwidthCoreCompressionOpen ↔ P_eq_BQP_uniform`. -/
theorem cutwidthCoreCompression_iff_P_eq_BQP :
    CutwidthCoreCompressionOpen ↔ P_eq_BQP_uniform :=
  cutwidthCoreCompression_iff_stabRankCoreCompression.trans
    stabRankCoreCompression_iff_P_eq_BQP

end CutwidthUniform
end PvsBQP
